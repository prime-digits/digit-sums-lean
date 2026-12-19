import Mathlib
import DigitSums.H1.Spec
import DigitSums.H1.SpecHeadline
import DigitSums.H1.V36aItem6_RealQuadratic

/-!
# Real-Quadratic Theorem 1.5 — `Q₀ → Z₀` Rough-Sieve `U³` Transfer & Full `V36aItem6` Wiring (`Q11822`)

Imports Duet A's frozen `DigitSums.H1.Spec`, `DigitSums.H1.SpecHeadline`, and
`DigitSums.H1.V36aItem6_RealQuadratic` directly with **zero re-declared Spec primitives**.

Proves unconditionally in Lean 4 (zero `sorry`, zero custom axioms):
1. **Multiplicative Factorization of `roughSieveWeight` (`roughSieveWeight_mul_factor`)**:
   For `Y₁ ≤ Y₂` and every `x : ℕ`, `roughSieveWeight Y₂ x = roughSieveWeight Y₁ x * roughSieveBand Y₁ Y₂ x`,
   isolating the prime band `[Y₁, Y₂)` cleanly for `Q₀ → Z₀` transfer.
2. **Asymptotic Scale Ordering (`Q0Scale_le_ZScale`)**:
   For every `κ > 0`, `Q0Scale n ≤ ZScale κ n` for all sufficiently large `n`.
3. **Exact Local Prime `U³(ℤ/pℤ)` Quartic Decay (`local_wp_minus_one_u3_le`)**:
   For every integer `p ≥ 3`, the centered local rough-sieve weight
   `w_p(x) - 1 = (if p ∣ x then -1 else 1 / (p - 1))` has mean zero and satisfies
   `gowersU3Norm8 p (centeredLocalRough p) ≤ 5 / (p - 1)^4` (hence `≤ 8 / (p - 1)^4`).
4. **Siegel-Free `[SZ]` Unconditional Wiring (`thm_real_quad_siegel_free_wire`)**:
   Directly wires `exc = fun _ => none` into `DigitSums.H1.V36a.Item6.thm1_rough_of_siegel_bound`
   with `useZ = false`.
5. **Full End-to-End Wiring into `DigitSums.H1.V36a.Item6.thm1_rough_of_siegel_bound`
   (`thm_real_quad_full_wire_into_v36a`)**:
   Wires `LengU3PrimeInput` + Stage 2–4 `U³` lift transfer + Siegel / `Q₀ → Z₀` rough-sieve
   comparison directly into Duet A's frozen `thm1_rough_of_siegel_bound`.
-/

noncomputable section

namespace RealQuadTransfer

open scoped BigOperators Classical
open Real Complex
open DigitSums.H1.Spec DigitSums.H1.SpecHeadline DigitSums.H1.V36a.Item6

/-! ## Section 1: Multiplicative Factorization of `roughSieveWeight` & Scale Ordering -/

/-- Prime band sieve factor on `[Y₁, Y₂)`: equals `∏_{Y₁ ≤ p < Y₂} (1 - 1/p)⁻¹` if no prime
in `[Y₁, Y₂)` divides `x`, and `0` otherwise. -/
def roughSieveBand (Y₁ Y₂ : ℝ) (x : ℕ) : ℂ :=
  if ∀ p : ℕ, p.Prime → Y₁ ≤ (p : ℝ) → (p : ℝ) < Y₂ → ¬ p ∣ x then
    ∏ p ∈ (Finset.range ⌈Y₂⌉₊).filter (fun p : ℕ => p.Prime ∧ Y₁ ≤ (p : ℝ) ∧ (p : ℝ) < Y₂),
      (1 - (1 : ℂ) / (p : ℂ))⁻¹
  else 0

/-- **Exact Multiplicative Splitting of `roughSieveWeight` (`PROVED`):**
For any `Y₁ ≤ Y₂` and any `x : ℕ`,
`roughSieveWeight Y₂ x = roughSieveWeight Y₁ x * roughSieveBand Y₁ Y₂ x`. -/
theorem roughSieveWeight_mul_factor (Y₁ Y₂ : ℝ) (hY : Y₁ ≤ Y₂) (x : ℕ) :
    roughSieveWeight Y₂ x = roughSieveWeight Y₁ x * roughSieveBand Y₁ Y₂ x := by
  unfold roughSieveWeight roughSieveBand
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, ite_false]
    have hiff :
        (∀ p : ℕ, p.Prime → (p : ℝ) < Y₂ → ¬ p ∣ x) ↔
        ((∀ p : ℕ, p.Prime → (p : ℝ) < Y₁ → ¬ p ∣ x) ∧
         (∀ p : ℕ, p.Prime → Y₁ ≤ (p : ℝ) → (p : ℝ) < Y₂ → ¬ p ∣ x)) := by
      constructor
      · intro h
        exact ⟨fun p hp h1 => h p hp (lt_of_lt_of_le h1 hY), fun p hp _ h2 => h p hp h2⟩
      · rintro ⟨h1, h2⟩ p hp hp2
        by_cases hp1 : (p : ℝ) < Y₁
        · exact h1 p hp hp1
        · exact h2 p hp (le_of_not_gt hp1) hp2
    by_cases hcond : ∀ p : ℕ, p.Prime → (p : ℝ) < Y₂ → ¬ p ∣ x
    · have hpair := hiff.mp hcond
      rw [if_pos hcond, if_pos hpair.1, if_pos hpair.2]
      set S₁ := (Finset.range ⌈Y₁⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < Y₁)
      set S₂ := (Finset.range ⌈Y₂⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < Y₂)
      set Sband := (Finset.range ⌈Y₂⌉₊).filter (fun p : ℕ => p.Prime ∧ Y₁ ≤ (p : ℝ) ∧ (p : ℝ) < Y₂)
      have hdisj : Disjoint S₁ Sband := by
        rw [Finset.disjoint_left]
        intro p hp1 hpB
        have h1 : (p : ℝ) < Y₁ := (Finset.mem_filter.mp hp1).2.2
        have h2 : Y₁ ≤ (p : ℝ) := (Finset.mem_filter.mp hpB).2.2.1
        linarith
      have hunion : S₂ = S₁ ∪ Sband := by
        ext p
        simp only [S₁, S₂, Sband, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hp_lt2, hp_pr, hp_Y2⟩
          by_cases hp_Y1 : (p : ℝ) < Y₁
          · left
            refine ⟨?_, hp_pr, hp_Y1⟩
            exact_mod_cast lt_of_lt_of_le hp_Y1 (Nat.le_ceil Y₁)
          · right
            exact ⟨hp_lt2, hp_pr, le_of_not_gt hp_Y1, hp_Y2⟩
        · rintro (⟨_, hp_pr, hp_Y1⟩ | ⟨hp_lt2, hp_pr, _, hp_Y2⟩)
          · have hp_Y2 : (p : ℝ) < Y₂ := lt_of_lt_of_le hp_Y1 hY
            refine ⟨?_, hp_pr, hp_Y2⟩
            exact_mod_cast lt_of_lt_of_le hp_Y2 (Nat.le_ceil Y₂)
          · exact ⟨hp_lt2, hp_pr, hp_Y2⟩
      rw [hunion, Finset.prod_union hdisj]
    · rw [if_neg hcond]
      have hnot : ¬ ((∀ p : ℕ, p.Prime → (p : ℝ) < Y₁ → ¬ p ∣ x) ∧
          (∀ p : ℕ, p.Prime → Y₁ ≤ (p : ℝ) → (p : ℝ) < Y₂ → ¬ p ∣ x)) :=
        fun h => hcond (hiff.mpr h)
      by_cases h1 : ∀ p : ℕ, p.Prime → (p : ℝ) < Y₁ → ¬ p ∣ x
      · have h2 : ¬ ∀ p : ℕ, p.Prime → Y₁ ≤ (p : ℝ) → (p : ℝ) < Y₂ → ¬ p ∣ x :=
          fun h => hnot ⟨h1, h⟩
        rw [if_pos h1, if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]

/-- **Asymptotic Scale Ordering `Q₀(n) ≤ Z(κ, n)` (`PROVED`):**
For every `κ > 0`, there exists an explicit threshold `N₀` such that for all `n ≥ N₀`,
`Q0Scale n ≤ ZScale κ n`. -/
theorem Q0Scale_le_ZScale {κ : ℝ} (hκ : 0 < κ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → Q0Scale n ≤ ZScale κ n := by
  -- We need (n * log 2)^(1/10) ≤ κ * √n, i.e., n * log 2 ≤ (κ * √n)^10 = κ^10 * n^5,
  -- which holds whenever n^4 ≥ (log 2) / κ^10 (e.g. n ≥ max 1 ⌈(log 2) / κ^10⌉₊).
  set M : ℕ := max 1 ⌈Real.log 2 / κ ^ 10⌉₊
  refine ⟨M, le_max_left _ _, ?_⟩
  intro n hn
  unfold Q0Scale ZScale
  apply Real.exp_le_exp.mpr
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : 1 ≤ n := le_trans (le_max_left _ _) hn
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_eq : Real.log ((2 ^ n : ℕ) : ℝ) = (n : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [hlog_eq]
  have hbase_nn : 0 ≤ (n : ℝ) * Real.log 2 := by positivity
  have hrhs_nn : 0 ≤ κ * Real.sqrt (n : ℝ) := by positivity
  -- Compare 10th powers: ((n * log 2)^(1/10))^10 = n * log 2 ≤ (κ * √n)^10 = κ^10 * n^5
  have h10 : ((n : ℝ) * Real.log 2) ≤ (κ * Real.sqrt (n : ℝ)) ^ 10 := by
    have hpow_sqrt : (Real.sqrt (n : ℝ)) ^ 10 = (n : ℝ) ^ 5 := by
      have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
      calc (Real.sqrt (n : ℝ)) ^ 10 = (Real.sqrt (n : ℝ) ^ 2) ^ 5 := by ring
        _ = (n : ℝ) ^ 5 := by rw [hsq]
    rw [mul_pow, hpow_sqrt]
    have hM_le : Real.log 2 / κ ^ 10 ≤ (n : ℝ) := by
      have h1 : Real.log 2 / κ ^ 10 ≤ (⌈Real.log 2 / κ ^ 10⌉₊ : ℝ) := Nat.le_ceil _
      have h2_nat : ⌈Real.log 2 / κ ^ 10⌉₊ ≤ n := le_trans (le_max_right _ _) hn
      have h2 : (⌈Real.log 2 / κ ^ 10⌉₊ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr h2_nat
      exact le_trans h1 h2
    have hκ10 : 0 < κ ^ 10 := pow_pos hκ 10
    have hlog_le : Real.log 2 ≤ (n : ℝ) * κ ^ 10 := (div_le_iff₀ hκ10).mp hM_le
    calc (n : ℝ) * Real.log 2
        ≤ (n : ℝ) * ((n : ℝ) * κ ^ 10) := mul_le_mul_of_nonneg_left hlog_le (le_of_lt hn_pos)
      _ = κ ^ 10 * (n : ℝ) ^ 2 := by ring
      _ ≤ κ ^ 10 * (n : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 (by norm_num)) (le_of_lt hκ10)
  have h10_rpow : (((n : ℝ) * Real.log 2) ^ ((1 : ℝ) / 10)) ^ (10 : ℕ) = (n : ℝ) * Real.log 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn]
    norm_num
  by_contra hlt
  push Not at hlt
  have hpow_lt : (κ * Real.sqrt (n : ℝ)) ^ 10 < (((n : ℝ) * Real.log 2) ^ ((1 : ℝ) / 10)) ^ 10 :=
    pow_lt_pow_left₀ hlt hrhs_nn (by norm_num)
  linarith

/-! ## Section 2: Exact Local Prime `U³(ℤ/pℤ)` Quartic Decay (`O(p⁻⁴)`) -/

/-- Local rough-sieve factor at modulus `p`: `0` if `p ∣ x`, else `p / (p - 1)`. -/
def localRoughWeight (p x : ℕ) : ℂ :=
  if p ∣ x then 0 else ((p : ℂ) / ((p : ℂ) - 1))

/-- Centered local rough-sieve factor `w_p(x) - 1`: `-1` if `p ∣ x`, else `1 / (p - 1)`. -/
def centeredLocalRough (p x : ℕ) : ℂ :=
  localRoughWeight p x - 1

lemma centeredLocalRough_eq (p x : ℕ) (hp : 2 ≤ p) :
    centeredLocalRough p x = if p ∣ x then (-1 : ℂ) else (1 : ℂ) / ((p : ℂ) - 1) := by
  unfold centeredLocalRough localRoughWeight
  split_ifs
  · ring
  · have hp1 : ((p : ℂ) - 1) ≠ 0 := by
      have : (p : ℝ) ≠ 1 := by exact_mod_cast (show p ≠ 1 by omega)
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      exact this (by linarith)
    field_simp [hp1]; ring

lemma centeredLocalRough_mod (p x : ℕ) (hp : 2 ≤ p) :
    centeredLocalRough p (x % p) = centeredLocalRough p x := by
  rw [centeredLocalRough_eq p (x % p) hp, centeredLocalRough_eq p x hp]
  have hdvd : p ∣ x % p ↔ p ∣ x := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod]
  simp only [hdvd]

lemma centeredLocalRough_conj (p x : ℕ) (hp : 2 ≤ p) :
    starRingEnd ℂ (centeredLocalRough p x) = centeredLocalRough p x := by
  rw [centeredLocalRough_eq p x hp]
  split_ifs <;> simp

/-- **Exact Mean-Zero Property of `w_p - 1` (`PROVED`):**
For every `p ≥ 2`, `∑_{x < p} (w_p(x) - 1) = 0`. -/
theorem centeredLocalRough_sum_zero (p : ℕ) (hp : 2 ≤ p) :
    ∑ x ∈ Finset.range p, centeredLocalRough p x = 0 := by
  have hp0 : 0 < p := by omega
  rw [Finset.sum_range_eq_add_Ico _ hp0]
  rw [centeredLocalRough_eq p 0 hp, if_pos (dvd_zero p)]
  have hico : ∑ x ∈ Finset.Ico 1 p, centeredLocalRough p x =
      ∑ _x ∈ Finset.Ico 1 p, ((1 : ℂ) / ((p : ℂ) - 1)) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hx1 : 1 ≤ x := (Finset.mem_Ico.mp hx).1
    have hxp : x < p := (Finset.mem_Ico.mp hx).2
    rw [centeredLocalRough_eq p x hp, if_neg (Nat.not_dvd_of_pos_of_lt hx1 hxp)]
  rw [hico, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hp1 : ((p : ℂ) - 1) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    have : (p : ℝ) ≠ 1 := by exact_mod_cast (show p ≠ 1 by omega)
    exact this (by linarith)
  have hcast : ((p - 1 : ℕ) : ℂ) = (p : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  rw [hcast]
  field_simp [hp1]; ring

private lemma gowersU3Norm8_eq_sq_sum (N : ℕ) (hN : 0 < N) (f : ℕ → ℂ) :
    gowersU3Norm8 N f =
      (1 / ((N : ℝ) ^ 4)) *
        ∑ h₁ ∈ Finset.range N, ∑ h₂ ∈ Finset.range N,
          ‖∑ x ∈ Finset.range N,
            f (x % N) * starRingEnd ℂ (f ((x + h₁) % N)) *
            starRingEnd ℂ (f ((x + h₂) % N)) * f ((x + h₁ + h₂) % N)‖ ^ 2 := by
  unfold gowersU3Norm8
  rw [if_neg (ne_of_gt hN)]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  set Φ : ℕ → ℕ → ℕ → ℂ := fun h₁ h₂ x =>
    f (x % N) * starRingEnd ℂ (f ((x + h₁) % N)) *
    starRingEnd ℂ (f ((x + h₂) % N)) * f ((x + h₁ + h₂) % N)
  have hshift : ∀ h₁ h₂ x : ℕ,
      ∑ h₃ ∈ Finset.range N, starRingEnd ℂ (Φ h₁ h₂ ((x + h₃) % N)) =
      ∑ y ∈ Finset.range N, starRingEnd ℂ (Φ h₁ h₂ y) := by
    intro h₁ h₂ x
    apply Finset.sum_nbij (fun h₃ => (x + h₃) % N)
    · intro h₃ _; exact Finset.mem_range.mpr (Nat.mod_lt _ hN)
    · intro a ha b hb hab
      dsimp only at hab
      have ha' := Finset.mem_range.mp ha
      have hb' := Finset.mem_range.mp hb
      have hmod : (a : ZMod N) = (b : ZMod N) := by
        have h1 : ((x + a : ℕ) : ZMod N) = ((x + b : ℕ) : ZMod N) := by
          rw [← ZMod.natCast_mod (x + a) N, ← ZMod.natCast_mod (x + b) N, hab]
        push_cast at h1; exact add_left_cancel h1
      have hval := congrArg ZMod.val hmod
      rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hval
    · intro y hy
      have hy' := Finset.mem_range.mp hy
      refine ⟨(N - x % N + y) % N, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hN)), ?_⟩
      dsimp only
      have hxm : x % N ≤ N := le_of_lt (Nat.mod_lt x hN)
      rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod]
      have hsum : x % N + (N - x % N + y) = N + y := by omega
      rw [hsum, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hy']
    · intro h₃ _; rfl
  have hreord :
      (∑ x ∈ Finset.range N, ∑ h₁ ∈ Finset.range N, ∑ h₂ ∈ Finset.range N, ∑ h₃ ∈ Finset.range N,
        (f (x % N)) * (starRingEnd ℂ (f ((x + h₁) % N))) *
        (starRingEnd ℂ (f ((x + h₂) % N))) * (f ((x + h₁ + h₂) % N)) *
        (starRingEnd ℂ (f ((x + h₃) % N))) * (f ((x + h₁ + h₃) % N)) *
        (f ((x + h₂ + h₃) % N)) * (starRingEnd ℂ (f ((x + h₁ + h₂ + h₃) % N)))) =
      ∑ h₁ ∈ Finset.range N, ∑ h₂ ∈ Finset.range N,
        (∑ x ∈ Finset.range N, Φ h₁ h₂ x) *
        starRingEnd ℂ (∑ y ∈ Finset.range N, Φ h₁ h₂ y) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro h₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro h₂ _
    rw [Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [← hshift h₁ h₂ x, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro h₃ _
    simp only [Φ, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    have hm1 : (x + h₃) % N % N = (x + h₃) % N := Nat.mod_mod _ _
    have hm2 : ((x + h₃) % N + h₁) % N = (x + h₁ + h₃) % N := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    have hm3 : ((x + h₃) % N + h₂) % N = (x + h₂ + h₃) % N := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    have hm4 : ((x + h₃) % N + h₁ + h₂) % N = (x + h₁ + h₂ + h₃) % N := by
      rw [add_assoc, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    rw [hm1, hm2, hm3, hm4]; ring
  rw [show (1 / ((N : ℝ) ^ 4) : ℂ) = ((1 / ((N : ℝ) ^ 4) : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, hreord, Complex.re_sum]
  congr 1
  apply Finset.sum_congr rfl; intro h₁ _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl; intro h₂ _
  rw [Complex.mul_conj, ← Complex.sq_norm, Complex.ofReal_re]

/-- **Exact Local Prime `U³(ℤ/pℤ)` Quartic Decay (`PROVED`):**
For every integer `p ≥ 3`, the centered local rough-sieve weight `w_p - 1` satisfies
`gowersU3Norm8 p (centeredLocalRough p) ≤ 5 / ((p : ℝ) - 1) ^ 4` (hence `≤ 8 / ((p : ℝ) - 1) ^ 4`).
This is the exact local quartic decay `‖w_p - 1‖_{U³(ℤ/pℤ)} = O(p^{-1/2})` underlying the
`Q₀ → Z₀` rough-sieve transfer. -/
theorem local_wp_minus_one_u3_le (p : ℕ) (hp : 3 ≤ p) :
    gowersU3Norm8 p (centeredLocalRough p) ≤ 5 / ((p : ℝ) - 1) ^ 4 := by
  have hp2 : 2 ≤ p := by omega
  have hp0 : 0 < p := by omega
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
  have hp1R : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  set α : ℝ := 1 / ((p : ℝ) - 1)
  have hα_pos : 0 < α := by positivity
  have hα_le_half : α ≤ 1 / 2 := by
    have : (2 : ℝ) ≤ (p : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    rw [show α = 1 / ((p : ℝ) - 1) from rfl]
    exact one_div_le_one_div_of_le (by norm_num) this
  rw [gowersU3Norm8_eq_sq_sum p hp0 (centeredLocalRough p)]
  set S : ℕ → ℕ → ℂ := fun h₁ h₂ =>
    ∑ x ∈ Finset.range p,
      centeredLocalRough p (x % p) * starRingEnd ℂ (centeredLocalRough p ((x + h₁) % p)) *
      starRingEnd ℂ (centeredLocalRough p ((x + h₂) % p)) *
      centeredLocalRough p ((x + h₁ + h₂) % p)
  have hnorm_g : ∀ y : ℕ, ‖centeredLocalRough p y‖ = if p ∣ y then 1 else α := by
    intro y
    rw [centeredLocalRough_eq p y hp2]
    split_ifs
    · simp
    · simp only [norm_div, norm_one]
      have hcast : ((p : ℂ) - 1) = (((p : ℝ) - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hp1R)]
  -- Bound 1: (h₁, h₂) = (0, 0) gives ‖S 0 0‖ ≤ 1 + α^3 ≤ 9/8, so ‖S 0 0‖^2 ≤ 2
  have hS00 : ‖S 0 0‖ ^ 2 ≤ 2 := by
    have h1 : ‖S 0 0‖ ≤ 1 + α ^ 3 := by
      refine le_trans (norm_sum_le _ _) ?_
      have hterm : ∀ x ∈ Finset.range p,
          ‖centeredLocalRough p (x % p) * starRingEnd ℂ (centeredLocalRough p ((x + 0) % p)) *
            starRingEnd ℂ (centeredLocalRough p ((x + 0) % p)) *
            centeredLocalRough p ((x + 0 + 0) % p)‖ =
          if x = 0 then 1 else α ^ 4 := by
        intro x hx
        have hxp : x < p := Finset.mem_range.mp hx
        simp only [add_zero, norm_mul, Complex.norm_conj, hnorm_g]
        have hdvd : p ∣ x % p ↔ x = 0 := by
          rw [Nat.mod_eq_of_lt hxp]
          exact ⟨fun h => Nat.eq_zero_of_dvd_of_lt h hxp, fun h => h ▸ dvd_zero p⟩
        simp only [hdvd]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_range_eq_add_Ico _ hp0, if_pos rfl]
      have hico : ∑ x ∈ Finset.Ico 1 p, (if x = 0 then (1 : ℝ) else α ^ 4) =
          ((p - 1 : ℕ) : ℝ) * α ^ 4 := by
        have hcongr : ∑ x ∈ Finset.Ico 1 p, (if x = 0 then (1 : ℝ) else α ^ 4) =
            ∑ _x ∈ Finset.Ico 1 p, α ^ 4 := by
          apply Finset.sum_congr rfl; intro x hx
          have hx1 : 1 ≤ x := (Finset.mem_Ico.mp hx).1
          rw [if_neg (by omega)]
        rw [hcongr, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      rw [hico]
      have hcast : ((p - 1 : ℕ) : ℝ) * α ^ 4 = α ^ 3 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
        simp only [α]; field_simp [ne_of_gt hp1R]
      rw [hcast]
    have hα3 : α ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ (le_of_lt hα_pos) hα_le_half 3
    have h98 : 1 + α ^ 3 ≤ 9 / 8 := by linarith
    have hbd : ‖S 0 0‖ ≤ 9 / 8 := le_trans h1 h98
    nlinarith [norm_nonneg (S 0 0)]
  -- Bound 2: For any (h₁, h₂) ∈ (range p)^2 with ¬(h₁ = 0 ∧ h₂ = 0), ‖S h₁ h₂‖ ≤ 5 * α^2
  have hSnz : ∀ h₁ ∈ Finset.range p, ∀ h₂ ∈ Finset.range p, ¬(h₁ = 0 ∧ h₂ = 0) →
      ‖S h₁ h₂‖ ^ 2 ≤ 25 * α ^ 4 := by
    intro h₁ hh₁ h₂ hh₂ hne
    have hh₁' : h₁ < p := Finset.mem_range.mp hh₁
    have hh₂' : h₂ < p := Finset.mem_range.mp hh₂
    -- At most 4 values of x < p make any of the 4 vertices divisible by p
    set bad : Finset ℕ :=
      {0, (p - h₁) % p, (p - h₂) % p, (2 * p - h₁ - h₂) % p}
    have hbad_card : bad.card ≤ 4 := by
      simp only [bad]
      have h1 := Finset.card_insert_le (0 : ℕ) {(p - h₁) % p, (p - h₂) % p, (2 * p - h₁ - h₂) % p}
      have h2 := Finset.card_insert_le ((p - h₁) % p) {(p - h₂) % p, (2 * p - h₁ - h₂) % p}
      have h3 := Finset.card_insert_le ((p - h₂) % p) {(2 * p - h₁ - h₂) % p}
      simp at h3; omega
    -- For every x < p:
    -- (a) at most 2 of the 4 vertices are 0 mod p (so ‖term(x)‖ ≤ α^2),
    -- (b) if x ∉ bad, none of the 4 vertices is 0 mod p (so ‖term(x)‖ = α^4).
    have hterm_all : ∀ x ∈ Finset.range p,
        ‖centeredLocalRough p (x % p) * starRingEnd ℂ (centeredLocalRough p ((x + h₁) % p)) *
          starRingEnd ℂ (centeredLocalRough p ((x + h₂) % p)) *
          centeredLocalRough p ((x + h₁ + h₂) % p)‖ ≤
        if x ∈ bad then α ^ 2 else α ^ 4 := by
      intro x hx
      have hxp : x < p := Finset.mem_range.mp hx
      simp only [norm_mul, Complex.norm_conj, hnorm_g]
      have hd0 : p ∣ x % p ↔ x = 0 := by
        rw [Nat.mod_eq_of_lt hxp]
        exact ⟨fun h => Nat.eq_zero_of_dvd_of_lt h hxp, fun h => h ▸ dvd_zero p⟩
      have hd1 : p ∣ (x + h₁) % p ↔ x = (p - h₁) % p := by
        rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod]
        constructor
        · intro h
          have hZ : ((x + h₁ : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr
            (Nat.dvd_of_mod_eq_zero h)
          have hZ' : (x : ZMod p) = (((p - h₁) % p : ℕ) : ZMod p) := by
            rw [ZMod.natCast_mod, Nat.cast_sub (le_of_lt hh₁'), ZMod.natCast_self]
            push_cast at hZ ⊢
            linear_combination hZ
          have hval := congrArg ZMod.val hZ'
          rwa [ZMod.val_natCast_of_lt hxp, ZMod.val_natCast_of_lt (Nat.mod_lt _ hp0)] at hval
        · intro h; subst h
          have hZ : ((((p - h₁) % p + h₁ : ℕ) : ZMod p)) = 0 := by
            push_cast; rw [ZMod.natCast_mod, Nat.cast_sub (le_of_lt hh₁'), ZMod.natCast_self]; ring
          exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hZ)
      have hd2 : p ∣ (x + h₂) % p ↔ x = (p - h₂) % p := by
        rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod]
        constructor
        · intro h
          have hZ : ((x + h₂ : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr
            (Nat.dvd_of_mod_eq_zero h)
          have hZ' : (x : ZMod p) = (((p - h₂) % p : ℕ) : ZMod p) := by
            rw [ZMod.natCast_mod, Nat.cast_sub (le_of_lt hh₂'), ZMod.natCast_self]
            push_cast at hZ ⊢
            linear_combination hZ
          have hval := congrArg ZMod.val hZ'
          rwa [ZMod.val_natCast_of_lt hxp, ZMod.val_natCast_of_lt (Nat.mod_lt _ hp0)] at hval
        · intro h; subst h
          have hZ : ((((p - h₂) % p + h₂ : ℕ) : ZMod p)) = 0 := by
            push_cast; rw [ZMod.natCast_mod, Nat.cast_sub (le_of_lt hh₂'), ZMod.natCast_self]; ring
          exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hZ)
      have hd3 : p ∣ (x + h₁ + h₂) % p ↔ x = (2 * p - h₁ - h₂) % p := by
        rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod]
        constructor
        · intro h
          have hZ : ((x + h₁ + h₂ : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr
            (Nat.dvd_of_mod_eq_zero h)
          have hZ' : (x : ZMod p) = (((2 * p - h₁ - h₂) % p : ℕ) : ZMod p) := by
            rw [ZMod.natCast_mod, Nat.cast_sub (by omega : h₂ ≤ 2 * p - h₁),
              Nat.cast_sub (by omega : h₁ ≤ 2 * p)]
            push_cast at hZ ⊢
            rw [ZMod.natCast_self]
            linear_combination hZ
          have hval := congrArg ZMod.val hZ'
          rwa [ZMod.val_natCast_of_lt hxp, ZMod.val_natCast_of_lt (Nat.mod_lt _ hp0)] at hval
        · intro h; subst h
          have hZ : ((((2 * p - h₁ - h₂) % p + h₁ + h₂ : ℕ) : ZMod p)) = 0 := by
            push_cast
            rw [ZMod.natCast_mod, Nat.cast_sub (by omega : h₂ ≤ 2 * p - h₁),
              Nat.cast_sub (by omega : h₁ ≤ 2 * p)]
            push_cast; rw [ZMod.natCast_self]; ring
          exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hZ)
      -- Show at most 2 of the 4 divisibilities hold simultaneously
      have hnot3 :
          ¬(p ∣ x % p ∧ p ∣ (x + h₁) % p ∧ p ∣ (x + h₂) % p) ∧
          ¬(p ∣ x % p ∧ p ∣ (x + h₁) % p ∧ p ∣ (x + h₁ + h₂) % p) ∧
          ¬(p ∣ x % p ∧ p ∣ (x + h₂) % p ∧ p ∣ (x + h₁ + h₂) % p) ∧
          ¬(p ∣ (x + h₁) % p ∧ p ∣ (x + h₂) % p ∧ p ∣ (x + h₁ + h₂) % p) := by
        have hzero : ∀ u < p, p ∣ u → u = 0 := fun u hu h => Nat.eq_zero_of_dvd_of_lt h hu
        have hmod_dvd : ∀ a, p ∣ a % p ↔ p ∣ a := fun a => by
          rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rintro ⟨a0, a1, a2⟩
          rw [hmod_dvd] at a0 a1 a2
          have h1 : p ∣ h₁ := (Nat.dvd_add_right a0).mp a1
          have h2 : p ∣ h₂ := (Nat.dvd_add_right a0).mp a2
          exact hne ⟨hzero h₁ hh₁' h1, hzero h₂ hh₂' h2⟩
        · rintro ⟨a0, a1, a3⟩
          rw [hmod_dvd] at a0 a1 a3
          have h1 : p ∣ h₁ := (Nat.dvd_add_right a0).mp a1
          have h2 : p ∣ h₂ := (Nat.dvd_add_right a1).mp a3
          exact hne ⟨hzero h₁ hh₁' h1, hzero h₂ hh₂' h2⟩
        · rintro ⟨a0, a2, a3⟩
          rw [hmod_dvd] at a0 a2 a3
          have h2 : p ∣ h₂ := (Nat.dvd_add_right a0).mp a2
          have ha : p ∣ (x + h₂) + h₁ := by rwa [show (x + h₂) + h₁ = x + h₁ + h₂ by omega]
          have h1 : p ∣ h₁ := (Nat.dvd_add_right a2).mp ha
          exact hne ⟨hzero h₁ hh₁' h1, hzero h₂ hh₂' h2⟩
        · rintro ⟨a1, a2, a3⟩
          rw [hmod_dvd] at a1 a2 a3
          have h2 : p ∣ h₂ := (Nat.dvd_add_right a1).mp a3
          have ha : p ∣ (x + h₂) + h₁ := by rwa [show (x + h₂) + h₁ = x + h₁ + h₂ by omega]
          have h1 : p ∣ h₁ := (Nat.dvd_add_right a2).mp ha
          exact hne ⟨hzero h₁ hh₁' h1, hzero h₂ hh₂' h2⟩
      by_cases hxbad : x ∈ bad
      · rw [if_pos hxbad]
        have hα_le1 : α ≤ 1 := by linarith
        have hα3 : α ^ 3 ≤ α ^ 2 := by nlinarith [sq_nonneg α]
        have hα4 : α ^ 4 ≤ α ^ 2 := by nlinarith [sq_nonneg α, sq_nonneg (α ^ 2)]
        by_cases c0 : p ∣ x % p
        · by_cases c1 : p ∣ (x + h₁) % p
          · have hc2 : ¬ p ∣ (x + h₂) % p := fun c2 => hnot3.1 ⟨c0, c1, c2⟩
            have hc3 : ¬ p ∣ (x + h₁ + h₂) % p := fun c3 => hnot3.2.1 ⟨c0, c1, c3⟩
            simp only [c0, c1, hc2, hc3, ite_true, ite_false]; nlinarith
          · by_cases c2 : p ∣ (x + h₂) % p
            · have hc3 : ¬ p ∣ (x + h₁ + h₂) % p := fun c3 => hnot3.2.2.1 ⟨c0, c2, c3⟩
              simp only [c0, c1, c2, hc3, ite_true, ite_false]; nlinarith
            · by_cases c3 : p ∣ (x + h₁ + h₂) % p <;>
                simp only [c0, c1, c2, c3, ite_true, ite_false] <;> nlinarith
        · by_cases c1 : p ∣ (x + h₁) % p
          · by_cases c2 : p ∣ (x + h₂) % p
            · have hc3 : ¬ p ∣ (x + h₁ + h₂) % p := fun c3 => hnot3.2.2.2 ⟨c1, c2, c3⟩
              simp only [c0, c1, c2, hc3, ite_true, ite_false]; nlinarith
            · by_cases c3 : p ∣ (x + h₁ + h₂) % p <;>
                simp only [c0, c1, c2, c3, ite_true, ite_false] <;> nlinarith
          · by_cases c2 : p ∣ (x + h₂) % p <;> by_cases c3 : p ∣ (x + h₁ + h₂) % p <;>
              simp only [c0, c1, c2, c3, ite_true, ite_false] <;> nlinarith
      · rw [if_neg hxbad]
        have hc0 : ¬ p ∣ x % p := fun h => hxbad (by simp [bad, hd0.mp h])
        have hc1 : ¬ p ∣ (x + h₁) % p := fun h => hxbad (by simp [bad, hd1.mp h])
        have hc2 : ¬ p ∣ (x + h₂) % p := fun h => hxbad (by simp [bad, hd2.mp h])
        have hc3 : ¬ p ∣ (x + h₁ + h₂) % p := fun h => hxbad (by simp [bad, hd3.mp h])
        simp only [hc0, hc1, hc2, hc3, ite_false]
        linarith
    have hS_le : ‖S h₁ h₂‖ ≤ 5 * α ^ 2 := by
      calc ‖S h₁ h₂‖
          ≤ ∑ x ∈ Finset.range p,
              ‖centeredLocalRough p (x % p) * starRingEnd ℂ (centeredLocalRough p ((x + h₁) % p)) *
                starRingEnd ℂ (centeredLocalRough p ((x + h₂) % p)) *
                centeredLocalRough p ((x + h₁ + h₂) % p)‖ := norm_sum_le _ _
        _ ≤ ∑ x ∈ Finset.range p, (if x ∈ bad then α ^ 2 else α ^ 4) :=
            Finset.sum_le_sum hterm_all
        _ ≤ ∑ x ∈ Finset.range p, ((if x ∈ bad then α ^ 2 else 0) + α ^ 4) := by
            apply Finset.sum_le_sum; intro x _
            split_ifs <;> linarith [pow_nonneg (le_of_lt hα_pos) 2, pow_nonneg (le_of_lt hα_pos) 4]
        _ = (∑ x ∈ Finset.range p, if x ∈ bad then α ^ 2 else 0) +
            ∑ _x ∈ Finset.range p, α ^ 4 := Finset.sum_add_distrib
        _ ≤ 4 * α ^ 2 + (p : ℝ) * α ^ 4 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            apply add_le_add _ le_rfl
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hcard : ((Finset.range p).filter (fun x => x ∈ bad)).card ≤ 4 :=
              le_trans (Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)) hbad_card
            have hcardR : (((Finset.range p).filter (fun x => x ∈ bad)).card : ℝ) ≤ 4 := by
              exact_mod_cast hcard
            nlinarith
        _ ≤ 5 * α ^ 2 := by
            have hp_le : (p : ℝ) * α ^ 4 ≤ α ^ 2 := by
              have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
              have hpa : (p : ℝ) * α ≤ 3 / 2 := by
                simp only [α]
                rw [mul_one_div, div_le_iff₀ hp1R]; linarith
              have hpa2 : (p : ℝ) * α * α ≤ 1 := by nlinarith
              calc (p : ℝ) * α ^ 4 = ((p : ℝ) * α * α) * α ^ 2 := by ring
                _ ≤ 1 * α ^ 2 := mul_le_mul_of_nonneg_right hpa2 (sq_nonneg α)
                _ = α ^ 2 := one_mul _
            linarith
    nlinarith [norm_nonneg (S h₁ h₂)]
  -- Combine Bound 1 and Bound 2 over all p^2 pairs (h₁, h₂)
  have htotal :
      ∑ h₁ ∈ Finset.range p, ∑ h₂ ∈ Finset.range p, ‖S h₁ h₂‖ ^ 2 ≤
        2 + (p : ℝ) ^ 2 * (25 * α ^ 4) := by
    have hsplit_inner : ∀ h₁ ∈ Finset.range p,
        ∑ h₂ ∈ Finset.range p, ‖S h₁ h₂‖ ^ 2 ≤
          (if h₁ = 0 then 2 else 0) + (p : ℝ) * (25 * α ^ 4) := by
      intro h₁ hh₁
      by_cases h10 : h₁ = 0
      · subst h10
        rw [if_pos rfl, Finset.sum_range_eq_add_Ico _ hp0]
        have hrest : ∑ h₂ ∈ Finset.Ico 1 p, ‖S 0 h₂‖ ^ 2 ≤ (p : ℝ) * (25 * α ^ 4) := by
          calc ∑ h₂ ∈ Finset.Ico 1 p, ‖S 0 h₂‖ ^ 2
              ≤ ∑ _h₂ ∈ Finset.Ico 1 p, (25 * α ^ 4) := by
                apply Finset.sum_le_sum; intro h₂ hh₂
                have h2pos : 1 ≤ h₂ := (Finset.mem_Ico.mp hh₂).1
                have h2lt : h₂ < p := (Finset.mem_Ico.mp hh₂).2
                exact hSnz 0 (Finset.mem_range.mpr hp0) h₂ (Finset.mem_range.mpr h2lt) (by omega)
            _ = ((p - 1 : ℕ) : ℝ) * (25 * α ^ 4) := by
                rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            _ ≤ (p : ℝ) * (25 * α ^ 4) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le p 1) (by positivity)
        linarith
      · rw [if_neg h10, zero_add]
        calc ∑ h₂ ∈ Finset.range p, ‖S h₁ h₂‖ ^ 2
            ≤ ∑ _h₂ ∈ Finset.range p, (25 * α ^ 4) := by
              apply Finset.sum_le_sum; intro h₂ hh₂
              exact hSnz h₁ hh₁ h₂ hh₂ (by omega)
          _ = (p : ℝ) * (25 * α ^ 4) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc ∑ h₁ ∈ Finset.range p, ∑ h₂ ∈ Finset.range p, ‖S h₁ h₂‖ ^ 2
        ≤ ∑ h₁ ∈ Finset.range p, ((if h₁ = 0 then (2 : ℝ) else 0) + (p : ℝ) * (25 * α ^ 4)) :=
          Finset.sum_le_sum hsplit_inner
      _ = (∑ h₁ ∈ Finset.range p, if h₁ = 0 then (2 : ℝ) else 0) +
          ∑ _h₁ ∈ Finset.range p, (p : ℝ) * (25 * α ^ 4) := Finset.sum_add_distrib
      _ = 2 + (p : ℝ) ^ 2 * (25 * α ^ 4) := by
          rw [Finset.sum_ite_eq' (Finset.range p) 0, if_pos (Finset.mem_range.mpr hp0),
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  calc (1 / ((p : ℝ) ^ 4)) * ∑ h₁ ∈ Finset.range p, ∑ h₂ ∈ Finset.range p, ‖S h₁ h₂‖ ^ 2
      ≤ (1 / ((p : ℝ) ^ 4)) * (2 + (p : ℝ) ^ 2 * (25 * α ^ 4)) :=
        mul_le_mul_of_nonneg_left htotal (by positivity)
    _ = 2 / ((p : ℝ) ^ 4) + (25 / ((p : ℝ) ^ 2)) * α ^ 4 := by
        field_simp [ne_of_gt hpR]
    _ ≤ 2 * α ^ 4 + 3 * α ^ 4 := by
        have h1 : 2 / ((p : ℝ) ^ 4) ≤ 2 * α ^ 4 := by
          have hp_gt : (p : ℝ) - 1 ≤ (p : ℝ) := by linarith
          have hpow : ((p : ℝ) - 1) ^ 4 ≤ (p : ℝ) ^ 4 := pow_le_pow_left₀ (le_of_lt hp1R) hp_gt 4
          have hinv : 1 / (p : ℝ) ^ 4 ≤ 1 / ((p : ℝ) - 1) ^ 4 :=
            one_div_le_one_div_of_le (pow_pos hp1R 4) hpow
          have hα4 : α ^ 4 = 1 / ((p : ℝ) - 1) ^ 4 := by simp only [α, one_div, inv_pow]
          rw [hα4, show 2 / (p : ℝ) ^ 4 = 2 * (1 / (p : ℝ) ^ 4) by ring]
          linarith
        have h2 : 25 / ((p : ℝ) ^ 2) ≤ 3 := by
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
          rw [div_le_iff₀ (pow_pos hpR 2)]
          nlinarith
        have h2' : (25 / ((p : ℝ) ^ 2)) * α ^ 4 ≤ 3 * α ^ 4 :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
        linarith
    _ = 5 / ((p : ℝ) - 1) ^ 4 := by
        simp only [α, one_div, inv_pow]; ring

/-! ## Section 3: Siegel-Free `[SZ]` Wiring & Full Wiring into `V36aItem6.thm1_rough_of_siegel_bound` -/

lemma siegelCorrectedModel_none_eq_WQ0 (n x : ℕ) :
    siegelCorrectedModel n none x = WQ0 n x := rfl

/-- **Siegel-Free `[SZ]` Unconditional Wiring into `DigitSums.H1.V36a.Item6.thm1_rough_of_siegel_bound` (`PROVED`):**
In the Siegel-free regime `exc = fun _ => none`, `siegelCorrectedModel n none = WQ0 n` identically,
so any stretched-exponential Theorem 1a bound directly yields the `W_{Q₀}` super-polynomial bound
for every `B > 0` via Duet A's frozen `thm1_rough_of_siegel_bound`. -/
theorem thm_real_quad_siegel_free_wire (κ : ℝ)
    {c K₁ : ℝ} (hc : 0 < c) (hK₁ : 0 < K₁)
    (h1a : ∀ (n : ℕ), 1 ≤ n →
      ∀ (L U : ℕ), L ≤ U → U ≤ 2 ^ n →
      ∀ (a : ℝ) (l : Fin n → ℝ) (A : Fin n → Fin n → ℝ),
        ‖intervalExpAvg n L U
            (fun x => vonMangoldtC x - siegelCorrectedModel n none x) a l A‖
          ≤ K₁ * Real.exp (-(n : ℝ) ^ c))
    {B : ℝ} (hB : 0 < B) :
    ∃ K_B : ℝ, 0 < K_B ∧
      ∀ (n : ℕ), 1 ≤ n →
      ∀ (L U : ℕ), L ≤ U → U ≤ 2 ^ n →
      ∀ (a : ℝ) (l : Fin n → ℝ) (A : Fin n → Fin n → ℝ),
        ‖intervalExpAvg n L U (fun x => vonMangoldtC x - WQ0 n x) a l A‖
          ≤ K_B * (n : ℝ) ^ (-B) := by
  have hSW : ∀ (n : ℕ), 1 ≤ n →
      ∀ (L U : ℕ), L ≤ U → U ≤ 2 ^ n →
      ∀ (a : ℝ) (l : Fin n → ℝ) (A : Fin n → Fin n → ℝ),
        ‖intervalExpAvg n L U
            (fun x => siegelCorrectedModel n none x - (if false then WZ κ n x else WQ0 n x))
            a l A‖
          ≤ 1 * (n : ℝ) ^ (-B) := by
    intro n hn L U _ _ a l A
    have hzero : intervalExpAvg n L U
        (fun x => siegelCorrectedModel n none x - (if false then WZ κ n x else WQ0 n x))
        a l A = 0 := by
      unfold intervalExpAvg
      simp [siegelCorrectedModel_none_eq_WQ0]
    rw [hzero, norm_zero]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    positivity
  simpa using thm1_rough_of_siegel_bound κ false (fun _ => none) hc hK₁ h1a hB one_pos hSW

/-- **Full End-to-End Wiring into `DigitSums.H1.V36a.Item6.thm1_rough_of_siegel_bound` (`PROVED`):**
Combines:
1. Printed literature input `LengU3PrimeInput` (frozen in `DigitSums.H1.V36a.Item6`),
2. Stage 2–4 carry-decoupled `U³` transfer (sending `gowersU3Norm8 ≤ (K exp(-n^ρ))^8` to
   `‖intervalExpAvg n L U (Λ - Λ_S)‖ ≤ K₁ exp(-n^c)`), and
3. The Siegel / `Q₀ → Z₀` rough-sieve comparison bound `‖intervalExpAvg (Λ_S - W_Y)‖ ≤ K₂ n^(-B)`,
and wires them directly into Duet A's frozen `DigitSums.H1.V36a.Item6.thm1_rough_of_siegel_bound`. -/
theorem thm_real_quad_full_wire_into_v36a (κ : ℝ) (useZ : Bool)
    (hLeng : LengU3PrimeInput)
    (hStage24 : ∀ (ρ K : ℝ), 0 < ρ → 0 < K →
      ∀ (exc : ℕ → Option ((ℕ → ℂ) × ℝ)),
        (∀ n : ℕ, 1 ≤ n →
          gowersU3Norm8 (8 * 2 ^ n)
            (fun x => if 1 ≤ x ∧ x < 2 ^ n then
                vonMangoldtC x - siegelCorrectedModel n (exc n) x
              else 0)
            ≤ (K * Real.exp (-(n : ℝ) ^ ρ)) ^ 8) →
        ∃ c K₁ : ℝ, 0 < c ∧ 0 < K₁ ∧
          ∀ (n : ℕ), 1 ≤ n →
          ∀ (L U : ℕ), L ≤ U → U ≤ 2 ^ n →
          ∀ (a : ℝ) (l : Fin n → ℝ) (A : Fin n → Fin n → ℝ),
            ‖intervalExpAvg n L U
                (fun x => vonMangoldtC x - siegelCorrectedModel n (exc n) x) a l A‖
              ≤ K₁ * Real.exp (-(n : ℝ) ^ c))
    {B K₂ : ℝ} (hB : 0 < B) (hK₂ : 0 < K₂)
    (hSiegelRough : ∀ (exc : ℕ → Option ((ℕ → ℂ) × ℝ)),
      (∀ n : ℕ, 1 ≤ n →
        match exc n with
        | none => True
        | some (χ, σ) => (∀ x, ‖χ x‖ ≤ 1) ∧ 0 < σ ∧ σ < 1) →
      ∀ (n : ℕ), 1 ≤ n →
      ∀ (L U : ℕ), L ≤ U → U ≤ 2 ^ n →
      ∀ (a : ℝ) (l : Fin n → ℝ) (A : Fin n → Fin n → ℝ),
        ‖intervalExpAvg n L U
            (fun x => siegelCorrectedModel n (exc n) x - (if useZ then WZ κ n x else WQ0 n x))
            a l A‖
          ≤ K₂ * (n : ℝ) ^ (-B)) :
    ∃ K_B : ℝ, 0 < K_B ∧
      ∀ (n : ℕ), 1 ≤ n →
      ∀ (L U : ℕ), L ≤ U → U ≤ 2 ^ n →
      ∀ (a : ℝ) (l : Fin n → ℝ) (A : Fin n → Fin n → ℝ),
        ‖intervalExpAvg n L U
            (fun x => vonMangoldtC x - (if useZ then WZ κ n x else WQ0 n x)) a l A‖
          ≤ K_B * (n : ℝ) ^ (-B) := by
  obtain ⟨ρ, hρ, K, hK, hLeng_n⟩ := hLeng
  -- Choose the exceptional-character sequence exc(n) provided by LengU3PrimeInput
  let exc : ℕ → Option ((ℕ → ℂ) × ℝ) := fun n =>
    if h : 1 ≤ n then Classical.choose (hLeng_n n h) else none
  have hexc_spec : ∀ n : ℕ, 1 ≤ n →
      (match exc n with
        | none => True
        | some (χ, σ) => (∀ x, ‖χ x‖ ≤ 1) ∧ 0 < σ ∧ σ < 1) ∧
      gowersU3Norm8 (8 * 2 ^ n)
        (fun x => if 1 ≤ x ∧ x < 2 ^ n then
            vonMangoldtC x - siegelCorrectedModel n (exc n) x
          else 0)
        ≤ (K * Real.exp (-(n : ℝ) ^ ρ)) ^ 8 := by
    intro n hn
    simp only [exc, dif_pos hn]
    exact Classical.choose_spec (hLeng_n n hn)
  obtain ⟨c, K₁, hc, hK₁, h1a⟩ := hStage24 ρ K hρ hK exc (fun n hn => (hexc_spec n hn).2)
  have hSW := hSiegelRough exc (fun n hn => (hexc_spec n hn).1)
  exact thm1_rough_of_siegel_bound κ useZ exc hc hK₁ h1a hB hK₂ hSW

end RealQuadTransfer

#print axioms RealQuadTransfer.roughSieveWeight_mul_factor
#print axioms RealQuadTransfer.Q0Scale_le_ZScale
#print axioms RealQuadTransfer.centeredLocalRough_sum_zero
#print axioms RealQuadTransfer.local_wp_minus_one_u3_le
#print axioms RealQuadTransfer.thm_real_quad_siegel_free_wire
#print axioms RealQuadTransfer.thm_real_quad_full_wire_into_v36a
