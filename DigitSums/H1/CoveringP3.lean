import Mathlib
import DigitSums.H1.CoveringSpec
import DigitSums.H1.PrimeTransfer
import DigitSums.H1.LiouvilleSquares
import DigitSums.H1.SquareDiscard

/-!
# Proof of `thm:covering` (P3) from `prop:small-height` and `cor:low-digits-p3` from `(P3)` (`Q11230`)

Unconditional bridges with ZERO `sorry`, ZERO `admit`, ZERO custom `axiom`, ZERO `native_decide`:
1. `thm_covering_P3_of_small_height : Spec_prop_small_height → Spec_thm_covering_P3`
   Full assembly for all four arithmetic functions `f ∈ {Λ, μ, λ, 1_P}`:
   - `Λ, μ`: direct invocation of `Spec_prop_small_height` at `(η, c_ft)` with `β = 0`.
   - `1_P`: unconditional `DigitSums.H1.prime_transfer` (`Λ → 1_P`) on `[N, 2N]`.
   - `λ`: `DigitSums.H1.liouville_eq_sum` (`λ = μ * 1_□`), split at `D = N^{η/4}`:
     - Tail `e > D`: `DigitSums.H1.square_discard` (plus `q = 1` case when `1/2 ≤ Q < 1`).
     - Head `1 ≤ e ≤ D`: exact bijection `n = e² m` on `[N/e², 2N/e²]` for `(e, q) = 1`,
       reduced frequency `e² h'/s = h_e/s_e` with `s_e ≥ s/e²` and `Q² s_e ≤ (N/e²)^{1 - η/2}`,
       invoking `Spec_prop_small_height` at `(η/2, c_ft/2)` and summing `∑ 1/e ≤ 1 + log N`.
   - Period-`M` DFT expansion with `F̂(0) = 0` and triangle inequality over `1 ≤ h < M`.
2. `cor_low_digits_p3_of_P3 : Spec_thm_covering_P3 → Spec_cor_low_digits_p3`
   Full derivation of low-order digit blocks below `1/2` from `(P3)`:
   - Factorized DFT `F̂(h) = ĝ(h) · D_B(h)`, vanishing on `b^m ∣ h`.
   - `p`-adic valuation lower bound `M / gcd(h, M) ≥ b^{j₀ · c_min(b)}` for `b^m ∤ h`.
   - Parseval + geometric-series `ℓ¹` bound `∑ ‖F̂(h)‖ ≤ √(b^m) (3 + log(b^{j₀}))`.
   - `1/2`-rescaling to satisfy `‖F'‖ ≤ 1` in `Spec_thm_covering_P3`.
3. `cor_low_digits_p3_of_small_height : Spec_prop_small_height → Spec_cor_low_digits_p3`
4. `covering_P3_nonvacuity`: concrete witness verifying non-vacuity of the parameter ranges.
-/

set_option linter.style.longLine false
set_option linter.style.openClassical false

open Finset Real Complex
open scoped BigOperators Classical

noncomputable section

namespace DigitSums.H1.Covering

open DigitSums.H1.Spec
open DigitSums.H1.SpecHeadline

/-! ## 1. Character & DFT Primitives on `ℤ / Mℤ` -/

private lemma e_zero_p3 : e 0 = 1 := by simp [e]

private lemma e_add_p3 (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private lemma e_int_p3 (z : ℤ) : e (z : ℝ) = 1 := by
  unfold e
  have h : (2 * ↑Real.pi * Complex.I * ((z : ℝ) : ℂ)) = (z : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I z

private lemma e_nat_mul_p3 (n : ℕ) (x : ℝ) : e ((n : ℝ) * x) = (e x) ^ n := by
  induction n with
  | zero => simp [e_zero_p3]
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, e_add_p3, ih, pow_succ]

private lemma norm_e_p3 (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  have : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

private lemma conj_e_p3 (x : ℝ) : starRingEnd ℂ (e x) = e (-x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]

private lemma norm_e_sub_one_p3 (x : ℝ) : ‖e x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  unfold e
  have h : Complex.exp (2 * ↑Real.pi * Complex.I * ↑x) - 1 =
      Complex.exp (↑(Real.pi * x) * Complex.I) *
        (Complex.exp (↑(Real.pi * x) * Complex.I) - Complex.exp (↑(-(Real.pi * x)) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · congr 1; push_cast; ring
    · have : (↑(Real.pi * x) * Complex.I + ↑(-(Real.pi * x)) * Complex.I : ℂ) = 0 := by
        push_cast; ring
      rw [this, Complex.exp_zero]
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsin : Complex.exp (↑(Real.pi * x) * Complex.I) - Complex.exp (↑(-(Real.pi * x)) * Complex.I) =
      2 * Complex.I * ↑(Real.sin (Real.pi * x)) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hsin, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  simp

private lemma four_mul_dnint_le_norm_e_sub_one_p3 (x : ℝ) : 4 * dnint x ≤ ‖e x - 1‖ := by
  rw [norm_e_sub_one_p3]
  set k : ℤ := round x
  set y : ℝ := x - k
  have hy_abs : |y| ≤ 1 / 2 := abs_sub_round x
  have hsin_eq : |Real.sin (Real.pi * x)| = |Real.sin (Real.pi * y)| := by
    have hx : Real.pi * x = Real.pi * y + k * Real.pi := by simp [y]; ring
    rw [hx, Real.sin_add_int_mul_pi]
    simp [abs_mul]
  rw [hsin_eq]
  have hsin_lb : 2 * |y| ≤ |Real.sin (Real.pi * y)| := by
    have h1 : Real.pi * |y| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have h2 : 0 ≤ Real.pi * |y| := by positivity
    have h3 : (2 / Real.pi) * (Real.pi * |y|) ≤ Real.sin (Real.pi * |y|) :=
      Real.mul_le_sin h2 h1
    have h4 : (2 / Real.pi) * (Real.pi * |y|) = 2 * |y| := by
      field_simp [Real.pi_ne_zero]
    rw [h4] at h3
    have h5 : Real.sin (Real.pi * |y|) = |Real.sin (Real.pi * y)| := by
      rcases le_or_gt 0 y with hy0 | hy0
      · have hy_le : y ≤ 1 / 2 := by rwa [abs_of_nonneg hy0] at hy_abs
        rw [abs_of_nonneg hy0, abs_of_nonneg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      · have hpos : 0 < Real.pi * (-y) := by nlinarith [Real.pi_pos]
        have hlt : Real.pi * (-y) < Real.pi := by
          have : -y ≤ 1 / 2 := by rw [abs_of_neg hy0] at hy_abs; exact hy_abs
          nlinarith [Real.pi_pos]
        have hsin_pos : 0 < Real.sin (Real.pi * (-y)) := Real.sin_pos_of_pos_of_lt_pi hpos hlt
        have hsin_neg : Real.sin (Real.pi * y) < 0 := by
          rw [mul_neg, Real.sin_neg] at hsin_pos; linarith
        rw [abs_of_neg hy0, mul_neg, Real.sin_neg, abs_of_neg hsin_neg]
    linarith
  have : dnint x = |y| := rfl
  linarith

private lemma sum_e_orth_p3 (P : ℕ) (hP : 1 ≤ P) (z : ℤ) :
    ∑ n ∈ range P, e ((z : ℝ) * (n : ℝ) / (P : ℝ)) = if (P : ℤ) ∣ z then (P : ℂ) else 0 := by
  have hP0 : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrew : ∀ n : ℕ, e ((z : ℝ) * (n : ℝ) / (P : ℝ)) = (e ((z : ℝ) / (P : ℝ))) ^ n := by
    intro n
    rw [← e_nat_mul_p3]
    congr 1; ring
  simp_rw [hrew]
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    have h1 : e ((P : ℝ) * (k : ℝ) / (P : ℝ)) = 1 := by
      have : (P : ℝ) * (k : ℝ) / (P : ℝ) = (k : ℝ) := by field_simp [hP0]
      rw [this, e_int_p3]
    push_cast; simp [h1]
  · have hne : e ((z : ℝ) / (P : ℝ)) ≠ 1 := by
      intro heq
      have h0 : ‖e ((z : ℝ) / (P : ℝ)) - 1‖ = 0 := by rw [heq, sub_self, norm_zero]
      have hdn : dnint ((z : ℝ) / (P : ℝ)) = 0 := by
        have := four_mul_dnint_le_norm_e_sub_one_p3 ((z : ℝ) / (P : ℝ))
        have hnn : 0 ≤ dnint ((z : ℝ) / (P : ℝ)) := abs_nonneg _
        linarith
      have hround : (z : ℝ) / (P : ℝ) = (round ((z : ℝ) / (P : ℝ)) : ℤ) := by
        unfold dnint at hdn
        exact sub_eq_zero.mp (abs_eq_zero.mp hdn)
      have hz : (z : ℝ) = (P : ℝ) * (round ((z : ℝ) / (P : ℝ)) : ℤ) := by
        rw [div_eq_iff hP0] at hround; linarith
      have hz' : z = (P : ℤ) * round ((z : ℝ) / (P : ℝ)) := by exact_mod_cast hz
      exact hdvd ⟨round ((z : ℝ) / (P : ℝ)), hz'⟩
    rw [geom_sum_eq hne, ← e_nat_mul_p3]
    have hPmul : (P : ℝ) * ((z : ℝ) / (P : ℝ)) = (z : ℝ) := by field_simp [hP0]
    rw [hPmul, e_int_p3, sub_self, zero_div]

private lemma dftOn_expand (M : ℕ) (hM : 1 ≤ M) (F : ℕ → ℂ) (hF : ∀ n, F n = F (n % M)) (n : ℕ) :
    F n = ∑ h ∈ range M, dftOn M F h * e ((h : ℝ) * (n : ℝ) / (M : ℝ)) := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [dftOn, mul_assoc, ← Finset.mul_sum]
  have hswap :
      ∑ h ∈ range M, (∑ k ∈ range M, F k * e (-((h : ℝ) * (k : ℝ) / (M : ℝ)))) *
          e ((h : ℝ) * (n : ℝ) / (M : ℝ)) =
      ∑ k ∈ range M, F k * ∑ h ∈ range M, e ((((n : ℤ) - (k : ℤ) : ℤ) : ℝ) * (h : ℝ) / (M : ℝ)) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun h _ => ?_
    rw [mul_assoc, ← e_add_p3]
    congr 2; push_cast; ring
  rw [hswap]
  have horth : ∀ k ∈ range M,
      ∑ h ∈ range M, e ((((n : ℤ) - (k : ℤ) : ℤ) : ℝ) * (h : ℝ) / (M : ℝ)) =
        if k = n % M then (M : ℂ) else 0 := by
    intro k hk
    rw [sum_e_orth_p3 M hM ((n : ℤ) - (k : ℤ))]
    have hklt : k < M := Finset.mem_range.mp hk
    have hiff : ((M : ℤ) ∣ (n : ℤ) - (k : ℤ)) ↔ k = n % M := by
      constructor
      · intro ⟨t, ht⟩
        have hmod : (n : ℤ) % (M : ℤ) = (k : ℤ) % (M : ℤ) := by
          have : (n : ℤ) = (k : ℤ) + (M : ℤ) * t := by linarith
          rw [this, Int.add_mul_emod_self_left]
        have hkmod : (k : ℤ) % (M : ℤ) = (k : ℤ) := Int.emod_eq_of_lt (by positivity) (by omega)
        rw [hkmod] at hmod
        exact_mod_cast hmod.symm
      · intro hk_eq
        refine ⟨(n / M : ℕ), ?_⟩
        have hdiv := Nat.div_add_mod n M
        omega
    by_cases hcond : k = n % M
    · rw [if_pos (hiff.mpr hcond), if_pos hcond]
    · rw [if_neg (mt hiff.mp hcond), if_neg hcond]
  have hsum :
      ∑ k ∈ range M, F k * ∑ h ∈ range M, e ((((n : ℤ) - (k : ℤ) : ℤ) : ℝ) * (h : ℝ) / (M : ℝ)) =
      F (n % M) * (M : ℂ) := by
    trans ∑ k ∈ range M, if k = n % M then F k * (M : ℂ) else 0
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [horth k hk]; split_ifs <;> simp
    · rw [Finset.sum_ite_eq' (range M) (n % M) (fun k => F k * (M : ℂ))]
      simp [Nat.mod_lt n (by omega : 0 < M)]
  rw [hsum, ← hF n]
  field_simp [hM0]

private lemma log_le_rpow_div_p3 {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    Real.log x ≤ x ^ δ / δ := by
  have hxpos : 0 < x := by linarith
  have h1 : Real.log (x ^ δ) ≤ x ^ δ - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos δ)
  rw [Real.log_rpow hxpos] at h1
  rw [le_div_iff₀ hδ]
  linarith

private lemma harmonic_le_one_add_log_p3 (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (m : ℝ) := by
  induction m with
  | zero => omega
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn1 : 1 ≤ n := by omega
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      have hlog : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have h1 : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) =
            -Real.log ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
          rw [Real.log_div hn_pos.ne' (by positivity)]; ring
        rw [h1]
        have hle := Real.log_le_sub_one_of_pos (div_pos hn_pos (by positivity : (0 : ℝ) < (n + 1 : ℕ)))
        have hsub : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -(1 / ((n + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        linarith
      linarith [ih hn1]

/-! ## 2. Liouville `e²`-Splitting & Single-Frequency Bound from `prop:small-height` -/

private lemma liouville_eq_sum_sqrt (n M : ℕ) (hn1 : 1 ≤ n) (hnM : n ≤ M) :
    liouville n = ∑ e ∈ Finset.Icc 1 (Nat.sqrt M),
      if e ^ 2 ∣ n then moebiusC (n / e ^ 2) else 0 := by
  rw [DigitSums.H1.liouville_eq_sum n hn1]
  have hmap :
      ∑ d ∈ n.divisors.filter (fun d => IsSquare d), (ArithmeticFunction.moebius (n / d) : ℂ) =
      ∑ e ∈ (Finset.Icc 1 (Nat.sqrt M)).filter (fun e => e ^ 2 ∣ n),
        (ArithmeticFunction.moebius (n / e ^ 2) : ℂ) := by
    refine (Finset.sum_bij (fun e _ => e ^ 2) ?_ ?_ ?_ ?_).symm
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_Icc] at he
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨he.2, by omega⟩, ⟨e, by ring⟩⟩
    · intro e₁ _ e₂ _ hsq
      nlinarith
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨hdn, _⟩, ⟨e, rfl⟩⟩ := hd
      have he_pos : 1 ≤ e := by
        by_contra h0
        have he0 : e = 0 := by omega
        subst he0; simp at hdn; omega
      have he2_le : e * e ≤ M := (Nat.le_of_dvd (by omega) hdn).trans hnM
      have he_le : e ≤ Nat.sqrt M := Nat.le_sqrt.mpr he2_le
      refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he_pos, he_le⟩, ?_⟩, by ring⟩
      simpa [sq] using hdn
    · intro e _; rfl
  rw [hmap, Finset.sum_filter]
  rfl

private lemma coprime_sq_inv_exists {e q a : ℕ} (hq : 1 ≤ q) (heq : Nat.Coprime e q)
    (haq : Nat.Coprime a q) :
    ∃ b : ℕ, Nat.Coprime b q ∧ e ^ 2 * b ≡ a [MOD q] := by
  have he2q : Nat.Coprime (e ^ 2) q := heq.pow_left 2
  haveI : NeZero q := ⟨by omega⟩
  set u : (ZMod q)ˣ := ZMod.unitOfCoprime (e ^ 2) he2q
  set b : ℕ := ((u⁻¹ * (a : ZMod q) : ZMod q)).val
  have hmod : e ^ 2 * b ≡ a [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    have hb_cast : (b : ZMod q) = (u⁻¹ : ZMod q) * (a : ZMod q) := ZMod.natCast_zmod_val _
    have hu_cast : (e : ZMod q) ^ 2 = (u : ZMod q) := by
      have h1 : ((e ^ 2 : ℕ) : ZMod q) = (u : ZMod q) := by simp [u, ZMod.coe_unitOfCoprime]
      simpa using h1
    rw [hb_cast, hu_cast, ← mul_assoc]; simp
  have hcop_b : Nat.Coprime b q := by
    have hcop_prod : Nat.Coprime (e ^ 2 * b) q := by
      rw [Nat.Coprime, Nat.ModEq.gcd_eq hmod]; exact haq
    exact (Nat.coprime_mul_iff_left.mp hcop_prod).2
  exact ⟨b, hcop_b, hmod⟩

private lemma square_discard_half_ge (N Q D : ℝ) (hN : 2 ≤ N) (hQ : 1 / 2 ≤ Q) (hD : 1 ≤ D)
    (a : ℕ → ℕ) (ha : ∀ q, Nat.Coprime (a q) q) :
    (∑ q ∈ dyadic Q, ∑ e ∈ (Finset.Icc 1 ⌊Real.sqrt (2 * N)⌋₊).filter (fun e : ℕ => D < e),
        (((Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊).filter (fun n : ℕ => e ^ 2 ∣ n ∧ n ≡ a q [MOD q])).card : ℝ))
      ≤ 4 * N / D + 2 * Q * Real.sqrt (2 * N) + 2 * Real.sqrt (2 * N) := by
  by_cases hQ1 : 1 ≤ Q
  · exact DigitSums.H1.square_discard N Q D (by linarith) hQ1 hD a ha
  · push_neg at hQ1
    have hflQ : ⌊Q⌋₊ = 0 := Nat.floor_eq_zero.mpr hQ1
    have hfl2Q : ⌊2 * Q⌋₊ = 1 := by
      apply (Nat.floor_eq_iff (by linarith)).mpr
      push_cast; constructor <;> linarith
    have hdyad : dyadic Q = {1} := by
      unfold dyadic
      rw [hflQ, hfl2Q]
      ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    rw [hdyad, Finset.sum_singleton]
    have hS : 0 ≤ Real.sqrt (2 * N) := Real.sqrt_nonneg _
    have hcd : (((Finset.Icc 1 ⌊Real.sqrt (2 * N)⌋₊).filter (fun e : ℕ => D < e)).card : ℝ) ≤
        Real.sqrt (2 * N) := by
      have h1 := Finset.card_filter_le (Finset.Icc 1 ⌊Real.sqrt (2 * N)⌋₊) (fun e : ℕ => D < e)
      have h2 : (Finset.Icc 1 ⌊Real.sqrt (2 * N)⌋₊).card = ⌊Real.sqrt (2 * N)⌋₊ := by simp
      exact le_trans (by exact_mod_cast h1.trans h2.le) (Nat.floor_le hS)
    calc ∑ e ∈ (Finset.Icc 1 ⌊Real.sqrt (2 * N)⌋₊).filter (fun e : ℕ => D < e),
            (((Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊).filter (fun n : ℕ => e ^ 2 ∣ n ∧ n ≡ a 1 [MOD 1])).card : ℝ)
        ≤ ∑ e ∈ (Finset.Icc 1 ⌊Real.sqrt (2 * N)⌋₊).filter (fun e : ℕ => D < e),
            (N * ((1 : ℝ) / (e : ℝ) ^ 2) + 2) := by
          refine Finset.sum_le_sum fun e he => ?_
          have he1 : 0 < e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
          have hcls := DigitSums.H1.SquareDiscard_aux_class N (by linarith) 1 e (by norm_num) he1 (a 1) (ha 1)
          have heq : N / ((e : ℝ) ^ 2 * (1 : ℕ)) = N * ((1 : ℝ) / (e : ℝ) ^ 2) := by push_cast; ring
          linarith
      _ = N * (∑ e ∈ (Finset.Icc 1 ⌊Real.sqrt (2 * N)⌋₊).filter (fun e : ℕ => D < e),
            (1 : ℝ) / (e : ℝ) ^ 2) +
          2 * (((Finset.Icc 1 ⌊Real.sqrt (2 * N)⌋₊).filter (fun e : ℕ => D < e)).card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_comm _ (2 : ℝ)]
      _ ≤ N * (2 / D) + 2 * Real.sqrt (2 * N) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left
              (DigitSums.H1.SquareDiscard_aux_tail D hD _) (by linarith)
          · linarith
      _ ≤ 4 * N / D + 2 * Q * Real.sqrt (2 * N) + 2 * Real.sqrt (2 * N) := by
          have hND : 0 ≤ N / D := by positivity
          have hQS : 0 ≤ 2 * Q * Real.sqrt (2 * N) := by positivity
          have : N * (2 / D) = 2 * (N / D) := by ring
          have : 4 * N / D = 4 * (N / D) := by ring
          linarith

private lemma single_freq_liouville_of_small_height (hSH : Spec_prop_small_height)
    {θ σ₀ σ₁ : ℝ} (hθ1 : 4 / 9 ≤ θ) (hθ2 : θ < 1 / 2)
    (hσ0 : 0 < σ₀) (hσ01 : σ₀ < σ₁) (hσ1 : σ₁ < 1 - 2 * θ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (N Q : ℝ), 2 ≤ N → 1 / 2 ≤ Q → Q ≤ N ^ θ →
      ∀ (h : ℤ) (s : ℕ), 1 ≤ s → Nat.Coprime h.natAbs s →
        N ^ σ₀ ≤ (s : ℝ) → (s : ℝ) ≤ N ^ σ₁ →
      ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) →
      ∀ (L U : ℕ → ℝ), (∀ q, N ≤ L q ∧ U q ≤ 2 * N) →
        SfChoice liouville N Q ((h : ℝ) / (s : ℝ)) a L U ≤ K * N ^ (1 - cft θ σ₀ σ₁) := by
  set η : ℝ := 1 - 2 * θ - σ₁
  set c : ℝ := cft θ σ₀ σ₁
  have hη_pos : 0 < η := by simp only [η]; linarith
  have hη_lt : η < 1 / 9 := by simp only [η]; linarith
  have hc_pos : 0 < c := by
    simp only [c, cft]
    exact mul_pos (by norm_num) (lt_min (by linarith) (by linarith))
  have hc_le_σ : 2 * c ≤ σ₀ / 2 := by
    simp only [c, cft]
    linarith [min_le_left (σ₀ / 2) ((1 - 2 * θ - σ₁) / 32)]
  have hc_le_η : 2 * c ≤ η / 32 := by
    simp only [c, cft, η]
    linarith [min_le_right (σ₀ / 2) ((1 - 2 * θ - σ₁) / 32)]
  obtain ⟨K1, hK1_pos, hK1⟩ := hSH (η / 2) (c / 2) (by linarith) (by linarith) (by linarith)
  set Clog : ℝ := 1 + 1 / (c / 2)
  set Khead : ℝ := 2 * K1 * Clog
  set Ktail : ℝ := 4 + 4 * Real.sqrt 2
  set Ksmall : ℝ := 200
  set K : ℝ := max (Khead + Ktail) Ksmall
  have hClog_pos : 0 < Clog := by simp only [Clog]; positivity
  have hK_pos : 0 < K := lt_of_lt_of_le (by norm_num : (0 : ℝ) < Ksmall) (le_max_right _ _)
  refine ⟨K, hK_pos, ?_⟩
  intro N Q hN hQ hQ_le h s hs hcop hs0 hs1 a ha L U hLU
  have hNpos : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  by_cases hN4 : N < 4
  · -- Small N ∈ [2, 4): trivial bound
    have hcardQ : ((dyadic Q).card : ℝ) ≤ 2 * Q + 1 := by
      unfold dyadic; rw [Nat.card_Ioc]
      have hle : ⌊2 * Q⌋₊ - ⌊Q⌋₊ ≤ ⌊2 * Q⌋₊ := Nat.sub_le _ _
      calc ((⌊2 * Q⌋₊ - ⌊Q⌋₊ : ℕ) : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ) := by exact_mod_cast hle
        _ ≤ 2 * Q := Nat.floor_le (by linarith)
        _ ≤ 2 * Q + 1 := by linarith
    have hQ_le_4 : Q ≤ 4 := by
      calc Q ≤ N ^ θ := hQ_le
        _ ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        _ = N := Real.rpow_one N
        _ ≤ 4 := hN4.le
    have hIcc_card : ((Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊).card : ℝ) ≤ 2 * N + 1 := by
      rw [Nat.card_Icc]
      have hle : ⌊2 * N⌋₊ + 1 - ⌈N⌉₊ ≤ ⌊2 * N⌋₊ + 1 := Nat.sub_le _ _
      calc ((⌊2 * N⌋₊ + 1 - ⌈N⌉₊ : ℕ) : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) + 1 := by exact_mod_cast hle
        _ ≤ 2 * N + 1 := by linarith [Nat.floor_le (by linarith : 0 ≤ 2 * N)]
    have htriv : SfChoice liouville N Q ((h : ℝ) / (s : ℝ)) a L U ≤ (2 * Q + 1) * (2 * N + 1) := by
      unfold SfChoice
      calc ∑ q ∈ dyadic Q,
              ‖∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
                if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] then liouville n * Spec.e (((h : ℝ) / (s : ℝ)) * n) else 0‖
          ≤ ∑ _q ∈ dyadic Q, (2 * N + 1) := by
            refine Finset.sum_le_sum fun q _ => ?_
            calc ‖∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
                    if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] then liouville n * Spec.e (((h : ℝ) / (s : ℝ)) * n) else 0‖
                ≤ ∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
                    ‖if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] then liouville n * Spec.e (((h : ℝ) / (s : ℝ)) * n) else 0‖ :=
                  norm_sum_le _ _
              _ ≤ ∑ _n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊, (1 : ℝ) := by
                  refine Finset.sum_le_sum fun n _ => ?_
                  split_ifs
                  · rw [norm_mul, norm_e_p3, mul_one]; unfold liouville; simp
                  · simp
              _ = ((Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊).card : ℝ) := by simp
              _ ≤ 2 * N + 1 := hIcc_card
        _ = ((dyadic Q).card : ℝ) * (2 * N + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * Q + 1) * (2 * N + 1) := mul_le_mul_of_nonneg_right hcardQ (by linarith)
    have h1_le_Nr : 1 ≤ N ^ (1 - c) := Real.one_le_rpow hN1 (by linarith)
    have hKsm : Ksmall ≤ K := le_max_right _ _
    have hprod : (2 * Q + 1) * (2 * N + 1) ≤ 81 := by nlinarith
    have h81 : (81 : ℝ) ≤ K * N ^ (1 - c) := by
      calc (81 : ℝ) ≤ Ksmall * 1 := by norm_num [Ksmall]
        _ ≤ K * N ^ (1 - c) := mul_le_mul hKsm h1_le_Nr (by norm_num) hK_pos.le
    linarith
  · -- Main regime: N ≥ 4
    push_neg at hN4
    set D : ℝ := N ^ (η / 4)
    have hD1 : 1 ≤ D := Real.one_le_rpow hN1 (by positivity)
    set R : ℕ := ⌊Real.sqrt (2 * N)⌋₊
    have hR_eq : Nat.sqrt ⌊2 * N⌋₊ ≤ R := by
      apply Nat.le_floor
      have h1 : (Nat.sqrt ⌊2 * N⌋₊ : ℝ) ≤ Real.sqrt (⌊2 * N⌋₊ : ℝ) := Real.nat_sqrt_le_real_sqrt
      have h2 : Real.sqrt (⌊2 * N⌋₊ : ℝ) ≤ Real.sqrt (2 * N) := Real.sqrt_le_sqrt (Nat.floor_le (by linarith))
      exact h1.trans h2
    have hR_ge : ∀ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
        liouville n = ∑ e ∈ Finset.Icc 1 R, if e ^ 2 ∣ n then moebiusC (n / e ^ 2) else 0 := by
      intro n hn
      have hn1 : 1 ≤ n := by
        have hN_le : N ≤ (n : ℝ) := (Nat.le_ceil N).trans (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
        exact_mod_cast (by linarith : (1 : ℝ) ≤ n)
      have hnM : n ≤ ⌊2 * N⌋₊ := (Finset.mem_Icc.mp hn).2
      rw [liouville_eq_sum_sqrt n ⌊2 * N⌋₊ hn1 hnM]
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right hR_eq) ?_
      intro e he hnot
      rw [Finset.mem_Icc] at he hnot
      have he_gt : Nat.sqrt ⌊2 * N⌋₊ < e := by omega
      have hnot_dvd : ¬ e ^ 2 ∣ n := by
        intro hdvd
        have hle : e ^ 2 ≤ ⌊2 * N⌋₊ := (Nat.le_of_dvd (by omega) hdvd).trans hnM
        have : e ≤ Nat.sqrt ⌊2 * N⌋₊ := Nat.le_sqrt.mpr (by simpa [sq] using hle)
        omega
      simp [hnot_dvd]
    -- Split e ∈ Icc 1 R into Head (e ≤ D) and Tail (D < e)
    set Head := (Finset.Icc 1 R).filter (fun e : ℕ => (e : ℝ) ≤ D)
    set Tail := (Finset.Icc 1 R).filter (fun e : ℕ => D < (e : ℝ))
    have hsplit_q : ∀ q ∈ dyadic Q,
        ‖∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
            if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] then liouville n * Spec.e (((h : ℝ) / (s : ℝ)) * n) else 0‖ ≤
        (∑ e ∈ Head,
          ‖∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
            if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] ∧ e ^ 2 ∣ n then
              moebiusC (n / e ^ 2) * Spec.e (((h : ℝ) / (s : ℝ)) * n) else 0‖) +
        (∑ e ∈ Tail,
          (((Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊).filter (fun n : ℕ => e ^ 2 ∣ n ∧ n ≡ a q [MOD q])).card : ℝ)) := by
      intro q _
      have hrew :
          (∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
            if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] then liouville n * Spec.e (((h : ℝ) / (s : ℝ)) * n) else 0) =
          (∑ e ∈ Head, ∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
            if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] ∧ e ^ 2 ∣ n then
              moebiusC (n / e ^ 2) * Spec.e (((h : ℝ) / (s : ℝ)) * n) else 0) +
          (∑ e ∈ Tail, ∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
            if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] ∧ e ^ 2 ∣ n then
              moebiusC (n / e ^ 2) * Spec.e (((h : ℝ) / (s : ℝ)) * n) else 0) := by
        have h1 : ∀ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
            (if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] then liouville n * Spec.e (((h : ℝ) / (s : ℝ)) * n) else 0) =
            ∑ e ∈ Finset.Icc 1 R,
              if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] ∧ e ^ 2 ∣ n then
                moebiusC (n / e ^ 2) * Spec.e (((h : ℝ) / (s : ℝ)) * n) else 0 := by
          intro n hn
          rw [hR_ge n hn]
          by_cases hcnd : L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q]
          · rw [if_pos hcnd, Finset.sum_mul]
            refine Finset.sum_congr rfl fun e _ => ?_
            by_cases hdvd : e ^ 2 ∣ n <;> simp [hcnd, hdvd]
          · rw [if_neg hcnd]
            symm; refine Finset.sum_eq_zero fun e _ => ?_
            have : ¬ (L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] ∧ e ^ 2 ∣ n) := fun h' =>
              hcnd ⟨h'.1, h'.2.1, h'.2.2.1⟩
            rw [if_neg this]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 R) (fun e : ℕ => (e : ℝ) ≤ D)
          (fun e => ∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
            if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] ∧ e ^ 2 ∣ n then
              moebiusC (n / e ^ 2) * Spec.e (((h : ℝ) / (s : ℝ)) * n) else 0)).symm
        simpa only [Head, Tail, not_le] using hpart
      rw [hrew]
      refine (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
      calc ‖∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
              if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] ∧ e ^ 2 ∣ n then
                moebiusC (n / e ^ 2) * Spec.e (((h : ℝ) / (s : ℝ)) * n) else 0‖
          ≤ ∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
              ‖if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] ∧ e ^ 2 ∣ n then
                moebiusC (n / e ^ 2) * Spec.e (((h : ℝ) / (s : ℝ)) * n) else 0‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
              if e ^ 2 ∣ n ∧ n ≡ a q [MOD q] then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun n _ => ?_
            by_cases h1 : L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] ∧ e ^ 2 ∣ n
            · rw [if_pos h1, if_pos ⟨h1.2.2.2, h1.2.2.1⟩, norm_mul, norm_e_p3, mul_one]
              unfold moebiusC
              by_cases hsf : Squarefree (n / e ^ 2)
              · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
              · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp
            · rw [if_neg h1, norm_zero]; split_ifs <;> norm_num
        _ = (((Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊).filter (fun n : ℕ => e ^ 2 ∣ n ∧ n ≡ a q [MOD q])).card : ℝ) := by
            rw [Finset.sum_boole]
    -- Bound the Tail sum using square_discard_half_ge
    have hTail_bd :
        (∑ q ∈ dyadic Q, ∑ e ∈ Tail,
          (((Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊).filter (fun n : ℕ => e ^ 2 ∣ n ∧ n ≡ a q [MOD q])).card : ℝ)) ≤
        Ktail * N ^ (1 - c) := by
      have hsd := square_discard_half_ge N Q D hN hQ hD1 a ha
      have hND : N / D ≤ N ^ (1 - c) := by
        calc N / D = N ^ (1 : ℝ) * N ^ (-(η / 4)) := by
              rw [Real.rpow_one, Real.rpow_neg hNpos.le, div_eq_mul_inv]
          _ = N ^ (1 - η / 4) := by rw [← Real.rpow_add hNpos]; ring_nf
          _ ≤ N ^ (1 - c) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have hQsqrt : (2 * Q + 2) * Real.sqrt (2 * N) ≤ 4 * Real.sqrt 2 * N ^ (1 - c) := by
        have h1_le_Nth : 1 ≤ N ^ θ := Real.one_le_rpow hN1 (by linarith)
        have h2Q2 : 2 * Q + 2 ≤ 4 * N ^ θ := by linarith
        have hsqrt_eq : Real.sqrt (2 * N) = Real.sqrt 2 * N ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow N]
        calc (2 * Q + 2) * Real.sqrt (2 * N)
            ≤ (4 * N ^ θ) * (Real.sqrt 2 * N ^ (1 / 2 : ℝ)) := by
              rw [hsqrt_eq]; exact mul_le_mul_of_nonneg_right h2Q2 (by positivity)
          _ = 4 * Real.sqrt 2 * (N ^ θ * N ^ (1 / 2 : ℝ)) := by ring
          _ = 4 * Real.sqrt 2 * N ^ (θ + 1 / 2) := by rw [← Real.rpow_add hNpos]
          _ ≤ 4 * Real.sqrt 2 * N ^ (1 - c) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      calc _ ≤ 4 * N / D + 2 * Q * Real.sqrt (2 * N) + 2 * Real.sqrt (2 * N) := hsd
        _ = 4 * (N / D) + (2 * Q + 2) * Real.sqrt (2 * N) := by ring
        _ ≤ 4 * N ^ (1 - c) + 4 * Real.sqrt 2 * N ^ (1 - c) := by linarith
        _ = Ktail * N ^ (1 - c) := by simp [Ktail]; ring
    -- Bound the Head sum term-by-term via Spec_prop_small_height at (η/2, c/2)
    have hHead_per_e : ∀ e ∈ Head,
        (∑ q ∈ dyadic Q,
          ‖∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
            if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] ∧ e ^ 2 ∣ n then
              moebiusC (n / e ^ 2) * Spec.e (((h : ℝ) / (s : ℝ)) * n) else 0‖) ≤
        2 * K1 * ((1 : ℝ) / (e : ℝ)) * N ^ (1 - 3 * c / 2) := by
      intro e he
      have he_mem := Finset.mem_filter.mp he
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp he_mem.1).1
      have he_le_D : (e : ℝ) ≤ D := he_mem.2
      have he_pos : (0 : ℝ) < e := Nat.cast_pos.mpr (by omega)
      have he2_pos : (0 : ℝ) < (e : ℝ) ^ 2 := by positivity
      set Ne : ℝ := N / (e : ℝ) ^ 2
      have hNe_pos : 0 < Ne := div_pos hNpos he2_pos
      have he2_le : (e : ℝ) ^ 2 ≤ N ^ (η / 2) := by
        calc (e : ℝ) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ he_pos.le he_le_D 2
          _ = (N ^ (η / 4)) ^ (2 : ℝ) := by norm_cast
          _ = N ^ (η / 2) := by rw [← Real.rpow_mul hNpos.le]; congr 1; ring
      have hNe_ge2 : 2 ≤ Ne := by
        have h1 : N ^ (1 - η / 2) ≤ Ne := by
          rw [le_div_iff₀ he2_pos]
          calc N ^ (1 - η / 2) * (e : ℝ) ^ 2 ≤ N ^ (1 - η / 2) * N ^ (η / 2) :=
                mul_le_mul_of_nonneg_left he2_le (Real.rpow_nonneg hNpos.le _)
            _ = N ^ (1 : ℝ) := by rw [← Real.rpow_add hNpos]; congr 1; ring
            _ = N := Real.rpow_one N
        have h2 : (2 : ℝ) ≤ N ^ (1 - η / 2) := by
          calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
                rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
                norm_num
            _ ≤ N ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hN4 (by norm_num)
            _ ≤ N ^ (1 - η / 2) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        exact h2.trans h1
      -- Construct (ae, Le, Ue) on dyadic Q
      have hex_ae : ∀ q : ℕ, ∃ b : ℕ, Nat.Coprime b q ∧
          (1 ≤ q → Nat.Coprime e q → e ^ 2 * b ≡ a q [MOD q]) := by
        intro q
        by_cases hq : 1 ≤ q ∧ Nat.Coprime e q
        · obtain ⟨b, hbcop, hbmod⟩ := coprime_sq_inv_exists hq.1 hq.2 (ha q)
          exact ⟨b, hbcop, fun _ _ => hbmod⟩
        · exact ⟨1, Nat.coprime_one_left q, fun h1 h2 => absurd ⟨h1, h2⟩ hq⟩
      choose ae hae_cop hae_mod using hex_ae
      let Le : ℕ → ℝ := fun q => if Nat.Coprime e q then L q / (e : ℝ) ^ 2 else 2 * Ne
      let Ue : ℕ → ℝ := fun q => if Nat.Coprime e q then U q / (e : ℝ) ^ 2 else Ne
      have hLUe : ∀ q, Ne ≤ Le q ∧ Ue q ≤ 2 * Ne := by
        intro q
        by_cases hcop_eq : Nat.Coprime e q
        · simp only [Le, Ue, if_pos hcop_eq]
          exact ⟨div_le_div_of_nonneg_right (hLU q).1 he2_pos.le,
            by rw [show 2 * Ne = (2 * N) / (e : ℝ) ^ 2 by simp [Ne]; ring]
               exact div_le_div_of_nonneg_right (hLU q).2 he2_pos.le⟩
        · simp only [Le, Ue, if_neg hcop_eq]
          constructor <;> linarith
      -- Reduce frequency e^2 * h / s = he_num / se
      set g_e : ℕ := Nat.gcd ((e ^ 2 : ℕ) * h.natAbs) s
      set he_num : ℤ := ((e ^ 2 : ℕ) : ℤ) * h / (g_e : ℤ)
      set se : ℕ := s / g_e
      have hg_pos : 0 < g_e := Nat.gcd_pos_of_pos_right _ (by omega)
      have hse_pos : 1 ≤ se := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) hg_pos
      have hg_dvd_num : (g_e : ℤ) ∣ ((e ^ 2 : ℕ) : ℤ) * h := by
        have h1 : g_e ∣ (e ^ 2 * h.natAbs) := Nat.gcd_dvd_left _ _
        have h2 : (g_e : ℤ) ∣ (((e ^ 2 : ℕ) * h.natAbs : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr h1
        have h3 : (((e ^ 2 : ℕ) * h.natAbs : ℕ) : ℤ) = (((e ^ 2 : ℕ) : ℤ) * h).natAbs := by
          simp [Int.natAbs_mul]
        rw [h3] at h2
        exact Int.dvd_natAbs.mp h2
      have hhe_cop : Nat.Coprime he_num.natAbs se := by
        have hnat : he_num.natAbs = (e ^ 2 * h.natAbs) / g_e := by
          have hmul : (g_e : ℤ) * he_num = ((e ^ 2 : ℕ) : ℤ) * h := Int.mul_ediv_cancel' hg_dvd_num
          have h1 : g_e * he_num.natAbs = e ^ 2 * h.natAbs := by
            have := congrArg Int.natAbs hmul
            simpa [Int.natAbs_mul] using this
          exact Nat.eq_div_of_mul_eq_right hg_pos.ne' h1
        rw [hnat]
        exact Nat.coprime_div_gcd_div_gcd hg_pos
      have hfreq_eq : ((he_num : ℝ) / (se : ℝ) + 0) = ((h : ℝ) / (s : ℝ)) * (e : ℝ) ^ 2 := by
        rw [add_zero]
        have h1 : ((g_e : ℤ) * he_num : ℤ) = ((e ^ 2 : ℕ) : ℤ) * h := Int.mul_ediv_cancel' hg_dvd_num
        have h2 : s = se * g_e := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
        have hgr : (g_e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
        have hser : (se : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h1r : (g_e : ℝ) * (he_num : ℝ) = (e : ℝ) ^ 2 * (h : ℝ) := by exact_mod_cast h1
        have h2r : (s : ℝ) = (se : ℝ) * (g_e : ℝ) := by exact_mod_cast h2
        rw [h2r]
        field_simp [hgr, hser]
        linarith
      -- Relate the inner sum for each q to SfChoice moebiusC Ne Q (he_num / se) ae Le Ue
      have hsum_eq_Sf :
          (∑ q ∈ dyadic Q,
            ‖∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
              if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] ∧ e ^ 2 ∣ n then
                moebiusC (n / e ^ 2) * Spec.e (((h : ℝ) / (s : ℝ)) * n) else 0‖) =
          SfChoice moebiusC Ne Q ((he_num : ℝ) / (se : ℝ) + 0) ae Le Ue := by
        unfold SfChoice
        refine Finset.sum_congr rfl fun q hq => congrArg norm ?_
        have hq1 : 1 ≤ q := by
          unfold dyadic at hq; rw [Finset.mem_Ioc] at hq; omega
        by_cases hcop_eq : Nat.Coprime e q
        · -- Bijection n = e^2 * m
          have hlhs :
              (∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
                if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] ∧ e ^ 2 ∣ n then
                  moebiusC (n / e ^ 2) * Spec.e (((h : ℝ) / (s : ℝ)) * n) else 0) =
              ∑ n ∈ (Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊).filter (fun n => e ^ 2 ∣ n),
                if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] then
                  moebiusC (n / e ^ 2) * Spec.e (((h : ℝ) / (s : ℝ)) * n) else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun n _ => ?_
            by_cases hd : e ^ 2 ∣ n <;> simp [hd]
          rw [hlhs]
          refine (Finset.sum_bij (fun m _ => e ^ 2 * m) ?_ ?_ ?_ ?_).symm
          · intro m hm
            rw [Finset.mem_Icc] at hm
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right _ _⟩
            · apply Nat.ceil_le.mpr
              have h1 : Ne ≤ (m : ℝ) := (Nat.le_ceil Ne).trans (by exact_mod_cast hm.1)
              have h2 : N ≤ (e : ℝ) ^ 2 * (m : ℝ) := by
                have := mul_le_mul_of_nonneg_left h1 he2_pos.le
                have : (e : ℝ) ^ 2 * Ne = N := by simp [Ne]; field_simp [he2_pos.ne']
                linarith
              exact_mod_cast h2
            · apply Nat.le_floor
              have h1 : (m : ℝ) ≤ 2 * Ne := (Nat.cast_le.mpr hm.2).trans (Nat.floor_le (by linarith))
              have h2 : (e : ℝ) ^ 2 * (m : ℝ) ≤ 2 * N := by
                have := mul_le_mul_of_nonneg_left h1 he2_pos.le
                have : (e : ℝ) ^ 2 * (2 * Ne) = 2 * N := by simp [Ne]; field_simp [he2_pos.ne']
                linarith
              exact_mod_cast h2
          · intro m₁ _ m₂ _ hmul
            exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < e ^ 2) hmul
          · intro n hn
            simp only [Finset.mem_filter, Finset.mem_Icc] at hn
            obtain ⟨⟨hn1, hn2⟩, ⟨m, rfl⟩⟩ := hn
            refine ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
            · apply Nat.ceil_le.mpr
              have h1 : N ≤ (e : ℝ) ^ 2 * (m : ℝ) := by
                have htmp : N ≤ ((e ^ 2 * m : ℕ) : ℝ) := (Nat.le_ceil N).trans (Nat.cast_le.mpr hn1)
                simpa [Nat.cast_mul, Nat.cast_pow] using htmp
              exact (div_le_iff₀' he2_pos).mpr h1
            · apply Nat.le_floor
              have h1 : (e : ℝ) ^ 2 * (m : ℝ) ≤ 2 * N := by
                have htmp : ((e ^ 2 * m : ℕ) : ℝ) ≤ 2 * N :=
                  (Nat.cast_le.mpr hn2).trans (Nat.floor_le (by linarith : 0 ≤ 2 * N))
                simpa [Nat.cast_mul, Nat.cast_pow] using htmp
              have : 2 * Ne = (2 * N) / (e : ℝ) ^ 2 := by simp [Ne]; ring
              rw [this, le_div_iff₀' he2_pos]; exact h1
          · intro m _
            have hdiv_eq : e ^ 2 * m / e ^ 2 = m := Nat.mul_div_right m (by positivity)
            have hL_iff : Le q ≤ (m : ℝ) ↔ L q ≤ ((e ^ 2 * m : ℕ) : ℝ) := by
              simp only [Le, if_pos hcop_eq, Nat.cast_mul, Nat.cast_pow]
              rw [div_le_iff₀' he2_pos]
            have hU_iff : (m : ℝ) ≤ Ue q ↔ ((e ^ 2 * m : ℕ) : ℝ) ≤ U q := by
              simp only [Ue, if_pos hcop_eq, Nat.cast_mul, Nat.cast_pow]
              rw [le_div_iff₀' he2_pos]
            have hmod_iff : m ≡ ae q [MOD q] ↔ e ^ 2 * m ≡ a q [MOD q] := by
              have hbase : e ^ 2 * ae q ≡ a q [MOD q] := hae_mod q hq1 hcop_eq
              constructor
              · intro hm; exact (hm.mul_left (e ^ 2)).trans hbase
              · intro hm
                have h1 : e ^ 2 * m ≡ e ^ 2 * ae q [MOD q] := hm.trans hbase.symm
                exact Nat.ModEq.cancel_left_of_coprime (hcop_eq.pow_left 2).symm h1
            have harg : ((he_num : ℝ) / (se : ℝ) + 0) * (m : ℝ) =
                ((h : ℝ) / (s : ℝ)) * ((e ^ 2 * m : ℕ) : ℝ) := by
              rw [hfreq_eq]; push_cast; ring
            simp only [hL_iff, hU_iff, hmod_iff, hdiv_eq, harg]
        · -- Both sides are 0 when ¬ Nat.Coprime e q
          have hlhs0 : (∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
              if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] ∧ e ^ 2 ∣ n then
                moebiusC (n / e ^ 2) * Spec.e (((h : ℝ) / (s : ℝ)) * n) else 0) = 0 := by
            refine Finset.sum_eq_zero fun n _ => ?_
            have hfalse : ¬ (L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] ∧ e ^ 2 ∣ n) := by
              rintro ⟨_, _, hmod, hdvd⟩
              have hcop_nq : Nat.Coprime n q := by
                rw [Nat.Coprime, Nat.ModEq.gcd_eq hmod]; exact ha q
              have hedvd : e ∣ n := dvd_trans (dvd_pow_self e two_ne_zero) hdvd
              exact hcop_eq (hcop_nq.coprime_dvd_left hedvd)
            rw [if_neg hfalse]
          have hrhs0 : (∑ n ∈ Finset.Icc ⌈Ne⌉₊ ⌊2 * Ne⌋₊,
              if Le q ≤ n ∧ (n : ℝ) ≤ Ue q ∧ n ≡ ae q [MOD q] then
                moebiusC n * Spec.e (((he_num : ℝ) / (se : ℝ) + 0) * n) else 0) = 0 := by
            refine Finset.sum_eq_zero fun n _ => ?_
            have hfalse : ¬ (Le q ≤ n ∧ (n : ℝ) ≤ Ue q ∧ n ≡ ae q [MOD q]) := by
              simp only [Le, Ue, hcop_eq, ↓reduceIte]
              intro h'; linarith
            rw [if_neg hfalse]
          rw [hlhs0, hrhs0]
      -- Verify Q^2 * se ≤ Ne^(1 - η/2) and apply hK1
      have hse_le_s : (se : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.div_le_self s g_e
      have hQ2se : Q ^ 2 * smallHeight Ne se 0 ≤ Ne ^ (1 - η / 2) := by
        simp only [smallHeight, abs_zero, mul_zero, add_zero, mul_one]
        have h1 : Q ^ 2 * (se : ℝ) ≤ N ^ (1 - η) := by
          calc Q ^ 2 * (se : ℝ) ≤ (N ^ θ) ^ 2 * (s : ℝ) := by
                apply mul_le_mul (pow_le_pow_left₀ (by linarith) hQ_le 2) hse_le_s (Nat.cast_nonneg _) (by positivity)
            _ ≤ (N ^ θ) ^ 2 * N ^ σ₁ := mul_le_mul_of_nonneg_left hs1 (by positivity)
            _ = N ^ (2 * θ + σ₁) := by
                rw [show (N ^ θ) ^ 2 = (N ^ θ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hNpos.le,
                    ← Real.rpow_add hNpos]; congr 1; ring
            _ = N ^ (1 - η) := by simp [η]; ring_nf
        have h2 : N ^ (1 - η) ≤ Ne ^ (1 - η / 2) := by
          have hpow_le : ((e : ℝ) ^ 2) ^ (1 - η / 2) ≤ N ^ (η / 2) := by
            calc ((e : ℝ) ^ 2) ^ (1 - η / 2)
                ≤ (N ^ (η / 2)) ^ (1 - η / 2) :=
                  Real.rpow_le_rpow he2_pos.le he2_le (by linarith)
              _ = N ^ ((η / 2) * (1 - η / 2)) := by rw [← Real.rpow_mul hNpos.le]
              _ ≤ N ^ (η / 2) := Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
          rw [show Ne = N / (e : ℝ) ^ 2 from rfl, Real.div_rpow hNpos.le he2_pos.le,
              le_div_iff₀ (Real.rpow_pos_of_pos he2_pos _)]
          calc N ^ (1 - η) * ((e : ℝ) ^ 2) ^ (1 - η / 2)
              ≤ N ^ (1 - η) * N ^ (η / 2) :=
                mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hNpos.le _)
            _ = N ^ (1 - η / 2) := by rw [← Real.rpow_add hNpos]; congr 1; ring
        exact h1.trans h2
      have hbound := hK1 Ne Q hNe_ge2 hQ he_num se 0 hse_pos hhe_cop hQ2se moebiusC
        (by simp) ae hae_cop Le Ue hLUe
      rw [hsum_eq_Sf]
      -- Bound both terms of hbound by (1/e) * N^(1 - 3c/2)
      have hse_ge : (s : ℝ) / (e : ℝ) ^ 2 ≤ (se : ℝ) := by
        have hg_eq : g_e = Nat.gcd (e ^ 2) s := by
          simp only [g_e]
          exact Nat.Coprime.gcd_mul_right_cancel (e ^ 2) hcop
        have hg_le : g_e ≤ e ^ 2 := by
          rw [hg_eq]; exact Nat.gcd_le_left s (by positivity)
        have hmul : (s : ℝ) = (se : ℝ) * (g_e : ℝ) := by
          exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
        rw [div_le_iff₀ he2_pos, hmul]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hg_le) (Nat.cast_nonneg _)
      have hterm1 : Ne ^ (1 + c / 2) * (smallHeight Ne se 0) ^ (-(1 / 2 : ℝ)) ≤
          ((1 : ℝ) / (e : ℝ)) * N ^ (1 - 3 * c / 2) := by
        simp only [smallHeight, abs_zero, mul_zero, add_zero, mul_one]
        have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
        have hse_rpow : (se : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (s : ℝ) ^ (-(1 / 2 : ℝ)) * (e : ℝ) := by
          have h1 : (se : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((s : ℝ) / (e : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (div_pos hs_pos he2_pos) hse_ge (by norm_num)
          have h2 : ((s : ℝ) / (e : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = (s : ℝ) ^ (-(1 / 2 : ℝ)) * (e : ℝ) := by
            rw [Real.div_rpow hs_pos.le he2_pos.le,
                show ((e : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = (e : ℝ) ^ (-(1 : ℝ)) by
                  rw [show (e : ℝ) ^ 2 = (e : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul he_pos.le]
                  congr 1; norm_num,
                Real.rpow_neg_one, div_inv_eq_mul]
          linarith
        have hNe_eq : Ne ^ (1 + c / 2) = N ^ (1 + c / 2) * (e : ℝ) ^ (-(2 + c)) := by
          rw [show Ne = N / (e : ℝ) ^ 2 from rfl, Real.div_rpow hNpos.le he2_pos.le,
              div_eq_mul_inv, ← Real.rpow_neg he2_pos.le,
              show (e : ℝ) ^ 2 = (e : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul he_pos.le]
          congr 2; ring
        have he_pow : (e : ℝ) ^ (-(2 + c)) * (e : ℝ) ≤ (1 : ℝ) / (e : ℝ) := by
          have he1r : (1 : ℝ) ≤ e := by exact_mod_cast he1
          calc (e : ℝ) ^ (-(2 + c)) * (e : ℝ)
              = (e : ℝ) ^ (-(2 + c)) * (e : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = (e : ℝ) ^ (-(1 + c)) := by rw [← Real.rpow_add he_pos]; congr 1; ring
            _ ≤ (e : ℝ) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le he1r (by linarith)
            _ = (1 : ℝ) / (e : ℝ) := by rw [Real.rpow_neg_one, one_div]
        have hs_bd : (s : ℝ) ^ (-(1 / 2 : ℝ)) ≤ N ^ (-(σ₀ / 2)) := by
          calc (s : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (N ^ σ₀) ^ (-(1 / 2 : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hNpos _) hs0 (by norm_num)
            _ = N ^ (-(σ₀ / 2)) := by rw [← Real.rpow_mul hNpos.le]; congr 1; ring
        calc Ne ^ (1 + c / 2) * (se : ℝ) ^ (-(1 / 2 : ℝ))
            ≤ (N ^ (1 + c / 2) * (e : ℝ) ^ (-(2 + c))) * ((s : ℝ) ^ (-(1 / 2 : ℝ)) * (e : ℝ)) := by
              rw [hNe_eq]; exact mul_le_mul_of_nonneg_left hse_rpow (by positivity)
          _ = ((e : ℝ) ^ (-(2 + c)) * (e : ℝ)) * (N ^ (1 + c / 2) * (s : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
          _ ≤ ((1 : ℝ) / (e : ℝ)) * (N ^ (1 + c / 2) * N ^ (-(σ₀ / 2))) := by
              apply mul_le_mul he_pow (mul_le_mul_of_nonneg_left hs_bd (by positivity))
                (by positivity) (by positivity)
          _ = ((1 : ℝ) / (e : ℝ)) * N ^ (1 + c / 2 - σ₀ / 2) := by
              rw [← Real.rpow_add hNpos, sub_eq_add_neg]
          _ ≤ ((1 : ℝ) / (e : ℝ)) * N ^ (1 - 3 * c / 2) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have hterm2 : Ne ^ (1 - (η / 2) / 16 + c / 2) ≤ ((1 : ℝ) / (e : ℝ)) * N ^ (1 - 3 * c / 2) := by
        have he1r : (1 : ℝ) ≤ e := by exact_mod_cast he1
        have hNe_eq : Ne ^ (1 - (η / 2) / 16 + c / 2) =
            ((e : ℝ) ^ (-2 * (1 - (η / 2) / 16 + c / 2))) * N ^ (1 - (η / 2) / 16 + c / 2) := by
          rw [show Ne = N / (e : ℝ) ^ 2 from rfl, Real.div_rpow hNpos.le he2_pos.le,
              div_eq_mul_inv, ← Real.rpow_neg he2_pos.le,
              show (e : ℝ) ^ 2 = (e : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul he_pos.le, mul_comm]
          congr 2; ring
        rw [hNe_eq]
        apply mul_le_mul
        · calc (e : ℝ) ^ (-2 * (1 - (η / 2) / 16 + c / 2))
              ≤ (e : ℝ) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le he1r (by linarith)
            _ = (1 : ℝ) / (e : ℝ) := by rw [Real.rpow_neg_one, one_div]
        · exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        · exact Real.rpow_nonneg hNpos.le _
        · positivity
      calc SfChoice moebiusC Ne Q ((he_num : ℝ) / (se : ℝ) + 0) ae Le Ue
          ≤ K1 * (Ne ^ (1 + c / 2) * (smallHeight Ne se 0) ^ (-(1 / 2 : ℝ)) +
              Ne ^ (1 - (η / 2) / 16 + c / 2)) := hbound
        _ ≤ K1 * (((1 : ℝ) / (e : ℝ)) * N ^ (1 - 3 * c / 2) +
              ((1 : ℝ) / (e : ℝ)) * N ^ (1 - 3 * c / 2)) :=
            mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hK1_pos.le
        _ = 2 * K1 * ((1 : ℝ) / (e : ℝ)) * N ^ (1 - 3 * c / 2) := by ring
    -- Sum Head over e ∈ Head (subset of Icc 1 ⌊D⌋₊)
    have hHead_bd :
        (∑ q ∈ dyadic Q, ∑ e ∈ Head,
          ‖∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
            if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] ∧ e ^ 2 ∣ n then
              moebiusC (n / e ^ 2) * Spec.e (((h : ℝ) / (s : ℝ)) * n) else 0‖) ≤
        Khead * N ^ (1 - c) := by
      rw [Finset.sum_comm]
      have hsub : Head ⊆ Finset.Icc 1 ⌊D⌋₊ := by
        intro e he
        simp only [Head, Finset.mem_filter, Finset.mem_Icc] at he ⊢
        exact ⟨he.1.1, Nat.le_floor he.2⟩
      have hflD1 : 1 ≤ ⌊D⌋₊ := Nat.le_floor (by norm_cast)
      have hharm : ∑ e ∈ Head, (1 : ℝ) / (e : ℝ) ≤ 1 + Real.log N := by
        calc ∑ e ∈ Head, (1 : ℝ) / (e : ℝ)
            ≤ ∑ e ∈ Finset.Icc 1 ⌊D⌋₊, (1 : ℝ) / (e : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ ≤ 1 + Real.log (⌊D⌋₊ : ℝ) := harmonic_le_one_add_log_p3 ⌊D⌋₊ hflD1
          _ ≤ 1 + Real.log N := by
              have hfl_le : (⌊D⌋₊ : ℝ) ≤ N :=
                (Nat.floor_le (by positivity)).trans (Real.rpow_le_self_of_one_le hN1 (by linarith))
              linarith [Real.log_le_log (Nat.cast_pos.mpr (by omega)) hfl_le]
      have hlog_abs : 1 + Real.log N ≤ Clog * N ^ (c / 2) := by
        have h1 : 1 ≤ N ^ (c / 2) := Real.one_le_rpow hN1 (by positivity)
        have h2 := log_le_rpow_div_p3 hN1 (by positivity : 0 < c / 2)
        have hrew : Clog * N ^ (c / 2) = N ^ (c / 2) + N ^ (c / 2) / (c / 2) := by simp only [Clog]; ring
        linarith
      calc ∑ e ∈ Head, ∑ q ∈ dyadic Q,
              ‖∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
                if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] ∧ e ^ 2 ∣ n then
                  moebiusC (n / e ^ 2) * Spec.e (((h : ℝ) / (s : ℝ)) * n) else 0‖
          ≤ ∑ e ∈ Head, (2 * K1 * ((1 : ℝ) / (e : ℝ)) * N ^ (1 - 3 * c / 2)) :=
            Finset.sum_le_sum hHead_per_e
        _ = (2 * K1 * N ^ (1 - 3 * c / 2)) * (∑ e ∈ Head, (1 : ℝ) / (e : ℝ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring
        _ ≤ (2 * K1 * N ^ (1 - 3 * c / 2)) * (Clog * N ^ (c / 2)) := by
            apply mul_le_mul_of_nonneg_left (hharm.trans hlog_abs) (by positivity)
        _ = Khead * (N ^ (1 - 3 * c / 2) * N ^ (c / 2)) := by simp [Khead]; ring
        _ = Khead * N ^ (1 - c) := by rw [← Real.rpow_add hNpos]; congr 2; ring
    -- Combine Head and Tail
    unfold SfChoice
    calc ∑ q ∈ dyadic Q,
            ‖∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
              if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] then liouville n * Spec.e (((h : ℝ) / (s : ℝ)) * n) else 0‖
        ≤ ∑ q ∈ dyadic Q,
            ((∑ e ∈ Head,
              ‖∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
                if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] ∧ e ^ 2 ∣ n then
                  moebiusC (n / e ^ 2) * Spec.e (((h : ℝ) / (s : ℝ)) * n) else 0‖) +
            (∑ e ∈ Tail,
              (((Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊).filter (fun n : ℕ => e ^ 2 ∣ n ∧ n ≡ a q [MOD q])).card : ℝ))) :=
          Finset.sum_le_sum hsplit_q
      _ = (∑ q ∈ dyadic Q, ∑ e ∈ Head, _) + (∑ q ∈ dyadic Q, ∑ e ∈ Tail, _) := Finset.sum_add_distrib
      _ ≤ Khead * N ^ (1 - c) + Ktail * N ^ (1 - c) := add_le_add hHead_bd hTail_bd
      _ = (Khead + Ktail) * N ^ (1 - c) := by ring
      _ ≤ K * N ^ (1 - c) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hNpos.le _)

private lemma single_freq_all4_of_small_height (hSH : Spec_prop_small_height)
    {θ σ₀ σ₁ : ℝ} (hθ1 : 4 / 9 ≤ θ) (hθ2 : θ < 1 / 2)
    (hσ0 : 0 < σ₀) (hσ01 : σ₀ < σ₁) (hσ1 : σ₁ < 1 - 2 * θ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (N Q : ℝ), 2 ≤ N → 1 / 2 ≤ Q → Q ≤ N ^ θ →
      ∀ (h : ℤ) (s : ℕ), 1 ≤ s → Nat.Coprime h.natAbs s →
        N ^ σ₀ ≤ (s : ℝ) → (s : ℝ) ≤ N ^ σ₁ →
      ∀ f ∈ ({vonMangoldtC, moebiusC, liouville, primeInd} : Set (ℕ → ℂ)),
      ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) →
      ∀ (L U : ℕ → ℝ), (∀ q, N ≤ L q ∧ U q ≤ 2 * N) →
        SfChoice f N Q ((h : ℝ) / (s : ℝ)) a L U ≤ K * N ^ (1 - cft θ σ₀ σ₁) := by
  set η : ℝ := 1 - 2 * θ - σ₁
  set c : ℝ := cft θ σ₀ σ₁
  have hη_pos : 0 < η := by simp only [η]; linarith
  have hη_lt1 : η < 1 := by simp only [η]; linarith
  have hc_pos : 0 < c := by
    simp only [c, cft]
    exact mul_pos (by norm_num) (lt_min (by linarith) (by linarith))
  have hc_le_σ : 2 * c ≤ σ₀ / 2 := by
    simp only [c, cft]
    linarith [min_le_left (σ₀ / 2) ((1 - 2 * θ - σ₁) / 32)]
  have hc_le_η : 2 * c ≤ η / 32 := by
    simp only [c, cft, η]
    linarith [min_le_right (σ₀ / 2) ((1 - 2 * θ - σ₁) / 32)]
  obtain ⟨K0, hK0_pos, hK0⟩ := hSH η c hη_pos hη_lt1 hc_pos
  obtain ⟨Klam, hKlam_pos, hKlam⟩ := single_freq_liouville_of_small_height hSH hθ1 hθ2 hσ0 hσ01 hσ1
  set δ : ℝ := (1 - c) - (θ + 1 / 2)
  have hδ_pos : 0 < δ := by simp only [δ]; linarith
  set Kp : ℝ := 4 * K0 / Real.log 2 + 3 * Real.sqrt 2 * ((2 : ℝ) ^ δ / (δ * Real.log 2) + 1)
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hKp_pos : 0 < Kp := by simp only [Kp]; positivity
  set K : ℝ := max (2 * K0) (max Klam Kp)
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨K, hK_pos, ?_⟩
  intro N Q hN hQ hQ_le h s hs hcop hs0 hs1 f hf a ha L U hLU
  have hNpos : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hVM_mu : ∀ f' ∈ ({vonMangoldtC, moebiusC} : Set (ℕ → ℂ)),
      ∀ (a' : ℕ → ℕ), (∀ q, Nat.Coprime (a' q) q) →
      ∀ (L' U' : ℕ → ℝ), (∀ q, N ≤ L' q ∧ U' q ≤ 2 * N) →
        SfChoice f' N Q ((h : ℝ) / (s : ℝ)) a' L' U' ≤ (2 * K0) * N ^ (1 - c) := by
    intro f' hf' a' ha' L' U' hLU'
    have hQ2s : Q ^ 2 * smallHeight N s 0 ≤ N ^ (1 - η) := by
      simp only [smallHeight, abs_zero, mul_zero, add_zero, mul_one]
      calc Q ^ 2 * (s : ℝ) ≤ (N ^ θ) ^ 2 * N ^ σ₁ :=
            mul_le_mul (pow_le_pow_left₀ (by linarith) hQ_le 2) hs1 (Nat.cast_nonneg _) (by positivity)
        _ = N ^ (2 * θ + σ₁) := by
            rw [show (N ^ θ) ^ 2 = (N ^ θ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hNpos.le,
                ← Real.rpow_add hNpos]; congr 1; ring
        _ = N ^ (1 - η) := by simp [η]; ring_nf
    have hb := hK0 N Q hN hQ h s 0 hs hcop hQ2s f' hf' a' ha' L' U' hLU'
    simp only [add_zero, smallHeight, abs_zero, mul_zero, mul_one] at hb
    have ht1 : N ^ (1 + c) * (s : ℝ) ^ (-(1 / 2 : ℝ)) ≤ N ^ (1 - c) := by
      have hs_bd : (s : ℝ) ^ (-(1 / 2 : ℝ)) ≤ N ^ (-(σ₀ / 2)) := by
        calc (s : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (N ^ σ₀) ^ (-(1 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hNpos _) hs0 (by norm_num)
          _ = N ^ (-(σ₀ / 2)) := by rw [← Real.rpow_mul hNpos.le]; congr 1; ring
      calc N ^ (1 + c) * (s : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ N ^ (1 + c) * N ^ (-(σ₀ / 2)) := mul_le_mul_of_nonneg_left hs_bd (by positivity)
        _ = N ^ (1 + c - σ₀ / 2) := by rw [← Real.rpow_add hNpos]; ring_nf
        _ ≤ N ^ (1 - c) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have ht2 : N ^ (1 - η / 16 + c) ≤ N ^ (1 - c) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    calc SfChoice f' N Q ((h : ℝ) / (s : ℝ)) a' L' U'
        ≤ K0 * (N ^ (1 + c) * (s : ℝ) ^ (-(1 / 2 : ℝ)) + N ^ (1 - η / 16 + c)) := hb
      _ ≤ K0 * (N ^ (1 - c) + N ^ (1 - c)) :=
          mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) hK0_pos.le
      _ = (2 * K0) * N ^ (1 - c) := by ring
  rcases hf with rfl | rfl | rfl | rfl
  · exact (hVM_mu vonMangoldtC (by simp) a ha L U hLU).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hNpos.le _))
  · exact (hVM_mu moebiusC (by simp) a ha L U hLU).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hNpos.le _))
  · exact (hKlam N Q hN hQ hQ_le h s hs hcop hs0 hs1 a ha L U hLU).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (Real.rpow_nonneg hNpos.le _))
  · -- primeInd via unconditional DigitSums.H1.prime_transfer
    have hpt := DigitSums.H1.prime_transfer N Q ((h : ℝ) / (s : ℝ)) ((2 * K0) * N ^ (1 - c)) hN hQ
      (fun a' ha' L' U' hLU' => hVM_mu vonMangoldtC (by simp) a' ha' L' U' hLU') a ha L U hLU
    have hlogN_ge : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN
    have hpart1 : 2 * (2 * K0 * N ^ (1 - c)) / Real.log N ≤ (4 * K0 / Real.log 2) * N ^ (1 - c) := by
      rw [show 2 * (2 * K0 * N ^ (1 - c)) / Real.log N = (4 * K0 / Real.log N) * N ^ (1 - c) by ring]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hNpos.le _)
      exact div_le_div_of_nonneg_left (by positivity) hlog2 hlogN_ge
    have hpart2 :
        (2 * Q + 1) * Real.sqrt (2 * N) * (Real.log (2 * N) / Real.log 2 + 1) ≤
        (3 * Real.sqrt 2 * ((2 : ℝ) ^ δ / (δ * Real.log 2) + 1)) * N ^ (1 - c) := by
      have h1_le_Nth : 1 ≤ N ^ θ := Real.one_le_rpow hN1 (by linarith)
      have h2Q1 : 2 * Q + 1 ≤ 3 * N ^ θ := by linarith
      have hsqrt_eq : Real.sqrt (2 * N) = Real.sqrt 2 * N ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow N]
      have hlog2N_nn : 0 ≤ Real.log (2 * N) / Real.log 2 + 1 := by
        have h1 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
        positivity
      have hlog2N : Real.log (2 * N) / Real.log 2 + 1 ≤
          ((2 : ℝ) ^ δ / (δ * Real.log 2) + 1) * N ^ δ := by
        have hl := log_le_rpow_div_p3 (by linarith : 1 ≤ 2 * N) hδ_pos
        have h2Nr : (2 * N) ^ δ = (2 : ℝ) ^ δ * N ^ δ := Real.mul_rpow (by norm_num) hNpos.le
        have h1Nδ : 1 ≤ N ^ δ := Real.one_le_rpow hN1 hδ_pos.le
        have hdiv : Real.log (2 * N) / Real.log 2 ≤ ((2 : ℝ) ^ δ / (δ * Real.log 2)) * N ^ δ := by
          calc Real.log (2 * N) / Real.log 2
              ≤ ((2 * N) ^ δ / δ) / Real.log 2 := div_le_div_of_nonneg_right hl hlog2.le
            _ = ((2 : ℝ) ^ δ / (δ * Real.log 2)) * N ^ δ := by
                rw [h2Nr, div_div, mul_div_right_comm]
        linarith
      calc (2 * Q + 1) * Real.sqrt (2 * N) * (Real.log (2 * N) / Real.log 2 + 1)
          ≤ (3 * N ^ θ) * (Real.sqrt 2 * N ^ (1 / 2 : ℝ)) *
              (((2 : ℝ) ^ δ / (δ * Real.log 2) + 1) * N ^ δ) := by
            rw [hsqrt_eq]
            apply mul_le_mul (mul_le_mul_of_nonneg_right h2Q1 (by positivity)) hlog2N
              hlog2N_nn (by positivity)
        _ = (3 * Real.sqrt 2 * ((2 : ℝ) ^ δ / (δ * Real.log 2) + 1)) *
              (N ^ θ * N ^ (1 / 2 : ℝ) * N ^ δ) := by ring
        _ = (3 * Real.sqrt 2 * ((2 : ℝ) ^ δ / (δ * Real.log 2) + 1)) * N ^ (1 - c) := by
            rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
            congr 2; simp only [δ]; ring
    calc SfChoice primeInd N Q ((h : ℝ) / (s : ℝ)) a L U
        ≤ (4 * K0 / Real.log 2) * N ^ (1 - c) +
            (3 * Real.sqrt 2 * ((2 : ℝ) ^ δ / (δ * Real.log 2) + 1)) * N ^ (1 - c) := by linarith
      _ = Kp * N ^ (1 - c) := by simp [Kp]; ring
      _ ≤ K * N ^ (1 - c) :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg hNpos.le _)

/-! ## 3. Main Theorem 1: `thm:covering` (P3) from `prop:small-height` -/

/-- **Paper 1 v4.2, Theorem `thm:covering` (P3)** proved in full from `prop:small-height`
for all four arithmetic functions `f ∈ {Λ, μ, λ, 1_P}`. -/
theorem thm_covering_P3_of_small_height (hSH : Spec_prop_small_height) :
    Spec_thm_covering_P3 := by
  intro θ σ₀ σ₁ ρ C1 hθ1 hθ2 hσ0 hσ01 hσ1 hρ0 hρlt hC1
  obtain ⟨K', hK'pos, hK'⟩ := single_freq_all4_of_small_height hSH hθ1 hθ2 hσ0 hσ01 hσ1
  set K : ℝ := max 1 (C1 * K')
  refine ⟨K, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro N Q hN hQ hQ_le M F hM hM_le hF1 hFper hF0 hFsupp hFl1 f hf a ha L U hLU
  have hNpos : 0 < N := by linarith
  -- Expand F(n) via DFT with F̂(0) = 0
  have hF_exp : ∀ n : ℕ, F n = ∑ h ∈ Finset.Ico 1 M, dftOn M F h * e (((h : ℝ) / (M : ℝ)) * (n : ℝ)) := by
    intro n
    have hexp := dftOn_expand M hM F hFper n
    have hsplit : range M = insert 0 (Finset.Ico 1 M) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), hF0, zero_mul, zero_add] at hexp
    rw [hexp]
    refine Finset.sum_congr rfl fun h _ => ?_
    congr 2; ring
  -- Triangle inequality pulling frequency sum outside SfWeightChoice
  have htri : SfWeightChoice f F N Q a L U ≤
      ∑ h ∈ Finset.Ico 1 M, ‖dftOn M F h‖ * SfChoice f N Q ((h : ℝ) / (M : ℝ)) a L U := by
    unfold SfWeightChoice SfChoice
    have hper_q : ∀ q ∈ dyadic Q,
        ‖∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
            if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] then f n * F n else 0‖ ≤
        ∑ h ∈ Finset.Ico 1 M, ‖dftOn M F h‖ *
          ‖∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
              if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] then f n * e (((h : ℝ) / (M : ℝ)) * n) else 0‖ := by
      intro q _
      have hrew :
          (∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
            if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] then f n * F n else 0) =
          ∑ h ∈ Finset.Ico 1 M, dftOn M F h *
            ∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
              if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] then f n * e (((h : ℝ) / (M : ℝ)) * n) else 0 := by
        have hite : ∀ n : ℕ,
            (if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] then f n * F n else 0) =
            ∑ h ∈ Finset.Ico 1 M,
              if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] then
                dftOn M F h * (f n * e (((h : ℝ) / (M : ℝ)) * n)) else 0 := by
          intro n
          split_ifs
          · rw [hF_exp n, Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ => by ring
          · simp
        simp_rw [hite]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        split_ifs <;> simp
      rw [hrew]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => by rw [norm_mul])
    calc ∑ q ∈ dyadic Q, _
        ≤ ∑ q ∈ dyadic Q, ∑ h ∈ Finset.Ico 1 M, ‖dftOn M F h‖ * _ := Finset.sum_le_sum hper_q
      _ = ∑ h ∈ Finset.Ico 1 M, ‖dftOn M F h‖ * ∑ q ∈ dyadic Q, _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ => by rw [← Finset.mul_sum]
  -- Bound each frequency term h ∈ Ico 1 M
  have hfreq : ∀ h ∈ Finset.Ico 1 M,
      ‖dftOn M F h‖ * SfChoice f N Q ((h : ℝ) / (M : ℝ)) a L U ≤
      ‖dftOn M F h‖ * (K' * N ^ (1 - cft θ σ₀ σ₁)) := by
    intro h hh
    by_cases hzero : dftOn M F h = 0
    · simp [hzero]
    · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hh1 : 1 ≤ h := (Finset.mem_Ico.mp hh).1
      set d := Nat.gcd h M
      set h' := h / d
      set s := M / d
      have hdpos : 0 < d := Nat.gcd_pos_of_pos_left M (by omega)
      have hspos : 1 ≤ s := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right h M)) hdpos
      have hcop : Nat.Coprime (h' : ℤ).natAbs s := by
        simpa using Nat.coprime_div_gcd_div_gcd hdpos
      have hfrac : ((h : ℝ) / (M : ℝ)) = (((h' : ℤ) : ℝ) / (s : ℝ)) := by
        have h1 : h = h' * d := (Nat.div_mul_cancel (Nat.gcd_dvd_left h M)).symm
        have h2 : M = s * d := (Nat.div_mul_cancel (Nat.gcd_dvd_right h M)).symm
        have hdr : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdpos.ne'
        push_cast [h1, h2]; field_simp [hdr]
      have hs0 : N ^ σ₀ ≤ (s : ℝ) := hFsupp h hh hzero
      have hs1 : (s : ℝ) ≤ N ^ σ₁ := le_trans (by exact_mod_cast Nat.div_le_self M d) hM_le
      rw [hfrac]
      exact hK' N Q hN hQ hQ_le (h' : ℤ) s hspos hcop hs0 hs1 f hf a ha L U hLU
  -- Combine with ℓ¹ bound
  have hsub : Finset.Ico 1 M ⊆ range M := fun x hx => Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2
  calc SfWeightChoice f F N Q a L U
      ≤ ∑ h ∈ Finset.Ico 1 M, ‖dftOn M F h‖ * SfChoice f N Q ((h : ℝ) / (M : ℝ)) a L U := htri
    _ ≤ ∑ h ∈ Finset.Ico 1 M, ‖dftOn M F h‖ * (K' * N ^ (1 - cft θ σ₀ σ₁)) :=
        Finset.sum_le_sum hfreq
    _ = (∑ h ∈ Finset.Ico 1 M, ‖dftOn M F h‖) * (K' * N ^ (1 - cft θ σ₀ σ₁)) := by
        rw [← Finset.sum_mul]
    _ ≤ (∑ h ∈ range M, ‖dftOn M F h‖) * (K' * N ^ (1 - cft θ σ₀ σ₁)) :=
        mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _) (by positivity)
    _ ≤ (C1 * N ^ ρ) * (K' * N ^ (1 - cft θ σ₀ σ₁)) :=
        mul_le_mul_of_nonneg_right hFl1 (by positivity)
    _ = (C1 * K') * (N ^ ρ * N ^ (1 - cft θ σ₀ σ₁)) := by ring
    _ = (C1 * K') * N ^ (1 - (cft θ σ₀ σ₁ - ρ)) := by
        rw [← Real.rpow_add hNpos]; congr 2; ring
    _ ≤ K * N ^ (1 - (cft θ σ₀ σ₁ - ρ)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hNpos.le _)

/-! ## 4. Low-Order Digit Block DFT Factorization & `cor:low-digits-p3` from `(P3)` -/

private def ghatP3 (D : ℕ) (g : ℕ → ℂ) (h : ℕ) : ℂ :=
  ((D : ℂ)⁻¹) * ∑ u ∈ range D, g u * e (-((h : ℝ) * (u : ℝ) / (D : ℝ)))

private def dirKernelP3 (B M : ℕ) (h : ℕ) : ℂ :=
  ((B : ℂ)⁻¹) * ∑ r ∈ range B, e (-((h : ℝ) * (r : ℝ) / (M : ℝ)))

private lemma sum_range_mul_split_p3 {α : Type*} [AddCommMonoid α] (B D : ℕ) (φ : ℕ → α) :
    ∑ n ∈ range (B * D), φ n = ∑ u ∈ range D, ∑ r ∈ range B, φ (u * B + r) := by
  induction D with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, ih]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Nat.mul_comm k B]

private lemma dftOn_factor_p3 (B D : ℕ) (hB : 1 ≤ B) (hD : 1 ≤ D) (g : ℕ → ℂ) (h : ℕ) :
    dftOn (B * D) (fun n => g ((n / B) % D)) h = ghatP3 D g h * dirKernelP3 B (B * D) h := by
  unfold dftOn ghatP3 dirKernelP3
  rw [sum_range_mul_split_p3 B D]
  have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinner :
      ∑ u ∈ range D, ∑ r ∈ range B,
          g (((u * B + r) / B) % D) * e (-((h : ℝ) * ((u * B + r : ℕ) : ℝ) / ((B * D : ℕ) : ℝ))) =
      (∑ u ∈ range D, g u * e (-((h : ℝ) * (u : ℝ) / (D : ℝ)))) *
      (∑ r ∈ range B, e (-((h : ℝ) * (r : ℝ) / ((B * D : ℕ) : ℝ)))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hult : u < D := Finset.mem_range.mp hu
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrlt : r < B := Finset.mem_range.mp hr
    have hdiv : (u * B + r) / B = u := by
      rw [Nat.add_div (by omega), Nat.mul_div_cancel u (by omega), Nat.div_eq_of_lt hrlt,
          Nat.mul_mod_left, Nat.mod_eq_of_lt hrlt, add_zero, if_neg (by omega), add_zero]
    rw [hdiv, Nat.mod_eq_of_lt hult, mul_assoc, ← e_add_p3]
    congr 2; push_cast; field_simp [hB0, hD0]; ring
  rw [hinner]; push_cast; ring

private lemma dftOn_zero_eq_mean_p3 (b j₀ m : ℕ) (hb : 2 ≤ b) (g : ℕ → ℂ) :
    dftOn (b ^ j₀ * b ^ m) (lowDigitFn b j₀ m g) 0 = lowDigitMean b m g := by
  have hB : 1 ≤ b ^ j₀ := Nat.one_le_pow _ _ (by omega)
  have hD : 1 ≤ b ^ m := Nat.one_le_pow _ _ (by omega)
  have h := dftOn_factor_p3 (b ^ j₀) (b ^ m) hB hD g 0
  unfold lowDigitFn lowDigitMean
  rw [h]
  unfold ghatP3 dirKernelP3
  have hB0 : ((b : ℂ) ^ j₀) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  simp [e_zero_p3, inv_mul_cancel₀ hB0]

private lemma dirKernelP3_eq_zero_of_dvd (B D h : ℕ) (hB : 1 ≤ B) (hD : 1 ≤ D)
    (hDh : D ∣ h) (hBDh : ¬ (B * D) ∣ h) :
    dirKernelP3 B (B * D) h = 0 := by
  unfold dirKernelP3
  obtain ⟨k, rfl⟩ := hDh
  have hnotB : ¬ (B : ℤ) ∣ -(k : ℤ) := by
    intro ⟨t, ht⟩
    apply hBDh
    have hkB : (B : ℤ) ∣ (k : ℤ) := ⟨-t, by linarith⟩
    obtain ⟨u, rfl⟩ := Int.natCast_dvd_natCast.mp hkB
    exact ⟨u, by ring⟩
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrew : ∀ r : ℕ, e (-(((D * k : ℕ) : ℝ) * (r : ℝ) / ((B * D : ℕ) : ℝ))) =
      e (((-(k : ℤ) : ℤ) : ℝ) * (r : ℝ) / (B : ℝ)) := by
    intro r; congr 1; push_cast; field_simp [hB0, hD0]
  simp_rw [hrew]
  rw [sum_e_orth_p3 B hB (-(k : ℤ)), if_neg hnotB, mul_zero]

private lemma ghatP3_periodic (D : ℕ) (g : ℕ → ℂ) (j h₀ : ℕ) :
    ghatP3 D g (j * D + h₀) = ghatP3 D g h₀ := by
  by_cases hD0 : D = 0
  · subst hD0; simp [ghatP3]
  have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD0
  unfold ghatP3
  apply congrArg (((D : ℂ)⁻¹) * ·)
  refine Finset.sum_congr rfl fun u _ => congrArg (g u * ·) ?_
  let z : ℤ := -((j * u : ℕ) : ℤ)
  have hz : (z : ℝ) = -((j : ℝ) * (u : ℝ)) := by simp [z]
  have harg : -(((j * D + h₀ : ℕ) : ℝ) * (u : ℝ) / (D : ℝ)) =
      -((h₀ : ℝ) * (u : ℝ) / (D : ℝ)) + (z : ℝ) := by
    rw [hz]; push_cast
    rw [add_mul, add_div, show (j : ℝ) * (D : ℝ) * (u : ℝ) / (D : ℝ) = (j : ℝ) * (u : ℝ) by
      rw [mul_right_comm, mul_div_cancel_right₀ _ hDr]]
    ring
  rw [harg, e_add_p3, e_int_p3 z, mul_one]

private lemma parseval_ghatP3 (D : ℕ) (hD : 1 ≤ D) (g : ℕ → ℂ) :
    ∑ h ∈ range D, ‖ghatP3 D g h‖ ^ 2 = ((D : ℝ)⁻¹) * ∑ u ∈ range D, ‖g u‖ ^ 2 := by
  have hDc0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hC :
      ((∑ h ∈ range D, ‖ghatP3 D g h‖ ^ 2 : ℝ) : ℂ) =
      (((D : ℝ)⁻¹ * ∑ u ∈ range D, ‖g u‖ ^ 2 : ℝ) : ℂ) := by
    have hnormSq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      hnormSq]
    simp_rw [ghatP3, map_mul, map_inv₀, map_natCast, map_sum, map_mul, conj_e_p3]
    have h1 :
        ∑ h ∈ range D,
          ((D : ℂ)⁻¹ * ∑ u ∈ range D, g u * e (-((h : ℝ) * (u : ℝ) / (D : ℝ)))) *
          ((D : ℂ)⁻¹ * ∑ v ∈ range D, starRingEnd ℂ (g v) * e (- -((h : ℝ) * (v : ℝ) / (D : ℝ)))) =
        ((D : ℂ)⁻¹) ^ 2 *
          ∑ u ∈ range D, ∑ v ∈ range D, g u * starRingEnd ℂ (g v) *
            ∑ h ∈ range D, e ((((v : ℤ) - (u : ℤ) : ℤ) : ℝ) * (h : ℝ) / (D : ℝ)) := by
      have hpull : ∀ h ∈ range D,
          ((D : ℂ)⁻¹ * ∑ u ∈ range D, g u * e (-((h : ℝ) * (u : ℝ) / (D : ℝ)))) *
          ((D : ℂ)⁻¹ * ∑ v ∈ range D, starRingEnd ℂ (g v) * e (- -((h : ℝ) * (v : ℝ) / (D : ℝ)))) =
          ((D : ℂ)⁻¹) ^ 2 *
            ∑ u ∈ range D, ∑ v ∈ range D, g u * starRingEnd ℂ (g v) *
              e ((((v : ℤ) - (u : ℤ) : ℤ) : ℝ) * (h : ℝ) / (D : ℝ)) := by
        intro h _
        rw [sq, show ((D : ℂ)⁻¹ * ∑ u ∈ range D, g u * e (-((h : ℝ) * (u : ℝ) / (D : ℝ)))) *
            ((D : ℂ)⁻¹ * ∑ v ∈ range D, starRingEnd ℂ (g v) * e (- -((h : ℝ) * (v : ℝ) / (D : ℝ)))) =
            ((D : ℂ)⁻¹ * (D : ℂ)⁻¹) *
            ((∑ u ∈ range D, g u * e (-((h : ℝ) * (u : ℝ) / (D : ℝ)))) *
             (∑ v ∈ range D, starRingEnd ℂ (g v) * e (- -((h : ℝ) * (v : ℝ) / (D : ℝ))))) by ring]
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [show (g u * e (-((h : ℝ) * (u : ℝ) / (D : ℝ)))) *
            (starRingEnd ℂ (g v) * e (- -((h : ℝ) * (v : ℝ) / (D : ℝ)))) =
            (g u * starRingEnd ℂ (g v)) *
            (e (-((h : ℝ) * (u : ℝ) / (D : ℝ))) * e (- -((h : ℝ) * (v : ℝ) / (D : ℝ)))) by ring]
        rw [← e_add_p3]; congr 2; push_cast; ring
      rw [Finset.sum_congr rfl hpull, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => by rw [← Finset.mul_sum]
    rw [h1]
    have hdiag :
        ∑ u ∈ range D, ∑ v ∈ range D, g u * starRingEnd ℂ (g v) *
          ∑ h ∈ range D, e ((((v : ℤ) - (u : ℤ) : ℤ) : ℝ) * (h : ℝ) / (D : ℝ)) =
        (D : ℂ) * ∑ u ∈ range D, g u * starRingEnd ℂ (g u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hult : u < D := Finset.mem_range.mp hu
      have hinner : ∀ v ∈ range D,
          g u * starRingEnd ℂ (g v) *
            ∑ h ∈ range D, e ((((v : ℤ) - (u : ℤ) : ℤ) : ℝ) * (h : ℝ) / (D : ℝ)) =
          if v = u then (D : ℂ) * (g u * starRingEnd ℂ (g u)) else 0 := by
        intro v hv
        have hvlt : v < D := Finset.mem_range.mp hv
        rw [sum_e_orth_p3 D hD ((v : ℤ) - (u : ℤ))]
        have hiff : ((D : ℤ) ∣ (v : ℤ) - (u : ℤ)) ↔ v = u := by
          constructor
          · intro ⟨t, ht⟩
            have hlt : -(D : ℤ) < (v : ℤ) - (u : ℤ) ∧ (v : ℤ) - (u : ℤ) < (D : ℤ) := by omega
            have ht0 : t = 0 := by nlinarith
            subst ht0; omega
          · rintro rfl; exact ⟨0, by ring⟩
        by_cases hvu : v = u
        · subst hvu; rw [if_pos (hiff.mpr rfl), if_pos rfl]; ring
        · rw [if_neg (mt hiff.mp hvu), if_neg hvu]; simp
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (range D) u]; simp [hu]
    rw [hdiag]; field_simp [hDc0]
  exact_mod_cast hC

private lemma sum_ghatP3_le_sqrt (D : ℕ) (hD : 1 ≤ D) (g : ℕ → ℂ) (hg : ∀ u < D, ‖g u‖ ≤ 1) :
    ∑ h ∈ range D, ‖ghatP3 D g h‖ ≤ Real.sqrt (D : ℝ) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range D) (fun _ => (1 : ℝ)) (fun h => ‖ghatP3 D g h‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
  rw [parseval_ghatP3 D hD g] at hcs
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_g : ∑ u ∈ range D, ‖g u‖ ^ 2 ≤ (D : ℝ) := by
    calc ∑ u ∈ range D, ‖g u‖ ^ 2
        ≤ ∑ _u ∈ range D, (1 : ℝ) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have h1 := hg u (Finset.mem_range.mp hu)
          nlinarith [norm_nonneg (g u)]
      _ = (D : ℝ) := by simp
  have hsq : (∑ h ∈ range D, ‖ghatP3 D g h‖) ^ 2 ≤ (D : ℝ) := by
    calc (∑ h ∈ range D, ‖ghatP3 D g h‖) ^ 2
        ≤ (D : ℝ) * (((D : ℝ)⁻¹) * ∑ u ∈ range D, ‖g u‖ ^ 2) := hcs
      _ = ∑ u ∈ range D, ‖g u‖ ^ 2 := by field_simp [hD0]
      _ ≤ (D : ℝ) := hsum_g
  exact Real.le_sqrt_of_sq_le hsq

private lemma norm_dirKernelP3_le_one (B M h : ℕ) (hB : 1 ≤ B) : ‖dirKernelP3 B M h‖ ≤ 1 := by
  unfold dirKernelP3
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
  calc (B : ℝ)⁻¹ * ‖∑ r ∈ range B, e (-((h : ℝ) * (r : ℝ) / (M : ℝ)))‖
      ≤ (B : ℝ)⁻¹ * ∑ r ∈ range B, ‖e (-((h : ℝ) * (r : ℝ) / (M : ℝ)))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = (B : ℝ)⁻¹ * (B : ℝ) := by simp [norm_e_p3]
    _ = 1 := inv_mul_cancel₀ hBpos.ne'

private lemma norm_dirKernelP3_le_geom (B M h : ℕ) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hdn : 0 < dnint (-((h : ℝ) / (M : ℝ)))) :
    ‖dirKernelP3 B M h‖ ≤ 1 / (2 * (B : ℝ) * dnint (-((h : ℝ) / (M : ℝ)))) := by
  unfold dirKernelP3
  set s : ℝ := -((h : ℝ) / (M : ℝ))
  have hrew : ∀ r : ℕ, e (-((h : ℝ) * (r : ℝ) / (M : ℝ))) = (e s) ^ r := by
    intro r; rw [← e_nat_mul_p3]; congr 1; simp [s]; ring
  simp_rw [hrew]
  have hne : e s ≠ 1 := by
    intro heq
    have := four_mul_dnint_le_norm_e_sub_one_p3 s
    rw [heq, sub_self, norm_zero] at this; linarith
  rw [geom_sum_eq hne, norm_mul, norm_inv, Complex.norm_natCast, norm_div]
  have hnum : ‖(e s) ^ B - 1‖ ≤ 2 := by
    calc ‖(e s) ^ B - 1‖ ≤ ‖(e s) ^ B‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_e_p3, norm_one]; norm_num
  have hden := four_mul_dnint_le_norm_e_sub_one_p3 s
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
  calc (B : ℝ)⁻¹ * (‖(e s) ^ B - 1‖ / ‖e s - 1‖)
      ≤ (B : ℝ)⁻¹ * (2 / (4 * dnint s)) :=
        mul_le_mul_of_nonneg_left (div_le_div₀ (by norm_num) hnum (by linarith) hden) (by positivity)
    _ = 1 / (2 * (B : ℝ) * dnint s) := by field_simp [hBpos.ne', hdn.ne']; ring

private lemma dnint_neg_ge_min_p3 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    min x (1 - x) ≤ dnint (-x) := by
  unfold dnint
  have hround : round (-x) = 0 ∨ round (-x) = -1 := by
    have h1 : (round (-x) : ℝ) ≤ -x + 1 / 2 := by linarith [(abs_le.mp (abs_sub_round (-x))).1]
    have h2 : -x - 1 / 2 ≤ (round (-x) : ℝ) := by linarith [(abs_le.mp (abs_sub_round (-x))).2]
    have hlt1 : (round (-x) : ℤ) < 1 := by exact_mod_cast (by linarith : ((round (-x) : ℤ) : ℝ) < 1)
    have hgt2 : (-2 : ℤ) < round (-x) := by exact_mod_cast (by linarith : (-2 : ℝ) < ((round (-x) : ℤ) : ℝ))
    omega
  rcases hround with hr | hr <;> rw [hr]
  · simp [abs_of_nonneg hx0]
  · push_cast; rw [show -x - -1 = 1 - x by ring, abs_of_nonneg (by linarith)]
    exact min_le_right _ _

private lemma sum_dirKernelP3_le (B D h₀ : ℕ) (hB : 1 ≤ B) (hD : 1 ≤ D) (hh₀ : h₀ < D) :
    ∑ j ∈ range B, ‖dirKernelP3 B (B * D) (j * D + h₀)‖ ≤ 3 + Real.log (B : ℝ) := by
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have hBD : 1 ≤ B * D := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hterm : ∀ j ∈ range B,
      ‖dirKernelP3 B (B * D) (j * D + h₀)‖ ≤
        (if j = 0 then (1 : ℝ) else 1 / (2 * (j : ℝ))) +
        (if j = B - 1 then (1 : ℝ) else 1 / (2 * ((B - 1 - j : ℕ) : ℝ))) := by
    intro j hj
    have hjlt : j < B := Finset.mem_range.mp hj
    by_cases hj0 : j = 0
    · subst hj0
      have h1 := norm_dirKernelP3_le_one B (B * D) (0 * D + h₀) hB
      have h2 : 0 ≤ (if (0 : ℕ) = B - 1 then (1 : ℝ) else 1 / (2 * ((B - 1 - 0 : ℕ) : ℝ))) := by
        split_ifs <;> positivity
      rw [if_pos rfl]; linarith
    by_cases hjB : j = B - 1
    · subst hjB
      have h1 := norm_dirKernelP3_le_one B (B * D) ((B - 1) * D + h₀) hB
      have h2 : 0 ≤ (if B - 1 = 0 then (1 : ℝ) else 1 / (2 * ((B - 1 : ℕ) : ℝ))) := by
        split_ifs <;> positivity
      rw [if_pos rfl]; linarith
    have hj_pos : 1 ≤ j := by omega
    have hBj_pos : 1 ≤ B - 1 - j := by omega
    set x : ℝ := ((j * D + h₀ : ℕ) : ℝ) / ((B * D : ℕ) : ℝ)
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x < 1 := (div_lt_one (by positivity : (0 : ℝ) < (B * D : ℕ))).mpr
      (by exact_mod_cast (by nlinarith : j * D + h₀ < B * D))
    have hx_lb : (j : ℝ) / (B : ℝ) ≤ x := by
      calc (j : ℝ) / (B : ℝ) = ((j * D : ℕ) : ℝ) / ((B * D : ℕ) : ℝ) := by
            push_cast; field_simp [hBpos.ne', hDpos.ne']
        _ ≤ x := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right (j * D) h₀) (by positivity)
    have h1x_lb : ((B - 1 - j : ℕ) : ℝ) / (B : ℝ) ≤ 1 - x := by
      have hnum : (B - 1 - j) * D + (j * D + h₀) ≤ B * D := by
        have hsum : (B - 1 - j) + j = B - 1 := by omega
        have hBD_eq : (B - 1) * D + D = B * D := by rw [← add_one_mul]; congr 1; omega
        calc (B - 1 - j) * D + (j * D + h₀) = ((B - 1 - j) + j) * D + h₀ := by ring
          _ = (B - 1) * D + h₀ := by rw [hsum]
          _ ≤ (B - 1) * D + D := by omega
          _ = B * D := hBD_eq
      have hreal : ((B - 1 - j : ℕ) : ℝ) * (D : ℝ) + ((j * D + h₀ : ℕ) : ℝ) ≤ (B : ℝ) * (D : ℝ) := by
        exact_mod_cast hnum
      rw [le_sub_iff_add_le]
      calc ((B - 1 - j : ℕ) : ℝ) / (B : ℝ) + x
          = (((B - 1 - j : ℕ) : ℝ) * (D : ℝ) + ((j * D + h₀ : ℕ) : ℝ)) / ((B * D : ℕ) : ℝ) := by
            simp only [x]; push_cast; field_simp [hBpos.ne', hDpos.ne']
        _ ≤ ((B : ℝ) * (D : ℝ)) / ((B * D : ℕ) : ℝ) := div_le_div_of_nonneg_right hreal (by positivity)
        _ = 1 := by push_cast; field_simp [hBpos.ne', hDpos.ne']
    have hdn_lb : min ((j : ℝ) / (B : ℝ)) (((B - 1 - j : ℕ) : ℝ) / (B : ℝ)) ≤ dnint (-x) :=
      le_trans (min_le_min hx_lb h1x_lb) (dnint_neg_ge_min_p3 hx0 hx1)
    have hdn_pos : 0 < dnint (-x) := lt_of_lt_of_le (lt_min (by positivity) (by positivity)) hdn_lb
    have hgeom := norm_dirKernelP3_le_geom B (B * D) (j * D + h₀) hB hBD hdn_pos
    simp only [hj0, hjB, ↓reduceIte]
    rcases le_or_gt ((j : ℝ) / (B : ℝ)) (((B - 1 - j : ℕ) : ℝ) / (B : ℝ)) with hle | hgt
    · rw [min_eq_left hle] at hdn_lb
      have hbd : 1 / (2 * (B : ℝ) * dnint (-x)) ≤ 1 / (2 * (j : ℝ)) := by
        have h1 : 2 * (j : ℝ) ≤ 2 * (B : ℝ) * dnint (-x) := by
          have := mul_le_mul_of_nonneg_left hdn_lb (by positivity : (0 : ℝ) ≤ 2 * B)
          have hcancel : 2 * (B : ℝ) * ((j : ℝ) / (B : ℝ)) = 2 * (j : ℝ) := by field_simp [hBpos.ne']
          linarith
        exact one_div_le_one_div_of_le (by positivity) h1
      have hpos2 : 0 ≤ 1 / (2 * ((B - 1 - j : ℕ) : ℝ)) := by positivity
      linarith
    · rw [min_eq_right hgt.le] at hdn_lb
      have hbd : 1 / (2 * (B : ℝ) * dnint (-x)) ≤ 1 / (2 * ((B - 1 - j : ℕ) : ℝ)) := by
        have h1 : 2 * ((B - 1 - j : ℕ) : ℝ) ≤ 2 * (B : ℝ) * dnint (-x) := by
          have := mul_le_mul_of_nonneg_left hdn_lb (by positivity : (0 : ℝ) ≤ 2 * B)
          have hcancel : 2 * (B : ℝ) * (((B - 1 - j : ℕ) : ℝ) / (B : ℝ)) =
              2 * ((B - 1 - j : ℕ) : ℝ) := by field_simp [hBpos.ne']
          linarith
        exact one_div_le_one_div_of_le (by positivity) h1
      have hpos1 : 0 ≤ 1 / (2 * (j : ℝ)) := by positivity
      linarith
  have hsum1 : ∑ j ∈ range B, (if j = 0 then (1 : ℝ) else 1 / (2 * (j : ℝ))) ≤
      (3 + Real.log (B : ℝ)) / 2 := by
    rcases eq_or_ne B 1 with rfl | hB2
    · simp; norm_num
    · have hsplit : range B = insert 0 (Finset.Icc 1 (B - 1)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have h0 : (if (0 : ℕ) = 0 then (1 : ℝ) else 1 / (2 * ((0 : ℕ) : ℝ))) = 1 := by simp
      rw [h0]
      have htail : ∑ j ∈ Finset.Icc 1 (B - 1), (if j = 0 then (1 : ℝ) else 1 / (2 * (j : ℝ))) =
          (1 / 2) * ∑ j ∈ Finset.Icc 1 (B - 1), (1 : ℝ) / (j : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj0 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
        simp [hj0]; ring
      rw [htail]
      have hharm := harmonic_le_one_add_log_p3 (B - 1) (by omega)
      have hlog : Real.log ((B - 1 : ℕ) : ℝ) ≤ Real.log (B : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.sub_le B 1)
      linarith
  have hsum2 : ∑ j ∈ range B, (if j = B - 1 then (1 : ℝ) else 1 / (2 * ((B - 1 - j : ℕ) : ℝ))) =
      ∑ j ∈ range B, (if j = 0 then (1 : ℝ) else 1 / (2 * (j : ℝ))) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < B := Finset.mem_range.mp hj
    have h1 : (B - 1 - j = B - 1) ↔ (j = 0) := by omega
    have h2 : B - 1 - (B - 1 - j) = j := by omega
    simp only [h1, h2]
  calc ∑ j ∈ range B, ‖dirKernelP3 B (B * D) (j * D + h₀)‖
      ≤ ∑ j ∈ range B, ((if j = 0 then (1 : ℝ) else 1 / (2 * (j : ℝ))) +
          (if j = B - 1 then (1 : ℝ) else 1 / (2 * ((B - 1 - j : ℕ) : ℝ)))) :=
        Finset.sum_le_sum hterm
    _ = _ + _ := Finset.sum_add_distrib
    _ ≤ 3 + Real.log (B : ℝ) := by rw [hsum2]; linarith

private lemma sum_dftOn_l1_le_p3 (B D : ℕ) (hB : 1 ≤ B) (hD : 1 ≤ D) (g : ℕ → ℂ)
    (hg : ∀ u < D, ‖g u‖ ≤ 1) :
    ∑ h ∈ range (B * D), ‖dftOn (B * D) (fun n => g ((n / B) % D)) h‖ ≤
      Real.sqrt (D : ℝ) * (3 + Real.log (B : ℝ)) := by
  have hsplit :
      ∑ h ∈ range (B * D), ‖dftOn (B * D) (fun n => g ((n / B) % D)) h‖ =
      ∑ h₀ ∈ range D, ∑ j ∈ range B,
        ‖dftOn (B * D) (fun n => g ((n / B) % D)) (j * D + h₀)‖ := by
    rw [mul_comm B D, sum_range_mul_split_p3 D B, Finset.sum_comm]
  rw [hsplit]
  calc ∑ h₀ ∈ range D, ∑ j ∈ range B,
          ‖dftOn (B * D) (fun n => g ((n / B) % D)) (j * D + h₀)‖
      = ∑ h₀ ∈ range D, ‖ghatP3 D g h₀‖ *
          ∑ j ∈ range B, ‖dirKernelP3 B (B * D) (j * D + h₀)‖ := by
        refine Finset.sum_congr rfl fun h₀ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [dftOn_factor_p3 B D hB hD g, norm_mul, ghatP3_periodic]
    _ ≤ ∑ h₀ ∈ range D, ‖ghatP3 D g h₀‖ * (3 + Real.log (B : ℝ)) :=
        Finset.sum_le_sum fun h₀ hh₀ =>
          mul_le_mul_of_nonneg_left (sum_dirKernelP3_le B D h₀ hB hD (Finset.mem_range.mp hh₀)) (norm_nonneg _)
    _ = (∑ h₀ ∈ range D, ‖ghatP3 D g h₀‖) * (3 + Real.log (B : ℝ)) := by rw [← Finset.sum_mul]
    _ ≤ Real.sqrt (D : ℝ) * (3 + Real.log (B : ℝ)) := by
        have hlog0 : 0 ≤ 3 + Real.log (B : ℝ) := by
          linarith [Real.log_nonneg (by exact_mod_cast hB : (1 : ℝ) ≤ B)]
        exact mul_le_mul_of_nonneg_right (sum_ghatP3_le_sqrt D hD g hg) hlog0

private lemma cm_pos_and_le_one_p3 {b : ℕ} {cm : ℝ} (hb : 2 ≤ b) (hcm : IsCmin b cm) :
    0 < cm ∧ cm ≤ 1 := by
  obtain ⟨p, hp, hpeq⟩ := hcm.2
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ b := Nat.dvd_of_mem_primeFactors hp
  have hfac_pos : 1 ≤ b.factorization p := Nat.Prime.factorization_pos_of_dvd hp_prime (by omega) hp_dvd
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_prime.one_lt)
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hpow_le : p ^ (b.factorization p) ≤ b := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd b p)
  have hlog_le : (b.factorization p : ℝ) * Real.log (p : ℝ) ≤ Real.log (b : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Nat.pow_pos hp_prime.pos) (by exact_mod_cast hpow_le)
  rw [hpeq]
  exact ⟨div_pos (mul_pos (by exact_mod_cast hfac_pos) hlogp) hlogb, (div_le_one hlogb).mpr hlog_le⟩

private lemma reduced_denom_ge_of_not_dvd_p3 {b j₀ m h : ℕ} {cm : ℝ} (hb : 2 ≤ b) (hcm : IsCmin b cm)
    (hh : 1 ≤ h) (hndvd : ¬ b ^ m ∣ h) :
    ((b ^ j₀ : ℕ) : ℝ) ^ cm ≤ ((b ^ (j₀ + m) / Nat.gcd h (b ^ (j₀ + m)) : ℕ) : ℝ) := by
  set M := b ^ (j₀ + m)
  set d := Nat.gcd h M
  set s := M / d
  have hMpos : 0 < M := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left M (by omega)
  have hdvd_M : d ∣ M := Nat.gcd_dvd_right h M
  have hspos : 0 < s := Nat.div_pos (Nat.le_of_dvd hMpos hdvd_M) hdpos
  have hex_p : ∃ p ∈ b.primeFactors, h.factorization p < m * b.factorization p := by
    by_contra hno
    push_neg at hno
    apply hndvd
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ (by omega)) (by omega)]
    intro p
    rw [Nat.factorization_pow]
    simp only [Finsupp.smul_apply, smul_eq_mul]
    by_cases hp : p ∈ b.primeFactors
    · exact hno p hp
    · have h0 : b.factorization p = 0 := by
        rw [Nat.mem_primeFactors] at hp
        by_contra hne
        have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne)
        have hp_dvd : p ∣ b := (hp_pr.dvd_iff_one_le_factorization (by omega)).mpr (by omega)
        exact hp ⟨hp_pr, hp_dvd, by omega⟩
      simp [h0]
  obtain ⟨p, hp, hvp⟩ := hex_p
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hd_le_h : d.factorization p ≤ h.factorization p :=
    (Nat.factorization_le_iff_dvd hdpos.ne' (by omega)).mpr (Nat.gcd_dvd_left h M) p
  have hs_fac : j₀ * b.factorization p ≤ s.factorization p := by
    have hMd : M = s * d := (Nat.div_mul_cancel hdvd_M).symm
    have hfacM : M.factorization p = s.factorization p + d.factorization p := by
      rw [hMd, Nat.factorization_mul hspos.ne' hdpos.ne', Finsupp.add_apply]
    have hfacM2 : M.factorization p = j₀ * b.factorization p + m * b.factorization p := by
      simp [M, Nat.factorization_pow, add_mul]
    omega
  have hp_pow_dvd : p ^ (j₀ * b.factorization p) ∣ s :=
    (hp_prime.pow_dvd_iff_le_factorization hspos.ne').mpr hs_fac
  have hp_pow_le : ((p ^ (j₀ * b.factorization p) : ℕ) : ℝ) ≤ (s : ℝ) :=
    by exact_mod_cast Nat.le_of_dvd hspos hp_pow_dvd
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hlog_ineq : cm * Real.log ((b ^ j₀ : ℕ) : ℝ) ≤ Real.log ((p ^ (j₀ * b.factorization p) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow]
    have h1 : cm * Real.log (b : ℝ) ≤ (b.factorization p : ℝ) * Real.log (p : ℝ) :=
      (le_div_iff₀ hlogb).mp (hcm.1 p hp)
    push_cast; nlinarith
  have hp_pow_pos : (0 : ℝ) < ((p ^ (j₀ * b.factorization p) : ℕ) : ℝ) :=
    by exact_mod_cast Nat.pow_pos hp_prime.pos
  calc ((b ^ j₀ : ℕ) : ℝ) ^ cm
      = Real.exp (Real.log ((b ^ j₀ : ℕ) : ℝ) * cm) := by rw [Real.rpow_def_of_pos (by positivity)]
    _ ≤ Real.exp (Real.log ((p ^ (j₀ * b.factorization p) : ℕ) : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = ((p ^ (j₀ * b.factorization p) : ℕ) : ℝ) := Real.exp_log hp_pow_pos
    _ ≤ (s : ℝ) := hp_pow_le

/-! ## 5. Main Theorem 2: `cor:low-digits-p3` from `thm:covering` (P3) -/

/-- **Paper 1 v4.2, Corollary `cor:low-digits-p3`** (l. 2442–2448) proved unconditionally from
Theorem `thm:covering` (P3). -/
theorem cor_low_digits_p3_of_P3 (hP3 : Spec_thm_covering_P3) : Spec_cor_low_digits_p3 := by
  intro b hb cm hcm θ γ₀ γ₁ hθ1 hθ2 hγ0 hγ01 hγ1
  obtain ⟨hcm_pos, hcm_le⟩ := cm_pos_and_le_one_p3 hb hcm
  set σ₀ : ℝ := γ₀ * cm
  have hσ0_pos : 0 < σ₀ := mul_pos hγ0 hcm_pos
  have hσ0_lt : σ₀ < γ₁ := lt_of_le_of_lt (mul_le_of_le_one_right hγ0.le hcm_le) hγ01
  set c₀ : ℝ := cft θ σ₀ γ₁
  have hc₀_pos : 0 < c₀ := by
    simp only [c₀, cft]
    exact mul_pos (by norm_num) (lt_min (by linarith) (by linarith))
  set ρ : ℝ := c₀ / 3
  set ρ₀ : ℝ := c₀ / 3
  set Clog : ℝ := 3 + γ₁ / (c₀ / 6)
  have hClog_pos : 0 < Clog := by
    have hγ1pos : 0 < γ₁ := by linarith
    have hc6pos : 0 < c₀ / 6 := by linarith
    exact add_pos (by norm_num) (div_pos hγ1pos hc6pos)
  obtain ⟨K', hK'pos, hK'⟩ :=
    hP3 θ σ₀ γ₁ ρ Clog hθ1 hθ2 hσ0_pos hσ0_lt hγ1 (by positivity) (by simp [ρ]; linarith) hClog_pos.le
  refine ⟨ρ₀, by simp [ρ₀]; positivity, c₀ - ρ, by simp [ρ]; linarith, 2 * K', by positivity, ?_⟩
  intro N Q hN hQ hQ_le j₀ m hm hm_le hbj0 hbjm g hg f hf a ha L U hLU
  set B := b ^ j₀
  set D := b ^ m
  set M := B * D
  have hB : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
  have hD : 1 ≤ D := Nat.one_le_pow _ _ (by omega)
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hM_eq : M = b ^ (j₀ + m) := (pow_add b j₀ m).symm
  have hNpos : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  -- Define 1-bounded centered weight F'(n) = (1/2) * (lowDigitFn b j₀ m g n - lowDigitMean b m g)
  set F' : ℕ → ℂ := fun n => (1 / 2 : ℂ) * (lowDigitFn b j₀ m g n - lowDigitMean b m g)
  have hmean_le : ‖lowDigitMean b m g‖ ≤ 1 := by
    unfold lowDigitMean
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
    calc ((D : ℕ) : ℝ)⁻¹ * ‖∑ u ∈ range D, g u‖
        ≤ ((D : ℕ) : ℝ)⁻¹ * ∑ u ∈ range D, ‖g u‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ ((D : ℕ) : ℝ)⁻¹ * ∑ _u ∈ range D, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu => hg u (Finset.mem_range.mp hu)) (by positivity)
      _ = ((D : ℕ) : ℝ)⁻¹ * (D : ℝ) := by simp
      _ = 1 := inv_mul_cancel₀ hDpos.ne'
  have hF'1 : ∀ n, ‖F' n‖ ≤ 1 := by
    intro n
    simp only [F', norm_mul, norm_div, norm_one, Complex.norm_ofNat]
    have hFn : ‖lowDigitFn b j₀ m g n‖ ≤ 1 := hg _ (Nat.mod_lt _ (by omega))
    have hdiff : ‖lowDigitFn b j₀ m g n - lowDigitMean b m g‖ ≤ 2 := by
      calc ‖lowDigitFn b j₀ m g n - lowDigitMean b m g‖
          ≤ ‖lowDigitFn b j₀ m g n‖ + ‖lowDigitMean b m g‖ := norm_sub_le _ _
        _ ≤ 2 := by linarith
    linarith
  have hF'per : ∀ n, F' n = F' (n % M) := by
    intro n
    simp only [F']
    congr 2
    unfold lowDigitFn
    have hmod : (n / B) % D = ((n % (B * D)) / B) % D := by
      have h2 : n / B = (n / (B * D)) * D + (n % (B * D)) / B := by
        conv_lhs => rw [← Nat.div_add_mod n (B * D)]
        rw [mul_assoc, Nat.mul_add_div (by omega : 0 < B)]; ring
      rw [h2, Nat.mul_add_mod_self_right]
    exact congrArg g hmod
  have hF'0 : dftOn M F' 0 = 0 := by
    unfold dftOn
    simp only [F', Nat.cast_zero, zero_mul, zero_div, neg_zero, e_zero_p3, mul_one]
    have hpull :
        ((M : ℂ)⁻¹) * ∑ n ∈ range M, (1 / 2 : ℂ) * (lowDigitFn b j₀ m g n - lowDigitMean b m g) =
        (1 / 2 : ℂ) * (dftOn M (lowDigitFn b j₀ m g) 0 - lowDigitMean b m g) := by
      unfold dftOn
      simp only [Nat.cast_zero, zero_mul, zero_div, neg_zero, e_zero_p3, mul_one,
        ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hMc0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hMc0]
    rw [hpull, dftOn_zero_eq_mean_p3 b j₀ m hb g, sub_self, mul_zero]
  have hdft_nz : ∀ h ∈ Finset.Ico 1 M, dftOn M F' h = (1 / 2 : ℂ) * dftOn M (lowDigitFn b j₀ m g) h := by
    intro h hh
    have hh1 : 1 ≤ h := (Finset.mem_Ico.mp hh).1
    have hhM : h < M := (Finset.mem_Ico.mp hh).2
    unfold dftOn
    have hconst : ∑ n ∈ range M, lowDigitMean b m g * e (-((h : ℝ) * (n : ℝ) / (M : ℝ))) = 0 := by
      rw [← Finset.mul_sum]
      have hrew : ∀ n : ℕ, e (-((h : ℝ) * (n : ℝ) / (M : ℝ))) =
          e (((-(h : ℤ) : ℤ) : ℝ) * (n : ℝ) / (M : ℝ)) := by
        intro n; congr 1; push_cast; ring
      simp_rw [hrew]
      rw [sum_e_orth_p3 M hM (-(h : ℤ))]
      have hndvd : ¬ (M : ℤ) ∣ -(h : ℤ) := by
        intro ⟨t, ht⟩
        have hd : M ∣ h := Int.natCast_dvd_natCast.mp ⟨-t, by linarith⟩
        exact Nat.not_dvd_of_pos_of_lt (by omega) hhM hd
      rw [if_neg hndvd, mul_zero]
    have hsub_sum :
        ∑ n ∈ range M, F' n * e (-((h : ℝ) * (n : ℝ) / (M : ℝ))) =
        (1 / 2 : ℂ) * ∑ n ∈ range M, lowDigitFn b j₀ m g n * e (-((h : ℝ) * (n : ℝ) / (M : ℝ))) := by
      calc ∑ n ∈ range M, ((1 / 2 : ℂ) * (lowDigitFn b j₀ m g n - lowDigitMean b m g)) *
              e (-((h : ℝ) * (n : ℝ) / (M : ℝ)))
          = (1 / 2 : ℂ) * ∑ n ∈ range M,
              (lowDigitFn b j₀ m g n * e (-((h : ℝ) * (n : ℝ) / (M : ℝ))) -
               lowDigitMean b m g * e (-((h : ℝ) * (n : ℝ) / (M : ℝ)))) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
        _ = (1 / 2 : ℂ) * ((∑ n ∈ range M, lowDigitFn b j₀ m g n * e (-((h : ℝ) * (n : ℝ) / (M : ℝ)))) -
              (∑ n ∈ range M, lowDigitMean b m g * e (-((h : ℝ) * (n : ℝ) / (M : ℝ))))) := by
            rw [Finset.sum_sub_distrib]
        _ = (1 / 2 : ℂ) * ∑ n ∈ range M, lowDigitFn b j₀ m g n * e (-((h : ℝ) * (n : ℝ) / (M : ℝ))) := by
            rw [hconst, sub_zero]
    rw [hsub_sum]; ring
  have hF'supp : ∀ h ∈ Finset.Ico 1 M, dftOn M F' h ≠ 0 → N ^ σ₀ ≤ ((M / Nat.gcd h M : ℕ) : ℝ) := by
    intro h hh hne
    have hh1 : 1 ≤ h := (Finset.mem_Ico.mp hh).1
    have hhM : h < M := (Finset.mem_Ico.mp hh).2
    have hndvd : ¬ D ∣ h := by
      intro hDh
      have hndvdM : ¬ M ∣ h := Nat.not_dvd_of_pos_of_lt (by omega) hhM
      have h0 : dftOn M (lowDigitFn b j₀ m g) h = 0 := by
        unfold lowDigitFn
        rw [dftOn_factor_p3 B D hB hD g h, dirKernelP3_eq_zero_of_dvd B D h hB hD hDh hndvdM, mul_zero]
      rw [hdft_nz h hh, h0, mul_zero] at hne
      exact hne rfl
    have h1 : N ^ σ₀ ≤ ((B : ℕ) : ℝ) ^ cm := by
      simp only [σ₀]; rw [Real.rpow_mul hNpos.le]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hNpos.le _) hbj0 hcm_pos.le
    have h2 := @reduced_denom_ge_of_not_dvd_p3 b j₀ m h cm hb hcm hh1 hndvd
    rw [← hM_eq] at h2
    exact h1.trans h2
  have hF'l1 : ∑ h ∈ range M, ‖dftOn M F' h‖ ≤ Clog * N ^ ρ := by
    have hsplit : range M = insert 0 (Finset.Ico 1 M) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hl1_1 : ∑ h ∈ range M, ‖dftOn M F' h‖ ≤ Real.sqrt (D : ℝ) * (3 + Real.log (B : ℝ)) := by
      rw [hsplit, Finset.sum_insert (by simp), hF'0, norm_zero, zero_add]
      have hsub : Finset.Ico 1 M ⊆ range M := fun x hx => Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2
      calc ∑ h ∈ Finset.Ico 1 M, ‖dftOn M F' h‖
          = (1 / 2 : ℝ) * ∑ h ∈ Finset.Ico 1 M, ‖dftOn M (lowDigitFn b j₀ m g) h‖ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun h hh => ?_
            rw [hdft_nz h hh, norm_mul, norm_div, norm_one, Complex.norm_ofNat]
        _ ≤ 1 * ∑ h ∈ range M, ‖dftOn M (lowDigitFn b j₀ m g) h‖ := by
            apply mul_le_mul (by norm_num)
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _)
              (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by norm_num)
        _ ≤ Real.sqrt (D : ℝ) * (3 + Real.log (B : ℝ)) := by
            rw [one_mul]; exact sum_dftOn_l1_le_p3 B D hB hD g hg
    have hsqrtD : Real.sqrt (D : ℝ) ≤ N ^ (c₀ / 6) := by
      have hD_le : (D : ℝ) ≤ N ^ ρ₀ := by
        have hmlog : (m : ℝ) * Real.log (b : ℝ) ≤ ρ₀ * Real.log N := by
          have hm_le' : (m : ℝ) ≤ (ρ₀ * Real.log N) / Real.log (b : ℝ) := by
            simpa [mul_div_assoc] using hm_le
          exact (le_div_iff₀ hlogb).mp hm_le'
        calc (D : ℝ) = Real.exp ((m : ℝ) * Real.log (b : ℝ)) := by
              simp only [D, Nat.cast_pow, ← Real.log_pow]
              exact (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp (ρ₀ * Real.log N) := Real.exp_le_exp.mpr hmlog
          _ = N ^ ρ₀ := by rw [Real.rpow_def_of_pos hNpos, mul_comm]
      calc Real.sqrt (D : ℝ) = (D : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
        _ ≤ (N ^ ρ₀) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hD_le (by norm_num)
        _ = N ^ (c₀ / 6) := by rw [← Real.rpow_mul hNpos.le]; congr 1; simp [ρ₀]; ring
    have hlogB : 3 + Real.log (B : ℝ) ≤ Clog * N ^ (c₀ / 6) := by
      have hB_le : (B : ℝ) ≤ N ^ γ₁ := by
        have hBM : B ≤ b ^ (j₀ + m) := Nat.pow_le_pow_right (by omega) (Nat.le_add_right j₀ m)
        exact le_trans (by exact_mod_cast hBM) hbjm
      have hlogB_le : Real.log (B : ℝ) ≤ γ₁ * Real.log N := by
        have := Real.log_le_log (by positivity) hB_le
        rwa [Real.log_rpow hNpos] at this
      have hlogN_le := log_le_rpow_div_p3 hN1 (by positivity : (0 : ℝ) < c₀ / 6)
      have hNr1 : 1 ≤ N ^ (c₀ / 6) := Real.one_le_rpow hN1 (by positivity)
      calc 3 + Real.log (B : ℝ)
          ≤ 3 + γ₁ * Real.log N := by linarith
        _ ≤ 3 * N ^ (c₀ / 6) + γ₁ * (N ^ (c₀ / 6) / (c₀ / 6)) := by
            have := mul_le_mul_of_nonneg_left hlogN_le (by linarith : 0 ≤ γ₁); linarith
        _ = Clog * N ^ (c₀ / 6) := by simp [Clog]; ring
    calc ∑ h ∈ range M, ‖dftOn M F' h‖
        ≤ Real.sqrt (D : ℝ) * (3 + Real.log (B : ℝ)) := hl1_1
      _ ≤ N ^ (c₀ / 6) * (Clog * N ^ (c₀ / 6)) := by
          have h3B : 0 ≤ 3 + Real.log (B : ℝ) := by
            linarith [Real.log_nonneg (by exact_mod_cast hB : (1 : ℝ) ≤ B)]
          exact mul_le_mul hsqrtD hlogB h3B (by positivity)
      _ = Clog * (N ^ (c₀ / 6) * N ^ (c₀ / 6)) := by ring
      _ = Clog * N ^ ρ := by rw [← Real.rpow_add hNpos]; congr 2; simp [ρ]; ring
  -- Invoke (P3) on F' and rescale back by 2
  have hM_le : (M : ℝ) ≤ N ^ γ₁ := by rw [hM_eq]; exact hbjm
  have hP3_res := hK' N Q hN hQ hQ_le M F' hM hM_le hF'1 hF'per hF'0 hF'supp hF'l1 f hf a ha L U hLU
  have hscale : SfWeightChoice f (fun n => lowDigitFn b j₀ m g n - lowDigitMean b m g) N Q a L U =
      2 * SfWeightChoice f F' N Q a L U := by
    unfold SfWeightChoice
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hinner :
        (∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
          if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] then
            f n * (lowDigitFn b j₀ m g n - lowDigitMean b m g) else 0) =
        (2 : ℂ) * ∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
          if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] then f n * F' n else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs
      · simp only [F']; ring
      · simp
    rw [hinner, norm_mul, Complex.norm_ofNat]
  rw [hscale]
  calc 2 * SfWeightChoice f F' N Q a L U
      ≤ 2 * (K' * N ^ (1 - (c₀ - ρ))) := mul_le_mul_of_nonneg_left hP3_res (by norm_num)
    _ = (2 * K') * N ^ (1 - (c₀ - ρ)) := by ring

/-! ## 6. Direct Composition & Non-Vacuity Check -/

/-- **Direct corollary**: `prop:small-height` implies `cor:low-digits-p3` via `(P3)`. -/
theorem cor_low_digits_p3_of_small_height (hSH : Spec_prop_small_height) :
    Spec_cor_low_digits_p3 :=
  cor_low_digits_p3_of_P3 (thm_covering_P3_of_small_height hSH)

/-- Non-vacuity witness for `Spec_thm_covering_P3` and `Spec_cor_low_digits_p3`:
concrete parameters `θ = 4/9`, `σ₀ = 1/30`, `σ₁ = 1/15` satisfy all preconditions and `cft > 0`. -/
theorem covering_P3_nonvacuity :
    (4 / 9 : ℝ) ≤ 4 / 9 ∧ (4 / 9 : ℝ) < 1 / 2 ∧
    (0 : ℝ) < 1 / 30 ∧ (1 / 30 : ℝ) < 1 / 15 ∧ (1 / 15 : ℝ) < 1 - 2 * (4 / 9 : ℝ) ∧
    0 < cft (4 / 9) (1 / 30) (1 / 15) := by
  refine ⟨le_rfl, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  unfold cft
  norm_num

end DigitSums.H1.Covering
