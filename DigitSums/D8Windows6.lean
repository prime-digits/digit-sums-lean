import Mathlib
import DigitSums.D8Windows5
import DigitSums.D8DivMoments

/-!
# D8 Section 5, sixth part (work package D8-W6): Proposition W, Step 1

Paper: `papers-staging/D8-central-without-note/central_without_the_note.tex`, Section 5, proof of
Proposition `prop:wg15-W`, Step 1: "Cauchy–Schwarz in `u` and Lemma `lem:wg15-V` in `v` with step
`d` give `|S| ≪ UV(L^5 R^{-1/2} + L^{7.25} ε_T^{1/4})`, where
`Σ_{0<|r|<R} Σ_v |T(r,v)|² = 2RVU²ε_T` and `T(r,v) = Σ_{u∈I(v,r)} f(u(v+dr)) conj f(uv)`."
The same step with explicit constants is printed in the proof of Theorem `thm:CN-explicit`:
`|S_box| ≤ √2 (MK A₂B₂)^{1/2} R^{-1/2} + 2 (MK)^{1/2} A₂^{1/2} (K B₄)^{1/4} ε_T^{1/4}`.

* `step1` (**Lean-checked**): for any `|F| ≤ 1`, coefficients `a, b`, `R ≥ 1`, `dR ≤ V`:
  `|S|² ≤ A₂ (2V/R) (U B₂ + 2 √B₄ √(R Σ_{1≤r<R} Σ_v |T(r,v)|²))`, with
  `A₂ = Σ_u |a_u|²`, `B₂ = Σ_v |b_v|²`, `B₄ = Σ_v |b_v|⁴` over the dyadic ranges.
* Lemma `lem:div-moments` is used from `D8DivMoments` (`sum_tau_sq_le`, `sum_tau_pow_four_le`).

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

set_option autoImplicit false

namespace DigitSums.D8Windows6

open Finset ComplexConjugate DigitSums.D8Interfaces DigitSums.D8Windows2 DigitSums.D8Windows5
  DigitSums.D8Coverage

/-! ## Lemma `lem:div-moments`(b), from `D8DivMoments` -/

theorem tau_eq_tauk (n : ℕ) : tau n = D8DivMoments.tauk 2 n := by
  rw [D8DivMoments.tauk_two_eq_sigma_zero, ArithmeticFunction.sigma_zero_apply]; rfl

/-- `Σ_{0<n≤N} τ(n)^k` over a subrange, for `k = 2, 4`, from `D8DivMoments`. -/
theorem sum_tau_pow_le (k : ℕ) (I : Finset ℕ) (N : ℕ) (hI : I ⊆ Ioc 0 N) :
    ∑ u ∈ I, ((tau u : ℝ)) ^ k ≤ ∑ u ∈ Ioc 0 ⌊((N : ℕ) : ℝ)⌋₊, ((D8DivMoments.tauk 2 u : ℕ) : ℝ) ^ k := by
  rw [Nat.floor_natCast]
  refine (sum_le_sum_of_subset_of_nonneg hI (fun _ _ _ => by positivity)).trans (le_of_eq ?_)
  exact sum_congr rfl (fun u _ => by rw [tau_eq_tauk])

/-! ## Cauchy–Schwarz and index conversions -/

theorem norm_sum_mul_sq_le {ι : Type*} (s : Finset ι) (f g : ι → ℂ) :
    ‖∑ i ∈ s, f i * g i‖ ^ 2 ≤ (∑ i ∈ s, ‖f i‖ ^ 2) * (∑ i ∈ s, ‖g i‖ ^ 2) := by
  have h1 : ‖∑ i ∈ s, f i * g i‖ ≤ ∑ i ∈ s, ‖f i‖ * ‖g i‖ :=
    (norm_sum_le _ _).trans (le_of_eq (by simp [norm_mul]))
  have h2 := sum_mul_sq_le_sq_mul_sq s (fun i => ‖f i‖) (fun i => ‖g i‖)
  calc _ ≤ (∑ i ∈ s, ‖f i‖ * ‖g i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

theorem sum_sqrt_le {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ i ∈ s, Real.sqrt (w i) ≤ Real.sqrt (s.card * ∑ i ∈ s, w i) := by
  apply Real.le_sqrt_of_sq_le
  have := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => Real.sqrt (w i))
  simp only [one_pow, sum_const, nsmul_eq_mul, mul_one, one_mul] at this
  refine this.trans (le_of_eq ?_)
  congr 1
  exact sum_congr rfl (fun i _ => Real.sq_sqrt (hw i))

theorem sum_Ico_int' {M : Type} [AddCommMonoid M] (F : ℤ → M) (a N : ℕ) :
    ∑ k ∈ Ico (a : ℤ) (a + N), F k = ∑ k ∈ Ico a (a + N), F (k : ℤ) := by
  symm
  apply sum_nbij' (fun k : ℕ => (k : ℤ)) (fun k : ℤ => k.toNat)
  · intro k hk; simp only [mem_Ico] at hk ⊢; omega
  · intro k hk; simp only [mem_Ico] at hk ⊢; omega
  · intro k _; simp
  · intro k hk; simp only [mem_Ico] at hk; omega
  · intro k _; rfl

theorem Ioc_eq_Ico (V : ℕ) : Ioc V (2 * V) = Ico (V + 1) (V + 1 + V) := by
  ext v; simp only [mem_Ioc, mem_Ico]; omega

/-- A sum of a non-negative function vanishing off `I` over any `t` is at most its sum over `I`. -/
theorem sum_le_of_support {t I : Finset ℕ} (φ : ℕ → ℝ) (h0 : ∀ w, 0 ≤ φ w)
    (hI : ∀ w, w ∉ I → φ w = 0) : ∑ w ∈ t, φ w ≤ ∑ w ∈ I, φ w := by
  classical
  rw [← sum_filter_of_ne (p := fun w => w ∈ I) (fun w _ hw => by
    by_contra h; exact hw (hI w h))]
  apply sum_le_sum_of_subset_of_nonneg
  · intro w hw; exact (mem_filter.1 hw).2
  · intro w _ _; exact h0 w

/-! ## Step 1 -/

/-- The type II box sum `S = Σ_{U<u≤2U} Σ_{V<v≤2V} a_u b_v F(uv) 1_{uv≤x}`. -/
noncomputable def Sbox (U V x : ℕ) (a b F : ℕ → ℂ) : ℂ :=
  ∑ u ∈ Ioc U (2 * U), ∑ v ∈ Ioc V (2 * V), if u * v ≤ x then a u * b v * F (u * v) else 0

/-- `T(r, v) = Σ_{u ∈ I(v,r)} F(u(v+dr)) conj F(uv)`, `I(v,r) = {U < u ≤ 2U : u(v+dr) ≤ x, uv ≤ x}`. -/
noncomputable def Tcorr (U x d : ℕ) (F : ℕ → ℂ) (r v : ℕ) : ℂ :=
  ∑ u ∈ Ioc U (2 * U), if u * (v + d * r) ≤ x ∧ u * v ≤ x then F (u * (v + d * r)) * conj (F (u * v))
    else 0

/-- **Step 1 of the proof of Proposition `prop:wg15-W`** (Cauchy–Schwarz in `u`, Lemma
`lem:wg15-V` in `v` with step `d`, Cauchy–Schwarz over `v`; Lean-checked):
`|S|² ≤ A₂ (2V/R) (U B₂ + 2 √B₄ √(R Σ_{1≤r<R} Σ_{V<v≤2V} |T(r,v)|²))`. -/
theorem step1 (U V x d R : ℕ) (a b F : ℕ → ℂ) (hF : ∀ y, ‖F y‖ ≤ 1) (hR : 1 ≤ R)
    (hdR : d * R ≤ V) :
    ‖Sbox U V x a b F‖ ^ 2 ≤ (∑ u ∈ Ioc U (2 * U), ‖a u‖ ^ 2) * (2 * V / R) *
      (U * ∑ v ∈ Ioc V (2 * V), ‖b v‖ ^ 2 + 2 * Real.sqrt (∑ v ∈ Ioc V (2 * V), ‖b v‖ ^ 4) *
        Real.sqrt (R * ∑ r ∈ Ico 1 R, ∑ v ∈ Ioc V (2 * V), ‖Tcorr U x d F r v‖ ^ 2)) := by
  classical
  set I := Ioc V (2 * V) with hI
  set g : ℕ → ℕ → ℂ := fun u v => if u * v ≤ x then b v * F (u * v) else 0 with hg
  set gt : ℕ → ℕ → ℂ := fun u v => if v ∈ I then g u v else 0 with hgt
  set A2 := ∑ u ∈ Ioc U (2 * U), ‖a u‖ ^ 2
  set B2 := ∑ v ∈ I, ‖b v‖ ^ 2
  set B4 := ∑ v ∈ I, ‖b v‖ ^ 4
  set W : ℕ → ℝ := fun r => ∑ v ∈ I, ‖Tcorr U x d F r v‖ ^ 2 with hW
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  -- (1) Cauchy–Schwarz in u
  have hS : Sbox U V x a b F = ∑ u ∈ Ioc U (2 * U), a u * ∑ v ∈ I, g u v := by
    unfold Sbox
    refine sum_congr rfl (fun u _ => ?_)
    rw [mul_sum]
    refine sum_congr rfl (fun v _ => ?_)
    simp only [hg]; split_ifs <;> ring
  have hCS := norm_sum_mul_sq_le (Ioc U (2 * U)) a (fun u => ∑ v ∈ I, g u v)
  rw [← hS] at hCS
  -- (2) van der Corput in v for each u
  have hvdc : ∀ u, ‖∑ v ∈ I, g u v‖ ^ 2 ≤ 2 * V / R * (∑ v ∈ I, ‖g u v‖ ^ 2 +
      2 * ∑ r ∈ Ico 1 R, (1 - (r : ℝ) / R) *
        (∑ v ∈ I, gt u (v + d * r) * conj (g u v)).re) := by
    intro u
    set z : ℤ → ℂ := fun k => if k ∈ Ico ((V + 1 : ℕ) : ℤ) ((V + 1 : ℕ) + V) then gt u k.toNat else 0
      with hz
    have hzs : ∀ k, k ∉ Ico ((V + 1 : ℕ) : ℤ) ((V + 1 : ℕ) + V) → z k = 0 := by
      intro k hk; simp only [hz]; rw [if_neg hk]
    have h := lemma_wg15_V z ((V + 1 : ℕ) : ℤ) V d R hR hdR hzs
    have hzk : ∀ k ∈ Ico (V + 1) (V + 1 + V), z (k : ℤ) = g u k := by
      intro k hk
      simp only [hz, gt]
      rw [if_pos (by simp only [mem_Ico] at hk ⊢; omega), Int.toNat_natCast,
        if_pos (by rw [hI, Ioc_eq_Ico]; exact hk)]
    have hzk2 : ∀ r : ℕ, ∀ k ∈ Ico (V + 1) (V + 1 + V),
        z ((k : ℤ) + (d : ℤ) * (r : ℤ)) = gt u (k + d * r) := by
      intro r k hk
      simp only [hz]
      have e : ((k : ℤ) + (d : ℤ) * (r : ℤ)) = ((k + d * r : ℕ) : ℤ) := by push_cast; ring
      rw [e, Int.toNat_natCast]
      by_cases hm : k + d * r ∈ I
      · rw [if_pos]; rw [hI, Ioc_eq_Ico] at hm; simp only [mem_Ico] at hm ⊢; omega
      · rw [if_neg (by rw [hI, Ioc_eq_Ico] at hm; simp only [mem_Ico] at hm ⊢; push_cast; omega)]
        simp only [gt]; rw [if_neg hm]
    have hIe : I = Ico (V + 1) (V + 1 + V) := by rw [hI, Ioc_eq_Ico]
    have hs1 : ∑ k ∈ Ico ((V + 1 : ℕ) : ℤ) ((V + 1 : ℕ) + V), z k = ∑ v ∈ I, g u v := by
      rw [sum_Ico_int', hIe]; exact sum_congr rfl hzk
    have hs2 : ∑ k ∈ Ico ((V + 1 : ℕ) : ℤ) ((V + 1 : ℕ) + V), ‖z k‖ ^ 2 = ∑ v ∈ I, ‖g u v‖ ^ 2 := by
      rw [sum_Ico_int' (fun k => ‖z k‖ ^ 2), hIe]
      exact sum_congr rfl (fun k hk => by rw [hzk k hk])
    have hs3 : ∀ r : ℕ, ∑ k ∈ Ico ((V + 1 : ℕ) : ℤ) ((V + 1 : ℕ) + V),
        z (k + (d : ℤ) * (r : ℤ)) * conj (z k) = ∑ v ∈ I, gt u (v + d * r) * conj (g u v) := by
      intro r
      rw [sum_Ico_int' (fun k => z (k + (d : ℤ) * (r : ℤ)) * conj (z k)), hIe]
      exact sum_congr rfl (fun k hk => by rw [hzk2 r k hk, hzk k hk])
    rw [hs1, hs2] at h
    simp only [hs3] at h
    exact h
  -- (3) sum over u
  have hdiag : ∑ u ∈ Ioc U (2 * U), ∑ v ∈ I, ‖g u v‖ ^ 2 ≤ U * B2 := by
    calc _ ≤ ∑ u ∈ Ioc U (2 * U), B2 := by
          apply sum_le_sum; intro u _; apply sum_le_sum; intro v _
          simp only [hg]; split_ifs
          · rw [norm_mul]
            have h0 := norm_nonneg (b v)
            have h2 : ‖b v‖ * ‖F (u * v)‖ ≤ ‖b v‖ := by
              have := mul_le_mul_of_nonneg_left (hF (u * v)) h0; linarith
            exact pow_le_pow_left₀ (by positivity) h2 2
          · simp
      _ = U * B2 := by rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, show 2 * U - U = U by omega]
  have hcross : ∀ r ∈ Ico 1 R, ∑ u ∈ Ioc U (2 * U), (∑ v ∈ I, gt u (v + d * r) * conj (g u v)).re ≤
      Real.sqrt B4 * Real.sqrt (W r) := by
    intro r _
    have hid : ∑ u ∈ Ioc U (2 * U), ∑ v ∈ I, gt u (v + d * r) * conj (g u v) =
        ∑ v ∈ I, ((if v + d * r ∈ I then b (v + d * r) else 0) * conj (b v)) * Tcorr U x d F r v := by
      rw [sum_comm]
      refine sum_congr rfl (fun v _ => ?_)
      unfold Tcorr
      rw [mul_sum]
      refine sum_congr rfl (fun u _ => ?_)
      simp only [hgt, hg]
      by_cases h1 : v + d * r ∈ I <;> by_cases h2 : u * (v + d * r) ≤ x <;>
        by_cases h3 : u * v ≤ x <;>
        simp only [h1, h2, h3, if_true, if_false, true_and, and_true, and_false, false_and,
          map_zero, mul_zero, zero_mul, map_mul, and_self] <;> ring
    rw [← Complex.re_sum, hid]
    refine (Complex.re_le_norm _).trans ?_
    have h := norm_sum_mul_sq_le I (fun v => (if v + d * r ∈ I then b (v + d * r) else 0) * conj (b v))
      (fun v => Tcorr U x d F r v)
    have hb4 : ∑ v ∈ I, ‖(if v + d * r ∈ I then b (v + d * r) else 0) * conj (b v)‖ ^ 2 ≤ B4 := by
      have hpt : ∀ v ∈ I, ‖(if v + d * r ∈ I then b (v + d * r) else 0) * conj (b v)‖ ^ 2 ≤
          ((if v + d * r ∈ I then ‖b (v + d * r)‖ ^ 4 else 0) + ‖b v‖ ^ 4) / 2 := by
        intro v _
        rw [norm_mul, Complex.norm_conj]
        split_ifs
        · have := sq_nonneg (‖b (v + d * r)‖ ^ 2 - ‖b v‖ ^ 2); nlinarith
        · simp; positivity
      refine (sum_le_sum hpt).trans ?_
      rw [← sum_div, sum_add_distrib]
      have hsh : ∑ v ∈ I, (if v + d * r ∈ I then ‖b (v + d * r)‖ ^ 4 else 0) ≤ B4 := by
        have := sum_le_of_support (t := I.map (addRightEmbedding (d * r))) (I := I)
          (fun w => if w ∈ I then ‖b w‖ ^ 4 else 0) (fun w => by split_ifs <;> positivity)
          (fun w hw => by simp [hw])
        rw [sum_map] at this
        refine this.trans (le_of_eq ?_)
        exact sum_congr rfl (fun w hw => by simp [hw])
      linarith
    have hsq : ‖∑ v ∈ I, (if v + d * r ∈ I then b (v + d * r) else 0) * conj (b v) *
        Tcorr U x d F r v‖ ≤ Real.sqrt B4 * Real.sqrt (W r) := by
      rw [← Real.sqrt_mul (by positivity)]
      apply Real.le_sqrt_of_sq_le
      refine h.trans ?_
      exact mul_le_mul_of_nonneg_right hb4 (by positivity)
    exact hsq
  have hW0 : ∀ r, 0 ≤ W r := fun r => by positivity
  have hsumr : ∑ r ∈ Ico 1 R, (1 - (r : ℝ) / R) *
        (∑ u ∈ Ioc U (2 * U), (∑ v ∈ I, gt u (v + d * r) * conj (g u v)).re) ≤
      Real.sqrt B4 * Real.sqrt (R * ∑ r ∈ Ico 1 R, W r) := by
    calc _ ≤ ∑ r ∈ Ico 1 R, Real.sqrt B4 * Real.sqrt (W r) := by
          apply sum_le_sum; intro r hr
          have hr' := mem_Ico.1 hr
          have h0 : 0 ≤ 1 - (r : ℝ) / R := by
            rw [sub_nonneg, div_le_one hRpos]; exact_mod_cast hr'.2.le
          have h1 : 1 - (r : ℝ) / R ≤ 1 := by
            have : 0 ≤ (r : ℝ) / R := by positivity
            linarith
          have hc := hcross r hr
          have hp : 0 ≤ Real.sqrt B4 * Real.sqrt (W r) := by positivity
          rcases le_or_gt 0 (∑ u ∈ Ioc U (2 * U), (∑ v ∈ I, gt u (v + d * r) * conj (g u v)).re)
            with hq | hq
          · nlinarith
          · nlinarith
      _ = Real.sqrt B4 * ∑ r ∈ Ico 1 R, Real.sqrt (W r) := by rw [mul_sum]
      _ ≤ Real.sqrt B4 * Real.sqrt (R * ∑ r ∈ Ico 1 R, W r) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          refine (sum_sqrt_le _ W hW0).trans (Real.sqrt_le_sqrt ?_)
          apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun r _ => hW0 r))
          rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le R 1
  -- (4) combine
  have hfac : 0 ≤ 2 * (V : ℝ) / R := by positivity
  have hsumu : ∑ u ∈ Ioc U (2 * U), ‖∑ v ∈ I, g u v‖ ^ 2 ≤
      2 * V / R * (U * B2 + 2 * (Real.sqrt B4 * Real.sqrt (R * ∑ r ∈ Ico 1 R, W r))) := by
    refine (sum_le_sum (fun u _ => hvdc u)).trans ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ hfac
    rw [sum_add_distrib, ← mul_sum]
    have : ∑ u ∈ Ioc U (2 * U), ∑ r ∈ Ico 1 R, (1 - (r : ℝ) / R) *
        (∑ v ∈ I, gt u (v + d * r) * conj (g u v)).re =
        ∑ r ∈ Ico 1 R, (1 - (r : ℝ) / R) *
        (∑ u ∈ Ioc U (2 * U), (∑ v ∈ I, gt u (v + d * r) * conj (g u v)).re) := by
      rw [sum_comm]; exact sum_congr rfl (fun r _ => by rw [mul_sum])
    rw [this]
    linarith
  calc ‖Sbox U V x a b F‖ ^ 2 ≤ A2 * ∑ u ∈ Ioc U (2 * U), ‖∑ v ∈ I, g u v‖ ^ 2 := hCS
    _ ≤ A2 * (2 * V / R * (U * B2 + 2 * (Real.sqrt B4 * Real.sqrt (R * ∑ r ∈ Ico 1 R, W r)))) :=
        mul_le_mul_of_nonneg_left hsumu (by positivity)
    _ = _ := by ring

/-! ## From Step 1 to Proposition W: the arithmetic -/

/-- The real-number assembly after Step 1: with `A₂ ≤ 3UL⁵`, `B₂ ≤ 3VL⁵`, `B₄ ≤ VL¹⁹`,
`Σ_r Σ_v |T|² ≤ 2RVU²ε`, `√ε ≤ 6Z`, `1/R ≤ Z` and `L^{10} ≤ Y₂ = L⁵√(L¹⁹)`:
`|S|² ≤ 121 U²V² Y₂ Z`. -/
theorem assemble {S A2 B2 B4 SW U V R ε Z Y2 L : ℝ} (hU : 0 < U) (hV : 0 < V) (hR : 0 < R)
    (hL : 1 ≤ L)
    (hS : S ≤ A2 * (2 * V / R) * (U * B2 + 2 * Real.sqrt B4 * Real.sqrt (R * SW)))
    (hA0 : 0 ≤ A2) (hA : A2 ≤ 3 * U * L ^ 5) (hB20 : 0 ≤ B2) (hB2 : B2 ≤ 3 * V * L ^ 5)
    (hB4 : B4 ≤ V * L ^ 19) (hW : SW ≤ 2 * R * V * U ^ 2 * ε) (hε0 : 0 ≤ ε)
    (hε : Real.sqrt ε ≤ 6 * Z) (hRZ : 1 / R ≤ Z) (hY : Y2 = L ^ 5 * Real.sqrt (L ^ 19)) :
    S ≤ 121 * U ^ 2 * V ^ 2 * Y2 * Z := by
  have hL0 : 0 < L := by linarith
  have hsq4 : Real.sqrt B4 ≤ Real.sqrt V * Real.sqrt (L ^ 19) := by
    rw [← Real.sqrt_mul hV.le]; exact Real.sqrt_le_sqrt hB4
  have hsqW : Real.sqrt (R * SW) ≤ R * U * Real.sqrt 2 * Real.sqrt V * Real.sqrt ε := by
    calc Real.sqrt (R * SW) ≤ Real.sqrt ((R * U) ^ 2 * (2 * V * ε)) := by
          apply Real.sqrt_le_sqrt
          have := mul_le_mul_of_nonneg_left hW hR.le
          nlinarith
      _ = R * U * Real.sqrt 2 * Real.sqrt V * Real.sqrt ε := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
            Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
          ring
  have hsV : Real.sqrt V * Real.sqrt V = V := Real.mul_self_sqrt hV.le
  have hs2 : Real.sqrt 2 ≤ 1.42 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hY0 : 0 ≤ Y2 := by rw [hY]; positivity
  have hL10 : L ^ 10 ≤ Y2 := by
    rw [hY]
    have h1 : L ^ 5 ≤ Real.sqrt (L ^ 19) := by
      apply Real.le_sqrt_of_sq_le
      rw [← pow_mul]; exact pow_le_pow_right₀ hL (by norm_num)
    calc L ^ 10 = L ^ 5 * L ^ 5 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hZ0 : 0 ≤ Z := le_trans (by positivity) hRZ
  have hse : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg _
  -- bound the bracket
  have hbr : U * B2 + 2 * Real.sqrt B4 * Real.sqrt (R * SW) ≤
      U * (3 * V * L ^ 5) + 2 * (Real.sqrt V * Real.sqrt (L ^ 19)) *
        (R * U * Real.sqrt 2 * Real.sqrt V * Real.sqrt ε) := by
    apply add_le_add (mul_le_mul_of_nonneg_left hB2 hU.le)
    apply mul_le_mul (mul_le_mul_of_nonneg_left hsq4 (by norm_num)) hsqW (Real.sqrt_nonneg _)
    positivity
  have hfac0 : 0 ≤ 2 * V / R := by positivity
  have h1 : S ≤ 3 * U * L ^ 5 * (2 * V / R) * (U * (3 * V * L ^ 5) + 2 * (Real.sqrt V *
      Real.sqrt (L ^ 19)) * (R * U * Real.sqrt 2 * Real.sqrt V * Real.sqrt ε)) := by
    refine hS.trans ?_
    have hbr0 : 0 ≤ U * B2 + 2 * Real.sqrt B4 * Real.sqrt (R * SW) := by positivity
    calc A2 * (2 * V / R) * (U * B2 + 2 * Real.sqrt B4 * Real.sqrt (R * SW))
        ≤ 3 * U * L ^ 5 * (2 * V / R) * (U * B2 + 2 * Real.sqrt B4 * Real.sqrt (R * SW)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hfac0) hbr0
      _ ≤ _ := mul_le_mul_of_nonneg_left hbr (by positivity)
  have e : 3 * U * L ^ 5 * (2 * V / R) * (U * (3 * V * L ^ 5) + 2 * (Real.sqrt V *
      Real.sqrt (L ^ 19)) * (R * U * Real.sqrt 2 * Real.sqrt V * Real.sqrt ε)) =
      18 * U ^ 2 * V ^ 2 * L ^ 10 * (1 / R) +
        12 * Real.sqrt 2 * U ^ 2 * V * (Real.sqrt V * Real.sqrt V) *
          (L ^ 5 * Real.sqrt (L ^ 19)) * Real.sqrt ε := by
    field_simp; ring
  rw [e, hsV, ← hY] at h1
  have hUV : 0 ≤ U ^ 2 * V ^ 2 := by positivity
  have t1 : 18 * U ^ 2 * V ^ 2 * L ^ 10 * (1 / R) ≤ 18 * U ^ 2 * V ^ 2 * Y2 * Z := by
    have := mul_le_mul hL10 hRZ (by positivity) hY0
    nlinarith
  have t2 : 12 * Real.sqrt 2 * U ^ 2 * V * V * Y2 * Real.sqrt ε ≤ 103 * U ^ 2 * V ^ 2 * Y2 * Z := by
    have h0 : 0 ≤ U ^ 2 * V ^ 2 * Y2 := by positivity
    have : 12 * Real.sqrt 2 * Real.sqrt ε ≤ 103 * Z := by
      have := mul_le_mul hs2 hε hse (by norm_num)
      nlinarith
    have := mul_le_mul_of_nonneg_left this h0
    nlinarith
  nlinarith

/-- **Steps 2–5 of the proof of Proposition `prop:wg15-W`, as a statement**: the bound
`ε_T ≤ 32(1-2^{-24})^G + 6·2^{-ρ/2}` of Step 7, in the form
`Σ_{1≤r<R} Σ_{V<v≤2V} |T(r,v)|² ≤ 2RVU² (32(1-2^{-24})^G + 6·2^{-ρ/2})` (the paper's
`Σ_{0<|r|<R} Σ_v |T|² = 2RVU²ε_T` bounds the one-sided sum), for `f = f_{n,L,α}`, `x = n-1`,
`d = 2^{σ-μ_o}`, under (P1)–(P4), `|α - ½| ≤ 0.04`, any offset `o < 8`. Here the sum over `v`
runs over all of `(V, 2V]` (the paper needs only those `v` with `v + dr ≤ 2V`). Step 6 of this
argument is `D8Windows4.step6_G`; Steps 2–5 are not formalized. -/
def EpsTBound : Prop :=
  ∀ L n : ℕ, InRange n L → ∀ α : ℝ, |α - 1 / 2| ≤ 0.04 →
    ∀ μo μi σ ρ : ℕ, 1 ≤ μo → 1 ≤ μi → PCond L μo μi σ ρ → ∀ o < 8,
    ∑ r ∈ Ico 1 (2 ^ ρ), ∑ v ∈ Ioc (2 ^ (μi - 1)) (2 * 2 ^ (μi - 1)),
        ‖Tcorr (2 ^ (μo - 1)) (n - 1) (2 ^ (σ - μo)) (fNQ n L α) r v‖ ^ 2 ≤
      2 * (2 : ℝ) ^ ρ * (2 : ℝ) ^ (μi - 1) * ((2 : ℝ) ^ (μo - 1)) ^ 2 *
        (32 * (1 - (2 : ℝ)⁻¹ ^ 24) ^ (Gcount n σ ρ o) + 6 * (2 : ℝ) ^ (-(ρ : ℝ) / 2))

/-! ## Proposition W from Steps 2–5 -/

/-- `log₂`-scale bound used for the divisor moments: `ln(2^μ) + c ≤ 2L` when `μ ≤ L`, `c ≤ L`. -/
theorem log_two_pow_add_le {μ L : ℕ} (c : ℝ) (hμ : μ ≤ L) (hc : c ≤ L) :
    Real.log ((2 ^ μ : ℕ) : ℝ) + c ≤ 2 * L := by
  push_cast
  rw [Real.log_pow]
  have h2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have h0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have : (μ : ℝ) ≤ L := by exact_mod_cast hμ
  nlinarith

theorem rpow_sq_725 {L : ℝ} (hL : 0 ≤ L) :
    (L ^ (7.25 : ℝ)) ^ 2 = L ^ 5 * Real.sqrt (L ^ 19) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (L ^ (7.25 : ℝ)), ← Real.rpow_mul hL,
    ← Real.rpow_natCast L 19, ← Real.rpow_mul hL, ← Real.rpow_natCast L 5]
  rcases hL.lt_or_eq with h | h
  · rw [← Real.rpow_add h]; norm_num
  · subst h; norm_num

theorem rpow_pow_eq {q t : ℝ} (hq : 0 ≤ q) (k : ℕ) : (q ^ t) ^ k = q ^ (t * k) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq]

/-- **Proposition `prop:wg15-W` from Steps 2–5** (Lean-checked): `EpsTBound → PropW`, with the
absolute constant `C = 11`. Step 1 is `step1`; the divisor moments are Lemma `lem:div-moments`
(`D8DivMoments`); `L^5 R^{-1/2} ≤ L^{7.25} 2^{-ρ/8}` and `ε_T^{1/4} ≤ 6^{1/2}((1-2^{-24})^{G/4} + 2^{-ρ/8})`
are the remaining arithmetic. Only Steps 2–5 (the bound `EpsTBound`) are assumed. -/
theorem propW_of_eps (hE : EpsTBound) : PropW := by
  refine ⟨11, ?_⟩
  intro L n hn α hα μo μi σ ρ hμo hμi hP a b ha hb o ho
  have hW := hE L n hn α hα μo μi σ ρ hμo hμi hP o ho
  obtain ⟨⟨hP1a, hP1b⟩, _, _, ⟨hρ, _, _⟩⟩ := hP
  set U := 2 ^ (μo - 1) with hUdef
  set V := 2 ^ (μi - 1) with hVdef
  have hU2 : 2 ^ μo = 2 * U := by rw [hUdef, ← pow_succ']; congr 1; omega
  have hV2 : 2 ^ μi = 2 * V := by rw [hVdef, ← pow_succ']; congr 1; omega
  have hL51 : 51 ≤ L := by omega
  set F := fNQ n L α with hFdef
  have hS : (∑ u ∈ Ioc (2 ^ (μo - 1)) (2 ^ μo), ∑ v ∈ Ioc (2 ^ (μi - 1)) (2 ^ μi),
      if u * v ≤ n - 1 then a u * b v * F (u * v) else 0) = Sbox U V (n - 1) a b F := by
    rw [hU2, hV2]; rfl
  rw [hS]
  set q : ℝ := 1 - (2 : ℝ)⁻¹ ^ 24 with hq
  have hq0 : 0 ≤ q := by rw [hq]; norm_num
  set G := Gcount n σ ρ o
  set P : ℝ := q ^ ((G : ℝ) / 4) with hPdef
  set Q : ℝ := (2 : ℝ) ^ (-(ρ : ℝ) / 8) with hQdef
  set Y : ℝ := (L : ℝ) ^ (7.25 : ℝ) with hYdef
  have hP0 : 0 ≤ P := Real.rpow_nonneg hq0 _
  have hQ0 : 0 ≤ Q := Real.rpow_nonneg (by norm_num) _
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hY0 : 0 ≤ Y := Real.rpow_nonneg (by linarith) _
  have hUr : (0 : ℝ) < U := by positivity
  have hVr : (0 : ℝ) < V := by positivity
  have hRHS0 : 0 ≤ 11 * (2 : ℝ) ^ (μo - 1) * (2 : ℝ) ^ (μi - 1) * (L : ℝ) ^ (7.25 : ℝ) * (P + Q) := by
    positivity
  -- the trivial case `μ_o + μ_i ≥ L + 2`
  by_cases hbig : L + 2 ≤ μo + μi
  · have h0 : Sbox U V (n - 1) a b F = 0 := by
      unfold Sbox
      apply sum_eq_zero; intro u hu; apply sum_eq_zero; intro v hv
      rw [if_neg]
      simp only [mem_Ioc] at hu hv
      have h1 : U * V < u * v := Nat.mul_lt_mul'' hu.1 hv.1
      have h2 : U * V = 2 ^ (μo + μi - 2) := by rw [hUdef, hVdef, ← pow_add]; congr 1; omega
      have h3 : 2 ^ L ≤ 2 ^ (μo + μi - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h4 := hn.2
      omega
    rw [h0, norm_zero]; exact hRHS0
  push_neg at hbig
  -- logarithm of `x = n - 1`
  have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : 2 ^ 50 ≤ n := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hn.1
    have : (2 : ℝ) ^ 50 ≤ n := by exact_mod_cast this
    linarith
  set lx := Real.log ((n : ℝ) - 1) with hlx
  have hlx0 : 0 ≤ lx := Real.log_nonneg hn1
  have hlxL : lx ≤ L := by
    have h1 : (n : ℝ) - 1 ≤ (2 : ℝ) ^ L := by
      have : (n : ℝ) < 2 ^ L := by exact_mod_cast hn.2
      linarith
    have h2 : lx ≤ Real.log ((2 : ℝ) ^ L) := Real.log_le_log (by linarith) h1
    rw [Real.log_pow] at h2
    have : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    nlinarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
  -- the coefficient moments
  have hτ0 : ∀ u, (0 : ℝ) ≤ tau u := fun u => Nat.cast_nonneg _
  have ha2 : ∀ u, ‖a u‖ ^ 2 ≤ lx ^ 2 * (tau u : ℝ) ^ 2 := by
    intro u; rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (ha u) 2
  have hb2 : ∀ v, ‖b v‖ ^ 2 ≤ lx ^ 2 * (tau v : ℝ) ^ 2 := by
    intro v; rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hb v) 2
  have hb4 : ∀ v, ‖b v‖ ^ 4 ≤ lx ^ 4 * (tau v : ℝ) ^ 4 := by
    intro v; rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hb v) 4
  have hsubU : Ioc U (2 * U) ⊆ Ioc 0 (2 ^ μo) := by
    rw [hU2]; intro u hu; simp only [mem_Ioc] at hu ⊢; omega
  have hsubV : Ioc V (2 * V) ⊆ Ioc 0 (2 ^ μi) := by
    rw [hV2]; intro u hu; simp only [mem_Ioc] at hu ⊢; omega
  have hXU : (1 : ℝ) ≤ ((2 ^ μo : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hXV : (1 : ℝ) ≤ ((2 ^ μi : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hL3 : (3 : ℝ) ≤ L := by exact_mod_cast (show 3 ≤ L by omega)
  have hL15 : (15 : ℝ) ≤ L := by exact_mod_cast (show 15 ≤ L by omega)
  have hA : ∑ u ∈ Ioc U (2 * U), ‖a u‖ ^ 2 ≤ 3 * U * (L : ℝ) ^ 5 := by
    have h1 := sum_tau_pow_le 2 _ _ hsubU
    have h2 := D8DivMoments.sum_tau_sq_le hXU
    have h3 := log_two_pow_add_le (μ := μo) (L := L) 3 (by omega) hL3
    have h4 : (Real.log ((2 ^ μo : ℕ) : ℝ) + 3) ^ 3 ≤ (2 * (L : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h3 3
    have hc : ((2 ^ μo : ℕ) : ℝ) = 2 * U := by rw [hU2]; push_cast; ring
    calc _ ≤ ∑ u ∈ Ioc U (2 * U), lx ^ 2 * (tau u : ℝ) ^ 2 := sum_le_sum (fun u _ => ha2 u)
      _ = lx ^ 2 * ∑ u ∈ Ioc U (2 * U), (tau u : ℝ) ^ 2 := by rw [mul_sum]
      _ ≤ (L : ℝ) ^ 2 * ((1 / 6) * (2 * U) * (2 * (L : ℝ)) ^ 3) := by
          apply mul_le_mul (pow_le_pow_left₀ hlx0 hlxL 2) _ (sum_nonneg (fun _ _ => by positivity))
            (by positivity)
          refine h1.trans (h2.trans ?_)
          calc _ ≤ 1 / 6 * ((2 ^ μo : ℕ) : ℝ) * (2 * (L : ℝ)) ^ 3 :=
                mul_le_mul_of_nonneg_left h4 (by positivity)
            _ = _ := by rw [hc]
      _ ≤ 3 * U * (L : ℝ) ^ 5 := by nlinarith [pow_pos (show (0 : ℝ) < L by linarith) 5]
  have hB2 : ∑ v ∈ Ioc V (2 * V), ‖b v‖ ^ 2 ≤ 3 * V * (L : ℝ) ^ 5 := by
    have h1 := sum_tau_pow_le 2 _ _ hsubV
    have h2 := D8DivMoments.sum_tau_sq_le hXV
    have h3 := log_two_pow_add_le (μ := μi) (L := L) 3 (by omega) hL3
    have h4 : (Real.log ((2 ^ μi : ℕ) : ℝ) + 3) ^ 3 ≤ (2 * (L : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h3 3
    have hc : ((2 ^ μi : ℕ) : ℝ) = 2 * V := by rw [hV2]; push_cast; ring
    calc _ ≤ ∑ v ∈ Ioc V (2 * V), lx ^ 2 * (tau v : ℝ) ^ 2 := sum_le_sum (fun v _ => hb2 v)
      _ = lx ^ 2 * ∑ v ∈ Ioc V (2 * V), (tau v : ℝ) ^ 2 := by rw [mul_sum]
      _ ≤ (L : ℝ) ^ 2 * ((1 / 6) * (2 * V) * (2 * (L : ℝ)) ^ 3) := by
          apply mul_le_mul (pow_le_pow_left₀ hlx0 hlxL 2) _ (sum_nonneg (fun _ _ => by positivity))
            (by positivity)
          refine h1.trans (h2.trans ?_)
          calc _ ≤ 1 / 6 * ((2 ^ μi : ℕ) : ℝ) * (2 * (L : ℝ)) ^ 3 :=
                mul_le_mul_of_nonneg_left h4 (by positivity)
            _ = _ := by rw [hc]
      _ ≤ 3 * V * (L : ℝ) ^ 5 := by nlinarith [pow_pos (show (0 : ℝ) < L by linarith) 5]
  have hB4 : ∑ v ∈ Ioc V (2 * V), ‖b v‖ ^ 4 ≤ V * (L : ℝ) ^ 19 := by
    have h1 := sum_tau_pow_le 4 _ _ hsubV
    have h2 := D8DivMoments.sum_tau_pow_four_le hXV
    have h3 := log_two_pow_add_le (μ := μi) (L := L) 15 (by omega) hL15
    have h4 : (Real.log ((2 ^ μi : ℕ) : ℝ) + 15) ^ 15 ≤ (2 * (L : ℝ)) ^ 15 :=
      pow_le_pow_left₀ (by positivity) h3 15
    have hc : ((2 ^ μi : ℕ) : ℝ) = 2 * V := by rw [hV2]; push_cast; ring
    have hf : (2 : ℝ) ^ 16 ≤ ((15 : ℕ).factorial : ℝ) := by
      norm_num [Nat.factorial]
    have hfp : (0 : ℝ) < ((15 : ℕ).factorial : ℝ) := by positivity
    calc _ ≤ ∑ v ∈ Ioc V (2 * V), lx ^ 4 * (tau v : ℝ) ^ 4 := sum_le_sum (fun v _ => hb4 v)
      _ = lx ^ 4 * ∑ v ∈ Ioc V (2 * V), (tau v : ℝ) ^ 4 := by rw [mul_sum]
      _ ≤ (L : ℝ) ^ 4 * ((1 / ((15 : ℕ).factorial : ℝ)) * (2 * V) * (2 * (L : ℝ)) ^ 15) := by
          apply mul_le_mul (pow_le_pow_left₀ hlx0 hlxL 4) _ (sum_nonneg (fun _ _ => by positivity))
            (by positivity)
          refine h1.trans (h2.trans ?_)
          calc _ ≤ 1 / ((15 : ℕ).factorial : ℝ) * ((2 ^ μi : ℕ) : ℝ) * (2 * (L : ℝ)) ^ 15 :=
                mul_le_mul_of_nonneg_left h4 (by positivity)
            _ = _ := by rw [hc]
      _ = (2 : ℝ) ^ 16 / ((15 : ℕ).factorial : ℝ) * (V * (L : ℝ) ^ 19) := by
          field_simp
          try ring
      _ ≤ 1 * (V * (L : ℝ) ^ 19) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_one hfp]; exact hf
      _ = _ := one_mul _
  -- the parameters
  set ε : ℝ := 32 * q ^ G + 6 * (2 : ℝ) ^ (-(ρ : ℝ) / 2) with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have hP4 : P ^ 4 = q ^ G := by
    have := rpow_pow_eq (t := (G : ℝ) / 4) hq0 4
    rw [show (G : ℝ) / 4 * ((4 : ℕ) : ℝ) = (G : ℕ) by push_cast; ring, Real.rpow_natCast] at this
    exact this
  have hQ4 : Q ^ 4 = (2 : ℝ) ^ (-(ρ : ℝ) / 2) := by
    have := rpow_pow_eq (q := 2) (t := -(ρ : ℝ) / 8) (by norm_num) 4
    rw [show -(ρ : ℝ) / 8 * ((4 : ℕ) : ℝ) = -(ρ : ℝ) / 2 by push_cast; ring] at this
    exact this
  have hQ2 : Q ^ 2 = (2 : ℝ) ^ (-(ρ : ℝ) / 4) := by
    have := rpow_pow_eq (q := 2) (t := -(ρ : ℝ) / 8) (by norm_num) 2
    rw [show -(ρ : ℝ) / 8 * ((2 : ℕ) : ℝ) = -(ρ : ℝ) / 4 by push_cast; ring] at this
    exact this
  set Z : ℝ := (P + Q) ^ 2 with hZdef
  have hεZ : Real.sqrt ε ≤ 6 * Z := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [hεdef, ← hP4, ← hQ4, hZdef]
    have e : (P + Q) ^ 4 = P ^ 4 + Q ^ 4 + (4 * P ^ 3 * Q + 6 * P ^ 2 * Q ^ 2 + 4 * P * Q ^ 3) := by
      ring
    have h1 : 0 ≤ 4 * P ^ 3 * Q + 6 * P ^ 2 * Q ^ 2 + 4 * P * Q ^ 3 := by positivity
    have e2 : (6 * (P + Q) ^ 2) ^ 2 = 36 * (P + Q) ^ 4 := by ring
    rw [e2, e]
    have := pow_nonneg hP0 4
    have := pow_nonneg hQ0 4
    linarith
  have hRZ : 1 / ((2 : ℝ) ^ ρ) ≤ Z := by
    have h1 : 1 / ((2 : ℝ) ^ ρ) = (2 : ℝ) ^ (-(ρ : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
    have h2 : (2 : ℝ) ^ (-(ρ : ℝ)) ≤ (2 : ℝ) ^ (-(ρ : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
        linarith)
    rw [h1, hZdef]
    refine h2.trans (le_of_eq_of_le hQ2.symm ?_)
    exact pow_le_pow_left₀ hQ0 (by linarith) 2
  have hY2 : Y ^ 2 = (L : ℝ) ^ 5 * Real.sqrt ((L : ℝ) ^ 19) := rpow_sq_725 (by linarith)
  -- Step 1
  have h1 := step1 U V (n - 1) (2 ^ (σ - μo)) (2 ^ ρ) a b F (fun y => by
    rw [hFdef, fNQ_eq_f, norm_f]) Nat.one_le_two_pow (by
      calc 2 ^ (σ - μo) * 2 ^ ρ = 2 ^ (σ - μo + ρ) := by rw [pow_add]
        _ ≤ 2 ^ (μi - 1) := Nat.pow_le_pow_right (by norm_num) (by omega))
  have hWr : ∑ r ∈ Ico 1 (2 ^ ρ), ∑ v ∈ Ioc V (2 * V), ‖Tcorr U (n - 1) (2 ^ (σ - μo)) F r v‖ ^ 2 ≤
      2 * ((2 ^ ρ : ℕ) : ℝ) * (V : ℝ) * (U : ℝ) ^ 2 * ε := by
    refine hW.trans (le_of_eq ?_); rw [hUdef, hVdef]; push_cast; ring
  have hfin := assemble (S := ‖Sbox U V (n - 1) a b F‖ ^ 2)
    (A2 := ∑ u ∈ Ioc U (2 * U), ‖a u‖ ^ 2) (B2 := ∑ v ∈ Ioc V (2 * V), ‖b v‖ ^ 2)
    (B4 := ∑ v ∈ Ioc V (2 * V), ‖b v‖ ^ 4)
    (SW := ∑ r ∈ Ico 1 (2 ^ ρ), ∑ v ∈ Ioc V (2 * V), ‖Tcorr U (n - 1) (2 ^ (σ - μo)) F r v‖ ^ 2)
    (U := (U : ℝ)) (V := (V : ℝ)) (R := ((2 ^ ρ : ℕ) : ℝ)) (ε := ε) (Z := Z) (Y2 := Y ^ 2)
    (L := (L : ℝ)) hUr hVr
    (show (0 : ℝ) < ((2 ^ ρ : ℕ) : ℝ) by positivity) hLr h1 (sum_nonneg (fun _ _ => by positivity))
    hA (sum_nonneg (fun _ _ => by positivity)) hB2 hB4 hWr hε0 hεZ
    (by push_cast; exact hRZ) hY2
  clear_value Z ε Y P Q G q F
  have hfin' : ‖Sbox U V (n - 1) a b F‖ ^ 2 ≤ (11 * U * V * Y * (P + Q)) ^ 2 := by
    refine hfin.trans (le_of_eq ?_); rw [hZdef]; ring
  have hgoal := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : 2 ≠ 0)).1 hfin'
  refine hgoal.trans (le_of_eq ?_)
  simp only [hUdef, hVdef, hYdef, hPdef, hQdef, hq]; push_cast; ring

end DigitSums.D8Windows6

#print axioms DigitSums.D8Windows6.step1
#print axioms DigitSums.D8Windows6.assemble
#print axioms DigitSums.D8Windows6.propW_of_eps
