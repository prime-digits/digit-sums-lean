import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs
import DigitSums.H4.SbMod

open Finset

namespace H4

theorem conj_e_aux (t : ℝ) : (starRingEnd ℂ) (Spec.e t) = Spec.e (-t) := by
  unfold Spec.e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

theorem e_sub_aux (s t : ℝ) : Spec.e (s - t) = Spec.e s * (starRingEnd ℂ) (Spec.e t) := by
  rw [conj_e_aux, sub_eq_add_neg, e_add]

open scoped Classical in
/-- the second-moment expansion behind INT eq. (4): if the weight is a nonnegative
combination of modes and the modes in `S0` are constant (`e = 1`), the variance of the
`M`-average about `Z = Σ_{S0} a` is controlled by the nonconstant mode pairs. -/
theorem second_moment_modes {ι ξ μ : Type*} (S : Finset ι) (S0 : Finset ι) (hS0 : S0 ⊆ S)
    (X : Finset ξ) (M : Finset μ) (hX : X.Nonempty) (hM : M.Nonempty)
    (a : ι → ℝ) (ha : ∀ n ∈ S, 0 ≤ a n) (φ : ι → ξ → μ → ℝ)
    (hconst : ∀ n ∈ S0, ∀ x m, Spec.e (φ n x m) = 1) (β : ℝ)
    (hβ : ∀ n ∈ S \ S0, ∀ n' ∈ S \ S0,
      ‖(X.card : ℂ)⁻¹ * ((M.card : ℂ) ^ 2)⁻¹ * ∑ x ∈ X, ∑ m ∈ M, ∑ m' ∈ M,
          Spec.e (φ n x m - φ n' x m')‖ ≤ β) :
    (X.card : ℝ)⁻¹ * ∑ x ∈ X,
        ‖(M.card : ℂ)⁻¹ * ∑ m ∈ M, ∑ n ∈ S, (a n : ℂ) * Spec.e (φ n x m) - ((∑ n ∈ S0, a n : ℝ) : ℂ)‖ ^ 2
      ≤ (∑ n ∈ S \ S0, a n) ^ 2 * β := by
  have hMc : (M.card : ℂ) ≠ 0 := by
    have := hM.card_pos
    exact_mod_cast this.ne'
  have hXc : (X.card : ℂ) ≠ 0 := by
    have := hX.card_pos
    exact_mod_cast this.ne'
  set u : ι → ξ → ℂ := fun n x => (M.card : ℂ)⁻¹ * ∑ m ∈ M, Spec.e (φ n x m) with hu
  -- step 1
  have step1 : ∀ x, (M.card : ℂ)⁻¹ * ∑ m ∈ M, ∑ n ∈ S, (a n : ℂ) * Spec.e (φ n x m)
      - ((∑ n ∈ S0, a n : ℝ) : ℂ) = ∑ n ∈ S \ S0, (a n : ℂ) * u n x := by
    intro x
    have h1 : ∀ m, ∑ n ∈ S, (a n : ℂ) * Spec.e (φ n x m)
        = ∑ n ∈ S \ S0, (a n : ℂ) * Spec.e (φ n x m) + ∑ n ∈ S0, (a n : ℂ) := by
      intro m
      rw [← Finset.sum_sdiff hS0]
      congr 1
      apply Finset.sum_congr rfl
      intro n hn
      rw [hconst n hn x m, mul_one]
    simp_rw [h1]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul]
    push_cast
    have h2 : (M.card : ℂ)⁻¹ * ((M.card : ℂ) * ∑ n ∈ S0, (a n : ℂ)) = ∑ n ∈ S0, (a n : ℂ) := by
      field_simp
    rw [mul_add, h2, add_sub_cancel_right, hu, Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    simp only [hu]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    ring
  -- pair identity
  have pair : ∀ n n' x, u n x * (starRingEnd ℂ) (u n' x)
      = ((M.card : ℂ) ^ 2)⁻¹ * ∑ m ∈ M, ∑ m' ∈ M, Spec.e (φ n x m - φ n' x m') := by
    intro n n' x
    simp only [hu, map_mul, map_sum, map_inv₀, Complex.conj_natCast]
    simp_rw [e_sub_aux]
    have : ((M.card : ℂ) ^ 2)⁻¹ = (M.card : ℂ)⁻¹ * (M.card : ℂ)⁻¹ := by
      rw [sq, mul_inv]
    rw [this, mul_mul_mul_comm, Finset.sum_mul_sum]
  set T := S \ S0 with hT
  -- squared norm as a complex double sum
  have sq_norm : ∀ x, (((‖∑ n ∈ T, (a n : ℂ) * u n x‖ ^ 2 : ℝ)) : ℂ)
      = ∑ n ∈ T, ∑ n' ∈ T, (a n : ℂ) * (a n' : ℂ) * (u n x * (starRingEnd ℂ) (u n' x)) := by
    intro x
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    rw [map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro n' _
    simp only [map_mul, Complex.conj_ofReal]
    ring
  have key : ((((X.card : ℝ)⁻¹ * ∑ x ∈ X, ‖∑ n ∈ T, (a n : ℂ) * u n x‖ ^ 2 : ℝ)) : ℂ)
      = ∑ n ∈ T, ∑ n' ∈ T, (a n : ℂ) * (a n' : ℂ) *
        ((X.card : ℂ)⁻¹ * ((M.card : ℂ) ^ 2)⁻¹ * ∑ x ∈ X, ∑ m ∈ M, ∑ m' ∈ M,
          Spec.e (φ n x m - φ n' x m')) := by
    rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
    simp_rw [sq_norm, pair]
    have hsw : ∑ x ∈ X, ∑ n ∈ T, ∑ n' ∈ T, (a n : ℂ) * (a n' : ℂ) *
          (((M.card : ℂ) ^ 2)⁻¹ * ∑ m ∈ M, ∑ m' ∈ M, Spec.e (φ n x m - φ n' x m'))
        = ∑ n ∈ T, ∑ n' ∈ T, ∑ x ∈ X, (a n : ℂ) * (a n' : ℂ) *
          (((M.card : ℂ) ^ 2)⁻¹ * ∑ m ∈ M, ∑ m' ∈ M, Spec.e (φ n x m - φ n' x m')) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n _
      rw [Finset.sum_comm]
    rw [hsw, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n' _
    simp only [← Finset.mul_sum]
    ring
  have hG : ∀ n ∈ T, ∀ n' ∈ T, ‖(a n : ℂ) * (a n' : ℂ) *
        ((X.card : ℂ)⁻¹ * ((M.card : ℂ) ^ 2)⁻¹ * ∑ x ∈ X, ∑ m ∈ M, ∑ m' ∈ M,
          Spec.e (φ n x m - φ n' x m'))‖ ≤ a n * a n' * β := by
    intro n hn n' hn'
    rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (ha n (sdiff_subset hn)) (ha n' (sdiff_subset hn')))]
    exact mul_le_mul_of_nonneg_left (hβ n hn n' hn')
      (mul_nonneg (ha n (sdiff_subset hn)) (ha n' (sdiff_subset hn')))
  simp_rw [step1]
  set L := (X.card : ℝ)⁻¹ * ∑ x ∈ X, ‖∑ n ∈ T, (a n : ℂ) * u n x‖ ^ 2 with hLdef
  have hL0 : 0 ≤ L := by
    rw [hLdef]; positivity
  have hL : L = ‖(L : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hL0]
  rw [hL, hLdef, key]
  calc ‖∑ n ∈ T, ∑ n' ∈ T, (a n : ℂ) * (a n' : ℂ) *
        ((X.card : ℂ)⁻¹ * ((M.card : ℂ) ^ 2)⁻¹ * ∑ x ∈ X, ∑ m ∈ M, ∑ m' ∈ M,
          Spec.e (φ n x m - φ n' x m'))‖
      ≤ ∑ n ∈ T, ∑ n' ∈ T, a n * a n' * β := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n' hn' => ?_)
        exact hG n hn n' hn'
    _ = (∑ n ∈ T, a n) ^ 2 * β := by
        rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro n _
        rw [Finset.sum_mul]

end H4
