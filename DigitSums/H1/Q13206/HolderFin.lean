import Mathlib

/-!
# Q13206: finite Hölder/interpolation step of Step 2 (ND-05, discrete form)

For `x, y ≥ 0` on a finite set, `1<p<2`, `x ≤ M`:
`∑ x y ≤ M^{(2-p)/p} (∑ x²)^{(p-1)/p} (∑ y^p)^{1/p}`,
the discrete shadow of `|∫ R S̄| ≤ ‖R‖₂^{2(p-1)/p}‖R‖_∞^{(2-p)/p}‖S‖_p`.
-/

open Finset
open scoped BigOperators

namespace DigitSums.H1.Q13206.HolderFin

theorem holder_interp {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (p M : ℝ)
    (hp1 : 1 < p) (hp2 : p < 2) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hM0 : 0 ≤ M)
    (hM : ∀ i, x i ≤ M) :
    ∑ i ∈ s, x i * y i ≤
      M ^ ((2 - p) / p) * (∑ i ∈ s, x i ^ 2) ^ ((p - 1) / p) * (∑ i ∈ s, y i ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hpm : 0 < p - 1 := by linarith
  set p' : ℝ := p / (p - 1) with hp'
  have hp'1 : 1 < p' := by rw [hp', lt_div_iff₀ hpm]; linarith
  have hpp : p'.HolderConjugate p := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp'1, ?_⟩
    rw [hp']; field_simp; ring
  have hH := Real.inner_le_Lp_mul_Lq s x y hpp
  have hx' : ∀ i, |x i| = x i := fun i => abs_of_nonneg (hx i)
  have hy' : ∀ i, |y i| = y i := fun i => abs_of_nonneg (hy i)
  simp only [hx', hy'] at hH
  -- ∑ x^{p'} ≤ M^{p'-2} ∑ x²
  have h2 : ∑ i ∈ s, x i ^ p' ≤ M ^ (p' - 2) * ∑ i ∈ s, x i ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hp'2 : 2 ≤ p' := by rw [hp', le_div_iff₀ hpm]; linarith
    have : x i ^ p' = x i ^ (p' - 2) * x i ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add' (hx i) (ne_of_gt (by push_cast; linarith))]; norm_num
    rw [this]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact Real.rpow_le_rpow (hx i) (hM i) (by linarith)
  have hsum0 : 0 ≤ ∑ i ∈ s, x i ^ 2 := by positivity
  have h3 : (∑ i ∈ s, x i ^ p') ^ (1 / p') ≤
      (M ^ (p' - 2) * ∑ i ∈ s, x i ^ 2) ^ (1 / p') :=
    Real.rpow_le_rpow (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (hx i) _)) h2
      (by positivity)
  have e1 : 1 / p' = (p - 1) / p := by rw [hp']; field_simp
  have e2 : (M ^ (p' - 2) * ∑ i ∈ s, x i ^ 2) ^ (1 / p') =
      M ^ ((2 - p) / p) * (∑ i ∈ s, x i ^ 2) ^ ((p - 1) / p) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hM0 _) hsum0, ← Real.rpow_mul hM0, e1]
    congr 2
    rw [hp']; field_simp; ring
  rw [e1] at h3
  calc ∑ i ∈ s, x i * y i ≤ (∑ i ∈ s, x i ^ p') ^ (1 / p') * (∑ i ∈ s, y i ^ p) ^ (1 / p) := hH
    _ ≤ (M ^ (p' - 2) * ∑ i ∈ s, x i ^ 2) ^ ((p - 1) / p) * (∑ i ∈ s, y i ^ p) ^ (1 / p) := by
        rw [← e1] at h3 ⊢
        exact mul_le_mul_of_nonneg_right h3
          (Real.rpow_nonneg (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (hy i) _)) _)
    _ = _ := by
        have e3 := e2
        rw [e1] at e3
        rw [e3]

end DigitSums.H1.Q13206.HolderFin
