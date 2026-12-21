import Mathlib
import DigitSums.H1.Q13246.Euler
import DigitSums.H1.Q13246.LogSum
import DigitSums.H1.Q13246.Core1
import DigitSums.H1.Q13246.Core2

open Real MeasureTheory
noncomputable section
namespace DigitSums.H1.Q13246

/-- tangent line (gradient) inequality for the concave `negMulLog` -/
theorem negMulLog_tangent {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) :
    Real.negMulLog x ≤ Real.negMulLog r + (-Real.log r - 1) * (x - r) := by
  rcases hx.eq_or_lt with rfl | hx'
  · simp [Real.negMulLog]; linarith
  have h1 : Real.log (r / x) ≤ r / x - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (r / x) = Real.log r - Real.log x := Real.log_div hr.ne' hx'.ne'
  have h3 : x * Real.log (r / x) ≤ x * (r / x - 1) := mul_le_mul_of_nonneg_left h1 hx
  have h4 : x * (r / x - 1) = r - x := by field_simp
  simp only [Real.negMulLog]
  rw [h2] at h3
  nlinarith [h3, h4]

theorem cos_le_one_sub (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    Real.cos (π * t) ≤ 1 - 4 * t ^ 2 := by
  have hpi := Real.pi_pos
  set y := π * t / 2 with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ π / 4 := by rw [hy]; nlinarith
  have hcos : Real.cos (π * t) = 1 - 2 * Real.sin y ^ 2 := by
    have : π * t = 2 * y := by rw [hy]; ring
    rw [this, Real.cos_two_mul, Real.cos_sq']; ring
  -- concavity: sin y ≥ (4 y / π) * sin (π/4)
  have hconc := strictConcaveOn_sin_Icc.concaveOn
  have hmem0 : (0 : ℝ) ∈ Set.Icc 0 π := ⟨le_refl _, hpi.le⟩
  have hmem1 : π / 4 ∈ Set.Icc 0 π := ⟨by positivity, by linarith⟩
  have hl0 : 0 ≤ 4 * y / π := by positivity
  have hl1 : 0 ≤ 1 - 4 * y / π := by
    rw [sub_nonneg, div_le_one hpi]; linarith
  have key := hconc.2 hmem0 hmem1 hl1 hl0 (by ring)
  simp only [smul_eq_mul, Real.sin_zero, mul_zero, zero_add] at key
  have e1 : 4 * y / π * (π / 4) = y := by field_simp
  have hs : 4 * y / π * Real.sin (π / 4) ≤ Real.sin y := by
    have := key; rw [e1] at this
    exact this
  have hsq : Real.sin (π / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  rw [hsq] at hs
  have hs0 : 0 ≤ 4 * y / π * (Real.sqrt 2 / 2) := by positivity
  have hsq2 : (4 * y / π * (Real.sqrt 2 / 2)) ^ 2 ≤ Real.sin y ^ 2 :=
    pow_le_pow_left₀ hs0 hs 2
  have : (4 * y / π * (Real.sqrt 2 / 2)) ^ 2 = 2 * t ^ 2 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [hy]; field_simp; nlinarith [h2]
  rw [hcos]; nlinarith [hsq2, this]

theorem cos_sq_le (τ : ℝ) (h : |τ| ≤ 1 / 2) : Real.cos (π * τ) ^ 2 ≤ 1 - 4 * τ ^ 2 := by
  have hpi := Real.pi_pos
  have hc : Real.cos (π * τ) = Real.cos (π * |τ|) := by
    rcases abs_cases τ with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]
    · rw [h1, mul_neg, Real.cos_neg]
  have hcle := cos_le_one_sub |τ| (abs_nonneg τ) h
  have hc0 : 0 ≤ Real.cos (π * |τ|) := by
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    · nlinarith [abs_nonneg τ]
    · nlinarith
  have hc1 : Real.cos (π * |τ|) ≤ 1 := Real.cos_le_one _
  rw [hc]
  have : 4 * τ ^ 2 = 4 * |τ| ^ 2 := by rw [sq_abs]
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_left hc1 hc0]

end DigitSums.H1.Q13246
end
