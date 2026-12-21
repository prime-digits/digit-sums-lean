import Mathlib
import DigitSums.H1.Q13246.Euler
import DigitSums.H1.Q13246.LogSum

open Real MeasureTheory
noncomputable section
namespace DigitSums.H1.Q13246

/-- subadditivity of `negMulLog` on nonnegatives. -/
theorem negMulLog_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.negMulLog (x + y) ≤ Real.negMulLog x + Real.negMulLog y := by
  rcases hx.eq_or_lt with rfl | hx'
  · simp
  rcases hy.eq_or_lt with rfl | hy'
  · simp
  have h1 : Real.log x ≤ Real.log (x + y) := Real.log_le_log hx' (by linarith)
  have h2 : Real.log y ≤ Real.log (x + y) := Real.log_le_log hy' (by linarith)
  simp only [Real.negMulLog]
  nlinarith [mul_le_mul_of_nonneg_left h1 hx, mul_le_mul_of_nonneg_left h2 hy]

theorem negMulLog_sum_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    Real.negMulLog (∑ i ∈ s, a i) ≤ ∑ i ∈ s, Real.negMulLog (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    calc Real.negMulLog (a i + ∑ j ∈ s, a j)
        ≤ Real.negMulLog (a i) + Real.negMulLog (∑ j ∈ s, a j) :=
          negMulLog_add_le (ha i) (Finset.sum_nonneg fun j _ => ha j)
      _ ≤ _ := by linarith

/-- infinite subadditivity -/
theorem negMulLog_tsum_le {ι : Type*} (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1)
    {S : ℝ} (hS : HasSum a S) (hsum : Summable fun i => Real.negMulLog (a i)) :
    Real.negMulLog S ≤ ∑' i, Real.negMulLog (a i) := by
  have hcont : Continuous Real.negMulLog := Real.continuous_negMulLog
  have ht : Filter.Tendsto (fun s : Finset ι => Real.negMulLog (∑ i ∈ s, a i)) Filter.atTop
      (nhds (Real.negMulLog S)) := (hcont.tendsto S).comp hS
  refine le_of_tendsto' ht fun s => ?_
  refine le_trans (negMulLog_sum_le s a ha) ?_
  exact hsum.sum_le_tsum s (fun i _ => Real.negMulLog_nonneg (ha i) (ha1 i))

end DigitSums.H1.Q13246
end
