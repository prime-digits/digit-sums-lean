import Mathlib
import DigitSums.H1.Q13206.Spec

open Real MeasureTheory
noncomputable section
namespace DigitSums.H1.Q13246

/-- `q_k(u) = sin²(πu) / (π² (u+k)²)`. -/
def qk (u : ℝ) (k : ℤ) : ℝ := Real.sin (π * u) ^ 2 / (π ^ 2 * (u + k) ^ 2)

end DigitSums.H1.Q13246
end
