import Mathlib
import DigitSums.H1.Spec

/-!
# Shared definitions for the H1 node files (run Q8148). Definitions only; no theorems.
-/

open Finset

noncomputable section

namespace DigitSums.H1

/-- Ramanujan sum `c_r(n) = Σ_{0 ≤ k < r, (k,r)=1} e(kn/r)` (so `c_1(n) = 1`). -/
def ramanujan (r : ℕ) (n : ℤ) : ℂ :=
  ∑ k ∈ (Finset.range r).filter (fun k => Nat.Coprime k r), Spec.e ((k : ℝ) * n / r)

end DigitSums.H1
