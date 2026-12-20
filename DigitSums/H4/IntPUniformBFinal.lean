import Mathlib
import DigitSums.H4.IntPUniformBDensity

/-!
# G2 pairs: the uniform pair estimate for `d ≥ 3` from `Eq9PU` alone

`BDeletePU` (`bDeletePU_holds`) and `BDensityPU` (`bDensityPU_holds`) are proved, so of the three
open nodes of `pairEst_deg3_uniform_of_open3` only `Eq9PU` remains.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPU

open H4.Int H4.IntP

/-- **G2 pairs, `d ≥ 3`**: the uniform pair estimate (saving `c` before `P`) from `Eq9PU`. -/
theorem pairEst_deg3_uniform_of_eq9 (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (u : ℝ) (hu : 0 < u) (D : ℕ)
    (h9U : Eq9PU b d u) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
      PairEstC b P γ u D c :=
  pairEst_deg3_uniform_of_open3 b hb d hd γ hγ u hu D h9U
    (bDeletePU_holds b hb d hd γ D u hu) (bDensityPU_holds b hb d hd D u hu)

end H4.IntPU

#print axioms H4.IntPU.pairEst_deg3_uniform_of_eq9
