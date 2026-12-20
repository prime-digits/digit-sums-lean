import DigitSums.H4P.HL.UR.CubeBox.Final
import DigitSums.H4P.HL.UR.CubeBox.MultiCorner

/-!
# Paper 4 rows from the fixed-offset node `PureDigitCubeRestMC` (G1 of the App. G plan)

`PureDigitCubeRestMC` (fixed non-degenerate offsets for `d ≥ 2`, Fejér non-resonant pairs for
`d = 1`) `→ PureDigitCubeRest` (`MultiCorner.pureDigitCubeRest_of_mc`) `→` the frozen statements
(`CubeBoxFinal`).
-/

namespace H4P.HL.UR.DC.CubeBoxFinalMC

open H4P.HL.UR.DC

/-- **`thm:ur-uniform`** (frozen spec) from `PureDigitCubeRestMC`. -/
theorem ur_uniform_of_mc (h : MultiCorner.PureDigitCubeRestMC) :
    type_of% @H4P.SpecHL.ur_uniform :=
  CubeBoxFinal.ur_uniform_of_rest (MultiCorner.pureDigitCubeRest_of_mc h)

/-- **`cor:prime-tuples`** (frozen spec) from `PureDigitCubeRestMC` and [KKL26, Thm 1.1]. -/
theorem prime_tuples_of_mc_and_KKL26 (h : MultiCorner.PureDigitCubeRestMC)
    (hKKL : H4P.HL.UR.KKL26_PolyPET) : type_of% @H4P.SpecHL.prime_tuples :=
  CubeBoxFinal.prime_tuples_of_rest_and_KKL26 (MultiCorner.pureDigitCubeRest_of_mc h) hKKL

/-- **`lem:dual-insert`** (its conclusion `DualBoxInput`) from `PureDigitCubeRestMC`. -/
theorem dual_insert_of_mc (h : MultiCorner.PureDigitCubeRestMC) : DualBoxInput :=
  CubeBoxFinal.dual_insert_of_rest (MultiCorner.pureDigitCubeRest_of_mc h)

end H4P.HL.UR.DC.CubeBoxFinalMC

#print axioms H4P.HL.UR.DC.CubeBoxFinalMC.ur_uniform_of_mc
#print axioms H4P.HL.UR.DC.CubeBoxFinalMC.prime_tuples_of_mc_and_KKL26
#print axioms H4P.HL.UR.DC.CubeBoxFinalMC.dual_insert_of_mc
