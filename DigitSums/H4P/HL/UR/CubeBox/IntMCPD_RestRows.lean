import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_Rest
import DigitSums.H4P.HL.UR.CubeBox.FinalMC

/-!
# Paper 4 rows thm:ur-uniform, cor:prime-tuples, lem:dual-insert from degrees `d = 1, 2`

The rows were REDUCED (gate E6) to `MultiCorner.PureDigitCubeRestMC`. After gate D3 the
degrees `d ≥ 3` of that node are theorems (`pureDigitCubeRestMC_of_low`), so the rows now
reduce to `PureDigitCubeRestMCLow` (`d = 1, 2`).
-/

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox

/-- **`thm:ur-uniform`** (frozen spec) from the degrees `d = 1, 2` of `PureDigitCubeRestMC`. -/
theorem ur_uniform_of_low (h : PureDigitCubeRestMCLow) : type_of% @H4P.SpecHL.ur_uniform :=
  CubeBoxFinalMC.ur_uniform_of_mc (pureDigitCubeRestMC_of_low h)

/-- **`cor:prime-tuples`** (frozen spec) from the degrees `d = 1, 2` and [KKL26, Thm 1.1]. -/
theorem prime_tuples_of_low_and_KKL26 (h : PureDigitCubeRestMCLow)
    (hKKL : H4P.HL.UR.KKL26_PolyPET) : type_of% @H4P.SpecHL.prime_tuples :=
  CubeBoxFinalMC.prime_tuples_of_mc_and_KKL26 (pureDigitCubeRestMC_of_low h) hKKL

/-- **`lem:dual-insert`** (its conclusion `DualBoxInput`) from the degrees `d = 1, 2`. -/
theorem dual_insert_of_low (h : PureDigitCubeRestMCLow) : DualBoxInput :=
  CubeBoxFinalMC.dual_insert_of_mc (pureDigitCubeRestMC_of_low h)

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.ur_uniform_of_low
#print axioms H4P.HL.UR.DC.IntMCPD.prime_tuples_of_low_and_KKL26
#print axioms H4P.HL.UR.DC.IntMCPD.dual_insert_of_low
