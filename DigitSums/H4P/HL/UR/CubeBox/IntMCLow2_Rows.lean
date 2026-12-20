import DigitSums.H4P.HL.UR.CubeBox.IntMCLow1_Pair
import DigitSums.H4P.HL.UR.CubeBox.IntMCQD6_Final
import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_RestRows

/-!
# Paper 4 rows 1.3, 1.4, 4.1: only `d = 2` pairs remain

`Deg2Single` is now a theorem (`IntMCQD2.mcSingle_deg2_holds`, via `terminalCfgQ_holds`), and
`d = 1` is `nonResPair_deg1`. So `PureDigitCubeRestMC`, and with it thm:ur-uniform,
cor:prime-tuples and lem:dual-insert, reduce to `Deg2Pair` (`MCPair` for quadratic `P`).
-/

namespace H4P.HL.UR.DC.IntMCLow2

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.IntMCLow1

theorem deg2Single_holds : Deg2Single := fun b hb γ hγ q _ =>
  IntMCQD2.mcSingle_deg2_holds b hb γ hγ q

theorem pureDigitCubeRestMC_of_deg2Pair (hP : Deg2Pair) : MultiCorner.PureDigitCubeRestMC :=
  IntMCPD.pureDigitCubeRestMC_of_low (low_of_deg2 deg2Single_holds hP)

/-- **`thm:ur-uniform`** (frozen spec) from `Deg2Pair` alone. -/
theorem ur_uniform_of_deg2Pair (hP : Deg2Pair) : type_of% @H4P.SpecHL.ur_uniform :=
  IntMCPD.ur_uniform_of_low (low_of_deg2 deg2Single_holds hP)

/-- **`cor:prime-tuples`** (frozen spec) from `Deg2Pair` and [KKL26, Thm 1.1]. -/
theorem prime_tuples_of_deg2Pair_and_KKL26 (hP : Deg2Pair) (hKKL : H4P.HL.UR.KKL26_PolyPET) :
    type_of% @H4P.SpecHL.prime_tuples :=
  IntMCPD.prime_tuples_of_low_and_KKL26 (low_of_deg2 deg2Single_holds hP) hKKL

/-- **`lem:dual-insert`** (its conclusion `DualBoxInput`) from `Deg2Pair` alone. -/
theorem dual_insert_of_deg2Pair (hP : Deg2Pair) : DualBoxInput :=
  IntMCPD.dual_insert_of_low (low_of_deg2 deg2Single_holds hP)

end H4P.HL.UR.DC.IntMCLow2

#print axioms H4P.HL.UR.DC.IntMCLow2.deg2Single_holds
#print axioms H4P.HL.UR.DC.IntMCLow2.ur_uniform_of_deg2Pair
#print axioms H4P.HL.UR.DC.IntMCLow2.prime_tuples_of_deg2Pair_and_KKL26
#print axioms H4P.HL.UR.DC.IntMCLow2.dual_insert_of_deg2Pair
