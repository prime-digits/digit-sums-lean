import DigitSums.H4P.HL.UR.CubeBox.Bridge
import DigitSums.H4P.HL.UR.CubeBox.Q11843Bridge

/-!
# Paper 4 rows `thm:ur-uniform`, `cor:prime-tuples`, `lem:dual-insert` from `PureDigitCubeRest`

Chain: `PureDigitCubeRest` (open; non-resonant pairs for every `d`, single cubes for `d ≥ 2`)
→ `CubeBox.PureDigitCubeInput` (Q11843 + `PureDigitCubeWire`) → `H4P.HL.UR.DC.CubeBoxInput`
(Q11762 + `CubeBoxBridge`) → the frozen statements (Duet A's `DCCore`).
-/

namespace H4P.HL.UR.DC.CubeBoxFinal

open H4P.HL.UR.DC

theorem cubeBox_of_rest (h : PureDigitCubeWire.PureDigitCubeRest) : CubeBoxInput :=
  CubeBoxBridge.cubeBox_of_pureDigitCube (PureDigitCubeWire.pureDigitCube_of_rest h)

/-- **`thm:ur-uniform`** (frozen spec) from `PureDigitCubeRest`. -/
theorem ur_uniform_of_rest (h : PureDigitCubeWire.PureDigitCubeRest) :
    type_of% @H4P.SpecHL.ur_uniform :=
  CubeBoxBridge.ur_uniform_of_pureDigitCube (PureDigitCubeWire.pureDigitCube_of_rest h)

/-- **`cor:prime-tuples`** (frozen spec) from `PureDigitCubeRest` and [KKL26, Thm 1.1]. -/
theorem prime_tuples_of_rest_and_KKL26 (h : PureDigitCubeWire.PureDigitCubeRest)
    (hKKL : H4P.HL.UR.KKL26_PolyPET) : type_of% @H4P.SpecHL.prime_tuples :=
  CubeBoxBridge.prime_tuples_of_pureDigitCube_and_KKL26
    (PureDigitCubeWire.pureDigitCube_of_rest h) hKKL

/-- **`lem:dual-insert`** (its conclusion `DualBoxInput`) from `PureDigitCubeRest`. -/
theorem dual_insert_of_rest (h : PureDigitCubeWire.PureDigitCubeRest) : DualBoxInput :=
  CubeBoxBridge.dual_insert_of_pureDigitCube (PureDigitCubeWire.pureDigitCube_of_rest h)

end H4P.HL.UR.DC.CubeBoxFinal

#print axioms H4P.HL.UR.DC.CubeBoxFinal.ur_uniform_of_rest
#print axioms H4P.HL.UR.DC.CubeBoxFinal.prime_tuples_of_rest_and_KKL26
#print axioms H4P.HL.UR.DC.CubeBoxFinal.dual_insert_of_rest
