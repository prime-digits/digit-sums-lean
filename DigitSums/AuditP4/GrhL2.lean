import DigitSums.H4P.HL.E.G7_Main
import DigitSums.H4P.HL.D.G11_Assembly
import DigitSums.H4P.HL.D.G5_Explicit
import DigitSums.H4P.HL.D.Case2_CharExpand2
/-!
# Paper 4 v7.6 `lem:grh-L2`, assembled

`Stmt.GrhL2 := Inputs.DirichletGRH → AllCenterL2 0` is the frozen statement of `lem:grh-L2`
(all-center minor-arc `L²` at level `θ = 0`, all `V ∈ [X^δ, X]`, arcs of length `1/V`).
Every node below it is proved: G5 (`g5_explicit`), G7 (`normSP`), G11 (`g11`) and the
Case 2 lift (`liftMeanSquare_of_G11`). The only hypotheses left are the two declared
literature inputs: the Riemann–von Mangoldt local zero count and Montgomery–Vaughan
Theorem 12.12. GRH itself is the hypothesis inside the statement.
-/

namespace DigitSums.AuditP4

theorem grh_L2_of_inputs (hR : H4P.HL.D.Case1.Inputs.RvM_LocalCount)
    (hMV : H4P.HL.D.Inputs.MV07.theorem_12_12) : H4P.HL.C2.Stmt.GrhL2 :=
  H4P.HL.E.G7.grhL2_of_nodes_G5 hR (fun _ => H4P.HL.D.Case1.G5E.g5_explicit hR hMV)
    (fun hG => H4P.HL.D.Case2.liftMeanSquare_of_G11 (H4P.HL.D.G11A.g11 hG hR hMV))

end DigitSums.AuditP4

#print axioms DigitSums.AuditP4.grh_L2_of_inputs
