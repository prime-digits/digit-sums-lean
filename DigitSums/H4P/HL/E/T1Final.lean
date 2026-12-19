import DigitSums.H4P.HL.E.T1PETHeadline
import DigitSums.H4P.HL.E.T1CoreHeadline

/-!
# Paper 4 v7.6: `thm:reduction` and `thm:main-grh` from published inputs only

`ModelResidualD` (the core of `lem:transfer-T1`) is proved from Tao–Ziegler 2018 Thm 2.6
(tuple form) via `GVNNode` (from the proved `PETNode`), `DensInNode` and `Prop34Node`.
-/

namespace H4P.HL.E.T1Final

theorem modelResidualD_of_TZ (hTZ : H4P.HL.E.R9f.TZ18_Thm2_6T) : H4P.HL.E.R9f.ModelResidualD :=
  H4P.HL.E.T1Dens.modelResidualD_of_GVN_Prop34
    (H4P.HL.E.T1GVN.gvnNode_of_PET H4P.HL.E.T1GVN.petNode_proved)
    (H4P.HL.E.T1Dens.prop34Node_of_TZ hTZ)

/-- `thm:reduction` (v7.6 l.90). -/
theorem reduction_from_inputs (hHR : H4P.HL.E.Sel.HR_Thm5_7)
    (hSW : H4P.HL.D.Inputs.SiegelWalfisz) (hP : H4P.HL.D.Inputs.PeluseThm33)
    (hTZ : H4P.HL.E.R9f.TZ18_Thm2_6T) : H4P.HL.C2.Stmt.Reduction :=
  H4P.HL.E.T1Core.reduction_of_modelResidualD hHR hSW hP (modelResidualD_of_TZ hTZ)

end H4P.HL.E.T1Final

#print axioms H4P.HL.E.T1Final.modelResidualD_of_TZ
#print axioms H4P.HL.E.T1Final.reduction_from_inputs
