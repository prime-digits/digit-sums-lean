import DigitSums.H4P.HL.E.T1P34Main
import DigitSums.H4P.HL.E.T1GVNNode

/-!
# Paper 4 headline from the literature inputs and the PET node

Combines `T1GVN.gvnNode_of_PET` (GVNNode from the polynomial-algebra node `PETNode`) and
`T1Dens.prop34Node_of_TZ` (Prop34Node from Tao–Ziegler 2018 Thm 2.6, tuple form).
-/

namespace H4P.HL.E.T1Headline

theorem mainGRH_of_PET_TZ (hHR : H4P.HL.E.Sel.HR_Thm5_7)
    (hSW : H4P.HL.D.Inputs.SiegelWalfisz) (hPel : H4P.HL.D.Inputs.PeluseThm33)
    (hRvM : H4P.HL.D.Case1.Inputs.RvM_LocalCount) (hMV : H4P.HL.D.Inputs.MV07.theorem_12_12)
    (hPET : H4P.HL.E.T1GVN.PETNode) (hTZ : R9f.TZ18_Thm2_6T) :
    (H4P.HL.C2.Stmt.MainGRH ∧ H4P.HL.C2.Stmt.MainGRH_natural ∧ H4P.HL.C2.Stmt.MainGRH_ae ∧
      H4P.HL.C2.Stmt.SmallDegree ∧ H4P.HL.C2.Stmt.SmallDegree_natural) ∧
      H4P.HL.C2.Stmt.MidDegree :=
  H4P.HL.E.T1Dens.mainGRH_of_GVN_TZ hHR hSW hPel hRvM hMV
    (H4P.HL.E.T1GVN.gvnNode_of_PET hPET) hTZ

end H4P.HL.E.T1Headline

#print axioms H4P.HL.E.T1Headline.mainGRH_of_PET_TZ
