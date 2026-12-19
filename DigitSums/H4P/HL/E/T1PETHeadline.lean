import DigitSums.H4P.HL.E.T1Headline
import DigitSums.H4P.HL.E.T1PETNode

/-!
# Paper 4 headline from the literature inputs alone

`T1Headline.mainGRH_of_PET_TZ` with the polynomial-algebra node `PETNode` discharged by
`T1GVN.petNode_proved`. The remaining hypotheses are the literature inputs (Harman–Rivat-type
Thm 5.7, Siegel–Walfisz, Peluse Thm 3.3, the local count, Montgomery–Vaughan Thm 12.12,
Tao–Ziegler 2018 Thm 2.6 in tuple form).
-/

namespace H4P.HL.E.T1PETHeadline

theorem mainGRH_from_inputs (hHR : H4P.HL.E.Sel.HR_Thm5_7)
    (hSW : H4P.HL.D.Inputs.SiegelWalfisz) (hPel : H4P.HL.D.Inputs.PeluseThm33)
    (hRvM : H4P.HL.D.Case1.Inputs.RvM_LocalCount) (hMV : H4P.HL.D.Inputs.MV07.theorem_12_12)
    (hTZ : H4P.HL.E.R9f.TZ18_Thm2_6T) :
    (H4P.HL.C2.Stmt.MainGRH ∧ H4P.HL.C2.Stmt.MainGRH_natural ∧ H4P.HL.C2.Stmt.MainGRH_ae ∧
      H4P.HL.C2.Stmt.SmallDegree ∧ H4P.HL.C2.Stmt.SmallDegree_natural) ∧
      H4P.HL.C2.Stmt.MidDegree :=
  H4P.HL.E.T1Headline.mainGRH_of_PET_TZ hHR hSW hPel hRvM hMV
    H4P.HL.E.T1GVN.petNode_proved hTZ

end H4P.HL.E.T1PETHeadline

#print axioms H4P.HL.E.T1PETHeadline.mainGRH_from_inputs
