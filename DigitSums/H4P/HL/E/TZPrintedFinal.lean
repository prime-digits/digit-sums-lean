import DigitSums.H4P.HL.E.TZPrintedTuple
import DigitSums.H4P.HL.E.T1Final

/-!
# Paper 4 headline chain from the printed [TZ18, Thm 2.6]

The literature input `R9f.TZ18_Thm2_6T` (tuple form, not printed in [TZ18]) is replaced by
`TZPrinted.TZ18_Thm2_6_printed` (Theorem 2.6 exactly as printed, single function `f`), via the
proved `TZPrinted.tz18T_of_printed`.
-/

namespace H4P.HL.E.TZPrinted

/-- `ModelResidualD` (core of `lem:transfer-T1`) from the printed [TZ18, Thm 2.6]. -/
theorem modelResidualD_of_printed (hTZ : TZ18_Thm2_6_printed) : H4P.HL.E.R9f.ModelResidualD :=
  H4P.HL.E.T1Final.modelResidualD_of_TZ (tz18T_of_printed hTZ)

/-- `thm:reduction` from the printed inputs. -/
theorem reduction_from_printed_inputs (hHR : H4P.HL.E.Sel.HR_Thm5_7)
    (hSW : H4P.HL.D.Inputs.SiegelWalfisz) (hP : H4P.HL.D.Inputs.PeluseThm33)
    (hTZ : TZ18_Thm2_6_printed) : H4P.HL.C2.Stmt.Reduction :=
  H4P.HL.E.T1Final.reduction_from_inputs hHR hSW hP (tz18T_of_printed hTZ)

/-- `thm:main-grh` (with its natural, a.e., small-degree and mid-degree companions) from the
printed inputs. -/
theorem mainGRH_from_printed_inputs (hHR : H4P.HL.E.Sel.HR_Thm5_7)
    (hSW : H4P.HL.D.Inputs.SiegelWalfisz) (hPel : H4P.HL.D.Inputs.PeluseThm33)
    (hRvM : H4P.HL.D.Case1.Inputs.RvM_LocalCount) (hMV : H4P.HL.D.Inputs.MV07.theorem_12_12)
    (hTZ : TZ18_Thm2_6_printed) :
    (H4P.HL.C2.Stmt.MainGRH ∧ H4P.HL.C2.Stmt.MainGRH_natural ∧ H4P.HL.C2.Stmt.MainGRH_ae ∧
      H4P.HL.C2.Stmt.SmallDegree ∧ H4P.HL.C2.Stmt.SmallDegree_natural) ∧
      H4P.HL.C2.Stmt.MidDegree :=
  H4P.HL.E.T1PETHeadline.mainGRH_from_inputs hHR hSW hPel hRvM hMV (tz18T_of_printed hTZ)

end H4P.HL.E.TZPrinted

#print axioms H4P.HL.E.TZPrinted.tz18T_of_printed
#print axioms H4P.HL.E.TZPrinted.printed_hyps_satisfiable
#print axioms H4P.HL.E.TZPrinted.modelResidualD_of_printed
#print axioms H4P.HL.E.TZPrinted.reduction_from_printed_inputs
#print axioms H4P.HL.E.TZPrinted.mainGRH_from_printed_inputs
