import DigitSums.H4P.HL.E.H0d_FinalMinor
import DigitSums.H4P.HL.E.R13_MajorSingular

/-!
# H0d: major arcs from Siegel–Walfisz (r13's R13.6)

`H4P.HL.E.R13Major.majorArcBound_of_SW` (seat r13, `R13_MajorSingular.lean`, imported
unedited) gives `MajorArcAll` from the accepted Input `SiegelWalfisz` and r13's open child
`R13Major.SWtoArcApprox` (the arc approximation of H4 v7.3 l.288).
-/

open Filter

namespace H4P.HL.E.H0d5

theorem majorArcAll_of_SW (hSW : H4P.HL.D.Inputs.SiegelWalfisz)
    (hstep : H4P.HL.E.R13Major.SWtoArcApprox) : MajorArcAll :=
  fun K κ d k η w hk hkd hη hw hW =>
    H4P.HL.E.R13Major.majorArcBound_of_SW hSW hstep K κ d k η w hk hkd hη hw hW

/-- `Stmt.MidDegree` conditional on the accepted Inputs `HR_Thm5_7`, `SiegelWalfisz`,
`PeluseThm33` and the open children `R13Major.SWtoArcApprox` (r13) and `R15ChildrenST`
(D's R8/R9, seats r8/r9). -/
theorem midDegree_SW (hHR : H4P.HL.E.Sel.HR_Thm5_7)
    (hSW : H4P.HL.D.Inputs.SiegelWalfisz) (hP : H4P.HL.D.Inputs.PeluseThm33)
    (hstep : H4P.HL.E.R13Major.SWtoArcApprox) (h : R15ChildrenST) :
    H4P.HL.C2.Stmt.MidDegree :=
  midDegree_final hHR hSW hP (majorArcAll_of_SW hSW hstep) h

end H4P.HL.E.H0d5
