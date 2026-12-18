import DigitSums.H4P.HL.E.R9d_Chi
import DigitSums.H4P.HL.E.H0d_FinalSW
import DigitSums.H4P.HL.E.R13_SWArc

/-!
# `Stmt.MidDegree` from accepted Inputs and the r9d residual (Duet E seat r9d)

`midDegree_r9d` instantiates seat h0d's `H0d5.midDegree_SW` (unedited) with
* `R13.SWArc.sWtoArcApprox` (seat r13, compiled here unedited) for the major-arc child, and
* `r15ChildrenST_of` (this seat) for `R15ChildrenST`.

Hypotheses: the accepted Inputs `Sel.HR_Thm5_7`, `D.Inputs.SiegelWalfisz`,
`D.Inputs.PeluseThm33` and the open node `ModelResidual` (paper `lem:transfer-T1` Steps 3–4,
h4v73.tex l.343–345); `ChiExists` is PROVED (`R9d_Chi.chiExists`). **CONDITIONAL** on
`ModelResidual` only, besides accepted Inputs.
-/

namespace H4P.HL.E.R9

theorem midDegree_r9d (hHR : H4P.HL.E.Sel.HR_Thm5_7) (hSW : H4P.HL.D.Inputs.SiegelWalfisz)
    (hP : H4P.HL.D.Inputs.PeluseThm33) (hR : ModelResidual) (hχ : ChiExists) :
    H4P.HL.C2.Stmt.MidDegree :=
  H4P.HL.E.H0d5.midDegree_SW hHR hSW hP H4P.HL.E.R13.SWArc.sWtoArcApprox
    (r15ChildrenST_of hR hχ)

/-- **`Stmt.MidDegree`, CONDITIONAL** on accepted Inputs and `ModelResidual` only. -/
theorem midDegree_r9d' (hHR : H4P.HL.E.Sel.HR_Thm5_7) (hSW : H4P.HL.D.Inputs.SiegelWalfisz)
    (hP : H4P.HL.D.Inputs.PeluseThm33) (hR : ModelResidual) : H4P.HL.C2.Stmt.MidDegree :=
  midDegree_r9d hHR hSW hP hR chiExists

end H4P.HL.E.R9
