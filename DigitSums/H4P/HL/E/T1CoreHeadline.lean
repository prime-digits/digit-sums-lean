import DigitSums.H4P.HL.E.R9f_Wire
import DigitSums.H4P.HL.E.H0d_FinalSW
import DigitSums.H4P.HL.E.H0d_FinalMinor
import DigitSums.H4P.HL.E.R13_SWArc
import DigitSums.AuditP4.GrhL2

/-!
# Paper 4 v7.6 headline from `ModelResidualD` and literature inputs (T1Core, wiring)

`H4P.HL.D.headline_of_nodes` takes `VbuGoal` (the conclusion of R15), not `ModelResidualD`.
This file makes the dependence explicit: every headline statement of `thm:main-grh`, the
reduction `thm:reduction` and the mid-degree statement follow from

* the literature inputs already accepted in the tree:
  `Sel.HR_Thm5_7` (Halberstam–Richert 1974, Thm 5.7), `D.Inputs.SiegelWalfisz`,
  `D.Inputs.PeluseThm33` (Peluse 2020, Thm 3.3), `D.Case1.Inputs.RvM_LocalCount`
  (Riemann–von Mangoldt local zero count), `D.Inputs.MV07.theorem_12_12`
  (Montgomery–Vaughan, Thm 12.12); GRH [Alp26] and MRT [MRT19, Prop 3.4] are hypotheses inside
  the frozen statements;
* the single open node `R9f.ModelResidualD` (the core of `lem:transfer-T1`).

All other nodes on the way are proved in the tree: `chiExists`, `R8c.r8Node`/`majorantM4`
(inside `r15ChildrenST_of_d`), `R13.SWArc.sWtoArcApprox`, `H0d5.minorArcAnalysis`,
`AuditP4.grh_L2_of_inputs`.
-/

namespace H4P.HL.E.T1Core

open H4P.HL.E.H0d5

/-- `R15ChildrenU` from `ModelResidualD` and Siegel–Walfisz. -/
theorem r15ChildrenU_of_modelResidualD (hSW : H4P.HL.D.Inputs.SiegelWalfisz)
    (hR : H4P.HL.E.R9f.ModelResidualD) : R15ChildrenU :=
  r15ChildrenU_of_ST (majorArcAll_of_SW hSW H4P.HL.E.R13.SWArc.sWtoArcApprox)
    (H4P.HL.E.R9f.r15ChildrenST_of_d hR H4P.HL.E.R9f.chiExists)

/-- **`thm:reduction` from literature inputs and `ModelResidualD`.** -/
theorem reduction_of_modelResidualD (hHR : H4P.HL.E.Sel.HR_Thm5_7)
    (hSW : H4P.HL.D.Inputs.SiegelWalfisz) (hP : H4P.HL.D.Inputs.PeluseThm33)
    (hR : H4P.HL.E.R9f.ModelResidualD) : H4P.HL.C2.Stmt.Reduction :=
  H4P.HL.D.reduction_of_VbuGoal (H4P.HL.E.Sel.selbergUpperSieve_all hHR) hSW
    (H4P.HL.D.R13.vbuGoal_of_childrenP hP
      (H4P.HL.E.R13.r15ChildrenP_of_arcs
        (r15ChildrenArcs_of_U minorArcAnalysis (r15ChildrenU_of_modelResidualD hSW hR))))

/-- **`thm:main-grh` (all five frozen headline statements) and item (2) (`MidDegree`) from
literature inputs and the single open node `ModelResidualD`.** -/
theorem mainGRH_of_modelResidualD (hHR : H4P.HL.E.Sel.HR_Thm5_7)
    (hSW : H4P.HL.D.Inputs.SiegelWalfisz) (hP : H4P.HL.D.Inputs.PeluseThm33)
    (hRvM : H4P.HL.D.Case1.Inputs.RvM_LocalCount) (hMV : H4P.HL.D.Inputs.MV07.theorem_12_12)
    (hR : H4P.HL.E.R9f.ModelResidualD) :
    (H4P.HL.C2.Stmt.MainGRH ∧ H4P.HL.C2.Stmt.MainGRH_natural ∧ H4P.HL.C2.Stmt.MainGRH_ae ∧
      H4P.HL.C2.Stmt.SmallDegree ∧ H4P.HL.C2.Stmt.SmallDegree_natural) ∧
      H4P.HL.C2.Stmt.MidDegree :=
  ⟨H4P.HL.C2.headline_of (reduction_of_modelResidualD hHR hSW hP hR)
      (DigitSums.AuditP4.grh_L2_of_inputs hRvM hMV),
    H4P.HL.E.R9f.midDegree_r9f hHR hSW hP hR⟩

end H4P.HL.E.T1Core

#print axioms H4P.HL.E.T1Core.reduction_of_modelResidualD
#print axioms H4P.HL.E.T1Core.mainGRH_of_modelResidualD
#print axioms H4P.HL.E.R8c.majorantM4
#print axioms H4P.HL.E.R9.famPseudo_TU1_r8c
#print axioms H4P.HL.E.R9.transferT1_of_famPel
