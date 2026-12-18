import DigitSums.H4P.HL.E.H0d_FinalOH
import DigitSums.H4P.HL.E.R13_KCover
import DigitSums.H4P.HL.E.R13_Tile

/-!
# H0d: `MinorArcAnalysis` proved; final assembly

r13's `KCover.kernelCover`, `Tile.tileTransfer` and `OneHat.oneHatTail` (files imported
unedited) discharge the three children of `minorArcAnalysis_of_children`, so
`MinorArcAnalysis` holds outright. `Stmt.MidDegree` then depends only on the accepted
Inputs `HR_Thm5_7`, `SiegelWalfisz`, `PeluseThm33` and the open children
`MajorArcAll` and `R15ChildrenST`.
-/

namespace H4P.HL.E.H0d5

/-- `MinorArcAnalysis` (H4 v7.3 minor-arc regime, l.279–281, scale by scale). PROVED. -/
theorem minorArcAnalysis : MinorArcAnalysis :=
  minorArcAnalysis_of_children H4P.HL.E.R13.KCover.kernelCover
    H4P.HL.E.R13.Tile.tileTransfer H4P.HL.E.R13.OneHat.oneHatTail

/-- `Stmt.MidDegree` conditional on accepted Inputs and the open `MajorArcAll`, `R15ChildrenST`. -/
theorem midDegree_final (hHR : H4P.HL.E.Sel.HR_Thm5_7)
    (hSW : H4P.HL.D.Inputs.SiegelWalfisz) (hP : H4P.HL.D.Inputs.PeluseThm33)
    (hM : MajorArcAll) (h : R15ChildrenST) : H4P.HL.C2.Stmt.MidDegree :=
  midDegree_of_U (H4P.HL.E.Sel.selbergUpperSieve_all hHR) hSW hP minorArcAnalysis
    (r15ChildrenU_of_ST hM h)

/-- The headline package with the same hypotheses plus the GRH cases. -/
theorem headline_final (hHR : H4P.HL.E.Sel.HR_Thm5_7)
    (hSW : H4P.HL.D.Inputs.SiegelWalfisz) (hP : H4P.HL.D.Inputs.PeluseThm33)
    (hM : MajorArcAll) (h : R15ChildrenST)
    (h1 : H4P.SpecHL.Inputs.DirichletGRH → H4P.HL.C3.Case1)
    (h2 : H4P.SpecHL.Inputs.DirichletGRH → H4P.HL.C3.Case2) :
    H4P.HL.C2.Stmt.MainGRH ∧ H4P.HL.C2.Stmt.MainGRH_natural ∧ H4P.HL.C2.Stmt.MainGRH_ae ∧
      H4P.HL.C2.Stmt.SmallDegree ∧ H4P.HL.C2.Stmt.SmallDegree_natural :=
  headline_of_U (H4P.HL.E.Sel.selbergUpperSieve_all hHR) hSW hP minorArcAnalysis
    (r15ChildrenU_of_ST hM h) h1 h2

end H4P.HL.E.H0d5
