import DigitSums.H4P.HL.E.H0d_Final
import DigitSums.H4P.HL.E.R13_OneHat

/-!
# H0d: final assembly with r13's `oneHatTail` plugged in

`H4P.HL.E.R13.OneHat.oneHatTail : Minor.OneHatTail` (seat r13, file `R13_OneHat.lean`,
imported unedited) discharges the `OneHatTail` hypothesis of `midDegree_of_children`.
The remaining hypotheses are the accepted Inputs (`HR_Thm5_7`, `SiegelWalfisz`,
`PeluseThm33`) and the open children `KernelCover`, `TileTransfer`, `MajorArcAll`,
`R15ChildrenST`.
-/

namespace H4P.HL.E.H0d5

/-- `Stmt.MidDegree` with `OneHatTail` discharged. -/
theorem midDegree_of_children' (hHR : H4P.HL.E.Sel.HR_Thm5_7)
    (hSW : H4P.HL.D.Inputs.SiegelWalfisz) (hP : H4P.HL.D.Inputs.PeluseThm33)
    (hKC : H4P.HL.E.R13.Minor.KernelCover) (hTT : ∀ d k : ℕ, H4P.HL.E.R13.Minor.TileTransfer d k)
    (hM : MajorArcAll) (h : R15ChildrenST) : H4P.HL.C2.Stmt.MidDegree :=
  midDegree_of_children hHR hSW hP hKC hTT H4P.HL.E.R13.OneHat.oneHatTail hM h

end H4P.HL.E.H0d5
