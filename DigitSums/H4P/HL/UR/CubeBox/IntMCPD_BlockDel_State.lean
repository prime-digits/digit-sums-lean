import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_State
import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_BlockDel

/-!
# Paper 4 App. G: `MCPair`, `d ≥ 3`, state after `BlockDelMCPP`

`mcPair_d3_state` with its input `BlockDelMCPP b hb d γ 0 q u` discharged by
`blockDelMCPP_holds` (`IntMCPD_BlockDel`). Open inputs left: `HSchedMCPP`, `HCancelMCPP`,
`HFinishMCPP`, and the eq. (9) per-test bounds F1–F6 (`Eq9BndMCPP`).
-/

open Polynomial

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP

/-- **`MCPair` for `d ≥ 3`** from the remaining open nodes (`BlockDelMCPP` now PROVED). -/
theorem mcPair_d3_state_bd (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ) (u : ℝ) (hu : 0 < u)
    (hSU : HSchedMCPP b d q u) (hNU : HCancelMCPP b d γ q u) (hFU : HFinishMCPP b d γ q u)
    (f1 : Eq9BndMCPP b d u q PMC9.F1) (f2 : Eq9BndMCPP b d u q PMC9.F2)
    (f3 : Eq9BndMCPP b d u q PMC9.F3) (f4 : Eq9BndMCPP b d u q PMC9.F4)
    (f5 : Eq9BndMCPP b d u q PMC9.F5) (f6 : Eq9BndMCPP b d u q PMC9.F6) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MCPair b P γ q u c η :=
  mcPair_d3_state b hb d hd γ hγ q u hu hSU hNU hFU f1 f2 f3 f4 f5 f6
    (blockDelMCPP_holds b hb d hd γ 0 q u hu)

end H4P.HL.UR.DC.IntMCPD

#check @H4P.HL.UR.DC.IntMCPD.blockDelMCPP_holds
#print axioms H4P.HL.UR.DC.IntMCPD.mcPair_d3_state_bd
