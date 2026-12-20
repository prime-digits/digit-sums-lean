import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_StabFinal
import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_Eq4Main

/-!
# Paper 4 App. G: `MCPair`, `d ≥ 3`, combined state after gate D3 seats

`StabilityMCPP` is a theorem of `Eq4MCPP` (`stabilityMCPP_of_eq4`), and `Eq4MCPP` is a
theorem of the S⁺ mode bound `ModeMCPP` (`eq4MCPP_of_mode`). Open inputs left:
`ModeMCPP`, `HighMCPP`, `Eq9MCPP`, `BlockDelMCPP`.
-/

open Polynomial

namespace H4P.HL.UR.DC.IntMCPD
open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP

/-- **`MCPair` for `d ≥ 3`** (PROVED from four open nodes): `ModeMCPP`, `HighMCPP`,
`Eq9MCPP`, `BlockDelMCPP`. -/
theorem mcPair_of_open5 (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ) (u : ℝ) (hu : 0 < u)
    (hmo : ModeMCPP b d q u) (hH : HighMCPP b d γ 0 q u)
    (h9 : Eq9MCPP b d q u) (hbd : BlockDelMCPP b hb d γ 0 q u) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MCPair b P γ q u c η :=
  mcPair_of_open4 b hb d hd γ hγ q u hu (eq4MCPP_of_mode b hb d hd q u hu hmo) hH h9 hbd

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.mcPair_of_open5
