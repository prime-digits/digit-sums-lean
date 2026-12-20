import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_ModeFinal
import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_HighMain
import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_Eq9Main

/-!
# Paper 4 App. G: `MCPair`, `d ≥ 3`, state for gate D3

PROVED: `ModeMCPP` (`modeMCPP_holds`), hence `Eq4MCPP` (`eq4MCPP_holds`), `MargMCPP`,
`MassMCPP`, `StabilityMCPP` (`stabilityMCPP_of_eq4`); in §6 `HStartMonoMCPP`, `HRatioMCPP`,
`HCauchyMCPP`; in eq. (9) the changed test F7 (T3c, `eq9F7MCPP_of_eq4`).

Open inputs left: the §6 pair nodes `HSchedMCPP`, `HCancelMCPP`, `HFinishMCPP`; the unchanged
eq. (9) per-test bounds F1–F6 (`Eq9BndMCPP`); and `BlockDelMCPP`.
-/

open Polynomial

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP

/-- **`MCPair` for `d ≥ 3`, state at gate D3** (PROVED from the named open nodes). -/
theorem mcPair_d3_state (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ) (u : ℝ) (hu : 0 < u)
    (hSU : HSchedMCPP b d q u) (hNU : HCancelMCPP b d γ q u) (hFU : HFinishMCPP b d γ q u)
    (f1 : Eq9BndMCPP b d u q PMC9.F1) (f2 : Eq9BndMCPP b d u q PMC9.F2)
    (f3 : Eq9BndMCPP b d u q PMC9.F3) (f4 : Eq9BndMCPP b d u q PMC9.F4)
    (f5 : Eq9BndMCPP b d u q PMC9.F5) (f6 : Eq9BndMCPP b d u q PMC9.F6)
    (hbd : BlockDelMCPP b hb d γ 0 q u) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MCPair b P γ q u c η :=
  mcPair_of_high3 b hb d hd γ hγ q u hu (modeMCPP_holds b hb d hd q u hu) hSU hNU hFU
    (eq9MCPP_of_eq4_bnds b hb d hd q u hu (eq4MCPP_holds b hb d hd q u hu) f1 f2 f3 f4 f5 f6) hbd

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.mcPair_d3_state
