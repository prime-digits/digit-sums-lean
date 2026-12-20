import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_CStepState
import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_MarkMain
import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_Eq9F4State

/-!
# Paper 4 App. G: `MCPair` for `d ≥ 3`, unconditional

Every input of `mcPair_of_open3` is now a theorem:
`eq4MCPP_holds` (via `modeMCPP_holds`), `stabilityMCPP_of_eq4`, `hSchedMCPP_holds`,
`hStartMonoMCPP_holds`, `hCauchyMCPP_of_mass_ratio`, `hFinishMCPP_holds`,
`cauchyStepMCPP_holds`, `markMCPP_holds` (hence `HCancelMCPP`, `HighMCPP`),
the eq. (9) tests F1–F7 (hence `Eq9MCPP`), and `blockDelMCPP_holds`.
-/

open Polynomial

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP

/-- **`MCPair` for `d ≥ 3`** (PROVED, no open inputs). -/
theorem mcPair_deg3_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ) (u : ℝ) (hu : 0 < u) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MCPair b P γ q u c η :=
  mcPair_d3_of_three b hb d hd γ hγ q u hu (cauchyStepMCPP_holds b hb d hd q u hu)
    (markMCPP_holds b hb d hd q u hu) (eq9F4MCPP_holds b hb d hd q u hu)

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.mcPair_deg3_holds
