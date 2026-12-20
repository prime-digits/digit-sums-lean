import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_Eq9FMain
import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_BlockDel_State
import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_HCancelMain

/-!
# Paper 4 App. G: `MCPair`, `d ≥ 3`, combined state

PROVED: `ModeMCPP`, `Eq4MCPP`, `StabilityMCPP`, `MassMCPP`; `BlockDelMCPP`; in §6
`HSchedMCPP`, `HStartMonoMCPP`, `HCauchyMCPP`, `HFinishMCPP`; in eq. (9) the tests F1, F2, F3,
F5, F6, F7.

Open inputs left (three): `CauchyStepMCPP` and `MarkMCPP` (which give `HCancelMCPP`), and the
eq. (9) test F4 (`Eq9BndMCPP … PMC9.F4`).
-/

open Polynomial

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP

/-- **`MCPair` for `d ≥ 3`** (PROVED from three open nodes). -/
theorem mcPair_d3_of_three (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ) (u : ℝ) (hu : 0 < u)
    (hCS : CauchyStepMCPP b d q u) (hMk : MarkMCPP b d q u)
    (f4 : Eq9BndMCPP b d u q PMC9.F4) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MCPair b P γ q u c η :=
  mcPair_of_open4_holds b hb d hd γ hγ q u hu
    (stabilityMCPP_of_eq4 b hb d hd q u hu (eq4MCPP_holds b hb d hd q u hu))
    (highMCPP_of_cancel b hb d hd γ 0 q u hu (eq4MCPP_holds b hb d hd q u hu)
      (hCancelMCPP_of_parts b hb d hd γ q u hCS hMk))
    (eq9MCPP_of_F4 b hb d hd q u hu f4)
    (blockDelMCPP_holds b hb d hd γ 0 q u hu)

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.mcPair_d3_of_three
