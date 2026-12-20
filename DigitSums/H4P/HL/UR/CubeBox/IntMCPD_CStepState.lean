import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_State2
import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_CStep

/-!
# Paper 4 App. G: `MCPair`, `d ≥ 3`, state after `CauchyStepMCPP`

`CauchyStepMCPP` is a theorem (`cauchyStepMCPP_holds`). Open inputs left (two): `MarkMCPP` and
the eq. (9) test F4 (`Eq9BndMCPP … PMC9.F4`).
-/

open Polynomial

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP

/-- **`MCPair` for `d ≥ 3`** (PROVED from two open nodes). -/
theorem mcPair_d3_of_cstep (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ) (u : ℝ) (hu : 0 < u)
    (hMk : MarkMCPP b d q u) (f4 : Eq9BndMCPP b d u q PMC9.F4) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MCPair b P γ q u c η :=
  mcPair_d3_of_three b hb d hd γ hγ q u hu (cauchyStepMCPP_holds b hb d hd q u hu) hMk f4

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.mcPair_d3_of_cstep
