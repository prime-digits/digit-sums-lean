import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_HCancel
import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_State

/-!
# App. G, pairs (`d ≥ 3`): `MCPair` state after `HSchedMCPP`, `HFinishMCPP` closed and
`HCancelMCPP` reduced

* **`highMCPP_of_cancel`**: `Eq4MCPP → HCancelMCPP → HighMCPP` (`HSchedMCPP`, `HFinishMCPP` PROVED);
* **`mcPair_d3_state_C`**: `mcPair_d3_state` with the §6 inputs `CauchyStepMCPP`, `MarkMCPP` in
  place of the three §6 nodes.
-/

open Polynomial

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP

theorem highMCPP_of_cancel (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) (D q : ℕ)
    (u : ℝ) (hu : 0 < u) (h4 : Eq4MCPP b d q u) (hNU : HCancelMCPP b d γ q u) :
    HighMCPP b d γ D q u :=
  highMCPP_of_three b hb d hd γ D q u hu h4 (hSchedMCPP_holds b hb d hd q u hu) hNU
    (hFinishMCPP_holds b hb d hd γ q u hu)

/-- **`MCPair` for `d ≥ 3`** (PROVED from the named open nodes): the §6 inputs are now
`CauchyStepMCPP` and `MarkMCPP`. -/
theorem mcPair_d3_state_C (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ) (u : ℝ) (hu : 0 < u)
    (hCS : CauchyStepMCPP b d q u) (hMk : MarkMCPP b d q u)
    (f1 : Eq9BndMCPP b d u q PMC9.F1) (f2 : Eq9BndMCPP b d u q PMC9.F2)
    (f3 : Eq9BndMCPP b d u q PMC9.F3) (f4 : Eq9BndMCPP b d u q PMC9.F4)
    (f5 : Eq9BndMCPP b d u q PMC9.F5) (f6 : Eq9BndMCPP b d u q PMC9.F6)
    (hbd : BlockDelMCPP b hb d γ 0 q u) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MCPair b P γ q u c η :=
  mcPair_d3_state b hb d hd γ hγ q u hu (hSchedMCPP_holds b hb d hd q u hu)
    (hCancelMCPP_of_parts b hb d hd γ q u hCS hMk) (hFinishMCPP_holds b hb d hd γ q u hu)
    f1 f2 f3 f4 f5 f6 hbd

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.highMCPP_of_cancel
#print axioms H4P.HL.UR.DC.IntMCPD.mcPair_d3_state_C
