import DigitSums.H4P.HL.UR.CubeBox.IntMCD_Eq5Main
import DigitSums.H4P.HL.UR.CubeBox.IntMCStabEq9
import DigitSums.H4P.HL.UR.CubeBox.IntMCCauchyFin

/-!
# Duet D (20 Dec): `Eq9MCP` PROVED, and the `MCSingle` (`d ≥ 3`) assembly after it

* `stabilityMCP_holds` (PROVED): `stabilityMCP_of_mode` with `modeMC_holds`.
* `eq9F4MCP_holds` (PROVED): `eq9F4MCP_of` with `StabilityMCP`, `MassMCP`, `Eq5MCP` all proved.
* **`eq9MCP_holds : Eq9MCP b d q`** (PROVED, no hypotheses): mcL/stab's `eq9MCP_of_F4` takes the
  `F4P` bound under any guard `G4` holding in `RegimeUP` form; take for `G4` the body of
  `Eq9BndMCP … MC.F4P` itself (it holds in `RegimeUP` form by `eq9F4MCP_holds`, and the guarded
  statement `G4 → body` is trivial). So the §7 `RegimeUP` rerun (hand-off §1 item 2) is not needed
  separately: `eq9MCP_of_F4` already performs it.
* **`mcSingle_of_openD`** (PROVED): `MCSingle` for `d ≥ 3` (`u₀, c, η` before `P`) from the five
  remaining nodes `HSchedMCP`, `HStartMonoMCP`, `HCauchyMCP`, `HFinishMCP`, `BlockDelMCP`.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMCD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC
open H4 H4.Int H4.IntU

/-- **PROVED**: `StabilityMCP` (no hypotheses). -/
theorem stabilityMCP_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ) :
    StabilityMCP b d q :=
  stabilityMCP_of_mode b hb d hd q (modeMC_holds b hb d hd q)

/-- **PROVED (no hypotheses)**: the mixed test `F4P` on paths `ω ≠ 0` for the corner family,
`RegimeUP` form (`eq9F4MCP_of` with `StabilityMCP`, `MassMCP`, `Eq5MCP` all proved). -/
theorem eq9F4MCP_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ) :
    Eq9BndMCP b d q MC.F4P :=
  eq9F4MCP_of b hb d hd q (stabilityMCP_holds b hb d hd q) (massMCP_holds b hb d hd q)
    (eq5MCP_holds b hb d hd q)

/-- **PROVED (no hypotheses)**: the projection tests (9) for the corner family, `RegimeUP` form. -/
theorem eq9MCP_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ) : Eq9MCP b d q := by
  have h4 := eq9F4MCP_holds b hb d hd q
  unfold Eq9BndMCP at h4
  exact eq9MCP_of_F4 b hb d hd q (stabilityMCP_holds b hb d hd q) (massMCP_holds b hb d hd q) _ h4
    (stP_regimeU_triv fun _ g => g)

/-- **`MCSingle`, `d ≥ 3`, after Duet D** (PROVED): only the §6 nodes `HSchedMCP`,
`HStartMonoMCP`, `HCauchyMCP`, `HFinishMCP` and the §8 node `BlockDelMCP` remain. -/
theorem mcSingle_of_openD (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ)
    (hSch : HSchedMCP b d q) (hSM : HStartMonoMCP b d γ q) (hCa : HCauchyMCP b d γ q)
    (hFi : HFinishMCP b d γ q) (hbd : BlockDelMCP b hb d γ 1 q) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MCSingle b P γ q u₀ c η :=
  mcSingle_of_openC b hb d hd γ hγ q (modeMC_holds b hb d hd q) (stabilityMCP_holds b hb d hd q)
    hSch hSM hCa hFi (eq9MCP_holds b hb d hd q) hbd

end H4P.HL.UR.DC.IntMCD

#print axioms H4P.HL.UR.DC.IntMCD.stabilityMCP_holds
#print axioms H4P.HL.UR.DC.IntMCD.eq9F4MCP_holds
#print axioms H4P.HL.UR.DC.IntMCD.eq9MCP_holds
#print axioms H4P.HL.UR.DC.IntMCD.mcSingle_of_openD
