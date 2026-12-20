import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_Eq9F1
import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_State

/-!
# Duet D3 (20 Dec): `Eq9MCPP`, `d ≥ 3` — state after the corner-family eq. (9) seat

PROVED (this seat, files `IntMCPD_Eq9FCount`, `…FEasy`, `…FPath0`, `…F1`):
`eq9F1MCPP_of_eq4` (T1, every corner, moved draws undone), `eq9F2MCPP_of_eq4` (T2),
`eq9F3MCPP_of_eq4` (T3 at the distinguished corner), `eq9F5MCPP_of_eq4` (path `0`, dilate `2`),
`eq9F6MCPP_of_eq4` (T3c off the line); F7 was proved before (`eq9F7MCPP_of_eq4`).

The only eq. (9) input left is `F4` (the mixed test T3a at a path `ω ≠ 0`, moved draws in a
two-point test; public `eq9_bndF5PU` = `T3path`, single-sum `eq9F4MCP_of`).

* **`eq9MCPP_of_F4 : Eq9BndMCPP … PMC9.F4 → Eq9MCPP b d q u`** (no other input: `Eq4MCPP` is
  `eq4MCPP_holds`);
* **`mcPair_d3_state'`**: `mcPair_d3_state` with F1–F3, F5, F6 discharged.
-/

open Polynomial

namespace H4P.HL.UR.DC.IntMCP

/-- **PROVED**: `Eq9MCPP` from `Eq4MCPP` and the single remaining per-test bound `F4`. -/
theorem eq9MCPP_of_eq4_F4 (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ) (u : ℝ)
    (hu : 0 < u) (h4 : IntMCPD.Eq4MCPP b d q u) (f4 : Eq9BndMCPP b d u q PMC9.F4) :
    Eq9MCPP b d q u :=
  eq9MCPP_of_eq4_bnds b hb d hd q u hu h4 (eq9F1MCPP_of_eq4 b hb d hd q u hu h4)
    (eq9F2MCPP_of_eq4 b hb d hd q u hu h4) (eq9F3MCPP_of_eq4 b hb d hd q u hu h4) f4
    (eq9F5MCPP_of_eq4 b hb d hd q u hu h4) (eq9F6MCPP_of_eq4 b hb d hd q u hu h4)

/-- **PROVED**: `Eq9MCPP` from the single remaining per-test bound `F4` (T3a, path `ω ≠ 0`). -/
theorem eq9MCPP_of_F4 (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ) (u : ℝ)
    (hu : 0 < u) (f4 : Eq9BndMCPP b d u q PMC9.F4) : Eq9MCPP b d q u :=
  eq9MCPP_of_eq4_F4 b hb d hd q u hu (IntMCPD.eq4MCPP_holds b hb d hd q u hu) f4

end H4P.HL.UR.DC.IntMCP

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP

/-- **`MCPair` for `d ≥ 3`, state after this seat** (PROVED from the named open nodes): of the
eq. (9) per-test bounds only `F4` remains. -/
theorem mcPair_d3_state' (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ) (u : ℝ) (hu : 0 < u)
    (hSU : HSchedMCPP b d q u) (hNU : HCancelMCPP b d γ q u) (hFU : HFinishMCPP b d γ q u)
    (f4 : Eq9BndMCPP b d u q PMC9.F4) (hbd : BlockDelMCPP b hb d γ 0 q u) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MCPair b P γ q u c η := by
  have h4 := eq4MCPP_holds b hb d hd q u hu
  exact mcPair_d3_state b hb d hd γ hγ q u hu hSU hNU hFU
    (eq9F1MCPP_of_eq4 b hb d hd q u hu h4) (eq9F2MCPP_of_eq4 b hb d hd q u hu h4)
    (eq9F3MCPP_of_eq4 b hb d hd q u hu h4) f4 (eq9F5MCPP_of_eq4 b hb d hd q u hu h4)
    (eq9F6MCPP_of_eq4 b hb d hd q u hu h4) hbd

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCP.eq9F1MCPP_of_eq4
#print axioms H4P.HL.UR.DC.IntMCP.eq9F2MCPP_of_eq4
#print axioms H4P.HL.UR.DC.IntMCP.eq9F3MCPP_of_eq4
#print axioms H4P.HL.UR.DC.IntMCP.eq9F5MCPP_of_eq4
#print axioms H4P.HL.UR.DC.IntMCP.eq9F6MCPP_of_eq4
#print axioms H4P.HL.UR.DC.IntMCP.eq9MCPP_of_eq4_F4
#print axioms H4P.HL.UR.DC.IntMCP.eq9MCPP_of_F4
#print axioms H4P.HL.UR.DC.IntMCPD.mcPair_d3_state'
