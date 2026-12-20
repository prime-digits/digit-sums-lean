import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ6_F1
import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ4_Mark

/-!
# App. G, `d = 2` pairs (IntMCPQ6): state of `Eq9MCPQ`

PROVED (files `IntMCPQ6_Count`, `…_Base`, `…_Easy`, `…_F1`): the per-test bounds
`Eq9BndMCPQ b u q PMCQ9.Fj` for `j = 1, 2, 3, 5, 6` (`eq9F1MCPQ`, `eq9F2MCPQ`, `eq9F3MCPQ`,
`eq9F5MCPQ`, `eq9F6MCPQ`), for `2 ≤ b`, `0 < u`, every `q`.

The only eq. (9) input left is `F4` (the mixed test T3 at a path `ω ≠ 0`).

* **`eq9MCPQ_of_F4 : Eq9BndMCPQ b u q PMCQ9.F4 → Eq9MCPQ b q u`**;
* **`mcPairQ_of_F4`**: `MCPair` for quadratic `P` from `F4` and `BlockDelMCPQ` alone.
-/

open Polynomial

namespace H4P.HL.UR.DC.IntMCPQ

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP

/-- **PROVED**: `Eq9MCPQ` from the single remaining per-test bound `F4` (T3, path `ω ≠ 0`). -/
theorem eq9MCPQ_of_F4 (b : ℕ) (hb : 2 ≤ b) (q : ℕ) (u : ℝ) (hu : 0 < u)
    (f4 : Eq9BndMCPQ b u q PMCQ9.F4) : Eq9MCPQ b q u :=
  eq9MCPQ_of_bnds b hb q u (eq9F1MCPQ b hb q u hu) (eq9F2MCPQ b hb q u hu)
    (eq9F3MCPQ b hb q u hu) f4 (eq9F5MCPQ b hb q u hu) (eq9F6MCPQ b hb q u hu)

/-- **PROVED**: the `d = 2` pair skeleton with open inputs `F4` and `BlockDelMCPQ` only. -/
theorem mcPairQ_of_F4 (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ) (u : ℝ) (hu : 0 < u)
    (f4 : Eq9BndMCPQ b u q PMCQ9.F4) (hbd : BlockDelMCPQ b hb γ 0 q u) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff → MCPair b P γ q u c η :=
  mcPairQ_of_two b hb γ hγ q u hu (eq9MCPQ_of_F4 b hb q u hu f4) hbd

end H4P.HL.UR.DC.IntMCPQ

#print axioms H4P.HL.UR.DC.IntMCPQ.eq9F1MCPQ
#print axioms H4P.HL.UR.DC.IntMCPQ.eq9F2MCPQ
#print axioms H4P.HL.UR.DC.IntMCPQ.eq9F3MCPQ
#print axioms H4P.HL.UR.DC.IntMCPQ.eq9F5MCPQ
#print axioms H4P.HL.UR.DC.IntMCPQ.eq9F6MCPQ
#print axioms H4P.HL.UR.DC.IntMCPQ.eq9MCPQ_of_F4
#print axioms H4P.HL.UR.DC.IntMCPQ.mcPairQ_of_F4
