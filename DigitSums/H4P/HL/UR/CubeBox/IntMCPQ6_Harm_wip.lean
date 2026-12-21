import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ6_Slope

/-!
# WIP (no statements proved here): route to `MixedHarmMCPQ b q u` (`IntMCPQ6_F4Red`)

`MixedHarmMCPQ` is the ONLY open eq. (9) input of the `d = 2` pairs
(`eq9MCPQ_of_harm`, `mcPairQ_of_harm`). Planned port, combining the `d ≥ 3` pair-family route
(`IntMCPD_Eq9F4Mixed`: generic move with label polynomials) and the `d = 2` single-family route
(`IntMCQD4_Move/Dlaw/Harm`: geometric draw means + `eq5quad`):

1. Move: the public generic pair move `claimPQ_eq9_move_fixedG` / `claimPQ_eq9_mphG … P1 P2 Bx`
   (`H4/IntPQC_eq9.lean`) with `P1 = (PMC.labC pc ρ k₁ (lab0 q)).P`,
   `P2 = (PMC.labC pc ρ k_i ι).P`, `Bx = Q2.B pc`, step draw laws `labC (k_{i_j}, ι_j)`
   (as `PMC9.move` does at `d ≥ 3`).
2. Moved slope: `PMCQ9.aPP_path` (PROVED, `IntMCPQ6_Slope`): the moved part of the phase has the
   offset-free slope `2 a k_i²`, so each moved step is a geometric sum in `t − t'` with ratio
   `e(k n 2 a k_i² q_h /V)`, exactly as in the public pair `H4L.PQMH_Move`.
3. Draw laws: a pair-label analogue of `dlawUnifMCQd_holds` (labels `P(k(· + ρ_ι))`, two dilates,
   `|ρ| ≤ X^η`): `ℓ¹` distance of `labC` draw laws from uniform is power-small.
4. Average over `(k₁, k₂, x, M)`: the family `(k₁, k₂, x, M)` law is the public `Q2.jw`
   (`jwPPQ_eq_jw`), so the public `eq5quadPQU_holds` applies with `v = −m n k_i² (t − t')`.
5. Assembly: as `harmQU_holds` (saving `min(θ_Y/8, c₁/2, 1/2000)`) plus the dlaw error.
-/
