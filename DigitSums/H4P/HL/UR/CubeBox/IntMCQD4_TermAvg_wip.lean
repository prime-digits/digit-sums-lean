/-!
# WIP (20 Dec, MCQD4 seat): `TermAvgQ b hb γ q` for `q ≥ 1` — what remains (comment only)

PROVED this seat (standard axioms): `F4Q` (`IntMCQD4_F4.eq9F4MCQ_holds`), hence `Eq9MCQ`
(`eq9MCQ_holds`) and `mcSingle_deg2_of_termAvg : TermAvgQ → MCSingle` (d = 2);
`termAvgQ_zero : TermAvgQ b hb γ 0` and `mcSingle_deg2_q0` (`IntMCQD4_TermZero`);
`cfgCube_zero_sq_le`, `cfgCarry_zero_le_of_terminal` (`IntMCQD4_CubeZero`: the `K' = 0` term of
`termCfg` is controlled by `TerminalCfgQ` at `K' = 1`).

OPEN for `q ≥ 1` (nothing below is stated as a theorem):
1. `LabelGowersQ b hb γ q` (`IntMCQD_Term`; route in `IntMCQD_Plan`: generalised von Neumann in
   the shift variable, then digit splitting of dilated directions, then `H4.carry_automaton`).
2. Law-to-grid transfer for the shift parameter: `termCfg(φ)` depends on `φ` only through
   `⌊σ_ι φ⌋` (piecewise constant, pieces of length `≥ 1/|σ_ι| ≥ L^{-ε₀}`), so the `MCQ.lawWQ`-
   average of `termCfg(MCQ.phiQ)` is the grid average `cfgCarry` up to the discrepancy of
   `phiQ / L = frac(P'(m z_0 + ρ_0)/(QU))` at scale `L^{-1-ε₀}` (a degree-1 base event in `z_0`,
   slope `2a₂m²/(QU)`; the INT (3)/(5) machinery as in `eq9F1pMCQd_holds`) plus the grid error
   `O(1/G)`. To be stated and falsified before use.
3. Assembly `TermAvgQ ⟸ TerminalCfgQ (K' ≥ 1) + cfgCarry_zero_le_of_terminal (K' = 0) + (2)`,
   summing over `K' ≤ Kmax` and the `(K'+2)^{2^{K'} 2^q}` carry arrays as in `termCfg_q0_le`.
-/
