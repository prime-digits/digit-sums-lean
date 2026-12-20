# Duet E gate E10, 20 Dec 2026 (parallel round 5, nine lines)

928 modules (GATE-MODULES.txt; 44 new). Olean freshness checked for all 928 (olean newer than source and its DigitSums
imports, tree copy equal to source); scan.py FILES-WITH-HITS 0; thread axiom files (colliou, mode, stab, csg, f4p, nr1b,
mcq, mcp, b1blk) all [propext, Classical.choice, Quot.sound]. Integration check: all 191 modules added by Duet E since E5
import together (AXIOMS-E10.lean), rc 0; fresh axioms on 22 headline theorems (axioms-e10.txt): all standard.

## Paper 1, 3.1 (iii): PROVED-FROM-LIT
`SignedE.part_iii_final : GapLetter.Inputs → SignedLetter.TaoZiegler12_ICG_F2 → ThmMainV43.part_iii`, no other
hypotheses. Last node `SignedE.collected_liou : SignedCollected weightLiouville` (λ = Σ_d μ(·/d²); tail d > 2^W₀
trivial; per d, mob_triangle with reindexed rows into the proved Type I/II moment engines; no τ₃ moments).
`part_iii_of_liou_nodes` / `part_iii_of_nodes` are superseded.

## Paper 4, corner family, single sums d ≥ 3 (G3–G5)
- PROVED unconditionally: `modeMC_holds`, `eq4MCP_holds`, `massMCP_holds`, `stabilityMCP_of_mode` (so StabilityMCP),
  `cauchyStepMCP_holds`, `guardMCP_of_parts`, `hCancelMCP_of_mass_stab`.
- `F4P` (mixed-path test) PROVED from one new node `Eq5MCP` (INT (5) under the S⁺ weight): `eq9F4MCP_of`.
- `Eq9MCP` rerun over RegimeUP (`eq9MCP_of_F4`); the unguarded StabilityMC is not reachable on the RegimeU route.
- Left for MCSingle d ≥ 3: `Eq5MCP`; RegimeUP rerun of mcL's §7 chain; RegimeUP forms of HSched/HStartMono/HCauchy/
  HFinish/BlockDel (unguarded forms proved at E9).

## Paper 4, d = 1: closed
`NR1.nonResPair_linear` PROVED; `pureDigitCube_of_high : PureDigitCubeRestMCHigh → … → PureDigitCubeInput`, so the
cube input rests only on the d ≥ 2 corner family.

## Paper 4, d = 2 and pairs: new finding
At d = 2 the same-path offset test is a constant and fails for every sample (single sums), and for pairs when u is
small. The single-sum skeleton excludes the identity line (`MCQ.pass9Q`) and needs a new terminal argument
(`TerminalCfgQ`, a carry automaton on label configurations; G3-CORNERS §17). Pairs d ≥ 3: `mcPair_of_open'` from five
closed nodes, non-resonance not needed (§18). d = 2 pairs need the new argument too.

## Paper 1 (b1)
Term-full Step 2 Type I for every twisted end-block cylinder and both Vaughan Type I pieces, under scalar conditions only
(`typeI_step2_endblock`, `…_vaughan2`); Gauss-sum expansion of primitive characters proved (`TermFullGauss`). Left:
wiring into the denominator sum R(w), then Steps 1, 3, 4.

## Counts
P1 19/33 (3.1 (iii) added), P4 14/17.
