# Duet E gate E7, 20 Dec 2026 (parallel rounds 1 and 2)

783 modules (GATE-MODULES.txt). New modules were compiled one at a time against the E6 oleans by the worker
threads (no existing module edited); at the merge every gated olean was checked newer than its source and its
DigitSums imports (2 stale degree-2 modules recompiled in order, rc 0); every tree file equals the compiled
source. scan.py on the merged tree: FILES-WITH-HITS 0. Fresh axioms run on 15 headline theorems
(AXIOMS-E7.lean, axioms-e7.txt): all [propext, Classical.choice, Quot.sound]; thread runs: 205 theorems, all standard.

## Paper 4, App. G (APPG-PLAN.md §4–§4.2, G3-CORNERS.md)
- G2 single d ≥ 3: `H4.IntU.integers_uniform` PROVED (saving before P), `integers_of_uniform` gives back
  `H4.Spec.integers`. Files H4/IntUniform*.lean.
- G2 single d = 2: `H4.IntQU.integers_quadratic_uniform`, `single_quad_uniform_holds` PROVED. Files H4/IntQUniform*.lean.
- G2 pairs d ≥ 3: `H4.IntPU.pairEst_deg3_uniform_of_open3` REDUCED to `Eq9PU`, `BDeletePU`, `BDensityPU`.
- G3: `IntMC.mcSingle_of_claims` (assembly) PROVED from `SamplingMC`, `HighMC`, `LowMC`; the corner family needs
  an enlarged slot set S⁺ (INT's W does not control offset corners), so G4 is a rerun with S⁺, not reuse.
- No saving found anywhere that depends on P beyond its degree.

## Paper 1
- 7.3 (b): `B7TinySplit.spec7_frozen_of_weil_bv_four_nodes`, four smaller nodes (tiny-height via BV twist + rough decay,
  mid-height one frequency, band ℓ¹). Still REDUCED.
- 1.4: `uncondTwoSided_of_char`, node `CharSmoothedStatement`. Still REDUCED.
- 3.1 (iii): `SignedE.signedBoxBound_mob/liou` PROVED from GapLetter.Inputs; `part_iii_of_nodes` with three nodes per
  weight (signed sampler, signed letter reduction, signed descent). Still REDUCED.
- (b1): term-full digital step (`lem_baseDigits_iii_of_cyl`, `digital_savings_explicit`), Step 1 cell count with a
  short-interval Brun–Titchmarsh input, Subcase B one-frequency bound, high-full Step 0. No prop closed.

## H1 maths
H1-MILESTONE-1219.md §5: q-averaging does not beat barrier (ii); outer digits extend to min(1−2θ, 4α₃/5).

## Counts
Unchanged: P1 18/33, P4 14/17.
