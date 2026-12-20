# Duet E gate E8, 20 Dec 2026 (parallel round 3, eight lines)

836 modules (GATE-MODULES.txt). New modules only (no existing module edited); every gated olean checked newer than
its source and its DigitSums imports, every tree file equal to the compiled source. scan.py: FILES-WITH-HITS 0.
Thread axiom runs: 239 theorems, all standard. Fresh run on 17 headline theorems (AXIOMS-E8.lean, axioms-e8.txt):
all [propext, Classical.choice, Quot.sound].

## Paper 4, App. G
- **G2 closed.** `H4.UniformAll.pairEst_uniform_all`: the pair estimate for every degree d ≥ 1 with the saving chosen
  before P (d = 1 `H4.PLU.pair_linear_uniform`; d = 2 `H4.IntPQU.pairEst_quad_uniform`; d ≥ 3 `eq9PU_holds` +
  `pairEst_deg3_uniform_of_eq9`). Single sums: `H4.IntU.integers_uniform` (d ≥ 3), `H4.IntQU.integers_quadratic_uniform`
  and `single_quad_uniform_holds` (d = 2), all E7. No saving depends on P beyond its degree, anywhere.
- G3/G4: `IntMC.mcSingle_of_open` (MCSingle for d ≥ 3, savings before P) from ten open nodes (MassMC, StabilityMC,
  Eq4MC, HSchedMC, HStartMonoMC, HCauchyMC, HCancelMC, HFinishMC, Eq9MC, BlockDelMC); SepOK⁺ proved
  (`claim_separation_plus_exists`); `massMCG_of_eq4`. Correction: the corner polynomials P(mx+ρ) need C_P valid on
  [0, 4bX] (`CPOKM`), see G3-CORNERS §12.
- PLIN-NOTE.md: the d = 1 Fejér `NonResPair` likely follows from the linear machinery (est. 600–1000 lines).

## Paper 1
- 3.1 (iii): signed descent PROVED for every |ν| ≤ 1 (`SigDesc.signedDescent_mob/liou`, weight-generic, checked equal
  to the original at weightDn); signed letter reduction PROVED for μ (`signedLetterReduction_mob`), REDUCED for λ to
  `SignedMinorAPBound weightLiouville`. `SigDesc.part_iii_of_sampler_reduction`: part (iii) now needs only
  `signedSampler μ`, `signedSampler λ` and λ's minor-arc node (plus Inputs and [TZ]).
- (b1): `DivisorMoments.sum_T_div_totient_le` (Σ_{q≤Q} τ_k(q)/φ(q) ≤ (1+log Q)^{2k}), term-full Step 2 Type I down to
  explicit parameter conditions (`typeI_step2_sqrt`), Step 1 cell tail, DFT expansion, Subcase B Cauchy–Schwarz.

## Finding (public tree, not a row)
`H4.pairEst_quad` / `H4.Final.pairEst_all` / `H4.Final.primes` / `H4.Final.gelfond` (DigitSums/H4) depend on
`sorryAx` through `IntPQC_eq9.claimPQ_eq9_mixed_harm`. The P4 rows cite the H4L route (`H4L.Final.*`), which is
sorry-free, and the uniform d = 2 pair port follows the H4L route (`harmQU_holds`).

## Counts
Unchanged: P1 18/33, P4 14/17.
