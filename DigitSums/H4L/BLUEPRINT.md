# H4L blueprint (Q10117, 16 Dec 2026): the frozen H4 proof → Lean

Target: `H4L/Spec.lean` (frozen 17:36, md5 `7673d483416db192234df06580a6fbbe`): `integers` (INT eq. (1), d ≥ 3),
`primes` (PR "Statement", d ≥ 2, f = 1, Λ, 1_P, μ, λ), `gelfond` (residue classes mod m, gcd(m, b−1) = 1, d ≥ 2).

Sources:
- INT = `series/H4/frozen/difference-basis.FROZEN-1a58d1cf.md`;
- PR = `series/H4/frozen/difference-basis-primes.FROZEN-a46f8c5c.md`;
- HP = `notes/exchange/out/martin-pastes/HP-quintic-zero/HP-quintic.tex`. Only two of its tools are used:
  - §"Rectangles and guarded words" (l.362–472);
  - §"Low words and projection" / "Different formal paths" (l.473–600, the moved-draw projection).

The node files are Q8010 / Q8010b's `DigitSums/H4/*.lean`. They are reused as they compile, and none were edited.
The statement stub of each node is the Lean `Prop` it names: the `claim*` definitions in the four skeleton files and
the theorem statements of the leaf files. Q10117 adds only `H4L/PQClose.lean`, `H4L/Main.lean`, and, from the
worker, `H4L/PQMH*.lean`, `H4L/PQMixedHarm.lean` and `H4L/Final.lean`.

Tags: E = elementary, DC = digit / carry, F = Fourier / Weyl, A = analytic assembly. Status as of the Q10117 gate:
DONE means compiled from scratch in the gate with no sorry; OPEN means sorry.

## Layer 0: elementary and digit-carry leaves (all DONE)
| node | source step | Lean | tag |
|---|---|---|---|
| s_b ≡ y mod (b−1); resonant case | INT §1, PR Statement | `H4/SbMod.lean` | DC |
| Haight construction (levels + CRT) | INT §2 ¶1 | `H4/Haight.lean` `haight`, `haight_nat` | E |
| E_k − E_k covers Z/m^k (carries) | INT §2 ¶2 | `H4/DigitDiffCover.lean` | DC |
| \|rE_k\| ≤ (m/10)^k | INT §2 ¶2 | `H4/DigitSumset.lean` | DC |
| two-stage separation (a₀, c₀ independent of k) | INT §2 last ¶ | `H4/Separation.lean` + `claim_separation_exists` | E |
| grid / bands (lengths, merge rule) | INT §2 ¶3 | `claim_bands_exist` (`IntC_claim_bands_exist.lean`) | E |
| Taylor P(z+w) = Σ P_i(z) w^i | INT §5 | `H4/TaylorInt.lean` | E |
| \|sin 4x\| ≤ 4\|sin x\| | INT §4 | `H4/SinComparison.lean` | E |
| geometric sums | INT §3 | `H4/GeomSum.lean` | F |
| finite Fourier inversion | PR Statement | `H4/FiniteFourierCount.lean` | F |
| guarded word: unmarked guard ⇒ digits [l,p) agree | INT §6 ¶3–4 = **HP guarded rectangles** | `H4/GuardedWord.lean` `guarded_word`, `guarded_word_digitsum` | DC |
| carry automaton: cyclic U^k norm of e(γ s_b) ≤ C b^{−c₅L} | INT §8 last ¶ | `H4/CarryAutomaton.lean` | DC |
| Heath-Brown k = 4 identity | PR assembly ¶2 | `H4/HeathBrown4.lean` `heathBrown4` | E |
| Λ = μ*log, λ = μ*1_□ | PR assembly ¶2 | `H4/ArithIdentities.lean` | E |
| divisor bound, square / prime-power tails | PR assembly ¶2 | `H4/DivisorBound.lean`, `H4/PrimeSide.lean` | E |
| bilinear Cauchy | PR assembly ¶1 | `H4/BilinearCauchy.lean` | E |
| dyadic → range | PR Statement | `H4/DyadicToRange.lean` | E |

## Layer 1: Fourier / Weyl (all DONE)
| node | source | Lean |
|---|---|---|
| Weyl differencing | INT §3 ¶3 | `H4/WeylDiff.lean` |
| linear hits ⇒ small multiplier | INT §3 ¶2 | `H4/LinearHits.lean` |
| polynomial hits / cube count | INT §3 ¶2 | `H4/PolyCube.lean`, `H4/PolyArcCount.lean`, `H4/GowersDefs.lean`, `H4/GowersCS.lean` |
| inverse estimate (3) on boxes | INT §3 eq. (3) | `H4/WeylInverse.lean`, `H4/InverseBox.lean` |
| tents: sinc² coefficients, mass, tail | INT §4 | `H4/TentFourier.lean`, `H4/PeriodicTent.lean` |
| tent Lipschitz | INT §5 | `H4/TentLipschitz.lean` |
| second moment (4) core | INT eq. (4) | `H4/SecondMoment.lean`, `H4/GroupedCoefficient.lean` |
| Cauchy + translate back | INT §6 ¶5 | `H4/CauchyTranslate.lean` |
| draw normalizer ≫ ∏δ_α | INT eq. (8) | `H4/DrawNormalizer.lean` |
| moved draw: shift and quadratic coefficient | INT §7 = **HP moved-draw projection** | `H4/MovedDraw.lean` `moved_draw_shift`, `moved_draw_quadratic` |
| interval Fourier expansion | PR linear ¶1 | `H4/IntervalFourier.lean` |

## Layer 2: INT claims (d ≥ 3), the 14-claim skeleton (all DONE)
Architecture: `H4/IntSkeleton.lean` (definitions in INT's order of choices, and `integers_from_claims`). Every claim
is proved in `H4/IntC_claim_*.lean` and spliced into `H4/IntAll.lean`.

The INT steps map to claims as follows:
- §2 → `separation_exists`, `bands_exist`;
- eq. (4) → `eq4`;
- eq. (5) → `eq5`;
- §5 → `mass`, `stability`;
- eq. (6) → `eq6`;
- §6 → `guard`, `cauchy_step`, `sampling`, `high_bands_deleted` (HP guarded rectangles);
- §7 eq. (9) → `eq9` (HP moved draw);
- §8 → `block_deletion`, `terminal_cube`;
- §5/§6 laws → `law_mass`.

Result: `H4.Int.integers_from_claims` ⇒ **`H4L.Main.integers` = `H4L.Spec.integers`, DONE.**

## Layer 3: PR single estimate (DONE)
- d ≥ 3: `H4/IntervalAll.lean`.
  - `glbound_of_shells` covers I ⊆ [N, 2N) by INT applied to P(mx + r).
  - `single_of_bound` and `single_deg3` give the single estimate.
- d = 2: integer quadratics are a second skeleton, `H4/IntQuadSkeleton.lean` + `H4/IntQC_*.lean` (14 claims),
  closed by `H4/QuadChain.lean` (`integers_quadratic`, `single_quad`).
  - μ = .05, B = ⌊.03ν⌋, and the quadratic replacement of (5) is `claimQ_eq5quad`.

## Layer 4: PR pair estimate
- **d ≥ 3: DONE.** `H4/IntPairSkeleton.lean` + `H4/IntPC_*.lean` → `H4/PairBridge.lean` → `pairEst_deg3`
  (`H4/PairChain.lean`).
- **d = 2: one OPEN node.** `H4/IntPairQuadSkeleton.lean` + `H4/IntPQC_*.lean`. Every claim is proved except
  that `claimPQ_eq9` depends on the sub-lemma below.
  - **`claimPQ_eq9_mixed_harm`** (PR "Quadratics", the E_G route; mixed test of (9) at a different formal
    path, harmonics |m| ≤ Y^{.001}, pair law with label weights k²): **OPEN**. Its exact type is
    `H4.IntPQ.MixedHarm` (`H4L/PQClose.lean`).
  - `H4L/PQClose.lean` proves `claimPQ_eq9_of_harm` from it; this is the downstream part of `IntPQC_eq9`,
    re-proved with the sub-lemma as a hypothesis.
  - `H4L/Main.lean` proves `pairEst_quad_of_harm` and `pairEst_ge2_of_harm`.
  - The Q10117 worker's target: `H4L/PQMixedHarm.lean`, theorem `H4L.PQ.mixed_harm : H4.IntPQ.MixedHarm`.
- d = 1 is outside the H4L Spec (the plan states primes for d ≥ 2). For the record, `H4/PairLinear.lean` has 2
  sorries there.

## Layer 5: assembly (DONE modulo Layer 4, d = 2)
- PR arithmetic assembly: `H4/PrimesAssembly.lean`, `H4/PrimesAssemblyD.lean`.
  - `primes_of_single_pair_D` covers all five weights by Vaughan's identity; HeathBrown4 is proved but unused.
  - Then come bilinear Cauchy, divisor bound, tails and partial summation.
- Weyl criterion / Gelfond: `H4/GelfondOfPrimes.lean`, `H4/GelfondLinear.lean`.
  - `gelfond_of_gl` (`H4/IntervalAll.lean`) uses Mathlib's Chebyshev lower bound for π(N).
- `H4L/Main.lean`:
  - `integers`: DONE;
  - `primes_of_harm`, `gelfond_of_harm`: = Spec given `MixedHarm`;
  - `primes_deg3`, `gelfond_deg3`, `gelfond_integers_quad`: DONE unconditionally.
- `H4L/Final.lean`: instantiates `MixedHarm` once it is proved.

## Inputs
None. No `Inputs.*` axiom is used. Mathlib supplies the rest, e.g. the Chebyshev bound `Chebyshev.pi_ge_of_four_le`
(see `INPUTS.md`).
