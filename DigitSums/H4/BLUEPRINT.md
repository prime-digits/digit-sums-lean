# H4 blueprint (Q8010) — dependency DAG of Lean nodes

Sources: INT = `series/H4/frozen/difference-basis.FROZEN-1a58d1cf.md`,
PR = `series/H4/frozen/difference-basis-primes.FROZEN-a46f8c5c.md`,
HP = `notes/exchange/out/martin-pastes/HP-quintic-zero/HP-quintic.tex` (tools only: guarded rectangles, moved-draw projection).
Spec: `DigitSums/H4/Spec.lean` (frozen, md5 in the Q8010 REPORT). Each node lives in `DigitSums/H4/<Node>.lean`, namespace `H4`.
Compile: `cd lean/DigitSums && DigitSums/H4/h4check.sh <Node>` (jobrun-wrapped; oleans go to the Q8010 output folder).

Format: `Node | source | statement | deps | tag`. Tags: E = elementary, DC = digit-carry, F = Fourier/exponential-sum, A = analytic, AR = arithmetic.
Wave W1/W2 = scheduled in the overnight run; `—` = not yet scheduled (OPEN).

## 0. Foundations
- SbMod | INT §1, PR Statement | `(digits b y).sum ≡ y [MOD b-1]`; resonant case `(b-1)γ∈ℤ ⇒ e(γ s_b(n)) = e(γ n)` | — | DC | W1
- GeomSum | INT §3 | `‖Σ_{n∈[a,a+N)} e(αn)‖ ≤ N` and `≤ 1/(2‖α‖)` | — | F | W1
- FiniteFourierCount | PR Statement (inversion) | `1[s≡r (m)] = m⁻¹ Σ_{j<m} e(j(s-r)/m)` | — | F | W1
- ErdosTuran | INT §6–7 | existing `DigitSums/ErdosTuran.lean` (sorry-free, reused) | — | F | existing
- GowersCube | INT §3, §8 | existing `DigitSums/D12Gowers.lean` (cube/cyclic transfer) | — | F | existing

## 1. INT §2 — difference sets and grid
- Haight | INT §2 ¶1 | `∀ d ≥ 1, ∃ m ≥ 1, E ⊆ ZMod m, 0 ∈ E, E - E = univ, 10·d·|dE| < m` (Haight construction, levels + CRT) | — | E | W1 (hard, Opus)
- DigitDiffCover | INT §2 ¶2 | `E-E = ZMod m ⇒ E_k - E_k` covers every residue mod `m^k` (carries solved digitwise) | — | DC | W1
- DigitSumset | INT §2 ¶2 | `0∈E, r ≤ d ⇒ |rE_k| ≤ (d·|dE mod m|)^k` | — | DC | W1
- Truncation | INT §2 ¶2 | `m^{-k}rE_k` within `d m^{-l}` of `m^{-l}rE_l` (truncate top l digits) | DigitSumset | E | —
- GridRep | INT §2 ¶3 | every grid endpoint `p = 2λ(l+e-e')`, `l` in a bounded range | DigitDiffCover | E | —
- Bands | INT §2 ¶3 | rounding/merge: band lengths in `[Δν/4, 3Δν]`, bottom within `4Δν` of assigned endpoint | GridRep | E | —
- SlotCount | INT §2 eq.(2) | normalized `D/ν ∈ 2λl - r a0 - .9j - λ m^{-k} rE_k`; `#(r,j,D) = O_d((m/10)^k)` | DigitSumset | E | —
- TwoStageSeparation | INT §2 last ¶ | `∃ a0, c0>0` independent of k: `dist(D/ν, {0, d-r-j+rμ}) ≥ c0` | Truncation, SlotCount | E | —

## 2. INT §3 — elementary inverse estimate (3)
- WeylDiff | INT §3 ¶3 | van der Corput / Weyl differencing inequality | — | F | W1
- LinearHits | INT §3 ¶2 | density-`1/T` hits `‖nα‖≤E` on `[1,L]` ⇒ `∃ v ≪ T, ‖vα‖ ≪ T²E/L` | GeomSum | F | —
- ProductHits | INT §3 ¶2 | several variables by rich fibres + pigeonhole | LinearHits | E | —
- PolyHits | INT §3 ¶2 | degree-h hits ⇒ multipliers for all coefficients (cube count, lifting, descent) | ProductHits, GowersCube | F | —
- InverseEstimate | INT §3 eq.(3) | box mean `> 1/T` ⇒ `‖qc‖ ≤ T^C ∏ L_i^{-v_i}`, `q ≤ T^C`, every monomial | WeylDiff, GeomSum, PolyHits | F | —

## 3. INT §4 — joint law
- SinComparison | INT §4 | `|sin 4x| ≤ 4|sin x|` (gives `Z⁺ ≤ Z`) | — | E | W1
- TentFourier | INT §4 | periodic tent `K_σ`: Fourier coefficients `≥ 0` (sinc²), absolute mass `= K_σ(0)`, tail `O(σ⁻²n⁻²)` | — | F | —
- ProductMass | INT §4 | `W = ∏ K_σ(φ)` has nonnegative coefficients, mass `X^β` | TentFourier | F | —
- ModeCoefficient | INT §4 | nonconstant mode ⇒ coefficient of `M^r x^s` = nonzero integer × grouped coefficient, size in `[X^{-s-rμ+c0}, X^{-c0+ζ}]` | TwoStageSeparation | A | —
- SecondMoment | INT eq.(4) | `E_x|E_M W - Z|² ≪ X^{-c1}` (and for `W⁺`, `Z⁺ ≤ Z`) | ProductMass, ModeCoefficient, InverseEstimate, SinComparison | A | —
- ExtraTest | INT eq.(5) | `E (W/Z) e(v q_h² P'_2(x)/b^B) ≪ X^{-c1}` | SecondMoment | A | —

## 4. INT §5 — stability, affine bands
- TaylorInt | INT §5 | `P(z+w) = Σ_i P_i(z) w^i`, `P_i = P^{(i)}/i! ∈ ℤ[x]` | — | E | W1
- TentLipschitz | INT §5 | `|W(x+S)-W(x)| ≪ X^{-8Δ} W⁺` | TaylorInt, TentFourier | A | —
- Stability | INT §5 | translation by `S` changes the joint measure by `O(X^{-c2})` in TV | TentLipschitz, SecondMoment | A | —
- BandAffine | INT eq.(6) | `P(z+q_h u_h) ≡ P(z)+q_h P'(z)u_h + O(b^{p_h}X^{-15Δ}) (mod b^{p_h})` | TaylorInt | A | —

## 5. INT §6 — deleting high bands (HP tool 1: guarded rectangles)
- GuardedWord | INT §6 ¶3–4, HP guarded rectangles | unmarked guard + small change mod `b^p` ⇒ word digits `[l,p)` agree (exact digit lemma) | — | DC | W1
- SamplingModel | INT §6 ¶2 | sum (1) = model average up to power error | Stability | A | —
- GuardArc | INT §6 ¶3 | marked fraction `‖P(n)/b^l‖ ≤ X^{-c4}` saves a power | InverseEstimate, ErdosTuran, Stability | A | —
- DrawLaw | INT eq.(8) | tent draw law: normalizer `≫ ∏δ_α ≥ G^{-c3/4}`, expansion of mass one | TentFourier | F | —
- CauchyStep | INT §6 ¶5–6 | one differencing step (Cauchy, translate back, cost `G_h/R_h`) | DrawLaw, BandAffine, GuardedWord | A | —
- GuardAtPaths | INT §6 ¶6 | guard estimate at every path, no reciprocal normalizer | CauchyStep, GuardArc | A | —
- HighBandsDeleted | INT §6 end | absolute mean^power ≤ terminal-corner y means + power errors | CauchyStep, GuardAtPaths | A | —

## 6. INT §7 — projection (HP tool 2: moved-draw projection)
- AffineLowWord | INT §7 ¶1 | `P(z+Qy) ≡ P(z) + Q y P'(z) (mod Q²)` | TaylorInt | E | W1
- SingleTests | INT eq.(9) | single and same-corner tests off power-small mass | InverseEstimate, ErdosTuran, Stability | A | —
- MovedDraw | INT §7 ¶4, HP moved-draw projection | move `u_h` by signed draw `t`; quadratic coefficient `b'l q_h² P'_2(z0)/b^B`; exceptional probability bound | ExtraTest, DrawLaw, Stability | A | —
- MixedTests | INT eq.(9) | mixed tests for different formal paths | MovedDraw, ErdosTuran | A | —

## 7. INT §8 — finishing the low word
- FloorDigits | INT §8 ¶1 | floors of the affine arguments are exact for the digits in question | AffineLowWord | DC | —
- BlockDeletion | INT §8 ¶1–3 | restricted draws delete every block but the retained one | MixedTests, GeomSum, FejerApprox | A | —
- FejerApprox | INT §8 ¶2 | arc ramps + Fejér kernel approximation `O(L^{-84} log L)` | TentFourier | F | —
- CarryArrays | INT §8 ¶3 | boundedly many vertex-carry arrays; direction density `O(L^{K'ρ})` | — | DC | —
- CarryAutomaton | INT §8 ¶4 | cyclic `U^{k}` norm of `e(γ s_b(v))` on `[0,b^L)` is `≤ C b^{-c5 L}` (transfer matrix, strictly substochastic power) | — | DC | —
- Integers | INT §1 eq.(1) | `H4.Spec.integers` | all of §§1–7 | A | —

## 8. PR — primes and low degrees
- SingleSmallK | PR "required average" | single sums `P(kx)`, `k ≤ X^u` | Integers-machinery (all INT nodes, relabelled) | A | —
- PairEstimate | PR "Grid and joint weight" | mean over `k1,k2` of the pair sum saves a power | INT machinery, ModeCoefficient (5 vars) | A | —
- QuadraticDraw | PR "Quadratics" | replacement of (5),(7) for `d = 2` | DrawLaw, InverseEstimate | A | —
- LinearSingle | PR "Linear polynomials" ¶1 | `d=1` single case via cyclic Gowers norm of digits | CarryAutomaton, GowersCube | F | —
- LinearPair | PR "Linear polynomials" ¶2 | `d=1` pair case (runs, guards, good pairs) | ErdosTuran, BlockDeletion | A | —
- BilinearCauchy | PR "Arithmetic assembly" ¶1 | `‖Σ_k Σ_x α_k β_x F_k(x)‖² ≤ ‖β‖² Σ_{k1,k2} |α_{k1}||α_{k2}| ‖Σ_x F_{k1}(x) conj F_{k2}(x)‖` | — | E | W1
- HeathBrown4 | PR "Arithmetic assembly" ¶2 | `μ(n) = (M0 * Σ_{j<4} (δ - M0*ζ)^j)(n)` for `n < (U+1)^4` | — | AR | W1
- ArithIdentities | PR "Arithmetic assembly" ¶2 | `Λ = μ * log`, `λ = μ * 1_squares` | — | AR | W1
- SquareTail | PR ¶2 | discarding `v² > N^{u/10}` costs `O(N^{1-u/10})` | — | E | —
- PrimePowerRemoval | PR ¶2 | `Σ_{p^k ≤ 2N, k≥2} log p = O(√N log² N)` | — | E | —
- DyadicAssembly | PR ¶2 | dyadic splits into single/pair ranges | SingleSmallK, PairEstimate, BilinearCauchy, HeathBrown4 | A | —
- Primes | PR Statement | `H4.Spec.primes` | DyadicAssembly, ArithIdentities, SquareTail, PrimePowerRemoval, LinearSingle, LinearPair, QuadraticDraw | A | —

## 9. Gelfond (Spec item 3)
- DyadicToRange | PR Statement | `[N,2N)`-interval power bound for `‖f‖ ≤ 1` ⇒ `‖Σ_{n<N} f(n)‖ ≤ C' (N+1)^{1-c'}` | — | E | W1
- GelfondOfPrimes | PR Statement | `Spec.primes` statement for `w = one, primeInd` ⇒ `Spec.gelfond` statement (Weyl criterion via FiniteFourierCount, SbMod resonance excluded by `gcd(m,b-1)=1`, PNT from Mathlib `Nat.isEquivalent_primeCounting`) | FiniteFourierCount, DyadicToRange | F | W2
- Main | — | `Main.lean`: `gelfond` from `primes`-hypotheses; `#print axioms` | GelfondOfPrimes | — | W2

DAG size: 66 nodes (2 existing, reused).

## Execution status (Q8010, 16 Dec 2026 06:20) — see notes/exchange/out/claude/Q8010/REPORT.md
All W1/W2 nodes above that were scheduled are DONE, except:
- the false-as-stated `partial_summation_primes`, replaced by `partial_summation_primes_of_le`;
- `SingleEst`, replaced by the per-D `SingleEstD`.
The INT nodes marked `—` were not built one by one. They were covered by `IntSkeleton.lean` (faithful definitions plus 14
claims) and the claim files `IntC_*.lean`, all spliced into `IntAll.lean`.
Remaining sorries in the chain:
- `IntC_claim_block_deletion.lean`: `claim_block_deletion_restricted_inputs`;
- `PairLinear.lean`: `H4.PL.low_gowers`.
Added nodes: InverseBox, PolyArcCount, GowersDefs/GowersCS, PolyCube, IntervalFourier, LinearDigit,
GelfondLinear, SingleLinear, PairLinear, PrimesAssembly(D), DivisorBound, PeriodicTent, TentLipschitz,
SecondMoment, CauchyTranslate, MovedDraw, DrawNormalizer.
