# H1 credited core: Lean blueprint (run Q8148, 16 Dec 2026)

Spec: `DigitSums/H1/Spec.lean` (frozen, md5 abc1fcb0cdbe47d752f639877ab4c9d0).
Shared definitions: `DigitSums/H1/Defs.lean` (`ramanujan`). Assembly/audit: `DigitSums/H1/Main.lean`.
Node theorems live in namespace `DigitSums.H1`, one file per node: `DigitSums/H1/<Node>.lean`.
Frozen node statements: `notes/exchange/out/claude/Q8148/worker/NODES.md`.

Tags: **E** elementary, **DC** digit-carry, **F** Fourier / exponential sum, **A** analytic.
Status: **DONE** (compiled, no sorry, axioms = propext/Classical.choice/Quot.sound) or **OPEN**.

Sources: `H1` = series/H1/frozen/H1.FROZEN-bcc442b3.tex; `P1v2` = series/H1/frozen/Paper1-v2.FROZEN-f6687458.tex;
`SD` = signed-density.FROZEN-0650c558.md; `MR` = mobius-row-criterion.FROZEN-fb74849c.md;
`FD` = four-denominators.FROZEN-3370efe3.md; `DA` = divisor-ambiguity.FROZEN-afe99a4d.md;
`SM` = signed-modulus.FROZEN-6925a1a3.md; `PF` = primitive-fibres.FROZEN-8c0f40ab.md.

Format: `name | source | statement | deps | tag | status`.

## Spec 5: reduction to criterion (M) (`prop:M`, P1v2 sec:assembly; MR; SD)

- HeightReduced | P1v2 l.1966 | reduced h/s: h_N(h/s) ≥ min(s, N/s) | – | E | DONE
- VaughanMu | P1v2 proof of prop:M | n ≤ 2N: μ = 2M − M*M*1 | – | E | DONE
- VaughanLambda | same | n ≤ 2N: Λ = M*log + J − M*J*1 | – | E | DONE
- LiouvilleSquares | same | λ = μ * 1_□ | – | E | DONE
- CrtPair | SD (2) | x | w+l, x' | w solvable ⇔ (x,x') | l; one class mod [x,x'] | – | E | DONE
- GcdLcm | SD (2) | (w − w0, [x,x']) = [(w+l,x), (w,x')] | – | E | DONE
- GcdOfGcds | SD (2) | ((w+l,x),(w,x')) = (w,(x,x')) when (x,x') | l | – | E | DONE
- RamanujanFormula | SD (2) | c_r(n) = Σ_{d|(r,n)} d μ(r/d) | Defs | F | DONE
- RamanujanTotient | SD; H1 Step 2 | |c_r(n)| ≤ φ(r) | Defs | F | DONE
- RamanujanSigma | SD (2) | |c_r(n)| ≤ σ((n,r)) | RamanujanFormula | F | DONE
- ProgressionProjection | SD (2) | projection of 1_{w≡w0 (m)} onto denominators ≥ T = (1/m)Σ_{r|m,r≥T} c_r(w−w0) | Defs | F | DONE
- ProjectionAbs | SD (2) | |(1/m)Σ_{r|m,r≥T} c_r(n)| ≤ τ(m)σ((n,m))/m | RamanujanSigma | F | DONE
- PlExpansion | SD (2), (M) | P_l(w) = Σ_{x,x'∼A} μ(x)μ(x') proj(1_{x|w+l, x'|w}) | Spec | F | DONE
- PlBound | SD (2) exact form | |P_l(w)| ≤ Σ_{x,x'∼A,(x,x')|l} τ([x,x'])σ([(w+l,x),(w,x')])/[x,x'] | CrtPair, GcdLcm, ProgressionProjection, ProjectionAbs, PlExpansion | F | DONE
- P2Subpower | SD (2) = P1v2 (P2) | |P_l(w)| ≤ C_ε X^ε (w, w+l ≥ 1, |l|, w, A ≤ X, l ≠ 0) | PlBound, GcdOfGcds (+ own divisor bound) | A | DONE
- RepeatedDirections | SD, MR | fixed (i,h): O(X^ε QW); families i ∈ {0,±h}: O(X^ε W²) | P2Subpower | A | DONE
- HighGcdPairs | MR | #{(i,h) ∈ [−K,K]², ih ≠ 0, gcd ≥ G} ≤ 8K²/G | – | E | DONE
- ProgressionSplit | P1v2 proof of thm:interior | unit class mod q splits mod pq: ≤ 1 nonunit, none if p | q | – | E | DONE
- PrimesInRange | same (PNT use; Chebyshev suffices) | #{p ∈ (L,4L]} ≥ L/(4 log L), L ≥ 10^8 | Mathlib Chebyshev | A | DONE
- LowerBlockAveraging | same | lower blocks Q' ≤ N^θ reduce to Q = N^z, 2N^z with O(log N) loss | ProgressionSplit, PrimesInRange | A | OPEN
- GridOrthogonality | SD, P1v2 | complete grid square = Msum + repeated directions | Spec | F/A | OPEN
- RecurrenceLinear | P1v2 lem:rec (j=1) | ‖kβ‖ ≪ T²E/X, k ≪ T | – | A | DONE
- RecurrenceQuadratic | P1v2 lem:rec (j=2) | ‖kβ‖ ≪ T¹²E/X², k ≪ T⁶ (proved with T¹⁰, T⁵) | RecurrenceLinear | A | DONE
- JointRecurrence | P1v2 lem:joint | k ≤ T¹⁶⁰, ‖kβ‖ ≤ T¹⁶⁰E/(HD²R²) (proved with T¹¹⁹, T¹²⁶) | RecurrenceLinear, RecurrenceQuadratic | A | DONE
- DiophantineMean | P1v2 sec:height l.1970 | Σ_{j≤Y} min(1,(J‖jξ‖)^{-1}) ≪ N^{-c}Y (J,Y ≥ N^η, JY ≥ N, height ≥ N^σ) | RecurrenceLinear | A | DONE
- TwoFactorMean | P1v2 sec:height ll.1972-1978 | Σ_{q∼Q}Σ_{h≤U/Q} min(1,(V‖q²hξ‖/Q)^{-1}) ≪ N^{-c}U | RecurrenceLinear, RecurrenceQuadratic, DiophantineMean | A | DONE
- FreeFactor | P1v2 sec:height l.1970 | free factor V ≥ QN^η: Σ_q max_{a,I} |Σ α_u e(ξuv)| ≪ N^{1−c} (1-bounded α) | DiophantineMean, P2Subpower, Step4Bound | A | DONE
- TwoLongFactors | P1v2 sec:height ll.1972-1978 | U,V ≥ QN^η: Σ_q max_{a,I} |Σ α_u β_v e(ξuv)| ≪ N^{1−c} (1-bounded α, β) | TwoFactorMean, FreeFactor, Step4Bound | A | DONE
- SubpowerCoefficients | P1v2 | FreeFactor / TwoLongFactors with subpower (not 1-bounded) coefficients and a log weight | FreeFactor, TwoLongFactors | A | OPEN (rescaling + partial summation)
- PropBoth | P1v2 prop:both | transition at the modulus length (B1) | JointRecurrence, … | A | OPEN
- FourDenomVariance | FD sec 1-2 | small-denominator removal, cost N^{o(1)}W²K/D0 | DA sec 2 | A | OPEN
- ThmInterior | P1v2 thm:interior | Spec.interiorAt θ for θ < 4/9 | FreeFactor, TwoLongFactors, PropBoth, Vaughan*, LowerBlockAveraging | A | OPEN
- ReductionAssembly | P1v2 proof of prop:M | Spec.reductionM | all above + ThmQuarter | A | OPEN

## Spec 4: ternary triples (`thm:quarter`, P1v2 sec:quarter; DA, SM, FD, PF)

- DenomDifference | FD sec 2 | den(β−α) | [den α, den β]; difference map ≤ (a,b) preimages | – | E | DONE
- TotientOverN | SD | φ(d)/d = Σ_{k|d} μ(k)/k | – | E | DONE
- FourierMass | SD (1) | |Σ_{d∼A} c_d(m)/d| ≪ X^ε; Σ_{d∼A} φ(d)/d ≫ A (so |μ̂(m)| ≪ A^{-1}N^{o(1)}) | RamanujanSigma, TotientOverN, P2Subpower | A | DONE
- FlatCount | SD (1) | four-sample Farey count, main term + error (N^{o(1)}(WQ/A⁴ + Q/A²)) | FourierMass | A | OPEN
- IntervalRounding | FD sec 1 | interval rounding; second moment of selected progressions O(N^{1+o(1)}) | CrtPair | A | OPEN
- FiniteFourierSeparation | FD sec 1 | separate q,z-dependent intervals at log cost | – | F | OPEN
- CauchyShifted | FD sec 1, DA sec 1 | Cauchy over q,z → shifted correlations of g(w) = ψ Σ_{x|w} v_x | – | A | OPEN
- SmallDenominators | DA sec 2 | d ≤ D0 = CN^{-ρ} (uses lem:rec / lem:joint) | JointRecurrence | A | OPEN
- LargeDenominators | DA sec 3 | d > D0 via Parseval on inverse residues | – | A | OPEN
- SignedModulusVariance | SM | V ≪ N^{ω+o(1)}W² (Poisson in q) | – | A | OPEN
- FourDivisorCount | FD sec 3 | weighted four-divisor count | DenomDifference | A | OPEN
- PrimitiveFibres | PF | short-factor bilinear test | – | A | OPEN
- ThmQuarter | P1v2 thm:quarter | Spec.ternary | all Spec-4 nodes | A | OPEN

## Spec 2: all-plain bilinear Type II (`thm:all-plain-bilinear-half`, H1 ll.3086-3141)

- PerronSeparation | Step 1 | half-integer Perron at T = x² | – | A | OPEN
- CoprimeIndicator | Step 2 | 1_{(n,q)=1} = q^{-1}Σ_{k<q} c_q(k)e(kn/q) | Defs | F | DONE
- AdditiveOrthogonality | Step 2 | exact identity for Δ_{α*β}(q,a; e(θ·)) as Σ_{k=1}^{q-1} | CoprimeIndicator | F | DONE
- HolderTwo | Step 2 | |e(−ka/q) − c_q(k)/φ(q)| ≤ 2 | RamanujanTotient | F | DONE
- FejerMajorant | Step 3 | 1_{(M,2M]}(m) ≤ 2(1 − |m−m0|/K)_+ | – | E | DONE
- FejerDuality | Step 3 | Cauchy–Schwarz with the Fejér tent | FejerMajorant | A | OPEN
- GcdMul | Step 4 | (gq,k) ≤ (g,k)(q,k) | – | E | DONE
- GcdSum | Step 4 | Σ_{Y<q≤2Y}(q,k) ≤ 4Yτ(k) | – | E | DONE
- RamanujanGcd | Step 4 | |c_r(k)| ≤ (r,k) | RamanujanFormula | F | DONE
- Step4Bound | Step 4 display | Möbius–Ramanujan–geometric bound for Σ_p e(kph/s) Σ_{(q',p)=1} c_{q'}(k) | RamanujanGcd, GcdMul, GcdSum | F | DONE
- Sawtooth4 | lem:sawtooth-4th | Σ_{r<s0} min(A, 1/(2‖rh0/s0‖))⁴ ≤ 4A³s0 | – | E | DONE
- GSeries | lem:g-series | Σ_g g^{-2}Σ_{d|g}τ(d)³ converges | – | A | DONE (the value < 52 not formalized; numerically 51.38)
- Step4Assembly | Step 4-5 | Cauchy in k′, g-series, final bound | Step4Bound, Sawtooth4, GSeries | A | OPEN
- TypeIIAssembly | Steps 1-5 | Spec.typeII | all | A | OPEN

## Spec 3: μ, λ at 1/2 (`thm:all-plain-half-mobius-liouville` (a), H1 ll.3204-3266)

- SmoothPartition | proof (a) | the partition A1, A2, A3, R | – | E | OPEN
- SelbergAP | lem:selberg-ap | Selberg upper sieve in APs | – | A | OPEN
- WeightedALS | lem:w-als | weighted additive large sieve | – | A (published: large sieve) | OPEN
- MuLambdaAssembly | proof (a) | Spec.muLambdaHalf | TypeIIAssembly, … | A | OPEN

## Spec 1: Type I at level 1 − ε (`thm:typeI-level-one`, H1 ll.255-270, proof ll.2739-2914)

- DigitExpansion | H1 sec:full-level | character expansion of cell conditions (t = 0) | – | DC | OPEN
- ShellReduction | H1 sec:full-level | top-shell reduction, Shiu's bound | Shiu [published] | A | OPEN
- StructuralDecomposition | prop:small-level-base | F = Σ H_i + H_heavy + T | sampler, … | A | OPEN
- HighFull, TermFull | prop:high-full, prop:term-full | level 1/2 − ε and 1/3 − ε dispersion | JointRecurrence, Weil | A | OPEN
- TypeIAssembly | proof of thm:typeI-level-one | Spec.typeI | all | A | OPEN

DAG size: 69 node lines (HighFull, TermFull counted as one); 39 DONE (44 theorems), 30 OPEN. All five Spec theorems OPEN.

## Continuation 2 (16 Dec 2026): Spec 2 and Spec 3 CLOSED

### Spec 2, typeII: CLOSED (`typeII_proved`, TypeIIAssembly.lean)
- TypeIIDefs: shared definitions
- PerronKernel: Step 1 kernel, without the value π/2 | A | DONE
- PerronReduction: Step 1 | A | DONE
- Step2Group: Step 2 | F | DONE
- FejerCS: Step 3, by Fejér positivity | F | DONE
- TauSixMean: Σ τ⁶ and Σ (g,k)/g | E | DONE
- Step4Square: Steps 4-5 | A | DONE
- TypeIIAssembly: Spec.typeII | A | DONE

The earlier OPEN entries PerronSeparation, FejerDuality, Step4Assembly and TypeIIAssembly are superseded.

### Spec 3, muLambdaHalf: CLOSED (`muLambdaHalf_proved`, MuLambdaAssembly.lean)
- MuLambdaDefs: shared definitions, the partition and PieceBound
- LandauPhi | E | DONE
- SelbergAP | A | DONE
- LargeSieve: Gallagher's argument | A | DONE
- WeightedALS: lem:w-als | A | DONE
- MuLambdaReduction: the partition into 4 pieces | E | DONE
- PieceA1: via Rankin sparsity and w-als | A | DONE
- PieceA2: via typeII | A | DONE
- PieceA3: via a Ramaré identity, typeII and w-als | A | DONE
- PieceR: via Selberg | A | DONE
- MuLambdaAssembly | DONE

The earlier OPEN entries SmoothPartition, SelbergAP, WeightedALS and MuLambdaAssembly are superseded.

### Spec 4, thm:quarter tools (Spec 4 still OPEN)
- QuarterD3: the (D3) bound | A | DONE
- DivisorMass: c_β and M_T bounds | A | DONE
- SquaredMass: Σ M_T² | A | DONE
- FibreQ5: (Q5) | E | DONE
- SelectedSecondMoment | E | DONE
- LinearFormFibre | E | DONE
- DivisorFourier | F | DONE
- IntervalFourier | F | DONE
- Steps (a)-(e) of the thm:quarter proof (see notes/exchange/out/claude/Q8148/RESIDUAL.md) | OPEN

Status: Spec 2 and Spec 3 CLOSED; Spec 1, 4 and 5 OPEN. There are 66 node files.

### Spec 5 tools (late in continuation 2)
- BoundedCoeffs: FreeFactor and TwoLongFactors with coefficients bounded by B | A | DONE
- LowerBlock: lower-block prime averaging (thm:interior) | A | DONE (supersedes LowerBlockAveraging)
- SquareDiscard: square-root discard for λ | E | DONE
- LogFreeFactor: the M∗log free factor | A | DONE (supersedes SubpowerCoefficients for the log weight)

Totals: 70 node files.
- PrimeTransfer: prime powers and partial summation, from Λ to 1_P | A | DONE

Totals: 71 node files.
- MsumTrivial: the elementary bound on Msum, O(X^ε W³/Q) | A | DONE (Totals: 72 node files)
- PeriodCount: diagonal period count (thm:quarter) | E | DONE (continuation 3; Totals: 73 node files)
