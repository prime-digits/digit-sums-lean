/-!
# Duet D (20 Dec), d = 2 single sums: status, the argument for `LabelGowersQ`, doc errors

(Comment-only module; the Lean content is in `IntMCQD_Counter`, `IntMCQD_Term`,
`IntMCQD_TermZero`.)

## Dependency of `MCSingle` (d = 2) after this thread

`mcSingleQ_of_open` (PROVED): `GammaOK b γ → HighMCQ → Eq9MCQ → BlockDelMCQ → TermAvgQ → MCSingle`
(since D3, `TerminalCfgQ` and `TermAvgQ` carry `GammaOK b γ` in the spec, `IntMCQLow`; the D2
copies `TerminalCfgQγ`, `TermAvgQγ`, `mcSingleQ_of_openγ` were removed).
Open: `HighMCQ`, `Eq9MCQ`, `BlockDelMCQ`, `TermAvgQ`. `TerminalCfgQ` is still not
used by the assembly; it is meant to give `TermAvgQ` together with equidistribution of `MCQ.phiQ`
(not reduced in Lean). `TerminalCfgQ ⟸ LabelGowersQγ` is PROVED; `LabelGowersQ` holds for
`q = 0` (PROVED); `q ≥ 1` is open.

## Falsity

The original `TerminalCfgQ b hb γ q` (and `TermAvgQ`) had no condition on `γ`; at `γ = 0` that
form is false (`TerminalCfgQ_unguarded`, `not_terminalCfgQ_unguarded_zero`, PROVED). Numerically
false whenever `(b - 1)γ ∈ ℤ` (`d1220-scripts/mcqd_cfg_check.out`, Part A). Fix (D3, in the spec):
hypothesis `GammaOK b γ` on `TerminalCfgQ` and `TermAvgQ`, as for `d ≥ 3`.

## `LabelGowersQ` for `q ≥ 1`: the argument (not formalised)

Notation: `L = b^{Lx}`, `f(v) = e(γ s_b(v))` on `ℤ/L`, labels `ι ∈ I` (`|I| = 2^q`), `σ_{lab0} = 0`,
`σ` injective, `|σ| ≤ L^{ε₀}`. For `φ = W + θ` (`W ∈ ℤ/L`, `θ ∈ G^{-1}ℤ ∩ [0,1)`),
`⌊σ_ι φ⌋ = σ_ι W + ⌊σ_ι θ⌋`, so for fixed `θ` the shifts are `σ_ι W + c_ι` with fixed `c_ι`.
Quantity: `T = E_W ‖Π_ι g_ι(· + σ_ι W)‖_{U^k}^{2^k}`, `g_ι = conj^{ε_ι} f(· + c_ι)`.

1. Expand: `T = E_{v, h ∈ (ℤ/L)^k, W} Π_{ω ∈ {0,1}^k} Π_ι C^{|ω| + ε_ι} f(v + ω·h + σ_ι W + c_ι)`.
   The linear forms `v + ω·h + σ_ι W` are pairwise independent (`σ` injective).
2. Generalised von Neumann (Cauchy–Schwarz `|I| - 1` times in `W`, after the substitution
   `v ↦ v - σ_{ι*} W` for a label `ι*` with `σ_{ι*}` extreme): each step removes one label and
   adds one direction `(σ_{ι*} - σ_ι) w_ι`. Result: `T ≤ ‖f‖_{U(h_1..h_k, (σ_{ι*} - σ_ι) w_ι)}^{2^k}`
   up to the power `2^{-(|I|-1)}`: a Gowers norm of order `k + |I| - 1` with `|I| - 1` dilated
   directions.
3. A dilated direction `d·w` (`0 < |d| ≤ 2L^{ε₀}`) ranges over the subgroup `g ℤ/L`,
   `g = gcd(d, L)`, `g | b^j` with `b^j ≤ L^{ε₀ log₂ b} b`. Averaging over the coset of the low `j`
   digits: `s_b(v + b^j w) = s_b(v mod b^j) + s_b(⌊v/b^j⌋ + w)` (mod `L`), so a Gowers norm with
   directions in `b^jℤ/L` is a Gowers norm of `f` on `ℤ/(L/b^j)`, and the remaining directions are
   handled by Cauchy–Schwarz monotonicity (`‖·‖_{U(H, b^j W)} ≤ ‖·‖_{U^{k'}(ℤ/(L/b^j))}` after
   fixing the low digits). `H4.carry_automaton` on `ℤ/(L/b^j)` gives `(L/b^j)^{-c} ≤ L^{-c/2}`
   for `ε₀ log₂ b < 1/2`. Uniformity in `k ≤ Kmax + 1`, `|I| = 2^q`: `carry_uniform`.
4. Carries: the substitutions and the wrap-around `mod L` only add bounded translates, which the
   Gowers norms do not see (`gcube_translate`).

Lean plan (strictly smaller nodes): `VonNeumannQ` (step 2, pure additive combinatorics on
`ZMod L`, uses only `H4.gcs` and `gip_split`), `DilGowersQ` (step 3, digit splitting of
`Nat.digits` under `mod b^j`), then `labelGowersQ_of_parts`.

## Doc errors (G3-CORNERS.md)

* §17 (line 509) has subsections numbered `15.1`–`15.6` (lines 519, 536, 545, 564, 601, 612);
  §18 (line 636) has subsections `15.0`–`15.5` (lines 642–764). Two top sections are numbered
  `## 13.` (lines 275 and 355).
* §17, 15.4 / 15.6: `TerminalCfgQ`/`TermAvgQ` are stated without the `(b - 1)γ ∉ ℤ` condition,
  under which they are false (above; fixed in Lean at D3).
* `IntMCQLow.TermAvgQ` averages `termCfg`, which includes `K' = 0`, while `TerminalCfgQ` requires
  `1 ≤ K'`; the reduction needs `cfgCube_{K'=0} ≤ (cfgCube_{K'=1} with κ(1,·) = κ(0,·))^{1/2}`
  (true: `E_h |E_v F(v) conj F(v+h)| ≥ |E_v F|²`).
-/
