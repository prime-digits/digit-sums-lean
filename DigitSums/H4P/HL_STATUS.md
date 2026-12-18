# HL_* status (blueprint MATHLIB-READY nodes, paper v3 `H4-reframed-v3-r10362.tex`)

Each file compiles with `lake env lean DigitSums/H4P/<File>.lean` (toolchain v4.37.0-rc1), has no
`sorry`/`axiom`/`native_decide`/`unsafe`/`opaque`/`extern`, and ends with `#print axioms` lines.
Axioms for every printed theorem: `[propext, Classical.choice, Quot.sound]`.

| File | Paper label (v3 lines) | Status | `#print axioms` | Lines |
|---|---|---|---|---|
| HL_Telescope.lean | T3: telescoping + Minkowski in L²(h ≤ H) (255–279) | PROVED in Lean | Tdk_top, telescope, minkowski_telescope, telescope_reduction: [propext, Classical.choice, Quot.sound] | 207 |
| HL_YDiff.lean | T5: `eq:y-diff` (303–313) | PROVED in Lean | y_diff_general, y_diff: [propext, Classical.choice, Quot.sound] | 126 |
| HL_Parseval.lean | T7a: `lem:parseval-collapse` Fourier identity (338–349) | PROVED in Lean, as `≤` (see finding) | parseval_residue, fourier_identity, fourier_identity_real, parseval_collapse_identity, parseval_collapse_le: [propext, Classical.choice, Quot.sound] | 532 |
| HL_MuPhiTail.lean | T7f: `∑_{r>w} μ²(r)/φ(r)³ ≪ w⁻²` + Cauchy–Schwarz on shifts (365–377) | PROVED in Lean (narrower: the ℚ/ℤ count identity is not formalized) | mu2_phi3_tail, muphi3_summable, mu2_phi3_tsum_tail, coprime_tail_le, tsum_mul_shift_le: [propext, Classical.choice, Quot.sound] | 427 |
| HL_WPrimary.lean | T7e: centre separation, `W`-primary divisor argument (363–365) | PROVED in Lean | dvd_of_distZ_lt, centre_separation, centre_forced, wprimary_dvd, card_surviving_le: [propext, Classical.choice, Quot.sound] | 158 |
| HL_EulerProduct.lean | L3b: `lem:majorant` Euler-product bound (393) | PROVED in Lean (local-factor sizes taken as hypotheses; explicit constant `C e^C (2 + C e^C)/√w`) | abs_prod_sub_one_le, sum_inv_sq_gt_le, prod_coprime_part, prod_divisor_part, euler_product_bound, euler_product_bound_of_notMem_E: [propext, Classical.choice, Quot.sound] | 215 |
| HL_ExceptionalSet.lean | L3a: `|E_w| ≪ w^{-1/2} X'` (386–393) | PROVED in Lean as `|E_w| ≤ 2R² + 1 + 2M/√w` (`|y| < M`, integer `M`); absorbing `2R²+1` needs `R² ≪ w^{-1/2}X'`, outside this node | sum_natAbs_le, sum_Sw_range, card_markov, card_small_le, card_Ew_le: [propext, Classical.choice, Quot.sound] | 187 |
| HL_KDiff.lean | L4.2a: `Δ_{h_1}⋯Δ_{h_k} P_k = k! W^{k-1} h_1⋯h_k` and the `(k-1)`-th difference is affine with slope `k! W^{k-1} h_1⋯h_{k-1}` (418–421; `P_k` from `eq:P-def`, 288–290) | PROVED in Lean (any commutative ring; `k ≥ 1`) | dL_pow, dL_poly, W_mul_Pk, kdiff_Pk, kminus1_diff_Pk_affine: [propext, Classical.choice, Quot.sound] | 169 |

## Paper findings

* T7a, v3 line 339 vs 331/341: the step written as "equals" holds only as `≤`. The left side of
  `eq:parseval-bound` (line 331) sums over `|y| < X'`, while the Fourier expression (line 341) sums
  over all `y ∈ ℤ`; with `f` supported on `(X', 3X']`, shifts with `X' ≤ |y| < 2X'` add
  nonnegative terms. Counterexample: `X' = 1`, `f = 1` on `{2, 3}`, `q = 1`, `ψ > 0` near `0`:
  the `y = 1` term is positive. The upper bound used afterwards is unaffected
  (`parseval_collapse_le`).
* No other statement in the nodes above was found false. The L3a Markov step needs no
  `O((X')⁻¹ log X')` term: the number of `1 ≤ n < M` with `p ∣ n` is at most `M/p`.

## Not attempted

Remaining MATHLIB-READY nodes (T0a, T0c, T2, T4, T6, T7b, T7c, L1a, L1b, L1c, L3d, L4.3a, L4.4b,
L4.5, L5) were not started in this run.
