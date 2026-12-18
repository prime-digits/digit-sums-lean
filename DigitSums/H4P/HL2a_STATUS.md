# HL2a_* status (blueprint nodes C2, U2, U3, T4; paper v3 `H4-reframed-v3-r10362.tex`)

Each file compiles with `lake env lean DigitSums/H4P/<File>.lean` (toolchain v4.37.0-rc1). No file
contains `sorry`, `axiom`, `native_decide`, `unsafe`, `opaque` or `extern`. Each file ends with
`#print axioms` lines. Every printed theorem depends only on `[propext, Classical.choice, Quot.sound]`.
Compilation leaves only deprecation warnings (`push_neg`, `if_pos`/`if_neg`).

| File | Paper label (v3 lines) | Status | `#print axioms` | Lines |
|---|---|---|---|---|
| HL2a_CharExpansion.lean | C2: character expansion and nonresonance in the proof of `cor:digits` (592–600; sentence at 593) | PROVED in Lean. Narrower than the paragraph: the main-term asymptotic (S2), the `L^s` upgrade (T0) and the vanishing of the twisted counts (P1/P2/C1) are other nodes. The `τ = 0` term is identified with `T_d(X;h)/X`. | indicator_eq_char_sum, nonresonant, prod_sum_tuples, freqCount_char_expansion, TJ_empty, nontrivial_tuple_props, freqCount_sub_main, freqCount_discrepancy_le: [propext, Classical.choice, Quot.sound] | 387 |
| HL2a_UrRescale.lean | U2: `U^r` rescaling `‖F‖_{U^r[N]} ↔ ‖F‖_{U^r(ℤ/Mℤ)}`, `M = 4N` (645–647) | PROVED in Lean for every `M ≥ 2N`, `N ≥ 1` (this includes the paper's `M = 4N`). The parenthetical `M ≥ 2N − 1` is false (finding 1). | lift_vertex, gowersSum_eq_cubeSum, gowersPow_rescale, gowersPow_rescale_Fur, rescale_fails_at_two_N_sub_one: [propext, Classical.choice, Quot.sound] | 332 |
| HL2a_UrDual.lean | U3: the dual identity `‖g‖^{2^r} = ⟨g, 𝒟_r g⟩` and `‖𝒟_r g‖_∞ ≤ 1` for `g = F/log 2N` (649) | PROVED in Lean for `N ≥ 2`. Reading: `𝒟_r g` (undefined in the paper) is `dualFn` of `conj g`. The 1-boundedness of `g` fails at `N = 1` (finding 2). | gowersSum_eq_dual, dualFn_ofReal_mul, conj_dualFn, norm_dualFn_le, dual_identity, gowersPow_dual_identity, norm_Fur_div_log_le, ur_dual_identity_Fur, Fur_not_one_bounded_at_N_one: [propext, Classical.choice, Quot.sound] | 299 |
| HL2a_WTrickCRT.lean | T4, exact arithmetic: CRT count of admissible `b`, the exact `(W/φ(W))^{2(d+1)}` Cauchy–Schwarz cancellation, `W⁻¹∑_r 𝔖_{d,w}(r)² ≪_d 1` uniformly in `w`, `P_j ∈ ℤ[m]` (281–300, 289) | PROVED in Lean. Reading: `𝔖_{d,w}` is the truncated product over `p ≤ w` (finding 3). Explicit constant `C = 4^{4(d+1)²} e^{2K}`, `K = (d+1)²(2d+1)`. | sum_range_prod_primes, card_good_mod_p, card_admSet, card_admSet_real, kappa_mul_card, cs_cancel, shift_split, SdLoc_sq_mean_le: [propext, Classical.choice, Quot.sound] | 621 |
| HL2a_WTrick.lean | T4, assembly: the displayed reduction `H⁻¹∑_h \|T_{d,k}−T_{d,k−1}\|² ≤ W⁻¹∑_r 𝔖_{d,w}(r)² max_b Ṽ_k + o_w(1)` (289–297), with `Λ → Λ'` | PROVED in Lean, with explicit error `errW` (see note) and `errW → 0` as `X → ∞` for `H = ⌊X^{1/d}⌋`. Broader: `1 ≤ k ≤ d`; `w ≥ d+2` is not used. Hypotheses: `X ≥ W`, `H ≥ 1`, `H^d ≤ X`. | Gf_class, card_PP_real, perh, wtrick_reduction, H_hyps, errW_tendsto: [propext, Classical.choice, Quot.sound] | 973 |

The total for T4 is 1594 lines (621 + 973); the blueprint estimate is 1800.

Note on `wtrick_reduction`. For `1 ≤ k ≤ d`, real `X ≥ W = primorial w`, `H ≥ 1` with `H^d ≤ X`,
and any `Vmax r ≥ Ṽ_k(X;b,r,w)` for all admissible `b`:

    H⁻¹ ∑_{h=1}^{H} (T_{d,k}(X;h) − T_{d,k−1}(X;h))² ≤ W⁻¹ ∑_{r<W} 𝔖_{d,w}(r)² Vmax(r) + errW

where

- `errW = 4WR²B²/H + E₁(4RB + E₁)`;
- `R = (W/φ(W))^{d+1}`;
- `L = log 4X`;
- `B = 2L^{k+1}`;
- `E₁ = 4R(9(k+1)+W)L^{k+2}/√X`.

`errW_tendsto` shows `errW → 0` as `X → ∞` with `H = ⌊X^{1/d}⌋`, which is the regime of v3 line 245. `H_hyps` shows that this `H` satisfies the hypotheses. This makes "`+ o_w(1)`" precise.

The error bound is cruder than the paper's `O(X^{-1/2}L^{2d+2})` for `Λ → Λ'`, because proper prime powers are counted crudely as `≤ (√N+1)(log₂N+1)`. It is still `o(1)`.

Reading choices, all stated in the file docstrings:

- R0 of `SpecHL`: slot `0` has shift `0`, so `b_0 = b` and `P_0 = 0`.
- `Λ'(n) = Λ(n)·1_{n prime}`.
- `∑_{m=1}^{H'}` runs over `1 ≤ m ≤ ⌊H/W⌋`.
- `(X', 2X']` is `win (X/W)`.
- "max over admissible `b`" is expressed through any upper bound `Vmax r`, which is equivalent.

## Paper findings

1. **U2, v3 line 645.** The parenthetical "indeed for every `M ≥ 2N − 1`" is off by one. At `M = 2N − 1` the rescaling identity fails.
   - Counterexample (`rescale_fails_at_two_N_sub_one`, PROVED): `N = 1`, `M = 1`, `F = 1_{\{1\}}`. In `ℤ/1ℤ` the point `1` is `≡ 0`, so the cyclic side `‖F‖_{U^r(ℤ/1ℤ)}^{2^r}` is `0`, while the rescaled `ℤ/4ℤ` side `(4N/M)^{r+1}‖F‖_{U^r(ℤ/4ℤ)}^{2^r}` is `1`.
   - The identity holds for every `M ≥ 2N` (`gowersPow_rescale`), so the main claim with `M = 4N` stands.
2. **U3, v3 line 649.** "`g = F/log(2N)` is 1-bounded since `|f₀(n)| ≤ log(2N)`" fails at `N = 1`.
   - Counterexample (`Fur_not_one_bounded_at_N_one`, PROVED): `f₀ = 1`, `n = 1` gives `|F(1)| = 1 > log 2`. The same failure occurs for `f₀ ∈ {μ, λ}` (`|f₀(1)| = 1`); it does not occur for `Λ` or `1_P`, which vanish at `1`.
   - The bound holds for `N ≥ 2` (`norm_Fur_div_log_le`), which suffices asymptotically.
3. **T4, v3 line 289.** The paper uses `𝔖_{d,w}(r)` but never defines it. It defines only `𝔖_{d,W}`, which has a tail over `p > w` (v3 lines 265–269). The displayed equality `W∏_{p≤w}(1−ν_p(r)/p) = φ(W)^{d+1}W^{-d}𝔖_{d,w}(r)` holds exactly for the truncated product `∏_{p≤w}(1−ν_p(r)/p)/(1−1/p)^{d+1}` (`SdLoc`, `card_admSet_real`), and with that reading everything at lines 281–297 is PROVED. This is imprecise wording, not a false statement.
4. No false statement was found in C2 (v3 lines 592–600) or in the T4 inequality (v3 lines 289–297).
   - The non-admissible classes contribute exactly `0` once `X ≥ W`, after `Λ → Λ'`. This is a stronger fact than the paper's "up to `O(X^{-1/2})`".
   - The `h < W` terms (no `m ≥ 1`) cost `O_w(L^{2k+2}/H)`, which needs `H → ∞`. This holds in the paper's regime.
