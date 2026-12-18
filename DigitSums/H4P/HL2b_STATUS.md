# HL2b status — Task 5, part 5C (nodes T0a, T0c, T2, L4.4b)

Paper: `notes/duet/inputs-h4-paper/H4-reframed-v3-r10362.tex` (v3). Toolchain v4.37.0-rc1.
Each file compiles on its own with `lake env lean DigitSums/H4P/<File>.lean` with no errors and
no `sorry`/`axiom`/`native_decide`/`unsafe`/`opaque`/`extern`. (`lake build` prints only
Mathlib style-linter warnings about lines over 100 characters.)

| File | Paper label (v3 lines) | Status | `#print axioms` | Lines |
|---|---|---|---|---|
| HL2b_Holder.lean | T0a: Hölder step `‖g‖_s^s ≤ ‖g‖_2 ‖g‖_{2s-2}^{s-1}` and the reduction to `s = 2` (263) | PROVED in Lean | holder_step_sqrt, holder_step, avgPow_le_two, tendsto_avgPow_of_two: [propext, Classical.choice, Quot.sound] | 154 |
| HL2b_SingularMoments.lean | T0c: `H⁻¹ ∑_{2≤h≤H} 𝔖_d(h)^m ≪_{d,m} 1` (263) | PROVED in Lean (all `d, m ∈ ℕ`) | Sd_nonneg, Sd_le, card_h_le, avg_le_of_large, Sd_moment_bound, Mprod_moment_bound: [propext, Classical.choice, Quot.sound] | 694 |
| HL2b_SingularTail.lean | T2: `‖𝔖_{d,W} − 𝔖_d‖_{L²(h≤H)} → 0` as `w → ∞` (265–269 definition, 275 claim) | PROVED in Lean (`d ≥ 1`; uniform in `H`, which is stronger than the paper's statement) | fac_sub_one_le, multipliable_facW, SdW_sub_Sd_le, sq_bound, avg_bound, singular_tail_L2, SdW_eq_split, singular_tail_hsing: [propext, Classical.choice, Quot.sound] | 928 |
| HL2b_ProgRestrict.lean | L4.4b: zero-loss progression restriction, `lem:w-uniform-peluse` Step 4 (478–488) | PROVED in Lean (NARROWER: the displayed one-direction inequality, lines 481–484, and its averaged form; the iterated mixed-box-norm statement, line 487, is not formalized, see finding 3) | sum_range_mul_eq, avg_sub_avgRestrict_le, prog_restrict, prog_restrict_avg: [propext, Classical.choice, Quot.sound] | 232 |

Main statements:
- T0a: `holder_step` (real `s > 1`); `tendsto_avgPow_of_two` (if the `L²` average → 0 and every
  moment `t ≥ 2` is eventually bounded, then every `L^s` average → 0, `s > 0`).
- T0c: `Sd_moment_bound d m : ∃ C, ∀ H ≥ 1, H⁻¹ ∑_{h∈[2,H]} Sd d h ^ m ≤ C`; explicit constant
  for `H ≥ 4^4` in `avg_le_of_large`.
- T2: `singular_tail_L2 d (hd : 1 ≤ d) : ∀ ε > 0, ∃ w₀, ∀ w ≥ w₀, ∀ H ≥ 1,
  avgPow H 2 (fun h => SdW d w h - Sd d h) ≤ ε`, with an explicit rate in `avg_bound`.
  `singular_tail_hsing` gives the statement in exactly the hypothesis form `hsing` of
  `H4P.HL.telescope_reduction` (`HL_Telescope.lean`), with `SdWsplit`, whose body is copied
  verbatim from `H4P.HL.SdW`. This file does not import `HL_Telescope.lean`, so the two constants
  are distinct; joining them needs `H4P.HL.SdW d w h = H4P.HL2b.SdWsplit d w h`, expected to be
  `rfl` (identical bodies) but NOT checked here.
- L4.4b: `prog_restrict`: for `‖g‖ ≤ 1`, `q, M ≥ 1`,
  `‖E_{x∈[a,a+M)} g x‖² ≤ (1/q) ∑_{v<q} ‖E_{x'<⌊M/q⌋} g(a+qx'+v)‖² + 4q/M`.

Reading choices (recorded in the file docstrings): `𝔖_d`, `𝔖_{d,W}` are Mathlib unconditional
`tprod`s over the primes (R0 of `SpecHL`); norms are normalised counting measure on `{1,…,H}`
(R2); in T2 `SdW` is one `tprod` of the mixed local factor, proved equal to the paper's
two-product form for `h ≥ 1`, `w ≥ 2` (`SdW_eq_split`); both vanish at `h = 1` (the factor at
`p = 2` is `0`).

## Paper findings

1. T0a (line 263): the Hölder step is stated for `s > 2`; it holds for every `s > 1` (it is
   Cauchy–Schwarz). For `1 ≤ s < 2` the reduction "it suffices to prove `s = 2`" uses the power
   mean (monotonicity) inequality, which the paper leaves implicit. No error.
2. T0c (line 263): correct as stated; the proof works for every `d, m ∈ ℕ`. No error.
3. L4.4b (line 487): imprecise. The iterated statement uses the mixed box norm
   `‖·‖_{□(M_t,…,M_t,q'[M_t/q'])}` and `U^{s-1}[M_t/q']`, which the paper does not define
   (normalisation, ranges of the differencing variables, and how restricting each of the `s-2`
   directions separately gives the same residue `v` in every direction). `M_t/q'` need not be an
   integer, and the progression `q'x'+v` needs an anchoring; any anchoring changes only the
   `O(q'/M_t)` term. The one-direction inequality (lines 481–484) is correct, with explicit
   error `4q/M`.
4. T2 (line 275): correct, and it holds in the stronger form uniform in `H` (for every `ε` there
   is `w₀` such that the bound holds for all `w ≥ w₀` and all `H ≥ 1`), which is the form the
   `lim_w limsup_X` telescoping needs. The paper gives no proof; the one formalized here uses
   (a) local factors `1 + O(1/p)` at `p ∣ D_d(h)` and `1 + O(1/p²)` otherwise; (b) at most
   `d²+1` prime factors of `D_d(h)` exceed `max(w,H)`; (c) the root count
   `#{h ≤ H : p ∣ D_d(h)} ≤ (d²+1)(H/p+1)` with the T0c moment bound, leaving `∑_{p>w} p^{-3/2}`.
   No error found.

## Changes to shared/other files

None. Only the five `HL2b_*` files above were written. (`HL2b_SingularMoments.lean` gained
`Mprod`, `avg_Mprod_le_of_large`, `Mprod_moment_bound`, used by T2.)
