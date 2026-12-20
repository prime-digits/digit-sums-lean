# Duet D gate D3, 20 Dec 2026 (moderator orders 12:51Z, 13:12Z)

**Base:** gate D2 (public `digit-sums-lean` main `a7ff02f`, 1016 modules).

**Toolchain:** Lean v4.37.0-rc1, Mathlib 31ce06ea prebuilt, `build.py`.

**Gate build:**
- Separate root `d1220-gate3`: the D2 sources plus the D3 changes, with the D2 build hard-linked.
- The olean of every changed or added source was deleted. Each of those modules, and every module importing one, was recompiled.
- **Result: 1069/1069 modules ALL-COMPILED** (`GATE-MODULES-D3.txt`). That is 1016 from D2, plus 52 new modules, plus `GateD3Axioms`.

**Audit:**
- `axioms-d3.txt`: 21 headline theorems, all `[propext, Classical.choice, Quot.sound]`.
- `scan.py` on the changed files: FILES-WITH-HITS 0.
- `audit_nosorry.sh --allow-known` over 1067 modules: **AUDIT-ALL PASS** (`audit-nosorry-d3-allowknown.txt`). The same 50 Spec stubs and 28 KNOWN-CONDITIONAL names as at D2; nothing new.
- `sources-md5-d3.txt`: the committed sources equal the compiled ones.

**Row count:** P1 18/33, P4 14/17 (unchanged). Rows 1.3, 1.4 and 4.1 stay REDUCED, but to a much smaller node (see 3).

## 1. `TerminalCfgQ` fix in the spec (order 12:51Z item 1)

Note: `D3-NOTE-terminalcfgq.md`.

**Spec changes** (`IntMCQLow.lean`):
- `GammaOK b γ := ∀ z : ℤ, ((b:ℝ)-1)*γ ≠ z` now lives here.
- `TerminalCfgQ b hb γ q := GammaOK b γ → …` and `TermAvgQ b hb γ q := GammaOK b γ → …`. The old bodies are unchanged.
- The old unguarded form is kept as `TerminalCfgQ_unguarded`.
- `terminalCfgQ_iff` relates the two forms (proved by `Iff.rfl`).

**Downstream:**
- `lowMCQ_of_parts`, `mcSingleQ_of_low` and `mcSingleQ_of_open` take `(hγ : GammaOK b γ)`.

**Renames:**
- The disproof is now `not_terminalCfgQ_unguarded_zero`, so it is a statement about the old form only.
- The D2 copies `TerminalCfgQγ`, `TermAvgQγ` and `mcSingleQ_of_openγ` are removed, because the originals now carry the guard.
- `terminalCfgQγ_zero` is now `terminalCfgQ_zero`, and `terminalCfgQγ_of_labelGowersγ` is now `terminalCfgQ_of_labelGowersγ`.
- `GateD2Axioms.lean` was updated to the new names, with a comment saying so.

## 2. Paper 4 App. G pairs, d ≥ 3: `MCPair` PROVED, no open input (item 3)

`IntMCPD.mcPair_deg3_holds : ∀ b ≥ 2, d ≥ 3, γ with (b−1)γ ∉ ℤ, q, u > 0, ∃ c η > 0, ∀ P of degree d with positive lead, MCPair b P γ q u c η`.

Every input of `mcPair_of_open3` is now a theorem:

| node | theorem | file(s) |
|---|---|---|
| ModeMCPP (S⁺ mode bound) | `modeMCPP_holds` | IntMCPD_Mode{Box,Main,Final} |
| Eq4MCPP | `eq4MCPP_holds` (via `eq4MCPP_of_mode`) | IntMCPD_Eq4{Core,Var,Main} |
| MargMCPP, MassMCPP | `margMCPP_of_eq4`, `massMCPP_of_marg` | IntMCPD_Marg (D2) |
| StabilityMCPP | `stabilityMCPP_of_eq4` | IntMCPD_Stab{Core,Lab,Main,Final} |
| HighMCPP | `highMCPP_of_cancel`, with `hSchedMCPP_holds`, `hStartMonoMCPP_holds`, `hCauchyMCPP_of_mass_ratio` + `hRatioMCPP_holds`, `hFinishMCPP_holds` | IntMCPD_High*, HSched, HFinish |
| HCancelMCPP | `hCancelMCPP_of_parts` with `cauchyStepMCPP_holds` and `markMCPP_holds` | IntMCPD_HCancel*, CStep*, Mark* |
| Eq9MCPP | tests F1–F7. F7 (T3c, the changed test) via `eq9F7MCPP_of_eq4`. F4 via the new pair INT (5) node `eq5MCPP_holds` and `eq9F4MCPP_holds` | IntMCPD_Eq9*, Eq5PP* |
| BlockDelMCPP | `blockDelMCPP_holds`, mapped onto the public proved `BCorePU` | IntMCPD_BlockDel |

## 3. Rows 1.3, 1.4, 4.1 (thm:ur-uniform, cor:prime-tuples, lem:dual-insert)

- With `mcSingle_deg3_holds` (D2) and `mcPair_deg3_holds` (D3), every degree d ≥ 3 of `MultiCorner.PureDigitCubeRestMC` is proved: `pureDigitCubeRestMC_of_low : PureDigitCubeRestMCLow → PureDigitCubeRestMC`. Here `PureDigitCubeRestMCLow` is the same statement restricted to d ≤ 2.
- Frozen rows from the low degrees:
  - `ur_uniform_of_low`
  - `prime_tuples_of_low_and_KKL26`
  - `dual_insert_of_low`
- **Still open for these rows:**
  - the d = 2 single sum (HighMCQ, Eq9MCQ, BlockDelMCQ, TermAvgQ);
  - d = 2 pairs.
  - (The d = 1 Fejér pair bound turns out to be proved already in the tree, as `NR1.nonResPair_linear`. That will be wired in at D4.)

## Numerical checks

Run with `python3 -I`, all in `d1220-scripts/`:
- `stabpp_check.py`
- `mcpp_eq4_mode_check.py`
- `modepp_poly_check.py`
- `mcpd_t3c_check.py`
- `mcpp_eq9_f7_check.py`
- `eq9f_checks.py`
- `eq5mcpp_check.py`
- `mcpd_high_check.py`
- `mcpp_hcancel_check.py`
- `cstep_pp_check.py`
- `mcpp_mark_check.py`
- `blockdel_pp_encoding_check.py`

0 failures. No node was found false.

## Doc errors (G3-CORNERS.md)

- §18 numbers its subsections 15.0–15.5 (l.642–764), which clash with §15/§17 (l.519–612). The heading `## 13.` appears twice (l.275, l.355).
- §18 still marks MassMCPP, SamplingMCPP and BlockDelMCPP OPEN. All three are now proved.
- §18 row "§5 stability" says "UNCHANGED argument". The port needs the label constant `6b` (because |ρ₀| ≤ X) and `(d+1)³` slots instead of `(d+1)²`.
- §18 puts T3b (dilate 2) and off-line T3c with the public tests. The pair split needs seven tests.
- §18 says corners (0,(1,ι)) in §8 are handled "via T3c". §8 needs only the tests (9) at every corner.
- `BlockDelMCPP` has no `0 < u` hypothesis, but its proof uses one (it is available in every use).
