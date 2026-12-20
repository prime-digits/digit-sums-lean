# Duet D gate D5, 20 Dec 2026 (moderator order 19:19Z: D5a; D5c intake)

**Base:** gate D4 (`8e558db1`, 1141 modules).

**Gate build:**
- A separate root, `d1220-gate5`, with the D4 build hard-linked in.
- Every D5 change is a new file. No existing source was edited.
- **Result: 1182/1182 modules ALL-COMPILED** (`GATE-MODULES-D5.txt`). That is the 1141 modules of D4, plus 40 new modules, plus `GateD5Axioms`.

**Audit:**
- `axioms-d5.txt`: 29 headline theorems, all on `[propext, Classical.choice, Quot.sound]`.
- `scan.py` on the 41 new files: FILES-WITH-HITS 0.
- `audit_nosorry.sh --allow-known` over 1178 modules: **AUDIT-ALL PASS**. The 50 stubs and 28 known names are the same as before.
- `sources-md5-d5.txt`: the committed sources equal the compiled ones.

**Row count:** P1 18/33, P4 14/17. Both are unchanged, because no row closed.

## 1. D5a: `TerminalCfgQ` for every q (Paper 4 d = 2 single sum is now PROVED)

- `IntMCQ.labelGowersQ_holds (hγ : GammaOK b γ) : LabelGowersQ b hb γ q` and `IntMCQ.terminalCfgQ_holds b hb γ q : TerminalCfgQ b hb γ q`. Files: IntMCQD6_{Diff,VN,Main,Final}.
- Route:
  - A von Neumann step, iterated over the labels (`vn_step`, `vq_chain`).
  - Σ_t G(at) ≤ |a| Σ_u G(u), which holds because the cube terms are nonnegative.
  - Summing the dilated derivative cubes, then `carry_uniform` at order ≤ Kmax+1+n, with n = 2^q − 1.
  - The planned digit-splitting step turned out to be unnecessary.
- **`IntMCQD2.mcSingle_deg2_holds (hγ : GammaOK b γ) (q)`**: `MCSingle` for every quadratic P with positive lead. There are no open inputs.
- Numerics: the q = 1 toy `cfgCarry` decays when GammaOK holds, and stalls at 0.50 when it fails (γ = 1/2, b = 3), which matches `IntMCQD_Counter`.

## 2. Paper 4 rows 1.3, 1.4, 4.1: what remains is two d = 2 pair nodes

- `IntMCLow2.ur_uniform_of_deg2Pair`, `prime_tuples_of_deg2Pair_and_KKL26`, `dual_insert_of_deg2Pair`. The degree 1 and d = 2 single parts are proved, so the rows now rest on `Deg2Pair` alone. That is `MCPair` for quadratic P.
- `IntMCLow3.ur_uniform_of_deg2PairOpen` (and the other two rows) proves the rows from **`Deg2PairOpen`**. For each b, q ≥ 2 and u > 0, that consists of:
  - `MixedHarmMCPQ`: the T3 harmonic bound on paths ω ≠ 0. This is F4 of eq. (9).
  - `BlockDelMCPQwin`: the §8 block deletion on the small-gap window.
- Proved for d = 2 pairs since D4:
  - High: `hCauchyMCPQ_holds`, `hCancelMCPQ_holds` (via `cauchyStepMCPQ_holds`, `markMCPQ_holds`), `highMCPQ_holds`. The eq. (6) remainder of P(k(z+r)) is a₂k²w² for every z and r, so the public `eq6PQU_holds` applies to every label.
  - Eq9: tests F1, F2, F3, F5 and F6 (`eq9FjMCPQ`), giving `eq9MCPQ_of_harm`.
  - BlockDel: `blockDelMCPQgap_holds` proves it off the window, via the public `BCorePQU`. `blockDelMCPQ_of_win` reduces the rest to the window node.
- **Spec bug fixed (in our own intermediate node, not a paper statement).** `IdGapOK` (IntMCPQ5) also ranged over ι = lab0, where the gap is 0. So it never held (`PMCQ.not_IdGapOK`). The corrected `IdGapNZ` takes ι ≠ lab0.
- **The d = 2 pair question for the paper still stands (posted with D4).**
  - The window is the whole of [K, 2K) once 8|a₂|K²|σ| < Y^{-1/4}·b^B, i.e. for u below about .014 in the toy. So counting cannot remove the window at small K.
  - The full tmean is about Y^{-1/2} in every regime, so the statement itself is not in doubt.
  - What is in doubt is the terminal: retaining only the block at B fails in the "glue" regime.
  - Does App. G §8 intend a different retained block (a lower endpoint), or a y-dependent shift terminal?
- **Mirror check (Q12410).** Q12410's pointwise q = 2 mirror identity does not give a counterexample to `MCPair` at d = 2. Every exact constant-phase hit has (k₁/k₂)² = b^j, which never occurs for k₁ ≠ k₂ in [K, 2K). Random non-resonant corner means decay with X.

## 3. Paper 1 row 7.3(b)

- `R73Mid.mid_of_polylog`: the open node `Hyp_ExpSumAP_MidHeight` now has to hold only for heights R ≥ (log N)^20. Smaller heights use the trivial bound, at the cost of B + 4.
- `R73Mid.spec7_frozen_of_weil_bv_midPolylog` gives the frozen statement from Weil, BV, BV mod qj and that node.
- The row needs the node only for θ < 4/9 and some arbitrarily small σ₀ > 0.
- The tree's `SH.prop_small_height` loses N^ε, so it covers only heights ≥ N^{20ε}. The node would follow from a version of that proof without the loss.

## 4. Intake (D5c and the 19:19Z list)

- **Q12390** (H4Quad spec adapter):
  - The tree has no `Spec.D34`, `H4Q`, `H4S` or `H4T` module, so the spec files were imported from their staged copies under `Intake/Q12390/Spec/`, verified by md5.
  - The adapter's embedded copies were deleted.
  - All 25 adapter theorems are identities and inequalities about the Spec *definitions*. None proves a frozen Spec *statement*, so no row moves.
- **Q12344**: imported only as Q12390's dependency.
- **Q12360** (with Q12343's `Hypotheses.lean`), H1 M_AC:
  - Imported.
  - SeatU: the hypothesis as written in Q12343 is empty (trivially inhabited). Q12360's derivation uses its own Kuznetsov input at σ = 2, the conjectural case.
  - BoundU is *not* discharged: the bound it proves is for a different sum.
  - It serves no Paper 1 row.
- **207 new deliveries** triaged.
  - Q12410 is IN-TREE (an all-base scale-shift library for P4 rows 1.3, 1.4 and 4.1).
  - 22 are "pending D5 spec freeze" (Paper 4 Type I/II, window, joint, App. M).
- **`INTAKE-STATUS.tsv`** now answers all 1347 IDs: 21 IN-TREE, 8 MERGED-INTO, 1318 REJECTED.
- **R10947** (named for D5c): it landed on `lean-intake` after this gate was built, together with 32 more deliveries. They will be triaged for D6.

## 5. Still blocked

- The public PRs for D3, D4 and D5 to `prime-digits/digit-sums-lean`. This session can read that repo but cannot push to it, because the Claude GitHub App is not installed there.
- D5b, the Paper 4 freeze. `CURRENT/working/Paper-4-source.tex` and `core/LEAN-MAP.tsv` are not on any branch this session can read.
