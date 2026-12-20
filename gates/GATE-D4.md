# Duet D gate D4, 20 Dec 2026 (orders 13:12Z, 13:13Z, 13:38Z)

**Base:** gate D3, commit `d705f537`, 1069 modules.

**Gate build:**
- Root: separate `d1220-gate4`, with the D3 build hard-linked into it.
- All D4 changes are new files. No existing source was edited.
- **Result: 1141/1141 modules ALL-COMPILED** (`GATE-MODULES-D4.txt`): 1069 from D3, 71 new modules, and `GateD4Axioms`.

**Audit:**
- `axioms-d4.txt`: 32 headline theorems, all `[propext, Classical.choice, Quot.sound]`.
- `scan.py` on the 72 new files: FILES-WITH-HITS 0.
- `audit_nosorry.sh --allow-known`, over 1138 modules: **AUDIT-ALL PASS**. The 50 stubs and 28 known names are unchanged from D2 and D3.
- `sources-md5-d4.txt`: the committed sources are the ones that were compiled.

**Row count:** P1 18/33, P4 14/17 (unchanged). No row closed in this batch; the changes are sub-nodes.

## 1. Paper 4 rows 1.3, 1.4, 4.1: the d ≤ 2 part of `PureDigitCubeRestMC`

**d = 1: done.**
- `IntMCLow1.nonResPair_deg1` wires in the already-proved `NR1.nonResPair_linear`.
- `IntMCLow1.low_of_deg2 : Deg2Single → Deg2Pair → PureDigitCubeRestMCLow`.

**d = 2, single sum:** what remains is the one node `TerminalCfgQ` (that is, `LabelGowersQ`) for q ≥ 1.

Proved:
- `blockDelMCQ_holds`, `hCancelMCQ_holds` and `highMCQ_holds`.
- `eq9F4MCQ_holds` and `eq9MCQ_holds`: the label DlawUnif and mixed-harmonic steps, built on the public `eq5quadQUd_holds`.
- `d5_lawPhi_le_grid`: the law-to-grid transfer for `phiQ`. It is exact, because the (x, M) law is uniform and QU divides X.
- `termAvgQSmall_of_terminal`.

Assembly:
- `mcSingle_deg2_of_terminal (hγ : GammaOK b γ) (hT : TerminalCfgQ b hb γ q)`.
- `mcSingle_deg2_q0`: the q = 0 case, with no open input. The rows need q ≥ 2.

Spec note: `TermAvgQ` quantifies over every ℓ > 0. The assembly `lowMCQ_of_parts` uses it at a single small ℓ only. For lexp ℓ > A + B the sample `phiQ` sits on a coarse lattice that `cfgCarry` cannot see. We used `TermAvgQSmall` (ℓ ≤ 1/2) through a copy of `lowMCQ_of_parts`, so `TermAvgQ` itself is not needed.

**d = 2, pairs.**
- `IntMCPQ2_Law`: at d = 2 the family law equals the public `Q2` pair law for every set of offsets (`WPPQ_eq_W`, `ZPPQ_eq_Z`, `jwPPQ_eq_jw`).
- Sampling, Mass, Marg, Eq4 and Stability are proved (`samplingMCPQ_holds`, `massMCPQ_holds`).
- `mcPairQ_of_four : HCauchyMCPQ → HCancelMCPQ → Eq9MCPQ → BlockDelMCPQ → MCPair` (quadratic P).
- Open: `HCauchyMCPQ`, `HCancelMCPQ`, `Eq9MCPQ` and `BlockDelMCPQ`.

**QUESTION for the paper (d = 2 pairs, App. G §8 block deletion).** This is proved in Lean in `IntMCPQ3_BlockDel`.
- `slope_gap`: on the first dilate, two corners differ by the constant 2a₂k₁²(ρι−ρ₀), whatever the sample.
- `not_pass9Plus`: once 2|a₂|k₁²|σ| < Y^{-1/4}·b^B, the mixed identity-line test fails for every sample. So the public `BCorePQU` cannot be applied as in d ≥ 3.
- The d = 2 single fix (a label-product `cfgCube` terminal with a fixed shift) needs Y·L·2a₂k₁²|σ| ≪ U. MCPair needs every K from X^u to X, and in a toy check the glue fails for 83–97% of y once k is large.
- A y-dependent shift glues exactly in the toy check, but the uniform step for that two-direction progression is open.

Does App. G's d = 2 pair block deletion intend a different terminal? If not, the section needs a fix.

## 2. Paper 1

**Row 7.3(b) `cor:large-base-full`:** two of its three open digit nodes are now proved.
- `Intake.Q11904.TinyRough.hyp_modR_tinyRoughDecay` (from intake Q11904).
- `R73Band.hyp_modR_bandL1 (σ₀)`. The proof groups witnesses dyadically, uses integer separation within top blocks, applies `modR_l1_prod_bound` to the bottom digits, and puts a Lipschitz bound on ψ for the top digits.
- Assembly: `R73Row.spec7_frozen_of_weil_bv_mid`. It gives the frozen statement from Weil–Kloosterman, `Pub_BombieriVinogradov`, `Hyp_BV_SmoothDenomTwist θ` and the one open node `Hyp_ExpSumAP_MidHeight θ σ₀`. That node needs Vaughan's identity and the hybrid large sieve. I found no published theorem that matches it, so it is not a `Lit_` input.

**Imports the moderator asked for:**
- **Q12025** (R10841 merged into it): StructDecomp is in the tree as `Intake.Q12025`. It closes no node of row 4.4.
  - `Bridge.baseChar_highBoxPiece`: every nontrivial base character is a `HighBoxPiece`.
  - `Bridge.minL1MassB_baseChar_le_one`: such a character has ℓ¹-mass at most 1.
  - So the delivery's `HighBoxPiece` certificate does not give `S2_High`, even for d = 2.
- **Q11757**: in the tree as `Intake.Q11757`.
  - `specB1B5_tauK_sq_subpoly` proves the divisor bounds for our `SpecB1B5.tauK`.
  - `litMultLargeSieve_prim_of_concrete`: the large sieve is not a new input, because it follows from the tree's IK 7.13 hypothesis `Lit_MultLargeSieve_Concrete`.
  - `not_lit_shiu1980_repaired`: the delivered `Lit_Shiu1980_Repaired` is uninhabitable. No theorem uses it.

## 3. Intake (13:38Z standing duty)

`notes/duet/lean-E-1219/INTAKE-STATUS.tsv` has one line for each of the 1140 delivered IDs: 16 IN-TREE, 7 MERGED-INTO, 1117 REJECTED.

New modules:
- `Intake/Q11904`, `Q12025`, `Q11757`
- `Q11894` and `R10945`: P4 PureDigitCubeRest blocks
- `Q11767`: RealQuad col/res blocks
- `Q11190`: V36b blocks
- In CubeBox: `IntMCLow1_Q11915*` (frozen `DC.CubeSingle` for linear P) and `IntMCQD2_Q12275`

About 1000 rejections are Init-only certificates or serve no P1/P4 row. Most of these are BSD, PNP and YM, judged from their summaries, manifest verdicts, imports and a keyword scan. The others are duplicates, hollow results, or forms that are not frozen.
