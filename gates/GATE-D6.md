# Duet D gate D6, 20 Dec 2026 (moderator orders 20:13Z–20:44Z)

**Base:** gate D5, commit `2db282b1`, 1182 modules.

**Gate build:**
- Root: a separate `d1220-gate6`, with the D5 build hard-linked in.
- Every D6 change is a new file; no existing source was edited.
- **Result: 1208/1208 modules, ALL-COMPILED** (`GATE-MODULES-D6.txt`): D5's 1182, plus 25 new modules, plus `GateD6Axioms`.

**Audit:**
- `axioms-d6.txt`: 24 headline theorems, all on `[propext, Classical.choice, Quot.sound]`. This covers `GateD6Axioms` and `H4P.SpecD5.AuditD5`.
- `scan.py` on the 26 new files: FILES-WITH-HITS 0.
- `audit_nosorry.sh --allow-known` over 1203 modules: **AUDIT-ALL PASS**. The 50 stubs and 28 known names are the same as before.
- `sources-md5-d6.txt`: the committed sources are the compiled ones.

**Row count:** the P1 count is 18/33 and the P4 count is 14/17, both unchanged. The 12 newly frozen Paper 4 statements are new rows (`LEAN-SPEC-D5.tsv`): 1 REDUCED, 11 OPEN.

## 1. Paper 4 d = 2 pairs: rows 1.3, 1.4 and 4.1 rest on one node

- **`IntMCPQ.mixedHarmMCPQ_holds`** and **`eq9MCPQ_holds`** are PROVED (IntMCPQ8_*).
  - The public pair Fourier/eq5quad machinery is reused.
  - The offset only moves the corner of the moved step.
  - That shift is absorbed because `Q2.jw` does not depend on x (`jw_const`).
- `IntMCLow3.ur_uniform_of_deg2PairWinOpen` (and the other two rows) now assume only `Deg2PairWinOpen`, i.e. `BlockDelMCPQwin` for every b, q ≥ 2 and u > 0.
- `blockDelMCPQwin_iff_winPow` (for GammaOK γ): the node is equivalent to a per-sample power saving in L on the window (`WinPowMCPQ`).
- `glued_not_controlled`: a single-label cube bound cannot supply that saving per sample.

**QUESTION on the §8 answer (Q12583/Q12594).** The answer does not carry over to the Lean corner family. See `IntMCPQA_Struct.lean` and the script `mcpqa_struct_check.py`.

- **What σ is in Lean.** In `IdGapNZ`, σ_ι = ρ ι − ρ lab0, where ρ = `cornerOff s` and s is the Fejér offset vector in `MCPair`. That vector ranges over every `NonDeg s` with |s_j| ≤ X^η.
  - σ is fixed before the sample.
  - σ does not depend on M.
  - So b^{a_min}·M ∣ σ is not available.
- **Where the paper's σ_i sits in Lean.** The paper's σ_i = Σ q_h Δ_{i,h} is the path displacement z_ω − z_0. In Lean those are the ω ≠ 0 corners, which `pass9PPQ` already tests (the F4 test, now proved). They are not the window.
- **Size alone does not exclude the window.** `IdGapNZ` is a distance to the nearest integer, so a large |2a₂k₁²σ| does not by itself take a sample out of the window.
  - `not_IdGapNZ_of_struct`: a structured σ = b^a·M·Δ with b^{B−a} ∣ M is in the window at every k₁.
- **The window is not empty for allowed offsets.** `kbox_window_bin`: the admissible offset s = (1, 2, 4, …) (`famOKP_bin`, `nonDeg_bin`) gives σ = 1. The whole k₁ box is then in the window once 8|a₂|K² < Y^{-1/4}b^B, and Prop. `box` needs every K ≥ X^ε.
- **What this means.** The App. G corner family (MCPair with Fejér offsets) is not the paper's route. The paper inserts the dual functions through y-shifts (`lem:dual-insert`), and `PureDigitCubeRestMC` was E's choice of intermediate node, not a frozen statement.
  - So the rows may be better closed by formalizing `lem:dual-insert` at the terminal corners directly, bypassing `MCPair` at d = 2.
  - Whether `BlockDelMCPQwin` is true is unknown; numerically the full mean is about Y^{-1/2}.
  - **Does the moderator or the paper agree with switching the d = 2 pair part to the dual-insert route?**

## 2. D5b: Paper 4 freeze (v8.0 source from `fold-inputs-1220`)

**Frozen statements.** All 12 are frozen as `def … : Prop` in `H4P.SpecD5`:
- `Window.lean`: `Spec_thm_window_autocorr`, `Spec_thm_short_typeI`, `Spec_cor_typeI_bilinear`.
- `Joint.lean`: `Spec_thm_lms_all_scales`, `Spec_prop_certified`, `Spec_thm_joint`, `Spec_thm_joint_headline`.
- `AppM.lean`: `Spec_lem_sublattice_l1`, `Spec_thm_k3_dual_axis`, `Spec_thm_quad_type2`, `Spec_cor_quad_type2_short`, `Spec_thm_carry_contraction`.
- Literature inputs: `Lit_Alp26_GRH`, `Lit_MRT19_Prop3_4`. The MRT19 text was not available, so it is the paper's own restatement and needs a verbatim quote (Q-J5).
- `FROZEN-P4-D5.md` gives, for each label, the TeX verbatim (sha256), the Lean name, every reading choice and the status. `LEAN-SPEC-D5.tsv` has the rows.

**QUESTIONS (details in FROZEN-P4-D5.md):**
- **Q-M10 (substantive): the last clause of `thm:carry-contraction` is false as written.** With K = b^W and φ = 0, every Kt/b^W is an integer, so D_S = 1 and the D_S-sum is 1, not ≪ S^{-κ}. "When KS ≤ b^W" should govern the whole sentence. The frozen spec follows the text, so this row cannot close until the text is fixed.
- Q0: confirm that v8.1 changes none of the 12 statements; I froze from v8.0.
- Minor reading questions: Q-W1–W6, Q-J1–J3, Q-J5, Q-M1–M9.

**Closures:**
- `thm:window-autocorr`: OPEN.
  - Proved: `lem:appJ-sup` (all three inequalities), `lem:appJ-lin` (all Q ∈ ℤ[x]), `lem:appJ-top`, `lem:appJ-mult`(a).
  - Open: `lem:appJ-diff`, `lem:appJ-mult`(b), `lem:appJ-transfer`, `prop:appJ-var`, and the assembly.
- `thm:short-typeI`: REDUCED to `thm:window-autocorr` (`ShortTypeIRed.short_typeI_of_window_autocorr`).
- The other ten: frozen, OPEN.
- Q12476 (the app's window-autocorrelation Lean) is not on `lean-intake` yet.

## 3. Intake

- **R10947** is IN-TREE as `Intake.R10947`. It serves no Paper 1 row.
  - Its repair changed only the Kuznetsov input: `E_main` became a parameter.
  - SeatU is still empty (`seatU_trivial`).
  - Kuznetsov holds for every V once `E_main` is chosen (`kuznetsov_inhabited_every_V`).
  - BoundU is not discharged.
  - So the delivery's "all vacuities repaired" is not borne out.
  - Q12360's SeatU discharge carries over only from its σ = 2 envelope (`seatU_of_sigma_two_q12360`).
- 31 other deliveries: REJECTED. 5 H4 pending the D5 freeze, 8 certificates, 3 P7, 15 BSD/PNP/YM.
- `INTAKE-STATUS.tsv`: all 1379 IDs answered: 22 IN-TREE, 8 MERGED-INTO, 1349 REJECTED.
