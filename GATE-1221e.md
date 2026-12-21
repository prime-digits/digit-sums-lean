# GATE-1221e (lean/gate-1221e, from lean/gate-1221d 4b8035077; worktree ~/prime-digit-sums-lake/wt-gate-1221e)

Build: `lake build` in `proj/` rc 0, "Build completed successfully (20587 jobs)" (log: build.log.gz). Only `sorry` warnings in the whole build: frozen Spec files H1/Spec 5, H4/Spec 3, H4P/SpecHL 10, H1/Q13206/Spec 2 (all as in gate-1221d). `grep -w sorry` over the 23 new files: none.
Axioms: AuditGate1e.lean / audit.tsv: 252 theorems in the audited modules (192 of gate-1221d + 60 new), 0 non-standard (all within [propext, Classical.choice, Quot.sound]). No `axiom` declaration in any new file.
Byte identity: every file of the gate-1221d on-disk tree (proj/DigitSums, 1862 files; note gate-1221d's git commit tracks only 195 of them, the rest is untracked, so this gate cloned the on-disk tree with `cp -c`) is unchanged; added: 23 files; changed: proj/DigitSums.lean (+23 import lines).

## Brought in
| Source | Files | Theorems | Notes |
|---|---|---|---|
| lean/Q13198 @ be5e0bdae (tip), `B3PCFL13..L30` (18 files, copied from notes/duet/lean-E-1219/tree/DigitSums/H1/D1220/) | H1/D1220/B3PCFL13..L30 | 46 | `node_pcjump` (L29:30, `Node_PCJump b r C0`, no hypotheses); `node_pcfejer` (L30:12), `node_terminalR0` (L30:16), no hypotheses. B3PCFWin, L2..L12 are byte-identical to gate-1221d's copies. |
| lean/Q13191 | nothing new on the branch (tip 2fed4f3c2 = already in gate-1221d). Q13248 (Type II R3(a)) delivered files (out/gemini/Q13248/lean, 5 files) were taken: H1/SH/MellinGR1{LS,TypeII,Assembly,Exponents,L2} | 14 | `ls_block_r1`, `typeII_summed_w_r1`, `typeII_Fg_summed_r1_lit`, `typeII_exponents`, `paper_region_not_covered`, `holder_l2`, `typeII_exponents_l2`. Q13248 STATUS PARTIAL: arithmetic/range results and the r>R1 conductor restriction only; the double-l2 Type II is OPEN. |
| Q13206 | nothing new: out/gemini/Q13206/lean files (incl. HolderFin) are byte-identical to the copies in gate-1221d | 0 | Q13206 DONE; its Spec still has 2 sorry (frozen). |

## Key question: Paper 1 Fejer node
YES. `D1220.B3.node_pcfejer (b r C0) : Node_PCFejer b r C0` has no named hypothesis (it takes only b r C0); `#print axioms` = [propext, Classical.choice, Quot.sound]. Same for `node_pcjump` and `node_terminalR0`. (Q13198's own proof of node_pcjump; node_pcfejer = `node_pcfejer_of_jump` (B3PCFNodeD:68) applied to it.)
What it discharges in the Paper 1 ledger (notes/duet/lean-E-1219/LEAN-SPEC.tsv, row P1 1.2 (b3) "REDUCED ... Node_PerCylinder (r0-bounded form -> PCFejer, PCSubcaseA, PCSubcaseB)"):
- The PCFejer leg is discharged; with PCSubcaseA, PCSubcaseB already proved, the r0-bounded eq:per-cylinder (`Node_PerCylinderR0`, via `node_perCylinderR0_of_parts`) and `Node_TerminalR0` are now unconditional theorems.
- NOT discharged: (b3) as a whole stays REDUCED. `specB3_reduced'''` (B3Main:45) still takes `Node_StructDecomp`, `Node_SamplerTypeI` and `Node_PerCylinder` (the r0-uniform printed form); no theorem in the tree passes from `Node_TerminalR0` to `Node_Terminal`/`Node_PerCylinder` (needs r0 <= R0(b,r,d,eps) from Node_StructDecomp, the ledger's Duet D gate D1 remark). That wiring is the next gate/seat step. Rows (b2) (via (b3)), 1.1 P2 (via (b3)) and (b1) therefore do not change status here.
- No ledger status string was edited by me.

## Spec counts, RECOMPUTED (SpecCountA/B/C, SpecDischarge scripts of gate-1221d re-run on this tree; SROW lines and discharge scan diff-identical to gate-1221d)
- Paper 1: 19/33 numbered statements proved. Unchanged (no Paper 1 numbered statement is closed by this gate; (b3) is inside 1.2).
- Paper 4 original 17: 14/17 proved. Unchanged.
- Paper 4 v8: 6/12 proved. Unchanged.
- Frozen specs outside 33/17/12 as in gate-1221d (Q13206 collective-level and thresholds: sorry; Q13205 distinct-deg: reduced to two nodes).
Statement fidelity carried from the ledger, as in gate-1221d.

## Left out
Nothing: every module built. Q13191 v1 / older B3PCFStruct2: as in gate-1221d. Q13248's later R3(b)/Type I not delivered yet.
Not pushed anywhere. Branch lean/gate-1221e committed locally.
