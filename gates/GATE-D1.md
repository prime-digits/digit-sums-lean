# Duet D gate D1, 20 Dec 2026 (Paper 1 OPEN rows, round 1)

**Base:** public `prime-digits/digit-sums-lean` main `da5a718`, which is gate E7 (783 modules; equal to `duetE/lean-1219` 9de75312 on the gated modules).

**Toolchain:** `leanprover/lean4:v4.37.0-rc1`. Mathlib is 31ce06ea, prebuilt (release `lean-build-mathlib-31ce06ea`).

**Build:** `build.py` (Duet E's script, with only the lean path changed). Every module was compiled with `lean` directly against the prebuilt Mathlib oleans, starting from an empty build directory.
- Pass 1, base: 783 modules, ALL-COMPILED. The first run lost `H1A.Box` to a memory kill (rc −9). The rerun compiled it and its 60 dependents: 783/783, rc 0.
- Pass 2, D1: the 67 new modules under `DigitSums/H1/D1220/` (`GATE-MODULES-D1.txt`), compiled on top of pass 1. Result: 850/850, ALL-COMPILED. `GateD1Axioms.lean` was compiled after that.
- No existing module was edited. The new files are only in `tree/DigitSums/H1/D1220/` (68 files, 14,978 lines). `sources-md5-d1.txt` lists the exact sources.

**Audit:**
- `axioms-d1.txt`: 23 headline theorems, all `[propext, Classical.choice, Quot.sound]`.
- `axioms-all-d1-modules.txt`: 125 `#print axioms` lines from the module audits, all standard. No `sorryAx` anywhere.
- `scan.py` on D1220: FILES-WITH-HITS 0.
- Literature enters only as declared `Lit_…` hypotheses.

## Row status (LEAN-SPEC.tsv updated on this branch)

| Row | Status | Main theorem | Rests on |
|---|---|---|---|
| 1.2 (b2) | REDUCED | `D1220.B2.thm_level_signed_of_b3_pieces` | (b3); Node_StructDecomp; TypeIIPieces μ, λ (IITail, SignedHighII, IICellTriv, IITerminal). N♯, N_sm, N_I′⇐(b3) PROVED |
| 1.2 (b3) | REDUCED | `D1220.B3.specB3_reduced'''` | Node_StructDecomp; Node_SamplerTypeI; Node_PerCylinder (r₀-bounded form ⇐ PCFejer, PCSubcaseA, PCSubcaseB). Tail, cell, endpoint, s-tail PROVED |
| 4.4 struct-decomp | REDUCED (in the form (b2)/(b3) use) | `D1220.SD.node_structDecomp_of_descent` | Node_Descent = S1 (base-b descent, one-letter shape) + S2 (part (i)) |
| 4.2 base-endblock | REDUCED | `D1220.EB.base_endblock_of_char'` | row 4.3 only |
| 4.3 base-endblock-char | PARTIAL | `D1220.EB.rows_of_nodesM''` | the digital step eq:eb-digital-base is PROVED (`digitalConcrete`) and the minor arcs are concrete (`twist_le`); Freeze, aBound, Inner and MajorSplit are still on abstract data |
| 1.1 covering P2 | REDUCED | `CovP2.covering_P2_234_of_b123`, `covering_P2_v43_of_nodes` | (b1), (b2), (b3), cor:base (a) cells |
| 1.2 (b7) | REDUCED | `D1220.SB.spec_b7_faithful_of_nodes` | cor:small-base (b), (c) faithful |
| 7.2 small-base (b),(c) | PARTIAL | `D1220.SB.spec_b_of_node`, `spec_c_gf_of_node` | Node_FactorableLevel_b/c (Section 5 over Type-II-factorable moduli; the arithmetic half PROVED) |
| 1.5 real-quad | REDUCED | `RQ.thm_real_quad_assembly` | Lit_Leng (arXiv 2212.09635v3 Thm 2, read); N_passes, N_boxCS, N_siegelRough, N_roughZQ |
| A.1, C.1, C.2 | OPEN | A.1 and rq-col are stated | rq-res cannot be stated as frozen |

## Spec and paper findings (v4.3 line numbers)
1. **Covering P2, clause 1.** The frozen spec has envelope exp(−c n^{1/3}), but v4.3 l.69 has Z(n) = n^{1/4}/(log 2n)^{7/4}. The frozen clause is stronger than the paper. A corrected statement is `Spec_thm_covering_P2_q1_v43`.
2. **(b7).** Frozen Spec 4 is weaker than (c) at l.2496–2513, because it omits (q,b) > 1. A faithful (c) and (b7) are added as `Spec_c_gf` and `Spec_b7_faithful`.
3. **Real-quad.** `App1219.RealQuadTransfer.thm_real_quad_full_wire_into_v36a` is vacuous: its hypothesis `hSiegelRough` is false (counterexample χ ≡ 1, σ = 1 − 1/n²). The exceptional character is not defined (l.200, l.2754). prop:rq-res uses undefined objects (l.2743–2745).
4. **r₀.** The eq:per-cylinder constants depend on r₀ (l.1894, l.1898, l.1917, l.1960), but l.1879 says C₆ = C₆(b,r,C₀). r₀ | R₀(b,r,d,ε) does follow from l.877–882, l.856 and l.623–627, but it is not stated in (ii).
5. **struct-decomp (i).** The frozen (i) gives one cyclic U^{s*} norm, while Section 5 uses Cartesian box norms of tables. The bad part comes as a probability, but a deterministic cellwise bound is needed. The count n^{0.4} is too weak (finding 22).
6. **base-endblock.**
   - l.1423: the twisted minor arc is a missing step. It is closed here by Gauss sums (`twist_le`, `shift_minor`), at P^{-1/4}.
   - l.1474: needs "real primitive χ has q ≤ 8 rad q", which is not stated.
   - l.1445: the shared window works under SameInterior.
7. **A.1.** It is stated for unit cylinders but applied to non-unit ones (l.1357, l.1359, l.2053–2065).
8. **Minor.**
   - l.1865: the endpoint cells need depth l, not l′ = 0.
   - l.2025: τ₅ suffices where τ₉ is written.
   - l.2029–2031: the small-n range is left implicit.
