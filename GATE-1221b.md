# GATE-1221b (lean/gate-1221b, from lean/gate-1221a b68a62187)

Build: `lake build` in `proj/` rc 0, "Build completed successfully (20191 jobs)" (log: logs1b/build.log). Job count is lower than gate-1221a's 21527 because that figure came from a different run configuration; every registered module built.
Rule 2: 0 sorry in all 94 brought-in modules (the only `sorry` warnings in the build are the pre-existing frozen files H1/Spec, H4/Spec, H4P/SpecHL, unchanged).
Rule 3: `logs1b/AuditGate1b.lean` (collectAxioms over every theorem of the 94 modules): 1700 theorems, 0 with non-standard axioms (all [propext, Classical.choice, Quot.sound]); per-theorem rows in logs1b/audit.tsv. No new `axiom` declarations.
Rule 4: every .lean file of gate-1221a is byte-identical here except proj/DigitSums.lean (94 import lines appended). No Spec file changed.

| Module group (proj/DigitSums/...) | Source branch @ commit | Files / thms | Headline theorems | Named hypotheses still used | Serves |
|---|---|---|---|---|---|
| H1/D1220/Q12912/{CompositeBias,CompositeSchmidt,Linked7,PeelStage,PeelIterate,Stage2}, +2 | Q13080 @ ee94d98b4 (contains Q12912 and Q13049; Q12912/Q13049 not merged separately, files identical) | 8 / 607 | composite_bias_to_uniform_rank, peel_stage, stage_crt, iterate_peel_poly, cubic_box_sum_to_quadratic_poly | none | Paper 1 |
| H1/D1220/B3{Fejer,PCF*,SubcaseB,SubcaseBCore} (13 files, copied from duet tree to proj) | Q13077 @ cb5b610df (contains Q12911) | 13 / 150 | B3PCFDigit.digit_mass, PCF-4 product expansion | Node_PCFejer, Node_PCSubcaseB, Node_TerminalR0 | Paper 1 |
| H1/SH/{BlockMellinW,MellinShift,TypeIIFsm,VaughanFsm}, H1/PrimitiveReduction | Q13050 @ 4b3a6adf7 | 5 / 27 | block_mellin_w | none | Paper 1 |
| H1/{AFEConvexity,GammaCritLine,GammaEdgeRatio} | Q13091 @ ba6f7d9d1 (contains Q13051) | 3 / 9 | Gamma(1+iy) edge bound, |Gamma(1/2+iy)|^2=pi/cosh(pi y) | Lit_DirichletConvexity | Paper 1 |
| Intake/Q12375/{StructDecomp,Witness} | Q13089 @ 1e508095b | 2 / 486 | StructDecomp Sections 30-33, non-vacuity Witness | none | Paper 1 |
| H4P/SpecD5/Sublat* (16) | Q13048 @ 1980fd590 | 16 / 155 | spec_lem_sublattice_l1 : Spec_lem_sublattice_l1 (frozen AppM spec, both parts, unconditional); cor:shifted-sublattice-contraction | none (Spec_lem_sublattice_l1 is the proved statement) | Paper 4 |
| H4P/SpecD5/N36_* (14) | Q13044 @ 2577438d3 | 14 / 36 | N3.6 lem:selberg: Gaussian Gallagher, core_int | Lit_Dav00_Ch16_17_19_explicit, Lit_Dav00_Ch20_psi_GRH | Paper 4 |
| H4P/SpecD5/S3_* (7) | Q13046 @ f3e9c9805 | 7 / 32 | lms_all_scales_of_step3 : Spec_thm_lms_all_scales | Step3Node, Lit_Alp26_GRH | Paper 4 |
| H4P/SpecD5/N35_{Minkowski,Riesz,RieszAlg,Sampling} | Q13108 @ fb4f1cd39 (supersedes Q13043 for N3.5) | 4 / 47 | lem_sampling_uncond, riesz_formula | none (Lit_Zyg02_LpBernstein discharged) | Paper 4 |
| H4P/SpecD5/N38_{Arc,Ramanujan,GaussBound} | Q13045 @ e76efc37b | 3 / 28 | GaussTrivial, GaussBound, arc_lemma_of_selberg | SelbergNode | Paper 4 |
| H4P/SpecD5/Six{Spec,Elem,Reduce,Norm} | Q13047 @ c9a40f08b | 4 / 23 | lsNorm_le_meanSq, six reductions | Spec_six_start, Spec_six_start_abs, Spec_six_mark (as reduction targets) | Paper 4 |
| H4P/Q13060/{Spec,Entropy,Counting,SingSeries,Assembly,All} | Q13060 @ 2485e8a89 | 6 / 47 | thm:all-d-popular-dig, lem:cfh-stable, cor:all-d-dig-equiv rows | Lit_CFH11 | Paper 4 |
| H4/IntPQUniformBlock{Ext,ExtGlue,GlueAvg}, H4P/HL/UR/CubeBox/DualIns4_GlueFejer2 (+GlueFejer) | Q12983 @ 1a850bc81 | 5 / 25 | tmeanExt_sq_le | none | Paper 4 |
| H4P/HL/UR/CubeBox/DualIns4_{DeleteGlue,FejerTerm,StepsGlue,T9Glue} | Q13078 @ 421f60cd1 (DualIns4_GlueFejer identical to Q12983's) | 4 / 28 | delete_GG, uniform_GG | none | Paper 4 |

## Left out / not separately merged
- Q12911, Q12912, Q13049, Q13051: contained in Q13077, Q13080, Q13080, Q13091 respectively.
- Q13043: superseded by Q13108 (as instructed).
- Q12909, Q12910, Q12913, Q12955, Q12956, Q12957, Q12960, Q12961, Q12999: not on the candidate list; not examined beyond branch listing (Q12960/Q12961 content is in Q13050). NEXT gate.
- Live run at start: only claude-Q13119 (not a candidate); no candidate branch was skipped as live.
