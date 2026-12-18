# DigitSums — Lean 4 formalization for the digit-sums series

Lean `v4.37.0-rc1`, Mathlib `v4.37.0-rc1`.

## Build

    lake exe cache get
    lake build DigitSums.GateH1 DigitSums.GateH4

`GateH1` imports the 156 modules of the Paper 1 (H1) tree; `GateH4` imports the 303 modules of the Paper 4 (H4) tree. A clean-clone build of both completes with no errors (19,212 jobs, 18 Dec 2026).

## What is proved

Every theorem below has `#print axioms` = `[propext, Classical.choice, Quot.sound]`. Published results used in the papers enter as hypotheses of the theorems (Lean `Prop`s with exact source and number), never as axioms. `sorry` occurs only in frozen statement (`Spec`) files and in one unused lemma (`H4/IntPQC_eq9.lean`), on none of these theorems.

**Paper 1** (*No fixed-degree digit test detects primes*):
- `DigitSums.H1.headlineB6_of_weil` — Theorem 1.1(b6), the last-digit-phase and middle-digit-block bullets: level 4/9 over all moduli, prime moduli included. Hypothesis: Weil's bound for Kloosterman sums.
- In progress: part (a), parts (b1)–(b5), (b7), the small-denominator bullet of (b6), and the large-base corollary.

**Paper 4** (*Hardy–Littlewood for polynomial prime patterns*):
- `H4L.Final.integers`, `H4L.Final.primes`, `H4L.Final.gelfond` — the digit-sum bound for polynomial values (every degree, all five weights) and the residue law, with the scope stated in Section 6 of the paper.
- `H4P.HL.D.headline_of_nodes` — the Hardy–Littlewood theorem from its proof nodes. Nodes G7, R8 and R13 are proved. Nodes H0d and R9 reduce to one statement, `H4P.HL.E.R9f.ModelResidualD` (Steps 3–4 of the paper's transfer lemma), via `H4P.HL.E.R9f.r15ChildrenST_of_d`; its proof from Tao–Ziegler (Forum Math. Pi 2018) Theorem 2.6 is in progress. `H4P.HL.E.R9.ChiExists` is proved.

## Older files

Files under `DigitSums/` not imported by `GateH1` or `GateH4` are earlier developments; they are kept for reference and are not part of the claims above.
