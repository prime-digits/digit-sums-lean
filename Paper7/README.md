# Paper 7 in Lean 4 (lane P7)

All four Paper 7 targets are proved: `ReadB.rect_proved` (thm:rect), `ReadB.main_and_readb` (thm:main and cor:readb,
for the explicit language, with no remaining condition), `ReadB.density_proved` (thm:density, branching-program half)
and `ReadB.p7_targets` (all four together), in `ReadB/RectFinal.lean`.

- 42 files, about 9,800 lines; imports Mathlib only.
- `#print axioms` on every final theorem: `[propext, Classical.choice, Quot.sound]` (see `axioms.txt`).
  No `sorry`, `axiom` or `native_decide` in `ReadB/`.
- `ReadB/Spec.lean` holds the frozen statements; `SPEC-NOTES.md` matches them to the paper line by line.

Build (own toolchain, separate from the DigitSums tree at the repository root):

    cd Paper7 && lake exe cache get && lake build ReadB ReadB.Axioms
