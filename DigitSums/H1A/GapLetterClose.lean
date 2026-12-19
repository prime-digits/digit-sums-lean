import Mathlib
import DigitSums.H1A.GapClose
import DigitSums.H1A.GapLetterBox
import DigitSums.H1A.GapLetterGap
/-!
# Closing `thm:main` from the published inputs: what is proved and what remains

Proved from `GapLetter.Inputs` (all published, see `GapLetterInputs.lean`):
* `GapLetter.major_arc` — primes in short intervals, all characters mod `2^k`;
* `GapLetter.box_major` — v4.3's "one denominator small" box estimate for `Λ − 2·1_odd`,
  periodic 2-power weights and slow twists (`BoxMajorBound` below is its statement).

Proved elementarily: `GapLetter.small_denominator_two_power` (two Dirichlet approximations and the
`S`-free gap, with the additive twist absorbed when the gap is chosen above `u = ⌊17n/25⌋`).

Remaining (open, elementary — no further analytic input): `LetterReduction`, i.e. v4.3's
reduction of the one-letter estimate to the box estimate:
Fejér smoothing of the Walsh factors (ll. 905–920), the dichotomy by two Dirichlet
approximations (ll. 922–936, arithmetic core proved here), the minor-arc Vaughan bilinear
estimates on progressions mod `2^l` in top cells (ll. 938–956), boxes and summation over cells.
-/

namespace GapLetter

open Finset

/-- Statement of `box_major` (the analytic output used by the one-letter estimate). -/
def BoxMajorBound : Prop :=
  ∃ c > (0 : ℝ), ∃ (C : ℝ) (D : ℕ), ∀ (j X Y : ℕ) (h0 : ℕ → ℂ) (β : ℝ), 1 ≤ j →
    Real.exp 200 ≤ X → (2 : ℝ) ^ j ≤ (X : ℝ) ^ (1 / 100 : ℝ) →
    (X : ℝ) ^ (999 / 1000 : ℝ) ≤ Y → Y ≤ X →
    (∀ m, h0 (m + 2 ^ j) = h0 m) → (∀ m, ‖h0 m‖ ≤ 1) → |β| * Y ≤ 1 →
    ‖∑ m ∈ Ico (X + 1) (X + 1 + Y), ((DigitSums.H1A.InternalSpecs.weightDn m : ℝ) : ℂ) * h0 m *
        DigitSums.H1A.Spec.eC (β * m)‖ ≤
      C * Y * Real.log X ^ D *
        ((X : ℝ) ^ (-(1 / 1000) : ℝ) + Real.exp (-(c * Real.log X / Xz (Real.log X))))

theorem boxMajorBound_of_inputs (hin : Inputs) : BoxMajorBound := box_major hin

/-- **Open node (elementary).**  v4.3's one-letter reduction: the box estimate implies the
v4.3-faithful gap node (with the descent's twist). -/
def LetterReduction : Prop := BoxMajorBound → GapClose.prop_gap_v43

theorem prop_gap_v43_of_inputs (hin : Inputs) (hred : LetterReduction) :
    GapClose.prop_gap_v43 :=
  hred (boxMajorBound_of_inputs hin)

/-- `thm:main` (Spec) from the published inputs and the elementary open node. -/
theorem thm_main_from_inputs (hin : Inputs) (hred : LetterReduction) :
    DigitSums.H1A.Spec.thm_main :=
  GapClose.thm_main_of_gap_v43 (prop_gap_v43_of_inputs hin hred)

/-- v4.3 `thm:main`(i) from the published inputs and the elementary open node. -/
theorem part_i_from_inputs (hin : Inputs) (hred : LetterReduction) : ThmMainV43.part_i :=
  GapClose.part_i_of_gap_v43 (prop_gap_v43_of_inputs hin hred)

end GapLetter

#print axioms GapLetter.boxMajorBound_of_inputs
#print axioms GapLetter.thm_main_from_inputs
#print axioms GapLetter.part_i_from_inputs
