import Mathlib
import DigitSums.H1A.LetterRedMain
import DigitSums.H1A.LetterRedMinorE
/-!
# `LetterReduction` proved; `thm:main` from the published inputs

* `LetterRed.minorAPBound_proved` (LetterRedMinorE): the short-interval minor-arc bound for `Λ` on a
  progression (Vaughan's identity; Type I with `α₁ = qθ`, Type II with `α₂ = q²θ`).
* `letterReduction_proved : GapLetter.LetterReduction` — the elementary reduction of the one-letter
  estimate of Paper 1 v4.3 (`prop:gap`) to the box estimate `GapLetter.BoxMajorBound`.
* `thm_main_final : GapLetter.Inputs → Spec.thm_main`.
-/

namespace LetterRed

theorem letterReduction_proved : GapLetter.LetterReduction :=
  letterReduction_of_minor minorAPBound_proved

theorem thm_main_final (hin : GapLetter.Inputs) : DigitSums.H1A.Spec.thm_main :=
  thm_main_of_minor hin minorAPBound_proved

end LetterRed

#print axioms LetterRed.minorAPBound_proved
#print axioms LetterRed.letterReduction_proved
#print axioms LetterRed.thm_main_final
