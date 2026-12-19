import Mathlib
import DigitSums.H1A.LetterRedProved
import DigitSums.H1A.ThmMainParts
import DigitSums.H1A.SignedLetterGowers
import DigitSums.H1A.SignedLetterParity
/-!
# v4.3 `thm:main`: parts (i), (ii) from the published inputs; part (iii) reduced (`ThmMainPartsFinal`)

* `part_i_from_inputs : GapLetter.Inputs → ThmMainV43.part_i` (via `LetterRed.thm_main_final`).
* `part_ii_from_inputs : GapLetter.Inputs → ∀ d ≥ 1, ThmMainV43.unweighted d` — **closed**.
* `part_iii_of_odd` : part (iii) (= `Spec.thm_signed`) from [TZ] (`SignedLetter.TaoZiegler12_ICG_F2`)
  and the odd-`m` interval bounds `SignedLetter.oddInterval weightMob`,
  `SignedLetter.oddInterval weightLiouville` — these two are **open** (see the report: they need the
  signed sampler and the signed one-letter estimate of v4.3 ll. 1001–1111).
* `thm_main_v43_of_odd` : the whole corollary from the same data.
-/

namespace ThmMainPartsFinal

open DigitSums.H1A.Spec

theorem part_i_from_inputs (hin : GapLetter.Inputs) : ThmMainV43.part_i :=
  ThmMainV43.part_i_of_spec (LetterRed.thm_main_final hin)

/-- **v4.3 `thm:main`(ii), from the published inputs.** -/
theorem part_ii_from_inputs (hin : GapLetter.Inputs) :
    ∀ d : ℕ, 1 ≤ d → ThmMainV43.unweighted d :=
  fun d hd => ThmMainParts.unweighted_of_thm_main (LetterRed.thm_main_final hin) d hd

/-- v4.3 `thm:main`(iii) from [TZ] and the two (open) odd-part interval bounds. -/
theorem part_iii_of_odd (htz : SignedLetter.TaoZiegler12_ICG_F2)
    (hμ : SignedLetter.oddInterval weightMob) (hlam : SignedLetter.oddInterval weightLiouville) :
    ThmMainV43.part_iii :=
  SignedLetter.thm_signed_of_interval htz (SignedLetter.interval_of_odd hμ hlam)

/-- v4.3 `thm:main` (all three parts) from the published inputs, [TZ], and the two (open)
odd-part interval bounds for `μ`, `λ`. -/
theorem thm_main_v43_of_odd (hin : GapLetter.Inputs) (htz : SignedLetter.TaoZiegler12_ICG_F2)
    (hμ : SignedLetter.oddInterval weightMob) (hlam : SignedLetter.oddInterval weightLiouville) :
    ThmMainV43.thm_main_v43 :=
  ⟨part_i_from_inputs hin, part_ii_from_inputs hin, part_iii_of_odd htz hμ hlam⟩

end ThmMainPartsFinal

#print axioms ThmMainPartsFinal.part_i_from_inputs
#print axioms ThmMainPartsFinal.part_ii_from_inputs
#print axioms ThmMainPartsFinal.part_iii_of_odd
#print axioms ThmMainPartsFinal.thm_main_v43_of_odd
