import Mathlib
import DigitSums.H1A.SignedECollLiou
import DigitSums.H1A.SignedESampler
import DigitSums.H1A.SignedELiouPartIII
/-!
# v4.3 `thm:main`(iii) from the published inputs and [TZ] Thm 1.11 (`SignedECollLiouPart`)

With `collected_liou : SignedCollected weightLiouville` (this thread), the signed sampler for `λ`
is proved (`signedSampler_liou`), and `part_iii_of_samplers` (both signed letter reductions and the
signed descent proved) gives v4.3 `thm:main`(iii) from `GapLetter.Inputs` and
`SignedLetter.TaoZiegler12_ICG_F2` only.
-/

namespace SignedE

open DigitSums.H1A.Spec

/-- **The signed sampler for `λ`.** -/
theorem signedSampler_liou : signedSampler weightLiouville :=
  signedSampler_liou_of_collected collected_liou

/-- **v4.3 `thm:main`(iii)** from `GapLetter.Inputs` (MV07 Thm 12.12, RvM local count, Montgomery
1969 Thm 1, Iwaniec 1974 Thm 2, Ford 2002 Thm 5) and Tao–Ziegler 2012 Thm 1.11. -/
theorem part_iii_final (hin : GapLetter.Inputs) (htz : SignedLetter.TaoZiegler12_ICG_F2) :
    ThmMainV43.part_iii :=
  part_iii_of_samplers hin htz signedSampler_mob signedSampler_liou

end SignedE

#print axioms SignedE.collected_liou
#print axioms SignedE.signedSampler_liou
#print axioms SignedE.part_iii_final
