import Mathlib
import DigitSums.H1A.SignedELiouMinorAP
import DigitSums.H1A.SigDescOdd
/-!
# v4.3 `thm:main`(iii) down to the two signed samplers (`SignedELiouPartIII`)

Both signed letter reductions are now proved (`signedLetterReduction_mob`,
`signedLetterReduction_liou`), and the signed descent is proved (`SigDesc`), so part (iii)
needs only the published inputs, [TZ] Thm 1.11 and the signed samplers for `μ` and `λ`.
-/

namespace SignedE

open DigitSums.H1A.Spec

/-- **v4.3 `thm:main`(iii)** from the published inputs, [TZ] Thm 1.11 and the two signed
samplers. -/
theorem part_iii_of_samplers (hin : GapLetter.Inputs)
    (htz : SignedLetter.TaoZiegler12_ICG_F2)
    (hsμ : signedSampler weightMob) (hsL : signedSampler weightLiouville) :
    ThmMainV43.part_iii :=
  SigDesc.part_iii_of_sampler_reduction hin htz hsμ signedLetterReduction_mob hsL
    signedLetterReduction_liou

end SignedE

#print axioms SignedE.part_iii_of_samplers
