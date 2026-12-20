import Mathlib
import DigitSums.H1A.SignedESampler
import DigitSums.H1A.SigDescOdd
import DigitSums.H1A.SignedEMobMinorAP
/-!
# v4.3 `thm:main`(iii) after the `μ` sampler (`SignedESamplerPart`)

With `signedSampler_mob` (this thread), `signedLetterReduction_mob` (thread siglr) and the proved
signed descent (thread sigdesc), part (iii) needs, besides `GapLetter.Inputs` and [TZ] Thm 1.11,
only the two `λ` nodes: the collected bilinear bound `SignedCollected weightLiouville` (which gives
`signedSampler weightLiouville`) and the minor-arc bound `SignedMinorAPBound weightLiouville`
(which gives `SignedLetterReduction weightLiouville`).
-/

namespace SignedE

open DigitSums.H1A.Spec

theorem part_iii_of_liou (hin : GapLetter.Inputs) (htz : SignedLetter.TaoZiegler12_ICG_F2)
    (hcolL : SignedCollected weightLiouville) (hrL : SignedLetterReduction weightLiouville) :
    ThmMainV43.part_iii :=
  SigDesc.part_iii_of_sampler_reduction hin htz signedSampler_mob signedLetterReduction_mob
    (signedSampler_liou_of_collected hcolL) hrL

/-- **v4.3 `thm:main`(iii)** from the published inputs, [TZ] Thm 1.11 and the two open `λ` nodes. -/
theorem part_iii_of_liou_nodes (hin : GapLetter.Inputs) (htz : SignedLetter.TaoZiegler12_ICG_F2)
    (hcolL : SignedCollected weightLiouville) (hminL : SignedMinorAPBound weightLiouville) :
    ThmMainV43.part_iii :=
  part_iii_of_liou hin htz hcolL (signedLetterReduction_of_minor abs_weightLiouville_le hminL)

end SignedE

#print axioms SignedE.part_iii_of_liou
#print axioms SignedE.part_iii_of_liou_nodes
