import Mathlib
import DigitSums.H1.RedMPropBothCore
import DigitSums.H1.MiddleBlock

/-!
Paper 1 v3.0, Theorem 1 clause (b6), in the frozen form `SpecHeadline.headlineB6`
(md5 894b28b61197def5693e3cf962822ddf), assuming only Weil's bound for Kloosterman sums
(`RedM.WeilKloosterman`; Input: Weil 1948, statement as Iwaniec-Kowalski Cor. 11.12).
-/

namespace DigitSums.H1

theorem headlineB6_of_weil (hW : RedM.WeilKloosterman) : SpecHeadline.headlineB6 :=
  MiddleBlock.headlineB6_of (RedM.prop_both hW)

end DigitSums.H1

#print axioms DigitSums.H1.headlineB6_of_weil
