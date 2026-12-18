import Mathlib
import DigitSums.H1.RedMPBCh

/-!
# `prop:both` from `WeilKloosterman`

`propBothCore_holds` closes `B17.propBothCore` through `B17C.core_of_sample` and
`B17C.sampleCore_holds` (files `RedMPBCa` to `RedMPBCh`); `prop_both` then follows from
the frozen reduction `B17.prop_both_of_core`. `WeilKloosterman` enters only as the
hypothesis `hW`.
-/

noncomputable section

namespace DigitSums.H1.RedM

/-- **The core estimate of `prop:both`**, from Weil's Kloosterman bound. -/
theorem propBothCore_holds (hW : RedM.WeilKloosterman) : B17.propBothCore :=
  B17C.core_of_sample (B17C.sampleCore_holds hW)

/-- **Proposition `prop:both`**, from Weil's Kloosterman bound. -/
theorem prop_both (hW : RedM.WeilKloosterman) : RedM.propBothStatement :=
  B17.prop_both_of_core (propBothCore_holds hW)

end DigitSums.H1.RedM

#print axioms DigitSums.H1.RedM.prop_both
