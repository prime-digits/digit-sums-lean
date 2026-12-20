import Mathlib
import DigitSums.H1.D1220.EBArcsUnit
import DigitSums.H1.D1220.EBDigitalProof

/-!
# D1220.EB — rows 4.2/4.3 with the digital node discharged

`Node_DigitalConcrete b r0` is now a theorem for `b ≥ 2` (`digitalConcrete`), so the rows
reduce to `NodesHypM'` alone (minor arcs concrete; Freeze, aBound, Inner, MajorSplit still on
abstract `CMData`; LeafGood, BadConductor Lit-based).
-/

namespace D1220.EB

/-- **Rows 4.3 and 4.2 from `NodesHypM'` alone.** -/
theorem rows_of_nodesM'' (h : NodesHypM') : Spec_BaseEndblockChar ∧ Spec_BaseEndblock :=
  rows_of_nodesM' (fun _ r0 hb => digitalConcrete hb r0) h

end D1220.EB

#print axioms D1220.EB.digitalConcrete
#print axioms D1220.EB.base_digits_ii_fam
#print axioms D1220.EB.rows_of_nodesM''
