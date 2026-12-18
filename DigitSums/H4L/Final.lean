import Mathlib
import DigitSums.H4L.Main
import DigitSums.H4L.PQMixedHarm

/-!
# H4L Final (Q10117): the three frozen `H4L.Spec` statements, no hypotheses
-/

namespace H4L.Final

theorem integers : type_of% @H4L.Spec.integers := H4L.Main.integers
theorem primes : type_of% @H4L.Spec.primes := H4L.Main.primes_of_harm H4L.PQ.mixed_harm
theorem gelfond : type_of% @H4L.Spec.gelfond := H4L.Main.gelfond_of_harm H4L.PQ.mixed_harm

end H4L.Final

#print axioms H4L.Final.integers
#print axioms H4L.Final.primes
#print axioms H4L.Final.gelfond
