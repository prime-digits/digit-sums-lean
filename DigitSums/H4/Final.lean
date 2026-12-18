import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.PairLinear
import DigitSums.H4.PairChain
import DigitSums.H4.QuadChain

/-!
# Final (Q8010b): `H4.Spec.primes` and `H4.Spec.gelfond` in full

The pair estimate for every `P`: degree 1 is `H4.pair_linear` (PR "Linear polynomials"),
degree 2 is `pairEst_quad`, degree `≥ 3` is `pairEst_deg3`. With `QuadChain` (single estimate
for quadratics) the residual reductions close both frozen statements.
-/

namespace H4.Final

theorem pairEst_all (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (u : ℝ)
    (hu : 0 < u) : PairEst b P γ u := by
  rcases (show P.natDegree = 1 ∨ 2 ≤ P.natDegree by omega) with h | h
  · exact pair_linear b hb P h hlead γ hγ u hu
  · exact pairEst_ge2 b hb P h hlead γ hγ u hu

/-- `H4.Spec.primes`, exactly the frozen statement. -/
theorem primes : type_of% @H4.Spec.primes :=
  fun w => primesBound_of_pair pairEst_all w

/-- `H4.Spec.gelfond`, exactly the frozen statement. -/
theorem gelfond : type_of% @H4.Spec.gelfond :=
  gelfond_of_pair pairEst_all

end H4.Final

#print axioms H4.Final.pairEst_all
#print axioms H4.Final.primes
#print axioms H4.Final.gelfond
