import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.GelfondOfPrimes
import DigitSums.H4.SingleLinear
import DigitSums.H4.PrimesAssemblyD
import DigitSums.H4.IntervalAll

/-!
# Residual (Q8010b): exactly what still separates `Spec.primes` / `Spec.gelfond` from a proof

Sorry-free. The full frozen statements follow from two families of analytic inputs:
* the pair estimate `PairEst` for every `P` (PR "The required average", second bullet);
* the single estimate `SingleEstD` for QUADRATIC `P` only (degree 1: `single_linear_D`,
  degree `≥ 3`: `single_deg3`, both proved).
-/

open Finset

namespace H4

/-- the single estimate for every degree, given it for quadratics. -/
theorem single_all_of_quadratic
    (hS2 : ∀ (b : ℕ) (_ : 2 ≤ b) (P : Polynomial ℤ) (_ : P.natDegree = 2) (_ : 0 < P.leadingCoeff)
      (γ : ℝ) (_ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ), ∃ u₀ : ℝ, 0 < u₀ ∧ SingleEstD b P γ u₀ D)
    (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ SingleEstD b P γ u₀ D := by
  rcases (show P.natDegree = 1 ∨ P.natDegree = 2 ∨ 3 ≤ P.natDegree by omega) with h | h | h
  · exact single_linear_D b hb P h hlead γ hγ D
  · exact hS2 b hb P h hlead γ hγ D
  · exact single_deg3 b hb P h hlead γ hγ D

/-- `H4.Spec.primes` (every weight) from the pair estimate and the quadratic single estimate. -/
theorem primesBound_of_residual
    (hPair : ∀ (b : ℕ) (_ : 2 ≤ b) (P : Polynomial ℤ) (_ : 1 ≤ P.natDegree) (_ : 0 < P.leadingCoeff)
      (γ : ℝ) (_ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (u : ℝ) (_ : 0 < u), PairEst b P γ u)
    (hS2 : ∀ (b : ℕ) (_ : 2 ≤ b) (P : Polynomial ℤ) (_ : P.natDegree = 2) (_ : 0 < P.leadingCoeff)
      (γ : ℝ) (_ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ), ∃ u₀ : ℝ, 0 < u₀ ∧ SingleEstD b P γ u₀ D)
    (w : Spec.Weight) : PrimesBound w :=
  fun b hb P hd hlead γ hγ D =>
    primes_of_single_pair_D b hb P hd hlead γ D
      (single_all_of_quadratic hS2 b hb P hd hlead γ hγ D) (hPair b hb P hd hlead γ hγ) w

/-- `H4.Spec.gelfond` (both halves, every `P`) from the same two inputs. -/
theorem gelfond_of_residual
    (hPair : ∀ (b : ℕ) (_ : 2 ≤ b) (P : Polynomial ℤ) (_ : 1 ≤ P.natDegree) (_ : 0 < P.leadingCoeff)
      (γ : ℝ) (_ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (u : ℝ) (_ : 0 < u), PairEst b P γ u)
    (hS2 : ∀ (b : ℕ) (_ : 2 ≤ b) (P : Polynomial ℤ) (_ : P.natDegree = 2) (_ : 0 < P.leadingCoeff)
      (γ : ℝ) (_ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ), ∃ u₀ : ℝ, 0 < u₀ ∧ SingleEstD b P γ u₀ D)
    (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (m : ℕ) (hm : 1 ≤ m) (hcop : Nat.Coprime m (b - 1))
    (r : ℕ) :
    Filter.Tendsto (fun N : ℕ =>
        ((((range N).filter (fun n : ℕ => Spec.sb b (P.eval (n : ℤ)) % m = r % m)).card : ℝ) / N))
      Filter.atTop (nhds (1 / (m : ℝ))) ∧
    Filter.Tendsto (fun N : ℕ =>
        ((((range N).filter (fun n : ℕ => n.Prime ∧ Spec.sb b (P.eval (n : ℤ)) % m = r % m)).card : ℝ)
          / ((range N).filter Nat.Prime).card))
      Filter.atTop (nhds (1 / (m : ℝ))) :=
  gelfond_of_primesBound (primesBound_of_residual hPair hS2 .one)
    (primesBound_of_residual hPair hS2 .primeInd) b hb P hd hlead m hm hcop r

end H4

#print axioms H4.primesBound_of_residual
#print axioms H4.gelfond_of_residual
#print axioms H4.gelfond_integers_deg3
#print axioms H4.single_deg3
#print axioms H4.primes_deg3_of_pair
#print axioms H4.gelfond_deg3_of_pair
