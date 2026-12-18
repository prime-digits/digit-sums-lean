import Mathlib
import DigitSums.H4.QuadBridge
import DigitSums.H4.IntQC_separation_exists
import DigitSums.H4.IntQC_bands_exist
import DigitSums.H4.IntQC_eq4
import DigitSums.H4.IntQC_eq5quad
import DigitSums.H4.IntQC_mass
import DigitSums.H4.IntQC_stability
import DigitSums.H4.IntQC_eq6
import DigitSums.H4.IntQC_guard
import DigitSums.H4.IntQC_cauchy_step
import DigitSums.H4.IntQC_sampling
import DigitSums.H4.IntQC_high_bands_deleted
import DigitSums.H4.IntQC_eq9
import DigitSums.H4.IntQC_block_deletion
import DigitSums.H4.IntQC_law_mass

/-!
# QuadChain (Q8010b): all degree-2 claims chained; the quadratic integer theorem
-/

open Finset

namespace H4

theorem quadClaims_holds : QuadClaims := by
  have h4 := IntQ.claimQ_eq4_holds
  have hm := IntQ.claimQ_mass_of h4
  have hst := IntQ.claimQ_stability_of hm
  have h6 := IntQ.claimQ_eq6_holds
  have hg := IntQ.claimQ_guard_of hm hst
  have hcs := IntQ.claimQ_cauchy_step_of h6
  exact ⟨IntQ.claimQ_separation_exists_holds, IntQ.claimQ_bands_exist_holds,
    IntQ.claimQ_sampling_of hm hst, IntQ.claimQ_high_bands_deleted_of h4 hm hcs hg,
    IntQ.claimQ_eq9_of IntQ.claimQ_eq5quad_holds hst hm, IntQ.claimQ_block_deletion_holds,
    IntQ.claimQ_law_mass_of h4 hm⟩

/-- the integer theorem (`H4.Spec.integers` conclusion) for QUADRATIC `P`, every base. -/
theorem integers_quadratic (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν →
      ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
      ∀ R : Polynomial ℝ, R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * ((b : ℝ) ^ ν) ^ (1 - c) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := quadClaims_holds
  exact IntQ.integers_quadratic_from_claims h1 h2 h3 h4 h5 h6 h7 b hb P hd hlead γ hγ D

theorem single_quad (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ SingleEstD b P γ u₀ D :=
  single_quad_of_claims quadClaims_holds b hb P hd hlead γ hγ D

theorem gelfond_integers_quad (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (m : ℕ) (hm : 1 ≤ m) (hcop : Nat.Coprime m (b - 1)) (r : ℕ) :
    Filter.Tendsto (fun N : ℕ =>
        ((((range N).filter (fun n : ℕ => Spec.sb b (P.eval (n : ℤ)) % m = r % m)).card : ℝ) / N))
      Filter.atTop (nhds (1 / (m : ℝ))) :=
  gelfond_integers_quad_of_claims quadClaims_holds b hb P hd hlead m hm hcop r

/-- `Spec.primes` and `Spec.gelfond` in full now need ONLY the pair estimate. -/
theorem primesBound_of_pair
    (hPair : ∀ (b : ℕ) (_ : 2 ≤ b) (P : Polynomial ℤ) (_ : 1 ≤ P.natDegree) (_ : 0 < P.leadingCoeff)
      (γ : ℝ) (_ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (u : ℝ) (_ : 0 < u), PairEst b P γ u)
    (w : Spec.Weight) : PrimesBound w :=
  primesBound_of_pair_quad hPair quadClaims_holds w

theorem gelfond_of_pair
    (hPair : ∀ (b : ℕ) (_ : 2 ≤ b) (P : Polynomial ℤ) (_ : 1 ≤ P.natDegree) (_ : 0 < P.leadingCoeff)
      (γ : ℝ) (_ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (u : ℝ) (_ : 0 < u), PairEst b P γ u) :
    type_of% @H4.Spec.gelfond :=
  gelfond_of_pair_quad hPair quadClaims_holds

end H4

#print axioms H4.quadClaims_holds
#print axioms H4.integers_quadratic
#print axioms H4.gelfond_integers_quad
#print axioms H4.primesBound_of_pair
#print axioms H4.gelfond_of_pair
