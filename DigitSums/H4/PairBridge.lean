import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.IntervalAll
import DigitSums.H4.IntPairSkeleton

/-!
# PairBridge (Q8010b): degree `≥ 3` primes from the `IntPairSkeleton` claims

Sorry-free. The seven pair claims used by `H4.IntP.pair_from_claims` give `Spec.primes` (every
weight) and `Spec.gelfond` (both halves) for every `P` of degree `≥ 3`.
-/

open Finset

namespace H4

/-- the seven pair claims used by the assembly. -/
def PairClaims : Prop :=
  IntP.claimP_separation_exists ∧ IntP.claimP_bands_exist ∧ IntP.claimP_sampling ∧
  IntP.claimP_high_bands_deleted ∧ IntP.claimP_eq9 ∧ IntP.claimP_block_deletion ∧
  IntP.claimP_law_mass

theorem pairEst_deg3_of_claims (hC : PairClaims) (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ)
    (hd : 3 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (u : ℝ) (hu : 0 < u) : PairEst b P γ u := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hC
  exact IntP.pair_from_claims h1 h2 h3 h4 h5 h6 h7 b hb P hd hlead γ hγ u hu

/-- `H4.Spec.primes` (every weight) for degree `≥ 3` from the pair claims. -/
theorem primes_deg3_of_claims (hC : PairClaims) (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ)
    (hd : 3 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (w : Spec.Weight) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
      ∀ R : Polynomial ℝ, R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', (w.f n : ℂ) * Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * (N : ℝ) ^ (1 - c) :=
  primes_deg3_of_pair b hb P hd hlead γ hγ (pairEst_deg3_of_claims hC b hb P hd hlead γ hγ) w D

/-- `H4.Spec.gelfond` (both halves) for degree `≥ 3` from the pair claims. -/
theorem gelfond_deg3_of_claims (hC : PairClaims) (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ)
    (hd : 3 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (m : ℕ) (hm : 1 ≤ m)
    (hcop : Nat.Coprime m (b - 1)) (r : ℕ) :
    Filter.Tendsto (fun N : ℕ =>
        ((((range N).filter (fun n : ℕ => Spec.sb b (P.eval (n : ℤ)) % m = r % m)).card : ℝ) / N))
      Filter.atTop (nhds (1 / (m : ℝ))) ∧
    Filter.Tendsto (fun N : ℕ =>
        ((((range N).filter (fun n : ℕ => n.Prime ∧ Spec.sb b (P.eval (n : ℤ)) % m = r % m)).card : ℝ)
          / ((range N).filter Nat.Prime).card))
      Filter.atTop (nhds (1 / (m : ℝ))) :=
  gelfond_deg3_of_pair b hb P hd hlead (fun γ hγ => pairEst_deg3_of_claims hC b hb P hd hlead γ hγ)
    m hm hcop r

end H4

#print axioms H4.primes_deg3_of_claims
#print axioms H4.gelfond_deg3_of_claims
