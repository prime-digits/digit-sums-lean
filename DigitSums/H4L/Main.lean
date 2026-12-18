import Mathlib
import DigitSums.H4L.Spec
import DigitSums.H4.IntervalAll
import DigitSums.H4.QuadChain
import DigitSums.H4.PairChain
import DigitSums.H4L.PQClose

/-!
# H4L assembly (Q10117): the three frozen `H4L.Spec` statements

* `integers`  = `H4L.Spec.integers`  (INT, `d ≥ 3`): `H4.Int.integers_from_claims` (Q8010, all of INT §§2–8).
* `primes_of_harm`  = `H4L.Spec.primes`  (PR, `d ≥ 2`), and `gelfond_of_harm` = `H4L.Spec.gelfond`,
  each from ONE hypothesis: `H4.IntPQ.MixedHarm`, the type of the open sub-lemma
  `claimPQ_eq9_mixed_harm` (quadratic pair case of the tests (9); PR "Quadratics").
* For `d ≥ 3` both are unconditional here: `primes_deg3`, `gelfond_deg3`.
* `H4L/Final.lean` (built once `H4L.PQ.mixed_harm` is proved) instantiates the hypothesis.

Every `rfl` check below compares with the frozen statement in `H4L/Spec.lean`.
-/

open Finset

namespace H4L.Main

/-- `H4L.Spec.integers`, exactly. -/
theorem integers : type_of% @H4L.Spec.integers :=
  fun b hb P hd hlead γ hγ D => H4.Int.integers_from_claims b hb P hd hlead γ hγ D

/-- PR's pair estimate for quadratics, from the open sub-lemma (copy of `H4.pairEst_quad` with
`claimPQ_eq9_of_harm` in place of the sorried `claimPQ_eq9_of`). -/
theorem pairEst_quad_of_harm (harm : H4.IntPQ.MixedHarm) (b : ℕ) (hb : 2 ≤ b)
    (P : Polynomial ℤ) (hd : P.natDegree = 2) (hlead : 0 < P.leadingCoeff) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (u : ℝ) (hu : 0 < u) : H4.PairEst b P γ u := by
  have hm := H4.IntPQ.claimPQ_mass_holds
  have hst := H4.IntPQ.claimPQ_stability_of hm
  have h6 := H4.IntPQ.claimPQ_eq6_holds
  have hg := H4.IntPQ.claimPQ_guard_of hm hst
  have hcs := H4.IntPQ.claimPQ_cauchy_step_of h6
  exact H4.IntPQ.pairQ_from_claims H4.IntPQ.claimPQ_separation_exists_holds
    H4.IntPQ.claimPQ_bands_exist_holds
    (H4.IntPQ.claimPQ_sampling_of hm hst) (H4.IntPQ.claimPQ_high_bands_deleted_of hm hg hcs)
    (H4.IntPQ.claimPQ_eq9_of_harm harm H4.IntPQ.claimPQ_eq5quad_holds hst hm)
    H4.IntPQ.claimPQ_block_deletion_holds
    H4.IntPQ.claimPQ_law_mass_holds b hb P hd hlead γ hγ u hu

/-- the single estimate, every degree `≥ 2` (unconditional). -/
theorem single_ge2 (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : 2 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ H4.SingleEstD b P γ u₀ D := by
  rcases (show P.natDegree = 2 ∨ 3 ≤ P.natDegree by omega) with h | h
  · exact H4.single_quad b hb P h hlead γ hγ D
  · exact H4.single_deg3 b hb P h hlead γ hγ D

/-- the pair estimate, every degree `≥ 2`, from the open sub-lemma (degree `≥ 3` does not use it). -/
theorem pairEst_ge2_of_harm (harm : H4.IntPQ.MixedHarm) (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ)
    (hd : 2 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (u : ℝ) (hu : 0 < u) : H4.PairEst b P γ u := by
  rcases (show P.natDegree = 2 ∨ 3 ≤ P.natDegree by omega) with h | h
  · exact pairEst_quad_of_harm harm b hb P h hlead γ hγ u hu
  · exact H4.pairEst_deg3 b hb P h hlead γ hγ u hu

/-- per-polynomial bound for every weight, `d ≥ 2`, given the pair estimate for that `P`. -/
theorem glbound_of_pair (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : 2 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff)
    (hP : ∀ γ : ℝ, (∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) → ∀ u : ℝ, 0 < u → H4.PairEst b P γ u)
    (w : H4.Spec.Weight) : H4.GLBound w b P :=
  H4.glbound_of_single_pair b hb P (by omega) hlead (single_ge2 b hb P hd hlead) hP w

/-- from the per-weight bounds to the `IsWeight` form of the frozen statement. -/
theorem primes_of_gl (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ)
    (hG : ∀ w : H4.Spec.Weight, H4.GLBound w b P) (f : ℕ → ℝ) (hf : H4L.Spec.IsWeight f)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
      ∀ R : Polynomial ℝ, R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', (f n : ℂ) *
          H4L.Spec.e (γ * (H4L.Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * (N : ℝ) ^ (1 - c) := by
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact hG .one γ hγ D
  · exact hG .vonMangoldt γ hγ D
  · exact hG .primeInd γ hγ D
  · exact hG .moebius γ hγ D
  · exact hG .liouville γ hγ D

/-- `H4L.Spec.primes` from the open sub-lemma. -/
theorem primes_of_harm (harm : H4.IntPQ.MixedHarm) : type_of% @H4L.Spec.primes :=
  fun f hf b hb P hd hlead γ hγ D =>
    primes_of_gl b hb P
      (glbound_of_pair b hb P hd hlead (fun γ hγ u hu =>
        pairEst_ge2_of_harm harm b hb P hd hlead γ hγ u hu)) f hf γ hγ D

/-- `H4L.Spec.gelfond` from the open sub-lemma. -/
theorem gelfond_of_harm (harm : H4.IntPQ.MixedHarm) : type_of% @H4L.Spec.gelfond :=
  fun b hb P hd hlead m hm hcop r =>
    H4.gelfond_of_gl b hb P (by omega) hlead
      (glbound_of_pair b hb P hd hlead (fun γ hγ u hu =>
        pairEst_ge2_of_harm harm b hb P hd hlead γ hγ u hu) .one)
      (glbound_of_pair b hb P hd hlead (fun γ hγ u hu =>
        pairEst_ge2_of_harm harm b hb P hd hlead γ hγ u hu) .primeInd) m hm hcop r

/-- `H4L.Spec.primes` restricted to degree `≥ 3`: unconditional. -/
theorem primes_deg3 (f : ℕ → ℝ) (hf : H4L.Spec.IsWeight f) (b : ℕ) (hb : 2 ≤ b)
    (P : Polynomial ℤ) (hd : 3 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
      ∀ R : Polynomial ℝ, R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', (f n : ℂ) *
          H4L.Spec.e (γ * (H4L.Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * (N : ℝ) ^ (1 - c) :=
  primes_of_gl b hb P (glbound_of_pair b hb P (by omega) hlead (fun γ hγ u hu =>
    H4.pairEst_deg3 b hb P hd hlead γ hγ u hu)) f hf γ hγ D

/-- `H4L.Spec.gelfond` restricted to degree `≥ 3`: unconditional. -/
theorem gelfond_deg3 (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (m : ℕ) (hm : 1 ≤ m) (hcop : Nat.Coprime m (b - 1)) (r : ℕ) :
    Filter.Tendsto (fun N : ℕ =>
        ((((range N).filter (fun n : ℕ => H4L.Spec.sb b (P.eval (n : ℤ)) % m = r % m)).card : ℝ)
          / N))
      Filter.atTop (nhds (1 / (m : ℝ))) ∧
    Filter.Tendsto (fun N : ℕ =>
        ((((range N).filter (fun n : ℕ => n.Prime ∧ H4L.Spec.sb b (P.eval (n : ℤ)) % m = r % m)).card
          : ℝ) / ((range N).filter Nat.Prime).card))
      Filter.atTop (nhds (1 / (m : ℝ))) :=
  H4.gelfond_deg3_of_pair b hb P hd hlead (fun γ hγ u hu => H4.pairEst_deg3 b hb P hd hlead γ hγ u hu)
    m hm hcop r

/-- integer half of `H4L.Spec.gelfond` for quadratics: unconditional. -/
theorem gelfond_integers_quad (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (m : ℕ) (hm : 1 ≤ m) (hcop : Nat.Coprime m (b - 1)) (r : ℕ) :
    Filter.Tendsto (fun N : ℕ =>
        ((((range N).filter (fun n : ℕ => H4L.Spec.sb b (P.eval (n : ℤ)) % m = r % m)).card : ℝ)
          / N))
      Filter.atTop (nhds (1 / (m : ℝ))) :=
  H4.gelfond_integers_quad b hb P hd hlead m hm hcop r

end H4L.Main

#print axioms H4L.Main.integers
#print axioms H4L.Main.primes_of_harm
#print axioms H4L.Main.gelfond_of_harm
#print axioms H4L.Main.primes_deg3
#print axioms H4L.Main.gelfond_deg3
#print axioms H4L.Main.gelfond_integers_quad
