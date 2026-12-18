import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.IntervalAll
import DigitSums.H4.Residual
import DigitSums.H4.IntQuadSkeleton

/-!
# QuadBridge (Q8010b): degree 2 from the `IntQuadSkeleton` claims

Sorry-free. From the seven claim Props used by `H4.IntQ.integers_quadratic_from_claims`:
* the quadratic single estimate (`single_quad_of_claims`), through `glbound_of_shells` (all
  `P(mx+r)` are again quadratic) and `single_of_bound`;
* the integer half of `Spec.gelfond` for quadratics;
* `Spec.primes` / `Spec.gelfond` in full, given in addition only the pair estimate.
-/

open Finset

namespace H4

/-- the seven degree-2 claims used by the assembly. -/
def QuadClaims : Prop :=
  IntQ.claimQ_separation_exists ∧ IntQ.claimQ_bands_exist ∧ IntQ.claimQ_sampling ∧
  IntQ.claimQ_high_bands_deleted ∧ IntQ.claimQ_eq9 ∧ IntQ.claimQ_block_deletion ∧
  IntQ.claimQ_law_mass

theorem glbound_quad_of_claims (hQ : QuadClaims) (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ)
    (hd : P.natDegree = 2) (hlead : 0 < P.leadingCoeff) : GLBound .one b P := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hQ
  exact glbound_of_shells b hb P hlead (fun Q hQd hQl γ hγ D =>
    IntQ.integers_quadratic_from_claims h1 h2 h3 h4 h5 h6 h7 b hb Q (by omega) hQl γ hγ D)

theorem single_quad_of_claims (hQ : QuadClaims) (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ)
    (hd : P.natDegree = 2) (hlead : 0 < P.leadingCoeff) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ SingleEstD b P γ u₀ D := by
  refine single_of_bound b P γ D ?_
  obtain ⟨c, hc, C, N₀, h⟩ := glbound_quad_of_claims hQ b hb P hd hlead γ hγ (D + 1)
  refine ⟨c, hc, C, N₀, fun N hN a a' ha ha' R hR => ?_⟩
  have := h N hN a a' ha ha' R hR
  simpa [Spec.Weight.f] using this

theorem gelfond_integers_quad_of_claims (hQ : QuadClaims) (b : ℕ) (hb : 2 ≤ b)
    (P : Polynomial ℤ) (hd : P.natDegree = 2) (hlead : 0 < P.leadingCoeff) (m : ℕ) (hm : 1 ≤ m)
    (hcop : Nat.Coprime m (b - 1)) (r : ℕ) :
    Filter.Tendsto (fun N : ℕ =>
        ((((range N).filter (fun n : ℕ => Spec.sb b (P.eval (n : ℤ)) % m = r % m)).card : ℝ) / N))
      Filter.atTop (nhds (1 / (m : ℝ))) := by
  have h1 : GLBound .one b P := glbound_quad_of_claims hQ b hb P hd hlead
  refine gl_ratio_tendsto .one (weight_norm_le _ (Or.inl rfl)) b hb P (by omega) hlead h1 m hm
      hcop r (fun N => (N : ℝ)) (fun N => Nat.cast_nonneg N) ?_ ?_ ?_ _ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact_mod_cast hN
  · intro N; simp [Spec.Weight.f]
  · intro c hc _ C; exact int_ratio c hc C
  · intro N
    rw [Finset.card_filter]; push_cast
    apply Finset.sum_congr rfl; intro n _
    by_cases q : Spec.sb b (P.eval (n : ℤ)) % m = r % m <;> simp [Spec.Weight.f, q]

/-- `H4.Spec.primes` in full from the pair estimate and the seven degree-2 claims. -/
theorem primesBound_of_pair_quad
    (hPair : ∀ (b : ℕ) (_ : 2 ≤ b) (P : Polynomial ℤ) (_ : 1 ≤ P.natDegree) (_ : 0 < P.leadingCoeff)
      (γ : ℝ) (_ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (u : ℝ) (_ : 0 < u), PairEst b P γ u)
    (hQ : QuadClaims) (w : Spec.Weight) : PrimesBound w :=
  primesBound_of_residual hPair (fun b hb P hd hlead γ hγ D =>
    single_quad_of_claims hQ b hb P hd hlead γ hγ D) w

/-- `H4.Spec.gelfond` in full from the pair estimate and the seven degree-2 claims. -/
theorem gelfond_of_pair_quad
    (hPair : ∀ (b : ℕ) (_ : 2 ≤ b) (P : Polynomial ℤ) (_ : 1 ≤ P.natDegree) (_ : 0 < P.leadingCoeff)
      (γ : ℝ) (_ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (u : ℝ) (_ : 0 < u), PairEst b P γ u)
    (hQ : QuadClaims) : type_of% @H4.Spec.gelfond :=
  gelfond_of_residual hPair (fun b hb P hd hlead γ hγ D =>
    single_quad_of_claims hQ b hb P hd hlead γ hγ D)

end H4

#print axioms H4.single_quad_of_claims
#print axioms H4.gelfond_integers_quad_of_claims
#print axioms H4.primesBound_of_pair_quad
#print axioms H4.gelfond_of_pair_quad
