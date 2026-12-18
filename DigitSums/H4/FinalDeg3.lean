import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.PairChain

/-!
# FinalDeg3 (Q8010b): `Spec.primes` and `Spec.gelfond` for every `P` of degree `≥ 3`

Sorry-free: the pair estimate `pairEst_deg3` (IntPairSkeleton + all 14 `IntPC_*` claims) and the
single estimate `single_deg3` (from the closed integer theorem) give the frozen conclusions.
-/

open Finset

namespace H4.FinalDeg3

/-- `H4.Spec.primes`, every weight, every base, every `P` with `natDegree ≥ 3`. -/
theorem primes (w : Spec.Weight) (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
      ∀ R : Polynomial ℝ, R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', (w.f n : ℂ) * Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * (N : ℝ) ^ (1 - c) :=
  primes_deg3_of_pair b hb P hd hlead γ hγ (pairEst_deg3 b hb P hd hlead γ hγ) w D

/-- the conclusion is literally that of `H4.Spec.primes` (definitional check). -/
example (w : Spec.Weight) (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) : True := by
  have h1 := primes w b hb P hd hlead γ hγ D
  have _h2 : type_of% h1 = type_of% (H4.Spec.primes w b hb P (by omega) hlead γ hγ D) := rfl
  trivial

/-- `H4.Spec.gelfond` (both halves), every base, every `P` with `natDegree ≥ 3`. -/
theorem gelfond (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (m : ℕ) (hm : 1 ≤ m) (hcop : Nat.Coprime m (b - 1)) (r : ℕ) :
    Filter.Tendsto (fun N : ℕ =>
        ((((range N).filter (fun n : ℕ => Spec.sb b (P.eval (n : ℤ)) % m = r % m)).card : ℝ) / N))
      Filter.atTop (nhds (1 / (m : ℝ))) ∧
    Filter.Tendsto (fun N : ℕ =>
        ((((range N).filter (fun n : ℕ => n.Prime ∧ Spec.sb b (P.eval (n : ℤ)) % m = r % m)).card : ℝ)
          / ((range N).filter Nat.Prime).card))
      Filter.atTop (nhds (1 / (m : ℝ))) :=
  gelfond_deg3_of_pair b hb P hd hlead (fun γ hγ => pairEst_deg3 b hb P hd hlead γ hγ) m hm hcop r

end H4.FinalDeg3

#print axioms H4.FinalDeg3.primes
#print axioms H4.FinalDeg3.gelfond
