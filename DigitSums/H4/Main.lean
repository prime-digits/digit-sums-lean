import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.GelfondOfPrimes
import DigitSums.H4.LinearDigit
import DigitSums.H4.GelfondLinear
import DigitSums.H4.PrimesAssembly
import DigitSums.H4.PrimesAssemblyD
import DigitSums.H4.SingleLinear
import DigitSums.H4.IntAll
import DigitSums.H4.GelfondBase2
import DigitSums.H4.IntervalAll
import DigitSums.H4.Residual
import DigitSums.H4.QuadChain
import DigitSums.H4.FinalDeg3
import DigitSums.H4.Final

/-!
# H4 assembly (Q8010, Q8010b)

Status (see the Q8010b REPORT):
* `H4.Spec.integers`: CLOSED as `integers` below (`integers_matches_spec`, by `rfl`).
* every base, every degree `≥ 3`, every interval `[N, 2N)` (Q8010b, `IntervalAll`):
  `primes_weight_one_deg3` (= `Spec.primes` for `w = 1`), `single_deg3` (PR's single estimate),
  `gelfond_integers_deg3` (integer half of `Spec.gelfond`).
* `Spec.primes` / `Spec.gelfond` in full are reduced, sorry-free, to the pair estimate `PairEst`
  (every `P`) and the single estimate for quadratic `P` (`primes_of_residual`,
  `gelfond_of_residual`). The theorem `gelfond` below instantiates the reduction with
  `H4.Final.primes` (it used to use the frozen, sorried, `H4.Spec.primes`), so it is sorry-free.
-/
open Finset

namespace H4.Main

/-- Sorry-free: the Spec `primes` statement for `w = 1, 1_P` implies the Spec `gelfond` statement. -/
theorem gelfond_reduction (h1 : H4.PrimesBound .one) (h2 : H4.PrimesBound .primeInd)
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
  H4.gelfond_of_primesBound h1 h2 b hb P hd hlead m hm hcop r

/-- `PrimesBound w` is literally the conclusion of `H4.Spec.primes w`; proved by the sorry-free
`H4.Final.primes` (it used to be instantiated with the frozen, sorried, `H4.Spec.primes`). -/
theorem primesBound_of_spec (w : Spec.Weight) : H4.PrimesBound w :=
  fun b hb P hd hlead γ hγ D => H4.Final.primes w b hb P hd hlead γ hγ D

/-- `H4.Spec.gelfond`, obtained from `H4.Spec.primes` via the sorry-free reduction.
The statement is checked against the frozen one by `gelfond_matches_spec` below. -/
theorem gelfond (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (m : ℕ) (hm : 1 ≤ m) (hcop : Nat.Coprime m (b - 1))
    (r : ℕ) :
    Filter.Tendsto (fun N : ℕ =>
        ((((range N).filter (fun n : ℕ => Spec.sb b (P.eval (n : ℤ)) % m = r % m)).card : ℝ) / N))
      Filter.atTop (nhds (1 / (m : ℝ))) ∧
    Filter.Tendsto (fun N : ℕ =>
        ((((range N).filter (fun n : ℕ => n.Prime ∧ Spec.sb b (P.eval (n : ℤ)) % m = r % m)).card : ℝ)
          / ((range N).filter Nat.Prime).card))
      Filter.atTop (nhds (1 / (m : ℝ))) :=
  gelfond_reduction (primesBound_of_spec _) (primesBound_of_spec _) b hb P hd hlead m hm hcop r

/-- type check: `gelfond` has exactly the frozen statement of `H4.Spec.gelfond`. -/
theorem gelfond_matches_spec : @gelfond = @H4.Spec.gelfond := rfl

/-- Sorry-free instance of `H4.Spec.primes`: weight `1`, `natDegree P = 1` (same conclusion,
the hypothesis `1 ≤ natDegree` strengthened to `= 1`). -/
theorem primes_weight_one_degree_one (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ)
    (hd : P.natDegree = 1) (hlead : 0 < P.leadingCoeff) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
      ∀ R : Polynomial ℝ, R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', ((Spec.Weight.one).f n : ℂ)
            * Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * (N : ℝ) ^ (1 - c) :=
  H4.primes_one_linear b hb P hd hlead γ hγ D

/-- The conclusion above is literally the conclusion of `H4.Spec.primes .one` (definitional check). -/
example (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : P.natDegree = 1)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    True := by
  have h1 := primes_weight_one_degree_one b hb P hd hlead γ hγ D
  have _h2 : type_of% h1 = type_of% (H4.Spec.primes .one b hb P (by omega) hlead γ hγ D) := rfl
  trivial

/-- Sorry-free: the integer half of `H4.Spec.gelfond` for linear `P` (Gelfond 1968, linear case). -/
theorem gelfond_integers_degree_one (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ)
    (hd : P.natDegree = 1) (hlead : 0 < P.leadingCoeff) (m : ℕ) (hm : 1 ≤ m)
    (hcop : Nat.Coprime m (b - 1)) (r : ℕ) :
    Filter.Tendsto (fun N : ℕ =>
        ((((range N).filter (fun n : ℕ => Spec.sb b (P.eval (n : ℤ)) % m = r % m)).card : ℝ) / N))
      Filter.atTop (nhds (1 / (m : ℝ))) :=
  H4.gelfond_integers_linear b hb P hd hlead m hm hcop r

/-- Sorry-free reduction: `H4.Spec.primes` (every weight) follows from the frozen primes file's two
analytic inputs, the single estimate (`H4.SingleEst`, some `u₀ > 0`) and the pair estimate
(`H4.PairEst`, every `u > 0`). -/
theorem primes_reduction (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (u₀ : ℝ) (hu₀ : 0 < u₀)
    (hS : H4.SingleEst b P γ u₀) (hP : ∀ u : ℝ, 0 < u → H4.PairEst b P γ u)
    (w : Spec.Weight) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
      ∀ R : Polynomial ℝ, R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', (w.f n : ℂ) * Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * (N : ℝ) ^ (1 - c) :=
  H4.primes_of_single_pair b hb P hd hlead γ u₀ hu₀ hS hP w D

/-- Sorry-free, faithful quantifier order (u₀ may depend on the degree `D` of `R`):
`H4.Spec.primes` from the per-degree single estimate and the pair estimate. -/
theorem primes_reduction_D (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (D : ℕ)
    (hS : ∃ u₀ : ℝ, 0 < u₀ ∧ H4.SingleEstD b P γ u₀ D) (hP : ∀ u : ℝ, 0 < u → H4.PairEst b P γ u)
    (w : Spec.Weight) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
      ∀ R : Polynomial ℝ, R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', (w.f n : ℂ) * Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * (N : ℝ) ^ (1 - c) :=
  H4.primes_of_single_pair_D b hb P hd hlead γ D hS hP w

/-- Sorry-free: for linear `P`, `H4.Spec.primes` (every weight) follows from the pair estimate
alone (the single estimate is proved, `H4.single_linear_D`). -/
theorem primes_degree_one_of_pair (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : P.natDegree = 1)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z)
    (hP : ∀ u : ℝ, 0 < u → H4.PairEst b P γ u) (w : Spec.Weight) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
      ∀ R : Polynomial ℝ, R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', (w.f n : ℂ) * Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * (N : ℝ) ^ (1 - c) :=
  primes_reduction_D b hb P (by omega) hlead γ D
    (H4.single_linear_D b hb P hd hlead γ hγ D) hP w

/-- `H4.Spec.integers`, assembled from the INT architecture `IntAll.lean`
(`IntSkeleton.lean` with every finished claim proof spliced in). Its axioms show exactly which
INT claims are still open. -/
theorem integers (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν →
      ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
      ∀ R : Polynomial ℝ, R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * ((b : ℝ) ^ ν) ^ (1 - c) :=
  H4.Int.integers_from_claims b hb P hd hlead γ hγ D

/-- type check: `integers` has exactly the frozen statement of `H4.Spec.integers`. -/
theorem integers_matches_spec : type_of% @integers = type_of% @H4.Spec.integers := rfl

/-- Sorry-free: the integer half of `H4.Spec.gelfond` for base 2 and every degree `≥ 3`
(from `integers`; for `b = 2` the radix shells cover every `[N, 2N)`). -/
theorem gelfond_integers_base2 (P : Polynomial ℤ) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (m : ℕ) (hm : 1 ≤ m) (hcop : Nat.Coprime m (2 - 1)) (r : ℕ) :
    Filter.Tendsto (fun N : ℕ =>
        ((((range N).filter (fun n : ℕ => Spec.sb 2 (P.eval (n : ℤ)) % m = r % m)).card : ℝ) / N))
      Filter.atTop (nhds (1 / (m : ℝ))) :=
  H4.gelfond_integers_base2 P hd hlead m hm hcop r

/-- Sorry-free (Q8010b): `H4.Spec.primes` for the weight `1`, every base, every degree `≥ 3`
(the integer theorem on every `[N, 2N)`; INT's radix-shell restriction removed). -/
theorem primes_weight_one_deg3 (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
      ∀ R : Polynomial ℝ, R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', ((Spec.Weight.one).f n : ℂ)
            * Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * (N : ℝ) ^ (1 - c) :=
  H4.primes_one_deg3 b hb P hd hlead γ hγ D

/-- the conclusion above is literally that of `H4.Spec.primes .one` (definitional check). -/
example (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    True := by
  have h1 := primes_weight_one_deg3 b hb P hd hlead γ hγ D
  have _h2 : type_of% h1 = type_of% (H4.Spec.primes .one b hb P (by omega) hlead γ hγ D) := rfl
  trivial

/-- Sorry-free (Q8010b): PR's single estimate for every degree `≥ 3`, every base. -/
theorem single_deg3 (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ H4.SingleEstD b P γ u₀ D :=
  H4.single_deg3 b hb P hd hlead γ hγ D

/-- Sorry-free (Q8010b): the integer half of `H4.Spec.gelfond`, every base, every degree `≥ 3`. -/
theorem gelfond_integers_deg3 (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (m : ℕ) (hm : 1 ≤ m) (hcop : Nat.Coprime m (b - 1)) (r : ℕ) :
    Filter.Tendsto (fun N : ℕ =>
        ((((range N).filter (fun n : ℕ => Spec.sb b (P.eval (n : ℤ)) % m = r % m)).card : ℝ) / N))
      Filter.atTop (nhds (1 / (m : ℝ))) :=
  H4.gelfond_integers_deg3 b hb P hd hlead m hm hcop r

/-- Sorry-free (Q8010b): for degree `≥ 3`, `H4.Spec.primes` (every weight) from the pair
estimate alone. -/
theorem primes_deg3_of_pair (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z)
    (hP : ∀ u : ℝ, 0 < u → H4.PairEst b P γ u) (w : Spec.Weight) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
      ∀ R : Polynomial ℝ, R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', (w.f n : ℂ) * Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * (N : ℝ) ^ (1 - c) :=
  H4.primes_deg3_of_pair b hb P hd hlead γ hγ hP w D

/-- Sorry-free (Q8010b): `H4.Spec.primes` in full (every weight, every `P`) from the two
remaining inputs: the pair estimate (every `P`) and the single estimate for quadratics. -/
theorem primes_of_residual
    (hPair : ∀ (b : ℕ) (_ : 2 ≤ b) (P : Polynomial ℤ) (_ : 1 ≤ P.natDegree) (_ : 0 < P.leadingCoeff)
      (γ : ℝ) (_ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (u : ℝ) (_ : 0 < u), H4.PairEst b P γ u)
    (hS2 : ∀ (b : ℕ) (_ : 2 ≤ b) (P : Polynomial ℤ) (_ : P.natDegree = 2) (_ : 0 < P.leadingCoeff)
      (γ : ℝ) (_ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ),
      ∃ u₀ : ℝ, 0 < u₀ ∧ H4.SingleEstD b P γ u₀ D)
    (w : Spec.Weight) : H4.PrimesBound w :=
  H4.primesBound_of_residual hPair hS2 w

/-- Sorry-free (Q8010b): `H4.Spec.gelfond` in full from the same two inputs. -/
theorem gelfond_of_residual
    (hPair : ∀ (b : ℕ) (_ : 2 ≤ b) (P : Polynomial ℤ) (_ : 1 ≤ P.natDegree) (_ : 0 < P.leadingCoeff)
      (γ : ℝ) (_ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (u : ℝ) (_ : 0 < u), H4.PairEst b P γ u)
    (hS2 : ∀ (b : ℕ) (_ : 2 ≤ b) (P : Polynomial ℤ) (_ : P.natDegree = 2) (_ : 0 < P.leadingCoeff)
      (γ : ℝ) (_ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ),
      ∃ u₀ : ℝ, 0 < u₀ ∧ H4.SingleEstD b P γ u₀ D) :
    type_of% @H4.Spec.gelfond :=
  H4.gelfond_of_residual hPair hS2

/-- Sorry-free (Q8010b): the integer theorem (conclusion of `H4.Spec.integers`) for QUADRATIC `P`
(`IntQuadSkeleton` + 14 `IntQC_*` claims, chained in `QuadChain`). -/
theorem integers_quadratic (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν →
      ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
      ∀ R : Polynomial ℝ, R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * ((b : ℝ) ^ ν) ^ (1 - c) :=
  H4.integers_quadratic b hb P hd hlead γ hγ D

/-- Sorry-free (Q8010b): the integer half of `H4.Spec.gelfond` for quadratics, every base. -/
theorem gelfond_integers_quad (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (m : ℕ) (hm : 1 ≤ m) (hcop : Nat.Coprime m (b - 1)) (r : ℕ) :
    Filter.Tendsto (fun N : ℕ =>
        ((((range N).filter (fun n : ℕ => Spec.sb b (P.eval (n : ℤ)) % m = r % m)).card : ℝ) / N))
      Filter.atTop (nhds (1 / (m : ℝ))) :=
  H4.gelfond_integers_quad b hb P hd hlead m hm hcop r

/-- Sorry-free (Q8010b): `H4.Spec.primes` (every weight, every base) for every `P` of degree `≥ 3`. -/
theorem primes_deg3 (w : Spec.Weight) (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ)
    (hd : 3 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
      ∀ R : Polynomial ℝ, R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', (w.f n : ℂ) * Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * (N : ℝ) ^ (1 - c) :=
  H4.FinalDeg3.primes w b hb P hd hlead γ hγ D

/-- Sorry-free (Q8010b): `H4.Spec.gelfond` (both halves, every base) for every `P` of degree `≥ 3`. -/
theorem gelfond_deg3 (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (m : ℕ) (hm : 1 ≤ m) (hcop : Nat.Coprime m (b - 1)) (r : ℕ) :
    Filter.Tendsto (fun N : ℕ =>
        ((((range N).filter (fun n : ℕ => Spec.sb b (P.eval (n : ℤ)) % m = r % m)).card : ℝ) / N))
      Filter.atTop (nhds (1 / (m : ℝ))) ∧
    Filter.Tendsto (fun N : ℕ =>
        ((((range N).filter (fun n : ℕ => n.Prime ∧ Spec.sb b (P.eval (n : ℤ)) % m = r % m)).card : ℝ)
          / ((range N).filter Nat.Prime).card))
      Filter.atTop (nhds (1 / (m : ℝ))) :=
  H4.FinalDeg3.gelfond b hb P hd hlead m hm hcop r

/-- Sorry-free (Q8010b): `H4.Spec.primes` in full from the pair estimate alone. -/
theorem primes_of_pair
    (hPair : ∀ (b : ℕ) (_ : 2 ≤ b) (P : Polynomial ℤ) (_ : 1 ≤ P.natDegree) (_ : 0 < P.leadingCoeff)
      (γ : ℝ) (_ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (u : ℝ) (_ : 0 < u), H4.PairEst b P γ u) :
    type_of% @H4.Spec.primes :=
  fun w => H4.primesBound_of_pair hPair w

/-- Sorry-free (Q8010b): `H4.Spec.gelfond` in full from the pair estimate alone. -/
theorem gelfond_of_pair
    (hPair : ∀ (b : ℕ) (_ : 2 ≤ b) (P : Polynomial ℤ) (_ : 1 ≤ P.natDegree) (_ : 0 < P.leadingCoeff)
      (γ : ℝ) (_ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (u : ℝ) (_ : 0 < u), H4.PairEst b P γ u) :
    type_of% @H4.Spec.gelfond :=
  H4.gelfond_of_pair hPair

end H4.Main

#print axioms H4.Main.primes_weight_one_degree_one
#print axioms H4.Main.gelfond_integers_degree_one
#print axioms H4.Main.primes_reduction
#print axioms H4.Main.primes_reduction_D
#print axioms H4.Main.primes_degree_one_of_pair
#print axioms H4.Main.integers
#print axioms H4.Main.gelfond_integers_base2
#print axioms H4.Main.primes_weight_one_deg3
#print axioms H4.Main.single_deg3
#print axioms H4.Main.gelfond_integers_deg3
#print axioms H4.Main.primes_deg3_of_pair
#print axioms H4.Main.primes_of_residual
#print axioms H4.Main.gelfond_of_residual
#print axioms H4.Main.integers_quadratic
#print axioms H4.Main.gelfond_integers_quad
#print axioms H4.Main.primes_deg3
#print axioms H4.Main.gelfond_deg3
#print axioms H4.Main.primes_of_pair
#print axioms H4.Main.gelfond_of_pair

#print axioms H4.Main.gelfond_reduction
#print axioms H4.Main.gelfond
#print axioms H4.Spec.integers
#print axioms H4.Spec.primes
#print axioms H4.Spec.gelfond
