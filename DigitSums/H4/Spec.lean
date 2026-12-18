import Mathlib

/-!
# H4 — frozen statements (Q8010)

Statements only. Sources (frozen, cleared):
* `series/H4/frozen/difference-basis.FROZEN-1a58d1cf.md` (integers, `d ≥ 3`, §1 "Target", eq. (1));
* `series/H4/frozen/difference-basis-primes.FROZEN-a46f8c5c.md` ("Statement").

Reading choices (recorded in the Q8010 REPORT):
* integers: the frozen §1 fixes `X = b^ν`; intervals `I ⊆ [X, 2X)` are integer intervals
  `[a, a')` with `b^ν ≤ a`, `a' ≤ 2 b^ν`; "R of bounded fixed degree" = for each fixed `D`,
  uniformly in all real `R` with `natDegree R ≤ D`; constants depend on `b, P, γ, D` only.
* `s_b` of a negative argument is taken as `s_b` of `0` (`Int.toNat`); the frozen file says
  "disregard the bounded initial range of negative arguments", and for large `ν` all
  `P(n)`, `n ≥ b^ν`, are positive anyway.
* primes: `N` is any large natural number, `I ⊆ [N, 2N)`, `P` nonconstant (any degree `≥ 1`,
  as the frozen "Statement" says), weights `f = 1, Λ, 1_P, μ, λ`.
* Gelfond: for `gcd(m, b-1) = 1` the frozen limiting frequency is `1/m` for integers and primes.
-/

open Polynomial Finset

namespace H4.Spec

/-- base-`b` digit sum of an integer (negative arguments read as `0`). -/
def sb (b : ℕ) (n : ℤ) : ℕ := (Nat.digits b n.toNat).sum

/-- `e(t) = exp(2πit)`. -/
noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

/-- The arithmetic weights of the primes file. -/
inductive Weight
  | one | vonMangoldt | primeInd | moebius | liouville

/-- Values of the weights on `ℕ`. -/
noncomputable def Weight.f : Weight → ℕ → ℝ
  | .one, _ => 1
  | .vonMangoldt, n => ArithmeticFunction.vonMangoldt n
  | .primeInd, n => if n.Prime then 1 else 0
  | .moebius, n => (ArithmeticFunction.moebius n : ℝ)
  | .liouville, n => (ArithmeticFunction.liouville n : ℝ)

/-- Integer file, eq. (1): every degree `d ≥ 3`, every base `b ≥ 2`. -/
theorem integers (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν →
      ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', e (γ * (sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * ((b : ℝ) ^ ν) ^ (1 - c) := by
  sorry

/-- Primes file, "Statement": nonconstant `P`, weights `1, Λ, 1_P, μ, λ`. -/
theorem primes (w : Weight) (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', (w.f n : ℂ) * e (γ * (sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * (N : ℝ) ^ (1 - c) := by
  sorry

/-- Gelfond-type equidistribution, integers and primes, modulus coprime to `b - 1`. -/
theorem gelfond (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (m : ℕ) (hm : 1 ≤ m) (hcop : Nat.Coprime m (b - 1))
    (r : ℕ) :
    Filter.Tendsto (fun N : ℕ =>
        ((((range N).filter (fun n : ℕ => sb b (P.eval (n : ℤ)) % m = r % m)).card : ℝ) / N))
      Filter.atTop (nhds (1 / (m : ℝ))) ∧
    Filter.Tendsto (fun N : ℕ =>
        ((((range N).filter (fun n : ℕ => n.Prime ∧ sb b (P.eval (n : ℤ)) % m = r % m)).card : ℝ)
          / ((range N).filter Nat.Prime).card))
      Filter.atTop (nhds (1 / (m : ℝ))) := by
  sorry

end H4.Spec
