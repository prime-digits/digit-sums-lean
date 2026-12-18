import Mathlib

/-!
# H4L — frozen statements (Q10117, 16 Dec 2026)

Statements only (three `sorry` by design; this file is frozen, md5 recorded in
`notes/exchange/out/claude/Q10117/SPEC.md5`). The proofs live in `H4L/Main.lean`, which checks by
`rfl` that its theorems have exactly these types.

Source = the two FROZEN files, per `series/H4/LEAN-PLAN-OVERNIGHT-2026-12-16.md`:
* `series/H4/frozen/difference-basis.FROZEN-1a58d1cf.md` (INT): §1 "Target", eq. (1);
* `series/H4/frozen/difference-basis-primes.FROZEN-a46f8c5c.md` (PR): "Statement".

Reading choices.
* `X = b^ν` (INT §1); `I ⊆ [X, 2X)` is an integer interval `[a, a')`, `b^ν ≤ a`, `a' ≤ 2 b^ν`.
  PR: `N` arbitrary, `I = [a, a') ⊆ [N, 2N)`.
* "real polynomial R of bounded fixed degree": for each fixed `D`, uniformly in every real `R` with
  `natDegree R ≤ D`; `c, C` and the threshold depend on `b, P, γ, D` (and the weight) only.
* `s_b` of a negative argument is read as `s_b(0)` (INT: "disregard the bounded initial range of
  negative arguments"; for large inputs every `P(n)` is positive anyway).
* Primes: degree `d ≥ 2` as in the plan; the weights are `f = 1, Λ, 1_P, μ, λ` (PR lists all five;
  `f = 1` at `d = 2` is PR's "integer quadratics").
* Gelfond: for `gcd(m, b - 1) = 1` the frozen limiting frequency (PR "Statement", INT §1) is `1/m`,
  for integers and for primes; degree `d ≥ 2`.
-/

open Polynomial Finset

namespace H4L.Spec

/-- base-`b` digit sum of an integer (negative arguments read as `0`). -/
def sb (b : ℕ) (n : ℤ) : ℕ := (Nat.digits b n.toNat).sum

/-- `e(t) = exp(2πit)`. -/
noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

/-- the five arithmetic weights of PR: `1, Λ, 1_P, μ, λ`. -/
def IsWeight (f : ℕ → ℝ) : Prop :=
  f = (fun _ => 1) ∨
  f = (fun n => ArithmeticFunction.vonMangoldt n) ∨
  f = (fun n => if n.Prime then 1 else 0) ∨
  f = (fun n => (ArithmeticFunction.moebius n : ℝ)) ∨
  f = (fun n => (ArithmeticFunction.liouville n : ℝ))

/-- Spec.H4.Integers (INT eq. (1)): degree `d ≥ 3`, every base `b ≥ 2`. -/
theorem integers (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν →
      ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', e (γ * (sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * ((b : ℝ) ^ ν) ^ (1 - c) := by
  sorry

/-- Spec.H4.Primes (PR "Statement"): degree `d ≥ 2`, weights `1, Λ, 1_P, μ, λ`. -/
theorem primes (f : ℕ → ℝ) (hf : IsWeight f) (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X])
    (hd : 2 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', (f n : ℂ) * e (γ * (sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * (N : ℝ) ^ (1 - c) := by
  sorry

/-- Spec.H4.Gelfond: `s_b(P(n))` and `s_b(P(p))` equidistribute in residue classes modulo every
`m` coprime to `b - 1`; degree `d ≥ 2`. -/
theorem gelfond (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 2 ≤ P.natDegree)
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

end H4L.Spec
