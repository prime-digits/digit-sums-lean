import Mathlib
import DigitSums.Inputs

/-!
# Frozen statements: Paper 1 (v7.5) Subsection 3.1, `thm:collective-level` and `cor:collective-thresholds` (run Q13206)

STATEMENTS ONLY. Each theorem below is stated with `sorry`; this file is frozen and never edited.
Proofs live in the sibling modules of `DigitSums/H1/Q13206/`, which import this file unchanged.

Anchor: `series/H1/final-1217/v7.5/Paper1-v7.5.tex`, Theorem `thm:collective-level` (l. 816) and
Corollary `cor:collective-thresholds` (l. 829).

Readings chosen where the source is informal (recorded in the run report):
* `max_{(a,q)=1} max_{y≤N}` inside `∑_q` is encoded by universally quantified choice functions
  `a q`, `y q` (equivalent, since every max is over a finite set). `y q` is a natural number
  (the sums only depend on `⌊y⌋`).
* "≪_{b,α,θ}" becomes `∃ K, ...` with `K` and `c` chosen after `b, α, f, θ`, before `N`.
* "Using GRH for Dirichlet L-functions [Alp26]" is the explicit hypothesis `DigitSums.Inputs.GRH`.
* `T_2^*`-invariant probability measures on `ℝ/ℤ` are encoded as Borel probability measures on `ℝ`
  carried by `[0,1)` and invariant against continuous 1-periodic test functions (equivalent to
  measures on the circle).
* `-(b-1)α ≡ d = ‖(b-1)α‖ (mod 1)` after conjugation (proof of `lem:entropy-half`): the
  shift in `T_p` is `d = dist((b-1)α, ℤ)`.
* `w_j(y) = z(y)/(b z(x_j))`, `z = |sin π ·|`, `x_j = (y+j)/b`, with the limiting weight `1` when
  `sin(π x_j) = 0` (then `y ∈ ℤ`, and the limit of `z(y)/(b z(x_j))` is `1`).
* `Λ, μ, λ` with `λ(n) = (-1)^{Ω(n)}`, sums over `n ≥ 1`.
-/

open Finset MeasureTheory
open scoped BigOperators

noncomputable section

namespace DigitSums.H1.Q13206.Spec

/-- `e(x) = exp(2πix)`. -/
def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

/-- Base-`b` sum of digits `s_b(n)`. -/
def digitSum (b n : ℕ) : ℕ := (Nat.digits b n).sum

/-- Arithmetic weight tag `f ∈ {Λ, μ, λ}`. -/
inductive ArithWeight
  | vonMangoldt
  | mobius
  | liouville

/-- `Λ(n)`, `μ(n)`, `λ(n) = (-1)^{Ω(n)}` as real numbers. -/
def wtVal : ArithWeight → ℕ → ℝ
  | .vonMangoldt, n => ArithmeticFunction.vonMangoldt n
  | .mobius, n => (ArithmeticFunction.moebius n : ℝ)
  | .liouville, n => (-1 : ℝ) ^ (ArithmeticFunction.cardFactors n)

/-- `z(y) = |sin πy|`. -/
def zf (y : ℝ) : ℝ := |Real.sin (Real.pi * y)|

/-- The weight `w_j(y) = z(y)/(b z(x_j))`, `x_j = (y+j)/b`, with limiting weight `1` where
`sin(π x_j) = 0`. -/
def wgt (b : ℕ) (j : ℕ) (y : ℝ) : ℝ :=
  if Real.sin (Real.pi * ((y + j) / b)) = 0 then 1
  else zf y / ((b : ℝ) * zf ((y + j) / b))

/-- `d = ‖(b-1)α‖`, the distance from `(b-1)α` to the nearest integer. -/
def dd (b : ℕ) (α : ℝ) : ℝ := |((b : ℝ) - 1) * α - round (((b : ℝ) - 1) * α)|

/-- The Markov operator `T_2 g(y) = ∑_{j<b} w_j(y)^2 g(x_j + d)`. -/
def T2 (b : ℕ) (α : ℝ) (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑ j ∈ range b, (wgt b j y) ^ 2 * g ((y + j) / b + dd b α)

/-- `H(y) = ∑_{j<b} w_j(y)^2 log(1/w_j(y))`. -/
def Hent (b : ℕ) (y : ℝ) : ℝ :=
  ∑ j ∈ range b, (wgt b j y) ^ 2 * Real.log (1 / wgt b j y)

/-- `ν` is a `T_2^*`-invariant probability measure on `ℝ/ℤ`, realised on `[0,1)`. -/
def IsT2Inv (b : ℕ) (α : ℝ) (ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure ν ∧ ν (Set.Ico (0 : ℝ) 1) = 1 ∧
    ∀ g : ℝ → ℝ, Continuous g → (∀ x, g (x + 1) = g x) →
      ∫ y, T2 b α g y ∂ν = ∫ y, g y ∂ν

/-- `γ(b,α) = sup_{μ = T_2^* μ} (log b)^{-1} ∫ H dμ`. -/
def gamma (b : ℕ) (α : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ ν : Measure ℝ, IsT2Inv b α ν ∧ r = (Real.log b)⁻¹ * ∫ y, Hent b y ∂ν}

/-- `θ_coll(b,α) = min(1/2, 1/2 - 2γ(b,α))`. -/
def thetaColl (b : ℕ) (α : ℝ) : ℝ := min (1 / 2) (1 / 2 - 2 * gamma b α)

/-- Arithmetic progression discrepancy of `f(n) e(α s_b(n))` over `n ≤ y`, `n ≡ a (q)`. -/
def disc (f : ArithWeight) (b : ℕ) (α : ℝ) (y q a : ℕ) : ℂ :=
  (∑ n ∈ (Icc 1 y).filter (fun n => n % q = a % q),
      (wtVal f n : ℂ) * e (α * digitSum b n)) -
  ((Nat.totient q : ℂ)⁻¹ *
    ∑ n ∈ (Icc 1 y).filter (fun n => Nat.Coprime n q), (wtVal f n : ℂ) * e (α * digitSum b n))

/-- **Theorem `thm:collective-level`** (collective-`L²` level for the full digit-sum phase). -/
theorem Spec_thm_collective_level (hGRH : DigitSums.Inputs.GRH)
    (b : ℕ) (hb : 2 ≤ b) (α : ℝ) (hα : ∀ k : ℤ, ((b : ℝ) - 1) * α ≠ k)
    (f : ArithWeight) (θ : ℝ) (hθ0 : 0 < θ) (hθ : θ < thetaColl b α) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ (a y : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) → (∀ q, y q ≤ N) →
        ∑ q ∈ Icc 1 ⌊(N : ℝ) ^ θ⌋₊, ‖disc f b α (y q) q (a q)‖ ≤ K * (N : ℝ) ^ (1 - c) := by
  sorry

/-- `t = b(b+1) sin²(π(b-1)α) / ((b-1)² + 4b sin²(π(b-1)α))`. -/
def tpar (b : ℕ) (α : ℝ) : ℝ :=
  (b : ℝ) * (b + 1) * Real.sin (Real.pi * ((b : ℝ) - 1) * α) ^ 2 /
    (((b : ℝ) - 1) ^ 2 + 4 * b * Real.sin (Real.pi * ((b : ℝ) - 1) * α) ^ 2)

/-- **Corollary `cor:collective-thresholds`** (explicit thresholds beyond `2/5` and `4/9`). -/
theorem Spec_cor_collective_thresholds
    (b : ℕ) (hb : 2 ≤ b) (α : ℝ) (hα : ∀ k : ℤ, ((b : ℝ) - 1) * α ≠ k) :
    (2 / 5 < thetaColl b α ↔ gamma b α < 1 / 20) ∧
    (4 / 9 < thetaColl b α ↔ gamma b α < 1 / 36) ∧
    gamma b α ≤ (2 * Real.log b)⁻¹ *
      min 1.581 ((1 - 4 / Real.pi ^ 2) * tpar b α * Real.log (1 / tpar b α) + 2.47 * tpar b α) ∧
    ((0 < dd b α ∧ dd b α ≤ 0.015) ∨ (7.4e6 : ℝ) ≤ b → 2 / 5 < thetaColl b α) ∧
    ((0 < dd b α ∧ dd b α ≤ 0.011) ∨ (2.3e12 : ℝ) ≤ b → 4 / 9 < thetaColl b α) := by
  sorry

end DigitSums.H1.Q13206.Spec
