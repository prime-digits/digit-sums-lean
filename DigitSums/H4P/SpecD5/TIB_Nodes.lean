import DigitSums.H4P.SpecD5.TIB_Gallagher

/-!
# H4P.SpecD5.TIB_Nodes — named intermediate nodes for `cor:typeI-bilinear`

Paper 4 v8, App. L, proof of `cor:typeI-bilinear` (l.1586–1606). Notation:
`A_m^w(α) = ∑_{X<mn≤2X} w(n) g(P(mn)) e(αmn)`, so `S_I = ∑_m a_m A_m^1` and
`S_I^{log} = ∑_m a_m A_m^{log}`.

* `SingleMNode`  — `eq:appJ-single-m` (l.1590), for `w = 1` and `w = log`, in the combined form
  that the corollary needs (`∫ ‖A_m^1‖² + (log X)^{-2} ‖A_m^{log}‖²`).
* `DivisorNode`  — `M^{-1} ∑_{M≤m<2M} τ_k(m)² ≪_k (log 2M + 1)^{k²-1}` (l.1606, "the final claim
  follows from …"). Falsified numerically in `d1220-scripts/tib_falsify.py` (no counterexample;
  ratios bounded for `k = 1, 2, 3`, `M ≤ 1000`).
-/

open Finset MeasureTheory

namespace H4P.SpecD5.TIB

open H4P.SpecHL H4P.SpecD5

/-- `A_m^w(α) = ∑_{X<mn≤2X} w(n) g(P(mn)) e(αmn)`. -/
noncomputable def Am (b : ℕ) (γ : ℝ) (a₂ a₁ a₀ : ℤ) (X : ℝ) (m : ℕ) (w : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ n ∈ hypN X m, w n * gDig b γ (quadZ a₂ a₁ a₀ ((m * n : ℕ) : ℤ)) * e (α * ((m * n : ℕ) : ℝ))

/-- The log weight. -/
noncomputable def wlog (n : ℕ) : ℂ := (Real.log n : ℂ)

/-- The single-`m` local mean square `∫_{|α-θ|≤1/(2V)} ‖A_m^1‖² + (log X)^{-2} ‖A_m^{log}‖²`. -/
noncomputable def singleLHS (b : ℕ) (γ : ℝ) (a₂ a₁ a₀ : ℤ) (X V : ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  ∫ α in Set.Icc (θ - 1 / (2 * V)) (θ + 1 / (2 * V)),
    (‖Am b γ a₂ a₁ a₀ X m (fun _ => 1) α‖ ^ 2 +
      ((Real.log X) ^ 2)⁻¹ * ‖Am b γ a₂ a₁ a₀ X m wlog α‖ ^ 2)

/-- **Node `eq:appJ-single-m`** (App. L, l.1590), combined for both weights: there are
`X₁(b,γ,P) ≥ 2` and `C ≥ 0` (before `β`) such that for `β ∈ (0,1]`, `V = X^β`, `X ≥ X₁`, every
integer `1 ≤ m` with `m < 2X^{(9/20)δ₁^*}` and `m < V/3`, and every `θ`,
`singleLHS ≤ C (X/m²)(X^{-σ^*/41} + m/V)`. -/
def SingleMNode (b : ℕ) (γ : ℝ) (a₂ a₁ a₀ : ℤ) : Prop :=
  ∃ X₁ : ℝ, 2 ≤ X₁ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 0 < β → β ≤ 1 → ∀ X : ℝ, X₁ ≤ X →
    ∀ m : ℕ, 1 ≤ m → (m : ℝ) < 2 * X ^ ((9 / 20) * delta1Star b γ) → (m : ℝ) < X ^ β / 3 →
    ∀ θ : ℝ, singleLHS b γ a₂ a₁ a₀ X (X ^ β) m θ ≤
      C * (X / (m : ℝ) ^ 2) * (X ^ (-(sigmaStar b γ / 41)) + m / X ^ β)

/-- **Node (divisor moment)**: for every `k ≥ 1` there is `D` with
`∑_{M≤m<2M} τ_k(m)² ≤ D · M · (log 2M + 1)^{k²-1}` for all real `M ≥ 1`. -/
def DivisorNode : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ D : ℝ, 0 ≤ D ∧ ∀ M : ℝ, 1 ≤ M →
    ∑ m ∈ dyadM M, ((tauK k m : ℝ)) ^ 2 ≤ D * M * (Real.log (2 * M) + 1) ^ (k ^ 2 - 1)

end H4P.SpecD5.TIB
