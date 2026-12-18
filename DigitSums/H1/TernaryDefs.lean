import Mathlib
import DigitSums.H1.Spec
import DigitSums.H1.Defs

/-!
# Shared definitions for the `thm:quarter` chain (`Spec.ternary`). Definitions only.

Source: `Paper1-v2.5-final.tex`, proof of `thm:quarter` (label `thm:quarter`).

`coreStatement ψ` is the statement left after the interval separations (steps (a), (b) of
`status/RESIDUAL.md`): for every real modulation `θ` and every uniformly subpower bounded `v`,
with `W = AB` and `g(w) = ψ(w/W) e(θw) Σ_{x∼A, x|w} v_x`,
`Σ_{q∼Q} Σ_{z∼C, (z,q)=1} |Σ_{w ≡ b_q z̄ (q)} g(w) e(ξzw)| ≪ N^{1-c}`.
This is exactly the object that the paper's proof treats from "Accordingly take g(w) = …"
onwards (Cauchy in `q,z`, the `d ≤ D₀` / `d > D₀` branches and (Q2)); the modulation `e(θw)`
only gives the constant phase `e(θl)` in each shifted correlation `S(l,t)`.

Rigor: definitions only.
-/

open Finset

noncomputable section

namespace DigitSums.H1

/-- `Σ_{x∼A, x | w} v_x`. -/
def divW (A : ℝ) (v : ℕ → ℂ) (w : ℕ) : ℂ :=
  ∑ x ∈ Spec.dy A, if x ∣ w then v x else 0

/-- The inner `w`-sum of the core statement for one modulus `q`, one `z` and residue `b`. -/
def coreInner (ψ : ℝ → ℝ) (W ξ θ A : ℝ) (v : ℕ → ℂ) (q z b : ℕ) : ℂ :=
  ∑ w ∈ Finset.Icc 1 ⌊8 * W⌋₊,
    if z * w ≡ b [MOD q] then
      (ψ (w / W) : ℂ) * Spec.e (ξ * ((z * w : ℕ) : ℝ) + θ * w) * divW A v w
    else 0

/-- `Σ_{q∼Q} Σ_{z∼C, (z,q)=1} |coreInner|`, with `W = AB`. -/
def coreSum (ψ : ℝ → ℝ) (A B C Q ξ θ : ℝ) (v : ℕ → ℂ) (bq : ℕ → ℕ) : ℝ :=
  ∑ q ∈ Spec.dyadic Q, ∑ z ∈ (Spec.dy C).filter (fun z => Nat.Coprime z q),
    ‖coreInner ψ (A * B) ξ θ A v q z (bq q)‖

/-- The core of `thm:quarter` for a fixed cutoff `ψ`, under the hypotheses (Q1) of the Spec. -/
def coreStatement (ψ : ℝ → ℝ) : Prop :=
  ∀ (ε δ σ : ℝ), 0 < ε → 0 < δ → 0 < σ → ∀ (Bd : ℝ → ℝ),
  ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ,
    ∀ (N A B C Q ξ : ℝ), 2 ≤ N → 1 ≤ A → 1 ≤ B → 1 ≤ C → A * B * C = N →
      N ^ (2 / 5 : ℝ) ≤ Q → Q ≤ N ^ (1 / 2 - ε) →
      Q ^ (1 / 2 : ℝ) * N ^ δ ≤ C → C ≤ Q → A ≤ N ^ (1 / 4 - δ) →
      Spec.heightAtLeast N ξ (N ^ σ) →
    ∀ (θ : ℝ) (v : ℕ → ℂ), Spec.SubpowerBy Bd N v →
    ∀ (bq : ℕ → ℕ), (∀ q, Nat.Coprime (bq q) q) →
      coreSum ψ A B C Q ξ θ v bq ≤ K * N ^ (1 - c)

end DigitSums.H1
