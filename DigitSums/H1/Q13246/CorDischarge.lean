import Mathlib
import DigitSums.H1.Q13206.Spec
import DigitSums.H1.Q13206.CorSmall
import DigitSums.H1.Q13246.Core9

/-!
# Q13246: `Spec_cor_collective_thresholds` discharged (Paper 1 v7.5/v7.7, `cor:collective-thresholds`)

`EntropyBound` (the entropy bound `γ(b,α) ≤ (2 log b)⁻¹ min(1.581, c₀ t log(1/t) + c₁ t)`,
first half of Step 3, via Euler partial fractions, majorization at `u = 1/2`, subadditivity of
`-x log x`, Jensen with the stationary moment `μ(z²) = t`) is now a theorem
(`DigitSums.H1.Q13246.entropy_bound`), so `cor_of_entropy_bound` has no hypothesis left.
The statement below is character-for-character the frozen `Spec_cor_collective_thresholds`.
-/

open Real
noncomputable section
namespace DigitSums.H1.Q13246

open DigitSums.H1.Q13206.Spec

theorem entropyBound_holds (b : ℕ) (hb : 2 ≤ b) (α : ℝ) :
    DigitSums.H1.Q13206.CorSmall.EntropyBound b α :=
  entropy_bound b hb α

/-- **Corollary `cor:collective-thresholds`**, same statement as the frozen
`DigitSums.H1.Q13206.Spec.Spec_cor_collective_thresholds`, now proved. -/
theorem cor_collective_thresholds_proved
    (b : ℕ) (hb : 2 ≤ b) (α : ℝ) (hα : ∀ k : ℤ, ((b : ℝ) - 1) * α ≠ k) :
    (2 / 5 < thetaColl b α ↔ gamma b α < 1 / 20) ∧
    (4 / 9 < thetaColl b α ↔ gamma b α < 1 / 36) ∧
    gamma b α ≤ (2 * Real.log b)⁻¹ *
      min 1.581 ((1 - 4 / Real.pi ^ 2) * tpar b α * Real.log (1 / tpar b α) + 2.47 * tpar b α) ∧
    ((0 < dd b α ∧ dd b α ≤ 0.015) ∨ (7.4e6 : ℝ) ≤ b → 2 / 5 < thetaColl b α) ∧
    ((0 < dd b α ∧ dd b α ≤ 0.011) ∨ (2.3e12 : ℝ) ≤ b → 4 / 9 < thetaColl b α) :=
  DigitSums.H1.Q13206.CorSmall.cor_of_entropy_bound b hb α hα (entropyBound_holds b hb α)

/-- fidelity check: the proved statement is the frozen Spec statement (same type). -/
example : (∀ (b : ℕ) (hb : 2 ≤ b) (α : ℝ) (hα : ∀ k : ℤ, ((b : ℝ) - 1) * α ≠ k),
    (2 / 5 < thetaColl b α ↔ gamma b α < 1 / 20) ∧
    (4 / 9 < thetaColl b α ↔ gamma b α < 1 / 36) ∧
    gamma b α ≤ (2 * Real.log b)⁻¹ *
      min 1.581 ((1 - 4 / Real.pi ^ 2) * tpar b α * Real.log (1 / tpar b α) + 2.47 * tpar b α) ∧
    ((0 < dd b α ∧ dd b α ≤ 0.015) ∨ (7.4e6 : ℝ) ≤ b → 2 / 5 < thetaColl b α) ∧
    ((0 < dd b α ∧ dd b α ≤ 0.011) ∨ (2.3e12 : ℝ) ≤ b → 4 / 9 < thetaColl b α)) =
  (∀ (b : ℕ) (hb : 2 ≤ b) (α : ℝ) (hα : ∀ k : ℤ, ((b : ℝ) - 1) * α ≠ k),
    (2 / 5 < thetaColl b α ↔ gamma b α < 1 / 20) ∧
    (4 / 9 < thetaColl b α ↔ gamma b α < 1 / 36) ∧
    gamma b α ≤ (2 * Real.log b)⁻¹ *
      min 1.581 ((1 - 4 / Real.pi ^ 2) * tpar b α * Real.log (1 / tpar b α) + 2.47 * tpar b α) ∧
    ((0 < dd b α ∧ dd b α ≤ 0.015) ∨ (7.4e6 : ℝ) ≤ b → 2 / 5 < thetaColl b α) ∧
    ((0 < dd b α ∧ dd b α ≤ 0.011) ∨ (2.3e12 : ℝ) ≤ b → 4 / 9 < thetaColl b α)) := rfl

end DigitSums.H1.Q13246
end

#print axioms DigitSums.H1.Q13246.cor_collective_thresholds_proved
#print axioms DigitSums.H1.Q13246.entropy_bound
