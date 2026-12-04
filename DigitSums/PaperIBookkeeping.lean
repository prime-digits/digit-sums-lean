import Mathlib

/-!
# Paper I, Proposition 6.3: the bookkeeping (F4)

Paper: `papers/paper-I-three-summands/digit_sums_three_primes.tex`, proof of Proposition
`prop:main` (6.3).

* `telescope3`: if `|w_i| = 1` and `|w_i - w̃_i| ≤ ē_i`, then
  `|∏ w_i - ∏ w̃_i| ≤ Σ_i ē_i ∏_{j ≠ i} (1 + ē_j) ≤ Σ_i (ē_i + 2 ē_i² + ē_i³)`
  ("Replacing `w_i` by `w̃_i`", with `2xy ≤ x² + y²` and `3xyz ≤ x³ + y³ + z³`).
* `classes_partition`: for the relation "far" (`|a_j ϑ_i - a_i ϑ_j| > ε` for some pair; the paper's
  `ε` here is `2AP/X`), with `ε ≥ 0`, every triple lies in exactly one of the classes (1) `ϑ = 0`,
  (2) far, (3) `ϑ ≠ 0` and not far.
-/

namespace DigitSums

/-- **The telescoping bound** of Proposition 6.3. -/
theorem telescope3 {w₁ w₂ w₃ v₁ v₂ v₃ : ℂ} {e₁ e₂ e₃ : ℝ} (h₁ : ‖w₁‖ = 1) (h₂ : ‖w₂‖ = 1)
    (h₃ : ‖w₃‖ = 1) (d₁ : ‖w₁ - v₁‖ ≤ e₁) (d₂ : ‖w₂ - v₂‖ ≤ e₂) (d₃ : ‖w₃ - v₃‖ ≤ e₃) :
    ‖w₁ * w₂ * w₃ - v₁ * v₂ * v₃‖ ≤
      e₁ * (1 + e₂) * (1 + e₃) + e₂ * (1 + e₁) * (1 + e₃) + e₃ * (1 + e₁) * (1 + e₂) ∧
    e₁ * (1 + e₂) * (1 + e₃) + e₂ * (1 + e₁) * (1 + e₃) + e₃ * (1 + e₁) * (1 + e₂) ≤
      (e₁ + 2 * e₁ ^ 2 + e₁ ^ 3) + (e₂ + 2 * e₂ ^ 2 + e₂ ^ 3) + (e₃ + 2 * e₃ ^ 2 + e₃ ^ 3) := by
  have e₁0 : 0 ≤ e₁ := (norm_nonneg _).trans d₁
  have e₂0 : 0 ≤ e₂ := (norm_nonneg _).trans d₂
  have e₃0 : 0 ≤ e₃ := (norm_nonneg _).trans d₃
  have nv₁ : ‖v₁‖ ≤ 1 + e₁ := by
    have := norm_sub_le w₁ (w₁ - v₁); rw [sub_sub_cancel] at this; linarith
  have nv₂ : ‖v₂‖ ≤ 1 + e₂ := by
    have := norm_sub_le w₂ (w₂ - v₂); rw [sub_sub_cancel] at this; linarith
  have nv₃ : ‖v₃‖ ≤ 1 + e₃ := by
    have := norm_sub_le w₃ (w₃ - v₃); rw [sub_sub_cancel] at this; linarith
  constructor
  · have e : w₁ * w₂ * w₃ - v₁ * v₂ * v₃ =
        (w₁ - v₁) * w₂ * w₃ + v₁ * (w₂ - v₂) * w₃ + v₁ * v₂ * (w₃ - v₃) := by ring
    rw [e]
    refine (norm_add₃_le).trans ?_
    simp only [norm_mul, h₂, h₃, mul_one]
    have t1 : ‖w₁ - v₁‖ ≤ e₁ * (1 + e₂) * (1 + e₃) := by
      nlinarith [mul_nonneg e₁0 e₂0, mul_nonneg e₁0 e₃0, mul_nonneg (mul_nonneg e₁0 e₂0) e₃0]
    have t2 : ‖v₁‖ * ‖w₂ - v₂‖ ≤ e₂ * (1 + e₁) * (1 + e₃) := by
      have := mul_le_mul nv₁ d₂ (norm_nonneg _) (by linarith)
      nlinarith [mul_nonneg (mul_nonneg e₂0 (by linarith : (0 : ℝ) ≤ 1 + e₁)) e₃0]
    have t3 : ‖v₁‖ * ‖v₂‖ * ‖w₃ - v₃‖ ≤ e₃ * (1 + e₁) * (1 + e₂) := by
      have h12 := mul_le_mul nv₁ nv₂ (norm_nonneg _) (by linarith)
      have := mul_le_mul h12 d₃ (norm_nonneg _) (by positivity)
      linarith
    linarith
  · nlinarith [sq_nonneg (e₁ - e₂), sq_nonneg (e₁ - e₃), sq_nonneg (e₂ - e₃),
      mul_nonneg e₁0 e₂0, mul_nonneg e₁0 e₃0, mul_nonneg e₂0 e₃0,
      mul_nonneg (mul_nonneg e₁0 e₂0) e₃0, mul_nonneg e₁0 (sq_nonneg (e₂ - e₃)),
      mul_nonneg e₂0 (sq_nonneg (e₁ - e₃)), mul_nonneg e₃0 (sq_nonneg (e₁ - e₂)),
      mul_nonneg (add_nonneg (add_nonneg e₁0 e₂0) e₃0)
        (add_nonneg (add_nonneg (sq_nonneg (e₁ - e₂)) (sq_nonneg (e₁ - e₃))) (sq_nonneg (e₂ - e₃)))]

/-- `ϑ` is *far*: `|a_j ϑ_i - a_i ϑ_j| > ε` for some pair `i ≠ j`. -/
def IsFar (a : Fin 3 → ℝ) (ε : ℝ) (ϑ : Fin 3 → ℝ) : Prop :=
  ∃ i j, i ≠ j ∧ ε < |a j * ϑ i - a i * ϑ j|

/-- **The three classes partition the triples** (for `ε ≥ 0`): exactly one of (1) `ϑ = 0`,
(2) far, (3) `ϑ ≠ 0` and not far holds. -/
theorem classes_partition (a : Fin 3 → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (ϑ : Fin 3 → ℝ) :
    (ϑ = 0 ∧ ¬ IsFar a ε ϑ ∧ ¬ (ϑ ≠ 0 ∧ ¬ IsFar a ε ϑ)) ∨
    (ϑ ≠ 0 ∧ IsFar a ε ϑ ∧ ¬ (ϑ ≠ 0 ∧ ¬ IsFar a ε ϑ)) ∨
    (ϑ ≠ 0 ∧ ¬ IsFar a ε ϑ) := by
  by_cases h0 : ϑ = 0
  · left
    refine ⟨h0, ?_, fun h => h.1 h0⟩
    rintro ⟨i, j, _, hij⟩
    rw [h0] at hij; simp at hij; linarith
  · by_cases hf : IsFar a ε ϑ
    · exact Or.inr (Or.inl ⟨h0, hf, fun h => h.2 hf⟩)
    · exact Or.inr (Or.inr ⟨h0, hf⟩)

end DigitSums

#print axioms DigitSums.telescope3
#print axioms DigitSums.classes_partition
