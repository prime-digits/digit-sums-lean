import Mathlib.Tactic

/-!
# S012 v4 Exponent Ledger Verification (Q052 §6)

Formal verification of all 14 symbolic rational exponent inequalities in
`notes/exchange/out/gemini/Q052/s012_v4.md` §6 (`md5 311e9fff`).

All 14 constraints are proved symbolically over `ℚ` for every `A₀ ≥ 12` and
every `c₀ > 0`, with `ε₀ = 1/100`, `η_dig = 1/8`, `η_good = 1/1600`, and
`τ* = min (1 / (18 * A₀)) (min (η_good / 10) (c₀ / 40))`.
-/

namespace DigitSums.S012V4Exponents

/-- Fixed rational parameters from Q052 §6. -/
def eps0 : ℚ := 1 / 100
def eta_dig : ℚ := 1 / 8
def eta_good : ℚ := 1 / 1600

/-- Symbolic small exponent `τ*` as a function of `A₀` and `c₀`. -/
def tauStar (A₀ c₀ : ℚ) : ℚ :=
  min (1 / (18 * A₀)) (min (eta_good / 10) (c₀ / 40))

lemma tauStar_pos {A₀ c₀ : ℚ} (hA : 12 ≤ A₀) (hc : 0 < c₀) :
    0 < tauStar A₀ c₀ := by
  unfold tauStar eta_good
  refine lt_min ?_ (lt_min ?_ ?_)
  · positivity
  · norm_num
  · linarith

lemma tauStar_le_inv_18A {A₀ c₀ : ℚ} :
    tauStar A₀ c₀ ≤ 1 / (18 * A₀) :=
  min_le_left _ _

lemma tauStar_le_eta_good_div_10 {A₀ c₀ : ℚ} :
    tauStar A₀ c₀ ≤ eta_good / 10 :=
  le_trans (min_le_right _ _) (min_le_left _ _)

lemma tauStar_le_1_div_16000 {A₀ c₀ : ℚ} :
    tauStar A₀ c₀ ≤ 1 / 16000 := by
  have h := tauStar_le_eta_good_div_10 (A₀ := A₀) (c₀ := c₀)
  unfold eta_good at h
  linarith

lemma tauStar_le_c0_div_40 {A₀ c₀ : ℚ} :
    tauStar A₀ c₀ ≤ c₀ / 40 :=
  le_trans (min_le_right _ _) (min_le_right _ _)

/-- Constraint 1: `7 * τ* < 1` (in fact `7 * τ* ≤ 7 / 16000`). -/
theorem constraint_01 {A₀ c₀ : ℚ} :
    7 * tauStar A₀ c₀ ≤ 7 / 16000 ∧ 7 * tauStar A₀ c₀ < 1 := by
  have h := tauStar_le_1_div_16000 (A₀ := A₀) (c₀ := c₀)
  constructor <;> linarith

/-- Constraint 2: `9 * τ* ≤ 1 / (2 * A₀)`. -/
theorem constraint_02 {A₀ c₀ : ℚ} (hA : 12 ≤ A₀) :
    9 * tauStar A₀ c₀ ≤ 1 / (2 * A₀) := by
  have h := tauStar_le_inv_18A (A₀ := A₀) (c₀ := c₀)
  have hApos : (0 : ℚ) < A₀ := by linarith
  have heq : 9 * (1 / (18 * A₀)) = 1 / (2 * A₀) := by
    field_simp
    ring
  calc 9 * tauStar A₀ c₀ ≤ 9 * (1 / (18 * A₀)) := by linarith
    _ = 1 / (2 * A₀) := heq

/-- Constraint 3: `c₀ / (4 * τ*) ≥ 10`. -/
theorem constraint_03 {A₀ c₀ : ℚ} (hA : 12 ≤ A₀) (hc : 0 < c₀) :
    10 ≤ c₀ / (4 * tauStar A₀ c₀) := by
  have hpos : 0 < tauStar A₀ c₀ := tauStar_pos hA hc
  have hle : tauStar A₀ c₀ ≤ c₀ / 40 := tauStar_le_c0_div_40
  rw [le_div_iff₀ (by linarith : (0 : ℚ) < 4 * tauStar A₀ c₀)]
  linarith

/-- Constraint 4: `min (τ*/2) (min (5*τ*/2) (1/5)) = τ*/2`. -/
theorem constraint_04 {A₀ c₀ : ℚ} (hA : 12 ≤ A₀) (hc : 0 < c₀) :
    min (tauStar A₀ c₀ / 2) (min (5 * tauStar A₀ c₀ / 2) (1 / 5)) = tauStar A₀ c₀ / 2 := by
  have hpos : 0 < tauStar A₀ c₀ := tauStar_pos hA hc
  have hle : tauStar A₀ c₀ ≤ 1 / 16000 := tauStar_le_1_div_16000
  rw [min_eq_left (by linarith : 5 * tauStar A₀ c₀ / 2 ≤ 1 / 5)]
  exact min_eq_left (by linarith)

/-- Constraint 5: `(1/2 + 5 - 7) * τ* = -(3/2) * τ* ≤ -(1/2) * τ*` (margin `+τ*`). -/
theorem constraint_05 {A₀ c₀ : ℚ} (hA : 12 ≤ A₀) (hc : 0 < c₀) :
    ((1 / 2 : ℚ) + 5 - 7) * tauStar A₀ c₀ = -(3 / 2) * tauStar A₀ c₀ ∧
    -(3 / 2) * tauStar A₀ c₀ ≤ -(1 / 2) * tauStar A₀ c₀ := by
  have hpos : 0 < tauStar A₀ c₀ := tauStar_pos hA hc
  constructor <;> linarith

/-- Constraint 6: `min (1/2 - 3*τ*) (min (5*τ*/2) (1/5)) = 5*τ*/2 > τ*/2`. -/
theorem constraint_06 {A₀ c₀ : ℚ} (hA : 12 ≤ A₀) (hc : 0 < c₀) :
    min (1 / 2 - 3 * tauStar A₀ c₀) (min (5 * tauStar A₀ c₀ / 2) (1 / 5)) =
      5 * tauStar A₀ c₀ / 2 ∧
    tauStar A₀ c₀ / 2 < 5 * tauStar A₀ c₀ / 2 := by
  have hpos : 0 < tauStar A₀ c₀ := tauStar_pos hA hc
  have hle : tauStar A₀ c₀ ≤ 1 / 16000 := tauStar_le_1_div_16000
  constructor
  · rw [min_eq_left (by linarith : 5 * tauStar A₀ c₀ / 2 ≤ 1 / 5)]
    exact min_eq_right (by linarith)
  · linarith

/-- Constraint 7: `σ₁ < τ*/4 → -τ*/2 + σ₁ < -τ*/4`. -/
theorem constraint_07 {A₀ c₀ σ₁ : ℚ} (hσ : σ₁ < tauStar A₀ c₀ / 4) :
    -tauStar A₀ c₀ / 2 + σ₁ < -tauStar A₀ c₀ / 4 := by
  linarith

/-- Constraint 8: `-(5 - 1/4) * τ* + (1/2) * τ* = -(17/4) * τ* < -(3/2) * τ*`. -/
theorem constraint_08 {A₀ c₀ : ℚ} (hA : 12 ≤ A₀) (hc : 0 < c₀) :
    -(5 - 1 / 4 : ℚ) * tauStar A₀ c₀ + (1 / 2) * tauStar A₀ c₀ = -(17 / 4) * tauStar A₀ c₀ ∧
    -(17 / 4) * tauStar A₀ c₀ < -(3 / 2) * tauStar A₀ c₀ := by
  have hpos : 0 < tauStar A₀ c₀ := tauStar_pos hA hc
  constructor <;> linarith

/-- Constraint 9: quadratic phase error `(7 - 2 * (19/4) + 1) * τ* = -(3/2) * τ*`. -/
theorem constraint_09 {A₀ c₀ : ℚ} :
    ((7 : ℚ) - 2 * (19 / 4) + 1) * tauStar A₀ c₀ = -(3 / 2) * tauStar A₀ c₀ := by
  ring

/-- Constraint 10: `(15/2) * τ* ≤ 1/20`. -/
theorem constraint_10 {A₀ c₀ : ℚ} :
    (15 / 2) * tauStar A₀ c₀ ≤ 1 / 20 := by
  have hle : tauStar A₀ c₀ ≤ 1 / 16000 := tauStar_le_1_div_16000
  linarith

/-- Constraint 11: `(9/2) * τ* ≤ (1/2) * η_good` with margin `≥ (1/20) * η_good`. -/
theorem constraint_11 {A₀ c₀ : ℚ} :
    (9 / 2) * tauStar A₀ c₀ ≤ (1 / 2) * eta_good ∧
    (1 / 20) * eta_good ≤ (1 / 2) * eta_good - (9 / 2) * tauStar A₀ c₀ := by
  have hle : tauStar A₀ c₀ ≤ eta_good / 10 := tauStar_le_eta_good_div_10
  have hη : (0 : ℚ) < eta_good := by unfold eta_good; norm_num
  constructor <;> linarith

/-- Constraint 12: when `3*ζ - 1 - 2*ζ₂ < τ*/16`, both the saving `-(3/16)*τ*`
and the Chebyshev exponent `< 1 - τ*/8` hold. -/
theorem constraint_12 {A₀ c₀ ζ ζ₂ : ℚ}
    (hζ : 3 * ζ - 1 - 2 * ζ₂ < tauStar A₀ c₀ / 16) :
    (3 * ζ - 1 - 2 * ζ₂) - tauStar A₀ c₀ / 4 < -(3 / 16) * tauStar A₀ c₀ ∧
    1 + (3 * ζ - 1 - 2 * ζ₂) - tauStar A₀ c₀ / 4 + tauStar A₀ c₀ / 16 <
      1 - tauStar A₀ c₀ / 8 := by
  constructor <;> linarith

/-- Constraint 13: when `ζ - ζ₂ < τ*/16`, `(ζ - ζ₂) - τ*/4 < -(3/16)*τ* < -τ*/8`. -/
theorem constraint_13 {A₀ c₀ ζ ζ₂ : ℚ} (hA : 12 ≤ A₀) (hc : 0 < c₀)
    (hζ : ζ - ζ₂ < tauStar A₀ c₀ / 16) :
    (ζ - ζ₂) - tauStar A₀ c₀ / 4 < -(3 / 16) * tauStar A₀ c₀ ∧
    (ζ - ζ₂) - tauStar A₀ c₀ / 4 < -tauStar A₀ c₀ / 8 := by
  have hpos : 0 < tauStar A₀ c₀ := tauStar_pos hA hc
  constructor <;> linarith

/-- Constraint 14: `q_b ≤ 8 * R_b` implies `24 / q_perp ≤ 192 * R_b / (q_b * q_perp)`. -/
theorem constraint_14 {q_b q_perp R_b : ℚ}
    (hqb : 0 < q_b) (hqp : 0 < q_perp) (hR : q_b ≤ 8 * R_b) :
    24 / q_perp ≤ 192 * R_b / (q_b * q_perp) := by
  rw [div_le_div_iff₀ hqp (mul_pos hqb hqp)]
  nlinarith

/-- Master theorem bundling all 14 constraints of Q052 §6. -/
theorem q052_all_14_constraints {A₀ c₀ : ℚ} (hA : 12 ≤ A₀) (hc : 0 < c₀) :
    (7 * tauStar A₀ c₀ < 1) ∧
    (9 * tauStar A₀ c₀ ≤ 1 / (2 * A₀)) ∧
    (10 ≤ c₀ / (4 * tauStar A₀ c₀)) ∧
    (min (tauStar A₀ c₀ / 2) (min (5 * tauStar A₀ c₀ / 2) (1 / 5)) = tauStar A₀ c₀ / 2) ∧
    (((1 / 2 : ℚ) + 5 - 7) * tauStar A₀ c₀ ≤ -(1 / 2) * tauStar A₀ c₀) ∧
    (min (1 / 2 - 3 * tauStar A₀ c₀) (min (5 * tauStar A₀ c₀ / 2) (1 / 5)) =
      5 * tauStar A₀ c₀ / 2) ∧
    (∀ σ₁, σ₁ < tauStar A₀ c₀ / 4 → -tauStar A₀ c₀ / 2 + σ₁ < -tauStar A₀ c₀ / 4) ∧
    (-(5 - 1 / 4 : ℚ) * tauStar A₀ c₀ + (1 / 2) * tauStar A₀ c₀ < -(3 / 2) * tauStar A₀ c₀) ∧
    (((7 : ℚ) - 2 * (19 / 4) + 1) * tauStar A₀ c₀ = -(3 / 2) * tauStar A₀ c₀) ∧
    ((15 / 2) * tauStar A₀ c₀ ≤ 1 / 20) ∧
    ((9 / 2) * tauStar A₀ c₀ ≤ (1 / 2) * eta_good) ∧
    (∀ ζ ζ₂, 3 * ζ - 1 - 2 * ζ₂ < tauStar A₀ c₀ / 16 →
      1 + (3 * ζ - 1 - 2 * ζ₂) - tauStar A₀ c₀ / 4 + tauStar A₀ c₀ / 16 <
        1 - tauStar A₀ c₀ / 8) ∧
    (∀ ζ ζ₂, ζ - ζ₂ < tauStar A₀ c₀ / 16 →
      (ζ - ζ₂) - tauStar A₀ c₀ / 4 < -tauStar A₀ c₀ / 8) ∧
    (∀ q_b q_perp R_b : ℚ, 0 < q_b → 0 < q_perp → q_b ≤ 8 * R_b →
      24 / q_perp ≤ 192 * R_b / (q_b * q_perp)) := by
  exact ⟨
    (constraint_01 (A₀ := A₀) (c₀ := c₀)).2,
    constraint_02 hA,
    constraint_03 hA hc,
    constraint_04 hA hc,
    by rw [(constraint_05 hA hc).1]; exact (constraint_05 hA hc).2,
    (constraint_06 hA hc).1,
    fun _ h => constraint_07 h,
    by rw [(constraint_08 hA hc).1]; exact (constraint_08 hA hc).2,
    constraint_09,
    constraint_10,
    (constraint_11 (A₀ := A₀) (c₀ := c₀)).1,
    fun _ _ h => (constraint_12 h).2,
    fun _ _ h => (constraint_13 hA hc h).2,
    fun _ _ _ hqb hqp hR => constraint_14 hqb hqp hR
  ⟩

#print axioms constraint_01
#print axioms constraint_02
#print axioms constraint_03
#print axioms constraint_04
#print axioms constraint_05
#print axioms constraint_06
#print axioms constraint_07
#print axioms constraint_08
#print axioms constraint_09
#print axioms constraint_10
#print axioms constraint_11
#print axioms constraint_12
#print axioms constraint_13
#print axioms constraint_14
#print axioms q052_all_14_constraints

end DigitSums.S012V4Exponents
