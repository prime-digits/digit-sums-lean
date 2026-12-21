import Mathlib

/-! N3.11 (Q12954): exponent arithmetic of Steps 4-5 of app:lms (H4 v10.11, proof of thm:lms-all-scales).
  gap = (2-p)/2 - 2ω,  ε₁ = β₀ min(κ/4, gap/(8(ω+p))). -/

namespace LMSExp
open Real

/-- the paper's `gap`. -/
noncomputable def gap (p ω : ℝ) : ℝ := (2 - p) / 2 - 2 * ω
/-- the paper's `ε₁`. -/
noncomputable def eps1 (β₀ κ p ω : ℝ) : ℝ := β₀ * min (κ / 4) (gap p ω / (8 * (ω + p)))
/-- the saving exponent δ' (before absorbing logs). -/
noncomputable def delta' (β₀ κ p ω : ℝ) : ℝ :=
  min (eps1 β₀ κ p ω) (min (κ * β₀ / 2) (3 * β₀ * gap p ω / (4 * p)))

section
variable {β₀ κ p ω : ℝ}

theorem eps1_pos (hβ : 0 < β₀) (hκ : 0 < κ) (hp : 0 < p) (hω : 0 ≤ ω) (hg : 0 < gap p ω) :
    0 < eps1 β₀ κ p ω := by
  unfold eps1
  exact mul_pos hβ (lt_min (by positivity) (by positivity))

theorem eps1_le_kappa (hβ : 0 < β₀) (hκ : 0 < κ) (hp : 0 < p) (hω : 0 ≤ ω) (hg : 0 < gap p ω) :
    eps1 β₀ κ p ω ≤ β₀ * (κ / 4) :=
  mul_le_mul_of_nonneg_left (min_le_left _ _) hβ.le

theorem eps1_le_gap (hβ : 0 < β₀) (hκ : 0 < κ) (hp : 0 < p) (hω : 0 ≤ ω) (hg : 0 < gap p ω) :
    eps1 β₀ κ p ω ≤ β₀ * (gap p ω / (8 * (ω + p))) :=
  mul_le_mul_of_nonneg_left (min_le_right _ _) hβ.le

/-- Step 5, middle contribution: `X^{2ε₁ - κβ₀} ≤ X^{-κβ₀/2}` at exponent level. -/
theorem exp_arc (hβ : 0 < β₀) (hκ : 0 < κ) (hp : 0 < p) (hω : 0 ≤ ω) (hg : 0 < gap p ω) :
    2 * eps1 β₀ κ p ω - κ * β₀ ≤ -(κ * β₀ / 2) := by
  have := eps1_le_kappa hβ hκ hp hω hg
  nlinarith

/-- Step 5, third contribution: `-β₀ gap/p + ε₁(2ω+2p-2)/p ≤ -β₀ gap/p + β₀ gap/(4p)`. -/
theorem exp_minor (hβ : 0 < β₀) (hκ : 0 < κ) (hp : 0 < p) (hω : 0 ≤ ω) (hg : 0 < gap p ω) :
    -(β₀ * gap p ω / p) + eps1 β₀ κ p ω * (2 * ω + 2 * p - 2) / p
      ≤ -(β₀ * gap p ω / p) + β₀ * gap p ω / (4 * p) := by
  have h1 := eps1_le_gap hβ hκ hp hω hg
  have hωp : 0 < ω + p := by linarith
  have h2 : eps1 β₀ κ p ω * (8 * (ω + p)) ≤ β₀ * gap p ω := by
    calc _ ≤ (β₀ * (gap p ω / (8 * (ω + p)))) * (8 * (ω + p)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = β₀ * gap p ω := by field_simp
  have h3 : eps1 β₀ κ p ω * (2 * ω + 2 * p - 2) ≤ β₀ * gap p ω / 4 := by
    have := eps1_pos hβ hκ hp hω hg
    nlinarith
  have h4 : eps1 β₀ κ p ω * (2 * ω + 2 * p - 2) / p ≤ β₀ * gap p ω / 4 / p :=
    div_le_div_of_nonneg_right h3 hp.le
  have h5 : β₀ * gap p ω / 4 / p = β₀ * gap p ω / (4 * p) := by field_simp
  linarith

/-- All three Step 5 exponents are `≤ -δ'`, with `δ' > 0`. -/
theorem delta'_pos (hβ : 0 < β₀) (hκ : 0 < κ) (hp : 0 < p) (hω : 0 ≤ ω) (hg : 0 < gap p ω) :
    0 < delta' β₀ κ p ω := by
  unfold delta'
  exact lt_min (eps1_pos hβ hκ hp hω hg) (lt_min (by positivity) (by positivity))

theorem three_savings (hβ : 0 < β₀) (hκ : 0 < κ) (hp : 0 < p) (hω : 0 ≤ ω) (hg : 0 < gap p ω) :
    -(eps1 β₀ κ p ω) ≤ -(delta' β₀ κ p ω) ∧
    2 * eps1 β₀ κ p ω - κ * β₀ ≤ -(delta' β₀ κ p ω) ∧
    -(β₀ * gap p ω / p) + eps1 β₀ κ p ω * (2 * ω + 2 * p - 2) / p ≤ -(delta' β₀ κ p ω) := by
  have d1 : delta' β₀ κ p ω ≤ eps1 β₀ κ p ω := min_le_left _ _
  have d2 : delta' β₀ κ p ω ≤ κ * β₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have d3 : delta' β₀ κ p ω ≤ 3 * β₀ * gap p ω / (4 * p) :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨by linarith, by have := exp_arc hβ hκ hp hω hg; linarith, ?_⟩
  have := exp_minor hβ hκ hp hω hg
  have e : -(β₀ * gap p ω / p) + β₀ * gap p ω / (4 * p) = -(3 * β₀ * gap p ω / (4 * p)) := by
    field_simp; ring
  linarith

end

/-- Step 4 chain: `U ≤ Q ≤ b U X^ε` gives
`Q^{2ω/p} U^{-(2-p)/(2p)} (Q/U)^{2(p-1)/p} ≤ b^{(2ω+2p-2)/p} U^{-gap/p} X^{ε(2ω+2p-2)/p}`. -/
theorem step4_chain {p ω b U Q X ε : ℝ} (hp : 1 < p) (hω : 0 ≤ ω) (hb : 1 ≤ b)
    (hU : 1 ≤ U) (hUQ : U ≤ Q) (hQ : Q ≤ b * U * X ^ ε) (hX : 1 ≤ X) (hε : 0 ≤ ε) :
    Q ^ (2 * ω / p) * U ^ (-((2 - p) / (2 * p))) * (Q / U) ^ (2 * (p - 1) / p) ≤
      b ^ ((2 * ω + 2 * p - 2) / p) * U ^ (-(gap p ω / p)) * X ^ (ε * (2 * ω + 2 * p - 2) / p) := by
  have hp0 : 0 < p := by linarith
  have hU0 : 0 < U := by linarith
  have hQ0 : 0 < Q := by linarith
  have hb0 : 0 < b := by linarith
  have hXe : 1 ≤ X ^ ε := Real.one_le_rpow hX hε
  have ha : 0 ≤ 2 * ω / p := by positivity
  have hc : 0 ≤ 2 * (p - 1) / p := div_nonneg (by linarith) hp0.le
  have hQU : Q / U ≤ b * X ^ ε := by
    rw [div_le_iff₀ hU0]; nlinarith
  have s1 : Q ^ (2 * ω / p) ≤ (b * U * X ^ ε) ^ (2 * ω / p) := Real.rpow_le_rpow hQ0.le hQ ha
  have s2 : (Q / U) ^ (2 * (p - 1) / p) ≤ (b * X ^ ε) ^ (2 * (p - 1) / p) :=
    Real.rpow_le_rpow (by positivity) hQU hc
  have hUp : 0 < U ^ (-((2 - p) / (2 * p))) := by positivity
  calc Q ^ (2 * ω / p) * U ^ (-((2 - p) / (2 * p))) * (Q / U) ^ (2 * (p - 1) / p)
      ≤ (b * U * X ^ ε) ^ (2 * ω / p) * U ^ (-((2 - p) / (2 * p))) *
          (b * X ^ ε) ^ (2 * (p - 1) / p) := by gcongr
    _ = b ^ ((2 * ω + 2 * p - 2) / p) * U ^ (-(gap p ω / p)) * X ^ (ε * (2 * ω + 2 * p - 2) / p) := by
        have hX0 : 0 < X := by linarith
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hb0.le hU0.le,
          Real.mul_rpow hb0.le (by positivity),
          ← Real.rpow_mul hX0.le, ← Real.rpow_mul hX0.le]
        have eU : U ^ (2 * ω / p) * U ^ (-((2 - p) / (2 * p))) = U ^ (-(gap p ω / p)) := by
          rw [← Real.rpow_add hU0]; congr 1; unfold gap; field_simp; ring
        have eb : b ^ (2 * ω / p) * b ^ (2 * (p - 1) / p) = b ^ ((2 * ω + 2 * p - 2) / p) := by
          rw [← Real.rpow_add hb0]; congr 1; ring
        have eX : X ^ (ε * (2 * ω / p)) * X ^ (ε * (2 * (p - 1) / p)) =
            X ^ (ε * (2 * ω + 2 * p - 2) / p) := by
          rw [← Real.rpow_add hX0]; congr 1; ring
        rw [← eU, ← eb, ← eX]; ring

/-- Logarithmic factors are absorbed by half the saving. -/
theorem log_absorb {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → Real.log (2 * X) ^ k ≤ C * X ^ (δ / 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, one_pos, fun X hX => by
      simpa using Real.one_le_rpow hX (by positivity : (0:ℝ) ≤ δ / 2)⟩
  set η : ℝ := δ / (2 * k) with hη
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hη0 : 0 < η := by positivity
  refine ⟨(2 ^ η / η) ^ k, by positivity, fun X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  have h1 : Real.log (2 * X) ≤ (2 * X) ^ η / η := Real.log_le_rpow_div (by positivity) hη0
  have h0 : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  calc Real.log (2 * X) ^ k ≤ ((2 * X) ^ η / η) ^ k := pow_le_pow_left₀ h0 h1 k
    _ = (2 ^ η / η) ^ k * X ^ (δ / 2) := by
        rw [Real.mul_rpow (by norm_num) hX0.le, mul_div_right_comm, mul_pow]
        congr 1
        rw [← Real.rpow_natCast (X ^ η), ← Real.rpow_mul hX0.le]
        congr 1
        rw [hη]; field_simp

end LMSExp
