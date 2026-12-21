import Mathlib
import DigitSums.H1.Q13206.Spec

/-!
# Q13206: arithmetic of `cor:collective-thresholds` (Paper 1 v7.5)

* the two equivalences `θ_coll > 2/5 ↔ γ < 1/20` and `θ_coll > 4/9 ↔ γ < 1/36` (unconditional in `γ`),
* the large-base thresholds `b ≥ 7.4·10⁶` and `b ≥ 2.3·10¹²` from the entropy bound
  `γ ≤ 1.581/(2 log b)` (a named hypothesis, the first half of Step 3), via the numerical facts
  `exp(15.81) < 7.4·10⁶` and `exp(28.458) < 2.3·10¹²` proved here.
-/

open Real

namespace DigitSums.H1.Q13206.CorArith

open DigitSums.H1.Q13206.Spec

theorem min_gt_iff (γ c : ℝ) (hc : c < 1 / 2) : c < min (1 / 2) (1 / 2 - 2 * γ) ↔ γ < (1 / 2 - c) / 2 := by
  rw [lt_min_iff]
  constructor
  · rintro ⟨_, h⟩; linarith
  · intro h; constructor <;> linarith

theorem theta_gt_25_iff (γ : ℝ) : 2 / 5 < min (1 / 2) (1 / 2 - 2 * γ) ↔ γ < 1 / 20 := by
  rw [min_gt_iff γ (2 / 5) (by norm_num)]; norm_num

theorem theta_gt_49_iff (γ : ℝ) : 4 / 9 < min (1 / 2) (1 / 2 - 2 * γ) ↔ γ < 1 / 36 := by
  rw [min_gt_iff γ (4 / 9) (by norm_num)]; norm_num

theorem exp_1581 : Real.exp 15.81 < 7.4e6 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h19 : 1 + 0.19 + 0.19 ^ 2 / 2 ≤ Real.exp 0.19 := Real.quadratic_le_exp_of_nonneg (by norm_num)
  have hsplit : Real.exp 15.81 = Real.exp 1 ^ 15 * (Real.exp 1 / Real.exp 0.19) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_sub, ← Real.exp_add]; norm_num
  have hpos : 0 < Real.exp 0.19 := Real.exp_pos _
  have hdiv : Real.exp 1 / Real.exp 0.19 ≤ 2.7182818286 / (1 + 0.19 + 0.19 ^ 2 / 2) := by
    apply div_le_div₀ (by norm_num) he.le (by norm_num) h19
  have hpow : Real.exp 1 ^ 15 ≤ 2.7182818286 ^ 15 :=
    pow_le_pow_left₀ (Real.exp_pos _).le he.le _
  rw [hsplit]
  calc Real.exp 1 ^ 15 * (Real.exp 1 / Real.exp 0.19)
      ≤ 2.7182818286 ^ 15 * (2.7182818286 / (1 + 0.19 + 0.19 ^ 2 / 2)) := by
        apply mul_le_mul hpow hdiv (by positivity) (by positivity)
    _ < 7.4e6 := by norm_num

theorem exp_28458 : Real.exp 28.458 < 2.3e12 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h54 : ∑ i ∈ Finset.range 4, (0.542 : ℝ) ^ i / (Nat.factorial i : ℝ) ≤ Real.exp 0.542 :=
    Real.sum_le_exp_of_nonneg (by norm_num) 4
  have hsplit : Real.exp 28.458 = Real.exp 1 ^ 28 * (Real.exp 1 / Real.exp 0.542) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_sub, ← Real.exp_add]; norm_num
  have hlow : (1.7154 : ℝ) ≤ Real.exp 0.542 := by
    refine le_trans ?_ h54
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have hdiv : Real.exp 1 / Real.exp 0.542 ≤ 2.7182818286 / 1.7154 := by
    apply div_le_div₀ (by norm_num) he.le (by norm_num) hlow
  have hpow : Real.exp 1 ^ 28 ≤ 2.7182818286 ^ 28 :=
    pow_le_pow_left₀ (Real.exp_pos _).le he.le _
  rw [hsplit]
  calc Real.exp 1 ^ 28 * (Real.exp 1 / Real.exp 0.542)
      ≤ 2.7182818286 ^ 28 * (2.7182818286 / 1.7154) := by
        apply mul_le_mul hpow hdiv (by positivity) (by positivity)
    _ < 2.3e12 := by norm_num

/-- Large-base threshold for `2/5`: `b ≥ 7.4·10⁶` and `γ ≤ 1.581/(2 log b)` give `γ < 1/20`. -/
theorem large_base_25 (γ b : ℝ) (hb : 7.4e6 ≤ b) (hB : γ ≤ (2 * Real.log b)⁻¹ * 1.581) : γ < 1 / 20 := by
  have hlog : 15.81 < Real.log b := by
    have h1 : 15.81 < Real.log 7.4e6 := (Real.lt_log_iff_exp_lt (by norm_num)).2 exp_1581
    exact lt_of_lt_of_le h1 (Real.log_le_log (by norm_num) hb)
  have h2 : (2 * Real.log b)⁻¹ * 1.581 < 1 / 20 := by
    rw [inv_mul_eq_div, div_lt_iff₀ (by linarith)]; linarith
  linarith

/-- Large-base threshold for `4/9`: `b ≥ 2.3·10¹²` and `γ ≤ 1.581/(2 log b)` give `γ < 1/36`. -/
theorem large_base_49 (γ b : ℝ) (hb : 2.3e12 ≤ b) (hB : γ ≤ (2 * Real.log b)⁻¹ * 1.581) : γ < 1 / 36 := by
  have hlog : 28.458 < Real.log b := by
    have h1 : 28.458 < Real.log 2.3e12 := (Real.lt_log_iff_exp_lt (by norm_num)).2 exp_28458
    exact lt_of_lt_of_le h1 (Real.log_le_log (by norm_num) hb)
  have h2 : (2 * Real.log b)⁻¹ * 1.581 < 1 / 36 := by
    rw [inv_mul_eq_div, div_lt_iff₀ (by linarith)]; linarith
  linarith

/-- The two `iff` clauses of `Spec_cor_collective_thresholds`, for the actual `γ(b,α)`. -/
theorem cor_iff_clauses (b : ℕ) (α : ℝ) :
    (2 / 5 < thetaColl b α ↔ gamma b α < 1 / 20) ∧ (4 / 9 < thetaColl b α ↔ gamma b α < 1 / 36) :=
  ⟨theta_gt_25_iff _, theta_gt_49_iff _⟩

/-- Large-base clauses of `Spec_cor_collective_thresholds`, from the entropy bound `γ ≤ 1.581/(2 log b)`. -/
theorem cor_large_base (b : ℕ) (α : ℝ) (hB : gamma b α ≤ (2 * Real.log b)⁻¹ * 1.581) :
    ((7.4e6 : ℝ) ≤ b → 2 / 5 < thetaColl b α) ∧ ((2.3e12 : ℝ) ≤ b → 4 / 9 < thetaColl b α) :=
  ⟨fun hb => (theta_gt_25_iff _).2 (large_base_25 _ _ hb hB),
   fun hb => (theta_gt_49_iff _).2 (large_base_49 _ _ hb hB)⟩

end DigitSums.H1.Q13206.CorArith
