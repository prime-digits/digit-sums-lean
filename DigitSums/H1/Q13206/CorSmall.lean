import Mathlib
import DigitSums.H1.Q13206.Spec
import DigitSums.H1.Q13206.CorArith

/-!
# Q13206: small-angle thresholds of `cor:collective-thresholds` (Paper 1 v7.5), second half of Step 3

From the entropy bound `γ ≤ (2 log b)⁻¹ (c₀ t log(1/t) + c₁ t)` (the first half of Step 3, taken as the
named hypothesis `EntropyBound`) we derive, for every `b ≥ 2`:
`‖(b-1)α‖ ≤ 0.015 ⇒ γ < 1/20` and `‖(b-1)α‖ ≤ 0.011 ⇒ γ < 1/36`.
Route (replacing the paper's "b = 2 is worst" monotonicity in `b` by a uniform bound):
`t ≤ 6S/(1+8S)` for all `b ≥ 2`, `S = sin²(π(b-1)α) ≤ (π‖(b-1)α‖)²`, `u ↦ u log(1/u)` is bounded on
`(0,T₀]` by its value at `T₀` once `log(1/T₀) ≥ 1`, and `log b ≥ log 2`.
-/

open Real

namespace DigitSums.H1.Q13206.CorSmall

open DigitSums.H1.Q13206.Spec

theorem sin_sq_le (x : ℝ) : Real.sin (Real.pi * x) ^ 2 ≤ (Real.pi * |x - round x|) ^ 2 := by
  have h1 : Real.sin (Real.pi * x) ^ 2 = Real.sin (Real.pi * (x - round x)) ^ 2 := by
    rw [Real.sin_sq_eq_half_sub, Real.sin_sq_eq_half_sub]
    have : 2 * (Real.pi * x) = 2 * (Real.pi * (x - round x)) + (round x : ℤ) * (2 * Real.pi) := by ring
    rw [this, Real.cos_add_int_mul_two_pi]
  rw [h1]
  have h2 : |Real.sin (Real.pi * (x - round x))| ≤ |Real.pi * (x - round x)| := Real.abs_sin_le_abs
  calc Real.sin (Real.pi * (x - round x)) ^ 2 = |Real.sin (Real.pi * (x - round x))| ^ 2 := (sq_abs _).symm
    _ ≤ |Real.pi * (x - round x)| ^ 2 := by gcongr
    _ = (Real.pi * |x - round x|) ^ 2 := by rw [abs_mul, abs_of_pos Real.pi_pos]

theorem sin_sq_pos (x : ℝ) (hx : ∀ k : ℤ, x ≠ k) : 0 < Real.sin (Real.pi * x) ^ 2 := by
  have : Real.sin (Real.pi * x) ≠ 0 := by
    intro h0
    rw [Real.sin_eq_zero_iff] at h0
    obtain ⟨n, hn⟩ := h0
    apply hx n
    have h3 : Real.pi * x = Real.pi * n := by linarith
    exact mul_left_cancel₀ Real.pi_ne_zero h3
  positivity

theorem t_le (b : ℕ) (hb : 2 ≤ b) (S : ℝ) (hS0 : 0 < S) (hS : S ≤ 1 / 2) :
    (b : ℝ) * (b + 1) * S / (((b : ℝ) - 1) ^ 2 + 4 * b * S) ≤ 6 * S / (1 + 8 * S) := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hden1 : 0 < ((b : ℝ) - 1) ^ 2 + 4 * b * S := by positivity
  have hden2 : 0 < 1 + 8 * S := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hprod : 0 ≤ ((b : ℝ) - 2) * (5 * b - 3 - 8 * b * S) := by
    rcases hb'.lt_or_eq with h | h
    · have h3 : (3 : ℝ) ≤ b := by
        have : 2 < b := by exact_mod_cast h
        exact_mod_cast this
      apply mul_nonneg (by linarith)
      nlinarith
    · rw [← h]; simp
  have key : (b : ℝ) * (b + 1) * (1 + 8 * S) ≤ 6 * (((b : ℝ) - 1) ^ 2 + 4 * b * S) := by
    nlinarith [hprod]
  nlinarith [mul_le_mul_of_nonneg_left key hS0.le]

theorem ulog_le (t T : ℝ) (ht : 0 < t) (htT : t ≤ T) (hL : 1 ≤ Real.log (1 / T)) :
    t * Real.log (1 / t) ≤ T * Real.log (1 / T) := by
  have hT : 0 < T := lt_of_lt_of_le ht htT
  have h1 : Real.log (T / t) ≤ T / t - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (1 / t) = Real.log (1 / T) + Real.log (T / t) := by
    rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
  have h3 : t * Real.log (T / t) ≤ T - t := by
    have := mul_le_mul_of_nonneg_left h1 ht.le
    calc t * Real.log (T / t) ≤ t * (T / t - 1) := this
      _ = T - t := by field_simp
  rw [h2]
  nlinarith

/-- The entropy bound of Step 3 (first half), as a named hypothesis. -/
def EntropyBound (b : ℕ) (α : ℝ) : Prop :=
  gamma b α ≤ (2 * Real.log b)⁻¹ *
    min 1.581 ((1 - 4 / Real.pi ^ 2) * tpar b α * Real.log (1 / tpar b α) + 2.47 * tpar b α)

/-- Generic small-angle step. -/
theorem small_angle (b : ℕ) (hb : 2 ≤ b) (α δ T0 : ℝ) (hbound : EntropyBound b α)
    (hd0 : ∀ k : ℤ, ((b : ℝ) - 1) * α ≠ k) (hd : dd b α ≤ δ)
    (hδ : (Real.pi * δ) ^ 2 ≤ 1 / 2)
    (hT : 6 * (Real.pi * δ) ^ 2 / (1 + 8 * (Real.pi * δ) ^ 2) ≤ T0) (hT0 : 0 < T0)
    (hL : 1 ≤ Real.log (1 / T0)) :
    gamma b α ≤ (2 * Real.log 2)⁻¹ *
      (T0 * ((1 - 4 / Real.pi ^ 2) * Real.log (1 / T0) + 2.47)) := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ((b : ℝ) - 1) * α := ⟨_, rfl⟩
  have hd0' : ∀ k : ℤ, x ≠ k := by rw [hx]; exact hd0
  have hsin : Real.sin (Real.pi * ((b : ℝ) - 1) * α) = Real.sin (Real.pi * x) := by
    congr 1; rw [hx]; ring
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = Real.sin (Real.pi * x) ^ 2 := ⟨_, rfl⟩
  have hSpos : 0 < S := by rw [hS]; exact sin_sq_pos x hd0'
  have hdd : dd b α = |x - round x| := by unfold dd; rw [hx]
  have hSle : S ≤ (Real.pi * δ) ^ 2 := by
    rw [hS]
    refine le_trans (sin_sq_le x) ?_
    have h4 : |x - round x| ≤ δ := by rw [← hdd]; exact hd
    have hp := Real.pi_pos
    have h0 : 0 ≤ Real.pi * |x - round x| := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 hp.le]
  have hS2 : S ≤ 1 / 2 := le_trans hSle hδ
  have htpar : tpar b α = (b : ℝ) * (b + 1) * S / (((b : ℝ) - 1) ^ 2 + 4 * b * S) := by
    unfold tpar; rw [hsin, hS]
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have htpos : 0 < tpar b α := by rw [htpar]; positivity
  have htle : tpar b α ≤ T0 := by
    rw [htpar]
    refine le_trans (t_le b hb S hSpos hS2) (le_trans ?_ hT)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hSle, hSpos]
  have hT1 : T0 ≤ 1 := by
    by_contra hcon
    have hcon := not_le.1 hcon
    have : 1 / T0 ≤ 1 := by rw [div_le_one hT0]; exact hcon.le
    have := Real.log_nonpos (by positivity) this
    linarith
  have ht1 : tpar b α ≤ 1 := le_trans htle hT1
  have hlogt : 0 ≤ Real.log (1 / tpar b α) := Real.log_nonneg (one_le_one_div htpos ht1)
  have hmin := hbound
  unfold EntropyBound at hmin
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb : Real.log 2 ≤ Real.log b := Real.log_le_log (by norm_num) (by exact_mod_cast hb)
  have hc0pos : 0 < 1 - 4 / Real.pi ^ 2 := by
    have : 4 / Real.pi ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith [Real.pi_gt_three]
    linarith
  have hg : (1 - 4 / Real.pi ^ 2) * tpar b α * Real.log (1 / tpar b α) + 2.47 * tpar b α ≤
      T0 * ((1 - 4 / Real.pi ^ 2) * Real.log (1 / T0) + 2.47) := by
    have := ulog_le _ _ htpos htle hL
    nlinarith [mul_le_mul_of_nonneg_left this hc0pos.le]
  refine le_trans hmin ?_
  calc (2 * Real.log b)⁻¹ * min 1.581 ((1 - 4 / Real.pi ^ 2) * tpar b α * Real.log (1 / tpar b α)
        + 2.47 * tpar b α)
      ≤ (2 * Real.log b)⁻¹ * (T0 * ((1 - 4 / Real.pi ^ 2) * Real.log (1 / T0) + 2.47)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact le_trans (min_le_right _ _) hg
    _ ≤ (2 * Real.log 2)⁻¹ * (T0 * ((1 - 4 / Real.pi ^ 2) * Real.log (1 / T0) + 2.47)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply inv_anti₀ (by positivity); linarith

/-! ### Numerics -/

theorem c0_le : 1 - 4 / Real.pi ^ 2 ≤ 0.5948 := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hp2 : Real.pi ^ 2 ≤ 3.1416 ^ 2 := by
    have := Real.pi_pos
    nlinarith
  have h1 : (4 : ℝ) / 3.1416 ^ 2 ≤ 4 / Real.pi ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hp2
  have h2 : (0.4052 : ℝ) ≤ 4 / 3.1416 ^ 2 := by norm_num
  linarith

theorem log_pow2_bound (T0 : ℝ) (k : ℕ) (hT : 0 < T0) :
    Real.log (1 / T0) ≤ k * 0.6931471808 + (1 / (T0 * 2 ^ k) - 1) := by
  have h1 : Real.log (1 / T0) = k * Real.log 2 + Real.log (1 / (T0 * 2 ^ k)) := by
    have : (1 / T0 : ℝ) = 2 ^ k * (1 / (T0 * 2 ^ k)) := by field_simp
    rw [this, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have h2 : Real.log (1 / (T0 * 2 ^ k)) ≤ 1 / (T0 * 2 ^ k) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h3 : Real.log 2 ≤ 0.6931471808 := (Real.log_two_lt_d9).le
  have h4 : (k : ℝ) * Real.log 2 ≤ k * 0.6931471808 :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  linarith

theorem small_015 (b : ℕ) (hb : 2 ≤ b) (α : ℝ) (hE : EntropyBound b α)
    (hd0 : ∀ k : ℤ, ((b : ℝ) - 1) * α ≠ k) (hd : dd b α ≤ 0.015) : gamma b α < 1 / 20 := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hx : (Real.pi * 0.015) ^ 2 ≤ (3.1416 * 0.015) ^ 2 := by
    have := Real.pi_pos
    have h1 : Real.pi * 0.015 ≤ 3.1416 * 0.015 := by nlinarith
    exact pow_le_pow_left₀ (by positivity) h1 2
  have hT : 6 * (Real.pi * 0.015) ^ 2 / (1 + 8 * (Real.pi * 0.015) ^ 2) ≤ 0.0131 := by
    rw [div_le_iff₀ (by positivity)]
    norm_num at hx ⊢
    nlinarith [hx]
  have hL1 : 1 ≤ Real.log (1 / (0.0131 : ℝ)) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith [show (2.7182818286 : ℝ) ≤ 1 / 0.0131 by norm_num]
  have hmain := small_angle b hb α 0.015 0.0131 hE hd0 hd
    (by have := Real.pi_pos; nlinarith [hx]) hT (by norm_num) hL1
  have hL0 := log_pow2_bound (0.0131 : ℝ) 6 (by norm_num)
  have hc0 := c0_le
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hinv : (2 * Real.log 2)⁻¹ ≤ (2 * 0.6931471803 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (by linarith)
  have hc0pos : 0 < 1 - 4 / Real.pi ^ 2 := by
    have : 4 / Real.pi ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith [Real.pi_gt_three]
    linarith
  have hA : (0.0131 : ℝ) * ((1 - 4 / Real.pi ^ 2) * Real.log (1 / 0.0131) + 2.47) ≤
      0.0131 * (0.5948 * (6 * 0.6931471808 + (1 / (0.0131 * 2 ^ 6) - 1)) + 2.47) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have h5 : (1 - 4 / Real.pi ^ 2) * Real.log (1 / 0.0131) ≤
        0.5948 * (6 * 0.6931471808 + (1 / (0.0131 * 2 ^ 6) - 1)) := by
      push_cast at hL0
      apply mul_le_mul hc0 hL0 (by linarith) (by norm_num)
    linarith
  calc gamma b α ≤ _ := hmain
    _ ≤ (2 * 0.6931471803 : ℝ)⁻¹ *
        (0.0131 * (0.5948 * (6 * 0.6931471808 + (1 / (0.0131 * 2 ^ 6) - 1)) + 2.47)) := by
        apply mul_le_mul hinv hA (by
          have : 0 ≤ (1 - 4 / Real.pi ^ 2) * Real.log (1 / (0.0131 : ℝ)) + 2.47 := by
            have : 0 ≤ Real.log (1 / (0.0131 : ℝ)) := by linarith
            positivity
          positivity) (by norm_num)
    _ < 1 / 20 := by norm_num

theorem small_011 (b : ℕ) (hb : 2 ≤ b) (α : ℝ) (hE : EntropyBound b α)
    (hd0 : ∀ k : ℤ, ((b : ℝ) - 1) * α ≠ k) (hd : dd b α ≤ 0.011) : gamma b α < 1 / 36 := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hx : (Real.pi * 0.011) ^ 2 ≤ (3.1416 * 0.011) ^ 2 := by
    have := Real.pi_pos
    have h1 : Real.pi * 0.011 ≤ 3.1416 * 0.011 := by nlinarith
    exact pow_le_pow_left₀ (by positivity) h1 2
  have hT : 6 * (Real.pi * 0.011) ^ 2 / (1 + 8 * (Real.pi * 0.011) ^ 2) ≤ 0.0071 := by
    rw [div_le_iff₀ (by positivity)]
    norm_num at hx ⊢
    nlinarith [hx]
  have hL1 : 1 ≤ Real.log (1 / (0.0071 : ℝ)) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith [show (2.7182818286 : ℝ) ≤ 1 / 0.0071 by norm_num]
  have hmain := small_angle b hb α 0.011 0.0071 hE hd0 hd
    (by have := Real.pi_pos; nlinarith [hx]) hT (by norm_num) hL1
  have hL0 := log_pow2_bound (0.0071 : ℝ) 7 (by norm_num)
  have hc0 := c0_le
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hinv : (2 * Real.log 2)⁻¹ ≤ (2 * 0.6931471803 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (by linarith)
  have hc0pos : 0 < 1 - 4 / Real.pi ^ 2 := by
    have : 4 / Real.pi ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith [Real.pi_gt_three]
    linarith
  have hA : (0.0071 : ℝ) * ((1 - 4 / Real.pi ^ 2) * Real.log (1 / 0.0071) + 2.47) ≤
      0.0071 * (0.5948 * (7 * 0.6931471808 + (1 / (0.0071 * 2 ^ 7) - 1)) + 2.47) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have h5 : (1 - 4 / Real.pi ^ 2) * Real.log (1 / 0.0071) ≤
        0.5948 * (7 * 0.6931471808 + (1 / (0.0071 * 2 ^ 7) - 1)) := by
      push_cast at hL0
      apply mul_le_mul hc0 hL0 (by linarith) (by norm_num)
    linarith
  calc gamma b α ≤ _ := hmain
    _ ≤ (2 * 0.6931471803 : ℝ)⁻¹ *
        (0.0071 * (0.5948 * (7 * 0.6931471808 + (1 / (0.0071 * 2 ^ 7) - 1)) + 2.47)) := by
        apply mul_le_mul hinv hA (by
          have : 0 ≤ (1 - 4 / Real.pi ^ 2) * Real.log (1 / (0.0071 : ℝ)) + 2.47 := by
            have : 0 ≤ Real.log (1 / (0.0071 : ℝ)) := by linarith
            positivity
          positivity) (by norm_num)
    _ < 1 / 36 := by norm_num

/-- **`Spec_cor_collective_thresholds` from the entropy bound.** Same statement as the frozen Spec,
with the single named hypothesis `EntropyBound b α` (first half of Step 3). -/
theorem cor_of_entropy_bound (b : ℕ) (hb : 2 ≤ b) (α : ℝ) (hα : ∀ k : ℤ, ((b : ℝ) - 1) * α ≠ k)
    (hE : EntropyBound b α) :
    (2 / 5 < thetaColl b α ↔ gamma b α < 1 / 20) ∧
    (4 / 9 < thetaColl b α ↔ gamma b α < 1 / 36) ∧
    gamma b α ≤ (2 * Real.log b)⁻¹ *
      min 1.581 ((1 - 4 / Real.pi ^ 2) * tpar b α * Real.log (1 / tpar b α) + 2.47 * tpar b α) ∧
    ((0 < dd b α ∧ dd b α ≤ 0.015) ∨ (7.4e6 : ℝ) ≤ b → 2 / 5 < thetaColl b α) ∧
    ((0 < dd b α ∧ dd b α ≤ 0.011) ∨ (2.3e12 : ℝ) ≤ b → 4 / 9 < thetaColl b α) := by
  have hB : gamma b α ≤ (2 * Real.log b)⁻¹ * 1.581 :=
    le_trans hE (mul_le_mul_of_nonneg_left (min_le_left _ _) (by
      have : 0 < Real.log b := Real.log_pos (by exact_mod_cast hb)
      positivity))
  refine ⟨CorArith.theta_gt_25_iff _, CorArith.theta_gt_49_iff _, hE, ?_, ?_⟩
  · rintro (⟨_, hd⟩ | hb7)
    · exact (CorArith.theta_gt_25_iff _).2 (small_015 b hb α hE hα hd)
    · exact (CorArith.theta_gt_25_iff _).2 (CorArith.large_base_25 _ _ hb7 hB)
  · rintro (⟨_, hd⟩ | hb7)
    · exact (CorArith.theta_gt_49_iff _).2 (small_011 b hb α hE hα hd)
    · exact (CorArith.theta_gt_49_iff _).2 (CorArith.large_base_49 _ _ hb7 hB)

end DigitSums.H1.Q13206.CorSmall
