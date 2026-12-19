import Mathlib
import DigitSums.H1A.LetterRedNum2
/-!
# The final real inequality of the one-letter reduction
-/

namespace LetterRed

open DigitSums.H1A.InternalSpecs DigitSums.H1A.Spec

noncomputable section

lemma eight_sq_le {n : ℕ} (hn : 2 ≤ n) : 8 * ((n : ℝ) + 1) ^ 2 ≤ (2 * (n : ℝ)) ^ 5 := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 3, sq_nonneg ((n : ℝ) - 2)]

theorem final_ineq {c₁ K M₀ : ℝ} {D cI n κ w₀ : ℕ} (hc₁ : 0 < c₁) (hn : 2 ≤ n)
    (hZ : (w₀ : ℝ) ≤ Z n / (16 * ((cI : ℝ) + 1)))
    (hcI : 4 ≤ ((cI : ℝ) + 1) * min c₁ (Real.log 2))
    (hκ1 : gapY n < (κ : ℝ) + 1) (hκn : κ ≤ n)
    (hM₀ : ((n : ℝ) + 1) ^ (D + 1) * Real.exp (-(min c₁ (Real.log 2) / 2 * gapY n)) ≤ M₀) :
    ((n : ℝ) + 1) ^ w₀ * ((8 * ((κ : ℝ) + 1)) ^ w₀ * (|K| * ((n : ℝ) + 1) ^ D *
        Real.exp (-(c₁ * κ))) + ((n : ℝ) + 2) * (w₀ * (19 * ((2 : ℝ) ^ κ)⁻¹))) ≤
      (|K| + 38) * Real.exp (min c₁ (Real.log 2)) * M₀ *
        Real.exp (-(gapY n / ((cI : ℝ) + 1))) := by
  set c₂ := min c₁ (Real.log 2) with hc₂def
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc₂ : 0 < c₂ := lt_min hc₁ hl2
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hκR : (κ : ℝ) ≤ n := by exact_mod_cast hκn
  have hgap0 := gapY_nonneg n
  -- (a)
  have ha1 : Real.exp (-(c₁ * κ)) ≤ Real.exp (-(c₂ * κ)) := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
  have ha2 : ((2 : ℝ) ^ κ)⁻¹ ≤ Real.exp (-(c₂ * κ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), ← Real.exp_neg, Real.exp_le_exp,
      neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
  -- (b)
  have hb : (w₀ : ℝ) ≤ (8 * ((κ : ℝ) + 1)) ^ w₀ := by
    have h1 : (w₀ : ℝ) < 2 ^ w₀ := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ w₀ ≤ (8 * ((κ : ℝ) + 1)) ^ w₀ :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) κ]) _
    linarith
  set E := Real.exp (-(c₂ * κ))
  have hE : 0 < E := Real.exp_pos _
  have hK8 : (8 * ((κ : ℝ) + 1)) ^ w₀ ≤ (8 * ((n : ℝ) + 1)) ^ w₀ :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hpD : ((n : ℝ) + 1) ^ D ≤ ((n : ℝ) + 1) ^ (D + 1) := pow_le_pow_right₀ hn1 (by omega)
  have hpD1 : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) ^ (D + 1) := by
    have : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ (D + 1) := by
      calc (n : ℝ) + 1 = ((n : ℝ) + 1) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hn1 (by omega)
    linarith
  -- (c) the bracket
  have hc : (8 * ((κ : ℝ) + 1)) ^ w₀ * (|K| * ((n : ℝ) + 1) ^ D * Real.exp (-(c₁ * κ))) +
      ((n : ℝ) + 2) * (w₀ * (19 * ((2 : ℝ) ^ κ)⁻¹)) ≤
      (8 * ((n : ℝ) + 1)) ^ w₀ * E * ((|K| + 38) * ((n : ℝ) + 1) ^ (D + 1)) := by
    have hP : 0 ≤ (8 * ((κ : ℝ) + 1)) ^ w₀ := by positivity
    have t1 : (8 * ((κ : ℝ) + 1)) ^ w₀ * (|K| * ((n : ℝ) + 1) ^ D * Real.exp (-(c₁ * κ))) ≤
        (8 * ((κ : ℝ) + 1)) ^ w₀ * (|K| * ((n : ℝ) + 1) ^ (D + 1) * E) := by
      apply mul_le_mul_of_nonneg_left _ hP
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpD (abs_nonneg K)) ha1 (by positivity) (by positivity)
    have t2 : ((n : ℝ) + 2) * (w₀ * (19 * ((2 : ℝ) ^ κ)⁻¹)) ≤
        (2 * ((n : ℝ) + 1) ^ (D + 1)) * ((8 * ((κ : ℝ) + 1)) ^ w₀ * (19 * E)) := by
      apply mul_le_mul hpD1 _ (by positivity) (by positivity)
      exact mul_le_mul hb (mul_le_mul_of_nonneg_left ha2 (by norm_num)) (by positivity) hP
    have t3 : (8 * ((κ : ℝ) + 1)) ^ w₀ * E * ((|K| + 38) * ((n : ℝ) + 1) ^ (D + 1)) ≤
        (8 * ((n : ℝ) + 1)) ^ w₀ * E * ((|K| + 38) * ((n : ℝ) + 1) ^ (D + 1)) := by
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK8 hE.le) (by positivity)
    nlinarith [abs_nonneg K]
  -- (d) (n+1)^w (8(n+1))^w ≤ exp(5 w log 2n)
  have hlog := log_two_n_pos (by omega : 1 ≤ n)
  have hd : ((n : ℝ) + 1) ^ w₀ * (8 * ((n : ℝ) + 1)) ^ w₀ ≤ Real.exp (5 * w₀ * Real.log (2 * (n : ℝ))) := by
    rw [← mul_pow, show (5 : ℝ) * w₀ * Real.log (2 * (n : ℝ)) =
      (w₀ : ℝ) * (5 * Real.log (2 * (n : ℝ))) by ring, Real.exp_natCast_mul w₀ (5 * Real.log (2 * (n:ℝ)))]
    apply pow_le_pow_left₀ (by positivity)
    rw [show (5 : ℝ) * Real.log (2 * (n : ℝ)) = Real.log ((2 * (n : ℝ)) ^ 5) by
      rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
    nlinarith [eight_sq_le hn]
  -- (e)
  have he : 5 * (w₀ : ℝ) * Real.log (2 * (n : ℝ)) ≤ 5 * gapY n / (16 * ((cI : ℝ) + 1)) := by
    rw [← Z_mul_log (by omega : 1 ≤ n)]
    have : (w₀ : ℝ) * Real.log (2 * (n : ℝ)) ≤ Z n / (16 * ((cI : ℝ) + 1)) * Real.log (2 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hZ hlog.le
    have e1 : 5 * (Z n * Real.log (2 * (n : ℝ))) / (16 * ((cI : ℝ) + 1)) =
        5 * (Z n / (16 * ((cI : ℝ) + 1)) * Real.log (2 * (n : ℝ))) := by ring
    rw [e1]; linarith
  -- (f)
  have hf : E ≤ Real.exp c₂ * Real.exp (-(c₂ * gapY n)) := by
    rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
  -- (g)
  have hcI0 : (0 : ℝ) < (cI : ℝ) + 1 := by positivity
  have hg : 5 * gapY n / (16 * ((cI : ℝ) + 1)) + -(c₂ * gapY n) ≤
      -(gapY n / ((cI : ℝ) + 1)) + -(c₂ / 2 * gapY n) := by
    have h1 : 1 / ((cI : ℝ) + 1) ≤ c₂ / 4 := by rw [div_le_iff₀ hcI0]; linarith
    have e1 : 5 * gapY n / (16 * ((cI : ℝ) + 1)) = 5 / 16 * gapY n * (1 / ((cI : ℝ) + 1)) := by
      field_simp
    have e2 : gapY n / ((cI : ℝ) + 1) = gapY n * (1 / ((cI : ℝ) + 1)) := by ring
    rw [e1, e2]
    nlinarith [mul_le_mul_of_nonneg_left h1 hgap0]
  -- assemble
  set P := ((n : ℝ) + 1) ^ (D + 1)
  calc ((n : ℝ) + 1) ^ w₀ * ((8 * ((κ : ℝ) + 1)) ^ w₀ * (|K| * ((n : ℝ) + 1) ^ D *
        Real.exp (-(c₁ * κ))) + ((n : ℝ) + 2) * (w₀ * (19 * ((2 : ℝ) ^ κ)⁻¹)))
      ≤ ((n : ℝ) + 1) ^ w₀ * ((8 * ((n : ℝ) + 1)) ^ w₀ * E * ((|K| + 38) * P)) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ = (((n : ℝ) + 1) ^ w₀ * (8 * ((n : ℝ) + 1)) ^ w₀) * E * ((|K| + 38) * P) := by ring
    _ ≤ Real.exp (5 * gapY n / (16 * ((cI : ℝ) + 1))) * (Real.exp c₂ * Real.exp (-(c₂ * gapY n))) *
          ((|K| + 38) * P) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul (le_trans hd (Real.exp_le_exp.2 he)) hf hE.le (by positivity)
    _ = (|K| + 38) * Real.exp c₂ * P * Real.exp (5 * gapY n / (16 * ((cI : ℝ) + 1)) + -(c₂ * gapY n)) := by
        rw [Real.exp_add]; ring
    _ ≤ (|K| + 38) * Real.exp c₂ * P * Real.exp (-(gapY n / ((cI : ℝ) + 1)) + -(c₂ / 2 * gapY n)) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hg) (by positivity)
    _ = (|K| + 38) * Real.exp c₂ * (P * Real.exp (-(c₂ / 2 * gapY n))) *
          Real.exp (-(gapY n / ((cI : ℝ) + 1))) := by rw [Real.exp_add]; ring
    _ ≤ (|K| + 38) * Real.exp c₂ * M₀ * Real.exp (-(gapY n / ((cI : ℝ) + 1))) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left hM₀ (by positivity)

end

end LetterRed
