import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs

open Finset

namespace H4

lemma dist1_nonneg (t : ℝ) : 0 ≤ dist1 t := abs_nonneg _

lemma dist1_shift_le (t δ : ℝ) : dist1 (t + δ) ≤ dist1 t + |δ| := by
  unfold dist1
  have h := round_le (t + δ) (round t)
  refine h.trans ?_
  have : t + δ - (round t : ℝ) = (t - round t) + δ := by ring
  rw [this]
  exact abs_add_le _ _

lemma dist1_lip (t δ : ℝ) : |dist1 (t + δ) - dist1 t| ≤ |δ| := by
  have h1 := dist1_shift_le t δ
  have h2 := dist1_shift_le (t + δ) (-δ)
  simp only [add_neg_cancel_right, abs_neg] at h2
  rw [abs_le]
  constructor <;> linarith

/-- the periodic tent `σ⁻¹(1 - ‖t‖/σ)_+`. -/
noncomputable def ktent (σ t : ℝ) : ℝ := σ⁻¹ * max 0 (1 - dist1 t / σ)

theorem ktent_nonneg (σ t : ℝ) (hσ : 0 < σ) : 0 ≤ ktent σ t := by
  unfold ktent
  exact mul_nonneg (inv_nonneg.mpr hσ.le) (le_max_left _ _)

lemma ktent_le_inv (σ t : ℝ) (hσ : 0 < σ) : ktent σ t ≤ σ⁻¹ := by
  unfold ktent
  have h0 := dist1_nonneg t
  have : max 0 (1 - dist1 t / σ) ≤ 1 := by
    apply max_le zero_le_one
    have : 0 ≤ dist1 t / σ := div_nonneg h0 hσ.le
    linarith
  calc σ⁻¹ * max 0 (1 - dist1 t / σ) ≤ σ⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hσ.le)
    _ = σ⁻¹ := mul_one _

/-- lower bound for the widened tent when `dist1 t < 2σ`. -/
lemma ktent_wide_ge (σ t : ℝ) (hσ : 0 < σ) (h : dist1 t ≤ 2 * σ) :
    σ⁻¹ / 8 ≤ ktent (4 * σ) t := by
  unfold ktent
  have h4 : 0 < 4 * σ := by linarith
  have h1 : (1:ℝ) / 2 ≤ 1 - dist1 t / (4 * σ) := by
    have : dist1 t / (4 * σ) ≤ 1 / 2 := by
      rw [div_le_iff₀ h4]; linarith
    linarith
  have h2 : (1:ℝ) / 2 ≤ max 0 (1 - dist1 t / (4 * σ)) := h1.trans (le_max_right _ _)
  have h3 : (4 * σ)⁻¹ * (1 / 2) ≤ (4 * σ)⁻¹ * max 0 (1 - dist1 t / (4 * σ)) :=
    mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr h4.le)
  have h5 : σ⁻¹ / 8 = (4 * σ)⁻¹ * (1 / 2) := by
    field_simp
    ring
  rw [h5]; exact h3

/-- if the tent at `t+δ` is nonzero then `dist1 t < 2σ`. -/
lemma dist1_lt_of_ktent_ne (σ t δ : ℝ) (hσ : 0 < σ) (hδ : |δ| ≤ σ)
    (h : ktent σ (t + δ) ≠ 0) : dist1 t ≤ 2 * σ := by
  by_contra hc
  push_neg at hc
  apply h
  have h1 := dist1_lip t δ
  have h2 : σ ≤ dist1 (t + δ) := by
    have := (abs_le.mp h1).1
    linarith
  unfold ktent
  have : max 0 (1 - dist1 (t + δ) / σ) = 0 := by
    apply max_eq_left
    have : 1 ≤ dist1 (t + δ) / σ := by rw [le_div_iff₀ hσ]; linarith
    linarith
  rw [this, mul_zero]

/-- a shifted tent is dominated by the widened tent. -/
theorem ktent_le_wide (σ t δ : ℝ) (hσ : 0 < σ) (hδ : |δ| ≤ σ) :
    ktent σ (t + δ) ≤ 8 * ktent (4 * σ) t := by
  by_cases h : ktent σ (t + δ) = 0
  · rw [h]; exact mul_nonneg (by norm_num) (ktent_nonneg _ _ (by linarith))
  · have h1 := dist1_lt_of_ktent_ne σ t δ hσ hδ h
    have h2 := ktent_wide_ge σ t hσ h1
    have h3 := ktent_le_inv σ (t + δ) hσ
    linarith

/-- one tent: a shift by `ε σ` changes it by at most `8 ε` times the widened tent. -/
theorem ktent_shift (σ ε t δ : ℝ) (hσ : 0 < σ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hδ : |δ| ≤ ε * σ) :
    |ktent σ (t + δ) - ktent σ t| ≤ 8 * ε * ktent (4 * σ) t := by
  have hW := ktent_nonneg (4 * σ) t (by linarith)
  have hδσ : |δ| ≤ σ := by nlinarith
  have hlip := dist1_lip t δ
  by_cases h : ktent σ (t + δ) - ktent σ t = 0
  · rw [h, abs_zero]; positivity
  · -- bound the difference
    have hb : dist1 t ≤ 2 * σ := by
      by_cases ha : ktent σ (t + δ) = 0
      · -- then ktent σ t ≠ 0
        have hb0 : ktent σ t ≠ 0 := by intro hb0; apply h; rw [ha, hb0]; ring
        unfold ktent at hb0
        by_contra hc
        push_neg at hc
        apply hb0
        have : max 0 (1 - dist1 t / σ) = 0 := by
          apply max_eq_left
          have : 1 ≤ dist1 t / σ := by rw [le_div_iff₀ hσ]; linarith
          linarith
        rw [this, mul_zero]
      · exact dist1_lt_of_ktent_ne σ t δ hσ hδσ ha
    have hge := ktent_wide_ge σ t hσ hb
    -- Lipschitz bound
    have hlipk : |ktent σ (t + δ) - ktent σ t| ≤ ε / σ := by
      unfold ktent
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hσ)]
      have hm : |max 0 (1 - dist1 (t + δ) / σ) - max 0 (1 - dist1 t / σ)|
          ≤ |(1 - dist1 (t + δ) / σ) - (1 - dist1 t / σ)| := by
        have := abs_max_sub_max_le_max 0 (1 - dist1 (t + δ) / σ) 0 (1 - dist1 t / σ)
        have h0 : ∀ x : ℝ, max (0:ℝ) |x| = |x| := fun x => max_eq_right (abs_nonneg x)
        rw [sub_self, abs_zero, h0] at this
        exact this
      have hm2 : |(1 - dist1 (t + δ) / σ) - (1 - dist1 t / σ)| ≤ ε := by
        have : (1 - dist1 (t + δ) / σ) - (1 - dist1 t / σ)
            = -((dist1 (t + δ) - dist1 t) / σ) := by ring
        rw [this, abs_neg, abs_div, abs_of_pos hσ, div_le_iff₀ hσ]
        linarith
      calc σ⁻¹ * |max 0 (1 - dist1 (t + δ) / σ) - max 0 (1 - dist1 t / σ)|
          ≤ σ⁻¹ * ε := mul_le_mul_of_nonneg_left (hm.trans hm2) (inv_nonneg.mpr hσ.le)
        _ = ε / σ := by rw [div_eq_inv_mul]
    calc |ktent σ (t + δ) - ktent σ t| ≤ ε / σ := hlipk
      _ = 8 * ε * (σ⁻¹ / 8) := by field_simp
      _ ≤ 8 * ε * ktent (4 * σ) t := by
        apply mul_le_mul_of_nonneg_left hge; positivity

lemma prod_diff_aux {ι : Type*} [DecidableEq ι] (s : Finset ι) (A B C ε : ι → ℝ)
    (hA0 : ∀ i, 0 ≤ A i) (hB0 : ∀ i, 0 ≤ B i) (hC0 : ∀ i, 0 ≤ C i)
    (hε0 : ∀ i, 0 ≤ ε i) (hA : ∀ i, A i ≤ 8 * C i) (hB : ∀ i, B i ≤ 8 * C i)
    (hAB : ∀ i, |A i - B i| ≤ 8 * ε i * C i) :
    |∏ i ∈ s, A i - ∏ i ∈ s, B i| ≤ 8 ^ s.card * (∑ i ∈ s, ε i) * ∏ i ∈ s, C i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj, prod_insert hj, sum_insert hj, card_insert_of_notMem hj]
    set PA := ∏ i ∈ s, A i
    set PB := ∏ i ∈ s, B i
    set PC := ∏ i ∈ s, C i
    set SE := ∑ i ∈ s, ε i
    have hPA0 : 0 ≤ PA := prod_nonneg (fun i _ => hA0 i)
    have hPC0 : 0 ≤ PC := prod_nonneg (fun i _ => hC0 i)
    have hSE0 : 0 ≤ SE := sum_nonneg (fun i _ => hε0 i)
    have hPA : PA ≤ 8 ^ s.card * PC := by
      calc PA ≤ ∏ i ∈ s, (8 * C i) := Finset.prod_le_prod₀ (fun i _ => hA0 i) (fun i _ => hA i)
        _ = 8 ^ s.card * PC := by rw [prod_mul_distrib, prod_const]
    have e : A j * PA - B j * PB = (A j - B j) * PA + B j * (PA - PB) := by ring
    rw [e]
    have t1 : |(A j - B j) * PA| ≤ 8 * ε j * C j * (8 ^ s.card * PC) := by
      rw [abs_mul, abs_of_nonneg hPA0]
      exact mul_le_mul (hAB j) hPA hPA0 (by have := hC0 j; have := hε0 j; positivity)
    have t2 : |B j * (PA - PB)| ≤ 8 * C j * (8 ^ s.card * SE * PC) := by
      rw [abs_mul, abs_of_nonneg (hB0 j)]
      exact mul_le_mul (hB j) ih (abs_nonneg _) (by have := hC0 j; positivity)
    calc |(A j - B j) * PA + B j * (PA - PB)|
        ≤ |(A j - B j) * PA| + |B j * (PA - PB)| := abs_add_le _ _
      _ ≤ 8 * ε j * C j * (8 ^ s.card * PC) + 8 * C j * (8 ^ s.card * SE * PC) :=
          add_le_add t1 t2
      _ = 8 ^ (s.card + 1) * (ε j + SE) * (C j * PC) := by ring

/-- products: `|W(x+S) - W(x)| ≤ 8^n (Σ ε_i) W⁺(x)`. -/
theorem ktent_prod_shift {n : ℕ} (σ ε t δ : Fin n → ℝ) (hσ : ∀ i, 0 < σ i)
    (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1) (hδ : ∀ i, |δ i| ≤ ε i * σ i) :
    |∏ i, ktent (σ i) (t i + δ i) - ∏ i, ktent (σ i) (t i)|
      ≤ 8 ^ n * (∑ i, ε i) * ∏ i, ktent (4 * σ i) (t i) := by
  have := prod_diff_aux (Finset.univ : Finset (Fin n))
    (fun i => ktent (σ i) (t i + δ i)) (fun i => ktent (σ i) (t i))
    (fun i => ktent (4 * σ i) (t i)) ε
    (fun i => ktent_nonneg _ _ (hσ i)) (fun i => ktent_nonneg _ _ (hσ i))
    (fun i => ktent_nonneg _ _ (by have := hσ i; linarith)) hε0
    (fun i => ktent_le_wide _ _ _ (hσ i) (by
      have := hδ i; have := hε1 i; have := hσ i; nlinarith [abs_nonneg (δ i)]))
    (fun i => by
      have := ktent_le_wide (σ i) (t i) 0 (hσ i) (by simp [(hσ i).le])
      simpa using this)
    (fun i => ktent_shift _ _ _ _ (hσ i) (hε0 i) (hε1 i) (hδ i))
  simpa using this

end H4
