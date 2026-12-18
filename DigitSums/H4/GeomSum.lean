import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs

open Finset

namespace H4

lemma norm_e_eq_one (t : ℝ) : ‖Spec.e t‖ = 1 := by
  unfold Spec.e
  have : (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma e_add_nat (α : ℝ) (a k : ℕ) :
    Spec.e (α * ((a + k : ℕ) : ℝ)) = Spec.e (α * a) * (Spec.e α) ^ k := by
  unfold Spec.e
  rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma sum_e_eq (α : ℝ) (a N : ℕ) :
    ∑ n ∈ Finset.Ico a (a + N), Spec.e (α * n)
      = Spec.e (α * a) * ∑ k ∈ range N, (Spec.e α) ^ k := by
  rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
  simp only [add_tsub_cancel_left]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  exact e_add_nat α a k

theorem norm_sum_e_le_card (α : ℝ) (a N : ℕ) :
    ‖∑ n ∈ Finset.Ico a (a + N), Spec.e (α * n)‖ ≤ N := by
  calc ‖∑ n ∈ Finset.Ico a (a + N), Spec.e (α * n)‖
      ≤ ∑ n ∈ Finset.Ico a (a + N), ‖Spec.e (α * n)‖ := norm_sum_le _ _
    _ = N := by simp [norm_e_eq_one]

lemma two_mul_le_sin_pi (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1/2) :
    2 * s ≤ Real.sin (Real.pi * s) := by
  have := Real.mul_le_sin (x := Real.pi * s) (by positivity)
    (by nlinarith [Real.pi_pos])
  have hp := Real.pi_pos
  have e : 2 / Real.pi * (Real.pi * s) = 2 * s := by field_simp
  linarith

lemma two_dist1_le_abs_sin (α : ℝ) : 2 * dist1 α ≤ |Real.sin (Real.pi * α)| := by
  set k := round α with hk
  set t := α - k with ht
  have htb : |t| ≤ 1/2 := abs_sub_round α
  have hα : Real.pi * α = Real.pi * t + (k : ℤ) * Real.pi := by rw [ht]; ring
  have h1 : |Real.sin (Real.pi * α)| = |Real.sin (Real.pi * t)| := by
    rw [hα, Real.sin_add_int_mul_pi, abs_mul, abs_zpow]
    simp
  have h2 : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * |t|) := by
    have hp := Real.pi_pos
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [(abs_le.mp htb).2])
    · have e : Real.sin (Real.pi * t) = - Real.sin (Real.pi * (-t)) := by
        rw [mul_neg, Real.sin_neg, neg_neg]
      rw [abs_of_nonpos h, e, abs_neg, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith)
        (by nlinarith [(abs_le.mp htb).1])
  have h3 := two_mul_le_sin_pi |t| (abs_nonneg _) htb
  have : dist1 α = |t| := rfl
  rw [this, h1, h2]
  exact h3

theorem norm_sum_e_le_inv (α : ℝ) (hα : ∀ z : ℤ, α ≠ z) (a N : ℕ) :
    ‖∑ n ∈ Finset.Ico a (a + N), Spec.e (α * n)‖ ≤ 1 / (2 * dist1 α) := by
  have hd : 0 < dist1 α := by
    unfold dist1
    exact abs_pos.mpr (sub_ne_zero.mpr (hα _))
  have hz : Spec.e α = Complex.exp (Complex.I * ((2 * Real.pi * α : ℝ) : ℂ)) := by
    unfold Spec.e; congr 1; push_cast; ring
  have hn : ‖Spec.e α - 1‖ = 2 * |Real.sin (Real.pi * α)| := by
    rw [hz, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul]
    have : 2 * Real.pi * α / 2 = Real.pi * α := by ring
    rw [this]; simp
  have hs := two_dist1_le_abs_sin α
  have hpos : 0 < ‖Spec.e α - 1‖ := by rw [hn]; nlinarith
  have hne : Spec.e α ≠ 1 := by
    intro h; rw [h] at hpos; simp at hpos
  rw [sum_e_eq, norm_mul, norm_e_eq_one, one_mul, geom_sum_eq hne, norm_div]
  have hnum : ‖Spec.e α ^ N - 1‖ ≤ 2 := by
    calc ‖Spec.e α ^ N - 1‖ ≤ ‖Spec.e α ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_e_eq_one]; norm_num
  rw [div_le_div_iff₀ hpos (by positivity)]
  rw [hn]
  nlinarith [hs]

end H4
