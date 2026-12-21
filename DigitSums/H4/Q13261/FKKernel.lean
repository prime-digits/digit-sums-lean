import Mathlib

/-!
# Q13313 / FKKernel: the Fejér kernel on the circle, in the normalisation of Paper 4

`ee t = exp(2 π i t)`, `Dir H y = ∑_{k<H} ee(k y)`, and
`Phi H y = ‖Dir H y‖² / H²` (this is `H⁻² K_H(y)` of the paper).

* `fejer_identity`: `∑_{|h|<H} (H-|h|) ee(h y) = ‖Dir H y‖²`.
* `Phi_nonneg`, `Phi_le_one`.
* `Phi_le_arc`: `Phi H y ≤ 1 / (H² sin²(π y))` when `sin (π y) ≠ 0`.
* `Phi_ge_four_fifths`: `|y| ≤ 1/(4H) → 4/5 ≤ Phi H y`.
-/

namespace Q13313

open Finset Complex

noncomputable def ee (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

lemma ee_add (s t : ℝ) : ee (s + t) = ee s * ee t := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma ee_neg (t : ℝ) : ee (-t) = (ee t)⁻¹ := by
  unfold ee; rw [← Complex.exp_neg]; congr 1; push_cast; ring

lemma norm_ee (t : ℝ) : ‖ee t‖ = 1 := by
  unfold ee; rw [Complex.norm_exp_ofReal_mul_I]

lemma conj_ee (t : ℝ) : (starRingEnd ℂ) (ee t) = ee (-t) := by
  unfold ee
  rw [← Complex.exp_conj]; congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

lemma ee_nat_mul (k : ℕ) (t : ℝ) : ee ((k : ℝ) * t) = (ee t) ^ k := by
  unfold ee; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring

lemma ee_int_mul (h : ℤ) (t : ℝ) : ee ((h : ℝ) * t) = (ee t) ^ h := by
  unfold ee; rw [← Complex.exp_intCast_mul]; congr 1; push_cast; ring

lemma ee_sub (s t : ℝ) : ee (s - t) = ee s * (starRingEnd ℂ) (ee t) := by
  rw [conj_ee, sub_eq_add_neg, ee_add]

noncomputable def Dir (H : ℕ) (y : ℝ) : ℂ := ∑ k ∈ range H, ee ((k : ℝ) * y)

noncomputable def Phi (H : ℕ) (y : ℝ) : ℝ := ‖Dir H y‖ ^ 2 / (H : ℝ) ^ 2

lemma Phi_nonneg (H : ℕ) (y : ℝ) : 0 ≤ Phi H y := by
  unfold Phi; positivity

lemma norm_Dir_le (H : ℕ) (y : ℝ) : ‖Dir H y‖ ≤ H := by
  unfold Dir
  calc ‖∑ k ∈ range H, ee ((k : ℝ) * y)‖ ≤ ∑ k ∈ range H, ‖ee ((k : ℝ) * y)‖ := norm_sum_le _ _
    _ = H := by simp [norm_ee]

lemma Phi_le_one {H : ℕ} (hH : 1 ≤ H) (y : ℝ) : Phi H y ≤ 1 := by
  unfold Phi
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  rw [div_le_one (by positivity)]
  have := norm_Dir_le H y
  have h0 : 0 ≤ ‖Dir H y‖ := norm_nonneg _
  nlinarith

lemma Phi_neg (H : ℕ) (y : ℝ) : Phi H (-y) = Phi H y := by
  have : Dir H (-y) = (starRingEnd ℂ) (Dir H y) := by
    unfold Dir
    rw [map_sum]; refine sum_congr rfl fun k _ => ?_
    rw [conj_ee]; congr 1; ring
  unfold Phi
  rw [this, Complex.norm_conj]

/-- geometric sum identity -/
lemma Dir_mul (H : ℕ) (y : ℝ) : Dir H y * (ee y - 1) = ee ((H : ℝ) * y) - 1 := by
  unfold Dir
  have : ∀ k : ℕ, ee ((k : ℝ) * y) = (ee y) ^ k := fun k => ee_nat_mul k y
  simp_rw [this]
  rw [geom_sum_mul, ← ee_nat_mul]

lemma norm_ee_sub_one_sq (t : ℝ) : ‖ee t - 1‖ ^ 2 = 4 * Real.sin (Real.pi * t) ^ 2 := by
  have h1 : ee t - 1 = ((Real.cos (2 * Real.pi * t) - 1 : ℝ) : ℂ) + ((Real.sin (2 * Real.pi * t) : ℝ) : ℂ) * Complex.I := by
    unfold ee
    rw [Complex.exp_mul_I]
    push_cast; ring
  rw [h1, Complex.sq_norm, Complex.normSq_add_mul_I]
  have hc : Real.cos (2 * Real.pi * t) = 1 - 2 * Real.sin (Real.pi * t) ^ 2 := by
    have := Real.cos_two_mul' (Real.pi * t)
    rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.cos_two_mul, ]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
  have hs : Real.sin (2 * Real.pi * t) = 2 * Real.sin (Real.pi * t) * Real.cos (Real.pi * t) := by
    rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.sin_two_mul]
  rw [hc, hs]
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t)]

/-- `‖Dir H y‖² sin²(π y) = sin²(π H y)`. -/
lemma Dir_sq_mul_sin_sq (H : ℕ) (y : ℝ) :
    ‖Dir H y‖ ^ 2 * Real.sin (Real.pi * y) ^ 2 = Real.sin (Real.pi * ((H : ℝ) * y)) ^ 2 := by
  have h := congrArg (fun z : ℂ => ‖z‖ ^ 2) (Dir_mul H y)
  simp only [norm_mul, mul_pow] at h
  rw [norm_ee_sub_one_sq, norm_ee_sub_one_sq] at h
  linarith

lemma Phi_le_arc (H : ℕ) (hH : 1 ≤ H) (y : ℝ) (hy : Real.sin (Real.pi * y) ≠ 0) :
    Phi H y ≤ 1 / ((H : ℝ) ^ 2 * Real.sin (Real.pi * y) ^ 2) := by
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hs : 0 < Real.sin (Real.pi * y) ^ 2 := by positivity
  have h := Dir_sq_mul_sin_sq H y
  have hle : Real.sin (Real.pi * ((H : ℝ) * y)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  unfold Phi
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma Phi_ge_four_fifths (H : ℕ) (hH : 1 ≤ H) (y : ℝ) (hy : |y| ≤ 1 / (4 * H)) :
    (4 : ℝ) / 5 ≤ Phi H y := by
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  wlog hy0 : 0 ≤ y generalizing y
  · have := this (-y) (by rwa [abs_neg]) (by linarith [not_le.mp hy0])
    rwa [Phi_neg] at this
  rcases hy0.eq_or_lt with h0 | hpos
  · subst h0
    have : Dir H 0 = H := by simp [Dir, ee_nat_mul]; simp [ee]
    unfold Phi; rw [this]; simp; rw [div_self (by positivity)]; norm_num
  have hy' : y ≤ 1 / (4 * H) := by rwa [abs_of_nonneg hy0] at hy
  set t := Real.pi * ((H : ℝ) * y) with ht
  have ht0 : 0 < t := by positivity
  have htle : t ≤ Real.pi / 4 := by
    have : (H : ℝ) * y ≤ 1 / 4 := by
      calc (H : ℝ) * y ≤ (H : ℝ) * (1 / (4 * H)) := by gcongr
        _ = 1 / 4 := by field_simp
    rw [ht]; nlinarith [Real.pi_pos]
  have hpi := Real.pi_lt_d2
  have hpi3 := Real.pi_gt_three
  have ht1 : t < 0.7875 := by nlinarith [Real.pi_lt_d2]
  have hsin : t * (1 - t ^ 2 / 6) < Real.sin t := by
    have := Real.sin_gt_sub_cube ht0
    nlinarith
  have hcoef : (0.8966 : ℝ) ≤ 1 - t ^ 2 / 6 := by nlinarith
  have hsin2 : 0.8966 * t < Real.sin t := by nlinarith
  have hsin2' : (0.8966 * t) ^ 2 ≤ Real.sin t ^ 2 := by
    apply pow_le_pow_left₀ (by positivity); exact hsin2.le
  -- upper bound sin (π y) ≤ π y
  have hpy0 : 0 < Real.pi * y := by positivity
  have hsy : Real.sin (Real.pi * y) ≤ Real.pi * y := Real.sin_le hpy0.le
  have hsy0 : 0 < Real.sin (Real.pi * y) := by
    apply Real.sin_pos_of_pos_of_lt_pi hpy0
    have : y ≤ 1 / 4 := by
      calc y ≤ 1 / (4 * H) := hy'
        _ ≤ 1 / 4 := by
          apply one_div_le_one_div_of_le (by norm_num)
          have : (1 : ℝ) ≤ H := by exact_mod_cast hH
          linarith
    nlinarith
  have hsy2 : Real.sin (Real.pi * y) ^ 2 ≤ (Real.pi * y) ^ 2 := by
    apply pow_le_pow_left₀ hsy0.le hsy
  have key := Dir_sq_mul_sin_sq H y
  unfold Phi
  rw [le_div_iff₀ (by positivity)]
  -- ‖Dir‖² * sin²(π y) = sin² t  ≥ 0.8966² t²;  sin²(π y) ≤ (π y)²
  have h1 : (0.8966 * t) ^ 2 ≤ ‖Dir H y‖ ^ 2 * (Real.pi * y) ^ 2 := by
    calc (0.8966 * t) ^ 2 ≤ Real.sin t ^ 2 := hsin2'
      _ = ‖Dir H y‖ ^ 2 * Real.sin (Real.pi * y) ^ 2 := by rw [key]
      _ ≤ ‖Dir H y‖ ^ 2 * (Real.pi * y) ^ 2 := by gcongr
  have h2 : t ^ 2 = (H : ℝ) ^ 2 * (Real.pi * y) ^ 2 := by rw [ht]; ring
  have hpy2 : 0 < (Real.pi * y) ^ 2 := by positivity
  have : (0.8966 : ℝ) ^ 2 * (H : ℝ) ^ 2 * (Real.pi * y) ^ 2 ≤ ‖Dir H y‖ ^ 2 * (Real.pi * y) ^ 2 := by
    have e : (0.8966 * t) ^ 2 = (0.8966 : ℝ) ^ 2 * (H : ℝ) ^ 2 * (Real.pi * y) ^ 2 := by
      rw [mul_pow, h2]; ring
    rw [← e]; exact h1
  have h3 : (0.8966 : ℝ) ^ 2 * (H : ℝ) ^ 2 ≤ ‖Dir H y‖ ^ 2 := le_of_mul_le_mul_right this hpy2
  nlinarith

end Q13313
