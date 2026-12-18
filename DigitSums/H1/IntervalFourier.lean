import Mathlib
import DigitSums.H1.Defs

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

theorem IntervalFourier_aux_e_add (x y : ℝ) : Spec.e (x + y) = Spec.e x * Spec.e y := by
  unfold Spec.e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem IntervalFourier_aux_zeta (q : ℕ) (hq : 1 ≤ q) (m : ℤ) (k : ℕ) :
    Spec.e ((k : ℝ) * m / q) = (Complex.exp (2 * Real.pi * Complex.I * m / q)) ^ k := by
  unfold Spec.e
  rw [← Complex.exp_nat_mul]
  congr 1
  have : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp

theorem IntervalFourier_aux_sum (q : ℕ) (hq : 1 ≤ q) (m : ℤ) :
    ∑ k ∈ Finset.range q, Spec.e ((k : ℝ) * m / q) = if (q : ℤ) ∣ m then (q : ℂ) else 0 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [IntervalFourier_aux_zeta q hq m]
  set ζ := Complex.exp (2 * Real.pi * Complex.I * m / q) with hζ
  have hζq : ζ ^ q = 1 := by
    rw [hζ, ← Complex.exp_nat_mul]
    have : (q : ℂ) * (2 * Real.pi * Complex.I * m / q) = m * (2 * Real.pi * Complex.I) := by
      field_simp
    rw [this]
    exact Complex.exp_int_mul_two_pi_mul_I m
  by_cases hd : (q : ℤ) ∣ m
  · rw [if_pos hd]
    obtain ⟨t, ht⟩ := hd
    have : ζ = 1 := by
      rw [hζ, ht]
      have : 2 * (Real.pi : ℂ) * Complex.I * ((q * t : ℤ) : ℂ) / q = t * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I t
    simp [this]
  · rw [if_neg hd]
    have hne : ζ ≠ 1 := by
      intro h
      rw [hζ, Complex.exp_eq_one_iff] at h
      obtain ⟨n, hn⟩ := h
      apply hd
      refine ⟨n, ?_⟩
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have : (m : ℂ) = q * n := by
        rw [div_eq_iff hq0] at hn
        apply mul_left_cancel₀ hpi
        linear_combination hn
      exact_mod_cast this
    rw [geom_sum_eq hne, hζq]
    simp

namespace IntervalFourierAux

lemma norm_e (y : ℝ) : ‖Spec.e y‖ = 1 := by
  unfold Spec.e
  rw [show (2 * Real.pi * Complex.I * (y : ℂ)) = ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma e_nat_mul (m : ℕ) (x : ℝ) : Spec.e (m * x) = Spec.e x ^ m := by
  unfold Spec.e
  rw [← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

lemma abs_sin_ge (x : ℝ) : 2 * Spec.dnint x ≤ |Real.sin (Real.pi * x)| := by
  unfold Spec.dnint
  set y := x - (round x : ℝ) with hy
  have hy2 : |y| ≤ 1 / 2 := abs_sub_round x
  have hx : Real.pi * x = Real.pi * y + ((round x : ℤ) : ℝ) * Real.pi := by rw [hy]; ring
  rw [hx, Real.sin_add_int_mul_pi]
  simp only [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have key : 2 * |y| ≤ Real.sin (Real.pi * |y|) := by
    have h0 : 0 ≤ Real.pi * |y| := by positivity
    have h1 : Real.pi * |y| ≤ Real.pi / 2 := by
      have := Real.pi_pos
      nlinarith
    have := Real.mul_le_sin h0 h1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    calc 2 * |y| = 2 / Real.pi * (Real.pi * |y|) := by field_simp
      _ ≤ _ := this
  rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h] at key ⊢
    exact le_trans key (le_abs_self _)
  · rw [h] at key ⊢
    rw [show Real.pi * y = -(Real.pi * -y) by ring, Real.sin_neg, abs_neg]
    exact le_trans key (le_abs_self _)

lemma norm_e_sub_one (x : ℝ) : 4 * Spec.dnint x ≤ ‖Spec.e x - 1‖ := by
  unfold Spec.e
  rw [show (2 * Real.pi * Complex.I * (x : ℂ)) = Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) by
    push_cast; ring, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, show 2 * Real.pi * x / 2 = Real.pi * x by ring]
  have := abs_sin_ge x
  norm_num
  linarith

lemma geom_dnint (a b : ℕ) (x : ℝ) (hx : Spec.dnint x ≠ 0) :
    ‖∑ m ∈ Finset.Ico a b, Spec.e (m * x)‖ ≤ 1 / (2 * Spec.dnint x) := by
  have hd : 0 < Spec.dnint x := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hx)
  set z := Spec.e x with hz
  have hz1 : 4 * Spec.dnint x ≤ ‖z - 1‖ := norm_e_sub_one x
  have hzpos : 0 < ‖z - 1‖ := by linarith
  have hzne : z ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at hzpos; exact lt_irrefl _ hzpos
  rcases le_or_gt a b with hab | hab
  · have hsum : ∑ m ∈ Finset.Ico a b, Spec.e (m * x) = ∑ m ∈ Finset.Ico a b, z ^ m :=
      Finset.sum_congr rfl (fun m _ => e_nat_mul m x)
    rw [hsum, geom_sum_Ico hzne hab, norm_div]
    have hnz : ‖z‖ = 1 := norm_e x
    have hnum : ‖z ^ b - z ^ a‖ ≤ 2 := by
      refine le_trans (norm_sub_le _ _) ?_
      rw [norm_pow, norm_pow, hnz, one_pow, one_pow]; norm_num
    rw [div_le_div_iff₀ hzpos (by positivity)]
    nlinarith [norm_nonneg (z ^ b - z ^ a)]
  · rw [Finset.Ico_eq_empty_of_le hab.le]
    simp
    positivity

lemma dnint_lb (M k : ℕ) (hk : 1 ≤ k) (hkM : k < M) :
    ((min k (M - k) : ℕ) : ℝ) / M ≤ Spec.dnint (-((k : ℝ) / M)) := by
  have hM : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  unfold Spec.dnint
  set n : ℤ := round (-((k : ℝ) / M)) with hn
  have h1 : |(-((k : ℝ) / M)) - n| = |(k : ℝ) + (n : ℝ) * M| / M := by
    rw [show (-((k : ℝ) / M)) - n = -(((k : ℝ) + (n : ℝ) * M) / M) by field_simp; ring]
    rw [abs_neg, abs_div, abs_of_pos hM]
  rw [h1]
  apply div_le_div_of_nonneg_right _ hM.le
  have hz : (min (k : ℤ) ((M : ℤ) - k) : ℤ) ≤ |(k : ℤ) + n * M| := by
    rcases le_or_gt 0 n with h | h
    · have : 0 ≤ n * (M : ℤ) := by positivity
      rw [abs_of_nonneg (by omega)]
      have := min_le_left (k : ℤ) ((M : ℤ) - k)
      omega
    · have : n * (M : ℤ) ≤ -(M : ℤ) := by nlinarith
      rw [abs_of_nonpos (by omega)]
      have := min_le_right (k : ℤ) ((M : ℤ) - k)
      omega
  have hz' : ((min (k : ℤ) ((M : ℤ) - k) : ℤ) : ℝ) ≤ ((|(k : ℤ) + n * M| : ℤ) : ℝ) := by exact_mod_cast hz
  push_cast at hz'
  rw [Nat.cast_min, Nat.cast_sub hkM.le]
  exact hz'

lemma c_norm (M L U k : ℕ) (hk : 1 ≤ k) (hkM : k < M) (hLU : L ≤ U) :
    ‖(1 / (M : ℂ)) * ∑ y ∈ Finset.Icc L U, Spec.e (-((k : ℝ) * y / M))‖
      ≤ 1 / (2 * ((min k (M - k) : ℕ) : ℝ)) := by
  have hM : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hmin : (1 : ℝ) ≤ (min k (M - k) : ℕ) := by
    exact_mod_cast (by omega : 1 ≤ min k (M - k))
  have hIcc : Finset.Icc L U = Finset.Ico L (U + 1) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hsum : ∑ y ∈ Finset.Icc L U, Spec.e (-((k : ℝ) * y / M))
      = ∑ y ∈ Finset.Ico L (U + 1), Spec.e ((y : ℝ) * (-((k : ℝ) / M))) := by
    rw [hIcc]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    congr 1; ring
  rw [hsum, norm_mul]
  have hlb := dnint_lb M k hk hkM
  have hpos : (0 : ℝ) < (min k (M - k) : ℕ) := lt_of_lt_of_le one_pos hmin
  have hdpos : 0 < Spec.dnint (-((k : ℝ) / M)) :=
    lt_of_lt_of_le (div_pos hpos hM) hlb
  have hg := geom_dnint L (U + 1) (-((k : ℝ) / M)) hdpos.ne'
  have hn1 : ‖(1 / (M : ℂ))‖ = 1 / (M : ℝ) := by
    simp [norm_div]
  rw [hn1]
  have h2 : 1 / (2 * Spec.dnint (-((k : ℝ) / M))) ≤ 1 / (2 * ((min k (M - k) : ℕ) : ℝ) / M) := by
    rw [mul_div_assoc]
    apply one_div_le_one_div_of_le (mul_pos two_pos (div_pos hpos hM))
    linarith
  calc 1 / (M : ℝ) * ‖∑ y ∈ Finset.Ico L (U + 1), Spec.e ((y : ℝ) * (-((k : ℝ) / M)))‖
      ≤ 1 / (M : ℝ) * (1 / (2 * ((min k (M - k) : ℕ) : ℝ) / M)) := by
        gcongr; exact hg.trans h2
    _ = 1 / (2 * ((min k (M - k) : ℕ) : ℝ)) := by
        field_simp

lemma harm_le (U : ℕ) : ∑ v ∈ Finset.Icc 1 U, (1 : ℝ) / (v : ℝ) ≤ 1 + Real.log U := by
  have h := harmonic_le_one_add_log U
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa [one_div] using h

lemma sum_min_le (M : ℕ) (hM : 2 ≤ M) :
    ∑ k ∈ Finset.Ico 1 M, 1 / (2 * (min k (M - k) : ℕ) : ℝ) ≤ 1 + Real.log M := by
  have h1 : ∀ k ∈ Finset.Ico 1 M, 1 / (2 * (min k (M - k) : ℕ) : ℝ)
      ≤ (1 / (k : ℝ)) / 2 + (1 / ((M - k : ℕ) : ℝ)) / 2 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
    have hk2 : (1 : ℝ) ≤ ((M - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M - k)
    rcases le_total k (M - k) with h | h
    · rw [min_eq_left h]
      have : (1 / ((M - k : ℕ) : ℝ)) / 2 ≥ 0 := by positivity
      have e : 1 / (2 * (k : ℝ)) = (1 / (k : ℝ)) / 2 := by field_simp
      rw [e]; linarith
    · rw [min_eq_right h]
      have : (1 / (k : ℝ)) / 2 ≥ 0 := by positivity
      have e : 1 / (2 * ((M - k : ℕ) : ℝ)) = (1 / ((M - k : ℕ) : ℝ)) / 2 := by field_simp
      rw [e]; linarith
  refine le_trans (Finset.sum_le_sum h1) ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
  have hrefl : ∑ k ∈ Finset.Ico 1 M, (1 / ((M - k : ℕ) : ℝ))
      = ∑ k ∈ Finset.Ico 1 M, (1 / (k : ℝ)) := by
    refine Finset.sum_nbij' (fun k => M - k) (fun k => M - k) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
    · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
    · intro k hk; simp only [Finset.mem_Ico] at hk; omega
    · intro k hk; simp only [Finset.mem_Ico] at hk; omega
    · intro k hk; simp only [Finset.mem_Ico] at hk
      rfl
  rw [hrefl]
  have hsub : ∑ k ∈ Finset.Ico 1 M, (1 / (k : ℝ)) ≤ ∑ v ∈ Finset.Icc 1 M, (1 : ℝ) / (v : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    · intros; positivity
  have := harm_le M
  linarith

end IntervalFourierAux

theorem interval_fourier : ∃ C : ℝ, ∀ (M L U : ℕ), 2 ≤ M → L ≤ U → U < M →
    (∀ w : ℕ, w < M →
      (if L ≤ w ∧ w ≤ U then (1 : ℂ) else 0)
        = ∑ k ∈ Finset.range M,
            ((1 / (M : ℂ)) * ∑ y ∈ Finset.Icc L U, Spec.e (-((k : ℝ) * y / M))) * Spec.e ((k : ℝ) * w / M)) ∧
    (∑ k ∈ Finset.range M, ‖(1 / (M : ℂ)) * ∑ y ∈ Finset.Icc L U, Spec.e (-((k : ℝ) * y / M))‖)
      ≤ C * Real.log M := by
  refine ⟨5, fun M L U hM hLU hUM => ⟨?_, ?_⟩⟩
  · intro w hw
    have hM1 : 1 ≤ M := by omega
    have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have step : ∀ k ∈ Finset.range M,
        ((1 / (M : ℂ)) * ∑ y ∈ Finset.Icc L U, Spec.e (-((k : ℝ) * y / M))) * Spec.e ((k : ℝ) * w / M)
        = (1 / (M : ℂ)) * ∑ y ∈ Finset.Icc L U, Spec.e ((k : ℝ) * ((w : ℤ) - (y : ℤ) : ℤ) / M) := by
      intro k _
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [← IntervalFourier_aux_e_add]
      congr 1
      push_cast
      ring
    rw [Finset.sum_congr rfl step, ← Finset.mul_sum, Finset.sum_comm]
    have step2 : ∀ y ∈ Finset.Icc L U,
        ∑ k ∈ Finset.range M, Spec.e ((k : ℝ) * ((w : ℤ) - (y : ℤ) : ℤ) / M)
        = if y = w then (M : ℂ) else 0 := by
      intro y hy
      rw [Finset.mem_Icc] at hy
      rw [IntervalFourier_aux_sum M hM1]
      have : ((M : ℤ) ∣ (w : ℤ) - (y : ℤ)) ↔ y = w := by
        constructor
        · intro h
          obtain ⟨t, ht⟩ := h
          have h1 : (w : ℤ) < M := by exact_mod_cast hw
          have h2 : (y : ℤ) < M := by exact_mod_cast (by omega : y < M)
          have : t = 0 := by
            by_contra ht0
            rcases lt_or_gt_of_ne ht0 with h | h
            · nlinarith
            · nlinarith
          rw [this] at ht
          omega
        · intro h; subst h; simp
      by_cases h : y = w
      · rw [if_pos (this.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (this.mp h')), if_neg h]
    rw [Finset.sum_congr rfl step2]
    rw [Finset.sum_ite_eq' (Finset.Icc L U) w (fun _ => (M : ℂ))]
    by_cases h : L ≤ w ∧ w ≤ U
    · rw [if_pos (Finset.mem_Icc.mpr h), if_pos h]; field_simp
    · rw [if_neg (fun h' => h (Finset.mem_Icc.mp h')), if_neg h]; simp
  · have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM
    have hlog : (1 / 2 : ℝ) < Real.log M := by
      have h2 : Real.log 2 ≤ Real.log M := Real.log_le_log (by norm_num) hMr
      have := Real.log_two_gt_d9
      linarith
    have hsplit : Finset.range M = insert 0 (Finset.Ico 1 M) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h0 : ‖(1 / (M : ℂ)) * ∑ y ∈ Finset.Icc L U, Spec.e (-(((0 : ℕ) : ℝ) * y / M))‖ ≤ 1 := by
      rw [norm_mul]
      have hMpos : (0 : ℝ) < M := by positivity
      have hn1 : ‖(1 / (M : ℂ))‖ = 1 / (M : ℝ) := by simp [norm_div]
      rw [hn1]
      have : ‖∑ y ∈ Finset.Icc L U, Spec.e (-(((0 : ℕ) : ℝ) * y / M))‖ ≤ (M : ℝ) := by
        refine le_trans (norm_sum_le _ _) ?_
        simp only [IntervalFourierAux.norm_e, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
        exact_mod_cast (by omega : U + 1 - L ≤ M)
      calc 1 / (M : ℝ) * _ ≤ 1 / (M : ℝ) * M := by gcongr
        _ = 1 := by field_simp
    have h1 : ∑ k ∈ Finset.Ico 1 M, ‖(1 / (M : ℂ)) * ∑ y ∈ Finset.Icc L U, Spec.e (-((k : ℝ) * y / M))‖
        ≤ 1 + Real.log M := by
      refine le_trans (Finset.sum_le_sum (fun k hk => ?_)) (IntervalFourierAux.sum_min_le M hM)
      rw [Finset.mem_Ico] at hk
      exact IntervalFourierAux.c_norm M L U k hk.1 hk.2 hLU
    linarith

end DigitSums.H1
