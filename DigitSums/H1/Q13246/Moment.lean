import Mathlib
import DigitSums.H1.Q13206.Spec

open Real MeasureTheory
noncomputable section
namespace DigitSums.H1.Q13246
open DigitSums.H1.Q13206.Spec hiding wgt

lemma e_add (a b : ℝ) : e (a + b) = e a * e b := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma e_nat_mul (n : ℕ) (t : ℝ) : e (n * t) = e t ^ n := by
  unfold e; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring

lemma e_re (t : ℝ) : (e t).re = Real.cos (2 * π * t) := by
  unfold e
  have : (2 * (π : ℂ) * Complex.I * (t : ℂ)) = ((2 * π * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]

lemma e_im (t : ℝ) : (e t).im = Real.sin (2 * π * t) := by
  unfold e
  have : (2 * (π : ℂ) * Complex.I * (t : ℂ)) = ((2 * π * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_im]

lemma e_conj (t : ℝ) : (starRingEnd ℂ) (e t) = e (-t) := by
  unfold e; rw [← Complex.exp_conj]; congr 1; simp [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]

lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e; rw [Complex.exp_eq_one_iff]; exact ⟨k, by push_cast; ring⟩

lemma norm_e_sub_one_sq (t : ℝ) : ‖e t - 1‖ ^ 2 = 4 * Real.sin (π * t) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, e_re, e_im, Complex.one_re, Complex.one_im]
  have h1 : Real.cos (2 * π * t) = 1 - 2 * Real.sin (π * t) ^ 2 := by
    have := Real.cos_sq_add_sin_sq (π * t)
    have h2 : Real.cos (2 * π * t) = 2 * Real.cos (π * t) ^ 2 - 1 := by
      rw [← Real.cos_two_mul]; ring_nf
    rw [h2]; nlinarith
  have h3 : Real.sin (2 * π * t) = 2 * Real.sin (π * t) * Real.cos (π * t) := by
    rw [← Real.sin_two_mul]; ring_nf
  rw [h1, h3]
  have := Real.cos_sq_add_sin_sq (π * t)
  nlinarith

lemma sum_e_roots (b : ℕ) (hb : 0 < b) (y : ℝ) (c : ℤ) :
    ∑ j ∈ Finset.range b, e (c * ((y + j) / b)) =
      if (b : ℤ) ∣ c then (b : ℂ) * e (c * y / b) else 0 := by
  have hbR : (b : ℝ) ≠ 0 := by positivity
  have h1 : ∀ j : ℕ, e (c * ((y + j) / b)) = e (c * y / b) * e (c / b) ^ j := by
    intro j
    have : (c : ℝ) * ((y + j) / b) = c * y / b + j * (c / b) := by field_simp
    rw [this, e_add, e_nat_mul]
  simp_rw [h1]
  rw [← Finset.mul_sum]
  split_ifs with hd
  · obtain ⟨m, hm⟩ := hd
    have : e (c / b : ℝ) = 1 := by
      have : ((c : ℝ) / b) = ((m : ℤ) : ℝ) := by
        rw [hm]; push_cast; field_simp
      rw [this, e_int]
    rw [this]; simp [mul_comm]
  · have hne : e ((c : ℝ) / b) ≠ 1 := by
      intro h
      apply hd
      unfold e at h
      rw [Complex.exp_eq_one_iff] at h
      obtain ⟨n, hn⟩ := h
      refine ⟨n, ?_⟩
      have h2 : ((c : ℝ) / b) = n := by
        have : (2 * (π : ℂ) * Complex.I) * (((c : ℝ) / b : ℝ) : ℂ) = n * (2 * π * Complex.I) := by
          rw [← hn]
        have h3 : (((c : ℝ) / b : ℝ) : ℂ) = n := by
          have hne2 : (2 * (π : ℂ) * Complex.I) ≠ 0 := by
            simp [Real.pi_ne_zero, Complex.I_ne_zero]
          apply mul_left_cancel₀ hne2; rw [this]; ring
        exact_mod_cast h3
      have : (c : ℝ) = (b : ℝ) * n := by field_simp at h2; linarith
      exact_mod_cast this
    have hpow : e ((c : ℝ) / b) ^ b = 1 := by
      rw [← e_nat_mul]
      have : (b : ℝ) * (c / b) = ((c : ℤ) : ℝ) := by field_simp
      rw [this, e_int]
    rw [geom_sum_eq hne, hpow]; simp


def FF (b : ℕ) (x : ℝ) : ℂ := ∑ i ∈ Finset.range b, e (i * x)

lemma sin_sq_bx (b : ℕ) (x : ℝ) :
    Real.sin (π * (b * x)) ^ 2 = Real.sin (π * x) ^ 2 * ‖FF b x‖ ^ 2 := by
  by_cases hx : Real.sin (π * x) = 0
  · -- then sin(π b x) = 0 too
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hx
    have : π * (b * x) = ((b * n : ℤ) : ℝ) * π := by
      push_cast; linear_combination (-(b:ℝ)) * hn
    rw [this, Real.sin_int_mul_pi, hx]; simp
  · have hz : e x - 1 ≠ 0 := by
      intro h
      have := norm_e_sub_one_sq x
      rw [sub_eq_zero.mp h] at this
      simp at this
      exact hx this
    have hF : FF b x * (e x - 1) = e x ^ b - 1 := by
      have : FF b x = ∑ i ∈ Finset.range b, e x ^ i := by
        unfold FF; apply Finset.sum_congr rfl; intro i _; rw [e_nat_mul]
      rw [this, geom_sum_mul]
    have hb : e x ^ b = e (b * x) := (e_nat_mul b x).symm
    have h5 := norm_e_sub_one_sq (b * x)
    rw [hb] at hF
    have h6 : ‖FF b x‖ ^ 2 * ‖e x - 1‖ ^ 2 = ‖e (b * x) - 1‖ ^ 2 := by
      rw [← hF, norm_mul, mul_pow]
    rw [h5, norm_e_sub_one_sq x] at h6
    linarith

lemma wgt_sq (b : ℕ) (hb : 0 < b) (j : ℕ) (y : ℝ) :
    (DigitSums.H1.Q13206.Spec.wgt b j y) ^ 2 = ‖FF b ((y + j) / b)‖ ^ 2 / (b : ℝ) ^ 2 := by
  have hbR : (b : ℝ) ≠ 0 := by positivity
  unfold DigitSums.H1.Q13206.Spec.wgt
  split_ifs with h
  · obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h
    have hx : (y + j) / b = (n : ℝ) := by
      have : π * ((y + j) / b) = π * n := by rw [← hn]; ring
      exact mul_left_cancel₀ Real.pi_ne_zero this
    have : FF b ((y + j) / b) = b := by
      unfold FF; rw [hx]
      have : ∀ i ∈ Finset.range b, e ((i : ℝ) * (n : ℝ)) = 1 := by
        intro i _
        have := e_int ((i : ℤ) * n)
        push_cast at this; exact this
      rw [Finset.sum_congr rfl this]; simp
    rw [this]; simp; field_simp
  · have hs := sin_sq_bx b ((y + j) / b)
    have h1 : (b : ℝ) * ((y + j) / b) = y + j := by field_simp
    rw [h1] at hs
    have h2 : Real.sin (π * (y + j)) ^ 2 = Real.sin (π * y) ^ 2 := by
      have : π * (y + j) = π * y + j * π := by ring
      have h1 : ((-1 : ℝ) ^ j) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; simp
      rw [this, Real.sin_add_nat_mul_pi, mul_pow, h1, one_mul]
    rw [h2] at hs
    unfold zf
    rw [div_pow, mul_pow, sq_abs, sq_abs, hs]
    have : Real.sin (π * ((y + j) / b)) ^ 2 ≠ 0 := pow_ne_zero 2 h
    generalize Real.sin (π * ((y + j) / b)) ^ 2 = s2 at this ⊢
    generalize ‖FF b ((y + j) / b)‖ ^ 2 = N
    field_simp

lemma wgt_sq_c (b : ℕ) (hb : 0 < b) (j : ℕ) (y : ℝ) :
    (((DigitSums.H1.Q13206.Spec.wgt b j y) ^ 2 : ℝ) : ℂ) =
      (1 / (b : ℂ) ^ 2) * ∑ i ∈ Finset.range b, ∑ i' ∈ Finset.range b,
        e ((((i : ℤ) - i' : ℤ) : ℝ) * ((y + j) / b)) := by
  rw [wgt_sq b hb]
  have h : (((‖FF b ((y + j) / b)‖ ^ 2 : ℝ)) : ℂ) = FF b ((y + j) / b) * (starRingEnd ℂ) (FF b ((y + j) / b)) := by
    rw [Complex.mul_conj']; push_cast; ring
  push_cast at h ⊢
  rw [div_eq_inv_mul, one_div, h]
  congr 1
  unfold FF
  rw [map_sum, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro i' _
  rw [e_conj, ← e_add]; congr 1; push_cast; ring


lemma e_zero' : e 0 = 1 := by simpa using e_int 0

lemma countA (b n : ℕ) (h : b = n + 1) :
    ∑ i ∈ Finset.range b, ∑ i' ∈ Finset.range b, (if i' = i + 1 then (b : ℂ) else 0)
      = (n : ℂ) * b := by
  subst h
  have h1 : ∀ i ∈ Finset.range (n + 1), ∑ i' ∈ Finset.range (n + 1),
      (if i' = i + 1 then ((n + 1 : ℕ) : ℂ) else 0) =
        if i + 1 < n + 1 then ((n + 1 : ℕ) : ℂ) else 0 := by
    intro i _
    rw [Finset.sum_ite_eq']; simp [Finset.mem_range]
  rw [Finset.sum_congr rfl h1, Finset.sum_range_succ]
  have h2 : ∀ i ∈ Finset.range n, (if i + 1 < n + 1 then ((n + 1 : ℕ) : ℂ) else 0) =
      ((n + 1 : ℕ) : ℂ) := by
    intro i hi
    rw [if_pos]; simp at hi; omega
  rw [Finset.sum_congr rfl h2]; simp; ring

lemma countB (b n : ℕ) (h : b = n + 1) (v : ℂ) :
    ∑ i ∈ Finset.range b, ∑ i' ∈ Finset.range b,
      (if i = n then (if i' = 0 then v else 0) else 0) = v := by
  subst h
  have : ∀ i ∈ Finset.range (n + 1), ∑ i' ∈ Finset.range (n + 1),
      (if i = n then (if i' = 0 then v else 0) else 0) = if i = n then v else 0 := by
    intro i _
    by_cases hi : i = n
    · simp [hi]
    · simp [hi]
  rw [Finset.sum_congr rfl this]; simp

lemma dvd_iff_pairs (b i i' : ℕ) (hi : i < b) (hi' : i' < b) :
    ((b : ℤ) ∣ ((i : ℤ) - i' + 1)) ↔ (i' = i + 1 ∨ (i + 1 = b ∧ i' = 0)) := by
  constructor
  · rintro ⟨m, hm⟩
    have hb0 : (0 : ℤ) < b := by exact_mod_cast (by omega : 0 < b)
    have hi2 : (i : ℤ) + 1 ≤ b := by exact_mod_cast hi
    have hi3 : (i' : ℤ) + 1 ≤ b := by exact_mod_cast hi'
    have hm1 : m ≤ 1 := by
      by_contra hc
      push_neg at hc
      nlinarith [(Int.natCast_nonneg i'), (Int.natCast_nonneg i)]
    have hm0 : 0 ≤ m := by
      by_contra hc
      push_neg at hc
      have : m ≤ -1 := by omega
      nlinarith [(Int.natCast_nonneg i'), (Int.natCast_nonneg i)]
    interval_cases m
    · left; omega
    · right; omega
  · rintro (h | ⟨h1, h2⟩)
    · subst h; exact ⟨0, by push_cast; ring⟩
    · subst h2; refine ⟨1, ?_⟩; rw [← h1]; push_cast; ring

lemma fejer (b : ℕ) (hb : 2 ≤ b) (y d : ℝ) :
    ∑ j ∈ Finset.range b, (((DigitSums.H1.Q13206.Spec.wgt b j y) ^ 2 : ℝ) : ℂ) * e ((y + j) / b + d)
      = e d * (1 - 1 / (b : ℂ) + e y / b) := by
  have hb0 : 0 < b := by omega
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb0.ne'
  have step1 : ∀ j ∈ Finset.range b,
      (((DigitSums.H1.Q13206.Spec.wgt b j y) ^ 2 : ℝ) : ℂ) * e ((y + j) / b + d) =
      ∑ i ∈ Finset.range b, ∑ i' ∈ Finset.range b,
        (e d / (b : ℂ) ^ 2) * e ((((i : ℤ) - i' + 1 : ℤ) : ℝ) * ((y + j) / b)) := by
    intro j _
    rw [wgt_sq_c b hb0 j y]
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro i' _
    have : (((i : ℤ) - i' + 1 : ℤ) : ℝ) * ((y + j) / b) =
        (((i : ℤ) - i' : ℤ) : ℝ) * ((y + j) / b) + (y + j) / b := by push_cast; ring
    rw [this, e_add, e_add]; field_simp
  obtain ⟨n, hn⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
  have hpair : ∀ i ∈ Finset.range b, ∀ i' ∈ Finset.range b,
      (∑ j ∈ Finset.range b, e ((((i : ℤ) - i' + 1 : ℤ) : ℝ) * ((y + j) / b))) =
      (if i' = i + 1 then (b : ℂ) else 0) +
        (if i = n then (if i' = 0 then (b : ℂ) * e y else 0) else 0) := by
    intro i hi i' hi'
    rw [Finset.mem_range] at hi hi'
    rw [sum_e_roots b hb0]; simp only [dvd_iff_pairs b i i' hi hi']
    by_cases h1 : i' = i + 1
    · have h2 : ¬ (i = n) := by omega
      rw [if_pos (Or.inl h1), if_pos h1, if_neg h2, add_zero]
      have : (((i : ℤ) - i' + 1 : ℤ) : ℝ) = 0 := by rw [h1]; push_cast; ring
      rw [this]; simp [e_zero']
    · by_cases h2 : i + 1 = b ∧ i' = 0
      · have h3 : i = n := by omega
        rw [if_pos (Or.inr h2), if_neg h1, if_pos h3, if_pos h2.2, zero_add]
        have : (((i : ℤ) - i' + 1 : ℤ) : ℝ) * y / b = y := by
          have h5 : (i : ℝ) + 1 = b := by exact_mod_cast h2.1
          rw [h2.2]; push_cast
          rw [show ((i : ℝ) - 0 + 1) = b by linarith]; field_simp
        rw [this]
      · have h3 : ¬ (i = n) ∨ ¬ (i' = 0) := by
          by_contra hc; push_neg at hc; exact h2 ⟨by omega, hc.2⟩
        rw [if_neg (by tauto), if_neg h1, zero_add]
        rcases h3 with h3 | h3 <;> simp [h3]
  calc _ = ∑ j ∈ Finset.range b, ∑ i ∈ Finset.range b, ∑ i' ∈ Finset.range b,
        (e d / (b : ℂ) ^ 2) * e ((((i : ℤ) - i' + 1 : ℤ) : ℝ) * ((y + j) / b)) :=
        Finset.sum_congr rfl step1
    _ = ∑ i ∈ Finset.range b, ∑ i' ∈ Finset.range b, ∑ j ∈ Finset.range b,
        (e d / (b : ℂ) ^ 2) * e ((((i : ℤ) - i' + 1 : ℤ) : ℝ) * ((y + j) / b)) := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
    _ = ∑ i ∈ Finset.range b, ∑ i' ∈ Finset.range b, (e d / (b : ℂ) ^ 2) *
        ((if i' = i + 1 then (b : ℂ) else 0) +
        (if i = n then (if i' = 0 then (b : ℂ) * e y else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro i hi
        apply Finset.sum_congr rfl; intro i' hi'
        rw [← Finset.mul_sum, hpair i hi i' hi']
    _ = (e d / (b : ℂ) ^ 2) * (((n : ℂ) * b) + (b : ℂ) * e y) := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [countA b n hn, countB b n hn]
    _ = _ := by
        have : (n : ℂ) = b - 1 := by rw [hn]; push_cast; ring
        rw [this]; field_simp


lemma alg (b C S cd sd s2 : ℝ) (hb : 2 ≤ b) (hs2 : 0 ≤ s2) (hcd : cd = 1 - 2 * s2)
    (hsc : sd ^ 2 + cd ^ 2 = 1)
    (h1 : C = (1 - 1 / b) * cd + (1 / b) * (cd * C - sd * S))
    (h2 : S = (1 - 1 / b) * sd + (1 / b) * (sd * C + cd * S)) :
    1 / 2 - C / 2 = b * (b + 1) * s2 / ((b - 1) ^ 2 + 4 * b * s2) := by
  have hb0 : b ≠ 0 := by positivity
  have h1' : b * C = (b - 1) * cd + cd * C - sd * S := by
    field_simp at h1; linarith
  have h2' : b * S = (b - 1) * sd + sd * C + cd * S := by
    field_simp at h2; linarith
  have hCD : C * (b ^ 2 - 2 * b * cd + 1) = (b - 1) * (b * cd - 1) := by
    linear_combination (b - cd) * h1' - sd * h2' - (C + (b - 1)) * hsc
  have hD : (b - 1) ^ 2 + 4 * b * s2 ≠ 0 := by nlinarith
  rw [eq_div_iff hD]
  subst hcd
  linear_combination (-1 / 2) * hCD

lemma dd_sin_sq (b : ℕ) (α : ℝ) :
    Real.sin (π * dd b α) ^ 2 = Real.sin (π * ((b : ℝ) - 1) * α) ^ 2 := by
  unfold dd
  set x := ((b : ℝ) - 1) * α
  have h1 : π * ((b : ℝ) - 1) * α = π * x := by simp only [x]; ring
  rw [h1]
  have h2 : Real.sin (π * (x - round x)) ^ 2 = Real.sin (π * x) ^ 2 := by
    have : π * (x - round x) = π * x - (round x : ℤ) * π := by ring
    have h3 : ((-1 : ℝ) ^ (round x)) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; simp
    rw [this, Real.sin_sub_int_mul_pi, mul_pow, h3, one_mul]
  rcases abs_cases (x - round x) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; exact h2
  · rw [h, mul_neg, Real.sin_neg, neg_sq]; exact h2

lemma T2_cos (b : ℕ) (hb : 2 ≤ b) (α y : ℝ) :
    T2 b α (fun x => Real.cos (2 * π * x)) y =
      (1 - 1 / (b : ℝ)) * Real.cos (2 * π * dd b α) + (1 / (b : ℝ)) * Real.cos (2 * π * (dd b α + y)) := by
  have h := congrArg Complex.re (fejer b hb y (dd b α))
  have hr : e (dd b α) * (1 - 1 / (b : ℂ) + e y / b) =
      (((1 - 1 / (b : ℝ) : ℝ)) : ℂ) * e (dd b α) + ((1 / (b : ℝ) : ℝ) : ℂ) * e (dd b α + y) := by
    rw [e_add]; push_cast; ring
  rw [hr, Complex.re_sum] at h
  simp only [Complex.re_ofReal_mul, Complex.add_re, e_re] at h
  unfold T2
  exact h

lemma T2_sin (b : ℕ) (hb : 2 ≤ b) (α y : ℝ) :
    T2 b α (fun x => Real.sin (2 * π * x)) y =
      (1 - 1 / (b : ℝ)) * Real.sin (2 * π * dd b α) + (1 / (b : ℝ)) * Real.sin (2 * π * (dd b α + y)) := by
  have h := congrArg Complex.im (fejer b hb y (dd b α))
  have hr : e (dd b α) * (1 - 1 / (b : ℂ) + e y / b) =
      (((1 - 1 / (b : ℝ) : ℝ)) : ℂ) * e (dd b α) + ((1 / (b : ℝ) : ℝ) : ℂ) * e (dd b α + y) := by
    rw [e_add]; push_cast; ring
  rw [hr, Complex.im_sum] at h
  simp only [Complex.im_ofReal_mul, Complex.add_im, e_im] at h
  unfold T2
  exact h


theorem stationary_moment (b : ℕ) (hb : 2 ≤ b) (α : ℝ) (ν : Measure ℝ)
    (hν : IsT2Inv b α ν) :
    ∫ y, DigitSums.H1.Q13206.Spec.zf y ^ 2 ∂ν = DigitSums.H1.Q13206.Spec.tpar b α := by
  obtain ⟨hprob, _, hinv⟩ := hν
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  have hcc : Continuous fun y : ℝ => Real.cos (2 * π * y) := by fun_prop
  have hsc : Continuous fun y : ℝ => Real.sin (2 * π * y) := by fun_prop
  have hc : Integrable (fun y : ℝ => Real.cos (2 * π * y)) ν :=
    Integrable.of_bound hcc.aestronglyMeasurable 1
      (ae_of_all _ fun y => by simpa using Real.abs_cos_le_one _)
  have hs : Integrable (fun y : ℝ => Real.sin (2 * π * y)) ν :=
    Integrable.of_bound hsc.aestronglyMeasurable 1
      (ae_of_all _ fun y => by simpa using Real.abs_sin_le_one _)
  set d := dd b α with hd
  set C := ∫ y, Real.cos (2 * π * y) ∂ν with hC
  set S := ∫ y, Real.sin (2 * π * y) ∂ν with hS
  have hshift_c : ∫ y, Real.cos (2 * π * (d + y)) ∂ν =
      Real.cos (2 * π * d) * C - Real.sin (2 * π * d) * S := by
    have : ∀ y : ℝ, Real.cos (2 * π * (d + y)) =
        Real.cos (2 * π * d) * Real.cos (2 * π * y) - Real.sin (2 * π * d) * Real.sin (2 * π * y) := by
      intro y; rw [← Real.cos_add]; ring_nf
    simp_rw [this]
    rw [integral_sub (hc.const_mul _) (hs.const_mul _), integral_const_mul, integral_const_mul]
  have hshift_s : ∫ y, Real.sin (2 * π * (d + y)) ∂ν =
      Real.sin (2 * π * d) * C + Real.cos (2 * π * d) * S := by
    have : ∀ y : ℝ, Real.sin (2 * π * (d + y)) =
        Real.sin (2 * π * d) * Real.cos (2 * π * y) + Real.cos (2 * π * d) * Real.sin (2 * π * y) := by
      intro y; rw [← Real.sin_add]; ring_nf
    simp_rw [this]
    rw [integral_add (hc.const_mul _) (hs.const_mul _), integral_const_mul, integral_const_mul]
  have h1 : C = (1 - 1 / (b : ℝ)) * Real.cos (2 * π * d) +
      (1 / (b : ℝ)) * (Real.cos (2 * π * d) * C - Real.sin (2 * π * d) * S) := by
    have := hinv (fun x => Real.cos (2 * π * x)) hcc (fun x => by
      show Real.cos (2 * π * (x + 1)) = _
      rw [show 2 * π * (x + 1) = 2 * π * x + 2 * π by ring, Real.cos_add_two_pi])
    have e1 : (fun y => T2 b α (fun x => Real.cos (2 * π * x)) y) = fun y =>
        (1 - 1 / (b : ℝ)) * Real.cos (2 * π * d) + (1 / (b : ℝ)) * Real.cos (2 * π * (d + y)) :=
      funext fun y => T2_cos b hb α y
    have hc2 : Integrable (fun y : ℝ => Real.cos (2 * π * (d + y))) ν :=
      Integrable.of_bound (by fun_prop : Continuous fun y : ℝ => Real.cos (2 * π * (d + y))).aestronglyMeasurable 1
        (ae_of_all _ fun y => by simpa using Real.abs_cos_le_one _)
    rw [e1, integral_add (integrable_const _) (hc2.const_mul _), integral_const_mul (1 / (b : ℝ)), hshift_c] at this
    simp at this
    simp only [one_div] at this ⊢
    exact this.symm
  have h2 : S = (1 - 1 / (b : ℝ)) * Real.sin (2 * π * d) +
      (1 / (b : ℝ)) * (Real.sin (2 * π * d) * C + Real.cos (2 * π * d) * S) := by
    have := hinv (fun x => Real.sin (2 * π * x)) hsc (fun x => by
      show Real.sin (2 * π * (x + 1)) = _
      rw [show 2 * π * (x + 1) = 2 * π * x + 2 * π by ring, Real.sin_add_two_pi])
    have e1 : (fun y => T2 b α (fun x => Real.sin (2 * π * x)) y) = fun y =>
        (1 - 1 / (b : ℝ)) * Real.sin (2 * π * d) + (1 / (b : ℝ)) * Real.sin (2 * π * (d + y)) :=
      funext fun y => T2_sin b hb α y
    have hs2 : Integrable (fun y : ℝ => Real.sin (2 * π * (d + y))) ν :=
      Integrable.of_bound (by fun_prop : Continuous fun y : ℝ => Real.sin (2 * π * (d + y))).aestronglyMeasurable 1
        (ae_of_all _ fun y => by simpa using Real.abs_sin_le_one _)
    rw [e1, integral_add (integrable_const _) (hs2.const_mul _), integral_const_mul (1 / (b : ℝ)), hshift_s] at this
    simp at this
    simp only [one_div] at this ⊢
    exact this.symm
  have hz : ∫ y, DigitSums.H1.Q13206.Spec.zf y ^ 2 ∂ν = 1 / 2 - C / 2 := by
    have : ∀ y : ℝ, DigitSums.H1.Q13206.Spec.zf y ^ 2 = 1 / 2 - (1 / 2) * Real.cos (2 * π * y) := by
      intro y
      unfold DigitSums.H1.Q13206.Spec.zf
      rw [sq_abs, Real.sin_sq_eq_half_sub, show 2 * (π * y) = 2 * π * y by ring]; ring
    simp_rw [this]
    rw [integral_sub (integrable_const _) (hc.const_mul _), integral_const_mul]
    simp; ring
  rw [hz]
  have hsin : Real.sin (π * d) ^ 2 = Real.sin (π * ((b : ℝ) - 1) * α) ^ 2 := dd_sin_sq b α
  have hcd : Real.cos (2 * π * d) = 1 - 2 * Real.sin (π * d) ^ 2 := by
    rw [show 2 * π * d = 2 * (π * d) by ring, Real.cos_two_mul, ← Real.sin_sq_add_cos_sq (π * d)]
    ring_nf
  have hsc2 : Real.sin (2 * π * d) ^ 2 + Real.cos (2 * π * d) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  unfold DigitSums.H1.Q13206.Spec.tpar
  rw [← hsin]
  exact alg b C S _ _ _ hbR (sq_nonneg _) hcd hsc2 h1 h2

end DigitSums.H1.Q13246
