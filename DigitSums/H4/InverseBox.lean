import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs
import DigitSums.H4.GeomSum
import DigitSums.H4.WeylDiff
import DigitSums.H4.LinearHits
import DigitSums.H4.WeylInverse
import DigitSums.H4.FiniteFourierCount

open Finset Polynomial

namespace H4

/-! ### `dist1` helpers -/

lemma ib_dist1_add_le (x y : ℝ) : dist1 (x + y) ≤ dist1 x + dist1 y := by
  have := wi_dist1_sub_le x (-y)
  rw [sub_neg_eq_add, wi_dist1_neg] at this
  exact this

lemma ib_dist1_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    dist1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, dist1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dist1]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (ib_dist1_add_le _ _).trans (by linarith)

lemma ib_dist1_intmul (n : ℤ) (y : ℝ) : dist1 ((n : ℝ) * y) ≤ |(n : ℝ)| * dist1 y := by
  calc dist1 ((n : ℝ) * y) ≤ |(n : ℝ) * y - ((n * round y : ℤ) : ℝ)| := wi_dist1_le_abs _ _
    _ = |(n : ℝ)| * dist1 y := by
        unfold dist1; rw [← abs_mul]; congr 1; push_cast; ring

lemma ib_dist1_natmul (n : ℕ) (y : ℝ) : dist1 ((n : ℝ) * y) ≤ (n : ℝ) * dist1 y := by
  have := ib_dist1_intmul (n : ℤ) y
  simpa using this

lemma ib_dist1_int (z : ℤ) : dist1 (z : ℝ) = 0 := by
  unfold dist1; rw [round_intCast]; simp

lemma ib_dist1_add_int (x : ℝ) (z : ℤ) : dist1 (x + z) = dist1 x := by
  apply le_antisymm
  · calc dist1 (x + z) ≤ |x + z - ((round x + z : ℤ) : ℝ)| := wi_dist1_le_abs _ _
      _ = dist1 x := by unfold dist1; congr 1; push_cast; ring
  · calc dist1 x ≤ |x - ((round (x + z) - z : ℤ) : ℝ)| := wi_dist1_le_abs _ _
      _ = dist1 (x + z) := by unfold dist1; congr 1; push_cast; ring

/-! ### `e` helpers -/

lemma ib_e_int (z : ℤ) : Spec.e (z : ℝ) = 1 := by
  unfold Spec.e
  rw [Complex.exp_eq_one_iff]
  exact ⟨z, by push_cast; ring⟩

lemma ib_norm_e_sub_one (φ : ℝ) : ‖Spec.e φ - 1‖ ≤ 2 * Real.pi * |φ| := by
  have h : Spec.e φ = Complex.exp (Complex.I * ((2 * Real.pi * φ : ℝ) : ℂ)) := by
    unfold Spec.e; congr 1; push_cast; ring
  rw [h]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos]
  norm_num

/-! ### affine change of variables -/

lemma ib_comp_inv (t0 : ℝ) (q : ℝ) (hq : q ≠ 0) :
    (C t0 + C q * X : ℝ[X]).comp (C (1 / q) * (X - C t0)) = X := by
  simp only [add_comp, C_comp, mul_comp, X_comp]
  rw [← mul_assoc, ← C_mul, mul_one_div_cancel hq, C_1, one_mul]
  ring

/-- coefficient formula: `p = R ∘ B` with `B = (X - t0)/q`. -/
lemma ib_coeff_back (d : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ d) (t0 : ℤ) (q : ℕ) (hq : 1 ≤ q)
    (j : ℕ) :
    ((q : ℝ) ^ d) * p.coeff j = ∑ i ∈ range (d + 1),
      (((q ^ (d - i) : ℕ) * (-t0) ^ (i - j) * (i.choose j : ℕ) : ℤ) : ℝ) *
        (p.comp (C (t0 : ℝ) + C (q : ℝ) * X)).coeff i := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  set R := p.comp (C (t0 : ℝ) + C (q : ℝ) * X) with hR
  have hRd : R.natDegree ≤ d := by
    refine natDegree_comp_le.trans ?_
    have : (C (t0 : ℝ) + C (q : ℝ) * X).natDegree ≤ 1 := by
      rw [add_comm]; exact natDegree_linear_le
    calc p.natDegree * _ ≤ d * 1 := Nat.mul_le_mul hp this
      _ = d := by ring
  have hback : R.comp (C (1 / (q : ℝ)) * (X - C (t0 : ℝ))) = p := by
    rw [hR, comp_assoc, ib_comp_inv _ _ hq0, comp_X]
  conv_lhs => rw [← hback]
  rw [comp_eq_sum_left, sum_over_range' _ (by simp) (d + 1) (by omega), finsetSum_coeff,
    mul_sum]
  refine sum_congr rfl (fun i hi => ?_)
  have hi' : i ≤ d := by have := mem_range.mp hi; omega
  rw [coeff_C_mul, mul_pow, ← C_pow, coeff_C_mul, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  have hqd : (q : ℝ) ^ d = (q : ℝ) ^ (d - i) * (q : ℝ) ^ i := by
    rw [← pow_add]; congr 1; omega
  rw [hqd]
  have hqi : (q : ℝ) ^ i * ((q : ℝ)⁻¹) ^ i = 1 := by rw [← mul_pow, mul_inv_cancel₀ hq0, one_pow]
  push_cast
  field_simp
  linear_combination (R.coeff i * (t0 : ℝ) ^ (i - j) * (i.choose j : ℝ) * (-1) ^ (i - j)) * hqi

lemma ib_affine_back (d : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ d) (t0 : ℤ) (q Q : ℕ) (hq : 1 ≤ q)
    (ε M N : ℝ) (hε : 0 ≤ ε) (hM : 0 < M) (hMN : M ≤ N) (ht0 : |(t0 : ℝ)| ≤ N)
    (hRb : ∀ i, 1 ≤ i → i ≤ d →
      dist1 (Q * (p.comp (C (t0 : ℝ) + C (q : ℝ) * X)).coeff i) ≤ ε / M ^ i) :
    ∀ j, 1 ≤ j → j ≤ d → dist1 (((Q * q ^ d : ℕ) : ℝ) * p.coeff j)
      ≤ (d + 1) * 2 ^ d * (q : ℝ) ^ d * ε * (N / M) ^ d / N ^ j := by
  intro j hj1 hjd
  set R := p.comp (C (t0 : ℝ) + C (q : ℝ) * X) with hR
  have hN : 0 < N := lt_of_lt_of_le hM hMN
  have hNM : 1 ≤ N / M := (one_le_div hM).mpr hMN
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have key : ((Q * q ^ d : ℕ) : ℝ) * p.coeff j = ∑ i ∈ range (d + 1),
      (((q ^ (d - i) : ℕ) * (-t0) ^ (i - j) * (i.choose j : ℕ) : ℤ) : ℝ) * (Q * R.coeff i) := by
    push_cast
    rw [mul_assoc, ib_coeff_back d p hp t0 q hq j, mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    push_cast; ring
  rw [key]
  refine (ib_dist1_sum_le _ _).trans ?_
  set B := 2 ^ d * (q : ℝ) ^ d * ε * (N / M) ^ d / N ^ j with hB
  have hterm : ∀ i ∈ range (d + 1),
      dist1 ((((q ^ (d - i) : ℕ) * (-t0) ^ (i - j) * (i.choose j : ℕ) : ℤ) : ℝ) * (Q * R.coeff i))
        ≤ B := by
    intro i hi
    have hi' : i ≤ d := by have := mem_range.mp hi; omega
    refine (ib_dist1_intmul _ _).trans ?_
    by_cases hij : j ≤ i
    · have hi1 : 1 ≤ i := le_trans hj1 hij
      have h1 := hRb i hi1 hi'
      have hcoef : |((((q ^ (d - i) : ℕ) * (-t0) ^ (i - j) * (i.choose j : ℕ) : ℤ) : ℝ))|
          ≤ (q : ℝ) ^ d * N ^ (i - j) * 2 ^ d := by
        push_cast
        rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg]
        have a1 : |(q : ℝ)| ^ (d - i) ≤ (q : ℝ) ^ d := by
          rw [abs_of_nonneg (by positivity)]
          exact pow_le_pow_right₀ hq1 (by omega)
        have a2 : |(t0 : ℝ)| ^ (i - j) ≤ N ^ (i - j) := pow_le_pow_left₀ (abs_nonneg _) ht0 _
        have a3 : |((i.choose j : ℕ) : ℝ)| ≤ 2 ^ d := by
          rw [abs_of_nonneg (by positivity)]
          have : i.choose j ≤ 2 ^ i := Nat.choose_le_two_pow i j
          have h2 : (2 : ℝ) ^ i ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hi'
          calc ((i.choose j : ℕ) : ℝ) ≤ ((2 ^ i : ℕ) : ℝ) := by exact_mod_cast this
            _ = 2 ^ i := by push_cast; ring
            _ ≤ 2 ^ d := h2
        have := mul_le_mul (mul_le_mul a1 a2 (by positivity) (by positivity)) a3
          (by positivity) (by positivity)
        exact this
      have hpowNM : N ^ (i - j) / M ^ i ≤ (N / M) ^ d / N ^ j := by
        have e1 : N ^ (i - j) / M ^ i = (N / M) ^ i / N ^ j := by
          rw [div_pow]
          have : N ^ i = N ^ (i - j) * N ^ j := by rw [← pow_add]; congr 1; omega
          rw [this]; field_simp
        rw [e1]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact pow_le_pow_right₀ hNM hi'
      calc |((((q ^ (d - i) : ℕ) * (-t0) ^ (i - j) * (i.choose j : ℕ) : ℤ) : ℝ))|
            * dist1 (Q * R.coeff i)
          ≤ ((q : ℝ) ^ d * N ^ (i - j) * 2 ^ d) * (ε / M ^ i) :=
            mul_le_mul hcoef h1 (wi_dist1_nonneg _) (by positivity)
        _ = 2 ^ d * (q : ℝ) ^ d * ε * (N ^ (i - j) / M ^ i) := by ring
        _ ≤ 2 ^ d * (q : ℝ) ^ d * ε * ((N / M) ^ d / N ^ j) :=
            mul_le_mul_of_nonneg_left hpowNM (by positivity)
        _ = B := by rw [hB]; ring
    · have : i.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [this]; simp only [Nat.cast_zero, mul_zero, Int.cast_zero, abs_zero, zero_mul]
      rw [hB]; positivity
  calc ∑ i ∈ range (d + 1), dist1 _ ≤ ∑ i ∈ range (d + 1), B := sum_le_sum hterm
    _ = (d + 1) * B := by simp
    _ = _ := by rw [hB]; ring

lemma ib_abs_back (d : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ d) (t0 : ℤ) (q Q : ℕ) (hq : 1 ≤ q)
    (ε M N : ℝ) (hε : 0 ≤ ε) (hM : 0 < M) (hMN : M ≤ N) (ht0 : |(t0 : ℝ)| ≤ N)
    (hRb : ∀ i, 1 ≤ i → i ≤ d →
      |(Q : ℝ) * (p.comp (C (t0 : ℝ) + C (q : ℝ) * X)).coeff i| ≤ ε / M ^ i) :
    ∀ j, 1 ≤ j → j ≤ d → |((Q * q ^ d : ℕ) : ℝ) * p.coeff j|
      ≤ (d + 1) * 2 ^ d * (q : ℝ) ^ d * ε * (N / M) ^ d / N ^ j := by
  intro j hj1 hjd
  set R := p.comp (C (t0 : ℝ) + C (q : ℝ) * X) with hR
  have hN : 0 < N := lt_of_lt_of_le hM hMN
  have hNM : 1 ≤ N / M := (one_le_div hM).mpr hMN
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have key : ((Q * q ^ d : ℕ) : ℝ) * p.coeff j = ∑ i ∈ range (d + 1),
      (((q ^ (d - i) : ℕ) * (-t0) ^ (i - j) * (i.choose j : ℕ) : ℤ) : ℝ) * (Q * R.coeff i) := by
    push_cast
    rw [mul_assoc, ib_coeff_back d p hp t0 q hq j, mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    push_cast; ring
  rw [key]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  set B := 2 ^ d * (q : ℝ) ^ d * ε * (N / M) ^ d / N ^ j with hB
  have hterm : ∀ i ∈ range (d + 1),
      |((((q ^ (d - i) : ℕ) * (-t0) ^ (i - j) * (i.choose j : ℕ) : ℤ) : ℝ) * (Q * R.coeff i))|
        ≤ B := by
    intro i hi
    have hi' : i ≤ d := by have := mem_range.mp hi; omega
    rw [abs_mul]
    by_cases hij : j ≤ i
    · have hi1 : 1 ≤ i := le_trans hj1 hij
      have h1 := hRb i hi1 hi'
      have hcoef : |((((q ^ (d - i) : ℕ) * (-t0) ^ (i - j) * (i.choose j : ℕ) : ℤ) : ℝ))|
          ≤ (q : ℝ) ^ d * N ^ (i - j) * 2 ^ d := by
        push_cast
        rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg]
        have a1 : |(q : ℝ)| ^ (d - i) ≤ (q : ℝ) ^ d := by
          rw [abs_of_nonneg (by positivity)]
          exact pow_le_pow_right₀ hq1 (by omega)
        have a2 : |(t0 : ℝ)| ^ (i - j) ≤ N ^ (i - j) := pow_le_pow_left₀ (abs_nonneg _) ht0 _
        have a3 : |((i.choose j : ℕ) : ℝ)| ≤ 2 ^ d := by
          rw [abs_of_nonneg (by positivity)]
          have : i.choose j ≤ 2 ^ i := Nat.choose_le_two_pow i j
          have h2 : (2 : ℝ) ^ i ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hi'
          calc ((i.choose j : ℕ) : ℝ) ≤ ((2 ^ i : ℕ) : ℝ) := by exact_mod_cast this
            _ = 2 ^ i := by push_cast; ring
            _ ≤ 2 ^ d := h2
        have := mul_le_mul (mul_le_mul a1 a2 (by positivity) (by positivity)) a3
          (by positivity) (by positivity)
        exact this
      have hpowNM : N ^ (i - j) / M ^ i ≤ (N / M) ^ d / N ^ j := by
        have e1 : N ^ (i - j) / M ^ i = (N / M) ^ i / N ^ j := by
          rw [div_pow]
          have : N ^ i = N ^ (i - j) * N ^ j := by rw [← pow_add]; congr 1; omega
          rw [this]; field_simp
        rw [e1]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact pow_le_pow_right₀ hNM hi'
      calc |((((q ^ (d - i) : ℕ) * (-t0) ^ (i - j) * (i.choose j : ℕ) : ℤ) : ℝ))|
            * |(Q : ℝ) * R.coeff i|
          ≤ ((q : ℝ) ^ d * N ^ (i - j) * 2 ^ d) * (ε / M ^ i) :=
            mul_le_mul hcoef h1 (abs_nonneg _) (by positivity)
        _ = 2 ^ d * (q : ℝ) ^ d * ε * (N ^ (i - j) / M ^ i) := by ring
        _ ≤ 2 ^ d * (q : ℝ) ^ d * ε * ((N / M) ^ d / N ^ j) :=
            mul_le_mul_of_nonneg_left hpowNM (by positivity)
        _ = B := by rw [hB]; ring
    · have : i.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [this]; simp only [Nat.cast_zero, mul_zero, Int.cast_zero, abs_zero, zero_mul]
      rw [hB]; positivity
  calc ∑ i ∈ range (d + 1), |_| ≤ ∑ i ∈ range (d + 1), B := sum_le_sum hterm
    _ = (d + 1) * B := by simp
    _ = _ := by rw [hB]; ring

/-! ### elementary estimates -/

lemma ib_pow_sub_pow_le (x y X : ℝ) (n : ℕ) (hy : 0 ≤ y) (hyx : y ≤ x) (hxX : x ≤ X) :
    x ^ n - y ^ n ≤ n * X ^ (n - 1) * (x - y) := by
  rw [← (Commute.all x y).geom_sum₂_mul n]
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  have : ∀ i ∈ range n, x ^ i * y ^ (n - 1 - i) ≤ X ^ (n - 1) := by
    intro i hi
    have hi' : i ≤ n - 1 := by have := mem_range.mp hi; omega
    have hx0 : 0 ≤ x := le_trans hy hyx
    calc x ^ i * y ^ (n - 1 - i) ≤ X ^ i * X ^ (n - 1 - i) :=
          mul_le_mul (pow_le_pow_left₀ hx0 hxX _) (pow_le_pow_left₀ hy (hyx.trans hxX) _)
            (pow_nonneg hy _) (pow_nonneg (hx0.trans hxX) _)
      _ = X ^ (n - 1) := by rw [← pow_add]; congr 1; omega
  calc ∑ i ∈ range n, x ^ i * y ^ (n - 1 - i) ≤ ∑ i ∈ range n, X ^ (n - 1) := sum_le_sum this
    _ = n * X ^ (n - 1) := by simp

lemma ib_sum_range_mul (f : ℕ → ℂ) (a b : ℕ) :
    ∑ t ∈ range (a * b), f t = ∑ k ∈ range a, ∑ w ∈ range b, f (b * k + w) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show (a + 1) * b = a * b + b by ring, sum_range_add, ih, sum_range_succ]
    congr 1
    refine sum_congr rfl (fun w _ => ?_)
    congr 1; ring

/-- pigeonhole onto one arithmetic-progression piece of length `M`, step `q`. -/
lemma ib_piece (f : ℕ → ℂ) (hf : ∀ t, ‖f t‖ ≤ 1) (N q M : ℕ) (T : ℝ) (hT1 : 1 ≤ T)
    (hq : 1 ≤ q) (hM : 1 ≤ M) (hqM : ((q * M : ℕ) : ℝ) ≤ N / (2 * T))
    (hS : (N : ℝ) / T ≤ ‖∑ t ∈ range N, f t‖) :
    ∃ t0 : ℕ, (∀ u, u < M → t0 + q * u < N) ∧
      (M : ℝ) / (2 * T) ≤ ‖∑ u ∈ range M, f (t0 + q * u)‖ := by
  set B := q * M with hB
  have hB1 : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hT : 0 < T := by linarith
  have hBN : B ≤ N := by
    have h1 : (N : ℝ) / (2 * T) ≤ N := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
    have : (B : ℝ) ≤ N := hqM.trans h1
    exact_mod_cast this
  set K0 := N / B with hK0
  have hK0pos : 1 ≤ K0 := (Nat.one_le_div_iff (by omega)).mpr hBN
  have hNsplit : N = K0 * B + N % B := by rw [hK0]; exact (Nat.div_add_mod' N B).symm
  have hrem : N % B < B := Nat.mod_lt _ (by omega)
  have htail : ‖∑ t ∈ range (N % B), f (K0 * B + t)‖ ≤ B := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ t ∈ range (N % B), ‖f (K0 * B + t)‖ ≤ ∑ t ∈ range (N % B), (1 : ℝ) :=
          sum_le_sum (fun t _ => hf _)
      _ = (N % B : ℕ) := by simp
      _ ≤ B := by exact_mod_cast hrem.le
  have hmain : (N : ℝ) / (2 * T) ≤ ‖∑ t ∈ range (K0 * B), f t‖ := by
    have hsplit : ∑ t ∈ range N, f t
        = ∑ t ∈ range (K0 * B), f t + ∑ t ∈ range (N % B), f (K0 * B + t) := by
      conv_lhs => rw [hNsplit]
      rw [sum_range_add]
    rw [hsplit] at hS
    have := norm_add_le (∑ t ∈ range (K0 * B), f t) (∑ t ∈ range (N % B), f (K0 * B + t))
    have h2 : (N : ℝ) / T = N / (2 * T) + N / (2 * T) := by field_simp; ring
    have hBr : (B : ℝ) ≤ N / (2 * T) := by rw [hB]; exact hqM
    linarith
  -- decompose
  have hdec : ∑ t ∈ range (K0 * B), f t
      = ∑ k ∈ range K0, ∑ s ∈ range q, ∑ u ∈ range M, f ((q * M * k + s) + q * u) := by
    rw [ib_sum_range_mul]
    refine sum_congr rfl (fun k _ => ?_)
    rw [hB, mul_comm q M, ib_sum_range_mul, sum_comm]
    refine sum_congr rfl (fun s _ => sum_congr rfl (fun u _ => ?_))
    congr 1; ring
  by_contra hcon
  push Not at hcon
  have hall : ∀ k ∈ range K0, ∀ s ∈ range q,
      ‖∑ u ∈ range M, f ((q * M * k + s) + q * u)‖ < M / (2 * T) := by
    intro k hk s hs
    apply hcon
    intro u hu
    have hk' := mem_range.mp hk
    have hs' := mem_range.mp hs
    have : q * M * k + s + q * u < q * M * (k + 1) := by nlinarith
    have h2 : q * M * (k + 1) ≤ q * M * K0 := Nat.mul_le_mul_left _ hk'
    have h3 : q * M * K0 ≤ N := by
      rw [hK0, ← hB, mul_comm]; exact Nat.div_mul_le_self N B
    omega
  have hlt : ‖∑ t ∈ range (K0 * B), f t‖ < (K0 * q : ℕ) * (M / (2 * T)) := by
    rw [hdec]
    calc ‖∑ k ∈ range K0, ∑ s ∈ range q, ∑ u ∈ range M, f ((q * M * k + s) + q * u)‖
        ≤ ∑ k ∈ range K0, ∑ s ∈ range q, ‖∑ u ∈ range M, f ((q * M * k + s) + q * u)‖ := by
          refine (norm_sum_le _ _).trans (sum_le_sum (fun k _ => norm_sum_le _ _))
      _ < ∑ k ∈ range K0, ∑ s ∈ range q, (M / (2 * T) : ℝ) := by
          apply sum_lt_sum_of_nonempty ⟨0, by simp; omega⟩
          intro k hk
          apply sum_lt_sum_of_nonempty ⟨0, by simp; omega⟩
          intro s hs
          exact hall k hk s hs
      _ = (K0 * q : ℕ) * (M / (2 * T)) := by simp; ring
  have hKq : ((K0 * q : ℕ) : ℝ) * M ≤ N := by
    have h' : K0 * q * M ≤ N := by
      rw [mul_assoc, ← hB, hK0]; exact Nat.div_mul_le_self N B
    exact_mod_cast h'
  have : ((K0 * q : ℕ) : ℝ) * (M / (2 * T)) ≤ N / (2 * T) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hKq (by positivity)
  linarith

/-- removing the top term on a progression piece of step `q`, when `q c_n` is near an integer. -/
lemma ib_remove_top (n : ℕ) (p : ℝ[X]) (q : ℕ) (hq : 1 ≤ q) (θ0 : ℝ)
    (hθ : dist1 (q * p.coeff n) ≤ θ0) (t0 M N : ℕ) (hrange : ∀ u, u < M → t0 + q * u < N) :
    ‖∑ u ∈ range M, Spec.e (p.eval ((t0 + q * u : ℕ) : ℝ))‖ ≤
      ‖∑ u ∈ range M, Spec.e ((p - C (p.coeff n) * X ^ n).eval ((t0 + q * u : ℕ) : ℝ))‖
        + M * (2 * Real.pi * (θ0 * (n * (N : ℝ) ^ (n - 1) * M))) := by
  set c := p.coeff n with hc
  set m : ℤ := round ((q : ℝ) * c) with hm
  set θ : ℝ := (q : ℝ) * c - m with hθdef
  have hθabs : |θ| ≤ θ0 := hθ
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  -- the integer `S u`
  set S : ℕ → ℤ := fun u => ∑ i ∈ range n, ((t0 + q * u : ℕ) : ℤ) ^ i * (t0 : ℤ) ^ (n - 1 - i)
    with hS
  have hSid : ∀ u : ℕ, (((t0 + q * u : ℕ) : ℝ)) ^ n = (t0 : ℝ) ^ n + q * u * (S u : ℝ) := by
    intro u
    have h := (Commute.all ((t0 + q * u : ℕ) : ℤ) (t0 : ℤ)).geom_sum₂_mul n
    have h' : ((t0 + q * u : ℕ) : ℤ) ^ n = (t0 : ℤ) ^ n + q * u * S u := by
      rw [← sub_eq_iff_eq_add', ← h, hS]; push_cast; ring
    have := congrArg (fun z : ℤ => (z : ℝ)) h'
    push_cast at this ⊢
    exact this
  set φ : ℕ → ℝ := fun u => θ * (u * (S u : ℝ)) with hφ
  have hfac : ∀ u : ℕ, Spec.e (p.eval ((t0 + q * u : ℕ) : ℝ)) =
      Spec.e (c * (t0 : ℝ) ^ n) *
        (Spec.e (φ u) * Spec.e ((p - C c * X ^ n).eval ((t0 + q * u : ℕ) : ℝ))) := by
    intro u
    have hev : p.eval ((t0 + q * u : ℕ) : ℝ) = c * (t0 : ℝ) ^ n + φ u
        + (p - C c * X ^ n).eval ((t0 + q * u : ℕ) : ℝ) + ((m * u * S u : ℤ) : ℝ) := by
      rw [eval_sub, eval_mul, eval_C, eval_pow, eval_X, hSid u, hφ, hθdef]
      push_cast
      have : (q : ℝ) * c * u * (S u : ℝ) = c * (q * u * (S u : ℝ)) := by ring
      ring
    rw [hev, wi_e_add, ib_e_int, mul_one, wi_e_add, wi_e_add]
    ring
  have hφb : ∀ u ∈ range M, |φ u| ≤ θ0 * (n * (N : ℝ) ^ (n - 1) * M) := by
    intro u hu
    have hu' := mem_range.mp hu
    have hlt := hrange u hu'
    have hx : ((t0 + q * u : ℕ) : ℝ) ≤ N := by exact_mod_cast hlt.le
    have hy : (t0 : ℝ) ≤ ((t0 + q * u : ℕ) : ℝ) := by exact_mod_cast (by omega : t0 ≤ t0 + q * u)
    have hpow := ib_pow_sub_pow_le (((t0 + q * u : ℕ) : ℝ)) t0 N n (by positivity) hy hx
    rw [hSid u] at hpow
    have hdiff : ((t0 + q * u : ℕ) : ℝ) - t0 = q * u := by push_cast; ring
    rw [hdiff] at hpow
    -- q*u*S ≤ n N^(n-1) q u, so u*S ≤ n N^(n-1) u
    have hqpos : (0 : ℝ) < q := by positivity
    have hS1 : (u : ℝ) * (S u : ℝ) ≤ n * (N : ℝ) ^ (n - 1) * u := by
      have : (q : ℝ) * ((u : ℝ) * (S u : ℝ)) ≤ (q : ℝ) * (n * (N : ℝ) ^ (n - 1) * u) := by
        nlinarith
      exact le_of_mul_le_mul_left this hqpos
    have hS0 : 0 ≤ (u : ℝ) * (S u : ℝ) := by
      have h0 : (0 : ℝ) ≤ (q : ℝ) * u * (S u : ℝ) := by
        have : (t0 : ℝ) ^ n ≤ ((t0 + q * u : ℕ) : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hy n
        rw [hSid u] at this; linarith
      have : (q : ℝ) * ((u : ℝ) * (S u : ℝ)) ≥ 0 := by nlinarith
      exact nonneg_of_mul_nonneg_right (by linarith) hqpos
    have huM : (u : ℝ) ≤ M := by exact_mod_cast hu'.le
    rw [hφ]
    simp only
    rw [abs_mul, abs_of_nonneg hS0]
    have h2 : (u : ℝ) * (S u : ℝ) ≤ n * (N : ℝ) ^ (n - 1) * M :=
      hS1.trans (mul_le_mul_of_nonneg_left huM (by positivity))
    exact mul_le_mul hθabs h2 hS0 ((abs_nonneg θ).trans hθabs)
  simp_rw [hfac]
  rw [← mul_sum, norm_mul, norm_e_eq_one, one_mul]
  set g : ℕ → ℂ := fun u => Spec.e ((p - C c * X ^ n).eval ((t0 + q * u : ℕ) : ℝ)) with hg
  have hsplit : ∑ u ∈ range M, Spec.e (φ u) * g u
      = ∑ u ∈ range M, g u + ∑ u ∈ range M, (Spec.e (φ u) - 1) * g u := by
    rw [← sum_add_distrib]; refine sum_congr rfl (fun u _ => by ring)
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ u ∈ range M, ‖(Spec.e (φ u) - 1) * g u‖
      ≤ ∑ u ∈ range M, (2 * Real.pi * (θ0 * (n * (N : ℝ) ^ (n - 1) * M))) := by
        refine sum_le_sum (fun u hu => ?_)
        rw [norm_mul, hg]
        simp only
        rw [norm_e_eq_one, mul_one]
        exact (ib_norm_e_sub_one _).trans
          (mul_le_mul_of_nonneg_left (hφb u hu) (by positivity))
    _ = M * (2 * Real.pi * (θ0 * (n * (N : ℝ) ^ (n - 1) * M))) := by simp

lemma ib_trunc_coeff (h : ℕ) (p : ℝ[X]) (j : ℕ) (hj : j ≤ h) :
    (p - C (p.coeff (h + 1)) * X ^ (h + 1)).coeff j = p.coeff j := by
  rw [coeff_sub, coeff_C_mul_X_pow, if_neg (by omega), sub_zero]

lemma ib_trunc_deg (h : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ h + 1) :
    (p - C (p.coeff (h + 1)) * X ^ (h + 1)).natDegree ≤ h := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  have hk' : h < k := by exact_mod_cast hk
  rw [coeff_sub, coeff_C_mul_X_pow]
  by_cases hkh : k = h + 1
  · subst hkh; simp
  · rw [if_neg hkh, coeff_eq_zero_of_natDegree_lt (by omega)]; simp

lemma ib_comp_deg (d : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ d) (t0 q : ℝ) :
    (p.comp (C t0 + C q * X)).natDegree ≤ d := by
  refine natDegree_comp_le.trans ?_
  have : (C t0 + C q * X).natDegree ≤ 1 := by rw [add_comm]; exact natDegree_linear_le
  calc p.natDegree * _ ≤ d * 1 := Nat.mul_le_mul hp this
    _ = d := by ring

lemma ib_pow_mono (Z : ℝ) (hZ : 1 ≤ Z) {i K : ℕ} (h : i ≤ K) : Z ^ i ≤ Z ^ K :=
  pow_le_pow_right₀ hZ h

/-! ### one variable, all coefficients, sums over `range N` -/

/-- Internal form: all coefficients of degree `1..h`, one common multiplier. -/
def AllP (h : ℕ) : Prop :=
  ∃ D : ℝ, ∃ K : ℕ, 1 ≤ D ∧ ∀ (N : ℕ) (T : ℝ) (p : ℝ[X]), p.natDegree ≤ h → 2 ≤ T →
    (D * T) ^ K ≤ N → (N : ℝ) / T ≤ ‖∑ t ∈ range N, Spec.e (p.eval (t : ℝ))‖ →
    ∃ Q : ℕ, 1 ≤ Q ∧ (Q : ℝ) ≤ (D * T) ^ K ∧
      ∀ j, 1 ≤ j → j ≤ h → dist1 (Q * p.coeff j) ≤ (D * T) ^ K / (N : ℝ) ^ j

lemma allp_zero : AllP 0 := by
  refine ⟨1, 0, le_refl _, ?_⟩
  intro N T p _ _ _ _
  exact ⟨1, le_refl _, by simp, fun j hj1 hj0 => by omega⟩

set_option maxHeartbeats 2000000 in
lemma allp_succ (h : ℕ) (IH : AllP h) : AllP (h + 1) := by
  obtain ⟨C1, K1, hC1, hW⟩ := wip_all (h + 1) (by omega)
  obtain ⟨D2, K2, hD2, hI⟩ := IH
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = K1 + 1 := ⟨_, rfl⟩
  set D : ℝ := 256 * (h + 2) * C1 * D2 with hD
  refine ⟨D, (a + K2 + 2) * (2 * h + 4), ?_, ?_⟩
  · rw [hD]
    have : (1 : ℝ) ≤ 256 * (h + 2) := by
      have : (0 : ℝ) ≤ h := Nat.cast_nonneg h
      nlinarith
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ 256 * (h + 2) * C1 * D2 := by
        apply mul_le_mul (mul_le_mul this hC1 (by norm_num) (by positivity)) hD2
          (by norm_num) (by positivity)
  intro N T p hp hT hN hS
  set K := (a + K2 + 2) * (2 * h + 4) with hK
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = D * T := ⟨_, rfl⟩
  rw [← hZ] at hN ⊢
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  -- basic facts about Z
  have hZge : 256 * (h + 2) * T ≤ Z := by
    rw [hZ, hD]
    have h1 : (1 : ℝ) ≤ C1 * D2 := by nlinarith
    have : 256 * (h + 2) * T * 1 ≤ 256 * (h + 2) * T * (C1 * D2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  have hZ2 : 2 ≤ Z := by nlinarith
  have hZ1 : 1 ≤ Z := by linarith
  have hZ0 : 0 < Z := by linarith
  have hZ2T : 2 * T ≤ Z := by nlinarith
  have hC1Z : C1 ≤ Z := by
    rw [hZ, hD]
    have h1 : (1 : ℝ) ≤ 256 * (h + 2) * D2 * T := by
      have : (1 : ℝ) ≤ 256 * (h + 2) := by nlinarith
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ 256 * (h + 2) * D2 * T := mul_le_mul (mul_le_mul this hD2 (by norm_num)
            (by positivity)) hT1 (by norm_num) (by positivity)
    nlinarith
  have hD2Z : D2 * (4 * T) ≤ Z := by
    rw [hZ, hD]
    have h1 : (4 : ℝ) ≤ 256 * (h + 2) * C1 := by nlinarith
    nlinarith
  have hE : C1 * T ^ K1 ≤ Z ^ a := by
    rw [ha, pow_succ]
    have : T ^ K1 ≤ Z ^ K1 := pow_le_pow_left₀ hT0.le (by nlinarith) _
    calc C1 * T ^ K1 ≤ Z * Z ^ K1 := mul_le_mul hC1Z this (by positivity) hZ0.le
      _ = Z ^ K1 * Z := by ring
  have hZK : Z ^ K ≤ N := hN
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hZK
  -- Step 1: top coefficient
  have hKa : a ≤ K := by rw [hK]; nlinarith
  obtain ⟨q, hq1, hqE, hqd⟩ := hW N T p hp hT
    (hE.trans ((ib_pow_mono Z hZ1 hKa).trans hZK)) hS
  have hqZ : (q : ℝ) ≤ Z ^ a := hqE.trans hE
  -- Step 2: block length
  set W := Z ^ (a + 1) with hWdef
  have hW0 : 0 < W := by positivity
  set M := ⌊(N : ℝ) / W⌋₊ with hMdef
  have hMle : (M : ℝ) ≤ N / W := Nat.floor_le (by positivity)
  have hMgt : (N : ℝ) / W < M + 1 := Nat.lt_floor_add_one _
  have hNW : 2 * Z ^ K2 ≤ (N : ℝ) / W := by
    rw [le_div_iff₀ hW0, hWdef]
    have h1 : Z ^ (a + 2 + K2) ≤ Z ^ K := ib_pow_mono Z hZ1 (by rw [hK]; nlinarith)
    have h2 : 2 * Z ^ K2 * Z ^ (a + 1) ≤ Z ^ (a + 2 + K2) := by
      have hP : 0 < Z ^ K2 * Z ^ (a + 1) := by positivity
      calc 2 * Z ^ K2 * Z ^ (a + 1) = (Z ^ K2 * Z ^ (a + 1)) * 2 := by ring
        _ ≤ (Z ^ K2 * Z ^ (a + 1)) * Z := mul_le_mul_of_nonneg_left hZ2 hP.le
        _ = Z ^ (a + 2 + K2) := by
          rw [← pow_add, ← pow_succ]; congr 1; omega
    linarith
  have hZK2 : (1 : ℝ) ≤ Z ^ K2 := one_le_pow₀ hZ1
  have hMhalf : (N : ℝ) / (2 * W) ≤ M := by
    have : (N : ℝ) / (2 * W) = (N / W) / 2 := by field_simp
    rw [this]; linarith
  have hMbig : Z ^ K2 ≤ (M : ℝ) := by
    have : (N : ℝ) / (2 * W) = (N / W) / 2 := by field_simp
    linarith
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ M := hZK2.trans hMbig
    exact_mod_cast this
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  -- Step 3: one piece
  have hqM : ((q * M : ℕ) : ℝ) ≤ N / (2 * T) := by
    push_cast
    have h1 : (q : ℝ) * M ≤ Z ^ a * (N / W) :=
      mul_le_mul hqZ hMle (by positivity) (by positivity)
    have h2 : Z ^ a * (N / W) = N / Z := by
      rw [hWdef, pow_succ]; field_simp
    have h3 : (N : ℝ) / Z ≤ N / (2 * T) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hZ2T
    linarith
  obtain ⟨t0, hrange, hpiece⟩ := ib_piece (fun t => Spec.e (p.eval (t : ℝ)))
    (fun t => (norm_e_eq_one _).le) N q M T hT1 hq1 hM1 hqM hS
  -- Step 4: remove the top term
  set pt := p - C (p.coeff (h + 1)) * X ^ (h + 1) with hpt
  have hrem := ib_remove_top (h + 1) p q hq1 (C1 * T ^ K1 / (N : ℝ) ^ (h + 1)) hqd t0 M N
    hrange
  have herr : (M : ℝ) * (2 * Real.pi * (C1 * T ^ K1 / (N : ℝ) ^ (h + 1)
      * (((h + 1 : ℕ) : ℝ) * (N : ℝ) ^ (h + 1 - 1) * M))) ≤ M / (4 * T) := by
    have e1 : C1 * T ^ K1 / (N : ℝ) ^ (h + 1) * (((h + 1 : ℕ) : ℝ) * (N : ℝ) ^ (h + 1 - 1) * M)
        = (h + 1) * (C1 * T ^ K1) * M / N := by
      rw [show h + 1 - 1 = h by omega, pow_succ]; push_cast; field_simp
    rw [e1]
    have e2 : (h + 1) * (C1 * T ^ K1) * M / N ≤ (h + 1) / Z := by
      rw [div_le_div_iff₀ hNpos hZ0]
      have : (C1 * T ^ K1) * M * Z ≤ N := by
        have hMW : (M : ℝ) * W ≤ N := by rwa [le_div_iff₀ hW0] at hMle
        calc (C1 * T ^ K1) * M * Z ≤ Z ^ a * M * Z := by
              gcongr
          _ = M * W := by rw [hWdef, pow_succ]; ring
          _ ≤ N := hMW
      nlinarith
    have e3 : 2 * Real.pi * ((h + 1) / Z) ≤ 1 / (4 * T) := by
      rw [mul_div_assoc', div_le_div_iff₀ hZ0 (by positivity)]
      nlinarith [Real.pi_lt_four, Real.pi_pos]
    have e4 : 2 * Real.pi * ((h + 1) * (C1 * T ^ K1) * M / N) ≤ 1 / (4 * T) :=
      (mul_le_mul_of_nonneg_left e2 (by positivity)).trans e3
    calc (M : ℝ) * (2 * Real.pi * ((h + 1) * (C1 * T ^ K1) * M / N))
        ≤ M * (1 / (4 * T)) := mul_le_mul_of_nonneg_left e4 (by positivity)
      _ = M / (4 * T) := by ring
  have hpiece2 : (M : ℝ) / (4 * T) ≤
      ‖∑ u ∈ range M, Spec.e (pt.eval ((t0 + q * u : ℕ) : ℝ))‖ := by
    have : (M : ℝ) / (2 * T) = M / (4 * T) + M / (4 * T) := by field_simp; ring
    linarith
  -- Step 5: induction hypothesis on the composed polynomial
  set R := pt.comp (C (((t0 : ℤ)) : ℝ) + C (q : ℝ) * X) with hR
  have hptdeg : pt.natDegree ≤ h := ib_trunc_deg h p hp
  have hRdeg : R.natDegree ≤ h := ib_comp_deg h pt hptdeg _ _
  have hReval : ∀ u : ℕ, R.eval (u : ℝ) = pt.eval ((t0 + q * u : ℕ) : ℝ) := by
    intro u; rw [hR, eval_comp]; simp
  have hS2 : (M : ℝ) / (4 * T) ≤ ‖∑ u ∈ range M, Spec.e (R.eval (u : ℝ))‖ := by
    simp_rw [hReval]; exact hpiece2
  have hD2M : (D2 * (4 * T)) ^ K2 ≤ (M : ℝ) :=
    (pow_le_pow_left₀ (by positivity) hD2Z _).trans hMbig
  obtain ⟨Q', hQ'1, hQ'b, hQ'd⟩ := hI M (4 * T) R hRdeg (by linarith) hD2M hS2
  have hQ'Z : (Q' : ℝ) ≤ Z ^ K2 := hQ'b.trans (pow_le_pow_left₀ (by positivity) hD2Z _)
  -- Step 6: back to the original variable
  have ht0N : |((t0 : ℤ) : ℝ)| ≤ (N : ℝ) := by
    have := hrange 0 (by omega)
    simp only [mul_zero, add_zero] at this
    rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
    exact_mod_cast this.le
  have hMN : (M : ℝ) ≤ N := by
    have : (N : ℝ) / W ≤ N := div_le_self (by positivity) (by
      rw [hWdef]; exact one_le_pow₀ hZ1)
    linarith
  have hback := ib_affine_back h pt hptdeg (t0 : ℤ) q Q' hq1 (Z ^ K2) M N (by positivity)
    hMpos hMN ht0N (fun i hi1 hih => (hQ'd i hi1 hih).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hD2Z _) (by positivity)))
  -- Step 7: assemble
  refine ⟨Q' * q ^ (h + 1), ?_, ?_, ?_⟩
  · exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  · push_cast
    calc (Q' : ℝ) * (q : ℝ) ^ (h + 1) ≤ Z ^ K2 * (Z ^ a) ^ (h + 1) :=
          mul_le_mul hQ'Z (pow_le_pow_left₀ (by positivity) hqZ _) (by positivity)
            (by positivity)
      _ = Z ^ (K2 + a * (h + 1)) := by rw [← pow_mul, ← pow_add]
      _ ≤ Z ^ K := ib_pow_mono Z hZ1 (by rw [hK]; nlinarith)
  · intro j hj1 hjh
    have hNM : (N : ℝ) / M ≤ 2 * W := by
      rw [div_le_iff₀ hMpos]
      have := hMhalf
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    rcases Nat.lt_or_ge j (h + 1) with hjlt | hjeq
    · -- lower coefficients
      have hjh' : j ≤ h := by omega
      have hb := hback j hj1 hjh'
      rw [ib_trunc_coeff h p j hjh'] at hb
      have hsplit : ((Q' * q ^ (h + 1) : ℕ) : ℝ) * p.coeff j
          = (q : ℝ) * (((Q' * q ^ h : ℕ) : ℝ) * p.coeff j) := by push_cast; ring
      rw [hsplit]
      refine (ib_dist1_natmul _ _).trans ?_
      have h4 : ((h : ℝ) + 1) * 2 ^ h * 2 ^ h ≤ Z ^ (h + 1) := by
        have hb4 : (4 : ℝ) * (h + 1) ≤ Z := by nlinarith
        have h1 : ((h : ℝ) + 1) * 2 ^ h * 2 ^ h = (h + 1) * 4 ^ h := by
          rw [mul_assoc, ← mul_pow]; norm_num
        rw [h1]
        calc ((h : ℝ) + 1) * 4 ^ h ≤ (h + 1) ^ (h + 1) * 4 ^ (h + 1) := by
              apply mul_le_mul _ (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
                (by positivity)
              calc ((h : ℝ) + 1) = (h + 1) ^ 1 := (pow_one _).symm
                _ ≤ (h + 1) ^ (h + 1) := pow_le_pow_right₀ (by linarith) (by omega)
          _ = (4 * (h + 1)) ^ (h + 1) := by rw [mul_pow]; ring
          _ ≤ Z ^ (h + 1) := pow_le_pow_left₀ (by positivity) hb4 _
      calc (q : ℝ) * dist1 (((Q' * q ^ h : ℕ) : ℝ) * p.coeff j)
          ≤ Z ^ a * ((h + 1) * 2 ^ h * (q : ℝ) ^ h * Z ^ K2 * ((N : ℝ) / M) ^ h / (N : ℝ) ^ j) :=
            mul_le_mul hqZ hb (wi_dist1_nonneg _) (by positivity)
        _ ≤ Z ^ a * ((h + 1) * 2 ^ h * (Z ^ a) ^ h * Z ^ K2 * (2 * W) ^ h / (N : ℝ) ^ j) := by
            gcongr
        _ = (((h : ℝ) + 1) * 2 ^ h * 2 ^ h) * (Z ^ a * (Z ^ a) ^ h * Z ^ K2 * (Z ^ (a + 1)) ^ h)
              / (N : ℝ) ^ j := by
            rw [hWdef]; ring
        _ = (((h : ℝ) + 1) * 2 ^ h * 2 ^ h) * Z ^ (a + a * h + K2 + (a + 1) * h)
              / (N : ℝ) ^ j := by
            rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
        _ ≤ Z ^ (h + 1) * Z ^ (a + a * h + K2 + (a + 1) * h) / (N : ℝ) ^ j := by
            gcongr
        _ = Z ^ ((h + 1) + (a + a * h + K2 + (a + 1) * h)) / (N : ℝ) ^ j := by rw [← pow_add]
        _ ≤ Z ^ K / (N : ℝ) ^ j :=
            div_le_div_of_nonneg_right (ib_pow_mono Z hZ1 (by rw [hK]; nlinarith))
              (by positivity)
    · -- top coefficient
      have hj : j = h + 1 := by omega
      subst hj
      have hsplit : ((Q' * q ^ (h + 1) : ℕ) : ℝ) * p.coeff (h + 1)
          = ((Q' * q ^ h : ℕ) : ℝ) * ((q : ℝ) * p.coeff (h + 1)) := by push_cast; ring
      rw [hsplit]
      refine (ib_dist1_natmul _ _).trans ?_
      calc ((Q' * q ^ h : ℕ) : ℝ) * dist1 ((q : ℝ) * p.coeff (h + 1))
          ≤ (Z ^ K2 * (Z ^ a) ^ h) * (Z ^ a / (N : ℝ) ^ (h + 1)) := by
            push_cast
            apply mul_le_mul _ (hqd.trans (div_le_div_of_nonneg_right hE (by positivity)))
              (wi_dist1_nonneg _) (by positivity)
            exact mul_le_mul hQ'Z (pow_le_pow_left₀ (by positivity) hqZ _) (by positivity)
              (by positivity)
        _ = Z ^ (K2 + a * h + a) / (N : ℝ) ^ (h + 1) := by
            rw [← pow_mul, pow_add, pow_add]; ring
        _ ≤ Z ^ K / (N : ℝ) ^ (h + 1) :=
            div_le_div_of_nonneg_right (ib_pow_mono Z hZ1 (by rw [hK]; nlinarith))
              (by positivity)

lemma allp_all (h : ℕ) : AllP h := by
  induction h with
  | zero => exact allp_zero
  | succ n ih => exact allp_succ n ih

lemma ib_poly_coeff (h : ℕ) (c : ℕ → ℝ) (j : ℕ) (hj : j ≤ h) :
    (∑ i ∈ range (h + 1), C (c i) * X ^ i : ℝ[X]).coeff j = c j := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  simp [mem_range]; omega

lemma ib_poly_deg (h : ℕ) (c : ℕ → ℝ) :
    (∑ i ∈ range (h + 1), C (c i) * X ^ i : ℝ[X]).natDegree ≤ h := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.mp hi; omega)

lemma ib_poly_eval (h : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    (∑ i ∈ range (h + 1), C (c i) * X ^ i : ℝ[X]).eval x = ∑ i ∈ range (h + 1), c i * x ^ i := by
  simp [eval_finsetSum]

/-- One variable, all coefficients, on a shifted interval `[a, a + L)` with `|a| ≤ A L`:
the case `r = 1` of `inverse_box`. -/
theorem inverse_one_all (h : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ (L : ℕ) (a : ℤ) (T : ℝ) (c : ℕ → ℝ),
      2 ≤ T → C * T ^ K ≤ L → |(a : ℝ)| ≤ A * L →
      (L : ℝ) / T ≤
        ‖∑ x ∈ Finset.Ico a (a + L), Spec.e (∑ i ∈ Finset.range (h + 1), c i * (x : ℝ) ^ i)‖ →
      ∀ j, 1 ≤ j → j ≤ h →
        ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ C * T ^ K ∧ dist1 (q * c j) ≤ C * T ^ K / (L : ℝ) ^ j := by
  obtain ⟨D, K0, hD, hAll⟩ := allp_all h
  set C0 : ℝ := (h + 1) * 2 ^ h * (A + 1) ^ h * D ^ K0 with hC0
  have hC0pos : 1 ≤ C0 := by
    rw [hC0]
    have h1 : (1 : ℝ) ≤ (h + 1) := by have : (0:ℝ) ≤ h := Nat.cast_nonneg h; linarith
    have h2 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (A + 1) ^ h := one_le_pow₀ (by linarith)
    have h4 : (1 : ℝ) ≤ D ^ K0 := one_le_pow₀ hD
    calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  refine ⟨C0, ((K0 + 1 : ℕ) : ℝ), by linarith, by positivity, ?_⟩
  intro L a T c hT hL haL hS j hj1 hjh
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hK : T ^ ((K0 + 1 : ℕ) : ℝ) = T ^ (K0 + 1) := Real.rpow_natCast T (K0 + 1)
  rw [hK] at hL ⊢
  have hDT : (D * T) ^ K0 ≤ C0 * T ^ (K0 + 1) := by
    rw [mul_pow]
    have e1 : D ^ K0 ≤ C0 := by
      rw [hC0]
      have h1 : (1 : ℝ) ≤ (h + 1) * 2 ^ h * (A + 1) ^ h := by
        have h1 : (1 : ℝ) ≤ (h + 1) := by have : (0:ℝ) ≤ h := Nat.cast_nonneg h; linarith
        have h2 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
        have h3 : (1 : ℝ) ≤ (A + 1) ^ h := one_le_pow₀ (by linarith)
        calc (1 : ℝ) = 1 * 1 * 1 := by ring
          _ ≤ _ := by gcongr
      have : 0 ≤ D ^ K0 := by positivity
      nlinarith
    exact mul_le_mul e1 (pow_le_pow_right₀ hT1 (by omega)) (by positivity) (by linarith)
  set p : ℝ[X] := ∑ i ∈ range (h + 1), C (c i) * X ^ i with hp
  set R := p.comp (C ((a : ℤ) : ℝ) + C ((1 : ℕ) : ℝ) * X) with hR
  have hRdeg : R.natDegree ≤ h := ib_comp_deg h p (ib_poly_deg h c) _ _
  have hsum : ∑ x ∈ Finset.Ico a (a + L), Spec.e (∑ i ∈ Finset.range (h + 1), c i * (x : ℝ) ^ i)
      = ∑ t ∈ range L, Spec.e (R.eval (t : ℝ)) := by
    rw [wi_sum_Ico_int a L (fun x : ℤ => Spec.e (∑ i ∈ Finset.range (h + 1), c i * (x : ℝ) ^ i))]
    refine sum_congr rfl (fun t _ => ?_)
    rw [hR, eval_comp, hp, ib_poly_eval]
    simp
  rw [hsum] at hS
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL
  obtain ⟨Q, hQ1, hQb, hQd⟩ := hAll L T R hRdeg hT (hDT.trans hL) hS
  have hback := ib_affine_back h p (ib_poly_deg h c) a 1 Q (le_refl _) ((D * T) ^ K0) L
    ((A + 1) * L) (by positivity) hLpos (by nlinarith) (by nlinarith)
    (fun i hi1 hih => hQd i hi1 hih) j hj1 hjh
  rw [ib_poly_coeff h c j hjh] at hback
  refine ⟨Q, hQ1, hQb.trans hDT, ?_⟩
  have e1 : ((Q * 1 ^ h : ℕ) : ℝ) = Q := by simp
  rw [e1] at hback
  refine hback.trans ?_
  have hAj : (1 : ℝ) ≤ (A + 1) ^ j := one_le_pow₀ (by linarith)
  have e2 : ((h : ℝ) + 1) * 2 ^ h * ((1 : ℕ) : ℝ) ^ h * (D * T) ^ K0 * ((A + 1) * L / L) ^ h
      / ((A + 1) * L) ^ j
      = ((h + 1) * 2 ^ h * (A + 1) ^ h * D ^ K0) * T ^ K0 / ((A + 1) ^ j * (L : ℝ) ^ j) := by
    rw [mul_div_assoc ((A + 1)), div_self hLpos.ne', mul_one, mul_pow, mul_pow]; push_cast; ring
  rw [e2, ← hC0]
  calc C0 * T ^ K0 / ((A + 1) ^ j * (L : ℝ) ^ j) ≤ C0 * T ^ K0 / (1 * (L : ℝ) ^ j) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hAj (by positivity)
    _ ≤ C0 * T ^ (K0 + 1) / (L : ℝ) ^ j := by
        rw [one_mul]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT1 (by omega)) (by linarith)

/-! ### hits imply a large exponential sum -/

lemma ib_re_e (x : ℝ) : (Spec.e x).re = Real.cos (2 * Real.pi * x) := by
  have : Spec.e x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    unfold Spec.e; congr 1; push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]

lemma ib_cos_ge_half (t : ℝ) (ht : |t| ≤ 1 / 6) : 1 / 2 ≤ Real.cos (2 * Real.pi * t) := by
  rw [← Real.cos_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
  rw [← Real.cos_pi_div_three]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
  · linarith [Real.pi_pos]
  · have := Real.pi_pos; nlinarith [abs_nonneg t]

lemma ib_re_sum_ge (γ : ℝ) (K0 : ℕ) (hK0 : 1 ≤ K0) (hγ : dist1 γ ≤ 1 / (6 * K0)) :
    (K0 : ℝ) / 2 ≤ ‖∑ k ∈ range K0, Spec.e ((k : ℝ) * γ)‖ := by
  have hK0r : (0 : ℝ) < K0 := by exact_mod_cast hK0
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.re_sum]
  have : ∀ k ∈ range K0, (1 : ℝ) / 2 ≤ (Spec.e ((k : ℝ) * γ)).re := by
    intro k hk
    have hk' : (k : ℝ) ≤ K0 := by exact_mod_cast (mem_range.mp hk).le
    have he : Spec.e ((k : ℝ) * γ) = Spec.e ((k : ℝ) * (γ - round γ)) := by
      have : (k : ℝ) * γ = (k : ℝ) * (γ - round γ) + ((k * round γ : ℤ) : ℝ) := by push_cast; ring
      rw [this, wi_e_add, ib_e_int, mul_one]
    rw [he, ib_re_e]
    apply ib_cos_ge_half
    rw [abs_mul, Nat.abs_cast]
    have h1 : |γ - round γ| ≤ 1 / (6 * K0) := hγ
    calc (k : ℝ) * |γ - round γ| ≤ K0 * (1 / (6 * K0)) :=
          mul_le_mul hk' h1 (abs_nonneg _) hK0r.le
      _ = 1 / 6 := by field_simp
  calc (K0 : ℝ) / 2 = ∑ k ∈ range K0, (1 : ℝ) / 2 := by simp; ring
    _ ≤ _ := sum_le_sum this

lemma ib_conj_sum (γ : ℝ) (K0 : ℕ) :
    (starRingEnd ℂ) (∑ k ∈ range K0, Spec.e ((k : ℝ) * γ))
      = ∑ k ∈ range K0, Spec.e (-((k : ℝ) * γ)) := by
  rw [map_sum]; simp_rw [wi_e_conj]

lemma ib_hits_sum (γ : ℕ → ℝ) (L K0 : ℕ) (hK0 : 1 ≤ K0) (S : Finset ℕ) (hS : S ⊆ range L)
    (δ : ℝ) (hδ1 : δ ≤ 1) (hcard : δ * L ≤ S.card) (hδK : 16 ≤ δ * K0)
    (hhit : ∀ y ∈ S, dist1 (γ y) ≤ 1 / (6 * K0)) :
    ∃ m : ℕ, 1 ≤ m ∧ m < K0 ∧ δ * L / 8 ≤ ‖∑ y ∈ range L, Spec.e ((m : ℝ) * γ y)‖ := by
  by_contra hcon
  push Not at hcon
  have hK0r : (0 : ℝ) < K0 := by exact_mod_cast hK0
  set Z : ℕ → ℂ := fun y => ∑ k ∈ range K0, Spec.e ((k : ℝ) * γ y) with hZ
  -- lower bound
  have hlow : δ * L * ((K0 : ℝ) / 2) ^ 2 ≤ ∑ y ∈ range L, ‖Z y‖ ^ 2 := by
    calc δ * L * ((K0 : ℝ) / 2) ^ 2 ≤ (S.card : ℝ) * ((K0 : ℝ) / 2) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ∑ y ∈ S, ((K0 : ℝ) / 2) ^ 2 := by simp
      _ ≤ ∑ y ∈ S, ‖Z y‖ ^ 2 := by
          apply sum_le_sum; intro y hy
          exact pow_le_pow_left₀ (by positivity) (ib_re_sum_ge (γ y) K0 hK0 (hhit y hy)) 2
      _ ≤ ∑ y ∈ range L, ‖Z y‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)
  -- expansion
  have hexp : ∑ y ∈ range L, ‖Z y‖ ^ 2 = ‖∑ k ∈ range K0, ∑ k' ∈ range K0,
      ∑ y ∈ range L, Spec.e (((k : ℝ) - k') * γ y)‖ := by
    have h1 : ∀ y, ((‖Z y‖ ^ 2 : ℝ) : ℂ) = ∑ k ∈ range K0, ∑ k' ∈ range K0,
        Spec.e (((k : ℝ) - k') * γ y) := by
      intro y
      have hc : ((‖Z y‖ ^ 2 : ℝ) : ℂ) = Z y * (starRingEnd ℂ) (Z y) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hc, hZ]
      simp only
      rw [ib_conj_sum, sum_mul_sum]
      refine sum_congr rfl (fun k _ => sum_congr rfl (fun k' _ => ?_))
      rw [← wi_e_add]; congr 1; ring
    have h2 : ((∑ y ∈ range L, ‖Z y‖ ^ 2 : ℝ) : ℂ) = ∑ k ∈ range K0, ∑ k' ∈ range K0,
        ∑ y ∈ range L, Spec.e (((k : ℝ) - k') * γ y) := by
      push_cast
      simp_rw [← Complex.ofReal_pow, h1]
      rw [sum_comm]
      refine sum_congr rfl (fun k _ => ?_)
      rw [sum_comm]
    rw [← h2, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  -- upper bound
  have hterm : ∀ k ∈ range K0, ∀ k' ∈ range K0,
      ‖∑ y ∈ range L, Spec.e (((k : ℝ) - k') * γ y)‖ ≤ if k = k' then (L : ℝ) else δ * L / 8 := by
    intro k hk k' hk'
    have hk1 := mem_range.mp hk
    have hk2 := mem_range.mp hk'
    split_ifs with hkk
    · subst hkk
      simp only [sub_self, zero_mul]
      refine (norm_sum_le _ _).trans ?_
      simp [norm_e_eq_one]
    · rcases Nat.lt_or_gt_of_ne hkk with hlt | hlt
      · -- k < k': conjugate
        have := hcon (k' - k) (by omega) (by omega)
        have hc : ∑ y ∈ range L, Spec.e (((k : ℝ) - k') * γ y)
            = (starRingEnd ℂ) (∑ y ∈ range L, Spec.e (((k' - k : ℕ) : ℝ) * γ y)) := by
          rw [map_sum]; simp_rw [wi_e_conj]
          refine sum_congr rfl (fun y _ => ?_)
          congr 1; rw [Nat.cast_sub hlt.le]; ring
        rw [hc, Complex.norm_conj]; exact this.le
      · have := hcon (k - k') (by omega) (by omega)
        have hc : ∑ y ∈ range L, Spec.e (((k : ℝ) - k') * γ y)
            = ∑ y ∈ range L, Spec.e (((k - k' : ℕ) : ℝ) * γ y) := by
          refine sum_congr rfl (fun y _ => ?_)
          congr 1; rw [Nat.cast_sub hlt.le]
        rw [hc]; exact this.le
  have hup : ‖∑ k ∈ range K0, ∑ k' ∈ range K0,
      ∑ y ∈ range L, Spec.e (((k : ℝ) - k') * γ y)‖ ≤ K0 * L + (K0 : ℝ) ^ 2 * (δ * L / 8) := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (fun k _ => norm_sum_le _ _)).trans ?_
    refine (sum_le_sum (fun k hk => sum_le_sum (fun k' hk' => hterm k hk k' hk'))).trans ?_
    have hδL : 0 ≤ δ * L / 8 := by
      have : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
      have hδ : 0 < δ := by
        by_contra h; push Not at h; nlinarith
      positivity
    have : ∀ k ∈ range K0, ∑ k' ∈ range K0, (if k = k' then (L : ℝ) else δ * L / 8)
        ≤ L + K0 * (δ * L / 8) := by
      intro k hk
      rw [← sum_filter_add_sum_filter_not (range K0) (fun k' => k = k')]
      have e1 : ∑ k' ∈ (range K0).filter (fun k' => k = k'), (if k = k' then (L : ℝ) else δ * L / 8)
          = L := by
        rw [sum_ite_of_true (fun x hx => (mem_filter.mp hx).2)]
        have : (range K0).filter (fun k' => k = k') = {k} := by
          ext x; simp only [mem_filter, mem_range, mem_singleton]
          constructor
          · rintro ⟨_, h⟩; exact h.symm
          · rintro rfl; exact ⟨mem_range.mp hk, rfl⟩
        rw [this]; simp
      rw [e1, sum_ite_of_false (fun x hx => (mem_filter.mp hx).2)]
      simp only [sum_const, nsmul_eq_mul]
      have : (((range K0).filter (fun k' => ¬ k = k')).card : ℝ) ≤ K0 := by
        exact_mod_cast (card_filter_le _ _).trans (by simp)
      nlinarith
    calc ∑ k ∈ range K0, ∑ k' ∈ range K0, (if k = k' then (L : ℝ) else δ * L / 8)
        ≤ ∑ k ∈ range K0, ((L : ℝ) + K0 * (δ * L / 8)) := sum_le_sum this
      _ = K0 * L + (K0 : ℝ) ^ 2 * (δ * L / 8) := by simp; ring
  have hLpos : (0 : ℝ) < L := by
    by_contra h; push Not at h
    have hL0 : L = 0 := by exact_mod_cast le_antisymm h (Nat.cast_nonneg L)
    subst hL0
    have hK2 : (16 : ℝ) ≤ K0 := by nlinarith
    have hK2' : 1 < K0 := by exact_mod_cast (show (1 : ℝ) < K0 by linarith)
    have := hcon 1 le_rfl hK2'
    simp at this
  have hδ : 0 < δ := by
    by_contra h; push Not at h; nlinarith
  rw [hexp] at hlow
  have := hlow.trans hup
  -- δ L K0²/4 ≤ K0 L + K0² δ L / 8  ⇒  δ K0 ≤ 8, contradiction unless equality... strict:
  have h3 : δ * L * K0 ^ 2 / 8 ≤ K0 * L := by nlinarith
  have h4 : δ * K0 ≤ 8 := by
    have : (L : ℝ) * K0 * (δ * K0) ≤ L * K0 * 8 := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  linarith

/-- hits at the unit scale give a small multiplier for all coefficients. -/
lemma ib_hits_unscaled (h : ℕ) : ∃ D : ℝ, ∃ K : ℕ, 1 ≤ D ∧
    ∀ (L : ℕ) (δ : ℝ) (p : ℝ[X]) (S : Finset ℕ), p.natDegree ≤ h → 0 < δ → δ ≤ 1 →
      S ⊆ range L → δ * L ≤ S.card → (D / δ) ^ K ≤ L →
      (∀ y ∈ S, dist1 (p.eval (y : ℝ)) ≤ δ / 200) →
      ∃ Q : ℕ, 1 ≤ Q ∧ (Q : ℝ) ≤ (D / δ) ^ K ∧
        ∀ j, 1 ≤ j → j ≤ h → dist1 (Q * p.coeff j) ≤ (D / δ) ^ K / (L : ℝ) ^ j := by
  obtain ⟨D0, K', hD0, hAll⟩ := allp_all h
  refine ⟨264 * D0, K' + 1, by linarith, ?_⟩
  intro L δ p S hp hδ0 hδ1 hS hcard hL hhit
  set K0 := ⌈32 / δ⌉₊ with hK0
  have hK0ge : 32 / δ ≤ K0 := Nat.le_ceil _
  have hK0lt : (K0 : ℝ) < 32 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have h1δ : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
  have hK0le : (K0 : ℝ) ≤ 33 / δ := by
    have : (32 : ℝ) / δ + 1 ≤ 33 / δ := by
      have : (33 : ℝ) / δ = 32 / δ + 1 / δ := by ring
      linarith
    linarith
  have hK0pos : (1 : ℝ) ≤ K0 := by
    have : (32 : ℝ) ≤ 32 / δ := by rw [le_div_iff₀ hδ0]; linarith
    linarith
  have hK01 : 1 ≤ K0 := by exact_mod_cast hK0pos
  have hδK : 16 ≤ δ * K0 := by
    have := mul_le_mul_of_nonneg_left hK0ge hδ0.le
    rw [mul_div_cancel₀ _ hδ0.ne'] at this; linarith
  have hthr : δ / 200 ≤ 1 / (6 * K0) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have := mul_le_mul_of_nonneg_left hK0le hδ0.le
    rw [mul_div_cancel₀ _ hδ0.ne'] at this
    nlinarith
  obtain ⟨m, hm1, hmK, hsum⟩ := ib_hits_sum (fun y => p.eval (y : ℝ)) L K0 hK01 S hS δ hδ1
    hcard hδK (fun y hy => (hhit y hy).trans hthr)
  set pm : ℝ[X] := C (m : ℝ) * p with hpm
  have hpmdeg : pm.natDegree ≤ h := (natDegree_C_mul_le _ _).trans hp
  have hT : (2 : ℝ) ≤ 8 / δ := by rw [le_div_iff₀ hδ0]; linarith
  have hbase : D0 * (8 / δ) ≤ 264 * D0 / δ := by
    rw [mul_div_assoc']; apply div_le_div_of_nonneg_right _ hδ0.le; nlinarith
  have hbase1 : (1 : ℝ) ≤ 264 * D0 / δ := by rw [le_div_iff₀ hδ0]; nlinarith
  have hpowle : (D0 * (8 / δ)) ^ K' ≤ (264 * D0 / δ) ^ (K' + 1) :=
    (pow_le_pow_left₀ (by positivity) hbase K').trans (pow_le_pow_right₀ hbase1 (by omega))
  have hS2 : (L : ℝ) / (8 / δ) ≤ ‖∑ t ∈ range L, Spec.e (pm.eval (t : ℝ))‖ := by
    have : (L : ℝ) / (8 / δ) = δ * L / 8 := by field_simp
    rw [this]
    simp only [hpm, eval_mul, eval_C]
    exact hsum
  obtain ⟨Q', hQ'1, hQ'b, hQ'd⟩ := hAll L (8 / δ) pm hpmdeg hT (hpowle.trans hL) hS2
  refine ⟨Q' * m, Nat.one_le_iff_ne_zero.mpr (by positivity), ?_, ?_⟩
  · push_cast
    have hm : (m : ℝ) ≤ 33 / δ := by
      have : (m : ℝ) < K0 := by exact_mod_cast hmK
      linarith
    calc (Q' : ℝ) * m ≤ (D0 * (8 / δ)) ^ K' * (264 * D0 / δ) := by
          apply mul_le_mul hQ'b (hm.trans ?_) (by positivity) (by positivity)
          apply div_le_div_of_nonneg_right _ hδ0.le; nlinarith
      _ ≤ (264 * D0 / δ) ^ K' * (264 * D0 / δ) := by
          gcongr
      _ = (264 * D0 / δ) ^ (K' + 1) := by rw [pow_succ]
  · intro j hj1 hjh
    have := hQ'd j hj1 hjh
    simp only [hpm, coeff_C_mul] at this
    have e : ((Q' * m : ℕ) : ℝ) * p.coeff j = (Q' : ℝ) * ((m : ℝ) * p.coeff j) := by
      push_cast; ring
    rw [e]
    exact this.trans (div_le_div_of_nonneg_right hpowle (by positivity))

lemma ib_dist1_eq_abs (x : ℝ) (hx : |x| ≤ 1 / 2) : dist1 x = |x| := by
  apply le_antisymm
  · have := wi_dist1_le_abs x 0; simpa using this
  · unfold dist1
    by_cases h0 : round x = 0
    · rw [h0]; simp
    · have h1 : (1 : ℝ) ≤ |((round x : ℤ) : ℝ)| := by
        have : 1 ≤ |round x| := Int.one_le_abs h0
        exact_mod_cast this
      have := abs_sub_abs_le_abs_sub ((round x : ℤ) : ℝ) x
      rw [abs_sub_comm] at this
      linarith

/-- a real polynomial that is small (in absolute value) on a dense set has small coefficients. -/
lemma ib_real_small (h : ℕ) : ∃ D : ℝ, ∃ K : ℕ, 1 ≤ D ∧
    ∀ (ℓ : ℕ) (δ ε1 : ℝ) (F : ℝ[X]) (S : Finset ℕ), F.natDegree ≤ h → 0 < δ → δ ≤ 1 →
      0 < ε1 → S ⊆ range ℓ → δ * ℓ ≤ S.card → (D / δ) ^ K ≤ ℓ →
      (∀ u ∈ S, |F.eval (u : ℝ)| ≤ ε1) →
      ∀ j, 1 ≤ j → j ≤ h → |F.coeff j| ≤ (D / δ) ^ K * ε1 / (ℓ : ℝ) ^ j := by
  obtain ⟨D1, K1, hD1, hU⟩ := ib_hits_unscaled h
  refine ⟨200 * D1, 2 * K1 + 1, by linarith, ?_⟩
  intro ℓ δ ε1 F S hF hδ0 hδ1 hε1 hS hcard hℓ hsmall j hj1 hjh
  set E := (D1 / δ) ^ K1 with hE
  have hb1 : (1 : ℝ) ≤ D1 / δ := by rw [le_div_iff₀ hδ0]; linarith
  have hE1 : 1 ≤ E := one_le_pow₀ hb1
  have hbb : D1 / δ ≤ 200 * D1 / δ := by
    apply div_le_div_of_nonneg_right _ hδ0.le; linarith
  have hb2 : (1 : ℝ) ≤ 200 * D1 / δ := hb1.trans hbb
  set B := (200 * D1 / δ) ^ (2 * K1 + 1) with hB
  have hBE : E ^ 2 * 200 ≤ B := by
    rw [hB, hE, ← pow_mul, pow_succ, mul_comm K1 2]
    apply mul_le_mul (pow_le_pow_left₀ (by positivity) hbb _) _ (by norm_num) (by positivity)
    rw [le_div_iff₀ hδ0]; nlinarith
  have hBE2 : 200 * E / δ ≤ B := by
    rw [hB, pow_succ]
    have h1 : E ≤ (200 * D1 / δ) ^ (2 * K1) := by
      rw [hE]
      exact (pow_le_pow_left₀ (by positivity) hbb _).trans (pow_le_pow_right₀ hb2 (by omega))
    have h2 : 200 / δ ≤ 200 * D1 / δ := by
      apply div_le_div_of_nonneg_right _ hδ0.le; linarith
    calc 200 * E / δ = E * (200 / δ) := by ring
      _ ≤ _ := mul_le_mul h1 h2 (by positivity) (by positivity)
  have hℓE : E ≤ ℓ := by
    have : E ≤ B := by nlinarith
    linarith
  have hℓpos : (0 : ℝ) < ℓ := by linarith
  by_contra hcon
  push Not at hcon
  set Fj := |F.coeff j| with hFj
  have hFjpos : 0 < Fj := lt_of_le_of_lt (by positivity) hcon
  set lam := min (δ / (200 * ε1)) (1 / (2 * E * Fj)) with hlam
  have hlam0 : 0 < lam := lt_min (by positivity) (by positivity)
  set G : ℝ[X] := C lam * F with hG
  have hGdeg : G.natDegree ≤ h := (natDegree_C_mul_le _ _).trans hF
  have hhitG : ∀ u ∈ S, dist1 (G.eval (u : ℝ)) ≤ δ / 200 := by
    intro u hu
    refine (wi_dist1_le_abs _ 0).trans ?_
    simp only [hG, eval_mul, eval_C, Int.cast_zero, sub_zero, abs_mul, abs_of_pos hlam0]
    calc lam * |F.eval (u : ℝ)| ≤ (δ / (200 * ε1)) * ε1 :=
          mul_le_mul (min_le_left _ _) (hsmall u hu) (abs_nonneg _) (by positivity)
      _ = δ / 200 := by field_simp
  obtain ⟨Q, hQ1, hQb, hQd⟩ := hU ℓ δ G S hGdeg hδ0 hδ1 hS hcard hℓE hhitG
  have hd := hQd j hj1 hjh
  simp only [hG, coeff_C_mul] at hd
  have hQ1r : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
  have habs : |(Q : ℝ) * (lam * F.coeff j)| ≤ 1 / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos hlam0, ← hFj, Nat.abs_cast]
    calc (Q : ℝ) * (lam * Fj) ≤ E * ((1 / (2 * E * Fj)) * Fj) :=
          mul_le_mul hQb (mul_le_mul_of_nonneg_right (min_le_right _ _) hFjpos.le)
            (by positivity) (by positivity)
      _ = 1 / 2 := by field_simp
  rw [ib_dist1_eq_abs _ habs, abs_mul, abs_mul, abs_of_pos hlam0, ← hFj, Nat.abs_cast] at hd
  -- lower bound on lam * Fj
  have hlow : E / (ℓ : ℝ) ^ j < lam * Fj := by
    have hℓj : (ℓ : ℝ) ≤ (ℓ : ℝ) ^ j := by
      calc (ℓ : ℝ) = (ℓ : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (ℓ : ℝ) ^ j := pow_le_pow_right₀ (by linarith) hj1
    rw [hlam, min_mul_of_nonneg _ _ hFjpos.le, lt_min_iff]
    constructor
    · -- δ/(200 ε1) * Fj > δ/(200 ε1) * (B ε1/ℓ^j) = δ B/(200 ℓ^j) ≥ E/ℓ^j
      have h1 : δ / (200 * ε1) * (B * ε1 / (ℓ : ℝ) ^ j) < δ / (200 * ε1) * Fj :=
        mul_lt_mul_of_pos_left hcon (by positivity)
      have h2 : E / (ℓ : ℝ) ^ j ≤ δ / (200 * ε1) * (B * ε1 / (ℓ : ℝ) ^ j) := by
        have : δ / (200 * ε1) * (B * ε1 / (ℓ : ℝ) ^ j) = (δ * B / 200) / (ℓ : ℝ) ^ j := by
          field_simp
        rw [this]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have := mul_le_mul_of_nonneg_left hBE2 hδ0.le
        rw [mul_div_cancel₀ _ hδ0.ne'] at this
        linarith
      linarith
    · have : 1 / (2 * E * Fj) * Fj = 1 / (2 * E) := by field_simp
      rw [this, div_lt_div_iff₀ (by positivity) (by positivity)]
      have h3 : E * (2 * E) < (ℓ : ℝ) := by nlinarith
      nlinarith
  have : lam * Fj ≤ (Q : ℝ) * (lam * Fj) := by
    have := mul_le_mul_of_nonneg_right hQ1r (by positivity : (0:ℝ) ≤ lam * Fj)
    linarith
  have hE' : E / (ℓ : ℝ) ^ j = (D1 / δ) ^ K1 / (ℓ : ℝ) ^ j := by rw [hE]
  linarith

/-! ### scaled hits -/

lemma ib_block_pigeon (S : Finset ℕ) (L ℓ : ℕ) (δ : ℝ) (hS : S ⊆ range L) (hℓ1 : 1 ≤ ℓ)
    (hℓL : ℓ ≤ L) (hℓδ : (ℓ : ℝ) ≤ δ * L / 2) (hcard : δ * L ≤ S.card) :
    ∃ b : ℕ, b + ℓ ≤ L ∧ δ * ℓ / 2 ≤ ((range ℓ).filter (fun u => b + u ∈ S)).card := by
  set K0 := L / ℓ with hK0
  have hK0ℓ : ℓ * K0 ≤ L := Nat.mul_div_le L ℓ
  have hK01 : 1 ≤ K0 := (Nat.one_le_div_iff (by omega)).mpr hℓL
  have hrem : L < ℓ * K0 + ℓ := by
    have := Nat.lt_mul_div_succ L (show 0 < ℓ by omega)
    rw [hK0]; linarith [this]
  by_contra hcon
  push Not at hcon
  have hsmall : ∀ k ∈ range K0,
      (((range ℓ).filter (fun u => ℓ * k + u ∈ S)).card : ℝ) < δ * ℓ / 2 := by
    intro k hk
    apply hcon
    have := mem_range.mp hk
    have : ℓ * (k + 1) ≤ ℓ * K0 := Nat.mul_le_mul_left _ this
    rw [mul_add, mul_one] at this; omega
  have hsub : S ⊆ ((range K0).biUnion (fun k =>
      ((range ℓ).filter (fun u => ℓ * k + u ∈ S)).image (fun u => ℓ * k + u))) ∪
      Ico (ℓ * K0) L := by
    intro y hy
    have hyL := mem_range.mp (hS hy)
    rcases Nat.lt_or_ge y (ℓ * K0) with hlt | hge
    · apply mem_union_left
      rw [mem_biUnion]
      refine ⟨y / ℓ, ?_, ?_⟩
      · rw [mem_range]; exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith [mul_comm ℓ K0])
      · rw [mem_image]
        refine ⟨y % ℓ, ?_, Nat.div_add_mod y ℓ⟩
        rw [mem_filter, mem_range, Nat.div_add_mod y ℓ]
        exact ⟨Nat.mod_lt _ (by omega), hy⟩
    · apply mem_union_right; rw [mem_Ico]; exact ⟨hge, hyL⟩
  have hc1 := card_le_card hsub
  have hc2 := card_union_le ((range K0).biUnion (fun k =>
      ((range ℓ).filter (fun u => ℓ * k + u ∈ S)).image (fun u => ℓ * k + u))) (Ico (ℓ * K0) L)
  have hc3 : ((range K0).biUnion (fun k =>
      ((range ℓ).filter (fun u => ℓ * k + u ∈ S)).image (fun u => ℓ * k + u))).card ≤
      ∑ k ∈ range K0, ((range ℓ).filter (fun u => ℓ * k + u ∈ S)).card :=
    card_biUnion_le.trans (sum_le_sum (fun k _ => card_image_le))
  have hc4 : (Ico (ℓ * K0) L).card < ℓ := by rw [Nat.card_Ico]; omega
  have hreal : (S.card : ℝ) < K0 * (δ * ℓ / 2) + ℓ := by
    have h1 : (S.card : ℝ) ≤ (∑ k ∈ range K0, ((range ℓ).filter (fun u => ℓ * k + u ∈ S)).card : ℕ)
        + ((Ico (ℓ * K0) L).card : ℕ) := by exact_mod_cast (hc1.trans hc2).trans (by omega)
    have h2 : ((∑ k ∈ range K0, ((range ℓ).filter (fun u => ℓ * k + u ∈ S)).card : ℕ) : ℝ)
        < K0 * (δ * ℓ / 2) := by
      push_cast
      calc ∑ k ∈ range K0, (((range ℓ).filter (fun u => ℓ * k + u ∈ S)).card : ℝ)
          < ∑ k ∈ range K0, δ * ℓ / 2 :=
            sum_lt_sum_of_nonempty ⟨0, by simp; omega⟩ hsmall
        _ = K0 * (δ * ℓ / 2) := by simp
    have h3 : (((Ico (ℓ * K0) L).card : ℕ) : ℝ) < ℓ := by exact_mod_cast hc4
    linarith
  have hKℓ : (K0 : ℝ) * ℓ ≤ L := by exact_mod_cast (by linarith [mul_comm ℓ K0] : K0 * ℓ ≤ L)
  have hδ : 0 ≤ δ := by
    by_contra h; push Not at h
    have : (0:ℝ) < ℓ := by exact_mod_cast hℓ1
    have : δ * L / 2 < 0 := by
      have : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
      nlinarith
    linarith
  have : (K0 : ℝ) * (δ * ℓ / 2) ≤ δ * L / 2 := by
    have := mul_le_mul_of_nonneg_left hKℓ hδ
    nlinarith
  linarith

lemma ib_lip (h : ℕ) (η : ℕ → ℝ) (L E1 : ℝ) (hL : 0 < L) (hη0 : η 0 = 0)
    (hη : ∀ j, 1 ≤ j → j ≤ h → |η j| ≤ E1 / L ^ j) (y y' : ℝ) (hy0 : 0 ≤ y') (hyy : y' ≤ y)
    (hyL : y ≤ L) :
    |(∑ j ∈ range (h + 1), η j * y ^ j) - ∑ j ∈ range (h + 1), η j * y' ^ j|
      ≤ (h + 1) * (h * E1 * (y - y') / L) := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hE1 : ∀ j, 1 ≤ j → j ≤ h → 0 ≤ E1 := by
    intro j h1 h2; have := (abs_nonneg _).trans (hη j h1 h2)
    exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => by
      have : 0 < L ^ j := by positivity
      linarith [h.2])
  have : ∀ j ∈ range (h + 1), |η j * y ^ j - η j * y' ^ j| ≤ h * E1 * (y - y') / L := by
    intro j hj
    have hj' : j ≤ h := by have := mem_range.mp hj; omega
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; rw [hη0]; simp
      by_cases hh : h = 0
      · subst hh; simp
      · have := hE1 1 le_rfl (by omega)
        have : 0 ≤ y - y' := by linarith
        positivity
    · rw [← mul_sub, abs_mul]
      have h1 := hη j hpos hj'
      have h2 : |y ^ j - y' ^ j| ≤ j * L ^ (j - 1) * (y - y') := by
        rw [abs_of_nonneg (by linarith [pow_le_pow_left₀ hy0 hyy j])]
        exact ib_pow_sub_pow_le y y' L j hy0 hyy hyL
      have hE := hE1 j hpos hj'
      calc |η j| * |y ^ j - y' ^ j| ≤ (E1 / L ^ j) * (j * L ^ (j - 1) * (y - y')) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = j * E1 * (y - y') / L := by
            have : L ^ j = L ^ (j - 1) * L := by rw [← pow_succ]; congr 1; omega
            rw [this]; field_simp
        _ ≤ h * E1 * (y - y') / L := by
            apply div_le_div_of_nonneg_right _ hL.le
            have : (j : ℝ) ≤ h := by exact_mod_cast hj'
            have : 0 ≤ y - y' := by linarith
            gcongr
  calc ∑ j ∈ range (h + 1), |η j * y ^ j - η j * y' ^ j|
      ≤ ∑ j ∈ range (h + 1), h * E1 * (y - y') / L := sum_le_sum this
    _ = (h + 1) * (h * E1 * (y - y') / L) := by simp

/-- integer part bookkeeping: `q1 p(y) = q1 p_0 + g(y) + integer`. -/
lemma ib_split_int (h : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ h) (q1 : ℕ) (y : ℕ) :
    dist1 ((q1 : ℝ) * p.eval (y : ℝ)) = dist1 ((q1 : ℝ) * p.coeff 0 +
      ∑ j ∈ range (h + 1), (if j = 0 then (0 : ℝ) else
        (q1 : ℝ) * p.coeff j - round ((q1 : ℝ) * p.coeff j)) * (y : ℝ) ^ j) := by
  set Zi : ℤ := ∑ j ∈ range (h + 1), (if j = 0 then (0 : ℤ) else round ((q1 : ℝ) * p.coeff j))
    * (y : ℤ) ^ j with hZi
  have hid : (q1 : ℝ) * p.eval (y : ℝ) = ((q1 : ℝ) * p.coeff 0 +
      ∑ j ∈ range (h + 1), (if j = 0 then (0 : ℝ) else
        (q1 : ℝ) * p.coeff j - round ((q1 : ℝ) * p.coeff j)) * (y : ℝ) ^ j) + (Zi : ℝ) := by
    rw [eval_eq_sum_range' (n := h + 1) (by omega), mul_sum, hZi]
    push_cast
    have h0 : (q1 : ℝ) * p.coeff 0 = ∑ j ∈ range (h + 1),
        (if j = 0 then (q1 : ℝ) * p.coeff 0 else 0) * (y : ℝ) ^ j := by
      rw [sum_eq_single 0]
      · simp
      · intro b _ hb; simp [hb]
      · intro h0; simp at h0
    rw [h0, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl (fun j _ => ?_)
    by_cases hj : j = 0
    · subst hj; simp
    · simp only [hj, if_false]; ring
  rw [hid, ib_dist1_add_int]

lemma ib_exp_lin (K1 K2 h a : ℕ) (ha : a ≤ K1 + K2 + 3) : a ≤ (K1 + K2 + 4) * (h + 3) := by
  nlinarith

lemma ib_exp1 (K1 K2 h : ℕ) : h + 1 + (K2 + (K1 + (K1 + 1) * h)) ≤ (K1 + K2 + 4) * (h + 3) := by
  nlinarith

set_option maxHeartbeats 4000000 in
/-- scaled polynomial hits (one variable, all coefficients). -/
lemma ib_hits_scaled (h : ℕ) : ∃ D : ℝ, ∃ K : ℕ, 1 ≤ D ∧
    ∀ (L : ℕ) (δ ε : ℝ) (p : ℝ[X]) (S : Finset ℕ), p.natDegree ≤ h → 0 < δ → δ ≤ 1 → 0 < ε →
      (D / δ) ^ K * ε ≤ 1 → S ⊆ range L → δ * L ≤ S.card → (D / δ) ^ K ≤ L →
      (∀ y ∈ S, dist1 (p.eval (y : ℝ)) ≤ ε) →
      ∃ Q : ℕ, 1 ≤ Q ∧ (Q : ℝ) ≤ (D / δ) ^ K ∧
        ∀ j, 1 ≤ j → j ≤ h → dist1 (Q * p.coeff j) ≤ (D / δ) ^ K * ε / (L : ℝ) ^ j := by
  obtain ⟨D1, K1, hD1, hU⟩ := ib_hits_unscaled h
  obtain ⟨D2, K2, hD2, hR⟩ := ib_real_small h
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  set D : ℝ := 800 * ((h : ℝ) + 1) ^ 2 * D1 * D2 with hD
  have hD800 : 800 * ((h : ℝ) + 1) ^ 2 ≤ D := by
    rw [hD]
    have : (1 : ℝ) ≤ D1 * D2 := by nlinarith
    have h1 : 0 ≤ 800 * ((h : ℝ) + 1) ^ 2 := by positivity
    nlinarith
  have hD1D : 1 ≤ D := by nlinarith
  refine ⟨D, (K1 + K2 + 4) * (h + 3), hD1D, ?_⟩
  intro L δ ε p S hp hδ0 hδ1 hε0 hsmall hS hcard hL hhit
  set K := (K1 + K2 + 4) * (h + 3) with hK
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = D / δ := ⟨_, rfl⟩
  rw [← hY] at hsmall hL ⊢
  have hDY : D ≤ Y := by rw [hY, le_div_iff₀ hδ0]; nlinarith
  have hY800 : 800 * ((h : ℝ) + 1) ^ 2 ≤ Y := hD800.trans hDY
  have hY1 : 1 ≤ Y := by nlinarith
  have hY2 : 2 ≤ Y := by nlinarith
  have hY0 : 0 < Y := by linarith
  have hYD1 : D1 / δ ≤ Y := by
    rw [hY]; apply div_le_div_of_nonneg_right _ hδ0.le
    rw [hD]; have : (1 : ℝ) ≤ 800 * ((h : ℝ) + 1) ^ 2 := by nlinarith
    have e : (1 : ℝ) * D1 * 1 ≤ 800 * ((h : ℝ) + 1) ^ 2 * D1 * D2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right this (by linarith)) hD2 (by norm_num) (by positivity)
    linarith
  have hYD2 : D2 / (δ / 2) ≤ Y := by
    rw [hY, div_div_eq_mul_div]; apply div_le_div_of_nonneg_right _ hδ0.le
    rw [hD]; have : (2 : ℝ) ≤ 800 * ((h : ℝ) + 1) ^ 2 := by nlinarith
    have e : (2 : ℝ) * 1 * D2 ≤ 800 * ((h : ℝ) + 1) ^ 2 * D1 * D2 :=
      mul_le_mul (mul_le_mul this hD1 (by norm_num) (by positivity)) le_rfl (by positivity)
        (by positivity)
    linarith
  have hY200 : 200 / δ ≤ Y := by
    rw [hY]; apply div_le_div_of_nonneg_right _ hδ0.le; nlinarith
  have hY16 : 16 * ((h : ℝ) + 1) ^ 2 / δ ≤ Y := by
    rw [hY]; apply div_le_div_of_nonneg_right _ hδ0.le; nlinarith
  have hYK : ∀ i, i ≤ K → Y ^ i ≤ Y ^ K := fun i hi => ib_pow_mono Y hY1 hi
  have hYpos : ∀ i, 0 < Y ^ i := fun i => pow_pos hY0 i
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le (hYpos K) hL
  -- ε is small
  have hεY : ε ≤ 1 / Y := by
    have h1 : Y ^ 1 ≤ Y ^ K := hYK 1 (by rw [hK]; exact ib_exp_lin K1 K2 h _ (by omega))
    rw [pow_one] at h1
    rw [le_div_iff₀ hY0]
    calc ε * Y ≤ ε * Y ^ K := mul_le_mul_of_nonneg_left h1 hε0.le
      _ = Y ^ K * ε := by ring
      _ ≤ 1 := hsmall
  have hεδ : ε ≤ δ / 200 := by
    refine hεY.trans ?_
    rw [div_le_div_iff₀ hY0 (by norm_num)]
    have := mul_le_mul_of_nonneg_left hY200 hδ0.le
    rw [mul_div_cancel₀ _ hδ0.ne'] at this; linarith
  -- Step 1: unscaled
  set E1 := (D1 / δ) ^ K1 with hE1
  have hE1Y : E1 ≤ Y ^ K1 := pow_le_pow_left₀ (by positivity) hYD1 _
  have hE11 : 1 ≤ E1 := one_le_pow₀ (by rw [le_div_iff₀ hδ0]; linarith)
  obtain ⟨q1, hq11, hq1b, hq1d⟩ := hU L δ p S hp hδ0 hδ1 hS hcard
    (hE1Y.trans ((hYK K1 (by rw [hK]; exact ib_exp_lin K1 K2 h _ (by omega))).trans hL)) (fun y hy => (hhit y hy).trans hεδ)
  have hq1Y : (q1 : ℝ) ≤ Y ^ K1 := hq1b.trans hE1Y
  have hq1ε : (q1 : ℝ) * ε ≤ 1 / Y := by
    have h1 : Y ^ (K1 + 1) ≤ Y ^ K := hYK _ (by rw [hK]; exact ib_exp_lin K1 K2 h _ (by omega))
    have : (q1 : ℝ) * ε * Y ≤ 1 := by
      calc (q1 : ℝ) * ε * Y ≤ Y ^ K1 * ε * Y := by gcongr
        _ = Y ^ (K1 + 1) * ε := by ring
        _ ≤ Y ^ K * ε := by gcongr
        _ ≤ 1 := hsmall
    rw [le_div_iff₀ hY0]; exact this
  have hq1εpos : 0 < (q1 : ℝ) * ε := by
    have : (1 : ℝ) ≤ q1 := by exact_mod_cast hq11
    positivity
  -- Step 2: the fractional parts
  set η : ℕ → ℝ := fun j => if j = 0 then (0 : ℝ) else
    (q1 : ℝ) * p.coeff j - round ((q1 : ℝ) * p.coeff j) with hη
  have hηb : ∀ j, 1 ≤ j → j ≤ h → |η j| ≤ E1 / (L : ℝ) ^ j := by
    intro j hj1 hjh
    simp only [hη, if_neg (show j ≠ 0 by omega)]
    exact hq1d j hj1 hjh
  have hw : ∀ y : ℕ, dist1 ((q1 : ℝ) * p.coeff 0 + ∑ j ∈ range (h + 1), η j * (y : ℝ) ^ j)
      ≤ (q1 : ℝ) * ε → y ∈ S → True := fun _ _ _ => trivial
  have hwS : ∀ y ∈ S, dist1 ((q1 : ℝ) * p.coeff 0 + ∑ j ∈ range (h + 1), η j * (y : ℝ) ^ j)
      ≤ (q1 : ℝ) * ε := by
    intro y hy
    have := ib_split_int h p hp q1 y
    rw [← this]
    exact (ib_dist1_natmul _ _).trans (mul_le_mul_of_nonneg_left (hhit y hy) (by positivity))
  -- Step 3: blocks
  set V : ℝ := 16 * ((h : ℝ) + 1) ^ 2 * E1 / δ with hV
  have hVY : V ≤ Y ^ (K1 + 1) := by
    rw [hV, pow_succ]
    calc 16 * ((h : ℝ) + 1) ^ 2 * E1 / δ = E1 * (16 * ((h : ℝ) + 1) ^ 2 / δ) := by ring
      _ ≤ Y ^ K1 * Y := mul_le_mul hE1Y hY16 (by positivity) (by positivity)
  have hV0 : 0 < V := by positivity
  have hV2 : 2 / δ ≤ V := by
    rw [hV]; apply div_le_div_of_nonneg_right _ hδ0.le; nlinarith
  set ℓ := ⌊(L : ℝ) / V⌋₊ with hℓ
  have hℓle : (ℓ : ℝ) ≤ L / V := Nat.floor_le (by positivity)
  have hℓgt : (L : ℝ) / V < ℓ + 1 := Nat.lt_floor_add_one _
  have hLV : 2 * Y ^ K2 ≤ (L : ℝ) / V := by
    rw [le_div_iff₀ hV0]
    have h1 : Y ^ (K2 + 1 + (K1 + 1)) ≤ Y ^ K := hYK _ (by rw [hK]; exact ib_exp_lin K1 K2 h _ (by omega))
    have h2 : 2 * Y ^ K2 * V ≤ Y ^ (K2 + 1 + (K1 + 1)) := by
      rw [pow_add, pow_succ]
      have : 2 * Y ^ K2 ≤ Y ^ K2 * Y := by
        have := mul_le_mul_of_nonneg_left hY2 (hYpos K2).le
        linarith
      calc 2 * Y ^ K2 * V ≤ (Y ^ K2 * Y) * Y ^ (K1 + 1) :=
            mul_le_mul this hVY hV0.le (by positivity)
        _ = _ := by ring
    linarith
  have hℓbig : Y ^ K2 ≤ (ℓ : ℝ) := by linarith [one_le_pow₀ hY1 (n := K2)]
  have hℓ1 : 1 ≤ ℓ := by exact_mod_cast (one_le_pow₀ hY1 (n := K2)).trans hℓbig
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
  have hLℓ : (L : ℝ) / ℓ ≤ 2 * V := by
    rw [div_le_iff₀ hℓpos]
    have : (L : ℝ) / V ≤ 2 * ℓ := by linarith [one_le_pow₀ hY1 (n := K2)]
    rw [div_le_iff₀ hV0] at this; linarith
  have hℓδ : (ℓ : ℝ) ≤ δ * L / 2 := by
    refine hℓle.trans ?_
    rw [div_le_div_iff₀ hV0 (by norm_num)]
    have := mul_le_mul_of_nonneg_left hV2 hδ0.le
    rw [mul_div_cancel₀ _ hδ0.ne'] at this
    nlinarith
  have hℓL : ℓ ≤ L := by
    have : (ℓ : ℝ) ≤ L := hℓδ.trans (by nlinarith)
    exact_mod_cast this
  obtain ⟨b, hbℓ, hbcard⟩ := ib_block_pigeon S L ℓ δ hS hℓ1 hℓL hℓδ hcard
  set S' := (range ℓ).filter (fun u => b + u ∈ S) with hS'
  have hS'ne : S'.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < S'.card := lt_of_lt_of_le (by positivity) hbcard
    exact_mod_cast this
  obtain ⟨u0, hu0⟩ := hS'ne
  -- Step 4: a common integer on the block
  set w : ℕ → ℝ := fun u => (q1 : ℝ) * p.coeff 0 + ∑ j ∈ range (h + 1), η j * ((b + u : ℕ) : ℝ) ^ j
    with hwdef
  have hwS' : ∀ u ∈ S', |w u - round (w u)| ≤ (q1 : ℝ) * ε := by
    intro u hu
    have := hwS (b + u) (mem_filter.mp hu).2
    exact this
  have hwvar : ∀ u ∈ S', |w u - w u0| ≤ 1 / 8 := by
    intro u hu
    have hu' := mem_range.mp (mem_filter.mp hu).1
    have hu0' := mem_range.mp (mem_filter.mp hu0).1
    have hη0 : η 0 = 0 := by simp [hη]
    have hbnd : ((h : ℝ) + 1) * (h * E1 * ((ℓ : ℝ)) / L) ≤ 1 / 8 := by
      have : ((h : ℝ) + 1) * (h * E1 * ((ℓ : ℝ)) / L) ≤ ((h : ℝ) + 1) * (h * E1 * (L / V) / L) := by
        gcongr
      refine this.trans ?_
      have e1 : ((h : ℝ) + 1) * (h * E1 * (L / V) / L) = ((h : ℝ) + 1) * h * E1 / V := by
        field_simp
      rw [e1, div_le_div_iff₀ hV0 (by norm_num)]
      have hE10 : 0 ≤ E1 := by linarith
      have hVge : 16 * ((h : ℝ) + 1) ^ 2 * E1 ≤ V := by
        rw [hV, le_div_iff₀ hδ0]
        have : 0 ≤ 16 * ((h : ℝ) + 1) ^ 2 * E1 := by positivity
        nlinarith
      have : ((h : ℝ) + 1) * h ≤ ((h : ℝ) + 1) ^ 2 := by nlinarith
      have : ((h : ℝ) + 1) * h * E1 ≤ ((h : ℝ) + 1) ^ 2 * E1 := mul_le_mul_of_nonneg_right this hE10
      nlinarith
    have hgen : ∀ x x' : ℕ, x' ≤ x → x < ℓ →
        |w x - w x'| ≤ ((h : ℝ) + 1) * (h * E1 * ((ℓ : ℝ)) / L) := by
      intro x x' hxx hx
      have hl := ib_lip h η L E1 hLpos hη0 hηb ((b + x : ℕ) : ℝ) ((b + x' : ℕ) : ℝ)
        (by positivity) (by exact_mod_cast (by omega : b + x' ≤ b + x))
        (by exact_mod_cast (by omega : b + x ≤ L))
      have e : w x - w x' = (∑ j ∈ range (h + 1), η j * ((b + x : ℕ) : ℝ) ^ j)
          - ∑ j ∈ range (h + 1), η j * ((b + x' : ℕ) : ℝ) ^ j := by
        simp only [hwdef]; ring
      rw [e]
      refine hl.trans ?_
      have hhE : 0 ≤ (h : ℝ) * E1 := by positivity
      have hdiff : ((b + x : ℕ) : ℝ) - ((b + x' : ℕ) : ℝ) ≤ ℓ := by
        push_cast
        have : (x : ℝ) < ℓ := by exact_mod_cast hx
        have : (0 : ℝ) ≤ x' := by positivity
        linarith
      have := mul_le_mul_of_nonneg_left hdiff hhE
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hLpos.le)
        (by positivity)
    rcases le_total u0 u with h1 | h1
    · exact (hgen u u0 h1 hu').trans hbnd
    · rw [abs_sub_comm]; exact (hgen u0 u h1 hu0').trans hbnd
  set z : ℤ := round (w u0) with hz
  have hwz : ∀ u ∈ S', |w u - z| ≤ (q1 : ℝ) * ε := by
    intro u hu
    have h1 := hwS' u hu
    have h2 := hwS' u0 hu0
    have h3 := hwvar u hu
    have hY8 : 1 / Y ≤ 1 / 8 := by
      rw [div_le_div_iff₀ hY0 (by norm_num)]; nlinarith
    have hzz : round (w u) = z := by
      have : |((round (w u) - z : ℤ) : ℝ)| < 1 := by
        push_cast
        have : ((round (w u) : ℤ) : ℝ) - z = (w u - z) - (w u - round (w u)) := by ring
        rw [this]
        calc |(w u - z) - (w u - round (w u))| ≤ |w u - z| + |w u - round (w u)| := abs_sub _ _
          _ ≤ (|w u - w u0| + |w u0 - z|) + |w u - round (w u)| := by
              gcongr
              have : w u - z = (w u - w u0) + (w u0 - z) := by ring
              rw [this]; exact abs_add_le _ _
          _ < 1 := by rw [hz]; linarith
      have : |round (w u) - z| < 1 := by exact_mod_cast this
      have := abs_lt.mp this
      omega
    rw [← hzz]; exact h1
  -- Step 5: the real polynomial on the block
  set gp : ℝ[X] := ∑ j ∈ range (h + 1), C (η j) * X ^ j with hgp
  set f : ℝ[X] := gp + C ((q1 : ℝ) * p.coeff 0 - z) with hf
  have hfdeg : f.natDegree ≤ h := by
    refine (natDegree_add_le _ _).trans ?_
    rw [natDegree_C]; exact max_le (ib_poly_deg h η) (Nat.zero_le _)
  set F := f.comp (C (((b : ℤ)) : ℝ) + C ((1 : ℕ) : ℝ) * X) with hF
  have hFdeg : F.natDegree ≤ h := ib_comp_deg h f hfdeg _ _
  have hFeval : ∀ u : ℕ, F.eval (u : ℝ) = w u - z := by
    intro u
    rw [hF, eval_comp, hf, eval_add, eval_C, hgp, ib_poly_eval, hwdef]
    simp only [eval_add, eval_C, eval_mul, eval_X, Int.cast_natCast, Nat.cast_one, one_mul]
    push_cast; ring
  have hFsmall : ∀ u ∈ S', |F.eval (u : ℝ)| ≤ (q1 : ℝ) * ε := by
    intro u hu; rw [hFeval]; exact hwz u hu
  have hcard' : δ / 2 * ℓ ≤ S'.card := by
    have : δ / 2 * ℓ = δ * ℓ / 2 := by ring
    rw [this]; exact hbcard
  have hℓR : (D2 / (δ / 2)) ^ K2 ≤ (ℓ : ℝ) :=
    (pow_le_pow_left₀ (by positivity) hYD2 _).trans hℓbig
  have hFc := hR ℓ (δ / 2) ((q1 : ℝ) * ε) F S' hFdeg (by positivity) (by linarith) hq1εpos
    (filter_subset _ _) hcard' hℓR hFsmall
  -- Step 6: back to the original coefficients
  have hbL : |(((b : ℤ)) : ℝ)| ≤ (L : ℝ) := by
    rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
    exact_mod_cast (by omega : b ≤ L)
  have hℓLr : (ℓ : ℝ) ≤ L := by exact_mod_cast hℓL
  have hback := ib_abs_back h f hfdeg (b : ℤ) 1 1 le_rfl
    ((D2 / (δ / 2)) ^ K2 * ((q1 : ℝ) * ε)) ℓ L (by positivity) hℓpos hℓLr hbL
    (fun i hi1 hih => by
      have := hFc i hi1 hih
      simp only [Nat.cast_one, one_mul]
      rw [mul_div_assoc] at this
      rw [mul_div_assoc]
      exact this)
  refine ⟨q1, hq11, hq1Y.trans (hYK K1 (by rw [hK]; exact ib_exp_lin K1 K2 h _ (by omega))), ?_⟩
  intro j hj1 hjh
  have hb := hback j hj1 hjh
  have hfj : f.coeff j = η j := by
    rw [hf, coeff_add, coeff_C, if_neg (by omega), add_zero, hgp, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [sum_ite_eq]; simp [mem_range]; omega
  simp only [Nat.cast_one, one_pow, mul_one, one_mul, Nat.cast_mul, Nat.cast_pow] at hb
  rw [hfj] at hb
  have hd : dist1 ((q1 : ℝ) * p.coeff j) ≤ |η j| := by
    simp only [hη, if_neg (show j ≠ 0 by omega)]
    exact le_refl _
  refine hd.trans (hb.trans ?_)
  -- numeric bound
  have h4 : ((h : ℝ) + 1) * 2 ^ h * 2 ^ h ≤ Y ^ (h + 1) := by
    have hb4 : (4 : ℝ) * (h + 1) ≤ Y := by nlinarith
    have h1 : ((h : ℝ) + 1) * 2 ^ h * 2 ^ h = (h + 1) * 4 ^ h := by
      rw [mul_assoc, ← mul_pow]; norm_num
    rw [h1]
    calc ((h : ℝ) + 1) * 4 ^ h ≤ (h + 1) ^ (h + 1) * 4 ^ (h + 1) := by
          apply mul_le_mul _ (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
            (by positivity)
          calc ((h : ℝ) + 1) = (h + 1) ^ 1 := (pow_one _).symm
            _ ≤ (h + 1) ^ (h + 1) := pow_le_pow_right₀ (by linarith) (by omega)
      _ = (4 * (h + 1)) ^ (h + 1) := by rw [mul_pow]; ring
      _ ≤ Y ^ (h + 1) := pow_le_pow_left₀ (by positivity) hb4 _
  have hB2 : (D2 / (δ / 2)) ^ K2 ≤ Y ^ K2 := pow_le_pow_left₀ (by positivity) hYD2 _
  calc ((h : ℝ) + 1) * 2 ^ h * ((D2 / (δ / 2)) ^ K2 * ((q1 : ℝ) * ε)) * ((L : ℝ) / ℓ) ^ h
        / (L : ℝ) ^ j
      ≤ ((h : ℝ) + 1) * 2 ^ h * (Y ^ K2 * (Y ^ K1 * ε)) * (2 * Y ^ (K1 + 1)) ^ h
        / (L : ℝ) ^ j := by
        gcongr
        exact hLℓ.trans (by linarith)
    _ = (((h : ℝ) + 1) * 2 ^ h * 2 ^ h) * (Y ^ K2 * Y ^ K1 * (Y ^ (K1 + 1)) ^ h) * ε
        / (L : ℝ) ^ j := by ring
    _ ≤ Y ^ (h + 1) * (Y ^ K2 * Y ^ K1 * (Y ^ (K1 + 1)) ^ h) * ε / (L : ℝ) ^ j := by
        gcongr
    _ = Y ^ (h + 1 + (K2 + (K1 + (K1 + 1) * h))) * ε / (L : ℝ) ^ j := by
        rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]; ring
    _ ≤ Y ^ K * ε / (L : ℝ) ^ j :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (ib_pow_mono Y hY1 (by rw [hK]; exact ib_exp1 K1 K2 h)) hε0.le) (by positivity)

/-! ### one-variable tools on shifted intervals, polynomial form -/

lemma ib_sum_Ico_shift (a : ℤ) (L : ℕ) (p : ℝ[X]) :
    ∑ y ∈ Finset.Ico a (a + L), Spec.e (p.eval (y : ℝ))
      = ∑ t ∈ range L, Spec.e ((p.comp (C ((a : ℤ) : ℝ) + C ((1 : ℕ) : ℝ) * X)).eval (t : ℝ)) := by
  rw [wi_sum_Ico_int a L (fun y : ℤ => Spec.e (p.eval (y : ℝ)))]
  refine sum_congr rfl (fun t _ => ?_)
  rw [eval_comp]; simp

/-- one variable, shifted interval, common multiplier for all coefficients. -/
lemma ib_one_shift (h : ℕ) (A : ℝ) (hA : 0 ≤ A) : ∃ D : ℝ, ∃ K : ℕ, 1 ≤ D ∧
    ∀ (L : ℕ) (a : ℤ) (T : ℝ) (p : ℝ[X]), p.natDegree ≤ h → 2 ≤ T → (D * T) ^ K ≤ L →
      |(a : ℝ)| ≤ A * L →
      (L : ℝ) / T ≤ ‖∑ y ∈ Finset.Ico a (a + L), Spec.e (p.eval (y : ℝ))‖ →
      ∃ Q : ℕ, 1 ≤ Q ∧ (Q : ℝ) ≤ (D * T) ^ K ∧
        ∀ j, 1 ≤ j → j ≤ h → dist1 (Q * p.coeff j) ≤ (D * T) ^ K / (L : ℝ) ^ j := by
  obtain ⟨D0, K0, hD0, hAll⟩ := allp_all h
  set c0 : ℝ := (h + 1) * 2 ^ h * (A + 1) ^ h with hc0
  have hc01 : 1 ≤ c0 := by
    rw [hc0]
    have h1 : (1 : ℝ) ≤ (h + 1) := by have : (0:ℝ) ≤ h := Nat.cast_nonneg h; linarith
    have h2 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (A + 1) ^ h := one_le_pow₀ (by linarith)
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  refine ⟨c0 * D0, K0 + 1, by nlinarith, ?_⟩
  intro L a T p hp hT hL haL hS
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hZ1 : 1 ≤ c0 * D0 * T :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc01 hD0) hT1
  have hDTle : D0 * T ≤ c0 * D0 * T := by
    have := mul_le_mul_of_nonneg_right hc01 (by positivity : (0:ℝ) ≤ D0 * T)
    linarith [mul_assoc c0 D0 T]
  have hc0le : c0 ≤ c0 * D0 * T := by
    calc c0 = c0 * 1 * 1 := by ring
      _ ≤ c0 * D0 * T := by gcongr
  have hDT : (D0 * T) ^ K0 ≤ (c0 * D0 * T) ^ (K0 + 1) := by
    refine (pow_le_pow_left₀ (by positivity) hDTle K0).trans
      (pow_le_pow_right₀ hZ1 (by omega))
  set R := p.comp (C ((a : ℤ) : ℝ) + C ((1 : ℕ) : ℝ) * X) with hR
  have hRdeg : R.natDegree ≤ h := ib_comp_deg h p hp _ _
  rw [ib_sum_Ico_shift] at hS
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL
  obtain ⟨Q, hQ1, hQb, hQd⟩ := hAll L T R hRdeg hT (hDT.trans hL) hS
  refine ⟨Q, hQ1, hQb.trans hDT, ?_⟩
  intro j hj1 hjh
  have hback := ib_affine_back h p hp a 1 Q (le_refl _) ((D0 * T) ^ K0) L
    ((A + 1) * L) (by positivity) hLpos (by nlinarith) (by nlinarith)
    (fun i hi1 hih => hQd i hi1 hih) j hj1 hjh
  have e1 : ((Q * 1 ^ h : ℕ) : ℝ) = Q := by simp
  rw [e1] at hback
  refine hback.trans ?_
  have hAj : (1 : ℝ) ≤ (A + 1) ^ j := one_le_pow₀ (by linarith)
  have e2 : ((h : ℝ) + 1) * 2 ^ h * ((1 : ℕ) : ℝ) ^ h * (D0 * T) ^ K0 * ((A + 1) * L / L) ^ h
      / ((A + 1) * L) ^ j
      = c0 * (D0 * T) ^ K0 / ((A + 1) ^ j * (L : ℝ) ^ j) := by
    rw [mul_div_assoc ((A + 1)), div_self hLpos.ne', mul_one, mul_pow (A + 1) (L : ℝ) j, hc0]
    push_cast; ring
  rw [e2]
  calc c0 * (D0 * T) ^ K0 / ((A + 1) ^ j * (L : ℝ) ^ j)
      ≤ c0 * (D0 * T) ^ K0 / (1 * (L : ℝ) ^ j) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hAj (by positivity)
    _ ≤ (c0 * D0 * T) ^ (K0 + 1) / (L : ℝ) ^ j := by
        rw [one_mul]
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [pow_succ]
        calc c0 * (D0 * T) ^ K0 ≤ (c0 * D0 * T) ^ K0 * c0 := by
              rw [mul_comm c0]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
                hDTle K0) (by linarith)
          _ ≤ (c0 * D0 * T) ^ K0 * (c0 * D0 * T) :=
              mul_le_mul_of_nonneg_left hc0le (by positivity)

/-- scaled hits on a shifted interval, all coefficients including the constant one. -/
lemma ib_hits_shift (h : ℕ) (A : ℝ) (hA : 0 ≤ A) : ∃ D : ℝ, ∃ K : ℕ, 1 ≤ D ∧
    ∀ (L : ℕ) (a : ℤ) (δ ε : ℝ) (p : ℝ[X]) (G : Finset ℤ), p.natDegree ≤ h → 0 < δ → δ ≤ 1 →
      0 < ε → (D / δ) ^ K * ε ≤ 1 → G ⊆ Finset.Ico a (a + L) → δ * L ≤ G.card →
      (D / δ) ^ K ≤ L → |(a : ℝ)| ≤ A * L →
      (∀ y ∈ G, dist1 (p.eval (y : ℝ)) ≤ ε) →
      ∃ Q : ℕ, 1 ≤ Q ∧ (Q : ℝ) ≤ (D / δ) ^ K ∧
        ∀ j, j ≤ h → dist1 (Q * p.coeff j) ≤ (D / δ) ^ K * ε / (L : ℝ) ^ j := by
  obtain ⟨D0, K0, hD0, hH⟩ := ib_hits_scaled h
  set c0 : ℝ := 2 * (h + 1) ^ 2 * 2 ^ h * (A + 1) ^ (2 * h) with hc0
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hc01 : 1 ≤ c0 := by
    rw [hc0]
    have h1 : (1 : ℝ) ≤ 2 * (h + 1) ^ 2 := by nlinarith
    have h2 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (A + 1) ^ (2 * h) := one_le_pow₀ (by linarith)
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  refine ⟨c0 * D0, K0 + 1, by nlinarith, ?_⟩
  intro L a δ ε p G hp hδ0 hδ1 hε0 hsmall hG hcard hL haL hhit
  have hY0 : (1 : ℝ) ≤ D0 / δ := by rw [le_div_iff₀ hδ0]; linarith
  have hYY : D0 / δ ≤ c0 * D0 / δ := by
    apply div_le_div_of_nonneg_right _ hδ0.le; nlinarith
  have hY1 : (1 : ℝ) ≤ c0 * D0 / δ := hY0.trans hYY
  have hpw : (D0 / δ) ^ K0 ≤ (c0 * D0 / δ) ^ (K0 + 1) :=
    (pow_le_pow_left₀ (by positivity) hYY K0).trans (pow_le_pow_right₀ hY1 (by omega))
  set R := p.comp (C ((a : ℤ) : ℝ) + C ((1 : ℕ) : ℝ) * X) with hR
  have hRdeg : R.natDegree ≤ h := ib_comp_deg h p hp _ _
  set S : Finset ℕ := (range L).filter (fun t => a + (t : ℤ) ∈ G) with hS
  have hSsub : S ⊆ range L := filter_subset _ _
  have hScard : G.card ≤ S.card := by
    apply card_le_card_of_injOn (fun y : ℤ => (y - a).toNat)
    · intro y hy
      have := mem_Ico.mp (hG hy)
      simp only [coe_filter, Set.mem_setOf_eq, hS, mem_range]
      refine ⟨by omega, ?_⟩
      have : a + (((y - a).toNat : ℕ) : ℤ) = y := by omega
      rw [this]; exact hy
    · intro y hy y' hy' he
      have h1 := mem_Ico.mp (hG hy)
      have h2 := mem_Ico.mp (hG hy')
      simp only at he
      omega
  have hReval : ∀ t : ℕ, R.eval (t : ℝ) = p.eval (((a + t : ℤ)) : ℝ) := by
    intro t; rw [hR, eval_comp]; simp
  have hhitR : ∀ t ∈ S, dist1 (R.eval (t : ℝ)) ≤ ε := by
    intro t ht
    rw [hReval]; exact hhit _ (mem_filter.mp ht).2
  have hsmall' : (D0 / δ) ^ K0 * ε ≤ 1 :=
    (mul_le_mul_of_nonneg_right hpw hε0.le).trans hsmall
  obtain ⟨Q, hQ1, hQb, hQd⟩ := hH L δ ε R S hRdeg hδ0 hδ1 hε0 hsmall' hSsub
    (hcard.trans (by exact_mod_cast hScard)) (hpw.trans hL) hhitR
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL
  refine ⟨Q, hQ1, hQb.trans hpw, ?_⟩
  set B := (D0 / δ) ^ K0 with hB
  -- coefficients j ≥ 1
  have hpos : ∀ j, 1 ≤ j → j ≤ h →
      dist1 ((Q : ℝ) * p.coeff j) ≤ (h + 1) * 2 ^ h * (A + 1) ^ h * B * ε / (L : ℝ) ^ j := by
    intro j hj1 hjh
    have hback := ib_affine_back h p hp a 1 Q (le_refl _) (B * ε) L
      ((A + 1) * L) (by positivity) hLpos (by nlinarith) (by nlinarith)
      (fun i hi1 hih => hQd i hi1 hih) j hj1 hjh
    have e1 : ((Q * 1 ^ h : ℕ) : ℝ) = Q := by simp
    rw [e1] at hback
    refine hback.trans ?_
    have hAj : (1 : ℝ) ≤ (A + 1) ^ j := one_le_pow₀ (by linarith)
    have e2 : ((h : ℝ) + 1) * 2 ^ h * ((1 : ℕ) : ℝ) ^ h * (B * ε) * ((A + 1) * L / L) ^ h
        / ((A + 1) * L) ^ j
        = (h + 1) * 2 ^ h * (A + 1) ^ h * B * ε / ((A + 1) ^ j * (L : ℝ) ^ j) := by
      have hAL : (A + 1) * (L : ℝ) / L = A + 1 := by field_simp
      rw [hAL, mul_pow (A + 1) (L : ℝ) j]
      push_cast; ring
    rw [e2]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    calc (L : ℝ) ^ j = 1 * (L : ℝ) ^ j := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hAj (by positivity)
  have hc0B : c0 * B ≤ (c0 * D0 / δ) ^ (K0 + 1) := by
    rw [pow_succ, mul_comm c0 B]
    apply mul_le_mul (pow_le_pow_left₀ (by positivity) hYY K0) _ (by linarith) (by positivity)
    rw [le_div_iff₀ hδ0]; nlinarith
  have hA1 : (1 : ℝ) ≤ A + 1 := by linarith
  have hk1 : ((h : ℝ) + 1) * 2 ^ h * (A + 1) ^ h ≤ c0 := by
    rw [hc0]
    have : (A + 1) ^ h ≤ (A + 1) ^ (2 * h) := pow_le_pow_right₀ hA1 (by omega)
    have h2 : (h : ℝ) + 1 ≤ 2 * (h + 1) ^ 2 := by nlinarith
    calc ((h : ℝ) + 1) * 2 ^ h * (A + 1) ^ h ≤ (2 * (h + 1) ^ 2) * 2 ^ h * (A + 1) ^ (2 * h) := by
          gcongr
      _ = _ := by ring
  intro j hjh
  have hfinal : c0 * B * ε / (L : ℝ) ^ j ≤ (c0 * D0 / δ) ^ (K0 + 1) * ε / (L : ℝ) ^ j := by
    gcongr
  refine le_trans ?_ hfinal
  rcases Nat.eq_zero_or_pos j with hj0 | hjpos
  · subst hj0
    -- constant coefficient via one point of G
    have hGne : G.Nonempty := by
      rw [← card_pos]
      have : (0 : ℝ) < G.card := lt_of_lt_of_le (by positivity) hcard
      exact_mod_cast this
    obtain ⟨y, hy⟩ := hGne
    have hyb := mem_Ico.mp (hG hy)
    have hyabs : |(y : ℝ)| ≤ (A + 1) * L := by
      have h1 : (a : ℝ) ≤ y := by exact_mod_cast hyb.1
      have h2 : (y : ℝ) < a + L := by exact_mod_cast hyb.2
      have := abs_le.mp haL
      rw [abs_le]; constructor <;> nlinarith
    have hev : (Q : ℝ) * p.coeff 0 = (Q : ℝ) * p.eval (y : ℝ) -
        ∑ i ∈ range h, (((y ^ (i + 1) : ℤ)) : ℝ) * ((Q : ℝ) * p.coeff (i + 1)) := by
      rw [eval_eq_sum_range' (n := h + 1) (by omega), sum_range_succ']
      push_cast
      rw [mul_add, mul_sum]
      have : ∑ i ∈ range h, (Q : ℝ) * (p.coeff (i + 1) * (y : ℝ) ^ (i + 1))
          = ∑ i ∈ range h, (y : ℝ) ^ (i + 1) * ((Q : ℝ) * p.coeff (i + 1)) :=
        sum_congr rfl (fun i _ => by ring)
      rw [this]; ring
    rw [hev]
    refine (wi_dist1_sub_le _ _).trans ?_
    have h1 : dist1 ((Q : ℝ) * p.eval (y : ℝ)) ≤ B * ε :=
      (ib_dist1_natmul _ _).trans (mul_le_mul hQb (hhit y hy) (wi_dist1_nonneg _) (by positivity))
    have h2 : dist1 (∑ i ∈ range h, (((y ^ (i + 1) : ℤ)) : ℝ) * ((Q : ℝ) * p.coeff (i + 1)))
        ≤ h * (((h : ℝ) + 1) * 2 ^ h * (A + 1) ^ (2 * h) * B * ε) := by
      refine (ib_dist1_sum_le _ _).trans ?_
      have : ∀ i ∈ range h, dist1 ((((y ^ (i + 1) : ℤ)) : ℝ) * ((Q : ℝ) * p.coeff (i + 1)))
          ≤ ((h : ℝ) + 1) * 2 ^ h * (A + 1) ^ (2 * h) * B * ε := by
        intro i hi
        have hi' := mem_range.mp hi
        refine (ib_dist1_intmul _ _).trans ?_
        have hp1 := hpos (i + 1) (by omega) (by omega)
        push_cast
        rw [abs_pow]
        have hyp : |(y : ℝ)| ^ (i + 1) ≤ ((A + 1) * L) ^ (i + 1) :=
          pow_le_pow_left₀ (abs_nonneg _) hyabs _
        calc |(y : ℝ)| ^ (i + 1) * dist1 ((Q : ℝ) * p.coeff (i + 1))
            ≤ ((A + 1) * L) ^ (i + 1) * ((h + 1) * 2 ^ h * (A + 1) ^ h * B * ε
                / (L : ℝ) ^ (i + 1)) :=
              mul_le_mul hyp hp1 (wi_dist1_nonneg _) (by positivity)
          _ = (h + 1) * 2 ^ h * ((A + 1) ^ h * (A + 1) ^ (i + 1)) * B * ε := by
              rw [mul_pow]; field_simp
          _ ≤ (h + 1) * 2 ^ h * (A + 1) ^ (2 * h) * B * ε := by
              have : (A + 1) ^ h * (A + 1) ^ (i + 1) ≤ (A + 1) ^ (2 * h) := by
                rw [← pow_add]; exact pow_le_pow_right₀ hA1 (by omega)
              gcongr
      calc ∑ i ∈ range h, dist1 _ ≤ ∑ i ∈ range h, (((h : ℝ) + 1) * 2 ^ h * (A + 1) ^ (2 * h) * B * ε) :=
            sum_le_sum this
        _ = h * (((h : ℝ) + 1) * 2 ^ h * (A + 1) ^ (2 * h) * B * ε) := by simp
    simp only [pow_zero, div_one]
    have hBε : 0 ≤ B * ε := by positivity
    have hP : 0 ≤ 2 ^ h * (A + 1) ^ (2 * h) * B * ε := by positivity
    have : B * ε + h * (((h : ℝ) + 1) * 2 ^ h * (A + 1) ^ (2 * h) * B * ε) ≤ c0 * B * ε := by
      rw [hc0]
      have h1 : 1 ≤ 2 ^ h * (A + 1) ^ (2 * h) := one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by norm_num)) (one_le_pow₀ hA1)
      set X := 2 ^ h * (A + 1) ^ (2 * h) * B * ε with hX
      have hX0 : 0 ≤ X := by positivity
      have h3 : B * ε ≤ X := by
        have := mul_le_mul_of_nonneg_right h1 hBε
        rw [hX]; linarith [show 2 ^ h * (A + 1) ^ (2 * h) * B * ε
          = 2 ^ h * (A + 1) ^ (2 * h) * (B * ε) by ring]
      have h4 : 1 + (h : ℝ) * ((h : ℝ) + 1) ≤ 2 * (h + 1) ^ 2 := by nlinarith
      calc B * ε + h * (((h : ℝ) + 1) * 2 ^ h * (A + 1) ^ (2 * h) * B * ε)
          = B * ε + ((h : ℝ) * ((h : ℝ) + 1)) * X := by rw [hX]; ring
        _ ≤ X + ((h : ℝ) * ((h : ℝ) + 1)) * X := by linarith
        _ = (1 + (h : ℝ) * ((h : ℝ) + 1)) * X := by ring
        _ ≤ (2 * (h + 1) ^ 2) * X := mul_le_mul_of_nonneg_right h4 hX0
        _ = 2 * ((h : ℝ) + 1) ^ 2 * 2 ^ h * (A + 1) ^ (2 * h) * B * ε := by rw [hX]; ring
    linarith
  · have := hpos j hjpos hjh
    refine this.trans ?_
    gcongr

/-! ### several variables: generic bookkeeping -/

lemma ib_sum_pi_succ {α M : Type*} [AddCommMonoid M] {r : ℕ} (s : Fin (r + 1) → Finset α)
    (f : (Fin (r + 1) → α) → M) :
    ∑ x ∈ Fintype.piFinset s, f x
      = ∑ y ∈ s 0, ∑ x' ∈ Fintype.piFinset (fun i : Fin r => s i.succ), f (Fin.cons y x') := by
  rw [← sum_product']
  apply sum_nbij' (fun x => (x 0, Fin.tail x)) (fun p => Fin.cons p.1 p.2)
  · intro x hx
    simp only [mem_coe, Fintype.mem_piFinset] at hx
    simp only [mem_coe, mem_product, Fintype.mem_piFinset]
    exact ⟨hx 0, fun i => hx i.succ⟩
  · intro p hp
    simp only [mem_coe, mem_product, Fintype.mem_piFinset] at hp ⊢
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hp.1
    · simpa using hp.2 i
  · intro x _; simp
  · intro p _; simp
  · intro x _; simp

lemma ib_phase_split {r : ℕ} (h : ℕ) (c : (Fin (r + 1) → ℕ) → ℝ) (y : ℤ) (x' : Fin r → ℤ) :
    ∑ v ∈ Fintype.piFinset (fun _ : Fin (r + 1) => range (h + 1)),
        c v * ∏ i, (((Fin.cons y x' : Fin (r + 1) → ℤ) i : ℝ)) ^ (v i)
      = ∑ w ∈ Fintype.piFinset (fun _ : Fin r => range (h + 1)),
          (∑ j ∈ range (h + 1), c (Fin.cons j w) * (y : ℝ) ^ j) * ∏ i, ((x' i : ℝ)) ^ (w i) := by
  rw [ib_sum_pi_succ, sum_comm]
  refine sum_congr rfl (fun w _ => ?_)
  rw [sum_mul]
  refine sum_congr rfl (fun j _ => ?_)
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

lemma ib_phase_split' {r : ℕ} (h : ℕ) (c : (Fin (r + 1) → ℕ) → ℝ) (y : ℤ) (x' : Fin r → ℤ) :
    ∑ v ∈ Fintype.piFinset (fun _ : Fin (r + 1) => range (h + 1)),
        c v * ∏ i, (((Fin.cons y x' : Fin (r + 1) → ℤ) i : ℝ)) ^ (v i)
      = ∑ j ∈ range (h + 1),
          (∑ w ∈ Fintype.piFinset (fun _ : Fin r => range (h + 1)),
            c (Fin.cons j w) * ∏ i, ((x' i : ℝ)) ^ (w i)) * (y : ℝ) ^ j := by
  rw [ib_sum_pi_succ]
  refine sum_congr rfl (fun j _ => ?_)
  rw [sum_mul]
  refine sum_congr rfl (fun w _ => ?_)
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

/-- many rich fibres. -/
lemma ib_rich {β : Type*} (Y : Finset β) (g : β → ℂ) (M T : ℝ) (hM : 0 < M) (hT : 0 < T)
    (hg : ∀ y ∈ Y, ‖g y‖ ≤ M) (hS : (Y.card : ℝ) * M / T ≤ ‖∑ y ∈ Y, g y‖) :
    (Y.card : ℝ) / (2 * T) ≤ ((Y.filter (fun y => M / (2 * T) ≤ ‖g y‖)).card : ℝ) := by
  classical
  set R := Y.filter (fun y => M / (2 * T) ≤ ‖g y‖) with hR
  have h1 : ‖∑ y ∈ Y, g y‖ ≤ R.card * M + Y.card * (M / (2 * T)) := by
    refine (norm_sum_le _ _).trans ?_
    rw [← sum_filter_add_sum_filter_not Y (fun y => M / (2 * T) ≤ ‖g y‖)]
    apply add_le_add
    · calc ∑ y ∈ R, ‖g y‖ ≤ ∑ y ∈ R, M := sum_le_sum (fun y hy => hg y (mem_filter.mp hy).1)
        _ = R.card * M := by simp
    · calc ∑ y ∈ Y.filter (fun y => ¬ M / (2 * T) ≤ ‖g y‖), ‖g y‖
          ≤ ∑ y ∈ Y.filter (fun y => ¬ M / (2 * T) ≤ ‖g y‖), M / (2 * T) :=
            sum_le_sum (fun y hy => (not_le.mp (mem_filter.mp hy).2).le)
        _ = ((Y.filter (fun y => ¬ M / (2 * T) ≤ ‖g y‖)).card : ℝ) * (M / (2 * T)) := by simp
        _ ≤ Y.card * (M / (2 * T)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast card_filter_le _ _
  have h2 : (Y.card : ℝ) * M / T = 2 * (Y.card * (M / (2 * T))) := by field_simp
  have h3 : (Y.card : ℝ) * (M / (2 * T)) ≤ R.card * M := by linarith
  have h4 : (Y.card : ℝ) / (2 * T) * M ≤ R.card * M := by
    calc (Y.card : ℝ) / (2 * T) * M = Y.card * (M / (2 * T)) := by ring
      _ ≤ _ := h3
  exact le_of_mul_le_mul_right h4 hM

/-- one large fibre. -/
lemma ib_exists_large {β : Type*} (Y : Finset β) (g : β → ℂ) (m : ℝ)
    (hS : (Y.card : ℝ) * m ≤ ‖∑ y ∈ Y, g y‖) (hY : Y.Nonempty) :
    ∃ y ∈ Y, m ≤ ‖g y‖ := by
  by_contra hcon
  push Not at hcon
  have : ‖∑ y ∈ Y, g y‖ < Y.card * m := by
    calc ‖∑ y ∈ Y, g y‖ ≤ ∑ y ∈ Y, ‖g y‖ := norm_sum_le _ _
      _ < ∑ y ∈ Y, m := sum_lt_sum_of_nonempty hY hcon
      _ = Y.card * m := by simp
  linarith

/-- pigeonhole for the multipliers. -/
lemma ib_pigeon_mult {β : Type*} (Y : Finset β) (P : β → ℕ → Prop) [∀ y q, Decidable (P y q)]
    (E : ℝ) (hE : 1 ≤ E) (hP : ∀ y ∈ Y, ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ E ∧ P y q) :
    ∃ q0 : ℕ, 1 ≤ q0 ∧ (q0 : ℝ) ≤ E ∧ (Y.card : ℝ) / E ≤ ((Y.filter (fun y => P y q0)).card : ℝ) := by
  classical
  set N0 := ⌊E⌋₊ with hN0
  have hN0E : (N0 : ℝ) ≤ E := Nat.floor_le (by linarith)
  have hN01 : 1 ≤ N0 := Nat.le_floor (by exact_mod_cast hE)
  by_contra hcon
  push Not at hcon
  have hsub : Y ⊆ (Icc 1 N0).biUnion (fun q => Y.filter (fun y => P y q)) := by
    intro y hy
    obtain ⟨q, hq1, hqE, hPq⟩ := hP y hy
    rw [mem_biUnion]
    refine ⟨q, ?_, mem_filter.mpr ⟨hy, hPq⟩⟩
    rw [mem_Icc]; exact ⟨hq1, Nat.le_floor hqE⟩
  have hc := (card_le_card hsub).trans card_biUnion_le
  have : (Y.card : ℝ) < Y.card := by
    calc (Y.card : ℝ) ≤ ((∑ q ∈ Icc 1 N0, (Y.filter (fun y => P y q)).card : ℕ) : ℝ) := by
          exact_mod_cast hc
      _ = ∑ q ∈ Icc 1 N0, ((Y.filter (fun y => P y q)).card : ℝ) := by push_cast; rfl
      _ < ∑ q ∈ Icc 1 N0, (Y.card : ℝ) / E := by
          apply sum_lt_sum_of_nonempty ⟨1, by simp; omega⟩
          intro q hq
          have hq' := mem_Icc.mp hq
          exact hcon q hq'.1 ((Nat.cast_le.mpr hq'.2).trans hN0E)
      _ = N0 * ((Y.card : ℝ) / E) := by simp
      _ ≤ E * ((Y.card : ℝ) / E) := by
          apply mul_le_mul_of_nonneg_right hN0E (by positivity)
      _ = Y.card := by field_simp
  linarith

lemma ib_prod_inv_le {r : ℕ} (L : Fin r → ℕ) (Λ : ℝ) (hΛ : 1 ≤ Λ) (hL : ∀ i, Λ ≤ L i)
    (v : Fin r → ℕ) (hv : v ≠ 0) : ∏ i, ((L i : ℝ) ^ (v i))⁻¹ ≤ 1 / Λ := by
  obtain ⟨i0, hi0⟩ : ∃ i0, v i0 ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hv (funext hcon)
  have hge : ∀ i, (1 : ℝ) ≤ (L i : ℝ) ^ (v i) := fun i => one_le_pow₀ (hΛ.trans (hL i))
  rw [prod_inv_distrib, ← one_div]
  have hpos : (0 : ℝ) < ∏ i, (L i : ℝ) ^ (v i) := prod_pos (fun i _ => by linarith [hge i])
  apply div_le_div_of_nonneg_left (by norm_num) (by linarith) _
  calc Λ ≤ (L i0 : ℝ) := hL i0
    _ ≤ (L i0 : ℝ) ^ (v i0) := by
        calc (L i0 : ℝ) = (L i0 : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ _ := pow_le_pow_right₀ (hΛ.trans (hL i0)) (by omega)
    _ ≤ ∏ i, (L i : ℝ) ^ (v i) := by
        rw [← mul_prod_erase univ (fun i => (L i : ℝ) ^ (v i)) (mem_univ i0)]
        have : (1 : ℝ) ≤ ∏ i ∈ univ.erase i0, (L i : ℝ) ^ (v i) :=
          one_le_prod₀ (fun i _ => hge i)
        nlinarith [hge i0]

lemma ib_card_Ico (a : ℤ) (L : ℕ) : (Finset.Ico a (a + L)).card = L := by simp

lemma ib_abs_le_of_mem (a : ℤ) (L : ℕ) (A : ℝ) (haL : |(a : ℝ)| ≤ A * L) (y : ℤ)
    (hy : y ∈ Finset.Ico a (a + L)) : |(y : ℝ)| ≤ (A + 1) * L := by
  have hyb := mem_Ico.mp hy
  have h1 : (a : ℝ) ≤ y := by exact_mod_cast hyb.1
  have h2 : (y : ℝ) < a + L := by exact_mod_cast hyb.2
  have := abs_le.mp haL
  rw [abs_le]; constructor <;> nlinarith

/-- monomial size on a box. -/
lemma ib_monomial_le {r : ℕ} (L : Fin r → ℕ) (x : Fin r → ℤ) (A : ℝ) (hA : 0 ≤ A)
    (hL : ∀ i, 1 ≤ L i) (hx : ∀ i, |(x i : ℝ)| ≤ (A + 1) * L i) (w : Fin r → ℕ) (h : ℕ)
    (hw : ∀ i, w i ≤ h) :
    |∏ i, ((x i : ℝ)) ^ (w i)| * ∏ i, ((L i : ℝ) ^ (w i))⁻¹ ≤ (A + 1) ^ (h * r) := by
  rw [abs_prod, ← prod_mul_distrib]
  have hA1 : (1 : ℝ) ≤ A + 1 := by linarith
  calc ∏ i, |(x i : ℝ) ^ (w i)| * ((L i : ℝ) ^ (w i))⁻¹ ≤ ∏ _i : Fin r, (A + 1) ^ h := by
        apply prod_le_prod₀ (fun i _ => by positivity)
        intro i _
        have hLi : (0 : ℝ) < L i := by exact_mod_cast hL i
        rw [abs_pow, ← div_eq_mul_inv, ← div_pow]
        calc (|(x i : ℝ)| / L i) ^ (w i) ≤ (A + 1) ^ (w i) := by
              apply pow_le_pow_left₀ (by positivity)
              rw [div_le_iff₀ hLi]; exact hx i
          _ ≤ (A + 1) ^ h := pow_le_pow_right₀ hA1 (hw i)
    _ = (A + 1) ^ (h * r) := by rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul]

/-! ### several variables: the induction -/

/-- internal several-variable statement, common multiplier. -/
def BoxI (r h : ℕ) (A : ℝ) : Prop :=
  ∃ D : ℝ, ∃ K : ℕ, 1 ≤ D ∧ ∀ (L : Fin r → ℕ) (a : Fin r → ℤ) (T : ℝ)
    (c : (Fin r → ℕ) → ℝ), 2 ≤ T → (∀ i, (D * T) ^ K ≤ L i) → (∀ i, |(a i : ℝ)| ≤ A * L i) →
    (∏ i, (L i : ℝ)) / T ≤
      ‖∑ x ∈ Fintype.piFinset (fun i => Finset.Ico (a i) (a i + L i)),
          Spec.e (∑ v ∈ Fintype.piFinset (fun _ : Fin r => Finset.range (h + 1)),
            c v * ∏ i, ((x i : ℝ)) ^ (v i))‖ →
    ∃ Q : ℕ, 1 ≤ Q ∧ (Q : ℝ) ≤ (D * T) ^ K ∧
      ∀ v : Fin r → ℕ, (∀ i, v i ≤ h) → v ≠ 0 →
        dist1 (Q * c v) ≤ (D * T) ^ K * ∏ i, ((L i : ℝ) ^ (v i))⁻¹

lemma boxi_zero (h : ℕ) (A : ℝ) : BoxI 0 h A := by
  refine ⟨1, 0, le_rfl, ?_⟩
  intro L a T c _ _ _ _
  refine ⟨1, le_rfl, by simp, ?_⟩
  intro v _ hv
  exact absurd (funext (fun i => Fin.elim0 i)) hv

set_option maxHeartbeats 8000000 in
lemma boxi_succ (r h : ℕ) (A : ℝ) (hA : 0 ≤ A) (IH : BoxI r h A) : BoxI (r + 1) h A := by
  classical
  obtain ⟨D1, K1, hD1, hI⟩ := IH
  obtain ⟨D2, K2, hD2, hO⟩ := ib_one_shift h A hA
  obtain ⟨D3, K3, hD3, hH⟩ := ib_hits_shift h A hA
  obtain ⟨NW, hNW⟩ : ∃ NW : ℕ, NW = (h + 1) ^ r := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = (K1 + 1) * K3 := ⟨_, rfl⟩
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hA1 : (1 : ℝ) ≤ A + 1 := by linarith
  set D : ℝ := 4 * (A + 1) * (h + 1) * D1 * D2 * D3 with hD
  have hD4 : 4 * (A + 1) * (h + 1) ≤ D := by
    rw [hD]
    have h1 : (1 : ℝ) ≤ D1 * D2 * D3 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD1 hD2) hD3
    have h2 : 0 ≤ 4 * (A + 1) * (h + 1) := by positivity
    have := mul_le_mul_of_nonneg_left h1 h2
    linarith [show 4 * (A + 1) * (h + 1) * D1 * D2 * D3 = 4 * (A + 1) * (h + 1) * (D1 * D2 * D3)
      by ring]
  have hDi : ∀ Di : ℝ, 1 ≤ Di → (Di = D1 ∨ Di = D2 ∨ Di = D3) → 4 * Di ≤ D := by
    intro Di hDi1 hcase
    have hpos : (0 : ℝ) ≤ 4 * (A + 1) * (h + 1) := by positivity
    have h4 : (4 : ℝ) ≤ 4 * (A + 1) * (h + 1) := by nlinarith
    rcases hcase with e | e | e <;> subst e <;> rw [hD]
    · have : 1 ≤ D2 * D3 := one_le_mul_of_one_le_of_one_le hD2 hD3
      have e2 : 4 * (A + 1) * (h + 1) * Di * D2 * D3 = (4 * (A + 1) * (h + 1)) * (D2 * D3) * Di := by
        ring
      rw [e2]
      have : 4 ≤ (4 * (A + 1) * (h + 1)) * (D2 * D3) := by nlinarith
      nlinarith
    · have : 1 ≤ D1 * D3 := one_le_mul_of_one_le_of_one_le hD1 hD3
      have e2 : 4 * (A + 1) * (h + 1) * D1 * Di * D3 = (4 * (A + 1) * (h + 1)) * (D1 * D3) * Di := by
        ring
      rw [e2]
      have : 4 ≤ (4 * (A + 1) * (h + 1)) * (D1 * D3) := by nlinarith
      nlinarith
    · have : 1 ≤ D1 * D2 := one_le_mul_of_one_le_of_one_le hD1 hD2
      have e2 : 4 * (A + 1) * (h + 1) * D1 * D2 * Di = (4 * (A + 1) * (h + 1)) * (D1 * D2) * Di := by
        ring
      rw [e2]
      have : 4 ≤ (4 * (A + 1) * (h + 1)) * (D1 * D2) := by nlinarith
      nlinarith
  have hD1' : 1 ≤ D := by nlinarith
  refine ⟨D, b * NW + b + K1 + K2 + h * r + r + 2, hD1', ?_⟩
  intro L a T c hT hL ha hS
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = b * NW + b + K1 + K2 + h * r + r + 2 := ⟨_, rfl⟩
  rw [← hK] at hL ⊢
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = D * T := ⟨_, rfl⟩
  rw [← hZ] at hL ⊢
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  -- facts about Z
  have hZD : ∀ Di : ℝ, 1 ≤ Di → (Di = D1 ∨ Di = D2 ∨ Di = D3) → Di * (4 * T) ≤ Z := by
    intro Di h1 h2
    have := hDi Di h1 h2
    rw [hZ]; nlinarith
  have hZA : 4 * (A + 1) * (h + 1) * T ≤ Z := by rw [hZ]; nlinarith
  have hZ2 : 2 ≤ Z := by nlinarith
  have hZ1 : 1 ≤ Z := by linarith
  have hZ0 : 0 < Z := by linarith
  have hZA1 : A + 1 ≤ Z := by nlinarith
  have hZh1 : (h : ℝ) + 1 ≤ Z := by nlinarith
  have hZK : ∀ i, i ≤ K → Z ^ i ≤ Z ^ K := fun i hi => ib_pow_mono Z hZ1 hi
  have hZpos : ∀ i, 0 < Z ^ i := fun i => pow_pos hZ0 i
  -- notation
  set L0 := L 0 with hL0
  set a0 := a 0 with ha0
  set L' : Fin r → ℕ := fun i => L i.succ with hL'
  set a' : Fin r → ℤ := fun i => a i.succ with ha'
  have hLi : ∀ i, Z ^ K ≤ (L i : ℝ) := hL
  have hL1 : ∀ i, 1 ≤ L i := by
    intro i
    have : (1 : ℝ) ≤ L i := (one_le_pow₀ hZ1).trans (hLi i)
    exact_mod_cast this
  have hL0pos : (0 : ℝ) < L0 := by exact_mod_cast hL1 0
  set P' : ℝ := ∏ i, (L' i : ℝ) with hP'
  have hP'1 : 1 ≤ P' := one_le_prod₀ (fun i _ => by exact_mod_cast hL1 i.succ)
  have hP'pos : 0 < P' := by linarith
  set Box' := Fintype.piFinset (fun i : Fin r => Finset.Ico (a' i) (a' i + L' i)) with hBox'
  have hBoxcard : (Box'.card : ℝ) = P' := by
    rw [hBox', Fintype.card_piFinset]; push_cast
    refine prod_congr rfl (fun i _ => ?_)
    rw [ib_card_Ico]
  -- the fibre functions
  set cy : ℤ → (Fin r → ℕ) → ℝ := fun y w => ∑ j ∈ range (h + 1), c (Fin.cons j w) * (y : ℝ) ^ j
    with hcy
  set g : ℤ → ℂ := fun y => ∑ x' ∈ Box', Spec.e (∑ w ∈ Fintype.piFinset
    (fun _ : Fin r => range (h + 1)), cy y w * ∏ i, ((x' i : ℝ)) ^ (w i)) with hg
  have hsum : ∑ x ∈ Fintype.piFinset (fun i => Finset.Ico (a i) (a i + L i)),
      Spec.e (∑ v ∈ Fintype.piFinset (fun _ : Fin (r + 1) => Finset.range (h + 1)),
        c v * ∏ i, ((x i : ℝ)) ^ (v i)) = ∑ y ∈ Finset.Ico a0 (a0 + L0), g y := by
    rw [ib_sum_pi_succ]
    refine sum_congr rfl (fun y _ => ?_)
    rw [hg]
    refine sum_congr rfl (fun x' _ => ?_)
    rw [ib_phase_split]
  rw [hsum] at hS
  have hprod : (∏ i, (L i : ℝ)) = L0 * P' := by rw [Fin.prod_univ_succ]
  rw [hprod] at hS
  -- Part 1: rich y-fibres and the induction hypothesis
  have hgle : ∀ y ∈ Finset.Ico a0 (a0 + L0), ‖g y‖ ≤ P' := by
    intro y _
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_e_eq_one, sum_const, nsmul_eq_mul, mul_one]
    rw [hBoxcard]
  have hrich := ib_rich (Finset.Ico a0 (a0 + L0)) g P' T hP'pos hT0 hgle
    (by rw [ib_card_Ico]; exact hS)
  rw [ib_card_Ico] at hrich
  set Yr := (Finset.Ico a0 (a0 + L0)).filter (fun y => P' / (2 * T) ≤ ‖g y‖) with hYr
  set E1 : ℝ := (D1 * (2 * T)) ^ K1 with hE1
  have hE1Z : E1 ≤ Z ^ K1 := by
    apply pow_le_pow_left₀ (by positivity)
    have := hZD D1 hD1 (Or.inl rfl); nlinarith
  have hE11 : 1 ≤ E1 := one_le_pow₀ (by nlinarith)
  have hK1K : K1 ≤ K := by rw [hK]; omega
  have hIHapp : ∀ y ∈ Yr, ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ E1 ∧
      (∀ w : Fin r → ℕ, (∀ i, w i ≤ h) → w ≠ 0 →
        dist1 (q * cy y w) ≤ E1 * ∏ i, ((L' i : ℝ) ^ (w i))⁻¹) := by
    intro y hy
    have hy' := (mem_filter.mp hy).2
    have hL'b : ∀ i, (D1 * (2 * T)) ^ K1 ≤ (L' i : ℝ) := fun i => hE1Z.trans
      ((hZK K1 hK1K).trans (hLi i.succ))
    have ha'b : ∀ i, |(a' i : ℝ)| ≤ A * L' i := fun i => ha i.succ
    exact hI L' a' (2 * T) (cy y) (by linarith) hL'b ha'b (by rw [hg] at hy'; exact hy')
  obtain ⟨Q0, hQ01, hQ0E, hG⟩ := ib_pigeon_mult Yr _ E1 hE11 hIHapp
  set G := Yr.filter (fun y => ∀ w : Fin r → ℕ, (∀ i, w i ≤ h) → w ≠ 0 →
        dist1 (Q0 * cy y w) ≤ E1 * ∏ i, ((L' i : ℝ) ^ (w i))⁻¹) with hGdef
  set δ : ℝ := 1 / (2 * T * E1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]; nlinarith
  have hGcard : δ * L0 ≤ G.card := by
    have : (L0 : ℝ) / (2 * T) / E1 ≤ G.card := le_trans
      (div_le_div_of_nonneg_right hrich (by linarith)) hG
    have e : δ * L0 = (L0 : ℝ) / (2 * T) / E1 := by rw [hδ]; field_simp
    rw [e]; exact this
  have hGsub : G ⊆ Finset.Ico a0 (a0 + L0) := (filter_subset _ _).trans (filter_subset _ _)
  set B3 : ℝ := (D3 / δ) ^ K3 with hB3
  have hD3δ : D3 / δ ≤ Z ^ (K1 + 1) := by
    have e : D3 / δ = (D3 * (2 * T)) * E1 := by rw [hδ]; field_simp
    rw [e, pow_succ, mul_comm (Z ^ K1)]
    apply mul_le_mul _ hE1Z (by positivity) hZ0.le
    have := hZD D3 hD3 (Or.inr (Or.inr rfl)); nlinarith
  have hB3Z : B3 ≤ Z ^ b := by
    rw [hB3, hb, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hD3δ _
  have hB31 : 1 ≤ B3 := one_le_pow₀ (by rw [le_div_iff₀ hδ0]; nlinarith)
  have hbK : b ≤ K := by rw [hK]; omega
  have hex : ∀ w : Fin r → ℕ, ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ B3 ∧
      ((∀ i, w i ≤ h) → w ≠ 0 → ∀ j, j ≤ h →
        dist1 (q * (Q0 * c (Fin.cons j w))) ≤
          B3 * (E1 * ∏ i, ((L' i : ℝ) ^ (w i))⁻¹) / (L0 : ℝ) ^ j) := by
    intro w
    by_cases hw : (∀ i, w i ≤ h) ∧ w ≠ 0
    · set β : ℝ[X] := ∑ j ∈ range (h + 1), C ((Q0 : ℝ) * c (Fin.cons j w)) * X ^ j with hβ
      have hβdeg : β.natDegree ≤ h := ib_poly_deg h _
      set ε := E1 * ∏ i, ((L' i : ℝ) ^ (w i))⁻¹ with hε
      have hε0 : 0 < ε := by
        apply mul_pos (by linarith)
        apply prod_pos; intro i _
        have : (0 : ℝ) < L' i := by exact_mod_cast hL1 i.succ
        positivity
      have hεle : ε ≤ E1 / Z ^ K := by
        rw [hε, div_eq_mul_one_div]
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact ib_prod_inv_le L' (Z ^ K) (one_le_pow₀ hZ1) (fun i => hLi i.succ) w hw.2
      have hsmall : B3 * ε ≤ 1 := by
        calc B3 * ε ≤ Z ^ b * (E1 / Z ^ K) :=
              mul_le_mul hB3Z hεle hε0.le (by positivity)
          _ ≤ Z ^ b * (Z ^ K1 / Z ^ K) := by gcongr
          _ = Z ^ (b + K1) / Z ^ K := by rw [pow_add]; ring
          _ ≤ 1 := by
              rw [div_le_one (hZpos K)]; exact hZK _ (by rw [hK]; omega)
      have hL0b : B3 ≤ (L0 : ℝ) := hB3Z.trans ((hZK b hbK).trans (hLi 0))
      have hhit : ∀ y ∈ G, dist1 (β.eval (y : ℝ)) ≤ ε := by
        intro y hy
        have hP := (mem_filter.mp hy).2 w hw.1 hw.2
        have e : β.eval (y : ℝ) = (Q0 : ℝ) * cy y w := by
          rw [hβ, ib_poly_eval, hcy]; simp only; rw [mul_sum]
          refine sum_congr rfl (fun j _ => by ring)
        rw [e]; exact hP
      obtain ⟨q, hq1, hqb, hqd⟩ := hH L0 a0 δ ε β G hβdeg hδ0 hδ1 hε0 hsmall hGsub hGcard hL0b
        (ha 0) hhit
      refine ⟨q, hq1, hqb, fun _ _ j hj => ?_⟩
      have := hqd j hj
      rw [hβ, ib_poly_coeff h _ j hj] at this
      exact this
    · exact ⟨1, le_rfl, by simpa using hB31, fun h1 h2 => absurd ⟨h1, h2⟩ hw⟩
  choose qf hqf1 hqfB hqfd using hex
  set Wset := Fintype.piFinset (fun _ : Fin r => range (h + 1)) with hWset
  have hWcard : Wset.card = NW := by rw [hWset, Fintype.card_piFinset]; simp [hNW]
  set Qall : ℕ := ∏ w ∈ Wset, qf w with hQall
  have hQall1 : 1 ≤ Qall := by
    rw [hQall]; exact Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr (fun w _ => by
      have := hqf1 w; omega))
  have hQallZ : (Qall : ℝ) ≤ Z ^ (b * NW) := by
    rw [hQall]; push_cast
    calc ∏ w ∈ Wset, (qf w : ℝ) ≤ ∏ _w ∈ Wset, Z ^ b :=
          prod_le_prod₀ (fun w _ => by positivity) (fun w _ => (hqfB w).trans hB3Z)
      _ = Z ^ (b * NW) := by rw [prod_const, hWcard, ← pow_mul]
  have hmixed : ∀ w : Fin r → ℕ, (∀ i, w i ≤ h) → w ≠ 0 → ∀ j, j ≤ h →
      dist1 ((Qall * Q0 : ℕ) * c (Fin.cons j w)) ≤
        Qall * (B3 * (E1 * ∏ i, ((L' i : ℝ) ^ (w i))⁻¹) / (L0 : ℝ) ^ j) := by
    intro w hwh hw0 j hj
    have hwW : w ∈ Wset := by
      rw [hWset, Fintype.mem_piFinset]; intro i; exact mem_range.mpr (by have := hwh i; omega)
    have hsplit : Qall = qf w * ∏ w' ∈ Wset.erase w, qf w' := by
      rw [hQall, mul_prod_erase _ _ hwW]
    have e : ((Qall * Q0 : ℕ) : ℝ) * c (Fin.cons j w)
        = ((∏ w' ∈ Wset.erase w, qf w' : ℕ) : ℝ) * ((qf w : ℝ) * ((Q0 : ℝ) * c (Fin.cons j w))) := by
      rw [hsplit]; push_cast; ring
    rw [e]
    refine (ib_dist1_natmul _ _).trans ?_
    have hle : ((∏ w' ∈ Wset.erase w, qf w' : ℕ) : ℝ) ≤ Qall := by
      rw [hsplit]; push_cast
      have : (1 : ℝ) ≤ qf w := by exact_mod_cast hqf1 w
      have h0 : (0 : ℝ) ≤ ∏ w' ∈ Wset.erase w, (qf w' : ℝ) := by positivity
      nlinarith
    exact mul_le_mul hle (hqfd w hwh hw0 j hj) (wi_dist1_nonneg _) (by positivity)
  -- Part 2: one rich x'-fibre and the one-variable theorem
  have hswap : ∑ y ∈ Finset.Ico a0 (a0 + L0), g y = ∑ x' ∈ Box', ∑ y ∈ Finset.Ico a0 (a0 + L0),
      Spec.e (∑ v ∈ Fintype.piFinset (fun _ : Fin (r + 1) => Finset.range (h + 1)),
        c v * ∏ i, (((Fin.cons y x' : Fin (r + 1) → ℤ) i : ℝ)) ^ (v i)) := by
    have hgy : ∀ y, g y = ∑ x' ∈ Box', Spec.e (∑ v ∈ Fintype.piFinset
        (fun _ : Fin (r + 1) => Finset.range (h + 1)),
        c v * ∏ i, (((Fin.cons y x' : Fin (r + 1) → ℤ) i : ℝ)) ^ (v i)) := by
      intro y
      rw [hg]
      refine sum_congr rfl (fun x' _ => ?_)
      rw [ib_phase_split]
    simp only [hgy]
    exact sum_comm
  rw [hswap] at hS
  have hBoxne : Box'.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < Box'.card := by rw [hBoxcard]; exact hP'pos
    exact_mod_cast this
  obtain ⟨x0, hx0, hx0big⟩ := ib_exists_large Box' _ ((L0 : ℝ) / T)
    (by rw [hBoxcard]; convert hS using 1; ring) hBoxne
  set bj : ℕ → ℝ := fun j => ∑ w ∈ Wset, c (Fin.cons j w) * ∏ i, ((x0 i : ℝ)) ^ (w i) with hbj
  set γ : ℝ[X] := ∑ j ∈ range (h + 1), C (bj j) * X ^ j with hγ
  have hγdeg : γ.natDegree ≤ h := ib_poly_deg h _
  have hγsum : ∑ y ∈ Finset.Ico a0 (a0 + L0),
      Spec.e (∑ v ∈ Fintype.piFinset (fun _ : Fin (r + 1) => Finset.range (h + 1)),
        c v * ∏ i, (((Fin.cons y x0 : Fin (r + 1) → ℤ) i : ℝ)) ^ (v i))
      = ∑ y ∈ Finset.Ico a0 (a0 + L0), Spec.e (γ.eval (y : ℝ)) := by
    refine sum_congr rfl (fun y _ => ?_)
    rw [ib_phase_split', hγ, ib_poly_eval]
  rw [hγsum] at hx0big
  set E2 : ℝ := (D2 * T) ^ K2 with hE2
  have hE2Z : E2 ≤ Z ^ K2 := by
    apply pow_le_pow_left₀ (by positivity)
    have := hZD D2 hD2 (Or.inr (Or.inl rfl)); nlinarith
  have hK2K : K2 ≤ K := by rw [hK]; omega
  obtain ⟨Q2, hQ21, hQ2b, hQ2d⟩ := hO L0 a0 T γ hγdeg hT
    (hE2Z.trans ((hZK K2 hK2K).trans (hLi 0))) (ha 0) hx0big
  -- assemble
  refine ⟨Qall * Q0 * Q2, Nat.one_le_iff_ne_zero.mpr (by
    have := hQall1; have := hQ01; have := hQ21; positivity), ?_, ?_⟩
  · push_cast
    calc (Qall : ℝ) * Q0 * Q2 ≤ Z ^ (b * NW) * Z ^ K1 * Z ^ K2 := by
          gcongr
          · exact hQ0E.trans hE1Z
          · exact hQ2b.trans hE2Z
      _ = Z ^ (b * NW + K1 + K2) := by rw [pow_add, pow_add]
      _ ≤ Z ^ K := hZK _ (by rw [hK]; omega)
  intro v hvh hv0
  have hvsplit : v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
  have hprodv : ∏ i, ((L i : ℝ) ^ (v i))⁻¹
      = ((L0 : ℝ) ^ (v 0))⁻¹ * ∏ i, ((L' i : ℝ) ^ (Fin.tail v i))⁻¹ := by
    rw [Fin.prod_univ_succ]; rfl
  rw [hprodv]
  have hv0h : v 0 ≤ h := hvh 0
  have htailh : ∀ i, Fin.tail v i ≤ h := fun i => hvh i.succ
  by_cases htail : Fin.tail v = 0
  · -- pure monomial in the first variable
    set j := v 0 with hj
    have hj1 : 1 ≤ j := by
      by_contra hj0
      push Not at hj0
      apply hv0
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Pi.zero_apply]; omega
      · have := congrFun htail i
        simpa [Fin.tail] using this
    have hPv : ∏ i, ((L' i : ℝ) ^ (Fin.tail v i))⁻¹ = 1 := by
      rw [htail]; simp
    rw [hPv, mul_one]
    have hcv : c v = c (Fin.cons j 0) := by rw [hvsplit, htail]
    rw [hcv]
    have h0W : (0 : Fin r → ℕ) ∈ Wset := by
      rw [hWset, Fintype.mem_piFinset]; intro i; simp
    have hbjsplit : bj j = c (Fin.cons j 0) + ∑ w ∈ Wset.erase 0,
        c (Fin.cons j w) * ∏ i, ((x0 i : ℝ)) ^ (w i) := by
      simp only [hbj]
      rw [← add_sum_erase Wset _ h0W]
      simp
    have hid : ((Qall * Q0 * Q2 : ℕ) : ℝ) * c (Fin.cons j 0)
        = ((Qall * Q0 : ℕ) : ℝ) * ((Q2 : ℝ) * bj j) - ∑ w ∈ Wset.erase 0,
          (((Q2 : ℤ) * ∏ i, x0 i ^ (w i) : ℤ) : ℝ) * (((Qall * Q0 : ℕ) : ℝ) * c (Fin.cons j w)) := by
      rw [hbjsplit]
      push_cast
      have hs : ∑ w ∈ Wset.erase 0, ((Q2 : ℝ) * ∏ i, ((x0 i : ℝ)) ^ (w i)) *
          ((Qall : ℝ) * Q0 * c (Fin.cons j w))
          = (Qall : ℝ) * Q0 * Q2 * ∑ w ∈ Wset.erase 0, c (Fin.cons j w) * ∏ i, ((x0 i : ℝ)) ^ (w i) := by
        rw [mul_sum]; exact sum_congr rfl (fun w _ => by ring)
      rw [hs]; ring
    rw [hid]
    refine (wi_dist1_sub_le _ _).trans ?_
    have hγj : γ.coeff j = bj j := by rw [hγ, ib_poly_coeff h _ j hv0h]
    have hpart1 : dist1 (((Qall * Q0 : ℕ) : ℝ) * ((Q2 : ℝ) * bj j))
        ≤ Z ^ (b * NW + K1 + K2) / (L0 : ℝ) ^ j := by
      refine (ib_dist1_natmul _ _).trans ?_
      have h2 := hQ2d j hj1 hv0h
      rw [hγj] at h2
      push_cast
      calc (Qall : ℝ) * Q0 * dist1 ((Q2 : ℝ) * bj j) ≤ (Z ^ (b * NW) * Z ^ K1) * (Z ^ K2 / (L0 : ℝ) ^ j) :=
            mul_le_mul (mul_le_mul hQallZ (hQ0E.trans hE1Z) (by positivity) (by positivity))
              (h2.trans (div_le_div_of_nonneg_right hE2Z (by positivity)))
              (wi_dist1_nonneg _) (by positivity)
        _ = Z ^ (b * NW + K1 + K2) / (L0 : ℝ) ^ j := by rw [pow_add, pow_add]; ring
    have hx0abs : ∀ i, |(x0 i : ℝ)| ≤ (A + 1) * L' i := by
      intro i
      have := (Fintype.mem_piFinset.mp hx0) i
      exact ib_abs_le_of_mem (a' i) (L' i) A (ha i.succ) (x0 i) this
    have hpart2 : dist1 (∑ w ∈ Wset.erase 0,
          (((Q2 : ℤ) * ∏ i, x0 i ^ (w i) : ℤ) : ℝ) * (((Qall * Q0 : ℕ) : ℝ) * c (Fin.cons j w)))
        ≤ NW * (Z ^ (K2 + h * r + b * NW + b + K1) / (L0 : ℝ) ^ j) := by
      refine (ib_dist1_sum_le _ _).trans ?_
      have hterm : ∀ w ∈ Wset.erase 0, dist1 ((((Q2 : ℤ) * ∏ i, x0 i ^ (w i) : ℤ) : ℝ) *
          (((Qall * Q0 : ℕ) : ℝ) * c (Fin.cons j w)))
          ≤ Z ^ (K2 + h * r + b * NW + b + K1) / (L0 : ℝ) ^ j := by
        intro w hw
        have hw0 : w ≠ 0 := (mem_erase.mp hw).1
        have hwh : ∀ i, w i ≤ h := by
          intro i
          have := (Fintype.mem_piFinset.mp (mem_erase.mp hw).2) i
          have := mem_range.mp this; omega
        refine (ib_dist1_intmul _ _).trans ?_
        have hm := hmixed w hwh hw0 j hv0h
        have hmon := ib_monomial_le L' x0 A hA (fun i => hL1 i.succ) hx0abs w h hwh
        push_cast
        rw [abs_mul, Nat.abs_cast]
        set Pw := ∏ i, ((L' i : ℝ) ^ (w i))⁻¹ with hPw
        set Mw := |∏ i, ((x0 i : ℝ)) ^ (w i)| with hMw
        have hPw0 : 0 ≤ Pw := by positivity
        have hAZ : (A + 1) ^ (h * r) ≤ Z ^ (h * r) := pow_le_pow_left₀ (by positivity) hZA1 _
        calc (Q2 : ℝ) * Mw * dist1 (((Qall : ℝ) * Q0) * c (Fin.cons j w))
            ≤ (Q2 : ℝ) * Mw * (Qall * (B3 * (E1 * Pw) / (L0 : ℝ) ^ j)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have := hm; push_cast at this; exact this
          _ = (Q2 : ℝ) * (Mw * Pw) * Qall * B3 * E1 / (L0 : ℝ) ^ j := by ring
          _ ≤ Z ^ K2 * Z ^ (h * r) * Z ^ (b * NW) * Z ^ b * Z ^ K1 / (L0 : ℝ) ^ j := by
              gcongr
              · exact hQ2b.trans hE2Z
              · exact hmon.trans hAZ
          _ = Z ^ (K2 + h * r + b * NW + b + K1) / (L0 : ℝ) ^ j := by
              rw [pow_add, pow_add, pow_add, pow_add]
      calc ∑ w ∈ Wset.erase 0, dist1 _
          ≤ ∑ w ∈ Wset.erase 0, Z ^ (K2 + h * r + b * NW + b + K1) / (L0 : ℝ) ^ j :=
            sum_le_sum hterm
        _ = ((Wset.erase 0).card : ℝ) * (Z ^ (K2 + h * r + b * NW + b + K1) / (L0 : ℝ) ^ j) := by
            simp
        _ ≤ NW * (Z ^ (K2 + h * r + b * NW + b + K1) / (L0 : ℝ) ^ j) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have := card_erase_le (s := Wset) (a := 0)
            rw [hWcard] at this
            exact_mod_cast this
    have hNWZ : (NW : ℝ) ≤ Z ^ r := by
      rw [hNW]; push_cast; exact pow_le_pow_left₀ (by positivity) hZh1 _
    set M0 := b * NW + b + K1 + K2 + h * r + r with hM0
    have hb1 : Z ^ (b * NW + K1 + K2) ≤ Z ^ M0 := ib_pow_mono Z hZ1 (by rw [hM0]; omega)
    have hb2 : (NW : ℝ) * Z ^ (K2 + h * r + b * NW + b + K1) ≤ Z ^ M0 := by
      calc (NW : ℝ) * Z ^ (K2 + h * r + b * NW + b + K1) ≤ Z ^ r * Z ^ (K2 + h * r + b * NW + b + K1) :=
            mul_le_mul_of_nonneg_right hNWZ (by positivity)
        _ = Z ^ M0 := by rw [← pow_add, hM0]; congr 1; ring
    have hKM : Z ^ K = Z ^ M0 * Z ^ 2 := by rw [← pow_add, hK, hM0]
    have hZ22 : (2 : ℝ) ≤ Z ^ 2 := by nlinarith
    calc dist1 (((Qall * Q0 : ℕ) : ℝ) * ((Q2 : ℝ) * bj j)) + dist1 (∑ w ∈ Wset.erase 0,
          (((Q2 : ℤ) * ∏ i, x0 i ^ (w i) : ℤ) : ℝ) * (((Qall * Q0 : ℕ) : ℝ) * c (Fin.cons j w)))
        ≤ Z ^ M0 / (L0 : ℝ) ^ j + Z ^ M0 / (L0 : ℝ) ^ j := by
          apply add_le_add
          · exact hpart1.trans (div_le_div_of_nonneg_right hb1 (by positivity))
          · refine hpart2.trans ?_
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right hb2 (by positivity)
      _ = 2 * Z ^ M0 * ((L0 : ℝ) ^ j)⁻¹ := by ring
      _ ≤ Z ^ K * ((L0 : ℝ) ^ j)⁻¹ := by
          rw [hKM]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith [hZpos M0]
  · -- mixed monomial
    have hm := hmixed (Fin.tail v) htailh htail (v 0) hv0h
    rw [← hvsplit] at hm
    have e : ((Qall * Q0 * Q2 : ℕ) : ℝ) * c v = (Q2 : ℝ) * (((Qall * Q0 : ℕ) : ℝ) * c v) := by
      push_cast; ring
    rw [e]
    refine (ib_dist1_natmul _ _).trans ?_
    set Pv := ∏ i, ((L' i : ℝ) ^ (Fin.tail v i))⁻¹ with hPv
    have hPv0 : 0 ≤ Pv := by positivity
    calc (Q2 : ℝ) * dist1 (((Qall * Q0 : ℕ) : ℝ) * c v)
        ≤ Z ^ K2 * (Z ^ (b * NW) * (Z ^ b * (Z ^ K1 * Pv) / (L0 : ℝ) ^ (v 0))) := by
          apply mul_le_mul (hQ2b.trans hE2Z) (hm.trans ?_) (wi_dist1_nonneg _) (by positivity)
          gcongr
      _ = Z ^ (K2 + b * NW + b + K1) * (((L0 : ℝ) ^ (v 0))⁻¹ * Pv) := by
          rw [pow_add, pow_add, pow_add]; field_simp
      _ ≤ Z ^ K * (((L0 : ℝ) ^ (v 0))⁻¹ * Pv) :=
          mul_le_mul_of_nonneg_right (hZK _ (by rw [hK]; omega)) (by positivity)

lemma boxi_all (r h : ℕ) (A : ℝ) (hA : 0 ≤ A) : BoxI r h A := by
  induction r with
  | zero => exact boxi_zero h A
  | succ r ih => exact boxi_succ r h A hA ih

/-- INT eq. (3): a polynomial phase on a box (each variable of degree ≤ h, coordinates of size
`O(L_i)`) with mean `≥ 1/T` has a small multiplier for EVERY nonconstant monomial. -/
theorem inverse_box (r h : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ (L : Fin r → ℕ) (a : Fin r → ℤ) (T : ℝ) (c : (Fin r → ℕ) → ℝ),
      2 ≤ T → (∀ i, C * T ^ K ≤ L i) → (∀ i, |(a i : ℝ)| ≤ A * L i) →
      (∏ i, (L i : ℝ)) / T ≤
        ‖∑ x ∈ Fintype.piFinset (fun i => Finset.Ico (a i) (a i + L i)),
            Spec.e (∑ v ∈ Fintype.piFinset (fun _ : Fin r => Finset.range (h + 1)),
              c v * ∏ i, ((x i : ℝ)) ^ (v i))‖ →
      ∀ v : Fin r → ℕ, (∀ i, v i ≤ h) → v ≠ 0 →
        ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ C * T ^ K ∧
          dist1 (q * c v) ≤ C * T ^ K * ∏ i, ((L i : ℝ) ^ (v i))⁻¹ := by
  obtain ⟨D, K0, hD, hB⟩ := boxi_all r h A hA
  have hDK : (1 : ℝ) ≤ D ^ K0 := one_le_pow₀ hD
  refine ⟨D ^ K0, ((K0 + 1 : ℕ) : ℝ), by linarith, by positivity, ?_⟩
  intro L a T c hT hL ha hS v hvh hv0
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hK : T ^ ((K0 + 1 : ℕ) : ℝ) = T ^ (K0 + 1) := Real.rpow_natCast T (K0 + 1)
  rw [hK] at hL ⊢
  have hDT : (D * T) ^ K0 ≤ D ^ K0 * T ^ (K0 + 1) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT1 (by omega)) (by positivity)
  obtain ⟨Q, hQ1, hQb, hQd⟩ := hB L a T c hT (fun i => hDT.trans (hL i)) ha hS
  refine ⟨Q, hQ1, hQb.trans hDT, ?_⟩
  refine (hQd v hvh hv0).trans ?_
  exact mul_le_mul_of_nonneg_right hDT (by positivity)

end H4
