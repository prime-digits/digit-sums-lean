import Mathlib
import DigitSums.H4.Q13261.FKCheb

/-!
# Q13313 / FKVar: Popoviciu on an arc, and the pair-variance estimate used for Chebyshev
-/

namespace Q13313

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma popoviciu (A : Finset ι) (m x : ι → ℝ) (hm : ∀ i, 0 ≤ m i) (lo L c : ℝ)
    (hA : ∀ i ∈ A, lo ≤ x i ∧ x i ≤ lo + L) (hc : ∑ i ∈ A, m i * (x i - c) = 0) :
    ∑ i ∈ A, m i * (x i - c) ^ 2 ≤ (L / 2) ^ 2 * ∑ i ∈ A, m i := by
  set d := lo + L / 2 with hd
  have h1 : ∑ i ∈ A, m i * (x i - d) ^ 2 =
      ∑ i ∈ A, m i * (x i - c) ^ 2 + (c - d) ^ 2 * ∑ i ∈ A, m i := by
    have : ∀ i ∈ A, m i * (x i - d) ^ 2 =
        m i * (x i - c) ^ 2 + 2 * (c - d) * (m i * (x i - c)) + (c - d) ^ 2 * m i := by
      intro i _; ring
    rw [sum_congr rfl this, sum_add_distrib, sum_add_distrib, ← mul_sum, hc, ← mul_sum]; ring
  have h2 : ∑ i ∈ A, m i * (x i - d) ^ 2 ≤ (L / 2) ^ 2 * ∑ i ∈ A, m i := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have := hA i hi
    have hsq : (x i - d) ^ 2 ≤ (L / 2) ^ 2 := by
      apply sq_le_sq' <;> (simp only [hd]; linarith [this.1, this.2])
    calc m i * (x i - d) ^ 2 ≤ m i * (L / 2) ^ 2 := mul_le_mul_of_nonneg_left hsq (hm i)
      _ = (L / 2) ^ 2 * m i := by ring
  have h3 : 0 ≤ (c - d) ^ 2 * ∑ i ∈ A, m i :=
    mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => hm i)
  linarith

/-- weighted centre of mass (zero if the mass is zero). -/
noncomputable def cen (A : Finset ι) (m x : ι → ℝ) : ℝ := (∑ i ∈ A, m i * x i) / ∑ i ∈ A, m i

lemma cen_zero (A : Finset ι) (m x : ι → ℝ) (hm : ∀ i, 0 ≤ m i) :
    ∑ i ∈ A, m i * (x i - cen A m x) = 0 := by
  by_cases h : ∑ i ∈ A, m i = 0
  · have : ∀ i ∈ A, m i = 0 := by
      intro i hi
      exact (sum_eq_zero_iff_of_nonneg fun j _ => hm j).mp h i hi
    exact sum_eq_zero fun i hi => by rw [this i hi]; ring
  · unfold cen
    have : ∑ i ∈ A, m i * (x i - (∑ i ∈ A, m i * x i) / ∑ i ∈ A, m i) =
        ∑ i ∈ A, m i * x i - (∑ i ∈ A, m i * x i) / (∑ i ∈ A, m i) * ∑ i ∈ A, m i := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul]
      ring
    rw [this]; field_simp; ring

/-- convert an indicator-weighted sum over `ι × ι` into a double sum over `A × B`. -/
lemma conv_pair (A B : Finset ι) (m : ι → ℝ) (g : ι × ι → ℝ) :
    ∑ a : ι × ι, ((if a.1 ∈ A then m a.1 else 0) * (if a.2 ∈ B then m a.2 else 0)) * g a =
      ∑ i ∈ A, ∑ k ∈ B, m i * m k * g (i, k) := by
  rw [Fintype.sum_prod_type]
  have hA : ∀ F : ι → ℝ, ∑ i, (if i ∈ A then F i else 0) = ∑ i ∈ A, F i := by
    intro F
    rw [← Finset.sum_filter]; congr 1; ext i; simp
  rw [← hA]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ A
  · simp only [hi, if_true]
    have hB : ∑ k, (if k ∈ B then m i * m k * g (i, k) else 0) = ∑ k ∈ B, m i * m k * g (i, k) := by
      rw [← Finset.sum_filter]; congr 1; ext k; simp
    rw [← hB]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : k ∈ B <;> simp [hk]
  · simp [hi]

/-- mean zero and variance bound for one pair of arcs. -/
lemma pair_var (A B : Finset ι) (m x : ι → ℝ) (hm : ∀ i, 0 ≤ m i) (loA loB L : ℝ)
    (hA : ∀ i ∈ A, loA ≤ x i ∧ x i ≤ loA + L) (hB : ∀ k ∈ B, loB ≤ x k ∧ x k ≤ loB + L) :
    let cA := cen A m x
    let cB := cen B m x
    let w : ι × ι → ℝ := fun a => (if a.1 ∈ A then m a.1 else 0) * (if a.2 ∈ B then m a.2 else 0)
    let f : ι × ι → ℝ := fun a => x a.1 - x a.2 - (cA - cB)
    (∑ a, w a * f a = 0) ∧ (∑ a, w a * (f a) ^ 2 ≤ (L ^ 2 / 2) * ∑ a, w a) := by
  intro cA cB w f
  have hzA := cen_zero A m x hm
  have hzB := cen_zero B m x hm
  have pA := popoviciu A m x hm loA L cA hA hzA
  have pB := popoviciu B m x hm loB L cB hB hzB
  have hAsum : 0 ≤ ∑ i ∈ A, m i := sum_nonneg fun i _ => hm i
  have hBsum : 0 ≤ ∑ i ∈ B, m i := sum_nonneg fun i _ => hm i
  have hzA' : ∑ i ∈ A, m i * (x i - cA) = 0 := hzA
  have hzB' : ∑ i ∈ B, m i * (x i - cB) = 0 := hzB
  have c1 : ∑ a, w a * f a = ∑ i ∈ A, ∑ k ∈ B, m i * m k * ((x i - cA) - (x k - cB)) := by
    have := conv_pair A B m f
    refine this.trans (sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_)
    simp only [f]; ring
  have c2 : ∑ a, w a * (f a) ^ 2 =
      ∑ i ∈ A, ∑ k ∈ B, m i * m k * ((x i - cA) - (x k - cB)) ^ 2 := by
    have := conv_pair A B m (fun a => (f a) ^ 2)
    refine this.trans (sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_)
    simp only [f]; ring
  have c3 : ∑ a, w a = ∑ i ∈ A, m i * ∑ k ∈ B, m k := by
    have := conv_pair A B m (fun _ => 1)
    simp only [mul_one] at this
    rw [this]
    simp only [mul_sum]
  constructor
  · rw [c1]
    have : ∀ i ∈ A, ∑ k ∈ B, m i * m k * ((x i - cA) - (x k - cB)) =
        (m i * (x i - cA)) * ∑ k ∈ B, m k - m i * ∑ k ∈ B, m k * (x k - cB) := by
      intro i _
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [sum_congr rfl this, sum_sub_distrib, ← sum_mul, hzA', ← sum_mul, hzB']
    simp
  · rw [c2, c3]
    have : ∀ i ∈ A, ∑ k ∈ B, m i * m k * ((x i - cA) - (x k - cB)) ^ 2 =
        (m i * (x i - cA) ^ 2) * ∑ k ∈ B, m k + m i * ∑ k ∈ B, m k * (x k - cB) ^ 2 := by
      intro i _
      have e : ∀ k ∈ B, m i * m k * ((x i - cA) - (x k - cB)) ^ 2 =
          (m i * (x i - cA) ^ 2) * m k + m i * (m k * (x k - cB) ^ 2)
            - 2 * (m i * (x i - cA)) * (m k * (x k - cB)) := fun k _ => by ring
      rw [sum_congr rfl e, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hzB']
      ring
    rw [sum_congr rfl this, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul]
    have hb := mul_le_mul_of_nonneg_right pA hBsum
    have ha := mul_le_mul_of_nonneg_left pB hAsum
    calc (∑ i ∈ A, m i * (x i - cA) ^ 2) * ∑ k ∈ B, m k + (∑ i ∈ A, m i) * ∑ k ∈ B, m k * (x k - cB) ^ 2
        ≤ ((L / 2) ^ 2 * ∑ i ∈ A, m i) * ∑ k ∈ B, m k +
          (∑ i ∈ A, m i) * ((L / 2) ^ 2 * ∑ k ∈ B, m k) := add_le_add hb ha
      _ = L ^ 2 / 2 * ((∑ i ∈ A, m i) * ∑ k ∈ B, m k) := by ring

end Q13313
