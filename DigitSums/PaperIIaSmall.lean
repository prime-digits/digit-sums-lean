import DigitSums.Classification
import DigitSums.SquarefreeFourier
import DigitSums.LemmaA2

/-!
# Paper IIa: three small claims

Paper: `papers/paper-IIa-elementary/two_summands_elementary.tex`.

* `Nd_neg` (Section 2.3, "clearly"): `N^{(d)}(M) = N^{(-d)}(M)`, by `x ↦ M - x`.
* `theta0_gt` (Lemma 5): `θ₀ = (1 - cos(π/32))/4 > 0.0012`.
* `no_r_lt_three` (Section 1.2, "`r ≥ 3` is forced"): for `n = 4^j + 1` with `j ≥ 2`, every
  `a + b = n` with `s(a) = s(b)` has `Ω(a) ≥ 3` or `Ω(b) ≥ 3`: by the obstruction of Section 1.3
  one summand is divisible by `4`, and the only multiple `a` of `4` with `Ω(a) ≤ 2` is `a = 4`,
  where `s(4^j - 3) = 2j - 1 ≠ 1 = s(4)`.
-/

namespace DigitSums

open Finset

/-- **`N^{(d)}(M) = N^{(-d)}(M)`.** -/
theorem Nd_neg (d : ℤ) (M : ℕ) : Nd d M = Nd (-d) M := by
  unfold Nd
  refine card_nbij' (fun x => M - x) (fun x => M - x) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx ⊢
    refine ⟨by omega, ?_⟩
    rw [show M - (M - x) = x by omega]
    linarith [hx.2]
  · intro x hx
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx ⊢
    refine ⟨by omega, ?_⟩
    rw [show M - (M - x) = x by omega]
    linarith [hx.2]
  · intro x hx
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx
    show M - (M - x) = x; omega
  · intro x hx
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx
    show M - (M - x) = x; omega

/-- **Lemma 5**: `θ₀ > 0.0012`. -/
theorem theta0_gt : (0.0012 : ℝ) < θ₀ := by
  unfold θ₀
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  set x := Real.pi / 32 with hx
  have hx0 : 0 < x := by positivity
  have hx1 : |x| ≤ 1 := by rw [abs_of_pos hx0]; linarith
  have hb := Real.cos_bound hx1
  rw [abs_of_pos hx0] at hb
  have h1 := (abs_le.1 hb).2
  have hxl : 3.14 / 32 < x := by rw [hx]; linarith
  have hxu : x < 3.15 / 32 := by rw [hx]; linarith
  have hx2 : (3.14 / 32) ^ 2 < x ^ 2 := by nlinarith
  have hx4 : x ^ 4 < (3.15 / 32) ^ 4 := by
    have := pow_lt_pow_left₀ hxu hx0.le (by norm_num : (4 : ℕ) ≠ 0)
    exact this
  nlinarith

/-- `s(4^j - 3) = 2j - 1` for `j ≥ 1`. -/
theorem s_four_pow_sub_three {j : ℕ} (hj : 1 ≤ j) : s (4 ^ j - 3) = 2 * j - 1 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h4 : 4 ^ (i + 1) - 3 = 2 * (2 * (2 ^ (2 * i) - 1)) + 1 := by
    have h1 : 1 ≤ 2 ^ (2 * i) := Nat.one_le_two_pow
    have : (4 : ℕ) ^ (i + 1) = 4 * 2 ^ (2 * i) := by
      rw [pow_succ, pow_mul]; norm_num; ring
    omega
  rw [h4, s_two_mul_add_one, s_two_mul, s_two_pow_sub_one]
  omega

theorem s_pow_two' : ∀ k : ℕ, s (2 ^ k) = 1
  | 0 => s_one
  | k + 1 => by rw [pow_succ', s_two_mul, s_pow_two' k]

theorem s_four_pow_add_one (j : ℕ) (hj : 1 ≤ j) : s (4 ^ j + 1) = 2 := by
  have : 4 ^ j + 1 = 2 * 2 ^ (2 * j - 1) + 1 := by
    rw [← pow_succ', show 2 * j - 1 + 1 = 2 * j by omega, pow_mul]; norm_num
  rw [this, s_two_mul_add_one, s_pow_two']

/-- **"`r ≥ 3` is forced"** for `n = 4^j + 1`, `j ≥ 2`. -/
theorem no_r_lt_three {j a b : ℕ} (hj : 2 ≤ j) (h : a + b = 4 ^ j + 1) (hs : s a = s b) :
    3 ≤ ArithmeticFunction.cardFactors a ∨ 3 ≤ ArithmeticFunction.cardFactors b := by
  -- one summand is divisible by `4`
  have key : ∀ a b : ℕ, a + b = 4 ^ j + 1 → s a = s b → 4 ∣ a →
      3 ≤ ArithmeticFunction.cardFactors a := by
    intro a b h hs h4
    obtain ⟨m, rfl⟩ := h4
    rcases Nat.lt_or_ge m 2 with hm | hm
    · interval_cases m
      · simp at h; subst h
        rw [s_four_pow_add_one j (by omega)] at hs
        simp [s] at hs
      · have hb : b = 4 ^ j - 3 := by omega
        rw [hb, s_four_pow_sub_three (by omega)] at hs
        have : s (4 * 1) = 1 := by decide
        omega
    · have hm0 : m ≠ 0 := by omega
      rw [ArithmeticFunction.cardFactors_mul (by norm_num) hm0,
        show (4 : ℕ) = 2 ^ 2 by norm_num, ArithmeticFunction.cardFactors_apply_prime_pow
          Nat.prime_two]
      have : 1 ≤ ArithmeticFunction.cardFactors m := by
        rw [Nat.one_le_iff_ne_zero, Ne, ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one]
        omega
      omega
  by_cases ha : 4 ∣ a
  · exact Or.inl (key a b h hs ha)
  · by_cases hb : 4 ∣ b
    · exact Or.inr (key b a (by omega) hs.symm hb)
    · exact absurd hs (s_ne_of_add_eq_four_pow_add_one (by omega) ha hb h)

end DigitSums

#print axioms DigitSums.Nd_neg
#print axioms DigitSums.theta0_gt
#print axioms DigitSums.no_r_lt_three
