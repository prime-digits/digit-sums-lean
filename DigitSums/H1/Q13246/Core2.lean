import Mathlib
import DigitSums.H1.Q13246.Euler
import DigitSums.H1.Q13246.LogSum

open Real MeasureTheory
noncomputable section
namespace DigitSums.H1.Q13246

theorem qk_nonneg (u : ℝ) (k : ℤ) : 0 ≤ qk u k := by
  unfold qk; positivity

theorem qk_hasSum_one (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) : HasSum (fun k : ℤ => qk u k) 1 := by
  have hx : ∀ k : ℤ, u ≠ k := by
    intro k hk
    have h1 : (0 : ℝ) < k := by rw [← hk]; exact hu0
    have h2 : (k : ℝ) < 1 := by rw [← hk]; exact hu1
    have : 0 < k := by exact_mod_cast h1
    have : k < 1 := by exact_mod_cast h2
    omega
  have h := euler_sq u hx
  have hs : Real.sin (π * u) ≠ 0 := by
    have := Real.sin_pos_of_pos_of_lt_pi (x := π * u) (by positivity) (by nlinarith [Real.pi_pos])
    exact this.ne'
  have := h.mul_left (Real.sin (π * u) ^ 2 / π ^ 2)
  convert this using 1
  · ext k; unfold qk; field_simp
  · field_simp

theorem qk_le_one (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (k : ℤ) : qk u k ≤ 1 := by
  have h := qk_hasSum_one u hu0 hu1
  exact le_hasSum h k (fun j _ => qk_nonneg u j)

theorem negMulLog_le_rpow {x : ℝ} (h0 : 0 < x) :
    Real.negMulLog x ≤ 4 * x ^ ((3 : ℝ) / 4) := by
  have h1 : Real.log (1 / x) ≤ (1 / x) ^ ((1 : ℝ) / 4) / (1 / 4) :=
    Real.log_le_rpow_div (by positivity) (by norm_num)
  have h2 : Real.negMulLog x = x * Real.log (1 / x) := by
    simp [Real.negMulLog, Real.log_inv]
  have h3 : x * (1 / x) ^ ((1 : ℝ) / 4) = x ^ ((3 : ℝ) / 4) := by
    rw [one_div, Real.inv_rpow h0.le, ← Real.rpow_neg h0.le]
    calc x * x ^ (-((1 : ℝ) / 4)) = x ^ (1 : ℝ) * x ^ (-((1 : ℝ) / 4)) := by rw [Real.rpow_one]
      _ = x ^ ((1 : ℝ) + -((1 : ℝ) / 4)) := (Real.rpow_add h0 _ _).symm
      _ = _ := by norm_num
  rw [h2]
  calc x * Real.log (1 / x) ≤ x * ((1 / x) ^ ((1 : ℝ) / 4) / (1 / 4)) :=
        mul_le_mul_of_nonneg_left h1 h0.le
    _ = 4 * (x * (1 / x) ^ ((1 : ℝ) / 4)) := by field_simp
    _ = 4 * x ^ ((3 : ℝ) / 4) := by rw [h3]

theorem qk_le_of_abs (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (k : ℤ) (hk : 2 ≤ |k|) :
    qk u k ≤ 4 / π ^ 2 * (|(k : ℝ)| ^ (-(2 : ℝ))) := by
  have hk' : (2 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hk
  have hsin : Real.sin (π * u) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have hd : |(k : ℝ)| / 2 ≤ |u + k| := by
    have : |(k : ℝ)| - 1 ≤ |u + k| := by
      have := abs_sub_abs_le_abs_sub (k : ℝ) (-u)
      rw [abs_neg, sub_neg_eq_add, add_comm] at this
      rw [abs_of_pos hu0] at this
      linarith [abs_nonneg (u + k), abs_sub_abs_le_abs_sub ((k : ℝ)) (-u),
        abs_nonneg (k : ℝ)]
    linarith
  have hpos : 0 < |(k : ℝ)| := by linarith
  unfold qk
  have h2 : (|(k : ℝ)| / 2) ^ 2 ≤ (u + k) ^ 2 := by
    rw [← sq_abs (u + k)]; exact pow_le_pow_left₀ (by positivity) hd 2
  rw [Real.rpow_neg hpos.le, Real.rpow_two]
  have hu2 : 0 < (u + k) ^ 2 := lt_of_lt_of_le (by positivity) h2
  rw [div_le_iff₀ (by positivity)]
  have : 4 / π ^ 2 * (|(k : ℝ)| ^ 2)⁻¹ * (π ^ 2 * (u + k) ^ 2) = 4 * (u + k) ^ 2 / |(k : ℝ)| ^ 2 := by
    field_simp
  rw [this, le_div_iff₀ (by positivity)]
  nlinarith [h2]

theorem summable_negMulLog_qk (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    Summable fun k : ℤ => Real.negMulLog (qk u k) := by
  have hg : Summable fun k : ℤ => 4 * (4 / π ^ 2) ^ ((3 : ℝ) / 4) * |(k : ℝ)| ^ (-((3 : ℝ) / 2)) := by
    exact (Real.summable_abs_int_rpow (b := 3 / 2) (by norm_num)).mul_left
      (4 * (4 / π ^ 2) ^ ((3 : ℝ) / 4))
  refine Summable.of_norm_bounded_eventually hg ?_
  have hfin : ({k : ℤ | |k| < 2} : Set ℤ).Finite := by
    refine (Set.finite_Icc (-1 : ℤ) 1).subset fun k hk => ?_
    simp only [Set.mem_setOf_eq] at hk
    rw [Set.mem_Icc]; constructor <;> [skip; skip] <;> (cases' abs_lt.1 hk with a b; omega)
  filter_upwards [hfin.compl_mem_cofinite] with k hk
  have hk2 : 2 ≤ |k| := by
    have := hk; simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_lt] at this; exact this
  have hq0 : 0 ≤ qk u k := qk_nonneg u k
  have hq1 := qk_le_one u hu0 hu1 k
  have hnn : 0 ≤ Real.negMulLog (qk u k) := Real.negMulLog_nonneg hq0 hq1
  rw [Real.norm_of_nonneg hnn]
  rcases hq0.eq_or_lt with h0 | hpos
  · rw [← h0, Real.negMulLog_zero]; positivity
  have hb := qk_le_of_abs u hu0 hu1 k hk2
  have hkpos : 0 < |(k : ℝ)| := by
    have : (2 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hk2
    linarith
  calc Real.negMulLog (qk u k) ≤ 4 * (qk u k) ^ ((3 : ℝ) / 4) := negMulLog_le_rpow hpos
    _ ≤ 4 * ((4 / π ^ 2 * |(k : ℝ)| ^ (-(2 : ℝ))) ^ ((3 : ℝ) / 4)) := by
        gcongr
    _ = 4 * (4 / π ^ 2) ^ ((3 : ℝ) / 4) * |(k : ℝ)| ^ (-((3 : ℝ) / 2)) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hkpos.le]
        ring_nf

end DigitSums.H1.Q13246
end
