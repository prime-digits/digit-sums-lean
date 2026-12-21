import DigitSums.H4P.SpecD5.SublatPart2

/-! Q12909 continuation: first elementary step of `thm:carry-contraction`: `K_S ≤ D_S` pointwise
(paper l.1668 "first inequality in eq:carry-dirichlet"). -/

open Finset
open scoped BigOperators

namespace H4P.SpecD5
open H4P.SpecHL

theorem KS_le_DS (S : ℕ) (hS : 1 ≤ S) (θ : ℝ) : KS S θ ≤ DS S θ := by
  have hSr : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hS0 : (0 : ℝ) < S := by linarith
  have hnorm : ‖(1 / (S : ℂ)) * ∑ s ∈ range S, e ((s : ℝ) * θ)‖ ≤ 1 := by
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have : ‖∑ s ∈ range S, e ((s : ℝ) * θ)‖ ≤ S := by
      refine (norm_sum_le _ _).trans ?_
      simp [norm_e]
    rw [one_div, inv_mul_le_iff₀ hS0]; simpa using this
  unfold KS DS
  split_ifs with h0
  · calc _ ≤ (1:ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = 1 := by norm_num
  · have hd : 0 < distZ θ := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
    have hdir := dirichlet_le S θ hd
    have hn : ‖(1 / (S : ℂ)) * ∑ s ∈ range S, e ((s : ℝ) * θ)‖ ≤ 1 / (2 * S * distZ θ) := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
      have h2 : ‖∑ s ∈ range S, e (θ * s)‖ = ‖∑ s ∈ range S, e ((s : ℝ) * θ)‖ := by
        simp_rw [mul_comm θ]
      calc 1 / (S : ℝ) * ‖∑ s ∈ range S, e ((s : ℝ) * θ)‖ ≤ 1 / (S : ℝ) * (1 / (2 * distZ θ)) :=
            mul_le_mul_of_nonneg_left (h2 ▸ hdir) (by positivity)
        _ = 1 / (2 * S * distZ θ) := by field_simp
    refine le_min ?_ ?_
    · calc _ ≤ (1:ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ = 1 := by norm_num
    · set x := (S : ℝ) * distZ θ with hx
      have hx0 : 0 < x := by positivity
      have h1 : ‖(1 / (S : ℂ)) * ∑ s ∈ range S, e ((s : ℝ) * θ)‖ ≤ 1 / (2 * x) := by
        rw [hx]; convert hn using 2; ring
      have h3 : ‖(1 / (S : ℂ)) * ∑ s ∈ range S, e ((s : ℝ) * θ)‖ ^ 2 ≤ (1 / (2 * x)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h4 : (1 / (2 * x)) ^ 2 ≤ 1 / x ∨ x < 1 := by
        by_cases hx1 : 1 ≤ x
        · left
          rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hx0]; nlinarith
        · right; linarith
      rcases h4 with h4 | h4
      · exact h3.trans h4
      · calc _ ≤ (1:ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
          _ = 1 := by norm_num
          _ ≤ 1 / x := by rw [le_div_iff₀ hx0]; linarith

end H4P.SpecD5
