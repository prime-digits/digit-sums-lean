import DigitSums.H4P.SpecD5.SixElem

/-!
# H4P.SpecD5.SixNorm — "for a normalized sum bounded by one the `L^s` norm is at most its mean
square to the power `1/max(2,s)`" (Paper 4 v10.15, proof of `(six-select)`, l. 275).
-/

open Finset

namespace H4P.SpecD5.Six

open H4P.SpecHL

theorem lsNorm_le_meanSq (H : ℕ) (hH : 1 ≤ H) (s : ℝ) (hs : 1 ≤ s) (g : ℕ → ℝ)
    (hg : ∀ h ∈ Icc 1 H, |g h| ≤ 1) :
    lsNorm H s g ≤ avgPow H 2 g ^ (1 / max 2 s) := by
  have hs0 : 0 < s := by linarith
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hnn2 : 0 ≤ avgPow H 2 g := by
    unfold avgPow; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  unfold lsNorm
  rcases le_total 2 s with h2 | h2
  · rw [max_eq_right h2]
    apply Real.rpow_le_rpow
    · unfold avgPow; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    · unfold avgPow
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h hh => ?_) (by positivity)
      have h0 := abs_nonneg (g h)
      have e : |g h| ^ s = |g h| ^ (s - 2) * |g h| ^ (2 : ℝ) := by
        rw [← Real.rpow_add' h0 (by rw [sub_add_cancel]; exact hs0.ne')]; congr 1; ring
      rw [e]
      have : |g h| ^ (s - 2) ≤ 1 := Real.rpow_le_one h0 (hg h hh) (by linarith)
      have h22 : 0 ≤ |g h| ^ (2 : ℝ) := by positivity
      linarith [mul_le_mul_of_nonneg_right this h22]
    · positivity
  · rw [max_eq_left h2]
    -- Jensen with exponent p = 2/s ≥ 1 on the values |g h|^s
    have hp : 1 ≤ 2 / s := by rw [le_div_iff₀ hs0]; linarith
    have hJ := Real.rpow_arith_mean_le_arith_mean_rpow (Icc 1 H)
      (fun _ => 1 / (H : ℝ)) (fun h => |g h| ^ s)
      (fun _ _ => by positivity)
      (by simp [Finset.sum_const, Nat.card_Icc, hHpos.ne'])
      (fun h _ => by positivity) hp
    have e1 : ∀ h, (|g h| ^ s) ^ (2 / s) = |g h| ^ (2 : ℝ) := fun h => by
      rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; field_simp
    simp only [e1, ← Finset.mul_sum] at hJ
    have hnn : 0 ≤ avgPow H s g := by
      unfold avgPow; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    have hA : avgPow H s g ≤ avgPow H 2 g ^ (s / 2) := by
      have hJ' : avgPow H s g ^ (2 / s) ≤ avgPow H 2 g := by unfold avgPow at *; exact hJ
      have := Real.rpow_le_rpow (by positivity) hJ' (by positivity : (0:ℝ) ≤ s / 2)
      rwa [← Real.rpow_mul hnn, show 2 / s * (s / 2) = 1 by field_simp, Real.rpow_one] at this
    calc avgPow H s g ^ (1 / s) ≤ (avgPow H 2 g ^ (s / 2)) ^ (1 / s) :=
          Real.rpow_le_rpow hnn hA (by positivity)
      _ = avgPow H 2 g ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul hnn2]; congr 1; field_simp

end H4P.SpecD5.Six
