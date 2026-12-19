import Mathlib
import DigitSums.H1A.GapLetterZFR
import DigitSums.H1A.InternalSpecs
/-!
# Numerical lemmas for the one-letter reduction
-/

namespace LetterRed

open DigitSums.H1A.InternalSpecs

noncomputable section

lemma log_two_gt : (0.69 : ℝ) < Real.log 2 := by
  have := Real.log_two_gt_d9; linarith

lemma log_two_lt_one : Real.log 2 < 1 := by
  have := Real.log_two_lt_d9; linarith

lemma log_le_of_le_two_pow {X n : ℕ} (hX : X ≤ 2 ^ n) : Real.log X ≤ n := by
  rcases Nat.eq_zero_or_pos X with h0 | hpos
  · subst h0; simp
  have h1 : Real.log X ≤ Real.log ((2 : ℝ) ^ n) :=
    Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hX)
  rw [Real.log_pow] at h1
  have := log_two_lt_one
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

lemma log_ge_of_two_pow_le {X n : ℕ} (hX : 2 ^ n ≤ X) : (n : ℝ) * Real.log 2 ≤ Real.log X := by
  have h1 : Real.log ((2 : ℝ) ^ n) ≤ Real.log X :=
    Real.log_le_log (by positivity) (by exact_mod_cast hX)
  rwa [Real.log_pow] at h1

lemma two_pow_le_rpow {X J k : ℕ} (hX : 2 ^ k ≤ X) (hJ : 100 * J ≤ k) :
    (2 : ℝ) ^ J ≤ (X : ℝ) ^ (1 / 100 : ℝ) := by
  have h1 : (2 : ℝ) ^ (100 * J) ≤ X := by
    calc (2 : ℝ) ^ (100 * J) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hJ
      _ ≤ X := by exact_mod_cast hX
  have h2 : ((2 : ℝ) ^ (100 * J)) ^ (1 / 100 : ℝ) = 2 ^ J := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    push_cast
    rw [show (100 * (J : ℝ) * (1 / 100)) = J by ring, Real.rpow_natCast]
  rw [← h2]
  exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)

lemma rpow_le_two_pow {X n m : ℕ} (hX : X ≤ 2 ^ n) (hm : 999 * n ≤ 1000 * m) :
    (X : ℝ) ^ (999 / 1000 : ℝ) ≤ (2 : ℝ) ^ m := by
  have h1 : (X : ℝ) ^ (999 / 1000 : ℝ) ≤ ((2 : ℝ) ^ n) ^ (999 / 1000 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hX) (by norm_num)
  refine le_trans h1 ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have : (999 * n : ℕ) ≤ (1000 * m : ℕ) := hm
  have : (999 : ℝ) * n ≤ 1000 * m := by exact_mod_cast this
  linarith

lemma rpow_neg_le {X k κ : ℕ} (hX : 2 ^ k ≤ X) (hκ : 1000 * κ ≤ k) :
    (X : ℝ) ^ (-(1 / 1000) : ℝ) ≤ Real.exp (-(Real.log 2 * κ)) := by
  have hXpos : (0 : ℝ) < X := by
    have : (0 : ℝ) < 2 ^ k := by positivity
    exact lt_of_lt_of_le this (by exact_mod_cast hX)
  rw [Real.rpow_def_of_pos hXpos, Real.exp_le_exp]
  have h1 := log_ge_of_two_pow_le hX
  have h2 : (1000 * κ : ℕ) ≤ k := hκ
  have h3 : (1000 : ℝ) * κ ≤ k := by exact_mod_cast h2
  have hl := log_two_gt
  nlinarith

lemma exp_le_of_two_pow {X k : ℕ} (hX : 2 ^ k ≤ X) (hk : 300 ≤ k) : Real.exp 200 ≤ X := by
  have h1 : Real.exp 200 ≤ (2 : ℝ) ^ k := by
    rw [← Real.exp_log (show (0 : ℝ) < 2 ^ k by positivity), Real.exp_le_exp, Real.log_pow]
    have := log_two_gt
    have : (300 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  exact le_trans h1 (by exact_mod_cast hX)

/-- `log X / X(log X) ≥ gapY(n)/2` for `2^{n-2} ≤ X ≤ 2^n`. -/
lemma ratio_ge_gapY {X n : ℕ} (hn : 8 ≤ n) (hX1 : 2 ^ (n - 2) ≤ X) (hX2 : X ≤ 2 ^ n) :
    gapY n / 2 ≤ Real.log X / GapLetter.Xz (Real.log X) := by
  set L := Real.log X with hL
  have hnR : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hLlo : (n : ℝ) / 4 ≤ L := by
    have h1 := log_ge_of_two_pow_le hX1
    have h2 : ((n - 2 : ℕ) : ℝ) = n - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [h2] at h1
    have := log_two_gt
    nlinarith
  have hLhi : L ≤ n := log_le_of_le_two_pow hX2
  have hLpos : 0 < L := by linarith
  have h2L : 1 < 2 * L := by linarith
  have hlog2L : 0 < Real.log (2 * L) := Real.log_pos h2L
  have hlog2n : Real.log (2 * L) ≤ Real.log (2 * (n : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  unfold GapLetter.Xz
  rw [Real.mul_rpow hLpos.le hlog2L.le]
  have hsplit : L = L ^ (1 / 4 : ℝ) * L ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hLpos]; norm_num
  have hBpos : 0 < Real.log (2 * L) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hlog2L _
  have hq : L / (L ^ (3 / 4 : ℝ) * Real.log (2 * L) ^ (3 / 4 : ℝ)) =
      L ^ (1 / 4 : ℝ) / Real.log (2 * L) ^ (3 / 4 : ℝ) := by
    have : 0 < L ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hLpos _
    rw [div_eq_div_iff (by positivity) hBpos.ne', ← mul_assoc, ← hsplit]
  rw [hq]
  have hA : (n : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ L ^ (1 / 4 : ℝ) := by
    have h16 : ((n : ℝ) / 16) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) / 2 := by
      rw [Real.div_rpow (by positivity) (by norm_num)]
      congr 1
      rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [← h16]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hB : Real.log (2 * L) ^ (3 / 4 : ℝ) ≤ Real.log (2 * (n : ℝ)) ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow hlog2L.le hlog2n (by norm_num)
  have hlog2nP : 0 < Real.log (2 * (n : ℝ)) := Real.log_pos (by linarith)
  have hCpos : 0 < Real.log (2 * (n : ℝ)) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hlog2nP _
  unfold gapY
  rw [div_div, div_le_div_iff₀ (by linarith) hBpos]
  calc (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (2 * L) ^ (3 / 4 : ℝ)
      ≤ (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (2 * (n : ℝ)) ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
    _ = ((n : ℝ) ^ (1 / 4 : ℝ) / 2) * (Real.log (2 * (n : ℝ)) ^ (3 / 4 : ℝ) * 2) := by ring
    _ ≤ L ^ (1 / 4 : ℝ) * (Real.log (2 * (n : ℝ)) ^ (3 / 4 : ℝ) * 2) :=
        mul_le_mul_of_nonneg_right hA (by linarith)
    _ = _ := by ring

end

end LetterRed
