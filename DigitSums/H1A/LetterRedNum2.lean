import Mathlib
import DigitSums.H1A.LetterRedNum
import DigitSums.H1A.Spec
/-!
# Numerical lemmas for the final assembly
-/

namespace LetterRed

open DigitSums.H1A.InternalSpecs DigitSums.H1A.Spec

noncomputable section

lemma log_two_n_pos {n : ℕ} (hn : 1 ≤ n) : 0 < Real.log (2 * (n : ℝ)) :=
  Real.log_pos (by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                   linarith)

lemma one_le_log_two_n {n : ℕ} (hn : 2 ≤ n) : 1 ≤ Real.log (2 * (n : ℝ)) := by
  have h : (4 : ℝ) ≤ 2 * n := by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                                 linarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9; linarith

lemma gapY_nonneg (n : ℕ) : 0 ≤ gapY n := by
  unfold gapY
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · exact div_nonneg (by positivity) (Real.rpow_nonneg (log_two_n_pos h).le _)

lemma gapY_le_rpow {n : ℕ} (hn : 2 ≤ n) : gapY n ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
  unfold gapY
  have h1 := one_le_log_two_n hn
  apply div_le_self (by positivity)
  exact Real.one_le_rpow h1 (by norm_num)

lemma Z_le_rpow {n : ℕ} (hn : 2 ≤ n) : Z n ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
  unfold Z
  have h1 := one_le_log_two_n hn
  apply div_le_self (by positivity)
  exact Real.one_le_rpow h1 (by norm_num)

lemma Z_mul_log {n : ℕ} (hn : 1 ≤ n) : Z n * Real.log (2 * (n : ℝ)) = gapY n := by
  unfold Z gapY
  have h1 := log_two_n_pos hn
  have e : Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ) =
      Real.log (2 * (n : ℝ)) ^ (3 / 4 : ℝ) * Real.log (2 * (n : ℝ)) := by
    rw [show (7 / 4 : ℝ) = 3 / 4 + 1 by norm_num, Real.rpow_add h1, Real.rpow_one]
  rw [e]
  have : 0 < Real.log (2 * (n : ℝ)) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos h1 _
  field_simp

/-- `n^{1/4} < s + 1` for `s = √√n`. -/
lemma rpow_quarter_lt (n : ℕ) : (n : ℝ) ^ (1 / 4 : ℝ) < (Nat.sqrt (Nat.sqrt n) : ℝ) + 1 := by
  set s := Nat.sqrt (Nat.sqrt n)
  have h1 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  have h2 : Nat.sqrt n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt _
  have h3 : n < ((s + 1) * (s + 1)) * ((s + 1) * (s + 1)) := by
    have : Nat.sqrt n + 1 ≤ (s + 1) * (s + 1) := h2
    calc n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := h1
      _ ≤ _ := Nat.mul_le_mul this this
  have h4 : (n : ℝ) < ((s : ℝ) + 1) ^ (4 : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have : ((n : ℕ) : ℝ) < (((s + 1) * (s + 1)) * ((s + 1) * (s + 1)) : ℕ) := by exact_mod_cast h3
    push_cast at this; nlinarith
  have := Real.rpow_lt_rpow (by positivity) h4 (show (0 : ℝ) < 1 / 4 by norm_num)
  rwa [← Real.rpow_mul (by positivity), show (4 : ℝ) * (1 / 4) = 1 by norm_num,
    Real.rpow_one] at this

lemma sqrt_sqrt_pow_le (n : ℕ) : let s := Nat.sqrt (Nat.sqrt n); s * s * (s * s) ≤ n := by
  intro s
  have h1 : s * s ≤ Nat.sqrt n := Nat.sqrt_le _
  have h2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  calc s * s * (s * s) ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul h1 h1
    _ ≤ n := h2

/-- `(n+1)^D e^{−δ gapY(n)}` is bounded. -/
lemma poly_exp_bounded (δ : ℝ) (hδ : 0 < δ) (D : ℕ) :
    ∃ M₀ : ℝ, ∀ n : ℕ, 1 ≤ n → ((n : ℝ) + 1) ^ D * Real.exp (-(δ * gapY n)) ≤ M₀ := by
  refine ⟨2 ^ D * (Nat.factorial (8 * D) : ℝ) * (12 / δ) ^ (8 * D), fun n hn => ?_⟩
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set y := (n : ℝ) ^ (1 / 8 : ℝ) with hy
  have hy0 : 0 ≤ y := by positivity
  -- log(2n)^{3/4} ≤ 12 n^{1/8}
  have hlog := log_two_n_pos hn
  have hL1 : Real.log (2 * (n : ℝ)) ≤ 6 * (2 * (n : ℝ)) ^ (1 / 6 : ℝ) := by
    have := Real.log_le_rpow_div (x := 2 * (n : ℝ)) (by positivity) (show (0 : ℝ) < 1 / 6 by norm_num)
    linarith [show (2 * (n : ℝ)) ^ (1 / 6 : ℝ) / (1 / 6) = 6 * (2 * (n : ℝ)) ^ (1 / 6 : ℝ) by ring]
  have hL2 : Real.log (2 * (n : ℝ)) ^ (3 / 4 : ℝ) ≤ 12 * y := by
    calc Real.log (2 * (n : ℝ)) ^ (3 / 4 : ℝ) ≤ (6 * (2 * (n : ℝ)) ^ (1 / 6 : ℝ)) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow hlog.le hL1 (by norm_num)
      _ = 6 ^ (3 / 4 : ℝ) * (2 : ℝ) ^ (1 / 8 : ℝ) * y := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity),
            Real.mul_rpow (by norm_num) (by positivity), hy]
          norm_num; ring
      _ ≤ 6 * 2 * y := by
          gcongr
          · calc (6 : ℝ) ^ (3 / 4 : ℝ) ≤ 6 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 6 := Real.rpow_one 6
          · calc (2 : ℝ) ^ (1 / 8 : ℝ) ≤ 2 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
      _ = 12 * y := by ring
  have hn4 : (n : ℝ) ^ (1 / 4 : ℝ) = y * y := by
    rw [hy, ← Real.rpow_add (by positivity)]; norm_num
  have hypos : 0 < y := by positivity
  have hgap : y / 12 ≤ gapY n := by
    unfold gapY
    rw [hn4, le_div_iff₀ (Real.rpow_pos_of_pos hlog _)]
    nlinarith
  -- (n+1)^D ≤ 2^D y^{8D}
  have hyn : y ^ (8 * D) = (n : ℝ) ^ D := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    push_cast; rw [show (1 / 8 : ℝ) * (8 * D) = (D : ℝ) by ring, Real.rpow_natCast]
  have hpow : ((n : ℝ) + 1) ^ D ≤ 2 ^ D * y ^ (8 * D) := by
    rw [hyn, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) D
  -- y^{8D} e^{-(δ/12) y} ≤ (8D)! (12/δ)^{8D}
  have hexp := Real.pow_div_factorial_le_exp (x := δ / 12 * y) (by positivity) (8 * D)
  have hfac : (0 : ℝ) < Nat.factorial (8 * D) := by exact_mod_cast Nat.factorial_pos _
  have hkey : y ^ (8 * D) * Real.exp (-(δ / 12 * y)) ≤ (Nat.factorial (8 * D) : ℝ) * (12 / δ) ^ (8 * D) := by
    rw [div_le_iff₀ hfac, mul_pow] at hexp
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have e : (12 / δ) ^ (8 * D) * (δ / 12) ^ (8 * D) = 1 := by
      rw [← mul_pow, show 12 / δ * (δ / 12) = 1 by field_simp, one_pow]
    calc y ^ (8 * D) = (12 / δ) ^ (8 * D) * ((δ / 12) ^ (8 * D) * y ^ (8 * D)) := by
          rw [← mul_assoc, e, one_mul]
      _ ≤ (12 / δ) ^ (8 * D) * (Real.exp (δ / 12 * y) * (Nat.factorial (8 * D) : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by ring
  have hE : Real.exp (-(δ * gapY n)) ≤ Real.exp (-(δ / 12 * y)) := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    calc δ / 12 * y = δ * (y / 12) := by ring
      _ ≤ δ * gapY n := mul_le_mul_of_nonneg_left hgap hδ.le
  calc ((n : ℝ) + 1) ^ D * Real.exp (-(δ * gapY n))
      ≤ (2 ^ D * y ^ (8 * D)) * Real.exp (-(δ / 12 * y)) :=
        mul_le_mul hpow hE (Real.exp_pos _).le (by positivity)
    _ = 2 ^ D * (y ^ (8 * D) * Real.exp (-(δ / 12 * y))) := by ring
    _ ≤ 2 ^ D * ((Nat.factorial (8 * D) : ℝ) * (12 / δ) ^ (8 * D)) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = _ := by ring

end

end LetterRed
