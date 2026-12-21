import DigitSums.H1.D1220.B3PCFL26

/-!
# D1220 / (b3): Q13198, polynomial size of every logarithmic quantity: `Λ = c n^b`
-/

namespace D1220.B3

open SpecB1B5 D1220.B3Div
open scoped BigOperators Classical
open Finset

theorem Lg_le_of_le_exp (x : ℕ) (a : ℝ) (hx : 1 ≤ x) (h : (x : ℝ) ≤ Real.exp a) : Lg x ≤ 1 + a := by
  unfold Lg
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have := Real.log_le_log hx0 h
  rw [Real.log_exp] at this
  linarith

theorem lam_bounds (b n U0 Q0 J l : ℕ) (BF : ℝ) (hb : 2 ≤ b) (hn : 1 ≤ n) (hBF : 0 < BF)
    (hU : 1 ≤ U0) (hQ : 1 ≤ Q0) (hJ : 1 ≤ J) (hUb : U0 ≤ b ^ n) (hQb : Q0 ≤ b ^ n)
    (hXb : U0 * Q0 ≤ b ^ n) (hJn : (J : ℝ) ≤ (n : ℝ) ^ BF) (hl : l ≤ n) :
    let Λ : ℝ := (b : ℝ) * 2 ^ b * (3 + BF + 2 * Real.log b) * (n : ℝ) ^ b
    1 ≤ Λ ∧ Lg U0 ≤ Λ ∧ Lg Q0 ≤ Λ ∧ Lg (2 * J * (U0 * Q0)) ≤ Λ ∧
      ((Nat.log 2 (U0 * Q0) : ℕ) + 1 : ℝ) ≤ Λ ∧ (((b ^ l).divisors.card : ℕ) : ℝ) ≤ Λ ∧
      1 + Real.log J ≤ Λ := by
  intro Λ
  have hb0 : (0 : ℝ) < b := by positivity
  have hb1 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hlogb : 0 < Real.log b := Real.log_pos (by linarith)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hnb : (n : ℝ) ≤ (n : ℝ) ^ b := by
    calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (n : ℝ) ^ b := pow_le_pow_right₀ hnR (by omega)
  have h2b : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
  set c : ℝ := (3 + BF + 2 * Real.log b) with hc
  have hc3 : 3 ≤ c := by rw [hc]; linarith
  have hb2b : (1 : ℝ) ≤ (b : ℝ) * 2 ^ b := by nlinarith
  have hcΛ : c * (n : ℝ) ≤ Λ := by
    have : c ≤ (b : ℝ) * 2 ^ b * c := by nlinarith
    calc c * n ≤ (b : ℝ) * 2 ^ b * c * n := by nlinarith
      _ ≤ (b : ℝ) * 2 ^ b * c * (n : ℝ) ^ b := by
          have : 0 ≤ (b : ℝ) * 2 ^ b * c := by positivity
          exact mul_le_mul_of_nonneg_left hnb this
  have hlogn : Real.log n ≤ n := by
    have := Real.log_le_sub_one_of_pos hn0; linarith
  have hBn : (b : ℝ) ^ n = ((b ^ n : ℕ) : ℝ) := by push_cast; rfl
  have hlogB : Real.log ((b ^ n : ℕ) : ℝ) = n * Real.log b := by
    rw [← hBn, Real.log_pow]
  have hlogX : ∀ x : ℕ, 1 ≤ x → x ≤ b ^ n → Real.log x ≤ n * Real.log b := by
    intro x hx hxb
    have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
    have := Real.log_le_log hx0 (show (x : ℝ) ≤ ((b ^ n : ℕ) : ℝ) by exact_mod_cast hxb)
    rwa [hlogB] at this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ c * n := by nlinarith
    linarith
  · have := hlogX U0 hU hUb
    unfold Lg
    have h5 : 1 + (n : ℝ) * Real.log b ≤ c * n := by rw [hc]; nlinarith
    linarith
  · have := hlogX Q0 hQ hQb
    unfold Lg
    have h5 : 1 + (n : ℝ) * Real.log b ≤ c * n := by rw [hc]; nlinarith
    linarith
  · have hX1 : 1 ≤ U0 * Q0 := Nat.mul_pos (by omega) (by omega)
    have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ
    have hXpos : (0 : ℝ) < ((U0 * Q0 : ℕ) : ℝ) := by exact_mod_cast hX1
    unfold Lg
    have e : ((2 * J * (U0 * Q0) : ℕ) : ℝ) = 2 * (J : ℝ) * ((U0 * Q0 : ℕ) : ℝ) := by push_cast; ring
    rw [e, Real.log_mul (by positivity) hXpos.ne', Real.log_mul (by norm_num) hJpos.ne']
    have h1 : Real.log (J : ℝ) ≤ BF * n := by
      have := Real.log_le_log hJpos hJn
      rw [Real.log_rpow hn0] at this
      nlinarith [mul_le_mul_of_nonneg_left hlogn hBF.le]
    have h2 := hlogX (U0 * Q0) hX1 hXb
    have h3 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have h5 : 1 + (Real.log 2 + (Real.log J + Real.log ((U0 * Q0 : ℕ) : ℝ))) ≤ c * n := by
      push_cast at h2 ⊢
      rw [hc]; nlinarith
    linarith
  · have hX1 : 1 ≤ U0 * Q0 := Nat.mul_pos (by omega) (by omega)
    have h1 : (2 : ℝ) ^ (Nat.log 2 (U0 * Q0)) ≤ ((U0 * Q0 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h2 := hlogX (U0 * Q0) hX1 hXb
    have h3 : (Nat.log 2 (U0 * Q0) : ℝ) * Real.log 2 ≤ n * Real.log b := by
      have := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at this
      linarith
    have h4 : (Nat.log 2 (U0 * Q0) : ℝ) ≤ 2 * (n * Real.log b) := by
      have hL0 : (0 : ℝ) ≤ Nat.log 2 (U0 * Q0) := Nat.cast_nonneg _
      nlinarith
    have h5 : 2 * ((n : ℝ) * Real.log b) + 1 ≤ c * n := by rw [hc]; nlinarith
    linarith
  · have hcd := card_divisors_pow_le b l (by omega)
    have hl1 : ((l : ℝ) + 1) ≤ 2 * n := by
      have : (l : ℝ) ≤ n := by exact_mod_cast hl
      linarith
    have h5 : ((l : ℝ) + 1) ^ b ≤ (2 * (n : ℝ)) ^ b := pow_le_pow_left₀ (by positivity) hl1 b
    rw [mul_pow] at h5
    have : (b : ℝ) * ((l : ℝ) + 1) ^ b ≤ (b : ℝ) * (2 ^ b * (n : ℝ) ^ b) :=
      mul_le_mul_of_nonneg_left h5 hb0.le
    have hΛ' : (b : ℝ) * (2 ^ b * (n : ℝ) ^ b) ≤ Λ := by
      have : (b : ℝ) * (2 ^ b * (n : ℝ) ^ b) ≤ (b : ℝ) * 2 ^ b * c * (n : ℝ) ^ b := by
        have hp : 0 ≤ (b : ℝ) * 2 ^ b * (n : ℝ) ^ b := by positivity
        nlinarith
      exact this
    linarith
  · have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ
    have := Real.log_le_log hJpos hJn
    rw [Real.log_rpow hn0] at this
    have h5 : 1 + BF * n ≤ c * n := by rw [hc]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hlogn hBF.le]

end D1220.B3
