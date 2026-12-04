import DigitSums.SquarefreeFourier

/-!
# Paper IV, Lemma `lem:P`: the doubling lemma

Paper: `papers/paper-IV-progressions/long_progressions.tex`, proof of Lemma `lem:P`, the paragraph
"A doubling lemma".

Let `y` be a nonzero element of `ℚ/ℤ` with odd denominator dividing `b ≥ 3`, written `y = c/b`
with `b ∤ c`, and `n = ⌈log₂ b⌉` (`Nat.clog 2 b`). For every `r` and every level `s`, some
`d ∈ [3r, 3r + n)` has `‖(2^d - 1) 2^s y‖ ≥ 1/8` (`doubling`). The proof is the paper's: otherwise
`‖2^d y_s‖ < 1/4` for `d ∈ [3r, 3r + n - 2]`, so the distances of `z = 2^{3r} y_s` double
`n - 2` times, while `‖z‖ ≥ 1/b` and `2^{n-2}/b ≥ 1/4`. Only this step of Lemma `lem:P` is
formalized; the slots, the involution and the bound on `|Ê(θ)|` are not.
-/

namespace DigitSums

/-- If `‖2^i z‖ < 1/4` for `i < k`, then `‖2^k z‖ = 2^k ‖z‖`. -/
theorem dnorm_pow_two_mul {z : ℝ} :
    ∀ k, (∀ i < k, dnorm (2 ^ i * z) < 1 / 4) → dnorm (2 ^ k * z) = 2 ^ k * dnorm z
  | 0, _ => by simp
  | k + 1, h => by
    have ih := dnorm_pow_two_mul k (fun i hi => h i (by omega))
    rw [pow_succ, mul_comm ((2 : ℝ) ^ k) 2, mul_assoc, dnorm_two_mul (h k (by omega)), ih]
    ring

/-- **The doubling lemma** (in the proof of Lemma `lem:P`). -/
theorem doubling {c : ℤ} {b : ℕ} (hb : 3 ≤ b) (hodd : b % 2 = 1) (hc : ¬ (b : ℤ) ∣ c)
    (r s : ℕ) : ∃ d, 3 * r ≤ d ∧ d < 3 * r + Nat.clog 2 b ∧
      1 / 8 ≤ dnorm (((2 : ℝ) ^ d - 1) * (2 ^ s * ((c : ℝ) / b))) := by
  set n := Nat.clog 2 b with hn
  set y : ℝ := 2 ^ s * ((c : ℝ) / b) with hy
  have hn2 : 2 ≤ n := by
    rw [hn]
    have : 1 < Nat.clog 2 b := (Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by norm_num; omega)
    omega
  have hbn : b ≤ 2 ^ n := Nat.le_pow_clog (by norm_num) b
  by_contra hcon
  push Not at hcon
  -- `‖2^d y‖ < 1/4` for `3r ≤ d ≤ 3r + n - 2`
  have hsmall : ∀ d, 3 * r ≤ d → d + 1 < 3 * r + n → dnorm (2 ^ d * y) < 1 / 4 := by
    intro d hd1 hd2
    have h1 := hcon d hd1 (by omega)
    have h2 := hcon (d + 1) (by omega) hd2
    have := dnorm_sub_le (((2 : ℝ) ^ (d + 1) - 1) * y) (((2 : ℝ) ^ d - 1) * y)
    rw [show ((2 : ℝ) ^ (d + 1) - 1) * y - ((2 : ℝ) ^ d - 1) * y = 2 ^ d * y by ring] at this
    linarith
  set z := (2 : ℝ) ^ (3 * r) * y with hz
  have hzpow : ∀ i, (2 : ℝ) ^ i * z = 2 ^ (3 * r + i) * y := by
    intro i; rw [hz, ← mul_assoc, ← pow_add, add_comm]
  have hdbl := dnorm_pow_two_mul (z := z) (n - 2) (fun i hi => by
    rw [hzpow]; exact hsmall _ (by omega) (by omega))
  have hlast : dnorm (2 ^ (n - 2) * z) < 1 / 4 := by
    rw [hzpow]; exact hsmall _ (by omega) (by omega)
  -- `‖z‖ ≥ 1/b`
  have hzb : 1 / (b : ℝ) ≤ dnorm z := by
    have hz' : z = ((2 ^ (3 * r + s) * c : ℤ) : ℝ) / (b : ℕ) := by
      rw [hz, hy]; push_cast; rw [pow_add]; ring
    rw [hz']
    apply dnorm_div_ge (by omega)
    intro hdvd
    apply hc
    have hcop : IsCoprime (b : ℤ) (2 ^ (3 * r + s)) := by
      apply IsCoprime.pow_right
      rw [Int.isCoprime_iff_gcd_eq_one]
      have : Nat.gcd b 2 = 1 := by
        rw [Nat.gcd_comm, Nat.gcd_rec]; simp [hodd]
      exact_mod_cast this
    exact hcop.dvd_of_dvd_mul_left hdvd
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hpow : (b : ℝ) ≤ 2 ^ n := by exact_mod_cast hbn
  have h4 : (2 : ℝ) ^ n = 2 ^ (n - 2) * 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  have hge : 1 / 4 ≤ 2 ^ (n - 2) * dnorm z := by
    have : 2 ^ (n - 2) * (1 / (b : ℝ)) ≤ 2 ^ (n - 2) * dnorm z :=
      mul_le_mul_of_nonneg_left hzb (by positivity)
    have h2 : (1 : ℝ) / 4 ≤ 2 ^ (n - 2) * (1 / (b : ℝ)) := by
      rw [mul_one_div, le_div_iff₀ hb0]; nlinarith
    linarith
  rw [hdbl] at hlast
  linarith

end DigitSums

#print axioms DigitSums.doubling
