import Mathlib

/-!
# L080: Exact Exponent & Factorization Arithmetic for `Q133` Theorem 1.1 (`Q133ExponentArithmetic`)

Formalizes `notes/lean-exchange/tasks/L080-q133-exponent-arithmetic.md` (backing
`notes/exchange/out/gemini/Q133/almost_all_shifts_p1_v1.md`, Lemmas 1.2–1.3).

## Main Theorems (Zero `sorry`, Zero `axiom`, Zero `native_decide`)
1. `binom_18_9_div_pow`, `binom_14_7_div_pow`, `binom_12_6_div_pow`:
   exact rational evaluations `12155 / 65536`, `429 / 2048`, `231 / 1024`.
2. `beta_18_gt_two_thirds_rat` (& `beta_18_gt_two_thirds_real`):
   `(65536 / 12155 : ℚ) ^ 3 > 100` (and real `log_10(4^9 / C(18, 9)) > 2 / 3`).
3. `beta_14_gt_two_thirds_rat` & `beta_12_lt_two_thirds_rat`:
   `(2048 / 429 : ℚ) ^ 3 > 100` and `(1024 / 231 : ℚ) ^ 3 < 100`.
4. `beta_18_gt_29_40_rat` & `shell_exponent_lt_neg_one_twentieth`:
   `(65536 / 12155 : ℚ) ^ 40 > 10 ^ 29`, `(1 - 2 * β) / 9 < -1 / 20` for any `β > 29 / 40`,
   and real `(1 - 2 * beta10_18) / 9 < -1 / 20`.
5. `far_minor_exponent_neg` & `far_minor_exponent_18_neg`:
   `(2 / 3 - β) / 9 < 0` for any `β > 2 / 3`, and real `(2 / 3 - beta10_18) / 9 < 0`.
6. `prime_factors_10_pow_add_1`, `factorizations_10_pow_add_1`, and `squarefree_10_pow_add_1`:
   primality of every prime factor `{7, 11, 13, 17, 73, 101, 137, 9091, 9901, 909091, 5882353}`,
   exact factorizations of `10^t + 1` for `t = 1..8`, and `Squarefree (10 ^ t + 1)` for all `1 ≤ t ≤ 8`.
-/

namespace DigitSums.Q133ExponentArithmetic

/-! ## 1. Exact Central Binomial / `4^p` Ratios over `ℚ` -/

theorem binom_18_9_div_pow :
    (Nat.choose 18 9 : ℚ) / (4 : ℚ) ^ 9 = 12155 / 65536 := by
  norm_num [Nat.choose]

theorem binom_14_7_div_pow :
    (Nat.choose 14 7 : ℚ) / (4 : ℚ) ^ 7 = 429 / 2048 := by
  norm_num [Nat.choose]

theorem binom_12_6_div_pow :
    (Nat.choose 12 6 : ℚ) / (4 : ℚ) ^ 6 = 231 / 1024 := by
  norm_num [Nat.choose]

/-! ## 2 & 3. Rational Log-Free Thresholds for `β(18)`, `β(14)`, and `β(12)` -/

theorem beta_18_gt_two_thirds_rat :
    ((65536 : ℚ) / 12155) ^ 3 > 100 := by
  norm_num

theorem beta_14_gt_two_thirds_rat :
    ((2048 : ℚ) / 429) ^ 3 > 100 := by
  norm_num

theorem beta_12_lt_two_thirds_rat :
    ((1024 : ℚ) / 231) ^ 3 < 100 := by
  norm_num

/-! ## 4 & 5. Shell Exponent `< -1/20` (`β(18) > 29/40`) & Far-Minor Exponent `< 0` -/

theorem beta_18_gt_29_40_rat :
    ((65536 : ℚ) / 12155) ^ 40 > (10 : ℚ) ^ 29 := by
  norm_num

theorem shell_exponent_lt_neg_one_twentieth {β : ℚ} (hβ : β > 29 / 40) :
    (1 - 2 * β) / 9 < -1 / 20 := by
  linarith

theorem far_minor_exponent_neg {β : ℚ} (hβ : β > 2 / 3) :
    (2 / 3 - β) / 9 < 0 := by
  linarith

/-- Real base-10 moment exponent `β(2p) := log_10(4^p / C(2p, p))`. -/
noncomputable def beta10 (two_p : ℕ) : ℝ :=
  Real.log (((4 : ℝ) ^ (two_p / 2)) / (Nat.choose two_p (two_p / 2) : ℝ)) / Real.log 10

lemma ratio_18_eq : (((4 : ℝ) ^ (18 / 2)) / (Nat.choose 18 (18 / 2) : ℝ)) = 65536 / 12155 := by
  norm_num [Nat.choose]

theorem beta_18_gt_two_thirds_real : beta10 18 > 2 / 3 := by
  unfold beta10
  rw [ratio_18_eq]
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  rw [gt_iff_lt, div_lt_div_iff₀ (by norm_num) hlog10]
  have hpow : (10 : ℝ) ^ 2 < ((65536 : ℝ) / 12155) ^ 3 := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

theorem shell_exponent_18_real : (1 - 2 * beta10 18) / 9 < -1 / 20 := by
  have hbeta : beta10 18 > 29 / 40 := by
    unfold beta10
    rw [ratio_18_eq]
    have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
    rw [gt_iff_lt, div_lt_div_iff₀ (by norm_num) hlog10]
    have hpow : (10 : ℝ) ^ 29 < ((65536 : ℝ) / 12155) ^ 40 := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  linarith

theorem far_minor_exponent_18_neg : (2 / 3 - beta10 18) / 9 < 0 := by
  have := beta_18_gt_two_thirds_real
  linarith

/-! ## 6. Exact Prime Factorizations & Squarefreeness of `10^t + 1` for `t = 1..8` -/

theorem prime_factors_10_pow_add_1 :
    Nat.Prime 7 ∧ Nat.Prime 11 ∧ Nat.Prime 13 ∧ Nat.Prime 17 ∧
    Nat.Prime 73 ∧ Nat.Prime 101 ∧ Nat.Prime 137 ∧
    Nat.Prime 9091 ∧ Nat.Prime 9901 ∧ Nat.Prime 909091 ∧ Nat.Prime 5882353 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem factorizations_10_pow_add_1 :
    10 ^ 1 + 1 = 11 ∧
    10 ^ 2 + 1 = 101 ∧
    10 ^ 3 + 1 = 7 * 11 * 13 ∧
    10 ^ 4 + 1 = 73 * 137 ∧
    10 ^ 5 + 1 = 11 * 9091 ∧
    10 ^ 6 + 1 = 101 * 9901 ∧
    10 ^ 7 + 1 = 11 * 909091 ∧
    10 ^ 8 + 1 = 17 * 5882353 := by
  norm_num

private lemma sqfree_mul_of_coprime {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (hab : Nat.Coprime a b) : Squarefree (a * b) :=
  Nat.squarefree_mul_iff.mpr ⟨hab, ha, hb⟩

theorem squarefree_10_pow_add_1 :
    ∀ t ∈ Finset.Icc 1 8, Squarefree (10 ^ t + 1) := by
  obtain ⟨hp7, hp11, hp13, hp17, hp73, hp101, hp137, hp9091, hp9901, hp909091, hp5882353⟩ :=
    prime_factors_10_pow_add_1
  obtain ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8⟩ := factorizations_10_pow_add_1
  intro t ht
  simp only [Finset.mem_Icc] at ht
  rcases ht with ⟨ht1, ht8⟩
  interval_cases t
  · rw [hf1]; exact hp11.squarefree
  · rw [hf2]; exact hp101.squarefree
  · rw [hf3]
    exact sqfree_mul_of_coprime
      (sqfree_mul_of_coprime hp7.squarefree hp11.squarefree (by norm_num))
      hp13.squarefree (by norm_num)
  · rw [hf4]; exact sqfree_mul_of_coprime hp73.squarefree hp137.squarefree (by norm_num)
  · rw [hf5]; exact sqfree_mul_of_coprime hp11.squarefree hp9091.squarefree (by norm_num)
  · rw [hf6]; exact sqfree_mul_of_coprime hp101.squarefree hp9901.squarefree (by norm_num)
  · rw [hf7]; exact sqfree_mul_of_coprime hp11.squarefree hp909091.squarefree (by norm_num)
  · rw [hf8]; exact sqfree_mul_of_coprime hp17.squarefree hp5882353.squarefree (by norm_num)

#print axioms binom_18_9_div_pow
#print axioms binom_14_7_div_pow
#print axioms binom_12_6_div_pow
#print axioms beta_18_gt_two_thirds_rat
#print axioms beta_14_gt_two_thirds_rat
#print axioms beta_12_lt_two_thirds_rat
#print axioms beta_18_gt_29_40_rat
#print axioms shell_exponent_lt_neg_one_twentieth
#print axioms far_minor_exponent_neg
#print axioms beta_18_gt_two_thirds_real
#print axioms shell_exponent_18_real
#print axioms far_minor_exponent_18_neg
#print axioms prime_factors_10_pow_add_1
#print axioms factorizations_10_pow_add_1
#print axioms squarefree_10_pow_add_1

end DigitSums.Q133ExponentArithmetic
