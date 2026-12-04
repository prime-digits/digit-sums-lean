import Mathlib
import DigitSums.D8RowResidual7
import DigitSums.D8DivMoments
import DigitSums.UstarBlock
import DigitSums.ParityCarries

/-!
# D8-RES5: Regime 1 of Proposition `pvcc-prop:hbot` (`HbotRegime1 κ`)

Proves `D8RowResidual5.HbotRegime1 κ` for all `0 < κ ≤ 1 / 4`:
* Vaughan's identity (`UstarBlock.vaughan_identity'`) at `U = 2^(L/3)` restricted to odd variables
  via `g m = if Odd m then Hbot n t m * e(ϑ m) else 0`.
* Unified minor-arc `min`-sum bound `regime1_min_sum` covering both Regime 1 subcases:
  - Subcase A (`r > R`): Lemma `pvcc-lem:weyl` (`D8RowResidual6.weylLemma_full`).
  - Subcase B (`r ≤ R`, `|β'| > R / (r * (2^L / 2^t))`): split `r ∤ h` vs `h = r * j`.
* Type I assembly via `D8RowResidual7.typeI_inner`, Abel summation for `log b`, and `regime1_min_sum`.
* Type II assembly without Perron: applying Cauchy–Schwarz with the larger variable `k ~ B` outside
  leaves `k` in an interval `(B, min(2B, x / max(m₁, m₂))]`, to which residue splitting mod `2^t`
  and `regime1_min_sum` apply directly.
-/

set_option autoImplicit false

namespace DigitSums.D8RowResidual8

open Finset Real DigitSums DigitSums.D8Coverage DigitSums.ClassicalIneq
open DigitSums.D8RowResidual DigitSums.D8RowResidual5 DigitSums.D8RowResidual6 DigitSums.D8RowResidual7
open DigitSums.D8DivMoments
open scoped ArithmeticFunction.vonMangoldt

/-! ## Part 1: Elementary moment, dyadic, Abel, and Vaughan helpers -/

private lemma vonMangoldt_le_L {L m : ℕ} (hm : m ≤ 2 ^ L) : Λ m ≤ (L : ℝ) := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  · calc Λ m ≤ Real.log (m : ℝ) := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log ((2 ^ L : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hm0) (by exact_mod_cast hm)
      _ = (L : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      _ ≤ (L : ℝ) * 1 := mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_lt_d9 |>.trans (by norm_num)) (Nat.cast_nonneg L)
      _ = (L : ℝ) := mul_one _

private lemma sum_Icc_vonMangoldt_le {L U : ℕ} (hU : U ≤ 2 ^ L) :
    ∑ m ∈ Icc 1 U, Λ m ≤ (U : ℝ) * (L : ℝ) := by
  calc ∑ m ∈ Icc 1 U, Λ m ≤ ∑ _m ∈ Icc 1 U, (L : ℝ) :=
        sum_le_sum fun m hm => vonMangoldt_le_L ((mem_Icc.1 hm).2.trans hU)
    _ = (U : ℝ) * (L : ℝ) := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp

private lemma sum_tau_sq_Ioc_le {L μ : ℕ} (hL : 200 ≤ L) (hμ1 : 1 ≤ μ) (hμL : μ ≤ L) :
    ∑ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), ((tauk 2 a : ℝ)) ^ 2 ≤
      ((2 ^ (μ - 1) : ℕ) : ℝ) * (L : ℝ) ^ 3 := by
  set A := 2 ^ (μ - 1)
  have h2A_eq : 2 * A = 2 ^ μ := by
    simp only [A]; rw [← pow_succ', show μ - 1 + 1 = μ by omega]
  have h2A_ge1 : (1 : ℝ) ≤ ((2 * A : ℕ) : ℝ) := by
    have : 1 ≤ 2 * A := by rw [h2A_eq]; exact Nat.one_le_pow _ _ (by norm_num)
    exact_mod_cast this
  have hsub : Ioc A (2 * A) ⊆ Ioc 0 ⌊((2 * A : ℕ) : ℝ)⌋₊ := by
    rw [Nat.floor_natCast]; intro a ha; simp only [mem_Ioc] at ha ⊢; omega
  have hlog : Real.log ((2 * A : ℕ) : ℝ) + 3 ≤ (L : ℝ) := by
    have h1 : Real.log ((2 * A : ℕ) : ℝ) ≤ (L : ℝ) * Real.log 2 := by
      rw [h2A_eq]
      calc Real.log ((2 ^ μ : ℕ) : ℝ) = (μ : ℝ) * Real.log 2 := by
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        _ ≤ (L : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hμL) (Real.log_pos (by norm_num)).le
    have hlog2 : Real.log 2 ≤ 0.7 := le_of_lt Real.log_two_lt_d9 |>.trans (by norm_num)
    have hL200 : (200 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    nlinarith
  have hcube : (Real.log ((2 * A : ℕ) : ℝ) + 3) ^ 3 ≤ (L : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hlog 3
  have hA2 : (1 / 6 : ℝ) * ((2 * A : ℕ) : ℝ) ≤ (A : ℝ) := by
    have : ((2 * A : ℕ) : ℝ) = 2 * (A : ℝ) := by push_cast; ring
    rw [this]; linarith
  calc ∑ a ∈ Ioc A (2 * A), ((tauk 2 a : ℝ)) ^ 2
      ≤ ∑ a ∈ Ioc 0 ⌊((2 * A : ℕ) : ℝ)⌋₊, ((tauk 2 a : ℝ)) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    _ ≤ (1 / 6 : ℝ) * ((2 * A : ℕ) : ℝ) * (Real.log ((2 * A : ℕ) : ℝ) + 3) ^ 3 :=
        sum_tau_sq_le h2A_ge1
    _ ≤ (A : ℝ) * (L : ℝ) ^ 3 := mul_le_mul hA2 hcube (by positivity) (by positivity)

private lemma sum_vonMangoldt_sq_Ioc_le {L μ : ℕ} (hμ1 : 1 ≤ μ) (hμL : μ ≤ L) (hL200 : 200 ≤ L) :
    ∑ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), (Λ a : ℝ) ^ 2 ≤
      2 * ((2 ^ (μ - 1) : ℕ) : ℝ) * (L : ℝ) := by
  set A := 2 ^ (μ - 1)
  have h2A_eq : 2 * A = 2 ^ μ := by
    simp only [A]; rw [← pow_succ', show μ - 1 + 1 = μ by omega]
  by_cases hμ18 : 18 ≤ μ
  · have hsub : Ioc A (2 * A) ⊆ Icc 1 (2 ^ μ) := by
      intro a ha; simp only [mem_Ioc, mem_Icc] at ha ⊢; omega
    calc ∑ a ∈ Ioc A (2 * A), (Λ a : ℝ) ^ 2
        ≤ ∑ a ∈ Icc 1 (2 ^ μ), (Λ a : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ ≤ (2 : ℝ) ^ μ * (μ : ℝ) := DigitSums.sum_vonMangoldt_sq_le hμ18
      _ ≤ (2 : ℝ) ^ μ * (L : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hμL) (by positivity)
      _ = 2 * (A : ℝ) * (L : ℝ) := by
          have : (2 : ℝ) ^ μ = 2 * (A : ℝ) := by
            simp only [A]; push_cast; rw [← pow_succ', show μ - 1 + 1 = μ by omega]
          rw [this]
  · push Not at hμ18
    calc ∑ a ∈ Ioc A (2 * A), (Λ a : ℝ) ^ 2
        ≤ ∑ _a ∈ Ioc A (2 * A), (Real.log ((2 ^ 18 : ℕ) : ℝ)) ^ 2 := by
          apply sum_le_sum; intro a ha
          have ha0 : 0 < a := by have := (mem_Ioc.1 ha).1; omega
          have ha_le : a ≤ 2 ^ 18 := by
            have h1 : a ≤ 2 ^ μ := by have := (mem_Ioc.1 ha).2; omega
            exact h1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
          have h1 : Λ a ≤ Real.log ((2 ^ 18 : ℕ) : ℝ) :=
            ArithmeticFunction.vonMangoldt_le_log.trans
              (Real.log_le_log (by exact_mod_cast ha0) (by exact_mod_cast ha_le))
          exact pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg h1 2
      _ = (A : ℝ) * (Real.log ((2 ^ 18 : ℕ) : ℝ)) ^ 2 := by
          rw [sum_const, Nat.card_Ioc, show 2 * A - A = A by omega, nsmul_eq_mul]
      _ ≤ 2 * (A : ℝ) * (L : ℝ) := by
          have hlog18 : Real.log ((2 ^ 18 : ℕ) : ℝ) ≤ 13 := by
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
            have := Real.log_two_lt_d9; push_cast; linarith
          have hsq : (Real.log ((2 ^ 18 : ℕ) : ℝ)) ^ 2 ≤ 169 := by
            have hnn : 0 ≤ Real.log ((2 ^ 18 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
            nlinarith
          have hL200' : (200 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL200
          nlinarith [show (0 : ℝ) ≤ (A : ℝ) by positivity]

private lemma sum_Ioc_dyadic (k₁ k₂ : ℕ) (hk : k₁ ≤ k₂) {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ n ∈ Ioc (2 ^ k₁) (2 ^ k₂), f n =
      ∑ μ ∈ Icc (k₁ + 1) k₂, ∑ n ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), f n := by
  induction k₂, hk using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hsplit : Ioc (2 ^ k₁) (2 ^ (k + 1)) = Ioc (2 ^ k₁) (2 ^ k) ∪ Ioc (2 ^ k) (2 ^ (k + 1)) :=
      (Ioc_union_Ioc_eq_Ioc (Nat.pow_le_pow_right (by norm_num) hk)
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))).symm
    have hdisj : Disjoint (Ioc (2 ^ k₁) (2 ^ k)) (Ioc (2 ^ k) (2 ^ (k + 1))) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [mem_Ioc] at hx1 hx2; omega
    rw [hsplit, sum_union hdisj, ih]
    have hIcc : Icc (k₁ + 1) (k + 1) = insert (k + 1) (Icc (k₁ + 1) k) := by
      ext m; simp only [mem_Icc, mem_insert]; omega
    have hnot : k + 1 ∉ Icc (k₁ + 1) k := by simp
    rw [hIcc, sum_insert hnot, add_comm]
    congr 1
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    simp [this]

private lemma abel_log_sum_le (M : ℕ) (g : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hpart : ∀ N ∈ Icc 1 M, ‖∑ b ∈ Icc 1 N, g b‖ ≤ B) :
    ‖∑ b ∈ Icc 1 M, (Real.log (b : ℝ) : ℂ) * g b‖ ≤ 2 * Real.log ((max M 1 : ℕ) : ℝ) * B := by
  by_cases hM : M = 0
  · subst hM; simp
  · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM
    rw [max_eq_left hM1]
    set S : ℕ → ℂ := fun N => ∑ b ∈ Icc 1 N, g b
    have hS0 : S 0 = 0 := by simp [S]
    have hg : ∀ b ∈ Icc 1 M, g b = S b - S (b - 1) := by
      intro b hb
      have hb1 : 1 ≤ b := (mem_Icc.1 hb).1
      have hIcc : Icc 1 b = insert b (Icc 1 (b - 1)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      have hnot : b ∉ Icc 1 (b - 1) := by simp only [mem_Icc]; omega
      simp only [S, hIcc, sum_insert hnot]; ring
    have hab : ∑ b ∈ Icc 1 M, (Real.log (b : ℝ) : ℂ) * g b =
        (Real.log (M : ℝ) : ℂ) * S M -
          ∑ b ∈ Icc 1 (M - 1), ((Real.log ((b + 1 : ℕ) : ℝ) - Real.log (b : ℝ) : ℝ) : ℂ) * S b := by
      have h1 : ∑ b ∈ Icc 1 M, (Real.log (b : ℝ) : ℂ) * g b =
          ∑ b ∈ Icc 1 M, (Real.log (b : ℝ) : ℂ) * S b -
            ∑ b ∈ Icc 1 M, (Real.log (b : ℝ) : ℂ) * S (b - 1) := by
        rw [← sum_sub_distrib]; apply sum_congr rfl; intro b hb; rw [hg b hb]; ring
      rw [h1]
      have hshift : ∑ b ∈ Icc 1 M, (Real.log (b : ℝ) : ℂ) * S (b - 1) =
          ∑ b ∈ Icc 1 (M - 1), (Real.log ((b + 1 : ℕ) : ℝ) : ℂ) * S b := by
        have hIcc : Icc 1 M = insert 1 (Icc 2 M) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        have hnot : 1 ∉ Icc 2 M := by simp
        rw [hIcc, sum_insert hnot, show 1 - 1 = 0 by omega, hS0, mul_zero, zero_add]
        refine sum_bij (fun b _ => b - 1) ?_ ?_ ?_ ?_
        · intro b hb; simp only [mem_Icc] at hb ⊢; omega
        · intro a ha b hb h; simp only [mem_Icc] at ha hb; omega
        · intro c hc; refine ⟨c + 1, ?_, by omega⟩; simp only [mem_Icc] at hc ⊢; omega
        · intro b hb; simp only [mem_Icc] at hb; rw [show b - 1 + 1 = b by omega]
      have hsplit : ∑ b ∈ Icc 1 M, (Real.log (b : ℝ) : ℂ) * S b =
          (Real.log (M : ℝ) : ℂ) * S M + ∑ b ∈ Icc 1 (M - 1), (Real.log (b : ℝ) : ℂ) * S b := by
        have hIcc : Icc 1 M = insert M (Icc 1 (M - 1)) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        have hnot : M ∉ Icc 1 (M - 1) := by simp only [mem_Icc]; omega
        rw [hIcc, sum_insert hnot]
      rw [hshift, hsplit]
      have : (Real.log (M : ℝ) : ℂ) * S M + ∑ b ∈ Icc 1 (M - 1), (Real.log (b : ℝ) : ℂ) * S b -
          ∑ b ∈ Icc 1 (M - 1), (Real.log ((b + 1 : ℕ) : ℝ) : ℂ) * S b =
          (Real.log (M : ℝ) : ℂ) * S M -
            ∑ b ∈ Icc 1 (M - 1), ((Real.log ((b + 1 : ℕ) : ℝ) : ℂ) - (Real.log (b : ℝ) : ℂ)) * S b := by
        have hdiff : ∑ b ∈ Icc 1 (M - 1), (Real.log ((b + 1 : ℕ) : ℝ) : ℂ) * S b -
            ∑ b ∈ Icc 1 (M - 1), (Real.log (b : ℝ) : ℂ) * S b =
            ∑ b ∈ Icc 1 (M - 1), ((Real.log ((b + 1 : ℕ) : ℝ) : ℂ) - (Real.log (b : ℝ) : ℂ)) * S b := by
          rw [← sum_sub_distrib]; apply sum_congr rfl; intro b _; ring
        linear_combination -hdiff
      rw [this]; congr 1; apply sum_congr rfl; intro b _; push_cast; ring
    rw [hab]
    have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
    have ht1 : ‖(Real.log (M : ℝ) : ℂ) * S M‖ ≤ Real.log (M : ℝ) * B := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlogM_nn]
      exact mul_le_mul_of_nonneg_left (hpart M (mem_Icc.2 ⟨hM1, le_rfl⟩)) hlogM_nn
    have ht2 : ‖∑ b ∈ Icc 1 (M - 1), ((Real.log ((b + 1 : ℕ) : ℝ) - Real.log (b : ℝ) : ℝ) : ℂ) * S b‖ ≤
        Real.log (M : ℝ) * B := by
      have hterm : ∀ b ∈ Icc 1 (M - 1),
          ‖((Real.log ((b + 1 : ℕ) : ℝ) - Real.log (b : ℝ) : ℝ) : ℂ) * S b‖ ≤
            (Real.log ((b + 1 : ℕ) : ℝ) - Real.log (b : ℝ)) * B := by
        intro b hb
        have hb1 : 1 ≤ b := (mem_Icc.1 hb).1
        have hdiff_nn : 0 ≤ Real.log ((b + 1 : ℕ) : ℝ) - Real.log (b : ℝ) :=
          sub_nonneg.2 (Real.log_le_log (by exact_mod_cast hb1) (by exact_mod_cast Nat.le_succ b))
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
        exact mul_le_mul_of_nonneg_left (hpart b (mem_Icc.2 ⟨hb1, by have := (mem_Icc.1 hb).2; omega⟩)) hdiff_nn
      have htele : ∑ b ∈ Icc 1 (M - 1), (Real.log ((b + 1 : ℕ) : ℝ) - Real.log (b : ℝ)) = Real.log (M : ℝ) := by
        have htel : ∀ N : ℕ, 1 ≤ N → ∑ b ∈ Icc 1 (N - 1), (Real.log ((b + 1 : ℕ) : ℝ) - Real.log (b : ℝ)) = Real.log (N : ℝ) := by
          intro N hN
          induction N, hN using Nat.le_induction with
          | base => simp
          | succ k hk ih =>
            have hIcc : Icc 1 k = insert k (Icc 1 (k - 1)) := by
              ext b; simp only [mem_Icc, mem_insert]; omega
            have hnot : k ∉ Icc 1 (k - 1) := by simp only [mem_Icc]; omega
            rw [Nat.add_sub_cancel, hIcc, sum_insert hnot, ih]; ring
        exact htel M hM1
      calc ‖∑ b ∈ Icc 1 (M - 1), _‖
          ≤ ∑ b ∈ Icc 1 (M - 1), ‖((Real.log ((b + 1 : ℕ) : ℝ) - Real.log (b : ℝ) : ℝ) : ℂ) * S b‖ := norm_sum_le _ _
        _ ≤ ∑ b ∈ Icc 1 (M - 1), (Real.log ((b + 1 : ℕ) : ℝ) - Real.log (b : ℝ)) * B := sum_le_sum hterm
        _ = (∑ b ∈ Icc 1 (M - 1), (Real.log ((b + 1 : ℕ) : ℝ) - Real.log (b : ℝ))) * B := (sum_mul _ _ _).symm
        _ = Real.log (M : ℝ) * B := by rw [htele]
    calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ Real.log (M : ℝ) * B + Real.log (M : ℝ) * B := add_le_add ht1 ht2
      _ = 2 * Real.log (M : ℝ) * B := by ring

private lemma abs_moebius_le_one (a : ℕ) : |(ArithmeticFunction.moebius a : ℝ)| ≤ 1 := by
  have h : (ArithmeticFunction.moebius a : ℤ) = 0 ∨ (ArithmeticFunction.moebius a : ℤ) = 1 ∨
      (ArithmeticFunction.moebius a : ℤ) = -1 := by
    by_cases hsq : Squarefree a
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      rcases Nat.even_or_odd (ArithmeticFunction.cardFactors a) with he | ho
      · right; left; exact (he.neg_one_pow : (-1 : ℤ) ^ ArithmeticFunction.cardFactors a = 1)
      · right; right; exact (ho.neg_one_pow : (-1 : ℤ) ^ ArithmeticFunction.cardFactors a = -1)
    · left; exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
  rcases h with h | h | h <;> rw [h] <;> norm_num

private lemma abs_cGF_le_L {L U a : ℕ} (ha : a ≤ 2 ^ L) :
    let F : ArithmeticFunction ℝ := ⟨fun n => if n ≤ U then Λ n else 0, by simp⟩
    let G : ArithmeticFunction ℝ := ⟨fun n => if n ≤ U then (ArithmeticFunction.moebius n : ℝ) else 0, by simp⟩
    |(G * F) a| ≤ (L : ℝ) := by
  intro F G
  rw [ArithmeticFunction.mul_apply]
  have h1 : |∑ x ∈ a.divisorsAntidiagonal,
      (if x.1 ≤ U then (ArithmeticFunction.moebius x.1 : ℝ) else 0) *
      (if x.2 ≤ U then Λ x.2 else 0)| ≤
      ∑ x ∈ a.divisorsAntidiagonal, Λ x.2 := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [abs_mul]
    have hμ : |if x.1 ≤ U then (ArithmeticFunction.moebius x.1 : ℝ) else 0| ≤ 1 := by
      split_ifs; exact abs_moebius_le_one x.1; norm_num
    have hΛ : |if x.2 ≤ U then Λ x.2 else 0| ≤ Λ x.2 := by
      split_ifs
      · exact (abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg).le
      · simpa using ArithmeticFunction.vonMangoldt_nonneg
    exact (mul_le_mul hμ hΛ (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  have h2 : ∑ x ∈ a.divisorsAntidiagonal, Λ x.2 = ∑ d ∈ a.divisors, Λ d := by
    refine sum_bij (fun x _ => x.2) ?_ ?_ ?_ ?_
    · intro x hx; exact Nat.mem_divisors.2 ⟨⟨x.1, by linarith [(Nat.mem_divisorsAntidiagonal.1 hx).1]⟩,
        (Nat.mem_divisorsAntidiagonal.1 hx).2⟩
    · intro x hx y hy hxy
      have hx' := Nat.mem_divisorsAntidiagonal.1 hx
      have hy' := Nat.mem_divisorsAntidiagonal.1 hy
      have hx2 : x.2 ≠ 0 := fun h0 => hx'.2 (by rw [← hx'.1, h0, mul_zero])
      have hfst : x.1 = y.1 := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hx2) (by rw [hx'.1, hxy, hy'.1])
      exact Prod.ext hfst hxy
    · intro d hd
      obtain ⟨⟨k, hk⟩, ha0⟩ := Nat.mem_divisors.1 hd
      exact ⟨(k, d), Nat.mem_divisorsAntidiagonal.2 ⟨by linarith, ha0⟩, rfl⟩
    · intro _ _; rfl
  have h3 : ∑ d ∈ a.divisors, Λ d ≤ (L : ℝ) := by
    by_cases ha0 : a = 0
    · subst ha0; simp
    · rw [ArithmeticFunction.vonMangoldt_sum]
      calc Real.log (a : ℝ) ≤ Real.log ((2 ^ L : ℕ) : ℝ) :=
            Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero ha0) (by exact_mod_cast ha)
        _ = (L : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        _ ≤ (L : ℝ) * 1 := mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_lt_d9 |>.trans (by norm_num)) (Nat.cast_nonneg L)
        _ = (L : ℝ) := mul_one _
  exact h1.trans (h2 ▸ h3)

private lemma abs_apr_le_tauk2 (U a : ℕ) :
    let G : ArithmeticFunction ℝ := ⟨fun n => if n ≤ U then (ArithmeticFunction.moebius n : ℝ) else 0, by simp⟩
    |((((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - G) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) a)| ≤
      (tauk 2 a : ℝ) := by
  intro G
  rw [ArithmeticFunction.mul_apply]
  have h1 : |∑ x ∈ a.divisorsAntidiagonal,
      ((ArithmeticFunction.moebius x.1 : ℝ) -
        if x.1 ≤ U then (ArithmeticFunction.moebius x.1 : ℝ) else 0) *
      (ArithmeticFunction.zeta x.2 : ℝ)| ≤
      ∑ _x ∈ a.divisorsAntidiagonal, (1 : ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [abs_mul]
    have hμ : |(ArithmeticFunction.moebius x.1 : ℝ) -
        if x.1 ≤ U then (ArithmeticFunction.moebius x.1 : ℝ) else 0| ≤ 1 := by
      split_ifs
      · simp
      · rw [sub_zero]; exact abs_moebius_le_one x.1
    have hζ : |(ArithmeticFunction.zeta x.2 : ℝ)| ≤ 1 := by
      by_cases hx2 : x.2 = 0
      · rw [hx2]; simp
      · simp [ArithmeticFunction.zeta_apply, hx2]
    exact (mul_le_mul hμ hζ (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hcard_nat : a.divisorsAntidiagonal.card = a.divisors.card := by
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp; exact Nat.mem_divisors.2 ⟨⟨p.1, by linarith [(Nat.mem_divisorsAntidiagonal.1 hp).1]⟩,
        (Nat.mem_divisorsAntidiagonal.1 hp).2⟩
    · intro p hp q hq hpq
      have hp' := Nat.mem_divisorsAntidiagonal.1 hp
      have hq' := Nat.mem_divisorsAntidiagonal.1 hq
      have hp2 : p.2 ≠ 0 := fun h0 => hp'.2 (by rw [← hp'.1, h0, mul_zero])
      have hfst : p.1 = q.1 := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hp2) (by rw [hp'.1, hpq, hq'.1])
      exact Prod.ext hfst hpq
    · intro d hd
      obtain ⟨⟨k, hk⟩, ha0⟩ := Nat.mem_divisors.1 hd
      exact ⟨(k, d), Nat.mem_divisorsAntidiagonal.2 ⟨by linarith, ha0⟩, rfl⟩
  have hcard : (a.divisorsAntidiagonal.card : ℝ) = (tauk 2 a : ℝ) := by
    rw [hcard_nat, D8DivMoments.tauk_two_eq_sigma_zero, ArithmeticFunction.sigma_zero_apply]
  calc _ ≤ ∑ _x ∈ a.divisorsAntidiagonal, (1 : ℝ) := h1
    _ = (a.divisorsAntidiagonal.card : ℝ) := by simp
    _ = (tauk 2 a : ℝ) := hcard

private lemma vaughan_split_Icc {x U : ℕ} (hU1 : 1 ≤ U) (hUx : U ≤ x) (f : ℕ → ℂ) :
    let F : ArithmeticFunction ℝ := ⟨fun n => if n ≤ U then Λ n else 0, by simp⟩
    let G : ArithmeticFunction ℝ := ⟨fun n => if n ≤ U then (ArithmeticFunction.moebius n : ℝ) else 0, by simp⟩
    let cGF : ℕ → ℝ := fun a => (G * F) a
    let apr : ℕ → ℝ := fun a => (((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - G) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) a
    ∑ m ∈ Icc 1 x, (Λ m : ℂ) * f m =
      ∑ m ∈ Icc 1 U, (Λ m : ℂ) * f m
      + ∑ a ∈ Icc 1 U, ((ArithmeticFunction.moebius a : ℝ) : ℂ) *
          ∑ b ∈ Icc 1 (x / a), (Real.log (b : ℝ) : ℂ) * f (a * b)
      - ∑ a ∈ Icc 1 U, (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b)
      - ∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b)
      + ∑ a ∈ Ioc U x, (apr a : ℂ) *
          ∑ b ∈ (Ioc U x).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b) := by
  intro F G cGF apr
  have hvid := UstarBlock.vaughan_identity' F G
  have h1 : ∀ m ∈ Icc 1 x, (Λ m : ℂ) * f m =
      (F m : ℂ) * f m
      + ((G * ArithmeticFunction.log) m : ℂ) * f m
      - (((G * F) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) m : ℂ) * f m
      + ((((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - G) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
          (ArithmeticFunction.vonMangoldt - F)) m : ℂ) * f m := by
    intro m _
    have hm : Λ m = F m + (G * ArithmeticFunction.log) m - ((G * F) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) m +
        (((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - G) * ((Λ - F) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ))) m :=
      congrArg (fun (h : ArithmeticFunction ℝ) => h m) hvid
    have hcomm : (((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - G) * ((Λ - F) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ))) =
        (((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - G) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * (Λ - F)) := by
      ring
    rw [hcomm] at hm
    have hvC : (Λ m : ℂ) = (F m : ℂ) + ((G * ArithmeticFunction.log) m : ℂ) -
        (((G * F) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) m : ℂ) +
        ((((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - G) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
          (ArithmeticFunction.vonMangoldt - F)) m : ℂ) := by
      exact_mod_cast hm
    rw [hvC]; ring
  rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib, sum_add_distrib]
  have hP1 : ∑ m ∈ Icc 1 x, (F m : ℂ) * f m = ∑ m ∈ Icc 1 U, (Λ m : ℂ) * f m := by
    rw [← sum_subset (Icc_subset_Icc_right hUx)]
    · apply sum_congr rfl; intro m hm; simp [F, (mem_Icc.1 hm).2]
    · intro m hm hnot; simp only [mem_Icc] at hm hnot
      have : ¬ m ≤ U := by omega
      simp [F, this]
  have hconv : ∀ (h₁ h₂ : ArithmeticFunction ℝ),
      ∑ m ∈ Icc 1 x, ((h₁ * h₂) m : ℂ) * f m =
        ∑ a ∈ Icc 1 x, (h₁ a : ℂ) * ∑ b ∈ Icc 1 (x / a), (h₂ b : ℂ) * f (a * b) := by
    intro h₁ h₂
    have hLHS : ∑ m ∈ Icc 1 x, ((h₁ * h₂) m : ℂ) * f m =
        ∑ m ∈ Icc 1 x, ∑ p ∈ m.divisorsAntidiagonal, (h₁ p.1 : ℂ) * (h₂ p.2 : ℂ) * f m := by
      apply sum_congr rfl; intro m _
      rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, sum_mul]
      apply sum_congr rfl; intro p _; rw [Complex.ofReal_mul]
    rw [hLHS, sum_sigma']
    have hRHS : ∑ a ∈ Icc 1 x, (h₁ a : ℂ) * ∑ b ∈ Icc 1 (x / a), (h₂ b : ℂ) * f (a * b) =
        ∑ a ∈ Icc 1 x, ∑ b ∈ Icc 1 (x / a), (h₁ a : ℂ) * (h₂ b : ℂ) * f (a * b) := by
      apply sum_congr rfl; intro a _; rw [mul_sum]; apply sum_congr rfl; intro b _; ring
    rw [hRHS, sum_sigma']
    refine sum_bij (fun ⟨_, p⟩ _ => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨m, ⟨a, b⟩⟩ hmem
      simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at hmem ⊢
      obtain ⟨⟨hm1, hmx⟩, hab, hm0⟩ := hmem
      have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h0 => hm0 (by rw [← hab, h0, zero_mul])
      have hb1 : 1 ≤ b := Nat.pos_of_ne_zero fun h0 => hm0 (by rw [← hab, h0, mul_zero])
      exact ⟨⟨ha1, le_trans (Nat.le_mul_of_pos_right a hb1) (hab ▸ hmx)⟩,
        ⟨hb1, (Nat.le_div_iff_mul_le ha1).2 (by rw [mul_comm]; exact hab ▸ hmx)⟩⟩
    · rintro ⟨m₁, ⟨a₁, b₁⟩⟩ h₁' ⟨m₂, ⟨a₂, b₂⟩⟩ h₂' heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at h₁' h₂'
      have hm : m₁ = m₂ := by rw [← h₁'.2.1, h₂'.2.1]
      subst hm; rfl
    · rintro ⟨a, b⟩ hmem
      simp only [mem_sigma, mem_Icc] at hmem
      obtain ⟨⟨ha1, _⟩, ⟨hb1, hbx⟩⟩ := hmem
      have hab_le : a * b ≤ x := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le ha1).1 hbx
      have hab_pos : 1 ≤ a * b := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
      refine ⟨⟨a * b, (a, b)⟩, ?_, rfl⟩
      simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal]
      exact ⟨⟨hab_pos, hab_le⟩, trivial, by omega⟩
    · rintro ⟨m, ⟨a, b⟩⟩ hmem
      simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at hmem
      rw [hmem.2.1]
  have hP2 : ∑ m ∈ Icc 1 x, ((G * ArithmeticFunction.log) m : ℂ) * f m =
      ∑ a ∈ Icc 1 U, ((ArithmeticFunction.moebius a : ℝ) : ℂ) *
        ∑ b ∈ Icc 1 (x / a), (Real.log (b : ℝ) : ℂ) * f (a * b) := by
    rw [hconv G ArithmeticFunction.log, ← sum_subset (Icc_subset_Icc_right hUx)]
    · apply sum_congr rfl; intro a ha
      simp only [G, ArithmeticFunction.coe_mk, (mem_Icc.1 ha).2, ↓reduceIte]
      refine congrArg (((ArithmeticFunction.moebius a : ℝ) : ℂ) * ·) (sum_congr rfl fun b _ => ?_)
      simp [ArithmeticFunction.log_apply]
    · intro a ha hnot; simp only [mem_Icc] at ha hnot
      have : ¬ a ≤ U := by omega
      simp [G, this]
  have hP34 : ∑ m ∈ Icc 1 x, (((G * F) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) m : ℂ) * f m =
      ∑ a ∈ Icc 1 U, (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b) +
        ∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b) := by
    rw [hconv (G * F) (ArithmeticFunction.zeta : ArithmeticFunction ℝ)]
    have hGF0 : ∀ a, U ^ 2 < a → cGF a = 0 := by
      intro a ha; simp only [cGF, ArithmeticFunction.mul_apply]
      apply sum_eq_zero; intro p hp
      have hp' := (Nat.mem_divisorsAntidiagonal.1 hp).1
      by_cases h1 : p.1 ≤ U
      · have h2 : ¬ p.2 ≤ U := fun h2 => by
          have : p.1 * p.2 ≤ U * U := Nat.mul_le_mul h1 h2
          rw [hp', ← sq] at this; omega
        simp [F, h2]
      · simp [G, h1]
    have hinner : ∀ a, ∑ b ∈ Icc 1 (x / a), (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) b : ℝ) : ℂ) * f (a * b) =
        ∑ b ∈ Icc 1 (x / a), f (a * b) := by
      intro a; apply sum_congr rfl; intro b hb
      have hb0 : b ≠ 0 := by have := (mem_Icc.1 hb).1; omega
      rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, if_neg hb0]; simp
    simp_rw [hinner]
    have hsplit : Icc 1 x = Icc 1 U ∪ Ioc U x := by
      ext a; simp only [mem_Icc, mem_union, mem_Ioc]; omega
    have hdisj : Disjoint (Icc 1 U) (Ioc U x) := by
      rw [Finset.disjoint_left]; intro a ha1 ha2; simp only [mem_Icc, mem_Ioc] at ha1 ha2; omega
    rw [hsplit, sum_union hdisj]
    refine congrArg (_ + ·) ?_
    by_cases hU2x : U ^ 2 ≤ x
    · rw [← sum_subset (Ioc_subset_Ioc_right hU2x)]
      intro a ha hnot; simp only [mem_Ioc] at ha hnot
      change (cGF a : ℂ) * _ = 0; rw [hGF0 a (by omega), Complex.ofReal_zero, zero_mul]
    · push Not at hU2x
      rw [sum_subset (Ioc_subset_Ioc_right (le_of_lt hU2x))]
      intro a ha hnot; simp only [mem_Ioc] at ha hnot
      have hdiv : x / a = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdiv]; simp only [show Icc 1 0 = ∅ from rfl, sum_empty, mul_zero]
  have hP5 : ∑ m ∈ Icc 1 x,
      ((((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - G) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
        (ArithmeticFunction.vonMangoldt - F)) m : ℂ) * f m =
      ∑ a ∈ Ioc U x, (apr a : ℂ) *
        ∑ b ∈ (Ioc U x).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b) := by
    rw [hconv (((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - G) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (ArithmeticFunction.vonMangoldt - F)]
    have hapr0 : ∀ a, a ≤ U → apr a = 0 := by
      intro a ha; simp only [apr, ArithmeticFunction.mul_apply]
      apply sum_eq_zero; intro p hp
      have hp1 : p.1 ≤ U := by
        have h1 := (Nat.mem_divisorsAntidiagonal.1 hp).1
        have h2 := (Nat.mem_divisorsAntidiagonal.1 hp).2
        have hp2 : 1 ≤ p.2 := Nat.pos_of_ne_zero fun h0 => h2 (by rw [← h1, h0, mul_zero])
        exact le_trans (Nat.le_mul_of_pos_right p.1 hp2) (h1 ▸ ha)
      change ((ArithmeticFunction.moebius p.1 : ℝ) - G p.1) * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) p.2 : ℝ) = 0
      simp [G, hp1]
    have hsplit : Icc 1 x = Icc 1 U ∪ Ioc U x := by
      ext a; simp only [mem_Icc, mem_union, mem_Ioc]; omega
    have hdisj : Disjoint (Icc 1 U) (Ioc U x) := by
      rw [Finset.disjoint_left]; intro a ha1 ha2; simp only [mem_Icc, mem_Ioc] at ha1 ha2; omega
    rw [hsplit, sum_union hdisj]
    have hz : ∑ a ∈ Icc 1 U, (apr a : ℂ) * ∑ b ∈ Icc 1 (x / a), (((ArithmeticFunction.vonMangoldt - F) b : ℝ) : ℂ) * f (a * b) = 0 := by
      apply sum_eq_zero; intro a ha; rw [hapr0 a (mem_Icc.1 ha).2, Complex.ofReal_zero, zero_mul]
    rw [hz, zero_add]
    apply sum_congr rfl; intro a ha
    have ha1 : 1 ≤ a := by have := (mem_Ioc.1 ha).1; omega
    refine congrArg ((apr a : ℂ) * ·) ?_
    have hsub : (Ioc U x).filter (fun b => a * b ≤ x) ⊆ Icc 1 (x / a) := by
      intro b hb; simp only [mem_filter, mem_Ioc, mem_Icc] at hb ⊢
      exact ⟨by omega, (Nat.le_div_iff_mul_le ha1).2 (by rw [mul_comm]; exact hb.2)⟩
    rw [← sum_subset hsub]
    · apply sum_congr rfl; intro b hb
      have hbU : ¬ b ≤ U := by have := (mem_Ioc.1 (mem_filter.1 hb).1).1; omega
      change ((Λ b - F b : ℝ) : ℂ) * f (a * b) = (Λ b : ℂ) * f (a * b)
      simp [F, hbU]
    · intro b hb hnot; simp only [mem_Icc, mem_filter, mem_Ioc] at hb hnot
      have hab : a * b ≤ x := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le ha1).1 hb.2
      have hbU : b ≤ U := by
        have hbx : b ≤ x := le_trans (Nat.le_mul_of_pos_left b ha1) hab
        by_contra h; exact hnot ⟨⟨by omega, hbx⟩, hab⟩
      change ((Λ b - F b : ℝ) : ℂ) * f (a * b) = 0
      simp [F, hbU]
  rw [hP1, hP2, hP34, hP5]; ring

private lemma bilinear_swap (A B x : ℕ) (α β f : ℕ → ℂ) :
    ∑ a ∈ Ioc A (2 * A), α a * ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), β b * f (a * b) =
      ∑ b ∈ Ioc B (2 * B), β b * ∑ a ∈ (Ioc A (2 * A)).filter (fun a => b * a ≤ x), α a * f (b * a) := by
  have h1 : ∀ a, α a * ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), β b * f (a * b) =
      ∑ b ∈ Ioc B (2 * B), if a * b ≤ x then α a * β b * f (a * b) else 0 := by
    intro a; rw [mul_sum, sum_filter]; apply sum_congr rfl; intro b _
    split_ifs <;> ring
  have h2 : ∀ b, β b * ∑ a ∈ (Ioc A (2 * A)).filter (fun a => b * a ≤ x), α a * f (b * a) =
      ∑ a ∈ Ioc A (2 * A), if a * b ≤ x then α a * β b * f (a * b) else 0 := by
    intro b; rw [mul_sum, sum_filter]; apply sum_congr rfl; intro a _
    rw [mul_comm b a]; split_ifs <;> ring
  simp_rw [h1, h2]; exact sum_comm

/-! ## Part 2: Unified minor-arc `min`-sum bound (`regime1_min_sum`) -/

private lemma dn_ge_of_not_dvd {r h : ℕ} {b : ℤ} {β' : ℝ}
    (hr : 1 ≤ r) (hcop : b.natAbs.Coprime r) (hndvd : ¬ r ∣ h)
    (hβ : |β'| * (h : ℝ) ≤ 1 / (4 * (r : ℝ))) :
    1 / (2 * (r : ℝ)) ≤ dn (((b : ℝ) / r + β') * h) := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  -- Distance from `(b * h : ℤ) / r` to any integer `m` is `≥ 1 / r`
  have hdist_rat : ∀ m : ℤ, 1 / (r : ℝ) ≤ |(b : ℝ) / r * h - m| := by
    intro m
    have hne : (b * (h : ℤ) - m * (r : ℤ) : ℤ) ≠ 0 := by
      intro h0
      have hdvd_bh : (r : ℤ) ∣ b * (h : ℤ) := ⟨m, by linarith⟩
      have hcopZ : IsCoprime (r : ℤ) b := by
        rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
        exact hcop.symm
      have hdvd_h : (r : ℤ) ∣ (h : ℤ) := hcopZ.dvd_of_dvd_mul_left hdvd_bh
      exact hndvd (Int.natCast_dvd_natCast.1 hdvd_h)
    have habs_ge : (1 : ℝ) ≤ |(b * (h : ℤ) - m * (r : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |b * (h : ℤ) - m * (r : ℤ)| := Int.one_le_abs hne
      exact_mod_cast this
    have heq : (b : ℝ) / r * h - m = ((b * (h : ℤ) - m * (r : ℤ) : ℤ) : ℝ) / r := by
      push_cast; field_simp
    rw [heq, abs_div, abs_of_pos hr_pos, div_le_div_iff_of_pos_right hr_pos]
    exact_mod_cast habs_ge
  unfold dn
  set m := round (((b : ℝ) / r + β') * h)
  have htri : |(b : ℝ) / r * h - m| ≤ |((b : ℝ) / r + β') * h - m| + |β' * h| := by
    have : (b : ℝ) / r * h - m = (((b : ℝ) / r + β') * h - m) - β' * h := by ring
    rw [this]; exact abs_sub _ _
  have h1 := hdist_rat m
  have hβ' : |β' * h| ≤ 1 / (4 * (r : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg h : (0 : ℝ) ≤ h)]; exact hβ
  have h2 : 1 / (r : ℝ) - 1 / (4 * (r : ℝ)) = 3 / (4 * (r : ℝ)) := by field_simp; ring
  have h3 : 1 / (2 * (r : ℝ)) ≤ 3 / (4 * (r : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  linarith

private lemma dn_eq_abs_of_mul_dvd {r j : ℕ} {b : ℤ} {β' : ℝ} (hr : 1 ≤ r)
    (hsmall : |β' * ((r * j : ℕ) : ℝ)| ≤ 1 / 4) :
    dn (((b : ℝ) / r + β') * ((r * j : ℕ) : ℝ)) = |β' * ((r * j : ℕ) : ℝ)| := by
  have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have heq : ((b : ℝ) / r + β') * ((r * j : ℕ) : ℝ) = ((b * (j : ℤ) : ℤ) : ℝ) + β' * ((r * j : ℕ) : ℝ) := by
    push_cast; field_simp
  unfold dn
  rw [heq]
  set z := β' * ((r * j : ℕ) : ℝ)
  have hround : round (((b * (j : ℤ) : ℤ) : ℝ) + z) = b * (j : ℤ) := by
    rw [round_intCast_add]
    have hz0 : round z = 0 := by
      rw [round_eq_zero_iff]
      have := abs_le.1 hsmall
      constructor <;> linarith
    rw [hz0, add_zero]
  rw [hround]
  simp

private lemma harmonic_sum_Icc_le (K : ℕ) :
    ∑ j ∈ Icc 1 K, (1 : ℝ) / (j : ℝ) ≤ 1 + Real.log ((max K 1 : ℕ) : ℝ) := by
  by_cases hK : K = 0
  · subst hK; simp
  · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK
    rw [max_eq_left hK1]
    have hharm : ∑ j ∈ Icc 1 K, (1 : ℝ) / (j : ℝ) = (harmonic K : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      push_cast; apply sum_congr rfl; intro j _; simp
    rw [hharm]
    have := harmonic_le_one_add_log K
    exact_mod_cast this

/-- **Unified Regime 1 `min`-sum bound** covering both minor-arc subcases (`r > R` via
`D8RowResidual6.weylLemma_full` and `r ≤ R` with `|β'| > R / (r * (2^L / 2^t))` via `r ∤ h`
vs `r ∣ h`). -/
theorem regime1_min_sum {κ : ℝ} {L t K r : ℕ} {ϑ Y : ℝ} {b : ℤ}
    (hL : 200 ≤ L) (ht2 : (t : ℝ) ≤ 0.35 * L)
    (hK1 : 1 ≤ K) (hK_le : (K : ℝ) ≤ (2 : ℝ) ^ ((0.51 : ℝ) * L))
    (hY1 : 1 ≤ Y)
    (hd : DirData L t ϑ b r) (hnotM : ¬ Major κ L t ϑ b r)
    (hR1 : 1 ≤ Rk κ L) :
    (2 : ℝ) ^ t * ∑ h ∈ Icc 1 K, D8RowResidual6.fW (ϑ * 2 ^ t) Y h ≤
      100 * ((K : ℝ) * Y * (2 : ℝ) ^ t + (2 : ℝ) ^ L) * (L : ℝ) / (Rk κ L : ℝ) +
        200 * (2 : ℝ) ^ ((0.91 : ℝ) * L) * (L : ℝ) * (Rk κ L : ℝ) := by
  obtain ⟨hr1, hrP, hcop, hdir⟩ := hd
  set R := Rk κ L
  set ϑ' := ϑ * 2 ^ t
  set β' := ϑ' - (b : ℝ) / r
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast hR1
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  have hPp_le : (Pp L : ℝ) ≤ (2 : ℝ) ^ ((0.55 : ℝ) * L) := by
    have h1 : (Pp L : ℝ) ≤ ((2 : ℝ) ^ L) ^ (0.55 : ℝ) := Nat.floor_le (by positivity)
    calc (Pp L : ℝ) ≤ ((2 : ℝ) ^ L) ^ (0.55 : ℝ) := h1
      _ = (2 : ℝ) ^ ((L : ℝ) * 0.55) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ = (2 : ℝ) ^ ((0.55 : ℝ) * L) := by ring_nf
  have h2t_le : (2 : ℝ) ^ t ≤ (2 : ℝ) ^ ((0.35 : ℝ) * L) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ht2
  by_cases hrR : R < r
  · -- Subcase A: `r > R` → apply `weylLemma_full`
    have hγ : |ϑ' - (b : ℝ) / r| ≤ 2 / (r : ℝ) ^ 2 := by
      have h1 : 1 / ((r : ℝ) * Pp L) ≤ 1 / (r : ℝ) ^ 2 := by
        rw [sq]; exact one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hrP) hr_pos.le)
      have h2 : 1 / (r : ℝ) ^ 2 ≤ 2 / (r : ℝ) ^ 2 := by
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      exact hdir.trans (h1.trans h2)
    have hW := D8RowResidual6.weylLemma_full ϑ' b r K Y hr1 hcop hγ hK1 hY1
    have hlog_le : Real.log ((r : ℝ) + 2) ≤ (L : ℝ) := by
      have hr2 : (r : ℝ) + 2 ≤ (2 : ℝ) ^ L := by
        have h1 : (r : ℝ) ≤ (2 : ℝ) ^ ((0.55 : ℝ) * L) := (by exact_mod_cast hrP : (r : ℝ) ≤ Pp L).trans hPp_le
        have h2 : (2 : ℝ) ^ ((0.55 : ℝ) * L) ≤ (2 : ℝ) ^ ((L : ℝ) - 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by have hL' : (200 : ℝ) ≤ L := (by exact_mod_cast hL); linarith)
        have h3 : (2 : ℝ) ^ ((L : ℝ) - 1) = (2 : ℝ) ^ L / 2 := by
          rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_one]
        have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ L := by
          have : 4 ≤ 2 ^ L := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
          exact_mod_cast this
        linarith
      calc Real.log ((r : ℝ) + 2) ≤ Real.log ((2 : ℝ) ^ L) := Real.log_le_log (by positivity) hr2
        _ = (L : ℝ) * Real.log 2 := by rw [Real.log_pow]
        _ ≤ (L : ℝ) * 1 := mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_lt_d9 |>.trans (by norm_num)) hL_pos.le
        _ = (L : ℝ) := mul_one _
    have hterm1 : (2 : ℝ) ^ t * (50 * ((K : ℝ) * Y / r)) ≤
        100 * ((K : ℝ) * Y * (2 : ℝ) ^ t + (2 : ℝ) ^ L) * (L : ℝ) / (R : ℝ) := by
      have hR_le_r : (R : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrR.le
      have hdiv : (K : ℝ) * Y * (2 : ℝ) ^ t / r ≤ (K : ℝ) * Y * (2 : ℝ) ^ t / R :=
        div_le_div_of_nonneg_left (by positivity) hR_pos hR_le_r
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
      have hnum : (K : ℝ) * Y * (2 : ℝ) ^ t ≤ ((K : ℝ) * Y * (2 : ℝ) ^ t + (2 : ℝ) ^ L) * (L : ℝ) := by
        nlinarith [show (0 : ℝ) ≤ (K : ℝ) * Y * (2 : ℝ) ^ t by positivity,
                   show (0 : ℝ) ≤ (2 : ℝ) ^ L by positivity]
      calc (2 : ℝ) ^ t * (50 * ((K : ℝ) * Y / r))
          = 50 * ((K : ℝ) * Y * (2 : ℝ) ^ t / r) := by ring
        _ ≤ 50 * ((K : ℝ) * Y * (2 : ℝ) ^ t / R) := mul_le_mul_of_nonneg_left hdiv (by norm_num)
        _ ≤ 100 * ((K : ℝ) * Y * (2 : ℝ) ^ t / R) := by linarith [show (0 : ℝ) ≤ (K : ℝ) * Y * (2 : ℝ) ^ t / R by positivity]
        _ = 100 * ((K : ℝ) * Y * (2 : ℝ) ^ t) / R := by ring
        _ ≤ 100 * (((K : ℝ) * Y * (2 : ℝ) ^ t + (2 : ℝ) ^ L) * (L : ℝ)) / R :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by norm_num)) hR_pos.le
        _ = _ := by ring
    have hterm2 : (2 : ℝ) ^ t * (50 * (((K : ℝ) + r) * Real.log ((r : ℝ) + 2))) ≤
        200 * (2 : ℝ) ^ ((0.91 : ℝ) * L) * (L : ℝ) * (R : ℝ) := by
      have hKr : (K : ℝ) + r ≤ 2 * (2 : ℝ) ^ ((0.55 : ℝ) * L) := by
        have h1 : (K : ℝ) ≤ (2 : ℝ) ^ ((0.55 : ℝ) * L) :=
          hK_le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
        have h2 : (r : ℝ) ≤ (2 : ℝ) ^ ((0.55 : ℝ) * L) := (by exact_mod_cast hrP : (r : ℝ) ≤ Pp L).trans hPp_le
        linarith
      have h2tKr : (2 : ℝ) ^ t * ((K : ℝ) + r) ≤ 2 * (2 : ℝ) ^ ((0.91 : ℝ) * L) := by
        calc (2 : ℝ) ^ t * ((K : ℝ) + r)
            ≤ (2 : ℝ) ^ ((0.35 : ℝ) * L) * (2 * (2 : ℝ) ^ ((0.55 : ℝ) * L)) :=
              mul_le_mul h2t_le hKr (by positivity) (by positivity)
          _ = 2 * ((2 : ℝ) ^ ((0.35 : ℝ) * L) * (2 : ℝ) ^ ((0.55 : ℝ) * L)) := by ring
          _ = 2 * (2 : ℝ) ^ ((0.90 : ℝ) * L) := by rw [← Real.rpow_add (by norm_num), show (0.35 : ℝ) * L + (0.55 : ℝ) * L = (0.90 : ℝ) * L by ring]
          _ ≤ 2 * (2 : ℝ) ^ ((0.91 : ℝ) * L) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by norm_num)
      have hR1' : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
      calc (2 : ℝ) ^ t * (50 * (((K : ℝ) + r) * Real.log ((r : ℝ) + 2)))
          = 50 * ((2 : ℝ) ^ t * ((K : ℝ) + r)) * Real.log ((r : ℝ) + 2) := by ring
        _ ≤ 50 * (2 * (2 : ℝ) ^ ((0.91 : ℝ) * L)) * (L : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2tKr (by norm_num)) hlog_le (Real.log_nonneg (by linarith)) (by positivity)
        _ = 100 * (2 : ℝ) ^ ((0.91 : ℝ) * L) * (L : ℝ) := by ring
        _ ≤ 200 * (2 : ℝ) ^ ((0.91 : ℝ) * L) * (L : ℝ) * (R : ℝ) := by
            nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ ((0.91 : ℝ) * L) * (L : ℝ) by positivity]
    calc (2 : ℝ) ^ t * ∑ h ∈ Icc 1 K, D8RowResidual6.fW ϑ' Y h
        ≤ (2 : ℝ) ^ t * (50 * ((K : ℝ) * Y / r + ((K : ℝ) + r) * Real.log ((r : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_left hW h2t_pos.le
      _ = (2 : ℝ) ^ t * (50 * ((K : ℝ) * Y / r)) + (2 : ℝ) ^ t * (50 * (((K : ℝ) + r) * Real.log ((r : ℝ) + 2))) := by ring
      _ ≤ _ := add_le_add hterm1 hterm2
  · -- Subcase B: `r ≤ R` and `|β'| > R / (r * (2^L / 2^t))`
    push Not at hrR
    have hβ_gt : (R : ℝ) / ((r : ℝ) * ((2 : ℝ) ^ L / 2 ^ t)) < |β'| := by
      by_contra hle; push Not at hle
      exact hnotM ⟨hrR, hle⟩
    -- Show `|β'| * K ≤ 1 / (4 * r)`
    have hPp_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ ((0.55 : ℝ) * L) ≤ (Pp L : ℝ) := by
      have h1 : ((2 : ℝ) ^ L) ^ (0.55 : ℝ) - 1 < (Pp L : ℝ) := Nat.sub_one_lt_floor _
      have h2 : ((2 : ℝ) ^ L) ^ (0.55 : ℝ) = (2 : ℝ) ^ ((0.55 : ℝ) * L) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
      have h3 : (2 : ℝ) ≤ (2 : ℝ) ^ ((0.55 : ℝ) * L) := by
        conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by have hL' : (200 : ℝ) ≤ L := (by exact_mod_cast hL); linarith)
      linarith
    have hβK : |β'| * (K : ℝ) ≤ 1 / (4 * (r : ℝ)) := by
      have h1 : |β'| ≤ 1 / ((r : ℝ) * ((1 / 2 : ℝ) * (2 : ℝ) ^ ((0.55 : ℝ) * L))) :=
        hdir.trans (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hPp_ge hr_pos.le))
      have hpow : (2 : ℝ) ^ ((0.51 : ℝ) * L) / (2 : ℝ) ^ ((0.55 : ℝ) * L) ≤ 1 / 8 := by
        rw [← Real.rpow_sub (by norm_num)]
        have hexp : (0.51 : ℝ) * L - (0.55 : ℝ) * L ≤ -3 := by
          have hL' : (200 : ℝ) ≤ L := (by exact_mod_cast hL); linarith
        calc (2 : ℝ) ^ ((0.51 : ℝ) * L - (0.55 : ℝ) * L)
            ≤ (2 : ℝ) ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
          _ = 1 / 8 := by norm_num
      calc |β'| * (K : ℝ)
          ≤ (1 / ((r : ℝ) * ((1 / 2 : ℝ) * (2 : ℝ) ^ ((0.55 : ℝ) * L)))) * (2 : ℝ) ^ ((0.51 : ℝ) * L) :=
            mul_le_mul h1 hK_le (by positivity) (by positivity)
        _ = (2 / (r : ℝ)) * ((2 : ℝ) ^ ((0.51 : ℝ) * L) / (2 : ℝ) ^ ((0.55 : ℝ) * L)) := by ring
        _ ≤ (2 / (r : ℝ)) * (1 / 8) := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = 1 / (4 * (r : ℝ)) := by ring
    -- Split `Icc 1 K` into `r ∤ h` and `r ∣ h`
    have hsplit : ∑ h ∈ Icc 1 K, D8RowResidual6.fW ϑ' Y h =
        (∑ h ∈ (Icc 1 K).filter (fun h => ¬ r ∣ h), D8RowResidual6.fW ϑ' Y h) +
        (∑ h ∈ (Icc 1 K).filter (fun h => r ∣ h), D8RowResidual6.fW ϑ' Y h) := by
      rw [← sum_filter_add_sum_filter_not (Icc 1 K) (fun h => r ∣ h), add_comm]
    -- Part 1: `r ∤ h`
    have hndvd_sum : (2 : ℝ) ^ t * ∑ h ∈ (Icc 1 K).filter (fun h => ¬ r ∣ h), D8RowResidual6.fW ϑ' Y h ≤
        200 * (2 : ℝ) ^ ((0.91 : ℝ) * L) * (L : ℝ) * (R : ℝ) := by
      have hterm : ∀ h ∈ (Icc 1 K).filter (fun h => ¬ r ∣ h), D8RowResidual6.fW ϑ' Y h ≤ 2 * (r : ℝ) := by
        intro h hh
        have hh' := mem_filter.1 hh
        have hleK : (h : ℝ) ≤ K := by exact_mod_cast (mem_Icc.1 hh'.1).2
        have hβh : |β'| * (h : ℝ) ≤ 1 / (4 * (r : ℝ)) :=
          (mul_le_mul_of_nonneg_left hleK (abs_nonneg _)).trans hβK
        have hdn : 1 / (2 * (r : ℝ)) ≤ dn (ϑ' * h) := by
          have hϑ'eq : ϑ' = (b : ℝ) / r + β' := by simp [β']
          rw [hϑ'eq]; exact dn_ge_of_not_dvd hr1 hcop hh'.2 hβh
        have hdn_pos : 0 < dn (ϑ' * h) := lt_of_lt_of_le (by positivity) hdn
        unfold D8RowResidual6.fW
        have hne : |ϑ' * h - round (ϑ' * h)| ≠ 0 := ne_of_gt hdn_pos
        rw [if_neg hne]
        refine (min_le_right _ _).trans ?_
        have : (|ϑ' * h - round (ϑ' * h)|)⁻¹ ≤ (1 / (2 * (r : ℝ)))⁻¹ :=
          inv_anti₀ (by positivity) hdn
        simpa using this
      have hcard : (((Icc 1 K).filter (fun h => ¬ r ∣ h)).card : ℝ) ≤ (K : ℝ) := by
        have h1 := card_le_card (filter_subset (fun h => ¬ r ∣ h) (Icc 1 K))
        rw [Nat.card_Icc] at h1; exact_mod_cast h1
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
      have hrR' : (r : ℝ) ≤ (R : ℝ) := by exact_mod_cast hrR
      calc (2 : ℝ) ^ t * ∑ h ∈ (Icc 1 K).filter (fun h => ¬ r ∣ h), D8RowResidual6.fW ϑ' Y h
          ≤ (2 : ℝ) ^ t * ∑ _h ∈ (Icc 1 K).filter (fun h => ¬ r ∣ h), (2 * (r : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_le_sum hterm) h2t_pos.le
        _ = (2 : ℝ) ^ t * ((((Icc 1 K).filter (fun h => ¬ r ∣ h)).card : ℝ) * (2 * (r : ℝ))) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ ((0.35 : ℝ) * L) * ((2 : ℝ) ^ ((0.51 : ℝ) * L) * (2 * (R : ℝ))) := by
            refine mul_le_mul h2t_le (mul_le_mul (hcard.trans hK_le) (by linarith) (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = 2 * ((2 : ℝ) ^ ((0.35 : ℝ) * L) * (2 : ℝ) ^ ((0.51 : ℝ) * L)) * (R : ℝ) := by ring
        _ = 2 * (2 : ℝ) ^ ((0.86 : ℝ) * L) * (R : ℝ) := by rw [← Real.rpow_add (by norm_num), show (0.35 : ℝ) * L + (0.51 : ℝ) * L = (0.86 : ℝ) * L by ring]
        _ ≤ 2 * (2 : ℝ) ^ ((0.91 : ℝ) * L) * (R : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by norm_num)) hR_pos.le
        _ ≤ 200 * (2 : ℝ) ^ ((0.91 : ℝ) * L) * (L : ℝ) * (R : ℝ) := by
            nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ ((0.91 : ℝ) * L) * (R : ℝ) by positivity]
    -- Part 2: `r ∣ h` → reindex `h = r * j`, `j ∈ Icc 1 (K / r)`
    have hdvd_sum : (2 : ℝ) ^ t * ∑ h ∈ (Icc 1 K).filter (fun h => r ∣ h), D8RowResidual6.fW ϑ' Y h ≤
        100 * ((K : ℝ) * Y * (2 : ℝ) ^ t + (2 : ℝ) ^ L) * (L : ℝ) / (R : ℝ) := by
      have hbij : ∑ h ∈ (Icc 1 K).filter (fun h => r ∣ h), D8RowResidual6.fW ϑ' Y h =
          ∑ j ∈ Icc 1 (K / r), D8RowResidual6.fW ϑ' Y (r * j) := by
        refine sum_bij (fun h _ => h / r) ?_ ?_ ?_ ?_
        · intro h hh
          have hh' := mem_filter.1 hh
          have h1 := (mem_Icc.1 hh'.1).1
          have h2 := (mem_Icc.1 hh'.1).2
          obtain ⟨j, hj⟩ := hh'.2
          have hj1 : 1 ≤ j := by
            by_contra h0; push Not at h0; interval_cases j; omega
          have : h / r = j := by rw [hj, Nat.mul_div_right _ hr1]
          rw [mem_Icc, this]
          exact ⟨hj1, (Nat.le_div_iff_mul_le hr1).2 (by rw [mul_comm]; exact hj ▸ h2)⟩
        · intro h₁ hh₁ h₂ hh₂ heq
          have h1 := (mem_filter.1 hh₁).2
          have h2 := (mem_filter.1 hh₂).2
          rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
        · intro j hj
          have hj1 := (mem_Icc.1 hj).1
          have hj2 := (mem_Icc.1 hj).2
          have hrj_le : r * j ≤ K := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hr1).1 hj2
          refine ⟨r * j, ?_, Nat.mul_div_right _ hr1⟩
          exact mem_filter.2 ⟨mem_Icc.2 ⟨Nat.mul_pos hr1 hj1, hrj_le⟩, dvd_mul_right r j⟩
        · intro h hh
          rw [Nat.mul_div_cancel' (mem_filter.1 hh).2]
      rw [hbij]
      have hterm : ∀ j ∈ Icc 1 (K / r),
          D8RowResidual6.fW ϑ' Y (r * j) ≤ ((2 : ℝ) ^ L / 2 ^ t) / (R : ℝ) * (1 / (j : ℝ)) := by
        intro j hj
        have hj1 : 1 ≤ j := (mem_Icc.1 hj).1
        have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
        have hrj_le : r * j ≤ K := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hr1).1 (mem_Icc.1 hj).2
        have hsmall : |β' * ((r * j : ℕ) : ℝ)| ≤ 1 / 4 := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (r * j) : (0 : ℝ) ≤ ((r * j : ℕ) : ℝ))]
          calc |β'| * ((r * j : ℕ) : ℝ)
              ≤ |β'| * (K : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hrj_le) (abs_nonneg _)
            _ ≤ 1 / (4 * (r : ℝ)) := hβK
            _ ≤ 1 / 4 := by
                have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
                exact one_div_le_one_div_of_le (by norm_num) (by linarith)
        have hdn : dn (ϑ' * ((r * j : ℕ) : ℝ)) = |β' * ((r * j : ℕ) : ℝ)| := by
          have hϑ'eq : ϑ' = (b : ℝ) / r + β' := by simp [β']
          rw [hϑ'eq]; exact dn_eq_abs_of_mul_dvd hr1 hsmall
        have hdn_ge : (R : ℝ) * (j : ℝ) / ((2 : ℝ) ^ L / 2 ^ t) < |β' * ((r * j : ℕ) : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (r * j) : (0 : ℝ) ≤ ((r * j : ℕ) : ℝ)), Nat.cast_mul]
          have h1 : (R : ℝ) / ((2 : ℝ) ^ L / 2 ^ t) < |β'| * (r : ℝ) := by
            have := (div_lt_iff₀ (show (0 : ℝ) < (r : ℝ) * ((2 : ℝ) ^ L / 2 ^ t) by positivity)).1 hβ_gt
            rw [div_lt_iff₀ (by positivity)]
            linarith
          have h2 := mul_lt_mul_of_pos_right h1 hj_pos
          linarith [show (R : ℝ) / ((2 : ℝ) ^ L / 2 ^ t) * (j : ℝ) = (R : ℝ) * (j : ℝ) / ((2 : ℝ) ^ L / 2 ^ t) by ring,
                    show |β'| * (r : ℝ) * (j : ℝ) = |β'| * ((r : ℝ) * (j : ℝ)) by ring]
        have hdn_pos : 0 < |ϑ' * ((r * j : ℕ) : ℝ) - round (ϑ' * ((r * j : ℕ) : ℝ))| := by rw [show |ϑ' * ((r * j : ℕ) : ℝ) - round (ϑ' * ((r * j : ℕ) : ℝ))| = dn (ϑ' * ((r * j : ℕ) : ℝ)) from rfl, hdn]; exact lt_trans (by positivity) hdn_ge
        unfold D8RowResidual6.fW
        rw [if_neg (ne_of_gt hdn_pos)]
        refine (min_le_right _ _).trans ?_
        have hinv : (|ϑ' * ((r * j : ℕ) : ℝ) - round (ϑ' * ((r * j : ℕ) : ℝ))|)⁻¹ ≤
            ((R : ℝ) * (j : ℝ) / ((2 : ℝ) ^ L / 2 ^ t))⁻¹ :=
          inv_anti₀ (by positivity) (by rw [← dn, hdn]; exact hdn_ge.le)
        refine hinv.trans_eq ?_
        field_simp
      have hlogK : 1 + Real.log ((max (K / r) 1 : ℕ) : ℝ) ≤ (L : ℝ) := by
        have h1 : ((max (K / r) 1 : ℕ) : ℝ) ≤ (K : ℝ) := by
          have : max (K / r) 1 ≤ K := max_le (Nat.div_le_self K r) hK1
          exact_mod_cast this
        have h2 : Real.log ((max (K / r) 1 : ℕ) : ℝ) ≤ (0.51 : ℝ) * L * Real.log 2 := by
          calc Real.log ((max (K / r) 1 : ℕ) : ℝ) ≤ Real.log (K : ℝ) := Real.log_le_log (by positivity) h1
            _ ≤ Real.log ((2 : ℝ) ^ ((0.51 : ℝ) * L)) := Real.log_le_log (by positivity) hK_le
            _ = ((0.51 : ℝ) * L) * Real.log 2 := Real.log_rpow (by norm_num) _
        have hlog2 : Real.log 2 ≤ 0.7 := le_of_lt Real.log_two_lt_d9 |>.trans (by norm_num)
        have hL200 : (200 : ℝ) ≤ L := by exact_mod_cast hL
        nlinarith
      calc (2 : ℝ) ^ t * ∑ j ∈ Icc 1 (K / r), D8RowResidual6.fW ϑ' Y (r * j)
          ≤ (2 : ℝ) ^ t * ∑ j ∈ Icc 1 (K / r), (((2 : ℝ) ^ L / 2 ^ t) / (R : ℝ) * (1 / (j : ℝ))) :=
            mul_le_mul_of_nonneg_left (sum_le_sum hterm) h2t_pos.le
        _ = (2 : ℝ) ^ t * ((((2 : ℝ) ^ L / 2 ^ t) / (R : ℝ)) * ∑ j ∈ Icc 1 (K / r), (1 : ℝ) / (j : ℝ)) := by
            rw [← mul_sum]
        _ = ((2 : ℝ) ^ L / (R : ℝ)) * ∑ j ∈ Icc 1 (K / r), (1 : ℝ) / (j : ℝ) := by field_simp
        _ ≤ ((2 : ℝ) ^ L / (R : ℝ)) * (1 + Real.log ((max (K / r) 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (harmonic_sum_Icc_le (K / r)) (by positivity)
        _ ≤ ((2 : ℝ) ^ L / (R : ℝ)) * (L : ℝ) := mul_le_mul_of_nonneg_left hlogK (by positivity)
        _ = (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) := by ring
        _ ≤ 100 * ((K : ℝ) * Y * (2 : ℝ) ^ t + (2 : ℝ) ^ L) * (L : ℝ) / (R : ℝ) := by
            apply div_le_div_of_nonneg_right _ hR_pos.le
            nlinarith [show (0 : ℝ) ≤ (K : ℝ) * Y * (2 : ℝ) ^ t * (L : ℝ) by positivity,
                       show (0 : ℝ) ≤ (2 : ℝ) ^ L * (L : ℝ) by positivity]
    rw [hsplit, mul_add, add_comm]
    exact add_le_add hdvd_sum hndvd_sum

/-! ## Part 3: Regime 1 Type II box bound without Perron -/

private lemma fiber_Ico_eq {t M N b0 : ℕ} (ht : 1 ≤ t) (hb0 : b0 < 2 ^ t) (hodd : Odd b0) :
    ∃ (j0 J : ℕ), J ≤ (N - M) / 2 ^ t + 1 ∧
      ((Ico M N).filter Odd).filter (fun b => b % 2 ^ t = b0) =
        (range J).map ⟨fun j => b0 + 2 ^ t * (j0 + j), fun x y h => by
          have h1 : 2 ^ t * (j0 + x) = 2 ^ t * (j0 + y) := Nat.add_left_cancel h
          have h2 : j0 + x = j0 + y := Nat.eq_of_mul_eq_mul_left (by positivity) h1
          omega⟩ := by
  have hP : 0 < 2 ^ t := by positivity
  by_cases hMN : N ≤ M
  · refine ⟨0, 0, Nat.zero_le _, ?_⟩
    rw [Ico_eq_empty (not_lt.mpr hMN)]; simp
  · push Not at hMN
    have hb1 : 1 ≤ b0 := hodd.pos
    set j0 := (M + 2 ^ t - 1 - b0) / 2 ^ t
    set j1 := (N + 2 ^ t - 1 - b0) / 2 ^ t
    have hkey : ∀ (K j : ℕ), b0 + 2 ^ t * j < K ↔ j < (K + 2 ^ t - 1 - b0) / 2 ^ t := by
      intro K j
      rw [show j < (K + 2 ^ t - 1 - b0) / 2 ^ t ↔ j + 1 ≤ (K + 2 ^ t - 1 - b0) / 2 ^ t from
        Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hP, add_mul, one_mul, mul_comm j]
      generalize 2 ^ t * j = q; generalize 2 ^ t = P at *; omega
    have hj01 : j0 ≤ j1 := Nat.div_le_div_right (by omega)
    have hJle : j1 - j0 ≤ (N - M) / 2 ^ t + 1 := by
      have h1 : j1 * 2 ^ t ≤ N + 2 ^ t - 1 - b0 := Nat.div_mul_le_self _ _
      have h2 : M + 2 ^ t - 1 - b0 < (j0 + 1) * 2 ^ t := by
        have := Nat.lt_div_mul_add (a := M + 2 ^ t - 1 - b0) hP
        change M + 2 ^ t - 1 - b0 < j0 * 2 ^ t + 2 ^ t at this
        linarith
      have h3 : (j1 - j0) * 2 ^ t < (N - M) + 2 ^ t := by
        have heq : (j1 - j0) * 2 ^ t + j0 * 2 ^ t = j1 * 2 ^ t := by rw [← add_mul, Nat.sub_add_cancel hj01]
        have : j0 * 2 ^ t + 2 ^ t = (j0 + 1) * 2 ^ t := by ring
        omega
      have h4 : (j1 - j0) * 2 ^ t < ((N - M) / 2 ^ t + 2) * 2 ^ t := by
        have := Nat.lt_div_mul_add (a := N - M) hP
        linarith
      have h5 : j1 - j0 < (N - M) / 2 ^ t + 2 := Nat.lt_of_mul_lt_mul_right h4
      omega
    have hev : ∀ j : ℕ, Even (2 ^ t * j) := fun j =>
      (Nat.even_pow.2 ⟨even_two, by omega⟩).mul_right j
    refine ⟨j0, j1 - j0, hJle, ?_⟩
    ext b
    simp only [mem_filter, mem_Ico, mem_map, mem_range]
    constructor
    · rintro ⟨⟨⟨hMb, hbN⟩, _⟩, hmod⟩
      have hb := Nat.mod_add_div b (2 ^ t)
      rw [hmod] at hb
      have hge : j0 ≤ b / 2 ^ t := by
        by_contra hlt; push Not at hlt
        have := (hkey M (b / 2 ^ t)).2 hlt
        omega
      have hlt : b / 2 ^ t < j1 := (hkey N (b / 2 ^ t)).1 (by rw [hb]; exact hbN)
      refine ⟨b / 2 ^ t - j0, by omega, ?_⟩
      change b0 + 2 ^ t * (j0 + (b / 2 ^ t - j0)) = b
      rw [Nat.add_sub_cancel' hge, hb]
    · rintro ⟨j, hj, hb_eq⟩
      change b0 + 2 ^ t * (j0 + j) = b at hb_eq
      subst hb_eq
      have hge : M ≤ b0 + 2 ^ t * (j0 + j) := by
        by_contra hlt; push Not at hlt
        have := (hkey M (j0 + j)).1 hlt
        omega
      have hlt : b0 + 2 ^ t * (j0 + j) < N := (hkey N (j0 + j)).2 (by omega)
      refine ⟨⟨⟨hge, hlt⟩, hodd.add_even (hev (j0 + j))⟩, ?_⟩
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb0]

private lemma fiber_Ico_even {t M N b0 : ℕ} (ht : 1 ≤ t) (heven : ¬ Odd b0) :
    ((Ico M N).filter Odd).filter (fun b => b % 2 ^ t = b0) = ∅ := by
  ext b
  simp only [mem_filter, mem_Ico, Finset.notMem_empty, iff_false, not_and]
  intro h1 hmod
  have hodd := h1.2
  have h2 : (2 : ℕ) ∣ 2 ^ t := dvd_pow_self 2 (by omega)
  have : b % 2 = b0 % 2 := by rw [← hmod, Nat.mod_mod_of_dvd b h2]
  rw [Nat.odd_iff] at hodd
  rw [Nat.not_odd_iff_even, Nat.even_iff] at heven
  omega

/-- Inner `k`-sum bound on any odd interval `[M, N)` for `Hbot(m₁ k) * Hbot(m₂ k) * e(ϑ h k)`. -/
private lemma typeII_inner_interval {t : ℕ} (ht : 1 ≤ t) (n m₁ m₂ h M N : ℕ) (ϑ : ℝ) :
    ‖∑ k ∈ (Ico M N).filter Odd,
      (((Hbot n t (m₁ * k) : ℤ) : ℂ) * ((Hbot n t (m₂ * k) : ℤ) : ℂ)) *
        D8Interfaces.e (ϑ * ((h * k : ℕ) : ℝ))‖ ≤
      2 ^ t * (2 * D8RowResidual6.fW (ϑ * 2 ^ t) (max (((N - M : ℕ) : ℝ) / 2 ^ t) 1) h) := by
  have hP : 0 < 2 ^ t := by positivity
  set Y := max (((N - M : ℕ) : ℝ) / 2 ^ t) 1
  have hY1 : 1 ≤ Y := le_max_right _ _
  have hY_ge : ((N - M : ℕ) : ℝ) / 2 ^ t ≤ Y := le_max_left _ _
  set θ := ϑ * h * 2 ^ t
  set F : ℕ → ℂ := fun k =>
    (((Hbot n t (m₁ * k) : ℤ) : ℂ) * ((Hbot n t (m₂ * k) : ℤ) : ℂ)) *
      D8Interfaces.e (ϑ * ((h * k : ℕ) : ℝ))
  set S := (Ico M N).filter Odd
  have hmaps : ∀ k ∈ S, k % 2 ^ t ∈ range (2 ^ t) := fun k _ => mem_range.2 (Nat.mod_lt k hP)
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ k0 ∈ range (2 ^ t),
      ‖∑ k ∈ S.filter (fun k => k % 2 ^ t = k0), F k‖ ≤ 2 * D8RowResidual6.fW (ϑ * 2 ^ t) Y h := by
    intro k0 hk0
    have hk0' := mem_range.1 hk0
    by_cases hodd : Odd k0
    · obtain ⟨j0, J, hJle, hfeq⟩ := fiber_Ico_eq (M := M) (N := N) ht hk0' hodd
      rw [hfeq, sum_map]
      have hterm : ∀ j ∈ range J,
          F (k0 + 2 ^ t * (j0 + j)) =
            ((((Hbot n t (m₁ * k0) : ℤ) : ℂ) * ((Hbot n t (m₂ * k0) : ℤ) : ℂ)) *
              D8Interfaces.e (ϑ * ((h * (k0 + 2 ^ t * j0) : ℕ) : ℝ))) * eC (j * θ) := by
        intro j _
        simp only [F]
        rw [Hbot_mul_shift n t m₁ k0 (j0 + j), Hbot_mul_shift n t m₂ k0 (j0 + j)]
        have he : D8Interfaces.e (ϑ * ((h * (k0 + 2 ^ t * (j0 + j)) : ℕ) : ℝ)) =
            D8Interfaces.e (ϑ * ((h * (k0 + 2 ^ t * j0) : ℕ) : ℝ)) * eC (j * θ) := by
          unfold D8Interfaces.e eC
          rw [← Complex.exp_add]; congr 1; simp only [θ]; push_cast; ring
        rw [he]; ring
      have hnorm : ‖∑ j ∈ range J, F (k0 + 2 ^ t * (j0 + j))‖ ≤ ‖∑ j ∈ range J, eC (j * θ)‖ := by
        rw [sum_congr rfl hterm, ← mul_sum, norm_mul, norm_mul, norm_mul,
            D8RowResidual2.norm_Hbot, D8RowResidual2.norm_Hbot]
        have he1 : ‖D8Interfaces.e (ϑ * ((h * (k0 + 2 ^ t * j0) : ℕ) : ℝ))‖ = 1 := by
          unfold D8Interfaces.e; exact norm_eC _
        rw [he1, one_mul, one_mul, one_mul]
      have hJ_le_2Y : (J : ℝ) ≤ 2 * Y := by
        have h1 : (J : ℝ) ≤ ((N - M) / 2 ^ t : ℕ) + 1 := by exact_mod_cast hJle
        have h2 : (((N - M) / 2 ^ t : ℕ) : ℝ) ≤ ((N - M : ℕ) : ℝ) / 2 ^ t := by
          have := Nat.cast_div_le (α := ℝ) (m := N - M) (n := 2 ^ t); push_cast at this; exact this
        linarith
      have htriv : ‖∑ j ∈ range J, eC (j * θ)‖ ≤ 2 * Y := by
        calc ‖∑ j ∈ range J, eC (j * θ)‖ ≤ (J : ℝ) := (norm_sum_le _ _).trans (by simp [norm_eC])
          _ ≤ 2 * Y := hJ_le_2Y
      refine hnorm.trans ?_
      have hθ : θ = ϑ * 2 ^ t * h := by simp only [θ]; ring
      unfold D8RowResidual6.fW
      split_ifs with hd
      · exact htriv
      · have hdpos : 0 < dn θ := by
          rw [hθ]; unfold dn; exact lt_of_le_of_ne (abs_nonneg _) (Ne.symm hd)
        rcases le_total Y (|ϑ * 2 ^ t * h - round (ϑ * 2 ^ t * h)|)⁻¹ with hm | hm
        · rw [min_eq_left hm]; exact htriv
        · rw [min_eq_right hm]
          refine (geom_range_le θ hdpos J).trans ?_
          rw [hθ]; unfold dn
          have hnn : 0 ≤ (|ϑ * 2 ^ t * h - round (ϑ * 2 ^ t * h)|)⁻¹ := inv_nonneg.2 (abs_nonneg _)
          have heq : 1 / (2 * |ϑ * 2 ^ t * h - round (ϑ * 2 ^ t * h)|) =
              (1 / 2) * (|ϑ * 2 ^ t * h - round (ϑ * 2 ^ t * h)|)⁻¹ := by field_simp
          rw [heq]; linarith
    · rw [fiber_Ico_even ht hodd]; simp only [sum_empty, norm_zero]
      exact mul_nonneg (by norm_num) (D8RowResidual6.fW_nonneg (by positivity) h)
  calc ‖∑ k0 ∈ range (2 ^ t), ∑ k ∈ S.filter (fun k => k % 2 ^ t = k0), F k‖
      ≤ ∑ k0 ∈ range (2 ^ t), ‖∑ k ∈ S.filter (fun k => k % 2 ^ t = k0), F k‖ := norm_sum_le _ _
    _ ≤ ∑ _k0 ∈ range (2 ^ t), (2 * D8RowResidual6.fW (ϑ * 2 ^ t) Y h) := sum_le_sum hfib
    _ = 2 ^ t * (2 * D8RowResidual6.fW (ϑ * 2 ^ t) Y h) := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- **Regime 1 Type II box bound (no Perron!)**: applying Cauchy–Schwarz with `k ~ B` outside
leaves `k` in an interval `(B, min(2B, x / max(m₁, m₂))]`, giving
`‖S_box‖² ≤ B₂ * A₂ * (B + 4 * 2^t * ∑_{h=1}^A fW(ϑ', max(B/2^t, 1), h))`. -/
theorem regime1_typeII_box {t A B x n : ℕ} (ht : 1 ≤ t) (ϑ : ℝ) (α β : ℕ → ℂ) :
    let g : ℕ → ℂ := fun m => if Odd m then ((Hbot n t m : ℤ) : ℂ) * D8Interfaces.e (ϑ * m) else 0
    let A2 := ∑ m ∈ Ioc A (2 * A), ‖α m‖ ^ 2
    let B2 := ∑ k ∈ Ioc B (2 * B), ‖β k‖ ^ 2
    ‖∑ m ∈ Ioc A (2 * A), α m * ∑ k ∈ (Ioc B (2 * B)).filter (fun k => m * k ≤ x), β k * g (m * k)‖ ^ 2 ≤
      B2 * A2 * ((B : ℝ) + 4 * (2 : ℝ) ^ t *
        ∑ h ∈ Icc 1 A, D8RowResidual6.fW (ϑ * 2 ^ t) (max ((B : ℝ) / 2 ^ t) 1) h) := by
  intro g A2 B2
  -- Swap sum so `k ∈ (Ioc B (2*B)).filter Odd` is outside
  have hswap : ∑ m ∈ Ioc A (2 * A), α m * ∑ k ∈ (Ioc B (2 * B)).filter (fun k => m * k ≤ x), β k * g (m * k) =
      ∑ k ∈ (Ioc B (2 * B)).filter Odd, β k *
        ∑ m ∈ (Ioc A (2 * A)).filter (fun m => Odd m ∧ m * k ≤ x),
          α m * (((Hbot n t (m * k) : ℤ) : ℂ) * D8Interfaces.e (ϑ * ((m * k : ℕ) : ℝ))) := by
    rw [bilinear_swap]
    have h1 : ∀ k ∈ Ioc B (2 * B),
        β k * ∑ m ∈ (Ioc A (2 * A)).filter (fun m => k * m ≤ x), α m * g (k * m) =
        if Odd k then β k * ∑ m ∈ (Ioc A (2 * A)).filter (fun m => Odd m ∧ m * k ≤ x),
          α m * (((Hbot n t (m * k) : ℤ) : ℂ) * D8Interfaces.e (ϑ * ((m * k : ℕ) : ℝ))) else 0 := by
      intro k _
      by_cases hk : Odd k
      · rw [if_pos hk]; congr 1
        rw [sum_filter, sum_filter]
        apply sum_congr rfl; intro m _
        rw [mul_comm k m]
        by_cases hmk : m * k ≤ x
        · by_cases hm : Odd m
          · have hodd : Odd (m * k) := hm.mul hk
            simp [g, hmk, hm, hodd]
          · have hne : ¬ Odd (m * k) := fun h => hm (Nat.odd_mul.1 h).1
            simp [g, hmk, hm, hne]
        · simp [hmk]
      · rw [if_neg hk]
        have hz : ∀ m ∈ (Ioc A (2 * A)).filter (fun m => k * m ≤ x), α m * g (k * m) = 0 := by
          intro m _
          have hne : ¬ Odd (k * m) := fun h => hk (Nat.odd_mul.1 h).1
          simp [g, hne]
        rw [sum_eq_zero hz, mul_zero]
    rw [sum_congr rfl h1, ← sum_filter]
  rw [hswap]
  -- Cauchy–Schwarz in `k`
  set Fk : ℕ → ℂ := fun k => ∑ m ∈ (Ioc A (2 * A)).filter (fun m => Odd m ∧ m * k ≤ x),
      α m * (((Hbot n t (m * k) : ℤ) : ℂ) * D8Interfaces.e (ϑ * ((m * k : ℕ) : ℝ)))
  have hCS : ‖∑ k ∈ (Ioc B (2 * B)).filter Odd, β k * Fk k‖ ^ 2 ≤
      B2 * ∑ k ∈ (Ioc B (2 * B)).filter Odd, ‖Fk k‖ ^ 2 := by
    have h1 : ‖∑ k ∈ (Ioc B (2 * B)).filter Odd, β k * Fk k‖ ≤
        ∑ k ∈ (Ioc B (2 * B)).filter Odd, ‖β k‖ * ‖Fk k‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun k _ => (norm_mul _ _).le)
    have h2 : (∑ k ∈ (Ioc B (2 * B)).filter Odd, ‖β k‖ * ‖Fk k‖) ^ 2 ≤
        (∑ k ∈ (Ioc B (2 * B)).filter Odd, ‖β k‖ ^ 2) * ∑ k ∈ (Ioc B (2 * B)).filter Odd, ‖Fk k‖ ^ 2 :=
      sum_mul_sq_le_sq_mul_sq _ _ _
    have h3 : ∑ k ∈ (Ioc B (2 * B)).filter Odd, ‖β k‖ ^ 2 ≤ B2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    calc ‖∑ k ∈ (Ioc B (2 * B)).filter Odd, β k * Fk k‖ ^ 2
        ≤ (∑ k ∈ (Ioc B (2 * B)).filter Odd, ‖β k‖ * ‖Fk k‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ k ∈ (Ioc B (2 * B)).filter Odd, ‖β k‖ ^ 2) * ∑ k ∈ (Ioc B (2 * B)).filter Odd, ‖Fk k‖ ^ 2 := h2
      _ ≤ B2 * ∑ k ∈ (Ioc B (2 * B)).filter Odd, ‖Fk k‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h3 (sum_nonneg fun _ _ => sq_nonneg _)
  have hB2_nn : 0 ≤ B2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [mul_assoc]
  refine hCS.trans (mul_le_mul_of_nonneg_left ?_ hB2_nn)
  -- Expand the square and swap `k` inside
  set S_odd := (Ioc A (2 * A)).filter Odd
  have hexpand : ∑ k ∈ (Ioc B (2 * B)).filter Odd,
      ‖∑ m ∈ (Ioc A (2 * A)).filter (fun m => Odd m ∧ m * k ≤ x),
        α m * (((Hbot n t (m * k) : ℤ) : ℂ) * D8Interfaces.e (ϑ * ((m * k : ℕ) : ℝ)))‖ ^ 2 =
      (∑ m₁ ∈ S_odd, ∑ m₂ ∈ S_odd,
        (α m₁ * starRingEnd ℂ (α m₂)) *
          ∑ k ∈ ((Ioc B (2 * B)).filter Odd).filter (fun k => m₁ * k ≤ x ∧ m₂ * k ≤ x),
            (((Hbot n t (m₁ * k) : ℤ) : ℂ) * ((Hbot n t (m₂ * k) : ℤ) : ℂ)) *
              D8Interfaces.e (ϑ * (((m₁ : ℝ) - (m₂ : ℝ)) * (k : ℝ)))).re := by
    have hterm : ∀ k ∈ (Ioc B (2 * B)).filter Odd,
        ‖∑ m ∈ (Ioc A (2 * A)).filter (fun m => Odd m ∧ m * k ≤ x),
          α m * (((Hbot n t (m * k) : ℤ) : ℂ) * D8Interfaces.e (ϑ * ((m * k : ℕ) : ℝ)))‖ ^ 2 =
        (∑ m₁ ∈ S_odd, ∑ m₂ ∈ S_odd,
          if m₁ * k ≤ x ∧ m₂ * k ≤ x then
            (α m₁ * starRingEnd ℂ (α m₂)) *
              ((((Hbot n t (m₁ * k) : ℤ) : ℂ) * ((Hbot n t (m₂ * k) : ℤ) : ℂ)) *
                D8Interfaces.e (ϑ * (((m₁ : ℝ) - (m₂ : ℝ)) * (k : ℝ))))
          else 0).re := by
      intro k _
      set T := (Ioc A (2 * A)).filter (fun m => Odd m ∧ m * k ≤ x)
      set ψ : ℕ → ℂ := fun m => α m * (((Hbot n t (m * k) : ℤ) : ℂ) * D8Interfaces.e (ϑ * ((m * k : ℕ) : ℝ)))
      have hsq : (‖∑ m ∈ T, ψ m‖ ^ 2 : ℝ) = ((∑ m ∈ T, ψ m) * starRingEnd ℂ (∑ m ∈ T, ψ m)).re := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [hsq, map_sum, sum_mul]
      congr 1
      have h1 : ∑ m₁ ∈ T, ψ m₁ * ∑ m₂ ∈ T, starRingEnd ℂ (ψ m₂) =
          ∑ m₁ ∈ S_odd, ∑ m₂ ∈ S_odd,
            if m₁ * k ≤ x ∧ m₂ * k ≤ x then ψ m₁ * starRingEnd ℂ (ψ m₂) else 0 := by
        have hT_eq : T = S_odd.filter (fun m => m * k ≤ x) := by
          ext m; simp [T, S_odd, and_assoc]
        rw [hT_eq]
        simp_rw [mul_sum, sum_filter]
        apply sum_congr rfl; intro m₁ _
        split_ifs with h1
        · apply sum_congr rfl; intro m₂ _; by_cases h2 : m₂ * k ≤ x <;> simp [h1, h2]
        · symm; apply sum_eq_zero; intro m₂ _; rw [if_neg (fun h => h1 h.1)]
      rw [h1]
      apply sum_congr rfl; intro m₁ _
      apply sum_congr rfl; intro m₂ _
      split_ifs with hcond
      · simp only [ψ, map_mul, map_intCast]
        have hconj_e : starRingEnd ℂ (D8Interfaces.e (ϑ * ((m₂ * k : ℕ) : ℝ))) =
            D8Interfaces.e (-(ϑ * ((m₂ * k : ℕ) : ℝ))) := by
          unfold D8Interfaces.e
          rw [← Complex.exp_conj]; congr 1
          simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
        rw [hconj_e]
        have he_mul : D8Interfaces.e (ϑ * ((m₁ * k : ℕ) : ℝ)) * D8Interfaces.e (-(ϑ * ((m₂ * k : ℕ) : ℝ))) =
            D8Interfaces.e (ϑ * (((m₁ : ℝ) - (m₂ : ℝ)) * (k : ℝ))) := by
          unfold D8Interfaces.e
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        calc α m₁ * (((Hbot n t (m₁ * k) : ℤ) : ℂ) * D8Interfaces.e (ϑ * ((m₁ * k : ℕ) : ℝ))) *
              (starRingEnd ℂ (α m₂) * (((Hbot n t (m₂ * k) : ℤ) : ℂ) * D8Interfaces.e (-(ϑ * ((m₂ * k : ℕ) : ℝ)))))
            = (α m₁ * starRingEnd ℂ (α m₂)) *
                ((((Hbot n t (m₁ * k) : ℤ) : ℂ) * ((Hbot n t (m₂ * k) : ℤ) : ℂ)) *
                  (D8Interfaces.e (ϑ * ((m₁ * k : ℕ) : ℝ)) * D8Interfaces.e (-(ϑ * ((m₂ * k : ℕ) : ℝ))))) := by ring
          _ = _ := by rw [he_mul]
      · rfl
    rw [sum_congr rfl hterm, ← Complex.re_sum]
    congr 1
    rw [sum_comm]
    apply sum_congr rfl; intro m₁ _
    rw [sum_comm]
    apply sum_congr rfl; intro m₂ _
    rw [mul_sum, Finset.sum_filter (s := (Ioc B (2 * B)).filter Odd)]
  rw [hexpand]
  -- Bound `.re ≤ ‖·‖ ≤ ∑_{m₁, m₂} ‖α m₁‖ * ‖α m₂‖ * ‖K(m₁, m₂)‖`
  set Ksum : ℕ → ℕ → ℂ := fun m₁ m₂ =>
    ∑ k ∈ ((Ioc B (2 * B)).filter Odd).filter (fun k => m₁ * k ≤ x ∧ m₂ * k ≤ x),
      (((Hbot n t (m₁ * k) : ℤ) : ℂ) * ((Hbot n t (m₂ * k) : ℤ) : ℂ)) *
        D8Interfaces.e (ϑ * (((m₁ : ℝ) - (m₂ : ℝ)) * (k : ℝ)))
  have hle_abs : (∑ m₁ ∈ S_odd, ∑ m₂ ∈ S_odd, (α m₁ * starRingEnd ℂ (α m₂)) * Ksum m₁ m₂).re ≤
      ∑ m₁ ∈ S_odd, ∑ m₂ ∈ S_odd, ‖α m₁‖ * ‖α m₂‖ * ‖Ksum m₁ m₂‖ := by
    refine (Complex.re_le_norm _).trans ?_
    refine (norm_sum_le _ _).trans (sum_le_sum fun m₁ _ => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun m₂ _ => ?_)
    rw [norm_mul, norm_mul, RCLike.norm_conj]
  refine hle_abs.trans ?_
  -- Bound `‖Ksum m₁ m₂‖` for `m₁ = m₂` and `m₁ ≠ m₂`
  have hK_diag : ∀ m ∈ S_odd, ‖Ksum m m‖ ≤ (B : ℝ) := by
    intro m _
    calc ‖Ksum m m‖
        ≤ ∑ _k ∈ ((Ioc B (2 * B)).filter Odd).filter (fun k => m * k ≤ x ∧ m * k ≤ x), (1 : ℝ) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
          rw [norm_mul, norm_mul, D8RowResidual2.norm_Hbot]
          have : ‖D8Interfaces.e (ϑ * (((m : ℝ) - (m : ℝ)) * (k : ℝ)))‖ = 1 := by
            unfold D8Interfaces.e; exact norm_eC _
          rw [this]; norm_num
      _ ≤ ((Ioc B (2 * B)).card : ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast (card_le_card ((filter_subset _ _).trans (filter_subset _ _)))
      _ = (B : ℝ) := by rw [Nat.card_Ioc, show 2 * B - B = B by omega]
  have hK_off : ∀ m₁ ∈ S_odd, ∀ m₂ ∈ S_odd, m₁ ≠ m₂ →
      ‖Ksum m₁ m₂‖ ≤ 2 ^ t * (2 * D8RowResidual6.fW (ϑ * 2 ^ t) (max ((B : ℝ) / 2 ^ t) 1) (Int.natAbs ((m₁ : ℤ) - m₂))) := by
    intro m₁ hm₁ m₂ hm₂ hne
    -- Interval characterization of `((Ioc B (2 * B)).filter Odd).filter (m₁*k ≤ x ∧ m₂*k ≤ x)`
    have hm1_pos : 1 ≤ m₁ := (mem_filter.1 hm₁).2.pos
    have hm2_pos : 1 ≤ m₂ := (mem_filter.1 hm₂).2.pos
    set N' := min (2 * B) (x / max m₁ m₂) + 1
    have hset : ((Ioc B (2 * B)).filter Odd).filter (fun k => m₁ * k ≤ x ∧ m₂ * k ≤ x) =
        (Ico (B + 1) N').filter Odd := by
      ext k
      simp only [mem_filter, mem_Ioc, mem_Ico]
      have hmax_pos : 1 ≤ max m₁ m₂ := le_trans hm1_pos (le_max_left _ _)
      have hiff : m₁ * k ≤ x ∧ m₂ * k ≤ x ↔ k ≤ x / max m₁ m₂ := by
        rw [Nat.le_div_iff_mul_le hmax_pos, mul_comm k, max_mul_of_nonneg _ _ (Nat.zero_le k), max_le_iff]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, hodd⟩, h3⟩
        exact ⟨⟨by omega, by have := hiff.1 h3; omega⟩, hodd⟩
      · rintro ⟨⟨h1, h2⟩, hodd⟩
        have hk2B : k ≤ 2 * B := by omega
        have hkx : k ≤ x / max m₁ m₂ := by omega
        exact ⟨⟨⟨by omega, hk2B⟩, hodd⟩, hiff.2 hkx⟩
    have hNM_le : N' - (B + 1) ≤ B := by omega
    have hY_le : max (((N' - (B + 1) : ℕ) : ℝ) / 2 ^ t) 1 ≤ max ((B : ℝ) / 2 ^ t) 1 := by
      apply max_le_max_right 1
      exact div_le_div_of_nonneg_right (by exact_mod_cast hNM_le) (by positivity)
    have hfW_mono : ∀ h, D8RowResidual6.fW (ϑ * 2 ^ t) (max (((N' - (B + 1) : ℕ) : ℝ) / 2 ^ t) 1) h ≤
        D8RowResidual6.fW (ϑ * 2 ^ t) (max ((B : ℝ) / 2 ^ t) 1) h := by
      intro h; unfold D8RowResidual6.fW; split_ifs
      · exact hY_le
      · exact min_le_min_right _ hY_le
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- `m₁ < m₂`: take complex conjugate of `Ksum m₁ m₂` to flip sign of `m₁ - m₂`
      set h := m₂ - m₁
      have hh_eq : Int.natAbs ((m₁ : ℤ) - m₂) = h := by omega
      rw [hh_eq]
      have hconj : ‖Ksum m₁ m₂‖ = ‖starRingEnd ℂ (Ksum m₁ m₂)‖ := (RCLike.norm_conj _).symm
      rw [hconj]
      have hstar : starRingEnd ℂ (Ksum m₁ m₂) =
          ∑ k ∈ (Ico (B + 1) N').filter Odd,
            (((Hbot n t (m₁ * k) : ℤ) : ℂ) * ((Hbot n t (m₂ * k) : ℤ) : ℂ)) *
              D8Interfaces.e (ϑ * ((h * k : ℕ) : ℝ)) := by
        simp only [Ksum, hset, map_sum]
        apply sum_congr rfl; intro k _
        simp only [map_mul, map_intCast]
        congr 1
        unfold D8Interfaces.e
        rw [← Complex.exp_conj]; congr 1
        simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, h]
        rw [Nat.cast_mul, Nat.cast_sub hlt.le]; push_cast; ring
      rw [hstar]
      exact (typeII_inner_interval ht n m₁ m₂ h (B + 1) N' ϑ).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hfW_mono h) (by norm_num)) (by positivity))
    · -- `m₂ < m₁`
      set h := m₁ - m₂
      have hh_eq : Int.natAbs ((m₁ : ℤ) - m₂) = h := by omega
      rw [hh_eq]
      have heq : Ksum m₁ m₂ =
          ∑ k ∈ (Ico (B + 1) N').filter Odd,
            (((Hbot n t (m₁ * k) : ℤ) : ℂ) * ((Hbot n t (m₂ * k) : ℤ) : ℂ)) *
              D8Interfaces.e (ϑ * ((h * k : ℕ) : ℝ)) := by
        simp only [Ksum, hset]
        apply sum_congr rfl; intro k _
        congr 2; simp only [h]; rw [Nat.cast_mul, Nat.cast_sub hgt.le]
      rw [heq]
      exact (typeII_inner_interval ht n m₁ m₂ h (B + 1) N' ϑ).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hfW_mono h) (by norm_num)) (by positivity))
  -- Split `∑_{m₁, m₂ ∈ S_odd}` into diagonal `m₁ = m₂`, upper `m₁ > m₂`, lower `m₁ < m₂`
  set Wf : ℕ → ℝ := fun h => 2 ^ t * (2 * D8RowResidual6.fW (ϑ * 2 ^ t) (max ((B : ℝ) / 2 ^ t) 1) h)
  have hbound_pair : ∀ m₁ ∈ S_odd, ∀ m₂ ∈ S_odd,
      ‖α m₁‖ * ‖α m₂‖ * ‖Ksum m₁ m₂‖ ≤
        if m₁ = m₂ then ‖α m₁‖ ^ 2 * (B : ℝ)
        else ‖α m₁‖ * ‖α m₂‖ * Wf (Int.natAbs ((m₁ : ℤ) - m₂)) := by
    intro m₁ hm₁ m₂ hm₂
    split_ifs with heq
    · subst heq; rw [sq]; exact mul_le_mul_of_nonneg_left (hK_diag m₁ hm₁) (by positivity)
    · exact mul_le_mul_of_nonneg_left (hK_off m₁ hm₁ m₂ hm₂ heq) (by positivity)
  have hsplit_all : ∑ m₁ ∈ S_odd, ∑ m₂ ∈ S_odd, ‖α m₁‖ * ‖α m₂‖ * ‖Ksum m₁ m₂‖ ≤
      (∑ m ∈ S_odd, ‖α m‖ ^ 2 * (B : ℝ)) +
      2 * ∑ h ∈ Icc 1 A, Wf h * ∑ m ∈ S_odd.filter (fun m => m + h ∈ S_odd), ‖α (m + h)‖ * ‖α m‖ := by
    have h1 := sum_le_sum fun m₁ hm₁ => sum_le_sum fun m₂ hm₂ => hbound_pair m₁ hm₁ m₂ hm₂
    refine h1.trans ?_
    have h2 : ∑ m₁ ∈ S_odd, ∑ m₂ ∈ S_odd,
        (if m₁ = m₂ then ‖α m₁‖ ^ 2 * (B : ℝ) else ‖α m₁‖ * ‖α m₂‖ * Wf (Int.natAbs ((m₁ : ℤ) - m₂))) =
        (∑ m ∈ S_odd, ‖α m‖ ^ 2 * (B : ℝ)) +
        ∑ m₁ ∈ S_odd, ∑ m₂ ∈ S_odd.filter (fun m₂ => m₂ < m₁), ‖α m₁‖ * ‖α m₂‖ * Wf (m₁ - m₂) +
        ∑ m₁ ∈ S_odd, ∑ m₂ ∈ S_odd.filter (fun m₂ => m₁ < m₂), ‖α m₁‖ * ‖α m₂‖ * Wf (m₂ - m₁) := by
      have hper : ∀ m₁ ∈ S_odd,
          ∑ m₂ ∈ S_odd, (if m₁ = m₂ then ‖α m₁‖ ^ 2 * (B : ℝ) else ‖α m₁‖ * ‖α m₂‖ * Wf (Int.natAbs ((m₁ : ℤ) - m₂))) =
            ‖α m₁‖ ^ 2 * (B : ℝ) +
            ∑ m₂ ∈ S_odd.filter (fun m₂ => m₂ < m₁), ‖α m₁‖ * ‖α m₂‖ * Wf (m₁ - m₂) +
            ∑ m₂ ∈ S_odd.filter (fun m₂ => m₁ < m₂), ‖α m₁‖ * ‖α m₂‖ * Wf (m₂ - m₁) := by
        intro m₁ hm₁
        rw [← sum_filter_add_sum_filter_not S_odd (fun m₂ => m₁ = m₂)]
        have hdiag_f : S_odd.filter (fun m₂ => m₁ = m₂) = {m₁} := by
          ext m₂; simp only [mem_filter, mem_singleton]; constructor
          · rintro ⟨_, rfl⟩; rfl
          · rintro rfl; exact ⟨hm₁, rfl⟩
        rw [hdiag_f, sum_singleton, if_pos rfl]
        rw [← sum_filter_add_sum_filter_not (S_odd.filter (fun m₂ => ¬ m₁ = m₂)) (fun m₂ => m₂ < m₁)]
        have hf1 : (S_odd.filter (fun m₂ => ¬ m₁ = m₂)).filter (fun m₂ => m₂ < m₁) =
            S_odd.filter (fun m₂ => m₂ < m₁) := by
          ext m₂; simp only [mem_filter]; constructor
          · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
        have hf2 : (S_odd.filter (fun m₂ => ¬ m₁ = m₂)).filter (fun m₂ => ¬ m₂ < m₁) =
            S_odd.filter (fun m₂ => m₁ < m₂) := by
          ext m₂; simp only [mem_filter]; constructor
          · rintro ⟨⟨h1, hne⟩, h2⟩; exact ⟨h1, by omega⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, by omega⟩
        rw [hf1, hf2, add_assoc]
        congr 1; congr 1
        · apply sum_congr rfl; intro m₂ hm₂
          have hlt := (mem_filter.1 hm₂).2
          rw [if_neg (by omega)]; congr 2; omega
        · apply sum_congr rfl; intro m₂ hm₂
          have hlt := (mem_filter.1 hm₂).2
          rw [if_neg (by omega)]; congr 2; omega
      rw [sum_congr rfl hper, sum_add_distrib, sum_add_distrib]
    rw [h2]
    have hsym : ∑ m₁ ∈ S_odd, ∑ m₂ ∈ S_odd.filter (fun m₂ => m₁ < m₂), ‖α m₁‖ * ‖α m₂‖ * Wf (m₂ - m₁) =
        ∑ m₁ ∈ S_odd, ∑ m₂ ∈ S_odd.filter (fun m₂ => m₂ < m₁), ‖α m₁‖ * ‖α m₂‖ * Wf (m₁ - m₂) := by
      simp_rw [sum_filter]
      rw [sum_comm]
      apply sum_congr rfl; intro m₁ _
      apply sum_congr rfl; intro m₂ _
      split_ifs <;> ring
    rw [hsym, add_assoc, ← two_mul]
    have hreindex : ∑ m₁ ∈ S_odd, ∑ m₂ ∈ S_odd.filter (fun m₂ => m₂ < m₁), ‖α m₁‖ * ‖α m₂‖ * Wf (m₁ - m₂) =
        ∑ h ∈ Icc 1 A, Wf h * ∑ m ∈ S_odd.filter (fun m => m + h ∈ S_odd), ‖α (m + h)‖ * ‖α m‖ := by
      simp_rw [mul_sum]
      rw [sum_sigma', sum_sigma']
      refine sum_bij (fun ⟨m₁, m₂⟩ _ => ⟨m₁ - m₂, m₂⟩) ?_ ?_ ?_ ?_
      · rintro ⟨m₁, m₂⟩ hmem
        simp only [mem_sigma, mem_filter, mem_Icc] at hmem ⊢
        obtain ⟨hm₁, hm₂, hlt⟩ := hmem
        have h1 := mem_Ioc.1 (mem_filter.1 hm₁).1
        have h2 := mem_Ioc.1 (mem_filter.1 hm₂).1
        exact ⟨⟨by omega, by omega⟩, hm₂, by rwa [Nat.add_sub_cancel' hlt.le]⟩
      · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        simp only [mem_sigma, mem_filter] at h₁ h₂
        have : a₁ = a₂ := by omega
        subst this; obtain ⟨_, rfl⟩ := heq; rfl
      · rintro ⟨h, m⟩ hmem
        simp only [mem_sigma, mem_Icc, mem_filter] at hmem
        obtain ⟨⟨hh1, _⟩, hm, hmh⟩ := hmem
        refine ⟨⟨m + h, m⟩, ?_, ?_⟩
        · simp only [mem_sigma, mem_filter]
          exact ⟨hmh, hm, by omega⟩
        · simp [Nat.add_sub_cancel_left]
      · rintro ⟨m₁, m₂⟩ hmem
        simp only [mem_sigma, mem_filter] at hmem
        rw [Nat.add_sub_cancel' hmem.2.2.le]; ring
    rw [hreindex]
  refine hsplit_all.trans ?_
  -- Bound `∑_{m ∈ S_odd} ‖α m‖^2 ≤ A2` and `∑_{m} ‖α(m+h)‖ ‖α m‖ ≤ A2` by Cauchy–Schwarz
  have hdiag_le : ∑ m ∈ S_odd, ‖α m‖ ^ 2 * (B : ℝ) ≤ A2 * (B : ℝ) := by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)) (Nat.cast_nonneg B)
  have hoff_le : ∀ h ∈ Icc 1 A,
      ∑ m ∈ S_odd.filter (fun m => m + h ∈ S_odd), ‖α (m + h)‖ * ‖α m‖ ≤ A2 := by
    intro h _
    set T := S_odd.filter (fun m => m + h ∈ S_odd)
    have hsq : (∑ m ∈ T, ‖α (m + h)‖ * ‖α m‖) ^ 2 ≤
        (∑ m ∈ T, ‖α (m + h)‖ ^ 2) * (∑ m ∈ T, ‖α m‖ ^ 2) := sum_mul_sq_le_sq_mul_sq _ _ _
    have h1 : ∑ m ∈ T, ‖α (m + h)‖ ^ 2 ≤ A2 := by
      have hinj : ∑ m ∈ T, ‖α (m + h)‖ ^ 2 = ∑ u ∈ T.image (· + h), ‖α u‖ ^ 2 := by
        rw [sum_image (fun x _ y _ hxy => by omega)]
      rw [hinj]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
      intro u hu; obtain ⟨m, hm, rfl⟩ := mem_image.1 hu
      exact (mem_filter.1 (mem_filter.1 hm).2).1
    have h2 : ∑ m ∈ T, ‖α m‖ ^ 2 ≤ A2 :=
      sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (filter_subset _ _)) (fun _ _ _ => sq_nonneg _)
    have hA2_nn : 0 ≤ A2 := sum_nonneg fun _ _ => sq_nonneg _
    have hmul : (∑ m ∈ T, ‖α (m + h)‖ * ‖α m‖) ^ 2 ≤ A2 ^ 2 := by
      calc (∑ m ∈ T, ‖α (m + h)‖ * ‖α m‖) ^ 2 ≤ A2 * A2 := hsq.trans (mul_le_mul h1 h2 (sum_nonneg fun _ _ => sq_nonneg _) hA2_nn)
        _ = A2 ^ 2 := (sq A2).symm
    nlinarith [sum_nonneg (s := T) (f := fun m => ‖α (m + h)‖ * ‖α m‖) fun _ _ => by positivity]
  have hWf_nn : ∀ h, 0 ≤ Wf h := fun h =>
    mul_nonneg (by positivity) (mul_nonneg (by norm_num) (D8RowResidual6.fW_nonneg (by positivity) h))
  calc (∑ m ∈ S_odd, ‖α m‖ ^ 2 * (B : ℝ)) +
        2 * ∑ h ∈ Icc 1 A, Wf h * ∑ m ∈ S_odd.filter (fun m => m + h ∈ S_odd), ‖α (m + h)‖ * ‖α m‖
      ≤ A2 * (B : ℝ) + 2 * ∑ h ∈ Icc 1 A, Wf h * A2 :=
        add_le_add hdiag_le (mul_le_mul_of_nonneg_left
          (sum_le_sum fun h hh => mul_le_mul_of_nonneg_left (hoff_le h hh) (hWf_nn h)) (by norm_num))
    _ = A2 * ((B : ℝ) + 2 * ∑ h ∈ Icc 1 A, Wf h) := by rw [← sum_mul]; ring
    _ = A2 * ((B : ℝ) + 4 * (2 : ℝ) ^ t *
          ∑ h ∈ Icc 1 A, D8RowResidual6.fW (ϑ * 2 ^ t) (max ((B : ℝ) / 2 ^ t) 1) h) := by
        congr 1; congr 1; simp only [Wf, ← mul_sum]; ring


/-! ## Part 4: Assembly of Regime 1 (`HbotRegime1 κ`) -/

private lemma poly_exp_le_one {κ : ℝ} (hκ : 0 < κ) :
    ∃ L₁ : ℕ, ∀ L ≥ L₁, (L : ℝ) ^ 5 * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2)) ≤ 1 := by
  set m : ℕ := ⌈10 / κ⌉₊ + 1
  have hm_ge : (10 / κ : ℝ) + 1 ≤ (m : ℝ) := by
    have := Nat.le_ceil (10 / κ)
    push_cast [m]; linarith
  have hm_mul : (5 : ℝ) + κ / 2 ≤ (m : ℝ) * (κ / 2) := by
    have h1 : (10 / κ + 1) * (κ / 2) ≤ (m : ℝ) * (κ / 2) :=
      mul_le_mul_of_nonneg_right hm_ge (by positivity)
    have h2 : (10 / κ + 1) * (κ / 2) = 5 + κ / 2 := by field_simp; ring
    linarith
  set C : ℝ := (4 : ℝ) ^ m * (Nat.factorial m : ℝ)
  have hC_pos : 0 < C := by positivity
  set L₁ : ℕ := max 2 (⌈C ^ (2 / κ)⌉₊ + 1)
  refine ⟨L₁, fun L hL => ?_⟩
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hL_pos : (0 : ℝ) < L := by linarith
  have hC_le : C ≤ (L : ℝ) ^ (κ / 2) := by
    have hL_ge : C ^ (2 / κ) ≤ (L : ℝ) := by
      have h1 : C ^ (2 / κ) ≤ (⌈C ^ (2 / κ)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈C ^ (2 / κ)⌉₊ : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show ⌈C ^ (2 / κ)⌉₊ ≤ L by omega)
      linarith
    calc C = (C ^ (2 / κ)) ^ (κ / 2) := by
          rw [← Real.rpow_mul hC_pos.le, show (2 / κ) * (κ / 2) = 1 by field_simp, Real.rpow_one]
      _ ≤ (L : ℝ) ^ (κ / 2) := Real.rpow_le_rpow (by positivity) hL_ge (by positivity)
  have hexp_ge : (L : ℝ) ^ 5 ≤ Real.exp ((1 / 4) * (L : ℝ) ^ (κ / 2)) := by
    have hfac := Real.pow_div_factorial_le_exp ((1 / 4) * (L : ℝ) ^ (κ / 2)) (by positivity) m
    have hpow : ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) ^ m / (Nat.factorial m : ℝ) =
        (L : ℝ) ^ ((m : ℝ) * (κ / 2)) / C := by
      rw [mul_pow, one_div, inv_pow, ← Real.rpow_natCast ((L : ℝ) ^ (κ / 2)), ← Real.rpow_mul hL_pos.le, mul_comm (κ / 2)]
      simp only [C]; field_simp
    rw [hpow] at hfac
    have hge1 : (L : ℝ) ^ 5 * C ≤ (L : ℝ) ^ ((m : ℝ) * (κ / 2)) := by
      calc (L : ℝ) ^ 5 * C ≤ (L : ℝ) ^ 5 * (L : ℝ) ^ (κ / 2) :=
            mul_le_mul_of_nonneg_left hC_le (by positivity)
        _ = (L : ℝ) ^ ((5 : ℝ) + κ / 2) := by rw [← Real.rpow_natCast, ← Real.rpow_add hL_pos]; norm_num
        _ ≤ (L : ℝ) ^ ((m : ℝ) * (κ / 2)) := Real.rpow_le_rpow_of_exponent_le hL1 hm_mul
    have hge2 : (L : ℝ) ^ 5 ≤ (L : ℝ) ^ ((m : ℝ) * (κ / 2)) / C :=
      (le_div_iff₀ hC_pos).2 hge1
    exact hge2.trans hfac
  calc (L : ℝ) ^ 5 * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2))
      ≤ Real.exp ((1 / 4) * (L : ℝ) ^ (κ / 2)) * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2)) :=
        mul_le_mul_of_nonneg_right hexp_ge (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; ring_nf; simp

set_option maxHeartbeats 1600000 in
/-- **Regime 1 of Proposition `pvcc-prop:hbot`** (`D8RowResidual5.HbotRegime1 κ`), proved
unconditionally for all `0 < κ ≤ 1 / 4`. -/
theorem hbotRegime1 (κ : ℝ) (hκ : 0 < κ) (hκ4 : κ ≤ 1 / 4) : HbotRegime1 κ := by
  obtain ⟨L₁, hL₁⟩ := poly_exp_le_one hκ
  refine ⟨100000, max (2 ^ 20) L₁, fun L hL n t hyp ϑ b r hd hnotM => ?_⟩
  obtain ⟨hn, ht1, ht2, _⟩ := hyp
  have hL20 : 2 ^ 20 ≤ L := le_of_max_le_left hL
  have hL200 : 200 ≤ L := le_trans (by norm_num) hL20
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hL1' : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have ht_pos : 1 ≤ t := by
    have : (1 : ℝ) ≤ (t : ℝ) := by have hL200' : (200 : ℝ) ≤ L := (by exact_mod_cast hL200); linarith
    exact_mod_cast this
  -- Bounds on `R = Rk κ L = ⌊exp(L^(κ/2))⌋₊`
  set R := Rk κ L
  have hLκ_ge1 : (1 : ℝ) ≤ (L : ℝ) ^ (κ / 2) := Real.one_le_rpow hL1' (by positivity)
  have hexp_ge2 : (2 : ℝ) ≤ Real.exp ((L : ℝ) ^ (κ / 2)) := by
    have h1 : (1 : ℝ) + (L : ℝ) ^ (κ / 2) ≤ Real.exp ((L : ℝ) ^ (κ / 2)) := by
      linarith [Real.add_one_le_exp ((L : ℝ) ^ (κ / 2))]
    linarith
  have hR_ge_half : (1 / 2 : ℝ) * Real.exp ((L : ℝ) ^ (κ / 2)) ≤ (R : ℝ) := by
    have hfl : Real.exp ((L : ℝ) ^ (κ / 2)) - 1 < (R : ℝ) := Nat.sub_one_lt_floor (Real.exp ((L : ℝ) ^ (κ / 2)))
    linarith
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ (R : ℝ) := by linarith
    exact_mod_cast this
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast hR1
  have hR_le_exp : (R : ℝ) ≤ Real.exp ((L : ℝ) ^ (κ / 2)) := Nat.floor_le (Real.exp_pos _).le
  -- `R ≤ 2^(0.002 * L)` since `L ≥ 2^20` and `κ/2 ≤ 1/8`
  have hR_le_pow : (R : ℝ) ≤ (2 : ℝ) ^ ((0.002 : ℝ) * L) := by
    have hκ8 : (L : ℝ) ^ (κ / 2) ≤ (L : ℝ) ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1' (by linarith)
    have hL78 : (1000 : ℝ) ≤ (L : ℝ) ^ (7 / 8 : ℝ) := by
      have h1 : (2 : ℝ) ^ (20 : ℝ) ≤ (L : ℝ) := by
        rw [show (2 : ℝ) ^ (20 : ℝ) = ((2 ^ 20 : ℕ) : ℝ) by norm_num]; exact_mod_cast hL20
      calc (1000 : ℝ) ≤ (2 : ℝ) ^ (17 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (35 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = ((2 : ℝ) ^ (20 : ℝ)) ^ (7 / 8 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (L : ℝ) ^ (7 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have hL18 : (L : ℝ) ^ (1 / 8 : ℝ) ≤ (0.001 : ℝ) * L := by
      have hmul : (L : ℝ) ^ (1 / 8 : ℝ) * (1000 : ℝ) ≤ (L : ℝ) ^ (1 / 8 : ℝ) * (L : ℝ) ^ (7 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_left hL78 (by positivity)
      rw [← Real.rpow_add hL_pos, show (1 / 8 : ℝ) + 7 / 8 = 1 by norm_num, Real.rpow_one] at hmul
      linarith
    have he2 : Real.exp 1 ≤ (2 : ℝ) ^ (2 : ℝ) := by
      have := Real.exp_one_lt_d9; norm_num; linarith
    calc (R : ℝ) ≤ Real.exp ((L : ℝ) ^ (κ / 2)) := hR_le_exp
      _ ≤ Real.exp ((0.001 : ℝ) * L) := Real.exp_le_exp.2 (hκ8.trans hL18)
      _ = (Real.exp 1) ^ ((0.001 : ℝ) * L) := by rw [← Real.exp_mul]; ring_nf
      _ ≤ ((2 : ℝ) ^ (2 : ℝ)) ^ ((0.001 : ℝ) * L) := Real.rpow_le_rpow (Real.exp_pos 1).le he2 (by positivity)
      _ = (2 : ℝ) ^ ((0.002 : ℝ) * L) := by rw [← Real.rpow_mul (by norm_num), show (2 : ℝ) * ((0.001 : ℝ) * L) = (0.002 : ℝ) * L by ring]
  have h2_091 : (2 : ℝ) ^ ((0.91 : ℝ) * L) * (L : ℝ) * (R : ℝ) ≤ (2 : ℝ) ^ L / (R : ℝ) := by
    rw [le_div_iff₀ hR_pos]
    have hL_le : (L : ℝ) ≤ (2 : ℝ) ^ ((0.05 : ℝ) * L) := by
      have hfac := Real.pow_div_factorial_le_exp ((0.01 : ℝ) * L) (by positivity) 2
      have hL2 : (L : ℝ) ≤ ((0.01 : ℝ) * L) ^ 2 / (Nat.factorial 2 : ℝ) := by
        have hL20' : (2 ^ 20 : ℝ) ≤ L := by exact_mod_cast hL20
        simp only [Nat.factorial]; norm_num; nlinarith
      have he2 : Real.exp ((0.01 : ℝ) * L) ≤ (2 : ℝ) ^ ((0.05 : ℝ) * L) := by
        have h1' : Real.exp 1 ≤ (2 : ℝ) ^ (5 : ℝ) := by have := Real.exp_one_lt_d9; norm_num; linarith
        calc Real.exp ((0.01 : ℝ) * L) = (Real.exp 1) ^ ((0.01 : ℝ) * L) := by rw [← Real.exp_mul]; ring_nf
          _ ≤ ((2 : ℝ) ^ (5 : ℝ)) ^ ((0.01 : ℝ) * L) := Real.rpow_le_rpow (Real.exp_pos 1).le h1' (by positivity)
          _ = (2 : ℝ) ^ ((0.05 : ℝ) * L) := by rw [← Real.rpow_mul (by norm_num), show (5 : ℝ) * ((0.01 : ℝ) * L) = (0.05 : ℝ) * L by ring]
      exact hL2.trans (hfac.trans he2)
    calc (2 : ℝ) ^ ((0.91 : ℝ) * L) * (L : ℝ) * (R : ℝ) * (R : ℝ)
        ≤ (2 : ℝ) ^ ((0.91 : ℝ) * L) * (2 : ℝ) ^ ((0.05 : ℝ) * L) * (2 : ℝ) ^ ((0.002 : ℝ) * L) * (2 : ℝ) ^ ((0.002 : ℝ) * L) := by
          gcongr
      _ = (2 : ℝ) ^ ((0.964 : ℝ) * L) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          rw [show (0.91 : ℝ) * L + (0.05 : ℝ) * L + (0.002 : ℝ) * L + (0.002 : ℝ) * L = (0.964 : ℝ) * L by ring]
      _ ≤ (2 : ℝ) ^ (L : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (2 : ℝ) ^ L := Real.rpow_natCast 2 L
  -- Setup Vaughan at `uL = L / 3`, `U = 2 ^ uL`, `x = n - 1`
  have hn_ge2 : 2 ≤ n := le_trans (by norm_num : 2 ≤ 2 ^ (200 - 1)) (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hn.1)
  have h2L_le_2n : (2 : ℝ) ^ L ≤ 2 * (n : ℝ) := by
    have h1 : (2 : ℝ) ^ (L - 1) ≤ (n : ℝ) := by exact_mod_cast hn.1
    have h2 : (2 : ℝ) ^ L = 2 * (2 : ℝ) ^ (L - 1) := by
      rw [← pow_succ', show L - 1 + 1 = L by omega]
    linarith
  set x := n - 1
  have hx_le : x ≤ 2 ^ L := by have := hn.2; omega
  set uL := L / 3
  set U := 2 ^ uL
  have hU1 : 1 ≤ U := Nat.one_le_pow _ _ (by norm_num)
  have hUx : U ≤ x := by
    have h1 : U ≤ 2 ^ (L - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (L - 2) < 2 ^ (L - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have := hn.1; omega
  have hU2_le_divR : ((U ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ L / (R : ℝ) := by
    rw [le_div_iff₀ hR_pos]
    have hU2_le : ((U ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((0.70 : ℝ) * L) := by
      have : U ^ 2 = 2 ^ (2 * uL) := by simp only [U, ← pow_mul, mul_comm]
      rw [this, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (2 * uL : ℝ) ≤ (2 / 3 : ℝ) * L := by
          have h1 : 2 * uL ≤ 2 * L / 3 := by omega
          have h2 : (3 * (2 * uL) : ℕ) ≤ 2 * L := by omega
          have h3 : (3 : ℝ) * (2 * uL : ℕ) ≤ 2 * (L : ℝ) := by exact_mod_cast h2
          push_cast at h3 ⊢; linarith
        push_cast; linarith)
    calc ((U ^ 2 : ℕ) : ℝ) * (R : ℝ)
        ≤ (2 : ℝ) ^ ((0.70 : ℝ) * L) * (2 : ℝ) ^ ((0.002 : ℝ) * L) := mul_le_mul hU2_le hR_le_pow hR_pos.le (by positivity)
      _ = (2 : ℝ) ^ ((0.702 : ℝ) * L) := by rw [← Real.rpow_add (by norm_num), show (0.70 : ℝ) * L + (0.002 : ℝ) * L = (0.702 : ℝ) * L by ring]
      _ ≤ (2 : ℝ) ^ (L : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (2 : ℝ) ^ L := Real.rpow_natCast 2 L
  set g : ℕ → ℂ := fun m => if Odd m then ((Hbot n t m : ℤ) : ℂ) * D8Interfaces.e (ϑ * m) else 0
  have hg1 : ∀ m, ‖g m‖ ≤ 1 := by
    intro m; simp only [g]; split_ifs
    · rw [norm_mul, D8RowResidual2.norm_Hbot]
      have : ‖D8Interfaces.e (ϑ * m)‖ = 1 := by unfold D8Interfaces.e; exact norm_eC _
      rw [this]; norm_num
    · simp
  have hHbot_eq : HbotSum n t ϑ = ∑ m ∈ Icc 1 x, (Λ m : ℂ) * g m := by
    unfold HbotSum
    have hIco : Ico 1 n = Icc 1 x := by ext m; simp only [mem_Ico, mem_Icc]; omega
    rw [hIco, sum_filter]
    apply sum_congr rfl; intro m _
    simp only [g]; split_ifs <;> ring
  set F : ArithmeticFunction ℝ := ⟨fun m => if m ≤ U then Λ m else 0, by simp⟩
  set G : ArithmeticFunction ℝ := ⟨fun m => if m ≤ U then (ArithmeticFunction.moebius m : ℝ) else 0, by simp⟩
  set cGF : ℕ → ℝ := fun a => (G * F) a
  set apr : ℕ → ℝ := fun a => (((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - G) *
    (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) a
  have hVsplit := vaughan_split_Icc hU1 hUx g
  -- Common target `Tgt = (2^L) * L^5 / √R`
  set Tgt := (2 : ℝ) ^ L * (L : ℝ) ^ 5 / Real.sqrt (R : ℝ)
  have hsqrt_pos : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.2 hR_pos
  have hsqrt_le : Real.sqrt (R : ℝ) ≤ (R : ℝ) := by
    have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
    calc Real.sqrt (R : ℝ) ≤ Real.sqrt ((R : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (R : ℝ) := Real.sqrt_sq hR_pos.le
  have hdivR_le_sqrt : (2 : ℝ) ^ L / (R : ℝ) ≤ (2 : ℝ) ^ L / Real.sqrt (R : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hsqrt_pos hsqrt_le
  -- Piece 1: `m ≤ U`
  have hP1 : ‖∑ m ∈ Icc 1 U, (Λ m : ℂ) * g m‖ ≤ Tgt := by
    have h1 : ‖∑ m ∈ Icc 1 U, (Λ m : ℂ) * g m‖ ≤ (U : ℝ) * (L : ℝ) := by
      calc _ ≤ ∑ m ∈ Icc 1 U, ‖(Λ m : ℂ) * g m‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Icc 1 U, Λ m := sum_le_sum fun m _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hg1 m)
        _ ≤ (U : ℝ) * (L : ℝ) := sum_Icc_vonMangoldt_le (hUx.trans hx_le)
    have hU_le_U2 : (U : ℝ) ≤ ((U ^ 2 : ℕ) : ℝ) := by
      have : U ≤ U ^ 2 := Nat.le_self_pow (by norm_num) U
      exact_mod_cast this
    have hU_div : (U : ℝ) ≤ (2 : ℝ) ^ L / Real.sqrt (R : ℝ) :=
      (hU_le_U2.trans hU2_le_divR).trans hdivR_le_sqrt
    have hL5 : (L : ℝ) ≤ (L : ℝ) ^ 5 := by
      calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (L : ℝ) ^ 5 := pow_le_pow_right₀ hL1' (by norm_num)
    exact h1.trans (by
      calc (U : ℝ) * (L : ℝ) ≤ ((2 : ℝ) ^ L / Real.sqrt (R : ℝ)) * (L : ℝ) ^ 5 :=
            mul_le_mul hU_div hL5 hL_pos.le (by positivity)
        _ = Tgt := by simp only [Tgt]; ring)
  -- Helper for odd inner sum in Type I
  have hI_inner_eq : ∀ a N : ℕ, ‖∑ b ∈ Icc 1 N, g (a * b)‖ ≤
      ‖∑ b ∈ (Ico 1 (N + 1)).filter Odd,
        ((Hbot n t (a * b) : ℤ) : ℂ) * D8Interfaces.e (ϑ * ((a * b : ℕ) : ℝ))‖ := by
    intro a N
    by_cases ha : Odd a
    · have hI : Icc 1 N = Ico 1 (N + 1) := by ext b; simp only [mem_Icc, mem_Ico]; omega
      rw [hI, sum_filter]
      have hcongr : ∀ b ∈ Ico 1 (N + 1), g (a * b) =
          if Odd b then ((Hbot n t (a * b) : ℤ) : ℂ) * D8Interfaces.e (ϑ * ((a * b : ℕ) : ℝ)) else 0 := by
        intro b _; simp only [g]; by_cases hb : Odd b
        · rw [if_pos (ha.mul hb), if_pos hb]
        · rw [if_neg (fun h => hb (Nat.odd_mul.1 h).2), if_neg hb]
      rw [sum_congr rfl hcongr]
    · have hz : ∀ b ∈ Icc 1 N, g (a * b) = 0 := by
        intro b _; simp only [g]; rw [if_neg (fun h => ha (Nat.odd_mul.1 h).1)]
      rw [sum_eq_zero hz, norm_zero]; exact norm_nonneg _
  -- Type I unified bound on `∑_{a ∈ Icc 1 U} ‖∑_{b=1}^{Nf a} g(ab)‖`
  have hTypeI_core : ∀ (Nf : ℕ → ℕ), (∀ a ∈ Icc 1 U, Nf a ≤ x / a) →
      ∑ a ∈ Icc 1 U, ‖∑ b ∈ Icc 1 (Nf a), g (a * b)‖ ≤ 3000 * (2 : ℝ) ^ L * (L : ℝ) ^ 2 / (R : ℝ) := by
    intro Nf hNf
    have hsplit1 : Icc 1 U = insert 1 (Ioc (2 ^ 0) (2 ^ uL)) := by
      ext a; simp only [mem_Icc, mem_insert, mem_Ioc, pow_zero, U]; omega
    have hnot1 : (1 : ℕ) ∉ Ioc (2 ^ 0) (2 ^ uL) := by simp
    rw [hsplit1, sum_insert hnot1, sum_Ioc_dyadic 0 uL (Nat.zero_le uL)]
    have hdyad_bound : ∀ A : ℕ, 1 ≤ A → 2 * A ≤ 2 * U → ∀ S : Finset ℕ, S ⊆ Icc A (2 * A) →
        (∀ a ∈ S, Nf a ≤ x / a) →
        ∑ a ∈ S, ‖∑ b ∈ Icc 1 (Nf a), g (a * b)‖ ≤ 1500 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) := by
      intro A hA1 hA2U S hS hNfS
      set Y := (2 : ℝ) ^ L / ((A : ℝ) * (2 : ℝ) ^ t)
      have h2A_le : ((2 * A : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((0.51 : ℝ) * L) := by
        have h1 : 2 * A ≤ 2 ^ (uL + 1) := by
          have : 2 * U = 2 ^ (uL + 1) := by simp only [U]; ring
          omega
        have h2 : ((2 * A : ℕ) : ℝ) ≤ (2 : ℝ) ^ (uL + 1) := by exact_mod_cast h1
        refine h2.trans ?_
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have huL : (uL : ℝ) ≤ (L : ℝ) / 3 := by
          have h3 : (3 * uL : ℕ) ≤ L := by omega
          have h3R : (3 : ℝ) * (uL : ℝ) ≤ (L : ℝ) := by exact_mod_cast h3
          linarith
        have hL200' : (200 : ℝ) ≤ L := by exact_mod_cast hL200
        push_cast; linarith
      have hY1 : 1 ≤ Y := by
        rw [one_le_div (by positivity)]
        have hA_le : (A : ℝ) ≤ (2 : ℝ) ^ ((0.51 : ℝ) * L) := (show (A : ℝ) ≤ ((2 * A : ℕ) : ℝ) by exact_mod_cast (show A ≤ 2 * A by omega)).trans h2A_le
        have h2t_le : (2 : ℝ) ^ t ≤ (2 : ℝ) ^ ((0.35 : ℝ) * L) := by
          rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ht2
        calc (A : ℝ) * (2 : ℝ) ^ t ≤ (2 : ℝ) ^ ((0.51 : ℝ) * L) * (2 : ℝ) ^ ((0.35 : ℝ) * L) :=
              mul_le_mul hA_le h2t_le (by positivity) (by positivity)
          _ = (2 : ℝ) ^ ((0.86 : ℝ) * L) := by rw [← Real.rpow_add (by norm_num), show (0.51 : ℝ) * L + (0.35 : ℝ) * L = (0.86 : ℝ) * L by ring]
          _ ≤ (2 : ℝ) ^ (L : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = (2 : ℝ) ^ L := Real.rpow_natCast 2 L
      have hper : ∀ a ∈ S, ‖∑ b ∈ Icc 1 (Nf a), g (a * b)‖ ≤
          2 * ((2 : ℝ) ^ t * D8RowResidual6.fW (ϑ * 2 ^ t) (2 * Y) a) := by
        intro a ha
        refine (hI_inner_eq a (Nf a)).trans ?_
        have ha_Icc := mem_Icc.1 (hS ha)
        have ha_pos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
        have hN_le : ((Nf a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ t + 1 ≤ 2 * (2 * Y) := by
          have h1 : (Nf a : ℝ) ≤ (2 : ℝ) ^ L / (a : ℝ) := by
            have hxa : (Nf a : ℝ) ≤ ((x / a : ℕ) : ℝ) := by exact_mod_cast hNfS a ha
            have hdiv : ((x / a : ℕ) : ℝ) ≤ (x : ℝ) / (a : ℝ) := Nat.cast_div_le
            have hxR : (x : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hx_le
            exact hxa.trans (hdiv.trans (div_le_div_of_nonneg_right hxR ha_pos.le))
          have h2 : (Nf a : ℝ) / (2 : ℝ) ^ t ≤ Y := by
            calc (Nf a : ℝ) / (2 : ℝ) ^ t ≤ ((2 : ℝ) ^ L / (a : ℝ)) / (2 : ℝ) ^ t :=
                  div_le_div_of_nonneg_right h1 (by positivity)
              _ = (2 : ℝ) ^ L / ((a : ℝ) * (2 : ℝ) ^ t) := by rw [div_div]
              _ ≤ (2 : ℝ) ^ L / ((A : ℝ) * (2 : ℝ) ^ t) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity)
                    (mul_le_mul_of_nonneg_right (by exact_mod_cast ha_Icc.1) (by positivity))
          have h1t : (1 : ℝ) / (2 : ℝ) ^ t ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_pow t 2 (by norm_num)) (by positivity)
          have hcast : ((Nf a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ t = (Nf a : ℝ) / (2 : ℝ) ^ t + 1 / (2 : ℝ) ^ t := by push_cast; ring
          rw [hcast]; linarith
        obtain ⟨h1, h2⟩ := typeI_inner ht_pos n a (Nf a + 1) ϑ
        have hθ : ϑ * a * 2 ^ t = ϑ * 2 ^ t * a := by ring
        unfold D8RowResidual6.fW
        split_ifs with hd0
        · calc _ ≤ (2 : ℝ) ^ t * (((Nf a + 1 : ℕ) : ℝ) / 2 ^ t + 1) := h1
            _ ≤ (2 : ℝ) ^ t * (2 * (2 * Y)) := mul_le_mul_of_nonneg_left hN_le (by positivity)
            _ = 2 * ((2 : ℝ) ^ t * (2 * Y)) := by ring
        · have hdpos : 0 < dn (ϑ * a * 2 ^ t) := by
            rw [hθ]; unfold dn; exact lt_of_le_of_ne (abs_nonneg _) (Ne.symm hd0)
          rcases le_total (2 * Y) (|ϑ * 2 ^ t * a - round (ϑ * 2 ^ t * a)|)⁻¹ with hm | hm
          · rw [min_eq_left hm]
            calc _ ≤ (2 : ℝ) ^ t * (((Nf a + 1 : ℕ) : ℝ) / 2 ^ t + 1) := h1
              _ ≤ (2 : ℝ) ^ t * (2 * (2 * Y)) := mul_le_mul_of_nonneg_left hN_le (by positivity)
              _ = 2 * ((2 : ℝ) ^ t * (2 * Y)) := by ring
          · rw [min_eq_right hm]
            refine (h2 hdpos).trans ?_
            rw [hθ]; unfold dn
            have hnn : 0 ≤ (|ϑ * 2 ^ t * a - round (ϑ * 2 ^ t * a)|)⁻¹ := inv_nonneg.2 (abs_nonneg _)
            have heq : (2 : ℝ) ^ t * (1 / (2 * |ϑ * 2 ^ t * a - round (ϑ * 2 ^ t * a)|)) =
                (1 / 2) * ((2 : ℝ) ^ t * (|ϑ * 2 ^ t * a - round (ϑ * 2 ^ t * a)|)⁻¹) := by field_simp
            rw [heq]; linarith [mul_nonneg (show (0 : ℝ) ≤ (2 : ℝ) ^ t by positivity) hnn]
      have hSsub : S ⊆ Icc 1 (2 * A) := fun a ha => by
        have := mem_Icc.1 (hS ha); exact mem_Icc.2 ⟨by omega, by omega⟩
      have hmin := regime1_min_sum hL200 ht2 (show 1 ≤ 2 * A by omega) h2A_le (by linarith : 1 ≤ 2 * Y) hd hnotM hR1
      have hKY : ((2 * A : ℕ) : ℝ) * (2 * Y) * (2 : ℝ) ^ t = 4 * (2 : ℝ) ^ L := by
        simp only [Y]; push_cast; field_simp; ring
      rw [hKY] at hmin
      have h1_div : (2 : ℝ) ^ L / (R : ℝ) ≤ (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) := by
        apply div_le_div_of_nonneg_right _ hR_pos.le
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ L by positivity]
      calc ∑ a ∈ S, ‖∑ b ∈ Icc 1 (Nf a), g (a * b)‖
          ≤ ∑ a ∈ S, 2 * ((2 : ℝ) ^ t * D8RowResidual6.fW (ϑ * 2 ^ t) (2 * Y) a) := sum_le_sum hper
        _ = 2 * ((2 : ℝ) ^ t * ∑ a ∈ S, D8RowResidual6.fW (ϑ * 2 ^ t) (2 * Y) a) := by rw [← mul_sum, ← mul_sum]
        _ ≤ 2 * ((2 : ℝ) ^ t * ∑ a ∈ Icc 1 (2 * A), D8RowResidual6.fW (ϑ * 2 ^ t) (2 * Y) a) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (sum_le_sum_of_subset_of_nonneg hSsub fun _ _ _ => D8RowResidual6.fW_nonneg (by positivity) _)
              (by positivity)) (by norm_num)
        _ ≤ 2 * (100 * (4 * (2 : ℝ) ^ L + (2 : ℝ) ^ L) * (L : ℝ) / (R : ℝ) +
              200 * (2 : ℝ) ^ ((0.91 : ℝ) * L) * (L : ℝ) * (R : ℝ)) :=
            mul_le_mul_of_nonneg_left hmin (by norm_num)
        _ ≤ 2 * (500 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) + 200 * ((2 : ℝ) ^ L / (R : ℝ))) := by
            have heq : 100 * (4 * (2 : ℝ) ^ L + (2 : ℝ) ^ L) * (L : ℝ) / (R : ℝ) =
                500 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) := by ring
            have h2' : 200 * (2 : ℝ) ^ ((0.91 : ℝ) * L) * (L : ℝ) * (R : ℝ) ≤ 200 * ((2 : ℝ) ^ L / (R : ℝ)) := by
              have := mul_le_mul_of_nonneg_left h2_091 (by norm_num : (0 : ℝ) ≤ 200)
              linarith
            rw [heq]; linarith
        _ ≤ 1500 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) := by
            have hX_nn : (0 : ℝ) ≤ (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) := by positivity
            have h1' : 200 * ((2 : ℝ) ^ L / (R : ℝ)) ≤ 200 * ((2 : ℝ) ^ L * (L : ℝ) / (R : ℝ)) :=
              mul_le_mul_of_nonneg_left h1_div (by norm_num)
            have heq1 : 500 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) = 500 * ((2 : ℝ) ^ L * (L : ℝ) / (R : ℝ)) := by ring
            have heq2 : 1500 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) = 1500 * ((2 : ℝ) ^ L * (L : ℝ) / (R : ℝ)) := by ring
            rw [heq1, heq2]; linarith
    have h1_term : ‖∑ b ∈ Icc 1 (Nf 1), g (1 * b)‖ ≤ 1500 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) := by
      have := hdyad_bound 1 le_rfl (by omega) {1} (by intro a ha; simp at ha; subst ha; simp)
        (by intro a ha; simp at ha; subst ha; exact hNf 1 (mem_Icc.2 ⟨le_rfl, hU1⟩))
      simpa using this
    have hdyad_all : ∑ μ ∈ Icc 1 uL, ∑ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), ‖∑ b ∈ Icc 1 (Nf a), g (a * b)‖ ≤
        (uL : ℝ) * (1500 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ)) := by
      calc _ ≤ ∑ _μ ∈ Icc 1 uL, (1500 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ)) := by
            apply sum_le_sum; intro μ hμ
            have hμ' := mem_Icc.1 hμ
            have h2A_le : 2 * 2 ^ (μ - 1) ≤ 2 * U := by
              have : 2 * 2 ^ (μ - 1) = 2 ^ μ := by rw [← pow_succ', show μ - 1 + 1 = μ by omega]
              have : 2 ^ μ ≤ U := Nat.pow_le_pow_right (by norm_num) hμ'.2
              omega
            exact hdyad_bound (2 ^ (μ - 1)) (Nat.one_le_pow _ _ (by norm_num)) h2A_le
              (Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)))
              (fun a ha => by have := mem_Ioc.1 ha; exact mem_Icc.2 ⟨by omega, by omega⟩)
              (fun a ha => hNf a (mem_Icc.2 ⟨by have := mem_Ioc.1 ha; omega, by
                have := mem_Ioc.1 ha
                have h2p : 2 * 2 ^ (μ - 1) = 2 ^ μ := by rw [← pow_succ', show μ - 1 + 1 = μ by omega]
                have h2u : 2 ^ μ ≤ U := Nat.pow_le_pow_right (by norm_num) hμ'.2
                omega⟩))
        _ = (uL : ℝ) * (1500 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ)) := by
            rw [sum_const, Nat.card_Icc, show uL + 1 - 1 = uL by omega, nsmul_eq_mul]
    have huL_le : (uL : ℝ) + 1 ≤ 2 * (L : ℝ) := by
      have : uL + 1 ≤ 2 * L := by omega
      exact_mod_cast this
    calc _ ≤ 1500 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) + (uL : ℝ) * (1500 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ)) :=
          add_le_add h1_term hdyad_all
      _ = ((uL : ℝ) + 1) * (1500 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ)) := by ring
      _ ≤ (2 * (L : ℝ)) * (1500 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ)) :=
          mul_le_mul_of_nonneg_right huL_le (by positivity)
      _ = 3000 * (2 : ℝ) ^ L * (L : ℝ) ^ 2 / (R : ℝ) := by ring
  -- Piece 2: Type I with `log b`
  have hP2 : ‖∑ a ∈ Icc 1 U, ((ArithmeticFunction.moebius a : ℝ) : ℂ) *
      ∑ b ∈ Icc 1 (x / a), (Real.log (b : ℝ) : ℂ) * g (a * b)‖ ≤ 6000 * Tgt := by
    have hex : ∀ a ∈ Icc 1 U, ∃ Na : ℕ, Na ≤ x / a ∧
        ∀ N ∈ Icc 1 (x / a), ‖∑ b ∈ Icc 1 N, g (a * b)‖ ≤ ‖∑ b ∈ Icc 1 Na, g (a * b)‖ := by
      intro a _
      by_cases h0 : x / a = 0
      · refine ⟨0, by omega, fun N hN => by simp only [mem_Icc] at hN; omega⟩
      · have hne : (Icc 1 (x / a)).Nonempty := ⟨1, mem_Icc.2 ⟨le_rfl, Nat.pos_of_ne_zero h0⟩⟩
        obtain ⟨Na, hNa_mem, hNa_max⟩ := Finset.exists_max_image (Icc 1 (x / a)) (fun N => ‖∑ b ∈ Icc 1 N, g (a * b)‖) hne
        exact ⟨Na, (mem_Icc.1 hNa_mem).2, hNa_max⟩
    classical
    let Nf : ℕ → ℕ := fun a => if h : a ∈ Icc 1 U then (hex a h).choose else 0
    have hNf_le : ∀ a ∈ Icc 1 U, Nf a ≤ x / a := fun a ha => by
      simp only [Nf, dif_pos ha]; exact (hex a ha).choose_spec.1
    have hNf_max : ∀ a ∈ Icc 1 U, ∀ N ∈ Icc 1 (x / a),
        ‖∑ b ∈ Icc 1 N, g (a * b)‖ ≤ ‖∑ b ∈ Icc 1 (Nf a), g (a * b)‖ := fun a ha => by
      simp only [Nf, dif_pos ha]; exact (hex a ha).choose_spec.2
    have hlog_le : ∀ a, Real.log ((max (x / a) 1 : ℕ) : ℝ) ≤ (L : ℝ) := by
      intro a
      have h1 : max (x / a) 1 ≤ 2 ^ L := max_le ((Nat.div_le_self x a).trans hx_le) (Nat.one_le_pow _ _ (by norm_num))
      calc Real.log ((max (x / a) 1 : ℕ) : ℝ) ≤ Real.log ((2 ^ L : ℕ) : ℝ) :=
            Real.log_le_log (by positivity) (by exact_mod_cast h1)
        _ = (L : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        _ ≤ (L : ℝ) * 1 := mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_lt_d9 |>.trans (by norm_num)) hL_pos.le
        _ = (L : ℝ) := mul_one _
    have hsum1 : ‖∑ a ∈ Icc 1 U, ((ArithmeticFunction.moebius a : ℝ) : ℂ) *
        ∑ b ∈ Icc 1 (x / a), (Real.log (b : ℝ) : ℂ) * g (a * b)‖ ≤
        2 * (L : ℝ) * ∑ a ∈ Icc 1 U, ‖∑ b ∈ Icc 1 (Nf a), g (a * b)‖ := by
      rw [mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
      rw [norm_mul, Complex.norm_real]
      have hμ : |(ArithmeticFunction.moebius a : ℝ)| ≤ 1 := abs_moebius_le_one a
      have hab := abel_log_sum_le (x / a) (fun b => g (a * b)) (‖∑ b ∈ Icc 1 (Nf a), g (a * b)‖)
        (norm_nonneg _) (hNf_max a ha)
      have hab' : ‖∑ b ∈ Icc 1 (x / a), (Real.log (b : ℝ) : ℂ) * g (a * b)‖ ≤
          2 * (L : ℝ) * ‖∑ b ∈ Icc 1 (Nf a), g (a * b)‖ :=
        hab.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlog_le a) (by norm_num)) (norm_nonneg _))
      exact (mul_le_of_le_one_left (norm_nonneg _) hμ).trans hab'
    have hL35 : (L : ℝ) ^ 3 ≤ (L : ℝ) ^ 5 := pow_le_pow_right₀ hL1' (by norm_num)
    calc _ ≤ 2 * (L : ℝ) * (3000 * (2 : ℝ) ^ L * (L : ℝ) ^ 2 / (R : ℝ)) :=
          hsum1.trans (mul_le_mul_of_nonneg_left (hTypeI_core Nf hNf_le) (by positivity))
      _ = 6000 * ((2 : ℝ) ^ L / (R : ℝ)) * (L : ℝ) ^ 3 := by ring
      _ ≤ 6000 * ((2 : ℝ) ^ L / Real.sqrt (R : ℝ)) * (L : ℝ) ^ 5 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdivR_le_sqrt (by norm_num)) hL35 (by positivity) (by positivity)
      _ = 6000 * Tgt := by simp only [Tgt]; ring
  -- Piece 3: Type I with weight `1`
  have hP3 : ‖∑ a ∈ Icc 1 U, (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), g (a * b)‖ ≤ 3000 * Tgt := by
    have hsum1 : ‖∑ a ∈ Icc 1 U, (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), g (a * b)‖ ≤
        (L : ℝ) * ∑ a ∈ Icc 1 U, ‖∑ b ∈ Icc 1 (x / a), g (a * b)‖ := by
      rw [mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
      rw [norm_mul, Complex.norm_real]
      have ha_le : a ≤ 2 ^ L := (mem_Icc.1 ha).2.trans (hUx.trans hx_le)
      exact mul_le_mul_of_nonneg_right (abs_cGF_le_L ha_le) (norm_nonneg _)
    have hL35 : (L : ℝ) ^ 3 ≤ (L : ℝ) ^ 5 := pow_le_pow_right₀ hL1' (by norm_num)
    calc _ ≤ (L : ℝ) * (3000 * (2 : ℝ) ^ L * (L : ℝ) ^ 2 / (R : ℝ)) :=
          hsum1.trans (mul_le_mul_of_nonneg_left (hTypeI_core (fun a => x / a) (fun _ _ => le_rfl)) hL_pos.le)
      _ = 3000 * ((2 : ℝ) ^ L / (R : ℝ)) * (L : ℝ) ^ 3 := by ring
      _ ≤ 3000 * ((2 : ℝ) ^ L / Real.sqrt (R : ℝ)) * (L : ℝ) ^ 5 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdivR_le_sqrt (by norm_num)) hL35 (by positivity) (by positivity)
      _ = 3000 * Tgt := by simp only [Tgt]; ring
  -- Unified Type II box helper for ordered `μ ≤ ν` with `μ + ν ≤ L + 1`, `B ≤ 2^L / R`, `A * B ≥ 2^L / R^2`
  have hTypeII_box_ordered : ∀ (μ ν : ℕ) (α β : ℕ → ℂ),
      1 ≤ μ → μ ≤ ν → ν ≤ L → μ + ν ≤ L + 1 →
      ((2 ^ (ν - 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ L / (R : ℝ) →
      (2 : ℝ) ^ L / (R : ℝ) ^ 2 ≤ ((2 ^ (μ - 1) : ℕ) : ℝ) * ((2 ^ (ν - 1) : ℕ) : ℝ) →
      (∑ m ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), ‖α m‖ ^ 2) *
        (∑ k ∈ Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1)), ‖β k‖ ^ 2) ≤
        2 * ((2 ^ (μ - 1) : ℕ) : ℝ) * ((2 ^ (ν - 1) : ℕ) : ℝ) * (L : ℝ) ^ 4 →
      ‖∑ m ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), α m *
        ∑ k ∈ (Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1))).filter (fun k => m * k ≤ x), β k * g (m * k)‖ ≤
        100 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ) := by
    intro μ ν α β hμ1 hμν hνL hsum_le hB_le_divR hAB_ge hA2B2
    set A := 2 ^ (μ - 1)
    set B := 2 ^ (ν - 1)
    have hA1 : 1 ≤ A := Nat.one_le_pow _ _ (by norm_num)
    have hAB_le : (A : ℝ) * (B : ℝ) ≤ (2 : ℝ) ^ L := by
      have : A * B = 2 ^ (μ + ν - 2) := by simp only [A, B, ← pow_add]; congr 1; omega
      have h1 : A * B ≤ 2 ^ L := by rw [this]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast h1
    have hA_le : (A : ℝ) ≤ (2 : ℝ) ^ ((0.51 : ℝ) * L) := by
      have h2 : μ - 1 ≤ L / 2 := by omega
      have h3 : (A : ℝ) ≤ (2 : ℝ) ^ (L / 2) := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) h2
      refine h3.trans ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : ((L / 2 : ℕ) : ℝ) ≤ (L : ℝ) / 2 := by
          have h2 : (2 * (L / 2) : ℕ) ≤ L := by omega
          have h2R : (2 : ℝ) * ((L / 2 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast h2
          linarith
        linarith)
    have hB_ge_2t : (2 : ℝ) ^ t ≤ (B : ℝ) := by
      have hB2_ge : (2 : ℝ) ^ L / (R : ℝ) ^ 2 ≤ (B : ℝ) ^ 2 := by
        have hAB_B2 : (A : ℝ) * (B : ℝ) ≤ (B : ℝ) ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)) (by positivity)
        exact hAB_ge.trans hAB_B2
      have h2t2 : ((2 : ℝ) ^ t) ^ 2 ≤ (2 : ℝ) ^ L / (R : ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have h2t_le : (2 : ℝ) ^ t ≤ (2 : ℝ) ^ ((0.35 : ℝ) * L) := by
          rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ht2
        calc ((2 : ℝ) ^ t) ^ 2 * (R : ℝ) ^ 2
            ≤ ((2 : ℝ) ^ ((0.35 : ℝ) * L)) ^ 2 * ((2 : ℝ) ^ ((0.002 : ℝ) * L)) ^ 2 := by gcongr
          _ = (2 : ℝ) ^ ((0.704 : ℝ) * L) := by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_natCast ((2 : ℝ) ^ _),
                  ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
              push_cast; rw [show (0.35 : ℝ) * L * 2 + (0.002 : ℝ) * L * 2 = (0.704 : ℝ) * L by ring]
          _ ≤ (2 : ℝ) ^ (L : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = (2 : ℝ) ^ L := Real.rpow_natCast 2 L
      have hsq : ((2 : ℝ) ^ t) ^ 2 ≤ (B : ℝ) ^ 2 := h2t2.trans hB2_ge
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ t by positivity, show (0 : ℝ) ≤ (B : ℝ) by positivity]
    have hY_eq : max ((B : ℝ) / (2 : ℝ) ^ t) 1 = (B : ℝ) / (2 : ℝ) ^ t :=
      max_eq_left ((one_le_div (by positivity)).2 hB_ge_2t)
    have hbox := regime1_typeII_box (A := A) (B := B) (x := x) (n := n) ht_pos ϑ α β
    dsimp only at hbox
    rw [hY_eq] at hbox
    have hmin := regime1_min_sum hL200 ht2 hA1 hA_le ((one_le_div (by positivity)).2 hB_ge_2t) hd hnotM hR1
    have hKY : (A : ℝ) * ((B : ℝ) / (2 : ℝ) ^ t) * (2 : ℝ) ^ t = (A : ℝ) * (B : ℝ) := by field_simp
    rw [hKY] at hmin
    have hmin_le : (2 : ℝ) ^ t * ∑ h ∈ Icc 1 A, D8RowResidual6.fW (ϑ * 2 ^ t) ((B : ℝ) / (2 : ℝ) ^ t) h ≤
        400 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) := by
      have h1 : 100 * ((A : ℝ) * (B : ℝ) + (2 : ℝ) ^ L) * (L : ℝ) / (R : ℝ) ≤
          200 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) := by
        apply div_le_div_of_nonneg_right _ hR_pos.le
        nlinarith [hAB_le, hL_pos]
      have h2 : (2 : ℝ) ^ L / (R : ℝ) ≤ (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) := by
        apply div_le_div_of_nonneg_right _ hR_pos.le
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ L by positivity]
      have h3 : 200 * (2 : ℝ) ^ ((0.91 : ℝ) * L) * (L : ℝ) * (R : ℝ) ≤ 200 * ((2 : ℝ) ^ L / (R : ℝ)) := by
        have := mul_le_mul_of_nonneg_left h2_091 (by norm_num : (0 : ℝ) ≤ 200)
        linarith
      have h2' : 200 * ((2 : ℝ) ^ L / (R : ℝ)) ≤ 200 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) := by
        have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 200)
        have heq : 200 * ((2 : ℝ) ^ L * (L : ℝ) / (R : ℝ)) = 200 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) := by ring
        linarith
      have heq4 : 200 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) + 200 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) =
          400 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) := by ring
      linarith [hmin, h1, h3, h2', heq4]
    have hB_le' : (B : ℝ) ≤ (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) :=
      hB_le_divR.trans (div_le_div_of_nonneg_right (by nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ L by positivity]) hR_pos.le)
    have hbr : (B : ℝ) + 4 * (2 : ℝ) ^ t * ∑ h ∈ Icc 1 A, D8RowResidual6.fW (ϑ * 2 ^ t) ((B : ℝ) / (2 : ℝ) ^ t) h ≤
        2000 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) := by
      have h4 : 4 * (2 : ℝ) ^ t * ∑ h ∈ Icc 1 A, D8RowResidual6.fW (ϑ * 2 ^ t) ((B : ℝ) / (2 : ℝ) ^ t) h ≤
          1600 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) := by
        have := mul_le_mul_of_nonneg_left hmin_le (by norm_num : (0 : ℝ) ≤ 4)
        have heq : 4 * (400 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ)) = 1600 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) := by ring
        linarith
      have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) := by positivity
      have heq1 : 1600 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) = 1600 * ((2 : ℝ) ^ L * (L : ℝ) / (R : ℝ)) := by ring
      have heq2 : 2000 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ) = 2000 * ((2 : ℝ) ^ L * (L : ℝ) / (R : ℝ)) := by ring
      rw [heq2]; linarith [hB_le', h4, heq1]
    have hprod_le : (∑ k ∈ Ioc B (2 * B), ‖β k‖ ^ 2) * (∑ m ∈ Ioc A (2 * A), ‖α m‖ ^ 2) ≤
        2 * (2 : ℝ) ^ L * (L : ℝ) ^ 4 := by
      rw [mul_comm]
      exact hA2B2.trans (by
        calc 2 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 4 = 2 * ((A : ℝ) * (B : ℝ)) * (L : ℝ) ^ 4 := by ring
          _ ≤ 2 * (2 : ℝ) ^ L * (L : ℝ) ^ 4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAB_le (by norm_num)) (by positivity))
    have hsq_bound : ‖∑ m ∈ Ioc A (2 * A), α m *
        ∑ k ∈ (Ioc B (2 * B)).filter (fun k => m * k ≤ x), β k * g (m * k)‖ ^ 2 ≤
        (100 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ)) ^ 2 := by
      have hL56 : (L : ℝ) ^ 5 ≤ (L : ℝ) ^ 6 := pow_le_pow_right₀ hL1' (by norm_num)
      calc _ ≤ (2 * (2 : ℝ) ^ L * (L : ℝ) ^ 4) * (2000 * (2 : ℝ) ^ L * (L : ℝ) / (R : ℝ)) :=
            hbox.trans (mul_le_mul hprod_le hbr (add_nonneg (Nat.cast_nonneg B) (mul_nonneg (by positivity) (sum_nonneg fun _ _ => D8RowResidual6.fW_nonneg (by positivity) _))) (by positivity))
        _ = 4000 * ((2 : ℝ) ^ L) ^ 2 * (L : ℝ) ^ 5 / (R : ℝ) := by ring
        _ ≤ 10000 * ((2 : ℝ) ^ L) ^ 2 * (L : ℝ) ^ 6 / (R : ℝ) := by
            apply div_le_div_of_nonneg_right _ hR_pos.le
            have h1 := mul_le_mul_of_nonneg_left hL56 (show (0 : ℝ) ≤ 4000 * ((2 : ℝ) ^ L) ^ 2 by positivity)
            nlinarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ L) ^ 2 * (L : ℝ) ^ 6 by positivity]
        _ = (100 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ)) ^ 2 := by
            rw [div_pow, Real.sq_sqrt hR_pos.le]; ring
    nlinarith [norm_nonneg (∑ m ∈ Ioc A (2 * A), α m * ∑ k ∈ (Ioc B (2 * B)).filter (fun k => m * k ≤ x), β k * g (m * k)),
               show (0 : ℝ) ≤ 100 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ) by positivity]
  -- Piece 4: `∑_{a ∈ Ioc U (U^2)} cGF a * ∑_{b ∈ Icc 1 (x/a)} g(ab)`
  have hP4 : ‖∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), g (a * b)‖ ≤ 102 * Tgt := by
    -- Split `b = 1` vs `b ∈ Ioc 1 (2^L)` and dyadic partition
    have hrewrite : ∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), g (a * b) =
        (∑ a ∈ Ioc U (U ^ 2), if a ≤ x then (cGF a : ℂ) * g a else 0) +
        ∑ μ ∈ Icc (uL + 1) (2 * uL), ∑ ν ∈ Icc 1 L,
          ∑ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), (cGF a : ℂ) *
            ∑ b ∈ (Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1))).filter (fun b => a * b ≤ x), (1 : ℂ) * g (a * b) := by
      have hper_a : ∀ a ∈ Ioc U (U ^ 2),
          (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), g (a * b) =
            (if a ≤ x then (cGF a : ℂ) * g a else 0) +
            (cGF a : ℂ) * ∑ b ∈ (Ioc (2 ^ 0) (2 ^ L)).filter (fun b => a * b ≤ x), (1 : ℂ) * g (a * b) := by
        intro a ha
        have ha1 : 1 ≤ a := by have := (mem_Ioc.1 ha).1; omega
        by_cases hax : a ≤ x
        · rw [if_pos hax]
          have h1le : 1 ≤ x / a := (Nat.le_div_iff_mul_le ha1).2 (by omega)
          have hIcc : Icc 1 (x / a) = insert 1 (Ioc 1 (x / a)) := by
            ext b; simp only [mem_Icc, mem_insert, mem_Ioc]; omega
          have hnot : (1 : ℕ) ∉ Ioc 1 (x / a) := by simp
          rw [hIcc, sum_insert hnot, mul_one, mul_add]
          refine congrArg (_ + ·) (congrArg ((cGF a : ℂ) * ·) ?_)
          have hset : Ioc 1 (x / a) = (Ioc (2 ^ 0) (2 ^ L)).filter (fun b => a * b ≤ x) := by
            ext b; simp only [mem_Ioc, mem_filter, pow_zero]
            constructor
            · intro ⟨h1, h2⟩
              have hab : a * b ≤ x := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le ha1).1 h2
              exact ⟨⟨h1, le_trans (Nat.le_mul_of_pos_left b ha1) (hab.trans hx_le)⟩, hab⟩
            · intro ⟨⟨h1, _⟩, hab⟩
              exact ⟨h1, (Nat.le_div_iff_mul_le ha1).2 (by rw [mul_comm]; exact hab)⟩
          rw [hset]; apply sum_congr rfl; intro b _; ring
        · rw [if_neg hax, zero_add]
          have hdiv : x / a = 0 := Nat.div_eq_of_lt (by omega)
          have hemp : (Ioc (2 ^ 0) (2 ^ L)).filter (fun b => a * b ≤ x) = ∅ := by
            rw [filter_eq_empty_iff]; intro b hb; have : 1 ≤ b := by have := (mem_Ioc.1 hb).1; omega
            have : a ≤ a * b := Nat.le_mul_of_pos_right a this; omega
          rw [hdiv, hemp]; simp
      rw [sum_congr rfl hper_a, sum_add_distrib]
      refine congrArg (_ + ·) ?_
      have hU2_eq : U ^ 2 = 2 ^ (2 * uL) := by simp only [U, ← pow_mul, mul_comm]
      rw [hU2_eq, sum_Ioc_dyadic uL (2 * uL) (by omega)]
      apply sum_congr rfl; intro μ _
      have hdyad_b : ∀ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)),
          (cGF a : ℂ) * ∑ b ∈ (Ioc (2 ^ 0) (2 ^ L)).filter (fun b => a * b ≤ x), (1 : ℂ) * g (a * b) =
            ∑ ν ∈ Icc 1 L, (cGF a : ℂ) *
              ∑ b ∈ (Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1))).filter (fun b => a * b ≤ x), (1 : ℂ) * g (a * b) := by
        intro a _
        rw [← Finset.mul_sum (s := Icc 1 L)]
        refine congrArg ((cGF a : ℂ) * ·) ?_
        simp_rw [sum_filter]
        exact sum_Ioc_dyadic 0 L (Nat.zero_le L) (fun b => if a * b ≤ x then (1 : ℂ) * g (a * b) else 0)
      rw [sum_congr rfl hdyad_b, sum_comm]
    rw [hrewrite]
    have hb1_le : ‖∑ a ∈ Ioc U (U ^ 2), if a ≤ x then (cGF a : ℂ) * g a else 0‖ ≤ Tgt := by
      have h1 : ‖∑ a ∈ Ioc U (U ^ 2), if a ≤ x then (cGF a : ℂ) * g a else 0‖ ≤ ((U ^ 2 : ℕ) : ℝ) * (L : ℝ) := by
        calc _ ≤ ∑ a ∈ Ioc U (U ^ 2), ‖if a ≤ x then (cGF a : ℂ) * g a else 0‖ := norm_sum_le _ _
          _ ≤ ∑ _a ∈ Ioc U (U ^ 2), (L : ℝ) := sum_le_sum fun a _ => by
              split_ifs with hax
              · rw [norm_mul, Complex.norm_real]
                exact (mul_le_of_le_one_right (abs_nonneg _) (hg1 a)).trans (abs_cGF_le_L (hax.trans hx_le))
              · simp
          _ = ((Ioc U (U ^ 2)).card : ℝ) * (L : ℝ) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ ((U ^ 2 : ℕ) : ℝ) * (L : ℝ) := mul_le_mul_of_nonneg_right (by rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le (U ^ 2) U) hL_pos.le
      have hL5 : (L : ℝ) ≤ (L : ℝ) ^ 5 := by
        calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (L : ℝ) ^ 5 := pow_le_pow_right₀ hL1' (by norm_num)
      exact h1.trans (by
        calc ((U ^ 2 : ℕ) : ℝ) * (L : ℝ) ≤ ((2 : ℝ) ^ L / Real.sqrt (R : ℝ)) * (L : ℝ) ^ 5 :=
              mul_le_mul (hU2_le_divR.trans hdivR_le_sqrt) hL5 hL_pos.le (by positivity)
          _ = Tgt := by simp only [Tgt]; ring)
    have hbox : ∀ μ ∈ Icc (uL + 1) (2 * uL), ∀ ν ∈ Icc 1 L,
        ‖∑ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), (cGF a : ℂ) *
          ∑ b ∈ (Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1))).filter (fun b => a * b ≤ x), (1 : ℂ) * g (a * b)‖ ≤
          100 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ) := by
      intro μ hμ ν hν
      simp only [mem_Icc] at hμ hν
      set A := 2 ^ (μ - 1)
      set B := 2 ^ (ν - 1)
      by_cases hhi : L + 2 ≤ μ + ν
      · have hemp : ∀ a ∈ Ioc A (2 * A), (Ioc B (2 * B)).filter (fun b => a * b ≤ x) = ∅ := by
          intro a ha; rw [filter_eq_empty_iff]; intro b hb
          have h1 : A < a := (mem_Ioc.1 ha).1
          have h2 : B < b := (mem_Ioc.1 hb).1
          have hAB : 2 ^ L ≤ A * B := by simp only [A, B, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
          have : A * B < a * b := Nat.mul_lt_mul'' h1 h2
          omega
        have hz : ∑ a ∈ Ioc A (2 * A), (cGF a : ℂ) * ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), (1 : ℂ) * g (a * b) = 0 := by
          apply sum_eq_zero; intro a ha; rw [hemp a ha]; simp
        rw [hz, norm_zero]; positivity
      · push Not at hhi
        by_cases hdrop : (A : ℝ) * (B : ℝ) < (2 : ℝ) ^ L / (R : ℝ) ^ 2
        · -- Trivial bound for small box `A * B < 2^L / R^2`
          have h1 : ‖∑ a ∈ Ioc A (2 * A), (cGF a : ℂ) * ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), (1 : ℂ) * g (a * b)‖ ≤
              (A : ℝ) * (B : ℝ) * (L : ℝ) := by
            have ha_le : ∀ a ∈ Ioc A (2 * A), a ≤ 2 ^ L := fun a ha => by
              have h2A : 2 * A = 2 ^ μ := by simp only [A]; rw [← pow_succ', show μ - 1 + 1 = μ by omega]
              have h1 := (mem_Ioc.1 ha).2
              exact h1.trans (h2A ▸ Nat.pow_le_pow_right (by norm_num) (by omega))
            calc _ ≤ ∑ a ∈ Ioc A (2 * A), ‖(cGF a : ℂ)‖ * ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), ‖(1 : ℂ) * g (a * b)‖ := by
                  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
                  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
              _ ≤ ∑ a ∈ Ioc A (2 * A), (L : ℝ) * (B : ℝ) := sum_le_sum fun a ha => by
                  have hc : ‖(cGF a : ℂ)‖ ≤ (L : ℝ) := by rw [Complex.norm_real]; exact abs_cGF_le_L (ha_le a ha)
                  have hb : ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), ‖(1 : ℂ) * g (a * b)‖ ≤ (B : ℝ) := by
                    calc _ ≤ ∑ _b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), (1 : ℝ) :=
                          sum_le_sum fun b _ => by rw [one_mul]; exact hg1 (a * b)
                      _ ≤ ((Ioc B (2 * B)).card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast card_le_card (filter_subset _ _)
                      _ = (B : ℝ) := by rw [Nat.card_Ioc, show 2 * B - B = B by omega]
                  exact mul_le_mul hc hb (sum_nonneg fun _ _ => norm_nonneg _) hL_pos.le
              _ = (A : ℝ) * (B : ℝ) * (L : ℝ) := by rw [sum_const, Nat.card_Ioc, show 2 * A - A = A by omega, nsmul_eq_mul]; ring
          have hR_sq : (2 : ℝ) ^ L / (R : ℝ) ^ 2 ≤ (2 : ℝ) ^ L / Real.sqrt (R : ℝ) := by
            refine (div_le_div_of_nonneg_left (by positivity) hR_pos ?_).trans hdivR_le_sqrt
            have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
            nlinarith
          have hL13 : (L : ℝ) ≤ 100 * (L : ℝ) ^ 3 := by
            have : (L : ℝ) ≤ (L : ℝ) ^ 3 := by calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
                                                  _ ≤ (L : ℝ) ^ 3 := pow_le_pow_right₀ hL1' (by norm_num)
            nlinarith
          exact h1.trans (by
            calc (A : ℝ) * (B : ℝ) * (L : ℝ) ≤ ((2 : ℝ) ^ L / Real.sqrt (R : ℝ)) * (100 * (L : ℝ) ^ 3) :=
                  mul_le_mul (hdrop.le.trans hR_sq) hL13 hL_pos.le (by positivity)
              _ = 100 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ) := by ring)
        · push Not at hdrop
          -- Both `A` and `B` are `≤ 2^L / R` since `A ≤ U^2 ≤ 2^L / R` and `B ≤ 2^L / A ≤ 2^L / U ≤ 2^L / R`!
          have hA_divR : (A : ℝ) ≤ (2 : ℝ) ^ L / (R : ℝ) := by
            have hA_U2 : A ≤ U ^ 2 := by
              have : U ^ 2 = 2 ^ (2 * uL) := by simp only [U, ← pow_mul, mul_comm]
              rw [this]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
            exact (by exact_mod_cast hA_U2 : (A : ℝ) ≤ ((U ^ 2 : ℕ) : ℝ)).trans hU2_le_divR
          have hB_divR : (B : ℝ) ≤ (2 : ℝ) ^ L / (R : ℝ) := by
            have hB_le : B ≤ 2 ^ (L - uL) := Nat.pow_le_pow_right (by norm_num) (by omega)
            have h1 : (B : ℝ) ≤ (2 : ℝ) ^ ((0.70 : ℝ) * L) := by
              refine (by exact_mod_cast hB_le : (B : ℝ) ≤ (2 : ℝ) ^ (L - uL)).trans ?_
              rw [← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
                have h2 : (L - uL : ℕ) ≤ 2 * L / 3 + 2 := by omega
                have h3 : (3 * (L - uL) : ℕ) ≤ 2 * L + 6 := by omega
                have h4 : (3 : ℝ) * ((L - uL : ℕ) : ℝ) ≤ 2 * (L : ℝ) + 6 := by exact_mod_cast h3
                have hL200' : (200 : ℝ) ≤ L := by exact_mod_cast hL200
                linarith)
            rw [le_div_iff₀ hR_pos]
            calc (B : ℝ) * (R : ℝ) ≤ (2 : ℝ) ^ ((0.70 : ℝ) * L) * (2 : ℝ) ^ ((0.002 : ℝ) * L) :=
                  mul_le_mul h1 hR_le_pow hR_pos.le (by positivity)
              _ = (2 : ℝ) ^ ((0.702 : ℝ) * L) := by rw [← Real.rpow_add (by norm_num), show (0.70 : ℝ) * L + (0.002 : ℝ) * L = (0.702 : ℝ) * L by ring]
              _ ≤ (2 : ℝ) ^ (L : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = (2 : ℝ) ^ L := Real.rpow_natCast 2 L
          have hc2 : ∑ a ∈ Ioc A (2 * A), ‖(cGF a : ℂ)‖ ^ 2 ≤ (A : ℝ) * (L : ℝ) ^ 2 := by
            calc _ ≤ ∑ _a ∈ Ioc A (2 * A), (L : ℝ) ^ 2 := sum_le_sum fun a ha => by
                  rw [Complex.norm_real]
                  have ha_le : a ≤ 2 ^ L := by
                    have h2A : 2 * A = 2 ^ μ := by simp only [A]; rw [← pow_succ', show μ - 1 + 1 = μ by omega]
                    exact (mem_Ioc.1 ha).2.trans (h2A ▸ Nat.pow_le_pow_right (by norm_num) (by omega))
                  exact pow_le_pow_left₀ (abs_nonneg _) (abs_cGF_le_L ha_le) 2
              _ = (A : ℝ) * (L : ℝ) ^ 2 := by rw [sum_const, Nat.card_Ioc, show 2 * A - A = A by omega, nsmul_eq_mul]
          have h12 : ∑ _b ∈ Ioc B (2 * B), ‖(1 : ℂ)‖ ^ 2 = (B : ℝ) := by
            simp [Nat.card_Ioc, show 2 * B - B = B by omega]
          have hL24 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 4 := pow_le_pow_right₀ hL1' (by norm_num)
          by_cases hord : μ ≤ ν
          · have hA2B2 : (∑ a ∈ Ioc A (2 * A), ‖(cGF a : ℂ)‖ ^ 2) * (∑ _b ∈ Ioc B (2 * B), ‖(1 : ℂ)‖ ^ 2) ≤
                2 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 4 := by
              rw [h12]
              calc (∑ a ∈ Ioc A (2 * A), ‖(cGF a : ℂ)‖ ^ 2) * (B : ℝ)
                  ≤ ((A : ℝ) * (L : ℝ) ^ 2) * (B : ℝ) := mul_le_mul_of_nonneg_right hc2 (by positivity)
                _ ≤ ((A : ℝ) * (L : ℝ) ^ 4) * (B : ℝ) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL24 (by positivity)) (by positivity)
                _ ≤ 2 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 4 := by linarith [show (0 : ℝ) ≤ (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 4 by positivity]
            exact hTypeII_box_ordered μ ν (fun a => (cGF a : ℂ)) (fun _ => (1 : ℂ))
              (by omega) hord hν.2 (by omega) hB_divR hdrop hA2B2
          · rw [bilinear_swap A B x (fun a => (cGF a : ℂ)) (fun _ => (1 : ℂ)) g]
            have hA2B2 : (∑ _b ∈ Ioc B (2 * B), ‖(1 : ℂ)‖ ^ 2) * (∑ a ∈ Ioc A (2 * A), ‖(cGF a : ℂ)‖ ^ 2) ≤
                2 * (B : ℝ) * (A : ℝ) * (L : ℝ) ^ 4 := by
              rw [h12]
              calc (B : ℝ) * ∑ a ∈ Ioc A (2 * A), ‖(cGF a : ℂ)‖ ^ 2
                  ≤ (B : ℝ) * ((A : ℝ) * (L : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hc2 (by positivity)
                _ ≤ (B : ℝ) * ((A : ℝ) * (L : ℝ) ^ 4) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL24 (by positivity)) (by positivity)
                _ ≤ 2 * (B : ℝ) * (A : ℝ) * (L : ℝ) ^ 4 := by linarith [show (0 : ℝ) ≤ (B : ℝ) * (A : ℝ) * (L : ℝ) ^ 4 by positivity]
            exact hTypeII_box_ordered ν μ (fun _ => (1 : ℂ)) (fun a => (cGF a : ℂ))
              hν.1 (by omega) (by omega) (by omega) hA_divR (by linarith) hA2B2
    have hsum_box : ‖∑ μ ∈ Icc (uL + 1) (2 * uL), ∑ ν ∈ Icc 1 L,
        ∑ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), (cGF a : ℂ) *
          ∑ b ∈ (Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1))).filter (fun b => a * b ≤ x), (1 : ℂ) * g (a * b)‖ ≤ 100 * Tgt := by
      have hc1 : ((Icc (uL + 1) (2 * uL)).card : ℝ) ≤ (L : ℝ) := by
        rw [Nat.card_Icc]; exact_mod_cast (show 2 * uL + 1 - (uL + 1) ≤ L by omega)
      have hc2 : ((Icc 1 L).card : ℝ) = (L : ℝ) := by
        rw [Nat.card_Icc]; exact_mod_cast (show L + 1 - 1 = L by omega)
      calc _ ≤ ∑ μ ∈ Icc (uL + 1) (2 * uL), ∑ ν ∈ Icc 1 L, (100 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ)) :=
            (norm_sum_le _ _).trans (sum_le_sum fun μ hμ => (norm_sum_le _ _).trans (sum_le_sum fun ν hν => hbox μ hμ ν hν))
        _ = ((Icc (uL + 1) (2 * uL)).card : ℝ) * ((Icc 1 L).card : ℝ) * (100 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ)) := by
            simp_rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ (L : ℝ) * (L : ℝ) * (100 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ)) := by
            rw [hc2]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 (by positivity)) (by positivity)
        _ = 100 * Tgt := by simp only [Tgt]; ring
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ Tgt + 100 * Tgt := add_le_add hb1_le hsum_box
      _ ≤ 102 * Tgt := by linarith [show (0 : ℝ) ≤ Tgt by positivity]
  -- Piece 5: `∑_{a ∈ Ioc U x} apr a * ∑_{b ∈ Ioc U x, ab ≤ x} Λ b * g(ab)`
  have hP5 : ‖∑ a ∈ Ioc U x, (apr a : ℂ) * ∑ b ∈ (Ioc U x).filter (fun b => a * b ≤ x), (Λ b : ℂ) * g (a * b)‖ ≤ 100 * Tgt := by
    have hrewrite : ∑ a ∈ Ioc U x, (apr a : ℂ) * ∑ b ∈ (Ioc U x).filter (fun b => a * b ≤ x), (Λ b : ℂ) * g (a * b) =
        ∑ μ ∈ Icc (uL + 1) L, ∑ ν ∈ Icc (uL + 1) L,
          ∑ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), (apr a : ℂ) *
            ∑ b ∈ (Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1))).filter (fun b => a * b ≤ x), (Λ b : ℂ) * g (a * b) := by
      have h1 : ∑ a ∈ Ioc U x, (apr a : ℂ) * ∑ b ∈ (Ioc U x).filter (fun b => a * b ≤ x), (Λ b : ℂ) * g (a * b) =
          ∑ a ∈ Ioc (2 ^ uL) (2 ^ L), (apr a : ℂ) * ∑ b ∈ (Ioc (2 ^ uL) (2 ^ L)).filter (fun b => a * b ≤ x), (Λ b : ℂ) * g (a * b) := by
        rw [← sum_subset (Ioc_subset_Ioc_right hx_le)]
        · apply sum_congr rfl; intro a ha
          refine congrArg ((apr a : ℂ) * ·) (sum_congr ?_ (fun _ _ => rfl))
          ext b; simp only [mem_filter, mem_Ioc]
          have ha1 : 1 ≤ a := by have := (mem_Ioc.1 ha).1; omega
          constructor
          · rintro ⟨⟨hb1, hb2⟩, hmul⟩; exact ⟨⟨hb1, hb2.trans hx_le⟩, hmul⟩
          · rintro ⟨⟨hb1, _⟩, hmul⟩; exact ⟨⟨hb1, by nlinarith⟩, hmul⟩
        · intro a ha hnot; simp only [mem_Ioc] at ha hnot
          have hax : x < a := by omega
          have hemp : (Ioc (2 ^ uL) (2 ^ L)).filter (fun b => a * b ≤ x) = ∅ := by
            rw [filter_eq_empty_iff]; intro b hb; have : 1 ≤ b := by have := (mem_Ioc.1 hb).1; omega
            nlinarith
          rw [hemp]; simp
      rw [h1, sum_Ioc_dyadic uL L (by omega)]
      apply sum_congr rfl; intro μ _
      have hdyad_b : ∀ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)),
          (apr a : ℂ) * ∑ b ∈ (Ioc (2 ^ uL) (2 ^ L)).filter (fun b => a * b ≤ x), (Λ b : ℂ) * g (a * b) =
            ∑ ν ∈ Icc (uL + 1) L, (apr a : ℂ) *
              ∑ b ∈ (Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1))).filter (fun b => a * b ≤ x), (Λ b : ℂ) * g (a * b) := by
        intro a _
        rw [← mul_sum]
        refine congrArg ((apr a : ℂ) * ·) ?_
        simp_rw [sum_filter]
        exact sum_Ioc_dyadic uL L (by omega) (fun b => if a * b ≤ x then (Λ b : ℂ) * g (a * b) else 0)
      rw [sum_congr rfl hdyad_b, sum_comm]
    rw [hrewrite]
    have hbox : ∀ μ ∈ Icc (uL + 1) L, ∀ ν ∈ Icc (uL + 1) L,
        ‖∑ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), (apr a : ℂ) *
          ∑ b ∈ (Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1))).filter (fun b => a * b ≤ x), (Λ b : ℂ) * g (a * b)‖ ≤
          100 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ) := by
      intro μ hμ ν hν
      simp only [mem_Icc] at hμ hν
      set A := 2 ^ (μ - 1)
      set B := 2 ^ (ν - 1)
      by_cases hhi : L + 2 ≤ μ + ν
      · have hemp : ∀ a ∈ Ioc A (2 * A), (Ioc B (2 * B)).filter (fun b => a * b ≤ x) = ∅ := by
          intro a ha; rw [filter_eq_empty_iff]; intro b hb
          have h1 : A < a := (mem_Ioc.1 ha).1
          have h2 : B < b := (mem_Ioc.1 hb).1
          have hAB : 2 ^ L ≤ A * B := by simp only [A, B, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
          have : A * B < a * b := Nat.mul_lt_mul'' h1 h2
          omega
        have hz : ∑ a ∈ Ioc A (2 * A), (apr a : ℂ) * ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), (Λ b : ℂ) * g (a * b) = 0 := by
          apply sum_eq_zero; intro a ha; rw [hemp a ha]; simp
        rw [hz, norm_zero]; positivity
      · push Not at hhi
        by_cases hdrop : (A : ℝ) * (B : ℝ) < (2 : ℝ) ^ L / (R : ℝ) ^ 2
        · -- Trivial bound for small box `A * B < 2^L / R^2`
          have hsum_a : ∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ≤ (A : ℝ) * (L : ℝ) ^ 3 := by
            calc _ ≤ ∑ a ∈ Ioc A (2 * A), ((tauk 2 a : ℝ)) ^ 2 := sum_le_sum fun a _ => by
                  rw [Complex.norm_real]
                  exact (abs_apr_le_tauk2 U a).trans (show (tauk 2 a : ℝ) ≤ ((tauk 2 a : ℝ)) ^ 2 by exact_mod_cast Nat.le_self_pow (by norm_num : 2 ≠ 0) (tauk 2 a))
              _ ≤ (A : ℝ) * (L : ℝ) ^ 3 := sum_tau_sq_Ioc_le hL200 (by omega) hμ.2
          have hsum_b : ∀ a, ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), ‖(Λ b : ℂ) * g (a * b)‖ ≤ (B : ℝ) * (L : ℝ) := by
            intro a
            calc _ ≤ ∑ _b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), (L : ℝ) := sum_le_sum fun b hb => by
                  have hb_le : b ≤ 2 ^ L := by
                    have h2B : 2 * B = 2 ^ ν := by simp only [B]; rw [← pow_succ', show ν - 1 + 1 = ν by omega]
                    exact (mem_Ioc.1 (mem_filter.1 hb).1).2.trans (h2B ▸ Nat.pow_le_pow_right (by norm_num) hν.2)
                  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
                  exact (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hg1 (a * b))).trans (vonMangoldt_le_L hb_le)
              _ ≤ ((Ioc B (2 * B)).card : ℝ) * (L : ℝ) := by
                  rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (filter_subset _ _)) hL_pos.le
              _ = (B : ℝ) * (L : ℝ) := by rw [Nat.card_Ioc, show 2 * B - B = B by omega]
          have h1 : ‖∑ a ∈ Ioc A (2 * A), (apr a : ℂ) * ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), (Λ b : ℂ) * g (a * b)‖ ≤
              (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 4 := by
            calc _ ≤ ∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ * ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), ‖(Λ b : ℂ) * g (a * b)‖ := by
                  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
                  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
              _ ≤ ∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ * ((B : ℝ) * (L : ℝ)) :=
                  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hsum_b a) (norm_nonneg _)
              _ = (∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖) * ((B : ℝ) * (L : ℝ)) := (sum_mul _ _ _).symm
              _ ≤ ((A : ℝ) * (L : ℝ) ^ 3) * ((B : ℝ) * (L : ℝ)) := mul_le_mul_of_nonneg_right hsum_a (by positivity)
              _ = (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 4 := by ring
          -- Note: `L / R ≤ 1` is NOT even needed — wait: `A * B * L^4 ≤ (2^L / R^2) * L^4`, and `L ≤ R`?
          -- Check: `L ≤ 100 * R`? No, for small κ, `R` could be `< L` if `L` is not huge, WAIT: we have `L^5 * exp(-(1/4) L^(κ/2)) ≤ 1`!
          -- That means `L^5 ≤ exp((1/4) L^(κ/2)) ≤ exp((1/2) L^(κ/2)) ≤ 2 * R`!!
          have hL_le_R : (L : ℝ) ≤ 2 * (R : ℝ) := by
            have hL5_le : (L : ℝ) ^ 5 ≤ Real.exp ((1 / 4) * (L : ℝ) ^ (κ / 2)) := by
              have h1 := hL₁ L (le_of_max_le_right hL)
              have hexp := Real.exp_pos ((1 / 4) * (L : ℝ) ^ (κ / 2))
              have hmul := mul_le_mul_of_nonneg_right h1 hexp.le
              rw [mul_assoc, ← Real.exp_add, show -(1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2) + (1 / 4) * (L : ℝ) ^ (κ / 2) = 0 by ring,
                  Real.exp_zero, mul_one, one_mul] at hmul
              exact hmul
            have hL_le_L5 : (L : ℝ) ≤ (L : ℝ) ^ 5 := by
              calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
                _ ≤ (L : ℝ) ^ 5 := pow_le_pow_right₀ hL1' (by norm_num)
            have hexp_mono : Real.exp ((1 / 4) * (L : ℝ) ^ (κ / 2)) ≤ Real.exp ((L : ℝ) ^ (κ / 2)) :=
              Real.exp_le_exp.2 (by linarith [hLκ_ge1])
            linarith [hR_ge_half]
          have hR_div : (2 : ℝ) ^ L / (R : ℝ) ^ 2 * (L : ℝ) ^ 4 ≤ 100 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ) := by
            have h1 : (L : ℝ) / (R : ℝ) ≤ 2 := (div_le_iff₀ hR_pos).2 hL_le_R
            calc (2 : ℝ) ^ L / (R : ℝ) ^ 2 * (L : ℝ) ^ 4
                = ((2 : ℝ) ^ L / (R : ℝ)) * ((L : ℝ) / (R : ℝ)) * (L : ℝ) ^ 3 := by ring
              _ ≤ ((2 : ℝ) ^ L / Real.sqrt (R : ℝ)) * 2 * (L : ℝ) ^ 3 :=
                  mul_le_mul_of_nonneg_right (mul_le_mul hdivR_le_sqrt h1 (by positivity) (by positivity)) (by positivity)
              _ ≤ 100 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ) := by
                  have : (0 : ℝ) ≤ (2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ) := by positivity
                  linarith [show ((2 : ℝ) ^ L / Real.sqrt (R : ℝ)) * 2 * (L : ℝ) ^ 3 =
                    2 * ((2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ)) by ring,
                    show 100 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ) =
                    100 * ((2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ)) by ring]
          exact h1.trans ((mul_le_mul_of_nonneg_right hdrop.le (by positivity)).trans hR_div)
        · push Not at hdrop
          have hbound_divR : ∀ k : ℕ, k ≤ L - uL → ((2 ^ k : ℕ) : ℝ) ≤ (2 : ℝ) ^ L / (R : ℝ) := by
            intro k hk
            have h1 : ((2 ^ k : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((0.70 : ℝ) * L) := by
              rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
                have h3 : (3 * k : ℕ) ≤ 2 * L + 6 := by omega
                have h4 : (3 : ℝ) * (k : ℝ) ≤ 2 * (L : ℝ) + 6 := by exact_mod_cast h3
                have hL200' : (200 : ℝ) ≤ L := by exact_mod_cast hL200
                linarith)
            rw [le_div_iff₀ hR_pos]
            calc ((2 ^ k : ℕ) : ℝ) * (R : ℝ) ≤ (2 : ℝ) ^ ((0.70 : ℝ) * L) * (2 : ℝ) ^ ((0.002 : ℝ) * L) :=
                  mul_le_mul h1 hR_le_pow hR_pos.le (by positivity)
              _ = (2 : ℝ) ^ ((0.702 : ℝ) * L) := by rw [← Real.rpow_add (by norm_num), show (0.70 : ℝ) * L + (0.002 : ℝ) * L = (0.702 : ℝ) * L by ring]
              _ ≤ (2 : ℝ) ^ (L : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = (2 : ℝ) ^ L := Real.rpow_natCast 2 L
          have hA_divR : (A : ℝ) ≤ (2 : ℝ) ^ L / (R : ℝ) := hbound_divR (μ - 1) (by omega)
          have hB_divR : (B : ℝ) ≤ (2 : ℝ) ^ L / (R : ℝ) := hbound_divR (ν - 1) (by omega)
          have hapr2 : ∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ^ 2 ≤ (A : ℝ) * (L : ℝ) ^ 3 := by
            calc _ ≤ ∑ a ∈ Ioc A (2 * A), ((tauk 2 a : ℝ)) ^ 2 := sum_le_sum fun a _ => by
                  rw [Complex.norm_real]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_apr_le_tauk2 U a) 2
              _ ≤ (A : ℝ) * (L : ℝ) ^ 3 := sum_tau_sq_Ioc_le hL200 (by omega) hμ.2
          have hΛ2 : ∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 2 ≤ 2 * (B : ℝ) * (L : ℝ) := by
            have heq : ∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 2 = ∑ b ∈ Ioc B (2 * B), (Λ b : ℝ) ^ 2 :=
              sum_congr rfl fun b _ => by rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            rw [heq]; exact sum_vonMangoldt_sq_Ioc_le (by omega) hν.2 hL200
          by_cases hord : μ ≤ ν
          · have hA2B2 : (∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ^ 2) * (∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 2) ≤
                2 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 4 := by
              calc _ ≤ ((A : ℝ) * (L : ℝ) ^ 3) * (2 * (B : ℝ) * (L : ℝ)) :=
                    mul_le_mul hapr2 hΛ2 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
                _ = 2 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 4 := by ring
            exact hTypeII_box_ordered μ ν (fun a => (apr a : ℂ)) (fun b => (Λ b : ℂ))
              (by omega) hord hν.2 (by omega) hB_divR hdrop hA2B2
          · rw [bilinear_swap A B x (fun a => (apr a : ℂ)) (fun b => (Λ b : ℂ)) g]
            have hA2B2 : (∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 2) * (∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ^ 2) ≤
                2 * (B : ℝ) * (A : ℝ) * (L : ℝ) ^ 4 := by
              calc _ ≤ (2 * (B : ℝ) * (L : ℝ)) * ((A : ℝ) * (L : ℝ) ^ 3) :=
                    mul_le_mul hΛ2 hapr2 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
                _ = 2 * (B : ℝ) * (A : ℝ) * (L : ℝ) ^ 4 := by ring
            exact hTypeII_box_ordered ν μ (fun b => (Λ b : ℂ)) (fun a => (apr a : ℂ))
              (by omega) (by omega) hμ.2 (by omega) hA_divR (by linarith) hA2B2
    have hc : ((Icc (uL + 1) L).card : ℝ) ≤ (L : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (show L + 1 - (uL + 1) ≤ L by omega)
    calc ‖∑ μ ∈ Icc (uL + 1) L, ∑ ν ∈ Icc (uL + 1) L, _‖
        ≤ ∑ μ ∈ Icc (uL + 1) L, ∑ ν ∈ Icc (uL + 1) L, (100 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ)) :=
          (norm_sum_le _ _).trans (sum_le_sum fun μ hμ => (norm_sum_le _ _).trans (sum_le_sum fun ν hν => hbox μ hμ ν hν))
      _ = ((Icc (uL + 1) L).card : ℝ) * ((Icc (uL + 1) L).card : ℝ) * (100 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ)) := by
          simp_rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ (L : ℝ) * (L : ℝ) * (100 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 / Real.sqrt (R : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hc hc (by positivity) (by positivity)) (by positivity)
      _ = 100 * Tgt := by simp only [Tgt]; ring
  -- Combine all 5 pieces: `‖HbotSum‖ ≤ 10000 * Tgt ≤ 100000 * n * exp(-(1/4) L^(κ/2))`
  rw [hHbot_eq, hVsplit]
  set T1 := ∑ m ∈ Icc 1 U, (Λ m : ℂ) * g m
  set T2 := ∑ a ∈ Icc 1 U, ((ArithmeticFunction.moebius a : ℝ) : ℂ) * ∑ b ∈ Icc 1 (x / a), (Real.log (b : ℝ) : ℂ) * g (a * b)
  set T3 := ∑ a ∈ Icc 1 U, (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), g (a * b)
  set T4 := ∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), g (a * b)
  set T5 := ∑ a ∈ Ioc U x, (apr a : ℂ) * ∑ b ∈ (Ioc U x).filter (fun b => a * b ≤ x), (Λ b : ℂ) * g (a * b)
  have htri : ‖T1 + T2 - T3 - T4 + T5‖ ≤ ‖T1‖ + ‖T2‖ + ‖T3‖ + ‖T4‖ + ‖T5‖ := by
    calc ‖T1 + T2 - T3 - T4 + T5‖
        ≤ ‖T1 + T2 - T3 - T4‖ + ‖T5‖ := norm_add_le _ _
      _ ≤ (‖T1 + T2 - T3‖ + ‖T4‖) + ‖T5‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ((‖T1 + T2‖ + ‖T3‖) + ‖T4‖) + ‖T5‖ := add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
      _ ≤ (((‖T1‖ + ‖T2‖) + ‖T3‖) + ‖T4‖) + ‖T5‖ := add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl
      _ = _ := by ring
  have hcomb : ‖T1 + T2 - T3 - T4 + T5‖ ≤ 10000 * Tgt := by
    have hTgt_nn : 0 ≤ Tgt := by positivity
    linarith [htri, hP1, hP2, hP3, hP4, hP5]
  -- Convert `Tgt = 2^L * L^5 / √R ≤ 4 * n * exp(-(1/4) L^(κ/2))`
  have hsqrtR_ge : (1 / 2 : ℝ) * Real.exp ((1 / 2) * (L : ℝ) ^ (κ / 2)) ≤ Real.sqrt (R : ℝ) := by
    have h1 : ((1 / 2 : ℝ) * Real.exp ((1 / 2) * (L : ℝ) ^ (κ / 2))) ^ 2 ≤ (R : ℝ) := by
      have hsq : ((1 / 2 : ℝ) * Real.exp ((1 / 2) * (L : ℝ) ^ (κ / 2))) ^ 2 =
          (1 / 4 : ℝ) * Real.exp ((L : ℝ) ^ (κ / 2)) := by
        rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
      rw [hsq]; linarith [hR_ge_half, Real.exp_pos ((L : ℝ) ^ (κ / 2))]
    calc (1 / 2 : ℝ) * Real.exp ((1 / 2) * (L : ℝ) ^ (κ / 2))
        = Real.sqrt (((1 / 2 : ℝ) * Real.exp ((1 / 2) * (L : ℝ) ^ (κ / 2))) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (R : ℝ) := Real.sqrt_le_sqrt h1
  have hTgt_le : Tgt ≤ 4 * (n : ℝ) * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2)) := by
    have h1 : (2 : ℝ) ^ L / Real.sqrt (R : ℝ) ≤ 4 * (n : ℝ) * Real.exp (-(1 / 2) * (L : ℝ) ^ (κ / 2)) := by
      calc (2 : ℝ) ^ L / Real.sqrt (R : ℝ)
          ≤ (2 * (n : ℝ)) / ((1 / 2 : ℝ) * Real.exp ((1 / 2) * (L : ℝ) ^ (κ / 2))) :=
            div_le_div₀ (by positivity) h2L_le_2n (by positivity) hsqrtR_ge
        _ = 4 * (n : ℝ) * (Real.exp ((1 / 2) * (L : ℝ) ^ (κ / 2)))⁻¹ := by field_simp; ring
        _ = 4 * (n : ℝ) * Real.exp (-(1 / 2) * (L : ℝ) ^ (κ / 2)) := by
            rw [← Real.exp_neg]; congr 2; ring
    have hpoly := hL₁ L (le_of_max_le_right hL)
    calc Tgt = ((2 : ℝ) ^ L / Real.sqrt (R : ℝ)) * (L : ℝ) ^ 5 := by simp only [Tgt]; ring
      _ ≤ (4 * (n : ℝ) * Real.exp (-(1 / 2) * (L : ℝ) ^ (κ / 2))) * (L : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 4 * (n : ℝ) * ((L : ℝ) ^ 5 * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2))) * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2)) := by
          have : Real.exp (-(1 / 2) * (L : ℝ) ^ (κ / 2)) =
              Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2)) * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [this]; ring
      _ ≤ 4 * (n : ℝ) * 1 * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly (by positivity)) (Real.exp_pos _).le
      _ = 4 * (n : ℝ) * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2)) := by ring
  calc ‖T1 + T2 - T3 - T4 + T5‖
      ≤ 10000 * Tgt := hcomb
    _ ≤ 10000 * (4 * (n : ℝ) * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2))) := mul_le_mul_of_nonneg_left hTgt_le (by norm_num)
    _ ≤ 100000 * (n : ℝ) * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2)) := by
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2)) by positivity]

#print axioms regime1_min_sum
#print axioms regime1_typeII_box
#print axioms hbotRegime1

end DigitSums.D8RowResidual8

