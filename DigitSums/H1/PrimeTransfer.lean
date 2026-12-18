import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.LogFreeFactor

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace PrimeTransferAux

lemma norm_e' (y : ℝ) : ‖Spec.e y‖ = 1 := by
  unfold Spec.e
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) = ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Abel summation with a nonnegative weight decreasing on `[t1, ∞)`. -/
lemma abel_dec (w : ℕ → ℝ) (z : ℕ → ℂ) (t1 t2 : ℕ) (h12 : t1 ≤ t2)
    (hw : ∀ s t, t1 ≤ s → s ≤ t → w t ≤ w s) (hw0 : ∀ t, 0 ≤ w t) (M : ℝ)
    (hM : ∀ k, t1 ≤ k → k ≤ t2 → ‖∑ t ∈ Icc t1 k, z t‖ ≤ M) :
    ‖∑ t ∈ Icc t1 t2, (w t : ℂ) * z t‖ ≤ w t1 * M := by
  have key : ∀ m, t1 + m ≤ t2 →
      ‖∑ t ∈ Icc t1 (t1 + m), (w t : ℂ) * z t
          - (w (t1 + m) : ℂ) * ∑ t ∈ Icc t1 (t1 + m), z t‖ ≤ (w t1 - w (t1 + m)) * M := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      rw [show t1 + (m + 1) = (t1 + m) + 1 by ring, Finset.sum_Icc_succ_top (by omega),
        Finset.sum_Icc_succ_top (by omega)]
      have hS := hM (t1 + m) (by omega) (by omega)
      have hdec := hw (t1 + m) (t1 + m + 1) (by omega) (by omega)
      set A := ∑ t ∈ Icc t1 (t1 + m), (w t : ℂ) * z t
      set S := ∑ t ∈ Icc t1 (t1 + m), z t
      have eq : A + (w (t1 + m + 1) : ℂ) * z (t1 + m + 1)
            - (w (t1 + m + 1) : ℂ) * (S + z (t1 + m + 1))
          = (A - (w (t1 + m) : ℂ) * S) + (((w (t1 + m) - w (t1 + m + 1) : ℝ)) : ℂ) * S := by
        push_cast; ring
      rw [eq]
      have h2 : ‖(((w (t1 + m) - w (t1 + m + 1) : ℝ)) : ℂ) * S‖
          ≤ (w (t1 + m) - w (t1 + m + 1)) * M := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        exact mul_le_mul_of_nonneg_left hS (by linarith)
      calc _ ≤ ‖A - (w (t1 + m) : ℂ) * S‖
              + ‖(((w (t1 + m) - w (t1 + m + 1) : ℝ)) : ℂ) * S‖ := norm_add_le _ _
        _ ≤ (w t1 - w (t1 + m)) * M + (w (t1 + m) - w (t1 + m + 1)) * M := add_le_add ih' h2
        _ = (w t1 - w (t1 + m + 1)) * M := by ring
  obtain ⟨m, rfl⟩ : ∃ m, t2 = t1 + m := ⟨t2 - t1, by omega⟩
  have hk := key m le_rfl
  have hS := hM (t1 + m) (by omega) le_rfl
  set A := ∑ t ∈ Icc t1 (t1 + m), (w t : ℂ) * z t
  set S := ∑ t ∈ Icc t1 (t1 + m), z t
  have h2 : ‖(w (t1 + m) : ℂ) * S‖ ≤ w (t1 + m) * M := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 _)]
    exact mul_le_mul_of_nonneg_left hS (hw0 _)
  calc ‖A‖ = ‖(A - (w (t1 + m) : ℂ) * S) + (w (t1 + m) : ℂ) * S‖ := by ring_nf
    _ ≤ ‖A - (w (t1 + m) : ℂ) * S‖ + ‖(w (t1 + m) : ℂ) * S‖ := norm_add_le _ _
    _ ≤ (w t1 - w (t1 + m)) * M + w (t1 + m) * M := add_le_add hk h2
    _ = w t1 * M := by ring

/-- The defect `Λ(n)/log n - 1_P(n)` is bounded by the indicator of non-prime prime powers. -/
lemma defect_bound (n : ℕ) (hn : 2 ≤ n) :
    ‖((Real.log n)⁻¹ : ℂ) * Spec.vonMangoldtC n - Spec.primeInd n‖
      ≤ if IsPrimePow n ∧ ¬ n.Prime then 1 else 0 := by
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  unfold Spec.vonMangoldtC Spec.primeInd
  by_cases hp : n.Prime
  · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
    simp only [hp, not_true_eq_false, and_false, if_false, if_true]
    have : ((Real.log n)⁻¹ : ℂ) * ((Real.log n : ℝ) : ℂ) - 1 = 0 := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hlog.ne']
      simp
    rw [this, norm_zero]
  · simp only [hp, if_false, sub_zero, not_false_eq_true, and_true]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hpp : IsPrimePow n
    · rw [if_pos hpp, abs_of_nonneg (mul_nonneg (inv_nonneg.2 hlog.le)
        ArithmeticFunction.vonMangoldt_nonneg)]
      rw [inv_mul_le_iff₀ hlog, mul_one]
      exact ArithmeticFunction.vonMangoldt_le_log
    · rw [if_neg hpp, (ArithmeticFunction.vonMangoldt_eq_zero_iff).2 hpp]
      simp

/-- Counting non-prime prime powers up to `M`. -/
lemma card_pp (t1 M : ℕ) :
    ((Icc t1 M).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card
      ≤ Nat.sqrt M * Nat.log 2 M := by
  have hsub : (Icc t1 M).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)
      ⊆ (Icc 1 (Nat.sqrt M) ×ˢ Icc 2 (Nat.log 2 M)).image (fun x : ℕ × ℕ => x.1 ^ x.2) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨_, hnM⟩, hpp, hnp⟩ := hn
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with h | h
      · exfalso; have : k = 1 := by omega
        subst this; exact hnp (by simpa using hp)
      · exact h
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
    refine ⟨(p, k), ⟨⟨hp.one_lt.le, ?_⟩, hk2, ?_⟩, rfl⟩
    · rw [Nat.le_sqrt]
      calc p * p = p ^ 2 := by ring
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
        _ ≤ M := hnM
    · apply Nat.le_log_of_pow_le (by norm_num)
      calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        _ ≤ M := hnM
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (Icc 1 (Nat.sqrt M) ×ˢ Icc 2 (Nat.log 2 M)).card := Finset.card_image_le
    _ = Nat.sqrt M * (Nat.log 2 M + 1 - 2) := by
        rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]; simp
    _ ≤ Nat.sqrt M * Nat.log 2 M := Nat.mul_le_mul_left _ (by omega)

end PrimeTransferAux

open PrimeTransferAux in
theorem prime_transfer (N Q ξ B : ℝ) (hN : 2 ≤ N) (hQ : 1 / 2 ≤ Q)
    (hB : ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) → ∀ (L U : ℕ → ℝ),
      (∀ q, N ≤ L q ∧ U q ≤ 2 * N) → Spec.SfChoice Spec.vonMangoldtC N Q ξ a L U ≤ B)
    (a : ℕ → ℕ) (ha : ∀ q, Nat.Coprime (a q) q) (L U : ℕ → ℝ) (hLU : ∀ q, N ≤ L q ∧ U q ≤ 2 * N) :
    Spec.SfChoice Spec.primeInd N Q ξ a L U
      ≤ 2 * B / Real.log N + (2 * Q + 1) * Real.sqrt (2 * N) * (Real.log (2 * N) / Real.log 2 + 1) := by
  set t1 := ⌈N⌉₊ with ht1
  set t2 := ⌊2 * N⌋₊ with ht2
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  have ht1N : N ≤ (t1 : ℝ) := Nat.le_ceil N
  have ht1_2 : 2 ≤ t1 := by
    have : (2 : ℝ) ≤ t1 := by linarith
    exact_mod_cast this
  have h12 : t1 ≤ t2 := by
    apply Nat.le_floor
    have := Nat.ceil_lt_add_one hN0
    linarith
  have ht2N : (t2 : ℝ) ≤ 2 * N := Nat.floor_le (by linarith)
  -- weights
  set w : ℕ → ℝ := fun n => (Real.log n)⁻¹ with hw
  have hw0 : ∀ t, 0 ≤ w t := fun t => inv_nonneg.2 (Real.log_natCast_nonneg t)
  have hwdec : ∀ s t, t1 ≤ s → s ≤ t → w t ≤ w s := by
    intro s t hs hst
    have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast (ht1_2.trans hs)
    apply inv_anti₀ (Real.log_pos (by linarith))
    exact Real.log_le_log (by linarith) (by exact_mod_cast hst)
  -- the Λ-pieces
  let z : ℕ → ℕ → ℂ := fun q n =>
    if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] then Spec.vonMangoldtC n * Spec.e (ξ * n) else 0
  let S : ℕ → ℕ → ℂ := fun q k => ∑ t ∈ Icc t1 k, z q t
  have hne : (Icc t1 t2).Nonempty := Finset.nonempty_Icc.2 h12
  have hex : ∀ q, ∃ k ∈ Icc t1 t2, ∀ k' ∈ Icc t1 t2, ‖S q k'‖ ≤ ‖S q k‖ :=
    fun q => Finset.exists_max_image _ _ hne
  choose k hk hkmax using hex
  set U' : ℕ → ℝ := fun q => min (U q) (k q : ℝ) with hU'
  have hLU' : ∀ q, N ≤ L q ∧ U' q ≤ 2 * N :=
    fun q => ⟨(hLU q).1, (min_le_left _ _).trans (hLU q).2⟩
  have hSB := hB a ha L U' hLU'
  have hB0 : 0 ≤ B := by
    refine le_trans ?_ (hB a ha L U hLU)
    unfold Spec.SfChoice
    exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  -- identify the truncated sums
  have hSq : ∀ q, (∑ n ∈ Icc ⌈N⌉₊ ⌊2 * N⌋₊,
      if L q ≤ n ∧ (n : ℝ) ≤ U' q ∧ n ≡ a q [MOD q] then Spec.vonMangoldtC n * Spec.e (ξ * n)
      else 0) = S q (k q) := by
    intro q
    have hkq := Finset.mem_Icc.1 (hk q)
    have hfil : Icc t1 (k q) = (Icc t1 t2).filter (fun n => n ≤ k q) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
    simp only [S]
    rw [hfil, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    simp only [z, hU', le_min_iff, Nat.cast_le]
    by_cases hnk : n ≤ k q
    · simp [hnk]
    · simp [hnk]
  have hsumB : ∑ q ∈ Spec.dyadic Q, ‖S q (k q)‖ ≤ B := by
    refine le_trans (le_of_eq ?_) hSB
    unfold Spec.SfChoice
    exact Finset.sum_congr rfl (fun q _ => by rw [hSq q])
  -- count of bad prime powers
  set E := ((Icc t1 t2).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card with hE
  -- per-q bound
  have hq : ∀ q, ‖∑ n ∈ Icc ⌈N⌉₊ ⌊2 * N⌋₊,
      if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] then Spec.primeInd n * Spec.e (ξ * n) else 0‖
      ≤ w t1 * ‖S q (k q)‖ + E := by
    intro q
    have hsplit : (∑ n ∈ Icc ⌈N⌉₊ ⌊2 * N⌋₊,
        if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] then Spec.primeInd n * Spec.e (ξ * n) else 0)
        = (∑ n ∈ Icc t1 t2, (w n : ℂ) * z q n)
          - ∑ n ∈ Icc t1 t2, (if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] then
              (((Real.log n)⁻¹ : ℂ) * Spec.vonMangoldtC n - Spec.primeInd n) * Spec.e (ξ * n)
              else 0) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro n _
      simp only [z, hw]
      split_ifs
      · push_cast; ring
      · simp
    rw [hsplit]
    have hA : ‖∑ n ∈ Icc t1 t2, (w n : ℂ) * z q n‖ ≤ w t1 * ‖S q (k q)‖ :=
      abel_dec w (z q) t1 t2 h12 hwdec hw0 _
        (fun k' hk1 hk2 => hkmax q k' (Finset.mem_Icc.2 ⟨hk1, hk2⟩))
    have hD : ‖∑ n ∈ Icc t1 t2, (if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] then
              (((Real.log n)⁻¹ : ℂ) * Spec.vonMangoldtC n - Spec.primeInd n) * Spec.e (ξ * n)
              else 0)‖ ≤ E := by
      refine (norm_sum_le _ _).trans ?_
      rw [hE, Finset.card_filter]
      push_cast
      apply Finset.sum_le_sum
      intro n hn
      have hn2 : 2 ≤ n := ht1_2.trans (Finset.mem_Icc.1 hn).1
      have hd := defect_bound n hn2
      split_ifs with h1 h2 h2
      · rw [norm_mul, norm_e', mul_one]; simpa [h2] using hd
      · rw [norm_mul, norm_e', mul_one]; simpa [h2] using hd
      · simp
      · simp
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := add_le_add hA hD
  -- assemble
  have hcardQ : ((Spec.dyadic Q).card : ℝ) ≤ 2 * Q + 1 := by
    unfold Spec.dyadic
    rw [Nat.card_Ioc]
    have h1 : ((⌊2 * Q⌋₊ - ⌊Q⌋₊ : ℕ) : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ) := by
      exact_mod_cast Nat.sub_le _ _
    have h2 : (⌊2 * Q⌋₊ : ℝ) ≤ 2 * Q := Nat.floor_le (by linarith)
    linarith
  have hEbd : (E : ℝ) ≤ Real.sqrt (2 * N) * (Real.log (2 * N) / Real.log 2 + 1) := by
    have hc := card_pp t1 t2
    have hc' : (E : ℝ) ≤ (Nat.sqrt t2 : ℝ) * (Nat.log 2 t2 : ℝ) := by
      rw [hE]; exact_mod_cast hc
    have hs : (Nat.sqrt t2 : ℝ) ≤ Real.sqrt (2 * N) :=
      Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_le_sqrt ht2N)
    have ht2pos : (0 : ℝ) < t2 := by
      have : (2 : ℝ) ≤ t2 := by exact_mod_cast (ht1_2.trans h12)
      linarith
    have hl : (Nat.log 2 t2 : ℝ) ≤ Real.log (2 * N) / Real.log 2 := by
      have h := Real.natLog_le_logb t2 2
      rw [Real.logb] at h
      push_cast at h
      refine h.trans ?_
      apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
      exact Real.log_le_log ht2pos ht2N
    calc (E : ℝ) ≤ (Nat.sqrt t2 : ℝ) * (Nat.log 2 t2 : ℝ) := hc'
      _ ≤ Real.sqrt (2 * N) * (Real.log (2 * N) / Real.log 2) :=
          mul_le_mul hs hl (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _); linarith
  have hwt1 : w t1 ≤ (Real.log N)⁻¹ := by
    apply inv_anti₀ hlogN
    exact Real.log_le_log (by linarith) ht1N
  unfold Spec.SfChoice
  calc _ ≤ ∑ q ∈ Spec.dyadic Q, (w t1 * ‖S q (k q)‖ + E) := Finset.sum_le_sum (fun q _ => hq q)
    _ = w t1 * ∑ q ∈ Spec.dyadic Q, ‖S q (k q)‖ + (Spec.dyadic Q).card * E := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.log N)⁻¹ * B
          + (2 * Q + 1) * (Real.sqrt (2 * N) * (Real.log (2 * N) / Real.log 2 + 1)) := by
        apply add_le_add
        · exact mul_le_mul hwt1 hsumB
            (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (inv_nonneg.2 hlogN.le)
        · exact mul_le_mul hcardQ hEbd (Nat.cast_nonneg _) (by linarith)
    _ ≤ _ := by
        rw [← mul_assoc]
        have : (Real.log N)⁻¹ * B ≤ 2 * B / Real.log N := by
          rw [inv_mul_eq_div]
          apply div_le_div_of_nonneg_right _ hlogN.le
          linarith
        linarith

end DigitSums.H1
