import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs

open Finset

namespace H4

/-- number of proper prime powers up to `M` -/
lemma ppcount (M : ℕ) :
    (((Icc 1 M).filter (fun n => ¬ n.Prime ∧ IsPrimePow n)).card : ℝ)
      ≤ 2 * Real.log M * Real.sqrt M := by
  have hsub : (Icc 1 M).filter (fun n => ¬ n.Prime ∧ IsPrimePow n) ⊆
      ((Icc 2 (Nat.log 2 M)) ×ˢ (Icc 1 (Nat.sqrt M))).image (fun x : ℕ × ℕ => x.2 ^ x.1) := by
    intro n hn
    simp only [mem_filter, mem_Icc] at hn
    obtain ⟨⟨h1, hM⟩, hnp, hpp⟩ := hn
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 hpp
    have hk2 : 2 ≤ k := by
      by_contra h
      have : k = 1 := by omega
      subst this
      exact hnp (by simpa using hp)
    simp only [mem_image, mem_product, mem_Icc]
    refine ⟨(k, p), ⟨⟨hk2, ?_⟩, hp.pos, ?_⟩, rfl⟩
    · apply Nat.le_log_of_pow_le (by norm_num)
      exact le_trans (Nat.pow_le_pow_left hp.two_le k) hM
    · rw [Nat.le_sqrt']
      exact le_trans (Nat.pow_le_pow_right hp.pos hk2) hM
  have hc : ((Icc 1 M).filter (fun n => ¬ n.Prime ∧ IsPrimePow n)).card
      ≤ Nat.log 2 M * Nat.sqrt M := by
    calc _ ≤ _ := card_le_card hsub
      _ ≤ _ := card_image_le
      _ = (Nat.log 2 M + 1 - 2) * Nat.sqrt M := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hL : (Nat.log 2 M : ℝ) ≤ 2 * Real.log M := by
    have h1 : (Nat.log 2 M : ℝ) ≤ Real.logb 2 M := by simpa using Real.natLog_le_logb M 2
    have h2 : Real.logb 2 (M : ℝ) = Real.log M / Real.log 2 := rfl
    have hl2 : (1/2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hM0 : 0 ≤ Real.log (M : ℝ) := Real.log_natCast_nonneg M
    have : Real.log M / Real.log 2 ≤ 2 * Real.log M := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  calc (_ : ℝ) ≤ ((Nat.log 2 M * Nat.sqrt M : ℕ) : ℝ) := by exact_mod_cast hc
    _ = (Nat.log 2 M : ℝ) * (Nat.sqrt M : ℝ) := by push_cast; ring
    _ ≤ (2 * Real.log M) * Real.sqrt M :=
      mul_le_mul hL Real.nat_sqrt_le_real_sqrt (by positivity)
        (by have := Real.log_natCast_nonneg M; linarith)

theorem prime_power_mass (N : ℕ) (hN : 2 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n)
      ≤ 4 * Real.sqrt N * (Real.log N) ^ 2 := by
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hterm : ∀ n ∈ Icc 1 N, (if n.Prime then (0:ℝ) else ArithmeticFunction.vonMangoldt n)
      ≤ if (¬ n.Prime ∧ IsPrimePow n) then Real.log N else 0 := by
    intro n hn
    rw [mem_Icc] at hn
    by_cases hp : n.Prime
    · simp [hp]
    · by_cases hpp : IsPrimePow n
      · simp only [hp, hpp, ite_false, not_false_eq_true, and_self, ite_true]
        have := ArithmeticFunction.vonMangoldt_le_log (n := n)
        have h2 : Real.log (n : ℝ) ≤ Real.log N :=
          Real.log_le_log (by exact_mod_cast hn.1) (by exact_mod_cast hn.2)
        linarith
      · have := ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hpp
        simp [hp, hpp, this]
  calc _ ≤ ∑ n ∈ Icc 1 N, (if (¬ n.Prime ∧ IsPrimePow n) then Real.log N else 0) :=
        sum_le_sum hterm
    _ = (((Icc 1 N).filter (fun n => ¬ n.Prime ∧ IsPrimePow n)).card : ℝ) * Real.log N := by
        rw [← sum_filter]; simp
    _ ≤ (2 * Real.log N * Real.sqrt N) * Real.log N :=
        mul_le_mul_of_nonneg_right (ppcount N) hlog
    _ ≤ _ := by
        have : 0 ≤ Real.sqrt (N:ℝ) * (Real.log N)^2 := by positivity
        nlinarith

lemma sum_inv_sq_le (V : ℕ) (hV : 1 ≤ V) : ∀ N : ℕ, V ≤ N →
    ∑ v ∈ Ioc V N, (1 : ℝ) / (v : ℝ) ^ 2 ≤ 1 / V - 1 / N := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ioc_succ_top hn]
    have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have : (1:ℝ) / ((n+1:ℕ):ℝ) ^ 2 ≤ 1 / n - 1 / ((n+1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ hn0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

theorem square_tail (N V : ℕ) (hV : 1 ≤ V) :
    (∑ n ∈ Finset.Icc 1 N, ((Finset.Ioc V N).filter (fun v => v ^ 2 ∣ n)).card : ℝ) ≤ N / V := by
  have hV0 : (0:ℝ) < V := by exact_mod_cast hV
  have hswap : ∑ n ∈ Icc 1 N, (((Ioc V N).filter (fun v => v ^ 2 ∣ n)).card : ℝ)
      = ∑ v ∈ Ioc V N, (((Icc 1 N).filter (fun n => v ^ 2 ∣ n)).card : ℝ) := by
    simp only [card_filter]
    push_cast
    exact sum_comm
  have hcard : ∀ v ∈ Ioc V N, (((Icc 1 N).filter (fun n => v ^ 2 ∣ n)).card : ℝ)
      ≤ N * (1 / (v:ℝ)^2) := by
    intro v hv
    rw [mem_Ioc] at hv
    have hv0 : (0:ℝ) < v := by exact_mod_cast (by omega : 0 < v)
    have h : (Icc 1 N).filter (fun n => v ^ 2 ∣ n) = (Ioc 0 N).filter (fun n => v ^ 2 ∣ n) := rfl
    rw [h, Nat.Ioc_filter_dvd_card_eq_div]
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    have := Nat.div_mul_le_self N (v^2)
    exact_mod_cast this
  rw [hswap]
  calc _ ≤ ∑ v ∈ Ioc V N, (N : ℝ) * (1 / (v:ℝ)^2) := sum_le_sum hcard
    _ = N * ∑ v ∈ Ioc V N, (1 : ℝ) / (v:ℝ)^2 := by rw [mul_sum]
    _ ≤ N / V := by
        rcases le_or_gt V N with h | h
        · have := sum_inv_sq_le V hV N h
          have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
          have hNp : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
          have h3 : ∑ v ∈ Ioc V N, (1 : ℝ) / (v:ℝ)^2 ≤ 1 / V := by
            have : (0:ℝ) ≤ 1 / N := by positivity
            linarith
          calc (N:ℝ) * _ ≤ N * (1 / V) := mul_le_mul_of_nonneg_left h3 hN0
            _ = N / V := by ring
        · rw [Ioc_eq_empty (by omega)]; simp; positivity

lemma abel_bound (w : ℕ → ℝ) (c : ℕ → ℂ) (a a' : ℕ) (B : ℝ)
    (hw : ∀ n, a ≤ n → n < a' → w (n+1) ≤ w n)
    (hB : ∀ t, a ≤ t → t ≤ a' → ‖∑ n ∈ Ico a t, c n‖ ≤ B) :
    ∀ T, a ≤ T → T ≤ a' →
      ‖∑ n ∈ Ico a T, (w n : ℂ) * c n - (w T : ℂ) * ∑ n ∈ Ico a T, c n‖ ≤ B * (w a - w T) := by
  intro T hT
  induction T, hT using Nat.le_induction with
  | base => intro _; simp
  | succ T hT ih =>
    intro hT1
    have ih := ih (by omega)
    have hS := hB (T+1) (by omega) hT1
    have hwT := hw T hT (by omega)
    rw [sum_Ico_succ_top hT, sum_Ico_succ_top hT] at *
    have key : ∑ n ∈ Ico a T, (w n : ℂ) * c n + (w T : ℂ) * c T
          - (w (T+1) : ℂ) * (∑ n ∈ Ico a T, c n + c T)
        = (∑ n ∈ Ico a T, (w n : ℂ) * c n - (w T : ℂ) * ∑ n ∈ Ico a T, c n)
          + ((w T - w (T+1) : ℝ) : ℂ) * (∑ n ∈ Ico a T, c n + c T) := by
      push_cast; ring
    rw [key]
    calc _ ≤ ‖∑ n ∈ Ico a T, (w n : ℂ) * c n - (w T : ℂ) * ∑ n ∈ Ico a T, c n‖
          + ‖((w T - w (T+1) : ℝ) : ℂ) * (∑ n ∈ Ico a T, c n + c T)‖ := norm_add_le _ _
      _ ≤ B * (w a - w T) + (w T - w (T+1)) * B := by
          apply add_le_add ih
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          exact mul_le_mul_of_nonneg_left hS (by linarith)
      _ = B * (w a - w (T+1)) := by ring

theorem partial_summation_primes_of_le (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) (N a a' : ℕ)
    (hN : 3 ≤ N)
    (ha : N ≤ a) (ha' : a' ≤ 2 * N) (haa' : a ≤ a') (B : ℝ)
    (hB : ∀ t, a ≤ t → t ≤ a' →
      ‖∑ n ∈ Finset.Ico a t, (ArithmeticFunction.vonMangoldt n : ℂ) * g n‖ ≤ B) :
    ‖∑ n ∈ Finset.Ico a a', (if n.Prime then (1 : ℂ) else 0) * g n‖
      ≤ 3 * B + 8 * Real.sqrt (2 * N) * (Real.log (2 * N)) ^ 2 := by
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB a le_rfl haa')
  have hlog3 : (1:ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9; linarith
  have hlogn : ∀ n : ℕ, 3 ≤ n → 1 < Real.log (n:ℝ) := fun n hn =>
    lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  set w : ℕ → ℝ := fun n => 1 / Real.log n with hwdef
  have hwanti : ∀ n, a ≤ n → n < a' → w (n+1) ≤ w n := by
    intro n hn _
    have h1 := hlogn n (by omega)
    have h2 : Real.log (n:ℝ) ≤ Real.log ((n+1 : ℕ) : ℝ) :=
      Real.log_le_log (by have : (3:ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
                          linarith) (by push_cast; linarith)
    simp only [hwdef]
    exact one_div_le_one_div_of_le (by linarith) h2
  have hwa : w a ≤ 1 := by
    simp only [hwdef]
    have := hlogn a (by omega)
    rw [div_le_one (by linarith)]; linarith
  have hwnn : ∀ n, 3 ≤ n → 0 ≤ w n := fun n hn => by
    have := hlogn n hn; simp only [hwdef]; exact le_of_lt (one_div_pos.2 (by linarith))
  have hpt : ∀ n ∈ Ico a a', (if n.Prime then (1 : ℂ) else 0) * g n
      = (w n : ℂ) * ((ArithmeticFunction.vonMangoldt n : ℂ) * g n)
        - (((if n.Prime then 0 else w n * ArithmeticFunction.vonMangoldt n : ℝ)) : ℂ) * g n := by
    intro n hn
    rw [mem_Ico] at hn
    have h1 := hlogn n (by omega)
    by_cases hp : n.Prime
    · have hw1 : w n * Real.log n = 1 := by
        simp only [hwdef]; field_simp
      have hw2 : (w n : ℂ) * ((Real.log n : ℝ) : ℂ) = 1 := by exact_mod_cast hw1
      rw [if_pos hp, if_pos hp, ArithmeticFunction.vonMangoldt_apply_prime hp, ← mul_assoc, hw2]
      simp
    · rw [if_neg hp, if_neg hp]; push_cast; ring
  rw [sum_congr rfl hpt, sum_sub_distrib]
  -- first part
  have hA : ‖∑ n ∈ Ico a a', (w n : ℂ) * ((ArithmeticFunction.vonMangoldt n : ℂ) * g n)‖ ≤ B := by
    have h := abel_bound w (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * g n) a a' B hwanti hB
      a' haa' le_rfl
    have hS := hB a' haa' le_rfl
    have hw' : 0 ≤ w a' := hwnn a' (by omega)
    have hmono : w a' ≤ w a := by
      have : ∀ k, a + k ≤ a' → w (a + k) ≤ w a := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have := hwanti (a + k) (by omega) (by omega)
          calc w (a + (k+1)) = w (a + k + 1) := rfl
            _ ≤ w (a+k) := this
            _ ≤ w a := ih (by omega)
      have := this (a' - a) (by omega)
      rwa [show a + (a' - a) = a' by omega] at this
    calc _ = ‖(∑ n ∈ Ico a a', (w n : ℂ) * ((ArithmeticFunction.vonMangoldt n : ℂ) * g n)
              - (w a' : ℂ) * ∑ n ∈ Ico a a', (ArithmeticFunction.vonMangoldt n : ℂ) * g n)
              + (w a' : ℂ) * ∑ n ∈ Ico a a', (ArithmeticFunction.vonMangoldt n : ℂ) * g n‖ := by
            congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ ≤ B * (w a - w a') + w a' * B := by
          apply add_le_add h
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw']
          exact mul_le_mul_of_nonneg_left hS hw'
      _ ≤ B := by nlinarith
  -- second part
  have hE : ‖∑ n ∈ Ico a a',
        (((if n.Prime then 0 else w n * ArithmeticFunction.vonMangoldt n : ℝ)) : ℂ) * g n‖
      ≤ 2 * Real.log (2 * N : ℕ) * Real.sqrt (2 * N : ℕ) := by
    have hterm : ∀ n ∈ Ico a a',
        ‖(((if n.Prime then 0 else w n * ArithmeticFunction.vonMangoldt n : ℝ)) : ℂ) * g n‖
          ≤ if (¬ n.Prime ∧ IsPrimePow n) then (1:ℝ) else 0 := by
      intro n hn
      rw [mem_Ico] at hn
      have h1 := hlogn n (by omega)
      rw [norm_mul]
      have hg1 := hg n
      by_cases hp : n.Prime
      · simp [hp]
      · by_cases hpp : IsPrimePow n
        · simp only [hp, hpp, ite_false, not_false_eq_true, and_self, ite_true, Complex.norm_real]
          have hl := ArithmeticFunction.vonMangoldt_le_log (n := n)
          have hnn := ArithmeticFunction.vonMangoldt_nonneg (n := n)
          have : w n * ArithmeticFunction.vonMangoldt n ≤ 1 := by
            simp only [hwdef]
            rw [one_div_mul_eq_div, div_le_one (by linarith)]; exact hl
          rw [Real.norm_of_nonneg (by have := hwnn n (by omega); positivity)]
          calc _ ≤ 1 * 1 := mul_le_mul this hg1 (norm_nonneg _) zero_le_one
            _ = 1 := by ring
        · have := ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hpp
          simp [hp, hpp, this]
    calc _ ≤ ∑ n ∈ Ico a a',
          ‖(((if n.Prime then 0 else w n * ArithmeticFunction.vonMangoldt n : ℝ)) : ℂ) * g n‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ Ico a a', (if (¬ n.Prime ∧ IsPrimePow n) then (1:ℝ) else 0) := sum_le_sum hterm
      _ = (((Ico a a').filter (fun n => ¬ n.Prime ∧ IsPrimePow n)).card : ℝ) := by
          rw [← sum_filter]; simp
      _ ≤ (((Icc 1 (2 * N)).filter (fun n => ¬ n.Prime ∧ IsPrimePow n)).card : ℝ) := by
          apply Nat.cast_le.2
          apply card_le_card
          intro n hn
          simp only [mem_filter, mem_Ico, mem_Icc] at hn ⊢
          obtain ⟨⟨h1, h2⟩, h3⟩ := hn
          exact ⟨⟨by omega, by omega⟩, h3⟩
      _ ≤ _ := ppcount (2 * N)
  have hL : 1 ≤ Real.log ((2 * N : ℕ) : ℝ) := by
    have := hlogn (2 * N) (by omega); linarith
  have hsq : 0 ≤ Real.sqrt ((2 * N : ℕ) : ℝ) := Real.sqrt_nonneg _
  have hc : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
  rw [hc] at hE hL hsq
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ B + 2 * Real.log (2 * N) * Real.sqrt (2 * N) := add_le_add hA hE
    _ ≤ _ := by
        have : Real.log (2 * N) * Real.sqrt (2 * N)
            ≤ Real.sqrt (2 * N) * (Real.log (2 * N)) ^ 2 := by
          nlinarith [mul_nonneg (mul_nonneg hsq (by linarith : (0:ℝ) ≤ Real.log (2 * N))) (sub_nonneg.2 hL)]
        nlinarith

/- Q8010 note (moderator): the first blueprint statement `partial_summation_primes` omitted
`a ≤ a'` and is false when `a' < a` (then `hB` is vacuous and `B` may be negative; e.g.
`N = 3, a = 4, a' = 3, B = -100`). It was a statement error in the blueprint node, not in the
source; the corrected node is `partial_summation_primes_of_le` above. -/

end H4
