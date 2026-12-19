import Mathlib
import DigitSums.H1A.Spec
import DigitSums.H1A.PrefixBridge
import DigitSums.H1A.ThmMainV43
/-!
# v4.3 `thm:main`(ii) from part (i) (`ThmMainParts`)

Part (ii) (unweighted primes) is derived from `Spec.thm_main` (= part (i)) by
* specializing the cell bound to one interval (`global_bound`);
* Abel summation with the decreasing weight `1/log m` on `[2^{⌊n/2⌋}, 2^n)` (`abel_bound`);
* removing prime powers `p^k`, `k ≥ 2` (at most `(n+1) 2^{⌊n/2⌋+1}` of them below `2^n`);
* for the comparison of means: `∑_{m ≤ N} log(N/m) ≤ N` (from `N^N/N! ≤ e^N`), and
  normalizing by the `P = 0` instance (no Chebyshev bound is needed: `π(N) ≥ N/(2 log N)` for large
  `n` follows from the first clause at `P = 0`).
-/

namespace ThmMainParts

open Finset DigitSums.H1A.Spec
open scoped BigOperators Classical

noncomputable section

/-- The centred binary prime weight `Λ(m) - 2·1_{m odd}`. -/
def wD (m : ℕ) : ℝ := ArithmeticFunction.vonMangoldt m - (if m % 2 = 1 then 2 else 0)

lemma norm_phaseAt {n : ℕ} (P : Phase n) (m : ℕ) : ‖phaseAt P m‖ = 1 := by
  unfold phaseAt phaseVal
  exact Circle.norm_coe _

/-- **Single-interval bound from part (i).** -/
theorem global_bound (h : thm_main) (d : ℕ) (hd : 1 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ P : Phase n, degreeLE d P → ∀ L U : ℕ,
      ‖∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U), ((wD m : ℝ) : ℂ) * phaseAt P m‖ ≤
        C * (2 : ℝ) ^ n * Real.exp (-c * Z n) := by
  obtain ⟨k, _, hk⟩ := h
  have hs := (hk d hd).1
  refine ⟨1 / scale (k d), 2 * scale (k d), by unfold scale; positivity,
    by unfold scale; positivity, ?_⟩
  intro n hn P hP L U
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  -- the global sum
  have hglob : ‖globalSum P L U‖ ≤ 2 * scale (k d) * Real.exp (-(1 / scale (k d)) * Z n) := by
    by_cases hLU : L ≤ U
    · have := hs n hn (fun _ => P) (fun _ => L) (fun _ => U) (fun _ _ => hP) (fun _ _ => hLU)
      rw [← D40Bridge.partition_sum (width n (k d)) P L U]
      refine (norm_sum_le _ _).trans (this.trans (le_of_eq ?_))
      congr 2; ring
    · have h0 : globalSum P L U = 0 := by
        unfold globalSum
        refine Finset.sum_eq_zero fun m _ => ?_
        unfold inInterval
        split_ifs with hh
        · omega
        · rfl
      rw [h0, norm_zero]; unfold scale; positivity
  have heq : globalSum P L U =
      (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U), ((wD m : ℝ) : ℂ) * phaseAt P m) /
        (2 : ℂ) ^ n := by
    unfold globalSum inInterval
    rw [Finset.sum_filter, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs
    · unfold term wD phaseAt phaseVal; rfl
    · simp
  rw [heq, norm_div, norm_pow, Complex.norm_ofNat, div_le_iff₀ h2n] at hglob
  linarith [hglob]

/-! ## Abel summation -/

lemma abel_identity (a : ℕ → ℂ) (f : ℕ → ℝ) (a0 : ℕ) :
    ∀ b, a0 ≤ b → ∑ m ∈ Ico a0 b, a m * (f m : ℂ) =
      ∑ j ∈ Ico a0 b, ((f j - f (j + 1) : ℝ) : ℂ) * ∑ m ∈ Ico a0 (j + 1), a m +
        (f b : ℂ) * ∑ m ∈ Ico a0 b, a m := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [Finset.sum_Ico_succ_top hb, ih, Finset.sum_Ico_succ_top hb, Finset.sum_Ico_succ_top hb]
    push_cast
    ring

/-- **Abel summation** with a nonincreasing nonnegative weight. -/
lemma abel_bound (a : ℕ → ℂ) (f : ℕ → ℝ) (a0 b : ℕ) (hab : a0 ≤ b)
    (hf : ∀ m, a0 ≤ m → m < b → f (m + 1) ≤ f m) (hf0 : 0 ≤ f b) (B : ℝ)
    (hA : ∀ x, a0 ≤ x → x ≤ b → ‖∑ m ∈ Ico a0 x, a m‖ ≤ B) :
    ‖∑ m ∈ Ico a0 b, a m * (f m : ℂ)‖ ≤ B * f a0 := by
  rw [abel_identity a f a0 b hab]
  have htel : ∀ b', a0 ≤ b' → ∑ j ∈ Ico a0 b', (f j - f (j + 1)) = f a0 - f b' := by
    intro b' hb'
    induction b', hb' using Nat.le_induction with
    | base => simp
    | succ b' hb' ih => rw [Finset.sum_Ico_succ_top hb', ih]; ring
  have h1 : ‖∑ j ∈ Ico a0 b, ((f j - f (j + 1) : ℝ) : ℂ) * ∑ m ∈ Ico a0 (j + 1), a m‖ ≤
      ∑ j ∈ Ico a0 b, (f j - f (j + 1)) * B := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hf j hj1 hj2])]
    exact mul_le_mul_of_nonneg_left (hA (j + 1) (by omega) (by omega)) (by linarith [hf j hj1 hj2])
  have h2 : ‖(f b : ℂ) * ∑ m ∈ Ico a0 b, a m‖ ≤ f b * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hf0]
    exact mul_le_mul_of_nonneg_left (hA b hab le_rfl) hf0
  rw [← Finset.sum_mul, htel b hab] at h1
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ (f a0 - f b) * B + f b * B := add_le_add h1 h2
    _ = B * f a0 := by ring

/-! ## Prime powers -/

/-- At most `2^{⌊n/2⌋+1} (n+1)` proper prime powers below `2^n`. -/
lemma ppow_count (n : ℕ) :
    (((range (2 ^ n)).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)).card : ℝ) ≤
      (2 : ℝ) ^ (n / 2 + 1) * ((n : ℝ) + 1) := by
  have hsub : (range (2 ^ n)).filter (fun m => IsPrimePow m ∧ ¬ m.Prime) ⊆
      (range (2 ^ (n / 2 + 1)) ×ˢ range (n + 1)).image (fun pk => pk.1 ^ pk.2) := by
    intro m hm
    obtain ⟨hmr, hpp, hnp⟩ := Finset.mem_filter.mp hm
    rw [Finset.mem_range] at hmr
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    have hk2 : 2 ≤ k := by
      by_contra hcon
      have : k = 1 := by omega
      subst this; exact hnp (by simpa using hp)
    have hp2 := hp.two_le
    refine Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
    · rw [Finset.mem_range]
      by_contra hcon
      push Not at hcon
      have h1 : 2 ^ n ≤ (2 ^ (n / 2 + 1)) ^ 2 := by
        rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : (2 ^ (n / 2 + 1)) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hcon 2
      have h3 : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk2
      omega
    · rw [Finset.mem_range]
      have h1 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp2 k
      have h2 : 2 ^ k < 2 ^ n := lt_of_le_of_lt h1 hmr
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
      omega
  have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at hc
  have : ((((range (2 ^ n)).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)).card : ℕ) : ℝ) ≤
      ((2 ^ (n / 2 + 1) * (n + 1) : ℕ) : ℝ) := by exact_mod_cast hc
  push_cast at this
  exact this

/-- `|Λ(m)/log m - 1_{prime}(m)| ≤ 1_{proper prime power}(m)`. -/
lemma vm_div_log_sub (m : ℕ) :
    |ArithmeticFunction.vonMangoldt m / Real.log m - (if m.Prime then 1 else 0)| ≤
      (if IsPrimePow m ∧ ¬ m.Prime then 1 else 0) := by
  by_cases hp : m.Prime
  · have hlog : Real.log m ≠ 0 := by
      have : (1 : ℝ) < m := by exact_mod_cast hp.one_lt
      exact (Real.log_pos this).ne'
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp, div_self hlog, ite_eq_left hp]
    simp [hp]
  · rw [ite_eq_right hp]
    by_cases hpp : IsPrimePow m
    · rw [ite_eq_left ⟨hpp, hp⟩, sub_zero]
      have hm2 : 2 ≤ m := hpp.two_le
      have hlogpos : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm2)
      have h0 : 0 ≤ ArithmeticFunction.vonMangoldt m := ArithmeticFunction.vonMangoldt_nonneg
      have h1 : ArithmeticFunction.vonMangoldt m ≤ Real.log m := ArithmeticFunction.vonMangoldt_le_log
      rw [abs_of_nonneg (div_nonneg h0 hlogpos.le), div_le_one hlogpos]
      exact h1
    · rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_right hpp]
      simp [hpp]

/-! ## Elementary growth estimates -/

lemma Z_le_four_n {n : ℕ} (hn : 1 ≤ n) : Z n ≤ 4 * (n : ℝ) := by
  unfold Z
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 * (n : ℝ)) := by
    have h1 : Real.log 2 ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
    linarith [Real.log_two_gt_d9]
  have hden : (1 / 4 : ℝ) ≤ Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ) := by
    have h1 : (1 / 2 : ℝ) ^ (7 / 4 : ℝ) ≤ Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hlog_ge (by norm_num)
    have h2 : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ (7 / 4 : ℝ) := by
      have : (1 / 2 : ℝ) ^ (2 : ℝ) ≤ (1 / 2 : ℝ) ^ (7 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (1 / 2 : ℝ) ^ (7 / 4 : ℝ) := this
    linarith
  have hnum : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) := by
    calc (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
      _ = (n : ℝ) := Real.rpow_one _
  calc (n : ℝ) ^ (1 / 4 : ℝ) / Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ)
      ≤ (n : ℝ) / (1 / 4 : ℝ) := div_le_div₀ (by linarith) hnum (by norm_num) hden
    _ = 4 * (n : ℝ) := by ring

lemma two_pow_eq_exp (k : ℕ) : (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := by
  rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]

/-- `x^k ≤ k! e^{a x} / a^k` for `x ≥ 0`, `a > 0`. -/
lemma pow_le_exp {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (k : ℕ) :
    x ^ k ≤ (k.factorial / a ^ k) * Real.exp (a * x) := by
  have h := Real.pow_div_factorial_le_exp (a * x) (by positivity) k
  rw [mul_pow, div_le_iff₀ (by positivity)] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [h]

/-- Absorbing the trivially bounded pieces of clause 1. -/
lemma small_absorb : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 2 ≤ n →
    ((n : ℝ) + 1) * (2 : ℝ) ^ (n / 2 + 1) + 3 * ((2 : ℝ) ^ (n / 2) + 3) ≤
      K * ((2 : ℝ) ^ n / Real.log ((2 : ℝ) ^ n)) * Real.exp (-(1 / 16) * Z n) := by
  set r : ℝ := Real.log 2 / 2 - 1 / 4 with hr
  have hr0 : 0 < r := by rw [hr]; linarith [Real.log_two_gt_d9]
  refine ⟨16 * (2 / r ^ 2), by positivity, ?_⟩
  intro n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  set t : ℝ := (2 : ℝ) ^ (n / 2) with ht
  have ht1 : 1 ≤ t := one_le_pow₀ (by norm_num)
  -- LHS ≤ 16 n t
  have hL : ((n : ℝ) + 1) * (2 : ℝ) ^ (n / 2 + 1) + 3 * (t + 3) ≤ 16 * n * t := by
    rw [pow_succ, ← ht]; nlinarith
  -- RHS
  have hlogN : Real.log ((2 : ℝ) ^ n) = n * Real.log 2 := by rw [Real.log_pow]
  have hZ := Z_le_four_n (show 1 ≤ n by omega)
  have hexp : Real.exp (-(n : ℝ) / 4) ≤ Real.exp (-(1 / 16) * Z n) :=
    Real.exp_le_exp.mpr (by linarith)
  -- 16 n² t e^{n/4} ≤ K' 2^n
  have htexp : t ≤ Real.exp ((n : ℝ) / 2 * Real.log 2) := by
    rw [ht, two_pow_eq_exp]
    apply Real.exp_le_exp.mpr
    have : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      rw [le_div_iff₀ (by norm_num)]
      have : (n / 2) * 2 ≤ n := Nat.div_mul_le_self n 2
      exact_mod_cast this
    nlinarith
  have hpow := pow_le_exp hr0 (by positivity : (0 : ℝ) ≤ n) 2
  have hfac : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
  rw [hfac] at hpow
  have key : (n : ℝ) * t * Real.exp ((n : ℝ) / 4) ≤ (2 / r ^ 2) * ((2 : ℝ) ^ n / n) := by
    have h2n : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := two_pow_eq_exp n
    rw [h2n, mul_div_assoc', le_div_iff₀ (by linarith)]
    have e1 : Real.exp ((n : ℝ) / 2 * Real.log 2) * Real.exp ((n : ℝ) / 4) * Real.exp (r * n) =
        Real.exp (n * Real.log 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hr]; ring
    calc (n : ℝ) * t * Real.exp ((n : ℝ) / 4) * n
        = (n : ℝ) ^ 2 * (t * Real.exp ((n : ℝ) / 4)) := by ring
      _ ≤ (2 / r ^ 2 * Real.exp (r * n)) * (Real.exp ((n : ℝ) / 2 * Real.log 2) * Real.exp ((n : ℝ) / 4)) :=
          mul_le_mul hpow (mul_le_mul_of_nonneg_right htexp (by positivity)) (by positivity)
            (by positivity)
      _ = 2 / r ^ 2 * Real.exp (n * Real.log 2) := by rw [← e1]; ring
  rw [hlogN]
  have hpos : 0 < (n : ℝ) * Real.log 2 := by positivity
  calc ((n : ℝ) + 1) * (2 : ℝ) ^ (n / 2 + 1) + 3 * (t + 3) ≤ 16 * n * t := hL
    _ = 16 * ((n : ℝ) * t * Real.exp ((n : ℝ) / 4)) * Real.exp (-(n : ℝ) / 4) := by
        have : Real.exp ((n : ℝ) / 4) * Real.exp (-(n : ℝ) / 4) = 1 := by
          rw [← Real.exp_add]; simp [neg_div]
        calc 16 * (n : ℝ) * t = 16 * (n : ℝ) * t * (Real.exp ((n : ℝ) / 4) * Real.exp (-(n : ℝ) / 4)) := by
              rw [this, mul_one]
          _ = _ := by ring
    _ ≤ 16 * ((2 / r ^ 2) * ((2 : ℝ) ^ n / n)) * Real.exp (-(n : ℝ) / 4) := by gcongr
    _ ≤ 16 * (2 / r ^ 2) * ((2 : ℝ) ^ n / (n * Real.log 2)) * Real.exp (-(1 / 16) * Z n) := by
        have h3 : (2 : ℝ) ^ n / n ≤ (2 : ℝ) ^ n / (n * Real.log 2) := by
          apply div_le_div_of_nonneg_left (by positivity) hpos
          nlinarith
        calc 16 * ((2 / r ^ 2) * ((2 : ℝ) ^ n / n)) * Real.exp (-(n : ℝ) / 4)
            = 16 * (2 / r ^ 2) * ((2 : ℝ) ^ n / n) * Real.exp (-(n : ℝ) / 4) := by ring
          _ ≤ _ := by gcongr

/-! ## Clause 1 of part (ii) -/

/-- Real coefficient of the clause-1 difference. -/
def kap (m : ℕ) : ℝ :=
  (if m.Prime then 1 else 0) - (if m % 2 = 1 ∧ 3 ≤ m then 2 / Real.log m else 0)

lemma clause1_rewrite {n : ℕ} (P : Phase n) (L U : ℕ) :
    ∑ p ∈ (range (2 ^ n)).filter (fun p => p.Prime ∧ L ≤ p ∧ p < U), phaseAt P p -
      2 * ∑ m ∈ (range (2 ^ n)).filter (fun m => m % 2 = 1 ∧ 3 ≤ m ∧ L ≤ m ∧ m < U),
        phaseAt P m / ((Real.log (m : ℝ) : ℝ) : ℂ) =
    ∑ m ∈ range (2 ^ n), (if L ≤ m ∧ m < U then ((kap m : ℝ) : ℂ) * phaseAt P m else 0) := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold kap
  by_cases hI : L ≤ m ∧ m < U
  · rw [ite_eq_left hI]
    by_cases hp : m.Prime <;> by_cases ho : m % 2 = 1 ∧ 3 ≤ m <;>
      simp [hp, ho, hI] <;> push_cast <;> ring
  · rw [ite_eq_right hI]
    have h1 : ¬ (m.Prime ∧ L ≤ m ∧ m < U) := fun h => hI ⟨h.2.1, h.2.2⟩
    have h2 : ¬ (m % 2 = 1 ∧ 3 ≤ m ∧ L ≤ m ∧ m < U) := fun h => hI ⟨h.2.2.1, h.2.2.2⟩
    simp [h1, h2]

lemma filter_Ico_eq (N L U a x : ℕ) :
    (Ico a x).filter (fun m => m < N ∧ L ≤ m ∧ m < U) =
      (range N).filter (fun m => max L a ≤ m ∧ m < min U x) := by
  ext m; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]; omega

/-- **Clause 1 of v4.3 `thm:main`(ii)** from part (i). -/
theorem clause1 (h : thm_main) (d : ℕ) (hd : 1 ≤ d) :
    ∃ c' C' : ℝ, 0 < c' ∧ 0 < C' ∧ ∀ n : ℕ, 2 ≤ n → ∀ P : Phase n, degreeLE d P → ∀ L U : ℕ,
      ‖∑ p ∈ (range (2 ^ n)).filter (fun p => p.Prime ∧ L ≤ p ∧ p < U), phaseAt P p -
        2 * ∑ m ∈ (range (2 ^ n)).filter (fun m => m % 2 = 1 ∧ 3 ≤ m ∧ L ≤ m ∧ m < U),
          phaseAt P m / ((Real.log (m : ℝ) : ℝ) : ℂ)‖ ≤
        C' * ((2 : ℝ) ^ n / Real.log ((2 : ℝ) ^ n)) * Real.exp (-c' * Z n) := by
  obtain ⟨c, C, hc, hC, hg⟩ := global_bound h d hd
  obtain ⟨K, hK, hKb⟩ := small_absorb
  refine ⟨min c (1 / 16), 4 * C + K, lt_min hc (by norm_num), by positivity, ?_⟩
  intro n hn P hP L U
  rw [clause1_rewrite]
  set N : ℕ := 2 ^ n with hN
  set s : ℕ := max (2 ^ (n / 2)) 3 with hs
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs3 : 3 ≤ s := le_max_right _ _
  have hsN : s ≤ N := by
    rw [hs, hN]
    apply max_le (Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _))
    calc 3 ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hZ0 : 0 ≤ Z n := ThmMainV43.Z_nonneg (by omega)
  -- the summand
  set g : ℕ → ℂ := fun m => if L ≤ m ∧ m < U then ((kap m : ℝ) : ℂ) * phaseAt P m else 0 with hgdef
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive g (Nat.zero_le s) hsN]
  -- low part
  have hlow : ‖∑ m ∈ Ico 0 s, g m‖ ≤ 3 * ((2 : ℝ) ^ (n / 2) + 3) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ m ∈ Ico 0 s, ‖g m‖ ≤ 3 := by
      intro m _
      simp only [hgdef]
      split_ifs
      · rw [norm_mul, norm_phaseAt, mul_one, Complex.norm_real, Real.norm_eq_abs]
        unfold kap
        have hlog3 : 1 ≤ Real.log 3 := by
          rw [Real.le_log_iff_exp_le (by norm_num)]; linarith [Real.exp_one_lt_d9]
        split_ifs with h1 h2 h2
        · have hm : (3 : ℝ) ≤ m := by exact_mod_cast h2.2
          have hlm : 1 ≤ Real.log m := hlog3.trans (Real.log_le_log (by norm_num) hm)
          have : 0 ≤ 2 / Real.log m := by positivity
          have : 2 / Real.log m ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
          rw [abs_le]; constructor <;> linarith
        · norm_num
        · have hm : (3 : ℝ) ≤ m := by exact_mod_cast h2.2
          have hlm : 1 ≤ Real.log m := hlog3.trans (Real.log_le_log (by norm_num) hm)
          have : 0 ≤ 2 / Real.log m := by positivity
          have : 2 / Real.log m ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
          rw [abs_le]; constructor <;> linarith
        · norm_num
      · simp
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.sub_zero]
    have : (s : ℝ) ≤ (2 : ℝ) ^ (n / 2) + 3 := by
      rw [hs]; push_cast
      exact max_le (by linarith) (by have : (0 : ℝ) ≤ 2 ^ (n / 2) := by positivity
                                     linarith)
    linarith
  -- high part: decomposition
  set a : ℕ → ℂ := fun m =>
    if m < N ∧ L ≤ m ∧ m < U then ((wD m : ℝ) : ℂ) * phaseAt P m else 0 with hadef
  set f : ℕ → ℝ := fun m => 1 / Real.log m with hfdef
  set b : ℕ → ℂ := fun m => if L ≤ m ∧ m < U then
      (((ArithmeticFunction.vonMangoldt m / Real.log m - (if m.Prime then 1 else 0) : ℝ)) : ℂ) *
        phaseAt P m else 0 with hbdef
  have hsplit : ∑ m ∈ Ico s N, g m = ∑ m ∈ Ico s N, a m * (f m : ℂ) - ∑ m ∈ Ico s N, b m := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
    have hm3 : 3 ≤ m := le_trans hs3 hm1
    have hlog : Real.log m ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1 < m by omega))).ne'
    simp only [hgdef, hadef, hbdef, hfdef]
    by_cases hI : L ≤ m ∧ m < U
    · rw [ite_eq_left hI, ite_eq_left ⟨hm2, hI⟩, ite_eq_left hI]
      unfold kap wD
      by_cases hp : m.Prime <;> by_cases ho : m % 2 = 1 <;>
        simp [hp, ho, hm3] <;> push_cast <;> field_simp <;> ring
    · rw [ite_eq_right hI, ite_eq_right (fun h => hI h.2), ite_eq_right hI]; simp
  -- Abel bound
  have hA : ∀ x, s ≤ x → x ≤ N → ‖∑ m ∈ Ico s x, a m‖ ≤ C * (2 : ℝ) ^ n * Real.exp (-c * Z n) := by
    intro x _ _
    have e : ∑ m ∈ Ico s x, a m = ∑ m ∈ (range (2 ^ n)).filter
        (fun m => max L s ≤ m ∧ m < min U x), ((wD m : ℝ) : ℂ) * phaseAt P m := by
      simp only [hadef]
      rw [← Finset.sum_filter, filter_Ico_eq]
    rw [e]
    exact hg n (by omega) P hP (max L s) (min U x)
  have hfmono : ∀ m, s ≤ m → m < N → f (m + 1) ≤ f m := by
    intro m hm _
    simp only [hfdef]
    have h1 : 0 < Real.log m := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
    apply one_div_le_one_div_of_le h1
    exact Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) (by push_cast; linarith)
  have hfN : 0 ≤ f N := by
    simp only [hfdef]; exact one_div_nonneg.mpr (Real.log_nonneg (by exact_mod_cast Nat.one_le_two_pow))
  have habel := abel_bound a f s N hsN hfmono hfN _ hA
  -- 1/log s ≤ 4/(n log 2)
  have hfs : f s ≤ 4 / ((n : ℝ) * Real.log 2) := by
    simp only [hfdef]
    have h1 : (n : ℝ) * Real.log 2 / 4 ≤ Real.log s := by
      have hsge : (2 : ℝ) ^ (n / 2) ≤ s := by rw [hs]; push_cast; exact le_max_left _ _
      have h2 : Real.log ((2 : ℝ) ^ (n / 2)) ≤ Real.log s := Real.log_le_log (by positivity) hsge
      rw [Real.log_pow] at h2
      have h3 : (n : ℝ) / 4 ≤ ((n / 2 : ℕ) : ℝ) := by
        have : n ≤ 4 * (n / 2) := by omega
        have : (n : ℝ) ≤ 4 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      nlinarith
    have hnl0 : (0 : ℝ) < (n : ℝ) * Real.log 2 := by
      have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      positivity
    rw [div_le_div_iff₀ (by linarith) hnl0]
    linarith
  -- proper prime powers
  have hbb : ‖∑ m ∈ Ico s N, b m‖ ≤ (2 : ℝ) ^ (n / 2 + 1) * ((n : ℝ) + 1) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ m ∈ Ico s N, ‖b m‖ ≤ if IsPrimePow m ∧ ¬ m.Prime then 1 else 0 := by
      intro m _
      simp only [hbdef]
      by_cases hI : L ≤ m ∧ m < U
      · rw [ite_eq_left hI, norm_mul, norm_phaseAt, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact vm_div_log_sub m
      · rw [ite_eq_right hI, norm_zero]; split_ifs <;> norm_num
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine le_trans ?_ (ppow_count n)
    exact_mod_cast Finset.card_le_card (fun m hm => by
      obtain ⟨hm1, hm2⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_Ico.mp hm1).2, hm2⟩)
  -- assemble
  have hsm := hKb n hn
  have hlogN : Real.log ((2 : ℝ) ^ n) = n * Real.log 2 := by rw [Real.log_pow]
  have hnl : (0 : ℝ) < n * Real.log 2 := by
    have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    positivity
  have he1 : Real.exp (-c * Z n) ≤ Real.exp (-min c (1 / 16) * Z n) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left c (1 / 16)])
  have he2 : Real.exp (-(1 / 16) * Z n) ≤ Real.exp (-min c (1 / 16) * Z n) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right c (1 / 16)])
  have hmain : ‖∑ m ∈ Ico s N, a m * (f m : ℂ)‖ ≤
      4 * C * ((2 : ℝ) ^ n / Real.log ((2 : ℝ) ^ n)) * Real.exp (-min c (1 / 16) * Z n) := by
    refine habel.trans ?_
    rw [hlogN]
    calc C * (2 : ℝ) ^ n * Real.exp (-c * Z n) * f s
        ≤ C * (2 : ℝ) ^ n * Real.exp (-c * Z n) * (4 / ((n : ℝ) * Real.log 2)) :=
          mul_le_mul_of_nonneg_left hfs (by positivity)
      _ = 4 * C * ((2 : ℝ) ^ n / (n * Real.log 2)) * Real.exp (-c * Z n) := by ring
      _ ≤ _ := by gcongr
  calc ‖∑ m ∈ Ico 0 s, g m + ∑ m ∈ Ico s N, g m‖
      ≤ ‖∑ m ∈ Ico 0 s, g m‖ + (‖∑ m ∈ Ico s N, a m * (f m : ℂ)‖ + ‖∑ m ∈ Ico s N, b m‖) := by
        rw [hsplit]
        exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
    _ ≤ 3 * ((2 : ℝ) ^ (n / 2) + 3) + (4 * C * ((2 : ℝ) ^ n / Real.log ((2 : ℝ) ^ n)) *
          Real.exp (-min c (1 / 16) * Z n) + (2 : ℝ) ^ (n / 2 + 1) * ((n : ℝ) + 1)) := by
        gcongr
    _ ≤ 4 * C * ((2 : ℝ) ^ n / Real.log ((2 : ℝ) ^ n)) * Real.exp (-min c (1 / 16) * Z n) +
          K * ((2 : ℝ) ^ n / Real.log ((2 : ℝ) ^ n)) * Real.exp (-(1 / 16) * Z n) := by
        nlinarith [hsm]
    _ ≤ (4 * C + K) * ((2 : ℝ) ^ n / Real.log ((2 : ℝ) ^ n)) * Real.exp (-min c (1 / 16) * Z n) := by
        have hq : 0 ≤ K * ((2 : ℝ) ^ n / Real.log ((2 : ℝ) ^ n)) := by rw [hlogN]; positivity
        nlinarith [mul_le_mul_of_nonneg_left he2 hq]

/-! ## Helpers for clause 2 -/

lemma degreeLE_const (j : ℕ) : ∀ {n : ℕ} (c : AddCircle (1 : ℝ)), degreeLE j (fun _ : Word n => c) := by
  induction j with
  | zero => intro n c x y; rfl
  | succ j ih => intro n c h; exact ih (c - c)

lemma phaseAt_zero {n : ℕ} (m : ℕ) : phaseAt (fun _ : Word n => (0 : AddCircle (1 : ℝ))) m = 1 := by
  unfold phaseAt phaseVal; simp

lemma card_odd_range (k : ℕ) : ((range (2 * k)).filter (fun m => m % 2 = 1)).card = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.range_add_one, Finset.range_add_one,
      Finset.filter_insert, Finset.filter_insert]
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h2 : ¬ (2 * k) % 2 = 1 := by omega
    rw [ite_eq_left h1, ite_eq_right h2, Finset.card_insert_of_notMem (by simp), ih]

/-- `n e^{-a Z(n)}` is bounded, for each `a > 0`. -/
lemma n_exp_Z (a : ℝ) (ha : 0 < a) : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
    (n : ℝ) * Real.exp (-a * Z n) ≤ K := by
  obtain ⟨Kb, hKb, hb⟩ := D40Bridge.scale_lower (β := 1 / 8) (by norm_num)
  set b : ℝ := a / Kb with hbdef
  have hb0 : 0 < b := by positivity
  refine ⟨(Nat.factorial 8 : ℝ) / b ^ 8, by positivity, ?_⟩
  intro n hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set x : ℝ := (n : ℝ) ^ (1 / 8 : ℝ) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg hn0 _
  have hx8 : x ^ 8 = n := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
  have hZ : b * x ≤ a * Z n := by
    have := hb n hn
    rw [hbdef, div_mul_eq_mul_div, div_le_iff₀ hKb]
    nlinarith
  have hpow := pow_le_exp hb0 hx0 8
  rw [hx8] at hpow
  calc (n : ℝ) * Real.exp (-a * Z n) ≤ ((Nat.factorial 8 : ℝ) / b ^ 8 * Real.exp (b * x)) *
        Real.exp (-(b * x)) := by
        apply mul_le_mul hpow (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)
    _ = (Nat.factorial 8 : ℝ) / b ^ 8 := by
        rw [mul_assoc, ← Real.exp_add]; simp

/-- `n² 2^{⌊n/2⌋} ≤ K 2^n`. -/
lemma sq_halfpow : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, (n : ℝ) ^ 2 * (2 : ℝ) ^ (n / 2) ≤ K * (2 : ℝ) ^ n := by
  set r : ℝ := Real.log 2 / 2 with hr
  have hr0 : 0 < r := by rw [hr]; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  refine ⟨2 / r ^ 2, by positivity, fun n => ?_⟩
  have hpow := pow_le_exp hr0 (by positivity : (0 : ℝ) ≤ n) 2
  have hfac : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
  rw [hfac] at hpow
  have ht : (2 : ℝ) ^ (n / 2) ≤ Real.exp ((n : ℝ) / 2 * Real.log 2) := by
    rw [two_pow_eq_exp]
    apply Real.exp_le_exp.mpr
    have : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      rw [le_div_iff₀ (by norm_num)]
      have : (n / 2) * 2 ≤ n := Nat.div_mul_le_self n 2
      exact_mod_cast this
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    nlinarith
  have e : Real.exp (r * n) * Real.exp ((n : ℝ) / 2 * Real.log 2) = (2 : ℝ) ^ n := by
    rw [two_pow_eq_exp, ← Real.exp_add]; congr 1; rw [hr]; ring
  calc (n : ℝ) ^ 2 * (2 : ℝ) ^ (n / 2) ≤ (2 / r ^ 2 * Real.exp (r * n)) *
        Real.exp ((n : ℝ) / 2 * Real.log 2) := mul_le_mul hpow ht (by positivity) (by positivity)
    _ = 2 / r ^ 2 * (2 : ℝ) ^ n := by rw [← e]; ring

/-- `∑_{1 ≤ m ≤ N} log(N/m) ≤ N`. -/
lemma sum_log_ratio (N : ℕ) :
    ∑ m ∈ Ico 1 (N + 1), Real.log ((N : ℝ) / m) ≤ N := by
  have hlog : ∑ m ∈ Ico 1 (N + 1), Real.log ((N : ℝ) / m) =
      N * Real.log N - Real.log (N.factorial) := by
    have h1 : ∀ m ∈ Ico 1 (N + 1), Real.log ((N : ℝ) / m) = Real.log N - Real.log m := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
      have hN : 1 ≤ N := by have := (Finset.mem_Ico.mp hm).2; omega
      exact Real.log_div (by exact_mod_cast (show N ≠ 0 by omega))
        (by exact_mod_cast (show m ≠ 0 by omega))
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico,
      nsmul_eq_mul, ← Finset.prod_Ico_id_eq_factorial, Nat.cast_prod,
      Real.log_prod (fun m hm => by
        have := (Finset.mem_Ico.mp hm).1
        exact_mod_cast (show m ≠ 0 by omega))]
    simp
  rw [hlog]
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0; simp
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hpos
  have h := Real.pow_div_factorial_le_exp (N : ℝ) hNpos.le N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have h2 : Real.log ((N : ℝ) ^ N / N.factorial) ≤ N := by
    have := Real.log_le_log (by positivity) h
    rwa [Real.log_exp] at this
  rw [Real.log_div (by positivity) hf.ne', Real.log_pow] at h2
  linarith

/-- `∑_{3 ≤ m < 2^n} (1/log m - 1/log 2^n) ≤ K 2^n / n²`. -/
lemma E2_bound : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 2 ≤ n →
    ∑ m ∈ Ico (3 : ℕ) (2 ^ n), (1 / Real.log (m : ℝ) - 1 / Real.log ((2 : ℝ) ^ n)) ≤
      K * (2 : ℝ) ^ n / (n : ℝ) ^ 2 := by
  obtain ⟨K1, hK1, hsq⟩ := sq_halfpow
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨4 * K1 + 4 / Real.log 2 ^ 2, by positivity, ?_⟩
  intro n hn
  set N : ℕ := 2 ^ n with hN
  set s : ℕ := max (2 ^ (n / 2)) 3 with hs
  have hs3 : 3 ≤ s := le_max_right _ _
  have hsN : s ≤ N := by
    rw [hs, hN]
    apply max_le (Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _))
    calc 3 ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hNr : ((N : ℕ) : ℝ) = (2 : ℝ) ^ n := by rw [hN]; push_cast; rfl
  have hlogN : Real.log ((2 : ℝ) ^ n) = n * Real.log 2 := by rw [Real.log_pow]
  have hlog3 : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]; linarith [Real.exp_one_lt_d9]
  rw [← Finset.sum_Ico_consecutive _ hs3 hsN]
  -- low part
  have hlow : ∑ m ∈ Ico 3 s, (1 / Real.log m - 1 / Real.log ((2 : ℝ) ^ n)) ≤ (2 : ℝ) ^ (n / 2) + 3 := by
    have hterm : ∀ m ∈ Ico 3 s, (1 / Real.log m - 1 / Real.log ((2 : ℝ) ^ n)) ≤ 1 := by
      intro m hm
      have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Ico.mp hm).1
      have hlm : 1 ≤ Real.log m := hlog3.trans (Real.log_le_log (by norm_num) hm3)
      have : 0 ≤ 1 / Real.log ((2 : ℝ) ^ n) := by rw [hlogN]; positivity
      have : 1 / Real.log m ≤ 1 := by rw [div_le_one (by linarith)]; exact hlm
      linarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    have : ((s - 3 : ℕ) : ℝ) ≤ s := by exact_mod_cast Nat.sub_le s 3
    have h2 : (s : ℝ) ≤ (2 : ℝ) ^ (n / 2) + 3 := by
      rw [hs]; push_cast
      exact max_le (by linarith) (by have : (0 : ℝ) ≤ 2 ^ (n / 2) := by positivity
                                     linarith)
    linarith
  -- high part
  have hhigh : ∑ m ∈ Ico s N, (1 / Real.log m - 1 / Real.log ((2 : ℝ) ^ n)) ≤
      4 / (n * Real.log 2) ^ 2 * (2 : ℝ) ^ n := by
    have hls : ∀ m ∈ Ico s N, (n : ℝ) * Real.log 2 / 4 ≤ Real.log m := by
      intro m hm
      have hsm : s ≤ m := (Finset.mem_Ico.mp hm).1
      have hsge : (2 : ℝ) ^ (n / 2) ≤ m := by
        have : 2 ^ (n / 2) ≤ m := le_trans (le_max_left _ _) hsm
        exact_mod_cast this
      have h2 : Real.log ((2 : ℝ) ^ (n / 2)) ≤ Real.log m := Real.log_le_log (by positivity) hsge
      rw [Real.log_pow] at h2
      have h3 : (n : ℝ) / 4 ≤ ((n / 2 : ℕ) : ℝ) := by
        have : n ≤ 4 * (n / 2) := by omega
        have : (n : ℝ) ≤ 4 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      nlinarith
    have hterm : ∀ m ∈ Ico s N, (1 / Real.log m - 1 / Real.log ((2 : ℝ) ^ n)) ≤
        4 / (n * Real.log 2) ^ 2 * Real.log ((N : ℝ) / m) := by
      intro m hm
      have hlm := hls m hm
      have hm1 : 1 ≤ m := by have := (Finset.mem_Ico.mp hm).1; omega
      have hmN : m < N := (Finset.mem_Ico.mp hm).2
      have hlmpos : 0 < Real.log m := by
        have : (0 : ℝ) < n * Real.log 2 / 4 := by positivity
        linarith
      have hratio : Real.log ((N : ℝ) / m) = n * Real.log 2 - Real.log m := by
        rw [Real.log_div (by positivity) (by exact_mod_cast (show m ≠ 0 by omega)), hNr, hlogN]
      have hdiff0 : 0 ≤ n * Real.log 2 - Real.log m := by
        rw [← hratio]
        apply Real.log_nonneg
        rw [le_div_iff₀ (by exact_mod_cast (show 0 < m by omega))]
        simp only [one_mul]; exact_mod_cast hmN.le
      rw [hratio, hlogN]
      rw [div_sub_div _ _ hlmpos.ne' (by positivity)]
      rw [div_le_iff₀ (by positivity)]
      have key : 1 * (↑n * Real.log 2) - Real.log ↑m * 1 = (n * Real.log 2 - Real.log m) := by ring
      rw [key]
      have hprod : (n * Real.log 2) ^ 2 / 4 ≤ Real.log m * (n * Real.log 2) := by nlinarith
      calc n * Real.log 2 - Real.log m = 4 / (n * Real.log 2) ^ 2 * (n * Real.log 2 - Real.log m) *
            ((n * Real.log 2) ^ 2 / 4) := by field_simp
        _ ≤ 4 / (n * Real.log 2) ^ 2 * (n * Real.log 2 - Real.log m) * (Real.log m * (n * Real.log 2)) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hsub : ∑ m ∈ Ico s N, Real.log ((N : ℝ) / m) ≤ ∑ m ∈ Ico 1 (N + 1), Real.log ((N : ℝ) / m) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro m hm
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hm
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro m hm _
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hm
        apply Real.log_nonneg
        rw [le_div_iff₀ (by exact_mod_cast (show 0 < m by omega))]
        simp only [one_mul]; exact_mod_cast (show m ≤ N by omega)
    calc _ ≤ _ := hsub
      _ ≤ (N : ℝ) := sum_log_ratio N
      _ = _ := hNr
  -- combine
  have hq := hsq n
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hn2' : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ (n / 2) := one_le_pow₀ (by norm_num)
  rw [le_div_iff₀ hn2']
  have e : 4 / (n * Real.log 2) ^ 2 * (2 : ℝ) ^ n * (n : ℝ) ^ 2 = 4 / Real.log 2 ^ 2 * (2 : ℝ) ^ n := by
    field_simp
  have h3 : ((2 : ℝ) ^ (n / 2) + 3) * (n : ℝ) ^ 2 ≤ 4 * K1 * (2 : ℝ) ^ n := by nlinarith
  nlinarith [e, h3, hlow, hhigh]

/-! ## Clause 2 of part (ii) -/

/-- `‖Õ - (2/log N) O‖ ≤ 2/log N + 2 ∑_{3 ≤ m < N} (1/log m - 1/log N)`, uniformly in `P`. -/
lemma odd_log_compare {n : ℕ} (hn : 2 ≤ n) (P : Phase n) :
    ‖2 * ∑ m ∈ (range (2 ^ n)).filter (fun m => m % 2 = 1 ∧ 3 ≤ m ∧ 0 ≤ m ∧ m < 2 ^ n),
        phaseAt P m / ((Real.log (m : ℝ) : ℝ) : ℂ) -
      ((2 / Real.log ((2 : ℝ) ^ n) : ℝ) : ℂ) *
        ∑ m ∈ (range (2 ^ n)).filter (fun m => m % 2 = 1), phaseAt P m‖ ≤
      2 / Real.log ((2 : ℝ) ^ n) +
        2 * ∑ m ∈ Ico (3 : ℕ) (2 ^ n), (1 / Real.log (m : ℝ) - 1 / Real.log ((2 : ℝ) ^ n)) := by
  set ℓ : ℝ := Real.log ((2 : ℝ) ^ n) with hℓ
  have hℓpos : 0 < ℓ := by
    rw [hℓ, Real.log_pow]
    have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  have hN4 : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  set t : ℕ → ℂ := fun m =>
    (if m % 2 = 1 ∧ 3 ≤ m ∧ 0 ≤ m ∧ m < 2 ^ n then 2 * (phaseAt P m / ((Real.log (m : ℝ) : ℝ) : ℂ))
      else 0) - ((2 / ℓ : ℝ) : ℂ) * (if m % 2 = 1 then phaseAt P m else 0) with htdef
  have heq : 2 * ∑ m ∈ (range (2 ^ n)).filter (fun m => m % 2 = 1 ∧ 3 ≤ m ∧ 0 ≤ m ∧ m < 2 ^ n),
        phaseAt P m / ((Real.log (m : ℝ) : ℝ) : ℂ) -
      ((2 / ℓ : ℝ) : ℂ) * ∑ m ∈ (range (2 ^ n)).filter (fun m => m % 2 = 1), phaseAt P m =
      ∑ m ∈ range (2 ^ n), t m := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [htdef]
    split_ifs <;> simp
  rw [heq]
  set dd : ℕ → ℝ := fun m => (if m = 1 then 2 / ℓ else 0) +
    (if 3 ≤ m then 2 * (1 / Real.log (m : ℝ) - 1 / ℓ) else 0) with hdd
  have hterm : ∀ m ∈ range (2 ^ n), ‖t m‖ ≤ dd m := by
    intro m hm
    have hmN : m < 2 ^ n := Finset.mem_range.mp hm
    simp only [htdef, hdd]
    by_cases ho : m % 2 = 1
    · by_cases h3 : 3 ≤ m
      · have hlm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
        have hle : Real.log (m : ℝ) ≤ ℓ := by
          rw [hℓ]; apply Real.log_le_log (by positivity)
          exact_mod_cast hmN.le
        rw [ite_eq_left ⟨ho, h3, Nat.zero_le _, hmN⟩, ite_eq_left ho, ite_eq_right (by omega : ¬ m = 1),
          ite_eq_left h3, zero_add]
        have e : 2 * (phaseAt P m / ((Real.log (m : ℝ) : ℝ) : ℂ)) - ((2 / ℓ : ℝ) : ℂ) * phaseAt P m =
            ((2 * (1 / Real.log (m : ℝ) - 1 / ℓ) : ℝ) : ℂ) * phaseAt P m := by
          push_cast; ring
        rw [e, norm_mul, norm_phaseAt, mul_one, Complex.norm_real, Real.norm_eq_abs]
        apply le_of_eq; apply abs_of_nonneg
        have : 1 / ℓ ≤ 1 / Real.log (m : ℝ) := one_div_le_one_div_of_le hlm hle
        linarith
      · have hm1 : m = 1 := by omega
        rw [ite_eq_right (by omega), ite_eq_left ho, ite_eq_left hm1, ite_eq_right h3, add_zero,
          zero_sub, norm_neg, norm_mul, norm_phaseAt, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
    · rw [ite_eq_right (fun h => ho h.1), ite_eq_right ho]
      simp only [mul_zero, sub_zero, norm_zero]
      have h1 : 0 ≤ (if m = 1 then 2 / ℓ else 0) := by split_ifs <;> positivity
      have h2 : 0 ≤ (if 3 ≤ m then 2 * (1 / Real.log (m : ℝ) - 1 / ℓ) else (0 : ℝ)) := by
        split_ifs with h3
        · have hlm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
          have hle : Real.log (m : ℝ) ≤ ℓ := by
            rw [hℓ]; apply Real.log_le_log (by positivity)
            exact_mod_cast hmN.le
          have : 1 / ℓ ≤ 1 / Real.log (m : ℝ) := one_div_le_one_div_of_le hlm hle
          linarith
        · exact le_rfl
      linarith
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans (le_of_eq ?_))
  simp only [hdd]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (range (2 ^ n)) 1,
    ite_eq_left (Finset.mem_range.mpr (by omega)), ← Finset.sum_filter]
  have hf : (range (2 ^ n)).filter (fun m => 3 ≤ m) = Ico 3 (2 ^ n) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hf, ← Finset.mul_sum]

/-- **Clause 2 of v4.3 `thm:main`(ii)** from part (i). -/
theorem clause2 (h : thm_main) (d : ℕ) (hd : 1 ≤ d) :
    ∃ C'' : ℝ, 0 < C'' ∧ ∀ n : ℕ, 2 ≤ n → ∀ P : Phase n, degreeLE d P →
      ‖(∑ p ∈ (range (2 ^ n)).filter Nat.Prime, phaseAt P p) /
          (((range (2 ^ n)).filter Nat.Prime).card : ℂ) -
        (∑ m ∈ (range (2 ^ n)).filter (fun m => m % 2 = 1), phaseAt P m) / ((2 : ℂ) ^ (n - 1))‖ ≤
        C'' / Real.log ((2 : ℝ) ^ n) := by
  obtain ⟨c', C', hc', hC', h1⟩ := clause1 h d hd
  obtain ⟨Kz, hKz, hz⟩ := n_exp_Z c' hc'
  obtain ⟨K2, hK2, hE2⟩ := E2_bound
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C0 : ℝ := C' * Real.log 2 * Kz + 2 + 2 * K2 * Real.log 2 ^ 2 with hC0
  refine ⟨4 * C0, by positivity, ?_⟩
  intro n hn P hP
  set N : ℕ := 2 ^ n with hN
  set ℓ : ℝ := Real.log ((2 : ℝ) ^ n) with hℓ
  have hℓeq : ℓ = n * Real.log 2 := by rw [hℓ, Real.log_pow]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hℓpos : 0 < ℓ := by rw [hℓeq]; positivity
  set Nr : ℝ := (2 : ℝ) ^ n with hNr
  have hNrpos : 0 < Nr := by positivity
  -- clause 1 at `[0, N)` for a phase `Q`
  have hfp : (range N).filter (fun p => p.Prime ∧ 0 ≤ p ∧ p < N) = (range N).filter Nat.Prime := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range]; constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2, Nat.zero_le _, h1⟩
  set E1 : ℝ := C' * (Nr / ℓ) * Real.exp (-c' * Z n) with hE1
  set E2 : ℝ := 2 / ℓ + 2 * ∑ m ∈ Ico (3 : ℕ) (2 ^ n), (1 / Real.log (m : ℝ) - 1 / ℓ) with hE2d
  set Ot : Phase n → ℂ := fun Q => 2 * ∑ m ∈ (range (2 ^ n)).filter
      (fun m => m % 2 = 1 ∧ 3 ≤ m ∧ 0 ≤ m ∧ m < 2 ^ n), phaseAt Q m / ((Real.log (m : ℝ) : ℝ) : ℂ)
    with hOt
  set Sp : Phase n → ℂ := fun Q => ∑ p ∈ (range N).filter Nat.Prime, phaseAt Q p with hSp
  set Od : Phase n → ℂ := fun Q => ∑ m ∈ (range N).filter (fun m => m % 2 = 1), phaseAt Q m with hOd
  have hc1 : ∀ Q : Phase n, degreeLE d Q → ‖Sp Q - Ot Q‖ ≤ E1 := by
    intro Q hQ
    have := h1 n hn Q hQ 0 N
    rw [hfp] at this
    exact this
  have hc2 : ∀ Q : Phase n, ‖Ot Q - ((2 / ℓ : ℝ) : ℂ) * Od Q‖ ≤ E2 := fun Q => odd_log_compare hn Q
  -- the zero phase
  set P0 : Phase n := fun _ => 0 with hP0
  have hP0d : degreeLE d P0 := degreeLE_const d 0
  set πc : ℕ := ((range N).filter Nat.Prime).card with hπ
  have hSp0 : Sp P0 = (πc : ℂ) := by
    simp only [hSp, hP0, phaseAt_zero, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
  have hcardodd : ((range N).filter (fun m => m % 2 = 1)).card = 2 ^ (n - 1) := by
    have : N = 2 * 2 ^ (n - 1) := by
      rw [hN, ← pow_succ']; congr 1; omega
    rw [this, card_odd_range]
  have hOd0 : Od P0 = ((2 : ℝ) ^ (n - 1) : ℝ) := by
    simp only [hOd, hP0, phaseAt_zero, Finset.sum_const, nsmul_eq_mul, mul_one, hcardodd]
    push_cast; rfl
  set A0 : ℝ := Nr / ℓ with hA0
  have hA0pos : 0 < A0 := by positivity
  have hA0eq : (2 / ℓ) * (2 : ℝ) ^ (n - 1) = A0 := by
    rw [hA0, hNr]
    have : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
    rw [this]; ring
  set E : ℝ := E1 + E2 with hEd
  -- R and R0
  set A : ℂ := ((2 / ℓ : ℝ) : ℂ) * Od P with hA
  set R : ℂ := Sp P - A with hR
  have hRle : ‖R‖ ≤ E := by
    have : R = (Sp P - Ot P) + (Ot P - A) := by rw [hR]; ring
    rw [this]; exact (norm_add_le _ _).trans (add_le_add (hc1 P hP) (hc2 P))
  set R0 : ℂ := (πc : ℂ) - (A0 : ℂ) with hR0
  have hR0le : ‖R0‖ ≤ E := by
    have e : R0 = (Sp P0 - Ot P0) + (Ot P0 - ((2 / ℓ : ℝ) : ℂ) * Od P0) := by
      rw [hR0, hSp0, hOd0, ← hA0eq]; push_cast; ring
    rw [e]; exact (norm_add_le _ _).trans (add_le_add (hc1 P0 hP0d) (hc2 P0))
  -- |O| ≤ 2^{n-1}, |A| ≤ A0
  have hOdle : ‖Od P‖ ≤ (2 : ℝ) ^ (n - 1) := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_phaseAt, Finset.sum_const, nsmul_eq_mul, mul_one, hcardodd]
    push_cast; rfl
  have hAle : ‖A‖ ≤ A0 := by
    rw [hA, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), ← hA0eq]
    exact mul_le_mul_of_nonneg_left hOdle (by positivity)
  have hSple : ‖Sp P‖ ≤ πc := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_phaseAt, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
  -- the difference
  set Df : ℂ := Sp P / (πc : ℂ) - Od P / ((2 : ℂ) ^ (n - 1)) with hDf
  have htriv : ‖Df‖ ≤ 2 := by
    have e1 : ‖Sp P / (πc : ℂ)‖ ≤ 1 := by
      rcases Nat.eq_zero_or_pos πc with h0 | hpos
      · rw [h0]; simp
      · rw [norm_div, Complex.norm_natCast, div_le_one (by exact_mod_cast hpos)]; exact hSple
    have e2 : ‖Od P / ((2 : ℂ) ^ (n - 1))‖ ≤ 1 := by
      rw [norm_div, norm_pow, Complex.norm_ofNat, div_le_one (by positivity)]; exact hOdle
    calc ‖Df‖ ≤ ‖Sp P / (πc : ℂ)‖ + ‖Od P / ((2 : ℂ) ^ (n - 1))‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith
  have hmain : ‖Df‖ ≤ 4 * E / A0 := by
    by_cases hEs : E ≤ A0 / 2
    · -- π ≥ A0/2
      have hπge : A0 / 2 ≤ (πc : ℝ) := by
        have : |(πc : ℝ) - A0| ≤ E := by
          have := hR0le; rw [hR0] at this
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs] at this
          exact this
        have := (abs_le.mp this).1; linarith
      have hπpos : (0 : ℝ) < πc := by linarith
      have hπc : (πc : ℂ) ≠ 0 := by exact_mod_cast hπpos.ne'
      have hA0c : (A0 : ℂ) ≠ 0 := by exact_mod_cast hA0pos.ne'
      have hℓc : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓpos.ne'
      have hOdA : Od P / ((2 : ℂ) ^ (n - 1)) = A / (A0 : ℂ) := by
        rw [hA, ← hA0eq]; push_cast
        field_simp
      have hDf' : Df = (R * (A0 : ℂ) - A * R0) / ((πc : ℂ) * (A0 : ℂ)) := by
        rw [hDf, hOdA, hR, hR0]; field_simp; ring
      rw [hDf', norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hA0pos, div_le_div_iff₀ (by positivity) hA0pos]
      have h0E : 0 ≤ E := (norm_nonneg _).trans hRle
      have hnum : ‖R * (A0 : ℂ) - A * R0‖ ≤ 2 * E * A0 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA0pos]
        have h1 := mul_le_mul_of_nonneg_right hRle hA0pos.le
        have h2 := mul_le_mul hAle hR0le (norm_nonneg _) hA0pos.le
        linarith
      calc ‖R * (A0 : ℂ) - A * R0‖ * A0 ≤ (2 * E * A0) * A0 :=
            mul_le_mul_of_nonneg_right hnum hA0pos.le
        _ = 4 * E * ((A0 / 2) * A0) := by ring
        _ ≤ 4 * E * ((πc : ℝ) * A0) := by gcongr
    · push Not at hEs
      have : 2 ≤ 4 * E / A0 := by rw [le_div_iff₀ hA0pos]; linarith
      linarith
  -- 4E/A0 ≤ 4 C0/ℓ
  have hE1b : E1 / A0 ≤ (C' * Real.log 2 * Kz) / ℓ := by
    have hz' := hz n (by omega)
    have e : E1 / A0 = C' * Real.exp (-c' * Z n) := by
      rw [hE1, hA0]; field_simp
    rw [e, le_div_iff₀ hℓpos, hℓeq]
    have := mul_le_mul_of_nonneg_left hz' (by positivity : (0 : ℝ) ≤ C' * Real.log 2)
    calc C' * Real.exp (-c' * Z n) * (n * Real.log 2) =
        C' * Real.log 2 * (n * Real.exp (-c' * Z n)) := by ring
      _ ≤ _ := this
  have hE2b : E2 / A0 ≤ (2 + 2 * K2 * Real.log 2 ^ 2) / ℓ := by
    have hs : ∑ m ∈ Ico (3 : ℕ) (2 ^ n), (1 / Real.log (m : ℝ) - 1 / ℓ) ≤ K2 * Nr / (n : ℝ) ^ 2 :=
      hE2 n hn
    set S0 := ∑ m ∈ Ico (3 : ℕ) (2 ^ n), (1 / Real.log (m : ℝ) - 1 / ℓ) with hS0
    have hsl : S0 * ℓ ^ 2 ≤ K2 * Nr * Real.log 2 ^ 2 := by
      rw [hℓeq]
      calc S0 * (n * Real.log 2) ^ 2 ≤ (K2 * Nr / (n : ℝ) ^ 2) * (n * Real.log 2) ^ 2 :=
            mul_le_mul_of_nonneg_right hs (sq_nonneg _)
        _ = K2 * Nr * Real.log 2 ^ 2 := by field_simp
    have hℓN : ℓ ≤ Nr := by
      rw [hℓeq, hNr]
      have : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      have hnN : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
      nlinarith
    have e : E2 / A0 = (2 * ℓ + 2 * S0 * ℓ ^ 2) / (Nr * ℓ) := by
      rw [hE2d, hA0]; field_simp
    rw [e, div_le_div_iff₀ (by positivity) hℓpos]
    have h1 := mul_le_mul_of_nonneg_right hℓN hℓpos.le
    have h2 := mul_le_mul_of_nonneg_right hsl hℓpos.le
    nlinarith
  have hfin : 4 * E / A0 ≤ 4 * C0 / ℓ := by
    have e : 4 * E / A0 = 4 * (E1 / A0 + E2 / A0) := by rw [hEd]; ring
    have e2 : (C' * Real.log 2 * Kz) / ℓ + (2 + 2 * K2 * Real.log 2 ^ 2) / ℓ = C0 / ℓ := by
      rw [hC0]; ring
    have e3 : 4 * C0 / ℓ = 4 * (C0 / ℓ) := by ring
    rw [e, e3]
    linarith [add_le_add hE1b hE2b]
  exact hmain.trans hfin

end

end ThmMainParts

namespace ThmMainParts

/-- **v4.3 `thm:main`(ii) from part (i).** -/
theorem unweighted_of_thm_main (h : DigitSums.H1A.Spec.thm_main) (d : ℕ) (hd : 1 ≤ d) :
    ThmMainV43.unweighted d :=
  ⟨clause1 h d hd, clause2 h d hd⟩

end ThmMainParts

#print axioms ThmMainParts.unweighted_of_thm_main
