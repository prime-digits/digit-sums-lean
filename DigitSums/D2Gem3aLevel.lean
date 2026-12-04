import Mathlib
import DigitSums.D2BrunUpper
import DigitSums.D2Gem3aCore
import DigitSums.D2Gem3aResonant
import DigitSums.D2Gem3aLargeCase1
import DigitSums.D2Gem3aLarge

/-!
# Paper D2, Section `sec:gem3a-level` — Theorem `thm:gem3a-level` (L014 Follow-Up / L031)

Combines:
- Fourier representation (`D2Gem3aCore.abs_allOnesErr_le_integral`),
- Resonant region `|β| ≤ K √(log L / L)` (`D2Gem3aResonant.gem3a_resonant`),
- Non-resonant region `K √(log L / L) < |β| ≤ 1/2` (`D2Gem3aLarge.gem3a2_large` +
  Gaussian decay of `SL L β 0`),

to prove **`thm_gem3a_level : D2BrunUpper.ThmGem3aLevel`** unconditionally, and discharge
the `ThmGem3aLevel` hypothesis of `D2BrunUpper.lem_e47_weighted` in `lem_e47_weighted_uncond`.

All theorems are proved unconditionally with standard Mathlib axioms only.
-/

namespace DigitSums.D2Gem3aLevel

open scoped BigOperators
open Complex Real Finset
open DigitSums.D2BrunUpper DigitSums.D2Gem3aCore DigitSums.D2Gem3aResonant
open DigitSums.D2Gem3aLargeCase1 DigitSums.D2Gem3aLarge

/-! ## Section 1: Elementary helpers -/

lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] {s : Finset ι} {t : ι → Finset α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := by
      rw [← Finset.sum_union_inter]
      have hinter : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg (fun x _ => hf x)
      linarith
    linarith

lemma continuous_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Continuous (fun x => ∑ i ∈ s, f i x) :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = (fun x => f a x + ∑ i ∈ s, f i x) := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

lemma intervalIntegrable_sum_finset {ι : Type*} (s : Finset ι) (a b : ℝ) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    have h1 := hf c (Finset.mem_insert_self c s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun x => ∑ i ∈ insert c s, f i x) = (fun x => f c x + ∑ i ∈ s, f i x) := by
      ext x; exact Finset.sum_insert hc
    rw [heq]; exact h1.add h2

lemma integral_sum_finset {ι : Type*} (s : Finset ι) (a b : ℝ) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∑ i ∈ s, ∫ x in a..b, f i x) = ∫ x in a..b, ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    rw [Finset.sum_insert hc, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    have h1 : IntervalIntegrable (f c) MeasureTheory.volume a b := hf c (Finset.mem_insert_self c s)
    have h2 : IntervalIntegrable (fun x => ∑ i ∈ s, f i x) MeasureTheory.volume a b :=
      intervalIntegrable_sum_finset s a b f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [← intervalIntegral.integral_add h1 h2]
    apply intervalIntegral.integral_congr
    intro x _; exact (Finset.sum_insert hc).symm

/-- For `|β| ≤ 1/2`, `distInt β = |β|`. -/
lemma distInt_eq_abs_of_abs_le_half {β : ℝ} (hβ : |β| ≤ 1 / 2) :
    distInt β = |β| := by
  unfold distInt
  have hle : |β - (round β : ℝ)| ≤ |β - (0 : ℤ)| := by
    have h1 := abs_sub_round β
    by_cases h0 : round β = 0
    · rw [h0]
    · have habs : |β - (round β : ℝ)| ≤ 1 / 2 := abs_sub_round β
      have hrb : 1 ≤ |(round β : ℝ)| := by
        have : (1 : ℤ) ≤ |round β| := Int.one_le_abs h0
        exact_mod_cast this
      have htri := abs_sub_abs_le_abs_sub (round β : ℝ) β
      rw [abs_sub_comm] at htri
      have heq : |β| = 1 / 2 := by linarith
      simp only [Int.cast_zero, sub_zero, heq]
      exact habs
  have hge : |β - (0 : ℤ)| ≤ |β - (round β : ℝ)| := by
    by_cases h0 : round β = 0
    · rw [h0]
    · have hrb : 1 ≤ |(round β : ℝ)| := by
        have : (1 : ℤ) ≤ |round β| := Int.one_le_abs h0
        exact_mod_cast this
      have htri := abs_sub_abs_le_abs_sub (round β : ℝ) β
      rw [abs_sub_comm] at htri
      simp only [Int.cast_zero, sub_zero]
      linarith
  simp only [Int.cast_zero, sub_zero] at hle hge
  exact le_antisymm hle hge

/-- For `|β| ≤ 1/2`, `‖1 + ee β‖ ≤ 2 * exp (-2 * β ^ 2)`. -/
lemma norm_one_add_ee_le {β : ℝ} (hβ : |β| ≤ 1 / 2) :
    ‖1 + ee β‖ ≤ 2 * Real.exp (-2 * β ^ 2) := by
  have hnorm_sq : ‖1 + ee β‖ ^ 2 = 4 * (Real.cos (Real.pi * β)) ^ 2 := by
    have hee : ee β = Complex.ofReal (Real.cos (2 * Real.pi * β)) +
        Complex.ofReal (Real.sin (2 * Real.pi * β)) * Complex.I := by
      unfold ee
      have harg : (2 : ℂ) * ↑Real.pi * Complex.I * ↑β = ↑(2 * Real.pi * β) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I]
      rw [Complex.ofReal_cos, Complex.ofReal_sin]
    rw [hee, ← Complex.normSq_eq_norm_sq]
    have hre : (1 + (Complex.ofReal (Real.cos (2 * Real.pi * β)) +
        Complex.ofReal (Real.sin (2 * Real.pi * β)) * Complex.I)).re =
        1 + Real.cos (2 * Real.pi * β) := by
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    have him : (1 + (Complex.ofReal (Real.cos (2 * Real.pi * β)) +
        Complex.ofReal (Real.sin (2 * Real.pi * β)) * Complex.I)).im =
        Real.sin (2 * Real.pi * β) := by
      simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    rw [Complex.normSq_apply, hre, him]
    have hcs : (Real.cos (2 * Real.pi * β)) ^ 2 + (Real.sin (2 * Real.pi * β)) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have hcos2 : Real.cos (2 * Real.pi * β) = 2 * (Real.cos (Real.pi * β)) ^ 2 - 1 := by
      rw [show 2 * Real.pi * β = 2 * (Real.pi * β) by ring, Real.cos_two_mul]
    nlinarith
  have hsin_ge : 2 * |β| ≤ |Real.sin (Real.pi * β)| := by
    have h0 : 0 ≤ Real.pi * |β| := by positivity
    have hle : Real.pi * |β| ≤ Real.pi / 2 := by
      have := Real.pi_pos; nlinarith
    have hsin_mul := Real.mul_le_sin h0 hle
    have habs_sin : |Real.sin (Real.pi * β)| = Real.sin (Real.pi * |β|) := by
      rcases le_or_gt 0 β with hβ0 | hβ0
      · rw [abs_of_nonneg hβ0] at hle ⊢
        exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]))
      · rw [abs_of_neg hβ0] at hle ⊢
        have hsin_nn : 0 ≤ Real.sin (Real.pi * (-β)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        rw [mul_neg, Real.sin_neg] at hsin_nn ⊢
        rw [abs_of_nonpos (by linarith)]
    rw [habs_sin]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    calc 2 * |β| = 2 / Real.pi * (Real.pi * |β|) := by field_simp [hpi]
      _ ≤ Real.sin (Real.pi * |β|) := hsin_mul
  have hcos_sq : (Real.cos (Real.pi * β)) ^ 2 ≤ Real.exp (-4 * β ^ 2) := by
    have h1 : (Real.cos (Real.pi * β)) ^ 2 = 1 - (Real.sin (Real.pi * β)) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (Real.pi * β)]
    have h2 : 4 * β ^ 2 ≤ (Real.sin (Real.pi * β)) ^ 2 := by
      have hsq : (2 * |β|) ^ 2 ≤ |Real.sin (Real.pi * β)| ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsin_ge 2
      rw [mul_pow, sq_abs, sq_abs] at hsq
      linarith
    have h3 : 1 - 4 * β ^ 2 ≤ Real.exp (-4 * β ^ 2) := by
      linarith [Real.add_one_le_exp (-4 * β ^ 2)]
    linarith
  have hsq_le : ‖1 + ee β‖ ^ 2 ≤ (2 * Real.exp (-2 * β ^ 2)) ^ 2 := by
    rw [hnorm_sq, mul_pow, ← Real.exp_natCast_mul]
    have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [h4, show ((2 : ℕ) : ℝ) * (-2 * β ^ 2) = -4 * β ^ 2 by push_cast; ring]
    exact mul_le_mul_of_nonneg_left hcos_sq (by norm_num)
  nlinarith [norm_nonneg (1 + ee β), Real.exp_pos (-2 * β ^ 2)]

/-- For `|β| ≤ 1/2`, `‖SL L β 0‖ ≤ 2 ^ L * exp (-2 * β ^ 2 * L)`. -/
lemma norm_SL_zero_le {L : ℕ} {β : ℝ} (hβ : |β| ≤ 1 / 2) :
    ‖SL L β 0‖ ≤ (2 : ℝ) ^ L * Real.exp (-2 * β ^ 2 * (L : ℝ)) := by
  rw [SL_eq_prod]
  simp only [mul_zero, add_zero, Finset.prod_const, Finset.card_range, norm_pow]
  calc ‖1 + ee β‖ ^ L ≤ (2 * Real.exp (-2 * β ^ 2)) ^ L :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_one_add_ee_le hβ) L
    _ = (2 : ℝ) ^ L * (Real.exp (-2 * β ^ 2)) ^ L := mul_pow _ _ _
    _ = (2 : ℝ) ^ L * Real.exp (-2 * β ^ 2 * (L : ℝ)) := by
        rw [← Real.exp_natCast_mul]; ring_nf

/-- Dyadic harmonic sum bound: `∑ q ∈ (Icc 1 (2^Q)).filter Odd, (q : ℝ)⁻¹ ≤ Q + 1`. -/
lemma sum_inv_odd_le (Q : ℕ) :
    ∑ q ∈ (Finset.Icc (1 : ℕ) (2 ^ Q)).filter Odd, ((q : ℝ))⁻¹ ≤ (Q : ℝ) + 1 := by
  have hsub : (Finset.Icc (1 : ℕ) (2 ^ Q)).filter Odd ⊆
      (Finset.Icc (1 : ℕ) (Q + 1)).biUnion (fun κ => Finset.Ico (2 ^ (κ - 1) : ℕ) (2 * 2 ^ (κ - 1))) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hq2 : q ≤ 2 ^ Q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
    refine Finset.mem_biUnion.mpr ⟨Nat.log 2 q + 1, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, Finset.mem_Ico.mpr ⟨?_, ?_⟩⟩
    · have hlog : Nat.log 2 q ≤ Q := by
        have := Nat.log_mono_right (b := 2) hq2
        rwa [Nat.log_pow (by norm_num)] at this
      omega
    · simpa using Nat.pow_log_le_self 2 (by omega : q ≠ 0)
    · have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) q
      simpa [pow_succ'] using hlt
  calc ∑ q ∈ (Finset.Icc (1 : ℕ) (2 ^ Q)).filter Odd, ((q : ℝ))⁻¹
      ≤ ∑ q ∈ (Finset.Icc (1 : ℕ) (Q + 1)).biUnion
          (fun κ => Finset.Ico (2 ^ (κ - 1) : ℕ) (2 * 2 ^ (κ - 1))), ((q : ℝ))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ κ ∈ Finset.Icc (1 : ℕ) (Q + 1),
          ∑ q ∈ Finset.Ico (2 ^ (κ - 1) : ℕ) (2 * 2 ^ (κ - 1)), ((q : ℝ))⁻¹ :=
        sum_biUnion_le_of_nonneg (fun _ => by positivity)
    _ ≤ ∑ _κ ∈ Finset.Icc (1 : ℕ) (Q + 1), (1 : ℝ) := by
        apply Finset.sum_le_sum; intro κ _
        calc ∑ q ∈ Finset.Ico (2 ^ (κ - 1) : ℕ) (2 * 2 ^ (κ - 1)), ((q : ℝ))⁻¹
            ≤ ∑ _q ∈ Finset.Ico (2 ^ (κ - 1) : ℕ) (2 * 2 ^ (κ - 1)), (((2 ^ (κ - 1) : ℕ) : ℝ))⁻¹ := by
              apply Finset.sum_le_sum; intro q hq
              have hq_ge : 2 ^ (κ - 1) ≤ q := (Finset.mem_Ico.mp hq).1
              have hpos : (0 : ℝ) < ((2 ^ (κ - 1) : ℕ) : ℝ) := by positivity
              exact inv_anti₀ hpos (by exact_mod_cast hq_ge)
          _ = (((2 ^ (κ - 1) : ℕ) : ℝ)) * (((2 ^ (κ - 1) : ℕ) : ℝ))⁻¹ := by
              rw [Finset.sum_const, Nat.card_Ico, show 2 * 2 ^ (κ - 1) - 2 ^ (κ - 1) = 2 ^ (κ - 1) by omega,
                nsmul_eq_mul]
          _ = 1 := mul_inv_cancel₀ (by positivity)
    _ = (Q : ℝ) + 1 := by
        rw [Finset.sum_const, Nat.card_Icc, show Q + 1 + 1 - 1 = Q + 1 by omega, nsmul_eq_mul, mul_one]
        push_cast; ring

/-- Exponential decay `2 ^ (-c * L)` beats any polynomial `L ^ (-B)` for large `L`. -/
lemma exists_two_pow_le_rpow {c B : ℝ} (hc : 0 < c) (_hB : 0 < B) :
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → (2 : ℝ) ^ (-c * (L : ℝ)) ≤ (L : ℝ) ^ (-B) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlim : Filter.Tendsto (fun x : ℝ => x ^ B / Real.exp (c * Real.log 2 * x))
      Filter.atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (⌈B⌉₊)
    have hpos_a : 0 < c * Real.log 2 := mul_pos hc hlog2
    have h2 : Filter.Tendsto (fun x : ℝ => (c * Real.log 2 * x) ^ ⌈B⌉₊ * Real.exp (-(c * Real.log 2 * x)))
        Filter.atTop (nhds 0) :=
      h1.comp (Filter.Tendsto.const_mul_atTop hpos_a Filter.tendsto_id)
    have h3 : Filter.Tendsto (fun x : ℝ => ((c * Real.log 2) ^ ⌈B⌉₊)⁻¹ *
        ((c * Real.log 2 * x) ^ ⌈B⌉₊ * Real.exp (-(c * Real.log 2 * x))))
        Filter.atTop (nhds 0) := by
      simpa using h2.const_mul (((c * Real.log 2) ^ ⌈B⌉₊)⁻¹)
    refine squeeze_zero' ?_ ?_ h3
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      positivity
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      have hpow : x ^ B ≤ x ^ (⌈B⌉₊ : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx (Nat.le_ceil B)
      rw [Real.rpow_natCast] at hpow
      have hrew : ((c * Real.log 2) ^ ⌈B⌉₊)⁻¹ *
          ((c * Real.log 2 * x) ^ ⌈B⌉₊ * Real.exp (-(c * Real.log 2 * x))) =
          x ^ ⌈B⌉₊ / Real.exp (c * Real.log 2 * x) := by
        rw [mul_pow (c * Real.log 2) x, Real.exp_neg, div_eq_mul_inv]
        have hne : (c * Real.log 2) ^ ⌈B⌉₊ ≠ 0 := by positivity
        rw [← mul_assoc, inv_mul_cancel_left₀ hne]
      rw [hrew]
      exact div_le_div_of_nonneg_right hpow (Real.exp_pos _).le
  have hev := hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X, hX⟩ := hev
  refine ⟨max 2 ⌈X⌉₊, le_max_left _ _, fun L hL => ?_⟩
  have hLX : X ≤ (L : ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast (le_max_right 2 ⌈X⌉₊).trans hL)
  have hLpos : (0 : ℝ) < (L : ℝ) := by
    have : 2 ≤ L := (le_max_left 2 ⌈X⌉₊).trans hL
    positivity
  have hlt1 : (L : ℝ) ^ B / Real.exp (c * Real.log 2 * (L : ℝ)) < 1 := hX (L : ℝ) hLX
  rw [div_lt_one (Real.exp_pos _)] at hlt1
  have h2pow : (2 : ℝ) ^ (-c * (L : ℝ)) = (Real.exp (c * Real.log 2 * (L : ℝ)))⁻¹ := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg]
    congr 1; ring
  rw [h2pow, Real.rpow_neg hLpos.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hLpos B) hlt1.le

/-- Continuity of `β ↦ ‖Ebeta L β q a‖`. -/
lemma continuous_norm_Ebeta (L q a : ℕ) : Continuous (fun β : ℝ => ‖Ebeta L β q a‖) := by
  have hee_cont : ∀ c : ℝ, Continuous (fun β : ℝ => ee (β * c)) := fun c => by
    unfold ee
    exact Complex.continuous_exp.comp (by fun_prop)
  have hsum_cont : ∀ (S : Finset ℕ) (g : ℕ → ℝ → ℂ),
      (∀ x ∈ S, Continuous (g x)) → Continuous (fun β => ∑ x ∈ S, g x β) := by
    intro S g hg
    classical
    induction S using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert d t hd ih =>
      have h1 := hg d (Finset.mem_insert_self d t)
      have h2 := ih (fun x hx => hg x (Finset.mem_insert_of_mem hx))
      have heq : (fun β => ∑ x ∈ insert d t, g x β) = (fun β => g d β + ∑ x ∈ t, g x β) := by
        ext β; exact Finset.sum_insert hd
      rw [heq]; exact h1.add h2
  have h1 : Continuous (fun β : ℝ => ∑ x ∈ (Finset.range (2 ^ L)).filter (fun x => x % q = a % q),
      ee (β * (s x : ℝ))) :=
    hsum_cont _ _ (fun x _ => hee_cont (s x : ℝ))
  have h2 : Continuous (fun β : ℝ => ((q : ℂ)⁻¹ * SL L β 0)) := by
    unfold SL
    refine continuous_const.mul (hsum_cont _ _ (fun x _ => ?_))
    have hzero : (fun β : ℝ => D2Gem3aCore.ee (β * (s x : ℝ) + 0 * (x : ℝ))) =
        (fun β : ℝ => ee (β * (s x : ℝ))) := by ext β; simp only [zero_mul, add_zero]; rfl
    rw [hzero]; exact hee_cont (s x : ℝ)
  exact continuous_norm.comp (h1.sub h2)

/-! ## Section 2: Main Theorem `thm:gem3a-level` and Unconditional `lem:e47-weighted` -/

/-- **Paper D2 Theorem `thm:gem3a-level` (Unconditional)**:
Discharges `D2BrunUpper.ThmGem3aLevel` with zero unproved hypotheses. -/
theorem thm_gem3a_level : D2BrunUpper.ThmGem3aLevel := by
  intro θ A hθ0 hθ1 hA
  obtain ⟨c, C_l, hc_pos, hCl_pos, hlarge⟩ := gem3a2_large hθ0 hθ1
  set c₀ : ℝ := min c 2
  have hc₀_pos : 0 < c₀ := lt_min hc_pos (by norm_num)
  set K : ℝ := max 1 (Real.sqrt ((A + 3) / c₀))
  have hK_pos : 0 < K := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hcK2 : A + 3 ≤ c * K ^ 2 := by
    have h1 : Real.sqrt ((A + 3) / c₀) ≤ K := le_max_right _ _
    have h2 : (A + 3) / c₀ ≤ K ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have h3 : A + 3 ≤ K ^ 2 * c₀ := (div_le_iff₀ hc₀_pos).mp h2
    have h4 : c₀ * K ^ 2 ≤ c * K ^ 2 := mul_le_mul_of_nonneg_right (min_le_left c 2) (sq_nonneg K)
    linarith
  have h2K2 : A + 3 ≤ 2 * K ^ 2 := by
    have h1 : Real.sqrt ((A + 3) / c₀) ≤ K := le_max_right _ _
    have h2 : (A + 3) / c₀ ≤ K ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have h3 : A + 3 ≤ K ^ 2 * c₀ := (div_le_iff₀ hc₀_pos).mp h2
    have h4 : c₀ * K ^ 2 ≤ 2 * K ^ 2 := mul_le_mul_of_nonneg_right (min_le_right c 2) (sq_nonneg K)
    linarith
  obtain ⟨L₅, hL₅_ge2, hres⟩ := gem3a_resonant (θ := θ) (K := K) (A := A) hθ0 hθ1 hK_pos hA
  obtain ⟨L_exp, _hLexp_ge2, hexp_poly⟩ := exists_two_pow_le_rpow (c := c) (B := A + 3) hc_pos (by positivity)
  set L_const : ℕ := ⌈4 * C_l + 2⌉₊ + 2
  set L_big : ℕ := max (max L₅ L_exp) L_const
  have hLbig_ge2 : 2 ≤ L_big := hL₅_ge2.trans ((le_max_left L₅ L_exp).trans (le_max_left _ _))
  set C_final : ℝ := max 1 (2 * (2 : ℝ) ^ L_big * (L_big : ℝ) ^ A)
  refine ⟨C_final, by positivity, ?_⟩
  intro L k hL a
  set Q : ℕ := ⌊θ * (L : ℝ)⌋₊
  set S_q := (Finset.Icc (1 : ℕ) (2 ^ Q)).filter Odd
  by_cases hL_ge : L_big ≤ L
  · have hL5 : L₅ ≤ L := ((le_max_left L₅ L_exp).trans (le_max_left _ _)).trans hL_ge
    have hLexp : L_exp ≤ L := ((le_max_right L₅ L_exp).trans (le_max_left _ _)).trans hL_ge
    have hLconst : L_const ≤ L := (le_max_right _ _).trans hL_ge
    have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
    -- Step 1: Integral bound
    have hint_sum : ∑ q ∈ S_q, |allOnesErr L k q (a q)| ≤
        ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∑ q ∈ S_q, ‖Ebeta L β q (a q)‖ := by
      have h1 : ∑ q ∈ S_q, |allOnesErr L k q (a q)| ≤
          ∑ q ∈ S_q, ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖Ebeta L β q (a q)‖ :=
        Finset.sum_le_sum fun q hq =>
          abs_allOnesErr_le_integral L k (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1 (a q)
      rw [integral_sum_finset S_q (-1 / 2 : ℝ) (1 / 2 : ℝ) (fun q β => ‖Ebeta L β q (a q)‖)
        (fun q _ => (continuous_norm_Ebeta L q (a q)).intervalIntegrable _ _)] at h1
      exact h1
    -- Step 2: Pointwise bound on [-1/2, 1/2]
    have hpt : ∀ β ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ),
        ∑ q ∈ S_q, ‖Ebeta L β q (a q)‖ ≤ (2 : ℝ) ^ L * (L : ℝ) ^ (-A) := by
      intro β hβ
      have hβ_abs : |β| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hβ.1], hβ.2⟩
      by_cases hres_case : |β| ≤ K * Real.sqrt (Real.log (L : ℝ) / (L : ℝ))
      · exact hres L hL5 β hres_case a
      · push Not at hres_case
        -- Non-resonant: split Ebeta by triangle inequality
        have htri : ∑ q ∈ S_q, ‖Ebeta L β q (a q)‖ ≤
            (∑ q ∈ S_q, ‖∑ x ∈ (Finset.range (2 ^ L)).filter (fun x => x % q = a q % q),
              ee (β * (s x : ℝ))‖) +
            (∑ q ∈ S_q, ((q : ℝ))⁻¹) * ‖SL L β 0‖ := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          apply Finset.sum_le_sum; intro q _
          unfold Ebeta
          calc ‖(∑ x ∈ (Finset.range (2 ^ L)).filter (fun x => x % q = a q % q), ee (β * (s x : ℝ))) -
                  (q : ℂ)⁻¹ * SL L β 0‖
              ≤ ‖∑ x ∈ (Finset.range (2 ^ L)).filter (fun x => x % q = a q % q), ee (β * (s x : ℝ))‖ +
                ‖(q : ℂ)⁻¹ * SL L β 0‖ := norm_sub_le _ _
            _ = ‖∑ x ∈ (Finset.range (2 ^ L)).filter (fun x => x % q = a q % q), ee (β * (s x : ℝ))‖ +
                ((q : ℝ))⁻¹ * ‖SL L β 0‖ := by
                rw [norm_mul, norm_inv, Complex.norm_natCast]
        -- Bound first sum via dyadic blocks + gem3a2_large
        have hdyadic_sum :
            (∑ q ∈ S_q, ‖∑ x ∈ (Finset.range (2 ^ L)).filter (fun x => x % q = a q % q),
              ee (β * (s x : ℝ))‖) ≤
            (2 : ℝ) ^ L * ∑ κ ∈ Finset.Icc (1 : ℕ) (Q + 1), dyadicBlockAvg L κ β a := by
          have hsub : S_q ⊆ (Finset.Icc (1 : ℕ) (Q + 1)).biUnion
              (fun κ => (Finset.Ico (2 ^ (κ - 1) : ℕ) (2 * 2 ^ (κ - 1))).filter Odd) := by
            intro q hq
            have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
            have hq2 : q ≤ 2 ^ Q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
            have hqodd : Odd q := (Finset.mem_filter.mp hq).2
            refine Finset.mem_biUnion.mpr ⟨Nat.log 2 q + 1, Finset.mem_Icc.mpr ⟨by omega, ?_⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, hqodd⟩⟩
            · have hlog : Nat.log 2 q ≤ Q := by
                have := Nat.log_mono_right (b := 2) hq2
                rwa [Nat.log_pow (by norm_num)] at this
              omega
            · simpa using Nat.pow_log_le_self 2 (by omega : q ≠ 0)
            · have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) q
              simpa [pow_succ'] using hlt
          calc ∑ q ∈ S_q, ‖∑ x ∈ (Finset.range (2 ^ L)).filter (fun x => x % q = a q % q),
                  ee (β * (s x : ℝ))‖
              ≤ ∑ q ∈ (Finset.Icc (1 : ℕ) (Q + 1)).biUnion
                  (fun κ => (Finset.Ico (2 ^ (κ - 1) : ℕ) (2 * 2 ^ (κ - 1))).filter Odd),
                  ‖∑ x ∈ (Finset.range (2 ^ L)).filter (fun x => x % q = a q % q),
                    ee (β * (s x : ℝ))‖ :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
            _ ≤ ∑ κ ∈ Finset.Icc (1 : ℕ) (Q + 1),
                  ∑ q ∈ (Finset.Ico (2 ^ (κ - 1) : ℕ) (2 * 2 ^ (κ - 1))).filter Odd,
                    ‖∑ x ∈ (Finset.range (2 ^ L)).filter (fun x => x % q = a q % q),
                      ee (β * (s x : ℝ))‖ := sum_biUnion_le_of_nonneg (fun _ => norm_nonneg _)
            _ = (2 : ℝ) ^ L * ∑ κ ∈ Finset.Icc (1 : ℕ) (Q + 1), dyadicBlockAvg L κ β a := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro κ _
                unfold dyadicBlockAvg
                rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
                apply Finset.sum_congr rfl; intro q hq
                have hq1 : 1 ≤ q := (Nat.one_le_two_pow).trans (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).1
                rw [ap_sum_eq_range hq1 (fun x => ee (β * (s x : ℝ)))]
        -- Bound β^2 * L ≥ K^2 * log L
        have hβsqL : K ^ 2 * Real.log (L : ℝ) ≤ β ^ 2 * (L : ℝ) := by
          have hlog_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
          have hsq := pow_le_pow_left₀ (by positivity) hres_case.le 2
          rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_nn hLpos.le), sq_abs] at hsq
          have hmul := mul_le_mul_of_nonneg_right hsq hLpos.le
          rw [mul_assoc, div_mul_cancel₀ _ hLpos.ne'] at hmul
          exact hmul
        have hexp_c : Real.exp (-c * (distInt β) ^ 2 * (L : ℝ)) ≤ (L : ℝ) ^ (-(A + 3)) := by
          rw [distInt_eq_abs_of_abs_le_half hβ_abs, sq_abs]
          have hlog_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
          have hexp_le : -c * β ^ 2 * (L : ℝ) ≤ -(A + 3) * Real.log (L : ℝ) := by
            have h1 : (A + 3) * Real.log (L : ℝ) ≤ c * K ^ 2 * Real.log (L : ℝ) :=
              mul_le_mul_of_nonneg_right hcK2 hlog_nn
            have h2 : c * (K ^ 2 * Real.log (L : ℝ)) ≤ c * (β ^ 2 * (L : ℝ)) :=
              mul_le_mul_of_nonneg_left hβsqL hc_pos.le
            linarith
          calc Real.exp (-c * β ^ 2 * (L : ℝ))
              ≤ Real.exp (-(A + 3) * Real.log (L : ℝ)) := Real.exp_le_exp.mpr hexp_le
            _ = (L : ℝ) ^ (-(A + 3)) := by
                rw [Real.rpow_def_of_pos hLpos]; congr 1; ring
        have hexp_2 : Real.exp (-2 * β ^ 2 * (L : ℝ)) ≤ (L : ℝ) ^ (-(A + 3)) := by
          have hlog_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
          have hexp_le : -2 * β ^ 2 * (L : ℝ) ≤ -(A + 3) * Real.log (L : ℝ) := by
            have h1 : (A + 3) * Real.log (L : ℝ) ≤ 2 * K ^ 2 * Real.log (L : ℝ) :=
              mul_le_mul_of_nonneg_right h2K2 hlog_nn
            have h2 : 2 * (K ^ 2 * Real.log (L : ℝ)) ≤ 2 * (β ^ 2 * (L : ℝ)) :=
              mul_le_mul_of_nonneg_left hβsqL (by norm_num)
            linarith
          calc Real.exp (-2 * β ^ 2 * (L : ℝ))
              ≤ Real.exp (-(A + 3) * Real.log (L : ℝ)) := Real.exp_le_exp.mpr hexp_le
            _ = (L : ℝ) ^ (-(A + 3)) := by
                rw [Real.rpow_def_of_pos hLpos]; congr 1; ring
        have hQ1_le : (Q : ℝ) + 1 ≤ 2 * (L : ℝ) := by
          have hQ_le : (Q : ℝ) ≤ θ * (L : ℝ) := Nat.floor_le (by positivity)
          have h1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
          nlinarith
        have hfirst_bd :
            (2 : ℝ) ^ L * ∑ κ ∈ Finset.Icc (1 : ℕ) (Q + 1), dyadicBlockAvg L κ β a ≤
            (4 * C_l) * (L : ℝ) * (2 : ℝ) ^ L * (L : ℝ) ^ (-(A + 3)) := by
          have hsum_k : ∑ κ ∈ Finset.Icc (1 : ℕ) (Q + 1), dyadicBlockAvg L κ β a ≤
              ((Q : ℝ) + 1) * (2 * C_l * (L : ℝ) ^ (-(A + 3))) := by
            calc ∑ κ ∈ Finset.Icc (1 : ℕ) (Q + 1), dyadicBlockAvg L κ β a
                ≤ ∑ _κ ∈ Finset.Icc (1 : ℕ) (Q + 1), (2 * C_l * (L : ℝ) ^ (-(A + 3))) := by
                  apply Finset.sum_le_sum; intro κ hκ
                  have hκI := Finset.mem_Icc.mp hκ
                  have hl := hlarge L κ hL hκI.1 hκI.2 β a
                  have h2p := hexp_poly L hLexp
                  have hsum2 : Real.exp (-c * (distInt β) ^ 2 * (L : ℝ)) + (2 : ℝ) ^ (-c * (L : ℝ)) ≤
                      2 * (L : ℝ) ^ (-(A + 3)) := by linarith
                  calc dyadicBlockAvg L κ β a
                      ≤ C_l * (Real.exp (-c * (distInt β) ^ 2 * (L : ℝ)) + (2 : ℝ) ^ (-c * (L : ℝ))) := hl
                    _ ≤ C_l * (2 * (L : ℝ) ^ (-(A + 3))) := mul_le_mul_of_nonneg_left hsum2 hCl_pos.le
                    _ = 2 * C_l * (L : ℝ) ^ (-(A + 3)) := by ring
              _ = ((Q : ℝ) + 1) * (2 * C_l * (L : ℝ) ^ (-(A + 3))) := by
                  rw [Finset.sum_const, Nat.card_Icc, show Q + 1 + 1 - 1 = Q + 1 by omega, nsmul_eq_mul]
                  push_cast; ring
          calc (2 : ℝ) ^ L * ∑ κ ∈ Finset.Icc (1 : ℕ) (Q + 1), dyadicBlockAvg L κ β a
              ≤ (2 : ℝ) ^ L * (((Q : ℝ) + 1) * (2 * C_l * (L : ℝ) ^ (-(A + 3)))) :=
                mul_le_mul_of_nonneg_left hsum_k (by positivity)
            _ ≤ (2 : ℝ) ^ L * ((2 * (L : ℝ)) * (2 * C_l * (L : ℝ) ^ (-(A + 3)))) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                exact mul_le_mul_of_nonneg_right hQ1_le (by positivity)
            _ = (4 * C_l) * (L : ℝ) * (2 : ℝ) ^ L * (L : ℝ) ^ (-(A + 3)) := by ring
        have hsecond_bd :
            (∑ q ∈ S_q, ((q : ℝ))⁻¹) * ‖SL L β 0‖ ≤
            2 * (L : ℝ) * (2 : ℝ) ^ L * (L : ℝ) ^ (-(A + 3)) := by
          have h1 : ∑ q ∈ S_q, ((q : ℝ))⁻¹ ≤ 2 * (L : ℝ) := (sum_inv_odd_le Q).trans hQ1_le
          have h2 : ‖SL L β 0‖ ≤ (2 : ℝ) ^ L * (L : ℝ) ^ (-(A + 3)) :=
            (norm_SL_zero_le hβ_abs).trans (mul_le_mul_of_nonneg_left hexp_2 (by positivity))
          calc (∑ q ∈ S_q, ((q : ℝ))⁻¹) * ‖SL L β 0‖
              ≤ (2 * (L : ℝ)) * ((2 : ℝ) ^ L * (L : ℝ) ^ (-(A + 3))) :=
                mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
            _ = 2 * (L : ℝ) * (2 : ℝ) ^ L * (L : ℝ) ^ (-(A + 3)) := by ring
        have hconst_le : (4 * C_l + 2) * (L : ℝ) * (L : ℝ) ^ (-(A + 3)) ≤ (L : ℝ) ^ (-A) := by
          have h4C : 4 * C_l + 2 ≤ (L : ℝ) := by
            have h1 : 4 * C_l + 2 ≤ (⌈4 * C_l + 2⌉₊ : ℝ) := Nat.le_ceil _
            have h2 : ⌈4 * C_l + 2⌉₊ ≤ L := by omega
            exact h1.trans (by exact_mod_cast h2)
          have hpow : (L : ℝ) * (L : ℝ) * (L : ℝ) ^ (-(A + 3)) = (L : ℝ) ^ (-(A + 1)) := by
            have h1 : (L : ℝ) * (L : ℝ) = (L : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
            rw [h1, ← Real.rpow_add hLpos]; congr 1; ring
          have hleA : (L : ℝ) ^ (-(A + 1)) ≤ (L : ℝ) ^ (-A) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hL) (by linarith)
          calc (4 * C_l + 2) * (L : ℝ) * (L : ℝ) ^ (-(A + 3))
              ≤ (L : ℝ) * (L : ℝ) * (L : ℝ) ^ (-(A + 3)) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                exact mul_le_mul_of_nonneg_right h4C hLpos.le
            _ = (L : ℝ) ^ (-(A + 1)) := hpow
            _ ≤ (L : ℝ) ^ (-A) := hleA
        calc ∑ q ∈ S_q, ‖Ebeta L β q (a q)‖
            ≤ (4 * C_l) * (L : ℝ) * (2 : ℝ) ^ L * (L : ℝ) ^ (-(A + 3)) +
              2 * (L : ℝ) * (2 : ℝ) ^ L * (L : ℝ) ^ (-(A + 3)) := by linarith
          _ = (2 : ℝ) ^ L * ((4 * C_l + 2) * (L : ℝ) * (L : ℝ) ^ (-(A + 3))) := by ring
          _ ≤ (2 : ℝ) ^ L * (L : ℝ) ^ (-A) :=
              mul_le_mul_of_nonneg_left hconst_le (by positivity)
    -- Step 3: Integrate pointwise bound over [-1/2, 1/2]
    have hint_bd : (∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∑ q ∈ S_q, ‖Ebeta L β q (a q)‖) ≤
        (2 : ℝ) ^ L * (L : ℝ) ^ (-A) := by
      have hcont : Continuous (fun β : ℝ => ∑ q ∈ S_q, ‖Ebeta L β q (a q)‖) :=
        continuous_sum_finset S_q (fun q β => ‖Ebeta L β q (a q)‖) (fun q _ => continuous_norm_Ebeta L q (a q))
      have hmono := intervalIntegral.integral_mono_on (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
        (by norm_num) (hcont.intervalIntegrable _ _) (intervalIntegrable_const (μ := MeasureTheory.volume)) hpt
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hlen : (1 / 2 : ℝ) - (-1 / 2 : ℝ) = 1 := by norm_num
      rw [hlen, one_mul] at hmono
      exact hmono
    have h1_le_C : (1 : ℝ) ≤ C_final := le_max_left _ _
    calc ∑ q ∈ S_q, |allOnesErr L k q (a q)|
        ≤ (2 : ℝ) ^ L * (L : ℝ) ^ (-A) := hint_sum.trans hint_bd
      _ = 1 * ((2 : ℝ) ^ L * (L : ℝ) ^ (-A)) := (one_mul _).symm
      _ ≤ C_final * ((2 : ℝ) ^ L * (L : ℝ) ^ (-A)) :=
          mul_le_mul_of_nonneg_right h1_le_C (by positivity)
      _ = C_final * (2 : ℝ) ^ L * (L : ℝ) ^ (-A) := by ring
  · -- Small L < L_big: trivial bound via abs_allOnesErr_le
    push Not at hL_ge
    have hQ_le_L : Q ≤ L := by
      have h1 : (Q : ℝ) ≤ θ * (L : ℝ) := Nat.floor_le (by positivity)
      have h2 : (Q : ℝ) ≤ (L : ℝ) := by nlinarith
      exact_mod_cast h2
    have hSq_card : (S_q.card : ℝ) ≤ (2 : ℝ) ^ L_big := by
      have h1 : S_q.card ≤ 2 ^ Q := by
        calc S_q.card ≤ (Finset.Icc (1 : ℕ) (2 ^ Q)).card := Finset.card_filter_le _ _
          _ = 2 ^ Q := by
              rw [Nat.card_Icc]
              have hpos : 1 ≤ 2 ^ Q := Nat.one_le_two_pow
              omega
      have h2 : 2 ^ Q ≤ 2 ^ L_big := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast h1.trans h2
    have hsum_triv : ∑ q ∈ S_q, |allOnesErr L k q (a q)| ≤ (2 : ℝ) ^ L_big * (2 * (2 : ℝ) ^ L) := by
      calc ∑ q ∈ S_q, |allOnesErr L k q (a q)|
          ≤ ∑ _q ∈ S_q, (2 * (2 : ℝ) ^ L) := by
            apply Finset.sum_le_sum; intro q hq
            have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
            have h1 := abs_allOnesErr_le L k q (a q) hq1
            have hdiv : (2 : ℝ) ^ L / (q : ℝ) ≤ (2 : ℝ) ^ L :=
              div_le_self (by positivity) (by exact_mod_cast hq1)
            have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ L := one_le_pow₀ (by norm_num)
            linarith
        _ = (S_q.card : ℝ) * (2 * (2 : ℝ) ^ L) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ L_big * (2 * (2 : ℝ) ^ L) := mul_le_mul_of_nonneg_right hSq_card (by positivity)
    have hL_rpow : (1 : ℝ) ≤ (L_big : ℝ) ^ A * (L : ℝ) ^ (-A) := by
      have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
      rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hLpos A)]
      exact Real.rpow_le_rpow hLpos.le (by exact_mod_cast hL_ge.le) hA.le
    have hC_ge : 2 * (2 : ℝ) ^ L_big * (L_big : ℝ) ^ A ≤ C_final := le_max_right _ _
    calc ∑ q ∈ S_q, |allOnesErr L k q (a q)|
        ≤ (2 : ℝ) ^ L_big * (2 * (2 : ℝ) ^ L) := hsum_triv
      _ = 2 * (2 : ℝ) ^ L_big * (2 : ℝ) ^ L * 1 := by ring
      _ ≤ 2 * (2 : ℝ) ^ L_big * (2 : ℝ) ^ L * ((L_big : ℝ) ^ A * (L : ℝ) ^ (-A)) :=
          mul_le_mul_of_nonneg_left hL_rpow (by positivity)
      _ = (2 * (2 : ℝ) ^ L_big * (L_big : ℝ) ^ A) * ((2 : ℝ) ^ L * (L : ℝ) ^ (-A)) := by ring
      _ ≤ C_final * ((2 : ℝ) ^ L * (L : ℝ) ^ (-A)) :=
          mul_le_mul_of_nonneg_right hC_ge (by positivity)
      _ = C_final * (2 : ℝ) ^ L * (L : ℝ) ^ (-A) := by ring

/-- **Paper D2 Lemma `lem:e47-weighted`** with `ThmGem3aLevel` discharged unconditionally. -/
theorem lem_e47_weighted_uncond (hDiv : DivisorMomentBound)
    {θ A : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hA : 0 < A) (j : ℕ) (hj : 1 ≤ j) :
    ∃ L₄ : ℕ, ∀ L k : ℕ, L₄ ≤ L → ∀ a : ℕ → ℕ,
      ∑ m ∈ (Finset.Icc 1 (2 ^ ⌊θ * (L : ℝ)⌋₊)).filter Odd,
        ((m.divisors.card : ℝ) ^ j) * |allOnesErr L k m (a m)| ≤
      (2 : ℝ) ^ L * (L : ℝ) ^ (-A) :=
  D2BrunUpper.lem_e47_weighted thm_gem3a_level hDiv hθ0 hθ1 hA j hj

/-! ## Axiom audit -/

#print axioms thm_gem3a_level
#print axioms lem_e47_weighted_uncond

end DigitSums.D2Gem3aLevel
