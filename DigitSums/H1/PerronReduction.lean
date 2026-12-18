import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.PerronKernel
import DigitSums.H1.TypeIIDefs

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace PerronReductionAux

lemma norm_e (y : ℝ) : ‖Spec.e y‖ = 1 := by
  unfold Spec.e
  rw [show (2 * Real.pi * Complex.I * (y : ℂ)) = ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma npow_mul (p m : ℕ) (t : ℝ) : npow (p * m) t = npow p t * npow m t := by
  unfold npow
  rw [Nat.cast_mul]
  exact Complex.natCast_mul_natCast_cpow p m _

lemma npow_continuous (n : ℕ) (hn : 1 ≤ n) : Continuous (fun t : ℝ => npow n t) := by
  unfold npow
  apply Continuous.const_cpow
  · fun_prop
  · left
    exact_mod_cast (by omega : n ≠ 0)

lemma conv_twist (α β : ℕ → ℂ) (t : ℝ) (n : ℕ) :
    Spec.conv (fun p => α p * npow p t) (fun m => β m * npow m t) n
      = npow n t * Spec.conv α β n := by
  unfold Spec.conv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have h := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hp)
  have : npow n t = npow p t * npow (n / p) t := by rw [← npow_mul, h]
  rw [this]; ring

def cw (q a n : ℕ) : ℂ :=
  (if n ≡ a [MOD q] then 1 else 0) - (1 / (Nat.totient q : ℂ)) * (if Nat.Coprime n q then 1 else 0)

lemma Delta_eq (g : ℕ → ℂ) (L U q a : ℕ) :
    Spec.Delta g L U q a = ∑ n ∈ Finset.Icc L U, cw q a n * g n := by
  unfold Spec.Delta cw
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  split_ifs <;> ring

lemma norm_ite_le (P : Prop) [Decidable P] : ‖(if P then (1 : ℂ) else 0)‖ ≤ 1 := by
  split_ifs <;> simp

lemma norm_cw_le (q a n : ℕ) : ‖cw q a n‖ ≤ 2 := by
  unfold cw
  have h1 : ‖(1 / (Nat.totient q : ℂ))‖ ≤ 1 := by
    rcases Nat.eq_zero_or_pos (Nat.totient q) with h | h
    · simp [h]
    · rw [norm_div, norm_one, Complex.norm_natCast]
      rw [div_le_one (by exact_mod_cast h)]
      exact_mod_cast h
  have h2 : ‖(1 / (Nat.totient q : ℂ)) * (if Nat.Coprime n q then (1 : ℂ) else 0)‖ ≤ 1 := by
    rw [norm_mul]
    calc _ ≤ 1 * 1 := mul_le_mul h1 (norm_ite_le _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  calc _ ≤ ‖(if n ≡ a [MOD q] then (1 : ℂ) else 0)‖
        + ‖(1 / (Nat.totient q : ℂ)) * (if Nat.Coprime n q then (1 : ℂ) else 0)‖ :=
        norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add (norm_ite_le _) h2
    _ = 2 := by norm_num

lemma sum_Icc_restrict (F : ℕ → ℂ) (L U N : ℕ) (hF : ∀ n, F n ≠ 0 → 1 ≤ n ∧ n ≤ N) :
    ∑ n ∈ Finset.Icc L U, F n
      = ∑ n ∈ Finset.Icc 1 N, (if L ≤ n ∧ n ≤ U then (1 : ℂ) else 0) * F n := by
  have : ∀ n, (if L ≤ n ∧ n ≤ U then (1 : ℂ) else 0) * F n
      = if n ∈ Finset.Icc L U then F n else 0 := by
    intro n; simp only [Finset.mem_Icc]; split_ifs <;> simp
  simp_rw [this]
  rw [Finset.sum_ite_mem]
  refine (Finset.sum_subset Finset.inter_subset_right ?_).symm
  intro n hn hn'
  by_contra hne
  apply hn'
  have := hF n hne
  rw [Finset.mem_inter, Finset.mem_Icc]
  exact ⟨this, hn⟩

lemma conv_support (P M x : ℝ) (hM : 1 ≤ M) (hPM : P * M ≤ x) (α β : ℕ → ℂ)
    (hα : ∀ p : ℕ, ¬ (P < p ∧ (p : ℝ) ≤ 2 * P) → α p = 0)
    (hβ : ∀ m : ℕ, ¬ (M < m ∧ (m : ℝ) ≤ 2 * M) → β m = 0) (n : ℕ)
    (hn : Spec.conv α β n ≠ 0) : 1 ≤ n ∧ n ≤ ⌊4 * x⌋₊ := by
  unfold Spec.conv at hn
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have ha : α p ≠ 0 := left_ne_zero_of_mul hne
  have hb : β (n / p) ≠ 0 := right_ne_zero_of_mul hne
  have hp' : (p : ℝ) ≤ 2 * P := (not_not.1 (mt (hα p) ha)).2
  have hP' : P < p := (not_not.1 (mt (hα p) ha)).1
  have hm' : ((n / p : ℕ) : ℝ) ≤ 2 * M := (not_not.1 (mt (hβ _) hb)).2
  have hpm : p * (n / p) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hp)
  refine ⟨Nat.pos_of_ne_zero (Nat.mem_divisors.1 hp).2, Nat.le_floor ?_⟩
  have hP0 : 0 ≤ P := by
    by_contra hneg
    push_neg at hneg
    nlinarith
  rw [← hpm, Nat.cast_mul]
  calc (p : ℝ) * ((n / p : ℕ) : ℝ) ≤ (2 * P) * (2 * M) :=
        mul_le_mul hp' hm' (Nat.cast_nonneg _) (by linarith)
    _ = 4 * (P * M) := by ring
    _ ≤ 4 * x := by linarith

lemma conv_l1 (P M : ℝ) (α β : ℕ → ℂ)
    (hα : ∀ p : ℕ, ¬ (P < p ∧ (p : ℝ) ≤ 2 * P) → α p = 0)
    (hβ : ∀ m : ℕ, ¬ (M < m ∧ (m : ℝ) ≤ 2 * M) → β m = 0) (S : Finset ℕ) :
    ∑ n ∈ S, ‖Spec.conv α β n‖ ≤ (∑ p ∈ Finset.range (⌊2 * P⌋₊ + 1), ‖α p‖)
        * (∑ m ∈ Finset.range (⌊2 * M⌋₊ + 1), ‖β m‖) := by
  set R := (Finset.range (⌊2 * P⌋₊ + 1)) ×ˢ (Finset.range (⌊2 * M⌋₊ + 1)) with hR
  set f : ℕ × ℕ → ℝ := fun x => ‖α x.1‖ * ‖β x.2‖ with hf
  have hf0 : ∀ x, 0 ≤ f x := fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h1 : ∀ n ∈ S, ‖Spec.conv α β n‖ ≤ ∑ x ∈ R, if x.1 * x.2 = n then f x else 0 := by
    intro n _
    rw [← Finset.sum_filter]
    unfold Spec.conv
    rw [← Nat.sum_divisorsAntidiagonal (fun a b => α a * β b)]
    calc _ ≤ ∑ x ∈ n.divisorsAntidiagonal, f x :=
          norm_sum_le_of_le _ (fun x _ => (norm_mul _ _).le)
      _ = ∑ x ∈ n.divisorsAntidiagonal with f x ≠ 0, f x := (Finset.sum_filter_ne_zero _).symm
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx
          rw [Finset.mem_filter] at hx
          obtain ⟨hx1, hx2⟩ := hx
          have ha : α x.1 ≠ 0 := by intro h0; apply hx2; simp [hf, h0]
          have hb : β x.2 ≠ 0 := by intro h0; apply hx2; simp [hf, h0]
          have hp := (not_not.1 (mt (hα _) ha)).2
          have hm := (not_not.1 (mt (hβ _) hb)).2
          rw [Finset.mem_filter, hR, Finset.mem_product, Finset.mem_range, Finset.mem_range]
          exact ⟨⟨Nat.lt_succ_of_le (Nat.le_floor hp), Nat.lt_succ_of_le (Nat.le_floor hm)⟩,
            (Nat.mem_divisorsAntidiagonal.1 hx1).1⟩
        · intro x _ _; exact hf0 x
  calc _ ≤ ∑ n ∈ S, ∑ x ∈ R, (if x.1 * x.2 = n then f x else 0) := Finset.sum_le_sum h1
    _ = ∑ x ∈ R, ∑ n ∈ S, (if x.1 * x.2 = n then f x else 0) := Finset.sum_comm
    _ = ∑ x ∈ R, (if x.1 * x.2 ∈ S then f x else 0) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_ite_eq]
    _ ≤ ∑ x ∈ R, f x := by
        refine Finset.sum_le_sum (fun x _ => ?_)
        split_ifs
        · exact le_refl _
        · exact hf0 x
    _ = _ := by rw [hR, Finset.sum_product, Finset.sum_mul_sum]

lemma D_continuous (g : ℕ → ℂ) (N q a : ℕ) :
    Continuous (fun t : ℝ => Spec.Delta (fun n => npow n t * g n) 1 N q a) := by
  simp_rw [Delta_eq]
  refine continuous_finsetSum _ (fun n hn => ?_)
  exact continuous_const.mul
    ((npow_continuous n (Finset.mem_Icc.1 hn).1).mul continuous_const)

lemma per_q (x C : ℝ) (hx : 0 < x) (w : ℝ → ℂ)
    (hw : IntervalIntegrable w MeasureTheory.volume (-(x ^ 2)) (x ^ 2))
    (N L U q a : ℕ) (g : ℕ → ℂ) (hg : ∀ n, g n ≠ 0 → 1 ≤ n ∧ n ≤ N)
    (hK : ∀ n : ℕ, 1 ≤ n → n ≤ N →
      ‖(if L ≤ n ∧ n ≤ U then (1 : ℂ) else 0) - ∫ t in (-(x ^ 2))..(x ^ 2), w t * npow n t‖
        ≤ C / x) :
    ‖Spec.Delta g L U q a‖ ≤
      (∫ t in (-(x ^ 2))..(x ^ 2), ‖w t‖ * ‖Spec.Delta (fun n => npow n t * g n) 1 N q a‖)
        + C / x * (2 * ∑ n ∈ Finset.Icc 1 N, ‖g n‖) := by
  have hab : -(x ^ 2) ≤ x ^ 2 := by nlinarith [sq_nonneg x]
  have hD : ∀ t, Spec.Delta (fun n => npow n t * g n) 1 N q a
      = ∑ n ∈ Finset.Icc 1 N, cw q a n * (npow n t * g n) := fun t => Delta_eq _ _ _ _ _
  have hmain : Spec.Delta g L U q a = ∑ n ∈ Finset.Icc 1 N,
      (if L ≤ n ∧ n ≤ U then (1 : ℂ) else 0) * (cw q a n * g n) := by
    rw [Delta_eq]
    apply sum_Icc_restrict
    intro n hn
    exact hg n (right_ne_zero_of_mul hn)
  have hint : ∀ n ∈ Finset.Icc 1 N, IntervalIntegrable
      (fun t => w t * (cw q a n * (npow n t * g n))) MeasureTheory.volume (-(x ^ 2)) (x ^ 2) := by
    intro n hn
    exact hw.mul_continuousOn (continuous_const.mul
      ((npow_continuous n (Finset.mem_Icc.1 hn).1).mul continuous_const)).continuousOn
  have hswap : ∑ n ∈ Finset.Icc 1 N,
      (∫ t in (-(x ^ 2))..(x ^ 2), w t * npow n t) * (cw q a n * g n)
      = ∫ t in (-(x ^ 2))..(x ^ 2), w t * Spec.Delta (fun n => npow n t * g n) 1 N q a := by
    simp_rw [hD, Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum hint]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [← intervalIntegral.integral_mul_const]
    congr 1; funext t; ring
  have hsplit : Spec.Delta g L U q a
      = (∫ t in (-(x ^ 2))..(x ^ 2), w t * Spec.Delta (fun n => npow n t * g n) 1 N q a)
        + ∑ n ∈ Finset.Icc 1 N, ((if L ≤ n ∧ n ≤ U then (1 : ℂ) else 0)
            - ∫ t in (-(x ^ 2))..(x ^ 2), w t * npow n t) * (cw q a n * g n) := by
    rw [hmain, ← hswap, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun n _ => by ring)
  rw [hsplit]
  refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
  · refine le_trans (intervalIntegral.norm_integral_le_integral_norm hab) (le_of_eq ?_)
    congr 1; funext t; exact norm_mul _ _
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun n hn => ?_))
    have h1 := hK n (Finset.mem_Icc.1 hn).1 (Finset.mem_Icc.1 hn).2
    rw [norm_mul, norm_mul]
    have h0 : 0 ≤ C / x := le_trans (norm_nonneg _) h1
    calc _ ≤ (C / x) * (2 * ‖g n‖) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_right (norm_cw_le q a n) (norm_nonneg _))
            (by positivity) h0
      _ = _ := by ring

theorem main_aux (hK : ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ L U : ℕ, 1 ≤ L → L ≤ U → (U : ℝ) ≤ 2 * X →
    ∃ w : ℝ → ℂ, IntervalIntegrable w MeasureTheory.volume (-(X ^ 2)) (X ^ 2) ∧
      (∫ t in (-(X ^ 2))..(X ^ 2), ‖w t‖) ≤ C * Real.log (2 * X) ∧
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 4 * X →
        ‖(if L ≤ n ∧ n ≤ U then (1 : ℂ) else 0) - ∫ t in (-(X ^ 2))..(X ^ 2), w t * npow n t‖ ≤ C / X) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x P M Q : ℝ), 2 ≤ x → 1 ≤ P → 1 ≤ M → 1 ≤ Q →
    P * M ≤ x → ∀ (s : ℕ) (h : ℤ) (α β : ℕ → ℂ),
    (∀ p : ℕ, ¬ (P < p ∧ (p : ℝ) ≤ 2 * P) → α p = 0) →
    (∀ m : ℕ, ¬ (M < m ∧ (m : ℝ) ≤ 2 * M) → β m = 0) →
    ∀ (a : ℕ → ℕ) (B : ℝ),
      (∀ t : ℝ, ∑ q ∈ Spec.dyadic Q,
          ‖Spec.Delta (twistG (fun p => α p * npow p t) (fun m => β m * npow m t) h s)
            1 ⌊4 * x⌋₊ q (a q)‖ ≤ B) →
    ∀ (L U : ℕ), 1 ≤ L → (U : ℝ) ≤ 2 * x →
      ∑ q ∈ Spec.dyadic Q, ‖Spec.Delta (fun n => Spec.conv α β n * Spec.e (h * n / s)) L U q (a q)‖
        ≤ C * Real.log (2 * x) * B
          + C * (Q / x) * (∑ p ∈ Finset.range (⌊2 * P⌋₊ + 1), ‖α p‖)
                        * (∑ m ∈ Finset.range (⌊2 * M⌋₊ + 1), ‖β m‖) := by
  obtain ⟨C, hC, hK⟩ := hK
  refine ⟨4 * C, by positivity, ?_⟩
  intro x P M Q hx hP hM hQ hPM s h α β hα hβ a B hB L U hL hU
  have hB0 : 0 ≤ B := le_trans (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (hB 0)
  have hlog : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have hSα : 0 ≤ ∑ p ∈ Finset.range (⌊2 * P⌋₊ + 1), ‖α p‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hSβ : 0 ≤ ∑ m ∈ Finset.range (⌊2 * M⌋₊ + 1), ‖β m‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hx0 : 0 < x := by linarith
  by_cases hLU : L ≤ U
  swap
  · have h0 : ∀ q, Spec.Delta (fun n => Spec.conv α β n * Spec.e (h * n / s)) L U q (a q) = 0 := by
      intro q
      unfold Spec.Delta
      rw [Finset.Icc_eq_empty hLU]
      simp
    simp only [h0, norm_zero, Finset.sum_const_zero]
    positivity
  obtain ⟨w, hw, hwint, hwerr⟩ := hK x hx L U hL hLU hU
  have hg : ∀ n, (fun n => Spec.conv α β n * Spec.e (h * n / s)) n ≠ 0 → 1 ≤ n ∧ n ≤ ⌊4 * x⌋₊ :=
    fun n hn => conv_support P M x hM hPM α β hα hβ n (left_ne_zero_of_mul hn)
  have hKn : ∀ n : ℕ, 1 ≤ n → n ≤ ⌊4 * x⌋₊ →
      ‖(if L ≤ n ∧ n ≤ U then (1 : ℂ) else 0) - ∫ t in (-(x ^ 2))..(x ^ 2), w t * npow n t‖
        ≤ C / x := by
    intro n h1 h2
    refine hwerr n h1 (le_trans (Nat.cast_le.2 h2) (Nat.floor_le (by positivity)))
  have hper := fun q => per_q x C hx0 w hw ⌊4 * x⌋₊ L U q (a q) _ hg hKn
  have hDt : ∀ t q, Spec.Delta (twistG (fun p => α p * npow p t) (fun m => β m * npow m t) h s)
      1 ⌊4 * x⌋₊ q (a q) = Spec.Delta (fun n => npow n t *
        (fun n => Spec.conv α β n * Spec.e (h * n / s)) n) 1 ⌊4 * x⌋₊ q (a q) := by
    intro t q
    congr 1
    funext n
    unfold twistG
    rw [conv_twist]
    ring
  have hsumg : ∑ n ∈ Finset.Icc 1 ⌊4 * x⌋₊, ‖(fun n => Spec.conv α β n * Spec.e (h * n / s)) n‖
      ≤ (∑ p ∈ Finset.range (⌊2 * P⌋₊ + 1), ‖α p‖)
        * (∑ m ∈ Finset.range (⌊2 * M⌋₊ + 1), ‖β m‖) := by
    simp only [norm_mul, norm_e, mul_one]
    exact conv_l1 P M α β hα hβ _
  have hcard : ((Spec.dyadic Q).card : ℝ) ≤ 2 * Q := by
    unfold Spec.dyadic
    rw [Nat.card_Ioc]
    exact le_trans (Nat.cast_le.2 (Nat.sub_le _ _)) (Nat.floor_le (by positivity))
  have hab : -(x ^ 2) ≤ x ^ 2 := by nlinarith [sq_nonneg x]
  have hintq : ∀ q ∈ Spec.dyadic Q, IntervalIntegrable (fun t => ‖w t‖ * ‖Spec.Delta (fun n => npow n t *
        (fun n => Spec.conv α β n * Spec.e (h * n / s)) n) 1 ⌊4 * x⌋₊ q (a q)‖)
        MeasureTheory.volume (-(x ^ 2)) (x ^ 2) := by
    intro q _
    exact hw.norm.mul_continuousOn (D_continuous _ _ _ _).norm.continuousOn
  have hint : ∑ q ∈ Spec.dyadic Q, (∫ t in (-(x ^ 2))..(x ^ 2), ‖w t‖ * ‖Spec.Delta (fun n => npow n t *
        (fun n => Spec.conv α β n * Spec.e (h * n / s)) n) 1 ⌊4 * x⌋₊ q (a q)‖)
      ≤ C * Real.log (2 * x) * B := by
    rw [← intervalIntegral.integral_finsetSum hintq]
    calc _ ≤ ∫ t in (-(x ^ 2))..(x ^ 2), ‖w t‖ * B := by
          refine intervalIntegral.integral_mono_on hab
            (by simpa only [Finset.sum_fn] using IntervalIntegrable.sum _ hintq) (hw.norm.mul_const B) (fun t _ => ?_)
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have := hB t
          simp only [hDt] at this
          exact this
      _ = (∫ t in (-(x ^ 2))..(x ^ 2), ‖w t‖) * B := intervalIntegral.integral_mul_const B _
      _ ≤ C * Real.log (2 * x) * B := mul_le_mul_of_nonneg_right hwint hB0
  calc _ ≤ ∑ q ∈ Spec.dyadic Q, ((∫ t in (-(x ^ 2))..(x ^ 2), ‖w t‖ * ‖Spec.Delta (fun n => npow n t *
        (fun n => Spec.conv α β n * Spec.e (h * n / s)) n) 1 ⌊4 * x⌋₊ q (a q)‖)
        + C / x * (2 * ∑ n ∈ Finset.Icc 1 ⌊4 * x⌋₊,
            ‖(fun n => Spec.conv α β n * Spec.e (h * n / s)) n‖)) :=
        Finset.sum_le_sum (fun q _ => hper q)
    _ = (∑ q ∈ Spec.dyadic Q, (∫ t in (-(x ^ 2))..(x ^ 2), ‖w t‖ * ‖Spec.Delta (fun n => npow n t *
        (fun n => Spec.conv α β n * Spec.e (h * n / s)) n) 1 ⌊4 * x⌋₊ q (a q)‖))
        + ((Spec.dyadic Q).card : ℝ) * (C / x * (2 * ∑ n ∈ Finset.Icc 1 ⌊4 * x⌋₊,
            ‖(fun n => Spec.conv α β n * Spec.e (h * n / s)) n‖)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ C * Real.log (2 * x) * B + (2 * Q) * (C / x * (2 *
          ((∑ p ∈ Finset.range (⌊2 * P⌋₊ + 1), ‖α p‖)
            * (∑ m ∈ Finset.range (⌊2 * M⌋₊ + 1), ‖β m‖)))) := by
        gcongr
    _ ≤ _ := by
        have e1 : C * Real.log (2 * x) * B ≤ 4 * C * Real.log (2 * x) * B := by
          nlinarith [mul_nonneg (mul_nonneg hC.le hlog) hB0]
        have e2 : (2 * Q) * (C / x * (2 * ((∑ p ∈ Finset.range (⌊2 * P⌋₊ + 1), ‖α p‖)
            * (∑ m ∈ Finset.range (⌊2 * M⌋₊ + 1), ‖β m‖))))
            = 4 * C * (Q / x) * (∑ p ∈ Finset.range (⌊2 * P⌋₊ + 1), ‖α p‖)
              * (∑ m ∈ Finset.range (⌊2 * M⌋₊ + 1), ‖β m‖) := by ring
        linarith

end PerronReductionAux

theorem perron_reduction : ∃ C : ℝ, 0 < C ∧ ∀ (x P M Q : ℝ), 2 ≤ x → 1 ≤ P → 1 ≤ M → 1 ≤ Q →
    P * M ≤ x → ∀ (s : ℕ) (h : ℤ) (α β : ℕ → ℂ),
    (∀ p : ℕ, ¬ (P < p ∧ (p : ℝ) ≤ 2 * P) → α p = 0) →
    (∀ m : ℕ, ¬ (M < m ∧ (m : ℝ) ≤ 2 * M) → β m = 0) →
    ∀ (a : ℕ → ℕ) (B : ℝ),
      (∀ t : ℝ, ∑ q ∈ Spec.dyadic Q,
          ‖Spec.Delta (twistG (fun p => α p * npow p t) (fun m => β m * npow m t) h s)
            1 ⌊4 * x⌋₊ q (a q)‖ ≤ B) →
    ∀ (L U : ℕ), 1 ≤ L → (U : ℝ) ≤ 2 * x →
      ∑ q ∈ Spec.dyadic Q, ‖Spec.Delta (fun n => Spec.conv α β n * Spec.e (h * n / s)) L U q (a q)‖
        ≤ C * Real.log (2 * x) * B
          + C * (Q / x) * (∑ p ∈ Finset.range (⌊2 * P⌋₊ + 1), ‖α p‖)
                        * (∑ m ∈ Finset.range (⌊2 * M⌋₊ + 1), ‖β m‖) :=
  PerronReductionAux.main_aux perron_kernel

end DigitSums.H1
