import DigitSums.H1.SH.MellinGMain
import DigitSums.H1.SH.BlockMellinW

/-!
# Dyadic layer bound for a decaying weight (Q13191, R1, step 1)

If `0 ≤ φ ≤ min(2, B/(1+|t|))` (`B ≥ 1`) and `f ≥ 0` is continuous, then
`∫_{-2^I}^{2^I} φ f ≤ ∑_{i ≤ I} (2B/2^i) ∫_{-2^i}^{2^i} f`.
-/
open MeasureTheory Finset
noncomputable section
namespace DigitSums.H1.SH.MellinG

theorem layer_bound {f φ : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ t, 0 ≤ f t) (hφc : Continuous φ)
    {B : ℝ} (hB : 1 ≤ B) (hφ0 : ∀ t, 0 ≤ φ t) (hφ1 : ∀ t, φ t ≤ 2)
    (hφB : ∀ t, φ t ≤ B / (1 + |t|)) (I0 : ℕ) :
    ∫ t in (-(2 : ℝ) ^ I0)..(2 : ℝ) ^ I0, φ t * f t ≤
      ∑ i ∈ range (I0 + 1), (min 2 (2 * B / 2 ^ i)) * ∫ t in (-(2 : ℝ) ^ i)..(2 : ℝ) ^ i, f t := by
  have iφf : ∀ a b : ℝ, IntervalIntegrable (fun t => φ t * f t) MeasureTheory.volume a b :=
    fun a b => (hφc.mul hf).intervalIntegrable a b
  have iF : ∀ a b : ℝ, IntervalIntegrable f MeasureTheory.volume a b :=
    fun a b => hf.intervalIntegrable a b
  have icF : ∀ (c : ℝ) (a b : ℝ), IntervalIntegrable (fun t => c * f t) MeasureTheory.volume a b :=
    fun c a b => (continuous_const.mul hf).intervalIntegrable a b
  induction I0 with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, div_one]
    calc ∫ t in (-1 : ℝ)..1, φ t * f t ≤ ∫ t in (-1 : ℝ)..1, (min 2 (2 * B)) * f t := by
          refine intervalIntegral.integral_mono_on (by norm_num) (iφf _ _) (icF _ _ _) fun t _ => ?_
          exact mul_le_mul_of_nonneg_right (le_min (hφ1 t) (by linarith [hφ1 t, hφ0 t])) (hf0 t)
      _ = _ := by rw [intervalIntegral.integral_const_mul]
  | succ I ih =>
    set b : ℝ := 2 ^ I with hb
    set a : ℝ := 2 ^ (I + 1) with ha
    have hb1 : 1 ≤ b := one_le_pow₀ (by norm_num)
    have hab : a = 2 * b := by rw [ha, hb, pow_succ]; ring
    have hba : b ≤ a := by rw [hab]; linarith
    have hb0 : 0 < b := by linarith
    set c : ℝ := min 2 (2 * B / 2 ^ (I + 1)) with hc
    have hcpos : 0 ≤ c := le_min (by norm_num) (by positivity)
    have hc' : B / b = 2 * B / 2 ^ (I + 1) := by
      rw [hb, pow_succ]; field_simp
    have hφshell : ∀ t, b ≤ |t| → φ t ≤ c := by
      intro t ht
      refine le_min (hφ1 t) ((hφB t).trans ?_)
      rw [← hc']
      exact div_le_div_of_nonneg_left (by linarith) hb0 (by linarith)
    have h1 : ∫ t in (-a)..a, φ t * f t =
        (∫ t in (-a)..(-b), φ t * f t) + (∫ t in (-b)..b, φ t * f t) + ∫ t in b..a, φ t * f t := by
      rw [intervalIntegral.integral_add_adjacent_intervals (iφf _ _) (iφf _ _),
        intervalIntegral.integral_add_adjacent_intervals (iφf _ _) (iφf _ _)]
    have h2 : ∫ t in b..a, φ t * f t ≤ c * ∫ t in b..a, f t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hba (iφf _ _) (icF _ _ _) fun t ht => ?_
      exact mul_le_mul_of_nonneg_right (hφshell t (by rw [abs_of_pos (by linarith [ht.1])]; exact ht.1)) (hf0 t)
    have h3 : ∫ t in (-a)..(-b), φ t * f t ≤ c * ∫ t in (-a)..(-b), f t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith) (iφf _ _) (icF _ _ _) fun t ht => ?_
      exact mul_le_mul_of_nonneg_right (hφshell t (by
        rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2])) (hf0 t)
    have h4 : (∫ t in (-a)..(-b), f t) + (∫ t in b..a, f t) ≤ ∫ t in (-a)..a, f t := by
      have e : ∫ t in (-a)..a, f t =
          (∫ t in (-a)..(-b), f t) + (∫ t in (-b)..b, f t) + ∫ t in b..a, f t := by
        rw [intervalIntegral.integral_add_adjacent_intervals (iF _ _) (iF _ _),
          intervalIntegral.integral_add_adjacent_intervals (iF _ _) (iF _ _)]
      have : 0 ≤ ∫ t in (-b)..b, f t :=
        intervalIntegral.integral_nonneg (by linarith) fun t _ => hf0 t
      linarith
    rw [Finset.sum_range_succ]
    have : ∫ t in (-(2:ℝ) ^ (I + 1))..(2:ℝ) ^ (I + 1), φ t * f t ≤
        (∫ t in (-b)..b, φ t * f t) + c * ∫ t in (-a)..a, f t := by
      rw [show (-(2:ℝ) ^ (I + 1)) = -a from rfl, show (2:ℝ) ^ (I + 1) = a from rfl, h1]
      nlinarith [h2, h3, h4]
    refine this.trans ?_
    have := ih
    linarith

end DigitSums.H1.SH.MellinG
