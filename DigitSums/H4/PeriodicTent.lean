import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs
import DigitSums.H4.TentFourier

open Finset

namespace H4

/-- the periodic tent `K_σ(t) = σ⁻¹ (1 - ‖t‖/σ)_+`. -/
noncomputable def ptent (σ t : ℝ) : ℝ := σ⁻¹ * max 0 (1 - dist1 t / σ)

/-- its Fourier coefficients (`sinc²`, value `1` at `0`). -/
noncomputable def ptentCoeff (σ : ℝ) (n : ℤ) : ℝ :=
  if n = 0 then 1 else (Real.sin (Real.pi * n * σ) / (Real.pi * n * σ)) ^ 2

theorem ptentCoeff_nonneg (σ : ℝ) (n : ℤ) : 0 ≤ ptentCoeff σ n := by
  unfold ptentCoeff
  split_ifs
  · norm_num
  · exact sq_nonneg _

/-- tail of the coefficients. -/
theorem ptentCoeff_le (σ : ℝ) (hσ : 0 < σ) (n : ℤ) (hn : n ≠ 0) :
    ptentCoeff σ n ≤ 1 / (Real.pi ^ 2 * σ ^ 2 * (n : ℝ) ^ 2) := by
  unfold ptentCoeff
  rw [if_neg hn]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hpos : 0 < Real.pi * n * σ ∨ Real.pi * n * σ < 0 := by
    rcases lt_or_gt_of_ne hn' with h | h
    · right; exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg Real.pi_pos h) hσ
    · left; positivity
  have hne : Real.pi * n * σ ≠ 0 := by rcases hpos with h | h <;> linarith
  rw [div_pow]
  have h1 : (Real.pi * n * σ) ^ 2 = Real.pi ^ 2 * σ ^ 2 * (n : ℝ) ^ 2 := by ring
  rw [h1]
  have hp : 0 < Real.pi ^ 2 * σ ^ 2 * (n : ℝ) ^ 2 := by
    rw [← h1]; positivity
  rw [div_le_div_iff_of_pos_right hp]
  have := Real.sin_sq_le_one (Real.pi * n * σ)
  exact this

lemma dist1_eq_norm (t : ℝ) : dist1 t = ‖(t : AddCircle (1:ℝ))‖ := by
  rw [AddCircle.norm_eq]; simp [dist1]

lemma ptent_eq (σ t : ℝ) : ptent σ t = σ⁻¹ * max 0 (1 - ‖(t : AddCircle (1:ℝ))‖ / σ) := by
  unfold ptent; rw [dist1_eq_norm]

lemma ptent_eq_tent (σ t : ℝ) (ht : |t| ≤ 1 / 2) : ptent σ t = tent σ t := by
  rw [ptent_eq, tent]
  have : ‖(t : AddCircle (1:ℝ))‖ = |t| := by
    exact (AddCircle.norm_coe_eq_abs_iff (p := (1:ℝ)) (by norm_num)).mpr (by simpa using ht)
  rw [this]

lemma tent_zero_of (σ t : ℝ) (hσ : 0 < σ) (ht : σ ≤ |t|) : tent σ t = 0 := by
  unfold tent
  have : 1 - |t| / σ ≤ 0 := by
    have : 1 ≤ |t| / σ := by rw [le_div_iff₀ hσ]; linarith
    linarith
  rw [max_eq_left this]; simp

lemma ptent_continuous (σ : ℝ) : Continuous (fun x : AddCircle (1:ℝ) => σ⁻¹ * max 0 (1 - ‖x‖ / σ)) := by
  fun_prop

noncomputable def ptentC (σ : ℝ) : C(AddCircle (1:ℝ), ℂ) :=
  ⟨fun x => ((σ⁻¹ * max 0 (1 - ‖x‖ / σ) : ℝ) : ℂ),
    Complex.continuous_ofReal.comp (ptent_continuous σ)⟩

lemma ptentC_coe (σ t : ℝ) : ptentC σ (t : AddCircle (1:ℝ)) = (ptent σ t : ℂ) := by
  simp [ptentC, ptent_eq]

lemma ptentC_coeff (σ : ℝ) (hσ : 0 < σ) (hσ' : σ ≤ 1 / 2) (n : ℤ) :
    fourierCoeff (ptentC σ) n = (ptentCoeff σ n : ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral _ _ (-(1/2 : ℝ))]
  have hcont : ∀ g : ℝ → ℂ, Continuous g → ∀ a b : ℝ, IntervalIntegrable g MeasureTheory.volume a b :=
    fun g hg a b => hg.intervalIntegrable a b
  have key : ∫ x in (-(1/2:ℝ))..(-(1/2:ℝ)) + 1, @fourier 1 (-n) (x : AddCircle (1:ℝ)) • ptentC σ x
      = ∫ x in (-σ)..σ, (tent σ x : ℂ) * Spec.e (-((n:ℝ) * x)) := by
    have hfe : ∀ x : ℝ, @fourier 1 (-n) (x : AddCircle (1:ℝ)) = Spec.e (-((n:ℝ) * x)) := by
      intro x
      rw [fourier_coe_apply]
      unfold Spec.e
      congr 1
      push_cast
      ring
    have hF : Continuous fun x : ℝ => (tent σ x : ℂ) * Spec.e (-((n:ℝ) * x)) := by
      have h1 : Continuous fun t : ℝ => (tent σ t : ℂ) := by
        apply Complex.continuous_ofReal.comp
        unfold tent; fun_prop
      have h2 : Continuous fun t : ℝ => Spec.e (-((n:ℝ) * t)) := by
        unfold Spec.e
        apply Complex.continuous_exp.comp
        fun_prop
      exact h1.mul h2
    have step1 : ∫ x in (-(1/2:ℝ))..(-(1/2:ℝ)) + 1, @fourier 1 (-n) (x : AddCircle (1:ℝ)) • ptentC σ x
        = ∫ x in (-(1/2:ℝ))..(-(1/2:ℝ)) + 1, (tent σ x : ℂ) * Spec.e (-((n:ℝ) * x)) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      simp only
      rw [hfe, ptentC_coe, ptent_eq_tent σ x (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2])]
      rw [smul_eq_mul, mul_comm]
    rw [step1]
    have hz : ∀ a b : ℝ, σ ≤ a → a ≤ b →
        ∫ x in a..b, (tent σ x : ℂ) * Spec.e (-((n:ℝ) * x)) = 0 := by
      intro a b ha hab
      have : ∀ x ∈ Set.uIcc a b, (tent σ x : ℂ) * Spec.e (-((n:ℝ) * x)) = 0 := by
        intro x hx
        rw [Set.uIcc_of_le hab] at hx
        rw [tent_zero_of σ x hσ (by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1])]
        simp
      rw [intervalIntegral.integral_congr this]; simp
    have hz' : ∀ a b : ℝ, b ≤ -σ → a ≤ b →
        ∫ x in a..b, (tent σ x : ℂ) * Spec.e (-((n:ℝ) * x)) = 0 := by
      intro a b hb hab
      have : ∀ x ∈ Set.uIcc a b, (tent σ x : ℂ) * Spec.e (-((n:ℝ) * x)) = 0 := by
        intro x hx
        rw [Set.uIcc_of_le hab] at hx
        rw [tent_zero_of σ x hσ (by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2])]
        simp
      rw [intervalIntegral.integral_congr this]; simp
    have e1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont _ hF (-(1/2:ℝ)) (-σ)) (hcont _ hF (-σ) ((-(1/2:ℝ)) + 1))
    have e2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont _ hF (-σ) σ) (hcont _ hF σ ((-(1/2:ℝ)) + 1))
    rw [← e1, ← e2, hz' (-(1/2:ℝ)) (-σ) le_rfl (by linarith),
      hz σ ((-(1/2:ℝ)) + 1) le_rfl (by linarith)]
    simp
  rw [key]
  by_cases hn : n = 0
  · subst hn
    have h0 := tent_fourier_zero σ hσ
    have : ∀ t : ℝ, (tent σ t : ℂ) * Spec.e (-(((0:ℤ):ℝ) * t)) = ((tent σ t : ℝ) : ℂ) := by
      intro t; simp [Spec.e]
    simp only [this]
    rw [intervalIntegral.integral_ofReal, h0]
    simp [ptentCoeff]
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [tent_fourier σ hσ n hn', ptentCoeff, if_neg hn]
    simp

theorem ptentCoeff_summable (σ : ℝ) (hσ : 0 < σ) : Summable (fun n : ℤ => ptentCoeff σ n) := by
  have hg : Summable (fun n : ℤ => (1 / (Real.pi ^ 2 * σ ^ 2)) * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)).mul_left _
  refine Summable.of_norm_bounded_eventually hg ?_
  have : ∀ᶠ n : ℤ in Filter.cofinite, n ≠ 0 := Filter.eventually_cofinite_ne 0
  filter_upwards [this] with n hn
  rw [Real.norm_of_nonneg (ptentCoeff_nonneg σ n)]
  refine (ptentCoeff_le σ hσ n hn).trans (le_of_eq ?_)
  field_simp

theorem ptent_hasSum (σ : ℝ) (hσ : 0 < σ) (hσ' : σ ≤ 1 / 2) (t : ℝ) :
    HasSum (fun n : ℤ => (ptentCoeff σ n : ℂ) * Spec.e (n * t)) (ptent σ t : ℂ) := by
  have hs : Summable (fourierCoeff (ptentC σ)) := by
    have : fourierCoeff (ptentC σ) = fun n : ℤ => (ptentCoeff σ n : ℂ) := by
      funext n; exact ptentC_coeff σ hσ hσ' n
    rw [this]
    exact Complex.summable_ofReal.mpr (ptentCoeff_summable σ hσ)
  have h := has_pointwise_sum_fourier_series_of_summable hs (t : AddCircle (1:ℝ))
  rw [ptentC_coe] at h
  convert h using 2 with n
  rw [ptentC_coeff σ hσ hσ' n, smul_eq_mul, fourier_coe_apply]
  unfold Spec.e
  congr 2
  push_cast
  ring

/-- absolute Fourier mass `= K_σ(0) = σ⁻¹`. -/
theorem ptent_mass (σ : ℝ) (hσ : 0 < σ) (hσ' : σ ≤ 1 / 2) :
    HasSum (fun n : ℤ => ptentCoeff σ n) σ⁻¹ := by
  have h := ptent_hasSum σ hσ hσ' 0
  have h0 : ptent σ 0 = σ⁻¹ := by simp [ptent, dist1]
  rw [h0] at h
  have h' : HasSum (fun n : ℤ => ((ptentCoeff σ n : ℝ) : ℂ)) ((σ⁻¹ : ℝ) : ℂ) := by
    convert h using 2 with n
    simp [Spec.e]
  exact Complex.hasSum_ofReal.mp h'

end H4
