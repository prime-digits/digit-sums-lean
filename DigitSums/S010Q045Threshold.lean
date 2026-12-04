import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# S010 Rung 3 Below 4/5 — Q045 Threshold Algebra

Formal verification of the threshold algebra in
`notes/exchange/out/gemini/Q045/s010_rung3_below_4_5_v1.md` (`md5 f79df477`):
1. `sigmaCrit = (√7 - 2) / 3` is the unique root in `(0, 1)` of `3σ² + 4σ - 1 = 0`.
2. For `σ ≥ 0`, `μ₁^(Fourier)(σ) = (3σ + 2σ²)/(2 + σ) < 1/3 ↔ σ < (√7 - 2)/3`.
3. Theorem A compatibility: for `0 ≤ σ < (√7 - 2)/3` and `0 ≤ α ≤ σ`, all five
   Lemma 14.4 inequalities hold, `1 - 2σ > 1/2`, and `2 μ₁^(Fourier)(σ) < 1 - μ₁^(Fourier)(σ)`.
4. Alternative region (`μ₁^(L15.2)`): for `0 ≤ σ < 1/4`, `0 ≤ α ≤ σ`, and
   `α < 8/9 - (10/3)σ`, `μ₁^(L15.2)(σ, α) < 1/3`, `2 μ₁^(L15.2) < 1 - μ₁^(L15.2)`,
   and all five Lemma 14.4 inequalities hold.
-/

namespace DigitSums.S010Q045Threshold

/-- Critical threshold `σ_crit = (√7 - 2) / 3`. -/
noncomputable def sigmaCrit : ℝ := (Real.sqrt 7 - 2) / 3

/-- Fourier Type I/II upper exponent `μ₁^(Fourier)(σ) = (3σ + 2σ²) / (2 + σ)`. -/
noncomputable def mu1Fourier (σ : ℝ) : ℝ := (3 * σ + 2 * σ ^ 2) / (2 + σ)

/-- Lemma 15.2 upper exponent `μ₁^(L15.2)(σ, α)`. -/
noncomputable def mu1L152 (σ α : ℝ) : ℝ :=
  max ((5 / 4) * σ + (3 / 8) * α) ((5 * σ + (1 / 2) * α - 1 / 2) / 3)

lemma sq_sqrt_seven : Real.sqrt 7 ^ 2 = 7 :=
  Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)

lemma sqrt_seven_bounds : (2645 / 1000 : ℝ) < Real.sqrt 7 ∧ Real.sqrt 7 < 2646 / 1000 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- Numeric localization `0.215 < (√7 - 2)/3 < 0.216 < 1/4`. -/
theorem sigmaCrit_bounds :
    (215 / 1000 : ℝ) < sigmaCrit ∧ sigmaCrit < 216 / 1000 ∧ sigmaCrit < 1 / 4 := by
  have ⟨hlo, hhi⟩ := sqrt_seven_bounds
  unfold sigmaCrit
  refine ⟨by linarith, by linarith, by linarith⟩

/-- `sigmaCrit` is a root of `3σ² + 4σ - 1 = 0`. -/
theorem sigmaCrit_is_root : 3 * sigmaCrit ^ 2 + 4 * sigmaCrit - 1 = 0 := by
  unfold sigmaCrit
  have h7 : Real.sqrt 7 ^ 2 = 7 := sq_sqrt_seven
  nlinarith

/-- `sigmaCrit` is the unique root of `3σ² + 4σ - 1 = 0` in `(0, 1)`. -/
theorem sigmaCrit_unique_root_in_unit {σ : ℝ} (h0 : 0 < σ) :
    3 * σ ^ 2 + 4 * σ - 1 = 0 ↔ σ = sigmaCrit := by
  constructor
  · intro h
    have hpos : 0 < sigmaCrit := by
      have ⟨hlo, _, _⟩ := sigmaCrit_bounds
      linarith
    have hroot : 3 * sigmaCrit ^ 2 + 4 * sigmaCrit - 1 = 0 := sigmaCrit_is_root
    have hfac : (σ - sigmaCrit) * (3 * (σ + sigmaCrit) + 4) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith
    · linarith
  · intro h
    rw [h]
    exact sigmaCrit_is_root

/-- For `σ ≥ 0`, `3σ² + 4σ - 1 < 0 ↔ σ < (√7 - 2) / 3`. -/
theorem quad_lt_zero_iff {σ : ℝ} (h0 : 0 ≤ σ) :
    3 * σ ^ 2 + 4 * σ - 1 < 0 ↔ σ < sigmaCrit := by
  have hpos : 0 < sigmaCrit := by
    have ⟨hlo, _, _⟩ := sigmaCrit_bounds
    linarith
  have hroot : 3 * sigmaCrit ^ 2 + 4 * sigmaCrit - 1 = 0 := sigmaCrit_is_root
  have hfac : 3 * σ ^ 2 + 4 * σ - 1 = (σ - sigmaCrit) * (3 * (σ + sigmaCrit) + 4) := by
    linarith
  rw [hfac]
  have hsum : 0 < 3 * (σ + sigmaCrit) + 4 := by linarith
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- For `σ ≥ 0`, `μ₁^(Fourier)(σ) < 1/3 ↔ 3σ² + 4σ - 1 < 0 ↔ σ < (√7 - 2)/3`. -/
theorem mu1Fourier_lt_one_third_iff {σ : ℝ} (h0 : 0 ≤ σ) :
    mu1Fourier σ < 1 / 3 ↔ σ < sigmaCrit := by
  unfold mu1Fourier
  have hden : 0 < 2 + σ := by linarith
  rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 3)]
  have hlin : (3 * σ + 2 * σ ^ 2) * 3 < 1 * (2 + σ) ↔ 3 * σ ^ 2 + 4 * σ - 1 < 0 := by
    constructor <;> intro h <;> linarith
  rw [hlin]
  exact quad_lt_zero_iff h0

/-- Theorem A compatibility on `0 ≤ σ < (√7 - 2)/3`, `0 ≤ α ≤ σ`, `γ = (1 - α)/2`:
all five Lemma 14.4 inequalities hold, `1 - 2σ > 1/2`, `μ₁^(Fourier)(σ) < 1/3`,
and `2 μ₁^(Fourier)(σ) < 1 - μ₁^(Fourier)(σ)`. -/
theorem q045_theorem_A_compatibility {σ α : ℝ}
    (hσ0 : 0 ≤ σ) (hσ : σ < sigmaCrit) (_hα0 : 0 ≤ α) (hασ : α ≤ σ) :
    let γ := (1 - α) / 2
    σ < 1 / 4 ∧
    1 - 2 * σ > 1 / 2 ∧
    2 * σ + α < 1 ∧
    2 * σ ^ 2 + 3 * σ < 1 ∧
    (1 - α) / 3 > σ ∧
    5 * σ - 1 - γ < 0 ∧
    10 * σ + α < 3 ∧
    mu1Fourier σ < 1 / 3 ∧
    2 * mu1Fourier σ < 1 - mu1Fourier σ := by
  intro γ
  have ⟨_, _, hcrit⟩ := sigmaCrit_bounds
  have hσ4 : σ < 1 / 4 := lt_trans hσ hcrit
  have hμ : mu1Fourier σ < 1 / 3 := (mu1Fourier_lt_one_third_iff hσ0).mpr hσ
  refine ⟨hσ4, by linarith, by linarith, ?_, by linarith, ?_, by linarith, hμ, by linarith⟩
  · nlinarith
  · dsimp [γ]
    linarith

/-- Alternative region for `μ₁^(L15.2)`: on `0 ≤ σ < 1/4`, `0 ≤ α ≤ σ`,
`α < 8/9 - (10/3)σ`, both branches of `μ₁^(L15.2)` are `< 1/3`,
`2 μ₁^(L15.2) < 1 - μ₁^(L15.2)`, `1 - 2σ > 1/2`, and all five Lemma 14.4
inequalities hold. -/
theorem q045_alternative_region {σ α : ℝ}
    (hσ0 : 0 ≤ σ) (hσ4 : σ < 1 / 4) (_hα0 : 0 ≤ α) (hασ : α ≤ σ)
    (hreg : α < 8 / 9 - (10 / 3) * σ) :
    let γ := (1 - α) / 2
    (5 / 4) * σ + (3 / 8) * α < 1 / 3 ∧
    (5 * σ + (1 / 2) * α - 1 / 2) / 3 < 1 / 3 ∧
    mu1L152 σ α < 1 / 3 ∧
    2 * mu1L152 σ α < 1 - mu1L152 σ α ∧
    1 - 2 * σ > 1 / 2 ∧
    2 * σ + α < 1 ∧
    2 * σ ^ 2 + 3 * σ < 1 ∧
    (1 - α) / 3 > σ ∧
    5 * σ - 1 - γ < 0 ∧
    10 * σ + α < 3 := by
  intro γ
  have hb1 : (5 / 4) * σ + (3 / 8) * α < 1 / 3 := by linarith
  have hb2 : (5 * σ + (1 / 2) * α - 1 / 2) / 3 < 1 / 3 := by linarith
  have hμ : mu1L152 σ α < 1 / 3 := max_lt hb1 hb2
  refine ⟨hb1, hb2, hμ, by linarith, by linarith, by linarith, ?_, by linarith, ?_, by linarith⟩
  · nlinarith
  · dsimp [γ]
    linarith

#print axioms sigmaCrit_bounds
#print axioms sigmaCrit_is_root
#print axioms sigmaCrit_unique_root_in_unit
#print axioms quad_lt_zero_iff
#print axioms mu1Fourier_lt_one_third_iff
#print axioms q045_theorem_A_compatibility
#print axioms q045_alternative_region

end DigitSums.S010Q045Threshold
