import Mathlib

/-!
# L035 (P15 / D13, W03 v2): Explicit Admissible Exponent `δ` for `(g₁, g₂) = (2, 3)`

Source: `notes/exchange/out/gemini/SERIES-WEAKNESS-REMEDIATION/W03_v2_D13_source_diff.md`
(referee check `R199`, Corollary `cor:w03_explicit_delta_23` and Appendix `app:w03_explicit_delta_23`).

This module verifies arithmetically, with zero `sorry` and zero custom axioms, every explicit
inequality in the W03 v2 parameter chain for `(g₁, g₂) = (2, 3)`:
0. Certified logarithmic bounds: `0.693147 < ln 2 < 0.693148`, `1.098612 < ln 3 < 1.098613`,
   and `1.58496 < ℓ₁(3) = ln 3 / ln 2 < 1.584966`.
1. Step 1: Certified `U²`- and `U⁴`-exponents `σ̲_k(g₁, Δ)` for `g₁ ∈ {2, 3}`, `k ∈ {2, 4}`.
2. Step 2: Explicit Type II saving `δ₂` (`B = 2`, `ε = 1/5`) across Regime I (`W = 1`) and
   Regime II (`W > 1`), verifying all parameter constraints and the certified bounds
   `δ₂(2, Δ₁) ≥ 1.845171 × 10⁻¹⁷ Δ₁²` and `δ₂(3, Δ₂) ≥ 2.923922 × 10⁻²² Δ₂²`.
3. Step 3: Explicit Type I saving `δ₁` (`B = 2`, `ε = 1/20`, `d ≤ X^{2/5}`) across Case 1
   (`1 ≤ D ≤ X^{ε₀}`) and Case 2 (`X^{ε₀} < D ≤ X^{2/5}`), including the full `(L/D')²`
   prefactor, `c₁^{I,2} = c₂^{I,2} = c₄'^{I,2} = σ̲₂ σ̲₄ / 8000`, the `U⁴`-saving lower bound
   `≥ 0.00045 σ̲₂ σ̲₄ > c₁^{I,2}` (and `> 0.000523 σ̲₂ σ̲₄` for `g₁ = 3`), and the certified bounds
   `δ₁(2, Δ₁) ≥ 2.888473 × 10⁻²² Δ₁⁴` and `δ₁(3, Δ₂) ≥ 2.225787 × 10⁻²⁸ Δ₂⁴`.
4. Step 4 & Corollary `cor:w03_explicit_delta_23`: Vaughan assembly (`δ₁ < δ₂ / 5` by `> 10⁴×`),
   general exponent `max(10⁻²² Δ₁⁴, 10⁻²⁹ Δ₂⁴)`, `Δ₁ = 1/2` specialization
   (`≥ 1.805295 × 10⁻²³ > 1.8 × 10⁻²³ > 10⁻²³`), residue-class character lower bound
   `min(10⁻²² q₁⁻⁴, 10⁻²⁹ q₂⁻⁴)` for `q₁ ≥ 2` and odd `q₂ ≥ 3`, and `(q₁, q₂) = (2, 3)`
   specialization (`≥ 2.747885 × 10⁻³⁰ > 2.7478 × 10⁻³⁰ > 10⁻³⁰`).
-/

namespace DigitSums
namespace P15ExplicitDelta23

open Real Finset

/-! ## 0. Certified logarithmic bounds -/

/-- Certified lower and upper bounds `0.693147 < ln 2 < 0.693148`. -/
theorem log_two_bounds : (0.693147 : ℝ) < Real.log 2 ∧ Real.log 2 < 0.693148 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> linarith

/-- Certified bounds `0.405465 < ln (3 / 2) < 0.40546515` via `Real.exp_bound` at `n = 8`. -/
theorem log_three_halves_bounds :
    (0.405465 : ℝ) < Real.log (3 / 2) ∧ Real.log (3 / 2) < 0.40546515 := by
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3 / 2)]
    have hb := Real.exp_bound (x := (0.405465 : ℝ)) (n := 8) (by norm_num) (by norm_num)
    have hsum : ∑ m ∈ Finset.range 8, (0.405465 : ℝ) ^ m / (m.factorial : ℝ) +
        |(0.405465 : ℝ)| ^ 8 * ((8 + 1 : ℕ) / ((8 : ℕ).factorial * 8)) < 3 / 2 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith [(abs_le.mp hb).2]
  · rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 3 / 2)]
    have hb := Real.exp_bound (x := (0.40546515 : ℝ)) (n := 8) (by norm_num) (by norm_num)
    have hsum : (3 / 2 : ℝ) < ∑ m ∈ Finset.range 8, (0.40546515 : ℝ) ^ m / (m.factorial : ℝ) -
        |(0.40546515 : ℝ)| ^ 8 * ((8 + 1 : ℕ) / ((8 : ℕ).factorial * 8)) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith [(abs_le.mp hb).1]

/-- Tighter upper bound `ln 3 < 1.09861234` (needed for 7-digit Step 1 constants). -/
theorem log_three_lt_tight : Real.log 3 < 1.09861234 := by
  have h2_hi := Real.log_two_lt_d9
  have h32 := log_three_halves_bounds.2
  have heq : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  linarith

/-- Certified lower and upper bounds `1.098612 < ln 3 < 1.098613`. -/
theorem log_three_bounds : (1.098612 : ℝ) < Real.log 3 ∧ Real.log 3 < 1.098613 := by
  have h2_lo := Real.log_two_gt_d9
  have h32 := log_three_halves_bounds
  have h3u := log_three_lt_tight
  have heq : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  constructor <;> linarith

/-- `ℓ₁(g₁) := log₂ g₁ = ln g₁ / ln 2`. -/
noncomputable def ell1 (g₁ : ℕ) : ℝ := Real.log g₁ / Real.log 2

theorem ell1_two : ell1 2 = 1 := by
  unfold ell1
  have hpos : (0 : ℝ) < Real.log 2 := by linarith [log_two_bounds.1]
  exact div_self (ne_of_gt hpos)

/-- Certified bounds `1.58496 < ℓ₁(3) < 1.584966`. -/
theorem ell1_three_bounds : (1.58496 : ℝ) < ell1 3 ∧ ell1 3 < 1.584966 := by
  unfold ell1
  obtain ⟨h2l, h2u⟩ := log_two_bounds
  obtain ⟨h3l, h3u⟩ := log_three_bounds
  have h2pos : (0 : ℝ) < Real.log 2 := by linarith
  constructor
  · rw [lt_div_iff₀ h2pos]; norm_num at h2u h3l ⊢; linarith
  · rw [div_lt_iff₀ h2pos]; norm_num at h2l h3u ⊢; linarith

/-! ## Step 1: Certified `U²`- and `U⁴`-exponents -/

/-- `m₀(g₁, k) := ⌊log_{g₁} k⌋ + 1` as in Appendix `app:w03_explicit_delta_23`, Step 1. -/
def m0 (g₁ k : ℕ) : ℕ := Nat.log g₁ k + 1

/-- `m(g₁, k) := m₀ + k + 1`. -/
def mParam (g₁ k : ℕ) : ℕ := m0 g₁ k + k + 1

theorem mParam_values :
    m0 2 2 = 2 ∧ mParam 2 2 = 5 ∧
    m0 2 4 = 3 ∧ mParam 2 4 = 8 ∧
    m0 3 2 = 1 ∧ mParam 3 2 = 4 ∧
    m0 3 4 = 2 ∧ mParam 3 4 = 7 := by
  unfold mParam m0
  have h22 : Nat.log 2 2 = 1 := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by norm_num) (by norm_num))
    · exact Nat.le_log_of_pow_le (by norm_num) (by norm_num)
  have h24 : Nat.log 2 4 = 2 := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by norm_num) (by norm_num))
    · exact Nat.le_log_of_pow_le (by norm_num) (by norm_num)
  have h32 : Nat.log 3 2 = 0 := Nat.log_eq_zero_iff.mpr (Or.inl (by norm_num))
  have h34 : Nat.log 3 4 = 1 := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by norm_num) (by norm_num))
    · exact Nat.le_log_of_pow_le (by norm_num) (by norm_num)
  omega

/-- Lower bound `σ̲_k(g₁, Δ) := 4 Δ² / (m · g₁^{(k+1)m} · ln g₁)`. -/
noncomputable def sigmaBar (g₁ k : ℕ) (Δ : ℝ) : ℝ :=
  4 * Δ ^ 2 / ((mParam g₁ k : ℝ) * (g₁ : ℝ) ^ ((k + 1) * mParam g₁ k) * Real.log g₁)

/-- Step 1 certified bounds for `g₁ = 2`:
`σ̲₂(2, Δ₁) ≥ 3.522201 × 10⁻⁵ Δ₁²` and `σ̲₄(2, Δ₁) ≥ 6.560610 × 10⁻¹³ Δ₁²`. -/
theorem step1_sigma_two (Δ₁ : ℝ) :
    (3.522201e-5 : ℝ) * Δ₁ ^ 2 ≤ sigmaBar 2 2 Δ₁ ∧
    (6.560610e-13 : ℝ) * Δ₁ ^ 2 ≤ sigmaBar 2 4 Δ₁ := by
  have h2l := log_two_bounds.1
  have h2u : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hm := mParam_values
  have hΔ : 0 ≤ Δ₁ ^ 2 := sq_nonneg Δ₁
  unfold sigmaBar
  rw [hm.2.1, hm.2.2.2.1]
  have h2pos : (0 : ℝ) < Real.log 2 := by linarith
  constructor
  · have hcoeff : (3.522201e-5 : ℝ) ≤ 4 / ((5 : ℝ) * (2 : ℝ) ^ ((2 + 1) * 5) * Real.log 2) := by
      rw [le_div_iff₀ (by positivity)]
      calc (3.522201e-5 : ℝ) * ((5 : ℝ) * (2 : ℝ) ^ ((2 + 1) * 5) * Real.log 2)
          ≤ (3.522201e-5 : ℝ) * ((5 : ℝ) * (2 : ℝ) ^ ((2 + 1) * 5) * 0.6931471808) := by gcongr
        _ ≤ 4 := by norm_num
    calc (3.522201e-5 : ℝ) * Δ₁ ^ 2
        ≤ (4 / ((5 : ℝ) * (2 : ℝ) ^ ((2 + 1) * 5) * Real.log 2)) * Δ₁ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff hΔ
      _ = 4 * Δ₁ ^ 2 / ((5 : ℝ) * (2 : ℝ) ^ ((2 + 1) * 5) * Real.log 2) := by ring
  · have hcoeff : (6.560610e-13 : ℝ) ≤ 4 / ((8 : ℝ) * (2 : ℝ) ^ ((4 + 1) * 8) * Real.log 2) := by
      rw [le_div_iff₀ (by positivity)]
      calc (6.560610e-13 : ℝ) * ((8 : ℝ) * (2 : ℝ) ^ ((4 + 1) * 8) * Real.log 2)
          ≤ (6.560610e-13 : ℝ) * ((8 : ℝ) * (2 : ℝ) ^ ((4 + 1) * 8) * 0.6931471808) := by gcongr
        _ ≤ 4 := by norm_num
    calc (6.560610e-13 : ℝ) * Δ₁ ^ 2
        ≤ (4 / ((8 : ℝ) * (2 : ℝ) ^ ((4 + 1) * 8) * Real.log 2)) * Δ₁ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff hΔ
      _ = 4 * Δ₁ ^ 2 / ((8 : ℝ) * (2 : ℝ) ^ ((4 + 1) * 8) * Real.log 2) := by ring

/-- Step 1 certified bounds for `g₁ = 3`:
`σ̲₂(3, Δ₂) ≥ 1.712775 × 10⁻⁶ Δ₂²` and `σ̲₄(3, Δ₂) ≥ 1.039617 × 10⁻¹⁷ Δ₂²`. -/
theorem step1_sigma_three (Δ₂ : ℝ) :
    (1.712775e-6 : ℝ) * Δ₂ ^ 2 ≤ sigmaBar 3 2 Δ₂ ∧
    (1.039617e-17 : ℝ) * Δ₂ ^ 2 ≤ sigmaBar 3 4 Δ₂ := by
  have h3l := log_three_bounds.1
  have h3u := log_three_lt_tight
  have hm := mParam_values
  have hΔ : 0 ≤ Δ₂ ^ 2 := sq_nonneg Δ₂
  unfold sigmaBar
  rw [hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.2]
  have h3pos : (0 : ℝ) < Real.log 3 := by linarith
  constructor
  · have hcoeff : (1.712775e-6 : ℝ) ≤ 4 / ((4 : ℝ) * (3 : ℝ) ^ ((2 + 1) * 4) * Real.log 3) := by
      rw [le_div_iff₀ (by positivity)]
      calc (1.712775e-6 : ℝ) * ((4 : ℝ) * (3 : ℝ) ^ ((2 + 1) * 4) * Real.log 3)
          ≤ (1.712775e-6 : ℝ) * ((4 : ℝ) * (3 : ℝ) ^ ((2 + 1) * 4) * 1.09861234) := by gcongr
        _ ≤ 4 := by norm_num
    calc (1.712775e-6 : ℝ) * Δ₂ ^ 2
        ≤ (4 / ((4 : ℝ) * (3 : ℝ) ^ ((2 + 1) * 4) * Real.log 3)) * Δ₂ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff hΔ
      _ = 4 * Δ₂ ^ 2 / ((4 : ℝ) * (3 : ℝ) ^ ((2 + 1) * 4) * Real.log 3) := by ring
  · have hcoeff : (1.039617e-17 : ℝ) ≤ 4 / ((7 : ℝ) * (3 : ℝ) ^ ((4 + 1) * 7) * Real.log 3) := by
      rw [le_div_iff₀ (by positivity)]
      calc (1.039617e-17 : ℝ) * ((7 : ℝ) * (3 : ℝ) ^ ((4 + 1) * 7) * Real.log 3)
          ≤ (1.039617e-17 : ℝ) * ((7 : ℝ) * (3 : ℝ) ^ ((4 + 1) * 7) * 1.09861234) := by gcongr
        _ ≤ 4 := by norm_num
    calc (1.039617e-17 : ℝ) * Δ₂ ^ 2
        ≤ (4 / ((7 : ℝ) * (3 : ℝ) ^ ((4 + 1) * 7) * Real.log 3)) * Δ₂ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff hΔ
      _ = 4 * Δ₂ ^ 2 / ((7 : ℝ) * (3 : ℝ) ^ ((4 + 1) * 7) * Real.log 3) := by ring

/-- Upper bounds on `σ̲₂` and `σ̲₄` for `|Δ| ≤ 1/2`. -/
theorem sigmaBar_upper_bounds {Δ : ℝ} (hΔ : |Δ| ≤ 1 / 2) :
    sigmaBar 2 2 Δ ≤ 1e-5 ∧ sigmaBar 2 4 Δ ≤ 1e-12 ∧
    sigmaBar 3 2 Δ ≤ 1e-6 ∧ sigmaBar 3 4 Δ ≤ 1e-16 := by
  obtain ⟨h2l, _⟩ := log_two_bounds
  obtain ⟨h3l, _⟩ := log_three_bounds
  have hm := mParam_values
  have hsq : Δ ^ 2 ≤ 1 / 4 := by
    have : Δ ^ 2 = |Δ| ^ 2 := (sq_abs Δ).symm
    nlinarith [abs_nonneg Δ]
  have h2pos : (0 : ℝ) < Real.log 2 := by linarith
  have h3pos : (0 : ℝ) < Real.log 3 := by linarith
  unfold sigmaBar
  rw [hm.2.1, hm.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]; norm_num at h2l ⊢; nlinarith
  · rw [div_le_iff₀ (by positivity)]; norm_num at h2l ⊢; nlinarith
  · rw [div_le_iff₀ (by positivity)]; norm_num at h3l ⊢; nlinarith
  · rw [div_le_iff₀ (by positivity)]; norm_num at h3l ⊢; nlinarith

/-- Positivity of `σ̲_k(g₁, Δ)` for `g₁ ∈ {2, 3}`, `k ∈ {2, 4}`, `Δ > 0`. -/
theorem sigmaBar_pos {g₁ k : ℕ} {Δ : ℝ} (hg : g₁ = 2 ∨ g₁ = 3) (hk : k = 2 ∨ k = 4) (hΔ : 0 < Δ) :
    0 < sigmaBar g₁ k Δ := by
  rcases hg with rfl | rfl <;> rcases hk with rfl | rfl
  · linarith [(step1_sigma_two Δ).1, sq_pos_of_pos hΔ]
  · linarith [(step1_sigma_two Δ).2, sq_pos_of_pos hΔ]
  · linarith [(step1_sigma_three Δ).1, sq_pos_of_pos hΔ]
  · linarith [(step1_sigma_three Δ).2, sq_pos_of_pos hΔ]

/-! ## Step 2: Explicit Type II saving `δ₂` (`B = 2`, `ε = 1/5`) -/

/-- Type II parameters from Appendix `app:w03_explicit_delta_23`, Step 2. -/
noncomputable def eta2 (σ₄ : ℝ) : ℝ := σ₄ / 800
noncomputable def c3_II : ℝ := 1 / 5
noncomputable def c0_II (σ₄ ℓ₁ : ℝ) : ℝ := σ₄ / (10000 * ℓ₁)
noncomputable def c1_II (σ₄ : ℝ) : ℝ := σ₄ / 4000
noncomputable def c6_II (σ₄ : ℝ) : ℝ := σ₄ / 2000

/-- Regime I block length `K_I = (1/5 - c₀ + c₁ + c₂) / (2 ℓ₁)`. -/
noncomputable def K_I (σ₄ ℓ₁ : ℝ) : ℝ := (1 / 5 - c0_II σ₄ ℓ₁ + c1_II σ₄ + c1_II σ₄) / (2 * ℓ₁)

/-- Regime I Vaughan term `E_V^I = c₃ K_I - c₀`. -/
noncomputable def E_V_I (σ₄ ℓ₁ : ℝ) : ℝ := c3_II * K_I σ₄ ℓ₁ - c0_II σ₄ ℓ₁

/-- Regime I `U⁴`-saving inside the 8th power:
`σ₄ (1 - c₃) / 16 · (1/5 - c₀ + c₁ + c₂) - 2 (c₁ + c₂) - c₀ ℓ₁`. -/
noncomputable def U4_saving_I (σ₄ ℓ₁ : ℝ) : ℝ :=
  σ₄ * (1 - c3_II) / 16 * (1 / 5 - c0_II σ₄ ℓ₁ + c1_II σ₄ + c1_II σ₄) -
    2 * (c1_II σ₄ + c1_II σ₄) - c0_II σ₄ ℓ₁ * ℓ₁

/-- Regime II weight exponent `E_W = 2 η₂ + 2 c₀ ℓ₁ + c₁ + c₂ + c₄`. -/
noncomputable def E_W (σ₄ ℓ₁ : ℝ) : ℝ :=
  2 * eta2 σ₄ + 2 * c0_II σ₄ ℓ₁ * ℓ₁ + c1_II σ₄ + c1_II σ₄ + c1_II σ₄

/-- Regime II `U⁴`-saving inside the 8th power (carrying `W^6`):
`σ₄ (1 - c₃) / 16 · (1/2 - η₂ - c₀ + c₁ + c₂) - 6 E_W - 2 (c₁ + c₂) - c₀ ℓ₁`. -/
noncomputable def U4_saving_II (σ₄ ℓ₁ : ℝ) : ℝ :=
  σ₄ * (1 - c3_II) / 16 * (1 / 2 - eta2 σ₄ - c0_II σ₄ ℓ₁ + c1_II σ₄ + c1_II σ₄) -
    6 * E_W σ₄ ℓ₁ - 2 * (c1_II σ₄ + c1_II σ₄) - c0_II σ₄ ℓ₁ * ℓ₁

/-- Admissible Type II saving `δ₂ := (9/10) min(c₀/2, E_8^I / 8, E_8^II / 8)`
with `E_8^I = E_8^II = c₁ = σ₄ / 4000`. -/
noncomputable def delta2 (σ₄ ℓ₁ : ℝ) : ℝ :=
  (9 / 10 : ℝ) * min (c0_II σ₄ ℓ₁ / 2) (min (c1_II σ₄ / 8) (c1_II σ₄ / 8))

/-- **Step 2 (Regimes I & II)**: Every inequality in Step 2 of `W03_v2_D13_source_diff.md` holds
whenever `0 < σ₄ ≤ 10⁻¹¹`, `1 ≤ ℓ₁ ≤ 2`, and `0 < ln_g2 ≤ 2`. -/
theorem step2_typeII_checks {σ₄ ℓ₁ ln_g2 : ℝ}
    (hσ_pos : 0 < σ₄) (hσ_le : σ₄ ≤ 1e-11)
    (hℓ_lo : 1 ≤ ℓ₁) (_hℓ_hi : ℓ₁ ≤ 2)
    (_hg2_pos : 0 < ln_g2) (hg2_hi : ln_g2 ≤ 2) :
    -- Regime I:
    (2 * c0_II σ₄ ℓ₁ * ℓ₁ + c1_II σ₄ + c1_II σ₄ + c1_II σ₄ = 0.00095 * σ₄) ∧
    (0.00095 * σ₄ ≤ 0.0025 * σ₄) ∧
    (0.0025 * σ₄ = 2 * eta2 σ₄) ∧
    (c0_II σ₄ ℓ₁ < K_I σ₄ ℓ₁ / 4) ∧
    (0 < E_V_I σ₄ ℓ₁) ∧
    (0.008 * σ₄ < U4_saving_I σ₄ ℓ₁) ∧
    (c1_II σ₄ < 0.008 * σ₄) ∧
    -- Regime II:
    (E_W σ₄ ℓ₁ = 0.00345 * σ₄) ∧
    (c6_II σ₄ * ln_g2 + c1_II σ₄ < 1 / 2 - eta2 σ₄ - E_W σ₄ ℓ₁) ∧
    (0.0031 * σ₄ < U4_saving_II σ₄ ℓ₁) ∧
    (c1_II σ₄ < 0.0031 * σ₄) ∧
    -- Final δ₂ ≤ η₂:
    (delta2 σ₄ ℓ₁ ≤ eta2 σ₄) := by
  have hℓ_ne : ℓ₁ ≠ 0 := by linarith
  have hc0_mul : c0_II σ₄ ℓ₁ * ℓ₁ = σ₄ / 10000 := by
    unfold c0_II; field_simp [hℓ_ne]
  have hc0_le : c0_II σ₄ ℓ₁ ≤ σ₄ / 10000 := by
    unfold c0_II
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hc0_pos : 0 < c0_II σ₄ ℓ₁ := by unfold c0_II; positivity
  have hEW_eq : E_W σ₄ ℓ₁ = 0.00345 * σ₄ := by
    unfold E_W eta2 c1_II; rw [mul_assoc, hc0_mul]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hEW_eq, ?_, ?_, ?_, ?_⟩
  · unfold c1_II; rw [mul_assoc, hc0_mul]; ring
  · linarith
  · unfold eta2; ring
  · unfold K_I c1_II
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 4), lt_div_iff₀ (by positivity : 0 < 2 * ℓ₁)]
    nlinarith
  · unfold E_V_I c3_II K_I c1_II
    have hmul : c0_II σ₄ ℓ₁ * (2 * ℓ₁) < 1 / 5 * (1 / 5 - c0_II σ₄ ℓ₁ + σ₄ / 4000 + σ₄ / 4000) := by
      nlinarith
    have hdiv : c0_II σ₄ ℓ₁ < 1 / 5 * ((1 / 5 - c0_II σ₄ ℓ₁ + σ₄ / 4000 + σ₄ / 4000) / (2 * ℓ₁)) := by
      rw [← mul_div_assoc, lt_div_iff₀ (by positivity : 0 < 2 * ℓ₁)]
      exact hmul
    linarith
  · unfold U4_saving_I c3_II c1_II
    rw [hc0_mul]
    have hbracket : 1 / 5 ≤ 1 / 5 - c0_II σ₄ ℓ₁ + σ₄ / 4000 + σ₄ / 4000 := by linarith
    nlinarith
  · unfold c1_II; linarith
  · rw [hEW_eq]; unfold c6_II c1_II eta2; nlinarith
  · unfold U4_saving_II c3_II c1_II eta2
    rw [hEW_eq, hc0_mul]
    have hbracket : 0.499 ≤ 1 / 2 - σ₄ / 800 - c0_II σ₄ ℓ₁ + σ₄ / 4000 + σ₄ / 4000 := by linarith
    nlinarith
  · unfold c1_II; linarith
  · unfold delta2 eta2 c1_II
    have hmin : min (c0_II σ₄ ℓ₁ / 2) (min (σ₄ / 4000 / 8) (σ₄ / 4000 / 8)) ≤ σ₄ / 4000 / 8 :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    linarith

/-- Step 2 certified lower bounds on `δ₂`:
`δ₂(g₁ = 2) ≥ 1.845171 × 10⁻¹⁷ Δ₁²` and `δ₂(g₁ = 3) ≥ 2.923922 × 10⁻²² Δ₂²`. -/
theorem step2_delta2_bounds (Δ₁ Δ₂ : ℝ) :
    (1.845171e-17 : ℝ) * Δ₁ ^ 2 ≤ delta2 (sigmaBar 2 4 Δ₁) (ell1 2) ∧
    (2.923922e-22 : ℝ) * Δ₂ ^ 2 ≤ delta2 (sigmaBar 3 4 Δ₂) (ell1 3) := by
  have hσ2 := (step1_sigma_two Δ₁).2
  have hσ3 := (step1_sigma_three Δ₂).2
  have hℓ2 := ell1_two
  obtain ⟨hℓ3_lo, hℓ3_hi⟩ := ell1_three_bounds
  have hΔ1 : 0 ≤ Δ₁ ^ 2 := sq_nonneg Δ₁
  have hΔ2 : 0 ≤ Δ₂ ^ 2 := sq_nonneg Δ₂
  constructor
  · unfold delta2 c0_II c1_II
    rw [hℓ2, min_self]
    have hσ2_nn : 0 ≤ sigmaBar 2 4 Δ₁ := by nlinarith
    have hmin : sigmaBar 2 4 Δ₁ / 32000 ≤
        min (sigmaBar 2 4 Δ₁ / (10000 * 1) / 2) (sigmaBar 2 4 Δ₁ / 4000 / 8) :=
      le_min (by norm_num; linarith) (by linarith)
    nlinarith
  · unfold delta2 c0_II c1_II
    rw [min_self]
    have hσ3_nn : 0 ≤ sigmaBar 3 4 Δ₂ := by nlinarith
    have hmin1 : sigmaBar 3 4 Δ₂ / (10000 * 1.584966) / 2 ≤ sigmaBar 3 4 Δ₂ / (10000 * ell1 3) / 2 := by
      gcongr
    have hmin2 : sigmaBar 3 4 Δ₂ / 32000 ≤ sigmaBar 3 4 Δ₂ / (10000 * 1.584966) / 2 := by
      norm_num; linarith
    have hmin : sigmaBar 3 4 Δ₂ / 32000 ≤
        min (sigmaBar 3 4 Δ₂ / (10000 * ell1 3) / 2) (sigmaBar 3 4 Δ₂ / 4000 / 8) :=
      le_min (hmin2.trans hmin1) (by linarith)
    nlinarith

/-! ## Step 3: Explicit Type I saving `δ₁` (`B = 2`, `ε = 1/20`, `d ≤ X^{2/5}`) -/

/-- Type I threshold `ε₀ := σ̲₂ / 40`. -/
noncomputable def eps0 (σ₂ : ℝ) : ℝ := σ₂ / 40

/-- Case 1 (`1 ≤ D ≤ X^{ε₀}`): `c₀^{I,1} = ε₀ / (20 log₂ 3)` and saving
`δ₁^{case1} = (9/10) min(c₀^{I,1} / 2, σ̲₂ / 40)`. -/
noncomputable def c0_I1 (σ₂ : ℝ) : ℝ := eps0 σ₂ / (20 * ell1 3)
noncomputable def delta1_case1 (σ₂ : ℝ) : ℝ := (9 / 10 : ℝ) * min (c0_I1 σ₂ / 2) (σ₂ / 40)

/-- Case 1 certified bounds: `ε₀ ≤ 1/80`, `δ₁^{case1}(2) ≥ 1.25 × 10⁻⁸ Δ₁²`,
and `δ₁^{case1}(3) ≥ 6.07 × 10⁻¹⁰ Δ₂²`. -/
theorem step3_case1_bounds {Δ₁ Δ₂ : ℝ} (hΔ₁ : |Δ₁| ≤ 1 / 2) (hΔ₂ : |Δ₂| ≤ 1 / 2) :
    eps0 (sigmaBar 2 2 Δ₁) ≤ 1 / 80 ∧
    eps0 (sigmaBar 3 2 Δ₂) ≤ 1 / 80 ∧
    (1.25e-8 : ℝ) * Δ₁ ^ 2 ≤ delta1_case1 (sigmaBar 2 2 Δ₁) ∧
    (6.07e-10 : ℝ) * Δ₂ ^ 2 ≤ delta1_case1 (sigmaBar 3 2 Δ₂) := by
  have hub1 := (sigmaBar_upper_bounds hΔ₁).1
  have hub2 := (sigmaBar_upper_bounds hΔ₂).2.2.1
  have hσ2 := (step1_sigma_two Δ₁).1
  have hσ3 := (step1_sigma_three Δ₂).1
  obtain ⟨hℓ3_lo, hℓ3_hi⟩ := ell1_three_bounds
  have hΔ1_nn : 0 ≤ Δ₁ ^ 2 := sq_nonneg Δ₁
  have hΔ2_nn : 0 ≤ Δ₂ ^ 2 := sq_nonneg Δ₂
  refine ⟨by unfold eps0; linarith, by unfold eps0; linarith, ?_, ?_⟩
  · unfold delta1_case1 c0_I1 eps0
    have hσ2_nn : 0 ≤ sigmaBar 2 2 Δ₁ := by nlinarith
    have h1 : sigmaBar 2 2 Δ₁ / 40 / (20 * 1.584966) / 2 ≤
        sigmaBar 2 2 Δ₁ / 40 / (20 * ell1 3) / 2 := by gcongr
    have h2 : sigmaBar 2 2 Δ₁ / 40 / (20 * 1.584966) / 2 ≤ sigmaBar 2 2 Δ₁ / 40 := by
      norm_num; linarith
    have hmin : sigmaBar 2 2 Δ₁ / 40 / (20 * 1.584966) / 2 ≤
        min (sigmaBar 2 2 Δ₁ / 40 / (20 * ell1 3) / 2) (sigmaBar 2 2 Δ₁ / 40) :=
      le_min h1 h2
    have hstep : (1.25e-8 : ℝ) * Δ₁ ^ 2 ≤ (9 / 10 : ℝ) * (sigmaBar 2 2 Δ₁ / 40 / (20 * 1.584966) / 2) := by
      have hrew : (9 / 10 : ℝ) * (sigmaBar 2 2 Δ₁ / 40 / (20 * 1.584966) / 2) =
          (9 / (10 * 40 * 20 * 1.584966 * 2) : ℝ) * sigmaBar 2 2 Δ₁ := by ring
      rw [hrew]
      calc (1.25e-8 : ℝ) * Δ₁ ^ 2
          ≤ (9 / (10 * 40 * 20 * 1.584966 * 2) : ℝ) * ((3.522201e-5 : ℝ) * Δ₁ ^ 2) := by
            have : (1.25e-8 : ℝ) ≤ (9 / (10 * 40 * 20 * 1.584966 * 2) : ℝ) * (3.522201e-5 : ℝ) := by norm_num
            nlinarith
        _ ≤ (9 / (10 * 40 * 20 * 1.584966 * 2) : ℝ) * sigmaBar 2 2 Δ₁ := by gcongr
    exact hstep.trans (mul_le_mul_of_nonneg_left hmin (by norm_num))
  · unfold delta1_case1 c0_I1 eps0
    have hσ3_nn : 0 ≤ sigmaBar 3 2 Δ₂ := by nlinarith
    have h1 : sigmaBar 3 2 Δ₂ / 40 / (20 * 1.584966) / 2 ≤
        sigmaBar 3 2 Δ₂ / 40 / (20 * ell1 3) / 2 := by gcongr
    have h2 : sigmaBar 3 2 Δ₂ / 40 / (20 * 1.584966) / 2 ≤ sigmaBar 3 2 Δ₂ / 40 := by
      norm_num; linarith
    have hmin : sigmaBar 3 2 Δ₂ / 40 / (20 * 1.584966) / 2 ≤
        min (sigmaBar 3 2 Δ₂ / 40 / (20 * ell1 3) / 2) (sigmaBar 3 2 Δ₂ / 40) :=
      le_min h1 h2
    have hstep : (6.07e-10 : ℝ) * Δ₂ ^ 2 ≤ (9 / 10 : ℝ) * (sigmaBar 3 2 Δ₂ / 40 / (20 * 1.584966) / 2) := by
      have hrew : (9 / 10 : ℝ) * (sigmaBar 3 2 Δ₂ / 40 / (20 * 1.584966) / 2) =
          (9 / (10 * 40 * 20 * 1.584966 * 2) : ℝ) * sigmaBar 3 2 Δ₂ := by ring
      rw [hrew]
      calc (6.07e-10 : ℝ) * Δ₂ ^ 2
          ≤ (9 / (10 * 40 * 20 * 1.584966 * 2) : ℝ) * ((1.712775e-6 : ℝ) * Δ₂ ^ 2) := by
            have : (6.07e-10 : ℝ) ≤ (9 / (10 * 40 * 20 * 1.584966 * 2) : ℝ) * (1.712775e-6 : ℝ) := by norm_num
            nlinarith
        _ ≤ (9 / (10 * 40 * 20 * 1.584966 * 2) : ℝ) * sigmaBar 3 2 Δ₂ := by gcongr
    exact hstep.trans (mul_le_mul_of_nonneg_left hmin (by norm_num))

/-- Case 2 (`X^{ε₀} < D ≤ X^{2/5}`) parameters from `F168-1` / `W03_v2_D13_source_diff.md`:
`c₃^{I,2} = 1/5`, `c₀^{I,2} = σ̲₂ σ̲₄ / (10000 ℓ₁)`, `c₁^{I,2} = c₂^{I,2} = c₄'^{I,2} = σ̲₂ σ̲₄ / 8000`. -/
noncomputable def c3_I2 : ℝ := 1 / 5
noncomputable def c0_I2 (σ₂ σ₄ ℓ₁ : ℝ) : ℝ := σ₂ * σ₄ / (10000 * ℓ₁)
noncomputable def c1_I2 (σ₂ σ₄ : ℝ) : ℝ := σ₂ * σ₄ / 8000

/-- Case 2 block length `K_{I,2} = (ε₀ - c₀^{I,2} + c₁^{I,2} + c₂^{I,2}) / (2 ℓ₁)`. -/
noncomputable def K_I2 (σ₂ σ₄ ℓ₁ : ℝ) : ℝ :=
  (eps0 σ₂ - c0_I2 σ₂ σ₄ ℓ₁ + c1_I2 σ₂ σ₄ + c1_I2 σ₂ σ₄) / (2 * ℓ₁)

/-- Case 2 `U⁴`-saving inside the 8th power (with full `(L/D')²` prefactor):
`σ₄ (1 - c₃^{I,2}) / 16 · (ε₀ - c₀^{I,2} + c₁^{I,2} + c₂^{I,2})
 - 2 (c₀^{I,2} + c₁^{I,2} + c₂^{I,2}) - c₀^{I,2} ℓ₁`. -/
noncomputable def U4_saving_I2 (σ₂ σ₄ ℓ₁ : ℝ) : ℝ :=
  σ₄ * (1 - c3_I2) / 16 * (eps0 σ₂ - c0_I2 σ₂ σ₄ ℓ₁ + c1_I2 σ₂ σ₄ + c1_I2 σ₂ σ₄) -
    2 * (c0_I2 σ₂ σ₄ ℓ₁ + c1_I2 σ₂ σ₄ + c1_I2 σ₂ σ₄) - c0_I2 σ₂ σ₄ ℓ₁ * ℓ₁

/-- Admissible Type I saving `δ₁ := (4/5) min(c₀^{I,2}/2, c₄'^{I,2}, E_8^{I,2}/8)`
with `E_8^{I,2} = c₁^{I,2} = σ₂ σ₄ / 8000`. -/
noncomputable def delta1 (σ₂ σ₄ ℓ₁ : ℝ) : ℝ :=
  (4 / 5 : ℝ) * min (c0_I2 σ₂ σ₄ ℓ₁ / 2) (min (c1_I2 σ₂ σ₄) (c1_I2 σ₂ σ₄ / 8))

/-- **Step 3 (Case 2)**: Every parameter inequality and the `F168-1` `U⁴`-saving inequality in
Step 3 of `W03_v2_D13_source_diff.md` holds for `0 < σ₂ ≤ 10⁻³`, `0 < σ₄ ≤ 10⁻¹¹`, `1 ≤ ℓ₁ ≤ 2`. -/
theorem step3_case2_checks {σ₂ σ₄ ℓ₁ : ℝ}
    (hσ2_pos : 0 < σ₂) (hσ2_le : σ₂ ≤ 1e-3)
    (hσ4_pos : 0 < σ₄) (hσ4_le : σ₄ ≤ 1e-11)
    (hℓ_lo : 1 ≤ ℓ₁) (_hℓ_hi : ℓ₁ ≤ 2) :
    -- U₀ ≫ X^{1/20}:
    (1 / 20 < 1 - 4 / 5 - 2 * c0_I2 σ₂ σ₄ ℓ₁ * ℓ₁ - c1_I2 σ₂ σ₄ - c1_I2 σ₂ σ₄ - c1_I2 σ₂ σ₄) ∧
    -- c₀^{I,2} < K_{I,2} / 4:
    (c0_I2 σ₂ σ₄ ℓ₁ < K_I2 σ₂ σ₄ ℓ₁ / 4) ∧
    -- F168-1 U⁴-saving lower bound (exact rational formula + 0.00045 > 0.000125 = c₁^{I,2}):
    ((0.00125 - 0.00050 - 0.00010 - 0.00020 / ℓ₁) * (σ₂ * σ₄) ≤ U4_saving_I2 σ₂ σ₄ ℓ₁) ∧
    (0.00045 * (σ₂ * σ₄) ≤ (0.00125 - 0.00050 - 0.00010 - 0.00020 / ℓ₁) * (σ₂ * σ₄)) ∧
    (c1_I2 σ₂ σ₄ = 0.000125 * (σ₂ * σ₄)) ∧
    (0.000125 * (σ₂ * σ₄) < 0.00045 * (σ₂ * σ₄)) := by
  have hℓ_ne : ℓ₁ ≠ 0 := by linarith
  have hprod_pos : 0 < σ₂ * σ₄ := mul_pos hσ2_pos hσ4_pos
  have hprod_le : σ₂ * σ₄ ≤ 1e-14 := by nlinarith
  have hc0_mul : c0_I2 σ₂ σ₄ ℓ₁ * ℓ₁ = σ₂ * σ₄ / 10000 := by
    unfold c0_I2; field_simp [hℓ_ne]
  have hc0_le : c0_I2 σ₂ σ₄ ℓ₁ ≤ σ₂ * σ₄ / 10000 := by
    unfold c0_I2
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hc0_eq : 2 * c0_I2 σ₂ σ₄ ℓ₁ = (0.00020 / ℓ₁) * (σ₂ * σ₄) := by
    unfold c0_I2; field_simp [hℓ_ne]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold c1_I2; rw [mul_assoc, hc0_mul]; linarith
  · unfold K_I2 eps0 c1_I2
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 4), lt_div_iff₀ (by positivity : 0 < 2 * ℓ₁)]
    have h1 : 0 ≤ -c0_I2 σ₂ σ₄ ℓ₁ + σ₂ * σ₄ / 8000 + σ₂ * σ₄ / 8000 := by linarith
    have h2 : 8 * (c0_I2 σ₂ σ₄ ℓ₁ * ℓ₁) = 8 * (σ₂ * σ₄ / 10000) := by rw [hc0_mul]
    nlinarith
  · unfold U4_saving_I2 c3_I2 eps0 c1_I2
    rw [hc0_mul]
    have hbracket : σ₂ / 40 ≤ σ₂ / 40 - c0_I2 σ₂ σ₄ ℓ₁ + σ₂ * σ₄ / 8000 + σ₂ * σ₄ / 8000 := by
      linarith
    have hmain : σ₄ * (1 - 1 / 5) / 16 * (σ₂ / 40) ≤
        σ₄ * (1 - 1 / 5) / 16 * (σ₂ / 40 - c0_I2 σ₂ σ₄ ℓ₁ + σ₂ * σ₄ / 8000 + σ₂ * σ₄ / 8000) := by
      nlinarith
    have hcoeff : σ₄ * (1 - 1 / 5) / 16 * (σ₂ / 40) = 0.00125 * (σ₂ * σ₄) := by ring
    linarith [hc0_eq]
  · have hdiv : 0.00020 / ℓ₁ ≤ 0.00020 := by
      rw [div_le_iff₀ (by linarith : 0 < ℓ₁)]; linarith
    nlinarith
  · unfold c1_I2; ring
  · linarith

/-- Sharper `g₁ = 3` coefficient in Step 3 Case 2: `> 0.000523` (since `ℓ₁(3) > 1.58496`). -/
theorem step3_case2_coeff_three :
    (0.000523 : ℝ) < 0.00125 - 0.00050 - 0.00010 - 0.00020 / ell1 3 := by
  obtain ⟨hℓ3_lo, _⟩ := ell1_three_bounds
  have hdiv : 0.00020 / ell1 3 < 0.00020 / 1.58496 := by
    exact div_lt_div_of_pos_left (by norm_num) (by norm_num) hℓ3_lo
  norm_num at hdiv ⊢
  linarith

/-- Step 3 certified lower bounds on `δ₁`:
`δ₁(g₁ = 2) ≥ 2.888473 × 10⁻²² Δ₁⁴` and `δ₁(g₁ = 3) ≥ 2.225787 × 10⁻²⁸ Δ₂⁴`. -/
theorem step3_delta1_bounds (Δ₁ Δ₂ : ℝ) :
    (2.888473e-22 : ℝ) * Δ₁ ^ 4 ≤ delta1 (sigmaBar 2 2 Δ₁) (sigmaBar 2 4 Δ₁) (ell1 2) ∧
    (2.225787e-28 : ℝ) * Δ₂ ^ 4 ≤ delta1 (sigmaBar 3 2 Δ₂) (sigmaBar 3 4 Δ₂) (ell1 3) := by
  obtain ⟨h22, h24⟩ := step1_sigma_two Δ₁
  obtain ⟨h32, h34⟩ := step1_sigma_three Δ₂
  have hℓ2 := ell1_two
  obtain ⟨hℓ3_lo, hℓ3_hi⟩ := ell1_three_bounds
  have hΔ1 : 0 ≤ Δ₁ ^ 2 := sq_nonneg Δ₁
  have hΔ2 : 0 ≤ Δ₂ ^ 2 := sq_nonneg Δ₂
  have hprod2 : (3.522201e-5 * 6.560610e-13 : ℝ) * Δ₁ ^ 4 ≤
      sigmaBar 2 2 Δ₁ * sigmaBar 2 4 Δ₁ := by
    have h1 := mul_le_mul h22 h24 (by positivity) (by nlinarith)
    calc (3.522201e-5 * 6.560610e-13 : ℝ) * Δ₁ ^ 4
        = (3.522201e-5 * Δ₁ ^ 2) * (6.560610e-13 * Δ₁ ^ 2) := by ring
      _ ≤ sigmaBar 2 2 Δ₁ * sigmaBar 2 4 Δ₁ := h1
  have hprod3 : (1.712775e-6 * 1.039617e-17 : ℝ) * Δ₂ ^ 4 ≤
      sigmaBar 3 2 Δ₂ * sigmaBar 3 4 Δ₂ := by
    have h1 := mul_le_mul h32 h34 (by positivity) (by nlinarith)
    calc (1.712775e-6 * 1.039617e-17 : ℝ) * Δ₂ ^ 4
        = (1.712775e-6 * Δ₂ ^ 2) * (1.039617e-17 * Δ₂ ^ 2) := by ring
      _ ≤ sigmaBar 3 2 Δ₂ * sigmaBar 3 4 Δ₂ := h1
  constructor
  · unfold delta1 c0_I2 c1_I2
    rw [hℓ2]
    have hp_nn : 0 ≤ sigmaBar 2 2 Δ₁ * sigmaBar 2 4 Δ₁ := by nlinarith [sq_nonneg (Δ₁ ^ 2)]
    have hmin : sigmaBar 2 2 Δ₁ * sigmaBar 2 4 Δ₁ / 64000 ≤
        min (sigmaBar 2 2 Δ₁ * sigmaBar 2 4 Δ₁ / (10000 * 1) / 2)
          (min (sigmaBar 2 2 Δ₁ * sigmaBar 2 4 Δ₁ / 8000)
               (sigmaBar 2 2 Δ₁ * sigmaBar 2 4 Δ₁ / 8000 / 8)) := by
      refine le_min (by linarith) (le_min (by linarith) (by linarith))
    nlinarith
  · unfold delta1 c0_I2 c1_I2
    have hp_nn : 0 ≤ sigmaBar 3 2 Δ₂ * sigmaBar 3 4 Δ₂ := by nlinarith [sq_nonneg (Δ₂ ^ 2)]
    have h1 : sigmaBar 3 2 Δ₂ * sigmaBar 3 4 Δ₂ / (10000 * 1.584966) / 2 ≤
        sigmaBar 3 2 Δ₂ * sigmaBar 3 4 Δ₂ / (10000 * ell1 3) / 2 := by gcongr
    have hmin : sigmaBar 3 2 Δ₂ * sigmaBar 3 4 Δ₂ / 64000 ≤
        min (sigmaBar 3 2 Δ₂ * sigmaBar 3 4 Δ₂ / (10000 * ell1 3) / 2)
          (min (sigmaBar 3 2 Δ₂ * sigmaBar 3 4 Δ₂ / 8000)
               (sigmaBar 3 2 Δ₂ * sigmaBar 3 4 Δ₂ / 8000 / 8)) := by
      refine le_min (le_trans (by norm_num; linarith) h1) (le_min (by linarith) (by linarith))
    nlinarith

/-! ## Step 4 & Corollary `cor:w03_explicit_delta_23`: Vaughan assembly and specializations -/

/-- **Step 4 (`F168-2` / Vaughan assembly)**: `δ₁ < δ₂ / 5` by more than `10⁴×` for both
`g₁ = 2` and `g₁ = 3` (whenever `0 < Δ ≤ 1/2`), so `δ = δ₁` is admissible. -/
theorem step4_vaughan_delta1_lt_delta2_div5 {Δ : ℝ} (hΔ_pos : 0 < Δ) (hΔ_le : |Δ| ≤ 1 / 2) :
    (10000 : ℝ) * delta1 (sigmaBar 2 2 Δ) (sigmaBar 2 4 Δ) (ell1 2) <
      delta2 (sigmaBar 2 4 Δ) (ell1 2) / 5 ∧
    (10000 : ℝ) * delta1 (sigmaBar 3 2 Δ) (sigmaBar 3 4 Δ) (ell1 3) <
      delta2 (sigmaBar 3 4 Δ) (ell1 3) / 5 := by
  obtain ⟨h22_ub, _, h32_ub, _⟩ := sigmaBar_upper_bounds hΔ_le
  have h24_pos : 0 < sigmaBar 2 4 Δ := sigmaBar_pos (Or.inl rfl) (Or.inr rfl) hΔ_pos
  have h34_pos : 0 < sigmaBar 3 4 Δ := sigmaBar_pos (Or.inr rfl) (Or.inr rfl) hΔ_pos
  have hℓ2 := ell1_two
  obtain ⟨hℓ3_lo, hℓ3_hi⟩ := ell1_three_bounds
  constructor
  · have hd1 : delta1 (sigmaBar 2 2 Δ) (sigmaBar 2 4 Δ) (ell1 2) ≤
        (4 / 5 : ℝ) * (sigmaBar 2 2 Δ * sigmaBar 2 4 Δ / 64000) := by
      unfold delta1 c1_I2
      have hmin : min (c0_I2 (sigmaBar 2 2 Δ) (sigmaBar 2 4 Δ) (ell1 2) / 2)
          (min (sigmaBar 2 2 Δ * sigmaBar 2 4 Δ / 8000)
               (sigmaBar 2 2 Δ * sigmaBar 2 4 Δ / 8000 / 8)) ≤
          sigmaBar 2 2 Δ * sigmaBar 2 4 Δ / 64000 :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith))
      linarith
    have hd2 : (9 / 10 : ℝ) * (sigmaBar 2 4 Δ / 32000) ≤ delta2 (sigmaBar 2 4 Δ) (ell1 2) := by
      unfold delta2 c0_II c1_II
      rw [hℓ2, min_self]
      have : sigmaBar 2 4 Δ / 32000 ≤
          min (sigmaBar 2 4 Δ / (10000 * 1) / 2) (sigmaBar 2 4 Δ / 4000 / 8) :=
        le_min (by norm_num; linarith) (by linarith)
      linarith
    nlinarith
  · have hd1 : delta1 (sigmaBar 3 2 Δ) (sigmaBar 3 4 Δ) (ell1 3) ≤
        (4 / 5 : ℝ) * (sigmaBar 3 2 Δ * sigmaBar 3 4 Δ / 64000) := by
      unfold delta1 c1_I2
      have hmin : min (c0_I2 (sigmaBar 3 2 Δ) (sigmaBar 3 4 Δ) (ell1 3) / 2)
          (min (sigmaBar 3 2 Δ * sigmaBar 3 4 Δ / 8000)
               (sigmaBar 3 2 Δ * sigmaBar 3 4 Δ / 8000 / 8)) ≤
          sigmaBar 3 2 Δ * sigmaBar 3 4 Δ / 64000 :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith))
      linarith
    have hd2 : (9 / 10 : ℝ) * (sigmaBar 3 4 Δ / 32000) ≤ delta2 (sigmaBar 3 4 Δ) (ell1 3) := by
      unfold delta2 c0_II c1_II
      rw [min_self]
      have h1 : sigmaBar 3 4 Δ / (10000 * 1.584966) / 2 ≤ sigmaBar 3 4 Δ / (10000 * ell1 3) / 2 := by
        gcongr
      have : sigmaBar 3 4 Δ / 32000 ≤
          min (sigmaBar 3 4 Δ / (10000 * ell1 3) / 2) (sigmaBar 3 4 Δ / 4000 / 8) :=
        le_min (le_trans (by norm_num; linarith) h1) (by linarith)
      linarith
    nlinarith

/-- **Corollary `cor:w03_explicit_delta_23` (a)**: General certified bounds and `Δ₁ = 1/2`
specialization (`1.805295 × 10⁻²³ > 1.8 × 10⁻²³ > 10⁻²³`). -/
theorem cor_w03_part_a (Δ₁ Δ₂ : ℝ) (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) :
    (1e-22 : ℝ) * Δ₁ ^ 4 < delta1 (sigmaBar 2 2 Δ₁) (sigmaBar 2 4 Δ₁) (ell1 2) ∧
    (1e-29 : ℝ) * Δ₂ ^ 4 < delta1 (sigmaBar 3 2 Δ₂) (sigmaBar 3 4 Δ₂) (ell1 3) ∧
    max ((1e-22 : ℝ) * Δ₁ ^ 4) ((1e-29 : ℝ) * Δ₂ ^ 4) ≤
      max (delta1 (sigmaBar 2 2 Δ₁) (sigmaBar 2 4 Δ₁) (ell1 2))
          (delta1 (sigmaBar 3 2 Δ₂) (sigmaBar 3 4 Δ₂) (ell1 3)) ∧
    ((1.805295e-23 : ℝ) ≤ delta1 (sigmaBar 2 2 (1 / 2)) (sigmaBar 2 4 (1 / 2)) (ell1 2) ∧
      (1.8e-23 : ℝ) < (1.805295e-23 : ℝ) ∧ (1e-23 : ℝ) < (1.8e-23 : ℝ)) := by
  obtain ⟨hd1_2, hd1_3⟩ := step3_delta1_bounds Δ₁ Δ₂
  have hd1_half := (step3_delta1_bounds (1 / 2) (1 / 2)).1
  have h1 : 0 < Δ₁ ^ 4 := by positivity
  have h2 : 0 < Δ₂ ^ 4 := by positivity
  refine ⟨by linarith, by linarith, max_le_max (by linarith) (by linarith), ?_, by norm_num, by norm_num⟩
  norm_num at hd1_half ⊢
  linarith

/-- Distance to the nearest integer `‖x‖_{ℝ/ℤ}`. -/
noncomputable def distInt (x : ℝ) : ℝ := |x - round x|

/-- Elementary lower bound: if `q ≥ 2` and `¬ (q ∣ h)`, then `‖h / q‖_{ℝ/ℤ} ≥ 1 / q`. -/
theorem distInt_div_ge {q : ℕ} {h : ℤ} (hq : 2 ≤ q) (hndvd : ¬ ((q : ℤ) ∣ h)) :
    (1 : ℝ) / q ≤ distInt ((h : ℝ) / q) := by
  unfold distInt
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  set m : ℤ := round ((h : ℝ) / q)
  have hne : h - m * (q : ℤ) ≠ 0 := by
    intro h0
    apply hndvd
    exact ⟨m, by linarith⟩
  have habs_int : (1 : ℤ) ≤ |h - m * (q : ℤ)| := Int.one_le_abs hne
  have habs_real : (1 : ℝ) ≤ |(h : ℝ) - (m : ℝ) * (q : ℝ)| := by exact_mod_cast habs_int
  have hrew : (h : ℝ) / q - (m : ℝ) = ((h : ℝ) - (m : ℝ) * (q : ℝ)) / q := by
    field_simp [ne_of_gt hq_pos]
  rw [hrew, abs_div, abs_of_pos hq_pos]
  exact div_le_div_of_nonneg_right habs_real (le_of_lt hq_pos)

/-- **Corollary `cor:w03_explicit_delta_23` (b)**: For any `q₁ ≥ 2`, odd `q₂ ≥ 3`, and nontrivial
character `(h₁, h₂) ∉ q₁ℤ × q₂ℤ`, setting `Δ₁ = ‖h₁/q₁‖_{ℝ/ℤ}` and `Δ₂ = ‖2 h₂/q₂‖_{ℝ/ℤ}`:
1. Either `Δ₁ ≥ 1 / q₁` or `Δ₂ ≥ 1 / q₂`;
2. `max(10⁻²² Δ₁⁴, 10⁻²⁹ Δ₂⁴) ≥ min(10⁻²² q₁⁻⁴, 10⁻²⁹ q₂⁻⁴) > 0`;
3. For `(q₁, q₂) = (2, 3)` at the worst-case character (`Δ₂ = 1/3`), the certified bound is
   `δ₁(3, 1/3) ≥ 2.747885 × 10⁻³⁰ > 2.7478 × 10⁻³⁰ > 10⁻³⁰`. -/
theorem cor_w03_part_b {q₁ q₂ : ℕ} (hq₁ : 2 ≤ q₁) (hq₂ : 3 ≤ q₂) (hodd : q₂ % 2 = 1)
    (h₁ h₂ : ℤ) (hnontriv : ¬ ((q₁ : ℤ) ∣ h₁ ∧ (q₂ : ℤ) ∣ h₂)) :
    let Δ₁ := distInt ((h₁ : ℝ) / q₁)
    let Δ₂ := distInt ((2 * h₂ : ℝ) / q₂)
    ((1 : ℝ) / q₁ ≤ Δ₁ ∨ (1 : ℝ) / q₂ ≤ Δ₂) ∧
    min ((1e-22 : ℝ) * ((q₁ : ℝ)⁻¹) ^ 4) ((1e-29 : ℝ) * ((q₂ : ℝ)⁻¹) ^ 4) ≤
      max ((1e-22 : ℝ) * Δ₁ ^ 4) ((1e-29 : ℝ) * Δ₂ ^ 4) ∧
    ((2.747885e-30 : ℝ) ≤ delta1 (sigmaBar 3 2 (1 / 3)) (sigmaBar 3 4 (1 / 3)) (ell1 3) ∧
      (2.7478e-30 : ℝ) < (2.747885e-30 : ℝ) ∧ (1e-30 : ℝ) < (2.7478e-30 : ℝ)) := by
  intro Δ₁ Δ₂
  have hor : (1 : ℝ) / q₁ ≤ Δ₁ ∨ (1 : ℝ) / q₂ ≤ Δ₂ := by
    by_cases h1 : (q₁ : ℤ) ∣ h₁
    · right
      have h2 : ¬ ((q₂ : ℤ) ∣ h₂) := fun h => hnontriv ⟨h1, h⟩
      have h2' : ¬ ((q₂ : ℤ) ∣ 2 * h₂) := by
        intro hdvd
        have hcop : IsCoprime (q₂ : ℤ) 2 := by
          have : Nat.Coprime q₂ 2 := Nat.coprime_two_right.mpr ⟨q₂ / 2, by omega⟩
          exact_mod_cast this.isCoprime
        exact h2 (hcop.dvd_of_dvd_mul_left hdvd)
      have := distInt_div_ge (q := q₂) (h := 2 * h₂) (by omega) h2'
      simpa [Δ₂] using this
    · left
      exact distInt_div_ge hq₁ h1
  have hmin : min ((1e-22 : ℝ) * ((q₁ : ℝ)⁻¹) ^ 4) ((1e-29 : ℝ) * ((q₂ : ℝ)⁻¹) ^ 4) ≤
      max ((1e-22 : ℝ) * Δ₁ ^ 4) ((1e-29 : ℝ) * Δ₂ ^ 4) := by
    rcases hor with h1 | h2
    · apply le_trans (min_le_left _ _) (le_max_of_le_left _)
      have h1' : (q₁ : ℝ)⁻¹ ≤ Δ₁ := by simpa [one_div] using h1
      have hpow : ((q₁ : ℝ)⁻¹) ^ 4 ≤ Δ₁ ^ 4 := pow_le_pow_left₀ (by positivity) h1' 4
      linarith
    · apply le_trans (min_le_right _ _) (le_max_of_le_right _)
      have h2' : (q₂ : ℝ)⁻¹ ≤ Δ₂ := by simpa [one_div] using h2
      have hpow : ((q₂ : ℝ)⁻¹) ^ 4 ≤ Δ₂ ^ 4 := pow_le_pow_left₀ (by positivity) h2' 4
      linarith
  have hd_23 := (step3_delta1_bounds (1 / 2) (1 / 3)).2
  refine ⟨hor, hmin, ?_, by norm_num, by norm_num⟩
  norm_num at hd_23 ⊢
  linarith

end P15ExplicitDelta23
end DigitSums

#print axioms DigitSums.P15ExplicitDelta23.log_two_bounds
#print axioms DigitSums.P15ExplicitDelta23.log_three_bounds
#print axioms DigitSums.P15ExplicitDelta23.ell1_three_bounds
#print axioms DigitSums.P15ExplicitDelta23.step1_sigma_two
#print axioms DigitSums.P15ExplicitDelta23.step1_sigma_three
#print axioms DigitSums.P15ExplicitDelta23.step2_typeII_checks
#print axioms DigitSums.P15ExplicitDelta23.step2_delta2_bounds
#print axioms DigitSums.P15ExplicitDelta23.step3_case1_bounds
#print axioms DigitSums.P15ExplicitDelta23.step3_case2_checks
#print axioms DigitSums.P15ExplicitDelta23.step3_case2_coeff_three
#print axioms DigitSums.P15ExplicitDelta23.step3_delta1_bounds
#print axioms DigitSums.P15ExplicitDelta23.step4_vaughan_delta1_lt_delta2_div5
#print axioms DigitSums.P15ExplicitDelta23.cor_w03_part_a
#print axioms DigitSums.P15ExplicitDelta23.cor_w03_part_b
