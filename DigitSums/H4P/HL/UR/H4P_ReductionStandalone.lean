import DigitSums.H4P.SpecHL
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# H4P_ReductionStandalone — Paper 4 Theorem `thm:reduction` (`H4P.SpecHL.reduction`)

Paper: `H4-final-v7.5.tex`, Section 1 (`thm:reduction`, lines 68–78) and Section 3 (lines 185–325).

This module formalizes the standalone reduction theorem `H4P.SpecHL.reduction`:
1. **Unconditional monotonicity and power-mean / Cauchy–Schwarz lemmas** (zero `sorry`, standard
   axioms only):
   - `avgPow_nonneg`: `0 ≤ avgPow H s g` for all `H, s, g`;
   - `avgPow_le_rpow_avgPow`: Jensen / power-mean inequality
     `avgPow H s₁ g ≤ (avgPow H s₂ g) ^ (s₁ / s₂)` for `1 ≤ H` and `0 < s₁ ≤ s₂`;
   - `avgPow_sq_le_l2_mul_higher`: Cauchy–Schwarz interpolation
     `(avgPow H s g) ^ 2 ≤ avgPow H 2 g * avgPow H (2 * s - 2) g` for `1 ≤ H` and `1 < s`;
   - `admissibleScale_mono_eta` and `allCenterL2_mono_theta`: scale and level monotonicity;
   - `hlMoment_mono_s`: unconditional monotonicity `HLMoment d η s₂ → HLMoment d η s₁`
     for `0 < s₁ ≤ s₂` (`η > 0`);
   - `hlMoment_of_l2_and_moment_bound`: Paper 4 Section 3's exact reduction of `HLMoment d η s`
     (all real `s ≥ 1`) to the single `L²` case `HLMoment d η 2` plus an eventual `O(1)` bound on
     the `(2s - 2)`-th moment (which in Paper 4 comes from Selberg's upper bound sieve
     [HR74, Theorem 5.7] and divisor-expansion moments of `S_d(h)`).
2. **Isolated analytic core (`Section3L2Reduction`)**:
   ONE named hypothesis structure encapsulating the Section 3 `L²` reduction (`HLMoment d η 2`
   from `AllCenterL2 θ` via `lem:parseval-sharp`, `lem:majorant-m4`, `lem:transfer-T1`, Peluse
   [Pel20, Theorem 3.3], and Tao–Ziegler [TZ18]) together with the eventual `O(1)` moment bound
   from [HR74, Theorem 5.7].
3. **Exact frozen theorem `reduction_of_section3L2`**:
   proves `type_of% @H4P.SpecHL.reduction` verbatim from `Section3L2Reduction`.
-/

open Finset BigOperators Filter

namespace H4P.HL.UR

open H4P.SpecHL

/-! ### Unconditional properties of `avgPow`, `AdmissibleScale`, and `AllCenterL2` -/

/-- Nonnegativity of the `L^s` empirical average `avgPow H s g`. -/
theorem avgPow_nonneg (H : ℕ) (s : ℝ) (g : ℕ → ℝ) : 0 ≤ avgPow H s g := by
  unfold avgPow
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun h _ => Real.rpow_nonneg (abs_nonneg _) _)

/-- **Unconditional Jensen / power-mean inequality (`avgPow_le_rpow_avgPow`)**:
for `1 ≤ H` and `0 < s₁ ≤ s₂`, `avgPow H s₁ g ≤ (avgPow H s₂ g) ^ (s₁ / s₂)`. -/
theorem avgPow_le_rpow_avgPow (H : ℕ) (hH : 1 ≤ H) (s₁ s₂ : ℝ)
    (hs₁ : 0 < s₁) (hle : s₁ ≤ s₂) (g : ℕ → ℝ) :
    avgPow H s₁ g ≤ (avgPow H s₂ g) ^ (s₁ / s₂) := by
  have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ hle
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  let p : ℝ := s₂ / s₁
  have hp1 : 1 ≤ p := (one_le_div hs₁).2 hle
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ p) := convexOn_rpow hp1
  have hw_nn : ∀ h ∈ Icc 1 H, (0 : ℝ) ≤ (H : ℝ)⁻¹ := fun _ _ => inv_nonneg.2 hHpos.le
  have hw_sum : ∑ _h ∈ Icc 1 H, (H : ℝ)⁻¹ = 1 := by
    simp [Nat.card_Icc, mul_inv_cancel₀ hHpos.ne']
  have hx_mem : ∀ h ∈ Icc 1 H, |g h| ^ s₁ ∈ Set.Ici (0 : ℝ) :=
    fun h _ => Real.rpow_nonneg (abs_nonneg _) _
  have hjensen := hconv.map_sum_le hw_nn hw_sum hx_mem
  simp only [smul_eq_mul] at hjensen
  have hLHS : (∑ h ∈ Icc 1 H, (H : ℝ)⁻¹ * |g h| ^ s₁) = avgPow H s₁ g := by
    unfold avgPow; rw [one_div, Finset.mul_sum]
  have hRHS : (∑ h ∈ Icc 1 H, (H : ℝ)⁻¹ * (|g h| ^ s₁) ^ p) = avgPow H s₂ g := by
    unfold avgPow; rw [one_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hs₁.ne']
  rw [hLHS, hRHS] at hjensen
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (avgPow_nonneg H s₁ g) p) hjensen
    (div_nonneg hs₁.le hs₂.le)
  rw [← Real.rpow_mul (avgPow_nonneg H s₁ g)] at hpow
  have hp_cancel : p * (s₁ / s₂) = 1 := by
    dsimp only [p]; field_simp [hs₁.ne', hs₂.ne']
  rwa [hp_cancel, Real.rpow_one] at hpow

/-- **Unconditional Cauchy–Schwarz interpolation (`avgPow_sq_le_l2_mul_higher`)**:
for `1 ≤ H` and `1 < s`,
`(avgPow H s g) ^ 2 ≤ avgPow H 2 g * avgPow H (2 * s - 2) g`.
This is the exact inequality used in Paper 4 Section 3 (line 188) to reduce `s > 2` to `s = 2`. -/
theorem avgPow_sq_le_l2_mul_higher (H : ℕ) (s : ℝ) (hs : 1 < s) (g : ℕ → ℝ) :
    (avgPow H s g) ^ 2 ≤ avgPow H 2 g * avgPow H (2 * s - 2) g := by
  have hsplit : ∀ h ∈ Icc 1 H, |g h| ^ s = |g h| * |g h| ^ (s - 1) := by
    intro h _
    by_cases hg : |g h| = 0
    · rw [hg, Real.zero_rpow (by linarith), zero_mul]
    · have hpos : 0 < |g h| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hg)
      calc |g h| ^ s = |g h| ^ (1 + (s - 1)) := by congr 1; ring
        _ = |g h| ^ (1 : ℝ) * |g h| ^ (s - 1) := Real.rpow_add hpos 1 (s - 1)
        _ = |g h| * |g h| ^ (s - 1) := by rw [Real.rpow_one]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Icc 1 H)
    (fun h => |g h|) (fun h => |g h| ^ (s - 1))
  have hsq1 : ∑ h ∈ Icc 1 H, |g h| ^ 2 = ∑ h ∈ Icc 1 H, |g h| ^ (2 : ℝ) := by
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Real.rpow_two]
  have hsq2 : ∑ h ∈ Icc 1 H, (|g h| ^ (s - 1)) ^ 2 = ∑ h ∈ Icc 1 H, |g h| ^ (2 * s - 2) := by
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; ring
  unfold avgPow
  rw [Finset.sum_congr rfl hsplit, ← hsq1, ← hsq2, mul_pow, one_div, inv_pow]
  calc ((H : ℝ) ^ 2)⁻¹ * (∑ h ∈ Icc 1 H, |g h| * |g h| ^ (s - 1)) ^ 2
      ≤ ((H : ℝ) ^ 2)⁻¹ * ((∑ h ∈ Icc 1 H, |g h| ^ 2) * ∑ h ∈ Icc 1 H, (|g h| ^ (s - 1)) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (H : ℝ)⁻¹ * (∑ h ∈ Icc 1 H, |g h| ^ 2) * ((H : ℝ)⁻¹ * ∑ h ∈ Icc 1 H, (|g h| ^ (s - 1)) ^ 2) := by
        rw [← inv_pow]; ring

/-- Monotonicity of `AdmissibleScale d η H` in `η`: larger `η` is stronger. -/
theorem admissibleScale_mono_eta (d : ℕ) {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) {H : ℝ → ℕ}
    (hH : AdmissibleScale d η₂ H) : AdmissibleScale d η₁ H := by
  filter_upwards [hH, Filter.eventually_ge_atTop (1 : ℝ)] with X hX hX1
  exact ⟨(Real.rpow_le_rpow_of_exponent_le hX1 hη).trans hX.1, hX.2⟩

/-- Monotonicity of `AllCenterL2 θ` in `θ`: smaller `θ` is stronger. -/
theorem allCenterL2_mono_theta {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) (hL2 : AllCenterL2 θ₁) :
    AllCenterL2 θ₂ := by
  intro A hA δ hδ
  obtain ⟨b, D, hb, hD, C, hC⟩ := hL2 A hA δ hδ
  refine ⟨b, D, hb, hD, C, fun X hX V hV1 hV2 t => ?_⟩
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hpow : X ^ (θ₁ + δ) ≤ X ^ (θ₂ + δ) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  exact hC X hX V (hpow.trans hV1) hV2 t

/-! ### Unconditional `L^s` reductions for `HLMoment` -/

/-- Helper: if `AdmissibleScale d η H` holds with `η > 0`, then `1 ≤ H X` eventually. -/
lemma eventually_one_le_H (d : ℕ) (η : ℝ) (hη : 0 < η) (H : ℝ → ℕ)
    (hH : AdmissibleScale d η H) : ∀ᶠ X : ℝ in atTop, 1 ≤ H X := by
  filter_upwards [hH, Filter.eventually_ge_atTop (1 : ℝ)] with X hX hX1
  have h1 : (1 : ℝ) ≤ X ^ η := Real.one_le_rpow hX1 hη.le
  have h2 : (1 : ℝ) ≤ (H X : ℝ) := h1.trans hX.1
  exact_mod_cast h2

/-- **Unconditional monotonicity of `HLMoment` in `s`**:
if `0 < η`, `0 < s₁ ≤ s₂`, and `HLMoment d η s₂` holds, then `HLMoment d η s₁` holds. -/
theorem hlMoment_mono_s (d : ℕ) (η s₁ s₂ : ℝ) (hη : 0 < η) (hs₁ : 0 < s₁) (hle : s₁ ≤ s₂)
    (h2 : HLMoment d η s₂) : HLMoment d η s₁ := by
  have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ hle
  intro H hH
  have hT2 := h2 H hH
  have hRpow_tendsto : Tendsto (fun X : ℝ => (momentHL d s₂ X (H X)) ^ (s₁ / s₂)) atTop (nhds 0) := by
    have hcont : ContinuousAt (fun t : ℝ => t ^ (s₁ / s₂)) 0 :=
      Real.continuousAt_rpow_const 0 (s₁ / s₂) (Or.inr (div_nonneg hs₁.le hs₂.le))
    have h0 : (0 : ℝ) ^ (s₁ / s₂) = 0 := Real.zero_rpow (div_pos hs₁ hs₂).ne'
    simpa [Function.comp_def, h0] using hcont.tendsto.comp hT2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRpow_tendsto ?_ ?_
  · exact Filter.Eventually.of_forall fun X => avgPow_nonneg (H X) s₁ _
  · filter_upwards [eventually_one_le_H d η hη H hH] with X hH1
    exact avgPow_le_rpow_avgPow (H X) hH1 s₁ s₂ hs₁ hle _

/-- **Unconditional Paper 4 Section 3 `L^s`-from-`L²` reduction (`hlMoment_of_l2_and_moment_bound`)**:
if `0 < η`, `HLMoment d η 2` holds, and for every `s > 2` and admissible `H` the `(2s - 2)`-th
moment `momentHL d (2 * s - 2) X (H X)` is eventually bounded, then `HLMoment d η s` holds
for every `s ≥ 1`. -/
theorem hlMoment_of_l2_and_moment_bound (d : ℕ) (η : ℝ) (hη : 0 < η)
    (hL2 : HLMoment d η 2)
    (hBdd : ∀ s : ℝ, 2 < s → ∀ H : ℝ → ℕ, AdmissibleScale d η H →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ X : ℝ in atTop, momentHL d (2 * s - 2) X (H X) ≤ M) :
    ∀ s : ℝ, 1 ≤ s → HLMoment d η s := by
  intro s hs
  by_cases hs2 : s ≤ 2
  · exact hlMoment_mono_s d η s 2 hη (by linarith) hs2 hL2
  · push Not at hs2
    intro H hH
    obtain ⟨M, _hM0, hMev⟩ := hBdd s hs2 H hH
    have hT2 := hL2 H hH
    have hProd : Tendsto (fun X : ℝ => Real.sqrt (momentHL d 2 X (H X) * M)) atTop (nhds 0) := by
      have hmul : Tendsto (fun X : ℝ => momentHL d 2 X (H X) * M) atTop (nhds (0 * M)) :=
        hT2.mul_const M
      rw [zero_mul] at hmul
      simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hmul
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hProd ?_ ?_
    · exact Filter.Eventually.of_forall fun X => avgPow_nonneg (H X) s _
    · filter_upwards [hMev] with X hMX
      have hcs := avgPow_sq_le_l2_mul_higher (H X) s (by linarith)
        (fun h => T d X h / X - Sd d h)
      have hsq_le : (momentHL d s X (H X)) ^ 2 ≤ momentHL d 2 X (H X) * M := by
        calc (momentHL d s X (H X)) ^ 2
            ≤ momentHL d 2 X (H X) * momentHL d (2 * s - 2) X (H X) := hcs
          _ ≤ momentHL d 2 X (H X) * M :=
              mul_le_mul_of_nonneg_left hMX (avgPow_nonneg (H X) 2 _)
      exact Real.le_sqrt_of_sq_le hsq_le

/-! ### Isolated analytic core of Paper 4 Section 3 and assembly of `H4P.SpecHL.reduction` -/

/-- **Isolated analytic input (`Section3L2Reduction`)** for Paper 4 Theorem `thm:reduction`
(`H4-final-v7.5.tex`, Section 3, lines 185–325):
1. `l2_of_allCenterL2`: the bottom-up `W`-trick telescoping (`lem:parseval-sharp`,
   `lem:majorant-m4`, `lem:transfer-T1`, Peluse [Pel20, Theorem 3.3], and Tao–Ziegler [TZ18])
   proving the `L²` case `HLMoment d η 2` from `AllCenterL2 θ` for `0 ≤ θ < 1/3`, `d ≥ 2`,
   `θ < η ≤ 1/d`.
2. `higher_moment_bounded`: the eventual `O(1)` bound on `momentHL d (2 * s - 2) X (H X)` for
   `s > 2` (derived in Paper 4 Section 3, lines 189–199, from Selberg's upper bound sieve
   [HR74, Theorem 5.7] and divisor-expansion moments of `S_d(h)`). -/
structure Section3L2Reduction : Prop where
  l2_of_allCenterL2 :
    ∀ θ : ℝ, 0 ≤ θ → θ < 1 / 3 → AllCenterL2 θ →
    ∀ d : ℕ, 2 ≤ d → ∀ η : ℝ, θ < η → η ≤ 1 / (d : ℝ) →
      HLMoment d η 2
  higher_moment_bounded :
    ∀ d : ℕ, 2 ≤ d → ∀ η : ℝ, 0 < η → η ≤ 1 / (d : ℝ) →
    ∀ s : ℝ, 2 < s → ∀ H : ℝ → ℕ, AdmissibleScale d η H →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ X : ℝ in atTop, momentHL d (2 * s - 2) X (H X) ≤ M

/-- **Theorem `thm:reduction` (`H4P.SpecHL.reduction`, exact frozen type)**
from `Section3L2Reduction`, reducing arbitrary real `s ≥ 1` unconditionally to `s = 2` via
`hlMoment_of_l2_and_moment_bound` (power-mean for `1 ≤ s ≤ 2` and Cauchy–Schwarz for `s > 2`). -/
theorem reduction_of_section3L2 (hSec3 : Section3L2Reduction) :
    type_of% @H4P.SpecHL.reduction := by
  intro θ hθ0 hθ1 hL2 d hd η hη1 hη2 s hs
  have hη0 : 0 < η := lt_of_le_of_lt hθ0 hη1
  exact hlMoment_of_l2_and_moment_bound d η hη0
    (hSec3.l2_of_allCenterL2 θ hθ0 hθ1 hL2 d hd η hη1 hη2)
    (hSec3.higher_moment_bounded d hd η hη0 hη2)
    s hs

end H4P.HL.UR

#print axioms H4P.HL.UR.avgPow_nonneg
#print axioms H4P.HL.UR.avgPow_le_rpow_avgPow
#print axioms H4P.HL.UR.avgPow_sq_le_l2_mul_higher
#print axioms H4P.HL.UR.admissibleScale_mono_eta
#print axioms H4P.HL.UR.allCenterL2_mono_theta
#print axioms H4P.HL.UR.hlMoment_mono_s
#print axioms H4P.HL.UR.hlMoment_of_l2_and_moment_bound
#print axioms H4P.HL.UR.reduction_of_section3L2
