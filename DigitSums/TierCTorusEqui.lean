/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L011 Package 4 (Tier C shared tool T-ET 2D + T-KH torus bridge,
`BLUEPRINT.md` §3, D11 `lem:torus_2d`, `lem:j0_equi`, and D12 §5):
2D Erdős–Turán–Koksma (Koksma–Szüsz) torus discrepancy via Vaaler trigonometric polynomials,
discharging `ErdosTuran.KoksmaSzusz2`, 2D linear arithmetic-progression torus discrepancy,
and 1D/2D piecewise-constant torus equidistribution combining Erdős–Turán with
`TierCKoksmaHlawka`.

Main exported theorems (`DigitSums.TierCTorusEqui`):
1. `erdos_turan_2d`: Exact 2D Erdős–Turán–Koksma box-discrepancy bound on any finite set `S`,
   with explicit constants `4` and `12`.
2. `koksma_szusz_2_holds`: Proves the open target `DigitSums.ErdosTuran.KoksmaSzusz2 12`.
3. `erdos_turan_2d_origin`: Origin-anchored 2D star-discrepancy bound directly matching
   `TierCKoksmaHlawka.localDiscrep2D`.
4. `norm_weylSum2D_AP_le`: Trivial + geometric-sum bound `min T (1 / (2 * |θ|))` for 2D linear APs.
5. `erdos_turan_2d_AP`: 2D linear arithmetic-progression box-discrepancy bound (D11 `lem:torus_2d` core).
6. `torus_1d_step_equi`: 1D piecewise-constant torus equidistribution (`ErdosTuran` + `TierCKoksmaHlawka`).
7. `torus_2d_step_equi`: 2D piecewise-constant torus equidistribution (`erdos_turan_2d` + `TierCKoksmaHlawka`).
8. `torus_2d_AP_step_equi`: 2D linear-AP piecewise-constant torus equidistribution (D11 `lem:torus_2d` /
   `lem:j0_equi` quantitative equidistribution bound).
-/
import Mathlib
import DigitSums.Vaaler
import DigitSums.ErdosTuran
import DigitSums.TierCKoksmaHlawka

set_option autoImplicit false

namespace DigitSums.TierCTorusEqui

open Finset BigOperators
open scoped Classical

open DigitSums.ErdosTuran (e e_add e_zero e_int e_add_int e_nat_mul norm_e norm_geom_le')
open DigitSums.TierCKoksmaHlawka (localDiscrep1D localDiscrep2D stepEval1D stepIntegral1D
  stepEval2D stepIntegral2D koksma_hlawka_1d_jump_count koksma_hlawka_2d_jump_count)

/-! ## 1. Definitions and 1D Vaaler shifted-arc majorant/minorant -/

/-- Standard Erdős–Turán–Koksma frequency weight `r(h) = max(1, |h|)`. -/
noncomputable def rWeight (h : ℤ) : ℝ := max (1 : ℝ) |(h : ℝ)|

lemma rWeight_pos (h : ℤ) : 0 < rWeight h := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

lemma rWeight_zero : rWeight 0 = 1 := by simp [rWeight]

lemma rWeight_of_ne_zero {h : ℤ} (h0 : h ≠ 0) : rWeight h = |(h : ℝ)| := by
  unfold rWeight
  have h1 : (1 : ℝ) ≤ |(h : ℝ)| := by
    have : (1 : ℤ) ≤ |h| := Int.one_le_abs h0
    exact_mod_cast this
  exact max_eq_right h1

/-- Number of `n ∈ S` with `(x n, y n) mod 1 ∈ [α₁, α₁ + ℓ₁) × [α₂, α₂ + ℓ₂)`. -/
noncomputable def torusBoxCount {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (x y : ι → ℝ) (α₁ α₂ ℓ₁ ℓ₂ : ℝ) : ℕ :=
  (S.filter (fun n => Int.fract (x n - α₁) < ℓ₁ ∧ Int.fract (y n - α₂) < ℓ₂)).card

/-- 2D Weyl exponential sum `∑_{n ∈ S} e(h₁ x_n + h₂ y_n)`. -/
noncomputable def weylSum2D {ι : Type*} (S : Finset ι) (x y : ι → ℝ) (h₁ h₂ : ℤ) : ℂ :=
  ∑ n ∈ S, e ((h₁ : ℝ) * x n + (h₂ : ℝ) * y n)

/-- Explicit 2D Erdős–Turán–Koksma upper bound at cutoff `H ≥ 1`. -/
noncomputable def discrepBound2D {ι : Type*} (S : Finset ι) (x y : ι → ℝ) (H : ℕ) : ℝ :=
  4 * (S.card : ℝ) / ((H : ℝ) + 1) +
    12 * ∑ h₁ ∈ Icc (-(H : ℤ)) H, ∑ h₂ ∈ Icc (-(H : ℤ)) H,
      if h₁ = 0 ∧ h₂ = 0 then 0 else
        ‖weylSum2D S x y h₁ h₂‖ / (rWeight h₁ * rWeight h₂)

lemma discrepBound2D_nonneg {ι : Type*} (S : Finset ι) (x y : ι → ℝ) (H : ℕ) :
    0 ≤ discrepBound2D S x y H := by
  unfold discrepBound2D
  apply add_nonneg (by positivity)
  apply mul_nonneg (by norm_num)
  refine Finset.sum_nonneg fun h₁ _ => Finset.sum_nonneg fun h₂ _ => ?_
  split_ifs
  · exact le_rfl
  · exact div_nonneg (norm_nonneg _) (mul_nonneg (rWeight_pos h₁).le (rWeight_pos h₂).le)

/-- From `Vaaler.vaalerStrong`, extract shifted trigonometric majorant and minorant coefficients
`cP, cM : ℤ → ℂ` for the arc indicator `t ↦ 1_{{t - α} < ℓ}` at degree `H ≥ 1`. -/
private lemma vaaler_arc_maj_min (α ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (H : ℕ) (hH : 1 ≤ H) :
    ∃ cP cM : ℤ → ℂ,
      cP 0 = ((ℓ + 1 / ((H : ℝ) + 1) : ℝ) : ℂ) ∧
      cM 0 = ((ℓ - 1 / ((H : ℝ) + 1) : ℝ) : ℂ) ∧
      (∀ h ∈ Icc (-(H : ℤ)) H, ‖cP h‖ ≤ 2 / rWeight h ∧ ‖cM h‖ ≤ 2 / rWeight h) ∧
      (∀ t : ℝ,
        (∑ h ∈ Icc (-(H : ℤ)) H, cP h * e ((h : ℝ) * t)).im = 0 ∧
        (∑ h ∈ Icc (-(H : ℤ)) H, cM h * e ((h : ℝ) * t)).im = 0 ∧
        (∑ h ∈ Icc (-(H : ℤ)) H, cM h * e ((h : ℝ) * t)).re ≤
          (if Int.fract (t - α) < ℓ then (1 : ℝ) else 0) ∧
        (if Int.fract (t - α) < ℓ then (1 : ℝ) else 0) ≤
          (∑ h ∈ Icc (-(H : ℤ)) H, cP h * e ((h : ℝ) * t)).re) := by
  obtain ⟨a, b, ha0, hb0, ha_bd, hb_bd, -, -, hpt⟩ :=
    DigitSums.Vaaler.vaalerStrong ℓ hℓ0 hℓ1 H hH
  refine ⟨fun h => (a h + b h) * e (-((h : ℝ) * α)),
          fun h => (a h - b h) * e (-((h : ℝ) * α)), ?_, ?_, ?_, ?_⟩
  · simp [ha0, hb0, e_zero]
  · simp [ha0, hb0, e_zero]
  · intro h hh
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have hNpos : (0 : ℝ) < (H : ℝ) + 1 := by positivity
    have hsum_bd : ‖a h‖ + ‖b h‖ ≤ 2 / rWeight h := by
      by_cases h0 : h = 0
      · subst h0
        rw [ha0, rWeight_zero, div_one]
        have hna : ‖(ℓ : ℂ)‖ = ℓ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hℓ0]
        have hnb : ‖b 0‖ ≤ 1 / ((H : ℝ) + 1) := hb_bd 0
        have hinv : 1 / ((H : ℝ) + 1) ≤ 1 := by rw [div_le_one hNpos]; linarith
        linarith
      · rw [rWeight_of_ne_zero h0]
        have habs_pos : (0 : ℝ) < |(h : ℝ)| := abs_pos.mpr (by exact_mod_cast h0)
        have h1 : ‖a h‖ ≤ 1 / |(h : ℝ)| := by
          refine (ha_bd h h0).trans ((min_le_right _ _).trans ?_)
          have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
          exact div_le_div_of_nonneg_left zero_le_one habs_pos (by nlinarith)
        have h2 : ‖b h‖ ≤ 1 / |(h : ℝ)| := by
          refine (hb_bd h).trans ?_
          have hm := Finset.mem_Icc.mp hh
          have habs_le : |(h : ℝ)| ≤ (H : ℝ) := by
            rw [abs_le]
            exact ⟨by exact_mod_cast hm.1, by exact_mod_cast hm.2⟩
          exact div_le_div_of_nonneg_left zero_le_one habs_pos (by linarith)
        have h2eq : 1 / |(h : ℝ)| + 1 / |(h : ℝ)| = 2 / |(h : ℝ)| := by ring
        linarith
    have hP : ‖(a h + b h) * e (-((h : ℝ) * α))‖ ≤ 2 / rWeight h := by
      rw [norm_mul, norm_e, mul_one]
      exact (norm_add_le _ _).trans hsum_bd
    have hM : ‖(a h - b h) * e (-((h : ℝ) * α))‖ ≤ 2 / rWeight h := by
      rw [norm_mul, norm_e, mul_one]
      exact (norm_sub_le _ _).trans hsum_bd
    exact ⟨hP, hM⟩
  · intro t
    obtain ⟨hAim, hBim, hnorm⟩ := hpt (t - α)
    have hA_eq : ∑ h ∈ Icc (-(H : ℤ)) H, a h * DigitSums.ee ((h : ℝ) * (t - α)) =
        ∑ h ∈ Icc (-(H : ℤ)) H, a h * e (-((h : ℝ) * α)) * e ((h : ℝ) * t) := by
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [DigitSums.Vaaler.ee_eq_e, mul_assoc, ← e_add]
      congr 2; ring
    have hB_eq : ∑ h ∈ Icc (-(H : ℤ)) H, b h * DigitSums.ee ((h : ℝ) * (t - α)) =
        ∑ h ∈ Icc (-(H : ℤ)) H, b h * e (-((h : ℝ) * α)) * e ((h : ℝ) * t) := by
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [DigitSums.Vaaler.ee_eq_e, mul_assoc, ← e_add]
      congr 2; ring
    have hP_eq : ∑ h ∈ Icc (-(H : ℤ)) H, (a h + b h) * e (-((h : ℝ) * α)) * e ((h : ℝ) * t) =
        (∑ h ∈ Icc (-(H : ℤ)) H, a h * DigitSums.ee ((h : ℝ) * (t - α))) +
        (∑ h ∈ Icc (-(H : ℤ)) H, b h * DigitSums.ee ((h : ℝ) * (t - α))) := by
      rw [hA_eq, hB_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ => by ring
    have hM_eq : ∑ h ∈ Icc (-(H : ℤ)) H, (a h - b h) * e (-((h : ℝ) * α)) * e ((h : ℝ) * t) =
        (∑ h ∈ Icc (-(H : ℤ)) H, a h * DigitSums.ee ((h : ℝ) * (t - α))) -
        (∑ h ∈ Icc (-(H : ℤ)) H, b h * DigitSums.ee ((h : ℝ) * (t - α))) := by
      rw [hA_eq, hB_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun h _ => by ring
    rw [hP_eq, hM_eq]
    have hPim : ((∑ h ∈ Icc (-(H : ℤ)) H, a h * DigitSums.ee ((h : ℝ) * (t - α))) +
        (∑ h ∈ Icc (-(H : ℤ)) H, b h * DigitSums.ee ((h : ℝ) * (t - α)))).im = 0 := by
      simp [hAim, hBim]
    have hMim : ((∑ h ∈ Icc (-(H : ℤ)) H, a h * DigitSums.ee ((h : ℝ) * (t - α))) -
        (∑ h ∈ Icc (-(H : ℤ)) H, b h * DigitSums.ee ((h : ℝ) * (t - α)))).im = 0 := by
      simp [hAim, hBim]
    have hre_abs : |(if Int.fract (t - α) < ℓ then (1 : ℝ) else 0) -
        (∑ h ∈ Icc (-(H : ℤ)) H, a h * DigitSums.ee ((h : ℝ) * (t - α))).re| ≤
        (∑ h ∈ Icc (-(H : ℤ)) H, b h * DigitSums.ee ((h : ℝ) * (t - α))).re := by
      have hsub_eq : (((if Int.fract (t - α) < ℓ then (1 : ℝ) else 0) : ℝ) : ℂ) -
          (∑ h ∈ Icc (-(H : ℤ)) H, a h * DigitSums.ee ((h : ℝ) * (t - α))) =
          ((((if Int.fract (t - α) < ℓ then (1 : ℝ) else 0) -
            (∑ h ∈ Icc (-(H : ℤ)) H, a h * DigitSums.ee ((h : ℝ) * (t - α))).re) : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [hAim]
      rw [hsub_eq, Complex.norm_real, Real.norm_eq_abs] at hnorm
      exact hnorm
    have habs := abs_le.mp hre_abs
    refine ⟨hPim, hMim, ?_, ?_⟩
    · simp only [Complex.sub_re]; linarith
    · simp only [Complex.add_re]; linarith

/-! ## 2. Exact 2D Erdős–Turán–Koksma (Koksma–Szüsz) inequality -/

/-- Exact pointwise algebraic sandwich for the product of two `[0, 1]` indicators:
if `Mᵢ ≤ χᵢ ≤ Pᵢ` and `0 ≤ χᵢ`, then
`P₁ M₂ + M₁ P₂ - P₁ P₂ ≤ χ₁ χ₂ ≤ P₁ P₂`. -/
private lemma box_majorant_minorant {χ₁ χ₂ P₁ P₂ M₁ M₂ : ℝ}
    (hχ₁0 : 0 ≤ χ₁) (hχ₂0 : 0 ≤ χ₂)
    (hM₁ : M₁ ≤ χ₁) (hP₁ : χ₁ ≤ P₁) (hM₂ : M₂ ≤ χ₂) (hP₂ : χ₂ ≤ P₂) :
    P₁ * M₂ + M₁ * P₂ - P₁ * P₂ ≤ χ₁ * χ₂ ∧ χ₁ * χ₂ ≤ P₁ * P₂ := by
  have hP₁0 : 0 ≤ P₁ := le_trans hχ₁0 hP₁
  have hP₂0 : 0 ≤ P₂ := le_trans hχ₂0 hP₂
  constructor
  · have hdiff : χ₁ * χ₂ - (P₁ * M₂ + M₁ * P₂ - P₁ * P₂) =
        (P₁ - χ₁) * (P₂ - χ₂) + P₁ * (χ₂ - M₂) + (χ₁ - M₁) * P₂ := by ring
    have h1 : 0 ≤ (P₁ - χ₁) * (P₂ - χ₂) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ P₁ * (χ₂ - M₂) := mul_nonneg hP₁0 (by linarith)
    have h3 : 0 ≤ (χ₁ - M₁) * P₂ := mul_nonneg (by linarith) hP₂0
    linarith
  · exact mul_le_mul hP₁ hP₂ hχ₂0 hP₁0

/-- Split the `(0, 0)` frequency from a 2D trigonometric sum over `[-H, H]^2`. -/
private lemma sum_2d_split_zero {H : ℕ} (F : ℤ → ℤ → ℂ) :
    ∑ h₁ ∈ Icc (-(H : ℤ)) H, ∑ h₂ ∈ Icc (-(H : ℤ)) H, F h₁ h₂ =
      F 0 0 + ∑ h₁ ∈ Icc (-(H : ℤ)) H, ∑ h₂ ∈ Icc (-(H : ℤ)) H,
        if h₁ = 0 ∧ h₂ = 0 then 0 else F h₁ h₂ := by
  have h0 : (0 : ℤ) ∈ Icc (-(H : ℤ)) H := by simp
  have hsub : (∑ h₁ ∈ Icc (-(H : ℤ)) H, ∑ h₂ ∈ Icc (-(H : ℤ)) H,
      if h₁ = 0 ∧ h₂ = 0 then F h₁ h₂ else 0) = F 0 0 := by
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro h₂ _ hne; simp [hne]
      · intro hn; exact absurd h0 hn
    · intro h₁ _ hne
      refine Finset.sum_eq_zero fun h₂ _ => ?_
      simp [hne]
    · intro hn; exact absurd h0 hn
  rw [← hsub, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h₁ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h₂ _ => ?_
  split_ifs <;> simp

/-- **2D Erdős–Turán–Koksma (Koksma–Szüsz) inequality** with explicit constants `4` and `12`:
for any finite set `S`, real coordinates `(x_n, y_n)`, torus box `[α₁, α₁ + ℓ₁) × [α₂, α₂ + ℓ₂)`
with `0 ≤ ℓ₁, ℓ₂ ≤ 1`, and cutoff `H ≥ 1`:
`|#{n ∈ S : {x_n - α₁} < ℓ₁ ∧ {y_n - α₂} < ℓ₂} - |S| · ℓ₁ · ℓ₂| ≤ 4|S|/(H+1) +
  12 ∑_{(h₁, h₂) ∈ [-H, H]^2 \ {(0,0)}} |∑_{n ∈ S} e(h₁ x_n + h₂ y_n)| / (r(h₁) r(h₂))`. -/
theorem erdos_turan_2d {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (x y : ι → ℝ) (α₁ α₂ ℓ₁ ℓ₂ : ℝ)
    (hℓ₁0 : 0 ≤ ℓ₁) (hℓ₁1 : ℓ₁ ≤ 1) (hℓ₂0 : 0 ≤ ℓ₂) (hℓ₂1 : ℓ₂ ≤ 1)
    (H : ℕ) (hH : 1 ≤ H) :
    |(torusBoxCount S x y α₁ α₂ ℓ₁ ℓ₂ : ℝ) - (S.card : ℝ) * (ℓ₁ * ℓ₂)| ≤
      discrepBound2D S x y H := by
  obtain ⟨cP₁, cM₁, hcP₁0, hcM₁0, hc₁_bd, hpt₁⟩ := vaaler_arc_maj_min α₁ ℓ₁ hℓ₁0 hℓ₁1 H hH
  obtain ⟨cP₂, cM₂, hcP₂0, hcM₂0, hc₂_bd, hpt₂⟩ := vaaler_arc_maj_min α₂ ℓ₂ hℓ₂0 hℓ₂1 H hH
  set I := Icc (-(H : ℤ)) H
  set δ : ℝ := 1 / ((H : ℝ) + 1)
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hδ0 : 0 < δ := by positivity
  have hδhalf : δ ≤ 1 / 2 := by
    show 1 / ((H : ℝ) + 1) ≤ 1 / 2
    exact div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith)
  -- Define 2D Fourier coefficients for majorant `U` and minorant `L`
  let cU : ℤ → ℤ → ℂ := fun h₁ h₂ => cP₁ h₁ * cP₂ h₂
  let cL : ℤ → ℤ → ℂ := fun h₁ h₂ => cP₁ h₁ * cM₂ h₂ + cM₁ h₁ * cP₂ h₂ - cP₁ h₁ * cP₂ h₂
  -- Helper: evaluate a 2D trig polynomial `∑ h₁ ∈ I, ∑ h₂ ∈ I, c h₁ h₂ * e(h₁ u + h₂ w)`
  let eval2D : (ℤ → ℤ → ℂ) → ℝ → ℝ → ℂ := fun c u w =>
    ∑ h₁ ∈ I, ∑ h₂ ∈ I, c h₁ h₂ * e ((h₁ : ℝ) * u + (h₂ : ℝ) * w)
  -- Product factorization for real-valued 1D trig polynomials
  have heval_prod : ∀ (f g : ℤ → ℂ) (u w : ℝ),
      (∑ h₁ ∈ I, f h₁ * e ((h₁ : ℝ) * u)) * (∑ h₂ ∈ I, g h₂ * e ((h₂ : ℝ) * w)) =
        eval2D (fun h₁ h₂ => f h₁ * g h₂) u w := by
    intro f g u w
    unfold eval2D
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [e_add]; ring
  -- Real part of product of real-valued complex numbers
  have hmul_re_real : ∀ z₁ z₂ : ℂ, z₁.im = 0 → z₂.im = 0 → (z₁ * z₂).re = z₁.re * z₂.re := by
    intro z₁ z₂ h1 h2; simp [Complex.mul_re, h1, h2]
  -- Pointwise bounds for each `n ∈ S`
  have hpt2D : ∀ n : ι,
      (eval2D cL (x n) (y n)).re ≤
        (if Int.fract (x n - α₁) < ℓ₁ ∧ Int.fract (y n - α₂) < ℓ₂ then (1 : ℝ) else 0) ∧
      (if Int.fract (x n - α₁) < ℓ₁ ∧ Int.fract (y n - α₂) < ℓ₂ then (1 : ℝ) else 0) ≤
        (eval2D cU (x n) (y n)).re := by
    intro n
    obtain ⟨hP₁im, hM₁im, hM₁le, hP₁ge⟩ := hpt₁ (x n)
    obtain ⟨hP₂im, hM₂im, hM₂le, hP₂ge⟩ := hpt₂ (y n)
    set zP₁ := ∑ h₁ ∈ I, cP₁ h₁ * e ((h₁ : ℝ) * x n)
    set zM₁ := ∑ h₁ ∈ I, cM₁ h₁ * e ((h₁ : ℝ) * x n)
    set zP₂ := ∑ h₂ ∈ I, cP₂ h₂ * e ((h₂ : ℝ) * y n)
    set zM₂ := ∑ h₂ ∈ I, cM₂ h₂ * e ((h₂ : ℝ) * y n)
    have hU_eq : eval2D cU (x n) (y n) = zP₁ * zP₂ := (heval_prod cP₁ cP₂ (x n) (y n)).symm
    have hL_eq : eval2D cL (x n) (y n) = zP₁ * zM₂ + zM₁ * zP₂ - zP₁ * zP₂ := by
      rw [heval_prod cP₁ cM₂, heval_prod cM₁ cP₂, heval_prod cP₁ cP₂]
      unfold eval2D
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun h₂ _ => by dsimp [cL]; ring
    have hUre : (eval2D cU (x n) (y n)).re = zP₁.re * zP₂.re := by
      rw [hU_eq, hmul_re_real _ _ hP₁im hP₂im]
    have hLre : (eval2D cL (x n) (y n)).re =
        zP₁.re * zM₂.re + zM₁.re * zP₂.re - zP₁.re * zP₂.re := by
      rw [hL_eq, Complex.sub_re, Complex.add_re,
        hmul_re_real _ _ hP₁im hM₂im, hmul_re_real _ _ hM₁im hP₂im,
        hmul_re_real _ _ hP₁im hP₂im]
    have hχeq : (if Int.fract (x n - α₁) < ℓ₁ ∧ Int.fract (y n - α₂) < ℓ₂ then (1 : ℝ) else 0) =
        (if Int.fract (x n - α₁) < ℓ₁ then (1 : ℝ) else 0) *
        (if Int.fract (y n - α₂) < ℓ₂ then (1 : ℝ) else 0) := by
      split_ifs <;> simp_all
    rw [hUre, hLre, hχeq]
    exact box_majorant_minorant (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
      hM₁le hP₁ge hM₂le hP₂ge
  -- Sum over `S`
  have hcount_eq : (torusBoxCount S x y α₁ α₂ ℓ₁ ℓ₂ : ℝ) =
      ∑ n ∈ S, (if Int.fract (x n - α₁) < ℓ₁ ∧ Int.fract (y n - α₂) < ℓ₂ then (1 : ℝ) else 0) := by
    unfold torusBoxCount
    rw [Finset.card_filter]; push_cast; rfl
  have hsum_L : (∑ n ∈ S, eval2D cL (x n) (y n)).re ≤ (torusBoxCount S x y α₁ α₂ ℓ₁ ℓ₂ : ℝ) := by
    rw [hcount_eq, Complex.re_sum]
    exact Finset.sum_le_sum fun n _ => (hpt2D n).1
  have hsum_U : (torusBoxCount S x y α₁ α₂ ℓ₁ ℓ₂ : ℝ) ≤ (∑ n ∈ S, eval2D cU (x n) (y n)).re := by
    rw [hcount_eq, Complex.re_sum]
    exact Finset.sum_le_sum fun n _ => (hpt2D n).2
  -- Exchange sums: `∑_{n ∈ S} eval2D c (x n) (y n) = |S| * c 0 0 + ∑_{(h₁,h₂) ≠ (0,0)} c h₁ h₂ * weylSum2D`
  have hexchange : ∀ c : ℤ → ℤ → ℂ,
      ∑ n ∈ S, eval2D c (x n) (y n) =
        (S.card : ℂ) * c 0 0 +
          ∑ h₁ ∈ I, ∑ h₂ ∈ I,
            if h₁ = 0 ∧ h₂ = 0 then 0 else c h₁ h₂ * weylSum2D S x y h₁ h₂ := by
    intro c
    have h1 : ∑ n ∈ S, eval2D c (x n) (y n) =
        ∑ h₁ ∈ I, ∑ h₂ ∈ I, c h₁ h₂ * weylSum2D S x y h₁ h₂ := by
      unfold eval2D weylSum2D
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h₂ _ => ?_
      rw [Finset.mul_sum]
    rw [h1, sum_2d_split_zero]
    congr 1
    unfold weylSum2D
    simp [e_zero, mul_comm]
  -- Bound the non-zero frequency sum for any `c` with `‖c h₁ h₂‖ ≤ K / (rWeight h₁ * rWeight h₂)`
  have htail_bd : ∀ (c : ℤ → ℤ → ℂ) (K : ℝ), 0 ≤ K →
      (∀ h₁ ∈ I, ∀ h₂ ∈ I, ‖c h₁ h₂‖ ≤ K / (rWeight h₁ * rWeight h₂)) →
      ‖∑ h₁ ∈ I, ∑ h₂ ∈ I,
          if h₁ = 0 ∧ h₂ = 0 then 0 else c h₁ h₂ * weylSum2D S x y h₁ h₂‖ ≤
        K * ∑ h₁ ∈ I, ∑ h₂ ∈ I,
          if h₁ = 0 ∧ h₂ = 0 then 0 else
            ‖weylSum2D S x y h₁ h₂‖ / (rWeight h₁ * rWeight h₂) := by
    intro c K hK hc
    calc ‖∑ h₁ ∈ I, ∑ h₂ ∈ I,
            if h₁ = 0 ∧ h₂ = 0 then 0 else c h₁ h₂ * weylSum2D S x y h₁ h₂‖
        ≤ ∑ h₁ ∈ I, ‖∑ h₂ ∈ I,
            if h₁ = 0 ∧ h₂ = 0 then 0 else c h₁ h₂ * weylSum2D S x y h₁ h₂‖ := norm_sum_le _ _
      _ ≤ ∑ h₁ ∈ I, ∑ h₂ ∈ I,
            ‖if h₁ = 0 ∧ h₂ = 0 then (0 : ℂ) else c h₁ h₂ * weylSum2D S x y h₁ h₂‖ :=
          Finset.sum_le_sum fun h₁ _ => norm_sum_le _ _
      _ ≤ ∑ h₁ ∈ I, ∑ h₂ ∈ I,
            K * (if h₁ = 0 ∧ h₂ = 0 then (0 : ℝ) else
              ‖weylSum2D S x y h₁ h₂‖ / (rWeight h₁ * rWeight h₂)) := by
          refine Finset.sum_le_sum fun h₁ hh₁ => Finset.sum_le_sum fun h₂ hh₂ => ?_
          split_ifs
          · simp
          · rw [norm_mul]
            calc ‖c h₁ h₂‖ * ‖weylSum2D S x y h₁ h₂‖
                ≤ (K / (rWeight h₁ * rWeight h₂)) * ‖weylSum2D S x y h₁ h₂‖ :=
                  mul_le_mul_of_nonneg_right (hc h₁ hh₁ h₂ hh₂) (norm_nonneg _)
              _ = K * (‖weylSum2D S x y h₁ h₂‖ / (rWeight h₁ * rWeight h₂)) := by ring
      _ = K * ∑ h₁ ∈ I, ∑ h₂ ∈ I,
            if h₁ = 0 ∧ h₂ = 0 then 0 else
              ‖weylSum2D S x y h₁ h₂‖ / (rWeight h₁ * rWeight h₂) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h₁ _ => (Finset.mul_sum _ _ _).symm
  -- Coefficient norm bounds for `cU` (K = 4 ≤ 12) and `cL` (K = 12)
  have hcU_bd : ∀ h₁ ∈ I, ∀ h₂ ∈ I, ‖cU h₁ h₂‖ ≤ 12 / (rWeight h₁ * rWeight h₂) := by
    intro h₁ hh₁ h₂ hh₂
    dsimp [cU]
    rw [norm_mul]
    have h1 := (hc₁_bd h₁ hh₁).1
    have h2 := (hc₂_bd h₂ hh₂).1
    have hr1 : 0 < rWeight h₁ := rWeight_pos h₁
    have hr2 : 0 < rWeight h₂ := rWeight_pos h₂
    calc ‖cP₁ h₁‖ * ‖cP₂ h₂‖ ≤ (2 / rWeight h₁) * (2 / rWeight h₂) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = 4 / (rWeight h₁ * rWeight h₂) := by ring
      _ ≤ 12 / (rWeight h₁ * rWeight h₂) :=
          div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hcL_bd : ∀ h₁ ∈ I, ∀ h₂ ∈ I, ‖cL h₁ h₂‖ ≤ 12 / (rWeight h₁ * rWeight h₂) := by
    intro h₁ hh₁ h₂ hh₂
    dsimp [cL]
    have h1P := (hc₁_bd h₁ hh₁).1
    have h1M := (hc₁_bd h₁ hh₁).2
    have h2P := (hc₂_bd h₂ hh₂).1
    have h2M := (hc₂_bd h₂ hh₂).2
    have hr1 : 0 < rWeight h₁ := rWeight_pos h₁
    have hr2 : 0 < rWeight h₂ := rWeight_pos h₂
    have hb1 : ‖cP₁ h₁ * cM₂ h₂‖ ≤ 4 / (rWeight h₁ * rWeight h₂) := by
      rw [norm_mul]
      calc ‖cP₁ h₁‖ * ‖cM₂ h₂‖ ≤ (2 / rWeight h₁) * (2 / rWeight h₂) :=
            mul_le_mul h1P h2M (norm_nonneg _) (by positivity)
        _ = 4 / (rWeight h₁ * rWeight h₂) := by ring
    have hb2 : ‖cM₁ h₁ * cP₂ h₂‖ ≤ 4 / (rWeight h₁ * rWeight h₂) := by
      rw [norm_mul]
      calc ‖cM₁ h₁‖ * ‖cP₂ h₂‖ ≤ (2 / rWeight h₁) * (2 / rWeight h₂) :=
            mul_le_mul h1M h2P (norm_nonneg _) (by positivity)
        _ = 4 / (rWeight h₁ * rWeight h₂) := by ring
    have hb3 : ‖cP₁ h₁ * cP₂ h₂‖ ≤ 4 / (rWeight h₁ * rWeight h₂) := by
      rw [norm_mul]
      calc ‖cP₁ h₁‖ * ‖cP₂ h₂‖ ≤ (2 / rWeight h₁) * (2 / rWeight h₂) :=
            mul_le_mul h1P h2P (norm_nonneg _) (by positivity)
        _ = 4 / (rWeight h₁ * rWeight h₂) := by ring
    have htri := (norm_sub_le (cP₁ h₁ * cM₂ h₂ + cM₁ h₁ * cP₂ h₂) (cP₁ h₁ * cP₂ h₂)).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    have h12 : 4 / (rWeight h₁ * rWeight h₂) + 4 / (rWeight h₁ * rWeight h₂) +
        4 / (rWeight h₁ * rWeight h₂) = 12 / (rWeight h₁ * rWeight h₂) := by ring
    linarith
  -- Zero-frequency main terms
  have hcU0 : (cU 0 0).re = (ℓ₁ + δ) * (ℓ₂ + δ) := by
    dsimp [cU]; rw [hcP₁0, hcP₂0, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hcL0 : (cL 0 0).re = (ℓ₁ + δ) * (ℓ₂ - δ) + (ℓ₁ - δ) * (ℓ₂ + δ) - (ℓ₁ + δ) * (ℓ₂ + δ) := by
    dsimp [cL]
    rw [hcP₁0, hcM₁0, hcP₂0, hcM₂0]
    norm_cast
  have hS0 : (0 : ℝ) ≤ (S.card : ℝ) := by positivity
  -- Assemble upper and lower bounds
  rw [abs_le]
  unfold discrepBound2D
  set tailSum := ∑ h₁ ∈ I, ∑ h₂ ∈ I,
    if h₁ = 0 ∧ h₂ = 0 then (0 : ℝ) else ‖weylSum2D S x y h₁ h₂‖ / (rWeight h₁ * rWeight h₂)
  constructor
  · -- Lower bound: `-(4|S|/(H+1) + 12 tailSum) ≤ count - |S| ℓ₁ ℓ₂`
    have hL_ex := hexchange cL
    rw [hL_ex, Complex.add_re] at hsum_L
    have hmain_L : ((S.card : ℂ) * cL 0 0).re = (S.card : ℝ) * (cL 0 0).re := by
      simp [Complex.mul_re]
    rw [hmain_L, hcL0] at hsum_L
    have htail_L := htail_bd cL 12 (by norm_num) hcL_bd
    have hre_L : -(12 * tailSum) ≤
        (∑ h₁ ∈ I, ∑ h₂ ∈ I,
          if h₁ = 0 ∧ h₂ = 0 then (0 : ℂ) else cL h₁ h₂ * weylSum2D S x y h₁ h₂).re := by
      have h1 := Complex.abs_re_le_norm
        (∑ h₁ ∈ I, ∑ h₂ ∈ I,
          if h₁ = 0 ∧ h₂ = 0 then (0 : ℂ) else cL h₁ h₂ * weylSum2D S x y h₁ h₂)
      have h2 := (abs_le.mp (h1.trans htail_L)).1
      exact h2
    have hδ_err : (ℓ₁ + δ) * (ℓ₂ - δ) + (ℓ₁ - δ) * (ℓ₂ + δ) - (ℓ₁ + δ) * (ℓ₂ + δ) ≥
        ℓ₁ * ℓ₂ - 4 * δ := by
      have hexp : (ℓ₁ + δ) * (ℓ₂ - δ) + (ℓ₁ - δ) * (ℓ₂ + δ) - (ℓ₁ + δ) * (ℓ₂ + δ) =
          ℓ₁ * ℓ₂ - (ℓ₁ + ℓ₂) * δ - 3 * δ ^ 2 := by ring
      rw [hexp]
      nlinarith
    have hS_err : (S.card : ℝ) * (ℓ₁ * ℓ₂ - 4 * δ) ≤
        (S.card : ℝ) * ((ℓ₁ + δ) * (ℓ₂ - δ) + (ℓ₁ - δ) * (ℓ₂ + δ) - (ℓ₁ + δ) * (ℓ₂ + δ)) :=
      mul_le_mul_of_nonneg_left hδ_err hS0
    have h4δ : 4 * (S.card : ℝ) / ((H : ℝ) + 1) = (S.card : ℝ) * (4 * δ) := by
      dsimp [δ]; ring
    linarith
  · -- Upper bound: `count - |S| ℓ₁ ℓ₂ ≤ 4|S|/(H+1) + 12 tailSum`
    have hU_ex := hexchange cU
    rw [hU_ex, Complex.add_re] at hsum_U
    have hmain_U : ((S.card : ℂ) * cU 0 0).re = (S.card : ℝ) * (cU 0 0).re := by
      simp [Complex.mul_re]
    rw [hmain_U, hcU0] at hsum_U
    have htail_U := htail_bd cU 12 (by norm_num) hcU_bd
    have hre_U : (∑ h₁ ∈ I, ∑ h₂ ∈ I,
          if h₁ = 0 ∧ h₂ = 0 then (0 : ℂ) else cU h₁ h₂ * weylSum2D S x y h₁ h₂).re ≤
        12 * tailSum := by
      have h1 := Complex.abs_re_le_norm
        (∑ h₁ ∈ I, ∑ h₂ ∈ I,
          if h₁ = 0 ∧ h₂ = 0 then (0 : ℂ) else cU h₁ h₂ * weylSum2D S x y h₁ h₂)
      exact (le_abs_self _).trans (h1.trans htail_U)
    have hδ_err : (ℓ₁ + δ) * (ℓ₂ + δ) ≤ ℓ₁ * ℓ₂ + 4 * δ := by
      have hexp : (ℓ₁ + δ) * (ℓ₂ + δ) = ℓ₁ * ℓ₂ + (ℓ₁ + ℓ₂) * δ + δ ^ 2 := by ring
      rw [hexp]
      nlinarith
    have hS_err : (S.card : ℝ) * ((ℓ₁ + δ) * (ℓ₂ + δ)) ≤ (S.card : ℝ) * (ℓ₁ * ℓ₂ + 4 * δ) :=
      mul_le_mul_of_nonneg_left hδ_err hS0
    have h4δ : 4 * (S.card : ℝ) / ((H : ℝ) + 1) = (S.card : ℝ) * (4 * δ) := by
      dsimp [δ]; ring
    linarith

/-- **Discharges the open `ErdosTuran.KoksmaSzusz2` target** with explicit constant `C = 12`. -/
theorem koksma_szusz_2_holds : DigitSums.ErdosTuran.KoksmaSzusz2 12 := by
  intro N x y α₁ α₂ ℓ₁ ℓ₂ hℓ₁0 hℓ₁1 hℓ₂0 hℓ₂1 H hH
  have h2d := erdos_turan_2d (Finset.univ : Finset (Fin N)) x y α₁ α₂ ℓ₁ ℓ₂ hℓ₁0 hℓ₁1 hℓ₂0 hℓ₂1 H hH
  unfold torusBoxCount discrepBound2D weylSum2D rWeight at h2d
  simp only [Finset.card_univ, Fintype.card_fin] at h2d
  have hmul : (N : ℝ) * ℓ₁ * ℓ₂ = (N : ℝ) * (ℓ₁ * ℓ₂) := by ring
  rw [hmul]
  refine h2d.trans ?_
  rw [mul_add]
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have h1 : 4 * (N : ℝ) / ((H : ℝ) + 1) ≤ 12 * ((N : ℝ) / (H : ℝ)) := by
    have hle1 : 4 * (N : ℝ) / ((H : ℝ) + 1) ≤ 4 * (N : ℝ) / (H : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hHpos (by linarith)
    have hle2 : 4 * (N : ℝ) / (H : ℝ) ≤ 12 * ((N : ℝ) / (H : ℝ)) := by
      have : 4 * (N : ℝ) / (H : ℝ) = 4 * ((N : ℝ) / (H : ℝ)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact hle1.trans hle2
  linarith

/-- Origin-anchored 2D star-discrepancy bound matching `TierCKoksmaHlawka.localDiscrep2D`. -/
theorem erdos_turan_2d_origin {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (x y : ι → ℝ) (H : ℕ) (hH : 1 ≤ H)
    (u w : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    |localDiscrep2D S (fun n => Int.fract (x n)) (fun n => Int.fract (y n)) u w| ≤
      discrepBound2D S x y H := by
  have h2d := erdos_turan_2d S x y 0 0 u w hu0 hu1 hw0 hw1 H hH
  have heq : localDiscrep2D S (fun n => Int.fract (x n)) (fun n => Int.fract (y n)) u w =
      (torusBoxCount S x y 0 0 u w : ℝ) - (S.card : ℝ) * (u * w) := by
    unfold localDiscrep2D TierCKoksmaHlawka.countBox2D torusBoxCount
    simp only [sub_zero]
  rw [heq]
  exact h2d

/-! ## 3. 2D linear arithmetic progressions on the torus (`lem:torus_2d` analytic core) -/

/-- Distance to the nearest integer `‖θ‖ = |θ - round θ| ∈ [0, 1/2]`. -/
noncomputable def distToInt (θ : ℝ) : ℝ := |θ - round θ|

lemma distToInt_nonneg (θ : ℝ) : 0 ≤ distToInt θ := abs_nonneg _

lemma distToInt_le_half (θ : ℝ) : distToInt θ ≤ 1 / 2 := abs_sub_round θ

/-- Trivial and geometric-sum bound for a 2D linear AP Weyl sum:
`‖∑_{t < T} e(h₁(t ξ₁ + β₁) + h₂(t ξ₂ + β₂))‖ ≤ min T (1 / (2 * ‖h₁ ξ₁ + h₂ ξ₂‖))`
whenever `h₁ ξ₁ + h₂ ξ₂ ∉ ℤ`. -/
theorem norm_weylSum2D_AP_le (T : ℕ) (ξ₁ ξ₂ β₁ β₂ : ℝ) (h₁ h₂ : ℤ)
    (hθ : (h₁ : ℝ) * ξ₁ + (h₂ : ℝ) * ξ₂ - round ((h₁ : ℝ) * ξ₁ + (h₂ : ℝ) * ξ₂) ≠ 0) :
    ‖weylSum2D (range T) (fun t : ℕ => (t : ℝ) * ξ₁ + β₁) (fun t : ℕ => (t : ℝ) * ξ₂ + β₂) h₁ h₂‖ ≤
      min (T : ℝ) (1 / (2 * distToInt ((h₁ : ℝ) * ξ₁ + (h₂ : ℝ) * ξ₂))) := by
  apply le_min
  · unfold weylSum2D
    calc ‖∑ t ∈ range T, e ((h₁ : ℝ) * ((t : ℝ) * ξ₁ + β₁) + (h₂ : ℝ) * ((t : ℝ) * ξ₂ + β₂))‖
        ≤ ∑ t ∈ range T, ‖e ((h₁ : ℝ) * ((t : ℝ) * ξ₁ + β₁) + (h₂ : ℝ) * ((t : ℝ) * ξ₂ + β₂))‖ :=
          norm_sum_le _ _
      _ = (T : ℝ) := by simp [norm_e]
  · set α := (h₁ : ℝ) * ξ₁ + (h₂ : ℝ) * ξ₂
    set θ := α - round α
    have hsum : weylSum2D (range T) (fun t : ℕ => (t : ℝ) * ξ₁ + β₁)
        (fun t : ℕ => (t : ℝ) * ξ₂ + β₂) h₁ h₂ =
        e ((h₁ : ℝ) * β₁ + (h₂ : ℝ) * β₂) * ∑ t ∈ range T, e ((t : ℝ) * θ) := by
      unfold weylSum2D
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← e_add]
      have harg : (h₁ : ℝ) * β₁ + (h₂ : ℝ) * β₂ + (t : ℝ) * θ =
          ((h₁ : ℝ) * ((t : ℝ) * ξ₁ + β₁) + (h₂ : ℝ) * ((t : ℝ) * ξ₂ + β₂)) +
            ((-(t * round α) : ℤ) : ℝ) := by
        dsimp [θ, α]; push_cast; ring
      rw [harg, e_add_int]
    rw [hsum, norm_mul, norm_e, one_mul]
    exact norm_geom_le' (abs_sub_round α) hθ T

/-- Explicit 2D linear-AP discrepancy upper bound for non-resonant frequencies `(ξ₁, ξ₂)`. -/
noncomputable def discrepBound2DAP (T : ℕ) (ξ₁ ξ₂ : ℝ) (H : ℕ) : ℝ :=
  4 * (T : ℝ) / ((H : ℝ) + 1) +
    12 * ∑ h₁ ∈ Icc (-(H : ℤ)) H, ∑ h₂ ∈ Icc (-(H : ℤ)) H,
      if h₁ = 0 ∧ h₂ = 0 then 0 else
        min (T : ℝ) (1 / (2 * distToInt ((h₁ : ℝ) * ξ₁ + (h₂ : ℝ) * ξ₂))) /
          (rWeight h₁ * rWeight h₂)

lemma discrepBound2DAP_nonneg (T : ℕ) (ξ₁ ξ₂ : ℝ) (H : ℕ) :
    0 ≤ discrepBound2DAP T ξ₁ ξ₂ H := by
  unfold discrepBound2DAP
  apply add_nonneg (by positivity)
  apply mul_nonneg (by norm_num)
  refine Finset.sum_nonneg fun h₁ _ => Finset.sum_nonneg fun h₂ _ => ?_
  split_ifs
  · exact le_rfl
  · apply div_nonneg _ (mul_nonneg (rWeight_pos h₁).le (rWeight_pos h₂).le)
    exact le_min (by positivity) (div_nonneg zero_le_one (mul_nonneg zero_le_two (distToInt_nonneg _)))

/-- **2D linear-AP Erdős–Turán–Koksma bound** (analytic core of D11 `lem:torus_2d`):
for `x_t = t ξ₁ + β₁`, `y_t = t ξ₂ + β₂` (`0 ≤ t < T`) and non-resonant `(ξ₁, ξ₂)` up to `H ≥ 1`
(i.e. `h₁ ξ₁ + h₂ ξ₂ ∉ ℤ` for all `0 < max(|h₁|, |h₂|) ≤ H`), the 2D box discrepancy is bounded by
`discrepBound2DAP T ξ₁ ξ₂ H`. -/
theorem erdos_turan_2d_AP (T : ℕ) (ξ₁ ξ₂ β₁ β₂ α₁ α₂ ℓ₁ ℓ₂ : ℝ)
    (hℓ₁0 : 0 ≤ ℓ₁) (hℓ₁1 : ℓ₁ ≤ 1) (hℓ₂0 : 0 ≤ ℓ₂) (hℓ₂1 : ℓ₂ ≤ 1)
    (H : ℕ) (hH : 1 ≤ H)
    (hξ : ∀ h₁ ∈ Icc (-(H : ℤ)) H, ∀ h₂ ∈ Icc (-(H : ℤ)) H, ¬(h₁ = 0 ∧ h₂ = 0) →
      (h₁ : ℝ) * ξ₁ + (h₂ : ℝ) * ξ₂ - round ((h₁ : ℝ) * ξ₁ + (h₂ : ℝ) * ξ₂) ≠ 0) :
    |(torusBoxCount (range T) (fun t : ℕ => (t : ℝ) * ξ₁ + β₁) (fun t : ℕ => (t : ℝ) * ξ₂ + β₂)
        α₁ α₂ ℓ₁ ℓ₂ : ℝ) - (T : ℝ) * (ℓ₁ * ℓ₂)| ≤
      discrepBound2DAP T ξ₁ ξ₂ H := by
  have h2d := erdos_turan_2d (range T)
    (fun t : ℕ => (t : ℝ) * ξ₁ + β₁) (fun t : ℕ => (t : ℝ) * ξ₂ + β₂)
    α₁ α₂ ℓ₁ ℓ₂ hℓ₁0 hℓ₁1 hℓ₂0 hℓ₂1 H hH
  rw [Finset.card_range] at h2d
  refine h2d.trans ?_
  unfold discrepBound2D discrepBound2DAP
  rw [Finset.card_range]
  gcongr with h₁ hh₁ h₂ hh₂
  split_ifs with h0
  · exact le_rfl
  · exact div_le_div_of_nonneg_right
      (norm_weylSum2D_AP_le T ξ₁ ξ₂ β₁ β₂ h₁ h₂ (hξ h₁ hh₁ h₂ hh₂ h0))
      (mul_nonneg (rWeight_pos h₁).le (rWeight_pos h₂).le)

/-! ## 4. 1D and 2D piecewise-constant torus equidistribution (`T-ET` + `T-KH` bridge) -/

/-- **1D piecewise-constant torus equidistribution**:
combining `ErdosTuran.erdos_turan` with `TierCKoksmaHlawka.koksma_hlawka_1d_jump_count`,
for any finite set `S`, real points `x : ι → ℝ`, `J`-piece step function bounded by `M ≥ 0`,
and cutoff `H : ℕ`:
`‖∑_{n ∈ S} f({x_n}) - |S| ∫_0^1 f‖ ≤ 2 J M · (8|S|/(H+1) + 2 ∑_{h=1}^H |∑_{n ∈ S} e(h x_n)| / h)`. -/
theorem torus_1d_step_equi {ι : Type*} [DecidableEq ι] {J : ℕ}
    (S : Finset ι) (x : ι → ℝ)
    (t : Fin (J + 1) → ℝ) (ht_mono : Monotone t) (ht0 : t 0 = 0) (ht1 : t (Fin.last J) = 1)
    (v : Fin J → ℂ) {M : ℝ} (hM : ∀ j : Fin J, ‖v j‖ ≤ M) (hM0 : 0 ≤ M) (H : ℕ) :
    ‖(∑ n ∈ S, stepEval1D t v (Int.fract (x n))) - (S.card : ℂ) * stepIntegral1D t v‖ ≤
      2 * (J : ℝ) * M *
        (8 * (S.card : ℝ) / ((H : ℝ) + 1) +
          2 * ∑ h ∈ Icc 1 H, ‖∑ n ∈ S, e ((h : ℝ) * x n)‖ / (h : ℝ)) := by
  have hD0 : 0 ≤ 8 * (S.card : ℝ) / ((H : ℝ) + 1) +
      2 * ∑ h ∈ Icc 1 H, ‖∑ n ∈ S, e ((h : ℝ) * x n)‖ / (h : ℝ) := by
    apply add_nonneg (by positivity)
    apply mul_nonneg (by norm_num)
    exact Finset.sum_nonneg fun h _ => div_nonneg (norm_nonneg _) (by positivity)
  refine koksma_hlawka_1d_jump_count S (fun n => Int.fract (x n))
    (fun n _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) t ht_mono ht0 ht1 v hM hM0 hD0 ?_
  intro u hu0 hu1
  -- Apply `ErdosTuran.erdos_turan` to the subtype `S`
  have hET := DigitSums.ErdosTuran.erdos_turan (fun a : S => x a.1) 0 u hu0 hu1 H
  simp only [Fintype.card_coe] at hET
  have hcnt : (DigitSums.ErdosTuran.rcount (fun a : S => x a.1) 0 u : ℝ) =
      (TierCKoksmaHlawka.countLt1D S (fun n => Int.fract (x n)) u : ℝ) := by
    unfold DigitSums.ErdosTuran.rcount TierCKoksmaHlawka.countLt1D
    simp only [sub_zero]
    congr 1
    refine Finset.card_bij (fun (a : S) _ => a.1) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ⟨a.2, ha⟩
    · intro a₁ _ a₂ _ h; exact Subtype.ext h
    · intro b hb
      simp only [Finset.mem_filter] at hb
      exact ⟨⟨b, hb.1⟩, by simp [hb.2], rfl⟩
  have hsum_eq : ∀ h : ℕ, ∑ a : S, e ((h : ℝ) * x a.1) = ∑ n ∈ S, e ((h : ℝ) * x n) := by
    intro h
    exact Finset.sum_coe_sort S (fun n => e ((h : ℝ) * x n))
  unfold localDiscrep1D
  rw [← hcnt]
  simp_rw [← hsum_eq]
  exact hET

/-- **2D piecewise-constant torus equidistribution**:
combining `erdos_turan_2d_origin` with `TierCKoksmaHlawka.koksma_hlawka_2d_jump_count`,
for any finite set `S`, real coordinates `(x_n, y_n)`, `J₁ × J₂` product-grid step function
bounded by `M ≥ 0`, and cutoff `H ≥ 1`:
`‖∑_{n ∈ S} f({x_n}, {y_n}) - |S| ∬_{[0,1)^2} f‖ ≤ 4 J₁ J₂ M · discrepBound2D S x y H`. -/
theorem torus_2d_step_equi {ι : Type*} [DecidableEq ι] {J₁ J₂ : ℕ}
    (h1 : 1 ≤ J₁) (h2 : 1 ≤ J₂)
    (S : Finset ι) (x y : ι → ℝ)
    (t : Fin (J₁ + 1) → ℝ) (ht_mono : Monotone t) (ht0 : t 0 = 0) (ht1 : t (Fin.last J₁) = 1)
    (s : Fin (J₂ + 1) → ℝ) (hs_mono : Monotone s) (hs0 : s 0 = 0) (hs1 : s (Fin.last J₂) = 1)
    (v : Fin J₁ → Fin J₂ → ℂ) {M : ℝ}
    (hM : ∀ i j, ‖v i j‖ ≤ M) (hM0 : 0 ≤ M) (H : ℕ) (hH : 1 ≤ H) :
    ‖(∑ n ∈ S, stepEval2D t s v (Int.fract (x n)) (Int.fract (y n))) -
        (S.card : ℂ) * stepIntegral2D t s v‖ ≤
      4 * (J₁ : ℝ) * (J₂ : ℝ) * M * discrepBound2D S x y H :=
  koksma_hlawka_2d_jump_count h1 h2 S
    (fun n => Int.fract (x n)) (fun n => Int.fract (y n))
    (fun _n _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)
    (fun _n _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)
    t ht_mono ht0 ht1 s hs_mono hs0 hs1 v hM hM0 (discrepBound2D_nonneg S x y H)
    (fun u w hu0 hu1 hw0 hw1 => erdos_turan_2d_origin S x y H hH u w hu0 hu1 hw0 hw1)

/-- **2D linear-AP piecewise-constant torus equidistribution** (D11 `lem:torus_2d` & `lem:j0_equi`):
for a 2D linear progression `(t ξ₁ + β₁, t ξ₂ + β₂)` (`0 ≤ t < T`) with non-resonant frequencies
up to `H ≥ 1` and a `J₁ × J₂` product-grid step function bounded by `M ≥ 0`:
`‖∑_{t < T} f({t ξ₁ + β₁}, {t ξ₂ + β₂}) - T ∬_{[0,1)^2} f‖ ≤ 4 J₁ J₂ M · discrepBound2DAP T ξ₁ ξ₂ H`. -/
theorem torus_2d_AP_step_equi {J₁ J₂ : ℕ}
    (h1 : 1 ≤ J₁) (h2 : 1 ≤ J₂)
    (T : ℕ) (ξ₁ ξ₂ β₁ β₂ : ℝ)
    (t : Fin (J₁ + 1) → ℝ) (ht_mono : Monotone t) (ht0 : t 0 = 0) (ht1 : t (Fin.last J₁) = 1)
    (s : Fin (J₂ + 1) → ℝ) (hs_mono : Monotone s) (hs0 : s 0 = 0) (hs1 : s (Fin.last J₂) = 1)
    (v : Fin J₁ → Fin J₂ → ℂ) {M : ℝ}
    (hM : ∀ i j, ‖v i j‖ ≤ M) (hM0 : 0 ≤ M) (H : ℕ) (hH : 1 ≤ H)
    (hξ : ∀ h₁ ∈ Icc (-(H : ℤ)) H, ∀ h₂ ∈ Icc (-(H : ℤ)) H, ¬(h₁ = 0 ∧ h₂ = 0) →
      (h₁ : ℝ) * ξ₁ + (h₂ : ℝ) * ξ₂ - round ((h₁ : ℝ) * ξ₁ + (h₂ : ℝ) * ξ₂) ≠ 0) :
    ‖(∑ n ∈ range T, stepEval2D t s v (Int.fract ((n : ℝ) * ξ₁ + β₁))
        (Int.fract ((n : ℝ) * ξ₂ + β₂))) - (T : ℂ) * stepIntegral2D t s v‖ ≤
      4 * (J₁ : ℝ) * (J₂ : ℝ) * M * discrepBound2DAP T ξ₁ ξ₂ H := by
  have hmain := koksma_hlawka_2d_jump_count h1 h2 (range T)
    (fun n : ℕ => Int.fract ((n : ℝ) * ξ₁ + β₁))
    (fun n : ℕ => Int.fract ((n : ℝ) * ξ₂ + β₂))
    (fun n _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)
    (fun n _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)
    t ht_mono ht0 ht1 s hs_mono hs0 hs1 v hM hM0 (discrepBound2DAP_nonneg T ξ₁ ξ₂ H)
    (fun u w hu0 hu1 hw0 hw1 => by
      have hAP := erdos_turan_2d_AP T ξ₁ ξ₂ β₁ β₂ 0 0 u w hu0 hu1 hw0 hw1 H hH hξ
      have heq : localDiscrep2D (range T)
          (fun n : ℕ => Int.fract ((n : ℝ) * ξ₁ + β₁))
          (fun n : ℕ => Int.fract ((n : ℝ) * ξ₂ + β₂)) u w =
          (torusBoxCount (range T) (fun n : ℕ => (n : ℝ) * ξ₁ + β₁)
            (fun n : ℕ => (n : ℝ) * ξ₂ + β₂) 0 0 u w : ℝ) - (T : ℝ) * (u * w) := by
        unfold localDiscrep2D TierCKoksmaHlawka.countBox2D torusBoxCount
        simp only [sub_zero, Finset.card_range]
      rw [heq]
      exact hAP)
  simpa [Finset.card_range] using hmain

end DigitSums.TierCTorusEqui

#print axioms DigitSums.TierCTorusEqui.erdos_turan_2d
#print axioms DigitSums.TierCTorusEqui.koksma_szusz_2_holds
#print axioms DigitSums.TierCTorusEqui.erdos_turan_2d_origin
#print axioms DigitSums.TierCTorusEqui.norm_weylSum2D_AP_le
#print axioms DigitSums.TierCTorusEqui.erdos_turan_2d_AP
#print axioms DigitSums.TierCTorusEqui.torus_1d_step_equi
#print axioms DigitSums.TierCTorusEqui.torus_2d_step_equi
#print axioms DigitSums.TierCTorusEqui.torus_2d_AP_step_equi
