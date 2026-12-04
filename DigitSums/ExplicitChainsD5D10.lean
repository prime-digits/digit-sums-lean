/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L024 (Part 1: Paper D5 §7 and Paper D10 explicit-constant chains):
- Paper D5 §7 (`prime_plus_integer_every_n.tex`):
  `prop:B-opt`, `lem:Ap-opt`, `prop:Bp-opt`, `thm:runs-opt`.
- Paper D10 (`distribution.tex`):
  `pvw3-lem:params` (conditions P2–P10 for both `ρ = ⌊εL/15⌋` and `ρ = ⌊εL/12⌋`),
  `pvw3-lem:tv-step5` (Step 5 inequality, `2^{-7}` exponent deductions, `L^1/L^2` invariance).
-/
import Mathlib

open Real

namespace DigitSums.ExplicitChainsD5D10

/-! ## 0. Elementary Taylor bounds for `cos` and `log` -/

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hd : ∀ t ≥ 0, HasDerivAt f (f' t) t)
    (hnn : ∀ t ≥ 0, 0 ≤ f' t) (h0 : 0 ≤ f 0) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro t ht; exact (hd t ht).continuousAt.continuousWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      exact (hd t ht0).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      rw [(hd t ht0).deriv]; exact hnn t ht0
  exact le_trans h0 (hm (Set.mem_Ici.mpr (le_refl 0)) hx hx)

private lemma nonneg_of_hasDerivAt_nonneg_Ico {f f' : ℝ → ℝ}
    (hd : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hnn : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ f' t) (h0 : 0 ≤ f 0) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) : 0 ≤ f x := by
  have hm : MonotoneOn f (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · intro t ht; exact (hd t ht).continuousAt.continuousWithinAt
    · intro t ht
      have ht' : t ∈ Set.Ico (0 : ℝ) 1 := by
        rw [interior_Ico] at ht; exact ⟨le_of_lt ht.1, ht.2⟩
      exact (hd t ht').differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Ico (0 : ℝ) 1 := by
        rw [interior_Ico] at ht; exact ⟨le_of_lt ht.1, ht.2⟩
      rw [(hd t ht').deriv]; exact hnn t ht'
  exact le_trans h0 (hm ⟨le_refl 0, by norm_num⟩ ⟨hx0, hx1⟩ hx0)

private lemma sin_le_poly5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h1 : ∀ t ≥ 0, 0 ≤ t - Real.sin t := fun t ht => by linarith [Real.sin_le ht]
  have h2 : ∀ t ≥ 0, 0 ≤ t ^ 2 / 2 - (1 - Real.cos t) := fun t ht =>
    nonneg_of_hasDerivAt_nonneg
      (f := fun v => v ^ 2 / 2 - (1 - Real.cos v))
      (f' := fun v => v - Real.sin v)
      (fun u _ => by
        have h := ((hasDerivAt_pow 2 u).div_const 2).sub
          ((hasDerivAt_const u (1 : ℝ)).sub (Real.hasDerivAt_cos u))
        convert h using 1; ring)
      h1 (by simp) ht
  have h3 : ∀ t ≥ 0, 0 ≤ t ^ 3 / 6 - (t - Real.sin t) := fun t ht =>
    nonneg_of_hasDerivAt_nonneg
      (f := fun v => v ^ 3 / 6 - (v - Real.sin v))
      (f' := fun v => v ^ 2 / 2 - (1 - Real.cos v))
      (fun u _ => by
        have h := ((hasDerivAt_pow 3 u).div_const 6).sub
          ((hasDerivAt_id' u).sub (Real.hasDerivAt_sin u))
        convert h using 1; ring)
      h2 (by simp) ht
  have h4 : ∀ t ≥ 0, 0 ≤ t ^ 4 / 24 - (t ^ 2 / 2 - (1 - Real.cos t)) := fun t ht =>
    nonneg_of_hasDerivAt_nonneg
      (f := fun v => v ^ 4 / 24 - (v ^ 2 / 2 - (1 - Real.cos v)))
      (f' := fun v => v ^ 3 / 6 - (v - Real.sin v))
      (fun u _ => by
        have h := ((hasDerivAt_pow 4 u).div_const 24).sub
          (((hasDerivAt_pow 2 u).div_const 2).sub ((hasDerivAt_const u (1 : ℝ)).sub (Real.hasDerivAt_cos u)))
        convert h using 1; ring)
      h3 (by simp) ht
  have h5 : ∀ t ≥ 0, 0 ≤ t ^ 5 / 120 - (t ^ 3 / 6 - (t - Real.sin t)) := fun t ht =>
    nonneg_of_hasDerivAt_nonneg
      (f := fun v => v ^ 5 / 120 - (v ^ 3 / 6 - (v - Real.sin v)))
      (f' := fun v => v ^ 4 / 24 - (v ^ 2 / 2 - (1 - Real.cos v)))
      (fun u _ => by
        have h := ((hasDerivAt_pow 5 u).div_const 120).sub
          (((hasDerivAt_pow 3 u).div_const 6).sub ((hasDerivAt_id' u).sub (Real.hasDerivAt_sin u)))
        convert h using 1; ring)
      h4 (by simp) ht
  linarith [h5 x hx]

lemma cos_ge_poly6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun v => Real.cos v - (1 - v ^ 2 / 2 + v ^ 4 / 24 - v ^ 6 / 720))
    (f' := fun v => (v - v ^ 3 / 6 + v ^ 5 / 120) - Real.sin v)
    (fun u _ => by
      have h := (Real.hasDerivAt_cos u).sub
        ((((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
          ((hasDerivAt_pow 4 u).div_const 24)).sub ((hasDerivAt_pow 6 u).div_const 720))
      convert h using 1; ring)
    (fun u hu => by linarith [sin_le_poly5 hu])
    (by simp) hx
  linarith

lemma cos_le_poly8 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have hsin7 : ∀ t ≥ 0, 0 ≤ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) := fun t ht =>
    nonneg_of_hasDerivAt_nonneg
      (f := fun v => Real.sin v - (v - v ^ 3 / 6 + v ^ 5 / 120 - v ^ 7 / 5040))
      (f' := fun v => Real.cos v - (1 - v ^ 2 / 2 + v ^ 4 / 24 - v ^ 6 / 720))
      (fun u _ => by
        have h := (Real.hasDerivAt_sin u).sub
          ((((hasDerivAt_id' u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
            ((hasDerivAt_pow 5 u).div_const 120)).sub ((hasDerivAt_pow 7 u).div_const 5040))
        convert h using 1; ring)
      (fun u hu => by linarith [cos_ge_poly6 hu]) (by simp) ht
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun v => (1 - v ^ 2 / 2 + v ^ 4 / 24 - v ^ 6 / 720 + v ^ 8 / 40320) - Real.cos v)
    (f' := fun v => Real.sin v - (v - v ^ 3 / 6 + v ^ 5 / 120 - v ^ 7 / 5040))
    (fun u _ => by
      have h := (((((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
        ((hasDerivAt_pow 4 u).div_const 24)).sub ((hasDerivAt_pow 6 u).div_const 720)).add
        ((hasDerivAt_pow 8 u).div_const 40320)).sub (Real.hasDerivAt_cos u)
      convert h using 1; ring)
    hsin7 (by simp) hx
  linarith

private lemma hasDerivAt_log_ratio {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasDerivAt (fun v => Real.log ((1 + v) / (1 - v))) (2 / (1 - t ^ 2)) t := by
  have h1p : 1 + t ≠ 0 := by linarith
  have h1m : 1 - t ≠ 0 := by linarith
  have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith
  have hfrac : HasDerivAt (fun v : ℝ => (1 + v) / (1 - v))
      (((0 + 1) * (1 - t) - (1 + t) * (0 - 1)) / (1 - t) ^ 2) t :=
    ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).div
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)) h1m
  have hlog := hfrac.log (div_ne_zero h1p h1m)
  convert hlog using 1
  field_simp [h1p, h1m, h1t2]; ring

/-- Tight lower bound `2u + (2/3)u^3 + (2/5)u^5 ≤ log((1+u)/(1-u))` for `0 ≤ u < 1`. -/
lemma log_ratio_ge {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * u + 2 / 3 * u ^ 3 + 2 / 5 * u ^ 5 ≤ Real.log ((1 + u) / (1 - u)) := by
  have h := nonneg_of_hasDerivAt_nonneg_Ico
    (f := fun v => Real.log ((1 + v) / (1 - v)) - (2 * v + 2 / 3 * v ^ 3 + 2 / 5 * v ^ 5))
    (f' := fun v => 2 * v ^ 6 / (1 - v ^ 2))
    (fun t ht => by
      have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
      have hlog := hasDerivAt_log_ratio ht.1 ht.2
      have hpoly : HasDerivAt (fun v : ℝ => 2 * v + 2 / 3 * v ^ 3 + 2 / 5 * v ^ 5)
          (2 * 1 + 2 / 3 * (3 * t ^ 2) + 2 / 5 * (5 * t ^ 4)) t := by
        have h1 : HasDerivAt (fun v : ℝ => 2 * v) (2 * 1) t := (hasDerivAt_id t).const_mul 2
        have h2 : HasDerivAt (fun v : ℝ => 2 / 3 * v ^ 3) (2 / 3 * (3 * t ^ 2)) t := by
          convert (hasDerivAt_pow 3 t).const_mul (2 / 3) using 1
        have h3 : HasDerivAt (fun v : ℝ => 2 / 5 * v ^ 5) (2 / 5 * (5 * t ^ 4)) t := by
          convert (hasDerivAt_pow 5 t).const_mul (2 / 5) using 1
        exact (h1.add h2).add h3
      convert hlog.sub hpoly using 1
      field_simp [h1t2]; ring)
    (fun t ht => by
      have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      exact div_nonneg (by positivity) (le_of_lt hpos))
    (by simp) hu0 hu1
  linarith

/-- Tight upper bound `log((1+u)/(1-u)) ≤ 2u + (2/3)u^3 + (2/5)u^5 + (2/7)u^7 / (1 - u^2)` for `0 ≤ u < 1`. -/
lemma log_ratio_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) ≤ 2 * u + 2 / 3 * u ^ 3 + 2 / 5 * u ^ 5 + 2 * u ^ 7 / (7 * (1 - u ^ 2)) := by
  have h := nonneg_of_hasDerivAt_nonneg_Ico
    (f := fun v => (2 * v + 2 / 3 * v ^ 3 + 2 / 5 * v ^ 5 + 2 * v ^ 7 / (7 * (1 - v ^ 2))) -
      Real.log ((1 + v) / (1 - v)))
    (f' := fun v => 4 * v ^ 8 / (7 * (1 - v ^ 2) ^ 2))
    (fun t ht => by
      have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
      have hlog := hasDerivAt_log_ratio ht.1 ht.2
      have hpoly : HasDerivAt (fun v : ℝ => 2 * v + 2 / 3 * v ^ 3 + 2 / 5 * v ^ 5)
          (2 * 1 + 2 / 3 * (3 * t ^ 2) + 2 / 5 * (5 * t ^ 4)) t := by
        have h1 : HasDerivAt (fun v : ℝ => 2 * v) (2 * 1) t := (hasDerivAt_id t).const_mul 2
        have h2 : HasDerivAt (fun v : ℝ => 2 / 3 * v ^ 3) (2 / 3 * (3 * t ^ 2)) t := by
          convert (hasDerivAt_pow 3 t).const_mul (2 / 3) using 1
        have h3 : HasDerivAt (fun v : ℝ => 2 / 5 * v ^ 5) (2 / 5 * (5 * t ^ 4)) t := by
          convert (hasDerivAt_pow 5 t).const_mul (2 / 5) using 1
        exact (h1.add h2).add h3
      have hrem : HasDerivAt (fun v : ℝ => 2 * v ^ 7 / (7 * (1 - v ^ 2)))
          (((2 * (7 * t ^ 6)) * (7 * (1 - t ^ 2)) - (2 * t ^ 7) * (7 * (0 - 2 * t))) / (7 * (1 - t ^ 2)) ^ 2) t := by
        have hnum : HasDerivAt (fun v : ℝ => 2 * v ^ 7) (2 * (7 * t ^ 6)) t := by
          convert (hasDerivAt_pow 7 t).const_mul 2 using 1
        have hden : HasDerivAt (fun v : ℝ => 7 * (1 - v ^ 2)) (7 * (0 - 2 * t)) t := by
          convert ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).const_mul 7 using 1; ring
        exact hnum.div hden (mul_ne_zero (by norm_num) h1t2)
      convert (hpoly.add hrem).sub hlog using 1
      field_simp [h1t2]; ring)
    (fun t ht => by
      have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      exact div_nonneg (by positivity) (by positivity))
    (by simp) hu0 hu1
  linarith

/-! ## 1. Paper D5 §7 (`prime_plus_integer_every_n.tex`) -/

/-- **D5 `prop:B-opt` numerical chain:**
`(π²/18)(1 - π²/432) > 0.5357`, `0.5357/4 ≥ 0.1339`,
`0.1339 / ln 2 > 0.19317`, `3200 / 0.19317 < 16566 < 16600`. -/
theorem d5_prop_B_opt :
    (5357 : ℝ) / 10000 < (π ^ 2 / 18) * (1 - π ^ 2 / 432) ∧
    (1339 : ℝ) / 10000 ≤ (5357 / 10000) / 4 ∧
    (19317 : ℝ) / 100000 < (1339 / 10000) / Real.log 2 ∧
    (3200 : ℝ) / (19317 / 100000) < 16566 ∧
    (16566 : ℝ) < 16600 := by
  have hpi_lo : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hpi_hi : π < 3.1416 := Real.pi_lt_d4
  have hlog2_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, by norm_num, ?_, by norm_num, by norm_num⟩
  · have hpi2_lo : (9.86902 : ℝ) < π ^ 2 := by nlinarith
    have hpi2_hi : π ^ 2 < 9.86966 := by nlinarith
    nlinarith
  · rw [lt_div_iff₀ hlog2_pos]
    nlinarith

/-- **D5 `lem:Ap-opt` numerical chain (both parameter pairs `(0.005, 0.82, 0.8198)` and
`(0.04, 0.889, 0.8847)` and all window-decay inequalities).** -/
theorem d5_lem_Ap_opt :
    -- Pair 1: δ₀ = 0.005, c = 0.82, b = 0.8198
    4 * Real.arccos (82 / 100) + 6 * π * (5 / 1000) < π ∧
    -Real.cos (4 * Real.arccos (82 / 100) + 6 * π * (5 / 1000)) < 8198 / 10000 ∧
    (7 + (82 : ℝ) / 100) / 8 = 391 / 400 ∧
    -- Pair 2: δ₀ = 0.04, c = 0.889, b = 0.8847
    4 * Real.arccos (889 / 1000) + 6 * π * (4 / 100) < π ∧
    -Real.cos (4 * Real.arccos (889 / 1000) + 6 * π * (4 / 100)) < 8847 / 10000 ∧
    (7 + (889 : ℝ) / 1000) / 8 = 7889 / 8000 ∧
    -- Cosine window comparisons
    Real.cos (495 / 1000 * π / 3) < 8687 / 10000 ∧
    (8687 : ℝ) / 10000 < (391 / 400) ^ 6 ∧
    Real.cos (46 / 100 * π / 3) < 8863 / 10000 ∧
    (8863 : ℝ) / 10000 < (7889 / 8000) ^ 8 ∧
    Real.cos (495 / 1000 * π / 3) ^ 3 < 6555 / 10000 ∧
    (6555 : ℝ) / 10000 < 7 / 10 ∧
    Real.cos (46 / 100 * π / 3) ^ 3 < 6960 / 10000 ∧
    (6960 : ℝ) / 10000 < 3 / 4 := by
  have hpi_lo : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hpi_hi : π < 3.141593 := Real.pi_lt_d6
  -- Bound arccos(0.82) < 0.609395
  have harc1 : Real.arccos (82 / 100) < 609395 / 1000000 := by
    have hcos : Real.cos (609395 / 1000000) < 82 / 100 := by
      have h := cos_le_poly8 (by norm_num : (0 : ℝ) ≤ 609395 / 1000000)
      norm_num at h; linarith
    have h1 := Real.strictAntiOn_arccos
      ⟨by linarith [Real.neg_one_le_cos (609395 / 1000000)], Real.cos_le_one _⟩
      ⟨by norm_num, by norm_num⟩ hcos
    rwa [Real.arccos_cos (by norm_num) (by linarith)] at h1
  -- Bound arccos(0.889) < 0.47566
  have harc2 : Real.arccos (889 / 1000) < 47566 / 100000 := by
    have hcos : Real.cos (47566 / 100000) < 889 / 1000 := by
      have h := cos_le_poly8 (by norm_num : (0 : ℝ) ≤ 47566 / 100000)
      norm_num at h; linarith
    have h1 := Real.strictAntiOn_arccos
      ⟨by linarith [Real.neg_one_le_cos (47566 / 100000)], Real.cos_le_one _⟩
      ⟨by norm_num, by norm_num⟩ hcos
    rwa [Real.arccos_cos (by norm_num) (by linarith)] at h1
  -- Pair 1 angle and -cos bound
  have h1_lt : 4 * Real.arccos (82 / 100) + 6 * π * (5 / 1000) < π := by linarith
  have h1_cos : -Real.cos (4 * Real.arccos (82 / 100) + 6 * π * (5 / 1000)) < 8198 / 10000 := by
    set φ := π - (4 * Real.arccos (82 / 100) + 6 * π * (5 / 1000))
    have hφ_eq : -Real.cos (4 * Real.arccos (82 / 100) + 6 * π * (5 / 1000)) = Real.cos φ := by
      have : 4 * Real.arccos (82 / 100) + 6 * π * (5 / 1000) = π - φ := by dsimp [φ]; ring
      rw [this, Real.cos_pi_sub]; ring
    rw [hφ_eq]
    have hφ_gt : (60975 / 100000 : ℝ) < φ := by dsimp [φ]; linarith
    have hφ_le : φ ≤ π := by
      dsimp [φ]; linarith [Real.arccos_nonneg (82 / 100)]
    have hcos_anti : Real.cos φ < Real.cos (60975 / 100000) :=
      Real.strictAntiOn_cos ⟨by norm_num, by linarith⟩ ⟨by linarith, hφ_le⟩ hφ_gt
    have hcos_ub := cos_le_poly8 (by norm_num : (0 : ℝ) ≤ 60975 / 100000)
    norm_num at hcos_ub; linarith
  -- Pair 2 angle and -cos bound
  have h2_lt : 4 * Real.arccos (889 / 1000) + 6 * π * (4 / 100) < π := by linarith
  have h2_cos : -Real.cos (4 * Real.arccos (889 / 1000) + 6 * π * (4 / 100)) < 8847 / 10000 := by
    set φ := π - (4 * Real.arccos (889 / 1000) + 6 * π * (4 / 100))
    have hφ_eq : -Real.cos (4 * Real.arccos (889 / 1000) + 6 * π * (4 / 100)) = Real.cos φ := by
      have : 4 * Real.arccos (889 / 1000) + 6 * π * (4 / 100) = π - φ := by dsimp [φ]; ring
      rw [this, Real.cos_pi_sub]; ring
    rw [hφ_eq]
    have hφ_gt : (48496 / 100000 : ℝ) < φ := by dsimp [φ]; linarith
    have hφ_le : φ ≤ π := by
      dsimp [φ]; linarith [Real.arccos_nonneg (889 / 1000)]
    have hcos_anti : Real.cos φ < Real.cos (48496 / 100000) :=
      Real.strictAntiOn_cos ⟨by norm_num, by linarith⟩ ⟨by linarith, hφ_le⟩ hφ_gt
    have hcos_ub := cos_le_poly8 (by norm_num : (0 : ℝ) ≤ 48496 / 100000)
    norm_num at hcos_ub; linarith
  -- Cosine window comparisons (tight bounds to also imply the cubed inequalities)
  have hc495_t : Real.cos (495 / 1000 * π / 3) < 86865 / 100000 := by
    have hlt : (51836 / 100000 : ℝ) < 495 / 1000 * π / 3 := by linarith
    have hle : 495 / 1000 * π / 3 ≤ π := by linarith
    have hanti := Real.strictAntiOn_cos ⟨by norm_num, by linarith⟩ ⟨by linarith, hle⟩ hlt
    have hub := cos_le_poly8 (by norm_num : (0 : ℝ) ≤ 51836 / 100000)
    norm_num at hub; linarith
  have hc46_t : Real.cos (46 / 100 * π / 3) < 886205 / 1000000 := by
    have hlt : (4817107 / 10000000 : ℝ) < 46 / 100 * π / 3 := by linarith
    have hle : 46 / 100 * π / 3 ≤ π := by linarith
    have hanti := Real.strictAntiOn_cos ⟨by norm_num, by linarith⟩ ⟨by linarith, hle⟩ hlt
    have hub := cos_le_poly8 (by norm_num : (0 : ℝ) ≤ 4817107 / 10000000)
    norm_num at hub; linarith
  have hc495_nn : 0 ≤ Real.cos (495 / 1000 * π / 3) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hc46_nn : 0 ≤ Real.cos (46 / 100 * π / 3) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  refine ⟨h1_lt, h1_cos, by norm_num, h2_lt, h2_cos, by norm_num, by linarith, by norm_num,
    by linarith, by norm_num, ?_, by norm_num, ?_, by norm_num⟩
  · calc Real.cos (495 / 1000 * π / 3) ^ 3
        < (86865 / 100000 : ℝ) ^ 3 := pow_lt_pow_left₀ hc495_t hc495_nn (by norm_num)
      _ < 6555 / 10000 := by norm_num
  · calc Real.cos (46 / 100 * π / 3) ^ 3
        < (886205 / 1000000 : ℝ) ^ 3 := pow_lt_pow_left₀ hc46_t hc46_nn (by norm_num)
      _ < 6960 / 10000 := by norm_num

/-- **D5 `prop:Bp-opt` numerical chain:** `800 / log₂(1 / ϱ) < C'` for all four pairs
`(391/400, 24400)`, `(7889/8000, 39700)`, `(7/10, 1560)`, `(3/4, 1930)`. -/
theorem d5_prop_Bp_opt :
    800 / (Real.log (1 / (391 / 400 : ℝ)) / Real.log 2) < 24400 ∧
    800 / (Real.log (1 / (7889 / 8000 : ℝ)) / Real.log 2) < 39700 ∧
    800 / (Real.log (1 / (7 / 10 : ℝ)) / Real.log 2) < 1560 ∧
    800 / (Real.log (1 / (3 / 4 : ℝ)) / Real.log 2) < 1930 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hstep : ∀ (ϱ C u : ℝ), 0 ≤ u → u < 1 → 1 / ϱ = (1 + u) / (1 - u) →
      800 * 0.6931471808 < C * (2 * u + 2 / 3 * u ^ 3 + 2 / 5 * u ^ 5) →
      0 < C → 800 / (Real.log (1 / ϱ) / Real.log 2) < C := by
    intro ϱ C u hu0 hu1 heq hineq hC
    have hlog_ge : 2 * u + 2 / 3 * u ^ 3 + 2 / 5 * u ^ 5 ≤ Real.log (1 / ϱ) := by
      rw [heq]; exact log_ratio_ge hu0 hu1
    have hlog_pos : 0 < Real.log (1 / ϱ) := by
      have : 0 < 2 * u + 2 / 3 * u ^ 3 + 2 / 5 * u ^ 5 := by nlinarith
      linarith
    rw [div_lt_iff₀ (div_pos hlog_pos hlog2_pos), ← mul_div_assoc, lt_div_iff₀ hlog2_pos]
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hstep (391 / 400) 24400 (9 / 791) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact hstep (7889 / 8000) 39700 (111 / 15889) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact hstep (7 / 10) 1560 (3 / 17) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact hstep (3 / 4) 1930 (1 / 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **D5 `thm:runs-opt` numerical chain:** all six exponent bounds plus the `r_ϱ` ratios
and the `R ≥ 1060` threshold `3(R + 4) ≥ 3192 > 1056 / 0.3948`. -/
theorem d5_thm_runs_opt :
    (511 : ℝ) / 100 < 4 * 175 ^ 2 * Real.log 2 / 16600 ∧
    (808 : ℝ) / 100 < 4 * 220 ^ 2 * Real.log 2 / 16600 ∧
    (454 : ℝ) / 100 < 160000 * Real.log 2 / 24400 ∧
    (454 : ℝ) / 100 < 10500 * Real.log 2 / 1560 ∧
    (710 : ℝ) / 100 < 250000 * Real.log 2 / 24400 ∧
    (665 : ℝ) / 100 < 15000 * Real.log 2 / 1560 ∧
    (618 : ℝ) / 100 < Real.log (Real.cos (495 / 1000 * π / 3)) / Real.log (391 / 400) ∧
    (3948 : ℝ) / 10000 < Real.log (Real.cos (495 / 1000 * π / 3)) / Real.log (7 / 10) ∧
    ∀ R : ℕ, 1060 ≤ R → (1056 : ℝ) / (3948 / 10000) < 3 * ((R : ℝ) + 4) := by
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hpi_lo : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hpi_hi : π < 3.141593 := Real.pi_lt_d6
  have hc495_pos : 0 < Real.cos (495 / 1000 * π / 3) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hc495_tight : Real.cos (495 / 1000 * π / 3) < 86864 / 100000 := by
    have hlt : (518362 / 1000000 : ℝ) < 495 / 1000 * π / 3 := by linarith
    have hle : 495 / 1000 * π / 3 ≤ π := by linarith
    have hanti := Real.strictAntiOn_cos ⟨by norm_num, by linarith⟩ ⟨by linarith, hle⟩ hlt
    have hub := cos_le_poly8 (by norm_num : (0 : ℝ) ≤ 518362 / 1000000)
    norm_num at hub; linarith
  have hlog_cos : Real.log (Real.cos (495 / 1000 * π / 3)) < -14082 / 100000 := by
    have h1 : Real.log (Real.cos (495 / 1000 * π / 3)) < Real.log (86864 / 100000) :=
      Real.log_lt_log hc495_pos hc495_tight
    have h2 : Real.log (100000 / 86864 : ℝ) ≥ 14082 / 100000 := by
      have h := log_ratio_ge (u := 13136 / 186864) (by norm_num) (by norm_num)
      have heq : (1 + (13136 : ℝ) / 186864) / (1 - 13136 / 186864) = 100000 / 86864 := by norm_num
      rw [heq] at h; norm_num at h; linarith
    have hinv : Real.log (86864 / 100000 : ℝ) = -Real.log (100000 / 86864 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    linarith
  have hlog391_ub : Real.log (400 / 391 : ℝ) < 2276 / 100000 := by
    have h := log_ratio_le (u := 9 / 791) (by norm_num) (by norm_num)
    have heq : (1 + (9 : ℝ) / 791) / (1 - 9 / 791) = 400 / 391 := by norm_num
    rw [heq] at h; norm_num at h; linarith
  have hlog710_ub : Real.log (10 / 7 : ℝ) < 35668 / 100000 := by
    have h := log_ratio_le (u := 3 / 17) (by norm_num) (by norm_num)
    have heq : (1 + (3 : ℝ) / 17) / (1 - 3 / 17) = 10 / 7 := by norm_num
    rw [heq] at h; norm_num at h; linarith
  have hlog391_neg : Real.log (391 / 400 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hlog710_neg : Real.log (7 / 10 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hlog391_inv : Real.log (391 / 400 : ℝ) = -Real.log (400 / 391 : ℝ) := by
    rw [← Real.log_inv]; norm_num
  have hlog710_inv : Real.log (7 / 10 : ℝ) = -Real.log (10 / 7 : ℝ) := by
    rw [← Real.log_inv]; norm_num
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [lt_div_iff_of_neg hlog391_neg, hlog391_inv]; nlinarith
  · rw [lt_div_iff_of_neg hlog710_neg, hlog710_inv]; nlinarith
  · intro R hR
    have hRr : (1060 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    linarith

/-! ## 2. Paper D10 (`distribution.tex`: `pvw3-lem:params` and `pvw3-lem:tv-step5`) -/

/-- **D10 `pvw3-lem:params`:** for `θ ∈ (0, 1/10)`, `ε = 1/10 - θ`, `L ≥ ⌈1500/ε⌉`,
`0 ≤ κ < θ(L+1)`, `⌈L/3⌉ - 1 ≤ μ ≤ ν`, `L ≤ μ + ν ≤ L + 2`, both `ρ₁ = ⌊εL/15⌋` and
`ρ₂ = ⌊εL/12⌋` satisfy all parameter inequalities (P2)–(P10). -/
theorem d10_pvw3_lem_params {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 10)
    {L κ μ ν : ℕ} (hL : 1500 / (1 / 10 - θ) ≤ (L : ℝ))
    (hκ : (κ : ℝ) < θ * ((L : ℝ) + 1))
    (hμ_lo : (L : ℝ) / 3 - 1 ≤ (μ : ℝ)) (hμν : μ ≤ ν)
    (hsum_lo : L ≤ μ + ν) (_hsum_hi : μ + ν ≤ L + 2) :
    let ε := 1 / 10 - θ
    let ρ₁ := Nat.floor (ε * (L : ℝ) / 15)
    let ρ₂ := Nat.floor (ε * (L : ℝ) / 12)
    -- For ρ₁ = ⌊εL/15⌋:
    (100 ≤ ρ₁ ∧
     2 * ρ₁ ≤ μ ∧
     κ + ρ₁ ≤ μ ∧
     2 * κ + 2 * ρ₁ ≤ ν ∧
     (5 * (κ : ℝ) + 10 * (ρ₁ : ℝ) + 9) - (ν : ℝ) ≤ -4 * ε * (L : ℝ)) ∧
    -- For ρ₂ = ⌊εL/12⌋:
    (125 ≤ ρ₂ ∧
     2 * ρ₂ ≤ μ ∧
     κ + ρ₂ ≤ μ ∧
     2 * κ + 2 * ρ₂ ≤ ν ∧
     (5 * (κ : ℝ) + 8 * (ρ₂ : ℝ) + Real.log ((ρ₂ : ℝ) + 1) / Real.log 2 + 9) - (ν : ℝ) ≤
       -4 * ε * (L : ℝ)) := by
  intro ε ρ₁ ρ₂
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hε_lt : ε < 1 / 10 := by dsimp [ε]; linarith
  have hu : 1500 ≤ ε * (L : ℝ) := by
    have := (div_le_iff₀ hε_pos).mp hL; linarith
  have hL_ge : (15000 : ℝ) < (L : ℝ) := by nlinarith
  have hν_ge : (L : ℝ) / 2 ≤ (ν : ℝ) := by
    have h1 : (L : ℝ) ≤ (μ : ℝ) + (ν : ℝ) := by exact_mod_cast hsum_lo
    have h2 : (μ : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hμν
    linarith
  have hρ₁_le : (ρ₁ : ℝ) ≤ ε * (L : ℝ) / 15 := Nat.floor_le (by positivity)
  have hρ₁_ge : 100 ≤ ρ₁ := Nat.le_floor (by linarith)
  have hρ₂_le : (ρ₂ : ℝ) ≤ ε * (L : ℝ) / 12 := Nat.floor_le (by positivity)
  have hρ₂_ge : 125 ≤ ρ₂ := Nat.le_floor (by linarith)
  have h5κ : 5 * (κ : ℝ) - (ν : ℝ) ≤ -5 * ε * (L : ℝ) + 1 / 2 := by
    have h1 : 5 * θ * ((L : ℝ) + 1) = (1 / 2 - 5 * ε) * ((L : ℝ) + 1) := by dsimp [ε]; ring
    linarith
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ρ₂ : Real.log ((ρ₂ : ℝ) + 1) / Real.log 2 ≤ (1 / 3 : ℝ) * (ε * (L : ℝ)) - 9.5 := by
    have h126 : Real.log 126 < 5 := by
      have hexp5 : (126 : ℝ) < Real.exp 5 := by
        have he := Real.exp_one_gt_d9
        have h1 : (2.7182818283 : ℝ) ^ 5 < Real.exp 5 := by
          rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) * (1 : ℝ) by norm_num, Real.exp_natCast_mul]
          exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
        norm_num at h1; linarith
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp5
    have hconc : Real.log ((ρ₂ : ℝ) + 1) ≤ Real.log 126 + (((ρ₂ : ℝ) + 1) - 126) / 126 := by
      have hpos : 0 < ((ρ₂ : ℝ) + 1) / 126 := by positivity
      have hle := Real.log_le_sub_one_of_pos hpos
      rw [Real.log_div (by positivity) (by norm_num)] at hle
      linarith
    rw [div_le_iff₀ hlog2_pos]
    nlinarith
  refine ⟨⟨hρ₁_ge, ?_, ?_, ?_, ?_⟩, ⟨hρ₂_ge, ?_, ?_, ?_, ?_⟩⟩
  · have : ((2 * ρ₁ : ℕ) : ℝ) ≤ (μ : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  · have : ((κ + ρ₁ : ℕ) : ℝ) ≤ (μ : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  · have : ((2 * κ + 2 * ρ₁ : ℕ) : ℝ) ≤ (ν : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  · linarith
  · have : ((2 * ρ₂ : ℕ) : ℝ) ≤ (μ : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  · have : ((κ + ρ₂ : ℕ) : ℝ) ≤ (μ : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  · have : ((2 * κ + 2 * ρ₂ : ℕ) : ℝ) ≤ (ν : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  · linarith

/-- **D10 `pvw3-lem:tv-step5` numerical chain:**
1. `1 + (2ρ + 1) ln 2 ≤ 2(ρ + 1)` for `ρ ≥ 1`, giving the Step 5 inequality
   `4 Q₀² (1 + (2ρ+1) ln 2) ≤ (N/q) (ρ+1) 2^(5κ + 8ρ + 9 - ν)`.
2. For `ρ = ⌊εL/12⌋` with `εL ≥ 1500`: `⌊ρ/6⌋ ≥ 2^(-7) εL` and
   `2^(-ρ/8) ≤ 2^(1/8) · 2^(-2^(-7) εL)`.
3. `L^1 / L^2` invariance identity `2√2 M Q₀ √(Q₀ N*) = (M N / q) 2√2 √(q Q₀² / N)`. -/
theorem d10_pvw3_lem_tv_step5 :
    (∀ ρ : ℕ, 1 ≤ ρ → 1 + (2 * (ρ : ℝ) + 1) * Real.log 2 ≤ 2 * ((ρ : ℝ) + 1)) ∧
    (∀ (u : ℝ), 1500 ≤ u →
      let ρ := Nat.floor (u / 12)
      (1 / 128 : ℝ) * u ≤ ((ρ / 6 : ℕ) : ℝ) ∧
      (2 : ℝ) ^ (-(ρ : ℝ) / 8) ≤ (2 : ℝ) ^ ((1 : ℝ) / 8) * (2 : ℝ) ^ (-(1 / 128 : ℝ) * u)) ∧
    (∀ (M Q₀ N q : ℝ), 0 < M → 0 < Q₀ → 0 < N → 0 < q →
      2 * Real.sqrt 2 * M * Q₀ * Real.sqrt (Q₀ * (N / (q * Q₀))) =
        (M * N / q) * (2 * Real.sqrt 2) * Real.sqrt (q * Q₀ ^ 2 / N)) := by
  have hlog2_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  refine ⟨?_, ?_, ?_⟩
  · intro ρ hρ
    have hρr : (1 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
    nlinarith
  · intro u hu ρ
    have hρ_gt : u / 12 - 1 < (ρ : ℝ) := Nat.sub_one_lt_floor (u / 12)
    have hdiv : ((ρ / 6 : ℕ) : ℝ) > ((ρ : ℝ) - 6) / 6 := by
      have hnat : ρ < 6 * (ρ / 6) + 6 := by omega
      have hr : (ρ : ℝ) < 6 * ((ρ / 6 : ℕ) : ℝ) + 6 := by exact_mod_cast hnat
      linarith
    constructor
    · linarith
    · rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      linarith
  · intro M Q₀ N q hM hQ hN hq
    have h1 : Q₀ * (N / (q * Q₀)) = N / q := by field_simp [ne_of_gt hQ, ne_of_gt hq]
    rw [h1]
    have h2 : Real.sqrt (q * Q₀ ^ 2 / N) = Q₀ / Real.sqrt (N / q) := by
      have hsq : q * Q₀ ^ 2 / N = Q₀ ^ 2 / (N / q) := by field_simp [ne_of_gt hN, ne_of_gt hq]
      rw [hsq, Real.sqrt_div (sq_nonneg Q₀), Real.sqrt_sq (le_of_lt hQ)]
    rw [h2]
    have hrt : Real.sqrt (N / q) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (div_pos hN hq))
    have hsq_rt : Real.sqrt (N / q) ^ 2 = N / q := Real.sq_sqrt (le_of_lt (div_pos hN hq))
    field_simp [hrt]
    rw [hsq_rt]; field_simp [ne_of_gt hq]

#print axioms d5_prop_B_opt
#print axioms d5_lem_Ap_opt
#print axioms d5_prop_Bp_opt
#print axioms d5_thm_runs_opt
#print axioms d10_pvw3_lem_params
#print axioms d10_pvw3_lem_tv_step5

end DigitSums.ExplicitChainsD5D10
