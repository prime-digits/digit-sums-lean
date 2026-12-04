import Mathlib
import DigitSums.D2Gem3aCore
import DigitSums.D2Gem3aTools
import DigitSums.D2Gem3aAnorm

/-!
# Paper D2, Section `sec:gem3a-level` — Layer Count Bound (L014 Follow-Up)

Formalizes **Lemma `lem:gem3a2-layer`** (`layer_count_bound`) of
`two_summands_elementary.tex` §`sec:gem3a-level`:
For `D = 2^m`, `M₁ ≥ 1` with `D * M₁ ≥ 2^L`, and `λ, τ ≥ 4` with `λ > τ + 4`:
```
(1 / (D * M₁)) * ∑_{D ≤ d < 2 D} #{0 ≤ r < M₁ : ‖(r d + a d) / 2^λ‖ ≤ 2^{-τ}}
  ≤ 5 / 2^τ + 5 τ / 2^λ + 5 / D + 10 λ / M₁ + 10 λ 2^λ / 2^L.
```
Proved via the Fejér kernel `F_J(t) = J⁻¹ ‖∑_{k < J} e(k t)‖² = ∑_{|h| < J} (1 - |h|/J) e(h t)`
with `J = 2^{τ - 1}`.

All theorems are proved unconditionally with standard Mathlib axioms only.
-/

namespace DigitSums.D2Gem3aLayer

open scoped BigOperators
open Complex Real Finset DigitSums.D2Gem3aCore DigitSums.D2Gem3aTools DigitSums.D2Gem3aAnorm

/-- Fejér kernel `F_J(t) = J⁻¹ ‖∑_{k < J} e(k t)‖²`. -/
noncomputable def fejer (J : ℕ) (t : ℝ) : ℝ :=
  ((J : ℝ))⁻¹ * ‖∑ k ∈ Finset.range J, ee ((k : ℝ) * t)‖ ^ 2

lemma fejer_nonneg (J : ℕ) (t : ℝ) : 0 ≤ fejer J t := by
  unfold fejer; positivity

private lemma ee_int_real (k : ℤ) : ee (k : ℝ) = 1 := by
  unfold ee
  have h : 2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

/-- Fourier expansion of the Fejér kernel:
`(fejer J t : ℂ) = ∑_{|h| < J} (1 - |h|/J) e(h t)`. -/
lemma fejer_eq_sum_ee {J : ℕ} (hJ : 1 ≤ J) (t : ℝ) :
    (fejer J t : ℂ) =
      ∑ h ∈ Finset.Ioo (-(J : ℤ)) (J : ℤ),
        (((1 : ℝ) - ((|h| : ℤ) : ℝ) / (J : ℝ) : ℝ) : ℂ) * ee ((h : ℝ) * t) := by
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ
  have hJne : (J : ℂ) ≠ 0 := by exact_mod_cast hJpos.ne'
  have hnorm_sq : ((‖∑ k ∈ Finset.range J, ee ((k : ℝ) * t)‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ Finset.range J, ∑ l ∈ Finset.range J, ee ((((k : ℤ) - (l : ℤ) : ℤ) : ℝ) * t) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    have hconj : starRingEnd ℂ (∑ l ∈ Finset.range J, ee ((l : ℝ) * t)) =
        ∑ l ∈ Finset.range J, ee (-((l : ℝ) * t)) := by
      rw [map_sum]
      apply Finset.sum_congr rfl; intro l _
      unfold ee; rw [← Complex.exp_conj]; congr 1
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    rw [hconj, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro l _
    rw [← ee_add]
    congr 1; push_cast; ring
  have hfiber :
      (∑ k ∈ Finset.range J, ∑ l ∈ Finset.range J, ee ((((k : ℤ) - (l : ℤ) : ℤ) : ℝ) * t)) =
      ∑ h ∈ Finset.Ioo (-(J : ℤ)) (J : ℤ),
        (((J : ℝ) - ((|h| : ℤ) : ℝ) : ℝ) : ℂ) * ee ((h : ℝ) * t) := by
    rw [← Finset.sum_product']
    have hmap : ∀ p ∈ Finset.range J ×ˢ Finset.range J,
        ((p.1 : ℤ) - (p.2 : ℤ)) ∈ Finset.Ioo (-(J : ℤ)) (J : ℤ) := by
      intro p hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      rw [Finset.mem_Ioo]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    apply Finset.sum_congr rfl; intro h hh
    have hhI := Finset.mem_Ioo.mp hh
    have hconst : ∀ p ∈ (Finset.range J ×ˢ Finset.range J).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h),
        ee ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * t) = ee ((h : ℝ) * t) := by
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : ((Finset.range J ×ˢ Finset.range J).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)).card =
        J - h.natAbs := by
      by_cases h0 : 0 ≤ h
      · set d : ℕ := h.natAbs
        have hd_eq : h = (d : ℤ) := by omega
        have hd_lt : d < J := by omega
        have hbij : ((Finset.range J ×ˢ Finset.range J).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)).card =
            (Finset.range (J - d)).card := by
          refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
          · intro p hp
            rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
            rw [Finset.mem_range]; omega
          · intro p₁ hp₁ p₂ hp₂ heq
            rw [Finset.mem_filter] at hp₁ hp₂
            ext; · omega
            · exact heq
          · intro l hl
            rw [Finset.mem_range] at hl
            refine ⟨(l + d, l), ?_, rfl⟩
            rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
            exact ⟨⟨by omega, by omega⟩, by omega⟩
        rw [hbij, Finset.card_range]
      · set d : ℕ := h.natAbs
        have hd_eq : h = -(d : ℤ) := by omega
        have hd_lt : d < J := by omega
        have hbij : ((Finset.range J ×ˢ Finset.range J).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)).card =
            (Finset.range (J - d)).card := by
          refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
          · intro p hp
            rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
            rw [Finset.mem_range]; omega
          · intro p₁ hp₁ p₂ hp₂ heq
            rw [Finset.mem_filter] at hp₁ hp₂
            ext; · exact heq
            · omega
          · intro k hk
            rw [Finset.mem_range] at hk
            refine ⟨(k, k + d), ?_, rfl⟩
            rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
            exact ⟨⟨by omega, by omega⟩, by omega⟩
        rw [hbij, Finset.card_range]
    rw [hcard]
    have hle : h.natAbs ≤ J := by omega
    rw [Nat.cast_sub hle]
    have hna : ((h.natAbs : ℕ) : ℂ) = (((|h| : ℤ) : ℝ) : ℂ) := by
      have h1 : (h.natAbs : ℤ) = |h| := Int.natCast_natAbs h
      rw [Complex.ofReal_intCast, ← h1]; simp
    rw [hna]; push_cast; rfl
  unfold fejer
  rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, hnorm_sq, hfiber, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro h _
  rw [← mul_assoc]
  congr 1
  push_cast; field_simp [hJne]

/-- Exact modulus of geometric sum `∑_{k < N} e(k t)` in terms of `u = distInt t`:
when `0 < u`, `‖∑_{k < N} e(k t)‖ = |sin(π N u)| / sin(π u)`. -/
lemma norm_geom_sum_ee_eq_sin_div_sin (N : ℕ) {t : ℝ} (hu : 0 < distInt t) :
    ‖∑ k ∈ Finset.range N, ee ((k : ℝ) * t)‖ =
      |Real.sin (Real.pi * (N : ℝ) * distInt t)| / Real.sin (Real.pi * distInt t) := by
  set m : ℤ := round t
  set δ : ℝ := t - (m : ℝ)
  have hδ_abs : |δ| = distInt t := rfl
  have hδ_le : |δ| ≤ 1 / 2 := by rw [hδ_abs]; exact distInt_le_half t
  have hδ_ne : δ ≠ 0 := by intro h0; rw [h0, abs_zero] at hδ_abs; linarith
  have hsin_pos : 0 < Real.sin (Real.pi * distInt t) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · have : distInt t ≤ 1 / 2 := distInt_le_half t
      nlinarith [Real.pi_pos]
  have hshift : ∀ k : ℕ, ee ((k : ℝ) * t) = ee ((k : ℝ) * δ) := by
    intro k
    have : (k : ℝ) * t = (k : ℝ) * δ + (((k : ℤ) * m : ℤ) : ℝ) := by
      simp only [δ]; push_cast; ring
    rw [this, ee_add, ee_int_real, mul_one]
  simp_rw [hshift]
  have hpow : ∀ k : ℕ, ee ((k : ℝ) * δ) = (ee δ) ^ k := by
    intro k; unfold ee; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  simp_rw [hpow]
  have hnorm_sub : ∀ x : ℝ, ‖ee x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
    intro x
    have hfac : ee x - 1 = Complex.exp (Real.pi * Complex.I * (x : ℂ)) *
        (2 * Complex.I * (Real.sin (Real.pi * x) : ℂ)) := by
      unfold ee
      have h1 : Real.pi * Complex.I * (x : ℂ) = ((Real.pi * x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have h2 : 2 * Real.pi * Complex.I * (x : ℂ) =
          Real.pi * Complex.I * (x : ℂ) + Real.pi * Complex.I * (x : ℂ) := by ring
      have h3 : (1 : ℂ) = Complex.exp (Real.pi * Complex.I * (x : ℂ)) *
          Complex.exp (-(Real.pi * Complex.I * (x : ℂ))) := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      conv_lhs => rw [h2, Complex.exp_add, h3]
      rw [← mul_sub, h1, Complex.exp_mul_I,
        show -(((Real.pi * x : ℝ) : ℂ) * Complex.I) = ((-(Real.pi * x) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_mul_I]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hfac, norm_mul, norm_mul, norm_mul]
    have hunit : ‖Complex.exp (Real.pi * Complex.I * (x : ℂ))‖ = 1 := by
      rw [show Real.pi * Complex.I * (x : ℂ) = ((Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hunit, one_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  have hsin_den : |Real.sin (Real.pi * δ)| = Real.sin (Real.pi * distInt t) := by
    rcases le_or_gt 0 δ with hpos | hneg
    · have h1 : distInt t = δ := by rw [← hδ_abs, abs_of_nonneg hpos]
      rw [h1, abs_of_pos (h1 ▸ hsin_pos)]
    · have h1 : distInt t = -δ := by rw [← hδ_abs, abs_of_neg hneg]
      have h2 : Real.sin (Real.pi * distInt t) = -Real.sin (Real.pi * δ) := by
        rw [h1, show Real.pi * -δ = -(Real.pi * δ) by ring, Real.sin_neg]
      rw [h2, abs_of_neg (by linarith)]
  have hne1 : ee δ ≠ 1 := by
    intro h1
    have h0 : ‖ee δ - 1‖ = 0 := by rw [h1, sub_self, norm_zero]
    rw [hnorm_sub δ, hsin_den] at h0
    linarith
  rw [geom_sum_eq hne1, norm_div]
  have hpowN : ee δ ^ N = ee ((N : ℝ) * δ) := by
    unfold ee; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  rw [hpowN, hnorm_sub ((N : ℝ) * δ), hnorm_sub δ]
  have hsin_num : |Real.sin (Real.pi * ((N : ℝ) * δ))| = |Real.sin (Real.pi * (N : ℝ) * distInt t)| := by
    rw [← hδ_abs, ← mul_assoc]
    rcases le_or_gt 0 δ with hpos | hneg
    · rw [abs_of_nonneg hpos]
    · rw [abs_of_neg hneg, show Real.pi * (N : ℝ) * -δ = -(Real.pi * (N : ℝ) * δ) by ring,
        Real.sin_neg, abs_neg]
  rw [hsin_num, hsin_den]
  field_simp [hsin_pos.ne']

/-- Upper bound for geometric sum in terms of `distInt t`:
`‖∑_{k < M₁} e(k t)‖ ≤ min M₁ (distInt t)⁻¹` when `0 < distInt t`. -/
lemma norm_geom_sum_ee_le_inv_distInt (M₁ : ℕ) {t : ℝ} (hu : 0 < distInt t) :
    ‖∑ k ∈ Finset.range M₁, ee ((k : ℝ) * t)‖ ≤ (distInt t)⁻¹ := by
  rw [norm_geom_sum_ee_eq_sin_div_sin M₁ hu]
  have hle_half : distInt t ≤ 1 / 2 := distInt_le_half t
  have hsin_ge : 2 * distInt t ≤ Real.sin (Real.pi * distInt t) := by
    have hj := sin_pi_ge_two_min hu.le (by linarith)
    rwa [min_eq_left (by linarith)] at hj
  have hsin_pos : 0 < Real.sin (Real.pi * distInt t) := by linarith
  calc |Real.sin (Real.pi * (M₁ : ℝ) * distInt t)| / Real.sin (Real.pi * distInt t)
      ≤ 1 / Real.sin (Real.pi * distInt t) :=
        div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hsin_pos.le
    _ ≤ 1 / (2 * distInt t) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hsin_ge
    _ ≤ (distInt t)⁻¹ := by
        rw [one_div]; exact inv_anti₀ hu (by linarith)

set_option maxHeartbeats 400000 in
/-- Lower bound for the Fejér kernel on `‖t‖ ≤ 1 / (2 J)`: `fejer J t ≥ 4 J / π²`. -/
lemma fejer_ge_of_distInt_le {J : ℕ} (hJ : 1 ≤ J) {t : ℝ}
    (ht : distInt t ≤ 1 / (2 * (J : ℝ))) :
    4 * (J : ℝ) / Real.pi ^ 2 ≤ fejer J t := by
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ
  have hpi2 : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  set u : ℝ := distInt t
  by_cases hu0 : u = 0
  · set m : ℤ := round t
    have ht_eq : t = (m : ℝ) := by
      have h : |t - (m : ℝ)| = 0 := hu0
      linarith [abs_eq_zero.mp h]
    have hsum : ∑ k ∈ Finset.range J, ee ((k : ℝ) * t) = (J : ℂ) := by
      have hterm : ∀ k ∈ Finset.range J, ee ((k : ℝ) * t) = 1 := by
        intro k _
        rw [ht_eq, show (k : ℝ) * (m : ℝ) = (((k : ℤ) * m : ℤ) : ℝ) by push_cast; ring, ee_int_real]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    unfold fejer
    rw [hsum, Complex.norm_natCast, show (J : ℝ)⁻¹ * (J : ℝ) ^ 2 = (J : ℝ) by field_simp [hJpos.ne']]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · have hu : 0 < u := lt_of_le_of_ne (distInt_nonneg t) (Ne.symm hu0)
    have hu_half : u ≤ 1 / 2 := distInt_le_half t
    have hge : 2 * (J : ℝ) / Real.pi ≤ ‖∑ k ∈ Finset.range J, ee ((k : ℝ) * t)‖ := by
      rw [norm_geom_sum_ee_eq_sin_div_sin J hu]
      have hJu_le : (J : ℝ) * u ≤ 1 / 2 := by
        have h1 := mul_le_mul_of_nonneg_left ht hJpos.le
        have h2 : (J : ℝ) * (1 / (2 * (J : ℝ))) = 1 / 2 := by field_simp [hJpos.ne']
        linarith
      have hnum : 2 * ((J : ℝ) * u) ≤ |Real.sin (Real.pi * (J : ℝ) * u)| := by
        have hJu_nn : 0 ≤ (J : ℝ) * u := mul_nonneg hJpos.le hu.le
        have hJu_le1 : (J : ℝ) * u ≤ 1 := by linarith
        have hJu_min : (J : ℝ) * u ≤ 1 - (J : ℝ) * u := by linarith
        have hj := sin_pi_ge_two_min hJu_nn hJu_le1
        rw [min_eq_left hJu_min, show Real.pi * ((J : ℝ) * u) = Real.pi * (J : ℝ) * u by ring] at hj
        exact hj.trans (le_abs_self _)
      have hpiu_nn : 0 ≤ Real.pi * u := mul_nonneg Real.pi_pos.le hu.le
      have hden : Real.sin (Real.pi * u) ≤ Real.pi * u := Real.sin_le hpiu_nn
      have hsin_pos : 0 < Real.sin (Real.pi * u) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hu)
          (by have := mul_le_mul_of_nonneg_left hu_half Real.pi_pos.le; linarith [Real.pi_pos])
      calc 2 * (J : ℝ) / Real.pi
          = (2 * (J : ℝ) * u) / (Real.pi * u) := (mul_div_mul_right _ _ hu.ne').symm
        _ = (2 * ((J : ℝ) * u)) / (Real.pi * u) := by ring
        _ ≤ |Real.sin (Real.pi * (J : ℝ) * u)| / (Real.pi * u) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ |Real.sin (Real.pi * (J : ℝ) * u)| / Real.sin (Real.pi * u) :=
            div_le_div_of_nonneg_left (abs_nonneg _) hsin_pos hden
    unfold fejer
    have hsq : (2 * (J : ℝ) / Real.pi) ^ 2 ≤ ‖∑ k ∈ Finset.range J, ee ((k : ℝ) * t)‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hge 2
    calc 4 * (J : ℝ) / Real.pi ^ 2
        = (J : ℝ)⁻¹ * (2 * (J : ℝ) / Real.pi) ^ 2 := by field_simp [hJpos.ne', Real.pi_pos.ne']; ring
      _ ≤ (J : ℝ)⁻¹ * ‖∑ k ∈ Finset.range J, ee ((k : ℝ) * t)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)

/-- Complete-period sum of `min M₁ (distInt (h' * d / Q))⁻¹` for odd `h'` and `Q = 2^q` (`q ≥ 2`):
at most `M₁ + 2 * Q * q`. -/
lemma period_sum_min_inv_distInt {q : ℕ} (hq : 2 ≤ q) (M₁ : ℕ) {h' : ℕ} (hh' : Odd h') (start : ℕ) :
    (∑ d ∈ Finset.Ico start (start + 2 ^ q),
      if distInt ((h' : ℝ) * (d : ℝ) / (2 : ℝ) ^ q) = 0 then (M₁ : ℝ)
      else min (M₁ : ℝ) (distInt ((h' : ℝ) * (d : ℝ) / (2 : ℝ) ^ q))⁻¹)
    ≤ (M₁ : ℝ) + 2 * (2 : ℝ) ^ q * (q : ℝ) := by
  set Q : ℕ := 2 ^ q
  have hQpos : 0 < Q := by positivity
  have hcop : Nat.Coprime h' Q := by
    have : Nat.Coprime h' 2 := Nat.coprime_two_right.mpr hh'
    exact this.pow_right q
  have hbij :
      (∑ d ∈ Finset.Ico start (start + Q),
        if distInt ((h' : ℝ) * (d : ℝ) / (2 : ℝ) ^ q) = 0 then (M₁ : ℝ)
        else min (M₁ : ℝ) (distInt ((h' : ℝ) * (d : ℝ) / (2 : ℝ) ^ q))⁻¹) =
      ∑ c ∈ Finset.range Q,
        if distInt ((c : ℝ) / (Q : ℝ)) = 0 then (M₁ : ℝ)
        else min (M₁ : ℝ) (distInt ((c : ℝ) / (Q : ℝ)))⁻¹ := by
    refine Finset.sum_bij (fun d _ => (h' * d) % Q) ?_ ?_ ?_ ?_
    · intro d _; exact Finset.mem_range.mpr (Nat.mod_lt _ hQpos)
    · intro d₁ hd₁ d₂ hd₂ heq
      have h1 := Finset.mem_Ico.mp hd₁
      have h2 := Finset.mem_Ico.mp hd₂
      have hmod : h' * d₁ ≡ h' * d₂ [MOD Q] := heq
      have hdmod : d₁ ≡ d₂ [MOD Q] := Nat.ModEq.cancel_left_of_coprime hcop.symm hmod
      have hsub1 : d₁ - start < Q := by omega
      have hsub2 : d₂ - start < Q := by omega
      have hmod' : d₁ - start ≡ d₂ - start [MOD Q] := by
        have := Nat.ModEq.add_right start (show d₁ - start ≡ d₁ - start [MOD Q] from rfl)
        rw [Nat.ModEq] at hdmod ⊢
        have h1' : (d₁ - start + start) % Q = d₁ % Q := by rw [Nat.sub_add_cancel h1.1]
        have h2' : (d₂ - start + start) % Q = d₂ % Q := by rw [Nat.sub_add_cancel h2.1]
        have heq' : ((d₁ - start) + start) % Q = ((d₂ - start) + start) % Q := by rw [h1', h2', hdmod]
        have hcancel := Nat.ModEq.add_right_cancel' start heq'
        exact hcancel
      rw [Nat.ModEq, Nat.mod_eq_of_lt hsub1, Nat.mod_eq_of_lt hsub2] at hmod'
      omega
    · have hsub : (Finset.Ico start (start + Q)).image (fun d => (h' * d) % Q) ⊆ Finset.range Q := by
        intro c hc; rw [Finset.mem_image] at hc; obtain ⟨d, _, rfl⟩ := hc
        exact Finset.mem_range.mpr (Nat.mod_lt _ hQpos)
      have hinj : Set.InjOn (fun d => (h' * d) % Q) (Finset.Ico start (start + Q)) := by
        intro d₁ hd₁ d₂ hd₂ heq
        have h1 := Finset.mem_Ico.mp hd₁; have h2 := Finset.mem_Ico.mp hd₂
        have hdmod : d₁ ≡ d₂ [MOD Q] := Nat.ModEq.cancel_left_of_coprime hcop.symm heq
        have hsub1 : d₁ - start < Q := by omega
        have hsub2 : d₂ - start < Q := by omega
        have h1' : (d₁ - start + start) % Q = d₁ % Q := by rw [Nat.sub_add_cancel h1.1]
        have h2' : (d₂ - start + start) % Q = d₂ % Q := by rw [Nat.sub_add_cancel h2.1]
        have heq' : ((d₁ - start) + start) % Q = ((d₂ - start) + start) % Q := by rw [h1', h2', hdmod]
        have hcancel := Nat.ModEq.add_right_cancel' start heq'
        rw [Nat.ModEq, Nat.mod_eq_of_lt hsub1, Nat.mod_eq_of_lt hsub2] at hcancel
        omega
      have heq_img : (Finset.Ico start (start + Q)).image (fun d => (h' * d) % Q) = Finset.range Q := by
        apply Finset.eq_of_subset_of_card_le hsub
        rw [Finset.card_image_of_injOn hinj, Finset.card_range, Nat.card_Ico]; omega
      intro c hc; rw [← heq_img, Finset.mem_image] at hc
      obtain ⟨d, hd, hcd⟩ := hc; exact ⟨d, hd, hcd⟩
    · intro d _
      have hdist_eq : distInt ((h' : ℝ) * (d : ℝ) / (2 : ℝ) ^ q) =
          distInt ((((h' * d) % Q : ℕ) : ℝ) / (Q : ℝ)) := by
        have hQeq : (2 : ℝ) ^ q = (Q : ℝ) := by simp [Q]
        rw [hQeq]
        have hdiv : h' * d = Q * ((h' * d) / Q) + (h' * d) % Q := (Nat.div_add_mod (h' * d) Q).symm
        have hR : (h' : ℝ) * (d : ℝ) / (Q : ℝ) =
            ((((h' * d) % Q : ℕ) : ℝ) / (Q : ℝ)) + (((h' * d) / Q : ℕ) : ℤ) := by
          have h1 : (h' : ℝ) * (d : ℝ) = (Q : ℝ) * (((h' * d) / Q : ℕ) : ℝ) + (((h' * d) % Q : ℕ) : ℝ) := by
            exact_mod_cast hdiv
          have hQne : (Q : ℝ) ≠ 0 := by positivity
          rw [h1, add_div, mul_div_cancel_left₀ _ hQne, Int.cast_natCast, add_comm]
        rw [hR, distInt_add_int]
      rw [hdist_eq]
  rw [hbij]
  have hsplit0 : Finset.range Q = insert 0 (Finset.Ico 1 Q) := by
    ext c; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit0, Finset.sum_insert (by simp)]
  have hc0 : (if distInt (((0 : ℕ) : ℝ) / (Q : ℝ)) = 0 then (M₁ : ℝ)
      else min (M₁ : ℝ) (distInt (((0 : ℕ) : ℝ) / (Q : ℝ)))⁻¹) = (M₁ : ℝ) := by
    simp [distInt]
  rw [hc0]
  refine add_le_add le_rfl ?_
  have hterm : ∀ c ∈ Finset.Ico 1 Q,
      (if distInt ((c : ℝ) / (Q : ℝ)) = 0 then (M₁ : ℝ)
       else min (M₁ : ℝ) (distInt ((c : ℝ) / (Q : ℝ)))⁻¹) ≤
      (Q : ℝ) * ((min c (Q - c) : ℕ) : ℝ)⁻¹ := by
    intro c hc
    have hcI := Finset.mem_Ico.mp hc
    have hdist : distInt ((c : ℝ) / (Q : ℝ)) = ((min c (Q - c) : ℕ) : ℝ) / (Q : ℝ) := by
      have hc0' : 0 ≤ (c : ℝ) / (Q : ℝ) := by positivity
      have hc1' : (c : ℝ) / (Q : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hcI.2.le)
      have hmin_dist : distInt ((c : ℝ) / (Q : ℝ)) = min ((c : ℝ) / (Q : ℝ)) (1 - (c : ℝ) / (Q : ℝ)) := by
        by_cases hhalf : (c : ℝ) / (Q : ℝ) < 1 / 2
        · rw [min_eq_left (by linarith)]
          have hround : round ((c : ℝ) / (Q : ℝ)) = 0 := by
            rw [round_eq]; simp only [Int.floor_eq_zero_iff]; constructor <;> linarith
          unfold distInt; rw [hround]; simp [abs_of_nonneg hc0']
        · rw [min_eq_right (by linarith)]
          have hround : round ((c : ℝ) / (Q : ℝ)) = 1 := by
            rw [round_eq]; rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith
          unfold distInt; rw [hround]; push_cast; rw [abs_of_nonpos (by linarith)]; ring
      rw [hmin_dist]
      have h1 : 1 - (c : ℝ) / (Q : ℝ) = ((Q - c : ℕ) : ℝ) / (Q : ℝ) := by
        rw [Nat.cast_sub hcI.2.le]; field_simp [(by positivity : (Q : ℝ) ≠ 0)]
      rw [h1, min_div_div_right (by positivity : (0 : ℝ) ≤ Q), Nat.cast_min]
    have hmin_pos : 0 < ((min c (Q - c) : ℕ) : ℝ) := by
      have : 1 ≤ min c (Q - c) := by omega
      exact_mod_cast this
    have hdist_ne : distInt ((c : ℝ) / (Q : ℝ)) ≠ 0 := by
      rw [hdist]; exact div_ne_zero hmin_pos.ne' (by positivity)
    rw [if_neg hdist_ne]
    calc min (M₁ : ℝ) (distInt ((c : ℝ) / (Q : ℝ)))⁻¹
        ≤ (distInt ((c : ℝ) / (Q : ℝ)))⁻¹ := min_le_right _ _
      _ = (Q : ℝ) * ((min c (Q - c) : ℕ) : ℝ)⁻¹ := by
          rw [hdist, inv_div, div_eq_mul_inv]
  set H : ℕ := 2 ^ (q - 1)
  have hQ2H : Q = 2 * H := by simp only [Q, H, ← pow_succ']; congr 1; omega
  have hH2 : 2 ≤ H := by
    have : 1 ≤ q - 1 := by omega
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (q - 1) := Nat.pow_le_pow_right (by norm_num) this
  have hpart : Finset.Ico 1 Q = Finset.Ico 1 H ∪ insert H (Finset.Ico (H + 1) Q) := by
    ext c; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert]; omega
  have hdisj : Disjoint (Finset.Ico 1 H) (insert H (Finset.Ico (H + 1) Q)) := by
    rw [Finset.disjoint_left]; intro c h1 h2
    simp only [Finset.mem_Ico, Finset.mem_insert] at h1 h2; omega
  have hsum_inv :
      (∑ c ∈ Finset.Ico 1 Q, ((min c (Q - c) : ℕ) : ℝ)⁻¹) ≤ 2 * (q : ℝ) := by
    rw [hpart, Finset.sum_union hdisj, Finset.sum_insert (by simp)]
    have hlo : (∑ c ∈ Finset.Ico 1 H, ((min c (Q - c) : ℕ) : ℝ)⁻¹) ≤ ((q - 1 : ℕ) : ℝ) := by
      have heq : (∑ c ∈ Finset.Ico 1 H, ((min c (Q - c) : ℕ) : ℝ)⁻¹) =
          ∑ c ∈ Finset.Ico (1 : ℕ) H, ((c : ℝ))⁻¹ := by
        apply Finset.sum_congr rfl; intro c hc
        have hcI := Finset.mem_Ico.mp hc
        rw [min_eq_left (by omega)]
      rw [heq]; exact harmonic_two_pow_le (q - 1)
    have hmid : ((min H (Q - H) : ℕ) : ℝ)⁻¹ ≤ 1 := by
      rw [show min H (Q - H) = H by omega]
      have : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
      exact inv_le_one_of_one_le₀ this
    have hhi : (∑ c ∈ Finset.Ico (H + 1) Q, ((min c (Q - c) : ℕ) : ℝ)⁻¹) ≤ ((q - 1 : ℕ) : ℝ) := by
      have hbij' : (∑ c ∈ Finset.Ico (H + 1) Q, ((min c (Q - c) : ℕ) : ℝ)⁻¹) =
          ∑ k ∈ Finset.Ico (1 : ℕ) H, ((k : ℝ))⁻¹ := by
        refine Finset.sum_bij (fun c _ => Q - c) ?_ ?_ ?_ ?_
        · intro c hc; rw [Finset.mem_Ico] at hc ⊢; omega
        · intro c₁ hc₁ c₂ hc₂ heq; rw [Finset.mem_Ico] at hc₁ hc₂; omega
        · intro k hk; rw [Finset.mem_Ico] at hk; exact ⟨Q - k, Finset.mem_Ico.mpr (by omega), by omega⟩
        · intro c hc
          have hcI := Finset.mem_Ico.mp hc
          rw [min_eq_right (by omega)]
      rw [hbij']; exact harmonic_two_pow_le (q - 1)
    have hq_sub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    linarith
  calc (∑ c ∈ Finset.Ico 1 Q,
          if distInt ((c : ℝ) / (Q : ℝ)) = 0 then (M₁ : ℝ)
          else min (M₁ : ℝ) (distInt ((c : ℝ) / (Q : ℝ)))⁻¹)
      ≤ ∑ c ∈ Finset.Ico 1 Q, (Q : ℝ) * ((min c (Q - c) : ℕ) : ℝ)⁻¹ :=
        Finset.sum_le_sum hterm
    _ = (Q : ℝ) * ∑ c ∈ Finset.Ico 1 Q, ((min c (Q - c) : ℕ) : ℝ)⁻¹ := by
        rw [← Finset.mul_sum]
    _ ≤ (Q : ℝ) * (2 * (q : ℝ)) := mul_le_mul_of_nonneg_left hsum_inv (by positivity)
    _ = 2 * (2 : ℝ) ^ q * (q : ℝ) := by simp [Q]; ring

/-- Sum of `2^{v_2(h)}` over `1 ≤ |h| < 2^n` equals `n * 2^n`. -/
lemma sum_two_pow_v2_Ioo (n : ℕ) :
    (∑ h ∈ (Finset.Ioo (-(2 ^ n : ℤ)) (2 ^ n : ℤ)).erase 0,
      (2 : ℝ) ^ (h.natAbs.factorization 2)) = (n : ℝ) * (2 : ℝ) ^ n := by
  have hpos_neg :
      (∑ h ∈ (Finset.Ioo (-(2 ^ n : ℤ)) (2 ^ n : ℤ)).erase 0,
        (2 : ℝ) ^ (h.natAbs.factorization 2)) =
      2 * ∑ y ∈ Finset.Ico 1 (2 ^ n), (2 : ℝ) ^ (y.factorization 2) := by
    have hsplit : (Finset.Ioo (-(2 ^ n : ℤ)) (2 ^ n : ℤ)).erase 0 =
        ((Finset.Ico 1 (2 ^ n)).image (fun y : ℕ => (y : ℤ))) ∪
        ((Finset.Ico 1 (2 ^ n)).image (fun y : ℕ => -(y : ℤ))) := by
      ext h
      have h2n : ((2 ^ n : ℕ) : ℤ) = (2 : ℤ) ^ n := by push_cast; rfl
      simp only [Finset.mem_erase, Finset.mem_Ioo, Finset.mem_union, Finset.mem_image, Finset.mem_Ico]
      constructor
      · rintro ⟨hne, hlo, hhi⟩
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · right; exact ⟨h.natAbs, ⟨by omega, by omega⟩, by omega⟩
        · left; exact ⟨h.natAbs, ⟨by omega, by omega⟩, by omega⟩
      · rintro (⟨y, ⟨h1, h2⟩, rfl⟩ | ⟨y, ⟨h1, h2⟩, rfl⟩) <;> exact ⟨by omega, by omega, by omega⟩
    have hdisj : Disjoint
        ((Finset.Ico 1 (2 ^ n)).image (fun y : ℕ => (y : ℤ)))
        ((Finset.Ico 1 (2 ^ n)).image (fun y : ℕ => -(y : ℤ))) := by
      rw [Finset.disjoint_left]; intro h h1 h2
      rw [Finset.mem_image] at h1 h2
      obtain ⟨y₁, hy₁, rfl⟩ := h1; obtain ⟨y₂, hy₂, heq⟩ := h2
      rw [Finset.mem_Ico] at hy₁ hy₂; omega
    rw [hsplit, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => Nat.cast_injective h),
      Finset.sum_image (fun a _ b _ h => Nat.cast_injective (neg_inj.mp h))]
    simp only [Int.natAbs_natCast, Int.natAbs_neg]; ring
  rw [hpos_neg]
  by_cases hn : n = 0
  · subst hn; simp
  · have hnat := sum_two_pow_v2 n (by omega)
    have hR : (∑ y ∈ Finset.Ico 1 (2 ^ n), (2 : ℝ) ^ (y.factorization 2)) =
        ((∑ y ∈ Finset.Ico 1 (2 ^ n), 2 ^ (y.factorization 2) : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hR, hnat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : ℝ) * (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n := by
      rw [← pow_succ']; congr 1; omega
    calc 2 * ((n : ℝ) * (2 : ℝ) ^ (n - 1)) = (n : ℝ) * (2 * (2 : ℝ) ^ (n - 1)) := by ring
      _ = (n : ℝ) * (2 : ℝ) ^ n := by rw [hpow]

set_option maxHeartbeats 400000 in
/-- **D2 Lemma `lem:gem3a2-layer`**:
Average layer count over `d ∈ [D, 2 D)` for `D = 2^m`, `M₁ ≥ 1`, `D * M₁ ≥ 2^L`,
`4 ≤ τ`, `τ + 4 < λ`. -/
theorem layer_count_bound {m M₁ L lam τ : ℕ} (hM₁ : 1 ≤ M₁)
    (hDM : 2 ^ m * M₁ ≥ 2 ^ L) (hτ : 4 ≤ τ) (hlam : τ + 4 < lam)
    (a : ℕ → ℤ) :
    ((2 ^ m * M₁ : ℝ))⁻¹ *
      ∑ d ∈ Finset.Ico (2 ^ m : ℕ) (2 * 2 ^ m),
        ((((Finset.range M₁).filter (fun r : ℕ =>
          distInt (((r : ℝ) * (d : ℝ) + (a d : ℝ)) / (2 : ℝ) ^ lam) ≤ (2 : ℝ) ^ (-(τ : ℤ)))).card : ℕ) : ℝ)
    ≤ 5 / (2 : ℝ) ^ τ + 5 * (τ : ℝ) / (2 : ℝ) ^ lam + 5 / (2 : ℝ) ^ m +
      10 * (lam : ℝ) / (M₁ : ℝ) + 10 * (lam : ℝ) * (2 : ℝ) ^ lam / (2 : ℝ) ^ L := by
  set D : ℕ := 2 ^ m
  set J : ℕ := 2 ^ (τ - 1)
  have hDpos : (0 : ℝ) < D := by positivity
  have hM₁pos : (0 : ℝ) < M₁ := by exact_mod_cast hM₁
  have hJ1 : 1 ≤ J := Nat.one_le_two_pow
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ1
  have h2J_eq : 2 * (J : ℝ) = (2 : ℝ) ^ τ := by
    simp only [J, Nat.cast_pow, Nat.cast_ofNat, ← pow_succ']; congr 1; omega
  have h2pow_neg : (2 : ℝ) ^ (-(τ : ℤ)) = 1 / (2 * (J : ℝ)) := by
    rw [zpow_neg, zpow_natCast, one_div, h2J_eq]
  -- Step 1: Pointwise upper bound on the count for each d via Fejér kernel
  have hcount_le : ∀ d : ℕ,
      ((((Finset.range M₁).filter (fun r : ℕ =>
        distInt (((r : ℝ) * (d : ℝ) + (a d : ℝ)) / (2 : ℝ) ^ lam) ≤ (2 : ℝ) ^ (-(τ : ℤ)))).card : ℕ) : ℝ) ≤
      (Real.pi ^ 2 / (4 * (J : ℝ))) *
        ((M₁ : ℝ) + ∑ h ∈ (Finset.Ioo (-(J : ℤ)) (J : ℤ)).erase 0,
          if distInt ((h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam) = 0 then (M₁ : ℝ)
          else min (M₁ : ℝ) (distInt ((h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam))⁻¹) := by
    intro d
    have hstep1 :
        ((((Finset.range M₁).filter (fun r : ℕ =>
          distInt (((r : ℝ) * (d : ℝ) + (a d : ℝ)) / (2 : ℝ) ^ lam) ≤ (2 : ℝ) ^ (-(τ : ℤ)))).card : ℕ) : ℝ) ≤
        (Real.pi ^ 2 / (4 * (J : ℝ))) *
          ∑ r ∈ Finset.range M₁, fejer J (((r : ℝ) * (d : ℝ) + (a d : ℝ)) / (2 : ℝ) ^ lam) := by
      rw [Finset.mul_sum]
      calc ((((Finset.range M₁).filter (fun r : ℕ =>
              distInt (((r : ℝ) * (d : ℝ) + (a d : ℝ)) / (2 : ℝ) ^ lam) ≤ (2 : ℝ) ^ (-(τ : ℤ)))).card : ℕ) : ℝ)
          = ∑ _r ∈ (Finset.range M₁).filter (fun r : ℕ =>
              distInt (((r : ℝ) * (d : ℝ) + (a d : ℝ)) / (2 : ℝ) ^ lam) ≤ (2 : ℝ) ^ (-(τ : ℤ))), (1 : ℝ) := by
            simp
        _ ≤ ∑ r ∈ (Finset.range M₁).filter (fun r : ℕ =>
              distInt (((r : ℝ) * (d : ℝ) + (a d : ℝ)) / (2 : ℝ) ^ lam) ≤ (2 : ℝ) ^ (-(τ : ℤ))),
              (Real.pi ^ 2 / (4 * (J : ℝ))) * fejer J (((r : ℝ) * (d : ℝ) + (a d : ℝ)) / (2 : ℝ) ^ lam) := by
            apply Finset.sum_le_sum; intro r hr
            have hcond := (Finset.mem_filter.mp hr).2
            rw [h2pow_neg] at hcond
            have hlb := fejer_ge_of_distInt_le hJ1 hcond
            have hmul := mul_le_mul_of_nonneg_left hlb (by positivity : (0 : ℝ) ≤ Real.pi ^ 2 / (4 * (J : ℝ)))
            have hsimp : Real.pi ^ 2 / (4 * (J : ℝ)) * (4 * (J : ℝ) / Real.pi ^ 2) = 1 := by
              field_simp [hJpos.ne', Real.pi_pos.ne']
            linarith
        _ ≤ ∑ r ∈ Finset.range M₁,
              (Real.pi ^ 2 / (4 * (J : ℝ))) * fejer J (((r : ℝ) * (d : ℝ) + (a d : ℝ)) / (2 : ℝ) ^ lam) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro r _ _; exact mul_nonneg (by positivity) (fejer_nonneg J _)
    have hstep2 :
        (∑ r ∈ Finset.range M₁, fejer J (((r : ℝ) * (d : ℝ) + (a d : ℝ)) / (2 : ℝ) ^ lam)) ≤
        (M₁ : ℝ) + ∑ h ∈ (Finset.Ioo (-(J : ℤ)) (J : ℤ)).erase 0,
          if distInt ((h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam) = 0 then (M₁ : ℝ)
          else min (M₁ : ℝ) (distInt ((h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam))⁻¹ := by
      have hC :
          ((∑ r ∈ Finset.range M₁, fejer J (((r : ℝ) * (d : ℝ) + (a d : ℝ)) / (2 : ℝ) ^ lam) : ℝ) : ℂ) =
          ∑ h ∈ Finset.Ioo (-(J : ℤ)) (J : ℤ),
            (((1 : ℝ) - ((|h| : ℤ) : ℝ) / (J : ℝ) : ℝ) : ℂ) * ee ((h : ℝ) * (a d : ℝ) / (2 : ℝ) ^ lam) *
              ∑ r ∈ Finset.range M₁, ee ((r : ℝ) * ((h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam)) := by
        rw [Complex.ofReal_sum]
        simp_rw [fejer_eq_sum_ee hJ1]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro h _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _
        have harg : (h : ℝ) * (((r : ℝ) * (d : ℝ) + (a d : ℝ)) / (2 : ℝ) ^ lam) =
            (h : ℝ) * (a d : ℝ) / (2 : ℝ) ^ lam + (r : ℝ) * ((h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam) := by
          ring
        rw [harg, ee_add]; ring
      have hnn : 0 ≤ ∑ r ∈ Finset.range M₁, fejer J (((r : ℝ) * (d : ℝ) + (a d : ℝ)) / (2 : ℝ) ^ lam) :=
        Finset.sum_nonneg (fun r _ => fejer_nonneg J _)
      calc (∑ r ∈ Finset.range M₁, fejer J (((r : ℝ) * (d : ℝ) + (a d : ℝ)) / (2 : ℝ) ^ lam))
          = ‖((∑ r ∈ Finset.range M₁, fejer J (((r : ℝ) * (d : ℝ) + (a d : ℝ)) / (2 : ℝ) ^ lam) : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
        _ ≤ ∑ h ∈ Finset.Ioo (-(J : ℤ)) (J : ℤ),
              ‖(((1 : ℝ) - ((|h| : ℤ) : ℝ) / (J : ℝ) : ℝ) : ℂ) * ee ((h : ℝ) * (a d : ℝ) / (2 : ℝ) ^ lam) *
                ∑ r ∈ Finset.range M₁, ee ((r : ℝ) * ((h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam))‖ := by
            rw [hC]; exact norm_sum_le _ _
        _ = (M₁ : ℝ) + ∑ h ∈ (Finset.Ioo (-(J : ℤ)) (J : ℤ)).erase 0,
              ‖(((1 : ℝ) - ((|h| : ℤ) : ℝ) / (J : ℝ) : ℝ) : ℂ) * ee ((h : ℝ) * (a d : ℝ) / (2 : ℝ) ^ lam) *
                ∑ r ∈ Finset.range M₁, ee ((r : ℝ) * ((h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam))‖ := by
            have h0mem : (0 : ℤ) ∈ Finset.Ioo (-(J : ℤ)) (J : ℤ) := by
              rw [Finset.mem_Ioo]; omega
            rw [← Finset.add_sum_erase _ _ h0mem]
            congr 1
            simp [ee_zero]
        _ ≤ (M₁ : ℝ) + ∑ h ∈ (Finset.Ioo (-(J : ℤ)) (J : ℤ)).erase 0,
              if distInt ((h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam) = 0 then (M₁ : ℝ)
              else min (M₁ : ℝ) (distInt ((h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam))⁻¹ := by
            refine add_le_add le_rfl (Finset.sum_le_sum fun h hh => ?_)
            have hhI := Finset.mem_Ioo.mp (Finset.mem_erase.mp hh).2
            rw [norm_mul, norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs]
            have hwt_nn : 0 ≤ (1 : ℝ) - ((|h| : ℤ) : ℝ) / (J : ℝ) := by
              have hleZ : |h| ≤ (J : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
              have hle : ((|h| : ℤ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast hleZ
              have := (div_le_one hJpos).mpr hle
              linarith
            have hwt_le1 : (1 : ℝ) - ((|h| : ℤ) : ℝ) / (J : ℝ) ≤ 1 := by
              have : (0 : ℝ) ≤ ((|h| : ℤ) : ℝ) / (J : ℝ) := by positivity
              linarith
            rw [abs_of_nonneg hwt_nn]
            have htriv : ‖∑ r ∈ Finset.range M₁, ee ((r : ℝ) * ((h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam))‖ ≤ (M₁ : ℝ) := by
              calc ‖∑ r ∈ Finset.range M₁, ee ((r : ℝ) * ((h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam))‖
                  ≤ ∑ r ∈ Finset.range M₁, ‖ee ((r : ℝ) * ((h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam))‖ := norm_sum_le _ _
                _ = (M₁ : ℝ) := by simp_rw [norm_ee]; simp
            by_cases hu0 : distInt ((h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam) = 0
            · rw [if_pos hu0]
              exact (mul_le_of_le_one_left (norm_nonneg _) hwt_le1).trans htriv
            · rw [if_neg hu0]
              have hu : 0 < distInt ((h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam) :=
                lt_of_le_of_ne (distInt_nonneg _) (Ne.symm hu0)
              have hinv := norm_geom_sum_ee_le_inv_distInt M₁ hu
              exact (mul_le_of_le_one_left (norm_nonneg _) hwt_le1).trans (le_min htriv hinv)
    exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))
  -- Step 2: Average over d ∈ [D, 2 D) and swap sums over d and h
  have hsum_h : ∀ h ∈ (Finset.Ioo (-(J : ℤ)) (J : ℤ)).erase 0,
      (∑ d ∈ Finset.Ico D (2 * D),
        if distInt ((h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam) = 0 then (M₁ : ℝ)
        else min (M₁ : ℝ) (distInt ((h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam))⁻¹) ≤
      ((D : ℝ) / (2 : ℝ) ^ (lam - h.natAbs.factorization 2) + 1) *
        ((M₁ : ℝ) + 2 * (2 : ℝ) ^ (lam - h.natAbs.factorization 2) * (lam : ℝ)) := by
    intro h hh
    have hh_ne : h ≠ 0 := (Finset.mem_erase.mp hh).1
    have hhI := Finset.mem_Ioo.mp (Finset.mem_erase.mp hh).2
    have hna_pos : 0 < h.natAbs := Int.natAbs_pos.mpr hh_ne
    set v : ℕ := h.natAbs.factorization 2
    set h' : ℕ := h.natAbs / 2 ^ v
    have hh_eq : h.natAbs = 2 ^ v * h' := (Nat.mul_div_cancel' (Nat.ordProj_dvd h.natAbs 2)).symm
    have hh'_odd : Odd h' := by
      rw [← Nat.coprime_two_right]
      exact (Nat.coprime_ordCompl Nat.prime_two hna_pos.ne').symm
    have hv_le : v ≤ τ - 2 := by
      have hpow_le : 2 ^ v ≤ h.natAbs := Nat.le_of_dvd hna_pos (Nat.ordProj_dvd h.natAbs 2)
      have hlt : h.natAbs < 2 ^ (τ - 1) := by omega
      have hpow_lt : 2 ^ v < 2 ^ (τ - 1) := lt_of_le_of_lt hpow_le hlt
      have : v < τ - 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow_lt
      omega
    set q : ℕ := lam - v
    have hq_ge2 : 2 ≤ q := by omega
    set Q : ℕ := 2 ^ q
    have hQpos : 0 < Q := by positivity
    have hdist_red : ∀ d : ℕ,
        distInt ((h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam) =
        distInt ((h' : ℝ) * (d : ℝ) / (2 : ℝ) ^ q) := by
      intro d
      have hna_R : ((|h| : ℤ) : ℝ) = (2 : ℝ) ^ v * (h' : ℝ) := by
        have h1 : (h.natAbs : ℝ) = (2 : ℝ) ^ v * (h' : ℝ) := by exact_mod_cast hh_eq
        have h3 : ((|h| : ℤ) : ℝ) = (h.natAbs : ℝ) := by
          rw [← Int.natCast_natAbs h]; simp
        rw [h3, h1]
      have hlam_eq : (2 : ℝ) ^ lam = (2 : ℝ) ^ v * (2 : ℝ) ^ q := by
        rw [← pow_add]; congr 1; omega
      have habs_dist : distInt ((h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam) =
          distInt ((|h| : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam) := by
        rcases le_or_gt 0 h with hge | hlt
        · rw [abs_of_nonneg (by exact_mod_cast hge)]
        · rw [abs_of_neg (by exact_mod_cast hlt), show -(h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam =
            -((h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam) by ring, distInt_neg]
      rw [habs_dist, ← Int.cast_abs, hna_R, hlam_eq]
      have h2v : (2 : ℝ) ^ v ≠ 0 := by positivity
      congr 1; field_simp [h2v]
    simp_rw [hdist_red]
    -- Cover [D, 2 D) by B = D / Q + 1 blocks of length Q
    set B : ℕ := D / Q + 1
    have hcover : Finset.Ico D (2 * D) ⊆ Finset.Ico D (D + B * Q) := by
      intro d hd; rw [Finset.mem_Ico] at hd ⊢
      have hle : D ≤ B * Q := by
        have := Nat.lt_div_mul_add (a := D) hQpos
        simp only [B]; nlinarith
      exact ⟨hd.1, by omega⟩
    have hpart_blocks : ∀ k : ℕ,
        (∑ d ∈ Finset.Ico D (D + k * Q),
          if distInt ((h' : ℝ) * (d : ℝ) / (2 : ℝ) ^ q) = 0 then (M₁ : ℝ)
          else min (M₁ : ℝ) (distInt ((h' : ℝ) * (d : ℝ) / (2 : ℝ) ^ q))⁻¹) =
        ∑ b ∈ Finset.range k,
          ∑ d ∈ Finset.Ico (D + b * Q) (D + b * Q + Q),
            if distInt ((h' : ℝ) * (d : ℝ) / (2 : ℝ) ^ q) = 0 then (M₁ : ℝ)
            else min (M₁ : ℝ) (distInt ((h' : ℝ) * (d : ℝ) / (2 : ℝ) ^ q))⁻¹ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hsplit : Finset.Ico D (D + (k + 1) * Q) =
            Finset.Ico D (D + k * Q) ∪ Finset.Ico (D + k * Q) (D + k * Q + Q) := by
          ext d; simp only [Finset.mem_Ico, Finset.mem_union]
          have : (k + 1) * Q = k * Q + Q := by ring
          omega
        have hdisj : Disjoint (Finset.Ico D (D + k * Q)) (Finset.Ico (D + k * Q) (D + k * Q + Q)) := by
          rw [Finset.disjoint_left]; intro d h1 h2; rw [Finset.mem_Ico] at h1 h2; omega
        rw [hsplit, Finset.sum_union hdisj]
    have hB_le : (B : ℝ) ≤ (D : ℝ) / (Q : ℝ) + 1 := by
      simp only [B, Nat.cast_add, Nat.cast_one]
      gcongr
      exact Nat.cast_div_le
    calc (∑ d ∈ Finset.Ico D (2 * D),
            if distInt ((h' : ℝ) * (d : ℝ) / (2 : ℝ) ^ q) = 0 then (M₁ : ℝ)
            else min (M₁ : ℝ) (distInt ((h' : ℝ) * (d : ℝ) / (2 : ℝ) ^ q))⁻¹)
        ≤ ∑ d ∈ Finset.Ico D (D + B * Q),
            if distInt ((h' : ℝ) * (d : ℝ) / (2 : ℝ) ^ q) = 0 then (M₁ : ℝ)
            else min (M₁ : ℝ) (distInt ((h' : ℝ) * (d : ℝ) / (2 : ℝ) ^ q))⁻¹ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hcover
          intro d _ _
          split_ifs
          · positivity
          · apply le_min (by positivity) (inv_nonneg.mpr (distInt_nonneg _))
      _ = ∑ b ∈ Finset.range B,
            ∑ d ∈ Finset.Ico (D + b * Q) (D + b * Q + Q),
              if distInt ((h' : ℝ) * (d : ℝ) / (2 : ℝ) ^ q) = 0 then (M₁ : ℝ)
              else min (M₁ : ℝ) (distInt ((h' : ℝ) * (d : ℝ) / (2 : ℝ) ^ q))⁻¹ := hpart_blocks B
      _ ≤ ∑ _b ∈ Finset.range B, ((M₁ : ℝ) + 2 * (2 : ℝ) ^ q * (q : ℝ)) := by
          apply Finset.sum_le_sum; intro b _
          exact period_sum_min_inv_distInt hq_ge2 M₁ hh'_odd (D + b * Q)
      _ = (B : ℝ) * ((M₁ : ℝ) + 2 * (2 : ℝ) ^ q * (q : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((D : ℝ) / (2 : ℝ) ^ q + 1) * ((M₁ : ℝ) + 2 * (2 : ℝ) ^ q * (lam : ℝ)) := by
          have hq_le : (q : ℝ) ≤ (lam : ℝ) := by exact_mod_cast (by omega : q ≤ lam)
          have hQeq : (Q : ℝ) = (2 : ℝ) ^ q := by simp [Q]
          rw [← hQeq]
          apply mul_le_mul hB_le _ (by positivity) (by positivity)
          gcongr
  -- Step 3: Combine and simplify the 5 terms
  set Hset : Finset ℤ := (Finset.Ioo (-(J : ℤ)) (J : ℤ)).erase 0
  have hcardH : (Hset.card : ℝ) ≤ 2 * (J : ℝ) := by
    have hsub : Hset ⊆ Finset.Ioo (-(J : ℤ)) (J : ℤ) := Finset.erase_subset _ _
    have hc : Hset.card ≤ (Finset.Ioo (-(J : ℤ)) (J : ℤ)).card := Finset.card_le_card hsub
    have hIoo : (Finset.Ioo (-(J : ℤ)) (J : ℤ)).card = 2 * J - 1 := by
      rw [Int.card_Ioo]; omega
    have : Hset.card ≤ 2 * J := by omega
    exact_mod_cast this
  have hsum_v2 :
      (∑ h ∈ Hset, (2 : ℝ) ^ (h.natAbs.factorization 2)) = ((τ - 1 : ℕ) : ℝ) * (J : ℝ) := by
    simpa only [Hset, J, Nat.cast_pow, Nat.cast_ofNat] using sum_two_pow_v2_Ioo (τ - 1)
  have hpi2_le10 : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hDM_le : (2 : ℝ) ^ L ≤ (D : ℝ) * (M₁ : ℝ) := by exact_mod_cast hDM
  have hD_card : ((Finset.Ico D (2 * D)).card : ℝ) = (D : ℝ) := by
    rw [Nat.card_Ico, show 2 * D - D = D by omega]
  have hdouble :
      (∑ d ∈ Finset.Ico D (2 * D),
        ((((Finset.range M₁).filter (fun r : ℕ =>
          distInt (((r : ℝ) * (d : ℝ) + (a d : ℝ)) / (2 : ℝ) ^ lam) ≤ (2 : ℝ) ^ (-(τ : ℤ)))).card : ℕ) : ℝ)) ≤
      (Real.pi ^ 2 / (4 * (J : ℝ))) *
        ((D : ℝ) * (M₁ : ℝ) +
          ∑ h ∈ Hset,
            ((D : ℝ) / (2 : ℝ) ^ (lam - h.natAbs.factorization 2) + 1) *
              ((M₁ : ℝ) + 2 * (2 : ℝ) ^ (lam - h.natAbs.factorization 2) * (lam : ℝ))) := by
    calc (∑ d ∈ Finset.Ico D (2 * D),
            ((((Finset.range M₁).filter (fun r : ℕ =>
              distInt (((r : ℝ) * (d : ℝ) + (a d : ℝ)) / (2 : ℝ) ^ lam) ≤ (2 : ℝ) ^ (-(τ : ℤ)))).card : ℕ) : ℝ))
        ≤ ∑ d ∈ Finset.Ico D (2 * D),
            (Real.pi ^ 2 / (4 * (J : ℝ))) *
              ((M₁ : ℝ) + ∑ h ∈ Hset,
                if distInt ((h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam) = 0 then (M₁ : ℝ)
                else min (M₁ : ℝ) (distInt ((h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam))⁻¹) :=
          Finset.sum_le_sum (fun d _ => hcount_le d)
      _ = (Real.pi ^ 2 / (4 * (J : ℝ))) *
            ((D : ℝ) * (M₁ : ℝ) +
              ∑ h ∈ Hset, ∑ d ∈ Finset.Ico D (2 * D),
                if distInt ((h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam) = 0 then (M₁ : ℝ)
                else min (M₁ : ℝ) (distInt ((h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam))⁻¹) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            hD_card, Finset.sum_comm]
      _ ≤ (Real.pi ^ 2 / (4 * (J : ℝ))) *
            ((D : ℝ) * (M₁ : ℝ) +
              ∑ h ∈ Hset,
                ((D : ℝ) / (2 : ℝ) ^ (lam - h.natAbs.factorization 2) + 1) *
                  ((M₁ : ℝ) + 2 * (2 : ℝ) ^ (lam - h.natAbs.factorization 2) * (lam : ℝ))) := by
          exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.sum_le_sum hsum_h)) (by positivity)
  -- Bound the expanded Hset sum
  have hHsum_bound :
      (∑ h ∈ Hset,
        ((D : ℝ) / (2 : ℝ) ^ (lam - h.natAbs.factorization 2) + 1) *
          ((M₁ : ℝ) + 2 * (2 : ℝ) ^ (lam - h.natAbs.factorization 2) * (lam : ℝ))) ≤
      (D : ℝ) * (M₁ : ℝ) * (((τ - 1 : ℕ) : ℝ) * (J : ℝ) / (2 : ℝ) ^ lam) +
      (2 * (J : ℝ)) * (2 * (D : ℝ) * (lam : ℝ) + (M₁ : ℝ) + 2 * (2 : ℝ) ^ lam * (lam : ℝ)) := by
    have hterm_exp : ∀ h ∈ Hset,
        ((D : ℝ) / (2 : ℝ) ^ (lam - h.natAbs.factorization 2) + 1) *
          ((M₁ : ℝ) + 2 * (2 : ℝ) ^ (lam - h.natAbs.factorization 2) * (lam : ℝ)) ≤
        (D : ℝ) * (M₁ : ℝ) * ((2 : ℝ) ^ (h.natAbs.factorization 2) / (2 : ℝ) ^ lam) +
          (2 * (D : ℝ) * (lam : ℝ) + (M₁ : ℝ) + 2 * (2 : ℝ) ^ lam * (lam : ℝ)) := by
      intro h hh
      have hh_ne : h ≠ 0 := (Finset.mem_erase.mp hh).1
      have hhI := Finset.mem_Ioo.mp (Finset.mem_erase.mp hh).2
      have hna_pos : 0 < h.natAbs := Int.natAbs_pos.mpr hh_ne
      set v : ℕ := h.natAbs.factorization 2
      have hv_le : v ≤ lam := by
        have hpow_le : 2 ^ v ≤ h.natAbs := Nat.le_of_dvd hna_pos (Nat.ordProj_dvd h.natAbs 2)
        have hlt : h.natAbs < 2 ^ (τ - 1) := by omega
        have hpow_lt : 2 ^ v < 2 ^ (τ - 1) := lt_of_le_of_lt hpow_le hlt
        have : v < τ - 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow_lt
        omega
      have hdiv_eq : (2 : ℝ) ^ (lam - v) = (2 : ℝ) ^ lam / (2 : ℝ) ^ v := by
        rw [eq_div_iff (by positivity : (2 : ℝ) ^ v ≠ 0), ← pow_add, Nat.sub_add_cancel hv_le]
      have hle_lam : (2 : ℝ) ^ (lam - v) ≤ (2 : ℝ) ^ lam :=
        pow_le_pow_right₀ (by norm_num) (Nat.sub_le lam v)
      have hcancel : (D : ℝ) / (2 : ℝ) ^ (lam - v) * (2 * (2 : ℝ) ^ (lam - v) * (lam : ℝ)) =
          2 * (D : ℝ) * (lam : ℝ) := by
        field_simp [(by positivity : (2 : ℝ) ^ (lam - v) ≠ 0)]
      have hfirst : (D : ℝ) / (2 : ℝ) ^ (lam - v) * (M₁ : ℝ) =
          (D : ℝ) * (M₁ : ℝ) * ((2 : ℝ) ^ v / (2 : ℝ) ^ lam) := by
        rw [hdiv_eq]; field_simp [(by positivity : (2 : ℝ) ^ lam ≠ 0), (by positivity : (2 : ℝ) ^ v ≠ 0)]
      nlinarith [mul_le_mul_of_nonneg_left hle_lam (by positivity : (0 : ℝ) ≤ 2 * (lam : ℝ))]
    calc (∑ h ∈ Hset,
            ((D : ℝ) / (2 : ℝ) ^ (lam - h.natAbs.factorization 2) + 1) *
              ((M₁ : ℝ) + 2 * (2 : ℝ) ^ (lam - h.natAbs.factorization 2) * (lam : ℝ)))
        ≤ ∑ h ∈ Hset,
            ((D : ℝ) * (M₁ : ℝ) * ((2 : ℝ) ^ (h.natAbs.factorization 2) / (2 : ℝ) ^ lam) +
              (2 * (D : ℝ) * (lam : ℝ) + (M₁ : ℝ) + 2 * (2 : ℝ) ^ lam * (lam : ℝ))) :=
          Finset.sum_le_sum hterm_exp
      _ = (D : ℝ) * (M₁ : ℝ) * ((∑ h ∈ Hset, (2 : ℝ) ^ (h.natAbs.factorization 2)) / (2 : ℝ) ^ lam) +
            (Hset.card : ℝ) * (2 * (D : ℝ) * (lam : ℝ) + (M₁ : ℝ) + 2 * (2 : ℝ) ^ lam * (lam : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_div, ← Finset.mul_sum]
      _ ≤ (D : ℝ) * (M₁ : ℝ) * (((τ - 1 : ℕ) : ℝ) * (J : ℝ) / (2 : ℝ) ^ lam) +
            (2 * (J : ℝ)) * (2 * (D : ℝ) * (lam : ℝ) + (M₁ : ℝ) + 2 * (2 : ℝ) ^ lam * (lam : ℝ)) := by
          rw [hsum_v2]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcardH (by positivity))
  have hDM_eq : (2 : ℝ) ^ m * (M₁ : ℝ) = (D : ℝ) * (M₁ : ℝ) := by simp [D]
  rw [hDM_eq]
  have hcomb : ((D : ℝ) * (M₁ : ℝ))⁻¹ *
      ∑ d ∈ Finset.Ico D (2 * D),
        ((((Finset.range M₁).filter (fun r : ℕ =>
          distInt (((r : ℝ) * (d : ℝ) + (a d : ℝ)) / (2 : ℝ) ^ lam) ≤ (2 : ℝ) ^ (-(τ : ℤ)))).card : ℕ) : ℝ)
      ≤ Real.pi ^ 2 / (4 * (J : ℝ)) +
        Real.pi ^ 2 * ((τ - 1 : ℕ) : ℝ) / (4 * (2 : ℝ) ^ lam) +
        Real.pi ^ 2 / (2 * (D : ℝ)) +
        Real.pi ^ 2 * (lam : ℝ) / (M₁ : ℝ) +
        Real.pi ^ 2 * (lam : ℝ) * (2 : ℝ) ^ lam / ((D : ℝ) * (M₁ : ℝ)) := by
    have h1 := hdouble.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hHsum_bound) (by positivity))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ((D : ℝ) * (M₁ : ℝ))⁻¹)
    have hrhs_eq :
        ((D : ℝ) * (M₁ : ℝ))⁻¹ *
          (Real.pi ^ 2 / (4 * (J : ℝ)) *
            ((D : ℝ) * (M₁ : ℝ) +
              ((D : ℝ) * (M₁ : ℝ) * (((τ - 1 : ℕ) : ℝ) * (J : ℝ) / (2 : ℝ) ^ lam) +
                2 * (J : ℝ) * (2 * (D : ℝ) * (lam : ℝ) + (M₁ : ℝ) + 2 * (2 : ℝ) ^ lam * (lam : ℝ))))) =
        Real.pi ^ 2 / (4 * (J : ℝ)) +
          Real.pi ^ 2 * ((τ - 1 : ℕ) : ℝ) / (4 * (2 : ℝ) ^ lam) +
          Real.pi ^ 2 / (2 * (D : ℝ)) +
          Real.pi ^ 2 * (lam : ℝ) / (M₁ : ℝ) +
          Real.pi ^ 2 * (lam : ℝ) * (2 : ℝ) ^ lam / ((D : ℝ) * (M₁ : ℝ)) := by
      field_simp [hDpos.ne', hM₁pos.ne', hJpos.ne', (by positivity : (2 : ℝ) ^ lam ≠ 0)]
      ring
    linarith
  have ht1 : Real.pi ^ 2 / (4 * (J : ℝ)) ≤ 5 / (2 : ℝ) ^ τ := by
    rw [show 4 * (J : ℝ) = 2 * (2 * (J : ℝ)) by ring, h2J_eq]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hpi2_le10, (by positivity : (0 : ℝ) < (2 : ℝ) ^ τ)]
  have ht2 : Real.pi ^ 2 * ((τ - 1 : ℕ) : ℝ) / (4 * (2 : ℝ) ^ lam) ≤ 5 * (τ : ℝ) / (2 : ℝ) ^ lam := by
    have hτle : ((τ - 1 : ℕ) : ℝ) ≤ (τ : ℝ) := by exact_mod_cast Nat.sub_le τ 1
    have hnum : Real.pi ^ 2 * ((τ - 1 : ℕ) : ℝ) ≤ 10 * (τ : ℝ) :=
      mul_le_mul hpi2_le10 hτle (by positivity) (by norm_num)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hnum, (by positivity : (0 : ℝ) < (2 : ℝ) ^ lam)]
  have ht3 : Real.pi ^ 2 / (2 * (D : ℝ)) ≤ 5 / (2 : ℝ) ^ m := by
    have hDeq : (D : ℝ) = (2 : ℝ) ^ m := by simp [D]
    rw [hDeq, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hpi2_le10, (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
  have ht4 : Real.pi ^ 2 * (lam : ℝ) / (M₁ : ℝ) ≤ 10 * (lam : ℝ) / (M₁ : ℝ) := by
    apply div_le_div_of_nonneg_right _ hM₁pos.le
    nlinarith [hpi2_le10]
  have ht5 : Real.pi ^ 2 * (lam : ℝ) * (2 : ℝ) ^ lam / ((D : ℝ) * (M₁ : ℝ)) ≤
      10 * (lam : ℝ) * (2 : ℝ) ^ lam / (2 : ℝ) ^ L := by
    calc Real.pi ^ 2 * (lam : ℝ) * (2 : ℝ) ^ lam / ((D : ℝ) * (M₁ : ℝ))
        ≤ 10 * (lam : ℝ) * (2 : ℝ) ^ lam / ((D : ℝ) * (M₁ : ℝ)) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith [hpi2_le10, (by positivity : (0 : ℝ) ≤ (lam : ℝ) * (2 : ℝ) ^ lam)]
      _ ≤ 10 * (lam : ℝ) * (2 : ℝ) ^ lam / (2 : ℝ) ^ L :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hDM_le
  change ((D : ℝ) * (M₁ : ℝ))⁻¹ * ∑ d ∈ Finset.Ico D (2 * D),
      ((((Finset.range M₁).filter (fun r : ℕ =>
        distInt (((r : ℝ) * (d : ℝ) + (a d : ℝ)) / (2 : ℝ) ^ lam) ≤ (2 : ℝ) ^ (-(τ : ℤ)))).card : ℕ) : ℝ) ≤ _
  linarith

/-! ## Axiom audit -/

#print axioms fejer_eq_sum_ee
#print axioms fejer_ge_of_distInt_le
#print axioms layer_count_bound

end DigitSums.D2Gem3aLayer
