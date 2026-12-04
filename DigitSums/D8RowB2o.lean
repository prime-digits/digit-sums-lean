import Mathlib
import DigitSums.D8RowB2n

/-!
# D8 Row 3 (L007): Unconditional proof of `D8RowB2e.Lemma17m` (D2 Lemma `lem:gem3a2-layer`)

Proves `D8RowB2e.Lemma17m` (the averaged boundary-layer bound of Paper D2, Lemma `lem:gem3a2-layer`,
quoted in D8 §6.1 as [IIa, Lemma 17m]) unconditionally from first principles using the Fejér
kernel `F_J(t) = J⁻¹ ‖∑_{j < J} e(jt)‖²` with `J = 2^{τ - 1}`, geometric-sum bounds
(`D8Analytic5.norm_sum_Ico_eC_le`), period splitting by powers of `2`, and the 2-adic valuation sum
`∑_{1 ≤ h < 2^m} 2^{v₂(h)} = m · 2^{m - 1}`.

Combining `lemma17m` with `D8RowB2n.inputV_of_lemma17m` and `D8RowB2n.thmBsup_of_lemma17m`
discharges `D8RowB2b.InputV` and Row 3 (`D8RowB2.ThmBsup 1`) unconditionally.
-/

set_option autoImplicit false

namespace DigitSums.D8RowB2o

open Finset DigitSums.ClassicalIneq DigitSums.D8RowB2e DigitSums.D8RowB2b DigitSums.D8RowB2

/-! ## Part 1: Fejér kernel identity and lower bound -/

/-- The Fejér kernel `F_J(t) = J⁻¹ ‖∑_{j < J} e(j t)‖²`. -/
noncomputable def fejerKernel (J : ℕ) (t : ℝ) : ℝ :=
  (1 / (J : ℝ)) * ‖∑ j ∈ range J, eC ((j : ℝ) * t)‖ ^ 2

lemma fejerKernel_nonneg (J : ℕ) (t : ℝ) : 0 ≤ fejerKernel J t := by
  unfold fejerKernel; positivity

lemma eC_mul_nat (n : ℕ) (x : ℝ) : eC ((n : ℝ) * x) = (eC x) ^ n := by
  induction n with
  | zero => simp [eC]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, eC_add, ih, pow_succ]

lemma norm_eC_sub_one (x : ℝ) : ‖eC x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have h1 : eC x - 1 = eC (x / 2) * (eC (x / 2) - eC (-(x / 2))) := by
    rw [mul_sub, ← eC_add, ← eC_add]
    have ha : x / 2 + x / 2 = x := by ring
    have hb : x / 2 + -(x / 2) = 0 := by ring
    rw [ha, hb, eC_zero]
  have h2 : eC (x / 2) - eC (-(x / 2)) = (2 : ℂ) * Complex.I * (Real.sin (Real.pi * x) : ℂ) := by
    unfold eC
    rw [Complex.ofReal_sin, Complex.sin]
    have ha : (2 : ℂ) * ↑Real.pi * Complex.I * ↑(x / 2) = ↑(Real.pi * x) * Complex.I := by
      push_cast; ring
    have hb : (2 : ℂ) * ↑Real.pi * Complex.I * ↑(-(x / 2)) = -(↑(Real.pi * x) * Complex.I) := by
      push_cast; ring
    rw [ha, hb]
    ring_nf; rw [Complex.I_sq]; ring
  rw [h1, h2, norm_mul, norm_eC, one_mul, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

lemma abs_sin_eq_sin_abs {y : ℝ} (hy : |y| ≤ Real.pi / 2) :
    |Real.sin y| = Real.sin |y| := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases le_or_gt 0 y with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [abs_of_nonneg h]))]
  · have hny : 0 ≤ -y := by linarith
    have hny_le : -y ≤ Real.pi := by linarith [abs_of_neg h]
    rw [abs_of_neg h, show Real.sin y = -Real.sin (-y) by rw [Real.sin_neg, neg_neg], abs_neg,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hny hny_le)]

lemma fejerKernel_ge_of_dn_le {J : ℕ} (hJ : 1 ≤ J) {t : ℝ}
    (ht : dn t ≤ 1 / (2 * (J : ℝ))) :
    4 * (J : ℝ) / Real.pi ^ 2 ≤ fejerKernel J t := by
  have hJr : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_pos : (0 : ℝ) < Real.pi := by linarith
  set n0 : ℤ := round t
  set δ : ℝ := t - (n0 : ℝ)
  have hδ_abs : |δ| = dn t := by simp only [dn, δ, n0]
  have hsum_eq : ∑ j ∈ range J, eC ((j : ℝ) * t) = ∑ j ∈ range J, eC ((j : ℝ) * δ) := by
    apply sum_congr rfl; intro j _
    have harg : (j : ℝ) * t = (j : ℝ) * δ + (((j : ℤ) * n0 : ℤ) : ℝ) := by
      simp only [δ]; push_cast; ring
    rw [harg, eC_add, eC_intCast, mul_one]
  unfold fejerKernel
  rw [hsum_eq]
  by_cases hδ0 : δ = 0
  · rw [hδ0]
    simp only [mul_zero, eC_zero, sum_const, card_range, nsmul_eq_mul, mul_one,
      Complex.norm_natCast]
    have h1 : (1 / (J : ℝ)) * (J : ℝ) ^ 2 = (J : ℝ) := by field_simp
    have hpi2 : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
    rw [h1, div_le_iff₀ (by positivity)]
    nlinarith
  · have hδ_pos : 0 < |δ| := abs_pos.2 hδ0
    have hδ_le : |δ| ≤ 1 / (2 * (J : ℝ)) := by rwa [hδ_abs]
    have hπJδ_le : Real.pi * (J : ℝ) * |δ| ≤ Real.pi / 2 := by
      have h1 : (J : ℝ) * |δ| ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_left hδ_le hJr.le
        have h2 : (J : ℝ) * (1 / (2 * (J : ℝ))) = 1 / 2 := by field_simp
        linarith
      nlinarith
    have hπδ_le : Real.pi * |δ| ≤ Real.pi / 2 := by
      have h1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
      calc Real.pi * |δ| = Real.pi * 1 * |δ| := by ring
        _ ≤ Real.pi * (J : ℝ) * |δ| := by gcongr
        _ ≤ Real.pi / 2 := hπJδ_le
    have hsin_num : 2 * (J : ℝ) * |δ| ≤ |Real.sin (Real.pi * ((J : ℝ) * δ))| := by
      have habs1 : |Real.pi * ((J : ℝ) * δ)| = Real.pi * (J : ℝ) * |δ| := by
        rw [abs_mul, abs_mul, abs_of_pos hpi_pos, abs_of_pos hJr, mul_assoc]
      rw [abs_sin_eq_sin_abs (by linarith), habs1]
      have hml := Real.mul_le_sin (by positivity : (0 : ℝ) ≤ Real.pi * (J : ℝ) * |δ|) hπJδ_le
      have h2 : 2 / Real.pi * (Real.pi * (J : ℝ) * |δ|) = 2 * (J : ℝ) * |δ| := by field_simp
      linarith
    have hsin_den_le : |Real.sin (Real.pi * δ)| ≤ Real.pi * |δ| := by
      have habs1 : |Real.pi * δ| = Real.pi * |δ| := by rw [abs_mul, abs_of_pos hpi_pos]
      rw [abs_sin_eq_sin_abs (by linarith), habs1]
      exact Real.sin_le (by positivity)
    have hgeom : (∑ j ∈ range J, eC ((j : ℝ) * δ)) * (eC δ - 1) = eC ((J : ℝ) * δ) - 1 := by
      simp_rw [eC_mul_nat]
      exact geom_sum_mul (eC δ) J
    have hnorm_eq : ‖∑ j ∈ range J, eC ((j : ℝ) * δ)‖ * (2 * |Real.sin (Real.pi * δ)|) =
        2 * |Real.sin (Real.pi * ((J : ℝ) * δ))| := by
      have := congrArg norm hgeom
      rw [norm_mul, norm_eC_sub_one, norm_eC_sub_one] at this
      exact this
    have hnorm_ge : 2 * (J : ℝ) / Real.pi ≤ ‖∑ j ∈ range J, eC ((j : ℝ) * δ)‖ := by
      rw [div_le_iff₀ hpi_pos]
      have h1 : 2 * (2 * (J : ℝ) * |δ|) ≤ ‖∑ j ∈ range J, eC ((j : ℝ) * δ)‖ * (2 * (Real.pi * |δ|)) := by
        calc 2 * (2 * (J : ℝ) * |δ|)
            ≤ 2 * |Real.sin (Real.pi * ((J : ℝ) * δ))| := by linarith
          _ = ‖∑ j ∈ range J, eC ((j : ℝ) * δ)‖ * (2 * |Real.sin (Real.pi * δ)|) := hnorm_eq.symm
          _ ≤ ‖∑ j ∈ range J, eC ((j : ℝ) * δ)‖ * (2 * (Real.pi * |δ|)) :=
              mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      have h2 : (2 * (J : ℝ)) * (2 * |δ|) ≤ (‖∑ j ∈ range J, eC ((j : ℝ) * δ)‖ * Real.pi) * (2 * |δ|) := by
        linarith
      exact le_of_mul_le_mul_right h2 (by positivity)
    have hsq : (2 * (J : ℝ) / Real.pi) ^ 2 ≤ ‖∑ j ∈ range J, eC ((j : ℝ) * δ)‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hnorm_ge 2
    calc 4 * (J : ℝ) / Real.pi ^ 2
        = (1 / (J : ℝ)) * (2 * (J : ℝ) / Real.pi) ^ 2 := by field_simp; ring
      _ ≤ (1 / (J : ℝ)) * ‖∑ j ∈ range J, eC ((j : ℝ) * δ)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)

/-- Fourier expansion of the Fejér kernel:
`F_J(t) = Re (∑_{h ∈ (-J, J)} (1 - |h|/J) e(h t))`. -/
lemma fejerKernel_eq_re_sum {J : ℕ} (hJ : 1 ≤ J) (t : ℝ) :
    fejerKernel J t =
      (∑ h ∈ Ioo (-(J : ℤ)) (J : ℤ),
        (((1 - (|h| : ℝ) / (J : ℝ) : ℝ) : ℂ) * eC ((h : ℝ) * t))).re := by
  have hJr : (J : ℝ) ≠ 0 := by exact_mod_cast (show J ≠ 0 by omega)
  set S : ℂ := ∑ j ∈ range J, eC ((j : ℝ) * t)
  have hnorm_sq : (‖S‖ ^ 2 : ℝ) = (S * (starRingEnd ℂ) S).re := by
    have h1 := (Complex.mul_conj' S).symm
    have := congrArg Complex.re h1
    simpa [sq] using this
  have hprod : S * (starRingEnd ℂ) S =
      ∑ j₁ ∈ range J, ∑ j₂ ∈ range J, eC ((((j₁ : ℤ) - (j₂ : ℤ) : ℤ) : ℝ) * t) := by
    simp only [S, map_sum]
    rw [sum_mul]
    apply sum_congr rfl; intro j₁ _
    rw [mul_sum]
    apply sum_congr rfl; intro j₂ _
    rw [D8RowB2e.conj_eC, ← eC_add]
    congr 1; push_cast; ring
  have hgroup : (∑ j₁ ∈ range J, ∑ j₂ ∈ range J, eC ((((j₁ : ℤ) - (j₂ : ℤ) : ℤ) : ℝ) * t)) =
      ∑ h ∈ Ioo (-(J : ℤ)) (J : ℤ), ((((J : ℝ) - (|h| : ℝ) : ℝ) : ℂ) * eC ((h : ℝ) * t)) := by
    rw [← sum_product']
    have hmap : ∀ p ∈ range J ×ˢ range J, (p.1 : ℤ) - (p.2 : ℤ) ∈ Ioo (-(J : ℤ)) (J : ℤ) := by
      intro p hp
      simp only [mem_product, mem_range] at hp
      simp only [mem_Ioo]; omega
    rw [← sum_fiberwise_of_maps_to hmap]
    apply sum_congr rfl; intro h hh
    have hh' := mem_Ioo.1 hh
    have hconst : ∑ p ∈ (range J ×ˢ range J).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h),
        eC ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * t) =
        (((range J ×ˢ range J).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)).card : ℂ) * eC ((h : ℝ) * t) := by
      calc _ = ∑ _p ∈ (range J ×ˢ range J).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h), eC ((h : ℝ) * t) := by
              apply sum_congr rfl; intro p hp; rw [(mem_filter.1 hp).2]
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    rw [hconst]
    congr 1
    have hcard : (((range J ×ˢ range J).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)).card : ℝ) =
        (J : ℝ) - (|h| : ℝ) := by
      by_cases hnn : 0 ≤ h
      · set k : ℕ := h.toNat
        have hk : (k : ℤ) = h := Int.toNat_of_nonneg hnn
        have hkJ : k < J := by omega
        have hbij : ((range J ×ˢ range J).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)).card =
            (range (J - k)).card := by
          refine card_nbij' (fun p => p.2) (fun j => (j + k, j)) ?_ ?_ ?_ ?_
          · intro p hp
            simp only [mem_coe, mem_filter, mem_product, mem_range] at hp ⊢; omega
          · intro j hj
            simp only [mem_coe, mem_filter, mem_product, mem_range] at hj ⊢; omega
          · intro p hp
            simp only [mem_coe, mem_filter, mem_product, mem_range] at hp
            ext <;> dsimp <;> omega
          · intro j _; rfl
        rw [hbij, card_range, Nat.cast_sub hkJ.le, abs_of_nonneg (by exact_mod_cast hnn)]
        have : (k : ℝ) = (h : ℝ) := by exact_mod_cast hk
        linarith
      · push Not at hnn
        set k : ℕ := (-h).toNat
        have hk : (k : ℤ) = -h := Int.toNat_of_nonneg (by omega)
        have hkJ : k < J := by omega
        have hbij : ((range J ×ˢ range J).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)).card =
            (range (J - k)).card := by
          refine card_nbij' (fun p => p.1) (fun j => (j, j + k)) ?_ ?_ ?_ ?_
          · intro p hp
            simp only [mem_coe, mem_filter, mem_product, mem_range] at hp ⊢; omega
          · intro j hj
            simp only [mem_coe, mem_filter, mem_product, mem_range] at hj ⊢; omega
          · intro p hp
            simp only [mem_coe, mem_filter, mem_product, mem_range] at hp
            ext <;> dsimp <;> omega
          · intro j _; rfl
        rw [hbij, card_range, Nat.cast_sub hkJ.le, abs_of_neg (by exact_mod_cast hnn)]
        have : (k : ℝ) = -(h : ℝ) := by exact_mod_cast hk
        linarith
    exact_mod_cast hcard
  unfold fejerKernel
  rw [hnorm_sq, hprod, hgroup]
  have hscale : (1 / (J : ℝ)) * (∑ h ∈ Ioo (-(J : ℤ)) (J : ℤ),
      ((((J : ℝ) - (|h| : ℝ) : ℝ) : ℂ) * eC ((h : ℝ) * t))).re =
      ((1 / (J : ℂ)) * ∑ h ∈ Ioo (-(J : ℤ)) (J : ℤ),
      ((((J : ℝ) - (|h| : ℝ) : ℝ) : ℂ) * eC ((h : ℝ) * t))).re := by
    have : (1 / (J : ℂ)) = (((1 / (J : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul]
  rw [hscale, mul_sum]
  congr 1
  apply sum_congr rfl; intro h _
  rw [← mul_assoc]
  congr 1
  have : (1 / (J : ℂ)) * (((J : ℝ) - (|h| : ℝ) : ℝ) : ℂ) =
      (((1 / (J : ℝ)) * ((J : ℝ) - (|h| : ℝ)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [this]
  congr 1; field_simp

/-! ## Part 2: Period sum of `min(M1, (2‖h'd/Q‖)⁻¹)` and 2-adic valuation identity -/

lemma dn_nonneg' (θ : ℝ) : 0 ≤ dn θ := abs_nonneg _

lemma dn_le_abs_sub_int (x : ℝ) (z : ℤ) : dn x ≤ |x - (z : ℝ)| := by
  unfold dn
  by_contra hlt
  push Not at hlt
  have h1 : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
  have hdiff : |(round x : ℝ) - (z : ℝ)| < 1 := by
    calc |(round x : ℝ) - (z : ℝ)|
        = |((x - (z : ℝ)) - (x - (round x : ℝ)))| := by congr 1; ring
      _ ≤ |x - (z : ℝ)| + |x - (round x : ℝ)| := abs_sub _ _
      _ < 1 := by linarith
  have hcast : |((round x - z : ℤ) : ℝ)| < 1 := by push_cast; exact hdiff
  have hz_eq : round x = z := by
    by_contra hne
    have hge : (1 : ℤ) ≤ |round x - z| := Int.one_le_abs (sub_ne_zero.2 hne)
    have hgeR : (1 : ℝ) ≤ |((round x - z : ℤ) : ℝ)| := by exact_mod_cast hge
    linarith
  rw [hz_eq] at hlt
  exact lt_irrefl _ hlt

lemma dn_neg (x : ℝ) : dn (-x) = dn x := by
  have ha : dn (-x) ≤ dn x := by
    have h1 := dn_le_abs_sub_int (-x) (-round x)
    have heq : |-x - ((-round x : ℤ) : ℝ)| = |x - (round x : ℝ)| := by
      push_cast; rw [show -x - -(round x : ℝ) = -(x - (round x : ℝ)) by ring, abs_neg]
    exact h1.trans_eq heq
  have hb : dn x ≤ dn (-x) := by
    have h1 := dn_le_abs_sub_int x (-round (-x))
    have heq : |x - ((-round (-x) : ℤ) : ℝ)| = |-x - (round (-x) : ℝ)| := by
      push_cast; rw [show x - -(round (-x) : ℝ) = -(-x - (round (-x) : ℝ)) by ring, abs_neg]
    exact h1.trans_eq heq
  linarith

lemma dn_add_int (x : ℝ) (z : ℤ) : dn (x + z) = dn x := by
  have ha : dn (x + z) ≤ dn x := by
    have h1 := dn_le_abs_sub_int (x + z) (round x + z)
    have heq : |x + (z : ℝ) - ((round x + z : ℤ) : ℝ)| = |x - (round x : ℝ)| := by
      push_cast; congr 1; ring
    exact h1.trans_eq heq
  have hb : dn x ≤ dn (x + z) := by
    have h1 := dn_le_abs_sub_int x (round (x + z) - z)
    have heq : |x - ((round (x + z) - z : ℤ) : ℝ)| = |x + (z : ℝ) - (round (x + z) : ℝ)| := by
      push_cast; congr 1; ring
    exact h1.trans_eq heq
  linarith

/-- Upper bound for `‖∑_{m < M1} e(m θ)‖`, safe even when `dn θ = 0`. -/
noncomputable def geomBound (M1 : ℕ) (θ : ℝ) : ℝ :=
  if dn θ = 0 then (M1 : ℝ) else min (M1 : ℝ) (1 / (2 * dn θ))

lemma geomBound_nonneg (M1 : ℕ) (θ : ℝ) : 0 ≤ geomBound M1 θ := by
  unfold geomBound; split_ifs with h
  · positivity
  · have hdn : 0 < dn θ := lt_of_le_of_ne (dn_nonneg' θ) (Ne.symm h)
    exact le_min (Nat.cast_nonneg M1) (by positivity)

lemma norm_sum_range_eC_le_geomBound (M1 : ℕ) (θ : ℝ) :
    ‖∑ m ∈ range M1, eC ((m : ℝ) * θ)‖ ≤ geomBound M1 θ := by
  have htriv : ‖∑ m ∈ range M1, eC ((m : ℝ) * θ)‖ ≤ (M1 : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_eC]
  unfold geomBound; split_ifs with h
  · exact htriv
  · have hdn : 0 < dn θ := lt_of_le_of_ne (dn_nonneg' θ) (Ne.symm h)
    refine le_min htriv ?_
    have h1 := D8Analytic5.norm_sum_Ico_eC_le θ hdn 0 M1
    rwa [zero_add, ← range_eq_Ico] at h1

lemma geomBound_neg (M1 : ℕ) (θ : ℝ) : geomBound M1 (-θ) = geomBound M1 θ := by
  unfold geomBound; rw [dn_neg]

lemma dn_div_nat_ge {Q c : ℕ} (hQ : 2 ≤ Q) (hc1 : 1 ≤ c) (hcQ : c < Q) :
    ((min c (Q - c) : ℕ) : ℝ) / (Q : ℝ) ≤ dn ((c : ℝ) / (Q : ℝ)) := by
  have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  unfold dn
  set z : ℤ := round ((c : ℝ) / (Q : ℝ))
  have hc0 : (0 : ℝ) < (c : ℝ) / (Q : ℝ) := by positivity
  have hc1' : (c : ℝ) / (Q : ℝ) < 1 := (div_lt_one hQr).2 (by exact_mod_cast hcQ)
  by_cases hz0 : z ≤ 0
  · have hzR : (z : ℝ) ≤ 0 := by exact_mod_cast hz0
    have habs : |(c : ℝ) / (Q : ℝ) - (z : ℝ)| = (c : ℝ) / (Q : ℝ) - (z : ℝ) :=
      abs_of_nonneg (by linarith)
    rw [habs]
    have hmin : ((min c (Q - c) : ℕ) : ℝ) / (Q : ℝ) ≤ (c : ℝ) / (Q : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.min_le_left c (Q - c)) hQr.le
    linarith
  · have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
    have habs : |(c : ℝ) / (Q : ℝ) - (z : ℝ)| = (z : ℝ) - (c : ℝ) / (Q : ℝ) := by
      rw [abs_of_neg (by linarith)]; ring
    rw [habs]
    have hmin : ((min c (Q - c) : ℕ) : ℝ) / (Q : ℝ) ≤ ((Q - c : ℕ) : ℝ) / (Q : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.min_le_right c (Q - c)) hQr.le
    have hsub : ((Q - c : ℕ) : ℝ) / (Q : ℝ) = 1 - (c : ℝ) / (Q : ℝ) := by
      rw [Nat.cast_sub hcQ.le]; field_simp
    linarith

/-- Sum of `geomBound M1 (h' * d / Q)` over one complete period `d ∈ range Q` for odd `h'`
and `Q = 2^q` (`q ≥ 2`, `q ≤ lam`, `lam ≥ 9`). -/
lemma sum_geomBound_period {M1 q lam h' : ℕ} (hq : 2 ≤ q) (hqlam : q ≤ lam) (hlam9 : 9 ≤ lam)
    (hh' : Odd h') :
    ∑ d ∈ range (2 ^ q), geomBound M1 ((h' : ℝ) * (d : ℝ) / (2 : ℝ) ^ q) ≤
      (M1 : ℝ) + (2 : ℝ) ^ q * (lam : ℝ) := by
  set Q := 2 ^ q
  have hQ2 : 2 ≤ Q := le_trans (by norm_num : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hq)
  have hQpos : 0 < Q := by omega
  have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
  have hcop : Nat.Coprime h' Q := Nat.Coprime.pow_right q (Nat.coprime_two_right.2 hh')
  have hperm : ∑ d ∈ range Q, geomBound M1 ((h' : ℝ) * (d : ℝ) / (Q : ℝ)) =
      ∑ c ∈ range Q, geomBound M1 ((c : ℝ) / (Q : ℝ)) := by
    have hinj : ∀ d₁ ∈ range Q, ∀ d₂ ∈ range Q, (h' * d₁) % Q = (h' * d₂) % Q → d₁ = d₂ := by
      intro d₁ hd₁ d₂ hd₂ heq
      rcases le_total d₂ d₁ with hle | hle
      · have hdvd : Q ∣ h' * (d₁ - d₂) := by
          rw [Nat.mul_sub_left_distrib]
          have hdvd' : (Q : ℤ) ∣ (h' * d₁ : ℕ) - (h' * d₂ : ℕ) :=
            Int.ModEq.dvd (by exact_mod_cast heq.symm)
          rw [← Nat.cast_sub (Nat.mul_le_mul_left h' hle)] at hdvd'
          exact_mod_cast hdvd'
        have hdvd2 : Q ∣ d₁ - d₂ := hcop.symm.dvd_of_dvd_mul_left hdvd
        have hlt : d₁ - d₂ < Q := by have := mem_range.1 hd₁; omega
        have : d₁ - d₂ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 hlt
        omega
      · have hdvd : Q ∣ h' * (d₂ - d₁) := by
          rw [Nat.mul_sub_left_distrib]
          have hdvd' : (Q : ℤ) ∣ (h' * d₂ : ℕ) - (h' * d₁ : ℕ) :=
            Int.ModEq.dvd (by exact_mod_cast heq)
          rw [← Nat.cast_sub (Nat.mul_le_mul_left h' hle)] at hdvd'
          exact_mod_cast hdvd'
        have hdvd2 : Q ∣ d₂ - d₁ := hcop.symm.dvd_of_dvd_mul_left hdvd
        have hlt : d₂ - d₁ < Q := by have := mem_range.1 hd₂; omega
        have : d₂ - d₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 hlt
        omega
    have himg : (range Q).image (fun d => (h' * d) % Q) = range Q := by
      apply eq_of_subset_of_card_le
      · intro c hc; rcases mem_image.1 hc with ⟨d, _, rfl⟩; exact mem_range.2 (Nat.mod_lt _ hQpos)
      · rw [card_image_of_injOn (fun d₁ hd₁ d₂ hd₂ heq => hinj d₁ hd₁ d₂ hd₂ heq)]
    refine sum_bij (fun d _ => (h' * d) % Q) (fun d _ => mem_range.2 (Nat.mod_lt _ hQpos))
      (fun d₁ hd₁ d₂ hd₂ heq => hinj d₁ hd₁ d₂ hd₂ heq)
      (fun c hc => by
        have : c ∈ (range Q).image (fun d => (h' * d) % Q) := himg.symm ▸ hc
        rcases mem_image.1 this with ⟨d, hd, rfl⟩
        exact ⟨d, hd, rfl⟩) ?_
    intro d _
    have hdiv := Nat.div_add_mod (h' * d) Q
    have harg : (h' : ℝ) * (d : ℝ) / (Q : ℝ) =
        (((h' * d) % Q : ℕ) : ℝ) / (Q : ℝ) + ((h' * d / Q : ℕ) : ℤ) := by
      have h1 : (h' : ℝ) * (d : ℝ) = (Q : ℝ) * ((h' * d / Q : ℕ) : ℝ) + (((h' * d) % Q : ℕ) : ℝ) := by
        exact_mod_cast hdiv.symm
      rw [Int.cast_natCast, h1]; field_simp; ring
    unfold geomBound
    rw [harg, dn_add_int]
  rw [show (2 : ℝ) ^ q = (Q : ℝ) by simp [Q], hperm]
  have hsplit : ∑ c ∈ range Q, geomBound M1 ((c : ℝ) / (Q : ℝ)) =
      geomBound M1 0 + ∑ c ∈ Ico 1 Q, geomBound M1 ((c : ℝ) / (Q : ℝ)) := by
    have h1 : range Q = insert 0 (Ico 1 Q) := by
      ext c; simp only [mem_range, mem_insert, mem_Ico]; omega
    rw [h1, sum_insert (by simp), Nat.cast_zero, zero_div]
  rw [hsplit]
  have hc0 : geomBound M1 0 = (M1 : ℝ) := by
    unfold geomBound
    have : dn 0 = 0 := by simp [dn]
    rw [if_pos this]
  rw [hc0]
  gcongr
  have hterm : ∀ c ∈ Ico 1 Q, geomBound M1 ((c : ℝ) / (Q : ℝ)) ≤
      (Q : ℝ) / (2 * ((min c (Q - c) : ℕ) : ℝ)) := by
    intro c hc
    have hc1 : 1 ≤ c := (mem_Ico.1 hc).1
    have hcQ : c < Q := (mem_Ico.1 hc).2
    have hmin_pos : (0 : ℝ) < ((min c (Q - c) : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < min c (Q - c) by omega)
    have hdn_ge := dn_div_nat_ge hQ2 hc1 hcQ
    have hdn_pos : 0 < dn ((c : ℝ) / (Q : ℝ)) := lt_of_lt_of_le (by positivity) hdn_ge
    unfold geomBound
    rw [if_neg hdn_pos.ne']
    refine (min_le_right _ _).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : ((min c (Q - c) : ℕ) : ℝ) ≤ dn ((c : ℝ) / (Q : ℝ)) * (Q : ℝ) := by
      rwa [div_le_iff₀ hQr] at hdn_ge
    linarith
  have hhalf : Q / 2 = 2 ^ (q - 1) := by
    simp only [Q]
    conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ]
    omega
  have hsum_sym : ∑ c ∈ Ico 1 Q, (Q : ℝ) / (2 * ((min c (Q - c) : ℕ) : ℝ)) ≤
      (Q : ℝ) * ∑ c ∈ Icc 1 (Q / 2), (1 : ℝ) / (c : ℝ) := by
    have hU : Ico 1 Q = Icc 1 (Q / 2) ∪ Ioo (Q / 2) Q := by
      ext c; simp only [mem_Ico, mem_union, mem_Icc, mem_Ioo]; omega
    have hD : Disjoint (Icc 1 (Q / 2)) (Ioo (Q / 2) Q) := by
      rw [disjoint_left]; intro c h1 h2; simp only [mem_Icc, mem_Ioo] at h1 h2; omega
    rw [hU, sum_union hD]
    have hpart1 : ∑ c ∈ Icc 1 (Q / 2), (Q : ℝ) / (2 * ((min c (Q - c) : ℕ) : ℝ)) =
        (Q : ℝ) / 2 * ∑ c ∈ Icc 1 (Q / 2), (1 : ℝ) / (c : ℝ) := by
      rw [mul_sum]; apply sum_congr rfl; intro c hc
      have hmin : min c (Q - c) = c := min_eq_left (by have := mem_Icc.1 hc; omega)
      rw [hmin]; ring
    have hpart2 : ∑ c ∈ Ioo (Q / 2) Q, (Q : ℝ) / (2 * ((min c (Q - c) : ℕ) : ℝ)) ≤
        (Q : ℝ) / 2 * ∑ c ∈ Icc 1 (Q / 2), (1 : ℝ) / (c : ℝ) := by
      have hsub : ∑ c ∈ Ioo (Q / 2) Q, (Q : ℝ) / (2 * ((min c (Q - c) : ℕ) : ℝ)) =
          ∑ k ∈ Ico 1 (Q - Q / 2), (Q : ℝ) / (2 * (k : ℝ)) := by
        refine sum_bij (fun c _ => Q - c)
          (fun c hc => by simp only [mem_Ioo, mem_Ico] at hc ⊢; omega)
          (fun c₁ hc₁ c₂ hc₂ heq => by simp only [mem_Ioo] at hc₁ hc₂; omega)
          (fun k hk => ⟨Q - k, by simp only [mem_Ico, mem_Ioo] at hk ⊢; omega, by simp only [mem_Ico] at hk; omega⟩) ?_
        intro c hc
        have hmin : min c (Q - c) = Q - c := min_eq_right (by have := mem_Ioo.1 hc; omega)
        rw [hmin]
      rw [hsub]
      have hinc : Ico 1 (Q - Q / 2) ⊆ Icc 1 (Q / 2) := by
        intro k hk; simp only [mem_Ico, mem_Icc] at hk ⊢; omega
      calc ∑ k ∈ Ico 1 (Q - Q / 2), (Q : ℝ) / (2 * (k : ℝ))
          ≤ ∑ k ∈ Icc 1 (Q / 2), (Q : ℝ) / (2 * (k : ℝ)) :=
            sum_le_sum_of_subset_of_nonneg hinc (fun _ _ _ => by positivity)
        _ = (Q : ℝ) / 2 * ∑ k ∈ Icc 1 (Q / 2), (1 : ℝ) / (k : ℝ) := by
            rw [mul_sum]; apply sum_congr rfl; intro k _; ring
    linarith
  have hharm : ∑ c ∈ Icc 1 (Q / 2), (1 : ℝ) / (c : ℝ) ≤ (lam : ℝ) := by
    have h1 : ∑ c ∈ Icc 1 (Q / 2), (1 : ℝ) / (c : ℝ) = (harmonic (Q / 2) : ℝ) := by
      rw [harmonic_eq_sum_Icc]; push_cast; apply sum_congr rfl; intro c _; simp
    rw [h1]
    have h2 : (harmonic (Q / 2) : ℝ) ≤ 1 + Real.log ((Q / 2 : ℕ) : ℝ) := harmonic_le_one_add_log (Q / 2)
    have h3 : Real.log ((Q / 2 : ℕ) : ℝ) ≤ ((lam - 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [hhalf, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      have : ((q - 1 : ℕ) : ℝ) ≤ ((lam - 1 : ℕ) : ℝ) := by exact_mod_cast (show q - 1 ≤ lam - 1 by omega)
      exact mul_le_mul_of_nonneg_right this (Real.log_nonneg (by norm_num))
    have hlog2 : Real.log 2 ≤ 0.7 := (Real.log_two_lt_d9.le).trans (by norm_num)
    have h4 : ((lam - 1 : ℕ) : ℝ) * Real.log 2 ≤ ((lam - 1 : ℕ) : ℝ) * 0.7 :=
      mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
    have h5 : ((lam - 1 : ℕ) : ℝ) = (lam : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hlamR : (9 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam9
    linarith
  calc ∑ c ∈ Ico 1 Q, geomBound M1 ((c : ℝ) / (Q : ℝ))
      ≤ ∑ c ∈ Ico 1 Q, (Q : ℝ) / (2 * ((min c (Q - c) : ℕ) : ℝ)) := sum_le_sum hterm
    _ ≤ (Q : ℝ) * ∑ c ∈ Icc 1 (Q / 2), (1 : ℝ) / (c : ℝ) := hsum_sym
    _ ≤ (Q : ℝ) * (lam : ℝ) := mul_le_mul_of_nonneg_left hharm hQr.le

/-- Covering `Ico (2^k) (2 * 2^k)` by periods of length `Q = 2^q` (`q ≥ 2`, `q ≤ lam`):
`∑_{d ∈ [D, 2D)} geomBound M1 (h' * d / Q) ≤ (D / Q + 1) * (M1 + Q * lam)`. -/
lemma sum_geomBound_dyadic {k M1 q lam h' : ℕ} (hq : 2 ≤ q) (hqlam : q ≤ lam) (hlam9 : 9 ≤ lam)
    (hh' : Odd h') :
    ∑ d ∈ Ico (2 ^ k : ℕ) (2 * 2 ^ k), geomBound M1 ((h' : ℝ) * (d : ℝ) / (2 : ℝ) ^ q) ≤
      ((2 : ℝ) ^ k / (2 : ℝ) ^ q + 1) * ((M1 : ℝ) + (2 : ℝ) ^ q * (lam : ℝ)) := by
  set D : ℕ := 2 ^ k
  set Q : ℕ := 2 ^ q
  have hper := sum_geomBound_period (M1 := M1) hq hqlam hlam9 hh'
  have hQpos : 0 < Q := Nat.pos_of_ne_zero (by positivity)
  have hshift : ∀ r m : ℕ, geomBound M1 ((h' : ℝ) * ((r + m * Q : ℕ) : ℝ) / (Q : ℝ)) =
      geomBound M1 ((h' : ℝ) * (r : ℝ) / (Q : ℝ)) := by
    intro r m
    have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQpos.ne'
    have harg : (h' : ℝ) * ((r + m * Q : ℕ) : ℝ) / (Q : ℝ) =
        (h' : ℝ) * (r : ℝ) / (Q : ℝ) + ((h' * m : ℕ) : ℤ) := by
      push_cast; field_simp
    unfold geomBound; rw [harg, dn_add_int]
  by_cases hqk : q ≤ k
  · set Mrep : ℕ := 2 ^ (k - q)
    have hDM : D = Mrep * Q := by
      simp only [D, Mrep, Q, ← pow_add, show k - q + q = k by omega]
    have hsum_eq : ∑ d ∈ Ico D (2 * D), geomBound M1 ((h' : ℝ) * (d : ℝ) / (Q : ℝ)) =
        (Mrep : ℝ) * ∑ r ∈ range Q, geomBound M1 ((h' : ℝ) * (r : ℝ) / (Q : ℝ)) := by
      have h1 : ∑ d ∈ Ico D (2 * D), geomBound M1 ((h' : ℝ) * (d : ℝ) / (Q : ℝ)) =
          ∑ m ∈ range Mrep, ∑ r ∈ range Q,
            geomBound M1 ((h' : ℝ) * ((D + m * Q + r : ℕ) : ℝ) / (Q : ℝ)) := by
        rw [← sum_product']
        refine sum_bij (fun d _ => ((d - D) / Q, (d - D) % Q))
          (fun d hd => by
            simp only [mem_Ico] at hd
            simp only [mem_product, mem_range]
            have hlt : d - D < Mrep * Q := by rw [← hDM]; omega
            exact ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm]), Nat.mod_lt _ hQpos⟩)
          (fun d₁ hd₁ d₂ hd₂ heq => by
            simp only [mem_Ico] at hd₁ hd₂
            simp only [Prod.mk.injEq] at heq
            have h1 := Nat.div_add_mod (d₁ - D) Q
            have h2 := Nat.div_add_mod (d₂ - D) Q
            have heq' : d₁ - D = d₂ - D := by rw [← h1, ← h2, heq.1, heq.2]
            omega)
          (fun p hp => by
            simp only [mem_product, mem_range] at hp
            refine ⟨D + p.1 * Q + p.2, ?_, ?_⟩
            · simp only [mem_Ico]
              have : p.1 * Q + p.2 < Mrep * Q := by
                have hle : (p.1 + 1) * Q ≤ Mrep * Q := Nat.mul_le_mul_right Q hp.1
                linarith
              omega
            · have hsub : D + p.1 * Q + p.2 - D = p.2 + Q * p.1 := by
                rw [add_assoc, Nat.add_sub_cancel_left]; ring
              ext
              · dsimp; rw [hsub, Nat.add_mul_div_left _ _ hQpos, Nat.div_eq_of_lt hp.2, zero_add]
              · dsimp; rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.2]) ?_
        intro d hd
        simp only [mem_Ico] at hd
        have hdm := Nat.div_add_mod (d - D) Q
        have hd_eq : d = D + (d - D) / Q * Q + (d - D) % Q := by
          have : Q * ((d - D) / Q) + (d - D) % Q = d - D := hdm
          linarith [Nat.add_sub_of_le hd.1]
        conv_lhs => rw [hd_eq]
      rw [h1]
      have hinner : ∀ m ∈ range Mrep,
          ∑ r ∈ range Q, geomBound M1 ((h' : ℝ) * ((D + m * Q + r : ℕ) : ℝ) / (Q : ℝ)) =
          ∑ r ∈ range Q, geomBound M1 ((h' : ℝ) * (r : ℝ) / (Q : ℝ)) := by
        intro m _
        apply sum_congr rfl; intro r _
        have heq : D + m * Q + r = r + (Mrep + m) * Q := by rw [hDM]; ring
        rw [heq, hshift]
      rw [sum_congr rfl hinner, sum_const, card_range, nsmul_eq_mul]
    rw [show (2 : ℝ) ^ q = (Q : ℝ) by simp [Q], hsum_eq]
    have hMrep_eq : (Mrep : ℝ) = (2 : ℝ) ^ k / (Q : ℝ) := by
      have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQpos.ne'
      rw [eq_div_iff hQr]; exact_mod_cast hDM.symm
    rw [hMrep_eq]
    have hnn : 0 ≤ (M1 : ℝ) + (Q : ℝ) * (lam : ℝ) := by positivity
    calc (2 : ℝ) ^ k / (Q : ℝ) * ∑ r ∈ range Q, geomBound M1 ((h' : ℝ) * (r : ℝ) / (Q : ℝ))
        ≤ (2 : ℝ) ^ k / (Q : ℝ) * ((M1 : ℝ) + (Q : ℝ) * (lam : ℝ)) :=
          mul_le_mul_of_nonneg_left (by simpa [Q] using hper) (by positivity)
      _ ≤ ((2 : ℝ) ^ k / (Q : ℝ) + 1) * ((M1 : ℝ) + (Q : ℝ) * (lam : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) hnn
  · have h2DQ : 2 * D ≤ Q := by
      have : 2 * D = 2 ^ (k + 1) := by simp only [D]; rw [pow_succ']
      rw [this]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsum_le : ∑ d ∈ Ico D (2 * D), geomBound M1 ((h' : ℝ) * (d : ℝ) / (Q : ℝ)) ≤
        ∑ r ∈ range Q, geomBound M1 ((h' : ℝ) * (r : ℝ) / (Q : ℝ)) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro d hd; simp only [mem_Ico, mem_range] at hd ⊢; omega
      · intro r _ _; exact geomBound_nonneg _ _
    have hnn : 0 ≤ (M1 : ℝ) + (2 : ℝ) ^ q * (lam : ℝ) := by positivity
    calc ∑ d ∈ Ico D (2 * D), geomBound M1 ((h' : ℝ) * (d : ℝ) / (2 : ℝ) ^ q)
        ≤ ∑ r ∈ range Q, geomBound M1 ((h' : ℝ) * (r : ℝ) / (2 : ℝ) ^ q) := by simpa [Q] using hsum_le
      _ ≤ (M1 : ℝ) + (2 : ℝ) ^ q * (lam : ℝ) := hper
      _ ≤ ((2 : ℝ) ^ k / (2 : ℝ) ^ q + 1) * ((M1 : ℝ) + (2 : ℝ) ^ q * (lam : ℝ)) := by
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k / (2 : ℝ) ^ q + 1 := by
            have : (0 : ℝ) ≤ (2 : ℝ) ^ k / (2 : ℝ) ^ q := by positivity
            linarith
          nlinarith

/-- Exact 2-adic valuation sum: `∑_{h ∈ [1, 2^m)} 2^{v₂(h)} = m · 2^{m - 1}` for `m ≥ 1`. -/
lemma sum_pow2_val2_Ico (m : ℕ) (hm : 1 ≤ m) :
    ∑ h ∈ Ico 1 (2 ^ m), (2 : ℝ) ^ (h.factorization 2) = (m : ℝ) * (2 : ℝ) ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hsplit : ∑ h ∈ Ico 1 (2 ^ (m + 1)), (2 : ℝ) ^ (h.factorization 2) =
        ∑ h ∈ (Ico 1 (2 ^ (m + 1))).filter Odd, (2 : ℝ) ^ (h.factorization 2) +
        ∑ h ∈ (Ico 1 (2 ^ (m + 1))).filter Even, (2 : ℝ) ^ (h.factorization 2) := by
      rw [← sum_filter_add_sum_filter_not (Ico 1 (2 ^ (m + 1))) Odd]
      congr 1; apply sum_congr _ (fun _ _ => rfl)
      ext h; simp [Nat.not_odd_iff_even]
    rw [hsplit]
    have hodd : ∑ h ∈ (Ico 1 (2 ^ (m + 1))).filter Odd, (2 : ℝ) ^ (h.factorization 2) =
        (2 : ℝ) ^ m := by
      have hval : ∀ h ∈ (Ico 1 (2 ^ (m + 1))).filter Odd, (2 : ℝ) ^ (h.factorization 2) = 1 := by
        intro h hh
        have ho : Odd h := (mem_filter.1 hh).2
        have hndvd : ¬ 2 ∣ h := by
          rcases ho with ⟨k, rfl⟩; omega
        rw [Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero]
      rw [sum_congr rfl hval, sum_const, nsmul_eq_mul, mul_one]
      have hcard : ((Ico 1 (2 ^ (m + 1))).filter Odd).card = (range (2 ^ m)).card := by
        refine card_nbij' (fun h => h / 2) (fun j => 2 * j + 1) ?_ ?_ ?_ ?_
        · intro h hh
          simp only [mem_coe, mem_filter, mem_Ico, mem_range] at hh ⊢
          have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
          omega
        · intro j hj
          simp only [mem_coe, mem_filter, mem_Ico, mem_range] at hj ⊢
          have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
          exact ⟨⟨by omega, by omega⟩, ⟨j, rfl⟩⟩
        · intro h hh
          simp only [mem_coe, mem_filter] at hh
          rcases hh.2 with ⟨j, hj⟩; dsimp; omega
        · intro j _; dsimp; omega
      rw [hcard, card_range]; push_cast; rfl
    have heven : ∑ h ∈ (Ico 1 (2 ^ (m + 1))).filter Even, (2 : ℝ) ^ (h.factorization 2) =
        2 * ∑ k ∈ Ico 1 (2 ^ m), (2 : ℝ) ^ (k.factorization 2) := by
      rw [mul_sum]
      refine sum_bij (fun h _ => h / 2)
        (fun h hh => by
          simp only [mem_filter, mem_Ico] at hh ⊢
          rcases hh.2 with ⟨k, hk⟩
          have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
          omega)
        (fun h₁ hh₁ h₂ hh₂ heq => by
          rcases (mem_filter.1 hh₁).2 with ⟨k₁, rfl⟩
          rcases (mem_filter.1 hh₂).2 with ⟨k₂, rfl⟩
          omega)
        (fun k hk => by
          simp only [mem_Ico] at hk
          refine ⟨2 * k, ?_, by omega⟩
          simp only [mem_filter, mem_Ico]
          have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
          exact ⟨⟨by omega, by omega⟩, ⟨k, by ring⟩⟩) ?_
      intro h hh
      simp only [mem_filter, mem_Ico] at hh
      rcases hh.2 with ⟨k, hk⟩
      have hk_ne : k ≠ 0 := by omega
      have hh_eq : h = 2 * k := by omega
      have hdiv : h / 2 = k := by omega
      rw [hdiv, hh_eq, Nat.factorization_mul (by norm_num) hk_ne]
      simp only [Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_self Nat.prime_two,
        pow_add, pow_one]
    rw [hodd, heven, ih]
    have hpow : (2 : ℝ) * ((m : ℝ) * (2 : ℝ) ^ (m - 1)) = (m : ℝ) * (2 : ℝ) ^ m := by
      have : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
        rw [← pow_succ', show m - 1 + 1 = m by omega]
      rw [this]; ring
    rw [hpow, Nat.cast_succ, show m + 1 - 1 = m by omega]; ring

/-! ## Part 3: Main theorem `lemma17m` and unconditional Row 3 (`thmBsup`) -/

/-- **Paper D2, Lemma `lem:gem3a2-layer` (quoted in D8 §6.1 as [IIa, Lemma 17m])**:
unconditional proof of `D8RowB2e.Lemma17m`. -/
theorem lemma17m : Lemma17m := by
  intro k M1 Lstar lam τ hM1 hDM1 hτlam hτ4 a
  have hτ_ge4 : 4 ≤ τ := by omega
  have hlam9 : 9 ≤ lam := by omega
  set D : ℕ := 2 ^ k
  set J : ℕ := 2 ^ (τ - 1)
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have hM1pos : (0 : ℝ) < (M1 : ℝ) := by exact_mod_cast (show 0 < M1 by omega)
  have hJ1 : 1 ≤ J := Nat.one_le_two_pow
  have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ1
  have h2J : 2 * (J : ℝ) = (2 : ℝ) ^ τ := by
    simp only [J, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_succ', show τ - 1 + 1 = τ by omega]
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi2_lt10 : Real.pi ^ 2 < 10 := by nlinarith
  have hper_d : ∀ d ∈ Ico D (2 * D),
      (((range M1).filter (fun m : ℕ =>
        dn (((m : ℝ) * (d : ℝ) + (a d : ℝ)) / 2 ^ lam) ≤ (2 : ℝ)⁻¹ ^ τ)).card : ℝ) ≤
      (Real.pi ^ 2 / (4 * (J : ℝ))) *
        ((M1 : ℝ) + 2 * ∑ h ∈ Ico 1 J, geomBound M1 ((h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam)) := by
    intro d _
    have hcount_le : (((range M1).filter (fun m : ℕ =>
        dn (((m : ℝ) * (d : ℝ) + (a d : ℝ)) / 2 ^ lam) ≤ (2 : ℝ)⁻¹ ^ τ)).card : ℝ) ≤
        (Real.pi ^ 2 / (4 * (J : ℝ))) *
          ∑ m ∈ range M1, fejerKernel J (((m : ℝ) * (d : ℝ) + (a d : ℝ)) / 2 ^ lam) := by
      have h1 : (4 * (J : ℝ) / Real.pi ^ 2) *
          (((range M1).filter (fun m : ℕ =>
            dn (((m : ℝ) * (d : ℝ) + (a d : ℝ)) / 2 ^ lam) ≤ (2 : ℝ)⁻¹ ^ τ)).card : ℝ) ≤
          ∑ m ∈ range M1, fejerKernel J (((m : ℝ) * (d : ℝ) + (a d : ℝ)) / 2 ^ lam) := by
        calc (4 * (J : ℝ) / Real.pi ^ 2) *
              (((range M1).filter (fun m : ℕ =>
                dn (((m : ℝ) * (d : ℝ) + (a d : ℝ)) / 2 ^ lam) ≤ (2 : ℝ)⁻¹ ^ τ)).card : ℝ)
            = ∑ _m ∈ (range M1).filter (fun m : ℕ =>
                dn (((m : ℝ) * (d : ℝ) + (a d : ℝ)) / 2 ^ lam) ≤ (2 : ℝ)⁻¹ ^ τ),
                (4 * (J : ℝ) / Real.pi ^ 2) := by
              rw [sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ m ∈ (range M1).filter (fun m : ℕ =>
                dn (((m : ℝ) * (d : ℝ) + (a d : ℝ)) / 2 ^ lam) ≤ (2 : ℝ)⁻¹ ^ τ),
                fejerKernel J (((m : ℝ) * (d : ℝ) + (a d : ℝ)) / 2 ^ lam) := by
              apply sum_le_sum; intro m hm
              have hdn : dn (((m : ℝ) * (d : ℝ) + (a d : ℝ)) / 2 ^ lam) ≤ 1 / (2 * (J : ℝ)) := by
                have hle := (mem_filter.1 hm).2
                rw [inv_pow, ← one_div, ← h2J] at hle
                exact hle
              exact fejerKernel_ge_of_dn_le hJ1 hdn
          _ ≤ ∑ m ∈ range M1, fejerKernel J (((m : ℝ) * (d : ℝ) + (a d : ℝ)) / 2 ^ lam) :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => fejerKernel_nonneg _ _)
      have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ Real.pi ^ 2 / (4 * (J : ℝ)) by positivity)
      have hcancel : (Real.pi ^ 2 / (4 * (J : ℝ))) * (4 * (J : ℝ) / Real.pi ^ 2) = 1 := by
        field_simp
      rw [← mul_assoc, hcancel, one_mul] at hmul
      exact hmul
    refine hcount_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hexp : ∑ m ∈ range M1, fejerKernel J (((m : ℝ) * (d : ℝ) + (a d : ℝ)) / 2 ^ lam) =
        (∑ h ∈ Ioo (-(J : ℤ)) (J : ℤ),
          (((1 - (|h| : ℝ) / (J : ℝ) : ℝ) : ℂ) *
            eC ((h : ℝ) * (a d : ℝ) / 2 ^ lam) *
            ∑ m ∈ range M1, eC ((m : ℝ) * ((h : ℝ) * (d : ℝ) / 2 ^ lam)))).re := by
      simp_rw [fejerKernel_eq_re_sum hJ1, ← Complex.re_sum]
      congr 1
      rw [sum_comm]
      apply sum_congr rfl; intro h _
      rw [mul_sum]
      apply sum_congr rfl; intro m _
      rw [mul_assoc, ← eC_add]
      congr 2; ring
    rw [hexp]
    calc (∑ h ∈ Ioo (-(J : ℤ)) (J : ℤ),
            (((1 - (|h| : ℝ) / (J : ℝ) : ℝ) : ℂ) *
              eC ((h : ℝ) * (a d : ℝ) / 2 ^ lam) *
              ∑ m ∈ range M1, eC ((m : ℝ) * ((h : ℝ) * (d : ℝ) / 2 ^ lam)))).re
        ≤ ‖∑ h ∈ Ioo (-(J : ℤ)) (J : ℤ),
            (((1 - (|h| : ℝ) / (J : ℝ) : ℝ) : ℂ) *
              eC ((h : ℝ) * (a d : ℝ) / 2 ^ lam) *
              ∑ m ∈ range M1, eC ((m : ℝ) * ((h : ℝ) * (d : ℝ) / 2 ^ lam)))‖ :=
          Complex.re_le_norm _
      _ ≤ ∑ h ∈ Ioo (-(J : ℤ)) (J : ℤ),
            ‖(((1 - (|h| : ℝ) / (J : ℝ) : ℝ) : ℂ) *
              eC ((h : ℝ) * (a d : ℝ) / 2 ^ lam) *
              ∑ m ∈ range M1, eC ((m : ℝ) * ((h : ℝ) * (d : ℝ) / 2 ^ lam)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ h ∈ Ioo (-(J : ℤ)) (J : ℤ),
            geomBound M1 ((h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam) := by
          apply sum_le_sum; intro h hh
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_eC, mul_one]
          have hcoef : |1 - (|h| : ℝ) / (J : ℝ)| ≤ 1 := by
            have hh' := mem_Ioo.1 hh
            have habs_lt : (|h| : ℝ) ≤ (J : ℝ) := by
              rw [abs_le]; exact ⟨by exact_mod_cast hh'.1.le, by exact_mod_cast hh'.2.le⟩
            have hdiv : (|h| : ℝ) / (J : ℝ) ≤ 1 := (div_le_one hJpos).2 habs_lt
            have hdiv0 : 0 ≤ (|h| : ℝ) / (J : ℝ) := by positivity
            rw [abs_of_nonneg (by linarith)]; linarith
          calc |1 - (|h| : ℝ) / (J : ℝ)| * ‖∑ m ∈ range M1, eC ((m : ℝ) * ((h : ℝ) * (d : ℝ) / 2 ^ lam))‖
              ≤ 1 * geomBound M1 ((h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam) :=
                mul_le_mul hcoef (norm_sum_range_eC_le_geomBound M1 _) (norm_nonneg _) (by norm_num)
            _ = geomBound M1 ((h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam) := one_mul _
      _ = (M1 : ℝ) + 2 * ∑ h ∈ Ico 1 J, geomBound M1 ((h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam) := by
          have h0mem : (0 : ℤ) ∈ Ioo (-(J : ℤ)) (J : ℤ) := by simp only [mem_Ioo]; omega
          rw [← insert_erase h0mem, sum_insert (notMem_erase _ _)]
          have h0val : geomBound M1 (((0 : ℤ) : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam) = (M1 : ℝ) := by
            unfold geomBound; simp [dn]
          rw [h0val]
          congr 1
          have hpart : (Ioo (-(J : ℤ)) (J : ℤ)).erase 0 =
              (Ico 1 J).image (fun n : ℕ => (n : ℤ)) ∪ (Ico 1 J).image (fun n : ℕ => -(n : ℤ)) := by
            ext z; simp only [mem_erase, mem_Ioo, mem_union, mem_image, mem_Ico]
            constructor
            · rintro ⟨hz0, hlo, hhi⟩
              by_cases hp : 0 < z
              · left; exact ⟨z.toNat, ⟨by omega, by omega⟩, Int.toNat_of_nonneg hp.le⟩
              · right; exact ⟨(-z).toNat, ⟨by omega, by omega⟩, by omega⟩
            · rintro (⟨n, ⟨h1, h2⟩, rfl⟩ | ⟨n, ⟨h1, h2⟩, rfl⟩) <;> omega
          have hdisj : Disjoint ((Ico 1 J).image (fun n : ℕ => (n : ℤ)))
              ((Ico 1 J).image (fun n : ℕ => -(n : ℤ))) := by
            rw [disjoint_left]; intro z h1 h2
            rcases mem_image.1 h1 with ⟨n1, hn1, rfl⟩
            rcases mem_image.1 h2 with ⟨n2, hn2, heq⟩
            simp only [mem_Ico] at hn1 hn2; omega
          rw [hpart, sum_union hdisj,
            sum_image (fun a _ b _ hab => by exact_mod_cast hab),
            sum_image (fun a _ b _ hab => by omega)]
          have hneg : ∑ n ∈ Ico 1 J, geomBound M1 (((-(n : ℤ) : ℤ) : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam) =
              ∑ n ∈ Ico 1 J, geomBound M1 ((n : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam) := by
            apply sum_congr rfl; intro n _
            rw [Int.cast_neg, Int.cast_natCast, neg_mul, neg_div, geomBound_neg]
          simp only [Int.cast_natCast]
          rw [hneg]; ring
  have hsum_d : ∑ d ∈ Ico D (2 * D),
      (((range M1).filter (fun m : ℕ =>
        dn (((m : ℝ) * (d : ℝ) + (a d : ℝ)) / 2 ^ lam) ≤ (2 : ℝ)⁻¹ ^ τ)).card : ℝ) ≤
      (Real.pi ^ 2 / (4 * (J : ℝ))) *
        ((D : ℝ) * (M1 : ℝ) + 2 * ∑ h ∈ Ico 1 J, ∑ d ∈ Ico D (2 * D),
          geomBound M1 ((h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam)) := by
    calc _ ≤ ∑ d ∈ Ico D (2 * D), (Real.pi ^ 2 / (4 * (J : ℝ))) *
              ((M1 : ℝ) + 2 * ∑ h ∈ Ico 1 J, geomBound M1 ((h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam)) :=
            sum_le_sum hper_d
      _ = (Real.pi ^ 2 / (4 * (J : ℝ))) *
            (∑ _d ∈ Ico D (2 * D), (M1 : ℝ) +
             2 * ∑ d ∈ Ico D (2 * D), ∑ h ∈ Ico 1 J, geomBound M1 ((h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam)) := by
            rw [← mul_sum, sum_add_distrib, ← mul_sum]
      _ = _ := by
            rw [sum_const, Nat.card_Ico, show 2 * D - D = D by omega, nsmul_eq_mul, sum_comm]
  have hper_h : ∀ h ∈ Ico 1 J,
      ∑ d ∈ Ico D (2 * D), geomBound M1 ((h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam) ≤
      ((D : ℝ) * (2 : ℝ) ^ (h.factorization 2) / (2 : ℝ) ^ lam + 1) * (M1 : ℝ) +
      (D : ℝ) * (lam : ℝ) + (2 : ℝ) ^ lam * (lam : ℝ) := by
    intro h hh
    have hh1 : 1 ≤ h := (mem_Ico.1 hh).1
    have hhJ : h < J := (mem_Ico.1 hh).2
    set v := h.factorization 2
    have h2v_dvd : 2 ^ v ∣ h := Nat.ordProj_dvd h 2
    set h' := h / 2 ^ v
    have hh_eq : h = 2 ^ v * h' := (Nat.mul_div_cancel' h2v_dvd).symm
    have hh'_odd : Odd h' := by
      have hne : h ≠ 0 := by omega
      have hndvd : ¬ 2 ∣ h' := by
        intro hdvd
        have : 2 ^ (v + 1) ∣ h := by
          rw [pow_succ, hh_eq]; exact Nat.mul_dvd_mul_left (2 ^ v) hdvd
        have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).1 this
        omega
      exact Nat.odd_iff.2 (by omega)
    have hv_lt : v < τ - 1 := by
      have hle : 2 ^ v ≤ h := Nat.le_of_dvd (by omega) h2v_dvd
      have hlt : 2 ^ v < 2 ^ (τ - 1) := lt_of_le_of_lt hle hhJ
      exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 hlt
    set q := lam - v
    have hq2 : 2 ≤ q := by omega
    have hqlam : q ≤ lam := by omega
    have hrew : ∀ d : ℕ, (h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam = (h' : ℝ) * (d : ℝ) / (2 : ℝ) ^ q := by
      intro d
      have hpow : (2 : ℝ) ^ lam = (2 : ℝ) ^ v * (2 : ℝ) ^ q := by
        rw [← pow_add, show v + q = lam by omega]
      have hhR : (h : ℝ) = (2 : ℝ) ^ v * (h' : ℝ) := by exact_mod_cast hh_eq
      rw [hhR, hpow]; field_simp
    simp_rw [hrew]
    refine (sum_geomBound_dyadic (k := k) (M1 := M1) hq2 hqlam hlam9 hh'_odd).trans ?_
    have hDq : (D : ℝ) / (2 : ℝ) ^ q = (D : ℝ) * (2 : ℝ) ^ v / (2 : ℝ) ^ lam := by
      have hpow : (2 : ℝ) ^ lam = (2 : ℝ) ^ v * (2 : ℝ) ^ q := by
        rw [← pow_add, show v + q = lam by omega]
      rw [hpow]; field_simp
    have hq_le : (2 : ℝ) ^ q ≤ (2 : ℝ) ^ lam :=
      pow_le_pow_right₀ (by norm_num) hqlam
    have hDq_mul : (D : ℝ) / (2 : ℝ) ^ q * ((2 : ℝ) ^ q * (lam : ℝ)) = (D : ℝ) * (lam : ℝ) := by
      field_simp
    have hDcast : ((2 : ℝ) ^ k) = (D : ℝ) := by simp [D]
    rw [hDcast]
    calc ((D : ℝ) / (2 : ℝ) ^ q + 1) * ((M1 : ℝ) + (2 : ℝ) ^ q * (lam : ℝ))
        = ((D : ℝ) / (2 : ℝ) ^ q + 1) * (M1 : ℝ) +
          (D : ℝ) / (2 : ℝ) ^ q * ((2 : ℝ) ^ q * (lam : ℝ)) + (2 : ℝ) ^ q * (lam : ℝ) := by ring
      _ = ((D : ℝ) * (2 : ℝ) ^ v / (2 : ℝ) ^ lam + 1) * (M1 : ℝ) +
          (D : ℝ) * (lam : ℝ) + (2 : ℝ) ^ q * (lam : ℝ) := by rw [hDq_mul, hDq]
      _ ≤ ((D : ℝ) * (2 : ℝ) ^ v / (2 : ℝ) ^ lam + 1) * (M1 : ℝ) +
          (D : ℝ) * (lam : ℝ) + (2 : ℝ) ^ lam * (lam : ℝ) := by gcongr
  have hsum_h : ∑ h ∈ Ico 1 J, ∑ d ∈ Ico D (2 * D),
      geomBound M1 ((h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam) ≤
      (D : ℝ) * (M1 : ℝ) * ((τ : ℝ) * (J : ℝ) / 2) / (2 : ℝ) ^ lam +
      (J : ℝ) * (M1 : ℝ) + (J : ℝ) * (D : ℝ) * (lam : ℝ) + (J : ℝ) * (2 : ℝ) ^ lam * (lam : ℝ) := by
    have hcard_le : ((J - 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast Nat.sub_le J 1
    have hval := sum_pow2_val2_Ico (τ - 1) (by omega)
    have hval_le : ∑ h ∈ Ico 1 J, (2 : ℝ) ^ (h.factorization 2) ≤ (τ : ℝ) * (J : ℝ) / 2 := by
      rw [show J = 2 ^ (τ - 1) from rfl, hval]
      have h1 : ((τ - 1 : ℕ) : ℝ) ≤ (τ : ℝ) := by exact_mod_cast Nat.sub_le τ 1
      have h2 : (2 : ℝ) ^ (τ - 1 - 1) = (J : ℝ) / 2 := by
        simp only [J, Nat.cast_pow, Nat.cast_ofNat]
        rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), ← pow_succ, show τ - 1 - 1 + 1 = τ - 1 by omega]
      rw [h2]; nlinarith
    calc ∑ h ∈ Ico 1 J, ∑ d ∈ Ico D (2 * D), geomBound M1 ((h : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam)
        ≤ ∑ h ∈ Ico 1 J, (((D : ℝ) * (2 : ℝ) ^ (h.factorization 2) / (2 : ℝ) ^ lam + 1) * (M1 : ℝ) +
            (D : ℝ) * (lam : ℝ) + (2 : ℝ) ^ lam * (lam : ℝ)) := sum_le_sum hper_h
      _ = (D : ℝ) * (M1 : ℝ) * (∑ h ∈ Ico 1 J, (2 : ℝ) ^ (h.factorization 2)) / (2 : ℝ) ^ lam +
          ((J - 1 : ℕ) : ℝ) * ((M1 : ℝ) + (D : ℝ) * (lam : ℝ) + (2 : ℝ) ^ lam * (lam : ℝ)) := by
          simp_rw [add_mul, one_mul, sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul]
          have hfactor : ∑ h ∈ Ico 1 J, (D : ℝ) * (2 : ℝ) ^ (h.factorization 2) / (2 : ℝ) ^ lam * (M1 : ℝ) =
              (D : ℝ) * (M1 : ℝ) * (∑ h ∈ Ico 1 J, (2 : ℝ) ^ (h.factorization 2)) / (2 : ℝ) ^ lam := by
            rw [mul_sum, sum_div]; apply sum_congr rfl; intro h _; ring
          rw [hfactor]; ring
      _ ≤ (D : ℝ) * (M1 : ℝ) * ((τ : ℝ) * (J : ℝ) / 2) / (2 : ℝ) ^ lam +
          (J : ℝ) * ((M1 : ℝ) + (D : ℝ) * (lam : ℝ) + (2 : ℝ) ^ lam * (lam : ℝ)) := by
          gcongr
      _ = _ := by ring
  have hDM1_R : (2 : ℝ) ^ Lstar ≤ (D : ℝ) * (M1 : ℝ) := by exact_mod_cast hDM1
  have hD_cast : ((2 : ℝ) ^ k) = (D : ℝ) := by simp [D]
  rw [hD_cast]
  calc (1 / ((D : ℝ) * (M1 : ℝ))) * ∑ d ∈ Ico D (2 * D),
          (((range M1).filter (fun m : ℕ =>
            dn (((m : ℝ) * (d : ℝ) + (a d : ℝ)) / 2 ^ lam) ≤ (2 : ℝ)⁻¹ ^ τ)).card : ℝ)
      ≤ (1 / ((D : ℝ) * (M1 : ℝ))) * ((Real.pi ^ 2 / (4 * (J : ℝ))) *
          ((D : ℝ) * (M1 : ℝ) + 2 * ((D : ℝ) * (M1 : ℝ) * ((τ : ℝ) * (J : ℝ) / 2) / (2 : ℝ) ^ lam +
          (J : ℝ) * (M1 : ℝ) + (J : ℝ) * (D : ℝ) * (lam : ℝ) + (J : ℝ) * (2 : ℝ) ^ lam * (lam : ℝ)))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hsum_d.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _ = Real.pi ^ 2 / (2 * (2 : ℝ) ^ τ) +
        (Real.pi ^ 2 / 4) * (τ : ℝ) / (2 : ℝ) ^ lam +
        (Real.pi ^ 2 / 2) / (D : ℝ) +
        (Real.pi ^ 2 / 2) * (lam : ℝ) / (M1 : ℝ) +
        (Real.pi ^ 2 / 2) * (lam : ℝ) * (2 : ℝ) ^ lam / ((D : ℝ) * (M1 : ℝ)) := by
        rw [← h2J]; field_simp; ring
    _ ≤ 5 / (2 : ℝ) ^ τ + 5 * (τ : ℝ) / (2 : ℝ) ^ lam + 5 / (D : ℝ) +
        10 * (lam : ℝ) / (M1 : ℝ) + 10 * (lam : ℝ) * (2 : ℝ) ^ lam / (2 : ℝ) ^ Lstar := by
        have ht1 : Real.pi ^ 2 / (2 * (2 : ℝ) ^ τ) ≤ 5 / (2 : ℝ) ^ τ := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ τ by positivity]
        have ht2 : (Real.pi ^ 2 / 4) * (τ : ℝ) / (2 : ℝ) ^ lam ≤ 5 * (τ : ℝ) / (2 : ℝ) ^ lam := by
          apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
        have ht3 : (Real.pi ^ 2 / 2) / (D : ℝ) ≤ 5 / (D : ℝ) := by
          apply div_le_div_of_nonneg_right _ hDpos.le; linarith
        have ht4 : (Real.pi ^ 2 / 2) * (lam : ℝ) / (M1 : ℝ) ≤ 10 * (lam : ℝ) / (M1 : ℝ) := by
          apply div_le_div_of_nonneg_right _ hM1pos.le; nlinarith
        have ht5 : (Real.pi ^ 2 / 2) * (lam : ℝ) * (2 : ℝ) ^ lam / ((D : ℝ) * (M1 : ℝ)) ≤
            10 * (lam : ℝ) * (2 : ℝ) ^ lam / (2 : ℝ) ^ Lstar := by
          calc (Real.pi ^ 2 / 2) * (lam : ℝ) * (2 : ℝ) ^ lam / ((D : ℝ) * (M1 : ℝ))
              ≤ 10 * (lam : ℝ) * (2 : ℝ) ^ lam / ((D : ℝ) * (M1 : ℝ)) := by
                apply div_le_div_of_nonneg_right _ (by positivity)
                have : (0 : ℝ) ≤ (lam : ℝ) * (2 : ℝ) ^ lam := by positivity
                nlinarith
            _ ≤ 10 * (lam : ℝ) * (2 : ℝ) ^ lam / (2 : ℝ) ^ Lstar :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hDM1_R
        linarith

/-- **Proposition `pviv-prop:inputV` (`D8RowB2b.InputV`)**, unconditionally proved. -/
theorem inputV : InputV :=
  D8RowB2n.inputV_of_lemma17m lemma17m

/-- **Row 3 of Theorem 6.31 (`D8RowB2.ThmBsup 1`)**, unconditionally proved. -/
theorem thmBsup : ThmBsup 1 :=
  D8RowB2n.thmBsup_of_lemma17m lemma17m

end DigitSums.D8RowB2o

#print axioms DigitSums.D8RowB2o.lemma17m
#print axioms DigitSums.D8RowB2o.inputV
#print axioms DigitSums.D8RowB2o.thmBsup
