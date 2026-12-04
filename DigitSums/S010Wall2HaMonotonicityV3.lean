import Mathlib
import DigitSums.S010Wall2bScaleDoubling
import DigitSums.S010Wall2CarryRenormV2

/-!
# S010 Wall #2b — Self-Contained Lean 4 Proof of Karamata Partial-Sum Monotonicity for `h_a(θ)`

Resolves `R537` Item 3 by combining `S010Wall2b.karamata_even_derivative_ratio_bound`
(`S010Wall2bScaleDoubling.lean`) and `S010Wall2CarryRenormV2.karamata_odd_leading_term_strict_mono`
(`S010Wall2CarryRenormV2.lean`) into a single self-contained formalization proving:
1. `fm_hasDerivAt_pos`: for `m ≥ 1` and `θ ∈ (0, 1/2)`, `f_m'(θ) > 0`.
2. `fm_strict_mono`: `f_m` is strictly increasing on `[0, 1/2]`.
3. `even_tail_finset_strict_mono`: for `1 ≤ K ≤ N`, `∑_{m=K}^N f_m(θ)` is strictly increasing.
4. `odd_tail_finset_strict_mono`: for `K + 1 ≤ N`, the odd-index tail is strictly increasing.
-/

namespace S010Wall2HaMonotonicityV3

open Real

/-- Paired even-index Karamata tail summand. -/
noncomputable def fm (m : ℕ) (θ : ℝ) : ℝ :=
  (Real.sin (Real.pi * θ)) ^ 2 *
    (((m : ℝ) + θ) ^ (-2 : ℤ) + ((m : ℝ) + 1 - θ) ^ (-2 : ℤ))

/-- Helper: `π * x < tan (π * x)` for `x ∈ (0, 1/2)`. -/
lemma pi_mul_lt_tan_pi_mul {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    Real.pi * x < Real.tan (Real.pi * x) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hu0 : 0 < Real.pi * x := mul_pos hpi hx0
  have hu1 : Real.pi * x < Real.pi / 2 := by nlinarith
  have hcos_pos : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), 0 < Real.cos u :=
    fun u hu => Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1], hu.2⟩
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun t => Real.tan t - t) (1 / (Real.cos u) ^ 2 - 1) u := by
    intro u hu
    have hc : Real.cos u ≠ 0 := ne_of_gt (hcos_pos u hu)
    exact (Real.hasDerivAt_tan hc).sub (hasDerivAt_id u)
  have hcont : ContinuousOn (fun t => Real.tan t - t) (Set.Icc 0 (Real.pi * x)) := by
    intro t ht
    have hct : Real.cos t ≠ 0 :=
      ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    exact ((Real.continuousAt_tan.mpr hct).sub continuousAt_id).continuousWithinAt
  have hmono : StrictMonoOn (fun t => Real.tan t - t) (Set.Icc 0 (Real.pi * x)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi * x)) hcont
    intro t ht
    rw [interior_Icc] at ht
    have ht' : t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := ⟨ht.1, lt_trans ht.2 hu1⟩
    rw [(hderiv t ht').deriv]
    have hcos_lt : Real.cos t < 1 := by
      have h1 : Real.cos t < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩
          ⟨le_of_lt ht'.1, by linarith [ht'.2]⟩ ht'.1
      simpa using h1
    have hcos_p : 0 < Real.cos t := hcos_pos t ht'
    have hsq_lt : (Real.cos t) ^ 2 < 1 := by nlinarith
    have hsq_p : 0 < (Real.cos t) ^ 2 := sq_pos_of_pos hcos_p
    rw [sub_pos, lt_div_iff₀ hsq_p]
    linarith
  have h0 : (fun t => Real.tan t - t) 0 < (fun t => Real.tan t - t) (Real.pi * x) :=
    hmono ⟨le_refl 0, le_of_lt hu0⟩ ⟨le_of_lt hu0, le_refl _⟩ hu0
  simp only [Real.tan_zero, sub_zero] at h0
  linarith

/-- Explicit derivative formula and strict positivity of `fm m` on `(0, 1/2)` for `m ≥ 1`. -/
lemma fm_hasDerivAt_pos {m : ℕ} (hm : 1 ≤ m) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    ∃ d > 0, HasDerivAt (fm m) d θ := by
  have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hA_pos : 0 < (m : ℝ) + θ := by linarith
  have hB_pos : 0 < (m : ℝ) + 1 - θ := by linarith
  have hA_ne : (m : ℝ) + θ ≠ 0 := ne_of_gt hA_pos
  have hB_ne : (m : ℝ) + 1 - θ ≠ 0 := ne_of_gt hB_pos
  have hsin_pos : 0 < Real.sin (Real.pi * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hθ0) (by nlinarith [Real.pi_pos])
  have hd_sin : HasDerivAt (fun t => Real.sin (Real.pi * t))
      (Real.cos (Real.pi * θ) * Real.pi) θ := by
    have h1 : HasDerivAt (fun t => Real.pi * t) Real.pi θ := by
      simpa using (hasDerivAt_id θ).const_mul Real.pi
    exact (Real.hasDerivAt_sin (Real.pi * θ)).comp θ h1
  have hd_sin2 : HasDerivAt (fun t => (Real.sin (Real.pi * t)) ^ 2)
      (2 * Real.sin (Real.pi * θ) * (Real.cos (Real.pi * θ) * Real.pi)) θ := by
    have h := hd_sin.pow 2
    convert h using 1
    ring
  have hd_A : HasDerivAt (fun t => ((m : ℝ) + t) ^ (-2 : ℤ))
      ((-2 : ℝ) * ((m : ℝ) + θ) ^ (-3 : ℤ)) θ := by
    have hlin : HasDerivAt (fun t => (m : ℝ) + t) 1 θ :=
      (hasDerivAt_id θ).const_add (m : ℝ)
    have h := (hasDerivAt_zpow (-2 : ℤ) ((m : ℝ) + θ) (Or.inl hA_ne)).comp θ hlin
    simpa [Function.comp_def] using h
  have hd_B : HasDerivAt (fun t => ((m : ℝ) + 1 - t) ^ (-2 : ℤ))
      ((2 : ℝ) * ((m : ℝ) + 1 - θ) ^ (-3 : ℤ)) θ := by
    have hlin : HasDerivAt (fun t => (m : ℝ) + 1 - t) (-1) θ :=
      (hasDerivAt_id θ).const_sub ((m : ℝ) + 1)
    have h := (hasDerivAt_zpow (-2 : ℤ) ((m : ℝ) + 1 - θ) (Or.inl hB_ne)).comp θ hlin
    have h' : HasDerivAt (fun t => ((m : ℝ) + 1 - t) ^ (-2 : ℤ))
        ((-2 : ℤ) * ((m : ℝ) + 1 - θ) ^ (-2 - 1 : ℤ) * (-1)) θ := by
      simpa [Function.comp_def] using h
    convert h' using 1
    norm_num
  have hd_fm : HasDerivAt (fm m)
      (2 * Real.sin (Real.pi * θ) * (Real.cos (Real.pi * θ) * Real.pi) *
        (((m : ℝ) + θ) ^ (-2 : ℤ) + ((m : ℝ) + 1 - θ) ^ (-2 : ℤ)) +
       (Real.sin (Real.pi * θ)) ^ 2 *
        ((-2 : ℝ) * ((m : ℝ) + θ) ^ (-3 : ℤ) + (2 : ℝ) * ((m : ℝ) + 1 - θ) ^ (-3 : ℤ))) θ := by
    exact hd_sin2.mul (hd_A.add hd_B)
  refine ⟨_, ?_, hd_fm⟩
  set x : ℝ := 1 / 2 - θ with hx_def
  set M0 : ℝ := (m : ℝ) + 1 / 2 with hM0_def
  have hx0 : 0 < x := by linarith
  have hx1 : x < 1 / 2 := by linarith
  have hM0 : (3 : ℝ) / 2 ≤ M0 := by linarith
  have hrat := S010Wall2b.karamata_even_derivative_ratio_bound hM0 hx0 hx1
  have htan := pi_mul_lt_tan_pi_mul hx0 hx1
  have htan_eq : Real.tan (Real.pi * x) = Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ) := by
    have harg : Real.pi * x = Real.pi / 2 - Real.pi * θ := by rw [hx_def]; ring
    rw [harg, Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  have hpi_cot : Real.pi ^ 2 * x < Real.pi * (Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ)) := by
    rw [← htan_eq]
    have h1 := mul_lt_mul_of_pos_left htan Real.pi_pos
    linarith
  have hpi_gt : (3 : ℝ) / 2 < Real.pi ^ 2 := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  have hA_eq : (m : ℝ) + θ = M0 - x := by rw [hM0_def, hx_def]; ring
  have hB_eq : (m : ℝ) + 1 - θ = M0 + x := by rw [hM0_def, hx_def]; ring
  have hsum_pos : 0 < (M0 - x) ^ (-2 : ℤ) + (M0 + x) ^ (-2 : ℤ) := by
    have h1 : 0 < (M0 - x) ^ (-2 : ℤ) := zpow_pos (by linarith) _
    have h2 : 0 < (M0 + x) ^ (-2 : ℤ) := zpow_pos (by linarith) _
    linarith
  have hden1_pos : 0 < M0 ^ 2 + x ^ 2 := by nlinarith
  have hden2_pos : 0 < M0 ^ 2 - x ^ 2 := by nlinarith
  have halg : ((M0 - x) ^ (-3 : ℤ) - (M0 + x) ^ (-3 : ℤ)) /
      ((M0 - x) ^ (-2 : ℤ) + (M0 + x) ^ (-2 : ℤ)) =
      (3 * M0 ^ 2 * x + x ^ 3) / ((M0 ^ 2 + x ^ 2) * (M0 ^ 2 - x ^ 2)) := by
    have h1 : M0 - x ≠ 0 := by linarith
    have h2 : M0 + x ≠ 0 := by linarith
    have h3a : M0 ^ 2 + x ^ 2 ≠ 0 := ne_of_gt hden1_pos
    have h3b : M0 ^ 2 - x ^ 2 ≠ 0 := ne_of_gt hden2_pos
    have h4 : (M0 - x) ^ (-2 : ℤ) + (M0 + x) ^ (-2 : ℤ) ≠ 0 := ne_of_gt hsum_pos
    simp only [zpow_neg, zpow_ofNat] at h4 ⊢
    field_simp [h1, h2, h3a, h3b, h4]
    ring
  have hratio_lt : ((M0 - x) ^ (-3 : ℤ) - (M0 + x) ^ (-3 : ℤ)) /
      ((M0 - x) ^ (-2 : ℤ) + (M0 + x) ^ (-2 : ℤ)) <
      Real.pi * (Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ)) := by
    rw [halg]
    have h32 : (3 : ℝ) / 2 * x < Real.pi ^ 2 * x := mul_lt_mul_of_pos_right hpi_gt hx0
    linarith
  rw [div_lt_iff₀ hsum_pos] at hratio_lt
  have hmul : (M0 - x) ^ (-3 : ℤ) - (M0 + x) ^ (-3 : ℤ) <
      Real.pi * Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ) *
      ((M0 - x) ^ (-2 : ℤ) + (M0 + x) ^ (-2 : ℤ)) := by
    simpa [mul_div_assoc] using hratio_lt
  have hfinal := mul_lt_mul_of_pos_left hmul
    (mul_pos (by norm_num : (0 : ℝ) < 2) (sq_pos_of_pos hsin_pos))
  have hsin_ne : Real.sin (Real.pi * θ) ≠ 0 := ne_of_gt hsin_pos
  have hrhs_simp : 2 * Real.sin (Real.pi * θ) ^ 2 *
      (Real.pi * Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ) *
        ((M0 - x) ^ (-2 : ℤ) + (M0 + x) ^ (-2 : ℤ))) =
      2 * Real.sin (Real.pi * θ) * (Real.cos (Real.pi * θ) * Real.pi) *
        ((M0 - x) ^ (-2 : ℤ) + (M0 + x) ^ (-2 : ℤ)) := by
    field_simp [hsin_ne]
  rw [hrhs_simp] at hfinal
  rw [hA_eq, hB_eq]
  linarith

/-- Strict monotonicity of `fm m` on `[0, 1/2]` for every `m ≥ 1`. -/
theorem fm_strict_mono {m : ℕ} (hm : 1 ≤ m) :
    StrictMonoOn (fm m) (Set.Icc 0 (1 / 2)) := by
  have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcont : ContinuousOn (fm m) (Set.Icc 0 (1 / 2)) := by
    intro θ hθ
    have hA_ne : (m : ℝ) + θ ≠ 0 := by linarith [hθ.1]
    have hB_ne : (m : ℝ) + 1 - θ ≠ 0 := by linarith [hθ.2]
    have hc1 : ContinuousAt (fun t => (Real.sin (Real.pi * t)) ^ 2) θ :=
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).continuousAt
    have hc2 : ContinuousAt (fun t => ((m : ℝ) + t) ^ (-2 : ℤ)) θ :=
      (continuousAt_zpow₀ _ (-2 : ℤ) (Or.inl hA_ne)).comp (continuousAt_const.add continuousAt_id)
    have hc3 : ContinuousAt (fun t => ((m : ℝ) + 1 - t) ^ (-2 : ℤ)) θ :=
      (continuousAt_zpow₀ _ (-2 : ℤ) (Or.inl hB_ne)).comp (continuousAt_const.sub continuousAt_id)
    exact (hc1.mul (hc2.add hc3)).continuousWithinAt
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2)) hcont
  intro θ hθ
  rw [interior_Icc] at hθ
  rcases fm_hasDerivAt_pos hm hθ.1 hθ.2 with ⟨d, hd_pos, hd⟩
  rw [hd.deriv]
  exact hd_pos

/-- Even-index Karamata partial-sum tail monotonicity on `[0, 1/2]`. -/
theorem even_tail_finset_strict_mono {K N : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N)
    {θ1 θ2 : ℝ} (hθ1 : 0 ≤ θ1) (h12 : θ1 < θ2) (hθ2 : θ2 ≤ 1 / 2) :
    ∑ m ∈ Finset.Icc K N, fm m θ1 < ∑ m ∈ Finset.Icc K N, fm m θ2 := by
  apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Icc.mpr hKN)
  intro m hm
  have hm1 : 1 ≤ m := le_trans hK (Finset.mem_Icc.mp hm).1
  exact fm_strict_mono hm1 ⟨hθ1, le_trans (le_of_lt h12) hθ2⟩
    ⟨le_trans hθ1 (le_of_lt h12), hθ2⟩ h12

/-- Odd-index Karamata partial-sum tail monotonicity on `[0, 1/2]`. -/
theorem odd_tail_finset_strict_mono {K N : ℕ} (hKN : K + 1 ≤ N)
    {θ1 θ2 : ℝ} (hθ1 : 0 ≤ θ1) (h12 : θ1 < θ2) (hθ2 : θ2 ≤ 1 / 2) :
    (Real.sin (Real.pi * θ1) / ((K : ℝ) + 1 - θ1)) ^ 2 +
      ∑ m ∈ Finset.Icc (K + 1) N, fm m θ1 <
    (Real.sin (Real.pi * θ2) / ((K : ℝ) + 1 - θ2)) ^ 2 +
      ∑ m ∈ Finset.Icc (K + 1) N, fm m θ2 := by
  have hlead := S010Wall2CarryRenormV2.karamata_odd_leading_term_strict_mono K hθ1 h12 hθ2
  have hsin1_nn : 0 ≤ Real.sin (Real.pi * θ1) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (le_of_lt Real.pi_pos) hθ1)
      (by nlinarith [Real.pi_pos])
  have hden1_pos : 0 < (K : ℝ) + 1 - θ1 := by
    have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    linarith
  have hq1_nn : 0 ≤ Real.sin (Real.pi * θ1) / ((K : ℝ) + 1 - θ1) :=
    div_nonneg hsin1_nn (le_of_lt hden1_pos)
  have hsq : (Real.sin (Real.pi * θ1) / ((K : ℝ) + 1 - θ1)) ^ 2 <
      (Real.sin (Real.pi * θ2) / ((K : ℝ) + 1 - θ2)) ^ 2 := by
    nlinarith
  have htail := even_tail_finset_strict_mono (Nat.succ_pos K) hKN hθ1 h12 hθ2
  linarith

#print axioms fm_strict_mono
#print axioms even_tail_finset_strict_mono
#print axioms odd_tail_finset_strict_mono

end S010Wall2HaMonotonicityV3
