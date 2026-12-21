import Mathlib
import DigitSums.H4P.Q13060.Spec

/-! # Q13060 Entropy: the elementary steps of `lem:cfh-stable` (Jensen / entropy stability).

Proved here (no sorry):
* `entropy_ge`: `x log x - x + 1 ≥ (x-1)²/(2C)` on `[0,C]`, `C ≥ 1`;
* `jensen_step`: `∫ F ∏ G_j ≥ exp (∑_j ∫ (G_j log G_j - G_j + 1))` for `G_j = E[F | I(T_j)]`
  (in the form `IsInvProj`), probability measure `μ`, `F,G_j ∈ [0,C]`, `∫F = 1`;
* `cs_step`: `∫ (G-1)² ≥ τ²` from `∫ (F-1)U ≥ τ`, `U` bounded by 1 and invariant;
* `stable_lower_bound`: `∫ F ∏ G_j ≥ 1 + τ²/(2C)`;
* `cfh_fixed_system`: with `Lit_CFH11`, for every fixed system the Cesàro liminf is `≥ 1 + τ²/(2C) - ε`. -/

namespace Q13060
open MeasureTheory Real

/-! ### The pointwise entropy inequality -/

theorem entropy_ge {C x : ℝ} (hC : 1 ≤ C) (hx : 0 ≤ x) (hxC : x ≤ C) :
    (x - 1) ^ 2 / (2 * C) ≤ x * Real.log x - x + 1 := by
  set g : ℝ → ℝ := fun t => t * Real.log t - t + 1 - (t - 1) ^ 2 / (2 * C) with hg
  have hCpos : 0 < C := by linarith
  have hgc : Continuous g := by
    have : Continuous fun t : ℝ => t * Real.log t := Real.continuous_mul_log
    simp only [hg]; fun_prop
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt g (Real.log t - (t - 1) / C) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log t + 1) t :=
      Real.hasDerivAt_mul_log ht.ne'
    have h2 : HasDerivAt (fun t : ℝ => (t - 1) ^ 2 / (2 * C)) ((2 * (t - 1)) / (2 * C)) t := by
      have := ((hasDerivAt_id t).sub_const 1).pow 2
      simpa using this.div_const (2 * C)
    have h3 := (((h1.sub (hasDerivAt_id' t)).add_const 1).sub h2)
    refine h3.congr_deriv ?_
    field_simp
    ring
  have g1 : g 1 = 0 := by simp [hg]
  have hxg : g x ≥ 0 := by
    rcases le_total x 1 with h | h
    · -- antitone on [0,1]
      have hanti : AntitoneOn g (Set.Icc 0 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hgc.continuousOn
        · intro t ht
          rw [interior_Icc] at ht
          exact (hderiv t ht.1).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hderiv t ht.1).deriv]
          have h1 := Real.log_le_sub_one_of_pos ht.1
          have h2 : (t - 1) ≤ (t - 1) / C := by
            rw [le_div_iff₀ hCpos]; nlinarith [ht.2]
          linarith
      have := hanti ⟨hx, h⟩ ⟨zero_le_one, le_refl _⟩ h
      linarith
    · have hmono : MonotoneOn g (Set.Icc 1 C) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 1 C) hgc.continuousOn
        · intro t ht
          rw [interior_Icc] at ht
          exact (hderiv t (by linarith [ht.1])).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have htpos : 0 < t := by linarith [ht.1]
          rw [(hderiv t htpos).deriv]
          have h1 := Real.one_sub_inv_le_log_of_pos htpos
          have h2 : (t - 1) / C ≤ (t - 1) / t := by
            apply div_le_div_of_nonneg_left (by linarith [ht.1]) htpos ht.2.le
          have h3 : (t - 1) / t = 1 - t⁻¹ := by field_simp
          linarith
      have := hmono ⟨le_refl _, hC⟩ ⟨h, hxC⟩ h
      linarith
  have : g x = x * Real.log x - x + 1 - (x - 1) ^ 2 / (2 * C) := rfl
  linarith

/-! ### Measure-theoretic steps -/

section
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]

private lemma bdd_int {f : Y → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall fun y => by
    simpa [Real.norm_eq_abs] using hB y)

/-- the key identity: `∫ F φ(G_j) = ∫ G_j φ(G_j)` for a bounded measurable `φ`. -/
private lemma invproj_log {T : Y → Y} {F G : Y → ℝ} (h : IsInvProj μ T F G) {δ C : ℝ}
    (hδ : 0 < δ) (hG : ∀ y, 0 ≤ G y ∧ G y ≤ C) :
    ∫ y, F y * Real.log (G y + δ) ∂μ = ∫ y, G y * Real.log (G y + δ) ∂μ := by
  obtain ⟨hGm, hGinv, hid⟩ := h
  apply hid
  · exact (hGm.add_const δ).log
  · refine ⟨|Real.log δ| + |Real.log (C + δ)|, fun y => ?_⟩
    have h0 := (hG y).1
    have h1 := (hG y).2
    have hlow : Real.log δ ≤ Real.log (G y + δ) :=
      Real.log_le_log hδ (by linarith)
    have hup : Real.log (G y + δ) ≤ Real.log (C + δ) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [abs_le]; constructor
    · have := neg_abs_le (Real.log δ); have := abs_nonneg (Real.log (C + δ)); linarith
    · have := le_abs_self (Real.log (C + δ)); have := abs_nonneg (Real.log δ); linarith
  · filter_upwards [hGinv] with y hy
    simp only [Function.comp] at hy ⊢
    rw [hy]

/-- tangent-line (Jensen) step at fixed `δ`. -/
private lemma tangent_step {F g : Y → ℝ} (hF : Measurable F) (hg : Measurable g)
    {C B : ℝ} (hF0 : ∀ y, 0 ≤ F y ∧ F y ≤ C) (hgB : ∀ y, |g y| ≤ B)
    (hF1 : ∫ y, F y ∂μ = 1) :
    Real.exp (∫ y, F y * g y ∂μ) ≤ ∫ y, F y * Real.exp (g y) ∂μ := by
  set c := ∫ y, F y * g y ∂μ with hc
  have hFi : Integrable F μ := bdd_int hF (B := C) (fun y => by
    rw [abs_of_nonneg (hF0 y).1]; exact (hF0 y).2)
  have hFg : Integrable (fun y => F y * g y) μ := bdd_int (hF.mul hg) (B := C * B) (fun y => by
    rw [abs_mul, abs_of_nonneg (hF0 y).1]
    exact mul_le_mul (hF0 y).2 (hgB y) (abs_nonneg _) (by linarith [(hF0 y).1, (hF0 y).2, abs_nonneg (g y), hgB y]))
  have hFe : Integrable (fun y => F y * Real.exp (g y)) μ := by
    refine bdd_int (hF.mul hg.exp) (B := C * Real.exp B) (fun y => ?_)
    rw [abs_mul, abs_of_nonneg (hF0 y).1, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hF0 y).2 (Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hgB y)))
      (Real.exp_pos _).le (by linarith [(hF0 y).1, (hF0 y).2])
  have key : ∀ y, F y * (Real.exp c * (1 + g y - c)) ≤ F y * Real.exp (g y) := by
    intro y
    apply mul_le_mul_of_nonneg_left _ (hF0 y).1
    have := Real.add_one_le_exp (g y - c)
    have h2 : Real.exp (g y) = Real.exp c * Real.exp (g y - c) := by
      rw [← Real.exp_add]; ring_nf
    rw [h2]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have hint : ∫ y, F y * (Real.exp c * (1 + g y - c)) ∂μ = Real.exp c := by
    have : ∀ y, F y * (Real.exp c * (1 + g y - c))
        = Real.exp c * (F y + F y * g y - c * F y) := fun y => by ring
    have hA : Integrable (fun y => F y + F y * g y) μ := hFi.add hFg
    have hB : Integrable (fun y => c * F y) μ := hFi.const_mul c
    rw [show (fun y => F y * (Real.exp c * (1 + g y - c)))
        = fun y => Real.exp c * ((F y + F y * g y) - c * F y) from funext this]
    rw [integral_const_mul, integral_sub hA hB, integral_add hFi hFg, integral_const_mul, hF1]
    simp only [← hc]; ring
  calc Real.exp c = ∫ y, F y * (Real.exp c * (1 + g y - c)) ∂μ := hint.symm
    _ ≤ _ := integral_mono (by
        have : Integrable (fun y => Real.exp c * (F y + F y * g y - c * F y)) μ :=
          (((hFi.add hFg).sub (hFi.const_mul c)).const_mul _)
        refine this.congr (Filter.Eventually.of_forall fun y => ?_)
        simp only; ring) hFe key


/-! ### the limit `δ → 0⁺` -/

private lemma tendsto_glog {G : Y → ℝ} (hG : Measurable G) {C : ℝ} (hC : 0 ≤ C)
    (hG0 : ∀ y, 0 ≤ G y ∧ G y ≤ C) :
    Filter.Tendsto (fun δ : ℝ => ∫ y, G y * Real.log (G y + δ) ∂μ) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ y, G y * Real.log (G y) ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C * (C + 1) + 1) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun δ =>
      (hG.mul (hG.add_const δ).log).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with δ hδ
    refine Filter.Eventually.of_forall fun y => ?_
    have h0 := (hG0 y).1
    have h1 := (hG0 y).2
    have hpos : 0 < G y + δ := by linarith [hδ.1]
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have := Real.one_sub_inv_le_log_of_pos hpos
      have h2 : G y / (G y + δ) ≤ 1 := by
        rw [div_le_one hpos]; linarith [hδ.1]
      have h3 : G y * (1 - (G y + δ)⁻¹) = G y - G y / (G y + δ) := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left this h0]
    · have := Real.log_le_sub_one_of_pos hpos
      nlinarith [mul_le_mul_of_nonneg_left this h0, hδ.2]
  · exact integrable_const _
  · refine Filter.Eventually.of_forall fun y => ?_
    rcases (hG0 y).1.eq_or_lt with h | h
    · rw [← h]; simp
    · have hc : ContinuousAt (fun δ : ℝ => G y * Real.log (G y + δ)) 0 :=
        continuousAt_const.mul ((continuousAt_const.add continuousAt_id).log (by simp; exact h.ne'))
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
      simpa using this

private lemma tendsto_prod {d : ℕ} {F : Y → ℝ} {G : Fin d → Y → ℝ} (hF : Measurable F)
    (hG : ∀ j, Measurable (G j)) {C : ℝ} (hC : 0 ≤ C) (hF0 : ∀ y, 0 ≤ F y ∧ F y ≤ C)
    (hG0 : ∀ j y, 0 ≤ G j y ∧ G j y ≤ C) :
    Filter.Tendsto (fun δ : ℝ => ∫ y, F y * ∏ j, (G j y + δ) ∂μ) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ y, F y * ∏ j, G j y ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C * (C + 1) ^ d) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun δ =>
      (hF.mul (Finset.measurable_prod _ fun j _ => (hG j).add_const δ)).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with δ hδ
    refine Filter.Eventually.of_forall fun y => ?_
    have hF1 := hF0 y
    have hprod : ∏ j, (G j y + δ) ≤ (C + 1) ^ d := by
      calc ∏ j, (G j y + δ) ≤ ∏ _j : Fin d, (C + 1) :=
            Finset.prod_le_prod₀ (s := Finset.univ) (f := fun j => G j y + δ) (g := fun _ => C + 1)
              (fun j _ => by linarith [(hG0 j y).1, hδ.1])
              (fun j _ => by linarith [(hG0 j y).2, hδ.2])
        _ = (C + 1) ^ d := by simp
    have hprod0 : 0 ≤ ∏ j, (G j y + δ) :=
      Finset.prod_nonneg fun j _ => by linarith [(hG0 j y).1, hδ.1]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hF1.1 hprod0)]
    exact mul_le_mul hF1.2 hprod hprod0 (by linarith [hF1.1, hF1.2])
  · exact integrable_const _
  · refine Filter.Eventually.of_forall fun y => ?_
    have hc : Continuous (fun δ : ℝ => F y * ∏ j, (G j y + δ)) := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    simpa using this

/-- **Jensen / entropy step** of `lem:cfh-stable`:
`∫ F ∏ F_j ≥ exp (∑_j ∫ (F_j log F_j - F_j + 1))`. -/
theorem jensen_step {d : ℕ} {T : Fin d → Y → Y} {F : Y → ℝ} {G : Fin d → Y → ℝ} {C : ℝ}
    (hC : 1 ≤ C) (hF : Measurable F) (hF0 : ∀ y, 0 ≤ F y ∧ F y ≤ C) (hF1 : ∫ y, F y ∂μ = 1)
    (hG : ∀ j, IsInvProj μ (T j) F (G j)) (hG0 : ∀ j y, 0 ≤ G j y ∧ G j y ≤ C) :
    Real.exp (∑ j, ∫ y, (G j y * Real.log (G j y) - G j y + 1) ∂μ) ≤
      ∫ y, F y * ∏ j, G j y ∂μ := by
  have hGm : ∀ j, Measurable (G j) := fun j => (hG j).1
  have hGint : ∀ j, ∫ y, G j y ∂μ = 1 := by
    intro j
    have := (hG j).2.2 (fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩
      (Filter.Eventually.of_forall fun _ => rfl)
    simpa [hF1] using this.symm
  have hCnn : 0 ≤ C := by linarith
  -- the sum of integrals of `G log G - G + 1` equals the sum of `∫ G log G`
  have hGlogint : ∀ j, Integrable (fun y => G j y * Real.log (G j y)) μ := by
    intro j
    refine bdd_int ((hGm j).mul (hGm j).log) (B := C * C + 1) (fun y => ?_)
    have h1 := (hG0 j y).2
    rcases (hG0 j y).1.eq_or_lt with h | h
    · rw [← h]; simp; nlinarith
    · have hl1 := Real.one_sub_inv_le_log_of_pos h
      have hl2 := Real.log_le_sub_one_of_pos h
      have e : G j y * (1 - (G j y)⁻¹) = G j y - 1 := by field_simp
      rw [abs_le]; constructor
      · nlinarith [mul_le_mul_of_nonneg_left hl1 h.le]
      · nlinarith [mul_le_mul_of_nonneg_left hl2 h.le]
  have hconv : ∑ j, ∫ y, (G j y * Real.log (G j y) - G j y + 1) ∂μ
      = ∑ j, ∫ y, G j y * Real.log (G j y) ∂μ := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hGi : Integrable (G j) μ := bdd_int (hGm j) (B := C) (fun y => by
      rw [abs_of_nonneg (hG0 j y).1]; exact (hG0 j y).2)
    have e1 : ∫ y, (G j y * Real.log (G j y) - G j y + 1) ∂μ
        = ∫ y, (G j y * Real.log (G j y) - G j y) ∂μ + ∫ _y, (1:ℝ) ∂μ :=
      integral_add (f := fun y => G j y * Real.log (G j y) - G j y) (g := fun _ => (1:ℝ))
        ((hGlogint j).sub hGi) (integrable_const _)
    have e2 : ∫ y, (G j y * Real.log (G j y) - G j y) ∂μ
        = ∫ y, G j y * Real.log (G j y) ∂μ - ∫ y, G j y ∂μ :=
      integral_sub (f := fun y => G j y * Real.log (G j y)) (g := G j) (hGlogint j) hGi
    rw [e1, e2, hGint j]
    simp
  rw [hconv]
  -- the inequality for each `δ ∈ (0,1]`
  have hδ : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      Real.exp (∑ j, ∫ y, G j y * Real.log (G j y + δ) ∂μ) ≤
        ∫ y, F y * ∏ j, (G j y + δ) ∂μ := by
    intro δ hδ0 hδ1
    set g : Y → ℝ := fun y => ∑ j, Real.log (G j y + δ) with hgdef
    have hgm : Measurable g := Finset.measurable_sum _ fun j _ => ((hGm j).add_const δ).log
    have hgB : ∀ y, |g y| ≤ d * (|Real.log δ| + |Real.log (C + δ)|) := by
      intro y
      calc |g y| ≤ ∑ j, |Real.log (G j y + δ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin d, (|Real.log δ| + |Real.log (C + δ)|) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h0 := (hG0 j y).1
          have h1 := (hG0 j y).2
          have hlow : Real.log δ ≤ Real.log (G j y + δ) := Real.log_le_log hδ0 (by linarith)
          have hup : Real.log (G j y + δ) ≤ Real.log (C + δ) :=
            Real.log_le_log (by linarith) (by linarith)
          rw [abs_le]; constructor
          · have := neg_abs_le (Real.log δ); have := abs_nonneg (Real.log (C + δ)); linarith
          · have := le_abs_self (Real.log (C + δ)); have := abs_nonneg (Real.log δ); linarith
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h := tangent_step hF hgm hF0 hgB hF1
    have hint : ∫ y, F y * g y ∂μ = ∑ j, ∫ y, G j y * Real.log (G j y + δ) ∂μ := by
      simp only [hgdef, Finset.mul_sum]
      have hbd : ∀ j, ∀ y, |F y * Real.log (G j y + δ)| ≤ C * (|Real.log δ| + |Real.log (C + δ)|) := by
        intro j y
        have h0 := (hG0 j y).1
        have h1 := (hG0 j y).2
        have hlow : Real.log δ ≤ Real.log (G j y + δ) := Real.log_le_log hδ0 (by linarith)
        have hup : Real.log (G j y + δ) ≤ Real.log (C + δ) :=
          Real.log_le_log (by linarith) (by linarith)
        rw [abs_mul, abs_of_nonneg (hF0 y).1]
        refine mul_le_mul (hF0 y).2 ?_ (abs_nonneg _) hCnn
        rw [abs_le]; constructor
        · have := neg_abs_le (Real.log δ); have := abs_nonneg (Real.log (C + δ)); linarith
        · have := le_abs_self (Real.log (C + δ)); have := abs_nonneg (Real.log δ); linarith
      rw [integral_finsetSum]
      · exact Finset.sum_congr rfl fun j _ => invproj_log (hG j) hδ0 (hG0 j)
      · intro j _
        exact bdd_int (hF.mul ((hGm j).add_const δ).log) (hbd j)
    have hexp : ∀ y, Real.exp (g y) = ∏ j, (G j y + δ) := by
      intro y
      simp only [hgdef]
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun j _ => Real.exp_log (by linarith [(hG0 j y).1])
    rw [hint] at h
    simpa [hexp] using h
  -- pass to the limit
  have hL1 : Filter.Tendsto (fun δ : ℝ => Real.exp (∑ j, ∫ y, G j y * Real.log (G j y + δ) ∂μ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (∑ j, ∫ y, G j y * Real.log (G j y) ∂μ))) :=
    (Real.continuous_exp.tendsto _).comp
      (tendsto_finsetSum _ fun j _ => tendsto_glog (hGm j) hCnn (hG0 j))
  have hL2 := tendsto_prod (μ := μ) hF hGm hCnn hF0 hG0
  refine le_of_tendsto_of_tendsto hL1 hL2 ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with δ hδ'
  exact hδ δ hδ'.1 hδ'.2.le


/-- **Cauchy–Schwarz step**: `∫ (F-1) U ≥ τ ≥ 0` forces `∫ (G₀-1)² ≥ τ²`
(`G₀ = E[F | I(T₀)]`, `U` invariant with `|U| ≤ 1`). -/
theorem cs_step {T : Y → Y} {F G U : Y → ℝ} {C τ : ℝ} (hC : 0 ≤ C) (hF : Measurable F)
    (hF0 : ∀ y, 0 ≤ F y ∧ F y ≤ C) (hG : IsInvProj μ T F G)
    (hG0 : ∀ y, 0 ≤ G y ∧ G y ≤ C) (hU : Measurable U) (hUb : ∀ y, |U y| ≤ 1)
    (hUinv : U ∘ T =ᵐ[μ] U) (hτ0 : 0 ≤ τ) (hτ : τ ≤ ∫ y, (F y - 1) * U y ∂μ) :
    τ ^ 2 ≤ ∫ y, (G y - 1) ^ 2 ∂μ := by
  have hGm := hG.1
  have hFi : Integrable F μ := bdd_int hF (B := C) (fun y => by
    rw [abs_of_nonneg (hF0 y).1]; exact (hF0 y).2)
  have hGi : Integrable G μ := bdd_int hGm (B := C) (fun y => by
    rw [abs_of_nonneg (hG0 y).1]; exact (hG0 y).2)
  have hUi : Integrable U μ := bdd_int hU hUb
  have hFU : Integrable (fun y => F y * U y) μ := bdd_int (hF.mul hU) (B := C) (fun y => by
    rw [abs_mul, abs_of_nonneg (hF0 y).1]
    calc F y * |U y| ≤ C * 1 := mul_le_mul (hF0 y).2 (hUb y) (abs_nonneg _) hC
      _ = C := mul_one C)
  have hGU : Integrable (fun y => G y * U y) μ := bdd_int (hGm.mul hU) (B := C) (fun y => by
    rw [abs_mul, abs_of_nonneg (hG0 y).1]
    calc G y * |U y| ≤ C * 1 := mul_le_mul (hG0 y).2 (hUb y) (abs_nonneg _) hC
      _ = C := mul_one C)
  have hid : ∫ y, F y * U y ∂μ = ∫ y, G y * U y ∂μ :=
    hG.2.2 U hU ⟨1, hUb⟩ hUinv
  have hFm1 : ∫ y, (F y - 1) * U y ∂μ = ∫ y, G y * U y ∂μ - ∫ y, U y ∂μ := by
    rw [← hid, ← integral_sub hFU hUi]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by simp only; ring)
  have hGm1 : ∫ y, (G y - 1) * U y ∂μ = ∫ y, G y * U y ∂μ - ∫ y, U y ∂μ := by
    rw [← integral_sub hGU hUi]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by simp only; ring)
  have hB : τ ≤ ∫ y, (G y - 1) * U y ∂μ := by rw [hGm1, ← hFm1]; exact hτ
  -- integrability of the three terms
  have i1 : Integrable (fun y => (G y - 1) ^ 2) μ :=
    bdd_int ((hGm.sub_const 1).pow_const 2) (B := (C + 1) ^ 2) (fun y => by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [(hG0 y).1, (hG0 y).2])
  have i2 : Integrable (fun y => (G y - 1) * U y) μ :=
    bdd_int ((hGm.sub_const 1).mul hU) (B := C + 1) (fun y => by
      rw [abs_mul]
      calc |G y - 1| * |U y| ≤ (C + 1) * 1 :=
            mul_le_mul (by rw [abs_le]; constructor <;> linarith [(hG0 y).1, (hG0 y).2])
              (hUb y) (abs_nonneg _) (by linarith)
        _ = C + 1 := mul_one _)
  have i3 : Integrable (fun y => U y ^ 2) μ :=
    bdd_int (hU.pow_const 2) (B := 1) (fun y => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have := hUb y; rw [abs_le] at this; nlinarith [this.1, this.2])
  have hD : ∫ y, U y ^ 2 ∂μ ≤ 1 := by
    calc ∫ y, U y ^ 2 ∂μ ≤ ∫ _y, (1:ℝ) ∂μ :=
          integral_mono i3 (integrable_const _) (fun y => by
            have := hUb y; rw [abs_le] at this; nlinarith [this.1, this.2])
      _ = 1 := by simp
  have hexp : ∫ y, (G y - 1 - τ * U y) ^ 2 ∂μ =
      ∫ y, (G y - 1) ^ 2 ∂μ - 2 * τ * ∫ y, (G y - 1) * U y ∂μ + τ ^ 2 * ∫ y, U y ^ 2 ∂μ := by
    have e : (fun y => (G y - 1 - τ * U y) ^ 2) =
        fun y => ((G y - 1) ^ 2 - (2 * τ) * ((G y - 1) * U y)) + τ ^ 2 * U y ^ 2 := by
      funext y; ring
    have a1 : ∫ y, (((G y - 1) ^ 2 - (2 * τ) * ((G y - 1) * U y)) + τ ^ 2 * U y ^ 2) ∂μ
        = ∫ y, ((G y - 1) ^ 2 - (2 * τ) * ((G y - 1) * U y)) ∂μ + ∫ y, τ ^ 2 * U y ^ 2 ∂μ :=
      integral_add (f := fun y => (G y - 1) ^ 2 - (2 * τ) * ((G y - 1) * U y))
        (g := fun y => τ ^ 2 * U y ^ 2) (i1.sub (i2.const_mul _)) (i3.const_mul _)
    have a2 : ∫ y, ((G y - 1) ^ 2 - (2 * τ) * ((G y - 1) * U y)) ∂μ
        = ∫ y, (G y - 1) ^ 2 ∂μ - ∫ y, (2 * τ) * ((G y - 1) * U y) ∂μ :=
      integral_sub (f := fun y => (G y - 1) ^ 2) (g := fun y => (2 * τ) * ((G y - 1) * U y))
        i1 (i2.const_mul _)
    rw [e, a1, a2, integral_const_mul, integral_const_mul]
  have hnn : 0 ≤ ∫ y, (G y - 1 - τ * U y) ^ 2 ∂μ := integral_nonneg fun y => sq_nonneg _
  rw [hexp] at hnn
  nlinarith [mul_le_mul_of_nonneg_left hB hτ0, mul_le_mul_of_nonneg_left hD (sq_nonneg τ)]

/-- **the lower bound of `lem:cfh-stable`**: `∫ F ∏ F_j ≥ 1 + τ²/(2C)`. -/
theorem stable_lower_bound {d : ℕ} (hd : 0 < d) {T : Fin d → Y → Y} {F U : Y → ℝ}
    {G : Fin d → Y → ℝ} {C τ : ℝ} (hC : 1 ≤ C) (hF : Measurable F)
    (hF0 : ∀ y, 0 ≤ F y ∧ F y ≤ C) (hF1 : ∫ y, F y ∂μ = 1)
    (hG : ∀ j, IsInvProj μ (T j) F (G j)) (hG0 : ∀ j y, 0 ≤ G j y ∧ G j y ≤ C)
    (hU : Measurable U) (hUb : ∀ y, |U y| ≤ 1) (hUinv : U ∘ T ⟨0, hd⟩ =ᵐ[μ] U)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ ∫ y, (F y - 1) * U y ∂μ) :
    1 + τ ^ 2 / (2 * C) ≤ ∫ y, F y * ∏ j, G j y ∂μ := by
  have hCpos : 0 < C := by linarith
  have hGm : ∀ j, Measurable (G j) := fun j => (hG j).1
  have hGint : ∀ j, ∫ y, G j y ∂μ = 1 := by
    intro j
    have := (hG j).2.2 (fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩
      (Filter.Eventually.of_forall fun _ => rfl)
    simpa [hF1] using this.symm
  have hJ := jensen_step hC hF hF0 hF1 hG hG0
  -- termwise lower bound on the entropy integrals
  have hGi : ∀ j, Integrable (G j) μ := fun j => bdd_int (hGm j) (B := C) (fun y => by
    rw [abs_of_nonneg (hG0 j y).1]; exact (hG0 j y).2)
  have hterm : ∀ j, ∫ y, (G j y - 1) ^ 2 / (2 * C) ∂μ ≤
      ∫ y, (G j y * Real.log (G j y) - G j y + 1) ∂μ := by
    intro j
    have i1 : Integrable (fun y => (G j y - 1) ^ 2 / (2 * C)) μ :=
      bdd_int (((hGm j).sub_const 1).pow_const 2 |>.div_const _) (B := (C + 1) ^ 2 / (2 * C))
        (fun y => by
          rw [abs_of_nonneg (by positivity)]
          apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith [(hG0 j y).1, (hG0 j y).2])
    have i2 : Integrable (fun y => G j y * Real.log (G j y) - G j y + 1) μ := by
      refine bdd_int (((hGm j).mul (hGm j).log).sub (hGm j) |>.add_const 1) (B := C * C + C + 2)
        (fun y => ?_)
      have h1 := (hG0 j y).2
      rcases (hG0 j y).1.eq_or_lt with h | h
      · rw [← h]; simp; nlinarith
      · have hl1 := Real.one_sub_inv_le_log_of_pos h
        have hl2 := Real.log_le_sub_one_of_pos h
        have e : G j y * (1 - (G j y)⁻¹) = G j y - 1 := by field_simp
        rw [abs_le]; constructor
        · nlinarith [mul_le_mul_of_nonneg_left hl1 h.le]
        · nlinarith [mul_le_mul_of_nonneg_left hl2 h.le]
    exact integral_mono i1 i2 fun y => by
      have := entropy_ge hC (hG0 j y).1 (hG0 j y).2
      simpa using this
  have hsq : ∀ j, 0 ≤ ∫ y, (G j y - 1) ^ 2 / (2 * C) ∂μ :=
    fun j => integral_nonneg fun y => by positivity
  have h0 := cs_step (hC := by linarith) hF hF0 (hG ⟨0, hd⟩) (hG0 ⟨0, hd⟩) hU hUb hUinv hτ0 hτ
  have hbase : τ ^ 2 / (2 * C) ≤ ∫ y, (G ⟨0, hd⟩ y - 1) ^ 2 / (2 * C) ∂μ := by
    have : ∫ y, (G ⟨0, hd⟩ y - 1) ^ 2 / (2 * C) ∂μ = (∫ y, (G ⟨0, hd⟩ y - 1) ^ 2 ∂μ) / (2 * C) :=
      integral_div _ _
    rw [this]
    exact div_le_div_of_nonneg_right h0 (by positivity)
  have hsum : τ ^ 2 / (2 * C) ≤ ∑ j, ∫ y, (G j y * Real.log (G j y) - G j y + 1) ∂μ := by
    calc τ ^ 2 / (2 * C) ≤ ∫ y, (G ⟨0, hd⟩ y - 1) ^ 2 / (2 * C) ∂μ := hbase
      _ ≤ ∑ j, ∫ y, (G j y - 1) ^ 2 / (2 * C) ∂μ :=
          Finset.single_le_sum (f := fun j => ∫ y, (G j y - 1) ^ 2 / (2 * C) ∂μ)
            (fun j _ => hsq j) (Finset.mem_univ _)
      _ ≤ _ := Finset.sum_le_sum fun j _ => hterm j
  have := Real.add_one_le_exp (∑ j, ∫ y, (G j y * Real.log (G j y) - G j y + 1) ∂μ)
  linarith

/-- **Fixed-system form of `lem:cfh-stable`** from `Lit_CFH11`: for every fixed system
with conditional expectations `G_j` (given), some `t ≥ 1` has Cesàro liminf `≥ 1 + τ²/(2C) - ε`.
(The uniformisation `S_max` by weak-* compactness is NOT in this file.) -/
theorem cfh_fixed_system (hL : Lit_CFH11) {d : ℕ} (hd : 0 < d) {T : Fin d → Y → Y} {F U : Y → ℝ}
    {G : Fin d → Y → ℝ} {C τ : ℝ} (hC : 1 ≤ C)
    (hTm : ∀ j, MeasurePreserving (T j) μ μ) (hcomm : ∀ i j, T i ∘ T j = T j ∘ T i)
    (hF : Measurable F)
    (hF0 : ∀ y, 0 ≤ F y ∧ F y ≤ C) (hF1 : ∫ y, F y ∂μ = 1)
    (hG : ∀ j, IsInvProj μ (T j) F (G j)) (hG0 : ∀ j y, 0 ≤ G j y ∧ G j y ≤ C)
    (hU : Measurable U) (hUb : ∀ y, |U y| ≤ 1) (hUinv : U ∘ T ⟨0, hd⟩ =ᵐ[μ] U)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ ∫ y, (F y - 1) * U y ∂μ) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℕ, 1 ≤ t ∧ 1 + τ ^ 2 / (2 * C) - ε ≤
      Filter.liminf (fun M : ℕ => (1 / (M : ℝ)) * ∑ m ∈ Finset.Icc 1 M,
        ∫ y, F y * ∏ j : Fin d, F ((T j)^[(t * m) ^ (j.val + 1)] y) ∂μ) Filter.atTop := by
  obtain ⟨t, ht, hlim⟩ := hL d C Y μ T hTm hcomm F G hF hF0 hG ε hε
  exact ⟨t, ht, le_trans (by linarith [stable_lower_bound hd hC hF hF0 hF1 hG hG0 hU hUb hUinv hτ0 hτ])
    hlim⟩

end
end Q13060
