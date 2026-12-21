import DigitSums.H1.SH.MellinGInv
import DigitSums.H1.UncondTwoSided

/-!
# R2: Mellin data of `x ↦ w_I(x) G_Δ(log_b x)` (Q13191)

`G_Δ = smoothG g φ Δ` with `g` piecewise constant (`PwConst g D`, `|D|` jumps per period),
`F(x) = w_I(x) G_Δ(log_b x)`.  With `S = N/Δ_w + 1 + 1/(Δ log b)`:

* `|F̃(t)| ≤ 2` for all `t`;
* `|F̃(t)| ≤ 2 (4M + 2|D|)/|t|` for `|t| ≥ 1` (`M` bounds `|ϱ'|`);
* `|F̃(t)| ≤ C_k (S/|t|)^k` for `|t| ≥ 1`;
* `F̃` is continuous, integrable, and Mellin inversion holds for `F`.
-/
open MeasureTheory Complex Set Filter Topology
open scoped ContDiff

noncomputable section
namespace DigitSums.H1.SH.MellinG
open DigitSums.H1.SH
open DigitSums.H1.ShellClean (AdmPhi smoothG PwConst)

/-- The weight `F(x) = w_I(x) G_Δ(log_b x)`. -/
def Fg (ϱ : ℝ → ℝ) (g : ℝ → ℂ) (φ : ℝ → ℝ) (b : ℕ) (Δw L U' Δ : ℝ) (x : ℝ) : ℂ :=
  ((wI ϱ Δw L U' x : ℝ) : ℂ) * smoothG g φ Δ (Real.logb b x)

lemma Fg_eq (ϱ : ℝ → ℝ) (g : ℝ → ℂ) (φ : ℝ → ℝ) (b : ℕ) (Δw L U' Δ : ℝ) :
    Fg ϱ g φ b Δw L U' Δ =
      Fc (fun x => wI ϱ Δw L U' x * (smoothG g φ Δ ((Real.log b)⁻¹ * Real.log x)).re)
        (fun x => wI ϱ Δw L U' x * (smoothG g φ Δ ((Real.log b)⁻¹ * Real.log x)).im) := by
  funext x
  have : Real.logb b x = (Real.log b)⁻¹ * Real.log x := by
    rw [Real.logb, div_eq_inv_mul]
  unfold Fg Fc
  rw [this]
  set z := smoothG g φ Δ ((Real.log b)⁻¹ * Real.log x)
  conv_lhs => rw [← Complex.re_add_im z]
  push_cast
  ring


/-- Component bounds for `u = w_I · ℓ(G_Δ(c log ·))`, `ℓ ∈ {Re, Im}`. -/
theorem comp_bounds {ϱ : ℝ → ℝ} (hϱ : IsStepC ϱ) {M : ℝ} (hM : ∀ y, |deriv ϱ y| ≤ M)
    {φ : ℝ → ℝ} (hφ : AdmPhi φ) {g : ℝ → ℂ} {D : Finset ℝ} (hg : PwConst g D)
    {b : ℕ} (hb : 2 ≤ b) (k : ℕ) (ℓ : ℂ →L[ℝ] ℝ) (hℓ : ∀ z, |ℓ z| ≤ ‖z‖) :
    ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ (N L U' Δw Δ : ℝ), 1 ≤ N → N ≤ L → L + 2 * Δw ≤ U' → U' ≤ 2 * N →
      0 < Δw → 0 < Δ →
      let c := (Real.log b)⁻¹
      let u := fun x => wI ϱ Δw L U' x * ℓ (smoothG g φ Δ (c * Real.log x))
      Continuous u ∧ (∀ x, x ≤ L ∨ U' ≤ x → u x = 0) ∧ (∀ x, |u x| ≤ 1) ∧
      (∀ t, 1 ≤ |t| → ‖Tr L U' u t‖ ≤ (4 * M + 2 * D.card) / |t|) ∧
      (∀ t, 1 ≤ |t| → ‖Tr L U' u t‖ ≤ Ck * (((N * Δw⁻¹ + 1 + c * Δ⁻¹)) / |t|) ^ k) := by
  obtain ⟨Ck0, hCk0, hCk⟩ := tail_amp hϱ k
  set P : ℝ := ∑ j ∈ Finset.range (k + 1), DigitSums.H1.SH.MellinG.Pn φ j with hP
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun j _ => Pn_nonneg φ j
  refine ⟨Ck0 * P, by positivity, ?_⟩
  intro N L U' Δw Δ hN1 hNL hLU hU hΔw hΔ
  intro c u
  have hN0 : 0 < N := by linarith
  have hL0 : 0 < L := by linarith
  have hlogb : (0:ℝ) < Real.log b := Real.log_pos (by exact_mod_cast hb)
  have hc : 0 < c := inv_pos.mpr hlogb
  set G := smoothG g φ Δ with hG
  have hGs : ContDiff ℝ ∞ G := contDiff_smoothG hg hφ hΔ
  have hGn : ∀ y, ‖G y‖ ≤ 1 := fun y => DigitSums.H1.UncondTwoSided.norm_smoothG_le hg hφ hΔ y
  set R : ℝ → ℝ := fun y => ℓ (G y) with hR
  have hRs : ContDiff ℝ ∞ R := contDiff_clm hGs ℓ
  have hRP : ∀ y, |R y| ≤ 1 := fun y => (hℓ _).trans (hGn y)
  have hRd : ∀ j ≤ k, ∀ y, |iteratedDeriv j R y| ≤ P * (Δ⁻¹) ^ j := by
    intro j hj y
    have h1 : iteratedDeriv j R y = ℓ (iteratedDeriv j G y) := by
      have := congrFun (iteratedDeriv_clm hGs ℓ j) y
      simpa [hR] using this
    rw [h1]
    refine (hℓ _).trans ((norm_iteratedDeriv_smoothG_le hg.meas hg.bound hφ hΔ j y).trans ?_)
    have : Pn φ j ≤ P := by
      rw [hP]
      exact Finset.single_le_sum (f := fun j => Pn φ j) (fun j _ => Pn_nonneg φ j)
        (Finset.mem_range.mpr (by omega))
    gcongr
  have hu_eq : u = fun x => wI ϱ Δw L U' x * R (c * Real.log x) := rfl
  refine ⟨(contDiff_amp hϱ hRs c hΔw hL0).continuous, fun x hx => ?_, fun x => ?_, ?_, ?_⟩
  · show wI ϱ Δw L U' x * R (c * Real.log x) = 0
    rw [wI_eq_zero hϱ hΔw hx, zero_mul]
  · show |wI ϱ Δw L U' x * R (c * Real.log x)| ≤ 1
    rw [abs_mul, abs_of_nonneg (wI_nonneg hϱ _ _ _ _)]
    calc wI ϱ Δw L U' x * |R (c * Real.log x)| ≤ 1 * 1 :=
          mul_le_mul (wI_le_one hϱ _ _ _ _) (hRP _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · intro t ht1
    have hcR : Continuous (fun y => |deriv R y|) := (hRs.continuous_deriv (by simp)).abs
    have hcG : Continuous (fun y => ‖deriv G y‖) := (hGs.continuous_deriv (by simp)).norm
    set a : ℝ := c * Real.log L with ha
    set a' : ℝ := c * Real.log U' with ha'
    have haa : a ≤ a' := by
      rw [ha, ha']
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hL0 (by linarith)) hc.le
    have haa1 : a' ≤ a + 1 := by
      have h1 : Real.log U' ≤ Real.log L + Real.log 2 := by
        rw [← Real.log_mul hL0.ne' (by norm_num)]
        exact Real.log_le_log (by linarith) (by linarith)
      have h2 : Real.log 2 ≤ Real.log b := Real.log_le_log (by norm_num) (by exact_mod_cast hb)
      have h3 : c * Real.log 2 ≤ 1 := by
        rw [show c = (Real.log b)⁻¹ from rfl, ← div_eq_inv_mul, div_le_one hlogb]; exact h2
      rw [ha, ha']
      nlinarith
    have hderiv : ∀ y, |deriv R y| ≤ ‖deriv G y‖ := by
      intro y
      have : deriv R y = ℓ (deriv G y) := deriv_clm hGs ℓ y
      rw [this]; exact hℓ _
    have hV : ∫ y in a..a', |deriv R y| ≤ 2 * D.card := by
      calc ∫ y in a..a', |deriv R y| ≤ ∫ y in a..a + 1, |deriv R y| :=
            intervalIntegral.integral_mono_interval le_rfl haa haa1
              (Filter.Eventually.of_forall fun y => abs_nonneg _)
              (hcR.intervalIntegrable _ _)
        _ ≤ ∫ y in a..a + 1, ‖deriv G y‖ :=
            intervalIntegral.integral_mono_on (by linarith) (hcR.intervalIntegrable _ _)
              (hcG.intervalIntegrable _ _) (fun y _ => hderiv y)
        _ ≤ 2 * D.card := integral_deriv_smoothG_le hg hφ hΔ a
    have := bound1_amp hϱ hM hRs hc hRP (N := N) (L := L) (U' := U') (Δw := Δw) (t := t)
      hN1 hNL hU hΔw hLU ht1 hV
    refine le_trans ?_ (le_trans this (le_of_eq (by ring)))
    exact le_of_eq rfl
  · intro t ht1
    have := hCk R hRs c (Δ⁻¹) P hP0 (inv_nonneg.mpr hΔ.le) hRd N L U' Δw t hN1 hNL
      (by linarith) hU hΔw ht1
    refine this.trans (le_of_eq ?_)
    have habs : |c| = c := abs_of_pos hc
    rw [habs]
    have : N * (Δw⁻¹ + (1 + c * Δ⁻¹) / N) = N * Δw⁻¹ + 1 + c * Δ⁻¹ := by
      field_simp
      ring
    rw [this]


/-- **R2 (Q13191).** Mellin data of the weight `F(x) = w_I(x) G_Δ(log_b x)`:
continuity, `|F̃| ≤ 2`, the decay `|F̃(t)| ≤ 2(4M + 2|D|)/|t|`, the `k`-fold tail
`|F̃(t)| ≤ C_k (S/|t|)^k` (`S = N/Δ_w + 1 + 1/(Δ log b)`), and Mellin inversion. -/
theorem mellin_G {ϱ : ℝ → ℝ} (hϱ : IsStepC ϱ) {M : ℝ} (hM : ∀ y, |deriv ϱ y| ≤ M)
    {φ : ℝ → ℝ} (hφ : AdmPhi φ) {g : ℝ → ℂ} {D : Finset ℝ} (hg : PwConst g D)
    {b : ℕ} (hb : 2 ≤ b) (k : ℕ) (hk : 2 ≤ k) :
    ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ (N L U' Δw Δ : ℝ), 1 ≤ N → N ≤ L → L + 2 * Δw ≤ U' → U' ≤ 2 * N →
      0 < Δw → 0 < Δ →
      Continuous (fun t => mellinT (Fg ϱ g φ b Δw L U' Δ) t) ∧
      Integrable (fun t => mellinT (Fg ϱ g φ b Δw L U' Δ) t) ∧
      (∀ t, ‖mellinT (Fg ϱ g φ b Δw L U' Δ) t‖ ≤ 2) ∧
      (∀ t, 1 ≤ |t| → ‖mellinT (Fg ϱ g φ b Δw L U' Δ) t‖ ≤ 2 * (4 * M + 2 * D.card) / |t|) ∧
      (∀ t, 1 ≤ |t| → ‖mellinT (Fg ϱ g φ b Δw L U' Δ) t‖ ≤
        Ck * ((N * Δw⁻¹ + 1 + (Real.log b)⁻¹ * Δ⁻¹) / |t|) ^ k) ∧
      (∀ x : ℝ, 0 < x → Fg ϱ g φ b Δw L U' Δ x = (1 / (2 * Real.pi)) *
        ∫ t : ℝ, mellinT (Fg ϱ g φ b Δw L U' Δ) t * (x : ℂ) ^ (-((t : ℂ) * I))) := by
  obtain ⟨Ckr, hCkr, hr⟩ := comp_bounds hϱ hM hφ hg hb k Complex.reCLM Complex.abs_re_le_norm
  obtain ⟨Cki, hCki, hi⟩ := comp_bounds hϱ hM hφ hg hb k Complex.imCLM Complex.abs_im_le_norm
  refine ⟨Ckr + Cki, by positivity, ?_⟩
  intro N L U' Δw Δ hN1 hNL hLU hU hΔw hΔ
  have hN0 : 0 < N := by linarith
  have hL0 : 0 < L := by linarith
  have hLU' : L ≤ U' := by linarith
  have hU2 : U' ≤ 2 * L := by linarith
  obtain ⟨hr1, hr2, hr3, hr4, hr5⟩ := hr N L U' Δw Δ hN1 hNL hLU hU hΔw hΔ
  obtain ⟨hi1, hi2, hi3, hi4, hi5⟩ := hi N L U' Δw Δ hN1 hNL hLU hU hΔw hΔ
  set c : ℝ := (Real.log b)⁻¹ with hc
  set ur : ℝ → ℝ := fun x => wI ϱ Δw L U' x * Complex.reCLM (smoothG g φ Δ (c * Real.log x)) with hur
  set ui : ℝ → ℝ := fun x => wI ϱ Δw L U' x * Complex.imCLM (smoothG g φ Δ (c * Real.log x)) with hui
  have hFeq : Fg ϱ g φ b Δw L U' Δ = Fc ur ui := by
    rw [Fg_eq]; rfl
  have hT : ∀ t, mellinT (Fg ϱ g φ b Δw L U' Δ) t = Tr L U' ur t + I * Tr L U' ui t := by
    intro t; rw [hFeq]; exact mellinT_Fc_eq hL0 hLU' hr1 hi1 hr2 hi2 t
  have hnorm : ∀ t, ‖mellinT (Fg ϱ g φ b Δw L U' Δ) t‖ ≤ ‖Tr L U' ur t‖ + ‖Tr L U' ui t‖ := by
    intro t; rw [hT]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]
  set S : ℝ := N * Δw⁻¹ + 1 + c * Δ⁻¹ with hS
  have hS1 : 1 ≤ S := by
    have h1 : 0 ≤ N * Δw⁻¹ := by positivity
    have h2 : 0 ≤ c * Δ⁻¹ := by
      have : 0 < c := inv_pos.mpr (Real.log_pos (by exact_mod_cast hb))
      positivity
    linarith
  have hB0 : ∀ t, ‖mellinT (Fg ϱ g φ b Δw L U' Δ) t‖ ≤ 2 := by
    intro t
    have a1 := norm_Tr_le hL0 hLU' hU2 hr3 t
    have a2 := norm_Tr_le hL0 hLU' hU2 hi3 t
    linarith [hnorm t]
  have hB1 : ∀ t, 1 ≤ |t| → ‖mellinT (Fg ϱ g φ b Δw L U' Δ) t‖ ≤ 2 * (4 * M + 2 * D.card) / |t| := by
    intro t ht
    have := hnorm t
    have := hr4 t ht
    have := hi4 t ht
    rw [mul_div_assoc]
    rw [show 2 * ((4 * M + 2 * (D.card : ℝ)) / |t|) = (4 * M + 2 * D.card) / |t| +
      (4 * M + 2 * D.card) / |t| by ring]
    linarith [hnorm t]
  have hB2 : ∀ t, 1 ≤ |t| → ‖mellinT (Fg ϱ g φ b Δw L U' Δ) t‖ ≤
      (Ckr + Cki) * (S / |t|) ^ k := by
    intro t ht
    have := hr5 t ht
    have := hi5 t ht
    have e : (Ckr + Cki) * (S / |t|) ^ k = Ckr * (S / |t|) ^ k + Cki * (S / |t|) ^ k := by ring
    rw [e]
    linarith [hnorm t]
  have hcont : Continuous (fun t => mellinT (Fg ϱ g φ b Δw L U' Δ) t) := by
    have : (fun t => mellinT (Fg ϱ g φ b Δw L U' Δ) t) = fun t => Tr L U' ur t + I * Tr L U' ui t :=
      funext hT
    rw [this]
    exact (continuous_Tr hL0 hLU' hr1 (fun x => by simpa using hr3 x)).add
      (continuous_const.mul (continuous_Tr hL0 hLU' hi1 (fun x => by simpa using hi3 x)))
  -- integrability and inversion
  have hint : Integrable (fun t : ℝ => mellinT (Fg ϱ g φ b Δw L U' Δ) t) := by
    set K := 2 * (1 + S) ^ 2 + 4 * (Ckr + Cki) * S ^ 2 with hK
    have hbound : ∀ t : ℝ, ‖mellinT (Fg ϱ g φ b Δw L U' Δ) t‖ ≤ K * (1 + ‖t‖) ^ (-(2 : ℝ)) := by
      intro t
      rw [Real.norm_eq_abs]
      have hp : 0 < (1 + |t|) ^ (-(2 : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
      have hC0 : 0 ≤ Ckr + Cki := by positivity
      by_cases ht : S ≤ |t|
      · have ht1 : 1 ≤ |t| := hS1.trans ht
        have hq : S / |t| ≤ 1 := (div_le_one (by linarith)).mpr ht
        have hq0 : 0 ≤ S / |t| := by positivity
        have e1 : (S / |t|) ^ k ≤ (S / |t|) ^ 2 := pow_le_pow_of_le_one hq0 hq hk
        have e2 : (S / |t|) ^ 2 ≤ 4 * S ^ 2 * (1 + |t|) ^ (-(2 : ℝ)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_two, div_pow, ← div_eq_mul_inv,
            div_le_div_iff₀ (by positivity) (by positivity)]
          have h4 : (1 + |t|) ^ 2 ≤ 4 * |t| ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg S)]
        calc ‖mellinT (Fg ϱ g φ b Δw L U' Δ) t‖ ≤ (Ckr + Cki) * (S / |t|) ^ k := hB2 t ht1
          _ ≤ (Ckr + Cki) * (4 * S ^ 2 * (1 + |t|) ^ (-(2 : ℝ))) := by gcongr; exact e1.trans e2
          _ ≤ K * (1 + |t|) ^ (-(2 : ℝ)) := by
              rw [hK]
              have : 0 ≤ 2 * (1 + S) ^ 2 := by positivity
              nlinarith [mul_nonneg this hp.le]
      · push Not at ht
        have h2 : 1 ≤ (1 + S) ^ 2 * (1 + |t|) ^ (-(2 : ℝ)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_two, ← div_eq_mul_inv,
            le_div_iff₀ (by positivity), one_mul]
          have : 0 ≤ |t| := abs_nonneg t
          nlinarith
        calc ‖mellinT (Fg ϱ g φ b Δw L U' Δ) t‖ ≤ 2 := hB0 t
          _ ≤ 2 * ((1 + S) ^ 2 * (1 + |t|) ^ (-(2 : ℝ))) := by linarith
          _ ≤ K * (1 + |t|) ^ (-(2 : ℝ)) := by
              rw [hK]
              have h5 : 0 ≤ 4 * (Ckr + Cki) * S ^ 2 * (1 + |t|) ^ (-(2 : ℝ)) := by positivity
              nlinarith
    have hi : Integrable (fun t : ℝ => K * (1 + ‖t‖) ^ (-(2 : ℝ))) :=
      (integrable_one_add_norm (by simp)).const_mul K
    exact hi.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  refine ⟨hcont, hint, hB0, hB1, hB2, ?_⟩
  intro x hx
  rw [hFeq] at hint ⊢
  exact mellin_inversion_Fc hL0 hr1 hi1 hr2 hi2 hint hx

end DigitSums.H1.SH.MellinG

#print axioms DigitSums.H1.SH.MellinG.mellin_G
