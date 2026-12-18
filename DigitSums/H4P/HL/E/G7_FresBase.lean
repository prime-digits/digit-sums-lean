import DigitSums.H4P.HL.E.G7_FresNear

/-!
# Node G7.3d (Duet E seat): the base Fresnel evaluation `FresBase`

`fresJ A θ = ∫ χ(s) e^{-(1+iA)s²/2} ds` with `θ = χ e^{-s²/2}`. With `b = 1 + iA`:
`∫ χ e^{-bs²/2} = (2π/b)^{1/2} - ∫ (1-χ) e^{-bs²/2}` (Mathlib's complex Gaussian integral),
the tail is `O(|b|^{-2})` by the far lemma (`fres_far`, applied to the compactly supported
truncations `χ(s/(n+1))(1-χ(s))` and passed to the limit by dominated convergence), and the
main-term algebra: `w = (2π/b)^{1/2}` (principal branch, `Re w ≥ 0`),
`w₀ = e(∓1/8)(2π/|A|)^{1/2}` (`Re w₀ = (π/|A|)^{1/2}`, `w₀² = 2π/(iA)`), so
`|w - w₀| = |w² - w₀²|/|w + w₀| ≤ (2π/|A|²)/(π/|A|)^{1/2} = 2√π |A|^{-3/2}`.
All OURS, no Input (Mathlib: `integral_gaussian_complex`, dominated convergence).
-/

open MeasureTheory Set Complex Filter
open scoped Real Topology

namespace H4P.HL.E.G7

open H4P.HL.D.Case1 H4P.SpecHL

/-- `χ₁ = cbump (1/2)`: `= 1` on `[-1/2, 1/2]`, supported in `[-1, 1]`. -/
noncomputable def chi1 : ℝ → ℂ := cbump (1 / 2) one_half_pos

theorem chi1_contDiff : ContDiff ℝ (⊤ : ℕ∞) chi1 := cbump_contDiff _ _

theorem chi1_compact : HasCompactSupport chi1 := cbump_hasCompactSupport _ _

theorem chi1_eq_one {s : ℝ} (hs : |s| ≤ 1 / 2) : chi1 s = 1 := cbump_eq_one _ _ hs

theorem norm_one_sub_chi1 (s : ℝ) : ‖(1 : ℂ) - chi1 s‖ ≤ 1 := by
  have h0 : 0 ≤ rbump (1 / 2) one_half_pos s := (rbump (1 / 2) one_half_pos).nonneg
  have h1 : rbump (1 / 2) one_half_pos s ≤ 1 := (rbump (1 / 2) one_half_pos).le_one
  have e : (1 : ℂ) - chi1 s = ((1 - rbump (1 / 2) one_half_pos s : ℝ) : ℂ) := by
    simp only [chi1, cbump]
    push_cast
    ring
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-! ### Exponentials -/

theorem qE_mul (b b' : ℂ) (s : ℝ) : qE b s * qE b' s = qE (b + b') s := by
  unfold qE
  rw [← Complex.exp_add]
  congr 1
  ring

theorem thetaC_fresJ (A : ℝ) : fresJ A thetaC = fresC (1 + (A : ℂ) * I) chi1 := by
  unfold fresJ fresC
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  show cbump (1 / 2) one_half_pos s * qE 1 s * qE ((A : ℂ) * I) s =
    cbump (1 / 2) one_half_pos s * qE (1 + (A : ℂ) * I) s
  rw [mul_assoc, qE_mul]

theorem qE_eq_gauss (b : ℂ) :
    qE b = fun x : ℝ => cexp (-(((1 / 2 : ℝ) : ℂ) * b) * (x : ℂ) ^ 2) := by
  funext x
  unfold qE
  congr 1
  push_cast
  ring

theorem re_half_mul_pos {b : ℂ} (hb : 0 < b.re) : 0 < (((1 / 2 : ℝ) : ℂ) * b).re := by
  rw [re_ofReal_mul]
  exact mul_pos (by norm_num) hb

theorem integrable_qE {b : ℂ} (hb : 0 < b.re) : Integrable (qE b) := by
  rw [qE_eq_gauss]
  exact integrable_cexp_neg_mul_sq (re_half_mul_pos hb)

theorem integral_qE {b : ℂ} (hb : 0 < b.re) :
    ∫ s : ℝ, qE b s = (2 * π / b) ^ (1 / 2 : ℂ) := by
  calc ∫ s : ℝ, qE b s = ∫ x : ℝ, cexp (-(((1 / 2 : ℝ) : ℂ) * b) * (x : ℂ) ^ 2) := by
        rw [qE_eq_gauss]
    _ = (π / (((1 / 2 : ℝ) : ℂ) * b)) ^ (1 / 2 : ℂ) := integral_gaussian_complex (re_half_mul_pos hb)
    _ = _ := by
        congr 1
        push_cast
        ring

theorem tail_split {b : ℂ} (hb : 0 < b.re) :
    fresC b (fun s => 1 - chi1 s) = (∫ s : ℝ, qE b s) - fresC b chi1 := by
  unfold fresC
  refine Eq.trans ?_ (integral_sub (integrable_qE hb)
    (integrable_fres b chi1_contDiff.continuous chi1_compact))
  congr 1
  funext s
  ring

/-! ### The tail, by dominated convergence -/

theorem symB_mono {B : ℕ → ℝ} {g : ℝ → ℂ} (hg : SymB B 1 1 g) (hB : ∀ j, 0 ≤ B j) {V : ℝ}
    (hV : 0 < V) (hV1 : V ≤ 1) : SymB B 1 V g := by
  refine ⟨hg.1, fun j x => ?_⟩
  have h := hg.2 j x
  simp only [one_pow, div_one] at h
  calc ‖iteratedDeriv j g x‖ ≤ B j * 1 := h
    _ = B j * 1 / 1 := (div_one _).symm
    _ ≤ B j * 1 / V ^ j :=
        div_le_div_of_nonneg_left (by simpa using hB j) (pow_pos hV j) (pow_le_one₀ hV.le hV1)

theorem symB_one : SymB (fun _ => 1) 1 1 (fun _ : ℝ => (1 : ℂ)) := by
  refine ⟨contDiff_const, fun j x => ?_⟩
  rw [iteratedDeriv_const]
  split_ifs <;> simp

/-- The truncated tails `χ₁(s/(n+1)) (1 − χ₁(s))`. -/
noncomputable def tailTr (n : ℕ) (s : ℝ) : ℂ := chi1 (((n : ℝ) + 1)⁻¹ * s) * (1 - chi1 s)

theorem tailTr_V_pos (n : ℕ) : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)

theorem tailTr_V_le (n : ℕ) : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

theorem tailTr_symB {B : ℕ → ℝ} (hB0 : ∀ j, 0 ≤ B j) (hχ : SymB B 1 1 chi1) (n : ℕ) :
    SymB (fun j => ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * B i * (1 + B (j - i))) 1 1
      (tailTr n) := by
  have hrest : SymB (fun j => 1 + B j) 1 1 ((fun _ : ℝ => (1 : ℂ)) - chi1) :=
    SymB.sub' symB_one hχ
  have hrest0 : ∀ j, 0 ≤ 1 + B j := fun j => add_nonneg zero_le_one (hB0 j)
  have h := SymB.mul' (symB_rescale (tailTr_V_pos n)
    (symB_mono hχ hB0 (tailTr_V_pos n) (tailTr_V_le n))) hrest hB0 hrest0 one_pos
  exact h

theorem tailTr_compact (n : ℕ) : HasCompactSupport (tailTr n) := by
  have h := chi1_compact.comp_smul (tailTr_V_pos n).ne'
  simp only [smul_eq_mul] at h
  exact h.mul_right (f' := fun s => 1 - chi1 s)

theorem tailTr_zero (n : ℕ) (s : ℝ) (hs : |s| < 1 / 4) : tailTr n s = 0 := by
  have h : chi1 s = 1 := chi1_eq_one (by linarith)
  rw [tailTr, h, sub_self, mul_zero]

theorem norm_qE_re_one {b : ℂ} (hb : b.re = 1) (s : ℝ) :
    ‖qE b s‖ = Real.exp (-(1 / 2 : ℝ) * s ^ 2) := by
  rw [qE, Complex.norm_exp]
  simp only [neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, hb]
  congr 1
  ring

theorem tailTr_eventually (s : ℝ) : ∀ᶠ n : ℕ in atTop, tailTr n s = 1 - chi1 s := by
  rw [eventually_atTop]
  refine ⟨⌈2 * |s|⌉₊, fun n hn => ?_⟩
  have h2 : 2 * |s| ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hc : chi1 (((n : ℝ) + 1)⁻¹ * s) = 1 := by
    apply chi1_eq_one
    rw [abs_mul, abs_of_pos (tailTr_V_pos n), inv_mul_le_iff₀ (by positivity)]
    linarith
  rw [tailTr, hc, one_mul]

theorem tailTr_tendsto {B : ℕ → ℝ} (hB0 : ∀ j, 0 ≤ B j) (hχ : SymB B 1 1 chi1) {b : ℂ}
    (hb : b.re = 1) :
    Tendsto (fun n => fresC b (tailTr n)) atTop (𝓝 (fresC b (fun s => 1 - chi1 s))) := by
  unfold fresC
  refine tendsto_integral_of_dominated_convergence (fun s => Real.exp (-(1 / 2 : ℝ) * s ^ 2))
    (fun n => ((tailTr_symB hB0 hχ n).1.continuous.mul (continuous_qE b)).aestronglyMeasurable)
    (integrable_exp_neg_mul_sq (by norm_num)) (fun n => ae_of_all _ fun s => ?_)
    (ae_of_all _ fun s => ?_)
  · rw [norm_mul, tailTr, norm_mul, norm_qE_re_one hb]
    have h1 : ‖chi1 (((n : ℝ) + 1)⁻¹ * s)‖ ≤ 1 := norm_cbump_le _ _ _
    have h2 := norm_one_sub_chi1 s
    have h3 : 0 ≤ Real.exp (-(1 / 2 : ℝ) * s ^ 2) := (Real.exp_pos _).le
    calc ‖chi1 (((n : ℝ) + 1)⁻¹ * s)‖ * ‖1 - chi1 s‖ * Real.exp (-(1 / 2 : ℝ) * s ^ 2)
        ≤ 1 * 1 * Real.exp (-(1 / 2 : ℝ) * s ^ 2) := by gcongr
      _ = _ := by ring
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tailTr_eventually s] with n hn
    rw [hn]

/-- **The tail (OURS).** `|∫ (1 - χ₁) e^{-bs²/2}| ≤ K_t/|b|²` for `Re b = 1`. -/
theorem tail_bound : ∃ Kt : ℝ, 0 ≤ Kt ∧ ∀ b : ℂ, b.re = 1 →
    ‖fresC b (fun s => 1 - chi1 s)‖ ≤ Kt / ‖b‖ ^ 2 := by
  obtain ⟨B, hB0, hχ⟩ := symB_of_compact chi1_contDiff chi1_compact
  have hrest0 : ∀ j, 0 ≤ 1 + B j := fun j => add_nonneg zero_le_one (hB0 j)
  obtain ⟨Kt, hKt0, hKt⟩ := fres_far (leib_nonneg hB0 hrest0)
  refine ⟨Kt, hKt0, fun b hb => ?_⟩
  have hbre : 0 ≤ b.re := by rw [hb]; norm_num
  have hb0 : b ≠ 0 := by
    rintro rfl
    norm_num at hb
  have hfar : ∀ n, ‖fresC b (tailTr n)‖ ≤ Kt / ‖b‖ ^ 2 := fun n =>
    hKt b (tailTr n) hb0 hbre (tailTr_symB hB0 hχ n) (tailTr_compact n) (tailTr_zero n)
  exact le_of_tendsto' ((continuous_norm.tendsto _).comp (tailTr_tendsto hB0 hχ hb)) hfar

/-! ### The main-term algebra -/

theorem e_eq (t : ℝ) : e t = Complex.exp (((2 * π * t : ℝ) : ℂ) * I) := by
  simp only [e]
  congr 1
  push_cast
  ring

theorem re_cSP (a : ℝ) : (cSP a).re = Real.sqrt 2 / 2 := by
  unfold cSP
  split_ifs
  · rw [e_eq, exp_ofReal_mul_I_re, show 2 * π * (-1 / 8 : ℝ) = -(π / 4) by ring, Real.cos_neg,
      Real.cos_pi_div_four]
  · rw [e_eq, exp_ofReal_mul_I_re, show 2 * π * (1 / 8 : ℝ) = π / 4 by ring,
      Real.cos_pi_div_four]

theorem main_sq {A : ℝ} (hA : A ≠ 0) :
    (cSP A * ((Real.sqrt (2 * π / |A|) : ℝ) : ℂ)) ^ 2 = 2 * π / ((A : ℂ) * I) := by
  rw [mul_pow, ← ofReal_pow, Real.sq_sqrt (by positivity), div_mul_eq_div_div,
    div_eq_mul_inv _ I, Complex.inv_I]
  unfold cSP
  split_ifs with h
  · have h1 : Complex.exp (((2 * π * (-1 / 8) : ℝ) : ℂ) * I) ^ 2 = -I := by
      rw [sq, ← Complex.exp_add, show ((2 * π * (-1 / 8) : ℝ) : ℂ) * I +
        ((2 * π * (-1 / 8) : ℝ) : ℂ) * I = -(π : ℂ) / 2 * I by push_cast; ring]
      exact exp_neg_pi_div_two_mul_I
    rw [e_eq, h1, abs_of_pos h]
    push_cast
    ring
  · have h' : A < 0 := lt_of_le_of_ne (not_lt.mp h) hA
    have h1 : Complex.exp (((2 * π * (1 / 8) : ℝ) : ℂ) * I) ^ 2 = I := by
      rw [sq, ← Complex.exp_add, show ((2 * π * (1 / 8) : ℝ) : ℂ) * I +
        ((2 * π * (1 / 8) : ℝ) : ℂ) * I = (π : ℂ) / 2 * I by push_cast; ring]
      exact exp_pi_div_two_mul_I
    rw [e_eq, h1, abs_of_neg h']
    push_cast
    ring

theorem re_cpow_half_nonneg (x : ℂ) : 0 ≤ (x ^ (1 / 2 : ℂ)).re := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, cpow_def]
  by_cases hx : x = 0
  · subst hx
    split_ifs <;> simp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hx), Complex.exp_re]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_)
    all_goals rw [Complex.mul_im, ofReal_im, ofReal_re, mul_zero, zero_add, log_im]
    · linarith [neg_pi_lt_arg x]
    · linarith [arg_le_pi x]

/-- **The base evaluation (OURS).** -/
theorem fresBase : FresBase := by
  intro c0 hc0
  obtain ⟨Kt, hKt0, hKt⟩ := tail_bound
  set c : ℝ := Real.sqrt (2 * π) * (Real.sqrt 2 / 2) with hc
  have hcpos : 0 < c := by positivity
  refine ⟨2 * π / c + Kt * (Real.sqrt c0)⁻¹, fun A hA => ?_⟩
  have hApos : 0 < |A| := lt_of_lt_of_le hc0 hA
  have hA0 : A ≠ 0 := abs_pos.mp hApos
  have hsA : 0 < Real.sqrt |A| := Real.sqrt_pos.mpr hApos
  set b : ℂ := 1 + (A : ℂ) * I with hbdef
  have hbre : b.re = 1 := by simp [hbdef]
  have hbpos : 0 < b.re := by rw [hbre]; norm_num
  have hb0 : b ≠ 0 := by
    intro h
    rw [h] at hbre
    norm_num at hbre
  have hAb : |A| ≤ ‖b‖ := by
    have h := Complex.abs_im_le_norm b
    have him : b.im = A := by simp [hbdef]
    rwa [him] at h
  have hAc : (A : ℂ) ≠ 0 := ofReal_ne_zero.mpr hA0
  have hIA : (A : ℂ) * I ≠ 0 := IA_ne hA0
  -- decomposition
  have hθ : fresJ A thetaC = fresC b chi1 := thetaC_fresJ A
  have hTs := tail_split hbpos
  have hG := integral_qE hbpos
  set w : ℂ := (2 * π / b : ℂ) ^ (1 / 2 : ℂ) with hwdef
  set w₀ : ℂ := cSP A * ((Real.sqrt (2 * π / |A|) : ℝ) : ℂ) with hw₀def
  set T : ℂ := fresC b (fun s => 1 - chi1 s) with hTdef
  have hdec : fresJ A thetaC - w₀ = (w - w₀) - T := by
    rw [hθ, hTs, hG]
    ring
  rw [hdec]
  -- the main term
  have hw2 : w ^ 2 = 2 * π / b := by
    have h2 : (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ := by norm_num
    rw [hwdef, h2]
    exact cpow_nat_inv_pow _ two_ne_zero
  have hw02 : w₀ ^ 2 = 2 * π / ((A : ℂ) * I) := main_sq hA0
  have hwre : 0 ≤ w.re := re_cpow_half_nonneg _
  have hsq : Real.sqrt (2 * π / |A|) = Real.sqrt (2 * π) / Real.sqrt |A| :=
    Real.sqrt_div (by positivity) _
  have hw0re : w₀.re = c / Real.sqrt |A| := by
    rw [hw₀def, re_mul_ofReal, re_cSP, hsq, hc]
    ring
  have hsum : c / Real.sqrt |A| ≤ ‖w + w₀‖ :=
    calc c / Real.sqrt |A| ≤ w.re + w₀.re := by rw [hw0re]; linarith
      _ = (w + w₀).re := (add_re _ _).symm
      _ ≤ ‖w + w₀‖ := Complex.re_le_norm _
  have hdiff : ‖w ^ 2 - w₀ ^ 2‖ ≤ 2 * π / (|A| * |A|) := by
    rw [hw2, hw02]
    have e : (2 * π / b : ℂ) - 2 * π / ((A : ℂ) * I) =
        -((2 * π : ℝ) : ℂ) / (b * ((A : ℂ) * I)) := by
      rw [div_sub_div _ _ hb0 hIA]
      congr 1
      rw [hbdef]
      push_cast
      ring
    rw [e, norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_I, mul_one]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.two_pi_pos]
    exact div_le_div_of_nonneg_left Real.two_pi_pos.le (by positivity)
      (mul_le_mul_of_nonneg_right hAb (abs_nonneg A))
  have hprod : ‖w - w₀‖ * (c / Real.sqrt |A|) ≤ 2 * π / (|A| * |A|) :=
    calc ‖w - w₀‖ * (c / Real.sqrt |A|) ≤ ‖w - w₀‖ * ‖w + w₀‖ :=
          mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
      _ = ‖w ^ 2 - w₀ ^ 2‖ := by rw [← norm_mul]; congr 1; ring
      _ ≤ _ := hdiff
  have hm : 0 < c / Real.sqrt |A| := div_pos hcpos hsA
  have hx : ‖w - w₀‖ ≤ (2 * π / (|A| * |A|)) / (c / Real.sqrt |A|) := (le_div_iff₀ hm).mpr hprod
  have hmain : ‖w - w₀‖ ≤ (2 * π / c) / (|A| * Real.sqrt |A|) := by
    refine hx.trans (le_of_eq ?_)
    obtain ⟨s, hs, hAs, hsqA⟩ : ∃ s : ℝ, 0 < s ∧ |A| = s * s ∧ Real.sqrt |A| = s :=
      ⟨Real.sqrt |A|, hsA, (Real.mul_self_sqrt (abs_nonneg A)).symm, rfl⟩
    have hs0 : s ≠ 0 := hs.ne'
    have hc0' : c ≠ 0 := hcpos.ne'
    rw [hsqA, hAs]
    field_simp
  -- the tail
  have htail : ‖T‖ ≤ Kt * (Real.sqrt c0)⁻¹ / (|A| * Real.sqrt |A|) := by
    have h1 : ‖T‖ ≤ Kt / ‖b‖ ^ 2 := hKt b hbre
    have h2 : Kt / ‖b‖ ^ 2 ≤ Kt / |A| ^ 2 :=
      div_le_div_of_nonneg_left hKt0 (pow_pos hApos 2) (pow_le_pow_left₀ (abs_nonneg A) hAb 2)
    have h3 : Kt / |A| ^ 2 ≤ Kt * (Real.sqrt c0)⁻¹ / (|A| * Real.sqrt |A|) :=
      calc Kt / |A| ^ 2 = Kt * (|A|⁻¹ * |A|⁻¹) := by ring
        _ ≤ Kt * ((Real.sqrt c0)⁻¹ * (|A| * Real.sqrt |A|)⁻¹) :=
            mul_le_mul_of_nonneg_left (inv_mul_inv_le hc0 hA) hKt0
        _ = Kt * (Real.sqrt c0)⁻¹ / (|A| * Real.sqrt |A|) := by ring
    exact h1.trans (h2.trans h3)
  calc ‖(w - w₀) - T‖ ≤ ‖w - w₀‖ + ‖T‖ := norm_sub_le _ _
    _ ≤ (2 * π / c) / (|A| * Real.sqrt |A|) + Kt * (Real.sqrt c0)⁻¹ / (|A| * Real.sqrt |A|) :=
        add_le_add hmain htail
    _ = _ := by rw [add_div]

end H4P.HL.E.G7
