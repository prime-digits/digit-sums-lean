import DigitSums.H1.SH.CoreLamChar
import DigitSums.H1.SH.MellinSD
import DigitSums.H1.SH.Vaughan
/-!
# Core estimate of `prop:small-height`: Type I sums (reusable part)

Paper 1 v4.3, proof of `prop:small-height`, Steps 5–6, for general Type I coefficients
`c(ℓ)` (`|c(ℓ)| ≤ D`) and a weight `w ∈ {1, log}` (any `w` with `|w| ≤ Lg` on `[1/2, 2N]` and
`|w'(y)| ≤ 1/y`):

* `variation_gW`: total variation of `x ↦ w_I(c x) w(d x) e(γ x)` on `[1/2, b]`;
* `typeI_np`: the Type I sum for a nonprincipal character modulo `m` (Pólya–Vinogradov
  with a smooth weight, `T1`);
* `typeI_p`: the Type I sum for the principal pair, `λ(k) = 1_{(k,s)=1}`, via
  `1_{(k,s)=1} = ∑_{e ∣ (k,s)} μ(e)` and the geometric series `T2`.
-/

open Finset MeasureTheory Complex
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace DigitSums.H1.SH

open DigitSums.H1.Spec (e)

namespace CoreLam

variable {ϱ : ℝ → ℝ}

lemma deriv_wI_eq_zero_off (hϱ : IsStepC ϱ) {Δ L U' x : ℝ} (hΔ : 0 < Δ)
    (hx : x ≤ L ∨ U' ≤ x) : deriv (wI ϱ Δ L U') x = 0 := by
  rw [(hasDerivAt_wI hϱ (Δ := Δ) L U' x).deriv]
  rcases hx with hx | hx
  · have h0 : (x - L) / Δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ.le
    rw [hϱ.zero _ h0, hϱ.deriv_eq_zero (Or.inl h0)]; ring
  · have h0 : (U' - x) / Δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ.le
    rw [hϱ.zero _ h0, hϱ.deriv_eq_zero (Or.inl h0)]; ring

lemma continuous_abs_deriv_wI (hϱ : IsStepC ϱ) (Δ L U' : ℝ) :
    Continuous (fun x => |deriv (wI ϱ Δ L U') x|) :=
  ((wI_contDiff hϱ Δ L U').continuous_deriv (by simp)).abs

/-- Total variation of `w_I` over any interval. -/
lemma integral_abs_deriv_wI_le_any (hϱ : IsStepC ϱ) {M : ℝ} (hM : ∀ y, |deriv ϱ y| ≤ M)
    {Δ L U' : ℝ} (hΔ : 0 < Δ) (h : L + 2 * Δ ≤ U') {α β : ℝ} (hαβ : α ≤ β) :
    ∫ x in α..β, |deriv (wI ϱ Δ L U') x| ≤ 4 * M := by
  set f := fun x => |deriv (wI ϱ Δ L U') x| with hf
  have hc : Continuous f := continuous_abs_deriv_wI hϱ Δ L U'
  have hii : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b => hc.intervalIntegrable a b
  set a' := min α L
  set b' := max β U'
  have h1 : ∫ x in α..β, f x ≤ ∫ x in a'..b', f x :=
    intervalIntegral.integral_mono_interval (min_le_left _ _) hαβ (le_max_left _ _)
      (Filter.Eventually.of_forall fun x => abs_nonneg _) (hii _ _)
  have hLU : L ≤ U' := by linarith
  have z1 : ∫ x in a'..L, f x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)), intervalIntegral.integral_zero]
    intro x hx
    rw [Set.uIcc_of_le (min_le_right _ _)] at hx
    simp only [hf]
    rw [deriv_wI_eq_zero_off hϱ hΔ (Or.inl hx.2), abs_zero]
  have z3 : ∫ x in U'..b', f x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)), intervalIntegral.integral_zero]
    intro x hx
    rw [Set.uIcc_of_le (le_max_right _ _)] at hx
    simp only [hf]
    rw [deriv_wI_eq_zero_off hϱ hΔ (Or.inr hx.1), abs_zero]
  have hsplit : ∫ x in a'..b', f x
      = (∫ x in a'..L, f x) + (∫ x in L..U', f x) + ∫ x in U'..b', f x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii a' U') (hii U' b'),
      ← intervalIntegral.integral_add_adjacent_intervals (hii a' L) (hii L U')]
  have hmid : ∫ x in L..U', f x ≤ 4 * M := integral_abs_deriv_wI_le hϱ hM hΔ h
  linarith

lemma hasDerivAt_e_mul (γ x : ℝ) :
    HasDerivAt (fun x : ℝ => e (γ * x)) (e (γ * x) * (2 * Real.pi * I * γ)) x := by
  unfold DigitSums.H1.Spec.e
  have h1 : HasDerivAt (fun x : ℝ => ((γ * x : ℝ) : ℂ)) ((γ * 1 : ℝ) : ℂ) x :=
    ((hasDerivAt_id x).const_mul γ).ofReal_comp
  have h2 := (h1.const_mul (2 * (Real.pi : ℂ) * I)).cexp
  convert h2 using 1
  push_cast; ring

/-- The smooth weight `x ↦ w_I(c x) w(d x) e(γ x)`. -/
def gW (ϱ : ℝ → ℝ) (Δ L U' c d γ : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℂ :=
  ((wI ϱ Δ L U' (c * x) * w (d * x) : ℝ) : ℂ) * e (γ * x)

/-- Its derivative. -/
def gW' (ϱ : ℝ → ℝ) (Δ L U' c d γ : ℝ) (w w' : ℝ → ℝ) (x : ℝ) : ℂ :=
  ((c * deriv (wI ϱ Δ L U') (c * x) * w (d * x) + wI ϱ Δ L U' (c * x) * (d * w' (d * x)) : ℝ) : ℂ)
      * e (γ * x)
    + ((wI ϱ Δ L U' (c * x) * w (d * x) : ℝ) : ℂ) * (e (γ * x) * (2 * Real.pi * I * γ))

/-- Hypotheses on the weight `w` (satisfied by `1` and by `log`). -/
structure WOk (w w' : ℝ → ℝ) (Lg N : ℝ) : Prop where
  deriv : ∀ y, 0 < y → HasDerivAt w (w' y) y
  cont : ContinuousOn w' (Set.Ioi 0)
  bound : ∀ y, 1 / 2 ≤ y → y ≤ 2 * N → |w y| ≤ Lg
  dbound : ∀ y, 0 < y → |w' y| ≤ 1 / y

lemma wOk_one {Lg N : ℝ} (h : 1 ≤ Lg) : WOk (fun _ => 1) (fun _ => 0) Lg N where
  deriv y _ := hasDerivAt_const y 1
  cont := continuousOn_const
  bound y _ _ := by simpa using h
  dbound y hy := by simp; positivity

lemma wOk_log {N : ℝ} (hN : 1 ≤ N) : WOk Real.log (fun y => y⁻¹) (Real.log (4 * N)) N where
  deriv y hy := Real.hasDerivAt_log hy.ne'
  cont := continuousOn_inv₀.mono fun y hy => (ne_of_gt (Set.mem_Ioi.1 hy))
  bound y h1 h2 := by
    rcases le_total 1 y with hy | hy
    · rw [abs_of_nonneg (Real.log_nonneg hy)]
      exact Real.log_le_log (by linarith) (by linarith)
    · rw [abs_of_nonpos (Real.log_nonpos (by linarith) hy), ← Real.log_inv]
      refine Real.log_le_log (inv_pos.2 (by linarith)) ?_
      rw [inv_le_comm₀ (by linarith) (by linarith)]
      have : (4 * N)⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
      linarith
  dbound y hy := by rw [abs_of_pos (inv_pos.2 hy), one_div]

lemma hasDerivAt_gW (hϱ : IsStepC ϱ) {Δ L U' c d γ : ℝ} {w w' : ℝ → ℝ} {Lg N : ℝ}
    (hw : WOk w w' Lg N) {x : ℝ} (hdx : 0 < d * x) :
    HasDerivAt (gW ϱ Δ L U' c d γ w) (gW' ϱ Δ L U' c d γ w w' x) x := by
  have hwI : HasDerivAt (fun x => wI ϱ Δ L U' (c * x)) (deriv (wI ϱ Δ L U') (c * x) * c) x := by
    have hd : Differentiable ℝ (wI ϱ Δ L U') := (wI_contDiff hϱ Δ L U').differentiable (by simp)
    exact (hd _).hasDerivAt.comp x ((hasDerivAt_id x).const_mul c |>.congr_deriv (by simp))
  have hw1 : HasDerivAt (fun x => w (d * x)) (w' (d * x) * d) x :=
    (hw.deriv _ hdx).comp x ((hasDerivAt_id x).const_mul d |>.congr_deriv (by simp))
  have hprod := (hwI.mul hw1).ofReal_comp
  have := hprod.mul (hasDerivAt_e_mul γ x)
  unfold gW gW'
  convert this using 1
  simp only [Pi.mul_apply]
  push_cast
  ring

lemma norm_gW'_le (hϱ : IsStepC ϱ) {Δ L U' c d γ : ℝ} {w w' : ℝ → ℝ} {Lg N : ℝ}
    (hw : WOk w w' Lg N) (hc : 0 ≤ c) (hd : 1 ≤ d) {x : ℝ} (hx1 : 1 / 2 ≤ x)
    (hx2 : d * x ≤ 2 * N) :
    ‖gW' ϱ Δ L U' c d γ w w' x‖
      ≤ Lg * (c * |deriv (wI ϱ Δ L U') (c * x)|) + x⁻¹ + Lg * (2 * Real.pi * |γ|) := by
  have hx0 : 0 < x := by linarith
  have hdx1 : 1 / 2 ≤ d * x := by nlinarith
  have hdx0 : 0 < d * x := by linarith
  have hwb := hw.bound _ hdx1 hx2
  have hw'b := hw.dbound _ hdx0
  have h0 := wI_nonneg hϱ Δ L U' (c * x)
  have h1 := wI_le_one hϱ Δ L U' (c * x)
  have hLg : 0 ≤ Lg := (abs_nonneg _).trans hwb
  unfold gW'
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_e_eq_one', mul_one, one_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have e1 : ‖2 * (Real.pi : ℂ) * I * (γ : ℂ)‖ = 2 * Real.pi * |γ| := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]; ring
  rw [e1]
  have t1 : |c * deriv (wI ϱ Δ L U') (c * x) * w (d * x)| ≤ Lg * (c * |deriv (wI ϱ Δ L U') (c * x)|) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hc]
    calc c * |deriv (wI ϱ Δ L U') (c * x)| * |w (d * x)|
        ≤ c * |deriv (wI ϱ Δ L U') (c * x)| * Lg := mul_le_mul_of_nonneg_left hwb (by positivity)
      _ = _ := by ring
  have t2 : |wI ϱ Δ L U' (c * x) * (d * w' (d * x))| ≤ x⁻¹ := by
    rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (by linarith : (0:ℝ) ≤ d)]
    have : d * |w' (d * x)| ≤ x⁻¹ := by
      calc d * |w' (d * x)| ≤ d * (1 / (d * x)) := by gcongr
        _ = x⁻¹ := by field_simp
    exact (mul_le_of_le_one_left (by positivity) h1).trans this
  have t3 : |wI ϱ Δ L U' (c * x) * w (d * x)| * (2 * Real.pi * |γ|) ≤ Lg * (2 * Real.pi * |γ|) := by
    rw [abs_mul, abs_of_nonneg h0]
    have : wI ϱ Δ L U' (c * x) * |w (d * x)| ≤ Lg := by nlinarith [abs_nonneg (w (d * x))]
    gcongr
  calc |c * deriv (wI ϱ Δ L U') (c * x) * w (d * x) + wI ϱ Δ L U' (c * x) * (d * w' (d * x))|
        + |wI ϱ Δ L U' (c * x) * w (d * x)| * (2 * Real.pi * |γ|)
      ≤ (Lg * (c * |deriv (wI ϱ Δ L U') (c * x)|) + x⁻¹) + Lg * (2 * Real.pi * |γ|) :=
        add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3
    _ = _ := by ring

lemma continuousAt_gW' (hϱ : IsStepC ϱ) {Δ L U' c d γ : ℝ} {w w' : ℝ → ℝ} {Lg N : ℝ}
    (hw : WOk w w' Lg N) {x : ℝ} (hdx : 0 < d * x) :
    ContinuousAt (gW' ϱ Δ L U' c d γ w w') x := by
  have hlin : Continuous (fun x : ℝ => d * x) := continuous_const.mul continuous_id
  have hcw : ContinuousAt (fun x => w (d * x)) x :=
    (hw.deriv _ hdx).continuousAt.comp hlin.continuousAt
  have hcw' : ContinuousAt (fun x => w' (d * x)) x :=
    (hw.cont.continuousAt (Ioi_mem_nhds hdx)).comp hlin.continuousAt
  have hwI : Continuous (fun x => wI ϱ Δ L U' (c * x)) :=
    (wI_contDiff hϱ Δ L U').continuous.comp (continuous_const.mul continuous_id)
  have hdwI : Continuous (fun x => deriv (wI ϱ Δ L U') (c * x)) :=
    ((wI_contDiff hϱ Δ L U').continuous_deriv (by simp)).comp (continuous_const.mul continuous_id)
  have he : Continuous (fun x : ℝ => e (γ * x)) := by
    unfold DigitSums.H1.Spec.e; fun_prop
  unfold gW'
  have h1 : ContinuousAt (fun x => ((c * deriv (wI ϱ Δ L U') (c * x) * w (d * x)
      + wI ϱ Δ L U' (c * x) * (d * w' (d * x)) : ℝ) : ℂ)) x :=
    Complex.continuous_ofReal.continuousAt.comp
      (((continuousAt_const.mul hdwI.continuousAt).mul hcw).add
        (hwI.continuousAt.mul (continuousAt_const.mul hcw')))
  have h2 : ContinuousAt (fun x => ((wI ϱ Δ L U' (c * x) * w (d * x) : ℝ) : ℂ)) x :=
    Complex.continuous_ofReal.continuousAt.comp (hwI.continuousAt.mul hcw)
  exact (h1.mul he.continuousAt).add (h2.mul (he.continuousAt.mul continuousAt_const))

/-- **Variation of the smooth weight**: `‖g(b)‖ + ∫_{1/2}^b ‖g'‖ ≤ Lg (1 + 4M + 2π|γ| b) + log(2b)`
for `g(x) = w_I(c x) w(d x) e(γ x)`. -/
theorem variation_gW (hϱ : IsStepC ϱ) {M : ℝ} (hM : ∀ y, |deriv ϱ y| ≤ M)
    {Δ L U' : ℝ} (hΔ : 0 < Δ) (hLU : L + 2 * Δ ≤ U') {c d γ : ℝ} {w w' : ℝ → ℝ} {Lg N : ℝ}
    (hw : WOk w w' Lg N) (hc : 0 < c) (hd : 1 ≤ d) {b : ℝ} (hb : 1 / 2 ≤ b)
    (hdb : d * b ≤ 2 * N) :
    (∀ x ∈ Set.Icc (1 / 2 : ℝ) b, HasDerivAt (gW ϱ Δ L U' c d γ w) (gW' ϱ Δ L U' c d γ w w' x) x)
    ∧ IntervalIntegrable (gW' ϱ Δ L U' c d γ w w') volume (1 / 2) b
    ∧ ‖gW ϱ Δ L U' c d γ w b‖ + ∫ x in (1 / 2 : ℝ)..b, ‖gW' ϱ Δ L U' c d γ w w' x‖
        ≤ Lg * (1 + 4 * M + 2 * Real.pi * |γ| * b) + Real.log (2 * b) := by
  have hpos : ∀ x ∈ Set.Icc (1 / 2 : ℝ) b, 0 < d * x := fun x hx => by
    have := hx.1; nlinarith
  have hcont : ContinuousOn (gW' ϱ Δ L U' c d γ w w') (Set.Icc (1 / 2) b) := fun x hx =>
    (continuousAt_gW' hϱ hw (hpos x hx)).continuousWithinAt
  have hint : IntervalIntegrable (gW' ϱ Δ L U' c d γ w w') volume (1 / 2) b :=
    hcont.intervalIntegrable_of_Icc hb
  refine ⟨fun x hx => hasDerivAt_gW hϱ hw (hpos x hx), hint, ?_⟩
  have hLg : 0 ≤ Lg := (abs_nonneg _).trans (hw.bound _ (by nlinarith) hdb)
  -- the value at `b`
  have hgb : ‖gW ϱ Δ L U' c d γ w b‖ ≤ Lg := by
    unfold gW
    rw [norm_mul, norm_e_eq_one', mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (wI_nonneg hϱ _ _ _ _)]
    have := hw.bound _ (by nlinarith) hdb
    exact (mul_le_of_le_one_left (abs_nonneg _) (wI_le_one hϱ _ _ _ _)).trans this
  -- the integral
  set f1 : ℝ → ℝ := fun x => Lg * (c * |deriv (wI ϱ Δ L U') (c * x)|) with hf1
  have hf1c : Continuous f1 :=
    continuous_const.mul (continuous_const.mul
      ((continuous_abs_deriv_wI hϱ Δ L U').comp (continuous_const.mul continuous_id)))
  have hinvc : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc (1 / 2) b) :=
    continuousOn_inv₀.mono fun x hx => ne_of_gt (by linarith [hx.1])
  have hbound : ∫ x in (1 / 2 : ℝ)..b, ‖gW' ϱ Δ L U' c d γ w w' x‖
      ≤ ∫ x in (1 / 2 : ℝ)..b, (f1 x + x⁻¹ + Lg * (2 * Real.pi * |γ|)) := by
    refine intervalIntegral.integral_mono_on hb hint.norm ?_ fun x hx => ?_
    · exact ((hf1c.intervalIntegrable _ _).add (hinvc.intervalIntegrable_of_Icc hb)).add
        intervalIntegrable_const
    · exact norm_gW'_le hϱ hw hc.le hd hx.1 (by nlinarith [hx.2])
  have hI1 : ∫ x in (1 / 2 : ℝ)..b, f1 x ≤ Lg * (4 * M) := by
    have e1 : ∫ x in (1 / 2 : ℝ)..b, f1 x
        = Lg * (c • ∫ x in (1 / 2 : ℝ)..b, |deriv (wI ϱ Δ L U') (c * x)|) := by
      rw [hf1, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        smul_eq_mul]
    rw [e1, intervalIntegral.smul_integral_comp_mul_left (fun y => |deriv (wI ϱ Δ L U') y|) c]
    exact mul_le_mul_of_nonneg_left
      (integral_abs_deriv_wI_le_any hϱ hM hΔ hLU (by nlinarith)) hLg
  have hI2 : ∫ x in (1 / 2 : ℝ)..b, x⁻¹ = Real.log (2 * b) := by
    rw [integral_inv_of_pos (by norm_num) (by linarith)]
    congr 1; field_simp
  have hsplit : ∫ x in (1 / 2 : ℝ)..b, (f1 x + x⁻¹ + Lg * (2 * Real.pi * |γ|))
      = (∫ x in (1 / 2 : ℝ)..b, f1 x) + (∫ x in (1 / 2 : ℝ)..b, x⁻¹)
        + (b - 1 / 2) * (Lg * (2 * Real.pi * |γ|)) := by
    rw [intervalIntegral.integral_add ((hf1c.intervalIntegrable _ _).add
      (hinvc.intervalIntegrable_of_Icc hb)) intervalIntegrable_const,
      intervalIntegral.integral_add (hf1c.intervalIntegrable _ _)
        (hinvc.intervalIntegrable_of_Icc hb), intervalIntegral.integral_const, smul_eq_mul]
  rw [hsplit, hI2] at hbound
  have hγ : 0 ≤ Lg * (2 * Real.pi * |γ|) := by positivity
  nlinarith

lemma Ioc_zero_eq_Icc_one (Y : ℕ) : Finset.Ioc 0 Y = Finset.Icc 1 Y := Finset.val_inj.mp rfl

lemma floor_half : ⌊(1 / 2 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.2 (by norm_num)

lemma M_nonneg {M : ℝ} (hM : ∀ y, |deriv ϱ y| ≤ M) : 0 ≤ M := (abs_nonneg _).trans (hM 0)

lemma WOk.Lg_nonneg {w w' : ℝ → ℝ} {Lg N : ℝ} (hw : WOk w w' Lg N) (hN : 1 ≤ N) : 0 ≤ Lg :=
  (abs_nonneg _).trans (hw.bound 1 (by norm_num) (by linarith))

/-- The inner Type I sum for a nonprincipal character modulo `m`. -/
theorem typeI_inner_np (Cpv : ℝ) (hCpv : 0 < Cpv)
    (hT1 : ∀ (m : ℕ), 2 ≤ m → ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 →
      ∀ (a b : ℝ) (g g' : ℝ → ℂ), 0 ≤ a → a ≤ b →
        (∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x) → IntervalIntegrable g' volume a b →
        ‖∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, χ (n : ZMod m) * g n‖
          ≤ Cpv * Real.sqrt m * Real.log m * (‖g b‖ + ∫ x in a..b, ‖g' x‖))
    (hϱ : IsStepC ϱ) {M : ℝ} (hM : ∀ y, |deriv ϱ y| ≤ M)
    {Δ L U' β : ℝ} (hΔ : 0 < Δ) (hLU : L + 2 * Δ ≤ U') {N : ℝ} (hN : 1 ≤ N)
    {X : ℕ} (hX : (X : ℝ) ≤ 2 * N) {m : ℕ} (hm : 2 ≤ m) (ω : DirichletCharacter ℂ m)
    (hω : ω ≠ 1) {w w' : ℝ → ℝ} {Lg : ℝ} (hw : WOk w w' Lg N) (G : ℕ → ℂ)
    (hG : ∀ n : ℕ, G n = Fw ϱ Δ L U' β n) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ‖∑ k ∈ Icc 1 (X / ℓ), ω (k : ZMod m) * (w k : ℂ) * G (ℓ * k)‖
      ≤ Cpv * Real.sqrt m * Real.log m *
          (Lg * (1 + 4 * M + 4 * Real.pi * N * |β|) + Real.log (4 * N)) := by
  have hLg := hw.Lg_nonneg hN
  have hM0 := M_nonneg hM
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
  have hE : 0 ≤ Cpv * Real.sqrt m * Real.log m *
      (Lg * (1 + 4 * M + 4 * Real.pi * N * |β|) + Real.log (4 * N)) := by
    have : 0 ≤ Real.log (4 * N) := Real.log_nonneg (by linarith)
    positivity
  set Y := X / ℓ with hY
  rcases Nat.eq_zero_or_pos Y with hY0 | hY0
  · rw [hY0]; simpa using hE
  have hYX : (Y : ℝ) ≤ X := by exact_mod_cast Nat.div_le_self X ℓ
  have hℓY : (ℓ : ℝ) * Y ≤ X := by
    have := Nat.div_mul_le_self X ℓ
    rw [mul_comm]; exact_mod_cast this
  have hb : (1 / 2 : ℝ) ≤ Y := by
    have : (1 : ℝ) ≤ Y := by exact_mod_cast hY0
    linarith
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  obtain ⟨hder, hint, hvar⟩ := variation_gW (c := (ℓ : ℝ)) (d := 1) (γ := β * ℓ) hϱ hM hΔ hLU hw
    hℓ0 le_rfl hb (by rw [one_mul]; linarith)
  have hsum : ∑ k ∈ Icc 1 Y, ω (k : ZMod m) * (w k : ℂ) * G (ℓ * k)
      = ∑ n ∈ Ioc ⌊(1 / 2 : ℝ)⌋₊ ⌊(Y : ℝ)⌋₊, ω (n : ZMod m) * gW ϱ Δ L U' ℓ 1 (β * ℓ) w n := by
    rw [floor_half, Nat.floor_natCast, Ioc_zero_eq_Icc_one]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hG, gW, Fw, mul_assoc]
    congr 1
    push_cast
    rw [one_mul, show β * (ℓ * k : ℝ) = β * ℓ * k by ring]
    ring
  rw [hsum]
  refine (hT1 m hm ω hω _ _ _ _ (by norm_num) hb hder hint).trans ?_
  refine mul_le_mul_of_nonneg_left (hvar.trans ?_) (by positivity)
  have h1 : 2 * Real.pi * |β * ℓ| * Y ≤ 4 * Real.pi * N * |β| := by
    rw [abs_mul, abs_of_pos hℓ0]
    have : |β| * (ℓ * Y) ≤ |β| * (2 * N) :=
      mul_le_mul_of_nonneg_left (hℓY.trans hX) (abs_nonneg β)
    nlinarith [Real.pi_pos]
  have h2 : Real.log (2 * Y) ≤ Real.log (4 * N) :=
    Real.log_le_log (by linarith) (by linarith)
  have : Lg * (1 + 4 * M + 2 * Real.pi * |β * ℓ| * Y) ≤ Lg * (1 + 4 * M + 4 * Real.pi * N * |β|) :=
    mul_le_mul_of_nonneg_left (by linarith) hLg
  linarith

/-- **Type I sum, nonprincipal character (Step 5), general coefficients.** -/
theorem typeI_np (Cpv : ℝ) (hCpv : 0 < Cpv)
    (hT1 : ∀ (m : ℕ), 2 ≤ m → ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 →
      ∀ (a b : ℝ) (g g' : ℝ → ℂ), 0 ≤ a → a ≤ b →
        (∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x) → IntervalIntegrable g' volume a b →
        ‖∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, χ (n : ZMod m) * g n‖
          ≤ Cpv * Real.sqrt m * Real.log m * (‖g b‖ + ∫ x in a..b, ‖g' x‖))
    (hϱ : IsStepC ϱ) {M : ℝ} (hM : ∀ y, |deriv ϱ y| ≤ M)
    {Δ L U' β : ℝ} (hΔ : 0 < Δ) (hLU : L + 2 * Δ ≤ U') {N : ℝ} (hN : 1 ≤ N)
    {X : ℕ} (hX : (X : ℝ) ≤ 2 * N) {m : ℕ} (hm : 2 ≤ m) (ω : DirichletCharacter ℂ m)
    (hω : ω ≠ 1) (lam : ℕ → ℂ) (hlam : ∀ n : ℕ, lam n = ω (n : ZMod m))
    {w w' : ℝ → ℝ} {Lg : ℝ} (hw : WOk w w' Lg N) (G : ℕ → ℂ)
    (hG : ∀ n : ℕ, G n = Fw ϱ Δ L U' β n) (V : ℕ) (c : ℕ → ℂ) (D : ℝ)
    (hc : ∀ ℓ ∈ Icc 1 V, ‖c ℓ‖ ≤ D) :
    ‖∑ ℓ ∈ Icc 1 V, c ℓ * lam ℓ * ∑ k ∈ Icc 1 (X / ℓ), lam k * (w k : ℂ) * G (ℓ * k)‖
      ≤ V * D * (Cpv * Real.sqrt m * Real.log m *
          (Lg * (1 + 4 * M + 4 * Real.pi * N * |β|) + Real.log (4 * N))) := by
  set E := Cpv * Real.sqrt m * Real.log m *
      (Lg * (1 + 4 * M + 4 * Real.pi * N * |β|) + Real.log (4 * N))
  refine (norm_sum_le _ _).trans ?_
  calc ∑ ℓ ∈ Icc 1 V, ‖c ℓ * lam ℓ * ∑ k ∈ Icc 1 (X / ℓ), lam k * (w k : ℂ) * G (ℓ * k)‖
      ≤ ∑ ℓ ∈ Icc 1 V, D * E := by
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.1 hℓ).1
        have hin := typeI_inner_np Cpv hCpv hT1 hϱ hM hΔ hLU hN hX hm ω hω hw G hG ℓ hℓ1
        have hin' : ‖∑ k ∈ Icc 1 (X / ℓ), lam k * (w k : ℂ) * G (ℓ * k)‖ ≤ E := by
          simp only [hlam]; exact hin
        rw [norm_mul, norm_mul, hlam]
        have h1 := DirichletCharacter.norm_le_one ω (ℓ : ZMod m)
        have hE : 0 ≤ E := (norm_nonneg _).trans hin'
        calc ‖c ℓ‖ * ‖ω (ℓ : ZMod m)‖ * ‖∑ k ∈ Icc 1 (X / ℓ), lam k * (w k : ℂ) * G (ℓ * k)‖
            ≤ D * 1 * E := by
              have hD : 0 ≤ D := (norm_nonneg _).trans (hc ℓ hℓ)
              exact mul_le_mul (mul_le_mul (hc ℓ hℓ) h1 (norm_nonneg _) hD) hin' (norm_nonneg _)
                (by positivity)
          _ = D * E := by ring
    _ = V * D * E := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring

lemma sum_moebius_divisors_eq (n : ℕ) :
    ∑ d ∈ n.divisors, (μ d : ℂ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  have h' := congrArg (fun z : ℤ => (z : ℂ)) h
  simp only [Int.cast_sum] at h'
  rw [h']
  split_ifs <;> simp

/-- `1_{(k,s)=1} = ∑_{e ∣ (k,s)} μ(e)`, summed against `g`. -/
theorem coprime_expand (s Y : ℕ) (hs : s ≠ 0) (g : ℕ → ℂ) :
    ∑ k ∈ Icc 1 Y, (if Nat.Coprime k s then (1 : ℂ) else 0) * g k
      = ∑ e ∈ s.divisors, (μ e : ℂ) * ∑ j ∈ Icc 1 (Y / e), g (e * j) := by
  have h1 : ∀ k, (if Nat.Coprime k s then (1 : ℂ) else 0)
      = ∑ e ∈ s.divisors, if e ∣ k then (μ e : ℂ) else 0 := by
    intro k
    rw [← Finset.sum_filter]
    have hset : s.divisors.filter (· ∣ k) = (Nat.gcd k s).divisors := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      have : Nat.gcd k s ≠ 0 := Nat.gcd_ne_zero_right hs
      tauto
    rw [hset, sum_moebius_divisors_eq]
  simp_rw [h1, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  have he0 : 0 < e := Nat.pos_of_mem_divisors he
  simp_rw [ite_mul, zero_mul]
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  have hset : (Icc 1 Y).filter (e ∣ ·) = (Icc 1 (Y / e)).image (e * ·) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hk1, hkY⟩, j, rfl⟩
      refine ⟨j, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos j with rfl | hj
        · simp at hk1
        · exact hj
      · rw [Nat.le_div_iff_mul_le he0, mul_comm]; exact hkY
    · rintro ⟨j, ⟨hj1, hjY⟩, rfl⟩
      refine ⟨⟨Nat.one_le_iff_ne_zero.2 (mul_ne_zero he0.ne' (by omega)), ?_⟩, dvd_mul_right e j⟩
      rw [Nat.le_div_iff_mul_le he0, mul_comm] at hjY; exact hjY
  rw [hset, Finset.sum_image fun a _ b _ h => Nat.eq_of_mul_eq_mul_left he0 h]

lemma e_zero_mul (x : ℝ) : e (0 * x) = 1 := by
  simp [DigitSums.H1.Spec.e]

/-- The inner principal sum for fixed `ℓ, e`: `≪ V₀ (4N/(Tℓe) + 1)`. -/
theorem typeI_inner_p (hϱ : IsStepC ϱ) {M : ℝ} (hM : ∀ y, |deriv ϱ y| ≤ M)
    {Δ L U' β : ℝ} (hΔ : 0 < Δ) (hLU : L + 2 * Δ ≤ U') {N : ℝ} (hN : 1 ≤ N)
    {w w' : ℝ → ℝ} {Lg : ℝ} (hw : WOk w w' Lg N) (G : ℕ → ℂ)
    (hG : ∀ n : ℕ, G n = Fw ϱ Δ L U' β n) (ℓ t Z : ℕ) (hℓ : 1 ≤ ℓ) (ht : 1 ≤ t)
    (hZ : (ℓ : ℝ) * t * Z ≤ 2 * N) (hγ : |β| * ℓ * t ≤ 1 / 2) :
    ‖∑ j ∈ Icc 1 Z, (w (t * j : ℕ) : ℂ) * G (ℓ * (t * j))‖
      ≤ (Lg * (1 + 4 * M) + Real.log (4 * N)) *
          (4 * N / ((1 + N * |β|) * ℓ * t) + 1) := by
  have hLg := hw.Lg_nonneg hN
  have hM0 := M_nonneg hM
  have hlog4 : 0 ≤ Real.log (4 * N) := Real.log_nonneg (by linarith)
  set V0 := Lg * (1 + 4 * M) + Real.log (4 * N) with hV0
  have hLgV0 : Lg ≤ V0 := by rw [hV0]; nlinarith
  have hℓ0 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have ht0 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  set T := 1 + N * |β| with hT
  have hT1 : 1 ≤ T := by have := abs_nonneg β; nlinarith
  have hRpos : 0 ≤ 4 * N / (T * ℓ * t) + 1 := by positivity
  rcases Nat.eq_zero_or_pos Z with hZ0 | hZ0
  · rw [hZ0, Finset.Icc_eq_empty_of_lt (by norm_num), Finset.sum_empty, norm_zero]; positivity
  have hZ1 : (1 : ℝ) ≤ Z := by exact_mod_cast hZ0
  have htZ : (t : ℝ) * Z ≤ 2 * N := by nlinarith
  have hZN : (Z : ℝ) ≤ 2 * N / (ℓ * t) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  -- rewrite as a smooth sum
  have hsum : ∑ j ∈ Icc 1 Z, (w (t * j : ℕ) : ℂ) * G (ℓ * (t * j))
      = ∑ n ∈ Ioc ⌊(1 / 2 : ℝ)⌋₊ ⌊(Z : ℝ)⌋₊,
          gW ϱ Δ L U' (ℓ * t) t 0 w n * e ((β * ℓ * t) * n) := by
    rw [floor_half, Nat.floor_natCast, Ioc_zero_eq_Icc_one]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hG, gW, Fw, e_zero_mul, mul_one]
    push_cast
    rw [show β * (ℓ * (t * j) : ℝ) = β * ℓ * t * j by ring,
      show (ℓ : ℝ) * (t * j) = ℓ * t * j by ring]
    ring
  rw [hsum]
  have hb : (1 / 2 : ℝ) ≤ Z := by linarith
  obtain ⟨hder, hint, hvar⟩ := variation_gW (c := (ℓ * t : ℝ)) (d := (t : ℝ)) (γ := 0) hϱ hM hΔ
    hLU hw (by positivity) ht0 hb htZ
  have hvar' : ‖gW ϱ Δ L U' (ℓ * t) t 0 w Z‖ + ∫ x in (1 / 2 : ℝ)..Z,
      ‖gW' ϱ Δ L U' (ℓ * t) t 0 w w' x‖ ≤ V0 := by
    refine hvar.trans ?_
    rw [hV0, abs_zero, mul_zero, zero_mul, add_zero]
    have : Real.log (2 * Z) ≤ Real.log (4 * N) := Real.log_le_log (by linarith) (by nlinarith)
    linarith
  by_cases hβ : β = 0
  · -- trivial bound
    have hT' : T = 1 := by rw [hT, hβ]; simp
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ n ∈ Ioc ⌊(1 / 2 : ℝ)⌋₊ ⌊(Z : ℝ)⌋₊,
        ‖gW ϱ Δ L U' (ℓ * t) t 0 w n * e ((β * ℓ * t) * n)‖ ≤ Lg := by
      intro n hn
      rw [floor_half, Nat.floor_natCast, Ioc_zero_eq_Icc_one, Finset.mem_Icc] at hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
      have hnZ : (n : ℝ) ≤ Z := by exact_mod_cast hn.2
      rw [norm_mul, norm_e_eq_one', mul_one, gW, norm_mul, norm_e_eq_one', mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (wI_nonneg hϱ _ _ _ _)]
      have := hw.bound (t * n) (by nlinarith) (by nlinarith)
      exact (mul_le_of_le_one_left (abs_nonneg _) (wI_le_one hϱ _ _ _ _)).trans this
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, floor_half, Nat.floor_natCast, Nat.card_Ioc, nsmul_eq_mul,
      Nat.sub_zero, hT', one_mul]
    have h2 : (Z : ℝ) ≤ 4 * N / (ℓ * t) + 1 := by
      have : 2 * N / (ℓ * t) ≤ 4 * N / (ℓ * t) := by
        apply div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
    calc (Z : ℝ) * Lg ≤ (4 * N / (ℓ * t) + 1) * V0 := by
          apply mul_le_mul h2 hLgV0 hLg (by positivity)
      _ = V0 * (4 * N / (ℓ * t) + 1) := by ring
  · have hβ0 : 0 < |β| := abs_pos.2 hβ
    have hγ0 : 0 < |β * ℓ * t| := by
      rw [abs_mul, abs_mul]; positivity
    have hγ1 : |β * ℓ * t| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < ℓ),
        abs_of_pos (by positivity : (0:ℝ) < t)]; exact hγ
    have h := T2 (β * ℓ * t) hγ0 hγ1 (1 / 2) Z _ _ (by norm_num) hb hder hint
    refine h.trans ?_
    refine mul_le_mul hvar' ?_ (by positivity) (by positivity)
    -- the `min`
    rcases le_total (N * |β|) 1 with hNb | hNb
    · refine (min_le_left _ _).trans ?_
      have hT2 : T ≤ 2 := by rw [hT]; linarith
      have : 2 * N / (ℓ * t) ≤ 4 * N / (T * ℓ * t) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hNle : 0 ≤ N * (ℓ * t) := by positivity
        nlinarith
      linarith
    · refine (min_le_right _ _).trans ?_
      have hTle : T ≤ 2 * N * |β| := by rw [hT]; linarith
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < ℓ),
        abs_of_pos (by positivity : (0:ℝ) < t)]
      have : 1 / (2 * (|β| * ℓ * t)) ≤ 4 * N / (T * ℓ * t) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hp : 0 < (ℓ : ℝ) * t := by positivity
        nlinarith
      linarith

/-- **Type I sum, principal pair (Step 6), general coefficients.** Here `λ(k) = 1_{(k,s)=1}`. -/
theorem typeI_p (hϱ : IsStepC ϱ) {M : ℝ} (hM : ∀ y, |deriv ϱ y| ≤ M)
    {Δ L U' β : ℝ} (hΔ : 0 < Δ) (hLU : L + 2 * Δ ≤ U') {N : ℝ} (hN : 1 ≤ N)
    {X : ℕ} (hX : (X : ℝ) ≤ 2 * N) {s : ℕ} (hs : 1 ≤ s)
    (lam : ℕ → ℂ) (hlam : ∀ n : ℕ, lam n = if Nat.Coprime n s then 1 else 0)
    {w w' : ℝ → ℝ} {Lg : ℝ} (hw : WOk w w' Lg N) (G : ℕ → ℂ)
    (hG : ∀ n : ℕ, G n = Fw ϱ Δ L U' β n) (V : ℕ) (hγ : |β| * V * s ≤ 1 / 2)
    (c : ℕ → ℂ) (D : ℝ) (hD : 0 ≤ D) (hc : ∀ ℓ ∈ Icc 1 V, ‖c ℓ‖ ≤ D) :
    ‖∑ ℓ ∈ Icc 1 V, c ℓ * lam ℓ * ∑ k ∈ Icc 1 (X / ℓ), lam k * (w k : ℂ) * G (ℓ * k)‖
      ≤ D * (Lg * (1 + 4 * M) + Real.log (4 * N)) * (s.divisors.card : ℝ) *
          (4 * N / (1 + N * |β|) * (1 + Real.log V) + V) := by
  have hLg := hw.Lg_nonneg hN
  have hM0 := M_nonneg hM
  have hlog4 : 0 ≤ Real.log (4 * N) := Real.log_nonneg (by linarith)
  set V0 := Lg * (1 + 4 * M) + Real.log (4 * N) with hV0
  have hV00 : 0 ≤ V0 := by positivity
  set T := 1 + N * |β| with hT
  have hT1 : 1 ≤ T := by have := abs_nonneg β; nlinarith
  have hs0 : s ≠ 0 := by omega
  -- inner bound for each `ℓ`
  have hinner : ∀ ℓ ∈ Icc 1 V,
      ‖∑ k ∈ Icc 1 (X / ℓ), lam k * (w k : ℂ) * G (ℓ * k)‖
        ≤ V0 * (s.divisors.card : ℝ) * (4 * N / (T * ℓ) + 1) := by
    intro ℓ hℓ
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.1 hℓ).1
    have hℓV : ℓ ≤ V := (Finset.mem_Icc.1 hℓ).2
    have hℓ0 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ1
    have e1 : ∑ k ∈ Icc 1 (X / ℓ), lam k * (w k : ℂ) * G (ℓ * k)
        = ∑ k ∈ Icc 1 (X / ℓ), (if Nat.Coprime k s then (1 : ℂ) else 0) * ((w k : ℂ) * G (ℓ * k)) :=
      Finset.sum_congr rfl fun k _ => by rw [hlam]; ring
    rw [e1, coprime_expand s (X / ℓ) hs0]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ t ∈ s.divisors, ‖(μ t : ℂ) * ∑ j ∈ Icc 1 (X / ℓ / t), (w (t * j : ℕ) : ℂ) * G (ℓ * (t * j))‖
        ≤ ∑ t ∈ s.divisors, V0 * (4 * N / (T * ℓ) + 1) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have ht1 : 1 ≤ t := Nat.pos_of_mem_divisors ht
          have hts : t ≤ s := Nat.divisor_le ht
          have ht0 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
          rw [norm_mul]
          have hμ : ‖(μ t : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          have hZ : (ℓ : ℝ) * t * (X / ℓ / t : ℕ) ≤ 2 * N := by
            have h1 : (X / ℓ / t) * t * ℓ ≤ X :=
              (Nat.mul_le_mul_right ℓ (Nat.div_mul_le_self _ _)).trans (Nat.div_mul_le_self _ _)
            have h1' : ((X / ℓ / t : ℕ) : ℝ) * t * ℓ ≤ X := by exact_mod_cast h1
            nlinarith
          have hγ' : |β| * ℓ * t ≤ 1 / 2 := by
            have : (ℓ : ℝ) * t ≤ V * s := by
              have := Nat.mul_le_mul hℓV hts
              exact_mod_cast this
            calc |β| * ℓ * t = |β| * (ℓ * t) := by ring
              _ ≤ |β| * (V * s) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
              _ = |β| * V * s := by ring
              _ ≤ 1 / 2 := hγ
          have hin := typeI_inner_p hϱ hM hΔ hLU hN hw G hG ℓ t (X / ℓ / t) hℓ1 ht1 hZ hγ'
          have hmono : 4 * N / (T * ℓ * t) ≤ 4 * N / (T * ℓ) := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            exact le_mul_of_one_le_right (by positivity) ht0
          calc ‖(μ t : ℂ)‖ * ‖∑ j ∈ Icc 1 (X / ℓ / t), (w (t * j : ℕ) : ℂ) * G (ℓ * (t * j))‖
              ≤ 1 * (V0 * (4 * N / (T * ℓ * t) + 1)) :=
                mul_le_mul hμ hin (norm_nonneg _) zero_le_one
            _ ≤ V0 * (4 * N / (T * ℓ) + 1) := by
                rw [one_mul]; exact mul_le_mul_of_nonneg_left (by linarith) hV00
      _ = V0 * (s.divisors.card : ℝ) * (4 * N / (T * ℓ) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  refine (norm_sum_le _ _).trans ?_
  have hlam1 : ∀ ℓ, ‖lam ℓ‖ ≤ 1 := by
    intro ℓ; rw [hlam]; split_ifs <;> simp
  calc ∑ ℓ ∈ Icc 1 V, ‖c ℓ * lam ℓ * ∑ k ∈ Icc 1 (X / ℓ), lam k * (w k : ℂ) * G (ℓ * k)‖
      ≤ ∑ ℓ ∈ Icc 1 V, D * (V0 * (s.divisors.card : ℝ) * (4 * N / (T * ℓ) + 1)) := by
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        rw [norm_mul, norm_mul]
        have hD : 0 ≤ D := (norm_nonneg _).trans (hc ℓ hℓ)
        calc ‖c ℓ‖ * ‖lam ℓ‖ * ‖∑ k ∈ Icc 1 (X / ℓ), lam k * (w k : ℂ) * G (ℓ * k)‖
            ≤ D * 1 * (V0 * (s.divisors.card : ℝ) * (4 * N / (T * ℓ) + 1)) :=
              mul_le_mul (mul_le_mul (hc ℓ hℓ) (hlam1 ℓ) (norm_nonneg _) hD) (hinner ℓ hℓ)
                (norm_nonneg _) (by positivity)
          _ = _ := by ring
    _ = D * V0 * (s.divisors.card : ℝ) * (4 * N / T * ∑ ℓ ∈ Icc 1 V, (ℓ : ℝ)⁻¹ + V) := by
        have hpt : ∀ ℓ ∈ Icc 1 V, D * (V0 * (s.divisors.card : ℝ) * (4 * N / (T * ℓ) + 1))
            = D * V0 * (s.divisors.card : ℝ) * (4 * N / T) * (ℓ : ℝ)⁻¹
              + D * V0 * (s.divisors.card : ℝ) := fun ℓ _ => by
          rw [div_mul_eq_div_div, div_eq_mul_inv (4 * N / T)]; ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Nat.card_Icc, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ D * V0 * (s.divisors.card : ℝ) * (4 * N / T * (1 + Real.log V) + V) := by
        have hH : ∑ ℓ ∈ Icc 1 V, (ℓ : ℝ)⁻¹ ≤ 1 + Real.log V := by
          have := harmonic_le_one_add_log V
          rw [harmonic_eq_sum_Icc] at this
          push_cast at this
          exact this
        gcongr

end CoreLam

end DigitSums.H1.SH
