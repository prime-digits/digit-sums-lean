import DigitSums.H4P.HL.E.G7_Defs

/-!
# Node G7.3, tools (Duet E seat): quadratic Fresnel integrals

* `qE_hasDerivAt`, `norm_qE_le`, `integrable_fres`, `fresC_sub`, `fresC_const_mul`,
  `norm_fresC_le` — basic facts on `fresC b g = ∫ g(s) e^{-bs²/2} ds` (`re b ≥ 0`);
* `fresC_ibp` — `∫ s G(s) e^{-bs²/2} = b⁻¹ ∫ G'(s) e^{-bs²/2}` (`G` compactly supported `C¹`),
  the integration by parts that drives both the near and the far parts;
* `SymB.sub'`, `SymB.mul'`, `symB_of_compact` — symbol calculus (D's `SymB`);
* `cbump` — complex-valued `ContDiffBump`s;
* `dsl`, `dslope_symB`, `tsupport_dsl` — the divided difference `F(s)/s = ∫₀¹ F'(rs) dr`
  of a symbol with `F(0) = 0` is a symbol (with shifted constants), by differentiation under the
  integral sign.
All OURS, no Input.
-/

open MeasureTheory Set Complex Filter
open scoped Real Topology Interval

namespace H4P.HL.E.G7

open H4P.HL.D.Case1

/-! ### The phase factor -/

theorem continuous_qE (b : ℂ) : Continuous (qE b) := by
  unfold qE; fun_prop

theorem qE_hasDerivAt (b : ℂ) (s : ℝ) : HasDerivAt (qE b) (-(b * s) * qE b s) s := by
  have h1 : HasDerivAt (fun x : ℝ => ((x ^ 2 / 2 : ℝ) : ℂ)) ((s : ℂ)) s := by
    have := ((hasDerivAt_pow 2 s).div_const 2).ofReal_comp
    convert this using 1
    norm_num
  have h2 : HasDerivAt (fun x : ℝ => -(b * ((x ^ 2 / 2 : ℝ) : ℂ))) (-(b * s)) s :=
    (h1.const_mul b).neg
  have h3 : HasDerivAt (fun x : ℝ => cexp (-(b * ((x ^ 2 / 2 : ℝ) : ℂ))))
      (cexp (-(b * ((s ^ 2 / 2 : ℝ) : ℂ))) * (-(b * s))) s := h2.cexp
  show HasDerivAt (fun x : ℝ => cexp (-(b * ((x ^ 2 / 2 : ℝ) : ℂ))))
    (-(b * s) * cexp (-(b * ((s ^ 2 / 2 : ℝ) : ℂ)))) s
  exact h3.congr_deriv (mul_comm _ _)

theorem norm_qE_le {b : ℂ} (hb : 0 ≤ b.re) (s : ℝ) : ‖qE b s‖ ≤ 1 := by
  rw [qE, Complex.norm_exp, Real.exp_le_one_iff]
  simp only [neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  have : 0 ≤ s ^ 2 / 2 := by positivity
  nlinarith

theorem integrable_fres (b : ℂ) {g : ℝ → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    Integrable (fun s => g s * qE b s) :=
  Continuous.integrable_of_hasCompactSupport (hg.mul (continuous_qE b))
    (hgc.mul_right (f' := qE b))

theorem fresC_sub (b : ℂ) {f g : ℝ → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    fresC b (fun s => f s - g s) = fresC b f - fresC b g := by
  unfold fresC
  rw [← integral_sub (integrable_fres b hf hfc) (integrable_fres b hg hgc)]
  congr 1
  funext s
  ring

theorem fresC_const_mul (b c : ℂ) (f : ℝ → ℂ) :
    fresC b (fun s => c * f s) = c * fresC b f := by
  unfold fresC
  rw [← integral_const_mul]
  congr 1
  funext s
  ring

/-- `|fresC b g| ≤ M (2R + 2)` for `|g| ≤ M` supported in `[-R, R]`. -/
theorem norm_fresC_le {b : ℂ} (hb : 0 ≤ b.re) {g : ℝ → ℂ} {M R : ℝ} (hR : 0 ≤ R)
    (hM : ∀ x, ‖g x‖ ≤ M) (hs : tsupport g ⊆ Icc (-R) R) :
    ‖fresC b g‖ ≤ M * (2 * R + 2) := by
  have h0 : ∀ x, x ∉ Ioc (-R - 1) (R + 1) → g x * qE b x = 0 := by
    intro x hx
    have hx' : x ∉ tsupport g := fun h => hx ⟨by linarith [(hs h).1], by linarith [(hs h).2]⟩
    rw [image_eq_zero_of_notMem_tsupport hx', zero_mul]
  have e : fresC b g = ∫ x in (-R - 1)..(R + 1), g x * qE b x := by
    rw [intervalIntegral.integral_of_le (by linarith), fresC]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero h0).symm
  rw [e]
  have hb' : ∀ x ∈ Ι (-R - 1) (R + 1), ‖g x * qE b x‖ ≤ M := by
    intro x _
    rw [norm_mul]
    calc ‖g x‖ * ‖qE b x‖ ≤ M * 1 :=
          mul_le_mul (hM x) (norm_qE_le hb x) (norm_nonneg _) ((norm_nonneg _).trans (hM x))
      _ = M := mul_one M
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb').trans (le_of_eq ?_)
  rw [abs_of_nonneg (by linarith)]
  ring

/-- **The basic integration by parts.** `∫ s G(s) e^{-bs²/2} = b⁻¹ ∫ G' e^{-bs²/2}`. -/
theorem fresC_ibp {b : ℂ} (hb : b ≠ 0) {G : ℝ → ℂ} (hG : ContDiff ℝ 1 G)
    (hGc : HasCompactSupport G) :
    fresC b (fun s => (s : ℂ) * G s) = b⁻¹ * fresC b (deriv G) := by
  have hGd : ∀ x, HasDerivAt G (deriv G x) x := fun x =>
    ((hG.differentiable one_ne_zero) x).hasDerivAt
  have hG'c : Continuous (deriv G) := hG.continuous_deriv le_rfl
  have hE'c : Continuous (fun x : ℝ => -(b * x) * qE b x) := by
    have := continuous_qE b
    fun_prop
  have h1 : Integrable (G * fun x : ℝ => -(b * x) * qE b x) :=
    Continuous.integrable_of_hasCompactSupport (hG.continuous.mul hE'c) hGc.mul_right
  have h2 : Integrable (deriv G * qE b) :=
    Continuous.integrable_of_hasCompactSupport (hG'c.mul (continuous_qE b)) hGc.deriv.mul_right
  have h3 : Integrable (G * qE b) :=
    Continuous.integrable_of_hasCompactSupport (hG.continuous.mul (continuous_qE b))
      hGc.mul_right
  have hparts := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => hGd x) (fun x _ => qE_hasDerivAt b x) h1 h2 h3
  have hpt : (fun s : ℝ => (s : ℂ) * G s * qE b s) =
      fun s => (-b)⁻¹ * (G s * (-(b * s) * qE b s)) := by
    funext s
    field_simp
  show (∫ s : ℝ, (s : ℂ) * G s * qE b s) = b⁻¹ * ∫ s : ℝ, deriv G s * qE b s
  rw [hpt, integral_const_mul, hparts, inv_neg]
  ring

/-! ### Symbol calculus -/

theorem SymB.sub' {C C' : ℕ → ℝ} {U V : ℝ} {f g : ℝ → ℂ} (hf : SymB C U V f)
    (hg : SymB C' U V g) : SymB (fun j => C j + C' j) U V (f - g) := by
  refine ⟨hf.1.sub hg.1, fun j x => ?_⟩
  rw [iteratedDeriv_sub (hf.1.contDiffAt.of_le (by exact_mod_cast le_top))
    (hg.1.contDiffAt.of_le (by exact_mod_cast le_top))]
  refine (norm_sub_le _ _).trans ?_
  have h1 := hf.2 j x
  have h2 := hg.2 j x
  rw [add_mul, add_div]
  linarith

theorem SymB.mul' {Cf Cψ : ℕ → ℝ} {V : ℝ} {f ψ : ℝ → ℂ} (hf : SymB Cf 1 V f)
    (hψ : SymB Cψ 1 V ψ) (hCf : ∀ j, 0 ≤ Cf j) (hCψ : ∀ j, 0 ≤ Cψ j) (hV : 0 < V) :
    SymB (fun j => ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Cf i * Cψ (j - i)) 1 V
      (f * ψ) := by
  have := hf.mul_on (subset_univ _) isOpen_univ (subset_refl _) hψ.1.contDiffOn
    (fun j x _ => hψ.2 j x) hCf hCψ zero_le_one zero_le_one hV
  rwa [mul_one] at this

theorem leib_nonneg {Cf Cψ : ℕ → ℝ} (hCf : ∀ j, 0 ≤ Cf j) (hCψ : ∀ j, 0 ≤ Cψ j) (j : ℕ) :
    0 ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Cf i * Cψ (j - i) :=
  Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCf i)) (hCψ _)

theorem tsupport_iteratedDeriv_subset' (φ : ℝ → ℂ) :
    ∀ j, tsupport (iteratedDeriv j φ) ⊆ tsupport φ
  | 0 => by simp
  | j + 1 => by
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans (tsupport_iteratedDeriv_subset' φ j)

/-- A fixed smooth compactly supported function is a symbol at scale `1`. -/
theorem symB_of_compact {φ : ℝ → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    ∃ B : ℕ → ℝ, (∀ j, 0 ≤ B j) ∧ SymB B 1 1 φ := by
  have h : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedDeriv j φ x‖ ≤ C := by
    intro j
    have hcj : HasCompactSupport (iteratedDeriv j φ) :=
      IsCompact.of_isClosed_subset hc (isClosed_tsupport _) (tsupport_iteratedDeriv_subset' φ j)
    obtain ⟨C, hC⟩ := (hφ.continuous_iteratedDeriv j
      (by exact_mod_cast le_top)).bounded_above_of_compact_support hcj
    exact ⟨max C 0, le_max_right _ _, fun x => (hC x).trans (le_max_left _ _)⟩
  choose B hB0 hB using h
  exact ⟨B, hB0, hφ, fun j x => by simpa using hB j x⟩

/-! ### Bump functions -/

/-- The bump `= 1` on `[-r, r]`, supported in `[-2r, 2r]`. -/
noncomputable def rbump (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : ℝ) :=
  ⟨r, 2 * r, hr, by linarith⟩

noncomputable def cbump (r : ℝ) (hr : 0 < r) : ℝ → ℂ := fun s => ((rbump r hr s : ℝ) : ℂ)

theorem cbump_contDiff (r : ℝ) (hr : 0 < r) : ContDiff ℝ (⊤ : ℕ∞) (cbump r hr) :=
  ofRealCLM.contDiff.comp (rbump r hr).contDiff

theorem cbump_hasCompactSupport (r : ℝ) (hr : 0 < r) : HasCompactSupport (cbump r hr) :=
  (rbump r hr).hasCompactSupport.comp_left ofReal_zero

theorem cbump_tsupport (r : ℝ) (hr : 0 < r) : tsupport (cbump r hr) ⊆ Icc (-(2 * r)) (2 * r) := by
  refine (tsupport_comp_subset ofReal_zero (rbump r hr)).trans ?_
  rw [ContDiffBump.tsupport_eq, Real.closedBall_eq_Icc]
  show Icc (0 - 2 * r) (0 + 2 * r) ⊆ _
  simp

theorem cbump_eq_one (r : ℝ) (hr : 0 < r) {s : ℝ} (hs : |s| ≤ r) : cbump r hr s = 1 := by
  have : rbump r hr s = 1 := by
    apply ContDiffBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact hs
  simp [cbump, this]

theorem norm_cbump_le (r : ℝ) (hr : 0 < r) (s : ℝ) : ‖cbump r hr s‖ ≤ 1 := by
  rw [cbump, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rbump r hr).nonneg]
  exact (rbump r hr).le_one

/-! ### Divided differences -/

/-- `dsl F k s = ∫₀¹ r^k F^{(k+1)}(r s) dr`; `dsl F 0 s = F(s)/s` when `F(0) = 0`, and
`(dsl F 0)^{(k)} = dsl F k`. -/
noncomputable def dsl (F : ℝ → ℂ) (k : ℕ) (s : ℝ) : ℂ :=
  ∫ r in (0 : ℝ)..1, ((r ^ k : ℝ) : ℂ) * iteratedDeriv (k + 1) F (r * s)

theorem iterDeriv_hasDerivAt {F : ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (j : ℕ) (y : ℝ) :
    HasDerivAt (iteratedDeriv j F) (iteratedDeriv (j + 1) F y) y := by
  rw [iteratedDeriv_succ]
  exact ((hF.differentiable_iteratedDeriv j (by exact_mod_cast ENat.natCast_lt_top j)) y).hasDerivAt

theorem iterDeriv_continuous {F : ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (j : ℕ) :
    Continuous (iteratedDeriv j F) :=
  hF.continuous_iteratedDeriv j (by exact_mod_cast le_top)

theorem dsl_integrand_continuous {F : ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (k : ℕ) (x : ℝ) :
    Continuous fun r : ℝ => ((r ^ k : ℝ) : ℂ) * iteratedDeriv (k + 1) F (r * x) :=
  (continuous_ofReal.comp (continuous_pow k)).mul
    ((iterDeriv_continuous hF (k + 1)).comp (continuous_mul_const x))

theorem dsl_hasDerivAt {F : ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) {B : ℕ → ℝ}
    (hB : ∀ j x, ‖iteratedDeriv j F x‖ ≤ B j) (k : ℕ) (s : ℝ) :
    HasDerivAt (dsl F k) (dsl F (k + 1) s) s := by
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 1) (x₀ := s) (s := univ) (bound := fun _ => B (k + 1 + 1))
    (F := fun x r => ((r ^ k : ℝ) : ℂ) * iteratedDeriv (k + 1) F (r * x))
    (F' := fun x r => ((r ^ (k + 1) : ℝ) : ℂ) * iteratedDeriv (k + 1 + 1) F (r * x))
    Filter.univ_mem
    (Eventually.of_forall fun x => (dsl_integrand_continuous hF k x).aestronglyMeasurable)
    ((dsl_integrand_continuous hF k s).intervalIntegrable 0 1)
    (dsl_integrand_continuous hF (k + 1) s).aestronglyMeasurable
    (ae_of_all _ fun r hr x _ => by
      rw [uIoc_of_le zero_le_one] at hr
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr.1.le _)]
      calc r ^ (k + 1) * ‖iteratedDeriv (k + 1 + 1) F (r * x)‖ ≤ 1 * B (k + 1 + 1) :=
            mul_le_mul (pow_le_one₀ hr.1.le hr.2) (hB _ _) (norm_nonneg _) zero_le_one
        _ = B (k + 1 + 1) := one_mul _)
    intervalIntegrable_const
    (ae_of_all _ fun r _ x _ => by
      have h1 := (iterDeriv_hasDerivAt hF (k + 1) (r * x)).scomp x
        ((hasDerivAt_id' x).const_mul r)
      have h2 := h1.const_mul ((r ^ k : ℝ) : ℂ)
      refine h2.congr_deriv ?_
      rw [Complex.real_smul]
      push_cast
      ring)
  exact key.2

theorem norm_dsl_le {F : ℝ → ℂ} {B : ℕ → ℝ} (hB : ∀ j x, ‖iteratedDeriv j F x‖ ≤ B j) (k : ℕ)
    (s : ℝ) : ‖dsl F k s‖ ≤ B (k + 1) := by
  have h : ∀ r ∈ Ι (0 : ℝ) 1,
      ‖((r ^ k : ℝ) : ℂ) * iteratedDeriv (k + 1) F (r * s)‖ ≤ B (k + 1) := by
    intro r hr
    rw [uIoc_of_le zero_le_one] at hr
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr.1.le _)]
    calc r ^ k * ‖iteratedDeriv (k + 1) F (r * s)‖ ≤ 1 * B (k + 1) :=
          mul_le_mul (pow_le_one₀ hr.1.le hr.2) (hB _ _) (norm_nonneg _) zero_le_one
      _ = B (k + 1) := one_mul _
  have := intervalIntegral.norm_integral_le_of_norm_le_const h
  unfold dsl
  simpa using this

theorem iteratedDeriv_dsl {F : ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) {B : ℕ → ℝ}
    (hB : ∀ j x, ‖iteratedDeriv j F x‖ ≤ B j) :
    ∀ j k, iteratedDeriv j (dsl F k) = dsl F (k + j)
  | 0, k => by simp
  | j + 1, k => by
    rw [iteratedDeriv_succ', show deriv (dsl F k) = dsl F (k + 1) from
      funext fun s => (dsl_hasDerivAt hF hB k s).deriv, iteratedDeriv_dsl hF hB j (k + 1),
      show k + 1 + j = k + (j + 1) by omega]

theorem dsl_mul {F : ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hF0 : F 0 = 0) (s : ℝ) :
    F s = (s : ℂ) * dsl F 0 s := by
  have hd : ∀ r ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun r => F (r * s)) ((s : ℂ) * deriv F (r * s)) r := by
    intro r _
    have h1 := ((hF.differentiable (by simp)) (r * s)).hasDerivAt.scomp r (hasDerivAt_mul_const s)
    exact h1.congr_deriv (by rw [Complex.real_smul])
  have hc : Continuous fun r : ℝ => (s : ℂ) * deriv F (r * s) :=
    continuous_const.mul ((hF.continuous_deriv (by simp)).comp (continuous_mul_const s))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)
  simp only [one_mul, zero_mul, hF0, sub_zero] at h
  unfold dsl
  rw [← intervalIntegral.integral_const_mul, ← h]
  congr 1
  funext r
  simp [iteratedDeriv_one]

/-- **Divided differences of symbols (OURS).** If `F ∈ S(1,1)` with constants `B` and
`F(0) = 0`, then `F(s) = s·Q(s)` with `Q = dsl F 0 ∈ S(1,1)` with constants `B(j+1)`. -/
theorem dslope_symB {F : ℝ → ℂ} {B : ℕ → ℝ} (hF : SymB B 1 1 F) (hF0 : F 0 = 0) :
    SymB (fun j => B (j + 1)) 1 1 (dsl F 0) ∧ ∀ s, F s = (s : ℂ) * dsl F 0 s := by
  have hB : ∀ j x, ‖iteratedDeriv j F x‖ ≤ B j := fun j x => by simpa using hF.2 j x
  refine ⟨⟨?_, fun j x => ?_⟩, dsl_mul hF.1 hF0⟩
  · refine contDiff_of_differentiable_iteratedDeriv fun m _ => ?_
    rw [iteratedDeriv_dsl hF.1 hB m 0]
    exact fun s => (dsl_hasDerivAt hF.1 hB (0 + m) s).differentiableAt
  · rw [iteratedDeriv_dsl hF.1 hB j 0]
    simpa using norm_dsl_le hB (0 + j) x

theorem tsupport_dsl {F : ℝ → ℂ} (hmul : ∀ s, F s = (s : ℂ) * dsl F 0 s) {R : ℝ} (hR : 0 ≤ R)
    (hs : tsupport F ⊆ Icc (-R) R) : tsupport (dsl F 0) ⊆ Icc (-R) R := by
  apply closure_minimal _ isClosed_Icc
  intro s hs0
  by_contra hn
  have hs_ne : s ≠ 0 := by
    rintro rfl
    exact hn ⟨by linarith, hR⟩
  apply hn
  apply hs
  apply subset_tsupport
  rw [Function.mem_support, hmul s]
  exact mul_ne_zero (ofReal_ne_zero.mpr hs_ne) hs0

end H4P.HL.E.G7
