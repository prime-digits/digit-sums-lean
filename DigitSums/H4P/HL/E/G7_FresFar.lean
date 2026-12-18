import DigitSums.H4P.HL.E.G7_FresIBP

/-!
# Node G7.3a (Duet E seat): the far part of the Fresnel integral

`fres_far` (OURS, no Input): if `g` is a symbol at scale `1`, compactly supported (support of any
size), and `g = 0` on `(-1/4, 1/4)`, then for `b ≠ 0`, `re b ≥ 0`:
`|∫ g(s) e^{-bs²/2} ds| ≤ K/|b|²`, `K = 8π (C₂ + 12 C₁ + 48 C₀)`.

Proof: `g = s·Q₁`, `Q₁ = g/s`; `Q₁' = s·Q₂`, `Q₂ = Q₁'/s` (all smooth since they vanish near
`0`); two integrations by parts (`fresC_ibp`) give `fresC b g = b⁻² fresC b Q₂'`, and
`Q₂' = g''/s² - 3g'/s³ + 3g/s⁴`, so `|Q₂'(s)| ≤ 32 (C₂ + 12C₁ + 48C₀)/(1 + 16s²)`, whose integral
is `8π(…)` (`∫(1+x²)⁻¹ = π`). The weight `s^{-2}` is what makes the bound independent of the size
of the support (a crude sup-times-length bound would lose it).
-/

open MeasureTheory Set Complex Filter
open scoped Real Topology

namespace H4P.HL.E.G7

open H4P.HL.D.Case1

/-- `x ↦ x⁻¹`, complex-valued. -/
noncomputable def rinv (x : ℝ) : ℂ := ((x⁻¹ : ℝ) : ℂ)

theorem norm_rinv (x : ℝ) : ‖rinv x‖ = |x|⁻¹ := by
  simp [rinv]

theorem hasDerivAt_mul_rinv {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hx : x ≠ 0) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s => f s * rinv s) (f' * rinv x - f x * rinv x ^ 2) x := by
  have h := hf.mul (hasDerivAt_inv hx).ofReal_comp
  unfold rinv
  convert h using 1
  push_cast
  ring

theorem vanish_nhds {f : ℝ → ℂ} (hz : ∀ s, |s| < 1 / 4 → f s = 0) {s : ℝ} (hs : |s| < 1 / 4) :
    f =ᶠ[𝓝 s] fun _ => 0 := by
  have hmem : Ioo (-(1 / 4 : ℝ)) (1 / 4) ∈ 𝓝 s :=
    Ioo_mem_nhds (abs_lt.mp hs).1 (abs_lt.mp hs).2
  filter_upwards [hmem] with t ht
  exact hz t (abs_lt.mpr ⟨ht.1, ht.2⟩)

theorem deriv_vanish {f : ℝ → ℂ} (hz : ∀ s, |s| < 1 / 4 → f s = 0) :
    ∀ s, |s| < 1 / 4 → deriv f s = 0 := by
  intro s hs
  rw [(vanish_nhds hz hs).deriv_eq]
  simp

theorem contDiff_mul_rinv {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hz : ∀ s, |s| < 1 / 4 → f s = 0) : ContDiff ℝ (⊤ : ℕ∞) (fun s => f s * rinv s) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x = 0
  · have hx' : |x| < 1 / 4 := by rw [hx, abs_zero]; norm_num
    have : (fun s => f s * rinv s) =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
      filter_upwards [vanish_nhds hz hx'] with s hs
      rw [hs, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq this
  · exact hf.contDiffAt.mul (ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_inv ℝ hx))

theorem mul_rinv_eq {f : ℝ → ℂ} (hz : ∀ s, |s| < 1 / 4 → f s = 0) (s : ℝ) :
    f s = (s : ℂ) * (f s * rinv s) := by
  by_cases hs : s = 0
  · subst hs
    simp [hz 0 (by norm_num)]
  · have hs' : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs
    unfold rinv
    rw [ofReal_inv, mul_left_comm, mul_inv_cancel₀ hs', mul_one]

/-- **The far part (OURS).** -/
theorem fres_far {Cs : ℕ → ℝ} (hCs : ∀ j, 0 ≤ Cs j) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (b : ℂ) (g : ℝ → ℂ), b ≠ 0 → 0 ≤ b.re → SymB Cs 1 1 g →
      HasCompactSupport g → (∀ s, |s| < 1 / 4 → g s = 0) → ‖fresC b g‖ ≤ K / ‖b‖ ^ 2 := by
  set Kp : ℝ := 32 * (Cs 2 + 12 * Cs 1 + 48 * Cs 0) with hKp
  have hC0 : 0 ≤ Cs 2 + 12 * Cs 1 + 48 * Cs 0 := by
    have := hCs 0; have := hCs 1; have := hCs 2; positivity
  have hKp0 : 0 ≤ Kp := by rw [hKp]; positivity
  refine ⟨Kp * (π / 4), by positivity, fun b g hb hbre hg hgc hz => ?_⟩
  have hB : ∀ j x, ‖iteratedDeriv j g x‖ ≤ Cs j := fun j x => by simpa using hg.2 j x
  have hgd : ∀ x, HasDerivAt g (deriv g x) x := fun x =>
    ((hg.1.differentiable (by simp)) x).hasDerivAt
  have hg'c : ContDiff ℝ (⊤ : ℕ∞) (deriv g) := by simpa using hg.1.iterate_deriv 1
  have hg'd : ∀ x, HasDerivAt (deriv g) (deriv (deriv g) x) x := fun x =>
    ((hg'c.differentiable (by simp)) x).hasDerivAt
  -- `Q₁ = g/s`, `Q₂ = Q₁'/s`
  set Q₁ : ℝ → ℂ := fun s => g s * rinv s with hQ₁
  have hQ₁c : ContDiff ℝ (⊤ : ℕ∞) Q₁ := contDiff_mul_rinv hg.1 hz
  have hQ₁z : ∀ s, |s| < 1 / 4 → Q₁ s = 0 := fun s hs => by
    simp only [hQ₁, hz s hs, zero_mul]
  have hQ₁s : HasCompactSupport Q₁ := hgc.mul_right (f' := rinv)
  have hP₁c : ContDiff ℝ (⊤ : ℕ∞) (deriv Q₁) := by simpa using hQ₁c.iterate_deriv 1
  have hP₁z : ∀ s, |s| < 1 / 4 → deriv Q₁ s = 0 := deriv_vanish hQ₁z
  set Q₂ : ℝ → ℂ := fun s => deriv Q₁ s * rinv s with hQ₂
  have hQ₂c : ContDiff ℝ (⊤ : ℕ∞) Q₂ := contDiff_mul_rinv hP₁c hP₁z
  have hQ₂z : ∀ s, |s| < 1 / 4 → Q₂ s = 0 := fun s hs => by
    simp only [hQ₂, hP₁z s hs, zero_mul]
  have hQ₂s : HasCompactSupport Q₂ := hQ₁s.deriv.mul_right (f' := rinv)
  -- the two integrations by parts
  have e1 := fresC_ibp hb (hQ₁c.of_le (by exact_mod_cast le_top)) hQ₁s
  have hgQ : (fun s : ℝ => (s : ℂ) * Q₁ s) = g := funext fun s => (mul_rinv_eq hz s).symm
  rw [hgQ] at e1
  have e2 := fresC_ibp hb (hQ₂c.of_le (by exact_mod_cast le_top)) hQ₂s
  have hPQ : (fun s : ℝ => (s : ℂ) * Q₂ s) = deriv Q₁ := funext fun s => (mul_rinv_eq hP₁z s).symm
  rw [hPQ] at e2
  -- the pointwise bound on `Q₂'`
  have hbound : ∀ s, ‖deriv Q₂ s‖ ≤ Kp * (1 + (4 * s) ^ 2)⁻¹ := by
    intro s
    by_cases hs : |s| < 1 / 4
    · rw [deriv_vanish hQ₂z s hs, norm_zero]
      positivity
    have hs' : 1 / 4 ≤ |s| := not_lt.mp hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      norm_num at hs'
    have hQ₁' : ∀ x, x ≠ 0 →
        deriv Q₁ x = deriv g x * rinv x - g x * rinv x * rinv x := by
      intro x hx
      refine (hasDerivAt_mul_rinv hx (hgd x)).deriv.trans ?_
      ring
    have hEv : Q₂ =ᶠ[𝓝 s] fun x => (deriv g x * rinv x - g x * rinv x * rinv x) * rinv x := by
      filter_upwards [isOpen_ne.mem_nhds hs0] with x hx
      simp only [hQ₂]
      rw [hQ₁' x hx]
    have A1 := hasDerivAt_mul_rinv hs0 (hg'd s)
    have A2 := hasDerivAt_mul_rinv hs0 (hgd s)
    have A3 := hasDerivAt_mul_rinv hs0 A2
    have A5 := hasDerivAt_mul_rinv hs0 (A1.sub A3)
    have hval : deriv Q₂ s = deriv (deriv g) s * rinv s ^ 2 - 3 * deriv g s * rinv s ^ 3 +
        3 * g s * rinv s ^ 4 := by
      rw [hEv.deriv_eq]
      refine A5.deriv.trans ?_
      simp only [Pi.sub_apply]
      ring
    rw [hval]
    have hg0 : ‖g s‖ ≤ Cs 0 := by simpa using hB 0 s
    have hg1 : ‖deriv g s‖ ≤ Cs 1 := by simpa using hB 1 s
    have hg2 : ‖deriv (deriv g) s‖ ≤ Cs 2 := by
      have := hB 2 s
      rwa [iteratedDeriv_succ, iteratedDeriv_one] at this
    set q := |s|⁻¹ with hq
    have hspos : 0 < |s| := abs_pos.mpr hs0
    have hq0 : 0 ≤ q := inv_nonneg.mpr (abs_nonneg s)
    have hqs : q * |s| = 1 := inv_mul_cancel₀ hspos.ne'
    have hq4 : q ≤ 4 := by
      have : q * |s| ≤ 4 * |s| := by rw [hqs]; linarith
      exact le_of_mul_le_mul_right this hspos
    have h3 : q ^ 3 ≤ 4 * q ^ 2 := by
      have := mul_le_mul_of_nonneg_right hq4 (sq_nonneg q)
      nlinarith
    have h4 : q ^ 4 ≤ 16 * q ^ 2 := by
      have : q ^ 2 ≤ 16 := by nlinarith
      nlinarith [sq_nonneg q]
    have hq2 : q ^ 2 ≤ 32 * (1 + (4 * s) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have : q ^ 2 * s ^ 2 = 1 := by rw [← sq_abs s, ← mul_pow, hqs, one_pow]
      nlinarith
    have hρ := norm_rinv s
    rw [← hq] at hρ
    calc ‖deriv (deriv g) s * rinv s ^ 2 - 3 * deriv g s * rinv s ^ 3 + 3 * g s * rinv s ^ 4‖
        ≤ ‖deriv (deriv g) s * rinv s ^ 2‖ + ‖3 * deriv g s * rinv s ^ 3‖ +
            ‖3 * g s * rinv s ^ 4‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ = ‖deriv (deriv g) s‖ * q ^ 2 + 3 * (‖deriv g s‖ * q ^ 3) + 3 * (‖g s‖ * q ^ 4) := by
          simp [norm_pow, hρ]
          ring
      _ ≤ Cs 2 * q ^ 2 + 3 * (Cs 1 * (4 * q ^ 2)) + 3 * (Cs 0 * (16 * q ^ 2)) := by
          have e2' := mul_le_mul_of_nonneg_right hg2 (sq_nonneg q)
          have e1' := mul_le_mul hg1 h3 (by positivity) (hCs 1)
          have e0' := mul_le_mul hg0 h4 (by positivity) (hCs 0)
          linarith
      _ = (Cs 2 + 12 * Cs 1 + 48 * Cs 0) * q ^ 2 := by ring
      _ ≤ (Cs 2 + 12 * Cs 1 + 48 * Cs 0) * (32 * (1 + (4 * s) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hq2 hC0
      _ = Kp * (1 + (4 * s) ^ 2)⁻¹ := by rw [hKp]; ring
  -- integrate the bound
  have hint : Integrable (fun s : ℝ => Kp * (1 + (4 * s) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_mul_left' (by norm_num : (4 : ℝ) ≠ 0)).const_mul Kp
  have hval : ∫ s : ℝ, Kp * (1 + (4 * s) ^ 2)⁻¹ = Kp * (π / 4) := by
    rw [integral_const_mul]
    have := MeasureTheory.Measure.integral_comp_mul_left (fun x : ℝ => (1 + x ^ 2)⁻¹) 4
    rw [this, integral_univ_inv_one_add_sq, smul_eq_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4⁻¹)]
    ring
  have h3 : ‖fresC b (deriv Q₂)‖ ≤ Kp * (π / 4) := by
    rw [← hval]
    unfold fresC
    refine norm_integral_le_of_norm_le hint (ae_of_all _ fun s => ?_)
    rw [norm_mul]
    calc ‖deriv Q₂ s‖ * ‖qE b s‖ ≤ ‖deriv Q₂ s‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_qE_le hbre s) (norm_nonneg _)
      _ ≤ Kp * (1 + (4 * s) ^ 2)⁻¹ := by rw [mul_one]; exact hbound s
  rw [e1, e2, norm_mul, norm_mul, norm_inv]
  have hb0 : 0 < ‖b‖ := norm_pos_iff.mpr hb
  calc ‖b‖⁻¹ * (‖b‖⁻¹ * ‖fresC b (deriv Q₂)‖) ≤ ‖b‖⁻¹ * (‖b‖⁻¹ * (Kp * (π / 4))) := by
        gcongr
    _ = Kp * (π / 4) / ‖b‖ ^ 2 := by
        ring

end H4P.HL.E.G7
