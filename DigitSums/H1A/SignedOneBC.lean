import Mathlib
/-!
# Borel–Carathéodory bound for `1/g` on a zero-free disk (`SignedOneBC`)

v4.3 ll. 1077–1088: on a zero-free disk the Borel–Carathéodory lemma bounds `1/L`.
We use Mathlib's `Complex.borelCaratheodory` (no new input) and a holomorphic logarithm,
built as a primitive of `g'/g` (`DifferentiableOn.isExactOn_ball`).

`inv_log_bound`: if `g` is holomorphic and zero-free on `B(s₀, R)` and `log ‖g‖ ≤ M` there, then
for `z ∈ B(s₀,R)`
`log ‖g z‖⁻¹ ≤ -log ‖g s₀‖ + 2 (M - log ‖g s₀‖ + 1) ‖z - s₀‖ / (R - ‖z - s₀‖)`.
-/

namespace SignedOne

open Complex Metric

noncomputable section

/-- A holomorphic logarithm on a zero-free disk. -/
theorem exists_log_ball {g : ℂ → ℂ} {s₀ : ℂ} {R : ℝ} (hg : DifferentiableOn ℂ g (ball s₀ R))
    (hne : ∀ z ∈ ball s₀ R, g z ≠ 0) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball s₀ R) ∧ ∀ z ∈ ball s₀ R, Complex.exp (F z) = g z := by
  by_cases hR : R ≤ 0
  · refine ⟨fun _ => 0, differentiableOn_const _, fun z hz => ?_⟩
    rw [ball_eq_empty.mpr hR] at hz; exact absurd hz (Set.notMem_empty _)
  push Not at hR
  have hopen : IsOpen (ball s₀ R) := isOpen_ball
  have hd : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball s₀ R) :=
    (hg.deriv hopen).div hg hne
  obtain ⟨P, hP⟩ := hd.isExactOn_ball
  -- `h = g · exp(-P)` is constant
  have hPd : DifferentiableOn ℂ P (ball s₀ R) := fun z hz => (hP z hz).differentiableAt.differentiableWithinAt
  set h : ℂ → ℂ := fun z => g z * Complex.exp (-P z) with hh
  have hhd : DifferentiableOn ℂ h (ball s₀ R) := hg.mul (hPd.neg.cexp)
  have hderiv : (ball s₀ R).EqOn (deriv h) 0 := by
    intro z hz
    have hgz : HasDerivAt g (deriv g z) z :=
      (hg.differentiableAt (hopen.mem_nhds hz)).hasDerivAt
    have hPz := hP z hz
    have : HasDerivAt h (deriv g z * Complex.exp (-P z) +
        g z * (Complex.exp (-P z) * (-(deriv g z / g z)))) z :=
      hgz.mul (hPz.neg.cexp)
    rw [this.deriv]
    simp only [Pi.zero_apply]
    field_simp [hne z hz]
    ring
  have hconst : ∀ z ∈ ball s₀ R, h z = h s₀ := fun z hz =>
    hopen.is_const_of_deriv_eq_zero (convex_ball s₀ R).isPreconnected hhd hderiv hz
      (mem_ball_self hR)
  have hs₀ : g s₀ ≠ 0 := hne s₀ (mem_ball_self hR)
  have hh0 : h s₀ ≠ 0 := mul_ne_zero hs₀ (Complex.exp_ne_zero _)
  refine ⟨fun z => P z + Complex.log (h s₀), hPd.add_const _, fun z hz => ?_⟩
  rw [Complex.exp_add, Complex.exp_log hh0, ← hconst z hz, hh]
  simp only
  rw [mul_comm, mul_assoc, ← Complex.exp_add]; simp

/-- **Borel–Carathéodory bound for `1/g`.** -/
theorem inv_log_bound {g : ℂ → ℂ} {s₀ : ℂ} {R M : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (ball s₀ R)) (hne : ∀ z ∈ ball s₀ R, g z ≠ 0)
    (hM : ∀ z ∈ ball s₀ R, Real.log ‖g z‖ ≤ M) {z : ℂ} (hz : z ∈ ball s₀ R) :
    Real.log ‖(g z)⁻¹‖ ≤ -Real.log ‖g s₀‖ +
      2 * (M - Real.log ‖g s₀‖ + 1) * ‖z - s₀‖ / (R - ‖z - s₀‖) := by
  obtain ⟨F, hFd, hF⟩ := exists_log_ball hg hne
  have hs₀ : s₀ ∈ ball s₀ R := mem_ball_self hR
  have hre : ∀ w ∈ ball s₀ R, (F w).re = Real.log ‖g w‖ := by
    intro w hw
    rw [← hF w hw, Complex.norm_exp, Real.log_exp]
  set f : ℂ → ℂ := fun w => F (s₀ + w) - F s₀ with hf
  have hmap : ∀ w ∈ ball (0 : ℂ) R, s₀ + w ∈ ball s₀ R := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw ⊢
    simpa using hw
  set M' := M - Real.log ‖g s₀‖ + 1 with hM'
  have hM'pos : 0 < M' := by have := hM s₀ hs₀; rw [hM']; linarith
  have hfd : DifferentiableOn ℂ f (ball 0 R) := by
    have h1 : DifferentiableOn ℂ (fun w => F (s₀ + w)) (ball 0 R) :=
      hFd.comp (differentiableOn_id.const_add s₀) (fun w hw => hmap w hw)
    exact h1.sub_const _
  have hfre : Set.MapsTo f (ball 0 R) {w | w.re ≤ M'} := by
    intro w hw
    simp only [Set.mem_ofPred_eq, hf, Complex.sub_re]
    rw [hre _ (hmap w hw), hre _ hs₀]
    have := hM _ (hmap w hw)
    rw [hM']; linarith
  have hzw : z - s₀ ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_eq_norm] at hz ⊢; simpa using hz
  have hBC := Complex.borelCaratheodory_zero hM'pos hfd hfre hR hzw (by simp [hf])
  have hfz : f (z - s₀) = F z - F s₀ := by simp only [hf, add_sub_cancel]
  rw [hfz] at hBC
  have hlog : Real.log ‖(g z)⁻¹‖ = -(F z).re := by
    rw [norm_inv, Real.log_inv, hre z hz]
  rw [hlog]
  have h1 : -(F z).re = -(F s₀).re - (F z - F s₀).re := by simp; ring
  rw [h1, hre s₀ hs₀]
  have h2 : -(F z - F s₀).re ≤ ‖F z - F s₀‖ := by
    have := Complex.abs_re_le_norm (F z - F s₀); have := neg_le_abs (F z - F s₀).re; linarith
  linarith

end

end SignedOne

#print axioms SignedOne.inv_log_bound
