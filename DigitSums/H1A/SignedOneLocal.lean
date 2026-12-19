import Mathlib
import DigitSums.H1A.SignedOneBC
/-!
# Local bound for `1/g` on a block (`SignedOneLocal`)

v4.3 ll. 1077–1084: on any point `1 - v + it` of the deformed contour (`v ≤ d/2`), the
Borel–Carathéodory lemma on the disk centred at `1 + 1/log N + it` of radius `2v + 1/log N`
gives `|1/L(1-v+it,χ)| ≪ n^C (2JT)^{16v}`.

`inv_bound_block`: abstract version.  If `g` is holomorphic on `Re s > 1/2`, has no zero `ρ` with
`3/4 ≤ Re ρ`, `|Im ρ - t₀| ≤ 4` and `Re ρ > 1 - d`, satisfies `log ‖g z‖ ≤ max(1 - Re z, 0) Λ + Λ₀`
near the block and `-log ‖g(1+δ+it)‖ ≤ Λ₁` on the centre line, then on the block
`[1 + δ - d/2, 1 + δ] × [t₀, t₀ + 1]`:
`g s ≠ 0` and `‖(g s)⁻¹‖ ≤ exp(3Λ₁ + 2Λ₀ + 2 + 4 (1 + δ - Re s) Λ)`.
-/

namespace SignedOne

open Complex Metric

noncomputable section

theorem inv_bound_block {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g {s : ℂ | 1 / 2 < s.re})
    {δ d Λ Λ₀ Λ₁ t₀ : ℝ} (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8) (hd : d ≤ 1 / 4) (hΛ : 0 ≤ Λ)
    (hzf : ∀ ρ : ℂ, g ρ = 0 → 3 / 4 ≤ ρ.re → |ρ.im - t₀| ≤ 4 → ρ.re ≤ 1 - d)
    (hgrowth : ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 2 → |z.im - t₀| ≤ 2 →
      Real.log ‖g z‖ ≤ max (1 - z.re) 0 * Λ + Λ₀)
    (hlow : ∀ t : ℝ, |t - t₀| ≤ 1 → -Real.log ‖g ((1 + δ : ℝ) + t * I)‖ ≤ Λ₁)
    {s : ℂ} (hs1 : t₀ ≤ s.im) (hs2 : s.im ≤ t₀ + 1) (hs3 : 1 + δ - d / 2 ≤ s.re)
    (hs4 : s.re ≤ 1 + δ) :
    g s ≠ 0 ∧ ‖(g s)⁻¹‖ ≤ Real.exp (3 * Λ₁ + 2 * Λ₀ + 2 + 4 * (1 + δ - s.re) * Λ) := by
  set r := 1 + δ - s.re with hr
  have hr0 : 0 ≤ r := by linarith
  have hrd : r ≤ d / 2 := by linarith
  set s₀ : ℂ := ((1 + δ : ℝ) : ℂ) + s.im * I with hs₀
  set R := 2 * r + δ with hR
  have hRpos : 0 < R := by linarith
  have hs₀re : s₀.re = 1 + δ := by simp [hs₀]
  have hs₀im : s₀.im = s.im := by simp [hs₀]
  have hdist : ‖s - s₀‖ = r := by
    have : s - s₀ = ((-r : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hs₀, hr]
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hr0]
  have hsball : s ∈ ball s₀ R := by
    rw [mem_ball, dist_eq_norm, hdist]; linarith
  -- geometry of the ball
  have hball : ∀ z ∈ ball s₀ R, 1 - 2 * r < z.re ∧ z.re < 2 ∧ |z.im - t₀| < 2 := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have h1 := Complex.abs_re_le_norm (z - s₀)
    have h2 := Complex.abs_im_le_norm (z - s₀)
    simp only [sub_re, sub_im, hs₀re, hs₀im] at h1 h2
    have h1' := abs_lt.mp (lt_of_le_of_lt h1 hz)
    have h2' := abs_lt.mp (lt_of_le_of_lt h2 hz)
    refine ⟨by linarith, by linarith, ?_⟩
    rw [abs_lt]; constructor <;> linarith
  have hne : ∀ z ∈ ball s₀ R, g z ≠ 0 := by
    intro z hz h0
    obtain ⟨h1, _, h3⟩ := hball z hz
    have := hzf z h0 (by linarith) (by linarith)
    linarith
  have hgd : DifferentiableOn ℂ g (ball s₀ R) :=
    hg.mono fun z hz => by
      show 1 / 2 < z.re
      linarith [(hball z hz).1]
  have hM : ∀ z ∈ ball s₀ R, Real.log ‖g z‖ ≤ 2 * r * Λ + Λ₀ := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := hball z hz
    refine le_trans (hgrowth z (by linarith) h2.le h3.le) ?_
    have : max (1 - z.re) 0 ≤ 2 * r := max_le (by linarith) (by linarith)
    nlinarith
  have hlow0 : -Real.log ‖g s₀‖ ≤ Λ₁ := by
    have := hlow s.im (by rw [abs_le]; constructor <;> linarith)
    simpa [hs₀] using this
  have hBC := inv_log_bound hRpos hgd hne hM hsball
  rw [hdist] at hBC
  have hratio : r / (R - r) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hM0 : Real.log ‖g s₀‖ ≤ 2 * r * Λ + Λ₀ := hM s₀ (mem_ball_self hRpos)
  have hpos : 0 ≤ 2 * r * Λ + Λ₀ - Real.log ‖g s₀‖ + 1 := by linarith
  have hlog : Real.log ‖(g s)⁻¹‖ ≤ 3 * Λ₁ + 2 * Λ₀ + 2 + 4 * r * Λ := by
    have e : 2 * (2 * r * Λ + Λ₀ - Real.log ‖g s₀‖ + 1) * r / (R - r) =
        2 * (2 * r * Λ + Λ₀ - Real.log ‖g s₀‖ + 1) * (r / (R - r)) := by ring
    rw [e] at hBC
    have := mul_le_mul_of_nonneg_left hratio (by linarith : 0 ≤ 2 * (2 * r * Λ + Λ₀ -
      Real.log ‖g s₀‖ + 1))
    linarith
  have hgs : g s ≠ 0 := hne s hsball
  refine ⟨hgs, ?_⟩
  have hnpos : 0 < ‖(g s)⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hgs)
  calc ‖(g s)⁻¹‖ = Real.exp (Real.log ‖(g s)⁻¹‖) := (Real.exp_log hnpos).symm
    _ ≤ _ := Real.exp_le_exp.mpr hlog

end

end SignedOne

#print axioms SignedOne.inv_bound_block
