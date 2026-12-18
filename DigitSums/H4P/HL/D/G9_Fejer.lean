import Mathlib

/-!
# Node G9, analytic core (Case 1 of `lem:grh-L2`, v7.1 l.244–250): the oscillatory kernel

The paper (l.246–250) bounds `∫_{|v| ≤ 1/U} |∑_ρ a_ρ e^{-iγv}|² dv` by majorizing `1_{|v| ≤ 1/U}`
with a Fejér kernel, after separating the weight `w(|γ|/(2π|ξ|))` from the phase by Mellin
inversion (l.242). We use instead the following elementary estimate, which keeps the weight inside
the integral (so no Mellin inversion of `w` is needed): for a continuous `g` with `|g| ≤ 1` that is
`Λ`-Lipschitz on `[α, ∞)`, and `δ ≠ 0`,

  `|∫_α^β e^{-iδu} g(u) du| ≤ (π/|δ|) (1 + (β − α) Λ)`        (`osc_shift`)

(shift `u ↦ u + π/|δ|`, which flips the sign of `e^{-iδu}`: the classical "shift trick" form of the
first-derivative test). Together with the trivial bound `β − α` this gives the kernel

  `|∫_α^β e^{-iδu} g(u) du| ≤ π (1 + (β − α) Λ) / max(⌊|δ|⌋, 1)`  (`osc_kernel`, for `β − α ≤ 1`),

which plays the role of the Fejér kernel `(8π/U)(1 − |γ₁ − γ₂|/U)_+` of l.248 in the double sum
over zeros (`G9_MainL2.lean`).
-/

open MeasureTheory Set Complex
open scoped Real

namespace H4P.HL.D.Case1

/-- The phase `e^{-iδu}`. -/
noncomputable def ph (δ u : ℝ) : ℂ := Complex.exp (-((δ : ℂ) * (u : ℂ)) * I)

lemma ph_cont (δ : ℝ) : Continuous (ph δ) := by unfold ph; fun_prop

lemma norm_ph (δ u : ℝ) : ‖ph δ u‖ = 1 := by
  unfold ph; rw [Complex.norm_exp]; simp

lemma ph_shift (δ u : ℝ) (hδ : δ ≠ 0) : ph δ (u + π / |δ|) = -ph δ u := by
  unfold ph
  have e1 : -((δ : ℂ) * ((u + π / |δ| : ℝ) : ℂ)) * I =
      -((δ : ℂ) * (u : ℂ)) * I + (-(δ * (π / |δ|) : ℝ) : ℂ) * I := by push_cast; ring
  rw [e1, Complex.exp_add]
  rcases lt_or_gt_of_ne hδ with h | h
  · rw [abs_of_neg h]
    have : δ * (π / -δ) = -π := by field_simp
    rw [this]; push_cast; rw [neg_neg, Complex.exp_pi_mul_I]; ring
  · rw [abs_of_pos h]
    have : δ * (π / δ) = π := by field_simp
    rw [this]
    rw [show -(π : ℂ) * I = -(π * I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

/-- **The shift estimate.** -/
theorem osc_shift (g : ℝ → ℂ) (hg : Continuous g) (hb : ∀ u, ‖g u‖ ≤ 1)
    {α β Λ δ : ℝ} (hαβ : α ≤ β) (hΛ : 0 ≤ Λ)
    (hlip : ∀ u v, α ≤ u → α ≤ v → ‖g u - g v‖ ≤ Λ * |u - v|) (hδ : δ ≠ 0) :
    ‖∫ u in α..β, ph δ u * g u‖ ≤ π / |δ| * (1 + (β - α) * Λ) := by
  obtain ⟨h, hh⟩ : ∃ h, h = π / |δ| := ⟨_, rfl⟩
  have hpos : 0 < h := hh ▸ div_pos Real.pi_pos (abs_pos.mpr hδ)
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℂ, F = fun u => ph δ u * g (u + h) := ⟨_, rfl⟩
  have hFc : Continuous F := hF ▸ (ph_cont δ).mul (hg.comp (continuous_id.add continuous_const))
  have hfc : Continuous (fun u => ph δ u * g u) := (ph_cont δ).mul hg
  have hi : ∀ a b, IntervalIntegrable F volume a b := fun a b => hFc.intervalIntegrable a b
  have e : ∀ u, F u = -(ph δ (u + h) * g (u + h)) := fun u => by
    rw [hF, hh, ph_shift δ u hδ]; ring
  have h1 : (∫ u in α..β, ph δ u * g u) = -∫ u in (α - h)..(β - h), F u := by
    have := intervalIntegral.integral_comp_add_right (fun u => ph δ u * g u) (a := α - h)
      (b := β - h) h
    rw [sub_add_cancel, sub_add_cancel] at this
    rw [← this, ← intervalIntegral.integral_neg]
    congr 1; funext u; rw [e u, neg_neg]
  have hsplit : (∫ u in (α - h)..(β - h), F u) =
      (∫ u in (α - h)..α, F u) + (∫ u in α..β, F u) + ∫ u in β..(β - h), F u := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
      intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
  have hd : (∫ u in α..β, ph δ u * (g u - g (u + h))) =
      (∫ u in α..β, ph δ u * g u) - ∫ u in α..β, F u := by
    rw [← intervalIntegral.integral_sub (hfc.intervalIntegrable _ _) (hi _ _)]
    congr 1; funext u; rw [hF]; ring
  have h2 : 2 * (∫ u in α..β, ph δ u * g u) = (∫ u in α..β, ph δ u * (g u - g (u + h)))
      - (∫ u in (α - h)..α, F u) - ∫ u in β..(β - h), F u := by
    rw [hd]
    have := h1; rw [hsplit] at this
    linear_combination this
  have b1 : ‖∫ u in α..β, ph δ u * (g u - g (u + h))‖ ≤ Λ * h * |β - α| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le hαβ] at hx
    rw [norm_mul, norm_ph, one_mul]
    have := hlip x (x + h) hx.1.le (by linarith [hx.1])
    calc ‖g x - g (x + h)‖ ≤ Λ * |x - (x + h)| := this
      _ = Λ * h := by rw [show x - (x + h) = -h by ring, abs_neg, abs_of_pos hpos]
  have hFb : ∀ x, ‖F x‖ ≤ 1 := fun x => by rw [hF, norm_mul, norm_ph, one_mul]; exact hb _
  have b2 : ‖∫ u in (α - h)..α, F u‖ ≤ 1 * |α - (α - h)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => hFb x)
  have b3 : ‖∫ u in β..(β - h), F u‖ ≤ 1 * |β - h - β| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => hFb x)
  rw [show α - (α - h) = h by ring, abs_of_pos hpos] at b2
  rw [show β - h - β = -h by ring, abs_neg, abs_of_pos hpos] at b3
  rw [abs_of_nonneg (by linarith : 0 ≤ β - α)] at b1
  have h3 : 2 * ‖∫ u in α..β, ph δ u * g u‖ ≤ Λ * h * (β - α) + 1 * h + 1 * h := by
    have : ‖(2 : ℂ) * (∫ u in α..β, ph δ u * g u)‖ = 2 * ‖∫ u in α..β, ph δ u * g u‖ := by
      rw [norm_mul]; norm_num
    rw [← this, h2]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add b1 b2)) b3)
  have : 0 ≤ (β - α) * Λ * h := by have := mul_nonneg (by linarith : 0 ≤ β - α) hΛ; positivity
  nlinarith

/-- The trivial bound. -/
theorem osc_trivial (g : ℝ → ℂ) (hb : ∀ u, ‖g u‖ ≤ 1) {α β : ℝ} (hαβ : α ≤ β) (δ : ℝ) :
    ‖∫ u in α..β, ph δ u * g u‖ ≤ β - α := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := α) (b := β) (C := 1)
    (f := fun u => ph δ u * g u) (fun x _ => by rw [norm_mul, norm_ph, one_mul]; exact hb x)
  rwa [one_mul, abs_of_nonneg (by linarith)] at this

/-- **The kernel (the Fejér-kernel step of l.246–248).** For `β − α ≤ 1`. -/
theorem osc_kernel (g : ℝ → ℂ) (hg : Continuous g) (hb : ∀ u, ‖g u‖ ≤ 1)
    {α β Λ : ℝ} (hαβ : α ≤ β) (hℓ : β - α ≤ 1) (hΛ : 0 ≤ Λ)
    (hlip : ∀ u v, α ≤ u → α ≤ v → ‖g u - g v‖ ≤ Λ * |u - v|) (δ : ℝ) :
    ‖∫ u in α..β, ph δ u * g u‖ ≤ π * (1 + (β - α) * Λ) / max (⌊|δ|⌋₊ : ℝ) 1 := by
  have hc : 1 ≤ 1 + (β - α) * Λ := by have := mul_nonneg (by linarith : 0 ≤ β - α) hΛ; linarith
  have hpi : 3 < π := Real.pi_gt_three
  rcases Nat.eq_zero_or_pos ⌊|δ|⌋₊ with hk | hk
  · rw [hk]; simp only [Nat.cast_zero, zero_le_one, max_eq_right, div_one]
    refine (osc_trivial g hb hαβ δ).trans ?_
    nlinarith
  · have hk1 : (1 : ℝ) ≤ ⌊|δ|⌋₊ := by exact_mod_cast hk
    have hkd : (⌊|δ|⌋₊ : ℝ) ≤ |δ| := Nat.floor_le (abs_nonneg _)
    have hδ : δ ≠ 0 := by
      intro h0; simp [h0] at hk
    rw [max_eq_left hk1]
    refine (osc_shift g hg hb hαβ hΛ hlip hδ).trans ?_
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_left (by positivity) (by linarith) hkd

end H4P.HL.D.Case1

#print axioms H4P.HL.D.Case1.osc_shift
#print axioms H4P.HL.D.Case1.osc_kernel
