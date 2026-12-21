import Mathlib

/-!
# N3.6 (`lem:selberg`), part 1: Gaussian Gallagher inequality

`∫_ℝ e^{-(u-a)²} |Σ_j c_j e^{iγ_j u}|² du ≤ √π · K · Σ_j |c_j|²`  where
`K ≥ sup_j Σ_{j'} e^{-(γ_j-γ_j')²/4}`; interval version with factor `e^{ℓ²/4}`.
Elementary; no literature input.
-/

open MeasureTheory Complex Finset

namespace N36

/-- `∫ e^{-(u-a)²} e^{ixu} du = √π e^{iax} e^{-x²/4}`. -/
theorem gauss_osc (a x : ℝ) :
    ∫ u : ℝ, ((Real.exp (-(u - a) ^ 2) : ℝ) : ℂ) * cexp (I * x * u) =
      (Real.sqrt Real.pi : ℂ) * cexp (I * a * x) * ((Real.exp (-x ^ 2 / 4) : ℝ) : ℂ) := by
  have h : ∀ u : ℝ, ((Real.exp (-(u - a) ^ 2) : ℝ) : ℂ) * cexp (I * x * u) =
      cexp ((-1 : ℂ) * (u : ℂ) ^ 2 + (2 * a + I * x) * u + (-(a : ℂ) ^ 2)) := by
    intro u
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [h]
  have hb : ((-1 : ℂ)).re < 0 := by simp
  rw [integral_cexp_quadratic hb]
  have e1 : ((Real.pi : ℂ) / -(-1 : ℂ)) = (Real.pi : ℂ) := by simp
  rw [e1]
  have e2 : ((Real.pi : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    have := Complex.ofReal_cpow Real.pi_pos.le (1 / 2 : ℝ)
    push_cast at this
    rw [← this, ← Real.sqrt_eq_rpow]
  rw [e2, mul_assoc]
  congr 1
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem norm_gauss_osc (a x : ℝ) :
    ‖∫ u : ℝ, ((Real.exp (-(u - a) ^ 2) : ℝ) : ℂ) * cexp (I * x * u)‖ =
      Real.sqrt Real.pi * Real.exp (-x ^ 2 / 4) := by
  rw [gauss_osc, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_exp]
  have : (I * a * x : ℂ).re = 0 := by simp
  rw [this, Real.exp_zero, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.exp_pos _).le]

end N36
