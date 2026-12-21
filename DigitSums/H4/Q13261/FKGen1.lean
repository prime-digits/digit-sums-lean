import Mathlib
import DigitSums.H4.Q13261.FKFinal

/-!
# Q13313 / FKGen1: grid discretisation of a finite measure on `[0,1)`
-/

namespace Q13313

open MeasureTheory Finset

noncomputable def muHatG (μ : Measure ℝ) (h : ℤ) : ℂ := ∫ x, ee (-((h : ℝ) * x)) ∂μ

noncomputable def ImomG (μ : Measure ℝ) (H r : ℕ) : ℝ :=
  (1 / (H : ℝ)) * ∑ h ∈ Finset.Ioo (-(H : ℤ)) H, (1 - |(h : ℝ)| / H) * ‖muHatG μ h‖ ^ (2 * r)

lemma ee_continuous : Continuous ee := by unfold ee; fun_prop

lemma norm_ee_sub (a b : ℝ) : ‖ee a - ee b‖ ≤ 2 * Real.pi * |a - b| := by
  have h : ee a - ee b = ee b * (Complex.exp (Complex.I * ((2 * Real.pi * (a - b) : ℝ) : ℂ)) - 1) := by
    unfold ee; rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2 <;> push_cast <;> ring
  rw [h, norm_mul, norm_ee, one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  simp [abs_of_pos Real.pi_pos]

/-- clip a natural number into `Fin N`. -/
def clip (N : ℕ) [NeZero N] (n : ℕ) : Fin N := ⟨min n (N - 1), by have := NeZero.pos N; omega⟩

/-- the grid map `x ↦ ⌊N x⌋` clipped to `Fin N`. -/
noncomputable def psi (N : ℕ) [NeZero N] (x : ℝ) : Fin N := clip N ⌊(N : ℝ) * x⌋₊

lemma measurable_psi (N : ℕ) [NeZero N] : Measurable (psi N) :=
  (measurable_from_top (f := clip N)).comp (Nat.measurable_floor.comp (measurable_const.mul measurable_id))

end Q13313
