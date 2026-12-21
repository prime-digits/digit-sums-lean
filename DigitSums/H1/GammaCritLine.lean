import Mathlib

open Complex Real ComplexConjugate

namespace DigitSums.H1.GammaCritLine

/-- `Γ(1/2+iy) · Γ(1/2-iy) = π / cosh(π y)` (reflection formula on the critical line). -/
theorem Gamma_half_mul_conj (y : ℝ) :
    Gamma (1/2 + y * I) * Gamma (1/2 - y * I) = (Real.pi : ℂ) / Complex.cosh (Real.pi * y) := by
  have h := Complex.Gamma_mul_Gamma_one_sub (1/2 + y * I)
  have e : (1 : ℂ) - (1/2 + y * I) = 1/2 - y * I := by ring
  rw [e] at h
  rw [h]
  have : Complex.sin (Real.pi * (1/2 + y * I)) = Complex.cosh (Real.pi * y) := by
    rw [mul_add, Complex.sin_add, show (Real.pi : ℂ) * (1/2) = Real.pi / 2 by ring, Complex.sin_pi_div_two,
      Complex.cos_pi_div_two]
    rw [show (Real.pi : ℂ) * (y * I) = (Real.pi * y : ℂ) * I by ring, Complex.cos_mul_I]
    simp
  rw [this]

/-- `‖Γ(1/2+iy)‖² = π / cosh(π y)`. -/
theorem norm_Gamma_half_sq (y : ℝ) :
    ‖Gamma (1/2 + y * I)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * y) := by
  have hc : Gamma (1/2 - y * I) = conj (Gamma (1/2 + y * I)) := by
    rw [← Complex.Gamma_conj]; congr 1; simp [Complex.ext_iff]
  have h := Gamma_half_mul_conj y
  rw [hc, Complex.mul_conj] at h
  have hn : (Complex.normSq (Gamma (1/2 + y * I)) : ℂ) = (Real.pi : ℂ) / Complex.cosh (Real.pi * y) := h
  have hco : Complex.cosh (Real.pi * y) = ((Real.cosh (Real.pi * y) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cosh, Complex.ofReal_mul]
  rw [hco, ← Complex.ofReal_div] at hn
  have := Complex.ofReal_injective hn
  rw [← this, Complex.normSq_eq_norm_sq]

end DigitSums.H1.GammaCritLine

#print axioms DigitSums.H1.GammaCritLine.norm_Gamma_half_sq
