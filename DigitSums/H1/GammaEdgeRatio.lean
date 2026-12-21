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

namespace DigitSums.H1.GammaEdgeRatio

/-- `‖Γ(iy)‖² · (y sinh(π y)) = π` for `y ≠ 0` (reflection formula on the imaginary axis). -/
theorem norm_Gamma_iy_sq (y : ℝ) (hy : y ≠ 0) :
    ‖Gamma (y * I)‖ ^ 2 * (y * Real.sinh (Real.pi * y)) = Real.pi := by
  have hne : ((-y : ℝ) * I : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast neg_ne_zero.mpr hy) I_ne_zero
  have h1 : Gamma (1 - y * I) = (-(y : ℂ) * I) * Gamma (-(y * I)) := by
    have := Complex.Gamma_add_one (-(y * I)) (by simpa [neg_mul] using hne)
    rw [show (1:ℂ) - y * I = -(y * I) + 1 by ring, this]; ring
  have h2 := Complex.Gamma_mul_Gamma_one_sub (y * I)
  have hc : Gamma (-(y * I)) = conj (Gamma (y * I)) := by
    rw [← Complex.Gamma_conj]; congr 1; simp [Complex.ext_iff]
  have hsin : Complex.sin (Real.pi * (y * I)) = (Real.sinh (Real.pi * y) : ℂ) * I := by
    rw [show (Real.pi : ℂ) * (y * I) = ((Real.pi * y : ℝ) : ℂ) * I by push_cast; ring, Complex.sin_mul_I]
    rw [Complex.ofReal_sinh]
  have hs : Real.sinh (Real.pi * y) ≠ 0 := by
    intro h0
    have hp : Real.pi * y = 0 := Real.sinh_eq_zero.mp h0
    rcases mul_eq_zero.mp hp with h | h
    · exact Real.pi_ne_zero h
    · exact hy h
  rw [h1, hc, hsin] at h2
  have h3 : (-(y : ℂ) * I) * (Complex.normSq (Gamma (y * I)) : ℂ)
      = Real.pi / ((Real.sinh (Real.pi * y) : ℂ) * I) := by
    rw [← h2, ← Complex.mul_conj]; ring
  have hsC : (Real.sinh (Real.pi * y) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have h4 : ((y * Real.sinh (Real.pi * y) * Complex.normSq (Gamma (y * I)) : ℝ) : ℂ)
      = (Real.pi : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_mul]
    have : (-(y : ℂ) * I) * (Complex.normSq (Gamma (y * I)) : ℂ) * ((Real.sinh (Real.pi * y) : ℂ) * I)
        = Real.pi := by
      rw [h3]; field_simp
    linear_combination this + ((y : ℂ) * (Real.sinh (Real.pi * y) : ℂ) *
      (Complex.normSq (Gamma (y * I)) : ℂ)) * Complex.I_sq
  have h5 := Complex.ofReal_injective h4
  rw [← Complex.normSq_eq_norm_sq]; linarith

/-- Even-character edge: `‖Γ(1/2+iy)‖² ≤ |y| ‖Γ(iy)‖²`; i.e. `|Γ((1-it)/2)/Γ(it/2)|² = y tanh(πy)`. -/
theorem norm_Gamma_half_sq_le (y : ℝ) (hy : y ≠ 0) :
    ‖Gamma (1/2 + y * I)‖ ^ 2 = ‖Gamma (y * I)‖ ^ 2 * (y * Real.tanh (Real.pi * y)) ∧
    ‖Gamma (1/2 + y * I)‖ ^ 2 ≤ |y| * ‖Gamma (y * I)‖ ^ 2 := by
  have h1 := norm_Gamma_iy_sq y hy
  have h2 := DigitSums.H1.GammaCritLine.norm_Gamma_half_sq y
  have hs : Real.sinh (Real.pi * y) ≠ 0 := by
    intro h0
    rcases mul_eq_zero.mp (Real.sinh_eq_zero.mp h0) with h | h
    · exact Real.pi_ne_zero h
    · exact hy h
  have hc : 0 < Real.cosh (Real.pi * y) := Real.cosh_pos _
  have key : ‖Gamma (1/2 + y * I)‖ ^ 2 = ‖Gamma (y * I)‖ ^ 2 * (y * Real.tanh (Real.pi * y)) := by
    rw [h2, Real.tanh_eq_sinh_div_cosh]
    have : ‖Gamma (y * I)‖ ^ 2 = Real.pi / (y * Real.sinh (Real.pi * y)) := by
      field_simp [hy, hs]; linarith
    rw [this]; field_simp
  refine ⟨key, ?_⟩
  rw [key, mul_comm (|y|)]
  have ht : y * Real.tanh (Real.pi * y) ≤ |y| := by
    have h3 : |Real.tanh (Real.pi * y)| ≤ 1 := (Real.abs_tanh_lt_one _).le
    calc y * Real.tanh (Real.pi * y) ≤ |y * Real.tanh (Real.pi * y)| := le_abs_self _
      _ = |y| * |Real.tanh (Real.pi * y)| := abs_mul _ _
      _ ≤ |y| * 1 := by gcongr
      _ = |y| := mul_one _
  exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)

/-- Odd-character edge: `‖Γ(1+iy)‖² ≤ (|y|+1) ‖Γ(1/2+iy)‖²` for `y ≠ 0`. -/
theorem norm_Gamma_one_sq_le (y : ℝ) (hy : y ≠ 0) :
    ‖Gamma (1 + y * I)‖ ^ 2 ≤ (|y| + 1) * ‖Gamma (1/2 + y * I)‖ ^ 2 := by
  have hne : (y * I : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast hy) I_ne_zero
  have h1 : Gamma (1 + y * I) = (y * I) * Gamma (y * I) := by
    rw [add_comm, Complex.Gamma_add_one _ hne]
  have hn : ‖Gamma (1 + y * I)‖ ^ 2 = y ^ 2 * ‖Gamma (y * I)‖ ^ 2 := by
    rw [h1, norm_mul, mul_pow]; simp
  have h0 := norm_Gamma_iy_sq y hy
  have h2 := DigitSums.H1.GammaCritLine.norm_Gamma_half_sq y
  have hc : 0 < Real.cosh (Real.pi * y) := Real.cosh_pos _
  have hs : Real.sinh (Real.pi * y) ≠ 0 := by
    intro h0
    rcases mul_eq_zero.mp (Real.sinh_eq_zero.mp h0) with h | h
    · exact Real.pi_ne_zero h
    · exact hy h
  -- key: |y| cosh ≤ (|y|+1) |sinh|
  have key : |y| * Real.cosh (Real.pi * y) ≤ (|y| + 1) * |Real.sinh (Real.pi * y)| := by
    have hx : Real.pi * |y| = |Real.pi * y| := by rw [abs_mul, abs_of_pos Real.pi_pos]
    have e1 : Real.cosh (Real.pi * y) = Real.cosh (Real.pi * |y|) := by
      rw [hx, Real.cosh_abs]
    have e2 : |Real.sinh (Real.pi * y)| = Real.sinh (Real.pi * |y|) := by
      rw [hx]; rcases le_total 0 (Real.pi * y) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)]
      · rw [abs_of_nonpos h, abs_of_nonpos (Real.sinh_nonpos_iff.mpr h), Real.sinh_neg]
    rw [e1, e2]
    set x := Real.pi * |y| with hxdef
    have hx0 : 0 ≤ x := by positivity
    have hsx : x ≤ Real.sinh x := Real.self_le_sinh_iff.mpr hx0
    have hye : |y| ≤ x := by
      have := Real.pi_gt_three; nlinarith [abs_nonneg y]
    have hexp : Real.cosh x = Real.sinh x + Real.exp (-x) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    have hem : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [hexp]
    nlinarith [abs_nonneg y, mul_le_mul_of_nonneg_left hem (abs_nonneg y)]
  rw [hn]
  have hsq : ‖Gamma (y * I)‖ ^ 2 = Real.pi / (y * Real.sinh (Real.pi * y)) := by
    field_simp [hy, hs]; linarith
  rw [h2, hsq]
  have hsabs : 0 < |Real.sinh (Real.pi * y)| := abs_pos.mpr hs
  have hpos : 0 < y * Real.sinh (Real.pi * y) := by
    by_contra hneg; push_neg at hneg
    nlinarith [sq_nonneg ‖Gamma (y * I)‖, Real.pi_pos, mul_nonneg (sq_nonneg ‖Gamma (y * I)‖) (neg_nonneg.mpr hneg)]
  have yy : y * Real.sinh (Real.pi * y) = |y| * |Real.sinh (Real.pi * y)| := by
    rw [← abs_mul, abs_of_pos hpos]
  have e : y ^ 2 * (Real.pi / (y * Real.sinh (Real.pi * y))) = Real.pi * |y| / |Real.sinh (Real.pi * y)| := by
    rw [yy]
    have : |y| ≠ 0 := abs_ne_zero.mpr hy
    have : |Real.sinh (Real.pi * y)| ≠ 0 := hsabs.ne'
    rw [show y ^ 2 = |y| * |y| by rw [← sq, sq_abs]]
    field_simp
  rw [e, div_le_iff₀ hsabs]
  have := mul_le_mul_of_nonneg_left key Real.pi_pos.le
  have h3 : (|y| + 1) * (Real.pi / Real.cosh (Real.pi * y)) * |Real.sinh (Real.pi * y)|
      = Real.pi * ((|y| + 1) * |Real.sinh (Real.pi * y)|) / Real.cosh (Real.pi * y) := by ring
  rw [h3, le_div_iff₀ hc]
  nlinarith

end DigitSums.H1.GammaEdgeRatio
#print axioms DigitSums.H1.GammaEdgeRatio.norm_Gamma_one_sq_le
