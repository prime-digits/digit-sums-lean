import DigitSums.H4P.SpecD5.N36_Low
import DigitSums.H4P.SpecD5.N36_High

/-!
# N3.6 part 8: the zero-sum mean square (core of `lem:selberg`)

For zeros `ρ_j = 1/2 + iγ_j` with at most `M` ordinates per unit block, `1 ≤ U ≤ X`:
`∫_X^{4X} ‖Σ_j ((y+U)^{ρ_j} - y^{ρ_j})/ρ_j‖² dy ≤ C₀ M² U X`, `C₀ = 6000 e^{(log 4)²/4} √π Cκ`.
(powers written as `exp(ρ log t)`, equal to `t^ρ` for real `t > 0`.)
-/

open MeasureTheory Complex Finset intervalIntegral

namespace N36

variable {ι : Type*} [Fintype ι]

theorem cont_sq_powsum (c : ι → ℂ) (γ : ι → ℝ) (X s : ℝ) (hX : 0 < X) (hs : 0 ≤ s) :
    IntervalIntegrable (fun y : ℝ => ‖∑ j, c j *
      cexp ((((1 / 2 : ℝ) : ℂ) + I * γ j) * (Real.log (y + s) : ℂ))‖ ^ 2) volume X (4 * X) := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le (by linarith)]
  have hlog : ContinuousOn (fun y : ℝ => Real.log (y + s)) (Set.Icc X (4 * X)) := by
    refine Real.continuousOn_log.comp (continuousOn_id.add continuousOn_const) ?_
    intro y hy
    change y + s ≠ 0
    linarith [hy.1]
  refine ContinuousOn.pow (ContinuousOn.norm (continuousOn_finsetSum _ fun j _ => ?_)) 2
  exact continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hlog)))

theorem cont_sq_diff (γ : ι → ℝ) (X U : ℝ) (hX : 0 < X) (hU : 0 ≤ U) (L : Finset ι) :
    IntervalIntegrable (fun y : ℝ => ‖∑ j ∈ L, (cexp ((((1 / 2 : ℝ) : ℂ) + I * γ j) * (Real.log (y + U) : ℂ)) -
        cexp ((((1 / 2 : ℝ) : ℂ) + I * γ j) * (Real.log y : ℂ))) /
          (((1 / 2 : ℝ) : ℂ) + I * γ j)‖ ^ 2) volume X (4 * X) := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le (by linarith)]
  have hlog : ContinuousOn Real.log (Set.Icc X (4 * X)) :=
    Real.continuousOn_log.mono (fun y hy => (lt_of_lt_of_le hX hy.1).ne')
  have hlog2 : ContinuousOn (fun y : ℝ => Real.log (y + U)) (Set.Icc X (4 * X)) := by
    refine Real.continuousOn_log.comp (continuousOn_id.add continuousOn_const) ?_
    intro y hy
    change y + U ≠ 0
    linarith [hy.1]
  refine ContinuousOn.pow (ContinuousOn.norm (continuousOn_finsetSum _ fun j _ => ?_)) 2
  refine ContinuousOn.div_const (ContinuousOn.sub ?_ ?_) _
  · exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn hlog2))
  · exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn hlog))

/-- `C₀ = 6000 e^{(log 4)²/4} √π Cκ`. -/
noncomputable def C0 : ℝ := 6000 * Real.exp (Real.log 4 ^ 2 / 4) * Real.sqrt Real.pi * Ckap

theorem C0_nonneg : 0 ≤ C0 := by
  unfold C0
  have := Ckap_nonneg
  positivity

set_option maxHeartbeats 1600000 in
theorem core_int (γ : ι → ℝ) (M X U : ℝ)
    (hZ : ∀ k : ℤ, ((Finset.univ.filter fun j => ⌊γ j⌋ = k).card : ℝ) ≤ M)
    (hX : 0 < X) (hU1 : 1 ≤ U) (hUX : U ≤ X) :
    ∫ y in X..4 * X, ‖∑ j, (cexp ((((1 / 2 : ℝ) : ℂ) + I * γ j) * (Real.log (y + U) : ℂ)) -
        cexp ((((1 / 2 : ℝ) : ℂ) + I * γ j) * (Real.log y : ℂ))) /
          (((1 / 2 : ℝ) : ℂ) + I * γ j)‖ ^ 2 ≤ C0 * M ^ 2 * U * X := by
  classical
  have hM : 0 ≤ M := le_trans (Nat.cast_nonneg _) (hZ 0)
  have hU0 : 0 < U := by linarith
  set H : ℝ := X / U with hH
  have hH1 : 1 ≤ H := by rw [hH, le_div_iff₀ hU0]; linarith
  have hHU : H * U = X := by rw [hH]; field_simp
  set ρ : ι → ℂ := fun j => ((1 / 2 : ℝ) : ℂ) + I * γ j with hρ
  set L : Finset ι := Finset.univ.filter (fun j => |γ j| ≤ H) with hL
  set c : ι → ℂ := fun j => if H < |γ j| then 1 / ((1 / 2 : ℂ) + I * γ j) else 0 with hc
  have hρ' : ∀ j, ρ j = (1 / 2 : ℂ) + I * γ j := by
    intro j; simp only [hρ]; push_cast; ring
  set Z : ℝ → ℂ := fun y => ∑ j, (cexp (ρ j * (Real.log (y + U) : ℂ)) -
      cexp (ρ j * (Real.log y : ℂ))) / ρ j with hZdef
  set ZL : ℝ → ℂ := fun y => ∑ j ∈ L, (cexp (ρ j * (Real.log (y + U) : ℂ)) -
      cexp (ρ j * (Real.log y : ℂ))) / ρ j with hZL
  set A : ℝ → ℝ → ℂ := fun s y => ∑ j, c j * cexp (ρ j * (Real.log (y + s) : ℂ)) with hA
  have hsplit : ∀ y, Z y = ZL y + A U y - A 0 y := by
    intro y
    simp only [hZdef, hZL, hA, add_zero]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => |γ j| ≤ H)]
    have hhigh : ∑ j ∈ Finset.univ.filter (fun j => ¬ |γ j| ≤ H),
        (cexp (ρ j * (Real.log (y + U) : ℂ)) - cexp (ρ j * (Real.log y : ℂ))) / ρ j =
        ∑ j, c j * cexp (ρ j * (Real.log (y + U) : ℂ)) - ∑ j, c j * cexp (ρ j * (Real.log y : ℂ)) := by
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hc, not_le]
      rw [← hρ' j]
      split_ifs <;> first | ring | simp
    rw [hhigh]; ring
  have hX4 : X ≤ 4 * X := by linarith
  -- three pieces
  have hI1 := low_int γ M X U L hZ hX hU0.le
  have hcard := card_low_le γ M hZ H (by linarith)
  have hI3 := high_int γ M H X (4 * X) hZ hH1 hX hX4
  have hI2' := high_int γ M H (X + U) (4 * X + U) hZ hH1 (by linarith) (by linarith)
  have hshift : ∫ y in X..4 * X, ‖A U y‖ ^ 2 = ∫ t in X + U..4 * X + U, ‖A 0 t‖ ^ 2 := by
    simp only [hA, add_zero]
    exact intervalIntegral.integral_comp_add_right (fun t => ‖∑ j, c j * cexp (ρ j * (Real.log t : ℂ))‖ ^ 2) U
  have hA0 : ∫ y in X..4 * X, ‖A 0 y‖ ^ 2 =
      ∫ y in X..4 * X, ‖∑ j, c j * cexp (ρ j * (Real.log y : ℂ))‖ ^ 2 := by
    simp only [hA, add_zero]
  have hint1 := cont_sq_diff γ X U hX hU0.le L
  have hint2 := cont_sq_powsum c γ X U hX hU0.le
  have hint3 := cont_sq_powsum c γ X 0 hX le_rfl
  have hintZ := cont_sq_diff γ X U hX hU0.le Finset.univ
  have hpt : ∀ y, ‖Z y‖ ^ 2 ≤ 3 * (‖ZL y‖ ^ 2 + ‖A U y‖ ^ 2 + ‖A 0 y‖ ^ 2) := by
    intro y
    rw [hsplit y]
    have h := norm_add_le (ZL y + A U y) (-(A 0 y))
    have h2 := norm_add_le (ZL y) (A U y)
    rw [← sub_eq_add_neg, norm_neg] at h
    nlinarith [norm_nonneg (ZL y), norm_nonneg (A U y), norm_nonneg (A 0 y), norm_nonneg (ZL y + A U y - A 0 y),
      sq_nonneg (‖ZL y‖ - ‖A U y‖), sq_nonneg (‖ZL y‖ - ‖A 0 y‖), sq_nonneg (‖A U y‖ - ‖A 0 y‖)]
  have hmono : ∫ y in X..4 * X, ‖Z y‖ ^ 2 ≤
      ∫ y in X..4 * X, 3 * (‖ZL y‖ ^ 2 + ‖A U y‖ ^ 2 + ‖A 0 y‖ ^ 2) :=
    intervalIntegral.integral_mono_on hX4 hintZ (((hint1.add hint2).add hint3).const_mul 3)
      (fun y _ => hpt y)
  have hsum : ∫ y in X..4 * X, 3 * (‖ZL y‖ ^ 2 + ‖A U y‖ ^ 2 + ‖A 0 y‖ ^ 2) =
      3 * ((∫ y in X..4 * X, ‖ZL y‖ ^ 2) + (∫ y in X..4 * X, ‖A U y‖ ^ 2) +
        ∫ y in X..4 * X, ‖A 0 y‖ ^ 2) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hint1.add hint2) hint3,
      intervalIntegral.integral_add hint1 hint2]
  set E : ℝ := Real.exp (Real.log 4 ^ 2 / 4) with hE
  have hEp : 0 < E := Real.exp_pos _
  set K1 : ℝ := E * Real.sqrt Real.pi * Ckap with hK1
  have hK1n : 0 ≤ K1 := by
    have := Ckap_nonneg; have := Real.sqrt_nonneg Real.pi; positivity
  have hXU : U ^ 2 ≤ U * X := by nlinarith
  -- low
  have b1 : ∫ y in X..4 * X, ‖ZL y‖ ^ 2 ≤ K1 * M ^ 2 * (6 * U * X) := by
    refine hI1.trans ?_
    have h1 : U ^ 2 * (E * (Real.sqrt Real.pi * (M * Ckap) * (L.card : ℝ))) ≤
        U ^ 2 * (E * (Real.sqrt Real.pi * (M * Ckap) * ((2 * H + 4) * M))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hEp.le) (by positivity)
      exact mul_le_mul_of_nonneg_left hcard (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hM Ckap_nonneg))
    refine h1.trans ?_
    have e1 : U ^ 2 * (E * (Real.sqrt Real.pi * (M * Ckap) * ((2 * H + 4) * M))) =
        K1 * M ^ 2 * (2 * X * U + 4 * U ^ 2) := by
      rw [hK1, hH]; field_simp; try ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  -- high at 0
  have b3 : ∫ y in X..4 * X, ‖A 0 y‖ ^ 2 ≤ K1 * M ^ 2 * (768 * U * X) := by
    rw [hA0]
    refine hI3.trans (le_of_eq ?_)
    have hl : Real.log (4 * X) - Real.log X = Real.log 4 := by
      rw [Real.log_mul (by norm_num) hX.ne']; ring
    rw [hl, hK1, hH]; field_simp; try ring
  -- high at U
  have b2 : ∫ y in X..4 * X, ‖A U y‖ ^ 2 ≤ K1 * M ^ 2 * (1200 * U * X) := by
    rw [hshift]
    have hI2 : ∫ t in X + U..4 * X + U, ‖A 0 t‖ ^ 2 ≤
        (4 * X + U) ^ 2 * (Real.exp ((Real.log (4 * X + U) - Real.log (X + U)) ^ 2 / 4) *
          (Real.sqrt Real.pi * (M * Ckap) * (48 * M / H))) := by
      simpa [hA, hc, hρ] using hI2'
    refine hI2.trans ?_
    have hℓ0 : 0 ≤ Real.log (4 * X + U) - Real.log (X + U) :=
      sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))
    have hℓ : Real.log (4 * X + U) - Real.log (X + U) ≤ Real.log 4 := by
      have : Real.log (4 * X + U) ≤ Real.log (4 * (X + U)) :=
        Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) (by linarith)] at this
      linarith
    have hE2 : Real.exp ((Real.log (4 * X + U) - Real.log (X + U)) ^ 2 / 4) ≤ E :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hC : 0 ≤ Real.sqrt Real.pi * (M * Ckap) * (48 * M / H) := by
      have := Ckap_nonneg; have := Real.sqrt_nonneg Real.pi; positivity
    have h25 : (4 * X + U) ^ 2 ≤ 25 * X ^ 2 := by nlinarith
    calc (4 * X + U) ^ 2 * (Real.exp ((Real.log (4 * X + U) - Real.log (X + U)) ^ 2 / 4) *
          (Real.sqrt Real.pi * (M * Ckap) * (48 * M / H)))
        ≤ (25 * X ^ 2) * (E * (Real.sqrt Real.pi * (M * Ckap) * (48 * M / H))) :=
          mul_le_mul h25 (mul_le_mul_of_nonneg_right hE2 hC) (by positivity) (by positivity)
      _ = K1 * M ^ 2 * (1200 * U * X) := by rw [hK1, hH]; field_simp; try ring
  have hC0 : C0 = 6000 * K1 := by rw [C0, hK1]; ring
  have hq : 0 ≤ K1 * M ^ 2 * (U * X) := by positivity
  have e : K1 * M ^ 2 * (6 * U * X) + K1 * M ^ 2 * (1200 * U * X) + K1 * M ^ 2 * (768 * U * X)
      = 1974 * (K1 * M ^ 2 * (U * X)) := by ring
  have hq0 : C0 * M ^ 2 * U * X = 6000 * (K1 * M ^ 2 * (U * X)) := by rw [hC0]; ring
  have h3 := hmono
  rw [hsum] at h3
  rw [hq0]
  linarith [b1, b2, b3]

end N36
