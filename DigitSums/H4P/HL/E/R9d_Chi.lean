import DigitSums.H4P.HL.E.R9d_Wire

/-!
# An admissible weight `χ` exists (Duet E seat r9d) — `chiExists`, PROVED

`χ = c · b` with `b` Mathlib's smooth bump on `ℝ` (`rIn = 1/2`, `rOut = 1`, centre `0`) and
`c = (∫_0^1 b'^2)^{-1/2}`; `∫_0^1 b'^2 ≥ 1` from `0 ≤ ∫_0^1 (b' + 1)^2` and `∫_0^1 b' = -1`.
-/

open Real intervalIntegral

namespace H4P.HL.E.R9

/-- The bump. -/
noncomputable def bumpR9d : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

theorem bumpR9d_even (t : ℝ) : bumpR9d (-t) = bumpR9d t := by
  simp only [ContDiffBump.apply, sub_zero, smul_neg]
  exact (someContDiffBumpBase ℝ).symmetric _ _

theorem bumpR9d_smooth (n : ℕ) : ContDiff ℝ n (bumpR9d : ℝ → ℝ) := bumpR9d.contDiff

theorem bumpR9d_diff (t : ℝ) : DifferentiableAt ℝ (bumpR9d : ℝ → ℝ) t :=
  ((bumpR9d_smooth 1).differentiable (by norm_num)) t

theorem bumpR9d_cont_deriv : Continuous (deriv (bumpR9d : ℝ → ℝ)) :=
  (bumpR9d_smooth 1).continuous_deriv (by norm_num)

theorem bumpR9d_zero : bumpR9d (0 : ℝ) = 1 :=
  bumpR9d.one_of_mem_closedBall (by simp [bumpR9d])

theorem bumpR9d_one : bumpR9d (1 : ℝ) = 0 :=
  bumpR9d.zero_of_le_dist (by simp [bumpR9d])

theorem bumpR9d_supp (t : ℝ) (ht : 1 < |t|) : bumpR9d t = 0 :=
  bumpR9d.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; simp only [bumpR9d]; linarith)

theorem bumpR9d_energy : 1 ≤ ∫ t in (0 : ℝ)..1, (deriv (bumpR9d : ℝ → ℝ) t) ^ 2 := by
  set g := deriv (bumpR9d : ℝ → ℝ)
  have hg : Continuous g := bumpR9d_cont_deriv
  have hI : ∫ t in (0 : ℝ)..1, g t = -1 := by
    rw [integral_deriv_eq_sub (fun t _ => bumpR9d_diff t) (hg.intervalIntegrable _ _),
      bumpR9d_one, bumpR9d_zero]
    norm_num
  have h0 : 0 ≤ ∫ t in (0 : ℝ)..1, (g t + 1) ^ 2 :=
    integral_nonneg (by norm_num) fun t _ => sq_nonneg _
  have hexp : ∫ t in (0 : ℝ)..1, (g t + 1) ^ 2 =
      (∫ t in (0 : ℝ)..1, g t ^ 2) + 2 * (∫ t in (0 : ℝ)..1, g t) + 1 := by
    have e : ∀ t, (g t + 1) ^ 2 = (g t ^ 2 + 2 * g t) + 1 := fun t => by ring
    simp_rw [e]
    have i1 : IntervalIntegrable (fun t => g t ^ 2 + 2 * g t) MeasureTheory.volume 0 1 :=
      (Continuous.add (hg.pow 2) (continuous_const.mul hg)).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t => g t ^ 2) MeasureTheory.volume 0 1 :=
      (hg.pow 2).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun t => 2 * g t) MeasureTheory.volume 0 1 :=
      (continuous_const.mul hg).intervalIntegrable _ _
    have i4 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume 0 1 :=
      continuous_const.intervalIntegrable _ _
    rw [integral_add i1 i4, integral_add i2 i3, integral_const_mul]
    simp
  linarith

/-- **`ChiExists`, PROVED.** -/
theorem chiExists : ChiExists := by
  set I := ∫ t in (0 : ℝ)..1, (deriv (bumpR9d : ℝ → ℝ) t) ^ 2 with hIdef
  have hI : 1 ≤ I := bumpR9d_energy
  set c : ℝ := (Real.sqrt I)⁻¹ with hc
  have hsI : 0 < Real.sqrt I := Real.sqrt_pos.mpr (by linarith)
  have hc0 : 0 < c := inv_pos.mpr hsI
  refine ⟨fun t => c * bumpR9d t, ⟨fun n => contDiff_const.mul (bumpR9d_smooth n),
    fun t ht => by simp [bumpR9d_supp t ht], fun t => by simp only [bumpR9d_even],
    by simp only [bumpR9d_zero, mul_one]; exact hc0, ?_⟩⟩
  have hd : ∀ t, deriv (fun t => c * bumpR9d t) t = c * deriv (bumpR9d : ℝ → ℝ) t :=
    fun t => deriv_const_mul c (bumpR9d_diff t)
  simp_rw [hd, mul_pow]
  rw [integral_const_mul, ← hIdef, hc, inv_pow, Real.sq_sqrt (by linarith)]
  exact inv_mul_cancel₀ (by linarith)

/-- **`R15ChildrenST`, CONDITIONAL only on `ModelResidual`.** -/
theorem r15ChildrenST_of_residual (hR : ModelResidual) : H4P.HL.E.H0d5.R15ChildrenST :=
  r15ChildrenST_of hR chiExists

end H4P.HL.E.R9
