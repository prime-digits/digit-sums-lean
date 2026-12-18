import Mathlib

/-!
# Admissible Sieve Weight Existence (`H4P.HL.E.R9f`)

Standalone kernel-verified proof of `ChiExists` (matching `H4P.HL.D.R8.ChiAdm` and
`H4P.HL.E.R9.ChiExists` verbatim). Uses Mathlib's `ContDiffBump (0 : ℝ)` with `rIn = 1/2`,
`rOut = 1`, scaled by `(∫_0^1 (deriv b)^2)^{-1/2}`.
-/

open Real intervalIntegral

namespace H4P.HL.E.R9f

/-- Admissible smooth even sieve weight (identical to `H4P.HL.D.R8.ChiAdm`). -/
def ChiAdm (χ : ℝ → ℝ) : Prop :=
  (∀ n : ℕ, ContDiff ℝ n χ) ∧
  (∀ t : ℝ, 1 < |t| → χ t = 0) ∧
  (∀ t : ℝ, χ (-t) = χ t) ∧
  0 < χ 0 ∧
  ∫ t in (0 : ℝ)..1, (deriv χ t) ^ 2 = 1

/-- Existence of an admissible sieve weight (identical to `H4P.HL.E.R9.ChiExists`). -/
def ChiExists : Prop := ∃ χ : ℝ → ℝ, ChiAdm χ

/-- Smooth bump on `ℝ` with `rIn = 1/2`, `rOut = 1`, centred at `0`. -/
noncomputable def bumpR9f : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

theorem bumpR9f_even (t : ℝ) : bumpR9f (-t) = bumpR9f t := by
  simp only [ContDiffBump.apply, sub_zero, smul_neg]
  exact (someContDiffBumpBase ℝ).symmetric _ _

theorem bumpR9f_smooth (n : ℕ) : ContDiff ℝ n (bumpR9f : ℝ → ℝ) := bumpR9f.contDiff

theorem bumpR9f_diff (t : ℝ) : DifferentiableAt ℝ (bumpR9f : ℝ → ℝ) t :=
  ((bumpR9f_smooth 1).differentiable (by norm_num)) t

theorem bumpR9f_cont_deriv : Continuous (deriv (bumpR9f : ℝ → ℝ)) :=
  (bumpR9f_smooth 1).continuous_deriv (by norm_num)

theorem bumpR9f_zero : bumpR9f (0 : ℝ) = 1 :=
  bumpR9f.one_of_mem_closedBall (by simp [bumpR9f])

theorem bumpR9f_one : bumpR9f (1 : ℝ) = 0 :=
  bumpR9f.zero_of_le_dist (by simp [bumpR9f])

theorem bumpR9f_supp (t : ℝ) (ht : 1 < |t|) : bumpR9f t = 0 :=
  bumpR9f.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; simp only [bumpR9f]; linarith)

theorem bumpR9f_energy : 1 ≤ ∫ t in (0 : ℝ)..1, (deriv (bumpR9f : ℝ → ℝ) t) ^ 2 := by
  set g := deriv (bumpR9f : ℝ → ℝ)
  have hg : Continuous g := bumpR9f_cont_deriv
  have hI : ∫ t in (0 : ℝ)..1, g t = -1 := by
    rw [integral_deriv_eq_sub (fun t _ => bumpR9f_diff t) (hg.intervalIntegrable _ _),
      bumpR9f_one, bumpR9f_zero]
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

/-- **`ChiExists`, PROVED (standalone kernel-verified).** -/
theorem chiExists_standalone : ChiExists := by
  set I := ∫ t in (0 : ℝ)..1, (deriv (bumpR9f : ℝ → ℝ) t) ^ 2 with hIdef
  have hI : 1 ≤ I := bumpR9f_energy
  set c : ℝ := (Real.sqrt I)⁻¹ with hc
  have hsI : 0 < Real.sqrt I := Real.sqrt_pos.mpr (by linarith)
  have hc0 : 0 < c := inv_pos.mpr hsI
  refine ⟨fun t => c * bumpR9f t, ⟨fun n => contDiff_const.mul (bumpR9f_smooth n),
    fun t ht => by simp [bumpR9f_supp t ht], fun t => by simp only [bumpR9f_even],
    by simp only [bumpR9f_zero, mul_one]; exact hc0, ?_⟩⟩
  have hd : ∀ t, deriv (fun t => c * bumpR9f t) t = c * deriv (bumpR9f : ℝ → ℝ) t :=
    fun t => deriv_const_mul c (bumpR9f_diff t)
  simp_rw [hd, mul_pow]
  rw [integral_const_mul, ← hIdef, hc, inv_pow, Real.sq_sqrt (by linarith)]
  exact inv_mul_cancel₀ (by linarith)

end H4P.HL.E.R9f
