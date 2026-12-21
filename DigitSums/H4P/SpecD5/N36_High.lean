import DigitSums.H4P.SpecD5.N36_Cov
import DigitSums.H4P.SpecD5.N36_Tail

/-!
# N3.6 part 6: the high-zero contribution

For zeros `ρ_j = 1/2 + iγ_j` with at most `M` ordinates per unit block and `H ≥ 1`,
`∫_{Y0}^{Y1} ‖Σ_{|γ_j|>H} y^{ρ_j}/ρ_j‖² dy ≤ Y1² e^{ℓ²/4} √π (M Cκ) (48 M / H)`, `ℓ = log(Y1/Y0)`.
With `H = H₀ = X/U₁`, `[Y0,Y1] = [X,4X]` (resp. shifted by `U₁`) this is `O(U₁ X M²)`.
-/

open MeasureTheory Complex Finset intervalIntegral

namespace N36

variable {ι : Type*} [Fintype ι]

theorem norm_sq_rho (g : ℝ) : ‖(1 / 2 : ℂ) + I * g‖ ^ 2 = 1 / 4 + g ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring

theorem high_int (γ : ι → ℝ) (M H Y0 Y1 : ℝ)
    (hZ : ∀ k : ℤ, ((Finset.univ.filter fun j => ⌊γ j⌋ = k).card : ℝ) ≤ M)
    (hH : 1 ≤ H) (h0 : 0 < Y0) (h01 : Y0 ≤ Y1) :
    ∫ y in Y0..Y1, ‖∑ j, (if H < |γ j| then 1 / ((1 / 2 : ℂ) + I * γ j) else 0) *
        cexp ((((1 / 2 : ℝ) : ℂ) + I * γ j) * (Real.log y : ℂ))‖ ^ 2 ≤
      Y1 ^ 2 * (Real.exp ((Real.log Y1 - Real.log Y0) ^ 2 / 4) *
        (Real.sqrt Real.pi * (M * Ckap) * (48 * M / H))) := by
  classical
  have hM : 0 ≤ M := le_trans (Nat.cast_nonneg _) (hZ 0)
  set c : ι → ℂ := fun j => if H < |γ j| then 1 / ((1 / 2 : ℂ) + I * γ j) else 0 with hc
  have hY1 : 0 < Y1 := lt_of_lt_of_le h0 h01
  have hB : ∀ u ∈ Set.Icc (Real.log Y0) (Real.log Y1), Real.exp ((2 * (1 / 2 : ℝ) + 1) * u) ≤ Y1 ^ 2 := by
    intro u hu
    have : (2 * (1 / 2 : ℝ) + 1) * u = 2 * u := by ring
    rw [this, show 2 * u = u + u by ring, Real.exp_add]
    have h1 : Real.exp u ≤ Y1 := by
      calc Real.exp u ≤ Real.exp (Real.log Y1) := Real.exp_le_exp.mpr hu.2
        _ = Y1 := Real.exp_log hY1
    nlinarith [Real.exp_pos u]
  have hcov := cov_bound γ c (1 / 2 : ℝ) (M * Ckap) Y0 Y1 (Y1 ^ 2) h0 h01 hB
    (fun j => sum_kernel_le γ M hZ j)
  have hsum : ∑ j, ‖c j‖ ^ 2 ≤ 48 * M / H := by
    have h1 : ∑ j, ‖c j‖ ^ 2 ≤ ∑ j ∈ Finset.univ.filter (fun j => H < |γ j|), 1 / γ j ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => H < |γ j|)]
      have h0' : ∑ j ∈ Finset.univ.filter (fun j => ¬ H < |γ j|), ‖c j‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have := (Finset.mem_filter.mp hj).2
        simp [hc, this]
      rw [h0', add_zero]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := (Finset.mem_filter.mp hj).2
      have hg : 0 < γ j ^ 2 := by
        have : 0 < |γ j| := lt_trans (by linarith) hj'
        have hne : γ j ≠ 0 := abs_pos.mp this
        positivity
      simp only [hc, hj', if_true]
      rw [norm_div, norm_one, div_pow, one_pow, norm_sq_rho]
      exact one_div_le_one_div_of_le hg (by linarith)
    exact h1.trans (tail_le γ M hZ H hH)
  refine hcov.trans ?_
  have hE := Real.exp_pos ((Real.log Y1 - Real.log Y0) ^ 2 / 4)
  have hCk := Ckap_nonneg
  have hMC : 0 ≤ M * Ckap := mul_nonneg hM hCk
  have hs : 0 ≤ Real.sqrt Real.pi := Real.sqrt_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ hE.le
  exact mul_le_mul_of_nonneg_left hsum (mul_nonneg hs hMC)

end N36
