import DigitSums.H4P.SpecD5.N36_Core
import DigitSums.H4P.SpecD5.N36_Win

/-!
# N3.6 part 10: interior windows

If `D(y) + Σ_j ((y+U)^{ρ_j} - y^{ρ_j})/ρ_j = O(R)` at the points `y` at distance `≥ 1/4` from `ℤ`
(the differenced explicit formula) and the window sum `W_m` equals `D(y)` for `y ∈ [m+1/4,m+3/4]`,
then `Σ_{interior m} |W_m|² ≤ 4 C₀ M² U X + 12 R² X`.
-/

open MeasureTheory Complex Finset intervalIntegral

namespace N36

variable {ι : Type*} [Fintype ι]

set_option maxHeartbeats 1600000 in
theorem interior_bound (γ : ι → ℝ) (M R X : ℝ) (U : ℕ) (W : ℕ → ℂ) (D : ℝ → ℂ)
    (hZ : ∀ k : ℤ, ((Finset.univ.filter fun j => ⌊γ j⌋ = k).card : ℝ) ≤ M)
    (hX : 0 < X) (hU1 : 1 ≤ U) (hUX : (U : ℝ) ≤ X) (hR : 0 ≤ R)
    (hD : ∀ y : ℝ, X ≤ y → y ≤ 4 * X → (∀ n : ℤ, 1 / 4 ≤ |y - n|) → (∀ n : ℤ, 1 / 4 ≤ |y + U - n|) →
      ‖D y + ∑ j, (cexp ((((1 / 2 : ℝ) : ℂ) + I * γ j) * (Real.log (y + U) : ℂ)) -
        cexp ((((1 / 2 : ℝ) : ℂ) + I * γ j) * (Real.log y : ℂ))) /
          (((1 / 2 : ℝ) : ℂ) + I * γ j)‖ ≤ R)
    (hWD : ∀ m : ℕ, ⌈X⌉₊ ≤ m → m + U + 1 ≤ ⌊4 * X⌋₊ →
      ∀ y ∈ Set.Icc ((m : ℝ) + 1 / 4) ((m : ℝ) + 3 / 4), W m = D y) :
    ∑ m ∈ Finset.Ico ⌈X⌉₊ (⌊4 * X⌋₊ - U), ‖W m‖ ^ 2 ≤
      4 * C0 * M ^ 2 * U * X + 12 * R ^ 2 * X := by
  classical
  set Zt : ℝ → ℂ := fun y => ∑ j, (cexp ((((1 / 2 : ℝ) : ℂ) + I * γ j) * (Real.log (y + U) : ℂ)) -
        cexp ((((1 / 2 : ℝ) : ℂ) + I * γ j) * (Real.log y : ℂ))) /
          (((1 / 2 : ℝ) : ℂ) + I * γ j) with hZt
  have hU0 : (0 : ℝ) < U := by exact_mod_cast hU1
  have hU1' : (1 : ℝ) ≤ U := by exact_mod_cast hU1
  have hcore := core_int γ M X U hZ hX hU1' hUX
  have hRHS : 0 ≤ 4 * C0 * M ^ 2 * U * X + 12 * R ^ 2 * X := by
    have := C0_nonneg; positivity
  set a := ⌈X⌉₊ with ha
  set b := ⌊4 * X⌋₊ - U with hb
  by_cases hab : a ≤ b
  · set g : ℝ → ℝ := fun y => 2 * ‖Zt y‖ ^ 2 + 2 * R ^ 2 with hg
    have hg0 : ∀ y, 0 ≤ g y := fun y => by positivity
    have haX : X ≤ (a : ℝ) := Nat.le_ceil X
    have hb4 : (b : ℝ) ≤ 4 * X := by
      have h1 : (b : ℝ) ≤ ⌊4 * X⌋₊ := by exact_mod_cast Nat.sub_le _ _
      exact h1.trans (Nat.floor_le (by linarith))
    have hgi_big : IntervalIntegrable g volume X (4 * X) :=
      (cont_sq_diff γ X U hX hU0.le Finset.univ).const_mul 2 |>.add intervalIntegrable_const
    have hgi : IntervalIntegrable g volume (a : ℝ) (b : ℝ) := by
      refine hgi_big.mono_set ?_
      have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
      rw [Set.uIcc_of_le habR, Set.uIcc_of_le (by linarith)]
      intro y hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hsum := sum_windows_le_integral (fun m => ‖W m‖ ^ 2) g a b hab hg0 hgi (by
      intro m hm y hy
      have hm' := Finset.mem_Ico.mp hm
      have hm2 : m + U + 1 ≤ ⌊4 * X⌋₊ := by omega
      have hWy := hWD m hm'.1 hm2 y hy
      show ‖W m‖ ^ 2 ≤ g y
      rw [hWy]
      have hmX : X ≤ (m : ℝ) := haX.trans (by exact_mod_cast hm'.1)
      have hm4 : ((m : ℝ) + U + 1) ≤ 4 * X := by
        have h1 : ((m + U + 1 : ℕ) : ℝ) ≤ ⌊4 * X⌋₊ := by exact_mod_cast hm2
        have h2 : (⌊4 * X⌋₊ : ℝ) ≤ 4 * X := Nat.floor_le (by linarith)
        push_cast at h1; linarith
      have hUn : (0 : ℝ) ≤ U := Nat.cast_nonneg U
      have hy1 : X ≤ y := by linarith [hy.1]
      have hy4 : y ≤ 4 * X := by linarith [hy.2, hm4, hUn]
      have hint1 : ∀ n : ℤ, 1 / 4 ≤ |y - n| := by
        intro n
        rcases le_or_gt n m with h | h
        · have : (n : ℝ) ≤ m := by exact_mod_cast h
          rw [abs_of_nonneg (by linarith [hy.1])]; linarith [hy.1]
        · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast (show (m : ℤ) + 1 ≤ n by omega)
          rw [abs_of_nonpos (by linarith [hy.2])]; linarith [hy.2]
      have hint2 : ∀ n : ℤ, 1 / 4 ≤ |y + U - n| := by
        intro n
        rcases le_or_gt n (m + U) with h | h
        · have : (n : ℝ) ≤ m + U := by exact_mod_cast h
          rw [abs_of_nonneg (by linarith [hy.1])]; linarith [hy.1]
        · have : (m : ℝ) + U + 1 ≤ n := by exact_mod_cast (show (m : ℤ) + U + 1 ≤ n by omega)
          rw [abs_of_nonpos (by linarith [hy.2])]; linarith [hy.2]
      have hDy := hD y hy1 hy4 hint1 hint2
      have htri : ‖D y‖ ≤ R + ‖Zt y‖ := by
        have := norm_sub_le (D y + Zt y) (Zt y)
        rw [add_sub_cancel_right] at this
        linarith
      have hsq : ‖D y‖ ^ 2 ≤ (R + ‖Zt y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      show ‖D y‖ ^ 2 ≤ 2 * ‖Zt y‖ ^ 2 + 2 * R ^ 2
      nlinarith [hsq, sq_nonneg (R - ‖Zt y‖)])
    refine hsum.trans ?_
    have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
    have hmono : ∫ y in (a : ℝ)..(b : ℝ), g y ≤ ∫ y in X..4 * X, g y :=
      intervalIntegral.integral_mono_interval haX habR hb4
        (Filter.Eventually.of_forall hg0) hgi_big
    have hint : ∫ y in X..4 * X, g y = 2 * (∫ y in X..4 * X, ‖Zt y‖ ^ 2) + 2 * R ^ 2 * (3 * X) := by
      have h1 : IntervalIntegrable (fun y => 2 * ‖Zt y‖ ^ 2) volume X (4 * X) :=
        (cont_sq_diff γ X U hX hU0.le Finset.univ).const_mul 2
      show ∫ y in X..4 * X, (2 * ‖Zt y‖ ^ 2 + 2 * R ^ 2) = _
      have e1 : ∫ y in X..4 * X, 2 * ‖Zt y‖ ^ 2 = 2 * ∫ y in X..4 * X, ‖Zt y‖ ^ 2 :=
        intervalIntegral.integral_const_mul _ _
      have e2 : ∫ y in X..4 * X, (2 * R ^ 2) = (4 * X - X) * (2 * R ^ 2) := by
        rw [intervalIntegral.integral_const]; simp
      have h2 : IntervalIntegrable (fun _ : ℝ => 2 * R ^ 2) volume X (4 * X) := intervalIntegrable_const
      have h3 := intervalIntegral.integral_add h1 h2
      rw [h3, e1, e2]; ring
    have hcore' : ∫ y in X..4 * X, ‖Zt y‖ ^ 2 ≤ C0 * M ^ 2 * U * X := hcore
    linarith [hmono, hint, hcore']
  · have : Finset.Ico a b = ∅ := Finset.Ico_eq_empty (by omega)
    rw [this, Finset.sum_empty]; exact hRHS

end N36
