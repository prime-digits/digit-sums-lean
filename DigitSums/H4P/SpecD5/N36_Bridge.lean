import DigitSums.H4P.SpecD5.N36_Interior
import DigitSums.H4P.SpecD5.N36_WinId

/-!
# N3.6 part 12: interior windows for a primitive character, from the named inputs

`interior_primitive`: assuming `Inputs.GRH` and `Lit_Dav00_Ch16_17_19_explicit`, for primitive `ψ`
and the interior windows `m ∈ [⌈X⌉, ⌊4X⌋ - U)`:
`Σ_m ‖W_{U}[z_ψ](m)‖² ≤ C₂ U X log⁴(2X)`.
-/

open ArithmeticFunction Complex

namespace N36

theorem cpow_ofReal_eq (y : ℝ) (hy : 0 < y) (ρ : ℂ) :
    ((y : ℝ) : ℂ) ^ ρ = cexp (ρ * (Real.log y : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'), Complex.ofReal_log hy.le, mul_comm]

theorem rho_eq (ρ : ℂ) (h : ρ.re = 1 / 2) : ρ = ((1 / 2 : ℝ) : ℂ) + I * (ρ.im : ℂ) := by
  apply Complex.ext <;> simp [h]

theorem zeta_sum_eq {ι : Type*} [Fintype ι] (ρ : ι → ℂ) (hre : ∀ j, (ρ j).re = 1 / 2) (y U : ℝ)
    (hy : 0 < y) (hU : 0 ≤ U) :
    ∑ j, ((((y + U : ℝ)) : ℂ) ^ (ρ j) - ((y : ℝ) : ℂ) ^ (ρ j)) / ρ j =
      ∑ j, (cexp ((((1 / 2 : ℝ) : ℂ) + I * ((ρ j).im : ℝ)) * (Real.log (y + U) : ℂ)) -
        cexp ((((1 / 2 : ℝ) : ℂ) + I * ((ρ j).im : ℝ)) * (Real.log y : ℂ))) /
          (((1 / 2 : ℝ) : ℂ) + I * ((ρ j).im : ℝ)) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cpow_ofReal_eq _ (by linarith) _, cpow_ofReal_eq _ hy _]
  have := rho_eq (ρ j) (hre j)
  rw [← this]

set_option maxHeartbeats 1600000 in
theorem interior_primitive (hGRH : DigitSums.Inputs.GRH) (hLit : Lit_Dav00_Ch16_17_19_explicit) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (X : ℝ), 2 ≤ X → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ X →
      ∀ (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive → ∀ (U : ℕ), 1 ≤ U → (U : ℝ) ≤ X →
        ∑ m ∈ Finset.Ico ⌈X⌉₊ (⌊4 * X⌋₊ - U), ‖Wwin ψ X U (m : ℤ)‖ ^ 2 ≤
          C₂ * U * X * Real.log (2 * X) ^ 4 := by
  obtain ⟨C, hC, hlit⟩ := hLit
  refine ⟨4 * C0 * C ^ 2 + 12 * C ^ 2 + 1, by have := C0_nonneg; positivity, ?_⟩
  intro X hX q _ hq ψ hψ U hU1 hUX
  obtain ⟨ι, _, ρ, hρ, hcount, hexp⟩ := hlit X hX q hq ψ hψ U hU1 hUX
  have hre : ∀ j, (ρ j).re = 1 / 2 := fun j =>
    hGRH q ψ (ρ j) (hρ j).1 (hρ j).2.1 (hρ j).2.2.1
  have hX0 : 0 < X := by linarith
  have hL1 : 1 ≤ Real.log (2 * X) := by
    have h4 : (4 : ℝ) ≤ 2 * X := by linarith
    have : Real.log 4 ≤ Real.log (2 * X) := Real.log_le_log (by norm_num) h4
    have h3 : (1 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_two_gt_d9
      push_cast; linarith
    linarith
  set L := Real.log (2 * X) with hL
  have hint := interior_bound (fun j => (ρ j).im) (C * L) (C * L) X U
    (fun m => Wwin ψ X U (m : ℤ))
    (fun y => psiC ψ (y + U) - psiC ψ y - (deltaPsi ψ : ℂ) * U)
    hcount hX0 hU1 hUX (by positivity)
    (by
      intro y hy1 hy4 h1 h2
      have := hexp y hy1 hy4 h1 h2
      have hy0 : 0 < y := by linarith
      rw [zeta_sum_eq ρ hre y U hy0 (Nat.cast_nonneg U)] at this
      exact this)
    (by
      intro m hm hmU y hy
      exact window_identity ψ X hX0 U m hm hmU y hy)
  refine hint.trans ?_
  have hC0 := C0_nonneg
  have hU1' : (1 : ℝ) ≤ U := by exact_mod_cast hU1
  have hL2 : L ^ 2 ≤ L ^ 4 := by
    have h1 : 1 ≤ L ^ 2 := by nlinarith
    calc L ^ 2 = L ^ 2 * 1 := by ring
      _ ≤ L ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = L ^ 4 := by ring
  have hXU : X ≤ U * X := by nlinarith
  have e1 : 4 * C0 * (C * L) ^ 2 * U * X + 12 * (C * L) ^ 2 * X =
      (4 * C0 * C ^ 2 * (U * X) + 12 * C ^ 2 * X) * L ^ 2 := by ring
  rw [e1]
  have hq : 0 ≤ C ^ 2 := sq_nonneg C
  have h1 : 4 * C0 * C ^ 2 * (U * X) + 12 * C ^ 2 * X ≤ (4 * C0 * C ^ 2 + 12 * C ^ 2 + 1) * U * X := by
    nlinarith [mul_nonneg hq hX0.le, mul_nonneg hq (sub_nonneg.mpr hXU)]
  calc (4 * C0 * C ^ 2 * (U * X) + 12 * C ^ 2 * X) * L ^ 2
      ≤ ((4 * C0 * C ^ 2 + 12 * C ^ 2 + 1) * U * X) * L ^ 4 :=
        mul_le_mul h1 hL2 (by positivity) (by positivity)
    _ = _ := by ring

end N36
