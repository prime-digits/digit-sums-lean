import Mathlib
import DigitSums.H1A.GapInputs
/-!
# The three "published inputs" of `InputsD40dGap` are vacuous (Q9117 fidelity certificate)

`InputsD40dGap.AllInputs` quantifies over an *abstract* zero-counting function `N_zero` and an
abstract zero-free width `δ_zf`. This file proves that the three analytic predicates are met by
trivial choices (`N_zero ≡ 0`, `δ_zf` equal to the stated lower bound), so they say nothing about
zeros of Dirichlet `L`-functions. Consequently `AllInputs` is equivalent to the conclusion clause of
`SmoothedExplicitFormulaAssembly` alone, i.e. to `prop_gap` for `n ≥ 100` and `l ≤ n/200`:
`D40dGap.prop_gap_of_inputs` is a relabelling of the open node, not a reduction of it.
-/

namespace H1AGapVacuity

open InputsD40dGap

noncomputable section

/-- The zero function as a "zero count". -/
def N0 : ZeroCountFn := fun _ _ _ => 0

/-- The dyadic "zero-free width" equal to the stated lower bound with `c_zf = 1`. -/
def δ0 : ZeroFreeWidthFn := fun f U =>
  1 / (Real.log 2 +
    (Real.log ((f : ℝ) * (2 * U + 3)) * Real.log (Real.log ((f : ℝ) * (2 * U + 3)) + 2)) ^
      (3 / 4 : ℝ))

theorem huxley_N0 : HuxleyZeroDensity N0 := by
  intro ξ _
  refine ⟨1, one_pos, fun M σ T _ _ _ _ => ?_⟩
  simp only [N0, Finset.sum_const_zero, one_mul]
  exact Real.rpow_nonneg (by positivity) _

theorem montgomery_N0 : MontgomerySmallFamily N0 := by
  refine ⟨1, one_pos, fun Q σ U' hQ _ _ hU => ?_⟩
  simp only [N0, Finset.sum_const_zero, one_mul]
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h1 : (1 : ℝ) ≤ 2 * (Q : ℝ) * U' := by nlinarith
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (pow_nonneg (Real.log_nonneg h1) _)

theorem zeroFree_δ0 : DyadicZeroFreeRegion δ0 := by
  refine ⟨1, one_pos, fun m U _ => ?_⟩
  simp only [δ0]
  exact le_of_eq (by push_cast; rfl)

/-- All three analytic predicates of `AllInputs` hold for trivial data. -/
theorem inputs_vacuous :
    HuxleyZeroDensity N0 ∧ MontgomerySmallFamily N0 ∧ DyadicZeroFreeRegion δ0 :=
  ⟨huxley_N0, montgomery_N0, zeroFree_δ0⟩

/-- Hence `AllInputs` follows from the bare conclusion of the assembly clause for trivial data. -/
theorem allInputs_of_assembly (h : SmoothedExplicitFormulaAssembly N0 δ0) : AllInputs :=
  ⟨N0, δ0, huxley_N0, montgomery_N0, zeroFree_δ0, h⟩

end

end H1AGapVacuity
