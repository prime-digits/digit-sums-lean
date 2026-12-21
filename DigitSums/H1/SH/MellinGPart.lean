import DigitSums.H1.SH.MellinGBound1

/-!
# Real and imaginary parts of a smooth complex function (Q13191, R2, step 6)
-/
open MeasureTheory Complex Set Filter Topology
open scoped ContDiff

noncomputable section
namespace DigitSums.H1.SH.MellinG

lemma iteratedDeriv_clm {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (ℓ : ℂ →L[ℝ] ℝ) (i : ℕ) :
    iteratedDeriv i (fun y => ℓ (f y)) = fun y => ℓ (iteratedDeriv i f y) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ, ih]
    have hd : ContDiff ℝ ∞ (iteratedDeriv i f) := by
      rw [iteratedDeriv_eq_iterate]; exact hf.iterate_deriv i
    funext y
    have h1 : HasDerivAt (iteratedDeriv i f) (deriv (iteratedDeriv i f) y) y :=
      (hd.differentiable (by simp) y).hasDerivAt
    have := ℓ.hasFDerivAt.comp_hasDerivAt y h1
    have h2 : deriv (fun y => ℓ (iteratedDeriv i f y)) y = ℓ (deriv (iteratedDeriv i f) y) :=
      this.deriv
    rw [h2, iteratedDeriv_succ]

lemma contDiff_clm {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (ℓ : ℂ →L[ℝ] ℝ) :
    ContDiff ℝ ∞ (fun y => ℓ (f y)) := ℓ.contDiff.comp hf

lemma deriv_clm {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (ℓ : ℂ →L[ℝ] ℝ) (y : ℝ) :
    deriv (fun y => ℓ (f y)) y = ℓ (deriv f y) := by
  have := congrFun (iteratedDeriv_clm hf ℓ 1) y
  simpa [iteratedDeriv_one] using this

end DigitSums.H1.SH.MellinG
