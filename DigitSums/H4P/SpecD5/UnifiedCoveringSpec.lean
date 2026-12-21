import DigitSums.H4P.SpecD5.DistinctDegSpec
import DigitSums.H4P.SpecD5.Joint

/-!
# H4P.SpecD5.UnifiedCoveringSpec — frozen statement of `thm:unified-covering` (v10.21 l.202–208), f₀ = Λ

Statement only. Reading: `LMS_{Λχ}(X^β)` is `lmsAt χ X (X^β) θ` for every centre `θ` (sup over `θ ∈ 𝕋`
read as `∀ θ ∈ ℝ`, the integrand being 1-periodic); `χ(n) = e(γ s_b(P(n)))` via `sb` (`toNat`).
NO GRH hypothesis (contrast `Spec_thm_lms_all_scales`, which assumes `Lit_Alp26_GRH` and `CertifiedPhase`
and is only for `P = X`, so it does not imply this statement).
-/
open Polynomial

namespace H4P.SpecD5.DD
open H4P.SpecHL

def Spec_thm_unified_covering_Lambda : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (P : ℤ[X]), 1 ≤ P.natDegree → 0 < P.leadingCoeff →
  ∀ γ : ℝ, (∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) →
  ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X → ∀ θ : ℝ,
    lmsAt (fun n => e (γ * (sb b (P.eval (n : ℤ)) : ℝ))) X (X ^ β) θ ≤ C * X ^ (1 - η)

end H4P.SpecD5.DD
