import DigitSums.H4.IntPQUniformBlockGlueAvg
import DigitSums.H4P.HL.UR.CubeBox.DualIns4_Fejer

/-!
# Fejér weights satisfy `PhaseAvg` (Q12983, step 1 of NEXT-ATTACK)

`PhaseAvg (fejerWeight J) (Ioo (-J) J) δ (1/(4 J² δ²))`, from `fejer_phase_le_of_dist`; and the
`r`-direction glued almost-orthogonality for the Fejér cube.
-/

open Finset Polynomial
open scoped Classical

namespace H4P.HL.UR.DC.DualIns4

open H4P.HL.UR

noncomputable section

theorem phaseAvg_fejer (J : ℕ) (hJ : 1 ≤ J) (δ : ℝ) (hδ : 0 < δ) :
    H4.IntPQU.GlueAvg.PhaseAvg (fun s => fejerWeight J s) (Ioo (-(J : ℤ)) J) δ
      (1 / (4 * (J : ℝ) ^ 2 * δ ^ 2)) where
  nonneg s _ := fejerWeight_nonneg J s
  mass := fejerWeight_sum_eq_one J hJ
  phase θ hθ := fejer_phase_le_of_dist J hJ θ δ hδ hθ

/-- Fejér cube: `σ`-average of `‖Σ c_i e(θ_i·σ)‖²` is the diagonal plus `1/(4J²δ²)` times the
off-diagonal, when the frequency vectors are `δ`-separated in some coordinate. -/
theorem fejer_cube_avg_norm_sq_le {I : Type*} {r : ℕ} (J : ℕ) (hJ : 1 ≤ J) (δ : ℝ) (hδ : 0 < δ)
    (T : Finset I) (c : I → ℂ) (θ : I → Fin r → ℝ)
    (hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∃ k, δ ≤ H4.dist1 (θ i k - θ j k)) :
    ∑ σ ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J), (∏ j : Fin r, fejerWeight J (σ j)) *
        ‖∑ i ∈ T, c i * H4.Spec.e (∑ j, θ i j * (σ j : ℝ))‖ ^ 2
      ≤ ∑ i ∈ T, ‖c i‖ ^ 2 + 1 / (4 * (J : ℝ) ^ 2 * δ ^ 2) *
          ∑ i ∈ T, ∑ j ∈ T, if i = j then 0 else ‖c i‖ * ‖c j‖ :=
  H4.IntPQU.GlueAvg.cube_avg_norm_sq_le T c θ (phaseAvg_fejer J hJ δ hδ) hsep


/-- **Step 2 (Cauchy–Schwarz in σ), abstract form**: for any `A : (Fin r → ℤ) → ℂ`,
`(Σ_σ W(σ) ‖A σ‖)² ≤ Σ_σ W(σ) ‖A σ‖²` with the product Fejér weight `W`.  `tmeanExt` (DualIns4_Ext)
is literally `Σ_σ W(σ) ‖A_σ‖` with `A_σ = Y⁻¹ Σ_y cubeProdZ (termA …) y σ`, so
`tmeanExt² ≤ Σ_σ W ‖A_σ‖²` is this lemma after `unfold tmeanExt` (not built here: the
`DualIns4_Ext` chain does not compile at this commit, see REPORT-v2). -/
theorem fejer_cube_cs {r : ℕ} (J : ℕ) (hJ : 1 ≤ J) (A : (Fin r → ℤ) → ℂ) :
    (∑ σ ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J),
        (∏ j : Fin r, fejerWeight J (σ j)) * ‖A σ‖) ^ 2 ≤
      ∑ σ ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J),
        (∏ j : Fin r, fejerWeight J (σ j)) * ‖A σ‖ ^ 2 := by
  refine H4.IntPQU.GlueAvg.cs_sigma _ _ (fun σ _ => Finset.prod_nonneg fun j _ =>
    fejerWeight_nonneg J (σ j)) ?_ (fun σ => ‖A σ‖)
  rw [← Finset.prod_univ_sum (fun _ : Fin r => Ioo (-(J : ℤ)) J) (fun _ s => fejerWeight J s)]
  exact Finset.prod_eq_one fun j _ => fejerWeight_sum_eq_one J hJ

end

end H4P.HL.UR.DC.DualIns4

#print axioms H4P.HL.UR.DC.DualIns4.fejer_cube_avg_norm_sq_le
#print axioms H4P.HL.UR.DC.DualIns4.fejer_cube_cs
