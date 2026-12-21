import DigitSums.H4P.SpecD5.S3_ArcI
import DigitSums.H4P.SpecD5.S3_Trunc
import DigitSums.H4P.SpecD5.S3_SamplingBridge

/-!
# Q13143: reduction of `Step3Node` to the two remaining estimates eq:arc-ii, eq:arc-iii for the
explicit model `Mvec`, and the GRH-conditional repair of the statement of `Step3Node`.

* REPAIR (statement). `Step3Node` of Q13046 is stated without the GRH hypothesis, but eq:arc-i
  (via `ArcNode`) holds only under `Lit_Alp26_GRH`.  `Step3NodeG := Lit_Alp26_GRH → Step3Node`
  is the correct node; `trunc_of_step3G`, `lms_all_scales_of_step3G` re-derive the old results
  from it (the final theorem has `Lit_Alp26_GRH` as a hypothesis anyway).
* `Step3Rest`: eq:arc-ii, eq:arc-iii for `M h := Mvec X U (θ + h/Q)`.
* `step3G_of_rest`: `ArcNode → Step3Rest → Step3NodeG` (eq:arc-i is `arc_i`, proved).
-/

open Finset
open H4P.SpecHL H4P.SpecD5 H4P.SpecD5.LMS

namespace H4P.SpecD5.LMS.S3

/-- `Step3Node` with the GRH hypothesis (the correct form). -/
def Step3NodeG : Prop := Lit_Alp26_GRH → Step3Node

theorem trunc_of_step3G (hS : Step3NodeG) : TruncWindowNode := by
  intro b γ hb hcert hGRH
  exact trunc_of_step3 (hS hGRH) b γ hb hcert hGRH

theorem lms_all_scales_of_step3G (hS : Step3NodeG) : Spec_thm_lms_all_scales :=
  lms_all_scales_of_trunc (trunc_of_step3G hS)

/-- The remaining Step 3 estimates (eq:arc-ii, eq:arc-iii) for the explicit model `Mvec`. -/
def Step3Rest : Prop :=
  ∀ (b : ℕ) (γ p ω CH κ Cκ : ℝ), 2 ≤ b → 1 < p → p < 2 → 0 ≤ ω → ω < (2 - p) / 4 →
    (∀ k : ℕ, 1 ≤ k → ∀ y : ℝ, Fk b γ p k y ≤ CH * (b : ℝ) ^ (ω * k)) → 0 < κ → 0 < Cκ →
    (∀ (i₀ k : ℕ) (x : ℝ), ‖∏ i ∈ Finset.Ico i₀ (i₀ + k), phiB b (γ - (b : ℝ) ^ i * x)‖ ≤
        Cκ * (b : ℝ) ^ (-(κ * k))) →
    ∃ C4 C5 : ℝ, 0 < C4 ∧ 0 < C5 ∧
      ∀ (X : ℝ) (U L : ℕ) (θ : ℝ), 2 ≤ X → 16 * b ^ 2 ≤ U → (U : ℝ) ≤ X → U ≤ b ^ L →
        (b : ℝ) ^ L ≤ 2 * (b : ℝ) * U * X → 1 ≤ L →
          (∑ h ∈ range (b ^ L),
            ‖wv (lmsSet X) (coefA (θ + (h : ℝ) / (b : ℝ) ^ L)) U (⌊4 * X⌋₊ + 1 + U) -
                Mvec X U (θ + (h : ℝ) / (b : ℝ) ^ L)‖ ^ 2 ≤
              C4 * X * ((b : ℝ) ^ L) * U * Real.log (4 * X)) ∧
          (∑ h ∈ range (b ^ L), ‖chat b γ L ((h : ℝ) / (b : ℝ) ^ L)‖ *
              ‖Mvec X U (θ + (h : ℝ) / (b : ℝ) ^ L)‖ ≤
            C5 * X ^ (1 / 2 : ℝ) * ((b : ℝ) ^ L) ^ (1 - κ / 2) * Real.log (2 * X) ^ 3)

theorem step3G_of_rest (hA : ArcNode) (hR : Step3Rest) : Step3NodeG := by
  intro hG b γ p ω CH κ Cκ hb hp1 hp2 hω0 hω1 hH hκ hCκ hsup
  obtain ⟨C3, hC3, h3⟩ := arc_i hA hG
  obtain ⟨C4, C5, hC4, hC5, h45⟩ := hR b γ p ω CH κ Cκ hb hp1 hp2 hω0 hω1 hH hκ hCκ hsup
  refine ⟨C3, C4, C5, hC3, hC4, hC5, ?_⟩
  intro X U L θ hX hU hUX hUQ hQ hL
  refine ⟨fun h => Mvec X U (θ + (h : ℝ) / (b : ℝ) ^ L), ?_, ?_⟩
  · intro h _
    have hU16 : 16 ≤ U := by nlinarith [sq_nonneg b, hb]
    exact h3 X U _ hU16 hUX
  · exact h45 X U L θ hX hU hUX hUQ hQ hL

#print axioms H4P.SpecD5.LMS.S3.lms_all_scales_of_step3G
#print axioms H4P.SpecD5.LMS.S3.step3G_of_rest

end H4P.SpecD5.LMS.S3
