import DigitSums.H4P.SpecD5.S3_RestII
import DigitSums.H4P.SpecD5.N36_Node
import DigitSums.H4P.SpecD5.N38_Arc

/-!
# Q13168: assembly of `Spec_thm_lms_all_scales` (conditional on `Step3RestIII` only)

From `DigitSums.Inputs.GRH` + `Lit_Dav00_Ch20_psi_GRH` + `Lit_Dav00_Ch16_17_19_explicit`:
`SelbergWindow` (N36) ⟹ `SelbergNode` (N38) ⟹ `ArcNode` ⟹ with `Step3RestII` (proved here) and
`Step3RestIII` ⟹ `Step3NodeG` ⟹ `Spec_thm_lms_all_scales`.
-/

open Finset

namespace H4P.SpecD5.LMS.S3

theorem dirichletGRH_of_GRH (h : DigitSums.Inputs.GRH) : Lit_Alp26_GRH := by
  intro N _ χ s h1 h2 hL
  have := h N χ s hL (by linarith) h2
  linarith

theorem arcNode_of_inputs (hGRH : DigitSums.Inputs.GRH) (h20 : N36.Lit_Dav00_Ch20_psi_GRH)
    (hLit : N36.Lit_Dav00_Ch16_17_19_explicit) : ArcNode := by
  obtain ⟨C1, hC1, hS⟩ := N36.node_of_window (N36.selberg_window_of_inputs hGRH h20 hLit)
  exact arcNode_of_selberg hC1.le hS

theorem lms_all_scales_of_inputs_condIII (hGRH : DigitSums.Inputs.GRH)
    (h20 : N36.Lit_Dav00_Ch20_psi_GRH) (hLit : N36.Lit_Dav00_Ch16_17_19_explicit)
    (hIII : Step3RestIII) : Spec_thm_lms_all_scales :=
  lms_all_scales_of_step3G
    (step3G_of_rest (arcNode_of_inputs hGRH h20 hLit) (rest_of_II_III step3RestII hIII))

end H4P.SpecD5.LMS.S3

#print axioms H4P.SpecD5.LMS.S3.lms_all_scales_of_inputs_condIII
