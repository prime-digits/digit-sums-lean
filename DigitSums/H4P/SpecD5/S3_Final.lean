import DigitSums.H4P.SpecD5.S3_FinalCond
import DigitSums.H4P.SpecD5.S3_Arc3c

/-!
# Q13168: `Spec_thm_lms_all_scales` from `Inputs.GRH` and two Davenport statements

Hypotheses (and nothing else): `DigitSums.Inputs.GRH`, `N36.Lit_Dav00_Ch20_psi_GRH`,
`N36.Lit_Dav00_Ch16_17_19_explicit`.  All of Paper 4's Step 3 (eq:arc-i, eq:arc-ii, eq:arc-iii,
`SamplingNode`, `ArcNode`, `SelbergNode`) is proved in this tree.
-/

namespace H4P.SpecD5.LMS.S3

theorem lms_all_scales_of_inputs (hGRH : DigitSums.Inputs.GRH)
    (h20 : N36.Lit_Dav00_Ch20_psi_GRH) (hLit : N36.Lit_Dav00_Ch16_17_19_explicit) :
    Spec_thm_lms_all_scales :=
  lms_all_scales_of_inputs_condIII hGRH h20 hLit step3RestIII

end H4P.SpecD5.LMS.S3

#print axioms H4P.SpecD5.LMS.S3.lms_all_scales_of_inputs
