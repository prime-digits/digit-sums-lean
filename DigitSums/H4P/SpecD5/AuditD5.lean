import DigitSums.H4P.SpecD5.Window
import DigitSums.H4P.SpecD5.Joint
import DigitSums.H4P.SpecD5.AppM
import DigitSums.H4P.SpecD5.WindowNodes
import DigitSums.H4P.SpecD5.WindowSup
import DigitSums.H4P.SpecD5.ShortTypeIRed

/-! Audit of the D5 freeze: the 12 spec definitions exist with type `Prop`, and the proved App. L
nodes use only the standard axioms. -/

open H4P.SpecD5

example : Prop := Spec_thm_window_autocorr
example : Prop := Spec_thm_short_typeI
example : Prop := Spec_cor_typeI_bilinear
example : Prop := Spec_thm_lms_all_scales
example : Prop := Spec_prop_certified
example : Prop := Spec_thm_joint
example : Prop := Spec_thm_joint_headline
example : Prop := Spec_lem_sublattice_l1
example : Prop := Spec_thm_k3_dual_axis
example : Prop := Spec_thm_quad_type2
example : Prop := Spec_cor_quad_type2_short
example : Prop := Spec_thm_carry_contraction
example : Prop := Lit_Alp26_GRH
example : Prop := Lit_MRT19_Prop3_4

#print axioms H4P.SpecD5.WindowNodes.appJ_lin
#print axioms H4P.SpecD5.WindowNodes.appJ_top
#print axioms H4P.SpecD5.WindowSup.appJ_sup
#print axioms H4P.SpecD5.WindowSup.Gfun_eq_prod
#print axioms H4P.SpecD5.WindowNodes.appJ_mult_a
#print axioms H4P.SpecD5.WindowSup.appJ_sup_full
#print axioms H4P.SpecD5.ShortTypeIRed.short_typeI_of_window_autocorr
#print axioms H4P.SpecD5.ShortTypeIRed.block_bound
