import DigitSums.H1.SH.CoreLam
import DigitSums.H1.SH.CoreMuMain
import DigitSums.H1.SH.Outer
import DigitSums.H1.CoveringP3
import DigitSums.H1.SH.B6Bullet4
/-!
# Paper 1 v4.3 `prop:small-height`, and what it closes

`prop_small_height` : `Spec_prop_small_height` from the classical inputs (C1) large sieve,
(C2) Gallagher, (C4) Pólya–Vinogradov, (C6) derivative tests (`Inputs`, see `Defs.lean`).
Hence `thm:covering` (P3) and `cor:low-digits-p3`.
-/

namespace DigitSums.H1.SH

theorem prop_small_height (I : Inputs) : DigitSums.H1.Covering.Spec_prop_small_height :=
  small_height_of_core (coreBound_vonMangoldt I) (coreBound_moebius I)

theorem thm_covering_P3 (I : Inputs) : DigitSums.H1.Covering.Spec_thm_covering_P3 :=
  DigitSums.H1.Covering.thm_covering_P3_of_small_height (prop_small_height I)

theorem cor_low_digits_p3 (I : Inputs) : DigitSums.H1.Covering.Spec_cor_low_digits_p3 :=
  DigitSums.H1.Covering.cor_low_digits_p3_of_small_height (prop_small_height I)

/-- `thm:main-unified` (b6), fourth bullet: the single-frequency display and the low-order digit
blocks (`cor:low-digits-p3`). -/
theorem headline_b6_bullet4 (I : Inputs) :
    HeadlineB6Bullet4 ∧ DigitSums.H1.Covering.Spec_cor_low_digits_p3 :=
  ⟨headlineB6Bullet4_of_small_height (prop_small_height I), cor_low_digits_p3 I⟩

end DigitSums.H1.SH

#print axioms DigitSums.H1.SH.prop_small_height
#print axioms DigitSums.H1.SH.thm_covering_P3
#print axioms DigitSums.H1.SH.cor_low_digits_p3
#print axioms DigitSums.H1.SH.headline_b6_bullet4
