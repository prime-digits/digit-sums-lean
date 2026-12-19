import Mathlib
import DigitSums.H1A.SamplerCore
import DigitSums.H1A.Main

/-!
# `thm:main` from the paper-faithful sampler node

`thm_main_of_exists_gapLW`: the headline of `Main.lean` with `D40dSampler.BilinearEquidist`
(explicit constants, equivalent to `prop_sampler_at samplerW samplerK`) replaced by the strictly
weaker, paper-faithful `D40dSamplerCore.BilinearEquidistExists` (equivalent to `prop_sampler`).
-/

namespace D40dSamplerCore

open DigitSums.H1A

theorem thm_main_of_exists_gapLW (hΛ : BilinearEquidistExists)
    (hgap : H1AGapLW.prop_gap_lowWeight_eff) : Spec.thm_main :=
  H1DescentLW.thm_main_of_estimates_lw D40dBox.prop_box_proved
    (prop_sampler_of_exists hΛ) hgap D40cMass.lem_mass_proved

end D40dSamplerCore

#print axioms D40dSamplerCore.thm_main_of_exists_gapLW
