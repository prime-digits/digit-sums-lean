import DigitSums.H1A.Spec
import DigitSums.H1A.InternalSpecs
import DigitSums.H1A.PrefixBridge
import DigitSums.H1A.ShellBridge
import DigitSums.H1A.Mass
import DigitSums.H1A.Descent
import DigitSums.H1A.Box
import DigitSums.H1A.Closure
import DigitSums.H1A.GapVacuity
import DigitSums.H1A.Sampler
import DigitSums.H1A.GapLowWeight
import DigitSums.H1A.DescentLW
/-!
# H1A assembly (Q9117): Paper 1 v2 `thm:main` from the open analytic nodes

`DigitSums.H1A.Spec` is imported unchanged (md5 736affc0b5936e86cc52fae7a7fad6e7).

Proved here (no `sorry`, no project axiom):
* `thm_main_of_sampler_gap` : `prop_sampler → prop_gap → thm_main`.
  `lem:mass`, `lem:restriction`, `prop:box`, `lem:walsh` and the whole descent of
  Section 2 are discharged inside the imported files.
* `thm_main_of_oddShellFull` : the single shell obligation suffices (Q1089 bridge).
* `thm_main_of_independentPrefixes` : the prefix obligation suffices (Q1067 bridge).

Headline: `thm_main_of_bilinear_gapLW` (faithful nodes). Still open (hypotheses): the `W = Λ`, large-`n` branch of `InternalSpecs.prop_sampler`
(`D40dSampler.BilinearEquidist`; the `W = 1` branch and small `n` are proved in Sampler.lean)
and the gap node, in its faithful form `H1AGapLW.prop_gap_lowWeight_eff` (implied by `prop_gap`).
`prop_gap` is anchored to the pre-v2 Appendix C; Paper 1 v2 replaces it by the physical
one-letter estimate of Section 4 (ll. 778 ff.). `thm:signed` and `cor:base` are not reached.
-/

namespace DigitSums.H1A.Main

open DigitSums.H1A

theorem thm_main_of_sampler_gap
    (hsamp : InternalSpecs.prop_sampler) (hgap : InternalSpecs.prop_gap) :
    Spec.thm_main :=
  H1Closure.thm_main_of_sampler_gap hsamp hgap

theorem thm_main_of_oddShellFull (h : D40ShellBridge.oddShellFull) : Spec.thm_main :=
  D40ShellBridge.thm_main_from_oddShellFull h

theorem thm_main_of_independentPrefixes (h : D40Bridge.independentPrefixes) : Spec.thm_main :=
  D40Bridge.thm_main_part_prefix h

theorem prop_box_holds : InternalSpecs.prop_box := D40dBox.prop_box_proved

theorem lem_restriction_holds : InternalSpecs.lem_restriction := D40dBox.lem_restriction_proved

theorem lem_mass_holds : InternalSpecs.lem_mass := D40cMass.lem_mass_proved

/-- `prop:sampler` reduced to its `W = Λ`, large-`n` branch (`BilinearEquidist`);
the `W = 1` branch and all small `n` are proved (`D40dSampler.prop_sampler_const_one`). -/
theorem prop_sampler_of_bilinear (h : D40dSampler.BilinearEquidist) : InternalSpecs.prop_sampler :=
  D40dSampler.prop_sampler_of_bilinear h

/-- `thm:main` from the two remaining analytic nodes: the `W = Λ` sampler branch and `prop_gap`. -/
theorem thm_main_of_bilinear_gap (hbil : D40dSampler.BilinearEquidist)
    (hgap : InternalSpecs.prop_gap) : Spec.thm_main :=
  H1Closure.thm_main_of_sampler_gap (D40dSampler.prop_sampler_of_bilinear hbil) hgap

/-- **Headline (faithful form).** `thm:main` from the two remaining analytic nodes in their
Paper 1 v2 form: the `W = Λ` sampler branch and the effective low-weight gap node. -/
theorem thm_main_of_bilinear_gapLW (hbil : D40dSampler.BilinearEquidist)
    (hgap : H1AGapLW.prop_gap_lowWeight_eff) : Spec.thm_main :=
  H1DescentLW.thm_main_of_estimates_lw D40dBox.prop_box_proved
    (D40dSampler.prop_sampler_of_bilinear hbil) hgap D40cMass.lem_mass_proved

end DigitSums.H1A.Main

#print axioms DigitSums.H1A.Main.thm_main_of_sampler_gap
#print axioms DigitSums.H1A.Main.thm_main_of_oddShellFull
#print axioms DigitSums.H1A.Main.thm_main_of_independentPrefixes
#print axioms DigitSums.H1A.Main.prop_box_holds
#print axioms DigitSums.H1A.Main.lem_restriction_holds
#print axioms DigitSums.H1A.Main.lem_mass_holds
#print axioms H1AGapVacuity.inputs_vacuous
#print axioms D40dSampler.prop_sampler_const_one
#print axioms DigitSums.H1A.Main.prop_sampler_of_bilinear
#print axioms DigitSums.H1A.Main.thm_main_of_bilinear_gap
#print axioms DigitSums.H1A.Main.thm_main_of_bilinear_gapLW
