import Mathlib
import DigitSums.H1A.Spec
import DigitSums.H1A.InternalSpecs
import DigitSums.H1A.Mass
import DigitSums.H1A.Box
import DigitSums.H1A.Descent
/-!
# H1 Closure: `independentPrefixes` and `thm_main` reduced to `(prop_sampler, prop_gap)`

This file combines:
- `D40cMass.lem_mass_proved : DigitSums.H1A.InternalSpecs.lem_mass` (unconditional proof of `lem:mass`,
  `lem:mass-min-l1`, and `lem:mass-props`),
- `D40dBox.lem_restriction_proved : DigitSums.H1A.InternalSpecs.lem_restriction` (unconditional proof of
  `lem:restriction`),
- `D40dBox.prop_box_proved : DigitSums.H1A.InternalSpecs.prop_box` (unconditional proof of `prop:box`),
- `H1Descent.independentPrefixes_of_estimates` and `H1Descent.thm_main_of_estimates`
  (from Q1777, which already discharge `DigitSums.H1A.InternalSpecs.lem_walsh` unconditionally via
  `D40cWalsh.lem_walsh_effective`),

to reduce both `D40Bridge.independentPrefixes` and `DigitSums.H1A.Spec.thm_main` to the two
remaining open analytic/combinatorial estimates:
- `DigitSums.H1A.InternalSpecs.prop_sampler` (the block-sampler proposition), and
- `DigitSums.H1A.InternalSpecs.prop_gap` (the spectral gap proposition).
-/

namespace H1Closure

/-- `D40Bridge.independentPrefixes` reduced to `DigitSums.H1A.InternalSpecs.prop_sampler` and
`DigitSums.H1A.InternalSpecs.prop_gap`, discharging `DigitSums.H1A.InternalSpecs.prop_box` (via `D40dBox.prop_box_proved`),
`DigitSums.H1A.InternalSpecs.lem_mass` (via `D40cMass.lem_mass_proved`), and `DigitSums.H1A.InternalSpecs.lem_walsh`
(inside `H1Descent.independentPrefixes_of_estimates`). -/
theorem independentPrefixes_of_sampler_gap
    (hsamp : DigitSums.H1A.InternalSpecs.prop_sampler)
    (hgap : DigitSums.H1A.InternalSpecs.prop_gap) :
    D40Bridge.independentPrefixes :=
  H1Descent.independentPrefixes_of_estimates
    D40dBox.prop_box_proved
    hsamp
    hgap
    D40cMass.lem_mass_proved

/-- `DigitSums.H1A.Spec.thm_main` reduced to `DigitSums.H1A.InternalSpecs.prop_sampler` and `DigitSums.H1A.InternalSpecs.prop_gap`. -/
theorem thm_main_of_sampler_gap
    (hsamp : DigitSums.H1A.InternalSpecs.prop_sampler)
    (hgap : DigitSums.H1A.InternalSpecs.prop_gap) :
    DigitSums.H1A.Spec.thm_main :=
  H1Descent.thm_main_of_estimates
    D40dBox.prop_box_proved
    hsamp
    hgap
    D40cMass.lem_mass_proved

end H1Closure
