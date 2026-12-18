import Mathlib
import DigitSums.H1A.Spec
import DigitSums.H1A.InternalSpecs
import DigitSums.H1A.Sampler
import DigitSums.H1A.GapInputs
import DigitSums.H1A.Gap
import DigitSums.H1A.Closure

/-!
# H1 Final Closure (`H1FinalClosure`)

Wires the two Q1824 reductions:
- `D40dSampler.prop_sampler_of_bilinear : D40dSampler.BilinearEquidist → DigitSums.H1A.InternalSpecs.prop_sampler`
  (with the `W_fn = fun _ => 1` branch of `DigitSums.H1A.InternalSpecs.prop_sampler` already proved
  unconditionally as `D40dSampler.prop_sampler_const_one`), and
- `D40dGap.prop_gap_of_inputs : InputsD40dGap.AllInputs → DigitSums.H1A.InternalSpecs.prop_gap`
  (with all elementary Appendix C transforms, Dirichlet approximation, bit
  factorization, and small-`n` absorption proved unconditionally in `D40dGap`),

into `H1Closure.independentPrefixes_of_sampler_gap` and
`H1Closure.thm_main_of_sampler_gap` (Q1804), yielding conditional closure of
both `D40Bridge.independentPrefixes` and `DigitSums.H1A.Spec.thm_main` with zero `sorry`,
zero `admit`, and zero `axiom`.
-/

namespace H1FinalClosure

/-- `D40Bridge.independentPrefixes` reduced to `D40dSampler.BilinearEquidist`
and `InputsD40dGap.AllInputs`, discharging `DigitSums.H1A.InternalSpecs.prop_box`,
`DigitSums.H1A.InternalSpecs.lem_mass`, `DigitSums.H1A.InternalSpecs.lem_walsh`, the `W_fn = 1` branch of
`DigitSums.H1A.InternalSpecs.prop_sampler`, and all elementary Appendix B/C reductions
unconditionally. -/
theorem independentPrefixes_of_bilinear_and_gap_inputs
    (hbilin : D40dSampler.BilinearEquidist)
    (hgap : InputsD40dGap.AllInputs) :
    D40Bridge.independentPrefixes :=
  H1Closure.independentPrefixes_of_sampler_gap
    (D40dSampler.prop_sampler_of_bilinear hbilin)
    (D40dGap.prop_gap_of_inputs hgap)

/-- `DigitSums.H1A.Spec.thm_main` reduced to `D40dSampler.BilinearEquidist` and
`InputsD40dGap.AllInputs`. -/
theorem thm_main_of_bilinear_and_gap_inputs
    (hbilin : D40dSampler.BilinearEquidist)
    (hgap : InputsD40dGap.AllInputs) :
    DigitSums.H1A.Spec.thm_main :=
  H1Closure.thm_main_of_sampler_gap
    (D40dSampler.prop_sampler_of_bilinear hbilin)
    (D40dGap.prop_gap_of_inputs hgap)

end H1FinalClosure
