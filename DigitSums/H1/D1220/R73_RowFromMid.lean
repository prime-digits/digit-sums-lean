import DigitSums.H1.D1220.R73_BandL1

/-!
# Row 7.3(b) (`cor:large-base-full`(b), frozen Spec 7) with the band `ℓ¹` node discharged

`Intake.Q11904.TinyRough.spec7_frozen_of_weil_bv_three_nodes` with
`Hyp_ModR_BandL1 σ₀` supplied by `R73Band.hyp_modR_bandL1` (unconditional, every `σ₀`).

Remaining inputs: Weil-Kloosterman, `Pub_BombieriVinogradov`, `Hyp_BV_SmoothDenomTwist θ`
(literature inputs) and ONE open node, `Hyp_ExpSumAP_MidHeight θ σ₀`.
This is NOT the full close of the row: `Hyp_ExpSumAP_MidHeight` is not proved here.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace R73Row

open SpecB7LargeBase B7WireCore B7FourierSplit B7LargeBaseWire B7LowHeightSplit B7TinyCount B7TinySplit

theorem spec7_frozen_of_weil_bv_mid
    (hW : DigitSums.H1.RedM.WeilKloosterman)
    (hBV : Pub_BombieriVinogradov)
    (θ ε σ₀ : ℝ) (hθ : 1 / 3 < θ ∧ θ < 4 / 9)
    (hε : 0 < ε ∧ ε < min (4 / 9 - θ) (1 / 10))
    (hσ₀ : 0 < σ₀ ∧ σ₀ < 1 / 2)
    (hBVt : Hyp_BV_SmoothDenomTwist θ)
    (hMid : Hyp_ExpSumAP_MidHeight θ σ₀) :
    ∃ (δ_star : ℝ) (hδ : 0 < δ_star ∧ δ_star ≤ 1 / 20),
      ∀ (f : ArithWeight) (r b : ℕ) (hr : 2 ≤ r) (hb : 2 * r < b)
        (hcond1 : 2 * Real.log ((r : ℝ) * (5 + Real.log (b : ℝ))) / Real.log (b : ℝ) < 1 / 20)
        (hcond2 : ((1 / 2) * Real.log (r : ℝ) + Real.log (Mp b 1)) / Real.log (b : ℝ) < (1 / 2) * δ_star)
        (A₀ : ℝ) (hA₀ : 0 < A₀),
        Spec_cor_large_base_full_b stdWeightVal f r b hr hb θ ε δ_star A₀
          hθ hε hδ hcond1 hcond2 hA₀ :=
  Intake.Q11904.TinyRough.spec7_frozen_of_weil_bv_three_nodes hW hBV θ ε σ₀ hθ hε hσ₀ hBVt hMid
    (R73Band.hyp_modR_bandL1 σ₀)

end R73Row

#print axioms R73Band.hyp_modR_bandL1
#print axioms R73Row.spec7_frozen_of_weil_bv_mid
