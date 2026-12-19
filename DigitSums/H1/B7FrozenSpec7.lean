import DigitSums.H1.B7LargeBaseWire

/-!
# `cor:large-base-full`(b) against the frozen (R10786-repaired) Spec 7

Duet A proved Spec 7 in a locally repaired form, `Spec_cor_large_base_full_b_repaired`, which adds
`‖F (b^L)‖ ≤ 1` to the hypothesis on `F`. The frozen spec (19 Dec, Q11760 + R10786) instead puts
`F n = 0` for `n ≥ b^L` into `isModRDigitFn`, which gives `‖F (b^L)‖ = 0 ≤ 1`. So Duet A's
theorem yields the frozen statement verbatim, from the same inputs and the same low-height node.
-/

namespace B7FrozenSpec7

open SpecB7LargeBase B7WireCore B7LargeBaseWire

theorem spec7_frozen_of_weil_bv_and_low_height
    (hW : DigitSums.H1.RedM.WeilKloosterman)
    (hBV : Pub_BombieriVinogradov)
    (θ ε σ₀ : ℝ) (hθ : 1 / 3 < θ ∧ θ < 4 / 9)
    (hε : 0 < ε ∧ ε < min (4 / 9 - θ) (1 / 10))
    (hσ₀ : 0 < σ₀ ∧ σ₀ < 1 / 2)
    (hLow : Hyp_LowHeight_ModR θ σ₀) :
    ∃ (δ_star : ℝ) (hδ : 0 < δ_star ∧ δ_star ≤ 1 / 20),
      ∀ (f : ArithWeight) (r b : ℕ) (hr : 2 ≤ r) (hb : 2 * r < b)
        (hcond1 : 2 * Real.log ((r : ℝ) * (5 + Real.log (b : ℝ))) / Real.log (b : ℝ) < 1 / 20)
        (hcond2 : ((1 / 2) * Real.log (r : ℝ) + Real.log (Mp b 1)) / Real.log (b : ℝ) < (1 / 2) * δ_star)
        (A₀ : ℝ) (hA₀ : 0 < A₀),
        Spec_cor_large_base_full_b stdWeightVal f r b hr hb θ ε δ_star A₀
          hθ hε hδ hcond1 hcond2 hA₀ := by
  obtain ⟨δ, hδ, h⟩ := spec7_repaired_of_weil_bv_and_low_height hW hBV θ ε σ₀ hθ hε hσ₀ hLow
  refine ⟨δ, hδ, fun f r b hr hb hcond1 hcond2 A₀ hA₀ => ?_⟩
  obtain ⟨C, hC, hN⟩ := h f r b hr hb hcond1 hcond2 A₀ hA₀
  refine ⟨C, hC, fun N hN2 F hF => hN N hN2 F hF ?_⟩
  rw [hF.2.2 _ le_rfl, norm_zero]
  exact zero_le_one

end B7FrozenSpec7

#print axioms B7FrozenSpec7.spec7_frozen_of_weil_bv_and_low_height
