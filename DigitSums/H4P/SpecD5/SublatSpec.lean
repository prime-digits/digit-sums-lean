import DigitSums.H4P.SpecD5.SublatShifted

/-!
# Q13048: `Spec_lem_sublattice_l1` (Paper 4 App. M, `lem:sublattice-l1`), both parts, unconditional.

Part (1) is `SublatMain.sublattice_l1_part1`; part (2) is `SublatPart2.sublattice_l1_part2` applied to
`SublatShifted.shifted_sublat_at` (= `cor:shifted-sublattice-contraction`). The statement proved is the
frozen `H4P.SpecD5.Spec_lem_sublattice_l1` of `AppM.lean` (imported; no copied definitions).
-/

open Finset
open scoped BigOperators

namespace H4P.SpecD5
open H4P.SpecHL

theorem spec_lem_sublattice_l1 : Spec_lem_sublattice_l1 := by
  intro b γ hb _hnr
  refine ⟨sublattice_l1_part1 b hb γ, ?_⟩
  intro W q₁ _ hq hW0 Ω _ p hp hp1 K S hS hK φ
  exact sublattice_l1_part2 b hb γ (shifted_sublat_at b hb γ) W q₁ hq hW0 Ω p hp hp1 K S hS hK φ

end H4P.SpecD5

#print axioms H4P.SpecD5.spec_lem_sublattice_l1
