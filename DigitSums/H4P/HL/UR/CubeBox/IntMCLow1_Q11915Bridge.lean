import DigitSums.H4P.HL.UR.CubeBox.IntMCLow1_Q11915Single
import DigitSums.H4P.HL.UR.DCFinal

/-!
# App delivery Q11915 (`Q11915_LinearSingle.lean`) checked against the frozen spec

`IntMCLow1_Q11915Single` is the delivery verbatim (only the namespace renamed
`Q11915 ↦ IntMCLow1Q11915`); it imports only `Mathlib` and restates the frozen definitions.
Here its main theorem is restated against the tree's frozen `H4P.HL.UR.DC.CubeSingle`
(`DCFinal.lean`); the two `CubeSingle`s agree definitionally (`cubeSingle_iff`, `Iff.rfl`).

* `cubeSingle_iff`        : `IntMCLow1Q11915.CubeSingle ↔ H4P.HL.UR.DC.CubeSingle` (same arguments);
* `cubeSingle_linear_frozen` : for `b ≥ 2`, `(b-1)γ ∉ ℤ`, `r ≥ 2`, `D`, there are `u₀, c₁ > 0`
  (before `P`) with `H4P.HL.UR.DC.CubeSingle b P γ r u₀ c₁ D` for every linear `P`, `lc P > 0`.
-/

open Polynomial

namespace H4P.HL.UR.DC.IntMCLow1

theorem cubeSingle_iff (b : ℕ) (P : ℤ[X]) (γ : ℝ) (r : ℕ) (u₀ c₁ : ℝ) (D : ℕ) :
    IntMCLow1Q11915.CubeSingle b P γ r u₀ c₁ D ↔ H4P.HL.UR.DC.CubeSingle b P γ r u₀ c₁ D :=
  Iff.rfl

/-- **Q11915 in tree**: the frozen single-dilate cube box for every linear `P` (savings before `P`). -/
theorem cubeSingle_linear_frozen (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (r : ℕ) (hr : 2 ≤ r) (D : ℕ) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ P : ℤ[X], P.natDegree = 1 → 0 < P.leadingCoeff →
        H4P.HL.UR.DC.CubeSingle b P γ r u₀ c₁ D := by
  obtain ⟨u₀, hu₀, c₁, hc₁, h⟩ := IntMCLow1Q11915.cubeSingle_linear b hb γ hγ r hr D
  exact ⟨u₀, hu₀, c₁, hc₁, fun P hPd hPl => (cubeSingle_iff b P γ r u₀ c₁ D).1 (h P hPd hPl)⟩

end H4P.HL.UR.DC.IntMCLow1

#print axioms H4P.HL.UR.DC.IntMCLow1.cubeSingle_iff
#print axioms H4P.HL.UR.DC.IntMCLow1.cubeSingle_linear_frozen
