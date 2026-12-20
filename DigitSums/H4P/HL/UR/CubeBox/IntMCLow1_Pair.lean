import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_Rest
import DigitSums.H4P.HL.UR.CubeBox.NR1Pair

/-!
# Paper 4 App. G, `PureDigitCubeRestMCLow`: the degree `d = 1` part (Part A)

`IntMCPD.PureDigitCubeRestMCLow` asks, for `d = 1`, only for the Fejér non-resonant pair bound
`PureDigitCubeWire.NonResPair b P γ q u (c₂ u)` with `c₂` chosen before `P`. That is
`NR1.nonResPair_linear` (already in tree, `NR1Pair.lean`, hypothesis `1 ≤ q`).

What remains of `PureDigitCubeRestMCLow` is its `d = 2` part, which we split into the
single-sum node `Deg2Single` and the pair node `Deg2Pair` (Part B).

* `nonResPair_deg1`        : Part A, verbatim the `d = 1` conjunct shape (with `2 ≤ q`).
* `low_of_deg2`            : `Deg2Single → Deg2Pair → PureDigitCubeRestMCLow`.
* `pureDigitCube_of_deg2`  : `Deg2Single → Deg2Pair → CubeBox.PureDigitCubeInput`.
-/

open Polynomial

namespace H4P.HL.UR.DC.IntMCLow1

open H4P.HL.UR.DC H4P.HL.UR.DC.MultiCorner

/-- **Part A (d = 1)**: the Fejér non-resonant pair bound, `c₂` before `P`. -/
theorem nonResPair_deg1 (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z)
    (q : ℕ) (hq : 2 ≤ q) :
    ∃ c₂ : ℝ → ℝ, (∀ u, 0 < u → 0 < c₂ u) ∧
      ∀ P : ℤ[X], P.natDegree = 1 → 0 < P.leadingCoeff →
        ∀ u : ℝ, 0 < u → PureDigitCubeWire.NonResPair b P γ q u (c₂ u) :=
  NR1.nonResPair_linear b hb γ hγ q (by omega)

/-- `MCSingle` for quadratic `P` (the `d = 2` single node of `PureDigitCubeRestMCLow`). -/
def Deg2Single : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ γ : ℝ, (∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) → ∀ q : ℕ, 2 ≤ q →
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ η₁ : ℝ, 0 < η₁ ∧
      ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff → MCSingle b P γ q u₀ c₁ η₁

/-- `MCPair` for quadratic `P` (Part B; the shape of `IntMCPD.mcPair_deg3_holds` at `d = 2`). -/
def Deg2Pair : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ γ : ℝ, (∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) → ∀ q : ℕ, 2 ≤ q →
    ∀ u : ℝ, 0 < u → ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff → MCPair b P γ q u c η

/-- **`PureDigitCubeRestMCLow` from its `d = 2` nodes** (the `d = 1` part is `nonResPair_deg1`). -/
theorem low_of_deg2 (hS : Deg2Single) (hP : Deg2Pair) : IntMCPD.PureDigitCubeRestMCLow := by
  intro b hb d hd1 hd2 γ hγ q hq
  rcases Nat.lt_or_ge d 2 with hlt | hge
  · have hd : d = 1 := by omega
    subst hd
    obtain ⟨c₂, hc₂, hN⟩ := nonResPair_deg1 b hb γ hγ q hq
    exact ⟨1, one_pos, 1, one_pos, 1, one_pos, c₂, hc₂, fun _ => 1, fun _ _ => one_pos,
      fun P hPd hPl => ⟨fun h => absurd h (by omega), fun _ u hu => hN P hPd hPl u hu⟩⟩
  · have hd : d = 2 := by omega
    subst hd
    obtain ⟨u₀, hu₀, c₁, hc₁, η₁, hη₁, hS2⟩ := hS b hb γ hγ q hq
    classical
    let c₂ : ℝ → ℝ := fun u => if hu : 0 < u then (hP b hb γ hγ q hq u hu).choose else 1
    let η₂ : ℝ → ℝ := fun u => if hu : 0 < u then (hP b hb γ hγ q hq u hu).choose_spec.2.choose
      else 1
    refine ⟨u₀, hu₀, c₁, hc₁, η₁, hη₁, c₂, fun u hu => ?_, η₂, fun u hu => ?_,
      fun P hPd hPl => ⟨fun _ => ⟨hS2 P hPd hPl, fun u hu => ?_⟩, fun h => absurd h (by omega)⟩⟩
    · simp only [c₂, dif_pos hu]; exact (hP b hb γ hγ q hq u hu).choose_spec.1
    · simp only [η₂, dif_pos hu]; exact (hP b hb γ hγ q hq u hu).choose_spec.2.choose_spec.1
    · simp only [c₂, η₂, dif_pos hu]
      exact (hP b hb γ hγ q hq u hu).choose_spec.2.choose_spec.2 P hPd hPl

/-- Hence Paper 4's `CubeBox.PureDigitCubeInput` from the two `d = 2` nodes alone. -/
theorem pureDigitCube_of_deg2 (hS : Deg2Single) (hP : Deg2Pair) : CubeBox.PureDigitCubeInput :=
  IntMCPD.pureDigitCube_of_low (low_of_deg2 hS hP)

end H4P.HL.UR.DC.IntMCLow1

#print axioms H4P.HL.UR.DC.IntMCLow1.nonResPair_deg1
#print axioms H4P.HL.UR.DC.IntMCLow1.low_of_deg2
#print axioms H4P.HL.UR.DC.IntMCLow1.pureDigitCube_of_deg2
