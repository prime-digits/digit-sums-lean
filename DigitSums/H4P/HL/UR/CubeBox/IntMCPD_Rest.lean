import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_Final
import DigitSums.H4P.HL.UR.CubeBox.IntMCD_Single

/-!
# Paper 4 App. G: the `d ≥ 3` part of `PureDigitCubeRestMC` is proved

`MultiCorner.PureDigitCubeRestMC` (what is left after G1 for thm:ur-uniform, cor:prime-tuples and
lem:dual-insert) asks, for each degree `d ≥ 1`, for `MCSingle` and `MCPair` when `d ≥ 2` and for
the Fejér pair bound `NonResPair` when `d = 1`. With `mcSingle_deg3_holds` (gate D2) and
`mcPair_deg3_holds` (gate D3) every degree `d ≥ 3` is done, so `PureDigitCubeRestMC` reduces to
its restriction `PureDigitCubeRestMCLow` to the degrees `d = 1, 2`.
-/

open Polynomial

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner

/-- `PureDigitCubeRestMC` restricted to `d ≤ 2` (same body, extra hypothesis `d ≤ 2`). -/
def PureDigitCubeRestMCLow : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ d : ℕ, 1 ≤ d → d ≤ 2 → ∀ γ : ℝ, (∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) →
  ∀ q : ℕ, 2 ≤ q →
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ η₁ : ℝ, 0 < η₁ ∧
    ∃ c₂ : ℝ → ℝ, (∀ u, 0 < u → 0 < c₂ u) ∧ ∃ η₂ : ℝ → ℝ, (∀ u, 0 < u → 0 < η₂ u) ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
        (2 ≤ d → MCSingle b P γ q u₀ c₁ η₁ ∧ ∀ u : ℝ, 0 < u → MCPair b P γ q u (c₂ u) (η₂ u)) ∧
        (d = 1 → ∀ u : ℝ, 0 < u → PureDigitCubeWire.NonResPair b P γ q u (c₂ u))

/-- **The degrees `d ≥ 3` of `PureDigitCubeRestMC` are proved**: only `d = 1, 2` remain. -/
theorem pureDigitCubeRestMC_of_low (h : PureDigitCubeRestMCLow) : PureDigitCubeRestMC := by
  intro b hb d hd γ hγ q hq
  rcases Nat.lt_or_ge d 3 with hd2 | hd3
  · exact h b hb d hd (by omega) γ hγ q hq
  obtain ⟨u₀, hu₀, c₁, hc₁, η₁, hη₁, hS⟩ := IntMCD.mcSingle_deg3_holds b hb d hd3 γ hγ q
  classical
  have hP : ∀ u : ℝ, 0 < u → ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MCPair b P γ q u c η :=
    fun u hu => mcPair_deg3_holds b hb d hd3 γ hγ q u hu
  let c₂ : ℝ → ℝ := fun u => if hu : 0 < u then (hP u hu).choose else 1
  let η₂ : ℝ → ℝ := fun u => if hu : 0 < u then (hP u hu).choose_spec.2.choose else 1
  refine ⟨u₀, hu₀, c₁, hc₁, η₁, hη₁, c₂, fun u hu => ?_, η₂, fun u hu => ?_,
    fun P hPd hPl => ⟨fun _ => ⟨hS P hPd hPl, fun u hu => ?_⟩, fun h1 => absurd h1 (by omega)⟩⟩
  · simp only [c₂, dif_pos hu]; exact (hP u hu).choose_spec.1
  · simp only [η₂, dif_pos hu]; exact (hP u hu).choose_spec.2.choose_spec.1
  · simp only [c₂, η₂, dif_pos hu]
    exact (hP u hu).choose_spec.2.choose_spec.2 P hPd hPl

/-- Hence the Paper 4 input `CubeBox.PureDigitCubeInput` (thm:ur-uniform, cor:prime-tuples,
lem:dual-insert) from the degrees `d = 1, 2` alone. -/
theorem pureDigitCube_of_low (h : PureDigitCubeRestMCLow) : CubeBox.PureDigitCubeInput :=
  pureDigitCube_of_mc (pureDigitCubeRestMC_of_low h)

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.pureDigitCubeRestMC_of_low
#print axioms H4P.HL.UR.DC.IntMCPD.pureDigitCube_of_low
