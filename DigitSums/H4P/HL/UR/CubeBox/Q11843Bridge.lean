import DigitSums.H4P.HL.UR.CubeBox.Q11762
import DigitSums.H4P.HL.UR.CubeBox.Q11843

/-!
# Q11843 wired into Q11762's `PureDigitCubeInput`

Q11843 (app delivery, standalone) proves
* `pureSingleCube_deg_one`: `PureSingleCube` for linear `P`, with `u₀, c₁` before `P`;
* `purePairCube_of_nonresonant`: `PurePairCube` from the same bound restricted to the
  non-resonant pairs (`k₂ ≠ k₁`, `⌊K^{1/3}⌋ < k₁ / gcd(k₁, k₂)`), saving `min c₂' (u/3)`.

Its definitions are Q11762's restated (same digit sum `natAbs`), so the two `PureSingleCube`s and
`PurePairCube`s agree definitionally (`single_eq`, `pair_eq`).

This file states what is left, `PureDigitCubeRest`, and proves
`pureDigitCube_of_rest : PureDigitCubeRest → CubeBox.PureDigitCubeInput`:
* for `d = 1` only the non-resonant pair bound is left;
* for `d ≥ 2`, the single bound and the non-resonant pair bound.
In every case the savings are chosen before `P`.
-/

open Finset BigOperators Polynomial

namespace H4P.HL.UR.DC.PureDigitCubeWire

open H4P.HL.UR.DC

lemma single_eq (b : ℕ) (P : ℤ[X]) (γ : ℝ) (q : ℕ) (u₀ c₁ : ℝ) :
    PureDigitCube.PureSingleCube b P γ q u₀ c₁ = CubeBox.PureSingleCube b P γ q u₀ c₁ := rfl

lemma pair_eq (b : ℕ) (P : ℤ[X]) (γ : ℝ) (q : ℕ) (u c₂ : ℝ) :
    PureDigitCube.PurePairCube b P γ q u c₂ = CubeBox.PurePairCube b P γ q u c₂ := rfl

/-- The pair bound over the non-resonant pairs only (the hypothesis of
`PureDigitCube.purePairCube_of_nonresonant`, verbatim). -/
def NonResPair (b : ℕ) (P : ℤ[X]) (γ : ℝ) (q : ℕ) (u c₂ : ℝ) : Prop :=
  ∃ C₂' : ℝ, ∃ X₂' : ℕ, ∀ X : ℕ, X₂' ≤ X → ∀ K : ℕ, (X : ℝ) ^ u ≤ K → K ≤ X →
    ∀ a a' : ℕ → ℕ → ℕ, (∀ k₁ k₂, X ≤ a k₁ k₂ ∧ a' k₁ k₂ ≤ 2 * X) →
      ∃ J : ℕ → ℕ → ℕ, (∀ k₁ k₂, a k₁ k₂ < a' k₁ k₂ → 1 ≤ J k₁ k₂ ∧ J k₁ k₂ ≤ a' k₁ k₂ - a k₁ k₂) ∧
        ∑ k₁ ∈ Ico K (2 * K),
          ∑ k₂ ∈ (Ico K (2 * K)).filter
              (fun k₂ => k₂ ≠ k₁ ∧ Nat.floor ((K : ℝ) ^ (1 / 3 : ℝ)) < k₁ / Nat.gcd k₁ k₂),
            (if (X : ℝ) ^ (1 - c₂) < ((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℝ) then
              PureDigitCube.locCube q
                (PureDigitCube.win (fun x => PureDigitCube.e
                    (γ * (PureDigitCube.sb b (P.eval ((k₁ * x : ℕ) : ℤ)) : ℝ) -
                      γ * (PureDigitCube.sb b (P.eval ((k₂ * x : ℕ) : ℤ)) : ℝ)))
                  (a k₁ k₂) (a' k₁ k₂ - a k₁ k₂)) (a' k₁ k₂ - a k₁ k₂) (J k₁ k₂)
            else 0)
          ≤ C₂' * (K : ℝ) ^ 2 * (X : ℝ) ^ (-c₂)

/-- **What is left of Paper 4's `PureDigitCubeInput` after Q11843** (savings before `P`):
the non-resonant pair bound for every degree, and the single bound for `d ≥ 2`. -/
def PureDigitCubeRest : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ d : ℕ, 1 ≤ d → ∀ γ : ℝ, (∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) →
  ∀ q : ℕ, 2 ≤ q →
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ → ℝ, (∀ u, 0 < u → 0 < c₂ u) ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
        (2 ≤ d → CubeBox.PureSingleCube b P γ q u₀ c₁) ∧
          ∀ u : ℝ, 0 < u → NonResPair b P γ q u (c₂ u)

theorem pureDigitCube_of_rest (h : PureDigitCubeRest) : CubeBox.PureDigitCubeInput := by
  intro b hb d hd γ hγ q hq
  obtain ⟨u₀, hu₀, c₁, hc₁, c₂, hc₂, hP⟩ := h b hb d hd γ hγ q hq
  have hpair : ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → ∀ u : ℝ, 0 < u →
      CubeBox.PurePairCube b P γ q u (min (c₂ u) (u / 3)) := fun P hPd hPl u hu =>
    PureDigitCube.purePairCube_of_nonresonant b P γ q u (c₂ u) hu (hc₂ u hu) ((hP P hPd hPl).2 u hu)
  have hc₂' : ∀ u, 0 < u → 0 < min (c₂ u) (u / 3) := fun u hu => lt_min (hc₂ u hu) (by linarith)
  rcases Nat.lt_or_ge d 2 with hd1 | hd2
  · have hd1' : d = 1 := by omega
    subst hd1'
    obtain ⟨v₀, hv₀, e₁, he₁, hS⟩ := PureDigitCube.pureSingleCube_deg_one b hb γ hγ q (by omega)
    exact ⟨v₀, hv₀, e₁, he₁, fun u => min (c₂ u) (u / 3), hc₂', fun P hPd hPl =>
      ⟨hS P hPd hPl, hpair P hPd hPl⟩⟩
  · exact ⟨u₀, hu₀, c₁, hc₁, fun u => min (c₂ u) (u / 3), hc₂', fun P hPd hPl =>
      ⟨(hP P hPd hPl).1 hd2, hpair P hPd hPl⟩⟩

end H4P.HL.UR.DC.PureDigitCubeWire

#print axioms H4P.HL.UR.DC.PureDigitCubeWire.pureDigitCube_of_rest
#print axioms H4P.HL.UR.DC.PureDigitCube.pureSingleCube_deg_one
#print axioms H4P.HL.UR.DC.PureDigitCube.purePairCube_of_nonresonant
