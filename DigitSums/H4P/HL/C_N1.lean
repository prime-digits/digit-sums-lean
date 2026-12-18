import DigitSums.H4P.SpecHL

/-!
# Node N1 (Duet C): the natural scale `H = ⌊X^{1/d}⌋` is admissible

Blueprint node **N1** (paper v3, lines 81–85; `BLUEPRINT.md` §1d): the natural scale
`H(X) = ⌊X^{1/d}⌋` satisfies `AdmissibleScale d η` for `η = 1/(2d)` (used by the third conjunct
of `SpecHL.main_grh`). More generally it is admissible for every `η < 1/d`
(`natural_scale_admissible`), but **not** for `η = 1/d` (`natural_scale_not_admissible`), since
`⌊X^{1/d}⌋ < X^{1/d}` whenever `X^{1/d} ∉ ℤ`.

Uses only `SpecHL.AdmissibleScale` (definition) and Mathlib.
-/

open Filter

namespace DigitSums.H4P.HL.C

open H4P.SpecHL

/-- For `ε > 0`, eventually `2 ≤ X^ε`. -/
lemma eventually_two_le_rpow {ε : ℝ} (hε : 0 < ε) : ∀ᶠ X : ℝ in atTop, 2 ≤ X ^ ε :=
  (tendsto_rpow_atTop hε).eventually_ge_atTop 2

/-- **N1, general form.** For `d ≥ 1` and every real `η < 1/d`, the natural scale
`H(X) = ⌊X^{1/d}⌋` is admissible: eventually `X^η ≤ ⌊X^{1/d}⌋ ≤ X^{1/d}`. -/
theorem natural_scale_admissible (d : ℕ) (hd : 1 ≤ d) (η : ℝ) (hη : η < 1 / (d : ℝ)) :
    AdmissibleScale d η (fun X => ⌊X ^ (1 / (d : ℝ))⌋₊) := by
  set c : ℝ := max η 0 with hc
  have hc1 : c < 1 / (d : ℝ) := by
    have : (0 : ℝ) < 1 / (d : ℝ) := by
      have : (0 : ℝ) < d := by exact_mod_cast hd
      positivity
    exact max_lt hη this
  have hpos : 0 < 1 / (d : ℝ) - c := by linarith
  filter_upwards [eventually_two_le_rpow hpos, eventually_ge_atTop (1 : ℝ)] with X hX2 hX1
  have hX0 : (0 : ℝ) ≤ X := by linarith
  have hy0 : (0 : ℝ) ≤ X ^ (1 / (d : ℝ)) := Real.rpow_nonneg hX0 _
  refine ⟨?_, Nat.floor_le hy0⟩
  -- lower bound: `X^η + 1 ≤ 2 X^c ≤ X^c X^{1/d - c} = X^{1/d}` and `y - 1 < ⌊y⌋`
  have h1 : X ^ η ≤ X ^ c := Real.rpow_le_rpow_of_exponent_le hX1 (le_max_left _ _)
  have h2 : (1 : ℝ) ≤ X ^ c := Real.one_le_rpow hX1 (le_max_right _ _)
  have h3 : X ^ (1 / (d : ℝ)) = X ^ c * X ^ (1 / (d : ℝ) - c) := by
    rw [← Real.rpow_add (by linarith)]
    congr 1; ring
  have h4 : X ^ η + 1 ≤ X ^ (1 / (d : ℝ)) := by
    rw [h3]
    nlinarith
  have h5 := Nat.lt_floor_add_one (X ^ (1 / (d : ℝ)))
  linarith

/-- **N1, as stated in the blueprint.** `H(X) = ⌊X^{1/d}⌋` is admissible for `η = 1/(2d)`. -/
theorem natural_scale_admissible_half (d : ℕ) (hd : 1 ≤ d) :
    AdmissibleScale d (1 / (2 * (d : ℝ))) (fun X => ⌊X ^ (1 / (d : ℝ))⌋₊) := by
  apply natural_scale_admissible d hd
  have : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_lt_div_iff₀ (by positivity) this]
  linarith

/-- **N1, the negative half.** For `d ≥ 1`, `H(X) = ⌊X^{1/d}⌋` is *not* admissible for
`η = 1/d`: at `X = (n + 1/2)^d` one has `⌊X^{1/d}⌋ = n < n + 1/2 = X^{1/d}`. -/
theorem natural_scale_not_admissible (d : ℕ) (hd : 1 ≤ d) :
    ¬ AdmissibleScale d (1 / (d : ℝ)) (fun X => ⌊X ^ (1 / (d : ℝ))⌋₊) := by
  intro h
  obtain ⟨X₀, hX₀⟩ := h.exists_forall_of_atTop
  set n : ℕ := ⌈X₀⌉₊ + 1 with hn
  set t : ℝ := (n : ℝ) + 1 / 2 with ht
  have ht1 : (1 : ℝ) ≤ t := by
    have : (1 : ℝ) ≤ n := by rw [hn]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈X₀⌉₊]
    linarith
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hdne : d ≠ 0 := by omega
  have hX : X₀ ≤ t ^ d := by
    have h1 : X₀ ≤ n := by
      rw [hn]; push_cast; linarith [Nat.le_ceil X₀]
    have h2 : t ≤ t ^ d := by
      calc t = t ^ 1 := (pow_one t).symm
        _ ≤ t ^ d := pow_le_pow_right₀ ht1 hd
    linarith
  have hroot : (t ^ d) ^ (1 / (d : ℝ)) = t := by
    rw [one_div]; exact Real.pow_rpow_inv_natCast ht0 hdne
  have hfl : ⌊t⌋₊ = n := by
    rw [Nat.floor_eq_iff ht0]
    constructor <;> linarith
  have := (hX₀ (t ^ d) hX).1
  simp only at this
  rw [hroot, hfl] at this
  linarith

end DigitSums.H4P.HL.C

#print axioms DigitSums.H4P.HL.C.natural_scale_admissible
#print axioms DigitSums.H4P.HL.C.natural_scale_admissible_half
#print axioms DigitSums.H4P.HL.C.natural_scale_not_admissible
