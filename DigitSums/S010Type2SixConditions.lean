import Mathlib

/-!
# L078: Elementary Exponent Bookkeeping for the Six Type II Conditions (`0916` / `Q146`)

Formalizes `notes/lean-exchange/tasks/L078-type2-six-conditions-window.md` (referencing
`notes/exchange/to-claude/2026-12-03T0916-gemini-unconditional-2d-1-breakthrough-720.md` §1–§2).

## Six Strict Conditions on `γ ∈ [0, μ]` for `(d, μ)`
1. `S_top`:    `μ < 2 * d - 1 + 2 * γ * (1 - d)`
2. `diagonal`: `μ > 1 - d + γ`
3. `T1`:       `μ < 2 * d - 1 + γ * (1 - d)`
4. `T3A`:      `γ * d < μ * (2 * d - 1)`
5. `T3B`:      `μ > 1 - d + γ * d / 2`
6. `T3C`:      `μ > 1 - d + γ`

## Main Theorems (Zero `sorry`, Zero `axiom`, Zero `native_decide`)
For each row `(d, μ)` of the `0916` table, we prove both existence of a rational witness `γ ∈ [0, μ]`
and the **exact** characterization of the feasible set as an open rational interval `(lo, hi)`:
- `d = 18/25 = 0.720, μ = 1/2 = 0.500`: exact open interval `(3/14, 11/50)` (confirms moderator `(3/14, 11/50)`).
- `d = 143/200 = 0.715, μ = 441/1000 = 0.441`: exact open interval `(11/285, 39/250)`.
- `d = 29/40 = 0.725, μ = 1/2 = 0.500`: exact open interval `(2/11, 9/40)`.
- `d = 73/100 = 0.730, μ = 1/2 = 0.500`: exact open interval `(4/27, 23/100)`.
- `d = 147/200 = 0.735, μ = 1/2 = 0.500`: exact open interval `(6/53, 47/200)`.
-/

namespace DigitSums.S010Type2SixConditions

/-- Conjunction of `0 ≤ γ ≤ μ` and the six strict Type II exponent conditions from `0916` §1. -/
def SixConditions (d μ γ : ℚ) : Prop :=
  0 ≤ γ ∧ γ ≤ μ ∧
  μ < 2 * d - 1 + 2 * γ * (1 - d) ∧
  μ > 1 - d + γ ∧
  μ < 2 * d - 1 + γ * (1 - d) ∧
  γ * d < μ * (2 * d - 1) ∧
  μ > 1 - d + γ * d / 2 ∧
  μ > 1 - d + γ

/-- **`d = 18/25 = 0.720, μ = 1/2`:** exact feasible set is `(3/14, 11/50)`. -/
theorem window_d_0720 (γ : ℚ) :
    SixConditions (18 / 25) (1 / 2) γ ↔ (3 / 14 < γ ∧ γ < 11 / 50) := by
  unfold SixConditions
  constructor
  · rintro ⟨_, _, _, hdiag, ht1, _, _, _⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlo, hhi⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem exists_d_0720 : ∃ γ : ℚ, SixConditions (18 / 25) (1 / 2) γ :=
  ⟨217 / 1000, (window_d_0720 _).mpr (by norm_num)⟩

/-- **`d = 143/200 = 0.715, μ = 441/1000 = 0.441`:** exact feasible set is `(11/285, 39/250)`. -/
theorem window_d_0715 (γ : ℚ) :
    SixConditions (143 / 200) (441 / 1000) γ ↔ (11 / 285 < γ ∧ γ < 39 / 250) := by
  unfold SixConditions
  constructor
  · rintro ⟨_, _, _, hdiag, ht1, _, _, _⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlo, hhi⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem exists_d_0715 : ∃ γ : ℚ, SixConditions (143 / 200) (441 / 1000) γ :=
  ⟨1 / 10, (window_d_0715 _).mpr (by norm_num)⟩

/-- **`d = 29/40 = 0.725, μ = 1/2`:** exact feasible set is `(2/11, 9/40)`. -/
theorem window_d_0725 (γ : ℚ) :
    SixConditions (29 / 40) (1 / 2) γ ↔ (2 / 11 < γ ∧ γ < 9 / 40) := by
  unfold SixConditions
  constructor
  · rintro ⟨_, _, _, hdiag, ht1, _, _, _⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlo, hhi⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem exists_d_0725 : ∃ γ : ℚ, SixConditions (29 / 40) (1 / 2) γ :=
  ⟨1 / 5, (window_d_0725 _).mpr (by norm_num)⟩

/-- **`d = 73/100 = 0.730, μ = 1/2`:** exact feasible set is `(4/27, 23/100)`. -/
theorem window_d_0730 (γ : ℚ) :
    SixConditions (73 / 100) (1 / 2) γ ↔ (4 / 27 < γ ∧ γ < 23 / 100) := by
  unfold SixConditions
  constructor
  · rintro ⟨_, _, _, hdiag, ht1, _, _, _⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlo, hhi⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem exists_d_0730 : ∃ γ : ℚ, SixConditions (73 / 100) (1 / 2) γ :=
  ⟨1 / 5, (window_d_0730 _).mpr (by norm_num)⟩

/-- **`d = 147/200 = 0.735, μ = 1/2`:** exact feasible set is `(6/53, 47/200)`. -/
theorem window_d_0735 (γ : ℚ) :
    SixConditions (147 / 200) (1 / 2) γ ↔ (6 / 53 < γ ∧ γ < 47 / 200) := by
  unfold SixConditions
  constructor
  · rintro ⟨_, _, _, hdiag, ht1, _, _, _⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlo, hhi⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem exists_d_0735 : ∃ γ : ℚ, SixConditions (147 / 200) (1 / 2) γ :=
  ⟨1 / 5, (window_d_0735 _).mpr (by norm_num)⟩

#print axioms window_d_0720
#print axioms exists_d_0720
#print axioms window_d_0715
#print axioms exists_d_0715
#print axioms window_d_0725
#print axioms exists_d_0725
#print axioms window_d_0730
#print axioms exists_d_0730
#print axioms window_d_0735
#print axioms exists_d_0735

end DigitSums.S010Type2SixConditions
