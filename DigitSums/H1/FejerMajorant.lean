import Mathlib
import DigitSums.H1.Defs

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

theorem fejer_majorant (M : ℝ) (hM : 1 ≤ M) (m : ℤ) (hm : M < m ∧ (m : ℝ) ≤ 2 * M) :
    (1 : ℝ) ≤ 2 * max 0 (1 - |(m : ℝ) - ⌊3 / 2 * M⌋| / (2 * ⌈M⌉ + 2)) := by
  obtain ⟨h1, h2⟩ := hm
  have hc : M ≤ (⌈M⌉ : ℝ) := Int.le_ceil M
  have hf1 : ((⌊3 / 2 * M⌋ : ℤ) : ℝ) ≤ 3 / 2 * M := Int.floor_le _
  have hf2 : 3 / 2 * M < ((⌊3 / 2 * M⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  have hK : (0 : ℝ) < 2 * ⌈M⌉ + 2 := by linarith
  have habs : |(m : ℝ) - ⌊3 / 2 * M⌋| ≤ ⌈M⌉ + 1 := by
    rw [abs_le]; constructor <;> linarith
  have : 1 / 2 ≤ 1 - |(m : ℝ) - ⌊3 / 2 * M⌋| / (2 * ⌈M⌉ + 2) := by
    have : |(m : ℝ) - ⌊3 / 2 * M⌋| / (2 * ⌈M⌉ + 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ hK]; linarith
    linarith
  have := le_max_right 0 (1 - |(m : ℝ) - ⌊3 / 2 * M⌋| / (2 * ⌈M⌉ + 2))
  linarith

end DigitSums.H1
