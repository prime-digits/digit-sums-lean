import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.RamanujanTotient

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

theorem holder_two (q : ℕ) (hq : 1 ≤ q) (k a : ℤ) :
    ‖Spec.e (-((k : ℝ) * a / q)) - ramanujan q k / (Nat.totient q : ℂ)‖ ≤ 2 := by
  have hφ : (1 : ℝ) ≤ Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr hq
  have h1 := RamanujanTotient_aux_e_norm (-((k : ℝ) * a / q))
  have h2 := ramanujan_norm_le_totient q k
  have h3 : ‖ramanujan q k / (Nat.totient q : ℂ)‖ ≤ 1 := by
    rw [norm_div]
    have : ‖(Nat.totient q : ℂ)‖ = Nat.totient q := by simp
    rw [this, div_le_one (by linarith)]
    exact h2
  calc _ ≤ ‖Spec.e (-((k : ℝ) * a / q))‖ + ‖ramanujan q k / (Nat.totient q : ℂ)‖ := norm_sub_le _ _
    _ ≤ 2 := by linarith

end DigitSums.H1
