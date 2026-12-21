import DigitSums.H1.D1220.B3PCFGlue

/-!
# D1220 / (b3): PCF-2 glue, part 2: each factor of `eval_struct2` on the cell is an exact trigonometric sum
-/

namespace D1220.B3

open SpecB1B5
open scoped BigOperators Classical
open Finset

theorem cell_div (b l j m : ℕ) (hlj : l ≤ j) : m / b ^ j = (m / b ^ l) / b ^ (j - l) := by
  rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega

theorem stp_cell (b r0 l j m : ℕ) (v : ℤ) (hb : 0 < b) (hr : 1 ≤ r0) (hlj : l ≤ j) :
    facFn2 b r0 (.stp v) ((m : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ j)) = stpSeq (b ^ (j - l)) r0 v (m / b ^ l) := by
  rw [facFn2_stp b r0 j m v hb hr, stpSeq_eq _ _ _ (pow_pos hb _) hr, cell_div b l j m hlj]

theorem saw_cell (b r0 l rz j m : ℕ) (w : ℝ) (hb : 0 < b) (hr : 1 ≤ r0) (hlj : l ≤ j)
    (hm : m % b ^ l = rz) :
    facFn2 b r0 (.saw w) ((m : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ j)) =
      ep (w * rz / ((b ^ l : ℕ) * (b ^ (j - l) : ℕ))) * sawSeq (b ^ (j - l)) w (m / b ^ l) := by
  have e1 : facFn2 b r0 (.saw w) ((m : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ j)) =
      ep (w * Int.fract ((m : ℝ) / (b : ℝ) ^ j)) := facFn_saw b r0 j m w hr
  rw [e1]
  have hf : Int.fract ((m : ℝ) / (b : ℝ) ^ j) = ((m % b ^ j : ℕ) : ℝ) / (b : ℝ) ^ j := by
    have := Int.fract_div_natCast_eq_div_natCast_mod (k := ℝ) (m := m) (n := b ^ j)
    push_cast at this
    exact this
  rw [hf]
  have hbj : b ^ j = b ^ l * b ^ (j - l) := by rw [← pow_add]; congr 1; omega
  have hmod : m % b ^ j = rz + b ^ l * ((m / b ^ l) % b ^ (j - l)) := by
    rw [hbj, Nat.mod_mul, hm]
  rw [hmod]
  unfold sawSeq
  rw [← ep_add]
  congr 1
  have hB : (b : ℝ) ^ l ≠ 0 := by positivity
  have hE : (b : ℝ) ^ (j - l) ≠ 0 := by positivity
  have hpj : (b : ℝ) ^ j = (b : ℝ) ^ l * (b : ℝ) ^ (j - l) := by rw [← pow_add]; congr 1; omega
  push_cast
  rw [hpj]
  field_simp

theorem dig_cell (b r0 l e c m : ℕ) (hb : 0 < b) (hr : 1 ≤ r0) :
    facFn2 b r0 (.digit c) ((m : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ (l + e + 1))) =
      digSeq b e c (m / b ^ l) := by
  have h1 : facFn2 b r0 (.digit c) ((m : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ (l + e + 1))) =
      Prof.val b (.digit c) (Int.fract ((m : ℝ) / (b : ℝ) ^ (l + e + 1))) :=
    facFn_digit b r0 (l + e) m c hr
  rw [h1, ← digit_ind b (l + e) m c hb]
  unfold digSeq digitBase
  rw [pow_add, ← Nat.div_div_eq_div_mul]

end D1220.B3
