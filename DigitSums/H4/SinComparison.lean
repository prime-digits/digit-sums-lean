import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs

open Finset

namespace H4

theorem abs_sin_nat_mul_le (n : ℕ) (x : ℝ) : |Real.sin (n * x)| ≤ n * |Real.sin x| := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : Real.sin (((k + 1 : ℕ) : ℝ) * x) = Real.sin (k * x) * Real.cos x + Real.cos (k * x) * Real.sin x := by
      rw [← Real.sin_add]; push_cast; ring_nf
    rw [h]
    calc |Real.sin (k * x) * Real.cos x + Real.cos (k * x) * Real.sin x|
        ≤ |Real.sin (k * x) * Real.cos x| + |Real.cos (k * x) * Real.sin x| := abs_add_le _ _
      _ = |Real.sin (k * x)| * |Real.cos x| + |Real.cos (k * x)| * |Real.sin x| := by
          rw [abs_mul, abs_mul]
      _ ≤ |Real.sin (k * x)| * 1 + 1 * |Real.sin x| := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_cos_le_one _
      _ ≤ k * |Real.sin x| + |Real.sin x| := by linarith
      _ = ((k + 1 : ℕ) : ℝ) * |Real.sin x| := by push_cast; ring

theorem abs_sin_four_mul_le (x : ℝ) : |Real.sin (4 * x)| ≤ 4 * |Real.sin x| := by
  have := abs_sin_nat_mul_le 4 x
  simpa using this

end H4
