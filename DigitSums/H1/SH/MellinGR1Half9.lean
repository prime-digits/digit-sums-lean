import Mathlib

/-!
# Q13277, part 9: total variation of a monotone window (new input for the BV form of Fact A)

`mono_tv`: for a monotone step `f` (`f = 0` on `(-∞, a]`, `f = 1` on `[b, ∞)`) and `h > 0`:
`∫ |f(u+h) - f(u)| du = h`.  With `mellin_dyadic_l2_bv` this bounds the smooth window `w_I`
(two monotone steps) in the `Φ(u) = F(e^u)` variable by `V = 2`.
-/
open MeasureTheory
noncomputable section
namespace DigitSums.H1.SH.R1Half

theorem mono_tv {f : ℝ → ℝ} (hf : Monotone f) {a b : ℝ} (hfa : ∀ u ≤ a, f u = 0)
    (hfb : ∀ u, b ≤ u → f u = 1) {h : ℝ} (hh : 0 < h) :
    ∫ u, |f (u + h) - f u| = h := by
  set A : ℝ := max (|a| + h) (|b|) + 1 with hA
  have hA1 : |a| + h < A := by have := le_max_left (|a| + h) |b|; linarith
  have hA2 : |b| < A := by have := le_max_right (|a| + h) |b|; linarith
  have hfc : ∀ u, |f (u + h) - f u| = f (u + h) - f u := fun u =>
    abs_of_nonneg (sub_nonneg.2 (hf (by linarith)))
  have hcont : ∀ x, IntervalIntegrable f volume x (x + 1) := fun x => hf.intervalIntegrable
  have hsupp : ∀ u, u ∉ Set.Icc (-A) A → |f (u + h) - f u| = 0 := by
    intro u hu
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
    rw [hfc]
    rcases hu with hu | hu
    · rw [hfa (u + h) (by have := neg_abs_le a; have := le_abs_self h; linarith), hfa u (by
        have := neg_abs_le a; linarith)]; ring
    · rw [hfb (u + h) (by have := le_abs_self b; linarith), hfb u (by have := le_abs_self b; linarith)]; ring
  have hA0 : 0 ≤ A := by have := abs_nonneg a; linarith
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-A) A) hsupp,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  simp_rw [hfc]
  have hii : ∀ x y : ℝ, IntervalIntegrable f volume x y := fun x y => hf.intervalIntegrable
  have hmh : Monotone (fun u => f (u + h)) := fun x y hxy => hf (by linarith)
  rw [intervalIntegral.integral_sub hmh.intervalIntegrable (hii _ _),
    intervalIntegral.integral_comp_add_right (fun u => f u) h]
  have s1 := intervalIntegral.integral_add_adjacent_intervals (hii (-A) (-A + h)) (hii (-A + h) (A + h))
  have s2 := intervalIntegral.integral_add_adjacent_intervals (hii (-A) A) (hii A (A + h))
  have z1 : ∫ x in (-A)..(-A + h), f x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun x hx => by
      rw [Set.uIcc_of_le (by linarith)] at hx
      exact hfa x (by have := neg_abs_le a; have := hx.2; have := le_abs_self h; linarith))]
    simp
  have z2 : ∫ x in A..(A + h), f x = h := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) (fun x hx => by
      rw [Set.uIcc_of_le (by linarith)] at hx
      exact hfb x (by have := le_abs_self b; have := hx.1; linarith))]
    simp
  have e : (-A + h) + 0 = -A + h := by ring
  linarith

end DigitSums.H1.SH.R1Half

#print axioms DigitSums.H1.SH.R1Half.mono_tv
