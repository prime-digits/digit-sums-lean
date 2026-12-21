import Mathlib
import DigitSums.H4.Q13261.FKKernel

/-!
# Q13313 / FKFejer: the Fejér identity `∑_{|h|<H} (H-|h|) ee(h y) = ‖Dir H y‖²`.
-/

namespace Q13313

open Finset Complex

/-- the double sum, regrouped by the difference `k - l` -/
lemma double_sum (g : ℤ → ℂ) (H : ℕ) :
    ∑ k ∈ range H, ∑ l ∈ range H, g ((k : ℤ) - l) =
      (H : ℂ) * g 0 + ∑ n ∈ range H, ((H : ℂ) - 1 - n) * (g ((n : ℤ) + 1) + g (-((n : ℤ) + 1))) := by
  induction H with
  | zero => simp
  | succ H ih =>
    have e1 : ∑ k ∈ range (H + 1), ∑ l ∈ range (H + 1), g ((k : ℤ) - l) =
        ∑ k ∈ range H, ∑ l ∈ range H, g ((k : ℤ) - l) + ∑ k ∈ range H, g ((k : ℤ) - H)
          + ∑ l ∈ range H, g ((H : ℤ) - l) + g 0 := by
      rw [sum_range_succ]
      simp_rw [sum_range_succ]
      rw [sum_add_distrib]
      simp
      ring
    have r1 : ∑ k ∈ range H, g ((k : ℤ) - H) = ∑ n ∈ range H, g (-((n : ℤ) + 1)) := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.mp hk
      congr 1
      have : ((H - 1 - k : ℕ) : ℤ) = (H : ℤ) - 1 - k := by omega
      rw [this]; ring
    have r2 : ∑ l ∈ range H, g ((H : ℤ) - l) = ∑ n ∈ range H, g ((n : ℤ) + 1) := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.mp hk
      congr 1
      have : ((H - 1 - k : ℕ) : ℤ) = (H : ℤ) - 1 - k := by omega
      rw [this]; ring
    rw [e1, ih, r1, r2, sum_range_succ (fun n => (((H + 1 : ℕ) : ℂ) - 1 - n) * _)]
    have : ∑ n ∈ range H, (((H + 1 : ℕ) : ℂ) - 1 - n) * (g ((n : ℤ) + 1) + g (-((n : ℤ) + 1))) =
        ∑ n ∈ range H, ((H : ℂ) - 1 - n) * (g ((n : ℤ) + 1) + g (-((n : ℤ) + 1))) +
        ∑ n ∈ range H, (g ((n : ℤ) + 1) + g (-((n : ℤ) + 1))) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun n _ => ?_
      push_cast; ring
    rw [this, sum_add_distrib]
    push_cast
    simp
    ring

lemma symsum (F : ℤ → ℂ) (N : ℕ) :
    ∑ h ∈ Icc (-(N : ℤ)) N, F h = F 0 + ∑ n ∈ range N, (F ((n : ℤ) + 1) + F (-((n : ℤ) + 1))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have : Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert (-((N : ℤ) + 1)) (insert ((N : ℤ) + 1) (Icc (-(N : ℤ)) N)) := by
      ext z; simp only [mem_Icc, mem_insert]; push_cast; omega
    rw [this, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega), ih, sum_range_succ]
    push_cast
    ring

lemma Ioo_sum (g : ℤ → ℂ) (H : ℕ) :
    ∑ h ∈ Ioo (-(H : ℤ)) H, ((H : ℂ) - ((|h| : ℤ) : ℂ)) * g h =
      (H : ℂ) * g 0 + ∑ n ∈ range H, ((H : ℂ) - 1 - n) * (g ((n : ℤ) + 1) + g (-((n : ℤ) + 1))) := by
  rcases H with _ | H
  · simp
  · have hI : Ioo (-((H + 1 : ℕ) : ℤ)) ((H + 1 : ℕ) : ℤ) = Icc (-(H : ℤ)) H := by
      ext z; simp only [mem_Ioo, mem_Icc]; push_cast; omega
    rw [hI, symsum (fun h => ((((H + 1 : ℕ) : ℂ)) - ((|h| : ℤ) : ℂ)) * g h) H, sum_range_succ]
    have h0 : ((H + 1 : ℕ) : ℂ) - ((|(0 : ℤ)| : ℤ) : ℂ) = ((H + 1 : ℕ) : ℂ) := by simp
    simp only [h0]
    have hlast : (((H + 1 : ℕ) : ℂ) - 1 - (H : ℕ)) = 0 := by push_cast; ring
    rw [hlast, zero_mul, add_zero]
    congr 1
    refine sum_congr rfl fun n hn => ?_
    have hn' := mem_range.mp hn
    have a1 : ((|((n : ℤ) + 1)| : ℤ) : ℂ) = (n : ℂ) + 1 := by
      rw [abs_of_nonneg (by omega)]; push_cast; ring
    have a2 : ((|(-((n : ℤ) + 1))| : ℤ) : ℂ) = (n : ℂ) + 1 := by
      rw [abs_neg, abs_of_nonneg (by omega)]; push_cast; ring
    rw [a1, a2]
    push_cast; ring

/-- Fejér identity. -/
theorem fejer_identity (H : ℕ) (y : ℝ) :
    ∑ h ∈ Ioo (-(H : ℤ)) H, ((H : ℂ) - ((|h| : ℤ) : ℂ)) * ee ((h : ℝ) * y) = ((‖Dir H y‖ ^ 2 : ℝ) : ℂ) := by
  rw [Ioo_sum (fun h => ee ((h : ℝ) * y)) H, ← double_sum (fun h => ee ((h : ℝ) * y)) H]
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  unfold Dir
  rw [map_sum, sum_mul_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [← ee_sub]
  congr 1
  push_cast; ring

end Q13313
