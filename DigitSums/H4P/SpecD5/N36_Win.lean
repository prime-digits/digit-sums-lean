import Mathlib

/-!
# N3.6 part 9: from windows to an integral
`Σ_{m∈[a,b)} W_m ≤ 2 ∫_a^b g` whenever `W_m ≤ g(y)` for all `y ∈ [m+1/4, m+3/4]`, `g ≥ 0`.
-/

open MeasureTheory Finset intervalIntegral

namespace N36

theorem sum_windows_le_integral (W : ℕ → ℝ) (g : ℝ → ℝ) (a b : ℕ) (hab : a ≤ b)
    (hg0 : ∀ y, 0 ≤ g y) (hgi : IntervalIntegrable g volume (a : ℝ) (b : ℝ))
    (hW : ∀ m ∈ Finset.Ico a b, ∀ y ∈ Set.Icc ((m : ℝ) + 1 / 4) ((m : ℝ) + 3 / 4), W m ≤ g y) :
    ∑ m ∈ Finset.Ico a b, W m ≤ 2 * ∫ y in (a : ℝ)..(b : ℝ), g y := by
  have hint : ∀ k ∈ Set.Ico a b, IntervalIntegrable g volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    intro k hk
    have hk' : a ≤ k ∧ k < b := hk
    refine hgi.mono_set ?_
    rw [Set.uIcc_of_le (by push_cast; linarith : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ)),
      Set.uIcc_of_le (by exact_mod_cast hab : (a : ℝ) ≤ b)]
    intro y hy
    constructor
    · have : (a : ℝ) ≤ k := by exact_mod_cast hk'.1
      linarith [hy.1]
    · have : ((k + 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast hk'.2
      linarith [hy.2]
  rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun k : ℕ => (k : ℝ)) hab hint,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have hm' := hint m (Finset.mem_Ico.mp hm)
  have hsub : IntervalIntegrable g volume ((m : ℝ) + 1 / 4) ((m : ℝ) + 3 / 4) := by
    refine hm'.mono_set ?_
    rw [Set.uIcc_of_le (by push_cast; linarith : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ)),
      Set.uIcc_of_le (by linarith : (m : ℝ) + 1 / 4 ≤ (m : ℝ) + 3 / 4)]
    intro y hy; constructor <;> push_cast <;> linarith [hy.1, hy.2]
  have h1 : ∫ y in ((m : ℝ) + 1 / 4)..((m : ℝ) + 3 / 4), W m ≤
      ∫ y in ((m : ℝ) + 1 / 4)..((m : ℝ) + 3 / 4), g y :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hsub
      (fun y hy => hW m hm y hy)
  have h2 : ∫ y in ((m : ℝ) + 1 / 4)..((m : ℝ) + 3 / 4), g y ≤ ∫ y in (m : ℝ)..((m + 1 : ℕ) : ℝ), g y := by
    refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by push_cast; linarith)
      (Filter.Eventually.of_forall hg0) hm'
  have h3 : ∫ y in ((m : ℝ) + 1 / 4)..((m : ℝ) + 3 / 4), W m = W m / 2 := by
    rw [intervalIntegral.integral_const]; simp; ring
  linarith

end N36
