import DigitSums.H1.D1220.B3PCFArc

/-!
# D1220 / (b3): PCF-2 (mass of a bounded-slope sawtooth)

`g(t) = e(w (t mod D)/D)`, `|w| ≤ 1`: `Σ_{h<D} |ĝ(h)| ≤ 3 + 2 log D`.
-/

namespace D1220.B3

open scoped BigOperators Classical
open Finset

theorem int_dist_ge (D h : ℕ) (hh : h < D) (k : ℤ) :
    ((min h (D - h) : ℕ) : ℝ) ≤ |(h : ℝ) + D * k| := by
  have m1 : ((min h (D - h) : ℕ) : ℝ) ≤ h := by exact_mod_cast Nat.min_le_left _ _
  have m2 : ((min h (D - h) : ℕ) : ℝ) ≤ (D : ℝ) - h := by
    have : ((min h (D - h) : ℕ) : ℝ) ≤ ((D - h : ℕ) : ℝ) := by exact_mod_cast Nat.min_le_right _ _
    rwa [Nat.cast_sub hh.le] at this
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  by_cases hk : 0 ≤ k
  · have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
    rw [abs_of_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) h])]
    nlinarith
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    rw [abs_of_neg (by nlinarith [(Nat.cast_lt (α := ℝ)).mpr hh])]
    nlinarith

theorem saw_coef_le (D : ℕ) (hD : 0 < D) (w : ℝ) (hw : |w| ≤ 1) (h : ℕ) (hh : h < D) :
    ‖dftCoef D (fun t => ep (w * ((t % D : ℕ) : ℝ) / D)) h‖ ≤
      1 / (max 1 ((min h (D - h) : ℕ) : ℝ)) := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  unfold dftCoef
  have hsum : ∑ t ∈ range D, ep (w * ((t % D : ℕ) : ℝ) / D) * ep (-((h : ℝ) * t / D)) =
      ∑ t ∈ range D, ep (((w - h) / D) * t) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Nat.mod_eq_of_lt (Finset.mem_range.mp ht), ← ep_add]; congr 1; ring
  rw [hsum, norm_mul]
  have hn : ‖(1 / (D : ℂ))‖ = 1 / (D : ℝ) := by simp
  rw [hn]
  obtain ⟨g1, g2⟩ := geom_sum_ep ((w - h) / D) D
  set S := ‖∑ t ∈ range D, ep (((w - h) / D) * t)‖ with hS
  have hS0 : 0 ≤ S := norm_nonneg _
  have hb1 : 1 / (D : ℝ) * S ≤ 1 := by
    rw [one_div_mul_eq_div, div_le_one hDpos]; exact_mod_cast g2
  have hmax : 1 ≤ max 1 ((min h (D - h) : ℕ) : ℝ) := le_max_left _ _
  by_cases hm : ((min h (D - h) : ℕ) : ℝ) ≤ 1
  · rw [max_eq_left hm, div_one]; exact hb1
  · push_neg at hm
    rw [max_eq_right hm.le]
    have hmpos : 0 < ((min h (D - h) : ℕ) : ℝ) := by linarith
    -- lower bound for d1
    have hd : ((min h (D - h) : ℕ) : ℝ) - 1 ≤ (D : ℝ) * d1 ((w - h) / D) := by
      unfold d1
      set k := round ((w - h) / D)
      have e : (D : ℝ) * |(w - h) / D - k| = |w - (h + D * k)| := by
        rw [show w - (h + D * k) = D * ((w - h) / D - k) by field_simp; ring, abs_mul, abs_of_pos hDpos]
      rw [e]
      have := int_dist_ge D h hh k
      have h3 : |(h : ℝ) + D * k| ≤ |w - (h + D * k)| + |w| := by
        have := abs_sub_abs_le_abs_sub ((h : ℝ) + D * k) w
        rw [abs_sub_comm] at this
        linarith [abs_sub_comm ((h : ℝ) + D * k) w, abs_sub_comm w ((h : ℝ) + D * k)]
      linarith
    have hm2 : (2 : ℝ) ≤ ((min h (D - h) : ℕ) : ℝ) := by
      have h1 : 1 < min h (D - h) := by exact_mod_cast hm
      exact_mod_cast (by omega : 2 ≤ min h (D - h))
    have hdp : ((min h (D - h) : ℕ) : ℝ) / 2 ≤ (D : ℝ) * d1 ((w - h) / D) := by linarith
    rw [one_div_mul_eq_div, div_le_div_iff₀ hDpos hmpos]
    nlinarith [mul_le_mul_of_nonneg_right hdp hS0, g1]

theorem saw_mass (D : ℕ) (hD : 0 < D) (w : ℝ) (hw : |w| ≤ 1) :
    ∑ h ∈ range D, ‖dftCoef D (fun t => ep (w * ((t % D : ℕ) : ℝ) / D)) h‖ ≤ 3 + 2 * Real.log D := by
  obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  refine (Finset.sum_le_sum fun h hh => saw_coef_le (D' + 1) hD w hw h (Finset.mem_range.mp hh)).trans ?_
  rw [Finset.sum_range_succ']
  have h0 : (1 : ℝ) / max 1 ((min 0 (D' + 1 - 0) : ℕ) : ℝ) = 1 := by simp
  rw [h0]
  have hterm : ∀ h ∈ range D', (1 : ℝ) / max 1 ((min (h + 1) (D' + 1 - (h + 1)) : ℕ) : ℝ) ≤
      1 / ((h : ℝ) + 1) + 1 / (((D' - 1 - h : ℕ) : ℝ) + 1) := by
    intro h hh
    have hh' := Finset.mem_range.mp hh
    have e : D' + 1 - (h + 1) = (D' - 1 - h) + 1 := by omega
    rw [e]
    have hx : (0 : ℝ) < (h : ℝ) + 1 := by positivity
    have hy : (0 : ℝ) < ((D' - 1 - h : ℕ) : ℝ) + 1 := by positivity
    rcases le_total (h + 1) ((D' - 1 - h) + 1) with hle | hle
    · rw [min_eq_left hle]; push_cast
      rw [max_eq_right (by linarith)]
      have : (0:ℝ) < 1 / (((D' - 1 - h : ℕ) : ℝ) + 1) := by positivity
      linarith
    · rw [min_eq_right hle]; push_cast
      rw [max_eq_right (by linarith)]
      have : (0:ℝ) < 1 / ((h : ℝ) + 1) := by positivity
      linarith
  have hsum := Finset.sum_le_sum hterm
  have hrefl : ∑ h ∈ range D', 1 / (((D' - 1 - h : ℕ) : ℝ) + 1) =
      ∑ h ∈ range D', 1 / ((h : ℝ) + 1) :=
    Finset.sum_range_reflect (fun h => 1 / ((h : ℝ) + 1)) D'
  rw [Finset.sum_add_distrib, hrefl] at hsum
  have h1 := harm_real D'
  have hlog : Real.log D' ≤ Real.log ((D' + 1 : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos D' with h0 | h0
    · subst h0; simp
    · exact Real.log_le_log (by exact_mod_cast h0) (by push_cast; linarith)
  linarith

end D1220.B3
