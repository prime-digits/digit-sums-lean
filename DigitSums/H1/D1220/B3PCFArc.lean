import DigitSums.H1.D1220.B3PCFDft

/-!
# D1220 / (b3): PCF-2 (mass), `ℓ¹` norm of the DFT of an arc indicator on `ℤ/D`

`arc_mass`: for `g(t) = 1_{a ≤ t mod D < a+L}`, `Σ_{h<D} |ĝ(h)| ≤ 2 + log D`.
-/

namespace D1220.B3

open scoped BigOperators Classical
open Finset

/-- `D · d1(h/D) ≥ min(h, D-h)` for `1 ≤ h < D`. -/
theorem d1_frac_ge (D h : ℕ) (h1 : 1 ≤ h) (h2 : h < D) :
    (min h (D - h) : ℕ) ≤ (D : ℝ) * d1 ((h : ℝ) / D) := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hx0 : 0 < (h : ℝ) / D := by positivity
  have hx1 : (h : ℝ) / D < 1 := by rw [div_lt_one hDpos]; exact_mod_cast h2
  set k := round ((h : ℝ) / D) with hk
  have hk1 : |(h : ℝ) / D - k| ≤ 1 / 2 := abs_sub_round _
  have hk2 := abs_le.mp hk1
  have hk01 : k = 0 ∨ k = 1 := by
    have a1 : (k : ℝ) < 3 / 2 := by linarith [hk2.1]
    have a2 : (-1 / 2 : ℝ) < k := by linarith [hk2.2]
    have b1 : k < 2 := by
      have : (k : ℝ) < 2 := by linarith
      exact_mod_cast this
    have b2 : -1 < k := by
      have : (-1 : ℝ) < k := by linarith
      exact_mod_cast this
    omega
  unfold d1
  rw [← hk]
  have hDd : (D : ℝ) * |(h : ℝ) / D - k| = |(h : ℝ) - D * k| := by
    rw [show (h : ℝ) - D * k = D * ((h : ℝ) / D - k) by field_simp, abs_mul, abs_of_pos hDpos]
  rw [hDd]
  rcases hk01 with hk0 | hk0 <;> rw [hk0]
  · simp only [Int.cast_zero, mul_zero, sub_zero]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast Nat.min_le_left _ _
  · simp only [Int.cast_one, mul_one]
    have : (h : ℝ) - D = -((D - h : ℕ) : ℝ) := by
      rw [Nat.cast_sub h2.le]; ring
    rw [this, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast Nat.min_le_right _ _

theorem arc_coef_le (D a L : ℕ) (hD : 0 < D) (haL : a + L ≤ D) (h : ℕ) (hh : h < D) :
    ‖dftCoef D (fun t => if a ≤ t % D ∧ t % D < a + L then (1 : ℂ) else 0) h‖ ≤
      if h = 0 then 1 else 1 / (2 * ((min h (D - h) : ℕ) : ℝ)) := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  unfold dftCoef
  have hsum : ∑ t ∈ range D, (fun t => if a ≤ t % D ∧ t % D < a + L then (1 : ℂ) else 0) t *
        ep (-((h : ℝ) * t / D)) = ep (-((h : ℝ) * a / D)) * ∑ s ∈ range L, ep ((-(h : ℝ) / D) * s) := by
    have e1 : ∑ t ∈ range D, (fun t => if a ≤ t % D ∧ t % D < a + L then (1 : ℂ) else 0) t *
        ep (-((h : ℝ) * t / D)) = ∑ t ∈ Ico a (a + L), ep (-((h : ℝ) * t / D)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (range D) (fun t => a ≤ t ∧ t < a + L)]
      have hf : (range D).filter (fun t => a ≤ t ∧ t < a + L) = Ico a (a + L) := by
        ext t; simp only [mem_filter, mem_range, mem_Ico]; constructor
        · rintro ⟨_, h2⟩; exact h2
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h1, h2⟩
      rw [hf]
      have z : ∑ t ∈ (range D).filter (fun t => ¬ (a ≤ t ∧ t < a + L)),
          (fun t => if a ≤ t % D ∧ t % D < a + L then (1 : ℂ) else 0) t * ep (-((h : ℝ) * t / D)) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        simp only [mem_filter, mem_range] at ht
        simp [Nat.mod_eq_of_lt ht.1, ht.2]
      rw [z, add_zero]
      refine Finset.sum_congr rfl fun t ht => ?_
      simp only [mem_Ico] at ht
      have : t % D = t := Nat.mod_eq_of_lt (by omega)
      simp [this, ht.1, ht.2]
    rw [e1, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    simp only [add_tsub_cancel_left]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← ep_add]; congr 1; push_cast; ring
  rw [hsum, norm_mul, norm_mul, norm_ep, one_mul]
  have hn : ‖(1 / (D : ℂ))‖ = 1 / (D : ℝ) := by simp [norm_div]
  rw [hn]
  obtain ⟨g1, g2⟩ := geom_sum_ep (-(h : ℝ) / D) L
  by_cases h0 : h = 0
  · subst h0
    simp only [if_true]
    calc 1 / (D : ℝ) * ‖∑ s ∈ range L, ep (-((0 : ℕ) : ℝ) / D * s)‖ ≤ 1 / (D : ℝ) * L := by
          gcongr
      _ ≤ 1 := by
          rw [one_div_mul_eq_div, div_le_one hDpos]; exact_mod_cast (by omega : L ≤ D)
  · rw [if_neg h0]
    have h1 : 1 ≤ h := Nat.one_le_iff_ne_zero.mpr h0
    have hd := d1_frac_ge D h h1 hh
    have hneg : d1 (-(h : ℝ) / D) = d1 ((h : ℝ) / D) := by
      rw [neg_div]; exact d1_neg _
    rw [hneg] at g1
    set m : ℝ := ((min h (D - h) : ℕ) : ℝ) with hm
    have hmpos : 0 < m := by
      rw [hm]; exact_mod_cast (by omega : 0 < min h (D - h))
    rw [one_div_mul_eq_div, div_le_div_iff₀ hDpos (by positivity)]
    have := mul_le_mul_of_nonneg_right hd (norm_nonneg (∑ s ∈ range L, ep (-(h : ℝ) / D * s)))
    nlinarith [this, g1]

theorem harm_real (n : ℕ) : (∑ i ∈ range n, 1 / ((i : ℝ) + 1)) ≤ 1 + Real.log n := by
  have := harmonic_le_one_add_log n
  have h2 : ((harmonic n : ℚ) : ℝ) = ∑ i ∈ range n, 1 / ((i : ℝ) + 1) := by
    simp [harmonic]
  rw [← h2]; exact_mod_cast this

/-- **PCF-2 (mass of an arc).** `Σ_{h<D} |ĝ(h)| ≤ 2 + log D` for `g = 1_{a ≤ t mod D < a+L}`. -/
theorem arc_mass (D a L : ℕ) (hD : 0 < D) (haL : a + L ≤ D) :
    ∑ h ∈ range D, ‖dftCoef D (fun t => if a ≤ t % D ∧ t % D < a + L then (1 : ℂ) else 0) h‖
      ≤ 2 + Real.log D := by
  obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  have hb : ∀ h ∈ range (D' + 1), ‖dftCoef (D' + 1) (fun t => if a ≤ t % (D' + 1) ∧ t % (D' + 1) < a + L then (1 : ℂ) else 0) h‖ ≤
      (if h = 0 then 1 else 1 / (2 * ((min h (D' + 1 - h) : ℕ) : ℝ))) := fun h hh =>
    arc_coef_le (D' + 1) a L hD haL h (Finset.mem_range.mp hh)
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_range_succ']
  simp only [if_true, Nat.succ_ne_zero, if_false]
  have hterm : ∀ h ∈ range D', (1 : ℝ) / (2 * ((min (h + 1) (D' + 1 - (h + 1)) : ℕ) : ℝ)) ≤
      1 / (2 * ((h : ℝ) + 1)) + 1 / (2 * (((D' - 1 - h : ℕ) : ℝ) + 1)) := by
    intro h hh
    have hh' := Finset.mem_range.mp hh
    have e : D' + 1 - (h + 1) = (D' - 1 - h) + 1 := by omega
    rw [e]
    have hx : (0 : ℝ) < (h : ℝ) + 1 := by positivity
    have hy : (0 : ℝ) < ((D' - 1 - h : ℕ) : ℝ) + 1 := by positivity
    rcases le_total (h + 1) ((D' - 1 - h) + 1) with hle | hle
    · rw [min_eq_left hle]; push_cast
      have : (0:ℝ) < 1 / (2 * (((D' - 1 - h : ℕ) : ℝ) + 1)) := by positivity
      linarith
    · rw [min_eq_right hle]; push_cast
      have : (0:ℝ) < 1 / (2 * ((h : ℝ) + 1)) := by positivity
      linarith
  have hsum := Finset.sum_le_sum hterm
  have hrefl : ∑ h ∈ range D', 1 / (2 * (((D' - 1 - h : ℕ) : ℝ) + 1)) =
      ∑ h ∈ range D', 1 / (2 * ((h : ℝ) + 1)) :=
    Finset.sum_range_reflect (fun h => 1 / (2 * ((h : ℝ) + 1))) D'
  rw [Finset.sum_add_distrib, hrefl] at hsum
  have hH : ∑ h ∈ range D', 1 / (2 * ((h : ℝ) + 1)) = (∑ h ∈ range D', 1 / ((h : ℝ) + 1)) / 2 := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun h _ => ?_
    field_simp
  rw [hH] at hsum
  have h1 := harm_real D'
  have hlog : Real.log D' ≤ Real.log ((D' + 1 : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos D' with h0 | h0
    · subst h0; simp
    · exact Real.log_le_log (by exact_mod_cast h0) (by push_cast; linarith)
  linarith

theorem dftCoef_sum {ι : Type*} (S : Finset ι) (D : ℕ) (c : ι → ℂ) (g : ι → ℕ → ℂ) (h : ℕ) :
    dftCoef D (fun t => ∑ s ∈ S, c s * g s t) h = ∑ s ∈ S, c s * dftCoef D (g s) h := by
  unfold dftCoef
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  ring

/-- **PCF-2 (mass of a step function).** A `D`-periodic function that is a combination
`Σ_s c_s 1_{arc_s}` of arc indicators (`a_s + L_s ≤ D`) has `Σ_h |ĝ(h)| ≤ (Σ_s |c_s|)(2 + log D)`. -/
theorem step_mass {ι : Type*} (S : Finset ι) (D : ℕ) (hD : 0 < D) (c : ι → ℂ) (a L : ι → ℕ)
    (haL : ∀ s ∈ S, a s + L s ≤ D) :
    ∑ h ∈ range D, ‖dftCoef D (fun t => ∑ s ∈ S, c s *
        (if a s ≤ t % D ∧ t % D < a s + L s then (1 : ℂ) else 0)) h‖ ≤
      (∑ s ∈ S, ‖c s‖) * (2 + Real.log D) := by
  simp only [dftCoef_sum]
  calc ∑ h ∈ range D, ‖∑ s ∈ S, c s * dftCoef D (fun t => if a s ≤ t % D ∧ t % D < a s + L s then (1 : ℂ) else 0) h‖
      ≤ ∑ h ∈ range D, ∑ s ∈ S, ‖c s‖ * ‖dftCoef D (fun t => if a s ≤ t % D ∧ t % D < a s + L s then (1 : ℂ) else 0) h‖ :=
        Finset.sum_le_sum fun h _ => (norm_sum_le _ _).trans (by simp only [norm_mul]; exact le_rfl)
    _ = ∑ s ∈ S, ‖c s‖ * ∑ h ∈ range D, ‖dftCoef D (fun t => if a s ≤ t % D ∧ t % D < a s + L s then (1 : ℂ) else 0) h‖ := by
        rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ ∑ s ∈ S, ‖c s‖ * (2 + Real.log D) :=
        Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (arc_mass D (a s) (L s) hD (haL s hs)) (norm_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

end D1220.B3

