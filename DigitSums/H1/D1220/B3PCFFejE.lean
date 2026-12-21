import DigitSums.H1.D1220.B3PCFFejD

/-!
# D1220 / (b3): PCF-3 (discrete Fejér mean), part E: `ℓ¹` mass `≤ A (3 + 2 log N)`

If `‖dftCoef T a h‖ ≤ A / max 1 (min h (T-h))` for all `h < T` and `2N ≤ T`, then `massT (fejList T N a) ≤ A (3 + 2 log N)`.
-/

namespace D1220.B3

open scoped BigOperators Classical
open Finset

theorem coefZ_eq_dftCoef (T : ℕ) (hT : 0 < T) (a : ℕ → ℂ) (c : ℤ) :
    coefZ T a c = dftCoef T a (c % (T : ℤ)).toNat := by
  have hTZ : (0 : ℤ) < T := by exact_mod_cast hT
  have h0 : 0 ≤ c % (T : ℤ) := Int.emod_nonneg _ hTZ.ne'
  have hc : ((c % (T : ℤ)).toNat : ℝ) = ((c % (T : ℤ) : ℤ) : ℝ) := by
    have : (((c % (T : ℤ)).toNat : ℤ)) = c % (T : ℤ) := Int.toNat_of_nonneg h0
    exact_mod_cast this
  have hcd : (c : ℝ) = ((c % (T : ℤ) : ℤ) : ℝ) + (T : ℝ) * ((c / (T : ℤ) : ℤ) : ℝ) := by
    have := Int.emod_add_mul_ediv c (T : ℤ)
    exact_mod_cast this.symm
  have hTR : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have key : ∀ t : ℕ, ep (-((c : ℝ) * t / T)) = ep (-((((c % (T : ℤ)).toNat : ℕ) : ℝ) * t / T)) := by
    intro t
    have : -((c : ℝ) * t / T) = -((((c % (T : ℤ)).toNat : ℕ) : ℝ) * t / T) +
        (((-((c / (T : ℤ)) * t) : ℤ)) : ℝ) := by
      rw [hc]
      have e2 : (((-((c / (T : ℤ)) * t) : ℤ)) : ℝ) = -(((c / (T : ℤ) : ℤ) : ℝ) * t) := by push_cast; ring
      rw [e2, hcd]; field_simp; ring
    rw [this, ep_add, ep_int, mul_one]
  unfold coefZ dftCoef
  refine congrArg (fun z => 1 / (T : ℂ) * z) (Finset.sum_congr rfl fun t _ => ?_)
  rw [key t]

theorem step_coef_le {ι : Type*} (S : Finset ι) (D : ℕ) (hD : 0 < D) (c : ι → ℂ) (a L : ι → ℕ)
    (haL : ∀ s ∈ S, a s + L s ≤ D) (h : ℕ) (hh : h < D) :
    ‖dftCoef D (fun t => ∑ s ∈ S, c s *
        (if a s ≤ t % D ∧ t % D < a s + L s then (1 : ℂ) else 0)) h‖ ≤
      (∑ s ∈ S, ‖c s‖) * (1 / max 1 ((min h (D - h) : ℕ) : ℝ)) := by
  simp only [dftCoef_sum]
  have hb : ∀ s ∈ S, ‖dftCoef D (fun t => if a s ≤ t % D ∧ t % D < a s + L s then (1 : ℂ) else 0) h‖ ≤
      1 / max 1 ((min h (D - h) : ℕ) : ℝ) := by
    intro s hs
    refine (arc_coef_le D (a s) (L s) hD (haL s hs) h hh).trans ?_
    by_cases h0 : h = 0
    · simp [h0]
    · rw [if_neg h0]
      have hm : (1 : ℝ) ≤ ((min h (D - h) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ min h (D - h))
      rw [max_eq_right hm]
      rw [div_le_div_iff₀ (by positivity) (by linarith)]; linarith
  calc ‖∑ s ∈ S, c s * dftCoef D (fun t => if a s ≤ t % D ∧ t % D < a s + L s then (1 : ℂ) else 0) h‖
      ≤ ∑ s ∈ S, ‖c s‖ * ‖dftCoef D (fun t => if a s ≤ t % D ∧ t % D < a s + L s then (1 : ℂ) else 0) h‖ :=
        (norm_sum_le _ _).trans (by simp only [norm_mul]; exact le_rfl)
    _ ≤ ∑ s ∈ S, ‖c s‖ * (1 / max 1 ((min h (D - h) : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hb s hs) (norm_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

theorem sum_Icc_natAbs (F : ℕ → ℝ) (hF : ∀ j, 0 ≤ F j) (N : ℕ) :
    ∑ c ∈ Finset.Icc (-(N : ℤ)) N, F c.natAbs = F 0 + 2 * ∑ j ∈ range N, F (j + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hset : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert (-((N + 1 : ℕ) : ℤ)) (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) N)) := by
      ext c; simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega
    rw [hset, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; push_cast; omega), ih, Finset.sum_range_succ]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    ring

theorem fej_mass_le (T N : ℕ) (hT : 0 < T) (hN : 1 ≤ N) (h2N : 2 * N ≤ T) (a : ℕ → ℂ) (A : ℝ)
    (hA : ∀ h < T, ‖dftCoef T a h‖ ≤ A / max 1 ((min h (T - h) : ℕ) : ℝ)) :
    massT (fejList T N a) ≤ A * (3 + 2 * Real.log N) := by
  have hA0 : 0 ≤ A := by
    have := hA 0 hT
    simp at this
    exact le_trans (norm_nonneg _) this
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  unfold massT fejList
  rw [List.map_map]
  have hmap := Finset.sum_map_toList (Finset.Icc (-(N : ℤ)) N)
    ((fun p : ℂ × ℝ => ‖p.1‖) ∘ fun c : ℤ =>
      ((((N : ℤ) - |c| : ℤ) : ℂ) / (N : ℂ) * coefZ T a c, (c : ℝ) / T))
  rw [hmap]
  show ∑ c ∈ Finset.Icc (-(N : ℤ)) N, ‖(((N : ℤ) - |c| : ℤ) : ℂ) / (N : ℂ) * coefZ T a c‖ ≤ _
  have hpt : ∀ c ∈ Finset.Icc (-(N : ℤ)) N,
      ‖(((N : ℤ) - |c| : ℤ) : ℂ) / (N : ℂ) * coefZ T a c‖ ≤ A / max 1 ((c.natAbs : ℕ) : ℝ) := by
    intro c hc
    have hc' := Finset.mem_Icc.mp hc
    rw [norm_mul]
    have hw : ‖(((N : ℤ) - |c| : ℤ) : ℂ) / (N : ℂ)‖ ≤ 1 := by
      rw [norm_div]
      have h1 : (((N : ℤ) - |c| : ℤ) : ℂ) = ((((N : ℤ) - |c| : ℤ) : ℝ) : ℂ) := (Complex.ofReal_intCast _).symm
      have hnn : (0 : ℤ) ≤ (N : ℤ) - |c| := by have := abs_le.2 hc'; omega
      rw [h1, Complex.norm_real, Complex.norm_natCast, Real.norm_of_nonneg (by exact_mod_cast hnn),
        div_le_one hNR]
      have : ((N : ℤ) - |c| : ℤ) ≤ N := by have := abs_nonneg c; omega
      exact_mod_cast this
    rw [coefZ_eq_dftCoef T hT a c]
    set h := (c % (T : ℤ)).toNat with hh
    have hhT : h < T := by
      have := Int.emod_lt_of_pos c (show (0 : ℤ) < T by exact_mod_cast hT)
      omega
    have hmin : min h (T - h) = c.natAbs := by
      by_cases hc0 : 0 ≤ c
      · have : c % (T : ℤ) = c := Int.emod_eq_of_lt hc0 (by omega)
        rw [hh, this]; omega
      · have : c % (T : ℤ) = c + T := by
          have : (c + T) % (T : ℤ) = c + T := Int.emod_eq_of_lt (by omega) (by omega)
          rw [← this, Int.add_emod_right]
        rw [hh, this]; omega
    have := hA h hhT
    rw [hmin] at this
    calc ‖(((N : ℤ) - |c| : ℤ) : ℂ) / (N : ℂ)‖ * ‖dftCoef T a h‖ ≤ 1 * ‖dftCoef T a h‖ :=
          mul_le_mul_of_nonneg_right hw (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact this
  refine (Finset.sum_le_sum hpt).trans ?_
  have := sum_Icc_natAbs (fun j => A / max 1 ((j : ℕ) : ℝ)) (fun j => by positivity) N
  rw [this]
  have h0 : A / max 1 (((0 : ℕ) : ℝ)) = A := by simp
  have hs : ∀ j ∈ range N, A / max 1 (((j + 1 : ℕ) : ℝ)) = A * (1 / ((j : ℝ) + 1)) := by
    intro j _
    rw [max_eq_right (by push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])]
    push_cast; ring
  simp only [h0]
  rw [Finset.sum_congr rfl hs, ← Finset.mul_sum]
  have hh := harm_real N
  nlinarith [mul_le_mul_of_nonneg_left hh hA0]

end D1220.B3
