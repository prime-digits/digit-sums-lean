import DigitSums.H1.D1220.B3PCFFejA

/-!
# D1220 / (b3): PCF-3 (discrete Fejér mean), part B: normalization, `|F| ≤ 1`, error off the jumps

`fej_norm_le`: `‖F(m)‖ ≤ 1` when `‖a‖ ≤ 1`.
`fej_error`: if `‖a(m+s) - a(m)‖ ≤ η` whenever the circle distance `d1(s/T) < δ`, then
`‖F(m) - a(m)‖ ≤ η + 2/(N δ)`.
-/

namespace D1220.B3

open scoped BigOperators Classical
open Finset

theorem Kf_sum (T N : ℕ) (hT : 0 < T) (hN : 1 ≤ N) (hNT : N ≤ T) :
    ∑ s ∈ range T, Kf T N s = T := by
  have hNR : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hsq : ∀ s : ℕ, (Kf T N s : ℂ) * N =
      ∑ h ∈ Finset.Icc (-(N : ℤ)) N, (((N : ℤ) - |h| : ℤ) : ℂ) * ep ((-(s : ℝ) / T) * h) := by
    intro s
    unfold Kf
    have := norm_sq_sum_ep N (-(s : ℝ) / T)
    have key : ((‖∑ k ∈ range N, ep ((-(s : ℝ) / T) * k)‖ ^ 2 / N : ℝ) : ℂ) * N =
        ((‖∑ k ∈ range N, ep ((-(s : ℝ) / T) * k)‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; field_simp
    rw [key, this]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [zsmul_eq_mul]
  have h1 : ((∑ s ∈ range T, Kf T N s : ℝ) : ℂ) * N = (T : ℂ) * N := by
    push_cast
    rw [Finset.sum_mul, Finset.sum_congr rfl fun s _ => hsq s, Finset.sum_comm]
    have hh : ∀ h ∈ Finset.Icc (-(N : ℤ)) N,
        ∑ s ∈ range T, (((N : ℤ) - |h| : ℤ) : ℂ) * ep ((-(s : ℝ) / T) * h) =
        if h = 0 then (N : ℂ) * T else 0 := by
      intro h hmem
      have hmem' := Finset.mem_Icc.mp hmem
      rw [← Finset.mul_sum]
      have e : ∀ s ∈ range T, ep ((-(s : ℝ) / T) * h) = ep ((s : ℝ) * ((-h : ℤ) : ℝ) / T) := by
        intro s _; congr 1; push_cast; ring
      rw [Finset.sum_congr rfl e, dft_orth T hT (-h)]
      by_cases h0 : h = 0
      · subst h0; simp
      · rw [if_neg h0]
        by_cases hd : (T : ℤ) ∣ -h
        · have hd' : (T : ℤ) ∣ h := (dvd_neg).mp hd
          have h1 := Int.le_of_dvd (abs_pos.2 h0) ((dvd_abs _ _).2 hd')
          have hTle : (N : ℤ) ≤ T := by exact_mod_cast hNT
          have hle : |h| ≤ N := abs_le.2 ⟨by omega, by omega⟩
          have hW : ((N : ℤ) - |h|) = 0 := by omega
          rw [hW]; simp
        · rw [if_neg hd]; simp
    rw [Finset.sum_congr rfl hh, Finset.sum_ite_eq' (Finset.Icc (-(N : ℤ)) N) 0]
    rw [if_pos (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
    ring
  have h2 : ((∑ s ∈ range T, Kf T N s : ℝ) : ℂ) = T := by
    have := mul_right_cancel₀ hNR h1
    exact_mod_cast this
  exact_mod_cast h2

theorem fej_norm_le (T N : ℕ) (hT : 0 < T) (hN : 1 ≤ N) (hNT : N ≤ T) (a : ℕ → ℂ)
    (ha : ∀ t, a (t + T) = a t) (hab : ∀ t, ‖a t‖ ≤ 1) (m : ℕ) :
    ‖evalT (fejList T N a) m‖ ≤ 1 := by
  rw [evalT_fejList T N hT a ha m, norm_mul]
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hn : ‖(1 / (T : ℂ))‖ = 1 / (T : ℝ) := by simp
  rw [hn]
  have : ‖∑ s ∈ range T, a (m + s) * (Kf T N s : ℂ)‖ ≤ T := by
    calc _ ≤ ∑ s ∈ range T, ‖a (m + s) * (Kf T N s : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ s ∈ range T, Kf T N s := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Kf_nonneg T N s)]
        calc ‖a (m + s)‖ * Kf T N s ≤ 1 * Kf T N s :=
              mul_le_mul_of_nonneg_right (hab _) (Kf_nonneg T N s)
          _ = _ := one_mul _
      _ = T := Kf_sum T N hT hN hNT
  calc 1 / (T : ℝ) * _ ≤ 1 / (T : ℝ) * T := mul_le_mul_of_nonneg_left this (by positivity)
    _ = 1 := by field_simp

end D1220.B3
