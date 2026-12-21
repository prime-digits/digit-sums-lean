import DigitSums.H1.D1220.B3PCFFejC

/-!
# D1220 / (b3): PCF-3 (discrete Fejér mean), part D: `fej_error`

`‖F(m) - a(m)‖ ≤ η + 2/(N δ)` whenever `‖a(m+s) - a(m)‖ ≤ η` for all `s < T` with circle distance
`d1(s/T) < δ` (no jump of `a` within `δ` of `m`), and `‖a‖ ≤ 1`, `N ≤ T`.
-/

namespace D1220.B3

open scoped BigOperators Classical
open Finset

theorem fej_error (T N : ℕ) (hT : 0 < T) (hN : 1 ≤ N) (hNT : N ≤ T) (a : ℕ → ℂ)
    (ha : ∀ t, a (t + T) = a t) (hab : ∀ t, ‖a t‖ ≤ 1) (m : ℕ) (δ η : ℝ) (hδ : 0 < δ)
    (hnear : ∀ s < T, d1 ((s : ℝ) / T) < δ → ‖a (m + s) - a m‖ ≤ η) :
    ‖evalT (fejList T N a) m - a m‖ ≤ η + 2 / (N * δ) := by
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsumC : ∑ s ∈ range T, (Kf T N s : ℂ) = T := by
    have := Kf_sum T N hT hN hNT
    exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) this
  have e : evalT (fejList T N a) m - a m =
      (1 / (T : ℂ)) * ∑ s ∈ range T, (a (m + s) - a m) * (Kf T N s : ℂ) := by
    rw [evalT_fejList T N hT a ha m]
    have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumC]
    field_simp
  rw [e, norm_mul]
  have hn : ‖(1 / (T : ℂ))‖ = 1 / (T : ℝ) := by simp
  rw [hn]
  have hpt : ∀ s ∈ range T, ‖(a (m + s) - a m) * (Kf T N s : ℂ)‖ ≤
      η * Kf T N s + 2 * (1 / (4 * N)) *
        (if δ ≤ d1 ((s : ℝ) / T) then 1 / d1 ((s : ℝ) / T) ^ 2 else 0) := by
    intro s hs
    have hs' := Finset.mem_range.mp hs
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Kf_nonneg T N s)]
    have hK := Kf_nonneg T N s
    by_cases hf : δ ≤ d1 ((s : ℝ) / T)
    · rw [if_pos hf]
      have hd : 0 < d1 ((s : ℝ) / T) := lt_of_lt_of_le hδ hf
      have hKb := Kf_le T N s hN hd
      have h2 : ‖a (m + s) - a m‖ ≤ 2 := by
        calc _ ≤ ‖a (m + s)‖ + ‖a m‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (hab _) (hab _)
          _ = 2 := by norm_num
      have hηK : 0 ≤ η * Kf T N s := by
        have : 0 ≤ η := by
          -- η is nonneg whenever some near s exists (s = 0); otherwise vacuous: use max-trick below
          exact le_trans (norm_nonneg _) (hnear 0 hT (by simpa [d1] using hδ))
        positivity
      calc ‖a (m + s) - a m‖ * Kf T N s ≤ 2 * Kf T N s := mul_le_mul_of_nonneg_right h2 hK
        _ ≤ 2 * (1 / (4 * N * d1 ((s : ℝ) / T) ^ 2)) := by linarith
        _ = 2 * (1 / (4 * N)) * (1 / d1 ((s : ℝ) / T) ^ 2) := by field_simp
        _ ≤ _ := by linarith
    · rw [if_neg hf]
      have hlt : d1 ((s : ℝ) / T) < δ := not_le.mp hf
      have := hnear s hs' hlt
      calc ‖a (m + s) - a m‖ * Kf T N s ≤ η * Kf T N s := mul_le_mul_of_nonneg_right this hK
        _ = _ := by ring
  have hnorm : ‖∑ s ∈ range T, (a (m + s) - a m) * (Kf T N s : ℂ)‖ ≤
      ∑ s ∈ range T, ‖(a (m + s) - a m) * (Kf T N s : ℂ)‖ := norm_sum_le _ _
  have hfar := far_sum T hT δ hδ
  have hK1 := Kf_sum T N hT hN hNT
  have hrhs : ∑ s ∈ range T, (η * Kf T N s + 2 * (1 / (4 * (N : ℝ))) *
      (if δ ≤ d1 ((s : ℝ) / T) then 1 / d1 ((s : ℝ) / T) ^ 2 else 0)) ≤
      η * T + 2 * (1 / (4 * (N : ℝ))) * (4 * T / δ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hK1]
    have : 0 ≤ 2 * (1 / (4 * (N : ℝ))) := by positivity
    have := mul_le_mul_of_nonneg_left hfar this
    linarith
  have hfin : ‖∑ s ∈ range T, (a (m + s) - a m) * (Kf T N s : ℂ)‖ ≤
      η * T + 2 * (1 / (4 * (N : ℝ))) * (4 * T / δ) :=
    hnorm.trans ((Finset.sum_le_sum hpt).trans hrhs)
  calc 1 / (T : ℝ) * ‖∑ s ∈ range T, (a (m + s) - a m) * (Kf T N s : ℂ)‖
      ≤ 1 / (T : ℝ) * (η * T + 2 * (1 / (4 * (N : ℝ))) * (4 * T / δ)) :=
        mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = η + 2 / (N * δ) := by field_simp

end D1220.B3
