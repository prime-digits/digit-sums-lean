import DigitSums.H1.D1220.B3PCFGlue3
import DigitSums.H1.D1220.B3Fejer

/-!
# D1220 / (b3): PCF-3 (discrete Fejér mean on `ℤ/T`), part A: identity, positivity, normalization

For `T`-periodic `a` and `1 ≤ N ≤ T`, the Fejér mean of order `N`
`ã(m) = Σ_{|c|<N} (1 - |c|/N) â(c) e(c m/T)` equals `(1/T) Σ_{s<T} a(m+s) K_s`, where
`K_s = ‖Σ_{k<N} e(-s k/T)‖² / N ≥ 0` and `Σ_{s<T} K_s = T`.
-/

namespace D1220.B3

open scoped BigOperators Classical
open Finset

/-- The Fejér weights at integer `s`: `K_s = ‖Σ_{k<N} e(-s k / T)‖² / N`. -/
noncomputable def Kf (T N s : ℕ) : ℝ := ‖∑ k ∈ range N, ep ((-(s : ℝ) / T) * k)‖ ^ 2 / N

theorem Kf_nonneg (T N s : ℕ) : 0 ≤ Kf T N s := by unfold Kf; positivity

/-- DFT coefficient at an integer frequency. -/
noncomputable def coefZ (T : ℕ) (a : ℕ → ℂ) (c : ℤ) : ℂ :=
  (1 / (T : ℂ)) * ∑ t ∈ range T, a t * ep (-((c : ℝ) * t / T))

/-- The Fejér list: frequencies `c / T`, `|c| ≤ N`. -/
noncomputable def fejList (T N : ℕ) (a : ℕ → ℂ) : List (ℂ × ℝ) :=
  ((Finset.Icc (-(N : ℤ)) N).toList).map fun c =>
    ((((N : ℤ) - |c| : ℤ) : ℂ) / (N : ℂ) * coefZ T a c, (c : ℝ) / T)

theorem sum_range_shift_periodic (g : ℕ → ℂ) (T : ℕ) (hg : ∀ t, g (t + T) = g t) (m : ℕ) :
    ∑ t ∈ range T, g (t + m) = ∑ t ∈ range T, g t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← ih]
    have h1 : ∑ t ∈ range T, g (t + (m + 1)) = ∑ t ∈ range T, g ((t + 1) + m) :=
      Finset.sum_congr rfl fun t _ => by congr 1; ring
    rw [h1]
    have h2 := Finset.sum_range_succ (fun t => g (t + m)) T
    have h3 := Finset.sum_range_succ' (fun t => g (t + m)) T
    have h4 : g (T + m) = g m := by rw [add_comm]; exact hg m
    simp only [zero_add, h4] at h2 h3
    -- Σ_{t<T} g(t+1+m) = Σ_{t<T+1} g(t+m) - g m  and Σ_{t<T+1} g(t+m) = Σ_{t<T} g(t+m) + g(T+m)
    exact add_right_cancel (h3.symm.trans h2)

theorem evalT_fejList (T N : ℕ) (hT : 0 < T) (a : ℕ → ℂ) (ha : ∀ t, a (t + T) = a t) (m : ℕ) :
    evalT (fejList T N a) m = (1 / (T : ℂ)) * ∑ s ∈ range T, a (m + s) * (Kf T N s : ℂ) := by
  have hTR : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have hNsq : ∀ s : ℕ, (Kf T N s : ℂ) * N =
      ∑ h ∈ Finset.Icc (-(N : ℤ)) N, (((N : ℤ) - |h| : ℤ) : ℂ) * ep ((-(s : ℝ) / T) * h) := by
    intro s
    unfold Kf
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0; simp
    · have hN : (N : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
      have := norm_sq_sum_ep N (-(s : ℝ) / T)
      have key : ((‖∑ k ∈ range N, ep ((-(s : ℝ) / T) * k)‖ ^ 2 / N : ℝ) : ℂ) * N =
          ((‖∑ k ∈ range N, ep ((-(s : ℝ) / T) * k)‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; field_simp
      rw [key, this]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [zsmul_eq_mul]
  have hshift : ∀ c : ℤ, ∑ t ∈ range T, a t * ep (-((c : ℝ) * t / T)) =
      ∑ s ∈ range T, a (m + s) * ep (-((c : ℝ) * (m + s : ℕ) / T)) := by
    intro c
    have hper : ∀ t, a (t + T) * ep (-((c : ℝ) * ((t + T : ℕ) : ℝ) / T)) =
        a t * ep (-((c : ℝ) * t / T)) := by
      intro t
      rw [ha t]
      congr 1
      have : -((c : ℝ) * ((t + T : ℕ) : ℝ) / T) = -((c : ℝ) * t / T) + ((-c : ℤ) : ℝ) := by
        push_cast; field_simp; ring
      rw [this, ep_add, ep_int, mul_one]
    have := sum_range_shift_periodic (fun t => a t * ep (-((c : ℝ) * t / T))) T hper m
    rw [← this]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [add_comm s m]
  rcases Nat.eq_zero_or_pos N with h0 | hN0
  · subst h0; simp [evalT, fejList, Kf]
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  unfold evalT fejList
  rw [List.map_map]
  have hmap := Finset.sum_map_toList (Finset.Icc (-(N : ℤ)) N)
    ((fun p : ℂ × ℝ => p.1 * ep (p.2 * m)) ∘ fun c : ℤ =>
      ((((N : ℤ) - |c| : ℤ) : ℂ) / (N : ℂ) * coefZ T a c, (c : ℝ) / T))
  rw [hmap]
  show ∑ c ∈ Finset.Icc (-(N : ℤ)) N, (((N : ℤ) - |c| : ℤ) : ℂ) / (N : ℂ) * coefZ T a c * ep ((c : ℝ) / T * m) = _
  have step : ∀ c ∈ Finset.Icc (-(N : ℤ)) N,
      (((N : ℤ) - |c| : ℤ) : ℂ) / (N : ℂ) * coefZ T a c * ep ((c : ℝ) / T * m) =
      ∑ s ∈ range T, (1 / (T : ℂ)) * a (m + s) * ((1 / (N : ℂ)) *
        ((((N : ℤ) - |c| : ℤ) : ℂ) * ep ((-(s : ℝ) / T) * c))) := by
    intro c _
    unfold coefZ
    rw [hshift c, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    have e : ep (-((c : ℝ) * ((m + s : ℕ) : ℝ) / T)) * ep ((c : ℝ) / T * m) =
        ep ((-(s : ℝ) / T) * c) := by
      rw [← ep_add]; congr 1; push_cast; ring
    calc _ = (1 / (T : ℂ)) * (a (m + s) * (ep (-((c : ℝ) * ((m + s : ℕ) : ℝ) / T)) * ep ((c : ℝ) / T * m))) *
          ((((N : ℤ) - |c| : ℤ) : ℂ) / (N : ℂ)) := by ring
      _ = _ := by rw [e]; ring
  rw [Finset.sum_congr rfl step, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hK : (1 / (N : ℂ)) * ∑ c ∈ Finset.Icc (-(N : ℤ)) N,
      (((N : ℤ) - |c| : ℤ) : ℂ) * ep ((-(s : ℝ) / T) * c) = (Kf T N s : ℂ) := by
    rw [← hNsq s]; field_simp
  rw [← Finset.mul_sum, ← Finset.mul_sum, hK]; ring

end D1220.B3
