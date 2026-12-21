import DigitSums.H1.D1220.B3PCFFejB

/-!
# D1220 / (b3): PCF-3 (discrete Fejér mean), part C: the far-from-origin sum of the kernel
-/

namespace D1220.B3

open scoped BigOperators Classical
open Finset

/-- `Σ_{r<n, r ≥ R} 1/r² ≤ 2/R`. -/
noncomputable def gsq (R r : ℕ) : ℝ := if R ≤ r then 1 / (r : ℝ) ^ 2 else 0

theorem gsq_nonneg (R r : ℕ) : 0 ≤ gsq R r := by unfold gsq; split_ifs <;> positivity

theorem tail_aux (R : ℕ) (hR : 1 ≤ R) : ∀ k : ℕ,
    ∑ r ∈ range (R + 1 + k), gsq R r ≤ 2 / (R : ℝ) - 1 / ((R + k : ℕ) : ℝ) := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hz : ∑ r ∈ range R, gsq R r = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    unfold gsq; rw [if_neg]; have := Finset.mem_range.mp hr; omega
  intro k
  induction k with
  | zero =>
    rw [show R + 1 + 0 = R + 1 by rfl, Finset.sum_range_succ, hz]
    unfold gsq; rw [if_pos le_rfl]
    simp only [zero_add, add_zero]
    have : 1 / (R : ℝ) ^ 2 ≤ 1 / R := by
      rw [div_le_div_iff₀ (by positivity) hR0]; nlinarith [(by exact_mod_cast hR : (1 : ℝ) ≤ R)]
    have e : 2 / (R : ℝ) - 1 / R = 1 / R := by ring
    linarith
  | succ k ih =>
    rw [show R + 1 + (k + 1) = (R + 1 + k) + 1 by ring, Finset.sum_range_succ]
    have hx : (1 : ℝ) ≤ ((R + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ R + k)
    have hge : gsq R (R + 1 + k) = 1 / (((R + 1 + k : ℕ) : ℝ)) ^ 2 := by
      unfold gsq; rw [if_pos (by omega)]
    rw [hge]
    set x : ℝ := ((R + k : ℕ) : ℝ) with hxd
    have e1 : ((R + 1 + k : ℕ) : ℝ) = x + 1 := by rw [hxd]; push_cast; ring
    have e2 : ((R + (k + 1) : ℕ) : ℝ) = x + 1 := by rw [hxd]; push_cast; ring
    rw [e1, e2]
    have : 1 / (x + 1) ^ 2 ≤ 1 / x - 1 / (x + 1) := by
      have hx0 : 0 < x := by linarith
      rw [div_sub_div _ _ hx0.ne' (by linarith), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

theorem tail_sq (R : ℕ) (hR : 1 ≤ R) (n : ℕ) : ∑ r ∈ range n, gsq R r ≤ 2 / (R : ℝ) := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  by_cases hn : n ≤ R
  · have : ∑ r ∈ range n, gsq R r = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      unfold gsq; rw [if_neg]; have := Finset.mem_range.mp hr; omega
    rw [this]; positivity
  · obtain ⟨k, rfl⟩ : ∃ k, n = R + 1 + k := ⟨n - R - 1, by omega⟩
    have h := tail_aux R hR k
    have : 0 ≤ 1 / ((R + k : ℕ) : ℝ) := by positivity
    linarith

theorem d1_cases (s T : ℕ) (hs : s < T) :
    d1 ((s : ℝ) / T) = (s : ℝ) / T ∨ d1 ((s : ℝ) / T) = ((T - s : ℕ) : ℝ) / T := by
  have hT : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have h0 : 0 ≤ (s : ℝ) / T := by positivity
  have h1 : (s : ℝ) / T < 1 := by rw [div_lt_one hT]; exact_mod_cast hs
  have hr := abs_sub_round ((s : ℝ) / T)
  have hlo : (-1 : ℝ) < round ((s : ℝ) / T) := by
    have := (abs_le.mp hr).2; linarith
  have hhi : (round ((s : ℝ) / T) : ℝ) < 2 := by
    have := (abs_le.mp hr).1; linarith
  have hlo' : (-1 : ℤ) < round ((s : ℝ) / T) := by exact_mod_cast hlo
  have hhi' : round ((s : ℝ) / T) < 2 := by exact_mod_cast hhi
  have : round ((s : ℝ) / T) = 0 ∨ round ((s : ℝ) / T) = 1 := by omega
  unfold d1
  rcases this with h | h
  · left; rw [h]; simp [abs_of_nonneg h0]
  · right; rw [h]
    have : (((T - s : ℕ) : ℝ)) = T - s := by rw [Nat.cast_sub hs.le]
    rw [this, abs_of_neg (by simp; linarith)]
    simp; field_simp

theorem Kf_le (T N s : ℕ) (hN : 1 ≤ N) (hd : 0 < d1 ((s : ℝ) / T)) :
    Kf T N s ≤ 1 / (4 * N * d1 ((s : ℝ) / T) ^ 2) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hg := (geom_sum_ep (-(s : ℝ) / T) N).1
  have hdd : d1 (-(s : ℝ) / T) = d1 ((s : ℝ) / T) := by rw [neg_div, d1_neg]
  rw [hdd] at hg
  set S := ‖∑ t ∈ range N, ep ((-(s : ℝ) / T) * t)‖ with hS
  have hS0 : 0 ≤ S := norm_nonneg _
  have hS2 : S ≤ 1 / (2 * d1 ((s : ℝ) / T)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have : S ^ 2 ≤ (1 / (2 * d1 ((s : ℝ) / T))) ^ 2 := pow_le_pow_left₀ hS0 hS2 2
  unfold Kf
  rw [← hS, div_le_div_iff₀ hNR (by positivity)]
  calc S ^ 2 * (4 * N * d1 ((s : ℝ) / T) ^ 2) ≤ (1 / (2 * d1 ((s : ℝ) / T))) ^ 2 * (4 * N * d1 ((s : ℝ) / T) ^ 2) :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = N := by field_simp; ring
    _ = 1 * N := (one_mul _).symm

theorem far_sum (T : ℕ) (hT : 0 < T) (δ : ℝ) (hδ : 0 < δ) :
    ∑ s ∈ range T, (if δ ≤ d1 ((s : ℝ) / T) then 1 / d1 ((s : ℝ) / T) ^ 2 else 0) ≤ 4 * T / δ := by
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  set R := ⌈δ * T⌉₊ with hRd
  have hR1 : 1 ≤ R := Nat.ceil_pos.mpr (by positivity)
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR1
  have hRge : δ * T ≤ R := Nat.le_ceil _
  have hpt : ∀ s ∈ range T, (if δ ≤ d1 ((s : ℝ) / T) then 1 / d1 ((s : ℝ) / T) ^ 2 else 0) ≤
      (T : ℝ) ^ 2 * gsq R s + (T : ℝ) ^ 2 * gsq R (T - s) := by
    intro s hs
    have hs' := Finset.mem_range.mp hs
    have g1 := gsq_nonneg R s
    have g2 := gsq_nonneg R (T - s)
    split_ifs with hf
    · rcases d1_cases s T hs' with hc | hc
      · rw [hc] at hf ⊢
        have hsR : R ≤ s := by
          rw [hRd, Nat.ceil_le]
          have : δ ≤ (s : ℝ) / T := hf
          rw [le_div_iff₀ hTR] at this; linarith
        have hs0 : (0 : ℝ) < s := by
          have : δ * T ≤ s := by rw [le_div_iff₀ hTR] at hf; linarith
          nlinarith
        have h1' : gsq R s = 1 / (s : ℝ) ^ 2 := by unfold gsq; rw [if_pos hsR]
        have : 1 / ((s : ℝ) / T) ^ 2 = (T : ℝ) ^ 2 * (1 / (s : ℝ) ^ 2) := by field_simp
        rw [this, ← h1']
        nlinarith [mul_nonneg (sq_nonneg (T : ℝ)) g2]
      · rw [hc] at hf ⊢
        have hsR : R ≤ T - s := by
          rw [hRd, Nat.ceil_le]
          have : δ ≤ ((T - s : ℕ) : ℝ) / T := hf
          rw [le_div_iff₀ hTR] at this; linarith
        have hs0 : (0 : ℝ) < ((T - s : ℕ) : ℝ) := by
          have : δ * T ≤ ((T - s : ℕ) : ℝ) := by rw [le_div_iff₀ hTR] at hf; linarith
          nlinarith
        have h2 : gsq R (T - s) = 1 / ((T - s : ℕ) : ℝ) ^ 2 := by unfold gsq; rw [if_pos hsR]
        have : 1 / (((T - s : ℕ) : ℝ) / T) ^ 2 = (T : ℝ) ^ 2 * (1 / ((T - s : ℕ) : ℝ) ^ 2) := by field_simp
        rw [this, ← h2]
        nlinarith [mul_nonneg (sq_nonneg (T : ℝ)) g1]
    · have := mul_nonneg (sq_nonneg (T : ℝ)) g1
      have := mul_nonneg (sq_nonneg (T : ℝ)) g2
      linarith
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 : ∑ s ∈ range T, gsq R s ≤ 2 / R := tail_sq R hR1 T
  have h2 : ∑ s ∈ range T, gsq R (T - s) ≤ 2 / R := by
    have e : ∑ s ∈ range T, gsq R (T - s) = ∑ u ∈ range T, gsq R (u + 1) := by
      rw [← Finset.sum_range_reflect (fun u => gsq R (u + 1)) T]
      refine Finset.sum_congr rfl fun s hs => ?_
      have := Finset.mem_range.mp hs
      congr 1; omega
    rw [e]
    have h3 := Finset.sum_range_succ' (fun r => gsq R r) T
    have h4 := tail_sq R hR1 (T + 1)
    have := gsq_nonneg R 0
    linarith
  have hb : 2 / (R : ℝ) ≤ 2 / (δ * T) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity) hRge
  have e3 : (T : ℝ) ^ 2 * (2 / (δ * T)) = 2 * T / δ := by field_simp
  calc (T : ℝ) ^ 2 * ∑ s ∈ range T, gsq R s + (T : ℝ) ^ 2 * ∑ s ∈ range T, gsq R (T - s)
      ≤ (T : ℝ) ^ 2 * (2 / (δ * T)) + (T : ℝ) ^ 2 * (2 / (δ * T)) := by
        gcongr <;> linarith
    _ = 4 * T / δ := by rw [e3]; ring

end D1220.B3
