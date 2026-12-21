import Mathlib

namespace H4P.SpecD5.N35
noncomputable section
open Finset

/-- Abstract root-of-`-1` identity behind the Riesz interpolation formula (Q13108):
if `w_0..w_{N-1}` satisfy `w^N = -1` and the power sums `∑ w^r` vanish for `0<r<N`,
then `∑ w^m/(1-w)^2 = (N/4)(2m-N-2)` for `1 ≤ m ≤ N+1`. -/
theorem rootsum_double (N : ℕ) (hN : 2 ≤ N) (w : ℕ → ℂ)
    (hw : ∀ j ∈ range N, w j ^ N = -1)
    (hS : ∀ r, 1 ≤ r → r < N → ∑ j ∈ range N, w j ^ r = 0) :
    ∀ m, 1 ≤ m → m ≤ N + 1 →
      ∑ j ∈ range N, w j ^ m / (1 - w j) ^ 2 = (N : ℂ) / 4 * (2 * m - N - 2) := by
  have hne : ∀ j ∈ range N, 1 - w j ≠ 0 := by
    intro j hj h
    have h1 : w j = 1 := by linear_combination -h
    have := hw j hj
    rw [h1] at this; norm_num at this
  have hN0 : (N : ℂ) ≠ 0 := by
    have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    exact this
  -- S r
  have hS0 : ∑ j ∈ range N, w j ^ 0 = N := by simp
  have hSN : ∑ j ∈ range N, w j ^ N = -N := by
    rw [Finset.sum_congr rfl (fun j hj => hw j hj)]; simp
  -- geometric
  have hgeo : ∀ j ∈ range N, 1 / (1 - w j) = (1 / 2) * ∑ a ∈ range N, w j ^ a := by
    intro j hj
    have h := mul_neg_geom_sum (w j) N
    rw [hw j hj] at h
    have hj' := hne j hj
    field_simp
    linear_combination (-1) * h
  -- P
  set P : ℕ → ℂ := fun m => ∑ j ∈ range N, w j ^ m / (1 - w j) with hPdef
  set Q : ℕ → ℂ := fun m => ∑ j ∈ range N, w j ^ m / (1 - w j) ^ 2 with hQdef
  have hP0 : P 0 = N / 2 := by
    simp only [hPdef, pow_zero]
    rw [Finset.sum_congr rfl (fun j hj => hgeo j hj), ← Finset.mul_sum, Finset.sum_comm]
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [Finset.sum_range_succ']
    have : ∑ i ∈ range N', ∑ j ∈ range (N' + 1), w j ^ (i + 1) = 0 :=
      Finset.sum_eq_zero fun i hi => hS (i + 1) (by omega) (by simp at hi; omega)
    rw [this]; simp; ring
  have hPstep : ∀ m, P m - P (m + 1) = ∑ j ∈ range N, w j ^ m := by
    intro m
    simp only [hPdef]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have := hne j hj
    field_simp; ring
  have hPm : ∀ m, 1 ≤ m → m ≤ N → P m = -(N : ℂ) / 2 := by
    intro m hm1 hmN
    induction m, hm1 using Nat.le_induction with
    | base =>
      have := hPstep 0
      rw [hS0, hP0] at this
      linear_combination -this
    | succ m hm ih =>
      have h1 := hPstep m
      rw [hS m hm (by omega), ih (by omega)] at h1
      linear_combination -h1
  have hQstep : ∀ m, Q m - Q (m + 1) = P m := by
    intro m
    simp only [hQdef, hPdef]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have := hne j hj
    field_simp; ring
  have hQ0 : Q 0 = (N : ℂ) / 4 * (2 - N) := by
    have e : Q 0 = (1 / 2) * ∑ a ∈ range N, P a := by
      simp only [hQdef, hPdef, pow_zero]
      have : ∀ j ∈ range N, 1 / (1 - w j) ^ 2 = (1 / 2) * ∑ a ∈ range N, w j ^ a / (1 - w j) := by
        intro j hj
        have h := hgeo j hj
        calc 1 / (1 - w j) ^ 2 = 1 / (1 - w j) * (1 / (1 - w j)) := by rw [← one_div_pow, sq]
          _ = 1 / (1 - w j) * (1 / 2 * ∑ a ∈ range N, w j ^ a) := by rw [← h]
          _ = _ := by rw [← Finset.sum_div]; ring
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum, Finset.sum_comm]
    rw [e]
    obtain ⟨N', hN'⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    have hsum : ∑ a ∈ range N, P a = N' * (-(N : ℂ) / 2) + N / 2 := by
      rw [hN', Finset.sum_range_succ']
      have : ∑ i ∈ range N', P (i + 1) = ∑ i ∈ range N', (-((N' + 1 : ℕ) : ℂ) / 2) :=
        Finset.sum_congr rfl fun i hi => by
          have := hPm (i + 1) (by omega) (by simp at hi; omega)
          rw [this, hN']
      rw [this, hP0, hN']; simp
    rw [hsum, hN']; push_cast; ring
  intro m hm1 hmN
  induction m, hm1 using Nat.le_induction with
  | base =>
    have h1 : Q 1 = (N : ℂ) / 4 * (2 - N) - N / 2 := by
      have := hQstep 0
      simp only [zero_add] at this
      rw [hQ0, hP0] at this
      linear_combination (-1) * this
    show Q 1 = _
    rw [h1]; push_cast; ring
  | succ m hm ih =>
    show Q (m + 1) = _
    have h1 := hQstep m
    rw [hPm m hm (by omega)] at h1
    have h2 : Q m = (N : ℂ) / 4 * (2 * m - N - 2) := ih (by omega)
    push_cast
    linear_combination (-1) * h1 + h2
