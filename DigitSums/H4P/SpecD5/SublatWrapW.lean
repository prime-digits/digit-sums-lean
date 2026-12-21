import DigitSums.H4P.SpecD5.SublatWrap

/-!
# Q12909: weighted wrapper for `lem:sublattice-l1` (2).
-/

open Finset
open scoped BigOperators

namespace H4P.SpecD5

/-- per-interval bound with a general nonneg summand `F` and fibre constant `c`. -/
theorem per_u_bound (q N1 B M : ℕ) (hN1 : 0 < N1) (hB : 0 < B) (hM : q * N1 = M * B)
    (u : ℕ) (hu : u < q) (F : ℕ → ℝ) (hF : ∀ t, 0 ≤ F t) (Gb : ℕ → ℝ) (hG : ∀ v, 0 ≤ Gb v)
    (c : ℝ)
    (hfib : ∀ v < M, ∑ t ∈ (range (q * N1)).filter (fun t => t / B = v), F t ≤ Gb v ^ 2 * c) :
    Real.sqrt (∑ s ∈ range N1, F (u * N1 + s)) ≤
      Real.sqrt c * ∑ v ∈ range M, (if (∃ s < N1, (u * N1 + s) / B = v) then Gb v else 0) := by
  classical
  set Vu := (range M).filter (fun v => ∃ s < N1, (u * N1 + s) / B = v) with hVu
  have h1 : ∑ s ∈ range N1, F (u * N1 + s) = ∑ t ∈ Ico (u * N1) (u * N1 + N1), F t := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have hlt : ∀ t, t < u * N1 + N1 → t < M * B := by
    intro t ht
    rw [← hM]
    calc t < u * N1 + N1 := ht
      _ = (u + 1) * N1 := by ring
      _ ≤ q * N1 := Nat.mul_le_mul_right _ hu
  have hmaps : ∀ t ∈ Ico (u * N1) (u * N1 + N1), t / B ∈ Vu := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_Ico.mp ht
    refine Finset.mem_filter.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hB).mpr (hlt t ht2)), ?_⟩
    exact ⟨t - u * N1, by omega, by rw [Nat.add_sub_cancel' ht1]⟩
  have h2 : ∑ t ∈ Ico (u * N1) (u * N1 + N1), F t ≤ ∑ v ∈ Vu, Gb v ^ 2 * c := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum (fun v hv => ?_)
    have hvM : v < M := mem_range.mp (Finset.mem_filter.mp hv).1
    refine le_trans ?_ (hfib v hvM)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hF _)
    intro t ht
    obtain ⟨hI, hv'⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨mem_range.mpr ?_, hv'⟩
    have := hlt t (Finset.mem_Ico.mp hI).2
    rw [hM]; exact this
  have h3 : Real.sqrt (∑ v ∈ Vu, Gb v ^ 2 * c) ≤ Real.sqrt c * ∑ v ∈ Vu, Gb v := by
    rw [← Finset.sum_mul, Real.sqrt_mul (Finset.sum_nonneg (fun v _ => sq_nonneg _)), mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_left (Finset.sum_nonneg (fun v _ => hG v))]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun v _ => hG v)
  calc Real.sqrt (∑ s ∈ range N1, F (u * N1 + s)) ≤ Real.sqrt (∑ v ∈ Vu, Gb v ^ 2 * c) :=
        Real.sqrt_le_sqrt (h1 ▸ h2)
    _ ≤ Real.sqrt c * ∑ v ∈ Vu, Gb v := h3
    _ = _ := by rw [hVu, Finset.sum_filter]

theorem sum_over_u (q N1 B M : ℕ) (hN1 : 0 < N1) (hBN1 : B ≤ N1) (hB : 0 < B) (Gb : ℕ → ℝ)
    (hG : ∀ v, 0 ≤ Gb v) :
    ∑ u ∈ range q, ∑ v ∈ range M, (if (∃ s < N1, (u * N1 + s) / B = v) then Gb v else 0)
      ≤ 2 * ∑ v ∈ range M, Gb v := by
  classical
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum (fun v _ => ?_)
  have hc := overlap_card q N1 B v hN1 hBN1 hB
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hG v)


theorem sublat_wrapW (q N1 B M : ℕ) (hN1 : 0 < N1) (hB : 0 < B) (hBN1 : B ≤ N1)
    (hM : q * N1 = M * B) (A : ℕ → ℝ) (hA : ∀ t, 0 ≤ A t) (Gb : ℕ → ℝ) (hG : ∀ v, 0 ≤ Gb v)
    (wt : ℕ → ℕ → ℕ → ℝ) (hw : ∀ u1 u2 t, 0 ≤ wt u1 u2 t) (E : ℝ)
    (hfib : ∀ u1 u2, u1 < q → u2 < q → ∀ v < M,
      ∑ t ∈ (range (q * N1)).filter (fun t => t / B = v), A t ^ 2 * wt u1 u2 t ≤ Gb v ^ 2 * E)
    (hfib1 : ∀ v < M, ∑ t ∈ (range (q * N1)).filter (fun t => t / B = v), A t ^ 2 ≤ Gb v ^ 2) :
    ∑ t1 ∈ range (q * N1), ∑ t2 ∈ range (q * N1),
        (if t1 ≡ t2 [MOD N1] then A t1 * A t2 * Real.sqrt (wt (t1 / N1) (t2 / N1) t1) else 0)
      ≤ 4 * (∑ v ∈ range M, Gb v) ^ 2 * Real.sqrt E := by
  classical
  have hdiv : ∀ u s : ℕ, s < N1 → (u * N1 + s) / N1 = u := by
    intro u s hs
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN1, Nat.div_eq_of_lt hs, zero_add]
  set X : ℕ → ℝ := fun u => ∑ v ∈ range M, (if (∃ s < N1, (u * N1 + s) / B = v) then Gb v else 0) with hX
  have hX0 : ∀ u, 0 ≤ X u := fun u =>
    Finset.sum_nonneg (fun v _ => by split_ifs; exact hG v; exact le_refl _)
  rw [sum_range_blocks _ N1 q]
  have step : ∀ u1 ∈ range q, ∑ s1 ∈ range N1, ∑ t2 ∈ range (q * N1),
      (if (u1 * N1 + s1) ≡ t2 [MOD N1] then
        A (u1 * N1 + s1) * A t2 * Real.sqrt (wt ((u1 * N1 + s1) / N1) (t2 / N1) (u1 * N1 + s1)) else 0)
      ≤ ∑ u2 ∈ range q, Real.sqrt E * X u1 * X u2 := by
    intro u1 hu1
    simp_rw [sum_range_blocks _ N1 q]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum (fun u2 hu2 => ?_)
    have e1 : ∑ s1 ∈ range N1, ∑ s2 ∈ range N1,
        (if (u1 * N1 + s1) ≡ (u2 * N1 + s2) [MOD N1] then
          A (u1 * N1 + s1) * A (u2 * N1 + s2) *
            Real.sqrt (wt ((u1 * N1 + s1) / N1) ((u2 * N1 + s2) / N1) (u1 * N1 + s1)) else 0)
        = ∑ s ∈ range N1, (A (u1 * N1 + s) * Real.sqrt (wt u1 u2 (u1 * N1 + s))) * A (u2 * N1 + s) := by
      refine Finset.sum_congr rfl (fun s1 hs1 => ?_)
      rw [Finset.sum_eq_single s1]
      · have h1 := mem_range.mp hs1
        rw [if_pos ((modEq_block N1 u1 u2 s1 s1 h1 h1).mpr rfl), hdiv u1 s1 h1, hdiv u2 s1 h1]; ring
      · intro s2 hs2 hne
        rw [if_neg]
        intro hh
        exact hne ((modEq_block N1 u1 u2 s1 s2 (mem_range.mp hs1) (mem_range.mp hs2)).mp hh).symm
      · intro h; exact absurd hs1 h
    rw [e1]
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (range N1)
      (fun s => A (u1 * N1 + s) * Real.sqrt (wt u1 u2 (u1 * N1 + s))) (fun s => A (u2 * N1 + s))
    have hsq : ∀ s, (A (u1 * N1 + s) * Real.sqrt (wt u1 u2 (u1 * N1 + s))) ^ 2 =
        A (u1 * N1 + s) ^ 2 * wt u1 u2 (u1 * N1 + s) := by
      intro s; rw [mul_pow, Real.sq_sqrt (hw _ _ _)]
    simp only [hsq] at hcs
    refine hcs.trans ?_
    have hu1' := mem_range.mp hu1
    have hu2' := mem_range.mp hu2
    have b1 := per_u_bound q N1 B M hN1 hB hM u1 hu1' (fun t => A t ^ 2 * wt u1 u2 t)
      (fun t => mul_nonneg (sq_nonneg _) (hw _ _ _)) Gb hG E (hfib u1 u2 hu1' hu2')
    have b2 := per_u_bound q N1 B M hN1 hB hM u2 hu2' (fun t => A t ^ 2)
      (fun t => sq_nonneg _) Gb hG 1 (fun v hv => by simpa using hfib1 v hv)
    rw [Real.sqrt_one, one_mul] at b2
    calc _ ≤ (Real.sqrt E * X u1) * X u2 :=
          mul_le_mul b1 b2 (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (hX0 u1))
      _ = _ := by ring
  refine (Finset.sum_le_sum step).trans ?_
  have gen : ∀ (c : ℝ) (f : ℕ → ℝ), ∑ u1 ∈ range q, ∑ u2 ∈ range q, c * f u1 * f u2 =
      c * (∑ u ∈ range q, f u) ^ 2 := by
    intro c f
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u1 _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun u2 _ => by ring)
  have hsum : ∑ u1 ∈ range q, ∑ u2 ∈ range q, Real.sqrt E * X u1 * X u2 =
      Real.sqrt E * (∑ u ∈ range q, X u) ^ 2 := gen _ _
  rw [hsum]
  have hX2 := sum_over_u q N1 B M hN1 hBN1 hB Gb hG
  have h0 : 0 ≤ ∑ u ∈ range q, X u := Finset.sum_nonneg (fun u _ => hX0 u)
  calc Real.sqrt E * (∑ u ∈ range q, X u) ^ 2 ≤ Real.sqrt E * (2 * ∑ v ∈ range M, Gb v) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hX2 2) (Real.sqrt_nonneg _)
    _ = _ := by ring

end H4P.SpecD5
