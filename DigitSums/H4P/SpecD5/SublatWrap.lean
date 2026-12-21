import Mathlib

/-!
# Q12909: generic wrapper for `lem:sublattice-l1` (1), first inequality.
Pure finite combinatorics + Cauchy–Schwarz; no Fourier analysis.
-/

open Finset
open scoped BigOperators

namespace H4P.SpecD5

theorem sum_range_blocks {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N1 q : ℕ) :
    ∑ t ∈ range (q * N1), f t = ∑ u ∈ range q, ∑ s ∈ range N1, f (u * N1 + s) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem modEq_block (N1 u1 u2 s1 s2 : ℕ) (h1 : s1 < N1) (h2 : s2 < N1) :
    (u1 * N1 + s1) ≡ (u2 * N1 + s2) [MOD N1] ↔ s1 = s2 := by
  unfold Nat.ModEq
  have e : ∀ u s : ℕ, s < N1 → (u * N1 + s) % N1 = s := by
    intro u s hs
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt hs
  rw [e u1 s1 h1, e u2 s2 h2]

/-- Step 1: reindex and Cauchy–Schwarz. -/
theorem sublat_cs (N1 q : ℕ) (hN1 : 0 < N1) (a : ℕ → ℝ) :
    ∑ t1 ∈ range (q * N1), ∑ t2 ∈ range (q * N1),
        (if t1 ≡ t2 [MOD N1] then a t1 * a t2 else 0)
      ≤ (∑ u ∈ range q, Real.sqrt (∑ s ∈ range N1, a (u * N1 + s) ^ 2)) ^ 2 := by
  rw [sum_range_blocks _ N1 q]
  have : ∀ u1 ∈ range q, ∑ s1 ∈ range N1, ∑ t2 ∈ range (q * N1),
      (if (u1 * N1 + s1) ≡ t2 [MOD N1] then a (u1 * N1 + s1) * a t2 else 0)
      = ∑ u2 ∈ range q, ∑ s ∈ range N1, a (u1 * N1 + s) * a (u2 * N1 + s) := by
    intro u1 _
    simp_rw [sum_range_blocks _ N1 q]
    rw [Finset.sum_comm]
    -- now ∑ u2, ∑ s1, ∑ s2, ...
    refine Finset.sum_congr rfl (fun u2 _ => ?_)
    refine Finset.sum_congr rfl (fun s1 hs1 => ?_)
    rw [Finset.sum_eq_single s1]
    · rw [if_pos]
      exact (modEq_block N1 u1 u2 s1 s1 (mem_range.mp hs1) (mem_range.mp hs1)).mpr rfl
    · intro s2 hs2 hne
      rw [if_neg]
      intro hh
      exact hne ((modEq_block N1 u1 u2 s1 s2 (mem_range.mp hs1) (mem_range.mp hs2)).mp hh).symm
    · intro h; exact absurd hs1 h
  rw [Finset.sum_congr rfl this]
  calc ∑ u1 ∈ range q, ∑ u2 ∈ range q, ∑ s ∈ range N1, a (u1 * N1 + s) * a (u2 * N1 + s)
      ≤ ∑ u1 ∈ range q, ∑ u2 ∈ range q,
          Real.sqrt (∑ s ∈ range N1, a (u1 * N1 + s) ^ 2) * Real.sqrt (∑ s ∈ range N1, a (u2 * N1 + s) ^ 2) :=
        Finset.sum_le_sum (fun u1 _ => Finset.sum_le_sum (fun u2 _ =>
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _))
    _ = _ := by rw [sq, Finset.sum_mul_sum]


theorem overlap_card (q N1 B v : ℕ) (hN1 : 0 < N1) (hBN1 : B ≤ N1) (hB : 0 < B) :
    ((range q).filter (fun u => ∃ s < N1, (u * N1 + s) / B = v)).card ≤ 2 := by
  have sub : (range q).filter (fun u => ∃ s < N1, (u * N1 + s) / B = v) ⊆
      {v * B / N1, v * B / N1 + 1} := by
    intro u hu
    obtain ⟨_, s, hs, hv⟩ := Finset.mem_filter.mp hu
    have hu' : (u * N1 + s) / N1 = u := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN1, Nat.div_eq_of_lt hs, zero_add]
    have h1 : v * B ≤ u * N1 + s := (Nat.le_div_iff_mul_le hB).mp hv.ge
    have h2 : u * N1 + s < (v + 1) * B := (Nat.div_lt_iff_lt_mul hB).mp (by omega)
    have h3 : v * B / N1 ≤ u := by
      calc v * B / N1 ≤ (u * N1 + s) / N1 := Nat.div_le_div_right h1
        _ = u := hu'
    have h4 : u ≤ v * B / N1 + 1 := by
      by_contra hc
      have : v * B / N1 + 2 ≤ u := by omega
      have h5 : (v * B / N1 + 2) * N1 ≤ u * N1 := Nat.mul_le_mul_right _ this
      have h6 : v * B < (v * B / N1 + 1) * N1 := by
        have := Nat.lt_div_mul_add (a := v * B) hN1
        nlinarith [Nat.div_mul_le_self (v * B) N1]
      nlinarith [Nat.div_mul_le_self (v * B) N1, Nat.mod_lt (v * B) hN1,
        Nat.div_add_mod (v * B) N1]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact (Finset.card_le_card sub).trans Finset.card_le_two


/-- Step 2+3: the block-fibre hypothesis gives `∑_u ‖a_u‖ ≤ 2 ∑_v Gb v`. -/
theorem sublat_wrap_sum (q N1 B M : ℕ) (hN1 : 0 < N1) (hB : 0 < B) (hBN1 : B ≤ N1)
    (hM : q * N1 = M * B) (A : ℕ → ℝ) (hA : ∀ t, 0 ≤ A t) (Gb : ℕ → ℝ) (hG : ∀ v, 0 ≤ Gb v)
    (hfib : ∀ v < M, ∑ t ∈ (range (q * N1)).filter (fun t => t / B = v), A t ^ 2 ≤ Gb v ^ 2) :
    ∑ u ∈ range q, Real.sqrt (∑ s ∈ range N1, A (u * N1 + s) ^ 2) ≤ 2 * ∑ v ∈ range M, Gb v := by
  set P : ℕ → ℕ → Prop := fun u v => ∃ s < N1, (u * N1 + s) / B = v with hP
  have hper : ∀ u ∈ range q, Real.sqrt (∑ s ∈ range N1, A (u * N1 + s) ^ 2) ≤
      ∑ v ∈ range M, if P u v then Gb v else 0 := by
    intro u hu
    have hu' : u < q := mem_range.mp hu
    set Vu := (range M).filter (fun v => P u v) with hVu
    have h1 : ∑ s ∈ range N1, A (u * N1 + s) ^ 2 = ∑ t ∈ Ico (u * N1) (u * N1 + N1), A t ^ 2 := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    have hmaps : ∀ t ∈ Ico (u * N1) (u * N1 + N1), t / B ∈ Vu := by
      intro t ht
      obtain ⟨ht1, ht2⟩ := Finset.mem_Ico.mp ht
      have htq : t < M * B := by
        rw [← hM]
        calc t < u * N1 + N1 := ht2
          _ = (u + 1) * N1 := by ring
          _ ≤ q * N1 := Nat.mul_le_mul_right _ hu'
      refine Finset.mem_filter.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hB).mpr (by linarith)), ?_⟩
      exact ⟨t - u * N1, by omega, by rw [Nat.add_sub_cancel' ht1]⟩
    have h2 : ∑ t ∈ Ico (u * N1) (u * N1 + N1), A t ^ 2 ≤ ∑ v ∈ Vu, Gb v ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_le_sum (fun v hv => ?_)
      have hvM : v < M := mem_range.mp (Finset.mem_filter.mp hv).1
      refine le_trans ?_ (hfib v hvM)
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
      intro t ht
      obtain ⟨hI, hv'⟩ := Finset.mem_filter.mp ht
      refine Finset.mem_filter.mpr ⟨mem_range.mpr ?_, hv'⟩
      obtain ⟨_, ht2⟩ := Finset.mem_Ico.mp hI
      calc t < u * N1 + N1 := ht2
        _ = (u + 1) * N1 := by ring
        _ ≤ q * N1 := Nat.mul_le_mul_right _ hu'
    have h3 : Real.sqrt (∑ v ∈ Vu, Gb v ^ 2) ≤ ∑ v ∈ Vu, Gb v := by
      rw [Real.sqrt_le_left (Finset.sum_nonneg (fun v _ => hG v))]
      exact Finset.sum_sq_le_sq_sum_of_nonneg (fun v _ => hG v)
    calc Real.sqrt (∑ s ∈ range N1, A (u * N1 + s) ^ 2)
        ≤ Real.sqrt (∑ v ∈ Vu, Gb v ^ 2) := Real.sqrt_le_sqrt (h1 ▸ h2)
      _ ≤ ∑ v ∈ Vu, Gb v := h3
      _ = _ := by rw [hVu, Finset.sum_filter]
  refine (Finset.sum_le_sum hper).trans ?_
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun v _ => ?_)
  have hc := overlap_card q N1 B v hN1 hBN1 hB
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  calc ((range q).filter (fun u => P u v)).card * Gb v ≤ 2 * Gb v :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hG v)

theorem sublat_wrap (q N1 B M : ℕ) (hN1 : 0 < N1) (hB : 0 < B) (hBN1 : B ≤ N1)
    (hM : q * N1 = M * B) (A : ℕ → ℝ) (hA : ∀ t, 0 ≤ A t) (Gb : ℕ → ℝ) (hG : ∀ v, 0 ≤ Gb v)
    (hfib : ∀ v < M, ∑ t ∈ (range (q * N1)).filter (fun t => t / B = v), A t ^ 2 ≤ Gb v ^ 2) :
    ∑ t1 ∈ range (q * N1), ∑ t2 ∈ range (q * N1),
        (if t1 ≡ t2 [MOD N1] then A t1 * A t2 else 0)
      ≤ 4 * (∑ v ∈ range M, Gb v) ^ 2 := by
  refine (sublat_cs N1 q hN1 A).trans ?_
  have h := sublat_wrap_sum q N1 B M hN1 hB hBN1 hM A hA Gb hG hfib
  have h0 : 0 ≤ ∑ u ∈ range q, Real.sqrt (∑ s ∈ range N1, A (u * N1 + s) ^ 2) :=
    Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
  calc _ ≤ (2 * ∑ v ∈ range M, Gb v) ^ 2 := pow_le_pow_left₀ h0 h 2
    _ = _ := by ring

end H4P.SpecD5
