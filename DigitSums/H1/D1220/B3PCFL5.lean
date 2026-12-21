import DigitSums.H1.D1220.B3PCFL4
import DigitSums.H1.D1220.B3PCFL3

/-!
# D1220 / (b3): Q13198, Stage D: a residue class mod `P` inside `[A, A+X)` is a progression of length `≤ X/P + 1`
and the near-count along it.
-/

namespace D1220.B3

open scoped BigOperators Classical
open Finset

/-- The elements of `[A, A+X)` in the class `k ≡ k1 (mod P)` are `k1' + P t`, `t < X/P + 1`. -/
theorem class_as_prog (A X P : ℕ) (hP : 0 < P) (k1 : ℤ) :
    ∃ k1' : ℕ, ∀ k ∈ (Ico A (A + X)).filter (fun k : ℕ => (k : ℤ) ≡ k1 [ZMOD (P : ℤ)]),
      ∃ t, t < X / P + 1 ∧ k = k1' + P * t := by
  have hPz : (0 : ℤ) < P := by exact_mod_cast hP
  set r : ℤ := (k1 - A) % P with hr
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hPz.ne'
  have hrP : r < P := Int.emod_lt_of_pos _ hPz
  refine ⟨A + r.toNat, fun k hk => ?_⟩
  rw [mem_filter, mem_Ico] at hk
  obtain ⟨⟨hkA, hkX⟩, hkc⟩ := hk
  have hrt : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
  have hd1 : (P : ℤ) ∣ (k : ℤ) - k1 := by
    have := (Int.modEq_iff_dvd.1 hkc.symm); exact this
  have hd2 : (P : ℤ) ∣ (k1 - A) - r := by
    exact ⟨(k1 - A) / P, by rw [hr, Int.emod_def]; ring⟩
  have hd3 : (P : ℤ) ∣ ((k : ℤ) - A) - r := by
    have := dvd_add hd1 hd2
    convert this using 1; ring
  obtain ⟨s, hs⟩ := hd3
  have hs0 : 0 ≤ s := by
    by_contra hneg
    rw [not_le] at hneg
    have : (P : ℤ) * s ≤ -P := by nlinarith
    have hkA' : (A : ℤ) ≤ k := by exact_mod_cast hkA
    linarith
  refine ⟨s.toNat, ?_, ?_⟩
  · have hst : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg hs0
    have hlt : s.toNat * P < X := by
      have hkX' : (k : ℤ) < A + X := by exact_mod_cast hkX
      have : ((s.toNat * P : ℕ) : ℤ) < X := by push_cast; rw [hst]; nlinarith
      exact_mod_cast this
    have : s.toNat ≤ X / P := (Nat.le_div_iff_mul_le hP).2 hlt.le
    omega
  · have hst : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg hs0
    have : (k : ℤ) = (A : ℤ) + (r.toNat : ℤ) + P * (s.toNat : ℤ) := by
      rw [hrt, hst]; linarith
    exact_mod_cast this

/-- **Per-class near count (Stage D).** The `k ∈ [A, A+X)` in the class `k ≡ k1 (P)` whose window
`d1((k + c)/D) < η ≤ 1/(2J)` is hit number at most
`(π²/(4J²)) Σ_{a,b<J} ‖Σ_{t < X/P+1} e((a-b) P t / D)‖`. -/
theorem near_class_count (A X P D J : ℕ) (hP : 0 < P) (hD : 0 < D) (hJ : 1 ≤ J) (k1 : ℤ)
    (c η : ℝ) (hη : η ≤ 1 / (2 * (J : ℝ))) :
    (((Ico A (A + X)).filter (fun k : ℕ =>
        (k : ℤ) ≡ k1 [ZMOD (P : ℤ)] ∧ d1 (((k : ℝ) + c) / D) < η)).card : ℝ) ≤
      Real.pi ^ 2 / (4 * (J : ℝ) ^ 2) *
        ∑ a ∈ range J, ∑ b ∈ range J,
          ‖∑ t ∈ range (X / P + 1), ep (((a : ℝ) - b) * (P : ℝ) / D * t)‖ := by
  obtain ⟨k1', hk1'⟩ := class_as_prog A X P hP k1
  have hsub : ((Ico A (A + X)).filter (fun k : ℕ =>
        (k : ℤ) ≡ k1 [ZMOD (P : ℤ)] ∧ d1 (((k : ℝ) + c) / D) < η)) ⊆
      (((range (X / P + 1)).filter
        (fun t : ℕ => d1 ((((k1' + P * t : ℕ) : ℝ) + c) / D) < η))).image
        (fun t => k1' + P * t) := by
    intro k hk
    rw [mem_filter] at hk
    obtain ⟨hkI, hkc, hkd⟩ := hk
    obtain ⟨t, ht, rfl⟩ := hk1' k (by rw [mem_filter]; exact ⟨hkI, hkc⟩)
    rw [mem_image]
    exact ⟨t, by rw [mem_filter, mem_range]; exact ⟨ht, hkd⟩, rfl⟩
  have h1 := card_le_card hsub
  have h2 := h1.trans (card_image_le)
  have h3 : ((((Ico A (A + X)).filter (fun k : ℕ =>
        (k : ℤ) ≡ k1 [ZMOD (P : ℤ)] ∧ d1 (((k : ℝ) + c) / D) < η)).card : ℕ) : ℝ) ≤
      ((((range (X / P + 1)).filter
        (fun t : ℕ => d1 ((((k1' + P * t : ℕ) : ℝ) + c) / D) < η)).card : ℕ) : ℝ) := by
    exact_mod_cast h2
  exact h3.trans (near_count_fejer D P k1' (X / P + 1) J hJ hD c η hη)

end D1220.B3
