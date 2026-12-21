import DigitSums.H1.D1220.B3PCFNodeB

/-!
# D1220 / (b3): Q13198, PCF-6 window arithmetic (L1) and the near-residue count

Pure arithmetic ingredients for `Node_PCJump`: the lattice-window form of `¬ FarJ` on a cell
`m = rz + b^l k`, and the count of residues `k mod D` whose window `d1((k+c)/D) < η` is hit.
-/

namespace D1220.B3

open SpecB1B5
open scoped BigOperators Classical
open Finset

/-- **L1 (window identity).** For `m = rz + b^l k` and `l + 1 ≤ j`:
`m b / b^j = (k + rz/b^l) / b^(j-1-l)`. -/
theorem window_identity (b l j rz k : ℕ) (hb : 0 < b) (hj : l + 1 ≤ j) :
    (((rz + b ^ l * k : ℕ) : ℝ)) * b / (b : ℝ) ^ j =
      ((k : ℝ) + (rz : ℝ) / (b : ℝ) ^ l) / (b : ℝ) ^ (j - 1 - l) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  obtain ⟨e, rfl⟩ : ∃ e, j = l + 1 + e := ⟨j - (l + 1), by omega⟩
  have h1 : l + 1 + e - 1 - l = e := by omega
  rw [h1]
  push_cast
  field_simp
  ring

/-- **L1.** `¬ FarJ` on the cell is a window condition on `k`. -/
theorem not_farJ_iff_window (b l j rz k r0 : ℕ) (δ : ℝ) (hb : 0 < b) (hj : l + 1 ≤ j) :
    ¬ FarJ b r0 j δ (rz + b ^ l * k) ↔
      d1 (((k : ℝ) + (rz : ℝ) / (b : ℝ) ^ l) / (b : ℝ) ^ (j - 1 - l)) < (r0 : ℝ) * b * δ := by
  unfold FarJ
  rw [window_identity b l j rz k hb hj, not_le]

/-- **Near-residue count.** For `D ≥ 1`, `0 ≤ c ≤ 1`, `η ≥ 0`: at most `2 η D + 2` residues
`k ∈ [0, D)` have `d1((k + c)/D) < η`. -/
theorem near_residue_card (D : ℕ) (hD : 0 < D) (c η : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hη : 0 ≤ η) :
    (((range D).filter (fun k : ℕ => d1 (((k : ℝ) + c) / D) < η)).card : ℝ) ≤ 2 * η * D + 2 := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  set T := ⌈η * D⌉₊ with hT
  have hTle : (T : ℝ) ≤ η * D + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ η * (D : ℝ) by positivity)
    linarith
  have hTge : η * D ≤ T := Nat.le_ceil _
  have hsub : (range D).filter (fun k : ℕ => d1 (((k : ℝ) + c) / D) < η) ⊆
      range T ∪ (range T).image (fun j => D - 1 - j) := by
    intro k hk
    rw [mem_filter, mem_range] at hk
    obtain ⟨hkD, hd⟩ := hk
    have hkR : (k : ℝ) + 1 ≤ D := by exact_mod_cast hkD
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    set x : ℝ := ((k : ℝ) + c) / D with hx
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 := by rw [hx, div_le_one hDR]; linarith
    have hr : round x = 0 ∨ round x = 1 := by
      rcases lt_or_ge x (1/2) with h | h
      · left; rw [round_eq]; apply Int.floor_eq_zero_iff.2; constructor <;> linarith
      · right; rw [round_eq]
        apply Int.floor_eq_iff.2; push_cast; constructor <;> linarith
    unfold d1 at hd
    rw [mem_union, mem_range, mem_image]
    rcases hr with hr | hr
    · left
      rw [hr] at hd
      simp only [Int.cast_zero, sub_zero] at hd
      rw [abs_of_nonneg hx0, hx, div_lt_iff₀ hDR] at hd
      have : (k : ℝ) < T := by nlinarith
      exact_mod_cast this
    · right
      rw [hr] at hd
      simp only [Int.cast_one] at hd
      rw [abs_of_nonpos (by linarith), hx] at hd
      have h2 : (1 : ℝ) - ((k : ℝ) + c) / D < η := by linarith
      have h3 : (D : ℝ) - ((k : ℝ) + c) < η * D := by
        have := mul_lt_mul_of_pos_right h2 hDR
        rw [sub_mul, div_mul_cancel₀ _ hDR.ne'] at this
        linarith
      refine ⟨D - 1 - k, ?_, ?_⟩
      · have : ((D - 1 - k : ℕ) : ℝ) < T := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          push_cast
          linarith
        rw [mem_range]; exact_mod_cast this
      · omega
  calc (((range D).filter (fun k : ℕ => d1 (((k : ℝ) + c) / D) < η)).card : ℝ)
      ≤ ((range T ∪ (range T).image (fun j => D - 1 - j)).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ((range T).card + ((range T).image (fun j => D - 1 - j)).card : ℕ) := by
        exact_mod_cast card_union_le _ _
    _ ≤ (T + T : ℕ) := by
        have := card_image_le (s := range T) (f := fun j => D - 1 - j)
        simp only [card_range] at this ⊢
        exact_mod_cast Nat.add_le_add_left this _
    _ ≤ 2 * η * D + 2 := by push_cast; linarith

/-- `d1((k + c)/D)` depends only on `k mod D`. -/
theorem d1_mod_periodic (D k : ℕ) (hD : 0 < D) (c : ℝ) :
    d1 (((k : ℝ) + c) / D) = d1 ((((k % D : ℕ) : ℝ) + c) / D) := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨q, r, hq, hr⟩ : ∃ q r : ℕ, q = k / D ∧ r = k % D := ⟨_, _, rfl, rfl⟩
  have hk : (k : ℝ) = (D : ℝ) * (q : ℝ) + (r : ℝ) := by
    rw [hq, hr]; exact_mod_cast (Nat.div_add_mod k D).symm
  have e : (((k : ℝ) + c) / D) = (((r : ℝ) + c) / D) + ((q : ℤ) : ℝ) := by
    rw [hk]; push_cast; field_simp; ring
  rw [← hr, e, d1_add_int]

/-- One block of `D` consecutive terms of a progression coprime to `D` meets the near set at most
`2 η D + 2` times. -/
theorem near_prog_block (D P k0 t0 : ℕ) (hD : 0 < D) (hP : Nat.Coprime P D) (c η : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hη : 0 ≤ η) :
    (((Ico t0 (t0 + D)).filter
      (fun t : ℕ => d1 ((((k0 + P * t : ℕ) : ℝ) + c) / D) < η)).card : ℝ) ≤ 2 * η * D + 2 := by
  set S := (Ico t0 (t0 + D)).filter (fun t : ℕ => d1 ((((k0 + P * t : ℕ) : ℝ) + c) / D) < η)
  have hinj : Set.InjOn (fun t => (k0 + P * t) % D) (S : Set ℕ) := by
    intro t ht t' ht' h
    simp only [S, coe_filter, Set.mem_ofPred_eq, mem_Ico] at ht ht'
    have h1 : P * t ≡ P * t' [MOD D] := Nat.ModEq.add_left_cancel' k0 h
    have h2 : t ≡ t' [MOD D] := Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hP) h1
    rcases le_total t' t with hle | hle
    · have := (Nat.modEq_iff_dvd' hle).1 h2.symm
      obtain ⟨m, hm⟩ := this
      have : m = 0 := by
        by_contra hm0
        have : D ≤ D * m := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm0)
        omega
      subst this; omega
    · have := (Nat.modEq_iff_dvd' hle).1 h2
      obtain ⟨m, hm⟩ := this
      have : m = 0 := by
        by_contra hm0
        have : D ≤ D * m := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm0)
        omega
      subst this; omega
  have himg : S.image (fun t => (k0 + P * t) % D) ⊆
      (range D).filter (fun k : ℕ => d1 (((k : ℝ) + c) / D) < η) := by
    intro r hr
    rw [mem_image] at hr
    obtain ⟨t, ht, rfl⟩ := hr
    simp only [S, mem_filter] at ht
    rw [mem_filter, mem_range]
    refine ⟨Nat.mod_lt _ hD, ?_⟩
    rw [← d1_mod_periodic D _ hD c]
    exact ht.2
  have := card_le_card himg
  rw [card_image_of_injOn hinj] at this
  exact (by exact_mod_cast this : (S.card : ℝ) ≤ _).trans (near_residue_card D hD c η hc0 hc1 hη)

/-- **Near count along a progression.** For `P` coprime to `D = b^e` and a progression
`k = k0 + P t`, `t < L`, the number of `t` whose window `d1((k + c)/D) < η` is hit is at most
`(L/D + 1)(2 η D + 2)`. -/
theorem near_prog_card (D P k0 L : ℕ) (hD : 0 < D) (hP : Nat.Coprime P D) (c η : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hη : 0 ≤ η) :
    (((range L).filter
      (fun t : ℕ => d1 ((((k0 + P * t : ℕ) : ℝ) + c) / D) < η)).card : ℝ) ≤
      ((L : ℝ) / D + 1) * (2 * η * D + 2) := by
  have hE : 0 ≤ 2 * η * D + 2 := by positivity
  have hblk : ∀ cc : ℕ, (((Ico 0 (cc * D)).filter
      (fun t : ℕ => d1 ((((k0 + P * t : ℕ) : ℝ) + c) / D) < η)).card : ℝ) ≤ cc * (2 * η * D + 2) := by
    intro cc
    induction cc with
    | zero => simp
    | succ cc ih =>
      have hsplit : Ico 0 ((cc + 1) * D) = Ico 0 (cc * D) ∪ Ico (cc * D) (cc * D + D) := by
        rw [show (cc + 1) * D = cc * D + D by ring]
        exact (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
      rw [hsplit, filter_union]
      set A := (Ico 0 (cc * D)).filter
        (fun t : ℕ => d1 ((((k0 + P * t : ℕ) : ℝ) + c) / D) < η) with hA
      set B := (Ico (cc * D) (cc * D + D)).filter
        (fun t : ℕ => d1 ((((k0 + P * t : ℕ) : ℝ) + c) / D) < η) with hB
      have h2 : (B.card : ℝ) ≤ 2 * η * D + 2 :=
        near_prog_block D P k0 (cc * D) hD hP c η hc0 hc1 hη
      have h1 : ((A ∪ B).card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by
        exact_mod_cast card_union_le A B
      rw [Nat.cast_succ]
      linarith
  set cc := L / D + 1 with hcc
  have hLc : L ≤ cc * D := by
    have := Nat.lt_div_mul_add (a := L) (b := D) hD
    rw [hcc]; nlinarith [Nat.div_add_mod L D, Nat.mod_lt L hD]
  have hsub : (range L).filter (fun t : ℕ => d1 ((((k0 + P * t : ℕ) : ℝ) + c) / D) < η) ⊆
      (Ico 0 (cc * D)).filter (fun t : ℕ => d1 ((((k0 + P * t : ℕ) : ℝ) + c) / D) < η) := by
    intro t ht
    simp only [mem_filter, mem_range, mem_Ico] at ht ⊢
    exact ⟨⟨Nat.zero_le _, by omega⟩, ht.2⟩
  calc _ ≤ (((Ico 0 (cc * D)).filter
      (fun t : ℕ => d1 ((((k0 + P * t : ℕ) : ℝ) + c) / D) < η)).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ cc * (2 * η * D + 2) := hblk cc
    _ ≤ ((L : ℝ) / D + 1) * (2 * η * D + 2) := by
        refine mul_le_mul_of_nonneg_right ?_ hE
        rw [hcc]; push_cast
        have : ((L / D : ℕ) : ℝ) ≤ (L : ℝ) / D := Nat.cast_div_le
        linarith

end D1220.B3
