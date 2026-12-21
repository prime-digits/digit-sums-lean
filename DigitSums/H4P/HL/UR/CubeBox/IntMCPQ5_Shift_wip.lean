import Mathlib
open Finset
open scoped Classical

theorem card_filter_shift_le (N : ℕ) (c : ℤ) (G : ℤ → Prop) :
    (((Finset.range N).filter (fun x : ℕ => ¬ G ((x : ℤ) + c))).card : ℝ) ≤
      (((Finset.range N).filter (fun x : ℕ => ¬ G (x : ℤ))).card : ℝ) + 2 * |(c : ℝ)| := by
  classical
  -- image in ℤ
  set A := (Finset.range N).filter (fun x : ℕ => ¬ G ((x : ℤ) + c)) with hA
  set B := (Finset.range N).filter (fun x : ℕ => ¬ G (x : ℤ)) with hB
  set f : ℕ → ℤ := fun x => (x : ℤ) + c
  have hinj : Set.InjOn f A := fun a _ b _ h => by simpa [f] using h
  have hAc : A.card = (A.image f).card := (Finset.card_image_of_injOn hinj).symm
  set Bz := B.image (fun x : ℕ => (x : ℤ))
  have hBz : Bz.card = B.card := Finset.card_image_of_injective _ Nat.cast_injective
  set E := Finset.Ico (-|c|) 0 ∪ Finset.Ico (N : ℤ) ((N : ℤ) + |c|)
  have hsub : A.image f ⊆ Bz ∪ E := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    have hx' := Finset.mem_filter.1 hx
    have hxN : x < N := Finset.mem_range.1 hx'.1
    by_cases h0 : 0 ≤ (x : ℤ) + c ∧ (x : ℤ) + c < N
    · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨((x : ℤ) + c).toNat, ?_, ?_⟩)
      · refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩
        rw [Int.toNat_of_nonneg h0.1]; exact hx'.2
      · show (((x : ℤ) + c).toNat : ℤ) = (x : ℤ) + c
        exact Int.toNat_of_nonneg h0.1
    · refine Finset.mem_union_right _ ?_
      simp only [E, f, Finset.mem_union, Finset.mem_Ico]
      rcases lt_or_ge ((x : ℤ) + c) 0 with hl | hl
      · left; constructor <;> cases abs_cases c <;> omega
      · right; constructor <;> cases abs_cases c <;> omega
  have hcard := Finset.card_le_card hsub
  have hE : (E.card : ℤ) ≤ 2 * |c| := by
    have := Finset.card_union_le (Finset.Ico (-|c|) 0) (Finset.Ico (N : ℤ) ((N : ℤ) + |c|))
    simp only [Int.card_Ico] at this
    have h1 : (0 - -|c|).toNat = |c|.toNat := by congr 1; ring
    have h2 : ((N : ℤ) + |c| - (N : ℤ)).toNat = |c|.toNat := by congr 1; ring
    rw [h1, h2] at this
    have h3 : ((|c|.toNat : ℕ) : ℤ) = |c| := Int.toNat_of_nonneg (abs_nonneg c)
    have : (E.card : ℤ) ≤ ((|c|.toNat + |c|.toNat : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at this; omega
  have hu := Finset.card_union_le Bz E
  have hfin : (A.card : ℤ) ≤ B.card + 2 * |c| := by
    have : A.card ≤ Bz.card + E.card := hAc ▸ (hcard.trans hu)
    rw [hBz] at this
    have : (A.card : ℤ) ≤ (B.card : ℤ) + (E.card : ℤ) := by exact_mod_cast this
    linarith
  have : ((A.card : ℤ) : ℝ) ≤ ((B.card + 2 * |c| : ℤ) : ℝ) := by exact_mod_cast hfin
  push_cast at this
  exact this
