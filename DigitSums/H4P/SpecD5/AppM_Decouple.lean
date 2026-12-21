import Mathlib

/-!
# Hyperbola-to-box decoupling (counting step) for `cor:quad-type2-short` (P4 App. M, proof of (a))

If the endpoints of two real intervals differ by at most `δ`, at most `2δ + 2` integers lie in
exactly one of them. Elementary; used with `δ = (X₀+H) N_loc / n₀²`.
-/

namespace H4P.SpecD5.Decouple

open Finset

/-- integers in a window `[x, x+δ]` number at most `δ+1`. -/
theorem card_window (x δ : ℝ) (hδ : 0 ≤ δ) (K : ℕ) :
    (((range K).filter (fun m : ℕ => x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x + δ)).card : ℝ) ≤ δ + 1 := by
  set F := (range K).filter (fun m : ℕ => x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x + δ)
  by_cases hF : F = ∅
  · simp [hF]; linarith
  obtain ⟨m0, hm0⟩ := Finset.ne_empty_iff_nonempty.1 hF
  have h0 := (Finset.mem_filter.1 hm0).2
  have hx : 0 ≤ x + δ := le_trans (Nat.cast_nonneg _) h0.2
  have sub : F ⊆ Icc ⌈x⌉₊ ⌊x + δ⌋₊ := by
    intro m hm
    have h := (Finset.mem_filter.1 hm).2
    exact Finset.mem_Icc.2 ⟨Nat.ceil_le.2 h.1, Nat.le_floor h.2⟩
  have c := Finset.card_le_card sub
  rw [Nat.card_Icc] at c
  have hf : (⌊x + δ⌋₊ : ℝ) ≤ x + δ := Nat.floor_le hx
  have hc : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have : (F.card : ℝ) ≤ ((⌊x + δ⌋₊ + 1 - ⌈x⌉₊ : ℕ) : ℝ) := by exact_mod_cast c
  by_cases hle : ⌈x⌉₊ ≤ ⌊x + δ⌋₊ + 1
  · rw [Nat.cast_sub hle] at this; push_cast at this; linarith
  · have hz : ⌊x + δ⌋₊ + 1 - ⌈x⌉₊ = 0 := by omega
    rw [hz] at c
    have : F.card = 0 := Nat.le_zero.1 c
    simp [this]; linarith

/-- Symmetric-difference count. -/
theorem card_sdiff (a c a' c' δ : ℝ) (hδ : 0 ≤ δ) (ha : |a - a'| ≤ δ) (hc : |c - c'| ≤ δ) (K : ℕ) :
    ((((range K).filter (fun m : ℕ => a ≤ (m : ℝ) ∧ (m : ℝ) ≤ c)) \
      ((range K).filter (fun m : ℕ => a' ≤ (m : ℝ) ∧ (m : ℝ) ≤ c'))).card : ℝ) ≤ 2 * δ + 2 := by
  have sub : ((range K).filter (fun m : ℕ => a ≤ (m : ℝ) ∧ (m : ℝ) ≤ c)) \
      ((range K).filter (fun m : ℕ => a' ≤ (m : ℝ) ∧ (m : ℝ) ≤ c')) ⊆
      ((range K).filter (fun m : ℕ => a ≤ (m : ℝ) ∧ (m : ℝ) ≤ a + δ)) ∪
      ((range K).filter (fun m : ℕ => c - δ ≤ (m : ℝ) ∧ (m : ℝ) ≤ c - δ + δ)) := by
    intro m hm
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_union] at hm ⊢
    obtain ⟨⟨hr, h1, h2⟩, hn⟩ := hm
    have := abs_le.1 ha; have := abs_le.1 hc
    by_cases p : a' ≤ (m : ℝ)
    · right
      have : ¬ (m : ℝ) ≤ c' := fun q => hn ⟨hr, p, q⟩
      push_neg at this
      refine ⟨hr, ?_, ?_⟩ <;> linarith
    · left
      push_neg at p
      exact ⟨hr, h1, by linarith⟩
  have h1 := Finset.card_le_card sub
  have h2 := Finset.card_union_le ((range K).filter (fun m : ℕ => a ≤ (m : ℝ) ∧ (m : ℝ) ≤ a + δ))
    ((range K).filter (fun m : ℕ => c - δ ≤ (m : ℝ) ∧ (m : ℝ) ≤ c - δ + δ))
  have e1 := card_window a δ hδ K
  have e2 := card_window (c - δ) δ hδ K
  have h3 := h1.trans h2
  have h4 : ((_ : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 h3
  push_cast at h4
  linarith

end H4P.SpecD5.Decouple
