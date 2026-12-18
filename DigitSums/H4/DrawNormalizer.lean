import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs

open Finset

namespace H4

theorem draw_normalizer (G K : ℕ) (hG : 1 ≤ G) (f δ : Fin K → ℝ)
    (hδ : ∀ α, 0 < δ α ∧ δ α ≤ 1) :
    (G : ℝ) ≤ (((Finset.Ioo (-(G : ℤ)) G).filter
        (fun s : ℤ => ∀ α, dist1 (f α * s) ≤ δ α)).card : ℝ) * ∏ α, (⌈2 / δ α⌉₊ : ℝ) := by
  classical
  set S : Finset ℤ := (Finset.Ioo (-(G : ℤ)) G).filter (fun s : ℤ => ∀ α, dist1 (f α * (s : ℝ)) ≤ δ α) with hS
  set m : Fin K → ℕ := fun α => ⌈2 / δ α⌉₊ with hm
  have hmpos : ∀ α, 0 < m α := fun α => by
    simp only [hm]
    exact Nat.ceil_pos.mpr (div_pos two_pos (hδ α).1)
  have hmδ : ∀ α, 2 / δ α ≤ (m α : ℝ) := fun α => Nat.le_ceil _
  set box : ℕ → (Fin K → ℕ) := fun t α => ⌊(m α : ℝ) * Int.fract (f α * (t : ℝ))⌋₊ with hbox
  set T : Finset (Fin K → ℕ) := Fintype.piFinset (fun α => range (m α)) with hT
  have hTcard : T.card = ∏ α, m α := by
    simp [hT, Fintype.card_piFinset]
  have hmaps : ∀ t ∈ range G, box t ∈ T := by
    intro t _
    simp only [hT, Fintype.mem_piFinset, mem_range]
    intro α
    have hmα : (0 : ℝ) < m α := by exact_mod_cast hmpos α
    have := Int.fract_lt_one (f α * (t : ℝ))
    simp only [hbox]
    rw [Nat.floor_lt (mul_nonneg hmα.le (Int.fract_nonneg _))]
    calc (m α : ℝ) * Int.fract (f α * (t : ℝ)) < (m α : ℝ) * 1 :=
          mul_lt_mul_of_pos_left this hmα
      _ = m α := mul_one _
  have hTne : T.Nonempty := by
    refine ⟨fun _ => 0, ?_⟩
    simp only [hT, Fintype.mem_piFinset, mem_range]
    exact fun α => hmpos α
  have hmain : (G : ℕ) ≤ S.card * ∏ α, m α := by
    by_contra hlt
    rw [not_le] at hlt
    have hle : T.card * S.card < (range G).card := by
      rw [hTcard, card_range]
      nlinarith
    obtain ⟨y, hyT, hy⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hle
    set F := (range G).filter (fun t => box t = y) with hF
    have hFne : F.Nonempty := by
      rw [← card_pos]; omega
    obtain ⟨t0, ht0⟩ := hFne
    have ht0G : t0 < G := by
      have := (mem_filter.mp ht0).1; simpa using this
    have ht0y : box t0 = y := (mem_filter.mp ht0).2
    have hinj : F.card ≤ S.card := by
      apply card_le_card_of_injOn (fun t : ℕ => (t : ℤ) - t0)
      · intro t ht
        have htG : t < G := by
          have := (mem_filter.mp ht).1; simpa using this
        have hty : box t = y := (mem_filter.mp ht).2
        simp only [Finset.mem_coe, hS, mem_filter, mem_Ioo]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        intro α
        have h1 : box t α = box t0 α := by rw [hty, ht0y]
        simp only [hbox] at h1
        have hmα : (0 : ℝ) < m α := by exact_mod_cast hmpos α
        set x := Int.fract (f α * (t : ℝ))
        set x0 := Int.fract (f α * (t0 : ℝ))
        have hx : 0 ≤ (m α : ℝ) * x := mul_nonneg hmα.le (Int.fract_nonneg _)
        have hx0 : 0 ≤ (m α : ℝ) * x0 := mul_nonneg hmα.le (Int.fract_nonneg _)
        have hfl := Nat.floor_le hx
        have hfl' := Nat.lt_floor_add_one ((m α : ℝ) * x)
        have hfl0 := Nat.floor_le hx0
        have hfl0' := Nat.lt_floor_add_one ((m α : ℝ) * x0)
        rw [h1] at hfl hfl'
        have hdiff : |(m α : ℝ) * x - (m α : ℝ) * x0| < 1 := by
          rw [abs_lt]; constructor <;> linarith
        have hdiff2 : |x - x0| < 1 / (m α : ℝ) := by
          have : (m α : ℝ) * (x - x0) = (m α : ℝ) * x - (m α : ℝ) * x0 := by ring
          rw [lt_div_iff₀ hmα]
          have h3 : |x - x0| * (m α : ℝ) = |(m α : ℝ) * (x - x0)| := by
            rw [abs_mul, abs_of_pos hmα, mul_comm]
          rw [h3, this]
          exact hdiff
        have hδα := hδ α
        have hle1 : 1 / (m α : ℝ) ≤ δ α / 2 := by
          have := hmδ α
          rw [div_le_iff₀ hδα.1] at this
          rw [div_le_iff₀ hmα]
          nlinarith [hδα.1]
        have hint : f α * (((t : ℤ) - t0 : ℤ) : ℝ) - (⌊f α * (t : ℝ)⌋ - ⌊f α * (t0 : ℝ)⌋ : ℤ)
            = x - x0 := by
          simp only [x, x0, Int.fract]
          push_cast
          ring
        unfold dist1
        calc |f α * (((t : ℤ) - t0 : ℤ) : ℝ) - round (f α * (((t : ℤ) - t0 : ℤ) : ℝ))|
            ≤ |f α * (((t : ℤ) - t0 : ℤ) : ℝ) - (⌊f α * (t : ℝ)⌋ - ⌊f α * (t0 : ℝ)⌋ : ℤ)| :=
              round_le _ _
          _ = |x - x0| := by rw [hint]
          _ ≤ δ α := by linarith
      · intro a _ b _ hab
        simpa using hab
    omega
  have : (G : ℝ) ≤ ((S.card * ∏ α, m α : ℕ) : ℝ) := by exact_mod_cast hmain
  simpa [hm] using this

end H4
