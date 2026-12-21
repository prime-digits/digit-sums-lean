import DigitSums.H1.D1220.B3PCFJump

/-!
# D1220 / (b3): PCF-7b, `pcf_core`

Reduction of the Type I error of `Node_PCFejer` for one cylinder to
(i) the proved cell bound (`Node_CellTriv`) on the off-jump part and
(ii) the unsigned jump-neighbourhood counting bound at each Fejér scale (hypothesis `hJ`, the residual PCF-6).
-/

namespace D1220.B3

open SpecB1B5
open scoped BigOperators Classical
open Finset

theorem list_sum_le_len_mul {α : Type*} (fs : List α) (t : α → ℝ) (ε : ℝ)
    (h : ∀ p ∈ fs, t p ≤ ε) : (fs.map t).sum ≤ fs.length * ε := by
  induction fs with
  | nil => simp
  | cons p fs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 := h p List.mem_cons_self
    have h2 := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    linarith

theorem sum_term_le {α : Type*} (fs : List α) (t : α → ℝ) (nonex near : α → Prop) (ε : ℝ) (hε : 0 ≤ ε)
    (ht : ∀ p ∈ fs, t p ≤ if nonex p then (if near p then 2 else ε) else 0)
    (K : ℝ) (hK : (fs.length : ℝ) ≤ K) (p0 : α) (hp0 : p0 ∈ fs) (hn0 : nonex p0) (hnr0 : near p0) :
    (fs.map t).sum ≤ (2 + ε * K) *
      (fs.map fun p => if nonex p then (if near p then (1 : ℝ) else 0) else 0).sum := by
  set S := (fs.map fun p => if nonex p then (if near p then (1 : ℝ) else 0) else 0).sum with hS
  have hS1 : 1 ≤ S := by
    have := List.single_le_sum (l := fs.map fun p => if nonex p then (if near p then (1 : ℝ) else 0) else 0)
      (by intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; split_ifs <;> norm_num)
      (if nonex p0 then (if near p0 then (1 : ℝ) else 0) else 0)
      (List.mem_map.mpr ⟨p0, hp0, rfl⟩)
    rwa [if_pos hn0, if_pos hnr0] at this
  have h1 : (fs.map t).sum ≤ (fs.map fun p => ε + 2 * (if nonex p then (if near p then (1 : ℝ) else 0) else 0)).sum := by
    refine List.sum_le_sum fun p hp => ?_
    refine (ht p hp).trans ?_
    by_cases h1 : nonex p <;> by_cases h2 : near p <;> simp [h1, h2] <;> linarith
  have h2 : (fs.map fun p => ε + 2 * (if nonex p then (if near p then (1 : ℝ) else 0) else 0)).sum =
      fs.length * ε + 2 * S := by
    rw [hS, List.sum_map_add, List.sum_map_mul_left]
    simp
  have hK0 : 0 ≤ K := (Nat.cast_nonneg _).trans hK
  have h3 : (fs.length : ℝ) * ε ≤ K * ε := mul_le_mul_of_nonneg_right hK hε
  nlinarith [mul_nonneg hε hK0]


theorem typeISum_split_pred (W : ℕ) (E : ℕ → ℂ) (A : ℕ → Prop) (I : Finset ℕ) (U0 Q0 : ℕ)
    (α : ℕ → ℂ) :
    typeISum W E I U0 Q0 α ≤ typeISum W (fun m => if A m then E m else 0) I U0 Q0 α +
      typeISum W (fun m => if A m then 0 else E m) I U0 Q0 α := by
  have h := typeISum_le_sub_add W E (fun m => if A m then 0 else E m) I U0 Q0 α
  rw [typeISum_congr W I U0 Q0 α (G := fun m => E m - (if A m then 0 else E m)) (G' := fun m => if A m then E m else 0) (fun m _ => by
    split_ifs <;> simp)] at h
  exact h

/-- the cell part -/
theorem cell_part (b r n l : ℕ) (hb : 2 ≤ b) (top rz : ℕ) (htop : top < b ^ l) (hrz : rz < b ^ l)
    (X : ℝ) (hX : 0 ≤ X) (E1 : ℕ → ℂ)
    (hE1 : ∀ m, ‖E1 m‖ ≤ if m / b ^ (n - l) = top ∧ m % b ^ l = rz then X else 0)
    (Lo Ro U0 Q0 : ℕ) (αL : ℕ → ℂ) (CT : ℝ)
    (hCT : ∀ (μ : ℕ → ℕ → ℝ) (Eb : ℕ → ℂ), CellBad b n l μ Eb →
      typeISum (radNat (b * r)) Eb (Finset.Ico Lo Ro) U0 Q0 αL ≤
        CT * ∑ τ ∈ Finset.range (b ^ l), ∑ ρ ∈ Finset.range (b ^ l),
          μ τ ρ * (((b ^ (n - 2 * l) : ℕ) : ℝ) + (U0 : ℝ) * Q0)) :
    typeISum (radNat (b * r)) E1 (Finset.Ico Lo Ro) U0 Q0 αL ≤
      CT * X * (((b ^ (n - 2 * l) : ℕ) : ℝ) + (U0 : ℝ) * Q0) := by
  set μ : ℕ → ℕ → ℝ := fun τ ρ => if τ = top ∧ ρ = rz then X else 0 with hμ
  have hbad : CellBad b n l μ E1 := by
    refine ⟨fun τ ρ => by simp only [hμ]; split_ifs <;> simp [hX], fun m _ _ => ?_⟩
    have := hE1 m
    simpa [hμ] using this
  refine (hCT μ E1 hbad).trans (le_of_eq ?_)
  have hs : ∑ τ ∈ Finset.range (b ^ l), ∑ ρ ∈ Finset.range (b ^ l),
      μ τ ρ * (((b ^ (n - 2 * l) : ℕ) : ℝ) + (U0 : ℝ) * Q0) =
      X * (((b ^ (n - 2 * l) : ℕ) : ℝ) + (U0 : ℝ) * Q0) := by
    rw [Finset.sum_eq_single top (fun τ _ hτ => ?_) (fun h => absurd (Finset.mem_range.mpr htop) h)]
    · rw [Finset.sum_eq_single rz (fun ρ _ hρ => ?_) (fun h => absurd (Finset.mem_range.mpr hrz) h)]
      · simp [hμ]
      · simp [hμ, hρ]
    · exact Finset.sum_eq_zero fun ρ _ => by simp [hμ, hτ]
  rw [hs]; ring

/-- the jump part -/
theorem jump_part {β : Type*} (W : ℕ) (fs : List β) (nonex : β → Prop) (hp : β → ℕ → ℝ)
    (c BJ K : ℝ) (hc : 0 ≤ c) (hfs : (fs.length : ℝ) ≤ K) (hBJ : 0 ≤ BJ)
    (I : Finset ℕ) (U0 Q0 : ℕ) (w : ℕ → ℝ)
    (hb : ∀ p ∈ fs, nonex p → typeIAbs W (hp p) I U0 Q0 w ≤ BJ) (E2 : ℕ → ℂ) (αL : ℕ → ℂ)
    (hw : ∀ u, ‖αL u‖ ≤ w u)
    (hGH : ∀ m ∈ I, ‖E2 m‖ ≤ (fs.map fun p => (if nonex p then c else 0) * hp p m).sum) :
    typeISum W E2 I U0 Q0 αL ≤ c * (K * BJ) := by
  refine (typeISum_le_typeIAbs W E2 _ I U0 Q0 αL w hw hGH).trans ?_
  refine (typeIAbs_list_le fs (fun p => if nonex p then c else 0) (fun p _ => by split_ifs <;> simp [hc])
    hp W I U0 Q0 w).trans ?_
  have : ∀ p ∈ fs, (if nonex p then c else 0) * typeIAbs W (hp p) I U0 Q0 w ≤ c * BJ := by
    intro p hp'
    by_cases hn : nonex p
    · rw [if_pos hn]; exact mul_le_mul_of_nonneg_left (hb p hp' hn) hc
    · rw [if_neg hn, zero_mul]; exact mul_nonneg hc hBJ
  refine (list_sum_le_len_mul fs _ (c * BJ) this).trans ?_
  have : (fs.length : ℝ) * (c * BJ) ≤ K * (c * BJ) := mul_le_mul_of_nonneg_right hfs (mul_nonneg hc hBJ)
  linarith

end D1220.B3
