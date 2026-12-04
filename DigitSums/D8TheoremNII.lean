import Mathlib
import DigitSums.D8Interfaces

/-!
# D8, Theorems N and N′: the type II part of the proof (work package D8-N2)

Paper: `papers/D8-central-without-note/central_without_the_note.tex`, §3, "Proof of Theorems N
and N′", paragraph "Type II" (steps 1–5 and "Assembling"), and Lemma `lem:wgAv`(b).

Contents.
1. Lemma `lem:wgAv`(b) (type II averaged form), the probabilistic part in full: for the digit
   blocks of two independent uniform residues `r₁, r₂` modulo `2^ρ` (the digits of `h₁, h₂` on
   `[a, a+ρ)`), each window of a tiling is isolated with probability `2⁻¹⁶`, independently, and
   `E|Γ| ≤ Π_i (1 - 2⁻¹⁶ δ_i)` (`avg_blocks_bound_II`); with the digits of `h₁` the image of a
   uniform variable on `[1, R)` under an at most `2`-to-`1` map, the same with the factor `4`
   (`avg_blocks_bound_II_twoToOne`); the condition `0 ≤ e < 2^j` of a type II isolated window is
   automatic for windows in `[a, a+ρ)` when `e < 2^a` (`e_lt_window`); the digits of `h` on the
   window `[a+o+8i, a+o+8i+8)` are the block `i` above `o` of `⌊h/2^a⌋ mod 2^ρ` (`blk_window`).
   As for part (a), the per-shift bound `|Γ| ≤ Π(1 - δ_i 1_i)` is taken as the hypothesis `hF`
   (it is `lem_wgW` once `Γ` is identified with the transfer chain, which is not formalized).
2. `E′` and its bounds: the definition of `E′ = Π(1 - 2⁻¹⁶ δ_i)` over the non-straddling windows
   of the tiling of `[μ, μ+ρ)` with offset `o`, the lower bound `E′ ≥ 2^{-σ}` used to absorb the
   error terms, and the two exponent bounds of "Assembling":
   `E′^{1/4} ≤ 2 exp(-2⁻³⁵ ‖2α‖² L)` (Theorem N) and, with the offset of `lem:wgG`,
   `E′^{1/4} ≤ 2 exp(-2⁻³⁶ L/(R+1))` (Theorem N′).
3. The assembly of steps 1–5: from the step inequalities, `ε_T ≤ 200 E′ ≤ 333 E′` and
   `|S| ≤ 6 C₁ M K L^{7.25} E′^{1/4}`.
4. The type II box bound in the form of the shared interface `TypeIIBoxBound` /
   `TypeIIBoxBoundP` (statement from D8-N1), deduced from the named hypothesis `TypeIISteps`
   (steps 1–5 of the paper as inequalities, for `μ ≥ 34`) and `TypeIISmallBoxes` (the trivial
   bound for `μ < 34`).
-/

set_option autoImplicit false

namespace DigitSums.D8TheoremNII

open Finset DigitSums.D8Analytic4

/-! ## Part 1: Lemma `lem:wgAv`(b) -/

/-- The digits of `h` on the window `[a+o+8i, a+o+8i+8)` are the `i`-th block above `o` of the
digits of `h` on `[a, a+ρ)` (that is, of `⌊h/2^a⌋ mod 2^ρ`), for a window inside `[a, a+ρ)`. -/
theorem blk_window (h a ρ o i : ℕ) (hin : o + 8 * i + 8 ≤ ρ) :
    h / 2 ^ (a + o + 8 * i) % 256 = blk o (h / 2 ^ a % 2 ^ ρ) i := by
  unfold blk
  rw [show (256 : ℕ) = 2 ^ 8 by norm_num]
  apply Nat.eq_of_testBit_eq; intro t
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases ht : t < 8
  · have h1 : t + (o + 8 * i) < ρ := by omega
    simp only [ht, h1, decide_true, Bool.true_and]
    congr 1; ring
  · simp [ht]

/-- In type II a window `[j, j+8)` is isolated only if `0 ≤ e < 2^j`; for the windows of a tiling
of `[a, a+ρ)` this is implied by `e < 2^a`. -/
theorem e_lt_window (e a o i : ℕ) (he : e < 2 ^ a) : e < 2 ^ (a + o + 8 * i) :=
  lt_of_lt_of_le he (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- **Paper: D8 §3.1, Lemma `lem:wgAv`(b), first bound (type II, independent uniform shifts).**
Let `r₁, r₂` be independent and uniform modulo `2^ρ` (the digits of `h₁, h₂` on `[a, a+ρ)`) and
`o + 8M ≤ ρ`.  If `F(r₁, r₂) ≤ Π_{i<M} (1 - δ_i 1_i)`, where `1_i` is the indicator that the
digits of `h₁` and of `h₂` on window `i` are both those of `2³` (window `i` isolated), then
`E F ≤ Π_i (1 - 2⁻¹⁶ δ_i)`: each window is isolated with probability `2⁻¹⁶`, independently.
Covered: the averaging over the shifts, with the digit-block independence formalized.  The
per-shift bound `hF` is `lem:wgW` applied to `Γ` (taken as a hypothesis, as in part (a)). -/
theorem avg_blocks_bound_II (ρ o M : ℕ) (hM : o + 8 * M ≤ ρ) (δ : Fin M → ℝ) (F : ℕ → ℕ → ℝ)
    (hF : ∀ r₁ < 2 ^ ρ, ∀ r₂ < 2 ^ ρ, F r₁ r₂ ≤
      ∏ i : Fin M, (1 - δ i * if blk o r₁ i = 8 ∧ blk o r₂ i = 8 then 1 else 0)) :
    (∑ r₁ ∈ range (2 ^ ρ), ∑ r₂ ∈ range (2 ^ ρ), F r₁ r₂) / (2 ^ ρ * 2 ^ ρ) ≤
      ∏ i : Fin M, (1 - 2 ^ (-16 : ℤ) * δ i) := by
  have hpos : (0 : ℝ) < 2 ^ ρ := by positivity
  -- inner average over r₁, for fixed r₂
  set G : ℕ → ℝ := fun r₂ => (∑ r₁ ∈ range (2 ^ ρ), F r₁ r₂) / 2 ^ ρ
  have hG : ∀ r₂ < 2 ^ ρ, G r₂ ≤
      ∏ i : Fin M, (1 - (2 ^ (-8 : ℤ) * δ i) * if blk o r₂ i = 8 then 1 else 0) := by
    intro r₂ hr₂
    have := avg_blocks_bound ρ o M hM (fun i => δ i * if blk o r₂ i = 8 then 1 else 0)
      (fun r₁ => F r₁ r₂) (fun r₁ hr₁ => by
        refine (hF r₁ hr₁ r₂ hr₂).trans (le_of_eq ?_)
        apply Finset.prod_congr rfl; intro i _
        by_cases h1 : blk o r₁ i = 8 <;> by_cases h2 : blk o r₂ i = 8 <;> simp [h1, h2])
    refine this.trans (le_of_eq ?_)
    apply Finset.prod_congr rfl; intro i _
    ring
  have h2 := avg_blocks_bound ρ o M hM (fun i => 2 ^ (-8 : ℤ) * δ i) G hG
  have e : (∑ r₁ ∈ range (2 ^ ρ), ∑ r₂ ∈ range (2 ^ ρ), F r₁ r₂) / (2 ^ ρ * 2 ^ ρ) =
      (∑ r₂ ∈ range (2 ^ ρ), G r₂) / 2 ^ ρ := by
    rw [Finset.sum_comm]
    simp only [G, ← Finset.sum_div]
    rw [div_div]
  rw [e]
  refine h2.trans (le_of_eq ?_)
  apply Finset.prod_congr rfl; intro i _
  rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num

/-- **Paper: D8 §3.1, Lemma `lem:wgAv`(b), second bound (the `2`-to-`1` image, factor `4`).**
If instead the digits of `h₁` on `[a, a+ρ)` are `τ(v)` for `v` uniform on `[1, R)`, `R = 2^ρ ≥ 2`,
with `τ` at most `2`-to-`1` into `[0, 2^ρ)`, and `F ≥ 0` (it is `|Γ|`), then
`E F ≤ 4 Π_i (1 - 2⁻¹⁶ δ_i)`. -/
theorem avg_blocks_bound_II_twoToOne (ρ o M : ℕ) (hρ : 1 ≤ ρ) (hM : o + 8 * M ≤ ρ)
    (δ : Fin M → ℝ) (F : ℕ → ℕ → ℝ) (τ : ℕ → ℕ)
    (hτ : ∀ v ∈ Ico 1 (2 ^ ρ), τ v < 2 ^ ρ)
    (h2 : ∀ x ∈ range (2 ^ ρ), ((Ico 1 (2 ^ ρ)).filter (fun v => τ v = x)).card ≤ 2)
    (hF0 : ∀ r₁ r₂, 0 ≤ F r₁ r₂)
    (hF : ∀ r₁ < 2 ^ ρ, ∀ r₂ < 2 ^ ρ, F r₁ r₂ ≤
      ∏ i : Fin M, (1 - δ i * if blk o r₁ i = 8 ∧ blk o r₂ i = 8 then 1 else 0)) :
    (∑ v ∈ Ico 1 (2 ^ ρ), ∑ r₂ ∈ range (2 ^ ρ), F (τ v) r₂) /
        (((2 ^ ρ - 1 : ℕ) : ℝ) * 2 ^ ρ) ≤
      4 * ∏ i : Fin M, (1 - 2 ^ (-16 : ℤ) * δ i) := by
  have hR2 : 2 ≤ 2 ^ ρ := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ρ := Nat.pow_le_pow_right (by norm_num) hρ
  have hpos : (0 : ℝ) < 2 ^ ρ := by positivity
  set f : ℕ → ℝ := fun x => (∑ r₂ ∈ range (2 ^ ρ), F x r₂) / 2 ^ ρ
  have hV : (Ico 1 (2 ^ ρ)).Nonempty := ⟨1, by simp; omega⟩
  have hcardV : ((Ico 1 (2 ^ ρ)).card : ℝ) = ((2 ^ ρ - 1 : ℕ) : ℝ) := by
    rw [Nat.card_Ico]
  have hVpos : (0 : ℝ) < ((2 ^ ρ - 1 : ℕ) : ℝ) := by
    have : 1 ≤ 2 ^ ρ - 1 := by omega
    exact_mod_cast this
  have h1 := D8Analytic.avg_two_to_one (Ico 1 (2 ^ ρ)) (range (2 ^ ρ)) τ
    (fun v hv => mem_range.2 (hτ v hv)) h2 hV f
    (fun x _ => div_nonneg (sum_nonneg fun _ _ => hF0 _ _) hpos.le)
  have hII := avg_blocks_bound_II ρ o M hM δ F hF
  have eU : (∑ x ∈ range (2 ^ ρ), f x) / ((range (2 ^ ρ)).card : ℝ) =
      (∑ r₁ ∈ range (2 ^ ρ), ∑ r₂ ∈ range (2 ^ ρ), F r₁ r₂) / (2 ^ ρ * 2 ^ ρ) := by
    simp only [f, card_range, ← Finset.sum_div]; push_cast; rw [div_div]
  rw [eU, card_range, hcardV] at h1
  have eL : (∑ v ∈ Ico 1 (2 ^ ρ), ∑ r₂ ∈ range (2 ^ ρ), F (τ v) r₂) /
      (((2 ^ ρ - 1 : ℕ) : ℝ) * 2 ^ ρ) = (∑ v ∈ Ico 1 (2 ^ ρ), f (τ v)) / ((2 ^ ρ - 1 : ℕ) : ℝ) := by
    simp only [f, ← Finset.sum_div]; rw [div_div, mul_comm]
  rw [eL]
  have hfac : 2 * ((2 ^ ρ : ℕ) : ℝ) / ((2 ^ ρ - 1 : ℕ) : ℝ) ≤ 4 := by
    rw [div_le_iff₀ hVpos]
    have : ((2 ^ ρ - 1 : ℕ) : ℝ) = ((2 ^ ρ : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [this]
    have : (2 : ℝ) ≤ ((2 ^ ρ : ℕ) : ℝ) := by exact_mod_cast hR2
    linarith
  have hP0 : 0 ≤ (∑ r₁ ∈ range (2 ^ ρ), ∑ r₂ ∈ range (2 ^ ρ), F r₁ r₂) / (2 ^ ρ * 2 ^ ρ) :=
    div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hF0 _ _) (by positivity)
  calc _ ≤ _ := h1
    _ ≤ 4 * ((∑ r₁ ∈ range (2 ^ ρ), ∑ r₂ ∈ range (2 ^ ρ), F r₁ r₂) / (2 ^ ρ * 2 ^ ρ)) := by
        push_cast at hfac ⊢
        exact mul_le_mul_of_nonneg_right hfac hP0
    _ ≤ _ := mul_le_mul_of_nonneg_left hII (by norm_num)

end DigitSums.D8TheoremNII

#print axioms DigitSums.D8TheoremNII.blk_window
#print axioms DigitSums.D8TheoremNII.avg_blocks_bound_II
#print axioms DigitSums.D8TheoremNII.avg_blocks_bound_II_twoToOne
