import Mathlib
import DigitSums.H1A.GapLetterClose
/-!
# One denominator small: cutting an interval into boxes (v4.3 ll. 958–964)

`major_interval`: from `BoxMajorBound`, an interval `[A, B)` is cut into `⌊(B−A)/Y₀⌋` boxes of
length `Y₀` (each bounded by `box_major`, uniformly `≤ Y₀ σ`) and a remainder of length `< Y₀`
(bounded trivially by `n + 2` per term).
-/

namespace LetterRed

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler
open scoped BigOperators

noncomputable section

/-- For `m < 2^n`, `|weightDn m| ≤ n + 2` (as `D40dGap.abs_weightDn_le`). -/
lemma abs_weightDn_le' {n m : ℕ} (hm : m < 2 ^ n) : |weightDn m| ≤ (n : ℝ) + 2 := by
  unfold weightDn
  have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt m := ArithmeticFunction.vonMangoldt_nonneg
  have hΛn : ArithmeticFunction.vonMangoldt m ≤ (n : ℝ) := by
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      have h1 : ArithmeticFunction.vonMangoldt m ≤ Real.log (m : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log
      have h2 : (m : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast le_of_lt hm
      have h3 : Real.log (m : ℝ) ≤ Real.log ((2 : ℝ) ^ n) := Real.log_le_log hm_pos h2
      have h4 : Real.log ((2 : ℝ) ^ n) = (n : ℝ) * Real.log 2 := by rw [Real.log_pow]
      have h5 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
  split_ifs
  · rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  · rw [sub_zero, abs_of_nonneg hΛ0]; linarith

lemma sum_Ico_blocks (f : ℕ → ℂ) (A Y₀ : ℕ) (K : ℕ) :
    ∑ m ∈ Ico A (A + K * Y₀), f m =
      ∑ i ∈ range K, ∑ m ∈ Ico (A + i * Y₀) (A + i * Y₀ + Y₀), f m := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ← ih, show A + (K + 1) * Y₀ = A + K * Y₀ + Y₀ by ring]
    rw [sum_Ico_consecutive _ (by omega) (by omega)]

theorem major_interval (hbox : GapLetter.BoxMajorBound) :
    ∃ c > (0 : ℝ), ∃ (C : ℝ) (D : ℕ), ∀ (n A B Y₀ J : ℕ) (h0 : ℕ → ℂ) (β σ : ℝ),
      1 ≤ A → A ≤ B → 1 ≤ J → B ≤ 2 ^ n → 1 ≤ Y₀ → 0 ≤ σ →
      (∀ m, h0 (m + 2 ^ J) = h0 m) → (∀ m, ‖h0 m‖ ≤ 1) → |β| * Y₀ ≤ 1 →
      (∀ X : ℕ, A ≤ X + 1 → X < B →
        Real.exp 200 ≤ X ∧ (2 : ℝ) ^ J ≤ (X : ℝ) ^ (1 / 100 : ℝ) ∧
        (X : ℝ) ^ (999 / 1000 : ℝ) ≤ Y₀ ∧ Y₀ ≤ X ∧
        C * Real.log X ^ D *
          ((X : ℝ) ^ (-(1 / 1000) : ℝ) + Real.exp (-(c * Real.log X / GapLetter.Xz (Real.log X))))
          ≤ σ) →
      ‖∑ m ∈ Ico A B, ((weightDn m : ℝ) : ℂ) * h0 m * eC (β * m)‖ ≤
        ((B - A : ℕ) : ℝ) * σ + (Y₀ : ℝ) * ((n : ℝ) + 2) := by
  obtain ⟨c, hc, C, D, hb⟩ := hbox
  refine ⟨c, hc, C, D, ?_⟩
  intro n A B Y₀ J h0 β σ hA hAB hJ hBn hY₀ hσ hper hh0 hβ hX
  set f : ℕ → ℂ := fun m => ((weightDn m : ℝ) : ℂ) * h0 m * eC (β * m) with hf
  set K := (B - A) / Y₀ with hK
  have hKY : K * Y₀ ≤ B - A := Nat.div_mul_le_self _ _
  have hsplit : ∑ m ∈ Ico A B, f m =
      ∑ i ∈ range K, ∑ m ∈ Ico (A + i * Y₀) (A + i * Y₀ + Y₀), f m +
        ∑ m ∈ Ico (A + K * Y₀) B, f m := by
    rw [← sum_Ico_blocks, sum_Ico_consecutive _ (by omega) (by omega)]
  rw [hsplit]
  have hbox_i : ∀ i ∈ range K, ‖∑ m ∈ Ico (A + i * Y₀) (A + i * Y₀ + Y₀), f m‖ ≤ (Y₀ : ℝ) * σ := by
    intro i hi
    have hi' := mem_range.1 hi
    set X := A + i * Y₀ - 1 with hXdef
    have hX1 : X + 1 = A + i * Y₀ := by omega
    have hiK : (i + 1) * Y₀ ≤ K * Y₀ := Nat.mul_le_mul_right _ hi'
    have hXB : X < B := by
      have : i * Y₀ + Y₀ = (i + 1) * Y₀ := by ring
      omega
    obtain ⟨h1, h2, h3, h4, h5⟩ := hX X (by omega) hXB
    have := hb J X Y₀ h0 β hJ h1 h2 h3 (by exact_mod_cast h4) hper hh0 hβ
    rw [hX1] at this
    calc _ ≤ _ := this
      _ = (Y₀ : ℝ) * (C * Real.log X ^ D *
          ((X : ℝ) ^ (-(1 / 1000) : ℝ) + Real.exp (-(c * Real.log X / GapLetter.Xz (Real.log X))))) := by
        ring
      _ ≤ (Y₀ : ℝ) * σ := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)
  have hrest : ‖∑ m ∈ Ico (A + K * Y₀) B, f m‖ ≤ (Y₀ : ℝ) * ((n : ℝ) + 2) := by
    calc _ ≤ ∑ m ∈ Ico (A + K * Y₀) B, ‖f m‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Ico (A + K * Y₀) B, ((n : ℝ) + 2) := by
          refine sum_le_sum fun m hm => ?_
          have hmB := (mem_Ico.1 hm).2
          simp only [hf, norm_mul, eC_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
          have h1 := abs_weightDn_le' (n := n) (m := m) (by omega)
          calc |weightDn m| * ‖h0 m‖ ≤ ((n : ℝ) + 2) * 1 :=
                mul_le_mul h1 (hh0 m) (norm_nonneg _) (by positivity)
            _ = _ := mul_one _
      _ = ((B - (A + K * Y₀) : ℕ) : ℝ) * ((n : ℝ) + 2) := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (Y₀ : ℝ) * ((n : ℝ) + 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : B - (A + K * Y₀) < Y₀ := by
            have := Nat.lt_div_mul_add (a := B - A) (b := Y₀) (by omega)
            rw [← hK] at this; omega
          exact_mod_cast this.le
  calc _ ≤ ‖∑ i ∈ range K, ∑ m ∈ Ico (A + i * Y₀) (A + i * Y₀ + Y₀), f m‖ +
        ‖∑ m ∈ Ico (A + K * Y₀) B, f m‖ := norm_add_le _ _
    _ ≤ ∑ i ∈ range K, (Y₀ : ℝ) * σ + (Y₀ : ℝ) * ((n : ℝ) + 2) :=
        add_le_add (le_trans (norm_sum_le _ _) (sum_le_sum hbox_i)) hrest
    _ ≤ ((B - A : ℕ) : ℝ) * σ + (Y₀ : ℝ) * ((n : ℝ) + 2) := by
        rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc]
        have : (K : ℝ) * Y₀ ≤ ((B - A : ℕ) : ℝ) := by exact_mod_cast hKY
        nlinarith

end

end LetterRed

#print axioms LetterRed.major_interval
