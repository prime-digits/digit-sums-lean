import DigitSums.D8Coverage

/-!
# D8 Theorem conjC-all-n (a), literal Table 1 Row 3

Paper: D8, Theorem `pvcc-thm:conjC-all-n`(a) with Table 1 Row 3 as printed (6.4 count, `(ln L)^3 - 1`).
`Row3P` is that row; it implies `D8Coverage.Row3` (Corollary B2's hypothesis), and `coverage_paper` is the
literal coverage statement. (Proof by the fidelity referee REF16, moved here from its test file.)
-/

namespace DigitSums
namespace D8CoveragePaper
open DigitSums.D8Coverage Finset
set_option autoImplicit false

/-- Row 3 exactly as printed in Table 1 (6.4 count, `(ln L)^3 - 1`). -/
def Row3P (T₂ : ℕ → ℝ) (n L : ℕ) : Prop :=
  (Tj n L (cL2 L) (c2L3 L) : ℝ) ≤ Real.log L ^ 3 - 1 ∧
    T₂ L ≤ (Tj n L (c2L3 L) ((L : ℝ) - cLog6 L) : ℝ)
theorem row3P_imp_row3 {T₂ : ℕ → ℝ} {n L : ℕ} (h : Row3P T₂ n L) : Row3 T₂ n L := by
  refine ⟨?_, h.2⟩
  have := Tp_le_Tj_add_one n L (cL2 L) (c2L3 L)
  have h' : (Tp n L (cL2 L) (c2L3 L) : ℝ) ≤ Tj n L (cL2 L) (c2L3 L) + 1 := by exact_mod_cast this
  linarith [h.1]
theorem coverage_paper (κ C_IV C₄ : ℝ) (T₂ : ℕ → ℝ)
    (hT₂ : ∃ L₁ : ℕ, ∀ L ≥ L₁, T₂ L ≤ C_IV * Real.log L ^ 4) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ,
      Row1 κ n L ∨ Row2 n L ∨ Row3P T₂ n L ∨ Row4 (C_IV + 1) C₄ n L ∨ Row5 κ (C_IV + 1) C₄ n L := by
  obtain ⟨L₁, hL₁⟩ := hT₂
  refine ⟨max L₁ (max ⌈Real.exp (cWS + 1)⌉₊ 14), ?_⟩
  intro L hL n
  have hL1 : L₁ ≤ L := le_trans (le_max_left _ _) hL
  have hLe : ⌈Real.exp (cWS + 1)⌉₊ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL14 : 14 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  set x := Real.log L with hx
  have hxM : cWS + 1 ≤ x := by
    have h1 : Real.exp (cWS + 1) ≤ (L : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hLe)
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hcWS : (0 : ℝ) ≤ cWS := by unfold cWS; norm_num
  have hx1 : 1 ≤ x := by linarith
  -- the two inequalities between powers of `ln L`
  have hc2 : (2 : ℝ) ≤ cWS := by unfold cWS; norm_num
  have hx2 : 1 ≤ x ^ 2 := by nlinarith
  have hP3 : cWS * x ^ 2 + 1 ≤ x ^ 3 := by
    have h := mul_le_mul_of_nonneg_right hxM (sq_nonneg x)
    have e3 : x ^ 3 = x * x ^ 2 := by ring
    rw [e3]; linarith
  have hP4 : cWS * x ^ 2 + 2 < x ^ 4 := by
    have h1 : (cWS + 1) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith) hxM 2
    have h2 : cWS + 3 ≤ x ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg x)
    have e4 : x ^ 4 = x ^ 2 * x ^ 2 := by ring
    rw [e4]; linarith
  have hT2L := hL₁ L hL1
  by_cases r1 : Row1 κ n L
  · exact Or.inl r1
  by_cases r2 : Row2 n L
  · exact Or.inr (Or.inl r2)
  have r2' : (Tj n L ((L : ℝ) / 2) (0.74 * L) : ℝ) < cWS * x ^ 2 := by
    unfold Row2 at r2; push Not at r2; exact r2
  -- the first piece of Row 3
  have hT1 : (Tj n L (cL2 L) (c2L3 L) : ℝ) < cWS * x ^ 2 := by
    have : Tj n L (cL2 L) (c2L3 L) ≤ Tj n L ((L : ℝ) / 2) (0.74 * L) :=
      Tj_mono' (by unfold cL2; exact Nat.le_ceil _) (c2L3_le hL14)
    exact lt_of_le_of_lt (by exact_mod_cast this) r2'
  have r3a : (Tj n L (cL2 L) (c2L3 L) : ℝ) ≤ x ^ 3 - 1 := by linarith
  by_cases r3b : T₂ L ≤ (Tj n L (c2L3 L) ((L : ℝ) - cLog6 L) : ℝ)
  · exact Or.inr (Or.inr (Or.inl ⟨r3a, r3b⟩))
  push Not at r3b
  -- the first part of Row 4
  have hy : 0 ≤ x ^ 6 := by positivity
  have r4a : (Tj n L ((L : ℝ) / 2) ((L : ℝ) - x ^ 6) : ℝ) < (C_IV + 1) * x ^ 4 := by
    have h := Tj_three_pieces n L hy
    have h' : (Tj n L ((L : ℝ) / 2) ((L : ℝ) - x ^ 6) : ℝ) ≤
        Tj n L (cL2 L) (c2L3 L) + Tj n L (c2L3 L) ((L : ℝ) - cLog6 L) + 2 := by
      unfold cLog6; exact_mod_cast h
    nlinarith
  by_cases r4b : C₄ * x ^ 13 ≤ (Tj n L (0.26 * L) ((L : ℝ) / 2) : ℝ)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r4a, r4b⟩)))
  push Not at r4b
  refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_, r4b⟩)))
  · unfold Row1 at r1; push Not at r1; exact r1
  · have hmono : Tj n L ((L : ℝ) / 2) ((L : ℝ) - cLog6 L) ≤
        Tj n L ((L : ℝ) / 2) ((L : ℝ) - x ^ 6) := by
      apply Tj_mono' le_rfl
      unfold cLog6
      have := Nat.le_ceil (x ^ 6)
      linarith
    exact lt_of_le_of_lt (by exact_mod_cast hmono) r4a


-- Coverage instance (non-vacuity of the hypothesis on T₂)

end D8CoveragePaper
end DigitSums

#print axioms DigitSums.D8CoveragePaper.coverage_paper
#print axioms DigitSums.D8CoveragePaper.row3P_imp_row3
