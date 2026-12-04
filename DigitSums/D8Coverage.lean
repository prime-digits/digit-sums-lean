import Mathlib
import DigitSums.FewRuns

/-!
# D8 Section 6.4: the case table for Conjecture C at every large `n` (work package W7f)

Paper: `papers/D8-central-without-note/central_without_the_note.tex`, Subsection
`pv-sec-conjC` ("Every large `n`: double-collar peeling and the case table").

Part 1. The transition counts. `Tj n L a b` is the paper's `T(n; [a, b))` in the convention of
Subsections 6.3 and 6.4: the number of `j` with `j, j + 1 ∈ [a, b)` and `n_j ≠ n_{j+1}`.
`Tp n L a b` is the convention of Section 5 (WG15) and of Subsection 6.1 (line "For any interval
`W ⊂ [0, L-1)`, let `T(n; W) := #{p ∈ W : n_p ≠ n_{p+1}}`"): positions `p ∈ [a, b)` with
`p ≤ L - 2`. They differ by at most one (`Tj_le_Tp`, `Tp_le_Tj_add_one`).

Part 2. The five rows of Table `pvcc-tab:cases` as predicates (`Row1` … `Row5`) and the coverage
statement of Theorem `pvcc-thm:conjC-all-n` (a) (`coverage`): for every large `L`, every `n`
satisfies at least one row. This is pure combinatorics on binary digit strings.

Part 3. The deduction of Theorem `pvcc-thm:conjC-all-n` (b) from the five row results, taken as
named hypotheses (`ThmRpoly`, `CorWSBand`, `CorB2`, `MidBand`, `Residual`) together with the
assembly step through Theorems N and Z (`AssemblyNZ`) that the paper's proof uses for Rows 3, 4
(`conjC_every_large_n`, `conjC_every_large_n_exists`).

Part 4. Lemma `pvcc-lem:double-collar`: the exact identity
`(-1)^{s(x)+s(n-x)} = ε F_hi(x) F_mid(x) H_bot(x mod 2^t)` for every `x ∈ [0, n] \ E`
(`double_collar_identity`), with explicit `F_hi`, `F_mid`, `H_bot`, `ε`, the statement that
`F_hi`, `F_mid` depend only on the stated bits, and the bound on `|E|` (`card_E_le`).
The discrete Wiener-norm bound for `F_hi F_mid` is not formalized.
-/

set_option autoImplicit false

namespace DigitSums.D8Coverage

open Finset

/-! ## Part 1: transition counts -/

/-- `T(n; [a, b))` in the convention of Subsections 6.3–6.4: the number of integers `j` with
`j, j+1 ∈ [a, b)` and `n_j ≠ n_{j+1}`. The count is over `j < L`; for `b ≤ L` (every interval in
the paper) this is no restriction, since `j + 1 < b ≤ L`. -/
noncomputable def Tj (n L : ℕ) (a b : ℝ) : ℕ :=
  ((range L).filter (fun j : ℕ => a ≤ (j : ℝ) ∧ (j : ℝ) + 1 < b ∧ bit n j ≠ bit n (j + 1))).card

/-- `T(n; W)` in the convention of Section 5 (WG15) and Subsection 6.1: the number of transitions
`p ∈ [0, L-2]` of `n` (`n_p ≠ n_{p+1}`) with `p ∈ W = [a, b)`. -/
noncomputable def Tp (n L : ℕ) (a b : ℝ) : ℕ :=
  ((range L).filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b ∧ p + 2 ≤ L ∧ bit n p ≠ bit n (p + 1))).card

/-- `T(n) = T(n; [0, L))`: the number of transitions `j ∈ [0, L-2]` of `n`. -/
noncomputable def Ttot (n L : ℕ) : ℕ := Tj n L 0 L

theorem Tj_mono {n L : ℕ} {a a' b b' : ℝ} (ha : ∀ j : ℕ, a ≤ (j : ℝ) → a' ≤ (j : ℝ))
    (hb : b ≤ b') : Tj n L a b ≤ Tj n L a' b' := by
  unfold Tj
  apply card_le_card
  intro j
  simp only [mem_filter]
  rintro ⟨h0, h1, h2, h3⟩
  exact ⟨h0, ha j h1, by linarith, h3⟩

theorem Tj_mono' {n L : ℕ} {a a' b b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    Tj n L a b ≤ Tj n L a' b' :=
  Tj_mono (fun _ h => le_trans ha h) hb

/-- Two integers in a half-open real interval of length one coincide. -/
theorem nat_eq_of_window {i j : ℕ} {b : ℝ} (hi1 : (i : ℝ) < b) (hi2 : b ≤ (i : ℝ) + 1)
    (hj1 : (j : ℝ) < b) (hj2 : b ≤ (j : ℝ) + 1) : i = j := by
  have h1 : (i : ℝ) < (j : ℝ) + 1 := by linarith
  have h2 : (j : ℝ) < (i : ℝ) + 1 := by linarith
  have h1' : i < j + 1 := by exact_mod_cast h1
  have h2' : j < i + 1 := by exact_mod_cast h2
  omega

theorem card_window_le_one (L : ℕ) (b : ℝ) :
    ((range L).filter (fun j : ℕ => (j : ℝ) < b ∧ b ≤ (j : ℝ) + 1)).card ≤ 1 := by
  apply card_le_one.2
  intro i hi j hj
  simp only [mem_filter] at hi hj
  exact nat_eq_of_window hi.2.1 hi.2.2 hj.2.1 hj.2.2

/-- Splitting an interval at any real point `b` loses at most one transition. -/
theorem Tj_split (n L : ℕ) (a b c : ℝ) : Tj n L a c ≤ Tj n L a b + Tj n L b c + 1 := by
  unfold Tj
  set D := (range L).filter (fun j : ℕ => (j : ℝ) < b ∧ b ≤ (j : ℝ) + 1)
  have hsub : (range L).filter (fun j : ℕ => a ≤ (j : ℝ) ∧ (j : ℝ) + 1 < c ∧ bit n j ≠ bit n (j + 1))
      ⊆ ((range L).filter (fun j : ℕ => a ≤ (j : ℝ) ∧ (j : ℝ) + 1 < b ∧ bit n j ≠ bit n (j + 1)) ∪
        (range L).filter (fun j : ℕ => b ≤ (j : ℝ) ∧ (j : ℝ) + 1 < c ∧ bit n j ≠ bit n (j + 1))) ∪ D := by
    intro j hj
    simp only [mem_filter, mem_union, D] at hj ⊢
    obtain ⟨hjL, h1, h2, h3⟩ := hj
    by_cases hb1 : (j : ℝ) + 1 < b
    · exact Or.inl (Or.inl ⟨hjL, h1, hb1, h3⟩)
    · by_cases hb2 : b ≤ (j : ℝ)
      · exact Or.inl (Or.inr ⟨hjL, hb2, h2, h3⟩)
      · exact Or.inr ⟨hjL, by linarith, by linarith⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := by
        have := card_union_le
          ((range L).filter (fun j : ℕ => a ≤ (j : ℝ) ∧ (j : ℝ) + 1 < b ∧ bit n j ≠ bit n (j + 1)))
          ((range L).filter (fun j : ℕ => b ≤ (j : ℝ) ∧ (j : ℝ) + 1 < c ∧ bit n j ≠ bit n (j + 1)))
        have hD : D.card ≤ 1 := card_window_le_one L b
        omega

/-- An interval of length at most one contains no pair `j, j+1`. -/
theorem Tj_eq_zero {n L : ℕ} {a b : ℝ} (h : b ≤ a + 1) : Tj n L a b = 0 := by
  unfold Tj
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro j - ⟨h1, h2, -⟩
  linarith

/-- The two conventions: `T_{6.4}(n; [a, b)) ≤ T_{WG15}(n; [a, b))` for `b ≤ L`. -/
theorem Tj_le_Tp {n L : ℕ} {a b : ℝ} (hb : b ≤ L) : Tj n L a b ≤ Tp n L a b := by
  unfold Tj Tp
  apply card_le_card
  intro j
  simp only [mem_filter]
  rintro ⟨h0, h1, h2, h3⟩
  refine ⟨h0, h1, by linarith, ?_, h3⟩
  have : (j : ℝ) + 2 ≤ L := by
    have h4 : ((j + 1 : ℕ) : ℝ) < L := by push_cast; linarith
    have h5 : j + 1 < L := by exact_mod_cast h4
    have h6 : ((j + 2 : ℕ) : ℝ) ≤ L := by exact_mod_cast (by omega : j + 2 ≤ L)
    push_cast at h6; exact h6
  exact_mod_cast this

/-- The two conventions: `T_{WG15}(n; [a, b)) ≤ T_{6.4}(n; [a, b)) + 1`. -/
theorem Tp_le_Tj_add_one (n L : ℕ) (a b : ℝ) : Tp n L a b ≤ Tj n L a b + 1 := by
  unfold Tj Tp
  set D := (range L).filter (fun j : ℕ => (j : ℝ) < b ∧ b ≤ (j : ℝ) + 1)
  have hsub : (range L).filter
        (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b ∧ p + 2 ≤ L ∧ bit n p ≠ bit n (p + 1))
      ⊆ (range L).filter (fun j : ℕ => a ≤ (j : ℝ) ∧ (j : ℝ) + 1 < b ∧ bit n j ≠ bit n (j + 1)) ∪ D := by
    intro j hj
    simp only [mem_filter, mem_union, D] at hj ⊢
    obtain ⟨hjL, h1, h2, -, h3⟩ := hj
    by_cases hb1 : (j : ℝ) + 1 < b
    · exact Or.inl ⟨hjL, h1, hb1, h3⟩
    · exact Or.inr ⟨hjL, h2, by linarith⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := by have hD : D.card ≤ 1 := card_window_le_one L b; omega

/-! ## Part 2: the rows of Table `pvcc-tab:cases` and the coverage -/

/-- The constant `2^39 · 14` of Row 2 (Corollary WS at `A = 1`: `2^39 (A + 13)`). -/
def cWS : ℝ := 2 ^ 39 * 14

/-- **Row 1** (Theorem `thm:wg14-poly`, Theorem R^poly): `T(n) ≤ L^κ`. -/
def Row1 (κ : ℝ) (n L : ℕ) : Prop := (Ttot n L : ℝ) ≤ (L : ℝ) ^ κ

/-- **Row 2** (Corollary `cor:wg15-WS` with Remark `rem:wg15-band`, `A = 1`):
`T(n; [L/2, 0.74 L)) ≥ 2^39 · 14 (ln L)^2`, here with the 6.4 count `Tj`, which is the stronger
reading (it implies the WG15 reading, `row2_imp_WS`). -/
def Row2 (n L : ℕ) : Prop :=
  cWS * Real.log L ^ 2 ≤ (Tj n L ((L : ℝ) / 2) (0.74 * L) : ℝ)

/-- `⌈L/2⌉`, `⌈2L/3⌉` and `⌈(ln L)^6⌉`. -/
noncomputable def cL2 (L : ℕ) : ℕ := ⌈(L : ℝ) / 2⌉₊
noncomputable def c2L3 (L : ℕ) : ℕ := ⌈2 * (L : ℝ) / 3⌉₊
noncomputable def cLog6 (L : ℕ) : ℕ := ⌈Real.log L ^ 6⌉₊

/-- **Row 3** (Corollary `pv-cor:wg115-B2`, `A = 1`):
`T(n; [⌈L/2⌉, ⌈2L/3⌉)) ≤ (ln L)^3` and `T(n; [⌈2L/3⌉, L - ⌈(ln L)^6⌉)) ≥ T₂(L)`.
The first count is taken in the WG15/6.1 convention `Tp` and the second in the 6.4 convention
`Tj`; this is the stronger reading, which implies the hypothesis of Corollary B2 in either
convention (`row3_imp_Tp`, `row3_imp_Tj`). -/
def Row3 (T₂ : ℕ → ℝ) (n L : ℕ) : Prop :=
  (Tp n L (cL2 L) (c2L3 L) : ℝ) ≤ Real.log L ^ 3 ∧
    T₂ L ≤ (Tj n L (c2L3 L) ((L : ℝ) - cLog6 L) : ℝ)

/-- **Row 4** (Theorem `pvmb-thm:midband`, with `C₀ = C_IV + 1`):
`T(n; [L/2, L - (ln L)^6)) < C₀ (ln L)^4` and `T(n; [0.26 L, L/2)) ≥ C₄ (ln L)^13`
(6.3/6.4 convention, as in the statement of the theorem). -/
def Row4 (C₀ C₄ : ℝ) (n L : ℕ) : Prop :=
  (Tj n L ((L : ℝ) / 2) ((L : ℝ) - Real.log L ^ 6) : ℝ) < C₀ * Real.log L ^ 4 ∧
    C₄ * Real.log L ^ 13 ≤ (Tj n L (0.26 * L) ((L : ℝ) / 2) : ℝ)

/-- **Row 5** (Theorem `pvcc-thm:residual`): `T(n) > L^κ`,
`T(n; [L/2, L - ⌈(ln L)^6⌉)) < C₀ (ln L)^4` and `T(n; [0.26 L, L/2)) < C₄ (ln L)^13`
(6.4 convention, as in Subsection 6.4). -/
def Row5 (κ C₀ C₄ : ℝ) (n L : ℕ) : Prop :=
  (L : ℝ) ^ κ < (Ttot n L : ℝ) ∧
    (Tj n L ((L : ℝ) / 2) ((L : ℝ) - cLog6 L) : ℝ) < C₀ * Real.log L ^ 4 ∧
    (Tj n L (0.26 * L) ((L : ℝ) / 2) : ℝ) < C₄ * Real.log L ^ 13

/-- Row 2 implies the hypothesis of Corollary WS read with the WG15 count. -/
theorem row2_imp_WS {n L : ℕ} (h : Row2 n L) :
    cWS * Real.log L ^ 2 ≤ (Tp n L ((L : ℝ) / 2) (0.74 * L) : ℝ) := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have := Tj_le_Tp (n := n) (L := L) (a := (L : ℝ) / 2) (b := 0.74 * L) (by nlinarith)
  unfold Row2 at h
  exact le_trans h (by exact_mod_cast this)

theorem log_nonneg_nat (L : ℕ) : 0 ≤ Real.log L := Real.log_natCast_nonneg L

/-- Row 3 implies the hypothesis of Corollary B2 read with the WG15/6.1 count. -/
theorem row3_imp_Tp {T₂ : ℕ → ℝ} {n L : ℕ} (h : Row3 T₂ n L) :
    (Tp n L (cL2 L) (c2L3 L) : ℝ) ≤ Real.log L ^ 3 ∧
      T₂ L ≤ (Tp n L (c2L3 L) ((L : ℝ) - cLog6 L) : ℝ) := by
  refine ⟨h.1, le_trans h.2 ?_⟩
  have h0 : (0 : ℝ) ≤ cLog6 L := Nat.cast_nonneg _
  have := Tj_le_Tp (n := n) (L := L) (a := (c2L3 L : ℝ)) (b := (L : ℝ) - cLog6 L) (by linarith)
  exact_mod_cast this

/-- Row 3 implies the hypothesis of Corollary B2 read with the 6.4 count. -/
theorem row3_imp_Tj {T₂ : ℕ → ℝ} {n L : ℕ} (h : Row3 T₂ n L) :
    (Tj n L (cL2 L) (c2L3 L) : ℝ) ≤ Real.log L ^ 3 ∧
      T₂ L ≤ (Tj n L (c2L3 L) ((L : ℝ) - cLog6 L) : ℝ) := by
  refine ⟨le_trans ?_ h.1, h.2⟩
  have hc : (c2L3 L : ℝ) ≤ L := by
    unfold c2L3
    have h1 : (⌈2 * (L : ℝ) / 3⌉₊ : ℝ) < 2 * (L : ℝ) / 3 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : ⌈2 * (L : ℝ) / 3⌉₊ ≤ L := by
      rcases Nat.eq_zero_or_pos L with hL | hL
      · subst hL; simp
      · have h3 : (⌈2 * (L : ℝ) / 3⌉₊ : ℝ) < L + 1 := by
          have : (1 : ℝ) ≤ L := by exact_mod_cast hL
          linarith
        have : ⌈2 * (L : ℝ) / 3⌉₊ < L + 1 := by exact_mod_cast h3
        omega
    exact_mod_cast h2
  exact_mod_cast Tj_le_Tp hc

/-- `⌈2L/3⌉ ≤ 0.74 L` for `L ≥ 14`. -/
theorem c2L3_le {L : ℕ} (hL : 14 ≤ L) : (c2L3 L : ℝ) ≤ 0.74 * L := by
  unfold c2L3
  have h1 : (⌈2 * (L : ℝ) / 3⌉₊ : ℝ) < 2 * (L : ℝ) / 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : (14 : ℝ) ≤ L := by exact_mod_cast hL
  linarith

/-- The counting step of the proof of (a), Row 4:
`T(n; [L/2, L - y)) ≤ T(n; [⌈L/2⌉, ⌈2L/3⌉)) + T(n; [⌈2L/3⌉, L - ⌈y⌉)) + 2` for `y ≥ 0`. -/
theorem Tj_three_pieces (n L : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    Tj n L ((L : ℝ) / 2) ((L : ℝ) - y) ≤
      Tj n L (cL2 L) (c2L3 L) + Tj n L (c2L3 L) ((L : ℝ) - ⌈y⌉₊) + 2 := by
  have h1 : Tj n L ((L : ℝ) / 2) ((L : ℝ) - y) ≤ Tj n L (cL2 L) ((L : ℝ) - y) := by
    apply Tj_mono _ le_rfl
    intro j hj
    unfold cL2
    exact_mod_cast Nat.ceil_le.2 hj
  have h2 := Tj_split n L (cL2 L) (c2L3 L) ((L : ℝ) - y)
  have h3 := Tj_split n L (c2L3 L) ((L : ℝ) - ⌈y⌉₊) ((L : ℝ) - y)
  have h4 : Tj n L ((L : ℝ) - ⌈y⌉₊) ((L : ℝ) - y) = 0 := by
    apply Tj_eq_zero
    have := Nat.ceil_lt_add_one hy
    linarith
  omega

/-- **Paper: D8 Section 6.4, Theorem `pvcc-thm:conjC-all-n` (a)** (label `pvcc-thm:conjC-all-n`).
Let `κ, C_IV, C₄` be real and `T₂ : ℕ → ℝ` with `T₂(L) ≤ C_IV (ln L)^4` for all large `L`, and put
`C₀ = C_IV + 1` (as in the paragraph before Table `pvcc-tab:cases`). Then there is `L₀` such that
for every `L ≥ L₀` every natural number `n` satisfies at least one of Rows 1–5.
Fully covered, and slightly more: the statement holds for every `n` (the restriction to
`n ∈ [2^{L-1}, 2^L)` outside the two families is not needed for (a); the two families fall in
Row 1 since they have at most one transition), and Rows 2, 3 are taken in their stronger
reading (see `Row2`, `Row3`). The hypothesis on `T₂` is the one fixed before the table. -/
theorem coverage (κ C_IV C₄ : ℝ) (T₂ : ℕ → ℝ)
    (hT₂ : ∃ L₁ : ℕ, ∀ L ≥ L₁, T₂ L ≤ C_IV * Real.log L ^ 4) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ,
      Row1 κ n L ∨ Row2 n L ∨ Row3 T₂ n L ∨ Row4 (C_IV + 1) C₄ n L ∨ Row5 κ (C_IV + 1) C₄ n L := by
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
  have r3a : (Tp n L (cL2 L) (c2L3 L) : ℝ) ≤ x ^ 3 := by
    have := Tp_le_Tj_add_one n L (cL2 L) (c2L3 L)
    have h' : (Tp n L (cL2 L) (c2L3 L) : ℝ) ≤ Tj n L (cL2 L) (c2L3 L) + 1 := by exact_mod_cast this
    linarith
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

/-! ## Part 3: the deduction of Theorem `pvcc-thm:conjC-all-n` (b) from the row results -/

open ArithmeticFunction in
/-- `S_n(α) = Σ_{1 ≤ x < n} Λ(x) e(α (s(x) - s(n - x)))`. -/
noncomputable def Sn (n : ℕ) (α : ℝ) : ℂ :=
  ∑ x ∈ Ico 1 n, (Λ x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (α * ((s x : ℝ) - s (n - x))))

/-- The prime sum of Conjecture C: `Σ_{p < n prime, s(p) = s(n-p)} log p`. -/
noncomputable def primeSum (n : ℕ) : ℝ :=
  ∑ p ∈ (range n).filter (fun p : ℕ => p.Prime ∧ s p = s (n - p)), Real.log p

/-- The quantitative form of Conjecture C used in Theorem `pvcc-thm:conjC-all-n` (b):
`Σ_{p < n prime, s(p) = s(n-p)} log p ≥ 0.05 n / √L`. -/
def ConjCBound (n L : ℕ) : Prop := 0.05 * (n : ℝ) / Real.sqrt L ≤ primeSum n

/-- `n ∈ [2^{L-1}, 2^L)`. -/
def InRange (n L : ℕ) : Prop := 2 ^ (L - 1) ≤ n ∧ n < 2 ^ L

/-- `n` is neither a power of `4` (`4^m`, `m ≥ 1`) nor `2^k - 1` with `k` odd. -/
def NonExc (n : ℕ) : Prop := (¬ ∃ m : ℕ, 1 ≤ m ∧ n = 4 ^ m) ∧ ¬ ∃ k : ℕ, Odd k ∧ n = 2 ^ k - 1

/-- The bound near `α = 1/2` delivered by Rows 3 and 4:
`|S_n(1/2 + β)| ≤ C n L^{-2}` for `|β| ≤ η = K √(ln L / L)`. -/
def NearHalf (n L : ℕ) (K C : ℝ) : Prop :=
  ∀ β : ℝ, |β| ≤ K * Real.sqrt (Real.log L / L) → ‖Sn n (1 / 2 + β)‖ ≤ C * n / (L : ℝ) ^ 2

/-- **Row 1 input: Theorem `thm:wg14-poly` (Theorem R^poly), second part, `A = 1`.**
"If moreover `n` is neither `2^k - 1` with `k` odd nor a power of `4`, and `L ≥ L₀(1)`, then …
`Σ_{p<n prime, s(p)=s(n-p)} log p ≥ 2^L/(19 √L)`", for `T(n) ≤ L^κ`. Main text (D8 §4); rests on
P1, P5, P6 (MTW Prop. 4.6), FL, P7 and Paper III. (This is not the Lean `TheoremRFinal`, which
is Theorem R for a bounded number of runs; R^poly allows `L^κ` transitions.) -/
def ThmRpoly (κ : ℝ) : Prop :=
  ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L → NonExc n → (Ttot n L : ℝ) ≤ (L : ℝ) ^ κ →
    (2 : ℝ) ^ L / (19 * Real.sqrt L) ≤ primeSum n

/-- **Row 2 input: Corollary `cor:wg15-WS` with Remark `rem:wg15-band`, `A = 1`.** If
`[L/2, 0.74L)` contains at least `2^39 (A + 13)(ln L)^2` transitions of `n` (WG15 count) and
`L ≥ L₀(A)`, the hypothesis of Theorem W5 or W14 holds; with Theorems N, Z and Corollary Z these
give `Σ log p ≥ 0.1 n/√L` (Remark `rem:wg15-band`). Main text (D8 §5); rests on Theorems N, Z. -/
def CorWSBand : Prop :=
  ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L →
    cWS * Real.log L ^ 2 ≤ (Tp n L ((L : ℝ) / 2) (0.74 * L) : ℝ) →
    0.1 * (n : ℝ) / Real.sqrt L ≤ primeSum n

/-- **Row 3 input: Corollary `pv-cor:wg115-B2` at `A = 1`, through Theorem `pv-thm:wg115-B`.**
As used in the proof of (b): for `n` with `T(n; [⌈L/2⌉, ⌈2L/3⌉)) ≤ (ln L)^3` and
`T(n; [⌈2L/3⌉, L - ⌈(ln L)^6⌉)) ≥ T₂(L)` (6.1 count), `sup_{|β| ≤ η} |S_n(1/2+β)| ≤ 4 n L^{-2}`
with `η = K √(ln L/L)`, `K = 2^17 · 11^{1/2}`. Provisional (Subsection 6.2; Input V). The
corollary as printed concludes only "Conjecture C"; the bound is the one the proof of (b) quotes
from Theorem B with `A = 1`. -/
def CorB2 (T₂ : ℕ → ℝ) : Prop :=
  ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L →
    (Tp n L (cL2 L) (c2L3 L) : ℝ) ≤ Real.log L ^ 3 →
    T₂ L ≤ (Tp n L (c2L3 L) ((L : ℝ) - cLog6 L) : ℝ) →
    NearHalf n L (2 ^ 17 * Real.sqrt 11) 4

/-- **Row 4 input: Theorem `pvmb-thm:midband`, through its display `pvmb-eq:half_goal`.**
For `T(n; [L/2, L - (ln L)^6)) < C₀ (ln L)^4` and `T(n; [0.26 L, L/2)) ≥ C₄ (ln L)^13`,
`|S_n(1/2+β)| = O(n L^{-2})` for `|β| ≤ η = K √(ln L/L)`, `K = 5 · 10^5`. Provisional
(Subsection 6.3). As for Row 3, the theorem as printed concludes "Conjecture C"; the bound is the
one quoted in the proof of (b). -/
def MidBand (C₀ C₄ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L →
    (Tj n L ((L : ℝ) / 2) ((L : ℝ) - Real.log L ^ 6) : ℝ) < C₀ * Real.log L ^ 4 →
    C₄ * Real.log L ^ 13 ≤ (Tj n L (0.26 * L) ((L : ℝ) / 2) : ℝ) →
    NearHalf n L (5 * 10 ^ 5) C

/-- **Row 5 input: Theorem `pvcc-thm:residual`** (the residual case; provisional; rests on
Theorems N, Z and Corollary Z, Lemma `pvcc-lem:double-collar` and Proposition `pvcc-prop:hbot`):
every `n ∈ [2^{L-1}, 2^L)` with `L ≥ L₀(C₀, C₄)` and the hypothesis of Row 5 has
`Σ log p ≥ 0.05 n/√L`. -/
def Residual (κ C₀ C₄ : ℝ) : Prop :=
  ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L → Row5 κ C₀ C₄ n L → ConjCBound n L

/-- **The assembly through Theorems N and Z** (the last step of the proof of (b) for Rows 3
and 4). For `K² ≥ 2^34 · 11`: on `‖2α‖ ≥ 2η` Theorem `thm:wgN` gives
`|S_n(α)| ≤ C_N n L^{10 - 2^{-34} K²} ≤ C_N n L^{-1}`; with Corollary `cor:wgZ` (real part
`≥ 0.11 n/√L` of the integral over `|α| ≤ η`), the bound near `1/2`, integration over `[0, 1)`
and removal of the proper prime powers give `Σ log p ≥ 0.05 n/√L`. Taken as one hypothesis:
it contains Theorem N, Theorem Z and Corollary Z (main text, D8 §3) and an elementary
orthogonality step that is not formalized here. -/
def AssemblyNZ : Prop :=
  ∀ K C : ℝ, 2 ^ 34 * 11 ≤ K ^ 2 → 0 ≤ C →
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L → NearHalf n L K C → ConjCBound n L

theorem sqrt_pos_of_one_le {L : ℕ} (hL : 1 ≤ L) : 0 < Real.sqrt L :=
  Real.sqrt_pos.2 (by exact_mod_cast hL)

/-- Row 1's bound `2^L/(19√L)` implies `0.05 n/√L` for `n < 2^L`. -/
theorem row1_bound {n L : ℕ} (hL : 1 ≤ L) (hn : n < 2 ^ L)
    (h : (2 : ℝ) ^ L / (19 * Real.sqrt L) ≤ primeSum n) : ConjCBound n L := by
  unfold ConjCBound
  have hs := sqrt_pos_of_one_le hL
  have hn' : (n : ℝ) < 2 ^ L := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine le_trans ?_ h
  rw [div_le_div_iff₀ hs (by positivity)]
  nlinarith

/-- Row 2's bound `0.1 n/√L` implies `0.05 n/√L`. -/
theorem row2_bound {n L : ℕ} (hL : 1 ≤ L) (h : 0.1 * (n : ℝ) / Real.sqrt L ≤ primeSum n) :
    ConjCBound n L := by
  unfold ConjCBound
  have hs := sqrt_pos_of_one_le hL
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine le_trans ?_ h
  apply div_le_div_of_nonneg_right _ hs.le
  nlinarith

/-- **Paper: D8 Section 6.4, Theorem `pvcc-thm:conjC-all-n` (b)** (label `pvcc-thm:conjC-all-n`).
Granting the five row results (`ThmRpoly`, `CorWSBand`, `CorB2`, `MidBand`, `Residual`) and the
assembly through Theorems N and Z (`AssemblyNZ`), with `T₂(L) ≤ C_IV (ln L)^4` for large `L` and
`C₀ = C_IV + 1`, there is `L₀` such that every `n ∈ [2^{L-1}, 2^L)` with `L ≥ L₀`, neither a power
of `4` nor `2^k - 1` with `k` odd, satisfies `Σ_{p<n prime, s(p)=s(n-p)} log p ≥ 0.05 n/√L`.
Covered: the logic of the proof (case split by `coverage`, constants `1/19 > 0.05`, `0.1 > 0.05`,
`K² ≥ 2^34 · 11` for both `K = 2^17 √11` and `K = 5 · 10^5`). Not covered: the five analytic
results and the N/Z assembly, which are hypotheses. -/
theorem conjC_every_large_n (κ C_IV C₄ : ℝ) (T₂ : ℕ → ℝ)
    (hT₂ : ∃ L₁ : ℕ, ∀ L ≥ L₁, T₂ L ≤ C_IV * Real.log L ^ 4)
    (h1 : ThmRpoly κ) (h2 : CorWSBand) (h3 : CorB2 T₂) (h4 : MidBand (C_IV + 1) C₄)
    (h5 : Residual κ (C_IV + 1) C₄) (hA : AssemblyNZ) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L → NonExc n → ConjCBound n L := by
  obtain ⟨Lc, hc⟩ := coverage κ C_IV C₄ T₂ hT₂
  obtain ⟨L1, h1⟩ := h1
  obtain ⟨L2, h2⟩ := h2
  obtain ⟨L3, h3⟩ := h3
  obtain ⟨C, hC, L4, h4⟩ := h4
  obtain ⟨L5, h5⟩ := h5
  have hK3 : (2 : ℝ) ^ 34 * 11 ≤ (2 ^ 17 * Real.sqrt 11) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hK4 : (2 : ℝ) ^ 34 * 11 ≤ (5 * 10 ^ 5) ^ 2 := by norm_num
  obtain ⟨LA3, hA3⟩ := hA _ 4 hK3 (by norm_num)
  obtain ⟨LA4, hA4⟩ := hA _ C hK4 hC
  refine ⟨max (max (max Lc L1) (max L2 L3)) (max (max L4 L5) (max (max LA3 LA4) 1)), ?_⟩
  intro L hL n hn hne
  simp only [ge_iff_le, max_le_iff] at hL
  obtain ⟨⟨⟨hLc, hL1⟩, hL2, hL3⟩, ⟨hL4, hL5⟩, ⟨hLA3, hLA4⟩, hL1'⟩ := hL
  rcases hc L hLc n with r | r | r | r | r
  · exact row1_bound hL1' hn.2 (h1 L hL1 n hn hne r)
  · exact row2_bound hL1' (h2 L hL2 n hn (row2_imp_WS r))
  · have r' := row3_imp_Tp r
    exact hA3 L hLA3 n hn (h3 L hL3 n hn r'.1 r'.2)
  · exact hA4 L hLA4 n hn (h4 L hL4 n hn r.1 r.2)
  · exact h5 L hL5 n hn r

/-- The bound gives a prime `p < n` with `s(p) = s(n - p)`, `n - p ≥ 1`. -/
theorem exists_of_bound {n L : ℕ} (hL : 1 ≤ L) (hn : 1 ≤ n) (h : ConjCBound n L) :
    ∃ p : ℕ, p.Prime ∧ p < n ∧ 1 ≤ n - p ∧ s p = s (n - p) := by
  by_contra hno
  push Not at hno
  have hempty : (range n).filter (fun p : ℕ => p.Prime ∧ s p = s (n - p)) = ∅ := by
    rw [filter_eq_empty_iff]
    rintro p hp ⟨hpp, hps⟩
    have hpn := mem_range.1 hp
    exact hno p hpp hpn (by omega) hps
  unfold ConjCBound primeSum at h
  rw [hempty, sum_empty] at h
  have hs := sqrt_pos_of_one_le hL
  have : (0 : ℝ) < 0.05 * (n : ℝ) / Real.sqrt L := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  linarith

/-- **Paper: D8 Section 6.4, Theorem `pvcc-thm:conjC-all-n`, "In particular".** Under the same
hypotheses, every `n ∈ [2^{L-1}, 2^L)` with `L ≥ L₀` outside the two families is `p + m` with `p`
prime, `m ≥ 1` and `s(p) = s(m)`. -/
theorem conjC_every_large_n_exists (κ C_IV C₄ : ℝ) (T₂ : ℕ → ℝ)
    (hT₂ : ∃ L₁ : ℕ, ∀ L ≥ L₁, T₂ L ≤ C_IV * Real.log L ^ 4)
    (h1 : ThmRpoly κ) (h2 : CorWSBand) (h3 : CorB2 T₂) (h4 : MidBand (C_IV + 1) C₄)
    (h5 : Residual κ (C_IV + 1) C₄) (hA : AssemblyNZ) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L → NonExc n →
      ∃ p : ℕ, p.Prime ∧ p < n ∧ 1 ≤ n - p ∧ s p = s (n - p) := by
  obtain ⟨L₀, h⟩ := conjC_every_large_n κ C_IV C₄ T₂ hT₂ h1 h2 h3 h4 h5 hA
  refine ⟨max L₀ 1, fun L hL n hn hne => ?_⟩
  have hL0 : L₀ ≤ L := le_trans (le_max_left _ _) hL
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_two_pow) hn.1
  exact exists_of_bound hL1 hn1 (h L hL0 n hn hne)

/-! ## Part 4: Lemma `pvcc-lem:double-collar` (the exact identity) -/

/-- `(-1)^a = (-1)^b` when `a` and `b` have the same parity. -/
theorem neg_one_pow_eq_of_even_iff {a b : ℕ} (h : Even a ↔ Even b) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  rcases Nat.even_or_odd a with ha | ha
  · rw [ha.neg_one_pow, (h.1 ha).neg_one_pow]
  · have hb : ¬ Even b := fun hb => (Nat.not_even_iff_odd.2 ha) (h.2 hb)
    rw [ha.neg_one_pow, (Nat.not_even_iff_odd.1 hb).neg_one_pow]

/-- `W = Σ_{1 ≤ j < t} c_j`. -/
theorem W_eq_sum (M u t : ℕ) : W M u t = ∑ j ∈ Ico 1 t, carry M u j := by
  rw [W, card_eq_sum_ones, sum_filter]
  apply sum_congr rfl
  intro j _
  have := carry_le_one M u j
  split_ifs <;> omega

/-- The borrow parity for `M - u mod 2^t`: for `u, M < 2^t`,
`(-1)^{s(u) + s((M - u) mod 2^t)} = (-1)^{s(M) + Σ_{1 ≤ j < t} c_j(u)}`, where `c_j` is the
borrow chain of `M - u` (`carry M u`) and `(M - u) mod 2^t` is `ychain M u t`. -/
theorem parity_chain {M u t : ℕ} (hu : u < 2 ^ t) (hM : M < 2 ^ t) :
    (-1 : ℤ) ^ (s u + s (ychain M u t)) = (-1 : ℤ) ^ (s M + ∑ j ∈ Ico 1 t, carry M u j) := by
  have hb : (s u : ℤ) - s (ychain M u t) =
      ∑ j ∈ (range t).filter (fun j : ℕ => carry M u j ≠ bit M j), (2 * (bit u j : ℤ) - 1) := by
    rw [s_ychain, s_eq_sum_bit hu, Finset.sum_filter]
    push_cast
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have := bit_le_one u j
    unfold ybit
    split_ifs <;> omega
  have he := even_sum_two_mul_sub_one ((range t).filter (fun j : ℕ => carry M u j ≠ bit M j))
    (fun j => bit u j)
  rw [← hb] at he
  have hc := chain_c (x := u) hM
  rw [W_eq_sum] at hc
  apply neg_one_pow_eq_of_even_iff
  have h1 : Even (s u + s (ychain M u t)) ↔ Even ((s u : ℤ) - s (ychain M u t)) := by
    rw [Int.even_sub, Nat.even_add]; exact_mod_cast Iff.rfl
  rw [h1, he]
  have hc' : ((range t).filter (fun j : ℕ => carry M u j ≠ bit M j)).card % 2 =
      (s M + ∑ j ∈ Ico 1 t, carry M u j) % 2 := hc
  rw [Nat.even_iff, Nat.even_iff, hc']

/-- `ychain M u t = (M + 2^t - u) mod 2^t` for `u, M < 2^t`. -/
theorem ychain_eq_mod {M u t : ℕ} (hu : u < 2 ^ t) (hM : M < 2 ^ t) :
    ychain M u t = (M + 2 ^ t - u) % 2 ^ t := by
  have ha := chain_a hu hM
  have hy := ychain_lt M u t
  rcases (by have := carry_le_one M u t; omega : carry M u t = 0 ∨ carry M u t = 1) with h | h
  · rw [h, mul_zero, add_zero] at ha
    have e : M + 2 ^ t - u = ychain M u t + 2 ^ t := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  · rw [h, mul_one] at ha
    have e : M + 2 ^ t - u = ychain M u t := by omega
    rw [e, Nat.mod_eq_of_lt hy]

/-- The borrows below `t` depend only on `n mod 2^t` and `x mod 2^t`. -/
theorem carry_mod_two_pow (n x t : ℕ) :
    ∀ j, j ≤ t → carry (n % 2 ^ t) (x % 2 ^ t) j = carry n x j := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    have ih := ih (by omega)
    simp only [carry]
    rw [ih, bit_mod_two_pow (by omega : j < t), bit_mod_two_pow (by omega : j < t)]

/-- The borrow chain started at position `k` with borrow `c₀`, reading only the bits of `x`
at positions `≥ k`: `cf 0 = c₀`, `cf (m+1) = x_{k+m}` if `cf m = n_{k+m}`, else `cf m`. -/
def cf (n x k c₀ : ℕ) : ℕ → ℕ
  | 0 => c₀
  | m + 1 => if cf n x k c₀ m = bit n (k + m) then bit x (k + m) else cf n x k c₀ m

theorem carry_eq_cf {n x k c₀ : ℕ} (h : carry n x k = c₀) :
    ∀ m, carry n x (k + m) = cf n x k c₀ m := by
  intro m
  induction m with
  | zero => simpa [cf] using h
  | succ m ih =>
    show carry n x (k + m + 1) = _
    simp only [carry, cf]
    rw [ih]

/-- `cf … m` reads only the bits of `x` at positions `k, …, k + m - 1`. -/
theorem cf_congr {n x x' k c₀ : ℕ} :
    ∀ m, (∀ i, k ≤ i → i < k + m → bit x i = bit x' i) → cf n x k c₀ m = cf n x' k c₀ m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hb
    simp only [cf]
    rw [ih (fun i h1 h2 => hb i h1 (by omega)), hb (k + m) (by omega) (by omega)]

/-- `F_hi(x) = (-1)^{Σ_{b₁ < j < L} c_j}`, computed from `c_{b₁} = 1 - d₁` and the bits of `x`
at positions `≥ b₁`. -/
def Fhi (n L b₁ d₁ x : ℕ) : ℤ := (-1) ^ (∑ m ∈ Ico 1 (L - b₁), cf n x b₁ (1 - d₁) m)

/-- `F_mid(x) = (-1)^{Σ_{b₂ < j < a₁'} c_j}`, computed from `c_{b₂} = 1 - d₂` and the bits of `x`
at positions in `[b₂, a₁')`. -/
def Fmid (n b₂ d₂ a₁' x : ℕ) : ℤ := (-1) ^ (∑ m ∈ Ico 1 (a₁' - b₂), cf n x b₂ (1 - d₂) m)

/-- `H_bot(u) = (-1)^{s_t(u) + s_t((n - u) mod 2^t)}`, a function on `ℤ/2^tℤ`. -/
def Hbot (n t u : ℕ) : ℤ := (-1) ^ (s (u % 2 ^ t) + s ((n % 2 ^ t + 2 ^ t - u % 2 ^ t) % 2 ^ t))

/-- The sign `ε = (-1)^{s(n) + s_t(n) + (b₂ - t + 1)(1 - d₂) + (b₁ - a₁' + 1)(1 - d₁)}`. -/
def epsDC (n t d₁ d₂ a₁' b₁ b₂ : ℕ) : ℤ :=
  (-1) ^ (s n + s (n % 2 ^ t) + (b₂ + 1 - t) * (1 - d₂) + (b₁ + 1 - a₁') * (1 - d₁))

theorem Fhi_congr {n L b₁ d₁ x x' : ℕ} (h : ∀ i, b₁ ≤ i → bit x i = bit x' i) :
    Fhi n L b₁ d₁ x = Fhi n L b₁ d₁ x' := by
  unfold Fhi
  congr 1
  apply sum_congr rfl
  intro m _
  exact cf_congr m (fun i h1 _ => h i h1)

theorem Fmid_congr {n b₂ d₂ a₁' x x' : ℕ}
    (h : ∀ i, b₂ ≤ i → i < a₁' → bit x i = bit x' i) :
    Fmid n b₂ d₂ a₁' x = Fmid n b₂ d₂ a₁' x' := by
  unfold Fmid
  congr 1
  apply sum_congr rfl
  intro m hm
  rw [mem_Ico] at hm
  exact cf_congr m (fun i h1 h2 => h i h1 (by omega))

/-- Inside a run of digit `d` of `n` on `[a, b)`, once a bit of `x` in `[a, t)` differs from `d`,
the borrow equals `1 - d` at every position of `[t, b]`. -/
theorem carry_locked {n x a t b d : ℕ} (hd : d ≤ 1)
    (hrun : ∀ i, a ≤ i → i < b → bit n i = d) (hx : ∃ i, a ≤ i ∧ i < t ∧ bit x i ≠ d) :
    ∀ j, t ≤ j → j ≤ b → carry n x j = 1 - d := by
  intro j htj hjb
  obtain ⟨i, hi1, hi2, hi3⟩ := hx
  have h := (carry_ne_of_run (n := n) (u := x) (k := a) (j := j) (d := d) (by omega)
    (fun i' h1 h2 => hrun i' h1 (by omega))).2 (Or.inr ⟨i, hi1, by omega, hi3⟩)
  have := carry_le_one n x j
  omega

theorem sum_Ico_const_carry {n x lo hi c : ℕ} (h : ∀ j, lo ≤ j → j < hi → carry n x j = c) :
    ∑ j ∈ Ico lo hi, carry n x j = (hi - lo) * c := by
  rw [sum_congr rfl (fun j hj => h j (mem_Ico.1 hj).1 (mem_Ico.1 hj).2), sum_const, Nat.card_Ico,
    smul_eq_mul]

theorem sum_Ico_carry_cf {n x k c₀ hi : ℕ} (hk : carry n x k = c₀) :
    ∑ j ∈ Ico (k + 1) hi, carry n x j = ∑ m ∈ Ico 1 (hi - k), cf n x k c₀ m := by
  rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range]
  have e : hi - k - 1 = hi - (k + 1) := by omega
  rw [e]
  apply sum_congr rfl
  intro m _
  rw [show k + 1 + m = k + (1 + m) by omega]
  exact carry_eq_cf hk (1 + m)

/-- **Paper: D8 Section 6.4, Lemma `pvcc-lem:double-collar`, the identity**
(label `pvcc-lem:double-collar`). Let `n < 2^L` have constant runs `[a₂, b₂)` (digit `d₂`) and
`[a₁, b₁)` (digit `d₁`), and let `1 ≤ t ≤ b₂ < a₁' ≤ b₁ < L` (the paper also has
`a₂ ≤ t`, `a₁ ≤ a₁'`; they are not needed, since otherwise `x ∉ E` is impossible). For every
`x ≤ n` outside `E = E_{a₁'} ∪ E_t` (some bit of `x` in `[a₁, a₁')` differs from `d₁`, and some
bit of `x` in `[a₂, t)` differs from `d₂`):
`(-1)^{s(x) + s(n - x)} = ε · F_hi(x) · F_mid(x) · H_bot(x mod 2^t)`,
with `ε = epsDC`, `F_hi = Fhi` (depends only on the bits `≥ b₁`, `Fhi_congr`), `F_mid = Fmid`
(depends only on the bits in `[b₂, a₁')`, `Fmid_congr`), `H_bot = Hbot`.
Covered: the identity for all such `n, x` (the paper takes `x ∈ [0, n)`, `t = a₂ + 3ρ₂`,
`a₁' = a₁ + 3ρ₁` and the run lengths and positions of the lemma; none of these is needed for the
identity). Not covered: the Wiener-norm bound `‖F_hi F_mid‖_A ≤ 2^{T_top+T_mid}(2L²)^{T_top+T_mid+2}`.
The `|E|` bound is `card_E_le`. -/
theorem double_collar_identity {n L x a₁ b₁ a₂ b₂ d₁ d₂ t a₁' : ℕ}
    (hn : n < 2 ^ L) (hx : x ≤ n) (hd₁ : d₁ ≤ 1) (hd₂ : d₂ ≤ 1)
    (ht1 : 1 ≤ t) (htb₂ : t ≤ b₂) (hb₂a : b₂ < a₁')
    (ha₁b : a₁' ≤ b₁) (hb₁L : b₁ < L)
    (hrun₁ : ∀ i, a₁ ≤ i → i < b₁ → bit n i = d₁) (hrun₂ : ∀ i, a₂ ≤ i → i < b₂ → bit n i = d₂)
    (hE₁ : ∃ i, a₁ ≤ i ∧ i < a₁' ∧ bit x i ≠ d₁) (hE₂ : ∃ i, a₂ ≤ i ∧ i < t ∧ bit x i ≠ d₂) :
    (-1 : ℤ) ^ (s x + s (n - x)) =
      epsDC n t d₁ d₂ a₁' b₁ b₂ * Fhi n L b₁ d₁ x * Fmid n b₂ d₂ a₁' x * Hbot n t x := by
  have hxL : x < 2 ^ L := lt_of_le_of_lt hx hn
  -- the whole chain
  have h0 := parity_chain hxL hn
  rw [chain_a_ychain hxL hn hx] at h0
  rw [h0]
  -- the bottom part
  have hpow : 0 < 2 ^ t := by positivity
  have hb := parity_chain (Nat.mod_lt x hpow) (Nat.mod_lt n hpow)
  rw [ychain_eq_mod (Nat.mod_lt x hpow) (Nat.mod_lt n hpow)] at hb
  rw [sum_congr rfl (fun j hj => carry_mod_two_pow n x t j (by
    have := (mem_Ico.1 hj).2; omega))] at hb
  have hH : Hbot n t x = (-1) ^ (s (n % 2 ^ t) + ∑ j ∈ Ico 1 t, carry n x j) := by
    unfold Hbot; rw [hb]
  -- split the sum
  have hsplit : ∑ j ∈ Ico 1 L, carry n x j =
      ∑ j ∈ Ico 1 t, carry n x j + ∑ j ∈ Ico t (b₂ + 1), carry n x j +
      ∑ j ∈ Ico (b₂ + 1) a₁', carry n x j + ∑ j ∈ Ico a₁' (b₁ + 1), carry n x j +
      ∑ j ∈ Ico (b₁ + 1) L, carry n x j := by
    rw [sum_Ico_consecutive _ ht1 (by omega : t ≤ b₂ + 1),
      sum_Ico_consecutive _ (by omega : 1 ≤ b₂ + 1) (by omega : b₂ + 1 ≤ a₁'),
      sum_Ico_consecutive _ (by omega : 1 ≤ a₁') (by omega : a₁' ≤ b₁ + 1),
      sum_Ico_consecutive _ (by omega : 1 ≤ b₁ + 1) (by omega : b₁ + 1 ≤ L)]
  have hlock₂ := carry_locked hd₂ hrun₂ hE₂
  have hlock₁ := carry_locked hd₁ hrun₁ hE₁
  have hS2 : ∑ j ∈ Ico t (b₂ + 1), carry n x j = (b₂ + 1 - t) * (1 - d₂) :=
    sum_Ico_const_carry (fun j h1 h2 => hlock₂ j h1 (by omega))
  have hS4 : ∑ j ∈ Ico a₁' (b₁ + 1), carry n x j = (b₁ + 1 - a₁') * (1 - d₁) :=
    sum_Ico_const_carry (fun j h1 h2 => hlock₁ j h1 (by omega))
  have hS3 : ∑ j ∈ Ico (b₂ + 1) a₁', carry n x j = ∑ m ∈ Ico 1 (a₁' - b₂), cf n x b₂ (1 - d₂) m :=
    sum_Ico_carry_cf (hlock₂ b₂ htb₂ le_rfl)
  have hS5 : ∑ j ∈ Ico (b₁ + 1) L, carry n x j = ∑ m ∈ Ico 1 (L - b₁), cf n x b₁ (1 - d₁) m :=
    sum_Ico_carry_cf (hlock₁ b₁ ha₁b le_rfl)
  rw [hH, hsplit, hS2, hS3, hS4, hS5]
  unfold epsDC Fhi Fmid
  simp only [← pow_add]
  set A := ∑ j ∈ Ico 1 t, carry n x j
  set B := ∑ m ∈ Ico 1 (a₁' - b₂), cf n x b₂ (1 - d₂) m
  set C := ∑ m ∈ Ico 1 (L - b₁), cf n x b₁ (1 - d₁) m
  have e : s n + s (n % 2 ^ t) + (b₂ + 1 - t) * (1 - d₂) + (b₁ + 1 - a₁') * (1 - d₁) + C + B +
      (s (n % 2 ^ t) + A) =
      (s n + (A + (b₂ + 1 - t) * (1 - d₂) + B + (b₁ + 1 - a₁') * (1 - d₁) + C)) +
        2 * s (n % 2 ^ t) := by ring
  rw [e, pow_add (-1 : ℤ) _ (2 * s (n % 2 ^ t)), pow_mul, neg_one_sq, one_pow, mul_one, pow_add]

/-- **Paper: D8 Section 6.4, Lemma `pvcc-lem:double-collar`, the bound on `|E|`.**
For `n ≤ 2^L`, `a₁' ≤ L`, `t ≤ L`: the set `E ⊂ [0, n)` of `x` whose bits on `[a₁, a₁')` all
equal `d₁` or whose bits on `[a₂, t)` all equal `d₂` has at most
`2^{L - (a₁' - a₁)} + 2^{L - (t - a₂)}` elements. With `n ≥ 2^{L-1}`, `a₁' - a₁ = 3ρ₁` and
`t - a₂ = 3ρ₂` this is the paper's `|E| ≤ 2n(2^{-3ρ₁} + 2^{-3ρ₂})` (`card_E_le_real`). -/
theorem card_E_le {n L a₁ a₁' a₂ t d₁ d₂ : ℕ} (hn : n ≤ 2 ^ L) (ha₁ : a₁ ≤ a₁') (ha₁L : a₁' ≤ L)
    (ha₂ : a₂ ≤ t) (htL : t ≤ L) :
    ((range n).filter (fun x : ℕ => (∀ i, a₁ ≤ i → i < a₁' → bit x i = d₁) ∨
        (∀ i, a₂ ≤ i → i < t → bit x i = d₂))).card ≤
      2 ^ (L - (a₁' - a₁)) + 2 ^ (L - (t - a₂)) := by
  rw [filter_or]
  refine le_trans (card_union_le _ _) (Nat.add_le_add ?_ ?_)
  · refine le_trans (card_le_card ?_) (card_prescribed_bits_le (k := a₁) (T := a₁' - a₁)
      (L := L) (by omega) (fun _ => d₁))
    intro x hx
    simp only [mem_filter, mem_range] at hx ⊢
    exact ⟨by omega, fun i h1 h2 => hx.2 i h1 (by omega)⟩
  · refine le_trans (card_le_card ?_) (card_prescribed_bits_le (k := a₂) (T := t - a₂)
      (L := L) (by omega) (fun _ => d₂))
    intro x hx
    simp only [mem_filter, mem_range] at hx ⊢
    exact ⟨by omega, fun i h1 h2 => hx.2 i h1 (by omega)⟩

theorem two_pow_sub_le {n L k : ℕ} (hn : 2 ^ (L - 1) ≤ n) (hk : k ≤ L) (hL : 1 ≤ L) :
    ((2 ^ (L - k) : ℕ) : ℝ) ≤ 2 * n * ((2 : ℝ) ^ k)⁻¹ := by
  have h1 : ((2 ^ (L - k) : ℕ) : ℝ) * 2 ^ k = 2 ^ L := by
    push_cast; rw [← pow_add]; congr 1; omega
  have h2 : (2 : ℝ) ^ L ≤ 2 * n := by
    have : ((2 ^ (L - 1) : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    have e : (2 : ℝ) ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
    push_cast at this; rw [e]; linarith
  rw [le_mul_inv_iff₀ (by positivity)]
  linarith

/-- The `|E|` bound in the paper's form: `|E| ≤ 2n(2^{-3ρ₁} + 2^{-3ρ₂})` for
`n ∈ [2^{L-1}, 2^L)`, `a₁' = a₁ + 3ρ₁ ≤ L`, `t = a₂ + 3ρ₂ ≤ L`. -/
theorem card_E_le_real {n L a₁ a₂ ρ₁ ρ₂ d₁ d₂ : ℕ} (hn : InRange n L) (hL : 1 ≤ L)
    (h₁ : a₁ + 3 * ρ₁ ≤ L) (h₂ : a₂ + 3 * ρ₂ ≤ L) :
    (((range n).filter (fun x : ℕ => (∀ i, a₁ ≤ i → i < a₁ + 3 * ρ₁ → bit x i = d₁) ∨
        (∀ i, a₂ ≤ i → i < a₂ + 3 * ρ₂ → bit x i = d₂))).card : ℝ) ≤
      2 * n * (((2 : ℝ) ^ (3 * ρ₁))⁻¹ + ((2 : ℝ) ^ (3 * ρ₂))⁻¹) := by
  have h := card_E_le (n := n) (L := L) (a₁ := a₁) (a₁' := a₁ + 3 * ρ₁) (a₂ := a₂)
    (t := a₂ + 3 * ρ₂) (d₁ := d₁) (d₂ := d₂) hn.2.le (by omega) h₁ (by omega) h₂
  rw [show a₁ + 3 * ρ₁ - a₁ = 3 * ρ₁ by omega, show a₂ + 3 * ρ₂ - a₂ = 3 * ρ₂ by omega] at h
  have e1 := two_pow_sub_le (k := 3 * ρ₁) hn.1 (by omega) hL
  have e2 := two_pow_sub_le (k := 3 * ρ₂) hn.1 (by omega) hL
  have h' : (((range n).filter (fun x : ℕ => (∀ i, a₁ ≤ i → i < a₁ + 3 * ρ₁ → bit x i = d₁) ∨
        (∀ i, a₂ ≤ i → i < a₂ + 3 * ρ₂ → bit x i = d₂))).card : ℝ) ≤
      ((2 ^ (L - 3 * ρ₁) : ℕ) : ℝ) + ((2 ^ (L - 3 * ρ₂) : ℕ) : ℝ) := by exact_mod_cast h
  linarith

end DigitSums.D8Coverage

#print axioms DigitSums.D8Coverage.coverage
#print axioms DigitSums.D8Coverage.conjC_every_large_n
#print axioms DigitSums.D8Coverage.conjC_every_large_n_exists
#print axioms DigitSums.D8Coverage.double_collar_identity
#print axioms DigitSums.D8Coverage.Fhi_congr
#print axioms DigitSums.D8Coverage.Fmid_congr
#print axioms DigitSums.D8Coverage.card_E_le
#print axioms DigitSums.D8Coverage.card_E_le_real
#print axioms DigitSums.D8Coverage.row2_imp_WS
#print axioms DigitSums.D8Coverage.row3_imp_Tp
#print axioms DigitSums.D8Coverage.row3_imp_Tj
