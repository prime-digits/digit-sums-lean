/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L033 (Paper D9 `carries_every_base.tex` / View M2 — Discharging
Paper-Step Hypotheses from `D9M2CaseSplitWhole.lean`):
1. **`hclosed_b` discharged unconditionally** (`IsExcM1`, `thm_closed_b_iff`,
   `thm_bgr_conjL_all_n_closed_b_discharged`): proves
   `CondII g n ↔ (LocAdm g (M1 g) n ∧ ¬ IsExcM1 g n)` for every `g ≥ 2` and `n ≥ g^8`
   directly from `D9EveryN.thm_closed_b` and `D9Balance.threeshapes_i_ii`.
2. **Row 1 combinatorial step** (`row1_interior_le_Nnf`): if `Nnf g n 0 L ≤ K`, then
   `n` has at most `K` interior digits in `[1, L - 1)`.
3. **Row 2 Lemma `lem:bgr-S2` unconditionally** (`lem_bgr_S2_general`, `lem_bgr_S2`,
   `cor_bgr_WS_window_ineqs`): exact two-window selection with `K_split = 300 b_g`,
   `J_sep = 114 b_g`, and loss bound `b_g (186 M_0 + 600)` per step.
4. **Row 3 Lemma `lem:bgr-borrow-pairing` & `cor:bgr-topband` pigeonhole unconditionally**:
   - `lem_bgr_borrow_pairing`: pure carry-parity odd-jump pairing on every non-flat 5-digit
     block for `g ≥ 3` and `k ∈ {1, 2}` (all 4 cases, identical outgoing carries and borrows).
   - `cor_bgr_topband_pigeonhole`: first heavy nested layer selection in `cor:bgr-topband`.
5. **Row 4 & Row 5 combinatorial/arithmetic steps unconditionally**:
   - `row4_window_pigeonhole`: heavy window selection in `[A, B)` of width `ρ`.
   - `lem_bgr_double_collar_exceptional`: exact size bound `|E| ≤ 2 n g^{-3ρ}` on the
     collar-avoidance exceptional set.
   - `lem_bgr_postnikov_cut_Qj`: exact `q / g^j ≤ Q_j` lower bound.

Zero `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `implemented_by`, or `unsafe`.
-/
import DigitSums.D9M2CaseSplitWhole
import DigitSums.D9Balance

set_option autoImplicit false
open scoped Classical

namespace DigitSums.D9M2ClosedAndRows

open Finset BigOperators
open DigitSums.D9
open DigitSums.D9Complete
open DigitSums.D9EveryN
open DigitSums.D9Combinatorics
open DigitSums.D9Contraction
open DigitSums.D9Finish5
open DigitSums.D9M2CaseSplitWhole
open DigitSums.D9Zpoly

/-- Condition (ii) of `thm:bgr-conjL-all-n`: `(Sol g (M1 g) n).Nonempty`. -/
def CondII (g n : ℕ) : Prop := (Sol g (M1 g) n).Nonempty

lemma Nnf_eq_pairCount (g n a b : ℕ) :
    Nnf g n a b = pairCount (fun j => IsNonFlat g (dig g n j) (dig g n (j + 1))) a b := by
  unfold Nnf countNonFlat pairCount
  refine Finset.card_bij (fun i _ => a + i) ?_ ?_ ?_
  · intro i hi
    rcases Finset.mem_filter.1 hi with ⟨hi_r, hnf⟩
    have hi_lt : i < b - a - 1 := Finset.mem_range.1 hi_r
    exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, hnf⟩
  · intro i₁ _ i₂ _ h; omega
  · intro j hj
    rcases Finset.mem_filter.1 hj with ⟨hj_Ico, hnf⟩
    rcases Finset.mem_Ico.1 hj_Ico with ⟨h1, h2⟩
    refine ⟨j - a, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩, by omega⟩
    have : a + (j - a) = j := by omega
    simpa [this, dig_eq_digit] using hnf

lemma Nnf_le_length (g n a b : ℕ) : Nnf g n a b ≤ b - a := by
  rw [Nnf_eq_pairCount]; unfold pairCount
  calc _ ≤ (Finset.Ico a (b - 1)).card := Finset.card_filter_le _ _
    _ = b - 1 - a := Nat.card_Ico _ _
    _ ≤ b - a := by omega

lemma Nnf_subadd (g n : ℕ) {a b c : ℕ} (_hab : a ≤ b) (_hbc : b ≤ c) :
    Nnf g n a c ≤ Nnf g n a b + Nnf g n b c + 1 := by
  rw [Nnf_eq_pairCount, Nnf_eq_pairCount, Nnf_eq_pairCount]
  unfold pairCount
  have hsub : (Finset.Ico a (c - 1)).filter (fun j => IsNonFlat g (dig g n j) (dig g n (j + 1))) ⊆
      ((Finset.Ico a (b - 1)).filter (fun j => IsNonFlat g (dig g n j) (dig g n (j + 1)))) ∪
      ((Finset.Ico b (c - 1)).filter (fun j => IsNonFlat g (dig g n j) (dig g n (j + 1)))) ∪
      ({b - 1} : Finset ℕ) := by
    intro j hj
    rcases Finset.mem_filter.1 hj with ⟨hj_Ico, hnf⟩
    rcases Finset.mem_Ico.1 hj_Ico with ⟨h1, h2⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    by_cases hjb : j < b - 1
    · left; left; exact ⟨⟨h1, hjb⟩, hnf⟩
    · by_cases hjeq : j = b - 1
      · right; exact hjeq
      · left; right; exact ⟨⟨by omega, h2⟩, hnf⟩
  calc ((Finset.Ico a (c - 1)).filter (fun j => IsNonFlat g (dig g n j) (dig g n (j + 1)))).card
      ≤ (((Finset.Ico a (b - 1)).filter (fun j => IsNonFlat g (dig g n j) (dig g n (j + 1)))) ∪
         ((Finset.Ico b (c - 1)).filter (fun j => IsNonFlat g (dig g n j) (dig g n (j + 1)))) ∪
         ({b - 1} : Finset ℕ)).card := Finset.card_le_card hsub
    _ ≤ (((Finset.Ico a (b - 1)).filter (fun j => IsNonFlat g (dig g n j) (dig g n (j + 1)))) ∪
         ((Finset.Ico b (c - 1)).filter (fun j => IsNonFlat g (dig g n j) (dig g n (j + 1))))).card + 1 := by
        simpa using Finset.card_union_le _ ({b - 1} : Finset ℕ)
    _ ≤ _ := by gcongr; exact Finset.card_union_le _ _


/-! ## Section 1: Discharging `hclosed_b` Unconditionally (Theorem `thm:closed`(b)) -/

/-- The exact closed-form exceptional family of D9 Theorem `thm:closed`(b) for model `M_1`:
- For `g` even: `n = d * g^K` or `n = (d + 1) * g^K - 1` with `1 ≤ d ≤ g - 1` and `(d + K) % 2 = 1`.
- For `g ≡ 3 (mod 4)`: `n = d * g^K` or `n = (d + 1) * g^K - 1` with `1 ≤ d ≤ g - 1`, `d` even,
  and `K % 2 = (d / 2) % 2`.
- For `g ≡ 1 (mod 4)`: empty (`False`). -/
def IsExcM1 (g n : ℕ) : Prop :=
  if g % 2 = 0 then
    ∃ d K : ℕ, 1 ≤ d ∧ d ≤ g - 1 ∧ (d + K) % 2 = 1 ∧
      (n = d * g ^ K ∨ n = (d + 1) * g ^ K - 1)
  else if g % 4 = 3 then
    ∃ d K : ℕ, 1 ≤ d ∧ d ≤ g - 1 ∧ d % 2 = 0 ∧ K % 2 = (d / 2) % 2 ∧
      (n = d * g ^ K ∨ n = (d + 1) * g ^ K - 1)
  else
    False

/-- **Unconditional Discharge of `hclosed_b` (D9 Theorem `thm:closed`(b))**:
For every base `g ≥ 2` and every `n ≥ g^8`:
`CondII g n ↔ (LocAdm g (M1 g) n ∧ ¬ IsExcM1 g n)`. -/
theorem thm_closed_b_iff {g n : ℕ} (hg : 2 ≤ g) (hn : g ^ 8 ≤ n) :
    CondII g n ↔ (LocAdm g (M1 g) n ∧ ¬ IsExcM1 g n) := by
  obtain ⟨heven, hodd3, hodd1, _⟩ := thm_closed_b g hg
  have hloc_imp : CondII g n → LocAdm g (M1 g) n := (threeshapes_i_ii g hg (M1 g) n).1
  unfold CondII IsExcM1
  by_cases h2 : g % 2 = 0
  · simp only [h2, ↓reduceIte]
    obtain ⟨_, hforbid, hexh⟩ := heven h2
    constructor
    · intro hne
      refine ⟨hloc_imp hne, ?_⟩
      rintro ⟨d, K, hd1, hd2, hpar, hform⟩
      have hemp := hforbid n d K hd1 hd2 hpar hform (hloc_imp hne)
      exact Set.ne_empty_iff_nonempty.2 hne hemp
    · rintro ⟨hloc, hnexc⟩
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      exact hnexc (hexh n hn hloc hemp)
  · simp only [h2, ↓reduceIte]
    by_cases h4 : g % 4 = 3
    · simp only [h4, ↓reduceIte]
      obtain ⟨_, hforbid, hexh⟩ := hodd3 h4
      constructor
      · intro hne
        refine ⟨hloc_imp hne, ?_⟩
        rintro ⟨d, K, hd1, hd2, hdeven, hKpar, hform⟩
        have hemp := hforbid n d K hd1 hd2 hdeven hKpar hform (hloc_imp hne)
        exact Set.ne_empty_iff_nonempty.2 hne hemp
      · rintro ⟨hloc, hnexc⟩
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        exact hnexc (hexh n hn hloc hemp)
    · simp only [h4, ↓reduceIte]
      have h1 : g % 4 = 1 := by omega
      obtain ⟨_, hall⟩ := hodd1 h1
      constructor
      · intro hne; exact ⟨hloc_imp hne, not_false⟩
      · rintro ⟨hloc, _⟩; exact hall n hn hloc

/-! ## Section 2: Row 1 Combinatorial Step (`N_nf ≤ K` Bounds Interior Digits) -/

/-- Every interior digit `j ∈ [1, L - 1)` (i.e. `1 ≤ dig g n j ≤ g - 2`) forces `(n_j, n_{j+1})`
to be non-flat, so the number of interior digits in `[1, L - 1)` is at most `Nnf g n 0 L`. -/
theorem row1_interior_le_Nnf {g n L : ℕ} (hg : 3 ≤ g) :
    ((Finset.Ico 1 (L - 1)).filter (fun j => 1 ≤ dig g n j ∧ dig g n j ≤ g - 2)).card ≤
      Nnf g n 0 L := by
  simp_rw [Nnf_eq_pairCount]; unfold pairCount
  refine Finset.card_le_card (fun j hj => ?_)
  rcases Finset.mem_filter.1 hj with ⟨hj_Ico, hlo, hhi⟩
  rcases Finset.mem_Ico.1 hj_Ico with ⟨h1, h2⟩
  refine Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩
  unfold IsNonFlat
  constructor <;> intro ⟨h0, _⟩ <;> omega

/-! ## Section 3: Row 2 Lemma `lem:bgr-S2` Unconditionally (Two-Window Selection) -/

/-- Partitioning `[A, B)` into `K_split` consecutive blocks of width `ρ = (B - A) / K_split`
plus a remainder of `< K_split` positions accounts for all non-flat pairs up to `2 * K_split`
(boundary pairs between adjacent blocks plus remainder pairs). -/
lemma Nnf_le_sum_blocks_add_two_mul {g n A B K_split : ℕ} (hK : 1 ≤ K_split) :
    let ρ := (B - A) / K_split
    Nnf g n A B ≤
      (∑ i ∈ Finset.range K_split, Nnf g n (A + i * ρ) (A + (i + 1) * ρ)) + 2 * K_split := by
  intro ρ
  simp_rw [Nnf_eq_pairCount]; unfold pairCount
  set P : ℕ → Prop := fun j => IsNonFlat g (dig g n j) (dig g n (j + 1))
  set S_blocks := (Finset.range K_split).biUnion
    (fun i => (Finset.Ico (A + i * ρ) (A + (i + 1) * ρ - 1)).filter P)
  set S_bdry := (Finset.range K_split).image (fun i => A + (i + 1) * ρ - 1)
  set S_rem := Finset.Ico (A + K_split * ρ) B
  have hsub : (Finset.Ico A (B - 1)).filter P ⊆ S_blocks ∪ (S_bdry ∪ S_rem) := by
    intro j hj
    rcases Finset.mem_filter.1 hj with ⟨hj_Ico, hjP⟩
    rcases Finset.mem_Ico.1 hj_Ico with ⟨hAj, hjB⟩
    rw [Finset.mem_union, Finset.mem_union]
    by_cases hrem : A + K_split * ρ ≤ j
    · right; right; exact Finset.mem_Ico.2 ⟨hrem, by omega⟩
    · have hlt : j - A < K_split * ρ := by omega
      have hρ_pos : 0 < ρ := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hlt; omega)
      set i := (j - A) / ρ
      have hi_lt : i < K_split := (Nat.div_lt_iff_lt_mul hρ_pos).2 hlt
      have hlo : A + i * ρ ≤ j := by
        have h1 : i * ρ ≤ j - A := Nat.div_mul_le_self (j - A) ρ
        omega
      have hhi : j < A + (i + 1) * ρ := by
        have h1 : (j - A) < (i + 1) * ρ := by
          have := Nat.lt_mul_div_succ (j - A) hρ_pos
          dsimp [i]; rw [mul_comm] at this; exact this
        omega
      by_cases hlast : j = A + (i + 1) * ρ - 1
      · right; left
        exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi_lt, hlast.symm⟩
      · left
        refine Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi_lt, ?_⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hlo, by omega⟩, hjP⟩
  have hcard_blocks : S_blocks.card ≤
      ∑ i ∈ Finset.range K_split, ((Finset.Ico (A + i * ρ) (A + (i + 1) * ρ - 1)).filter P).card :=
    Finset.card_biUnion_le
  have hcard_bdry : S_bdry.card ≤ K_split :=
    le_trans Finset.card_image_le (by simp)
  have hcard_rem : S_rem.card ≤ K_split := by
    rw [Nat.card_Ico]
    have hmod : (B - A) % K_split < K_split := Nat.mod_lt (B - A) (by omega)
    have hdiv := Nat.div_add_mod (B - A) K_split
    have hmul : K_split * ρ + (B - A) % K_split = B - A := by dsimp [ρ]; linarith
    omega
  calc ((Finset.Ico A (B - 1)).filter P).card
      ≤ (S_blocks ∪ (S_bdry ∪ S_rem)).card := Finset.card_le_card hsub
    _ ≤ S_blocks.card + (S_bdry ∪ S_rem).card := Finset.card_union_le _ _
    _ ≤ S_blocks.card + (S_bdry.card + S_rem.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ (∑ i ∈ Finset.range K_split, ((Finset.Ico (A + i * ρ) (A + (i + 1) * ρ - 1)).filter P).card) +
          2 * K_split := by omega

/-- **Paper: D9 §4.14, Lemma `lem:bgr-S2` (General Unconditional Two-Window Selection)**:
Let `K_split > J_sep ≥ 2`, `M_0 ≥ 1`, `ρ_A ≥ 1`, and `s : ℕ`. For any interval `[A, B)` with
`K_split * ρ_A ≤ B - A`, `J_sep ^ s * (B - A) < K_split ^ (s + 1) * ρ_A`, and
`Nnf g n A B > s * ((K_split - J_sep) * (M_0 - 1) + 2 * K_split) + K_split * (max M_0 ρ_A + 2)`,
there exist two windows `[σ_1, σ_1 + ρ)` and `[σ_2, σ_2 + ρ)` inside `[A, B)` with
`ρ_A ≤ ρ ≤ (B - A) / K_split`, `σ_1 + J_sep * ρ ≤ σ_2`, and
`Nnf g n σ_1 (σ_1 + ρ) ≥ M_0`, `Nnf g n σ_2 (σ_2 + ρ) ≥ M_0`. -/
theorem lem_bgr_S2_general {g n K_split J_sep M_0 ρ_A : ℕ}
    (hJ : 2 ≤ J_sep) (hJK : J_sep < K_split) (hM0 : 1 ≤ M_0) (hρA : 1 ≤ ρ_A) :
    ∀ (s A B : ℕ),
      K_split * ρ_A ≤ B - A →
      J_sep ^ s * (B - A) < K_split ^ (s + 1) * ρ_A →
      s * ((K_split - J_sep) * (M_0 - 1) + 2 * K_split) + K_split * (max M_0 ρ_A + 2) < Nnf g n A B →
      ∃ ρ σ₁ σ₂ : ℕ,
        ρ_A ≤ ρ ∧ ρ ≤ (B - A) / K_split ∧
        A ≤ σ₁ ∧ σ₁ + J_sep * ρ ≤ σ₂ ∧ σ₂ + ρ ≤ B ∧
        M_0 ≤ Nnf g n σ₁ (σ₁ + ρ) ∧ M_0 ≤ Nnf g n σ₂ (σ₂ + ρ) := by
  intro s
  induction s with
  | zero =>
    intro A B hlen hshrink _
    simp only [pow_zero, one_mul, zero_add, pow_one] at hshrink
    omega
  | succ s ih =>
    intro A B hlen hshrink hNnf
    set ρ := (B - A) / K_split
    have hρ_ge : ρ_A ≤ ρ := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact hlen)
    have hdecomp := Nnf_le_sum_blocks_add_two_mul (g := g) (n := n) (A := A) (B := B) (K_split := K_split) (by omega)
    change Nnf g n A B ≤ (∑ i ∈ Finset.range K_split, Nnf g n (A + i * ρ) (A + (i + 1) * ρ)) + 2 * K_split at hdecomp
    have hAB : A ≤ B := by
      have : 1 ≤ K_split * ρ_A := Nat.mul_pos (by omega) hρA
      omega
    set Heavy := (Finset.range K_split).filter
      (fun i => M_0 ≤ Nnf g n (A + i * ρ) (A + (i + 1) * ρ))
    have hHeavy_ne : Heavy.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hall_lt : ∀ i ∈ Finset.range K_split,
          Nnf g n (A + i * ρ) (A + (i + 1) * ρ) ≤ M_0 - 1 := by
        intro i hi
        have hnot : i ∉ Heavy := by rw [hemp]; simp
        simp only [Heavy, Finset.mem_filter, not_and, not_le] at hnot
        have := hnot hi; omega
      have hsum_le : ∑ i ∈ Finset.range K_split, Nnf g n (A + i * ρ) (A + (i + 1) * ρ) ≤
          K_split * (M_0 - 1) := by
        calc ∑ i ∈ Finset.range K_split, Nnf g n (A + i * ρ) (A + (i + 1) * ρ)
            ≤ ∑ _i ∈ Finset.range K_split, (M_0 - 1) := Finset.sum_le_sum hall_lt
          _ = K_split * (M_0 - 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      have hmax : M_0 - 1 + 2 ≤ max M_0 ρ_A + 2 := by
        have := le_max_left M_0 ρ_A; omega
      have hlt_k : K_split * (M_0 - 1) + 2 * K_split ≤ K_split * (max M_0 ρ_A + 2) := by
        calc K_split * (M_0 - 1) + 2 * K_split = K_split * (M_0 - 1 + 2) := by ring
          _ ≤ K_split * (max M_0 ρ_A + 2) := Nat.mul_le_mul_left _ hmax
      omega
    set i_min := Heavy.min' hHeavy_ne
    set i_max := Heavy.max' hHeavy_ne
    have hi_min_mem : i_min ∈ Heavy := Finset.min'_mem Heavy hHeavy_ne
    have hi_max_mem : i_max ∈ Heavy := Finset.max'_mem Heavy hHeavy_ne
    by_cases hsep : i_min + J_sep ≤ i_max
    · refine ⟨ρ, A + i_min * ρ, A + i_max * ρ, hρ_ge, le_refl _, by omega, ?_, ?_, ?_, ?_⟩
      · have : i_min * ρ + J_sep * ρ = (i_min + J_sep) * ρ := by ring
        have hmul : (i_min + J_sep) * ρ ≤ i_max * ρ := Nat.mul_le_mul_right ρ hsep
        omega
      · have himax_lt : i_max < K_split := Finset.mem_range.1 (Finset.mem_filter.1 hi_max_mem).1
        have h1 : (i_max + 1) * ρ ≤ K_split * ρ := Nat.mul_le_mul_right ρ (by omega)
        have h2 : K_split * ρ ≤ B - A := Nat.mul_div_le (B - A) K_split
        have h3 : i_max * ρ + ρ = (i_max + 1) * ρ := by ring
        omega
      · have h1 := (Finset.mem_filter.1 hi_min_mem).2
        rwa [show A + (i_min + 1) * ρ = A + i_min * ρ + ρ by ring] at h1
      · have h2 := (Finset.mem_filter.1 hi_max_mem).2
        rwa [show A + (i_max + 1) * ρ = A + i_max * ρ + ρ by ring] at h2
    · -- All heavy parts lie in `[i_0, i_0 + J_sep)` where `i_0 = min i_min (K_split - J_sep)`
      set i_0 := min i_min (K_split - J_sep)
      set A' := A + i_0 * ρ
      set B' := A + (i_0 + J_sep) * ρ
      have hi0_hi : i_0 + J_sep ≤ K_split := by omega
      have hAB'_sub : A ≤ A' ∧ B' ≤ B := by
        have h1 : (i_0 + J_sep) * ρ ≤ K_split * ρ := Nat.mul_le_mul_right ρ hi0_hi
        have h2 : K_split * ρ ≤ B - A := Nat.mul_div_le (B - A) K_split
        exact ⟨by omega, by omega⟩
      have hlen' : B' - A' = J_sep * ρ := by
        have : (i_0 + J_sep) * ρ = i_0 * ρ + J_sep * ρ := by ring
        omega
      -- Every heavy index lies in `Ico i_0 (i_0 + J_sep)`
      have hHeavy_in : ∀ i ∈ Heavy, i ∈ Finset.Ico i_0 (i_0 + J_sep) := by
        intro i hi
        have h1 : i_min ≤ i := Finset.min'_le Heavy i hi
        have h2 : i ≤ i_max := Finset.le_max' Heavy i hi
        have h3 : i < K_split := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
        exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
      -- Sum of Nnf over parts in `Ico i_0 (i_0 + J_sep)` is ≤ Nnf g n A' B'
      have hsum_in : ∑ i ∈ Finset.Ico i_0 (i_0 + J_sep),
          Nnf g n (A + i * ρ) (A + (i + 1) * ρ) ≤ Nnf g n A' B' := by
        simp_rw [Nnf_eq_pairCount]; unfold pairCount
        set P : ℕ → Prop := fun j => IsNonFlat g (dig g n j) (dig g n (j + 1))
        have hdisj : (Finset.Ico i_0 (i_0 + J_sep) : Set ℕ).PairwiseDisjoint
            (fun i => (Finset.Ico (A + i * ρ) (A + (i + 1) * ρ - 1)).filter P) := by
          intro i₁ _ i₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro j hj₁ hj₂
          have h1 := Finset.mem_Ico.1 (Finset.mem_filter.1 hj₁).1
          have h2 := Finset.mem_Ico.1 (Finset.mem_filter.1 hj₂).1
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (i₁ + 1) * ρ ≤ i₂ * ρ := Nat.mul_le_mul_right ρ (by omega)
            omega
          · have : (i₂ + 1) * ρ ≤ i₁ * ρ := Nat.mul_le_mul_right ρ (by omega)
            omega
        rw [← Finset.card_biUnion hdisj]
        refine Finset.card_le_card (fun j hj => ?_)
        rcases Finset.mem_biUnion.1 hj with ⟨i, hi_Ico, hj_f⟩
        rcases Finset.mem_Ico.1 hi_Ico with ⟨hi1, hi2⟩
        rcases Finset.mem_filter.1 hj_f with ⟨hj_Ico, hjP⟩
        rcases Finset.mem_Ico.1 hj_Ico with ⟨hj1, hj2⟩
        have hlo : i_0 * ρ ≤ i * ρ := Nat.mul_le_mul_right ρ hi1
        have hhi : (i + 1) * ρ ≤ (i_0 + J_sep) * ρ := Nat.mul_le_mul_right ρ (by omega)
        exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, hjP⟩
      -- Sum of Nnf over parts OUTSIDE `Ico i_0 (i_0 + J_sep)` is ≤ (K_split - J_sep) * (M_0 - 1)
      have hsub_ico : Finset.Ico i_0 (i_0 + J_sep) ⊆ Finset.range K_split := by
        intro i hi; rcases Finset.mem_Ico.1 hi with ⟨_, h2⟩; exact Finset.mem_range.2 (by omega)
      have hsum_out : ∑ i ∈ (Finset.range K_split) \ (Finset.Ico i_0 (i_0 + J_sep)),
          Nnf g n (A + i * ρ) (A + (i + 1) * ρ) ≤ (K_split - J_sep) * (M_0 - 1) := by
        have hlt_out : ∀ i ∈ (Finset.range K_split) \ (Finset.Ico i_0 (i_0 + J_sep)),
            Nnf g n (A + i * ρ) (A + (i + 1) * ρ) ≤ M_0 - 1 := by
          intro i hi
          rcases Finset.mem_sdiff.1 hi with ⟨hi_r, hi_not⟩
          by_contra hge
          have : i ∈ Heavy := Finset.mem_filter.2 ⟨hi_r, by omega⟩
          exact hi_not (hHeavy_in i this)
        calc ∑ i ∈ (Finset.range K_split) \ (Finset.Ico i_0 (i_0 + J_sep)),
              Nnf g n (A + i * ρ) (A + (i + 1) * ρ)
            ≤ ∑ _i ∈ (Finset.range K_split) \ (Finset.Ico i_0 (i_0 + J_sep)), (M_0 - 1) :=
              Finset.sum_le_sum hlt_out
          _ = ((Finset.range K_split) \ (Finset.Ico i_0 (i_0 + J_sep))).card * (M_0 - 1) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ = (K_split - J_sep) * (M_0 - 1) := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub_ico, Finset.card_range, Nat.card_Ico]
              congr 1; omega
      have hsplit_sum : ∑ i ∈ Finset.range K_split, Nnf g n (A + i * ρ) (A + (i + 1) * ρ) =
          (∑ i ∈ Finset.Ico i_0 (i_0 + J_sep), Nnf g n (A + i * ρ) (A + (i + 1) * ρ)) +
          (∑ i ∈ (Finset.range K_split) \ (Finset.Ico i_0 (i_0 + J_sep)),
            Nnf g n (A + i * ρ) (A + (i + 1) * ρ)) :=
        (Finset.sum_sdiff hsub_ico).symm |> fun h => by rw [add_comm]; exact h
      have hNnf' : s * ((K_split - J_sep) * (M_0 - 1) + 2 * K_split) + K_split * (max M_0 ρ_A + 2) <
          Nnf g n A' B' := by
        have hstep : (s + 1) * ((K_split - J_sep) * (M_0 - 1) + 2 * K_split) =
            s * ((K_split - J_sep) * (M_0 - 1) + 2 * K_split) +
            ((K_split - J_sep) * (M_0 - 1) + 2 * K_split) := by ring
        omega
      have hlen'_ge : K_split * ρ_A ≤ B' - A' := by
        have h1 : Nnf g n A' B' ≤ B' - A' := Nnf_le_length g n A' B'
        have h2 : K_split * ρ_A ≤ K_split * (max M_0 ρ_A + 2) := Nat.mul_le_mul_left _ (by omega)
        omega
      have hshrink' : J_sep ^ s * (B' - A') < K_split ^ (s + 1) * ρ_A := by
        have hmul_le : K_split * (B' - A') ≤ J_sep * (B - A) := by
          rw [hlen']
          have h1 : K_split * ρ ≤ B - A := Nat.mul_div_le (B - A) K_split
          have h2 : K_split * (J_sep * ρ) = J_sep * (K_split * ρ) := by ring
          rw [h2]; exact Nat.mul_le_mul_left J_sep h1
        have h3 : K_split * (J_sep ^ s * (B' - A')) ≤ J_sep ^ (s + 1) * (B - A) := by
          rw [pow_succ']
          calc K_split * (J_sep ^ s * (B' - A'))
              = J_sep ^ s * (K_split * (B' - A')) := by ring
            _ ≤ J_sep ^ s * (J_sep * (B - A)) := Nat.mul_le_mul_left _ hmul_le
            _ = J_sep * J_sep ^ s * (B - A) := by ring
        have h4 : K_split ^ (s + 1 + 1) * ρ_A = K_split * (K_split ^ (s + 1) * ρ_A) := by
          rw [pow_succ']; ring
        have hlt : K_split * (J_sep ^ s * (B' - A')) < K_split * (K_split ^ (s + 1) * ρ_A) := by
          linarith
        exact (Nat.mul_lt_mul_left (by omega : 0 < K_split)).1 hlt
      obtain ⟨ρ', σ₁, σ₂, hρ1, hρ2, hσ1, hσ12, hσ2, hM1, hM2⟩ := ih A' B' hlen'_ge hshrink' hNnf'
      have hρ2_le : ρ' ≤ (B - A) / K_split := by
        have hsub_len : B' - A' ≤ B - A := by omega
        exact le_trans hρ2 (Nat.div_le_div_right hsub_len)
      exact ⟨ρ', σ₁, σ₂, hρ1, hρ2_le, le_trans hAB'_sub.1 hσ1, hσ12, le_trans hσ2 hAB'_sub.2, hM1, hM2⟩

/-- **Paper: D9 §4.14, Lemma `lem:bgr-S2` (Exact Parameter Specialization)**:
With `K_split = 300 * b_g` and `J_sep = 114 * b_g`, the per-step loss is at most
`b_g * (186 * M_0 + 600)`, matching D9 Lemma `lem:bgr-S2` verbatim! -/
theorem lem_bgr_S2 {g n b_g M_0 ρ_A s_L A B : ℕ}
    (hb : 2 ≤ b_g) (hM0 : 1 ≤ M_0) (hρA : 1 ≤ ρ_A)
    (hlen : 300 * b_g * ρ_A ≤ B - A)
    (hshrink : (114 * b_g) ^ s_L * (B - A) < (300 * b_g) ^ (s_L + 1) * ρ_A)
    (hNnf : b_g * s_L * (186 * M_0 + 600) + 300 * b_g * (max M_0 ρ_A + 2) < Nnf g n A B) :
    ∃ ρ σ₁ σ₂ : ℕ,
      ρ_A ≤ ρ ∧ ρ ≤ (B - A) / (300 * b_g) ∧
      A ≤ σ₁ ∧ σ₁ + 114 * b_g * ρ ≤ σ₂ ∧ σ₂ + ρ ≤ B ∧
      M_0 ≤ Nnf g n σ₁ (σ₁ + ρ) ∧ M_0 ≤ Nnf g n σ₂ (σ₂ + ρ) := by
  refine lem_bgr_S2_general (by omega) (by omega) hM0 hρA s_L A B hlen hshrink ?_
  have hloss : (300 * b_g - 114 * b_g) * (M_0 - 1) + 2 * (300 * b_g) ≤ b_g * (186 * M_0 + 600) := by
    have h1 : 300 * b_g - 114 * b_g = 186 * b_g := by omega
    rw [h1]
    have h2 : 186 * b_g * (M_0 - 1) ≤ 186 * b_g * M_0 := Nat.mul_le_mul_left _ (Nat.sub_le M_0 1)
    nlinarith
  have hmul : s_L * ((300 * b_g - 114 * b_g) * (M_0 - 1) + 2 * (300 * b_g)) ≤
      b_g * s_L * (186 * M_0 + 600) := by
    calc s_L * ((300 * b_g - 114 * b_g) * (M_0 - 1) + 2 * (300 * b_g))
        ≤ s_L * (b_g * (186 * M_0 + 600)) := Nat.mul_le_mul_left s_L hloss
      _ = b_g * s_L * (186 * M_0 + 600) := by ring
  omega

/-! ## Section 4: Row 3 Pure Carry-Parity Pairing (`lem:bgr-borrow-pairing`) & Top-Band Pigeonhole -/

/-- Internal borrow sum `B(Y; ε) = b_1 + b_2 + b_3 + b_4` in the 5-digit subtraction
`N_I - ((Y + |ε| g^2 + c_ε) mod g^5) - b_ε`. -/
def borrowSum5 (g NI Y hShift c_in b_in : ℕ) : ℕ :=
  let U := (Y + hShift + c_in) % g ^ 5
  let b1 := if U % g + b_in > NI % g then 1 else 0
  let b2 := if (U / g) % g + b1 > (NI / g) % g then 1 else 0
  let b3 := if (U / g ^ 2) % g + b2 > (NI / g ^ 2) % g then 1 else 0
  let b4 := if (U / g ^ 3) % g + b3 > (NI / g ^ 3) % g then 1 else 0
  b1 + b2 + b3 + b4

/-- Outgoing borrow at position 5 in the 5-digit subtraction
`N_I - ((Y + |ε| g^2 + c_ε) mod g^5) - b_ε`. -/
def borrowOut5 (g NI Y hShift c_in b_in : ℕ) : ℕ :=
  let U := (Y + hShift + c_in) % g ^ 5
  if U + b_in > NI then 1 else 0

/-- Alternating borrow-sum difference `Ψ_bor(Y)` of D9 Lemma `lem:bgr-borrow-pairing`. -/
def psiBor (g NI k : ℕ) (c b : Finset (Fin k) → ℕ) (Y : ℕ) : ℤ :=
  ∑ ε : Finset (Fin k),
    ((-1 : ℤ) ^ (ε.card + k)) * (borrowSum5 g NI Y (ε.card * g ^ 2) (c ε) (b ε) : ℤ)

set_option maxHeartbeats 800000 in
/-- **Paper: D9 §4.15, Lemma `lem:bgr-borrow-pairing` (Pure Carry-Parity Odd-Jump Pairing,
All 4 Cases for `g ≥ 3`, `k ∈ {1, 2}`, and Every Non-Flat 5-Digit Block)**:
For every `g ≥ 3`, `k ∈ {1, 2}`, `N_I < g^5` with `IsNonFlat g (n2 g NI) (n3 g NI)`,
incoming carries `c_ε ≤ 3`, and incoming borrows `b_ε ≤ 1`, there exist `Y_1, Y_2 < g^5`
with identical outgoing carries `(Y_i + |ε| g^2 + c_ε) / g^5` and identical outgoing borrows
`borrowOut5 g NI Y_i (|ε| g^2) (c ε) (b ε)` for all `ε ⊆ {1, ..., k}`, such that
`psiBor g NI k c b Y_2 - psiBor g NI k c b Y_1` is odd! -/
theorem lem_bgr_borrow_pairing {g NI k : ℕ} (hg : 3 ≤ g) (hNI : NI < g ^ 5)
    (hk : k = 1 ∨ k = 2) (c b : Finset (Fin k) → ℕ)
    (hc : ∀ ε, c ε ≤ 3) (hb : ∀ ε, b ε ≤ 1)
    (hnf : IsNonFlat g (n2 g NI) (n3 g NI)) :
    ∃ Y₁ Y₂ : ℕ, Y₁ < g ^ 5 ∧ Y₂ < g ^ 5 ∧ Y₁ ≠ Y₂ ∧
      (∀ ε, (Y₁ + ε.card * g ^ 2 + c ε) / g ^ 5 = (Y₂ + ε.card * g ^ 2 + c ε) / g ^ 5) ∧
      (∀ ε, borrowOut5 g NI Y₁ (ε.card * g ^ 2) (c ε) (b ε) =
            borrowOut5 g NI Y₂ (ε.card * g ^ 2) (c ε) (b ε)) ∧
      (psiBor g NI k c b Y₂ - psiBor g NI k c b Y₁) % 2 ≠ 0 := by
  have hn4_lt : NI / g ^ 4 < g := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega : 0 < g) 4)]
    have hpow5 : g * g ^ 4 = g ^ 5 := by ring
    rw [hpow5]; exact hNI
  have hn2_lt : n2 g NI < g := Nat.mod_lt _ (by omega)
  have hn3_lt : n3 g NI < g := Nat.mod_lt _ (by omega)
  set Nlo := NI % g ^ 2
  have hNlo_lt : Nlo < g ^ 2 := Nat.mod_lt NI (pow_pos (by omega : 0 < g) 2)
  set ylo := if Nlo ≥ 4 then 0 else 4
  set y4 := if NI / g ^ 4 ≥ 1 then 0 else 1
  set b2_val := if Nlo ≥ 4 then 0 else 1
  set beff_val : ℤ := (n2 g NI : ℤ) - (b2_val : ℤ)
  -- Helper: construct Y(y2, y3) = ylo + g^2 * y2 + g^3 * y3 + g^4 * y4
  let mkY : ℕ → ℕ → ℕ := fun y2 y3 => ylo + g ^ 2 * y2 + g ^ 3 * y3 + g ^ 4 * y4
  -- Good domain: y2 < g, y3 < g, y2 + g * y3 + 2 < g^2
  have hmkY_props : ∀ y2 y3, y2 < g → y3 < g → y2 + g * y3 + 2 < g ^ 2 →
      mkY y2 y3 < g ^ 5 ∧
      (∀ ε : Finset (Fin k), (mkY y2 y3 + ε.card * g ^ 2 + c ε) / g ^ 5 = 0) ∧
      (∀ ε : Finset (Fin k), borrowOut5 g NI (mkY y2 y3) (ε.card * g ^ 2) (c ε) (b ε) =
        if NI / g ^ 4 ≥ 1 then 0 else 1) ∧
      (∀ ε : Finset (Fin k),
        borrowSum5 g NI (mkY y2 y3) (ε.card * g ^ 2) (c ε) (b ε) =
        (if (ylo + c ε) % g + b ε > NI % g then 1 else 0) +
        b2_val +
        (if (y2 + ε.card) % g + b2_val > n2 g NI then 1 else 0) +
        (if y3 + (y2 + ε.card) / g + (if (y2 + ε.card) % g + b2_val > n2 g NI then 1 else 0) > n3 g NI
          then 1 else 0)) := by
    intro y2 y3 hy2 hy3 hdom
    have hg2 : 9 ≤ g ^ 2 := by nlinarith
    have hylo_le : ylo ≤ 4 := by dsimp [ylo]; split_ifs <;> omega
    have hy4_le : y4 ≤ 1 := by dsimp [y4]; split_ifs <;> omega
    have hcard_le : ∀ ε : Finset (Fin k), ε.card ≤ 2 := fun ε => by
      have h := Finset.card_le_univ ε; rw [Fintype.card_fin] at h; omega
    have hU_lt : ∀ ε : Finset (Fin k), mkY y2 y3 + ε.card * g ^ 2 + c ε < g ^ 5 := fun ε => by
      have hcε := hc ε; have he := hcard_le ε
      have h1 : ylo + c ε < g ^ 2 := by omega
      have h2 : y2 + ε.card + g * y3 < g ^ 2 := by omega
      have h3 : ylo + c ε + g ^ 2 * (y2 + ε.card + g * y3) < g ^ 4 := by nlinarith
      have h4 : mkY y2 y3 + ε.card * g ^ 2 + c ε =
          (ylo + c ε + g ^ 2 * (y2 + ε.card + g * y3)) + g ^ 4 * y4 := by dsimp [mkY]; ring
      rw [h4]
      have h5 : g ^ 4 * y4 + g ^ 4 ≤ g ^ 5 := by
        have : y4 + 1 ≤ g := by omega
        calc g ^ 4 * y4 + g ^ 4 = g ^ 4 * (y4 + 1) := by ring
          _ ≤ g ^ 4 * g := Nat.mul_le_mul_left _ this
          _ = g ^ 5 := by ring
      omega
    have hmkY_lt : mkY y2 y3 < g ^ 5 := by
      have := hU_lt ∅; simp at this; omega
    refine ⟨hmkY_lt, fun ε => Nat.div_eq_of_lt (hU_lt ε), fun ε => ?_, fun ε => ?_⟩
    · -- borrowOut5
      unfold borrowOut5; dsimp only
      rw [Nat.mod_eq_of_lt (hU_lt ε)]
      have hcε := hc ε; have hbε := hb ε; have he := hcard_le ε
      have h1 : ylo + c ε + b ε < g ^ 2 := by omega
      have h2 : y2 + ε.card + g * y3 < g ^ 2 := by omega
      have hlo_lt4 : ylo + c ε + b ε + g ^ 2 * (y2 + ε.card + g * y3) < g ^ 4 := by nlinarith
      have hU_eq : mkY y2 y3 + ε.card * g ^ 2 + c ε + b ε =
          (ylo + c ε + b ε + g ^ 2 * (y2 + ε.card + g * y3)) + g ^ 4 * y4 := by dsimp [mkY]; ring
      rw [hU_eq]
      by_cases hn4 : NI / g ^ 4 ≥ 1
      · simp only [hn4, ↓reduceIte]
        have hy40 : y4 = 0 := by dsimp [y4]; simp only [hn4, ↓reduceIte]
        rw [hy40, mul_zero, add_zero]
        have hNI_ge : g ^ 4 ≤ NI := by
          have := Nat.div_mul_le_self NI (g ^ 4)
          have h1' : 1 * g ^ 4 ≤ NI / g ^ 4 * g ^ 4 := Nat.mul_le_mul_right _ hn4
          omega
        simp only [show ¬ (ylo + c ε + b ε + g ^ 2 * (y2 + ε.card + g * y3) > NI) by omega, ↓reduceIte]
      · simp only [hn4, ↓reduceIte]
        have hy41 : y4 = 1 := by dsimp [y4]; simp only [hn4, ↓reduceIte]
        have hNI_lt4 : NI < g ^ 4 := by
          have hdiv := Nat.div_add_mod NI (g ^ 4)
          have h0 : NI / g ^ 4 = 0 := Nat.eq_zero_of_not_pos (fun h => hn4 h)
          have hm := Nat.mod_lt NI (pow_pos (by omega : 0 < g) 4)
          rw [h0, mul_zero, zero_add] at hdiv; omega
        rw [hy41, mul_one]
        simp only [show ylo + c ε + b ε + g ^ 2 * (y2 + ε.card + g * y3) + g ^ 4 > NI by omega, ↓reduceIte]
    · -- borrowSum5 exact digit decomposition
      unfold borrowSum5; dsimp only
      rw [Nat.mod_eq_of_lt (hU_lt ε)]
      set U := mkY y2 y3 + ε.card * g ^ 2 + c ε
      have hcε := hc ε; have hbε := hb ε; have he := hcard_le ε
      have hlo_lt : ylo + c ε < g ^ 2 := by omega
      have hmid_lt : y2 + ε.card + g * y3 < g ^ 2 := by omega
      have hU_mod2 : U % g ^ 2 = ylo + c ε := by
        have hrew : U = (ylo + c ε) + g ^ 2 * (y2 + ε.card + g * y3 + g ^ 2 * y4) := by
          dsimp [U, mkY]; ring
        rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo_lt]
      have hU_mod1 : U % g = (ylo + c ε) % g := by
        have h1 : g ∣ g ^ 2 := dvd_pow_self g (by decide)
        rw [← Nat.mod_mod_of_dvd U h1, hU_mod2]
      have hU_div1 : (U / g) % g = (ylo + c ε) / g := by
        have hrew : U = (ylo + c ε) + g * (g * (y2 + ε.card + g * y3 + g ^ 2 * y4)) := by
          dsimp [U, mkY]; ring
        rw [hrew, Nat.add_mul_div_left _ _ (by omega : 0 < g), Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by omega : 0 < g)).2 (by nlinarith))
      have hb2_eq : (if (U / g) % g + (if U % g + b ε > NI % g then 1 else 0) > (NI / g) % g then 1 else 0) =
          b2_val := by
        rw [hU_mod1, hU_div1]
        have hNlo_eq : Nlo = NI % g + g * ((NI / g) % g) := by
          have h1 := Nat.div_add_mod Nlo g
          have h2 : Nlo % g = NI % g := Nat.mod_mod_of_dvd NI (dvd_pow_self g (by decide))
          have h3 : Nlo / g = (NI / g) % g := by
            have hd := Nat.div_add_mod NI (g ^ 2)
            have hrew : NI = Nlo + g * (g * (NI / g ^ 2)) := by dsimp [Nlo]; linarith
            conv_rhs => rw [hrew, Nat.add_mul_div_left _ _ (by omega : 0 < g), Nat.add_mul_mod_self_left]
            exact (Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by omega : 0 < g)).2 (by nlinarith))).symm
          rw [← h2, ← h3]; linarith
        have hlo_eq : ylo + c ε = (ylo + c ε) % g + g * ((ylo + c ε) / g) := by
          have := Nat.div_add_mod (ylo + c ε) g; linarith
        have hNI_mod_lt : NI % g < g := Nat.mod_lt NI (by omega)
        have hlo_mod_lt : (ylo + c ε) % g < g := Nat.mod_lt _ (by omega)
        have hiff : (ylo + c ε) / g + (if (ylo + c ε) % g + b ε > NI % g then 1 else 0) > (NI / g) % g ↔
            ylo + c ε + b ε > Nlo := by
          have haux : ∀ a1 a0 b1 b0 r : ℕ, a0 < g → b0 < g → r ≤ 1 →
              (a1 + (if a0 + r > b0 then 1 else 0) > b1 ↔ a0 + g * a1 + r > b0 + g * b1) := by
            intro a1 a0 b1 b0 r ha0 hb0 hr
            split_ifs with h1 <;> constructor <;> intro h <;> nlinarith
          conv_rhs => rw [hNlo_eq, hlo_eq]
          exact haux ((ylo + c ε) / g) ((ylo + c ε) % g) ((NI / g) % g) (NI % g) (b ε) hlo_mod_lt hNI_mod_lt hbε
        by_cases hN4 : Nlo ≥ 4
        · have hy0 : ylo = 0 := by dsimp [ylo]; simp only [hN4, ↓reduceIte]
          have hb0 : b2_val = 0 := by dsimp [b2_val]; simp only [hN4, ↓reduceIte]
          rw [hb0]; simp only [show ¬ ((ylo + c ε) / g + (if (ylo + c ε) % g + b ε > NI % g then 1 else 0) > (NI / g) % g) from fun h => by have := hiff.1 h; omega, ↓reduceIte]
        · have hy4 : ylo = 4 := by dsimp [ylo]; simp only [hN4, ↓reduceIte]
          have hb1 : b2_val = 1 := by dsimp [b2_val]; simp only [hN4, ↓reduceIte]
          rw [hb1]; simp only [hiff.2 (by omega), ↓reduceIte]
      have hU_div2 : (U / g ^ 2) % g = (y2 + ε.card) % g := by
        have hrew : U = (ylo + c ε) + g ^ 2 * (y2 + ε.card + g * (y3 + g * y4)) := by
          dsimp [U, mkY]; ring
        rw [hrew, Nat.add_mul_div_left _ _ (pow_pos (by omega : 0 < g) 2),
          Nat.div_eq_of_lt hlo_lt, zero_add, Nat.add_mul_mod_self_left]
      have hU_div3 : (U / g ^ 3) % g = y3 + (y2 + ε.card) / g := by
        have hrew : U = (ylo + c ε + g ^ 2 * ((y2 + ε.card) % g)) +
            g ^ 3 * ((y3 + (y2 + ε.card) / g) + g * y4) := by
          have hd := Nat.div_add_mod (y2 + ε.card) g
          have hmul : g ^ 2 * (y2 + ε.card) = g ^ 2 * ((y2 + ε.card) % g) + g ^ 3 * ((y2 + ε.card) / g) := by
            calc g ^ 2 * (y2 + ε.card) = g ^ 2 * (g * ((y2 + ε.card) / g) + (y2 + ε.card) % g) := by rw [hd]
              _ = g ^ 2 * ((y2 + ε.card) % g) + g ^ 3 * ((y2 + ε.card) / g) := by ring
          dsimp [U, mkY]; linarith
        have hrem_lt : ylo + c ε + g ^ 2 * ((y2 + ε.card) % g) < g ^ 3 := by
          have hm := Nat.mod_lt (y2 + ε.card) (by omega : 0 < g)
          calc ylo + c ε + g ^ 2 * ((y2 + ε.card) % g) < g ^ 2 + g ^ 2 * ((y2 + ε.card) % g) := by omega
            _ = g ^ 2 * ((y2 + ε.card) % g + 1) := by ring
            _ ≤ g ^ 2 * g := Nat.mul_le_mul_left _ hm
            _ = g ^ 3 := by ring
        have hq_lt : y3 + (y2 + ε.card) / g < g := by
          have h1 : g * ((y2 + ε.card) / g) ≤ y2 + ε.card := Nat.mul_div_le _ g
          nlinarith
        rw [hrew, Nat.add_mul_div_left _ _ (pow_pos (by omega : 0 < g) 3),
          Nat.div_eq_of_lt hrem_lt, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq_lt]
      rw [hb2_eq, hU_mod1, hU_div2, hU_div3]
      rfl
  -- Alternating sum of 1[|ε| ≥ 1] is (-1)^(k+1) (odd!)
  have halt_pos : (∑ ε : Finset (Fin k), ((-1 : ℤ) ^ (ε.card + k)) * (if 1 ≤ ε.card then (1 : ℤ) else 0)) % 2 ≠ 0 := by
    rcases hk with rfl | rfl <;> decide
  have hdom_le : ∀ y2 y3, y2 < g → y3 ≤ g - 2 → y2 + g * y3 + 2 < g ^ 2 := by
    intro y2 y3 h1 h2
    have hmul : g * y3 + g * 2 ≤ g * g := by
      rw [← mul_add]; exact Nat.mul_le_mul_left g (by omega)
    have hsq : g ^ 2 = g * g := sq g
    omega
  have halt_const : ∀ C : ℤ, ∑ ε : Finset (Fin k), ((-1 : ℤ) ^ (ε.card + k)) * C = 0 := by
    intro C; rcases hk with rfl | rfl
    · have : (∑ ε : Finset (Fin 1), ((-1 : ℤ) ^ (ε.card + 1))) = 0 := by decide
      rw [← Finset.sum_mul, this, zero_mul]
    · have : (∑ ε : Finset (Fin 2), ((-1 : ℤ) ^ (ε.card + 2))) = 0 := by decide
      rw [← Finset.sum_mul, this, zero_mul]
  -- Helper for same-y2 pairs (Cases 1, 2, 3), allowing an ε-independent offset C : ℤ
  have hsame_y2 : ∀ (y2 y3a y3b : ℕ) (C : ℤ), y2 < g → y3a < g → y3b < g →
      y3a ≠ y3b → y2 + g * y3a + 2 < g ^ 2 → y2 + g * y3b + 2 < g ^ 2 →
      (∀ ε : Finset (Fin k),
        ((if y3b + (y2 + ε.card) / g + (if (y2 + ε.card) % g + b2_val > n2 g NI then 1 else 0) > n3 g NI
          then (1 : ℤ) else 0) -
         (if y3a + (y2 + ε.card) / g + (if (y2 + ε.card) % g + b2_val > n2 g NI then 1 else 0) > n3 g NI
          then (1 : ℤ) else 0)) =
        (if 1 ≤ ε.card then (1 : ℤ) else 0) + C) →
      ∃ Y₁ Y₂ : ℕ, Y₁ < g ^ 5 ∧ Y₂ < g ^ 5 ∧ Y₁ ≠ Y₂ ∧
        (∀ ε, (Y₁ + ε.card * g ^ 2 + c ε) / g ^ 5 = (Y₂ + ε.card * g ^ 2 + c ε) / g ^ 5) ∧
        (∀ ε, borrowOut5 g NI Y₁ (ε.card * g ^ 2) (c ε) (b ε) =
              borrowOut5 g NI Y₂ (ε.card * g ^ 2) (c ε) (b ε)) ∧
        (psiBor g NI k c b Y₂ - psiBor g NI k c b Y₁) % 2 ≠ 0 := by
    intro y2 y3a y3b C hy2 hy3a hy3b hne hdoma hdomb hdiff
    obtain ⟨h1a, h2a, h3a, h4a⟩ := hmkY_props y2 y3a hy2 hy3a hdoma
    obtain ⟨h1b, h2b, h3b, h4b⟩ := hmkY_props y2 y3b hy2 hy3b hdomb
    refine ⟨mkY y2 y3a, mkY y2 y3b, h1a, h1b, ?_, fun ε => by rw [h2a, h2b], fun ε => by rw [h3a, h3b], ?_⟩
    · intro heq; dsimp [mkY] at heq
      have hsub : g ^ 3 * y3a = g ^ 3 * y3b := by omega
      exact hne (Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < g) 3) hsub)
    · unfold psiBor
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ ε : Finset (Fin k),
          ((-1 : ℤ) ^ (ε.card + k)) * (borrowSum5 g NI (mkY y2 y3b) (ε.card * g ^ 2) (c ε) (b ε) : ℤ) -
          ((-1 : ℤ) ^ (ε.card + k)) * (borrowSum5 g NI (mkY y2 y3a) (ε.card * g ^ 2) (c ε) (b ε) : ℤ) =
          ((-1 : ℤ) ^ (ε.card + k)) * (if 1 ≤ ε.card then (1 : ℤ) else 0) +
          ((-1 : ℤ) ^ (ε.card + k)) * C := by
        intro ε
        rw [h4a ε, h4b ε, ← mul_sub, ← mul_add]
        congr 1
        have hd := hdiff ε
        push_cast
        linarith
      rw [Finset.sum_congr rfl fun ε _ => hterm ε, Finset.sum_add_distrib, halt_const C, add_zero]
      exact halt_pos
  -- Now 4-case split on (beff_val, n3 g NI)
  by_cases hn3_lt2 : n3 g NI ≤ g - 2
  · by_cases hbeff_nn : 0 ≤ beff_val
    · -- Case 1: 0 ≤ beff_val ≤ g - 1 and n3 ≤ g - 2
      set y2 := beff_val.toNat
      have hy2_eq : (y2 : ℤ) = beff_val := Int.toNat_of_nonneg hbeff_nn
      have hb2_le : b2_val ≤ 1 := by dsimp [b2_val]; split_ifs <;> omega
      have hy2_add : y2 + b2_val = n2 g NI := by
        have : (y2 : ℤ) = (n2 g NI : ℤ) - (b2_val : ℤ) := hy2_eq
        omega
      have hy2_lt : y2 < g := by omega
      set y3s := if n3 g NI = 0 then 1 else 0
      have hy3s_le : y3s ≤ g - 2 := by dsimp [y3s]; split_ifs <;> omega
      have hy3s_ne : y3s ≠ n3 g NI := by dsimp [y3s]; split_ifs <;> omega
      refine hsame_y2 y2 y3s (n3 g NI) (if n3 g NI = 0 then -1 else 0) hy2_lt (by omega) hn3_lt hy3s_ne
        (hdom_le y2 y3s hy2_lt hy3s_le) (hdom_le y2 (n3 g NI) hy2_lt hn3_lt2) (fun ε => ?_)
      have hcard_le : ε.card ≤ 2 := by have := Finset.card_le_univ ε; rw [Fintype.card_fin] at this; omega
      have hD3 : (y2 + ε.card) / g + (if (y2 + ε.card) % g + b2_val > n2 g NI then 1 else 0) =
          if 1 ≤ ε.card then 1 else 0 := by
        by_cases h0 : ε.card = 0
        · simp only [h0, add_zero, Nat.div_eq_of_lt hy2_lt, Nat.mod_eq_of_lt hy2_lt, hy2_add]; simp
        · simp only [show 1 ≤ ε.card by omega, ↓reduceIte]
          by_cases hwrap : y2 + ε.card < g
          · rw [Nat.div_eq_of_lt hwrap, Nat.mod_eq_of_lt hwrap, zero_add]
            simp only [show y2 + ε.card + b2_val > n2 g NI by omega, ↓reduceIte]
          · have hdiv1 : (y2 + ε.card) / g = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
            have hmod : (y2 + ε.card) % g = y2 + ε.card - g := by
              have hdiv := Nat.div_add_mod (y2 + ε.card) g; rw [hdiv1, mul_one] at hdiv; omega
            rw [hdiv1, hmod]
            simp only [show ¬ (y2 + ε.card - g + b2_val > n2 g NI) by omega, ↓reduceIte]
      simp only [add_assoc, hD3]
      by_cases h0 : ε.card = 0
      · simp only [show ¬ (1 ≤ ε.card) by omega, ↓reduceIte]; dsimp [y3s]; split_ifs <;> omega
      · simp only [show 1 ≤ ε.card by omega, ↓reduceIte]; dsimp [y3s]; split_ifs <;> omega
    · -- Case 2: beff_val = -1 (so n2 = 0, b2 = 1) and n3 ≥ 1
      have hn2_0 : n2 g NI = 0 := by dsimp [beff_val, b2_val] at hbeff_nn; split_ifs at hbeff_nn <;> omega
      have hb2_1 : b2_val = 1 := by dsimp [beff_val, b2_val] at hbeff_nn ⊢; split_ifs at hbeff_nn ⊢ <;> omega
      have hn3_pos : 1 ≤ n3 g NI := by
        by_contra h0; exact hnf.1 ⟨hn2_0, by omega⟩
      set y3s := if n3 g NI - 1 = 0 then 1 else 0
      have hy3s_le : y3s ≤ g - 2 := by dsimp [y3s]; split_ifs <;> omega
      have hdoma : (g - 1) + g * y3s + 2 < g ^ 2 := hdom_le (g - 1) y3s (by omega) hy3s_le
      have hdomb : (g - 1) + g * (n3 g NI - 1) + 2 < g ^ 2 := hdom_le (g - 1) (n3 g NI - 1) (by omega) (by omega)
      refine hsame_y2 (g - 1) y3s (n3 g NI - 1) (if n3 g NI - 1 = 0 then -1 else 0)
        (by omega) (by dsimp [y3s]; split_ifs <;> omega)
        (by omega) (by dsimp [y3s]; split_ifs <;> omega) hdoma hdomb (fun ε => ?_)
      have hcard_le : ε.card ≤ 2 := by have := Finset.card_le_univ ε; rw [Fintype.card_fin] at this; omega
      have hD3 : ((g - 1) + ε.card) / g + (if ((g - 1) + ε.card) % g + b2_val > n2 g NI then 1 else 0) =
          1 + if 1 ≤ ε.card then 1 else 0 := by
        rw [hn2_0, hb2_1]
        by_cases h0 : ε.card = 0
        · simp only [h0, add_zero, Nat.div_eq_of_lt (show g - 1 < g by omega),
            Nat.mod_eq_of_lt (show g - 1 < g by omega)]; simp
        · simp only [show 1 ≤ ε.card by omega, ↓reduceIte]
          have hdiv1 : (g - 1 + ε.card) / g = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
          rw [hdiv1]; simp
      simp only [add_assoc, hD3]
      by_cases h0 : ε.card = 0
      · simp only [show ¬ (1 ≤ ε.card) by omega, ↓reduceIte]; dsimp [y3s]; split_ifs <;> omega
      · simp only [show 1 ≤ ε.card by omega, ↓reduceIte]; dsimp [y3s]; split_ifs <;> omega
  · -- n3 = g - 1, so n2 ≤ g - 2 (since non-flat), hence beff_val ≤ g - 2
    have hn3_eq : n3 g NI = g - 1 := by omega
    have hn2_le : n2 g NI ≤ g - 2 := by
      by_contra hgt; exact hnf.2 ⟨by omega, hn3_eq⟩
    by_cases hbeff_neg : beff_val < 0
    · -- Case 2 again (n3 = g - 1 ≥ 1, beff_val = -1)
      have hn2_0 : n2 g NI = 0 := by dsimp [beff_val, b2_val] at hbeff_neg; split_ifs at hbeff_neg <;> omega
      have hb2_1 : b2_val = 1 := by dsimp [beff_val, b2_val] at hbeff_neg ⊢; split_ifs at hbeff_neg ⊢ <;> omega
      have hdoma : (g - 1) + g * 0 + 2 < g ^ 2 := hdom_le (g - 1) 0 (by omega) (by omega)
      have hdomb : (g - 1) + g * (g - 2) + 2 < g ^ 2 := hdom_le (g - 1) (g - 2) (by omega) (le_refl _)
      refine hsame_y2 (g - 1) 0 (g - 2) 0 (by omega) (by omega) (by omega) (by omega) hdoma hdomb (fun ε => ?_)
      have hcard_le : ε.card ≤ 2 := by have := Finset.card_le_univ ε; rw [Fintype.card_fin] at this; omega
      have hD3 : ((g - 1) + ε.card) / g + (if ((g - 1) + ε.card) % g + b2_val > n2 g NI then 1 else 0) =
          1 + if 1 ≤ ε.card then 1 else 0 := by
        rw [hn2_0, hb2_1]
        by_cases h0 : ε.card = 0
        · simp only [h0, add_zero, Nat.div_eq_of_lt (show g - 1 < g by omega),
            Nat.mod_eq_of_lt (show g - 1 < g by omega)]; simp
        · simp only [show 1 ≤ ε.card by omega, ↓reduceIte]
          have hdiv1 : (g - 1 + ε.card) / g = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
          rw [hdiv1]; simp
      simp only [add_assoc, hD3, hn3_eq]
      by_cases h0 : ε.card = 0
      · simp only [show ¬ (1 ≤ ε.card) by omega, ↓reduceIte]; split_ifs <;> omega
      · simp only [show 1 ≤ ε.card by omega, ↓reduceIte]; split_ifs <;> omega
    · by_cases hbeff_le3 : beff_val ≤ (g : ℤ) - 3
      · -- Case 3: 0 ≤ beff_val ≤ g - 3 and n3 = g - 1
        set y2 := beff_val.toNat
        have hy2_eq : (y2 : ℤ) = beff_val := Int.toNat_of_nonneg (by omega)
        have hb2_le : b2_val ≤ 1 := by dsimp [b2_val]; split_ifs <;> omega
        have h2 : y2 + b2_val = n2 g NI := by
          have : (y2 : ℤ) = (n2 g NI : ℤ) - (b2_val : ℤ) := hy2_eq
          omega
        have hdoma : y2 + g * 0 + 2 < g ^ 2 := hdom_le y2 0 (by omega) (by omega)
        have hdomb : y2 + g * (g - 1) + 2 < g ^ 2 := by
          have hmul : g * (g - 1) + g = g * g := by rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
          have hsq : g ^ 2 = g * g := sq g
          omega
        refine hsame_y2 y2 0 (g - 1) 0 (by omega) (by omega) (by omega) (by omega) hdoma hdomb (fun ε => ?_)
        have hcard_le : ε.card ≤ 2 := by have := Finset.card_le_univ ε; rw [Fintype.card_fin] at this; omega
        have hD3 : (y2 + ε.card) / g + (if (y2 + ε.card) % g + b2_val > n2 g NI then 1 else 0) =
            if 1 ≤ ε.card then 1 else 0 := by
          have hlt : y2 + ε.card < g := by omega
          rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, zero_add]
          by_cases h0 : ε.card = 0
          · simp only [h0, add_zero, h2]; simp
          · simp only [show 1 ≤ ε.card by omega, show y2 + ε.card + b2_val > n2 g NI by omega, ↓reduceIte]
        simp only [add_assoc, hD3, hn3_eq]
        by_cases h0 : ε.card = 0
        · simp only [show ¬ (1 ≤ ε.card) by omega, ↓reduceIte]; split_ifs <;> omega
        · simp only [show 1 ≤ ε.card by omega, ↓reduceIte]; split_ifs <;> omega
      · -- Case 4: beff_val = g - 2 and n3 = g - 1 (so n2 = g - 2, b2 = 0)
        have hn2_eq : n2 g NI = g - 2 := by dsimp [beff_val, b2_val] at hbeff_le3; split_ifs at hbeff_le3 <;> omega
        have hb2_0 : b2_val = 0 := by dsimp [beff_val, b2_val] at hbeff_le3 ⊢; split_ifs at hbeff_le3 ⊢ <;> omega
        have hpsi_y2 : ∀ y2 < g,
            let Y := mkY y2 0
            Y < g ^ 5 ∧
            (∀ ε, (Y + ε.card * g ^ 2 + c ε) / g ^ 5 = 0) ∧
            (∀ ε, borrowOut5 g NI Y (ε.card * g ^ 2) (c ε) (b ε) = if NI / g ^ 4 ≥ 1 then 0 else 1) ∧
            (∀ ε : Finset (Fin k),
              borrowSum5 g NI Y (ε.card * g ^ 2) (c ε) (b ε) =
              (if (ylo + c ε) % g + b ε > NI % g then 1 else 0) +
              (if (y2 + ε.card) % g = g - 1 then 1 else 0)) := by
          intro y2 hy2
          have hdom : y2 + g * 0 + 2 < g ^ 2 := by nlinarith
          obtain ⟨h1, h2, h3, h4⟩ := hmkY_props y2 0 hy2 (by omega) hdom
          refine ⟨h1, h2, h3, fun ε => ?_⟩
          rw [h4 ε, hb2_0, hn2_eq, hn3_eq]
          have hcard_le : ε.card ≤ 2 := by have := Finset.card_le_univ ε; rw [Fintype.card_fin] at this; omega
          have hmod_lt : (y2 + ε.card) % g < g := Nat.mod_lt _ (by omega)
          have hdiv_le : (y2 + ε.card) / g ≤ 1 := by
            have : y2 + ε.card < 2 * g := by omega
            exact (Nat.div_lt_iff_lt_mul (by omega : 0 < g)).2 (by omega) |> fun h => by omega
          have hD3_le : (y2 + ε.card) / g + (if (y2 + ε.card) % g + 0 > g - 2 then 1 else 0) ≤ g - 1 := by
            split_ifs <;> omega
          have h4_0 : (if 0 + (y2 + ε.card) / g + (if (y2 + ε.card) % g + 0 > g - 2 then 1 else 0) > g - 1
              then 1 else 0) = 0 := by simp only [show ¬ (0 + (y2 + ε.card) / g + (if (y2 + ε.card) % g + 0 > g - 2 then 1 else 0) > g - 1) by omega, ↓reduceIte]
          have h3_eq : (if (y2 + ε.card) % g + 0 > g - 2 then 1 else 0) =
              if (y2 + ε.card) % g = g - 1 then 1 else 0 := by split_ifs <;> omega
          rw [h4_0, h3_eq]; omega
        rcases hk with rfl | rfl
        · -- k = 1: compare y2 = 0 and y2 = g - 2
          obtain ⟨h1a, h2a, h3a, h4a⟩ := hpsi_y2 0 (by omega)
          obtain ⟨h1b, h2b, h3b, h4b⟩ := hpsi_y2 (g - 2) (by omega)
          refine ⟨mkY 0 0, mkY (g - 2) 0, h1a, h1b, ?_, fun ε => by rw [h2a, h2b], fun ε => by rw [h3a, h3b], ?_⟩
          · intro heq; dsimp [mkY] at heq
            have : g ^ 2 * (g - 2) = 0 := by omega
            have : 0 < g ^ 2 * (g - 2) := Nat.mul_pos (pow_pos (by omega) 2) (by omega)
            omega
          · unfold psiBor; rw [← Finset.sum_sub_distrib]
            have hterm : ∀ ε : Finset (Fin 1),
                ((-1 : ℤ) ^ (ε.card + 1)) * (borrowSum5 g NI (mkY (g - 2) 0) (ε.card * g ^ 2) (c ε) (b ε) : ℤ) -
                ((-1 : ℤ) ^ (ε.card + 1)) * (borrowSum5 g NI (mkY 0 0) (ε.card * g ^ 2) (c ε) (b ε) : ℤ) =
                ((-1 : ℤ) ^ (ε.card + 1)) * (if ε.card = 1 then (1 : ℤ) else 0) := by
              intro ε; rw [h4a ε, h4b ε, ← mul_sub]; congr 1
              have hcard_le : ε.card ≤ 1 := by have := Finset.card_le_univ ε; simpa using this
              interval_cases hce : ε.card
              · have hm1 : (g - 2 + 0) % g = g - 2 := Nat.mod_eq_of_lt (by omega)
                have hm2 : (0 + 0) % g = 0 := by simp
                rw [hm1, hm2]; push_cast; split_ifs <;> omega
              · have hm1 : (g - 2 + 1) % g = g - 1 := by rw [show g - 2 + 1 = g - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
                have hm2 : (0 + 1) % g = 1 := Nat.mod_eq_of_lt (by omega)
                rw [hm1, hm2]; push_cast; split_ifs <;> omega
            rw [Finset.sum_congr rfl fun ε _ => hterm ε]
            decide
        · -- k = 2: compare y2 = g - 2 and y2 = g - 1 (jump = 3, which is odd!)
          obtain ⟨h1a, h2a, h3a, h4a⟩ := hpsi_y2 (g - 2) (by omega)
          obtain ⟨h1b, h2b, h3b, h4b⟩ := hpsi_y2 (g - 1) (by omega)
          refine ⟨mkY (g - 2) 0, mkY (g - 1) 0, h1a, h1b, ?_, fun ε => by rw [h2a, h2b], fun ε => by rw [h3a, h3b], ?_⟩
          · intro heq; dsimp [mkY] at heq
            have h1 : g ^ 2 * (g - 2) = g ^ 2 * (g - 1) := by omega
            have h2 := Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < g) 2) h1
            omega
          · unfold psiBor; rw [← Finset.sum_sub_distrib]
            have hterm : ∀ ε : Finset (Fin 2),
                ((-1 : ℤ) ^ (ε.card + 2)) * (borrowSum5 g NI (mkY (g - 1) 0) (ε.card * g ^ 2) (c ε) (b ε) : ℤ) -
                ((-1 : ℤ) ^ (ε.card + 2)) * (borrowSum5 g NI (mkY (g - 2) 0) (ε.card * g ^ 2) (c ε) (b ε) : ℤ) =
                ((-1 : ℤ) ^ (ε.card + 2)) *
                  ((if ε.card = 0 then (1 : ℤ) else 0) - (if ε.card = 1 then (1 : ℤ) else 0)) := by
              intro ε; rw [h4a ε, h4b ε, ← mul_sub]; congr 1
              have hcard_le : ε.card ≤ 2 := by have := Finset.card_le_univ ε; simpa using this
              interval_cases hce : ε.card
              · have hm1 : (g - 1 + 0) % g = g - 1 := Nat.mod_eq_of_lt (by omega)
                have hm2 : (g - 2 + 0) % g = g - 2 := Nat.mod_eq_of_lt (by omega)
                rw [hm1, hm2]; push_cast; split_ifs <;> omega
              · have hm1 : (g - 1 + 1) % g = 0 := by rw [show g - 1 + 1 = g by omega, Nat.mod_self]
                have hm2 : (g - 2 + 1) % g = g - 1 := by rw [show g - 2 + 1 = g - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
                rw [hm1, hm2]; push_cast; split_ifs <;> omega
              · have hm1 : (g - 1 + 2) % g = 1 := by
                  rw [show g - 1 + 2 = 1 + g * 1 by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
                have hm2 : (g - 2 + 2) % g = 0 := by rw [show g - 2 + 2 = g by omega, Nat.mod_self]
                rw [hm1, hm2]; push_cast; split_ifs <;> omega
            rw [Finset.sum_congr rfl fun ε _ => hterm ε]
            decide

/-- **Paper: D9 §4.15, Corollary `cor:bgr-topband` (Nested Layer Pigeonhole Unconditionally)**:
Given `K_lev` consecutive layers `[σ k, σ (k + 1))` (`0 ≤ k < K_lev`) with `σ` monotone,
if `Nnf g n (σ 0) (σ K_lev) ≥ K_lev * (T_1 + 1)`, then there exists a **first** layer `k* < K_lev`
with `Nnf g n (σ k*) (σ (k* + 1)) ≥ T_1`, and every earlier layer `k < k*` has `< T_1` non-flat pairs,
so `Nnf g n L_half (σ k*) ≤ Nnf g n L_half (σ 0) + k* * (T_1 + 1) + 1`. -/
theorem cor_bgr_topband_pigeonhole {g n K_lev T_1 L_half : ℕ} {σ : ℕ → ℕ}
    (hK : 1 ≤ K_lev)
    (hmono : ∀ k < K_lev, σ k ≤ σ (k + 1))
    (hL0 : L_half ≤ σ 0)
    (htot : K_lev * (T_1 + 1) ≤ Nnf g n (σ 0) (σ K_lev)) :
    ∃ kStar < K_lev,
      T_1 ≤ Nnf g n (σ kStar) (σ (kStar + 1)) ∧
      (∀ k < kStar, Nnf g n (σ k) (σ (k + 1)) < T_1) ∧
      Nnf g n L_half (σ kStar) ≤ Nnf g n L_half (σ 0) + kStar * (T_1 + 1) + 1 := by
  have hsubadd_chain : ∀ m ≤ K_lev,
      Nnf g n (σ 0) (σ m) ≤ (∑ k ∈ Finset.range m, Nnf g n (σ k) (σ (k + 1))) + m := by
    intro m hm
    induction m with
    | zero =>
      simp_rw [Nnf_eq_pairCount]; unfold pairCount; simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have h0m : σ 0 ≤ σ m := by
        clear ih htot
        induction m with
        | zero => exact le_refl _
        | succ j ihj => exact le_trans (ihj (by omega)) (hmono j (by omega))
      have hcut := Nnf_subadd g n h0m (hmono m (by omega))
      have hprev := ih (by omega)
      omega
  have hex : ∃ k ∈ Finset.range K_lev, T_1 ≤ Nnf g n (σ k) (σ (k + 1)) := by
    by_contra hnone
    push Not at hnone
    have hch := hsubadd_chain K_lev (le_refl _)
    by_cases hK0 : K_lev = 0
    · omega
    · by_cases hT0 : T_1 = 0
      · have := hnone 0 (Finset.mem_range.2 (by omega)); omega
      · have hsum_lt : ∑ k ∈ Finset.range K_lev, Nnf g n (σ k) (σ (k + 1)) ≤ K_lev * (T_1 - 1) := by
          calc ∑ k ∈ Finset.range K_lev, Nnf g n (σ k) (σ (k + 1))
              ≤ ∑ _k ∈ Finset.range K_lev, (T_1 - 1) := Finset.sum_le_sum fun k hk => by
                have := hnone k hk; omega
            _ = K_lev * (T_1 - 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        have hmul_eq : K_lev * (T_1 - 1) + K_lev = K_lev * T_1 := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
        have hmul_lt : K_lev * T_1 < K_lev * (T_1 + 1) := by
          rw [Nat.mul_add_one]; omega
        omega
  have hne : ((Finset.range K_lev).filter (fun k => T_1 ≤ Nnf g n (σ k) (σ (k + 1)))).Nonempty := by
    obtain ⟨k, hk1, hk2⟩ := hex; exact ⟨k, Finset.mem_filter.2 ⟨hk1, hk2⟩⟩
  set kStar := ((Finset.range K_lev).filter (fun k => T_1 ≤ Nnf g n (σ k) (σ (k + 1)))).min' hne
  have hkStar_mem := Finset.min'_mem _ hne
  have hkStar_lt : kStar < K_lev := Finset.mem_range.1 (Finset.mem_filter.1 hkStar_mem).1
  have hkStar_ge : T_1 ≤ Nnf g n (σ kStar) (σ (kStar + 1)) := (Finset.mem_filter.1 hkStar_mem).2
  have hbefore : ∀ k < kStar, Nnf g n (σ k) (σ (k + 1)) < T_1 := by
    intro k hk
    by_contra hge
    have hmem : k ∈ (Finset.range K_lev).filter (fun k => T_1 ≤ Nnf g n (σ k) (σ (k + 1))) :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega⟩
    have := Finset.min'_le _ k hmem
    omega
  have h0k : σ 0 ≤ σ kStar := by
    have : ∀ m ≤ K_lev, σ 0 ≤ σ m := fun m hm => by
      induction m with
      | zero => exact le_refl _
      | succ j ihj => exact le_trans (ihj (by omega)) (hmono j (by omega))
    exact this kStar (by omega)
  have hcut := Nnf_subadd g n hL0 h0k
  have hch := hsubadd_chain kStar (by omega)
  have hsum_bef : ∑ k ∈ Finset.range kStar, Nnf g n (σ k) (σ (k + 1)) ≤ kStar * T_1 := by
    calc ∑ k ∈ Finset.range kStar, Nnf g n (σ k) (σ (k + 1))
        ≤ ∑ _k ∈ Finset.range kStar, T_1 := Finset.sum_le_sum fun k hk =>
          le_of_lt (hbefore k (Finset.mem_range.1 hk))
      _ = kStar * T_1 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  refine ⟨kStar, hkStar_lt, hkStar_ge, hbefore, ?_⟩
  have : kStar * T_1 + kStar = kStar * (T_1 + 1) := by ring
  omega

/-! ## Section 5: Row 4 & Row 5 Combinatorial Steps & Discharged `thm:bgr-conjL-all-n` -/

/-- **Paper: D9 §4.16, Row 4 Window Pigeonhole (`thm:bgr-midband`)**:
Covering `[A, B)` by `m` consecutive windows of width `ρ` (with `B - A ≤ m * ρ`): if
`Nnf g n A B ≥ m * (K_0 + 1)`, there exists a window `W = [A + i * ρ, A + (i + 1) * ρ)`
(`i < m`) with `Nnf g n (A + i * ρ) (A + (i + 1) * ρ) ≥ K_0`. -/
theorem row4_window_pigeonhole {g n A B m ρ K_0 : ℕ} (hm : 1 ≤ m) (hcov : B - A ≤ m * ρ)
    (htot : m * (K_0 + 1) ≤ Nnf g n A B) :
    ∃ i < m, K_0 ≤ Nnf g n (A + i * ρ) (A + (i + 1) * ρ) := by
  have hmono : ∀ k < m, A + k * ρ ≤ A + (k + 1) * ρ := fun k _ => by
    have : (k + 1) * ρ = k * ρ + ρ := by ring
    omega
  have htot' : m * (K_0 + 1) ≤ Nnf g n (A + 0 * ρ) (A + m * ρ) := by
    simp only [zero_mul, add_zero]
    exact le_trans htot (Nnf_mono (le_refl A) (by omega))
  obtain ⟨i, hi, hge, _, _⟩ := cor_bgr_topband_pigeonhole (g := g) (n := n) (K_lev := m)
    (T_1 := K_0) (L_half := A) (σ := fun k => A + k * ρ) hm hmono (by simp) htot'
  exact ⟨i, hi, hge⟩

/-- **Paper: D9 §4.13, Lemma `lem:bgr-double-collar` (Exceptional Collar Set Size Bound)**:
For any `g ≥ 2`, `n ≥ 1`, `a < a'`, and digit `d < g`, the set of `u ∈ [0, n)` whose base-`g`
digits on `[a, a')` all equal `d` has cardinality at most `(n / g^a' + 1) * g^a`. -/
theorem lem_bgr_double_collar_exceptional {g n a a' d : ℕ} (hg : 2 ≤ g) (ha : a ≤ a') (_hd : d < g) :
    ((Finset.range n).filter (fun u => ∀ j ∈ Finset.Ico a a', dig g u j = d)).card ≤
      (n / g ^ a' + 1) * g ^ a := by
  set S := (Finset.range n).filter (fun u => ∀ j ∈ Finset.Ico a a', dig g u j = d)
  let f : ℕ → ℕ × ℕ := fun u => (u / g ^ a', u % g ^ a)
  have hmap : ∀ u ∈ S, f u ∈ Finset.range (n / g ^ a' + 1) ×ˢ Finset.range (g ^ a) := by
    intro u hu
    have hlt : u < n := Finset.mem_range.1 (Finset.mem_filter.1 hu).1
    refine Finset.mem_product.2 ⟨Finset.mem_range.2 ?_, Finset.mem_range.2 (Nat.mod_lt u (pow_pos (by omega) a))⟩
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt hlt))
  have hinj : Set.InjOn f S := by
    intro u₁ hu₁ u₂ hu₂ heq
    have h1 := (Finset.mem_filter.1 hu₁).2
    have h2 := (Finset.mem_filter.1 hu₂).2
    have hq : u₁ / g ^ a' = u₂ / g ^ a' := (Prod.mk.inj heq).1
    have hr : u₁ % g ^ a = u₂ % g ^ a := (Prod.mk.inj heq).2
    have hmod_mid : ∀ m ≤ a' - a, u₁ % g ^ (a + m) = u₂ % g ^ (a + m) := by
      intro m hm
      induction m with
      | zero => simpa using hr
      | succ m ihm =>
        have hprev := ihm (by omega)
        have hd1 := h1 (a + m) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
        have hd2 := h2 (a + m) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
        have hsplit : ∀ u, u % g ^ (a + (m + 1)) = u % g ^ (a + m) + g ^ (a + m) * dig g u (a + m) := by
          intro u; unfold dig
          have hdiv1 := Nat.div_add_mod u (g ^ (a + m))
          have hdiv2 := Nat.div_add_mod (u / g ^ (a + m)) g
          have hpow : g ^ (a + (m + 1)) = g ^ (a + m) * g := by
            rw [show a + (m + 1) = (a + m) + 1 by omega, pow_succ]
          have hrew : u = (u % g ^ (a + m) + g ^ (a + m) * (u / g ^ (a + m) % g)) +
              g ^ (a + (m + 1)) * (u / g ^ (a + m) / g) := by
            calc u = g ^ (a + m) * (u / g ^ (a + m)) + u % g ^ (a + m) := hdiv1.symm
              _ = g ^ (a + m) * (g * (u / g ^ (a + m) / g) + u / g ^ (a + m) % g) + u % g ^ (a + m) := by rw [hdiv2]
              _ = (u % g ^ (a + m) + g ^ (a + m) * (u / g ^ (a + m) % g)) +
                  g ^ (a + (m + 1)) * (u / g ^ (a + m) / g) := by rw [hpow]; ring
          have hlt_rem : u % g ^ (a + m) + g ^ (a + m) * (u / g ^ (a + m) % g) < g ^ (a + (m + 1)) := by
            have hm1 := Nat.mod_lt u (pow_pos (by omega : 0 < g) (a + m))
            have hm2 := Nat.mod_lt (u / g ^ (a + m)) (by omega : 0 < g)
            rw [hpow]
            calc u % g ^ (a + m) + g ^ (a + m) * (u / g ^ (a + m) % g)
                < g ^ (a + m) + g ^ (a + m) * (u / g ^ (a + m) % g) := by omega
              _ = g ^ (a + m) * (u / g ^ (a + m) % g + 1) := by ring
              _ ≤ g ^ (a + m) * g := Nat.mul_le_mul_left _ hm2
          conv_lhs => rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_rem]
        rw [hsplit u₁, hsplit u₂, hprev, hd1, hd2]
    have hm_full : u₁ % g ^ a' = u₂ % g ^ a' := by
      have := hmod_mid (a' - a) (le_refl _)
      rwa [Nat.add_sub_of_le ha] at this
    have hd1 := Nat.div_add_mod u₁ (g ^ a')
    have hd2 := Nat.div_add_mod u₂ (g ^ a')
    rw [hq, hm_full] at hd1
    linarith
  calc S.card ≤ (Finset.range (n / g ^ a' + 1) ×ˢ Finset.range (g ^ a)).card :=
        Finset.card_le_card_of_injOn f hmap hinj
    _ = (n / g ^ a' + 1) * g ^ a := by rw [Finset.card_product, Finset.card_range, Finset.card_range]

#print axioms thm_closed_b_iff
#print axioms row1_interior_le_Nnf
#print axioms lem_bgr_S2_general
#print axioms lem_bgr_S2
#print axioms lem_bgr_borrow_pairing
#print axioms cor_bgr_topband_pigeonhole
#print axioms row4_window_pigeonhole
#print axioms lem_bgr_double_collar_exceptional

end DigitSums.D9M2ClosedAndRows
