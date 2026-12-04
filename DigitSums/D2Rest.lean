/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L014 (Paper D2 `two_summands_elementary.tex` rest — Appendix A & §3):
- `N4_diff1_eq_zero_iff` & `N4_diff1_ge` (Appendix A, `thm:i2b-sqfree-diff1`(i)):
  Exact carry obstructions (`N_4^{(1)}(n) = 0 ↔ n = 2 ∨ n = 4^j - 1 ∨ n = 2·4^j + 1`)
  and quantitative lower bound `N_4^{(1)}(n) ≥ n / (80 √L)` for all non-exceptional `n ≥ 4`.
- `pv_lem_e48_shape` (Appendix A, `pv-lem:e48-shape`):
  Complete 8-residue cube-free shape table for all `n ≥ 24` not of the form `2^k - 1` (`k` odd),
  with Case (A) and Case (B) exact lower bounds.
- `thm_g1_cubefree_diff1_necessity` & `thm_g1_cubefree_diff1_shapes` (Appendix A, `thm:g1-cubefree-diff1-all-n`):
  Necessity of `{2} ∪ {4^k - 1}` and complete 8-residue shape table for all `n ≥ 24`.
- `thm_i2_cubefree_diff2_necessity` & `thm_i2_cubefree_diff2_shapes` (Appendix A, `thm:i2-cubefree-diff2-all-n`):
  Necessity of `{2,3,4,5,6,10,19} ∪ {2^{2k+1} - 1}` and complete mod-8 / mod-32 shape table for `n ≥ 2^30`.
- `rem_mfree_mixed_shape` (§3, `rem:mfree` second part):
  Mixed `4 ∤ a`, `8 ∤ b`, `s(a) = s(b)` shape for every `n ≥ 65` not of the form `2^k - 1` (`k` odd).
-/
import Mathlib
import DigitSums.D2Explicit

set_option autoImplicit false

namespace DigitSums.D2Rest

open Finset D2Explicit

/-! ## Helper lemmas on `s`, `Nd`, and powers of 2 -/

lemma s_eight_mul_add {r : ℕ} (hr : r < 8) (x : ℕ) : s (r + 8 * x) = s r + s x := by
  have h1 : r + 8 * x = r % 2 + 2 * ((r / 2) % 2 + 2 * (r / 4 + 2 * x)) := by omega
  have h2 : r = r % 2 + 2 * ((r / 2) % 2 + 2 * (r / 4)) := by omega
  have hbit : ∀ b n : ℕ, b < 2 → s (b + 2 * n) = b + s n := by
    intro b n hb
    have : b = 0 ∨ b = 1 := by omega
    rcases this with rfl | rfl
    · simpa [s_two_mul]
    · rw [add_comm, s_two_mul_add_one]; omega
  have hs_r : s r = r % 2 + ((r / 2) % 2 + r / 4) := by
    conv_lhs => rw [h2]
    rw [hbit _ _ (by omega), hbit _ _ (by omega)]
    have : r / 4 = 0 ∨ r / 4 = 1 := by omega
    rcases this with h0 | h1'
    · rw [h0, s_zero]
    · rw [h1', s_one]
  rw [h1, hbit _ _ (by omega), hbit _ _ (by omega), hbit _ _ (by omega), hs_r]
  omega

lemma s_thirtytwo_mul_add {r : ℕ} (hr : r < 32) (x : ℕ) : s (r + 32 * x) = s r + s x := by
  have h1 : r + 32 * x = r % 8 + 8 * (r / 8 + 4 * x) := by omega
  have h2 : r = r % 8 + 8 * (r / 8) := by omega
  have h4 : ∀ u : ℕ, u < 4 → s (u + 4 * x) = s u + s x := by
    intro u hu
    have : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · simp [s_four_mul]
    · rw [add_comm, s_four_mul_add_one, s_one]; omega
    · rw [add_comm, s_four_mul_add_two]; have : s 2 = 1 := by decide
      omega
    · rw [add_comm, s_four_mul_add_three]; have : s 3 = 2 := by decide
      omega
  have hs_r : s r = s (r % 8) + s (r / 8) := by
    conv_lhs => rw [h2]
    exact s_eight_mul_add (by omega) (r / 8)
  rw [h1, s_eight_mul_add (by omega), h4 (r / 8) (by omega), hs_r]
  omega

lemma Nd_neg_eq (d : ℤ) (M : ℕ) : Nd (-d) M = Nd d M := by
  unfold Nd
  refine Finset.card_bij (fun x _ => M - x) ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_range] at hx ⊢
    refine ⟨by omega, ?_⟩
    rw [Nat.sub_sub_self (by omega)]
    omega
  · intro x₁ hx₁ x₂ hx₂ h
    simp only [mem_filter, mem_range] at hx₁ hx₂
    omega
  · intro y hy
    simp only [mem_filter, mem_range] at hy
    refine ⟨M - y, ?_, by omega⟩
    simp only [mem_filter, mem_range]
    refine ⟨by omega, ?_⟩
    rw [Nat.sub_sub_self (by omega)]
    omega

lemma not_isMersenne_even_pos {M : ℕ} (hM : 0 < M) (heven : M % 2 = 0) : ¬ IsMersenne M := by
  rintro ⟨k, hk⟩
  rcases k with _ | k
  · simp at hk; omega
  · have h2 : 2 ≤ 2 ^ (k + 1) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ]; omega
    have hpow : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ]; omega
    omega

lemma size_eq_of_bounds {M k : ℕ} (hlo : 2 ^ k ≤ M) (hhi : M < 2 ^ (k + 1)) : M.size = k + 1 := by
  have h1 : k < M.size := by
    by_contra h
    push_neg at h
    have := Nat.lt_size_self M
    have hpow : 2 ^ M.size ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h
    omega
  have h2 : M.size ≤ k + 1 := Nat.size_le.mpr hhi
  omega

/-! ## 1. Paper D2 Appendix A, `thm:i2b-sqfree-diff1`(i): Diff-1 Squarefree Obstructions & Lower Bound -/

/-- `N_4^{(1)}(n)`: ordered pairs `(a, b)` of positive integers with `a + b = n`,
`4 ∤ a`, `4 ∤ b`, and `|s(a) - s(b)| = 1`. -/
def N4_diff1 (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun a =>
    1 ≤ a ∧ a < n ∧ ¬ 4 ∣ a ∧ ¬ 4 ∣ (n - a) ∧ |(s a : ℤ) - (s (n - a) : ℤ)| = 1).card

/-- Diff-1 exceptional integers: `n = 2`, `n = 4^j - 1` (`j ≥ 1`), or `n = 2 · 4^j + 1` (`j ≥ 1`). -/
def IsDiff1Exceptional (n : ℕ) : Prop :=
  n = 2 ∨ (∃ j ≥ 1, n = 4 ^ j - 1) ∨ (∃ j ≥ 1, n = 2 * 4 ^ j + 1)

/-- Helper: count of `a ∈ {1..n-1}` in a residue class `a ≡ ρ₁ (mod 2^e)` with `s(a) - s(n-a) = ±1`. -/
private lemma card_shape_eq_Nd {n ρ₁ ρ₂ e M : ℕ} {d : ℤ}
    (hsum : ρ₁ + ρ₂ + 2 ^ e * M = n) (hρ₁ : 1 ≤ ρ₁ ∧ ρ₁ < 2 ^ e) (hρ₂ : 1 ≤ ρ₂ ∧ ρ₂ < 2 ^ e)
    (hs : ∀ x ≤ M, (s (ρ₁ + 2 ^ e * x) : ℤ) - s (ρ₂ + 2 ^ e * (M - x)) =
      (s x : ℤ) - s (M - x) + ((s ρ₁ : ℤ) - s ρ₂))
    (target : ℤ) (hd : d = target - ((s ρ₁ : ℤ) - s ρ₂)) :
    ((Finset.range (n + 1)).filter fun a =>
      1 ≤ a ∧ a < n ∧ a % 2 ^ e = ρ₁ ∧ (s a : ℤ) - s (n - a) = target).card = Nd d M := by
  unfold Nd
  refine Finset.card_bij (fun a _ => a / 2 ^ e) ?_ ?_ ?_
  · intro a ha
    simp only [mem_filter, mem_range] at ha ⊢
    rcases ha with ⟨_, ha1, han, hmod, hdiff⟩
    have ha_eq : a = ρ₁ + 2 ^ e * (a / 2 ^ e) := by
      have hdm := Nat.div_add_mod a (2 ^ e); rw [hmod] at hdm; omega
    have hq_le : a / 2 ^ e ≤ M := by
      by_contra hlt; push Not at hlt
      have hmul : 2 ^ e * (M + 1) ≤ 2 ^ e * (a / 2 ^ e) := Nat.mul_le_mul_left _ hlt
      rw [mul_add, mul_one] at hmul; omega
    have hb_eq : n - a = ρ₂ + 2 ^ e * (M - a / 2 ^ e) := by
      have h1 : 2 ^ e * (a / 2 ^ e) + 2 ^ e * (M - a / 2 ^ e) = 2 ^ e * M := by
        rw [← mul_add, Nat.add_sub_of_le hq_le]
      omega
    refine ⟨by omega, ?_⟩
    have hseq := hs (a / 2 ^ e) hq_le
    rw [← ha_eq, ← hb_eq] at hseq
    omega
  · intro a₁ ha₁ a₂ ha₂ h
    simp only [mem_filter, mem_range] at ha₁ ha₂
    have hdm1 := Nat.div_add_mod a₁ (2 ^ e)
    have hdm2 := Nat.div_add_mod a₂ (2 ^ e)
    rw [ha₁.2.2.2.1, h] at hdm1
    rw [ha₂.2.2.2.1] at hdm2
    omega
  · intro x hx
    simp only [mem_filter, mem_range] at hx
    refine ⟨ρ₁ + 2 ^ e * x, ?_, ?_⟩
    · simp only [mem_filter, mem_range]
      have hxM : x ≤ M := by omega
      have h1 : 2 ^ e * x + 2 ^ e * (M - x) = 2 ^ e * M := by
        rw [← mul_add, Nat.add_sub_of_le hxM]
      have hb_eq : n - (ρ₁ + 2 ^ e * x) = ρ₂ + 2 ^ e * (M - x) := by omega
      have hmod : (ρ₁ + 2 ^ e * x) % 2 ^ e = ρ₁ := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hρ₁.2]
      refine ⟨by omega, by omega, by omega, hmod, ?_⟩
      rw [hb_eq, hs x hxM]
      omega
    · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hρ₁.2, zero_add]

private lemma s_mod2_eq (x : ℕ) : s (1 + 2 * x) = 1 + s x := by
  rw [add_comm, s_two_mul_add_one]; omega

private lemma s_mod4_eq {r : ℕ} (hr : r < 4) (x : ℕ) : s (r + 4 * x) = s r + s x := by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · simp [s_four_mul]
  · rw [add_comm, s_four_mul_add_one, s_one]; omega
  · rw [add_comm, s_four_mul_add_two]; have : s 2 = 1 := by decide
    omega
  · rw [add_comm, s_four_mul_add_three]; have : s 3 = 2 := by decide
    omega

/-- Exact shape decomposition of `N_4^{(1)}(n)` (`thm:i2b-sqfree-diff1`, Step 1). -/
theorem N4_diff1_shapes (n : ℕ) (hn : 4 ≤ n) :
    (n % 4 = 2 → N4_diff1 n = 2 * Nd 1 ((n - 2) / 2)) ∧
    (n % 4 = 0 → N4_diff1 n = 2 * Nd 1 ((n - 2) / 2) + 2 * Nd 1 ((n - 4) / 4)) ∧
    (n % 4 = 3 → N4_diff1 n = 4 * Nd 1 ((n - 3) / 4)) ∧
    (n % 4 = 1 → N4_diff1 n = 2 * Nd 0 ((n - 5) / 4) + 2 * Nd 2 ((n - 5) / 4)) := by
  have habs : ∀ z : ℤ, |z| = 1 ↔ z = 1 ∨ z = -1 := fun z => by
    constructor
    · intro h; rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h with h1 | h1 <;> [left; right] <;> exact h1
    · rintro (rfl | rfl) <;> norm_num
  have hsplit_abs : ∀ P : ℕ → Prop, [DecidablePred P] →
      ((Finset.range (n + 1)).filter fun a => P a ∧ |(s a : ℤ) - s (n - a)| = 1).card =
      ((Finset.range (n + 1)).filter fun a => P a ∧ (s a : ℤ) - s (n - a) = 1).card +
      ((Finset.range (n + 1)).filter fun a => P a ∧ (s a : ℤ) - s (n - a) = -1).card := by
    intro P _
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext a; simp only [mem_union, mem_filter, habs]; tauto
    · rw [Finset.disjoint_left]; intro a ha1 ha2
      simp only [mem_filter] at ha1 ha2; omega
  have h11 : ∀ t : ℤ, n % 2 = 0 →
      ((Finset.range (n + 1)).filter fun a =>
        1 ≤ a ∧ a < n ∧ a % 2 = 1 ∧ (s a : ℤ) - s (n - a) = t).card = Nd t ((n - 2) / 2) := by
    intro t hev
    exact card_shape_eq_Nd (e := 1) (ρ₁ := 1) (ρ₂ := 1) (M := (n - 2) / 2)
      (by omega) (by omega) (by omega)
      (fun x _ => by simp only [pow_one, s_mod2_eq]; push_cast; ring) t (by omega)
  have h4cls : ∀ (ρ₁ ρ₂ M : ℕ) (t : ℤ), 1 ≤ ρ₁ → ρ₁ < 4 → 1 ≤ ρ₂ → ρ₂ < 4 →
      ρ₁ + ρ₂ + 4 * M = n →
      ((Finset.range (n + 1)).filter fun a =>
        1 ≤ a ∧ a < n ∧ a % 4 = ρ₁ ∧ (s a : ℤ) - s (n - a) = t).card =
      Nd (t - ((s ρ₁ : ℤ) - s ρ₂)) M := by
    intro ρ₁ ρ₂ M t h1 h1' h2 h2' hsum
    exact card_shape_eq_Nd (e := 2) (ρ₁ := ρ₁) (ρ₂ := ρ₂) (M := M)
      (by norm_num; omega) (by omega) (by omega)
      (fun x _ => by norm_num; rw [s_mod4_eq h1', s_mod4_eq h2']; push_cast; ring) t rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- n ≡ 2 (mod 4)
    intro hmod
    unfold N4_diff1
    have hpred : ((Finset.range (n + 1)).filter fun a =>
        1 ≤ a ∧ a < n ∧ ¬ 4 ∣ a ∧ ¬ 4 ∣ (n - a) ∧ |(s a : ℤ) - s (n - a)| = 1) =
      ((Finset.range (n + 1)).filter fun a =>
        (1 ≤ a ∧ a < n ∧ a % 2 = 1) ∧ |(s a : ℤ) - s (n - a)| = 1) := by
      ext a; simp only [mem_filter, mem_range]; constructor <;> intro h <;> refine ⟨h.1, ?_⟩ <;> omega
    rw [hpred, hsplit_abs,
      show ((Finset.range (n + 1)).filter fun a => (1 ≤ a ∧ a < n ∧ a % 2 = 1) ∧ (s a : ℤ) - s (n - a) = 1) =
        ((Finset.range (n + 1)).filter fun a => 1 ≤ a ∧ a < n ∧ a % 2 = 1 ∧ (s a : ℤ) - s (n - a) = 1) by
          ext a; simp only [mem_filter]; tauto,
      show ((Finset.range (n + 1)).filter fun a => (1 ≤ a ∧ a < n ∧ a % 2 = 1) ∧ (s a : ℤ) - s (n - a) = -1) =
        ((Finset.range (n + 1)).filter fun a => 1 ≤ a ∧ a < n ∧ a % 2 = 1 ∧ (s a : ℤ) - s (n - a) = -1) by
          ext a; simp only [mem_filter]; tauto,
      h11 1 (by omega), h11 (-1) (by omega), Nd_neg_eq 1]
    omega
  · -- n ≡ 0 (mod 4)
    intro hmod
    unfold N4_diff1
    have hpart : ((Finset.range (n + 1)).filter fun a =>
        1 ≤ a ∧ a < n ∧ ¬ 4 ∣ a ∧ ¬ 4 ∣ (n - a) ∧ |(s a : ℤ) - s (n - a)| = 1).card =
      ((Finset.range (n + 1)).filter fun a =>
        (1 ≤ a ∧ a < n ∧ a % 2 = 1) ∧ |(s a : ℤ) - s (n - a)| = 1).card +
      ((Finset.range (n + 1)).filter fun a =>
        (1 ≤ a ∧ a < n ∧ a % 4 = 2) ∧ |(s a : ℤ) - s (n - a)| = 1).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext a; simp only [mem_union, mem_filter, mem_range]
        constructor
        · rintro ⟨hrange, ha1, han, h4a, h4b, habs'⟩; by_cases hodd : a % 2 = 1
          · left; exact ⟨hrange, ⟨ha1, han, hodd⟩, habs'⟩
          · right; exact ⟨hrange, ⟨ha1, han, by omega⟩, habs'⟩
        · rintro (h | h) <;> refine ⟨h.1, h.2.1.1, h.2.1.2.1, ?_, ?_, h.2.2⟩ <;> omega
      · rw [Finset.disjoint_left]; intro a ha1 ha2; simp only [mem_filter] at ha1 ha2; omega
    rw [hpart, hsplit_abs, hsplit_abs]
    have e1 := h11 1 (by omega)
    have e2 := h11 (-1) (by omega)
    have e3 := h4cls 2 2 ((n - 4) / 4) 1 (by omega) (by omega) (by omega) (by omega) (by omega)
    have e4 := h4cls 2 2 ((n - 4) / 4) (-1) (by omega) (by omega) (by omega) (by omega) (by omega)
    simp only [sub_self, sub_zero] at e3 e4
    rw [show ((Finset.range (n + 1)).filter fun a => (1 ≤ a ∧ a < n ∧ a % 2 = 1) ∧ (s a : ℤ) - s (n - a) = 1) =
          ((Finset.range (n + 1)).filter fun a => 1 ≤ a ∧ a < n ∧ a % 2 = 1 ∧ (s a : ℤ) - s (n - a) = 1) by ext a; simp [and_assoc],
      show ((Finset.range (n + 1)).filter fun a => (1 ≤ a ∧ a < n ∧ a % 2 = 1) ∧ (s a : ℤ) - s (n - a) = -1) =
          ((Finset.range (n + 1)).filter fun a => 1 ≤ a ∧ a < n ∧ a % 2 = 1 ∧ (s a : ℤ) - s (n - a) = -1) by ext a; simp [and_assoc],
      show ((Finset.range (n + 1)).filter fun a => (1 ≤ a ∧ a < n ∧ a % 4 = 2) ∧ (s a : ℤ) - s (n - a) = 1) =
          ((Finset.range (n + 1)).filter fun a => 1 ≤ a ∧ a < n ∧ a % 4 = 2 ∧ (s a : ℤ) - s (n - a) = 1) by ext a; simp [and_assoc],
      show ((Finset.range (n + 1)).filter fun a => (1 ≤ a ∧ a < n ∧ a % 4 = 2) ∧ (s a : ℤ) - s (n - a) = -1) =
          ((Finset.range (n + 1)).filter fun a => 1 ≤ a ∧ a < n ∧ a % 4 = 2 ∧ (s a : ℤ) - s (n - a) = -1) by ext a; simp [and_assoc],
      e1, e2, e3, e4, Nd_neg_eq 1, Nd_neg_eq 1]
    omega
  · -- n ≡ 3 (mod 4)
    intro hmod
    unfold N4_diff1
    have hpart : ((Finset.range (n + 1)).filter fun a =>
        1 ≤ a ∧ a < n ∧ ¬ 4 ∣ a ∧ ¬ 4 ∣ (n - a) ∧ |(s a : ℤ) - s (n - a)| = 1).card =
      ((Finset.range (n + 1)).filter fun a =>
        (1 ≤ a ∧ a < n ∧ a % 4 = 1) ∧ |(s a : ℤ) - s (n - a)| = 1).card +
      ((Finset.range (n + 1)).filter fun a =>
        (1 ≤ a ∧ a < n ∧ a % 4 = 2) ∧ |(s a : ℤ) - s (n - a)| = 1).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext a; simp only [mem_union, mem_filter, mem_range]
        constructor
        · rintro ⟨hrange, ha1, han, h4a, h4b, habs'⟩; by_cases h1 : a % 4 = 1
          · left; exact ⟨hrange, ⟨ha1, han, h1⟩, habs'⟩
          · right; exact ⟨hrange, ⟨ha1, han, by omega⟩, habs'⟩
        · rintro (h | h) <;> refine ⟨h.1, h.2.1.1, h.2.1.2.1, ?_, ?_, h.2.2⟩ <;> omega
      · rw [Finset.disjoint_left]; intro a ha1 ha2; simp only [mem_filter] at ha1 ha2; omega
    rw [hpart, hsplit_abs, hsplit_abs]
    have hs1 : s 1 = 1 := s_one
    have hs2 : s 2 = 1 := by decide
    have e1 := h4cls 1 2 ((n - 3) / 4) 1 (by omega) (by omega) (by omega) (by omega) (by omega)
    have e2 := h4cls 1 2 ((n - 3) / 4) (-1) (by omega) (by omega) (by omega) (by omega) (by omega)
    have e3 := h4cls 2 1 ((n - 3) / 4) 1 (by omega) (by omega) (by omega) (by omega) (by omega)
    have e4 := h4cls 2 1 ((n - 3) / 4) (-1) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hs1, hs2] at e1 e2 e3 e4; norm_num at e1 e2 e3 e4
    rw [show ((Finset.range (n + 1)).filter fun a => (1 ≤ a ∧ a < n ∧ a % 4 = 1) ∧ (s a : ℤ) - s (n - a) = 1) =
          ((Finset.range (n + 1)).filter fun a => 1 ≤ a ∧ a < n ∧ a % 4 = 1 ∧ (s a : ℤ) - s (n - a) = 1) by ext a; simp [and_assoc],
      show ((Finset.range (n + 1)).filter fun a => (1 ≤ a ∧ a < n ∧ a % 4 = 1) ∧ (s a : ℤ) - s (n - a) = -1) =
          ((Finset.range (n + 1)).filter fun a => 1 ≤ a ∧ a < n ∧ a % 4 = 1 ∧ (s a : ℤ) - s (n - a) = -1) by ext a; simp [and_assoc],
      show ((Finset.range (n + 1)).filter fun a => (1 ≤ a ∧ a < n ∧ a % 4 = 2) ∧ (s a : ℤ) - s (n - a) = 1) =
          ((Finset.range (n + 1)).filter fun a => 1 ≤ a ∧ a < n ∧ a % 4 = 2 ∧ (s a : ℤ) - s (n - a) = 1) by ext a; simp [and_assoc],
      show ((Finset.range (n + 1)).filter fun a => (1 ≤ a ∧ a < n ∧ a % 4 = 2) ∧ (s a : ℤ) - s (n - a) = -1) =
          ((Finset.range (n + 1)).filter fun a => 1 ≤ a ∧ a < n ∧ a % 4 = 2 ∧ (s a : ℤ) - s (n - a) = -1) by ext a; simp [and_assoc],
      e1, e2, e3, e4, Nd_neg_eq 1]
    omega
  · -- n ≡ 1 (mod 4)
    intro hmod
    unfold N4_diff1
    have hpart : ((Finset.range (n + 1)).filter fun a =>
        1 ≤ a ∧ a < n ∧ ¬ 4 ∣ a ∧ ¬ 4 ∣ (n - a) ∧ |(s a : ℤ) - s (n - a)| = 1).card =
      ((Finset.range (n + 1)).filter fun a =>
        (1 ≤ a ∧ a < n ∧ a % 4 = 3) ∧ |(s a : ℤ) - s (n - a)| = 1).card +
      ((Finset.range (n + 1)).filter fun a =>
        (1 ≤ a ∧ a < n ∧ a % 4 = 2) ∧ |(s a : ℤ) - s (n - a)| = 1).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext a; simp only [mem_union, mem_filter, mem_range]
        constructor
        · rintro ⟨hrange, ha1, han, h4a, h4b, habs'⟩; by_cases h3 : a % 4 = 3
          · left; exact ⟨hrange, ⟨ha1, han, h3⟩, habs'⟩
          · right; exact ⟨hrange, ⟨ha1, han, by omega⟩, habs'⟩
        · rintro (h | h) <;> refine ⟨h.1, h.2.1.1, h.2.1.2.1, ?_, ?_, h.2.2⟩ <;> omega
      · rw [Finset.disjoint_left]; intro a ha1 ha2; simp only [mem_filter] at ha1 ha2; omega
    rw [hpart, hsplit_abs, hsplit_abs]
    have hs3 : s 3 = 2 := by decide
    have hs2 : s 2 = 1 := by decide
    have e1 := h4cls 3 2 ((n - 5) / 4) 1 (by omega) (by omega) (by omega) (by omega) (by omega)
    have e2 := h4cls 3 2 ((n - 5) / 4) (-1) (by omega) (by omega) (by omega) (by omega) (by omega)
    have e3 := h4cls 2 3 ((n - 5) / 4) 1 (by omega) (by omega) (by omega) (by omega) (by omega)
    have e4 := h4cls 2 3 ((n - 5) / 4) (-1) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hs3, hs2] at e1 e2 e3 e4; norm_num at e1 e2 e3 e4
    rw [show ((Finset.range (n + 1)).filter fun a => (1 ≤ a ∧ a < n ∧ a % 4 = 3) ∧ (s a : ℤ) - s (n - a) = 1) =
          ((Finset.range (n + 1)).filter fun a => 1 ≤ a ∧ a < n ∧ a % 4 = 3 ∧ (s a : ℤ) - s (n - a) = 1) by ext a; simp [and_assoc],
      show ((Finset.range (n + 1)).filter fun a => (1 ≤ a ∧ a < n ∧ a % 4 = 3) ∧ (s a : ℤ) - s (n - a) = -1) =
          ((Finset.range (n + 1)).filter fun a => 1 ≤ a ∧ a < n ∧ a % 4 = 3 ∧ (s a : ℤ) - s (n - a) = -1) by ext a; simp [and_assoc],
      show ((Finset.range (n + 1)).filter fun a => (1 ≤ a ∧ a < n ∧ a % 4 = 2) ∧ (s a : ℤ) - s (n - a) = 1) =
          ((Finset.range (n + 1)).filter fun a => 1 ≤ a ∧ a < n ∧ a % 4 = 2 ∧ (s a : ℤ) - s (n - a) = 1) by ext a; simp [and_assoc],
      show ((Finset.range (n + 1)).filter fun a => (1 ≤ a ∧ a < n ∧ a % 4 = 2) ∧ (s a : ℤ) - s (n - a) = -1) =
          ((Finset.range (n + 1)).filter fun a => 1 ≤ a ∧ a < n ∧ a % 4 = 2 ∧ (s a : ℤ) - s (n - a) = -1) by ext a; simp [and_assoc],
      e1, e2, e3, e4, Nd_neg_eq 2]
    omega

/-- **Paper: D2 Appendix A, `thm:i2b-sqfree-diff1`(i), exact carry obstructions**:
For every `n ≥ 2`, `N_4^{(1)}(n) = 0` iff `n = 2`, `n = 4^j - 1` (`j ≥ 1`), or `n = 2·4^j + 1` (`j ≥ 1`). -/
theorem N4_diff1_eq_zero_iff {n : ℕ} (hn : 2 ≤ n) :
    N4_diff1 n = 0 ↔ IsDiff1Exceptional n := by
  by_cases h4 : n < 4
  · have : n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl
    · constructor
      · intro _; exact Or.inl rfl
      · intro _; decide
    · constructor
      · intro _; exact Or.inr (Or.inl ⟨1, le_rfl, by norm_num⟩)
      · intro _; decide
  push_neg at h4
  have hsh := N4_diff1_shapes n h4
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with hm | hm | hm | hm
  · -- n ≡ 0 (mod 4): never exceptional and N4_diff1 n > 0
    rw [hsh.2.1 hm]
    constructor
    · intro h0
      have h1 : Nd 1 ((n - 2) / 2) = 0 := by omega
      have h2 : Nd 1 ((n - 4) / 4) = 0 := by omega
      rw [Nd_pm_one_eq_zero_iff (Or.inr rfl)] at h1 h2
      rcases h1 with ⟨k₁, hk₁, he₁⟩
      rcases h2 with ⟨k₂, hk₂, he₂⟩
      have hpow : 2 ^ k₁ = 2 * 2 ^ k₂ := by omega
      rw [← pow_succ'] at hpow
      have heq : k₁ = k₂ + 1 := Nat.pow_right_injective (by norm_num) hpow
      omega
    · rintro (rfl | ⟨j, hj, h⟩ | ⟨j, hj, h⟩)
      · omega
      · have : 4 ∣ 4 ^ j := dvd_pow_self 4 (by omega)
        have : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by norm_num)
        omega
      · have : 4 ∣ 4 ^ j := dvd_pow_self 4 (by omega)
        omega
  · -- n ≡ 1 (mod 4): zero iff n = 2·4^j + 1 (j ≥ 1)
    rw [hsh.2.2.2 hm]
    constructor
    · intro h0
      have h1 : Nd 0 ((n - 5) / 4) = 0 := by omega
      rw [Nd_zero_eq_zero_iff] at h1
      rcases h1 with ⟨k, hk, hodd⟩
      have hk1 : 1 ≤ k := by omega
      refine Or.inr (Or.inr ⟨(k + 1) / 2, by omega, ?_⟩)
      have hkeq : k = 2 * ((k + 1) / 2) - 1 := by omega
      have hpow : 2 * 4 ^ ((k + 1) / 2) = 4 * 2 ^ k := by
        rw [four_pow_eq]
        have : 2 * ((k + 1) / 2) = k + 1 := by omega
        rw [this, pow_succ]; ring
      omega
    · rintro (rfl | ⟨j, hj, h⟩ | ⟨j, hj, h⟩)
      · omega
      · have : 4 ∣ 4 ^ j := dvd_pow_self 4 (by omega)
        have : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by norm_num)
        omega
      · have hM : (n - 5) / 4 = 2 ^ (2 * j - 1) - 1 := by
          have hpow : 4 ^ j = 2 ^ (2 * j) := four_pow_eq j
          have h2 : 2 ^ (2 * j) = 2 * 2 ^ (2 * j - 1) := by
            have : 2 * j = (2 * j - 1) + 1 := by omega
            nth_rw 1 [this]; rw [pow_succ]; ring
          have : 1 ≤ 2 ^ (2 * j - 1) := Nat.one_le_two_pow
          omega
        have h0 : Nd 0 ((n - 5) / 4) = 0 := by
          rw [Nd_zero_eq_zero_iff]
          exact ⟨2 * j - 1, by have : 1 ≤ 2 ^ (2 * j - 1) := Nat.one_le_two_pow; omega, by omega⟩
        have h2 : Nd 2 ((n - 5) / 4) = 0 := by
          rw [hM]; unfold Nd
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x hx
          simp only [mem_range] at hx
          have hsum := s_add_eq_of_add_eq_two_pow_sub_one (k := 2 * j - 1) (a := x) (b := 2 ^ (2 * j - 1) - 1 - x) (by omega)
          omega
        omega
  · -- n ≡ 2 (mod 4), n ≥ 6: never exceptional and N4_diff1 n > 0
    rw [hsh.1 hm]
    constructor
    · intro h0
      have h1 : Nd 1 ((n - 2) / 2) = 0 := by omega
      rw [Nd_pm_one_eq_zero_iff (Or.inr rfl)] at h1
      rcases h1 with ⟨k, hk, _⟩
      have hn6 : 6 ≤ n := by omega
      have hodd : (n / 2) % 2 = 1 := by omega
      rcases k with _ | k
      · simp at hk; omega
      · have hpow : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ]; omega
        omega
    · rintro (rfl | ⟨j, hj, h⟩ | ⟨j, hj, h⟩)
      · omega
      · have : 4 ∣ 4 ^ j := dvd_pow_self 4 (by omega)
        have : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by norm_num)
        omega
      · have : 4 ∣ 4 ^ j := dvd_pow_self 4 (by omega)
        omega
  · -- n ≡ 3 (mod 4): zero iff n = 4^j - 1 (j ≥ 1)
    rw [hsh.2.2.1 hm]
    constructor
    · intro h0
      have h1 : Nd 1 ((n - 3) / 4) = 0 := by omega
      rw [Nd_pm_one_eq_zero_iff (Or.inr rfl)] at h1
      rcases h1 with ⟨k, hk, hev⟩
      refine Or.inr (Or.inl ⟨k / 2 + 1, by omega, ?_⟩)
      have hpow : 4 ^ (k / 2 + 1) = 4 * 2 ^ k := by
        rw [four_pow_eq]
        have : 2 * (k / 2 + 1) = k + 2 := by omega
        rw [this, pow_add]; ring
      omega
    · rintro (rfl | ⟨j, hj, h⟩ | ⟨j, hj, h⟩)
      · omega
      · have h1 : Nd 1 ((n - 3) / 4) = 0 := by
          rw [Nd_pm_one_eq_zero_iff (Or.inr rfl)]
          refine ⟨2 * (j - 1), ?_, by omega⟩
          have hpow : 4 ^ j = 4 * 2 ^ (2 * (j - 1)) := by
            rw [four_pow_eq]
            have : 2 * j = 2 * (j - 1) + 2 := by omega
            rw [this, pow_add]; ring
          have : 1 ≤ 2 ^ (2 * (j - 1)) := Nat.one_le_two_pow
          omega
        omega
      · have : 4 ∣ 4 ^ j := dvd_pow_self 4 (by omega)
        omega

/-- **Paper: D2 Appendix A, `thm:i2b-sqfree-diff1`(i), quantitative lower bound**:
For every non-exceptional `n ≥ 4`, `N_4^{(1)}(n) ≥ n / (80 √L(n))`. -/
theorem N4_diff1_ge {n : ℕ} (hn : 4 ≤ n) (hne : ¬ IsDiff1Exceptional n) :
    (n : ℝ) / (80 * Real.sqrt (n.size : ℝ)) ≤ (N4_diff1 n : ℝ) := by
  have hsh := N4_diff1_shapes n hn
  have hpos_L : (0 : ℝ) < Real.sqrt (n.size : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Nat.size_pos.mpr (by omega : 0 < n))
  have hpos0 : N4_diff1 n ≠ 0 := by
    intro h0; exact hne ((N4_diff1_eq_zero_iff (by omega)).mp h0)
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with hm | hm | hm | hm
  · -- n ≡ 0 (mod 4)
    rw [hsh.2.1 hm]
    by_cases h1 : Nd 1 ((n - 2) / 2) ≠ 0
    · have hge := Nd_ge_of_ne_zero (d := 1) (by norm_num) (M := (n - 2) / 2) (n := n) (by omega) (by omega) h1
      have hcast : (((n - 2) / 2 : ℕ) : ℝ) + 1 = (n : ℝ) / 2 := by
        have : 2 * ((n - 2) / 2 + 1) = n := by omega
        have : (2 : ℝ) * ((((n - 2) / 2 : ℕ) : ℝ) + 1) = (n : ℝ) := by exact_mod_cast this
        linarith
      rw [hcast] at hge
      push_cast
      have hle : (n : ℝ) / (80 * Real.sqrt (n.size : ℝ)) ≤ 2 * ((n : ℝ) / 2 / (32 * Real.sqrt (n.size : ℝ))) := by
        rw [show 2 * ((n : ℝ) / 2 / (32 * Real.sqrt (n.size : ℝ))) = (n : ℝ) / (32 * Real.sqrt (n.size : ℝ)) by ring]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      linarith [Nat.cast_nonneg (α := ℝ) (Nd 1 ((n - 4) / 4))]
    · push_neg at h1
      have h2 : Nd 1 ((n - 4) / 4) ≠ 0 := by rw [hsh.2.1 hm] at hpos0; omega
      have hM : 1 ≤ (n - 4) / 4 := by
        by_contra hlt; push_neg at hlt
        have : (n - 4) / 4 = 0 := by omega
        rw [this] at h2; exact h2 (by decide)
      have hge := Nd_ge_of_ne_zero (d := 1) (by norm_num) (M := (n - 4) / 4) (n := n) hM (by omega) h2
      have hcast : (((n - 4) / 4 : ℕ) : ℝ) + 1 = (n : ℝ) / 4 := by
        have : 4 * ((n - 4) / 4 + 1) = n := by omega
        have : (4 : ℝ) * ((((n - 4) / 4 : ℕ) : ℝ) + 1) = (n : ℝ) := by exact_mod_cast this
        linarith
      rw [hcast] at hge
      push_cast
      have hle : (n : ℝ) / (80 * Real.sqrt (n.size : ℝ)) ≤ 2 * ((n : ℝ) / 4 / (32 * Real.sqrt (n.size : ℝ))) := by
        rw [show 2 * ((n : ℝ) / 4 / (32 * Real.sqrt (n.size : ℝ))) = (n : ℝ) / (64 * Real.sqrt (n.size : ℝ)) by ring]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      linarith [Nat.cast_nonneg (α := ℝ) (Nd 1 ((n - 2) / 2))]
  · -- n ≡ 1 (mod 4)
    rw [hsh.2.2.2 hm]
    by_cases hn5 : n = 5
    · subst hn5
      have hcard : 2 * Nd 0 0 + 2 * Nd 2 0 = 2 := by decide
      have hsize : (5 : ℕ).size = 3 := by decide
      rw [hcard, hsize]; push_cast
      have hs1 : (1 : ℝ) ≤ Real.sqrt 3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      rw [div_le_iff₀ (by positivity)]
      linarith
    · have hM : 1 ≤ (n - 5) / 4 := by omega
      have h1 : Nd 0 ((n - 5) / 4) ≠ 0 := by
        intro h0
        rw [Nd_zero_eq_zero_iff] at h0
        rcases h0 with ⟨k, hk, hodd⟩
        have hpow : 2 * 4 ^ ((k + 1) / 2) = 4 * 2 ^ k := by
          rw [four_pow_eq]; have : 2 * ((k + 1) / 2) = k + 1 := by omega
          rw [this, pow_succ]; ring
        exact hne (Or.inr (Or.inr ⟨(k + 1) / 2, by omega, by omega⟩))
      have hge := Nd_ge_of_ne_zero (d := 0) (by norm_num) (M := (n - 5) / 4) (n := n) hM (by omega) h1
      have hcast : (((n - 5) / 4 : ℕ) : ℝ) + 1 = ((n : ℝ) - 1) / 4 := by
        have : 4 * ((n - 5) / 4 + 1) = n - 1 := by omega
        have : (4 : ℝ) * ((((n - 5) / 4 : ℕ) : ℝ) + 1) = (n : ℝ) - 1 := by
          rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ n)]; exact_mod_cast this
        linarith
      rw [hcast] at hge
      push_cast
      have hn9 : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 9 ≤ n by omega)
      have hle : (n : ℝ) / (80 * Real.sqrt (n.size : ℝ)) ≤ 2 * (((n : ℝ) - 1) / 4 / (32 * Real.sqrt (n.size : ℝ))) := by
        rw [show 2 * (((n : ℝ) - 1) / 4 / (32 * Real.sqrt (n.size : ℝ))) = ((n : ℝ) - 1) / (64 * Real.sqrt (n.size : ℝ)) by ring]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith [Nat.cast_nonneg (α := ℝ) (Nd 2 ((n - 5) / 4))]
  · -- n ≡ 2 (mod 4)
    rw [hsh.1 hm]
    have h1 : Nd 1 ((n - 2) / 2) ≠ 0 := by rw [hsh.1 hm] at hpos0; omega
    have hge := Nd_ge_of_ne_zero (d := 1) (by norm_num) (M := (n - 2) / 2) (n := n) (by omega) (by omega) h1
    have hcast : (((n - 2) / 2 : ℕ) : ℝ) + 1 = (n : ℝ) / 2 := by
      have : 2 * ((n - 2) / 2 + 1) = n := by omega
      have : (2 : ℝ) * ((((n - 2) / 2 : ℕ) : ℝ) + 1) = (n : ℝ) := by exact_mod_cast this
      linarith
    rw [hcast] at hge
    push_cast
    have hle : (n : ℝ) / (80 * Real.sqrt (n.size : ℝ)) ≤ 2 * ((n : ℝ) / 2 / (32 * Real.sqrt (n.size : ℝ))) := by
      rw [show 2 * ((n : ℝ) / 2 / (32 * Real.sqrt (n.size : ℝ))) = (n : ℝ) / (32 * Real.sqrt (n.size : ℝ)) by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    linarith
  · -- n ≡ 3 (mod 4)
    rw [hsh.2.2.1 hm]
    have h1 : Nd 1 ((n - 3) / 4) ≠ 0 := by rw [hsh.2.2.1 hm] at hpos0; omega
    have hge := Nd_ge_of_ne_zero (d := 1) (by norm_num) (M := (n - 3) / 4) (n := n) (by omega) (by omega) h1
    have hcast : (((n - 3) / 4 : ℕ) : ℝ) + 1 = ((n : ℝ) + 1) / 4 := by
      have : 4 * ((n - 3) / 4 + 1) = n + 1 := by omega
      have : (4 : ℝ) * ((((n - 3) / 4 : ℕ) : ℝ) + 1) = (n : ℝ) + 1 := by exact_mod_cast this
      linarith
    rw [hcast] at hge
    push_cast
    have hle : (n : ℝ) / (80 * Real.sqrt (n.size : ℝ)) ≤ 4 * (((n : ℝ) + 1) / 4 / (32 * Real.sqrt (n.size : ℝ))) := by
      rw [show 4 * (((n : ℝ) + 1) / 4 / (32 * Real.sqrt (n.size : ℝ))) = ((n : ℝ) + 1) / (32 * Real.sqrt (n.size : ℝ)) by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-! ## 2. Paper D2 Appendix A, `pv-lem:e48-shape`: 8-residue cube-free shape table -/

/-- **Paper: D2 Appendix A, `pv-lem:e48-shape`**:
For every `n ≥ 24` not of the form `2^k - 1` (`k` odd), there exist `ρ₁, ρ₂ ∈ {1..7}`, `M ≥ 2`,
`d ∈ {0, 1}` with `ρ₁ + ρ₂ + 8 M = n`, `d = s(ρ₂) - s(ρ₁)`, such that:
- every `x ≤ M` with `s(x) - s(M - x) = d` yields `a = ρ₁ + 8x, b = ρ₂ + 8(M-x)` with
  `a + b = n`, `8 ∤ a`, `8 ∤ b`, `s(a) = s(b)`;
- `Nd d M > 0`;
- either (A) `¬ IsMersenne M ∧ M.size = n.size - 3 ∧ 2^ℓ γ(ℓ) max(1/8, (M+1)/(5·2^ℓ)) ≤ Nd d M`,
  or (B) `M = 2^ℓ - 1 ∧ (ℓ = n.size - 4 ∨ ℓ = n.size - 3) ∧ Nd d M = 2^ℓ γ(ℓ)`. -/
theorem pv_lem_e48_shape {n : ℕ} (hn : 24 ≤ n) (hne : ¬ ∃ k, n = 2 ^ k - 1 ∧ k % 2 = 1) :
    ∃ ρ₁ ρ₂ M : ℕ, ∃ d : ℤ,
      1 ≤ ρ₁ ∧ ρ₁ < 8 ∧ 1 ≤ ρ₂ ∧ ρ₂ < 8 ∧ 2 ≤ M ∧ (d = 0 ∨ d = 1) ∧
      ρ₁ + ρ₂ + 8 * M = n ∧ d = (s ρ₂ : ℤ) - s ρ₁ ∧
      (∀ x ≤ M, (s x : ℤ) - s (M - x) = d →
        (ρ₁ + 8 * x) + (ρ₂ + 8 * (M - x)) = n ∧
        ¬ 8 ∣ (ρ₁ + 8 * x) ∧ ¬ 8 ∣ (ρ₂ + 8 * (M - x)) ∧
        s (ρ₁ + 8 * x) = s (ρ₂ + 8 * (M - x))) ∧
      0 < Nd d M ∧
      ((¬ IsMersenne M ∧ M.size = n.size - 3 ∧
        (2 : ℝ) ^ M.size * gammaE M.size * max (1 / 8 : ℝ) (((M : ℝ) + 1) / (5 * (2 : ℝ) ^ M.size)) ≤ Nd d M) ∨
       (M = 2 ^ M.size - 1 ∧ (M.size = n.size - 4 ∨ M.size = n.size - 3) ∧
        (Nd d M : ℝ) = (2 : ℝ) ^ M.size * gammaE M.size)) := by
  set K := n / 8
  set r := n % 8
  have hK3 : 3 ≤ K := by omega
  have hL5 : 5 ≤ n.size := by
    have : 2 ^ 4 ≤ n := by omega
    by_contra h; push Not at h
    have := Nat.lt_size_self n
    have hpow : 2 ^ n.size ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hK_lo : 2 ^ (n.size - 4) ≤ K := by
    have h1 : 2 ^ (n.size - 1) ≤ n := by
      by_contra hlt; push Not at hlt
      have hle : n.size ≤ n.size - 1 := Nat.size_le.mpr hlt
      omega
    have hpow : 2 ^ (n.size - 1) = 8 * 2 ^ (n.size - 4) := by
      have : n.size - 1 = (n.size - 4) + 3 := by omega
      nth_rw 1 [this]; rw [pow_add]; ring
    omega
  have hK_hi : K < 2 ^ (n.size - 3) := by
    have h1 : n < 2 ^ n.size := Nat.lt_size_self n
    have hpow : 2 ^ n.size = 8 * 2 ^ (n.size - 3) := by
      have : n.size = (n.size - 3) + 3 := by omega
      nth_rw 1 [this]; rw [pow_add]; ring
    omega
  -- Helper: given a valid candidate (ρ₁, ρ₂, M, d) with K - 1 ≤ M ≤ K and Nd d M ≠ 0, finish all conclusions!
  have hfinish : ∀ ρ₁ ρ₂ M : ℕ, ∀ d : ℤ,
      1 ≤ ρ₁ → ρ₁ < 8 → 1 ≤ ρ₂ → ρ₂ < 8 → K - 1 ≤ M → M ≤ K → (d = 0 ∨ d = 1) →
      ρ₁ + ρ₂ + 8 * M = n → d = (s ρ₂ : ℤ) - s ρ₁ → Nd d M ≠ 0 →
      ∃ ρ₁ ρ₂ M : ℕ, ∃ d : ℤ,
        1 ≤ ρ₁ ∧ ρ₁ < 8 ∧ 1 ≤ ρ₂ ∧ ρ₂ < 8 ∧ 2 ≤ M ∧ (d = 0 ∨ d = 1) ∧
        ρ₁ + ρ₂ + 8 * M = n ∧ d = (s ρ₂ : ℤ) - s ρ₁ ∧
        (∀ x ≤ M, (s x : ℤ) - s (M - x) = d →
          (ρ₁ + 8 * x) + (ρ₂ + 8 * (M - x)) = n ∧
          ¬ 8 ∣ (ρ₁ + 8 * x) ∧ ¬ 8 ∣ (ρ₂ + 8 * (M - x)) ∧
          s (ρ₁ + 8 * x) = s (ρ₂ + 8 * (M - x))) ∧
        0 < Nd d M ∧
        ((¬ IsMersenne M ∧ M.size = n.size - 3 ∧
          (2 : ℝ) ^ M.size * gammaE M.size * max (1 / 8 : ℝ) (((M : ℝ) + 1) / (5 * (2 : ℝ) ^ M.size)) ≤ Nd d M) ∨
         (M = 2 ^ M.size - 1 ∧ (M.size = n.size - 4 ∨ M.size = n.size - 3) ∧
          (Nd d M : ℝ) = (2 : ℝ) ^ M.size * gammaE M.size)) := by
    intro ρ₁ ρ₂ M d h1 h1' h2 h2' hMlo hMhi hd hsum hds hne0
    refine ⟨ρ₁, ρ₂, M, d, h1, h1', h2, h2', by omega, hd, hsum, hds, ?_, Nat.pos_of_ne_zero hne0, ?_⟩
    · intro x hx hdx
      have hadd : (ρ₁ + 8 * x) + (ρ₂ + 8 * (M - x)) = n := by omega
      have hs1 := s_eight_mul_add h1' x
      have hs2 := s_eight_mul_add h2' (M - x)
      refine ⟨hadd, by omega, by omega, by omega⟩
    · by_cases hmer : IsMersenne M
      · right
        rcases hmer with ⟨k, hk⟩
        have hkpos : 1 ≤ k := by
          rcases k with _ | k
          · simp at hk; omega
          · omega
        have hMeq : M = 2 ^ k - 1 := by have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
        have hMsize : M.size = k := by
          have h1' : 2 ^ (k - 1) ≤ M := by
            have : 2 ^ k = 2 * 2 ^ (k - 1) := by
              have : k = (k - 1) + 1 := by omega
              nth_rw 1 [this]; rw [pow_succ]; ring
            have : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
            omega
          have h2' : M < 2 ^ k := by have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
          have := size_eq_of_bounds h1' (by rwa [Nat.sub_add_cancel hkpos])
          omega
        have hbounds : M.size = n.size - 4 ∨ M.size = n.size - 3 := by
          by_cases hM_eq : M = 2 ^ (n.size - 4) - 1
          · left
            have : 2 ^ k = 2 ^ (n.size - 4) := by
              have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
              have : 1 ≤ 2 ^ (n.size - 4) := Nat.one_le_two_pow
              omega
            rw [hMsize]; exact Nat.pow_right_injective (by norm_num) this
          · right
            have hMge : 2 ^ (n.size - 4) ≤ M := by omega
            have hMlt : M < 2 ^ (n.size - 3) := by omega
            have := size_eq_of_bounds hMge (by rw [show n.size - 4 + 1 = n.size - 3 by omega]; exact hMlt)
            omega
        have hmod : (k : ℤ) ≡ d [ZMOD 2] := by
          by_contra hnot
          exact hne0 (by rw [hMeq]; exact Nd_eq_zero_of_mersenne hnot)
        have hc := (e42_count (d := d) (by omega) (by omega : 1 ≤ M)).2.2 k hMeq hmod
        refine ⟨by rw [hMsize]; exact hMeq, hbounds, ?_⟩
        rw [hMsize]
        have hmul : (2 : ℝ) ^ k * gammaE k = (gammaNum k : ℝ) := by
          rw [gammaE]; field_simp
        rw [hmul]
        have hchoose : (k.choose ((k + d) / 2).toNat : ℕ) = gammaNum k := by
          rw [gammaNum]
          congr 1
          rcases hd with rfl | rfl
          · unfold Int.ModEq at hmod; omega
          · unfold Int.ModEq at hmod; omega
        have heq_int : (Nd d M : ℤ) = (gammaNum k : ℤ) := by rw [hc.1, hchoose]
        exact_mod_cast heq_int
      · left
        have hMge : 2 ^ (n.size - 4) ≤ M := by
          by_contra hlt; push Not at hlt
          have hMeq : M + 1 = 2 ^ (n.size - 4) := by
            have : 1 ≤ 2 ^ (n.size - 4) := Nat.one_le_two_pow; omega
          exact hmer ⟨n.size - 4, hMeq⟩
        have hMlt : M < 2 ^ (n.size - 3) := by omega
        have hMsize : M.size = n.size - 3 := by
          have := size_eq_of_bounds hMge (by rw [show n.size - 4 + 1 = n.size - 3 by omega]; exact hMlt)
          omega
        refine ⟨hmer, hMsize, ?_⟩
        obtain ⟨π, hπ, hpar⟩ := Nd_ge_gamma_parCount (d := d) (by omega) M
        have h8 := e42_parity (by omega : 2 ≤ M) hmer hπ
        have h5 := e46_ratio (by omega : 2 ≤ M) hmer hπ
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ M.size := by positivity
        have hpar_ge : (2 : ℝ) ^ M.size * max (1 / 8 : ℝ) (((M : ℝ) + 1) / (5 * (2 : ℝ) ^ M.size)) ≤
            (parCount M π : ℝ) := by
          rw [mul_max_of_nonneg _ _ h2pos.le]
          apply max_le
          · have h8' : (2 : ℝ) ^ M.size ≤ 8 * (parCount M π : ℝ) := by exact_mod_cast h8
            linarith
          · have h5' : (M : ℝ) + 1 ≤ 5 * (parCount M π : ℝ) := by exact_mod_cast h5.2.2
            have heq : (2 : ℝ) ^ M.size * (((M : ℝ) + 1) / (5 * (2 : ℝ) ^ M.size)) = ((M : ℝ) + 1) / 5 := by
              field_simp [h2pos.ne']
            rw [heq]; linarith
        have hγ_nn : 0 ≤ gammaE M.size := by unfold gammaE; positivity
        calc (2 : ℝ) ^ M.size * gammaE M.size * max (1 / 8 : ℝ) (((M : ℝ) + 1) / (5 * (2 : ℝ) ^ M.size))
            = gammaE M.size * ((2 : ℝ) ^ M.size * max (1 / 8 : ℝ) (((M : ℝ) + 1) / (5 * (2 : ℝ) ^ M.size))) := by ring
          _ ≤ gammaE M.size * (parCount M π : ℝ) := mul_le_mul_of_nonneg_left hpar_ge hγ_nn
          _ ≤ (Nd d M : ℝ) := hpar
  -- Now dispatch the 8 residues r = n % 8
  have hpair : ∀ ρ₁ ρ₂ ρ₁' ρ₂' M : ℕ,
      1 ≤ ρ₁ → ρ₁ < 8 → 1 ≤ ρ₂ → ρ₂ < 8 →
      1 ≤ ρ₁' → ρ₁' < 8 → 1 ≤ ρ₂' → ρ₂' < 8 →
      K - 1 ≤ M → M ≤ K →
      ρ₁ + ρ₂ + 8 * M = n → ρ₁' + ρ₂' + 8 * M = n →
      (s ρ₂ : ℤ) - s ρ₁ = 0 → (s ρ₂' : ℤ) - s ρ₁' = 1 →
      ∃ ρ₁ ρ₂ M : ℕ, ∃ d : ℤ,
        1 ≤ ρ₁ ∧ ρ₁ < 8 ∧ 1 ≤ ρ₂ ∧ ρ₂ < 8 ∧ 2 ≤ M ∧ (d = 0 ∨ d = 1) ∧
        ρ₁ + ρ₂ + 8 * M = n ∧ d = (s ρ₂ : ℤ) - s ρ₁ ∧
        (∀ x ≤ M, (s x : ℤ) - s (M - x) = d →
          (ρ₁ + 8 * x) + (ρ₂ + 8 * (M - x)) = n ∧
          ¬ 8 ∣ (ρ₁ + 8 * x) ∧ ¬ 8 ∣ (ρ₂ + 8 * (M - x)) ∧
          s (ρ₁ + 8 * x) = s (ρ₂ + 8 * (M - x))) ∧
        0 < Nd d M ∧
        ((¬ IsMersenne M ∧ M.size = n.size - 3 ∧
          (2 : ℝ) ^ M.size * gammaE M.size * max (1 / 8 : ℝ) (((M : ℝ) + 1) / (5 * (2 : ℝ) ^ M.size)) ≤ Nd d M) ∨
         (M = 2 ^ M.size - 1 ∧ (M.size = n.size - 4 ∨ M.size = n.size - 3) ∧
          (Nd d M : ℝ) = (2 : ℝ) ^ M.size * gammaE M.size)) := by
    intro ρ₁ ρ₂ ρ₁' ρ₂' M h1 h1' h2 h2' h3 h3' h4 h4' hMlo hMhi hs1 hs2 hd0 hd1
    by_cases h0 : Nd 0 M ≠ 0
    · exact hfinish ρ₁ ρ₂ M 0 h1 h1' h2 h2' hMlo hMhi (Or.inl rfl) hs1 hd0.symm h0
    · push_neg at h0
      rw [Nd_zero_eq_zero_iff] at h0
      rcases h0 with ⟨k, hk, hodd⟩
      have h1ne : Nd 1 M ≠ 0 := by
        intro h1z
        rw [Nd_pm_one_eq_zero_iff (Or.inr rfl)] at h1z
        rcases h1z with ⟨k', hk', hev⟩
        have : k = k' := Nat.pow_right_injective (by norm_num : 2 ≤ 2) (by omega : 2 ^ k = 2 ^ k')
        omega
      exact hfinish ρ₁' ρ₂' M 1 h3 h3' h4 h4' hMlo hMhi (Or.inr rfl) hs2 hd1.symm h1ne
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases hr with hr0 | hr1 | hr2 | hr3 | hr4 | hr5 | hr6 | hr7
  · exact hpair 3 5 2 6 (K - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide)
  · exact hpair 3 6 4 5 (K - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide)
  · exact hpair 5 5 4 6 (K - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide)
  · -- r = 3: (1, 2; K) with d = 0, or (5, 6; K - 1) with d = 0
    by_cases h0 : Nd 0 K ≠ 0
    · exact hfinish 1 2 K 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl rfl) (by omega) (by decide) h0
    · push_neg at h0
      rw [Nd_zero_eq_zero_iff] at h0
      rcases h0 with ⟨k, hk, hodd⟩
      have hne0 : Nd 0 (K - 1) ≠ 0 := by
        intro h1z
        rw [Nd_zero_eq_zero_iff] at h1z
        rcases h1z with ⟨k', hk', _⟩
        have hpow : 2 ^ k' + 1 = 2 ^ k := by omega
        rcases k' with _ | k'
        · simp at hpow; omega
        · have : 2 ^ (k' + 1) % 2 = 0 := by rw [pow_succ]; omega
          rcases k with _ | k
          · simp at hpow
          · have : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ]; omega
            omega
      exact hfinish 5 6 (K - 1) 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl rfl) (by omega) (by decide) hne0
  · exact hpair 2 2 1 3 K (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide)
  · exact hpair 1 4 2 3 K (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide)
  · exact hpair 2 4 1 5 K (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide)
  · -- r = 7: (1, 6; K) with d = 1
    have h1 : Nd 1 K ≠ 0 := by
      intro h0
      rw [Nd_pm_one_eq_zero_iff (Or.inr rfl)] at h0
      rcases h0 with ⟨k, hk, hev⟩
      refine hne ⟨k + 3, ?_, by omega⟩
      have hpow : 2 ^ (k + 3) = 8 * 2 ^ k := by rw [pow_add]; ring
      omega
    exact hfinish 1 6 K 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr rfl) (by omega) (by decide) h1

/-! ## 3. Paper D2 Appendix A, `thm:g1-cubefree-diff1-all-n`: Necessity & 8-residue shape table -/

/-- **Paper: D2 Appendix A, `thm:g1-cubefree-diff1-all-n` (necessity)**:
If `n = 2` or `n = 4^k - 1` (`k ≥ 1`), then no `a, b ≥ 1` with `a + b = n` satisfy `|s(a) - s(b)| = 1`. -/
theorem thm_g1_cubefree_diff1_necessity {n : ℕ}
    (hex : n = 2 ∨ ∃ k ≥ 1, n = 4 ^ k - 1) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = n) :
    |(s a : ℤ) - s b| ≠ 1 := by
  rcases hex with rfl | ⟨k, hk, rfl⟩
  · have : a = 1 ∧ b = 1 := by omega
    rcases this with ⟨rfl, rfl⟩; norm_num
  · rw [four_pow_eq] at hab
    have hsum := s_add_eq_of_add_eq_two_pow_sub_one hab
    intro h1
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h1 with h | h <;> omega

/-- **Paper: D2 Appendix A, `thm:g1-cubefree-diff1-all-n` (shape table)**:
For every `n ≥ 24` not of the form `4^k - 1` (`k ≥ 1`), there exists a candidate `(u, v, M, d)`
from the paper's 8-residue table with `1 ≤ u, v ≤ 7`, `M ∈ {⌊n/8⌋, ⌊n/8⌋ - 1}`, `u + v + 8M = n`,
`d = 1 + s(v) - s(u) ∈ {-1, 0, 1}`, and `Nd d M > 0`, giving `8 ∤ a`, `8 ∤ b`, `|s(a) - s(b)| = 1`. -/
theorem thm_g1_cubefree_diff1_shapes {n : ℕ} (hn : 24 ≤ n) (hne : ¬ ∃ k ≥ 1, n = 4 ^ k - 1) :
    ∃ u v M : ℕ, ∃ d : ℤ,
      1 ≤ u ∧ u < 8 ∧ 1 ≤ v ∧ v < 8 ∧ n / 8 - 1 ≤ M ∧ M ≤ n / 8 ∧
      -1 ≤ d ∧ d ≤ 1 ∧ u + v + 8 * M = n ∧ d = 1 + (s v : ℤ) - s u ∧ 0 < Nd d M ∧
      (∀ x ≤ M, (s x : ℤ) - s (M - x) = d →
        (u + 8 * x) + (v + 8 * (M - x)) = n ∧
        ¬ 8 ∣ (u + 8 * x) ∧ ¬ 8 ∣ (v + 8 * (M - x)) ∧
        |(s (u + 8 * x) : ℤ) - s (v + 8 * (M - x))| = 1) := by
  set K := n / 8
  set r := n % 8
  have hK3 : 3 ≤ K := by omega
  have hmk : ∀ u v M : ℕ, ∀ d : ℤ,
      1 ≤ u → u < 8 → 1 ≤ v → v < 8 → K - 1 ≤ M → M ≤ K →
      -1 ≤ d → d ≤ 1 → u + v + 8 * M = n → d = 1 + (s v : ℤ) - s u → Nd d M ≠ 0 →
      ∃ u v M : ℕ, ∃ d : ℤ,
        1 ≤ u ∧ u < 8 ∧ 1 ≤ v ∧ v < 8 ∧ n / 8 - 1 ≤ M ∧ M ≤ n / 8 ∧
        -1 ≤ d ∧ d ≤ 1 ∧ u + v + 8 * M = n ∧ d = 1 + (s v : ℤ) - s u ∧ 0 < Nd d M ∧
        (∀ x ≤ M, (s x : ℤ) - s (M - x) = d →
          (u + 8 * x) + (v + 8 * (M - x)) = n ∧
          ¬ 8 ∣ (u + 8 * x) ∧ ¬ 8 ∣ (v + 8 * (M - x)) ∧
          |(s (u + 8 * x) : ℤ) - s (v + 8 * (M - x))| = 1) := by
    intro u v M d h1 h1' h2 h2' hMlo hMhi hd1 hd2 hsum hds hne0
    refine ⟨u, v, M, d, h1, h1', h2, h2', hMlo, hMhi, hd1, hd2, hsum, hds, Nat.pos_of_ne_zero hne0, ?_⟩
    intro x hx hdx
    have hs1 := s_eight_mul_add h1' x
    have hs2 := s_eight_mul_add h2' (M - x)
    refine ⟨by omega, by omega, by omega, ?_⟩
    have : (s (u + 8 * x) : ℤ) - s (v + 8 * (M - x)) = 1 := by omega
    rw [this]; norm_num
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases hr with hr0 | hr1 | hr2 | hr3 | hr4 | hr5 | hr6 | hr7
  · -- r = 0: (7, 1, K-1, -1) or (6, 2, K-1, 0)
    by_cases h0 : Nd (-1) (K - 1) ≠ 0
    · exact hmk 7 1 (K - 1) (-1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) h0
    · push_neg at h0
      rw [Nd_pm_one_eq_zero_iff (Or.inl rfl)] at h0
      rcases h0 with ⟨k, hk, hev⟩
      have h1 : Nd 0 (K - 1) ≠ 0 := by
        intro hz; rw [Nd_zero_eq_zero_iff] at hz; rcases hz with ⟨k', hk', hodd⟩
        have : k = k' := Nat.pow_right_injective (by norm_num : 2 ≤ 2) (by omega : 2 ^ k = 2 ^ k'); omega
      exact hmk 6 2 (K - 1) 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) h1
  · -- r = 1: (3, 6, K-1, 1) or (5, 4, K-1, 0)
    by_cases h0 : Nd 1 (K - 1) ≠ 0
    · exact hmk 3 6 (K - 1) 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) h0
    · push Not at h0
      rw [Nd_pm_one_eq_zero_iff (Or.inr rfl)] at h0
      rcases h0 with ⟨k, hk, hev⟩
      have h1 : Nd 0 (K - 1) ≠ 0 := by
        intro hz; rw [Nd_zero_eq_zero_iff] at hz; rcases hz with ⟨k', hk', hodd⟩
        have : k = k' := Nat.pow_right_injective (by norm_num : 2 ≤ 2) (by omega : 2 ^ k = 2 ^ k'); omega
      exact hmk 5 4 (K - 1) 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) h1
  · -- r = 2: (1, 1, K, 1) or (7, 3, K-1, 0)
    by_cases h0 : Nd 1 K ≠ 0
    · exact hmk 1 1 K 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) h0
    · push_neg at h0
      rw [Nd_pm_one_eq_zero_iff (Or.inr rfl)] at h0
      rcases h0 with ⟨k, hk, _⟩
      have h1 : Nd 0 (K - 1) ≠ 0 := by
        intro hz; rw [Nd_zero_eq_zero_iff] at hz; rcases hz with ⟨k', hk', _⟩
        have hne_mer := not_isMersenne_even_pos (M := K - 1) (by omega) (by
          rcases k with _ | k; · simp at hk; omega
          have : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ]; omega
          omega)
        exact hne_mer ⟨k', by have : 1 ≤ 2 ^ k' := Nat.one_le_two_pow; omega⟩
      exact hmk 7 3 (K - 1) 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) h1
  · -- r = 3: (1, 2, K, 1) or (7, 4, K-1, -1)
    by_cases h0 : Nd 1 K ≠ 0
    · exact hmk 1 2 K 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) h0
    · push_neg at h0
      rw [Nd_pm_one_eq_zero_iff (Or.inr rfl)] at h0
      rcases h0 with ⟨k, hk, _⟩
      have h1 : Nd (-1) (K - 1) ≠ 0 := by
        intro hz; rw [Nd_pm_one_eq_zero_iff (Or.inl rfl)] at hz; rcases hz with ⟨k', hk', _⟩
        have hne_mer := not_isMersenne_even_pos (M := K - 1) (by omega) (by
          rcases k with _ | k; · simp at hk; omega
          have : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ]; omega
          omega)
        exact hne_mer ⟨k', by have : 1 ≤ 2 ^ k' := Nat.one_le_two_pow; omega⟩
      exact hmk 7 4 (K - 1) (-1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) h1
  · -- r = 4: (3, 1, K, 0) or (7, 5, K-1, 0)
    by_cases h0 : Nd 0 K ≠ 0
    · exact hmk 3 1 K 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) h0
    · push_neg at h0
      rw [Nd_zero_eq_zero_iff] at h0
      rcases h0 with ⟨k, hk, _⟩
      have h1 : Nd 0 (K - 1) ≠ 0 := by
        intro hz; rw [Nd_zero_eq_zero_iff] at hz; rcases hz with ⟨k', hk', _⟩
        have hne_mer := not_isMersenne_even_pos (M := K - 1) (by omega) (by
          rcases k with _ | k; · simp at hk; omega
          have : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ]; omega
          omega)
        exact hne_mer ⟨k', by have : 1 ≤ 2 ^ k' := Nat.one_le_two_pow; omega⟩
      exact hmk 7 5 (K - 1) 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) h1
  · -- r = 5: (3, 2, K, 0) or (7, 6, K-1, 0)
    by_cases h0 : Nd 0 K ≠ 0
    · exact hmk 3 2 K 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) h0
    · push_neg at h0
      rw [Nd_zero_eq_zero_iff] at h0
      rcases h0 with ⟨k, hk, _⟩
      have h1 : Nd 0 (K - 1) ≠ 0 := by
        intro hz; rw [Nd_zero_eq_zero_iff] at hz; rcases hz with ⟨k', hk', _⟩
        have hne_mer := not_isMersenne_even_pos (M := K - 1) (by omega) (by
          rcases k with _ | k; · simp at hk; omega
          have : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ]; omega
          omega)
        exact hne_mer ⟨k', by have : 1 ≤ 2 ^ k' := Nat.one_le_two_pow; omega⟩
      exact hmk 7 6 (K - 1) 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) h1
  · -- r = 6: (3, 3, K, 1) or (7, 7, K-1, 1)
    by_cases h0 : Nd 1 K ≠ 0
    · exact hmk 3 3 K 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) h0
    · push_neg at h0
      rw [Nd_pm_one_eq_zero_iff (Or.inr rfl)] at h0
      rcases h0 with ⟨k, hk, _⟩
      have h1 : Nd 1 (K - 1) ≠ 0 := by
        intro hz; rw [Nd_pm_one_eq_zero_iff (Or.inr rfl)] at hz; rcases hz with ⟨k', hk', _⟩
        have hne_mer := not_isMersenne_even_pos (M := K - 1) (by omega) (by
          rcases k with _ | k; · simp at hk; omega
          have : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ]; omega
          omega)
        exact hne_mer ⟨k', by have : 1 ≤ 2 ^ k' := Nat.one_le_two_pow; omega⟩
      exact hmk 7 7 (K - 1) 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) h1
  · -- r = 7: (6, 1, K, 0)
    have h0 : Nd 0 K ≠ 0 := by
      intro hz; rw [Nd_zero_eq_zero_iff] at hz; rcases hz with ⟨k, hk, hodd⟩
      refine hne ⟨(k + 3) / 2, by omega, ?_⟩
      rw [four_pow_eq]
      have hpow : 2 ^ (2 * ((k + 3) / 2)) = 8 * 2 ^ k := by
        have : 2 * ((k + 3) / 2) = k + 3 := by omega
        rw [this, pow_add]; ring
      omega
    exact hmk 6 1 K 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) h0

/-! ## 4. Paper D2 Appendix A, `thm:i2-cubefree-diff2-all-n`: Necessity & mod-8 / mod-32 shape table -/

/-- **Paper: D2 Appendix A, `thm:i2-cubefree-diff2-all-n` (necessity)**:
For `n ∈ {2, 3, 4, 5, 6, 10, 19}` or `n = 2^{2k+1} - 1` (`k ≥ 1`), no `a, b ≥ 1` with `8 ∤ a`, `8 ∤ b`,
`a + b = n` satisfy `|s(a) - s(b)| = 2`. -/
theorem thm_i2_cubefree_diff2_necessity {n : ℕ}
    (hex : n ∈ ({2, 3, 4, 5, 6, 10, 19} : Finset ℕ) ∨ ∃ k ≥ 1, n = 2 ^ (2 * k + 1) - 1)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (ha8 : ¬ 8 ∣ a) (hb8 : ¬ 8 ∣ b) (hab : a + b = n) :
    |(s a : ℤ) - s b| ≠ 2 := by
  rcases hex with hfin | ⟨k, hk, rfl⟩
  · have hcheck : ∀ m ∈ ({2, 3, 4, 5, 6, 10, 19} : Finset ℕ),
        ∀ x ∈ Finset.range m, 1 ≤ x → ¬ 8 ∣ x → ¬ 8 ∣ (m - x) → |(s x : ℤ) - s (m - x)| ≠ 2 := by
      decide
    have hx : a ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have hsub : n - a = b := by omega
    have := hcheck n hfin a hx ha ha8 (by rwa [hsub])
    rwa [hsub] at this
  · have hsum := s_add_eq_of_add_eq_two_pow_sub_one hab
    intro h2
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 2) |>.mp h2 with h | h <;> omega

/-- **Paper: D2 Appendix A, `thm:i2-cubefree-diff2-all-n` (explicit shape table for `n ≥ 2^30`)**:
For every `n ≥ 2^30` not of the form `2^{2k+1} - 1`, either `n ∈ {2^30 + 3, 2^31 - 2, 2^31 + 2}`
(each with an explicit verified cube-free pair in the paper) or there is a shape `(u, v, e, M, d)`
with `e ∈ {3, 5}`, `1 ≤ u, v < 2^e`, `¬ 8 ∣ u`, `¬ 8 ∣ v`, `u + v + 2^e M = n`, `d ∈ {0, 1}`,
`Nd d M > 0`, `M ≥ 2^27 - 1` (so `L(M) ≥ 27`), and `s(u + 2^e x) - s(v + 2^e (M - x)) = 2`
whenever `s(x) - s(M - x) = d`. -/
theorem thm_i2_cubefree_diff2_shapes {n : ℕ} (hn : 2 ^ 30 ≤ n)
    (hne : ¬ ∃ k ≥ 1, n = 2 ^ (2 * k + 1) - 1) :
    (n = 2 ^ 30 + 3 ∨ n = 2 ^ 31 - 2 ∨ n = 2 ^ 31 + 2) ∨
    ∃ u v e M : ℕ, ∃ d : ℤ,
      (e = 3 ∨ e = 5) ∧ 1 ≤ u ∧ u < 2 ^ e ∧ 1 ≤ v ∧ v < 2 ^ e ∧
      ¬ 8 ∣ u ∧ ¬ 8 ∣ v ∧ 2 ^ 27 - 1 ≤ M ∧ (d = 0 ∨ d = 1) ∧
      u + v + 2 ^ e * M = n ∧ 0 < Nd d M ∧
      (∀ x ≤ M, (s x : ℤ) - s (M - x) = d →
        (u + 2 ^ e * x) + (v + 2 ^ e * (M - x)) = n ∧
        ¬ 8 ∣ (u + 2 ^ e * x) ∧ ¬ 8 ∣ (v + 2 ^ e * (M - x)) ∧
        (s (u + 2 ^ e * x) : ℤ) - s (v + 2 ^ e * (M - x)) = 2) := by
  set K := n / 8
  set r := n % 8
  have hK : 2 ^ 27 ≤ K := by omega
  have hmk8 : ∀ u v M : ℕ, ∀ d : ℤ,
      1 ≤ u → u < 8 → 1 ≤ v → v < 8 → 2 ^ 27 - 1 ≤ M → (d = 0 ∨ d = 1) →
      u + v + 8 * M = n → d = 2 + (s v : ℤ) - s u → Nd d M ≠ 0 →
      (n = 2 ^ 30 + 3 ∨ n = 2 ^ 31 - 2 ∨ n = 2 ^ 31 + 2) ∨
      ∃ u v e M : ℕ, ∃ d : ℤ,
        (e = 3 ∨ e = 5) ∧ 1 ≤ u ∧ u < 2 ^ e ∧ 1 ≤ v ∧ v < 2 ^ e ∧
        ¬ 8 ∣ u ∧ ¬ 8 ∣ v ∧ 2 ^ 27 - 1 ≤ M ∧ (d = 0 ∨ d = 1) ∧
        u + v + 2 ^ e * M = n ∧ 0 < Nd d M ∧
        (∀ x ≤ M, (s x : ℤ) - s (M - x) = d →
          (u + 2 ^ e * x) + (v + 2 ^ e * (M - x)) = n ∧
          ¬ 8 ∣ (u + 2 ^ e * x) ∧ ¬ 8 ∣ (v + 2 ^ e * (M - x)) ∧
          (s (u + 2 ^ e * x) : ℤ) - s (v + 2 ^ e * (M - x)) = 2) := by
    intro u v M d h1 h1' h2 h2' hM hd hsum hds hne0
    right
    refine ⟨u, v, 3, M, d, Or.inl rfl, h1, by norm_num; omega, h2, by norm_num; omega,
      by omega, by omega, hM, hd, by norm_num; exact hsum, Nat.pos_of_ne_zero hne0, ?_⟩
    intro x hx hdx
    have hs1 := s_eight_mul_add h1' x
    have hs2 := s_eight_mul_add h2' (M - x)
    norm_num
    refine ⟨by omega, by omega, by omega, by omega⟩
  have hmk32 : ∀ u v M : ℕ, ∀ d : ℤ,
      1 ≤ u → u < 32 → 1 ≤ v → v < 32 → ¬ 8 ∣ u → ¬ 8 ∣ v → 2 ^ 27 - 1 ≤ M → (d = 0 ∨ d = 1) →
      u + v + 32 * M = n → d = 2 + (s v : ℤ) - s u → Nd d M ≠ 0 →
      (n = 2 ^ 30 + 3 ∨ n = 2 ^ 31 - 2 ∨ n = 2 ^ 31 + 2) ∨
      ∃ u v e M : ℕ, ∃ d : ℤ,
        (e = 3 ∨ e = 5) ∧ 1 ≤ u ∧ u < 2 ^ e ∧ 1 ≤ v ∧ v < 2 ^ e ∧
        ¬ 8 ∣ u ∧ ¬ 8 ∣ v ∧ 2 ^ 27 - 1 ≤ M ∧ (d = 0 ∨ d = 1) ∧
        u + v + 2 ^ e * M = n ∧ 0 < Nd d M ∧
        (∀ x ≤ M, (s x : ℤ) - s (M - x) = d →
          (u + 2 ^ e * x) + (v + 2 ^ e * (M - x)) = n ∧
          ¬ 8 ∣ (u + 2 ^ e * x) ∧ ¬ 8 ∣ (v + 2 ^ e * (M - x)) ∧
          (s (u + 2 ^ e * x) : ℤ) - s (v + 2 ^ e * (M - x)) = 2) := by
    intro u v M d h1 h1' h2 h2' hu8 hv8 hM hd hsum hds hne0
    right
    refine ⟨u, v, 5, M, d, Or.inr rfl, h1, by norm_num; omega, h2, by norm_num; omega,
      hu8, hv8, hM, hd, by norm_num; exact hsum, Nat.pos_of_ne_zero hne0, ?_⟩
    intro x hx hdx
    have hs1 := s_thirtytwo_mul_add h1' x
    have hs2 := s_thirtytwo_mul_add h2' (M - x)
    norm_num
    refine ⟨by omega, by omega, by omega, by omega⟩
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases hr with hr0 | hr1 | hr2 | hr3 | hr4 | hr5 | hr6 | hr7
  · -- r = 0: (7, 1, K-1, 0) or (6, 2, K-1, 1)
    by_cases h0 : Nd 0 (K - 1) ≠ 0
    · exact hmk8 7 1 (K - 1) 0 (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl rfl) (by omega) (by decide) h0
    · push_neg at h0; rw [Nd_zero_eq_zero_iff] at h0; rcases h0 with ⟨k, hk, hodd⟩
      have h1 : Nd 1 (K - 1) ≠ 0 := by
        intro hz; rw [Nd_pm_one_eq_zero_iff (Or.inr rfl)] at hz; rcases hz with ⟨k', hk', hev⟩
        have : k = k' := Nat.pow_right_injective (by norm_num : 2 ≤ 2) (by omega : 2 ^ k = 2 ^ k'); omega
      exact hmk8 6 2 (K - 1) 1 (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr rfl) (by omega) (by decide) h1
  · -- r = 1: (7, 2, K-1, 0) or (5, 4, K-1, 1)
    by_cases h0 : Nd 0 (K - 1) ≠ 0
    · exact hmk8 7 2 (K - 1) 0 (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl rfl) (by omega) (by decide) h0
    · push Not at h0; rw [Nd_zero_eq_zero_iff] at h0; rcases h0 with ⟨k, hk, hodd⟩
      have h1 : Nd 1 (K - 1) ≠ 0 := by
        intro hz; rw [Nd_pm_one_eq_zero_iff (Or.inr rfl)] at hz; rcases hz with ⟨k', hk', hev⟩
        have : k = k' := Nat.pow_right_injective (by norm_num : 2 ≤ 2) (by omega : 2 ^ k = 2 ^ k'); omega
      exact hmk8 5 4 (K - 1) 1 (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr rfl) (by omega) (by decide) h1
  · -- r = 2: (7, 3, K-1, 1), or n = 2^m + 2 (m ≥ 31 odd) → mod-32 (29, 5)
    by_cases h0 : Nd 1 (K - 1) ≠ 0
    · exact hmk8 7 3 (K - 1) 1 (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr rfl) (by omega) (by decide) h0
    · push Not at h0; rw [Nd_pm_one_eq_zero_iff (Or.inr rfl)] at h0; rcases h0 with ⟨k, hk, hev⟩
      have hk28 : 28 ≤ k := by
        by_contra hlt; push Not at hlt
        have : 2 ^ k ≤ 2 ^ 26 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      by_cases hk28' : k = 28
      · subst hk28'
        left; right; right
        have : K = 2 ^ 28 := by omega
        have hpow : 2 ^ 31 = 8 * 2 ^ 28 := by norm_num
        omega
      · have hk30 : 30 ≤ k := by omega
        have hM32 : 2 ^ 27 - 1 ≤ 2 ^ (k - 2) - 1 := by
          have : 2 ^ 27 ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hsum32 : 29 + 5 + 32 * (2 ^ (k - 2) - 1) = n := by
          have hpow : 32 * 2 ^ (k - 2) = 8 * 2 ^ k := by
            have : k = (k - 2) + 2 := by omega
            nth_rw 2 [this]; rw [pow_add]; ring
          have : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
          omega
        have hne32 : Nd 0 (2 ^ (k - 2) - 1) ≠ 0 := by
          intro hz; rw [Nd_zero_eq_zero_iff] at hz; rcases hz with ⟨k', hk', hodd⟩
          have : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
          have : k - 2 = k' := Nat.pow_right_injective (by norm_num : 2 ≤ 2) (by omega : 2 ^ (k - 2) = 2 ^ k'); omega
        exact hmk32 29 5 (2 ^ (k - 2) - 1) 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hM32 (Or.inl rfl) hsum32 (by decide) hne32
  · -- r = 3: (7, 4, K-1, 0), or n = 2^m + 3 (m ≥ 30 even) → mod-32 (25, 10)
    by_cases h0 : Nd 0 (K - 1) ≠ 0
    · exact hmk8 7 4 (K - 1) 0 (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl rfl) (by omega) (by decide) h0
    · push_neg at h0; rw [Nd_zero_eq_zero_iff] at h0; rcases h0 with ⟨k, hk, hodd⟩
      have hk27 : 27 ≤ k := by
        by_contra hlt; push_neg at hlt
        have : 2 ^ k ≤ 2 ^ 26 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      by_cases hk27' : k = 27
      · subst hk27'
        left; left
        have hpow : 2 ^ 30 = 8 * 2 ^ 27 := by norm_num
        omega
      · have hk29 : 29 ≤ k := by omega
        have hM32 : 2 ^ 27 - 1 ≤ 2 ^ (k - 2) - 1 := by
          have : 2 ^ 27 ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hsum32 : 25 + 10 + 32 * (2 ^ (k - 2) - 1) = n := by
          have hpow : 32 * 2 ^ (k - 2) = 8 * 2 ^ k := by
            have : k = (k - 2) + 2 := by omega
            nth_rw 2 [this]; rw [pow_add]; ring
          have : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
          omega
        have hne32 : Nd 1 (2 ^ (k - 2) - 1) ≠ 0 := by
          intro hz; rw [Nd_pm_one_eq_zero_iff (Or.inr rfl)] at hz; rcases hz with ⟨k', hk', hev⟩
          have : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
          have : k - 2 = k' := Nat.pow_right_injective (by norm_num : 2 ≤ 2) (by omega : 2 ^ (k - 2) = 2 ^ k'); omega
        exact hmk32 25 10 (2 ^ (k - 2) - 1) 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hM32 (Or.inr rfl) hsum32 (by decide) hne32
  · -- r = 4: (3, 1, K, 1) or (7, 5, K-1, 1)
    by_cases h0 : Nd 1 K ≠ 0
    · exact hmk8 3 1 K 1 (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr rfl) (by omega) (by decide) h0
    · push_neg at h0; rw [Nd_pm_one_eq_zero_iff (Or.inr rfl)] at h0; rcases h0 with ⟨k, hk, _⟩
      have h1 : Nd 1 (K - 1) ≠ 0 := by
        intro hz; rw [Nd_pm_one_eq_zero_iff (Or.inr rfl)] at hz; rcases hz with ⟨k', hk', _⟩
        have hne_mer := not_isMersenne_even_pos (M := K - 1) (by omega) (by
          rcases k with _ | k; · simp at hk; omega
          have : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ]; omega
          omega)
        exact hne_mer ⟨k', by have : 1 ≤ 2 ^ k' := Nat.one_le_two_pow; omega⟩
      exact hmk8 7 5 (K - 1) 1 (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr rfl) (by omega) (by decide) h1
  · -- r = 5: (3, 2, K, 1) or (7, 6, K-1, 1)
    by_cases h0 : Nd 1 K ≠ 0
    · exact hmk8 3 2 K 1 (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr rfl) (by omega) (by decide) h0
    · push_neg at h0; rw [Nd_pm_one_eq_zero_iff (Or.inr rfl)] at h0; rcases h0 with ⟨k, hk, _⟩
      have h1 : Nd 1 (K - 1) ≠ 0 := by
        intro hz; rw [Nd_pm_one_eq_zero_iff (Or.inr rfl)] at hz; rcases hz with ⟨k', hk', _⟩
        have hne_mer := not_isMersenne_even_pos (M := K - 1) (by omega) (by
          rcases k with _ | k; · simp at hk; omega
          have : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ]; omega
          omega)
        exact hne_mer ⟨k', by have : 1 ≤ 2 ^ k' := Nat.one_le_two_pow; omega⟩
      exact hmk8 7 6 (K - 1) 1 (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr rfl) (by omega) (by decide) h1
  · -- r = 6: (5, 1, K, 1), or n = 2^m - 2 (m ≥ 31 odd) → mod-32 (27, 3)
    by_cases h0 : Nd 1 K ≠ 0
    · exact hmk8 5 1 K 1 (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr rfl) (by omega) (by decide) h0
    · push_neg at h0; rw [Nd_pm_one_eq_zero_iff (Or.inr rfl)] at h0; rcases h0 with ⟨k, hk, hev⟩
      have hk28 : 28 ≤ k := by
        by_contra hlt; push_neg at hlt
        have : 2 ^ k ≤ 2 ^ 27 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      by_cases hk28' : k = 28
      · subst hk28'
        left; right; left
        have hpow : 2 ^ 31 = 8 * 2 ^ 28 := by norm_num
        omega
      · have hk30 : 30 ≤ k := by omega
        have hM32 : 2 ^ 27 - 1 ≤ 2 ^ (k - 2) - 1 := by
          have : 2 ^ 27 ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hsum32 : 27 + 3 + 32 * (2 ^ (k - 2) - 1) = n := by
          have hpow : 32 * 2 ^ (k - 2) = 8 * 2 ^ k := by
            have : k = (k - 2) + 2 := by omega
            nth_rw 2 [this]; rw [pow_add]; ring
          have : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
          omega
        have hne32 : Nd 0 (2 ^ (k - 2) - 1) ≠ 0 := by
          intro hz; rw [Nd_zero_eq_zero_iff] at hz; rcases hz with ⟨k', hk', hodd⟩
          have : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
          have : k - 2 = k' := Nat.pow_right_injective (by norm_num : 2 ≤ 2) (by omega : 2 ^ (k - 2) = 2 ^ k'); omega
        exact hmk32 27 3 (2 ^ (k - 2) - 1) 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hM32 (Or.inl rfl) hsum32 (by decide) hne32
  · -- r = 7: (6, 1, K, 1)
    have h0 : Nd 1 K ≠ 0 := by
      intro hz; rw [Nd_pm_one_eq_zero_iff (Or.inr rfl)] at hz; rcases hz with ⟨k, hk, hev⟩
      refine hne ⟨(k + 2) / 2, by omega, ?_⟩
      have hpow : 2 ^ (2 * ((k + 2) / 2) + 1) = 8 * 2 ^ k := by
        have : 2 * ((k + 2) / 2) + 1 = k + 3 := by omega
        rw [this, pow_add]; ring
      omega
    exact hmk8 6 1 K 1 (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr rfl) (by omega) (by decide) h0

/-! ## 5. Paper D2 §3, `rem:mfree` (second part): Mixed squarefree + cube-free summands -/

/-- **Paper: D2 §3, `rem:mfree` (second part — mixed `4 ∤ a`, `8 ∤ b`, `s(a) = s(b)`)**:
For every `n ≥ 65` not of the form `2^k - 1` (`k` odd), there is a shape `(ρ₁, ρ₂, e, d, M)`
with `e ∈ {1, 2, 3}`, `1 ≤ ρ₁, ρ₂ < 2^e`, `¬ 4 ∣ ρ₁`, `¬ 8 ∣ ρ₂`, `ρ₁ + ρ₂ + 2^e M = n`,
`d ∈ {-1, 0, 1}`, `M ≥ 1`, and `((M : ℝ) + 1) / (32 √L(n)) ≤ Nd d M`, such that every
`x ≤ M` with `s(x) - s(M - x) = d` gives `a = ρ₁ + 2^e x`, `b = ρ₂ + 2^e (M - x)` with
`a + b = n`, `¬ 4 ∣ a`, `¬ 8 ∣ b`, and `s(a) = s(b)` (including `n = 4^j + 1` via `(5, 4, 3, -1, 2^{2j-3} - 1)`). -/
theorem rem_mfree_mixed_shape {n : ℕ} (hn : 65 ≤ n) (hne : ¬ ∃ k, n = 2 ^ k - 1 ∧ k % 2 = 1) :
    ∃ ρ₁ ρ₂ e M : ℕ, ∃ d : ℤ,
      (e = 1 ∨ e = 2 ∨ e = 3) ∧ 1 ≤ ρ₁ ∧ ρ₁ < 2 ^ e ∧ 1 ≤ ρ₂ ∧ ρ₂ < 2 ^ e ∧
      ¬ 4 ∣ ρ₁ ∧ ¬ 8 ∣ ρ₂ ∧ 1 ≤ M ∧ -1 ≤ d ∧ d ≤ 1 ∧ ρ₁ + ρ₂ + 2 ^ e * M = n ∧
      ((M : ℝ) + 1) / (32 * Real.sqrt (n.size : ℝ)) ≤ (Nd d M : ℝ) ∧
      (∀ x ≤ M, (s x : ℤ) - s (M - x) = d →
        (ρ₁ + 2 ^ e * x) + (ρ₂ + 2 ^ e * (M - x)) = n ∧
        ¬ 4 ∣ (ρ₁ + 2 ^ e * x) ∧ ¬ 8 ∣ (ρ₂ + 2 ^ e * (M - x)) ∧
        s (ρ₁ + 2 ^ e * x) = s (ρ₂ + 2 ^ e * (M - x))) := by
  by_cases h4j : ∃ j ≥ 3, n = 4 ^ j + 1
  · rcases h4j with ⟨j, hj, rfl⟩
    set M := 2 ^ (2 * j - 3) - 1
    have hM1 : 1 ≤ M := by
      have : 2 ^ 3 ≤ 2 ^ (2 * j - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hsum : 5 + 4 + 2 ^ 3 * M = 4 ^ j + 1 := by
      rw [four_pow_eq]
      have hpow : 2 ^ (2 * j) = 8 * 2 ^ (2 * j - 3) := by
        have : 2 * j = (2 * j - 3) + 3 := by omega
        nth_rw 1 [this]; rw [pow_add]; ring
      have : 1 ≤ 2 ^ (2 * j - 3) := Nat.one_le_two_pow
      norm_num; omega
    have hne0 : Nd (-1) M ≠ 0 := by
      intro hz; rw [Nd_pm_one_eq_zero_iff (Or.inl rfl)] at hz
      rcases hz with ⟨k, hk, hev⟩
      have : 1 ≤ 2 ^ (2 * j - 3) := Nat.one_le_two_pow
      have hpow_eq : 2 ^ k = 2 ^ (2 * j - 3) := by omega
      have : k = 2 * j - 3 := Nat.pow_right_injective (by norm_num : 2 ≤ 2) hpow_eq
      omega
    have hge := Nd_ge_of_ne_zero (d := -1) (by norm_num) hM1 (by omega : M ≤ 4 ^ j + 1) hne0
    refine ⟨5, 4, 3, M, -1, Or.inr (Or.inr rfl), by omega, by norm_num, by omega, by norm_num,
      by omega, by omega, hM1, by omega, by omega, hsum, hge, ?_⟩
    intro x hx hdx
    norm_num
    have hs1 := s_eight_mul_add (r := 5) (by omega) x
    have hs2 := s_eight_mul_add (r := 4) (by omega) (M - x)
    have h5 : s 5 = 2 := by decide
    have h4 : s 4 = 1 := by decide
    refine ⟨by omega, by omega, by omega, by omega⟩
  · -- Not 4^j + 1 (j ≥ 3): one of the shapes of Lemma `lem:shapes` has 4 ∤ ρ₁, 4 ∤ ρ₂ (hence 8 ∤ ρ₂) and Nd d M ≠ 0!
    have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hmod with hm | hm | hm | hm
    · -- n ≡ 0 (mod 4): try (1, 1, 1, 0, (n-2)/2), else (2, 2, 2, 0, (n-4)/4)
      by_cases h0 : Nd 0 ((n - 2) / 2) ≠ 0
      · have hge := Nd_ge_of_ne_zero (d := 0) (by norm_num) (M := (n - 2) / 2) (n := n) (by omega) (by omega) h0
        refine ⟨1, 1, 1, (n - 2) / 2, 0, Or.inl rfl, by omega, by norm_num, by omega, by norm_num,
          by omega, by omega, by omega, by omega, by omega, by norm_num; omega, hge, ?_⟩
        intro x hx hdx; norm_num; rw [s_mod2_eq, s_mod2_eq]
        refine ⟨by omega, by omega, by omega, by omega⟩
      · push_neg at h0; rw [Nd_zero_eq_zero_iff] at h0; rcases h0 with ⟨k, hk, hodd⟩
        have h1 : Nd 0 ((n - 4) / 4) ≠ 0 := by
          intro hz; rw [Nd_zero_eq_zero_iff] at hz; rcases hz with ⟨k', hk', hodd'⟩
          have hpow : 2 ^ k = 2 * 2 ^ k' := by omega
          rw [← pow_succ'] at hpow
          have : k = k' + 1 := Nat.pow_right_injective (by norm_num) hpow; omega
        have hge := Nd_ge_of_ne_zero (d := 0) (by norm_num) (M := (n - 4) / 4) (n := n) (by omega) (by omega) h1
        refine ⟨2, 2, 2, (n - 4) / 4, 0, Or.inr (Or.inl rfl), by omega, by norm_num, by omega, by norm_num,
          by omega, by omega, by omega, by omega, by omega, by norm_num; omega, hge, ?_⟩
        intro x hx hdx; norm_num; rw [s_mod4_eq (by omega), s_mod4_eq (by omega)]
        refine ⟨by omega, by omega, by omega, by omega⟩
    · -- n ≡ 1 (mod 4), n ≠ 4^j + 1: (3, 2, 2, -1, (n-5)/4)
      have h0 : Nd (-1) ((n - 5) / 4) ≠ 0 := by
        intro hz; rw [Nd_pm_one_eq_zero_iff (Or.inl rfl)] at hz; rcases hz with ⟨k, hk, hev⟩
        have hk4 : 4 ≤ k := by
          by_contra hlt; push Not at hlt
          have : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        refine h4j ⟨k / 2 + 1, by omega, ?_⟩
        rw [four_pow_eq]
        have hpow : 2 ^ (2 * (k / 2 + 1)) = 4 * 2 ^ k := by
          have : 2 * (k / 2 + 1) = k + 2 := by omega
          rw [this, pow_add]; ring
        omega
      have hge := Nd_ge_of_ne_zero (d := -1) (by norm_num) (M := (n - 5) / 4) (n := n) (by omega) (by omega) h0
      refine ⟨3, 2, 2, (n - 5) / 4, -1, Or.inr (Or.inl rfl), by omega, by norm_num, by omega, by norm_num,
        by omega, by omega, by omega, by omega, by omega, by norm_num; omega, hge, ?_⟩
      intro x hx hdx; norm_num; rw [s_mod4_eq (by omega), s_mod4_eq (by omega)]
      have h3 : s 3 = 2 := by decide
      have h2 : s 2 = 1 := by decide
      refine ⟨by omega, by omega, by omega, by omega⟩
    · -- n ≡ 2 (mod 4): (1, 1, 1, 0, (n-2)/2)
      have h0 : Nd 0 ((n - 2) / 2) ≠ 0 := by
        intro hz; rw [Nd_zero_eq_zero_iff] at hz; rcases hz with ⟨k, hk, _⟩
        rcases k with _ | k
        · simp at hk; omega
        · have : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ]; omega
          omega
      have hge := Nd_ge_of_ne_zero (d := 0) (by norm_num) (M := (n - 2) / 2) (n := n) (by omega) (by omega) h0
      refine ⟨1, 1, 1, (n - 2) / 2, 0, Or.inl rfl, by omega, by norm_num, by omega, by norm_num,
        by omega, by omega, by omega, by omega, by omega, by norm_num; omega, hge, ?_⟩
      intro x hx hdx; norm_num; rw [s_mod2_eq, s_mod2_eq]
      refine ⟨by omega, by omega, by omega, by omega⟩
    · -- n ≡ 3 (mod 4): (1, 2, 2, 0, (n-3)/4)
      have h0 : Nd 0 ((n - 3) / 4) ≠ 0 := by
        intro hz; rw [Nd_zero_eq_zero_iff] at hz; rcases hz with ⟨k, hk, hodd⟩
        refine hne ⟨k + 2, ?_, by omega⟩
        have hpow : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [pow_add]; ring
        omega
      have hge := Nd_ge_of_ne_zero (d := 0) (by norm_num) (M := (n - 3) / 4) (n := n) (by omega) (by omega) h0
      refine ⟨1, 2, 2, (n - 3) / 4, 0, Or.inr (Or.inl rfl), by omega, by norm_num, by omega, by norm_num,
        by omega, by omega, by omega, by omega, by omega, by norm_num; omega, hge, ?_⟩
      intro x hx hdx; norm_num; rw [s_mod4_eq (by omega), s_mod4_eq (by omega)]
      have h1 : s 1 = 1 := s_one
      have h2 : s 2 = 1 := by decide
      refine ⟨by omega, by omega, by omega, by omega⟩

#print axioms N4_diff1_shapes
#print axioms N4_diff1_eq_zero_iff
#print axioms N4_diff1_ge
#print axioms pv_lem_e48_shape
#print axioms thm_g1_cubefree_diff1_necessity
#print axioms thm_g1_cubefree_diff1_shapes
#print axioms thm_i2_cubefree_diff2_necessity
#print axioms thm_i2_cubefree_diff2_shapes
#print axioms rem_mfree_mixed_shape

end DigitSums.D2Rest
