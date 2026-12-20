import Mathlib
import DigitSums.H1A.Descent
/-!
# Dyadic-shell assembly of an interval sum (`SigDescInterval`)

A sum over `[L, U) ⊆ [0, 2^n)` of a function bounded by `1` is cut into the part below `2^{⌊n/2⌋}`
(bounded trivially) and the dyadic shells `[2^{N}, 2^{N+1})`, `⌊n/2⌋ ≤ N < n`, each bounded by a
shell hypothesis of the form `2^{N+1} C e^{-Z(N+1)/(2E)}`.  Result:
`‖Σ_{[L,U)} f‖ ≤ 2^n (2C + 1) e^{-Z(n)/(4E)}`.  Used for the odd-interval clause of the signed
descent (`SigDescOdd`).
-/

namespace SigDesc

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs H1Descent
open scoped BigOperators Classical

noncomputable section

lemma Z_le_self {n : ℕ} (hn : 2 ≤ n) : Z n ≤ (n : ℝ) := by
  unfold Z
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog1 : (1 : ℝ) ≤ Real.log (2 * (n : ℝ)) := by
    have h4 : Real.log 4 ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
    have : (1 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast; linarith [Real.log_two_gt_d9]
    linarith
  have hden : (1 : ℝ) ≤ Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ) := Real.one_le_rpow hlog1 (by norm_num)
  have hnum : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) := by
    calc (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = (n : ℝ) := Real.rpow_one _
  calc (n : ℝ) ^ (1 / 4 : ℝ) / Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
        div_le_self (by positivity) hden
    _ ≤ (n : ℝ) := hnum

/-- Trivial bound: a sum of terms of norm `≤ 1` over `m < 2^h`. -/
lemma norm_sum_filter_lt_le (f : ℕ → ℂ) (hf : ∀ m, ‖f m‖ ≤ 1) (s : Finset ℕ) (h : ℕ) :
    ‖∑ m ∈ s.filter (fun m => m < 2 ^ h), f m‖ ≤ (2 : ℝ) ^ h := by
  calc ‖∑ m ∈ s.filter (fun m => m < 2 ^ h), f m‖
      ≤ ∑ m ∈ s.filter (fun m => m < 2 ^ h), ‖f m‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ s.filter (fun m => m < 2 ^ h), (1 : ℝ) := sum_le_sum fun m _ => hf m
    _ = ((s.filter (fun m => m < 2 ^ h)).card : ℝ) := by simp
    _ ≤ ((range (2 ^ h)).card : ℝ) := by
        exact_mod_cast card_le_card (fun m hm => mem_range.mpr (mem_filter.mp hm).2)
    _ = (2 : ℝ) ^ h := by simp

/-- **Dyadic-shell assembly.** -/
lemma interval_of_shells (f : ℕ → ℂ) (hf : ∀ m, ‖f m‖ ≤ 1) {n : ℕ} (hn4 : 4 ≤ n)
    {C E : ℝ} (hC : 0 ≤ C) (hE : 1 ≤ E)
    (hshell : ∀ n' : ℕ, n / 2 < n' → n' ≤ n → ∀ L' U' : ℕ, 2 ^ (n' - 1) ≤ L' → L' ≤ U' →
      U' ≤ 2 ^ n' →
      ‖∑ m ∈ Ico L' U', f m‖ ≤ (2 : ℝ) ^ n' * (C * Real.exp (-(Z n' / (2 * E)))))
    (L U : ℕ) (hU : U ≤ 2 ^ n) :
    ‖∑ m ∈ Ico L U, f m‖ ≤ (2 : ℝ) ^ n * ((2 * C + 1) * Real.exp (-(Z n / (4 * E)))) := by
  set h := n / 2 with hh
  set e := Real.exp (-(Z n / (4 * E))) with he
  have he_pos : 0 < e := Real.exp_pos _
  let A : ℕ → ℂ := fun N => ∑ m ∈ (Ico L U).filter (fun m => m < 2 ^ N), f m
  -- base: the part below `2^h`
  have hbase : (2 : ℝ) ^ h ≤ (2 : ℝ) ^ n * e := by
    have hnh : h ≤ n := Nat.div_le_self _ _
    have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ h * (2 : ℝ) ^ (n - h) := by
      rw [← pow_add, Nat.add_sub_cancel' hnh]
    have hZ := Z_le_self (n := n) (by omega)
    have hnh2 : (n : ℝ) ≤ 2 * ((n - h : ℕ) : ℝ) := by
      have : n ≤ 2 * (n - h) := by omega
      exact_mod_cast this
    have hexp : Real.exp (Z n / (4 * E)) ≤ (2 : ℝ) ^ (n - h) := by
      refine le_trans (Real.exp_le_exp.mpr ?_) (q_exp_half_le_two_pow (n - h))
      have hZ0 : 0 ≤ Z n := (Z_pos (by omega)).le
      have h1 : Z n / (4 * E) ≤ Z n / 4 := div_le_div_of_nonneg_left hZ0 (by norm_num) (by linarith)
      linarith
    have he_eq : e * Real.exp (Z n / (4 * E)) = 1 := by
      rw [he, ← Real.exp_add]; simp
    calc (2 : ℝ) ^ h = (2 : ℝ) ^ h * (e * Real.exp (Z n / (4 * E))) := by rw [he_eq, mul_one]
      _ ≤ (2 : ℝ) ^ h * (e * (2 : ℝ) ^ (n - h)) := by gcongr
      _ = (2 : ℝ) ^ n * e := by rw [hpow]; ring
  -- one shell
  have hstep : ∀ N : ℕ, h ≤ N → N < n →
      ‖∑ m ∈ (Ico L U).filter (fun m => 2 ^ N ≤ m ∧ m < 2 ^ (N + 1)), f m‖ ≤
        (2 : ℝ) ^ (N + 1) * (C * e) := by
    intro N hN hNn
    have hbd_nn : 0 ≤ (2 : ℝ) ^ (N + 1) * (C * e) := by positivity
    by_cases hne : L < 2 ^ (N + 1) ∧ 2 ^ N < U ∧ L ≤ U
    · obtain ⟨h1, h2, h3⟩ := hne
      have hpN : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [pow_succ]; ring
      have hset : (Ico L U).filter (fun m => 2 ^ N ≤ m ∧ m < 2 ^ (N + 1)) =
          Ico (max L (2 ^ N)) (min U (2 ^ (N + 1))) := by
        ext m; simp only [mem_filter, mem_Ico, max_le_iff, lt_min_iff]; omega
      rw [hset]
      have hsub : N + 1 - 1 = N := by omega
      have hsh := hshell (N + 1) (by omega) (by omega) (max L (2 ^ N)) (min U (2 ^ (N + 1)))
        (by rw [hsub]; exact le_max_right _ _)
        (by simp only [max_le_iff, le_min_iff]; omega) (min_le_right _ _)
      refine le_trans hsh ?_
      gcongr
      -- `Z n / (4E) ≤ Z (N+1) / (2E)`
      have hZm := Z_shell_lower hn4 (show n / 2 ≤ N + 1 by omega) (show N + 1 ≤ n by omega)
      have hE0 : 0 < E := by linarith
      rw [he]
      apply Real.exp_le_exp.mpr
      have : Z n / (4 * E) ≤ Z (N + 1) / (2 * E) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    · have hempty : (Ico L U).filter (fun m => 2 ^ N ≤ m ∧ m < 2 ^ (N + 1)) = ∅ := by
        ext m; simp only [mem_filter, mem_Ico, Finset.notMem_empty, iff_false]; omega
      rw [hempty, sum_empty, norm_zero]; exact hbd_nn
  -- induction over the shells
  have hind : ∀ j : ℕ, h + j ≤ n →
      ‖A (h + j)‖ ≤ (2 : ℝ) ^ n * e + C * e * (2 : ℝ) ^ (h + j + 1) := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 : ‖A (h + 0)‖ ≤ (2 : ℝ) ^ h := norm_sum_filter_lt_le f hf _ _
      have : 0 ≤ C * e * (2 : ℝ) ^ (h + 0 + 1) := by positivity
      linarith
    | succ j ih =>
      intro hj
      have hsplit : A (h + (j + 1)) = A (h + j) +
          ∑ m ∈ (Ico L U).filter (fun m => 2 ^ (h + j) ≤ m ∧ m < 2 ^ (h + j + 1)), f m := by
        simp only [A]
        rw [← sum_union]
        · congr 1; ext m; simp only [mem_filter, mem_union]
          have : 2 ^ (h + j) < 2 ^ (h + (j + 1)) :=
            Nat.pow_lt_pow_right (by norm_num) (by omega)
          rw [show h + j + 1 = h + (j + 1) by ring]
          constructor
          · rintro ⟨hm, hlt⟩
            by_cases hc : m < 2 ^ (h + j)
            · exact Or.inl ⟨hm, hc⟩
            · exact Or.inr ⟨hm, by omega, hlt⟩
          · rintro (⟨hm, hlt⟩ | ⟨hm, _, hlt⟩)
            · exact ⟨hm, by omega⟩
            · exact ⟨hm, hlt⟩
        · rw [disjoint_left]; intro m h1 h2
          simp only [mem_filter] at h1 h2; omega
      rw [hsplit]
      have h1 := ih (by omega)
      have h2 := hstep (h + j) (by omega) (by omega)
      calc ‖A (h + j) + _‖ ≤ ‖A (h + j)‖ + ‖_‖ := norm_add_le _ _
        _ ≤ ((2 : ℝ) ^ n * e + C * e * (2 : ℝ) ^ (h + j + 1)) +
            (2 : ℝ) ^ (h + j + 1) * (C * e) := add_le_add h1 h2
        _ = (2 : ℝ) ^ n * e + C * e * (2 : ℝ) ^ (h + (j + 1) + 1) := by
            rw [show h + (j + 1) + 1 = (h + j + 1) + 1 by ring, pow_succ]; ring
  have hfin := hind (n - h) (by omega)
  have hA : A (h + (n - h)) = ∑ m ∈ Ico L U, f m := by
    simp only [A]
    congr 1
    ext m; simp only [mem_filter, mem_Ico]
    rw [show h + (n - h) = n by omega]
    constructor
    · exact fun hm => hm.1
    · intro hm; exact ⟨hm, by omega⟩
  rw [hA, show h + (n - h) + 1 = n + 1 by omega, pow_succ] at hfin
  calc ‖∑ m ∈ Ico L U, f m‖ ≤ (2 : ℝ) ^ n * e + C * e * ((2 : ℝ) ^ n * 2) := hfin
    _ = (2 : ℝ) ^ n * ((2 * C + 1) * e) := by ring

end

end SigDesc

#print axioms SigDesc.interval_of_shells
