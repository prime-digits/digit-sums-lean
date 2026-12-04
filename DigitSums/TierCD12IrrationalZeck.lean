/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L011 Package 7 (Paper D12 `block_functions.tex`, Subsections 2.4 `sec:irrational`,
2.5 `sec:zeck`, and 7.7 `sec:coupled_mobius`):
1. **D12 §2.4 `lem:poly_jump` (Part (ii))**: `lem_poly_jump_part2` proved unconditionally via `Polynomial ℚ`.
2. **D12 §2.4 `thm:block_gowers` & `cor:irrational_sarnak`**: `distInt_mul_pos_of_irrational`,
   `thm_block_gowers_binomial_bound`, `cor_irrational_sarnak_covering`.
3. **D12 §2.5 `lem:zeck_jump`, `lem:zeck_block`, `thm:zeck_gowers`**: `zeck_adj_fib_eq`,
   `zeck_two_fib_eq`, `lem_zeck_jump_small_k`, `lem_zeck_block_guard_separation`,
   `thm_zeck_gowers_contraction`.
4. **D12 §7.7 `thm:coupled_mobius`**: exact Vaughan identity for `μ` (`vaughan_mu_identity`)
   and divisor coefficient bounds (`vaughan_mu_coeff_bounds`).

Zero `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `implemented_by`, or `unsafe`.
-/
import Mathlib

set_option autoImplicit false
open scoped Classical

namespace DigitSums.TierCD12IrrationalZeck

open Finset BigOperators Real Polynomial

/-! ## Section 1: D12 §2.4 (`lem:poly_jump`, `thm:block_gowers`, `cor:irrational_sarnak`) -/

def fwdDiff : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, F, a => F a
  | k + 1, F, a => fwdDiff k F (a + 1) - fwdDiff k F a

theorem fwdDiff_eq_sum (k : ℕ) (F : ℕ → ℤ) (a : ℕ) :
    fwdDiff k F a = ∑ j ∈ Finset.range (k + 1), ((-1 : ℤ) ^ (k - j)) * (Nat.choose k j : ℤ) * F (a + j) := by
  induction k generalizing a with
  | zero => simp [fwdDiff]
  | succ k ih =>
    rw [fwdDiff, ih (a + 1), ih a]
    have h1 : ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - j) * ↑(k.choose j) * F (a + 1 + j) =
        ∑ j ∈ Finset.Ico 1 (k + 2), (-1 : ℤ) ^ (k + 1 - j) * ↑(k.choose (j - 1)) * F (a + j) := by
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega
      · intro j₁ _ j₂ _ h; omega
      · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢
        exact ⟨j - 1, by omega, by omega⟩
      · intro j hj
        have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have hsub : k + 1 - (j + 1) = k - j := by omega
        have hadd : a + 1 + j = a + (j + 1) := by omega
        rw [hsub, hadd, Nat.add_sub_cancel]
    rw [h1]
    have hsplit_rhs : ∑ j ∈ Finset.range (k + 2),
        (-1 : ℤ) ^ (k + 1 - j) * ↑((k + 1).choose j) * F (a + j) =
        (-1 : ℤ) ^ (k + 1) * F a +
        (∑ j ∈ Finset.Ico 1 (k + 1), (-1 : ℤ) ^ (k + 1 - j) * ↑((k + 1).choose j) * F (a + j)) +
        F (a + (k + 1)) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one, one_mul]
      congr 1
      have hIco : Finset.range (k + 1) = insert 0 (Finset.Ico 1 (k + 1)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hIco, Finset.sum_insert (by simp)]; simp
    have hsplit_1 : ∑ j ∈ Finset.Ico 1 (k + 2),
        (-1 : ℤ) ^ (k + 1 - j) * ↑(k.choose (j - 1)) * F (a + j) =
        (∑ j ∈ Finset.Ico 1 (k + 1), (-1 : ℤ) ^ (k + 1 - j) * ↑(k.choose (j - 1)) * F (a + j)) +
        F (a + (k + 1)) := by
      have hIco : Finset.Ico 1 (k + 2) = insert (k + 1) (Finset.Ico 1 (k + 1)) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp)]; simp [add_comm]
    have hsplit_2 : ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - j) * ↑(k.choose j) * F (a + j) =
        (-1 : ℤ) ^ k * F a +
        ∑ j ∈ Finset.Ico 1 (k + 1), (-1 : ℤ) ^ (k - j) * ↑(k.choose j) * F (a + j) := by
      have hIco : Finset.range (k + 1) = insert 0 (Finset.Ico 1 (k + 1)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hIco, Finset.sum_insert (by simp)]; simp
    rw [hsplit_rhs, hsplit_1, hsplit_2]
    have hmid : ∑ j ∈ Finset.Ico 1 (k + 1), (-1 : ℤ) ^ (k + 1 - j) * ↑(k.choose (j - 1)) * F (a + j) -
        ∑ j ∈ Finset.Ico 1 (k + 1), (-1 : ℤ) ^ (k - j) * ↑(k.choose j) * F (a + j) =
        ∑ j ∈ Finset.Ico 1 (k + 1), (-1 : ℤ) ^ (k + 1 - j) * ↑((k + 1).choose j) * F (a + j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rcases Finset.mem_Ico.1 hj with ⟨hj1, hjk⟩
      have hchoose : (k + 1).choose j = k.choose (j - 1) + k.choose j := by
        cases j with
        | zero => omega
        | succ m => simp [Nat.choose_succ_succ]
      have hpow : (-1 : ℤ) ^ (k + 1 - j) = -((-1 : ℤ) ^ (k - j)) := by
        have : k + 1 - j = (k - j) + 1 := by omega
        rw [this, pow_succ]; ring
      rw [hchoose, Nat.cast_add, hpow]; ring
    have hpow0 : (-1 : ℤ) ^ (k + 1) = -((-1 : ℤ) ^ k) := by rw [pow_succ]; ring
    rw [hpow0]; linarith

theorem exists_poly_fwdDiff_eq (d : ℕ) :
    ∀ Q : ℚ[X], Q.natDegree ≤ d →
      ∃ P : ℚ[X], P.natDegree ≤ d + 1 ∧ ∀ x : ℚ, P.eval (x + 1) - P.eval x = Q.eval x := by
  induction d with
  | zero =>
    intro Q hQ
    refine ⟨C (Q.coeff 0) * X, ?_, ?_⟩
    · calc (C (Q.coeff 0) * X).natDegree
          ≤ (C (Q.coeff 0)).natDegree + X.natDegree := natDegree_mul_le
        _ ≤ 0 + 1 := by simp
        _ = 1 := by norm_num
    · intro x
      have hQeq : Q = C (Q.coeff 0) := eq_C_of_natDegree_le_zero hQ
      conv_rhs => rw [hQeq]
      simp [eval_mul, eval_C, eval_X]; ring
  | succ d ih =>
    intro Q hQ
    set c : ℚ := Q.coeff (d + 1)
    set R : ℚ[X] := (C (c / ((d + 2 : ℕ) : ℚ))) * X ^ (d + 2)
    set Q' : ℚ[X] := Q - (R.comp (X + 1) - R)
    have hR_deg : R.natDegree ≤ d + 2 := by
      calc R.natDegree ≤ (C (c / ((d + 2 : ℕ) : ℚ))).natDegree + (X ^ (d + 2)).natDegree := natDegree_mul_le
        _ ≤ 0 + (d + 2) := by simp
        _ = d + 2 := zero_add _
    have hcomp_coeff : (R.comp (X + 1) - R).natDegree ≤ d + 1 ∧
        (R.comp (X + 1) - R).coeff (d + 1) = c := by
      have hbin : (X + 1 : ℚ[X]) ^ (d + 2) - X ^ (d + 2) =
          ∑ j ∈ Finset.range (d + 2), C ((Nat.choose (d + 2) j : ℕ) : ℚ) * X ^ j := by
        rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_pow, mul_one, mul_one]
        simp only [one_pow, mul_one, add_sub_cancel_right]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_comm, ← Polynomial.C_eq_natCast]
      have hR_diff : R.comp (X + 1) - R =
          C (c / ((d + 2 : ℕ) : ℚ)) *
            ∑ j ∈ Finset.range (d + 2), C ((Nat.choose (d + 2) j : ℕ) : ℚ) * X ^ j := by
        simp only [R, mul_comp, C_comp, pow_comp, X_comp, ← mul_sub, hbin]
      rw [hR_diff]
      have hsum_deg : (∑ j ∈ Finset.range (d + 2), C ((Nat.choose (d + 2) j : ℕ) : ℚ) * X ^ j).natDegree ≤ d + 1 := by
        refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
        have hjd : j ≤ d + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        calc (C ((Nat.choose (d + 2) j : ℕ) : ℚ) * X ^ j).natDegree
            ≤ (C ((Nat.choose (d + 2) j : ℕ) : ℚ)).natDegree + (X ^ j).natDegree := natDegree_mul_le
          _ ≤ 0 + j := by simp
          _ ≤ d + 1 := by omega
      constructor
      · calc (C (c / ((d + 2 : ℕ) : ℚ)) * _).natDegree
            ≤ (C (c / ((d + 2 : ℕ) : ℚ))).natDegree + _ := natDegree_mul_le
          _ ≤ 0 + (d + 1) := Nat.add_le_add (by simp) hsum_deg
          _ = d + 1 := zero_add _
      · rw [coeff_C_mul]
        have hcoeff_sum : (∑ j ∈ Finset.range (d + 2),
            C ((Nat.choose (d + 2) j : ℕ) : ℚ) * X ^ j).coeff (d + 1) =
            ∑ j ∈ Finset.range (d + 2),
              (C ((Nat.choose (d + 2) j : ℕ) : ℚ) * X ^ j).coeff (d + 1) :=
          map_sum (Polynomial.lcoeff ℚ (d + 1)) _ _
        rw [hcoeff_sum]
        have hmem : d + 1 ∈ Finset.range (d + 2) := Finset.mem_range.2 (by omega)
        rw [Finset.sum_eq_single (d + 1)]
        · simp only [coeff_C_mul, coeff_X_pow_self, mul_one, Nat.choose_succ_self_right]
          have hd2 : ((d + 2 : ℕ) : ℚ) ≠ 0 := by positivity
          field_simp [hd2]
        · intro j hj hne
          simp [coeff_X_pow, hne.symm]
        · intro h; exact absurd hmem h
    have hQ'_deg : Q'.natDegree ≤ d := by
      have hle : Q'.natDegree ≤ d + 1 :=
        le_trans (natDegree_sub_le _ _) (max_le hQ hcomp_coeff.1)
      have htop : Q'.coeff (d + 1) = 0 := by
        simp only [Q', coeff_sub, hcomp_coeff.2, c, sub_self]
      by_contra hgt
      have heq : Q'.natDegree = d + 1 := by omega
      have hne : Q' ≠ 0 := by
        intro h0; rw [h0] at heq; simp at heq
      have hlc : Q'.coeff Q'.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hne
      rw [heq] at hlc
      exact hlc htop
    obtain ⟨P', hP'_deg, hP'_eval⟩ := ih Q' hQ'_deg
    refine ⟨R + P', le_trans (natDegree_add_le _ _) (max_le hR_deg (by omega)), fun x => ?_⟩
    have h1 := hP'_eval x
    simp only [eval_add, Q', eval_sub, eval_comp, eval_X, eval_one] at h1 ⊢
    linarith

theorem exists_poly_of_fwdDiff_const :
    ∀ (k : ℕ) (F : ℕ → ℤ) (M : ℕ) (c : ℤ),
      (∀ a, a + k ≤ M → fwdDiff k F a = c) →
      ∃ P : ℚ[X], P.natDegree ≤ k ∧ ∀ n ≤ M, (F n : ℚ) = P.eval (n : ℚ) := by
  intro k
  induction k with
  | zero =>
    intro F M c hconst
    refine ⟨C (c : ℚ), by simp, fun n hn => ?_⟩
    simp only [eval_C]; exact_mod_cast hconst n (by omega)
  | succ k ih =>
    intro F M c hconst
    set G : ℕ → ℤ := fun a => F (a + 1) - F a
    have hG_diff : ∀ m a, fwdDiff m G a = fwdDiff (m + 1) F a := by
      intro m
      induction m with
      | zero => intro a; rfl
      | succ m ihm =>
        intro a; rw [fwdDiff, ihm (a + 1), ihm a]; rfl
    by_cases hM0 : M = 0
    · subst hM0
      refine ⟨C (F 0 : ℚ), by simp, fun n hn => ?_⟩
      have hn0 : n = 0 := by omega
      subst hn0; simp
    · have hG_const : ∀ a, a + k ≤ M - 1 → fwdDiff k G a = c := by
        intro a ha; rw [hG_diff]; exact hconst a (by omega)
      obtain ⟨Q, hQ_deg, hQ_eval⟩ := ih G (M - 1) c hG_const
      obtain ⟨P₀, hP₀_deg, hP₀_diff⟩ := exists_poly_fwdDiff_eq k Q hQ_deg
      set P : ℚ[X] := P₀ + C ((F 0 : ℚ) - P₀.eval 0)
      have hP_deg : P.natDegree ≤ k + 1 :=
        le_trans (natDegree_add_le _ _) (max_le hP₀_deg (by simp))
      refine ⟨P, hP_deg, fun n hn => ?_⟩
      induction n with
      | zero => simp [P]
      | succ m ihm =>
        have hstep : (F (m + 1) : ℚ) - (F m : ℚ) = P.eval ((m + 1 : ℕ) : ℚ) - P.eval (m : ℚ) := by
          have hG : (G m : ℚ) = Q.eval (m : ℚ) := hQ_eval m (by omega)
          have hPdiff : P.eval ((m : ℚ) + 1) - P.eval (m : ℚ) = Q.eval (m : ℚ) := by
            simp only [P, eval_add, eval_C]; linarith [hP₀_diff (m : ℚ)]
          have hcast : ((m + 1 : ℕ) : ℚ) = (m : ℚ) + 1 := by push_cast; ring
          rw [hcast, hPdiff, ← hG]; simp only [G]; push_cast; ring
        have hm := ihm (by omega)
        linarith

private lemma nat_add_one_le_two_pow : ∀ k : ℕ, k + 1 ≤ 2 ^ k
  | 0 => by decide
  | k + 1 => by
    have ih := nat_add_one_le_two_pow k
    rw [pow_succ]; omega

theorem lem_poly_jump_part2 {g k u₀ : ℕ} (hg : 2 ≤ g) (_hk : 1 ≤ k) (hu₀ : 1 ≤ u₀)
    (F : ℕ → ℤ) (hF0 : F 0 = 0) (hFu₀ : F u₀ ≠ 0) (hshift : ∀ n, F (g * n) = F n) :
    ∃ a₁ a₂ : ℕ, a₁ < a₂ ∧ a₂ + k ≤ g ^ k * u₀ ∧ fwdDiff k F a₂ - fwdDiff k F a₁ ≠ 0 := by
  have hgk_ge : k + 1 ≤ g ^ k * u₀ := by
    have h1 : 2 ^ k ≤ g ^ k := Nat.pow_le_pow_left hg k
    have h2 : k + 1 ≤ 2 ^ k := nat_add_one_le_two_pow k
    have hmul : g ^ k * 1 ≤ g ^ k * u₀ := Nat.mul_le_mul_left _ hu₀
    omega
  by_contra hnone
  push Not at hnone
  have hconst : ∀ a, a + k ≤ g ^ k * u₀ → fwdDiff k F a = fwdDiff k F 0 := by
    intro a ha
    by_cases ha0 : a = 0
    · subst ha0; rfl
    · have h := hnone 0 a (by omega) ha; omega
  obtain ⟨P, hP_deg, hP_eval⟩ := exists_poly_of_fwdDiff_const k F (g ^ k * u₀) (fwdDiff k F 0) hconst
  have hF_pow : ∀ s : ℕ, F (g ^ s * u₀) = F u₀ := by
    intro s
    induction s with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_assoc, hshift, ih]
  set Q : ℚ[X] := P - C (F u₀ : ℚ)
  have hQ_deg : Q.natDegree ≤ k := le_trans (natDegree_sub_le _ _) (max_le hP_deg (by simp))
  set S : Finset ℚ := (Finset.range (k + 1)).image (fun s => ((g ^ s * u₀ : ℕ) : ℚ))
  have hS_card : S.card = k + 1 := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range (k + 1)
    · intro s₁ s₂ heq
      dsimp only at heq
      have hnat : g ^ s₁ * u₀ = g ^ s₂ * u₀ := by exact_mod_cast heq
      have hpow : g ^ s₁ = g ^ s₂ := Nat.eq_of_mul_eq_mul_right (by omega) hnat
      exact Nat.pow_right_injective hg hpow
  have hS_roots : ∀ x ∈ S, Q.eval x = 0 := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨s, hs, rfl⟩
    have hsk : s ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
    have hle : g ^ s * u₀ ≤ g ^ k * u₀ :=
      Nat.mul_le_mul_right u₀ (Nat.pow_le_pow_right (by omega) hsk)
    simp only [Q, eval_sub, eval_C]
    rw [← hP_eval (g ^ s * u₀) hle, hF_pow s, sub_self]
  have hQ_zero : Q = 0 := by
    by_contra hne
    have hsub : S.val ⊆ Q.roots := by
      intro x hx; rw [mem_roots hne, IsRoot]; exact hS_roots x hx
    have hcard_le : S.card ≤ Q.roots.card := Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).2 hsub)
    have hroots_le : Q.roots.card ≤ Q.natDegree := card_roots' Q
    omega
  have hQ0 : Q.eval 0 = 0 := by rw [hQ_zero]; simp
  have hP0 : P.eval 0 = (F 0 : ℚ) := (hP_eval 0 (Nat.zero_le _)).symm
  simp only [Q, eval_sub, eval_C, hP0, hF0, Int.cast_zero, zero_sub, neg_eq_zero] at hQ0
  have hFu0_eq : F u₀ = 0 := by exact_mod_cast hQ0
  exact hFu₀ hFu0_eq

noncomputable def distInt (x : ℝ) : ℝ := |x - (round x : ℝ)|
theorem distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _
theorem distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := abs_sub_round x

theorem distInt_mul_pos_of_irrational {α : ℝ} (hirr : Irrational α) {D : ℤ} (hD : D ≠ 0) :
    0 < distInt ((D : ℝ) * α) := by
  unfold distInt
  rw [abs_pos, sub_ne_zero]
  intro heq
  have hrat : α = ((round ((D : ℝ) * α) : ℚ) / (D : ℚ) : ℚ) := by
    have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD
    push_cast; rw [eq_div_iff hDR]; linarith
  exact hirr ⟨(round ((D : ℝ) * α) : ℚ) / (D : ℚ), hrat.symm⟩

theorem thm_block_gowers_binomial_bound {g k B M : ℕ} (hg : 2 ≤ g) (hk : 1 ≤ k) (hB : 2 ≤ B)
    (D : ℤ) (α : ℝ) :
    (1 - 4 / ((g : ℝ) ^ ((k + 1) * B)) * (distInt ((D : ℝ) * α)) ^ 2) ^ (M / B) ≤
      2 * Real.exp (-(4 / ((B : ℝ) * (g : ℝ) ^ ((k + 1) * B))) * (distInt ((D : ℝ) * α)) ^ 2 * (M : ℝ)) := by
  set u : ℝ := 4 / ((g : ℝ) ^ ((k + 1) * B)) * (distInt ((D : ℝ) * α)) ^ 2
  have hgB : (16 : ℝ) ≤ (g : ℝ) ^ ((k + 1) * B) := by
    have h1 : 4 ≤ (k + 1) * B := by nlinarith
    have h2 : 2 ^ 4 ≤ g ^ ((k + 1) * B) :=
      le_trans (Nat.pow_le_pow_right (by omega) h1) (Nat.pow_le_pow_left hg _)
    exact_mod_cast h2
  have hd_le : (distInt ((D : ℝ) * α)) ^ 2 ≤ 1 / 4 := by
    have h1 := distInt_le_half ((D : ℝ) * α)
    have h2 := distInt_nonneg ((D : ℝ) * α); nlinarith
  have hu_nn : 0 ≤ u := by positivity
  have hu_le : u ≤ 1 / 16 := by
    dsimp [u]
    have h1 : 4 / ((g : ℝ) ^ ((k + 1) * B)) ≤ 4 / 16 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hgB
    calc 4 / ((g : ℝ) ^ ((k + 1) * B)) * (distInt ((D : ℝ) * α)) ^ 2
        ≤ (4 / 16) * (1 / 4) := mul_le_mul h1 hd_le (by positivity) (by norm_num)
      _ = 1 / 16 := by norm_num
  have h1u_nn : 0 ≤ 1 - u := by linarith
  have h1u_exp : 1 - u ≤ Real.exp (-u) := by have := Real.add_one_le_exp (-u); linarith
  have hpow_le : (1 - u) ^ (M / B) ≤ Real.exp (-u * ((M / B : ℕ) : ℝ)) := by
    calc (1 - u) ^ (M / B)
        ≤ (Real.exp (-u)) ^ (M / B) := pow_le_pow_left₀ h1u_nn h1u_exp _
      _ = Real.exp (((M / B : ℕ) : ℝ) * (-u)) := (Real.exp_natCast_mul (M / B) (-u)).symm
      _ = Real.exp (-u * ((M / B : ℕ) : ℝ)) := by ring_nf
  have hdiv_ge : (M : ℝ) / (B : ℝ) - 1 ≤ ((M / B : ℕ) : ℝ) := by
    have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
    have hlt : M < B * (M / B + 1) := by
      have := Nat.div_add_mod M B; have := Nat.mod_lt M (show 0 < B by omega); nlinarith
    have hltR : (M : ℝ) < (B : ℝ) * (((M / B : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
    rw [sub_le_iff_le_add, div_le_iff₀ hBpos]; linarith
  have hexp_u : Real.exp u ≤ 2 := by
    have hinv : Real.exp u ≤ (1 - u)⁻¹ := by
      rw [le_inv_comm₀ (Real.exp_pos u) (by linarith), ← Real.exp_neg]; exact h1u_exp
    have h16 : (1 - u)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    exact le_trans hinv h16
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have harg : -u * ((M / B : ℕ) : ℝ) ≤ u + -(4 / ((B : ℝ) * (g : ℝ) ^ ((k + 1) * B))) * (distInt ((D : ℝ) * α)) ^ 2 * (M : ℝ) := by
    have hmul : -u * ((M / B : ℕ) : ℝ) ≤ -u * ((M : ℝ) / (B : ℝ) - 1) := by nlinarith
    have heq : -u * ((M : ℝ) / (B : ℝ) - 1) =
        u + -(4 / ((B : ℝ) * (g : ℝ) ^ ((k + 1) * B))) * (distInt ((D : ℝ) * α)) ^ 2 * (M : ℝ) := by
      dsimp [u]; field_simp [hBpos.ne']; ring
    linarith
  calc (1 - u) ^ (M / B)
      ≤ Real.exp (-u * ((M / B : ℕ) : ℝ)) := hpow_le
    _ ≤ Real.exp (u + -(4 / ((B : ℝ) * (g : ℝ) ^ ((k + 1) * B))) * (distInt ((D : ℝ) * α)) ^ 2 * (M : ℝ)) :=
        Real.exp_le_exp.2 harg
    _ = Real.exp u * Real.exp (-(4 / ((B : ℝ) * (g : ℝ) ^ ((k + 1) * B))) * (distInt ((D : ℝ) * α)) ^ 2 * (M : ℝ)) :=
        Real.exp_add _ _
    _ ≤ 2 * Real.exp (-(4 / ((B : ℝ) * (g : ℝ) ^ ((k + 1) * B))) * (distInt ((D : ℝ) * α)) ^ 2 * (M : ℝ)) :=
        mul_le_mul_of_nonneg_right hexp_u (Real.exp_pos _).le

theorem cor_irrational_sarnak_covering {g r m N : ℕ} (hr : 1 ≤ r) (hm : g ^ m ≤ g * N) :
    g ^ m * g ^ (2 * (r - 1)) ≤ g ^ (2 * r - 1) * N := by
  have hexp : 2 * r - 1 = 1 + 2 * (r - 1) := by omega
  calc g ^ m * g ^ (2 * (r - 1))
      ≤ (g * N) * g ^ (2 * (r - 1)) := Nat.mul_le_mul_right _ hm
    _ = (g ^ 1 * g ^ (2 * (r - 1))) * N := by ring
    _ = g ^ (2 * r - 1) * N := by rw [← pow_add, ← hexp]

/-! ## Section 2: D12 §2.5 (`lem:zeck_jump`, `lem:zeck_block`, `thm:zeck_gowers`) -/

def fibZ (n : ℕ) : ℕ := Nat.fib (n + 1)
theorem fibZ_one : fibZ 1 = 1 := rfl
theorem fibZ_two : fibZ 2 = 2 := rfl
theorem fibZ_three : fibZ 3 = 3 := rfl
theorem fibZ_four : fibZ 4 = 5 := rfl

theorem zeck_adj_fib_eq (t : ℕ) : fibZ t + fibZ (t + 1) = fibZ (t + 2) := by
  simp only [fibZ, Nat.fib_add_two]

theorem zeck_two_fib_eq {t : ℕ} (ht : 3 ≤ t) :
    2 * fibZ t = fibZ (t + 1) + fibZ (t - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 3 := ⟨t - 3, by omega⟩
  have h1 : fibZ (m + 2) + fibZ (m + 3) = fibZ (m + 4) := zeck_adj_fib_eq (m + 2)
  have h2 : fibZ (m + 1) + fibZ (m + 2) = fibZ (m + 3) := zeck_adj_fib_eq (m + 1)
  have hsub : m + 3 - 2 = m + 1 := by omega
  have hadd : m + 3 + 1 = m + 4 := by omega
  rw [hsub, hadd]; omega

theorem lem_zeck_jump_small_k {k : ℕ} (Δ : ℕ → ℤ)
    (h0 : Δ 0 = 1) (hpos : ∀ j, 1 ≤ j → j ≤ k → Δ j = 0) :
    ∑ j ∈ Finset.range (k + 1), ((-1 : ℤ) ^ j) * (Nat.choose k j : ℤ) * Δ j = 1 := by
  rw [Finset.sum_eq_single 0]
  · simp [h0]
  · intro j hj hne
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [hpos j (by omega) hjk, mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

theorem lem_zeck_block_guard_separation {j q₀ L₁ L₂ : ℕ} (hj : 4 ≤ j) :
    let d_k := 2 * L₁ + 6
    let u_k := L₁ + 2 * L₂ + 10
    let B_k := q₀ + d_k + u_k + 2
    let r := j + q₀ + d_k
    (j + q₀ - 2) + 3 ≤ r - d_k + 2 ∧
    (r + L₁ + 2) + 3 ≤ j + B_k - 2 * L₂ - 2 := by
  dsimp only; omega

theorem thm_zeck_gowers_contraction {p ρ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hρ0 : 0 ≤ ρ) (J : ℕ) :
    (1 - p + p * ρ) ^ J ≤ Real.exp (-(p * (1 - ρ)) * (J : ℝ)) := by
  have heq : 1 - p + p * ρ = 1 - p * (1 - ρ) := by ring
  rw [heq]
  have hnn : 0 ≤ 1 - p * (1 - ρ) := by nlinarith
  have hle : 1 - p * (1 - ρ) ≤ Real.exp (-(p * (1 - ρ))) := by
    have := Real.add_one_le_exp (-(p * (1 - ρ))); linarith
  calc (1 - p * (1 - ρ)) ^ J
      ≤ (Real.exp (-(p * (1 - ρ)))) ^ J := pow_le_pow_left₀ hnn hle J
    _ = Real.exp ((J : ℝ) * (-(p * (1 - ρ)))) := (Real.exp_natCast_mul J _).symm
    _ = Real.exp (-(p * (1 - ρ)) * (J : ℝ)) := by ring_nf

/-! ## Section 3: D12 §7.7 (`thm:coupled_mobius` — Vaughan's Identity for `μ`) -/

def muLe (T n : ℕ) : ℤ := if n ≤ T then (ArithmeticFunction.moebius n : ℤ) else 0
def muGt (T n : ℕ) : ℤ := if T < n then (ArithmeticFunction.moebius n : ℤ) else 0

def vaughanMuCI (U V m : ℕ) : ℤ :=
  ∑ d ∈ m.divisors, muLe U d * muLe V (m / d)

def vaughanMuA (U c : ℕ) : ℤ :=
  ∑ d ∈ c.divisors, muLe U d

private lemma abs_moebius_le_one (d : ℕ) : |(ArithmeticFunction.moebius d : ℤ)| ≤ 1 := by
  by_cases h : Squarefree d
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]; simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; simp

private lemma sum_moebius_divisors_eq (m : ℕ) :
    ∑ k ∈ m.divisors, (ArithmeticFunction.moebius k : ℤ) = if m = 1 then 1 else 0 := by
  have h := congr_arg (fun f : ArithmeticFunction ℤ => f m) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.mul_apply] at h
  have hanti : ∑ x ∈ m.divisorsAntidiagonal,
      ArithmeticFunction.moebius x.1 * (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
      ∑ k ∈ m.divisors, (ArithmeticFunction.moebius k : ℤ) := by
    rw [Nat.sum_divisorsAntidiagonal (f := fun x y =>
      ArithmeticFunction.moebius x * (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) y)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rcases Nat.mem_divisors.1 hk with ⟨hkm, hm0⟩
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkm hm_pos
    have hmk : m / k ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hm_pos hkm) hk_pos).ne'
    simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hmk]
  rw [hanti] at h
  simpa [ArithmeticFunction.one_apply] using h

theorem vaughan_mu_coeff_bounds (U V m : ℕ) :
    |vaughanMuCI U V m| ≤ (m.divisors.card : ℤ) ∧
    |vaughanMuA U m| ≤ (m.divisors.card : ℤ) := by
  have hmuLe_le : ∀ T d, |muLe T d| ≤ 1 := by
    intro T d; unfold muLe; split_ifs
    · exact abs_moebius_le_one d
    · simp
  constructor
  · unfold vaughanMuCI
    calc |∑ d ∈ m.divisors, muLe U d * muLe V (m / d)|
        ≤ ∑ d ∈ m.divisors, |muLe U d * muLe V (m / d)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ m.divisors, (1 : ℤ) := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [abs_mul]
          nlinarith [hmuLe_le U d, hmuLe_le V (m / d), abs_nonneg (muLe U d), abs_nonneg (muLe V (m / d))]
      _ = (m.divisors.card : ℤ) := by simp
  · unfold vaughanMuA
    calc |∑ d ∈ m.divisors, muLe U d|
        ≤ ∑ d ∈ m.divisors, |muLe U d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ m.divisors, (1 : ℤ) := Finset.sum_le_sum fun d _ => hmuLe_le U d
      _ = (m.divisors.card : ℤ) := by simp

theorem vaughanMuCI_eq_zero_of_gt {U V m : ℕ} (hm : U * V < m) :
    vaughanMuCI U V m = 0 := by
  unfold vaughanMuCI
  refine Finset.sum_eq_zero fun d hd => ?_
  rcases Nat.mem_divisors.1 hd with ⟨hdm, _⟩
  by_cases hdU : d ≤ U
  · have hqV : V < m / d := by
      have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdm
      by_contra hle; push Not at hle
      have : d * (m / d) ≤ U * V := Nat.mul_le_mul hdU hle; omega
    unfold muLe; simp [show ¬ m / d ≤ V by omega]
  · unfold muLe; simp [hdU]

theorem vaughanMuA_eq_zero_of_le {U c : ℕ} (hc1 : 1 < c) (hcU : c ≤ U) :
    vaughanMuA U c = 0 := by
  unfold vaughanMuA
  have heq : ∑ d ∈ c.divisors, muLe U d = ∑ d ∈ c.divisors, (ArithmeticFunction.moebius d : ℤ) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdc : d ≤ c := Nat.le_of_dvd (by omega) (Nat.mem_divisors.1 hd).1
    unfold muLe; simp [le_trans hdc hcU]
  rw [heq, sum_moebius_divisors_eq]
  simp [show c ≠ 1 by omega]

theorem vaughanMuA_one {U : ℕ} (hU : 1 ≤ U) : vaughanMuA U 1 = 1 := by
  unfold vaughanMuA muLe; simp [hU]

theorem vaughan_mu_identity {U V n : ℕ} (hU : 1 ≤ U) (hnU : U < n) (hnV : V < n) :
    (ArithmeticFunction.moebius n : ℤ) =
      -(∑ m ∈ n.divisors.filter (· ≤ U * V), vaughanMuCI U V m) -
      ∑ k ∈ n.divisors.filter (fun k => V < k ∧ U < n / k),
        vaughanMuA U (n / k) * (ArithmeticFunction.moebius k : ℤ) := by
  have hn_pos : 0 < n := by omega
  have hsplit_mu : ∀ d, (ArithmeticFunction.moebius d : ℤ) = muLe V d + muGt V d := by
    intro d; unfold muLe muGt; split_ifs <;> omega
  have hzero : ∑ k ∈ n.divisors, vaughanMuA U (n / k) * (ArithmeticFunction.moebius k : ℤ) = 0 := by
    have hswap : ∑ k ∈ n.divisors, vaughanMuA U (n / k) * (ArithmeticFunction.moebius k : ℤ) =
        ∑ d ∈ n.divisors, muLe U d * ∑ k ∈ (n / d).divisors, (ArithmeticFunction.moebius k : ℤ) := by
      unfold vaughanMuA
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro ⟨k, d⟩ h
        rcases Finset.mem_sigma.1 h with ⟨hk, hd⟩
        rcases Nat.mem_divisors.1 hk with ⟨hkn, _⟩
        rcases Nat.mem_divisors.1 hd with ⟨hdnk, _⟩
        dsimp only at hkn hdnk
        have hdn : d ∣ n := dvd_trans hdnk (Nat.div_dvd_of_dvd hkn)
        have hknd : k ∣ n / d := by
          obtain ⟨q, hq⟩ := hkn
          obtain ⟨r, hr⟩ := hdnk
          have hq_eq : n / k = q := by
            rw [hq, Nat.mul_div_cancel_left _ (Nat.pos_of_dvd_of_pos ⟨q, hq⟩ hn_pos)]
          rw [hq_eq] at hr
          have hn_eq : n = d * (k * r) := by rw [hq, hr]; ring
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn hn_pos
          rw [hn_eq, Nat.mul_div_cancel_left _ hd_pos]; exact ⟨r, rfl⟩
        exact Finset.mem_sigma.2 ⟨Nat.mem_divisors.2 ⟨hdn, hn_pos.ne'⟩,
          Nat.mem_divisors.2 ⟨hknd, (Nat.div_pos (Nat.le_of_dvd hn_pos hdn) (Nat.pos_of_dvd_of_pos hdn hn_pos)).ne'⟩⟩
      · intro ⟨k₁, d₁⟩ _ ⟨k₂, d₂⟩ _ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        rcases heq with ⟨rfl, rfl⟩; rfl
      · intro ⟨d, k⟩ h
        rcases Finset.mem_sigma.1 h with ⟨hd, hk⟩
        rcases Nat.mem_divisors.1 hd with ⟨hdn, _⟩
        rcases Nat.mem_divisors.1 hk with ⟨hknd, _⟩
        dsimp only at hdn hknd
        have hkn : k ∣ n := dvd_trans hknd (Nat.div_dvd_of_dvd hdn)
        have hdnk : d ∣ n / k := by
          obtain ⟨q, hq⟩ := hdn
          obtain ⟨r, hr⟩ := hknd
          have hq_eq : n / d = q := by
            rw [hq, Nat.mul_div_cancel_left _ (Nat.pos_of_dvd_of_pos ⟨q, hq⟩ hn_pos)]
          rw [hq_eq] at hr
          have hn_eq : n = k * (d * r) := by rw [hq, hr]; ring
          have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkn hn_pos
          rw [hn_eq, Nat.mul_div_cancel_left _ hk_pos]; exact ⟨r, rfl⟩
        exact ⟨⟨k, d⟩, Finset.mem_sigma.2 ⟨Nat.mem_divisors.2 ⟨hkn, hn_pos.ne'⟩,
          Nat.mem_divisors.2 ⟨hdnk, (Nat.div_pos (Nat.le_of_dvd hn_pos hkn) (Nat.pos_of_dvd_of_pos hkn hn_pos)).ne'⟩⟩, rfl⟩
      · intro ⟨k, d⟩ _; rfl
    rw [hswap]
    refine Finset.sum_eq_zero fun d hd => ?_
    rcases Nat.mem_divisors.1 hd with ⟨hdn, _⟩
    rw [sum_moebius_divisors_eq]
    split_ifs with h1
    · have hdn_eq : d = n := by
        have := Nat.mul_div_cancel' hdn; rw [h1, mul_one] at this; exact this
      subst hdn_eq; unfold muLe; simp [show ¬ d ≤ U by omega]
    · simp
  have hCI_eq : ∑ m ∈ n.divisors, vaughanMuCI U V m =
      ∑ k ∈ n.divisors, vaughanMuA U (n / k) * muLe V k := by
    unfold vaughanMuCI vaughanMuA
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.1 / p.2, p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨m, d⟩ h
      rcases Finset.mem_sigma.1 h with ⟨hm, hd⟩
      rcases Nat.mem_divisors.1 hm with ⟨hmn, _⟩
      rcases Nat.mem_divisors.1 hd with ⟨hdm, hm0⟩
      dsimp only at hmn hdm hm0
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdm hm_pos
      have hk_dvd_m : m / d ∣ m := Nat.div_dvd_of_dvd hdm
      have hkn : m / d ∣ n := dvd_trans hk_dvd_m hmn
      have hk_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm_pos hdm) hd_pos
      have hdnk : d ∣ n / (m / d) := by
        obtain ⟨q, hq⟩ := hmn
        have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdm
        have hn_eq : n = (m / d) * (d * q) := by calc n = m * q := hq
          _ = d * (m / d) * q := by rw [hmul]
          _ = (m / d) * (d * q) := by ring
        rw [hn_eq, Nat.mul_div_cancel_left _ hk_pos]; exact ⟨q, rfl⟩
      exact Finset.mem_sigma.2 ⟨Nat.mem_divisors.2 ⟨hkn, hn_pos.ne'⟩,
        Nat.mem_divisors.2 ⟨hdnk, (Nat.div_pos (Nat.le_of_dvd hn_pos hkn) hk_pos).ne'⟩⟩
    · intro ⟨m₁, d₁⟩ h₁ ⟨m₂, d₂⟩ h₂ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨hq, rfl⟩
      have h1 : d₁ ∣ m₁ := (Nat.mem_divisors.1 (Finset.mem_sigma.1 h₁).2).1
      have h2 : d₁ ∣ m₂ := (Nat.mem_divisors.1 (Finset.mem_sigma.1 h₂).2).1
      have hm : m₁ = m₂ := by rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, hq]
      subst hm; rfl
    · intro ⟨k, d⟩ h
      rcases Finset.mem_sigma.1 h with ⟨hk, hd⟩
      rcases Nat.mem_divisors.1 hk with ⟨hkn, _⟩
      rcases Nat.mem_divisors.1 hd with ⟨hdnk, hnk0⟩
      dsimp only at hkn hdnk hnk0
      have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkn hn_pos
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdnk (Nat.pos_of_ne_zero hnk0)
      have hdk_dvd : d * k ∣ n := by
        obtain ⟨q, hq⟩ := hdnk
        have hn_eq : n = k * (n / k) := (Nat.mul_div_cancel' hkn).symm
        rw [hn_eq, hq]; exact ⟨q, by ring⟩
      refine ⟨⟨d * k, d⟩, Finset.mem_sigma.2 ⟨Nat.mem_divisors.2 ⟨hdk_dvd, hn_pos.ne'⟩,
        Nat.mem_divisors.2 ⟨⟨k, rfl⟩, (Nat.mul_pos hd_pos hk_pos).ne'⟩⟩, ?_⟩
      ext
      · exact Nat.mul_div_cancel_left k hd_pos
      · rfl
    · intro ⟨m, d⟩ _; rfl
  have hsum_zero : ∑ m ∈ n.divisors, vaughanMuCI U V m +
      ∑ k ∈ n.divisors, vaughanMuA U (n / k) * muGt V k = 0 := by
    rw [hCI_eq, ← Finset.sum_add_distrib]
    have : ∀ k ∈ n.divisors,
        vaughanMuA U (n / k) * muLe V k + vaughanMuA U (n / k) * muGt V k =
        vaughanMuA U (n / k) * (ArithmeticFunction.moebius k : ℤ) := fun k _ => by
      rw [← mul_add, ← hsplit_mu]
    rw [Finset.sum_congr rfl this, hzero]
  have hCI_filt : ∑ m ∈ n.divisors, vaughanMuCI U V m =
      ∑ m ∈ n.divisors.filter (· ≤ U * V), vaughanMuCI U V m := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot => ?_
    simp only [Finset.mem_filter, not_and, not_le] at hnot
    exact vaughanMuCI_eq_zero_of_gt (hnot hm)
  have hn_mem : n ∈ n.divisors := Nat.mem_divisors.2 ⟨dvd_refl n, hn_pos.ne'⟩
  have hII_split : ∑ k ∈ n.divisors, vaughanMuA U (n / k) * muGt V k =
      (ArithmeticFunction.moebius n : ℤ) +
      ∑ k ∈ n.divisors.filter (fun k => V < k ∧ U < n / k),
        vaughanMuA U (n / k) * (ArithmeticFunction.moebius k : ℤ) := by
    rw [← Finset.add_sum_erase _ _ hn_mem]
    have hself : vaughanMuA U (n / n) * muGt V n = (ArithmeticFunction.moebius n : ℤ) := by
      rw [Nat.div_self hn_pos, vaughanMuA_one hU, one_mul]
      unfold muGt; simp [hnV]
    rw [hself]; congr 1
    have hsub : n.divisors.filter (fun k => V < k ∧ U < n / k) ⊆ n.divisors.erase n := by
      intro k hk
      rcases Finset.mem_filter.1 hk with ⟨hkd, _, hnkU⟩
      refine Finset.mem_erase.2 ⟨?_, hkd⟩
      intro hkn; subst hkn; rw [Nat.div_self hn_pos] at hnkU; omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rcases Finset.mem_filter.1 hk with ⟨_, hkV, _⟩
      unfold muGt; simp [hkV]
    · intro k hk hnot
      rcases Finset.mem_erase.1 hk with ⟨hne, hkd⟩
      rcases Nat.mem_divisors.1 hkd with ⟨hkn, _⟩
      simp only [Finset.mem_filter, not_and, not_lt] at hnot
      by_cases hkV : V < k
      · have hnkU : n / k ≤ U := hnot hkd hkV
        have hnk1 : 1 < n / k := by
          have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkn hn_pos
          have hk_lt : k < n := lt_of_le_of_ne (Nat.le_of_dvd hn_pos hkn) hne
          have hmul : k * (n / k) = n := Nat.mul_div_cancel' hkn
          by_contra hle; push Not at hle
          have : k * (n / k) ≤ k * 1 := Nat.mul_le_mul_left k hle; omega
        rw [vaughanMuA_eq_zero_of_le hnk1 hnkU, zero_mul]
      · unfold muGt; simp [hkV]
  rw [hCI_filt, hII_split] at hsum_zero
  linarith

#print axioms fwdDiff_eq_sum
#print axioms exists_poly_fwdDiff_eq
#print axioms exists_poly_of_fwdDiff_const
#print axioms lem_poly_jump_part2
#print axioms distInt_mul_pos_of_irrational
#print axioms thm_block_gowers_binomial_bound
#print axioms cor_irrational_sarnak_covering
#print axioms zeck_adj_fib_eq
#print axioms zeck_two_fib_eq
#print axioms lem_zeck_jump_small_k
#print axioms lem_zeck_block_guard_separation
#print axioms thm_zeck_gowers_contraction
#print axioms vaughan_mu_coeff_bounds
#print axioms vaughanMuCI_eq_zero_of_gt
#print axioms vaughanMuA_eq_zero_of_le
#print axioms vaughan_mu_identity

end DigitSums.TierCD12IrrationalZeck
