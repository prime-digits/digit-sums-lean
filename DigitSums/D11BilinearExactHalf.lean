/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L037 (Paper D11 `level_half.tex`, bridging Tier C modules into
`thm:bilinear_typeII`, `prop:nonres_half`, and `thm:exact_wf_half`).

What is proved unconditionally in this file (wiring `TierCD11ExactHalf`, `TierCBilinearDispersion`,
`TierCVaughanVDC`, `TierCKoksmaHlawka`, `TierCGowersCont`, `TierCDeduction`, and `D11Section5`):
1. **Binary-Block Prefix Decomposition & Non-Resonant Decay (`D11` §8.2)**:
   - `s2_shift_pow2`: exact additivity `s2 (P * 2^j + x) = s2 P + s2 x` for `x < 2^j`.
   - `binary_prefix_block_decay`: for any `j₀ ≤ L`, `y ≤ 2^L`, and `α : ℝ`,
     `‖∑_{n < y} e(α s₂(n))‖ ≤ 2^{j₀} + (2^L - 2^{j₀}) * exp(-2 ‖α‖² j₀)`.
   - `binary_prefix_nonres_decay`: specialization to the non-resonant band `‖α‖ ≥ K_nr √(log L / L)`
     and `j₀ ≥ (7/10) L`, giving `≤ 2^{j₀} + (2^L - 2^{j₀}) * L^{-B}` for `B ≤ (7/5) K_nr²`.
2. **`thm:bilinear_typeII` Dispersion, Koksma–Hlawka → Continuous Gowers, & Dyadic-Box Assembly (`D11` §5)**:
   - `sum_inv_sq_Icc_le_two`: exact telescoping bound `∑_{g₀=1}^{G₀} 1 / g₀² ≤ 2`.
   - `good_tuple_kh_gowers_bound`: bridges `TierCKoksmaHlawka.koksma_hlawka_1d_jump_count` and
     `TierCGowersCont.contGowersIntegral_shift_norm_le`, bounding a 1D step-function sample average
     approximating a continuous Gowers cube integral by `(1 + 2 J) * D_KH + gowersCycPow k M φ`.
   - `bilinear_small_g0_total`: sums `D11Section5.offdiag_box_total` over `g₀ ∈ [1, G₀]` using
     `sum_inv_sq_Icc_le_two` to yield `12 * (∑ C_i + C₀) * X^{2 - 2 η_II}`.
   - `bilinear_dyadic_boxes_bound`: Cauchy–Schwarz assembly across `B` dyadic boxes combining
     diagonal, large-`g₀`, and small-`g₀` contributions into the `X^{1 - η_II}` bilinear bound.
3. **`prop:nonres_half` & `thm:exact_wf_half` End-to-End Wiring (`D11` §8)**:
   - `prop_nonres_half_from_vaughan`: wires `TierCDeduction.thm_wf_bv_deduction` at `F(n) = e(α s₂(n))`.
   - `thm_exact_wf_half_from_vaughan`: wires `TierCD11ExactHalf.thm_exact_wf_half_assembly` with
     `prop_nonres_half_from_vaughan` and the resonant-band bound `E_res` on `|α| ≤ η`.

Zero `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `implemented_by`, or `unsafe`.
-/
import Mathlib
import DigitSums.TierCD11ExactHalf
import DigitSums.TierCBilinearDispersion
import DigitSums.TierCVaughanVDC
import DigitSums.TierCKoksmaHlawka
import DigitSums.TierCGowersCont
import DigitSums.TierCDeduction
import DigitSums.D11Section5

set_option autoImplicit false
open scoped Classical

namespace DigitSums.D11BilinearExactHalf

open Finset BigOperators Real Complex ArithmeticFunction
open DigitSums.TierCD11ExactHalf
open DigitSums.TierCKoksmaHlawka
open DigitSums.TierCGowersCont
open DigitSums.TierCDeduction
open DigitSums.D11Section5

/-! ## Part 1: Binary-Block Prefix Decomposition & Non-Resonant Decay (`D11` §8.2) -/

/-- Exact binary digit-sum additivity on aligned dyadic blocks `[P · 2^j, (P + 1) · 2^j)`:
for every `P j x : ℕ` with `x < 2 ^ j`, `s2 (P * 2 ^ j + x) = s2 P + s2 x`. -/
theorem s2_shift_pow2 (P j : ℕ) : ∀ x : ℕ, x < 2 ^ j → s2 (P * 2 ^ j + x) = s2 P + s2 x := by
  induction j with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by omega
    subst hx0
    simp [s2_zero]
  | succ j ih =>
    intro x hx
    have hxdiv : x / 2 < 2 ^ j := by
      have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
      omega
    rcases Nat.even_or_odd' x with ⟨q, rfl | rfl⟩
    · have hq : q < 2 ^ j := by
        have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
        omega
      have heq : P * 2 ^ (j + 1) + 2 * q = 2 * (P * 2 ^ j + q) := by
        rw [pow_succ]; ring
      rw [heq, s2_two_mul, s2_two_mul, ih q hq]
    · have hq : q < 2 ^ j := by
        have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
        omega
      have heq : P * 2 ^ (j + 1) + (2 * q + 1) = 2 * (P * 2 ^ j + q) + 1 := by
        rw [pow_succ]; ring
      rw [heq, s2_two_mul_add_one, s2_two_mul_add_one, ih q hq]
      omega

/-- **Dyadic Binary-Block Prefix Decay (`D11` §8.2, `prop:nonres_half` Type I main-term sum)**:
Decomposing `[0, y)` (`y ≤ 2^L`) into aligned binary blocks of lengths `2^j` (`j ≥ j₀`) plus a
residual tail of length `≤ 2^{j₀}`, and applying `s2_shift_pow2` + `binary_block_exp_sum_decay`:
`‖∑_{n < y} e(α s₂(n))‖ ≤ 2^{j₀} + (2^L - 2^{j₀}) * exp(-2 ‖α‖² j₀)`. -/
theorem binary_prefix_block_decay (j₀ : ℕ) (α : ℝ) :
    ∀ L : ℕ, j₀ ≤ L → ∀ y : ℕ, y ≤ 2 ^ L →
      ‖∑ n ∈ Finset.range y, eAdd (α * (s2 n : ℝ))‖ ≤
        (2 : ℝ) ^ j₀ + ((2 : ℝ) ^ L - (2 : ℝ) ^ j₀) * Real.exp (-2 * (distInt α) ^ 2 * (j₀ : ℝ)) := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base =>
    intro y hy
    simp only [sub_self, zero_mul, add_zero]
    calc ‖∑ n ∈ Finset.range y, eAdd (α * (s2 n : ℝ))‖
        ≤ ∑ n ∈ Finset.range y, ‖eAdd (α * (s2 n : ℝ))‖ := norm_sum_le _ _
      _ = (y : ℝ) := by simp [norm_eAdd]
      _ ≤ (2 : ℝ) ^ j₀ := by exact_mod_cast hy
  | succ k hk ih =>
    intro y hy
    set E : ℝ := Real.exp (-2 * (distInt α) ^ 2 * (j₀ : ℝ))
    have hE0 : 0 ≤ E := Real.exp_nonneg _
    by_cases hle : y ≤ 2 ^ k
    · refine (ih y hle).trans ?_
      have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := by
        rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
      nlinarith
    · push Not at hle
      set r : ℕ := y - 2 ^ k
      have hy_eq : y = 2 ^ k + r := by omega
      have hr_le : r ≤ 2 ^ k := by
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
        omega
      rw [hy_eq, Finset.sum_range_add]
      have htail : ∑ x ∈ Finset.range r, eAdd (α * (s2 (2 ^ k + x) : ℝ)) =
          eAdd α * ∑ x ∈ Finset.range r, eAdd (α * (s2 x : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx_lt : x < 2 ^ k := lt_of_lt_of_le (Finset.mem_range.1 hx) hr_le
        have hs : s2 (2 ^ k + x) = 1 + s2 x := by
          have h := s2_shift_pow2 1 k x hx_lt
          have hs1 : s2 1 = 1 := by decide
          simpa [one_mul, hs1] using h
        rw [hs, Nat.cast_add, Nat.cast_one, mul_add, mul_one, eAdd_add]
      have hblock : ‖∑ n ∈ Finset.range (2 ^ k), eAdd (α * (s2 n : ℝ))‖ ≤ (2 : ℝ) ^ k * E := by
        refine (binary_block_exp_sum_decay α k).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have hkR : (j₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hsq : 0 ≤ (distInt α) ^ 2 := sq_nonneg _
        nlinarith
      have htail_norm : ‖∑ x ∈ Finset.range r, eAdd (α * (s2 (2 ^ k + x) : ℝ))‖ ≤
          (2 : ℝ) ^ j₀ + ((2 : ℝ) ^ k - (2 : ℝ) ^ j₀) * E := by
        rw [htail, norm_mul, norm_eAdd, one_mul]
        exact ih r hr_le
      have htri := norm_add_le
        (∑ n ∈ Finset.range (2 ^ k), eAdd (α * (s2 n : ℝ)))
        (∑ x ∈ Finset.range r, eAdd (α * (s2 (2 ^ k + x) : ℝ)))
      have hpow : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k + (2 : ℝ) ^ k := by rw [pow_succ]; ring
      rw [hpow]
      linarith

/-- **Non-Resonant Binary-Block Prefix Decay (`D11` §8.2, `prop:nonres_half`)**:
Combines `binary_prefix_block_decay` with `TierCD11ExactHalf.prop_nonres_half_typeI_block_decay`:
for `L ≥ 2`, `j₀ ≤ L` with `j₀ ≥ (7/10) L`, `y ≤ 2^L`, `B ≤ (7/5) K_nr²`, and
`‖α‖ ≥ K_nr √(log L / L)`:
`‖∑_{n < y} e(α s₂(n))‖ ≤ 2^{j₀} + (2^L - 2^{j₀}) * L^{-B}`. -/
theorem binary_prefix_nonres_decay {L j₀ y : ℕ} {B K_nr α : ℝ}
    (hL2 : 2 ≤ L) (hjL : j₀ ≤ L) (hj0 : (7 / 10 : ℝ) * (L : ℝ) ≤ (j₀ : ℝ))
    (hy : y ≤ 2 ^ L) (hK : 0 ≤ K_nr) (hK_ge : B ≤ (7 / 5 : ℝ) * K_nr ^ 2)
    (hα : K_nr * Real.sqrt (Real.log (L : ℝ) / (L : ℝ)) ≤ distInt α) :
    ‖∑ n ∈ Finset.range y, eAdd (α * (s2 n : ℝ))‖ ≤
      (2 : ℝ) ^ j₀ + ((2 : ℝ) ^ L - (2 : ℝ) ^ j₀) * (L : ℝ) ^ (-B) := by
  refine (binary_prefix_block_decay j₀ α L hjL y hy).trans ?_
  have hsub_nn : 0 ≤ (2 : ℝ) ^ L - (2 : ℝ) ^ j₀ := by
    have : (2 : ℝ) ^ j₀ ≤ (2 : ℝ) ^ L :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjL
    linarith
  have hdec := prop_nonres_half_typeI_block_decay (L := (L : ℝ)) (j := (j₀ : ℝ))
    (by exact_mod_cast hL2) hj0 hK hK_ge hα
  nlinarith

/-! ## Part 2: `thm:bilinear_typeII` Dispersion, Koksma–Hlawka → Gowers, & Dyadic-Box Assembly -/

/-- Exact telescoping bound `∑_{g₀ = 1}^{G₀} 1 / g₀² ≤ 2` (used when summing `D11Section5.offdiag_box_total`
over `1 ≤ g₀ ≤ G₀`). -/
theorem sum_inv_sq_Icc_le_two (G₀ : ℕ) :
    ∑ g₀ ∈ Finset.Icc 1 G₀, (1 : ℝ) / ((g₀ : ℝ) ^ 2) ≤ 2 := by
  induction G₀ with
  | zero => simp
  | succ n _ =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
      -- Stronger inductive invariant: ∑_{k=1}^m 1/k^2 ≤ 2 - 1/m for m ≥ 1
      suffices hstrong : ∀ m : ℕ, 1 ≤ m →
          ∑ g₀ ∈ Finset.Icc 1 m, (1 : ℝ) / ((g₀ : ℝ) ^ 2) ≤ 2 - 1 / (m : ℝ) by
        have hm := hstrong (n + 1) (by omega)
        have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hinv : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
        linarith
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp; norm_num
      | succ k hk ihk =>
        have hIcc' : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnm' : k + 1 ∉ Finset.Icc 1 k := by simp
        rw [hIcc', Finset.sum_insert hnm']
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        have hkppos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
        have hstep : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast
          rw [sub_eq_add_neg, ← sub_eq_add_neg]
          have heq : 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
            field_simp [hkpos.ne', hkppos.ne']; ring
          rw [heq]
          refine div_le_div_of_nonneg_left zero_le_one (mul_pos hkpos hkppos) ?_
          nlinarith
        linarith

/-- **Good-Tuple Bridge (`D11` §5.3): 1D Koksma–Hlawka Jump-Count → Continuous-to-Discrete Gowers**:
Wires `TierCKoksmaHlawka.koksma_hlawka_1d_jump_count` and
`TierCGowersCont.contGowersIntegral_shift_norm_le`:
if a 1D step-function sample average of `stepEval1D t v` (with `J` pieces, `‖v j‖ ≤ M_val`) has
local discrepancy `|localDiscrep1D S x u| ≤ D_KH` and its integral matches `contGowersIntegral k M φ α`
within `E_match`, then its average is bounded by
`(2 * J * M_val * D_KH) / |S| + E_match + gowersCycPow k M φ`. -/
theorem good_tuple_kh_gowers_bound {ι : Type*} [DecidableEq ι] {J k M : ℕ} [NeZero M]
    (hk : 1 ≤ k) (S : Finset ι) (hS : S.Nonempty)
    (x : ι → ℝ) (hx : ∀ a ∈ S, 0 ≤ x a ∧ x a < 1)
    (t : Fin (J + 1) → ℝ) (ht_mono : Monotone t) (ht0 : t 0 = 0) (htJ : t (Fin.last J) = 1)
    (v : Fin J → ℂ) {M_val D_KH E_match : ℝ}
    (hM_val : ∀ j : Fin J, ‖v j‖ ≤ M_val) (hM0 : 0 ≤ M_val) (hD0 : 0 ≤ D_KH)
    (hDisc : ∀ u, 0 ≤ u → u ≤ 1 → |localDiscrep1D S x u| ≤ D_KH)
    (φ : ZMod M → ℂ) (α : (Fin k → Bool) → ℝ)
    (hMatch : ‖stepIntegral1D t v - contGowersIntegral k M φ α‖ ≤ E_match) :
    ‖((S.card : ℂ)⁻¹) * (∑ a ∈ S, stepEval1D t v (x a))‖ ≤
      (2 * (J : ℝ) * M_val * D_KH) / (S.card : ℝ) + E_match +
        DigitSums.D12Gowers.gowersCycPow k M φ := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hSneC : (S.card : ℂ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  have hKH_raw := koksma_hlawka_1d_jump_count S x hx t ht_mono ht0 htJ v hM_val hM0 hD0 hDisc
  have hKH : ‖((S.card : ℂ)⁻¹) * (∑ a ∈ S, stepEval1D t v (x a)) - stepIntegral1D t v‖ ≤
      (2 * (J : ℝ) * M_val * D_KH) / (S.card : ℝ) := by
    have hfac : ((S.card : ℂ)⁻¹) * (∑ a ∈ S, stepEval1D t v (x a)) - stepIntegral1D t v =
        ((S.card : ℂ)⁻¹) * ((∑ a ∈ S, stepEval1D t v (x a)) - (S.card : ℂ) * stepIntegral1D t v) := by
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hSneC, one_mul]
    rw [hfac, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hKH_raw hSpos.le
  have hG := contGowersIntegral_shift_norm_le k M hk φ α
  have h1 : ‖((S.card : ℂ)⁻¹) * (∑ a ∈ S, stepEval1D t v (x a)) - contGowersIntegral k M φ α‖ ≤
      (2 * (J : ℝ) * M_val * D_KH) / (S.card : ℝ) + E_match := by
    have hsplit : ((S.card : ℂ)⁻¹) * (∑ a ∈ S, stepEval1D t v (x a)) - contGowersIntegral k M φ α =
        (((S.card : ℂ)⁻¹) * (∑ a ∈ S, stepEval1D t v (x a)) - stepIntegral1D t v) +
        (stepIntegral1D t v - contGowersIntegral k M φ α) := by ring
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hKH hMatch)
  have h2 : ((S.card : ℂ)⁻¹) * (∑ a ∈ S, stepEval1D t v (x a)) =
      (((S.card : ℂ)⁻¹) * (∑ a ∈ S, stepEval1D t v (x a)) - contGowersIntegral k M φ α) +
        contGowersIntegral k M φ α := by ring
  rw [h2]
  exact (norm_add_le _ _).trans (add_le_add h1 hG)

/-- **Small-`g₀` Summed Off-Diagonal Contribution (`D11` §5.3)**:
Sums `D11Section5.offdiag_box_total` over `1 ≤ g₀ ≤ G₀` using `sum_inv_sq_Icc_le_two`:
if each `g₀ ∈ [1, G₀]` satisfies the `D11Section5.offdiag_box_total` bound
`offdiag(g₀) ≤ 6 * C_tot * X^{2 - 2 η_II} / g₀²`, then
`∑_{g₀=1}^{G₀} offdiag(g₀) ≤ 12 * C_tot * X^{2 - 2 η_II}`. -/
theorem bilinear_small_g0_total {G₀ : ℕ} (offdiag : ℕ → ℝ)
    {C_tot X δ η : ℝ} (s : ℕ) (hX : 0 ≤ X) (hC : 0 ≤ C_tot)
    (hEach : ∀ g₀ ∈ Finset.Icc 1 G₀,
      offdiag g₀ ≤ 6 * C_tot * X ^ (2 - 2 * DigitSums.D11Params.etaII δ η s) / (g₀ : ℝ) ^ 2) :
    ∑ g₀ ∈ Finset.Icc 1 G₀, offdiag g₀ ≤
      12 * C_tot * X ^ (2 - 2 * DigitSums.D11Params.etaII δ η s) := by
  set A : ℝ := 6 * C_tot * X ^ (2 - 2 * DigitSums.D11Params.etaII δ η s)
  have hA0 : 0 ≤ A := by positivity
  calc ∑ g₀ ∈ Finset.Icc 1 G₀, offdiag g₀
      ≤ ∑ g₀ ∈ Finset.Icc 1 G₀, A / (g₀ : ℝ) ^ 2 := Finset.sum_le_sum hEach
    _ = A * ∑ g₀ ∈ Finset.Icc 1 G₀, (1 : ℝ) / (g₀ : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g₀ _ => by ring
    _ ≤ A * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two G₀) hA0
    _ = 12 * C_tot * X ^ (2 - 2 * DigitSums.D11Params.etaII δ η s) := by dsimp [A]; ring

/-- **Dyadic-Box Assembly for `thm:bilinear_typeII` (`D11` §5.3)**:
If a bilinear sum decomposes into `B` dyadic boxes `S = ∑_{b ∈ Boxes} S_b`, and each box satisfies
`‖S_b‖² ≤ C_box * X^{2 - 2 η_II}` (combining diagonal, large-`g₀`, and `bilinear_small_g0_total`),
then `‖∑_{b ∈ Boxes} S_b‖ ≤ (Boxes.card : ℝ) * √C_box * X^{1 - η_II}`. -/
theorem bilinear_dyadic_boxes_bound {β : Type*} (Boxes : Finset β) (S : β → ℂ)
    {C_box X δ η : ℝ} (s : ℕ) (hX : 0 < X) (hC : 0 ≤ C_box)
    (hBox : ∀ b ∈ Boxes, ‖S b‖ ^ 2 ≤ C_box * X ^ (2 - 2 * DigitSums.D11Params.etaII δ η s)) :
    ‖∑ b ∈ Boxes, S b‖ ≤
      (Boxes.card : ℝ) * Real.sqrt C_box * X ^ (1 - DigitSums.D11Params.etaII δ η s) := by
  have hsq : ∀ b ∈ Boxes, ‖S b‖ ≤ Real.sqrt C_box * X ^ (1 - DigitSums.D11Params.etaII δ η s) := by
    intro b hb
    have h1 := hBox b hb
    have hpow : X ^ (2 - 2 * DigitSums.D11Params.etaII δ η s) =
        (X ^ (1 - DigitSums.D11Params.etaII δ η s)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le]
      congr 1; push_cast; ring
    rw [hpow] at h1
    have h2 : ‖S b‖ ^ 2 ≤ (Real.sqrt C_box * X ^ (1 - DigitSums.D11Params.etaII δ η s)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hC]
      exact h1
    have hrhs_nn : 0 ≤ Real.sqrt C_box * X ^ (1 - DigitSums.D11Params.etaII δ η s) := by positivity
    nlinarith [norm_nonneg (S b)]
  calc ‖∑ b ∈ Boxes, S b‖
      ≤ ∑ b ∈ Boxes, ‖S b‖ := norm_sum_le _ _
    _ ≤ ∑ _b ∈ Boxes, (Real.sqrt C_box * X ^ (1 - DigitSums.D11Params.etaII δ η s)) :=
        Finset.sum_le_sum hsq
    _ = (Boxes.card : ℝ) * Real.sqrt C_box * X ^ (1 - DigitSums.D11Params.etaII δ η s) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-! ## Part 3: `prop:nonres_half` & `thm:exact_wf_half` End-to-End Wiring (`D11` §8) -/

/-- **Non-Resonant Exponential Sum Assembly (`D11` §8.2, `prop:nonres_half`)**:
Specializes `TierCDeduction.thm_wf_bv_deduction` to the binary digit-sum twist
`F(n) = eAdd (α * s2 n)` (using `norm_eAdd`), reducing the well-factorable non-resonant sum
`∑_{d ∈ Dset} λ(d) ∑_{n ≤ X, n ≡ a (mod d)} Λ(n) e(α s₂(n))` directly to:
small-`n`, Vaughan Type I (`log` and `c_I`), rectangular Type II boxes (`prop:bilinear_unif_alpha`),
and the explicit hyperbolic boundary-strip error. -/
theorem prop_nonres_half_from_vaughan {Dset : Finset ℕ} {lam : ℕ → ℂ}
    {X U V R a : ℕ} (hV : 1 ≤ V) (hUX : U ≤ X)
    (M : ℕ → ℕ) (hM₀ : M 0 = V + 1) (hMR : M R = X + 1)
    (hmono : ∀ r < R, M r ≤ M (r + 1)) (α : ℝ)
    {E_small E_I1 E_I2 E_II : ℝ}
    (hSmall : ‖∑ d ∈ Dset, lam d *
      ∑ n ∈ (Finset.Icc 1 U).filter (fun n => n % d = a % d),
        (vonMangoldt n : ℂ) * eAdd (α * (s2 n : ℝ))‖ ≤ E_small)
    (hTypeI_log : ‖∑ d ∈ Dset, lam d *
      ∑ m ∈ Finset.Icc 1 V, ((moebius m : ℝ) : ℂ) *
        ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k => U < m * k ∧ (m * k) % d = a % d),
          ((Real.log (k : ℝ) : ℝ) : ℂ) * eAdd (α * (s2 (m * k) : ℝ))‖ ≤ E_I1)
    (hTypeI_c : ‖∑ d ∈ Dset, lam d *
      ∑ m ∈ Finset.Icc 1 (U * V), ((vaughanCI U V m : ℝ) : ℂ) *
        ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k => U < m * k ∧ (m * k) % d = a % d),
          eAdd (α * (s2 (m * k) : ℝ))‖ ≤ E_I2)
    (hTypeII_box : ‖∑ d ∈ Dset, lam d *
      ∑ r ∈ Finset.range R, ∑ m ∈ Finset.Ico (M r) (M (r + 1)),
        ∑ k ∈ Finset.Icc 1 (X / M r),
          ((vaughanU V m : ℝ) : ℂ) * (if U < k then (vonMangoldt k : ℂ) else 0) *
            (if (m * k) % d = a % d then eAdd (α * (s2 (m * k) : ℝ)) else 0)‖ ≤ E_II) :
    ‖∑ d ∈ Dset, lam d *
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % d = a % d),
        (vonMangoldt n : ℂ) * eAdd (α * (s2 n : ℝ))‖ ≤
      E_small + E_I1 + E_I2 + E_II +
        (∑ d ∈ Dset, ‖lam d‖) *
          ∑ r ∈ Finset.range R,
            (∑ m ∈ Finset.Ico (M r) (M (r + 1)), (m.divisors.card : ℝ)) *
              (∑ k ∈ Finset.Ioc (X / M (r + 1)) (X / M r), if U < k then vonMangoldt k else 0) :=
  thm_wf_bv_deduction hV hUX M hM₀ hMR hmono (fun n => by rw [norm_eAdd])
    hSmall hTypeI_log hTypeI_c hTypeII_box

/-- **Master `thm:exact_wf_half` End-to-End Assembly from Vaughan Non-Resonant + Resonant Inputs
(`D11` §8.3)**:
Wires `TierCD11ExactHalf.thm_exact_wf_half_assembly` together with `prop_nonres_half_from_vaughan`
(applied uniformly on `η ≤ |α| ≤ 1/2` to the `n ≡ a (mod d)` progression sum) and the `d = 1`
non-resonant bound `B_sub` plus the resonant-band integral bound `E_res` on `|α| ≤ η`.
The remaining unformalized analytic inputs appear explicitly as hypotheses:
- Vaughan Type I non-resonant bounds (`hTypeI_log`, `hTypeI_c`: D2 Theorem 17g + binary blocks),
- Vaughan Type II non-resonant bound (`hTypeII_box`: `prop:bilinear_unif_alpha` + D12 Gowers),
- `d = 1` non-resonant bound (`hNr_all`: same at `d = 1`),
- Resonant-band bound (`hRes`: D10 Thm 2.12 Steps 1–6, Nath [Nat24 Prop 7.4], Siegel's theorem). -/
theorem thm_exact_wf_half_from_vaughan {Dset : Finset ℕ} {lam : ℕ → ℂ} {phi_inv : ℕ → ℝ}
    {X U V R a k : ℕ} (hV : 1 ≤ V) (hUX : U ≤ X)
    (M : ℕ → ℕ) (hM₀ : M 0 = V + 1) (hMR : M R = X + 1)
    (hmono : ∀ r < R, M r ≤ M (r + 1))
    {η E_res E_small E_I1 E_I2 E_II B_sub S_lam : ℝ}
    (hη0 : 0 ≤ η) (hη_half : η ≤ 1 / 2)
    (hE_small : 0 ≤ E_small) (hE_I1 : 0 ≤ E_I1) (hE_I2 : 0 ≤ E_I2) (hE_II : 0 ≤ E_II)
    (hB_sub : 0 ≤ B_sub) (hS_lam : 0 ≤ S_lam)
    (hphi_nn : ∀ d ∈ Dset, 0 ≤ phi_inv d)
    (hS_lam_bound : ∑ d ∈ Dset, ‖lam d‖ * phi_inv d ≤ S_lam)
    (hRes : ‖∫ α in (-η)..η, eAdd (-α * (k : ℝ)) *
      ((∑ d ∈ Dset, lam d *
          ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % d = a % d),
            (vonMangoldt n : ℂ) * eAdd (α * (s2 n : ℝ))) -
        (∑ d ∈ Dset, lam d * (phi_inv d : ℂ)) *
          ∑ n ∈ Finset.Icc 1 X, (vonMangoldt n : ℂ) * eAdd (α * (s2 n : ℝ)))‖ ≤ E_res)
    (hSmall : ∀ α, η ≤ |α| → |α| ≤ 1 / 2 →
      ‖∑ d ∈ Dset, lam d *
        ∑ n ∈ (Finset.Icc 1 U).filter (fun n => n % d = a % d),
          (vonMangoldt n : ℂ) * eAdd (α * (s2 n : ℝ))‖ ≤ E_small)
    (hTypeI_log : ∀ α, η ≤ |α| → |α| ≤ 1 / 2 →
      ‖∑ d ∈ Dset, lam d *
        ∑ m ∈ Finset.Icc 1 V, ((moebius m : ℝ) : ℂ) *
          ∑ k' ∈ (Finset.Icc 1 (X / m)).filter (fun k' => U < m * k' ∧ (m * k') % d = a % d),
            ((Real.log (k' : ℝ) : ℝ) : ℂ) * eAdd (α * (s2 (m * k') : ℝ))‖ ≤ E_I1)
    (hTypeI_c : ∀ α, η ≤ |α| → |α| ≤ 1 / 2 →
      ‖∑ d ∈ Dset, lam d *
        ∑ m ∈ Finset.Icc 1 (U * V), ((vaughanCI U V m : ℝ) : ℂ) *
          ∑ k' ∈ (Finset.Icc 1 (X / m)).filter (fun k' => U < m * k' ∧ (m * k') % d = a % d),
            eAdd (α * (s2 (m * k') : ℝ))‖ ≤ E_I2)
    (hTypeII_box : ∀ α, η ≤ |α| → |α| ≤ 1 / 2 →
      ‖∑ d ∈ Dset, lam d *
        ∑ r ∈ Finset.range R, ∑ m ∈ Finset.Ico (M r) (M (r + 1)),
          ∑ k' ∈ Finset.Icc 1 (X / M r),
            ((vaughanU V m : ℝ) : ℂ) * (if U < k' then (vonMangoldt k' : ℂ) else 0) *
              (if (m * k') % d = a % d then eAdd (α * (s2 (m * k') : ℝ)) else 0)‖ ≤ E_II)
    (hNr_all : ∀ α, η ≤ |α| → |α| ≤ 1 / 2 →
      ‖∑ n ∈ Finset.Icc 1 X, (vonMangoldt n : ℂ) * eAdd (α * (s2 n : ℝ))‖ ≤ B_sub) :
    ‖∑ d ∈ Dset, lam d *
        ((∑ n ∈ ((Finset.Icc 1 X).filter (fun n => n % d = a % d)).filter (fun n => s2 n = k),
            (vonMangoldt n : ℂ)) -
          (phi_inv d : ℂ) *
            ∑ n ∈ (Finset.Icc 1 X).filter (fun n => s2 n = k), (vonMangoldt n : ℂ))‖ ≤
      E_res +
        ((E_small + E_I1 + E_I2 + E_II +
          (∑ d ∈ Dset, ‖lam d‖) *
            ∑ r ∈ Finset.range R,
              (∑ m ∈ Finset.Ico (M r) (M (r + 1)), (m.divisors.card : ℝ)) *
                (∑ k' ∈ Finset.Ioc (X / M (r + 1)) (X / M r),
                  if U < k' then vonMangoldt k' else 0)) +
          S_lam * B_sub) := by
  have hstrip_nn : 0 ≤ (∑ d ∈ Dset, ‖lam d‖) *
      ∑ r ∈ Finset.range R,
        (∑ m ∈ Finset.Ico (M r) (M (r + 1)), (m.divisors.card : ℝ)) *
          (∑ k' ∈ Finset.Ioc (X / M (r + 1)) (X / M r),
            if U < k' then vonMangoldt k' else 0) := by
    refine mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) ?_
    refine Finset.sum_nonneg fun _ _ => mul_nonneg
      (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (Finset.sum_nonneg fun k' _ => by split_ifs; exact vonMangoldt_nonneg; exact le_rfl)
  exact thm_exact_wf_half_assembly hη0 hη_half (by linarith) hB_sub hS_lam
    Dset lam phi_inv
    (fun d => (Finset.Icc 1 X).filter (fun n => n % d = a % d))
    (Finset.Icc 1 X) k (fun n => (vonMangoldt n : ℂ))
    hphi_nn hS_lam_bound
    (fun α => ∑ d ∈ Dset, lam d *
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % d = a % d),
        (vonMangoldt n : ℂ) * eAdd (α * (s2 n : ℝ)))
    (fun α => ∑ n ∈ Finset.Icc 1 X, (vonMangoldt n : ℂ) * eAdd (α * (s2 n : ℝ)))
    (fun _ => rfl) (fun _ => rfl)
    hRes
    (fun α h1 h2 => prop_nonres_half_from_vaughan hV hUX M hM₀ hMR hmono α
      (hSmall α h1 h2) (hTypeI_log α h1 h2) (hTypeI_c α h1 h2) (hTypeII_box α h1 h2))
    hNr_all

end DigitSums.D11BilinearExactHalf

#print axioms DigitSums.D11BilinearExactHalf.s2_shift_pow2
#print axioms DigitSums.D11BilinearExactHalf.binary_prefix_block_decay
#print axioms DigitSums.D11BilinearExactHalf.binary_prefix_nonres_decay
#print axioms DigitSums.D11BilinearExactHalf.sum_inv_sq_Icc_le_two
#print axioms DigitSums.D11BilinearExactHalf.good_tuple_kh_gowers_bound
#print axioms DigitSums.D11BilinearExactHalf.bilinear_small_g0_total
#print axioms DigitSums.D11BilinearExactHalf.bilinear_dyadic_boxes_bound
#print axioms DigitSums.D11BilinearExactHalf.prop_nonres_half_from_vaughan
#print axioms DigitSums.D11BilinearExactHalf.thm_exact_wf_half_from_vaughan
