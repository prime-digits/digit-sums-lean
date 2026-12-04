import Mathlib
import DigitSums.D8Windows7
import DigitSums.D8Sec8Row4
import DigitSums.UstarBlock
import DigitSums.D8DivMoments

/-!
# Paper D8 Section 8 — Explicit Row 2 (`prop:f26v2-row2`)

Formalizes Row 2 (`cor:wg15-WS`, `thm:wg15-W5`, `thm:wg15-W14` at `A = 1`) unconditionally
at the explicit threshold `ln L ≥ 2.30 × 10⁸` (with zero existential `∃ L₀` and zero hypotheses):
* `propW_11`: explicit constant `C = 11` in Proposition W (`D8Windows6.step1` + `assemble` +
  `D8Windows7.epsTBound`).
* `prop_f26v2_row2_explicit`: for every `L` with `ln L ≥ 2.30 × 10⁸` and every `n ∈ [2^{L-1}, 2^L)`
  satisfying `Row2 n L`, `∀ δ : ℝ, |δ| ≤ 0.04 → ‖Sn n (1/2 + δ)‖ ≤ n / L`.
-/

set_option autoImplicit false

namespace DigitSums.D8Sec8Row2

open Finset BigOperators ArithmeticFunction ComplexConjugate ClassicalIneq
open DigitSums.D8Interfaces DigitSums.D8Analytic DigitSums.D8Coverage
open DigitSums.D8Windows DigitSums.D8Windows2 DigitSums.D8Windows3 DigitSums.D8Windows5
open DigitSums.D8Windows6 DigitSums.D8Windows7

/-! ## Part 1: Explicit Proposition W with constant `C = 11` -/

private theorem propW_11 :
    ∀ L n : ℕ, InRange n L → ∀ α : ℝ, |α - 1 / 2| ≤ 0.04 →
      ∀ μo μi σ ρ : ℕ, 1 ≤ μo → 1 ≤ μi → PCond L μo μi σ ρ →
      ∀ a b : ℕ → ℂ, (∀ u, ‖a u‖ ≤ Real.log ((n : ℝ) - 1) * tau u) →
        (∀ v, ‖b v‖ ≤ Real.log ((n : ℝ) - 1) * tau v) → ∀ o < 8,
        ‖∑ u ∈ Ioc (2 ^ (μo - 1)) (2 ^ μo), ∑ v ∈ Ioc (2 ^ (μi - 1)) (2 ^ μi),
            if u * v ≤ n - 1 then a u * b v * fNQ n L α (u * v) else 0‖ ≤
          11 * (2 : ℝ) ^ (μo - 1) * (2 : ℝ) ^ (μi - 1) * (L : ℝ) ^ (7.25 : ℝ) *
            ((1 - (2 : ℝ)⁻¹ ^ 24) ^ ((Gcount n σ ρ o : ℝ) / 4) + (2 : ℝ) ^ (-(ρ : ℝ) / 8)) := by
  intro L n hn α hα μo μi σ ρ hμo hμi hP a b ha hb o ho
  have hW := D8Windows7.epsTBound L n hn α hα μo μi σ ρ hμo hμi hP o ho
  obtain ⟨⟨hP1a, hP1b⟩, _, _, ⟨hρ, _, _⟩⟩ := hP
  set U := 2 ^ (μo - 1) with hUdef
  set V := 2 ^ (μi - 1) with hVdef
  have hU2 : 2 ^ μo = 2 * U := by rw [hUdef, ← pow_succ']; congr 1; omega
  have hV2 : 2 ^ μi = 2 * V := by rw [hVdef, ← pow_succ']; congr 1; omega
  have hL51 : 51 ≤ L := by omega
  set F := fNQ n L α with hFdef
  have hS : (∑ u ∈ Ioc (2 ^ (μo - 1)) (2 ^ μo), ∑ v ∈ Ioc (2 ^ (μi - 1)) (2 ^ μi),
      if u * v ≤ n - 1 then a u * b v * F (u * v) else 0) = Sbox U V (n - 1) a b F := by
    rw [hU2, hV2]; rfl
  rw [hS]
  set q : ℝ := 1 - (2 : ℝ)⁻¹ ^ 24 with hq
  have hq0 : 0 ≤ q := by rw [hq]; norm_num
  set G := Gcount n σ ρ o
  set P : ℝ := q ^ ((G : ℝ) / 4) with hPdef
  set Q : ℝ := (2 : ℝ) ^ (-(ρ : ℝ) / 8) with hQdef
  set Y : ℝ := (L : ℝ) ^ (7.25 : ℝ) with hYdef
  have hP0 : 0 ≤ P := Real.rpow_nonneg hq0 _
  have hQ0 : 0 ≤ Q := Real.rpow_nonneg (by norm_num) _
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hUr : (0 : ℝ) < U := by positivity
  have hVr : (0 : ℝ) < V := by positivity
  have hRHS0 : 0 ≤ 11 * (2 : ℝ) ^ (μo - 1) * (2 : ℝ) ^ (μi - 1) * (L : ℝ) ^ (7.25 : ℝ) * (P + Q) := by positivity
  by_cases hbig : L + 2 ≤ μo + μi
  · have h0 : Sbox U V (n - 1) a b F = 0 := by
      unfold Sbox
      apply sum_eq_zero; intro u hu; apply sum_eq_zero; intro v hv
      rw [if_neg]
      simp only [mem_Ioc] at hu hv
      have h1 : U * V < u * v := Nat.mul_lt_mul'' hu.1 hv.1
      have h2 : U * V = 2 ^ (μo + μi - 2) := by rw [hUdef, hVdef, ← pow_add]; congr 1; omega
      have h3 : 2 ^ L ≤ 2 ^ (μo + μi - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h4 := hn.2; omega
    rw [h0, norm_zero]; exact hRHS0
  push_neg at hbig
  have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : 2 ^ 50 ≤ n := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hn.1
    have : (2 : ℝ) ^ 50 ≤ n := by exact_mod_cast this
    linarith
  set lx := Real.log ((n : ℝ) - 1) with hlx
  have hlx0 : 0 ≤ lx := Real.log_nonneg hn1
  have hlxL : lx ≤ L := by
    have h1 : (n : ℝ) - 1 ≤ (2 : ℝ) ^ L := by
      have : (n : ℝ) < 2 ^ L := by exact_mod_cast hn.2
      linarith
    have h2 : lx ≤ Real.log ((2 : ℝ) ^ L) := Real.log_le_log (by linarith) h1
    rw [Real.log_pow] at h2
    have : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    nlinarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
  have ha2 : ∀ u, ‖a u‖ ^ 2 ≤ lx ^ 2 * (tau u : ℝ) ^ 2 := fun u => by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (ha u) 2
  have hb2 : ∀ v, ‖b v‖ ^ 2 ≤ lx ^ 2 * (tau v : ℝ) ^ 2 := fun v => by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hb v) 2
  have hb4 : ∀ v, ‖b v‖ ^ 4 ≤ lx ^ 4 * (tau v : ℝ) ^ 4 := fun v => by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hb v) 4
  have hsubU : Ioc U (2 * U) ⊆ Ioc 0 (2 ^ μo) := by rw [hU2]; intro u hu; simp only [mem_Ioc] at hu ⊢; omega
  have hsubV : Ioc V (2 * V) ⊆ Ioc 0 (2 ^ μi) := by rw [hV2]; intro u hu; simp only [mem_Ioc] at hu ⊢; omega
  have hXU : (1 : ℝ) ≤ ((2 ^ μo : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hXV : (1 : ℝ) ≤ ((2 ^ μi : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hL3 : (3 : ℝ) ≤ L := by exact_mod_cast (show 3 ≤ L by omega)
  have hL15 : (15 : ℝ) ≤ L := by exact_mod_cast (show 15 ≤ L by omega)
  have hA : ∑ u ∈ Ioc U (2 * U), ‖a u‖ ^ 2 ≤ 3 * U * (L : ℝ) ^ 5 := by
    have h1 := sum_tau_pow_le 2 _ _ hsubU
    have h2 := D8DivMoments.sum_tau_sq_le hXU
    have h3 := log_two_pow_add_le (μ := μo) (L := L) 3 (by omega) hL3
    have h4 : (Real.log ((2 ^ μo : ℕ) : ℝ) + 3) ^ 3 ≤ (2 * (L : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) h3 3
    have hc : ((2 ^ μo : ℕ) : ℝ) = 2 * U := by rw [hU2]; push_cast; ring
    calc _ ≤ ∑ u ∈ Ioc U (2 * U), lx ^ 2 * (tau u : ℝ) ^ 2 := sum_le_sum (fun u _ => ha2 u)
      _ = lx ^ 2 * ∑ u ∈ Ioc U (2 * U), (tau u : ℝ) ^ 2 := by rw [mul_sum]
      _ ≤ (L : ℝ) ^ 2 * ((1 / 6) * (2 * U) * (2 * (L : ℝ)) ^ 3) := by
          apply mul_le_mul (pow_le_pow_left₀ hlx0 hlxL 2) _ (sum_nonneg (fun _ _ => by positivity)) (by positivity)
          refine h1.trans (h2.trans ?_)
          calc _ ≤ 1 / 6 * ((2 ^ μo : ℕ) : ℝ) * (2 * (L : ℝ)) ^ 3 := mul_le_mul_of_nonneg_left h4 (by positivity)
            _ = _ := by rw [hc]
      _ ≤ 3 * U * (L : ℝ) ^ 5 := by nlinarith [pow_pos (show (0 : ℝ) < L by linarith) 5]
  have hB2 : ∑ v ∈ Ioc V (2 * V), ‖b v‖ ^ 2 ≤ 3 * V * (L : ℝ) ^ 5 := by
    have h1 := sum_tau_pow_le 2 _ _ hsubV
    have h2 := D8DivMoments.sum_tau_sq_le hXV
    have h3 := log_two_pow_add_le (μ := μi) (L := L) 3 (by omega) hL3
    have h4 : (Real.log ((2 ^ μi : ℕ) : ℝ) + 3) ^ 3 ≤ (2 * (L : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) h3 3
    have hc : ((2 ^ μi : ℕ) : ℝ) = 2 * V := by rw [hV2]; push_cast; ring
    calc _ ≤ ∑ v ∈ Ioc V (2 * V), lx ^ 2 * (tau v : ℝ) ^ 2 := sum_le_sum (fun v _ => hb2 v)
      _ = lx ^ 2 * ∑ v ∈ Ioc V (2 * V), (tau v : ℝ) ^ 2 := by rw [mul_sum]
      _ ≤ (L : ℝ) ^ 2 * ((1 / 6) * (2 * V) * (2 * (L : ℝ)) ^ 3) := by
          apply mul_le_mul (pow_le_pow_left₀ hlx0 hlxL 2) _ (sum_nonneg (fun _ _ => by positivity)) (by positivity)
          refine h1.trans (h2.trans ?_)
          calc _ ≤ 1 / 6 * ((2 ^ μi : ℕ) : ℝ) * (2 * (L : ℝ)) ^ 3 := mul_le_mul_of_nonneg_left h4 (by positivity)
            _ = _ := by rw [hc]
      _ ≤ 3 * V * (L : ℝ) ^ 5 := by nlinarith [pow_pos (show (0 : ℝ) < L by linarith) 5]
  have hB4 : ∑ v ∈ Ioc V (2 * V), ‖b v‖ ^ 4 ≤ V * (L : ℝ) ^ 19 := by
    have h1 := sum_tau_pow_le 4 _ _ hsubV
    have h2 := D8DivMoments.sum_tau_pow_four_le hXV
    have h3 := log_two_pow_add_le (μ := μi) (L := L) 15 (by omega) hL15
    have h4 : (Real.log ((2 ^ μi : ℕ) : ℝ) + 15) ^ 15 ≤ (2 * (L : ℝ)) ^ 15 := pow_le_pow_left₀ (by positivity) h3 15
    have hc : ((2 ^ μi : ℕ) : ℝ) = 2 * V := by rw [hV2]; push_cast; ring
    have hf : (2 : ℝ) ^ 16 ≤ ((15 : ℕ).factorial : ℝ) := by norm_num [Nat.factorial]
    have hfp : (0 : ℝ) < ((15 : ℕ).factorial : ℝ) := by positivity
    calc _ ≤ ∑ v ∈ Ioc V (2 * V), lx ^ 4 * (tau v : ℝ) ^ 4 := sum_le_sum (fun v _ => hb4 v)
      _ = lx ^ 4 * ∑ v ∈ Ioc V (2 * V), (tau v : ℝ) ^ 4 := by rw [mul_sum]
      _ ≤ (L : ℝ) ^ 4 * ((1 / ((15 : ℕ).factorial : ℝ)) * (2 * V) * (2 * (L : ℝ)) ^ 15) := by
          apply mul_le_mul (pow_le_pow_left₀ hlx0 hlxL 4) _ (sum_nonneg (fun _ _ => by positivity)) (by positivity)
          refine h1.trans (h2.trans ?_)
          calc _ ≤ 1 / ((15 : ℕ).factorial : ℝ) * ((2 ^ μi : ℕ) : ℝ) * (2 * (L : ℝ)) ^ 15 :=
                mul_le_mul_of_nonneg_left h4 (by positivity)
            _ = _ := by rw [hc]
      _ = (2 : ℝ) ^ 16 / ((15 : ℕ).factorial : ℝ) * (V * (L : ℝ) ^ 19) := by ring
      _ ≤ 1 * (V * (L : ℝ) ^ 19) := by apply mul_le_mul_of_nonneg_right _ (by positivity); rw [div_le_one hfp]; exact hf
      _ = _ := one_mul _
  set ε : ℝ := 32 * q ^ G + 6 * (2 : ℝ) ^ (-(ρ : ℝ) / 2) with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have hP4 : P ^ 4 = q ^ G := by
    have := rpow_pow_eq (t := (G : ℝ) / 4) hq0 4
    rw [show (G : ℝ) / 4 * ((4 : ℕ) : ℝ) = (G : ℕ) by push_cast; ring, Real.rpow_natCast] at this; exact this
  have hQ4 : Q ^ 4 = (2 : ℝ) ^ (-(ρ : ℝ) / 2) := by
    have := rpow_pow_eq (q := 2) (t := -(ρ : ℝ) / 8) (by norm_num) 4
    rw [show -(ρ : ℝ) / 8 * ((4 : ℕ) : ℝ) = -(ρ : ℝ) / 2 by push_cast; ring] at this; exact this
  have hQ2 : Q ^ 2 = (2 : ℝ) ^ (-(ρ : ℝ) / 4) := by
    have := rpow_pow_eq (q := 2) (t := -(ρ : ℝ) / 8) (by norm_num) 2
    rw [show -(ρ : ℝ) / 8 * ((2 : ℕ) : ℝ) = -(ρ : ℝ) / 4 by push_cast; ring] at this; exact this
  set Z : ℝ := (P + Q) ^ 2 with hZdef
  have hεZ : Real.sqrt ε ≤ 6 * Z := by
    rw [Real.sqrt_le_left (by positivity), hεdef, ← hP4, ← hQ4, hZdef]
    have e : (P + Q) ^ 4 = P ^ 4 + Q ^ 4 + (4 * P ^ 3 * Q + 6 * P ^ 2 * Q ^ 2 + 4 * P * Q ^ 3) := by ring
    have h1 : 0 ≤ 4 * P ^ 3 * Q + 6 * P ^ 2 * Q ^ 2 + 4 * P * Q ^ 3 := by positivity
    have e2 : (6 * (P + Q) ^ 2) ^ 2 = 36 * (P + Q) ^ 4 := by ring
    rw [e2, e]; linarith [pow_nonneg hP0 4, pow_nonneg hQ0 4]
  have hRZ : 1 / ((2 : ℝ) ^ ρ) ≤ Z := by
    have h1 : 1 / ((2 : ℝ) ^ ρ) = (2 : ℝ) ^ (-(ρ : ℝ)) := by rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
    have h2 : (2 : ℝ) ^ (-(ρ : ℝ)) ≤ (2 : ℝ) ^ (-(ρ : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) ρ])
    rw [h1, hZdef]; refine h2.trans (le_of_eq_of_le hQ2.symm (pow_le_pow_left₀ hQ0 (by linarith) 2))
  have hY2 : Y ^ 2 = (L : ℝ) ^ 5 * Real.sqrt ((L : ℝ) ^ 19) := rpow_sq_725 (by linarith)
  have h1 := step1 U V (n - 1) (2 ^ (σ - μo)) (2 ^ ρ) a b F (fun y => by rw [hFdef, fNQ_eq_f, norm_f])
    Nat.one_le_two_pow (by calc 2 ^ (σ - μo) * 2 ^ ρ = 2 ^ (σ - μo + ρ) := by rw [pow_add]
                              _ ≤ 2 ^ (μi - 1) := Nat.pow_le_pow_right (by norm_num) (by omega))
  have hWr : ∑ r ∈ Ico 1 (2 ^ ρ), ∑ v ∈ Ioc V (2 * V), ‖Tcorr U (n - 1) (2 ^ (σ - μo)) F r v‖ ^ 2 ≤
      2 * ((2 ^ ρ : ℕ) : ℝ) * (V : ℝ) * (U : ℝ) ^ 2 * ε := by
    refine hW.trans (le_of_eq ?_); rw [hUdef, hVdef]; push_cast; ring
  have hfin := assemble (S := ‖Sbox U V (n - 1) a b F‖ ^ 2)
    (A2 := ∑ u ∈ Ioc U (2 * U), ‖a u‖ ^ 2) (B2 := ∑ v ∈ Ioc V (2 * V), ‖b v‖ ^ 2)
    (B4 := ∑ v ∈ Ioc V (2 * V), ‖b v‖ ^ 4)
    (SW := ∑ r ∈ Ico 1 (2 ^ ρ), ∑ v ∈ Ioc V (2 * V), ‖Tcorr U (n - 1) (2 ^ (σ - μo)) F r v‖ ^ 2)
    (U := (U : ℝ)) (V := (V : ℝ)) (R := ((2 ^ ρ : ℕ) : ℝ)) (ε := ε) (Z := Z) (Y2 := Y ^ 2)
    (L := (L : ℝ)) hUr hVr (by positivity) hLr h1 (sum_nonneg fun _ _ => by positivity)
    hA (sum_nonneg fun _ _ => by positivity) hB2 hB4 hWr hε0 hεZ (by push_cast; exact hRZ) hY2
  have hY0 : 0 ≤ Y := by positivity
  clear_value Z ε Y P Q G q F
  have hfin' : ‖Sbox U V (n - 1) a b F‖ ^ 2 ≤ (11 * U * V * Y * (P + Q)) ^ 2 := by
    refine hfin.trans (le_of_eq ?_); rw [hZdef]; ring
  have hgoal := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : 2 ≠ 0)).1 hfin'
  refine hgoal.trans (le_of_eq ?_)
  simp only [hUdef, hVdef, hYdef, hPdef, hQdef, hq]; push_cast; ring

/-! ## Part 2: Explicit `Big 1 L` and `W5Hyp 1 ∨ W14Hyp 1` from `Row2 n L` -/

private theorem big1_and_corWS_explicit {L n : ℕ}
    (hlogL : 230 * 10 ^ 6 ≤ Real.log L) (hrow : Row2 n L) :
    Big 1 L ∧ (W5Hyp 1 n L ∨ W14Hyp 1 n L) := by
  have hLpos := D8Sec8Row4.L_pos_of_log_ge hlogL
  have hbigL := D8Sec8Row4.exp_ge_x25 hlogL
  set x := Real.log L
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have h1x25 : (1 : ℝ) ≤ x ^ 25 := one_le_pow₀ hx1 (n := 25)
  have hLexp : Real.exp x = (L : ℝ) := Real.exp_log hLpos
  have hL2 : 2 ≤ L := by
    have : (2 : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  have hℓ1 : 1 ≤ ell L := ell_pos hL2
  have hℓ_le : (ell L : ℝ) ≤ 2 * x + 1 := ell_le_log hL2
  have hx_le25 : x ≤ x ^ 25 := by simpa using pow_le_pow_right₀ hx1 (show 1 ≤ 25 by norm_num)
  have hB : Big 1 L := by
    refine ⟨hℓ1, ?_⟩
    have : ((100000 * (1 + 12) * (ell L + 1) : ℕ) : ℝ) ≤ (L : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  refine ⟨hB, ?_⟩
  by_contra hcon; rw [not_or] at hcon
  have hc := Ptot_card (A := 1) (n := n) hB hcon.1 hcon.2
  have hK := KK_le_ell 1 L
  have hnat : (1 + (10 * KK 1 L + 2000) * (M0 1 L - 1) + ((2000 + 42 * KK 1 L) * (M0 1 L - 1) +
      21 * rhoA 1 L) : ℕ) ≤ 1 + (52 * ell L + 4000) * M0 1 L + 168 * ((1 + 12) * ell L) := by
    have hM : M0 1 L - 1 ≤ M0 1 L := Nat.sub_le _ _
    have hr : 21 * rhoA 1 L = 168 * ((1 + 12) * ell L) := by unfold rhoA; ring
    have e3 : (10 * ell L + 2000) * M0 1 L + (2000 + 42 * ell L) * M0 1 L = (52 * ell L + 4000) * M0 1 L := by ring
    have e1 : (10 * KK 1 L + 2000) * (M0 1 L - 1) ≤ (10 * ell L + 2000) * M0 1 L := Nat.mul_le_mul (by omega) hM
    have e2 : (2000 + 42 * KK 1 L) * (M0 1 L - 1) ≤ (2000 + 42 * ell L) * M0 1 L := Nat.mul_le_mul (by omega) hM
    omega
  have hnatR : ((Tp n L ((L : ℝ) / 2) (0.74 * L) : ℕ) : ℝ) ≤
      1 + (52 * (ell L : ℝ) + 4000) * (M0 1 L : ℝ) + 168 * (13 * (ell L : ℝ)) := by
    rw [Tp_eq_card]
    have h := (Nat.cast_le (α := ℝ)).2 (hc.trans hnat)
    refine h.trans (le_of_eq ?_); push_cast; ring
  have hM := M0_le 1 L (by linarith)
  have hM0 : (0 : ℝ) ≤ (M0 1 L : ℝ) := by positivity
  have s1 : (52 * (ell L : ℝ) + 4000) * (M0 1 L : ℝ) ≤ (104 * x + 4052) * (2 ^ 30 * 13 * x + 25) :=
    mul_le_mul (by linarith) (by push_cast at hM; linarith) hM0 (by linarith)
  have hlt : (Tp n L ((L : ℝ) / 2) (0.74 * L) : ℝ) < 2 ^ 39 * 14 * x ^ 2 := by
    have hx2 : 20 * x ≤ x ^ 2 := by nlinarith
    nlinarith
  have hWS := D8Coverage.row2_imp_WS hrow
  unfold cWS at hWS; norm_num at hWS; linarith

/-! ## Part 3: Vaughan engine at `A = 1`, `C = 11` -/

private theorem Sn_eq_sum_fNQ {n L : ℕ} (hn : n < 2 ^ L) (α : ℝ) :
    D8Coverage.Sn n α = ∑ u ∈ Icc 1 (n - 1), (Λ u : ℂ) * fNQ n L α u := by
  unfold D8Coverage.Sn
  have hset : Ico 1 n = Icc 1 (n - 1) := by ext u; simp only [mem_Ico, mem_Icc]; omega
  rw [hset]
  apply sum_congr rfl; intro u hu
  have hu' := mem_Icc.1 hu; congr 1
  rw [fNQ_eq_f]; unfold D8Exhaustive.f D8Exhaustive.e D8Exhaustive.phase D8Exhaustive.sQ
  have hsub : ((n : ℤ) - (u : ℤ)) % (2 ^ L : ℤ) = ((n - u : ℕ) : ℤ) := by
    rw [show (n : ℤ) - (u : ℤ) = ((n - u : ℕ) : ℤ) by omega]
    exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (by omega : n - u < 2 ^ L))
  rw [hsub, Int.toNat_natCast]; congr 1; push_cast; ring

private theorem Gcount_div_two_pow (n σ ρ o v : ℕ) (hv : v ≤ σ) :
    Gcount (n / 2 ^ v) (σ - v) ρ o = Gcount n σ ρ o := by
  classical
  unfold Gcount; congr 1; apply filter_congr; intro i _; unfold NGood
  constructor <;> rintro ⟨j, hj, hne⟩ <;> refine ⟨j, hj, ?_⟩
  · have h1 : bit (n / 2 ^ v) (σ - v + o + 8 * i + j) = bit n (σ + o + 8 * i + j) := by
      unfold bit; rw [Nat.div_div_eq_div_mul, ← pow_add, show v + (σ - v + o + 8 * i + j) = σ + o + 8 * i + j by omega]
    have h2 : bit (n / 2 ^ v) (σ - v + o + 8 * i + j + 1) = bit n (σ + o + 8 * i + j + 1) := by
      unfold bit; rw [Nat.div_div_eq_div_mul, ← pow_add, show v + (σ - v + o + 8 * i + j + 1) = σ + o + 8 * i + j + 1 by omega]
    rwa [← h1, ← h2]
  · have h1 : bit (n / 2 ^ v) (σ - v + o + 8 * i + j) = bit n (σ + o + 8 * i + j) := by
      unfold bit; rw [Nat.div_div_eq_div_mul, ← pow_add, show v + (σ - v + o + 8 * i + j) = σ + o + 8 * i + j by omega]
    have h2 : bit (n / 2 ^ v) (σ - v + o + 8 * i + j + 1) = bit n (σ + o + 8 * i + j + 1) := by
      unfold bit; rw [Nat.div_div_eq_div_mul, ← pow_add, show v + (σ - v + o + 8 * i + j + 1) = σ + o + 8 * i + j + 1 by omega]
    rwa [h1, h2]

private theorem lemmaWI_odd (m μ' ρ σ' N n' Q' : ℕ) (hmodd : Odd m) (hm1 : 2 ^ μ' < 2 * m)
    (hm2 : m ≤ 2 ^ μ') (hρ : 24 ≤ ρ) (hμ : μ' ≤ σ') (hN : 2 ^ (σ' + 3 * ρ + 3) ≤ N)
    (hQ : σ' + 2 * ρ + 1 < Q') (α : ℝ) (hα : |α - 1 / 2| ≤ 0.04) (o : ℕ) (ho : o < 8) :
    ‖∑ j ∈ Icc 1 N, fNQ n' Q' α (m * j)‖ ≤
      N * Real.sqrt (8 * (1 - (2 : ℝ)⁻¹ ^ 16) ^ (Gcount n' σ' ρ o) + 14 * (2 : ℝ) ^ (-(ρ : ℝ))) := by
  by_cases hμ0 : μ' = 0
  · subst hμ0; have hm_eq : m = 1 := by simp at hm1 hm2; omega
    subst hm_eq
    have hα' : dn (α - 1 / 2) ≤ 0.04 := (dn_le_abs _).trans hα
    set lam := σ' + 2 * ρ + 1; set d := 2 ^ σ'; set R := 2 ^ ρ
    set f := D8Exhaustive.f n' Q' α; set E := (1 - (2 : ℝ)⁻¹ ^ 16) ^ Gcount n' σ' ρ o
    set z : ℤ → ℂ := fun k => if 1 ≤ k ∧ k ≤ N then f k.toNat else 0
    have hz : ∀ k, k ∉ Ico (1 : ℤ) (1 + N) → z k = 0 := fun k hk => by
      simp only [mem_Ico, not_and_or, not_le, not_lt] at hk; simp only [z]; rw [if_neg]; omega
    have hR1 : 1 ≤ R := Nat.one_le_two_pow
    have hdR : d * R ≤ N := by
      calc d * R = 2 ^ (σ' + ρ) := by rw [pow_add]
        _ ≤ 2 ^ (σ' + 3 * ρ + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ N := hN
    have hV := lemma_wg15_V z 1 N d R hR1 hdR hz
    have hB := UstarTools.vdc_bracket_le_abs (Ico (1 : ℤ) (1 + N)) z d R
    have hS : ∑ j ∈ Icc 1 N, fNQ n' Q' α (1 * j) = ∑ k ∈ Ico (1 : ℤ) (1 + N), z k := by
      rw [sum_Ico_int, ← Finset.Ico_add_one_right_eq_Icc]
      refine sum_congr rfl fun k hk => ?_
      simp only [mem_Ico] at hk; simp only [z, Int.toNat_natCast, fNQ_eq_f, one_mul]; rw [if_pos (by omega)]
    have hz2 : ∑ k ∈ Ico (1 : ℤ) (1 + N), ‖z k‖ ^ 2 = N := by
      rw [sum_Ico_int, sum_congr rfl (fun k hk => by
        simp only [mem_Ico] at hk; simp only [z, Int.toNat_natCast]
        rw [if_pos (by omega), norm_f]; norm_num : ∀ k ∈ Ico 1 (N + 1), ‖z (k : ℤ)‖ ^ 2 = (1 : ℝ))]; simp
    have hcorr : ∀ r ∈ Ico 1 R, ‖∑ k ∈ Ico (1 : ℤ) (1 + N), z (k + d * r) * conj (z k)‖ ≤
        N * ‖D8Windows4.DI α lam n' (1 * (d * r))‖ + 3 * N / R := by
      intro r hr; have hr' := mem_Ico.1 hr
      have e1 : ∑ k ∈ Ico (1 : ℤ) (1 + N), z (k + d * r) * conj (z k) =
          ∑ k ∈ Ico 1 (N + 1), (if k + d * r ≤ N then f (1 * (k + d * r)) else 0) * conj (f (1 * k)) := by
        rw [sum_Ico_int]; apply sum_congr rfl; intro k hk
        simp only [mem_Ico] at hk; simp only [z, one_mul]
        rw [if_pos (show 1 ≤ (k : ℤ) ∧ (k : ℤ) ≤ N by omega), Int.toNat_natCast]; congr 1
        have hto : ((k : ℤ) + (d : ℤ) * r).toNat = k + d * r := by
          rw [show (k : ℤ) + (d : ℤ) * r = ((k + d * r : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
        by_cases hc : k + d * r ≤ N
        · rw [if_pos hc, if_pos (by constructor <;> push_cast <;> omega), hto]
        · rw [if_neg hc, if_neg (by push_cast; omega)]
      rw [e1]; refine (corr_le α n' Q' lam 1 N (d * r) rfl (by omega)).trans (add_le_add le_rfl ?_)
      have hP : (1 : ℝ) ≤ 2 ^ σ' := one_le_pow₀ (by norm_num)
      have hRr : (2 : ℝ) ^ 24 ≤ (R : ℝ) := by simp only [R]; push_cast; exact pow_le_pow_right₀ (by norm_num) hρ
      have hNr : 8 * (2 : ℝ) ^ σ' * (R : ℝ) ^ 3 ≤ N := by
        have : ((2 ^ (σ' + 3 * ρ + 3) : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
        simp only [R]; push_cast at this ⊢
        calc 8 * (2 : ℝ) ^ σ' * ((2 : ℝ) ^ ρ) ^ 3 = 2 ^ (σ' + 3 * ρ + 3) := by rw [← pow_mul, pow_add, pow_add]; ring
          _ ≤ _ := this
      have hdr : ((d * r : ℕ) : ℝ) ≤ 2 ^ σ' * R := by exact_mod_cast (Nat.mul_le_mul_left d hr'.2.le)
      have hmdr : ((1 * (d * r) : ℕ) : ℝ) + 1 ≤ 2 ^ σ' * R := by
        have : d * r + 1 ≤ d * R := by
          have h1 : d * r ≤ d * (R - 1) := Nat.mul_le_mul_left d (by omega)
          have h2 : 1 ≤ d := Nat.one_le_two_pow
          have h3 : d * (R - 1) + d = d * R := by rw [Nat.mul_sub, mul_one]; have : d ≤ d * R := Nat.le_mul_of_pos_right _ (by omega); omega
          omega
        simpa [one_mul, d] using (by exact_mod_cast this : ((d * r : ℕ) : ℝ) + 1 ≤ (d : ℝ) * R)
      have hlam : (2 : ℝ) ^ lam = 2 * 2 ^ σ' * (R : ℝ) ^ 2 := by
        simp only [lam, R]; push_cast; rw [← pow_mul, pow_add, pow_add]; ring
      have hq : (((N + 1) / 2 ^ lam : ℕ) : ℝ) ≤ ((N : ℝ) + 1) / (2 * 2 ^ σ' * (R : ℝ) ^ 2) := by
        rw [← hlam]; have := Nat.cast_div_le (α := ℝ) (m := N + 1) (n := 2 ^ lam); push_cast at this; exact this
      have := err_le hP hRr hNr hdr (Nat.cast_nonneg _) hmdr (Nat.cast_nonneg _) hq
      rw [hlam]; push_cast at this ⊢; linarith
    have hsumC := sum_DI_le α hα' lam n' σ' ρ 0 o 1 (by omega) ho (Nat.zero_le _) (by omega) (by norm_num) (by norm_num)
    have hRpos : (0 : ℝ) < R := by positivity
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hbr : ∑ r ∈ Ico 1 R, (1 - (r : ℝ) / R) * ‖∑ k ∈ Ico (1 : ℤ) (1 + N), z (k + d * r) * conj (z k)‖ ≤
        N * (2 * R * E) + 3 * N := by
      calc _ ≤ ∑ r ∈ Ico 1 R, (N * ‖D8Windows4.DI α lam n' (1 * (d * r))‖ + 3 * N / R) := by
            apply sum_le_sum; intro r hr
            have h1 : 1 - (r : ℝ) / R ≤ 1 := by linarith [show (0 : ℝ) ≤ (r : ℝ) / R by positivity]
            calc _ ≤ 1 * ‖∑ k ∈ Ico (1 : ℤ) (1 + N), z (k + d * r) * conj (z k)‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
              _ ≤ _ := by rw [one_mul]; exact hcorr r hr
        _ = N * ∑ r ∈ Ico 1 R, ‖D8Windows4.DI α lam n' (1 * (d * r))‖ + (R - 1 : ℕ) * (3 * N / R) := by
            rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ N * (2 * R * E) + 3 * N := by
            apply add_le_add (mul_le_mul_of_nonneg_left (by simpa [d, R, E] using hsumC) hN0)
            have : ((R - 1 : ℕ) : ℝ) ≤ R := by rw [Nat.cast_sub hR1]; simp
            calc ((R - 1 : ℕ) : ℝ) * (3 * N / R) ≤ R * (3 * N / R) := mul_le_mul_of_nonneg_right this (by positivity)
              _ = 3 * N := by field_simp
    have hsq : ‖∑ j ∈ Icc 1 N, fNQ n' Q' α (1 * j)‖ ^ 2 ≤ (N : ℝ) ^ 2 * (8 * E + 14 * (2 : ℝ) ^ (-(ρ : ℝ))) := by
      rw [hS]; have hfac : 0 ≤ 2 * (N : ℝ) / R := by positivity
      refine (hV.trans (mul_le_mul_of_nonneg_left hB hfac)).trans ?_; rw [hz2]
      have hrp : (2 : ℝ) ^ (-(ρ : ℝ)) = 1 / R := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, show (R : ℝ) = (2 : ℝ) ^ ρ by simp [R]]; ring
      rw [hrp]
      calc 2 * (N : ℝ) / R * (N + 2 * ∑ r ∈ Ico 1 R, (1 - (r : ℝ) / R) *
            ‖∑ k ∈ Ico (1 : ℤ) (1 + N), z (k + d * r) * conj (z k)‖)
          ≤ 2 * (N : ℝ) / R * (N + 2 * (N * (2 * R * E) + 3 * N)) := mul_le_mul_of_nonneg_left (by linarith) hfac
        _ = (N : ℝ) ^ 2 * (8 * E + 14 * (1 / R)) := by field_simp; ring
    calc ‖∑ j ∈ Icc 1 N, fNQ n' Q' α (1 * j)‖
        = Real.sqrt (‖∑ j ∈ Icc 1 N, fNQ n' Q' α (1 * j)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((N : ℝ) ^ 2 * (8 * E + 14 * (2 : ℝ) ^ (-(ρ : ℝ)))) := Real.sqrt_le_sqrt hsq
      _ = N * Real.sqrt (8 * E + 14 * (2 : ℝ) ^ (-(ρ : ℝ))) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hN0]
  · have hm1' : 2 ^ (μ' - 1) < m := by
      have : 2 ^ μ' = 2 * 2 ^ (μ' - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      omega
    exact D8Windows5.lemmaWI m μ' ρ σ' N n' Q' hmodd hm1' hm2 hρ hμ hN hQ α hα o ho

private theorem sum_Ioc_dyadic {α : Type*} [AddCommMonoid α] (k1 k2 : ℕ) (hk : k1 ≤ k2) (g : ℕ → α) :
    ∑ m ∈ Ioc (2 ^ k1) (2 ^ k2), g m =
      ∑ k ∈ Icc (k1 + 1) k2, ∑ m ∈ Ioc (2 ^ (k - 1)) (2 ^ k), g m := by
  induction k2, hk using Nat.le_induction with
  | base => simp [Ioc_eq_empty (lt_irrefl _)]
  | succ m hm ih =>
    have hsplit : Ioc (2 ^ k1) (2 ^ (m + 1)) = Ioc (2 ^ k1) (2 ^ m) ∪ Ioc (2 ^ m) (2 ^ (m + 1)) := by
      ext x; simp only [mem_Ioc, mem_union]
      have h1 : 2 ^ k1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      have h2 : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hdisj : Disjoint (Ioc (2 ^ k1) (2 ^ m)) (Ioc (2 ^ m) (2 ^ (m + 1))) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [mem_Ioc] at h1 h2; omega
    have hIcc : Icc (k1 + 1) (m + 1) = insert (m + 1) (Icc (k1 + 1) m) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, sum_union hdisj, ih, hIcc, sum_insert (by simp [mem_Icc]), add_comm]; simp

private theorem abel_log_sum_le (T : ℕ) (hT : 1 ≤ T) (g : ℕ → ℂ) :
    ∃ t_max ∈ Icc 1 T,
      ‖∑ b ∈ Icc 1 T, (Real.log (b : ℝ) : ℂ) * g b‖ ≤
        2 * Real.log (T : ℝ) * ‖∑ b ∈ Icc 1 t_max, g b‖ := by
  have hne : (Icc 1 T).Nonempty := ⟨1, mem_Icc.2 ⟨le_rfl, hT⟩⟩
  obtain ⟨t_max, ht_mem, ht_max⟩ := Finset.exists_max_image (Icc 1 T) (fun t => ‖∑ b ∈ Icc 1 t, g b‖) hne
  refine ⟨t_max, ht_mem, ?_⟩
  set M := ‖∑ b ∈ Icc 1 t_max, g b‖
  have habel : ∀ N : ℕ, 1 ≤ N →
      ∑ b ∈ Icc 1 N, (Real.log (b : ℝ) : ℂ) * g b =
        (Real.log (N : ℝ) : ℂ) * (∑ b ∈ Icc 1 N, g b) -
        ∑ t ∈ Ico 1 N, ((Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ) : ℝ) : ℂ) * (∑ b ∈ Icc 1 t, g b) := by
    intro N hN; induction N, hN using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by ext b; simp only [mem_Icc, mem_insert]; omega
      have hIco : Ico 1 (k + 1) = insert k (Ico 1 k) := by ext t; simp only [mem_Ico, mem_insert]; omega
      rw [hIcc, sum_insert (by simp [mem_Icc]), ih, sum_insert (by simp [mem_Icc]), hIco, sum_insert (by simp [mem_Ico])]
      push_cast; ring
  rw [habel T hT]
  have h1 : ‖(Real.log (T : ℝ) : ℂ) * ∑ b ∈ Icc 1 T, g b‖ ≤ Real.log (T : ℝ) * M := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hT))]
    exact mul_le_mul_of_nonneg_left (ht_max T (mem_Icc.2 ⟨hT, le_rfl⟩)) (Real.log_nonneg (by exact_mod_cast hT))
  have h2 : ‖∑ t ∈ Ico 1 T, ((Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ) : ℝ) : ℂ) * (∑ b ∈ Icc 1 t, g b)‖ ≤
      Real.log (T : ℝ) * M := by
    calc _ ≤ ∑ t ∈ Ico 1 T, (Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ)) * M := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun t ht => ?_)
          have ht1 := mem_Ico.1 ht
          have hd0 : 0 ≤ Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ) := by
            linarith [Real.log_le_log (show (0 : ℝ) < (t : ℝ) by exact_mod_cast (by omega : 0 < t)) (show (t : ℝ) ≤ ((t + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ t)]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd0]
          exact mul_le_mul_of_nonneg_left (ht_max t (mem_Icc.2 ⟨ht1.1, ht1.2.le⟩)) hd0
      _ = (∑ t ∈ Ico 1 T, (Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ))) * M := (sum_mul _ _ _).symm
      _ = Real.log (T : ℝ) * M := by
          have htel : ∀ N : ℕ, 1 ≤ N → ∑ t ∈ Ico 1 N, (Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ)) = Real.log (N : ℝ) := by
            intro N hN; induction N, hN using Nat.le_induction with
            | base => simp
            | succ k hk ih =>
              have hIco : Ico 1 (k + 1) = insert k (Ico 1 k) := by ext t; simp only [mem_Ico, mem_insert]; omega
              rw [hIco, sum_insert (by simp [mem_Ico]), ih]; ring
          rw [htel T hT]
  exact (norm_sub_le _ _).trans (by linarith)

private theorem vaughan_split_Icc (x U : ℕ) (hU1 : 1 ≤ U) (hUx : U ≤ x) (f : ℕ → ℂ) :
    let F : ArithmeticFunction ℝ := ⟨fun m => if m ≤ U then Λ m else 0, by simp⟩
    let G : ArithmeticFunction ℝ := ⟨fun m => if m ≤ U then (moebius m : ℝ) else 0, by simp⟩
    let cGF : ℕ → ℝ := fun a => (G * F) a
    let apr : ℕ → ℝ := fun a => (((moebius : ArithmeticFunction ℝ) - G) * (zeta : ArithmeticFunction ℝ)) a
    ∑ m ∈ Icc 1 x, (Λ m : ℂ) * f m =
      (∑ m ∈ Icc 1 U, (Λ m : ℂ) * f m) +
      (∑ a ∈ Icc 1 U, ((moebius a : ℝ) : ℂ) * ∑ b ∈ Icc 1 (x / a), (Real.log (b : ℝ) : ℂ) * f (a * b)) -
      (∑ a ∈ Icc 1 U, (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b)) -
      (∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b)) +
      (∑ a ∈ Ioc U x, (apr a : ℂ) * ∑ b ∈ (Ioc U x).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b)) := by
  intro F G cGF apr
  have hvid := UstarBlock.vaughan_identity' F G
  have hpt : ∀ m ∈ Icc 1 x, (Λ m : ℂ) * f m =
      ((F m : ℝ) : ℂ) * f m + (((G * ArithmeticFunction.log) m : ℝ) : ℂ) * f m -
      ((((G * F) * (zeta : ArithmeticFunction ℝ)) m : ℝ) : ℂ) * f m +
      (((((moebius : ArithmeticFunction ℝ) - G) * ((Λ - F) * (zeta : ArithmeticFunction ℝ))) m : ℝ) : ℂ) * f m := by
    intro m _
    have hm : Λ m = F m + (G * ArithmeticFunction.log) m - ((G * F) * (zeta : ArithmeticFunction ℝ)) m +
        (((moebius : ArithmeticFunction ℝ) - G) * ((Λ - F) * (zeta : ArithmeticFunction ℝ))) m := by
      simpa using congrArg (fun (h : ArithmeticFunction ℝ) => h m) hvid
    rw [hm]; push_cast; ring
  rw [sum_congr rfl hpt, sum_add_distrib, sum_sub_distrib, sum_add_distrib]
  have hconv : ∀ (h1 h2 : ArithmeticFunction ℝ),
      ∑ m ∈ Icc 1 x, (((h1 * h2) m : ℝ) : ℂ) * f m =
        ∑ a ∈ Icc 1 x, (h1 a : ℂ) * ∑ b ∈ Icc 1 (x / a), (h2 b : ℂ) * f (a * b) := by
    intro h1 h2
    have h1' : ∑ m ∈ Icc 1 x, (((h1 * h2) m : ℝ) : ℂ) * f m =
        ∑ q ∈ (Icc 1 x).sigma Nat.divisorsAntidiagonal, (h1 q.2.1 : ℂ) * (h2 q.2.2 : ℂ) * f q.1 := by
      rw [Finset.sum_sigma]; apply sum_congr rfl; intro m _
      rw [ArithmeticFunction.mul_apply]; push_cast; rw [sum_mul]
    have h2' : ∑ a ∈ Icc 1 x, (h1 a : ℂ) * ∑ b ∈ Icc 1 (x / a), (h2 b : ℂ) * f (a * b) =
        ∑ p ∈ (Icc 1 x).sigma (fun a => Icc 1 (x / a)), (h1 p.1 : ℂ) * (h2 p.2 : ℂ) * f (p.1 * p.2) := by
      rw [sum_sigma]; apply sum_congr rfl; intro a _; rw [mul_sum]; apply sum_congr rfl; intro b _; ring
    rw [h1', h2']
    refine Finset.sum_bij (fun q _ => ⟨q.2.1, q.2.2⟩) ?_ ?_ ?_ ?_
    · intro q hq; simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at hq ⊢
      have hne : q.1 ≠ 0 := by omega
      have h1pos : 1 ≤ q.2.1 := Nat.pos_of_ne_zero (fun h => by rw [h, zero_mul] at hq; exact hne hq.2.1.symm)
      have h2pos : 1 ≤ q.2.2 := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hq; exact hne hq.2.1.symm)
      exact ⟨⟨h1pos, by nlinarith⟩, ⟨h2pos, (Nat.le_div_iff_mul_le h1pos).2 (by nlinarith)⟩⟩
    · intro q1 hq1 q2 hq2 heq; simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at hq1 hq2
      have hf : q1.2.1 = q2.2.1 := congrArg Sigma.fst heq
      have hs : q1.2.2 = q2.2.2 := by simpa using congrArg Sigma.snd heq
      have hm : q1.1 = q2.1 := by rw [← hq1.2.1, ← hq2.2.1, hf, hs]
      cases q1; cases q2; simp only at hm hf hs; subst hm; congr 1; exact Prod.ext hf hs
    · intro p hp; simp only [mem_sigma, mem_Icc] at hp
      have hmul_le : p.1 * p.2 ≤ x := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp.1.1).1 hp.2.2
      have hmul_pos : 1 ≤ p.1 * p.2 := Nat.mul_pos hp.1.1 hp.2.1
      exact ⟨⟨p.1 * p.2, (p.1, p.2)⟩, mem_sigma.2 ⟨mem_Icc.2 ⟨hmul_pos, hmul_le⟩,
        Nat.mem_divisorsAntidiagonal.2 ⟨rfl, Nat.ne_of_gt hmul_pos⟩⟩, rfl⟩
    · intro q hq; simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at hq; rw [hq.2.1]
  have hT1 : ∑ m ∈ Icc 1 x, ((F m : ℝ) : ℂ) * f m = ∑ m ∈ Icc 1 U, (Λ m : ℂ) * f m := by
    rw [← sum_subset (Icc_subset_Icc_right hUx)]
    · apply sum_congr rfl; intro m hm; simp only [F, ArithmeticFunction.coe_mk, (mem_Icc.1 hm).2, ↓reduceIte]
    · intro m hm hnot; simp only [mem_Icc] at hm hnot; simp [F, show ¬ m ≤ U by omega]
  have hT2 : ∑ m ∈ Icc 1 x, (((G * ArithmeticFunction.log) m : ℝ) : ℂ) * f m =
      ∑ a ∈ Icc 1 U, ((moebius a : ℝ) : ℂ) * ∑ b ∈ Icc 1 (x / a), (Real.log (b : ℝ) : ℂ) * f (a * b) := by
    rw [hconv G ArithmeticFunction.log, ← sum_subset (Icc_subset_Icc_right hUx)]
    · apply sum_congr rfl; intro a ha; simp only [G, ArithmeticFunction.coe_mk, (mem_Icc.1 ha).2, ↓reduceIte, ArithmeticFunction.log_apply]
    · intro a ha hnot; simp only [mem_Icc] at ha hnot; simp [G, show ¬ a ≤ U by omega]
  have hcGF_zero : ∀ a, U ^ 2 < a → cGF a = 0 := fun a ha => by
    dsimp only [cGF]; rw [ArithmeticFunction.mul_apply]; apply sum_eq_zero; intro p hp
    rw [Nat.mem_divisorsAntidiagonal] at hp
    by_cases h1 : p.1 ≤ U
    · by_cases h2 : p.2 ≤ U
      · exfalso; have := Nat.mul_le_mul h1 h2; rw [hp.1] at this; nlinarith
      · simp [F, h2]
    · simp [G, h1]
  have hT3 : ∑ m ∈ Icc 1 x, ((((G * F) * (zeta : ArithmeticFunction ℝ)) m : ℝ) : ℂ) * f m =
      (∑ a ∈ Icc 1 U, (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b)) +
      (∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b)) := by
    rw [hconv (G * F) (zeta : ArithmeticFunction ℝ)]
    have hzeta : ∀ a, ∑ b ∈ Icc 1 (x / a), (((zeta : ArithmeticFunction ℝ) b : ℝ) : ℂ) * f (a * b) =
        ∑ b ∈ Icc 1 (x / a), f (a * b) := fun a => sum_congr rfl fun b hb => by
      rw [UstarBlock.zeta_apply_pos (by have := (mem_Icc.1 hb).1; omega)]; simp
    simp_rw [hzeta]
    have hsplit : Icc 1 x = Icc 1 U ∪ Ioc U x := by ext a; simp only [mem_Icc, mem_union, mem_Ioc]; omega
    have hdisj : Disjoint (Icc 1 U) (Ioc U x) := by rw [Finset.disjoint_left]; intro a h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega
    rw [hsplit, sum_union hdisj]; congr 1
    have hmin : ∑ a ∈ Ioc U x, (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b) =
        ∑ a ∈ Ioc U (min x (U ^ 2)), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b) := by
      rw [← sum_subset (Ioc_subset_Ioc_right (min_le_left x (U ^ 2)))]
      intro a ha hnot; simp only [mem_Ioc] at ha hnot; rw [hcGF_zero a (by omega)]; simp
    have hmin2 : ∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b) =
        ∑ a ∈ Ioc U (min x (U ^ 2)), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b) := by
      rw [← sum_subset (Ioc_subset_Ioc_right (min_le_right x (U ^ 2)))]
      intro a ha hnot; simp only [mem_Ioc] at ha hnot; rw [Nat.div_eq_of_lt (by omega)]; simp
    rw [hmin, hmin2]
  have hT4 : ∑ m ∈ Icc 1 x, (((((moebius : ArithmeticFunction ℝ) - G) * ((Λ - F) * (zeta : ArithmeticFunction ℝ))) m : ℝ) : ℂ) * f m =
      ∑ a ∈ Ioc U x, (apr a : ℂ) * ∑ b ∈ (Ioc U x).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b) := by
    have hassoc : ((moebius : ArithmeticFunction ℝ) - G) * ((Λ - F) * (zeta : ArithmeticFunction ℝ)) =
        (((moebius : ArithmeticFunction ℝ) - G) * (zeta : ArithmeticFunction ℝ)) * (Λ - F) := by ring
    rw [hassoc, hconv]
    have hapr0 : ∀ a, a ≤ U → apr a = 0 := fun a ha => by
      dsimp only [apr]; rw [ArithmeticFunction.mul_apply]; apply sum_eq_zero; intro p hp
      rw [Nat.mem_divisorsAntidiagonal] at hp
      have hp1 : p.1 ≤ U := by
        have hpos : 1 ≤ p.2 := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hp; exact hp.2 hp.1.symm)
        nlinarith
      have hsub0 : ((moebius : ArithmeticFunction ℝ) - G) p.1 = 0 := by change (moebius p.1 : ℝ) - G p.1 = 0; simp [G, hp1]
      rw [hsub0, zero_mul]
    rw [← sum_subset (fun a ha => by simp only [mem_Ioc, mem_Icc] at ha ⊢; omega : Ioc U x ⊆ Icc 1 x)]
    · apply sum_congr rfl; intro a ha; have ha1 := mem_Ioc.1 ha; congr 1
      have hflt : (Ioc U x).filter (fun b => a * b ≤ x) = Ioc U (x / a) := by
        ext b; simp only [mem_filter, mem_Ioc]; constructor
        · rintro ⟨⟨hb1, _⟩, hmul⟩; exact ⟨hb1, (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact hmul)⟩
        · rintro ⟨hb1, hb2⟩
          have hmul : a * b ≤ x := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).1 hb2
          exact ⟨⟨hb1, by nlinarith⟩, hmul⟩
      rw [hflt, ← sum_subset (fun b hb => by simp only [mem_Ioc, mem_Icc] at hb ⊢; omega : Ioc U (x / a) ⊆ Icc 1 (x / a))]
      · apply sum_congr rfl; intro b hb
        have hsub : (Λ - F) b = Λ b := by change Λ b - F b = Λ b; simp [F, show ¬ b ≤ U by have := (mem_Ioc.1 hb).1; omega]
        rw [hsub]
      · intro b hb hnot; simp only [mem_Icc, mem_Ioc] at hb hnot
        have hsub : (Λ - F) b = 0 := by change Λ b - F b = 0; simp [F, show b ≤ U by omega]
        rw [hsub]; simp
    · intro a ha hnot; simp only [mem_Icc, mem_Ioc] at ha hnot
      change (apr a : ℂ) * _ = 0; rw [hapr0 a (by omega)]; simp
  rw [hT1, hT2, hT3, hT4]; ring

private theorem abs_moebius_le_one (n : ℕ) : |(moebius n : ℝ)| ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]; push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; simp

private theorem abs_cGF_le_log (U a : ℕ) :
    let F : ArithmeticFunction ℝ := ⟨fun m => if m ≤ U then Λ m else 0, by simp⟩
    let G : ArithmeticFunction ℝ := ⟨fun m => if m ≤ U then (moebius m : ℝ) else 0, by simp⟩
    |(G * F) a| ≤ Real.log (a : ℝ) := by
  intro F G; by_cases ha0 : a = 0
  · subst ha0; simp
  rw [ArithmeticFunction.mul_apply]; refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ p ∈ Nat.divisorsAntidiagonal a, |G p.1 * F p.2|
      ≤ ∑ p ∈ Nat.divisorsAntidiagonal a, (Λ p.2 : ℝ) := by
        apply sum_le_sum; intro p _; rw [abs_mul]
        have hG : |G p.1| ≤ 1 := by simp only [G, ArithmeticFunction.coe_mk]; split_ifs; exact abs_moebius_le_one p.1; norm_num
        have hF : |F p.2| ≤ Λ p.2 := by
          simp only [F, ArithmeticFunction.coe_mk]; split_ifs
          · rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          · simp [ArithmeticFunction.vonMangoldt_nonneg]
        exact (mul_le_mul_of_nonneg_right hG (abs_nonneg _)).trans (by rw [one_mul]; exact hF)
    _ = Real.log (a : ℝ) := by
        rw [← ArithmeticFunction.vonMangoldt_sum]
        refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
        · intro p hp; rw [Nat.mem_divisorsAntidiagonal] at hp; exact Nat.mem_divisors.2 ⟨⟨p.1, by linarith [hp.1]⟩, hp.2⟩
        · intro p1 hp1 p2 hp2 heq; rw [Nat.mem_divisorsAntidiagonal] at hp1 hp2
          have hpos : 0 < p1.2 := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hp1; exact hp1.2 hp1.1.symm)
          exact Prod.ext (Nat.eq_of_mul_eq_mul_right hpos (by rw [hp1.1, heq, hp2.1])) heq
        · intro d hd; obtain ⟨⟨k, hk⟩, hne⟩ := Nat.mem_divisors.1 hd; exact ⟨(k, d), Nat.mem_divisorsAntidiagonal.2 ⟨by linarith, hne⟩, rfl⟩
        · intro _ _; rfl

private theorem abs_apr_le_tau (U a : ℕ) :
    let G : ArithmeticFunction ℝ := ⟨fun m => if m ≤ U then (moebius m : ℝ) else 0, by simp⟩
    |((((moebius : ArithmeticFunction ℝ) - G) * (zeta : ArithmeticFunction ℝ)) a)| ≤ (tau a : ℝ) := by
  intro G; by_cases ha0 : a = 0
  · subst ha0; simp [tau]
  rw [ArithmeticFunction.mul_apply]; refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ p ∈ Nat.divisorsAntidiagonal a, |((moebius : ArithmeticFunction ℝ) - G) p.1 * (zeta : ArithmeticFunction ℝ) p.2|
      ≤ ∑ _p ∈ Nat.divisorsAntidiagonal a, (1 : ℝ) := by
        apply sum_le_sum; intro p hp; rw [Nat.mem_divisorsAntidiagonal] at hp
        have hp2 : p.2 ≠ 0 := fun h => by rw [h, mul_zero] at hp; exact hp.2 hp.1.symm
        rw [UstarBlock.zeta_apply_pos hp2, mul_one]
        change |(moebius p.1 : ℝ) - G p.1| ≤ 1
        simp only [G, ArithmeticFunction.coe_mk]; split_ifs; simp; rw [sub_zero]; exact abs_moebius_le_one p.1
    _ = (tau a : ℝ) := by
        rw [sum_const, nsmul_eq_mul, mul_one]; unfold tau
        exact_mod_cast (Finset.card_bij (fun (p : ℕ × ℕ) _ => p.1)
          (fun p hp => Nat.mem_divisors.2 ⟨⟨p.2, (Nat.mem_divisorsAntidiagonal.1 hp).1.symm⟩, (Nat.mem_divisorsAntidiagonal.1 hp).2⟩)
          (fun p1 hp1 p2 hp2 heq => by
            rw [Nat.mem_divisorsAntidiagonal] at hp1 hp2
            have hpos : 0 < p1.1 := Nat.pos_of_ne_zero (fun h => by rw [h, zero_mul] at hp1; exact hp1.2 hp1.1.symm)
            exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hpos (by rw [hp1.1, heq, hp2.1])))
          (fun d hd => by obtain ⟨⟨k, hk⟩, hne⟩ := Nat.mem_divisors.1 hd; exact ⟨(d, k), Nat.mem_divisorsAntidiagonal.2 ⟨hk.symm, hne⟩, rfl⟩))

private theorem tau_pos {u : ℕ} (hu : 1 ≤ u) : 1 ≤ tau u := by
  unfold tau; exact Finset.card_pos.2 ⟨1, Nat.mem_divisors.2 ⟨one_dvd u, by omega⟩⟩

private theorem sum_inv_Icc_le (k : ℕ) : ∑ t ∈ Icc (1 : ℕ) (2 ^ k), (1 : ℝ) / (t : ℝ) ≤ (k : ℝ) + 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hsp : Icc 1 (2 ^ (m + 1)) = Icc 1 (2 ^ m) ∪ Ioc (2 ^ m) (2 ^ (m + 1)) := by
      ext t; simp only [mem_Icc, mem_union, mem_Ioc]
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; have : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    have hdisj : Disjoint (Icc 1 (2 ^ m)) (Ioc (2 ^ m) (2 ^ (m + 1))) := by
      rw [Finset.disjoint_left]; intro t h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega
    rw [hsp, sum_union hdisj]
    have h2 : ∑ t ∈ Ioc ((2 : ℕ) ^ m) (2 ^ (m + 1)), (1 : ℝ) / (t : ℝ) ≤ 1 := by
      calc _ ≤ ∑ _t ∈ Ioc ((2 : ℕ) ^ m) (2 ^ (m + 1)), (1 : ℝ) / ((2 ^ m : ℕ) : ℝ) :=
            sum_le_sum fun t ht => div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast (mem_Ioc.1 ht).1.le)
        _ = ((Ioc (2 ^ m) (2 ^ (m + 1))).card : ℝ) * ((1 : ℝ) / ((2 ^ m : ℕ) : ℝ)) := by rw [sum_const, nsmul_eq_mul]
        _ = 1 := by rw [Nat.card_Ioc, show 2 ^ (m + 1) - 2 ^ m = 2 ^ m by rw [pow_succ]; omega]; field_simp
    push_cast; linarith

private theorem sum_tau_Ioc_le {L μ : ℕ} (hL : 200 ≤ L) (hμ1 : 1 ≤ μ) (hμL : μ ≤ L) :
    ∑ a ∈ Ioc (2 ^ (μ - 1)) (2 ^ μ), (tau a : ℝ) ≤ ((2 ^ (μ - 1) : ℕ) : ℝ) * (L : ℝ) ^ 3 := by
  have htau_eq : ∀ a, (tau a : ℝ) ≤ (D8DivMoments.tauk 2 a : ℝ) ^ 2 := fun a => by
    have h1 : tau a = D8DivMoments.tauk 2 a := by
      unfold tau; rw [show (2 : ℕ) = 1 + 1 from rfl, D8DivMoments.tauk_succ_apply]
      have : ∀ d ∈ a.divisors, D8DivMoments.tauk 1 d = 1 := fun d hd => by
        unfold D8DivMoments.tauk; simp [pow_one, ArithmeticFunction.zeta_apply, Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)]
      rw [sum_congr rfl this, sum_const, smul_eq_mul, mul_one]
    rw [h1]; exact_mod_cast Nat.le_self_pow (by norm_num) (D8DivMoments.tauk 2 a)
  set A := 2 ^ (μ - 1)
  have h2A : 2 ^ μ = 2 * A := by simp only [A]; rw [← pow_succ', show μ - 1 + 1 = μ by omega]
  have h1 : ∑ a ∈ Ioc A (2 ^ μ), (tau a : ℝ) ≤ ∑ a ∈ Ioc 0 (2 * A), (D8DivMoments.tauk 2 a : ℝ) ^ 2 := by
    rw [h2A]; exact (sum_le_sum fun a _ => htau_eq a).trans
      (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left (Nat.zero_le A)) fun _ _ _ => sq_nonneg _)
  have hX1 : (1 : ℝ) ≤ ((2 * A : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * A by have := Nat.one_le_two_pow (n := μ - 1); omega)
  have h2 := D8DivMoments.sum_tau_sq_le (X := ((2 * A : ℕ) : ℝ)) hX1
  rw [Nat.floor_natCast] at h2
  have hlog : Real.log ((2 * A : ℕ) : ℝ) + 3 ≤ (L : ℝ) := by
    have hle : Real.log ((2 * A : ℕ) : ℝ) ≤ (L : ℝ) * Real.log 2 := by
      rw [← h2A, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hμL) (Real.log_nonneg (by norm_num))
    have hlog2 : Real.log 2 ≤ 0.7 := by have := Real.log_two_lt_d9; linarith
    have hL200 : (200 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    nlinarith
  have hcube : (Real.log ((2 * A : ℕ) : ℝ) + 3) ^ 3 ≤ (L : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by have := Real.log_nonneg hX1; linarith) hlog 3
  calc _ ≤ (1 / 6) * ((2 * A : ℕ) : ℝ) * (Real.log ((2 * A : ℕ) : ℝ) + 3) ^ 3 := h1.trans h2
    _ ≤ (A : ℝ) * (L : ℝ) ^ 3 := by
        have hA2 : (1 / 6 : ℝ) * ((2 * A : ℕ) : ℝ) ≤ (A : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) A]
        exact mul_le_mul hA2 hcube (by positivity) (by positivity)

private theorem two_pow_neg_rho_le {A L ρ : ℕ} (hB : Big A L) (hρA : rhoA A L ≤ ρ) :
    (2 : ℝ) ^ (-(ρ : ℝ) / 8) ≤ (L : ℝ) ^ (-((A : ℝ) + 12)) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by have := hB.lin; omega)
  have hle : ((A : ℝ) + 12) * (ell L : ℝ) ≤ (ρ : ℝ) / 8 := by
    have : (rhoA A L : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρA
    unfold rhoA at this; push_cast at this; linarith
  have hL_pow : (L : ℝ) ≤ (2 : ℝ) ^ (ell L) := by exact_mod_cast Nat.le_pow_clog (by norm_num) L
  have h1 : (2 : ℝ) ^ (-(ρ : ℝ) / 8) ≤ (2 : ℝ) ^ (-(((A : ℝ) + 12) * (ell L : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  refine h1.trans ?_
  rw [show -(((A : ℝ) + 12) * (ell L : ℝ)) = (ell L : ℝ) * (-((A : ℝ) + 12)) by ring,
    Real.rpow_mul (by norm_num), Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_nonpos hLpos hL_pow (by linarith [Nat.cast_nonneg (α := ℝ) A])

private theorem typeI_window_bound {A L n σ₁ ρ lam : ℕ} (hB : Big A L) (hn : InRange n L)
    (hρA : rhoA A L ≤ ρ) (hM0 : M0 A L ≤ TW n L σ₁ ρ)
    (hlam1 : lam + 1 ≤ σ₁) (hσQ : σ₁ + 2 * ρ + 1 < L) (hshort : lam + σ₁ + 3 * ρ + 3 + ρ ≤ L - 1)
    (α : ℝ) (hα : |α - 1 / 2| ≤ 0.04) (coeff : ℕ → ℂ) (Mc : ℝ) (hMc : 0 ≤ Mc)
    (hcoeff : ∀ t ∈ Icc 1 (2 ^ lam), ‖coeff t‖ ≤ Mc)
    (T : ℕ → ℕ) (hT : ∀ t ∈ Icc 1 (2 ^ lam), T t ≤ (n - 1) / t) :
    ‖∑ t ∈ Icc 1 (2 ^ lam), coeff t * ∑ j ∈ Icc 1 (T t), fNQ n L α (t * j)‖ ≤
      6 * Mc * (n : ℝ) * ((L : ℝ) + 1) * (L : ℝ) ^ (-((A : ℝ) + 12)) := by
  obtain ⟨o, ho, hG⟩ := G_ge_of_M0 hM0
  have hLpos : 1 ≤ L := by have := hB.lin; omega
  have hρ24 : 24 ≤ ρ := by have := hB.1; unfold rhoA at hρA; nlinarith
  have hdec1 : (1 - (2 : ℝ)⁻¹ ^ 16) ^ (Gcount n σ₁ ρ o) ≤ (L : ℝ) ^ (-(2 * ((A : ℝ) + 12))) := by
    have h2 : (1 - (2 : ℝ)⁻¹ ^ 16) ^ (Gcount n σ₁ ρ o) ≤ (1 - (2 : ℝ)⁻¹ ^ 24) ^ (Gcount n σ₁ ρ o) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h3 : (1 - (2 : ℝ)⁻¹ ^ 24) ^ (Gcount n σ₁ ρ o) ≤ (1 - (2 : ℝ)⁻¹ ^ 24) ^ ((Gcount n σ₁ ρ o : ℝ) / 4) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (Gcount n σ₁ ρ o)])
    exact (h2.trans h3).trans (decay_le hLpos hG)
  have hdec2 : (2 : ℝ) ^ (-(ρ : ℝ)) ≤ (L : ℝ) ^ (-(2 * ((A : ℝ) + 12))) := by
    have h1 : (2 : ℝ) ^ (-(ρ : ℝ)) = ((2 : ℝ) ^ (-(ρ : ℝ) / 8)) ^ 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    have h2 : ((2 : ℝ) ^ (-(ρ : ℝ) / 8)) ^ 8 ≤ ((L : ℝ) ^ (-((A : ℝ) + 12))) ^ 8 :=
      pow_le_pow_left₀ (by positivity) (two_pow_neg_rho_le hB hρA) 8
    have h3 : ((L : ℝ) ^ (-((A : ℝ) + 12))) ^ 8 = (L : ℝ) ^ (-(8 * ((A : ℝ) + 12))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
    have h4 : (L : ℝ) ^ (-(8 * ((A : ℝ) + 12))) ≤ (L : ℝ) ^ (-(2 * ((A : ℝ) + 12))) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hLpos) (by linarith [Nat.cast_nonneg (α := ℝ) A])
    rw [h1]; exact h2.trans (h3.le.trans h4)
  have hsqrt_le : Real.sqrt (8 * (1 - (2 : ℝ)⁻¹ ^ 16) ^ (Gcount n σ₁ ρ o) + 14 * (2 : ℝ) ^ (-(ρ : ℝ))) ≤
      5 * (L : ℝ) ^ (-((A : ℝ) + 12)) := by
    have hsum : 8 * (1 - (2 : ℝ)⁻¹ ^ 16) ^ (Gcount n σ₁ ρ o) + 14 * (2 : ℝ) ^ (-(ρ : ℝ)) ≤
        25 * (L : ℝ) ^ (-(2 * ((A : ℝ) + 12))) := by linarith [show 0 ≤ (L : ℝ) ^ (-(2 * ((A : ℝ) + 12))) by positivity]
    have hsq : 25 * (L : ℝ) ^ (-(2 * ((A : ℝ) + 12))) = (5 * (L : ℝ) ^ (-((A : ℝ) + 12))) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast ((L : ℝ) ^ _) 2, ← Real.rpow_mul (Nat.cast_nonneg L)]; norm_num; congr 2; ring
    rw [hsq] at hsum; exact (Real.sqrt_le_sqrt hsum).trans (by rw [Real.sqrt_sq (by positivity)])
  have hper_t : ∀ t ∈ Icc 1 (2 ^ lam),
      ‖∑ j ∈ Icc 1 (T t), fNQ n L α (t * j)‖ ≤
        5 * ((n : ℝ) / (t : ℝ)) * (L : ℝ) ^ (-((A : ℝ) + 12)) + ((2 ^ (σ₁ + 3 * ρ + 3) : ℕ) : ℝ) := by
    intro t ht; have ht1 := (mem_Icc.1 ht).1; have ht2 := (mem_Icc.1 ht).2
    set v := t.factorization 2; set m := t / 2 ^ v
    have ht_eq : t = 2 ^ v * m := (Nat.mul_div_cancel' (Nat.ordProj_dvd t 2)).symm
    have hm_odd : Odd m := by
      rw [Nat.odd_iff]; by_contra hev
      obtain ⟨w, hw⟩ : 2 ∣ m := by omega
      have hdvd : 2 ^ (v + 1) ∣ t := ⟨w, by rw [ht_eq, hw, pow_succ]; ring⟩
      have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega : t ≠ 0)).1 hdvd; omega
    have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at ht_eq; omega)
    have hv_le : v ≤ lam := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1
      (le_trans (by rw [ht_eq]; exact Nat.le_mul_of_pos_right _ hm_pos) ht2)
    have hm_le : m ≤ 2 ^ (lam - v) := Nat.le_of_mul_le_mul_left
      (by rw [← pow_add, Nat.add_sub_cancel' hv_le, ← ht_eq]; exact ht2) (by positivity)
    set μ' := Nat.clog 2 m
    have hμ'_le : μ' ≤ lam - v := Nat.clog_le_of_le_pow hm_le
    have hμ'1 : 2 ^ μ' < 2 * m := by
      by_cases hm1 : m = 1
      · simp only [μ', hm1]; norm_num
      · have hpos : 0 < μ' := Nat.clog_pos (by norm_num) (by omega)
        have hlt : 2 ^ μ'.pred < m := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < m)
        have hpow : 2 ^ μ' = 2 * 2 ^ μ'.pred := by rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel hpos]
        omega
    have hμ'2 : m ≤ 2 ^ μ' := Nat.le_pow_clog (by norm_num) m
    by_cases hlong : 2 ^ (σ₁ - v + 3 * ρ + 3) ≤ T t
    · have hdil : ‖∑ j ∈ Icc 1 (T t), fNQ n L α (t * j)‖ = ‖∑ j ∈ Icc 1 (T t), fNQ (n / 2 ^ v) (L - v) α (m * j)‖ := by
        have hrew : ∑ j ∈ Icc 1 (T t), fNQ n L α (t * j) =
            D8Exhaustive.e (-α * (s (if v < L then n % 2 ^ v else n) : ℝ)) *
            ∑ j ∈ Icc 1 (T t), fNQ (n / 2 ^ v) (L - v) α (m * j) := by
          rw [mul_sum]; apply sum_congr rfl; intro j _
          rw [fNQ_eq_f, fNQ_eq_f, ht_eq, mul_assoc, D8Exhaustive.lem_wgD n L v (m * j) α hn.2]
        rw [hrew, norm_mul, norm_e, one_mul]
      rw [hdil]
      have hWI := lemmaWI_odd m μ' ρ (σ₁ - v) (T t) (n / 2 ^ v) (L - v)
        hm_odd hμ'1 hμ'2 hρ24 (by omega) hlong (by omega) α hα o ho
      rw [Gcount_div_two_pow n σ₁ ρ o v (by omega)] at hWI
      have hT_le : (T t : ℝ) ≤ (n : ℝ) / (t : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast ((Nat.mul_le_mul_right t (hT t ht)).trans ((Nat.div_mul_le_self (n - 1) t).trans (Nat.sub_le n 1)))
      have h1 := hWI.trans (mul_le_mul hT_le hsqrt_le (Real.sqrt_nonneg _) (by positivity))
      linarith [show (0 : ℝ) ≤ ((2 ^ (σ₁ + 3 * ρ + 3) : ℕ) : ℝ) by positivity]
    · push Not at hlong
      have h1 : ‖∑ j ∈ Icc 1 (T t), fNQ n L α (t * j)‖ ≤ (T t : ℝ) := by
        calc _ ≤ ∑ _j ∈ Icc 1 (T t), (1 : ℝ) := (norm_sum_le _ _).trans (sum_le_sum fun j _ => by rw [fNQ_eq_f, norm_f])
          _ = (T t : ℝ) := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; simp
      have h2 : (T t : ℝ) ≤ ((2 ^ (σ₁ + 3 * ρ + 3) : ℕ) : ℝ) :=
        by exact_mod_cast (hlong.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
      linarith [show (0 : ℝ) ≤ 5 * ((n : ℝ) / (t : ℝ)) * (L : ℝ) ^ (-((A : ℝ) + 12)) by positivity]
  have hshort_tot : ((2 ^ lam : ℕ) : ℝ) * ((2 ^ (σ₁ + 3 * ρ + 3) : ℕ) : ℝ) ≤ (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 12)) := by
    have hn_ge : (2 : ℝ) ^ (L - 1) ≤ (n : ℝ) := by exact_mod_cast hn.1
    have h1 : ((2 ^ lam : ℕ) : ℝ) * ((2 ^ (σ₁ + 3 * ρ + 3) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (L - 1) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
      push_cast; rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hR : ((lam + (σ₁ + 3 * ρ + 3) + ρ : ℕ) : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : lam + (σ₁ + 3 * ρ + 3) + ρ ≤ L - 1)
      push_cast at hR ⊢; linarith
    have h2 : (2 : ℝ) ^ (-(ρ : ℝ)) ≤ (L : ℝ) ^ (-((A : ℝ) + 12)) :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) ρ])).trans (two_pow_neg_rho_le hB hρA)
    exact h1.trans (mul_le_mul hn_ge h2 (by positivity) (by positivity))
  calc ‖∑ t ∈ Icc 1 (2 ^ lam), coeff t * ∑ j ∈ Icc 1 (T t), fNQ n L α (t * j)‖
      ≤ ∑ t ∈ Icc 1 (2 ^ lam), ‖coeff t‖ * ‖∑ j ∈ Icc 1 (T t), fNQ n L α (t * j)‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun t _ => (norm_mul _ _).le)
    _ ≤ ∑ t ∈ Icc (1 : ℕ) (2 ^ lam), Mc * (5 * ((n : ℝ) / (t : ℝ)) * (L : ℝ) ^ (-((A : ℝ) + 12)) + ((2 ^ (σ₁ + 3 * ρ + 3) : ℕ) : ℝ)) :=
        sum_le_sum fun t ht => mul_le_mul (hcoeff t ht) (hper_t t ht) (norm_nonneg _) hMc
    _ = Mc * (5 * (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 12)) * (∑ t ∈ Icc (1 : ℕ) (2 ^ lam), (1 : ℝ) / (t : ℝ)) +
        ((2 ^ lam : ℕ) : ℝ) * ((2 ^ (σ₁ + 3 * ρ + 3) : ℕ) : ℝ)) := by
        rw [← mul_sum, sum_add_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
        congr 1; congr 1; rw [mul_sum]; apply sum_congr rfl; intro t _; ring
    _ ≤ Mc * (5 * (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 12)) * ((L : ℝ) + 1) + (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 12))) := by
        apply mul_le_mul_of_nonneg_left (add_le_add _ hshort_tot) hMc
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (sum_inv_Icc_le lam).trans (add_le_add (show (lam : ℝ) ≤ (L : ℝ) by exact_mod_cast (by omega : lam ≤ L)) le_rfl)
    _ ≤ 6 * Mc * (n : ℝ) * ((L : ℝ) + 1) * (L : ℝ) ^ (-((A : ℝ) + 12)) := by
        nlinarith [show 0 ≤ Mc * (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 12)) by positivity, show (0 : ℝ) ≤ (L : ℝ) by positivity]

private theorem bilinear_swap_ite (A1 A2 B1 B2 x : ℕ) (a b f : ℕ → ℂ) :
    ∑ u ∈ Ioc A1 A2, ∑ v ∈ Ioc B1 B2, (if u * v ≤ x then a u * b v * f (u * v) else 0) =
      ∑ v ∈ Ioc B1 B2, ∑ u ∈ Ioc A1 A2, (if v * u ≤ x then b v * a u * f (v * u) else 0) := by
  rw [sum_comm]; apply sum_congr rfl; intro v _; apply sum_congr rfl; intro u _
  rw [mul_comm u v]; split_ifs <;> ring

private theorem typeII_box_11 {A L n μo μi σ ρ : ℕ} (hB : Big A L) (hn : InRange n L)
    (hρA : rhoA A L ≤ ρ) (hM0 : M0 A L ≤ TW n L σ ρ)
    (hμo : 1 ≤ μo) (hμi : 1 ≤ μi) (hsum_hi : μo + μi ≤ L + 1) (hP : PCond L μo μi σ ρ)
    (α : ℝ) (hα : |α - 1 / 2| ≤ 0.04) (a b : ℕ → ℂ)
    (ha : ∀ u ∈ Ioc (2 ^ (μo - 1)) (2 ^ μo), u ≤ n - 1 → ‖a u‖ ≤ Real.log ((n : ℝ) - 1) * tau u)
    (hb : ∀ v ∈ Ioc (2 ^ (μi - 1)) (2 ^ μi), v ≤ n - 1 → ‖b v‖ ≤ Real.log ((n : ℝ) - 1) * tau v) :
    ‖∑ u ∈ Ioc (2 ^ (μo - 1)) (2 ^ μo), ∑ v ∈ Ioc (2 ^ (μi - 1)) (2 ^ μi),
        if u * v ≤ n - 1 then a u * b v * fNQ n L α (u * v) else 0‖ ≤
      22 * (n : ℝ) * (L : ℝ) ^ (7.25 : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 12)) := by
  obtain ⟨o, ho, hG⟩ := G_ge_of_M0 hM0
  have hLpos : 1 ≤ L := by have := hB.lin; omega
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) - 1) := by
    apply Real.log_nonneg
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast ((Nat.pow_le_pow_right (by norm_num) (by have := hB.lin; omega : 1 ≤ L - 1)).trans hn.1)
    linarith
  let a' : ℕ → ℂ := fun u => if u ∈ Ioc (2 ^ (μo - 1)) (2 ^ μo) ∧ u ≤ n - 1 then a u else 0
  let b' : ℕ → ℂ := fun v => if v ∈ Ioc (2 ^ (μi - 1)) (2 ^ μi) ∧ v ≤ n - 1 then b v else 0
  have heq : ∑ u ∈ Ioc (2 ^ (μo - 1)) (2 ^ μo), ∑ v ∈ Ioc (2 ^ (μi - 1)) (2 ^ μi),
        (if u * v ≤ n - 1 then a u * b v * fNQ n L α (u * v) else 0) =
      ∑ u ∈ Ioc (2 ^ (μo - 1)) (2 ^ μo), ∑ v ∈ Ioc (2 ^ (μi - 1)) (2 ^ μi),
        (if u * v ≤ n - 1 then a' u * b' v * fNQ n L α (u * v) else 0) := by
    apply sum_congr rfl; intro u hu; apply sum_congr rfl; intro v hv
    split_ifs with hmul
    · have hu1 : 1 ≤ u := by have := (mem_Ioc.1 hu).1; have : 1 ≤ 2 ^ (μo - 1) := Nat.one_le_two_pow; omega
      have hv1 : 1 ≤ v := by have := (mem_Ioc.1 hv).1; have : 1 ≤ 2 ^ (μi - 1) := Nat.one_le_two_pow; omega
      simp only [a', b', hu, hv, le_trans (Nat.le_mul_of_pos_right u hv1) hmul,
        le_trans (Nat.le_mul_of_pos_left v hu1) hmul, and_self, ↓reduceIte]
    · rfl
  rw [heq]
  have ha' : ∀ u, ‖a' u‖ ≤ Real.log ((n : ℝ) - 1) * tau u := fun u => by dsimp only [a']; split_ifs with h; exact ha u h.1 h.2; rw [norm_zero]; positivity
  have hb' : ∀ v, ‖b' v‖ ≤ Real.log ((n : ℝ) - 1) * tau v := fun v => by dsimp only [b']; split_ifs with h; exact hb v h.1 h.2; rw [norm_zero]; positivity
  have hW := propW_11 L n hn α hα μo μi σ ρ hμo hμi hP a' b' ha' hb' o ho
  have hUV : (2 : ℝ) ^ (μo - 1) * (2 : ℝ) ^ (μi - 1) ≤ (n : ℝ) := by
    have hN : 2 ^ (μo - 1) * 2 ^ (μi - 1) ≤ 2 ^ (L - 1) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast (hN.trans hn.1)
  have hdec1 : (1 - (2 : ℝ)⁻¹ ^ 24) ^ ((Gcount n σ ρ o : ℝ) / 4) ≤ (L : ℝ) ^ (-((A : ℝ) + 12)) :=
    (decay_le hLpos hG).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hLpos) (by linarith [Nat.cast_nonneg (α := ℝ) A]))
  have hdec2 := two_pow_neg_rho_le hB hρA
  calc _ ≤ 11 * ((2 : ℝ) ^ (μo - 1) * (2 : ℝ) ^ (μi - 1)) * (L : ℝ) ^ (7.25 : ℝ) *
          ((1 - (2 : ℝ)⁻¹ ^ 24) ^ ((Gcount n σ ρ o : ℝ) / 4) + (2 : ℝ) ^ (-(ρ : ℝ) / 8)) := by linarith
    _ ≤ 11 * (n : ℝ) * (L : ℝ) ^ (7.25 : ℝ) * (2 * (L : ℝ) ^ (-((A : ℝ) + 12))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUV (by norm_num)) (by positivity))
          (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

private theorem coeff_bounds_for_propW {L n U : ℕ} (hL : 10 ≤ L) (hn : InRange n L) :
    let F : ArithmeticFunction ℝ := ⟨fun m => if m ≤ U then Λ m else 0, by simp⟩
    let G : ArithmeticFunction ℝ := ⟨fun m => if m ≤ U then (moebius m : ℝ) else 0, by simp⟩
    let cGF : ℕ → ℝ := fun a => (G * F) a
    let apr : ℕ → ℝ := fun a => (((moebius : ArithmeticFunction ℝ) - G) * (zeta : ArithmeticFunction ℝ)) a
    (∀ u, 1 ≤ u → u ≤ n - 1 → ‖(1 : ℂ)‖ ≤ Real.log ((n : ℝ) - 1) * tau u) ∧
    (∀ u, 1 ≤ u → u ≤ n - 1 → ‖(Λ u : ℂ)‖ ≤ Real.log ((n : ℝ) - 1) * tau u) ∧
    (∀ u, 1 ≤ u → u ≤ n - 1 → ‖(cGF u : ℂ)‖ ≤ Real.log ((n : ℝ) - 1) * tau u) ∧
    (∀ u, 1 ≤ u → u ≤ n - 1 → ‖(apr u : ℂ)‖ ≤ Real.log ((n : ℝ) - 1) * tau u) := by
  intro F G cGF apr
  have hlog1 : 1 ≤ Real.log ((n : ℝ) - 1) := by
    have h2 : 2 ^ 9 ≤ n := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hn.1
    have h4 : (512 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
    rw [Real.le_log_iff_exp_le (by linarith [Real.exp_pos 1])]; linarith [Real.exp_one_lt_d9]
  have hlog_mono : ∀ u, 1 ≤ u → u ≤ n - 1 → Real.log (u : ℝ) ≤ Real.log ((n : ℝ) - 1) := fun u hu1 hu2 => by
    have h1 : (u : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hu2
    have h2 : 1 ≤ n := le_trans Nat.one_le_two_pow hn.1
    rw [Nat.cast_sub h2, Nat.cast_one] at h1
    exact Real.log_le_log (by positivity) h1
  refine ⟨fun u hu1 _ => ?_, fun u hu1 hu2 => ?_, fun u hu1 hu2 => ?_, fun u hu1 _ => ?_⟩
  · rw [norm_one]
    have ht : (1 : ℝ) ≤ (tau u : ℝ) := by exact_mod_cast tau_pos hu1
    nlinarith
  · rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have ht : (1 : ℝ) ≤ (tau u : ℝ) := by exact_mod_cast tau_pos hu1
    have h1 := ArithmeticFunction.vonMangoldt_le_log.trans (hlog_mono u hu1 hu2); nlinarith
  · rw [Complex.norm_real, Real.norm_eq_abs]
    have ht : (1 : ℝ) ≤ (tau u : ℝ) := by exact_mod_cast tau_pos hu1
    have h1 : |cGF u| ≤ Real.log ((n : ℝ) - 1) := (abs_cGF_le_log U u).trans (hlog_mono u hu1 hu2); nlinarith
  · rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 : |apr u| ≤ (tau u : ℝ) := abs_apr_le_tau U u; nlinarith [Nat.cast_nonneg (α := ℝ) (tau u)]

private theorem drop_small_prod {A L n μ ν : ℕ} (hB : Big A L) (hn : InRange n L)
    (hμ1 : 1 ≤ μ) (hν1 : 1 ≤ ν) (hdrop : μ + ν ≤ L - Delta A L) :
    ((2 ^ (μ - 1) : ℕ) : ℝ) * ((2 ^ (ν - 1) : ℕ) : ℝ) ≤ (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 8)) := by
  have hn_ge : (2 : ℝ) ^ (L - 1) ≤ (n : ℝ) := by exact_mod_cast hn.1
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by have := hB.lin; omega)
  have h1 : ((2 ^ (μ - 1) : ℕ) : ℝ) * ((2 ^ (ν - 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (L - 1) * (2 : ℝ) ^ (-(Delta A L : ℝ)) := by
    push_cast; rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hR : ((μ - 1 + (ν - 1) + Delta A L : ℕ) : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : (μ - 1) + (ν - 1) + Delta A L ≤ L - 1)
    push_cast at hR ⊢; linarith
  have h2 : (2 : ℝ) ^ (-(Delta A L : ℝ)) ≤ (L : ℝ) ^ (-((A : ℝ) + 8)) := by
    have hL_pow : (L : ℝ) ≤ (2 : ℝ) ^ (ell L) := by exact_mod_cast Nat.le_pow_clog (by norm_num) L
    unfold Delta; push_cast
    rw [show -(((A : ℝ) + 8) * (ell L : ℝ)) = (ell L : ℝ) * (-((A : ℝ) + 8)) by ring, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_nonpos hLpos hL_pow (by linarith [Nat.cast_nonneg (α := ℝ) A])
  exact h1.trans (mul_le_mul hn_ge h2 (by positivity) (by positivity))

set_option maxHeartbeats 1200000 in
private theorem vaughan_window_engine_11 {A L n σ₁ σ₂ ρ lam : ℕ} (hB : Big A L) (hn : InRange n L)
    (hρA : rhoA A L ≤ ρ) (hM1 : M0 A L ≤ TW n L σ₁ ρ) (hM2 : M0 A L ≤ TW n L σ₂ ρ)
    (hlam_pos : 1 ≤ lam) (h2lam : 2 * lam + Delta A L ≤ L - 1)
    (hlam1 : lam + 1 ≤ σ₁) (hσQ : σ₁ + 2 * ρ + 1 < L) (hshort : lam + σ₁ + 3 * ρ + 3 + ρ ≤ L - 1)
    (hbox1 : ∀ μ ν : ℕ, lam + 1 ≤ μ → μ ≤ 2 * lam → 1 ≤ ν → ν ≤ L →
      L + 1 ≤ μ + ν + Delta A L → μ + ν ≤ L + 1 →
      (2 * (lam : ℝ) + (ν : ℝ) ≤ (L : ℝ) - 1 - ((A : ℝ) + 4) * Real.logb 2 L) ∨
      PCond L μ ν σ₂ ρ ∨ PCond L ν μ σ₂ ρ)
    (hbox2 : ∀ μ ν : ℕ, lam + 1 ≤ μ → μ ≤ L → lam + 1 ≤ ν → ν ≤ L →
      L + 1 ≤ μ + ν + Delta A L → μ + ν ≤ L + 1 →
      PCond L μ ν σ₂ ρ ∨ PCond L ν μ σ₂ ρ)
    (α : ℝ) (hα : |α - 1 / 2| ≤ 0.04) :
    ‖D8Coverage.Sn n α‖ ≤ 69 * (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 1)) := by
  have hL200 : 200 ≤ L := by have := hB.lin; omega
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  set x := n - 1; set U := 2 ^ lam
  have hx_lt : x < 2 ^ L := by have := hn.2; omega
  have hx_le : x ≤ 2 ^ L := hx_lt.le
  have hU1 : 1 ≤ U := Nat.one_le_two_pow
  have hU_le_x : U ≤ x := by
    have h1 : 2 ^ lam * 2 ≤ 2 ^ (L - 1) := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 1 ≤ 2 ^ lam := Nat.one_le_two_pow; have := hn.1; omega
  set f : ℕ → ℂ := fNQ n L α
  have hf1 : ∀ m, ‖f m‖ ≤ 1 := fun m => by simp only [f, fNQ_eq_f, norm_f, le_refl]
  let F : ArithmeticFunction ℝ := ⟨fun m => if m ≤ U then Λ m else 0, by simp⟩
  let G : ArithmeticFunction ℝ := ⟨fun m => if m ≤ U then (moebius m : ℝ) else 0, by simp⟩
  let cGF : ℕ → ℝ := fun a => (G * F) a
  let apr : ℕ → ℝ := fun a => (((moebius : ArithmeticFunction ℝ) - G) * (zeta : ArithmeticFunction ℝ)) a
  have hV := vaughan_split_Icc x U hU1 hU_le_x f
  obtain ⟨hcb1, hcbΛ, hcbc, hcba⟩ := coeff_bounds_for_propW (U := U) (by omega) hn
  have hlog_le_L : ∀ m : ℕ, m ≤ 2 ^ L → Real.log (m : ℝ) ≤ (L : ℝ) := fun m hm => by
    by_cases hm0 : m = 0
    · subst hm0; simp
    have h1 : Real.log (m : ℝ) ≤ Real.log ((2 ^ L : ℕ) : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast hm)
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
    have hlog2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) L]
  have hU2_le : ((U ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 8)) := by
    have hn_ge : (2 : ℝ) ^ (L - 1) ≤ (n : ℝ) := by exact_mod_cast hn.1
    have h1 : ((U ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (L - 1) * (2 : ℝ) ^ (-(Delta A L : ℝ)) := by
      have hU2eq : U ^ 2 = 2 ^ (2 * lam) := by simp only [U, ← pow_mul, mul_comm]
      rw [hU2eq]; push_cast; rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have : ((2 * lam : ℕ) : ℝ) + (Delta A L : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by exact_mod_cast h2lam
      linarith
    have h2 : (2 : ℝ) ^ (-(Delta A L : ℝ)) ≤ (L : ℝ) ^ (-((A : ℝ) + 8)) := by
      have hL_pow : (L : ℝ) ≤ (2 : ℝ) ^ (ell L) := by exact_mod_cast Nat.le_pow_clog (by norm_num) L
      unfold Delta; push_cast
      rw [show -(((A : ℝ) + 8) * (ell L : ℝ)) = (ell L : ℝ) * (-((A : ℝ) + 8)) by ring, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_nonpos hLpos hL_pow (by linarith [Nat.cast_nonneg (α := ℝ) A])
    exact h1.trans (mul_le_mul hn_ge h2 (by positivity) (by positivity))
  have hP1 : ‖∑ m ∈ Icc 1 U, (Λ m : ℂ) * f m‖ ≤ (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 1)) := by
    have hU_le_U2 : (U : ℝ) ≤ ((U ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_self_pow (by norm_num) U
    calc _ ≤ ∑ _m ∈ Icc 1 U, (L : ℝ) := (norm_sum_le _ _).trans (sum_le_sum fun m hm => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hf1 m)).trans
            (ArithmeticFunction.vonMangoldt_le_log.trans (hlog_le_L m ((mem_Icc.1 hm).2.trans (hU_le_x.trans hx_le)))))
      _ = (U : ℝ) * (L : ℝ) := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
      _ ≤ ((U ^ 2 : ℕ) : ℝ) * (L : ℝ) := mul_le_mul_of_nonneg_right hU_le_U2 (by positivity)
      _ ≤ (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 8)) * (L : ℝ) := mul_le_mul_of_nonneg_right hU2_le (by positivity)
      _ = (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 7)) := by rw [mul_assoc, ← Real.rpow_add_one hLpos.ne']; congr 2; ring
      _ ≤ (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 1)) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity)
  have hP2 : ‖∑ a ∈ Icc 1 U, ((moebius a : ℝ) : ℂ) * ∑ b ∈ Icc 1 (x / a), (Real.log (b : ℝ) : ℂ) * f (a * b)‖ ≤
      15 * (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 1)) := by
    have hex : ∀ a : ℕ, ∃ t_a : ℕ, (1 ≤ a → a ≤ U → 1 ≤ t_a ∧ t_a ≤ x / a ∧
        ‖∑ b ∈ Icc 1 (x / a), (Real.log (b : ℝ) : ℂ) * f (a * b)‖ ≤ 2 * (L : ℝ) * ‖∑ b ∈ Icc 1 t_a, f (a * b)‖) := by
      intro a; by_cases ha : 1 ≤ a ∧ a ≤ U
      · have hT1 : 1 ≤ x / a := (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)
        obtain ⟨t_max, ht_mem, ht_le⟩ := abel_log_sum_le (x / a) hT1 (fun b => f (a * b))
        refine ⟨t_max, fun _ _ => ⟨(mem_Icc.1 ht_mem).1, (mem_Icc.1 ht_mem).2, ht_le.trans ?_⟩⟩
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlog_le_L (x / a) ((Nat.div_le_self x a).trans hx_le)) (by norm_num)) (norm_nonneg _)
      · exact ⟨1, fun h1 h2 => absurd ⟨h1, h2⟩ ha⟩
    choose t_max ht_spec using hex
    let coeff' : ℕ → ℂ := fun a =>
      let S := ∑ b ∈ Icc 1 (t_max a), f (a * b)
      if S = 0 then 0 else ((|(moebius a : ℝ)| : ℝ) : ℂ) * (conj S / (‖S‖ : ℂ))
    have hcoeff'_norm : ∀ a ∈ Icc 1 U, ‖coeff' a‖ ≤ 1 := fun a _ => by
      dsimp only [coeff']; split_ifs with h0
      · simp
      · rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_conj, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.2 h0), mul_one,
          Real.norm_of_nonneg (abs_nonneg _)]; exact abs_moebius_le_one a
    have hsum_eq : (∑ a ∈ Icc 1 U, |(moebius a : ℝ)| * ‖∑ b ∈ Icc 1 (t_max a), f (a * b)‖ : ℝ) =
        ‖∑ a ∈ Icc 1 U, coeff' a * ∑ b ∈ Icc 1 (t_max a), f (a * b)‖ := by
      have hterm : ∀ a ∈ Icc 1 U, coeff' a * ∑ b ∈ Icc 1 (t_max a), f (a * b) =
          ((|(moebius a : ℝ)| * ‖∑ b ∈ Icc 1 (t_max a), f (a * b)‖ : ℝ) : ℂ) := fun a _ => by
        dsimp only [coeff']; split_ifs with h0
        · rw [h0]; simp
        · set S := ∑ b ∈ Icc 1 (t_max a), f (a * b)
          have hSn : (‖S‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
          have hmul : conj S * S = ((‖S‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          calc ((|(moebius a : ℝ)| : ℝ) : ℂ) * (conj S / (‖S‖ : ℂ)) * S
              = ((|(moebius a : ℝ)| : ℝ) : ℂ) * ((conj S * S) / (‖S‖ : ℂ)) := by ring
            _ = ((|(moebius a : ℝ)| : ℝ) : ℂ) * (((‖S‖ ^ 2 : ℝ) : ℂ) / (‖S‖ : ℂ)) := by rw [hmul]
            _ = ((|(moebius a : ℝ)| * ‖S‖ : ℝ) : ℂ) := by push_cast; field_simp
      rw [sum_congr rfl hterm, ← Complex.ofReal_sum, Complex.norm_real,
        Real.norm_of_nonneg (sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))]
    have hI' := typeI_window_bound hB hn hρA hM1 hlam1 hσQ hshort α hα coeff' 1 (by norm_num) hcoeff'_norm
      t_max (fun a ha => (ht_spec a (mem_Icc.1 ha).1 (mem_Icc.1 ha).2).2.1)
    have hL2 : (L : ℝ) * ((L : ℝ) + 1) ≤ 2 * (L : ℝ) ^ 2 := by nlinarith
    calc _ ≤ ∑ a ∈ Icc 1 U, |(moebius a : ℝ)| * (2 * (L : ℝ) * ‖∑ b ∈ Icc 1 (t_max a), f (a * b)‖) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
          rw [norm_mul, Complex.norm_real]
          exact mul_le_mul_of_nonneg_left (ht_spec a (mem_Icc.1 ha).1 (mem_Icc.1 ha).2).2.2 (abs_nonneg _)
      _ = 2 * (L : ℝ) * ‖∑ a ∈ Icc 1 U, coeff' a * ∑ b ∈ Icc 1 (t_max a), f (a * b)‖ := by
          rw [← hsum_eq, mul_sum]; apply sum_congr rfl; intro a _; ring
      _ ≤ 2 * (L : ℝ) * (6 * 1 * (n : ℝ) * ((L : ℝ) + 1) * (L : ℝ) ^ (-((A : ℝ) + 12))) := mul_le_mul_of_nonneg_left hI' (by positivity)
      _ ≤ 12 * (n : ℝ) * (2 * (L : ℝ) ^ 2) * (L : ℝ) ^ (-((A : ℝ) + 12)) := by
          nlinarith [show 0 ≤ (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 12)) by positivity, hL2]
      _ ≤ 15 * (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 1)) := by
          have h1 : (L : ℝ) ^ 2 * (L : ℝ) ^ (-((A : ℝ) + 12)) = (L : ℝ) ^ (-((A : ℝ) + 1)) * (L : ℝ) ^ (-9 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
          have h9 : (L : ℝ) ^ (-9 : ℝ) ≤ (200 : ℝ) ^ (-9 : ℝ) := Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hL200) (by norm_num)
          have h200 : (200 : ℝ) ^ (-9 : ℝ) ≤ 1 / 2 := by rw [Real.rpow_neg (by norm_num)]; norm_num
          have h9' : (L : ℝ) ^ (-9 : ℝ) ≤ 1 / 2 := h9.trans h200
          have h24 : 24 * (L : ℝ) ^ 2 * (L : ℝ) ^ (-((A : ℝ) + 12)) ≤ 15 * (L : ℝ) ^ (-((A : ℝ) + 1)) := by
            rw [mul_assoc, h1]; nlinarith [Real.rpow_nonneg hLpos.le (-((A : ℝ) + 1))]
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hP3 : ‖∑ a ∈ Icc 1 U, (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b)‖ ≤ 3 * (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 1)) := by
    have hI := typeI_window_bound hB hn hρA hM1 hlam1 hσQ hshort α hα (fun a => (cGF a : ℂ)) (L : ℝ) (by positivity)
      (fun a ha => by rw [Complex.norm_real]; exact (abs_cGF_le_log U a).trans (hlog_le_L a ((mem_Icc.1 ha).2.trans (hU_le_x.trans hx_le))))
      (fun a => x / a) (fun _ _ => le_rfl)
    refine hI.trans ?_
    have h2 : (L : ℝ) * ((L : ℝ) + 1) ≤ 2 * (L : ℝ) ^ 2 := by nlinarith
    have h3 : (L : ℝ) ^ 2 * (L : ℝ) ^ (-((A : ℝ) + 12)) = (L : ℝ) ^ (-((A : ℝ) + 1)) * (L : ℝ) ^ (-9 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
    have h9 : (L : ℝ) ^ (-9 : ℝ) ≤ (200 : ℝ) ^ (-9 : ℝ) := Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hL200) (by norm_num)
    have h200 : (200 : ℝ) ^ (-9 : ℝ) ≤ 1 / 4 := by rw [Real.rpow_neg (by norm_num)]; norm_num
    have h9' : (L : ℝ) ^ (-9 : ℝ) ≤ 1 / 4 := h9.trans h200
    have h1 : 6 * (L : ℝ) * ((L : ℝ) + 1) * (L : ℝ) ^ (-((A : ℝ) + 12)) ≤ 3 * (L : ℝ) ^ (-((A : ℝ) + 1)) := by
      calc 6 * (L : ℝ) * ((L : ℝ) + 1) * (L : ℝ) ^ (-((A : ℝ) + 12))
          = 6 * ((L : ℝ) * ((L : ℝ) + 1)) * (L : ℝ) ^ (-((A : ℝ) + 12)) := by ring
        _ ≤ 6 * (2 * (L : ℝ) ^ 2) * (L : ℝ) ^ (-((A : ℝ) + 12)) := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) (by positivity)
        _ = 12 * ((L : ℝ) ^ 2 * (L : ℝ) ^ (-((A : ℝ) + 12))) := by ring
        _ = 12 * ((L : ℝ) ^ (-((A : ℝ) + 1)) * (L : ℝ) ^ (-9 : ℝ)) := by rw [h3]
        _ ≤ 3 * (L : ℝ) ^ (-((A : ℝ) + 1)) := by nlinarith [Real.rpow_nonneg hLpos.le (-((A : ℝ) + 1))]
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    calc 6 * (L : ℝ) * (n : ℝ) * ((L : ℝ) + 1) * (L : ℝ) ^ (-((A : ℝ) + 12))
        = (n : ℝ) * (6 * (L : ℝ) * ((L : ℝ) + 1) * (L : ℝ) ^ (-((A : ℝ) + 12))) := by ring
      _ ≤ (n : ℝ) * (3 * (L : ℝ) ^ (-((A : ℝ) + 1))) := mul_le_mul_of_nonneg_left h1 hn0
      _ = 3 * (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 1)) := by ring
  have hP4 : ‖∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b)‖ ≤
      25 * (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 1)) := by
    have hrew : ∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b) =
        (∑ a ∈ Ioc U (U ^ 2), if a ≤ x then (cGF a : ℂ) * f a else 0) +
        ∑ μ ∈ Icc (lam + 1) (2 * lam), ∑ ν ∈ Icc 1 L,
          ∑ a ∈ Ioc (2 ^ (μ - 1)) (2 ^ μ), ∑ b ∈ Ioc (2 ^ (ν - 1)) (2 ^ ν),
            if a * b ≤ x then (cGF a : ℂ) * (1 : ℂ) * f (a * b) else 0 := by
      have hper_a : ∀ a ∈ Ioc U (U ^ 2),
          (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b) =
            (if a ≤ x then (cGF a : ℂ) * f a else 0) +
            ∑ b ∈ Ioc (2 ^ 0) (2 ^ L), if a * b ≤ x then (cGF a : ℂ) * (1 : ℂ) * f (a * b) else 0 := fun a ha => by
        have ha1 : 1 ≤ a := by have := (mem_Ioc.1 ha).1; omega
        by_cases hax : a ≤ x
        · simp only [hax, ↓reduceIte]
          have hdiv1 : 1 ≤ x / a := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
          have hspl : Icc 1 (x / a) = insert 1 (Ioc 1 (x / a)) := by ext b; simp only [mem_Icc, mem_insert, mem_Ioc]; omega
          rw [hspl, sum_insert (by simp [mem_Ioc]), mul_add, mul_one]; congr 1
          rw [mul_sum, ← sum_filter]; refine sum_congr ?_ (fun b _ => by ring)
          ext b; simp only [mem_filter, mem_Ioc, pow_zero]; constructor
          · rintro ⟨hb1, hb2⟩; have hmul : a * b ≤ x := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le ha1).1 hb2
            exact ⟨⟨hb1, le_trans (le_trans (Nat.le_mul_of_pos_left b ha1) hmul) hx_le⟩, hmul⟩
          · rintro ⟨⟨hb1, _⟩, hmul⟩; exact ⟨hb1, (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact hmul)⟩
        · simp only [hax, ↓reduceIte, zero_add]; rw [Nat.div_eq_of_lt (by omega)]; simp
          symm; apply sum_eq_zero; intro b hb; simp only [mem_Ioc, pow_zero] at hb; rw [if_neg (by nlinarith)]
      rw [sum_congr rfl hper_a, sum_add_distrib]; congr 1
      have hU2 : U ^ 2 = 2 ^ (2 * lam) := by simp only [U, ← pow_mul, mul_comm]
      rw [hU2, sum_Ioc_dyadic lam (2 * lam) (by omega)]; apply sum_congr rfl; intro μ _
      rw [sum_congr rfl (fun a _ => sum_Ioc_dyadic 0 L (by omega) _), sum_comm]
    rw [hrew]
    have hb1_le : ‖∑ a ∈ Ioc U (U ^ 2), if a ≤ x then (cGF a : ℂ) * f a else 0‖ ≤ (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 1)) := by
      calc _ ≤ ∑ _a ∈ Ioc U (U ^ 2), (L : ℝ) := (norm_sum_le _ _).trans (sum_le_sum fun a _ => by
            split_ifs with hax
            · rw [norm_mul, Complex.norm_real]
              exact (mul_le_of_le_one_right (abs_nonneg _) (hf1 a)).trans ((abs_cGF_le_log U a).trans (hlog_le_L a (hax.trans hx_le)))
            · simp)
        _ ≤ ((U ^ 2 : ℕ) : ℝ) * (L : ℝ) := by rw [sum_const, nsmul_eq_mul, Nat.card_Ioc]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (U ^ 2) U) (by positivity)
        _ ≤ (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 8)) * (L : ℝ) := mul_le_mul_of_nonneg_right hU2_le (by positivity)
        _ ≤ (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 1)) := by rw [mul_assoc, ← Real.rpow_add_one hLpos.ne']; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity)
    have hbox_le : ∀ μ ∈ Icc (lam + 1) (2 * lam), ∀ ν ∈ Icc 1 L,
        ‖∑ a ∈ Ioc (2 ^ (μ - 1)) (2 ^ μ), ∑ b ∈ Ioc (2 ^ (ν - 1)) (2 ^ ν),
            if a * b ≤ x then (cGF a : ℂ) * (1 : ℂ) * f (a * b) else 0‖ ≤
          24 * (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 3)) := by
      intro μ hμ ν hν; simp only [mem_Icc] at hμ hν
      by_cases hdrop : μ + ν ≤ L - Delta A L
      · have hAB := drop_small_prod hB hn (by omega) hν.1 hdrop
        have htriv : ‖∑ a ∈ Ioc (2 ^ (μ - 1)) (2 ^ μ), ∑ b ∈ Ioc (2 ^ (ν - 1)) (2 ^ ν),
            if a * b ≤ x then (cGF a : ℂ) * (1 : ℂ) * f (a * b) else 0‖ ≤ ((2 ^ (μ - 1) : ℕ) : ℝ) * ((2 ^ (ν - 1) : ℕ) : ℝ) * (L : ℝ) := by
          calc _ ≤ ∑ _a ∈ Ioc (2 ^ (μ - 1)) (2 ^ μ), ∑ _b ∈ Ioc (2 ^ (ν - 1)) (2 ^ ν), (L : ℝ) :=
                (norm_sum_le _ _).trans (sum_le_sum fun a _ => (norm_sum_le _ _).trans (sum_le_sum fun b _ => by
                  split_ifs with hmul
                  · have hb1 : 1 ≤ b := by have := (mem_Ioc.1 (by assumption : b ∈ _)).1; have : 1 ≤ 2 ^ (ν - 1) := Nat.one_le_two_pow; omega
                    rw [norm_mul, norm_mul, norm_one, mul_one, Complex.norm_real]
                    exact (mul_le_of_le_one_right (abs_nonneg _) (hf1 (a * b))).trans ((abs_cGF_le_log U a).trans (hlog_le_L a (le_trans (le_trans (Nat.le_mul_of_pos_right a hb1) hmul) hx_le)))
                  · simp))
            _ = ((2 ^ (μ - 1) : ℕ) : ℝ) * ((2 ^ (ν - 1) : ℕ) : ℝ) * (L : ℝ) := by
                simp_rw [sum_const, Nat.card_Ioc, nsmul_eq_mul,
                  show 2 ^ μ - 2 ^ (μ - 1) = 2 ^ (μ - 1) by rw [show 2 ^ μ = 2 * 2 ^ (μ - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]; omega,
                  show 2 ^ ν - 2 ^ (ν - 1) = 2 ^ (ν - 1) by rw [show 2 ^ ν = 2 * 2 ^ (ν - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]; omega]; ring
        calc _ ≤ (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 8)) * (L : ℝ) := htriv.trans (mul_le_mul_of_nonneg_right hAB (by positivity))
          _ = (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 8) + 1) := by rw [mul_assoc, ← Real.rpow_add_one hLpos.ne']
          _ ≤ (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 3)) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity)
          _ ≤ 24 * (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 3)) := by nlinarith [show (0 : ℝ) ≤ (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 3)) by positivity]
      · push Not at hdrop; by_cases hhi : L + 2 ≤ μ + ν
        · have hz : ∑ a ∈ Ioc (2 ^ (μ - 1)) (2 ^ μ), ∑ b ∈ Ioc (2 ^ (ν - 1)) (2 ^ ν),
              (if a * b ≤ x then (cGF a : ℂ) * (1 : ℂ) * f (a * b) else 0) = 0 := by
            apply sum_eq_zero; intro a ha; apply sum_eq_zero; intro b hb
            have hAB : 2 ^ L ≤ 2 ^ (μ - 1) * 2 ^ (ν - 1) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
            have : 2 ^ (μ - 1) * 2 ^ (ν - 1) < a * b := Nat.mul_lt_mul'' (mem_Ioc.1 ha).1 (mem_Ioc.1 hb).1
            rw [if_neg (by omega)]
          rw [hz, norm_zero]; positivity
        · push Not at hhi
          rcases hbox1 μ ν hμ.1 hμ.2 hν.1 hν.2 (by omega) (by omega) with hνdrop | hP1 | hP2
          · have hAB : ((2 ^ (μ - 1) : ℕ) : ℝ) * ((2 ^ (ν - 1) : ℕ) : ℝ) ≤ (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 4)) := by
              have hn_ge : (2 : ℝ) ^ (L - 1) ≤ (n : ℝ) := by exact_mod_cast hn.1
              have h1 : ((2 ^ (μ - 1) : ℕ) : ℝ) * ((2 ^ (ν - 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (L - 1) * (2 : ℝ) ^ (-(((A : ℝ) + 4) * Real.logb 2 L)) := by
                push_cast; rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
                apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
                have hμle : (μ : ℝ) ≤ 2 * (lam : ℝ) := by exact_mod_cast hμ.2
                have hR : ((μ - 1 + (ν - 1) : ℕ) : ℝ) ≤ (μ : ℝ) + (ν : ℝ) - 2 := by rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub hν.1]; push_cast; linarith
                have hLm1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
                rw [hLm1]; linarith
              have h2 : (2 : ℝ) ^ (-(((A : ℝ) + 4) * Real.logb 2 L)) = (L : ℝ) ^ (-((A : ℝ) + 4)) := by
                rw [show -(((A : ℝ) + 4) * Real.logb 2 L) = Real.logb 2 L * (-((A : ℝ) + 4)) by ring, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hLpos]
              rw [h2] at h1; exact h1.trans (mul_le_mul_of_nonneg_right hn_ge (by positivity))
            have htriv : ‖∑ a ∈ Ioc (2 ^ (μ - 1)) (2 ^ μ), ∑ b ∈ Ioc (2 ^ (ν - 1)) (2 ^ ν),
                if a * b ≤ x then (cGF a : ℂ) * (1 : ℂ) * f (a * b) else 0‖ ≤ ((2 ^ (μ - 1) : ℕ) : ℝ) * ((2 ^ (ν - 1) : ℕ) : ℝ) * (L : ℝ) := by
              calc _ ≤ ∑ _a ∈ Ioc (2 ^ (μ - 1)) (2 ^ μ), ∑ _b ∈ Ioc (2 ^ (ν - 1)) (2 ^ ν), (L : ℝ) :=
                    (norm_sum_le _ _).trans (sum_le_sum fun a _ => (norm_sum_le _ _).trans (sum_le_sum fun b _ => by
                      split_ifs with hmul
                      · have hb1 : 1 ≤ b := by have := (mem_Ioc.1 (by assumption : b ∈ _)).1; have : 1 ≤ 2 ^ (ν - 1) := Nat.one_le_two_pow; omega
                        rw [norm_mul, norm_mul, norm_one, mul_one, Complex.norm_real]
                        exact (mul_le_of_le_one_right (abs_nonneg _) (hf1 (a * b))).trans ((abs_cGF_le_log U a).trans (hlog_le_L a (le_trans (le_trans (Nat.le_mul_of_pos_right a hb1) hmul) hx_le)))
                      · simp))
                _ = ((2 ^ (μ - 1) : ℕ) : ℝ) * ((2 ^ (ν - 1) : ℕ) : ℝ) * (L : ℝ) := by
                    simp_rw [sum_const, Nat.card_Ioc, nsmul_eq_mul,
                      show 2 ^ μ - 2 ^ (μ - 1) = 2 ^ (μ - 1) by rw [show 2 ^ μ = 2 * 2 ^ (μ - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]; omega,
                      show 2 ^ ν - 2 ^ (ν - 1) = 2 ^ (ν - 1) by rw [show 2 ^ ν = 2 * 2 ^ (ν - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]; omega]; ring
            calc _ ≤ (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 4)) * (L : ℝ) := htriv.trans (mul_le_mul_of_nonneg_right hAB (by positivity))
              _ = (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 3)) := by rw [mul_assoc, ← Real.rpow_add_one hLpos.ne']; congr 2; ring
              _ ≤ 24 * (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 3)) := by nlinarith [show (0 : ℝ) ≤ (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 3)) by positivity]
          · have hW := typeII_box_11 hB hn hρA hM2 (by omega) hν.1 (by omega) hP1 α hα (fun a => (cGF a : ℂ)) (fun _ => (1 : ℂ))
              (fun a ha hle => hcbc a (by have := (mem_Ioc.1 ha).1; have : 1 ≤ 2 ^ (μ - 1) := Nat.one_le_two_pow; omega) hle)
              (fun b hb hle => hcb1 b (by have := (mem_Ioc.1 hb).1; have : 1 ≤ 2 ^ (ν - 1) := Nat.one_le_two_pow; omega) hle)
            refine hW.trans ?_
            have hexp : (L : ℝ) ^ (7.25 : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 12)) ≤ (L : ℝ) ^ (-((A : ℝ) + 3)) := by
              rw [← Real.rpow_add hLpos]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
            nlinarith [mul_le_mul_of_nonneg_left hexp (show (0 : ℝ) ≤ 22 * (n : ℝ) by positivity), show (0 : ℝ) ≤ (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 3)) by positivity]
          · rw [bilinear_swap_ite (2 ^ (μ - 1)) (2 ^ μ) (2 ^ (ν - 1)) (2 ^ ν) x (fun a => (cGF a : ℂ)) (fun _ => (1 : ℂ)) f]
            have hW := typeII_box_11 hB hn hρA hM2 hν.1 (by omega) (by omega) hP2 α hα (fun _ => (1 : ℂ)) (fun a => (cGF a : ℂ))
              (fun b hb hle => hcb1 b (by have := (mem_Ioc.1 hb).1; have : 1 ≤ 2 ^ (ν - 1) := Nat.one_le_two_pow; omega) hle)
              (fun a ha hle => hcbc a (by have := (mem_Ioc.1 ha).1; have : 1 ≤ 2 ^ (μ - 1) := Nat.one_le_two_pow; omega) hle)
            refine hW.trans ?_
            have hexp : (L : ℝ) ^ (7.25 : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 12)) ≤ (L : ℝ) ^ (-((A : ℝ) + 3)) := by
              rw [← Real.rpow_add hLpos]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
            nlinarith [mul_le_mul_of_nonneg_left hexp (show (0 : ℝ) ≤ 22 * (n : ℝ) by positivity), show (0 : ℝ) ≤ (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 3)) by positivity]
    have hsum_box : ‖∑ μ ∈ Icc (lam + 1) (2 * lam), ∑ ν ∈ Icc 1 L,
          ∑ a ∈ Ioc (2 ^ (μ - 1)) (2 ^ μ), ∑ b ∈ Ioc (2 ^ (ν - 1)) (2 ^ ν),
            if a * b ≤ x then (cGF a : ℂ) * (1 : ℂ) * f (a * b) else 0‖ ≤ 24 * (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 1)) := by
      calc _ ≤ ((Icc (lam + 1) (2 * lam)).card : ℝ) * ((Icc 1 L).card : ℝ) * (24 * (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 3))) := by
            refine ((norm_sum_le _ _).trans (sum_le_sum fun μ hμ => (norm_sum_le _ _).trans (sum_le_sum fun ν hν => hbox_le μ hμ ν hν))).trans (le_of_eq ?_)
            simp_rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ (L : ℝ) * (L : ℝ) * (24 * (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 3))) := by
            have hc1 : ((Icc (lam + 1) (2 * lam)).card : ℝ) ≤ (L : ℝ) := by rw [Nat.card_Icc]; exact_mod_cast (by omega : 2 * lam + 1 - (lam + 1) ≤ L)
            have hc2 : ((Icc 1 L).card : ℝ) = (L : ℝ) := by rw [Nat.card_Icc]; exact_mod_cast (show L + 1 - 1 = L by omega)
            rw [hc2]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 (by positivity)) (by positivity)
        _ = 24 * (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 1)) := by
            have h2 : (L : ℝ) * (L : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 3)) = (L : ℝ) ^ (-((A : ℝ) + 1)) := by
              rw [show (L : ℝ) * (L : ℝ) = (L : ℝ) ^ (2 : ℝ) by rw [Real.rpow_two]; ring, ← Real.rpow_add hLpos]; congr 1; ring
            calc _ = 24 * (n : ℝ) * ((L : ℝ) * (L : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 3))) := by ring
              _ = _ := by rw [h2]
    exact (norm_add_le _ _).trans (by linarith [hb1_le, hsum_box])
  have hP5 : ‖∑ a ∈ Ioc U x, (apr a : ℂ) * ∑ b ∈ (Ioc U x).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b)‖ ≤
      24 * (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 1)) := by
    have hrew : ∑ a ∈ Ioc U x, (apr a : ℂ) * ∑ b ∈ (Ioc U x).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b) =
        ∑ μ ∈ Icc (lam + 1) L, ∑ ν ∈ Icc (lam + 1) L,
          ∑ a ∈ Ioc (2 ^ (μ - 1)) (2 ^ μ), ∑ b ∈ Ioc (2 ^ (ν - 1)) (2 ^ ν),
            if a * b ≤ x then (apr a : ℂ) * (Λ b : ℂ) * f (a * b) else 0 := by
      have h1 : ∑ a ∈ Ioc U x, (apr a : ℂ) * ∑ b ∈ (Ioc U x).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b) =
          ∑ a ∈ Ioc (2 ^ lam) (2 ^ L), ∑ b ∈ Ioc (2 ^ lam) (2 ^ L), if a * b ≤ x then (apr a : ℂ) * (Λ b : ℂ) * f (a * b) else 0 := by
        rw [← sum_subset (Ioc_subset_Ioc_right hx_le)]
        · apply sum_congr rfl; intro a ha; rw [mul_sum, sum_filter, ← sum_subset (Ioc_subset_Ioc_right hx_le)]
          · apply sum_congr rfl; intro b _; split_ifs <;> ring
          · intro b hb hnot; simp only [mem_Ioc] at hb hnot
            have ha1 : 1 ≤ a := by have := (mem_Ioc.1 ha).1; omega
            rw [if_neg (by have : x < a * b := lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left b ha1); omega)]
        · intro a ha hnot; simp only [mem_Ioc] at ha hnot; apply sum_eq_zero; intro b hb; simp only [mem_Ioc] at hb
          rw [if_neg (by have : x < a * b := lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right a (by omega)); omega)]
      rw [h1, sum_Ioc_dyadic lam L (by omega)]; apply sum_congr rfl; intro μ _
      rw [sum_congr rfl (fun a _ => sum_Ioc_dyadic lam L (by omega) _), sum_comm]
    rw [hrew]
    have hbox_le : ∀ μ ∈ Icc (lam + 1) L, ∀ ν ∈ Icc (lam + 1) L,
        ‖∑ a ∈ Ioc (2 ^ (μ - 1)) (2 ^ μ), ∑ b ∈ Ioc (2 ^ (ν - 1)) (2 ^ ν),
            if a * b ≤ x then (apr a : ℂ) * (Λ b : ℂ) * f (a * b) else 0‖ ≤ 24 * (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 3)) := by
      intro μ hμ ν hν; simp only [mem_Icc] at hμ hν
      by_cases hdrop : μ + ν ≤ L - Delta A L
      · have hAB := drop_small_prod hB hn (by omega) (by omega) hdrop
        have hsum_a : ∑ a ∈ Ioc (2 ^ (μ - 1)) (2 ^ μ), ‖(apr a : ℂ)‖ ≤ ((2 ^ (μ - 1) : ℕ) : ℝ) * (L : ℝ) ^ 3 :=
          (sum_le_sum fun a _ => by rw [Complex.norm_real]; exact abs_apr_le_tau U a).trans (sum_tau_Ioc_le hL200 (by omega) hμ.2)
        have htriv : ‖∑ a ∈ Ioc (2 ^ (μ - 1)) (2 ^ μ), ∑ b ∈ Ioc (2 ^ (ν - 1)) (2 ^ ν),
            if a * b ≤ x then (apr a : ℂ) * (Λ b : ℂ) * f (a * b) else 0‖ ≤ ((2 ^ (μ - 1) : ℕ) : ℝ) * ((2 ^ (ν - 1) : ℕ) : ℝ) * (L : ℝ) ^ 4 := by
          calc _ ≤ ∑ a ∈ Ioc (2 ^ (μ - 1)) (2 ^ μ), ‖(apr a : ℂ)‖ * (((2 ^ (ν - 1) : ℕ) : ℝ) * (L : ℝ)) := by
                refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => (norm_sum_le _ _).trans ?_)
                calc _ ≤ ∑ _b ∈ Ioc (2 ^ (ν - 1)) (2 ^ ν), ‖(apr a : ℂ)‖ * (L : ℝ) := by
                      apply sum_le_sum; intro b hb; split_ifs with hmul
                      · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
                        have hLb : (Λ b : ℝ) ≤ (L : ℝ) := ArithmeticFunction.vonMangoldt_le_log.trans (hlog_le_L b ((mem_Ioc.1 hb).2.trans (Nat.pow_le_pow_right (by norm_num) hν.2)))
                        exact (mul_le_of_le_one_right (by positivity) (hf1 (a * b))).trans (mul_le_mul_of_nonneg_left hLb (norm_nonneg _))
                      · simp; positivity
                  _ = ‖(apr a : ℂ)‖ * (((2 ^ (ν - 1) : ℕ) : ℝ) * (L : ℝ)) := by
                      rw [sum_const, Nat.card_Ioc, nsmul_eq_mul,
                        show 2 ^ ν - 2 ^ (ν - 1) = 2 ^ (ν - 1) by rw [show 2 ^ ν = 2 * 2 ^ (ν - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]; omega]; ring
            _ = (∑ a ∈ Ioc (2 ^ (μ - 1)) (2 ^ μ), ‖(apr a : ℂ)‖) * (((2 ^ (ν - 1) : ℕ) : ℝ) * (L : ℝ)) := (sum_mul _ _ _).symm
            _ ≤ (((2 ^ (μ - 1) : ℕ) : ℝ) * (L : ℝ) ^ 3) * (((2 ^ (ν - 1) : ℕ) : ℝ) * (L : ℝ)) := mul_le_mul_of_nonneg_right hsum_a (by positivity)
            _ = _ := by ring
        calc _ ≤ (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 8)) * (L : ℝ) ^ 4 := htriv.trans (mul_le_mul_of_nonneg_right hAB (by positivity))
          _ = (n : ℝ) * ((L : ℝ) ^ (-((A : ℝ) + 8)) * (L : ℝ) ^ 4) := by ring
          _ ≤ (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 3)) := by
              have h4 : (L : ℝ) ^ (-((A : ℝ) + 8)) * (L : ℝ) ^ 4 ≤ (L : ℝ) ^ (-((A : ℝ) + 3)) := by
                rw [← Real.rpow_natCast (L : ℝ) 4, ← Real.rpow_add hLpos]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith)
              exact mul_le_mul_of_nonneg_left h4 (by positivity)
          _ ≤ 24 * (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 3)) := by nlinarith [show (0 : ℝ) ≤ (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 3)) by positivity]
      · push Not at hdrop; by_cases hhi : L + 2 ≤ μ + ν
        · have hz : ∑ a ∈ Ioc (2 ^ (μ - 1)) (2 ^ μ), ∑ b ∈ Ioc (2 ^ (ν - 1)) (2 ^ ν),
              (if a * b ≤ x then (apr a : ℂ) * (Λ b : ℂ) * f (a * b) else 0) = 0 := by
            apply sum_eq_zero; intro a ha; apply sum_eq_zero; intro b hb
            have hAB : 2 ^ L ≤ 2 ^ (μ - 1) * 2 ^ (ν - 1) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
            have : 2 ^ (μ - 1) * 2 ^ (ν - 1) < a * b := Nat.mul_lt_mul'' (mem_Ioc.1 ha).1 (mem_Ioc.1 hb).1
            rw [if_neg (by omega)]
          rw [hz, norm_zero]; positivity
        · push Not at hhi
          rcases hbox2 μ ν hμ.1 hμ.2 hν.1 hν.2 (by omega) (by omega) with hP1 | hP2
          · have hW := typeII_box_11 hB hn hρA hM2 (by omega) (by omega) (by omega) hP1 α hα (fun a => (apr a : ℂ)) (fun b => (Λ b : ℂ))
              (fun a ha hle => hcba a (by have := (mem_Ioc.1 ha).1; have : 1 ≤ 2 ^ (μ - 1) := Nat.one_le_two_pow; omega) hle)
              (fun b hb hle => hcbΛ b (by have := (mem_Ioc.1 hb).1; have : 1 ≤ 2 ^ (ν - 1) := Nat.one_le_two_pow; omega) hle)
            refine hW.trans ?_
            have hexp : (L : ℝ) ^ (7.25 : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 12)) ≤ (L : ℝ) ^ (-((A : ℝ) + 3)) := by
              rw [← Real.rpow_add hLpos]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
            nlinarith [mul_le_mul_of_nonneg_left hexp (show (0 : ℝ) ≤ 22 * (n : ℝ) by positivity), show (0 : ℝ) ≤ (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 3)) by positivity]
          · rw [bilinear_swap_ite (2 ^ (μ - 1)) (2 ^ μ) (2 ^ (ν - 1)) (2 ^ ν) x (fun a => (apr a : ℂ)) (fun b => (Λ b : ℂ)) f]
            have hW := typeII_box_11 hB hn hρA hM2 (by omega) (by omega) (by omega) hP2 α hα (fun b => (Λ b : ℂ)) (fun a => (apr a : ℂ))
              (fun b hb hle => hcbΛ b (by have := (mem_Ioc.1 hb).1; have : 1 ≤ 2 ^ (ν - 1) := Nat.one_le_two_pow; omega) hle)
              (fun a ha hle => hcba a (by have := (mem_Ioc.1 ha).1; have : 1 ≤ 2 ^ (μ - 1) := Nat.one_le_two_pow; omega) hle)
            refine hW.trans ?_
            have hexp : (L : ℝ) ^ (7.25 : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 12)) ≤ (L : ℝ) ^ (-((A : ℝ) + 3)) := by
              rw [← Real.rpow_add hLpos]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
            nlinarith [mul_le_mul_of_nonneg_left hexp (show (0 : ℝ) ≤ 22 * (n : ℝ) by positivity), show (0 : ℝ) ≤ (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 3)) by positivity]
    calc _ ≤ ((Icc (lam + 1) L).card : ℝ) * ((Icc (lam + 1) L).card : ℝ) * (24 * (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 3))) := by
          refine ((norm_sum_le _ _).trans (sum_le_sum fun μ hμ => (norm_sum_le _ _).trans (sum_le_sum fun ν hν => hbox_le μ hμ ν hν))).trans (le_of_eq ?_)
          simp_rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ (L : ℝ) * (L : ℝ) * (24 * (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 3))) := by
          have hc : ((Icc (lam + 1) L).card : ℝ) ≤ (L : ℝ) := by rw [Nat.card_Icc]; exact_mod_cast (by omega : L + 1 - (lam + 1) ≤ L)
          exact mul_le_mul_of_nonneg_right (mul_le_mul hc hc (by positivity) (by positivity)) (by positivity)
      _ = 24 * (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 1)) := by
          have h2 : (L : ℝ) * (L : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 3)) = (L : ℝ) ^ (-((A : ℝ) + 1)) := by
            rw [show (L : ℝ) * (L : ℝ) = (L : ℝ) ^ (2 : ℝ) by rw [Real.rpow_two]; ring, ← Real.rpow_add hLpos]; congr 1; ring
          calc _ = 24 * (n : ℝ) * ((L : ℝ) * (L : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 3))) := by ring
            _ = _ := by rw [h2]
  rw [Sn_eq_sum_fNQ hn.2 α]; change ‖∑ m ∈ Icc 1 x, (Λ m : ℂ) * f m‖ ≤ _; rw [hV]
  set T1 := ∑ m ∈ Icc 1 U, (Λ m : ℂ) * f m
  set T2 := ∑ a ∈ Icc 1 U, ((moebius a : ℝ) : ℂ) * ∑ b ∈ Icc 1 (x / a), (Real.log (b : ℝ) : ℂ) * f (a * b)
  set T3 := ∑ a ∈ Icc 1 U, (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b)
  set T4 := ∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b)
  set T5 := ∑ a ∈ Ioc U x, (apr a : ℂ) * ∑ b ∈ (Ioc U x).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b)
  have htri : ‖T1 + T2 - T3 - T4 + T5‖ ≤ ‖T1‖ + ‖T2‖ + ‖T3‖ + ‖T4‖ + ‖T5‖ := by
    calc _ ≤ ‖T1 + T2 - T3 - T4‖ + ‖T5‖ := norm_add_le _ _
      _ ≤ (‖T1 + T2 - T3‖ + ‖T4‖) + ‖T5‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ((‖T1 + T2‖ + ‖T3‖) + ‖T4‖) + ‖T5‖ := add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
      _ ≤ (((‖T1‖ + ‖T2‖) + ‖T3‖) + ‖T4‖) + ‖T5‖ := add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl
      _ = _ := by ring
  have hnn : 0 ≤ (n : ℝ) * (L : ℝ) ^ (-((A : ℝ) + 1)) := by positivity
  linarith only [htri, hP1, hP2, hP3, hP4, hP5, hnn]

/-! ## Part 4: Explicit Row 2 (`prop:f26v2-row2`) at `ln L ≥ 2.30 × 10⁸` -/

/-- **Paper: D8 §8.2, Proposition `prop:f26v2-row2` (explicit threshold `ln L ≥ 2.30 × 10⁸`, unconditional)**:
For every `L` with `ln L ≥ 2.30 × 10⁸` and every `n ∈ [2^{L-1}, 2^L)` satisfying `Row2 n L`,
`∀ δ : ℝ, |δ| ≤ 0.04 → ‖Sn n (1/2 + δ)‖ ≤ n / L`. -/
theorem prop_f26v2_row2_explicit {L n : ℕ}
    (hlogL : 230 * 10 ^ 6 ≤ Real.log L) (hn : InRange n L) (hrow : Row2 n L) :
    ∀ δ : ℝ, |δ| ≤ 0.04 → ‖D8Coverage.Sn n (1 / 2 + δ)‖ ≤ (n : ℝ) / (L : ℝ) := by
  obtain ⟨hB, hW⟩ := big1_and_corWS_explicit hlogL hrow
  have hlin := hB.lin; have hℓ := hB.1
  have hLC : (69 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 69 ≤ L)
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hpow : (L : ℝ) * (L : ℝ) ^ (-((1 : ℝ) + 1)) = (L : ℝ) ^ (-(1 : ℝ)) := by
    rw [mul_comm, ← Real.rpow_add_one hLpos.ne']; congr 1; ring
  have hdiv : (n : ℝ) * (L : ℝ) ^ (-(1 : ℝ)) = (n : ℝ) / (L : ℝ) := by
    rw [Real.rpow_neg_one, div_eq_mul_inv]
  intro δ hδ
  have hα : |(1 / 2 + δ) - 1 / 2| ≤ 0.04 := by simpa using hδ
  have hbound : ‖D8Coverage.Sn n (1 / 2 + δ)‖ ≤ 69 * (n : ℝ) * (L : ℝ) ^ (-((1 : ℝ) + 1)) := by
    rcases hW with hW5 | hW14
    · obtain ⟨σ, ρ, hρA, hρL, hσ1, hσ2, hM0⟩ := hW5
      have hρL' : 1000 * ρ ≤ L := by
        have : ((1000 * ρ : ℕ) : ℝ) ≤ (L : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have hD : Delta 1 L = 1 * ell L + 8 * ell L := by unfold Delta; ring
      have hru : rhoA 1 L = 8 * (1 * ell L) + 96 * ell L := by unfold rhoA; ring
      have hE : ((2 * L / 3 : ℕ) : ℤ) * 3 ≤ 2 * L := by exact_mod_cast Nat.div_mul_le_self (2 * L) 3
      have hσ2' : (σ : ℤ) ≤ ((2 * L / 3 : ℕ) : ℤ) - 9 * ρ - (2 * ((1 * ell L : ℕ) : ℤ) + 10 * ell L) - 12 := by
        unfold sigmaMax at hσ2; push_cast at hσ2 ⊢; linarith
      have hcL2_lo : L ≤ 2 * cL2 L := by
        unfold cL2
        have : (L : ℝ) / 2 ≤ ⌈(L : ℝ) / 2⌉₊ := Nat.le_ceil _
        have : (L : ℝ) ≤ 2 * (⌈(L : ℝ) / 2⌉₊ : ℝ) := by linarith
        exact_mod_cast this
      have hcL2_hi : 2 * cL2 L ≤ L + 1 := by
        unfold cL2
        have : (⌈(L : ℝ) / 2⌉₊ : ℝ) < (L : ℝ) / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
        have : (2 * ⌈(L : ℝ) / 2⌉₊ : ℝ) < L + 2 := by linarith
        have : 2 * ⌈(L : ℝ) / 2⌉₊ < L + 2 := by exact_mod_cast this
        omega
      set lam := (L - 1) / 3
      have hlam3 : 3 * lam ≤ L - 1 ∧ L - 1 ≤ 3 * lam + 2 := ⟨by omega, by omega⟩
      exact vaughan_window_engine_11 hB hn hρA hM0 hM0 (lam := lam)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun μ ν hμ1 hμ2 hν1 hν2 hs1 hs2 => by
          by_cases hdrop : 2 * (lam : ℝ) + (ν : ℝ) ≤ (L : ℝ) - 1 - ((1 : ℝ) + 4) * Real.logb 2 L
          · exact Or.inl hdrop
          · right
            have hν_ge : ((L : ℝ) - 1) / 3 - ((1 : ℝ) + 4) * Real.logb 2 L - 1 ≤ (ν : ℝ) := by
              have hlamR : 3 * (lam : ℝ) ≤ (L : ℝ) - 1 := by
                have : (3 * lam : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by exact_mod_cast hlam3.1
                rw [Nat.cast_sub (by omega), Nat.cast_one] at this; linarith
              linarith
            by_cases hord : μ ≤ ν
            · left; refine w5_box_PCond hB hρA hρL hσ1 hσ2 hord hs1 hs2 (by omega) ?_
              have hR : ((L - 1 : ℕ) : ℝ) ≤ 3 * (lam : ℝ) + 2 := by exact_mod_cast hlam3.2
              rw [Nat.cast_sub (by omega), Nat.cast_one] at hR
              have hμR : (lam : ℝ) + 1 ≤ (μ : ℝ) := by exact_mod_cast hμ1
              have hlog0 : 0 ≤ ((1 : ℝ) + 4) * Real.logb 2 L := by
                have : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ L)); positivity
              linarith
            · right; exact w5_box_PCond hB hρA hρL hσ1 hσ2 (by omega) (by omega) (by omega) (by omega) hν_ge)
        (fun μ ν hμ1 hμ2 hν1 hν2 hs1 hs2 => by
          have hlog0 : 0 ≤ ((1 : ℝ) + 4) * Real.logb 2 L := by
            have : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ L)); positivity
          have hge : ∀ m : ℕ, lam + 1 ≤ m → ((L : ℝ) - 1) / 3 - ((1 : ℝ) + 4) * Real.logb 2 L - 1 ≤ (m : ℝ) := fun m hm => by
            have hR : ((L - 1 : ℕ) : ℝ) ≤ 3 * (lam : ℝ) + 2 := by exact_mod_cast hlam3.2
            rw [Nat.cast_sub (by omega), Nat.cast_one] at hR
            have hmR : (lam : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
            linarith
          by_cases hord : μ ≤ ν
          · left; exact w5_box_PCond hB hρA hρL hσ1 hσ2 hord hs1 hs2 (by omega) (hge μ hμ1)
          · right; exact w5_box_PCond hB hρA hρL hσ1 hσ2 (by omega) (by omega) (by omega) (by omega) (hge ν hν1))
        (1 / 2 + δ) hα
    · obtain ⟨σ₁, σ₂, ρ, hρA, hρL, hM1, hM2, h1, h2a, h2b, h2c⟩ := hW14
      have hρL' : 1000 * ρ ≤ L := by
        have : ((1000 * ρ : ℕ) : ℝ) ≤ (L : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have hD : Delta 1 L = 1 * ell L + 8 * ell L := by unfold Delta; ring
      have hru : rhoA 1 L = 8 * (1 * ell L) + 96 * ell L := by unfold rhoA; ring
      have hσ2_int : 4 * σ₂ + 3 * Delta 1 L + 22 * ρ + 24 + 2 * ell L ≤ 3 * L := by
        have : (4 * σ₂ + 3 * Delta 1 L + 22 * ρ + 24 + 2 * ell L : ℝ) ≤ 3 * L := by linarith
        exact_mod_cast this
      set lam := L - 5 - σ₁ - 4 * ρ
      exact vaughan_window_engine_11 hB hn hρA hM1 hM2 (lam := lam)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun μ ν hμ1 hμ2 hν1 hν2 hs1 hs2 => by
          right; by_cases hord : μ ≤ ν
          · right; exact w14_box_PCond hB hρA hρL h2a h2b h2c hord hs1 hs2 (by
              have : (ν : ℤ) ≤ (L : ℤ) - ((L : ℤ) - 5 - σ₁ - 4 * ρ) + 1 := by omega
              exact this.trans (by have := le_max_right (2 * ((L : ℤ) - 5 - σ₁ - 4 * ρ)) ((L : ℤ) - ((L : ℤ) - 5 - σ₁ - 4 * ρ)); omega))
          · left; exact w14_box_PCond hB hρA hρL h2a h2b h2c (by omega) (by omega) (by omega) (by
              have : (μ : ℤ) ≤ 2 * ((L : ℤ) - 5 - σ₁ - 4 * ρ) + 1 := by omega
              exact this.trans (by have := le_max_left (2 * ((L : ℤ) - 5 - σ₁ - 4 * ρ)) ((L : ℤ) - ((L : ℤ) - 5 - σ₁ - 4 * ρ)); omega)))
        (fun μ ν hμ1 hμ2 hν1 hν2 hs1 hs2 => by
          by_cases hord : μ ≤ ν
          · right; exact w14_box_PCond hB hρA hρL h2a h2b h2c hord hs1 hs2 (by
              have : (ν : ℤ) ≤ (L : ℤ) - ((L : ℤ) - 5 - σ₁ - 4 * ρ) + 1 := by omega
              exact this.trans (by have := le_max_right (2 * ((L : ℤ) - 5 - σ₁ - 4 * ρ)) ((L : ℤ) - ((L : ℤ) - 5 - σ₁ - 4 * ρ)); omega))
          · left; exact w14_box_PCond hB hρA hρL h2a h2b h2c (by omega) (by omega) (by omega) (by
              have : (μ : ℤ) ≤ (L : ℤ) - ((L : ℤ) - 5 - σ₁ - 4 * ρ) + 1 := by omega
              exact this.trans (by have := le_max_right (2 * ((L : ℤ) - 5 - σ₁ - 4 * ρ)) ((L : ℤ) - ((L : ℤ) - 5 - σ₁ - 4 * ρ)); omega)))
        (1 / 2 + δ) hα
  calc ‖D8Coverage.Sn n (1 / 2 + δ)‖
      ≤ 69 * (n : ℝ) * (L : ℝ) ^ (-((1 : ℝ) + 1)) := hbound
    _ ≤ (L : ℝ) * (n : ℝ) * (L : ℝ) ^ (-((1 : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLC (by positivity)) (by positivity)
    _ = (n : ℝ) * ((L : ℝ) * (L : ℝ) ^ (-((1 : ℝ) + 1))) := by ring
    _ = (n : ℝ) / (L : ℝ) := by rw [hpow, hdiv]

#print axioms prop_f26v2_row2_explicit

end DigitSums.D8Sec8Row2
