/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Paper D8 Subsection 6.7, Theorem 6.48 (`pvcc-thm:asymptotic-base2`),
wired completely from published inputs ONLY — ZERO paper-step hypotheses:
- `DigitSums.P1` (Mauduit–Rivat)
- `DigitSums.D1Main.P5` (Chebyshev upper bound)
- `DigitSums.D8TheoremRpoly.P6` (MTW Prop. 4.6)
- `DigitSums.D8TheoremRpoly.FL` (IK Lemma 6.3)
- `DigitSums.D8TheoremRpoly.P7` (Mertens' third theorem)
- `DigitSums.D8TheoremRpoly3.NoRealZeroSmallConductor` (no real zeros for `q ∈ {1,4,8}`)
- `DigitSums.D8TheoremRpoly10.LandauPageComplex` (McCurley 1984, Thm. 1)
-/
import Mathlib
import DigitSums.D8Asymptotic
import DigitSums.D8TheoremZProof
import DigitSums.D8TheoremRpoly13
import DigitSums.D8Windows8
import DigitSums.D8RowB2o
import DigitSums.D8RowMidband10
import DigitSums.D8RowResidual10

set_option autoImplicit false

namespace DigitSums.D8AsymptoticWired

open Finset Real ArithmeticFunction DigitSums DigitSums.D8Coverage DigitSums.D8Interfaces
  DigitSums.D8Asymptotic
open Filter Topology

/-! ## 1. Helper identifications between `D5`/`D8` definitions -/

private lemma Nodd_eq_Zcount (n : ℕ) : D5EveryGRH.Nodd n = Zcount n := by
  have h1 : D5EveryGRH.Nodd n =
      ((Finset.range n).filter (fun u => u % 2 = 1 ∧ D5TheoremG.Dz n u = 0)).card := rfl
  rw [h1]
  unfold Zcount
  apply congrArg Finset.card
  ext m
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico,
    D5TheoremG.Dz, Nat.odd_iff]
  constructor
  · rintro ⟨hm, hodd, hd⟩
    exact ⟨⟨by omega, hm⟩, hodd, by omega⟩
  · rintro ⟨⟨_, hm⟩, hodd, hs⟩
    exact ⟨hm, hodd, by omega⟩

private lemma D5Jsum_eq_D8Jsum (n : ℕ) : D5TheoremJ.Jsum n = D8Assembly.Jsum n := by
  unfold D5TheoremJ.Jsum D8Assembly.Jsum
  rw [← sum_subset (s₁ := Ico 1 n) (s₂ := range n)
    (fun m hm => mem_range.2 (mem_Ico.1 hm).2)
    (fun m hm hnot => by
      have : m = 0 := by simp only [mem_range, mem_Ico] at hm hnot; omega
      subst this; simp)]
  refine sum_congr rfl fun m _ => ?_
  unfold D5TheoremG.Dz
  by_cases h : s m = s (n - m)
  · simp [h]
  · have hne : (s m : ℤ) - s (n - m) ≠ 0 := by omega
    simp [h, hne]

private lemma Lof_of_inRange {n L : ℕ} (hL : 1 ≤ L) (hn : InRange n L) : Lof n = L := by
  unfold Lof
  have h1 : L - 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn.1
  have h2 : Nat.log 2 n < L := Nat.log_lt_of_lt_pow (by
    have := Nat.one_le_two_pow (n := L - 1); have := hn.1; omega) hn.2
  omega

private lemma BN_le_two_div_L {L : ℕ} (hL : 200 ≤ L) : D8Assembly.BN L ≤ 2 / (L : ℝ) := by
  have hLr : (200 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  set l := Real.log L with hl
  have hl0 : 0 ≤ l := Real.log_natCast_nonneg L
  have hl_le : l ≤ (L : ℝ) / 33 := by
    have h100 : Real.log ((L : ℝ) / 100) ≤ (L : ℝ) / 100 - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    have hlog100 : Real.log 100 ≤ 5 := by
      have : (100 : ℝ) ≤ Real.exp 5 := by
        have h2e : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc (100 : ℝ) ≤ (2.7 : ℝ) ^ 5 := by norm_num
          _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h2e 5
          _ = Real.exp 5 := by rw [← Real.exp_natCast_mul]; norm_num
      exact (Real.log_le_iff_le_exp (by norm_num)).2 this
    have hsplit : l = Real.log ((L : ℝ) / 100) + Real.log 100 := by
      rw [← Real.log_mul (by linarith) (by norm_num), hl]; congr 1; ring
    linarith
  have e1 : (L : ℝ) ^ 10 = Real.exp (10 * l) := by
    rw [hl, show (10 : ℝ) * Real.log L = ((10 : ℕ) : ℝ) * Real.log L by norm_num,
      ← Real.log_pow, Real.exp_log (by positivity)]
  have e2 : (2 : ℝ) / L = 2 * Real.exp (-l) := by
    rw [hl, Real.exp_neg, Real.exp_log hL0, div_eq_mul_inv]
  have e3 : 11 * (l / L) * ((L : ℝ) - 2) = 11 * l - 22 * (l / L) := by field_simp; ring
  have h22 : 22 * (l / L) ≤ 22 / 33 := by
    rw [mul_div_assoc', div_le_iff₀ hL0]; linarith
  have hexp2 : Real.exp (22 / 33 : ℝ) ≤ 2 := by
    have h1 : (22 / 33 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    calc Real.exp (22 / 33 : ℝ) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 h1
      _ = 2 := Real.exp_log (by norm_num)
  unfold D8Assembly.BN
  rw [e1, e2, e3, ← Real.exp_add]
  have hrew : Real.exp (10 * l + -(11 * l - 22 * (l / L))) = Real.exp (22 * (l / L)) * Real.exp (-l) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hrew]
  exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.2 h22).trans hexp2) (Real.exp_pos _).le

/-! ## 2. Active-regime asymptotic bound from a peak-1/2 bound -/

/-- In the active regime `T(n) > L^κ`, any bound `|S_n(1/2 + β)| ≤ C_h n / L` on `|β| ≤ η`
(with `K > 0`, `K² ≥ 2^34 · 11`) combined with `ThmZ`, `D8TheoremNI.thmNWith`, and Lemma 6.47(a,b)
yields `|primeSum n - 2 Z(n)| ≤ C_tot n / L` for all sufficiently large `L`. -/
theorem asymptotic_of_half_bound (hZ : ThmZ) {κ K C_h : ℝ} (hκ : 0 < κ) (hK0 : 0 < K)
    (hK : 2 ^ 34 * 11 ≤ K ^ 2) (hCh : 0 ≤ C_h) :
    ∃ C_tot : ℝ, 0 ≤ C_tot ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L →
      (L : ℝ) ^ κ < (Ttot n L : ℝ) →
      (∀ β : ℝ, |β| ≤ D8Assembly.eta K L → ‖D8Coverage.Sn n (1 / 2 + β)‖ ≤ C_h * n / (L : ℝ)) →
      |D8Coverage.primeSum n - 2 * (Zcount n : ℝ)| ≤ C_tot * n / (L : ℝ) := by
  obtain ⟨CZ, LZ, hCZ⟩ := hZ K 1 hK0 one_pos
  set C_tot : ℝ := max CZ 0 + 15000 + C_h with hCtot
  have ev_eta : ∀ᶠ L : ℕ in atTop, D8Assembly.eta K L < 1 / (120 * π) :=
    (tendsto_order.1 (D8Assembly.tendsto_eta K)).2 (1 / (120 * π)) (by positivity)
  have ev_log_pow : ∀ᶠ L : ℕ in atTop, Real.log L ≤ 0.05 * (L : ℝ) ^ κ := by
    have h := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) hκ).bound (by norm_num : (0 : ℝ) < 0.05)
    have h' := tendsto_natCast_atTop_atTop.eventually (h.and (eventually_ge_atTop (1 : ℝ)))
    filter_upwards [h'] with L ⟨hL, h1⟩
    rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hL
    exact (le_abs_self _).trans hL
  have ev_L4 : ∀ᶠ L : ℕ in atTop, (8 : ℝ) * (L : ℝ) ^ 4 ≤ 2 ^ L := by
    have h := tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1 : ℝ) < 2)
    filter_upwards [(tendsto_order.1 h).2 (1 / 8) (by norm_num)] with L hL
    have h2 : (0 : ℝ) < 2 ^ L := by positivity
    rw [div_lt_iff₀ h2] at hL; nlinarith
  have ev_κ : ∀ᶠ L : ℕ in atTop, (100 : ℝ) ≤ (L : ℝ) ^ κ :=
    ((tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 100)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1
    ((((eventually_ge_atTop (max LZ 200)).and ev_eta).and (ev_log_pow.and ev_L4)).and ev_κ)
  refine ⟨C_tot, by positivity, L₀, fun L hL n hn hT hhalf => ?_⟩
  obtain ⟨⟨⟨hLmax, hη_pi⟩, hlogκ, hL4⟩, hLκ100⟩ := hL₀ L hL
  have hLZ : LZ ≤ L := le_trans (le_max_left _ _) hLmax
  have hL100 : 200 ≤ L := le_trans (le_max_right _ _) hLmax
  have hLr : (200 : ℝ) ≤ L := by exact_mod_cast hL100
  have hL0 : (0 : ℝ) < L := by linarith
  have hn_ge_half : (2 : ℝ) ^ L ≤ 2 * (n : ℝ) := by
    have h1 : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast hn.1
    have h2 : (2 : ℝ) ^ L = 2 * (2 : ℝ) ^ (L - 1) := by rw [← pow_succ', show L - 1 + 1 = L by omega]
    linarith
  have hn_pos : (0 : ℝ) < n := by linarith [show (0 : ℝ) < 2 ^ L by positivity]
  have hη0 : 0 ≤ D8Assembly.eta K L := D8Assembly.eta_nonneg hK0.le L
  have hη8 : D8Assembly.eta K L ≤ 1 / 8 := by
    have : 1 / (120 * π) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Real.pi_gt_three]
    linarith
  -- Peak 0: `ThmZ` at `(K, 1)`
  have hB0 : ∀ α : ℝ, |α| ≤ D8Assembly.eta K L → ‖D8Coverage.Sn n α - Mn n α‖ ≤ max CZ 0 * n / (L : ℝ) := by
    intro α hα
    have hLof : Lof n = L := Lof_of_inRange (by omega) hn
    have h1 := hCZ n (by rw [hLof]; exact hLZ) α (by rw [hLof]; exact hα)
    rw [hLof, Real.rpow_neg_one, ← div_eq_mul_inv] at h1
    have hMn : Mn n α = 2 * ∑ m ∈ (Ico 1 n).filter Odd, e (α * Dn n m) := rfl
    rw [hMn]
    refine h1.trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hn_pos.le) hL0.le
  -- Band `‖2α‖ ≥ 2η`: `Sn` via `thmNWith`, `Mn` via `lem_int_active_a`
  have hB1 : ∀ α : ℝ, 2 * D8Assembly.eta K L ≤ distInt (2 * α) → ‖D8Coverage.Sn n α‖ ≤ 14136 * n / (L : ℝ) := by
    intro α hα
    have h1 := D8Assembly.norm_Sn_band D8TheoremNI.thmNWith hK (by omega) hn hα hK0.le
    rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 7068)] at h1
    have h2 := BN_le_two_div_L hL100
    calc ‖D8Coverage.Sn n α‖ ≤ 7068 * n * D8Assembly.BN L := h1
      _ ≤ 7068 * n * (2 / L) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 14136 * n / L := by ring
  have hB2 : ∀ α : ℝ, 2 * D8Assembly.eta K L ≤ distInt (2 * α) → ‖Mn n α‖ ≤ 4 * n / (L : ℝ) := by
    intro α hα
    have h1 := lem_int_active_a (by omega) hn.2 α
    have hq0 : 0 ≤ Real.log L / L := div_nonneg (Real.log_natCast_nonneg L) hL0.le
    have hd2 : 4 * K ^ 2 * (Real.log L / L) ≤ distInt (2 * α) ^ 2 := by
      have hsq : (2 * D8Assembly.eta K L) ^ 2 ≤ distInt (2 * α) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hα 2
      have he : (2 * D8Assembly.eta K L) ^ 2 = 4 * K ^ 2 * (Real.log L / L) := by
        unfold D8Assembly.eta; rw [mul_pow, mul_pow, Real.sq_sqrt hq0]; ring
      linarith
    have hfloor : (L : ℝ) / 4 ≤ (((L - 1) / 2 : ℕ) : ℝ) := by
      have h1' : L - 1 ≤ 2 * ((L - 1) / 2) + 1 := by omega
      have h2' : ((L - 1 : ℕ) : ℝ) ≤ 2 * (((L - 1) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1'
      rw [Nat.cast_sub (by omega), Nat.cast_one] at h2'; linarith
    have hexp_le : Real.exp (-2 * distInt (2 * α) ^ 2 * (((L - 1) / 2 : ℕ) : ℝ)) ≤ 1 / (L : ℝ) := by
      rw [one_div, ← Real.exp_log hL0, ← Real.exp_neg]
      apply Real.exp_le_exp.2
      have hprod : 2 * Real.log L ≤ 2 * distInt (2 * α) ^ 2 * (((L - 1) / 2 : ℕ) : ℝ) := by
        have hstep1 : 2 * (4 * K ^ 2 * (Real.log L / L)) * (L / 4) ≤
            2 * distInt (2 * α) ^ 2 * (((L - 1) / 2 : ℕ) : ℝ) := by gcongr
        have hstep2 : 2 * (4 * K ^ 2 * (Real.log L / L)) * (L / 4) = 2 * K ^ 2 * Real.log L := by
          field_simp
        rw [hstep2] at hstep1
        have hK1 : 1 ≤ K ^ 2 := le_trans (by norm_num) hK
        have hlog0 : 0 ≤ Real.log L := Real.log_natCast_nonneg L
        nlinarith
      linarith [Real.log_natCast_nonneg L]
    have h2le : (2 : ℝ) ≤ 2 * n / (L : ℝ) := by
      rw [le_div_iff₀ hL0]
      have h2L_ge : (2 : ℝ) * L ≤ 2 ^ L := by
        have hL3 : (1 : ℝ) ≤ (L : ℝ) ^ 3 := one_le_pow₀ (by linarith)
        nlinarith
      linarith
    calc ‖Mn n α‖ ≤ 2 + 2 ^ L * (1 / L) := h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hexp_le (by positivity)))
      _ ≤ 2 * n / L + (2 * n) * (1 / L) := by gcongr
      _ = 4 * n / L := by ring
  -- Peak `1/2`: `Mn` via `lem_int_active_b`
  have hB4 : ∀ β : ℝ, |β| ≤ D8Assembly.eta K L → ‖Mn n (1 / 2 + β)‖ ≤ 6 * n / (L : ℝ) := by
    intro β hβ
    have h1 := lem_int_active_b (by omega) hn.2 (hβ.trans hη_pi.le)
    have h45 : (4 / 5 : ℝ) ^ (Ttot n L / 3) ≤ 1 / (L : ℝ) := by
      have hdiv : (L : ℝ) ^ κ / 3 - 1 ≤ ((Ttot n L / 3 : ℕ) : ℝ) := by
        have h1' : Ttot n L ≤ 3 * (Ttot n L / 3) + 2 := by omega
        have h2' : (Ttot n L : ℝ) ≤ 3 * ((Ttot n L / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast h1'
        linarith
      have h45_exp : (4 / 5 : ℝ) ≤ Real.exp (-0.2 : ℝ) := by
        linarith [Real.add_one_le_exp (-0.2 : ℝ)]
      have hexp1 : (4 / 5 : ℝ) ^ (Ttot n L / 3) ≤ Real.exp (-0.2 * ((L : ℝ) ^ κ / 3 - 1)) := by
        calc (4 / 5 : ℝ) ^ (Ttot n L / 3)
            ≤ (Real.exp (-0.2 : ℝ)) ^ (Ttot n L / 3) := pow_le_pow_left₀ (by norm_num) h45_exp _
          _ = Real.exp (-0.2 * ((Ttot n L / 3 : ℕ) : ℝ)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
          _ ≤ Real.exp (-0.2 * ((L : ℝ) ^ κ / 3 - 1)) := Real.exp_le_exp.2 (by linarith only [hdiv])
      calc (4 / 5 : ℝ) ^ (Ttot n L / 3) ≤ Real.exp (-0.2 * ((L : ℝ) ^ κ / 3 - 1)) := hexp1
        _ ≤ Real.exp (-Real.log L) := Real.exp_le_exp.2 (by linarith only [hlogκ, hLκ100])
        _ = 1 / (L : ℝ) := by rw [Real.exp_neg, Real.exp_log hL0, one_div]
    have h2le : (2 : ℝ) ≤ 2 * n / (L : ℝ) := by
      rw [le_div_iff₀ hL0]
      have hL3 : (1 : ℝ) ≤ (L : ℝ) ^ 3 := one_le_pow₀ (by linarith)
      nlinarith
    have h2L1 : (2 : ℝ) ^ (L + 1) ≤ 4 * n := by rw [pow_succ]; linarith
    calc ‖Mn n (1 / 2 + β)‖ ≤ 2 + 2 ^ (L + 1) * (1 / L) :=
          h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h45 (by positivity)))
      _ ≤ 2 * n / L + (4 * n) * (1 / L) := by gcongr
      _ = 6 * n / L := by ring
  -- Combine via `asymptotic_single_ineq`
  have hsingle := asymptotic_single_ineq (by omega) hn hη0 hη8 hB0 hB1 hB2 hhalf hB4
  have hpp : 2 * Real.sqrt n * L ≤ n / (L : ℝ) := by
    have hsq : (2 * Real.sqrt n * L) ^ 2 ≤ (n / (L : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le, div_pow, le_div_iff₀ (by positivity)]
      have h4L4 : 4 * (L : ℝ) ^ 4 ≤ n := by linarith
      nlinarith
    nlinarith [show 0 ≤ 2 * Real.sqrt n * L by positivity, show 0 ≤ (n : ℝ) / L by positivity]
  have h2η1 : 2 * D8Assembly.eta K L ≤ 1 := by linarith
  have ht1 : 2 * D8Assembly.eta K L * (max CZ 0 * n / L) ≤ max CZ 0 * n / L :=
    mul_le_of_le_one_left (by positivity) h2η1
  have ht2 : 2 * D8Assembly.eta K L * (C_h * n / L + 6 * n / L) ≤ C_h * n / L + 6 * n / L :=
    mul_le_of_le_one_left (by positivity) h2η1
  have hCtot_eq : C_tot * n / L = max CZ 0 * n / L + 15000 * n / L + C_h * n / L := by
    rw [hCtot]; ring
  have hnL_nn : 0 ≤ (n : ℝ) / L := by positivity
  have h15000 : (14136 * (n : ℝ) / L + 4 * n / L) + 6 * n / L + n / L ≤ 15000 * n / L := by
    have hdiff : 15000 * (n : ℝ) / L - ((14136 * n / L + 4 * n / L) + 6 * n / L + n / L) = 853 * (n / L) := by ring
    linarith only [hdiff, hnL_nn]
  linarith only [hsingle, hpp, ht1, ht2, hCtot_eq, h15000]

/-! ## 3. Theorem 6.48 (`pvcc-thm:asymptotic-base2`) from published inputs only -/

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
/-- **Paper: D8 Subsection 6.7, Theorem 6.48 (`pvcc-thm:asymptotic-base2`)**, wired completely
from published inputs ONLY (`P1, P5, P6, FL, P7, NoRealZeroSmallConductor, LandauPageComplex`),
with ZERO paper-step hypotheses:
1. Exact zero-count cases: `n = 2^k - 1` (`k` odd) and `n = 4^m` (`m ≥ 2`) have
   `primeSum n = 0 ∧ Zcount n = 0`.
2. Uniform asymptotic formula for ALL large `n`:
   `|∑_{p < n, s(p) = s(n-p)} log p - 2 Z(n)| ≤ C n / L`.
3. Relative asymptotic for all non-exceptional large `n` (combining (2) with `Z(n) ≥ 2^L/(36√L)`):
   `|primeSum n / (2 Z(n)) - 1| ≤ 18 C / √L`. -/
theorem thm_asymptotic_base2
    (h1 : DigitSums.P1) (h5 : D1Main.P5) (h6 : D8TheoremRpoly.P6) (hFL : D8TheoremRpoly.FL)
    (h7 : D8TheoremRpoly.P7) (hNR : D8TheoremRpoly3.NoRealZeroSmallConductor)
    (hLP : D8TheoremRpoly10.LandauPageComplex) :
    (∀ k : ℕ, Odd k → D8Coverage.primeSum (2 ^ k - 1) = 0 ∧ Zcount (2 ^ k - 1) = 0) ∧
    (∀ m : ℕ, 2 ≤ m → D8Coverage.primeSum (4 ^ m) = 0 ∧ Zcount (4 ^ m) = 0) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L →
      |D8Coverage.primeSum n - 2 * (Zcount n : ℝ)| ≤ C * n / (L : ℝ) ∧
      (NonExc n → |D8Coverage.primeSum n / (2 * (Zcount n : ℝ)) - 1| ≤ 18 * C / Real.sqrt L)) := by
  refine ⟨fun _ hk => exc_mersenne_zero hk, fun _ hm => exc_four_pow_zero hm, ?_⟩
  -- Published-only Theorem Z and Theorem R^poly
  have hZ : ThmZ := D8TheoremZProof.thmZ_of_published h6 hFL h7 hNR hLP
  obtain ⟨κ₀, hκ₀, ⟨hRpolyA, _⟩, _⟩ := D8TheoremRpoly13.thmRpoly_of_published h1 h5 h6 hFL h7 hNR hLP
  set κ := min κ₀ (1 / 4 : ℝ) with hκdef
  have hκ0 : 0 < κ := lt_min hκ₀ (by norm_num)
  have hκ4 : κ ≤ 1 / 4 := min_le_right _ _
  have hκ_le : κ ≤ κ₀ := min_le_left _ _
  -- Coverage over Rows 1–5 with `C_IV = 3 · 2^90`, `C₄ = 1`, `T₂ = D8RowB2.T2B2`
  set C_IV : ℝ := 3 * 2 ^ 90
  have hT₂ : ∃ L₁ : ℕ, ∀ L ≥ L₁, D8RowB2.T2B2 L ≤ C_IV * Real.log L ^ 4 :=
    ⟨3, fun L hL => D8RowB2.T2B2_le L (by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have : (3 : ℝ) ≤ L := by exact_mod_cast hL
      linarith [Real.exp_one_lt_d9])⟩
  obtain ⟨Lc, hc⟩ := D8Coverage.coverage κ C_IV 1 D8RowB2.T2B2 hT₂
  -- Row 1: `RpolyAsymp κ₀` at `A = 1`
  obtain ⟨CR1, hR1⟩ := hRpolyA
  obtain ⟨LR1, hLR1⟩ := hR1 1 le_rfl
  -- Row 2: `WSNearHalf 1` (unconditional via `D8Windows8`)
  obtain ⟨LW2, hLW2⟩ := D8Windows.wsNearHalf_of 1 (D8Windows8.thmW5 1) (D8Windows8.thmW14 1)
  have hK2 : (2 : ℝ) ^ 34 * 11 ≤ (2 ^ 19) ^ 2 := by norm_num
  obtain ⟨CA2, hCA2_nn, LA2, hLA2⟩ := asymptotic_of_half_bound hZ hκ0 (by norm_num : (0 : ℝ) < 2 ^ 19) hK2 zero_le_one
  have ev_eta2 : ∀ᶠ L : ℕ in atTop, D8Assembly.eta (2 ^ 19) L < 0.04 :=
    (tendsto_order.1 (D8Assembly.tendsto_eta (2 ^ 19))).2 0.04 (by norm_num)
  obtain ⟨Lη2, hLη2⟩ := eventually_atTop.1 ev_eta2
  -- Row 3: `CorB2 T2B2` (unconditional via `D8RowB2o.thmBsup`)
  obtain ⟨LB3, hLB3⟩ := D8RowB2.corB2_of_thmB D8RowB2o.thmBsup
  have hK3 : (2 : ℝ) ^ 34 * 11 ≤ (2 ^ 17 * Real.sqrt 11) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  obtain ⟨CA3, hCA3_nn, LA3, hLA3⟩ := asymptotic_of_half_bound hZ hκ0 (by positivity) hK3 (by norm_num : (0 : ℝ) ≤ 4)
  -- Row 4: `MidBand (C_IV + 1) 1` (unconditional via `D8RowMidband10.midBand_one`)
  obtain ⟨CM4, hCM4_nn, LM4, hLM4⟩ := D8RowMidband10.midBand_one (C_IV + 1)
  have hK4 : (2 : ℝ) ^ 34 * 11 ≤ (5 * 10 ^ 5) ^ 2 := by norm_num
  obtain ⟨CA4, hCA4_nn, LA4, hLA4⟩ := asymptotic_of_half_bound hZ hκ0 (by norm_num) hK4 hCM4_nn
  -- Row 5: `NearHalf n L (5*10^5) CM5` (unconditional via `row5_config` + `propHbot` + `peelTransfer_of_taylor`)
  obtain ⟨Lcfg5, hcfg5⟩ := D8RowResidual.row5_config (C₀ := C_IV + 1) (C₄ := 1) hκ0 (by positivity) one_pos
  obtain ⟨Ch5, LH5, hLH5⟩ := D8RowResidual10.propHbot κ hκ0 hκ4
  have hPeel5 : D8RowResidual.PeelTransfer κ 1 :=
    D8RowResidual2.peelTransfer_of_taylor hκ0 one_pos (D8RowResidual4.taylorSplit_all _ _)
  obtain ⟨CM5, hCM5_nn, LP5, hLP5⟩ := hPeel5 Ch5
  obtain ⟨CA5, hCA5_nn, LA5, hLA5⟩ := asymptotic_of_half_bound hZ hκ0 (by norm_num) hK4 hCM5_nn
  -- Prime-power bound `8 L^4 ≤ 2^L` for Row 1
  have ev_L4 : ∀ᶠ L : ℕ in atTop, (8 : ℝ) * (L : ℝ) ^ 4 ≤ 2 ^ L := by
    have h := tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1 : ℝ) < 2)
    filter_upwards [(tendsto_order.1 h).2 (1 / 8) (by norm_num)] with L hL
    have h2 : (0 : ℝ) < 2 ^ L := by positivity
    rw [div_lt_iff₀ h2] at hL; nlinarith
  obtain ⟨LL4, hLL4⟩ := eventually_atTop.1 ev_L4
  -- Uniform constant and threshold
  set C := max (max (2 * |CR1| + 1) CA2) (max CA3 (max CA4 CA5)) with hCdef
  have hC_nn : 0 ≤ C := le_trans (by positivity) (le_trans (le_max_left _ _) (le_max_left _ _))
  set L₀ := max (max (max Lc LR1) (max (max LW2 LA2) Lη2))
    (max (max (max LB3 LA3) (max LM4 LA4)) (max (max (max Lcfg5 LH5) (max LP5 LA5)) (max LL4 100)))
  refine ⟨C, hC_nn, L₀, fun L hL n hn => ?_⟩
  simp only [L₀, ge_iff_le, max_le_iff] at hL
  obtain ⟨⟨⟨hLc, hLR1'⟩, ⟨hLW2', hLA2'⟩, hLη2'⟩, ⟨⟨hLB3', hLA3'⟩, hLM4', hLA4'⟩, ⟨⟨hLcfg5', hLH5'⟩, hLP5', hLA5'⟩, hLL4', hL100⟩ := hL
  have hL1r : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL0 : (0 : ℝ) < L := by linarith
  have hn_pos : (0 : ℝ) < n := by
    have : 1 ≤ 2 ^ (L - 1) := Nat.one_le_two_pow
    exact_mod_cast (by have := hn.1; omega : 0 < n)
  have h2L_le_2n : (2 : ℝ) ^ L ≤ 2 * n := by
    have h1 : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast hn.1
    have h2 : (2 : ℝ) ^ L = 2 * (2 : ℝ) ^ (L - 1) := by rw [← pow_succ', show L - 1 + 1 = L by omega]
    linarith
  -- Step 1: Prove `|primeSum n - 2 * Zcount n| ≤ C * n / L` by splitting on `Row1 ∨ ... ∨ Row5`
  have hasymp : |D8Coverage.primeSum n - 2 * (Zcount n : ℝ)| ≤ C * n / (L : ℝ) := by
    by_cases hRow1 : Row1 κ n L
    · -- Row 1: `Ttot n L ≤ L^κ ≤ L^{κ₀}`
      have hTκ0 : (Ttot n L : ℝ) ≤ (L : ℝ) ^ κ₀ :=
        hRow1.trans (Real.rpow_le_rpow_of_exponent_le hL1r hκ_le)
      have hJ := hLR1 L hLR1' n hn hTκ0
      rw [D5Jsum_eq_D8Jsum, Nodd_eq_Zcount, Real.rpow_neg_one, ← div_eq_mul_inv] at hJ
      have hn2 : 2 ≤ n := le_trans (by norm_num : 2 ≤ 2 ^ 2)
        (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hn.1)
      have hpp1 : D8Coverage.primeSum n ≤ D8Assembly.Jsum n := by
        rw [D8Assembly.primeSum_eq_Ico]; unfold D8Assembly.Jsum; rw [sum_filter]
        refine sum_le_sum fun u _ => ?_
        by_cases hp : u.Prime
        · rw [vonMangoldt_apply_prime hp]; by_cases hs : s u = s (n - u) <;> simp [hp, hs]
        · simp [hp]; by_cases hs : s u = s (n - u) <;> simp [hs, vonMangoldt_nonneg]
      have hpp2 : D8Assembly.Jsum n - D8Coverage.primeSum n ≤ 2 * Real.sqrt n * L :=
        le_trans (by linarith [D8Assembly.Jsum_le n]) (D8Assembly.psi_sub_theta_le_L hn2 hn.2)
      have hpp3 : 2 * Real.sqrt n * L ≤ n / (L : ℝ) := by
        have h4L4 : 4 * (L : ℝ) ^ 4 ≤ n := by linarith [hLL4 L hLL4']
        have hsq : (2 * Real.sqrt n * L) ^ 2 ≤ (n / (L : ℝ)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le, div_pow, le_div_iff₀ (by positivity)]
          nlinarith
        nlinarith [show 0 ≤ 2 * Real.sqrt n * L by positivity, show 0 ≤ (n : ℝ) / L by positivity]
      have hJ' : |D8Assembly.Jsum n - 2 * (Zcount n : ℝ)| ≤ 2 * |CR1| * n / (L : ℝ) := by
        refine hJ.trans ?_
        have h1' : CR1 * (2 : ℝ) ^ L ≤ |CR1| * (2 * n) :=
          mul_le_mul (le_abs_self CR1) h2L_le_2n (by positivity) (abs_nonneg _)
        rw [show 2 * |CR1| * n = |CR1| * (2 * n) by ring]
        exact div_le_div_of_nonneg_right h1' hL0.le
      have htri : |D8Coverage.primeSum n - 2 * (Zcount n : ℝ)| ≤ (2 * |CR1| + 1) * n / (L : ℝ) := by
        have hsplit : D8Coverage.primeSum n - 2 * (Zcount n : ℝ) =
            (D8Assembly.Jsum n - 2 * (Zcount n : ℝ)) - (D8Assembly.Jsum n - D8Coverage.primeSum n) := by ring
        rw [hsplit]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (by linarith : 0 ≤ D8Assembly.Jsum n - D8Coverage.primeSum n)]
        have : (2 * |CR1| + 1) * n / L = 2 * |CR1| * n / L + n / L := by ring
        linarith
      refine htri.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hn_pos.le) hL0.le)
      exact le_trans (le_max_left _ _) (le_max_left _ _)
    · -- Active regime: `Ttot n L > L^κ`
      have hTgt : (L : ℝ) ^ κ < (Ttot n L : ℝ) := by unfold Row1 at hRow1; push Not at hRow1; exact hRow1
      rcases hc L hLc n with r1 | r2 | r3 | r4 | r5
      · exact absurd r1 hRow1
      · -- Row 2
        have hW := hLW2 L hLW2' n hn (by
          have := D8Coverage.row2_imp_WS r2
          unfold cWS at this; norm_num at this ⊢; linarith)
        have hhalf : ∀ β : ℝ, |β| ≤ D8Assembly.eta (2 ^ 19) L → ‖D8Coverage.Sn n (1 / 2 + β)‖ ≤ 1 * n / (L : ℝ) := by
          intro β hβ
          simpa using hW β (hβ.trans (hLη2 L hLη2').le)
        refine (hLA2 L hLA2' n hn hTgt hhalf).trans ?_
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_trans (le_max_right _ _) (le_max_left _ _)) hn_pos.le) hL0.le
      · -- Row 3
        have r3' := D8Coverage.row3_imp_Tp r3
        have hNH := hLB3 L hLB3' n hn r3'.1 r3'.2
        have hhalf : ∀ β : ℝ, |β| ≤ D8Assembly.eta (2 ^ 17 * Real.sqrt 11) L → ‖D8Coverage.Sn n (1 / 2 + β)‖ ≤ 4 * n / (L : ℝ) := by
          intro β hβ
          refine (hNH β hβ).trans ?_
          exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hn_pos.le) hL0 (le_self_pow₀ hL1r (by norm_num))
        refine (hLA3 L hLA3' n hn hTgt hhalf).trans ?_
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_trans (le_max_left _ _) (le_max_right _ _)) hn_pos.le) hL0.le
      · -- Row 4
        have hNH := hLM4 L hLM4' n hn r4.1 r4.2
        have hhalf : ∀ β : ℝ, |β| ≤ D8Assembly.eta (5 * 10 ^ 5) L → ‖D8Coverage.Sn n (1 / 2 + β)‖ ≤ CM4 * n / (L : ℝ) := by
          intro β hβ
          refine (hNH β hβ).trans ?_
          exact div_le_div_of_nonneg_left (mul_nonneg hCM4_nn hn_pos.le) hL0 (le_self_pow₀ hL1r (by norm_num))
        refine (hLA4 L hLA4' n hn hTgt hhalf).trans ?_
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn_pos.le) hL0.le
      · -- Row 5
        obtain ⟨a₁, b₁, a₂, b₂, d₁, d₂, hcfg⟩ := hcfg5 L hLcfg5' n r5
        have hcfg' := hcfg
        obtain ⟨-, -, -, -, -, -, ha₂, hb₂, -, -, -, hlen₂, -, -, hT0⟩ := hcfg'
        have ht1 : 0.26 * (L : ℝ) ≤ ((a₂ + 3 * D8RowResidual.rho2 L : ℕ) : ℝ) :=
          ha₂.trans (by exact_mod_cast (by omega : a₂ ≤ a₂ + 3 * D8RowResidual.rho2 L))
        have ht2 : ((a₂ + 3 * D8RowResidual.rho2 L : ℕ) : ℝ) ≤ 0.35 * L :=
          (by exact_mod_cast (by omega : a₂ + 3 * D8RowResidual.rho2 L ≤ b₂) :
            ((a₂ + 3 * D8RowResidual.rho2 L : ℕ) : ℝ) ≤ b₂).trans hb₂
        have hH := hLH5 L hLH5' n hn (a₂ + 3 * D8RowResidual.rho2 L) ht1 ht2 hT0
        have hNH := hLP5 L hLP5' n hn a₁ b₁ a₂ b₂ d₁ d₂ hcfg hH
        have hhalf : ∀ β : ℝ, |β| ≤ D8Assembly.eta (5 * 10 ^ 5) L → ‖D8Coverage.Sn n (1 / 2 + β)‖ ≤ CM5 * n / (L : ℝ) := by
          intro β hβ
          refine (hNH β hβ).trans ?_
          exact div_le_div_of_nonneg_left (mul_nonneg hCM5_nn hn_pos.le) hL0 (le_self_pow₀ hL1r (by norm_num))
        refine (hLA5 L hLA5' n hn hTgt hhalf).trans ?_
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn_pos.le) hL0.le
  -- Step 2: Relative asymptotic for non-exceptional `n` via `D8TheoremRpoly.Z_lower`
  refine ⟨hasymp, fun hne => ?_⟩
  have hZlow : (2 : ℝ) ^ L / (36 * Real.sqrt L) ≤ (Zcount n : ℝ) := by
    rw [← Nodd_eq_Zcount]; exact (D8TheoremRpoly.Z_lower (by omega) hn hne).2
  have hsqL : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
  have hZpos : (0 : ℝ) < 2 * (Zcount n : ℝ) := by
    have : (0 : ℝ) < (2 : ℝ) ^ L / (36 * Real.sqrt L) := by positivity
    linarith
  have hrew : D8Coverage.primeSum n / (2 * (Zcount n : ℝ)) - 1 =
      (D8Coverage.primeSum n - 2 * (Zcount n : ℝ)) / (2 * (Zcount n : ℝ)) := by
    rw [sub_div, div_self hZpos.ne']
  rw [hrew, abs_div, abs_of_pos hZpos]
  have hn_lt : (n : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hn.2.le
  have h2Z : (n : ℝ) / (18 * Real.sqrt L) ≤ 2 * (Zcount n : ℝ) := by
    have h1 : (2 : ℝ) ^ L / (18 * Real.sqrt L) = 2 * ((2 : ℝ) ^ L / (36 * Real.sqrt L)) := by
      field_simp; ring
    have h2 : (n : ℝ) / (18 * Real.sqrt L) ≤ (2 : ℝ) ^ L / (18 * Real.sqrt L) :=
      div_le_div_of_nonneg_right hn_lt (by positivity)
    linarith
  have hsqdiv : Real.sqrt L / (L : ℝ) = 1 / Real.sqrt L := by
    rw [div_eq_div_iff hL0.ne' hsqL.ne', one_mul, Real.mul_self_sqrt hL0.le]
  calc |D8Coverage.primeSum n - 2 * (Zcount n : ℝ)| / (2 * (Zcount n : ℝ))
      ≤ (C * n / (L : ℝ)) / ((n : ℝ) / (18 * Real.sqrt L)) :=
        div_le_div₀ (by positivity) hasymp (by positivity) h2Z
    _ = 18 * C * (Real.sqrt L / (L : ℝ)) := by field_simp
    _ = 18 * C / Real.sqrt L := by rw [hsqdiv]; ring

end DigitSums.D8AsymptoticWired

#print axioms DigitSums.D8AsymptoticWired.asymptotic_of_half_bound
#print axioms DigitSums.D8AsymptoticWired.thm_asymptotic_base2
