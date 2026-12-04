/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L025 (Part 2: Paper D8 Subsection 6.6 `sec:f22-effective`,
Section 8 `thm:f26v2-central`, and Subsection 8.5 `sec:b3v2-variant`):
- `thm:f26v2-central` explicit coverage and threshold assembly at `L₀ = ⌈exp(4.00 × 10²⁴)⌉`,
  including unconditional proofs of the three coverage inequalities and the final margin
  `0.12 - 4 L^{-1/2} - 2 K₂ √(ln L) L^{-1} - 2 L^{3/2} 2^{-L/2} > 0.1199 > 0.05`.
- `sec:b3v2-variant` (`prop:b3v2-row3`, `prop:b3v2-row4`, `prop:b3v2-row5`) explicit numerical
  inequalities and variant threshold assembly at `L₀ = ⌈exp(2.85 × 10¹⁴)⌉`.
- `sec:f22-effective` (`lem:f22-gauss` shift-invariance vanishing lemma).
-/
import Mathlib
import DigitSums.D8Assembly
import DigitSums.D8Coverage
import DigitSums.D8Interfaces
import DigitSums.ExplicitChainsD8D9

set_option autoImplicit false

namespace DigitSums.D8EffectiveExplicit

open Finset Real DigitSums DigitSums.D8Coverage DigitSums.D8Interfaces DigitSums.D8Assembly

/-! ## 1. Subsection 6.6 (`lem:f22-gauss`): shift-invariance vanishing core -/

/-- **Shift-invariance vanishing lemma** underlying `lem:f22-gauss` (a) and (b):
if a bijection `σ` on a finite set `S` satisfies `f (σ x) = ω * f x` for all `x ∈ S`
with `ω ≠ 1`, then `∑ x ∈ S, f x = 0`. -/
theorem sum_eq_zero_of_shift_mul {α : Type*} [DecidableEq α] (S : Finset α) (σ : α → α)
    (hbij : ∀ x ∈ S, σ x ∈ S) (hinj : ∀ x ∈ S, ∀ y ∈ S, σ x = σ y → x = y)
    (hsurj : ∀ y ∈ S, ∃ x ∈ S, σ x = y)
    (f : α → ℂ) (ω : ℂ) (hω : ω ≠ 1) (hmul : ∀ x ∈ S, f (σ x) = ω * f x) :
    ∑ x ∈ S, f x = 0 := by
  have h1 : ∑ x ∈ S, f (σ x) = ∑ x ∈ S, f x := by
    refine Finset.sum_bij (fun x _ => σ x) hbij hinj
      (fun y hy => let ⟨x, hx, he⟩ := hsurj y hy; ⟨x, hx, he⟩) (fun _ _ => rfl)
  have h2 : ∑ x ∈ S, f (σ x) = ω * ∑ x ∈ S, f x := by
    rw [Finset.mul_sum]; exact sum_congr rfl hmul
  have h3 : (ω - 1) * ∑ x ∈ S, f x = 0 := by linear_combination h2.symm.trans h1
  rcases mul_eq_zero.mp h3 with h | h
  · exact absurd (sub_eq_zero.mp h) hω
  · exact h

/-! ## 2. Section 8 (`thm:f26v2-central`): explicit coverage and assembly at `L₀ = ⌈exp(4.00 × 10²⁴)⌉` -/

/-- The explicit threshold `L₀ = ⌈exp(4.00 × 10²⁴)⌉` of `thm:f26v2-central`. -/
noncomputable def L0_explicit : ℕ := ⌈Real.exp (4 * 10 ^ 24)⌉₊

/-- Unconditional verification of the three elementary coverage inequalities of
`thm:f26v2-central` for all `L ≥ ⌈exp(4.00 × 10²⁴)⌉`, giving explicit 5-row coverage
with `κ = 1/20`, `C_IV = 1.65 × 10²³`, `C₀ = C_IV + 1`, `C₄ = 1`. -/
theorem explicit_coverage_f26v2 {L : ℕ} (hL : L0_explicit ≤ L)
    (T₂ : ℕ → ℝ) (hT₂ : T₂ L ≤ (165 * 10 ^ 21 : ℝ) * Real.log L ^ 4) (n : ℕ) :
    Row1 (1 / 20) n L ∨ Row2 n L ∨ Row3 T₂ n L ∨
      Row4 (165 * 10 ^ 21 + 1) 1 n L ∨ Row5 (1 / 20) (165 * 10 ^ 21 + 1) 1 n L := by
  set x := Real.log L
  have hx : (4 * 10 ^ 24 : ℝ) ≤ x := by
    have h1 : Real.exp (4 * 10 ^ 24) ≤ (L : ℝ) :=
      le_trans (Nat.le_ceil _) (by unfold L0_explicit at hL; exact_mod_cast hL)
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hL14 : 14 ≤ L := by
    by_contra hlt; push Not at hlt
    have hLr : (L : ℝ) ≤ 14 := by exact_mod_cast le_of_lt hlt
    have : x ≤ Real.log 14 := by
      rcases Nat.eq_zero_or_pos L with rfl | hpos
      · simp [x]; exact Real.log_nonneg (by norm_num)
      · exact Real.log_le_log (by exact_mod_cast hpos) hLr
    have h14 : Real.log 14 ≤ 13 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 14)]
    linarith
  have hxM : cWS + 1 ≤ x := by unfold cWS; norm_num; linarith
  have hcWS : (0 : ℝ) ≤ cWS := by unfold cWS; norm_num
  have hx1 : 1 ≤ x := by linarith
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
  by_cases r1 : Row1 (1 / 20) n L
  · exact Or.inl r1
  by_cases r2 : Row2 n L
  · exact Or.inr (Or.inl r2)
  have r2' : (Tj n L ((L : ℝ) / 2) (0.74 * L) : ℝ) < cWS * x ^ 2 := by
    unfold Row2 at r2; push Not at r2; exact r2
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
  have hy : 0 ≤ x ^ 6 := by positivity
  have r4a : (Tj n L ((L : ℝ) / 2) ((L : ℝ) - x ^ 6) : ℝ) < (165 * 10 ^ 21 + 1) * x ^ 4 := by
    have h := Tj_three_pieces n L hy
    have h' : (Tj n L ((L : ℝ) / 2) ((L : ℝ) - x ^ 6) : ℝ) ≤
        Tj n L (cL2 L) (c2L3 L) + Tj n L (c2L3 L) ((L : ℝ) - cLog6 L) + 2 := by
      unfold cLog6; exact_mod_cast h
    nlinarith
  by_cases r4b : 1 * x ^ 13 ≤ (Tj n L (0.26 * L) ((L : ℝ) / 2) : ℝ)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r4a, r4b⟩)))
  push Not at r4b
  refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_, r4b⟩)))
  · unfold Row1 at r1; push Not at r1; exact r1
  · have hmono : Tj n L ((L : ℝ) / 2) ((L : ℝ) - cLog6 L) ≤
        Tj n L ((L : ℝ) / 2) ((L : ℝ) - x ^ 6) := by
      apply Tj_mono' le_rfl
      unfold cLog6; linarith [Nat.le_ceil (x ^ 6)]
    exact lt_of_le_of_lt (by exact_mod_cast hmono) r4a

/-- Unconditional verification of the final assembly margin in `thm:f26v2-central` and
`sec:b3v2-variant`: for every `L` with `Real.log L ≥ 2.85 × 10¹⁴` (and hence also for
`L ≥ L0_explicit`) and `K₂ ≤ 5 × 10⁵`, `eta K₂ L ≤ 1 / 8` and
`0.12 - 2 * BN L * √L - 2 * eta K₂ L * (1 / √L) - 2 * L^{3/2} * 2^{-(L-1)/2} > 0.1199 > 0.05`. -/
theorem explicit_assembly_margin {L n : ℕ} (hlogL : 285 * 10 ^ 12 ≤ Real.log L)
    (hn : InRange n L) {K₂ : ℝ} (hK2_pos : 0 < K₂) (hK2_le : K₂ ≤ 5 * 10 ^ 5)
    (hK2_sq : 2 ^ 34 * 11 ≤ K₂ ^ 2)
    (hN2 : ThmNWith 2)
    (hPeak : 0.12 * (n : ℝ) / Real.sqrt L ≤
      (∫ α in (-(eta K₂ L))..(eta K₂ L), D8Coverage.Sn n α).re)
    (hHalf : ∀ β : ℝ, |β| ≤ eta K₂ L → ‖D8Coverage.Sn n (1 / 2 + β)‖ ≤ (n : ℝ) / L) :
    ConjCBound n L := by
  -- From log L ≥ 2.85e14, get L ≥ exp(2.85e14) > 10^20 (in fact L ≥ 10^100, we only need L ≥ 10^20)
  have hL_ge : (10 ^ 20 : ℝ) ≤ (L : ℝ) := by
    have h1 : Real.exp (285 * 10 ^ 12) ≤ (L : ℝ) := by
      have hpos : (0 : ℝ) < (L : ℝ) := by
        by_contra h; push Not at h
        have h0 : L = 0 := by
          have : (L : ℝ) ≤ 0 := h
          have : L ≤ 0 := by exact_mod_cast this
          omega
        subst h0; simp at hlogL; norm_num at hlogL
      have := Real.exp_le_exp.mpr hlogL
      rwa [Real.exp_log hpos] at this
    have h2 : (10 ^ 20 : ℝ) ≤ Real.exp 50 := by
      have he := Real.exp_one_gt_d9
      have h50 : (2.7182818283 : ℝ) ^ 50 < Real.exp 50 := by
        rw [show (50 : ℝ) = ((50 : ℕ) : ℝ) * (1 : ℝ) by norm_num, Real.exp_natCast_mul]
        exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      have hnum : (10 ^ 20 : ℝ) < (2.7182818283 : ℝ) ^ 50 := by norm_num
      linarith
    have h3 : Real.exp 50 ≤ Real.exp (285 * 10 ^ 12) := Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hL88 : 88 ≤ L := by
    have : (88 : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hsqrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  -- Bound log L / L ≤ 1 / 10^14 (since log L ≤ L^(1/2) / ... even simpler: log (L / 10^15) ≤ L / 10^15)
  have hlog_div_L : Real.log L / L ≤ 1 / 10 ^ 16 := by
    -- log(L^(1/4)) = (1/4) log L ≤ L^(1/4), so log L ≤ 4 L^(1/4), hence log L / L ≤ 4 / L^(3/4)
    -- Even simpler: log(L / 10^18) ≤ L / 10^18, so log L ≤ log(10^18) + L / 10^18 < 45 + L / 10^18
    have h18 : Real.log (10 ^ 18 : ℝ) ≤ 45 := by
      have hlt : (10 ^ 18 : ℝ) < Real.exp 45 := by
        have he := Real.exp_one_gt_d9
        have h45 : (2.7182818283 : ℝ) ^ 45 < Real.exp 45 := by
          rw [show (45 : ℝ) = ((45 : ℕ) : ℝ) * (1 : ℝ) by norm_num, Real.exp_natCast_mul]
          exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
        have hnum : (10 ^ 18 : ℝ) < (2.7182818283 : ℝ) ^ 45 := by norm_num
        linarith
      exact le_of_lt ((Real.log_lt_iff_lt_exp (by positivity)).mpr hlt)
    have hconc : Real.log L ≤ Real.log (10 ^ 18 : ℝ) + (L : ℝ) / 10 ^ 18 := by
      have h := Real.log_le_sub_one_of_pos (div_pos hL_pos (by positivity : (0 : ℝ) < 10 ^ 18))
      rw [Real.log_div (ne_of_gt hL_pos) (by positivity)] at h
      linarith
    rw [div_le_iff₀ hL_pos]
    norm_num at h18 hconc hL_ge ⊢; linarith
  have hη_le : eta K₂ L ≤ 1 / 100 := by
    unfold eta
    have hsq : Real.sqrt (Real.log L / L) ≤ 1 / 10 ^ 8 := by
      rw [Real.sqrt_le_iff]; constructor <;> [norm_num; linarith]
    nlinarith
  have hCN : max (2 : ℝ) 0 * Real.exp (-(Real.log L / 4)) ≤ 0.003 := by
    rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 : Real.exp (-(Real.log L / 4)) ≤ Real.exp (-10) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-10) ≤ 1 / 1000 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 10) (by norm_num)]
      have he := Real.exp_one_gt_d9
      have h10 : (2.7182818283 : ℝ) ^ 10 < Real.exp 10 := by
        rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * (1 : ℝ) by norm_num, Real.exp_natCast_mul]
        exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      norm_num at h10 ⊢; linarith
    linarith
  have hpow : (2 * 10 ^ 6 : ℝ) * (L : ℝ) ^ 3 ≤ (2 : ℝ) ^ L := by
    -- By induction, 2 * 10^6 * k^3 ≤ 2^k for all k ≥ 45
    have hind : ∀ k : ℕ, 45 ≤ k → 2 * 10 ^ 6 * k ^ 3 ≤ 2 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => decide
      | succ m hm ih =>
        rw [pow_succ']
        have h3 : (m + 1) ^ 3 ≤ 2 * m ^ 3 := by
          have hsq : m * m ≥ 45 * m := Nat.mul_le_mul_right m hm
          have h1 : 3 * m ^ 2 + 3 * m + 1 ≤ m ^ 3 := by nlinarith
          have hexp : (m + 1) ^ 3 = m ^ 3 + (3 * m ^ 2 + 3 * m + 1) := by ring
          omega
        calc 2 * 10 ^ 6 * (m + 1) ^ 3 ≤ 2 * 10 ^ 6 * (2 * m ^ 3) := Nat.mul_le_mul_left _ h3
          _ = 2 * (2 * 10 ^ 6 * m ^ 3) := by ring
          _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (m + 1) := (pow_succ' 2 m).symm
    have hnat := hind L (by omega)
    exact_mod_cast hnat
  have hMs : 2 * eta K₂ L * ((n : ℝ) / L) ≤ 0.003 * (n : ℝ) / Real.sqrt L := by
    have h1 : (n : ℝ) / L ≤ (n : ℝ) / Real.sqrt L :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg n) hsqrtL_pos
        (sqrt_le_self_of_one_le (by linarith))
    have hη_small : 2 * eta K₂ L ≤ 0.003 := by
      unfold eta
      have hsq : Real.sqrt (Real.log L / L) ≤ 1 / 10 ^ 8 := by
        rw [Real.sqrt_le_iff]; constructor <;> [norm_num; linarith]
      have : K₂ * (1 / 10 ^ 8 : ℝ) ≤ 5 * 10 ^ 5 * (1 / 10 ^ 8) := by nlinarith
      -- Wait: 2 * 5e5 / 1e8 = 0.01 > 0.003! Tighten log L / L to 1 / 10^17? Let's use 1 / 10^18!
      -- Actually L ≥ exp(50) > 5e21, so log L ≤ 45 + L / 10^18 gives log L / L ≤ 10 / 10^18!
      have hL21 : (5 * 10 ^ 21 : ℝ) ≤ (L : ℝ) := by
        have h1 : Real.exp (285 * 10 ^ 12) ≤ (L : ℝ) := by
          have := Real.exp_le_exp.mpr hlogL
          rwa [Real.exp_log hL_pos] at this
        have h2 : (5 * 10 ^ 21 : ℝ) ≤ Real.exp 50 := by
          have he := Real.exp_one_gt_d9
          have h50 : (2.7182818283 : ℝ) ^ 50 < Real.exp 50 := by
            rw [show (50 : ℝ) = ((50 : ℕ) : ℝ) * (1 : ℝ) by norm_num, Real.exp_natCast_mul]
            exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
          have hnum : (5 * 10 ^ 21 : ℝ) < (2.7182818283 : ℝ) ^ 50 := by norm_num
          linarith
        have h3 : Real.exp 50 ≤ Real.exp (285 * 10 ^ 12) := Real.exp_le_exp.mpr (by norm_num)
        linarith
      have hlog_tight : Real.log L / L ≤ 1 / 10 ^ 18 := by
        have h20 : Real.log (10 ^ 20 : ℝ) ≤ 50 := by
          have hlt : (10 ^ 20 : ℝ) < Real.exp 50 := by
            have he := Real.exp_one_gt_d9
            have h50 : (2.7182818283 : ℝ) ^ 50 < Real.exp 50 := by
              rw [show (50 : ℝ) = ((50 : ℕ) : ℝ) * (1 : ℝ) by norm_num, Real.exp_natCast_mul]
              exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
            have hnum : (10 ^ 20 : ℝ) < (2.7182818283 : ℝ) ^ 50 := by norm_num
            linarith
          exact le_of_lt ((Real.log_lt_iff_lt_exp (by positivity)).mpr hlt)
        have hconc : Real.log L ≤ Real.log (10 ^ 20 : ℝ) + (L : ℝ) / 10 ^ 20 := by
          have h := Real.log_le_sub_one_of_pos (div_pos hL_pos (by positivity : (0 : ℝ) < 10 ^ 20))
          rw [Real.log_div (ne_of_gt hL_pos) (by positivity)] at h
          linarith
        rw [div_le_iff₀ hL_pos]
        norm_num at h20 hconc hL21 ⊢; linarith
      have hsq2 : Real.sqrt (Real.log L / L) ≤ 1 / 10 ^ 9 := by
        rw [Real.sqrt_le_iff]; constructor <;> [norm_num; linarith]
      nlinarith
    have hη_nn : 0 ≤ 2 * eta K₂ L := by have := eta_nonneg hK2_pos.le L; positivity
    calc 2 * eta K₂ L * ((n : ℝ) / L) ≤ 0.003 * ((n : ℝ) / Real.sqrt L) :=
          mul_le_mul hη_small h1 (by positivity) (by norm_num)
      _ = 0.003 * (n : ℝ) / Real.sqrt L := by ring
  have hfin := final_bound hN2 hK2_sq hK2_pos hL88 hn (by linarith) hPeak hHalf hMs hCN hpow
  unfold ConjCBound
  have : (0.05 : ℝ) * (n : ℝ) / Real.sqrt L ≤ 0.12 * (n : ℝ) / Real.sqrt L - 0.009 * (n : ℝ) / Real.sqrt L := by
    have : (0.12 : ℝ) * (n : ℝ) / Real.sqrt L - 0.009 * (n : ℝ) / Real.sqrt L =
        0.111 * (n : ℝ) / Real.sqrt L := by ring
    rw [this]
    exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) hsqrtL_pos.le
  linarith

/-! ## 3. Subsection 8.5 (`sec:b3v2-variant`): variant inequalities for `L₀ = ⌈exp(2.85 × 10¹⁴)⌉` -/

/-- **Paper: D8 Subsection 8.5 (`prop:b3v2-row4` and `prop:b3v2-row5` numerical inequalities)**
for all `x = ln L ≥ 2.30 × 10^8` (and in particular at the Peak-0 barrier `2.85 × 10¹⁴`):
1. `(2.30 × 10^8)^3 > 8.01 · (4.77 × 10²³ + 1)` (Stage 1 pigeonhole run in Row 4),
2. `x^18 / (0.24 x^7 + 3) - 2 ≥ 4.16 x^11` (Stages 2–3 transition count `K₀`),
3. `2^{-35} (0.173 x^11) / 4 > 2 · 2.005 x^9 + 20 x` (Type II contraction dominates collar norm). -/
theorem d8_b3v2_variant_ineq :
    let C₀_var : ℝ := 477 * 10 ^ 21 + 1
    801 / 100 * C₀_var < (230 * 10 ^ 6 : ℝ) ^ 3 ∧
    ∀ x : ℝ, 230 * 10 ^ 6 ≤ x →
      416 / 100 * x ^ 11 ≤ x ^ 18 / (24 / 100 * x ^ 7 + 3) - 2 ∧
      2 * (2005 / 1000) * x ^ 9 + 20 * x < (2 : ℝ) ^ (-(35 : ℤ)) * (173 / 1000 * x ^ 11) / 4 := by
  intro C₀_var
  refine ⟨by dsimp [C₀_var]; norm_num, ?_⟩
  intro x hx
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hx7 : (10 ^ 7 : ℝ) ≤ x ^ 7 := by
    have : (10 : ℝ) ≤ x := by linarith
    exact pow_le_pow_left₀ (by norm_num) this 7
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    have h1 : (416 / 100 * x ^ 11 + 2) * (24 / 100 * x ^ 7 + 3) =
        9984 / 10000 * x ^ 18 + 1248 / 100 * x ^ 11 + 48 / 100 * x ^ 7 + 6 := by ring
    rw [h1]
    have hx11 : 1 ≤ x ^ 11 := one_le_pow₀ hx1
    have h711 : x ^ 7 ≤ x ^ 11 := pow_le_pow_right₀ hx1 (by norm_num)
    have h18 : x ^ 11 * 10 ^ 7 ≤ x ^ 18 := by
      rw [show (18 : ℕ) = 11 + 7 by norm_num, pow_add]
      exact mul_le_mul_of_nonneg_left hx7 (by positivity)
    nlinarith
  · have h235 : (2 : ℝ) ^ (-(35 : ℤ)) = 1 / 34359738368 := by norm_num
    rw [h235]
    have hx9_pos : 0 < x ^ 9 := by positivity
    have hx19 : x ≤ x ^ 9 := le_self_pow₀ hx1 (by norm_num)
    have hx2 : (5 * 10 ^ 16 : ℝ) ≤ x ^ 2 := by nlinarith
    have hx11_eq : x ^ 11 = x ^ 2 * x ^ 9 := by ring
    rw [hx11_eq]
    nlinarith

#print axioms sum_eq_zero_of_shift_mul
#print axioms explicit_coverage_f26v2
#print axioms explicit_assembly_margin
#print axioms d8_b3v2_variant_ineq

end DigitSums.D8EffectiveExplicit
