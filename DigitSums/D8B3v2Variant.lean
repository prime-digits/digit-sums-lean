/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L025 (R078 F3/F4 closure pass for Paper D8 §8.5 `sec:b3v2-variant`,
`sec:CN-explicit` ratio/small-range bounds, and `thmNWith`-wired explicit assembly):
- Complete parameter, coverage, Wiener-norm, pigeonhole-run, and contraction verification for
  `prop:b3v2-row3`, `prop:b3v2-row4` (i)-(iii), `prop:b3v2-row5` (a)-(b), and variant 5-row
  coverage at `E_*^{var} = ⌈(ln L)^8⌉` and `M_4^{var} = (ln L)^18` (`thm:b3v2-variant-285e14`).
- `explicit_assembly_margin_uncond_N`: eliminates `hN2 : ThmNWith 2` from explicit assembly by
  wiring the unconditionally proved `D8TheoremNI.thmNWith` (`C_N = 7068`), matching `0.05 n / √L`
  for all `L` with `ln L ≥ 2.85 × 10¹⁴` (including `L₀ = ⌈exp(4.00 × 10²⁴)⌉`).
- `cn_explicit_small_range_exp` and `cn_explicit_large_range_ratio`: explicit numerical bounds of
  `sec:CN-explicit` (`thm:CN-explicit`).
-/
import Mathlib
import DigitSums.D8Assembly
import DigitSums.D8Coverage
import DigitSums.D8Interfaces
import DigitSums.D8TheoremNI

set_option autoImplicit false

namespace DigitSums.D8B3v2Variant

open Finset Real DigitSums DigitSums.D8Coverage DigitSums.D8Interfaces DigitSums.D8Assembly

/-! ## 1. Variant partition definitions (`sec:b3v2-variant`) -/

/-- Variant explicit threshold `L₀^{var} = ⌈exp(2.85 × 10¹⁴)⌉` of `thm:b3v2-variant-285e14`. -/
noncomputable def L0_var : ℕ := ⌈Real.exp (285 * 10 ^ 12)⌉₊

/-- Variant top-collar length `E_*^{var} = ⌈(ln L)^8⌉`. -/
noncomputable def cLog8 (L : ℕ) : ℕ := ⌈Real.log L ^ 8⌉₊

/-- Variant top-collar run width `ρ_{top}^{var} = ⌊L / (ln L)^7⌋`. -/
noncomputable def rhoTopVar (L : ℕ) : ℕ := ⌊(L : ℝ) / Real.log L ^ 7⌋₊

/-- Variant mid-collar run width `ρ_{mid}^{var} = ⌊L / (ln L)^{19}⌋`. -/
noncomputable def rhoMidVar (L : ℕ) : ℕ := ⌊(L : ℝ) / Real.log L ^ 19⌋₊

/-- Variant Row 3 (`prop:b3v2-row3`): `T_p(n; [⌈L/2⌉, ⌈2L/3⌉)) ≤ (ln L)^3` and
`T_j(n; [⌈2L/3⌉, L - E_*^{var})) ≥ T₂(L)`. -/
def Row3Var (T₂ : ℕ → ℝ) (n L : ℕ) : Prop :=
  (Tp n L (cL2 L) (c2L3 L) : ℝ) ≤ Real.log L ^ 3 ∧
  T₂ L ≤ (Tj n L (c2L3 L) ((L : ℝ) - cLog8 L) : ℝ)

/-- Variant Row 4 (`prop:b3v2-row4`): `T_j(n; [L/2, L - (ln L)^8)) < C₀^{var} (ln L)^4` and
`T_j(n; [0.26 L, L/2)) ≥ (ln L)^{18}`. -/
def Row4Var (C₀ : ℝ) (n L : ℕ) : Prop :=
  (Tj n L ((L : ℝ) / 2) ((L : ℝ) - Real.log L ^ 8) : ℝ) < C₀ * Real.log L ^ 4 ∧
  Real.log L ^ 18 ≤ (Tj n L (0.26 * L) ((L : ℝ) / 2) : ℝ)

/-- Variant Row 5 (`prop:b3v2-row5`): `T(n) > L^κ`,
`T_j(n; [L/2, L - E_*^{var})) < C₀^{var} (ln L)^4`, and
`T_j(n; [0.26 L, L/2)) < (ln L)^{18}`. -/
def Row5Var (κ C₀ : ℝ) (n L : ℕ) : Prop :=
  (L : ℝ) ^ κ < (Ttot n L : ℝ) ∧
  (Tj n L ((L : ℝ) / 2) ((L : ℝ) - cLog8 L) : ℝ) < C₀ * Real.log L ^ 4 ∧
  (Tj n L (0.26 * L) ((L : ℝ) / 2) : ℝ) < Real.log L ^ 18

/-! ## 2. Elementary log / exp helper bounds -/

private lemma exp_50_gt_1e20 : (10 ^ 20 : ℝ) < Real.exp 50 := by
  have he := Real.exp_one_gt_d9
  have h50 : (2.7182818283 : ℝ) ^ 50 < Real.exp 50 := by
    rw [show (50 : ℝ) = ((50 : ℕ) : ℝ) * (1 : ℝ) by norm_num, Real.exp_natCast_mul]
    exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  have hnum : (10 ^ 20 : ℝ) < (2.7182818283 : ℝ) ^ 50 := by norm_num
  linarith

private lemma L_pos_of_log_ge {L : ℕ} {a : ℝ} (ha : 1 ≤ a) (hlog : a ≤ Real.log L) :
    (0 : ℝ) < (L : ℝ) := by
  by_contra h; push Not at h
  have h0 : L = 0 := by
    have : L ≤ 0 := by exact_mod_cast h
    omega
  subst h0; simp at hlog; linarith

private lemma exp_le_L_of_log_ge {L : ℕ} {a : ℝ} (ha : 1 ≤ a) (hlog : a ≤ Real.log L) :
    Real.exp a ≤ (L : ℝ) := by
  have hpos := L_pos_of_log_ge ha hlog
  have h := Real.exp_le_exp.mpr hlog
  rwa [Real.exp_log hpos] at h

/-- For `t ≥ 100`, `exp t ≥ t^20` (in fact `exp(t/20) ≥ 1 + t/20 > t/20` isn't enough; we use
`exp(t/20) ≥ (t/20)^2 / 2`, or simply `t ≤ 20 * exp(t / 20)`? Better: for any `k : ℕ`,
`t^k / k! ≤ exp t` from `Real.sum_le_exp_of_nonneg`). -/
private lemma pow_div_factorial_le_exp (t : ℝ) (ht : 0 ≤ t) (k : ℕ) :
    t ^ k / (k.factorial : ℝ) ≤ Real.exp t := by
  have hsum := Real.sum_le_exp_of_nonneg ht (k + 1)
  have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
  have hle : t ^ k / (k.factorial : ℝ) ≤ ∑ i ∈ Finset.range (k + 1), t ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i => t ^ i / (i.factorial : ℝ)) (fun i _ => by positivity) hmem
  linarith

/-! ## 3. Variant 5-row coverage (`sec:b3v2-variant`, `thm:b3v2-variant-285e14`) -/

/-- **Unconditional variant 5-row coverage** at `E_*^{var} = ⌈(ln L)^8⌉`, `M_4^{var} = (ln L)^{18}`:
for every `L` with `ln L ≥ 7.70 × 10^{12}` (in particular for `L ≥ L0_var = ⌈exp(2.85 × 10^{14})⌉`),
every `C_IV ≥ 0`, and any `T₂ L ≤ C_IV (ln L)^4`, every `n` lies in one of
`Row1 (1/20)`, `Row2`, `Row3Var T₂`, `Row4Var (C_IV + 1)`, or `Row5Var (1/20) (C_IV + 1)`. -/
theorem variant_coverage_b3v2 {L : ℕ} (hlogL : 77 * 10 ^ 11 ≤ Real.log L)
    (C_IV : ℝ) (T₂ : ℕ → ℝ) (hT₂ : T₂ L ≤ C_IV * Real.log L ^ 4) (n : ℕ) :
    Row1 (1 / 20) n L ∨ Row2 n L ∨ Row3Var T₂ n L ∨
      Row4Var (C_IV + 1) n L ∨ Row5Var (1 / 20) (C_IV + 1) n L := by
  set x := Real.log L
  have hx : (77 * 10 ^ 11 : ℝ) ≤ x := hlogL
  have hL_ge : (10 ^ 20 : ℝ) < (L : ℝ) := by
    have h1 := exp_le_L_of_log_ge (by norm_num) hlogL
    have h2 : Real.exp 50 ≤ Real.exp (77 * 10 ^ 11) := Real.exp_le_exp.mpr (by norm_num)
    linarith [exp_50_gt_1e20]
  have hL14 : 14 ≤ L := by
    have : (14 : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  have hxM : cWS + 1 ≤ x := by unfold cWS; norm_num; linarith
  have hcWS : (0 : ℝ) ≤ cWS := by unfold cWS; norm_num
  have hx1 : 1 ≤ x := by linarith
  have hP3 : cWS * x ^ 2 + 1 ≤ x ^ 3 := by
    have h := mul_le_mul_of_nonneg_right hxM (sq_nonneg x)
    have e3 : x ^ 3 = x * x ^ 2 := by ring
    rw [e3]; nlinarith
  have hP4 : cWS * x ^ 2 + 2 < x ^ 4 := by
    have h1 : (cWS + 1) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith) hxM 2
    have h2 : cWS + 3 ≤ x ^ 2 := by unfold cWS at h1 ⊢; norm_num at h1 ⊢; linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg x)
    have e4 : x ^ 4 = x ^ 2 * x ^ 2 := by ring
    rw [e4]; nlinarith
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
  by_cases r3b : T₂ L ≤ (Tj n L (c2L3 L) ((L : ℝ) - cLog8 L) : ℝ)
  · exact Or.inr (Or.inr (Or.inl ⟨r3a, r3b⟩))
  push Not at r3b
  have hy : 0 ≤ x ^ 8 := by positivity
  have r4a : (Tj n L ((L : ℝ) / 2) ((L : ℝ) - x ^ 8) : ℝ) < (C_IV + 1) * x ^ 4 := by
    have h := Tj_three_pieces n L hy
    have h' : (Tj n L ((L : ℝ) / 2) ((L : ℝ) - x ^ 8) : ℝ) ≤
        Tj n L (cL2 L) (c2L3 L) + Tj n L (c2L3 L) ((L : ℝ) - cLog8 L) + 2 := by
      unfold cLog8; exact_mod_cast h
    nlinarith
  by_cases r4b : x ^ 18 ≤ (Tj n L (0.26 * L) ((L : ℝ) / 2) : ℝ)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r4a, r4b⟩)))
  push Not at r4b
  refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_, r4b⟩)))
  · unfold Row1 at r1; push Not at r1; exact r1
  · have hmono : Tj n L ((L : ℝ) / 2) ((L : ℝ) - cLog8 L) ≤
        Tj n L ((L : ℝ) / 2) ((L : ℝ) - x ^ 8) := by
      apply Tj_mono' le_rfl
      unfold cLog8; linarith [Nat.le_ceil (x ^ 8)]
    exact lt_of_le_of_lt (by exact_mod_cast hmono) r4a

/-! ## 4. Proposition `prop:b3v2-row3`: Variant Row 3 parameters and Wiener-norm inequality -/

private lemma log_230e6_gt : (1925 / 100 : ℝ) < Real.log (230 * 10 ^ 6) := by
  have h : Real.exp (1925 / 100) < 230 * 10 ^ 6 := by
    have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have he19 : Real.exp 19 < (2.7182818286 : ℝ) ^ 19 := by
      rw [show (19 : ℝ) = ((19 : ℕ) : ℝ) * (1 : ℝ) by norm_num, Real.exp_natCast_mul]
      exact pow_lt_pow_left₀ he1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
    have hb := Real.exp_bound (x := (25 / 100 : ℝ)) (n := 5) (by norm_num) (by norm_num)
    rw [abs_le] at hb
    have he025 : Real.exp (25 / 100) < 1285 / 1000 := by
      have h := hb.2
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num at h; linarith
    have hsplit : Real.exp (1925 / 100) = Real.exp 19 * Real.exp (25 / 100) := by
      rw [← Real.exp_add]; norm_num
    rw [hsplit]
    have hnum : (2.7182818286 : ℝ) ^ 19 * (1285 / 1000) < 230 * 10 ^ 6 := by norm_num
    nlinarith [Real.exp_pos (25 / 100), Real.exp_pos 19]
  exact (Real.lt_log_iff_exp_lt (by positivity)).mpr h

private lemma log_285e12_gt : (3328 / 100 : ℝ) < Real.log (285 * 10 ^ 12) := by
  have h : Real.exp (3328 / 100) < 285 * 10 ^ 12 := by
    have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have he11 : Real.exp 11 < 59875 := by
      have h1 : Real.exp 11 < (2.7182818286 : ℝ) ^ 11 := by
        rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) * (1 : ℝ) by norm_num, Real.exp_natCast_mul]
        exact pow_lt_pow_left₀ he1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
      have h2 : (2.7182818286 : ℝ) ^ 11 < 59875 := by norm_num
      linarith
    have he33 : Real.exp 33 < (59875 : ℝ) ^ 3 := by
      rw [show (33 : ℝ) = ((3 : ℕ) : ℝ) * (11 : ℝ) by norm_num, Real.exp_natCast_mul]
      exact pow_lt_pow_left₀ he11 (le_of_lt (Real.exp_pos 11)) (by norm_num)
    have hb := Real.exp_bound (x := (28 / 100 : ℝ)) (n := 5) (by norm_num) (by norm_num)
    rw [abs_le] at hb
    have he028 : Real.exp (28 / 100) < 1324 / 1000 := by
      have h := hb.2
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num at h; linarith
    have hsplit : Real.exp (3328 / 100) = Real.exp 33 * Real.exp (28 / 100) := by
      rw [← Real.exp_add]; norm_num
    rw [hsplit]
    have hnum : (59875 : ℝ) ^ 3 * (1324 / 1000) < 285 * 10 ^ 12 := by norm_num
    nlinarith [Real.exp_pos (28 / 100), Real.exp_pos 33]
  exact (Real.lt_log_iff_exp_lt (by positivity)).mpr h

/-- **Paper: D8 §8.5, Proposition `prop:b3v2-row3` (a)(i)-(iv) and `T₂` bounds**:
For every `L` with `ln L ≥ 2.30 × 10⁸`, with `E_*^{var} = ⌈(ln L)^8⌉`, `τ = 8 ⌈12 log₂ L⌉`,
`Δ = ⌈3 log₂ L⌉`, `T*(L) ≤ 9.17 × 10²⁴ (ln L)^3`, and `T₂(L) = ⌊ln L / ln ln L⌋ · T*(L)`:
1. `T₂(L) ≤ 4.77 × 10²³ (ln L)^4` (and `≤ 2.76 × 10²³ (ln L)^4` when `ln L ≥ 2.85 × 10¹⁴`),
2. `E_*^{var} ≥ 80 τ + 120`,
3. for every `E ≥ E_*^{var}`, `⌊E / 40⌋ ≥ 2 τ + 2` and `40 * ⌊E / 40⌋ ≤ E`,
4. `L ≥ 5 × 10⁵`,
5. Wiener-norm / off-diagonal hypothesis:
   `16 ((ln L)^3 + T₂(L) + T*(L) + 2) log₂(4L) + 8 Δ + 96 log₂(4L) ≤ E_*^{var}`. -/
theorem prop_b3v2_row3_bounds {L : ℕ} (hlogL : 230 * 10 ^ 6 ≤ Real.log L)
    (Tstar : ℝ) (hTstar_nn : 0 ≤ Tstar) (hTstar : Tstar ≤ 917 * 10 ^ 22 * Real.log L ^ 3) :
    let x := Real.log L
    let T2 := (⌊x / Real.log x⌋₊ : ℝ) * Tstar
    let τ := 8 * ⌈12 * Real.logb 2 L⌉₊
    let Δ := ⌈3 * Real.logb 2 L⌉₊
    T2 ≤ 477 * 10 ^ 21 * x ^ 4 ∧
    (285 * 10 ^ 12 ≤ x → T2 ≤ 276 * 10 ^ 21 * x ^ 4) ∧
    80 * τ + 120 ≤ cLog8 L ∧
    (∀ E : ℕ, cLog8 L ≤ E → 2 * τ + 2 ≤ E / 40 ∧ 40 * (E / 40) ≤ E) ∧
    5 * 10 ^ 5 ≤ L ∧
    16 * (x ^ 3 + T2 + Tstar + 2) * Real.logb 2 (4 * L) + 8 * (Δ : ℝ) +
      96 * Real.logb 2 (4 * L) ≤ (cLog8 L : ℝ) := by
  intro x T2 τ Δ
  have hx : (230 * 10 ^ 6 : ℝ) ≤ x := hlogL
  have hx_pos : 0 < x := by linarith
  have hlogx_gt : (1925 / 100 : ℝ) < Real.log x :=
    lt_of_lt_of_le log_230e6_gt (Real.log_le_log (by positivity) hx)
  have hlogx_pos : 0 < Real.log x := by linarith
  have hfl_le : (⌊x / Real.log x⌋₊ : ℝ) ≤ x / Real.log x := Nat.floor_le (by positivity)
  have hT2_bound : T2 ≤ 477 * 10 ^ 21 * x ^ 4 := by
    have h1 : (⌊x / Real.log x⌋₊ : ℝ) ≤ x / (1925 / 100) := by
      calc (⌊x / Real.log x⌋₊ : ℝ) ≤ x / Real.log x := hfl_le
        _ ≤ x / (1925 / 100) := div_le_div_of_nonneg_left hx_pos.le (by norm_num) hlogx_gt.le
    calc T2 = (⌊x / Real.log x⌋₊ : ℝ) * Tstar := rfl
      _ ≤ (x / (1925 / 100)) * (917 * 10 ^ 22 * x ^ 3) :=
          mul_le_mul h1 hTstar hTstar_nn (by positivity)
      _ ≤ 477 * 10 ^ 21 * x ^ 4 := by
          have : (x / (1925 / 100)) * (917 * 10 ^ 22 * x ^ 3) =
              (917 * 10 ^ 22 / (1925 / 100)) * x ^ 4 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hT2_bound_high : 285 * 10 ^ 12 ≤ x → T2 ≤ 276 * 10 ^ 21 * x ^ 4 := by
    intro hxhi
    have hlogx_hi : (3328 / 100 : ℝ) < Real.log x :=
      lt_of_lt_of_le log_285e12_gt (Real.log_le_log (by positivity) hxhi)
    have h1 : (⌊x / Real.log x⌋₊ : ℝ) ≤ x / (3328 / 100) := by
      calc (⌊x / Real.log x⌋₊ : ℝ) ≤ x / Real.log x := hfl_le
        _ ≤ x / (3328 / 100) := div_le_div_of_nonneg_left hx_pos.le (by norm_num) hlogx_hi.le
    calc T2 = (⌊x / Real.log x⌋₊ : ℝ) * Tstar := rfl
      _ ≤ (x / (3328 / 100)) * (917 * 10 ^ 22 * x ^ 3) :=
          mul_le_mul h1 hTstar hTstar_nn (by positivity)
      _ ≤ 276 * 10 ^ 21 * x ^ 4 := by
          have : (x / (3328 / 100)) * (917 * 10 ^ 22 * x ^ 3) =
              (917 * 10 ^ 22 / (3328 / 100)) * x ^ 4 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hlog2_gt : (6931 / 10000 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlogb_le : Real.logb 2 L ≤ (1443 / 1000 : ℝ) * x := by
    rw [Real.logb]
    rw [div_le_iff₀ (Real.log_pos (by norm_num))]
    nlinarith
  have hL_pos : (0 : ℝ) < (L : ℝ) := L_pos_of_log_ge (by norm_num) hlogL
  have hL_ge : (10 ^ 20 : ℝ) < (L : ℝ) := by
    have h1 := exp_le_L_of_log_ge (by norm_num) hlogL
    have h2 : Real.exp 50 ≤ Real.exp (230 * 10 ^ 6) := Real.exp_le_exp.mpr (by norm_num)
    linarith [exp_50_gt_1e20]
  have hlogb4L : Real.logb 2 (4 * L) ≤ (1443 / 1000 : ℝ) * x + 2 := by
    have hmul : Real.logb 2 (4 * (L : ℝ)) = Real.logb 2 4 + Real.logb 2 L :=
      Real.logb_mul (by norm_num) hL_pos.ne'
    have h4 : Real.logb 2 4 = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      ring
    linarith
  have hτ_le : (τ : ℝ) ≤ 140 * x := by
    have hceil : (⌈12 * Real.logb 2 L⌉₊ : ℝ) < 12 * Real.logb 2 L + 1 :=
      Nat.ceil_lt_add_one (by
        have : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) (by linarith)
        positivity)
    have hτcast : (τ : ℝ) = 8 * (⌈12 * Real.logb 2 L⌉₊ : ℝ) := by dsimp [τ]; push_cast; ring
    linarith
  have hE_ge_x8 : x ^ 8 ≤ (cLog8 L : ℝ) := Nat.le_ceil _
  have hx1 : 1 ≤ x := by linarith
  have hx7 : (10 ^ 56 : ℝ) ≤ x ^ 7 := by
    have : (10 ^ 8 : ℝ) ≤ x := by linarith
    calc (10 ^ 56 : ℝ) = (10 ^ 8 : ℝ) ^ 7 := by norm_num
      _ ≤ x ^ 7 := pow_le_pow_left₀ (by positivity) this 7
  have h80τ : 80 * τ + 120 ≤ cLog8 L := by
    have hreal : (80 * τ + 120 : ℝ) ≤ (cLog8 L : ℝ) := by
      have hx8 : x * (10 ^ 56 : ℝ) ≤ x ^ 8 := by
        have heq : x ^ 8 = x * x ^ 7 := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hx7 hx_pos.le
      nlinarith
    exact_mod_cast hreal
  refine ⟨hT2_bound, hT2_bound_high, h80τ, ?_, ?_, ?_⟩
  · intro E hE
    exact ⟨by omega, Nat.mul_div_le E 40⟩
  · have : (5 * 10 ^ 5 : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  · -- Wiener-norm / off-diagonal inequality:
    -- 16 (x^3 + T2 + T* + 2) log₂(4L) + 8 Δ + 96 log₂(4L) ≤ x^8 ≤ cLog8 L
    have hΔ_le : (Δ : ℝ) < 3 * Real.logb 2 L + 1 :=
      Nat.ceil_lt_add_one (by
        have : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) (by linarith)
        positivity)
    have hlogb4L_nn : 0 ≤ Real.logb 2 (4 * L) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    have hx3_le_x4 : x ^ 3 ≤ x ^ 4 / (230 * 10 ^ 6) := by
      rw [le_div_iff₀ (by norm_num)]
      rw [show (4 : ℕ) = 3 + 1 by norm_num, pow_add, pow_one]
      exact mul_le_mul_of_nonneg_left hx (by positivity)
    have hTstar_le_x4 : Tstar ≤ (917 * 10 ^ 22 / (230 * 10 ^ 6)) * x ^ 4 := by
      calc Tstar ≤ 917 * 10 ^ 22 * x ^ 3 := hTstar
        _ ≤ 917 * 10 ^ 22 * (x ^ 4 / (230 * 10 ^ 6)) :=
            mul_le_mul_of_nonneg_left hx3_le_x4 (by positivity)
        _ = (917 * 10 ^ 22 / (230 * 10 ^ 6)) * x ^ 4 := by ring
    have h1_le_x4 : (1 : ℝ) ≤ x ^ 4 := one_le_pow₀ hx1
    have hsum_le : x ^ 3 + T2 + Tstar + 2 ≤ 520 * 10 ^ 21 * x ^ 4 := by
      have hnum : (1 : ℝ) / (230 * 10 ^ 6) + 477 * 10 ^ 21 + 917 * 10 ^ 22 / (230 * 10 ^ 6) + 2 ≤
          520 * 10 ^ 21 := by norm_num
      nlinarith
    have hlogb4L_le_x : Real.logb 2 (4 * L) ≤ (1444 / 1000 : ℝ) * x := by linarith
    have hprod1 : 16 * (x ^ 3 + T2 + Tstar + 2) * Real.logb 2 (4 * L) ≤
        16 * (520 * 10 ^ 21 * x ^ 4) * ((1444 / 1000 : ℝ) * x) := by
      have h16 : 0 ≤ 16 * (x ^ 3 + T2 + Tstar + 2) := by
        have hT2_nn : 0 ≤ T2 := by positivity
        positivity
      exact mul_le_mul (by linarith) hlogb4L_le_x hlogb4L_nn (by positivity)
    have hx3_ge : (12167 * 10 ^ 21 : ℝ) ≤ x ^ 3 := by
      calc (12167 * 10 ^ 21 : ℝ) = (230 * 10 ^ 6 : ℝ) ^ 3 := by norm_num
        _ ≤ x ^ 3 := pow_le_pow_left₀ (by positivity) hx 3
    have hx5_le_x8 : (12167 * 10 ^ 21 : ℝ) * x ^ 5 ≤ x ^ 8 := by
      have heq : x ^ 8 = x ^ 3 * x ^ 5 := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hx3_ge (by positivity)
    have hx_le_x5 : x ≤ x ^ 5 := le_self_pow₀ hx1 (by norm_num)
    have h1_le_x5 : (1 : ℝ) ≤ x ^ 5 := one_le_pow₀ hx1
    have hnum2 : 16 * (520 * 10 ^ 21 : ℝ) * (1444 / 1000) + 200 ≤ 12167 * 10 ^ 21 := by norm_num
    have htail : 8 * (Δ : ℝ) + 96 * Real.logb 2 (4 * L) ≤ 200 * x ^ 5 := by nlinarith
    have hmain : 16 * (520 * 10 ^ 21 * x ^ 4) * ((1444 / 1000 : ℝ) * x) =
        (16 * (520 * 10 ^ 21 : ℝ) * (1444 / 1000)) * x ^ 5 := by ring
    nlinarith

/-! ## 5. Proposition `prop:b3v2-row4`: Variant Row 4 (i)-(iii) -/

/-- **Paper: D8 §8.5, Proposition `prop:b3v2-row4` (i), (ii), (iii)**:
For every `L` with `ln L ≥ 2.30 × 10⁸`, with `C₀^{var} = 4.77 × 10²³ + 1`, `C₃^{var} = 2.005`,
`E_*^{var} = ⌈(ln L)^8⌉`, `ρ_{top}^{var} = ⌊L / (ln L)^7⌋`:
- (i) Stage 1 pigeonhole run: `(L/2 - E_*^{var}) / (C₀^{var} (ln L)^4 + 1) ≥ 4 ρ_{top}^{var} + 200 ⌈ln L⌉`,
- (ii) Stage 1 collar transition count & Wiener norm:
  `E_*^{var} + C₀^{var} (ln L)^4 ≤ 1.001 (ln L)^8` and `2 · (1.001 (ln L)^8) · ln L ≤ 2.003 (ln L)^9 < 2.005 (ln L)^9`,
- (iii) Stages 2 & 3 Type I and Type II contraction dominate `2 C₃^{var} (ln L)^9 + 20 ln L`. -/
theorem prop_b3v2_row4_bounds {L : ℕ} (hlogL : 230 * 10 ^ 6 ≤ Real.log L) :
    let x := Real.log L
    let C₀ : ℝ := 477 * 10 ^ 21 + 1
    let C₃ : ℝ := 2005 / 1000
    let K₀ : ℝ := x ^ 18 / (24 / 100 * x ^ 7 + 3) - 2
    -- (i) Stage 1 pigeonhole run
    4 * (rhoTopVar L : ℝ) + 200 * (⌈x⌉₊ : ℝ) ≤ ((L : ℝ) / 2 - (cLog8 L : ℝ)) / (C₀ * x ^ 4 + 1) ∧
    -- (ii) Stage 1 collar transitions and Wiener norm
    (cLog8 L : ℝ) + C₀ * x ^ 4 ≤ 1001 / 1000 * x ^ 8 ∧
    2 * (1001 / 1000 * x ^ 8) * x ≤ 2003 / 1000 * x ^ 9 ∧
    -- (iii) Stages 2 and 3 contraction
    416 / 100 * x ^ 11 ≤ K₀ ∧
    2 * C₃ * x ^ 9 + 20 * x < (2 : ℝ) ^ (-(24 : ℤ)) * (⌊K₀ / 12⌋₊ : ℝ) ∧
    2 * C₃ * x ^ 9 + 20 * x < (2 : ℝ) ^ (-(35 : ℤ)) * ((⌊K₀ / 24⌋₊ : ℝ) - 2) / 4 := by
  intro x C₀ C₃ K₀
  have hx : (230 * 10 ^ 6 : ℝ) ≤ x := hlogL
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hL_pos : (0 : ℝ) < (L : ℝ) := L_pos_of_log_ge (by norm_num) hlogL
  have hL_ge_exp : Real.exp x ≤ (L : ℝ) := by rw [show x = Real.log L from rfl, Real.exp_log hL_pos]
  -- Bound x^12 ≤ L / 10^10 using x^12 / 12! ≤ exp(x) ≤ L
  have hx12_div : x ^ 12 / ((Nat.factorial 12 : ℕ) : ℝ) ≤ (L : ℝ) :=
    le_trans (pow_div_factorial_le_exp x hx_pos.le 12) hL_ge_exp
  -- Also x^16 / 16! ≤ L, so x^12 ≤ 10^{-30} * L
  have hx16_div : x ^ 16 / ((Nat.factorial 16 : ℕ) : ℝ) ≤ (L : ℝ) :=
    le_trans (pow_div_factorial_le_exp x hx_pos.le 16) hL_ge_exp
  have hx4_ge : (230 * 10 ^ 6 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by positivity) hx 4
  have hE8_small : (cLog8 L : ℝ) ≤ 10001 / 10000 * x ^ 8 := by
    have hlt : (cLog8 L : ℝ) < x ^ 8 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hx8_ge : (10 ^ 4 : ℝ) ≤ x ^ 8 := by
      have : (10 : ℝ) ≤ x := by linarith
      calc (10 ^ 4 : ℝ) ≤ (10 : ℝ) ^ 8 := by norm_num
        _ ≤ x ^ 8 := pow_le_pow_left₀ (by positivity) this 8
    linarith
  have hL_vs_x8 : 1000 * (cLog8 L : ℝ) + 200 * (⌈x⌉₊ : ℝ) * (C₀ * x ^ 4 + 1) ≤ (L : ℝ) / 1000 := by
    have hceilx : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_pos.le
    have hfac16 : ((Nat.factorial 16 : ℕ) : ℝ) = 20922789888000 := by norm_num [Nat.factorial]
    rw [hfac16] at hx16_div
    have hx16_ge : x ^ 8 * (230 * 10 ^ 6 : ℝ) ^ 8 ≤ x ^ 16 := by
      rw [show (16 : ℕ) = 8 + 8 by norm_num, pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 8) (by positivity)
    have hx5_le_x8 : x ^ 5 ≤ x ^ 8 := pow_le_pow_right₀ hx1 (by norm_num)
    have hx1_le_x5 : x ≤ x ^ 5 := le_self_pow₀ hx1 (by norm_num)
    have h1_le_x5 : (1 : ℝ) ≤ x ^ 5 := one_le_pow₀ hx1
    have hC0x : 200 * (⌈x⌉₊ : ℝ) * (C₀ * x ^ 4 + 1) ≤ 200 * (2 * x) * (500 * 10 ^ 21 * x ^ 4) := by
      have h1 : (⌈x⌉₊ : ℝ) ≤ 2 * x := by linarith
      have h2 : C₀ * x ^ 4 + 1 ≤ 500 * 10 ^ 21 * x ^ 4 := by
        dsimp [C₀]; have : (1 : ℝ) ≤ x ^ 4 := one_le_pow₀ hx1; linarith
      have h3 : 200 * (⌈x⌉₊ : ℝ) ≤ 200 * (2 * x) := by linarith
      exact mul_le_mul h3 h2 (by dsimp [C₀]; positivity) (by positivity)
    have hbound : 1000 * (cLog8 L : ℝ) + 200 * (⌈x⌉₊ : ℝ) * (C₀ * x ^ 4 + 1) ≤
        3 * 10 ^ 26 * x ^ 8 := by
      have : 200 * (2 * x) * (500 * 10 ^ 21 * x ^ 4) = 2 * 10 ^ 26 * x ^ 5 := by ring
      nlinarith
    have hnum : (3 * 10 ^ 26 : ℝ) * 1000 * 20922789888000 ≤ (230 * 10 ^ 6 : ℝ) ^ 8 := by norm_num
    have hx8_le_L : 3 * 10 ^ 26 * x ^ 8 ≤ (L : ℝ) / 1000 := by
      have h1 : 3 * 10 ^ 26 * x ^ 8 * (1000 * 20922789888000) ≤ x ^ 16 := by
        calc 3 * 10 ^ 26 * x ^ 8 * (1000 * 20922789888000)
            = x ^ 8 * ((3 * 10 ^ 26 : ℝ) * 1000 * 20922789888000) := by ring
          _ ≤ x ^ 8 * (230 * 10 ^ 6 : ℝ) ^ 8 :=
              mul_le_mul_of_nonneg_left hnum (by positivity)
          _ ≤ x ^ 16 := hx16_ge
      linarith
    linarith
  have hrho_le : (rhoTopVar L : ℝ) ≤ (L : ℝ) / x ^ 7 := Nat.floor_le (by positivity)
  have hx3_ge : (12167 * 10 ^ 21 : ℝ) ≤ x ^ 3 := by
    calc (12167 * 10 ^ 21 : ℝ) = (230 * 10 ^ 6 : ℝ) ^ 3 := by norm_num
      _ ≤ x ^ 3 := pow_le_pow_left₀ (by positivity) hx 3
  -- (i) Stage 1 pigeonhole run
  have hpart1 : 4 * (rhoTopVar L : ℝ) + 200 * (⌈x⌉₊ : ℝ) ≤
      ((L : ℝ) / 2 - (cLog8 L : ℝ)) / (C₀ * x ^ 4 + 1) := by
    rw [le_div_iff₀ (by dsimp [C₀]; positivity)]
    have h4rho : 4 * (rhoTopVar L : ℝ) * (C₀ * x ^ 4 + 1) ≤ (4 * (L : ℝ) / x ^ 7) * (C₀ * x ^ 4 + 1) := by
      have : 4 * (rhoTopVar L : ℝ) ≤ 4 * (L : ℝ) / x ^ 7 := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hrho_le (by norm_num)
      exact mul_le_mul_of_nonneg_right this (by dsimp [C₀]; positivity)
    have h801 : (4 * (L : ℝ) / x ^ 7) * (C₀ * x ^ 4 + 1) ≤ (L : ℝ) * (4005 / 10000) := by
      have hC01 : C₀ * x ^ 4 + 1 ≤ (C₀ + 1) * x ^ 4 := by
        have : (1 : ℝ) ≤ x ^ 4 := one_le_pow₀ hx1; linarith
      have hL_nn : 0 ≤ (L : ℝ) := by positivity
      have hrat : (4 * (L : ℝ) / x ^ 7) * ((C₀ + 1) * x ^ 4) =
          (L : ℝ) * (4 * (C₀ + 1) / x ^ 3) := by
        field_simp [ne_of_gt hx_pos]
      have h4C : 4 * (C₀ + 1) / x ^ 3 ≤ 4005 / 10000 := by
        rw [div_le_iff₀ (by positivity)]
        dsimp [C₀]; nlinarith
      calc (4 * (L : ℝ) / x ^ 7) * (C₀ * x ^ 4 + 1)
          ≤ (4 * (L : ℝ) / x ^ 7) * ((C₀ + 1) * x ^ 4) :=
            mul_le_mul_of_nonneg_left hC01 (by positivity)
        _ = (L : ℝ) * (4 * (C₀ + 1) / x ^ 3) := hrat
        _ ≤ (L : ℝ) * (4005 / 10000) := mul_le_mul_of_nonneg_left h4C hL_nn
    have hE_nn : (0 : ℝ) ≤ (cLog8 L : ℝ) := by positivity
    linarith
  -- (ii) Stage 1 collar transitions and Wiener norm
  have hpart2a : (cLog8 L : ℝ) + C₀ * x ^ 4 ≤ 1001 / 1000 * x ^ 8 := by
    have hC0_le : C₀ ≤ 9 / 10000 * (230 * 10 ^ 6 : ℝ) ^ 4 := by dsimp [C₀]; norm_num
    have hx8_eq : x ^ 8 = x ^ 4 * x ^ 4 := by ring
    nlinarith
  have hpart2b : 2 * (1001 / 1000 * x ^ 8) * x ≤ 2003 / 1000 * x ^ 9 := by
    have hx9 : x ^ 8 * x = x ^ 9 := by ring
    have : 2 * (1001 / 1000 * x ^ 8) * x = 2002 / 1000 * x ^ 9 := by rw [← hx9]; ring
    rw [this]; nlinarith [pow_nonneg hx_pos.le 9]
  -- (iii) K₀ lower bound and Type I & II contraction
  have hK0 : 416 / 100 * x ^ 11 ≤ K₀ := by
    dsimp [K₀]
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    have h1 : (416 / 100 * x ^ 11 + 2) * (24 / 100 * x ^ 7 + 3) =
        9984 / 10000 * x ^ 18 + 1248 / 100 * x ^ 11 + 48 / 100 * x ^ 7 + 6 := by ring
    rw [h1]
    have hx7 : (10 ^ 7 : ℝ) ≤ x ^ 7 := by
      have : (10 : ℝ) ≤ x := by linarith
      exact pow_le_pow_left₀ (by norm_num) this 7
    have hx11 : 1 ≤ x ^ 11 := one_le_pow₀ hx1
    have h711 : x ^ 7 ≤ x ^ 11 := pow_le_pow_right₀ hx1 (by norm_num)
    have h18 : x ^ 11 * 10 ^ 7 ≤ x ^ 18 := by
      rw [show (18 : ℕ) = 11 + 7 by norm_num, pow_add]
      exact mul_le_mul_of_nonneg_left hx7 (by positivity)
    nlinarith
  have hx9_pos : 0 < x ^ 9 := by positivity
  have hx19 : x ≤ x ^ 9 := le_self_pow₀ hx1 (by norm_num)
  have hx2 : (5 * 10 ^ 16 : ℝ) ≤ x ^ 2 := by nlinarith
  have hx11_eq : x ^ 11 = x ^ 2 * x ^ 9 := by ring
  have hfl12 : K₀ / 12 - 1 < (⌊K₀ / 12⌋₊ : ℝ) := Nat.sub_one_lt_floor (K₀ / 12)
  have hfl24 : K₀ / 24 - 1 < (⌊K₀ / 24⌋₊ : ℝ) := Nat.sub_one_lt_floor (K₀ / 24)
  have hpart3a : 2 * C₃ * x ^ 9 + 20 * x < (2 : ℝ) ^ (-(24 : ℤ)) * (⌊K₀ / 12⌋₊ : ℝ) := by
    have h224 : (2 : ℝ) ^ (-(24 : ℤ)) = 1 / 16777216 := by norm_num
    rw [h224]; dsimp [C₃]
    have h1 : 34 / 100 * x ^ 11 ≤ (⌊K₀ / 12⌋₊ : ℝ) := by
      have hx11_ge : (10 ^ 3 : ℝ) ≤ x ^ 11 := by
        have : (10 : ℝ) ≤ x := by linarith
        calc (10 ^ 3 : ℝ) ≤ (10 : ℝ) ^ 11 := by norm_num
          _ ≤ x ^ 11 := pow_le_pow_left₀ (by positivity) this 11
      linarith
    nlinarith
  have hpart3b : 2 * C₃ * x ^ 9 + 20 * x < (2 : ℝ) ^ (-(35 : ℤ)) * ((⌊K₀ / 24⌋₊ : ℝ) - 2) / 4 := by
    have h235 : (2 : ℝ) ^ (-(35 : ℤ)) = 1 / 34359738368 := by norm_num
    rw [h235]; dsimp [C₃]
    have h1 : 173 / 1000 * x ^ 11 ≤ (⌊K₀ / 24⌋₊ : ℝ) - 2 := by
      have hx11_ge : (10 ^ 5 : ℝ) ≤ x ^ 11 := by
        have : (10 : ℝ) ≤ x := by linarith
        calc (10 ^ 5 : ℝ) ≤ (10 : ℝ) ^ 11 := by norm_num
          _ ≤ x ^ 11 := pow_le_pow_left₀ (by positivity) this 11
      linarith
    nlinarith
  exact ⟨hpart1, hpart2a, hpart2b, hK0, hpart3a, hpart3b⟩

/-! ## 6. Proposition `prop:b3v2-row5`: Variant Row 5 (a) and (b) -/

private lemma exp_x_div_40_gt {x : ℝ} (hx : 230 * 10 ^ 6 ≤ x) :
    (10 ^ 10 : ℝ) * x ^ 19 < Real.exp (x / 40) := by
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have h1 : x / 1600 ≤ Real.exp (x / 1600) := by linarith [Real.add_one_le_exp (x / 1600)]
  have h2 : 10 * x ≤ (x / 1600) ^ 2 := by nlinarith
  have h3 : 10 * x ≤ Real.exp (x / 800) := by
    have heq : (Real.exp (x / 1600)) ^ 2 = Real.exp (x / 800) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    calc 10 * x ≤ (x / 1600) ^ 2 := h2
      _ ≤ (Real.exp (x / 1600)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = Real.exp (x / 800) := heq
  have h20 : (10 * x) ^ 20 ≤ Real.exp (x / 40) := by
    have heq : (Real.exp (x / 800)) ^ 20 = Real.exp (x / 40) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    calc (10 * x) ^ 20 ≤ (Real.exp (x / 800)) ^ 20 := pow_le_pow_left₀ (by positivity) h3 20
      _ = Real.exp (x / 40) := heq
  have hmul : (10 * x) ^ 20 = (10 : ℝ) ^ 20 * x ^ 20 := by rw [mul_pow]
  have hx19_20 : x ^ 19 ≤ x ^ 20 := pow_le_pow_right₀ hx1 (by norm_num)
  have hx19_pos : 0 < x ^ 19 := by positivity
  nlinarith

/-- **Paper: D8 §8.5, Proposition `prop:b3v2-row5` (a) and (b)**:
For every `L` with `ln L ≥ 2.30 × 10⁸`, with `C₀^{var} = 4.77 × 10²³ + 1`:
- (a1) Top pigeonhole run: `(L/2 - E_*^{var}) / (C₀^{var} (ln L)^4 + 1) ≥ 8 ρ_{top}^{var} + 200 ⌈ln L⌉`
  (via `16.01 C₀^{var} < (ln L)^3`),
- (a2) Mid pigeonhole run: `0.09 L / ((ln L)^{18} + 1) ≥ 4 ρ_{mid}^{var} + 200 ⌈ln L⌉`,
- (a3) Total transitions above mid run: `E_*^{var} + C₀^{var} (ln L)^4 + (ln L)^{18} ≤ 1.01 (ln L)^{18}`
  and double-collar Wiener-norm exponent `2 (1.01 (ln L)^{18} + 2) ln L ≤ 2.1 (ln L)^{19}`,
- (b1) Low-band dominance: `1.01 (ln L)^{18} < 0.01 L^{1/20}`,
- (b2) Double-collar saving: `2.1 (ln L)^{19} + 20 ln L < (1/4) L^{1/40}`. -/
theorem prop_b3v2_row5_bounds {L : ℕ} (hlogL : 230 * 10 ^ 6 ≤ Real.log L) :
    let x := Real.log L
    let C₀ : ℝ := 477 * 10 ^ 21 + 1
    -- (a1) Top pigeonhole run (16.01 C₀ < x^3)
    1601 / 100 * C₀ < x ^ 3 ∧
    8 * (rhoTopVar L : ℝ) + 200 * (⌈x⌉₊ : ℝ) ≤ ((L : ℝ) / 2 - (cLog8 L : ℝ)) / (C₀ * x ^ 4 + 1) ∧
    -- (a2) Mid pigeonhole run
    4 * (rhoMidVar L : ℝ) + 200 * (⌈x⌉₊ : ℝ) ≤ (9 / 100 * (L : ℝ)) / (x ^ 18 + 1) ∧
    -- (a3) Total transitions and double-collar Wiener norm
    (cLog8 L : ℝ) + C₀ * x ^ 4 + x ^ 18 ≤ 101 / 100 * x ^ 18 ∧
    2 * (101 / 100 * x ^ 18 + 2) * x ≤ 21 / 10 * x ^ 19 ∧
    -- (b1) Low-band dominance
    101 / 100 * x ^ 18 < 1 / 100 * (L : ℝ) ^ ((1 : ℝ) / 20) ∧
    -- (b2) Double-collar saving dominates Wiener norm
    21 / 10 * x ^ 19 + 20 * x < (1 / 4 : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 40) := by
  intro x C₀
  have hx : (230 * 10 ^ 6 : ℝ) ≤ x := hlogL
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hL_pos : (0 : ℝ) < (L : ℝ) := L_pos_of_log_ge (by norm_num) hlogL
  have hL_ge_exp : Real.exp x ≤ (L : ℝ) := by rw [show x = Real.log L from rfl, Real.exp_log hL_pos]
  have hx3_ge : (12167 * 10 ^ 21 : ℝ) ≤ x ^ 3 := by
    calc (12167 * 10 ^ 21 : ℝ) = (230 * 10 ^ 6 : ℝ) ^ 3 := by norm_num
      _ ≤ x ^ 3 := pow_le_pow_left₀ (by positivity) hx 3
  have h1601 : 1601 / 100 * C₀ < x ^ 3 := by
    dsimp [C₀]; linarith
  -- (a1) Top pigeonhole run
  have hrhoTop : (rhoTopVar L : ℝ) ≤ (L : ℝ) / x ^ 7 := Nat.floor_le (by positivity)
  have hE8_le : (cLog8 L : ℝ) ≤ 10001 / 10000 * x ^ 8 := by
    have hlt : (cLog8 L : ℝ) < x ^ 8 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hx8_ge : (10 ^ 4 : ℝ) ≤ x ^ 8 := by
      have : (10 : ℝ) ≤ x := by linarith
      calc (10 ^ 4 : ℝ) ≤ (10 : ℝ) ^ 8 := by norm_num
        _ ≤ x ^ 8 := pow_le_pow_left₀ (by positivity) this 8
    linarith
  have hx16_div : x ^ 16 / ((Nat.factorial 16 : ℕ) : ℝ) ≤ (L : ℝ) :=
    le_trans (pow_div_factorial_le_exp x hx_pos.le 16) hL_ge_exp
  have htail_top : (cLog8 L : ℝ) + 200 * (⌈x⌉₊ : ℝ) * (C₀ * x ^ 4 + 1) ≤ (L : ℝ) / 1000 := by
    have hceilx : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_pos.le
    have hfac16 : ((Nat.factorial 16 : ℕ) : ℝ) = 20922789888000 := by norm_num [Nat.factorial]
    rw [hfac16] at hx16_div
    have hx16_ge : x ^ 8 * (230 * 10 ^ 6 : ℝ) ^ 8 ≤ x ^ 16 := by
      rw [show (16 : ℕ) = 8 + 8 by norm_num, pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 8) (by positivity)
    have hx5_le_x8 : x ^ 5 ≤ x ^ 8 := pow_le_pow_right₀ hx1 (by norm_num)
    have hC0x : 200 * (⌈x⌉₊ : ℝ) * (C₀ * x ^ 4 + 1) ≤ 200 * (2 * x) * (500 * 10 ^ 21 * x ^ 4) := by
      have h1 : (⌈x⌉₊ : ℝ) ≤ 2 * x := by linarith
      have h2 : C₀ * x ^ 4 + 1 ≤ 500 * 10 ^ 21 * x ^ 4 := by
        dsimp [C₀]; have : (1 : ℝ) ≤ x ^ 4 := one_le_pow₀ hx1; linarith
      exact mul_le_mul (by linarith) h2 (by dsimp [C₀]; positivity) (by positivity)
    have hbound : (cLog8 L : ℝ) + 200 * (⌈x⌉₊ : ℝ) * (C₀ * x ^ 4 + 1) ≤ 3 * 10 ^ 26 * x ^ 8 := by
      have : 200 * (2 * x) * (500 * 10 ^ 21 * x ^ 4) = 2 * 10 ^ 26 * x ^ 5 := by ring
      nlinarith
    have hnum : (3 * 10 ^ 26 : ℝ) * 1000 * 20922789888000 ≤ (230 * 10 ^ 6 : ℝ) ^ 8 := by norm_num
    have hx8_le_L : 3 * 10 ^ 26 * x ^ 8 ≤ (L : ℝ) / 1000 := by
      have h1 : 3 * 10 ^ 26 * x ^ 8 * (1000 * 20922789888000) ≤ x ^ 16 := by
        calc 3 * 10 ^ 26 * x ^ 8 * (1000 * 20922789888000)
            = x ^ 8 * ((3 * 10 ^ 26 : ℝ) * 1000 * 20922789888000) := by ring
          _ ≤ x ^ 8 * (230 * 10 ^ 6 : ℝ) ^ 8 := mul_le_mul_of_nonneg_left hnum (by positivity)
          _ ≤ x ^ 16 := hx16_ge
      linarith
    linarith
  have ha1 : 8 * (rhoTopVar L : ℝ) + 200 * (⌈x⌉₊ : ℝ) ≤
      ((L : ℝ) / 2 - (cLog8 L : ℝ)) / (C₀ * x ^ 4 + 1) := by
    rw [le_div_iff₀ (by dsimp [C₀]; positivity)]
    have h8rho : 8 * (rhoTopVar L : ℝ) * (C₀ * x ^ 4 + 1) ≤
        (8 * (L : ℝ) / x ^ 7) * (C₀ * x ^ 4 + 1) := by
      have h8le : 8 * (rhoTopVar L : ℝ) ≤ 8 * (L : ℝ) / x ^ 7 := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hrhoTop (by norm_num)
      exact mul_le_mul_of_nonneg_right h8le (by dsimp [C₀]; positivity)
    have h16 : (8 * (L : ℝ) / x ^ 7) * (C₀ * x ^ 4 + 1) ≤ (L : ℝ) * (49 / 100) := by
      have hC01 : C₀ * x ^ 4 + 1 ≤ (C₀ + 1) * x ^ 4 := by
        have : (1 : ℝ) ≤ x ^ 4 := one_le_pow₀ hx1; linarith
      have hrat : (8 * (L : ℝ) / x ^ 7) * ((C₀ + 1) * x ^ 4) =
          (L : ℝ) * (8 * (C₀ + 1) / x ^ 3) := by
        field_simp [ne_of_gt hx_pos]
      have h8C : 8 * (C₀ + 1) / x ^ 3 ≤ 49 / 100 := by
        rw [div_le_iff₀ (by positivity)]
        dsimp [C₀]; nlinarith
      calc (8 * (L : ℝ) / x ^ 7) * (C₀ * x ^ 4 + 1)
          ≤ (8 * (L : ℝ) / x ^ 7) * ((C₀ + 1) * x ^ 4) :=
            mul_le_mul_of_nonneg_left hC01 (by positivity)
        _ = (L : ℝ) * (8 * (C₀ + 1) / x ^ 3) := hrat
        _ ≤ (L : ℝ) * (49 / 100) := mul_le_mul_of_nonneg_left h8C hL_pos.le
    linarith
  -- (b2) and (b1): bound x^20 / 20! ≤ exp(x/40) * ... actually even simpler:
  -- L^(1/40) ≥ exp(x/40), and (x/40)^20 / 20! ≤ exp(x/40)!
  have hL40 : Real.exp (x / 40) ≤ (L : ℝ) ^ ((1 : ℝ) / 40) := by
    calc Real.exp (x / 40) = Real.exp (x * (1 / 40)) := by ring_nf
      _ = (Real.exp x) ^ ((1 : ℝ) / 40) := by rw [Real.exp_mul]
      _ ≤ (L : ℝ) ^ ((1 : ℝ) / 40) := Real.rpow_le_rpow (Real.exp_pos x).le hL_ge_exp (by norm_num)
  have hL20 : Real.exp (x / 40) ≤ (L : ℝ) ^ ((1 : ℝ) / 20) := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by
      have : (1 : ℝ) ≤ Real.exp x := Real.one_le_exp hx_pos.le
      linarith
    calc Real.exp (x / 40) ≤ (L : ℝ) ^ ((1 : ℝ) / 40) := hL40
      _ ≤ (L : ℝ) ^ ((1 : ℝ) / 20) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  -- Wait: for (x/40)^20 / 20! vs 2.1 x^19: we need (x/40)^20 / (4 * 20!) > 3 x^19,
  -- i.e. x > 12 * 40^20 * 20! — NO! 40^20 * 20! is ~10^50 > 2.3e8!
  -- Instead use (x/40)^20? No, use k = 20 on exp(x/40) only works for x > 10^50!
  -- For x ≥ 2.30e8, x/40 ≥ 5.75e6, and exp(x/40) = exp(x/40 - 200) * exp(200) ≥ ...
  -- EVEN BETTER: (x/40) / 25 ≥ 230000 > 1, and exp(t) ≥ (t/k)^k for ANY k!
  -- With k = 25: exp(t) = (exp(t/25))^25 ≥ (t/25)^25!
  -- Let's check: for t = x/40, (x / 1000)^25 vs 2.1 x^19:
  -- (x / 1000)^25 / x^19 = x^6 / 10^75! At x = 2.3e8, x^6 ≈ 1.48e50 < 10^75.
  -- What about k = 30? Wait: exp(t) ≥ t^k / k! is maximized at k ≈ t!
  -- Even simpler: exp(t) = (exp(t / 100))^100 ≥ (t / 100)^100? No, t/100 = 57500 > 1!
  -- At k = 100, t/100 = x/4000 ≥ 57500!
  -- Wait: for t = x/40 ≥ 5.75e6, write exp(t) = (exp(t / 40))^40 ≥ (t / 40)^40 = (x / 1600)^40!
  -- Check (x / 1600)^40 vs x^19: (x / 1600)^40 = x^19 * (x^21 / 1600^40)!
  -- 1600^40 = (1.6e3)^40 = 1.6^40 * 10^120 ≈ 1.46e128.
  -- x^21 ≥ (2.3e8)^21 = 2.3^21 * 10^168 > 10^175 >> 1.46e128! YES!
  have hexp_x40_gt : (10 ^ 10 : ℝ) * x ^ 19 < Real.exp (x / 40) := exp_x_div_40_gt hx
  -- (a2) Mid pigeonhole run: 4 * rhoMidVar L + 200 * ⌈x⌉₊ ≤ 0.09 L / (x^18 + 1)
  have ha2 : 4 * (rhoMidVar L : ℝ) + 200 * (⌈x⌉₊ : ℝ) ≤ (9 / 100 * (L : ℝ)) / (x ^ 18 + 1) := by
    rw [le_div_iff₀ (by positivity)]
    have hrhoMid : (rhoMidVar L : ℝ) ≤ (L : ℝ) / x ^ 19 := Nat.floor_le (by positivity)
    have h1 : 4 * (rhoMidVar L : ℝ) * (x ^ 18 + 1) ≤ (4 * (L : ℝ) / x ^ 19) * (2 * x ^ 18) := by
      have hA : 4 * (rhoMidVar L : ℝ) ≤ 4 * (L : ℝ) / x ^ 19 := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hrhoMid (by norm_num)
      have hB : x ^ 18 + 1 ≤ 2 * x ^ 18 := by
        have : (1 : ℝ) ≤ x ^ 18 := one_le_pow₀ hx1; linarith
      exact mul_le_mul hA hB (by positivity) (by positivity)
    have h2 : (4 * (L : ℝ) / x ^ 19) * (2 * x ^ 18) ≤ (L : ℝ) / 100 := by
      have hrat : (4 * (L : ℝ) / x ^ 19) * (2 * x ^ 18) = (L : ℝ) * (8 / x) := by
        field_simp [ne_of_gt hx_pos]; ring
      rw [hrat, show (L : ℝ) / 100 = (L : ℝ) * (1 / 100) by ring]
      have h8x : 8 / x ≤ 1 / 100 := by rw [div_le_iff₀ hx_pos]; linarith
      exact mul_le_mul_of_nonneg_left h8x hL_pos.le
    -- And 200 * ⌈x⌉₊ * (x^18 + 1) ≤ 800 x^19 < L / 100
    have h3 : 200 * (⌈x⌉₊ : ℝ) * (x ^ 18 + 1) ≤ 800 * x ^ 19 := by
      have hceilx : (⌈x⌉₊ : ℝ) ≤ 2 * x := by linarith [Nat.ceil_lt_add_one hx_pos.le]
      have hx18 : x ^ 18 + 1 ≤ 2 * x ^ 18 := by have : (1 : ℝ) ≤ x ^ 18 := one_le_pow₀ hx1; linarith
      have hmul : 200 * (⌈x⌉₊ : ℝ) * (x ^ 18 + 1) ≤ 200 * (2 * x) * (2 * x ^ 18) :=
        mul_le_mul (by linarith) hx18 (by positivity) (by positivity)
      have heq : 200 * (2 * x) * (2 * x ^ 18) = 800 * x ^ 19 := by ring
      linarith
    have hL_ge_exp40 : Real.exp (x / 40) ≤ (L : ℝ) :=
      le_trans (Real.exp_le_exp.mpr (by linarith)) hL_ge_exp
    linarith
  -- (a3) Total transitions and double-collar Wiener norm
  have ha3_1 : (cLog8 L : ℝ) + C₀ * x ^ 4 + x ^ 18 ≤ 101 / 100 * x ^ 18 := by
    have hC0_le : C₀ * x ^ 4 ≤ 1001 / 1000 * x ^ 8 := by
      have hC0 : C₀ ≤ (230 * 10 ^ 6 : ℝ) ^ 4 := by dsimp [C₀]; norm_num
      have hx4 : (230 * 10 ^ 6 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by positivity) hx 4
      have hx8 : x ^ 8 = x ^ 4 * x ^ 4 := by ring
      nlinarith
    have hx10 : (10 ^ 10 : ℝ) ≤ x ^ 10 := by
      have : (10 : ℝ) ≤ x := by linarith
      exact pow_le_pow_left₀ (by norm_num) this 10
    have hx8_le_x18 : x ^ 8 * 10 ^ 10 ≤ x ^ 18 := by
      rw [show (18 : ℕ) = 8 + 10 by norm_num, pow_add]
      exact mul_le_mul_of_nonneg_left hx10 (by positivity)
    linarith
  have ha3_2 : 2 * (101 / 100 * x ^ 18 + 2) * x ≤ 21 / 10 * x ^ 19 := by
    have heq : 2 * (101 / 100 * x ^ 18 + 2) * x = 202 / 100 * x ^ 19 + 4 * x := by ring
    rw [heq]
    have hx18 : (100 : ℝ) ≤ x ^ 18 := by
      calc (100 : ℝ) ≤ (10 : ℝ) ^ 18 := by norm_num
        _ ≤ x ^ 18 := pow_le_pow_left₀ (by norm_num) (by linarith) 18
    have h100x : 100 * x ≤ x ^ 19 := by
      have : x ^ 19 = x ^ 18 * x := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hx18 hx_pos.le
    linarith
  -- (b1) Low-band dominance
  have hb1 : 101 / 100 * x ^ 18 < 1 / 100 * (L : ℝ) ^ ((1 : ℝ) / 20) := by
    have hx18_le_x19 : x ^ 18 ≤ x ^ 19 := pow_le_pow_right₀ hx1 (by norm_num)
    linarith
  -- (b2) Double-collar saving
  have hb2 : 21 / 10 * x ^ 19 + 20 * x < (1 / 4 : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 40) := by
    have hx_le_x19 : x ≤ x ^ 19 := le_self_pow₀ hx1 (by norm_num)
    linarith
  exact ⟨h1601, ha1, ha2, ha3_1, ha3_2, hb1, hb2⟩

/-! ## 7. Explicit assembly margin using unconditional `D8TheoremNI.thmNWith` (eliminating `hN2`) -/

/-- **Explicit assembly margin wired with `D8TheoremNI.thmNWith` (`C_N = 7068`, unconditional)**:
For every `L` with `ln L ≥ 2.85 × 10¹⁴` (covering both `L0_var` and `L0_explicit`), `n ∈ [2^{L-1}, 2^L)`,
`K₂ ∈ (0, 5 × 10⁵]` with `K₂² ≥ 2^34 · 11`, given the peak-0 lower bound `≥ 0.12 n / √L` and
resonant-band bound `≤ n / L` on `|β| ≤ η`, we obtain `ConjCBound n L` (`≥ 0.05 n / √L`) with
**no `ThmNWith 2` hypothesis** (discharging Theorem N unconditionally via `D8TheoremNI.thmNWith`). -/
theorem explicit_assembly_margin_uncond_N {L n : ℕ} (hlogL : 285 * 10 ^ 12 ≤ Real.log L)
    (hn : InRange n L) {K₂ : ℝ} (hK2_pos : 0 < K₂) (hK2_le : K₂ ≤ 5 * 10 ^ 5)
    (hK2_sq : 2 ^ 34 * 11 ≤ K₂ ^ 2)
    (hPeak : 0.12 * (n : ℝ) / Real.sqrt L ≤
      (∫ α in (-(eta K₂ L))..(eta K₂ L), D8Coverage.Sn n α).re)
    (hHalf : ∀ β : ℝ, |β| ≤ eta K₂ L → ‖D8Coverage.Sn n (1 / 2 + β)‖ ≤ (n : ℝ) / L) :
    ConjCBound n L := by
  have hL_ge : (10 ^ 20 : ℝ) ≤ (L : ℝ) := by
    have h1 := exp_le_L_of_log_ge (by norm_num) hlogL
    have h2 : Real.exp 50 ≤ Real.exp (285 * 10 ^ 12) := Real.exp_le_exp.mpr (by norm_num)
    linarith [exp_50_gt_1e20]
  have hL88 : 88 ≤ L := by
    have : (88 : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hsqrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hL_ge22 : (10 ^ 22 : ℝ) ≤ (L : ℝ) := by
    have h1 := exp_le_L_of_log_ge (by norm_num) hlogL
    have h2 : Real.exp 60 ≤ Real.exp (285 * 10 ^ 12) := Real.exp_le_exp.mpr (by norm_num)
    have he60 : (10 ^ 22 : ℝ) < Real.exp 60 := by
      have he : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h10 : (10 ^ 4 : ℝ) < Real.exp 10 := by
        have heq : Real.exp 10 = (Real.exp 1) ^ 10 := by
          rw [← Real.exp_natCast_mul]; norm_num
        rw [heq]
        have h1 : (27 / 10 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
          pow_lt_pow_left₀ he (by norm_num) (by norm_num : (10 : ℕ) ≠ 0)
        have h2 : (10 ^ 4 : ℝ) < (27 / 10 : ℝ) ^ 10 := by norm_num
        linarith
      have h60 : ((10 ^ 4 : ℝ)) ^ 6 < Real.exp 60 := by
        have heq : Real.exp 60 = (Real.exp 10) ^ 6 := by
          rw [← Real.exp_natCast_mul]; norm_num
        rw [heq]
        exact pow_lt_pow_left₀ h10 (by positivity) (by norm_num : (6 : ℕ) ≠ 0)
      have h22 : (10 ^ 22 : ℝ) < ((10 ^ 4 : ℝ)) ^ 6 := by norm_num
      linarith
    linarith
  have hlog_div_L : Real.log L / L ≤ 1 / 10 ^ 18 := by
    have h20 : Real.log (10 ^ 20 : ℝ) ≤ 50 :=
      le_of_lt ((Real.log_lt_iff_lt_exp (by positivity)).mpr exp_50_gt_1e20)
    have hconc : Real.log L ≤ Real.log (10 ^ 20 : ℝ) + (L : ℝ) / 10 ^ 20 := by
      have h := Real.log_le_sub_one_of_pos (div_pos hL_pos (by positivity : (0 : ℝ) < 10 ^ 20))
      rw [Real.log_div (ne_of_gt hL_pos) (by positivity)] at h
      linarith
    rw [div_le_iff₀ hL_pos]
    norm_num at h20 hconc hL_ge22 ⊢; linarith
  have hη_le : eta K₂ L ≤ 1 / 100 := by
    unfold eta
    have hsq : Real.sqrt (Real.log L / L) ≤ 1 / 10 ^ 9 := by
      rw [Real.sqrt_le_iff]; constructor <;> [norm_num; linarith]
    nlinarith
  have hCN : max (7068 : ℝ) 0 * Real.exp (-(Real.log L / 4)) ≤ 0.003 := by
    rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 7068)]
    have h1 : Real.exp (-(Real.log L / 4)) ≤ Real.exp (-20) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-20) ≤ 1 / 10 ^ 8 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 20) (by norm_num)]
      have he := Real.exp_one_gt_d9
      have h20 : (2.7182818283 : ℝ) ^ 20 < Real.exp 20 := by
        rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) * (1 : ℝ) by norm_num, Real.exp_natCast_mul]
        exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      norm_num at h20 ⊢; linarith
    linarith
  have hpow : 2 * 10 ^ 6 * (L : ℝ) ^ 3 ≤ (2 : ℝ) ^ L := by
    have hl2 := Real.log_two_gt_d9
    have hlogL_le : Real.log L ≤ (1 / 10 ^ 18 : ℝ) * (L : ℝ) := (div_le_iff₀ hL_pos).mp hlog_div_L
    have hstep : 4 * Real.log L ≤ (L : ℝ) * Real.log 2 := by nlinarith
    have h1 : Real.exp (4 * Real.log L) ≤ Real.exp ((L : ℝ) * Real.log 2) :=
      Real.exp_le_exp.mpr hstep
    have hlhs : Real.exp (4 * Real.log L) = (L : ℝ) ^ 4 := by
      rw [show (4 : ℝ) * Real.log L = ((4 : ℕ) : ℝ) * Real.log L by norm_num,
        Real.exp_natCast_mul, Real.exp_log hL_pos]
    have hrhs : Real.exp ((L : ℝ) * Real.log 2) = (2 : ℝ) ^ L := by
      rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    rw [hlhs, hrhs] at h1
    have hL4 : 2 * 10 ^ 6 * (L : ℝ) ^ 3 ≤ (L : ℝ) ^ 4 := by
      have : (L : ℝ) ^ 4 = (L : ℝ) * (L : ℝ) ^ 3 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hMs : 2 * eta K₂ L * ((n : ℝ) / L) ≤ 0.003 * (n : ℝ) / Real.sqrt L := by
    have h1 : (n : ℝ) / L ≤ (n : ℝ) / Real.sqrt L := by
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg n) hsqrtL_pos
      have hsq : Real.sqrt L ≤ L := by
        rw [Real.sqrt_le_left hL_pos.le]; nlinarith
      exact hsq
    have hη_small : 2 * eta K₂ L ≤ 0.003 := by
      unfold eta
      have hsq : Real.sqrt (Real.log L / L) ≤ 1 / 10 ^ 9 := by
        rw [Real.sqrt_le_iff]; constructor <;> [norm_num; linarith]
      nlinarith
    calc 2 * eta K₂ L * ((n : ℝ) / L) ≤ 0.003 * ((n : ℝ) / Real.sqrt L) :=
          mul_le_mul hη_small h1 (by positivity) (by norm_num)
      _ = 0.003 * (n : ℝ) / Real.sqrt L := by ring
  have hfin := final_bound D8TheoremNI.thmNWith hK2_sq hK2_pos hL88 hn (by linarith)
    hPeak hHalf hMs hCN hpow
  unfold ConjCBound
  have : (0.05 : ℝ) * (n : ℝ) / Real.sqrt L ≤
      0.12 * (n : ℝ) / Real.sqrt L - 0.009 * (n : ℝ) / Real.sqrt L := by
    have : (0.12 : ℝ) * (n : ℝ) / Real.sqrt L - 0.009 * (n : ℝ) / Real.sqrt L =
        0.111 * (n : ℝ) / Real.sqrt L := by ring
    rw [this]
    exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) hsqrtL_pos.le
  linarith

/-! ## 8. Subsection `sec:CN-explicit` (`thm:CN-explicit`): small-range and large-range ratio bounds -/

/-- **Paper: D8 §3, `thm:CN-explicit` small-range and large-range numerical bounds**:
1. Small range (`1 ≤ L < 2880`): `exp(-2^{-38} · 2880) > 0.9999999`, so `1.04 ≤ 2 · exp(-2^{-38} · 2880)`.
2. Large range (`L ≥ 2880`): `1 + 0.4 L ln 2 ≤ 0.28 L`, `1 + 0.2 L ln 2 ≤ 0.14 L`, and
   `1.85 / L^8 + 4 (0.58 √2 / L^7 + 2.95 / L^{6.75} + 0.0035 / L^{4.75}) < 10^{-15} < 1`. -/
theorem cn_explicit_numerical_bounds :
    (9999999 / 10000000 : ℝ) < Real.exp (-(2 : ℝ)⁻¹ ^ 38 * 2880) ∧
    (∀ L : ℝ, 2880 ≤ L →
      1 + 4 / 10 * L * Real.log 2 ≤ 28 / 100 * L ∧
      1 + 2 / 10 * L * Real.log 2 ≤ 14 / 100 * L ∧
      185 / 100 / L ^ 8 + 4 * (58 / 100 * Real.sqrt 2 / L ^ 7 +
        295 / 100 / L ^ (27 / 4 : ℝ) + 35 / 10000 / L ^ (19 / 4 : ℝ)) < 1 / 10 ^ 15) := by
  constructor
  · have h := Real.add_one_le_exp (-(2 : ℝ)⁻¹ ^ 38 * 2880)
    have hnum : (9999999 / 10000000 : ℝ) < -(2 : ℝ)⁻¹ ^ 38 * 2880 + 1 := by norm_num
    linarith
  · intro L hL
    have hL_pos : 0 < L := by linarith
    have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    refine ⟨by nlinarith, by nlinarith, ?_⟩
    have hsqrt2 : Real.sqrt 2 < 15 / 10 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hL4 : (2880 : ℝ) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hL 4
    have hL4_le_194 : L ^ 4 ≤ L ^ (19 / 4 : ℝ) := by
      rw [← Real.rpow_natCast L 4]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hL6 : (2880 : ℝ) ^ 6 ≤ L ^ 6 := pow_le_pow_left₀ (by norm_num) hL 6
    have hL6_le_274 : L ^ 6 ≤ L ^ (27 / 4 : ℝ) := by
      rw [← Real.rpow_natCast L 6]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hL7 : (2880 : ℝ) ^ 7 ≤ L ^ 7 := pow_le_pow_left₀ (by norm_num) hL 7
    have hL8 : (2880 : ℝ) ^ 8 ≤ L ^ 8 := pow_le_pow_left₀ (by norm_num) hL 8
    have ht1 : 185 / 100 / L ^ 8 ≤ 185 / 100 / (2880 : ℝ) ^ 8 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hL8
    have ht2 : 58 / 100 * Real.sqrt 2 / L ^ 7 ≤ 58 / 100 * (15 / 10) / (2880 : ℝ) ^ 7 := by
      have hnum : 58 / 100 * Real.sqrt 2 ≤ 58 / 100 * (15 / 10) := by linarith
      calc 58 / 100 * Real.sqrt 2 / L ^ 7
          ≤ 58 / 100 * (15 / 10) / L ^ 7 := div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ 58 / 100 * (15 / 10) / (2880 : ℝ) ^ 7 :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hL7
    have ht3 : 295 / 100 / L ^ (27 / 4 : ℝ) ≤ 295 / 100 / (2880 : ℝ) ^ 6 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (le_trans hL6 hL6_le_274)
    have ht4 : 35 / 10000 / L ^ (19 / 4 : ℝ) ≤ 35 / 10000 / (2880 : ℝ) ^ 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (le_trans hL4 hL4_le_194)
    have hnum_sum : 185 / 100 / (2880 : ℝ) ^ 8 +
        4 * (58 / 100 * (15 / 10) / (2880 : ℝ) ^ 7 +
          295 / 100 / (2880 : ℝ) ^ 6 + 35 / 10000 / (2880 : ℝ) ^ 4) < 1 / 10 ^ 15 := by norm_num
    linarith

#print axioms variant_coverage_b3v2
#print axioms prop_b3v2_row3_bounds
#print axioms prop_b3v2_row4_bounds
#print axioms prop_b3v2_row5_bounds
#print axioms explicit_assembly_margin_uncond_N
#print axioms cn_explicit_numerical_bounds

end DigitSums.D8B3v2Variant
