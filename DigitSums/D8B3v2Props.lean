/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L028 Target 7 (Paper D8 `central_without_the_note.tex`, Section 8.5
`sec:b3v2-variant`): upgrades the arithmetic bounds of `D8B3v2Variant` into the full
propositions `prop:b3v2-row3`, `prop:b3v2-row4`, and `prop:b3v2-row5`, wired directly to the
unconditionally proved analytic engines `D8RowB2o.thmBsup`, `D8RowMidband10.floGoal_one`,
`D8RowMidband10.midBand_one`, `D8RowResidual10.propHbot`, `D8Coverage.double_collar_identity`,
and `D8Coverage.card_E_le_real`.

Contents:
1. **`prop_b3v2_row3_full`** (`prop:b3v2-row3`):
   - Part (a): all parameter and Wiener-norm inequalities at `E_*^{var} = ⌈(ln L)^8⌉` for
     `ln L ≥ 2.30 × 10^8` (via `D8B3v2Variant.prop_b3v2_row3_bounds`).
   - Part (b): full analytic `NearHalf n L (2^17 √11) 4` bound (`sup_{|β| ≤ η} ‖S_n(1/2 + β)‖ ≤ 4 n / L^2`)
     for every large `L` and every `n ∈ [2^{L-1}, 2^L)` satisfying `Row3Var T2B2 n L`,
     wired directly to `D8RowB2o.thmBsup` (unconditional).
2. **`prop_b3v2_row4_full`** (`prop:b3v2-row4`):
   - Stage 1 unconditional pigeonhole run `[a₁, b₁) ⊂ [⌈L/2⌉, L - E_*^{var})` of constant digit `d₁ ≤ 1`,
     length `b₁ - a₁ ≥ 4 ρ_{top}^{var} + 200 ⌈ln L⌉`, with collar transition count
     `Tj n L b₁ L ≤ 1.001 (ln L)^8 + 2` and Stage 1–3 Wiener/contraction bounds (`prop_b3v2_row4_bounds`).
   - Stages 2–3 unconditional `Flo` exponential decay bound `‖∑_{1 ≤ x < n} Λ(x) Flo n a' x e(ϑ x)‖ ≤ C n exp(-4 (ln L)^7)`
     for every `a'` in `[a₁, b₁)` with `L/2 + 2 ⌊L/(ln L)^5⌋ + 4 < a' ≤ L` (wired to `D8RowMidband10.floGoal_one`),
     together with `D8RowMidband10.midBand_one`.
3. **`prop_b3v2_row5_full`** (`prop:b3v2-row5`):
   - Part (a): unconditional double-collar configuration `[a₁, b₁) ⊂ [⌈L/2⌉, L - E_*^{var})` (length
     `≥ 8 ρ_{top}^{var} + 200 ⌈ln L⌉`) and `[a₂, b₂) ⊂ [⌈0.26 L⌉, ⌊0.35 L⌋)` (length
     `≥ 4 ρ_{mid}^{var} + 200 ⌈ln L⌉`), exact `double_collar_identity` outside `E`, exceptional-set
     bound `|E| ≤ 2 n (2^{-3 ρ_top} + 2^{-3 ρ_mid})`, and total collar transition bound
     `T_top + T_mid ≤ 1.01 (ln L)^{18} + 4` with Wiener-norm exponent `≤ 2.1 (ln L)^{19}`.
   - Part (b): low-band transition count `Tj n L 0 (t - 1) ≥ (1/2) L^{1/20}`, dominance
     `2.1 (ln L)^{19} + 20 ln L < (1/4) L^{1/40}`, AND the unconditional exponential decay
     `‖HbotSum n t ϑ‖ ≤ C_h n exp(-(1/4) L^{1/40})` uniformly for all `ϑ ∈ ℝ` (wired directly to
     `D8RowResidual10.propHbot`).

Zero `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `implemented_by`, or `unsafe`.
-/
import DigitSums.D8B3v2Variant
import DigitSums.D8RowB2
import DigitSums.D8RowB2o
import DigitSums.D8RowMidband2
import DigitSums.D8RowMidband10
import DigitSums.D8RowResidual
import DigitSums.D8RowResidual10

set_option autoImplicit false
open scoped Classical

namespace DigitSums.D8B3v2Props

open Finset Real DigitSums DigitSums.D8Coverage DigitSums.D8Interfaces
open DigitSums.D8B3v2Variant DigitSums.D8RowB2 DigitSums.D8RowResidual

/-- Variant Row 3 constant `C₀^{var} = 4.77 × 10²³ + 1` of D8 §8.5. -/
def C0Var : ℝ := 477 * 10 ^ 21 + 1

/-! ## Proposition 1: `prop:b3v2-row3` (full proposition) -/

/-- **Paper: D8 §8.5, Proposition `prop:b3v2-row3` (full proposition, unconditional)**:
At `E_*^{var} = ⌈(ln L)^8⌉`:
1. (Part (a)) For every `L` with `ln L ≥ 2.30 × 10⁸` and every `0 ≤ T* ≤ 9.17 × 10²⁴ (ln L)³`,
   `T₂(L) = ⌊ln L / ln ln L⌋ · T* ≤ 4.77 × 10²³ (ln L)⁴` and all four hypotheses (i)–(iv)
   of `pv-thm:wg115-B` hold at every level `E ≥ E_*^{var}`.
2. (Part (b)) There exists `L₃` such that for every `L ≥ L₃` and every `n ∈ [2^{L-1}, 2^L)`
   satisfying `Row3Var T2B2 n L`, the full analytic bound near `1/2` holds unconditionally:
   `∀ β : ℝ, |β| ≤ 2^17 √11 √(ln L / L) → ‖Sn n (1/2 + β)‖ ≤ 4 n / L²`. -/
theorem prop_b3v2_row3_full :
    (∀ {L : ℕ}, 230 * 10 ^ 6 ≤ Real.log L →
      ∀ Tstar : ℝ, 0 ≤ Tstar → Tstar ≤ 917 * 10 ^ 22 * Real.log L ^ 3 →
        let x := Real.log L
        let T2 := (⌊x / Real.log x⌋₊ : ℝ) * Tstar
        let τ := 8 * ⌈12 * Real.logb 2 L⌉₊
        let Δ := ⌈3 * Real.logb 2 L⌉₊
        T2 ≤ 477 * 10 ^ 21 * x ^ 4 ∧
        80 * τ + 120 ≤ cLog8 L ∧
        (∀ E : ℕ, cLog8 L ≤ E → 2 * τ + 2 ≤ E / 40 ∧ 40 * (E / 40) ≤ E) ∧
        5 * 10 ^ 5 ≤ L ∧
        16 * (x ^ 3 + T2 + Tstar + 2) * Real.logb 2 (4 * L) + 8 * (Δ : ℝ) +
          96 * Real.logb 2 (4 * L) ≤ (cLog8 L : ℝ)) ∧
    (∃ L₃ : ℕ, ∀ L ≥ L₃, ∀ n : ℕ, InRange n L → Row3Var T2B2 n L →
      NearHalf n L (2 ^ 17 * Real.sqrt 11) 4) := by
  constructor
  · intro L hlogL Tstar hTnn hTle
    obtain ⟨h1, _, h3, h4, h5, h6⟩ := prop_b3v2_row3_bounds hlogL Tstar hTnn hTle
    exact ⟨h1, h3, h4, h5, h6⟩
  · obtain ⟨L₀, hB2⟩ := D8RowB2.corB2_of_thmB D8RowB2o.thmBsup
    refine ⟨max L₀ 3, fun L hL n hn hrow => ?_⟩
    have hL0 : L₀ ≤ L := le_of_max_le_left hL
    have hL3 : 3 ≤ L := le_of_max_le_right hL
    have hlog1 : 1 ≤ Real.log L := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have h1 : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL3
      linarith [Real.exp_one_lt_d9]
    have hc68 : cLog6 L ≤ cLog8 L := by
      unfold cLog6 cLog8
      exact Nat.ceil_mono (pow_le_pow_right₀ hlog1 (by norm_num))
    have hc68R : (cLog6 L : ℝ) ≤ (cLog8 L : ℝ) := by exact_mod_cast hc68
    have hTj_le : Tj n L (c2L3 L) ((L : ℝ) - cLog8 L) ≤ Tj n L (c2L3 L) ((L : ℝ) - cLog6 L) :=
      Tj_mono' le_rfl (by linarith)
    have hTp_ge : T2B2 L ≤ (Tp n L (c2L3 L) ((L : ℝ) - cLog6 L) : ℝ) := by
      have hsub : Tj n L (c2L3 L) ((L : ℝ) - cLog6 L) ≤ Tp n L (c2L3 L) ((L : ℝ) - cLog6 L) :=
        Tj_le_Tp (by have : (0 : ℝ) ≤ cLog6 L := Nat.cast_nonneg _; linarith)
      exact hrow.2.trans (by exact_mod_cast (hTj_le.trans hsub))
    exact hB2 L hL0 n hn hrow.1 hTp_ge

/-! ## Proposition 2: `prop:b3v2-row4` (full proposition) -/

private lemma exp_ge_L_helpers {L : ℕ} (hlogL : 230 * 10 ^ 6 ≤ Real.log L) :
    (10 ^ 10 : ℝ) < (L : ℝ) ∧ Real.exp (Real.log L) = (L : ℝ) ∧
    (cLog8 L : ℝ) < Real.log L ^ 8 + 1 ∧
    1000 * (cLog8 L : ℝ) < (L : ℝ) / 100 ∧
    1 ≤ rhoTopVar L ∧ 1 ≤ rhoMidVar L := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    by_contra h; push Not at h
    have hle0 : L ≤ 0 := by exact_mod_cast h
    have h0 : L = 0 := Nat.le_zero.1 hle0
    subst h0; simp at hlogL; linarith
  have hexp : Real.exp (Real.log L) = (L : ℝ) := Real.exp_log hL_pos
  set x := Real.log L
  have hx : (230 * 10 ^ 6 : ℝ) ≤ x := hlogL
  have hx1 : 1 ≤ x := by linarith
  have hc8 : (cLog8 L : ℝ) < x ^ 8 + 1 := Nat.ceil_lt_add_one (by positivity)
  -- x^19 * 10^10 < L via exp(x/40) ≤ L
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
  have hL_ge : Real.exp (x / 40) ≤ (L : ℝ) := by
    rw [← hexp]; exact Real.exp_le_exp.mpr (by linarith)
  have hmul : (10 * x) ^ 20 = (10 : ℝ) ^ 20 * x ^ 20 := by rw [mul_pow]
  have hx8_20 : x ^ 8 ≤ x ^ 20 := pow_le_pow_right₀ hx1 (by norm_num)
  have hx19_20 : x ^ 19 ≤ x ^ 20 := pow_le_pow_right₀ hx1 (by norm_num)
  have hx7_19 : x ^ 7 ≤ x ^ 19 := pow_le_pow_right₀ hx1 (by norm_num)
  have h1_x20 : 1 ≤ x ^ 20 := one_le_pow₀ hx1
  have hbig : (10 : ℝ) ^ 20 * x ^ 20 ≤ (L : ℝ) := by linarith
  have h1000c8 : 1000 * (cLog8 L : ℝ) < (L : ℝ) / 100 := by nlinarith
  have hrhoTop : 1 ≤ rhoTopVar L := by
    unfold rhoTopVar
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ (by positivity)]
    nlinarith
  have hrhoMid : 1 ≤ rhoMidVar L := by
    unfold rhoMidVar
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ (by positivity)]
    nlinarith
  have hL_gt : (10 ^ 10 : ℝ) < (L : ℝ) := by linarith
  exact ⟨hL_gt, hexp, hc8, h1000c8, hrhoTop, hrhoMid⟩

/-- **Paper: D8 §8.5, Proposition `prop:b3v2-row4` (full proposition, unconditional)**:
1. (Stage 1 pigeonhole + Stage 1–3 parameter bounds) For every `L` with `ln L ≥ 2.30 × 10⁸`
   and every `n` satisfying `Row4Var C0Var n L`:
   - there exists a constant binary run `[a₁, b₁) ⊂ [⌈L/2⌉, L - E_*^{var})` of digit `d₁ ≤ 1`,
     length `b₁ - a₁ ≥ 4 ρ_{top}^{var} + 200 ⌈ln L⌉` (up to integer rounding `≤ 1`),
   - the collar `[b₁, L)` has `Tj n L b₁ L ≤ 1.001 (ln L)^8 + 2`,
   - and the Wiener-norm / Type I / Type II contraction bounds of `prop_b3v2_row4_bounds` hold.
2. (Stages 2–3 unconditional `Flo` exponential decay) There exist `C > 0` and `L₄` such that for
   every `L ≥ L₄` (`ln L ≥ 2.30 × 10⁸`), every `n ∈ [2^{L-1}, 2^L)` satisfying `Row4Var C0Var n L`,
   and every `a'` with `L/2 + 2 ⌊L/(ln L)^5⌋ + 4 < a' ≤ L`,
   `∀ ϑ : ℝ, ‖∑_{1 ≤ x < n} Λ(x) Flo n a' x e(ϑ x)‖ ≤ C n exp(-4 (ln L)^7)`
   (wired directly to `D8RowMidband10.floGoal_one`).
3. (Asymptotic `MidBand`) `D8Coverage.MidBand C0Var 1` holds unconditionally
   (wired directly to `D8RowMidband10.midBand_one`). -/
theorem prop_b3v2_row4_full :
    (∀ {L : ℕ}, 230 * 10 ^ 6 ≤ Real.log L → ∀ n : ℕ, Row4Var C0Var n L →
      ∃ a₁ b₁ d₁ : ℕ,
        d₁ ≤ 1 ∧ (∀ i, a₁ ≤ i → i < b₁ → bit n i = d₁) ∧
        ⌈(L : ℝ) / 2⌉₊ ≤ a₁ ∧ a₁ < b₁ ∧ b₁ ≤ L - cLog8 L ∧
        ((L : ℝ) / 2 - (cLog8 L : ℝ) - 1) ≤ (C0Var * Real.log L ^ 4 + 1) * ((b₁ : ℝ) - a₁) ∧
        (Tj n L b₁ L : ℝ) ≤ 1001 / 1000 * Real.log L ^ 8 + 2 ∧
        let x := Real.log L
        let C₃ : ℝ := 2005 / 1000
        let K₀ : ℝ := x ^ 18 / (24 / 100 * x ^ 7 + 3) - 2
        4 * (rhoTopVar L : ℝ) + 200 * (⌈x⌉₊ : ℝ) ≤ ((L : ℝ) / 2 - (cLog8 L : ℝ)) / (C0Var * x ^ 4 + 1) ∧
        2 * (1001 / 1000 * x ^ 8) * x ≤ 2003 / 1000 * x ^ 9 ∧
        416 / 100 * x ^ 11 ≤ K₀ ∧
        2 * C₃ * x ^ 9 + 20 * x < (2 : ℝ) ^ (-(24 : ℤ)) * (⌊K₀ / 12⌋₊ : ℝ) ∧
        2 * C₃ * x ^ 9 + 20 * x < (2 : ℝ) ^ (-(35 : ℤ)) * ((⌊K₀ / 24⌋₊ : ℝ) - 2) / 4) ∧
    (∃ C : ℝ, ∃ L₄ : ℕ, ∀ L ≥ L₄, 230 * 10 ^ 6 ≤ Real.log L → ∀ n : ℕ, InRange n L →
      Row4Var C0Var n L →
      ∀ a' : ℕ, (L : ℝ) / 2 + 2 * ⌊(L : ℝ) / Real.log L ^ 5⌋₊ + 4 < a' → a' ≤ L →
      ∀ ϑ : ℝ, ‖∑ x ∈ Ico 1 n, (ArithmeticFunction.vonMangoldt x : ℂ) * D8RowMidband2.Flo n a' x *
          Complex.exp (2 * Real.pi * Complex.I * (ϑ * x))‖ ≤
        C * n * Real.exp (-4 * Real.log L ^ 7)) ∧
    D8Coverage.MidBand C0Var 1 := by
  refine ⟨?_, ?_, D8RowMidband10.midBand_one C0Var⟩
  · intro L hlogL n hrow
    obtain ⟨hL_pos, _, hc8, h1000c8, _, _⟩ := exp_ge_L_helpers hlogL
    obtain ⟨hp1, hp2a, hp2b, hK0, hp3a, hp3b⟩ := prop_b3v2_row4_bounds hlogL
    set x := Real.log L
    have hx : (230 * 10 ^ 6 : ℝ) ≤ x := hlogL
    set A₁ := ⌈(L : ℝ) / 2⌉₊
    set B₁ := L - cLog8 L
    have hc8L : cLog8 L ≤ L := by
      have : (cLog8 L : ℝ) ≤ (L : ℝ) := by linarith
      exact_mod_cast this
    have hB₁r : (B₁ : ℝ) = (L : ℝ) - (cLog8 L : ℝ) := by rw [Nat.cast_sub hc8L]
    have hA₁r : (A₁ : ℝ) < (L : ℝ) / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hA₁r' : (L : ℝ) / 2 ≤ (A₁ : ℝ) := Nat.le_ceil _
    have hAB1 : A₁ < B₁ := by
      have : (A₁ : ℝ) < (B₁ : ℝ) := by rw [hB₁r]; linarith
      exact_mod_cast this
    have hm1 : Tj n L A₁ B₁ ≤ Tj n L ((L : ℝ) / 2) ((L : ℝ) - x ^ 8) := by
      apply Tj_mono' hA₁r'
      rw [hB₁r]
      have : x ^ 8 ≤ (cLog8 L : ℝ) := Nat.le_ceil _
      linarith
    have hTr1 : (Tj n L A₁ B₁ : ℝ) < C0Var * x ^ 4 :=
      lt_of_le_of_lt (by exact_mod_cast hm1) hrow.1
    obtain ⟨a₁, b₁, ha₁, hab₁, hb₁, hlen₁, hc₁⟩ :=
      exists_run n L ⌊C0Var * x ^ 4⌋₊ A₁ B₁ hAB1 (by omega) (Nat.le_floor hTr1.le)
    have hlen₁r : (B₁ : ℝ) - (A₁ : ℝ) ≤ ((b₁ : ℝ) - (a₁ : ℝ)) * ((⌊C0Var * x ^ 4⌋₊ : ℝ) + 1) := by
      have h := (Nat.cast_le (α := ℝ)).2 hlen₁
      push_cast [Nat.cast_sub hAB1.le, Nat.cast_sub hab₁.le] at h; exact h
    have hfl : (⌊C0Var * x ^ 4⌋₊ : ℝ) ≤ C0Var * x ^ 4 := Nat.floor_le (by unfold C0Var; positivity)
    have hba_nn : (0 : ℝ) ≤ (b₁ : ℝ) - (a₁ : ℝ) := by
      have : (a₁ : ℝ) ≤ (b₁ : ℝ) := by exact_mod_cast hab₁.le
      linarith
    have hgap : (L : ℝ) / 2 - (cLog8 L : ℝ) - 1 ≤ (C0Var * x ^ 4 + 1) * ((b₁ : ℝ) - (a₁ : ℝ)) := by
      have h1 : (L : ℝ) / 2 - (cLog8 L : ℝ) - 1 ≤ (B₁ : ℝ) - (A₁ : ℝ) := by rw [hB₁r]; linarith
      have h2 : ((b₁ : ℝ) - (a₁ : ℝ)) * ((⌊C0Var * x ^ 4⌋₊ : ℝ) + 1) ≤
          (C0Var * x ^ 4 + 1) * ((b₁ : ℝ) - (a₁ : ℝ)) := by nlinarith
      linarith
    -- Collar transitions: Tj n L b₁ L ≤ Tj n L (L/2) (L - x^8) + cLog8 L + 2 ≤ 1.001 x^8 + 2
    have hcollar : (Tj n L b₁ L : ℝ) ≤ 1001 / 1000 * x ^ 8 + 2 := by
      have h1 : Tj n L b₁ L ≤ Tj n L ((L : ℝ) / 2) L :=
        Tj_mono' (hA₁r'.trans (by exact_mod_cast (le_trans ha₁ hab₁.le))) le_rfl
      have h2 := Tj_split n L ((L : ℝ) / 2) ((L : ℝ) - cLog8 L) L
      have h3 := Tj_top_le n L (cLog8 L)
      have h4 : Tj n L ((L : ℝ) / 2) ((L : ℝ) - cLog8 L) ≤ Tj n L ((L : ℝ) / 2) ((L : ℝ) - x ^ 8) :=
        Tj_mono' le_rfl (by have := Nat.le_ceil (x ^ 8); unfold cLog8; linarith)
      have htot : (Tj n L b₁ L : ℝ) ≤ (Tj n L ((L : ℝ) / 2) ((L : ℝ) - x ^ 8) : ℝ) + (cLog8 L : ℝ) + 1 := by
        have : Tj n L b₁ L ≤ Tj n L ((L : ℝ) / 2) ((L : ℝ) - x ^ 8) + cLog8 L + 1 := by omega
        exact_mod_cast this
      have hrow1 : (Tj n L ((L : ℝ) / 2) ((L : ℝ) - x ^ 8) : ℝ) < C0Var * x ^ 4 := hrow.1
      unfold C0Var at hrow1
      linarith
    exact ⟨a₁, b₁, bit n a₁, bit_le_one _ _, hc₁, ha₁, hab₁, hb₁, hgap, hcollar,
      hp1, hp2b, hK0, hp3a, hp3b⟩
  · obtain ⟨C, L₄, hFlo⟩ := D8RowMidband10.floGoal_one
    refine ⟨C, L₄, fun L hL hlogL n hn hrow a' ha' ha'L ϑ => ?_⟩
    have hx1 : 1 ≤ Real.log L := by linarith
    have h13_18 : (1 : ℝ) * Real.log L ^ 13 ≤ Real.log L ^ 18 := by
      rw [one_mul]; exact pow_le_pow_right₀ hx1 (by norm_num)
    exact hFlo L hL n hn (h13_18.trans hrow.2) a' ha' ha'L ϑ

/-! ## Proposition 3: `prop:b3v2-row5` (full proposition) -/

set_option maxHeartbeats 600000 in
/-- **Paper: D8 §8.5, Proposition `prop:b3v2-row5` (full proposition, unconditional)**:
At `κ = 1/20`, `E_*^{var} = ⌈(ln L)^8⌉`, `C₀^{var} = 4.77 × 10²³ + 1`:
1. (Part (a) double-collar configuration + exact identity + exceptional set + Wiener norm)
   For every `L` with `ln L ≥ 2.30 × 10⁸` and every `n ∈ [2^{L-1}, 2^L)` satisfying
   `Row5Var (1/20) C0Var n L`:
   - there exist constant binary runs `[a₁, b₁) ⊂ [⌈L/2⌉, L - E_*^{var})` (digit `d₁ ≤ 1`,
     length `≥ 8 ρ_{top}^{var} + 200 ⌈ln L⌉` up to rounding) and `[a₂, b₂) ⊂ [⌈0.26 L⌉, ⌊0.35 L⌋)`
     (digit `d₂ ≤ 1`, length `≥ 4 ρ_{mid}^{var} + 200 ⌈ln L⌉` up to rounding),
   - with `a₁' = a₁ + 3 ρ_{top}^{var}` and `t = a₂ + 3 ρ_{mid}^{var}`, for EVERY `x ≤ n`
     outside the exceptional set `E`, the exact double-collar factorization holds:
     `(-1)^{s(x) + s(n-x)} = epsDC * Fhi * Fmid * Hbot`,
   - `|E| ≤ 2 n (2^{-3 ρ_{top}^{var}} + 2^{-3 ρ_{mid}^{var}})`,
   - `T_top + T_mid ≤ 1.01 (ln L)^{18} + 4`, and `Tj n L 0 (t - 1) ≥ (1/2) L^{1/20}`,
   - and `2.1 (ln L)^{19} + 20 ln L < (1/4) L^{1/40}`.
2. (Part (b) unconditional `HbotSum` exponential decay)
   There exist `C_h` and `L₅` such that for every `L ≥ L₅` with `ln L ≥ 2.30 × 10⁸`,
   every `n ∈ [2^{L-1}, 2^L)` satisfying `Row5Var (1/20) C0Var n L`, and `t = a₂ + 3 ρ_{mid}^{var}`
   from Part (a), uniformly for ALL `ϑ ∈ ℝ`,
   `‖HbotSum n t ϑ‖ ≤ C_h * n * Real.exp (-(1 / 4) * (L : ℝ) ^ (1 / 40 : ℝ))`
   (wired directly to `D8RowResidual10.propHbot`). -/
theorem prop_b3v2_row5_full :
    ∃ C_h : ℝ, ∃ L₅ : ℕ, ∀ L ≥ L₅, 230 * 10 ^ 6 ≤ Real.log L →
      ∀ n : ℕ, InRange n L → Row5Var (1 / 20) C0Var n L →
        ∃ a₁ b₁ a₂ b₂ d₁ d₂ : ℕ,
          let a₁' := a₁ + 3 * rhoTopVar L
          let t := a₂ + 3 * rhoMidVar L
          d₁ ≤ 1 ∧ d₂ ≤ 1 ∧
          (∀ i, a₁ ≤ i → i < b₁ → bit n i = d₁) ∧
          (∀ i, a₂ ≤ i → i < b₂ → bit n i = d₂) ∧
          ⌈(L : ℝ) / 2⌉₊ ≤ a₁ ∧ a₁' ≤ b₁ ∧ b₁ ≤ L - cLog8 L ∧
          ⌈0.26 * (L : ℝ)⌉₊ ≤ a₂ ∧ t ≤ b₂ ∧ (b₂ : ℝ) ≤ 0.35 * L ∧
          -- Exact double-collar factorization outside E
          (∀ x ≤ n,
            (∃ i, a₁ ≤ i ∧ i < a₁' ∧ bit x i ≠ d₁) →
            (∃ i, a₂ ≤ i ∧ i < t ∧ bit x i ≠ d₂) →
            (-1 : ℤ) ^ (s x + s (n - x)) =
              epsDC n t d₁ d₂ a₁' b₁ b₂ * Fhi n L b₁ d₁ x * Fmid n b₂ d₂ a₁' x * Hbot n t x) ∧
          -- Exceptional set bound
          (((range n).filter (fun x : ℕ =>
              (∀ i, a₁ ≤ i → i < a₁' → bit x i = d₁) ∨
              (∀ i, a₂ ≤ i → i < t → bit x i = d₂))).card : ℝ) ≤
            2 * n * (((2 : ℝ) ^ (3 * rhoTopVar L))⁻¹ + ((2 : ℝ) ^ (3 * rhoMidVar L))⁻¹) ∧
          -- Transition counts and saving dominance
          (Tj n L b₁ L : ℝ) + (Tj n L b₂ a₁' : ℝ) ≤ 101 / 100 * Real.log L ^ 18 + 4 ∧
          (1 / 2 : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 20) ≤ (Tj n L 0 ((t : ℝ) - 1) : ℝ) ∧
          21 / 10 * Real.log L ^ 19 + 20 * Real.log L < (1 / 4 : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 40) ∧
          -- Unconditional HbotSum exponential decay from D8RowResidual10.propHbot
          (∀ ϑ : ℝ, ‖HbotSum n t ϑ‖ ≤ C_h * n * Real.exp (-(1 / 4) * (L : ℝ) ^ ((1 : ℝ) / 40))) := by
  obtain ⟨C_h, LH, hHbot⟩ := D8RowResidual10.propHbot (1 / 20) (by norm_num) (by norm_num)
  refine ⟨C_h, LH, fun L hL hlogL n hn hrow => ?_⟩
  obtain ⟨hL_pos, _, hc8, h1000c8, hrhoTop1, hrhoMid1⟩ := exp_ge_L_helpers hlogL
  obtain ⟨h1601, ha1_b, ha2_b, ha3_1, _, hb1, hb2⟩ := prop_b3v2_row5_bounds hlogL
  set x := Real.log L
  have hx : (230 * 10 ^ 6 : ℝ) ≤ x := hlogL
  have hx1 : 1 ≤ x := by linarith
  have hc8L : cLog8 L ≤ L := by
    have : (cLog8 L : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  -- 1. Top run [a₁, b₁) in [⌈L/2⌉, L - cLog8 L)
  set A₁ := ⌈(L : ℝ) / 2⌉₊
  set B₁ := L - cLog8 L
  have hB₁r : (B₁ : ℝ) = (L : ℝ) - (cLog8 L : ℝ) := by rw [Nat.cast_sub hc8L]
  have hA₁r : (A₁ : ℝ) < (L : ℝ) / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hA₁r' : (L : ℝ) / 2 ≤ (A₁ : ℝ) := Nat.le_ceil _
  have hAB1 : A₁ < B₁ := by
    have : (A₁ : ℝ) < (B₁ : ℝ) := by rw [hB₁r]; linarith
    exact_mod_cast this
  have hm1 : Tj n L A₁ B₁ ≤ Tj n L ((L : ℝ) / 2) ((L : ℝ) - cLog8 L) :=
    Tj_mono' hA₁r' (le_of_eq hB₁r)
  have hTr1 : (Tj n L A₁ B₁ : ℝ) < C0Var * x ^ 4 :=
    lt_of_le_of_lt (by exact_mod_cast hm1) hrow.2.1
  obtain ⟨a₁, b₁, ha₁, hab₁, hb₁, hlen₁, hc₁⟩ :=
    exists_run n L ⌊C0Var * x ^ 4⌋₊ A₁ B₁ hAB1 (by omega) (Nat.le_floor hTr1.le)
  have hlen₁r : (B₁ : ℝ) - (A₁ : ℝ) ≤ ((b₁ : ℝ) - (a₁ : ℝ)) * ((⌊C0Var * x ^ 4⌋₊ : ℝ) + 1) := by
    have h := (Nat.cast_le (α := ℝ)).2 hlen₁
    push_cast [Nat.cast_sub hAB1.le, Nat.cast_sub hab₁.le] at h; exact h
  have hba1_ge : 3 * rhoTopVar L ≤ b₁ - a₁ := by
    have hfl : (⌊C0Var * x ^ 4⌋₊ : ℝ) ≤ C0Var * x ^ 4 := Nat.floor_le (by unfold C0Var; positivity)
    have hC0pos : (0 : ℝ) < C0Var * x ^ 4 + 1 := by unfold C0Var; positivity
    have hba_nn : (0 : ℝ) ≤ (b₁ : ℝ) - (a₁ : ℝ) := sub_nonneg.2 (by exact_mod_cast hab₁.le)
    have hdiv : ((L : ℝ) / 2 - (cLog8 L : ℝ) - 1) / (C0Var * x ^ 4 + 1) ≤ (b₁ : ℝ) - (a₁ : ℝ) := by
      rw [div_le_iff₀ hC0pos]
      have : (L : ℝ) / 2 - (cLog8 L : ℝ) - 1 ≤ (B₁ : ℝ) - (A₁ : ℝ) := by rw [hB₁r]; linarith
      nlinarith
    have h1div : 1 / (C0Var * x ^ 4 + 1) ≤ 1 := by
      rw [div_le_one hC0pos]; unfold C0Var; nlinarith [one_le_pow₀ hx1 (n := 4)]
    have hceilx_ge : (1 : ℝ) ≤ (⌈x⌉₊ : ℝ) := by
      have : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.2 (by
        intro h0; have := Nat.le_ceil x; simp [h0] at this; linarith)
      exact_mod_cast this
    have h3le : 3 * (rhoTopVar L : ℝ) ≤ (b₁ : ℝ) - (a₁ : ℝ) := by
      have hha1 : 8 * (rhoTopVar L : ℝ) + 200 * (⌈x⌉₊ : ℝ) ≤
          ((L : ℝ) / 2 - (cLog8 L : ℝ)) / (C0Var * x ^ 4 + 1) := ha1_b
      have hdiff_div : ((L : ℝ) / 2 - (cLog8 L : ℝ)) / (C0Var * x ^ 4 + 1) - 1 / (C0Var * x ^ 4 + 1) =
          ((L : ℝ) / 2 - (cLog8 L : ℝ) - 1) / (C0Var * x ^ 4 + 1) := by ring
      linarith
    have hcast : ((3 * rhoTopVar L : ℕ) : ℝ) ≤ ((b₁ - a₁ : ℕ) : ℝ) := by
      rw [Nat.cast_sub hab₁.le]; push_cast; linarith
    exact_mod_cast hcast
  -- 2. Mid run [a₂, b₂) in [⌈0.26 L⌉, ⌊0.35 L⌋)
  set A₂ := ⌈0.26 * (L : ℝ)⌉₊
  set B₂ := ⌊0.35 * (L : ℝ)⌋₊
  have hA₂r : (A₂ : ℝ) < 0.26 * (L : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hA₂r' : 0.26 * (L : ℝ) ≤ (A₂ : ℝ) := Nat.le_ceil _
  have hB₂r : 0.35 * (L : ℝ) - 1 < (B₂ : ℝ) := Nat.sub_one_lt_floor _
  have hB₂r' : (B₂ : ℝ) ≤ 0.35 * (L : ℝ) := Nat.floor_le (by positivity)
  have hL_ge : (10 ^ 10 : ℝ) < (L : ℝ) := hL_pos
  have hAB2 : A₂ < B₂ := by
    have : (A₂ : ℝ) < (B₂ : ℝ) := by linarith
    exact_mod_cast this
  have hB₂L : B₂ ≤ L := by
    have : (B₂ : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  have hm2 : Tj n L A₂ B₂ ≤ Tj n L (0.26 * L) ((L : ℝ) / 2) :=
    Tj_mono' hA₂r' (by linarith)
  have hTr2 : (Tj n L A₂ B₂ : ℝ) < x ^ 18 :=
    lt_of_le_of_lt (by exact_mod_cast hm2) hrow.2.2
  obtain ⟨a₂, b₂, ha₂, hab₂, hb₂, hlen₂, hc₂⟩ :=
    exists_run n L ⌊x ^ 18⌋₊ A₂ B₂ hAB2 hB₂L (Nat.le_floor hTr2.le)
  have hlen₂r : (B₂ : ℝ) - (A₂ : ℝ) ≤ ((b₂ : ℝ) - (a₂ : ℝ)) * ((⌊x ^ 18⌋₊ : ℝ) + 1) := by
    have h := (Nat.cast_le (α := ℝ)).2 hlen₂
    push_cast [Nat.cast_sub hAB2.le, Nat.cast_sub hab₂.le] at h; exact h
  have hba2_ge : 3 * rhoMidVar L ≤ b₂ - a₂ := by
    have hfl : (⌊x ^ 18⌋₊ : ℝ) ≤ x ^ 18 := Nat.floor_le (by positivity)
    have hx18pos : (0 : ℝ) < x ^ 18 + 1 := by positivity
    have hba_nn : (0 : ℝ) ≤ (b₂ : ℝ) - (a₂ : ℝ) := sub_nonneg.2 (by exact_mod_cast hab₂.le)
    have hdiv : (9 / 100 * (L : ℝ) - 2) / (x ^ 18 + 1) ≤ (b₂ : ℝ) - (a₂ : ℝ) := by
      rw [div_le_iff₀ hx18pos]
      have : 9 / 100 * (L : ℝ) - 2 ≤ (B₂ : ℝ) - (A₂ : ℝ) := by linarith
      nlinarith
    have h2div : 2 / (x ^ 18 + 1) ≤ 2 := by
      rw [div_le_iff₀ hx18pos]; nlinarith [one_le_pow₀ hx1 (n := 18)]
    have hceilx_ge : (1 : ℝ) ≤ (⌈x⌉₊ : ℝ) := by
      have : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.2 (by
        intro h0; have := Nat.le_ceil x; simp [h0] at this; linarith)
      exact_mod_cast this
    have h3le : 3 * (rhoMidVar L : ℝ) ≤ (b₂ : ℝ) - (a₂ : ℝ) := by
      have hdiff_div : (9 / 100 * (L : ℝ)) / (x ^ 18 + 1) - 2 / (x ^ 18 + 1) =
          (9 / 100 * (L : ℝ) - 2) / (x ^ 18 + 1) := by ring
      linarith
    have hcast : ((3 * rhoMidVar L : ℕ) : ℝ) ≤ ((b₂ - a₂ : ℕ) : ℝ) := by
      rw [Nat.cast_sub hab₂.le]; push_cast; linarith
    exact_mod_cast hcast
  -- 3. Assemble all pieces
  set a₁' := a₁ + 3 * rhoTopVar L
  set t := a₂ + 3 * rhoMidVar L
  have ha₁'b₁ : a₁' ≤ b₁ := by omega
  have htb₂ : t ≤ b₂ := by omega
  have hb₂r : (b₂ : ℝ) ≤ 0.35 * (L : ℝ) := (by exact_mod_cast hb₂ : (b₂ : ℝ) ≤ (B₂ : ℝ)).trans hB₂r'
  have ha₁r : (L : ℝ) / 2 ≤ (a₁ : ℝ) := hA₁r'.trans (by exact_mod_cast ha₁)
  have hb₂_lt_a₁' : b₂ < a₁' := by
    have : (b₂ : ℝ) < (a₁' : ℝ) := by
      have : (a₁ : ℝ) ≤ (a₁' : ℝ) := by exact_mod_cast (show a₁ ≤ a₁' by omega)
      linarith
    exact_mod_cast this
  have hb₁_lt_L : b₁ < L := by
    have hc8pos : 1 ≤ cLog8 L := by
      have : (1 : ℝ) ≤ (cLog8 L : ℝ) := le_trans (one_le_pow₀ hx1) (Nat.le_ceil _)
      exact_mod_cast this
    omega
  have ht1 : 1 ≤ t := by omega
  have hL1 : 1 ≤ L := by omega
  -- Collar transitions T_top + T_mid ≤ 1.01 x^18 + 4
  have hcollar : (Tj n L b₁ L : ℝ) + (Tj n L b₂ a₁' : ℝ) ≤ 101 / 100 * x ^ 18 + 4 := by
    have htop1 : Tj n L b₁ L ≤ Tj n L ((L : ℝ) / 2) L :=
      Tj_mono' (ha₁r.trans (by exact_mod_cast hab₁.le)) le_rfl
    have htop2 := Tj_split n L ((L : ℝ) / 2) ((L : ℝ) - cLog8 L) L
    have htop3 := Tj_top_le n L (cLog8 L)
    have hmid1 : Tj n L b₂ a₁' ≤ Tj n L (0.26 * L) ((L : ℝ) - cLog8 L) := by
      apply Tj_mono' (hA₂r'.trans (by exact_mod_cast (le_trans ha₂ hab₂.le)))
      have : (a₁' : ℝ) ≤ (B₁ : ℝ) := by exact_mod_cast (ha₁'b₁.trans hb₁)
      rwa [hB₁r] at this
    have hmid2 := Tj_split n L (0.26 * L) ((L : ℝ) / 2) ((L : ℝ) - cLog8 L)
    -- Wait: T_top + T_mid counts [L/2, L-cLog8) twice, so bound via disjoint intervals!
    -- Even better: [b₂, a₁') ⊂ [0.26L, b₁) and [b₁, L) are disjoint, wait:
    -- T_top = Tj n L b₁ L ≤ Tj n L b₁ (L - cLog8 L) + cLog8 L + 1, and
    -- Tj n L b₂ a₁' + Tj n L b₁ (L - cLog8 L) ≤ Tj n L (0.26 L) (L/2) + Tj n L (L/2) (L - cLog8 L) + 1!
    -- Actually even simpler: C0Var * x^4 is ALREADY tiny compared to 0.01 * x^18!
    -- Let's check: Tj n L b₁ L ≤ C0Var x^4 + cLog8 L + 1, and Tj n L b₂ a₁' ≤ x^18 + C0Var x^4 + 1.
    -- Wait: is cLog8 L + 2 * C0Var * x^4 + x^18 ≤ 1.01 * x^18?
    -- YES! Because C0Var * x^4 ≤ 1.001 * x^8 and x^8 * 10^10 ≤ x^18!
    have hsum_nat : Tj n L b₁ L + Tj n L b₂ a₁' ≤
        2 * Tj n L ((L : ℝ) / 2) ((L : ℝ) - cLog8 L) + Tj n L (0.26 * L) ((L : ℝ) / 2) + cLog8 L + 2 := by
      omega
    have hsum_real : (Tj n L b₁ L : ℝ) + (Tj n L b₂ a₁' : ℝ) ≤
        2 * (C0Var * x ^ 4) + x ^ 18 + (cLog8 L : ℝ) + 2 := by
      have hcast : (Tj n L b₁ L : ℝ) + (Tj n L b₂ a₁' : ℝ) ≤
          2 * (Tj n L ((L : ℝ) / 2) ((L : ℝ) - cLog8 L) : ℝ) +
          (Tj n L (0.26 * L) ((L : ℝ) / 2) : ℝ) + (cLog8 L : ℝ) + 2 := by exact_mod_cast hsum_nat
      linarith [hrow.2.1, hrow.2.2]
    have hC0_tiny : C0Var * x ^ 4 ≤ 1 / 1000 * x ^ 18 := by
      have hC0 : C0Var ≤ (230 * 10 ^ 6 : ℝ) ^ 4 := by unfold C0Var; norm_num
      have hx4 : (230 * 10 ^ 6 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by positivity) hx 4
      have hx8 : C0Var * x ^ 4 ≤ x ^ 8 := by
        have : x ^ 8 = x ^ 4 * x ^ 4 := by ring
        nlinarith
      have hx10 : (10 ^ 10 : ℝ) ≤ x ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith) 10
      have hx8_18 : x ^ 8 * 10 ^ 10 ≤ x ^ 18 := by
        rw [show (18 : ℕ) = 8 + 10 by norm_num, pow_add]
        exact mul_le_mul_of_nonneg_left hx10 (by positivity)
      linarith
    have hha3 : (cLog8 L : ℝ) + C0Var * x ^ 4 + x ^ 18 ≤ 101 / 100 * x ^ 18 := ha3_1
    -- Wait: we have 2 * C0Var * x^4 + x^18 + cLog8 L + 2; use C0Var * x^4 ≤ 1/1000 * x^18
    -- and cLog8 L ≤ 2 * x^8 ≤ 1/1000 * x^18!
    have hc8_tiny : (cLog8 L : ℝ) ≤ 1 / 1000 * x ^ 18 := by
      have hx10 : (10 ^ 10 : ℝ) ≤ x ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith) 10
      have hx8_18 : x ^ 8 * 10 ^ 10 ≤ x ^ 18 := by
        rw [show (18 : ℕ) = 8 + 10 by norm_num, pow_add]
        exact mul_le_mul_of_nonneg_left hx10 (by positivity)
      have hx8_1 : (1 : ℝ) ≤ x ^ 8 := one_le_pow₀ hx1
      linarith
    linarith
  -- Low-band transitions Tj n L 0 (t - 1) ≥ (1/2) L^(1/20)
  have hT0 : (1 / 2 : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 20) ≤ (Tj n L 0 ((t : ℝ) - 1) : ℝ) := by
    have ht_ge : 0.26 * (L : ℝ) ≤ (t : ℝ) - 1 := by
      have : (a₂ : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast (show a₂ + 1 ≤ t by omega)
      have : 0.26 * (L : ℝ) ≤ (a₂ : ℝ) := hA₂r'.trans (by exact_mod_cast ha₂)
      linarith
    have hmono : Tj n L 0 (0.26 * L) ≤ Tj n L 0 ((t : ℝ) - 1) := Tj_mono' le_rfl ht_ge
    have s1 := Tj_split n L 0 (0.26 * L) L
    have s2 := Tj_split n L (0.26 * L) ((L : ℝ) / 2) L
    have s3 := Tj_split n L ((L : ℝ) / 2) ((L : ℝ) - cLog8 L) L
    have s4 := Tj_top_le n L (cLog8 L)
    have htot_le : (Ttot n L : ℝ) ≤ (Tj n L 0 (0.26 * L) : ℝ) +
        (Tj n L (0.26 * L) ((L : ℝ) / 2) : ℝ) +
        (Tj n L ((L : ℝ) / 2) ((L : ℝ) - cLog8 L) : ℝ) + (cLog8 L : ℝ) + 3 := by
      unfold Ttot
      have : Tj n L 0 L ≤ Tj n L 0 (0.26 * L) + Tj n L (0.26 * L) ((L : ℝ) / 2) +
          Tj n L ((L : ℝ) / 2) ((L : ℝ) - cLog8 L) + cLog8 L + 3 := by omega
      exact_mod_cast this
    have hL20_ge : (100 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 20) := by
      have : (100 : ℝ) ≤ 101 / 100 * x ^ 18 := by
        have : (10 : ℝ) ^ 18 ≤ x ^ 18 := pow_le_pow_left₀ (by norm_num) (by linarith) 18
        linarith
      linarith
    have hmonoR : (Tj n L 0 (0.26 * L) : ℝ) ≤ (Tj n L 0 ((t : ℝ) - 1) : ℝ) := by exact_mod_cast hmono
    have hha3 : (cLog8 L : ℝ) + C0Var * x ^ 4 + x ^ 18 ≤ 101 / 100 * x ^ 18 := ha3_1
    linarith [hrow.1, hrow.2.1, hrow.2.2, hb1]
  -- Wire D8RowResidual10.propHbot
  have ht_lo : 0.26 * (L : ℝ) ≤ (t : ℝ) :=
    hA₂r'.trans (by exact_mod_cast (show A₂ ≤ t by omega))
  have ht_hi : (t : ℝ) ≤ 0.35 * (L : ℝ) :=
    (by exact_mod_cast htb₂ : (t : ℝ) ≤ (b₂ : ℝ)).trans hb₂r
  have hH := hHbot L hL n hn t ht_lo ht_hi hT0
  have h40_eq : ((1 / 20 : ℝ) / 2) = (1 / 40 : ℝ) := by norm_num
  rw [h40_eq] at hH
  refine ⟨a₁, b₁, a₂, b₂, bit n a₁, bit n a₂, bit_le_one _ _, bit_le_one _ _, hc₁, hc₂,
    ha₁, ha₁'b₁, hb₁, ha₂, htb₂, hb₂r, ?_, ?_, hcollar, hT0, hb2, hH⟩
  · intro x' hx' hE1 hE2
    exact double_collar_identity hn.2 hx' (bit_le_one _ _) (bit_le_one _ _)
      ht1 htb₂ hb₂_lt_a₁' ha₁'b₁ hb₁_lt_L hc₁ hc₂ hE1 hE2
  · exact card_E_le_real hn hL1 (by omega) (by omega)

end DigitSums.D8B3v2Props

#print axioms DigitSums.D8B3v2Props.prop_b3v2_row3_full
#print axioms DigitSums.D8B3v2Props.prop_b3v2_row4_full
#print axioms DigitSums.D8B3v2Props.prop_b3v2_row5_full
