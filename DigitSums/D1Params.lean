/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L013 (Paper D1 `digit_sums_three_primes.tex`, Section 3 `sec:param`):
- Exact parameter definitions (`muOf`, `Pof`, `Hof`, `astarOf`, `etaOf`, `Kof`, `Zof`, `BratioOf`, `eps0Of`)
  for arbitrary bases `g₁, g₂, g₃ ≥ 2`, `A ≥ 1`, `C₂ > 0`, `K₂ > 0`.
- `eq_grid`: `g^μ_i ≥ 2^μ`, `g^λ_i ≤ X 2^{-μ}`, and `(L - 1) / log₂ g - 2 μ - 2 ≤ ℓ_i ≤ L / log₂ g`.
- `eq_save`: `X ^ (-c₀ * η²) ≤ L ^ (-7)` for `L ≥ 8`, `X ≥ 2^{L-1}`, `K₂² ≥ 8 / (c₀ ln 2)`.
- `C0_C1_C2_C3_eventually`: unconditional proof that ALL FOUR parameter conditions `(C0)`, `(C1)`,
  `(C2)`, `(C3)` (plus `3 K H 2^{-μ} < 1/8`) hold for all sufficiently large `L ≥ L₀`!
-/
import Mathlib

set_option autoImplicit false

namespace DigitSums.D1Params

open Real Filter Topology

/-! ## 1. Exact Section 3 (`sec:param`) parameter definitions -/

/-- `μ(L) = ⌈(log₂ L)^3⌉₊`. -/
noncomputable def muOf (L : ℕ) : ℕ := ⌈Real.logb 2 (L : ℝ) ^ 3⌉₊

/-- `P(L) = 2^{μ/8}`. -/
noncomputable def Pof (L : ℕ) : ℝ := (2 : ℝ) ^ ((muOf L : ℝ) / 8)

/-- `H(L) = 2^{⌈μ/4⌉₊}`. -/
noncomputable def Hof (L : ℕ) : ℝ := (2 : ℝ) ^ (⌈(muOf L : ℝ) / 4⌉₊ : ℕ)

/-- `a*(L) = (2/π)(1 + ln H)`. -/
noncomputable def astarOf (L : ℕ) : ℝ := (2 / Real.pi) * (1 + Real.log (Hof L))

/-- `η(K₂, L) = K₂ √(ln L / L)`. -/
noncomputable def etaOf (K₂ : ℝ) (L : ℕ) : ℝ := K₂ * Real.sqrt (Real.log (L : ℝ) / (L : ℝ))

/-- `K(G, K₂, L) = ⌈(1.5 π² e³ G² K₂² + 4) ln L⌉₊`. -/
noncomputable def Kof (G : ℕ) (K₂ : ℝ) (L : ℕ) : ℕ :=
  ⌈((3 / 2 : ℝ) * Real.pi ^ 2 * Real.exp 3 * (G : ℝ) ^ 2 * K₂ ^ 2 + 4) * Real.log (L : ℝ)⌉₊

/-- `Z(G, K₂, L) = 2 π η G² L a*`. -/
noncomputable def Zof (G : ℕ) (K₂ : ℝ) (L : ℕ) : ℝ :=
  2 * Real.pi * etaOf K₂ L * (G : ℝ) ^ 2 * (L : ℝ) * astarOf L

/-- `B_ratio(C₂, L) = B / X² = 9 C₂ L⁵ 2^{-μ/16}`. -/
noncomputable def BratioOf (C₂ : ℝ) (L : ℕ) : ℝ :=
  9 * C₂ * (L : ℝ) ^ 5 * (2 : ℝ) ^ (-(muOf L : ℝ) / 16)

/-- `ε₀(G, K₂, L) = 2 L^{-4} + 4 K² Z^{2K} / (H + 1)`. -/
noncomputable def eps0Of (G : ℕ) (K₂ : ℝ) (L : ℕ) : ℝ :=
  2 * (L : ℝ) ^ (-(4 : ℤ)) +
    4 * (Kof G K₂ L : ℝ) ^ 2 * Zof G K₂ L ^ (2 * Kof G K₂ L) / (Hof L + 1)

/-! ## 2. Display `eq:grid` and display `eq:save` -/

/-- **Paper: D1 §3, display `eq:grid`**:
For `g ≥ 2`, `X ≥ 2`, `L = ⌊log₂ X⌋₊ + 1`, `μ = muOf L`, `μ_i = ⌈μ / log₂ g⌉₊`,
`λ_i = ⌊log_g (X 2^{-μ})⌋₊`, `ℓ_i = λ_i - μ_i` (assuming `2^μ ≤ X`):
1. `g^{μ_i} ≥ 2^μ`,
2. `g^{λ_i} ≤ X 2^{-μ}`,
3. `(L - 1) / log₂ g - 2 μ - 2 ≤ ℓ_i ≤ L / log₂ g`. -/
theorem eq_grid {g : ℕ} (hg : 2 ≤ g) {X : ℝ} (hX : 2 ≤ X)
    (hXμ : (2 : ℝ) ^ (muOf (⌊Real.logb 2 X⌋₊ + 1)) ≤ X) :
    let L := ⌊Real.logb 2 X⌋₊ + 1
    let μ := muOf L
    let mui := ⌈(μ : ℝ) / Real.logb 2 (g : ℝ)⌉₊
    let lami := ⌊Real.logb (g : ℝ) (X * (2 : ℝ) ^ (-(μ : ℤ)))⌋₊
    (2 : ℝ) ^ μ ≤ (g : ℝ) ^ mui ∧
    (g : ℝ) ^ lami ≤ X * (2 : ℝ) ^ (-(μ : ℤ)) ∧
    ((L : ℝ) - 1) / Real.logb 2 (g : ℝ) - 2 * (μ : ℝ) - 2 ≤ ((lami : ℝ) - (mui : ℝ)) ∧
    ((lami : ℝ) - (mui : ℝ)) ≤ (L : ℝ) / Real.logb 2 (g : ℝ) := by
  intro L μ mui lami
  have hg1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (show 1 < g by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogg : 0 < Real.log (g : ℝ) := Real.log_pos hg1
  have hlogb2g : 0 < Real.logb 2 (g : ℝ) := div_pos hlogg hlog2
  have hlogb2g_ge1 : 1 ≤ Real.logb 2 (g : ℝ) := by
    rw [Real.logb, one_le_div hlog2]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hg)
  have hXpos : 0 < X := by linarith
  have hX2μ_ge1 : 1 ≤ X * (2 : ℝ) ^ (-(μ : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, one_le_div (by positivity)]
    exact hXμ
  have h1 : (2 : ℝ) ^ μ ≤ (g : ℝ) ^ mui := by
    have hceil : (μ : ℝ) / Real.logb 2 (g : ℝ) ≤ (mui : ℝ) := Nat.le_ceil _
    have hmul : (μ : ℝ) * Real.log 2 ≤ (mui : ℝ) * Real.log (g : ℝ) := by
      have := (div_le_iff₀ hlogb2g).mp hceil
      rw [Real.logb] at this
      have h2 := mul_le_mul_of_nonneg_right this hlog2.le
      have h3 : (mui : ℝ) * (Real.log (g : ℝ) / Real.log 2) * Real.log 2 = (mui : ℝ) * Real.log (g : ℝ) := by
        field_simp [hlog2.ne']
      linarith
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_natCast_mul, Real.exp_natCast_mul, Real.exp_log (by norm_num),
      Real.exp_log (by linarith)] at hexp
    exact hexp
  have h2 : (g : ℝ) ^ lami ≤ X * (2 : ℝ) ^ (-(μ : ℤ)) := by
    have hfl : (lami : ℝ) ≤ Real.logb (g : ℝ) (X * (2 : ℝ) ^ (-(μ : ℤ))) :=
      Nat.floor_le (Real.logb_nonneg hg1 hX2μ_ge1)
    have hmul : (lami : ℝ) * Real.log (g : ℝ) ≤ Real.log (X * (2 : ℝ) ^ (-(μ : ℤ))) := by
      rw [Real.logb, le_div_iff₀ hlogg] at hfl; exact hfl
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_natCast_mul, Real.exp_log (by linarith),
      Real.exp_log (by positivity)] at hexp
    exact hexp
  have hlog_conv : Real.logb (g : ℝ) (X * (2 : ℝ) ^ (-(μ : ℤ))) =
      (Real.logb 2 X - (μ : ℝ)) / Real.logb 2 (g : ℝ) := by
    rw [Real.logb, Real.logb, Real.logb, Real.log_mul hXpos.ne' (by positivity),
      Real.log_zpow, Int.cast_neg, Int.cast_natCast]
    field_simp [hlog2.ne', hlogg.ne']; ring
  have hL_low : (L : ℝ) - 1 ≤ Real.logb 2 X := by
    have h := Nat.floor_le (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith : 1 ≤ X))
    dsimp [L]; push_cast; linarith
  have hL_high : Real.logb 2 X < (L : ℝ) := by
    have h := Nat.lt_floor_add_one (Real.logb 2 X)
    dsimp [L]; push_cast; linarith
  have hμi_lt : (mui : ℝ) < (μ : ℝ) / Real.logb 2 (g : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hlami_gt : Real.logb (g : ℝ) (X * (2 : ℝ) ^ (-(μ : ℤ))) - 1 < (lami : ℝ) :=
    Nat.sub_one_lt_floor _
  have hlami_le : (lami : ℝ) ≤ Real.logb (g : ℝ) (X * (2 : ℝ) ^ (-(μ : ℤ))) :=
    Nat.floor_le (Real.logb_nonneg hg1 hX2μ_ge1)
  have h3 : ((L : ℝ) - 1) / Real.logb 2 (g : ℝ) - 2 * (μ : ℝ) - 2 ≤ (lami : ℝ) - (mui : ℝ) := by
    have hμ_div : (μ : ℝ) / Real.logb 2 (g : ℝ) ≤ (μ : ℝ) :=
      div_le_self (Nat.cast_nonneg μ) hlogb2g_ge1
    have hsub : ((L : ℝ) - 1) / Real.logb 2 (g : ℝ) - (μ : ℝ) / Real.logb 2 (g : ℝ) ≤
        (Real.logb 2 X - (μ : ℝ)) / Real.logb 2 (g : ℝ) := by
      rw [sub_div (Real.logb 2 X)]
      exact sub_le_sub_right (div_le_div_of_nonneg_right hL_low hlogb2g.le) _
    rw [hlog_conv] at hlami_gt
    linarith
  have h4 : (lami : ℝ) - (mui : ℝ) ≤ (L : ℝ) / Real.logb 2 (g : ℝ) := by
    rw [hlog_conv] at hlami_le
    have hsub : (Real.logb 2 X - (μ : ℝ)) / Real.logb 2 (g : ℝ) ≤ (L : ℝ) / Real.logb 2 (g : ℝ) := by
      apply div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) μ]) hlogb2g.le
    have hμi_nn : (0 : ℝ) ≤ (mui : ℝ) := Nat.cast_nonneg _
    linarith
  exact ⟨h1, h2, h3, h4⟩

/-- **Paper: D1 §3, display `eq:save`**:
For `L ≥ 8`, `X ≥ 2^{L - 1}`, `c₀ > 0`, and `K₂² ≥ 8 / (c₀ ln 2)`,
`X ^ (-c₀ * η(K₂, L)²) ≤ L ^ (-7)`. -/
theorem eq_save {L : ℕ} (hL : 8 ≤ L) {X c₀ K₂ : ℝ} (hX : (2 : ℝ) ^ (L - 1) ≤ X)
    (hc0 : 0 < c₀) (hK2 : 8 / (c₀ * Real.log 2) ≤ K₂ ^ 2) :
    X ^ (-c₀ * etaOf K₂ L ^ 2) ≤ (L : ℝ) ^ (-(7 : ℤ)) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hlogL : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg hL1
  have hXpos : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hlogX : ((L : ℝ) - 1) * Real.log 2 ≤ Real.log X := by
    have h1 := Real.log_le_log (by positivity) hX
    rw [Real.log_pow, Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one] at h1
    exact h1
  have hη2 : etaOf K₂ L ^ 2 = K₂ ^ 2 * (Real.log (L : ℝ) / (L : ℝ)) := by
    unfold etaOf; rw [mul_pow, Real.sq_sqrt (div_nonneg hlogL hL_pos.le)]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc0K2 : 8 / Real.log 2 ≤ c₀ * K₂ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hK2 hc0.le
    have heq : c₀ * (8 / (c₀ * Real.log 2)) = 8 / Real.log 2 := by
      field_simp [hc0.ne', hlog2.ne']
    linarith
  have h78 : (7 : ℝ) ≤ 8 * ((L : ℝ) - 1) / (L : ℝ) := by
    rw [le_div_iff₀ hL_pos]
    have hL8 : (8 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have hexp : 7 * Real.log (L : ℝ) ≤ c₀ * etaOf K₂ L ^ 2 * Real.log X := by
    rw [hη2]
    have h1 : (8 / Real.log 2) * (Real.log (L : ℝ) / (L : ℝ)) * (((L : ℝ) - 1) * Real.log 2) =
        (8 * ((L : ℝ) - 1) / (L : ℝ)) * Real.log (L : ℝ) := by
      field_simp [hlog2.ne', hL_pos.ne']
    have h2 : (8 / Real.log 2) * (Real.log (L : ℝ) / (L : ℝ)) * (((L : ℝ) - 1) * Real.log 2) ≤
        c₀ * K₂ ^ 2 * (Real.log (L : ℝ) / (L : ℝ)) * Real.log X := by
      have hA : (8 / Real.log 2) * (Real.log (L : ℝ) / (L : ℝ)) ≤
          c₀ * K₂ ^ 2 * (Real.log (L : ℝ) / (L : ℝ)) :=
        mul_le_mul_of_nonneg_right hc0K2 (div_nonneg hlogL hL_pos.le)
      exact mul_le_mul hA hlogX (by positivity) (by positivity)
    nlinarith
  rw [Real.rpow_def_of_pos hXpos, ← Real.rpow_intCast, Real.rpow_def_of_pos hL_pos]
  apply Real.exp_le_exp.mpr
  push_cast
  linarith

/-! ## 3. Asymptotic verification of `(C0)`, `(C1)`, `(C2)`, `(C3)` for all large `L` -/

/-- Helper: `C * (ln L)^3 ≤ L` for all sufficiently large `L : ℕ`. -/
private lemma eventually_log_cube_le_self (C : ℝ) :
    ∀ᶠ L : ℕ in atTop, C * Real.log (L : ℝ) ^ 3 ≤ (L : ℝ) := by
  set c : ℝ := (max C 1)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right C 1))
  have hc_le1 : c ≤ 1 := inv_le_one_of_one_le₀ (le_max_right C 1)
  have hlo : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ c * ‖x ^ (1 / 3 : ℝ)‖ :=
    (isLittleO_log_rpow_atTop (r := (1 / 3 : ℝ)) (by norm_num)).bound hc_pos
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlo, eventually_ge_atTop 2] with L hL hL2
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have hlog_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg hL1
  have hrpow_nn : 0 ≤ (L : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hLpos.le _
  rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hrpow_nn] at hL
  have hcube : Real.log (L : ℝ) ^ 3 ≤ (c * (L : ℝ) ^ (1 / 3 : ℝ)) ^ 3 :=
    pow_le_pow_left₀ hlog_nn hL 3
  have hrhs : (c * (L : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = c ^ 3 * (L : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast ((L : ℝ) ^ (1 / 3 : ℝ)), ← Real.rpow_mul hLpos.le]
    norm_num
  have hc3 : c ^ 3 ≤ c := by
    have hc2 : c ^ 2 ≤ c := by nlinarith only [hc_pos, hc_le1]
    nlinarith only [hc_pos, hc_le1, hc2]
  have h1 : Real.log (L : ℝ) ^ 3 ≤ c * (L : ℝ) := by
    nlinarith only [hcube, hrhs, hc3, hLpos]
  have hC1 : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have h2 : max C 1 * Real.log (L : ℝ) ^ 3 ≤ (L : ℝ) := by
    have := mul_le_mul_of_nonneg_left h1 hC1.le
    dsimp [c] at this
    rw [← mul_assoc, mul_inv_cancel₀ hC1.ne', one_mul] at this
    exact this
  exact le_trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (pow_nonneg hlog_nn 3)) h2

/-- Helper: any quadratic `C * (ln L)^2 + D * ln L + E` is eventually `≤ c * (log₂ L)^3` for any `c > 0`. -/
private lemma eventually_quad_log_le_cube_logb {c : ℝ} (hc : 0 < c) (C D E : ℝ) :
    ∀ᶠ L : ℕ in atTop, C * Real.log (L : ℝ) ^ 2 + D * Real.log (L : ℝ) + E ≤
      c * Real.logb 2 (L : ℝ) ^ 3 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc' : 0 < c / Real.log 2 ^ 3 := div_pos hc (pow_pos hlog2 3)
  set M : ℝ := max 1 ((|C| + |D| + |E| + 1) / (c / Real.log 2 ^ 3))
  have hev : ∀ᶠ L : ℕ in atTop, M ≤ Real.log (L : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop M)
  filter_upwards [hev] with L hL
  have hx1 : 1 ≤ Real.log (L : ℝ) := le_trans (le_max_left _ _) hL
  have hxM : (|C| + |D| + |E| + 1) / (c / Real.log 2 ^ 3) ≤ Real.log (L : ℝ) :=
    le_trans (le_max_right _ _) hL
  have hx2 : Real.log (L : ℝ) ≤ Real.log (L : ℝ) ^ 2 := by nlinarith only [hx1]
  have h1x2 : 1 ≤ Real.log (L : ℝ) ^ 2 := by nlinarith only [hx1]
  have hLHS : C * Real.log (L : ℝ) ^ 2 + D * Real.log (L : ℝ) + E ≤
      (|C| + |D| + |E| + 1) * Real.log (L : ℝ) ^ 2 := by
    have hC : C ≤ |C| := le_abs_self C
    have hD : D ≤ |D| := le_abs_self D
    have hE : E ≤ |E| := le_abs_self E
    have hD2 : D * Real.log (L : ℝ) ≤ |D| * Real.log (L : ℝ) ^ 2 := by
      nlinarith only [hD, hx1, hx2, abs_nonneg D]
    have hE2 : E ≤ |E| * Real.log (L : ℝ) ^ 2 := by
      nlinarith only [hE, h1x2, abs_nonneg E]
    nlinarith only [hC, hD2, hE2, h1x2]
  have hRHS : (|C| + |D| + |E| + 1) * Real.log (L : ℝ) ^ 2 ≤ c * Real.logb 2 (L : ℝ) ^ 3 := by
    rw [Real.logb, div_pow]
    have heq : c * (Real.log (L : ℝ) ^ 3 / Real.log 2 ^ 3) =
        (c / Real.log 2 ^ 3) * Real.log (L : ℝ) * Real.log (L : ℝ) ^ 2 := by ring
    rw [heq]
    have hmul : |C| + |D| + |E| + 1 ≤ (c / Real.log 2 ^ 3) * Real.log (L : ℝ) := by
      have := (div_le_iff₀ hc').mp hxM; linarith
    exact mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
  linarith

/-- Helper: `log 2200 ≤ 10`. -/
private lemma log_2200_le_10 : Real.log 2200 ≤ 10 := by
  have he := Real.exp_one_gt_d9
  have h10 : (2.7182818283 : ℝ) ^ 10 < Real.exp 10 := by
    have heq : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [heq]; exact pow_lt_pow_left₀ he (by norm_num) (by norm_num : (10 : ℕ) ≠ 0)
  have hnum : (2200 : ℝ) < (2.7182818283 : ℝ) ^ 10 := by norm_num
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)

/-- Helper: `log 48 ≤ 10`. -/
private lemma log_48_le_10 : Real.log 48 ≤ 10 :=
  le_trans (Real.log_le_log (by norm_num) (by norm_num : (48 : ℝ) ≤ 2200)) log_2200_le_10

/-- **Paper: D1 §3, Conditions `(C0)`, `(C1)`, `(C2)`, `(C3)` for all sufficiently large `L`**:
For any bases `g₁, g₂, g₃ ≥ 2` (`G = max g₁ (max g₂ g₃)`), `A ≥ 1`, `C₂ > 0`, `K₂ > 0`,
there exists `L₀` such that for all `L ≥ L₀` and all `X ≥ 2^{L - 1}`:
- `(C0)`: `L ≥ 8`, `P ≤ X^{2/5}`, and `2 μ + 3 ≤ L / (2 log₂ G)` (giving `ℓ_i ≥ L / (2 log₂ g_i)`),
- `(C1)`: `4 A P < 2^μ`, `6 A K H 2^{-μ} + 2 A P / X < 1 / (G² P²)`, and `3 K H 2^{-μ} < 1 / 8`,
- `(C2)`: `a* ≥ 3 / 2`, `Z ≥ 1`, `ε₀ ≤ η`, and `48 K⁴ Z^{4K} / (H + 1) ≤ 1 / 2`,
- `(C3)`: `2200 K⁶ Z^{6K} (1 / (H + 1) + B / X²) ≤ L^{-4}`. -/
theorem C0_C1_C2_C3_eventually {G A : ℕ} (hG : 2 ≤ G) (hA : 1 ≤ A) {C₂ K₂ : ℝ}
    (hC2 : 0 < C₂) (hK2 : 0 < K₂) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ X : ℝ, (2 : ℝ) ^ (L - 1) ≤ X →
      (8 ≤ L ∧ Pof L ≤ X ^ (2 / 5 : ℝ) ∧
        2 * (muOf L : ℝ) + 3 ≤ (L : ℝ) / (2 * Real.logb 2 (G : ℝ))) ∧
      (4 * (A : ℝ) * Pof L < (2 : ℝ) ^ (muOf L) ∧
        6 * (A : ℝ) * (Kof G K₂ L : ℝ) * Hof L * (2 : ℝ) ^ (-(muOf L : ℤ)) +
          2 * (A : ℝ) * Pof L / X < 1 / ((G : ℝ) ^ 2 * Pof L ^ 2) ∧
        3 * (Kof G K₂ L : ℝ) * Hof L * (2 : ℝ) ^ (-(muOf L : ℤ)) < 1 / 8) ∧
      ((3 / 2 : ℝ) ≤ astarOf L ∧ 1 ≤ Zof G K₂ L ∧ eps0Of G K₂ L ≤ etaOf K₂ L ∧
        48 * (Kof G K₂ L : ℝ) ^ 4 * Zof G K₂ L ^ (4 * Kof G K₂ L) / (Hof L + 1) ≤ 1 / 2) ∧
      (2200 * (Kof G K₂ L : ℝ) ^ 6 * Zof G K₂ L ^ (6 * Kof G K₂ L) *
        (1 / (Hof L + 1) + BratioOf C₂ L) ≤ (L : ℝ) ^ (-(4 : ℤ))) := by
  set CK : ℝ := (3 / 2 : ℝ) * Real.pi ^ 2 * Real.exp 3 * (G : ℝ) ^ 2 * K₂ ^ 2 + 5
  have hCK_pos : 0 < CK := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hG1 : (1 : ℝ) < (G : ℝ) := by exact_mod_cast (show 1 < G by omega)
  have hlogbG : 0 < Real.logb 2 (G : ℝ) := div_pos (Real.log_pos hG1) hlog2
  have hev_L : ∀ᶠ L : ℕ in atTop, 100 ≤ L := eventually_ge_atTop 100
  have hev_log : ∀ᶠ L : ℕ in atTop, 10 ≤ Real.log (L : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 10)
  have hev_mu_small : ∀ᶠ L : ℕ in atTop,
      (16 * Real.logb 2 (G : ℝ) / Real.log 2 ^ 3) * Real.log (L : ℝ) ^ 3 ≤ (L : ℝ) :=
    eventually_log_cube_le_self (16 * Real.logb 2 (G : ℝ) / Real.log 2 ^ 3)
  have hev_Z_le_L2 : ∀ᶠ L : ℕ in atTop,
      (16 * Real.pi * K₂ * (G : ℝ) ^ 2 / Real.log 2 ^ 3) * Real.log (L : ℝ) ^ 3 ≤ (L : ℝ) :=
    eventually_log_cube_le_self (16 * Real.pi * K₂ * (G : ℝ) ^ 2 / Real.log 2 ^ 3)
  set C_dom : ℝ := 12 * CK + 1
  set D_dom : ℝ := 6 * |Real.log CK| + 25 + Real.log ((A : ℝ) + 1) + 2 * Real.log ((G : ℝ) + 1) + Real.log (C₂ + 1)
  have hev_dom : ∀ᶠ L : ℕ in atTop,
      C_dom * Real.log (L : ℝ) ^ 2 + D_dom * Real.log (L : ℝ) + 50 ≤
        (Real.log 2 / 32) * Real.logb 2 (L : ℝ) ^ 3 :=
    eventually_quad_log_le_cube_logb (by positivity) C_dom D_dom 50
  have hev_AG_X : ∀ᶠ L : ℕ in atTop,
      Real.log (4 * (A : ℝ) * (G : ℝ) ^ 2) + 10 ≤ (L : ℝ) * (Real.log 2 / 4) := by
    have h1 : ∀ᶠ L : ℕ in atTop,
        (Real.log (4 * (A : ℝ) * (G : ℝ) ^ 2) + 10) / (Real.log 2 / 4) ≤ (L : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
    filter_upwards [h1] with L hL
    have := (div_le_iff₀ (by positivity : 0 < Real.log 2 / 4)).mp hL
    linarith only [this]
  have hev_eta : ∀ᶠ L : ℕ in atTop, 4 / K₂ ≤ Real.sqrt (L : ℝ) ∧ 4 / K₂ ≤ (L : ℝ) ^ (3 : ℕ) := by
    have h1 : ∀ᶠ L : ℕ in atTop, (4 / K₂) ^ 2 + 1 ≤ (L : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
    filter_upwards [h1, eventually_ge_atTop 2] with L hL hL2
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
    have hsq : 4 / K₂ ≤ Real.sqrt (L : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]; linarith only [hL]
    have hL3 : (L : ℝ) ≤ (L : ℝ) ^ 3 := le_self_pow₀ hL1 (by norm_num)
    have hlin : 4 / K₂ ≤ (4 / K₂) ^ 2 + 1 := by nlinarith only []
    exact ⟨hsq, by linarith only [hlin, hL, hL3]⟩
  have hall := hev_L.and (hev_log.and (hev_mu_small.and (hev_Z_le_L2.and (hev_dom.and (hev_AG_X.and hev_eta)))))
  rw [eventually_atTop] at hall
  obtain ⟨L₀, hL₀⟩ := hall
  refine ⟨L₀, fun L hL X hX => ?_⟩
  obtain ⟨hL100, hlog10, hmu_small, hZ_L2, hdom, hAG_X, heta_b⟩ := hL₀ L hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hx_pos : 0 < Real.log (L : ℝ) := by linarith only [hlog10]
  have hx1 : 1 ≤ Real.log (L : ℝ) := by linarith only [hlog10]
  have hXpos : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hG2_ge4 : (4 : ℝ) ≤ (G : ℝ) ^ 2 := by
    have hG2 : (2 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG
    nlinarith only [hG2]
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  -- Basic bounds on μ, H, P, a*, K, Z
  have hlogbL_ge : (10 : ℝ) ≤ Real.logb 2 (L : ℝ) := by
    rw [Real.logb, le_div_iff₀ hlog2]
    linarith only [hlog10, Real.log_two_lt_d9]
  have hμ_ge : Real.logb 2 (L : ℝ) ^ 3 ≤ (muOf L : ℝ) := Nat.le_ceil _
  have hμ_ge1000 : (1000 : ℝ) ≤ (muOf L : ℝ) := by
    have : (10 : ℝ) ^ 3 ≤ Real.logb 2 (L : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hlogbL_ge 3
    linarith only [this, hμ_ge]
  have hμ_lt : (muOf L : ℝ) < Real.logb 2 (L : ℝ) ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hμ_le_2cube : (muOf L : ℝ) ≤ 2 * Real.logb 2 (L : ℝ) ^ 3 := by
    linarith only [hμ_lt, hμ_ge, hμ_ge1000]
  have hμ_small2 : (muOf L : ℝ) ≤ (L : ℝ) / (4 * Real.logb 2 (G : ℝ)) - 4 := by
    have hcube : Real.logb 2 (L : ℝ) ^ 3 = Real.log (L : ℝ) ^ 3 / Real.log 2 ^ 3 := by
      rw [Real.logb, div_pow]
    have hmul : 16 * Real.logb 2 (G : ℝ) * Real.logb 2 (L : ℝ) ^ 3 ≤ (L : ℝ) := by
      rw [hcube]
      have heq : 16 * Real.logb 2 (G : ℝ) * (Real.log (L : ℝ) ^ 3 / Real.log 2 ^ 3) =
          (16 * Real.logb 2 (G : ℝ) / Real.log 2 ^ 3) * Real.log (L : ℝ) ^ 3 := by ring
      rw [heq]; exact hmu_small
    have h1 : 2 * Real.logb 2 (L : ℝ) ^ 3 ≤ (L : ℝ) / (8 * Real.logb 2 (G : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hmul]
    have h2 : (L : ℝ) / (8 * Real.logb 2 (G : ℝ)) + 4 ≤ (L : ℝ) / (4 * Real.logb 2 (G : ℝ)) := by
      have hge : 4 ≤ (L : ℝ) / (8 * Real.logb 2 (G : ℝ)) := by
        linarith only [h1, hμ_le_2cube, hμ_ge1000]
      have hhalf : (L : ℝ) / (8 * Real.logb 2 (G : ℝ)) + (L : ℝ) / (8 * Real.logb 2 (G : ℝ)) =
          (L : ℝ) / (4 * Real.logb 2 (G : ℝ)) := by ring
      linarith only [hge, hhalf]
    linarith only [hμ_le_2cube, h1, h2]
  have hμ_le_L4 : (muOf L : ℝ) ≤ (L : ℝ) / 4 := by
    have hlogbG_ge1 : 1 ≤ Real.logb 2 (G : ℝ) := by
      rw [Real.logb, one_le_div hlog2]
      exact Real.log_le_log (by norm_num) (by exact_mod_cast hG)
    have h1 : (L : ℝ) / (4 * Real.logb 2 (G : ℝ)) ≤ (L : ℝ) / 4 :=
      div_le_div_of_nonneg_left hL_pos.le (by norm_num) (by linarith only [hlogbG_ge1])
    linarith only [hμ_small2, h1]
  have hH_ge : (2 : ℝ) ^ ((muOf L : ℝ) / 4) ≤ Hof L := by
    unfold Hof; rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  have hH_le : Hof L ≤ 2 * (2 : ℝ) ^ ((muOf L : ℝ) / 4) := by
    unfold Hof; rw [← Real.rpow_natCast]
    have hlt : (⌈(muOf L : ℝ) / 4⌉₊ : ℝ) ≤ (muOf L : ℝ) / 4 + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity))
    calc (2 : ℝ) ^ (⌈(muOf L : ℝ) / 4⌉₊ : ℝ) ≤ (2 : ℝ) ^ ((muOf L : ℝ) / 4 + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hlt
      _ = (2 : ℝ) ^ ((muOf L : ℝ) / 4) * 2 := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
      _ = 2 * (2 : ℝ) ^ ((muOf L : ℝ) / 4) := by ring
  have hH_pos : 0 < Hof L := by unfold Hof; positivity
  have hlogH_ge : (muOf L : ℝ) / 4 * Real.log 2 ≤ Real.log (Hof L) := by
    have h1 := Real.log_le_log (by positivity) hH_ge
    rwa [Real.log_rpow (by norm_num)] at h1
  have hlogH_le : Real.log (Hof L) ≤ ((muOf L : ℝ) / 4 + 1) * Real.log 2 := by
    have h1 := Real.log_le_log hH_pos hH_le
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow (by norm_num)] at h1
    linarith only [h1]
  have hlogH_ge100 : (100 : ℝ) ≤ Real.log (Hof L) := by
    nlinarith only [Real.log_two_gt_d9, hlogH_ge, hμ_ge1000]
  have hastar_ge : (3 / 2 : ℝ) ≤ astarOf L := by
    unfold astarOf
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hdiv : 2 / (3.15 : ℝ) ≤ 2 / Real.pi :=
      div_le_div_of_nonneg_left (by norm_num) Real.pi_pos hpi.le
    nlinarith only [hdiv, hlogH_ge100]
  have hastar_le : astarOf L ≤ (muOf L : ℝ) := by
    unfold astarOf
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hdiv : 2 / Real.pi ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith only [hpi]
    have hlogH_lt : Real.log (Hof L) ≤ (muOf L : ℝ) / 4 + 1 := by
      nlinarith only [hlogH_le, hlog2_lt, hμ_ge1000]
    nlinarith only [hdiv, hlogH_lt, hlogH_ge100, hμ_ge1000]
  have hK_le : (Kof G K₂ L : ℝ) ≤ CK * Real.log (L : ℝ) := by
    unfold Kof
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ ((3 / 2 : ℝ) * Real.pi ^ 2 * Real.exp 3 * (G : ℝ) ^ 2 * K₂ ^ 2 + 4) * Real.log (L : ℝ) by positivity)
    dsimp [CK]; nlinarith only [hlt, hx1]
  have hK_pos : (0 : ℝ) < (Kof G K₂ L : ℝ) := by
    unfold Kof
    have : 0 < ((3 / 2 : ℝ) * Real.pi ^ 2 * Real.exp 3 * (G : ℝ) ^ 2 * K₂ ^ 2 + 4) * Real.log (L : ℝ) := by positivity
    exact lt_of_lt_of_le this (Nat.le_ceil _)
  have hK1 : (1 : ℝ) ≤ (Kof G K₂ L : ℝ) := by
    unfold Kof
    have h1 : (4 : ℝ) * Real.log (L : ℝ) ≤ ((3 / 2 : ℝ) * Real.pi ^ 2 * Real.exp 3 * (G : ℝ) ^ 2 * K₂ ^ 2 + 4) * Real.log (L : ℝ) := by
      have hnn : 0 ≤ (3 / 2 : ℝ) * Real.pi ^ 2 * Real.exp 3 * (G : ℝ) ^ 2 * K₂ ^ 2 := by positivity
      nlinarith only [hnn, hx_pos]
    exact le_trans (by linarith only [hlog10, h1]) (Nat.le_ceil _)
  have hZ_ge : 1 ≤ Zof G K₂ L := by
    unfold Zof etaOf
    have hsqrt_ge : Real.sqrt (L : ℝ) ≤ Real.sqrt (Real.log (L : ℝ) / (L : ℝ)) * (L : ℝ) := by
      calc Real.sqrt (L : ℝ)
          ≤ Real.sqrt (Real.log (L : ℝ) * (L : ℝ)) := Real.sqrt_le_sqrt (by nlinarith only [hx1, hL_pos])
        _ = Real.sqrt ((Real.log (L : ℝ) / (L : ℝ)) * (L : ℝ) ^ 2) := by
            congr 1; field_simp [hL_pos.ne']
        _ = Real.sqrt (Real.log (L : ℝ) / (L : ℝ)) * (L : ℝ) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hL_pos.le]
    have hK2_sqrt : 1 ≤ K₂ * (Real.sqrt (Real.log (L : ℝ) / (L : ℝ)) * (L : ℝ)) := by
      have h4 : 4 ≤ K₂ * Real.sqrt (L : ℝ) := by
        have := (div_le_iff₀ hK2).mp heta_b.1; linarith only [this]
      have hmul := mul_le_mul_of_nonneg_left hsqrt_ge hK2.le
      linarith only [h4, hmul]
    have hpi1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
    have hrew : 2 * Real.pi * (K₂ * Real.sqrt (Real.log (L : ℝ) / (L : ℝ))) * (G : ℝ) ^ 2 * (L : ℝ) * astarOf L =
        (2 * Real.pi) * (K₂ * (Real.sqrt (Real.log (L : ℝ) / (L : ℝ)) * (L : ℝ))) * ((G : ℝ) ^ 2 * astarOf L) := by ring
    rw [hrew]
    have h1 : 1 ≤ (2 * Real.pi) * (K₂ * (Real.sqrt (Real.log (L : ℝ) / (L : ℝ)) * (L : ℝ))) :=
      one_le_mul_of_one_le_of_one_le hpi1 hK2_sqrt
    have h2 : 1 ≤ (G : ℝ) ^ 2 * astarOf L :=
      one_le_mul_of_one_le_of_one_le (by linarith only [hG2_ge4]) (by linarith only [hastar_ge])
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hZ_le : Zof G K₂ L ≤ (L : ℝ) ^ 2 := by
    unfold Zof etaOf
    have hsqrt_le : Real.sqrt (Real.log (L : ℝ) / (L : ℝ)) ≤ 1 := by
      rw [Real.sqrt_le_one, div_le_one hL_pos]
      linarith only [Real.log_le_sub_one_of_pos hL_pos]
    have h1 : 2 * Real.pi * (K₂ * Real.sqrt (Real.log (L : ℝ) / (L : ℝ))) * (G : ℝ) ^ 2 * (L : ℝ) * astarOf L ≤
        2 * Real.pi * K₂ * (G : ℝ) ^ 2 * (L : ℝ) * (2 * Real.logb 2 (L : ℝ) ^ 3) := by
      have hA : K₂ * Real.sqrt (Real.log (L : ℝ) / (L : ℝ)) ≤ K₂ := by nlinarith only [hK2, hsqrt_le]
      have hB : astarOf L ≤ 2 * Real.logb 2 (L : ℝ) ^ 3 := by linarith only [hastar_le, hμ_le_2cube]
      have hC : 2 * Real.pi * (K₂ * Real.sqrt (Real.log (L : ℝ) / (L : ℝ))) * (G : ℝ) ^ 2 * (L : ℝ) ≤
          2 * Real.pi * K₂ * (G : ℝ) ^ 2 * (L : ℝ) := by
        have hpos : 0 ≤ 2 * Real.pi * (G : ℝ) ^ 2 * (L : ℝ) := by positivity
        nlinarith only [hA, hpos]
      exact mul_le_mul hC hB (by linarith only [hastar_ge]) (by positivity)
    have hcube : Real.logb 2 (L : ℝ) ^ 3 = Real.log (L : ℝ) ^ 3 / Real.log 2 ^ 3 := by
      rw [Real.logb, div_pow]
    have h2 : 2 * Real.pi * K₂ * (G : ℝ) ^ 2 * (L : ℝ) * (2 * Real.logb 2 (L : ℝ) ^ 3) ≤ (L : ℝ) ^ 2 := by
      rw [hcube]
      have heq : 2 * Real.pi * K₂ * (G : ℝ) ^ 2 * (L : ℝ) * (2 * (Real.log (L : ℝ) ^ 3 / Real.log 2 ^ 3)) =
          ((4 * Real.pi * K₂ * (G : ℝ) ^ 2 / Real.log 2 ^ 3) * Real.log (L : ℝ) ^ 3) * (L : ℝ) := by ring
      rw [heq, sq (L : ℝ)]
      have hcoeff : (4 * Real.pi * K₂ * (G : ℝ) ^ 2 / Real.log 2 ^ 3) * Real.log (L : ℝ) ^ 3 ≤ (L : ℝ) := by
        have hnn : 0 ≤ (4 * Real.pi * K₂ * (G : ℝ) ^ 2 / Real.log 2 ^ 3) * Real.log (L : ℝ) ^ 3 := by positivity
        have heq' : (16 * Real.pi * K₂ * (G : ℝ) ^ 2 / Real.log 2 ^ 3) * Real.log (L : ℝ) ^ 3 =
            4 * ((4 * Real.pi * K₂ * (G : ℝ) ^ 2 / Real.log 2 ^ 3) * Real.log (L : ℝ) ^ 3) := by ring
        linarith only [hZ_L2, heq', hnn]
      exact mul_le_mul_of_nonneg_right hcoeff hL_pos.le
    linarith only [h1, h2]
  -- Shared exponential dominance helper
  have hμ32 : (Real.log 2 / 32) * Real.logb 2 (L : ℝ) ^ 3 ≤ ((muOf L : ℝ) / 32) * Real.log 2 := by
    have : (Real.log 2 / 32) * Real.logb 2 (L : ℝ) ^ 3 = (Real.logb 2 (L : ℝ) ^ 3 / 32) * Real.log 2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right (by linarith only [hμ_ge]) hlog2.le
  have hA_nn : 0 ≤ Real.log ((A : ℝ) + 1) := Real.log_nonneg (by linarith only [hA1])
  have hG_nn : 0 ≤ Real.log ((G : ℝ) + 1) := Real.log_nonneg (by linarith only [hG1])
  have hC2_nn : 0 ≤ Real.log (C₂ + 1) := Real.log_nonneg (by linarith only [hC2])
  have hdom_mu : C_dom * Real.log (L : ℝ) ^ 2 + D_dom * Real.log (L : ℝ) + 50 ≤ ((muOf L : ℝ) / 32) * Real.log 2 :=
    le_trans hdom hμ32
  have hlogK : Real.log (Kof G K₂ L : ℝ) ≤ |Real.log CK| + Real.log (L : ℝ) := by
    have h1 : Real.log (Kof G K₂ L : ℝ) ≤ Real.log (CK * Real.log (L : ℝ)) :=
      Real.log_le_log hK_pos hK_le
    rw [Real.log_mul hCK_pos.ne' hx_pos.ne'] at h1
    have hloglog : Real.log (Real.log (L : ℝ)) ≤ Real.log (L : ℝ) := by linarith only [Real.log_le_sub_one_of_pos hx_pos]
    linarith only [h1, hloglog, le_abs_self (Real.log CK)]
  -- Master bound: 2200 * K^6 * Z^(6K) * L^4 ≤ 2^(μ / 32)
  have hmaster : 2200 * (Kof G K₂ L : ℝ) ^ 6 * Zof G K₂ L ^ (6 * Kof G K₂ L) * (L : ℝ) ^ 4 ≤
      (2 : ℝ) ^ ((muOf L : ℝ) / 32) := by
    have hZ_pos : 0 < Zof G K₂ L := by linarith only [hZ_ge]
    have hlog_lhs : Real.log (2200 * (Kof G K₂ L : ℝ) ^ 6 * Zof G K₂ L ^ (6 * Kof G K₂ L) * (L : ℝ) ^ 4) ≤
        ((muOf L : ℝ) / 32) * Real.log 2 := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
      have hlogZ : Real.log (Zof G K₂ L) ≤ 2 * Real.log (L : ℝ) := by
        have h1 : Real.log (Zof G K₂ L) ≤ Real.log ((L : ℝ) ^ 2) := Real.log_le_log hZ_pos hZ_le
        rw [Real.log_pow] at h1; norm_num at h1; exact h1
      have h6KZ : ((6 * Kof G K₂ L : ℕ) : ℝ) * Real.log (Zof G K₂ L) ≤ 12 * CK * Real.log (L : ℝ) ^ 2 := by
        push_cast
        have hlogZ_nn : 0 ≤ Real.log (Zof G K₂ L) := Real.log_nonneg hZ_ge
        have h1 : 6 * (Kof G K₂ L : ℝ) * Real.log (Zof G K₂ L) ≤ 6 * (CK * Real.log (L : ℝ)) * (2 * Real.log (L : ℝ)) :=
          mul_le_mul (by linarith only [hK_le]) hlogZ hlogZ_nn (by positivity)
        linarith only [h1]
      have h6logK : (6 : ℝ) * Real.log (Kof G K₂ L : ℝ) ≤ 6 * |Real.log CK| * Real.log (L : ℝ) + 6 * Real.log (L : ℝ) := by
        nlinarith only [hlogK, hx1, abs_nonneg (Real.log CK)]
      have hdom' : (12 * CK + 1) * Real.log (L : ℝ) ^ 2 +
          (6 * |Real.log CK| + 25 + Real.log ((A : ℝ) + 1) + 2 * Real.log ((G : ℝ) + 1) + Real.log (C₂ + 1)) * Real.log (L : ℝ) + 50 ≤
          ((muOf L : ℝ) / 32) * Real.log 2 := hdom_mu
      have hsq_nn : 0 ≤ Real.log (L : ℝ) ^ 2 := sq_nonneg _
      nlinarith only [log_2200_le_10, h6logK, h6KZ, hdom', hA_nn, hG_nn, hC2_nn, hx1, hsq_nn]
    have hexp := Real.exp_le_exp.mpr hlog_lhs
    rw [Real.exp_log (by positivity), mul_comm ((muOf L : ℝ) / 32), ← Real.rpow_def_of_pos (by norm_num)] at hexp
    exact hexp
  have haux_dom : 18 * C₂ * (L : ℝ) ^ 5 ≤ (2 : ℝ) ^ ((muOf L : ℝ) / 32) ∧
      48 * (A : ℝ) * (G : ℝ) ^ 2 * (Kof G K₂ L : ℝ) ≤ (2 : ℝ) ^ ((muOf L : ℝ) / 32) := by
    have hdom' : (12 * CK + 1) * Real.log (L : ℝ) ^ 2 +
        (6 * |Real.log CK| + 25 + Real.log ((A : ℝ) + 1) + 2 * Real.log ((G : ℝ) + 1) + Real.log (C₂ + 1)) * Real.log (L : ℝ) + 50 ≤
        ((muOf L : ℝ) / 32) * Real.log 2 := hdom_mu
    have hCK_sq : 0 ≤ (12 * CK + 1) * Real.log (L : ℝ) ^ 2 := by positivity
    constructor
    · have hlog : Real.log (18 * C₂ * (L : ℝ) ^ 5) ≤ ((muOf L : ℝ) / 32) * Real.log 2 := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hC2.ne', Real.log_pow]
        have h18 : Real.log 18 ≤ 20 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 18)]
        have hC2l : Real.log C₂ ≤ Real.log (C₂ + 1) := Real.log_le_log hC2 (by linarith only [])
        nlinarith only [h18, hC2l, hdom', hCK_sq, hA_nn, hG_nn, hC2_nn, hx1, abs_nonneg (Real.log CK)]
      have hexp := Real.exp_le_exp.mpr hlog
      rw [Real.exp_log (by positivity), mul_comm ((muOf L : ℝ) / 32), ← Real.rpow_def_of_pos (by norm_num)] at hexp
      exact hexp
    · have hlog : Real.log (48 * (A : ℝ) * (G : ℝ) ^ 2 * (Kof G K₂ L : ℝ)) ≤ ((muOf L : ℝ) / 32) * Real.log 2 := by
        rw [Real.log_mul (by positivity) hK_pos.ne', Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (by exact_mod_cast (show A ≠ 0 by omega)), Real.log_pow]
        have hAl : Real.log (A : ℝ) ≤ Real.log ((A : ℝ) + 1) :=
          Real.log_le_log (by exact_mod_cast (show 0 < A by omega)) (by linarith only [])
        have hGl : Real.log (G : ℝ) ≤ Real.log ((G : ℝ) + 1) :=
          Real.log_le_log (by positivity) (by linarith only [])
        nlinarith only [log_48_le_10, hAl, hGl, hlogK, hdom', hCK_sq, hA_nn, hG_nn, hC2_nn, hx1, abs_nonneg (Real.log CK)]
      have hexp := Real.exp_le_exp.mpr hlog
      rw [Real.exp_log (by positivity), mul_comm ((muOf L : ℝ) / 32), ← Real.rpow_def_of_pos (by norm_num)] at hexp
      exact hexp
  -- Discharge (C0), (C1), (C2), (C3)
  have hhalfG : 2 * ((L : ℝ) / (4 * Real.logb 2 (G : ℝ))) = (L : ℝ) / (2 * Real.logb 2 (G : ℝ)) := by ring
  refine ⟨⟨by omega, ?_, by linarith only [hμ_small2, hhalfG]⟩, ⟨?_, ?_, ?_⟩, ⟨hastar_ge, hZ_ge, ?_, ?_⟩, ?_⟩
  · -- (C0): P ≤ X^(2/5)
    unfold Pof
    have hpow : (2 : ℝ) ^ ((muOf L : ℝ) / 8) ≤ ((2 : ℝ) ^ (L - 1)) ^ (2 / 5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
      have hL100' : (100 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL100
      linarith only [hμ_le_L4, hL100']
    exact le_trans hpow (Real.rpow_le_rpow (by positivity) hX (by norm_num))
  · -- (C1a): 4 A P < 2^μ
    unfold Pof
    have h1 : 4 * (A : ℝ) ≤ (2 : ℝ) ^ ((muOf L : ℝ) / 32) := by
      have hle : 4 * (A : ℝ) ≤ 48 * (A : ℝ) * (G : ℝ) ^ 2 * (Kof G K₂ L : ℝ) := by
        have hGK : (1 : ℝ) ≤ (G : ℝ) ^ 2 * (Kof G K₂ L : ℝ) :=
          one_le_mul_of_one_le_of_one_le (by linarith only [hG2_ge4]) hK1
        nlinarith only [hA1, hGK]
      linarith only [hle, haux_dom.2]
    calc 4 * (A : ℝ) * (2 : ℝ) ^ ((muOf L : ℝ) / 8)
        ≤ (2 : ℝ) ^ ((muOf L : ℝ) / 32) * (2 : ℝ) ^ ((muOf L : ℝ) / 8) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (2 : ℝ) ^ ((muOf L : ℝ) / 32 + (muOf L : ℝ) / 8) := (Real.rpow_add (by norm_num) _ _).symm
      _ < (2 : ℝ) ^ ((muOf L : ℝ)) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith only [hμ_ge1000])
      _ = (2 : ℝ) ^ (muOf L) := Real.rpow_natCast 2 (muOf L)
  · -- (C1b): 6 A K H 2^{-μ} + 2 A P / X < 1 / (G² P²)
    have hP_pos : 0 < Pof L := by unfold Pof; positivity
    have h1 : 6 * (A : ℝ) * (Kof G K₂ L : ℝ) * Hof L * (2 : ℝ) ^ (-(muOf L : ℤ)) <
        1 / (2 * (G : ℝ) ^ 2 * Pof L ^ 2) := by
      rw [lt_div_iff₀ (by positivity)]
      have hP2 : Pof L ^ 2 = (2 : ℝ) ^ ((muOf L : ℝ) / 4) := by
        unfold Pof; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      rw [hP2]
      have hmul : 6 * (A : ℝ) * (Kof G K₂ L : ℝ) * Hof L * (2 : ℝ) ^ (-(muOf L : ℤ)) *
          (2 * (G : ℝ) ^ 2 * (2 : ℝ) ^ ((muOf L : ℝ) / 4)) ≤
          (48 * (A : ℝ) * (G : ℝ) ^ 2 * (Kof G K₂ L : ℝ)) *
            ((2 : ℝ) ^ ((muOf L : ℝ) / 2) * (2 : ℝ) ^ (-(muOf L : ℝ))) := by
        have hH2 : Hof L * (2 : ℝ) ^ ((muOf L : ℝ) / 4) ≤ 2 * (2 : ℝ) ^ ((muOf L : ℝ) / 2) := by
          have heq : 2 * (2 : ℝ) ^ ((muOf L : ℝ) / 4) * (2 : ℝ) ^ ((muOf L : ℝ) / 4) =
              2 * (2 : ℝ) ^ ((muOf L : ℝ) / 2) := by
            rw [mul_assoc, ← Real.rpow_add (by norm_num)]; congr 2; ring
          have hpos := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((muOf L : ℝ) / 4)
          nlinarith only [hH_le, heq, hpos]
        have hzpow : (2 : ℝ) ^ (-(muOf L : ℤ)) = (2 : ℝ) ^ (-(muOf L : ℝ)) := by
          rw [← Real.rpow_intCast]; norm_cast
        rw [hzpow]
        have hrew : 6 * (A : ℝ) * (Kof G K₂ L : ℝ) * Hof L * (2 : ℝ) ^ (-(muOf L : ℝ)) *
            (2 * (G : ℝ) ^ 2 * (2 : ℝ) ^ ((muOf L : ℝ) / 4)) =
            (12 * (A : ℝ) * (G : ℝ) ^ 2 * (Kof G K₂ L : ℝ) * (2 : ℝ) ^ (-(muOf L : ℝ))) *
              (Hof L * (2 : ℝ) ^ ((muOf L : ℝ) / 4)) := by ring
        rw [hrew]
        have hcoeff_nn : 0 ≤ 12 * (A : ℝ) * (G : ℝ) ^ 2 * (Kof G K₂ L : ℝ) * (2 : ℝ) ^ (-(muOf L : ℝ)) := by positivity
        have hstep := mul_le_mul_of_nonneg_left hH2 hcoeff_nn
        have hpos2 : 0 ≤ (A : ℝ) * (G : ℝ) ^ 2 * (Kof G K₂ L : ℝ) * ((2 : ℝ) ^ ((muOf L : ℝ) / 2) * (2 : ℝ) ^ (-(muOf L : ℝ))) := by positivity
        linarith only [hstep, hpos2]
      calc 6 * (A : ℝ) * (Kof G K₂ L : ℝ) * Hof L * (2 : ℝ) ^ (-(muOf L : ℤ)) *
            (2 * (G : ℝ) ^ 2 * (2 : ℝ) ^ ((muOf L : ℝ) / 4))
          ≤ (2 : ℝ) ^ ((muOf L : ℝ) / 32) * ((2 : ℝ) ^ ((muOf L : ℝ) / 2) * (2 : ℝ) ^ (-(muOf L : ℝ))) :=
            le_trans hmul (mul_le_mul_of_nonneg_right haux_dom.2 (by positivity))
        _ = (2 : ℝ) ^ ((muOf L : ℝ) / 32 + (muOf L : ℝ) / 2 + -(muOf L : ℝ)) := by
            rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; ring_nf
        _ < (2 : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith only [hμ_ge1000])
        _ = 1 := by simp
    have h2 : 2 * (A : ℝ) * Pof L / X < 1 / (2 * (G : ℝ) ^ 2 * Pof L ^ 2) := by
      rw [div_lt_div_iff₀ hXpos (by positivity)]
      have hP3 : Pof L ^ 3 = (2 : ℝ) ^ (3 * (muOf L : ℝ) / 8) := by
        unfold Pof; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      have h4AG : 4 * (A : ℝ) * (G : ℝ) ^ 2 < (2 : ℝ) ^ ((L : ℝ) / 4) := by
        have hlt : Real.log (4 * (A : ℝ) * (G : ℝ) ^ 2) < ((L : ℝ) / 4) * Real.log 2 := by
          linarith only [hAG_X]
        have hexp := Real.exp_lt_exp.mpr hlt
        rw [Real.exp_log (by positivity), mul_comm ((L : ℝ) / 4), ← Real.rpow_def_of_pos (by norm_num)] at hexp
        exact hexp
      have h2pow : (2 : ℝ) ^ ((L : ℝ) / 4) * Pof L ^ 3 ≤ X := by
        rw [hP3, ← Real.rpow_add (by norm_num)]
        have hL100' : (100 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL100
        calc (2 : ℝ) ^ ((L : ℝ) / 4 + 3 * (muOf L : ℝ) / 8)
            ≤ (2 : ℝ) ^ ((L : ℝ) - 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hμ_le_L4, hL100'])
          _ = (2 : ℝ) ^ (L - 1) := by
              rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
          _ ≤ X := hX
      have hrew : 2 * (A : ℝ) * Pof L * (2 * (G : ℝ) ^ 2 * Pof L ^ 2) =
          (4 * (A : ℝ) * (G : ℝ) ^ 2) * Pof L ^ 3 := by ring
      rw [hrew, one_mul]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right h4AG (by positivity)) h2pow
    have hhalf : 1 / (2 * (G : ℝ) ^ 2 * Pof L ^ 2) + 1 / (2 * (G : ℝ) ^ 2 * Pof L ^ 2) =
        1 / ((G : ℝ) ^ 2 * Pof L ^ 2) := by ring
    linarith only [h1, h2, hhalf]
  · -- (C1c): 3 K H 2^{-μ} < 1 / 8
    have h1 : 3 * (Kof G K₂ L : ℝ) * Hof L * (2 : ℝ) ^ (-(muOf L : ℤ)) ≤
        (48 * (A : ℝ) * (G : ℝ) ^ 2 * (Kof G K₂ L : ℝ)) *
          (2 * (2 : ℝ) ^ ((muOf L : ℝ) / 4) * (2 : ℝ) ^ (-(muOf L : ℝ))) := by
      have hzpow : (2 : ℝ) ^ (-(muOf L : ℤ)) = (2 : ℝ) ^ (-(muOf L : ℝ)) := by
        rw [← Real.rpow_intCast]; norm_cast
      rw [hzpow]
      have hAG : (1 : ℝ) ≤ (A : ℝ) * (G : ℝ) ^ 2 :=
        one_le_mul_of_one_le_of_one_le hA1 (by linarith only [hG2_ge4])
      have hmul1 : 3 * (Kof G K₂ L : ℝ) ≤ 48 * (A : ℝ) * (G : ℝ) ^ 2 * (Kof G K₂ L : ℝ) := by
        nlinarith only [hAG, hK_pos]
      have hmul2 : Hof L * (2 : ℝ) ^ (-(muOf L : ℝ)) ≤
          2 * (2 : ℝ) ^ ((muOf L : ℝ) / 4) * (2 : ℝ) ^ (-(muOf L : ℝ)) :=
        mul_le_mul_of_nonneg_right hH_le (by positivity)
      calc 3 * (Kof G K₂ L : ℝ) * Hof L * (2 : ℝ) ^ (-(muOf L : ℝ))
          = (3 * (Kof G K₂ L : ℝ)) * (Hof L * (2 : ℝ) ^ (-(muOf L : ℝ))) := by ring
        _ ≤ (48 * (A : ℝ) * (G : ℝ) ^ 2 * (Kof G K₂ L : ℝ)) *
            (2 * (2 : ℝ) ^ ((muOf L : ℝ) / 4) * (2 : ℝ) ^ (-(muOf L : ℝ))) :=
            mul_le_mul hmul1 hmul2 (by positivity) (by positivity)
    calc 3 * (Kof G K₂ L : ℝ) * Hof L * (2 : ℝ) ^ (-(muOf L : ℤ))
        ≤ (2 : ℝ) ^ ((muOf L : ℝ) / 32) * (2 * (2 : ℝ) ^ ((muOf L : ℝ) / 4) * (2 : ℝ) ^ (-(muOf L : ℝ))) :=
          le_trans h1 (mul_le_mul_of_nonneg_right haux_dom.2 (by positivity))
      _ = 2 * (2 : ℝ) ^ ((muOf L : ℝ) / 32 + (muOf L : ℝ) / 4 + -(muOf L : ℝ)) := by
          rw [mul_comm (2 : ℝ), ← mul_assoc, ← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc,
            ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      _ < 2 * (2 : ℝ) ^ (-(4 : ℝ)) := by
          apply mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith only [hμ_ge1000])) (by norm_num)
      _ = 1 / 8 := by
          rw [Real.rpow_neg (by norm_num)]; norm_num
  · -- (C2c): eps0Of G K₂ L ≤ etaOf K₂ L
    have hterm2 : 4 * (Kof G K₂ L : ℝ) ^ 2 * Zof G K₂ L ^ (2 * Kof G K₂ L) / (Hof L + 1) ≤ (L : ℝ) ^ (-(4 : ℤ)) := by
      rw [div_le_iff₀ (by linarith only [hH_pos])]
      have hZpow : Zof G K₂ L ^ (2 * Kof G K₂ L) ≤ Zof G K₂ L ^ (6 * Kof G K₂ L) :=
        pow_le_pow_right₀ hZ_ge (by omega)
      have hKpow : (Kof G K₂ L : ℝ) ^ 2 ≤ (Kof G K₂ L : ℝ) ^ 6 := pow_le_pow_right₀ hK1 (by norm_num)
      have hnum : 4 * (Kof G K₂ L : ℝ) ^ 2 * Zof G K₂ L ^ (2 * Kof G K₂ L) * (L : ℝ) ^ 4 ≤
          2200 * (Kof G K₂ L : ℝ) ^ 6 * Zof G K₂ L ^ (6 * Kof G K₂ L) * (L : ℝ) ^ 4 := by
        have h1 : (Kof G K₂ L : ℝ) ^ 2 * Zof G K₂ L ^ (2 * Kof G K₂ L) ≤
            (Kof G K₂ L : ℝ) ^ 6 * Zof G K₂ L ^ (6 * Kof G K₂ L) :=
          mul_le_mul hKpow hZpow (by positivity) (by positivity)
        have hnn : 0 ≤ (Kof G K₂ L : ℝ) ^ 2 * Zof G K₂ L ^ (2 * Kof G K₂ L) := by positivity
        have hL4 : 0 ≤ (L : ℝ) ^ 4 := by positivity
        nlinarith only [h1, hnn, hL4]
      have h2_le_H : (2 : ℝ) ^ ((muOf L : ℝ) / 32) ≤ Hof L + 1 := by
        have h1 : (2 : ℝ) ^ ((muOf L : ℝ) / 32) ≤ (2 : ℝ) ^ ((muOf L : ℝ) / 4) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hμ_ge1000])
        linarith only [h1, hH_ge]
      have hL4_pos : (0 : ℝ) < (L : ℝ) ^ 4 := by positivity
      have hmul : 4 * (Kof G K₂ L : ℝ) ^ 2 * Zof G K₂ L ^ (2 * Kof G K₂ L) ≤ (Hof L + 1) / (L : ℝ) ^ 4 := by
        rw [le_div_iff₀ hL4_pos]; linarith only [hnum, hmaster, h2_le_H]
      rw [zpow_neg, zpow_ofNat, mul_comm ((L : ℝ) ^ 4)⁻¹, ← div_eq_mul_inv]; linarith only [hmul]
    have h3L4 : 3 * (L : ℝ) ^ (-(4 : ℤ)) ≤ etaOf K₂ L := by
      unfold etaOf
      have hsqrt : 1 / (L : ℝ) ≤ Real.sqrt (Real.log (L : ℝ) / (L : ℝ)) := by
        rw [Real.le_sqrt (by positivity) (by positivity), div_pow, one_pow,
          div_le_div_iff₀ (by positivity) hL_pos]
        nlinarith only [hx1, hL1]
      have h4L : 4 / (L : ℝ) ^ 4 ≤ K₂ * (1 / (L : ℝ)) := by
        rw [div_le_iff₀ (by positivity)]
        have heq : K₂ * (1 / (L : ℝ)) * (L : ℝ) ^ 4 = K₂ * (L : ℝ) ^ 3 := by
          field_simp [hL_pos.ne']
        rw [heq]
        have := (div_le_iff₀ hK2).mp heta_b.2
        linarith only [this]
      rw [zpow_neg, zpow_ofNat]
      have hmul : K₂ * (1 / (L : ℝ)) ≤ K₂ * Real.sqrt (Real.log (L : ℝ) / (L : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt hK2.le
      have h34 : 3 * ((L : ℝ) ^ 4)⁻¹ ≤ 4 / (L : ℝ) ^ 4 := by
        rw [← div_eq_mul_inv]; apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith only [h34, h4L, hmul]
    unfold eps0Of; linarith only [hterm2, h3L4]
  · -- (C2d): 48 K^4 Z^(4K) / (H + 1) ≤ 1 / 2
    rw [div_le_iff₀ (by linarith only [hH_pos])]
    have hZpow : Zof G K₂ L ^ (4 * Kof G K₂ L) ≤ Zof G K₂ L ^ (6 * Kof G K₂ L) :=
      pow_le_pow_right₀ hZ_ge (by omega)
    have hKpow : (Kof G K₂ L : ℝ) ^ 4 ≤ (Kof G K₂ L : ℝ) ^ 6 := pow_le_pow_right₀ hK1 (by norm_num)
    have hL4 : (1 : ℝ) ≤ (L : ℝ) ^ 4 := one_le_pow₀ hL1
    have hnum : 48 * (Kof G K₂ L : ℝ) ^ 4 * Zof G K₂ L ^ (4 * Kof G K₂ L) ≤
        2200 * (Kof G K₂ L : ℝ) ^ 6 * Zof G K₂ L ^ (6 * Kof G K₂ L) * (L : ℝ) ^ 4 := by
      have h1 : (Kof G K₂ L : ℝ) ^ 4 * Zof G K₂ L ^ (4 * Kof G K₂ L) ≤
          (Kof G K₂ L : ℝ) ^ 6 * Zof G K₂ L ^ (6 * Kof G K₂ L) :=
        mul_le_mul hKpow hZpow (by positivity) (by positivity)
      have h2 : (Kof G K₂ L : ℝ) ^ 6 * Zof G K₂ L ^ (6 * Kof G K₂ L) ≤
          (Kof G K₂ L : ℝ) ^ 6 * Zof G K₂ L ^ (6 * Kof G K₂ L) * (L : ℝ) ^ 4 :=
        le_mul_of_one_le_right (by positivity) hL4
      have h3 : 0 ≤ (Kof G K₂ L : ℝ) ^ 6 * Zof G K₂ L ^ (6 * Kof G K₂ L) * (L : ℝ) ^ 4 := by positivity
      linarith only [h1, h2, h3]
    have hH2 : 2 * (2 : ℝ) ^ ((muOf L : ℝ) / 32) ≤ Hof L + 1 := by
      have h1 : (2 : ℝ) ^ (1 + (muOf L : ℝ) / 32) ≤ (2 : ℝ) ^ ((muOf L : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hμ_ge1000])
      rw [Real.rpow_add (by norm_num), Real.rpow_one] at h1
      linarith only [h1, hH_ge]
    linarith only [hnum, hmaster, hH2]
  · -- (C3): 2200 K^6 Z^(6K) (1 / (H + 1) + B / X²) ≤ L^{-4}
    have h1 : 1 / (Hof L + 1) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(muOf L : ℝ) / 32) := by
      have h1a : 1 / (Hof L + 1) ≤ (2 : ℝ) ^ (-(muOf L : ℝ) / 4) := by
        rw [div_le_iff₀ (by linarith only [hH_pos])]
        have heq : (2 : ℝ) ^ (-(muOf L : ℝ) / 4) * (2 : ℝ) ^ ((muOf L : ℝ) / 4) = 1 := by
          rw [← Real.rpow_add (by norm_num), show -(muOf L : ℝ) / 4 + (muOf L : ℝ) / 4 = 0 by ring, Real.rpow_zero]
        have hpos := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(muOf L : ℝ) / 4)
        nlinarith only [hH_ge, heq, hpos]
      have h1b : (2 : ℝ) ^ (-(muOf L : ℝ) / 4) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(muOf L : ℝ) / 32) := by
        have heq : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(muOf L : ℝ) / 32) = (2 : ℝ) ^ (-(1 : ℝ) + -(muOf L : ℝ) / 32) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_neg_one]; norm_num
        rw [heq]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hμ_ge1000])
      linarith only [h1a, h1b]
    have h2 : BratioOf C₂ L ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(muOf L : ℝ) / 32) := by
      unfold BratioOf
      have hhalf : 9 * C₂ * (L : ℝ) ^ 5 ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ ((muOf L : ℝ) / 32) := by
        linarith only [haux_dom.1]
      calc 9 * C₂ * (L : ℝ) ^ 5 * (2 : ℝ) ^ (-(muOf L : ℝ) / 16)
          ≤ ((1 / 2 : ℝ) * (2 : ℝ) ^ ((muOf L : ℝ) / 32)) * (2 : ℝ) ^ (-(muOf L : ℝ) / 16) :=
            mul_le_mul_of_nonneg_right hhalf (by positivity)
        _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ ((muOf L : ℝ) / 32) * (2 : ℝ) ^ (-(muOf L : ℝ) / 16)) := by ring
        _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(muOf L : ℝ) / 32) := by
            rw [← Real.rpow_add (by norm_num)]; congr 2; ring
    have hsum : 1 / (Hof L + 1) + BratioOf C₂ L ≤ (2 : ℝ) ^ (-(muOf L : ℝ) / 32) := by
      linarith only [h1, h2]
    have hsum_nn : 0 ≤ 1 / (Hof L + 1) + BratioOf C₂ L := by
      unfold BratioOf; positivity
    have hL4_pos : (0 : ℝ) < (L : ℝ) ^ 4 := by positivity
    rw [zpow_neg, zpow_ofNat, ← one_div, le_div_iff₀ hL4_pos]
    calc 2200 * (Kof G K₂ L : ℝ) ^ 6 * Zof G K₂ L ^ (6 * Kof G K₂ L) *
          (1 / (Hof L + 1) + BratioOf C₂ L) * (L : ℝ) ^ 4
        = (2200 * (Kof G K₂ L : ℝ) ^ 6 * Zof G K₂ L ^ (6 * Kof G K₂ L) * (L : ℝ) ^ 4) *
          (1 / (Hof L + 1) + BratioOf C₂ L) := by ring
      _ ≤ (2 : ℝ) ^ ((muOf L : ℝ) / 32) * (2 : ℝ) ^ (-(muOf L : ℝ) / 32) :=
          mul_le_mul hmaster hsum hsum_nn (by positivity)
      _ = 1 := by rw [← Real.rpow_add (by norm_num), show (muOf L : ℝ) / 32 + -(muOf L : ℝ) / 32 = 0 by ring, Real.rpow_zero]

#print axioms eq_grid
#print axioms eq_save
#print axioms C0_C1_C2_C3_eventually

end DigitSums.D1Params
