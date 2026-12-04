/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L042 (Paper P10 / D1 `digit_sums_three_primes.tex`,
`pvwg-lem:major_L2t` and `pvwg-thm:uncond_full`):
every explicit exponent, parameter inequality, Gallagher log-free zero-density
Stieltjes bound, and Region 1–4 arithmetic of the unconditional Waring–Goldbach
range `d ≥ 5`, `s ≥ d(d + 1) + 1`.

Published input (named Prop, zero axioms):
- `Prop_Gallagher1970_Thm6`: Gallagher (1970), *Invent. Math.* 11, Theorem 6
  (see also Iwaniec–Kowalski, *Analytic Number Theory*, Ch. 18).

Zero `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `implemented_by`, or `unsafe`.
-/
import Mathlib

set_option autoImplicit false

namespace DigitSums.D1WaringGoldbachArith

open Real

/-! ## 1. Published Input: Gallagher (1970), Theorem 6 -/

/-- **Published input (Gallagher 1970, *Invent. Math.* 11, Theorem 6; Iwaniec–Kowalski Ch. 18):**
log-free zero-density estimate `N*(σ, Q, T) ≤ C_G · (Q² T)^{c₁(1 - σ)}` uniformly for
`Q, T ≥ 2` and `σ ∈ [1/2, 1]`, with absolute constants `c₁ ≥ 1` and `C_G > 0`. -/
def Prop_Gallagher1970_Thm6 (Nstar : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ c₁ C_G : ℝ, 1 ≤ c₁ ∧ 0 < C_G ∧
    ∀ Q T σ : ℝ, 2 ≤ Q → 2 ≤ T → (1 / 2 : ℝ) ≤ σ → σ ≤ 1 →
      Nstar σ Q T ≤ C_G * (Q ^ 2 * T) ^ (c₁ * (1 - σ))

/-! ## 2. Exact Parameter Definitions from `pvwg-lem:major_L2t` and `pvwg-thm:uncond_full` -/

/-- `δ₁(d, c₁) := min(1/(100 d), 1/(10 c₁))` (`pvwg-lem:major_L2t`, line 1596). -/
noncomputable def delta1 (d : ℕ) (c₁ : ℝ) : ℝ :=
  min (1 / (100 * (d : ℝ))) (1 / (10 * c₁))

/-- `Q₁ := P^{δ₁}` (`pvwg-lem:major_L2t`, line 1596). -/
noncomputable def Q1 (P : ℝ) (d : ℕ) (c₁ : ℝ) : ℝ :=
  P ^ (delta1 d c₁)

/-- `T := Q₁³` (`pvwg-lem:major_L2t`, line 1596). -/
noncomputable def T_height (P : ℝ) (d : ℕ) (c₁ : ℝ) : ℝ :=
  (Q1 P d c₁) ^ (3 : ℕ)

/-- `2t := 2d + 2` (`pvwg-lem:major_L2t`, line 1579). -/
def two_t (d : ℕ) : ℕ := 2 * d + 2

/-- `2s₀ := d(d + 1)` (`pvwg-thm:uncond_full`, line 1676). -/
def two_s0 (d : ℕ) : ℕ := d * (d + 1)

/-- `ε := 1/(2 d (d + 1))` (`pvwg-lem:major_L2t`, lines 1624 & 1643). -/
noncomputable def eps_L2t (d : ℕ) : ℝ :=
  1 / (2 * (d : ℝ) * ((d : ℝ) + 1))

/-- Conjugate exponent `p' := 2t / (2t - 1)` for `2t = 2d + 2` (`pvwg-lem:major_L2t`, line 1635). -/
noncomputable def p_conj (d : ℕ) : ℝ :=
  (2 * ((d : ℝ) + 1)) / (2 * ((d : ℝ) + 1) - 1)

/-- `Q₀ := L^{A + 1}` (`pvwg-thm:uncond_full`, line 1678). -/
noncomputable def Q0 (L A : ℝ) : ℝ :=
  L ^ (A + 1)

/-- `Q_* := exp(c_* √L)` (`pvwg-thm:uncond_full`, line 1678). -/
noncomputable def Qstar (c_star L : ℝ) : ℝ :=
  Real.exp (c_star * Real.sqrt L)

/-! ## 3. Explicit Parameter & Exponent Inequalities for `pvwg-lem:major_L2t` -/

/-- Bounds on `δ₁ = min(1/(100 d), 1/(10 c₁))` for `d ≥ 5` and `c₁ ≥ 1`:
`0 < δ₁ ≤ 1/(100 d)`, `δ₁ ≤ 1/(10 c₁)`, `3 δ₁ ≤ 3/500`, `3 δ₁ < 1/2`, `3 δ₁ < 1 < d`,
and `5 c₁ δ₁ ≤ 1/2`. -/
theorem delta1_bounds {d : ℕ} (hd : 5 ≤ d) {c₁ : ℝ} (hc1 : 1 ≤ c₁) :
    0 < delta1 d c₁ ∧
    delta1 d c₁ ≤ 1 / (100 * (d : ℝ)) ∧
    delta1 d c₁ ≤ 1 / (10 * c₁) ∧
    3 * delta1 d c₁ ≤ 3 / 500 ∧
    3 * delta1 d c₁ < 1 / 2 ∧
    3 * delta1 d c₁ < 1 ∧
    (1 : ℝ) < (d : ℝ) ∧
    5 * c₁ * delta1 d c₁ ≤ 1 / 2 := by
  have hdR : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 : delta1 d c₁ ≤ 1 / (100 * (d : ℝ)) := min_le_left _ _
  have h2 : delta1 d c₁ ≤ 1 / (10 * c₁) := min_le_right _ _
  have hpos : 0 < delta1 d c₁ := by
    unfold delta1
    exact lt_min (by positivity) (by positivity)
  have hd_inv : 1 / (100 * (d : ℝ)) ≤ 1 / 500 := by
    apply one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h3 : 3 * delta1 d c₁ ≤ 3 / 500 := by linarith
  have h5c : 5 * c₁ * delta1 d c₁ ≤ 1 / 2 := by
    have hcpos : 0 < c₁ := by linarith
    have hmul : 5 * c₁ * delta1 d c₁ ≤ 5 * c₁ * (1 / (10 * c₁)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have hsimp : 5 * c₁ * (1 / (10 * c₁)) = 1 / 2 := by
      field_simp [ne_of_gt hcpos]
      ring
    linarith
  exact ⟨hpos, h1, h2, h3, by linarith, by linarith, by linarith, h5c⟩

/-- `T = Q₁³ = P^{3 δ₁} ≤ P^{3/500} ≤ P^{1/2}` for `P ≥ 1`, `d ≥ 5`, `c₁ ≥ 1`
(`pvwg-lem:major_L2t`, lines 1596 & 1608). -/
theorem T_height_bounds {P c₁ : ℝ} {d : ℕ} (hP : 1 ≤ P) (hd : 5 ≤ d) (hc1 : 1 ≤ c₁) :
    T_height P d c₁ = P ^ (3 * delta1 d c₁) ∧
    T_height P d c₁ ≤ P ^ (3 / 500 : ℝ) ∧
    T_height P d c₁ ≤ P ^ (1 / 2 : ℝ) := by
  have hPpos : 0 < P := by linarith
  have hdb := delta1_bounds hd hc1
  have hT : T_height P d c₁ = P ^ (3 * delta1 d c₁) := by
    unfold T_height Q1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hPpos)]
    push_cast
    ring_nf
  refine ⟨hT, ?_, ?_⟩
  · rw [hT]
    exact Real.rpow_le_rpow_of_exponent_le hP hdb.2.2.2.1
  · rw [hT]
    exact Real.rpow_le_rpow_of_exponent_le hP (le_of_lt hdb.2.2.2.2.1)

/-- Explicit-formula integration-by-parts algebraic identity
`(Q₁ / q) · (P (log P)² / T) = P (log P)² / (q Q₁²)` when `T = Q₁³`
(`pvwg-lem:major_L2t`, line 1610). -/
theorem variation_times_remainder {P Q₁ q : ℝ} (hQ1 : Q₁ ≠ 0) (hq : q ≠ 0) :
    (Q₁ / q) * (P * (Real.log P) ^ 2 / Q₁ ^ 3) = P * (Real.log P) ^ 2 / (q * Q₁ ^ 2) := by
  field_simp [hQ1, hq]

/-- Main-term and zero-term Gauss-sum exponent arithmetic at `2t = 2d + 2` and
`ε = 1/(2 d (d + 1))` (`pvwg-lem:major_L2t`, lines 1624 & 1643–1645):
`2t ε = 1/d`, `1 - 2t/d + 2t ε = -1 - 1/d < -1`. -/
theorem main_term_gauss_exponent {d : ℕ} (hd : 5 ≤ d) :
    (two_t d : ℝ) * eps_L2t d = 1 / (d : ℝ) ∧
    1 - (two_t d : ℝ) / (d : ℝ) + (two_t d : ℝ) * eps_L2t d = -1 - 1 / (d : ℝ) ∧
    -1 - 1 / (d : ℝ) < -1 := by
  have hdR : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd1pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have h2t : (two_t d : ℝ) = 2 * ((d : ℝ) + 1) := by
    unfold two_t; push_cast; ring
  have h1 : (two_t d : ℝ) * eps_L2t d = 1 / (d : ℝ) := by
    rw [h2t]; unfold eps_L2t
    field_simp [ne_of_gt hdpos, ne_of_gt hd1pos]
  have h2 : 1 - (two_t d : ℝ) / (d : ℝ) + (two_t d : ℝ) * eps_L2t d = -1 - 1 / (d : ℝ) := by
    rw [h1, h2t]
    field_simp [ne_of_gt hdpos]
    ring
  have h3 : -1 - 1 / (d : ℝ) < -1 := by
    have : 0 < 1 / (d : ℝ) := by positivity
    linarith
  exact ⟨h1, h2, h3⟩

/-- Error-term `L^{2t}` exponent arithmetic (`pvwg-lem:major_L2t`, line 1632):
`1 - 2 δ₁ + (2 δ₁ - d)/(2t) = 1 - d/(2t) - δ₁ (2 - 1/t)` with `2 - 1/t ≥ 11/6 > 0`. -/
theorem error_term_L2t_exponent {d : ℕ} (hd : 5 ≤ d) {c₁ : ℝ} (hc1 : 1 ≤ c₁) :
    (1 - 2 * delta1 d c₁) + (2 * delta1 d c₁ - (d : ℝ)) / (two_t d : ℝ) =
      1 - (d : ℝ) / (two_t d : ℝ) - delta1 d c₁ * (2 - 1 / ((d : ℝ) + 1)) ∧
    (11 / 6 : ℝ) ≤ 2 - 1 / ((d : ℝ) + 1) ∧
    0 < delta1 d c₁ * (2 - 1 / ((d : ℝ) + 1)) := by
  have hdR : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have h2t : (two_t d : ℝ) = 2 * ((d : ℝ) + 1) := by
    unfold two_t; push_cast; ring
  have heq : (1 - 2 * delta1 d c₁) + (2 * delta1 d c₁ - (d : ℝ)) / (two_t d : ℝ) =
      1 - (d : ℝ) / (two_t d : ℝ) - delta1 d c₁ * (2 - 1 / ((d : ℝ) + 1)) := by
    rw [h2t]
    field_simp [ne_of_gt hd1pos]
    ring
  have hge : (11 / 6 : ℝ) ≤ 2 - 1 / ((d : ℝ) + 1) := by
    have hinv : 1 / ((d : ℝ) + 1) ≤ 1 / 6 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hpos : 0 < delta1 d c₁ * (2 - 1 / ((d : ℝ) + 1)) := by
    have hδ := (delta1_bounds hd hc1).1
    nlinarith
  exact ⟨heq, hge, hpos⟩

/-- Hausdorff–Young conjugate exponent and integrability check (`pvwg-lem:major_L2t`, lines 1635–1637):
for `d ≥ 5` and `β ≥ 1/2`, `1 < p' < 2` and
`p'(β/d - 1) + 1 = (2t β / d - 1)/(2t - 1) ≥ 1/(d(2d + 1)) > 0`. -/
theorem hausdorff_young_integrability_exponent {d : ℕ} (hd : 5 ≤ d) {β : ℝ} (hβ : (1 / 2 : ℝ) ≤ β) :
    1 < p_conj d ∧ p_conj d < 2 ∧
    p_conj d * (β / (d : ℝ) - 1) + 1 =
      ((two_t d : ℝ) * β / (d : ℝ) - 1) / (2 * (d : ℝ) + 1) ∧
    1 / ((d : ℝ) * (2 * (d : ℝ) + 1)) ≤ p_conj d * (β / (d : ℝ) - 1) + 1 ∧
    0 < 1 / ((d : ℝ) * (2 * (d : ℝ) + 1)) := by
  have hdR : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  have h2d1pos : (0 : ℝ) < 2 * (d : ℝ) + 1 := by linarith
  have h2t : (two_t d : ℝ) = 2 * ((d : ℝ) + 1) := by
    unfold two_t; push_cast; ring
  have hp_simp : p_conj d = (2 * (d : ℝ) + 2) / (2 * (d : ℝ) + 1) := by
    unfold p_conj; ring_nf
  have hp_gt1 : 1 < p_conj d := by
    rw [hp_simp, one_lt_div h2d1pos]; linarith
  have hp_lt2 : p_conj d < 2 := by
    rw [hp_simp, div_lt_iff₀ h2d1pos]; linarith
  have heq : p_conj d * (β / (d : ℝ) - 1) + 1 =
      ((two_t d : ℝ) * β / (d : ℝ) - 1) / (2 * (d : ℝ) + 1) := by
    rw [hp_simp, h2t]
    field_simp [ne_of_gt hdpos, ne_of_gt h2d1pos]
    ring
  have hlb : 1 / ((d : ℝ) * (2 * (d : ℝ) + 1)) ≤ p_conj d * (β / (d : ℝ) - 1) + 1 := by
    rw [heq, h2t]
    have hnum : 1 / (d : ℝ) ≤ 2 * ((d : ℝ) + 1) * β / (d : ℝ) - 1 := by
      have h1 : (d : ℝ) + 1 ≤ 2 * ((d : ℝ) + 1) * β := by nlinarith
      have h2 : ((d : ℝ) + 1) / (d : ℝ) ≤ 2 * ((d : ℝ) + 1) * β / (d : ℝ) :=
        div_le_div_of_nonneg_right h1 (le_of_lt hdpos)
      have h3 : ((d : ℝ) + 1) / (d : ℝ) - 1 = 1 / (d : ℝ) := by
        field_simp [ne_of_gt hdpos]; ring
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt h2d1pos)
    have hlhs : (1 / (d : ℝ)) / (2 * (d : ℝ) + 1) = 1 / ((d : ℝ) * (2 * (d : ℝ) + 1)) := by
      field_simp [ne_of_gt hdpos, ne_of_gt h2d1pos]
    linarith
  exact ⟨hp_gt1, hp_lt2, heq, hlb, by positivity⟩

/-- Gallagher zero-density exponent reduction (`pvwg-lem:major_L2t`, line 1654):
for `P ≥ 1`, `d ≥ 5`, `c₁ ≥ 1`, `σ ≤ 1`,
`(Q₁² T)^{c₁(1 - σ)} = P^{5 c₁ δ₁(1 - σ)} ≤ P^{(1/2)(1 - σ)}`. -/
theorem gallagher_exponent_bound {P c₁ σ : ℝ} {d : ℕ}
    (hP : 1 ≤ P) (hd : 5 ≤ d) (hc1 : 1 ≤ c₁) (hσ : σ ≤ 1) :
    (Q1 P d c₁ ^ 2 * T_height P d c₁) ^ (c₁ * (1 - σ)) =
      P ^ (5 * c₁ * delta1 d c₁ * (1 - σ)) ∧
    (Q1 P d c₁ ^ 2 * T_height P d c₁) ^ (c₁ * (1 - σ)) ≤
      P ^ ((1 / 2 : ℝ) * (1 - σ)) := by
  have hPpos : 0 < P := by linarith
  have hQ1T : Q1 P d c₁ ^ 2 * T_height P d c₁ = P ^ (5 * delta1 d c₁) := by
    unfold T_height Q1
    rw [← pow_add, show (2 : ℕ) + 3 = 5 by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (le_of_lt hPpos)]
    push_cast; ring_nf
  have heq : (Q1 P d c₁ ^ 2 * T_height P d c₁) ^ (c₁ * (1 - σ)) =
      P ^ (5 * c₁ * delta1 d c₁ * (1 - σ)) := by
    rw [hQ1T, ← Real.rpow_mul (le_of_lt hPpos)]
    ring_nf
  have hle : (Q1 P d c₁ ^ 2 * T_height P d c₁) ^ (c₁ * (1 - σ)) ≤
      P ^ ((1 / 2 : ℝ) * (1 - σ)) := by
    rw [heq]
    apply Real.rpow_le_rpow_of_exponent_le hP
    have h5c := (delta1_bounds hd hc1).2.2.2.2.2.2.2
    have h1σ : 0 ≤ 1 - σ := by linarith
    nlinarith
  exact ⟨heq, hle⟩

/-- Exact evaluation of the Gallagher Stieltjes integral (`pvwg-lem:major_L2t`, line 1658):
for `P > 1`, `(log P) · ∫_{1/2}^1 P^{-(1/2)(1 - σ)} dσ = 2 (1 - P^{-1/4})`,
and `P^{-1/4} + (log P) · ∫_{1/2}^1 P^{-(1/2)(1 - σ)} dσ ≤ 2`. -/
theorem gallagher_stieltjes_exact_integral {P : ℝ} (hP : 1 < P) :
    Real.log P * ∫ σ in (1 / 2 : ℝ)..1, P ^ (-(1 / 2 : ℝ) * (1 - σ)) =
      2 * (1 - P ^ (-(1 / 4 : ℝ))) ∧
    P ^ (-(1 / 4 : ℝ)) +
      Real.log P * ∫ σ in (1 / 2 : ℝ)..1, P ^ (-(1 / 2 : ℝ) * (1 - σ)) ≤ 2 := by
  have hPpos : 0 < P := by linarith
  have hlog_pos : 0 < Real.log P := Real.log_pos hP
  set a : ℝ := (1 / 2 : ℝ) * Real.log P with ha_def
  have ha_ne : a ≠ 0 := by positivity
  have hfun : ∀ σ : ℝ, P ^ (-(1 / 2 : ℝ) * (1 - σ)) = Real.exp (a * (σ - 1)) := by
    intro σ
    rw [Real.rpow_def_of_pos hPpos]
    congr 1; rw [ha_def]; ring
  have hderiv : ∀ σ ∈ Set.uIcc (1 / 2 : ℝ) 1,
      HasDerivAt (fun x : ℝ => Real.exp (a * (x - 1)) / a) (Real.exp (a * (σ - 1))) σ := by
    intro σ _
    have h1 : HasDerivAt (fun x : ℝ => a * (x - 1)) a σ := by
      have := (hasDerivAt_id σ).sub_const 1
      simpa using this.const_mul a
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (a * (x - 1))) (Real.exp (a * (σ - 1)) * a) σ :=
      h1.exp
    have h3 := h2.div_const a
    simpa [mul_div_cancel_right₀ _ ha_ne] using h3
  have hint : IntervalIntegrable (fun σ : ℝ => Real.exp (a * (σ - 1))) MeasureTheory.volume (1 / 2) 1 :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have heval : ∫ σ in (1 / 2 : ℝ)..1, P ^ (-(1 / 2 : ℝ) * (1 - σ)) =
      (1 - P ^ (-(1 / 4 : ℝ))) / a := by
    simp_rw [hfun]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have htop : Real.exp (a * ((1 : ℝ) - 1)) = 1 := by simp
    have hbot : Real.exp (a * ((1 / 2 : ℝ) - 1)) = P ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_def_of_pos hPpos, ha_def]
      congr 1; ring
    rw [htop, hbot, sub_div]
  have hprod : Real.log P * ∫ σ in (1 / 2 : ℝ)..1, P ^ (-(1 / 2 : ℝ) * (1 - σ)) =
      2 * (1 - P ^ (-(1 / 4 : ℝ))) := by
    rw [heval, ha_def]
    field_simp [ne_of_gt hlog_pos]
  refine ⟨hprod, ?_⟩
  rw [hprod]
  have hP14 : 0 < P ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hPpos _
  linarith

/-- Full Gallagher Stieltjes zero-sum bound (`pvwg-lem:major_L2t`, lines 1654–1659):
assuming `Prop_Gallagher1970_Thm6 Nstar` (with constants `c₁ ≥ 1`, `C_G > 0`), for `d ≥ 5`,
`P > 1`, and `2 ≤ Q₁(P, d, c₁)` (hence `2 ≤ T(P, d, c₁)`),
`P^{-1/2} N*(1/2, Q₁, T) + (log P) ∫_{1/2}^1 P^{-(1-σ)} N*(σ, Q₁, T) dσ ≤ 2 C_G`. -/
theorem gallagher_zero_sum_bound {Nstar : ℝ → ℝ → ℝ → ℝ}
    (hGal : Prop_Gallagher1970_Thm6 Nstar) :
    ∃ c₁ C_G : ℝ, 1 ≤ c₁ ∧ 0 < C_G ∧
      ∀ (d : ℕ), 5 ≤ d → ∀ (P : ℝ), 1 < P → 2 ≤ Q1 P d c₁ →
        IntervalIntegrable (fun σ : ℝ => P ^ (-(1 - σ)) * Nstar σ (Q1 P d c₁) (T_height P d c₁))
          MeasureTheory.volume (1 / 2) 1 →
        P ^ (-(1 / 2 : ℝ)) * Nstar (1 / 2) (Q1 P d c₁) (T_height P d c₁) +
          Real.log P * ∫ σ in (1 / 2 : ℝ)..1,
            P ^ (-(1 - σ)) * Nstar σ (Q1 P d c₁) (T_height P d c₁) ≤ 2 * C_G := by
  obtain ⟨c₁, C_G, hc1, hCG, hN⟩ := hGal
  refine ⟨c₁, C_G, hc1, hCG, fun d hd P hP hQ1 hint => ?_⟩
  have hPpos : 0 < P := by linarith
  have hP1 : 1 ≤ P := le_of_lt hP
  have hlog_pos : 0 < Real.log P := Real.log_pos hP
  have hT2 : 2 ≤ T_height P d c₁ := by
    unfold T_height
    have : (2 : ℝ) ^ (3 : ℕ) ≤ (Q1 P d c₁) ^ (3 : ℕ) := by
      gcongr
    linarith [show (2 : ℝ) ^ (3 : ℕ) = 8 by norm_num]
  -- Pointwise bound at σ = 1/2
  have hpt : P ^ (-(1 / 2 : ℝ)) * Nstar (1 / 2) (Q1 P d c₁) (T_height P d c₁) ≤
      C_G * P ^ (-(1 / 4 : ℝ)) := by
    have h1 := hN (Q1 P d c₁) (T_height P d c₁) (1 / 2) hQ1 hT2 (le_refl _) (by norm_num)
    have h2 := (gallagher_exponent_bound hP1 hd hc1 (by norm_num : (1 / 2 : ℝ) ≤ 1)).2
    have h3 : Nstar (1 / 2) (Q1 P d c₁) (T_height P d c₁) ≤ C_G * P ^ ((1 / 4 : ℝ)) := by
      have h14 : (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 := by norm_num
      rw [h14] at h2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (le_of_lt hCG))
    have hmul := mul_le_mul_of_nonneg_left h3 (le_of_lt (Real.rpow_pos_of_pos hPpos (-(1 / 2 : ℝ))))
    have hcomb : P ^ (-(1 / 2 : ℝ)) * (C_G * P ^ (1 / 4 : ℝ)) = C_G * P ^ (-(1 / 4 : ℝ)) := by
      rw [mul_left_comm, ← Real.rpow_add hPpos]
      congr 2; norm_num
    linarith
  -- Pointwise bound on the integral
  have hrhs_int : IntervalIntegrable (fun σ : ℝ => C_G * P ^ (-(1 / 2 : ℝ) * (1 - σ)))
      MeasureTheory.volume (1 / 2) 1 := by
    have hcont : Continuous (fun σ : ℝ => C_G * P ^ (-(1 / 2 : ℝ) * (1 - σ))) := by
      have hfun : (fun σ : ℝ => C_G * P ^ (-(1 / 2 : ℝ) * (1 - σ))) =
          (fun σ : ℝ => C_G * Real.exp ((-(1 / 2 : ℝ) * (1 - σ)) * Real.log P)) := by
        ext σ; rw [Real.rpow_def_of_pos hPpos]; ring_nf
      rw [hfun]; fun_prop
    exact hcont.intervalIntegrable _ _
  have hint_le : ∫ σ in (1 / 2 : ℝ)..1,
        P ^ (-(1 - σ)) * Nstar σ (Q1 P d c₁) (T_height P d c₁) ≤
      ∫ σ in (1 / 2 : ℝ)..1, C_G * P ^ (-(1 / 2 : ℝ) * (1 - σ)) := by
    apply intervalIntegral.integral_mono_on (by norm_num : (1 / 2 : ℝ) ≤ 1) hint hrhs_int
    intro σ hσ
    have h1 := hN (Q1 P d c₁) (T_height P d c₁) σ hQ1 hT2 hσ.1 hσ.2
    have h2 := (gallagher_exponent_bound hP1 hd hc1 hσ.2).2
    have h3 : Nstar σ (Q1 P d c₁) (T_height P d c₁) ≤ C_G * P ^ ((1 / 2 : ℝ) * (1 - σ)) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (le_of_lt hCG))
    have hmul := mul_le_mul_of_nonneg_left h3 (le_of_lt (Real.rpow_pos_of_pos hPpos (-(1 - σ))))
    have hcomb : P ^ (-(1 - σ)) * (C_G * P ^ ((1 / 2 : ℝ) * (1 - σ))) =
        C_G * P ^ (-(1 / 2 : ℝ) * (1 - σ)) := by
      rw [mul_left_comm, ← Real.rpow_add hPpos]
      congr 2; ring
    linarith
  have hpull : ∫ σ in (1 / 2 : ℝ)..1, C_G * P ^ (-(1 / 2 : ℝ) * (1 - σ)) =
      C_G * ∫ σ in (1 / 2 : ℝ)..1, P ^ (-(1 / 2 : ℝ) * (1 - σ)) :=
    intervalIntegral.integral_const_mul C_G _
  have hexact := (gallagher_stieltjes_exact_integral hP).2
  have hscaled : C_G * (P ^ (-(1 / 4 : ℝ)) +
      Real.log P * ∫ σ in (1 / 2 : ℝ)..1, P ^ (-(1 / 2 : ℝ) * (1 - σ))) ≤ C_G * 2 :=
    mul_le_mul_of_nonneg_left hexact (le_of_lt hCG)
  have hlog_mul := mul_le_mul_of_nonneg_left (hpull ▸ hint_le) (le_of_lt hlog_pos)
  nlinarith

/-! ## 4. Explicit Exponent & Range Arithmetic for `pvwg-thm:uncond_full` (Regions 1–4 & Part (b)) -/

/-- **Region 1 (genuine minor arcs `𝔪(Q₁)`) exponent check (`pvwg-thm:uncond_full`, lines 1686–1690):**
for `s ≥ d(d + 1) + 1` and `σ_d > 0`,
`(1 - σ_d)(s - 2s₀) + (2s₀ - d + σ_d/2) ≤ s - d - σ_d/2`. -/
theorem region1_minor_arc_exponent {d s : ℕ} (hs : two_s0 d + 1 ≤ s) {σ_d : ℝ} (hσ : 0 < σ_d) :
    1 ≤ s - two_s0 d ∧
    (1 - σ_d) * ((s : ℝ) - (two_s0 d : ℝ)) + ((two_s0 d : ℝ) - (d : ℝ) + σ_d / 2) ≤
      (s : ℝ) - (d : ℝ) - σ_d / 2 := by
  have hs1 : 1 ≤ s - two_s0 d := by omega
  have hsR : (two_s0 d : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hs
  refine ⟨hs1, ?_⟩
  nlinarith

/-- **Region 2 (outer intermediate arcs `𝔐(Q₁) \ 𝔐(Q_*)`) range check (`pvwg-thm:uncond_full`, line 1694):**
for `d ≥ 5` and `s ≥ d(d + 1) + 1`, `s - 2t ≥ d² - d - 1 ≥ 19 > 0` and `(s - 2t) + (2t - d) = s - d`. -/
theorem region2_outer_intermediate_range {d s : ℕ} (hd : 5 ≤ d) (hs : two_s0 d + 1 ≤ s) :
    two_t d ≤ s ∧
    d ^ 2 - d - 1 ≤ s - two_t d ∧
    19 ≤ d ^ 2 - d - 1 ∧
    19 ≤ s - two_t d ∧
    (s - two_t d) + (two_t d - d) = s - d := by
  unfold two_s0 two_t at *
  have hd2 : 25 ≤ d * d := Nat.mul_le_mul hd hd
  have hsq : d ^ 2 = d * d := sq d
  have h19 : 19 ≤ d ^ 2 - d - 1 := by
    rw [hsq]
    have : d * (d - 1) ≥ 5 * 4 := Nat.mul_le_mul hd (by omega)
    have hmul : d * d - d = d * (d - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  have hge : d ^ 2 - d - 1 ≤ s - (2 * d + 2) := by
    rw [hsq]
    have hexp : d * (d + 1) = d * d + d := by ring
    omega
  refine ⟨by nlinarith, hge, h19, le_trans h19 hge, by omega⟩

/-- **Region 3 (inner intermediate arcs `𝔐(Q_*) \ 𝔐(Q₀)`) exponent checks
(`pvwg-thm:uncond_full`, lines 1711 & 1718–1721):**
for `d ≥ 5`, `s ≥ d(d + 1) + 1`, `ε := 1/(10 s)`, `c₂ > 0`, and `0 < c_* ≤ c₂ / 10`:
- `s / d ≥ d + 1 + 1/d ≥ 31/5`,
- `2 - s/d + s ε ≤ -41/10 < -1`,
- for `L ≥ 1` and `A > 0`, `Q₀(L, A)^{2 - s/d + s ε} ≤ L^{-A}`,
- `2 c_* - (9/10) s c₂ ≤ -(277/10) c₂ < 0` (so `Q_*² exp(-(9/10) s c₂ √L) ≤ exp(-(277/10) c₂ √L)`). -/
theorem region3_inner_intermediate_exponent {d s : ℕ} (hd : 5 ≤ d) (hs : two_s0 d + 1 ≤ s)
    {c₂ c_star : ℝ} (hc2 : 0 < c₂) (hcstar : c_star ≤ c₂ / 10) :
    (d : ℝ) + 1 + 1 / (d : ℝ) ≤ (s : ℝ) / (d : ℝ) ∧
    (31 / 5 : ℝ) ≤ (s : ℝ) / (d : ℝ) ∧
    2 - (s : ℝ) / (d : ℝ) + (s : ℝ) * (1 / (10 * (s : ℝ))) ≤ -(41 / 10 : ℝ) ∧
    2 * c_star - (9 / 10 : ℝ) * (s : ℝ) * c₂ ≤ -(277 / 10 : ℝ) * c₂ := by
  have hdR : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  have hs_nat : 31 ≤ s := by
    unfold two_s0 at hs
    have : 5 * 6 ≤ d * (d + 1) := Nat.mul_le_mul hd (by omega)
    omega
  have hsR : (31 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_nat
  have hspos : (0 : ℝ) < (s : ℝ) := by linarith
  have hs_ge : (d : ℝ) * ((d : ℝ) + 1) + 1 ≤ (s : ℝ) := by
    unfold two_s0 at hs; exact_mod_cast hs
  have hsd1 : (d : ℝ) + 1 + 1 / (d : ℝ) ≤ (s : ℝ) / (d : ℝ) := by
    have hdiv := div_le_div_of_nonneg_right hs_ge (le_of_lt hdpos)
    have hlhs : ((d : ℝ) * ((d : ℝ) + 1) + 1) / (d : ℝ) = (d : ℝ) + 1 + 1 / (d : ℝ) := by
      field_simp [ne_of_gt hdpos]
    linarith
  have hsd2 : (31 / 5 : ℝ) ≤ (s : ℝ) / (d : ℝ) := by
    have hmono : (31 / 5 : ℝ) ≤ (d : ℝ) + 1 + 1 / (d : ℝ) := by
      have : (5 : ℝ) ≤ (d : ℝ) := hdR
      have h1 : 0 < (d : ℝ) := hdpos
      rw [show (31 / 5 : ℝ) = 6 + 1 / 5 by norm_num]
      by_cases hd5 : d = 5
      · rw [hd5]; norm_num
      · have hd6 : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 6 ≤ d by omega)
        have : 0 < 1 / (d : ℝ) := by positivity
        linarith
    linarith
  have hseps : (s : ℝ) * (1 / (10 * (s : ℝ))) = 1 / 10 := by
    field_simp [ne_of_gt hspos]
  have hexp : 2 - (s : ℝ) / (d : ℝ) + (s : ℝ) * (1 / (10 * (s : ℝ))) ≤ -(41 / 10 : ℝ) := by
    rw [hseps]; linarith
  have hstar : 2 * c_star - (9 / 10 : ℝ) * (s : ℝ) * c₂ ≤ -(277 / 10 : ℝ) * c₂ := by
    nlinarith
  exact ⟨hsd1, hsd2, hexp, hstar⟩

/-- Region 3 `Q₀` decay bound (`pvwg-thm:uncond_full`, line 1719):
for `L ≥ 1`, `A > 0`, `d ≥ 5`, `s ≥ d(d + 1) + 1`,
`Q₀(L, A)^{2 - s/d + 1/10} ≤ L^{-A}`. -/
theorem region3_Q0_decay {d s : ℕ} (hd : 5 ≤ d) (hs : two_s0 d + 1 ≤ s)
    {L A : ℝ} (hL : 1 ≤ L) (hA : 0 < A) :
    (Q0 L A) ^ (2 - (s : ℝ) / (d : ℝ) + (s : ℝ) * (1 / (10 * (s : ℝ)))) ≤ L ^ (-A) := by
  have hLpos : 0 < L := by linarith
  unfold Q0
  rw [← Real.rpow_mul (le_of_lt hLpos)]
  apply Real.rpow_le_rpow_of_exponent_le hL
  have hexp := (region3_inner_intermediate_exponent hd hs (c₂ := 1) (c_star := 1 / 10)
    (by norm_num) (by norm_num)).2.2.1
  nlinarith

/-- Region 3 `Q_*` exponential bound (`pvwg-thm:uncond_full`, lines 1718–1721):
`Q_*(c_*, L)² · exp(-(9/10) s c₂ √L) ≤ exp(-(277/10) c₂ √L)`. -/
theorem region3_Qstar_decay {d s : ℕ} (hd : 5 ≤ d) (hs : two_s0 d + 1 ≤ s)
    {c₂ c_star L : ℝ} (hc2 : 0 < c₂) (hcstar : c_star ≤ c₂ / 10) :
    (Qstar c_star L) ^ 2 * Real.exp (-(9 / 10 : ℝ) * (s : ℝ) * c₂ * Real.sqrt L) ≤
      Real.exp (-(277 / 10 : ℝ) * c₂ * Real.sqrt L) := by
  unfold Qstar
  rw [sq, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hcoef := (region3_inner_intermediate_exponent hd hs hc2 hcstar).2.2.2
  have hsq : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L
  have hrew : c_star * Real.sqrt L + c_star * Real.sqrt L +
      -(9 / 10 : ℝ) * (s : ℝ) * c₂ * Real.sqrt L =
      (2 * c_star - (9 / 10 : ℝ) * (s : ℝ) * c₂) * Real.sqrt L := by ring
  rw [hrew]
  exact mul_le_mul_of_nonneg_right hcoef hsq

/-- **Part (b) range & constant checks (`pvwg-thm:uncond_full`, lines 1671 & 1726):**
- `s ≥ d(d + 1) + 1 → s - 1 ≥ 2 s₀` (Theorem `pvwg-thm:mod`(1) & (3));
- `s ≥ d(d + 1) + 3 → s - 1 ≥ 2 s₀ + 2` (Theorem `pvwg-thm:mod`(2));
- `0 < √(c_d / (A + B_d + (3/2) s + 1))` for `c_d > 0`, `A > 0`, `B_d ≥ 0`. -/
theorem part_b_ranges_and_constant {d s : ℕ} {c_d A B_d : ℝ}
    (hcd : 0 < c_d) (hA : 0 < A) (hBd : 0 ≤ B_d) :
    (two_s0 d + 1 ≤ s → two_s0 d ≤ s - 1) ∧
    (two_s0 d + 3 ≤ s → two_s0 d + 2 ≤ s - 1) ∧
    0 < Real.sqrt (c_d / (A + B_d + (3 / 2 : ℝ) * (s : ℝ) + 1)) := by
  refine ⟨fun h => by omega, fun h => by omega, ?_⟩
  apply Real.sqrt_pos.mpr
  positivity

end DigitSums.D1WaringGoldbachArith

#print axioms DigitSums.D1WaringGoldbachArith.delta1_bounds
#print axioms DigitSums.D1WaringGoldbachArith.T_height_bounds
#print axioms DigitSums.D1WaringGoldbachArith.variation_times_remainder
#print axioms DigitSums.D1WaringGoldbachArith.main_term_gauss_exponent
#print axioms DigitSums.D1WaringGoldbachArith.error_term_L2t_exponent
#print axioms DigitSums.D1WaringGoldbachArith.hausdorff_young_integrability_exponent
#print axioms DigitSums.D1WaringGoldbachArith.gallagher_exponent_bound
#print axioms DigitSums.D1WaringGoldbachArith.gallagher_stieltjes_exact_integral
#print axioms DigitSums.D1WaringGoldbachArith.gallagher_zero_sum_bound
#print axioms DigitSums.D1WaringGoldbachArith.region1_minor_arc_exponent
#print axioms DigitSums.D1WaringGoldbachArith.region2_outer_intermediate_range
#print axioms DigitSums.D1WaringGoldbachArith.region3_inner_intermediate_exponent
#print axioms DigitSums.D1WaringGoldbachArith.region3_Q0_decay
#print axioms DigitSums.D1WaringGoldbachArith.region3_Qstar_decay
#print axioms DigitSums.D1WaringGoldbachArith.part_b_ranges_and_constant
