import Mathlib
import DigitSums.ErdosTuran
import DigitSums.ClassicalIneq
import DigitSums.D11Coupled
import DigitSums.D11Params

/-!
# D11 (level 1/2 paper), §3: the exceptional set across quadrants, as finite sums

Paper: `papers/D11-level-half/level_half.tex`, §3 "The Exceptional Set Across Quadrants"
(Lemmas `lem:quadA`, `lem:quadB`, `lem:quadC`, Proposition `prop:k2_universal`, first bullet) and
§5 (Lemma `lem:j0_equi`, the elementary parts of Lemma `lem:torus_2d`). Work package W7a.

Every statement is a finite inequality with explicit constants, for every base `g` (composite
allowed). The analytic inputs are the Lean-checked theorems
`DigitSums.ErdosTuran.erdos_turan_closed_upper` (Erdős–Turán, constants `8` and `2`) and the
counting tools of `DigitSums.D11` (`card_nearInt_le`, `card_le_of_diam`, `carry_bad_count`).
No published theorem is taken as a hypothesis. Where an exponential-sum estimate of the paper is
not proved here, it enters as an explicit numerical hypothesis on a finite sum, and the docstring
says so.

Main results:
* `et_nearInt_count`, `et_nearInt_uniform`, `et_finset_uniform`: the Erdős–Turán template used in
  every regime (R2), (R3): `#{n : ‖x_n‖ ≤ Δ} ≤ N(2Δ + 8/(H+1) + 2W(1 + log H))` when every Weyl
  sum with `1 ≤ h ≤ H` is at most `W N`.
* (R1) of Lemmas quadA–quadC: `R1_empty`, `R1_empty_B` (true for `M₁' ≥ 2`) and
  `R1_fails_M1_one` (the statement as printed fails for `M₁' = 1`; harmless).
* Lemma quadB (R2): `quadB_weyl_bound` (Weyl differencing through `ClassicalIneq.vdc_step`) and
  `quadB_R2_explicit` (bad fraction `≤ X^{-5δ}(10 + 4√(2 + log M)(1 + log H))`).
* Lemma quadC (R2): `quadC_weyl_bound`, `quadC_R2_count`, `quadC_R2_explicit` (bad fraction
  `≤ X^{-5δ}(10 + 4(2 + log M)(1 + log H))`), for a fixed `d₁`.
* The direct `(n, Y)` counts: `quadB_R3_count` (Lemma quadB (R3)), `quadA_R4_count`
  (Lemma quadA (R4) and Lemma quadC (R3), on pairs `(d₁, Y)`).
* `k2_ET_bullet`, `k2_ET_bullet_final`, `k2_quadA_explicit`: Proposition `prop:k2_universal`,
  first bullet (count `≤ 11 γ₀ L_ℓ`), the last one combined with `D11Params.k2_ET_margins`.
* `j0_equi_count`: Lemma `lem:j0_equi`, the count over `U`.
* Tools: `norm_geom_vmin` (geometric series), `sum_vmin_linear` (linear residue sum
  `Σ min(Y, 1/(2‖b n/M‖)) ≤ (N/M + 1)(Y + M(1 + log M))`), `gcd_reduce`.

Not covered: Lemma quadA (R2) (Cauchy–Schwarz on `Y` and the `(u, v)` differencing) and (R3)
(the crossing sum); the coprimality conditions `gcd(·, g) = 1` on the `d`'s in the Weyl sums
(the paper's Möbius inversion over `e | g`); the union bound over `(j, S, m', h')` giving
eq:E_all; Lemma `lem:torus_2d`.
-/

namespace DigitSums
namespace D11Quadrants

open Finset
open DigitSums.ErdosTuran DigitSums.D11

/-! ## Part 0. The Erdős–Turán template -/

/-- If `‖y‖ ≤ Δ` then `{y + Δ} ≤ 2Δ`: the closed arc `[-Δ, Δ]` is the arc of length `2Δ` starting
at `-Δ`. -/
lemma fract_le_of_nearInt {Δ y : ℝ} (h : nearInt Δ y) : Int.fract (y - -Δ) ≤ 2 * Δ := by
  obtain ⟨n, hn⟩ := h
  rw [abs_le] at hn
  have h1 : (n : ℝ) ≤ y - -Δ := by linarith
  have h2 : n ≤ ⌊y - -Δ⌋ := Int.le_floor.mpr h1
  have h3 : (n : ℝ) ≤ (⌊y - -Δ⌋ : ℝ) := by exact_mod_cast h2
  rw [← Int.self_sub_floor]; linarith

lemma nearInt_neg {Δ y : ℝ} : nearInt Δ (-y) ↔ nearInt Δ y := by
  constructor
  · rintro ⟨n, hn⟩; exact ⟨-n, by rw [← abs_neg]; push_cast; convert hn using 2; ring⟩
  · rintro ⟨n, hn⟩; exact ⟨-n, by rw [← abs_neg]; push_cast; convert hn using 2; ring⟩

open scoped Classical in
/-- **Erdős–Turán template** for the exceptional sets `ℰ = {‖x_n‖ ≤ Δ}` of §3 (used in
Lemmas quadA (R2), (R3), quadB (R2), quadC (R2), with `Δ = Δ_A` or `Δ_B` and cutoff
`H = H_ℰ = X^{5δ}`): for any finite family of reals, `Δ ≥ 0` and `H ≥ 0`,
`#{n : ‖x_n‖ ≤ Δ} ≤ 2ΔN + 8N/(H+1) + 2 Σ_{h=1}^{H} |Σ_n e(h x_n)|/h`.
This is `erdos_turan_closed_upper` applied to the closed arc `[-Δ, Δ]`.
The paper writes `≪ Δ + H⁻¹ + Σ (1/h)|𝒲(h)|`; here the constants are explicit. -/
theorem et_nearInt_count {ι : Type*} [Fintype ι] (x : ι → ℝ) (Δ : ℝ) (hΔ : 0 ≤ Δ) (H : ℕ) :
    ((univ.filter fun n => nearInt Δ (x n)).card : ℝ) ≤
      2 * Δ * Fintype.card ι + 8 * Fintype.card ι / (H + 1) +
        2 * ∑ h ∈ Icc 1 H, ‖∑ n, e (h * x n)‖ / h := by
  have hsub : (univ.filter fun n => nearInt Δ (x n)) ⊆
      univ.filter fun n => Int.fract (x n - -Δ) ≤ 2 * Δ := by
    intro n; simp only [mem_filter, mem_univ, true_and]; exact fract_le_of_nearInt
  have h1 := erdos_turan_closed_upper x (-Δ) (2 * Δ) (by linarith) H
  have h2 : ((univ.filter fun n => nearInt Δ (x n)).card : ℝ) ≤
      ((univ.filter fun n => Int.fract (x n - -Δ) ≤ 2 * Δ).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  linarith

/-- `Σ_{h=1}^{H} c/h ≤ c(1 + log H)` for `c ≥ 0`. -/
lemma sum_const_div_le (H : ℕ) (hH : 1 ≤ H) (c : ℝ) (hc : 0 ≤ c) :
    ∑ h ∈ Icc 1 H, c / (h : ℝ) ≤ c * (1 + Real.log H) := by
  have := sum_inv_le_one_add_log H hH
  calc ∑ h ∈ Icc 1 H, c / (h : ℝ) = c * ∑ h ∈ Icc 1 H, (1 : ℝ) / h := by
        rw [mul_sum]; refine sum_congr rfl fun h _ => by ring
    _ ≤ c * (1 + Real.log H) := mul_le_mul_of_nonneg_left this hc

open scoped Classical in
/-- **Erdős–Turán template, uniform form** (the shape of every (R2)/(R3) conclusion in
Lemmas quadA–quadC): if `|Σ_n e(h x_n)| ≤ W N` for every `1 ≤ h ≤ H`, then
`#{n : ‖x_n‖ ≤ Δ} ≤ N (2Δ + 8/(H+1) + 2W(1 + log H))`.
Paper: "Erdős–Turán gives `≪_g Δ_A + H_ℰ^{-1} + (log X) max|𝒲|`" (l.226), with explicit
constants `2`, `8`, `2(1 + log H)`. -/
theorem et_nearInt_uniform {ι : Type*} [Fintype ι] (x : ι → ℝ) (Δ : ℝ) (hΔ : 0 ≤ Δ) (H : ℕ)
    (hH : 1 ≤ H) (W : ℝ) (hW0 : 0 ≤ W)
    (hW : ∀ h ∈ Icc 1 H, ‖∑ n, e (h * x n)‖ ≤ W * Fintype.card ι) :
    ((univ.filter fun n => nearInt Δ (x n)).card : ℝ) ≤
      Fintype.card ι * (2 * Δ + 8 / (H + 1) + 2 * W * (1 + Real.log H)) := by
  have h1 := et_nearInt_count x Δ hΔ H
  set N : ℝ := (Fintype.card ι : ℝ)
  have h2 : ∑ h ∈ Icc 1 H, ‖∑ n, e (h * x n)‖ / h ≤ ∑ h ∈ Icc 1 H, (W * N) / (h : ℝ) := by
    refine sum_le_sum fun h hh => ?_
    have hp : (0 : ℝ) < h := by rw [mem_Icc] at hh; exact_mod_cast hh.1
    exact div_le_div_of_nonneg_right (hW h hh) hp.le
  have h3 := sum_const_div_le H hH (W * N) (by positivity)
  have : N * (2 * Δ + 8 / (H + 1) + 2 * W * (1 + Real.log H)) =
      2 * Δ * N + 8 * N / (H + 1) + 2 * (W * N * (1 + Real.log H)) := by ring
  rw [this]; linarith

/-! ## Part 1. Regime (R1) of Lemmas quadA, quadB, quadC -/

/-- **Regime (R1)**, Lemmas `lem:quadA`(R1), `lem:quadB`(R1), `lem:quadC`(R1): if `M ≥ 2`,
`gcd(a, M) = 1` and `Δ < 1/M`, then `‖a/M‖ > Δ`.
Paper (l.215): "Since `gcd(A d₁² d̃₂ d̃₂', M₁') = 1`, the distance to `ℤ` is `≥ (M₁')^{-1} ≥ 2Δ_A`".
The hypothesis `M ≥ 2` is needed: see `R1_fails_M1_one`. -/
theorem R1_not_near (a M : ℤ) (hM : 2 ≤ M) (hcop : IsCoprime a M) (Δ : ℝ)
    (hΔ : Δ < 1 / (M : ℝ)) : ¬ nearInt Δ ((a : ℝ) / M) := by
  rintro ⟨n, hn⟩
  have hMr : (0 : ℝ) < M := by exact_mod_cast (show (0 : ℤ) < M by omega)
  have h1 : |((a - n * M : ℤ) : ℝ)| < 1 := by
    have : ((a - n * M : ℤ) : ℝ) = M * ((a : ℝ) / M - n) := by push_cast; field_simp
    rw [this, abs_mul, abs_of_pos hMr]
    calc (M : ℝ) * |(a : ℝ) / M - n| ≤ M * Δ := mul_le_mul_of_nonneg_left hn hMr.le
      _ < M * (1 / M) := mul_lt_mul_of_pos_left hΔ hMr
      _ = 1 := by field_simp
  have h2 : a - n * M = 0 := by
    have : |a - n * M| < 1 := by exact_mod_cast h1
    rw [abs_lt] at this; omega
  have h3 : a = n * M := by linarith
  rw [h3] at hcop
  have : IsUnit M := (IsCoprime.of_mul_left_right hcop).isUnit_of_dvd' (dvd_refl M) (dvd_refl M)
  rw [Int.isUnit_iff] at this; omega

open scoped Classical in
/-- **Lemma quadA (R1) / quadC (R1)** as a statement about the exceptional set: for a set `𝒟` of
triples `(d₁, d̃₂, d̃₂')` all prime to `M₁'`, with `gcd(A, M₁') = 1`, `M₁' ≥ 2` and
`Δ < 1/M₁'` (the paper: `M₁' ≤ X^{59δ}/2`, `Δ_A = X^{-59δ}`), the set
`ℰ = {‖A d₁² d̃₂ d̃₂'/M₁'‖ ≤ Δ}` is empty. In the paper the coprimality of the `d`'s with `M₁'`
holds because they are prime to `g` and `M₁' | g^∞`. -/
theorem R1_empty (𝒟 : Finset (ℤ × ℤ × ℤ)) (A M : ℤ) (hM : 2 ≤ M) (hA : IsCoprime A M)
    (h𝒟 : ∀ x ∈ 𝒟, IsCoprime x.1 M ∧ IsCoprime x.2.1 M ∧ IsCoprime x.2.2 M) (Δ : ℝ)
    (hΔ : Δ < 1 / (M : ℝ)) :
    𝒟.filter (fun x => nearInt Δ (((A * x.1 ^ 2 * x.2.1 * x.2.2 : ℤ) : ℝ) / M)) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro x hx
  obtain ⟨h1, h2, h3⟩ := h𝒟 x hx
  exact R1_not_near _ M hM (((hA.mul_left (h1.pow_left)).mul_left h2).mul_left h3) Δ hΔ

/-- Quadrant B version of (R1): `ℰ_A^B = {d : ‖A d²/M₁'‖ ≤ Δ_B}` is empty when `M₁' ≥ 2`,
`Δ_B < 1/M₁'`. -/
theorem R1_empty_B (𝒟 : Finset ℤ) (A M : ℤ) (hM : 2 ≤ M) (hA : IsCoprime A M)
    (h𝒟 : ∀ d ∈ 𝒟, IsCoprime d M) (Δ : ℝ) (hΔ : Δ < 1 / (M : ℝ)) :
    ∀ d ∈ 𝒟, ¬ nearInt Δ (((A * d ^ 2 : ℤ) : ℝ) / M) := fun d hd =>
  R1_not_near _ M hM (hA.mul_left (h𝒟 d hd).pow_left) Δ hΔ

/-- **Paper slip (minor, harmless).** Lemmas quadA, quadB, quadC (R1) are stated for every
`g`-smooth `M₁' ∈ [1, X^{59δ}/2]` (resp. `[1, X^{36δ}/2]`), including `M₁' = 1`. For `M₁' = 1`
every element is exceptional: `‖A d₁² d̃₂ d̃₂'/1‖ = 0 ≤ Δ`. So "(R1): `ℰ = ∅`" fails at
`M₁' = 1` (whenever `𝒟 ≠ ∅`). In every use (Prop. `prop:k2_universal`)
`M₁' ≥ M₁/h' ≥ g^{b_j - 3W - 2ρ} > 1`, so nothing downstream is affected. -/
theorem R1_fails_M1_one (A : ℤ) (x : ℤ × ℤ × ℤ) (Δ : ℝ) (hΔ : 0 ≤ Δ) :
    nearInt Δ (((A * x.1 ^ 2 * x.2.1 * x.2.2 : ℤ) : ℝ) / ((1 : ℤ) : ℝ)) :=
  ⟨A * x.1 ^ 2 * x.2.1 * x.2.2, by simp [hΔ]⟩

/-! ## Part 2. Proposition `prop:k2_universal`, first bullet (Erdős–Turán on the progression) -/

open scoped Classical in
/-- **Proposition `prop:k2_universal`, first bullet** (Quadrants A, B, C with
`M₁ ≤ g^{3W} q d₁ g₀`), with explicit constants.
For the progression `t ↦ tξ + β` (`0 ≤ t < L`; the paper's `1 ≤ t₂ ≤ L_ℓ` is the shift
`β ↦ β + ξ`), if the tuple is outside `ℰ_all`, i.e. `‖hξ‖ > Δ` for every `1 ≤ h ≤ H`, then
`#{t : ‖tξ + β‖ ≤ γ} ≤ 2γL + 8L/(H+1) + (1 + log H)/Δ`.
Here `ξ = m' q d₁ g₀ / M₁` and `‖hξ‖ = ‖A d₁² d̃₂ d̃₂'/M₁'‖` (`k2_frequency_identity`), so
"outside `ℰ_all`" is exactly the hypothesis `hgood`. The paper writes
`≪ L_ℓ γ₀ + Δ^{-1} log X`. Proof: `et_nearInt_count` plus the geometric-series bound
`|Σ_{t<L} e(thξ)| ≤ 1/(2‖hξ‖)`. -/
theorem k2_ET_bullet (L : ℕ) (ξ β γ Δ : ℝ) (hγ : 0 ≤ γ) (H : ℕ) (hH : 1 ≤ H) (hΔ : 0 < Δ)
    (hgood : ∀ h ∈ Icc 1 H, Δ < |(h : ℝ) * ξ - round ((h : ℝ) * ξ)|) :
    ((univ.filter fun t : Fin L => nearInt γ ((t : ℝ) * ξ + β)).card : ℝ) ≤
      2 * γ * L + 8 * L / (H + 1) + (1 + Real.log H) / Δ := by
  have h1 := et_nearInt_count (fun t : Fin L => (t : ℝ) * ξ + β) γ hγ H
  simp only [Fintype.card_fin] at h1
  have h2 : ∀ h ∈ Icc 1 H, ‖∑ t : Fin L, e (h * ((t : ℝ) * ξ + β))‖ / h ≤
      (1 / (2 * Δ)) / (h : ℝ) := by
    intro h hh
    have hpos : (0 : ℝ) < h := by rw [Finset.mem_Icc] at hh; exact_mod_cast hh.1
    set θ := (h : ℝ) * ξ - round ((h : ℝ) * ξ) with hθ
    have hgd : Δ < |θ| := hgood h hh
    have hθ0 : θ ≠ 0 := by intro h0; rw [h0, abs_zero] at hgd; linarith
    have hθle : |θ| ≤ 1 / 2 := abs_sub_round _
    have hsum : ∑ t : Fin L, e (h * ((t : ℝ) * ξ + β)) =
        e (h * β) * ∑ t ∈ range L, e (t * θ) := by
      rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => e (h * ((t : ℝ) * ξ + β))), Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← e_add, show (h : ℝ) * β + t * θ = (h * ((t : ℝ) * ξ + β)) +
        ((-(t * round ((h : ℝ) * ξ)) : ℤ) : ℝ) by rw [hθ]; push_cast; ring, e_add_int]
    rw [hsum, norm_mul, norm_e, one_mul]
    apply div_le_div_of_nonneg_right _ hpos.le
    calc ‖∑ t ∈ range L, e (t * θ)‖ ≤ 1 / (2 * |θ|) := norm_geom_le' hθle hθ0 L
      _ ≤ 1 / (2 * Δ) := by gcongr
  have h3 := sum_le_sum h2
  have h4 := sum_const_div_le H hH (1 / (2 * Δ)) (by positivity)
  have h5 : 2 * ((1 / (2 * Δ)) * (1 + Real.log H)) = (1 + Real.log H) / Δ := by
    field_simp
  linarith

/-- The frequency identity behind "outside `ℰ_all`" (l.203): with `q = g₀ d₁ d̃₂ d̃₂'`,
`h' = G h'₀`, `M₁ = G M₁'`, the step `ξ = m' q d₁ g₀ / M₁` satisfies
`h' ξ = (h'₀ m' g₀²) d₁² d̃₂ d̃₂' / M₁' = A d₁² d̃₂ d̃₂'/M₁'`. -/
theorem k2_frequency_identity (h₀ G m' g₀ d₁ e₂ e₂' M₁' : ℝ) (hG : G ≠ 0) (hM : M₁' ≠ 0) :
    (G * h₀) * (m' * (g₀ * d₁ * e₂ * e₂') * d₁ * g₀ / (G * M₁')) =
      (h₀ * m' * g₀ ^ 2) * d₁ ^ 2 * e₂ * e₂' / M₁' := by
  field_simp

open scoped Classical in
/-- **Proposition `prop:k2_universal`, first bullet, conclusion `≪ L_ℓ γ₀`** with the constant
`11`: under `k2_ET_bullet`'s hypotheses, if `1/(H+1) ≤ γ` (the paper: `H_ET = g^{W-2ρ}`,
`γ₀ = g^{-W+2ρ}`) and `1 + log H ≤ γ L Δ` (the paper's margin `L_ℓΔ ≥ X^{2δ} ≫ g^W log X`), then
the count is `≤ 11 γ L`. -/
theorem k2_ET_bullet_final (L : ℕ) (ξ β γ Δ : ℝ) (hγ : 0 ≤ γ) (H : ℕ) (hH : 1 ≤ H) (hΔ : 0 < Δ)
    (hgood : ∀ h ∈ Icc 1 H, Δ < |(h : ℝ) * ξ - round ((h : ℝ) * ξ)|)
    (hHγ : 1 ≤ γ * (H + 1)) (hLΔ : 1 + Real.log H ≤ γ * L * Δ) :
    ((univ.filter fun t : Fin L => nearInt γ ((t : ℝ) * ξ + β)).card : ℝ) ≤ 11 * γ * L := by
  have h1 := k2_ET_bullet L ξ β γ Δ hγ H hH hΔ hgood
  have hH1 : (0 : ℝ) < H + 1 := by positivity
  have hL0 : (0 : ℝ) ≤ L := by positivity
  have h2 : 8 * (L : ℝ) / (H + 1) ≤ 8 * γ * L := by
    rw [div_le_iff₀ hH1]; nlinarith
  have h3 : (1 + Real.log H) / Δ ≤ γ * L := by
    rw [div_le_iff₀ hΔ]; linarith
  linarith

/-- Real form of the D11Params margin `k2_ET_margins` (Quadrant A): for `X ≥ 1`,
`X^{w + 0.0001δ} ≤ X^{k - a₁ - b} X^{-59δ}`, i.e. `L_ℓ Δ_A ≥ g^W X^{0.0001δ}` when
`L_ℓ ≥ X^{k - a₁ - b}`, `g^W = X^w`. -/
theorem k2_margin_quadA {X δ m k a₁ a₂ b w : ℝ} (hX : 1 ≤ X) (hbox : D11Params.Box δ m k)
    (ha₁ : a₁ ≤ D11Params.eD1 δ m) (hb : b ≤ 0.0005 * δ) (hw : w ≤ δ) (ha₂ : 24 * δ ≤ a₂) :
    X ^ (w + 0.0001 * δ) ≤ X ^ (k - a₁ - b) * X ^ (-59 * δ) := by
  have hX0 : 0 < X := by linarith
  rw [← Real.rpow_add hX0]
  have := (D11Params.k2_ET_margins hbox ha₁ hb hw).1 ha₂
  exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)

open scoped Classical in
/-- **Proposition `prop:k2_universal`, first bullet, Quadrant A, combined with the exponent
bookkeeping of D11Params.** Let `X ≥ 1`, an admissible box (`Box δ m k`), a dyadic box
`(D₁', D₂')` in Quadrant A (`a₂ ≥ 24δ`, exponents `a₁ = log_X D₁'`, `b = log_X g₀ ≤ 0.0005δ`),
`L ≥ X^{k - a₁ - b}` (`L_ℓ = K/(D₁'g₀)`), `γ ≥ X^{-w}` (`γ₀^{-1} ≤ g^W = X^w`, `w ≤ δ`),
`1/(H+1) ≤ γ`, and `1 + log H ≤ X^{0.0001δ}` (the paper's standing `log X ≤ X^{10^{-4}δ}`).
For a tuple outside `ℰ_all` (`‖hξ‖ > Δ_A = X^{-59δ}` for `1 ≤ h ≤ H`):
`#{t < L : ‖tξ + β‖ ≤ γ} ≤ 11 γ L`. -/
theorem k2_quadA_explicit (L : ℕ) (ξ β γ : ℝ) (H : ℕ) (hH : 1 ≤ H)
    {X δ m k a₁ a₂ b w : ℝ} (hX : 1 ≤ X) (hbox : D11Params.Box δ m k)
    (ha₁ : a₁ ≤ D11Params.eD1 δ m) (hb : b ≤ 0.0005 * δ) (hw : w ≤ δ) (ha₂ : 24 * δ ≤ a₂)
    (hγw : X ^ (-w) ≤ γ) (hL : X ^ (k - a₁ - b) ≤ L) (hlog : 1 + Real.log H ≤ X ^ (0.0001 * δ))
    (hHγ : 1 ≤ γ * (H + 1))
    (hgood : ∀ h ∈ Icc 1 H, X ^ (-59 * δ) < |(h : ℝ) * ξ - round ((h : ℝ) * ξ)|) :
    ((univ.filter fun t : Fin L => nearInt γ ((t : ℝ) * ξ + β)).card : ℝ) ≤ 11 * γ * L := by
  have hX0 : 0 < X := by linarith
  have hm := k2_margin_quadA hX hbox ha₁ hb hw ha₂
  have hγ0 : 0 < γ := lt_of_lt_of_le (Real.rpow_pos_of_pos hX0 _) hγw
  refine k2_ET_bullet_final L ξ β γ _ hγ0.le H hH (Real.rpow_pos_of_pos hX0 _) hgood hHγ ?_
  -- γ L Δ ≥ X^{-w} X^{k-a₁-b} X^{-59δ} ≥ X^{-w} X^{w + 0.0001δ} = X^{0.0001δ}
  have e1 : X ^ (-w) * X ^ (w + 0.0001 * δ) = X ^ (0.0001 * δ) := by
    rw [← Real.rpow_add hX0]; ring_nf
  have hΔ0 : 0 < X ^ (-59 * δ) := Real.rpow_pos_of_pos hX0 _
  have hxw : 0 < X ^ (-w) := Real.rpow_pos_of_pos hX0 _
  calc 1 + Real.log H ≤ X ^ (0.0001 * δ) := hlog
    _ = X ^ (-w) * X ^ (w + 0.0001 * δ) := e1.symm
    _ ≤ X ^ (-w) * (X ^ (k - a₁ - b) * X ^ (-59 * δ)) := by gcongr
    _ ≤ γ * (L * X ^ (-59 * δ)) := by
        apply mul_le_mul hγw _ (by positivity) hγ0.le
        exact mul_le_mul_of_nonneg_right hL hΔ0.le
    _ = γ * L * X ^ (-59 * δ) := by ring

/-! ## Part 3. Lemma `lem:j0_equi`: the count over `U = ξ₁` -/

open scoped Classical in
/-- **Lemma `lem:j0_equi`, the count over `U`** (l.434), with explicit constants.
Let `S` be a set of integers `U` of diameter `≤ ℓ` (the paper: `U = ξ₁ = q k₁ ∈ [QK, 16QK]`),
`N = g^{9W}`, `G = g^{B_top}`, and for each `1 ≤ h ≤ H` let `P_h = G / gcd(hN, G)` satisfy
`P₀ ≤ P_h ≤ ℓ` (the paper: `P_h ≥ g^{B_top - 9W - 2ρ}`, and the range of `U` covers many
periods). Then
`#{U ∈ S : ‖hNU/G‖ ≤ Δ for some 1 ≤ h ≤ H} ≤ H (4Δℓ + ℓ/P₀ + 1)`.
As a proportion of `ℓ` this is `H(4Δ + 1/P₀ + 1/ℓ)`: the paper's "`2g^{-⌊0.2δL⌋} + P_h^{-1}` per
period, hence `≤ 3g^{-⌊0.2δL⌋}`" per `h`, summed over `h`. Negative `h` give the same set
(`nearInt_neg`), which doubles the count for `1 ≤ |h| ≤ H`. The transfer from `U` to tuples
(multiplicity `τ₅(U)`) is `DigitSums.D11.card_filter_comp_le`. -/
theorem j0_equi_count (S : Finset ℤ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (hS : ∀ x ∈ S, ∀ y ∈ S, ((x - y : ℤ) : ℝ) ≤ ℓ)
    (N G : ℤ) (hG : 0 < G) (H : ℕ) (Δ : ℝ) (hΔ : 0 ≤ Δ) (P₀ : ℝ) (hP₀ : 0 < P₀)
    (hP : ∀ h ∈ Icc (1 : ℤ) H, P₀ ≤ ((G / (Int.gcd (h * N) G : ℤ) : ℤ) : ℝ) ∧
      ((G / (Int.gcd (h * N) G : ℤ) : ℤ) : ℝ) ≤ ℓ) :
    ((S.filter fun U => ∃ h ∈ Icc (1 : ℤ) H, nearInt Δ (((h * N * U : ℤ) : ℝ) / G)).card : ℝ) ≤
      H * (4 * Δ * ℓ + ℓ / P₀ + 1) := by
  have hper : ∀ h ∈ Icc (1 : ℤ) H,
      ((S.filter fun U => nearInt Δ (((h * N * U : ℤ) : ℝ) / G)).card : ℝ) ≤
        4 * Δ * ℓ + ℓ / P₀ + 1 := by
    intro h hh
    set d : ℤ := (Int.gcd (h * N) G : ℤ) with hd
    have hgpos : 0 < Int.gcd (h * N) G := Int.gcd_pos_of_ne_zero_right _ hG.ne'
    have hd0 : 0 < d := by rw [hd]; exact_mod_cast hgpos
    have hdvd1 : d ∣ h * N := Int.gcd_dvd_left (h * N) G
    have hdvd2 : d ∣ G := Int.gcd_dvd_right (h * N) G
    set P : ℤ := G / d with hPdef
    have hGdP : G = d * P := by rw [hPdef, Int.mul_ediv_cancel' hdvd2]
    have hP0 : 0 < P := by
      rcases lt_trichotomy P 0 with h' | h' | h'
      · nlinarith
      · rw [h', mul_zero] at hGdP; omega
      · exact h'
    have hhN : h * N = d * ((h * N) / d) := (Int.mul_ediv_cancel' hdvd1).symm
    have hcop : IsCoprime ((h * N) / d) P := by
      rw [Int.isCoprime_iff_gcd_eq_one, hPdef, hd]
      exact Int.gcd_div_gcd_div_gcd hgpos
    have hc := carry_bad_count S ℓ hℓ hS (h * N) G d ((h * N) / d) P hd0 hP0 hhN hGdP hcop Δ hΔ
    obtain ⟨hP1, hP2⟩ := hP h hh
    have hPr : (0 : ℝ) < P := by exact_mod_cast hP0
    have e1 : ℓ / P ≤ ℓ / P₀ := div_le_div_of_nonneg_left hℓ hP₀ hP1
    have e2 : (ℓ / P + 1) * (2 * Δ * P + 1) = 2 * Δ * ℓ + ℓ / P + 2 * Δ * P + 1 := by
      field_simp; ring
    have e3 : 2 * Δ * (P : ℝ) ≤ 2 * Δ * ℓ := by nlinarith
    linarith
  have hsub : (S.filter fun U => ∃ h ∈ Icc (1 : ℤ) H, nearInt Δ (((h * N * U : ℤ) : ℝ) / G)) ⊆
      (Icc (1 : ℤ) H).biUnion fun h => S.filter fun U => nearInt Δ (((h * N * U : ℤ) : ℝ) / G) := by
    intro U hU
    rw [mem_filter] at hU
    obtain ⟨h, hh, hn⟩ := hU.2
    exact mem_biUnion.mpr ⟨h, hh, mem_filter.mpr ⟨hU.1, hn⟩⟩
  calc ((S.filter fun U => ∃ h ∈ Icc (1 : ℤ) H, nearInt Δ (((h * N * U : ℤ) : ℝ) / G)).card : ℝ)
      ≤ (((Icc (1 : ℤ) H).biUnion fun h =>
          S.filter fun U => nearInt Δ (((h * N * U : ℤ) : ℝ) / G)).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ h ∈ Icc (1 : ℤ) H,
          ((S.filter fun U => nearInt Δ (((h * N * U : ℤ) : ℝ) / G)).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _h ∈ Icc (1 : ℤ) H, (4 * Δ * ℓ + ℓ / P₀ + 1) := sum_le_sum hper
    _ = H * (4 * Δ * ℓ + ℓ / P₀ + 1) := by
        rw [sum_const, nsmul_eq_mul, Int.card_Icc]; congr 1; simp

/-! ## Part 4. The direct `(n, Y)` counts: Lemma quadA (R4), quadB (R3), quadC (R3) -/

open scoped Classical in
/-- Union bound over the multiplier `n`: if every bad `y` has its `n` in `[1, N_n]` and each
`n` captures at most `B` values, then at most `N_n B` values are bad. -/
theorem card_near_multiple_le (S : Finset ℤ) (f : ℤ → ℝ) (M E : ℝ) (Nn : ℕ) (B : ℝ)
    (hrange : ∀ y ∈ S, ∀ n : ℤ, |f y - n * M| ≤ E → 1 ≤ n ∧ n ≤ Nn)
    (hpiece : ∀ n : ℤ, 1 ≤ n → n ≤ Nn → ((S.filter fun y => |f y - n * M| ≤ E).card : ℝ) ≤ B) :
    ((S.filter fun y => ∃ n : ℤ, |f y - n * M| ≤ E).card : ℝ) ≤ Nn * B := by
  have hsub : (S.filter fun y => ∃ n : ℤ, |f y - n * M| ≤ E) ⊆
      (Icc (1 : ℤ) Nn).biUnion fun n => S.filter fun y => |f y - n * M| ≤ E := by
    intro y hy
    rw [mem_filter] at hy
    obtain ⟨n, hn⟩ := hy.2
    have := hrange y hy.1 n hn
    exact mem_biUnion.mpr ⟨n, mem_Icc.mpr this, mem_filter.mpr ⟨hy.1, hn⟩⟩
  calc ((S.filter fun y => ∃ n : ℤ, |f y - n * M| ≤ E).card : ℝ)
      ≤ (((Icc (1 : ℤ) Nn).biUnion fun n => S.filter fun y => |f y - n * M| ≤ E).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ n ∈ Icc (1 : ℤ) Nn, ((S.filter fun y => |f y - n * M| ≤ E).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _n ∈ Icc (1 : ℤ) Nn, B := by
        refine sum_le_sum fun n hn => ?_
        rw [mem_Icc] at hn; exact hpiece n hn.1 hn.2
    _ = Nn * B := by rw [sum_const, nsmul_eq_mul, Int.card_Icc]; congr 1; simp

open scoped Classical in
/-- One multiplier, quadratic phase: if all `d ∈ S` satisfy `d ≥ D > 0` and `A > 0`, then
`#{d ∈ S : |A d² - c| ≤ E} ≤ E/(AD) + 1` (the paper: "`d` lies in an interval of length
`≤ 2Δ_B M₁'/(A D^{new})`"; we get half of that, since `d + d' ≥ 2D`). -/
theorem card_quad_piece (S : Finset ℤ) (D A c E : ℝ) (hD : 0 < D) (hA : 0 < A) (hE : 0 ≤ E)
    (hS : ∀ d ∈ S, D ≤ d) :
    ((S.filter fun d : ℤ => |A * (d : ℝ) ^ 2 - c| ≤ E).card : ℝ) ≤ E / (A * D) + 1 := by
  have h := card_le_of_diam (S.filter fun d : ℤ => |A * (d : ℝ) ^ 2 - c| ≤ E) 1 one_pos (E / (A * D))
    (by positivity) (fun x _ y _ => Int.modEq_one) (fun x hx y hy => by
      rw [mem_filter] at hx hy
      have hx1 := hS x hx.1; have hy1 := hS y hy.1
      rw [abs_le] at hx hy
      push_cast
      rw [le_div_iff₀ (by positivity)]
      by_cases hxy : (x : ℝ) ≤ y
      · nlinarith
      · push Not at hxy
        have h1 : A * ((x : ℝ) ^ 2 - (y : ℝ) ^ 2) ≤ 2 * E := by linarith
        have h2 : ((x : ℝ) - y) * (2 * D) ≤ ((x : ℝ) - y) * (x + y) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h3 : ((x : ℝ) - y) * (x + y) = (x : ℝ) ^ 2 - (y : ℝ) ^ 2 := by ring
        nlinarith)
  simpa using h

open scoped Classical in
/-- One multiplier, linear phase: for `c > 0`, `#{y ∈ S : |c y - b| ≤ E} ≤ 2E/c + 1`. -/
theorem card_lin_piece (S : Finset ℤ) (c b E : ℝ) (hc : 0 < c) (hE : 0 ≤ E) :
    ((S.filter fun y : ℤ => |c * (y : ℝ) - b| ≤ E).card : ℝ) ≤ 2 * E / c + 1 := by
  have h := card_le_of_diam (S.filter fun y : ℤ => |c * (y : ℝ) - b| ≤ E) 1 one_pos (2 * E / c)
    (by positivity) (fun x _ y _ => Int.modEq_one) (fun x hx y hy => by
      rw [mem_filter] at hx hy
      rw [abs_le] at hx hy
      push_cast
      rw [le_div_iff₀ hc]; nlinarith)
  simpa using h

open scoped Classical in
/-- **Lemma `lem:quadB`(R3)**, complete, with explicit constants (no exponential sums).
For `d ∈ S ⊆ [D, 2D]` (`D = D₁^{new}`), `A, M > 0` (`M = M₁'`), `Δ ≥ 0` (`Δ = Δ_B`) with
`ΔM < AD²` (the paper: `Δ_B M₁' ≤ X^{-33δ}(D^{new})² ≪ A d²`, which forces `n ≥ 1`):
`#{d ∈ S : ‖A d²/M‖ ≤ Δ} ≤ (4AD²/M + Δ)(ΔM/(AD) + 1)`.
Expanded: `4ΔD + 4AD²/M + Δ²M/(AD) + Δ`. Divided by `|𝒟_B| ≍ D` this is the paper's
"bad fraction `≪ Δ_B + A D^{new}/M₁'`" up to the terms `Δ²M/(AD²) ≤ Δ·Δg^{3W}/A` (using
`M₁' ≤ g^{3W}(D^{new})²`) and `Δ/D`, both smaller. -/
theorem quadB_R3_count (S : Finset ℤ) (D A M Δ : ℝ) (hD : 0 < D) (hA : 0 < A) (hM : 0 < M)
    (hΔ : 0 ≤ Δ) (hS : ∀ d ∈ S, D ≤ d ∧ (d : ℝ) ≤ 2 * D) (hn0 : Δ * M < A * D ^ 2) :
    ((S.filter fun d : ℤ => nearInt Δ (A * (d : ℝ) ^ 2 / M)).card : ℝ) ≤
      (4 * A * D ^ 2 / M + Δ) * (Δ * M / (A * D) + 1) := by
  set Nn : ℕ := ⌊(4 * A * D ^ 2 + Δ * M) / M⌋₊
  have hfilt : (S.filter fun d : ℤ => nearInt Δ (A * (d : ℝ) ^ 2 / M)) =
      S.filter fun d : ℤ => ∃ n : ℤ, |A * (d : ℝ) ^ 2 - n * M| ≤ Δ * M := by
    refine filter_congr fun d _ => ?_
    rw [← nearInt_div_iff _ _ _ hM, mul_div_cancel_right₀ _ hM.ne']
  rw [hfilt]
  have hrange : ∀ y ∈ S, ∀ n : ℤ, |A * (y : ℝ) ^ 2 - n * M| ≤ Δ * M → 1 ≤ n ∧ n ≤ Nn := by
    intro y hy n hn
    obtain ⟨hy1, hy2⟩ := hS y hy
    rw [abs_le] at hn
    have hy2' : (y : ℝ) ^ 2 ≤ 4 * D ^ 2 := by nlinarith
    have hy1' : D ^ 2 ≤ (y : ℝ) ^ 2 := by nlinarith
    constructor
    · have : (0 : ℝ) < n * M := by nlinarith
      have : (0 : ℝ) < n := pos_of_mul_pos_left this hM.le
      have : (0 : ℤ) < n := by exact_mod_cast this
      omega
    · have h1 : (n : ℝ) * M ≤ 4 * A * D ^ 2 + Δ * M := by nlinarith
      have h2 : (n : ℝ) ≤ (4 * A * D ^ 2 + Δ * M) / M := by rw [le_div_iff₀ hM]; linarith
      have h3 : (0 : ℝ) ≤ (4 * A * D ^ 2 + Δ * M) / M := by positivity
      have h4 : n ≤ ((Nn : ℕ) : ℤ) := by
        have : (n : ℝ) < (Nn : ℝ) + 1 := lt_of_le_of_lt h2 (Nat.lt_floor_add_one _)
        have : (n : ℝ) < ((Nn : ℤ) : ℝ) + 1 := by exact_mod_cast this
        have : n < (Nn : ℤ) + 1 := by exact_mod_cast this
        omega
      exact h4
  have hc := card_near_multiple_le S (fun d => A * (d : ℝ) ^ 2) M (Δ * M) Nn (Δ * M / (A * D) + 1)
    hrange (fun n _ _ => by
      have := card_quad_piece S D A (n * M) (Δ * M) hD hA (by positivity)
        (fun d hd => (hS d hd).1)
      exact this)
  have hNn : (Nn : ℝ) ≤ 4 * A * D ^ 2 / M + Δ := by
    have := Nat.floor_le (show (0 : ℝ) ≤ (4 * A * D ^ 2 + Δ * M) / M by positivity)
    have e : (4 * A * D ^ 2 + Δ * M) / M = 4 * A * D ^ 2 / M + Δ := by field_simp
    linarith
  calc _ ≤ (Nn : ℝ) * (Δ * M / (A * D) + 1) := hc
    _ ≤ (4 * A * D ^ 2 / M + Δ) * (Δ * M / (A * D) + 1) :=
        mul_le_mul_of_nonneg_right hNn (by positivity)

open scoped Classical in
/-- **Lemma `lem:quadA`(R4) and Lemma `lem:quadC`(R3)**, the direct `(n, Y)` count on pairs
`(d₁, Y)`, `Y = d̃₂ d̃₂'`, with explicit constants. For `d₁ ∈ S₁ ⊆ [D₁, 2D₁]`, `Y ∈ S_Y ⊆ [1, Y_m]`,
`A, M > 0`, `Δ ≥ 0` with `ΔM < A D₁²` (the paper: `Δ_A M₁' ≤ X^{-56δ}(D₁')²D̃₂² ≪ A d₁² Y`, so
`n ≥ 1`; here we use only `Y ≥ 1`, so the hypothesis is slightly stronger than needed):
`#{(d₁, Y) : ‖A d₁² Y/M‖ ≤ Δ} ≤ |S₁| (4AD₁²Y_m/M + Δ)(2ΔM/(AD₁²) + 1)`.
Divided by `|S₁| Y_m` this is `≪ Δ + A D₁²/M` plus smaller terms: the paper's
"`≪_g X^{0.01δ}(Δ_A + A(D₁')²/M₁')`", whose factor `X^{0.01δ}` is the multiplicity
`r(Y) ≤ τ(Y)` of `(d̃₂, d̃₂') ↦ Y`, transferred by `DigitSums.D11.card_filter_comp_le`. -/
theorem quadA_R4_count (S₁ SY : Finset ℤ) (D₁ Ym A M Δ : ℝ) (hD : 0 < D₁) (hA : 0 < A)
    (hM : 0 < M) (hΔ : 0 ≤ Δ) (hS₁ : ∀ d ∈ S₁, D₁ ≤ d ∧ (d : ℝ) ≤ 2 * D₁)
    (hSY : ∀ y ∈ SY, 1 ≤ y ∧ (y : ℝ) ≤ Ym) (hYm : 1 ≤ Ym) (hn0 : Δ * M < A * D₁ ^ 2) :
    (((S₁ ×ˢ SY).filter fun p : ℤ × ℤ => nearInt Δ (A * (p.1 : ℝ) ^ 2 * p.2 / M)).card : ℝ) ≤
      S₁.card * ((4 * A * D₁ ^ 2 * Ym / M + Δ) * (2 * Δ * M / (A * D₁ ^ 2) + 1)) := by
  set Nn : ℕ := ⌊(4 * A * D₁ ^ 2 * Ym + Δ * M) / M⌋₊
  have hNn : (Nn : ℝ) ≤ 4 * A * D₁ ^ 2 * Ym / M + Δ := by
    have := Nat.floor_le (show (0 : ℝ) ≤ (4 * A * D₁ ^ 2 * Ym + Δ * M) / M by
      have : (0 : ℝ) ≤ Ym := by linarith
      positivity)
    have e : (4 * A * D₁ ^ 2 * Ym + Δ * M) / M = 4 * A * D₁ ^ 2 * Ym / M + Δ := by field_simp
    linarith
  -- per `d₁`
  have hper : ∀ d ∈ S₁, ((SY.filter fun y : ℤ => nearInt Δ (A * (d : ℝ) ^ 2 * y / M)).card : ℝ) ≤
      (4 * A * D₁ ^ 2 * Ym / M + Δ) * (2 * Δ * M / (A * D₁ ^ 2) + 1) := by
    intro d hd
    obtain ⟨hd1, hd2⟩ := hS₁ d hd
    have hdD : D₁ ^ 2 ≤ (d : ℝ) ^ 2 := by nlinarith
    have hdD' : (d : ℝ) ^ 2 ≤ 4 * D₁ ^ 2 := by nlinarith
    have hc0 : 0 < A * (d : ℝ) ^ 2 := by nlinarith
    have hfilt : (SY.filter fun y : ℤ => nearInt Δ (A * (d : ℝ) ^ 2 * y / M)) =
        SY.filter fun y : ℤ => ∃ n : ℤ, |A * (d : ℝ) ^ 2 * y - n * M| ≤ Δ * M := by
      refine filter_congr fun y _ => ?_
      rw [← nearInt_div_iff _ _ _ hM, mul_div_cancel_right₀ _ hM.ne']
    rw [hfilt]
    have hrange : ∀ y ∈ SY, ∀ n : ℤ, |A * (d : ℝ) ^ 2 * y - n * M| ≤ Δ * M → 1 ≤ n ∧ n ≤ Nn := by
      intro y hy n hn
      obtain ⟨hy1, hy2⟩ := hSY y hy
      have hy1' : (1 : ℝ) ≤ y := by exact_mod_cast hy1
      rw [abs_le] at hn
      have hlow : A * D₁ ^ 2 ≤ A * (d : ℝ) ^ 2 * y := by nlinarith
      constructor
      · have : (0 : ℝ) < n * M := by nlinarith
        have : (0 : ℝ) < n := pos_of_mul_pos_left this hM.le
        have : (0 : ℤ) < n := by exact_mod_cast this
        omega
      · have hup : A * (d : ℝ) ^ 2 * y ≤ 4 * A * D₁ ^ 2 * Ym := by
          have : (d : ℝ) ^ 2 * y ≤ 4 * D₁ ^ 2 * Ym := by
            have hy0 : (0 : ℝ) ≤ y := by linarith
            calc (d : ℝ) ^ 2 * y ≤ 4 * D₁ ^ 2 * y := mul_le_mul_of_nonneg_right hdD' hy0
              _ ≤ 4 * D₁ ^ 2 * Ym := mul_le_mul_of_nonneg_left hy2 (by positivity)
          nlinarith
        have h1 : (n : ℝ) * M ≤ 4 * A * D₁ ^ 2 * Ym + Δ * M := by linarith
        have h2 : (n : ℝ) ≤ (4 * A * D₁ ^ 2 * Ym + Δ * M) / M := by
          rw [le_div_iff₀ hM]; linarith
        have : (n : ℝ) < (Nn : ℝ) + 1 := lt_of_le_of_lt h2 (Nat.lt_floor_add_one _)
        have : (n : ℝ) < ((Nn : ℤ) : ℝ) + 1 := by exact_mod_cast this
        have : n < (Nn : ℤ) + 1 := by exact_mod_cast this
        omega
    have hc := card_near_multiple_le SY (fun y => A * (d : ℝ) ^ 2 * y) M (Δ * M) Nn
      (2 * (Δ * M) / (A * (d : ℝ) ^ 2) + 1) hrange (fun n _ _ =>
        card_lin_piece SY (A * (d : ℝ) ^ 2) (n * M) (Δ * M) hc0 (by positivity))
    have hpiece : 2 * (Δ * M) / (A * (d : ℝ) ^ 2) + 1 ≤ 2 * Δ * M / (A * D₁ ^ 2) + 1 := by
      have : 2 * (Δ * M) / (A * (d : ℝ) ^ 2) ≤ 2 * (Δ * M) / (A * D₁ ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      linarith [show 2 * (Δ * M) / (A * D₁ ^ 2) = 2 * Δ * M / (A * D₁ ^ 2) by ring]
    calc _ ≤ (Nn : ℝ) * (2 * (Δ * M) / (A * (d : ℝ) ^ 2) + 1) := hc
      _ ≤ (4 * A * D₁ ^ 2 * Ym / M + Δ) * (2 * Δ * M / (A * D₁ ^ 2) + 1) :=
          mul_le_mul hNn hpiece (by positivity) (by
            have : (0 : ℝ) ≤ 4 * A * D₁ ^ 2 * Ym / M + Δ := le_trans (Nat.cast_nonneg _) hNn
            exact this)
  have hcp := card_pairs_le S₁ ((S₁ ×ˢ SY).filter fun p : ℤ × ℤ =>
      nearInt Δ (A * (p.1 : ℝ) ^ 2 * p.2 / M)) (fun i => {i})
    (fun i _ => SY.filter fun y : ℤ => nearInt Δ (A * (i : ℝ) ^ 2 * y / M))
    (fun x hx => by
      rw [mem_filter, mem_product] at hx
      exact ⟨x.1, hx.1.1, mem_singleton_self _, mem_filter.mpr ⟨hx.1.2, hx.2⟩⟩)
    (fun _ => 1) (fun _ => (4 * A * D₁ ^ 2 * Ym / M + Δ) * (2 * Δ * M / (A * D₁ ^ 2) + 1))
    (fun i _ => by
      have : (0 : ℝ) ≤ Ym := by linarith
      positivity)
    (fun i _ => by simp) (fun i hi x hx => by
      rw [mem_singleton] at hx; subst hx; exact hper x hi)
  calc _ ≤ ∑ i ∈ S₁, (1 : ℝ) * ((4 * A * D₁ ^ 2 * Ym / M + Δ) *
        (2 * Δ * M / (A * D₁ ^ 2) + 1)) := hcp
    _ = _ := by rw [sum_const, nsmul_eq_mul, one_mul]

/-! ## Part 5. Exponential-sum tools: geometric series and the linear residue sum -/

/-- `‖θ‖`, the distance to the nearest integer. -/
noncomputable def dist0 (θ : ℝ) : ℝ := |θ - round θ|

lemma dist0_add_int (θ : ℝ) (n : ℤ) : dist0 (θ + n) = dist0 θ := by
  unfold dist0; rw [round_add_intCast]; push_cast; ring_nf

lemma dist0_nonneg (θ : ℝ) : 0 ≤ dist0 θ := abs_nonneg _

/-- The geometric-series majorant `min(Y, 1/(2‖θ‖))` (with value `Y` when `θ ∈ ℤ`). -/
noncomputable def vmin (Y θ : ℝ) : ℝ := if dist0 θ = 0 then Y else min Y (1 / (2 * dist0 θ))

lemma vmin_le (Y θ : ℝ) : vmin Y θ ≤ Y := by
  unfold vmin; split_ifs <;> simp

lemma vmin_nonneg (Y θ : ℝ) (hY : 0 ≤ Y) : 0 ≤ vmin Y θ := by
  unfold vmin; split_ifs
  · exact hY
  · exact le_min hY (by have := dist0_nonneg θ; positivity)

lemma vmin_add_int (Y θ : ℝ) (n : ℤ) : vmin Y (θ + n) = vmin Y θ := by
  unfold vmin; rw [dist0_add_int]

/-- **Geometric series**: `|Σ_{j<N} e((n₀ + j)θ)| ≤ min(N, 1/(2‖θ‖))`. -/
theorem norm_geom_vmin (n₀ : ℤ) (N : ℕ) (θ : ℝ) :
    ‖∑ j ∈ range N, e (((n₀ : ℝ) + j) * θ)‖ ≤ vmin N θ := by
  have htriv : ‖∑ j ∈ range N, e (((n₀ : ℝ) + j) * θ)‖ ≤ N := by
    calc _ ≤ ∑ j ∈ range N, ‖e (((n₀ : ℝ) + j) * θ)‖ := norm_sum_le _ _
      _ = N := by simp [norm_e]
  unfold vmin
  split_ifs with h0
  · exact htriv
  refine le_min htriv ?_
  set θ' := θ - round θ with hθ'
  have hθ'0 : θ' ≠ 0 := by intro h; apply h0; unfold dist0; rw [← hθ', h, abs_zero]
  have hle : |θ'| ≤ 1 / 2 := abs_sub_round _
  have hsum : ∑ j ∈ range N, e (((n₀ : ℝ) + j) * θ) =
      e (n₀ * θ) * ∑ j ∈ range N, e (j * θ') := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← e_add, show (n₀ : ℝ) * θ + j * θ' = ((n₀ : ℝ) + j) * θ +
      ((-(j * round θ) : ℤ) : ℝ) by rw [hθ']; push_cast; ring, e_add_int]
  rw [hsum, norm_mul, norm_e, one_mul]
  exact norm_geom_le' hle hθ'0 N

/-- `‖r/M‖ ≥ min(r, M - r)/M` for `0 < r < M`. -/
lemma dist0_frac_ge (r M : ℕ) (hr : 0 < r) (hrM : r < M) :
    min ((r : ℝ) / M) (((M - r : ℕ) : ℝ) / M) ≤ dist0 ((r : ℝ) / M) := by
  have hM : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  unfold dist0
  set n := round ((r : ℝ) / M)
  have hc : (((M - r : ℕ) : ℝ)) = M - r := by push_cast [Nat.cast_sub hrM.le]; ring
  rw [hc]
  rcases le_or_gt n 0 with hn | hn
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn
    have h1 : (r : ℝ) / M ≤ |(r : ℝ) / M - n| := by
      rw [abs_of_nonneg (by have : (0:ℝ) ≤ r / M := by positivity
                            linarith)]; linarith
    exact le_trans (min_le_left _ _) h1
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : ((M : ℝ) - r) / M ≤ |(r : ℝ) / M - n| := by
      rw [abs_sub_comm]
      have : ((M : ℝ) - r) / M = 1 - r / M := by field_simp
      rw [this]
      exact le_trans (by linarith) (le_abs_self _)
    exact le_trans (min_le_right _ _) h1

/-- **Residue sum**: `Σ_{r<M} min(Y, 1/(2‖r/M‖)) ≤ Y + M(1 + log M)`. -/
theorem sum_vmin_residues (M : ℕ) (hM : 1 ≤ M) (Y : ℝ) (hY : 0 ≤ Y) :
    ∑ r ∈ range M, vmin Y ((r : ℝ) / M) ≤ Y + M * (1 + Real.log M) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hsplit : range M = insert 0 (Ico 1 M) := by
    ext r; simp only [mem_range, mem_insert, mem_Ico]; omega
  rw [hsplit, sum_insert (by simp)]
  have hterm : ∀ r ∈ Ico 1 M, vmin Y ((r : ℝ) / M) ≤
      (M : ℝ) / 2 * (1 / (r : ℝ)) + (M : ℝ) / 2 * (1 / ((M - r : ℕ) : ℝ)) := by
    intro r hr
    rw [mem_Ico] at hr
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have hmr : (0 : ℝ) < ((M - r : ℕ) : ℝ) := by exact_mod_cast (show 0 < M - r by omega)
    have hd := dist0_frac_ge r M (by omega) hr.2
    have hpos : 0 < min ((r : ℝ) / M) (((M - r : ℕ) : ℝ) / M) := lt_min (by positivity)
      (by positivity)
    have hd0 : dist0 ((r : ℝ) / M) ≠ 0 := by linarith
    unfold vmin; rw [if_neg hd0]
    refine le_trans (min_le_right _ _) ?_
    calc 1 / (2 * dist0 ((r : ℝ) / M)) ≤ 1 / (2 * min ((r : ℝ) / M) (((M - r : ℕ) : ℝ) / M)) := by
          gcongr
      _ ≤ (M : ℝ) / 2 * (1 / (r : ℝ)) + (M : ℝ) / 2 * (1 / ((M - r : ℕ) : ℝ)) := by
          rcases min_cases ((r : ℝ) / M) (((M - r : ℕ) : ℝ) / M) with ⟨h, _⟩ | ⟨h, _⟩ <;>
          rw [h]
          · have : (0 : ℝ) ≤ (M : ℝ) / 2 * (1 / ((M - r : ℕ) : ℝ)) := by positivity
            have e : 1 / (2 * ((r : ℝ) / M)) = (M : ℝ) / 2 * (1 / (r : ℝ)) := by field_simp
            linarith
          · have : (0 : ℝ) ≤ (M : ℝ) / 2 * (1 / (r : ℝ)) := by positivity
            have e : 1 / (2 * (((M - r : ℕ) : ℝ) / M)) = (M : ℝ) / 2 * (1 / ((M - r : ℕ) : ℝ)) := by
              field_simp
            linarith
  have h1 := sum_le_sum hterm
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h1
  have hrefl : ∑ r ∈ Ico 1 M, (1 / ((M - r : ℕ) : ℝ)) = ∑ r ∈ Ico 1 M, (1 / (r : ℝ)) := by
    have := sum_Ico_reflect (fun j : ℕ => (1 / (j : ℝ))) 1 (show M ≤ M + 1 by omega)
    rw [this, show M + 1 - M = 1 by omega, show M + 1 - 1 = M by omega]
  have hharm : ∑ r ∈ Ico 1 M, (1 / (r : ℝ)) ≤ 1 + Real.log M := by
    calc ∑ r ∈ Ico 1 M, (1 / (r : ℝ)) ≤ ∑ r ∈ Icc 1 M, (1 / (r : ℝ)) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro r; simp only [mem_Ico, mem_Icc]; omega
          · intro r _ _; positivity
      _ ≤ 1 + Real.log M := sum_inv_le_one_add_log M hM
  rw [hrefl] at h1
  have h0 := vmin_le Y (((0 : ℕ) : ℝ) / M)
  have : (M : ℝ) / 2 * ∑ r ∈ Ico 1 M, (1 / (r : ℝ)) ≤ (M : ℝ) / 2 * (1 + Real.log M) :=
    mul_le_mul_of_nonneg_left hharm (by positivity)
  linarith

/-- **Linear residue sum** (the step "`Σ_{d̃₂} min(D̃₂, 1/(2‖B d̃₂/M₁''‖)) ≪ (D̃₂/M₁'' + 1)
(D̃₂ + M₁'' log M₁'')`" of Lemma quadC (R2), and the off-diagonal sum of Lemma quadA (R2)):
for `gcd(b, M) = 1`,
`Σ_{j<N} min(Y, 1/(2‖b(n₀+j)/M‖)) ≤ (N/M + 1)(Y + M(1 + log M))`. -/
theorem sum_vmin_linear (b n₀ : ℤ) (M : ℕ) (hM : 1 ≤ M) (hcop : IsCoprime b (M : ℤ)) (N : ℕ)
    (Y : ℝ) (hY : 0 ≤ Y) :
    ∑ j ∈ range N, vmin Y (((b * (n₀ + j) : ℤ) : ℝ) / M) ≤
      ((N : ℝ) / M + 1) * (Y + M * (1 + Real.log M)) := by
  have hMz : (0 : ℤ) < M := by exact_mod_cast hM
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set φ : ℕ → ℤ := fun j => (b * (n₀ + j)) % M
  set F : ℤ → ℝ := fun r => vmin Y ((r : ℝ) / M)
  have hval : ∀ j : ℕ, vmin Y (((b * (n₀ + j) : ℤ) : ℝ) / M) = F (φ j) := by
    intro j
    simp only [F, φ]
    have : (((b * (n₀ + j) : ℤ) : ℝ) / M) = (((b * (n₀ + j)) % M : ℤ) : ℝ) / M +
        (((b * (n₀ + j)) / M : ℤ) : ℝ) := by
      have h := Int.mul_ediv_add_emod (b * (n₀ + j)) M
      have h' : ((b * (n₀ + j) : ℤ) : ℝ) = (((b * (n₀ + j)) % M : ℤ) : ℝ) +
          (M : ℝ) * (((b * (n₀ + j)) / M : ℤ) : ℝ) := by
        have h2 := congrArg (fun z : ℤ => (z : ℝ)) h
        push_cast at h2 ⊢; linarith
      rw [h']; field_simp
    rw [this, vmin_add_int]
  simp_rw [hval]
  rw [sum_comp]
  have hfib : ∀ r ∈ (range N).image φ, (((range N).filter fun j => φ j = r).card : ℝ) ≤
      (N : ℝ) / M + 1 := by
    intro r _
    have hc := card_le_of_diam (((range N).filter fun j => φ j = r).image (fun j : ℕ => (j : ℤ)))
      M hMz N (by positivity)
      (fun x hx y hy => by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
        have hi2 := (mem_filter.mp hi).2; have hk2 := (mem_filter.mp hk).2
        have : (M : ℤ) ∣ b * ((i : ℤ) - k) := by
          have h1 : b * (n₀ + i) % M = b * (n₀ + k) % M := by
            simp only [φ] at hi2 hk2; rw [hi2, hk2]
          have := Int.ModEq.dvd h1.symm
          rw [show b * ((i : ℤ) - k) = b * (n₀ + i) - b * (n₀ + k) by ring]; exact this
        have := hcop.symm.dvd_of_dvd_mul_left this
        exact (Int.modEq_iff_dvd.mpr (by rw [← neg_sub, dvd_neg]; exact this)))
      (fun x hx y hy => by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
        have := mem_range.mp (mem_filter.mp hi).1
        have : (i : ℝ) ≤ N := by exact_mod_cast this.le
        have : (0 : ℝ) ≤ k := by positivity
        push_cast; linarith)
    rwa [card_image_of_injective _ Nat.cast_injective] at hc
  have hF0 : ∀ r, 0 ≤ F r := fun r => vmin_nonneg Y _ hY
  calc ∑ r ∈ (range N).image φ, ((range N).filter fun j => φ j = r).card • F r
      ≤ ∑ r ∈ (range N).image φ, ((N : ℝ) / M + 1) * F r := by
        refine sum_le_sum fun r hr => ?_
        rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (hfib r hr) (hF0 r)
    _ = ((N : ℝ) / M + 1) * ∑ r ∈ (range N).image φ, F r := by rw [mul_sum]
    _ ≤ ((N : ℝ) / M + 1) * ∑ r ∈ (range M).image (fun r : ℕ => (r : ℤ)), F r := by
        gcongr
        · intro r _ _; exact hF0 r
        · intro r hr
          obtain ⟨j, _, rfl⟩ := mem_image.mp hr
          refine mem_image.mpr ⟨((b * (n₀ + j)) % M).toNat, ?_, ?_⟩
          · rw [mem_range]
            have h1 := Int.emod_lt_of_pos (b * (n₀ + j)) hMz
            have h2 := Int.emod_nonneg (b * (n₀ + j)) hMz.ne'
            omega
          · simp only [φ]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ hMz.ne')
    _ = ((N : ℝ) / M + 1) * ∑ r ∈ range M, vmin Y ((r : ℝ) / M) := by
        rw [sum_image (fun x _ y _ h => by exact_mod_cast h)]; simp [F]
    _ ≤ ((N : ℝ) / M + 1) * (Y + M * (1 + Real.log M)) := by
        gcongr; exact sum_vmin_residues M hM Y hY

/-! ## Part 6. Lemma quadC (R2): the Weyl-sum bound and the regime conclusion -/

open scoped Classical in
/-- Finset form of `et_nearInt_uniform`. -/
theorem et_finset_uniform {α : Type*} (𝒟 : Finset α) (x : α → ℝ) (Δ : ℝ) (hΔ : 0 ≤ Δ) (H : ℕ)
    (hH : 1 ≤ H) (W : ℝ) (hW0 : 0 ≤ W)
    (hW : ∀ h ∈ Icc 1 H, ‖∑ a ∈ 𝒟, e (h * x a)‖ ≤ W * 𝒟.card) :
    ((𝒟.filter fun a => nearInt Δ (x a)).card : ℝ) ≤
      𝒟.card * (2 * Δ + 8 / (H + 1) + 2 * W * (1 + Real.log H)) := by
  have h := et_nearInt_uniform (fun a : 𝒟 => x a.1) Δ hΔ H hH W hW0 (by
    intro h hh
    rw [Fintype.card_coe, Finset.sum_coe_sort 𝒟 (fun a => e (h * x a))]
    exact hW h hh)
  rw [Fintype.card_coe] at h
  have hc : (univ.filter fun a : 𝒟 => nearInt Δ (x a.1)).card =
      (𝒟.filter fun a => nearInt Δ (x a)).card := by
    rw [card_filter, card_filter]
    exact Finset.sum_coe_sort 𝒟 (fun a => if nearInt Δ (x a) then 1 else 0)
  rw [hc] at h; exact h

/-- Reduction of `c/M` to lowest terms: with `G = gcd(c, M)`, `M'' = M/G ≥ 1`,
`gcd(c/G, M'') = 1` and `c x / M = (c/G) x / M''`. -/
theorem gcd_reduce (c : ℤ) (M : ℕ) (hM : 1 ≤ M) :
    1 ≤ M / Int.gcd c M ∧ IsCoprime (c / (Int.gcd c M : ℤ)) ((M / Int.gcd c M : ℕ) : ℤ) ∧
      (M / Int.gcd c M : ℕ) * Int.gcd c M = M ∧
      ∀ x : ℤ, ((c * x : ℤ) : ℝ) / M =
        (((c / (Int.gcd c M : ℤ)) * x : ℤ) : ℝ) / ((M / Int.gcd c M : ℕ) : ℝ) := by
  have hMz : (M : ℤ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have hgpos : 0 < Int.gcd c M := Int.gcd_pos_of_ne_zero_right _ hMz
  have hdvdM : Int.gcd c M ∣ M := by
    have := Int.gcd_dvd_right c (M : ℤ)
    exact Int.natCast_dvd_natCast.mp this
  have hdvdc : (Int.gcd c M : ℤ) ∣ c := Int.gcd_dvd_left c M
  have hle : Int.gcd c M ≤ M := Nat.le_of_dvd (by omega) hdvdM
  have hMM : (M / Int.gcd c M) * Int.gcd c M = M := Nat.div_mul_cancel hdvdM
  refine ⟨Nat.div_pos hle hgpos, ?_, hMM, ?_⟩
  · rw [Int.isCoprime_iff_gcd_eq_one, Int.natCast_div]
    exact Int.gcd_div_gcd_div_gcd hgpos
  · intro x
    have hc : c = (Int.gcd c M : ℤ) * (c / (Int.gcd c M : ℤ)) := (Int.mul_ediv_cancel' hdvdc).symm
    have hMr : (M : ℝ) = ((M / Int.gcd c M : ℕ) : ℝ) * (Int.gcd c M : ℝ) := by
      exact_mod_cast hMM.symm
    have hG : (0 : ℝ) < (Int.gcd c M : ℝ) := by exact_mod_cast hgpos
    have hM'' : (0 : ℝ) < ((M / Int.gcd c M : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_pos hle hgpos
    conv_lhs => rw [hc, hMr]
    push_cast
    field_simp

/-- **Weyl-sum bound of Lemma `lem:quadC`(R2)** for a fixed `d₁` (full box, see below):
`|Σ_{i<N} Σ_{j<N} e(c(n₀+i)(n₀'+j)/M)| ≤ (N/M'' + 1)(N + M''(1 + log M''))`,
`M'' = M/gcd(c, M)`. Proof: geometric series in `j` (`norm_geom_vmin`) and the linear residue sum
in `i` (`sum_vmin_linear`). Paper (l.270): `|𝒲_{d₁}(h'')| ≪_g D̃₂^{-2} Σ_{d̃₂} min(D̃₂, 1/(2‖Bd̃₂/M₁''‖))
≪ 1/M₁'' + log X/D̃₂ + M₁'' log X/D̃₂²`. Not covered: the restriction `gcd(d̃₂ d̃₂', g) = 1`
(the paper removes it by Möbius inversion over `e | g`, `O_g(1)` terms, which also replaces `c`
by `ec`); here `d̃₂, d̃₂'` run over full intervals. -/
theorem quadC_weyl_bound (c n₀ n₀' : ℤ) (M : ℕ) (hM : 1 ≤ M) (N : ℕ) :
    ‖∑ i ∈ range N, ∑ j ∈ range N, e (((c * (n₀ + i) * (n₀' + j) : ℤ) : ℝ) / M)‖ ≤
      ((N : ℝ) / (M / Int.gcd c M : ℕ) + 1) *
        (N + (M / Int.gcd c M : ℕ) * (1 + Real.log (M / Int.gcd c M : ℕ))) := by
  obtain ⟨hM1, hcop, -, hid⟩ := gcd_reduce c M hM
  calc ‖∑ i ∈ range N, ∑ j ∈ range N, e (((c * (n₀ + i) * (n₀' + j) : ℤ) : ℝ) / M)‖
      ≤ ∑ i ∈ range N, ‖∑ j ∈ range N, e (((c * (n₀ + i) * (n₀' + j) : ℤ) : ℝ) / M)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i ∈ range N, vmin N ((((c / (Int.gcd c M : ℤ)) * (n₀ + i) : ℤ) : ℝ) /
          ((M / Int.gcd c M : ℕ) : ℝ)) := by
        refine sum_le_sum fun i _ => ?_
        rw [← hid]
        have : ∀ j : ℕ, e (((c * (n₀ + i) * (n₀' + j) : ℤ) : ℝ) / M) =
            e (((n₀' : ℝ) + j) * (((c * (n₀ + i) : ℤ) : ℝ) / M)) := by
          intro j; congr 1; push_cast; ring
        simp_rw [this]
        exact norm_geom_vmin n₀' N _
    _ ≤ _ := sum_vmin_linear _ n₀ _ hM1 hcop N N (by positivity)

/-- If `gcd(a, M) = 1` and `h ≥ 1` then `gcd(h a, M) ≤ h` (so `M'' = M/gcd(ha, M) ≥ M/h`). -/
lemma gcd_mul_coprime_le (h a : ℤ) (M : ℕ) (hh : 0 < h) (hcop : IsCoprime a (M : ℤ)) :
    (Int.gcd (h * a) M : ℤ) ≤ h := by
  have h1 : (Int.gcd (h * a) M : ℤ) ∣ h * a := Int.gcd_dvd_left _ _
  have h2 : (Int.gcd (h * a) M : ℤ) ∣ (M : ℤ) := Int.gcd_dvd_right _ _
  have h3 : IsCoprime a (Int.gcd (h * a) M : ℤ) := hcop.of_isCoprime_of_dvd_right h2
  have h4 : (Int.gcd (h * a) M : ℤ) ∣ h := h3.symm.dvd_of_dvd_mul_right h1
  exact Int.le_of_dvd hh h4

open scoped Classical in
/-- **Lemma `lem:quadC`(R2)**, for a fixed `d₁`, with explicit constants (full box in
`(d̃₂, d̃₂') = (n₀ + i, n₀' + j)`, `i, j < N`). Let `a = A d₁²` with `gcd(a, M) = 1` (`M = M₁'`),
`N, H, M ≥ 1`, `Δ ≥ 0`. Then
`#{(i, j) : ‖a(n₀+i)(n₀'+j)/M‖ ≤ Δ} ≤ N² (2Δ + 8/(H+1) + 2W(1 + log H))`,
`W = (H/M + 1/N)(1 + M(1 + log M)/N)`.
In the regime `g X^{10δ} ≤ M₁' ≤ D̃₂² X^{-5δ}`, `N ≍ D̃₂`, `H = X^{5δ}`, `Δ = Δ_A`, this gives
the paper's `≪ X^{-5δ}(log X)²` (`quadC_R2_explicit`). Not covered: `gcd(d̃₂ d̃₂', g) = 1`
(Möbius over `e | g`, which the paper uses; it would replace `H/M` by `gH/M`). -/
theorem quadC_R2_count (a n₀ n₀' : ℤ) (M N H : ℕ) (hM : 1 ≤ M) (hN : 1 ≤ N) (hH : 1 ≤ H)
    (hcop : IsCoprime a (M : ℤ)) (Δ : ℝ) (hΔ : 0 ≤ Δ) :
    (((range N ×ˢ range N).filter fun p : ℕ × ℕ =>
        nearInt Δ (((a * (n₀ + p.1) * (n₀' + p.2) : ℤ) : ℝ) / M)).card : ℝ) ≤
      (N : ℝ) ^ 2 * (2 * Δ + 8 / (H + 1) +
        2 * (((H : ℝ) / M + 1 / N) * (1 + M * (1 + Real.log M) / N)) * (1 + Real.log H)) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hcard : ((range N ×ˢ range N).card : ℝ) = (N : ℝ) ^ 2 := by
    rw [card_product, card_range]; push_cast; ring
  rw [← hcard]
  apply et_finset_uniform _ _ Δ hΔ H hH _ (by positivity)
  intro h hh
  rw [hcard]
  have hh1 : 1 ≤ h := (mem_Icc.mp hh).1
  have hhH : h ≤ H := (mem_Icc.mp hh).2
  set c : ℤ := (h : ℤ) * a
  have hsum : ∑ p ∈ range N ×ˢ range N, e (h * (((a * (n₀ + p.1) * (n₀' + p.2) : ℤ) : ℝ) / M)) =
      ∑ i ∈ range N, ∑ j ∈ range N, e (((c * (n₀ + i) * (n₀' + j) : ℤ) : ℝ) / M) := by
    rw [sum_product]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    congr 1; simp only [c]; push_cast; ring
  rw [hsum]
  refine le_trans (quadC_weyl_bound c n₀ n₀' M hM N) ?_
  -- compare with `N² W`
  obtain ⟨hM1, -, hMM, -⟩ := gcd_reduce c M hM
  set G := Int.gcd c M
  set M'' := M / G
  have hGh : (G : ℝ) ≤ h := by
    have := gcd_mul_coprime_le (h : ℤ) a M (by exact_mod_cast hh1) hcop
    exact_mod_cast this
  have hG1 : (1 : ℝ) ≤ G := by
    have : 0 < G := Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast (show M ≠ 0 by omega))
    exact_mod_cast this
  have hM''1 : (1 : ℝ) ≤ M'' := by exact_mod_cast hM1
  have hMM' : (M'' : ℝ) * G = M := by exact_mod_cast hMM
  have hM''M : (M'' : ℝ) ≤ M := by nlinarith
  have hhH' : (h : ℝ) ≤ H := by exact_mod_cast hhH
  have hinv : (1 : ℝ) / M'' ≤ H / M := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hlog : Real.log M'' ≤ Real.log M := Real.log_le_log (by linarith) hM''M
  have hlog0 : 0 ≤ Real.log M'' := Real.log_nonneg hM''1
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg hMr
  -- expand both sides
  have lhs : ((N : ℝ) / M'' + 1) * (N + M'' * (1 + Real.log M'')) =
      N ^ 2 * (1 / M'') + N * (1 + Real.log M'') + N + M'' * (1 + Real.log M'') := by
    field_simp; ring
  have rhs : ((H : ℝ) / M + 1 / N) * (1 + M * (1 + Real.log M) / N) * N ^ 2 =
      N ^ 2 * (H / M) + N * H * (1 + Real.log M) + N + M * (1 + Real.log M) := by
    field_simp; ring
  rw [lhs, rhs]
  have t1 : (N : ℝ) ^ 2 * (1 / M'') ≤ N ^ 2 * (H / M) := mul_le_mul_of_nonneg_left hinv (by positivity)
  have t2 : (N : ℝ) * (1 + Real.log M'') ≤ N * H * (1 + Real.log M) := by
    have : (1 + Real.log M'') ≤ H * (1 + Real.log M) := by nlinarith
    nlinarith
  have t3 : (M'' : ℝ) * (1 + Real.log M'') ≤ M * (1 + Real.log M) := by
    apply mul_le_mul hM''M (by linarith) (by linarith) (by linarith)
  linarith

open scoped Classical in
/-- **Lemma `lem:quadC`(R2), conclusion in the paper's shape** (fixed `d₁`, full box).
Write `Q = X^{5δ}` (`= H_ℰ`). Assume `H ≤ Q ≤ H + 1`, `Δ ≤ 1/Q` (`Δ_A = X^{-59δ}`),
`Q² ≤ M` (`M₁' ≥ g X^{10δ}`), `Q² ≤ N` (`D̃₂ ≥ X^{38.9995δ}`) and `M ≤ N²/Q`
(`M₁' ≤ D̃₂² X^{-5δ}`), `gcd(a, M) = 1`. Then
`#{(i, j) : ‖a(n₀+i)(n₀'+j)/M‖ ≤ Δ} ≤ N² · Q⁻¹ (10 + 4(2 + log M)(1 + log H))`,
i.e. the bad fraction is `≤ X^{-5δ}(10 + 4(2 + log M)(1 + log H)) ≪ X^{-5δ}(log X)²`, the
paper's (R2) conclusion. (Not covered, as in `quadC_R2_count`: the condition
`gcd(d̃₂ d̃₂', g) = 1`.) -/
theorem quadC_R2_explicit (a n₀ n₀' : ℤ) (M N H : ℕ) (hM : 1 ≤ M) (hN : 1 ≤ N) (hH : 1 ≤ H)
    (hcop : IsCoprime a (M : ℤ)) (Δ Q : ℝ) (hΔ : 0 ≤ Δ) (hQ1 : 1 ≤ Q) (hHQ : (H : ℝ) ≤ Q)
    (hQH : Q ≤ H + 1) (hΔQ : Δ ≤ 1 / Q) (hQM : Q ^ 2 ≤ M) (hQN : Q ^ 2 ≤ N)
    (hMN : (M : ℝ) ≤ N ^ 2 / Q) :
    (((range N ×ˢ range N).filter fun p : ℕ × ℕ =>
        nearInt Δ (((a * (n₀ + p.1) * (n₀' + p.2) : ℤ) : ℝ) / M)).card : ℝ) ≤
      (N : ℝ) ^ 2 * ((10 + 4 * (2 + Real.log M) * (1 + Real.log H)) / Q) := by
  refine le_trans (quadC_R2_count a n₀ n₀' M N H hM hN hH hcop Δ hΔ) ?_
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hQ0 : 0 < Q := by linarith
  have hlM : 0 ≤ Real.log M := Real.log_nonneg hMr
  have hlH : 0 ≤ Real.log H := Real.log_nonneg (by exact_mod_cast hH)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  -- W ≤ (4 + 2 log M)/Q
  have hQ2 : Q ≤ Q ^ 2 := by nlinarith
  have w1 : (H : ℝ) / M ≤ 1 / Q := by
    rw [div_le_div_iff₀ (by linarith) hQ0]; nlinarith
  have w2 : (H : ℝ) * (1 + Real.log M) / N ≤ (1 + Real.log M) / Q := by
    rw [div_le_div_iff₀ (by linarith) hQ0]
    have : (H : ℝ) * Q ≤ N := by nlinarith
    nlinarith
  have w3 : (1 : ℝ) / N ≤ 1 / Q := by
    rw [div_le_div_iff₀ (by linarith) hQ0]; nlinarith
  have w4 : (M : ℝ) * (1 + Real.log M) / N ^ 2 ≤ (1 + Real.log M) / Q := by
    rw [div_le_div_iff₀ (by positivity) hQ0]
    rw [le_div_iff₀ hQ0] at hMN
    nlinarith
  have hW : ((H : ℝ) / M + 1 / N) * (1 + M * (1 + Real.log M) / N) ≤ (4 + 2 * Real.log M) / Q := by
    have e : ((H : ℝ) / M + 1 / N) * (1 + M * (1 + Real.log M) / N) =
        H / M + H * (1 + Real.log M) / N + 1 / N + M * (1 + Real.log M) / N ^ 2 := by
      field_simp; ring
    rw [e]
    have : (4 + 2 * Real.log M) / Q = 1 / Q + (1 + Real.log M) / Q + 1 / Q +
        (1 + Real.log M) / Q := by field_simp; ring
    rw [this]; linarith
  have h8 : 8 / ((H : ℝ) + 1) ≤ 8 / Q := div_le_div_of_nonneg_left (by norm_num) hQ0 hQH
  have h2 : 2 * ((H : ℝ) / M + 1 / N) * (1 + M * (1 + Real.log M) / N) * (1 + Real.log H) ≤
      2 * ((4 + 2 * Real.log M) / Q) * (1 + Real.log H) := by
    have := mul_le_mul_of_nonneg_left hW (show (0 : ℝ) ≤ 2 by norm_num)
    have h' := mul_le_mul_of_nonneg_right this (show 0 ≤ 1 + Real.log H by linarith)
    calc _ = 2 * (((H : ℝ) / M + 1 / N) * (1 + M * (1 + Real.log M) / N)) * (1 + Real.log H) := by
          ring
      _ ≤ _ := h'
  have e2 : (10 + 4 * (2 + Real.log M) * (1 + Real.log H)) / Q =
      2 * (1 / Q) + 8 / Q + 2 * ((4 + 2 * Real.log M) / Q) * (1 + Real.log H) := by
    field_simp; ring
  rw [e2]
  have : 2 * Δ ≤ 2 * (1 / Q) := by linarith
  linarith

/-! ## Part 7. Lemma quadB (R2): Weyl differencing via `vdc_step` -/

/-- Reindexing an integer interval: `Σ_{z ∈ [a, a+n)} f z = Σ_{i<n} f(a + i)`. -/
lemma sum_Ico_int_eq_range {β : Type*} [AddCommMonoid β] (a : ℤ) (n : ℕ) (f : ℤ → β) :
    ∑ z ∈ Ico a (a + n), f z = ∑ i ∈ range n, f (a + i) := by
  refine sum_nbij' (fun z => (z - a).toNat) (fun i => a + i) ?_ ?_ ?_ ?_ ?_
  · intro z hz; rw [mem_Ico] at hz; rw [mem_range]; omega
  · intro i hi; rw [mem_range] at hi; rw [mem_Ico]; omega
  · intro z hz; rw [mem_Ico] at hz; show a + ((z - a).toNat : ℤ) = z; omega
  · intro i _; show ((a + i - a).toNat) = i; omega
  · intro z hz; rw [mem_Ico] at hz; show f z = f (a + ((z - a).toNat : ℤ)); congr 1; omega

lemma vmin_mono {Y Y' : ℝ} (θ : ℝ) (h : Y ≤ Y') : vmin Y θ ≤ vmin Y' θ := by
  unfold vmin; split_ifs
  · exact h
  · exact min_le_min_right _ h

/-- Geometric series over an integer interval `[a, b)` of length `≤ N`, with a phase. -/
lemma norm_geom_Ico (a b : ℤ) (N : ℕ) (hab : b - a ≤ N) (α θ : ℝ) :
    ‖∑ j ∈ Ico a b, e (α + j * θ)‖ ≤ vmin N θ := by
  rcases le_or_gt b a with hba | hab'
  · rw [Ico_eq_empty_of_le hba, sum_empty, norm_zero]
    exact vmin_nonneg _ _ (by positivity)
  set n := (b - a).toNat
  have hb : b = a + n := by omega
  rw [hb, sum_Ico_int_eq_range]
  have : ∀ i : ℕ, e (α + ((a + i : ℤ) : ℝ) * θ) = e α * e (((a : ℝ) + i) * θ) := by
    intro i; rw [← e_add]; push_cast; ring_nf
  simp_rw [this]
  rw [← mul_sum, norm_mul, norm_e, one_mul]
  refine le_trans (norm_geom_vmin a n θ) (vmin_mono θ ?_)
  have : (n : ℤ) ≤ N := by omega
  exact_mod_cast this

open ComplexConjugate in
/-- **Weyl differencing for `Σ_d e(c d²/M)`** (Lemma `lem:quadB`(R2), "1D Weyl differencing on
`d ∼ D₁^{new}`"), by van der Corput's inequality `ClassicalIneq.vdc_step` with `K = 1`, `S = N`:
`|Σ_{i<N} e(c(n₀+i)²/M)|² ≤ 2 ((2N-1)/M'' + 1)(N + M''(1 + log M''))`, `M'' = M/gcd(2c, M)`.
Each correlation `Σ_j w_{j+s} \bar w_j` is a geometric series with ratio `e(2cs/M)`
(`norm_geom_Ico`), and the sum over `|s| < N` is the linear residue sum (`sum_vmin_linear`). -/
theorem quadB_weyl_bound (c n₀ : ℤ) (M : ℕ) (hM : 1 ≤ M) (N : ℕ) (hN : 1 ≤ N) :
    ‖∑ i ∈ range N, e (((c * (n₀ + i) ^ 2 : ℤ) : ℝ) / M)‖ ^ 2 ≤
      2 * (((2 * N - 1 : ℕ) : ℝ) / (M / Int.gcd (2 * c) M : ℕ) + 1) *
        (N + (M / Int.gcd (2 * c) M : ℕ) * (1 + Real.log (M / Int.gcd (2 * c) M : ℕ))) := by
  set w : ℤ → ℂ := fun j => if j ∈ Ico (0 : ℤ) N then e (((c * (n₀ + j) ^ 2 : ℤ) : ℝ) / M) else 0
    with hw
  have hsupp : ∀ j, j ∉ Ico (0 : ℤ) (0 + N) → w j = 0 := by
    intro j hj; simp only [zero_add] at hj; simp only [hw]; rw [if_neg hj]
  have hS : ∑ i ∈ range N, e (((c * (n₀ + i) ^ 2 : ℤ) : ℝ) / M) = ∑ j ∈ Ico (0 : ℤ) (0 + N), w j := by
    rw [sum_Ico_int_eq_range]
    refine sum_congr rfl fun i hi => ?_
    have : ((0 : ℤ) + i) ∈ Ico (0 : ℤ) N := by
      simp only [mem_Ico]; have := mem_range.mp hi; omega
    rw [zero_add] at this; simp only [hw, zero_add]; rw [if_pos this]
  rw [hS]
  have hv := ClassicalIneq.vdc_step w 0 N 1 N hN hsupp
  obtain ⟨hM1, hcop, -, hid⟩ := gcd_reduce (2 * c) M hM
  set M'' := M / Int.gcd (2 * c) M
  -- each correlation is a geometric series
  have hcorr : ∀ s : ℤ, ‖ClassicalIneq.corr w (Ico (0 : ℤ) (0 + N)) (1 * s)‖ ≤
      vmin N (((2 * c * s : ℤ) : ℝ) / M) := by
    intro s
    unfold ClassicalIneq.corr
    rw [one_mul, zero_add]
    have hsub : Ico (max 0 (-s)) (min (N : ℤ) (N - s)) ⊆ Ico (0 : ℤ) N := by
      intro j; simp only [mem_Ico]; omega
    rw [← sum_subset hsub (fun j hj hj' => by
      have : j + s ∉ Ico (0 : ℤ) N := by simp only [mem_Ico] at hj hj' ⊢; omega
      show w (j + s) * conj (w j) = 0
      simp only [hw]; rw [if_neg this, zero_mul])]
    have : ∀ j ∈ Ico (max 0 (-s)) (min (N : ℤ) (N - s)), w (j + s) * conj (w j) =
        e ((((c * s * (2 * n₀ + s)) : ℤ) : ℝ) / M + j * (((2 * c * s : ℤ) : ℝ) / M)) := by
      intro j hj
      have h1 : j + s ∈ Ico (0 : ℤ) N := by simp only [mem_Ico] at hj ⊢; omega
      have h2 : j ∈ Ico (0 : ℤ) N := hsub hj
      simp only [hw, if_pos h1, if_pos h2]
      rw [← e_neg, ← e_add]; congr 1; push_cast; ring
    rw [sum_congr rfl this]
    exact norm_geom_Ico _ _ N (by omega) _ _
  -- bound the Fejér sum
  have hfe : (ClassicalIneq.fejerCorr w (Ico (0 : ℤ) (0 + N)) 1 N).re ≤
      ∑ s ∈ Ioo (-(N : ℤ)) N, vmin N (((2 * c * s : ℤ) : ℝ) / M) := by
    unfold ClassicalIneq.fejerCorr
    refine le_trans (Complex.re_le_norm _) (le_trans (norm_sum_le _ _) (sum_le_sum fun s hs => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hw1 : |1 - |(s : ℝ)| / N| ≤ 1 := by
      have hs' := mem_Ioo.mp hs
      have : |(s : ℝ)| < N := by
        rw [abs_lt]; constructor <;> [exact_mod_cast hs'.1; exact_mod_cast hs'.2]
      have hNp : (0 : ℝ) < N := by exact_mod_cast hN
      rw [abs_le]; constructor
      · have : |(s : ℝ)| / N ≤ 1 := by rw [div_le_one hNp]; linarith
        linarith
      · have : 0 ≤ |(s : ℝ)| / N := by positivity
        linarith
    calc |1 - |(s : ℝ)| / N| * ‖ClassicalIneq.corr w (Ico (0 : ℤ) (0 + N)) (1 * s)‖
        ≤ 1 * vmin N (((2 * c * s : ℤ) : ℝ) / M) :=
          mul_le_mul hw1 (hcorr s) (norm_nonneg _) (by norm_num)
      _ = _ := one_mul _
  -- the sum over `|s| < N` is a linear residue sum
  have hlin : ∑ s ∈ Ioo (-(N : ℤ)) N, vmin N (((2 * c * s : ℤ) : ℝ) / M) ≤
      (((2 * N - 1 : ℕ) : ℝ) / M'' + 1) * (N + M'' * (1 + Real.log M'')) := by
    have hI : Ioo (-(N : ℤ)) N = Ico (-((N : ℤ) - 1)) (-((N : ℤ) - 1) + ((2 * N - 1 : ℕ) : ℤ)) := by
      ext z; simp only [mem_Ioo, mem_Ico]; omega
    rw [hI, sum_Ico_int_eq_range]
    have : ∀ i : ℕ, vmin N (((2 * c * (-((N : ℤ) - 1) + i) : ℤ) : ℝ) / M) =
        vmin N ((((2 * c / (Int.gcd (2 * c) M : ℤ)) * (-((N : ℤ) - 1) + i) : ℤ) : ℝ) / M'') := by
      intro i; rw [hid]
    simp_rw [this]
    exact sum_vmin_linear _ _ _ hM1 hcop _ N (by positivity)
  have hfac : (((N + 1 * (N - 1) : ℕ) : ℝ) / N) ≤ 2 := by
    have hNp : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_le_iff₀ hNp]; push_cast [Nat.cast_sub hN]; linarith
  have hnn := (ClassicalIneq.vdc_step_nonneg w 0 N 1 N hN hsupp).2
  calc ‖∑ j ∈ Ico (0 : ℤ) (0 + N), w j‖ ^ 2
      ≤ ((N + 1 * (N - 1) : ℕ) : ℝ) / N * (ClassicalIneq.fejerCorr w (Ico 0 (0 + N)) 1 N).re := hv
    _ ≤ 2 * (ClassicalIneq.fejerCorr w (Ico 0 (0 + N)) 1 N).re :=
        mul_le_mul_of_nonneg_right hfac hnn
    _ ≤ 2 * ((((2 * N - 1 : ℕ) : ℝ) / M'' + 1) * (N + M'' * (1 + Real.log M''))) := by
        gcongr; exact le_trans hfe hlin
    _ = _ := by ring

open scoped Classical in
/-- **Lemma `lem:quadB`(R2)** with explicit constants: Erdős–Turán (`et_finset_uniform`) plus
Weyl differencing (`quadB_weyl_bound`, via `vdc_step`).
For `d = n₀ + i`, `i < N` (`N ≍ D₁^{new}`), `gcd(A, M) = 1` (`M = M₁'`), and `Q = X^{5δ}` with
`H ≤ Q ≤ H + 1` (`H = H_ℰ`), `Δ ≤ 1/Q` (`Δ_B = X^{-36δ}`), `4Q³ ≤ M` (`M₁' ≥ X^{18.001δ}`),
`4Q³ ≤ N` (`D₁^{new} ≥ X^{24δ}`), `M Q² ≤ N²` (`M₁' ≤ (D₁^{new})² X^{-10δ}`):
`#{i < N : ‖A(n₀+i)²/M‖ ≤ Δ} ≤ N (10 + 4√(2 + log M)(1 + log H))/Q`,
i.e. bad fraction `≤ X^{-5δ}(10 + 4√(2 + log M)(1 + log H)) ≪ X^{-5δ}(log X)^{3/2}`, which is the
paper's `≪_g X^{-5δ}(log X)²`. Not covered: the condition `gcd(d, g) = 1` (the paper removes it by
Möbius inversion over `e | g`); here `d` runs over a full interval. The frequency `hA` enters
only through `gcd(2hA, M) ≤ 2h` (so the size of `A` plays no role, unlike the paper's term
`H_ℰA/M₁'`). -/
theorem quadB_R2_explicit (A n₀ : ℤ) (M N H : ℕ) (hM : 1 ≤ M) (hN : 1 ≤ N) (hH : 1 ≤ H)
    (hcop : IsCoprime A (M : ℤ)) (Δ Q : ℝ) (hΔ : 0 ≤ Δ) (hQ1 : 1 ≤ Q) (hHQ : (H : ℝ) ≤ Q)
    (hQH : Q ≤ H + 1) (hΔQ : Δ ≤ 1 / Q) (hQM : 4 * Q ^ 3 ≤ M) (hQN : 4 * Q ^ 3 ≤ N)
    (hMN : (M : ℝ) * Q ^ 2 ≤ N ^ 2) :
    (((range N).filter fun i : ℕ => nearInt Δ (((A * (n₀ + i) ^ 2 : ℤ) : ℝ) / M)).card : ℝ) ≤
      N * ((10 + 4 * Real.sqrt (2 + Real.log M) * (1 + Real.log H)) / Q) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hQ0 : 0 < Q := by linarith
  have hlM : 0 ≤ Real.log M := Real.log_nonneg hMr
  have hlH : 0 ≤ Real.log H := Real.log_nonneg (by exact_mod_cast hH)
  set W := 2 * Real.sqrt (2 + Real.log M) / Q with hWdef
  have hW0 : 0 ≤ W := by positivity
  have hcard : ((range N).card : ℝ) = N := by rw [card_range]
  have key := et_finset_uniform (range N) (fun i : ℕ => ((A * (n₀ + i) ^ 2 : ℤ) : ℝ) / M) Δ hΔ H hH
    W hW0 (by
      intro h hh
      rw [hcard]
      have hh1 : 1 ≤ h := (mem_Icc.mp hh).1
      have hhH : h ≤ H := (mem_Icc.mp hh).2
      set c : ℤ := (h : ℤ) * A
      have hsum : ∑ i ∈ range N, e (h * (((A * (n₀ + i) ^ 2 : ℤ) : ℝ) / M)) =
          ∑ i ∈ range N, e (((c * (n₀ + i) ^ 2 : ℤ) : ℝ) / M) := by
        refine sum_congr rfl fun i _ => ?_
        congr 1; simp only [c]; push_cast; ring
      rw [hsum]
      have hwb := quadB_weyl_bound c n₀ M hM N hN
      obtain ⟨hM1, -, hMM, -⟩ := gcd_reduce (2 * c) M hM
      set G := Int.gcd (2 * c) M
      set M'' := M / G
      have hGh : (G : ℝ) ≤ 2 * h := by
        have hpos : (0 : ℤ) < 2 * (h : ℤ) := by
          have : (1 : ℤ) ≤ h := by exact_mod_cast hh1
          omega
        have := gcd_mul_coprime_le (2 * (h : ℤ)) A M hpos hcop
        have e : 2 * c = (2 * (h : ℤ)) * A := by simp only [c]; ring
        rw [← e] at this
        exact_mod_cast this
      have hM''1 : (1 : ℝ) ≤ M'' := by exact_mod_cast hM1
      have hMM' : (M'' : ℝ) * G = M := by exact_mod_cast hMM
      have hG1 : (1 : ℝ) ≤ G := by
        have : 0 < G := Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast (show M ≠ 0 by omega))
        exact_mod_cast this
      have hM''M : (M'' : ℝ) ≤ M := by nlinarith
      have hhH' : (h : ℝ) ≤ H := by exact_mod_cast hhH
      have hinv : (1 : ℝ) / M'' ≤ 2 * H / M := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      have hlog : Real.log M'' ≤ Real.log M := Real.log_le_log (by linarith) hM''M
      have hlog0 : 0 ≤ Real.log M'' := Real.log_nonneg hM''1
      set L := 1 + Real.log M
      have A1 : ((2 * N - 1 : ℕ) : ℝ) / M'' ≤ 4 * N * H / M := by
        have : ((2 * N - 1 : ℕ) : ℝ) ≤ 2 * N := by
          have : 2 * N - 1 ≤ 2 * N := Nat.sub_le _ _
          exact_mod_cast this
        calc ((2 * N - 1 : ℕ) : ℝ) / M'' = ((2 * N - 1 : ℕ) : ℝ) * (1 / M'') := by ring
          _ ≤ (2 * N) * (2 * H / M) := mul_le_mul this hinv (by positivity) (by positivity)
          _ = 4 * N * H / M := by ring
      have A2 : (N : ℝ) + M'' * (1 + Real.log M'') ≤ N + M * L := by
        have : (M'' : ℝ) * (1 + Real.log M'') ≤ M * L :=
          mul_le_mul hM''M (by linarith) (by linarith) (by linarith)
        linarith
      have hB : 2 * (((2 * N - 1 : ℕ) : ℝ) / M'' + 1) * (N + M'' * (1 + Real.log M'')) ≤
          2 * (4 * N * H / M + 1) * (N + M * L) := by
        have := mul_le_mul (show ((2 * N - 1 : ℕ) : ℝ) / M'' + 1 ≤ 4 * N * H / M + 1 by linarith)
          A2 (by positivity) (by positivity)
        calc 2 * (((2 * N - 1 : ℕ) : ℝ) / M'' + 1) * (N + M'' * (1 + Real.log M''))
            = 2 * ((((2 * N - 1 : ℕ) : ℝ) / M'' + 1) * (N + M'' * (1 + Real.log M''))) := by ring
          _ ≤ 2 * ((4 * N * H / M + 1) * (N + M * L)) := by linarith
          _ = _ := by ring
      -- the four terms
      have hQ2 : Q ^ 2 ≤ Q ^ 3 := by
        calc Q ^ 2 = Q ^ 2 * 1 := by ring
          _ ≤ Q ^ 2 * Q := mul_le_mul_of_nonneg_left hQ1 (by positivity)
          _ = Q ^ 3 := by ring
      have hHQ2 : 4 * (H : ℝ) * Q ^ 2 ≤ 4 * Q ^ 3 := by
        have : (H : ℝ) * Q ^ 2 ≤ Q * Q ^ 2 := mul_le_mul_of_nonneg_right hHQ (by positivity)
        have e : Q * Q ^ 2 = Q ^ 3 := by ring
        linarith
      have hL0 : 0 ≤ L := by simp only [L]; linarith
      have t1 : 4 * (N : ℝ) ^ 2 * H / M ≤ N ^ 2 / Q ^ 2 := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]
        have h4 : 4 * (H : ℝ) * Q ^ 2 ≤ M := by linarith
        calc 4 * (N : ℝ) ^ 2 * H * Q ^ 2 = (N : ℝ) ^ 2 * (4 * H * Q ^ 2) := by ring
          _ ≤ (N : ℝ) ^ 2 * M := mul_le_mul_of_nonneg_left h4 (by positivity)
      have t2 : 4 * (N : ℝ) * H * L ≤ N ^ 2 * L / Q ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have h4 : 4 * (H : ℝ) * Q ^ 2 ≤ N := by linarith
        calc 4 * (N : ℝ) * H * L * Q ^ 2 = ((N : ℝ) * L) * (4 * H * Q ^ 2) := by ring
          _ ≤ ((N : ℝ) * L) * N := mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = N ^ 2 * L := by ring
      have t3 : (N : ℝ) ≤ N ^ 2 / Q ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have h3 : (0 : ℝ) ≤ Q ^ 3 := by positivity
        have h4 : Q ^ 2 ≤ (N : ℝ) := by linarith
        calc (N : ℝ) * Q ^ 2 ≤ (N : ℝ) * N := mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = N ^ 2 := by ring
      have t4 : (M : ℝ) * L ≤ N ^ 2 * L / Q ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        calc (M : ℝ) * L * Q ^ 2 = L * (M * Q ^ 2) := by ring
          _ ≤ L * N ^ 2 := mul_le_mul_of_nonneg_left hMN hL0
          _ = N ^ 2 * L := by ring
      have hexp : 2 * (4 * N * H / M + 1) * (N + M * L) =
          2 * (4 * (N : ℝ) ^ 2 * H / M + 4 * N * H * L + N + M * L) := by
        field_simp; ring
      have hfin : 2 * (4 * N * H / M + 1) * (N + M * L) ≤ (W * N) ^ 2 := by
        rw [hexp, hWdef]
        have hs : Real.sqrt (2 + Real.log M) ^ 2 = 2 + Real.log M := Real.sq_sqrt (by linarith)
        have : (2 * Real.sqrt (2 + Real.log M) / Q * N) ^ 2 = 4 * (2 + Real.log M) * N ^ 2 / Q ^ 2 := by
          rw [div_mul_eq_mul_div, div_pow, mul_pow, mul_pow, hs]; ring
        rw [this]
        have e2 : 4 * (2 + Real.log M) * (N : ℝ) ^ 2 / Q ^ 2 =
            2 * (N ^ 2 / Q ^ 2 + N ^ 2 * L / Q ^ 2 + N ^ 2 / Q ^ 2 + N ^ 2 * L / Q ^ 2) := by
          simp only [L]; field_simp; ring
        rw [e2]; linarith
      have hsq : ‖∑ i ∈ range N, e (((c * (n₀ + i) ^ 2 : ℤ) : ℝ) / M)‖ ^ 2 ≤ (W * N) ^ 2 :=
        le_trans hwb (le_trans hB hfin)
      have hWN : 0 ≤ W * N := by positivity
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hWN (by norm_num : (2 : ℕ) ≠ 0)).mp hsq)
  rw [hcard] at key
  refine le_trans key (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h8 : 8 / ((H : ℝ) + 1) ≤ 8 / Q := div_le_div_of_nonneg_left (by norm_num) hQ0 hQH
  have e2 : (10 + 4 * Real.sqrt (2 + Real.log M) * (1 + Real.log H)) / Q =
      2 * (1 / Q) + 8 / Q + 2 * W * (1 + Real.log H) := by
    rw [hWdef]; field_simp; ring
  rw [e2]
  have : 2 * Δ ≤ 2 * (1 / Q) := by linarith
  linarith

end D11Quadrants
end DigitSums

#print axioms DigitSums.D11Quadrants.et_nearInt_count
#print axioms DigitSums.D11Quadrants.et_nearInt_uniform
#print axioms DigitSums.D11Quadrants.et_finset_uniform
#print axioms DigitSums.D11Quadrants.R1_not_near
#print axioms DigitSums.D11Quadrants.R1_empty
#print axioms DigitSums.D11Quadrants.R1_empty_B
#print axioms DigitSums.D11Quadrants.R1_fails_M1_one
#print axioms DigitSums.D11Quadrants.k2_ET_bullet
#print axioms DigitSums.D11Quadrants.k2_frequency_identity
#print axioms DigitSums.D11Quadrants.k2_ET_bullet_final
#print axioms DigitSums.D11Quadrants.k2_margin_quadA
#print axioms DigitSums.D11Quadrants.k2_quadA_explicit
#print axioms DigitSums.D11Quadrants.j0_equi_count
#print axioms DigitSums.D11Quadrants.card_near_multiple_le
#print axioms DigitSums.D11Quadrants.quadB_R3_count
#print axioms DigitSums.D11Quadrants.quadA_R4_count
#print axioms DigitSums.D11Quadrants.norm_geom_vmin
#print axioms DigitSums.D11Quadrants.sum_vmin_residues
#print axioms DigitSums.D11Quadrants.sum_vmin_linear
#print axioms DigitSums.D11Quadrants.gcd_reduce
#print axioms DigitSums.D11Quadrants.quadC_weyl_bound
#print axioms DigitSums.D11Quadrants.quadC_R2_count
#print axioms DigitSums.D11Quadrants.quadC_R2_explicit
#print axioms DigitSums.D11Quadrants.quadB_weyl_bound
#print axioms DigitSums.D11Quadrants.quadB_R2_explicit
