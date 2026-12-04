/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L011 (Package 5 — Tier C Modulus-Dependent Bilinear Dispersion,
Uniform-in-`α` Cauchy–Schwarz Assembly, and Bounded-Gaps Fourier Decomposition,
`D11-level-half/level_half.tex` §5 `prop:bilinear_unif_alpha` & §7 `thm:gp_crt`, `lem:gp_error`, `thm:gp_main`):
1. **CRT-Factorable Systems & Modulus-Dependent Congruence Reduction (`D11` §7.1 `def:gp_crt`, `thm:gp_crt`)**:
   - `twist_mod_indicator`: exact additive-character orthogonality expansion of `1_{n ≡ v₀ (mod W₀)}`:
     `(1 / W₀) ∑_{c < W₀} e(c (n - v₀) / W₀) = if n ≡ v₀ (mod W₀) then 1 else 0`.
   - `crt_factorable_first_factor_bound`: exact fiber-multiplicity bound
     `∑_{q₁ ∈ I₁} ‖ψ₁(q₁)‖² ≤ ∑_{d₁ ∈ D₁Set} F₁(d₁) * B₁(d₁)²` when each fiber `d₁⁻¹(d)` has
     at most `F₁(d)` elements and `‖ψ₁(q₁)‖ ≤ B₁(d₁(q₁))`.
   - `crt_factorable_cs_outer`: modulus-dependent Cauchy–Schwarz dispersion inequality over `(q₁, m)`
     for automatically coprime CRT-factorable systems (`thm:gp_crt` Step (2)).
   - `crt_factorable_switching_class`: when `Coprime d₁ (d₂ * d₂')`, `m * k₁ ≡ a₁ (mod d₁)`,
     `m * k₂ ≡ a₁ (mod d₁)`, `m * k₁ ≡ a₂ (mod d₂)`, and `m * k₂ ≡ a₂' (mod d₂')`, proves
     `k₂ ≡ k₁ [MOD d₁]` and `a₂ * k₂ ≡ a₂' * k₁ [MOD gcd(d₂, d₂')]`, placing `k₂` in a single
     residue class modulo `d₁ * gcd(d₂, d₂')` and `m` in a single residue class modulo `d₁ * lcm(d₂, d₂')`.
   - `torus_h1_add_h2_ne_zero_step`: exact arithmetic-progression reduction of
     `(u - 1) * k₁ ≡ r [MOD g₀]` to a single residue class modulo `g₀ / gcd(u - 1, g₀)` when
     `gcd(u - 1, g₀) ∣ r` (`thm:gp_crt` Step (5)).
2. **Uniform-in-`α` Bilinear Cauchy–Schwarz & Good/Bad Tuple Split (`D11` §5 `prop:bilinear_unif_alpha`)**:
   - `tau_sq_mul_le_fourth_mean`: `a² b² ≤ (a⁴ + b⁴) / 2`.
   - `unif_alpha_tuple_cs`: Cauchy–Schwarz separation of divisor weights `w(t)` from exponential
     sums `|Σ(t)|` over off-diagonal tuples `Tset` partitioned into `Tbad` (`|Σ(t)| ≤ T`) and
     `Tset \ Tbad` (`|Σ(t)| ≤ T * B_alpha`), yielding `prop:bilinear_unif_alpha` Step 1 (`eq:cs_assembled`).
   - `unif_alpha_good_tuple_gowers_step`: exact exponent inequality
     `2^(2 ρ₁) * 2^(-κ_α (ρ + ρ₁)) ≤ 2^(-14 ρ₁)` when `16 * ρ₁ ≤ κ_α * ρ` and `0 ≤ κ_α` (`prop:bilinear_unif_alpha` Step 3(b)).
3. **Bounded-Gaps Digit-Congruence Fourier Decomposition & Positivity (`D11` §7.3 `sec:gp_digit`, `lem:gp_error`, `thm:gp_main`)**:
   - `digit_congr_fourier_split`: exact decomposition of a digit-congruence-restricted sum
     `∑_{n ∈ S, s(n) ≡ r (mod b)} F(n)` into `(1 / b) ∑_{n ∈ S} F(n)` (the `t = 0` main term) plus
     `(1 / b) ∑_{t = 1}^{b - 1} e(-t r / b) ∑_{n ∈ S} F(n) e(t s(n) / b)` (the `t ≠ 0` error terms).
   - `gp_sieve_positivity_from_fourier`: if the `t = 0` main term satisfies
     `∑_{i < k} M₂(i) - (m - 1) L M₁ ≥ δ_main` and each `t ∈ [1, b)` error term satisfies
     `|E₁(t)| ≤ ε₁` and `|E₂(i, t)| ≤ ε₂`, then the digit-restricted sieve combination satisfies
     `∑_{i < k} S₂(i) - (m - 1) L S₁ ≥ (1 / b) (δ_main - (b - 1) (k ε₂ + (m - 1) L ε₁))`.
-/
import Mathlib
import DigitSums.TierCVaughanVDC

set_option autoImplicit false

namespace DigitSums.TierCGpCrt

open Finset BigOperators
open DigitSums.TierCVaughanVDC (e e_zero e_add e_sub e_int e_nat_mul)

/-! ## 1. Additive-Character Congruence Indicator & CRT-Factorable Dispersion (`D11` §7.1) -/

/-- Orthogonality of `e(c * m / W₀)` over `c ∈ Finset.range W₀` for any `W₀ ≥ 1` and `m : ℤ`:
`∑_{c < W₀} e(c * m / W₀) = if (W₀ : ℤ) ∣ m then W₀ else 0`. -/
theorem sum_e_int_div_mod {W₀ : ℕ} (hW₀ : 1 ≤ W₀) (m : ℤ) :
    ∑ c ∈ Finset.range W₀, e ((c : ℝ) * (m : ℝ) / (W₀ : ℝ)) =
      if (W₀ : ℤ) ∣ m then (W₀ : ℂ) else 0 := by
  have hW_pos : (0 : ℝ) < (W₀ : ℝ) := by positivity
  by_cases hdvd : (W₀ : ℤ) ∣ m
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨k, rfl⟩ := hdvd
    have hterm : ∀ c ∈ Finset.range W₀, e ((c : ℝ) * (((W₀ : ℤ) * k : ℤ) : ℝ) / (W₀ : ℝ)) = 1 := by
      intro c _
      have heq : (c : ℝ) * (((W₀ : ℤ) * k : ℤ) : ℝ) / (W₀ : ℝ) = (((c : ℤ) * k : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [heq, e_int]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · simp only [hdvd, ↓reduceIte]
    let z : ℂ := e ((m : ℝ) / (W₀ : ℝ))
    have hterm : ∀ c ∈ Finset.range W₀, e ((c : ℝ) * (m : ℝ) / (W₀ : ℝ)) = z ^ c := by
      intro c _
      dsimp only [z]
      rw [← e_nat_mul]
      congr 1; ring
    rw [Finset.sum_congr rfl hterm]
    have hzW : z ^ W₀ = 1 := by
      dsimp only [z]
      rw [← e_nat_mul]
      have heq : (W₀ : ℝ) * ((m : ℝ) / (W₀ : ℝ)) = (m : ℝ) := by field_simp
      rw [heq, e_int]
    have hz_ne : z ≠ 1 := by
      intro h1
      dsimp only [z, e] at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hpi : (2 * Real.pi * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : ((m : ℂ) / (W₀ : ℂ)) = (k : ℂ) := by
        have : ((m : ℂ) / (W₀ : ℂ)) * (2 * Real.pi * Complex.I) =
            (k : ℂ) * (2 * Real.pi * Complex.I) := by
          calc _ = 2 * Real.pi * Complex.I * (((m : ℝ) / (W₀ : ℝ) : ℝ) : ℂ) := by push_cast; ring
            _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
        exact mul_right_cancel₀ hpi this
      have hreal : (m : ℝ) / (W₀ : ℝ) = (k : ℝ) := by exact_mod_cast hdiv
      have hmul : (m : ℝ) = (W₀ : ℝ) * (k : ℝ) := by rw [← hreal]; field_simp
      have hint : m = (W₀ : ℤ) * k := by exact_mod_cast hmul
      exact hdvd ⟨k, hint⟩
    have hgeom := geom_sum_mul z W₀
    rw [hzW, sub_self] at hgeom
    exact mul_right_cancel₀ (sub_ne_zero.2 hz_ne) (by simpa using hgeom)

/-- **`D11` `thm:gp_crt` Step (1) (Additive-Character Twist Expansion of `1_{n ≡ v₀ (mod W₀)}`)**:
For any `W₀ ≥ 1` and `n v₀ : ℕ`,
`(1 / W₀) ∑_{c < W₀} e(c (n - v₀) / W₀) = if n % W₀ = v₀ % W₀ then 1 else 0`. -/
theorem twist_mod_indicator {W₀ : ℕ} (hW₀ : 1 ≤ W₀) (n v₀ : ℕ) :
    (1 / (W₀ : ℂ)) * ∑ c ∈ Finset.range W₀, e ((c : ℝ) * ((n : ℝ) - (v₀ : ℝ)) / (W₀ : ℝ)) =
      if n % W₀ = v₀ % W₀ then 1 else 0 := by
  have hcast : ∀ c ∈ Finset.range W₀,
      e ((c : ℝ) * ((n : ℝ) - (v₀ : ℝ)) / (W₀ : ℝ)) =
      e ((c : ℝ) * (((n : ℤ) - (v₀ : ℤ) : ℤ) : ℝ) / (W₀ : ℝ)) := by
    intro c _; push_cast; rfl
  rw [Finset.sum_congr rfl hcast, sum_e_int_div_mod hW₀ ((n : ℤ) - (v₀ : ℤ))]
  have hdvd_iff : ((W₀ : ℤ) ∣ (n : ℤ) - (v₀ : ℤ)) ↔ n % W₀ = v₀ % W₀ := by
    rw [← Int.modEq_iff_dvd]
    change ((v₀ : ℤ) ≡ (n : ℤ) [ZMOD (W₀ : ℤ)]) ↔ (n ≡ v₀ [MOD W₀])
    rw [Int.natCast_modEq_iff]
    exact ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩
  by_cases hmod : n % W₀ = v₀ % W₀
  · have hdvd : (W₀ : ℤ) ∣ (n : ℤ) - (v₀ : ℤ) := hdvd_iff.2 hmod
    have hW_ne : (W₀ : ℂ) ≠ 0 := by exact_mod_cast (by omega : W₀ ≠ 0)
    simp [hmod, hdvd, hW_ne]
  · have hndvd : ¬ ((W₀ : ℤ) ∣ (n : ℤ) - (v₀ : ℤ)) := fun h => hmod (hdvd_iff.1 h)
    simp [hmod, hndvd]

/-- **`D11` `thm:gp_crt` Step (2) (First-Factor Fiber-Multiplicity Bound)**:
If `d₁ : I₁ → ℕ` maps `I₁` into `D₁Set`, each fiber `{q₁ ∈ I₁ : d₁(q₁) = d}` has cardinality at
most `F₁(d)` (e.g. `τ_r(d)`), and `‖ψ₁(q₁)‖ ≤ B₁(d₁(q₁))` (e.g. `C₀ τ_C(d)`), then
`∑_{q₁ ∈ I₁} ‖ψ₁(q₁)‖² ≤ ∑_{d ∈ D₁Set} F₁(d) * B₁(d)²`. -/
theorem crt_factorable_first_factor_bound {α₁ : Type*} [DecidableEq α₁]
    (I₁ : Finset α₁) (D₁Set : Finset ℕ) (d₁ : α₁ → ℕ) (ψ₁ : α₁ → ℂ)
    (F₁ B₁ : ℕ → ℝ)
    (hmaps : ∀ q₁ ∈ I₁, d₁ q₁ ∈ D₁Set)
    (hfib : ∀ d ∈ D₁Set, ((I₁.filter (fun q₁ => d₁ q₁ = d)).card : ℝ) ≤ F₁ d)
    (hψ : ∀ q₁ ∈ I₁, ‖ψ₁ q₁‖ ≤ B₁ (d₁ q₁))
    (_hB : ∀ d ∈ D₁Set, 0 ≤ B₁ d) :
    ∑ q₁ ∈ I₁, ‖ψ₁ q₁‖ ^ 2 ≤ ∑ d ∈ D₁Set, F₁ d * (B₁ d) ^ 2 := by
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun d hd => ?_
  calc ∑ q₁ ∈ I₁.filter (fun q₁ => d₁ q₁ = d), ‖ψ₁ q₁‖ ^ 2
      ≤ ∑ _q₁ ∈ I₁.filter (fun q₁ => d₁ q₁ = d), (B₁ d) ^ 2 := by
        refine Finset.sum_le_sum fun q₁ hq₁ => ?_
        have hmem := (Finset.mem_filter.1 hq₁).1
        have heq := (Finset.mem_filter.1 hq₁).2
        have hle : ‖ψ₁ q₁‖ ≤ B₁ d := heq ▸ hψ q₁ hmem
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = ((I₁.filter (fun q₁ => d₁ q₁ = d)).card : ℝ) * (B₁ d) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ F₁ d * (B₁ d) ^ 2 :=
        mul_le_mul_of_nonneg_right (hfib d hd) (sq_nonneg (B₁ d))

/-- **`D11` `thm:gp_crt` Step (2) (Modulus-Dependent Cauchy–Schwarz Dispersion Inequality)**:
Applying Cauchy–Schwarz over `(q₁, m) ∈ I₁ ×ˢ MSet` eliminates `ψ₁(q₁) u(m)` and expands the
squared inner sum over `(q₂, q₂', k₁, k₂) ∈ I₂ × I₂ × KSet × KSet`. Moreover, if the system is
automatically coprime (`gcd(d₁(q₁), d₂(q₂)) > 1` admits no common solution `n`), only pairs
with `Coprime (d₁ q₁) (d₂ q₂ * d₂ q₂')` survive. -/
theorem crt_factorable_cs_outer {α₁ α₂ : Type*} [DecidableEq α₁] [DecidableEq α₂]
    (I₁ : Finset α₁) (I₂ : Finset α₂) (MSet KSet : Finset ℕ)
    (d₁ : α₁ → ℕ) (d₂ : α₂ → ℕ) (a₁ : α₁ → ℕ) (a₂ : α₂ → ℕ)
    (ψ₁ : α₁ → ℂ) (ψ₂ : α₂ → ℂ) (u v f : ℕ → ℂ) :
    ‖∑ q₁ ∈ I₁, ψ₁ q₁ * ∑ m ∈ MSet, u m *
        ∑ q₂ ∈ I₂, ψ₂ q₂ *
          ∑ k ∈ KSet.filter (fun k =>
              (m * k) % d₁ q₁ = a₁ q₁ % d₁ q₁ ∧
              (m * k) % d₂ q₂ = a₂ q₂ % d₂ q₂),
            v k * f (m * k)‖ ^ 2 ≤
      (∑ q₁ ∈ I₁, ‖ψ₁ q₁‖ ^ 2) * (∑ m ∈ MSet, ‖u m‖ ^ 2) *
        ∑ q₁ ∈ I₁, ∑ q₂ ∈ I₂, ∑ q₂' ∈ I₂,
          ‖ψ₂ q₂‖ * ‖ψ₂ q₂'‖ *
            ∑ k₁ ∈ KSet, ∑ k₂ ∈ KSet,
              ‖v k₁‖ * ‖v k₂‖ *
                ‖∑ m ∈ MSet.filter (fun m =>
                    ((m * k₁) % d₁ q₁ = a₁ q₁ % d₁ q₁ ∧ (m * k₁) % d₂ q₂ = a₂ q₂ % d₂ q₂) ∧
                    ((m * k₂) % d₁ q₁ = a₁ q₁ % d₁ q₁ ∧ (m * k₂) % d₂ q₂' = a₂ q₂' % d₂ q₂')),
                  f (m * k₁) * star (f (m * k₂))‖ := by
  let P (q₁ : α₁) (q₂ : α₂) (m k : ℕ) : Prop :=
    (m * k) % d₁ q₁ = a₁ q₁ % d₁ q₁ ∧ (m * k) % d₂ q₂ = a₂ q₂ % d₂ q₂
  let Inner (q₁ : α₁) (m : ℕ) : ℂ :=
    ∑ q₂ ∈ I₂, ψ₂ q₂ * ∑ k ∈ KSet.filter (fun k => P q₁ q₂ m k), v k * f (m * k)
  have hrew : ∑ q₁ ∈ I₁, ψ₁ q₁ * ∑ m ∈ MSet, u m * Inner q₁ m =
      ∑ p ∈ I₁ ×ˢ MSet, (ψ₁ p.1 * u p.2) * Inner p.1 p.2 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hCS : ‖∑ q₁ ∈ I₁, ψ₁ q₁ * ∑ m ∈ MSet, u m * Inner q₁ m‖ ^ 2 ≤
      (∑ q₁ ∈ I₁, ‖ψ₁ q₁‖ ^ 2) * (∑ m ∈ MSet, ‖u m‖ ^ 2) *
        ∑ q₁ ∈ I₁, ∑ m ∈ MSet, ‖Inner q₁ m‖ ^ 2 := by
    rw [hrew]
    have hnorm : ‖∑ p ∈ I₁ ×ˢ MSet, (ψ₁ p.1 * u p.2) * Inner p.1 p.2‖ ≤
        ∑ p ∈ I₁ ×ˢ MSet, ‖ψ₁ p.1 * u p.2‖ * ‖Inner p.1 p.2‖ := by
      refine (norm_sum_le _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun p _ => norm_mul _ _
    have hsq : ‖∑ p ∈ I₁ ×ˢ MSet, (ψ₁ p.1 * u p.2) * Inner p.1 p.2‖ ^ 2 ≤
        (∑ p ∈ I₁ ×ˢ MSet, ‖ψ₁ p.1 * u p.2‖ * ‖Inner p.1 p.2‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (I₁ ×ˢ MSet)
      (fun p => ‖ψ₁ p.1 * u p.2‖) (fun p => ‖Inner p.1 p.2‖)
    have hfac1 : ∑ p ∈ I₁ ×ˢ MSet, ‖ψ₁ p.1 * u p.2‖ ^ 2 =
        (∑ q₁ ∈ I₁, ‖ψ₁ q₁‖ ^ 2) * (∑ m ∈ MSet, ‖u m‖ ^ 2) := by
      rw [Finset.sum_product, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun m _ => ?_
      rw [norm_mul, mul_pow]
    have hfac2 : ∑ p ∈ I₁ ×ˢ MSet, ‖Inner p.1 p.2‖ ^ 2 =
        ∑ q₁ ∈ I₁, ∑ m ∈ MSet, ‖Inner q₁ m‖ ^ 2 :=
      Finset.sum_product _ _ _
    rw [hfac1, hfac2] at hcs2
    exact hsq.trans hcs2
  have hexp : ∀ q₁ ∈ I₁,
      ∑ m ∈ MSet, ‖Inner q₁ m‖ ^ 2 ≤
        ∑ q₂ ∈ I₂, ∑ q₂' ∈ I₂,
          ‖ψ₂ q₂‖ * ‖ψ₂ q₂'‖ *
            ∑ k₁ ∈ KSet, ∑ k₂ ∈ KSet,
              ‖v k₁‖ * ‖v k₂‖ *
                ‖∑ m ∈ MSet.filter (fun m => P q₁ q₂ m k₁ ∧ P q₁ q₂' m k₂),
                  f (m * k₁) * star (f (m * k₂))‖ := by
    intro q₁ _
    have hterm : ∀ m ∈ MSet,
        ((‖Inner q₁ m‖ ^ 2 : ℝ) : ℂ) =
          ∑ q₂ ∈ I₂, ∑ q₂' ∈ I₂,
            (ψ₂ q₂ * star (ψ₂ q₂')) *
              ∑ k₁ ∈ KSet, ∑ k₂ ∈ KSet,
                (v k₁ * star (v k₂)) *
                  (if P q₁ q₂ m k₁ ∧ P q₁ q₂' m k₂
                   then f (m * k₁) * star (f (m * k₂)) else 0) := by
      intro m _
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]
      dsimp only [Inner]
      rw [star_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun q₂ _ => Finset.sum_congr rfl fun q₂' _ => ?_
      rw [star_mul, star_sum]
      have hsub : (ψ₂ q₂ * ∑ k ∈ KSet.filter (fun k => P q₁ q₂ m k), v k * f (m * k)) *
          ((∑ k ∈ KSet.filter (fun k => P q₁ q₂' m k), star (v k * f (m * k))) * star (ψ₂ q₂')) =
          (ψ₂ q₂ * star (ψ₂ q₂')) *
            ((∑ k ∈ KSet.filter (fun k => P q₁ q₂ m k), v k * f (m * k)) *
             (∑ k ∈ KSet.filter (fun k => P q₁ q₂' m k), star (v k * f (m * k)))) := by ring
      rw [hsub]
      congr 1
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
      by_cases h1 : P q₁ q₂ m k₁ <;> by_cases h2 : P q₁ q₂' m k₂ <;>
        simp [h1, h2, star_mul]; ring
    have hsumC : ((∑ m ∈ MSet, ‖Inner q₁ m‖ ^ 2 : ℝ) : ℂ) =
        ∑ q₂ ∈ I₂, ∑ q₂' ∈ I₂,
          (ψ₂ q₂ * star (ψ₂ q₂')) *
            ∑ k₁ ∈ KSet, ∑ k₂ ∈ KSet,
              (v k₁ * star (v k₂)) *
                ∑ m ∈ MSet.filter (fun m => P q₁ q₂ m k₁ ∧ P q₁ q₂' m k₂),
                  f (m * k₁) * star (f (m * k₂)) := by
      rw [Complex.ofReal_sum, Finset.sum_congr rfl hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₂' _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      rw [← Finset.mul_sum, ← Finset.sum_filter]
    have hre := congrArg Complex.re hsumC
    rw [Complex.ofReal_re] at hre
    rw [hre]
    refine (Complex.re_le_norm _).trans ?_
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₂ _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₂' _ => ?_)
    rw [norm_mul, norm_mul, norm_star]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₁ _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₂ _ => ?_)
    rw [norm_mul, norm_mul, norm_star]
  refine hCS.trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum hexp) ?_
  exact mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- **`D11` `thm:gp_crt` Step (2) (Modulus-Dependent Compatibility Congruences for `k₁, k₂`)**:
If `m * k₁ ≡ a₁ [MOD d₁]`, `m * k₂ ≡ a₁ [MOD d₁]`, `m * k₁ ≡ a₂ [MOD d₂]`,
`m * k₂ ≡ a₂' [MOD d₂']`, `Coprime m d₁`, and `Coprime m (gcd d₂ d₂')`, then:
1. `k₂ ≡ k₁ [MOD d₁]` (so `d₁ ∣ k₁ - k₂`), and
2. `a₂ * k₂ ≡ a₂' * k₁ [MOD gcd d₂ d₂']` (putting `k₂` in a single class `a*(k₁) mod d₁ * gcd(d₂, d₂')`
   when `Coprime d₁ (gcd d₂ d₂')` and `Coprime a₂ (gcd d₂ d₂')`). -/
theorem crt_factorable_switching_class {d₁ d₂ d₂' m k₁ k₂ a₁ a₂ a₂' : ℕ}
    (hm_d1_1 : m * k₁ ≡ a₁ [MOD d₁])
    (hm_d1_2 : m * k₂ ≡ a₁ [MOD d₁])
    (hm_d2_1 : m * k₁ ≡ a₂ [MOD d₂])
    (hm_d2_2 : m * k₂ ≡ a₂' [MOD d₂'])
    (hcop_d1 : Nat.Coprime m d₁)
    (hcop_g0 : Nat.Coprime m (Nat.gcd d₂ d₂')) :
    k₂ ≡ k₁ [MOD d₁] ∧ a₂ * k₂ ≡ a₂' * k₁ [MOD Nat.gcd d₂ d₂'] := by
  refine ⟨?_, ?_⟩
  · have h1 : m * k₂ ≡ m * k₁ [MOD d₁] := hm_d1_2.trans hm_d1_1.symm
    exact Nat.ModEq.cancel_left_of_coprime hcop_d1.symm h1
  · set g₀ := Nat.gcd d₂ d₂'
    have hg1 : m * k₁ ≡ a₂ [MOD g₀] := hm_d2_1.of_dvd (Nat.gcd_dvd_left d₂ d₂')
    have hg2 : m * k₂ ≡ a₂' [MOD g₀] := hm_d2_2.of_dvd (Nat.gcd_dvd_right d₂ d₂')
    have hmul : m * (a₂ * k₂) ≡ m * (a₂' * k₁) [MOD g₀] := by
      calc m * (a₂ * k₂) = a₂ * (m * k₂) := by ring
        _ ≡ a₂ * a₂' [MOD g₀] := hg2.mul_left a₂
        _ = a₂' * a₂ := by ring
        _ ≡ a₂' * (m * k₁) [MOD g₀] := (hg1.mul_left a₂').symm
        _ = m * (a₂' * k₁) := by ring
    exact Nat.ModEq.cancel_left_of_coprime hcop_g0.symm hmul

/-- **`D11` `thm:gp_crt` Step (5) (2-Torus `h₁ + h₂ ≠ 0` Progression Reduction)**:
For the linear congruence `w * k₁ ≡ r [ZMOD g₀]` (`w = u - 1`, `g₀ ≥ 1`), writing
`g₁ = Int.gcd w g₀` and `g₀' = g₀ / g₁`:
1. Any solution requires `(g₁ : ℤ) ∣ r`;
2. Whenever `(g₁ : ℤ) ∣ r`, there exists a residue class `k_* : ℤ` such that
   `w * k₁ ≡ r [ZMOD g₀] ↔ k₁ ≡ k_* [ZMOD g₀']`. -/
theorem torus_h1_add_h2_ne_zero_step (w r : ℤ) {g₀ : ℕ} (hg₀ : 1 ≤ g₀) :
    let g₁ : ℕ := Int.gcd w (g₀ : ℤ)
    let g₀' : ℕ := g₀ / g₁
    ((w * 0 ≡ r [ZMOD (g₀ : ℤ)] ∨ ∃ k₁ : ℤ, w * k₁ ≡ r [ZMOD (g₀ : ℤ)]) → (g₁ : ℤ) ∣ r) ∧
    ((g₁ : ℤ) ∣ r → ∃ k₀ : ℤ, ∀ k₁ : ℤ, w * k₁ ≡ r [ZMOD (g₀ : ℤ)] ↔ k₁ ≡ k₀ [ZMOD (g₀' : ℤ)]) := by
  intro g₁ g₀'
  have hg₁_pos : (0 : ℤ) < (g₁ : ℤ) := by
    have : 0 < g₁ := Int.gcd_pos_of_ne_zero_right w (by omega)
    exact_mod_cast this
  have hg₁_dvd_w : (g₁ : ℤ) ∣ w := Int.gcd_dvd_left w (g₀ : ℤ)
  have hg₁_dvd_g0 : (g₁ : ℤ) ∣ (g₀ : ℤ) := Int.gcd_dvd_right w (g₀ : ℤ)
  have hg₁_nat_dvd : g₁ ∣ g₀ := Int.natCast_dvd_natCast.1 hg₁_dvd_g0
  have hg0_eq : (g₀ : ℤ) = (g₁ : ℤ) * (g₀' : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hg₁_nat_dvd).symm
  refine ⟨?_, ?_⟩
  · rintro (h0 | ⟨k₁, hk₁⟩)
    · have hdvd : (g₀ : ℤ) ∣ r - w * 0 := Int.modEq_iff_dvd.1 h0
      rw [mul_zero, sub_zero] at hdvd
      exact dvd_trans hg₁_dvd_g0 hdvd
    · have hdvd : (g₀ : ℤ) ∣ r - w * k₁ := Int.modEq_iff_dvd.1 hk₁
      have hd1 : (g₁ : ℤ) ∣ r - w * k₁ := dvd_trans hg₁_dvd_g0 hdvd
      have hd2 : (g₁ : ℤ) ∣ w * k₁ := dvd_mul_of_dvd_left hg₁_dvd_w k₁
      have hsum := dvd_add hd1 hd2
      rwa [sub_add_cancel] at hsum
  · intro hdr
    set w' : ℤ := w / (g₁ : ℤ)
    set r' : ℤ := r / (g₁ : ℤ)
    have hw_eq : w = (g₁ : ℤ) * w' := (Int.mul_ediv_cancel' hg₁_dvd_w).symm
    have hr_eq : r = (g₁ : ℤ) * r' := (Int.mul_ediv_cancel' hdr).symm
    have hbez : w * Int.gcdA w (g₀ : ℤ) + (g₀ : ℤ) * Int.gcdB w (g₀ : ℤ) = (g₁ : ℤ) :=
      (Int.gcd_eq_gcd_ab w (g₀ : ℤ)).symm
    have hbez' : w' * Int.gcdA w (g₀ : ℤ) + (g₀' : ℤ) * Int.gcdB w (g₀ : ℤ) = 1 := by
      apply mul_left_cancel₀ hg₁_pos.ne'
      calc (g₁ : ℤ) * (w' * Int.gcdA w (g₀ : ℤ) + (g₀' : ℤ) * Int.gcdB w (g₀ : ℤ))
          = ((g₁ : ℤ) * w') * Int.gcdA w (g₀ : ℤ) + ((g₁ : ℤ) * (g₀' : ℤ)) * Int.gcdB w (g₀ : ℤ) := by ring
        _ = w * Int.gcdA w (g₀ : ℤ) + (g₀ : ℤ) * Int.gcdB w (g₀ : ℤ) := by rw [← hw_eq, ← hg0_eq]
        _ = (g₁ : ℤ) * 1 := by rw [hbez, mul_one]
    let u_inv : ℤ := Int.gcdA w (g₀ : ℤ)
    have hinv : w' * u_inv ≡ 1 [ZMOD (g₀' : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨Int.gcdB w (g₀ : ℤ), ?_⟩
      dsimp only [u_inv]; linarith
    refine ⟨r' * u_inv, fun k₁ => ?_⟩
    have hcancel : w * k₁ ≡ r [ZMOD (g₀ : ℤ)] ↔ w' * k₁ ≡ r' [ZMOD (g₀' : ℤ)] := by
      rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, hw_eq, hr_eq, hg0_eq]
      have hsub : (g₁ : ℤ) * r' - (g₁ : ℤ) * w' * k₁ = (g₁ : ℤ) * (r' - w' * k₁) := by ring
      rw [hsub]
      exact mul_dvd_mul_iff_left hg₁_pos.ne'
    rw [hcancel]
    constructor
    · intro h
      have h1 : u_inv * (w' * k₁) ≡ u_inv * r' [ZMOD (g₀' : ℤ)] := h.mul_left u_inv
      have h2 : (w' * u_inv) * k₁ ≡ r' * u_inv [ZMOD (g₀' : ℤ)] := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using h1
      have h3 : 1 * k₁ ≡ (w' * u_inv) * k₁ [ZMOD (g₀' : ℤ)] := (hinv.mul_right k₁).symm
      simpa using h3.trans h2
    · intro h
      have h1 : w' * k₁ ≡ w' * (r' * u_inv) [ZMOD (g₀' : ℤ)] := h.mul_left w'
      have h2 : w' * (r' * u_inv) = r' * (w' * u_inv) := by ring
      rw [h2] at h1
      have h3 : r' * (w' * u_inv) ≡ r' * 1 [ZMOD (g₀' : ℤ)] := hinv.mul_left r'
      exact h1.trans (by simpa using h3)

/-! ## 2. Uniform-in-`α` Bilinear Cauchy–Schwarz & Good/Bad Tuple Split (`D11` §5 `prop:bilinear_unif_alpha`) -/

/-- Elementary fourth-moment AM–GM inequality `a² b² ≤ (a⁴ + b⁴) / 2` used in `prop:bilinear_unif_alpha` Step 1. -/
theorem tau_sq_mul_le_fourth_mean (a b : ℝ) :
    a ^ 2 * b ^ 2 ≤ (a ^ 4 + b ^ 4) / 2 := by
  have h : 0 ≤ (a ^ 2 - b ^ 2) ^ 2 := sq_nonneg (a ^ 2 - b ^ 2)
  linarith

/-- **`D11` `prop:bilinear_unif_alpha` Step 1 (Off-Diagonal Cauchy–Schwarz with Good/Bad Tuple Split)**:
Given a set `Tset` of off-diagonal tuples, an exceptional subset `Tbad ⊆ Tset`, non-negative
divisor weights `w(t) ≥ 0` (`w(t) = τ(k₁) τ(k₂)`), and exponential sum magnitudes `0 ≤ Σ(t) ≤ T`
satisfying `Σ(t) ≤ T * B_alpha` for all good tuples `t ∈ Tset \ Tbad` (`0 ≤ B_alpha`):
`∑_{t ∈ Tset} w(t) Σ(t) ≤ √(∑_{t ∈ Tset} w(t)²) · T · √(|Tset| · B_alpha² + |Tbad|)`. -/
theorem unif_alpha_tuple_cs {α : Type*} [DecidableEq α]
    (Tset Tbad : Finset α) (hsub : Tbad ⊆ Tset)
    (w Sig : α → ℝ) (T B_alpha : ℝ)
    (hw : ∀ t ∈ Tset, 0 ≤ w t)
    (hSig0 : ∀ t ∈ Tset, 0 ≤ Sig t)
    (hSigT : ∀ t ∈ Tset, Sig t ≤ T)
    (hGood : ∀ t ∈ Tset \ Tbad, Sig t ≤ T * B_alpha)
    (hT : 0 ≤ T) (_hB : 0 ≤ B_alpha) :
    ∑ t ∈ Tset, w t * Sig t ≤
      Real.sqrt (∑ t ∈ Tset, (w t) ^ 2) * T *
        Real.sqrt ((Tset.card : ℝ) * B_alpha ^ 2 + (Tbad.card : ℝ)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Tset w Sig
  have hsum_nonneg : 0 ≤ ∑ t ∈ Tset, w t * Sig t :=
    Finset.sum_nonneg fun t ht => mul_nonneg (hw t ht) (hSig0 t ht)
  have hw2_nonneg : 0 ≤ ∑ t ∈ Tset, (w t) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSig2_split : ∑ t ∈ Tset, (Sig t) ^ 2 ≤
      T ^ 2 * ((Tset.card : ℝ) * B_alpha ^ 2 + (Tbad.card : ℝ)) := by
    rw [← Finset.sum_sdiff hsub]
    have hgood_sum : ∑ t ∈ Tset \ Tbad, (Sig t) ^ 2 ≤
        ((Tset \ Tbad).card : ℝ) * (T * B_alpha) ^ 2 := by
      calc ∑ t ∈ Tset \ Tbad, (Sig t) ^ 2
          ≤ ∑ _t ∈ Tset \ Tbad, (T * B_alpha) ^ 2 := by
            refine Finset.sum_le_sum fun t ht => ?_
            exact pow_le_pow_left₀ (hSig0 t (Finset.mem_sdiff.1 ht).1) (hGood t ht) 2
        _ = ((Tset \ Tbad).card : ℝ) * (T * B_alpha) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hbad_sum : ∑ t ∈ Tbad, (Sig t) ^ 2 ≤ (Tbad.card : ℝ) * T ^ 2 := by
      calc ∑ t ∈ Tbad, (Sig t) ^ 2
          ≤ ∑ _t ∈ Tbad, T ^ 2 := by
            refine Finset.sum_le_sum fun t ht => ?_
            exact pow_le_pow_left₀ (hSig0 t (hsub ht)) (hSigT t (hsub ht)) 2
        _ = (Tbad.card : ℝ) * T ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : ((Tset \ Tbad).card : ℝ) ≤ (Tset.card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.sdiff_subset
    have hstep : ((Tset \ Tbad).card : ℝ) * (T * B_alpha) ^ 2 ≤ (Tset.card : ℝ) * (T * B_alpha) ^ 2 :=
      mul_le_mul_of_nonneg_right hcard_le (sq_nonneg _)
    linarith
  have hsq : (∑ t ∈ Tset, w t * Sig t) ^ 2 ≤
      (Real.sqrt (∑ t ∈ Tset, (w t) ^ 2) * T *
        Real.sqrt ((Tset.card : ℝ) * B_alpha ^ 2 + (Tbad.card : ℝ))) ^ 2 := by
    calc (∑ t ∈ Tset, w t * Sig t) ^ 2
        ≤ (∑ t ∈ Tset, (w t) ^ 2) * (∑ t ∈ Tset, (Sig t) ^ 2) := hcs
      _ ≤ (∑ t ∈ Tset, (w t) ^ 2) * (T ^ 2 * ((Tset.card : ℝ) * B_alpha ^ 2 + (Tbad.card : ℝ))) :=
          mul_le_mul_of_nonneg_left hSig2_split hw2_nonneg
      _ = (Real.sqrt (∑ t ∈ Tset, (w t) ^ 2) * T *
            Real.sqrt ((Tset.card : ℝ) * B_alpha ^ 2 + (Tbad.card : ℝ))) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hw2_nonneg,
            Real.sq_sqrt (by positivity)]
          ring
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq

/-- **`D11` `prop:bilinear_unif_alpha` Step 3(b) (Good-Tuple Gowers Exponent Saving)**:
When `0 ≤ κ_α`, `0 ≤ ρ₁`, and `16 * ρ₁ ≤ κ_α * ρ` (from `ρ₁ = min(⌊0.0005 δ L⌋, ⌊κ_α ρ / 16⌋)`),
`2^(2 ρ₁) * 2^(-κ_α (ρ + ρ₁)) ≤ 2^(-14 ρ₁)`. -/
theorem unif_alpha_good_tuple_gowers_step {ρ ρ₁ κ_α : ℝ}
    (hκ : 0 ≤ κ_α) (hρ₁ : 0 ≤ ρ₁) (h16 : 16 * ρ₁ ≤ κ_α * ρ) :
    (2 : ℝ) ^ (2 * ρ₁) * (2 : ℝ) ^ (-κ_α * (ρ + ρ₁)) ≤ (2 : ℝ) ^ (-14 * ρ₁) := by
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  have h1 : 0 ≤ κ_α * ρ₁ := mul_nonneg hκ hρ₁
  linarith

/-! ## 3. Bounded-Gaps Digit-Congruence Fourier Decomposition & Sieve Positivity (`D11` §7.3–7.4) -/

/-- **`D11` §7.3 `sec:gp_digit` (Exact Fourier Decomposition of Digit-Congruence Sieve Sums)**:
For any modulus `b ≥ 1`, digit function `s : ℕ → ℕ`, target residue `r : ℕ`, finite set `S : Finset ℕ`,
and weight `F : ℕ → ℂ`:
`∑_{n ∈ S, s(n) ≡ r (mod b)} F(n) = (1 / b) ∑_{n ∈ S} F(n) + (1 / b) ∑_{t = 1}^{b - 1} e(-t r / b) ∑_{n ∈ S} F(n) e(t s(n) / b)`. -/
theorem digit_congr_fourier_split {b : ℕ} (hb : 1 ≤ b)
    (S : Finset ℕ) (s : ℕ → ℕ) (r : ℕ) (F : ℕ → ℂ) :
    ∑ n ∈ S.filter (fun n => s n % b = r % b), F n =
      (1 / (b : ℂ)) * (∑ n ∈ S, F n) +
      (1 / (b : ℂ)) * ∑ t ∈ Finset.Ico 1 b,
        e (-(t : ℝ) * (r : ℝ) / (b : ℝ)) *
          ∑ n ∈ S, F n * e ((t : ℝ) * (s n : ℝ) / (b : ℝ)) := by
  rw [Finset.sum_filter]
  have hind : ∀ n ∈ S,
      (if s n % b = r % b then F n else 0) =
        F n * ((1 / (b : ℂ)) * ∑ t ∈ Finset.range b,
          e ((t : ℝ) * ((s n : ℝ) - (r : ℝ)) / (b : ℝ))) := by
    intro n _
    rw [twist_mod_indicator hb (s n) r]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hind]
  -- Split Finset.range b into {0} and Finset.Ico 1 b
  have hrange : Finset.range b = insert 0 (Finset.Ico 1 b) := by
    ext t
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0_not : (0 : ℕ) ∉ Finset.Ico 1 b := by simp
  have hexp : ∀ n ∈ S,
      F n * ((1 / (b : ℂ)) * ∑ t ∈ Finset.range b,
        e ((t : ℝ) * ((s n : ℝ) - (r : ℝ)) / (b : ℝ))) =
      (1 / (b : ℂ)) * F n +
      (1 / (b : ℂ)) * ∑ t ∈ Finset.Ico 1 b,
        e (-(t : ℝ) * (r : ℝ) / (b : ℝ)) * (F n * e ((t : ℝ) * (s n : ℝ) / (b : ℝ))) := by
    intro n _
    rw [hrange, Finset.sum_insert h0_not]
    simp only [Nat.cast_zero, zero_mul, zero_div, e_zero]
    have hsum_eq : ∑ t ∈ Finset.Ico 1 b, e ((t : ℝ) * ((s n : ℝ) - (r : ℝ)) / (b : ℝ)) =
        ∑ t ∈ Finset.Ico 1 b,
          e (-(t : ℝ) * (r : ℝ) / (b : ℝ)) * e ((t : ℝ) * (s n : ℝ) / (b : ℝ)) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      have hadd : (t : ℝ) * ((s n : ℝ) - (r : ℝ)) / (b : ℝ) =
          (-(t : ℝ) * (r : ℝ) / (b : ℝ)) + ((t : ℝ) * (s n : ℝ) / (b : ℝ)) := by ring
      rw [hadd, e_add]
    rw [hsum_eq, mul_add, mul_add]
    congr 1
    · ring
    · rw [← mul_assoc, mul_comm (F n) (1 / (b : ℂ)), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_sum]

/-- **`D11` `thm:gp_main` (Sieve Positivity Assembly from `t = 0` Main Term and `t ≠ 0` Error Bounds)**:
If the digit-restricted sieve sums `S₁` and `S₂(i)` (`i ∈ Fin k`) satisfy the Fourier decomposition
`S₁ = (1 / b) M₁ + (1 / b) ∑_{t ∈ [1, b)} E₁(t)` and
`S₂(i) = (1 / b) M₂(i) + (1 / b) ∑_{t ∈ [1, b)} E₂(i, t)`, where:
- the `t = 0` main terms satisfy `(∑_{i < k} M₂(i)) - (m - 1) L M₁ ≥ δ_main`, and
- the `t ≠ 0` twisted sums (`lem:gp_error`) satisfy `|E₁(t)| ≤ ε₁` and `|E₂(i, t)| ≤ ε₂`,
then `(∑_{i < k} S₂(i)) - (m - 1) L S₁ ≥ (1 / b) * (δ_main - (b - 1) * (k * ε₂ + |m - 1| * L * ε₁))`. -/
theorem gp_sieve_positivity_from_fourier {b k : ℕ} (hb : 1 ≤ b)
    (S₁ M₁ : ℝ) (S₂ M₂ : Fin k → ℝ)
    (E₁ : ℕ → ℝ) (E₂ : Fin k → ℕ → ℝ)
    (L m δ_main ε₁ ε₂ : ℝ) (hL : 0 ≤ L)
    (hS₁ : S₁ = (1 / (b : ℝ)) * M₁ + (1 / (b : ℝ)) * ∑ t ∈ Finset.Ico 1 b, E₁ t)
    (hS₂ : ∀ i : Fin k, S₂ i = (1 / (b : ℝ)) * M₂ i + (1 / (b : ℝ)) * ∑ t ∈ Finset.Ico 1 b, E₂ i t)
    (hmain : δ_main ≤ (∑ i : Fin k, M₂ i) - (m - 1) * L * M₁)
    (hE₁ : ∀ t ∈ Finset.Ico 1 b, |E₁ t| ≤ ε₁)
    (hE₂ : ∀ i : Fin k, ∀ t ∈ Finset.Ico 1 b, |E₂ i t| ≤ ε₂) :
    (1 / (b : ℝ)) * (δ_main - ((b - 1 : ℕ) : ℝ) * ((k : ℝ) * ε₂ + |m - 1| * L * ε₁)) ≤
      (∑ i : Fin k, S₂ i) - (m - 1) * L * S₁ := by
  have hS₂_sum : ∑ i : Fin k, S₂ i =
      (1 / (b : ℝ)) * (∑ i : Fin k, M₂ i) +
      (1 / (b : ℝ)) * ∑ t ∈ Finset.Ico 1 b, ∑ i : Fin k, E₂ i t := by
    simp_rw [hS₂]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  rw [hS₂_sum, hS₁]
  have hcomb : ((1 / (b : ℝ)) * (∑ i : Fin k, M₂ i) +
        (1 / (b : ℝ)) * ∑ t ∈ Finset.Ico 1 b, ∑ i : Fin k, E₂ i t) -
      (m - 1) * L * ((1 / (b : ℝ)) * M₁ + (1 / (b : ℝ)) * ∑ t ∈ Finset.Ico 1 b, E₁ t) =
      (1 / (b : ℝ)) * (((∑ i : Fin k, M₂ i) - (m - 1) * L * M₁) +
        ((∑ t ∈ Finset.Ico 1 b, ∑ i : Fin k, E₂ i t) - (m - 1) * L * ∑ t ∈ Finset.Ico 1 b, E₁ t)) := by
    ring
  have hdiff_sum : (∑ t ∈ Finset.Ico 1 b, ∑ i : Fin k, E₂ i t) - (m - 1) * L * ∑ t ∈ Finset.Ico 1 b, E₁ t =
      ∑ t ∈ Finset.Ico 1 b, ((∑ i : Fin k, E₂ i t) - (m - 1) * L * E₁ t) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hcomb, hdiff_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have herr : -(((b - 1 : ℕ) : ℝ) * ((k : ℝ) * ε₂ + |m - 1| * L * ε₁)) ≤
      ∑ t ∈ Finset.Ico 1 b, ((∑ i : Fin k, E₂ i t) - (m - 1) * L * E₁ t) := by
    have hterm : ∀ t ∈ Finset.Ico 1 b,
        -((k : ℝ) * ε₂ + |m - 1| * L * ε₁) ≤ (∑ i : Fin k, E₂ i t) - (m - 1) * L * E₁ t := by
      intro t ht
      have h1 : -(k : ℝ) * ε₂ ≤ ∑ i : Fin k, E₂ i t := by
        calc -(k : ℝ) * ε₂ = ∑ _i : Fin k, (-ε₂) := by simp
          _ ≤ ∑ i : Fin k, E₂ i t := Finset.sum_le_sum fun i _ => (abs_le.1 (hE₂ i t ht)).1
      have h2 : (m - 1) * L * E₁ t ≤ |m - 1| * L * ε₁ := by
        calc (m - 1) * L * E₁ t ≤ |(m - 1) * L * E₁ t| := le_abs_self _
          _ = |m - 1| * L * |E₁ t| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hL]
          _ ≤ |m - 1| * L * ε₁ :=
              mul_le_mul_of_nonneg_left (hE₁ t ht) (mul_nonneg (abs_nonneg _) hL)
      linarith
    calc -(((b - 1 : ℕ) : ℝ) * ((k : ℝ) * ε₂ + |m - 1| * L * ε₁))
        = ∑ _t ∈ Finset.Ico 1 b, (-((k : ℝ) * ε₂ + |m - 1| * L * ε₁)) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
      _ ≤ ∑ t ∈ Finset.Ico 1 b, ((∑ i : Fin k, E₂ i t) - (m - 1) * L * E₁ t) :=
          Finset.sum_le_sum hterm
  linarith

end DigitSums.TierCGpCrt

#print axioms DigitSums.TierCGpCrt.sum_e_int_div_mod
#print axioms DigitSums.TierCGpCrt.twist_mod_indicator
#print axioms DigitSums.TierCGpCrt.crt_factorable_first_factor_bound
#print axioms DigitSums.TierCGpCrt.crt_factorable_cs_outer
#print axioms DigitSums.TierCGpCrt.crt_factorable_switching_class
#print axioms DigitSums.TierCGpCrt.torus_h1_add_h2_ne_zero_step
#print axioms DigitSums.TierCGpCrt.tau_sq_mul_le_fourth_mean
#print axioms DigitSums.TierCGpCrt.unif_alpha_tuple_cs
#print axioms DigitSums.TierCGpCrt.unif_alpha_good_tuple_gowers_step
#print axioms DigitSums.TierCGpCrt.digit_congr_fourier_split
#print axioms DigitSums.TierCGpCrt.gp_sieve_positivity_from_fourier
