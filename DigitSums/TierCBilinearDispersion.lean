/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L011 (Package 4 — Tier C Bilinear Type II Dispersion & Modulus Switching,
`D11-level-half/level_half.tex` §3 `eq:cs_outer`, `eq:Sigma_def`, `lem:diag_g0`):
1. **Bilinear Cauchy–Schwarz Dispersion Inequality (`eq:cs_outer`)**:
   - `bilinear_cs_outer`: eliminates `(d₁, m)` weights `(α, u)` via Cauchy–Schwarz and expands
     the squared inner sum into correlations over `(d₂, d₂', k₁, k₂)`.
   - `bilinear_cs_outer_bounded`: specialization for `1`-bounded `β` and `Vmax`-bounded `v`.
2. **Modulus-Switching Congruence & Single-Progression Reduction (`eq:Sigma_def`)**:
   - `switching_coprime_of_coprime_a`: `m * k ≡ a [MOD q]` and `Coprime q a` imply
     `Coprime m q` and `Coprime k q`.
   - `switching_compatibility`: `m * k₁ ≡ a [MOD d₁ * d₂]`, `m * k₂ ≡ a [MOD d₁ * d₂']`, and
     `Coprime m (d₁ * gcd d₂ d₂')` imply `k₁ ≡ k₂ [MOD d₁ * gcd d₂ d₂']`.
   - `switching_lcm_single_class`: exact CRT reduction of the simultaneous congruences
     `m * k₁ ≡ a [MOD d₁ * d₂]` and `m * k₂ ≡ a [MOD d₁ * d₂']` to a single residue class
     `m ≡ m₀ [MOD d₁ * lcm d₂ d₂']`.
   - `switching_progression_card`: exact progression count `#{m ∈ [1, M] : m ≡ m₀ (mod q)} ≤ M / q + 1`.
3. **Diagonal and Large-`g₀` Off-Diagonal Bounds (`lem:diag_g0` (1)–(2))**:
   - `card_pairs_gcd_eq_le`: `#{ (d₂, d₂') ∈ [1, D₂]² : gcd(d₂, d₂') = g₀ } ≤ (D₂ / g₀)²`.
   - `card_offdiag_congr_pairs_le`: `#{ (k₁, k₂) ∈ [1, K]² : k₁ ≠ k₂, k₁ ≡ k₂ (mod q) } ≤ K * (K / q)`
     (eliminating the `+ 1` term when `q > K`).
   - `sum_inv_sq_tail_le`, `sum_inv_cube_tail_le`: elementary telescoping tail bounds
     `∑_{G₀ < g₀ ≤ N} 1 / g₀² ≤ 1 / G₀` and `∑_{G₀ < g₀ ≤ N} 1 / g₀³ ≤ 1 / G₀²`.
   - `lem_diag_bound`: exact dyadic-box diagonal contribution bound (`lem:diag_g0` (1)).
   - `lem_large_g0_offdiag_bound`: exact dyadic-box large-`g₀` off-diagonal bound (`lem:diag_g0` (2)).
-/
import Mathlib

set_option autoImplicit false

namespace DigitSums.TierCBilinearDispersion

open Finset BigOperators

/-! ## 1. Bilinear Cauchy–Schwarz Dispersion Inequality (`eq:cs_outer`) -/

/-- **Bilinear Cauchy–Schwarz Dispersion Inequality (`D11` `eq:cs_outer`)**:
For arbitrary finite sets `D₁Set, D₂Set, MSet, KSet : Finset ℕ`, arbitrary weights `α, β, u, v : ℕ → ℂ`,
residue `a : ℕ`, and `f : ℕ → ℂ`, Cauchy–Schwarz on `(d₁, m)` eliminates `α, u` completely and
expands the squared inner sum into correlations over `(d₂, d₂', k₁, k₂)` with the `m`-sum inside. -/
theorem bilinear_cs_outer (D₁Set D₂Set MSet KSet : Finset ℕ)
    (α β u v f : ℕ → ℂ) (a : ℕ) :
    ‖∑ d₁ ∈ D₁Set, α d₁ * ∑ m ∈ MSet, u m *
        ∑ d₂ ∈ D₂Set, β d₂ *
          ∑ k ∈ KSet.filter (fun k => (m * k) % (d₁ * d₂) = a % (d₁ * d₂)),
            v k * f (m * k)‖ ^ 2 ≤
      (∑ d₁ ∈ D₁Set, ‖α d₁‖ ^ 2) * (∑ m ∈ MSet, ‖u m‖ ^ 2) *
        ∑ d₁ ∈ D₁Set, ∑ d₂ ∈ D₂Set, ∑ d₂' ∈ D₂Set,
          ‖β d₂‖ * ‖β d₂'‖ *
            ∑ k₁ ∈ KSet, ∑ k₂ ∈ KSet,
              ‖v k₁‖ * ‖v k₂‖ *
                ‖∑ m ∈ MSet.filter (fun m =>
                    (m * k₁) % (d₁ * d₂) = a % (d₁ * d₂) ∧
                    (m * k₂) % (d₁ * d₂') = a % (d₁ * d₂')),
                  f (m * k₁) * star (f (m * k₂))‖ := by
  let Inner (d₁ m : ℕ) : ℂ :=
    ∑ d₂ ∈ D₂Set, β d₂ *
      ∑ k ∈ KSet.filter (fun k => (m * k) % (d₁ * d₂) = a % (d₁ * d₂)),
        v k * f (m * k)
  -- Step 1: Rewrite LHS as a single sum over D₁Set ×ˢ MSet and apply Cauchy–Schwarz
  have hrew : ∑ d₁ ∈ D₁Set, α d₁ * ∑ m ∈ MSet, u m * Inner d₁ m =
      ∑ p ∈ D₁Set ×ˢ MSet, (α p.1 * u p.2) * Inner p.1 p.2 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hCS : ‖∑ d₁ ∈ D₁Set, α d₁ * ∑ m ∈ MSet, u m * Inner d₁ m‖ ^ 2 ≤
      (∑ d₁ ∈ D₁Set, ‖α d₁‖ ^ 2) * (∑ m ∈ MSet, ‖u m‖ ^ 2) *
        ∑ d₁ ∈ D₁Set, ∑ m ∈ MSet, ‖Inner d₁ m‖ ^ 2 := by
    rw [hrew]
    have hnorm : ‖∑ p ∈ D₁Set ×ˢ MSet, (α p.1 * u p.2) * Inner p.1 p.2‖ ≤
        ∑ p ∈ D₁Set ×ˢ MSet, ‖α p.1 * u p.2‖ * ‖Inner p.1 p.2‖ := by
      refine (norm_sum_le _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun p _ => norm_mul _ _
    have hsq : ‖∑ p ∈ D₁Set ×ˢ MSet, (α p.1 * u p.2) * Inner p.1 p.2‖ ^ 2 ≤
        (∑ p ∈ D₁Set ×ˢ MSet, ‖α p.1 * u p.2‖ * ‖Inner p.1 p.2‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (D₁Set ×ˢ MSet)
      (fun p => ‖α p.1 * u p.2‖) (fun p => ‖Inner p.1 p.2‖)
    have hfac1 : ∑ p ∈ D₁Set ×ˢ MSet, ‖α p.1 * u p.2‖ ^ 2 =
        (∑ d₁ ∈ D₁Set, ‖α d₁‖ ^ 2) * (∑ m ∈ MSet, ‖u m‖ ^ 2) := by
      rw [Finset.sum_product, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun m _ => ?_
      rw [norm_mul, mul_pow]
    have hfac2 : ∑ p ∈ D₁Set ×ˢ MSet, ‖Inner p.1 p.2‖ ^ 2 =
        ∑ d₁ ∈ D₁Set, ∑ m ∈ MSet, ‖Inner d₁ m‖ ^ 2 :=
      Finset.sum_product _ _ _
    rw [hfac1, hfac2] at hcs2
    exact hsq.trans hcs2
  -- Step 2: For each d₁, expand ∑_{m ∈ MSet} ‖Inner d₁ m‖^2 and pull m-sum inside
  have hexp : ∀ d₁ ∈ D₁Set,
      ∑ m ∈ MSet, ‖Inner d₁ m‖ ^ 2 ≤
        ∑ d₂ ∈ D₂Set, ∑ d₂' ∈ D₂Set,
          ‖β d₂‖ * ‖β d₂'‖ *
            ∑ k₁ ∈ KSet, ∑ k₂ ∈ KSet,
              ‖v k₁‖ * ‖v k₂‖ *
                ‖∑ m ∈ MSet.filter (fun m =>
                    (m * k₁) % (d₁ * d₂) = a % (d₁ * d₂) ∧
                    (m * k₂) % (d₁ * d₂') = a % (d₁ * d₂')),
                  f (m * k₁) * star (f (m * k₂))‖ := by
    intro d₁ _
    have hterm : ∀ m ∈ MSet,
        ((‖Inner d₁ m‖ ^ 2 : ℝ) : ℂ) =
          ∑ d₂ ∈ D₂Set, ∑ d₂' ∈ D₂Set,
            (β d₂ * star (β d₂')) *
              ∑ k₁ ∈ KSet, ∑ k₂ ∈ KSet,
                (v k₁ * star (v k₂)) *
                  (if (m * k₁) % (d₁ * d₂) = a % (d₁ * d₂) ∧
                      (m * k₂) % (d₁ * d₂') = a % (d₁ * d₂')
                   then f (m * k₁) * star (f (m * k₂)) else 0) := by
      intro m _
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]
      dsimp only [Inner]
      rw [star_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun d₂ _ => Finset.sum_congr rfl fun d₂' _ => ?_
      rw [star_mul, star_sum]
      have hsub : (β d₂ * ∑ k ∈ KSet.filter (fun k => (m * k) % (d₁ * d₂) = a % (d₁ * d₂)),
            v k * f (m * k)) *
          ((∑ k ∈ KSet.filter (fun k => (m * k) % (d₁ * d₂') = a % (d₁ * d₂')),
            star (v k * f (m * k))) * star (β d₂')) =
          (β d₂ * star (β d₂')) *
            ((∑ k ∈ KSet.filter (fun k => (m * k) % (d₁ * d₂) = a % (d₁ * d₂)), v k * f (m * k)) *
             (∑ k ∈ KSet.filter (fun k => (m * k) % (d₁ * d₂') = a % (d₁ * d₂')),
               star (v k * f (m * k)))) := by ring
      rw [hsub]
      congr 1
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
      by_cases h1 : (m * k₁) % (d₁ * d₂) = a % (d₁ * d₂) <;>
        by_cases h2 : (m * k₂) % (d₁ * d₂') = a % (d₁ * d₂') <;>
        simp [h1, h2, star_mul]; ring
    have hsumC : ((∑ m ∈ MSet, ‖Inner d₁ m‖ ^ 2 : ℝ) : ℂ) =
        ∑ d₂ ∈ D₂Set, ∑ d₂' ∈ D₂Set,
          (β d₂ * star (β d₂')) *
            ∑ k₁ ∈ KSet, ∑ k₂ ∈ KSet,
              (v k₁ * star (v k₂)) *
                ∑ m ∈ MSet.filter (fun m =>
                    (m * k₁) % (d₁ * d₂) = a % (d₁ * d₂) ∧
                    (m * k₂) % (d₁ * d₂') = a % (d₁ * d₂')),
                  f (m * k₁) * star (f (m * k₂)) := by
      rw [Complex.ofReal_sum, Finset.sum_congr rfl hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₂' _ => ?_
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
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d₂ _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d₂' _ => ?_)
    rw [norm_mul, norm_mul, norm_star]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₁ _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₂ _ => ?_)
    rw [norm_mul, norm_mul, norm_star]
  refine hCS.trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum hexp) ?_
  exact mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Specialization of `bilinear_cs_outer` when `‖β d₂‖ ≤ 1` and `‖v k‖ ≤ Vmax`. -/
theorem bilinear_cs_outer_bounded (D₁Set D₂Set MSet KSet : Finset ℕ)
    (α β u v f : ℕ → ℂ) (a : ℕ) {Vmax : ℝ}
    (hβ : ∀ d₂ ∈ D₂Set, ‖β d₂‖ ≤ 1)
    (hv : ∀ k ∈ KSet, ‖v k‖ ≤ Vmax) (hVmax : 0 ≤ Vmax) :
    ‖∑ d₁ ∈ D₁Set, α d₁ * ∑ m ∈ MSet, u m *
        ∑ d₂ ∈ D₂Set, β d₂ *
          ∑ k ∈ KSet.filter (fun k => (m * k) % (d₁ * d₂) = a % (d₁ * d₂)),
            v k * f (m * k)‖ ^ 2 ≤
      (∑ d₁ ∈ D₁Set, ‖α d₁‖ ^ 2) * (∑ m ∈ MSet, ‖u m‖ ^ 2) * Vmax ^ 2 *
        ∑ d₁ ∈ D₁Set, ∑ d₂ ∈ D₂Set, ∑ d₂' ∈ D₂Set,
          ∑ k₁ ∈ KSet, ∑ k₂ ∈ KSet,
            ‖∑ m ∈ MSet.filter (fun m =>
                (m * k₁) % (d₁ * d₂) = a % (d₁ * d₂) ∧
                (m * k₂) % (d₁ * d₂') = a % (d₁ * d₂')),
              f (m * k₁) * star (f (m * k₂))‖ := by
  refine (bilinear_cs_outer D₁Set D₂Set MSet KSet α β u v f a).trans ?_
  rw [mul_assoc ((∑ d₁ ∈ D₁Set, ‖α d₁‖ ^ 2) * (∑ m ∈ MSet, ‖u m‖ ^ 2))]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d₂ hd₂ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d₂' hd₂' => ?_
  have hβprod : ‖β d₂‖ * ‖β d₂'‖ ≤ 1 := by
    calc ‖β d₂‖ * ‖β d₂'‖ ≤ 1 * 1 := mul_le_mul (hβ d₂ hd₂) (hβ d₂' hd₂') (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  calc ‖β d₂‖ * ‖β d₂'‖ *
        ∑ k₁ ∈ KSet, ∑ k₂ ∈ KSet, ‖v k₁‖ * ‖v k₂‖ *
          ‖∑ m ∈ MSet.filter (fun m =>
              (m * k₁) % (d₁ * d₂) = a % (d₁ * d₂) ∧
              (m * k₂) % (d₁ * d₂') = a % (d₁ * d₂')),
            f (m * k₁) * star (f (m * k₂))‖
      ≤ 1 * ∑ k₁ ∈ KSet, ∑ k₂ ∈ KSet, ‖v k₁‖ * ‖v k₂‖ *
          ‖∑ m ∈ MSet.filter (fun m =>
              (m * k₁) % (d₁ * d₂) = a % (d₁ * d₂) ∧
              (m * k₂) % (d₁ * d₂') = a % (d₁ * d₂')),
            f (m * k₁) * star (f (m * k₂))‖ :=
        mul_le_mul_of_nonneg_right hβprod
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    _ = ∑ k₁ ∈ KSet, ∑ k₂ ∈ KSet, ‖v k₁‖ * ‖v k₂‖ *
          ‖∑ m ∈ MSet.filter (fun m =>
              (m * k₁) % (d₁ * d₂) = a % (d₁ * d₂) ∧
              (m * k₂) % (d₁ * d₂') = a % (d₁ * d₂')),
            f (m * k₁) * star (f (m * k₂))‖ := one_mul _
    _ ≤ ∑ k₁ ∈ KSet, ∑ k₂ ∈ KSet, Vmax ^ 2 *
          ‖∑ m ∈ MSet.filter (fun m =>
              (m * k₁) % (d₁ * d₂) = a % (d₁ * d₂) ∧
              (m * k₂) % (d₁ * d₂') = a % (d₁ * d₂')),
            f (m * k₁) * star (f (m * k₂))‖ := by
        refine Finset.sum_le_sum fun k₁ hk₁ => Finset.sum_le_sum fun k₂ hk₂ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [sq]
        exact mul_le_mul (hv k₁ hk₁) (hv k₂ hk₂) (norm_nonneg _) hVmax
    _ = Vmax ^ 2 * ∑ k₁ ∈ KSet, ∑ k₂ ∈ KSet,
          ‖∑ m ∈ MSet.filter (fun m =>
              (m * k₁) % (d₁ * d₂) = a % (d₁ * d₂) ∧
              (m * k₂) % (d₁ * d₂') = a % (d₁ * d₂')),
            f (m * k₁) * star (f (m * k₂))‖ := by
        simp_rw [← Finset.mul_sum]

/-! ## 2. Modulus-Switching Congruence & Single-Progression Reduction (`eq:Sigma_def`) -/

/-- If `m * k ≡ a [MOD q]` and `gcd(q, a) = 1`, then `gcd(m, q) = 1` and `gcd(k, q) = 1`. -/
theorem switching_coprime_of_coprime_a {m k a q : ℕ}
    (hmod : m * k ≡ a [MOD q]) (hcop : Nat.Coprime q a) :
    Nat.Coprime m q ∧ Nat.Coprime k q := by
  have hmk : Nat.Coprime (m * k) q := by
    rw [Nat.Coprime]
    have hgcd : Nat.gcd (m * k) q = Nat.gcd a q := by
      rw [Nat.gcd_comm (m * k) q, Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm]
    rw [hgcd, Nat.gcd_comm]
    exact hcop
  exact Nat.coprime_mul_iff_left.1 hmk

/-- **Modulus-Switching Compatibility Congruence (`D11` §3)**:
If `m * k₁ ≡ a [MOD d₁ * d₂]`, `m * k₂ ≡ a [MOD d₁ * d₂']`, and `Coprime m (d₁ * gcd d₂ d₂')`,
then `k₁ ≡ k₂ [MOD d₁ * gcd d₂ d₂']`. -/
theorem switching_compatibility {d₁ d₂ d₂' m k₁ k₂ a : ℕ}
    (h1 : m * k₁ ≡ a [MOD d₁ * d₂])
    (h2 : m * k₂ ≡ a [MOD d₁ * d₂'])
    (hcop : Nat.Coprime m (d₁ * Nat.gcd d₂ d₂')) :
    k₁ ≡ k₂ [MOD d₁ * Nat.gcd d₂ d₂'] := by
  have hd1 : d₁ * Nat.gcd d₂ d₂' ∣ d₁ * d₂ :=
    Nat.mul_dvd_mul_left d₁ (Nat.gcd_dvd_left d₂ d₂')
  have hd2 : d₁ * Nat.gcd d₂ d₂' ∣ d₁ * d₂' :=
    Nat.mul_dvd_mul_left d₁ (Nat.gcd_dvd_right d₂ d₂')
  have hmk : m * k₁ ≡ m * k₂ [MOD d₁ * Nat.gcd d₂ d₂'] :=
    (h1.of_dvd hd1).trans (h2.of_dvd hd2).symm
  exact Nat.ModEq.cancel_left_of_coprime hcop.symm hmk

/-- Helper: cancellation of a common positive factor in `Nat.ModEq`. -/
private lemma modEq_mul_left_cancel {g a b m : ℕ} (hg : 0 < g)
    (h : g * a ≡ g * b [MOD g * m]) : a ≡ b [MOD m] := by
  change a % m = b % m
  have h' : g * a % (g * m) = g * b % (g * m) := h
  rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h'
  exact Nat.eq_of_mul_eq_mul_left hg h'

/-- Helper: CRT for two general positive moduli `q₁, q₂` with `r₁ ≡ r₂ [MOD gcd q₁ q₂]`. -/
private lemma crt_noncoprime {q₁ q₂ r₁ r₂ : ℕ} (hq₁ : 1 ≤ q₁) (_hq₂ : 1 ≤ q₂)
    (hcompat : r₁ ≡ r₂ [MOD Nat.gcd q₁ q₂]) :
    ∃ m₀ : ℕ, ∀ m : ℕ, (m ≡ r₁ [MOD q₁] ∧ m ≡ r₂ [MOD q₂]) ↔ m ≡ m₀ [MOD Nat.lcm q₁ q₂] := by
  set g := Nat.gcd q₁ q₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q₂ (by omega)
  have hg1 : g ∣ q₁ := Nat.gcd_dvd_left q₁ q₂
  have hg2 : g ∣ q₂ := Nat.gcd_dvd_right q₁ q₂
  set s₁ := q₁ / g
  set s₂ := q₂ / g
  have hcop : Nat.Coprime s₁ s₂ := Nat.coprime_div_gcd_div_gcd hg_pos
  have hq1_eq : q₁ = g * s₁ := (Nat.mul_div_cancel' hg1).symm
  have hq2_eq : q₂ = g * s₂ := (Nat.mul_div_cancel' hg2).symm
  have hlcm_eq : Nat.lcm q₁ q₂ = g * (s₁ * s₂) := by
    have hmul : g * Nat.lcm q₁ q₂ = q₁ * q₂ := Nat.gcd_mul_lcm q₁ q₂
    have hmul2 : g * (g * (s₁ * s₂)) = q₁ * q₂ := by
      calc g * (g * (s₁ * s₂)) = (g * s₁) * (g * s₂) := by ring
        _ = q₁ * q₂ := by rw [← hq1_eq, ← hq2_eq]
    exact Nat.eq_of_mul_eq_mul_left hg_pos (hmul.trans hmul2.symm)
  set r := r₁ % g
  have hr2 : r₂ % g = r := hcompat.symm
  set b₁ := r₁ / g
  set b₂ := r₂ / g
  have hr1_eq : r₁ = r + g * b₁ := by
    rw [Nat.add_comm]; exact (Nat.div_add_mod r₁ g).symm
  have hr2_eq : r₂ = r + g * b₂ := by
    rw [← hr2, Nat.add_comm]; exact (Nat.div_add_mod r₂ g).symm
  let cr := Nat.chineseRemainder hcop b₁ b₂
  refine ⟨r + g * cr.1, fun m => ?_⟩
  have hcr1 : cr.1 ≡ b₁ [MOD s₁] := cr.2.1
  have hcr2 : cr.1 ≡ b₂ [MOD s₂] := cr.2.2
  constructor
  · rintro ⟨hm1, hm2⟩
    have hmg : m % g = r := by
      have h1 : m ≡ r₁ [MOD g] := hm1.of_dvd hg1
      exact h1
    set b := m / g
    have hm_eq : m = r + g * b := by
      rw [← hmg, Nat.add_comm]; exact (Nat.div_add_mod m g).symm
    have hb1 : b ≡ cr.1 [MOD s₁] := by
      rw [hm_eq, hr1_eq, hq1_eq] at hm1
      have h1 : g * b ≡ g * b₁ [MOD g * s₁] := Nat.ModEq.add_left_cancel' r hm1
      exact (modEq_mul_left_cancel hg_pos h1).trans hcr1.symm
    have hb2 : b ≡ cr.1 [MOD s₂] := by
      rw [hm_eq, hr2_eq, hq2_eq] at hm2
      have h2 : g * b ≡ g * b₂ [MOD g * s₂] := Nat.ModEq.add_left_cancel' r hm2
      exact (modEq_mul_left_cancel hg_pos h2).trans hcr2.symm
    have hbmod : b ≡ cr.1 [MOD s₁ * s₂] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨hb1, hb2⟩
    rw [hm_eq, hlcm_eq]
    exact Nat.ModEq.add_left r (Nat.ModEq.mul_left' g hbmod)
  · intro hmlcm
    rw [hlcm_eq] at hmlcm
    have hmg : m % g = r := by
      have h1 : m % g = (r + g * cr.1) % g := hmlcm.of_dvd (dvd_mul_right g (s₁ * s₂))
      have h2 : (r + g * cr.1) % g = r % g := by simp [Nat.add_mul_mod_self_left]
      have h3 : r % g = r := Nat.mod_eq_of_lt (Nat.mod_lt r₁ hg_pos)
      rw [h1, h2, h3]
    set b := m / g
    have hm_eq : m = r + g * b := by
      rw [← hmg, Nat.add_comm]; exact (Nat.div_add_mod m g).symm
    rw [hm_eq] at hmlcm
    have hgb : g * b ≡ g * cr.1 [MOD g * (s₁ * s₂)] := Nat.ModEq.add_left_cancel' r hmlcm
    have hbmod : b ≡ cr.1 [MOD s₁ * s₂] := modEq_mul_left_cancel hg_pos hgb
    have ⟨hb1, hb2⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hcop).2 hbmod
    refine ⟨?_, ?_⟩
    · rw [hm_eq, hr1_eq, hq1_eq]
      exact Nat.ModEq.add_left r (Nat.ModEq.mul_left' g (hb1.trans hcr1))
    · rw [hm_eq, hr2_eq, hq2_eq]
      exact Nat.ModEq.add_left r (Nat.ModEq.mul_left' g (hb2.trans hcr2))

/-- Helper: multiplicative inverse modulo `q` for `Coprime k q`. -/
private lemma exists_nat_mul_inv {k q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime k q) :
    ∃ u : ℕ, k * u ≡ 1 [MOD q] := by
  have : NeZero q := ⟨by omega⟩
  let u : ℕ := ((k : ZMod q)⁻¹).val
  refine ⟨u, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  have hu : (u : ZMod q) = (k : ZMod q)⁻¹ := ZMod.natCast_zmod_val _
  rw [hu]
  exact ZMod.mul_inv_of_unit (k : ZMod q) ((ZMod.isUnit_iff_coprime k q).2 hcop)

/-- **Modulus-Switching Single-Progression Reduction (`D11` `eq:Sigma_def`)**:
For `d₁, d₂, d₂' ≥ 1`, `Coprime k₁ (d₁ * d₂)`, `Coprime k₂ (d₁ * d₂')`, and
`k₁ ≡ k₂ [MOD d₁ * gcd d₂ d₂']`, there exists `m₀ : ℕ` such that the simultaneous
congruences `m * k₁ ≡ a (mod d₁ * d₂)` and `m * k₂ ≡ a (mod d₁ * d₂')` are equivalent
to the single arithmetic progression `m ≡ m₀ (mod d₁ * lcm d₂ d₂')`. -/
theorem switching_lcm_single_class {d₁ d₂ d₂' k₁ k₂ a : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hd₂' : 1 ≤ d₂')
    (hk₁ : Nat.Coprime k₁ (d₁ * d₂)) (hk₂ : Nat.Coprime k₂ (d₁ * d₂'))
    (hcompat : k₁ ≡ k₂ [MOD d₁ * Nat.gcd d₂ d₂']) :
    ∃ m₀ : ℕ, ∀ m : ℕ,
      ((m * k₁) % (d₁ * d₂) = a % (d₁ * d₂) ∧ (m * k₂) % (d₁ * d₂') = a % (d₁ * d₂')) ↔
      m % (d₁ * Nat.lcm d₂ d₂') = m₀ % (d₁ * Nat.lcm d₂ d₂') := by
  have hq1 : 1 ≤ d₁ * d₂ := Nat.mul_pos hd₁ hd₂
  have hq2 : 1 ≤ d₁ * d₂' := Nat.mul_pos hd₁ hd₂'
  obtain ⟨u₁, hu₁⟩ := exists_nat_mul_inv hq1 hk₁
  obtain ⟨u₂, hu₂⟩ := exists_nat_mul_inv hq2 hk₂
  have heq1 : ∀ m : ℕ, m * k₁ ≡ a [MOD d₁ * d₂] ↔ m ≡ a * u₁ [MOD d₁ * d₂] := by
    intro m
    constructor
    · intro h
      have h1 : m * (k₁ * u₁) ≡ a * u₁ [MOD d₁ * d₂] := by
        simpa [mul_assoc] using h.mul_right u₁
      have h2 : m * (k₁ * u₁) ≡ m * 1 [MOD d₁ * d₂] := hu₁.mul_left m
      exact (by simpa using h2.symm.trans h1)
    · intro h
      have h1 : m * k₁ ≡ a * (k₁ * u₁) [MOD d₁ * d₂] := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using h.mul_right k₁
      have h2 : a * (k₁ * u₁) ≡ a * 1 [MOD d₁ * d₂] := hu₁.mul_left a
      exact h1.trans (by simpa using h2)
  have heq2 : ∀ m : ℕ, m * k₂ ≡ a [MOD d₁ * d₂'] ↔ m ≡ a * u₂ [MOD d₁ * d₂'] := by
    intro m
    constructor
    · intro h
      have h1 : m * (k₂ * u₂) ≡ a * u₂ [MOD d₁ * d₂'] := by
        simpa [mul_assoc] using h.mul_right u₂
      have h2 : m * (k₂ * u₂) ≡ m * 1 [MOD d₁ * d₂'] := hu₂.mul_left m
      exact (by simpa using h2.symm.trans h1)
    · intro h
      have h1 : m * k₂ ≡ a * (k₂ * u₂) [MOD d₁ * d₂'] := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using h.mul_right k₂
      have h2 : a * (k₂ * u₂) ≡ a * 1 [MOD d₁ * d₂'] := hu₂.mul_left a
      exact h1.trans (by simpa using h2)
  have hgcd_eq : Nat.gcd (d₁ * d₂) (d₁ * d₂') = d₁ * Nat.gcd d₂ d₂' := Nat.gcd_mul_left d₁ d₂ d₂'
  have hlcm_eq : Nat.lcm (d₁ * d₂) (d₁ * d₂') = d₁ * Nat.lcm d₂ d₂' := Nat.lcm_mul_left d₁ d₂ d₂'
  have hcompat_au : a * u₁ ≡ a * u₂ [MOD Nat.gcd (d₁ * d₂) (d₁ * d₂')] := by
    rw [hgcd_eq]
    have hd1 : d₁ * Nat.gcd d₂ d₂' ∣ d₁ * d₂ :=
      Nat.mul_dvd_mul_left d₁ (Nat.gcd_dvd_left d₂ d₂')
    have hd2 : d₁ * Nat.gcd d₂ d₂' ∣ d₁ * d₂' :=
      Nat.mul_dvd_mul_left d₁ (Nat.gcd_dvd_right d₂ d₂')
    have h1 : k₁ * (a * u₁) ≡ a [MOD d₁ * Nat.gcd d₂ d₂'] := by
      have h := (hu₁.of_dvd hd1).mul_left a
      simpa [mul_assoc, mul_left_comm, mul_comm] using h
    have h2 : k₂ * (a * u₂) ≡ a [MOD d₁ * Nat.gcd d₂ d₂'] := by
      have h := (hu₂.of_dvd hd2).mul_left a
      simpa [mul_assoc, mul_left_comm, mul_comm] using h
    have h3 : k₁ * (a * u₂) ≡ k₂ * (a * u₂) [MOD d₁ * Nat.gcd d₂ d₂'] :=
      hcompat.mul_right (a * u₂)
    have h4 : k₁ * (a * u₁) ≡ k₁ * (a * u₂) [MOD d₁ * Nat.gcd d₂ d₂'] :=
      h1.trans (h3.trans h2).symm
    have hk1_g : Nat.Coprime k₁ (d₁ * Nat.gcd d₂ d₂') := hk₁.coprime_dvd_right hd1
    exact Nat.ModEq.cancel_left_of_coprime hk1_g.symm h4
  obtain ⟨m₀, hm₀⟩ := crt_noncoprime hq1 hq2 hcompat_au
  rw [hlcm_eq] at hm₀
  refine ⟨m₀, fun m => ?_⟩
  change (m * k₁ ≡ a [MOD d₁ * d₂] ∧ m * k₂ ≡ a [MOD d₁ * d₂']) ↔ m ≡ m₀ [MOD d₁ * Nat.lcm d₂ d₂']
  rw [heq1 m, heq2 m, hm₀ m]

/-- Exact progression count: for `q ≥ 1`, at most `M / q + 1` integers in `[1, M]` lie in a
given residue class modulo `q`. -/
theorem switching_progression_card (M : ℕ) {q : ℕ} (_hq : 1 ≤ q) (m₀ : ℕ) :
    ((Finset.Icc 1 M).filter (fun m => m % q = m₀ % q)).card ≤ M / q + 1 := by
  have hinj : Set.InjOn (fun m : ℕ => m / q)
      (((Finset.Icc 1 M).filter (fun m => m % q = m₀ % q)) : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ hdiv
    simp only [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
    dsimp only at hdiv
    have h1 := Nat.div_add_mod m₁ q
    have h2 := Nat.div_add_mod m₂ q
    rw [← h1, ← h2, hdiv, hm₁.2, hm₂.2]
  have hmap : ((Finset.Icc 1 M).filter (fun m => m % q = m₀ % q)).image (fun m => m / q) ⊆
      Finset.range (M / q + 1) := by
    intro t ht
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 ht
    have hmM : m ≤ M := (Finset.mem_Icc.1 (Finset.mem_filter.1 hm).1).2
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right hmM))
  calc ((Finset.Icc 1 M).filter (fun m => m % q = m₀ % q)).card
      = (((Finset.Icc 1 M).filter (fun m => m % q = m₀ % q)).image (fun m => m / q)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (M / q + 1)).card := Finset.card_le_card hmap
    _ = M / q + 1 := Finset.card_range _

/-! ## 3. Diagonal and Large-`g₀` Off-Diagonal Bounds (`D11` `lem:diag_g0` (1)–(2)) -/

/-- Exact pair-count bound for fixed `gcd(d₂, d₂') = g₀`:
`#{ (d₂, d₂') ∈ [1, D₂]² : gcd(d₂, d₂') = g₀ } ≤ (D₂ / g₀)²`. -/
theorem card_pairs_gcd_eq_le (D₂ : ℕ) {g₀ : ℕ} (hg₀ : 1 ≤ g₀) :
    ((Finset.Icc 1 D₂ ×ˢ Finset.Icc 1 D₂).filter (fun p => Nat.gcd p.1 p.2 = g₀)).card ≤
      (D₂ / g₀) ^ 2 := by
  let S := (Finset.Icc 1 D₂ ×ˢ Finset.Icc 1 D₂).filter (fun p => Nat.gcd p.1 p.2 = g₀)
  have hinj : Set.InjOn (fun p : ℕ × ℕ => (p.1 / g₀, p.2 / g₀)) (S : Set (ℕ × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [S, Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
    have hd1 : g₀ ∣ p₁.1 := hp₁.2 ▸ Nat.gcd_dvd_left p₁.1 p₁.2
    have hd2 : g₀ ∣ p₁.2 := hp₁.2 ▸ Nat.gcd_dvd_right p₁.1 p₁.2
    have hd3 : g₀ ∣ p₂.1 := hp₂.2 ▸ Nat.gcd_dvd_left p₂.1 p₂.2
    have hd4 : g₀ ∣ p₂.2 := hp₂.2 ▸ Nat.gcd_dvd_right p₂.1 p₂.2
    have h1 := (Prod.mk.inj heq).1
    have h2 := (Prod.mk.inj heq).2
    exact Prod.ext
      (by rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd3, h1])
      (by rw [← Nat.mul_div_cancel' hd2, ← Nat.mul_div_cancel' hd4, h2])
  have hsub : S.image (fun p => (p.1 / g₀, p.2 / g₀)) ⊆
      Finset.Icc 1 (D₂ / g₀) ×ˢ Finset.Icc 1 (D₂ / g₀) := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    have hd1 : g₀ ∣ p.1 := hp.2 ▸ Nat.gcd_dvd_left p.1 p.2
    have hd2 : g₀ ∣ p.2 := hp.2 ▸ Nat.gcd_dvd_right p.1 p.2
    have hle1 : g₀ ≤ p.1 := Nat.le_of_dvd (by omega) hd1
    have hle2 : g₀ ≤ p.2 := Nat.le_of_dvd (by omega) hd2
    simp only [Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨Nat.div_pos hle1 (by omega), Nat.div_le_div_right hp.1.1.2⟩,
           ⟨Nat.div_pos hle2 (by omega), Nat.div_le_div_right hp.1.2.2⟩⟩
  calc S.card
      = (S.image (fun p => (p.1 / g₀, p.2 / g₀))).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 (D₂ / g₀) ×ˢ Finset.Icc 1 (D₂ / g₀)).card := Finset.card_le_card hsub
    _ = (D₂ / g₀) ^ 2 := by rw [Finset.card_product, Nat.card_Icc]; simp [sq]

/-- **Exact Off-Diagonal Congruence Pair Bound (`D11` `lem:diag_g0` (2))**:
For `q ≥ 1`, the number of off-diagonal pairs `(k₁, k₂) ∈ [1, K]²` with `k₁ ≠ k₂` and
`k₁ ≡ k₂ (mod q)` is at most `K * (K / q)` (eliminating the `+ 1` term completely when `q > K`). -/
theorem card_offdiag_congr_pairs_le (K : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    ((Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter (fun p => p.1 ≠ p.2 ∧ p.1 % q = p.2 % q)).card ≤
      K * (K / q) := by
  have hfib : ((Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter
      (fun p => p.1 ≠ p.2 ∧ p.1 % q = p.2 % q)).card =
      ∑ k₁ ∈ Finset.Icc 1 K,
        ((Finset.Icc 1 K).filter (fun k₂ => k₁ ≠ k₂ ∧ k₁ % q = k₂ % q)).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (g := Prod.fst) (t := Finset.Icc 1 K)]
    · refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
      rw [← Finset.card_eq_sum_ones]
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨hp.1.1.2, hp.2 ▸ hp.1.2.1, hp.2 ▸ hp.1.2.2⟩
      · intro p₁ hp₁ p₂ hp₂ h2
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) h2
      · intro k₂ hk₂
        simp only [Finset.mem_filter] at hk₂
        refine ⟨(k₁, k₂), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨⟨hk₁, hk₂.1⟩, hk₂.2.1, hk₂.2.2⟩, trivial⟩
    · intro p hp
      exact (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).1
  rw [hfib]
  have hinner : ∀ k₁ ∈ Finset.Icc 1 K,
      ((Finset.Icc 1 K).filter (fun k₂ => k₁ ≠ k₂ ∧ k₁ % q = k₂ % q)).card ≤ K / q := by
    intro k₁ hk₁
    let A := (Finset.Icc 1 K).filter (fun k₂ => k₂ % q = k₁ % q)
    let B := (Finset.Icc 1 K).filter (fun k₂ => k₁ ≠ k₂ ∧ k₁ % q = k₂ % q)
    have hmem : k₁ ∈ A := Finset.mem_filter.2 ⟨hk₁, rfl⟩
    have hB_eq : B = A.erase k₁ := by
      ext k₂
      simp only [B, A, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hk₂, hne, hmod⟩; exact ⟨hne.symm, hk₂, hmod.symm⟩
      · rintro ⟨hne, hk₂, hmod⟩; exact ⟨hk₂, hne.symm, hmod.symm⟩
    have hA_le : A.card ≤ K / q + 1 := switching_progression_card K hq k₁
    change B.card ≤ K / q
    rw [hB_eq, Finset.card_erase_of_mem hmem]
    exact Nat.sub_le_of_le_add hA_le
  calc ∑ k₁ ∈ Finset.Icc 1 K,
        ((Finset.Icc 1 K).filter (fun k₂ => k₁ ≠ k₂ ∧ k₁ % q = k₂ % q)).card
      ≤ ∑ _k₁ ∈ Finset.Icc 1 K, (K / q) := Finset.sum_le_sum hinner
    _ = K * (K / q) := by simp [Nat.card_Icc]

/-- Elementary telescoping tail bound: for `1 ≤ G₀ ≤ N`, `∑_{G₀ < g₀ ≤ N} 1 / g₀² ≤ 1 / G₀`. -/
theorem sum_inv_sq_tail_le {G₀ N : ℕ} (hG₀ : 1 ≤ G₀) :
    ∑ g₀ ∈ Finset.Ioc G₀ N, (1 : ℝ) / ((g₀ : ℝ) ^ 2) ≤ 1 / (G₀ : ℝ) := by
  by_cases hle : G₀ ≤ N
  · have hterm : ∀ g₀ ∈ Finset.Ioc G₀ N,
        (1 : ℝ) / ((g₀ : ℝ) ^ 2) ≤ 1 / ((g₀ - 1 : ℕ) : ℝ) - 1 / (g₀ : ℝ) := by
      intro g₀ hg₀
      have hg1 : 2 ≤ g₀ := by have := (Finset.mem_Ioc.1 hg₀).1; omega
      have hpos1 : (0 : ℝ) < ((g₀ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < g₀ - 1)
      have hpos2 : (0 : ℝ) < (g₀ : ℝ) := by positivity
      have hcast : ((g₀ - 1 : ℕ) : ℝ) = (g₀ : ℝ) - 1 := Nat.cast_sub (by omega)
      rw [div_sub_div _ _ hpos1.ne' hpos2.ne', hcast]
      have hnum : 1 * (g₀ : ℝ) - ((g₀ : ℝ) - 1) * 1 = 1 := by ring
      rw [hnum]
      apply one_div_le_one_div_of_le (by nlinarith)
      nlinarith
    refine (Finset.sum_le_sum hterm).trans ?_
    have htele : ∑ g₀ ∈ Finset.Ioc G₀ N, (1 / ((g₀ - 1 : ℕ) : ℝ) - 1 / (g₀ : ℝ)) =
        1 / (G₀ : ℝ) - 1 / (N : ℝ) := by
      have hrew : Finset.Ioc G₀ N = (Finset.Ico G₀ N).image (fun k => k + 1) := by
        ext x
        simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_Ico]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨k, ⟨h1, h2⟩, rfl⟩; omega
      rw [hrew, Finset.sum_image (fun a _ b _ h => by omega)]
      simp only [Nat.add_sub_cancel]
      have hneg : ∑ k ∈ Finset.Ico G₀ N, ((1 : ℝ) / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
          -(∑ k ∈ Finset.Ico G₀ N, ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 / (k : ℝ))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hneg, Finset.sum_Ico_sub (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) hle]
      ring
    rw [htele]
    have hN : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith
  · have hempty : Finset.Ioc G₀ N = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    positivity

/-- Elementary cubic tail bound: for `1 ≤ G₀`, `∑_{G₀ < g₀ ≤ N} 1 / g₀³ ≤ 1 / G₀²`. -/
theorem sum_inv_cube_tail_le {G₀ N : ℕ} (hG₀ : 1 ≤ G₀) :
    ∑ g₀ ∈ Finset.Ioc G₀ N, (1 : ℝ) / ((g₀ : ℝ) ^ 3) ≤ 1 / ((G₀ : ℝ) ^ 2) := by
  calc ∑ g₀ ∈ Finset.Ioc G₀ N, (1 : ℝ) / ((g₀ : ℝ) ^ 3)
      ≤ ∑ g₀ ∈ Finset.Ioc G₀ N, (1 / (G₀ : ℝ)) * (1 / ((g₀ : ℝ) ^ 2)) := by
        refine Finset.sum_le_sum fun g₀ hg₀ => ?_
        have hlt : (G₀ : ℝ) ≤ (g₀ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.1 hg₀).1.le
        have hGpos : (0 : ℝ) < (G₀ : ℝ) := by positivity
        have h1 : (1 : ℝ) / ((g₀ : ℝ) ^ 3) = (1 / (g₀ : ℝ)) * (1 / ((g₀ : ℝ) ^ 2)) := by ring
        rw [h1]
        exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hGpos hlt) (by positivity)
    _ = (1 / (G₀ : ℝ)) * ∑ g₀ ∈ Finset.Ioc G₀ N, (1 : ℝ) / ((g₀ : ℝ) ^ 2) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / (G₀ : ℝ)) * (1 / (G₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le hG₀) (by positivity)
    _ = 1 / ((G₀ : ℝ) ^ 2) := by ring

/-- **D11 `lem:diag_g0` (1) (Dyadic-Box Diagonal Contribution Bound)**:
On a dyadic box `d₁ ∈ [D₁_lo, D₁_hi]`, `d₂, d₂' ∈ [D₂_lo, D₂_hi]`, `k ∈ [1, K]`,
summing the progression bound `M / (d₁ * lcm(d₂, d₂')) + 1` over all diagonal tuples (`k₁ = k₂`)
is bounded by `D₁_hi * K * ∑_{g₀ ≤ D₂_hi} (D₂_hi / g₀)² * (M * g₀ / (D₁_lo * D₂_lo²) + 1)`. -/
theorem lem_diag_bound {D₁_lo D₁_hi D₂_lo D₂_hi M K : ℕ}
    (hD₁ : 1 ≤ D₁_lo) (hD₂ : 1 ≤ D₂_lo) :
    ∑ d₁ ∈ Finset.Icc D₁_lo D₁_hi, ∑ g₀ ∈ Finset.Icc 1 D₂_hi,
      ∑ p ∈ (Finset.Icc D₂_lo D₂_hi ×ˢ Finset.Icc D₂_lo D₂_hi).filter (fun p => Nat.gcd p.1 p.2 = g₀),
        ∑ _k ∈ Finset.Icc 1 K, ((M / (d₁ * Nat.lcm p.1 p.2) + 1 : ℕ) : ℝ) ≤
      (D₁_hi : ℝ) * (K : ℝ) *
        ∑ g₀ ∈ Finset.Icc 1 D₂_hi,
          ((D₂_hi : ℝ) / (g₀ : ℝ)) ^ 2 *
            ((M : ℝ) * (g₀ : ℝ) / ((D₁_lo : ℝ) * (D₂_lo : ℝ) ^ 2) + 1) := by
  have hterm : ∀ d₁ ∈ Finset.Icc D₁_lo D₁_hi, ∀ g₀ ∈ Finset.Icc 1 D₂_hi,
      ∀ p ∈ (Finset.Icc D₂_lo D₂_hi ×ˢ Finset.Icc D₂_lo D₂_hi).filter (fun p => Nat.gcd p.1 p.2 = g₀),
        ((M / (d₁ * Nat.lcm p.1 p.2) + 1 : ℕ) : ℝ) ≤
          (M : ℝ) * (g₀ : ℝ) / ((D₁_lo : ℝ) * (D₂_lo : ℝ) ^ 2) + 1 := by
    intro d₁ hd₁ g₀ hg₀ p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hd₁ hg₀ hp
    have hg0_pos : (0 : ℝ) < (g₀ : ℝ) := by exact_mod_cast (by omega : 0 < g₀)
    have hq_pos : 0 < d₁ * Nat.lcm p.1 p.2 :=
      Nat.mul_pos (by omega) (Nat.lcm_pos (by omega) (by omega))
    have hq_mul : (d₁ * Nat.lcm p.1 p.2) * g₀ = d₁ * p.1 * p.2 := by
      calc (d₁ * Nat.lcm p.1 p.2) * g₀ = d₁ * (Nat.gcd p.1 p.2 * Nat.lcm p.1 p.2) := by
            rw [hp.2]; ring
        _ = d₁ * (p.1 * p.2) := by rw [Nat.gcd_mul_lcm]
        _ = d₁ * p.1 * p.2 := by ring
    have hden_ge : ((D₁_lo : ℝ) * (D₂_lo : ℝ) ^ 2) ≤ ((d₁ * Nat.lcm p.1 p.2 : ℕ) : ℝ) * (g₀ : ℝ) := by
      have hnat : D₁_lo * D₂_lo ^ 2 ≤ d₁ * p.1 * p.2 := by
        calc D₁_lo * D₂_lo ^ 2 = D₁_lo * D₂_lo * D₂_lo := by ring
          _ ≤ d₁ * p.1 * p.2 := Nat.mul_le_mul (Nat.mul_le_mul hd₁.1 hp.1.1.1) hp.1.2.1
      rw [← hq_mul] at hnat
      exact_mod_cast hnat
    have hdiv_le : ((M / (d₁ * Nat.lcm p.1 p.2) : ℕ) : ℝ) ≤
        (M : ℝ) * (g₀ : ℝ) / ((D₁_lo : ℝ) * (D₂_lo : ℝ) ^ 2) := by
      have h1 : ((M / (d₁ * Nat.lcm p.1 p.2) : ℕ) : ℝ) * ((d₁ * Nat.lcm p.1 p.2 : ℕ) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self M (d₁ * Nat.lcm p.1 p.2)
      have hden_pos : (0 : ℝ) < (D₁_lo : ℝ) * (D₂_lo : ℝ) ^ 2 := by positivity
      rw [le_div_iff₀ hden_pos]
      calc ((M / (d₁ * Nat.lcm p.1 p.2) : ℕ) : ℝ) * ((D₁_lo : ℝ) * (D₂_lo : ℝ) ^ 2)
          ≤ ((M / (d₁ * Nat.lcm p.1 p.2) : ℕ) : ℝ) * (((d₁ * Nat.lcm p.1 p.2 : ℕ) : ℝ) * (g₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left hden_ge (Nat.cast_nonneg _)
        _ = (((M / (d₁ * Nat.lcm p.1 p.2) : ℕ) : ℝ) * ((d₁ * Nat.lcm p.1 p.2 : ℕ) : ℝ)) * (g₀ : ℝ) := by ring
        _ ≤ (M : ℝ) * (g₀ : ℝ) := mul_le_mul_of_nonneg_right h1 hg0_pos.le
    push_cast
    linarith
  have hinner : ∀ d₁ ∈ Finset.Icc D₁_lo D₁_hi,
      ∑ g₀ ∈ Finset.Icc 1 D₂_hi,
        ∑ p ∈ (Finset.Icc D₂_lo D₂_hi ×ˢ Finset.Icc D₂_lo D₂_hi).filter (fun p => Nat.gcd p.1 p.2 = g₀),
          ∑ _k ∈ Finset.Icc 1 K, ((M / (d₁ * Nat.lcm p.1 p.2) + 1 : ℕ) : ℝ) ≤
      (K : ℝ) * ∑ g₀ ∈ Finset.Icc 1 D₂_hi,
        ((D₂_hi : ℝ) / (g₀ : ℝ)) ^ 2 *
          ((M : ℝ) * (g₀ : ℝ) / ((D₁_lo : ℝ) * (D₂_lo : ℝ) ^ 2) + 1) := by
    intro d₁ hd₁
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun g₀ hg₀ => ?_
    have hg0_ge : 1 ≤ g₀ := (Finset.mem_Icc.1 hg₀).1
    have hcard_p : (((Finset.Icc D₂_lo D₂_hi ×ˢ Finset.Icc D₂_lo D₂_hi).filter
        (fun p => Nat.gcd p.1 p.2 = g₀)).card : ℝ) ≤ ((D₂_hi : ℝ) / (g₀ : ℝ)) ^ 2 := by
      have hsub : (Finset.Icc D₂_lo D₂_hi ×ˢ Finset.Icc D₂_lo D₂_hi).filter (fun p => Nat.gcd p.1 p.2 = g₀) ⊆
          (Finset.Icc 1 D₂_hi ×ˢ Finset.Icc 1 D₂_hi).filter (fun p => Nat.gcd p.1 p.2 = g₀) := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        exact ⟨⟨⟨by omega, hp.1.1.2⟩, ⟨by omega, hp.1.2.2⟩⟩, hp.2⟩
      have hc1 : ((Finset.Icc D₂_lo D₂_hi ×ˢ Finset.Icc D₂_lo D₂_hi).filter
          (fun p => Nat.gcd p.1 p.2 = g₀)).card ≤ (D₂_hi / g₀) ^ 2 :=
        (Finset.card_le_card hsub).trans (card_pairs_gcd_eq_le D₂_hi hg0_ge)
      have hc2 : ((D₂_hi / g₀ : ℕ) : ℝ) ≤ (D₂_hi : ℝ) / (g₀ : ℝ) :=
        Nat.cast_div_le
      calc (((Finset.Icc D₂_lo D₂_hi ×ˢ Finset.Icc D₂_lo D₂_hi).filter
              (fun p => Nat.gcd p.1 p.2 = g₀)).card : ℝ)
          ≤ ((D₂_hi / g₀ : ℕ) : ℝ) ^ 2 := by exact_mod_cast hc1
        _ ≤ ((D₂_hi : ℝ) / (g₀ : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hc2 2
    calc ∑ p ∈ (Finset.Icc D₂_lo D₂_hi ×ˢ Finset.Icc D₂_lo D₂_hi).filter (fun p => Nat.gcd p.1 p.2 = g₀),
          ∑ _k ∈ Finset.Icc 1 K, ((M / (d₁ * Nat.lcm p.1 p.2) + 1 : ℕ) : ℝ)
        ≤ ∑ _p ∈ (Finset.Icc D₂_lo D₂_hi ×ˢ Finset.Icc D₂_lo D₂_hi).filter (fun p => Nat.gcd p.1 p.2 = g₀),
          ∑ _k ∈ Finset.Icc 1 K, ((M : ℝ) * (g₀ : ℝ) / ((D₁_lo : ℝ) * (D₂_lo : ℝ) ^ 2) + 1) :=
          Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun _ _ => hterm d₁ hd₁ g₀ hg₀ p hp
      _ = (((Finset.Icc D₂_lo D₂_hi ×ˢ Finset.Icc D₂_lo D₂_hi).filter
            (fun p => Nat.gcd p.1 p.2 = g₀)).card : ℝ) *
            ((K : ℝ) * ((M : ℝ) * (g₀ : ℝ) / ((D₁_lo : ℝ) * (D₂_lo : ℝ) ^ 2) + 1)) := by
          simp [Nat.card_Icc]; ring
      _ ≤ ((D₂_hi : ℝ) / (g₀ : ℝ)) ^ 2 *
            ((K : ℝ) * ((M : ℝ) * (g₀ : ℝ) / ((D₁_lo : ℝ) * (D₂_lo : ℝ) ^ 2) + 1)) :=
          mul_le_mul_of_nonneg_right hcard_p (by positivity)
      _ = (K : ℝ) * (((D₂_hi : ℝ) / (g₀ : ℝ)) ^ 2 *
            ((M : ℝ) * (g₀ : ℝ) / ((D₁_lo : ℝ) * (D₂_lo : ℝ) ^ 2) + 1)) := by ring
  have hcard_d1 : ((Finset.Icc D₁_lo D₁_hi).card : ℝ) ≤ (D₁_hi : ℝ) := by
    have : (Finset.Icc D₁_lo D₁_hi).card ≤ D₁_hi := by
      rw [Nat.card_Icc]; omega
    exact_mod_cast this
  calc ∑ d₁ ∈ Finset.Icc D₁_lo D₁_hi, ∑ g₀ ∈ Finset.Icc 1 D₂_hi,
        ∑ p ∈ (Finset.Icc D₂_lo D₂_hi ×ˢ Finset.Icc D₂_lo D₂_hi).filter (fun p => Nat.gcd p.1 p.2 = g₀),
          ∑ _k ∈ Finset.Icc 1 K, ((M / (d₁ * Nat.lcm p.1 p.2) + 1 : ℕ) : ℝ)
      ≤ ∑ _d₁ ∈ Finset.Icc D₁_lo D₁_hi,
          (K : ℝ) * ∑ g₀ ∈ Finset.Icc 1 D₂_hi,
            ((D₂_hi : ℝ) / (g₀ : ℝ)) ^ 2 *
              ((M : ℝ) * (g₀ : ℝ) / ((D₁_lo : ℝ) * (D₂_lo : ℝ) ^ 2) + 1) :=
        Finset.sum_le_sum hinner
    _ = ((Finset.Icc D₁_lo D₁_hi).card : ℝ) *
          ((K : ℝ) * ∑ g₀ ∈ Finset.Icc 1 D₂_hi,
            ((D₂_hi : ℝ) / (g₀ : ℝ)) ^ 2 *
              ((M : ℝ) * (g₀ : ℝ) / ((D₁_lo : ℝ) * (D₂_lo : ℝ) ^ 2) + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (D₁_hi : ℝ) * ((K : ℝ) * ∑ g₀ ∈ Finset.Icc 1 D₂_hi,
          ((D₂_hi : ℝ) / (g₀ : ℝ)) ^ 2 *
            ((M : ℝ) * (g₀ : ℝ) / ((D₁_lo : ℝ) * (D₂_lo : ℝ) ^ 2) + 1)) :=
        mul_le_mul_of_nonneg_right hcard_d1
          (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity))
    _ = _ := by ring

/-- **D11 `lem:diag_g0` (2) (Large-`g₀` Off-Diagonal Bound with Explicit `1 / G₀` Tail)**:
Summing over `g₀ > G₀` (`G₀ ≥ 1`), `d₁ ∈ [D₁_lo, D₁_hi]`, `(d₂, d₂')` with `gcd = g₀`, and
off-diagonal `(k₁, k₂) ∈ [1, K]²` with `k₁ ≠ k₂` and `k₁ ≡ k₂ (mod d₁ g₀)` yields an explicit
`1 / G₀` saving via `card_offdiag_congr_pairs_le`, `sum_inv_sq_tail_le`, and `sum_inv_cube_tail_le`. -/
theorem lem_large_g0_offdiag_bound {D₁_lo D₁_hi D₂_lo D₂_hi M K G₀ : ℕ}
    (hD₁ : 1 ≤ D₁_lo) (hD₂ : 1 ≤ D₂_lo) (hG₀ : 1 ≤ G₀) :
    ∑ g₀ ∈ Finset.Ioc G₀ D₂_hi, ∑ d₁ ∈ Finset.Icc D₁_lo D₁_hi,
      ∑ p ∈ (Finset.Icc D₂_lo D₂_hi ×ˢ Finset.Icc D₂_lo D₂_hi).filter (fun p => Nat.gcd p.1 p.2 = g₀),
        ∑ _kp ∈ (Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter
            (fun kp => kp.1 ≠ kp.2 ∧ kp.1 % (d₁ * g₀) = kp.2 % (d₁ * g₀)),
          ((M / (d₁ * Nat.lcm p.1 p.2) + 1 : ℕ) : ℝ) ≤
      ((D₁_hi : ℝ) * (D₂_hi : ℝ) ^ 2 * (K : ℝ) ^ 2 * (M : ℝ) /
          ((D₁_lo : ℝ) ^ 2 * (D₂_lo : ℝ) ^ 2)) * (1 / (G₀ : ℝ)) +
      ((D₁_hi : ℝ) * (D₂_hi : ℝ) ^ 2 * (K : ℝ) ^ 2 / (D₁_lo : ℝ)) * (1 / ((G₀ : ℝ) ^ 2)) := by
  have hg₀_term : ∀ g₀ ∈ Finset.Ioc G₀ D₂_hi,
      ∑ d₁ ∈ Finset.Icc D₁_lo D₁_hi,
        ∑ p ∈ (Finset.Icc D₂_lo D₂_hi ×ˢ Finset.Icc D₂_lo D₂_hi).filter (fun p => Nat.gcd p.1 p.2 = g₀),
          ∑ _kp ∈ (Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter
              (fun kp => kp.1 ≠ kp.2 ∧ kp.1 % (d₁ * g₀) = kp.2 % (d₁ * g₀)),
            ((M / (d₁ * Nat.lcm p.1 p.2) + 1 : ℕ) : ℝ) ≤
      ((D₁_hi : ℝ) * (D₂_hi : ℝ) ^ 2 * (K : ℝ) ^ 2 * (M : ℝ) /
          ((D₁_lo : ℝ) ^ 2 * (D₂_lo : ℝ) ^ 2)) * (1 / ((g₀ : ℝ) ^ 2)) +
      ((D₁_hi : ℝ) * (D₂_hi : ℝ) ^ 2 * (K : ℝ) ^ 2 / (D₁_lo : ℝ)) * (1 / ((g₀ : ℝ) ^ 3)) := by
    intro g₀ hg₀
    have hg0_ge : 1 ≤ g₀ := by have := (Finset.mem_Ioc.1 hg₀).1; omega
    have hg0_pos : (0 : ℝ) < (g₀ : ℝ) := by positivity
    have hD1_pos : (0 : ℝ) < (D₁_lo : ℝ) := by positivity
    have hD2_pos : (0 : ℝ) < (D₂_lo : ℝ) := by positivity
    have hcard_p : (((Finset.Icc D₂_lo D₂_hi ×ˢ Finset.Icc D₂_lo D₂_hi).filter
        (fun p => Nat.gcd p.1 p.2 = g₀)).card : ℝ) ≤ ((D₂_hi : ℝ) / (g₀ : ℝ)) ^ 2 := by
      have hsub : (Finset.Icc D₂_lo D₂_hi ×ˢ Finset.Icc D₂_lo D₂_hi).filter (fun p => Nat.gcd p.1 p.2 = g₀) ⊆
          (Finset.Icc 1 D₂_hi ×ˢ Finset.Icc 1 D₂_hi).filter (fun p => Nat.gcd p.1 p.2 = g₀) := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        exact ⟨⟨⟨by omega, hp.1.1.2⟩, ⟨by omega, hp.1.2.2⟩⟩, hp.2⟩
      have hc1 : ((Finset.Icc D₂_lo D₂_hi ×ˢ Finset.Icc D₂_lo D₂_hi).filter
          (fun p => Nat.gcd p.1 p.2 = g₀)).card ≤ (D₂_hi / g₀) ^ 2 :=
        (Finset.card_le_card hsub).trans (card_pairs_gcd_eq_le D₂_hi hg0_ge)
      calc (((Finset.Icc D₂_lo D₂_hi ×ˢ Finset.Icc D₂_lo D₂_hi).filter
              (fun p => Nat.gcd p.1 p.2 = g₀)).card : ℝ)
          ≤ ((D₂_hi / g₀ : ℕ) : ℝ) ^ 2 := by exact_mod_cast hc1
        _ ≤ ((D₂_hi : ℝ) / (g₀ : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) Nat.cast_div_le 2
    have hd1_term : ∀ d₁ ∈ Finset.Icc D₁_lo D₁_hi,
        ∑ p ∈ (Finset.Icc D₂_lo D₂_hi ×ˢ Finset.Icc D₂_lo D₂_hi).filter (fun p => Nat.gcd p.1 p.2 = g₀),
          ∑ _kp ∈ (Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter
              (fun kp => kp.1 ≠ kp.2 ∧ kp.1 % (d₁ * g₀) = kp.2 % (d₁ * g₀)),
            ((M / (d₁ * Nat.lcm p.1 p.2) + 1 : ℕ) : ℝ) ≤
        ((D₂_hi : ℝ) / (g₀ : ℝ)) ^ 2 * ((K : ℝ) ^ 2 / ((D₁_lo : ℝ) * (g₀ : ℝ))) *
          ((M : ℝ) * (g₀ : ℝ) / ((D₁_lo : ℝ) * (D₂_lo : ℝ) ^ 2) + 1) := by
      intro d₁ hd₁
      have hd1_ge : D₁_lo ≤ d₁ := (Finset.mem_Icc.1 hd₁).1
      have hcard_kp : (((Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter
          (fun kp => kp.1 ≠ kp.2 ∧ kp.1 % (d₁ * g₀) = kp.2 % (d₁ * g₀))).card : ℝ) ≤
          (K : ℝ) ^ 2 / ((D₁_lo : ℝ) * (g₀ : ℝ)) := by
        have hc1 := card_offdiag_congr_pairs_le K (q := d₁ * g₀) (Nat.mul_pos (by omega) hg0_ge)
        have hc1R : (((Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter
            (fun kp => kp.1 ≠ kp.2 ∧ kp.1 % (d₁ * g₀) = kp.2 % (d₁ * g₀))).card : ℝ) ≤
            (K : ℝ) * ((K / (d₁ * g₀) : ℕ) : ℝ) := by exact_mod_cast hc1
        refine hc1R.trans ?_
        have hdiv : ((K / (d₁ * g₀) : ℕ) : ℝ) ≤ (K : ℝ) / ((D₁_lo : ℝ) * (g₀ : ℝ)) := by
          refine Nat.cast_div_le.trans ?_
          apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
          have hmul : D₁_lo * g₀ ≤ d₁ * g₀ := Nat.mul_le_mul_right g₀ hd1_ge
          exact_mod_cast hmul
        calc (K : ℝ) * ((K / (d₁ * g₀) : ℕ) : ℝ)
            ≤ (K : ℝ) * ((K : ℝ) / ((D₁_lo : ℝ) * (g₀ : ℝ))) :=
              mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)
          _ = (K : ℝ) ^ 2 / ((D₁_lo : ℝ) * (g₀ : ℝ)) := by ring
      have hp_bound : ∀ p ∈ (Finset.Icc D₂_lo D₂_hi ×ˢ Finset.Icc D₂_lo D₂_hi).filter
          (fun p => Nat.gcd p.1 p.2 = g₀),
          ((M / (d₁ * Nat.lcm p.1 p.2) + 1 : ℕ) : ℝ) ≤
            (M : ℝ) * (g₀ : ℝ) / ((D₁_lo : ℝ) * (D₂_lo : ℝ) ^ 2) + 1 := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        have hq_mul : (d₁ * Nat.lcm p.1 p.2) * g₀ = d₁ * p.1 * p.2 := by
          calc (d₁ * Nat.lcm p.1 p.2) * g₀ = d₁ * (Nat.gcd p.1 p.2 * Nat.lcm p.1 p.2) := by
                rw [hp.2]; ring
            _ = d₁ * (p.1 * p.2) := by rw [Nat.gcd_mul_lcm]
            _ = d₁ * p.1 * p.2 := by ring
        have hden_ge : ((D₁_lo : ℝ) * (D₂_lo : ℝ) ^ 2) ≤
            ((d₁ * Nat.lcm p.1 p.2 : ℕ) : ℝ) * (g₀ : ℝ) := by
          have hnat : D₁_lo * D₂_lo ^ 2 ≤ d₁ * p.1 * p.2 := by
            calc D₁_lo * D₂_lo ^ 2 = D₁_lo * D₂_lo * D₂_lo := by ring
              _ ≤ d₁ * p.1 * p.2 := Nat.mul_le_mul (Nat.mul_le_mul hd1_ge hp.1.1.1) hp.1.2.1
          rw [← hq_mul] at hnat
          exact_mod_cast hnat
        have h1 : ((M / (d₁ * Nat.lcm p.1 p.2) : ℕ) : ℝ) * ((d₁ * Nat.lcm p.1 p.2 : ℕ) : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self M (d₁ * Nat.lcm p.1 p.2)
        have hdiv_le : ((M / (d₁ * Nat.lcm p.1 p.2) : ℕ) : ℝ) ≤
            (M : ℝ) * (g₀ : ℝ) / ((D₁_lo : ℝ) * (D₂_lo : ℝ) ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          calc ((M / (d₁ * Nat.lcm p.1 p.2) : ℕ) : ℝ) * ((D₁_lo : ℝ) * (D₂_lo : ℝ) ^ 2)
              ≤ ((M / (d₁ * Nat.lcm p.1 p.2) : ℕ) : ℝ) * (((d₁ * Nat.lcm p.1 p.2 : ℕ) : ℝ) * (g₀ : ℝ)) :=
                mul_le_mul_of_nonneg_left hden_ge (Nat.cast_nonneg _)
            _ = (((M / (d₁ * Nat.lcm p.1 p.2) : ℕ) : ℝ) * ((d₁ * Nat.lcm p.1 p.2 : ℕ) : ℝ)) * (g₀ : ℝ) := by ring
            _ ≤ (M : ℝ) * (g₀ : ℝ) := mul_le_mul_of_nonneg_right h1 hg0_pos.le
        push_cast; linarith
      calc ∑ p ∈ (Finset.Icc D₂_lo D₂_hi ×ˢ Finset.Icc D₂_lo D₂_hi).filter (fun p => Nat.gcd p.1 p.2 = g₀),
            ∑ _kp ∈ (Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter
                (fun kp => kp.1 ≠ kp.2 ∧ kp.1 % (d₁ * g₀) = kp.2 % (d₁ * g₀)),
              ((M / (d₁ * Nat.lcm p.1 p.2) + 1 : ℕ) : ℝ)
          ≤ ∑ _p ∈ (Finset.Icc D₂_lo D₂_hi ×ˢ Finset.Icc D₂_lo D₂_hi).filter (fun p => Nat.gcd p.1 p.2 = g₀),
              (((Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter
                (fun kp => kp.1 ≠ kp.2 ∧ kp.1 % (d₁ * g₀) = kp.2 % (d₁ * g₀))).card : ℝ) *
                ((M : ℝ) * (g₀ : ℝ) / ((D₁_lo : ℝ) * (D₂_lo : ℝ) ^ 2) + 1) := by
            refine Finset.sum_le_sum fun p hp => ?_
            calc ∑ _kp ∈ (Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter
                    (fun kp => kp.1 ≠ kp.2 ∧ kp.1 % (d₁ * g₀) = kp.2 % (d₁ * g₀)),
                  ((M / (d₁ * Nat.lcm p.1 p.2) + 1 : ℕ) : ℝ)
                ≤ ∑ _kp ∈ (Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter
                    (fun kp => kp.1 ≠ kp.2 ∧ kp.1 % (d₁ * g₀) = kp.2 % (d₁ * g₀)),
                  ((M : ℝ) * (g₀ : ℝ) / ((D₁_lo : ℝ) * (D₂_lo : ℝ) ^ 2) + 1) :=
                  Finset.sum_le_sum fun _ _ => hp_bound p hp
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (((Finset.Icc D₂_lo D₂_hi ×ˢ Finset.Icc D₂_lo D₂_hi).filter
              (fun p => Nat.gcd p.1 p.2 = g₀)).card : ℝ) *
              ((((Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter
                (fun kp => kp.1 ≠ kp.2 ∧ kp.1 % (d₁ * g₀) = kp.2 % (d₁ * g₀))).card : ℝ) *
                ((M : ℝ) * (g₀ : ℝ) / ((D₁_lo : ℝ) * (D₂_lo : ℝ) ^ 2) + 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((D₂_hi : ℝ) / (g₀ : ℝ)) ^ 2 *
              (((K : ℝ) ^ 2 / ((D₁_lo : ℝ) * (g₀ : ℝ))) *
                ((M : ℝ) * (g₀ : ℝ) / ((D₁_lo : ℝ) * (D₂_lo : ℝ) ^ 2) + 1)) :=
            mul_le_mul hcard_p (mul_le_mul_of_nonneg_right hcard_kp (by positivity))
              (by positivity) (by positivity)
        _ = _ := by ring
    have hcard_d1 : ((Finset.Icc D₁_lo D₁_hi).card : ℝ) ≤ (D₁_hi : ℝ) := by
      have : (Finset.Icc D₁_lo D₁_hi).card ≤ D₁_hi := by rw [Nat.card_Icc]; omega
      exact_mod_cast this
    calc ∑ d₁ ∈ Finset.Icc D₁_lo D₁_hi,
          ∑ p ∈ (Finset.Icc D₂_lo D₂_hi ×ˢ Finset.Icc D₂_lo D₂_hi).filter (fun p => Nat.gcd p.1 p.2 = g₀),
            ∑ _kp ∈ (Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter
                (fun kp => kp.1 ≠ kp.2 ∧ kp.1 % (d₁ * g₀) = kp.2 % (d₁ * g₀)),
              ((M / (d₁ * Nat.lcm p.1 p.2) + 1 : ℕ) : ℝ)
        ≤ ((Finset.Icc D₁_lo D₁_hi).card : ℝ) *
            (((D₂_hi : ℝ) / (g₀ : ℝ)) ^ 2 * ((K : ℝ) ^ 2 / ((D₁_lo : ℝ) * (g₀ : ℝ))) *
              ((M : ℝ) * (g₀ : ℝ) / ((D₁_lo : ℝ) * (D₂_lo : ℝ) ^ 2) + 1)) := by
          refine (Finset.sum_le_sum hd1_term).trans_eq ?_
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (D₁_hi : ℝ) *
            (((D₂_hi : ℝ) / (g₀ : ℝ)) ^ 2 * ((K : ℝ) ^ 2 / ((D₁_lo : ℝ) * (g₀ : ℝ))) *
              ((M : ℝ) * (g₀ : ℝ) / ((D₁_lo : ℝ) * (D₂_lo : ℝ) ^ 2) + 1)) :=
          mul_le_mul_of_nonneg_right hcard_d1 (by positivity)
      _ = ((D₁_hi : ℝ) * (D₂_hi : ℝ) ^ 2 * (K : ℝ) ^ 2 * (M : ℝ) /
            ((D₁_lo : ℝ) ^ 2 * (D₂_lo : ℝ) ^ 2)) * (1 / ((g₀ : ℝ) ^ 2)) +
          ((D₁_hi : ℝ) * (D₂_hi : ℝ) ^ 2 * (K : ℝ) ^ 2 / (D₁_lo : ℝ)) * (1 / ((g₀ : ℝ) ^ 3)) := by
          field_simp
  refine (Finset.sum_le_sum hg₀_term).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le hG₀) (by positivity))
    (mul_le_mul_of_nonneg_left (sum_inv_cube_tail_le hG₀) (by positivity))

end DigitSums.TierCBilinearDispersion

#print axioms DigitSums.TierCBilinearDispersion.bilinear_cs_outer
#print axioms DigitSums.TierCBilinearDispersion.bilinear_cs_outer_bounded
#print axioms DigitSums.TierCBilinearDispersion.switching_coprime_of_coprime_a
#print axioms DigitSums.TierCBilinearDispersion.switching_compatibility
#print axioms DigitSums.TierCBilinearDispersion.switching_lcm_single_class
#print axioms DigitSums.TierCBilinearDispersion.switching_progression_card
#print axioms DigitSums.TierCBilinearDispersion.card_pairs_gcd_eq_le
#print axioms DigitSums.TierCBilinearDispersion.card_offdiag_congr_pairs_le
#print axioms DigitSums.TierCBilinearDispersion.sum_inv_sq_tail_le
#print axioms DigitSums.TierCBilinearDispersion.sum_inv_cube_tail_le
#print axioms DigitSums.TierCBilinearDispersion.lem_diag_bound
#print axioms DigitSums.TierCBilinearDispersion.lem_large_g0_offdiag_bound
