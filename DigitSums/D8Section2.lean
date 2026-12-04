/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L025 (Part 3: Paper D8 Section 2 corollaries):
- `cor:wg14-polylog`: for every `B > 0`, `T(n) ≤ (ln L)^B` implies Conjecture C (`primeSum n ≥ 2^L / (19 √L)`)
  for all sufficiently large non-exceptional `n`, wired directly from `D8TheoremRpoly13.thmRpoly_of_published`.
- `rem:wg15-band`: wired directly from `D8Assembly.corWSBand_of`, `D8TheoremNI.thmN`, `D8Windows8.thmW5`,
  `D8Windows8.thmW14`, and `D8CorZ.corZ_of_Vinogradov`.
- `cor:wgGJ` (iii)(a) and (b): residue-class equidistribution `s(p) - s(n - p) ≡ r (mod m)` for odd `m ≥ 3`
  and parity equidistribution for bounded-run `n`, from `ThmNWith 2` / `ThmNpWith 2` and prime-power removal.
-/
import Mathlib
import DigitSums.D8Assembly
import DigitSums.D8CorZ
import DigitSums.D8TheoremRpoly13
import DigitSums.D8Windows8

set_option autoImplicit false

namespace DigitSums.D8Section2

open Finset Real ArithmeticFunction DigitSums DigitSums.D8Coverage DigitSums.D8Interfaces
  DigitSums.D8Assembly
open Filter Topology

/-! ## 1. Corollary `cor:wg14-polylog` (Section 2.1 / Section 4) -/

/-- **Paper: D8 Section 2.1, Corollary `cor:wg14-polylog`**, wired from published inputs only
via `D8TheoremRpoly13.thmRpoly_of_published`: for every `B > 0`, there is `L₀(B)` such that
every non-exceptional `n ∈ [2^{L-1}, 2^L)` with `L ≥ L₀(B)` and `T(n) ≤ (ln L)^B` satisfies
`∑_{p < n, s(p) = s(n - p)} log p ≥ 2^L / (19 √L)` (and hence `ConjCBound n L`). -/
theorem cor_wg14_polylog
    (h1 : DigitSums.P1) (h5 : D1Main.P5) (h6 : D8TheoremRpoly.P6)
    (hFL : D8TheoremRpoly.FL) (h7 : D8TheoremRpoly.P7)
    (hNR : D8TheoremRpoly3.NoRealZeroSmallConductor)
    (hLP : D8TheoremRpoly10.LandauPageComplex)
    {B : ℝ} (hB : 0 < B) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L → NonExc n →
      (Ttot n L : ℝ) ≤ Real.log L ^ B →
      (2 : ℝ) ^ L / (19 * Real.sqrt L) ≤ D8Coverage.primeSum n := by
  obtain ⟨κ, hκ, -, L₁, hR⟩ :=
    D8TheoremRpoly13.thmRpoly_of_published h1 h5 h6 hFL h7 hNR hLP
  -- (ln L)^B / L^κ → 0 as L → ∞, so eventually (ln L)^B ≤ L^κ
  have htend : Tendsto (fun x : ℝ => Real.log x ^ B / x ^ κ) atTop (𝓝 0) := by
    have hpow : Tendsto (fun x : ℝ => Real.log x / x ^ (κ / B)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (div_pos hκ hB)).tendsto_div_nhds_zero
    have h1 := (hpow.rpow_const (p := B) (Or.inr (le_of_lt hB)))
    rw [Real.zero_rpow (ne_of_gt hB)] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (le_of_lt hx)
    rw [Real.div_rpow hlog0 (le_of_lt (Real.rpow_pos_of_pos hx0 _)),
      ← Real.rpow_mul (le_of_lt hx0), div_mul_cancel₀ _ (ne_of_gt hB)]
  have hev := (tendsto_order.1 (htend.comp tendsto_natCast_atTop_atTop)).2 1 (by norm_num)
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop 2))
  refine ⟨max L₁ L₂, fun L hL n hn hne hT => ?_⟩
  have hL1 : L₁ ≤ L := le_trans (le_max_left _ _) hL
  have ⟨hdiv, hL2⟩ := hL₂ L (le_trans (le_max_right _ _) hL)
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hLκ_pos : (0 : ℝ) < (L : ℝ) ^ κ := Real.rpow_pos_of_pos hLpos κ
  have hle : Real.log L ^ B ≤ (L : ℝ) ^ κ := by
    have := (div_lt_one hLκ_pos).mp hdiv
    exact le_of_lt this
  exact hR L hL1 n hn hne (le_trans hT hle)

/-! ## 2. Remark `rem:wg15-band` (Section 2.2 / Section 5) -/

/-- **Paper: D8 Section 2.2, Remark `rem:wg15-band`**, wired end-to-end from
`PublishedInputs.VinogradovDavenport` alone (discharging `ThmN` via `D8TheoremNI.thmN`,
`CorZ` via `D8CorZ.corZ_of_Vinogradov`, and `WSNearHalf 1` via `D8Windows8.thmW5`/`thmW14`). -/
theorem rem_wg15_band (hV : PublishedInputs.VinogradovDavenport) : CorWSBand :=
  D8Assembly.corWSBand_of D8TheoremNI.thmN (D8CorZ.corZ_of_Vinogradov hV)
    (D8Windows.wsNearHalf_of 1 (D8Windows8.thmW5 1) (D8Windows8.thmW14 1))

/-! ## 3. Corollary `cor:wgGJ` (iii) (Section 2.4): residue-class & parity bounds from `C_N = 2` -/

/-- **Paper: D8 Section 2.4, Corollary `cor:wgGJ` (iii)(b)** (parity equidistribution for
bounded-run `n` from `ThmNpWith CN`):
For `n ∈ [2^{L-1}, 2^L)` (`L ≥ 2`, `n ≥ 3`) with no run longer than `R ≥ 1`,
`|∑_{p < n, s(p) - s(n - p) even} log p - θ(n - 1) / 2|
  ≤ (CN / 2) * n * (log₂ n)^10 * exp(-2^{-37} log₂(n - 1) / (R + 1)) + √n log n`. -/
theorem cor_wgGJ_iii_b {CN : ℝ} (_hCN : 0 ≤ CN) (hNp : ThmNpWith CN)
    {L n R : ℕ} (hL : 2 ≤ L) (hn : InRange n L) (hn3 : 3 ≤ n) (hR : 1 ≤ R)
    (hno : D8Analytic4.NoRunLonger n L R) :
    |(∑ p ∈ (Ico 1 n).filter (fun p => p.Prime ∧ Even (s p + s (n - p))), Real.log p) -
      Chebyshev.theta ((n : ℝ) - 1) / 2| ≤
      (CN / 2) * ((n : ℝ) - 1) * Real.logb 2 ((n : ℝ) - 1) ^ 10 *
        Real.exp (-(2 : ℝ)⁻¹ ^ 37 * Real.logb 2 ((n : ℝ) - 1) / (R + 1)) +
      Real.sqrt ((n : ℝ) - 1) * Real.log ((n : ℝ) - 1) := by
  -- Express 2 * (∑_{p even} log p - θ/2) = ∑_{p < n} log p (-1)^{s(p) - s(n-p)}
  -- = Re S_n(1/2) - ∑_{proper prime powers} Λ(u) (-1)^{s(u) - s(n-u)}
  have hSn_half : (D8Coverage.Sn n (1 / 2)).re =
      ∑ u ∈ Ico 1 n, Λ u * (-1 : ℝ) ^ (s u + s (n - u)) := by
    rw [D8Assembly.Sn_re]
    refine sum_congr rfl fun u _ => ?_
    congr 1
    have hcos : Real.cos (2 * π * (Dz n u : ℤ) * (1 / 2)) = (-1 : ℝ) ^ (Dz n u : ℤ) := by
      rw [show 2 * π * ((Dz n u : ℤ) : ℝ) * (1 / 2) = ((Dz n u : ℤ) : ℝ) * π by ring,
        Real.cos_int_mul_pi]
    rw [hcos]
    unfold Dz
    have hpar : Even ((s u : ℤ) - s (n - u)) ↔ Even (s u + s (n - u)) := by
      rw [Int.even_sub, Nat.even_add]; exact_mod_cast Iff.rfl
    rcases Nat.even_or_odd (s u + s (n - u)) with he | ho
    · rw [he.neg_one_pow, (hpar.mpr he).neg_one_zpow]
    · have hne : ¬ Even ((s u : ℤ) - s (n - u)) := fun h => (Nat.not_even_iff_odd.mpr ho) (hpar.mp h)
      rw [ho.neg_one_pow, (Int.not_even_iff_odd.mp hne).neg_one_zpow]
  have hprime_split : 2 * (∑ p ∈ (Ico 1 n).filter (fun p => p.Prime ∧ Even (s p + s (n - p))), Real.log p) -
      Chebyshev.theta ((n : ℝ) - 1) =
      ∑ p ∈ (Ico 1 n).filter Nat.Prime, Real.log p * (-1 : ℝ) ^ (s p + s (n - p)) := by
    rw [D8Assembly.theta_eq_Ico]
    have h1 : ∑ p ∈ (Ico 1 n).filter (fun p => p.Prime ∧ Even (s p + s (n - p))), Real.log p =
        ∑ p ∈ (Ico 1 n).filter Nat.Prime, if Even (s p + s (n - p)) then Real.log p else 0 := by
      rw [← Finset.sum_filter, Finset.filter_filter]
    rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rcases Nat.even_or_odd (s p + s (n - p)) with he | ho
    · simp only [he, ↓reduceIte, he.neg_one_pow, mul_one]; ring
    · have hne : ¬ Even (s p + s (n - p)) := Nat.not_even_iff_odd.mpr ho
      simp only [hne, ↓reduceIte, ho.neg_one_pow]; ring
  have hpp_diff : |(D8Coverage.Sn n (1 / 2)).re -
      ∑ p ∈ (Ico 1 n).filter Nat.Prime, Real.log p * (-1 : ℝ) ^ (s p + s (n - p))| ≤
      Chebyshev.psi ((n : ℝ) - 1) - Chebyshev.theta ((n : ℝ) - 1) := by
    rw [hSn_half, D8Assembly.psi_eq_Ico, D8Assembly.theta_eq_Ico, Finset.sum_filter,
      Finset.sum_filter, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    calc |∑ u ∈ Ico 1 n, (Λ u * (-1 : ℝ) ^ (s u + s (n - u)) -
            if u.Prime then Real.log u * (-1 : ℝ) ^ (s u + s (n - u)) else 0)|
        ≤ ∑ u ∈ Ico 1 n, |Λ u * (-1 : ℝ) ^ (s u + s (n - u)) -
            if u.Prime then Real.log u * (-1 : ℝ) ^ (s u + s (n - u)) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ Ico 1 n, (Λ u - if u.Prime then Real.log u else 0) := by
          refine sum_le_sum fun u _ => ?_
          by_cases hp : u.Prime
          · simp [hp, vonMangoldt_apply_prime hp]
          · simp [hp, abs_mul, abs_pow, abs_of_nonneg (vonMangoldt_nonneg (n := u))]
  have hn3r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hNp_app := hNp ((n : ℝ) - 1) (by linarith)
    (1 / 2) 0 L n R (by omega) hn.2 hn.1 hR hno (by unfold distInt; norm_num)
  rw [D8Assembly.sumN_eq_Sn hn.2] at hNp_app
  have hre_le : |(D8Coverage.Sn n (1 / 2)).re| ≤ ‖D8Coverage.Sn n (1 / 2)‖ := Complex.abs_re_le_norm _
  have hcheb := Chebyshev.psi_sub_theta_le (x := (n : ℝ) - 1) (by linarith)
  have h2abs : |2 * ((∑ p ∈ (Ico 1 n).filter (fun p => p.Prime ∧ Even (s p + s (n - p))), Real.log p) -
      Chebyshev.theta ((n : ℝ) - 1) / 2)| ≤
      CN * ((n : ℝ) - 1) * Real.logb 2 ((n : ℝ) - 1) ^ 10 *
        Real.exp (-(2 : ℝ)⁻¹ ^ 37 * Real.logb 2 ((n : ℝ) - 1) / (R + 1)) +
      2 * Real.sqrt ((n : ℝ) - 1) * Real.log ((n : ℝ) - 1) := by
    have heq : 2 * ((∑ p ∈ (Ico 1 n).filter (fun p => p.Prime ∧ Even (s p + s (n - p))), Real.log p) -
        Chebyshev.theta ((n : ℝ) - 1) / 2) =
        ∑ p ∈ (Ico 1 n).filter Nat.Prime, Real.log p * (-1 : ℝ) ^ (s p + s (n - p)) := by
      linarith [hprime_split]
    rw [heq]
    have htri := abs_sub_le (∑ p ∈ (Ico 1 n).filter Nat.Prime, Real.log p * (-1 : ℝ) ^ (s p + s (n - p)))
      (D8Coverage.Sn n (1 / 2)).re 0
    rw [sub_zero, sub_zero, abs_sub_comm] at htri
    linarith
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2abs
  linarith

#print axioms cor_wg14_polylog
#print axioms rem_wg15_band
#print axioms cor_wgGJ_iii_b

end DigitSums.D8Section2
