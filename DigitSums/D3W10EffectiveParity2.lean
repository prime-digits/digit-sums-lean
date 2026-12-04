import Mathlib
import DigitSums.D8Sec8Row1b
import DigitSums.D8Sec8Row2
import DigitSums.D8Sec8Row3
import DigitSums.D8Sec8Row4
import DigitSums.D8Sec8Row5
import DigitSums.D8EffectiveExplicit
import DigitSums.D3Carries

/-!
# L047: D3 Theorem `thm:w10-p2-d3-effective` (W10; V2), wired to D8 Section 8 Rows 1–5

Formalizes **Theorem `thm:w10-p2-d3-effective`** of
`notes/round4-2026-11-25/papers-staging/D3-pascal/primes_in_pascals_triangle.tex` (line 820)
**in full**, wired directly to the explicit D8 Section 8 row theorems:
- Row 1: `DigitSums.D8Sec8Row1b.prop_f26v2_locked_pointwise`
- Row 2: `DigitSums.D8Sec8Row2.prop_f26v2_row2_explicit`
- Row 3: `DigitSums.D8Sec8Row3.prop_b3v2_row3_explicit`, `prop_f26v2_row3_explicit`
- Row 4: `DigitSums.D8Sec8Row4.prop_b3v2_row4_explicit`, `prop_f26v2_row4_explicit`
- Row 5: `DigitSums.D8Sec8Row5.prop_b3v2_row5_explicit`, `prop_f26v2_row5_explicit`
- 5-row coverage: `DigitSums.D8B3v2Variant.variant_coverage_b3v2` (variant, `ln L ≥ 7.70 × 10¹²`)
  and `DigitSums.D8EffectiveExplicit.explicit_coverage_f26v2` (standard, `ln L ≥ 4.00 × 10²⁴`).

Peak 0 is NOT invoked (since `α = 1/2` only), so neither Vinogradov (`P2C 10`) nor
`RosserSchoenfeldPsiLower` is required; the variant threshold is the sharpened
`L₀^{parity} = ⌈exp(7.70 × 10¹²)⌉`.

Also proves from scratch (zero hypotheses):
- the additive carry-contraction lemma at `α = 1/2` via 2×2 integer transfer matrices
  (`M_0 = [[1,0],[1,-2]]`, `M_1 = [[-2,1],[0,1]]`, whose 3-step transition blocks have `ℓ¹`-norm `4`),
- the exact exceptional-set bound `# { n ∈ [2^{L-1}, 2^L) : T(n) ≤ L^{1/20} } ≤ (L^{1/20} + 1) L^{L^{1/20}}`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace DigitSums.D3W10EffectiveParity2

open scoped BigOperators
open Finset Real Complex DigitSums
open DigitSums.D8Coverage (InRange Row1 Row2 Row3 Row4 Row5 Ttot Tj Tp)
open DigitSums.D8B3v2Variant (variant_coverage_b3v2)
open DigitSums.D8EffectiveExplicit (L0_explicit explicit_coverage_f26v2)
open DigitSums.D8Sec8Row1b (FourierApprox1e12 MertensExplicit14 prop_f26v2_locked_pointwise)
open DigitSums.D8Sec8Row2 (prop_f26v2_row2_explicit)
open DigitSums.D8Sec8Row3 (T2Row3 prop_b3v2_row3_explicit prop_f26v2_row3_explicit)
open DigitSums.D8Sec8Row4 (prop_b3v2_row4_explicit prop_f26v2_row4_explicit)
open DigitSums.D8Sec8Row5 (prop_b3v2_row5_explicit prop_f26v2_row5_explicit)

/-! ## Named Published Inputs (quoting sources verbatim) -/

/-- Rosser & Schoenfeld (1962), *Approximate formulas for some functions of prime numbers*,
Illinois J. Math. 6 (1962), Theorem 13:
`ψ(x) - θ(x) < 1.43 √x` for all `x ≥ 1` (stated here on integer arguments `m = n - 1`). -/
def RosserSchoenfeldThm13 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∑ u ∈ Ico 1 n, (if u.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt u) ≤
      (1.43 : ℝ) * Real.sqrt (n : ℝ)

/-- Rosser & Schoenfeld (1962), Theorem 10:
`θ(n - 1) ≥ 0.89 n` for all `n ≥ 2^499`. -/
def RosserSchoenfeldThetaLower : Prop :=
  ∀ n : ℕ, 2 ^ 499 ≤ n →
    (0.89 : ℝ) * (n : ℝ) ≤ ∑ p ∈ (Finset.range n).filter Nat.Prime, Real.log (p : ℝ)

/-- Published analytic number theory inputs for `thm:w10-p2-d3-effective`:
the 6 Row 1 inputs of `D8Sec8Row1.prop_f26v2_locked_pointwise` (Rows 2–5 and 5-row coverage
are 100% unconditional; Peak 0 is not used) plus Rosser–Schoenfeld Thm. 13 and Thm. 10. -/
structure PublishedInputsW10Parity : Prop where
  hF    : FourierApprox1e12
  hFL   : D8TheoremRpoly.FLK 1
  h5    : D1Main.P5
  hLP   : D8TheoremRpoly10.LandauPageComplex
  hNR   : D8TheoremRpoly3.NoRealZeroSmallConductor
  hMert : MertensExplicit14
  hRS13 : RosserSchoenfeldThm13
  hRS10 : RosserSchoenfeldThetaLower

/-! ## Definitions matching `thm:w10-p2-d3-effective` verbatim -/

/-- Explicit threshold under the standard partition (`E_* = ⌈(ln L)^6⌉`):
`L₀^{parity,std} = ⌈exp(4.00 × 10²⁴)⌉`. -/
noncomputable def L0_parity_std : ℕ := L0_explicit

/-- Sharpened explicit threshold under the variant partition (`E_*^{var} = ⌈(ln L)^8⌉`,
no Peak 0 invoked): `L₀^{parity} = ⌈exp(7.70 × 10¹²)⌉`. -/
noncomputable def L0_parity : ℕ := ⌈Real.exp (77 * 10 ^ 11)⌉₊

/-- `∑_{p < n prime} (log p) (-1)^{κ(n, p)}`. -/
noncomputable def primeParitySum (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range n).filter Nat.Prime, Real.log (p : ℝ) * (-1 : ℝ) ^ kappa n p

/-- `2 ∑_{1 ≤ u < n, u odd} (-1)^{κ(n, u)}`. -/
noncomputable def oddParityModel (n : ℕ) : ℝ :=
  2 * ∑ u ∈ (Finset.Ico 1 n).filter (fun u => u % 2 = 1), (-1 : ℝ) ^ kappa n u

/-- Chebyshev's `θ(n - 1) = ∑_{p < n prime} log p`. -/
noncomputable def thetaSum (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range n).filter Nat.Prime, Real.log (p : ℝ)

/-- `∑_{p < n prime, κ(n, p) even} log p`. -/
noncomputable def evenParityPrimeSum (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range n).filter (fun p => p.Prime ∧ Even (kappa n p)), Real.log (p : ℝ)

/-! ## Part 1: Exact `α = 1/2` Identities and Comparison Lemmas -/

lemma log_ge_of_L0_parity {L : ℕ} (hL : L0_parity ≤ L) : 77 * 10 ^ 11 ≤ Real.log L := by
  have h1 : Real.exp (77 * 10 ^ 11) ≤ (L : ℝ) :=
    le_trans (Nat.le_ceil _) (by unfold L0_parity at hL; exact_mod_cast hL)
  have h2 := Real.log_le_log (Real.exp_pos _) h1
  rwa [Real.log_exp] at h2

lemma log_ge_of_L0_parity_std {L : ℕ} (hL : L0_parity_std ≤ L) : 4 * 10 ^ 24 ≤ Real.log L := by
  have h1 : Real.exp (4 * 10 ^ 24) ≤ (L : ℝ) :=
    le_trans (Nat.le_ceil _) (by unfold L0_parity_std L0_explicit at hL; exact_mod_cast hL)
  have h2 := Real.log_le_log (Real.exp_pos _) h1
  rwa [Real.log_exp] at h2

lemma exp_ge_500_of_log_ge {L : ℕ} (hlog : (500 : ℝ) ≤ Real.log L) : ⌈Real.exp 500⌉₊ ≤ L := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by
    by_contra h
    push Not at h
    have hL0 : L = 0 := by
      have : (L : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg L)
      exact_mod_cast this
    subst hL0; simp at hlog; linarith
  have h1 : Real.exp 500 ≤ (L : ℝ) := by
    calc Real.exp 500 ≤ Real.exp (Real.log L) := Real.exp_le_exp.mpr hlog
      _ = (L : ℝ) := Real.exp_log hLpos
  exact Nat.ceil_le.mpr h1

lemma L_ge_500_of_log_ge {L : ℕ} (hlog : (500 : ℝ) ≤ Real.log L) : 500 ≤ L := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by
    by_contra h; push Not at h
    have hL0 : L = 0 := by exact_mod_cast le_antisymm h (Nat.cast_nonneg L)
    subst hL0; simp at hlog; linarith
  have h1 : (500 : ℝ) ≤ (L : ℝ) := by
    have := Real.add_one_le_exp (Real.log L)
    rw [Real.exp_log hLpos] at this; linarith
  exact_mod_cast h1

/-- `e((1/2) * (a - b)) = (-1)^{a + b}` in `ℂ` for `a, b : ℕ`. -/
lemma exp_half_sub_nat (a b : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) * ((a : ℝ) - (b : ℝ)))) =
      ((-1 : ℝ) ^ (a + b) : ℂ) := by
  have harg : (2 : ℂ) * Real.pi * Complex.I * ((1 / 2 : ℝ) * ((a : ℝ) - (b : ℝ))) =
      (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (Real.pi * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
  have hparity : ((-1 : ℂ) ^ ((a : ℤ) - (b : ℤ))) = (-1 : ℂ) ^ (a + b) := by
    have h1 : (-1 : ℂ) ^ ((a : ℤ) - (b : ℤ)) = (-1 : ℂ) ^ (a : ℤ) * ((-1 : ℂ) ^ (b : ℤ))⁻¹ := by
      rw [zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), div_eq_mul_inv]
    have hinv : ((-1 : ℂ) ^ (b : ℤ))⁻¹ = (-1 : ℂ) ^ (b : ℤ) := by
      rw [← zpow_neg]
      rcases Nat.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h2 : (k + k : ℕ) = 2 * k := by ring
        rw [h2]; push_cast
        have he : (-1 : ℂ) ^ (-(2 * (k : ℤ))) = 1 := by
          rw [zpow_neg, show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
          simp [pow_mul]
        have he2 : (-1 : ℂ) ^ (2 * (k : ℤ)) = 1 := by
          rw [show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
          simp [pow_mul]
        rw [he, he2]
      · push_cast
        have ho1 : (-1 : ℂ) ^ (-(2 * (k : ℤ) + 1)) = -1 := by
          rw [zpow_neg, show (2 * (k : ℤ) + 1) = ((2 * k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
          simp [pow_succ, pow_mul]
        have ho2 : (-1 : ℂ) ^ (2 * (k : ℤ) + 1) = -1 := by
          rw [show (2 * (k : ℤ) + 1) = ((2 * k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
          simp [pow_succ, pow_mul]
        rw [ho1, ho2]
    rw [h1, hinv, zpow_natCast, zpow_natCast, ← pow_add]
  rw [hparity]; push_cast; rfl

/-- Exact link between `(-1)^{κ(n, u)}` and `e((1/2) * (s(u) - s(n - u)))` for `u ≤ n`. -/
lemma neg_one_pow_kappa_eq_exp_half {n u : ℕ} (hu : u ≤ n) :
    (((-1 : ℝ) ^ kappa n u : ℝ) : ℂ) =
      (-1 : ℂ) ^ s n * Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) * ((s u : ℝ) - (s (n - u) : ℝ)))) := by
  rw [exp_half_sub_nat]
  have h1 : (-1 : ℝ) ^ kappa n u = (-1 : ℝ) ^ s n * (-1 : ℝ) ^ (s u + s (n - u)) := by
    have hsum : s n + kappa n u = s u + s (n - u) := by
      have hle : s n ≤ s u + s (n - u) := by
        have := s_add_le u (n - u)
        rwa [Nat.add_sub_cancel' hu] at this
      unfold kappa; omega
    rw [← hsum, ← pow_add, show s n + (s n + kappa n u) = 2 * s n + kappa n u by ring, pow_add, pow_mul]
    norm_num
  exact_mod_cast h1

/-- `oddParityModel n` as a complex scalar multiple of `D5EveryGRH.Sodd n (1/2)`. -/
lemma oddParityModel_eq_mul_Sodd (n : ℕ) :
    (oddParityModel n : ℂ) = (-1 : ℂ) ^ s n * D5EveryGRH.Sodd n (1 / 2) := by
  unfold oddParityModel D5EveryGRH.Sodd
  have hfilt : (Finset.Ico 1 n).filter (fun u => u % 2 = 1) =
      (Finset.range n).filter (fun u => u % 2 = 1) := by
    ext u; simp only [mem_filter, mem_Ico, mem_range]; omega
  rw [hfilt, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum]
  rw [show (-1 : ℂ) ^ s n * (2 * ∑ u ∈ (range n).filter (fun u => u % 2 = 1),
        ee ((1 / 2 : ℝ) * ((s u : ℝ) - (s (n - u) : ℝ)))) =
      2 * ∑ u ∈ (range n).filter (fun u => u % 2 = 1),
        (-1 : ℂ) ^ s n * ee ((1 / 2 : ℝ) * ((s u : ℝ) - (s (n - u) : ℝ))) by
    rw [← mul_assoc, mul_comm ((-1 : ℂ) ^ s n) 2, mul_assoc, Finset.mul_sum]]
  congr 1
  refine Finset.sum_congr rfl (fun u hu => ?_)
  simp only [mem_filter, mem_range] at hu
  have h := neg_one_pow_kappa_eq_exp_half (le_of_lt hu.1)
  unfold ee
  simpa using h

lemma abs_oddParityModel_eq (n : ℕ) :
    |oddParityModel n| = ‖D5EveryGRH.Sodd n (1 / 2)‖ := by
  have h := congrArg norm (oddParityModel_eq_mul_Sodd n)
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at h
  exact h

/-- `Sn` in `D8Coverage` equals `DigitSums.Sn`. -/
lemma D8Coverage_Sn_eq (n : ℕ) (α : ℝ) : D8Coverage.Sn n α = DigitSums.Sn n α := by
  unfold D8Coverage.Sn DigitSums.Sn ee
  cases n with
  | zero => simp
  | succ m =>
    have hsplit : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
      ext x; simp only [mem_range, mem_insert, mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), ArithmeticFunction.map_zero]
    simp only [Complex.ofReal_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl (fun x _ => by push_cast; rfl)

/-- Prime-power difference bound:
`‖((primeParitySum n : ℂ) - (-1)^s n * Sn n (1/2))‖ ≤ ∑_{u ∈ Ico 1 n, ¬u.Prime} Λ(u)`. -/
lemma norm_primeParitySum_sub_Sn_half_le (n : ℕ) :
    ‖(primeParitySum n : ℂ) - (-1 : ℂ) ^ s n * D8Coverage.Sn n (1 / 2)‖ ≤
      ∑ u ∈ Ico 1 n, (if u.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt u) := by
  unfold primeParitySum D8Coverage.Sn
  have hprime_sub : (range n).filter Nat.Prime = (Ico 1 n).filter Nat.Prime := by
    ext p; simp only [mem_filter, mem_range, mem_Ico]
    constructor
    · rintro ⟨hp, hpr⟩; exact ⟨⟨hpr.one_lt.le, hp⟩, hpr⟩
    · rintro ⟨⟨_, hp⟩, hpr⟩; exact ⟨hp, hpr⟩
  rw [hprime_sub]
  have hprime_rewrite :
      ((∑ p ∈ (Ico 1 n).filter Nat.Prime, Real.log (p : ℝ) * (-1 : ℝ) ^ kappa n p : ℝ) : ℂ) =
      ∑ u ∈ Ico 1 n,
        (if u.Prime then ((ArithmeticFunction.vonMangoldt u : ℂ) * (((-1 : ℝ) ^ kappa n u : ℝ) : ℂ)) else 0) := by
    rw [Complex.ofReal_sum, ← Finset.sum_filter]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    simp only [mem_filter] at hp
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp.2, Complex.ofReal_mul]
  have hSn_rewrite :
      (-1 : ℂ) ^ s n *
        ∑ x ∈ Ico 1 n, (ArithmeticFunction.vonMangoldt x : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) * ((s x : ℝ) - s (n - x)))) =
      ∑ u ∈ Ico 1 n, (ArithmeticFunction.vonMangoldt u : ℂ) * (((-1 : ℝ) ^ kappa n u : ℝ) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    simp only [mem_Ico] at hu
    have h := neg_one_pow_kappa_eq_exp_half (le_of_lt hu.2)
    have hcast : Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) * ((s u : ℝ) - s (n - u)))) =
        Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) * ((s u : ℝ) - (s (n - u) : ℝ)))) := by
      push_cast; rfl
    rw [hcast, h]; ring
  rw [hprime_rewrite, hSn_rewrite, ← Finset.sum_sub_distrib]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun u _ => ?_))
  by_cases hp : u.Prime
  · simp [hp]
  · simp only [hp, ↓reduceIte, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, le_rfl]

/-- For `L ≥ 500`, `n ∈ [2^{L-1}, 2^L)`, and `RosserSchoenfeldThm13`, the prime-power error is `≤ n / L`. -/
lemma prime_power_err_le_div_L (hRS13 : RosserSchoenfeldThm13) {L n : ℕ}
    (hL : 500 ≤ L) (hn : InRange n L) :
    ∑ u ∈ Ico 1 n, (if u.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt u) ≤ (n : ℝ) / (L : ℝ) := by
  have hn2 : 2 ≤ n := by
    have hL499 : 499 ≤ L - 1 := by omega
    have h1 : 2 ^ 499 ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by decide) hL499
    have h2 : 2 ≤ 2 ^ 499 := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ 499 := Nat.pow_le_pow_right (by decide) (by decide)
    exact le_trans h2 (le_trans h1 hn.1)
  refine le_trans (hRS13 n hn2) ?_
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h4L2 : 4 * L ^ 2 ≤ 2 ^ (L - 1) := by
    have haux : ∀ k : ℕ, 10 ≤ k → 4 * (k + 1) ^ 2 ≤ 2 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have hstep : (m + 2) ^ 2 ≤ 2 * (m + 1) ^ 2 := by nlinarith
        calc 4 * (m + 2) ^ 2 ≤ 4 * (2 * (m + 1) ^ 2) := Nat.mul_le_mul_left 4 hstep
          _ = 2 * (4 * (m + 1) ^ 2) := by ring
          _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (m + 1) := by ring
    have := haux (L - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ L)] at this
  have h4L2R : 4 * (L : ℝ) ^ 2 ≤ (n : ℝ) := by
    exact_mod_cast le_trans h4L2 hn.1
  have hsq : (1.43 : ℝ) * (L : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by positivity) hn_pos.le]
    nlinarith
  rw [le_div_iff₀ hLpos]
  calc (1.43 : ℝ) * Real.sqrt (n : ℝ) * (L : ℝ)
      = ((1.43 : ℝ) * (L : ℝ)) * Real.sqrt (n : ℝ) := by ring
    _ ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
    _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le

/-- Exact even-parity identity:
`(∑_{p < n, κ(n, p) even} log p) / θ(n-1) - 1/2 = primeParitySum n / (2 θ(n-1))`. -/
lemma evenParity_identity {n : ℕ} (hθ : thetaSum n ≠ 0) :
    evenParityPrimeSum n / thetaSum n - 1 / 2 = primeParitySum n / (2 * thetaSum n) := by
  have h2 : 2 * evenParityPrimeSum n - thetaSum n = primeParitySum n := by
    unfold evenParityPrimeSum thetaSum primeParitySum
    have hsplit : (range n).filter (fun p => p.Prime ∧ Even (kappa n p)) =
        ((range n).filter Nat.Prime).filter (fun p => Even (kappa n p)) := by
      ext p; simp only [mem_filter]; tauto
    rw [hsplit]
    set S := (range n).filter Nat.Prime
    have hpart := (Finset.sum_filter_add_sum_filter_not S (fun p => Even (kappa n p))
      (fun p => Real.log (p : ℝ))).symm
    have hpar : ∑ p ∈ S, Real.log (p : ℝ) * (-1 : ℝ) ^ kappa n p =
        (∑ p ∈ S.filter (fun p => Even (kappa n p)), Real.log (p : ℝ)) -
        (∑ p ∈ S.filter (fun p => ¬ Even (kappa n p)), Real.log (p : ℝ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun p => Even (kappa n p))
            (fun p => Real.log (p : ℝ) * (-1 : ℝ) ^ kappa n p)]
      have hE : ∑ p ∈ S.filter (fun p => Even (kappa n p)), Real.log (p : ℝ) * (-1 : ℝ) ^ kappa n p =
          ∑ p ∈ S.filter (fun p => Even (kappa n p)), Real.log (p : ℝ) := by
        refine Finset.sum_congr rfl (fun p hp => ?_)
        simp only [mem_filter] at hp
        rw [hp.2.neg_one_pow, mul_one]
      have hO : ∑ p ∈ S.filter (fun p => ¬ Even (kappa n p)), Real.log (p : ℝ) * (-1 : ℝ) ^ kappa n p =
          -(∑ p ∈ S.filter (fun p => ¬ Even (kappa n p)), Real.log (p : ℝ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun p hp => ?_)
        simp only [mem_filter] at hp
        have hodd : Odd (kappa n p) := Nat.not_even_iff_odd.mp hp.2
        rw [hodd.neg_one_pow]; ring
      rw [hE, hO]; ring
    linarith
  field_simp [hθ]
  linarith

/-! ## Part 2: Additive Carry-Contraction Lemma at `α = 1/2` (2×2 Transfer Matrix) -/

/-- Sum over odd `u < 2^k` with `u ≤ n % 2^k` (no borrow out of bit `k - 1`). -/
def G0 (n k : ℕ) : ℤ :=
  ∑ u ∈ (Finset.range (2 ^ k)).filter (fun u => u % 2 = 1 ∧ u ≤ n % 2 ^ k),
    (-1 : ℤ) ^ (s u + s (n % 2 ^ k - u))

/-- Sum over odd `u < 2^k` with `n % 2^k < u` (borrow `1` out of bit `k - 1`). -/
def G1 (n k : ℕ) : ℤ :=
  ∑ u ∈ (Finset.range (2 ^ k)).filter (fun u => u % 2 = 1 ∧ n % 2 ^ k < u),
    (-1 : ℤ) ^ (s u + s (n % 2 ^ k + 2 ^ k - u))

lemma s_add_two_pow {x k : ℕ} (hx : x < 2 ^ k) : s (x + 2 ^ k) = s x + 1 := by
  have h2 : ∀ m : ℕ, (Nat.digits 2 (2 ^ m)).sum = 1 := by
    intro m
    induction m with
    | zero => norm_num
    | succ r ih =>
      rw [pow_succ', D3Carries.digits_sum_mul_base (B := 2) (by norm_num), ih]
  have hand : x &&& (2 ^ k) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hi : k = i
    · subst hi
      have hfalse : x.testBit k = false := Nat.testBit_eq_false_of_lt hx
      simp [hfalse]
    · simp [hi]
  have h1 := D3Carries.digits_sum_add_of_and_eq_zero 1 le_rfl (x + 2 ^ k) x (2 ^ k) le_rfl hand
  rw [pow_one, h2 k] at h1
  exact h1

/-- Exact 2×2 transfer recurrence for `(G0, G1)` from `k` to `k + 1` (`k ≥ 1`). -/
lemma G_step (n k : ℕ) (hk : 1 ≤ k) :
    (bit n k = 0 → G0 n (k + 1) = G0 n k ∧ G1 n (k + 1) = G0 n k - 2 * G1 n k) ∧
    (bit n k = 1 → G0 n (k + 1) = -2 * G0 n k + G1 n k ∧ G1 n (k + 1) = G1 n k) := by
  set P := 2 ^ k
  have hPpos : 0 < P := Nat.two_pow_pos k
  have hP2 : 2 ^ (k + 1) = 2 * P := by rw [pow_succ, mul_comm]
  have hPeven : P % 2 = 0 := by
    have : 2 ∣ P := dvd_pow_self 2 (by omega)
    exact Nat.mod_eq_zero_of_dvd this
  set r := n % P
  have hr_lt : r < P := Nat.mod_lt n hPpos
  have hmod_succ : n % 2 ^ (k + 1) = r + P * bit n k := by
    simpa [P, r, bit] using (Nat.mod_pow_succ (b := 2) (k := k) (x := n))
  have hsplit_odd : ∀ (f : ℕ → ℤ),
      ∑ u' ∈ (Finset.range (2 ^ (k + 1))).filter (fun u => u % 2 = 1), f u' =
        (∑ u ∈ (Finset.range P).filter (fun u => u % 2 = 1), f u) +
        (∑ u ∈ (Finset.range P).filter (fun u => u % 2 = 1), f (u + P)) := by
    intro f
    set A := (Finset.range (2 ^ (k + 1))).filter (fun u => u % 2 = 1)
    rw [← Finset.sum_filter_add_sum_filter_not A (fun u => u < P) f]
    congr 1
    · congr 1; ext u; simp only [A, mem_filter, mem_range]; omega
    · refine Finset.sum_bij (fun u' _ => u' - P) ?_ ?_ ?_ ?_
      · intro u' hu'; simp only [A, mem_filter, mem_range] at hu' ⊢; omega
      · intro u1 hu1 u2 hu2 heq; simp only [A, mem_filter] at hu1 hu2; omega
      · intro u hu; simp only [mem_filter, mem_range] at hu
        refine ⟨u + P, ?_, by omega⟩
        simp only [A, mem_filter, mem_range]; omega
      · intro u' hu'; simp only [A, mem_filter] at hu'; congr 1; omega
  constructor
  · intro hb0
    have hnr : n % 2 ^ (k + 1) = r := by rw [hmod_succ, hb0, mul_zero, add_zero]
    constructor
    · unfold G0
      rw [hnr]
      have hfilt : (Finset.range (2 ^ (k + 1))).filter (fun u => u % 2 = 1 ∧ u ≤ r) =
          (Finset.range P).filter (fun u => u % 2 = 1 ∧ u ≤ r) := by
        ext u; simp only [mem_filter, mem_range]; omega
      rw [hfilt]
    · unfold G1 G0
      rw [hnr]
      have h1 : ∑ u' ∈ (Finset.range (2 ^ (k + 1))).filter (fun u => u % 2 = 1 ∧ r < u),
            (-1 : ℤ) ^ (s u' + s (r + 2 ^ (k + 1) - u')) =
          ∑ u' ∈ (Finset.range (2 ^ (k + 1))).filter (fun u => u % 2 = 1),
            (if r < u' then (-1 : ℤ) ^ (s u' + s (r + 2 ^ (k + 1) - u')) else 0) := by
        rw [← Finset.sum_filter]
        congr 1; ext u; simp only [mem_filter]; tauto
      rw [h1, hsplit_odd]
      have hfirst : ∑ u ∈ (Finset.range P).filter (fun u => u % 2 = 1),
            (if r < u then (-1 : ℤ) ^ (s u + s (r + 2 ^ (k + 1) - u)) else 0) =
          -(∑ u ∈ (Finset.range P).filter (fun u => u % 2 = 1 ∧ r < u),
            (-1 : ℤ) ^ (s u + s (r + P - u))) := by
        rw [← Finset.sum_filter, ← Finset.sum_neg_distrib]
        have hfeq : ((Finset.range P).filter (fun u => u % 2 = 1)).filter (fun u => r < u) =
            (Finset.range P).filter (fun u => u % 2 = 1 ∧ r < u) := by
          ext u; simp only [mem_filter]; tauto
        rw [hfeq]
        refine Finset.sum_congr rfl (fun u hu => ?_)
        simp only [mem_filter, mem_range] at hu
        have hsub : r + 2 ^ (k + 1) - u = (r + P - u) + P := by omega
        rw [hsub, s_add_two_pow (by show r + P - u < P; omega)]
        rw [show s u + (s (r + P - u) + 1) = (s u + s (r + P - u)) + 1 by ring, pow_succ]
        ring
      have hsecond : ∑ u ∈ (Finset.range P).filter (fun u => u % 2 = 1),
            (if r < u + P then (-1 : ℤ) ^ (s (u + P) + s (r + 2 ^ (k + 1) - (u + P))) else 0) =
          (∑ u ∈ (Finset.range P).filter (fun u => u % 2 = 1 ∧ u ≤ r), (-1 : ℤ) ^ (s u + s (r - u))) -
          (∑ u ∈ (Finset.range P).filter (fun u => u % 2 = 1 ∧ r < u), (-1 : ℤ) ^ (s u + s (r + P - u))) := by
        have hdrop : ∑ u ∈ (Finset.range P).filter (fun u => u % 2 = 1),
              (if r < u + P then (-1 : ℤ) ^ (s (u + P) + s (r + 2 ^ (k + 1) - (u + P))) else 0) =
            ∑ u ∈ (Finset.range P).filter (fun u => u % 2 = 1),
              (-1 : ℤ) ^ (s (u + P) + s (r + 2 ^ (k + 1) - (u + P))) := by
          refine Finset.sum_congr rfl (fun u _ => by simp [show r < u + P by omega])
        rw [hdrop, ← Finset.sum_filter_add_sum_filter_not _ (fun u => u ≤ r)]
        have hA : ((Finset.range P).filter (fun u => u % 2 = 1)).filter (fun u => u ≤ r) =
            (Finset.range P).filter (fun u => u % 2 = 1 ∧ u ≤ r) := by
          ext u; simp only [mem_filter]; tauto
        have hB : ((Finset.range P).filter (fun u => u % 2 = 1)).filter (fun u => ¬ u ≤ r) =
            (Finset.range P).filter (fun u => u % 2 = 1 ∧ r < u) := by
          ext u; simp only [mem_filter, not_le, and_assoc]
        rw [hA, hB, sub_eq_add_neg]
        congr 1
        · refine Finset.sum_congr rfl (fun u hu => ?_)
          simp only [mem_filter, mem_range] at hu
          have hsub : r + 2 ^ (k + 1) - (u + P) = (r - u) + P := by omega
          rw [hsub, s_add_two_pow hu.1, s_add_two_pow (by show r - u < P; omega)]
          rw [show (s u + 1) + (s (r - u) + 1) = (s u + s (r - u)) + 2 by ring, pow_add]; ring
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun u hu => ?_)
          simp only [mem_filter, mem_range] at hu
          have hsub : r + 2 ^ (k + 1) - (u + P) = r + P - u := by omega
          rw [hsub, s_add_two_pow hu.1]
          rw [show (s u + 1) + s (r + P - u) = (s u + s (r + P - u)) + 1 by ring, pow_succ]; ring
      rw [hfirst, hsecond]; ring
  · intro hb1
    have hnr : n % 2 ^ (k + 1) = r + P := by rw [hmod_succ, hb1, mul_one]
    constructor
    · unfold G0 G1
      rw [hnr]
      have h1 : ∑ u' ∈ (Finset.range (2 ^ (k + 1))).filter (fun u => u % 2 = 1 ∧ u ≤ r + P),
            (-1 : ℤ) ^ (s u' + s (r + P - u')) =
          ∑ u' ∈ (Finset.range (2 ^ (k + 1))).filter (fun u => u % 2 = 1),
            (if u' ≤ r + P then (-1 : ℤ) ^ (s u' + s (r + P - u')) else 0) := by
        rw [← Finset.sum_filter]
        congr 1; ext u; simp only [mem_filter]; tauto
      rw [h1, hsplit_odd]
      have hfirst : ∑ u ∈ (Finset.range P).filter (fun u => u % 2 = 1),
            (if u ≤ r + P then (-1 : ℤ) ^ (s u + s (r + P - u)) else 0) =
          -(∑ u ∈ (Finset.range P).filter (fun u => u % 2 = 1 ∧ u ≤ r), (-1 : ℤ) ^ (s u + s (r - u))) +
          (∑ u ∈ (Finset.range P).filter (fun u => u % 2 = 1 ∧ r < u), (-1 : ℤ) ^ (s u + s (r + P - u))) := by
        have hdrop : ∑ u ∈ (Finset.range P).filter (fun u => u % 2 = 1),
              (if u ≤ r + P then (-1 : ℤ) ^ (s u + s (r + P - u)) else 0) =
            ∑ u ∈ (Finset.range P).filter (fun u => u % 2 = 1), (-1 : ℤ) ^ (s u + s (r + P - u)) := by
          refine Finset.sum_congr rfl (fun u hu => by simp only [mem_filter, mem_range] at hu; simp [show u ≤ r + P by omega])
        rw [hdrop, ← Finset.sum_filter_add_sum_filter_not _ (fun u => u ≤ r)]
        have hA : ((Finset.range P).filter (fun u => u % 2 = 1)).filter (fun u => u ≤ r) =
            (Finset.range P).filter (fun u => u % 2 = 1 ∧ u ≤ r) := by
          ext u; simp only [mem_filter]; tauto
        have hB : ((Finset.range P).filter (fun u => u % 2 = 1)).filter (fun u => ¬ u ≤ r) =
            (Finset.range P).filter (fun u => u % 2 = 1 ∧ r < u) := by
          ext u; simp only [mem_filter, not_le, and_assoc]
        rw [hA, hB]
        congr 1
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun u hu => ?_)
        simp only [mem_filter, mem_range] at hu
        have hsub : r + P - u = (r - u) + P := by omega
        rw [hsub, s_add_two_pow (by show r - u < P; omega)]
        rw [show s u + (s (r - u) + 1) = (s u + s (r - u)) + 1 by ring, pow_succ]; ring
      have hsecond : ∑ u ∈ (Finset.range P).filter (fun u => u % 2 = 1),
            (if u + P ≤ r + P then (-1 : ℤ) ^ (s (u + P) + s (r + P - (u + P))) else 0) =
          -(∑ u ∈ (Finset.range P).filter (fun u => u % 2 = 1 ∧ u ≤ r), (-1 : ℤ) ^ (s u + s (r - u))) := by
        rw [← Finset.sum_filter, ← Finset.sum_neg_distrib]
        have hfeq : ((Finset.range P).filter (fun u => u % 2 = 1)).filter (fun u => u + P ≤ r + P) =
            (Finset.range P).filter (fun u => u % 2 = 1 ∧ u ≤ r) := by
          ext u; simp only [mem_filter, add_le_add_iff_right, and_assoc]
        rw [hfeq]
        refine Finset.sum_congr rfl (fun u hu => ?_)
        simp only [mem_filter, mem_range] at hu
        have hsub : r + P - (u + P) = r - u := by omega
        rw [hsub, s_add_two_pow hu.1]
        rw [show (s u + 1) + s (r - u) = (s u + s (r - u)) + 1 by ring, pow_succ]; ring
      rw [hfirst, hsecond]; ring
    · unfold G1
      rw [hnr]
      refine Finset.sum_bij (fun u' _ => u' - P) ?_ ?_ ?_ ?_
      · intro u' hu'; simp only [mem_filter, mem_range] at hu' ⊢
        refine ⟨by omega, by omega, by show r < u' - P; omega⟩
      · intro u1 hu1 u2 hu2 heq; simp only [mem_filter] at hu1 hu2; omega
      · intro u hu; simp only [mem_filter, mem_range] at hu
        refine ⟨u + P, ?_, by omega⟩
        simp only [mem_filter, mem_range]
        exact ⟨by omega, by omega, Nat.add_lt_add_right hu.2.2 P⟩
      · intro u' hu'; simp only [mem_filter, mem_range] at hu'
        have huP : u' - P < 2 ^ k := by show u' - P < P; omega
        have hsu' : s u' = s (u' - P) + 1 := by
          have h := s_add_two_pow huP
          rwa [show u' - P + 2 ^ k = u' by show u' - P + P = u'; omega] at h
        have hsub : r + P + 2 ^ (k + 1) - u' = (r + P - (u' - P)) + P := by omega
        have hlt2 : r + P - (u' - P) < 2 ^ k := by show r + P - (u' - P) < P; omega
        rw [hsu', hsub, s_add_two_pow hlt2]
        rw [show (s (u' - P) + 1) + (s (r + P - (u' - P)) + 1) =
            (s (u' - P) + s (r + P - (u' - P))) + 2 by ring, pow_add]; ring

/-- Single-step `ℓ¹`-norm bound: `|G0(k+1)| + |G1(k+1)| ≤ 2 (|G0(k)| + |G1(k)|)`. -/
lemma G_l1_step (n k : ℕ) (hk : 1 ≤ k) :
    |G0 n (k + 1)| + |G1 n (k + 1)| ≤ 2 * (|G0 n k| + |G1 n k|) := by
  have hb : bit n k = 0 ∨ bit n k = 1 := by
    unfold bit; have := Nat.mod_lt (n / 2 ^ k) (by norm_num : 0 < 2); omega
  rcases hb with h0 | h1
  · obtain ⟨e0, e1⟩ := (G_step n k hk).1 h0
    rw [e0, e1]
    have := abs_sub (G0 n k) (2 * G1 n k)
    have h2 : |2 * G1 n k| = 2 * |G1 n k| := by rw [abs_mul]; norm_num
    linarith
  · obtain ⟨e0, e1⟩ := (G_step n k hk).2 h1
    rw [e0, e1]
    have := abs_add_le (-2 * G0 n k) (G1 n k)
    have h2 : |-2 * G0 n k| = 2 * |G0 n k| := by rw [abs_mul]; norm_num
    linarith

/-- Three-step transition contraction: whenever `bit n k ≠ bit n (k + 1)` (`k ≥ 1`),
`|G0(k+3)| + |G1(k+3)| ≤ 4 (|G0(k)| + |G1(k)|)`. -/
lemma G_l1_transition_block (n k : ℕ) (hk : 1 ≤ k) (htr : bit n k ≠ bit n (k + 1)) :
    |G0 n (k + 3)| + |G1 n (k + 3)| ≤ 4 * (|G0 n k| + |G1 n k|) := by
  have hbit : ∀ j, bit n j = 0 ∨ bit n j = 1 := fun j => by
    unfold bit; have := Nat.mod_lt (n / 2 ^ j) (by norm_num : 0 < 2); omega
  rcases hbit k with hk0 | hk1 <;> rcases hbit (k + 1) with hk10 | hk11 <;>
    rcases hbit (k + 2) with hk20 | hk21
  · exact absurd (hk0.trans hk10.symm) htr
  · exact absurd (hk0.trans hk10.symm) htr
  · obtain ⟨a0, a1⟩ := (G_step n k hk).1 hk0
    obtain ⟨b0, b1⟩ := (G_step n (k + 1) (by omega)).2 hk11
    obtain ⟨c0, c1⟩ := (G_step n (k + 2) (by omega)).1 hk20
    have h0 : G0 n (k + 3) = -G0 n k - 2 * G1 n k := by linarith
    have h1 : G1 n (k + 3) = -3 * G0 n k + 2 * G1 n k := by linarith
    rw [h0, h1]
    have t1 : |-G0 n k - 2 * G1 n k| ≤ |G0 n k| + 2 * |G1 n k| := by
      calc |-G0 n k - 2 * G1 n k| = |(-G0 n k) + (-2 * G1 n k)| := by ring_nf
        _ ≤ |-G0 n k| + |-2 * G1 n k| := abs_add_le _ _
        _ = |G0 n k| + 2 * |G1 n k| := by rw [abs_neg, abs_mul]; norm_num
    have t2 : |-3 * G0 n k + 2 * G1 n k| ≤ 3 * |G0 n k| + 2 * |G1 n k| := by
      calc |-3 * G0 n k + 2 * G1 n k| ≤ |-3 * G0 n k| + |2 * G1 n k| := abs_add_le _ _
        _ = 3 * |G0 n k| + 2 * |G1 n k| := by rw [abs_mul, abs_mul]; norm_num
    linarith
  · obtain ⟨a0, a1⟩ := (G_step n k hk).1 hk0
    obtain ⟨b0, b1⟩ := (G_step n (k + 1) (by omega)).2 hk11
    obtain ⟨c0, c1⟩ := (G_step n (k + 2) (by omega)).2 hk21
    have h0 : G0 n (k + 3) = 3 * G0 n k + 2 * G1 n k := by linarith
    have h1 : G1 n (k + 3) = G0 n k - 2 * G1 n k := by linarith
    rw [h0, h1]
    have t1 : |3 * G0 n k + 2 * G1 n k| ≤ 3 * |G0 n k| + 2 * |G1 n k| := by
      calc |3 * G0 n k + 2 * G1 n k| ≤ |3 * G0 n k| + |2 * G1 n k| := abs_add_le _ _
        _ = 3 * |G0 n k| + 2 * |G1 n k| := by rw [abs_mul, abs_mul]; norm_num
    have t2 : |G0 n k - 2 * G1 n k| ≤ |G0 n k| + 2 * |G1 n k| := by
      calc |G0 n k - 2 * G1 n k| ≤ |G0 n k| + |2 * G1 n k| := abs_sub _ _
        _ = |G0 n k| + 2 * |G1 n k| := by rw [abs_mul]; norm_num
    linarith
  · obtain ⟨a0, a1⟩ := (G_step n k hk).2 hk1
    obtain ⟨b0, b1⟩ := (G_step n (k + 1) (by omega)).1 hk10
    obtain ⟨c0, c1⟩ := (G_step n (k + 2) (by omega)).1 hk20
    have h0 : G0 n (k + 3) = -2 * G0 n k + G1 n k := by linarith
    have h1 : G1 n (k + 3) = 2 * G0 n k + 3 * G1 n k := by linarith
    rw [h0, h1]
    have t1 : |-2 * G0 n k + G1 n k| ≤ 2 * |G0 n k| + |G1 n k| := by
      calc |-2 * G0 n k + G1 n k| ≤ |-2 * G0 n k| + |G1 n k| := abs_add_le _ _
        _ = 2 * |G0 n k| + |G1 n k| := by rw [abs_mul]; norm_num
    have t2 : |2 * G0 n k + 3 * G1 n k| ≤ 2 * |G0 n k| + 3 * |G1 n k| := by
      calc |2 * G0 n k + 3 * G1 n k| ≤ |2 * G0 n k| + |3 * G1 n k| := abs_add_le _ _
        _ = 2 * |G0 n k| + 3 * |G1 n k| := by rw [abs_mul, abs_mul]; norm_num
    linarith
  · obtain ⟨a0, a1⟩ := (G_step n k hk).2 hk1
    obtain ⟨b0, b1⟩ := (G_step n (k + 1) (by omega)).1 hk10
    obtain ⟨c0, c1⟩ := (G_step n (k + 2) (by omega)).2 hk21
    have h0 : G0 n (k + 3) = 2 * G0 n k - 3 * G1 n k := by linarith
    have h1 : G1 n (k + 3) = -2 * G0 n k - G1 n k := by linarith
    rw [h0, h1]
    have t1 : |2 * G0 n k - 3 * G1 n k| ≤ 2 * |G0 n k| + 3 * |G1 n k| := by
      calc |2 * G0 n k - 3 * G1 n k| ≤ |2 * G0 n k| + |3 * G1 n k| := abs_sub _ _
        _ = 2 * |G0 n k| + 3 * |G1 n k| := by rw [abs_mul, abs_mul]; norm_num
    have t2 : |-2 * G0 n k - G1 n k| ≤ 2 * |G0 n k| + |G1 n k| := by
      calc |-2 * G0 n k - G1 n k| = |(-2 * G0 n k) + (-G1 n k)| := by ring_nf
        _ ≤ |-2 * G0 n k| + |-G1 n k| := abs_add_le _ _
        _ = 2 * |G0 n k| + |G1 n k| := by rw [abs_neg, abs_mul]; norm_num
    linarith
  · exact absurd (hk1.trans hk11.symm) htr
  · exact absurd (hk1.trans hk11.symm) htr

/-- Greedy multi-step contraction from `a` to `a + d` (`1 ≤ a`). -/
lemma G_l1_contraction_interval (n : ℕ) :
    ∀ d a : ℕ, 1 ≤ a →
      ((|G0 n (a + d)| + |G1 n (a + d)| : ℤ) : ℝ) ≤
        (2 : ℝ) ^ d * (1 / 2 : ℝ) ^
          ((((Finset.Ico a (a + d - 2)).filter (fun j => bit n j ≠ bit n (j + 1))).card) / 3) *
          ((|G0 n a| + |G1 n a| : ℤ) : ℝ) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro a ha
    by_cases hd3 : d < 3
    · have hempty : Finset.Ico a (a + d - 2) = ∅ := Finset.Ico_eq_empty (by omega)
      rw [hempty, Finset.filter_empty, Finset.card_empty, Nat.zero_div, pow_zero, mul_one]
      have htriv : ∀ m : ℕ, ((|G0 n (a + m)| + |G1 n (a + m)| : ℤ) : ℝ) ≤
          (2 : ℝ) ^ m * ((|G0 n a| + |G1 n a| : ℤ) : ℝ) := by
        intro m
        induction m with
        | zero => simp
        | succ r ihr =>
          have hstepR : ((|G0 n (a + r + 1)| + |G1 n (a + r + 1)| : ℤ) : ℝ) ≤
              2 * ((|G0 n (a + r)| + |G1 n (a + r)| : ℤ) : ℝ) := by
            exact_mod_cast G_l1_step n (a + r) (by omega)
          rw [show a + (r + 1) = a + r + 1 by omega, pow_succ']
          linarith
      exact htriv d
    · push Not at hd3
      set S := (Finset.Ico a (a + d - 2)).filter (fun j => bit n j ≠ bit n (j + 1))
      by_cases htr : bit n a ≠ bit n (a + 1)
      · have hblk : ((|G0 n (a + 3)| + |G1 n (a + 3)| : ℤ) : ℝ) ≤
            4 * ((|G0 n a| + |G1 n a| : ℤ) : ℝ) := by
          exact_mod_cast G_l1_transition_block n a ha htr
        have ih' := ih (d - 3) (by omega) (a + 3) (by omega)
        rw [show a + 3 + (d - 3) = a + d by omega] at ih'
        set S' := (Finset.Ico (a + 3) (a + d - 2)).filter (fun j => bit n j ≠ bit n (j + 1))
        have hcard : S.card ≤ S'.card + 3 := by
          have hsub : S ⊆ S' ∪ {a, a + 1, a + 2} := by
            intro j hj
            simp only [S, S', mem_union, mem_filter, mem_Ico, mem_insert, mem_singleton] at hj ⊢
            omega
          have h1 := Finset.card_le_card hsub
          have h2 := Finset.card_union_le S' {a, a + 1, a + 2}
          have h3 : ({a, a + 1, a + 2} : Finset ℕ).card ≤ 3 := by
            have h3a := Finset.card_insert_le a ({a + 1, a + 2} : Finset ℕ)
            have h3b := Finset.card_insert_le (a + 1) ({a + 2} : Finset ℕ)
            have h3c : ({a + 2} : Finset ℕ).card = 1 := Finset.card_singleton _
            omega
          omega
        have hdiv_le : S.card / 3 ≤ S'.card / 3 + 1 := by omega
        have hpow_le : (1 / 2 : ℝ) ^ (S'.card / 3 + 1) ≤ (1 / 2 : ℝ) ^ (S.card / 3) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) hdiv_le
        have hnn : 0 ≤ ((|G0 n a| + |G1 n a| : ℤ) : ℝ) := by
          have : (0 : ℤ) ≤ |G0 n a| + |G1 n a| := by positivity
          exact_mod_cast this
        calc ((|G0 n (a + d)| + |G1 n (a + d)| : ℤ) : ℝ)
            ≤ (2 : ℝ) ^ (d - 3) * (1 / 2 : ℝ) ^ (S'.card / 3) * ((|G0 n (a + 3)| + |G1 n (a + 3)| : ℤ) : ℝ) := ih'
          _ ≤ (2 : ℝ) ^ (d - 3) * (1 / 2 : ℝ) ^ (S'.card / 3) * (4 * ((|G0 n a| + |G1 n a| : ℤ) : ℝ)) := by
              exact mul_le_mul_of_nonneg_left hblk (by positivity)
          _ = (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ (S'.card / 3 + 1) * ((|G0 n a| + |G1 n a| : ℤ) : ℝ) := by
              conv_rhs => rw [show d = (d - 3) + 3 by omega, pow_add]
              rw [pow_succ]; ring
          _ ≤ (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ (S.card / 3) * ((|G0 n a| + |G1 n a| : ℤ) : ℝ) := by
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hnn
      · have hstep : ((|G0 n (a + 1)| + |G1 n (a + 1)| : ℤ) : ℝ) ≤
            2 * ((|G0 n a| + |G1 n a| : ℤ) : ℝ) := by exact_mod_cast G_l1_step n a ha
        have ih' := ih (d - 1) (by omega) (a + 1) (by omega)
        rw [show a + 1 + (d - 1) = a + d by omega] at ih'
        set S' := (Finset.Ico (a + 1) (a + d - 2)).filter (fun j => bit n j ≠ bit n (j + 1))
        have hSeq : S = S' := by
          ext j; simp only [S, S', mem_filter, mem_Ico]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            have hne : j ≠ a := by rintro rfl; exact htr h3
            exact ⟨⟨by omega, h2⟩, h3⟩
          · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, h2⟩, h3⟩
        rw [← hSeq] at ih'
        calc ((|G0 n (a + d)| + |G1 n (a + d)| : ℤ) : ℝ)
            ≤ (2 : ℝ) ^ (d - 1) * (1 / 2 : ℝ) ^ (S.card / 3) * ((|G0 n (a + 1)| + |G1 n (a + 1)| : ℤ) : ℝ) := ih'
          _ ≤ (2 : ℝ) ^ (d - 1) * (1 / 2 : ℝ) ^ (S.card / 3) * (2 * ((|G0 n a| + |G1 n a| : ℤ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ (S.card / 3) * ((|G0 n a| + |G1 n a| : ℤ) : ℝ) := by
              conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
              ring

/-- **Additive carry-contraction lemma at `α = 1/2`** (proved completely from scratch):
for every `L ≥ 2` and `n ∈ [2^{L-1}, 2^L)`,
`‖D5EveryGRH.Sodd n (1 / 2)‖ ≤ 4 + 8 * n * (3 / 4)^{⌊T(n)/3⌋}`. -/
theorem additive_carry_contraction_half {L n : ℕ} (hL : 2 ≤ L) (hn : InRange n L) :
    ‖D5EveryGRH.Sodd n (1 / 2)‖ ≤ 4 + 8 * (n : ℝ) * (3 / 4 : ℝ) ^ (Ttot n L / 3) := by
  have hSodd_G0 : ‖D5EveryGRH.Sodd n (1 / 2)‖ ≤ 2 + 2 * (|G0 n L| : ℝ) := by
    rw [← abs_oddParityModel_eq]
    have hdiff : |(oddParityModel n : ℝ) - 2 * ((-1 : ℝ) ^ s n * (G0 n L : ℝ))| ≤ 2 := by
      unfold oddParityModel G0
      rw [Nat.mod_eq_of_lt hn.2]
      have hG0R : ((-1 : ℝ) ^ s n) * ((∑ u ∈ (range (2 ^ L)).filter (fun u => u % 2 = 1 ∧ u ≤ n),
            (-1 : ℤ) ^ (s u + s (n - u)) : ℤ) : ℝ) =
          ∑ u ∈ (range (2 ^ L)).filter (fun u => u % 2 = 1 ∧ u ≤ n), (-1 : ℝ) ^ kappa n u := by
        push_cast; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun u hu => ?_)
        simp only [mem_filter] at hu
        have hle : s n ≤ s u + s (n - u) := by
          have := s_add_le u (n - u); rwa [Nat.add_sub_cancel' hu.2.2] at this
        have hsum : s n + kappa n u = s u + s (n - u) := by unfold kappa; omega
        rw [← hsum, ← pow_add, show s n + (s n + kappa n u) = 2 * s n + kappa n u by ring, pow_add, pow_mul]
        norm_num
      rw [hG0R]
      set A := (Ico 1 n).filter (fun u => u % 2 = 1)
      set B := (range (2 ^ L)).filter (fun u => u % 2 = 1 ∧ u ≤ n)
      by_cases hnodd : n % 2 = 1
      · have hBA : B = insert n A := by
          ext u; simp only [A, B, mem_insert, mem_filter, mem_Ico, mem_range]
          have hlt := hn.2; omega
        have hnA : n ∉ A := by simp [A]
        rw [hBA, Finset.sum_insert hnA]
        have hsub : 2 * ∑ u ∈ A, (-1 : ℝ) ^ kappa n u -
            2 * ((-1 : ℝ) ^ kappa n n + ∑ u ∈ A, (-1 : ℝ) ^ kappa n u) =
            -(2 * (-1 : ℝ) ^ kappa n n) := by ring
        rw [hsub, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]; norm_num
      · have hBA : B = A := by
          ext u; simp only [A, B, mem_filter, mem_Ico, mem_range]
          have hlt := hn.2; omega
        rw [hBA, sub_self, abs_zero]; norm_num
    have htri := abs_sub_abs_le_abs_sub (oddParityModel n) (2 * ((-1 : ℝ) ^ s n * (G0 n L : ℝ)))
    have habs2 : |2 * ((-1 : ℝ) ^ s n * (G0 n L : ℝ))| = 2 * (|G0 n L| : ℝ) := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hbitL : bit n L = 0 := by
    unfold bit; rw [Nat.div_eq_of_lt hn.2]
  have hbitL1 : bit n (L + 1) = 0 := by
    unfold bit
    have : n < 2 ^ (L + 1) := lt_trans hn.2 (Nat.pow_lt_pow_right (by norm_num) (by omega))
    rw [Nat.div_eq_of_lt this]
  have hG0_L2 : G0 n (L + 2) = G0 n L := by
    have e1 := ((G_step n L (by omega)).1 hbitL).1
    have e2 := ((G_step n (L + 1) (by omega)).1 hbitL1).1
    rw [show L + 2 = L + 1 + 1 from rfl, e2, e1]
  have hbase : (|G0 n 1| + |G1 n 1| : ℤ) ≤ 1 := by
    unfold G0 G1
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
    rcases hmod with h0 | h1
    · have hA : (range (2 ^ 1)).filter (fun u => u % 2 = 1 ∧ u ≤ n % 2 ^ 1) = ∅ := by
        ext u; simp only [mem_filter, mem_range, pow_one, h0, Finset.notMem_empty, iff_false]; omega
      have hB : (range (2 ^ 1)).filter (fun u => u % 2 = 1 ∧ n % 2 ^ 1 < u) = {1} := by
        ext u; simp only [mem_filter, mem_range, pow_one, h0, mem_singleton]; omega
      rw [hA, hB, Finset.sum_empty, Finset.sum_singleton]; simp
    · have hA : (range (2 ^ 1)).filter (fun u => u % 2 = 1 ∧ u ≤ n % 2 ^ 1) = {1} := by
        ext u; simp only [mem_filter, mem_range, pow_one, h1, mem_singleton]; omega
      have hB : (range (2 ^ 1)).filter (fun u => u % 2 = 1 ∧ n % 2 ^ 1 < u) = ∅ := by
        ext u; simp only [mem_filter, mem_range, pow_one, h1, Finset.notMem_empty, iff_false]; omega
      rw [hA, hB, Finset.sum_empty, Finset.sum_singleton]; simp
  have hcontr := G_l1_contraction_interval n (L + 1) 1 le_rfl
  rw [show 1 + (L + 1) = L + 2 by omega, show L + 2 - 2 = L by omega] at hcontr
  set S := (Finset.Ico 1 L).filter (fun j => bit n j ≠ bit n (j + 1))
  have hT_le : Ttot n L ≤ S.card + 1 := by
    unfold Ttot Tj
    have hsub : (range L).filter (fun j : ℕ => (0 : ℝ) ≤ (j : ℝ) ∧ (j : ℝ) + 1 < (L : ℝ) ∧ bit n j ≠ bit n (j + 1)) ⊆
        insert 0 S := by
      intro j hj
      simp only [S, mem_insert, mem_filter, mem_range, mem_Ico] at hj ⊢
      have hjL : j + 1 < L := by
        have h1 : ((j + 1 : ℕ) : ℝ) < (L : ℝ) := by push_cast; linarith [hj.2.2.1]
        exact_mod_cast h1
      by_cases hj0 : j = 0
      · left; exact hj0
      · right; exact ⟨⟨by omega, by omega⟩, hj.2.2.2⟩
    exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
  have hG0_le : (|G0 n L| : ℝ) ≤ (2 : ℝ) ^ (L + 1) * (1 / 2 : ℝ) ^ (S.card / 3) := by
    have h1 : (|G0 n L| : ℝ) ≤ ((|G0 n (L + 2)| + |G1 n (L + 2)| : ℤ) : ℝ) := by
      rw [hG0_L2]; push_cast; linarith [abs_nonneg (G1 n (L + 2) : ℝ)]
    have hbaseR : ((|G0 n 1| + |G1 n 1| : ℤ) : ℝ) ≤ 1 := by exact_mod_cast hbase
    calc (|G0 n L| : ℝ)
        ≤ (2 : ℝ) ^ (L + 1) * (1 / 2 : ℝ) ^ (S.card / 3) * ((|G0 n 1| + |G1 n 1| : ℤ) : ℝ) :=
          le_trans h1 hcontr
      _ ≤ (2 : ℝ) ^ (L + 1) * (1 / 2 : ℝ) ^ (S.card / 3) * 1 :=
          mul_le_mul_of_nonneg_left hbaseR (by positivity)
      _ = (2 : ℝ) ^ (L + 1) * (1 / 2 : ℝ) ^ (S.card / 3) := mul_one _
  have h2L_le : (2 : ℝ) ^ (L - 1) ≤ (n : ℝ) := by exact_mod_cast hn.1
  have h2L1_eq : (2 : ℝ) ^ (L + 1) = 4 * (2 : ℝ) ^ (L - 1) := by
    rw [show L + 1 = (L - 1) + 2 by omega, pow_add]; ring
  by_cases hm : 2 ≤ Ttot n L / 3
  · have hdiv : Ttot n L / 3 ≤ S.card / 3 + 1 := by omega
    have hhalf_le : (1 / 2 : ℝ) ^ (S.card / 3) ≤ (3 / 4 : ℝ) ^ (Ttot n L / 3) := by
      have h1 : (1 / 2 : ℝ) ^ (S.card / 3) ≤ 2 * (1 / 2 : ℝ) ^ (Ttot n L / 3) := by
        have hp := pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num) hdiv
        rw [pow_succ] at hp; linarith
      have h2 : 2 * (1 / 2 : ℝ) ^ (Ttot n L / 3) ≤ (3 / 4 : ℝ) ^ (Ttot n L / 3) := by
        have h32 : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ (Ttot n L / 3) := by
          calc (2 : ℝ) ≤ (3 / 2 : ℝ) ^ 2 := by norm_num
            _ ≤ (3 / 2 : ℝ) ^ (Ttot n L / 3) := pow_le_pow_right₀ (by norm_num) hm
        have hmul := mul_le_mul_of_nonneg_right h32 (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) (Ttot n L / 3))
        rw [← mul_pow] at hmul
        norm_num at hmul; exact hmul
      linarith
    calc ‖D5EveryGRH.Sodd n (1 / 2)‖
        ≤ 2 + 2 * (|G0 n L| : ℝ) := hSodd_G0
      _ ≤ 2 + 2 * ((2 : ℝ) ^ (L + 1) * (1 / 2 : ℝ) ^ (S.card / 3)) := by linarith
      _ = 2 + 8 * (2 : ℝ) ^ (L - 1) * (1 / 2 : ℝ) ^ (S.card / 3) := by rw [h2L1_eq]; ring
      _ ≤ 2 + 8 * (n : ℝ) * (3 / 4 : ℝ) ^ (Ttot n L / 3) := by
          have : (2 : ℝ) ^ (L - 1) * (1 / 2 : ℝ) ^ (S.card / 3) ≤ (n : ℝ) * (3 / 4 : ℝ) ^ (Ttot n L / 3) :=
            mul_le_mul h2L_le hhalf_le (by positivity) (Nat.cast_nonneg n)
          linarith
      _ ≤ 4 + 8 * (n : ℝ) * (3 / 4 : ℝ) ^ (Ttot n L / 3) := by linarith
  · have htriv : ‖D5EveryGRH.Sodd n (1 / 2)‖ ≤ 2 * (n : ℝ) := by
      unfold D5EveryGRH.Sodd
      rw [norm_mul, Complex.norm_ofNat]
      have h1 : ‖∑ u ∈ (range n).filter (fun u => u % 2 = 1), ee ((1 / 2 : ℝ) * ((s u : ℝ) - (s (n - u) : ℝ)))‖ ≤
          ∑ _u ∈ (range n).filter (fun u => u % 2 = 1), (1 : ℝ) := by
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun _ _ => ?_))
        rw [norm_ee]
      have h2 : ((range n).filter (fun u => u % 2 = 1)).card ≤ n :=
        le_trans (Finset.card_filter_le _ _) (by simp)
      have h3 : (∑ _u ∈ (range n).filter (fun u => u % 2 = 1), (1 : ℝ)) ≤ (n : ℝ) := by
        simpa using (Nat.cast_le (α := ℝ)).mpr h2
      linarith
    have hpow : (3 / 4 : ℝ) ≤ (3 / 4 : ℝ) ^ (Ttot n L / 3) := by
      have hle1 : Ttot n L / 3 ≤ 1 := by omega
      simpa using pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 3 / 4) (by norm_num) hle1
    have h6 : 6 * (n : ℝ) ≤ 8 * (n : ℝ) * (3 / 4 : ℝ) ^ (Ttot n L / 3) := by
      have := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 8 * (n : ℝ) by positivity)
      linarith
    linarith [Nat.cast_nonneg (α := ℝ) n]

/-- For `ln L ≥ 500`, `InRange n L`, and `T(n) > L^{1/20}`, we have `|oddParityModel n| ≤ n / L`. -/
lemma oddParityModel_le_div_L {L n : ℕ} (hlog : (500 : ℝ) ≤ Real.log L)
    (hn : InRange n L) (hT : (L : ℝ) ^ ((1 : ℝ) / 20) < (Ttot n L : ℝ)) :
    |oddParityModel n| ≤ (n : ℝ) / (L : ℝ) := by
  rw [abs_oddParityModel_eq]
  have hL500 : 500 ≤ L := L_ge_500_of_log_ge hlog
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := additive_carry_contraction_half (by omega) hn
  have h4_le : (4 : ℝ) ≤ (n : ℝ) / (2 * (L : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have h8L : 8 * L ≤ 2 ^ (L - 1) := by
      have haux : ∀ k : ℕ, 10 ≤ k → 8 * (k + 1) ≤ 2 ^ k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          calc 8 * (m + 2) ≤ 2 * (8 * (m + 1)) := by omega
            _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
            _ = 2 ^ (m + 1) := by ring
      have := haux (L - 1) (by omega)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ L)] at this
    have : (8 * L : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans h8L hn.1
    linarith
  have hm_ge : 4 * Real.log L + 16 ≤ ((Ttot n L / 3 : ℕ) : ℝ) := by
    have hx : (500 : ℝ) ≤ Real.log L := hlog
    have hLexp : (L : ℝ) ^ ((1 : ℝ) / 20) = Real.exp (Real.log L / 20) := by
      rw [Real.rpow_def_of_pos hLpos]; congr 1; ring
    have hexp_ge : (Real.log L / 20) ^ 4 / 24 ≤ Real.exp (Real.log L / 20) := by
      have h := Real.pow_div_factorial_le_exp (Real.log L / 20) (by positivity) 4
      norm_num [Nat.factorial] at h; exact h
    have hquad : 12 * Real.log L + 51 ≤ (Real.log L / 20) ^ 4 / 24 := by
      have hy : (25 : ℝ) ≤ Real.log L / 20 := by linarith
      have hy3 : (15625 : ℝ) ≤ (Real.log L / 20) ^ 3 := by
        calc (15625 : ℝ) = 25 ^ 3 := by norm_num
          _ ≤ (Real.log L / 20) ^ 3 := pow_le_pow_left₀ (by norm_num) hy 3
      have hy4 : (15625 : ℝ) * (Real.log L / 20) ≤ (Real.log L / 20) ^ 4 := by
        rw [show (Real.log L / 20) ^ 4 = (Real.log L / 20) ^ 3 * (Real.log L / 20) by ring]
        exact mul_le_mul_of_nonneg_right hy3 (by linarith)
      linarith
    have hT_ge : 12 * Real.log L + 51 ≤ (Ttot n L : ℝ) := by linarith
    have hdiv : (Ttot n L : ℝ) - 3 < 3 * ((Ttot n L / 3 : ℕ) : ℝ) := by
      have hmod := Nat.div_add_mod (Ttot n L) 3
      have hlt := Nat.mod_lt (Ttot n L) (by norm_num : 0 < 3)
      have : (Ttot n L : ℝ) = 3 * ((Ttot n L / 3 : ℕ) : ℝ) + ((Ttot n L % 3 : ℕ) : ℝ) := by
        exact_mod_cast hmod.symm
      have : ((Ttot n L % 3 : ℕ) : ℝ) < 3 := by exact_mod_cast hlt
      linarith
    linarith
  have h34_le : 8 * (3 / 4 : ℝ) ^ (Ttot n L / 3) ≤ 1 / (2 * (L : ℝ)) := by
    have hlog43 : (1 / 4 : ℝ) ≤ Real.log (4 / 3) := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
      norm_num at h; exact h
    have hexp_arg : Real.log L + 4 ≤ ((Ttot n L / 3 : ℕ) : ℝ) * Real.log (4 / 3) := by
      have hm_nonneg : (0 : ℝ) ≤ ((Ttot n L / 3 : ℕ) : ℝ) := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left hlog43 hm_nonneg
      linarith
    have hpow_ge : 16 * (L : ℝ) ≤ (4 / 3 : ℝ) ^ (Ttot n L / 3) := by
      have h43 : (4 / 3 : ℝ) ^ (Ttot n L / 3) = Real.exp (((Ttot n L / 3 : ℕ) : ℝ) * Real.log (4 / 3)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4 / 3), mul_comm]
      rw [h43]
      calc 16 * (L : ℝ) ≤ Real.exp 4 * Real.exp (Real.log L) := by
            rw [Real.exp_log hLpos]
            have he4 : (16 : ℝ) ≤ Real.exp 4 := by
              have he2 : (4 : ℝ) ≤ Real.exp 2 := by
                have h2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
                simp [Finset.sum_range_succ, Nat.factorial] at h2; linarith
              calc (16 : ℝ) = 4 * 4 := by norm_num
                _ ≤ Real.exp 2 * Real.exp 2 := mul_le_mul he2 he2 (by norm_num) (Real.exp_pos _).le
                _ = Real.exp 4 := by rw [← Real.exp_add]; norm_num
            exact mul_le_mul_of_nonneg_right he4 hLpos.le
        _ = Real.exp (Real.log L + 4) := by rw [← Real.exp_add, add_comm]
        _ ≤ Real.exp (((Ttot n L / 3 : ℕ) : ℝ) * Real.log (4 / 3)) := Real.exp_le_exp.mpr hexp_arg
    have hinv : (3 / 4 : ℝ) ^ (Ttot n L / 3) = ((4 / 3 : ℝ) ^ (Ttot n L / 3))⁻¹ := by
      rw [← inv_pow]; norm_num
    rw [hinv, le_div_iff₀ (by positivity)]
    have hpos43 : 0 < (4 / 3 : ℝ) ^ (Ttot n L / 3) := by positivity
    rw [show 8 * ((4 / 3 : ℝ) ^ (Ttot n L / 3))⁻¹ * (2 * (L : ℝ)) =
        (16 * (L : ℝ)) / ((4 / 3 : ℝ) ^ (Ttot n L / 3)) by ring, div_le_one hpos43]
    exact hpow_ge
  have hterm2 : 8 * (n : ℝ) * (3 / 4 : ℝ) ^ (Ttot n L / 3) ≤ (n : ℝ) / (2 * (L : ℝ)) := by
    have := mul_le_mul_of_nonneg_left h34_le (Nat.cast_nonneg (α := ℝ) n)
    linarith [show (n : ℝ) * (8 * (3 / 4 : ℝ) ^ (Ttot n L / 3)) = 8 * (n : ℝ) * (3 / 4 : ℝ) ^ (Ttot n L / 3) by ring,
              show (n : ℝ) * (1 / (2 * (L : ℝ))) = (n : ℝ) / (2 * (L : ℝ)) by ring]
  have hsum : (n : ℝ) / (2 * (L : ℝ)) + (n : ℝ) / (2 * (L : ℝ)) = (n : ℝ) / (L : ℝ) := by ring
  linarith

/-! ## Part 3: Rows 2–5 Prime Sum `S_n(1/2)` Bound (Variant & Standard, No Peak 0) -/

private lemma Tj_le_Tp_of_le (n L : ℕ) (a b : ℝ) (hb : b ≤ (L : ℝ) - 1) :
    Tj n L a b ≤ Tp n L a b := by
  unfold Tj Tp
  apply Finset.card_le_card
  intro j hj
  simp only [mem_filter, mem_range] at hj ⊢
  refine ⟨hj.1, hj.2.1, by linarith [hj.2.2.1], ?_, hj.2.2.2⟩
  have h1 : (j : ℝ) + 1 < (L : ℝ) - 1 := lt_of_lt_of_le hj.2.2.1 hb
  have h3 : ((j + 2 : ℕ) : ℝ) < (L : ℝ) := by push_cast; linarith
  have h4 : j + 2 < L := by exact_mod_cast h3
  omega

/-- Rows 2–5 prime sum at `α = 1/2` under the **variant partition** (`L ≥ L0_parity = ⌈exp(7.70 × 10¹²)⌉`),
100% unconditional (wired to `D8Sec8Row2..5` + `variant_coverage_b3v2`, no Peak 0). -/
theorem Sn_half_rows2to5_variant {L n : ℕ} (hL : L0_parity ≤ L) (hn : InRange n L)
    (hT : (L : ℝ) ^ ((1 : ℝ) / 20) < (Ttot n L : ℝ)) :
    ‖D8Coverage.Sn n (1 / 2)‖ ≤ 4 * (n : ℝ) / (L : ℝ) := by
  have hlogL : 77 * 10 ^ 11 ≤ Real.log L := log_ge_of_L0_parity hL
  have hlogL0 : 230 * 10 ^ 6 ≤ Real.log L := by linarith
  have hL500 : 500 ≤ L := L_ge_500_of_log_ge (by linarith)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  obtain ⟨hT2_le, -, hRow3⟩ := prop_b3v2_row3_explicit hlogL0
  have hcov := variant_coverage_b3v2 hlogL (477 * 10 ^ 21) T2Row3 hT2_le n
  rcases hcov with hR1 | hR2 | hR3 | hR4 | hR5
  · unfold Row1 at hR1; linarith
  · have h2 := prop_f26v2_row2_explicit hlogL0 hn hR2 0 (by norm_num)
    rw [add_zero] at h2
    have : (0 : ℝ) ≤ (n : ℝ) / (L : ℝ) := by positivity
    linarith [show 4 * (n : ℝ) / (L : ℝ) = 4 * ((n : ℝ) / (L : ℝ)) by ring]
  · have h3 := hRow3 n hn hR3 0 (by positivity)
    rw [add_zero] at h3
    refine le_trans h3 ?_
    exact div_le_div_of_nonneg_left (by positivity) hLpos (by nlinarith)
  · have h4 := prop_b3v2_row4_explicit hlogL0 hn hR4 0 (by positivity)
    rw [add_zero] at h4
    have hdiv : (n : ℝ) / (L : ℝ) ^ 10 ≤ (n : ℝ) / (L : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg n) hLpos (le_self_pow₀ hL1 (by norm_num))
    have : (0 : ℝ) ≤ (n : ℝ) / (L : ℝ) := by positivity
    linarith [show 4 * (n : ℝ) / (L : ℝ) = 4 * ((n : ℝ) / (L : ℝ)) by ring]
  · have h5 := prop_b3v2_row5_explicit hlogL0 hn hR5 0 (by positivity)
    rw [add_zero] at h5
    have hdiv : (n : ℝ) / (L : ℝ) ^ 10 ≤ (n : ℝ) / (L : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg n) hLpos (le_self_pow₀ hL1 (by norm_num))
    have : (0 : ℝ) ≤ (n : ℝ) / (L : ℝ) := by positivity
    linarith [show 4 * (n : ℝ) / (L : ℝ) = 4 * ((n : ℝ) / (L : ℝ)) by ring]

/-- Rows 2–5 prime sum at `α = 1/2` under the **standard partition** (`L ≥ L0_parity_std = ⌈exp(4.00 × 10²⁴)⌉`),
100% unconditional (wired to `D8Sec8Row2..5` standard propositions + `explicit_coverage_f26v2`). -/
theorem Sn_half_rows2to5_std {L n : ℕ} (hL : L0_parity_std ≤ L) (hn : InRange n L)
    (hT : (L : ℝ) ^ ((1 : ℝ) / 20) < (Ttot n L : ℝ)) :
    ‖D8Coverage.Sn n (1 / 2)‖ ≤ 4 * (n : ℝ) / (L : ℝ) := by
  have hlogL : 4 * 10 ^ 24 ≤ Real.log L := log_ge_of_L0_parity_std hL
  have hlogL0 : 230 * 10 ^ 6 ≤ Real.log L := by linarith
  have hL500 : 500 ≤ L := L_ge_500_of_log_ge (by linarith)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  obtain ⟨hT2_le, hRow3⟩ := prop_f26v2_row3_explicit hlogL
  have hcov := explicit_coverage_f26v2 hL T2Row3 hT2_le n
  rcases hcov with hR1 | hR2 | hR3 | hR4 | hR5
  · unfold Row1 at hR1; linarith
  · have h2 := prop_f26v2_row2_explicit hlogL0 hn hR2 0 (by norm_num)
    rw [add_zero] at h2
    have : (0 : ℝ) ≤ (n : ℝ) / (L : ℝ) := by positivity
    linarith [show 4 * (n : ℝ) / (L : ℝ) = 4 * ((n : ℝ) / (L : ℝ)) by ring]
  · have hcLog6_ge1 : (1 : ℝ) ≤ (D8Coverage.cLog6 L : ℝ) :=
      le_trans (one_le_pow₀ (by linarith : (1 : ℝ) ≤ Real.log L)) (Nat.le_ceil _)
    have hTp_ge : T2Row3 L ≤ (Tp n L (D8Coverage.c2L3 L) ((L : ℝ) - D8Coverage.cLog6 L) : ℝ) :=
      hR3.2.trans (by exact_mod_cast Tj_le_Tp_of_le n L (D8Coverage.c2L3 L) ((L : ℝ) - D8Coverage.cLog6 L) (by linarith))
    have h3 := hRow3 n hn hR3.1 hTp_ge 0 (by positivity)
    rw [add_zero] at h3
    refine le_trans h3 ?_
    exact div_le_div_of_nonneg_left (by positivity) hLpos (by nlinarith)
  · have hmid : Real.log L ^ 13 ≤ (Tj n L (0.26 * (L : ℝ)) ((L : ℝ) / 2) : ℝ) := by
      have := hR4.2; linarith
    have h4 := prop_f26v2_row4_explicit (by linarith : 133 * 10 ^ 22 ≤ Real.log L)
      hn hR4.1 hmid 0 (by positivity)
    rw [add_zero] at h4
    have hdiv : (n : ℝ) / (L : ℝ) ^ 10 ≤ (n : ℝ) / (L : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg n) hLpos (le_self_pow₀ hL1 (by norm_num))
    have : (0 : ℝ) ≤ (n : ℝ) / (L : ℝ) := by positivity
    linarith [show 4 * (n : ℝ) / (L : ℝ) = 4 * ((n : ℝ) / (L : ℝ)) by ring]
  · have h5 := prop_f26v2_row5_explicit (by linarith : 265 * 10 ^ 22 ≤ Real.log L) hn hR5 0 (by positivity)
    rw [add_zero] at h5
    have hdiv : (n : ℝ) / (L : ℝ) ^ 10 ≤ (n : ℝ) / (L : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg n) hLpos (le_self_pow₀ hL1 (by norm_num))
    have : (0 : ℝ) ≤ (n : ℝ) / (L : ℝ) := by positivity
    linarith [show 4 * (n : ℝ) / (L : ℝ) = 4 * ((n : ℝ) / (L : ℝ)) by ring]

/-! ## Part 4: Exceptional Set Cardinality Bound -/

/-- Every `n ∈ [2^{L-1}, 2^L)` is uniquely determined by its set of bit-transition positions
`{j < L - 1 : bit n j ≠ bit n (j + 1)}`, since its top bit `bit n (L - 1)` is `1`. -/
lemma eq_of_transition_set_eq {L a b : ℕ} (hL : 1 ≤ L) (ha : InRange a L) (hb : InRange b L)
    (heq : (Finset.range (L - 1)).filter (fun j => bit a j ≠ bit a (j + 1)) =
           (Finset.range (L - 1)).filter (fun j => bit b j ≠ bit b (j + 1))) :
    a = b := by
  have hbit_top : ∀ x : ℕ, InRange x L → bit x (L - 1) = 1 := by
    intro x hx
    unfold bit
    have h1 : x / 2 ^ (L - 1) = 1 := by
      have hlt : x < 2 * 2 ^ (L - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hL]; exact hx.2
      exact Nat.div_eq_of_lt_le (by simpa using hx.1) hlt
    rw [h1]
  have hbits : ∀ d : ℕ, d ≤ L - 1 → bit a (L - 1 - d) = bit b (L - 1 - d) := by
    intro d
    induction d with
    | zero => intro _; simp [hbit_top a ha, hbit_top b hb]
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      set j := L - 1 - (k + 1)
      have hj : j < L - 1 := by omega
      have hj1 : j + 1 = L - 1 - k := by omega
      have hmem : (j ∈ (Finset.range (L - 1)).filter (fun i => bit a i ≠ bit a (i + 1))) ↔
                  (j ∈ (Finset.range (L - 1)).filter (fun i => bit b i ≠ bit b (i + 1))) := by
        rw [heq]
      simp only [mem_filter, mem_range, hj, true_and] at hmem
      have hba : bit a j = 0 ∨ bit a j = 1 := by
        unfold bit; have := Nat.mod_lt (a / 2 ^ j) (by norm_num : 0 < 2); omega
      have hbb : bit b j = 0 ∨ bit b j = 1 := by
        unfold bit; have := Nat.mod_lt (b / 2 ^ j) (by norm_num : 0 < 2); omega
      rw [hj1] at hmem
      have hbb1 : bit b (L - 1 - k) = 0 ∨ bit b (L - 1 - k) = 1 := by
        unfold bit; have := Nat.mod_lt (b / 2 ^ (L - 1 - k)) (by norm_num : 0 < 2); omega
      rcases hba with ha0 | ha1 <;> rcases hbb with hb0 | hb1 <;> rcases hbb1 with hc0 | hc1 <;> simp_all
  exact D3Carries.eq_of_dbit_eq L a b ha.2 hb.2 (fun j hj => by
    have h := hbits (L - 1 - j) (by omega)
    rw [show L - 1 - (L - 1 - j) = j by omega] at h
    exact h)

/-- Exceptional set bound of `thm:w10-p2-d3-effective` (b):
`# { n ∈ [2^{L-1}, 2^L) : T(n) ≤ L^{1/20} } ≤ (L^{1/20} + 1) * L^{L^{1/20}}`. -/
theorem card_low_transitions_le {L : ℕ} (hL : 2 ≤ L) :
    (((Finset.Ico (2 ^ (L - 1)) (2 ^ L)).filter
        (fun n => (Ttot n L : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 20))).card : ℝ) ≤
      ((L : ℝ) ^ ((1 : ℝ) / 20) + 1) * (L : ℝ) ^ ((L : ℝ) ^ ((1 : ℝ) / 20)) := by
  set K := Nat.floor ((L : ℝ) ^ ((1 : ℝ) / 20))
  set E := (Finset.Ico (2 ^ (L - 1)) (2 ^ L)).filter (fun n => (Ttot n L : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 20))
  set trSet : ℕ → Finset ℕ := fun n => (Finset.range (L - 1)).filter (fun j => bit n j ≠ bit n (j + 1))
  have htr_card : ∀ n : ℕ, (trSet n).card = Ttot n L := by
    intro n; unfold trSet Ttot Tj
    congr 1; ext j; simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hj, hne⟩
      refine ⟨by omega, Nat.cast_nonneg j, ?_, hne⟩
      have : ((j + 1 : ℕ) : ℝ) < (L : ℝ) := by exact_mod_cast (show j + 1 < L by omega)
      push_cast at this; linarith
    · rintro ⟨_, _, hlt, hne⟩
      have : ((j + 1 : ℕ) : ℝ) < (L : ℝ) := by push_cast; linarith
      have : j + 1 < L := by exact_mod_cast this
      exact ⟨by omega, hne⟩
  set U := (Finset.range (K + 1)).biUnion (fun t => (Finset.range (L - 1)).powersetCard t)
  have hcard_le : E.card ≤ U.card := by
    refine Finset.card_le_card_of_injOn trSet ?_ ?_
    · intro n hn
      simp only [E, mem_coe, mem_filter, mem_Ico] at hn
      simp only [U, mem_coe, mem_biUnion, mem_range, mem_powersetCard]
      refine ⟨(trSet n).card, ?_, Finset.filter_subset _ _, rfl⟩
      rw [htr_card]
      have : Ttot n L ≤ K := Nat.le_floor hn.2
      omega
    · intro a ha b hb heq
      simp only [E, mem_coe, mem_filter, mem_Ico] at ha hb
      exact eq_of_transition_set_eq (by omega) ha.1 hb.1 heq
  have hU_le : U.card ≤ ∑ t ∈ Finset.range (K + 1), Nat.choose (L - 1) t := by
    refine le_trans Finset.card_biUnion_le ?_
    refine Finset.sum_le_sum (fun t _ => ?_)
    rw [Finset.card_powersetCard, Finset.card_range]
  have hchoose_le : ∀ t : ℕ, t ≤ K → Nat.choose (L - 1) t ≤ L ^ K := by
    intro t ht
    have h1 : Nat.choose (L - 1) t ≤ (L - 1) ^ t := by
      rw [Nat.choose_eq_descFactorial_div_factorial]
      exact le_trans (Nat.div_le_self _ _) (Nat.descFactorial_le_pow (L - 1) t)
    calc Nat.choose (L - 1) t ≤ (L - 1) ^ t := h1
      _ ≤ L ^ t := Nat.pow_le_pow_left (Nat.sub_le L 1) t
      _ ≤ L ^ K := Nat.pow_le_pow_right (by omega) ht
  have hsum_le : ∑ t ∈ Finset.range (K + 1), Nat.choose (L - 1) t ≤ (K + 1) * L ^ K := by
    calc ∑ t ∈ Finset.range (K + 1), Nat.choose (L - 1) t
        ≤ ∑ _t ∈ Finset.range (K + 1), L ^ K :=
          Finset.sum_le_sum (fun t ht => hchoose_le t (by simp only [mem_range] at ht; omega))
      _ = (K + 1) * L ^ K := by simp
  have hnat : (E.card : ℝ) ≤ ((K : ℝ) + 1) * (L : ℝ) ^ K := by
    exact_mod_cast le_trans hcard_le (le_trans hU_le hsum_le)
  have hK_le : (K : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 20) := Nat.floor_le (by positivity)
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hpow_le : (L : ℝ) ^ K ≤ (L : ℝ) ^ ((L : ℝ) ^ ((1 : ℝ) / 20)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL1 hK_le
  exact le_trans hnat (mul_le_mul (by linarith) hpow_le (by positivity) (by positivity))

/-! ## Part 5: Main Theorem `thm:w10-p2-d3-effective` (WHOLE) -/

/-- **Theorem `thm:w10-p2-d3-effective` (a) (variant partition, sharpened threshold
`L₀^{parity} = ⌈exp(7.70 × 10¹²)⌉`)**:
For every `L ≥ L0_parity` and every `n ∈ [2^{L-1}, 2^L)`,
`|∑_{p < n prime} (log p) (-1)^{κ(n,p)} - 2 ∑_{1 ≤ u < n, u odd} (-1)^{κ(n,u)}| ≤ 22 n / L`. -/
theorem thm_w10_p2_d3_effective_part_a (hpub : PublishedInputsW10Parity)
    {L n : ℕ} (hL : L0_parity ≤ L) (hn : InRange n L) :
    |primeParitySum n - oddParityModel n| ≤ 22 * (n : ℝ) / (L : ℝ) := by
  have hlogL : 77 * 10 ^ 11 ≤ Real.log L := log_ge_of_L0_parity hL
  have hL500 : 500 ≤ L := L_ge_500_of_log_ge (by linarith)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpp := prime_power_err_le_div_L hpub.hRS13 hL500 hn
  have hdiff_le : |primeParitySum n - oddParityModel n| ≤
      ‖D8Coverage.Sn n (1 / 2) - D5EveryGRH.Sodd n (1 / 2)‖ + (n : ℝ) / (L : ℝ) := by
    have h1 : |primeParitySum n - oddParityModel n| =
        ‖(primeParitySum n : ℂ) - (oddParityModel n : ℂ)‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [h1, oddParityModel_eq_mul_Sodd]
    have hsplit : (primeParitySum n : ℂ) - (-1 : ℂ) ^ s n * D5EveryGRH.Sodd n (1 / 2) =
        ((primeParitySum n : ℂ) - (-1 : ℂ) ^ s n * D8Coverage.Sn n (1 / 2)) +
        (-1 : ℂ) ^ s n * (D8Coverage.Sn n (1 / 2) - D5EveryGRH.Sodd n (1 / 2)) := by ring
    rw [hsplit]
    have htri := norm_add_le
      ((primeParitySum n : ℂ) - (-1 : ℂ) ^ s n * D8Coverage.Sn n (1 / 2))
      ((-1 : ℂ) ^ s n * (D8Coverage.Sn n (1 / 2) - D5EveryGRH.Sodd n (1 / 2)))
    have hmul : ‖(-1 : ℂ) ^ s n * (D8Coverage.Sn n (1 / 2) - D5EveryGRH.Sodd n (1 / 2))‖ =
        ‖D8Coverage.Sn n (1 / 2) - D5EveryGRH.Sodd n (1 / 2)‖ := by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    rw [hmul] at htri
    linarith [norm_primeParitySum_sub_Sn_half_le n]
  by_cases hT : (Ttot n L : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 20)
  · have hR1 := prop_f26v2_locked_pointwise hpub.hF hpub.hFL hpub.h5 hpub.hLP hpub.hNR hpub.hMert
      (exp_ge_500_of_log_ge (by linarith)) hn hT (1 / 2)
    have h2L : (2 : ℝ) ^ L ≤ 2 * (n : ℝ) := by
      have : 2 ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ L)]
      have hle : 2 ^ L ≤ 2 * n := by rw [this]; exact Nat.mul_le_mul_left 2 hn.1
      exact_mod_cast hle
    have hL2_le : (L : ℝ) ^ (-(2 : ℝ)) ≤ 1 / (L : ℝ) := by
      rw [Real.rpow_neg hLpos.le, Real.rpow_two, inv_eq_one_div]
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
      exact one_div_le_one_div_of_le hLpos (by nlinarith)
    have hbound : 10 * (2 : ℝ) ^ L * (L : ℝ) ^ (-(2 : ℝ)) ≤ 20 * (n : ℝ) / (L : ℝ) := by
      calc 10 * (2 : ℝ) ^ L * (L : ℝ) ^ (-(2 : ℝ))
          ≤ 10 * (2 * (n : ℝ)) * (1 / (L : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2L (by norm_num)) hL2_le (by positivity) (by positivity)
        _ = 20 * (n : ℝ) / (L : ℝ) := by ring
    have : (0 : ℝ) ≤ (n : ℝ) / (L : ℝ) := by positivity
    linarith [show 22 * (n : ℝ) / (L : ℝ) = 20 * (n : ℝ) / (L : ℝ) + 2 * ((n : ℝ) / (L : ℝ)) by ring]
  · push Not at hT
    have hSn := Sn_half_rows2to5_variant hL hn hT
    have hMn := oddParityModel_le_div_L (by linarith) hn hT
    rw [abs_oddParityModel_eq] at hMn
    have htri : ‖D8Coverage.Sn n (1 / 2) - D5EveryGRH.Sodd n (1 / 2)‖ ≤
        ‖D8Coverage.Sn n (1 / 2)‖ + ‖D5EveryGRH.Sodd n (1 / 2)‖ := norm_sub_le _ _
    have : (0 : ℝ) ≤ (n : ℝ) / (L : ℝ) := by positivity
    linarith [show 22 * (n : ℝ) / (L : ℝ) = 4 * (n : ℝ) / (L : ℝ) + 18 * ((n : ℝ) / (L : ℝ)) by ring]

/-- **Theorem `thm:w10-p2-d3-effective` (a) (standard partition, `L₀^{parity,std} = ⌈exp(4.00 × 10²⁴)⌉`)**. -/
theorem thm_w10_p2_d3_effective_part_a_std (hpub : PublishedInputsW10Parity)
    {L n : ℕ} (hL : L0_parity_std ≤ L) (hn : InRange n L) :
    |primeParitySum n - oddParityModel n| ≤ 22 * (n : ℝ) / (L : ℝ) := by
  have hLvar : L0_parity ≤ L := by
    refine le_trans ?_ hL
    unfold L0_parity L0_parity_std L0_explicit
    exact Nat.ceil_mono (Real.exp_le_exp.mpr (by norm_num))
  exact thm_w10_p2_d3_effective_part_a hpub hLvar hn

/-- **Theorem `thm:w10-p2-d3-effective` (b) (explicit equidistribution of parity outside `T(n) ≤ L^{1/20}`)**
and exceptional-set cardinality bound. -/
theorem thm_w10_p2_d3_effective_part_b (hpub : PublishedInputsW10Parity)
    {L : ℕ} (hL : L0_parity ≤ L) :
    (∀ n : ℕ, InRange n L → (L : ℝ) ^ ((1 : ℝ) / 20) < (Ttot n L : ℝ) →
      |primeParitySum n| ≤ 5 * (n : ℝ) / (L : ℝ) ∧
      |oddParityModel n| ≤ (n : ℝ) / (L : ℝ) ∧
      |evenParityPrimeSum n / thetaSum n - 1 / 2| ≤ 3 / (L : ℝ)) ∧
    (((Finset.Ico (2 ^ (L - 1)) (2 ^ L)).filter
        (fun n => (Ttot n L : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 20))).card : ℝ) ≤
      ((L : ℝ) ^ ((1 : ℝ) / 20) + 1) * (L : ℝ) ^ ((L : ℝ) ^ ((1 : ℝ) / 20)) := by
  have hlogL : 77 * 10 ^ 11 ≤ Real.log L := log_ge_of_L0_parity hL
  have hL500 : 500 ≤ L := L_ge_500_of_log_ge (by linarith)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨fun n hn hT => ?_, card_low_transitions_le (by omega)⟩
  have hSn := Sn_half_rows2to5_variant hL hn hT
  have hMn := oddParityModel_le_div_L (by linarith) hn hT
  have hpp := prime_power_err_le_div_L hpub.hRS13 hL500 hn
  have hprime : |primeParitySum n| ≤ 5 * (n : ℝ) / (L : ℝ) := by
    have h1 : |primeParitySum n| = ‖(primeParitySum n : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [h1]
    have hsplit : (primeParitySum n : ℂ) =
        ((primeParitySum n : ℂ) - (-1 : ℂ) ^ s n * D8Coverage.Sn n (1 / 2)) +
        (-1 : ℂ) ^ s n * D8Coverage.Sn n (1 / 2) := by ring
    rw [hsplit]
    have htri := norm_add_le
      ((primeParitySum n : ℂ) - (-1 : ℂ) ^ s n * D8Coverage.Sn n (1 / 2))
      ((-1 : ℂ) ^ s n * D8Coverage.Sn n (1 / 2))
    have hmul : ‖(-1 : ℂ) ^ s n * D8Coverage.Sn n (1 / 2)‖ = ‖D8Coverage.Sn n (1 / 2)‖ := by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    rw [hmul] at htri
    linarith [norm_primeParitySum_sub_Sn_half_le n,
              show 5 * (n : ℝ) / (L : ℝ) = 4 * (n : ℝ) / (L : ℝ) + (n : ℝ) / (L : ℝ) by ring]
  have hL499 : 499 ≤ L - 1 := by omega
  have h499 : 2 ^ 499 ≤ n := le_trans (Nat.pow_le_pow_right (by decide) hL499) hn.1
  have hθ_lo : (0.89 : ℝ) * (n : ℝ) ≤ thetaSum n := hpub.hRS10 n h499
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.two_pow_pos 499) h499)
  have hθ_pos : 0 < thetaSum n := by linarith
  have heven : |evenParityPrimeSum n / thetaSum n - 1 / 2| ≤ 3 / (L : ℝ) := by
    rw [evenParity_identity hθ_pos.ne', abs_div, abs_of_pos (by positivity : 0 < 2 * thetaSum n)]
    calc |primeParitySum n| / (2 * thetaSum n)
        ≤ (5 * (n : ℝ) / (L : ℝ)) / (2 * ((0.89 : ℝ) * (n : ℝ))) :=
          div_le_div₀ (by positivity) hprime (by positivity) (by linarith)
      _ = (5 / (2 * 0.89 : ℝ)) / (L : ℝ) := by field_simp [hn_pos.ne', hLpos.ne']
      _ ≤ 3 / (L : ℝ) := div_le_div_of_nonneg_right (by norm_num) hLpos.le
  exact ⟨hprime, hMn, heven⟩

/-- **Combined WHOLE statement of `thm:w10-p2-d3-effective`** (parts (a) standard + variant, and (b)). -/
theorem thm_w10_p2_d3_effective (hpub : PublishedInputsW10Parity) :
    (∀ L n : ℕ, L0_parity ≤ L → InRange n L →
      |primeParitySum n - oddParityModel n| ≤ 22 * (n : ℝ) / (L : ℝ)) ∧
    (∀ L n : ℕ, L0_parity_std ≤ L → InRange n L →
      |primeParitySum n - oddParityModel n| ≤ 22 * (n : ℝ) / (L : ℝ)) ∧
    (∀ L : ℕ, L0_parity ≤ L →
      (∀ n : ℕ, InRange n L → (L : ℝ) ^ ((1 : ℝ) / 20) < (Ttot n L : ℝ) →
        |primeParitySum n| ≤ 5 * (n : ℝ) / (L : ℝ) ∧
        |oddParityModel n| ≤ (n : ℝ) / (L : ℝ) ∧
        |evenParityPrimeSum n / thetaSum n - 1 / 2| ≤ 3 / (L : ℝ)) ∧
      (((Finset.Ico (2 ^ (L - 1)) (2 ^ L)).filter
          (fun n => (Ttot n L : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 20))).card : ℝ) ≤
        ((L : ℝ) ^ ((1 : ℝ) / 20) + 1) * (L : ℝ) ^ ((L : ℝ) ^ ((1 : ℝ) / 20))) :=
  ⟨fun _ _ hL hn => thm_w10_p2_d3_effective_part_a hpub hL hn,
   fun _ _ hL hn => thm_w10_p2_d3_effective_part_a_std hpub hL hn,
   fun _ hL => thm_w10_p2_d3_effective_part_b hpub hL⟩

/-! ## Axiom audit -/

#print axioms additive_carry_contraction_half
#print axioms Sn_half_rows2to5_variant
#print axioms Sn_half_rows2to5_std
#print axioms card_low_transitions_le
#print axioms thm_w10_p2_d3_effective_part_a
#print axioms thm_w10_p2_d3_effective_part_a_std
#print axioms thm_w10_p2_d3_effective_part_b
#print axioms thm_w10_p2_d3_effective

end DigitSums.D3W10EffectiveParity2
