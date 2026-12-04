/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L015 (Paper D3 `primes_in_pascals_triangle.tex`, Section 9 `sec:trinomial`):
- `e21_phibound` (`eq:e21-phibound` in `lem:e21-coset`): `|φ_g(θ)| ≤ 1 - 4 ‖θ‖² / g` for every
  base `g ≥ 2` and `θ ∈ ℝ`, where `φ_g(θ) = (1 / g) ∑_{j < g} e(j θ)`.
- `rem_e21_apbinomial` (`rem:e21-apbinomial`): for `u₁ + u₃ = 2 u₂`,
  `padicValNat 2 (Nat.choose (2 * u₂) u₁) + s2 u₂ = s2 u₁ + s2 u₃`.
- `prop_e21_multdiv_two_pow_sub_two` (note after `prop:e21-multdiv`): for `k ≥ 2` and odd
  `u < 2^k - 2`, `padicValNat 2 (Nat.choose (2^k - 2) u) = padicValNat 2 (2^k - 1 - u)`.
-/
import Mathlib

set_option autoImplicit false

namespace DigitSums.D3Trinomial

open Finset Real Complex

/-- Binary digit sum `s(n) = (Nat.digits 2 n).sum`. -/
def s2 (n : ℕ) : ℕ := (Nat.digits 2 n).sum

lemma s2_two_mul (n : ℕ) : s2 (2 * n) = s2 n := by
  unfold s2
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · rw [Nat.digits_def' (by norm_num : 1 < 2) (by omega : 0 < 2 * n), List.sum_cons]
    have h1 : (2 * n) % 2 = 0 := by omega
    have h2 : (2 * n) / 2 = n := by omega
    rw [h1, h2, zero_add]

/-! ## 1. `eq:e21-phibound`: `|φ_g(θ)| ≤ 1 - 4 ‖θ‖² / g` for all `g ≥ 2`, `θ ∈ ℝ` -/

/-- Distance to the nearest integer `‖θ‖ = |θ - round θ|`. -/
noncomputable def distInt (θ : ℝ) : ℝ := |θ - round θ|

/-- Uniform digit characteristic function `φ_g(θ) = (1 / g) ∑_{j=0}^{g-1} exp(2πi j θ)`. -/
noncomputable def phiG (g : ℕ) (θ : ℝ) : ℂ :=
  ((g : ℂ))⁻¹ * ∑ j ∈ Finset.range g, Complex.exp (2 * Real.pi * Complex.I * (j : ℝ) * θ)

/-- Elementary cosine bound `|cos(π θ)| ≤ 1 - 2 ‖θ‖²` for all `θ ∈ ℝ`. -/
lemma abs_cos_pi_le_one_sub_two_sq (θ : ℝ) :
    |Real.cos (Real.pi * θ)| ≤ 1 - 2 * distInt θ ^ 2 := by
  set t : ℝ := distInt θ
  have ht0 : 0 ≤ t := abs_nonneg _
  have ht1 : t ≤ 1 / 2 := abs_sub_round θ
  have hcos_eq : |Real.cos (Real.pi * θ)| = Real.cos (Real.pi * t) := by
    have h1 : |Real.cos (Real.pi * θ)| = |Real.cos (Real.pi * (θ - round θ))| := by
      have harg : Real.pi * θ = Real.pi * (θ - round θ) + (round θ : ℤ) * Real.pi := by ring
      rw [harg, Real.cos_add_int_mul_pi, abs_mul]
      have hpow : |((-1 : ℝ) ^ (round θ))| = 1 := by
        rw [abs_zpow, abs_neg, abs_one, one_zpow]
      rw [hpow, one_mul]
    rw [h1, ← Real.cos_abs (Real.pi * (θ - round θ)), abs_mul, abs_of_pos Real.pi_pos]
    change |Real.cos (Real.pi * t)| = Real.cos (Real.pi * t)
    exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)
  rw [hcos_eq]
  have hsin_ge : t ≤ Real.sin (Real.pi * t / 2) := by
    have h0 : 0 ≤ Real.pi * t / 2 := by positivity
    have h1 : Real.pi * t / 2 ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hj := Real.mul_le_sin h0 h1
    have heq : 2 / Real.pi * (Real.pi * t / 2) = t := by field_simp [Real.pi_ne_zero]
    linarith
  have hsq : t ^ 2 ≤ Real.sin (Real.pi * t / 2) ^ 2 :=
    pow_le_pow_left₀ ht0 hsin_ge 2
  have hdouble : Real.cos (Real.pi * t) = 1 - 2 * Real.sin (Real.pi * t / 2) ^ 2 := by
    have h := Real.cos_two_mul' (Real.pi * t / 2)
    have h2 : 2 * (Real.pi * t / 2) = Real.pi * t := by ring
    rw [h2] at h
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * t / 2)
    linarith
  linarith

/-- **Paper: D3 §9, `eq:e21-phibound` (in Lemma `lem:e21-coset`)**:
For every base `g ≥ 2` and every `θ ∈ ℝ`,
`‖phiG g θ‖ ≤ 1 - 4 * distInt θ ^ 2 / g`. -/
theorem e21_phibound {g : ℕ} (hg : 2 ≤ g) (θ : ℝ) :
    ‖phiG g θ‖ ≤ 1 - 4 * distInt θ ^ 2 / (g : ℝ) := by
  unfold phiG
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hsplit : ∑ j ∈ Finset.range g, Complex.exp (2 * Real.pi * Complex.I * (j : ℝ) * θ) =
      (1 + Complex.exp (2 * Real.pi * Complex.I * θ)) +
      ∑ j ∈ Finset.Ico 2 g, Complex.exp (2 * Real.pi * Complex.I * (j : ℝ) * θ) := by
    have h01 : Finset.range g = insert 0 (insert 1 (Finset.Ico 2 g)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [h01, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp [add_assoc]
  rw [hsplit]
  have hnorm_pair : ‖1 + Complex.exp (2 * Real.pi * Complex.I * θ)‖ = 2 * |Real.cos (Real.pi * θ)| := by
    have hfact : 1 + Complex.exp (2 * Real.pi * Complex.I * θ) =
        Complex.exp (Real.pi * Complex.I * θ) *
          (Complex.exp (-(Real.pi * Complex.I * θ)) + Complex.exp (Real.pi * Complex.I * θ)) := by
      rw [mul_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      · simp
      · congr 1; ring
    have hcos_id : Complex.exp (-(Real.pi * Complex.I * θ)) + Complex.exp (Real.pi * Complex.I * θ) =
        (2 * Real.cos (Real.pi * θ) : ℝ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos]
      unfold Complex.cos
      push_cast
      have h1 : (↑Real.pi * ↑θ : ℂ) * Complex.I = ↑Real.pi * Complex.I * ↑θ := by ring
      have h2 : -(↑Real.pi * ↑θ : ℂ) * Complex.I = -(↑Real.pi * Complex.I * ↑θ) := by ring
      rw [h1, h2]
      ring
    rw [hfact, hcos_id, norm_mul]
    have hunit : ‖Complex.exp (Real.pi * Complex.I * θ)‖ = 1 := by
      have harg : Real.pi * Complex.I * θ = ↑(Real.pi * θ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hunit, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hnorm_rest : ‖∑ j ∈ Finset.Ico 2 g, Complex.exp (2 * Real.pi * Complex.I * (j : ℝ) * θ)‖ ≤
      ((g : ℝ) - 2) := by
    calc ‖∑ j ∈ Finset.Ico 2 g, Complex.exp (2 * Real.pi * Complex.I * (j : ℝ) * θ)‖
        ≤ ∑ j ∈ Finset.Ico 2 g, ‖Complex.exp (2 * Real.pi * Complex.I * (j : ℝ) * θ)‖ :=
          norm_sum_le _ _
      _ = ∑ _j ∈ Finset.Ico 2 g, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have harg : 2 * ↑Real.pi * Complex.I * ↑(j : ℝ) * ↑θ = ↑(2 * Real.pi * (j : ℝ) * θ) * Complex.I := by
            push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
      _ = ((g - 2 : ℕ) : ℝ) := by simp
      _ = (g : ℝ) - 2 := by rw [Nat.cast_sub hg]; norm_num
  have htri := norm_add_le (1 + Complex.exp (2 * Real.pi * Complex.I * θ))
    (∑ j ∈ Finset.Ico 2 g, Complex.exp (2 * Real.pi * Complex.I * (j : ℝ) * θ))
  have hcos := abs_cos_pi_le_one_sub_two_sq θ
  have hnum : ‖1 + Complex.exp (2 * Real.pi * Complex.I * θ) +
      ∑ j ∈ Finset.Ico 2 g, Complex.exp (2 * Real.pi * Complex.I * (j : ℝ) * θ)‖ ≤
      (g : ℝ) - 4 * distInt θ ^ 2 := by
    linarith
  calc (g : ℝ)⁻¹ * ‖1 + Complex.exp (2 * Real.pi * Complex.I * θ) +
          ∑ j ∈ Finset.Ico 2 g, Complex.exp (2 * Real.pi * Complex.I * (j : ℝ) * θ)‖
      ≤ (g : ℝ)⁻¹ * ((g : ℝ) - 4 * distInt θ ^ 2) :=
        mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hg_pos.le)
    _ = 1 - 4 * distInt θ ^ 2 / (g : ℝ) := by field_simp [hg_pos.ne']

/-! ## 2. Remark `rem:e21-apbinomial` & Proposition `prop:e21-multdiv` counterexamples -/

/-- Legendre's formula in base `p`: `(p - 1) * padicValNat p n! + (Nat.digits p n).sum = n`. -/
lemma legendre_factorial_prime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p - 1) * padicValNat p n.factorial + (Nat.digits p n).sum = n := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 := padicValNat_factorial (p := p) (n := n) (b := Nat.log p n + 1) (Nat.lt_succ_self _)
  have hsum_eq : ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ i =
      ∑ i ∈ Finset.range (Nat.log p n), n / p ^ (i + 1) := by
    refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ heq; simp only [Finset.mem_Ico] at hi₁ hi₂; omega
    · intro j hj; refine ⟨j + 1, ?_, by omega⟩
      simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega
    · intro i hi; simp only [Finset.mem_Ico] at hi; congr 2; omega
  rw [hsum_eq] at h1
  have h2 := Nat.sub_one_mul_sum_log_div_pow_eq_sub_sum_digits (p := p) n
  have hlast : ∑ i ∈ Finset.range (Nat.log p n).succ, n / p ^ i.succ =
      ∑ i ∈ Finset.range (Nat.log p n), n / p ^ (i + 1) := by
    rw [Finset.sum_range_succ, Nat.div_eq_of_lt (Nat.lt_pow_succ_log_self hp.one_lt n), add_zero]
  rw [hlast] at h2
  have hle : (Nat.digits p n).sum ≤ n := Nat.digit_sum_le p n
  rw [Nat.padicValNat_def, h1, h2]
  omega

/-- Legendre's formula for binomial coefficients:
`(p - 1) * padicValNat p (Nat.choose n k) + (Nat.digits p n).sum = (Nat.digits p k).sum + (Nat.digits p (n - k)).sum`. -/
lemma legendre_choose_prime {p : ℕ} (hp : p.Prime) {n k : ℕ} (hk : k ≤ n) :
    (p - 1) * padicValNat p (Nat.choose n k) + (Nat.digits p n).sum =
      (Nat.digits p k).sum + (Nat.digits p (n - k)).sum := by
  have : Fact p.Prime := ⟨hp⟩
  have hchoose_pos : 0 < Nat.choose n k := Nat.choose_pos hk
  have hmul : Nat.choose n k * (k.factorial * (n - k).factorial) = n.factorial := by
    rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hk]
  have hv : padicValNat p (Nat.choose n k) + padicValNat p k.factorial +
      padicValNat p (n - k).factorial = padicValNat p n.factorial := by
    have h1 : padicValNat p (Nat.choose n k * (k.factorial * (n - k).factorial)) =
        padicValNat p (Nat.choose n k) + padicValNat p (k.factorial * (n - k).factorial) := by
      simp only [Nat.padicValNat_def]
      exact Nat.multiplicity_mul hchoose_pos.ne' (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
    have h2 : padicValNat p (k.factorial * (n - k).factorial) =
        padicValNat p k.factorial + padicValNat p (n - k).factorial := by
      simp only [Nat.padicValNat_def]
      exact Nat.multiplicity_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
    rw [hmul] at h1
    omega
  have h1 := legendre_factorial_prime hp n
  have h2 := legendre_factorial_prime hp k
  have h3 := legendre_factorial_prime hp (n - k)
  have hdist : (p - 1) * padicValNat p (Nat.choose n k) +
      (p - 1) * padicValNat p k.factorial +
      (p - 1) * padicValNat p (n - k).factorial =
      (p - 1) * padicValNat p n.factorial := by
    rw [← mul_add, ← mul_add, hv]
  omega

/-- **Paper: D3 §9, Remark `rem:e21-apbinomial`**:
For any 3-term arithmetic progression `u₁ + u₃ = 2 u₂`,
`padicValNat 2 (Nat.choose (2 * u₂) u₁) + s2 u₂ = s2 u₁ + s2 u₃`. -/
theorem rem_e21_apbinomial {u₁ u₂ u₃ : ℕ} (hap : u₁ + u₃ = 2 * u₂) :
    padicValNat 2 (Nat.choose (2 * u₂) u₁) + s2 u₂ = s2 u₁ + s2 u₃ := by
  have hle : u₁ ≤ 2 * u₂ := by omega
  have hsub : 2 * u₂ - u₁ = u₃ := by omega
  have hL := legendre_choose_prime Nat.prime_two hle
  rw [hsub] at hL
  change 1 * padicValNat 2 (Nat.choose (2 * u₂) u₁) + s2 (2 * u₂) = s2 u₁ + s2 u₃ at hL
  rw [one_mul, s2_two_mul] at hL
  exact hL

/-- **Paper: D3 §9, note after Proposition `prop:e21-multdiv` (`n = 2^k - 2`)**:
For `k ≥ 2` and `u < 2^k - 2`,
`padicValNat 2 (Nat.choose (2^k - 2) u) = padicValNat 2 (2^k - 1 - u)`. -/
theorem prop_e21_multdiv_two_pow_sub_two {k u : ℕ} (hk : 2 ≤ k) (hu : u < 2 ^ k - 2) :
    padicValNat 2 (Nat.choose (2 ^ k - 2) u) = padicValNat 2 (2 ^ k - 1 - u) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpow4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hsucc : (2 ^ k - 2) + 1 = 2 ^ k - 1 := by omega
  have hid : Nat.choose (2 ^ k - 1) u * (2 ^ k - 1 - u) =
      (2 ^ k - 1) * Nat.choose (2 ^ k - 2) u := by
    have hle1 : u ≤ 2 ^ k - 2 := by omega
    have hle2 : u ≤ 2 ^ k - 1 := by omega
    have hf1 := Nat.choose_mul_factorial_mul_factorial hle1
    have hf2 := Nat.choose_mul_factorial_mul_factorial hle2
    have hfac_n : (2 ^ k - 1).factorial = (2 ^ k - 1) * (2 ^ k - 2).factorial := by
      rw [← hsucc, Nat.factorial_succ]
    have hfac_sub : (2 ^ k - 1 - u).factorial = (2 ^ k - 1 - u) * (2 ^ k - 2 - u).factorial := by
      have : 2 ^ k - 1 - u = (2 ^ k - 2 - u) + 1 := by omega
      rw [this, Nat.factorial_succ]
    have hne : u.factorial * (2 ^ k - 2 - u).factorial ≠ 0 :=
      mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hne)
    calc Nat.choose (2 ^ k - 1) u * (2 ^ k - 1 - u) * (u.factorial * (2 ^ k - 2 - u).factorial)
        = Nat.choose (2 ^ k - 1) u * u.factorial * ((2 ^ k - 1 - u) * (2 ^ k - 2 - u).factorial) := by ring
      _ = Nat.choose (2 ^ k - 1) u * u.factorial * (2 ^ k - 1 - u).factorial := by rw [← hfac_sub]
      _ = (2 ^ k - 1).factorial := hf2
      _ = (2 ^ k - 1) * (2 ^ k - 2).factorial := hfac_n
      _ = (2 ^ k - 1) * (Nat.choose (2 ^ k - 2) u * u.factorial * (2 ^ k - 2 - u).factorial) := by rw [hf1]
      _ = (2 ^ k - 1) * Nat.choose (2 ^ k - 2) u * (u.factorial * (2 ^ k - 2 - u).factorial) := by ring
  have hodd1 : ¬(2 ∣ 2 ^ k - 1) := by
    have h2 : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
    omega
  have hv1 : padicValNat 2 (2 ^ k - 1) = 0 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd hodd1
  have hvc : padicValNat 2 (Nat.choose (2 ^ k - 1) u) = 0 := by
    have hL := legendre_choose_prime Nat.prime_two (by omega : u ≤ 2 ^ k - 1)
    have hs_all1 : ∀ m : ℕ, (Nat.digits 2 (2 ^ m - 1)).sum = m := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        have hpos : 0 < 2 ^ (m + 1) - 1 := by
          have : 2 ≤ 2 ^ (m + 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        rw [Nat.digits_def' (by norm_num : 1 < 2) hpos, List.sum_cons]
        have hmod : (2 ^ (m + 1) - 1) % 2 = 1 := by
          have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
          omega
        have hdiv : (2 ^ (m + 1) - 1) / 2 = 2 ^ m - 1 := by
          have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
          have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          omega
        rw [hmod, hdiv, ihm]; omega
    have hs_comp : ∀ m a : ℕ, a ≤ 2 ^ m - 1 →
        (Nat.digits 2 a).sum + (Nat.digits 2 (2 ^ m - 1 - a)).sum = m := by
      intro m
      induction m with
      | zero =>
        intro a ha
        have ha0 : a = 0 := by omega
        subst ha0; simp
      | succ m ihm =>
        intro a ha
        have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
        have hstep : ∀ x : ℕ, (Nat.digits 2 x).sum = x % 2 + (Nat.digits 2 (x / 2)).sum := by
          intro x
          rcases Nat.eq_zero_or_pos x with rfl | hx
          · simp
          · rw [Nat.digits_def' (by norm_num : 1 < 2) hx, List.sum_cons]
        rw [hstep a, hstep (2 ^ (m + 1) - 1 - a)]
        have hdiv_le : a / 2 ≤ 2 ^ m - 1 := by omega
        have hdiv_comp : (2 ^ (m + 1) - 1 - a) / 2 = 2 ^ m - 1 - a / 2 := by omega
        have hmod_sum : a % 2 + (2 ^ (m + 1) - 1 - a) % 2 = 1 := by omega
        rw [hdiv_comp]
        have := ihm (a / 2) hdiv_le
        omega
    rw [hs_all1 k, hs_comp k u (by omega)] at hL
    omega
  have hlhs : padicValNat 2 (Nat.choose (2 ^ k - 1) u * (2 ^ k - 1 - u)) =
      padicValNat 2 (Nat.choose (2 ^ k - 1) u) + padicValNat 2 (2 ^ k - 1 - u) := by
    simp only [Nat.padicValNat_def]
    exact Nat.multiplicity_mul (Nat.choose_pos (by omega)).ne' (by omega)
  have hrhs : padicValNat 2 ((2 ^ k - 1) * Nat.choose (2 ^ k - 2) u) =
      padicValNat 2 (2 ^ k - 1) + padicValNat 2 (Nat.choose (2 ^ k - 2) u) := by
    simp only [Nat.padicValNat_def]
    exact Nat.multiplicity_mul (by omega) (Nat.choose_pos (by omega)).ne'
  rw [hid] at hlhs
  omega

#print axioms e21_phibound
#print axioms rem_e21_apbinomial
#print axioms prop_e21_multdiv_two_pow_sub_two

end DigitSums.D3Trinomial
