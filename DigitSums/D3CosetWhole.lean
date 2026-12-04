/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L028 Target 4 (Paper D3 `primes_in_pascals_triangle.tex`, §9, Lemma
`lem:e21-coset`, whole lemma), building on `DigitSums.D3Trinomial.e21_phibound`.

Statement (D3 Lemma `lem:e21-coset`):
Let `g ≥ 2`, `q = g - 1`, `t ≥ 2`, `ε ∈ {1, -1}^t`, `N ≥ 1`, `ρ : Fin t → ℤ`, `T : ℤ`.
For `t` independent uniform base-`g` digit-sums `S^{(i)} = ∑_{k < N} d_{i,k}` (`d_{i,k} ∈ Fin g`),
let `P_ρ(T) = Pr(∀ i, S^{(i)} ≡ ρ_i (mod q) ∧ ∑_i ε_i S^{(i)} = T)` and
`π_ε(T) = Pr(∑_i ε_i S^{(i)} = T)`.
1. If `¬ (∑_i ε_i ρ_i ≡ T [ZMOD q])`, then `P_ρ(T) = 0`.
2. Otherwise, `|P_ρ(T) - (q : ℝ)⁻¹ ^ (t - 1) * π_ε(T)| ≤ (1 - 1 / (g * q^2)) ^ N`.

Zero `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `implemented_by`, or `unsafe`.
-/
import Mathlib
import DigitSums.D3Trinomial

set_option autoImplicit false
open scoped Classical

namespace DigitSums.D3CosetWhole

open Finset BigOperators Complex DigitSums.D3Trinomial

/-- Complex exponential `e(x) = exp(2π i x)`. -/
noncomputable def eC (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

lemma eC_zero : eC 0 = 1 := by simp [eC]

lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma eC_neg (x : ℝ) : eC (-x) = starRingEnd ℂ (eC x) := by
  unfold eC
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]

lemma eC_int (k : ℤ) : eC (k : ℝ) = 1 := by
  unfold eC
  have : 2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

lemma eC_add_int (x : ℝ) (k : ℤ) : eC (x + (k : ℝ)) = eC x := by
  rw [eC_add, eC_int, mul_one]

lemma norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  have : 2 * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma eC_eq_one_iff (x : ℝ) : eC x = 1 ↔ ∃ k : ℤ, x = k := by
  unfold eC
  have : 2 * Real.pi * Complex.I * (x : ℂ) = (x : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [this, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      have : Real.pi ≠ 0 := Real.pi_ne_zero
      simp [Complex.I_ne_zero, this]
    have hcx : (x : ℂ) = (k : ℂ) := mul_right_cancel₀ h2pi hk
    exact_mod_cast hcx
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩

/-- Discrete Fourier orthogonality mod `M`: `(1 / M) ∑_{r < M} e(r * a / M) = 1_{M ∣ a}`. -/
lemma discrete_orthog {M : ℕ} (hM : 1 ≤ M) (a : ℤ) :
    ((M : ℂ)⁻¹) * ∑ r ∈ range M, eC ((r : ℝ) * (a : ℝ) / (M : ℝ)) =
      if (M : ℤ) ∣ a then 1 else 0 := by
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hM0C : (M : ℂ) ≠ 0 := by exact_mod_cast hM0
  have hpow : ∀ r : ℕ, eC ((r : ℝ) * (a : ℝ) / (M : ℝ)) = (eC ((a : ℝ) / (M : ℝ))) ^ r := by
    intro r
    induction r with
    | zero => simp [eC_zero]
    | succ k ih =>
      rw [pow_succ, ← ih, ← eC_add]
      congr 1; push_cast; ring
  simp_rw [hpow]
  split_ifs with hdvd
  · obtain ⟨k, hk⟩ := hdvd
    have h1 : eC ((a : ℝ) / (M : ℝ)) = 1 := by
      rw [show (a : ℝ) / (M : ℝ) = (k : ℝ) by
        have : (a : ℝ) = (M : ℝ) * (k : ℝ) := by exact_mod_cast hk
        rw [this]; field_simp]
      exact eC_int k
    rw [h1]
    simp [hM0C]
  · have hne1 : eC ((a : ℝ) / (M : ℝ)) ≠ 1 := by
      intro h1
      obtain ⟨k, hk⟩ := (eC_eq_one_iff _).1 h1
      have ha : (a : ℝ) = (M : ℝ) * (k : ℝ) := by
        have := (div_eq_iff hM0).1 hk
        linarith
      have haZ : a = (M : ℤ) * k := by exact_mod_cast ha
      exact hdvd ⟨k, haZ⟩
    rw [geom_sum_eq hne1]
    have hMpow : (eC ((a : ℝ) / (M : ℝ))) ^ M = 1 := by
      rw [← hpow M, show (M : ℝ) * (a : ℝ) / (M : ℝ) = (a : ℝ) by field_simp]
      exact eC_int a
    rw [hMpow, sub_self, zero_div, mul_zero]

/-- Product-coordinate orthogonality over `Fin t → Fin q`. -/
lemma prod_orthog {t q : ℕ} (hq : 1 ≤ q) (v : Fin t → ℤ) :
    ((q : ℂ)⁻¹ ^ t) * ∑ h : Fin t → Fin q, ∏ i : Fin t, eC ((h i : ℕ) * (v i : ℝ) / (q : ℝ)) =
      if ∀ i : Fin t, (q : ℤ) ∣ v i then 1 else 0 := by
  have hprod : ∑ h : Fin t → Fin q, ∏ i : Fin t, eC ((h i : ℕ) * (v i : ℝ) / (q : ℝ)) =
      ∏ i : Fin t, ∑ r ∈ range q, eC ((r : ℝ) * (v i : ℝ) / (q : ℝ)) := by
    rw [← Fintype.prod_sum (fun (i : Fin t) (r : Fin q) => eC ((r : ℕ) * (v i : ℝ) / (q : ℝ)))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_eq_sum_range (fun r => eC ((r : ℝ) * (v i : ℝ) / (q : ℝ))) q]
  rw [hprod]
  have hinv : ((q : ℂ)⁻¹ ^ t) = ∏ _i : Fin t, (q : ℂ)⁻¹ := by simp
  rw [hinv, ← Finset.prod_mul_distrib]
  have hterm : ∀ i : Fin t, (q : ℂ)⁻¹ * ∑ r ∈ range q, eC ((r : ℝ) * (v i : ℝ) / (q : ℝ)) =
      if (q : ℤ) ∣ v i then 1 else 0 := fun i => discrete_orthog hq (v i)
  simp_rw [hterm]
  split_ifs with hall
  · exact Finset.prod_eq_one fun i _ => ite_eq_left (hall i)
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)

/-- `phiG g θ` rewritten with `eC`. -/
lemma phiG_eq_eC (g : ℕ) (θ : ℝ) :
    phiG g θ = ((g : ℂ)⁻¹) * ∑ j ∈ range g, eC ((j : ℝ) * θ) := by
  unfold phiG eC
  refine congrArg (fun z : ℂ => ((g : ℂ)⁻¹) * z) (Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg Complex.exp (by push_cast; ring)

lemma eC_re (x : ℝ) : (eC x).re = Real.cos (2 * Real.pi * x) := by
  unfold eC
  have : 2 * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]

lemma eC_im (x : ℝ) : (eC x).im = Real.sin (2 * Real.pi * x) := by
  unfold eC
  have : 2 * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_im]

lemma norm_phiG_neg (g : ℕ) (θ : ℝ) : ‖phiG g (-θ)‖ = ‖phiG g θ‖ := by
  have h1 : phiG g (-θ) = ((g : ℂ)⁻¹) * ∑ j ∈ range g, eC ((j : ℝ) * (-θ)) := phiG_eq_eC g (-θ)
  have h2 : phiG g θ = ((g : ℂ)⁻¹) * ∑ j ∈ range g, eC ((j : ℝ) * θ) := phiG_eq_eC g θ
  have hns : Complex.normSq (∑ j ∈ range g, eC ((j : ℝ) * (-θ))) =
      Complex.normSq (∑ j ∈ range g, eC ((j : ℝ) * θ)) := by
    rw [Complex.normSq_apply, Complex.normSq_apply]
    have hre : (∑ j ∈ range g, eC ((j : ℝ) * (-θ))).re = (∑ j ∈ range g, eC ((j : ℝ) * θ)).re := by
      simp only [Complex.re_sum, eC_re]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show 2 * Real.pi * ((j : ℝ) * -θ) = -(2 * Real.pi * ((j : ℝ) * θ)) by ring, Real.cos_neg]
    have him : (∑ j ∈ range g, eC ((j : ℝ) * (-θ))).im = -(∑ j ∈ range g, eC ((j : ℝ) * θ)).im := by
      simp only [Complex.im_sum, eC_im, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show 2 * Real.pi * ((j : ℝ) * -θ) = -(2 * Real.pi * ((j : ℝ) * θ)) by ring, Real.sin_neg]
    rw [hre, him]; ring
  have hnorm : ‖∑ j ∈ range g, eC ((j : ℝ) * (-θ))‖ = ‖∑ j ∈ range g, eC ((j : ℝ) * θ)‖ := by
    rw [Complex.norm_def, Complex.norm_def, hns]
  rw [h1, h2, Complex.norm_mul, Complex.norm_mul, hnorm]

lemma phiG_add_int (g : ℕ) (θ : ℝ) (k : ℤ) : phiG g (θ + (k : ℝ)) = phiG g θ := by
  have hsum : ∑ j ∈ range g, eC ((j : ℝ) * (θ + (k : ℝ))) = ∑ j ∈ range g, eC ((j : ℝ) * θ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_add, ← Int.cast_natCast j, ← Int.cast_mul, eC_add_int]
  rw [phiG_eq_eC, phiG_eq_eC, hsum]

lemma norm_phiG_le_one {g : ℕ} (hg : 2 ≤ g) (θ : ℝ) : ‖phiG g θ‖ ≤ 1 := by
  have h := e21_phibound hg θ
  have hsq : 0 ≤ 4 * D3Trinomial.distInt θ ^ 2 / (g : ℝ) := by positivity
  linarith

lemma norm_phiG_sign {g : ℕ} (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (θ a : ℝ) :
    ‖phiG g ((ε : ℝ) * θ + a)‖ = ‖phiG g (θ + (ε : ℝ) * a)‖ := by
  rcases hε with rfl | rfl
  · simp
  · have hrew : ((-1 : ℤ) : ℝ) * θ + a = -(θ + ((-1 : ℤ) : ℝ) * a) := by push_cast; ring
    rw [hrew, norm_phiG_neg]

/-- Average of `∏_i e(α_i * S^{(i)})` over `x : Fin t → Fin N → Fin g` equals `∏_i phiG g (α_i) ^ N`. -/
lemma avg_prod_eC_digitSum {g t N : ℕ} (_hg : 1 ≤ g) (α : Fin t → ℝ) :
    ((g : ℂ) ^ (t * N))⁻¹ *
      ∑ x : Fin t → Fin N → Fin g,
        ∏ i : Fin t, eC (α i * ((∑ k : Fin N, (x i k : ℕ) : ℕ) : ℝ)) =
      ∏ i : Fin t, (phiG g (α i)) ^ N := by
  -- Inner sum over `Fin N → Fin g` for one coordinate `i`
  have hone : ∀ β : ℝ,
      ((g : ℂ) ^ N)⁻¹ * ∑ y : Fin N → Fin g, eC (β * ((∑ k : Fin N, (y k : ℕ) : ℕ) : ℝ)) =
        (phiG g β) ^ N := by
    intro β
    have hsplit : ∀ y : Fin N → Fin g,
        eC (β * ((∑ k : Fin N, (y k : ℕ) : ℕ) : ℝ)) = ∏ k : Fin N, eC ((y k : ℕ) * β) := by
      intro y
      rw [Nat.cast_sum, Finset.mul_sum]
      induction (Finset.univ : Finset (Fin N)) using Finset.cons_induction with
      | empty => simp [eC_zero]
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.prod_cons, eC_add, ih, mul_comm β]
    simp_rw [hsplit]
    rw [← Fintype.prod_sum (fun (_k : Fin N) (j : Fin g) => eC ((j : ℕ) * β))]
    have hinv : ((g : ℂ) ^ N)⁻¹ = ∏ _k : Fin N, (g : ℂ)⁻¹ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
    rw [hinv, ← Finset.prod_mul_distrib]
    have hconst : ∀ _k : Fin N, (g : ℂ)⁻¹ * ∑ j : Fin g, eC ((j : ℕ) * β) = phiG g β := fun _ => by
      rw [phiG_eq_eC, Fin.sum_univ_eq_sum_range (fun j => eC ((j : ℝ) * β)) g]
    rw [Finset.prod_congr rfl fun k _ => hconst k, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- Factor the outer sum over `Fin t`
  rw [← Fintype.prod_sum (fun (i : Fin t) (y : Fin N → Fin g) =>
      eC (α i * ((∑ k : Fin N, (y k : ℕ) : ℕ) : ℝ)))]
  have hinv_t : ((g : ℂ) ^ (t * N))⁻¹ = ∏ _i : Fin t, ((g : ℂ) ^ N)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm t N, pow_mul, inv_pow]
  rw [hinv_t, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => hone (α i)

/-- The `i`-th digit sum `S^{(i)}(x) = ∑_{k < N} x_{i, k}`. -/
def Ssum {g t N : ℕ} (x : Fin t → Fin N → Fin g) (i : Fin t) : ℕ :=
  ∑ k : Fin N, (x i k : ℕ)

/-- Coset probability `P_ρ(T)` of D3 Lemma `lem:e21-coset`. -/
noncomputable def cosetProb (g t N : ℕ) (ε : Fin t → ℤ) (ρ : Fin t → ℤ) (T : ℤ) : ℝ :=
  (((Finset.univ : Finset (Fin t → Fin N → Fin g)).filter (fun x =>
      (∀ i : Fin t, ((g - 1 : ℕ) : ℤ) ∣ ((Ssum x i : ℤ) - ρ i)) ∧
      ∑ i : Fin t, ε i * (Ssum x i : ℤ) = T)).card : ℝ) / ((g : ℝ) ^ (t * N))

/-- Unconstrained probability `π_ε(T)` of D3 Lemma `lem:e21-coset`. -/
noncomputable def piEps (g t N : ℕ) (ε : Fin t → ℤ) (T : ℤ) : ℝ :=
  (((Finset.univ : Finset (Fin t → Fin N → Fin g)).filter (fun x =>
      ∑ i : Fin t, ε i * (Ssum x i : ℤ) = T)).card : ℝ) / ((g : ℝ) ^ (t * N))

/-- **D3 Lemma `lem:e21-coset`, Part 1 (congruence obstruction)**:
if `¬ ((g - 1 : ℤ) ∣ (∑_i ε_i ρ_i - T))`, then `P_ρ(T) = 0`. -/
theorem lem_e21_coset_zero {g t N : ℕ} {ε ρ : Fin t → ℤ} {T : ℤ}
    (hne : ¬ (((g - 1 : ℕ) : ℤ) ∣ (∑ i : Fin t, ε i * ρ i - T))) :
    cosetProb g t N ε ρ T = 0 := by
  unfold cosetProb
  have hemp : (Finset.univ : Finset (Fin t → Fin N → Fin g)).filter (fun x =>
      (∀ i : Fin t, ((g - 1 : ℕ) : ℤ) ∣ ((Ssum x i : ℤ) - ρ i)) ∧
      ∑ i : Fin t, ε i * (Ssum x i : ℤ) = T) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x _ ⟨hmod, hsum⟩
    apply hne
    have h1 : ∑ i : Fin t, ε i * ρ i - T =
        -(∑ i : Fin t, ε i * ((Ssum x i : ℤ) - ρ i)) := by
      rw [← hsum]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [h1]
    exact dvd_neg.2 (Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (hmod i) _)
  rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Off-diagonal bound: if `ε_i h_i ≢ ε_j h_j (mod q)` then `max(‖θ + ε_i h_i/q‖, ‖θ + ε_j h_j/q‖) ≥ 1/(2q)`. -/
lemma offdiag_distInt_ge {q : ℕ} (hq : 1 ≤ q) {ε₁ ε₂ : ℤ} {h₁ h₂ : Fin q}
    (hneq : ¬ ((q : ℤ) ∣ (ε₁ * (h₁ : ℤ) - ε₂ * (h₂ : ℤ)))) (θ : ℝ) :
    1 / (2 * (q : ℝ)) ≤ max (D3Trinomial.distInt (θ + (ε₁ : ℝ) * (h₁ : ℝ) / (q : ℝ)))
                            (D3Trinomial.distInt (θ + (ε₂ : ℝ) * (h₂ : ℝ) / (q : ℝ))) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set u₁ := θ + (ε₁ : ℝ) * (h₁ : ℝ) / (q : ℝ)
  set u₂ := θ + (ε₂ : ℝ) * (h₂ : ℝ) / (q : ℝ)
  set k₁ := round u₁
  set k₂ := round u₂
  have htri : |u₁ - u₂ - ((k₁ - k₂ : ℤ) : ℝ)| ≤ D3Trinomial.distInt u₁ + D3Trinomial.distInt u₂ := by
    have hrew : u₁ - u₂ - ((k₁ - k₂ : ℤ) : ℝ) = (u₁ - (k₁ : ℝ)) - (u₂ - (k₂ : ℝ)) := by
      push_cast; ring
    rw [hrew]
    exact abs_sub _ _
  have hdiff : u₁ - u₂ - ((k₁ - k₂ : ℤ) : ℝ) =
      (((ε₁ * (h₁ : ℤ) - ε₂ * (h₂ : ℤ) - (q : ℤ) * (k₁ - k₂) : ℤ) : ℝ) / (q : ℝ)) := by
    simp only [u₁, u₂]; push_cast; field_simp; ring
  have hnz : ε₁ * (h₁ : ℤ) - ε₂ * (h₂ : ℤ) - (q : ℤ) * (k₁ - k₂) ≠ 0 := by
    intro h0
    apply hneq
    exact ⟨k₁ - k₂, by linarith⟩
  have habs_ge1 : (1 : ℝ) ≤ |((ε₁ * (h₁ : ℤ) - ε₂ * (h₂ : ℤ) - (q : ℤ) * (k₁ - k₂) : ℤ) : ℝ)| := by
    have : (1 : ℤ) ≤ |ε₁ * (h₁ : ℤ) - ε₂ * (h₂ : ℤ) - (q : ℤ) * (k₁ - k₂)| := Int.one_le_abs hnz
    exact_mod_cast this
  have hge_q : 1 / (q : ℝ) ≤ D3Trinomial.distInt u₁ + D3Trinomial.distInt u₂ := by
    calc 1 / (q : ℝ)
        ≤ |((ε₁ * (h₁ : ℤ) - ε₂ * (h₂ : ℤ) - (q : ℤ) * (k₁ - k₂) : ℤ) : ℝ)| / (q : ℝ) :=
          div_le_div_of_nonneg_right habs_ge1 hqpos.le
      _ = |(((ε₁ * (h₁ : ℤ) - ε₂ * (h₂ : ℤ) - (q : ℤ) * (k₁ - k₂) : ℤ) : ℝ) / (q : ℝ))| := by
          rw [abs_div, abs_of_pos hqpos]
      _ = |u₁ - u₂ - ((k₁ - k₂ : ℤ) : ℝ)| := by rw [hdiff]
      _ ≤ D3Trinomial.distInt u₁ + D3Trinomial.distInt u₂ := htri
  have hmax : D3Trinomial.distInt u₁ + D3Trinomial.distInt u₂ ≤
      2 * max (D3Trinomial.distInt u₁) (D3Trinomial.distInt u₂) := by
    linarith [le_max_left (D3Trinomial.distInt u₁) (D3Trinomial.distInt u₂),
              le_max_right (D3Trinomial.distInt u₁) (D3Trinomial.distInt u₂)]
  have h2q : 1 / (2 * (q : ℝ)) = (1 / (q : ℝ)) / 2 := by ring
  change 1 / (2 * (q : ℝ)) ≤ max (D3Trinomial.distInt u₁) (D3Trinomial.distInt u₂)
  linarith

/-- **D3 Lemma `lem:e21-coset`, Part 2 (main quantitative bound, whole lemma)**:
for `g ≥ 2`, `q = g - 1`, `t ≥ 2`, `ε ∈ {1, -1}^t`, `N ≥ 1`, `ρ : Fin t → ℤ`, `T : ℤ`,
if `q ∣ (∑_i ε_i ρ_i - T)`, then
`|P_ρ(T) - (q : ℝ)⁻¹ ^ (t - 1) * π_ε(T)| ≤ (1 - 1 / (g * q^2)) ^ N`. -/
theorem lem_e21_coset {g t N : ℕ} (hg : 2 ≤ g) (ht : 2 ≤ t) (hN : 1 ≤ N)
    {ε ρ : Fin t → ℤ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) {T : ℤ}
    (hcong : ((g - 1 : ℕ) : ℤ) ∣ (∑ i : Fin t, ε i * ρ i - T)) :
    |cosetProb g t N ε ρ T - ((g - 1 : ℕ) : ℝ)⁻¹ ^ (t - 1) * piEps g t N ε T| ≤
      (1 - 1 / ((g : ℝ) * ((g - 1 : ℕ) : ℝ) ^ 2)) ^ N := by
  set q : ℕ := g - 1
  have hq : 1 ≤ q := by omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  set η : ℝ := 1 - 1 / ((g : ℝ) * (q : ℝ) ^ 2)
  have hη_nn : 0 ≤ η := by
    have : (1 : ℝ) ≤ (g : ℝ) * (q : ℝ) ^ 2 := by
      have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast (show 1 ≤ g by omega)
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      nlinarith
    have : 1 / ((g : ℝ) * (q : ℝ) ^ 2) ≤ 1 := div_le_one_of_le₀ this (by positivity)
    linarith
  -- Trivial case: |T| > t * N * g implies both probabilities are 0
  by_cases hTbig : (t * N * g : ℤ) < |T|
  · have hbound_x : ∀ x : Fin t → Fin N → Fin g, |∑ i : Fin t, ε i * (Ssum x i : ℤ)| ≤ (t * N * g : ℤ) := by
      intro x
      calc |∑ i : Fin t, ε i * (Ssum x i : ℤ)|
          ≤ ∑ i : Fin t, |ε i * (Ssum x i : ℤ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin t, (N * g : ℤ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hε1 : |ε i| = 1 := by rcases hε i with h | h <;> simp [h]
            rw [abs_mul, hε1, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            have hS : Ssum x i ≤ N * g := by
              calc Ssum x i = ∑ k : Fin N, (x i k : ℕ) := rfl
                _ ≤ ∑ _k : Fin N, g := Finset.sum_le_sum fun k _ => (x i k).2.le
                _ = N * g := by simp
            exact_mod_cast hS
        _ = (t * N * g : ℤ) := by simp [mul_assoc]
    have hP0 : cosetProb g t N ε ρ T = 0 := by
      unfold cosetProb
      have : (Finset.univ : Finset (Fin t → Fin N → Fin g)).filter (fun x =>
          (∀ i : Fin t, (q : ℤ) ∣ ((Ssum x i : ℤ) - ρ i)) ∧ ∑ i : Fin t, ε i * (Ssum x i : ℤ) = T) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ ⟨_, hsum⟩
        have := hbound_x x; rw [hsum] at this; omega
      rw [this, Finset.card_empty, Nat.cast_zero, zero_div]
    have hpi0 : piEps g t N ε T = 0 := by
      unfold piEps
      have : (Finset.univ : Finset (Fin t → Fin N → Fin g)).filter (fun x =>
          ∑ i : Fin t, ε i * (Ssum x i : ℤ) = T) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ hsum
        have := hbound_x x; rw [hsum] at this; omega
      rw [this, Finset.card_empty, Nat.cast_zero, zero_div]
    rw [hP0, hpi0, mul_zero, sub_zero, abs_zero]
    exact pow_nonneg hη_nn N
  -- Main case: |T| ≤ t * N * g. Use discrete Fourier modulus M = q * M₀ with M₀ = 2 * t * N * g + 1.
  push Not at hTbig
  set M₀ : ℕ := 2 * t * N * g + 1
  set M : ℕ := q * M₀
  have hM₀ : 1 ≤ M₀ := by omega
  have hM : 1 ≤ M := Nat.mul_pos hq hM₀
  have hM_gt : ∀ x : Fin t → Fin N → Fin g, |∑ i : Fin t, ε i * (Ssum x i : ℤ) - T| < (M : ℤ) := by
    intro x
    have hbx : |∑ i : Fin t, ε i * (Ssum x i : ℤ)| ≤ (t * N * g : ℤ) := by
      calc |∑ i : Fin t, ε i * (Ssum x i : ℤ)|
          ≤ ∑ i : Fin t, |ε i * (Ssum x i : ℤ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin t, (N * g : ℤ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hε1 : |ε i| = 1 := by rcases hε i with h | h <;> simp [h]
            rw [abs_mul, hε1, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            have hS : Ssum x i ≤ N * g := by
              calc Ssum x i = ∑ k : Fin N, (x i k : ℕ) := rfl
                _ ≤ ∑ _k : Fin N, g := Finset.sum_le_sum fun k _ => (x i k).2.le
                _ = N * g := by simp
            exact_mod_cast hS
        _ = (t * N * g : ℤ) := by simp [mul_assoc]
    have hsub : |∑ i : Fin t, ε i * (Ssum x i : ℤ) - T| ≤ 2 * (t * N * g : ℤ) := by
      have := abs_sub_le (∑ i : Fin t, ε i * (Ssum x i : ℤ)) 0 T
      simp only [sub_zero, zero_sub, abs_neg] at this
      linarith
    have hMge : (M₀ : ℤ) ≤ (M : ℤ) := by exact_mod_cast Nat.le_mul_of_pos_left M₀ hq
    have hM₀_val : (M₀ : ℤ) = 2 * (t * N * g : ℤ) + 1 := by simp only [M₀]; push_cast; ring
    linarith
  have hdvd_iff_eq : ∀ x : Fin t → Fin N → Fin g,
      ((M : ℤ) ∣ (∑ i : Fin t, ε i * (Ssum x i : ℤ) - T)) ↔ ∑ i : Fin t, ε i * (Ssum x i : ℤ) = T := by
    intro x
    constructor
    · rintro ⟨k, hk⟩
      have hlt := hM_gt x
      rw [hk, abs_mul, abs_of_pos (show (0 : ℤ) < (M : ℤ) by exact_mod_cast hM)] at hlt
      have hk0 : k = 0 := by
        have hMposZ : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
        have habs : |k| < 1 := by nlinarith
        have ⟨h1, h2⟩ := abs_lt.1 habs
        omega
      rw [hk0, mul_zero] at hk; omega
    · intro h; rw [h, sub_self]; exact dvd_zero _
  -- Complex Fourier representation of cosetProb and piEps
  have hFourierP : (cosetProb g t N ε ρ T : ℂ) =
      ((q : ℂ)⁻¹ ^ t) * ∑ h : Fin t → Fin q,
        eC (-(∑ i : Fin t, (h i : ℕ) * (ρ i : ℝ)) / (q : ℝ)) *
        (((M : ℂ)⁻¹) * ∑ r ∈ range M,
          eC (-(r : ℝ) * (T : ℝ) / (M : ℝ)) *
          ∏ i : Fin t, (phiG g ((ε i : ℝ) * (r : ℝ) / (M : ℝ) + (h i : ℕ) / (q : ℝ))) ^ N) := by
    -- Express indicator on each x using discrete_orthog and prod_orthog
    have hcastP : (cosetProb g t N ε ρ T : ℂ) =
        ((g : ℂ) ^ (t * N))⁻¹ * ∑ x : Fin t → Fin N → Fin g,
          (if (∀ i : Fin t, (q : ℤ) ∣ ((Ssum x i : ℤ) - ρ i)) then (1 : ℂ) else 0) *
          (if (M : ℤ) ∣ (∑ i : Fin t, ε i * (Ssum x i : ℤ) - T) then (1 : ℂ) else 0) := by
      unfold cosetProb
      rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_natCast,
        div_eq_inv_mul]
      congr 1
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h1 : ∀ i : Fin t, (q : ℤ) ∣ ((Ssum x i : ℤ) - ρ i) <;>
        by_cases h2 : ∑ i : Fin t, ε i * (Ssum x i : ℤ) = T <;>
        simp [q, h1, h2, hdvd_iff_eq x]
    rw [hcastP]
    simp_rw [← prod_orthog hq, ← discrete_orthog hM]
    -- Expand products and swap sums
    have hterm_eq : ∀ x : Fin t → Fin N → Fin g,
        ((q : ℂ)⁻¹ ^ t * ∑ h : Fin t → Fin q, ∏ i : Fin t, eC ((h i : ℕ) * ((Ssum x i : ℤ) - ρ i : ℤ) / (q : ℝ))) *
        ((M : ℂ)⁻¹ * ∑ r ∈ range M, eC ((r : ℝ) * ((∑ i : Fin t, ε i * (Ssum x i : ℤ) - T : ℤ) : ℝ) / (M : ℝ))) =
        (q : ℂ)⁻¹ ^ t * ∑ h : Fin t → Fin q,
          eC (-(∑ i : Fin t, (h i : ℕ) * (ρ i : ℝ)) / (q : ℝ)) *
          ((M : ℂ)⁻¹ * ∑ r ∈ range M,
            eC (-(r : ℝ) * (T : ℝ) / (M : ℝ)) *
            ∏ i : Fin t, eC (((ε i : ℝ) * (r : ℝ) / (M : ℝ) + (h i : ℕ) / (q : ℝ)) * (Ssum x i : ℝ))) := by
      intro x
      rw [mul_assoc]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [mul_left_comm _ ((M : ℂ)⁻¹), mul_left_comm _ ((M : ℂ)⁻¹)]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      -- Combine all eC factors into one exponential
      have hprod_eC : ∀ f : Fin t → ℝ, ∏ i : Fin t, eC (f i) = eC (∑ i : Fin t, f i) := by
        intro f
        induction (Finset.univ : Finset (Fin t)) using Finset.cons_induction with
        | empty => simp [eC_zero]
        | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, eC_add, ih]
      rw [hprod_eC, hprod_eC, ← eC_add, ← eC_add, ← eC_add]
      congr 1
      push_cast
      have hA : ∑ i : Fin t, (h i : ℝ) * ((Ssum x i : ℝ) - (ρ i : ℝ)) / (q : ℝ) =
          (∑ i : Fin t, (h i : ℝ) / (q : ℝ) * (Ssum x i : ℝ)) -
          (∑ i : Fin t, (h i : ℝ) * (ρ i : ℝ)) / (q : ℝ) := by
        rw [Finset.sum_div, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hB : (r : ℝ) * ((∑ i : Fin t, (ε i : ℝ) * (Ssum x i : ℝ)) - (T : ℝ)) / (M : ℝ) =
          (∑ i : Fin t, (ε i : ℝ) * (r : ℝ) / (M : ℝ) * (Ssum x i : ℝ)) - (r : ℝ) * (T : ℝ) / (M : ℝ) := by
        rw [mul_sub, sub_div, Finset.mul_sum, Finset.sum_div]
        congr 1; exact Finset.sum_congr rfl fun i _ => by ring
      have hC : ∑ i : Fin t, ((ε i : ℝ) * (r : ℝ) / (M : ℝ) + (h i : ℝ) / (q : ℝ)) * (Ssum x i : ℝ) =
          (∑ i : Fin t, (ε i : ℝ) * (r : ℝ) / (M : ℝ) * (Ssum x i : ℝ)) +
          (∑ i : Fin t, (h i : ℝ) / (q : ℝ) * (Ssum x i : ℝ)) := by
        simp_rw [add_mul]; exact Finset.sum_add_distrib
      rw [hA, hB, hC]; ring
    simp_rw [hterm_eq]
    rw [← Finset.mul_sum, mul_left_comm ((g : ℂ) ^ (t * N))⁻¹]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Finset.mul_sum, mul_left_comm ((g : ℂ) ^ (t * N))⁻¹]
    congr 1
    rw [← Finset.mul_sum, mul_left_comm ((g : ℂ) ^ (t * N))⁻¹]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_sum, mul_left_comm ((g : ℂ) ^ (t * N))⁻¹]
    congr 1
    exact avg_prod_eC_digitSum (by omega) (fun i => (ε i : ℝ) * (r : ℝ) / (M : ℝ) + (h i : ℕ) / (q : ℝ))
  -- Fourier representation of piEps
  have hFourierPi : (piEps g t N ε T : ℂ) =
      ((M : ℂ)⁻¹) * ∑ r ∈ range M,
        eC (-(r : ℝ) * (T : ℝ) / (M : ℝ)) *
        ∏ i : Fin t, (phiG g ((ε i : ℝ) * (r : ℝ) / (M : ℝ))) ^ N := by
    have hcastPi : (piEps g t N ε T : ℂ) =
        ((g : ℂ) ^ (t * N))⁻¹ * ∑ x : Fin t → Fin N → Fin g,
          if (M : ℤ) ∣ (∑ i : Fin t, ε i * (Ssum x i : ℤ) - T) then (1 : ℂ) else 0 := by
      unfold piEps
      rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_natCast,
        div_eq_inv_mul]
      congr 1
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h2 : ∑ i : Fin t, ε i * (Ssum x i : ℤ) = T <;>
        simp [h2, hdvd_iff_eq x]
    rw [hcastPi]
    simp_rw [← discrete_orthog hM]
    rw [← Finset.mul_sum, mul_left_comm ((g : ℂ) ^ (t * N))⁻¹]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hrew : ∀ x : Fin t → Fin N → Fin g,
        eC ((r : ℝ) * ((∑ i : Fin t, ε i * (Ssum x i : ℤ) - T : ℤ) : ℝ) / (M : ℝ)) =
        eC (-(r : ℝ) * (T : ℝ) / (M : ℝ)) *
          ∏ i : Fin t, eC (((ε i : ℝ) * (r : ℝ) / (M : ℝ)) * (Ssum x i : ℝ)) := by
      intro x
      have hprod_eC : ∀ f : Fin t → ℝ, ∏ i : Fin t, eC (f i) = eC (∑ i : Fin t, f i) := by
        intro f
        induction (Finset.univ : Finset (Fin t)) using Finset.cons_induction with
        | empty => simp [eC_zero]
        | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, eC_add, ih]
      rw [hprod_eC, ← eC_add]
      congr 1
      push_cast
      rw [mul_sub, sub_div, Finset.mul_sum, Finset.sum_div]
      have h1 : ∑ i : Fin t, (r : ℝ) * ((ε i : ℝ) * (Ssum x i : ℝ)) / (M : ℝ) =
          ∑ i : Fin t, (ε i : ℝ) * (r : ℝ) / (M : ℝ) * (Ssum x i : ℝ) :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [h1]; ring
    simp_rw [hrew]
    rw [← Finset.mul_sum, mul_left_comm ((g : ℂ) ^ (t * N))⁻¹]
    congr 1
    exact avg_prod_eC_digitSum (by omega) (fun i => (ε i : ℝ) * (r : ℝ) / (M : ℝ))
  -- Split `Fin t → Fin q` into diagonal `Diag` (where `∃ h₀ : Fin q, ∀ i, q ∣ (h i - ε i * h₀)`) and off-diagonal `Off`
  set Diag : Finset (Fin t → Fin q) :=
    Finset.univ.filter (fun h => ∃ h₀ : Fin q, ∀ i : Fin t, (q : ℤ) ∣ ((h i : ℤ) - ε i * (h₀ : ℤ)))
  set Off : Finset (Fin t → Fin q) :=
    Finset.univ.filter (fun h => ¬ ∃ h₀ : Fin q, ∀ i : Fin t, (q : ℤ) ∣ ((h i : ℤ) - ε i * (h₀ : ℤ)))
  set termH : (Fin t → Fin q) → ℂ := fun h =>
    eC (-(∑ i : Fin t, (h i : ℕ) * (ρ i : ℝ)) / (q : ℝ)) *
      (((M : ℂ)⁻¹) * ∑ r ∈ range M,
        eC (-(r : ℝ) * (T : ℝ) / (M : ℝ)) *
        ∏ i : Fin t, (phiG g ((ε i : ℝ) * (r : ℝ) / (M : ℝ) + (h i : ℕ) / (q : ℝ))) ^ N)
  -- Each diagonal term equals `piEps`
  have hdiag_val : ∀ h ∈ Diag, termH h = (piEps g t N ε T : ℂ) := by
    intro h hh
    obtain ⟨h₀, hh₀⟩ := (Finset.mem_filter.1 hh).2
    rw [hFourierPi]
    dsimp only [termH]
    rw [mul_left_comm _ ((M : ℂ)⁻¹)]
    congr 1
    rw [Finset.mul_sum]
    -- Reindex r ↦ (r + h₀ * M₀) % M on range M
    refine Finset.sum_bij (fun r _ => (r + h₀.1 * M₀) % M) ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_range.2 (Nat.mod_lt _ hM)
    · intro r₁ hr₁ r₂ hr₂ heq
      rw [Finset.mem_range] at hr₁ hr₂
      have hme : r₁ + h₀.1 * M₀ ≡ r₂ + h₀.1 * M₀ [MOD M] := heq
      have hme' : r₁ ≡ r₂ [MOD M] := Nat.ModEq.add_right_cancel' (h₀.1 * M₀) hme
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hme'
    · intro s hs
      rw [Finset.mem_range] at hs
      refine ⟨(s + M - (h₀.1 * M₀) % M) % M, Finset.mem_range.2 (Nat.mod_lt _ hM), ?_⟩
      have hlt : (h₀.1 * M₀) % M < M := Nat.mod_lt _ hM
      calc ((s + M - (h₀.1 * M₀) % M) % M + h₀.1 * M₀) % M
          = ((s + M - (h₀.1 * M₀) % M) + (h₀.1 * M₀) % M) % M := by
            rw [Nat.add_mod, Nat.mod_mod]
            conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
        _ = (s + M) % M := by congr 1; omega
        _ = s := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hs]
    · intro r _
      -- Compare phase and phiG factors after r' = (r + h₀ * M₀) % M
      set r' := (r + h₀.1 * M₀) % M
      have hr'_int : ∃ k : ℤ, ((r' : ℝ) / (M : ℝ)) = (r : ℝ) / (M : ℝ) + (h₀ : ℝ) / (q : ℝ) + (k : ℝ) := by
        set d : ℕ := (r + h₀.1 * M₀) / M
        have hdiv : M * d + r' = r + h₀.1 * M₀ := Nat.div_add_mod (r + h₀.1 * M₀) M
        refine ⟨-(d : ℤ), ?_⟩
        have hdivR : (M : ℝ) * (d : ℝ) + (r' : ℝ) = (r : ℝ) + (h₀ : ℝ) * (M₀ : ℝ) := by exact_mod_cast hdiv
        have hcast : (r' : ℝ) = (r : ℝ) + (h₀ : ℝ) * (M₀ : ℝ) - (M : ℝ) * (d : ℝ) := by linarith
        have hM_eq : (M : ℝ) = (q : ℝ) * (M₀ : ℝ) := by simp only [M]; push_cast; rfl
        have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀
        rw [hcast, hM_eq, Int.cast_neg, Int.cast_natCast]
        field_simp; ring
      obtain ⟨kr, hkr⟩ := hr'_int
      have hphi_eq : ∀ i : Fin t,
          phiG g ((ε i : ℝ) * (r : ℝ) / (M : ℝ) + (h i : ℕ) / (q : ℝ)) =
          phiG g ((ε i : ℝ) * (r' : ℝ) / (M : ℝ)) := by
        intro i
        obtain ⟨ki, hki⟩ := hh₀ i
        have hkiR : ((h i : ℕ) : ℝ) = (ε i : ℝ) * (h₀ : ℝ) + (q : ℝ) * (ki : ℝ) := by
          have : ((h i : ℕ) : ℤ) = ε i * (h₀ : ℤ) + (q : ℤ) * ki := by linarith
          exact_mod_cast this
        have hkr' : (ε i : ℝ) * (r' : ℝ) / (M : ℝ) =
            (ε i : ℝ) * (r : ℝ) / (M : ℝ) + (ε i : ℝ) * (h₀ : ℝ) / (q : ℝ) + (ε i : ℝ) * (kr : ℝ) := by
          rw [mul_div_assoc, hkr]; ring
        have hadd : (ε i : ℝ) * (r : ℝ) / (M : ℝ) + (h i : ℕ) / (q : ℝ) =
            (ε i : ℝ) * (r' : ℝ) / (M : ℝ) + ((ki - ε i * kr : ℤ) : ℝ) := by
          rw [hkr', hkiR]; push_cast; field_simp; ring
        rw [hadd, phiG_add_int]
      simp_rw [hphi_eq]
      rw [← mul_assoc]
      congr 1
      rw [← eC_add]
      -- Show the two exponents differ by an integer using hcong and hh₀
      obtain ⟨kc, hkc⟩ := hcong
      have hsum_hi : ∃ kh : ℤ, ∑ i : Fin t, ((h i : ℕ) : ℤ) * ρ i =
          (h₀ : ℤ) * ∑ i : Fin t, ε i * ρ i + (q : ℤ) * kh := by
        choose kfun hkfun using hh₀
        refine ⟨∑ i : Fin t, kfun i * ρ i, ?_⟩
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := hkfun i
        linear_combination ρ i * this
      obtain ⟨kh, hkh⟩ := hsum_hi
      have hexp : -(∑ i : Fin t, (h i : ℕ) * (ρ i : ℝ)) / (q : ℝ) + -(r : ℝ) * (T : ℝ) / (M : ℝ) =
          -(r' : ℝ) * (T : ℝ) / (M : ℝ) + ((kr * T - kh - (h₀ : ℤ) * kc : ℤ) : ℝ) := by
        have hkhR : ∑ i : Fin t, (h i : ℕ) * (ρ i : ℝ) =
            (h₀ : ℝ) * (∑ i : Fin t, (ε i : ℝ) * (ρ i : ℝ)) + (q : ℝ) * (kh : ℝ) := by
          exact_mod_cast hkh
        have hkcR : ∑ i : Fin t, (ε i : ℝ) * (ρ i : ℝ) - (T : ℝ) = (q : ℝ) * (kc : ℝ) := by
          exact_mod_cast hkc
        have hkrT : -(r' : ℝ) * (T : ℝ) / (M : ℝ) =
            -(r : ℝ) * (T : ℝ) / (M : ℝ) - (h₀ : ℝ) * (T : ℝ) / (q : ℝ) - (kr : ℝ) * (T : ℝ) := by
          have : (r' : ℝ) * (T : ℝ) / (M : ℝ) = ((r' : ℝ) / (M : ℝ)) * (T : ℝ) := by ring
          rw [neg_mul, neg_div, this, hkr]; ring
        rw [hkhR, hkrT]
        push_cast
        have hsum_eq : ∑ i : Fin t, (ε i : ℝ) * (ρ i : ℝ) = (T : ℝ) + (q : ℝ) * (kc : ℝ) := by linarith
        rw [hsum_eq]
        field_simp; ring
      rw [hexp, eC_add_int]
  -- Count |Diag| = q
  have hDiag_card : Diag.card = q := by
    have hbij : Diag = Finset.univ.image (fun h₀ : Fin q =>
        fun i : Fin t => ⟨((ε i * (h₀ : ℤ))% (q : ℤ)).toNat, by
          have hnn : 0 ≤ (ε i * (h₀ : ℤ))% (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hqpos.ne')
          have hlt : (ε i * (h₀ : ℤ))% (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hq)
          omega⟩) := by
      ext h
      simp only [Diag, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨h₀, hh₀⟩
        refine ⟨h₀, ?_⟩
        ext i
        dsimp only
        have hnn : 0 ≤ (ε i * (h₀ : ℤ))% (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hqpos.ne')
        have hcast : (((ε i * (h₀ : ℤ))% (q : ℤ)).toNat : ℤ) = (ε i * (h₀ : ℤ))% (q : ℤ) :=
          Int.toNat_of_nonneg hnn
        have hme : Int.ModEq (q : ℤ) (ε i * (h₀ : ℤ)) (h i : ℤ) := Int.modEq_iff_dvd.2 (hh₀ i)
        have hmod_h : (h i : ℤ)% (q : ℤ) = (h i : ℤ) :=
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast (h i).2)
        have hZ : (((ε i * (h₀ : ℤ))% (q : ℤ)).toNat : ℤ) = (h i : ℤ) := by
          rw [hcast, ← hmod_h]; exact hme
        exact_mod_cast hZ
      · rintro ⟨h₀, rfl⟩
        refine ⟨h₀, fun i => ?_⟩
        dsimp only
        have hnn : 0 ≤ (ε i * (h₀ : ℤ))% (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hqpos.ne')
        have hcast : (((ε i * (h₀ : ℤ))% (q : ℤ)).toNat : ℤ) = (ε i * (h₀ : ℤ))% (q : ℤ) :=
          Int.toNat_of_nonneg hnn
        rw [hcast]
        exact Int.modEq_iff_dvd.1 (Int.mod_modEq _ _).symm
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have h0 := congr_arg Fin.val (congr_fun hab ⟨0, by omega⟩)
      dsimp only at h0
      have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
      have hnn1 : 0 ≤ (ε ⟨0, by omega⟩ * (a : ℤ))% (q : ℤ) := Int.emod_nonneg _ hqZ.ne'
      have hnn2 : 0 ≤ (ε ⟨0, by omega⟩ * (b : ℤ))% (q : ℤ) := Int.emod_nonneg _ hqZ.ne'
      have heqZ : (ε ⟨0, by omega⟩ * (a : ℤ))% (q : ℤ) = (ε ⟨0, by omega⟩ * (b : ℤ))% (q : ℤ) := by
        have h1 := Int.toNat_of_nonneg hnn1
        have h2 := Int.toNat_of_nonneg hnn2
        have h0Z : (((ε ⟨0, by omega⟩ * (a : ℤ))% (q : ℤ)).toNat : ℤ) =
            (((ε ⟨0, by omega⟩ * (b : ℤ))% (q : ℤ)).toNat : ℤ) := by exact_mod_cast h0
        linarith
      have hdvd : (q : ℤ) ∣ ε ⟨0, by omega⟩ * ((a : ℤ) - (b : ℤ)) := by
        have hsub := Int.modEq_iff_dvd.1 heqZ.symm
        have : ε ⟨0, by omega⟩ * (a : ℤ) - ε ⟨0, by omega⟩ * (b : ℤ) =
            ε ⟨0, by omega⟩ * ((a : ℤ) - (b : ℤ)) := by ring
        rwa [this] at hsub
      have hdvd_ab : (q : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
        rcases hε ⟨0, by omega⟩ with h1 | h1
        · simpa [h1] using hdvd
        · rw [h1, neg_one_mul] at hdvd; exact dvd_neg.1 hdvd
      obtain ⟨k, hk⟩ := hdvd_ab
      have ha_lt : (a : ℤ) < (q : ℤ) := by exact_mod_cast a.2
      have hb_lt : (b : ℤ) < (q : ℤ) := by exact_mod_cast b.2
      have hk0 : k = 0 := by nlinarith
      rw [hk0, mul_zero] at hk
      exact Fin.ext (by omega)
  -- Bound each off-diagonal term: ‖termH h‖ ≤ η^N
  have hoff_bound : ∀ h ∈ Off, ‖termH h‖ ≤ η ^ N := by
    intro h hh
    have hnot : ¬ ∃ h₀ : Fin q, ∀ i : Fin t, (q : ℤ) ∣ ((h i : ℤ) - ε i * (h₀ : ℤ)) :=
      (Finset.mem_filter.1 hh).2
    -- There exist i, j with ¬ q ∣ (ε_i h_i - ε_j h_j)
    have hex_pair : ∃ i j : Fin t, ¬ ((q : ℤ) ∣ (ε i * (h i : ℤ) - ε j * (h j : ℤ))) := by
      by_contra hall
      push Not at hall
      let i0 : Fin t := ⟨0, by omega⟩
      have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
      let h₀ : Fin q := ⟨((ε i0 * (h i0 : ℤ))% (q : ℤ)).toNat, by
        have hnn := Int.emod_nonneg (ε i0 * (h i0 : ℤ)) hqZ.ne'
        have hlt := Int.emod_lt_of_pos (ε i0 * (h i0 : ℤ)) hqZ
        omega⟩
      apply hnot
      refine ⟨h₀, fun i => ?_⟩
      have hnn := Int.emod_nonneg (ε i0 * (h i0 : ℤ)) hqZ.ne'
      have hcast : (h₀ : ℤ) = (ε i0 * (h i0 : ℤ))% (q : ℤ) := Int.toNat_of_nonneg hnn
      have hme0 : Int.ModEq (q : ℤ) (h₀ : ℤ) (ε i0 * (h i0 : ℤ)) := by
        rw [hcast]; exact Int.mod_modEq _ _
      have hmei : Int.ModEq (q : ℤ) (ε i0 * (h i0 : ℤ)) (ε i * (h i : ℤ)) :=
        Int.modEq_iff_dvd.2 (hall i i0)
      have hdvd1 : (q : ℤ) ∣ (ε i * (h i : ℤ) - (h₀ : ℤ)) := Int.modEq_iff_dvd.1 (hme0.trans hmei)
      have hεsq : ε i * ε i = 1 := by rcases hε i with h1 | h1 <;> simp [h1]
      have hrew : (h i : ℤ) - ε i * (h₀ : ℤ) = ε i * (ε i * (h i : ℤ) - (h₀ : ℤ)) := by
        calc (h i : ℤ) - ε i * (h₀ : ℤ) = (ε i * ε i) * (h i : ℤ) - ε i * (h₀ : ℤ) := by rw [hεsq, one_mul]
          _ = ε i * (ε i * (h i : ℤ) - (h₀ : ℤ)) := by ring
      rw [hrew]
      exact dvd_mul_of_dvd_right hdvd1 _
    obtain ⟨i₁, i₂, hneq⟩ := hex_pair
    simp only [termH]
    rw [norm_mul, norm_eC, one_mul, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum_le : ‖∑ r ∈ range M, eC (-(r : ℝ) * (T : ℝ) / (M : ℝ)) *
        ∏ i : Fin t, (phiG g ((ε i : ℝ) * (r : ℝ) / (M : ℝ) + (h i : ℕ) / (q : ℝ))) ^ N‖ ≤
        (M : ℝ) * η ^ N := by
      calc _ ≤ ∑ r ∈ range M, ‖eC (-(r : ℝ) * (T : ℝ) / (M : ℝ)) *
                ∏ i : Fin t, (phiG g ((ε i : ℝ) * (r : ℝ) / (M : ℝ) + (h i : ℕ) / (q : ℝ))) ^ N‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _r ∈ range M, η ^ N := by
            refine Finset.sum_le_sum fun r _ => ?_
            rw [norm_mul, norm_eC, one_mul, norm_prod]
            have hge := offdiag_distInt_ge hq hneq ((r : ℝ) / (M : ℝ))
            -- One of i₁, i₂ has distInt ≥ 1/(2q)
            have hex_i : ∃ i₀ : Fin t, 1 / (2 * (q : ℝ)) ≤
                D3Trinomial.distInt ((r : ℝ) / (M : ℝ) + (ε i₀ : ℝ) * (h i₀ : ℝ) / (q : ℝ)) := by
              rcases le_max_iff.1 hge with h1 | h2
              · exact ⟨i₁, h1⟩
              · exact ⟨i₂, h2⟩
            obtain ⟨i₀, hi₀⟩ := hex_i
            have hfactor_le : ‖phiG g ((ε i₀ : ℝ) * (r : ℝ) / (M : ℝ) + (h i₀ : ℕ) / (q : ℝ))‖ ≤ η := by
              rw [mul_div_assoc, norm_phiG_sign (ε i₀) (hε i₀), ← mul_div_assoc]
              have hphi := e21_phibound hg ((r : ℝ) / (M : ℝ) + (ε i₀ : ℝ) * ((h i₀ : ℕ) : ℝ) / (q : ℝ))
              have hsq : (1 / (2 * (q : ℝ))) ^ 2 ≤
                  D3Trinomial.distInt ((r : ℝ) / (M : ℝ) + (ε i₀ : ℝ) * ((h i₀ : ℕ) : ℝ) / (q : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hi₀ 2
              have hdiv : 1 / ((g : ℝ) * (q : ℝ) ^ 2) ≤
                  4 * D3Trinomial.distInt ((r : ℝ) / (M : ℝ) + (ε i₀ : ℝ) * ((h i₀ : ℕ) : ℝ) / (q : ℝ)) ^ 2 / (g : ℝ) := by
                have h4 : 4 * (1 / (2 * (q : ℝ))) ^ 2 / (g : ℝ) = 1 / ((g : ℝ) * (q : ℝ) ^ 2) := by
                  field_simp; ring
                rw [← h4]
                exact div_le_div_of_nonneg_right (by linarith) hgpos.le
              linarith
            have hpow_le : ‖(phiG g ((ε i₀ : ℝ) * (r : ℝ) / (M : ℝ) + (h i₀ : ℕ) / (q : ℝ))) ^ N‖ ≤ η ^ N := by
              rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hfactor_le N
            have hprod_le : ∏ i : Fin t, ‖(phiG g ((ε i : ℝ) * (r : ℝ) / (M : ℝ) + (h i : ℕ) / (q : ℝ))) ^ N‖ ≤
                ‖(phiG g ((ε i₀ : ℝ) * (r : ℝ) / (M : ℝ) + (h i₀ : ℕ) / (q : ℝ))) ^ N‖ := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
              refine mul_le_of_le_one_right (norm_nonneg _) ?_
              have hprod1 : ∀ (s : Finset (Fin t)) (f : Fin t → ℝ),
                  (∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) → ∏ i ∈ s, f i ≤ 1 := by
                intro s f hf
                induction s using Finset.cons_induction with
                | empty => simp
                | cons a s ha ih =>
                  rw [Finset.prod_cons]
                  have ha' := hf a (Finset.mem_cons_self a s)
                  have hs' := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
                  have hsnn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => (hf i (Finset.mem_cons_of_mem hi)).1
                  nlinarith
              exact hprod1 _ _ fun i _ => ⟨norm_nonneg _, by
                rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_phiG_le_one hg _)⟩
            exact hprod_le.trans hpow_le
        _ = (M : ℝ) * η ^ N := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    calc (M : ℝ)⁻¹ * ‖∑ r ∈ range M, _‖
        ≤ (M : ℝ)⁻¹ * ((M : ℝ) * η ^ N) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = η ^ N := by rw [← mul_assoc, inv_mul_cancel₀ hMpos.ne', one_mul]
  -- Final assembly: split ∑_h = ∑_{Diag} + ∑_{Off}
  have hsplit : ∑ h : Fin t → Fin q, termH h = (∑ h ∈ Diag, termH h) + ∑ h ∈ Off, termH h := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun h : Fin t → Fin q => ∃ h₀ : Fin q, ∀ i : Fin t, (q : ℤ) ∣ ((h i : ℤ) - ε i * (h₀ : ℤ))) termH]
  have hdiag_sum : ((q : ℂ)⁻¹ ^ t) * ∑ h ∈ Diag, termH h =
      (((q : ℝ)⁻¹ ^ (t - 1) * piEps g t N ε T : ℝ) : ℂ) := by
    rw [Finset.sum_congr rfl hdiag_val, Finset.sum_const, hDiag_card, nsmul_eq_mul]
    push_cast
    have ht1 : t = (t - 1) + 1 := by omega
    conv_lhs => arg 1; rw [ht1, pow_succ]
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
    field_simp
  have hdiff_C : ((cosetProb g t N ε ρ T - (q : ℝ)⁻¹ ^ (t - 1) * piEps g t N ε T : ℝ) : ℂ) =
      ((q : ℂ)⁻¹ ^ t) * ∑ h ∈ Off, termH h := by
    rw [Complex.ofReal_sub, hFourierP, hsplit, mul_add, hdiag_sum]
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff_C, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
  calc (q : ℝ)⁻¹ ^ t * ‖∑ h ∈ Off, termH h‖
      ≤ (q : ℝ)⁻¹ ^ t * ∑ h ∈ Off, ‖termH h‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (q : ℝ)⁻¹ ^ t * ∑ _h ∈ Off, η ^ N :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hoff_bound) (by positivity)
    _ = (q : ℝ)⁻¹ ^ t * ((Off.card : ℝ) * η ^ N) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q : ℝ)⁻¹ ^ t * ((q : ℝ) ^ t * η ^ N) := by
        have hoff_le : (Off.card : ℝ) ≤ (q : ℝ) ^ t := by
          have h1 : Off.card ≤ (Finset.univ : Finset (Fin t → Fin q)).card := Finset.card_filter_le _ _
          simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h1
          exact_mod_cast h1
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hoff_le (pow_nonneg hη_nn N)) (by positivity)
    _ = η ^ N := by rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hqpos.ne', one_pow, one_mul]

end DigitSums.D3CosetWhole

#print axioms DigitSums.D3CosetWhole.lem_e21_coset_zero
#print axioms DigitSums.D3CosetWhole.lem_e21_coset
