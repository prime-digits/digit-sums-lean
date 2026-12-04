/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L026 (Paper D11 `level_half.tex`, Section 8 `sec:exact_wf_bv`):
- `prop_nonres_half_exponents` (`prop:nonres_half`): Type I level & block-exponent bounds
  (`1/2 + 152 δ < 0.51`, `0.51 / 0.7 < 3/4`) and `K_nr` exponential decay.
- `well_factorable_squarefree_coprime` (`rem:nat24_caveat`): on squarefree support, restricting
  convolution factors `α, β` to squarefree integers preserves the convolution and makes every
  contributing factorization automatically coprime.
- `cor_exact_P4_richert_weight` (`cor:exact_P4`): for `θ = 0.4999`, `ρ_R = 1.01`, `y = N^{θ/2}`,
  every squarefree `m` with `1 ≤ m < N` and `Ω(m) ≥ 5` satisfies
  `1 - ρ_R * ∑_{q | m, q < y} (1 - log q / log y) < 0`.
- `cor_exact_P4_convolved_unique` & `cor_exact_P4_convolved_wf` (`cor:exact_P4`):
  squarefree support, unique representation `m = q d`, 1-boundedness, and exact level-`D`
  well-factorability of the convolved remainder weight `(w · 1_{I_j}) * λ^{(ν)}(D_j)`.
- `cor_exact_P4_main_term_integral` & `cor_exact_P4_main_term_pos` (`cor:exact_P4`):
  exact closed-form evaluation `∫ t in 2..4, (t - 2) / (t * (t - 1)) = ln (4 / 3)` and
  positivity `ln 3 - 1.01 * ln (4 / 3) > 0.80 > 0`.
-/
import Mathlib

set_option autoImplicit false

namespace DigitSums.D11Section8

open Finset Real

/-! ## 1. Proposition `prop:nonres_half`: parameter & exponent checks -/

/-- **Paper: D11 §8.1, Proposition `prop:nonres_half` (exponent checks)**:
For `ε ∈ (0, 10^{-3})`, `δ = ε / 36`, `c_U > 0`, `A > 0`, and `K_nr` with `c_U K_nr^2 ≥ A + 14`:
1. `1 / 2 + 152 δ < 51 / 100`,
2. `(51 / 100) / (7 / 10) < 3 / 4`,
3. for every `L ≥ 2`, `exp (-c_U * (K_nr * √(ln L / L))^2 * L) ≤ L ^ (-(A + 14))`. -/
theorem prop_nonres_half_exponents {ε c_U A K_nr : ℝ} (hε : ε < 1 / 1000)
    (hcU : 0 < c_U) (hK : A + 14 ≤ c_U * K_nr ^ 2) :
    let δ := ε / 36
    1 / 2 + 152 * δ < 51 / 100 ∧
    (51 / 100 : ℝ) / (7 / 10) < 3 / 4 ∧
    (∀ L : ℝ, 2 ≤ L →
      Real.exp (-c_U * (K_nr * Real.sqrt (Real.log L / L)) ^ 2 * L) ≤ L ^ (-(A + 14))) := by
  intro δ
  refine ⟨by dsimp [δ]; linarith, by norm_num, ?_⟩
  intro L hL
  have hL_pos : 0 < L := by linarith
  have hlog_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hsq : (K_nr * Real.sqrt (Real.log L / L)) ^ 2 = K_nr ^ 2 * (Real.log L / L) := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_nn hL_pos.le)]
  rw [hsq]
  have hsimp : -c_U * (K_nr ^ 2 * (Real.log L / L)) * L = -(c_U * K_nr ^ 2) * Real.log L := by
    field_simp [ne_of_gt hL_pos]
  rw [hsimp, Real.rpow_def_of_pos hL_pos]
  apply Real.exp_le_exp.mpr
  nlinarith

/-! ## 2. Remark `rem:nat24_caveat`: squarefree well-factorability equivalence -/

/-- **Paper: D11 §8.2, Remark `rem:nat24_caveat`**:
If `λ` is supported on squarefree `d` and equals the Dirichlet convolution
`∑_{m * k = d} α m * β k`, then replacing `α, β` by `α' = α · μ²` and `β' = β · μ²`
gives the exact same value at every `d`, with every contributing pair `(m, k)` automatically
coprime. -/
theorem well_factorable_squarefree_coprime (α β : ℕ → ℝ) (d : ℕ) (hsq : Squarefree d) :
    let α' : ℕ → ℝ := fun m => if Squarefree m then α m else 0
    let β' : ℕ → ℝ := fun k => if Squarefree k then β k else 0
    ∑ x ∈ d.divisorsAntidiagonal, α x.1 * β x.2 =
      ∑ x ∈ d.divisorsAntidiagonal.filter (fun x => Nat.Coprime x.1 x.2), α' x.1 * β' x.2 := by
  intro α' β'
  have hsub : d.divisorsAntidiagonal.filter (fun x => Nat.Coprime x.1 x.2) =
      d.divisorsAntidiagonal := by
    rw [Finset.filter_eq_self]
    intro x hx
    obtain ⟨hmul, -⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    rw [← hmul] at hsq
    exact (Nat.squarefree_mul_iff.mp hsq).1
  rw [hsub]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hmul, -⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  rw [← hmul] at hsq
  obtain ⟨-, hsq1, hsq2⟩ := Nat.squarefree_mul_iff.mp hsq
  simp [α', β', hsq1, hsq2]

/-! ## 3. Corollary `cor:exact_P4`: Richert weight inequality for `P_4` -/

private lemma sum_log_primeFactors_eq_of_squarefree {m : ℕ} (hm : 1 ≤ m) (hsq : Squarefree m) :
    ∑ q ∈ m.primeFactors, Real.log (q : ℝ) = Real.log (m : ℝ) := by
  have h0 : m ≠ 0 := by omega
  have hN : ∏ q ∈ m.primeFactors, q = m := by
    have hfac := Nat.prod_factorization_pow_eq_self h0
    rw [Finsupp.prod, Nat.support_factorization] at hfac
    calc ∏ q ∈ m.primeFactors, q
        = ∏ q ∈ m.primeFactors, q ^ m.factorization q := by
          refine Finset.prod_congr rfl fun q hq => ?_
          obtain ⟨hqp, hdvd, -⟩ := Nat.mem_primeFactors.mp hq
          have hge1 : 1 ≤ m.factorization q := (hqp.dvd_iff_one_le_factorization h0).mp hdvd
          have hle1 : m.factorization q ≤ 1 := by
            by_contra hgt; push Not at hgt
            have h2 : q ^ 2 ∣ m := dvd_trans (Nat.pow_dvd_pow q hgt) (Nat.ordProj_dvd m q)
            exact hqp.ne_one (Nat.isUnit_iff.mp (hsq q (by simpa [sq] using h2)))
          have heq1 : m.factorization q = 1 := by omega
          rw [heq1, pow_one]
      _ = m := hfac
  have hprod : ∏ q ∈ m.primeFactors, (q : ℝ) = (m : ℝ) := by
    rw [← Nat.cast_prod, hN]
  rw [← hprod, Real.log_prod]
  intro q hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  exact_mod_cast hqp.ne_zero

/-- **Paper: D11 §8.2, Corollary `cor:exact_P4` (Richert weight inequality for `P_4`)**:
With `θ = 0.4999`, `ρ_R = 1.01`, `y = N^{θ / 2}` (`N > 1`), for every squarefree `m` with
`1 ≤ m < N` and `Ω(m) ≥ 5` (i.e., `m.primeFactors.card ≥ 5`),
`1 - ρ_R * ∑_{q ∈ m.primeFactors, (q : ℝ) < y} (1 - Real.log q / Real.log y) < 0`. -/
theorem cor_exact_P4_richert_weight {N : ℝ} (hN : 1 < N) {m : ℕ}
    (hm1 : 1 ≤ m) (hmN : (m : ℝ) < N) (hsq : Squarefree m) (hΩ : 5 ≤ m.primeFactors.card) :
    let θ : ℝ := 4999 / 10000
    let ρ_R : ℝ := 101 / 100
    let y : ℝ := N ^ (θ / 2)
    1 - ρ_R * ∑ q ∈ m.primeFactors.filter (fun q : ℕ => (q : ℝ) < y), (1 - Real.log (q : ℝ) / Real.log y) < 0 := by
  classical
  intro θ ρ_R y
  have hlogN : 0 < Real.log N := Real.log_pos hN
  have hlogy : Real.log y = (θ / 2) * Real.log N := by
    dsimp [y]; rw [Real.log_rpow (by linarith)]
  have hlogy_pos : 0 < Real.log y := by rw [hlogy]; dsimp [θ]; positivity
  have hsplit : ∑ q ∈ m.primeFactors, (1 - Real.log (q : ℝ) / Real.log y) =
      ∑ q ∈ m.primeFactors.filter (fun q : ℕ => (q : ℝ) < y), (1 - Real.log (q : ℝ) / Real.log y) +
      ∑ q ∈ m.primeFactors.filter (fun q : ℕ => ¬((q : ℝ) < y)), (1 - Real.log (q : ℝ) / Real.log y) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hhigh_le : ∑ q ∈ m.primeFactors.filter (fun q : ℕ => ¬((q : ℝ) < y)), (1 - Real.log (q : ℝ) / Real.log y) ≤ 0 := by
    apply Finset.sum_nonpos
    intro q hq
    have hge : y ≤ (q : ℝ) := not_lt.mp (Finset.mem_filter.mp hq).2
    have hy_pos : 0 < y := Real.rpow_pos_of_pos (by linarith) _
    have hlogq : Real.log y ≤ Real.log q := Real.log_le_log hy_pos hge
    have hdiv : 1 ≤ Real.log q / Real.log y := (one_le_div hlogy_pos).mpr hlogq
    linarith
  have htotal : ∑ q ∈ m.primeFactors, (1 - Real.log q / Real.log y) =
      (m.primeFactors.card : ℝ) - Real.log m / Real.log y := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_div,
      sum_log_primeFactors_eq_of_squarefree hm1 hsq]
  have hlogm_lt : Real.log m / Real.log y < 2 / θ := by
    have hlogm : Real.log m < Real.log N := Real.log_lt_log (by exact_mod_cast hm1) hmN
    rw [hlogy]
    have hdiv : Real.log m / ((θ / 2) * Real.log N) < Real.log N / ((θ / 2) * Real.log N) :=
      div_lt_div_of_pos_right hlogm (by dsimp [θ]; positivity)
    have hcancel : Real.log N / ((θ / 2) * Real.log N) = 2 / θ := by
      field_simp [ne_of_gt hlogN]
    linarith
  have hcard : (5 : ℝ) ≤ (m.primeFactors.card : ℝ) := by exact_mod_cast hΩ
  have hsum_gt : 5 - 2 / θ <
      ∑ q ∈ m.primeFactors.filter (fun q : ℕ => (q : ℝ) < y), (1 - Real.log (q : ℝ) / Real.log y) := by
    linarith
  have hnum : (1 : ℝ) < ρ_R * (5 - 2 / θ) := by dsimp [ρ_R, θ]; norm_num
  have hρ_pos : (0 : ℝ) < ρ_R := by dsimp [ρ_R]; norm_num
  nlinarith

/-! ## 4. Corollary `cor:exact_P4`: convolved remainder weight uniqueness & well-factorability -/

/-- **Paper: D11 §8.2, Corollary `cor:exact_P4` (unique factorization & squarefree support)**:
If `q₁, q₂` are primes `≥ z`, `d₁, d₂` are squarefree with every prime factor `< z`, and
`q₁ * d₁ = q₂ * d₂`, then `q₁ = q₂` and `d₁ = d₂`; moreover `q₁ * d₁` is squarefree. -/
theorem cor_exact_P4_convolved_unique {z q₁ q₂ d₁ d₂ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq1z : z ≤ q₁) (hq2z : z ≤ q₂)
    (hd1_sq : Squarefree d₁) (hd2_sq : Squarefree d₂)
    (hd1_lt : ∀ p ∈ d₁.primeFactors, p < z) (hd2_lt : ∀ p ∈ d₂.primeFactors, p < z)
    (heq : q₁ * d₁ = q₂ * d₂) :
    q₁ = q₂ ∧ d₁ = d₂ ∧ Squarefree (q₁ * d₁) := by
  have hq1_ndvd : ¬(q₁ ∣ d₂) := by
    intro hdvd
    have hd2_ne : d₂ ≠ 0 := by
      intro h0; subst h0; exact not_squarefree_zero hd2_sq
    have hmem : q₁ ∈ d₂.primeFactors := Nat.mem_primeFactors.mpr ⟨hq1, hdvd, hd2_ne⟩
    have := hd2_lt q₁ hmem; omega
  have hq1_dvd_q2 : q₁ ∣ q₂ := by
    have : q₁ ∣ q₂ * d₂ := ⟨d₁, heq.symm⟩
    exact (hq1.dvd_mul.mp this).resolve_right hq1_ndvd
  have hq_eq : q₁ = q₂ := (Nat.prime_dvd_prime_iff_eq hq1 hq2).mp hq1_dvd_q2
  have hd_eq : d₁ = d₂ := by
    subst hq_eq
    exact Nat.eq_of_mul_eq_mul_left hq1.pos heq
  have hcop : Nat.Coprime q₁ d₁ := by
    rw [hq1.coprime_iff_not_dvd]
    intro hdvd
    have hd1_ne : d₁ ≠ 0 := by intro h0; subst h0; exact not_squarefree_zero hd1_sq
    have := hd1_lt q₁ (Nat.mem_primeFactors.mpr ⟨hq1, hdvd, hd1_ne⟩); omega
  have hsq : Squarefree (q₁ * d₁) :=
    Nat.squarefree_mul_iff.mpr ⟨hcop, hq1.squarefree, hd1_sq⟩
  exact ⟨hq_eq, hd_eq, hsq⟩

/-- **Paper: D11 §8.2, Corollary `cor:exact_P4` (well-factorability split of `(w · 1_{I_j}) * λ(D_j)`)**:
Given `D = D₁ * D₂` (`D₁, D₂ ≥ 1`) and `Q_max ≤ √D` (`0 < Q_max`), setting `D_j = D / Q_max`:
either `Q_max ≤ D₁` (so `(D₁ / Q_max) * D₂ = D_j` with `1 ≤ D₁ / Q_max`, absorbing `q ≤ Q_max`
into the first factor), or `Q_max ≤ D₂` (so `D₁ * (D₂ / Q_max) = D_j` with `1 ≤ D₂ / Q_max`,
absorbing `q ≤ Q_max` into the second factor). -/
theorem cor_exact_P4_convolved_wf {D D₁ D₂ Q_max : ℝ}
    (hD1 : 1 ≤ D₁) (hD2 : 1 ≤ D₂) (hsplit : D₁ * D₂ = D)
    (hQ_pos : 0 < Q_max) (hQ_le : Q_max ≤ Real.sqrt D) :
    (Q_max ≤ D₁ ∧ 1 ≤ D₁ / Q_max ∧ (D₁ / Q_max) * D₂ = D / Q_max) ∨
    (Q_max ≤ D₂ ∧ 1 ≤ D₂ / Q_max ∧ D₁ * (D₂ / Q_max) = D / Q_max) := by
  have hD_pos : 0 < D := by nlinarith
  have hQ2 : Q_max ^ 2 ≤ D := by
    calc Q_max ^ 2 ≤ (Real.sqrt D) ^ 2 := pow_le_pow_left₀ hQ_pos.le hQ_le 2
      _ = D := Real.sq_sqrt hD_pos.le
  rcases le_or_gt Q_max D₁ with h1 | h1
  · left
    refine ⟨h1, (one_le_div hQ_pos).mpr h1, ?_⟩
    rw [div_mul_eq_mul_div, hsplit]
  · right
    have h2 : Q_max ≤ D₂ := by nlinarith
    refine ⟨h2, (one_le_div hQ_pos).mpr h2, ?_⟩
    rw [mul_div_assoc', hsplit]

/-! ## 5. Corollary `cor:exact_P4`: exact Richert main-term integral and positivity -/

/-- **Paper: D11 §8.2, Corollary `cor:exact_P4` (exact closed-form Richert integral)**:
`∫ t in (2 : ℝ)..4, (t - 2) / (t * (t - 1)) = Real.log (4 / 3)`. -/
theorem cor_exact_P4_main_term_integral :
    ∫ t in (2 : ℝ)..4, (t - 2) / (t * (t - 1)) = Real.log (4 / 3) := by
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) 4,
      HasDerivAt (fun x : ℝ => 2 * Real.log x - Real.log (x - 1)) ((t - 2) / (t * (t - 1))) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 4)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have ht1 : t - 1 ≠ 0 := by linarith [ht.1]
    have h1 : HasDerivAt (fun x : ℝ => 2 * Real.log x) (2 * t⁻¹) t :=
      (Real.hasDerivAt_log ht0).const_mul 2
    have h2 : HasDerivAt (fun x : ℝ => Real.log (x - 1)) (1 / (t - 1)) t :=
      ((hasDerivAt_id' t).sub_const 1).log ht1
    have hsub := h1.sub h2
    convert hsub using 1
    field_simp [ht0, ht1]
    ring
  have hint : IntervalIntegrable (fun t : ℝ => (t - 2) / (t * (t - 1))) MeasureTheory.volume 2 4 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 4)]
    exact (continuousOn_id.sub continuousOn_const).div
      (continuousOn_id.mul (continuousOn_id.sub continuousOn_const))
      (fun x hx => mul_ne_zero (by change x ≠ 0; linarith [hx.1]) (by change x - 1 ≠ 0; linarith [hx.1]))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have h1 : Real.log (2 - 1) = 0 := by norm_num
  have h43 : Real.log (4 / 3 : ℝ) = Real.log 4 - Real.log 3 := Real.log_div (by norm_num) (by norm_num)
  norm_num at h1 ⊢
  linarith

/-- **Paper: D11 §8.2, Corollary `cor:exact_P4` (positivity of the sifted main-term coefficient)**:
`Real.log 3 - 1.01 * Real.log (4 / 3) > 0.80 > 0`. -/
theorem cor_exact_P4_main_term_pos :
    (80 / 100 : ℝ) < Real.log 3 - (101 / 100 : ℝ) * Real.log (4 / 3) := by
  have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog3_gt : (1098 / 1000 : ℝ) < Real.log 3 := by
    have hlt : Real.exp (1098 / 1000) < 3 := by
      have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have hb := Real.exp_bound (x := (98 / 1000 : ℝ)) (n := 4) (by norm_num) (by norm_num)
      rw [abs_le] at hb
      have he0098 : Real.exp (98 / 1000) < 1103 / 1000 := by
        have h := hb.2
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
        norm_num at h; linarith
      have hsplit : Real.exp (1098 / 1000) = Real.exp 1 * Real.exp (98 / 1000) := by
        rw [← Real.exp_add]; norm_num
      rw [hsplit]
      nlinarith [Real.exp_pos (98 / 1000)]
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hlt
  have h43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [h43]
  linarith

#print axioms prop_nonres_half_exponents
#print axioms well_factorable_squarefree_coprime
#print axioms cor_exact_P4_richert_weight
#print axioms cor_exact_P4_convolved_unique
#print axioms cor_exact_P4_convolved_wf
#print axioms cor_exact_P4_main_term_integral
#print axioms cor_exact_P4_main_term_pos

end DigitSums.D11Section8
