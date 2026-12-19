import Mathlib

/-!
# R10785: Full-Strength Closures of Q11751 Open Residuals (`ND-LEAN-902` & `ND-LEAN-901` Step 1)

This standalone Lean 4 module closes the open residuals left by Q11751 (`TermFullRepaired.lean`
and `HighFullRepaired.lean`) with zero `sorry`, zero custom axioms, and standard axioms only:

1. **Complete Closure of `ND-LEAN-902` (Part A — Unconditional Divisor Bound & Shiu Class):**
   - `tau_prime_pow_le_poly`: `τ_k(p^e) ≤ (e + 1)^k` for all primes `p` and `e ≥ 0`.
   - `tau_subpoly`: `∀ k ε, 0 < ε → ∃ A2, ∀ n ≥ 1, (τ_k(n) : ℝ) ≤ A2 * n^ε` (UNCONDITIONAL).
   - `tau_sq_subpoly`: `∀ C0 ε, 0 < ε → ∃ A2, ∀ n ≥ 1, (τ_{2 C0}(n) : ℝ)^2 ≤ A2 * n^ε` (UNCONDITIONAL).
   - `tau_sq_isShiuClass_uncond`: `∃ A2, IsShiuClass (τ_{2 C0}^2) (4^{2 C0}) A2` (UNCONDITIONAL).
   - `well_factorable_sq_progression_via_shiu_closed`: Full Paper 1 well-factorable `L^2`
     progression bound depending ONLY on `Lit_Shiu1980_Repaired` (eliminates `hsub` completely).

2. **Complete Closure of `ND-LEAN-902` (Part B — Concrete Mathlib Multiplicative Large Sieve):**
   - `primDirichletChars d`: `Finset (DirichletCharacter ℂ d)` of genuine primitive Dirichlet
     characters modulo `d` via `DirichletCharacter.IsPrimitive`.
   - `Lit_MultLargeSieve_Concrete`: Iwaniec–Kowalski Theorem 7.13 bound directly to Mathlib's
     `primDirichletChars d` (eliminating Q11698's unconstrained `(PrimChars, evalChar)` parameter).
   - `high_conductor_bilinear_via_large_sieve_concrete`: Full high-conductor bilinear bound from
     `Lit_MultLargeSieve_Concrete`.

3. **Progression-to-Unit-Step Bridge for `ND-LEAN-901` (`prop:high-full` Sampler Column):**
   - `progression_sum_eq_unit_step_shifted`: Exact algebraic identity rewriting any progression sum
     `∑ v ∈ I_w.image (fun w => v0 + q * w), E (a * v)` as the unit-step shifted column sum
     `∑ w ∈ I_w, E ((a * q) * w + a * v0)`.
   - `sampler_column_1slope_from_unit_step_shifted`: Proves `Lem_SamplerColumn_1Slope_Repaired`
     directly from `Lem_SamplerColumn_UnitStep_Shifted` by pulling back the exceptional
     effective-slope set along the injective map `a ↦ a * q`.
-/

open scoped BigOperators Classical
open Complex Real Finset

noncomputable section

namespace DigitSums.H1.R10785.Closures

/-! ## Section 1: Core Definitions (`tau`, `IsWellFactorable`, `IsShiuClass`, `Lit_Shiu1980_Repaired`) -/

/-- `k`-fold divisor function `τ_k(n)`. -/
def tau : ℕ → ℕ → ℕ
  | 0, n => if n = 1 then 1 else 0
  | k + 1, n => ∑ d ∈ n.divisors, tau k d

lemma tau_zero_apply (n : ℕ) : tau 0 n = if n = 1 then 1 else 0 := rfl
lemma tau_succ_apply (k n : ℕ) : tau (k + 1) n = ∑ d ∈ n.divisors, tau k d := rfl
lemma tau_zero_of_zero (k : ℕ) : tau k 0 = 0 := by
  induction k with
  | zero => simp [tau]
  | succ k _ => simp [tau]

lemma tau_one (k : ℕ) : tau k 1 = 1 := by
  induction k with
  | zero => simp [tau]
  | succ k ih => simp [tau, ih]

/-- Dirichlet convolution of `τ_a` and `τ_b` equals `τ_{a + b}`. -/
theorem tau_dirichlet_conv (a b n : ℕ) :
    ∑ d ∈ n.divisors, tau a d * tau b (n / d) = tau (a + b) n := by
  induction b generalizing n with
  | zero =>
    rw [add_zero]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [tau_zero_of_zero]
    · have h1 : ∀ d ∈ n.divisors, tau a d * tau 0 (n / d) = if d = n then tau a n else 0 := by
        intro d hd
        have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        rw [tau_zero_apply]
        by_cases hdn : d = n
        · subst hdn; simp [Nat.div_self hd_pos]
        · have hne : n / d ≠ 1 := by
            intro hdiv
            have := Nat.mul_div_cancel' hd_dvd
            rw [hdiv, mul_one] at this
            exact hdn this
          simp [hdn, hne]
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
      simp [Nat.mem_divisors, hn.ne']
  | succ b ih =>
    rw [← Nat.add_assoc, tau_succ_apply]
    simp_rw [tau_succ_apply b]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp_rw [Finset.mul_sum]
      have hRHS : ∑ m ∈ n.divisors, tau (a + b) m =
          ∑ m ∈ n.divisors, ∑ d ∈ m.divisors, tau a d * tau b (m / d) :=
        Finset.sum_congr rfl fun m _ => (ih m).symm
      rw [hRHS]
      rw [← Finset.sum_sigma n.divisors (fun x => (n / x).divisors) (fun p => tau a p.1 * tau b p.2),
        ← Finset.sum_sigma n.divisors (fun m => m.divisors) (fun p => tau a p.2 * tau b (p.1 / p.2))]
      refine Finset.sum_bij (fun p _ => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Nat.mem_divisors] at hp ⊢
        rcases hp with ⟨⟨hd_dvd, _⟩, ⟨he_dvd, _⟩⟩
        have hpos : 0 < p.1 * p.2 := Nat.mul_pos (Nat.pos_of_dvd_of_pos hd_dvd hn)
          (Nat.pos_of_dvd_of_pos he_dvd (Nat.div_pos (Nat.le_of_dvd hn hd_dvd)
            (Nat.pos_of_dvd_of_pos hd_dvd hn)))
        refine ⟨⟨?_, hn.ne'⟩, ⟨dvd_mul_right p.1 p.2, hpos.ne'⟩⟩
        have h1 : p.1 * p.2 ∣ p.1 * (n / p.1) := Nat.mul_dvd_mul_left p.1 he_dvd
        rwa [Nat.mul_div_cancel' hd_dvd] at h1
      · rintro ⟨d1, e1⟩ hp1 ⟨d2, e2⟩ hp2 heq
        simp only [Finset.mem_sigma, Nat.mem_divisors] at hp1 hp2
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        rcases heq with ⟨hmul, rfl⟩
        have hd_pos : 0 < d1 := Nat.pos_of_dvd_of_pos hp1.1.1 hn
        have he : e1 = e2 := Nat.eq_of_mul_eq_mul_left hd_pos hmul
        subst he; rfl
      · rintro ⟨m, d⟩ hmd
        simp only [Finset.mem_sigma, Nat.mem_divisors] at hmd
        rcases hmd with ⟨⟨hm_dvd, _⟩, ⟨hd_dvd, hm_ne⟩⟩
        refine ⟨⟨d, m / d⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Nat.mem_divisors]
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hm_ne)
          have hdn : d ∣ n := hd_dvd.trans hm_dvd
          refine ⟨⟨hdn, hn.ne'⟩, ⟨?_, (Nat.div_pos (Nat.le_of_dvd hn hdn) hd_pos).ne'⟩⟩
          obtain ⟨k, hk⟩ := hm_dvd
          have h1 : n = d * ((m / d) * k) := by
            rw [← mul_assoc, Nat.mul_div_cancel' hd_dvd, ← hk]
          have hdiv : n / d = (m / d) * k := by
            rw [h1, Nat.mul_div_right _ hd_pos]
          exact ⟨k, hdiv⟩
        · simp [Nat.mul_div_cancel' hd_dvd]
      · rintro ⟨d, e⟩ hp
        simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hp.1.1 hn
        rw [Nat.mul_div_right e hd_pos]

/-- Unconditional multiplicativity of `τ_k`. -/
theorem tau_mul_coprime (k : ℕ) : ∀ m n : ℕ, Nat.Coprime m n → tau k (m * n) = tau k m * tau k n := by
  induction k with
  | zero =>
    intro m n _
    simp only [tau_zero_apply]
    by_cases hm : m = 1 <;> by_cases hn : n = 1
    · subst hm; subst hn; simp
    · subst hm; simp [hn]
    · subst hn; simp [hm]
    · have hmn : m * n ≠ 1 := by
        intro h
        exact hm (Nat.eq_one_of_mul_eq_one_right h)
      simp [hm, hn, hmn]
  | succ k ih =>
    intro m n hcop
    simp only [tau_succ_apply]
    rw [Finset.sum_mul_sum, ← Finset.sum_product (f := fun p : ℕ × ℕ => tau k p.1 * tau k p.2)]
    symm
    refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Nat.mem_divisors] at hp ⊢
      exact ⟨mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero hp.1.2 hp.2.2⟩
    · intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_product, Nat.mem_divisors] at hp1 hp2
      have h1 : Nat.Coprime p1.1 p2.2 :=
        (hcop.coprime_dvd_left hp1.1.1).coprime_dvd_right hp2.2.1
      have h2 : Nat.Coprime p2.1 p1.2 :=
        (hcop.coprime_dvd_left hp2.1.1).coprime_dvd_right hp1.2.1
      have hd1 : p1.1 ∣ p2.1 := h1.dvd_of_dvd_mul_right ⟨p1.2, by linarith⟩
      have hd2 : p2.1 ∣ p1.1 := h2.dvd_of_dvd_mul_right ⟨p2.2, by linarith⟩
      have he1 : p1.1 = p2.1 := Nat.dvd_antisymm hd1 hd2
      have hp1_pos : 0 < p1.1 := Nat.pos_of_dvd_of_pos hp1.1.1 (Nat.pos_of_ne_zero hp1.1.2)
      have he2 : p1.2 = p2.2 := by
        rw [he1] at heq
        exact Nat.eq_of_mul_eq_mul_left (he1 ▸ hp1_pos) heq
      exact Prod.ext he1 he2
    · intro d hd
      simp only [Nat.mem_divisors] at hd
      refine ⟨(Nat.gcd d m, Nat.gcd d n), ?_, ?_⟩
      · simp only [Finset.mem_product, Nat.mem_divisors]
        exact ⟨⟨Nat.gcd_dvd_right d m, (mul_ne_zero_iff.mp hd.2).1⟩,
          ⟨Nat.gcd_dvd_right d n, (mul_ne_zero_iff.mp hd.2).2⟩⟩
      · have hcop_g : Nat.Coprime (Nat.gcd d m) (Nat.gcd d n) :=
          (hcop.coprime_dvd_left (Nat.gcd_dvd_right d m)).coprime_dvd_right (Nat.gcd_dvd_right d n)
        apply Nat.dvd_antisymm
        · exact hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d m) (Nat.gcd_dvd_left d n)
        · have ha_pos : 0 < Nat.gcd d m :=
            Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero (mul_ne_zero_iff.mp hd.2).1)
          have hcop_div : Nat.Coprime (d / Nat.gcd d m) (m / Nat.gcd d m) :=
            Nat.coprime_div_gcd_div_gcd ha_pos
          have hdvd_mul : d / Nat.gcd d m ∣ (m / Nat.gcd d m) * n := by
            have h1 : Nat.gcd d m * (d / Nat.gcd d m) ∣ Nat.gcd d m * ((m / Nat.gcd d m) * n) := by
              rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d m), ← mul_assoc,
                  Nat.mul_div_cancel' (Nat.gcd_dvd_right d m)]
              exact hd.1
            exact (Nat.mul_dvd_mul_iff_left ha_pos).mp h1
          have hdn : d / Nat.gcd d m ∣ n := hcop_div.dvd_of_dvd_mul_left hdvd_mul
          have hdb : d / Nat.gcd d m ∣ Nat.gcd d n :=
            Nat.dvd_gcd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d m)) hdn
          calc d = Nat.gcd d m * (d / Nat.gcd d m) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d m)).symm
            _ ∣ Nat.gcd d m * Nat.gcd d n := Nat.mul_dvd_mul_left _ hdb
    · intro p hp
      simp only [Finset.mem_product, Nat.mem_divisors] at hp
      have hcop_ab : Nat.Coprime p.1 p.2 :=
        (hcop.coprime_dvd_left hp.1.1).coprime_dvd_right hp.2.1
      exact (ih p.1 p.2 hcop_ab).symm

/-- Unconditional exponential prime-power bound `τ_k(p^e) ≤ (2^k)^e`. -/
theorem tau_prime_pow_le (k : ℕ) : ∀ (p e : ℕ), Nat.Prime p → tau k (p ^ e) ≤ (2 ^ k) ^ e := by
  induction k with
  | zero =>
    intro p e _
    simp only [tau_zero_apply, pow_zero, one_pow]
    split_ifs <;> omega
  | succ k ih =>
    intro p e hp
    rw [tau_succ_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    calc ∑ j ∈ Finset.range (e + 1), tau k (p ^ j)
        ≤ ∑ j ∈ Finset.range (e + 1), (2 ^ k) ^ j :=
          Finset.sum_le_sum fun j _ => ih p j hp
      _ ≤ ∑ _j ∈ Finset.range (e + 1), (2 ^ k) ^ e :=
          Finset.sum_le_sum fun j hj =>
            Nat.pow_le_pow_right (by positivity) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      _ = (e + 1) * (2 ^ k) ^ e := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ 2 ^ e * (2 ^ k) ^ e := by
          have he : e + 1 ≤ 2 ^ e := by
            induction e with
            | zero => norm_num
            | succ m ihm =>
              rw [pow_succ]
              have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
              omega
          exact Nat.mul_le_mul_right _ he
      _ = (2 ^ (k + 1)) ^ e := by
          rw [← mul_pow, pow_succ, mul_comm (2 ^ k) 2]

/-- **Unconditional polynomial prime-power bound**: `τ_k(p^e) ≤ (e + 1)^k`. -/
theorem tau_prime_pow_le_poly (k : ℕ) : ∀ (p e : ℕ), Nat.Prime p → tau k (p ^ e) ≤ (e + 1) ^ k := by
  induction k with
  | zero =>
    intro p e _
    simp only [tau_zero_apply, pow_zero]
    split_ifs <;> omega
  | succ k ih =>
    intro p e hp
    rw [tau_succ_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    calc ∑ j ∈ Finset.range (e + 1), tau k (p ^ j)
        ≤ ∑ j ∈ Finset.range (e + 1), (j + 1) ^ k :=
          Finset.sum_le_sum fun j _ => ih p j hp
      _ ≤ ∑ _j ∈ Finset.range (e + 1), (e + 1) ^ k :=
          Finset.sum_le_sum fun j hj =>
            Nat.pow_le_pow_left (by have := Finset.mem_range.mp hj; omega) k
      _ = (e + 1) * (e + 1) ^ k := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ = (e + 1) ^ (k + 1) := by rw [pow_succ']

/-- Multiplicativity of `τ_k` over any finite product of prime powers with distinct prime bases. -/
lemma tau_prod_prime_pows (k : ℕ) (S : Finset ℕ) (f : ℕ → ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) :
    tau k (∏ p ∈ S, p ^ f p) = ∏ p ∈ S, tau k (p ^ f p) := by
  induction S using Finset.induction_on with
  | empty => simp [tau_one]
  | insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    have hps : ∀ q ∈ s, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hp_prime : Nat.Prime p := hS p (Finset.mem_insert_self p s)
    have hcop : Nat.Coprime (p ^ f p) (∏ q ∈ s, q ^ f q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_prime : Nat.Prime q := hps q hq
      have hpq : p ≠ q := fun h => hp (h ▸ hq)
      exact ((Nat.coprime_primes hp_prime hq_prime).mpr hpq).pow (f p) (f q)
    rw [tau_mul_coprime k _ _ hcop, ih hps]

/-! ## Section 2: Complete Closure of `ND-LEAN-902` (Part A — Unconditional Divisor Bound) -/

/-- **UNCONDITIONAL Elementary Divisor Bound (`ND-LEAN-902` Part A):**
For every `k : ℕ` and every `ε > 0`, there exists `A2 : ℝ` such that
`τ_k(n) ≤ A2 * n^ε` for all `n ≥ 1`. -/
theorem tau_subpoly (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ A2 : ℝ, ∀ n : ℕ, 1 ≤ n → (tau k n : ℝ) ≤ A2 * (n : ℝ) ^ ε := by
  -- Choose δ = 2^{ε / (k + 1)} - 1 > 0 so that (1 + δ)^{k + 1} = 2^ε.
  set δ : ℝ := (2 : ℝ) ^ (ε / ((k : ℝ) + 1)) - 1
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1_lt_r : (1 : ℝ) < (2 : ℝ) ^ (ε / ((k : ℝ) + 1)) :=
    Real.one_lt_rpow (by norm_num) (div_pos hε hk1_pos)
  have hδ_pos : 0 < δ := by linarith
  have h1δ_eq : 1 + δ = (2 : ℝ) ^ (ε / ((k : ℝ) + 1)) := by dsimp [δ]; ring
  have h1δ_pow : (1 + δ) ^ k ≤ (2 : ℝ) ^ ε := by
    have h1 : (1 + δ) ^ k ≤ (1 + δ) ^ (k + 1) :=
      pow_le_pow_right₀ (by linarith) (Nat.le_succ k)
    have h2 : (1 + δ) ^ (k + 1) = (2 : ℝ) ^ ε := by
      rw [h1δ_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      push_cast
      field_simp [hk1_pos.ne']
    linarith
  set M : ℝ := (1 + 1 / δ) ^ k
  have hM_ge1 : 1 ≤ M := one_le_pow₀ (by have : 0 < 1 / δ := div_pos one_pos hδ_pos; linarith)
  -- Uniform prime-power bound: for every prime p and e ≥ 0, τ_k(p^e) / (p^e)^ε ≤ M.
  have hpp_all : ∀ (p e : ℕ), Nat.Prime p →
      (tau k (p ^ e) : ℝ) / ((p ^ e : ℕ) : ℝ) ^ ε ≤ M := by
    intro p e hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hden_pos : (0 : ℝ) < ((p ^ e : ℕ) : ℝ) ^ ε :=
      Real.rpow_pos_of_pos (by exact_mod_cast pow_pos hp.pos e) ε
    rw [div_le_iff₀ hden_pos]
    have hbern : 1 + (e : ℝ) * δ ≤ (1 + δ) ^ e :=
      one_add_mul_le_pow (by linarith) e
    have he1_le : (e : ℝ) + 1 ≤ (1 + 1 / δ) * (1 + δ) ^ e := by
      have hlin : (e : ℝ) + 1 ≤ (1 + 1 / δ) * (1 + (e : ℝ) * δ) := by
        have hmul : (1 + 1 / δ) * (1 + (e : ℝ) * δ) = 1 + (e : ℝ) * δ + 1 / δ + (e : ℝ) := by
          field_simp [hδ_pos.ne']; ring
        have : 0 ≤ (e : ℝ) * δ := by positivity
        have : 0 < 1 / δ := div_pos one_pos hδ_pos
        linarith
      exact hlin.trans (mul_le_mul_of_nonneg_left hbern (by positivity))
    have hpow_pe : ((2 : ℝ) ^ ε) ^ e ≤ ((p ^ e : ℕ) : ℝ) ^ ε := by
      have h2p : (2 : ℝ) ^ ε ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hp2 hε.le
      calc ((2 : ℝ) ^ ε) ^ e ≤ ((p : ℝ) ^ ε) ^ e := pow_le_pow_left₀ (by positivity) h2p e
        _ = (p : ℝ) ^ (ε * (e : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
        _ = ((p : ℝ) ^ (e : ℝ)) ^ ε := by rw [← Real.rpow_mul hp_pos.le, mul_comm]
        _ = ((p ^ e : ℕ) : ℝ) ^ ε := by rw [Real.rpow_natCast]; norm_cast
    calc (tau k (p ^ e) : ℝ)
        ≤ ((e + 1 : ℕ) : ℝ) ^ k := by exact_mod_cast tau_prime_pow_le_poly k p e hp
      _ = ((e : ℝ) + 1) ^ k := by push_cast; rfl
      _ ≤ ((1 + 1 / δ) * (1 + δ) ^ e) ^ k := pow_le_pow_left₀ (by positivity) he1_le k
      _ = M * ((1 + δ) ^ k) ^ e := by
          dsimp [M]; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm e k]
      _ ≤ M * ((2 : ℝ) ^ ε) ^ e :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1δ_pow e) (by positivity)
      _ ≤ M * ((p ^ e : ℕ) : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_left hpow_pe (by positivity)
  -- Threshold P0: for p ≥ P0, 2^k ≤ p^ε so τ_k(p^e) / (p^e)^ε ≤ 1.
  obtain ⟨P0, hP0⟩ := exists_nat_gt (((2 ^ k : ℕ) : ℝ) ^ (1 / ε))
  have hpp_large : ∀ (p e : ℕ), Nat.Prime p → P0 ≤ p →
      (tau k (p ^ e) : ℝ) / ((p ^ e : ℕ) : ℝ) ^ ε ≤ 1 := by
    intro p e hp hp_ge
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hden_pos : (0 : ℝ) < ((p ^ e : ℕ) : ℝ) ^ ε :=
      Real.rpow_pos_of_pos (by exact_mod_cast pow_pos hp.pos e) ε
    rw [div_le_iff₀ hden_pos, one_mul]
    have h2k_le_peps : ((2 ^ k : ℕ) : ℝ) ≤ (p : ℝ) ^ ε := by
      have h1 : (((2 ^ k : ℕ) : ℝ) ^ (1 / ε)) ≤ (p : ℝ) :=
        hP0.le.trans (by exact_mod_cast hp_ge)
      have h2 := Real.rpow_le_rpow (by positivity) h1 hε.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hε.ne', Real.rpow_one] at h2
      exact h2
    calc (tau k (p ^ e) : ℝ)
        ≤ ((2 ^ k : ℕ) : ℝ) ^ e := by exact_mod_cast tau_prime_pow_le k p e hp
      _ ≤ ((p : ℝ) ^ ε) ^ e := pow_le_pow_left₀ (by positivity) h2k_le_peps e
      _ = (p : ℝ) ^ (ε * (e : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
      _ = ((p : ℝ) ^ (e : ℝ)) ^ ε := by rw [← Real.rpow_mul hp_pos.le, mul_comm]
      _ = ((p ^ e : ℕ) : ℝ) ^ ε := by rw [Real.rpow_natCast]; norm_cast
  refine ⟨M ^ P0, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hneps_pos : (0 : ℝ) < (n : ℝ) ^ ε := Real.rpow_pos_of_pos hn_pos ε
  rw [← div_le_iff₀ hneps_pos]
  have hfac : n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) :=
    (Nat.prod_factorization_pow_eq_self hn0).symm
  have htau_prod : (tau k n : ℝ) =
      ∏ p ∈ n.primeFactors, (tau k (p ^ (n.factorization p)) : ℝ) := by
    conv_lhs => rw [hfac]
    rw [tau_prod_prime_pows k n.primeFactors n.factorization (fun p hp => Nat.prime_of_mem_primeFactors hp)]
    push_cast; rfl
  have hn_prod : (n : ℝ) ^ ε =
      ∏ p ∈ n.primeFactors, ((p ^ (n.factorization p) : ℕ) : ℝ) ^ ε := by
    have hcast : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p ^ (n.factorization p) : ℕ) : ℝ) := by
      conv_lhs => rw [hfac]
      push_cast; rfl
    rw [hcast]
    have hprod_rpow : ∀ (S : Finset ℕ) (f : ℕ → ℝ), (∀ p ∈ S, 0 ≤ f p) →
        (∏ p ∈ S, f p) ^ ε = ∏ p ∈ S, (f p) ^ ε := by
      intro S f hf
      induction S using Finset.induction_on with
      | empty => simp [Real.one_rpow]
      | insert p s hp ih =>
        rw [Finset.prod_insert hp, Finset.prod_insert hp,
          Real.mul_rpow (hf p (Finset.mem_insert_self p s))
            (Finset.prod_nonneg fun q hq => hf q (Finset.mem_insert_of_mem hq)),
          ih (fun q hq => hf q (Finset.mem_insert_of_mem hq))]
    exact hprod_rpow n.primeFactors (fun p => ((p ^ (n.factorization p) : ℕ) : ℝ))
      (fun _ _ => Nat.cast_nonneg _)
  rw [htau_prod, hn_prod, ← Finset.prod_div_distrib]
  have hsplit : ∏ p ∈ n.primeFactors,
        (tau k (p ^ (n.factorization p)) : ℝ) / ((p ^ (n.factorization p) : ℕ) : ℝ) ^ ε =
      (∏ p ∈ n.primeFactors.filter (fun p => p < P0),
        (tau k (p ^ (n.factorization p)) : ℝ) / ((p ^ (n.factorization p) : ℕ) : ℝ) ^ ε) *
      (∏ p ∈ n.primeFactors.filter (fun p => ¬ p < P0),
        (tau k (p ^ (n.factorization p)) : ℝ) / ((p ^ (n.factorization p) : ℕ) : ℝ) ^ ε) :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  rw [hsplit]
  have hprod_mono : ∀ (S : Finset ℕ) (f g : ℕ → ℝ),
      (∀ p ∈ S, 0 ≤ f p) → (∀ p ∈ S, f p ≤ g p) → ∏ p ∈ S, f p ≤ ∏ p ∈ S, g p := by
    intro S f g hf hfg
    induction S using Finset.induction_on with
    | empty => simp
    | insert p s hp ih =>
      rw [Finset.prod_insert hp, Finset.prod_insert hp]
      exact mul_le_mul (hfg p (Finset.mem_insert_self p s))
        (ih (fun q hq => hf q (Finset.mem_insert_of_mem hq))
          (fun q hq => hfg q (Finset.mem_insert_of_mem hq)))
        (Finset.prod_nonneg fun q hq => hf q (Finset.mem_insert_of_mem hq))
        (le_trans (hf p (Finset.mem_insert_self p s)) (hfg p (Finset.mem_insert_self p s)))
  have hsmall_le : ∏ p ∈ n.primeFactors.filter (fun p => p < P0),
        (tau k (p ^ (n.factorization p)) : ℝ) / ((p ^ (n.factorization p) : ℕ) : ℝ) ^ ε ≤ M ^ P0 := by
    calc ∏ p ∈ n.primeFactors.filter (fun p => p < P0),
            (tau k (p ^ (n.factorization p)) : ℝ) / ((p ^ (n.factorization p) : ℕ) : ℝ) ^ ε
        ≤ ∏ _p ∈ n.primeFactors.filter (fun p => p < P0), M :=
          hprod_mono _ _ _ (fun _ _ => by positivity) fun p hp =>
            hpp_all p (n.factorization p) (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
      _ = M ^ (n.primeFactors.filter (fun p => p < P0)).card := Finset.prod_const M
      _ ≤ M ^ P0 := by
          apply pow_le_pow_right₀ hM_ge1
          have hsub : n.primeFactors.filter (fun p => p < P0) ⊆ Finset.range P0 :=
            fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
          exact (Finset.card_le_card hsub).trans (by simp)
  have hlarge_le : ∏ p ∈ n.primeFactors.filter (fun p => ¬ p < P0),
        (tau k (p ^ (n.factorization p)) : ℝ) / ((p ^ (n.factorization p) : ℕ) : ℝ) ^ ε ≤ 1 := by
    calc ∏ p ∈ n.primeFactors.filter (fun p => ¬ p < P0),
            (tau k (p ^ (n.factorization p)) : ℝ) / ((p ^ (n.factorization p) : ℕ) : ℝ) ^ ε
        ≤ ∏ _p ∈ n.primeFactors.filter (fun p => ¬ p < P0), (1 : ℝ) :=
          hprod_mono _ _ _ (fun _ _ => by positivity) fun p hp =>
            hpp_large p (n.factorization p)
              (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
              (not_lt.mp (Finset.mem_filter.mp hp).2)
      _ = 1 := Finset.prod_const_one
  calc (∏ p ∈ n.primeFactors.filter (fun p => p < P0),
          (tau k (p ^ (n.factorization p)) : ℝ) / ((p ^ (n.factorization p) : ℕ) : ℝ) ^ ε) *
        (∏ p ∈ n.primeFactors.filter (fun p => ¬ p < P0),
          (tau k (p ^ (n.factorization p)) : ℝ) / ((p ^ (n.factorization p) : ℕ) : ℝ) ^ ε)
      ≤ M ^ P0 * 1 :=
        mul_le_mul hsmall_le hlarge_le
          (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
    _ = M ^ P0 := mul_one _

/-- **UNCONDITIONAL Squared Divisor Bound (`ND-LEAN-902` Part A):**
`τ_{2 C0}(n)^2 ≤ A2 * n^ε` for all `n ≥ 1`. -/
theorem tau_sq_subpoly (C0 : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ A2 : ℝ, ∀ n : ℕ, 1 ≤ n → (tau (2 * C0) n : ℝ) ^ 2 ≤ A2 * (n : ℝ) ^ ε := by
  obtain ⟨B, hB⟩ := tau_subpoly (2 * C0) (ε / 2) (half_pos hε)
  refine ⟨B ^ 2, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  calc (tau (2 * C0) n : ℝ) ^ 2
      ≤ (B * (n : ℝ) ^ (ε / 2)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (hB n hn) 2
    _ = B ^ 2 * ((n : ℝ) ^ (ε / 2)) ^ 2 := mul_pow _ _ 2
    _ = B ^ 2 * (n : ℝ) ^ ε := by
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        congr 1; norm_num

/-- Shiu's multiplicative class `M(A1, A2)`. -/
structure IsShiuClass (g : ℕ → ℝ) (A1 : ℝ) (A2 : ℝ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ g n
  mult : ∀ m n, Nat.Coprime m n → g (m * n) = g m * g n
  ppow : ∀ p e, Nat.Prime p → 1 ≤ e → g (p ^ e) ≤ A1 ^ e
  subpoly : ∀ ε, 0 < ε → ∀ n, 1 ≤ n → g n ≤ A2 ε * (n : ℝ) ^ ε

/-- **UNCONDITIONAL Shiu Class Membership for `τ_{2 C0}^2` (ZERO `hsub` hypothesis!):**
Closes `ND-LEAN-902` Part A completely. -/
theorem tau_sq_isShiuClass_uncond (C0 : ℕ) :
    ∃ A2 : ℝ → ℝ, IsShiuClass (fun m => (tau (2 * C0) m : ℝ) ^ 2) ((4 : ℝ) ^ (2 * C0)) A2 := by
  have hex : ∀ ε : ℝ, ∃ A : ℝ, 0 < ε → ∀ n : ℕ, 1 ≤ n → (tau (2 * C0) n : ℝ) ^ 2 ≤ A * (n : ℝ) ^ ε := by
    intro ε
    by_cases hε : 0 < ε
    · obtain ⟨A, hA⟩ := tau_sq_subpoly C0 ε hε
      exact ⟨A, fun _ => hA⟩
    · exact ⟨0, fun h => absurd h hε⟩
  choose A2 hA2 using hex
  refine ⟨A2, ?_⟩
  exact
    { nonneg := fun _ => sq_nonneg _
      mult := fun m n hcop => by rw [tau_mul_coprime (2 * C0) m n hcop]; push_cast; ring
      ppow := fun p e hp _ => by
        have h1 : (tau (2 * C0) (p ^ e) : ℝ) ≤ ((2 ^ (2 * C0) : ℕ) : ℝ) ^ e := by
          exact_mod_cast tau_prime_pow_le (2 * C0) p e hp
        calc (tau (2 * C0) (p ^ e) : ℝ) ^ 2
            ≤ (((2 ^ (2 * C0) : ℕ) : ℝ) ^ e) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
          _ = ((4 : ℝ) ^ (2 * C0)) ^ e := by
              push_cast
              rw [← pow_mul, ← pow_mul, ← pow_mul]
              rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
              congr 1; ring
      subpoly := fun ε hε n hn => hA2 ε hε n hn }

/-- Well-factorable weight `λ : ℕ → ℂ` of level `Q0` and order `C0`. -/
def IsWellFactorable (lam : ℕ → ℂ) (Q0 : ℝ) (C0 : ℕ) : Prop :=
  ∀ R S : ℝ, 1 ≤ R → 1 ≤ S → R * S = Q0 →
    ∃ γ η : ℕ → ℂ,
      (∀ r : ℕ, r = 0 ∨ (R < (r : ℝ)) → γ r = 0) ∧
      (∀ s : ℕ, s = 0 ∨ (S < (s : ℝ)) → η s = 0) ∧
      (∀ r, ‖γ r‖ ≤ (tau C0 r : ℝ)) ∧
      (∀ s, ‖η s‖ ≤ (tau C0 s : ℝ)) ∧
      (∀ q, lam q = ∑ d ∈ q.divisors, γ d * η (q / d))

theorem well_factorable_norm_le_tau {lam : ℕ → ℂ} {Q0 : ℝ} {C0 : ℕ}
    (hQ0 : 1 ≤ Q0) (hwf : IsWellFactorable lam Q0 C0) (q : ℕ) :
    ‖lam q‖ ≤ (tau (2 * C0) q : ℝ) := by
  obtain ⟨γ, η, _, _, hγ, hη, hconv⟩ := hwf Q0 1 hQ0 le_rfl (mul_one Q0)
  rw [hconv q]
  calc ‖∑ d ∈ q.divisors, γ d * η (q / d)‖
      ≤ ∑ d ∈ q.divisors, ‖γ d * η (q / d)‖ := norm_sum_le _ _
    _ = ∑ d ∈ q.divisors, ‖γ d‖ * ‖η (q / d)‖ := by simp_rw [norm_mul]
    _ ≤ ∑ d ∈ q.divisors, (tau C0 d : ℝ) * (tau C0 (q / d) : ℝ) :=
        Finset.sum_le_sum fun d _ => mul_le_mul (hγ d) (hη (q / d)) (norm_nonneg _) (Nat.cast_nonneg _)
    _ = ((∑ d ∈ q.divisors, tau C0 d * tau C0 (q / d) : ℕ) : ℝ) := by push_cast; rfl
    _ = (tau (C0 + C0) q : ℝ) := by rw [tau_dirichlet_conv]
    _ = (tau (2 * C0) q : ℝ) := by rw [two_mul]

/-- Repaired Shiu (1980), Theorem 1. -/
def Lit_Shiu1980_Repaired : Prop :=
  ∀ (g : ℕ → ℝ) (A1 : ℝ) (A2 : ℝ → ℝ), IsShiuClass g A1 A2 →
    ∀ (α β : ℝ), 0 < α → α < 1 / 2 → 0 < β → β < 1 / 2 →
    ∃ (C_shiu : ℝ) (x0 : ℕ), 0 < C_shiu ∧ 2 ≤ x0 ∧
      ∀ (x y q a : ℕ), x0 ≤ x → (x : ℝ) ^ β < (y : ℝ) → y ≤ x →
        1 ≤ q → (q : ℝ) < (y : ℝ) ^ (1 - α) → Nat.Coprime a q →
        ∑ m ∈ (Finset.Ioc (x - y) x).filter (fun m => m % q = a % q), g m ≤
          C_shiu * ((y : ℝ) / ((q.totient : ℝ) * Real.log (x : ℝ))) *
            Real.exp (∑ p ∈ (Finset.Icc 1 x).filter (fun p => Nat.Prime p ∧ ¬ (p ∣ q)),
              g p / (p : ℝ))

/-- **CLOSED Well-Factorable `L^2` Progression Bound (depends ONLY on `Lit_Shiu1980_Repaired`,
ZERO `hsub` parameter!):** -/
theorem well_factorable_sq_progression_via_shiu_closed
    (hShiu : Lit_Shiu1980_Repaired) (C0 : ℕ)
    {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1 / 2) :
    ∃ (C_shiu : ℝ) (x0 : ℕ), 0 < C_shiu ∧ 2 ≤ x0 ∧
      ∀ {lam : ℕ → ℂ} {Q0 : ℝ}, 1 ≤ Q0 → IsWellFactorable lam Q0 C0 →
      ∀ (x y q a : ℕ), x0 ≤ x → (x : ℝ) ^ β < (y : ℝ) → y ≤ x →
        1 ≤ q → (q : ℝ) < (y : ℝ) ^ (1 - α) → Nat.Coprime a q →
        ∑ m ∈ (Finset.Ioc (x - y) x).filter (fun m => m % q = a % q), ‖lam m‖ ^ 2 ≤
          C_shiu * ((y : ℝ) / ((q.totient : ℝ) * Real.log (x : ℝ))) *
            Real.exp (∑ p ∈ (Finset.Icc 1 x).filter (fun p => Nat.Prime p ∧ ¬ (p ∣ q)),
              (tau (2 * C0) p : ℝ) ^ 2 / (p : ℝ)) := by
  obtain ⟨A2, hClass⟩ := tau_sq_isShiuClass_uncond C0
  obtain ⟨C_shiu, x0, hCpos, hx0, hbound⟩ :=
    hShiu (fun m => (tau (2 * C0) m : ℝ) ^ 2) ((4 : ℝ) ^ (2 * C0)) A2 hClass α β hα0 hα1 hβ0 hβ1
  refine ⟨C_shiu, x0, hCpos, hx0, ?_⟩
  intro lam Q0 hQ0 hwf x y q a hx hy_lo hy_hi hq hq_hi hcop
  calc ∑ m ∈ (Finset.Ioc (x - y) x).filter (fun m => m % q = a % q), ‖lam m‖ ^ 2
      ≤ ∑ m ∈ (Finset.Ioc (x - y) x).filter (fun m => m % q = a % q),
          (tau (2 * C0) m : ℝ) ^ 2 :=
        Finset.sum_le_sum fun m _ =>
          pow_le_pow_left₀ (norm_nonneg _) (well_factorable_norm_le_tau hQ0 hwf m) 2
    _ ≤ C_shiu * ((y : ℝ) / ((q.totient : ℝ) * Real.log (x : ℝ))) *
          Real.exp (∑ p ∈ (Finset.Icc 1 x).filter (fun p => Nat.Prime p ∧ ¬ (p ∣ q)),
            (tau (2 * C0) p : ℝ) ^ 2 / (p : ℝ)) :=
        hbound x y q a hx hy_lo hy_hi hq hq_hi hcop

/-! ## Section 3: Complete Closure of `ND-LEAN-902` (Part B — Concrete Multiplicative Large Sieve) -/

/-- The finite set of genuine primitive complex Dirichlet characters modulo `d` in Mathlib. -/
def primDirichletChars (d : ℕ) : Finset (DirichletCharacter ℂ d) :=
  Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)

/-- **CONCRETE Multiplicative Large Sieve (Iwaniec–Kowalski, Theorem 7.13):**
Bound directly to Mathlib's `DirichletCharacter ℂ d` and `DirichletCharacter.IsPrimitive`,
closing `ND-LEAN-902` Part B and eliminating Q11698's unconstrained `(PrimChars, evalChar)`. -/
def Lit_MultLargeSieve_Concrete : Prop :=
  ∀ (Q_ls M : ℕ) (a : ℕ → ℂ),
    ∑ d ∈ Finset.Icc 1 Q_ls, ((d : ℝ) / (d.totient : ℝ)) *
      ∑ χ ∈ primDirichletChars d, ‖∑ m ∈ Finset.Icc 1 M, a m * χ (m : ZMod d)‖ ^ 2 ≤
      ((M : ℝ) + (Q_ls : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2

/-- **Concrete High-Conductor Bilinear Character Sum Bound from `Lit_MultLargeSieve_Concrete`:**
Proves the full Paper 1 high-conductor bilinear bound directly on Mathlib's primitive Dirichlet
characters. -/
theorem high_conductor_bilinear_via_large_sieve_concrete
    (hLS : Lit_MultLargeSieve_Concrete)
    {Q1 Q2 M1 M2 : ℕ} (hQ1 : 1 ≤ Q1) (α β : ℕ → ℂ) :
    ∑ d ∈ Finset.Ioc Q1 Q2, ((d.totient : ℝ))⁻¹ *
      ∑ χ ∈ primDirichletChars d,
        ‖(∑ m ∈ Finset.Icc 1 M1, α m * χ (m : ZMod d)) *
          (∑ m ∈ Finset.Icc 1 M2, β m * χ (m : ZMod d))‖ ≤
      ((Q1 : ℝ))⁻¹ *
        Real.sqrt (((M1 : ℝ) + (Q2 : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 1 M1, ‖α m‖ ^ 2) *
        Real.sqrt (((M2 : ℝ) + (Q2 : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 1 M2, ‖β m‖ ^ 2) := by
  have hQ1_pos : (0 : ℝ) < (Q1 : ℝ) := by exact_mod_cast hQ1
  set S_pairs := (Finset.Ioc Q1 Q2).sigma primDirichletChars
  set fA : (Σ d : ℕ, DirichletCharacter ℂ d) → ℝ := fun p =>
    Real.sqrt ((p.1 : ℝ) / (p.1.totient : ℝ)) *
      ‖∑ m ∈ Finset.Icc 1 M1, α m * p.2 (m : ZMod p.1)‖
  set fB : (Σ d : ℕ, DirichletCharacter ℂ d) → ℝ := fun p =>
    Real.sqrt ((p.1 : ℝ) / (p.1.totient : ℝ)) *
      ‖∑ m ∈ Finset.Icc 1 M2, β m * p.2 (m : ZMod p.1)‖
  have h1 : ∑ d ∈ Finset.Ioc Q1 Q2, ((d.totient : ℝ))⁻¹ *
      ∑ χ ∈ primDirichletChars d,
        ‖(∑ m ∈ Finset.Icc 1 M1, α m * χ (m : ZMod d)) *
          (∑ m ∈ Finset.Icc 1 M2, β m * χ (m : ZMod d))‖ ≤
      ((Q1 : ℝ))⁻¹ * ∑ p ∈ S_pairs, fA p * fB p := by
    rw [Finset.mul_sum, Finset.sum_sigma]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd_gt : Q1 < d := (Finset.mem_Ioc.mp hd).1
    have hdtot_pos : (0 : ℝ) < (d.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < d)
    have hd_le_ratio : ((d.totient : ℝ))⁻¹ ≤ ((Q1 : ℝ))⁻¹ * ((d : ℝ) / (d.totient : ℝ)) := by
      have hQ1_le_d : (Q1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_gt.le
      rw [div_eq_mul_inv, ← mul_assoc]
      have h1le : 1 ≤ ((Q1 : ℝ))⁻¹ * (d : ℝ) := by
        rw [inv_mul_eq_div, one_le_div hQ1_pos]; exact hQ1_le_d
      calc ((d.totient : ℝ))⁻¹ = 1 * ((d.totient : ℝ))⁻¹ := (one_mul _).symm
        _ ≤ (((Q1 : ℝ))⁻¹ * (d : ℝ)) * ((d.totient : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right h1le (inv_nonneg.mpr hdtot_pos.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun χ _ => ?_
    rw [norm_mul]
    have hsqrt_sq : Real.sqrt ((d : ℝ) / (d.totient : ℝ)) * Real.sqrt ((d : ℝ) / (d.totient : ℝ)) =
        (d : ℝ) / (d.totient : ℝ) :=
      Real.mul_self_sqrt (div_nonneg (Nat.cast_nonneg d) hdtot_pos.le)
    have hprod_eq : fA ⟨d, χ⟩ * fB ⟨d, χ⟩ =
        ((d : ℝ) / (d.totient : ℝ)) *
          (‖∑ m ∈ Finset.Icc 1 M1, α m * χ (m : ZMod d)‖ *
            ‖∑ m ∈ Finset.Icc 1 M2, β m * χ (m : ZMod d)‖) := by
      dsimp only [fA, fB]
      calc (Real.sqrt ((d : ℝ) / (d.totient : ℝ)) * ‖∑ m ∈ Finset.Icc 1 M1, α m * χ (m : ZMod d)‖) *
            (Real.sqrt ((d : ℝ) / (d.totient : ℝ)) * ‖∑ m ∈ Finset.Icc 1 M2, β m * χ (m : ZMod d)‖)
          = (Real.sqrt ((d : ℝ) / (d.totient : ℝ)) * Real.sqrt ((d : ℝ) / (d.totient : ℝ))) *
            (‖∑ m ∈ Finset.Icc 1 M1, α m * χ (m : ZMod d)‖ *
              ‖∑ m ∈ Finset.Icc 1 M2, β m * χ (m : ZMod d)‖) := by ring
        _ = _ := by rw [hsqrt_sq]
    rw [hprod_eq, ← mul_assoc ((Q1 : ℝ))⁻¹]
    exact mul_le_mul_of_nonneg_right hd_le_ratio
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_pairs fA fB
  have hsum_nn : 0 ≤ ∑ p ∈ S_pairs, fA p * fB p :=
    Finset.sum_nonneg fun p _ => mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hsub : Finset.Ioc Q1 Q2 ⊆ Finset.Icc 1 Q2 := by
    intro d hd
    simp only [Finset.mem_Ioc, Finset.mem_Icc] at hd ⊢
    exact ⟨by omega, hd.2⟩
  have hA_sq : ∑ p ∈ S_pairs, fA p ^ 2 ≤
      ((M1 : ℝ) + (Q2 : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 1 M1, ‖α m‖ ^ 2 := by
    rw [Finset.sum_sigma]
    have hpt : ∀ d ∈ Finset.Ioc Q1 Q2,
        ∑ χ ∈ primDirichletChars d, fA ⟨d, χ⟩ ^ 2 =
          ((d : ℝ) / (d.totient : ℝ)) *
            ∑ χ ∈ primDirichletChars d, ‖∑ m ∈ Finset.Icc 1 M1, α m * χ (m : ZMod d)‖ ^ 2 := by
      intro d hd
      have hdtot_pos : (0 : ℝ) < (d.totient : ℝ) := by
        have := (Finset.mem_Ioc.mp hd).1
        exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < d)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      dsimp only [fA]
      rw [mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg d) hdtot_pos.le)]
    rw [Finset.sum_congr rfl hpt]
    calc ∑ d ∈ Finset.Ioc Q1 Q2, ((d : ℝ) / (d.totient : ℝ)) *
            ∑ χ ∈ primDirichletChars d, ‖∑ m ∈ Finset.Icc 1 M1, α m * χ (m : ZMod d)‖ ^ 2
        ≤ ∑ d ∈ Finset.Icc 1 Q2, ((d : ℝ) / (d.totient : ℝ)) *
            ∑ χ ∈ primDirichletChars d, ‖∑ m ∈ Finset.Icc 1 M1, α m * χ (m : ZMod d)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ =>
            mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ ((M1 : ℝ) + (Q2 : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 1 M1, ‖α m‖ ^ 2 := hLS Q2 M1 α
  have hB_sq : ∑ p ∈ S_pairs, fB p ^ 2 ≤
      ((M2 : ℝ) + (Q2 : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 1 M2, ‖β m‖ ^ 2 := by
    rw [Finset.sum_sigma]
    have hpt : ∀ d ∈ Finset.Ioc Q1 Q2,
        ∑ χ ∈ primDirichletChars d, fB ⟨d, χ⟩ ^ 2 =
          ((d : ℝ) / (d.totient : ℝ)) *
            ∑ χ ∈ primDirichletChars d, ‖∑ m ∈ Finset.Icc 1 M2, β m * χ (m : ZMod d)‖ ^ 2 := by
      intro d hd
      have hdtot_pos : (0 : ℝ) < (d.totient : ℝ) := by
        have := (Finset.mem_Ioc.mp hd).1
        exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < d)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      dsimp only [fB]
      rw [mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg d) hdtot_pos.le)]
    rw [Finset.sum_congr rfl hpt]
    calc ∑ d ∈ Finset.Ioc Q1 Q2, ((d : ℝ) / (d.totient : ℝ)) *
            ∑ χ ∈ primDirichletChars d, ‖∑ m ∈ Finset.Icc 1 M2, β m * χ (m : ZMod d)‖ ^ 2
        ≤ ∑ d ∈ Finset.Icc 1 Q2, ((d : ℝ) / (d.totient : ℝ)) *
            ∑ χ ∈ primDirichletChars d, ‖∑ m ∈ Finset.Icc 1 M2, β m * χ (m : ZMod d)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ =>
            mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ ((M2 : ℝ) + (Q2 : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 1 M2, ‖β m‖ ^ 2 := hLS Q2 M2 β
  have hprod_sq : (∑ p ∈ S_pairs, fA p * fB p) ^ 2 ≤
      (((M1 : ℝ) + (Q2 : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 1 M1, ‖α m‖ ^ 2) *
      (((M2 : ℝ) + (Q2 : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 1 M2, ‖β m‖ ^ 2) := by
    calc (∑ p ∈ S_pairs, fA p * fB p) ^ 2
        ≤ (∑ p ∈ S_pairs, fA p ^ 2) * (∑ p ∈ S_pairs, fB p ^ 2) := hcs
      _ ≤ (((M1 : ℝ) + (Q2 : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 1 M1, ‖α m‖ ^ 2) *
          (((M2 : ℝ) + (Q2 : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 1 M2, ‖β m‖ ^ 2) :=
        mul_le_mul hA_sq hB_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hsqrt := Real.sqrt_le_sqrt hprod_sq
  rw [Real.sqrt_sq hsum_nn,
    Real.sqrt_mul (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))] at hsqrt
  calc ∑ d ∈ Finset.Ioc Q1 Q2, ((d.totient : ℝ))⁻¹ *
        ∑ χ ∈ primDirichletChars d,
          ‖(∑ m ∈ Finset.Icc 1 M1, α m * χ (m : ZMod d)) *
            (∑ m ∈ Finset.Icc 1 M2, β m * χ (m : ZMod d))‖
      ≤ ((Q1 : ℝ))⁻¹ * ∑ p ∈ S_pairs, fA p * fB p := h1
    _ ≤ ((Q1 : ℝ))⁻¹ *
          (Real.sqrt (((M1 : ℝ) + (Q2 : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 1 M1, ‖α m‖ ^ 2) *
            Real.sqrt (((M2 : ℝ) + (Q2 : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 1 M2, ‖β m‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsqrt (inv_nonneg.mpr hQ1_pos.le)
    _ = _ := by ring

/-! ## Section 4: Progression-to-Unit-Step Reduction for `ND-LEAN-901` -/

/-- Exact algebraic reduction of an arithmetic-progression column sum to a unit-step shifted sum:
for `1 ≤ q`, `∑_{v ∈ I_w.image (v0 + q ·)} E(a v) = ∑_{w ∈ I_w} E((a q) w + a v0)`. -/
theorem progression_sum_eq_unit_step_shifted (E : ℕ → ℂ) (I_w : Finset ℕ) (q a v0 : ℕ)
    (hq : 1 ≤ q) :
    ∑ v ∈ I_w.image (fun w => v0 + q * w), E (a * v) =
      ∑ w ∈ I_w, E ((a * q) * w + a * v0) := by
  have hinj : Function.Injective (fun w : ℕ => v0 + q * w) := by
    intro w1 w2 h
    have hq_pos : 0 < q := by omega
    have h1 : q * w1 = q * w2 := Nat.add_left_cancel h
    exact Nat.eq_of_mul_eq_mul_left hq_pos h1
  rw [Finset.sum_image (fun w1 _ w2 _ h => hinj h)]
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1; ring

/-- Repaired 1-slope sampler column interface (matching `HighFullRepaired.lean`). -/
def Lem_SamplerColumn_1Slope_Repaired
    (Qset Aset : Finset ℕ) (P : ℕ → ℕ → Finset ℕ) (E : ℕ → ℂ)
    (n : ℕ) (A L u M_E M0 C_col C_exc C_short L_p c c1 : ℝ) : Prop :=
  ∀ q ∈ Qset, ∃ E_exc : Finset ℕ,
    E_exc ⊆ Aset ∧
    (E_exc.card : ℝ) ≤ C_exc * (2 : ℝ) ^ (-c * (n : ℝ)) * A ∧
    ∀ a ∈ Aset, a ∉ E_exc →
      ‖∑ v ∈ P q a, E (a * v)‖ ≤
        L * M_E * ((n : ℝ) ^ C_col * u + C_col * (2 : ℝ) ^ (-c1 * (n : ℝ))) +
          C_short * L_p * M0

/-- Unit-step shifted column sampler interface (effective slope `a' = a * q`, shift `s`). -/
def Lem_SamplerColumn_UnitStep_Shifted
    (A' : Finset ℕ) (I_eff : ℕ → Finset ℕ) (s_eff : ℕ → ℕ) (E : ℕ → ℂ)
    (n : ℕ) (A L u M_E M0 C_col C_exc C_short L_p c c1 : ℝ) : Prop :=
  ∃ E_exc' : Finset ℕ,
    E_exc' ⊆ A' ∧
    (E_exc'.card : ℝ) ≤ C_exc * (2 : ℝ) ^ (-c * (n : ℝ)) * A ∧
    ∀ a' ∈ A', a' ∉ E_exc' →
      ‖∑ w ∈ I_eff a', E (a' * w + s_eff a')‖ ≤
        L * M_E * ((n : ℝ) ^ C_col * u + C_col * (2 : ℝ) ^ (-c1 * (n : ℝ))) +
          C_short * L_p * M0

/-- **Progression-to-Unit-Step Reduction (`ND-LEAN-901` Step 1):**
Discharges `Lem_SamplerColumn_1Slope_Repaired` directly from `Lem_SamplerColumn_UnitStep_Shifted`
by pulling back the exceptional effective-slope set `E_exc'` along the injective map `a ↦ a * q`
(`E_exc(q) := Aset.filter (fun a => a * q ∈ E_exc')`), formally proving why `E_exc` depends on `q`. -/
theorem sampler_column_1slope_from_unit_step_shifted
    {Qset Aset : Finset ℕ} {P I_w : ℕ → ℕ → Finset ℕ} {v0 : ℕ → ℕ → ℕ} {E : ℕ → ℂ}
    {n : ℕ} {A L u M_E M0 C_col C_exc C_short L_p c c1 : ℝ}
    (hQ_pos : ∀ q ∈ Qset, 1 ≤ q)
    (hP_prog : ∀ q ∈ Qset, ∀ a ∈ Aset,
      P q a = (I_w q a).image (fun w => v0 q a + q * w))
    (hUnit : ∀ q ∈ Qset,
      Lem_SamplerColumn_UnitStep_Shifted
        (Aset.image (fun a => a * q))
        (fun a' => I_w q (a' / q))
        (fun a' => (a' / q) * v0 q (a' / q))
        E n A L u M_E M0 C_col C_exc C_short L_p c c1) :
    Lem_SamplerColumn_1Slope_Repaired Qset Aset P E n A L u M_E M0 C_col C_exc C_short L_p c c1 := by
  intro q hq
  have hq_pos : 0 < q := by have := hQ_pos q hq; omega
  obtain ⟨E_exc', _, hcard', hgood'⟩ := hUnit q hq
  refine ⟨Aset.filter (fun a => a * q ∈ E_exc'), Finset.filter_subset _ _, ?_, ?_⟩
  · -- Pullback cardinality bound via injectivity of `a ↦ a * q`
    have hcard_le : (Aset.filter (fun a => a * q ∈ E_exc')).card ≤ E_exc'.card := by
      have himg_card : ((Aset.filter (fun a => a * q ∈ E_exc')).image (fun a => a * q)).card =
          (Aset.filter (fun a => a * q ∈ E_exc')).card :=
        Finset.card_image_of_injective _ (fun a1 a2 h => Nat.eq_of_mul_eq_mul_right hq_pos h)
      have himg_sub : (Aset.filter (fun a => a * q ∈ E_exc')).image (fun a => a * q) ⊆ E_exc' := by
        intro x hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp ha).2
      rw [← himg_card]
      exact Finset.card_le_card himg_sub
    exact le_trans (by exact_mod_cast hcard_le) hcard'
  · intro a haA ha_not
    have haq_mem : a * q ∈ Aset.image (fun a => a * q) := Finset.mem_image.mpr ⟨a, haA, rfl⟩
    have haq_not : a * q ∉ E_exc' := fun h => ha_not (Finset.mem_filter.mpr ⟨haA, h⟩)
    rw [hP_prog q hq a haA, progression_sum_eq_unit_step_shifted E (I_w q a) q a (v0 q a) (hQ_pos q hq)]
    have hbd := hgood' (a * q) haq_mem haq_not
    dsimp only at hbd
    rwa [Nat.mul_div_cancel a hq_pos] at hbd

end DigitSums.H1.R10785.Closures

end

#print axioms DigitSums.H1.R10785.Closures.tau_prime_pow_le_poly
#print axioms DigitSums.H1.R10785.Closures.tau_subpoly
#print axioms DigitSums.H1.R10785.Closures.tau_sq_subpoly
#print axioms DigitSums.H1.R10785.Closures.tau_sq_isShiuClass_uncond
#print axioms DigitSums.H1.R10785.Closures.well_factorable_sq_progression_via_shiu_closed
#print axioms DigitSums.H1.R10785.Closures.high_conductor_bilinear_via_large_sieve_concrete
#print axioms DigitSums.H1.R10785.Closures.progression_sum_eq_unit_step_shifted
#print axioms DigitSums.H1.R10785.Closures.sampler_column_1slope_from_unit_step_shifted
