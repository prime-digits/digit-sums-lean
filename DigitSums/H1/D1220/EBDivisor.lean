import Mathlib

/-!
# Paper IIa, Lemma `lem:divisor`: the divisor bound (copy of `DigitSums/DivisorBound.lean` for the EB row; that module is not in the prebuilt oleans)

Paper: `papers/paper-IIa-elementary/two_summands_elementary.tex`, Lemma `lem:divisor`.

`lemma_divisor`: for every `δ > 0` and every `q ≥ 1`,
`τ(q) ≤ C(δ) q^δ` with the paper's constant `C(δ) = (1 + 1/(δ ln 2))^{2^{1/δ}}`.

The proof is the paper's: `τ(q) q^{-δ} = ∏_{p^a ∥ q} (a + 1) p^{-aδ}`; a prime with `p^δ ≥ 2`
contributes at most `(a + 1) 2^{-a} ≤ 1`, and a prime with `p^δ < 2`, of which there are at most
`2^{1/δ}`, at most `1 + 1/(δ ln 2)` (here from `2^{aδ} ≥ 1 + aδ ln 2`, slightly more simply than
the paper's `max_{t ≥ 0} (t + 1) 2^{-tδ} = e^{δ ln 2 - 1}/(δ ln 2)`). The paper states the lemma for
`0 < δ ≤ 1`; it is proved here for every `δ > 0`.
-/

namespace D1220.EB.Div

open Finset

theorem prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha,
      Real.mul_rpow (hf a (mem_insert_self a s))
        (prod_nonneg fun i hi => hf i (mem_insert_of_mem hi)),
      ih fun i hi => hf i (mem_insert_of_mem hi)]

/-- `a + 1 ≤ (1 + 1/(δ ln 2)) 2^{aδ}`. -/
theorem succ_le_B_mul {δ : ℝ} (hδ : 0 < δ) (a : ℕ) :
    (a : ℝ) + 1 ≤ (1 + 1 / (δ * Real.log 2)) * (2 : ℝ) ^ ((a : ℝ) * δ) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c := δ * Real.log 2 with hc
  have hc0 : 0 < c := by positivity
  have hexp : 1 + (a : ℝ) * c ≤ (2 : ℝ) ^ ((a : ℝ) * δ) := by
    rw [Real.rpow_def_of_pos (by norm_num),
      show Real.log 2 * ((a : ℝ) * δ) = (a : ℝ) * δ * Real.log 2 by ring]
    have := Real.add_one_le_exp ((a : ℝ) * δ * Real.log 2)
    rw [hc]; linarith
  have ha : (0 : ℝ) ≤ a := by positivity
  calc (a : ℝ) + 1 ≤ (1 + 1 / c) * (1 + (a : ℝ) * c) := by
        have e : (1 + 1 / c) * (1 + (a : ℝ) * c) = 1 + (a : ℝ) * c + 1 / c + a := by
          field_simp; ring
        rw [e]
        have : 0 ≤ (a : ℝ) * c := by positivity
        have : 0 ≤ 1 / c := by positivity
        linarith
    _ ≤ (1 + 1 / c) * (2 : ℝ) ^ ((a : ℝ) * δ) := by
        apply mul_le_mul_of_nonneg_left hexp; positivity

/-- **Lemma `lem:divisor`**: for every `δ > 0` and every `q ≥ 1`,
`τ(q) ≤ (1 + 1/(δ ln 2))^{2^{1/δ}} q^δ`. -/
theorem lemma_divisor {δ : ℝ} (hδ : 0 < δ) {q : ℕ} (hq : 1 ≤ q) :
    (q.divisors.card : ℝ) ≤
      (1 + 1 / (δ * Real.log 2)) ^ ((2 : ℝ) ^ (1 / δ)) * (q : ℝ) ^ δ := by
  classical
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set B := 1 + 1 / (δ * Real.log 2) with hB
  have hB1 : 1 ≤ B := by
    have : 0 ≤ 1 / (δ * Real.log 2) := by positivity
    linarith
  set P := q.primeFactors
  set a : ℕ → ℕ := fun p => q.factorization p
  have hq0 : q ≠ 0 := by omega
  -- `τ(q) = ∏ (a_p + 1)` and `q^δ = ∏ (p^{a_p})^δ`
  have hτ : (q.divisors.card : ℝ) = ∏ p ∈ P, ((a p : ℝ) + 1) := by
    rw [Nat.card_divisors hq0]; push_cast; rfl
  have hqprod : (q : ℝ) = ∏ p ∈ P, ((p : ℝ) ^ a p) := by
    have h := Nat.prod_factorization_pow_eq_self hq0
    rw [Finsupp.prod] at h
    have : (q : ℝ) = ((∏ p ∈ q.factorization.support, p ^ q.factorization p : ℕ) : ℝ) := by
      rw [h]
    rw [this, Nat.support_factorization]; push_cast; rfl
  have hqδ : (q : ℝ) ^ δ = ∏ p ∈ P, ((p : ℝ) ^ a p) ^ δ := by
    rw [hqprod, prod_rpow_of_nonneg _ _ (fun p _ => by positivity)]
  -- one factor
  set small : ℕ → Prop := fun p => (p : ℝ) ^ δ < 2
  have hfac : ∀ p ∈ P, ((a p : ℝ) + 1) ≤
      (if small p then B else 1) * ((p : ℝ) ^ a p) ^ δ := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    have hpow : ((p : ℝ) ^ a p) ^ δ = ((p : ℝ) ^ δ) ^ a p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm,
        Real.rpow_mul (by positivity), Real.rpow_natCast]
    by_cases hs : small p
    · rw [ite_eq_left hs]
      have h2δ : (2 : ℝ) ^ ((a p : ℝ) * δ) ≤ ((p : ℝ) ^ a p) ^ δ := by
        rw [hpow, mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
        apply pow_le_pow_left₀ (by positivity)
        exact Real.rpow_le_rpow (by norm_num) hpR hδ.le
      calc (a p : ℝ) + 1 ≤ B * (2 : ℝ) ^ ((a p : ℝ) * δ) := succ_le_B_mul hδ (a p)
        _ ≤ B * ((p : ℝ) ^ a p) ^ δ := by gcongr
    · rw [ite_eq_right hs, one_mul, hpow]
      have hge : (2 : ℝ) ≤ (p : ℝ) ^ δ := by simp only [small] at hs; push Not at hs; exact hs
      calc (a p : ℝ) + 1 ≤ 2 ^ a p := by
            have : a p + 1 ≤ 2 ^ a p := Nat.lt_two_pow_self
            exact_mod_cast this
        _ ≤ ((p : ℝ) ^ δ) ^ a p := pow_le_pow_left₀ (by norm_num) hge _
  have hprod : (q.divisors.card : ℝ) ≤
      (∏ p ∈ P, (if small p then B else 1)) * (q : ℝ) ^ δ := by
    rw [hτ, hqδ, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun p _ => by positivity) hfac
  -- at most `2^{1/δ}` small primes
  set X : ℝ := (2 : ℝ) ^ (1 / δ)
  have hX0 : 0 < X := by positivity
  have hsmall_lt : ∀ p : ℕ, small p → (p : ℝ) < X := by
    intro p hp
    simp only [small] at hp
    have h1 : ((p : ℝ) ^ δ) ^ (1 / δ) = p := by
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hδ.ne', Real.rpow_one]
    rw [← h1]
    exact Real.rpow_lt_rpow (by positivity) hp (by positivity)
  have hcount : ((P.filter small).card : ℝ) ≤ X := by
    have hsub : P.filter small ⊆ Ico 2 ⌈X⌉₊ := by
      intro p hp
      simp only [mem_filter] at hp
      simp only [mem_Ico]
      refine ⟨(Nat.prime_of_mem_primeFactors hp.1).two_le, ?_⟩
      exact Nat.lt_ceil.2 (hsmall_lt p hp.2)
    have h1 := card_le_card hsub
    rw [Nat.card_Ico] at h1
    have h2 : (⌈X⌉₊ : ℝ) < X + 1 := Nat.ceil_lt_add_one hX0.le
    rcases Nat.lt_or_ge ⌈X⌉₊ 2 with h | h
    · have : (P.filter small).card = 0 := by omega
      rw [this]; push_cast; exact hX0.le
    · have : ((P.filter small).card : ℝ) ≤ ((⌈X⌉₊ - 2 : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast [h] at this
      linarith
  have hbig : ∏ p ∈ P, (if small p then B else 1) ≤ B ^ X := by
    rw [prod_ite, prod_const_one, mul_one, prod_const, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hB1 hcount
  calc (q.divisors.card : ℝ) ≤ (∏ p ∈ P, (if small p then B else 1)) * (q : ℝ) ^ δ := hprod
    _ ≤ B ^ X * (q : ℝ) ^ δ := by gcongr

end D1220.EB.Div

#print axioms D1220.EB.Div.lemma_divisor
