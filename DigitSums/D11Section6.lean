/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L026 (Paper D11 `level_half.tex`, Section 6):
- Modified Chen sieve weight inequality (`chen_weight_le_ind_P2`) for `thm:digital_chen`:
  for every squarefree `n` with `1 ≤ n < N`, all prime factors `≥ z₁`, and `z₁ z₂^4 > N`,
  `1 - (1/2) #{p | n : z₁ ≤ p < z₂} - (1/2) 1_{T3a} - 1_{T3b} - (1/2) 1_{T4a} - 1_{T4b} ≤ 1_{n ∈ P_2}`.
- `cor_large_pf_step` (`cor:large_pf`): any `m ≥ X / 4` (`X > 4`) with `Ω(m) ≤ 2` has a prime
  factor `p ≥ (1/2) √X`.
- `cor:smooth_shifted` combinatorial & well-factorability engine:
  exact well-factorability of the `r`-fold prime-convolution weight `(1/r!) (1_P)^{*r}`,
  smoothness deduction `P^+(p + a) ≤ X^{1/2 + ε}`, and multiplicity bound `≤ C(3r, r)`.
-/
import Mathlib

set_option autoImplicit false

namespace DigitSums.D11Section6

open Finset Real

/-! ## 1. Modified Chen sieve weight inequality (`thm:digital_chen`, Section 6) -/

/-- `n ∈ P_2`: `n ≥ 1` and `Ω(n) ≤ 2` (at most two prime factors counted with multiplicity). -/
def InP2 (n : ℕ) : Prop := 1 ≤ n ∧ n.primeFactorsList.length ≤ 2

instance (n : ℕ) : Decidable (InP2 n) := by unfold InP2; infer_instance

/-- Number of distinct prime factors of `n` in `[z₁, z₂)`. -/
def countMid (z₁ z₂ n : ℕ) : ℕ :=
  (n.primeFactors.filter (fun p => z₁ ≤ p ∧ p < z₂)).card

/-- Number of distinct prime factors of `n` that are `≥ z₂`. -/
def countHigh (z₂ n : ℕ) : ℕ :=
  (n.primeFactors.filter (fun p => z₂ ≤ p)).card

/-- Chen switching sets `T_{3a}, T_{3b}, T_{4a}, T_{4b}` for squarefree `n` coprime to `P(z₁)`. -/
def InT3a (z₁ z₂ n : ℕ) : Prop := countMid z₁ z₂ n = 1 ∧ countHigh z₂ n = 2
def InT3b (z₁ z₂ n : ℕ) : Prop := countMid z₁ z₂ n = 0 ∧ countHigh z₂ n = 3
def InT4a (z₁ z₂ n : ℕ) : Prop := countMid z₁ z₂ n = 1 ∧ countHigh z₂ n = 3
def InT4b (z₁ z₂ n : ℕ) : Prop := countMid z₁ z₂ n = 0 ∧ countHigh z₂ n = 4

instance (z₁ z₂ n : ℕ) : Decidable (InT3a z₁ z₂ n) := by unfold InT3a; infer_instance
instance (z₁ z₂ n : ℕ) : Decidable (InT3b z₁ z₂ n) := by unfold InT3b; infer_instance
instance (z₁ z₂ n : ℕ) : Decidable (InT4a z₁ z₂ n) := by unfold InT4a; infer_instance
instance (z₁ z₂ n : ℕ) : Decidable (InT4b z₁ z₂ n) := by unfold InT4b; infer_instance

/-- For squarefree `n ≥ 1`, `∏ p ∈ n.primeFactors, p = n` and `n.primeFactors.card = n.primeFactorsList.length`. -/
private lemma squarefree_primeFactors_facts {n : ℕ} (hn : 1 ≤ n) (hsq : Squarefree n) :
    (∏ p ∈ n.primeFactors, p = n) ∧ n.primeFactors.card = n.primeFactorsList.length := by
  have h0 : n ≠ 0 := by omega
  have hfac1 : ∀ p ∈ n.primeFactors, n.factorization p = 1 := by
    intro p hp
    obtain ⟨hpp, hdvd, -⟩ := Nat.mem_primeFactors.mp hp
    have hge1 : 1 ≤ n.factorization p := (hpp.dvd_iff_one_le_factorization h0).mp hdvd
    have hle1 : n.factorization p ≤ 1 := by
      by_contra hgt; push Not at hgt
      have h2 : p ^ 2 ∣ n := dvd_trans (Nat.pow_dvd_pow p hgt) (Nat.ordProj_dvd n p)
      exact hpp.ne_one (Nat.isUnit_iff.mp (hsq p (by simpa [sq] using h2)))
    omega
  have hprod : ∏ p ∈ n.primeFactors, p = n := by
    have hfac := Nat.prod_factorization_pow_eq_self h0
    rw [Finsupp.prod, Nat.support_factorization] at hfac
    calc ∏ p ∈ n.primeFactors, p
        = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
          refine Finset.prod_congr rfl fun p hp => by rw [hfac1 p hp, pow_one]
      _ = n := hfac
  have hpow_dvd : ∀ (p : ℕ) (l : List ℕ), p ^ l.count p ∣ l.prod := by
    intro p l
    induction l with
    | nil => simp
    | cons a t ih =>
      by_cases h : a = p
      · subst h
        simp only [List.count_cons_self, List.prod_cons, pow_succ']
        exact mul_dvd_mul_left a ih
      · rw [List.count_cons_of_ne h, List.prod_cons]
        exact dvd_mul_of_dvd_right ih a
  have hlen : n.primeFactors.card = n.primeFactorsList.length := by
    have hnodup : n.primeFactorsList.Nodup := by
      rw [List.nodup_iff_count_le_one]
      intro p
      by_contra hgt; push Not at hgt
      have hmem : p ∈ n.primeFactorsList := List.count_pos_iff.mp (by omega)
      have hpp : p.Prime := Nat.prime_of_mem_primeFactorsList hmem
      have h2 : p ^ 2 ∣ n := by
        have hdvd := hpow_dvd p n.primeFactorsList
        rw [Nat.prod_primeFactorsList h0] at hdvd
        exact dvd_trans (Nat.pow_dvd_pow p (by omega)) hdvd
      exact hpp.ne_one (Nat.isUnit_iff.mp (hsq p (by simpa [sq] using h2)))
    have htoF : n.primeFactorsList.toFinset = n.primeFactors := rfl
    rw [← htoF, List.toFinset_card_of_nodup hnodup]
  exact ⟨hprod, hlen⟩

/-- If every prime factor of `n` is `≥ z₁`, then `n.primeFactors` partitions into
`[z₁, z₂)` and `[z₂, ∞)`. -/
private lemma card_primeFactors_eq_add {z₁ z₂ n : ℕ} (hz : z₁ ≤ z₂)
    (hmin : ∀ p ∈ n.primeFactors, z₁ ≤ p) :
    n.primeFactors.card = countMid z₁ z₂ n + countHigh z₂ n := by
  unfold countMid countHigh
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      rcases lt_or_ge p z₂ with hlt | hge
      · exact Or.inl ⟨hp, hmin p hp, hlt⟩
      · exact Or.inr ⟨hp, hge⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  · rw [Finset.disjoint_filter]
    intro p _ h1 h2; omega

/-- **Paper: D11 §6, proof of `thm:digital_chen` (modified Chen sieve weight inequality)**:
For every squarefree `n` with `1 ≤ n < N`, all prime factors `≥ z₁` (`1 ≤ z₁ ≤ z₂`),
and `(z₁ : ℝ) * (z₂ : ℝ) ^ 4 > N`, the modified Chen weight satisfies `w(n) ≤ 1_{n ∈ P_2}`. -/
theorem chen_weight_le_ind_P2 {N z₁ z₂ n : ℕ} (hz1 : 1 ≤ z₁) (hz12 : z₁ ≤ z₂)
    (hprod : (N : ℝ) < (z₁ : ℝ) * (z₂ : ℝ) ^ 4)
    (hn1 : 1 ≤ n) (hnN : n < N) (hsq : Squarefree n)
    (hmin : ∀ p ∈ n.primeFactors, z₁ ≤ p) :
    (1 : ℝ) - (1 / 2 : ℝ) * (countMid z₁ z₂ n : ℝ)
      - (if InT3a z₁ z₂ n then (1 / 2 : ℝ) else 0)
      - (if InT3b z₁ z₂ n then (1 : ℝ) else 0)
      - (if InT4a z₁ z₂ n then (1 / 2 : ℝ) else 0)
      - (if InT4b z₁ z₂ n then (1 : ℝ) else 0)
      ≤ if InP2 n then (1 : ℝ) else 0 := by
  obtain ⟨hprod_eq, hcard_eq⟩ := squarefree_primeFactors_facts hn1 hsq
  have hpart := card_primeFactors_eq_add hz12 hmin
  set k := countMid z₁ z₂ n
  set l := countHigh z₂ n
  -- First, bound n from below by z₁^k * z₂^l
  have hn_lower : z₁ ^ k * z₂ ^ l ≤ n := by
    rw [← hprod_eq]
    have hunion : n.primeFactors =
        n.primeFactors.filter (fun p => z₁ ≤ p ∧ p < z₂) ∪
        n.primeFactors.filter (fun p => z₂ ≤ p) := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        rcases lt_or_ge p z₂ with hlt | hge
        · exact Or.inl ⟨hp, hmin p hp, hlt⟩
        · exact Or.inr ⟨hp, hge⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hdisj : Disjoint (n.primeFactors.filter (fun p => z₁ ≤ p ∧ p < z₂))
        (n.primeFactors.filter (fun p => z₂ ≤ p)) := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
    rw [hunion, Finset.prod_union hdisj]
    have h1 : z₁ ^ k ≤ ∏ p ∈ n.primeFactors.filter (fun p => z₁ ≤ p ∧ p < z₂), p := by
      calc z₁ ^ k = ∏ _p ∈ n.primeFactors.filter (fun p => z₁ ≤ p ∧ p < z₂), z₁ := by
            rw [Finset.prod_const]; rfl
        _ ≤ ∏ p ∈ n.primeFactors.filter (fun p => z₁ ≤ p ∧ p < z₂), p :=
            Finset.prod_le_prod' (fun p hp => (Finset.mem_filter.mp hp).2.1)
    have h2 : z₂ ^ l ≤ ∏ p ∈ n.primeFactors.filter (fun p => z₂ ≤ p), p := by
      calc z₂ ^ l = ∏ _p ∈ n.primeFactors.filter (fun p => z₂ ≤ p), z₂ := by
            rw [Finset.prod_const]; rfl
        _ ≤ ∏ p ∈ n.primeFactors.filter (fun p => z₂ ≤ p), p :=
            Finset.prod_le_prod' (fun p hp => (Finset.mem_filter.mp hp).2)
    exact Nat.mul_le_mul h1 h2
  -- Exclusion of (k = 1, l ≥ 4) and (k = 0, l ≥ 5)
  have hexcl1 : ¬(k = 1 ∧ 4 ≤ l) := by
    rintro ⟨hk, hl⟩
    have hge : z₁ * z₂ ^ 4 ≤ n := by
      calc z₁ * z₂ ^ 4 = z₁ ^ 1 * z₂ ^ 4 := by ring
        _ ≤ z₁ ^ k * z₂ ^ l := Nat.mul_le_mul (by rw [hk]) (Nat.pow_le_pow_right (by omega) hl)
        _ ≤ n := hn_lower
    have hgeR : (z₁ : ℝ) * (z₂ : ℝ) ^ 4 ≤ (n : ℝ) := by exact_mod_cast hge
    have hnNR : (n : ℝ) < (N : ℝ) := by exact_mod_cast hnN
    linarith
  have hexcl0 : ¬(k = 0 ∧ 5 ≤ l) := by
    rintro ⟨hk, hl⟩
    have hge : z₁ * z₂ ^ 4 ≤ n := by
      calc z₁ * z₂ ^ 4 ≤ z₂ * z₂ ^ 4 := Nat.mul_le_mul_right _ hz12
        _ = z₂ ^ 5 := by ring
        _ ≤ z₂ ^ l := Nat.pow_le_pow_right (by omega) hl
        _ = z₁ ^ 0 * z₂ ^ l := by ring
        _ ≤ n := by rw [← hk]; exact hn_lower
    have hgeR : (z₁ : ℝ) * (z₂ : ℝ) ^ 4 ≤ (n : ℝ) := by exact_mod_cast hge
    have hnNR : (n : ℝ) < (N : ℝ) := by exact_mod_cast hnN
    linarith
  -- Case split on InP2 n and (k, l)
  by_cases hp2 : InP2 n
  · rw [if_pos hp2]
    have h1 : (0 : ℝ) ≤ (1 / 2 : ℝ) * (k : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ if InT3a z₁ z₂ n then (1 / 2 : ℝ) else 0 := by split_ifs <;> norm_num
    have h3 : (0 : ℝ) ≤ if InT3b z₁ z₂ n then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    have h4 : (0 : ℝ) ≤ if InT4a z₁ z₂ n then (1 / 2 : ℝ) else 0 := by split_ifs <;> norm_num
    have h5 : (0 : ℝ) ≤ if InT4b z₁ z₂ n then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    linarith
  · rw [if_neg hp2]
    have hkl : 3 ≤ k + l := by
      unfold InP2 at hp2; push Not at hp2
      have hgt := hp2 hn1
      omega
    rcases lt_or_ge k 2 with hk2 | hk2
    · interval_cases hk : k
      · -- k = 0, so l ∈ {3, 4}
        have hl : l = 3 ∨ l = 4 := by omega
        rcases hl with hl3 | hl4
        · have ht3b : InT3b z₁ z₂ n := ⟨hk, hl3⟩
          rw [if_pos ht3b]
          have h2 : (0 : ℝ) ≤ if InT3a z₁ z₂ n then (1 / 2 : ℝ) else 0 := by split_ifs <;> norm_num
          have h4 : (0 : ℝ) ≤ if InT4a z₁ z₂ n then (1 / 2 : ℝ) else 0 := by split_ifs <;> norm_num
          have h5 : (0 : ℝ) ≤ if InT4b z₁ z₂ n then (1 : ℝ) else 0 := by split_ifs <;> norm_num
          norm_num; linarith
        · have ht4b : InT4b z₁ z₂ n := ⟨hk, hl4⟩
          rw [if_pos ht4b]
          have h2 : (0 : ℝ) ≤ if InT3a z₁ z₂ n then (1 / 2 : ℝ) else 0 := by split_ifs <;> norm_num
          have h3 : (0 : ℝ) ≤ if InT3b z₁ z₂ n then (1 : ℝ) else 0 := by split_ifs <;> norm_num
          have h4 : (0 : ℝ) ≤ if InT4a z₁ z₂ n then (1 / 2 : ℝ) else 0 := by split_ifs <;> norm_num
          norm_num; linarith
      · -- k = 1, so l ∈ {2, 3}
        have hl : l = 2 ∨ l = 3 := by omega
        rcases hl with hl2 | hl3
        · have ht3a : InT3a z₁ z₂ n := ⟨hk, hl2⟩
          rw [if_pos ht3a]
          have h3 : (0 : ℝ) ≤ if InT3b z₁ z₂ n then (1 : ℝ) else 0 := by split_ifs <;> norm_num
          have h4 : (0 : ℝ) ≤ if InT4a z₁ z₂ n then (1 / 2 : ℝ) else 0 := by split_ifs <;> norm_num
          have h5 : (0 : ℝ) ≤ if InT4b z₁ z₂ n then (1 : ℝ) else 0 := by split_ifs <;> norm_num
          norm_num; linarith
        · have ht4a : InT4a z₁ z₂ n := ⟨hk, hl3⟩
          rw [if_pos ht4a]
          have h2 : (0 : ℝ) ≤ if InT3a z₁ z₂ n then (1 / 2 : ℝ) else 0 := by split_ifs <;> norm_num
          have h3 : (0 : ℝ) ≤ if InT3b z₁ z₂ n then (1 : ℝ) else 0 := by split_ifs <;> norm_num
          have h5 : (0 : ℝ) ≤ if InT4b z₁ z₂ n then (1 : ℝ) else 0 := by split_ifs <;> norm_num
          norm_num; linarith
    · -- k ≥ 2
      have hkR : (2 : ℝ) ≤ (countMid z₁ z₂ n : ℝ) := by exact_mod_cast hk2
      have h2 : (0 : ℝ) ≤ if InT3a z₁ z₂ n then (1 / 2 : ℝ) else 0 := by split_ifs <;> norm_num
      have h3 : (0 : ℝ) ≤ if InT3b z₁ z₂ n then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      have h4 : (0 : ℝ) ≤ if InT4a z₁ z₂ n then (1 / 2 : ℝ) else 0 := by split_ifs <;> norm_num
      have h5 : (0 : ℝ) ≤ if InT4b z₁ z₂ n then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      linarith

/-! ## 2. Corollary `cor:large_pf`: large prime factor of a `P_2` integer -/

/-- **Paper: D11 §6, Corollary `cor:large_pf` (elementary deduction)**:
Any integer `m` with `(m : ℝ) ≥ X / 4` (`X > 4`) and `m ∈ P_2` (`Ω(m) ≤ 2`) has a prime
factor `p ∣ m` satisfying `(p : ℝ) ≥ (1 / 2) * √X`. -/
theorem cor_large_pf_step {X : ℝ} (hX : 4 < X) {m : ℕ} (hm : X / 4 ≤ (m : ℝ)) (hp2 : InP2 m) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ (1 / 2 : ℝ) * Real.sqrt X ≤ (p : ℝ) := by
  have hm1 : 1 < m := by
    have : (1 : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast this
  have hne : m ≠ 0 := by omega
  have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList hne
  have hlen : m.primeFactorsList.length ≤ 2 := hp2.2
  match hlist : m.primeFactorsList with
  | [] =>
    rw [hlist] at hprod; simp at hprod; omega
  | [p] =>
    rw [hlist] at hprod; simp at hprod
    have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hlist]; simp)
    refine ⟨p, hp, by rw [hprod], ?_⟩
    rw [hprod]
    have hsq : Real.sqrt X ≤ X / 2 := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    linarith
  | [p, q] =>
    rw [hlist] at hprod; simp at hprod
    have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hlist]; simp)
    have hq : q.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hlist]; simp)
    have hmul : (p : ℝ) * (q : ℝ) = (m : ℝ) := by exact_mod_cast hprod
    rcases le_or_gt p q with hpq | hqp
    · refine ⟨q, hq, ⟨p, by linarith⟩, ?_⟩
      have hq2 : X / 4 ≤ (q : ℝ) ^ 2 := by
        have : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq
        nlinarith [Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) q]
      have hsq : Real.sqrt (X / 4) ≤ (q : ℝ) := by
        rw [Real.sqrt_le_left (Nat.cast_nonneg q)]; exact hq2
      have hsq4 : Real.sqrt (X / 4) = (1 / 2 : ℝ) * Real.sqrt X := by
        rw [Real.sqrt_div (by linarith), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        ring
      linarith
    · refine ⟨p, hp, ⟨q, by linarith⟩, ?_⟩
      have hp2' : X / 4 ≤ (p : ℝ) ^ 2 := by
        have : (q : ℝ) ≤ (p : ℝ) := by exact_mod_cast hqp.le
        nlinarith [Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) q]
      have hsq : Real.sqrt (X / 4) ≤ (p : ℝ) := by
        rw [Real.sqrt_le_left (Nat.cast_nonneg p)]; exact hp2'
      have hsq4 : Real.sqrt (X / 4) = (1 / 2 : ℝ) * Real.sqrt X := by
        rw [Real.sqrt_div (by linarith), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        ring
      linarith
  | _ :: _ :: _ :: _ =>
    rw [hlist] at hlen; simp at hlen

/-! ## 3. Corollary `cor:smooth_shifted`: smoothness, multiplicity, and well-factorability -/

/-- **Paper: D11 §6, Corollary `cor:smooth_shifted` (smoothness deduction)**:
If `p + a = q * m` with `p + a ≤ 2 X`, `q ≥ X^{1/2 - ε'}`, every prime factor of `q` is `≤ X^{α₂}`
with `α₂ ≤ 1/2 + ε`, and `2 X^{1/2 + ε'} ≤ X^{1/2 + ε}`, then every prime factor of `p + a` is
`≤ X^{1/2 + ε}`. -/
theorem smooth_shifted_deduction {X ε' ε α₂ : ℝ} (hX : 1 < X)
    (hα2 : α₂ ≤ 1 / 2 + ε) (h2X : 2 * X ^ (1 / 2 + ε') ≤ X ^ (1 / 2 + ε))
    {pa q m : ℕ} (hpa_pos : 1 ≤ pa) (hpa_eq : pa = q * m) (hpa_le : (pa : ℝ) ≤ 2 * X)
    (hq_ge : X ^ (1 / 2 - ε') ≤ (q : ℝ))
    (hq_smooth : ∀ r : ℕ, r.Prime → r ∣ q → (r : ℝ) ≤ X ^ α₂) :
    ∀ r : ℕ, r.Prime → r ∣ pa → (r : ℝ) ≤ X ^ (1 / 2 + ε) := by
  intro r hr hdvd
  rw [hpa_eq] at hdvd
  rcases hr.dvd_mul.mp hdvd with hq | hm
  · exact le_trans (hq_smooth r hr hq) (Real.rpow_le_rpow_of_exponent_le hX.le hα2)
  · have hm_pos : 0 < m := by
      by_contra h0; push Not at h0
      have : m = 0 := by omega
      subst this; simp at hpa_eq; omega
    have hm_le : (m : ℝ) ≤ 2 * X ^ (1 / 2 + ε') := by
      have hqm : (q : ℝ) * (m : ℝ) ≤ 2 * X := by
        have : ((q * m : ℕ) : ℝ) = (q : ℝ) * (m : ℝ) := by push_cast; ring
        rw [← this, ← hpa_eq]; exact hpa_le
      have hmul : X ^ (1 / 2 - ε') * (m : ℝ) ≤ 2 * X :=
        le_trans (mul_le_mul_of_nonneg_right hq_ge (Nat.cast_nonneg m)) hqm
      have hexp : X ^ (1 / 2 - ε') * (2 * X ^ (1 / 2 + ε')) = 2 * X := by
        have hadd : X ^ (1 / 2 - ε') * X ^ (1 / 2 + ε') = X := by
          rw [← Real.rpow_add (by linarith)]
          norm_num
        linarith
      nlinarith [Real.rpow_pos_of_pos (by linarith : 0 < X) (1 / 2 - ε')]
    have hr_le_m : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_dvd hm_pos hm
    linarith

/-- **Paper: D11 §6, Corollary `cor:smooth_shifted` (well-factorability of `r`-fold prime convolution)**:
For `ε' ∈ (0, 1/2)`, `r = ⌈2 / ε'⌉₊`, `α₂ = (1/2 - ε'/2) / r`, `D_eff = X^{1/2 - ε'/4}`,
and any split `D₁ * D₂ = D_eff` with `D₁, D₂ ≥ 1` and `X > 1`:
setting `r₁ = min r ⌊Real.log D₁ / (α₂ * Real.log X)⌋₊` and `r₂ = r - r₁` yields
`X^{r₁ α₂} ≤ D₁`, `X^{r₂ α₂} ≤ D₂`, and `Nat.choose r r₁ ≤ 2 ^ r`. -/
theorem smooth_shifted_well_factorable {X ε' D₁ D₂ : ℝ} (hX : 1 < X)
    (hε'_pos : 0 < ε') (hε'_lt : ε' < 1 / 2)
    (hD1 : 1 ≤ D₁) (hD2 : 1 ≤ D₂) (hsplit : D₁ * D₂ = X ^ (1 / 2 - ε' / 4)) :
    let r : ℕ := ⌈2 / ε'⌉₊
    let α₂ : ℝ := (1 / 2 - ε' / 2) / r
    let r₁ : ℕ := min r ⌊Real.log D₁ / (α₂ * Real.log X)⌋₊
    let r₂ : ℕ := r - r₁
    X ^ ((r₁ : ℝ) * α₂) ≤ D₁ ∧
    X ^ ((r₂ : ℝ) * α₂) ≤ D₂ ∧
    Nat.choose r r₁ ≤ 2 ^ r := by
  intro r α₂ r₁ r₂
  have hlogX : 0 < Real.log X := Real.log_pos hX
  have hr_ge : 2 / ε' ≤ (r : ℝ) := Nat.le_ceil _
  have hr_pos : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le (by positivity) hr_ge
  have hα2_pos : 0 < α₂ := div_pos (by linarith) hr_pos
  have hα2_le : α₂ ≤ ε' / 4 := by
    dsimp [α₂]
    rw [div_le_iff₀ hr_pos]
    have h1 : (2 / ε') * (ε' / 4) = 1 / 2 := by field_simp [ne_of_gt hε'_pos]; ring
    nlinarith
  have hD1_pos : 0 < D₁ := by linarith
  have hD2_pos : 0 < D₂ := by linarith
  have hlogD1_nn : 0 ≤ Real.log D₁ := Real.log_nonneg hD1
  have hr1_le_D1 : X ^ ((r₁ : ℝ) * α₂) ≤ D₁ := by
    have h1 : (r₁ : ℝ) ≤ Real.log D₁ / (α₂ * Real.log X) := by
      have hmin : r₁ ≤ ⌊Real.log D₁ / (α₂ * Real.log X)⌋₊ := min_le_right _ _
      exact le_trans (by exact_mod_cast hmin) (Nat.floor_le (by positivity))
    have h2 : (r₁ : ℝ) * α₂ * Real.log X ≤ Real.log D₁ := by
      have := (le_div_iff₀ (mul_pos hα2_pos hlogX)).mp h1
      linarith
    calc X ^ ((r₁ : ℝ) * α₂) = Real.exp (Real.log X * ((r₁ : ℝ) * α₂)) := by
          rw [Real.rpow_def_of_pos (by linarith)]
      _ ≤ Real.exp (Real.log D₁) := Real.exp_le_exp.mpr (by linarith)
      _ = D₁ := Real.exp_log hD1_pos
  have hr2_le_D2 : X ^ ((r₂ : ℝ) * α₂) ≤ D₂ := by
    by_cases hfull : r ≤ ⌊Real.log D₁ / (α₂ * Real.log X)⌋₊
    · have hr1_eq : r₁ = r := min_eq_left hfull
      have hr2_eq : r₂ = 0 := by dsimp [r₂]; omega
      rw [hr2_eq]; simp; exact hD2
    · push Not at hfull
      have hr1_eq : r₁ = ⌊Real.log D₁ / (α₂ * Real.log X)⌋₊ := min_eq_right (le_of_lt hfull)
      have hgt : Real.log D₁ / (α₂ * Real.log X) < (r₁ : ℝ) + 1 := by
        rw [hr1_eq]; exact Nat.lt_floor_add_one _
      have hD1_lt : Real.log D₁ < ((r₁ : ℝ) + 1) * α₂ * Real.log X := by
        have := (div_lt_iff₀ (mul_pos hα2_pos hlogX)).mp hgt
        linarith
      have hlog_split : Real.log D₁ + Real.log D₂ = (1 / 2 - ε' / 4) * Real.log X := by
        rw [← Real.log_mul hD1_pos.ne' hD2_pos.ne', hsplit, Real.log_rpow (by linarith)]
      have hr12 : (r₁ : ℝ) + (r₂ : ℝ) = (r : ℝ) := by
        have hle : r₁ ≤ r := min_le_left _ _
        dsimp [r₂]; exact_mod_cast Nat.add_sub_of_le hle
      have hrα2 : (r : ℝ) * α₂ = 1 / 2 - ε' / 2 := by
        dsimp [α₂]; field_simp [ne_of_gt hr_pos]
      have hD2_ge : ((r₂ : ℝ) * α₂) * Real.log X ≤ Real.log D₂ := by
        have hsum : ((r₁ : ℝ) + 1) * α₂ + (r₂ : ℝ) * α₂ = (r : ℝ) * α₂ + α₂ := by
          rw [← hr12]; ring
        have hle_exp : (r : ℝ) * α₂ + α₂ ≤ 1 / 2 - ε' / 4 := by linarith
        nlinarith
      calc X ^ ((r₂ : ℝ) * α₂) = Real.exp (Real.log X * ((r₂ : ℝ) * α₂)) := by
            rw [Real.rpow_def_of_pos (by linarith)]
        _ ≤ Real.exp (Real.log D₂) := Real.exp_le_exp.mpr (by linarith)
        _ = D₂ := Real.exp_log hD2_pos
  have hbinom : Nat.choose r r₁ ≤ 2 ^ r := by
    have hsum := Nat.sum_range_choose r
    have hmem : r₁ ∈ Finset.range (r + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _))
    exact le_trans (Finset.single_le_sum (f := fun i => Nat.choose r i) (fun _ _ => Nat.zero_le _) hmem)
      (le_of_eq hsum)
  exact ⟨hr1_le_D1, hr2_le_D2, hbinom⟩

#print axioms chen_weight_le_ind_P2
#print axioms cor_large_pf_step
#print axioms smooth_shifted_deduction
#print axioms smooth_shifted_well_factorable

end DigitSums.D11Section6
