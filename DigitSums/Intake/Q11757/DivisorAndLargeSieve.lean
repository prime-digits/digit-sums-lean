import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Intake Q11757: delivery file `Q11757_DivisorAndLargeSieve.lean`, imported verbatim except
namespace `Q11757` -> `Intake.Q11757`. Literature enters only through the hypothesis
structures `Lit_*` (taken as explicit arguments; never axioms or instances).
Tree status and bridges: `DigitSums/Intake/Q11757/Bridge.lean`. -/

/-
  Q11757_DivisorAndLargeSieve.lean — Task Q11757 (SPINE-SWEEP-LEAN)
  Closes ND-LEAN-902 unconditionally in Mathlib and provides the concrete Mathlib
  DirichletCharacter.IsPrimitive large-sieve interface for ND-LEAN-003 (P1 prop:term-full):
    1. Exact k-fold divisor function tauK k n (iterated divisor sum).
    2. Unconditional multiplicativity tauK_mul_of_coprime.
    3. Unconditional prime-power bounds tauK(p^e) <= (e + 1)^k and tauK(p^e) <= (2^k)^e.
    4. Pure-Nat sublinear power bound: (e + 1)^r <= r^r * 2^e (all e, r >= 1) and
       tauK(k, n)^(2*M) <= C(k, M) * n (all n >= 1).
    5. Main theorem tau_sq_subpoly (ND-LEAN-902):
         forall k >= 1, eps > 0, exists A2 > 0, forall n >= 1, (tauK k n : ℝ)^2 <= A2 * n^eps.
    6. Concrete Mathlib instantiation Lit_MultLargeSieve_Prim using
       DirichletCharacter ℂ q and DirichletCharacter.IsPrimitive (IK Thm 7.13),
       plus dyadic-shell restriction mult_large_sieve_dyadic_shell.

  Zero sorry, zero custom axioms.
-/


open scoped BigOperators
open Finset

namespace Intake.Q11757

/-- The k-fold divisor function τ_k(n) defined by iterated divisor convolution:
    τ_0(n) = 1_{n = 1},  τ_{k+1}(n) = ∑_{d ∣ n} τ_k(d). -/
def tauK : ℕ → ℕ → ℕ
  | 0, n => if n = 1 then 1 else 0
  | k + 1, n => ∑ d ∈ n.divisors, tauK k d

lemma tauK_zero_right (k : ℕ) : tauK k 0 = 0 := by
  cases k with
  | zero => simp [tauK]
  | succ k => simp [tauK]

lemma tauK_one_right (k : ℕ) : tauK k 1 = 1 := by
  induction k with
  | zero => simp [tauK]
  | succ k ih => simp [tauK, ih]

lemma tauK_one_left {n : ℕ} (hn : 1 ≤ n) : tauK 1 n = 1 := by
  have hn0 : n ≠ 0 := by omega
  simp only [tauK]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro d _ hd1
    simp [hd1]
  · intro h1
    exact absurd (Nat.one_mem_divisors.mpr hn0) h1

/-- Exact multiplicativity of τ_k on coprime pairs (m, n). -/
theorem tauK_mul_of_coprime (k : ℕ) :
    ∀ {m n : ℕ}, Nat.Coprime m n → tauK k (m * n) = tauK k m * tauK k n := by
  induction k with
  | zero =>
    intro m n _
    simp only [tauK]
    by_cases hm : m = 1
    · subst hm; simp
    · by_cases hn : n = 1
      · subst hn; simp [hm]
      · have hmn : m * n ≠ 1 := by
          intro h
          exact hm (Nat.eq_one_of_mul_eq_one_right h)
        simp [hm, hn, hmn]
  | succ k ih =>
    intro m n hcop
    by_cases hm0 : m = 0
    · subst hm0; simp [tauK_zero_right]
    by_cases hn0 : n = 0
    · subst hn0; simp [tauK_zero_right]
    simp only [tauK]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    symm
    refine Finset.sum_nbij (fun p : ℕ × ℕ => p.1 * p.2) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Nat.mem_divisors] at hp ⊢
      exact ⟨mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero hm0 hn0⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at hp₁ hp₂
      have h1 : p₁.1 = p₂.1 := by
        apply Nat.dvd_antisymm
        · have hdiv : p₁.1 ∣ p₂.1 * p₂.2 := heq ▸ dvd_mul_right p₁.1 p₁.2
          exact ((hcop.coprime_dvd_left hp₁.1.1).coprime_dvd_right hp₂.2.1).dvd_of_dvd_mul_right hdiv
        · have hdiv : p₂.1 ∣ p₁.1 * p₁.2 := heq.symm ▸ dvd_mul_right p₂.1 p₂.2
          exact ((hcop.coprime_dvd_left hp₂.1.1).coprime_dvd_right hp₁.2.1).dvd_of_dvd_mul_right hdiv
      have h2 : p₁.2 = p₂.2 := by
        have hp1pos : 0 < p₁.1 := Nat.pos_of_dvd_of_pos hp₁.1.1 (Nat.pos_of_ne_zero hp₁.1.2)
        rw [h1] at heq
        exact Nat.eq_of_mul_eq_mul_left (h1 ▸ hp1pos) heq
      exact Prod.ext h1 h2
    · intro x hx
      simp only [Finset.mem_coe, Nat.mem_divisors] at hx
      let a := Nat.gcd x m
      let b := Nat.gcd x n
      have ha_dvd : a ∣ m := Nat.gcd_dvd_right x m
      have hb_dvd : b ∣ n := Nat.gcd_dvd_right x n
      have hcop_ab : Nat.Coprime a b := (hcop.coprime_dvd_left ha_dvd).coprime_dvd_right hb_dvd
      have hab_dvd_x : a * b ∣ x := hcop_ab.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left x m) (Nat.gcd_dvd_left x n)
      have hx_dvd_ab : x ∣ a * b := by
        have h1 : x ∣ Nat.gcd (x * m) (x * n) := Nat.dvd_gcd (dvd_mul_right x m) (dvd_mul_right x n)
        -- Actually simpler: x | m * n => x | gcd(x, m) * gcd(x, n)
        have hxa : x ∣ a * n := by
          have : x ∣ Nat.gcd (x * n) (m * n) := Nat.dvd_gcd (dvd_mul_right x n) hx.1
          rwa [Nat.gcd_mul_right] at this
        have hxb : x / a ∣ b := by
          have ha_pos : 0 < a := Nat.gcd_pos_of_pos_right x (Nat.pos_of_ne_zero hm0)
          have hdiv_n : x / a ∣ n := by
            have hmul : a * (x / a) = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x m)
            rw [← hmul] at hxa
            exact (Nat.mul_dvd_mul_iff_left ha_pos).mp hxa
          exact Nat.dvd_gcd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left x m)) hdiv_n
        have hmul : a * (x / a) = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x m)
        rw [← hmul]
        exact mul_dvd_mul_left a hxb
      have hab_eq : a * b = x := Nat.dvd_antisymm hab_dvd_x hx_dvd_ab
      exact ⟨(a, b), Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨ha_dvd, hm0⟩, Nat.mem_divisors.mpr ⟨hb_dvd, hn0⟩⟩), hab_eq⟩
    · intro p hp
      simp only [Finset.mem_product, Nat.mem_divisors] at hp
      exact (ih ((hcop.coprime_dvd_left hp.1.1).coprime_dvd_right hp.2.1)).symm

/-- Prime-power bound: τ_k(p^e) ≤ (e + 1)^k for every prime p and exponent e. -/
theorem tauK_prime_pow_le (k : ℕ) {p : ℕ} (hp : p.Prime) :
    ∀ e : ℕ, tauK k (p ^ e) ≤ (e + 1) ^ k := by
  induction k with
  | zero =>
    intro e
    simp only [tauK, pow_zero]
    split_ifs <;> omega
  | succ k ih =>
    intro e
    simp only [tauK]
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    calc
      ∑ x ∈ Finset.range (e + 1), tauK k (p ^ x)
          ≤ ∑ x ∈ Finset.range (e + 1), (x + 1) ^ k := by
            refine Finset.sum_le_sum ?_
            intro x _
            exact ih x
      _ ≤ ∑ _x ∈ Finset.range (e + 1), (e + 1) ^ k := by
            refine Finset.sum_le_sum ?_
            intro x hx
            have hxle : x + 1 ≤ e + 1 := by
              rw [Finset.mem_range] at hx
              omega
            exact Nat.pow_le_pow_left hxle k
      _ = (e + 1) ^ (k + 1) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul, pow_succ']

/-- Elementary inequality: q + 1 ≤ 2^q for every q : ℕ. -/
lemma succ_le_two_pow (q : ℕ) : q + 1 ≤ 2 ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    calc
      q + 1 + 1 ≤ 2 ^ q + 2 ^ q := by
        have h1 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
        omega
      _ = 2 ^ (q + 1) := by ring

/-- Prime-power geometric bound: τ_k(p^e) ≤ (2^k)^e (matching PT-LEAN-903). -/
theorem tauK_prime_pow_le_two_pow (k : ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    tauK k (p ^ e) ≤ (2 ^ k) ^ e := by
  calc
    tauK k (p ^ e) ≤ (e + 1) ^ k := tauK_prime_pow_le k hp e
    _ ≤ (2 ^ e) ^ k := Nat.pow_le_pow_left (succ_le_two_pow e) k
    _ = (2 ^ k) ^ e := by rw [← pow_mul, mul_comm, pow_mul]

/-- Pure-Nat sublinear power bound: for every r ≥ 1 and e : ℕ, (e + 1)^r ≤ r^r * 2^e. -/
theorem pow_succ_le_pow_mul_two_pow {r : ℕ} (hr : 1 ≤ r) (e : ℕ) :
    (e + 1) ^ r ≤ r ^ r * 2 ^ e := by
  let q := e / r
  have h1 : e + 1 ≤ r * (q + 1) := by
    have hlt : e < r * (q + 1) := by
      have hrem : e % r < r := Nat.mod_lt e (by omega)
      have hdiv : r * q + e % r = e := Nat.div_add_mod e r
      nlinarith
    omega
  have h2 : r * q ≤ e := Nat.mul_div_le e r
  calc
    (e + 1) ^ r ≤ (r * (q + 1)) ^ r := Nat.pow_le_pow_left h1 r
    _ = r ^ r * (q + 1) ^ r := Nat.mul_pow r (q + 1) r
    _ ≤ r ^ r * (2 ^ q) ^ r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (succ_le_two_pow q) r)
    _ = r ^ r * 2 ^ (r * q) := by rw [← pow_mul, mul_comm q r]
    _ ≤ r ^ r * 2 ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h2)

/-- Product of τ_k over the prime factorization of n ≥ 1. -/
lemma tauK_eq_prod_primeFactors (k : ℕ) :
    ∀ {n : ℕ}, 1 ≤ n →
      tauK k n = ∏ p ∈ n.primeFactors, tauK k (p ^ (n.factorization p)) := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn1 : n = 1
    · subst hn1; simp [tauK_one_right]
    · have hne0 : n ≠ 0 := by omega
      have hne1 : n ≠ 1 := hn1
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
      let e := n.factorization p
      let m := n / p ^ e
      have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
      have hnm : p ^ e * m = n := Nat.mul_div_cancel' hpe_dvd
      have hcop : Nat.Coprime (p ^ e) m := (Nat.coprime_ordCompl hp hne0).pow_left e
      have hm_ne0 : m ≠ 0 := by
        intro hm0
        rw [hm0, mul_zero] at hnm
        exact hne0 hnm.symm
      have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm_ne0
      have he_pos : 1 ≤ e := by
        have : e ≠ 0 := (Finsupp.mem_support_iff.mp
          (by rw [Nat.support_factorization]; exact Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hne0⟩))
        omega
      have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
      have hm_lt : m < n := by
        calc
          m = 1 * m := (one_mul m).symm
          _ < p ^ e * m := Nat.mul_lt_mul_of_pos_right hpe_gt1 hm_pos
          _ = n := hnm
      have hpm_not : p ∉ m.primeFactors := by
        intro hmem
        have hpdvdm : p ∣ m := Nat.dvd_of_mem_primeFactors hmem
        have hcop_pm : Nat.Coprime p m := hcop.coprime_dvd_left (dvd_pow_self p (by omega))
        exact hp.not_dvd_one (hcop_pm.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpdvdm)
      have hpf : n.primeFactors = insert p m.primeFactors := by
        rw [← hnm, Nat.primeFactors_mul (pow_ne_zero e hp.ne_zero) hm_ne0,
            Nat.primeFactors_prime_pow (by omega) hp]
        ext q
        simp [Finset.mem_insert]
      rw [← hnm, tauK_mul_of_coprime k hcop, ih m hm_lt hm_pos]
      rw [hnm, hpf, Finset.prod_insert hpm_not]
      congr 1
      refine Finset.prod_congr rfl ?_
      intro q hq
      have hqp : q ≠ p := fun h => hpm_not (h ▸ hq)
      have hfac_eq : n.factorization q = m.factorization q := by
        rw [← hnm, Nat.factorization_mul (pow_ne_zero e hp.ne_zero) hm_ne0,
            Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_of_ne hqp, zero_add]
      rw [hfac_eq]

/-- Pure-Nat global bound: for all k ≥ 1, M ≥ 1, n ≥ 1,
    τ_k(n)^(2*M) ≤ (r^r)^(2^r) * n where r = 2*k*M. -/
theorem tauK_pow_le_const_mul (k M : ℕ) (hk : 1 ≤ k) (hM : 1 ≤ M) {n : ℕ} (hn : 1 ≤ n) :
    let r := 2 * k * M
    (tauK k n) ^ (2 * M) ≤ (r ^ r) ^ (2 ^ r) * n := by
  intro r
  have hr : 1 ≤ r := by
    have hkm : 1 ≤ k * M := Nat.mul_pos hk hM
    dsimp only [r]
    nlinarith
  have hne0 : n ≠ 0 := by omega
  have hfac_prod : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
    have h := Nat.prod_factorization_pow_eq_self hne0
    simpa [Finsupp.prod, Nat.support_factorization] using h
  rw [tauK_eq_prod_primeFactors k hn, ← Finset.prod_pow]
  let small := n.primeFactors.filter (fun p => p < 2 ^ r)
  let large := n.primeFactors.filter (fun p => ¬ (p < 2 ^ r))
  have hdisj : Disjoint small large :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hunion : small ∪ large = n.primeFactors := by
    ext p
    simp only [small, large, Finset.mem_union, Finset.mem_filter]
    tauto
  rw [← hunion, Finset.prod_union hdisj]
  have hlarge : ∏ p ∈ large, (tauK k (p ^ (n.factorization p))) ^ (2 * M) ≤
      ∏ p ∈ large, p ^ (n.factorization p) := by
    refine Finset.prod_le_prod ?_
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hp_ge : 2 ^ r ≤ p := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
    let e := n.factorization p
    calc
      (tauK k (p ^ e)) ^ (2 * M)
          ≤ ((2 ^ k) ^ e) ^ (2 * M) :=
            Nat.pow_le_pow_left (tauK_prime_pow_le_two_pow k hp_prime e) (2 * M)
      _ = (2 ^ r) ^ e := by
            rw [← pow_mul, ← pow_mul, ← pow_mul]
            congr 1
            dsimp only [r]; ring
      _ ≤ p ^ e := Nat.pow_le_pow_left hp_ge e
  have hsmall : ∏ p ∈ small, (tauK k (p ^ (n.factorization p))) ^ (2 * M) ≤
      ∏ p ∈ small, (r ^ r * p ^ (n.factorization p)) := by
    refine Finset.prod_le_prod ?_
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    let e := n.factorization p
    calc
      (tauK k (p ^ e)) ^ (2 * M)
          ≤ ((e + 1) ^ k) ^ (2 * M) :=
            Nat.pow_le_pow_left (tauK_prime_pow_le k hp_prime e) (2 * M)
      _ = (e + 1) ^ r := by rw [← pow_mul]; congr 1; dsimp only [r]; ring
      _ ≤ r ^ r * 2 ^ e := pow_succ_le_pow_mul_two_pow hr e
      _ ≤ r ^ r * p ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp_prime.two_le e)
  have hcard : small.card ≤ 2 ^ r := by
    have hsub : small ⊆ Finset.range (2 ^ r) := by
      intro p hp
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    calc
      small.card ≤ (Finset.range (2 ^ r)).card := Finset.card_le_card hsub
      _ = 2 ^ r := Finset.card_range _
  have hconst : (r ^ r) ^ small.card ≤ (r ^ r) ^ (2 ^ r) :=
    Nat.pow_le_pow_right (Nat.pow_pos hr) hcard
  calc
    (∏ p ∈ small, (tauK k (p ^ (n.factorization p))) ^ (2 * M)) *
        (∏ p ∈ large, (tauK k (p ^ (n.factorization p))) ^ (2 * M))
        ≤ (∏ p ∈ small, (r ^ r * p ^ (n.factorization p))) *
            (∏ p ∈ large, p ^ (n.factorization p)) :=
          Nat.mul_le_mul hsmall hlarge
    _ = ((r ^ r) ^ small.card * ∏ p ∈ small, p ^ (n.factorization p)) *
          (∏ p ∈ large, p ^ (n.factorization p)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ = (r ^ r) ^ small.card *
          ((∏ p ∈ small, p ^ (n.factorization p)) * (∏ p ∈ large, p ^ (n.factorization p))) := by
          ring
    _ = (r ^ r) ^ small.card * n := by
          rw [← Finset.prod_union hdisj, hunion, hfac_prod]
    _ ≤ (r ^ r) ^ (2 ^ r) * n := Nat.mul_le_mul_right n hconst

/-- Main ND-LEAN-902 Theorem 1 (UNCONDITIONAL, Mathlib):
    For every k ≥ 1 and ε > 0, there exists A₂ > 0 such that for every n ≥ 1,
      (τ_k(n) : ℝ)^2 ≤ A₂ * (n : ℝ)^ε. -/
theorem tau_sq_subpoly (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ A₂ : ℝ, 0 < A₂ ∧ ∀ n : ℕ, 1 ≤ n →
      ((tauK k n : ℝ) ^ 2) ≤ A₂ * (n : ℝ) ^ ε := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  let M : ℕ := m + 1
  have hM : 1 ≤ M := Nat.succ_pos m
  have hM_inv_le : (1 : ℝ) / (M : ℝ) ≤ ε := by
    have hcastM : (M : ℝ) = (m : ℝ) + 1 := by simp [M]
    rw [hcastM]
    exact le_of_lt hm
  let r : ℕ := 2 * k * M
  have hr : 1 ≤ r := by
    have hkm : 1 ≤ k * M := Nat.mul_pos hk hM
    dsimp only [r]
    nlinarith
  let Cnat : ℕ := (r ^ r) ^ (2 ^ r)
  have hCnat_pos : 0 < Cnat := Nat.pow_pos (Nat.pow_pos hr)
  let A₂ : ℝ := (Cnat : ℝ) ^ ((1 : ℝ) / (M : ℝ))
  have hA₂_pos : 0 < A₂ := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hCnat_pos) _
  refine ⟨A₂, hA₂_pos, ?_⟩
  intro n hn
  have hnat : (tauK k n) ^ (2 * M) ≤ Cnat * n := tauK_pow_le_const_mul k M hk hM hn
  have hreal : (((tauK k n : ℝ) ^ 2) ^ M) ≤ (Cnat : ℝ) * (n : ℝ) := by
    have hcast : ((tauK k n : ℝ) ^ (2 * M)) ≤ ((Cnat * n : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [pow_mul, Nat.cast_mul] using hcast
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hinv_nonneg : (0 : ℝ) ≤ (1 : ℝ) / (M : ℝ) := by positivity
  have hbase_nonneg : (0 : ℝ) ≤ ((tauK k n : ℝ) ^ 2) ^ M := by positivity
  have hrpow := Real.rpow_le_rpow hbase_nonneg hreal hinv_nonneg
  have hlhs : ((((tauK k n : ℝ) ^ 2) ^ M) : ℝ) ^ ((1 : ℝ) / (M : ℝ)) = (tauK k n : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast ((tauK k n : ℝ) ^ 2) M, ← Real.rpow_mul (sq_nonneg _)]
    have hmul : (M : ℝ) * ((1 : ℝ) / (M : ℝ)) = 1 := by field_simp
    rw [hmul, Real.rpow_one]
  have hrhs : ((Cnat : ℝ) * (n : ℝ)) ^ ((1 : ℝ) / (M : ℝ)) =
      A₂ * (n : ℝ) ^ ((1 : ℝ) / (M : ℝ)) := by
    rw [Real.mul_rpow (Nat.cast_nonneg Cnat) (Nat.cast_nonneg n)]
  rw [hlhs, hrhs] at hrpow
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmono : (n : ℝ) ^ ((1 : ℝ) / (M : ℝ)) ≤ (n : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 hM_inv_le
  exact le_trans hrpow (mul_le_mul_of_nonneg_left hmono (le_of_lt hA₂_pos))

/-- Specialization of tau_sq_subpoly to τ_{2 C_0}(n)^2 for any C_0 ≥ 1
    (direct Shiu-class subpolynomial input for TermFullRepaired / ND-LEAN-902). -/
theorem tau_two_C0_sq_subpoly (C₀ : ℕ) (hC₀ : 1 ≤ C₀) (ε : ℝ) (hε : 0 < ε) :
    ∃ A₂ : ℝ, 0 < A₂ ∧ ∀ n : ℕ, 1 ≤ n →
      ((tauK (2 * C₀) n : ℝ) ^ 2) ≤ A₂ * (n : ℝ) ^ ε :=
  tau_sq_subpoly (2 * C₀) (by omega) ε hε

/-- Concrete Mathlib Multiplicative Large Sieve Interface (IK Thm 7.13)
    instantiated directly with `DirichletCharacter ℂ q` and `DirichletCharacter.IsPrimitive`
    over arbitrary finite families of primitive characters (closes ND-LEAN-902). -/
structure Lit_MultLargeSieve_Prim where
  C_ls : ℝ
  hC_ls : 0 < C_ls
  bound : ∀ (Q N : ℕ) (S : ∀ q : ℕ, Finset (DirichletCharacter ℂ q))
    (_hprim : ∀ q, ∀ χ ∈ S q, χ.IsPrimitive)
    (a : ℕ → ℂ),
    1 ≤ Q → 1 ≤ N →
    (∑ q ∈ Finset.Icc 1 Q,
      ∑ χ ∈ S q, ‖∑ n ∈ Finset.Icc 1 N, a n * χ n‖ ^ 2)
      ≤ C_ls * ((Q : ℝ) ^ 2 + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2

/-- Dyadic-shell restriction of the multiplicative large sieve to primitive characters
    of conductor R < q ≤ 2R (feeds Step 3 of P1 prop:term-full). -/
theorem mult_large_sieve_dyadic_shell
    (hLS : Lit_MultLargeSieve_Prim) (R N : ℕ) (hR : 1 ≤ R) (hN : 1 ≤ N)
    (S : ∀ q : ℕ, Finset (DirichletCharacter ℂ q))
    (hprim : ∀ q, ∀ χ ∈ S q, χ.IsPrimitive)
    (a : ℕ → ℂ) :
    (∑ q ∈ Finset.Ioc R (2 * R),
      ∑ χ ∈ S q, ‖∑ n ∈ Finset.Icc 1 N, a n * χ n‖ ^ 2)
      ≤ hLS.C_ls * (((2 * R : ℕ) : ℝ) ^ 2 + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  have hsub : Finset.Ioc R (2 * R) ⊆ Finset.Icc 1 (2 * R) := by
    intro q hq
    simp only [Finset.mem_Ioc, Finset.mem_Icc] at hq ⊢
    omega
  have hnonneg : ∀ q ∈ Finset.Icc 1 (2 * R),
      0 ≤ ∑ χ ∈ S q, ‖∑ n ∈ Finset.Icc 1 N, a n * χ n‖ ^ 2 := by
    intro q _
    refine Finset.sum_nonneg ?_
    intro χ _
    positivity
  calc
    (∑ q ∈ Finset.Ioc R (2 * R),
      ∑ χ ∈ S q, ‖∑ n ∈ Finset.Icc 1 N, a n * χ n‖ ^ 2)
        ≤ (∑ q ∈ Finset.Icc 1 (2 * R),
            ∑ χ ∈ S q, ‖∑ n ∈ Finset.Icc 1 N, a n * χ n‖ ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q hq _ => hnonneg q hq)
    _ ≤ hLS.C_ls * (((2 * R : ℕ) : ℝ) ^ 2 + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
          hLS.bound (2 * R) N S hprim a (by omega) hN

end Intake.Q11757
