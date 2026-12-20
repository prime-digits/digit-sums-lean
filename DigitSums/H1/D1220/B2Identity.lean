import Mathlib

/-!
# D1220.B2 — identity layer for Paper 1 v4.3 `thm:level-signed` (Theorem 1.1(b2))

Paper 1 v4.3, Section `sec:signed` (l.1001–1015), display `eq:mu-identity`:
with `m = μ 1_{[1,U]}`, `S = 1_□ 1_{[1,U]}`, `c = 1 * m - δ₁`, `b' = μ - m`,
```
  μ = 2m - m*m*1 + b'*(b'*1),
  λ = S*m + 1_□*m - 1*S*m*m - (λ - S*m)*c,
```
"where all factors in the last terms vanish up to `U`".

Everything here is proved in the commutative ring `ArithmeticFunction ℤ` from
`μ * ζ = 1` (Mathlib) and `λ * ζ = 1_□` (proved below), plus the vanishing statements.
No hypotheses.
-/

namespace D1220.B2

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta ArithmeticFunction.omega
  ArithmeticFunction.Omega

/-- Cutoff `f 1_{[1,U]}`. -/
def trunc (U : ℕ) (f : ArithmeticFunction ℤ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n ≤ U then f n else 0, by simp⟩

@[simp] lemma trunc_apply (U : ℕ) (f : ArithmeticFunction ℤ) (n : ℕ) :
    trunc U f n = if n ≤ U then f n else 0 := rfl

/-- Indicator of the nonzero squares, `1_□`. -/
def sqInd : ArithmeticFunction ℤ :=
  ⟨fun n => if n ≠ 0 ∧ IsSquare n then 1 else 0, by simp⟩

@[simp] lemma sqInd_apply (n : ℕ) : sqInd n = if n ≠ 0 ∧ IsSquare n then 1 else 0 := rfl

/-- `ζ` as an integer-valued arithmetic function. -/
notation "zetaZ" => ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ)

/-- The paper's `m = μ 1_{[1,U]}`. -/
def mU (U : ℕ) : ArithmeticFunction ℤ := trunc U μ
/-- The paper's `b' = μ - m`. -/
def bU (U : ℕ) : ArithmeticFunction ℤ := μ - mU U
/-- The paper's `S = 1_□ 1_{[1,U]}`. -/
def SU (U : ℕ) : ArithmeticFunction ℤ := trunc U sqInd
/-- The paper's `c = 1 * m - δ₁`. -/
def cU (U : ℕ) : ArithmeticFunction ℤ := zetaZ * mU U - 1

/-! ### `λ * 1 = 1_□` -/

lemma sum_neg_one_pow_range (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ i) = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd k with h | h
    · have h' : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr h
      simp only [h, h', if_true, if_false, pow_succ, Even.neg_one_pow h]; ring
    · have h' : Even (k + 1) := h.add_one
      have h'' : ¬ Even k := Nat.not_even_iff_odd.mpr h
      simp only [h', h'', if_true, if_false, pow_succ, Odd.neg_one_pow h]; ring

lemma isSquare_prime_pow_iff {p i : ℕ} (hp : p.Prime) : IsSquare (p ^ i) ↔ Even i := by
  constructor
  · rintro ⟨r, hr⟩
    have hr0 : r ∣ p ^ i := ⟨r, hr⟩
    obtain ⟨j, hj, hrj⟩ := (Nat.dvd_prime_pow hp).1 hr0
    rw [hrj, ← pow_add] at hr
    have := Nat.pow_right_injective hp.two_le hr
    exact ⟨j, this⟩
  · rintro ⟨j, hj⟩
    exact ⟨p ^ j, by rw [hj, pow_add]⟩

lemma isSquare_of_coprime_mul {m n : ℕ} (h : Nat.Coprime m n) (hs : IsSquare (m * n)) :
    IsSquare m := by
  obtain ⟨r, hr⟩ := hs
  have : m * n = r ^ 2 := by rw [hr]; ring
  obtain ⟨d, hd⟩ := _root_.exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr h) this
  exact ⟨d, by rw [hd]; ring⟩

lemma sqInd_isMultiplicative : sqInd.IsMultiplicative := by
  refine ⟨by simp, ?_⟩
  intro m n h
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  simp only [sqInd_apply, ne_eq, hm, hn, hmn, not_false_eq_true, true_and]
  by_cases hsm : IsSquare m <;> by_cases hsn : IsSquare n
  · obtain ⟨a, ha⟩ := id hsm; obtain ⟨b, hb⟩ := id hsn
    have : IsSquare (m * n) := ⟨a * b, by rw [ha, hb]; ring⟩
    simp [hsm, hsn, this]
  · have : ¬ IsSquare (m * n) := fun hh =>
      hsn (isSquare_of_coprime_mul h.symm (by rwa [mul_comm] at hh))
    simp [*]
  · have : ¬ IsSquare (m * n) := fun hh => hsm (isSquare_of_coprime_mul h hh)
    simp [*]
  · have : ¬ IsSquare (m * n) := fun hh => hsm (isSquare_of_coprime_mul h hh)
    simp [*]

/-- `λ * 1 = 1_□`. -/
theorem liouville_mul_zeta : liouville * zetaZ = sqInd := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _
    (isMultiplicative_liouville.mul (isMultiplicative_zeta.natCast)) _ sqInd_isMultiplicative]
  intro p k hp
  rw [coe_mul_zeta_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have : ∀ i ∈ Finset.range (k + 1), liouville (p ^ i) = (-1 : ℤ) ^ i := by
    intro i _
    rw [liouville_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp]
  rw [Finset.sum_congr rfl this, sum_neg_one_pow_range, sqInd_apply]
  simp [isSquare_prime_pow_iff hp, hp.ne_zero]

/-- `λ = 1_□ * μ`, i.e. `λ(n) = Σ_{d² | n} μ(n/d²)`. -/
theorem liouville_eq_sq_mul_moebius : liouville = sqInd * (μ : ArithmeticFunction ℤ) := by
  calc liouville = liouville * (zetaZ * μ) := by
          rw [mul_comm zetaZ, moebius_mul_coe_zeta, mul_one]
    _ = sqInd * μ := by rw [← mul_assoc, liouville_mul_zeta]

/-! ### `eq:mu-identity` -/

/-- `eq:mu-identity`, Möbius: `μ = 2m - m*m*1 + b'*(b'*1)`. -/
theorem mu_identity (U : ℕ) :
    (μ : ArithmeticFunction ℤ) = 2 * mU U - mU U * mU U * zetaZ + bU U * (bU U * zetaZ) := by
  have h : (μ : ArithmeticFunction ℤ) * zetaZ = 1 := moebius_mul_coe_zeta
  unfold bU
  linear_combination (2 * mU U - (μ : ArithmeticFunction ℤ)) * h

/-- `eq:mu-identity`, Liouville: `λ = S*m + 1_□*m - 1*S*m*m - (λ - S*m)*c`. -/
theorem liouville_identity (U : ℕ) :
    liouville = SU U * mU U + sqInd * mU U - zetaZ * SU U * mU U * mU U
      - (liouville - SU U * mU U) * cU U := by
  have h := liouville_mul_zeta
  unfold cU
  linear_combination (mU U) * h

/-! ### "all factors in the last terms vanish up to `U`" -/

lemma bU_vanish (U n : ℕ) (hn : n ≤ U) : bU U n = 0 := by
  simp [bU, mU, hn]

lemma mU_support (U n : ℕ) (hn : U < n) : mU U n = 0 := by
  simp [mU, show ¬ n ≤ U by omega]

lemma SU_support (U n : ℕ) (hn : U < n) : SU U n = 0 := by
  simp [SU, show ¬ n ≤ U by omega]

/-- Convolutions of cut functions agree with the uncut ones up to `U`. -/
lemma mul_trunc_eq (U n : ℕ) (hn : n ≤ U) (f g : ArithmeticFunction ℤ) :
    (trunc U f * trunc U g) n = (f * g) n := by
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Nat.mem_divisorsAntidiagonal.mp hx
  have h1 : x.1 ≤ U := le_trans (Nat.le_of_dvd (by omega) ⟨x.2, hx'.1.symm⟩) hn
  have h2 : x.2 ≤ U := le_trans (Nat.le_of_dvd (by omega) ⟨x.1, by rw [mul_comm]; exact hx'.1.symm⟩) hn
  simp [h1, h2]

lemma zeta_mul_trunc_eq (U n : ℕ) (hn : n ≤ U) (f : ArithmeticFunction ℤ) :
    (zetaZ * trunc U f) n = (zetaZ * f) n := by
  rw [coe_zeta_mul_apply, coe_zeta_mul_apply]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : d ≤ U := le_trans (Nat.divisor_le hd) hn
  simp [this]

lemma cU_vanish (U n : ℕ) (_hn1 : 1 ≤ n) (hn : n ≤ U) : cU U n = 0 := by
  have h1 : (zetaZ * mU U) n = (zetaZ * μ) n := zeta_mul_trunc_eq U n hn μ
  have h2 : (zetaZ * (μ : ArithmeticFunction ℤ)) = 1 := by rw [mul_comm]; exact moebius_mul_coe_zeta
  simp only [cU, sub_apply, h1, h2, sub_self]

lemma liouville_sub_vanish (U n : ℕ) (hn : n ≤ U) :
    (liouville - SU U * mU U) n = 0 := by
  rw [sub_apply, SU, mU, mul_trunc_eq U n hn, ← liouville_eq_sq_mul_moebius, sub_self]

/-! ### Type II shape: every term of `b' * (b' * 1)` and `(λ - S m) * c` has two factors `> U` -/

/-- `(f * g)(n) = Σ_{u v = n, U < u, U < v} f(u) g(v)` when `f, g` vanish on `[1,U]`. -/
lemma mul_apply_of_vanish (U n : ℕ) (f g : ArithmeticFunction ℤ)
    (hf : ∀ k, k ≤ U → f k = 0) (hg : ∀ k, 1 ≤ k → k ≤ U → g k = 0) :
    (f * g) n = ∑ x ∈ (Nat.divisorsAntidiagonal n).filter (fun x => U < x.1 ∧ U < x.2),
      f x.1 * g x.2 := by
  rw [ArithmeticFunction.mul_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Nat.mem_divisorsAntidiagonal.mp hx
  have h2 : 1 ≤ x.2 := Nat.pos_of_ne_zero (fun h => by simp [h] at hx'; omega)
  split_ifs with h
  · rfl
  · rcases not_and_or.mp h with h | h
    · rw [hf _ (by omega), zero_mul]
    · rw [hg _ h2 (by omega), mul_zero]

lemma bU_zeta_vanish (U k : ℕ) (_hk1 : 1 ≤ k) (hk : k ≤ U) : (bU U * zetaZ) k = 0 := by
  rw [coe_mul_zeta_apply]
  exact Finset.sum_eq_zero fun d hd => bU_vanish U d (le_trans (Nat.divisor_le hd) hk)

/-- Möbius Type II term: `b'*(b'*1)(n) = Σ_{uv=n, u>U, v>U} b'(u)(b'*1)(v)`. -/
theorem mu_typeII_shape (U n : ℕ) :
    (bU U * (bU U * zetaZ)) n =
      ∑ x ∈ (Nat.divisorsAntidiagonal n).filter (fun x => U < x.1 ∧ U < x.2),
        bU U x.1 * (bU U * zetaZ) x.2 :=
  mul_apply_of_vanish U n _ _ (fun k hk => bU_vanish U k hk)
    (fun k hk1 hk => bU_zeta_vanish U k hk1 hk)

/-- Liouville Type II term: `(λ - Sm)*c(n) = Σ_{uv=n, u>U, v>U} (λ - Sm)(u) c(v)`. -/
theorem liouville_typeII_shape (U n : ℕ) :
    ((liouville - SU U * mU U) * cU U) n =
      ∑ x ∈ (Nat.divisorsAntidiagonal n).filter (fun x => U < x.1 ∧ U < x.2),
        (liouville - SU U * mU U) x.1 * cU U x.2 :=
  mul_apply_of_vanish U n _ _ (fun k hk => liouville_sub_vanish U k hk)
    (fun k hk1 hk => cU_vanish U k hk1 hk)

end D1220.B2
