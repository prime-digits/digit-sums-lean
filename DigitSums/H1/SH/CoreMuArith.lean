import DigitSums.H1.SH.CoreLam
/-!
# Core estimate of `prop:small-height` for `f = μ`: arithmetic identities

Paper 1 v4.3, proof of `prop:small-height`, Steps 2–3 for `μ`:

* `moebius_split`: `μ(n) = ∑_{g ∣ s} 1_{g ∣ n, (n/g, s) = 1} μ(g) μ(n/g)` (only `g = (n, s)` can
  contribute; this is the decomposition `n = g m`, `g = (n, s^∞)`, of Step 2);
* `step2_sum`: the corresponding rewriting of the inner sum of `CoreSum μ` as a sum over `g ∣ s`
  of sums over `m` coprime to `s` with twist `e(h' m / (s/g))`;
* `moebius_coprime_eq`: `μ · 1_{(·, P) = 1} = h_P * μ` with `h_P = 1_{P^∞}` (Dirichlet
  convolution; checked on prime powers), and `conv_sum`, the resulting identity
  `∑_m μ(m) 1_{(m,P)=1} λ(m) G(m) = ∑_{d ∣ P^∞} λ(d) ∑_k μ(k) λ(k) G(dk)` for a completely
  multiplicative `λ`.
-/

open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable section

namespace DigitSums.H1.SH

open DigitSums.H1.Spec (e)

namespace CoreMu

open Classical

/-- `d ∣ P^∞`: every prime factor of `d` divides `P`. -/
def Sm (P d : ℕ) : Prop := ∀ p, p.Prime → p ∣ d → p ∣ P

/-- `h_P = 1_{n ≥ 1, n ∣ P^∞}`. -/
def hP (P : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n ≠ 0 ∧ Sm P n then 1 else 0, by simp⟩

/-- `c_P = 1_{n ≥ 1, (n, P) = 1}`. -/
def cP (P : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n ≠ 0 ∧ Nat.Coprime n P then 1 else 0, by simp⟩

lemma hP_apply (P n : ℕ) : hP P n = if n ≠ 0 ∧ Sm P n then 1 else 0 := rfl
lemma cP_apply (P n : ℕ) : cP P n = if n ≠ 0 ∧ Nat.Coprime n P then 1 else 0 := rfl

lemma Sm_mul_iff (P m n : ℕ) : Sm P (m * n) ↔ Sm P m ∧ Sm P n := by
  constructor
  · intro h
    exact ⟨fun p hp hpm => h p hp (dvd_mul_of_dvd_left hpm n),
      fun p hp hpn => h p hp (dvd_mul_of_dvd_right hpn m)⟩
  · rintro ⟨h1, h2⟩ p hp hpmn
    rcases (Nat.Prime.dvd_mul hp).1 hpmn with h | h
    · exact h1 p hp h
    · exact h2 p hp h

lemma isMultiplicative_hP (P : ℕ) : (hP P).IsMultiplicative := by
  refine ⟨?_, fun {m n} _ => ?_⟩
  · simp only [hP_apply]
    rw [if_pos ⟨one_ne_zero, fun p hp h => absurd (Nat.le_of_dvd one_pos h) (by
      have := hp.two_le; omega)⟩]
  · by_cases hm0 : m = 0
    · simp [hP_apply, hm0]
    by_cases hn0 : n = 0
    · simp [hP_apply, hn0]
    by_cases h1 : Sm P m <;> by_cases h2 : Sm P n <;>
      simp [hP_apply, hm0, hn0, h1, h2, Sm_mul_iff]

lemma isMultiplicative_cP (P : ℕ) : (cP P).IsMultiplicative := by
  refine ⟨?_, fun {m n} _ => ?_⟩
  · simp [cP_apply]
  · by_cases hm0 : m = 0
    · simp [cP_apply, hm0]
    by_cases hn0 : n = 0
    · simp [cP_apply, hn0]
    simp only [cP_apply, mul_ne_zero_iff, Nat.coprime_mul_iff_left, ne_eq, hm0, hn0,
      not_false_eq_true, true_and]
    by_cases h1 : Nat.Coprime m P <;> by_cases h2 : Nat.Coprime n P
    · rw [if_pos ⟨h1, h2⟩, if_pos h2, if_pos h1]; norm_num
    · rw [if_neg (fun h => h2 h.2), if_neg h2, mul_zero]
    · rw [if_neg (fun h => h1 h.1), if_pos h2, if_neg h1]; norm_num
    · rw [if_neg (fun h => h1 h.1), if_neg h2, mul_zero]

lemma Sm_prime_pow (P p i : ℕ) (hp : p.Prime) (hi : i ≠ 0) : Sm P (p ^ i) ↔ p ∣ P := by
  constructor
  · intro h; exact h p hp (dvd_pow_self p hi)
  · intro h r hr hrd
    rw [(Nat.prime_dvd_prime_iff_eq hr hp).1 (hr.dvd_of_dvd_pow hrd)]; exact h

/-- `(μ · c_P) * ζ = h_P`. -/
lemma moebius_pmul_mul_zeta (P : ℕ) :
    ((μ : ArithmeticFunction ℤ).pmul (cP P)) * (ζ : ArithmeticFunction ℤ) = hP P := by
  have hf : ((μ : ArithmeticFunction ℤ).pmul (cP P)).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_moebius.pmul (isMultiplicative_cP P)
  have hz : (ζ : ArithmeticFunction ℤ).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_zeta.natCast
  refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ (hf.mul hz) _
    (isMultiplicative_hP P)).2 fun p i hp => ?_
  rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [hP_apply, cP_apply]
    intro r hr h; exact absurd (Nat.le_of_dvd one_pos h) (by have := hr.two_le; omega)
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have h2 : ∀ j ∈ range k, ((μ : ArithmeticFunction ℤ).pmul (cP P)) (p ^ (j + 1 + 1)) = 0 := by
    intro j _
    rw [ArithmeticFunction.pmul_apply, ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
    simp
  rw [Finset.sum_eq_zero h2, zero_add]
  simp only [ArithmeticFunction.pmul_apply, pow_one, pow_zero, zero_add,
    ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp, cP_apply,
    hP_apply, Sm_prime_pow P p (k + 1) hp (by omega)]
  have hp0 : p ≠ 0 := hp.ne_zero
  by_cases hpP : p ∣ P
  · have : ¬ Nat.Coprime p P := fun h => (Nat.Prime.coprime_iff_not_dvd hp).1 h hpP
    simp [this, hpP, hp0]
  · have : Nat.Coprime p P := (Nat.Prime.coprime_iff_not_dvd hp).2 hpP
    simp only [hpP, hp0, ne_eq, not_false_eq_true, true_and, and_false, ite_false]
    rw [if_pos this]; norm_num

/-- **`μ · 1_{(·,P)=1} = 1_{P^∞} * μ`.** -/
theorem moebius_coprime_eq (P : ℕ) :
    (μ : ArithmeticFunction ℤ).pmul (cP P) = hP P * (μ : ArithmeticFunction ℤ) := by
  rw [← moebius_pmul_mul_zeta, mul_assoc]
  have : ((ζ : ArithmeticFunction ℤ) * (μ : ArithmeticFunction ℤ)) = 1 := by
    have := ArithmeticFunction.coe_zeta_mul_coe_moebius (R := ℤ)
    simpa using this
  rw [this, mul_one]

/-- Pointwise form: for `m ≥ 1`, `μ(m) 1_{(m,P)=1} = ∑_{dk = m} h_P(d) μ(k)`. -/
lemma moebius_coprime_pointwise (P m : ℕ) (hm : m ≠ 0) :
    ((μ m : ℤ) : ℝ) * (if Nat.Coprime m P then 1 else 0)
      = ∑ p ∈ m.divisorsAntidiagonal, ((hP P p.1 : ℤ) : ℝ) * ((μ p.2 : ℤ) : ℝ) := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f m) (moebius_coprime_eq P)
  simp only [ArithmeticFunction.pmul_apply, ArithmeticFunction.mul_apply, cP_apply] at h
  have h' := congrArg (fun z : ℤ => (z : ℝ)) h
  push_cast at h'
  rw [← h']
  by_cases hc : Nat.Coprime m P
  · simp [hc, hm]
  · simp [hc]

/-- **The convolution identity** (Step 3 for `μ`): for a completely multiplicative `λ`,
`∑_{m ≤ Z} μ(m) 1_{(m,P)=1} λ(m) G(m) = ∑_{d ≤ Z} h_P(d) λ(d) ∑_{k ≤ Z/d} μ(k) λ(k) G(dk)`. -/
theorem conv_sum (P Z : ℕ) (lam : ℕ → ℂ) (hlam : ∀ m n, lam (m * n) = lam m * lam n)
    (G : ℕ → ℂ) :
    ∑ m ∈ Icc 1 Z, (μ m : ℂ) * (if Nat.Coprime m P then 1 else 0) * lam m * G m
      = ∑ d ∈ Icc 1 Z, ((hP P d : ℤ) : ℂ) * lam d *
          ∑ k ∈ Icc 1 (Z / d), (μ k : ℂ) * lam k * G (d * k) := by
  have h1 : ∀ m ∈ Icc 1 Z, (μ m : ℂ) * (if Nat.Coprime m P then 1 else 0) * lam m * G m
      = ((∑ p ∈ m.divisorsAntidiagonal, ((hP P p.1 : ℤ) : ℝ) * ((μ p.2 : ℤ) : ℝ) : ℝ) : ℂ)
          * lam m * G m := by
    intro m hm
    have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.1 hm).1; omega
    rw [← moebius_coprime_pointwise P m hm0]
    push_cast
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, VaughanAux.sum_conv Z (fun d => ((hP P d : ℤ) : ℝ))
    (fun k => ((μ k : ℤ) : ℝ)) lam hlam G]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

lemma hP_nonneg (P d : ℕ) : 0 ≤ ((hP P d : ℤ) : ℝ) := by
  rw [hP_apply]; split_ifs <;> norm_num

lemma norm_hP_le (P d : ℕ) : ‖((hP P d : ℤ) : ℂ)‖ ≤ if Sm P d then 1 else 0 := by
  rw [hP_apply]; split_ifs with h1 h2 <;> simp_all

/-! ### Step 2: `n = g m`, `g = (n, s)` -/

lemma moebius_split (s n : ℕ) (hs : s ≠ 0) (hn : n ≠ 0) :
    (μ n : ℤ) = ∑ g ∈ s.divisors,
      if g ∣ n ∧ Nat.Coprime (n / g) s then μ g * μ (n / g) else 0 := by
  set g0 := Nat.gcd n s with hg0
  have hg0s : g0 ∈ s.divisors := Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right n s, hs⟩
  have huniq : ∀ g ∈ s.divisors, g ∣ n → Nat.Coprime (n / g) s → g = g0 := by
    intro g hg hgn hcop
    have hgs := Nat.dvd_of_mem_divisors hg
    obtain ⟨m, rfl⟩ := hgn
    have hg0' : g ≠ 0 := by rintro rfl; simp at hn
    rw [Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hg0')] at hcop
    rw [hg0]
    obtain ⟨t, rfl⟩ := hgs
    rw [Nat.gcd_mul_left]
    have : Nat.gcd m t = 1 := Nat.Coprime.coprime_dvd_right (dvd_mul_left t g) hcop
    rw [this, mul_one]
  rw [Finset.sum_eq_single g0]
  · have hg0n : g0 ∣ n := Nat.gcd_dvd_left n s
    have hg0pos : 0 < g0 := Nat.gcd_pos_of_pos_left s (Nat.pos_of_ne_zero hn)
    split_ifs with h
    · obtain ⟨m, hm⟩ := hg0n
      have hm' : n / g0 = m := by rw [hm, Nat.mul_div_cancel_left m hg0pos]
      rw [hm'] at h ⊢
      have hcop : Nat.Coprime g0 m :=
        Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right n s) h.2.symm
      conv_lhs => rw [hm]
      exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
    · -- `n` is not squarefree
      have hnc : ¬ Nat.Coprime (n / g0) s := fun hc => h ⟨hg0n, hc⟩
      obtain ⟨p, hp, hp1, hp2⟩ := Nat.Prime.not_coprime_iff_dvd.1 hnc
      have hpn : p ∣ n := hp1.trans (Nat.div_dvd_of_dvd hg0n)
      have hpg : p ∣ g0 := Nat.dvd_gcd hpn hp2
      have hpp : p * p ∣ n := by
        obtain ⟨m, hm⟩ := hg0n
        have hm' : n / g0 = m := by rw [hm, Nat.mul_div_cancel_left m hg0pos]
        rw [hm'] at hp1
        rw [hm]; exact Nat.mul_dvd_mul hpg hp1
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree]
      intro hsq
      exact hp.one_lt.ne' (Nat.isUnit_iff.1 (hsq p hpp))
  · intro g hg hne
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hne (huniq g hg h1 h2)
  · intro h; exact absurd hg0s h

/-- **Step 2 for `μ`**: the inner sum for one modulus `q`, split by `g = (n, s)`. -/
theorem step2_sum (X q a s : ℕ) (hs : s ≠ 0) (h : ℤ) (F : ℕ → ℂ) :
    ∑ n ∈ Icc 1 X, (if n ≡ a [MOD q] then (μ n : ℂ) * F n * e ((h : ℝ) * n / s) else 0)
      = ∑ g ∈ s.divisors, (μ g : ℂ) * ∑ m ∈ Icc 1 (X / g),
          (if g * m ≡ a [MOD q] ∧ Nat.Coprime m s then
            (μ m : ℂ) * F (g * m) * e ((h : ℝ) * m / ((s / g : ℕ) : ℝ)) else 0) := by
  have hstep : ∀ n ∈ Icc 1 X,
      (if n ≡ a [MOD q] then (μ n : ℂ) * F n * e ((h : ℝ) * n / s) else 0)
        = ∑ g ∈ s.divisors, if g ∣ n ∧ Nat.Coprime (n / g) s then
            (μ g : ℂ) * ((if g * (n / g) ≡ a [MOD q] then (μ (n / g) : ℂ) * F (g * (n / g)) *
              e ((h : ℝ) * (n / g : ℕ) / ((s / g : ℕ) : ℝ)) else 0)) else 0 := by
    intro n hn
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.1 hn).1; omega
    have hsplit := moebius_split s n hs hn0
    by_cases hc : n ≡ a [MOD q]
    · rw [if_pos hc, hsplit]
      push_cast
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g hg => ?_
      split_ifs with h1 h2
      · have hgs := Nat.dvd_of_mem_divisors hg
        have hg0 : g ≠ 0 := by rintro rfl; simp at hgs; exact hs hgs
        have hgn : g * (n / g) = n := Nat.mul_div_cancel' h1.1
        rw [hgn]
        have he : (h : ℝ) * (n / g : ℕ) / ((s / g : ℕ) : ℝ) = (h : ℝ) * n / s := by
          rw [Nat.cast_div h1.1 (by exact_mod_cast hg0), Nat.cast_div hgs (by exact_mod_cast hg0)]
          have : (g : ℝ) ≠ 0 := by exact_mod_cast hg0
          field_simp
        rw [he]; ring
      · exfalso; apply h2; rw [Nat.mul_div_cancel' h1.1]; exact hc
      · simp
    · rw [if_neg hc]
      symm
      refine Finset.sum_eq_zero fun g _ => ?_
      split_ifs with h1 h2
      · exfalso; apply hc; rw [Nat.mul_div_cancel' h1.1] at h2; exact h2
      · simp
      · rfl
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hgs := Nat.dvd_of_mem_divisors hg
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hgs (Nat.pos_of_ne_zero hs)
  rw [Finset.mul_sum]
  -- reindex `n = g m`
  rw [← Finset.sum_filter]
  have hset : (Icc 1 X).filter (fun n => g ∣ n ∧ Nat.Coprime (n / g) s)
      = ((Icc 1 (X / g)).filter (fun m => Nat.Coprime m s)).image (g * ·) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hn1, hnX⟩, ⟨m, rfl⟩, hc⟩
      rw [Nat.mul_div_cancel_left m hg0] at hc
      refine ⟨m, ⟨⟨?_, ?_⟩, hc⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp at hn1
        · exact hm
      · rw [Nat.le_div_iff_mul_le hg0, mul_comm]; exact hnX
    · rintro ⟨m, ⟨⟨hm1, hmX⟩, hc⟩, rfl⟩
      refine ⟨⟨Nat.one_le_iff_ne_zero.2 (mul_ne_zero hg0.ne' (by omega)), ?_⟩, dvd_mul_right g m,
        by rw [Nat.mul_div_cancel_left m hg0]; exact hc⟩
      rw [Nat.le_div_iff_mul_le hg0, mul_comm] at hmX; exact hmX
  rw [hset, Finset.sum_image fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hg0 hxy,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Nat.mul_div_cancel_left m hg0]
  by_cases hc : Nat.Coprime m s
  · by_cases hcg : g * m ≡ a [MOD q]
    · simp [hc, hcg]
    · simp [hc, hcg]
  · simp [hc]

end CoreMu

end DigitSums.H1.SH
