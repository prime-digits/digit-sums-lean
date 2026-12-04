import DigitSums.D5TheoremS

/-!
# D5, Section 9: the assembly of Theorem S (package B6, second file)

Paper: `papers/D5-prime-plus-integer/prime_plus_integer_every_n.tex` (staged copy in
`notes/round4-2026-11-25/papers-staging/D5-prime-plus-integer/`), Section `sec:sqfreesummand`,
Theorem S (environment `thmE`) and its proof. Proposition F_q and the large frequencies are in
`DigitSums.D5TheoremS`.

Main results:
* `theoremS_of : P2C C₂ → 0 ≤ C₂ → SiegelWalfisz → D5TheoremS.TheoremS` (Theorem S as printed);
* `theoremS_of_published : VinogradovDavenport → SiegelWalfisz → D5TheoremS.TheoremS`.

The steps of the paper's proof, in order: the classes `u ≡ r_d (mod q_d)` (`mem_class`,
`wq_class`, `rd_coprime`); the Möbius expansion `Aw_eq` (from `μ²(m) = Σ_{d odd, d²∣m} μ(d)`);
the prime powers `T_ge`; the `d` outside `𝒟 = {d ≤ L² odd, (d,n) = 1}` (`rest_le`); one modulus
(`Bd_eq_integral`, `Bd_approx`: Proposition F_q near `0`, Propositions B, B′ elsewhere); the
singular series (`sing_series`: `≥ 0.736 - 2/√D₀`, from the Euler product `euler_Sprimes`, the tail
`tail_le` and `prod_odd_primes_ge`); the sum over `d` (`sum_lower`); the bound for one `n`
(`core_S`); the large-`L` conditions (`condsS_at_L`, `coefA_le`, `coefB_le`, `ev_condA`); and
Siegel–Walfisz for every `q_d` (`sw_general`).

Differences from the paper's proof (none weakens the statement): for even `n` the modulus is
`q_d = 2d²` (odd `u` only) instead of `d²`, so the even prime powers never enter; the singular
series is bounded below by `0.736` (the paper: `0.7479…`), which leaves the final constant
`0.0508 > 1/20`; the terms with `(d, n) > 1` are bounded by `(D₀ + 1)L²` and those with `d > D₀`
by `2Ln/D₀`.

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

namespace DigitSums.D5TheoremS2

open Finset Real ArithmeticFunction DigitSums Chebyshev

/-! ## The singular series -/

/-- `f(d) = 1/φ(d²)` as an arithmetic function. -/
noncomputable def fphi : ArithmeticFunction ℝ :=
  ⟨fun d => if d = 0 then 0 else 1 / (Nat.totient (d ^ 2) : ℝ), by simp⟩

theorem fphi_apply {d : ℕ} (hd : d ≠ 0) : fphi d = 1 / (Nat.totient (d ^ 2) : ℝ) := by
  show (if d = 0 then 0 else _) = _
  rw [if_neg hd]

theorem fphi_mult : fphi.IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by rw [fphi_apply one_ne_zero]; simp, fun {m n} hm hn hmn => ?_⟩
  rw [fphi_apply (mul_ne_zero hm hn), fphi_apply hm, fphi_apply hn, mul_pow,
    Nat.totient_mul (Nat.Coprime.pow 2 2 hmn), Nat.cast_mul, one_div_mul_one_div]

theorem totient_sq_prime {p : ℕ} (hp : p.Prime) :
    (Nat.totient (p ^ 2) : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by
  rw [Nat.totient_prime_pow hp (by norm_num)]
  have : 1 ≤ p := hp.one_lt.le
  push_cast [Nat.cast_sub this]; ring

theorem fphi_prime {p : ℕ} (hp : p.Prime) : fphi p = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  rw [fphi_apply hp.ne_zero, totient_sq_prime hp]

/-- The odd squarefree `d ≤ D` coprime to `n`. -/
def Dset (n D : ℕ) : Finset ℕ :=
  (range (D + 1)).filter (fun d => d % 2 = 1 ∧ Nat.Coprime d n ∧ Squarefree d)

/-- The odd primes `p ≤ D` not dividing `n`. -/
def Sprimes (n D : ℕ) : Finset ℕ :=
  (range (D + 1)).filter (fun p => p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ n)

theorem Sprimes_prime {n D p : ℕ} (hp : p ∈ Sprimes n D) : p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ n := by
  unfold Sprimes at hp; rw [mem_filter] at hp; exact hp.2

theorem prime_dvd_prod_Sprimes {n D k : ℕ} (hk : k.Prime) (h : k ∣ ∏ p ∈ Sprimes n D, p) :
    k ∈ Sprimes n D := by
  obtain ⟨p, hp, hkp⟩ := (hk.prime.dvd_finsetProd_iff _).1 h
  rwa [(Nat.prime_dvd_prime_iff_eq hk (Sprimes_prime hp).1).1 hkp]

theorem squarefree_P (n D : ℕ) : Squarefree (∏ p ∈ Sprimes n D, p) := by
  have h1 := Nat.squarefree_prod_primeFactors (∏ p ∈ Sprimes n D, p)
  rwa [Nat.primeFactors_prod (fun p hp => (Sprimes_prime hp).1)] at h1

theorem P_ne_zero (n D : ℕ) : ∏ p ∈ Sprimes n D, p ≠ 0 :=
  prod_ne_zero_iff.2 fun p hp => (Sprimes_prime hp).1.ne_zero

theorem dvd_P_props {n D d : ℕ} (hdP : d ∣ ∏ p ∈ Sprimes n D, p) :
    d % 2 = 1 ∧ Nat.Coprime d n ∧ Squarefree d := by
  refine ⟨?_, ?_, (squarefree_P n D).squarefree_of_dvd hdP⟩
  · by_contra h2
    have h2d : 2 ∣ d := by omega
    exact (Sprimes_prime (prime_dvd_prod_Sprimes Nat.prime_two (h2d.trans hdP))).2.1 rfl
  · refine Nat.coprime_of_dvd fun k hk hkd hkn => ?_
    exact (Sprimes_prime (prime_dvd_prod_Sprimes hk (hkd.trans hdP))).2.2 hkn

theorem Dset_eq (n D : ℕ) :
    Dset n D = (∏ p ∈ Sprimes n D, p).divisors.filter (· ≤ D) := by
  have hP0 := P_ne_zero n D
  ext d
  simp only [Dset, mem_filter, mem_range, Nat.mem_divisors]
  constructor
  · rintro ⟨hdD, hodd, hcop, hsq⟩
    refine ⟨⟨?_, hP0⟩, by omega⟩
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    refine prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    simp only [Sprimes, mem_filter, mem_range]
    refine ⟨?_, hpp, ?_, ?_⟩
    · have := Nat.le_of_dvd (by omega) hpd; omega
    · rintro rfl; omega
    · intro hpn
      have := Nat.dvd_one.mp ((Nat.Coprime.gcd_eq_one hcop) ▸ Nat.dvd_gcd hpd hpn)
      exact hpp.one_lt.ne' this
  · rintro ⟨⟨hdP, -⟩, hdD⟩
    obtain ⟨h1, h2, h3⟩ := dvd_P_props hdP
    exact ⟨by omega, h1, h2, h3⟩

/-- Euler's product: `Σ_{d ∣ P} μ(d) f(d) = ∏_{p ∈ S} (1 - 1/(p(p-1)))`. -/
theorem euler_Sprimes (n D : ℕ) :
    ∑ d ∈ (∏ p ∈ Sprimes n D, p).divisors, (moebius d : ℝ) * fphi d =
      ∏ p ∈ Sprimes n D, (1 - 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
  have hP0 : ∏ p ∈ Sprimes n D, p ≠ 0 :=
    prod_ne_zero_iff.2 fun p hp => (Sprimes_prime hp).1.ne_zero
  rw [← fphi_mult.prodPrimeFactors_one_sub fphi hP0,
    Nat.primeFactors_prod (fun p hp => (Sprimes_prime hp).1)]
  refine prod_congr rfl fun p hp => ?_
  rw [fphi_prime (Sprimes_prime hp).1]

/-- For odd squarefree `d ≥ 1`: `φ(d²) ≥ d√d`. -/
theorem totient_sq_ge {d : ℕ} (hd : d % 2 = 1) (hsq : Squarefree d) :
    (d : ℝ) * Real.sqrt d ≤ (Nat.totient (d ^ 2) : ℝ) := by
  have hd0 : d ≠ 0 := by omega
  set Q := ∏ p ∈ d.primeFactors, (p - 1) with hQ
  have h1 := Nat.totient_mul_prod_primeFactors (d ^ 2)
  rw [Nat.primeFactors_pow d two_ne_zero, Nat.prod_primeFactors_of_squarefree hsq, ← hQ] at h1
  have h2 : Nat.totient (d ^ 2) = d * Q := by
    have : Nat.totient (d ^ 2) * d = (d * Q) * d := by rw [h1]; ring
    exact Nat.eq_of_mul_eq_mul_right (by omega) this
  have h3 : d ≤ Q ^ 2 := by
    rw [hQ, ← prod_pow]
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
    refine prod_le_prod' fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      rintro rfl; have := Nat.dvd_of_mem_primeFactors hp; omega
    have hp3 : 3 ≤ p := by have := hpp.two_le; omega
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    nlinarith
  rw [h2]; push_cast
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
  have : Real.sqrt d ≤ Real.sqrt ((Q : ℝ) ^ 2) := Real.sqrt_le_sqrt (by exact_mod_cast h3)
  rwa [Real.sqrt_sq (Nat.cast_nonneg Q)] at this

theorem fphi_le {d : ℕ} (hd : d % 2 = 1) (hsq : Squarefree d) :
    fphi d ≤ 1 / ((d : ℝ) * Real.sqrt d) := by
  have hd0 : d ≠ 0 := by omega
  have hpos : 0 < (d : ℝ) * Real.sqrt d := by
    have : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
    positivity
  rw [fphi_apply hd0]
  exact one_div_le_one_div_of_le hpos (totient_sq_ge hd hsq)

theorem fphi_le_inv {d : ℕ} (hd : d % 2 = 1) (hsq : Squarefree d) : fphi d ≤ 1 / (d : ℝ) := by
  refine (fphi_le hd hsq).trans ?_
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have h2 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 h1
  exact one_div_le_one_div_of_le (by linarith) (by nlinarith)

theorem fphi_nonneg (d : ℕ) : 0 ≤ fphi d := by
  by_cases hd : d = 0
  · rw [hd, ArithmeticFunction.map_zero]
  · rw [fphi_apply hd]; positivity

/-- `1/(d√d) ≤ 2/√(d-1) - 2/√d` for `d ≥ 2`. -/
theorem inv_pow_three_halves_le {d : ℕ} (hd : 2 ≤ d) :
    1 / ((d : ℝ) * Real.sqrt d) ≤ 2 / Real.sqrt ((d : ℝ) - 1) - 2 / Real.sqrt d := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set a := Real.sqrt ((d : ℝ) - 1)
  set b := Real.sqrt (d : ℝ)
  have ha : 1 ≤ a := Real.one_le_sqrt.2 hd1
  have ha2 : a ^ 2 = (d : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = (d : ℝ) := Real.sq_sqrt (by linarith)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have hb : 0 < b := by linarith
  have hd' : (d : ℝ) = b ^ 2 := hb2.symm
  rw [hd', div_sub_div _ _ (by linarith) hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  have hba : (b - a) * (b + a) = 1 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hab) hb.le, mul_pos hb hb, mul_pos (mul_pos hb hb) hb]

theorem sum_Ioc_tail {D : ℕ} (hD : 1 ≤ D) :
    ∀ N : ℕ, ∑ d ∈ Ioc D (D + N), 1 / ((d : ℝ) * Real.sqrt d) ≤
      2 / Real.sqrt D - 2 / Real.sqrt ((D + N : ℕ) : ℝ) := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show D + (N + 1) = (D + N) + 1 by ring, sum_Ioc_succ_top (by omega)]
    have h := inv_pow_three_halves_le (d := D + N + 1) (by omega)
    have e : ((D + N + 1 : ℕ) : ℝ) - 1 = ((D + N : ℕ) : ℝ) := by push_cast; ring
    rw [e] at h
    linarith

/-- The tail `Σ_{d ∣ P, d > D} 1/φ(d²) ≤ 2/√D`. -/
theorem tail_le (n : ℕ) {D : ℕ} (hD : 1 ≤ D) :
    ∑ d ∈ (∏ p ∈ Sprimes n D, p).divisors.filter (fun d => ¬ d ≤ D), fphi d ≤
      2 / Real.sqrt D := by
  set P := ∏ p ∈ Sprimes n D, p
  have hP0 : P ≠ 0 := prod_ne_zero_iff.2 fun p hp => (Sprimes_prime hp).1.ne_zero
  have hsub : P.divisors.filter (fun d => ¬ d ≤ D) ⊆ Ioc D (D + P) := by
    intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hP0) hd.1.1
    simp only [mem_Ioc]; omega
  calc ∑ d ∈ P.divisors.filter (fun d => ¬ d ≤ D), fphi d
      ≤ ∑ d ∈ P.divisors.filter (fun d => ¬ d ≤ D), 1 / ((d : ℝ) * Real.sqrt d) := by
        refine sum_le_sum fun d hd => ?_
        simp only [mem_filter, Nat.mem_divisors] at hd
        obtain ⟨h1, -, h3⟩ := dvd_P_props hd.1.1
        exact fphi_le h1 h3
    _ ≤ ∑ d ∈ Ioc D (D + P), 1 / ((d : ℝ) * Real.sqrt d) :=
        sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => by positivity
    _ ≤ 2 / Real.sqrt D - 2 / Real.sqrt ((D + P : ℕ) : ℝ) := sum_Ioc_tail hD P
    _ ≤ 2 / Real.sqrt D := by
        have : 0 ≤ 2 / Real.sqrt ((D + P : ℕ) : ℝ) := by positivity
        linarith

theorem one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (a : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ a i)
    (h1 : ∀ i ∈ s, a i ≤ 1) : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have ih' := ih (fun j hj => h0 j (mem_insert_of_mem hj))
      (fun j hj => h1 j (mem_insert_of_mem hj))
    have hP0 : 0 ≤ ∏ j ∈ s, (1 - a j) :=
      prod_nonneg fun j hj => by linarith [h1 j (mem_insert_of_mem hj)]
    have hP1 : ∏ j ∈ s, (1 - a j) ≤ 1 :=
      prod_le_one₀ (fun j hj => by linarith [h1 j (mem_insert_of_mem hj)])
        (fun j hj => by linarith [h0 j (mem_insert_of_mem hj)])
    have ha0 := h0 i (mem_insert_self i s)
    have ha1 := h1 i (mem_insert_self i s)
    nlinarith

/-- `a(p) = 1/(p(p-1))`. -/
noncomputable def ap (p : ℕ) : ℝ := 1 / ((p : ℝ) * ((p : ℝ) - 1))

theorem ap_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ ap p := by
  unfold ap
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
  positivity

theorem ap_le_one {p : ℕ} (hp : 2 ≤ p) : ap p ≤ 1 := by
  unfold ap
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp
  rw [div_le_one (by nlinarith)]; nlinarith

theorem sum_ap_Ico (N : ℕ) : ∑ m ∈ Ico 53 (53 + N), ap m = 1 / 52 - 1 / (52 + N : ℝ) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [show 53 + (N + 1) = (53 + N) + 1 by ring, sum_Ico_succ_top (by omega), ih]
    unfold ap; push_cast
    have h0 : (0 : ℝ) < 52 + N := by positivity
    have key : 1 / (((53 : ℝ) + N) * ((53 + N) - 1)) = 1 / (52 + N) - 1 / (52 + (N + 1)) := by
      rw [div_sub_div _ _ h0.ne' (by positivity)]
      rw [show ((53 : ℝ) + N) - 1 = 52 + N by ring]
      field_simp; ring
    rw [key]; ring

/-- The odd primes below `53`. -/
def Esmall : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47}

theorem prod_Esmall : (0.7508 : ℝ) ≤ ∏ p ∈ Esmall, (1 - ap p) := by
  simp only [Esmall, ap]
  norm_num [Finset.prod_insert]

/-- `∏_{p ∈ S} (1 - 1/(p(p-1))) ≥ 0.736` for every finite set `S` of odd primes (the paper:
the product over all odd primes is `2 × Artin's constant = 0.7479…`). -/
theorem prod_odd_primes_ge (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) :
    (0.736 : ℝ) ≤ ∏ p ∈ S, (1 - ap p) := by
  have h2 : ∀ p ∈ S, 2 ≤ p := fun p hp => (hS p hp).1.two_le
  rw [← prod_filter_mul_prod_filter_not S (fun p => p < 53)]
  set A := S.filter (fun p => p < 53)
  set B := S.filter (fun p => ¬ p < 53)
  have hAE : A ⊆ Esmall := by
    intro p hp
    simp only [A, mem_filter] at hp
    obtain ⟨hpS, hp53⟩ := hp
    obtain ⟨hpp, hp2⟩ := hS p hpS
    interval_cases p <;> first | (simp [Esmall]; done) | exact absurd rfl hp2 | (norm_num at hpp)
  have hE2 : ∀ p ∈ Esmall, 2 ≤ p := by intro p hp; simp [Esmall] at hp; omega
  have hA : (0.7508 : ℝ) ≤ ∏ p ∈ A, (1 - ap p) := by
    refine prod_Esmall.trans ?_
    rw [← prod_sdiff hAE]
    have h1 : ∏ p ∈ Esmall \ A, (1 - ap p) ≤ 1 :=
      prod_le_one₀ (fun p hp => by linarith [ap_le_one (hE2 p (mem_sdiff.1 hp).1)])
        (fun p hp => by linarith [ap_nonneg (hE2 p (mem_sdiff.1 hp).1)])
    have h0 : 0 ≤ ∏ p ∈ A, (1 - ap p) :=
      prod_nonneg fun p hp => by linarith [ap_le_one (h2 p (mem_filter.1 hp).1)]
    nlinarith
  have hB : (1 - 1 / 52 : ℝ) ≤ ∏ p ∈ B, (1 - ap p) := by
    refine le_trans ?_ (one_sub_sum_le_prod B ap
      (fun p hp => ap_nonneg (h2 p (mem_filter.1 hp).1))
      (fun p hp => ap_le_one (h2 p (mem_filter.1 hp).1)))
    have hsub : B ⊆ Ico 53 (53 + S.sup id) := by
      intro p hp
      simp only [B, mem_filter] at hp
      have hpN : p ≤ S.sup id := le_sup (f := id) hp.1
      have h53 := hp.2
      rw [mem_Ico]; exact ⟨by omega, by omega⟩
    have := sum_le_sum_of_subset_of_nonneg (f := ap) hsub
      (fun m hm _ => ap_nonneg (p := m) (by simp only [mem_Ico] at hm; omega))
    rw [sum_ap_Ico] at this
    have : (0 : ℝ) ≤ 1 / (52 + (S.sup id : ℕ) : ℝ) := by positivity
    linarith
  have hB0 : (0 : ℝ) ≤ 1 - 1 / 52 := by norm_num
  calc (0.736 : ℝ) ≤ 0.7508 * (1 - 1 / 52) := by norm_num
    _ ≤ _ := mul_le_mul hA hB hB0 (by linarith)

/-- **The singular series** (proof of Theorem S): for `D ≥ 1`,
`Σ_{d ≤ D odd, (d,n) = 1} μ(d)/φ(d²) ≥ 0.736 - 2/√D`. (The paper: `= ∏_{p>2, p∤n}(1 - 1/(p(p-1)))
+ O(L^{-2}) ≥ 0.7479 - O(L^{-2})` with `D = L²`.) -/
theorem sing_series (n : ℕ) {D : ℕ} (hD : 1 ≤ D) :
    0.736 - 2 / Real.sqrt D ≤ ∑ d ∈ Dset n D, (moebius d : ℝ) * fphi d := by
  set P := ∏ p ∈ Sprimes n D, p
  have hsplit := sum_filter_add_sum_filter_not P.divisors (fun d => d ≤ D)
    (fun d => (moebius d : ℝ) * fphi d)
  rw [euler_Sprimes] at hsplit
  have hprod := prod_odd_primes_ge (Sprimes n D) fun p hp =>
    ⟨(Sprimes_prime hp).1, (Sprimes_prime hp).2.1⟩
  have htail : ∑ d ∈ P.divisors.filter (fun d => ¬ d ≤ D), (moebius d : ℝ) * fphi d ≤
      2 / Real.sqrt D := by
    refine le_trans (sum_le_sum fun d _ => ?_) (tail_le n hD)
    have h1 : (moebius d : ℝ) ≤ 1 := by
      have := abs_moebius_le_one (n := d)
      have h : ((moebius d : ℤ) : ℝ) ≤ 1 := by exact_mod_cast (abs_le.1 this).2
      exact h
    nlinarith [fphi_nonneg d]
  rw [Dset_eq]
  simp only [ap] at hprod
  linarith

theorem sum_fphi_le (n : ℕ) (D : ℕ) : ∑ d ∈ Dset n D, fphi d ≤ 1 + Real.log D := by
  refine le_trans ?_ (harmonic_real_le D)
  calc ∑ d ∈ Dset n D, fphi d ≤ ∑ d ∈ Dset n D, 1 / (d : ℝ) := by
        refine sum_le_sum fun d hd => ?_
        simp only [Dset, mem_filter] at hd
        exact fphi_le_inv hd.2.1 hd.2.2.2
    _ ≤ ∑ k ∈ Icc 1 D, 1 / (k : ℝ) := by
        refine sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) fun _ _ _ => by positivity
        simp only [Dset, mem_filter, mem_range] at hd
        simp only [mem_Icc]; omega

/-! ## The classes `u ≡ r_d (mod q_d)` (proof of Theorem S, first display)

For odd `n` the paper's `q_d = 4d²`; for even `n` we use `q_d = 2d²` (the paper uses `d²` and
removes the even prime powers at the end), so that in both cases the class `u ≡ r_d (mod q_d)` is
exactly `{u : u odd, ε_n(u) = 1, d² ∣ n - u}`. -/

/-- `c_n = 2` (`n` even) or `4` (`n` odd). -/
def cn (n : ℕ) : ℕ := if n % 2 = 0 then 2 else 4

/-- The class modulo `c_n`: `1` (`n` even) or `n + 2` (`n` odd). -/
def an (n : ℕ) : ℕ := if n % 2 = 0 then 1 else (n + 2) % 4

/-- `G(u)`: `u` odd, and `u ≡ n + 2 (mod 4)` if `n` is odd (`ε_n(u) = 1`). -/
def Gc (n u : ℕ) : Prop := u % cn n = an n % cn n

instance (n u : ℕ) : Decidable (Gc n u) := by unfold Gc; infer_instance

theorem Gc_props {n u : ℕ} (hG : Gc n u) (hu : u < n) : u % 2 = 1 ∧ ¬ 4 ∣ n - u := by
  unfold Gc cn an at hG
  split_ifs at hG with h <;> omega

theorem cn_coprime {n d : ℕ} (hd : d % 2 = 1) : Nat.Coprime (cn n) (d ^ 2) := by
  have h2 : Nat.Coprime 2 (d ^ 2) := (Nat.coprime_two_left.2 (Nat.odd_iff.2 hd)).pow_right 2
  unfold cn; split_ifs
  · exact h2
  · rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact h2.pow_left 2

def qd (n d : ℕ) : ℕ := cn n * d ^ 2

def rd (n d : ℕ) : ℕ :=
  if h : Nat.Coprime (cn n) (d ^ 2) then (Nat.chineseRemainder h (an n) n : ℕ) else 0

theorem mem_class {n d u : ℕ} (hd : d % 2 = 1) :
    u % qd n d = rd n d % qd n d ↔ Gc n u ∧ u % d ^ 2 = n % d ^ 2 := by
  have co := cn_coprime (n := n) hd
  have hr := (Nat.chineseRemainder co (an n) n).prop
  unfold qd rd Gc; rw [dif_pos co]
  change u ≡ _ [MOD cn n * d ^ 2] ↔ u ≡ an n [MOD cn n] ∧ u ≡ n [MOD d ^ 2]
  rw [← Nat.modEq_and_modEq_iff_modEq_mul co]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.trans hr.1, h2.trans hr.2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.trans hr.1.symm, h2.trans hr.2.symm⟩

theorem wq_class {n d u : ℕ} (hd : d % 2 = 1) (hu : u ≤ n) :
    D5TheoremS.wq (qd n d) (rd n d) u = if Gc n u ∧ d ^ 2 ∣ n - u then Λ u else 0 := by
  unfold D5TheoremS.wq
  have : (u % d ^ 2 = n % d ^ 2) ↔ d ^ 2 ∣ n - u := Nat.modEq_iff_dvd' hu
  by_cases h1 : Gc n u ∧ u % d ^ 2 = n % d ^ 2
  · rw [if_pos ((mem_class hd).2 h1), if_pos ⟨h1.1, this.1 h1.2⟩]
  · rw [if_neg (fun h => h1 ((mem_class hd).1 h)), if_neg (fun h => h1 ⟨h.1, this.2 h.2⟩)]

theorem rd_coprime {n d : ℕ} (hd : d % 2 = 1) (hcop : Nat.Coprime d n) :
    Nat.Coprime (rd n d) (qd n d) := by
  have co := cn_coprime (n := n) hd
  have hr := (Nat.chineseRemainder co (an n) n).prop
  unfold rd qd; rw [dif_pos co]
  set r := (Nat.chineseRemainder co (an n) n : ℕ)
  apply Nat.Coprime.mul_right
  · have hodd : r % 2 = 1 := by
      have h1 := hr.1
      unfold Nat.ModEq cn an at h1
      split_ifs at h1 <;> omega
    have h2 : Nat.Coprime r 2 := Nat.coprime_two_right.2 (Nat.odd_iff.2 hodd)
    unfold cn; split_ifs
    · exact h2
    · rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact h2.pow_right 2
  · have h1 : Nat.gcd r (d ^ 2) = Nat.gcd n (d ^ 2) := Nat.ModEq.gcd_eq hr.2
    exact h1.trans (Nat.Coprime.pow_right 2 hcop.symm)

theorem qd_pos {n d : ℕ} (hd : d % 2 = 1) : 1 ≤ qd n d := by
  unfold qd cn
  have : 1 ≤ d ^ 2 := Nat.one_le_pow _ _ (by omega)
  split_ifs <;> omega

theorem qd_hq2 {n d : ℕ} (hd : d % 2 = 1) : ∃ e m : ℕ, e ≤ 2 ∧ Odd m ∧ qd n d = 2 ^ e * m := by
  unfold qd cn
  split_ifs
  · exact ⟨1, d ^ 2, by norm_num, (Nat.odd_iff.2 hd).pow, by ring⟩
  · exact ⟨2, d ^ 2, le_rfl, (Nat.odd_iff.2 hd).pow, by ring⟩

theorem qd_le {n d L : ℕ} (hdL : d ≤ L ^ 2) : (qd n d : ℝ) ≤ 4 * (L : ℝ) ^ 4 := by
  have h1 : qd n d ≤ 4 * L ^ 4 := by
    unfold qd cn
    have : d ^ 2 ≤ (L ^ 2) ^ 2 := Nat.pow_le_pow_left hdL 2
    have e : (L ^ 2) ^ 2 = L ^ 4 := by ring
    split_ifs <;> omega
  exact_mod_cast h1

/-- `φ(q_d) = φ(c_n) φ(d²)`, with `φ(c_n) = 1` or `2`. -/
theorem totient_qd {n d : ℕ} (hd : d % 2 = 1) :
    (Nat.totient (qd n d) : ℝ) = (Nat.totient (cn n) : ℝ) * Nat.totient (d ^ 2) := by
  unfold qd; rw [Nat.totient_mul (cn_coprime hd)]; push_cast; ring

theorem totient_cn (n : ℕ) : 1 ≤ (Nat.totient (cn n) : ℝ) ∧ (Nat.totient (cn n) : ℝ) ≤ 2 := by
  unfold cn; split_ifs
  · rw [Nat.totient_two]; norm_num
  · rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.totient_prime_pow Nat.prime_two (by norm_num)]
    norm_num

/-! ## The sieve decomposition -/

/-- `1[s(u) = s(n-u)]`. -/
noncomputable def Zf (n u : ℕ) : ℝ := if s u = s (n - u) then 1 else 0

theorem Zf_nonneg (n u : ℕ) : 0 ≤ Zf n u := by unfold Zf; split_ifs <;> norm_num

theorem Zf_le_one (n u : ℕ) : Zf n u ≤ 1 := by unfold Zf; split_ifs <;> norm_num

/-- `B_d = Σ_{u < n, G(u), d² ∣ n-u} Λ(u) 1[D(u) = 0]`. -/
noncomputable def Bd (n d : ℕ) : ℝ :=
  ∑ u ∈ range n, (if Gc n u ∧ d ^ 2 ∣ n - u then Λ u else 0) * Zf n u

/-- `A = Σ_{u < n, G(u), n-u squarefree} Λ(u) 1[D(u) = 0]`. -/
noncomputable def Aw (n : ℕ) : ℝ :=
  ∑ u ∈ range n, (if Gc n u ∧ Squarefree (n - u) then Λ u else 0) * Zf n u

theorem sqf_ind {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (h4 : ¬ 4 ∣ m) :
    (if Squarefree m then (1 : ℝ) else 0) =
      ∑ d ∈ Dodd n, if d ^ 2 ∣ m then (moebius d : ℝ) else 0 := by
  have h := nu0_eq_squarefree hm h4
  rw [nu0_mono hm le_rfl hmn, nu0_eq_sum] at h
  have h' := congrArg (fun z : ℤ => (z : ℝ)) h
  simp only [Int.cast_sum] at h'
  rw [apply_ite (fun z : ℤ => (z : ℝ))] at h'
  simp only [Int.cast_one, Int.cast_zero] at h'
  rw [← h']
  refine sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

/-- **The Möbius expansion**: `A = Σ_{d odd ≤ n} μ(d) B_d`. -/
theorem Aw_eq (n : ℕ) : Aw n = ∑ d ∈ Dodd n, (moebius d : ℝ) * Bd n d := by
  unfold Aw Bd
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u hu => ?_
  rw [mem_range] at hu
  by_cases hG : Gc n u
  · obtain ⟨-, h4⟩ := Gc_props hG hu
    have hind := sqf_ind (m := n - u) (n := n) (by omega) (by omega) h4
    have e : (if Gc n u ∧ Squarefree (n - u) then Λ u else 0) =
        Λ u * (if Squarefree (n - u) then (1 : ℝ) else 0) := by
      by_cases h : Squarefree (n - u) <;> simp [hG, h]
    rw [e, hind, mul_sum, sum_mul]
    refine sum_congr rfl fun d _ => ?_
    by_cases h : d ^ 2 ∣ n - u <;> simp [hG, h]; ring
  · simp [hG]

/-- **The prime powers**: `T ≥ A - (ψ(n-1) - θ(n-1))`, `T` the sum of Theorem S. -/
theorem T_ge (n : ℕ) :
    Aw n - (ψ ((n : ℝ) - 1) - θ ((n : ℝ) - 1)) ≤
      ∑ p ∈ (range (n + 1)).filter (fun p => p.Prime ∧ Squarefree (n - p) ∧ s p = s (n - p)),
        Real.log p := by
  have hpt : ∀ u ∈ range n, (if Gc n u ∧ Squarefree (n - u) then Λ u else 0) * Zf n u ≤
      (if u.Prime ∧ Squarefree (n - u) ∧ s u = s (n - u) then Real.log u else 0) +
        (Λ u - if u.Prime then Real.log u else 0) := by
    intro u _
    have hΛ : 0 ≤ Λ u := vonMangoldt_nonneg
    unfold Zf
    by_cases hp : u.Prime
    · rw [vonMangoldt_apply_prime hp]
      by_cases h1 : Gc n u <;> by_cases h2 : Squarefree (n - u) <;>
        by_cases h3 : s u = s (n - u) <;> simp [hp, h1, h2, h3, Real.log_natCast_nonneg]
    · by_cases h1 : Gc n u <;> by_cases h2 : Squarefree (n - u) <;>
        by_cases h3 : s u = s (n - u) <;> simp [hp, h1, h2, h3, hΛ]
  have hsum := sum_le_sum hpt
  rw [sum_add_distrib, sum_sub_distrib, ← sum_filter, ← sum_filter,
    ← D5TheoremG.psi_eq_range, ← D5TheoremG.theta_eq_range] at hsum
  have hsub : (range n).filter (fun p => p.Prime ∧ Squarefree (n - p) ∧ s p = s (n - p)) ⊆
      (range (n + 1)).filter (fun p => p.Prime ∧ Squarefree (n - p) ∧ s p = s (n - p)) := by
    intro u hu; simp only [mem_filter, mem_range] at hu ⊢; exact ⟨by omega, hu.2⟩
  have := sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => Real.log_natCast_nonneg u)
  unfold Aw
  linarith

/-! ## The `d` outside `𝒟`: `d > D₀`, and `(d, n) > 1` -/

theorem vonMangoldt_le_L {u L : ℕ} (hu : u < 2 ^ L) : Λ u ≤ L := by
  refine vonMangoldt_le_log.trans ?_
  rcases Nat.eq_zero_or_pos u with h | h
  · simp [h]
  · have h1 : Real.log u ≤ Real.log ((2 : ℝ) ^ L) :=
      Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hu.le)
    rw [Real.log_pow] at h1
    have := Real.log_two_lt_d9
    have := Real.log_two_gt_d9
    nlinarith [Nat.cast_nonneg (α := ℝ) L]

theorem card_dvd_sub (n m : ℕ) : ((range n).filter (fun u => m ∣ n - u)).card ≤ n / m := by
  rw [← Nat.Ioc_filter_dvd_card_eq_div n m]
  refine card_le_card_of_injOn (fun u => n - u) (fun u hu => ?_) (fun u hu v hv h => ?_)
  · simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hu
    simp only [coe_filter, mem_Ioc, Set.mem_setOf_eq]
    exact ⟨⟨by omega, by omega⟩, hu.2⟩
  · simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hu hv
    simp only at h; omega

theorem Bd_nonneg (n d : ℕ) : 0 ≤ Bd n d :=
  sum_nonneg fun u _ => mul_nonneg (by split_ifs <;> simp [vonMangoldt_nonneg]) (Zf_nonneg n u)

theorem Bd_le_sum (n d : ℕ) :
    Bd n d ≤ ∑ u ∈ (range n).filter (fun u => d ^ 2 ∣ n - u), Λ u := by
  unfold Bd
  rw [sum_filter]
  refine sum_le_sum fun u _ => ?_
  have hz := Zf_le_one n u; have hz0 := Zf_nonneg n u
  have hΛ : 0 ≤ Λ u := vonMangoldt_nonneg
  by_cases h1 : Gc n u <;> by_cases h2 : d ^ 2 ∣ n - u <;> simp [h1, h2] <;> nlinarith

theorem Bd_le_big {n d L : ℕ} (hn : n < 2 ^ L) (hd : 1 ≤ d) :
    Bd n d ≤ L * ((n : ℝ) / (d : ℝ) ^ 2) := by
  refine (Bd_le_sum n d).trans ?_
  calc ∑ u ∈ (range n).filter (fun u => d ^ 2 ∣ n - u), Λ u
      ≤ ∑ u ∈ (range n).filter (fun u => d ^ 2 ∣ n - u), (L : ℝ) := by
        refine sum_le_sum fun u hu => vonMangoldt_le_L ?_
        simp only [mem_filter, mem_range] at hu; omega
    _ = ((range n).filter (fun u => d ^ 2 ∣ n - u)).card * (L : ℝ) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ((n / d ^ 2 : ℕ) : ℝ) * L := by
        gcongr; exact_mod_cast card_dvd_sub n (d ^ 2)
    _ ≤ ((n : ℝ) / ((d ^ 2 : ℕ) : ℝ)) * L := by
        gcongr; exact Nat.cast_div_le
    _ = L * ((n : ℝ) / (d : ℝ) ^ 2) := by push_cast; ring

theorem Bd_le_noncop {n d L : ℕ} (hn : n < 2 ^ L) (hd : 1 ≤ d) (hcop : ¬ Nat.Coprime d n) :
    Bd n d ≤ L * L := by
  refine (Bd_le_sum n d).trans ?_
  set ℓ := (Nat.gcd d n).minFac
  have hℓ : ℓ.Prime := Nat.minFac_prime hcop
  have hℓd : ℓ ∣ d := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left d n)
  have hℓn : ℓ ∣ n := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right d n)
  set F := (range n).filter (fun u => d ^ 2 ∣ n - u)
  have hsub : F.filter (fun u => Λ u ≠ 0) ⊆ (range L).image (fun k => ℓ ^ k) := by
    intro u hu
    simp only [F, mem_filter, mem_range] at hu
    obtain ⟨⟨hun, hdv⟩, hΛ⟩ := hu
    obtain ⟨p, k, hp, hk, rfl⟩ := (vonMangoldt_ne_zero_iff.1 hΛ)
    have hp' := hp.nat_prime
    have h1 : ℓ ∣ n - p ^ k := hℓd.trans ((dvd_pow_self d two_ne_zero).trans hdv)
    have h2 : ℓ ∣ p ^ k := by
      have := Nat.dvd_sub hℓn h1
      rwa [Nat.sub_sub_self hun.le] at this
    have h3 : ℓ = p := (Nat.prime_dvd_prime_iff_eq hℓ hp').1 (hℓ.dvd_of_dvd_pow h2)
    rw [mem_image]
    refine ⟨k, ?_, by rw [h3]⟩
    rw [mem_range]
    have h4 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp'.two_le k
    have h5 : 2 ^ k < 2 ^ L := by omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 h5
  rw [← sum_filter_ne_zero]
  calc ∑ u ∈ F.filter (fun u => Λ u ≠ 0), Λ u
      ≤ ∑ u ∈ F.filter (fun u => Λ u ≠ 0), (L : ℝ) := by
        refine sum_le_sum fun u hu => vonMangoldt_le_L ?_
        simp only [F, mem_filter, mem_range] at hu; omega
    _ = (F.filter (fun u => Λ u ≠ 0)).card * (L : ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (L : ℝ) * L := by
        gcongr
        have := (card_le_card hsub).trans card_image_le
        rw [card_range] at this; exact_mod_cast this

/-- **The `d` outside `𝒟`** (proof of Theorem S): with `𝒟 = Dset n D₀`,
`|Σ_{d odd ≤ n, d ∉ 𝒟} μ(d) B_d| ≤ 2Ln/D₀ + (D₀ + 1)L²` for `n < 2^L`. -/
theorem rest_le {n L D0 : ℕ} (hn : n < 2 ^ L) (hD0 : 1 ≤ D0) :
    |∑ d ∈ Dodd n \ Dset n D0, (moebius d : ℝ) * Bd n d| ≤
      L * (2 * n / D0) + (D0 + 1) * (L * L) := by
  set R := Dodd n \ Dset n D0
  set g : ℕ → ℝ := fun d => if Squarefree d then Bd n d else 0
  have hg : ∀ d, |(moebius d : ℝ) * Bd n d| ≤ g d := by
    intro d
    simp only [g]
    by_cases hs : Squarefree d
    · rw [if_pos hs, abs_mul, abs_of_nonneg (Bd_nonneg n d)]
      have h := abs_moebius_le_one (n := d)
      have h' : |((moebius d : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast h
      nlinarith [Bd_nonneg n d, abs_nonneg ((moebius d : ℤ) : ℝ)]
    · rw [if_neg hs, moebius_eq_zero_of_not_squarefree hs]; simp
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun d _ => hg d).trans ?_)
  rw [← sum_filter_add_sum_filter_not R (fun d => d ≤ D0)]
  have hR : ∀ d ∈ R, d % 2 = 1 ∧ d ≤ n ∧ ¬ (d % 2 = 1 ∧ Nat.Coprime d n ∧ Squarefree d ∧
      d ≤ D0) := by
    intro d hd
    simp only [R, Dset, Dodd, mem_sdiff, mem_filter, mem_range] at hd
    refine ⟨hd.1.2, by omega, fun h => hd.2 ⟨by omega, h.1, h.2.1, h.2.2.1⟩⟩
  have h1 : ∑ d ∈ R.filter (fun d => d ≤ D0), g d ≤ (D0 + 1) * (L * L) := by
    calc ∑ d ∈ R.filter (fun d => d ≤ D0), g d ≤ ∑ d ∈ R.filter (fun d => d ≤ D0), (L : ℝ) * L := by
          refine sum_le_sum fun d hd => ?_
          rw [mem_filter] at hd
          obtain ⟨hodd, -, hnot⟩ := hR d hd.1
          simp only [g]
          split_ifs with hs
          · exact Bd_le_noncop hn (by omega) (fun hc => hnot ⟨hodd, hc, hs, hd.2⟩)
          · positivity
      _ = (R.filter (fun d => d ≤ D0)).card * ((L : ℝ) * L) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (D0 + 1) * (L * L) := by
          gcongr
          have : R.filter (fun d => d ≤ D0) ⊆ range (D0 + 1) := by
            intro d hd; rw [mem_filter] at hd; rw [mem_range]; omega
          have := card_le_card this
          rw [card_range] at this; exact_mod_cast this
  have h2 : ∑ d ∈ R.filter (fun d => ¬ d ≤ D0), g d ≤ L * (2 * n / D0) := by
    calc ∑ d ∈ R.filter (fun d => ¬ d ≤ D0), g d
        ≤ ∑ d ∈ R.filter (fun d => ¬ d ≤ D0), (L : ℝ) * n * (1 / (d : ℝ) ^ 2) := by
          refine sum_le_sum fun d hd => ?_
          rw [mem_filter] at hd
          simp only [g]
          split_ifs
          · refine (Bd_le_big hn (by omega)).trans (le_of_eq ?_); ring
          · positivity
      _ ≤ ∑ d ∈ Ico (D0 + 1) (n + 1), (L : ℝ) * n * (1 / (d : ℝ) ^ 2) := by
          refine sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) fun _ _ _ => by positivity
          rw [mem_filter] at hd
          have := (hR d hd.1).2.1
          rw [mem_Ico]; omega
      _ = (L : ℝ) * n * ∑ d ∈ Ico (D0 + 1) (n + 1), 1 / (d : ℝ) ^ 2 := by rw [mul_sum]
      _ ≤ (L : ℝ) * n * (2 / ((D0 + 1 : ℕ) : ℝ)) := by
          gcongr; exact sum_inv_sq_Ico_le (by omega) _
      _ ≤ L * (2 * n / D0) := by
          have hD : (0 : ℝ) < D0 := by exact_mod_cast hD0
          rw [show (L : ℝ) * n * (2 / ((D0 + 1 : ℕ) : ℝ)) = L * (2 * n / ((D0 + 1 : ℕ) : ℝ)) by
            ring]
          gcongr
          push_cast; linarith
  linarith

/-! ## The conditions on `L` for Theorem S

The proof of `condsS_at_L` is that of `D5SmallFreq.propF_at_L` (stopped before (E1), (E4)), with
the key quantity `K²Z^{2K}L⁵2^{-μ/8} ≤ 1/L` strengthened to `K²Z^{2K}L^{10}2^{-μ/8} ≤ 1/L`. -/

/-- The constant of the `t²` term in `ln(K² Z^{2K} L^{10})`. -/
noncomputable def Cq10 (K₂ : ℝ) : ℝ := 6 * (D5SmallFreq.cK K₂ + 1) + 10

open D5TheoremG in
/-- The conditions on `L` used in the proof of Theorem S. -/
structure CondsS (C₂ K₂ : ℝ) (L : ℕ) : Prop where
  hμ3 : 3 ≤ mu L
  h2μ : 2 * mu L < L
  hR : (2 * ((Kpar K₂ L * D5SmallFreq.Hn L * 2 ^ (lam0 L - mu L) : ℕ) : ℝ)) *
      2 ^ ((mu L : ℝ) / 4) ≤ 2 ^ lam0 L
  hP : (2 : ℝ) ^ ((mu L : ℝ) / 8) ≤ ((2 : ℝ) ^ L) ^ ((1 : ℝ) / 5)
  hK : 1 ≤ Kpar K₂ L
  hM1 : 4 * π ^ 2 * Real.exp 1 ^ 2 * (ell L : ℕ) * eta K₂ L ^ 2 ≤ Kpar K₂ L ∧
      3 * Real.log L ≤ Kpar K₂ L
  hM2 : 1 ≤ Zpar K₂ L ∧ 3 / 2 ≤ astar L
  hℓ : 1 ≤ ell L
  hηlow : 1 / (2 * π * Real.sqrt (ell L)) ≤ eta K₂ L
  hηq : eta K₂ L ≤ 1 / 4
  hη2 : eta K₂ L ^ 2 = K₂ ^ 2 * (Real.log L / L)
  hμU : (mu L : ℝ) ≤ 5 * Real.log L ^ 3
  hQ : (Kpar K₂ L : ℝ) ^ 2 * Zpar K₂ L ^ (2 * Kpar K₂ L) * (L : ℝ) ^ 10 *
      (2 : ℝ) ^ (-(mu L : ℝ) / 8) ≤ 1 / L

open DigitSums.D5SmallFreq in
set_option maxHeartbeats 4000000 in
theorem condsS_at_L {C₂ K₂ : ℝ} {L : ℕ} (hC : 0 ≤ C₂) (hK2 : 0 < K₂)
    (ht2 : 2 ≤ Real.log L)
    (htA : 1 / (2 * π ^ 2 * K₂ ^ 2) ≤ Real.log L)
    (htB : 4 * (cK K₂ + 1) / 0.34 ≤ Real.log L ^ 2)
    (htC : (Cq K₂ + 1) / 0.08 ≤ Real.log L)
    (hL1 : 20 * Real.log L ^ 3 ≤ L)
    (hL2 : 16 * K₂ ^ 2 * Real.log L ≤ L)
    (hL3 : 6 * π * Real.log L ^ 3 ≤ L)
    (hL5 : 3600 * C₂ + 1800 ≤ L)
    (htC10 : (Cq10 K₂ + 1) / 0.08 ≤ Real.log L) :
    CondsS C₂ K₂ L := by
  set t := Real.log L with htdef
  set μ := D5TheoremG.mu L with hμdef
  set η := D5TheoremG.eta K₂ L with hηdef
  set K := D5TheoremG.Kpar K₂ L with hKdef
  set Z := D5TheoremG.Zpar K₂ L with hZdef
  set ℓ := D5TheoremG.ell L with hℓdef
  obtain ⟨hl2a, hl2b⟩ := log_two_bounds
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hLr : (1800 : ℝ) ≤ L := by linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 3600) hC]
  have hL0 : (0 : ℝ) < L := by linarith
  have ht3 : (8 : ℝ) ≤ t ^ 3 := by nlinarith
  obtain ⟨hμ1, hμ2⟩ := mu_bounds ht1
  have hμ8 : (8 : ℝ) ≤ μ := by linarith
  have h4μ : 4 * μ ≤ L := by
    have : (4 * μ : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have hμ1' : 1 ≤ μ := by
    have : (1 : ℝ) ≤ μ := by linarith
    exact_mod_cast this
  have h2μ : 2 * μ < L := by omega
  -- `ℓ`
  have hℓR : (ℓ : ℝ) = L - 2 * μ := by
    rw [hℓdef, D5TheoremG.ell, Nat.cast_sub (by omega)]; push_cast; ring
  have hℓ1 : (L : ℝ) / 2 ≤ ℓ := by rw [hℓR]; linarith
  have hℓ2 : (ℓ : ℝ) ≤ L := by rw [hℓR]; have : (0 : ℝ) ≤ μ := Nat.cast_nonneg _; linarith
  have hℓpos : (0 : ℝ) < ℓ := by linarith
  have hℓnat : 1 ≤ ℓ := by
    have : (1 : ℝ) ≤ ℓ := by linarith
    exact_mod_cast this
  -- `η`
  have hη0 : 0 ≤ η := by rw [hηdef, D5TheoremG.eta]; positivity
  have hη2 : η ^ 2 = K₂ ^ 2 * (t / L) := by
    rw [hηdef, D5TheoremG.eta, mul_pow, Real.sq_sqrt (by positivity)]
  have hηq : η ≤ 1 / 4 := by
    have : η ^ 2 ≤ (1 / 4) ^ 2 := by
      rw [hη2, mul_div_assoc', div_le_iff₀ hL0]; nlinarith
    nlinarith
  have hηlow : 1 / (2 * π * Real.sqrt ℓ) ≤ η := by
    have ha0 : 0 ≤ 1 / (2 * π * Real.sqrt ℓ) := by positivity
    rw [← pow_le_pow_iff_left₀ ha0 hη0 (two_ne_zero), hη2, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt hℓpos.le, one_pow, div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ 2 * π ^ 2 * K₂ ^ 2 * t := by
      rw [div_le_iff₀ (by positivity)] at htA; linarith
    have : K₂ ^ 2 * (t / L) * (2 ^ 2 * π ^ 2 * ℓ) =
        2 * π ^ 2 * K₂ ^ 2 * t * (2 * (ℓ : ℝ) / L) := by
      field_simp
    rw [this]
    have h2 : (1 : ℝ) ≤ 2 * (ℓ : ℝ) / L := by rw [le_div_iff₀ hL0]; linarith
    nlinarith
  -- `K`
  obtain ⟨hK1, hK2'⟩ := Kpar_bounds (K₂ := K₂) ht0
  rw [← hKdef] at hK1 hK2'
  have hcK := cK_pos K₂
  have hKlow : cK K₂ * t ≤ K := by unfold cK; exact hK1
  have hKc : (K : ℝ) ≤ (cK K₂ + 1) * t := by
    have e : (cK K₂ + 1) * t = (4 * π ^ 2 * Real.exp 1 ^ 2 * K₂ ^ 2 + 3) * t + t := by
      unfold cK; ring
    linarith
  have h3t : 3 * t ≤ cK K₂ * t := mul_le_mul_of_nonneg_right hcK ht0
  have hK1R : (1 : ℝ) ≤ K := by linarith
  have hKnat : 1 ≤ K := by exact_mod_cast hK1R
  -- (M1)
  have hM1 : 4 * π ^ 2 * Real.exp 1 ^ 2 * (ℓ : ℕ) * η ^ 2 ≤ K ∧ 3 * t ≤ K := by
    constructor
    · have : (ℓ : ℝ) * η ^ 2 ≤ K₂ ^ 2 * t := by
        rw [hη2]
        calc (ℓ : ℝ) * (K₂ ^ 2 * (t / L)) ≤ L * (K₂ ^ 2 * (t / L)) := by gcongr
          _ = K₂ ^ 2 * t := by field_simp
      have he : 0 < Real.exp 1 := Real.exp_pos 1
      calc 4 * π ^ 2 * Real.exp 1 ^ 2 * (ℓ : ℝ) * η ^ 2 =
          4 * π ^ 2 * Real.exp 1 ^ 2 * ((ℓ : ℝ) * η ^ 2) := by ring
        _ ≤ 4 * π ^ 2 * Real.exp 1 ^ 2 * (K₂ ^ 2 * t) := by gcongr
        _ ≤ cK K₂ * t := by
            unfold cK
            have e : (4 * π ^ 2 * Real.exp 1 ^ 2 * K₂ ^ 2 + 3) * t =
                4 * π ^ 2 * Real.exp 1 ^ 2 * (K₂ ^ 2 * t) + 3 * t := by ring
            linarith
        _ ≤ K := hKlow
    · linarith
  -- `H`, `a*`
  obtain ⟨hH1, hH2, hH3⟩ := Hpar_bounds L
  rw [← hμdef] at hH1 hH2 hH3
  have hlogH : 1.38 ≤ Real.log (D5TheoremG.Hpar L) := by nlinarith
  have hast : 3 / 2 ≤ D5TheoremG.astar L := by
    unfold D5TheoremG.astar
    rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]; nlinarith
  have hastU : D5TheoremG.astar L ≤ 6 * t ^ 3 := by
    unfold D5TheoremG.astar
    have h1 : 2 / π ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith
    have h2 : 0 ≤ 1 + Real.log (D5TheoremG.Hpar L) := by linarith
    calc 2 / π * (1 + Real.log (D5TheoremG.Hpar L)) ≤ 1 * (1 + Real.log (D5TheoremG.Hpar L)) := by
          gcongr
      _ ≤ 6 * t ^ 3 := by nlinarith
  -- `Z`
  have hZdef' : Z = 4 * π * ℓ * η * D5TheoremG.astar L := rfl
  have hZ1 : 1 ≤ Z := by
    have hlη : 1 ≤ (6 * π * ℓ * η) ^ 2 := by
      have : (6 * π * ℓ * η) ^ 2 = 36 * π ^ 2 * ((ℓ : ℝ) ^ 2 * η ^ 2) := by ring
      rw [this, hη2]
      have h1 : 1 ≤ 2 * π ^ 2 * K₂ ^ 2 * t := by
        rw [div_le_iff₀ (by positivity)] at htA; linarith
      have h3 : (ℓ : ℝ) ^ 2 * (K₂ ^ 2 * (t / L)) ≥ L / 4 * (K₂ ^ 2 * t) := by
        have : (ℓ : ℝ) ^ 2 ≥ (L / 2) ^ 2 := by nlinarith
        calc (ℓ : ℝ) ^ 2 * (K₂ ^ 2 * (t / L)) ≥ (L / 2) ^ 2 * (K₂ ^ 2 * (t / L)) := by gcongr
          _ = L / 4 * (K₂ ^ 2 * t) := by field_simp; ring
      nlinarith
    have hpos : 0 ≤ 6 * π * ℓ * η := by positivity
    have h6 : 1 ≤ 6 * π * ℓ * η := by nlinarith
    rw [hZdef']
    calc (1 : ℝ) ≤ 6 * π * ℓ * η := h6
      _ = 4 * π * ℓ * η * (3 / 2) := by ring
      _ ≤ 4 * π * ℓ * η * D5TheoremG.astar L := by gcongr
  have hZU : Z ≤ (L : ℝ) ^ 2 := by
    rw [hZdef']
    calc 4 * π * ℓ * η * D5TheoremG.astar L ≤ 4 * π * L * (1 / 4) * (6 * t ^ 3) := by gcongr
      _ = 6 * π * t ^ 3 * L := by ring
      _ ≤ L * L := by gcongr
      _ = (L : ℝ) ^ 2 := by ring
  have hZ0 : 0 < Z := by linarith
  have hlogZ : Real.log Z ≤ 2 * t := by
    have := Real.log_le_log hZ0 hZU
    rwa [Real.log_pow] at this
  have hlogZ0 : 0 ≤ Real.log Z := Real.log_nonneg hZ1
  -- the key quantity `Q = K² Z^{2K} L⁵ 2^{-μ/8} ≤ 1/L`
  have hK0 : (0 : ℝ) < K := by linarith
  have hQ : (K : ℝ) ^ 2 * Z ^ (2 * K) * (L : ℝ) ^ 10 * (2 : ℝ) ^ (-(μ : ℝ) / 8) ≤ 1 / L := by
    have hKe : (K : ℝ) ^ 2 = Real.exp (2 * Real.log K) := by
      rw [show 2 * Real.log K = Real.log ((K : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring,
        Real.exp_log (by positivity)]
    have hZe : Z ^ (2 * K) = Real.exp (2 * K * Real.log Z) := by
      rw [show 2 * (K : ℝ) * Real.log Z = Real.log (Z ^ (2 * K)) by rw [Real.log_pow]; push_cast; ring,
        Real.exp_log (by positivity)]
    have hLe : (L : ℝ) ^ 10 = Real.exp (10 * t) := by
      rw [show 10 * t = Real.log ((L : ℝ) ^ 10) by rw [Real.log_pow]; push_cast; ring,
        Real.exp_log (by positivity)]
    have h2e : (2 : ℝ) ^ (-(μ : ℝ) / 8) = Real.exp (-((μ : ℝ) / 8 * Real.log 2)) := by
      rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
    rw [hKe, hZe, hLe, h2e, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    have hlogK : Real.log K ≤ K := by linarith [Real.log_le_sub_one_of_pos hK0]
    have hKZ : (K : ℝ) * Real.log Z ≤ (cK K₂ + 1) * t * (2 * t) :=
      mul_le_mul hKc hlogZ hlogZ0 (by positivity)
    have hμl : t ^ 3 / 8 * 0.69 ≤ (μ : ℝ) / 8 * Real.log 2 := by
      have := mul_le_mul hμ1 hl2a.le (by norm_num) (Nat.cast_nonneg _)
      linarith
    have htt : t ≤ t ^ 2 := by nlinarith
    have hC1 : (Cq10 K₂ + 1) ≤ 0.08 * t := by
      rw [div_le_iff₀ (by norm_num)] at htC10; linarith
    have hS : 2 * Real.log K + 2 * K * Real.log Z + 10 * t + -((μ : ℝ) / 8 * Real.log 2) ≤ -t := by
      have h1 : (Cq10 K₂ + 1) * t ^ 2 ≤ 0.08 * t * t ^ 2 := by
        have : (0 : ℝ) ≤ t ^ 2 := by positivity
        nlinarith
      unfold Cq10 at h1
      nlinarith
    calc Real.exp (2 * Real.log K + 2 * K * Real.log Z + 10 * t + -((μ : ℝ) / 8 * Real.log 2))
        ≤ Real.exp (-t) := Real.exp_le_exp.2 hS
      _ = 1 / L := by rw [Real.exp_neg, htdef, Real.exp_log hL0, one_div]
  have hQ0 : 0 ≤ (K : ℝ) ^ 2 * Z ^ (2 * K) := by positivity
  -- the frequency condition (from (E0): `16K < 2^{μ/2}`) and `P ≤ X^{1/5}`
  have hrp : ∀ a b : ℝ, (2 : ℝ) ^ (a + b) = 2 ^ a * 2 ^ b := fun a b => Real.rpow_add (by norm_num) a b
  have hR : (2 * ((K * Hn L * 2 ^ (D5TheoremG.lam0 L - μ) : ℕ) : ℝ)) * 2 ^ ((μ : ℝ) / 4) ≤
      2 ^ D5TheoremG.lam0 L := by
    have hlam : D5TheoremG.lam0 L = (D5TheoremG.lam0 L - μ) + μ := by
      unfold D5TheoremG.lam0; omega
    have h4K : 4 * (K : ℝ) ≤ 2 ^ ((μ : ℝ) / 2) := by
      have he : (2 : ℝ) ^ ((μ : ℝ) / 2) = Real.exp ((μ : ℝ) / 2 * Real.log 2) := by
        rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
      rw [he]
      have := Real.add_one_le_exp ((μ : ℝ) / 2 * Real.log 2)
      have h1 : 4 * (cK K₂ + 1) ≤ 0.34 * t ^ 2 := by
        rw [div_le_iff₀ (by norm_num)] at htB; linarith
      have h2 : 4 * (cK K₂ + 1) * t ≤ 0.34 * t ^ 3 := by nlinarith
      nlinarith
    have hμμ : (2 : ℝ) ^ ((μ : ℝ) / 4) * 2 ^ ((μ : ℝ) / 4) * 2 ^ ((μ : ℝ) / 2) = 2 ^ μ := by
      rw [← hrp, ← hrp, ← Real.rpow_natCast]; congr 1; ring
    push_cast
    rw [Hn_cast]
    conv_rhs => rw [hlam, pow_add]
    have hp0 : (0 : ℝ) ≤ 2 ^ (D5TheoremG.lam0 L - μ) := by positivity
    have hq0 : (0 : ℝ) ≤ 2 ^ ((μ : ℝ) / 4) := by positivity
    calc 2 * ((K : ℝ) * D5TheoremG.Hpar L * 2 ^ (D5TheoremG.lam0 L - μ)) * 2 ^ ((μ : ℝ) / 4)
        ≤ 2 * ((K : ℝ) * (2 * 2 ^ ((μ : ℝ) / 4)) * 2 ^ (D5TheoremG.lam0 L - μ)) *
            2 ^ ((μ : ℝ) / 4) := by gcongr
      _ = 2 ^ (D5TheoremG.lam0 L - μ) * ((4 * K) * (2 ^ ((μ : ℝ) / 4) * 2 ^ ((μ : ℝ) / 4))) := by
          ring
      _ ≤ 2 ^ (D5TheoremG.lam0 L - μ) * (2 ^ ((μ : ℝ) / 2) * (2 ^ ((μ : ℝ) / 4) *
            2 ^ ((μ : ℝ) / 4))) := by gcongr
      _ = 2 ^ (D5TheoremG.lam0 L - μ) * 2 ^ μ := by rw [← hμμ]; ring
  have hP : (2 : ℝ) ^ ((μ : ℝ) / 8) ≤ ((2 : ℝ) ^ L) ^ ((1 : ℝ) / 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (μ : ℝ) ≤ L := by linarith
    linarith
  have hμ3 : 3 ≤ μ := by
    have : (3 : ℝ) ≤ μ := by linarith
    exact_mod_cast this
  exact ⟨hμ3, h2μ, hR, hP, hKnat, hM1, ⟨hZ1, hast⟩, hℓnat, hηlow, hηq, hη2, hμ2, hQ⟩

open DigitSums.D5TheoremG (mu lam0 eta Kpar Zpar ell astar B1 Phi KB)

/-! ## One modulus: `B_d = ψ_{q_d}(n) ∫Φ_n + error` -/

theorem Bd_eq_integral (n : ℕ) {d : ℕ} (hd : d % 2 = 1) :
    Bd n d = ∫ α in (-1 / 2 : ℝ)..(1 / 2), (D5TheoremS.Snq (qd n d) (rd n d) n α).re := by
  have hre : ∀ α : ℝ, (D5TheoremS.Snq (qd n d) (rd n d) n α).re =
      ∑ u ∈ Ioo 0 n, D5TheoremS.wq (qd n d) (rd n d) u *
        Real.cos (2 * π * ((D5TheoremG.Dz n u : ℤ) : ℝ) * α) := by
    intro α
    unfold D5TheoremS.Snq
    rw [Complex.re_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [Complex.re_ofReal_mul, D5TheoremG.re_ee]
    unfold D5TheoremG.Dz; push_cast; ring_nf
  simp_rw [hre]
  rw [intervalIntegral.integral_finsetSum (fun u _ =>
    (by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul, D5TheoremG.integral_cos_int]
  unfold Bd
  symm
  rw [← sum_subset (s₁ := Ioo 0 n) (s₂ := range n) (fun u hu => by
      simp only [mem_Ioo] at hu; simp only [mem_range]; omega) (fun u hu hu' => by
      simp only [mem_range] at hu; simp only [mem_Ioo] at hu'
      have : u = 0 := by omega
      subst this; simp [D5TheoremS.wq])]
  refine sum_congr rfl fun u hu => ?_
  simp only [mem_Ioo] at hu
  rw [← wq_class hd hu.2.le]
  unfold Zf D5TheoremG.Dz
  congr 1
  by_cases h : s u = s (n - u)
  · rw [if_pos h, if_pos (by rw [h]; ring)]
  · rw [if_neg h, if_neg (by intro h'; apply h; omega)]

theorem norm_Phi_le (L n : ℕ) (γ : ℝ) : ‖Phi L n γ‖ ≤ 1 := by
  unfold Phi
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_two]
  have h := norm_sum_le (range (2 ^ lam0 L))
    (fun V => ee (γ * ((D5TheoremG.sI L V : ℝ) - D5TheoremG.sI L (RQ (lam0 L) n V))))
  simp only [norm_ee, sum_const, card_range, nsmul_eq_mul, mul_one] at h
  have h2 : (0 : ℝ) < 2 ^ lam0 L := by positivity
  calc ((2 : ℝ) ^ lam0 L)⁻¹ * ‖∑ V ∈ range (2 ^ lam0 L), _‖ ≤ ((2 : ℝ) ^ lam0 L)⁻¹ * 2 ^ lam0 L :=
        by gcongr; exact_mod_cast h
    _ = 1 := inv_mul_cancel₀ h2.ne'

/-- `coefA = 16πη²μ + 2η(4L⁻³ + 12K²Z^{2K}2^{-μ/4})`, the coefficient of `ψ_q(n)` in F_q. -/
noncomputable def coefA (K₂ : ℝ) (L : ℕ) : ℝ :=
  16 * π * eta K₂ L ^ 2 * mu L + 2 * eta K₂ L * (4 * ((L : ℝ) ^ 3)⁻¹ +
    12 * (Kpar K₂ L : ℝ) ^ 2 * Zpar K₂ L ^ (2 * Kpar K₂ L) * (2 : ℝ) ^ (-(mu L : ℝ) / 4))

/-- `coefB = 72C₂ηK²Z^{2K}L⁶X2^{-μ/8}`, the constant term in F_q. -/
noncomputable def coefB (C₂ K₂ : ℝ) (L : ℕ) : ℝ :=
  72 * C₂ * eta K₂ L * (Kpar K₂ L : ℝ) ^ 2 * Zpar K₂ L ^ (2 * Kpar K₂ L) * (L : ℝ) ^ 6 *
    2 ^ L * (2 : ℝ) ^ (-(mu L : ℝ) / 8)

/-- **One modulus** (proof of Theorem S): for `d ∈ 𝒟`, `|B_d - ψ_{q_d}(n) ∫_{-η}^{η} Φ_n| ≤
coefA ψ_{q_d}(n) + coefB + K_B n L^{-6}`, from Proposition F_q (`fqBound_of`) near `0` and the large
frequencies (`norm_Snq_outer`), `K₂ = 300`. -/
theorem Bd_approx {C₂ : ℝ} (hP2 : D5SmallFreq.P2C C₂) (hC : 0 ≤ C₂) {n d R : ℕ}
    (hc : CondsS C₂ 300 n.size) (hd : d % 2 = 1) (hdL : d ≤ n.size ^ 2)
    (hL : 1200 ≤ n.size) (hR : 1 ≤ R) (hrun : NoRun n n.size R)
    (hRL : ((R : ℝ) + 5) * (1.3e6 * Real.log n.size) ≤ n.size)
    (hη : eta 300 n.size ≤ 0.04) :
    |Bd n d - D5TheoremS.psiq (qd n d) (rd n d) n *
        ∫ γ in (-eta 300 n.size)..(eta 300 n.size), (Phi n.size n γ).re| ≤
      coefA 300 n.size * D5TheoremS.psiq (qd n d) (rd n d) n + coefB C₂ 300 n.size +
        KB * n / (n.size : ℝ) ^ 6 := by
  set L := n.size
  set η := eta 300 L
  set q := qd n d
  set r := rd n d
  set ψq := D5TheoremS.psiq q r n
  have hq0 : 0 < q := qd_pos hd
  have hη0 : 0 ≤ η := by simp only [η, D5TheoremG.eta]; positivity
  set f := fun α => (D5TheoremS.Snq q r n α).re
  have hf : Continuous f := Complex.continuous_re.comp (D5TheoremS.continuous_Snq q r n)
  have i := fun a b => hf.intervalIntegrable (μ := MeasureTheory.volume) a b
  have s1 := intervalIntegral.integral_add_adjacent_intervals (i (-1 / 2) (-η)) (i (-η) η)
  have s2 := intervalIntegral.integral_add_adjacent_intervals (i (-1 / 2) η) (i η (1 / 2))
  set C := KB * n / (L : ℝ) ^ 6
  have hC0 : 0 ≤ C := by have := D5TheoremG.KB_pos; positivity
  have hout : ∀ α, η ≤ |α| → |α| ≤ 1 / 2 → ‖f α‖ ≤ C := fun α h1 h2 =>
    (Complex.abs_re_le_norm _).trans (D5TheoremS.norm_Snq_outer hq0 r hL hR hrun hRL hη h1 h2)
  have o1 : ‖∫ α in (-1 / 2 : ℝ)..(-η), f α‖ ≤ C * |-η - -1 / 2| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun α hα => by
      rw [Set.uIoc_of_le (by linarith)] at hα
      obtain ⟨ha, hb⟩ := hα
      exact hout α (by rw [abs_of_nonpos (by linarith)]; linarith)
        (by rw [abs_of_nonpos (by linarith)]; linarith)
  have o2 : ‖∫ α in η..(1 / 2 : ℝ), f α‖ ≤ C * |1 / 2 - η| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun α hα => by
      rw [Set.uIoc_of_le (by linarith)] at hα
      obtain ⟨ha, hb⟩ := hα
      exact hout α (by rw [abs_of_pos (by linarith)]; linarith)
        (by rw [abs_of_pos (by linarith)]; linarith)
  -- the middle
  have hcP : Continuous fun γ => (Phi L n γ).re :=
    Complex.continuous_re.comp (D5TheoremG.continuous_Phi L n)
  have hE : Continuous fun γ => ‖D5TheoremS.Snq q r n γ - (ψq : ℂ) * Phi L n γ‖ :=
    ((D5TheoremS.continuous_Snq q r n).sub (continuous_const.mul
      (D5TheoremG.continuous_Phi L n))).norm
  have hmid : (∫ γ in (-η)..η, f γ) - ψq * ∫ γ in (-η)..η, (Phi L n γ).re =
      ∫ γ in (-η)..η, (D5TheoremS.Snq q r n γ - (ψq : ℂ) * Phi L n γ).re := by
    have h1 : (fun γ => (D5TheoremS.Snq q r n γ - (ψq : ℂ) * Phi L n γ).re) =
        fun γ => f γ - ψq * (Phi L n γ).re := by
      funext γ
      show _ = (D5TheoremS.Snq q r n γ).re - ψq * (Phi L n γ).re
      rw [Complex.sub_re, Complex.re_ofReal_mul]
    rw [h1, intervalIntegral.integral_sub (i _ _) ((hcP.const_mul ψq).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
  have hFq := D5TheoremS.fqBound_of hP2 hC (by norm_num) hc.hμ3 hc.h2μ hc.hR hc.hP hc.hK hc.hM1
    hc.hM2 (q := q) r (qd_pos (n := n) hd) (qd_le (n := n) hdL) (qd_hq2 (n := n) hd)
    (Nat.lt_size_self n).le
  unfold D5TheoremS.FqBound at hFq
  have hmid2 : |∫ γ in (-η)..η, (D5TheoremS.Snq q r n γ - (ψq : ℂ) * Phi L n γ).re| ≤
      coefA 300 L * ψq + coefB C₂ 300 L := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
    refine le_trans (intervalIntegral.integral_mono_on (by linarith)
      ((Complex.continuous_re.comp ((D5TheoremS.continuous_Snq q r n).sub
        (continuous_const.mul (D5TheoremG.continuous_Phi L n)))).abs.intervalIntegrable _ _)
      (hE.intervalIntegrable _ _) (fun γ _ => Complex.abs_re_le_norm _)) ?_
    exact hFq
  have hB := Bd_eq_integral n hd
  rw [← s2, ← s1] at hB
  rw [hB]
  have e : (∫ α in (-1 / 2 : ℝ)..(-η), f α) + (∫ α in (-η)..η, f α) +
      (∫ α in η..(1 / 2 : ℝ), f α) - ψq * (∫ γ in (-η)..η, (Phi L n γ).re) =
      ((∫ α in (-1 / 2 : ℝ)..(-η), f α) + (∫ α in η..(1 / 2 : ℝ), f α)) +
        ((∫ γ in (-η)..η, f γ) - ψq * ∫ γ in (-η)..η, (Phi L n γ).re) := by ring
  rw [e, hmid]
  refine (abs_add_le _ _).trans ?_
  have ho : |(∫ α in (-1 / 2 : ℝ)..(-η), f α) + ∫ α in η..(1 / 2 : ℝ), f α| ≤ C := by
    refine (abs_add_le _ _).trans ?_
    rw [Real.norm_eq_abs] at o1 o2
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ -η - -1 / 2)] at o1
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - η)] at o2
    nlinarith
  linarith

/-! ## The sum over `d ∈ 𝒟` -/

theorem sum_lower {ι : Type*} (D : Finset ι) (m B p φi f : ι → ℝ) (I ps E A Bc C : ℝ)
    (hm : ∀ d ∈ D, |m d| ≤ 1)
    (hB : ∀ d ∈ D, |B d - p d * I| ≤ A * p d + Bc + C)
    (hp : ∀ d ∈ D, |p d - ps * φi d| ≤ E)
    (hφ : ∀ d ∈ D, φi d ≤ f d)
    (hI0 : 0 ≤ I) (hI1 : I ≤ 1) (hA : 0 ≤ A) (hps : 0 ≤ ps) :
    I * ps * ∑ d ∈ D, m d * φi d -
        (I * D.card * E + A * (ps * ∑ d ∈ D, f d + D.card * E) + D.card * (Bc + C)) ≤
      ∑ d ∈ D, m d * B d := by
  have hpt : ∀ d ∈ D, I * ps * (m d * φi d) - (I * E + A * (ps * f d + E) + (Bc + C)) ≤
      m d * B d := by
    intro d hd
    have h1 := hm d hd
    have h2 := hB d hd
    have h3 := hp d hd
    have h4 := hφ d hd
    have k1 : -(A * p d + Bc + C) ≤ m d * (B d - p d * I) := by
      have : |m d * (B d - p d * I)| ≤ A * p d + Bc + C := by
        rw [abs_mul]
        calc |m d| * |B d - p d * I| ≤ 1 * |B d - p d * I| :=
              mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
          _ ≤ _ := by rw [one_mul]; exact h2
      linarith [neg_abs_le (m d * (B d - p d * I))]
    have k2 : -E ≤ m d * (p d - ps * φi d) := by
      have : |m d * (p d - ps * φi d)| ≤ E := by
        rw [abs_mul]
        calc |m d| * |p d - ps * φi d| ≤ 1 * |p d - ps * φi d| :=
              mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
          _ ≤ _ := by rw [one_mul]; exact h3
      linarith [neg_abs_le (m d * (p d - ps * φi d))]
    have k3 : p d ≤ ps * f d + E := by
      have := (abs_le.1 h3).2
      nlinarith [mul_le_mul_of_nonneg_left h4 hps]
    have k4 : A * p d ≤ A * (ps * f d + E) := mul_le_mul_of_nonneg_left k3 hA
    have hE0 : 0 ≤ E := (abs_nonneg _).trans h3
    have k5 : -(I * E) ≤ I * (m d * (p d - ps * φi d)) := by nlinarith
    have e : m d * B d = I * ps * (m d * φi d) + I * (m d * (p d - ps * φi d)) +
        m d * (B d - p d * I) := by ring
    rw [e]; linarith
  have := sum_le_sum hpt
  rw [sum_sub_distrib, ← mul_sum] at this
  refine le_trans (le_of_eq ?_) this
  rw [sum_add_distrib, sum_add_distrib, sum_const, ← mul_sum, sum_add_distrib, sum_const,
    ← mul_sum, sum_const, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
  ring

/-! ## The core inequality for one `n` -/

/-- The sum `T(n) = Σ_{p ≤ n prime, n - p squarefree, s(p) = s(n-p)} log p` of Theorem S. -/
noncomputable def Tsum (n : ℕ) : ℝ :=
  ∑ p ∈ (range (n + 1)).filter (fun p => p.Prime ∧ Squarefree (n - p) ∧ s p = s (n - p)),
    Real.log p

theorem coefA_nonneg {K₂ : ℝ} {L : ℕ} (hK2 : 0 ≤ K₂) (hZ : 1 ≤ Zpar K₂ L) : 0 ≤ coefA K₂ L := by
  unfold coefA
  have hη : 0 ≤ eta K₂ L := by unfold D5TheoremG.eta; positivity
  have hZ0 : 0 ≤ Zpar K₂ L ^ (2 * Kpar K₂ L) := pow_nonneg (by linarith) _
  positivity

theorem coefB_nonneg {C₂ K₂ : ℝ} {L : ℕ} (hC : 0 ≤ C₂) (hK2 : 0 ≤ K₂) (hZ : 1 ≤ Zpar K₂ L) :
    0 ≤ coefB C₂ K₂ L := by
  unfold coefB
  have hη : 0 ≤ eta K₂ L := by unfold D5TheoremG.eta; positivity
  have hZ0 : 0 ≤ Zpar K₂ L ^ (2 * Kpar K₂ L) := pow_nonneg (by linarith) _
  positivity

theorem card_Dset_le (n D : ℕ) : ((Dset n D).card : ℝ) ≤ D + 1 := by
  have : Dset n D ⊆ range (D + 1) := filter_subset _ _
  have := card_le_card this
  rw [card_range] at this; exact_mod_cast this

set_option maxHeartbeats 1000000 in
/-- **Theorem S for one `n`** (the proof of Theorem S with every "large `L`" step stated as an
explicit inequality): under the conditions `CondsS` at `K₂ = 300`, the run hypothesis, the
Siegel–Walfisz error `E` for every `q_d`, `ψ(n-1) ≥ 0.899n`, and the five smallness inequalities
`s1`–`s5`, `T(n) ≥ n/(20√L)`. -/
theorem core_S {C₂ : ℝ} (hP2 : D5SmallFreq.P2C C₂) (hC : 0 ≤ C₂) {n R : ℕ} {E : ℝ}
    (hc : CondsS C₂ 300 n.size) (hL : 1200 ≤ n.size) (hR : 1 ≤ R) (hrun : NoRun n n.size R)
    (hRL : ((R : ℝ) + 5) * (1.3e6 * Real.log n.size) ≤ n.size)
    (hη : eta 300 n.size ≤ 0.04)
    (hSW : ∀ d ∈ Dset n (n.size ^ 2), |D5TheoremS.psiq (qd n d) (rd n d) n -
      ψ ((n : ℝ) - 1) / (Nat.totient (qd n d) : ℝ)| ≤ E)
    (hψlow : 0.899 * (n : ℝ) ≤ ψ ((n : ℝ) - 1)) (hD0n : n.size ^ 2 ≤ n)
    (s1 : ((n.size : ℝ) ^ 2 + 1) * E ≤ 0.0001 * n / Real.sqrt n.size)
    (s2 : coefA 300 n.size * (6 * n * (1 + Real.log ((n.size ^ 2 : ℕ) : ℝ)) +
      ((n.size : ℝ) ^ 2 + 1) * E) ≤ 0.0002 * n / Real.sqrt n.size)
    (s3 : ((n.size : ℝ) ^ 2 + 1) * (coefB C₂ 300 n.size + KB * n / (n.size : ℝ) ^ 6) ≤
      0.0002 * n / Real.sqrt n.size)
    (s4 : (n.size : ℝ) * (2 * n / ((n.size ^ 2 : ℕ) : ℝ)) +
      (((n.size ^ 2 : ℕ) : ℝ) + 1) * ((n.size : ℝ) * n.size) ≤ 0.0002 * n / Real.sqrt n.size)
    (s5 : 2 * Real.sqrt ((n : ℝ) - 1) * Real.log ((n : ℝ) - 1) ≤
      0.001 * n / Real.sqrt n.size) :
    (n : ℝ) / (20 * Real.sqrt n.size) ≤ Tsum n := by
  set L := n.size with hLdef
  set D0 := L ^ 2 with hD0
  set 𝒟 := Dset n D0
  set ψ0 := ψ ((n : ℝ) - 1) with hψ0
  set η := eta 300 L with hηdef
  set I := ∫ γ in (-η)..η, (Phi L n γ).re with hIdef
  have hLr : (1200 : ℝ) ≤ L := by exact_mod_cast hL
  have hsqL : 0 < Real.sqrt L := Real.sqrt_pos.2 (by linarith)
  have hD01 : 1 ≤ D0 := Nat.one_le_pow _ _ (by omega)
  have hnr : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn1 : (1 : ℝ) ≤ n := by
    have : 1 ≤ n := le_trans hD01 hD0n
    exact_mod_cast this
  -- the pieces
  have hsub : 𝒟 ⊆ Dodd n := by
    intro d hd
    simp only [𝒟, Dset, Dodd, mem_filter, mem_range] at hd ⊢
    exact ⟨by omega, hd.2.1⟩
  have hAw := Aw_eq n
  rw [← sum_sdiff hsub] at hAw
  have hrest := rest_le (L := L) (Nat.lt_size_self n) hD01
  have hF1 := (D5SmallFreq.F1_of hc.hℓ hc.hηlow hc.hηq) n
  have hη0 : 0 ≤ η := by simp only [η, D5TheoremG.eta]; positivity
  have hIlow : 1 / (2 * π * Real.sqrt (ell L)) ≤ I := hF1.2.2
  have hI0 : 0 ≤ I := le_trans (by positivity) hIlow
  have hI1 : I ≤ 1 := by
    have hcP : Continuous fun γ => (Phi L n γ).re :=
      Complex.continuous_re.comp (D5TheoremG.continuous_Phi L n)
    have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith : -η ≤ η)
      (hcP.intervalIntegrable _ _) (continuous_const.intervalIntegrable (-η) η)
      (fun γ _ => (Complex.re_le_norm _).trans (norm_Phi_le L n γ) : ∀ γ ∈ Set.Icc (-η) η,
        (Phi L n γ).re ≤ (1 : ℝ))
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    have := hc.hηq
    simp only [I]; nlinarith
  have hA0 := coefA_nonneg (L := L) (by norm_num) hc.hM2.1
  have hB0 := coefB_nonneg (C₂ := C₂) (L := L) hC (by norm_num) hc.hM2.1
  have hψ0 : 0 ≤ ψ0 := Chebyshev.psi_nonneg _
  have hmain := sum_lower 𝒟 (fun d => (moebius d : ℝ)) (Bd n)
    (fun d => D5TheoremS.psiq (qd n d) (rd n d) n) (fun d => 1 / (Nat.totient (qd n d) : ℝ))
    fphi I ψ0 E (coefA 300 L) (coefB C₂ 300 L) (KB * n / (L : ℝ) ^ 6)
    (fun d _ => by
      have h := abs_moebius_le_one (n := d)
      exact_mod_cast h)
    (fun d hd => by
      simp only [𝒟, Dset, mem_filter, mem_range] at hd
      exact Bd_approx hP2 hC hc hd.2.1 (Nat.lt_succ_iff.mp hd.1) hL hR hrun hRL hη)
    (fun d hd => by
      have := hSW d hd
      rwa [mul_one_div])
    (fun d hd => by
      simp only [𝒟, Dset, mem_filter, mem_range] at hd
      have hd0 : d ≠ 0 := by omega
      rw [fphi_apply hd0, totient_qd hd.2.1]
      have h1 := (totient_cn n).1
      have h2 : (0 : ℝ) < Nat.totient (d ^ 2) := by
        exact_mod_cast Nat.totient_pos.2 (pow_pos (Nat.pos_of_ne_zero hd0) 2)
      exact one_div_le_one_div_of_le h2 (by nlinarith))
    hI0 hI1 hA0 hψ0
  -- the singular series
  have hS : ∑ d ∈ 𝒟, (moebius d : ℝ) * (1 / (Nat.totient (qd n d) : ℝ)) =
      (1 / (Nat.totient (cn n) : ℝ)) * ∑ d ∈ 𝒟, (moebius d : ℝ) * fphi d := by
    rw [mul_sum]
    refine sum_congr rfl fun d hd => ?_
    simp only [𝒟, Dset, mem_filter, mem_range] at hd
    have hd0 : d ≠ 0 := by omega
    rw [fphi_apply hd0, totient_qd hd.2.1]
    have h1 := (totient_cn n).1
    have h2 : (0 : ℝ) < Nat.totient (d ^ 2) := by
      exact_mod_cast Nat.totient_pos.2 (pow_pos (Nat.pos_of_ne_zero hd0) 2)
    field_simp
  have hsing := sing_series n hD01
  have hsqD : Real.sqrt ((D0 : ℕ) : ℝ) = L := by
    rw [hD0]; push_cast; exact Real.sqrt_sq (Nat.cast_nonneg _)
  rw [hsqD] at hsing
  have hX : (0.7343 : ℝ) ≤ ∑ d ∈ 𝒟, (moebius d : ℝ) * fphi d := by
    have : 2 / (L : ℝ) ≤ 0.0017 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hφc := totient_cn n
  have hSlow : (0.36715 : ℝ) ≤ ∑ d ∈ 𝒟, (moebius d : ℝ) * (1 / (Nat.totient (qd n d) : ℝ)) := by
    rw [hS]
    rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]
    nlinarith
  -- `I ψ S ≥ 0.05253 n/√L`
  have hell : Real.sqrt (ell L) ≤ Real.sqrt L := by
    apply Real.sqrt_le_sqrt
    unfold D5TheoremG.ell
    exact_mod_cast Nat.sub_le _ _
  have hIL : 1 / (2 * π * Real.sqrt L) ≤ I := by
    refine le_trans ?_ hIlow
    have hsℓ : 0 < Real.sqrt (ell L) := Real.sqrt_pos.2 (by exact_mod_cast hc.hℓ)
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hell (by positivity))
  set q := (n : ℝ) / Real.sqrt L with hq
  have hq0 : 0 ≤ q := by positivity
  have hmainterm : 0.05253 * q ≤ I * ψ0 * ∑ d ∈ 𝒟, (moebius d : ℝ) *
      (1 / (Nat.totient (qd n d) : ℝ)) := by
    have h1 : 0.899 * q / (2 * π) ≤ I * ψ0 := by
      have : 1 / (2 * π * Real.sqrt L) * (0.899 * n) ≤ I * ψ0 :=
        mul_le_mul hIL hψlow (by positivity) hI0
      have e : 1 / (2 * π * Real.sqrt L) * (0.899 * n) = 0.899 * q / (2 * π) := by
        rw [hq]; field_simp
      linarith
    have hpi := Real.pi_lt_d4
    have h2 : 0.05253 * q ≤ 0.899 * q / (2 * π) * 0.36715 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have k : 0.05253 * (2 * π) ≤ 0.899 * 0.36715 := by linarith
      have := mul_le_mul_of_nonneg_left k hq0
      linarith
    have h3 : 0 ≤ 0.899 * q / (2 * π) := div_nonneg (mul_nonneg (by norm_num) hq0) (by positivity)
    calc 0.05253 * q ≤ 0.899 * q / (2 * π) * 0.36715 := h2
      _ ≤ I * ψ0 * ∑ d ∈ 𝒟, (moebius d : ℝ) * (1 / (Nat.totient (qd n d) : ℝ)) :=
          mul_le_mul h1 hSlow (by norm_num) (by positivity)
  -- the errors of `hmain`
  have hcard := card_Dset_le n D0
  have hcardL : ((𝒟.card : ℕ) : ℝ) ≤ (L : ℝ) ^ 2 + 1 := by
    have : ((D0 : ℕ) : ℝ) = (L : ℝ) ^ 2 := by rw [hD0]; push_cast; ring
    rw [this] at hcard; exact hcard
  have hE0 : 0 ≤ E := by
    have h1 : 1 ∈ 𝒟 := by
      simp only [𝒟, Dset, mem_filter, mem_range]
      exact ⟨by omega, by norm_num, Nat.coprime_one_left n, squarefree_one⟩
    exact (abs_nonneg _).trans (hSW 1 h1)
  have hψup : ψ0 ≤ 6 * n := by
    have := Chebyshev.psi_le_const_mul_self (x := (n : ℝ) - 1) (by linarith)
    have h4 : Real.log 4 < 2 := by
      have := Real.log_two_lt_d9
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
    nlinarith
  have hfsum := sum_fphi_le n D0
  have hfsum0 : 0 ≤ ∑ d ∈ 𝒟, fphi d := sum_nonneg fun d _ => fphi_nonneg d
  have err1 : I * 𝒟.card * E ≤ 0.0001 * q := by
    calc I * 𝒟.card * E ≤ 1 * ((L : ℝ) ^ 2 + 1) * E := by gcongr
      _ ≤ 0.0001 * q := by rw [one_mul]; exact s1.trans (le_of_eq (by rw [hq]; ring))
  have err2 : coefA 300 L * (ψ0 * ∑ d ∈ 𝒟, fphi d + 𝒟.card * E) ≤ 0.0002 * q := by
    calc coefA 300 L * (ψ0 * ∑ d ∈ 𝒟, fphi d + 𝒟.card * E)
        ≤ coefA 300 L * (6 * n * (1 + Real.log ((L ^ 2 : ℕ) : ℝ)) + ((L : ℝ) ^ 2 + 1) * E) := by
          gcongr
      _ ≤ 0.0002 * q := s2.trans (le_of_eq (by rw [hq]; ring))
  have err3 : 𝒟.card * (coefB C₂ 300 L + KB * n / (L : ℝ) ^ 6) ≤ 0.0002 * q := by
    have : 0 ≤ coefB C₂ 300 L + KB * n / (L : ℝ) ^ 6 := by
      have := D5TheoremG.KB_pos; positivity
    calc (𝒟.card : ℝ) * (coefB C₂ 300 L + KB * n / (L : ℝ) ^ 6)
        ≤ ((L : ℝ) ^ 2 + 1) * (coefB C₂ 300 L + KB * n / (L : ℝ) ^ 6) := by gcongr
      _ ≤ 0.0002 * q := s3.trans (le_of_eq (by rw [hq]; ring))
  have err4 : |∑ d ∈ Dodd n \ 𝒟, (moebius d : ℝ) * Bd n d| ≤ 0.0002 * q := by
    exact hrest.trans (s4.trans (le_of_eq (by rw [hq]; ring)))
  have hpp := Chebyshev.psi_sub_theta_le (x := (n : ℝ) - 1) (by
    have : (1200 : ℝ) ≤ n := by
      have : 1200 ≤ n := le_trans (by nlinarith) hD0n
      exact_mod_cast this
    linarith)
  have err5 : ψ0 - θ ((n : ℝ) - 1) ≤ 0.001 * q := by
    exact hpp.trans (s5.trans (le_of_eq (by rw [hq]; ring)))
  have hT := T_ge n
  have hgoal : (n : ℝ) / (20 * Real.sqrt L) = 0.05 * q := by rw [hq]; field_simp; norm_num
  unfold Tsum
  rw [hgoal]
  have hdiff := neg_abs_le (∑ d ∈ Dodd n \ 𝒟, (moebius d : ℝ) * Bd n d)
  linarith

open Filter

/-! ## Siegel–Walfisz for every modulus `q ≤ 4L⁴` -/

/-- The clause of Proposition F_q (`D5TheoremS.propFqSW_of_SW`) for every `1 ≤ q ≤ 4L⁴`
(the proof is the same; it uses only `q ≥ 1`). -/
theorem sw_general (hSW : PublishedInputs.SiegelWalfisz) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∃ L₁ : ℕ, ∀ n : ℕ, L₁ ≤ n.size → ∀ q r : ℕ, 1 ≤ q →
      (q : ℝ) ≤ 4 * (n.size : ℝ) ^ 4 → Nat.Coprime r q →
        |D5TheoremS.psiq q r n - ψ ((n : ℝ) - 1) / (Nat.totient q : ℝ)| ≤
          K * n * Real.exp (-(c * Real.sqrt n.size)) := by
  obtain ⟨C, hC, hN⟩ := hSW
  obtain ⟨K, hK⟩ := hN 5 (by norm_num)
  refine ⟨C / 2, by positivity, 2 * max K 0, 4096, fun n hL q r hq1 hqL hcop => ?_⟩
  set L := n.size with hLdef
  have hLr : (4096 : ℝ) ≤ L := by exact_mod_cast hL
  have hpow : 2 ^ (L - 1) ≤ n := D5TheoremG.two_pow_pred_le_size (by omega)
  have hpowr : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast hpow
  set x : ℝ := (n : ℝ) - 1 with hx
  have h22 : (2 : ℝ) ^ (L - 1) = 2 * 2 ^ (L - 2) := by rw [← pow_succ']; congr 1; omega
  have h4 : (4 : ℝ) ≤ 2 ^ (L - 2) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (L - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hxlow : (2 : ℝ) ^ (L - 2) ≤ x := by rw [hx]; linarith
  have hx2 : 2 ≤ x := by linarith
  have hxn : x ≤ n := by rw [hx]; linarith
  have hlogx : (L : ℝ) / 4 ≤ Real.log x := by
    have := Real.log_le_log (by positivity) hxlow
    rw [Real.log_pow] at this
    have hc : ((L - 2 : ℕ) : ℝ) = (L : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hc] at this
    have := Real.log_two_gt_d9
    nlinarith
  have hqlog : (q : ℝ) ≤ Real.log x ^ (5 : ℝ) := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h1 : ((L : ℝ) / 4) ^ 5 ≤ Real.log x ^ 5 := pow_le_pow_left₀ (by positivity) hlogx 5
    have h2 : 4 * (L : ℝ) ^ 4 ≤ ((L : ℝ) / 4) ^ 5 := by
      have : ((L : ℝ) / 4) ^ 5 = (L : ℝ) ^ 4 * (L / 1024) := by ring
      rw [this]
      have : (4 : ℝ) ≤ L / 1024 := by rw [le_div_iff₀ (by norm_num)]; linarith
      nlinarith [pow_pos (by linarith : (0 : ℝ) < L) 4]
    linarith
  have hlog1 : (1 : ℝ) ≤ Real.log x ^ (5 : ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hA := hK x hx2 q hq1 hqlog r (Nat.Coprime.symm hcop |>.symm)
  have hB := hK x hx2 1 le_rfl (by exact_mod_cast hlog1) 0 (Nat.coprime_zero_left 1 |>.mpr rfl)
  rw [← D5TheoremS.psiq_eq_psiQA] at hA
  rw [← D5TheoremS.psi_eq_psiQA_one, Nat.totient_one, Nat.cast_one, div_one] at hB
  have hexp : Real.exp (-(C * Real.sqrt (Real.log x))) ≤ Real.exp (-(C / 2 * Real.sqrt L)) := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    have : Real.sqrt L / 2 ≤ Real.sqrt (Real.log x) := by
      rw [show Real.sqrt L / 2 = Real.sqrt (L / 4) by
        rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
      exact Real.sqrt_le_sqrt hlogx
    nlinarith
  have hφ : (1 : ℝ) ≤ Nat.totient q := by exact_mod_cast Nat.totient_pos.2 (by omega)
  set E := Real.exp (-(C / 2 * Real.sqrt L))
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hK' : K ≤ max K 0 := le_max_left _ _
  have hK0 : 0 ≤ max K 0 := le_max_right _ _
  have hx0 : 0 ≤ x := by linarith
  have bA : K * x * Real.exp (-(C * Real.sqrt (Real.log x))) ≤ max K 0 * n * E := by
    calc K * x * Real.exp (-(C * Real.sqrt (Real.log x)))
        ≤ max K 0 * x * Real.exp (-(C * Real.sqrt (Real.log x))) := by gcongr
      _ ≤ max K 0 * n * E := by gcongr
  have key : D5TheoremS.psiq q r n - ψ x / Nat.totient q =
      (D5TheoremS.psiq q r n - x / Nat.totient q) + (x - ψ x) / Nat.totient q := by ring
  rw [key]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < Nat.totient q), abs_sub_comm x]
  have hdiv : |ψ x - x| / (Nat.totient q : ℝ) ≤ |ψ x - x| :=
    div_le_self (abs_nonneg _) hφ
  linarith

/-! ## The coefficients of F_q for large `L` -/

theorem KZ_le {C₂ : ℝ} {L : ℕ} (hc : CondsS C₂ 300 L) (hL : 1 ≤ L) (k : ℕ) (hk : k ≤ 10) :
    (Kpar 300 L : ℝ) ^ 2 * Zpar 300 L ^ (2 * Kpar 300 L) * (L : ℝ) ^ k *
      (2 : ℝ) ^ (-(mu L : ℝ) / 8) ≤ 1 / (L : ℝ) ^ (11 - k) := by
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hQ := hc.hQ
  have hZ0 : 0 ≤ Zpar 300 L ^ (2 * Kpar 300 L) := pow_nonneg (by linarith [hc.hM2.1]) _
  set Q := (Kpar 300 L : ℝ) ^ 2 * Zpar 300 L ^ (2 * Kpar 300 L) * (2 : ℝ) ^ (-(mu L : ℝ) / 8)
  have hQ0 : 0 ≤ Q := by positivity
  have e1 : (Kpar 300 L : ℝ) ^ 2 * Zpar 300 L ^ (2 * Kpar 300 L) * (L : ℝ) ^ 10 *
      (2 : ℝ) ^ (-(mu L : ℝ) / 8) = Q * (L : ℝ) ^ 10 := by simp only [Q]; ring
  have e2 : (Kpar 300 L : ℝ) ^ 2 * Zpar 300 L ^ (2 * Kpar 300 L) * (L : ℝ) ^ k *
      (2 : ℝ) ^ (-(mu L : ℝ) / 8) = Q * (L : ℝ) ^ k := by simp only [Q]; ring
  rw [e1] at hQ; rw [e2]
  have hL0 : (0 : ℝ) < L := by linarith
  have h11 : (L : ℝ) ^ 11 = (L : ℝ) ^ k * (L : ℝ) ^ (11 - k) := by
    rw [← pow_add]; congr 1; omega
  have h10 : (L : ℝ) ^ 10 * L = (L : ℝ) ^ 11 := by ring
  have hQ' : Q * (L : ℝ) ^ 11 ≤ 1 := by
    rw [← h10, ← mul_assoc]; rw [le_div_iff₀ hL0] at hQ; linarith
  rw [h11] at hQ'
  rw [le_div_iff₀ (by positivity)]; linarith

/-- `coefA ≤ (7.2·10⁶ π t⁴ + 8)/L`, `t = ln L`. -/
theorem coefA_le {C₂ : ℝ} {L : ℕ} (hc : CondsS C₂ 300 L) (hL : 1 ≤ L) :
    coefA 300 L ≤ (7.2e6 * π * Real.log L ^ 4 + 8) / L := by
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have ht0 : 0 ≤ Real.log L := Real.log_nonneg hLr
  have hη0 : 0 ≤ eta 300 L := by unfold D5TheoremG.eta; positivity
  have hηq := hc.hηq
  have hμ := hc.hμU
  have hμ0 : (0 : ℝ) ≤ mu L := Nat.cast_nonneg _
  have hK := KZ_le hc hL 0 (by norm_num)
  rw [pow_zero, mul_one, Nat.sub_zero] at hK
  have hZ0 : 0 ≤ Zpar 300 L ^ (2 * Kpar 300 L) := pow_nonneg (by linarith [hc.hM2.1]) _
  have h4 : (2 : ℝ) ^ (-(mu L : ℝ) / 4) ≤ (2 : ℝ) ^ (-(mu L : ℝ) / 8) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hKZ : (Kpar 300 L : ℝ) ^ 2 * Zpar 300 L ^ (2 * Kpar 300 L) * (2 : ℝ) ^ (-(mu L : ℝ) / 4) ≤
      1 / L := by
    have hL11 : (L : ℝ) ≤ (L : ℝ) ^ 11 := by
      calc (L : ℝ) = L ^ 1 := (pow_one _).symm
        _ ≤ L ^ 11 := pow_le_pow_right₀ hLr (by norm_num)
    calc _ ≤ (Kpar 300 L : ℝ) ^ 2 * Zpar 300 L ^ (2 * Kpar 300 L) * (2 : ℝ) ^ (-(mu L : ℝ) / 8) :=
          by gcongr
      _ ≤ 1 / (L : ℝ) ^ 11 := hK
      _ ≤ 1 / L := one_div_le_one_div_of_le hL0 hL11
  have hL3 : ((L : ℝ) ^ 3)⁻¹ ≤ 1 / L := by
    rw [← one_div]
    exact one_div_le_one_div_of_le hL0 (by
      calc (L : ℝ) = L ^ 1 := (pow_one _).symm
        _ ≤ L ^ 3 := pow_le_pow_right₀ hLr (by norm_num))
  have hp1 : 16 * π * eta 300 L ^ 2 * mu L ≤ 7.2e6 * π * Real.log L ^ 4 / L := by
    rw [hc.hη2]
    have : 16 * π * ((300 : ℝ) ^ 2 * (Real.log L / L)) * mu L =
        16 * π * 300 ^ 2 * (mu L : ℝ) * Real.log L / L := by ring
    rw [this, div_le_div_iff_of_pos_right hL0]
    have hpi := Real.pi_pos
    have := mul_le_mul_of_nonneg_left hμ (by positivity : (0 : ℝ) ≤ 16 * π * 300 ^ 2 * Real.log L)
    nlinarith
  have hp2 : 2 * eta 300 L * (4 * ((L : ℝ) ^ 3)⁻¹ + 12 * (Kpar 300 L : ℝ) ^ 2 *
      Zpar 300 L ^ (2 * Kpar 300 L) * (2 : ℝ) ^ (-(mu L : ℝ) / 4)) ≤ 8 / L := by
    have hin : 4 * ((L : ℝ) ^ 3)⁻¹ + 12 * (Kpar 300 L : ℝ) ^ 2 *
        Zpar 300 L ^ (2 * Kpar 300 L) * (2 : ℝ) ^ (-(mu L : ℝ) / 4) ≤ 16 / L := by
      have : 12 * ((Kpar 300 L : ℝ) ^ 2 * Zpar 300 L ^ (2 * Kpar 300 L) *
          (2 : ℝ) ^ (-(mu L : ℝ) / 4)) ≤ 12 * (1 / L) := by gcongr
      have e : (16 : ℝ) / L = 4 * (1 / L) + 12 * (1 / L) := by ring
      rw [e]; nlinarith
    have hin0 : 0 ≤ 4 * ((L : ℝ) ^ 3)⁻¹ + 12 * (Kpar 300 L : ℝ) ^ 2 *
        Zpar 300 L ^ (2 * Kpar 300 L) * (2 : ℝ) ^ (-(mu L : ℝ) / 4) := by positivity
    calc _ ≤ (2 : ℝ) * (1 / 4) * (16 / L) := by gcongr
      _ = 8 / L := by ring
  unfold coefA
  rw [add_div]
  linarith

/-- `coefB ≤ 18 C₂ 2^L / L⁵`. -/
theorem coefB_le {C₂ : ℝ} (hC : 0 ≤ C₂) {L : ℕ} (hc : CondsS C₂ 300 L) (hL : 1 ≤ L) :
    coefB C₂ 300 L ≤ 18 * C₂ * 2 ^ L / (L : ℝ) ^ 5 := by
  have hK := KZ_le hc hL 6 (by norm_num)
  have hη0 : 0 ≤ eta 300 L := by unfold D5TheoremG.eta; positivity
  have hηq := hc.hηq
  have hZ0 : 0 ≤ Zpar 300 L ^ (2 * Kpar 300 L) := pow_nonneg (by linarith [hc.hM2.1]) _
  have e : coefB C₂ 300 L = 72 * C₂ * eta 300 L * ((Kpar 300 L : ℝ) ^ 2 *
      Zpar 300 L ^ (2 * Kpar 300 L) * (L : ℝ) ^ 6 * (2 : ℝ) ^ (-(mu L : ℝ) / 8)) * 2 ^ L := by
    unfold coefB; ring
  rw [e]
  have hX : 0 ≤ (Kpar 300 L : ℝ) ^ 2 * Zpar 300 L ^ (2 * Kpar 300 L) * (L : ℝ) ^ 6 *
      (2 : ℝ) ^ (-(mu L : ℝ) / 8) := by positivity
  calc 72 * C₂ * eta 300 L * ((Kpar 300 L : ℝ) ^ 2 * Zpar 300 L ^ (2 * Kpar 300 L) *
        (L : ℝ) ^ 6 * (2 : ℝ) ^ (-(mu L : ℝ) / 8)) * 2 ^ L
      ≤ 72 * C₂ * (1 / 4) * (1 / (L : ℝ) ^ (11 - 6)) * 2 ^ L := by gcongr
    _ = 18 * C₂ * 2 ^ L / (L : ℝ) ^ 5 := by norm_num; ring

/-! ## Theorem S -/

theorem ev_condA {c K : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℕ in atTop, ((L : ℝ) ^ 2 + 1) * Real.sqrt L * K * Real.exp (-(c * Real.sqrt L)) ≤
      0.0001 := by
  have hx : Tendsto (fun L : ℕ => c * Real.sqrt L) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 6).comp hx
  set M := 2 * |K| * (c ^ 6)⁻¹ + 1 with hMdef
  have hM : 0 < M := by positivity
  have hev := (tendsto_order.1 h).2 (0.0001 / M) (by positivity)
  filter_upwards [hev, eventually_ge_atTop 1] with L hL hL1
  simp only [Function.comp] at hL
  set x := Real.sqrt (L : ℝ)
  have hL1r : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hx1 : 1 ≤ x := Real.one_le_sqrt.2 hL1r
  have hx2 : x ^ 2 = L := Real.sq_sqrt (by linarith)
  set g := (c * x) ^ 6 * Real.exp (-(c * x))
  have hE0 : 0 ≤ Real.exp (-(c * x)) := (Real.exp_pos _).le
  have hg0 : 0 ≤ g := by positivity
  have hpoly : ((L : ℝ) ^ 2 + 1) * x ≤ 2 * (c ^ 6)⁻¹ * (c * x) ^ 6 := by
    have e : 2 * (c ^ 6)⁻¹ * (c * x) ^ 6 = 2 * x ^ 6 := by
      rw [mul_pow]; field_simp
    rw [e, ← hx2]
    have a1 : x ^ 5 ≤ x ^ 6 := pow_le_pow_right₀ hx1 (by norm_num)
    have a2 : x ≤ x ^ 6 := by
      calc x = x ^ 1 := (pow_one x).symm
        _ ≤ x ^ 6 := pow_le_pow_right₀ hx1 (by norm_num)
    nlinarith
  have hK : K ≤ |K| := le_abs_self K
  have hA0 : 0 ≤ ((L : ℝ) ^ 2 + 1) * x := by positivity
  calc ((L : ℝ) ^ 2 + 1) * x * K * Real.exp (-(c * x))
      ≤ ((L : ℝ) ^ 2 + 1) * x * |K| * Real.exp (-(c * x)) := by gcongr
    _ ≤ 2 * (c ^ 6)⁻¹ * (c * x) ^ 6 * |K| * Real.exp (-(c * x)) := by gcongr
    _ = (2 * |K| * (c ^ 6)⁻¹) * g := by simp only [g]; ring
    _ ≤ M * g := by gcongr; linarith
    _ ≤ M * (0.0001 / M) := by gcongr
    _ = 0.0001 := by field_simp

set_option maxHeartbeats 2000000 in
/-- **Theorem S** (D5 §9, environment `thmE`), from P2 (`P2C C₂`) and Siegel–Walfisz.
Paper: the proof after Theorem S, with `K₂ = 300`, `D₀ = L²`. Propositions B, B′ are theorems
(`UstarFinal`); Proposition F_q is `D5TheoremS.fqBound_of`. -/
theorem theoremS_of {C₂ : ℝ} (hP2 : D5SmallFreq.P2C C₂) (hC : 0 ≤ C₂)
    (hSW : PublishedInputs.SiegelWalfisz) : D5TheoremS.TheoremS := by
  obtain ⟨c, hc0, Ksw, L₁sw, hsw⟩ := sw_general hSW
  obtain ⟨X₀, hX₀⟩ := D5SmallFreq.psi_ge_09
  have hpow : Tendsto (fun L : ℕ => (2 : ℝ) ^ L / 2 - 1) atTop atTop := by
    have := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
    exact tendsto_atTop_add_const_right _ (-1)
      (this.atTop_div_const (by norm_num : (0 : ℝ) < 2)) |>.congr fun L => by ring
  set M := 36 * C₂ + KB with hMdef
  have hM0 : 0 ≤ M := by have := D5TheoremG.KB_pos; positivity
  set cB : ℝ := 0.0002 / (19 * (7.2e6 * π + 8)) with hcB
  have hcB0 : 0 < cB := by positivity
  have hK2' : (0 : ℝ) < 300 ^ 2 := by norm_num
  have ev := (D5SmallFreq.ev_log_ge 2).and ((D5SmallFreq.ev_log_ge (1 / (2 * π ^ 2 * 300 ^ 2))).and
    ((D5SmallFreq.ev_log_ge (max 1 (4 * (D5SmallFreq.cK 300 + 1) / 0.34))).and
    ((D5SmallFreq.ev_log_ge ((D5SmallFreq.Cq 300 + 1) / 0.08)).and
    ((D5SmallFreq.ev_log_le 3 (s := 1) one_pos (by norm_num : (0 : ℝ) < 1 / 20)).and
    ((D5SmallFreq.ev_log_le 1 (s := 1) one_pos (by positivity : (0 : ℝ) < 1 / (16 * 300 ^ 2))).and
    ((D5SmallFreq.ev_log_le 3 (s := 1) one_pos (by positivity : (0 : ℝ) < 1 / (6 * π))).and
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (3600 * C₂ + 1800)).and
    ((D5SmallFreq.ev_log_ge ((Cq10 300 + 1) / 0.08)).and
    ((eventually_ge_atTop L₁sw).and
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (4e8 + 10000 * M + 1)).and
    ((D5SmallFreq.ev_log_le 5 (s := 1 / 2) (by norm_num) hcB0).and
    (((tendsto_order.1 (tendsto_pow_const_div_const_pow_of_one_lt 5
        (by norm_num : (1 : ℝ) < 2))).2 1e-8 (by norm_num)).and
    ((hpow.eventually_ge_atTop X₀).and
    ((D5SmallFreq.ev_log_le 1 (s := 1) one_pos (by norm_num : (0 : ℝ) < 1e-8)).and
    (ev_condA (K := Ksw) hc0)))))))))))))))
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 ev
  refine ⟨L₀, fun n hn hruns => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16⟩ := hL₀ _ hn
  set L := n.size with hLdef
  set t := Real.log L with htdef
  rw [Real.rpow_one] at e5 e6 e7 e15
  rw [pow_one] at e6 e15
  have hM10 : (0 : ℝ) ≤ 10000 * M := by positivity
  have hLr : (4e8 : ℝ) ≤ L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hL0 : (0 : ℝ) < L := by linarith
  have hL1200 : 1200 ≤ L := by
    have : (1200 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have ht1 : 1 ≤ t := by linarith
  -- `CondsS`
  have hc : CondsS C₂ 300 L := by
    refine condsS_at_L hC (by norm_num) e1 e2 ?_ e4 ?_ ?_ ?_ e8 e9
    · have h1 := le_max_left 1 (4 * (D5SmallFreq.cK 300 + 1) / 0.34)
      have h2 := le_max_right 1 (4 * (D5SmallFreq.cK 300 + 1) / 0.34)
      nlinarith
    · rw [mul_comm, ← le_div_iff₀ (by norm_num), div_eq_mul_inv]; linarith [e5]
    · have h := mul_le_mul_of_nonneg_left e6 (by positivity : (0 : ℝ) ≤ 16 * 300 ^ 2)
      rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at h
      exact h
    · have h := mul_le_mul_of_nonneg_left e7 (by positivity : (0 : ℝ) ≤ 6 * π)
      rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at h
      exact h
  -- `η ≤ 0.04`
  have hη : eta 300 L ≤ 0.04 := by
    have h2 := hc.hη2
    have hη0 : 0 ≤ eta 300 L := by unfold D5TheoremG.eta; positivity
    have : t / L ≤ 1e-8 := by rw [div_le_iff₀ hL0]; linarith
    have : eta 300 L ^ 2 ≤ 0.04 ^ 2 := by rw [h2]; nlinarith
    nlinarith
  -- the run hypothesis
  set T : ℝ := (L : ℝ) / (1.3e6 * Real.log L) - 5 with hT
  set R := ⌊T⌋₊ with hRdef
  have hrun : NoRun n L R := D5TheoremJ.noRun_of_runsAtMost hruns
  have hT1 : 1 ≤ T := D5TheoremJ.one_le_of_runsAtMost hruns (by omega)
  have hR : 1 ≤ R := Nat.one_le_floor_iff _ |>.mpr hT1
  have hlogL : 0 < Real.log L := by linarith
  have hRL : ((R : ℝ) + 5) * (1.3e6 * Real.log L) ≤ L := by
    have hRT : (R : ℝ) ≤ T := Nat.floor_le (by linarith)
    have : (R : ℝ) + 5 ≤ (L : ℝ) / (1.3e6 * Real.log L) := by linarith
    rwa [le_div_iff₀ (by positivity)] at this
  -- sizes of `n`
  have hpow2 : 2 ^ (L - 1) ≤ n := D5TheoremG.two_pow_pred_le_size (by omega)
  have hpowr : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast hpow2
  have h2L : (2 : ℝ) ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
  have h2Ln : (2 : ℝ) ^ L ≤ 2 * n := by linarith
  have hL5 : (L : ℝ) ^ 5 ≤ 1e-8 * 2 ^ L := by
    have := e13.le; rwa [div_le_iff₀ (by positivity)] at this
  have hL2L5 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 5 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL3L5 : (L : ℝ) ^ 3 ≤ (L : ℝ) ^ 5 := pow_le_pow_right₀ hL1 (by norm_num)
  have hnr : (0 : ℝ) < n := by
    have : (1 : ℝ) ≤ 2 ^ (L - 1) := one_le_pow₀ (by norm_num)
    linarith
  have hnbig : (L : ℝ) ^ 5 ≤ 2e-8 * n := by linarith
  have hD0n : L ^ 2 ≤ n := by
    have : ((L ^ 2 : ℕ) : ℝ) ≤ n := by push_cast; nlinarith
    exact_mod_cast this
  have h900 : 900 ≤ n := by
    have : (900 : ℝ) ≤ n := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4e8) hLr 5]
    exact_mod_cast this
  have hn900 : (900 : ℝ) ≤ n := by exact_mod_cast h900
  -- `√L`
  set r := Real.sqrt (L : ℝ) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hL0
  have hrr : r * r = L := Real.mul_self_sqrt hL0.le
  have hr20000 : 20000 ≤ r := by
    rw [hr, show (20000 : ℝ) = Real.sqrt (20000 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hrL : r ≤ L := by nlinarith
  -- Siegel–Walfisz for every `q_d`
  set E := Ksw * n * Real.exp (-(c * Real.sqrt L)) with hEdef
  have hSWd : ∀ d ∈ Dset n (L ^ 2), |D5TheoremS.psiq (qd n d) (rd n d) n -
      ψ ((n : ℝ) - 1) / (Nat.totient (qd n d) : ℝ)| ≤ E := by
    intro d hd
    simp only [Dset, mem_filter, mem_range] at hd
    exact hsw n e10 (qd n d) (rd n d) (qd_pos hd.2.1) (qd_le (Nat.lt_succ_iff.mp hd.1))
      (rd_coprime hd.2.1 hd.2.2.1)
  -- `ψ(n-1) ≥ 0.899 n`
  have hψlow : 0.899 * (n : ℝ) ≤ ψ ((n : ℝ) - 1) := by
    have h1 : X₀ ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ^ L / 2 - 1 ≤ (n : ℝ) - 1 := by linarith
      linarith
    have := hX₀ _ h1
    linarith
  -- s1
  have s1 : ((L : ℝ) ^ 2 + 1) * E ≤ 0.0001 * n / Real.sqrt L := by
    rw [hEdef, ← hr]
    have e : ((L : ℝ) ^ 2 + 1) * (Ksw * n * Real.exp (-(c * r))) =
        (((L : ℝ) ^ 2 + 1) * r * Ksw * Real.exp (-(c * r))) * n / r := by
      field_simp
    rw [e]
    gcongr
  have hE1 : ((L : ℝ) ^ 2 + 1) * E ≤ n := by
    refine s1.trans ?_
    rw [← hr, div_le_iff₀ hr0]; nlinarith
  -- s2
  have hcoefA := coefA_le hc (by omega)
  have hA0 := coefA_nonneg (L := L) (by norm_num) hc.hM2.1
  have hlogL2 : Real.log ((L ^ 2 : ℕ) : ℝ) = 2 * t := by
    push_cast; rw [Real.log_pow]; push_cast; ring
  have s2 : coefA 300 L * (6 * n * (1 + Real.log ((L ^ 2 : ℕ) : ℝ)) +
      ((L : ℝ) ^ 2 + 1) * E) ≤ 0.0002 * n / Real.sqrt L := by
    rw [hlogL2, ← hr]
    have hb : 6 * n * (1 + 2 * t) + ((L : ℝ) ^ 2 + 1) * E ≤ n * (7 + 12 * t) := by nlinarith
    have hb0 : 0 ≤ 6 * n * (1 + 2 * t) + ((L : ℝ) ^ 2 + 1) * E := by
      have : 0 ≤ ((L : ℝ) ^ 2 + 1) * E := by
        have := (abs_nonneg _).trans (hSWd 1 (by
          simp only [Dset, mem_filter, mem_range]
          exact ⟨by have := Nat.one_le_pow 2 L (by omega); omega, by norm_num,
            Nat.coprime_one_left n, squarefree_one⟩))
        positivity
      positivity
    have ht4 : t ^ 4 ≤ t ^ 5 := pow_le_pow_right₀ ht1 (by norm_num)
    have ht5 : 1 ≤ t ^ 5 := one_le_pow₀ ht1
    have htt : t ≤ t ^ 5 := by
      calc t = t ^ 1 := (pow_one t).symm
        _ ≤ t ^ 5 := pow_le_pow_right₀ ht1 (by norm_num)
    have hpi := Real.pi_gt_three
    have key : (7.2e6 * π * t ^ 4 + 8) * (7 + 12 * t) ≤ 19 * (7.2e6 * π + 8) * t ^ 5 := by
      nlinarith [mul_le_mul_of_nonneg_left ht4 (by positivity : (0 : ℝ) ≤ 7.2e6 * π)]
    have key2 : 19 * (7.2e6 * π + 8) * t ^ 5 ≤ 0.0002 * r := by
      have : t ^ 5 ≤ cB * r := by rw [hr, Real.sqrt_eq_rpow]; exact e12
      rw [hcB] at this
      have h19 : (0 : ℝ) < 19 * (7.2e6 * π + 8) := by positivity
      calc 19 * (7.2e6 * π + 8) * t ^ 5 ≤ 19 * (7.2e6 * π + 8) * (0.0002 / (19 * (7.2e6 * π + 8)) * r) :=
            by gcongr
        _ = 0.0002 * r := by field_simp
    calc coefA 300 L * (6 * n * (1 + 2 * t) + ((L : ℝ) ^ 2 + 1) * E)
        ≤ (7.2e6 * π * t ^ 4 + 8) / L * (n * (7 + 12 * t)) := mul_le_mul hcoefA hb hb0 (by positivity)
      _ = (7.2e6 * π * t ^ 4 + 8) * (7 + 12 * t) * n / L := by ring
      _ ≤ 0.0002 * r * n / L :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (key.trans key2) hnr.le) hL0.le
      _ = 0.0002 * n / r := by rw [← hrr]; field_simp
  -- s3
  have hcoefB := coefB_le hC hc (by omega)
  have s3 : ((L : ℝ) ^ 2 + 1) * (coefB C₂ 300 L + KB * n / (L : ℝ) ^ 6) ≤
      0.0002 * n / Real.sqrt L := by
    rw [← hr]
    have hKB := D5TheoremG.KB_pos
    have hL56 : (L : ℝ) ^ 5 ≤ (L : ℝ) ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
    have h1 : coefB C₂ 300 L + KB * n / (L : ℝ) ^ 6 ≤ M * n / (L : ℝ) ^ 5 := by
      have a : coefB C₂ 300 L ≤ 36 * C₂ * n / (L : ℝ) ^ 5 := by
        refine hcoefB.trans (div_le_div_of_nonneg_right ?_ (by positivity))
        nlinarith [mul_le_mul_of_nonneg_left h2Ln hC]
      have b : KB * n / (L : ℝ) ^ 6 ≤ KB * n / (L : ℝ) ^ 5 := by gcongr
      have e : M * n / (L : ℝ) ^ 5 = 36 * C₂ * n / (L : ℝ) ^ 5 + KB * n / (L : ℝ) ^ 5 := by
        rw [hMdef]; ring
      linarith
    have h0 : 0 ≤ coefB C₂ 300 L + KB * n / (L : ℝ) ^ 6 := by
      have := coefB_nonneg (C₂ := C₂) (L := L) hC (by norm_num) hc.hM2.1
      positivity
    have h2 : ((L : ℝ) ^ 2 + 1) ≤ 2 * (L : ℝ) ^ 2 := by nlinarith
    calc ((L : ℝ) ^ 2 + 1) * (coefB C₂ 300 L + KB * n / (L : ℝ) ^ 6)
        ≤ 2 * (L : ℝ) ^ 2 * (M * n / (L : ℝ) ^ 5) := mul_le_mul h2 h1 h0 (by positivity)
      _ = 2 * M * n / (L : ℝ) ^ 3 := by field_simp
      _ ≤ 0.0002 * n / r := by
          rw [div_le_div_iff₀ (by positivity) hr0]
          have hLM : 10000 * M ≤ L := by linarith
          have : 2 * M * r ≤ 0.0002 * (L : ℝ) ^ 3 := by
            have : 2 * M * r ≤ 2 * M * L := by gcongr
            nlinarith
          nlinarith
  -- s4
  have s4 : (L : ℝ) * (2 * n / ((L ^ 2 : ℕ) : ℝ)) +
      (((L ^ 2 : ℕ) : ℝ) + 1) * ((L : ℝ) * L) ≤ 0.0002 * n / Real.sqrt L := by
    rw [← hr]; push_cast
    have a : (L : ℝ) * (2 * n / (L : ℝ) ^ 2) ≤ 0.0001 * n / r := by
      rw [show (L : ℝ) * (2 * n / (L : ℝ) ^ 2) = 2 * n / L by field_simp,
        div_le_div_iff₀ hL0 hr0]
      rw [← hrr]
      have h1 : 0 ≤ 0.0001 * r - 2 := by linarith
      nlinarith [mul_nonneg (mul_nonneg hnr.le hr0.le) h1]
    have b : ((L : ℝ) ^ 2 + 1) * ((L : ℝ) * L) ≤ 0.0001 * n / r := by
      rw [le_div_iff₀ hr0]
      have h2 : ((L : ℝ) ^ 2 + 1) ≤ 2 * (L : ℝ) ^ 2 := by nlinarith
      calc ((L : ℝ) ^ 2 + 1) * ((L : ℝ) * L) * r ≤ 2 * (L : ℝ) ^ 2 * ((L : ℝ) * L) * L := by
            gcongr
        _ = 2 * (L : ℝ) ^ 5 := by ring
        _ ≤ 0.0001 * n := by linarith
    refine (add_le_add a b).trans (le_of_eq ?_); ring
  -- s5
  have s5 := D5TheoremG.pp_bound h900 (by nlinarith)
  -- the bound
  have hmain := core_S hP2 hC hc hL1200 hR hrun hRL hη hSWd hψlow hD0n s1 s2 s3 s4 s5
  unfold Tsum at hmain
  refine ⟨hmain, ?_, ?_⟩
  · have hpos : 0 < ∑ p ∈ (range (n + 1)).filter
        (fun p => p.Prime ∧ Squarefree (n - p) ∧ s p = s (n - p)), Real.log p :=
      lt_of_lt_of_le (by positivity) hmain
    obtain ⟨p, hp⟩ := Finset.nonempty_of_sum_ne_zero hpos.ne'
    simp only [mem_filter, mem_range] at hp
    have hb1 : 1 ≤ n - p := by
      by_contra h
      have : n - p = 0 := by omega
      exact not_squarefree_zero (this ▸ hp.2.2.1)
    exact ⟨p, n - p, hp.2.1, hb1, hp.2.2.1, by omega, hp.2.2.2⟩
  · set S := (range (n + 1)).filter (fun p => p.Prime ∧ Squarefree (n - p) ∧ s p = s (n - p))
    have hle : ∑ p ∈ S, Real.log p ≤ S.card • Real.log n := by
      apply sum_le_card_nsmul
      intro p hp
      simp only [S, mem_filter, mem_range] at hp
      exact Real.log_le_log (by exact_mod_cast hp.2.1.pos) (by exact_mod_cast (by omega : p ≤ n))
    rw [nsmul_eq_mul] at hle
    have hlogn : Real.log n ≤ 0.7 * L := by
      have hnlt : (n : ℝ) < 2 ^ L := by exact_mod_cast Nat.lt_size_self n
      have := Real.log_le_log hnr hnlt.le
      rw [Real.log_pow] at this
      have := Real.log_two_lt_d9
      nlinarith
    have h32 : (L : ℝ) ^ ((3 : ℝ) / 2) = L * Real.sqrt L := by
      rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
        Real.rpow_add (by linarith), Real.rpow_one]
    rw [h32, div_le_iff₀ (by positivity)]
    have hc0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have key : (n : ℝ) / (20 * Real.sqrt L) ≤ S.card * (0.7 * L) :=
      hmain.trans (hle.trans (mul_le_mul_of_nonneg_left hlogn hc0))
    rw [div_le_iff₀ (by positivity)] at key
    nlinarith

/-- **Theorem S, end to end**: from Vinogradov's estimate (`PublishedInputs.VinogradovDavenport`,
Davenport Ch. 25) and Siegel–Walfisz (`PublishedInputs.SiegelWalfisz`, Davenport Ch. 22) alone. -/
theorem theoremS_of_published (hV : PublishedInputs.VinogradovDavenport)
    (hSW : PublishedInputs.SiegelWalfisz) : D5TheoremS.TheoremS := by
  obtain ⟨C₂, hC, hP, -⟩ := D5SmallFreq.propF_of_Vinogradov hV
  exact theoremS_of hP hC hSW

end DigitSums.D5TheoremS2

#print axioms DigitSums.D5TheoremS2.sing_series
#print axioms DigitSums.D5TheoremS2.Aw_eq
#print axioms DigitSums.D5TheoremS2.rest_le
#print axioms DigitSums.D5TheoremS2.Bd_approx
#print axioms DigitSums.D5TheoremS2.core_S
#print axioms DigitSums.D5TheoremS2.sw_general
#print axioms DigitSums.D5TheoremS2.theoremS_of
#print axioms DigitSums.D5TheoremS2.theoremS_of_published
