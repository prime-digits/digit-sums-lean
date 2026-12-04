import Mathlib

/-!
# D8: divisor moments (Lemma `lem:div-moments`)

Paper: `notes/round4-2026-11-25/papers-staging/D8-central-without-note/central_without_the_note.tex`,
Lemma `lem:div-moments` (Divisor moments), subsection "The constant `C_N` is 2".

* `tauk k = ζ ^ k` in the Dirichlet ring, so `tauk k n` is the number of `k`-tuples with product `n`
  (`tauk 2 = σ 0 = τ`, see `tauk_two_eq_sigma_zero`).
* (a) `tau_sq_le_tauk_four`, `tau_pow_four_le_tauk_sixteen`.
* (b) `sum_tauk_le`: `∑_{n ≤ X} τ_k(n) ≤ X (ln X + k - 1)^(k-1) / (k-1)!` for `k ≥ 1`, real `X ≥ 1`,
  and the consequences `sum_tau_sq_le`, `sum_tau_pow_four_le`.
-/

open Finset ArithmeticFunction

namespace DigitSums.D8DivMoments

/-- `τ_k = ζ^k` (k-fold Dirichlet convolution of the constant function 1 on positive integers). -/
noncomputable def tauk (k : ℕ) : ArithmeticFunction ℕ := (ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k

lemma tauk_isMultiplicative (k : ℕ) : (tauk k).IsMultiplicative := by
  unfold tauk
  exact isMultiplicative_zeta.pow


lemma tauk_succ_apply (k n : ℕ) : tauk (k + 1) n = ∑ d ∈ n.divisors, tauk k d := by
  unfold tauk
  rw [pow_succ]
  exact mul_zeta_apply

lemma tauk_one_apply {n : ℕ} (hn : n ≠ 0) : tauk 1 n = 1 := by
  unfold tauk; simp [zeta_apply_ne hn]

lemma tauk_two_eq_sigma_zero (n : ℕ) : tauk 2 n = ArithmeticFunction.sigma 0 n := by
  rw [tauk_succ_apply, sigma_zero_apply]
  simp only [tauk, pow_one]
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun d hd => ?_
  exact zeta_apply_ne (Nat.pos_of_mem_divisors hd).ne'

/-- `τ_{k+1}(p^a) = C(a+k, k)`. -/
lemma tauk_prime_pow (k : ℕ) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    tauk (k + 1) (p ^ a) = (a + k).choose k := by
  induction k generalizing a with
  | zero => simp [tauk_one_apply (pow_ne_zero a hp.ne_zero)]
  | succ k ih =>
    rw [tauk_succ_apply, Nat.sum_divisors_prime_pow hp]
    simp_rw [ih]
    clear ih
    induction a with
    | zero => simp
    | succ a iha =>
      rw [Finset.sum_range_succ, iha]
      have := Nat.choose_succ_succ (a + k + 1) k
      rw [show a + 1 + (k + 1) = a + k + 1 + 1 by ring, this]
      rw [show a + 1 + k = a + k + 1 by ring]
      rw [show a + (k + 1) = a + k + 1 by ring]
      ring


/-! ### Part (a) -/

/-- Prime-power comparison implies the global comparison, by multiplicativity. -/
lemma pow_le_tauk_of_prime_pow {m l e : ℕ} (he : 0 < e)
    (h : ∀ p a : ℕ, p.Prime → (tauk m (p ^ a)) ^ e ≤ tauk l (p ^ a)) (n : ℕ) :
    (tauk m n) ^ e ≤ tauk l n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [zero_pow he.ne']
  · rw [(tauk_isMultiplicative m).multiplicative_factorization _ hn.ne',
      (tauk_isMultiplicative l).multiplicative_factorization _ hn.ne']
    unfold Finsupp.prod
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod (fun p hp => h p _ (Nat.prime_of_mem_primeFactors
      (by simpa using hp)))

lemma tauk_two_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) : tauk 2 (p ^ a) = a + 1 := by
  simp [tauk_prime_pow 1 hp a]

lemma sq_le_choose (a : ℕ) : (a + 1) ^ 2 ≤ (a + 3).choose 3 := by
  -- 6 * C(a+3,3) = (a+3)(a+2)(a+1), via (n+1) C(n,k) = C(n+1,k+1) (k+1)
  have e1 := Nat.add_one_mul_choose_eq (a + 2) 2
  have e2 := Nat.add_one_mul_choose_eq (a + 1) 1
  simp only [Nat.choose_one_right] at e2
  have : 6 * (a + 3).choose 3 = (a + 3) * (a + 2) * (a + 1) := by
    have e3 : (a + 3).choose 3 * 3 = (a + 3) * (a + 2).choose 2 := by
      simpa [show a + 2 + 1 = a + 3 by ring] using e1.symm
    have e4 : (a + 2).choose 2 * 2 = (a + 2) * (a + 1) := by
      simpa [show a + 1 + 1 = a + 2 by ring] using e2.symm
    nlinarith [e3, e4]
  have h := Nat.mul_le_mul_left (a + 1) (Nat.le_mul_self a)
  nlinarith [this, h]

lemma pow_four_le_choose (a : ℕ) : (a + 1) ^ 4 ≤ (a + 15).choose 15 := by
  induction a with
  | zero => simp
  | succ a ih =>
    have key := Nat.choose_mul_succ_eq (a + 15) 15
    rw [show a + 15 + 1 - 15 = a + 1 by omega] at key
    have hineq : (a + 2) ^ 4 * (a + 1) ≤ (a + 1) ^ 4 * (a + 16) := by
      nlinarith [pow_pos (Nat.succ_pos a) 3, Nat.zero_le a, pow_nonneg (Nat.zero_le a) 3,
        pow_nonneg (Nat.zero_le a) 2]
    have h2 : (a + 1) ^ 4 * (a + 16) ≤ (a + 15).choose 15 * (a + 16) :=
      Nat.mul_le_mul_right _ ih
    have : (a + 2) ^ 4 * (a + 1) ≤ (a + 16).choose 15 * (a + 1) := by
      calc _ ≤ _ := hineq
        _ ≤ _ := h2
        _ = _ := by rw [key]
    have := Nat.le_of_mul_le_mul_right this (Nat.succ_pos a)
    simpa [show a + 1 + 15 = a + 16 by ring, show a + 1 + 1 = a + 2 by ring] using this

/-- Paper: D8 subsection "The constant `C_N` is 2", Lemma `lem:div-moments`(a) (label
`lem:div-moments`), first inequality `τ(n)² ≤ τ₄(n)`, for every `n ≥ 1` (also true for `n = 0`). -/
theorem tau_sq_le_tauk_four (n : ℕ) : (tauk 2 n) ^ 2 ≤ tauk 4 n := by
  refine pow_le_tauk_of_prime_pow (by norm_num) (fun p a hp => ?_) n
  rw [tauk_two_prime_pow hp, tauk_prime_pow 3 hp a]
  exact sq_le_choose a

/-- Paper: D8 Lemma `lem:div-moments`(a), second inequality `τ(n)⁴ ≤ τ₁₆(n)`. -/
theorem tau_pow_four_le_tauk_sixteen (n : ℕ) : (tauk 2 n) ^ 4 ≤ tauk 16 n := by
  refine pow_le_tauk_of_prime_pow (by norm_num) (fun p a hp => ?_) n
  rw [tauk_two_prime_pow hp, tauk_prime_pow 15 hp a]
  exact pow_four_le_choose a


/-! ### Part (b): analytic step -/

lemma sum_Ioc_eq_sum_range (f : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ Ioc 0 n, f m = ∑ i ∈ range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Ioc_succ_top (Nat.zero_le n), ih, Finset.sum_range_succ]

/-- `g t = t⁻¹ (ln X - ln t + c)^j`. -/
noncomputable def gfun (X c : ℝ) (j : ℕ) (t : ℝ) : ℝ := t⁻¹ * (Real.log X - Real.log t + c) ^ j

lemma gfun_antitoneOn {X c : ℝ} (_hX : 1 ≤ X) (hc : 0 ≤ c) (j : ℕ) :
    AntitoneOn (gfun X c j) (Set.Icc 1 X) := by
  intro s hs t ht hst
  have hs0 : 0 < s := by linarith [hs.1]
  have hlt : Real.log s ≤ Real.log t := Real.log_le_log hs0 hst
  have hlX : Real.log t ≤ Real.log X := Real.log_le_log (by linarith [ht.1]) ht.2
  have hl0 : 0 ≤ Real.log t := Real.log_nonneg ht.1
  unfold gfun
  apply mul_le_mul (inv_anti₀ hs0 hst)
    (pow_le_pow_left₀ (by linarith) (by linarith) j)
    (pow_nonneg (by linarith) j) (inv_nonneg.2 hs0.le)

lemma gfun_nonneg {X c : ℝ} (hX : 1 ≤ X) (hc : 0 ≤ c) (j : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 1 X) :
    0 ≤ gfun X c j t := by
  have ht0 : 0 < t := by linarith [ht.1]
  have hlX : Real.log t ≤ Real.log X := Real.log_le_log ht0 ht.2
  unfold gfun
  exact mul_nonneg (inv_nonneg.2 ht0.le) (pow_nonneg (by linarith) j)

lemma gfun_continuousOn (X c : ℝ) (j : ℕ) : ContinuousOn (gfun X c j) (Set.Icc 1 X) := by
  intro t ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  unfold gfun
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := exact ht0)

lemma integral_gfun {X c : ℝ} (hX : 1 ≤ X) (j : ℕ) :
    ∫ t in (1 : ℝ)..X, gfun X c j t =
      ((Real.log X + c) ^ (j + 1) - c ^ (j + 1)) / (j + 1) := by
  have hd : ∀ t ∈ Set.uIcc (1 : ℝ) X,
      HasDerivAt (fun t : ℝ => -((Real.log X - Real.log t + c) ^ (j + 1) / (j + 1)))
        (gfun X c j t) t := by
    intro t ht
    rw [Set.uIcc_of_le hX] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have h1 : HasDerivAt (fun t : ℝ => Real.log X - Real.log t + c) (-(t⁻¹)) t := by
      have := ((Real.hasDerivAt_log ht0).const_sub (Real.log X)).add_const c
      simpa using this
    have h2 := ((h1.pow (j + 1)).div_const ((j : ℝ) + 1)).neg
    convert h2 using 1
    unfold gfun
    have : ((j : ℝ) + 1) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((gfun_continuousOn X c j).intervalIntegrable_of_Icc hX)]
  simp [Real.log_one]
  ring

lemma sum_gfun_le {X c : ℝ} (hX : 1 ≤ X) (hc : 0 ≤ c) (j : ℕ) :
    ∑ m ∈ Ioc 0 ⌊X⌋₊, gfun X c j (m : ℝ) ≤
      (Real.log X + c) ^ j + (Real.log X + c) ^ (j + 1) / (j + 1) := by
  obtain ⟨M, hM⟩ : ∃ M, ⌊X⌋₊ = M + 1 := ⟨⌊X⌋₊ - 1, by
    have := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ X by simpa using hX); omega⟩
  have hNX : ((M : ℝ) + 1) ≤ X := by
    have := Nat.floor_le (show 0 ≤ X by linarith); rw [hM] at this; push_cast at this; exact this
  rw [hM, sum_Ioc_eq_sum_range, Finset.sum_range_succ']
  have hanti : AntitoneOn (gfun X c j) (Set.Icc 1 (1 + (M : ℝ))) :=
    (gfun_antitoneOn hX hc j).mono (Set.Icc_subset_Icc le_rfl (by linarith))
  have h1 := hanti.sum_le_integral
  have e1 : ∑ i ∈ range M, gfun X c j (((i + 1 + 1 : ℕ) : ℝ)) =
      ∑ i ∈ range M, gfun X c j (1 + ((i + 1 : ℕ) : ℝ)) :=
    Finset.sum_congr rfl fun i _ => by congr 1; push_cast; ring
  have hint : IntervalIntegrable (gfun X c j) MeasureTheory.volume 1 X :=
    ((gfun_continuousOn X c j)).intervalIntegrable_of_Icc hX
  have h2 : ∫ t in (1 : ℝ)..1 + M, gfun X c j t ≤ ∫ t in (1 : ℝ)..X, gfun X c j t := by
    apply intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith) _ hint
    rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun t ht =>
      gfun_nonneg hX hc j ⟨ht.1.le, ht.2⟩
  rw [integral_gfun hX j] at h2
  have hg1 : gfun X c j (((0 + 1 : ℕ) : ℝ)) = (Real.log X + c) ^ j := by
    simp [gfun]
  rw [hg1]
  have hcj : 0 ≤ c ^ (j + 1) := pow_nonneg hc _
  have : ((Real.log X + c) ^ (j + 1) - c ^ (j + 1)) / (j + 1) ≤
      (Real.log X + c) ^ (j + 1) / (j + 1) := by
    apply div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith


/-- Partial sum `∑_{n ≤ N} τ_k(n)`. -/
noncomputable def tsum (k N : ℕ) : ℕ := ∑ m ∈ Ioc 0 N, tauk k m

lemma tsum_succ (k N : ℕ) : tsum (k + 1) N = ∑ n ∈ Ioc 0 N, tsum k (N / n) := by
  unfold tsum
  have h : tauk (k + 1) = (ArithmeticFunction.zeta : ArithmeticFunction ℕ) * tauk k := by
    unfold tauk; rw [pow_succ']
  rw [h, sum_Ioc_mul_eq_sum_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [zeta_apply_ne (Finset.mem_Ioc.1 hn).1.ne', one_mul]

lemma tsum_one (N : ℕ) : tsum 1 N = N := by
  unfold tsum
  rw [Finset.sum_congr rfl (fun m hm => tauk_one_apply (Finset.mem_Ioc.1 hm).1.ne')]
  simp

/-- Bernoulli-type inequality `A^(n+1) + (n+1) A^n ≤ (A+1)^(n+1)` for `A ≥ 0`. -/
lemma bernoulli_aux {A : ℝ} (hA : 0 ≤ A) (n : ℕ) :
    A ^ (n + 1) + (n + 1) * A ^ n ≤ (A + 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (A + 1) * (A ^ (n + 1) + (n + 1) * A ^ n) ≤ (A + 1) * (A + 1) ^ (n + 1) :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    have h2 : 0 ≤ A ^ n := pow_nonneg hA n
    have h3 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    push_cast
    calc A ^ (n + 1 + 1) + ((n : ℝ) + 1 + 1) * A ^ (n + 1)
        ≤ (A + 1) * (A ^ (n + 1) + (n + 1) * A ^ n) := by
          have : (A + 1) * (A ^ (n + 1) + (n + 1) * A ^ n)
              = A ^ (n + 1 + 1) + ((n : ℝ) + 1 + 1) * A ^ (n + 1) + (n + 1) * A ^ n := by ring
          rw [this]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1) h2]
      _ ≤ (A + 1) * (A + 1) ^ (n + 1) := h1
      _ = (A + 1) ^ (n + 1 + 1) := by ring

/-- Core induction: `∑_{n ≤ X} τ_{k+1}(n) ≤ X (ln X + k)^k / k!`. -/
theorem sum_tauk_succ_le (k : ℕ) {X : ℝ} (hX : 1 ≤ X) :
    (tsum (k + 1) ⌊X⌋₊ : ℝ) ≤ X * (Real.log X + k) ^ k / (k.factorial : ℝ) := by
  induction k generalizing X with
  | zero =>
    rw [tsum_one]; simp; exact Nat.floor_le (by linarith)
  | succ k ih =>
    have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX
    have hkc : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [tsum_succ]
    push_cast
    have hN : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
    have step : ∀ n ∈ Ioc 0 ⌊X⌋₊, ((tsum (k + 1) (⌊X⌋₊ / n) : ℕ) : ℝ) ≤
        X / (k.factorial : ℝ) * gfun X k k (n : ℝ) := by
      intro n hn
      rw [Finset.mem_Ioc] at hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
      have hnX : (n : ℝ) ≤ X := le_trans (by exact_mod_cast hn.2) hN
      have hX1 : 1 ≤ X / n := by rw [le_div_iff₀ hn0]; linarith [(by exact_mod_cast hn.1 : (1 : ℝ) ≤ n)]
      have := ih hX1
      rw [Nat.floor_div_natCast] at this
      refine this.trans (le_of_eq ?_)
      unfold gfun
      rw [Real.log_div (by linarith) hn0.ne']
      have : (k.factorial : ℝ) ≠ 0 := by positivity
      field_simp
    refine (Finset.sum_le_sum step).trans ?_
    rw [← Finset.mul_sum]
    have hs := sum_gfun_le hX hkc k
    set A := Real.log X + k with hA
    have hA0 : 0 ≤ A := by positivity
    have hb := bernoulli_aux hA0 k
    have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * k.factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfpos : (0 : ℝ) < k.factorial := by positivity
    have hX0 : 0 ≤ X := by linarith
    have e : Real.log X + ((k : ℝ) + 1) = A + 1 := by rw [hA]; ring
    rw [e, hfac]
    calc X / (k.factorial : ℝ) * ∑ m ∈ Ioc 0 ⌊X⌋₊, gfun X (k : ℝ) k (m : ℝ)
        ≤ X / (k.factorial : ℝ) * (A ^ k + A ^ (k + 1) / (k + 1)) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = X * (A ^ (k + 1) + (k + 1) * A ^ k) / (((k : ℝ) + 1) * k.factorial) := by
          field_simp
          ring
      _ ≤ X * (A + 1) ^ (k + 1) / (((k : ℝ) + 1) * k.factorial) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hb hX0

/-- Paper: D8 Lemma `lem:div-moments`(b) (label `lem:div-moments`): for every integer `k ≥ 1`
and real `X ≥ 1`, `∑_{n ≤ X} τ_k(n) ≤ X (ln X + k - 1)^(k-1) / (k-1)!`.  Fully covered. -/
theorem sum_tauk_le {k : ℕ} (hk : 1 ≤ k) {X : ℝ} (hX : 1 ≤ X) :
    (∑ n ∈ Ioc 0 ⌊X⌋₊, (tauk k n : ℝ)) ≤
      X * (Real.log X + k - 1) ^ (k - 1) / ((k - 1).factorial : ℝ) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have := sum_tauk_succ_le j hX
  simp only [tsum] at this
  push_cast at this
  rw [show Real.log X + ((j + 1 : ℕ) : ℝ) - 1 = Real.log X + j by push_cast; ring,
    Nat.add_sub_cancel]
  exact this

/-- Paper: D8 Lemma `lem:div-moments`(b), consequence `∑_{n ≤ X} τ(n)² ≤ (1/6) X (ln X + 3)^3`.
(Here `τ = tauk 2 = σ₀`, see `tauk_two_eq_sigma_zero`.) -/
theorem sum_tau_sq_le {X : ℝ} (hX : 1 ≤ X) :
    (∑ n ∈ Ioc 0 ⌊X⌋₊, ((tauk 2 n : ℝ)) ^ 2) ≤ (1 / 6) * X * (Real.log X + 3) ^ 3 := by
  have h1 : (∑ n ∈ Ioc 0 ⌊X⌋₊, ((tauk 2 n : ℝ)) ^ 2) ≤ ∑ n ∈ Ioc 0 ⌊X⌋₊, (tauk 4 n : ℝ) :=
    Finset.sum_le_sum fun n _ => by exact_mod_cast tau_sq_le_tauk_four n
  have h2 := sum_tauk_le (k := 4) (by norm_num) hX
  refine h1.trans (h2.trans (le_of_eq ?_))
  norm_num [Nat.factorial]
  ring

/-- Paper: D8 Lemma `lem:div-moments`(b), consequence
`∑_{n ≤ X} τ(n)⁴ ≤ (1/15!) X (ln X + 15)^15`. -/
theorem sum_tau_pow_four_le {X : ℝ} (hX : 1 ≤ X) :
    (∑ n ∈ Ioc 0 ⌊X⌋₊, ((tauk 2 n : ℝ)) ^ 4) ≤
      (1 / ((15 : ℕ).factorial : ℝ)) * X * (Real.log X + 15) ^ 15 := by
  have h1 : (∑ n ∈ Ioc 0 ⌊X⌋₊, ((tauk 2 n : ℝ)) ^ 4) ≤ ∑ n ∈ Ioc 0 ⌊X⌋₊, (tauk 16 n : ℝ) :=
    Finset.sum_le_sum fun n _ => by exact_mod_cast tau_pow_four_le_tauk_sixteen n
  have h2 := sum_tauk_le (k := 16) (by norm_num) hX
  refine h1.trans (h2.trans (le_of_eq ?_))
  norm_num
  ring

/-- `tauk 2` is the divisor-count function `τ`, so the two moment bounds above are about `τ`. -/
theorem sum_sigma_zero_sq_le {X : ℝ} (hX : 1 ≤ X) :
    (∑ n ∈ Ioc 0 ⌊X⌋₊, ((ArithmeticFunction.sigma 0 n : ℝ)) ^ 2) ≤
      (1 / 6) * X * (Real.log X + 3) ^ 3 := by
  simpa [← tauk_two_eq_sigma_zero] using sum_tau_sq_le hX

#print axioms tau_sq_le_tauk_four
#print axioms tau_pow_four_le_tauk_sixteen
#print axioms sum_tauk_le
#print axioms sum_tau_sq_le
#print axioms sum_tau_pow_four_le
#print axioms sum_sigma_zero_sq_le

end DigitSums.D8DivMoments
