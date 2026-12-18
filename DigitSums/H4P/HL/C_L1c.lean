import DigitSums.H4P.SpecHL

/-!
# Node L1c (Duet C), first two steps: character expansion of `e(an/q)` and Cauchy–Schwarz over `χ`

Blueprint node **L1c** (paper v3, lines 181–188; `BLUEPRINT.md` §1a), from the proof of
`lem:grh-L2`: "Expanding `e(an/q) = φ(q)^{-1} ∑_{χ mod q} τ(χ̄) χ(a) χ(n)` on `(n,q) = 1`, using
`|τ(χ̄)| ≤ √q` and Cauchy–Schwarz over `χ mod q` …".

Formalized here (with `τ(χ̄) = gaussSum χ⁻¹ ZMod.stdAddChar = ∑_{c mod q} χ̄(c) e(c/q)`):
* `char_expansion` (ZMod form) and `char_expansion_e` (integer form with `SpecHL.e`): for `a, n`
  coprime to `q`, `e(an/q) = φ(q)^{-1} ∑_χ τ(χ̄) χ(a) χ(n)`;
* `sum_norm_sq_gaussSum`: the exact mean square `∑_{χ mod q} |τ(χ̄)|² = φ(q)²`
  (this replaces the pointwise bound `|τ(χ̄)| ≤ √q`, which Mathlib has only for primitive `χ`,
  `DirichletCharacter.norm_gaussSum_stdAddChar`);
* `char_cauchy_schwarz`: for any finite set `s` of integers coprime to `q`, any coefficients
  `c(n)` and `(a, q) = 1`,
  `|∑_{n∈s} c(n) e(an/q)|² ≤ ∑_{χ mod q} |∑_{n∈s} c(n) χ(n)|²`.
  This is the Cauchy–Schwarz step of `eq:case1-char`, with constant `1` (the paper's `q/φ(q)`
  is not needed once the mean square of `τ` is used). Applied with `c(n) = Λ(n) w(n) e(nξ)`
  and integrated over `ξ`, it gives `eq:case1-char` before the reduction to primitive `χ*`.

Round 2 (rest of L1c):
* `sum_vonMangoldt_not_coprime_le`: `∑_{n ≤ N, (n,q) > 1} Λ(n) ≤ ω(q) log N` (`q ≠ 0`), via
  `∑_{n ≤ N, p ∣ n} Λ(n) ≤ ∑_{d ∣ p^{⌊log_p N⌋}} Λ(d) = log p^{⌊log_p N⌋} ≤ log N`
  (`sum_vonMangoldt_dvd_le`);
* `not_coprime_part_le`: the prime powers with `(n,q) > 1` change a sum with `|c(n)| ≤ B Λ(n)`,
  `n ≤ N`, by at most `B ω(q) log N` (the paper's pointwise `O(L³)` with `B = O(L)`);
* `primitive_diff_le`: `χ` and its primitive `χ* = χ.primitiveCharacter` (level
  `conductor χ ∣ q`) agree on `(n,q) = 1`, so
  `|∑ c(n) χ*(n) − ∑ c(n) χ(n)| ≤ ∑_{(n,q)>1} |c(n)|`;
* `primitive_diff_le_log`: hence `|S(χ*) − S(χ)| ≤ B ω(q) log N` for `Λ`-weighted sums
  (the paper's pointwise cost `O(L²)` of `χ → χ*`).
The final `L²(J)` bookkeeping (`O(qV^{-1}L^4)`) is the square of these pointwise bounds times
`|J|`; it is not restated separately.
-/

open Finset

namespace DigitSums.H4P.HL.C

open H4P.SpecHL

/-- Orthogonality in the form used below: for a unit `u`,
`∑_χ χ̄(c) χ(u) = φ(q) 1_{c = u}`. -/
lemma sum_inv_mul_eq (q : ℕ) [NeZero q] (u : ZMod q) (hu : IsUnit u) (c : ZMod q) :
    ∑ χ : DirichletCharacter ℂ q, χ⁻¹ c * χ u = if c = u then (q.totient : ℂ) else 0 := by
  have h1 : ∀ χ : DirichletCharacter ℂ q, χ⁻¹ c * χ u = χ (Ring.inverse c * u) := by
    intro χ; rw [MulChar.inv_apply]; exact (map_mul χ _ _).symm
  simp_rw [h1]
  rw [DirichletCharacter.sum_characters_eq]
  congr 1
  apply propext
  constructor
  · intro h
    by_cases hc : IsUnit c
    · obtain ⟨c', rfl⟩ := hc
      rw [Ring.inverse_unit] at h
      have := congrArg (fun z => (c' : ZMod q) * z) h
      simp only [mul_one, ← mul_assoc, Units.mul_inv, one_mul] at this
      exact this.symm
    · rw [Ring.inverse_non_unit _ hc, zero_mul] at h
      have : Subsingleton (ZMod q) := subsingleton_of_zero_eq_one h
      exact Subsingleton.elim _ _
  · rintro rfl; exact Ring.inverse_mul_cancel _ hu

lemma totient_ne_zero_complex (q : ℕ) [NeZero q] : (q.totient : ℂ) ≠ 0 := by
  have : 0 < q.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  exact_mod_cast this.ne'

/-- **L1c, character expansion (ZMod form).** For units `a, n` of `ℤ/qℤ`,
`e(an/q) = φ(q)^{-1} ∑_{χ mod q} τ(χ̄) χ(a) χ(n)`. -/
theorem char_expansion (q : ℕ) [NeZero q] (a n : ZMod q) (ha : IsUnit a) (hn : IsUnit n) :
    (ZMod.stdAddChar (a * n) : ℂ) = ((q.totient : ℂ))⁻¹ *
      ∑ χ : DirichletCharacter ℂ q, gaussSum χ⁻¹ ZMod.stdAddChar * χ a * χ n := by
  set u := a * n with hu
  have hu1 : IsUnit u := ha.mul hn
  have : ∑ χ : DirichletCharacter ℂ q, gaussSum χ⁻¹ ZMod.stdAddChar * χ a * χ n =
      ∑ c : ZMod q, (ZMod.stdAddChar c : ℂ) * ∑ χ : DirichletCharacter ℂ q, χ⁻¹ c * χ u := by
    simp only [gaussSum, mul_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl; intro c _; apply sum_congr rfl; intro χ _
    rw [hu, map_mul]; ring
  rw [this]
  simp_rw [sum_inv_mul_eq q u hu1, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  field_simp [totient_ne_zero_complex q]

/-- `ZMod.stdAddChar` at an integer is `e(j/q)` (with `SpecHL.e`). -/
lemma stdAddChar_intCast (q : ℕ) [NeZero q] (j : ℤ) :
    (ZMod.stdAddChar (j : ZMod q) : ℂ) = e ((j : ℝ) / q) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_intCast, e]
  congr 1; push_cast; ring

/-- **L1c, character expansion (integer form).** For integers `a, n` coprime to `q ≥ 1`,
`e(an/q) = φ(q)^{-1} ∑_{χ mod q} τ(χ̄) χ(a) χ(n)`. -/
theorem char_expansion_e (q : ℕ) [NeZero q] (a n : ℤ) (ha : IsCoprime a q) (hn : IsCoprime n q) :
    e ((a : ℝ) * n / q) = ((q.totient : ℂ))⁻¹ *
      ∑ χ : DirichletCharacter ℂ q, gaussSum χ⁻¹ ZMod.stdAddChar * χ a * χ n := by
  have hau : IsUnit (a : ZMod q) := (ZMod.isUnit_intCast_iff_isCoprime a q).mpr ha.symm
  have hnu : IsUnit (n : ZMod q) := (ZMod.isUnit_intCast_iff_isCoprime n q).mpr hn.symm
  rw [← char_expansion q _ _ hau hnu, ← (Int.cast_mul a n : ((a * n : ℤ) : ZMod q) = _),
    stdAddChar_intCast]
  push_cast; ring_nf

/-- **L1c, mean square of the Gauss sums.** `∑_{χ mod q} |τ(χ̄)|² = φ(q)²`. -/
theorem sum_norm_sq_gaussSum (q : ℕ) [NeZero q] :
    ∑ χ : DirichletCharacter ℂ q, ‖gaussSum χ⁻¹ (ZMod.stdAddChar (N := q))‖ ^ 2
      = (q.totient : ℝ) ^ 2 := by
  set ψ : AddChar (ZMod q) ℂ := ZMod.stdAddChar with hψ
  have hc : ∀ χ : DirichletCharacter ℂ q, ((‖gaussSum χ⁻¹ ψ‖ ^ 2 : ℝ) : ℂ) =
      gaussSum χ⁻¹ ψ * gaussSum χ ψ⁻¹ := by
    intro χ
    have := star_gaussSum_eq χ⁻¹ ψ
    rw [inv_inv] at this
    rw [← this, Complex.ofReal_pow, ← Complex.mul_conj', starRingEnd_apply]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [hc]
  -- expand both Gauss sums
  have hexp : ∑ χ : DirichletCharacter ℂ q, gaussSum χ⁻¹ ψ * gaussSum χ ψ⁻¹ =
      ∑ c' : ZMod q, ∑ c : ZMod q, ψ c * ψ⁻¹ c' *
        ∑ χ : DirichletCharacter ℂ q, χ⁻¹ c * χ c' := by
    simp only [gaussSum, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro c' _
    rw [sum_comm]
    apply sum_congr rfl; intro c _
    apply sum_congr rfl; intro χ _
    ring
  rw [hexp]
  have hinner : ∀ c' : ZMod q, ∑ c : ZMod q, ψ c * ψ⁻¹ c' *
      ∑ χ : DirichletCharacter ℂ q, χ⁻¹ c * χ c' =
      if IsUnit c' then (q.totient : ℂ) else 0 := by
    intro c'
    split_ifs with hu
    · simp_rw [sum_inv_mul_eq q c' hu, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
      have hne : ψ c' ≠ 0 := fun h => by
        have h1 := AddChar.map_zero_eq_one ψ
        rw [← add_neg_cancel c', AddChar.map_add_eq_mul, h, zero_mul] at h1
        exact zero_ne_one h1
      rw [AddChar.inv_apply', mul_inv_cancel₀ hne, one_mul]
    · apply sum_eq_zero; intro c _
      rw [sum_eq_zero, mul_zero]
      intro χ _
      rw [MulChar.map_nonunit χ hu, mul_zero]
  simp_rw [hinner]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have : (univ.filter (fun c' : ZMod q => IsUnit c')).card = q.totient := by
    rw [← Fintype.card_subtype, ← ZMod.card_units_eq_totient]
    exact Fintype.card_congr
      { toFun := fun x => x.2.unit, invFun := fun u => ⟨u, u.isUnit⟩,
        left_inv := fun x => Subtype.ext rfl, right_inv := fun u => Units.ext rfl }
  rw [this]; push_cast; ring

/-- **L1c, Cauchy–Schwarz over characters.** For `(a, q) = 1`, a finite set `s` of naturals
coprime to `q` and coefficients `c`,
`|∑_{n∈s} c(n) e(an/q)|² ≤ ∑_{χ mod q} |∑_{n∈s} c(n) χ(n)|²`. -/
theorem char_cauchy_schwarz (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a) (s : Finset ℕ)
    (hs : ∀ n ∈ s, Nat.Coprime n q) (c : ℕ → ℂ) :
    ‖∑ n ∈ s, c n * ZMod.stdAddChar (a * (n : ZMod q))‖ ^ 2 ≤
      ∑ χ : DirichletCharacter ℂ q, ‖∑ n ∈ s, c n * χ n‖ ^ 2 := by
  set τ : DirichletCharacter ℂ q → ℂ := fun χ => gaussSum χ⁻¹ ZMod.stdAddChar with hτ
  set Sχ : DirichletCharacter ℂ q → ℂ := fun χ => ∑ n ∈ s, c n * χ n with hS
  have hphi := totient_ne_zero_complex q
  have hexp : ∑ n ∈ s, c n * ZMod.stdAddChar (a * (n : ZMod q)) =
      ((q.totient : ℂ))⁻¹ * ∑ χ : DirichletCharacter ℂ q, (τ χ * χ a) * Sχ χ := by
    have : ∀ n ∈ s, c n * (ZMod.stdAddChar (a * (n : ZMod q)) : ℂ) = ((q.totient : ℂ))⁻¹ *
        ∑ χ : DirichletCharacter ℂ q, (τ χ * χ a) * (c n * χ n) := by
      intro n hn
      have hnu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr (hs n hn)
      rw [char_expansion q a n ha hnu, mul_sum, mul_sum, mul_sum]
      apply sum_congr rfl; intro χ _; ring
    rw [sum_congr rfl this, ← mul_sum, sum_comm]
    congr 1; apply sum_congr rfl; intro χ _
    rw [hS]; simp only; rw [mul_sum]
  rw [hexp, norm_mul, norm_inv, mul_pow]
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hnormφ : ‖(q.totient : ℂ)‖ = q.totient := by simp
  rw [hnormφ]
  have hχa : ∀ χ : DirichletCharacter ℂ q, ‖χ a‖ = 1 := fun χ => by
    obtain ⟨u, rfl⟩ := ha
    exact (χ.unit_norm_eq_one u)
  -- Cauchy–Schwarz
  have hcs : ‖∑ χ : DirichletCharacter ℂ q, (τ χ * χ a) * Sχ χ‖ ^ 2 ≤
      (∑ χ : DirichletCharacter ℂ q, ‖τ χ‖ ^ 2) * ∑ χ : DirichletCharacter ℂ q, ‖Sχ χ‖ ^ 2 := by
    have h1 : ‖∑ χ : DirichletCharacter ℂ q, (τ χ * χ a) * Sχ χ‖ ≤
        ∑ χ : DirichletCharacter ℂ q, ‖τ χ‖ * ‖Sχ χ‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      apply sum_congr rfl; intro χ _
      rw [norm_mul, norm_mul, hχa, mul_one]
    calc ‖∑ χ : DirichletCharacter ℂ q, (τ χ * χ a) * Sχ χ‖ ^ 2
        ≤ (∑ χ : DirichletCharacter ℂ q, ‖τ χ‖ * ‖Sχ χ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ _ := sum_mul_sq_le_sq_mul_sq _ _ _
  have hτsum : ∑ χ : DirichletCharacter ℂ q, ‖τ χ‖ ^ 2 = (q.totient : ℝ) ^ 2 :=
    sum_norm_sq_gaussSum q
  rw [hτsum] at hcs
  calc ((q.totient : ℝ))⁻¹ ^ 2 * ‖∑ χ : DirichletCharacter ℂ q, (τ χ * χ a) * Sχ χ‖ ^ 2
      ≤ ((q.totient : ℝ))⁻¹ ^ 2 * ((q.totient : ℝ) ^ 2 *
          ∑ χ : DirichletCharacter ℂ q, ‖Sχ χ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = ∑ χ : DirichletCharacter ℂ q, ‖Sχ χ‖ ^ 2 := by field_simp

section Round2

open ArithmeticFunction

/-- A prime power divisible by the prime `p` is a power of `p` with positive exponent. -/
lemma isPrimePow_dvd_eq_pow {n p : ℕ} (hn : IsPrimePow n) (hp : p.Prime) (hpn : p ∣ n) :
    ∃ k, 0 < k ∧ n = p ^ k := by
  obtain ⟨r, k, hr, hk, rfl⟩ := hn
  have hr' : r.Prime := Nat.prime_iff.mpr hr
  have : p = r := (Nat.prime_dvd_prime_iff_eq hp hr').mp (hp.dvd_of_dvd_pow hpn)
  exact ⟨k, hk, by rw [this]⟩

/-- For a prime `p` and `N ≥ 1`, `∑_{n ≤ N, p ∣ n} Λ(n) ≤ log N`. -/
lemma sum_vonMangoldt_dvd_le (p N : ℕ) (hp : p.Prime) (hN : 1 ≤ N) :
    ∑ n ∈ (Icc 1 N).filter (fun n => p ∣ n), Λ n ≤ Real.log N := by
  set K := Nat.log p N
  have hK : p ^ K ≤ N := Nat.pow_log_le_self p (by omega)
  have hsplit : ∑ n ∈ (Icc 1 N).filter (fun n => p ∣ n), Λ n =
      ∑ n ∈ ((Icc 1 N).filter (fun n => p ∣ n)).filter (fun n => Λ n ≠ 0), Λ n := by
    rw [sum_filter_ne_zero]
  rw [hsplit]
  calc _ ≤ ∑ n ∈ (p ^ K).divisors, Λ n := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro n hn
          simp only [mem_filter, mem_Icc] at hn
          obtain ⟨⟨⟨h1, h2⟩, hpn⟩, hΛ⟩ := hn
          obtain ⟨k, -, rfl⟩ := isPrimePow_dvd_eq_pow (vonMangoldt_ne_zero_iff.mp hΛ) hp hpn
          have hk : k ≤ K := Nat.le_log_of_pow_le hp.one_lt h2
          rw [Nat.mem_divisors]
          exact ⟨pow_dvd_pow p hk, (pow_pos hp.pos K).ne'⟩
        · intro _ _ _; exact vonMangoldt_nonneg
    _ = Real.log (p ^ K : ℕ) := vonMangoldt_sum
    _ ≤ Real.log N := by
        apply Real.log_le_log (by exact_mod_cast pow_pos hp.pos K) (by exact_mod_cast hK)

/-- **L1c, prime powers with `(n,q) > 1`.** `∑_{n ≤ N, (n,q) > 1} Λ(n) ≤ ω(q) log N`, where
`ω(q) = #{p ∣ q}`; in particular it is `O_q(log N)`, i.e. `O(L^2)` for `q ≤ L^B`
(since `ω(q) ≤ log₂ q`). -/
theorem sum_vonMangoldt_not_coprime_le (q N : ℕ) (hq : q ≠ 0) (hN : 1 ≤ N) :
    ∑ n ∈ (Icc 1 N).filter (fun n => ¬ Nat.Coprime n q), Λ n ≤
      (q.primeFactors.card : ℝ) * Real.log N := by
  calc ∑ n ∈ (Icc 1 N).filter (fun n => ¬ Nat.Coprime n q), Λ n
      ≤ ∑ n ∈ Icc 1 N, ∑ p ∈ q.primeFactors, (if p ∣ n then Λ n else 0) := by
        rw [sum_filter]
        apply sum_le_sum; intro n hn
        by_cases hc : Nat.Coprime n q
        · rw [if_neg (not_not.mpr hc)]
          exact sum_nonneg (fun _ _ => by split_ifs <;> simp [vonMangoldt_nonneg])
        rw [if_pos hc]
        by_cases hΛ : Λ n = 0
        · rw [hΛ]; exact sum_nonneg (fun _ _ => by split_ifs <;> simp)
        obtain ⟨r, k, hr, hk, hrn⟩ := vonMangoldt_ne_zero_iff.mp hΛ
        have hr' : r.Prime := Nat.prime_iff.mpr hr
        have hrq : r ∣ q := by
          by_contra hrq
          apply hc
          rw [← hrn]
          exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hr').mpr hrq)
        have hmem : r ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hr', hrq, hq⟩
        have hrn' : r ∣ n := by rw [← hrn]; exact dvd_pow_self r hk.ne'
        rw [← sum_erase_add _ _ hmem, if_pos hrn']
        have : 0 ≤ ∑ x ∈ q.primeFactors.erase r, (if x ∣ n then Λ n else 0) :=
          sum_nonneg (fun _ _ => by split_ifs <;> simp [vonMangoldt_nonneg])
        linarith
    _ = ∑ p ∈ q.primeFactors, ∑ n ∈ (Icc 1 N).filter (fun n => p ∣ n), Λ n := by
        rw [sum_comm]; apply sum_congr rfl; intro p _; rw [sum_filter]
    _ ≤ ∑ _p ∈ q.primeFactors, Real.log N := by
        apply sum_le_sum; intro p hp
        exact sum_vonMangoldt_dvd_le p N (Nat.prime_of_mem_primeFactors hp) hN
    _ = (q.primeFactors.card : ℝ) * Real.log N := by rw [sum_const, nsmul_eq_mul]

/-- **L1c, `χ → χ*`.** The character `χ mod q` and its primitive `χ* mod r` (`r ∣ q`) agree on
`n` coprime to `q`; on the other `n`, `χ(n) = 0` and `|χ*(n)| ≤ 1`. Hence for any coefficients,
`|∑_{n∈s} c(n) χ*(n) − ∑_{n∈s} c(n) χ(n)| ≤ ∑_{n∈s, (n,q)>1} |c(n)|`. -/
theorem primitive_diff_le (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : Finset ℕ)
    (c : ℕ → ℂ) :
    ‖∑ n ∈ s, c n * χ.primitiveCharacter n - ∑ n ∈ s, c n * χ n‖ ≤
      ∑ n ∈ s.filter (fun n => ¬ Nat.Coprime n q), ‖c n‖ := by
  rw [← sum_sub_distrib]
  have hsplit : ∑ n ∈ s, (c n * χ.primitiveCharacter n - c n * χ n) =
      ∑ n ∈ s.filter (fun n => ¬ Nat.Coprime n q),
        (c n * χ.primitiveCharacter n - c n * χ n) := by
    rw [sum_filter]
    apply sum_congr rfl; intro n _
    by_cases h : Nat.Coprime n q
    · rw [if_neg (not_not.mpr h)]
      have hco : IsCoprime (n : ℤ) q := Nat.isCoprime_iff_coprime.mpr h
      have := χ.primitiveCharacter_apply_of_isCoprime hco
      simp only [Int.cast_natCast] at this
      rw [this, sub_self]
    · rw [if_pos h]
  rw [hsplit]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
  simp only [mem_filter] at hn
  have hχ : χ n = 0 := by
    apply χ.map_nonunit
    rw [ZMod.isUnit_iff_coprime]; exact hn.2
  rw [hχ, mul_zero, sub_zero, norm_mul]
  have hb : ‖χ.primitiveCharacter n‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
  calc ‖c n‖ * ‖χ.primitiveCharacter n‖ ≤ ‖c n‖ * 1 :=
        mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = ‖c n‖ := mul_one _

/-- **L1c, pointwise cost of `χ → χ*` for `Λ`-weighted sums.** If `s ⊆ [1, N]` and
`|c(n)| ≤ B Λ(n)` then `|S(χ*) − S(χ)| ≤ B ω(q) log N` (the paper's pointwise `O(L²)`). -/
theorem primitive_diff_le_log (q N : ℕ) [NeZero q] (hN : 1 ≤ N) (χ : DirichletCharacter ℂ q)
    (s : Finset ℕ) (hs : s ⊆ Icc 1 N) (c : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hc : ∀ n ∈ s, ‖c n‖ ≤ B * Λ n) :
    ‖∑ n ∈ s, c n * χ.primitiveCharacter n - ∑ n ∈ s, c n * χ n‖ ≤
      B * ((q.primeFactors.card : ℝ) * Real.log N) := by
  refine (primitive_diff_le q χ s c).trans ?_
  calc ∑ n ∈ s.filter (fun n => ¬ Nat.Coprime n q), ‖c n‖
      ≤ ∑ n ∈ s.filter (fun n => ¬ Nat.Coprime n q), B * Λ n :=
        sum_le_sum fun n hn => hc n (mem_filter.mp hn).1
    _ ≤ ∑ n ∈ (Icc 1 N).filter (fun n => ¬ Nat.Coprime n q), B * Λ n := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hs)
        intro _ _ _; exact mul_nonneg hB vonMangoldt_nonneg
    _ ≤ B * ((q.primeFactors.card : ℝ) * Real.log N) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_vonMangoldt_not_coprime_le q N (NeZero.ne q) hN) hB

/-- **L1c, removing `(n, q) > 1` from a `Λ`-weighted sum.** If `s ⊆ [1, N]` and
`|c(n)| ≤ B Λ(n)`, then dropping the `n` with `(n, q) > 1` changes the sum by at most
`B ω(q) log N` (the paper's pointwise `O(L³)`, with `B = O(L)` bounding the twist). -/
theorem not_coprime_part_le (q N : ℕ) (hq : q ≠ 0) (hN : 1 ≤ N) (s : Finset ℕ) (hs : s ⊆ Icc 1 N)
    (c : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B) (hc : ∀ n ∈ s, ‖c n‖ ≤ B * Λ n) :
    ‖∑ n ∈ s, c n - ∑ n ∈ s.filter (fun n => Nat.Coprime n q), c n‖ ≤
      B * ((q.primeFactors.card : ℝ) * Real.log N) := by
  have : ∑ n ∈ s, c n - ∑ n ∈ s.filter (fun n => Nat.Coprime n q), c n =
      ∑ n ∈ s.filter (fun n => ¬ Nat.Coprime n q), c n := by
    rw [← sum_filter_add_sum_filter_not s (fun n => Nat.Coprime n q)]; ring
  rw [this]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ s.filter (fun n => ¬ Nat.Coprime n q), ‖c n‖
      ≤ ∑ n ∈ s.filter (fun n => ¬ Nat.Coprime n q), B * Λ n :=
        sum_le_sum fun n hn => hc n (mem_filter.mp hn).1
    _ ≤ ∑ n ∈ (Icc 1 N).filter (fun n => ¬ Nat.Coprime n q), B * Λ n := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hs)
        intro _ _ _; exact mul_nonneg hB vonMangoldt_nonneg
    _ ≤ B * ((q.primeFactors.card : ℝ) * Real.log N) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_vonMangoldt_not_coprime_le q N hq hN) hB

end Round2

end DigitSums.H4P.HL.C

#print axioms DigitSums.H4P.HL.C.char_expansion
#print axioms DigitSums.H4P.HL.C.char_expansion_e
#print axioms DigitSums.H4P.HL.C.sum_norm_sq_gaussSum
#print axioms DigitSums.H4P.HL.C.char_cauchy_schwarz
#print axioms DigitSums.H4P.HL.C.sum_vonMangoldt_dvd_le
#print axioms DigitSums.H4P.HL.C.sum_vonMangoldt_not_coprime_le
#print axioms DigitSums.H4P.HL.C.primitive_diff_le
#print axioms DigitSums.H4P.HL.C.primitive_diff_le_log
#print axioms DigitSums.H4P.HL.C.not_coprime_part_le
