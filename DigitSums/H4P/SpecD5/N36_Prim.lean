import DigitSums.H4P.SpecD5.N36_Statement

/-!
# N3.6 part 15 (R5): from the primitive character to every `ψ mod q`

* `window_sq_sum`: `Σ_m ‖Σ_{m<n≤m+U} a_n‖² ≤ U (Σ_n ‖a_n‖)²` (each `n` lies in exactly `U` windows).
* `bad_sum_le`: `Σ_{n ≤ N, (n,q)>1} Λ(n) ≤ ω(q) log N`.
* `card_primeFactors_mul_log_two_le`: `ω(q) log 2 ≤ log q`.
* `zdiff_norm_le`: `‖z^ψ_n - z^{ψ*}_n‖ ≤ 2 Λ(n) 1_{(n,q)>1}`.
-/

open ArithmeticFunction

namespace N36

theorem window_sq_sum (a : ℕ → ℂ) (U N : ℕ) :
    ∑ m ∈ Finset.Ico (-(U : ℤ)) ((N : ℤ) + 1),
        ‖∑ n ∈ (Finset.range (N + 1)).filter (fun n : ℕ => m < (n : ℤ) ∧ (n : ℤ) ≤ m + U), a n‖ ^ 2 ≤
      U * (∑ n ∈ Finset.range (N + 1), ‖a n‖) ^ 2 := by
  classical
  set T := ∑ n ∈ Finset.range (N + 1), ‖a n‖ with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun n _ => norm_nonneg _
  set I := Finset.Ico (-(U : ℤ)) ((N : ℤ) + 1) with hI
  set S : ℤ → ℝ := fun m => ∑ n ∈ (Finset.range (N + 1)).filter
    (fun n : ℕ => m < (n : ℤ) ∧ (n : ℤ) ≤ m + U), ‖a n‖ with hS
  have hS0 : ∀ m, 0 ≤ S m := fun m => Finset.sum_nonneg fun n _ => norm_nonneg _
  have hST : ∀ m, S m ≤ T := fun m =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun n _ _ => norm_nonneg _)
  have hnorm : ∀ m ∈ I, ‖∑ n ∈ (Finset.range (N + 1)).filter
      (fun n : ℕ => m < (n : ℤ) ∧ (n : ℤ) ≤ m + U), a n‖ ≤ S m := fun m _ => norm_sum_le _ _
  have hsumS : ∑ m ∈ I, S m ≤ U * T := by
    have e : ∑ m ∈ I, S m = ∑ n ∈ Finset.range (N + 1),
        ∑ m ∈ I, (if m < (n : ℤ) ∧ (n : ℤ) ≤ m + U then ‖a n‖ else 0) := by
      rw [hS]
      simp only [Finset.sum_filter]
      exact Finset.sum_comm
    rw [e, hT, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : ((I.filter fun m : ℤ => m < (n : ℤ) ∧ (n : ℤ) ≤ m + U).card : ℝ) ≤ U := by
      have h1 : I.filter (fun m : ℤ => m < (n : ℤ) ∧ (n : ℤ) ≤ m + U) ⊆
          Finset.Ico ((n : ℤ) - U) (n : ℤ) := by
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_Ico] at hm ⊢
        omega
      have h2 := Finset.card_le_card h1
      rw [Int.card_Ico] at h2
      have h3 : ((n : ℤ) - ((n : ℤ) - U)).toNat = U := by omega
      rw [h3] at h2
      exact_mod_cast h2
    exact mul_le_mul_of_nonneg_right hc (norm_nonneg _) |>.trans (le_of_eq (by ring))
  calc ∑ m ∈ I, ‖∑ n ∈ (Finset.range (N + 1)).filter
        (fun n : ℕ => m < (n : ℤ) ∧ (n : ℤ) ≤ m + U), a n‖ ^ 2
      ≤ ∑ m ∈ I, T * S m := by
        refine Finset.sum_le_sum fun m hm => ?_
        have h1 := hnorm m hm
        have h2 : ‖∑ n ∈ (Finset.range (N + 1)).filter
            (fun n : ℕ => m < (n : ℤ) ∧ (n : ℤ) ≤ m + U), a n‖ ^ 2 ≤ S m ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        have h3 : S m ^ 2 ≤ T * S m := by
          have := hST m
          nlinarith [hS0 m]
        linarith
    _ = T * ∑ m ∈ I, S m := by rw [Finset.mul_sum]
    _ ≤ T * (U * T) := mul_le_mul_of_nonneg_left hsumS hT0
    _ = U * T ^ 2 := by ring

theorem card_primeFactors_mul_log_two_le (q : ℕ) (hq : 0 < q) :
    (q.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log q := by
  have h1 : (2 : ℕ) ^ q.primeFactors.card ≤ ∏ p ∈ q.primeFactors, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have h2 : ∏ p ∈ q.primeFactors, p ≤ q := Nat.le_of_dvd hq q.prod_primeFactors_dvd
  have h3 : (2 : ℕ) ^ q.primeFactors.card ≤ q := h1.trans h2
  have h4 : ((2 : ℝ)) ^ q.primeFactors.card ≤ (q : ℝ) := by exact_mod_cast h3
  have := Real.log_le_log (by positivity) h4
  rw [Real.log_pow] at this
  exact this

theorem bad_sum_le (q N : ℕ) (hq : 0 < q) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.range (N + 1), (if Nat.Coprime n q then (0 : ℝ) else vonMangoldt n) ≤
      (q.primeFactors.card : ℝ) * Real.log N := by
  classical
  set P := q.primeFactors with hP
  set f : ℕ → ℝ := fun n => if Nat.Coprime n q then (0 : ℝ) else vonMangoldt n with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n => by
    simp only [hf]; split_ifs
    · exact le_rfl
    · exact vonMangoldt_nonneg
  set s : Finset (Σ _ : ℕ, ℕ) := P.sigma (fun p => Finset.Icc 1 (Nat.log p N)) with hs
  set g : (Σ _ : ℕ, ℕ) → ℕ := fun x => x.1 ^ x.2 with hg
  have hsub : ((Finset.range (N + 1)).filter fun n => f n ≠ 0) ⊆ s.image g := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnN, hfn⟩ := hn
    have hcop : ¬ Nat.Coprime n q := fun h => hfn (by simp [hf, h])
    have hΛ : vonMangoldt n ≠ 0 := fun h => hfn (by simp [hf, h])
    obtain ⟨p, k, hp, hk, hpk⟩ := (vonMangoldt_ne_zero_iff.mp hΛ)
    have hp' : p.Prime := hp.nat_prime
    have hpq : p ∣ q := by
      by_contra hnd
      apply hcop
      rw [← hpk]
      exact Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp').2 hnd)
    have hn0 : n ≤ N := by omega
    rw [Finset.mem_image]
    refine ⟨⟨p, k⟩, ?_, hpk⟩
    simp only [hs, Finset.mem_sigma, Finset.mem_Icc, hP, Nat.mem_primeFactors]
    refine ⟨⟨hp', hpq, hq.ne'⟩, hk, Nat.le_log_of_pow_le hp'.one_lt (hpk ▸ hn0)⟩
  have h1 : ∑ n ∈ Finset.range (N + 1), f n ≤ ∑ n ∈ s.image g, f n := by
    rw [← Finset.sum_filter_ne_zero]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hf0 n)
  have h2 : ∑ n ∈ s.image g, f n ≤ ∑ x ∈ s, f (g x) := by
    rw [Finset.sum_comp f g]
    refine Finset.sum_le_sum fun b hb => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    have : 1 ≤ (s.filter fun a => g a = g x).card :=
      Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
    rw [nsmul_eq_mul]
    exact le_mul_of_one_le_left (hf0 _) (by exact_mod_cast this)
  have h3 : ∀ x ∈ s, f (g x) ≤ Real.log x.1 := by
    intro x hx
    simp only [hs, Finset.mem_sigma, Finset.mem_Icc, hP, Nat.mem_primeFactors] at hx
    obtain ⟨⟨hp, _, _⟩, hk, _⟩ := hx
    simp only [hf, hg]
    split_ifs
    · exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    · rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime hp]
  have h4 : ∑ x ∈ s, Real.log x.1 ≤ ∑ p ∈ P, Real.log N := by
    rw [hs, Finset.sum_sigma]
    refine Finset.sum_le_sum fun p hp => ?_
    show ∑ k ∈ Finset.Icc 1 (Nat.log p N), Real.log (p : ℝ) ≤ Real.log N
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpow := Nat.pow_log_le_self p (by omega : N ≠ 0)
    have hpos : (0 : ℝ) < p := by exact_mod_cast hp'.pos
    have := Real.log_le_log (by positivity) (by exact_mod_cast hpow : ((p : ℝ)) ^ Nat.log p N ≤ N)
    rw [Real.log_pow] at this
    simpa using this
  calc ∑ n ∈ Finset.range (N + 1), f n ≤ ∑ x ∈ s, f (g x) := h1.trans h2
    _ ≤ ∑ x ∈ s, Real.log x.1 := Finset.sum_le_sum h3
    _ ≤ ∑ p ∈ P, Real.log N := h4
    _ = (q.primeFactors.card : ℝ) * Real.log N := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The primitive character `ψ*` of `ψ` has the same `δ`. -/
theorem deltaPsi_primitive {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) :
    haveI : NeZero ψ.conductor := ⟨DirichletCharacter.conductor_ne_zero ψ⟩
    deltaPsi ψ.primitiveCharacter = deltaPsi ψ := by
  haveI : NeZero ψ.conductor := ⟨DirichletCharacter.conductor_ne_zero ψ⟩
  have hc : ψ.primitiveCharacter.conductor = ψ.conductor :=
    (DirichletCharacter.isPrimitive_def _).1 (DirichletCharacter.primitiveCharacter_isPrimitive ψ)
  have h : ψ.primitiveCharacter = 1 ↔ ψ = 1 := by
    rw [DirichletCharacter.eq_one_iff_conductor_eq_one (χ := ψ.primitiveCharacter),
      DirichletCharacter.eq_one_iff_conductor_eq_one (χ := ψ), hc]
  unfold deltaPsi
  by_cases hψ : ψ = 1
  · rw [if_pos hψ, if_pos (h.2 hψ)]
  · rw [if_neg hψ, if_neg (fun h' => hψ (h.1 h'))]

theorem zdiff_norm_le {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (X : ℝ) (n : ℕ) :
    haveI : NeZero ψ.conductor := ⟨DirichletCharacter.conductor_ne_zero ψ⟩
    ‖zseq ψ X n - zseq ψ.primitiveCharacter X n‖ ≤
      2 * (if Nat.Coprime n q then (0 : ℝ) else vonMangoldt n) := by
  haveI : NeZero ψ.conductor := ⟨DirichletCharacter.conductor_ne_zero ψ⟩
  have hδ := deltaPsi_primitive ψ
  have hΛ : (0 : ℝ) ≤ vonMangoldt n := vonMangoldt_nonneg
  by_cases hX : X < n ∧ (n : ℝ) ≤ 4 * X
  · unfold zseq
    rw [if_pos hX, if_pos hX, hδ]
    have : (vonMangoldt n : ℂ) * ψ n - (deltaPsi ψ : ℂ) -
        ((vonMangoldt n : ℂ) * ψ.primitiveCharacter n - (deltaPsi ψ : ℂ)) =
        (vonMangoldt n : ℂ) * (ψ n - ψ.primitiveCharacter n) := by ring
    rw [this]
    by_cases hc : Nat.Coprime n q
    · have hco : IsCoprime (n : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.2 hc
      have := DirichletCharacter.primitiveCharacter_apply_of_isCoprime ψ hco
      simp only [Int.cast_natCast] at this
      rw [this, sub_self, mul_zero, norm_zero, if_pos hc]
      norm_num
    · rw [if_neg hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hΛ]
      have h1 := DirichletCharacter.norm_le_one ψ (n : ZMod q)
      have h2 := DirichletCharacter.norm_le_one ψ.primitiveCharacter (n : ZMod ψ.conductor)
      have h3 : ‖ψ n - ψ.primitiveCharacter n‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        linarith
      nlinarith
  · unfold zseq
    rw [if_neg hX, if_neg hX]
    simp only [sub_self, norm_zero]
    split_ifs <;> positivity

end N36
