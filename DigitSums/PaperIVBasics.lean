import DigitSums.PowerFree

/-!
# Paper IV: the elementary facts of the setup

Paper: `papers/paper-IV-progressions/long_progressions.tex`.

* `card_s_eq_choose`: `#{n < 2^m : s(n) = j} = C(m, j)`; `card_Lbits_s_eq`: the display defining
  `P_k`: `#{n ∈ [2^{L-1}, 2^L) : s(n) = k + 1} = C(L - 1, k)`, so `P_{k+1} = C(L-1, k) 2^{1-L}`.
* `primorial_facts` (Section 2.1): for `W = ∏_{p ≤ w} p` and `w ≥ 2`: `2 ∣ W`, `4 ∤ W`, every prime
  `p ≤ w` divides `W`, every prime `p > w` is prime to `W`.
* `lemma_C_ii` (Lemma `lem:C`(ii)): if every prime factor of `W` is less than `2^{L-1}`, some
  residue `b` prime to `W` has at least `1/φ(W)` of the primes `p ∈ [2^{L-1}, 2^L)` with `s(p) = k`.
* `example_eight_primes` (the example of the section on numerical checks): `2695034317 + 24504480 j`,
  `0 ≤ j ≤ 7`, are eight primes with 32 binary digits, 16 of them `1`; `24504480 = 48 · 510510`
  and `510510 = 17#`.
-/

namespace DigitSums

open Finset

/-! ### The count behind `P_k` -/

/-- `#{n < 2^m : s(n) = j} = C(m, j)`. -/
theorem card_s_eq_choose : ∀ m j : ℕ, ((range (2 ^ m)).filter (fun n => s n = j)).card = m.choose j
  | 0, j => by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; decide
    · rw [Nat.choose_eq_zero_of_lt h]
      simp only [pow_zero, card_eq_zero, filter_eq_empty_iff, mem_range]
      intro n hn; have : n = 0 := by omega
      subst this; simp [s]; omega
  | m + 1, j => by
    rw [pow_succ, mul_two, range_add, filter_union, card_union_of_disjoint]
    · rw [card_s_eq_choose m j]
      have hmap : ((map (addLeftEmbedding (2 ^ m)) (range (2 ^ m))).filter (fun n => s n = j)) =
          map (addLeftEmbedding (2 ^ m)) ((range (2 ^ m)).filter (fun v => s v + 1 = j)) := by
        rw [filter_map]
        congr 1
        apply filter_congr
        intro v hv
        simp only [Function.comp, addLeftEmbedding_apply]
        have := s_add_two_pow_mul (mem_range.1 hv) 1
        rw [mul_one, s_one] at this
        rw [add_comm, this]
      rw [hmap, card_map]
      rcases j with _ | j
      · simp
      · rw [Nat.choose_succ_succ', add_comm (m.choose j)]
        congr 1
        rw [← card_s_eq_choose m j]
        congr 1
    · rw [disjoint_left]
      intro x hx hx'
      rw [mem_filter, mem_range] at hx
      rw [mem_filter, mem_map] at hx'
      obtain ⟨v, _, rfl⟩ := hx'.1
      simp at hx

/-- **The display defining `P_k`**: `#{n ∈ [2^{L-1}, 2^L) : s(n) = k + 1} = C(L - 1, k)`. -/
theorem card_Lbits_s_eq (L k : ℕ) (hL : 1 ≤ L) :
    ((Ico (2 ^ (L - 1)) (2 ^ L)).filter (fun n => s n = k + 1)).card = (L - 1).choose k := by
  obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [← card_s_eq_choose M k]
  have hIco : Ico (2 ^ M) (2 ^ (M + 1)) = map (addLeftEmbedding (2 ^ M)) (range (2 ^ M)) := by
    rw [range_eq_Ico, map_add_left_Ico, add_zero, pow_succ, mul_two]
  rw [hIco, filter_map, card_map]
  congr 1
  apply filter_congr
  intro v hv
  simp only [Function.comp, addLeftEmbedding_apply]
  have := s_add_two_pow_mul (mem_range.1 hv) 1
  rw [mul_one, s_one] at this
  rw [add_comm, this]
  omega

/-! ### The primorial `W` -/

/-- **Section 2.1**: facts about `W = ∏_{p ≤ w} p` used in the paper. -/
theorem primorial_facts {w : ℕ} (hw : 2 ≤ w) :
    2 ∣ primorial w ∧ ¬ 4 ∣ primorial w ∧ (∀ p, p.Prime → p ≤ w → p ∣ primorial w) ∧
      (∀ p, p.Prime → w < p → Nat.Coprime p (primorial w)) := by
  refine ⟨(Nat.prime_two.dvd_primorial_iff).2 hw, ?_, fun p hp hpw => hp.dvd_primorial_iff.2 hpw,
    fun p hp hpw => ?_⟩
  · intro h4
    have hsq := squarefree_primorial w
    have : (2 : ℕ) * 2 ∣ primorial w := by simpa using h4
    exact absurd (hsq 2 this) (by decide)
  · rw [Nat.Prime.coprime_iff_not_dvd hp, hp.dvd_primorial_iff]
    omega

/-! ### Lemma C (ii) -/

/-- **Lemma `lem:C`(ii)**: if every prime factor of `W` is less than `2^{L-1}`, some `b` prime to
`W` has `φ(W) · #{p ≡ b (W)} ≥ #{p}`, over the primes `p ∈ [2^{L-1}, 2^L)` with `s(p) = k`. -/
theorem lemma_C_ii (L k W : ℕ) (hW : 0 < W) (hWp : ∀ q, q.Prime → q ∣ W → q < 2 ^ (L - 1)) :
    ∃ b < W, Nat.Coprime W b ∧
      ((Ico (2 ^ (L - 1)) (2 ^ L)).filter (fun p => p.Prime ∧ s p = k)).card ≤
        Nat.totient W *
          ((Ico (2 ^ (L - 1)) (2 ^ L)).filter (fun p => (p.Prime ∧ s p = k) ∧ p % W = b)).card := by
  classical
  set S := (Ico (2 ^ (L - 1)) (2 ^ L)).filter (fun p => p.Prime ∧ s p = k) with hS
  set T := (range W).filter (fun a => W.Coprime a) with hT
  have hTcard : T.card = Nat.totient W := (Nat.totient_eq_card_coprime W).symm
  have hmaps : ∀ p ∈ S, p % W ∈ T := by
    intro p hp
    rw [hS, mem_filter, mem_Ico] at hp
    rw [hT, mem_filter, mem_range]
    refine ⟨Nat.mod_lt _ hW, ?_⟩
    rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec]
    refine Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp.2.1).2 ?_)
    intro hd
    have := hWp p hp.2.1 hd
    omega
  have hTne : T.Nonempty := ⟨1 % W, by
    rw [hT, mem_filter, mem_range]
    refine ⟨Nat.mod_lt _ hW, ?_⟩
    rcases Nat.lt_or_ge 1 W with h | h
    · rw [Nat.mod_eq_of_lt h]; exact Nat.coprime_one_right W
    · have : W = 1 := by omega
      subst this; simp⟩
  have hb : T.card • ((S.card : ℚ) / T.card) ≤ S.card := by
    rw [nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos T.card with h0 | hpos
    · rw [h0]; simp
    · rw [mul_div_cancel₀ _ (by exact_mod_cast hpos.ne')]
  obtain ⟨b, hbT, hb⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps hTne hb
  rw [hT, mem_filter, mem_range] at hbT
  refine ⟨b, hbT.1, hbT.2, ?_⟩
  have hfib : (S.filter (fun p => p % W = b)) =
      (Ico (2 ^ (L - 1)) (2 ^ L)).filter (fun p => (p.Prime ∧ s p = k) ∧ p % W = b) := by
    rw [hS, filter_filter]
  rw [← hfib, ← hTcard]
  have hpos : (0 : ℚ) < T.card := by exact_mod_cast hTne.card_pos
  rw [div_le_iff₀ hpos] at hb
  exact_mod_cast (by linarith : (S.card : ℚ) ≤ T.card * (S.filter (fun p => p % W = b)).card)

/-! ### The example of the introduction -/

set_option maxRecDepth 100000 in
/-- **The eight-term example**: `2695034317 + 24504480 j` (`0 ≤ j ≤ 7`) are primes with 32 binary
digits, 16 of them `1`; `24504480 = 48 · 510510`, `510510 = 17#`. -/
theorem example_eight_primes : ∀ j < 8,
    (2695034317 + 24504480 * j).Prime ∧ s (2695034317 + 24504480 * j) = 16 ∧
      (Nat.digits 2 (2695034317 + 24504480 * j)).length = 32 := by
  intro j hj
  interval_cases j <;> refine ⟨by norm_num, by norm_num [s], by norm_num⟩

theorem example_common_difference : 24504480 = 48 * 510510 ∧ primorial 17 = 510510 := by
  refine ⟨by norm_num, ?_⟩
  decide

end DigitSums

#print axioms DigitSums.card_s_eq_choose
#print axioms DigitSums.card_Lbits_s_eq
#print axioms DigitSums.primorial_facts
#print axioms DigitSums.lemma_C_ii
#print axioms DigitSums.example_eight_primes
#print axioms DigitSums.example_common_difference
