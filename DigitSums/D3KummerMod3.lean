import DigitSums.D3KummerAllN1

/-!
# D3 Every-n Theorems, Part 2: `thm:g3-pascal-mod3-all-n` (100% Unconditional)

Formalizes:
1. `kummer_split_zero_block`: Universal base-`q` block-splitting lemma for `n = m * q^s`
   (`q ∤ m`, `s ≥ 1`) and `u = b * q^s + r'` (`b ≤ m - 1`, `1 ≤ r' < q^s`, `q ∤ r'`):
   `padicValNat q ((m * q^s).choose (b * q^s + r')) = s + padicValNat q ((m - 1).choose b)`.
2. `thm_g3_pascal_mod3_all_n`: Theorem `thm:g3-pascal-mod3-all-n` (D3): for every `n ≥ 4`,
   `{v_2(C(n, p)) mod 3 : p < n prime} = {0, 1, 2}` iff
   `n ∉ {2^k - 1 : k ≥ 3} ∪ {2^k : k ≥ 2} ∪ {3 * 2^k - 1 : k ≥ 2} ∪ {5, 9, 10, 17, 18, 33}`.

**ZERO hypothesis Props** (uses only `DigitSums.PrimeGaps.nagura_1952`, proved unconditionally).
-/

namespace DigitSums
namespace D3KummerMod3

open Finset PrimeGaps D3KummerAllN1

/-! ### 1. Universal Zero-Block Splitting Lemma (`kummer_split_zero_block`) -/

/-- **Zero-block splitting lemma**: for prime `q`, `m ≥ 1` with `¬ (q ∣ m)`, `s ≥ 1`, `b ≤ m - 1`,
and `1 ≤ r' < q^s` with `¬ (q ∣ r')`:
`padicValNat q ((m * q^s).choose (b * q^s + r')) = s + padicValNat q ((m - 1).choose b)`. -/
theorem kummer_split_zero_block {q : ℕ} (hq : q.Prime) {m s b r' : ℕ}
    (hm : 1 ≤ m) (hnm : ¬ (q ∣ m)) (hs : 1 ≤ s) (hb : b ≤ m - 1)
    (hr1 : 1 ≤ r') (hrlt : r' < q ^ s) (hnr : ¬ (q ∣ r')) :
    padicValNat q ((m * q ^ s).choose (b * q ^ s + r')) = s + padicValNat q ((m - 1).choose b) := by
  have hqs : 0 < q ^ s := pow_pos hq.pos s
  obtain ⟨t, hmt⟩ : ∃ t, m < q ^ t := ⟨m + 1, lt_trans (Nat.lt_succ_self m) (Nat.lt_pow_self hq.one_lt)⟩
  have hlt_n : m * q ^ s < q ^ (s + t) := by
    rw [pow_add, mul_comm (q ^ s)]
    exact Nat.mul_lt_mul_of_pos_right hmt hqs
  have hle_u : b * q ^ s + r' ≤ m * q ^ s := by
    have : (b + 1) * q ^ s ≤ m * q ^ s := Nat.mul_le_mul_right _ (by omega)
    have : (b + 1) * q ^ s = b * q ^ s + q ^ s := by ring
    omega
  rw [kummer_card hq hle_u hlt_n, kummer_card hq hb (lt_of_le_of_lt (Nat.sub_le m 1) hmt)]
  unfold lowBorrows
  have hsplit : Ico 1 (s + t + 1) = Ico 1 (s + 1) ∪ Ico (s + 1) (s + t + 1) :=
    (Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
  rw [hsplit, filter_union,
    card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive 1 (s + 1) (s + t + 1)))]
  congr 1
  · -- Lower `s` positions `1 ≤ i ≤ s`: every position carries because `q^i ∣ m * q^s` and `q ∤ r'`.
    have hall : (Ico 1 (s + 1)).filter (fun i => (m * q ^ s) % q ^ i < (b * q ^ s + r') % q ^ i) =
        Ico 1 (s + 1) := by
      apply filter_true_of_mem
      intro i hi
      rw [mem_Ico] at hi
      have hdvd : q ^ i ∣ q ^ s := pow_dvd_pow q (by omega)
      have hmodn : (m * q ^ s) % q ^ i = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd m)
      rw [hmodn]
      rcases hdvd with ⟨c, hc⟩
      have hmodu : (b * q ^ s + r') % q ^ i = r' % q ^ i := by
        rw [hc, show b * (q ^ i * c) + r' = r' + q ^ i * (b * c) by ring, Nat.add_mul_mod_self_left]
      rw [hmodu]
      apply Nat.pos_of_ne_zero
      intro h0
      have hq_dvd_qi : q ∣ q ^ i := dvd_pow_self q (by omega)
      exact hnr (dvd_trans hq_dvd_qi (Nat.dvd_of_mod_eq_zero h0))
    rw [hall, Nat.card_Ico]; omega
  · -- Upper `t` positions `i = s + j` (`1 ≤ j ≤ t`): matches `(m - 1) % q^j < b % q^j`.
    apply card_nbij' (fun i => i - s) (fun j => j + s)
    · intro i hi
      simp only [Finset.mem_coe, mem_filter, mem_Ico] at hi ⊢
      obtain ⟨⟨hi1, hi2⟩, hlt⟩ := hi
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hsi : s < i := by omega
      have hpow : q ^ i = q ^ (i - s) * q ^ s := by rw [← pow_add, Nat.sub_add_cancel hsi.le]
      have hmod : ∀ X d, d < q ^ s → (X * q ^ s + d) % q ^ i = (X % q ^ (i - s)) * q ^ s + d := by
        intro X d hd
        rw [hpow]
        have hdiv : X = q ^ (i - s) * (X / q ^ (i - s)) + X % q ^ (i - s) := (Nat.div_add_mod X _).symm
        conv_lhs => rw [hdiv]
        have : (q ^ (i - s) * (X / q ^ (i - s)) + X % q ^ (i - s)) * q ^ s + d =
            ((X % q ^ (i - s)) * q ^ s + d) + (q ^ (i - s) * q ^ s) * (X / q ^ (i - s)) := by ring
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
        have hltX : X % q ^ (i - s) < q ^ (i - s) := Nat.mod_lt X (pow_pos hq.pos _)
        calc (X % q ^ (i - s)) * q ^ s + d < (X % q ^ (i - s)) * q ^ s + q ^ s := Nat.add_lt_add_left hd _
          _ = (X % q ^ (i - s) + 1) * q ^ s := by ring
          _ ≤ q ^ (i - s) * q ^ s := Nat.mul_le_mul_right _ hltX
      have hmodn : (m * q ^ s) % q ^ i = (m % q ^ (i - s)) * q ^ s := by
        simpa using hmod m 0 hqs
      rw [hmodn, hmod b r' hrlt] at hlt
      have hm_pos_mod : 1 ≤ m % q ^ (i - s) := by
        apply Nat.pos_of_ne_zero
        intro h0
        exact hnm (dvd_trans (dvd_pow_self q (by omega)) (Nat.dvd_of_mod_eq_zero h0))
      have hm1_mod : (m - 1) % q ^ (i - s) = m % q ^ (i - s) - 1 := by
        have hdiv : m = q ^ (i - s) * (m / q ^ (i - s)) + m % q ^ (i - s) := (Nat.div_add_mod m _).symm
        have heq : m - 1 = (m % q ^ (i - s) - 1) + q ^ (i - s) * (m / q ^ (i - s)) := by omega
        rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
        have := Nat.mod_lt m (pow_pos hq.pos (i - s)); omega
      rw [hm1_mod]
      by_contra hge; push_neg at hge
      have h1 : (b % q ^ (i - s) + 1) * q ^ s ≤ (m % q ^ (i - s)) * q ^ s :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : (b % q ^ (i - s) + 1) * q ^ s = (b % q ^ (i - s)) * q ^ s + q ^ s := by ring
      omega
    · intro j hj
      simp only [Finset.mem_coe, mem_filter, mem_Ico] at hj ⊢
      obtain ⟨⟨hj1, hj2⟩, hlt⟩ := hj
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hpow : q ^ (j + s) = q ^ j * q ^ s := pow_add q j s
      have hmod : ∀ X d, d < q ^ s → (X * q ^ s + d) % q ^ (j + s) = (X % q ^ j) * q ^ s + d := by
        intro X d hd
        rw [hpow]
        have hdiv : X = q ^ j * (X / q ^ j) + X % q ^ j := (Nat.div_add_mod X _).symm
        conv_lhs => rw [hdiv]
        have : (q ^ j * (X / q ^ j) + X % q ^ j) * q ^ s + d =
            ((X % q ^ j) * q ^ s + d) + (q ^ j * q ^ s) * (X / q ^ j) := by ring
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
        have hltX : X % q ^ j < q ^ j := Nat.mod_lt X (pow_pos hq.pos _)
        calc (X % q ^ j) * q ^ s + d < (X % q ^ j) * q ^ s + q ^ s := Nat.add_lt_add_left hd _
          _ = (X % q ^ j + 1) * q ^ s := by ring
          _ ≤ q ^ j * q ^ s := Nat.mul_le_mul_right _ hltX
      have hmodn : (m * q ^ s) % q ^ (j + s) = (m % q ^ j) * q ^ s := by
        simpa using hmod m 0 hqs
      rw [hmodn, hmod b r' hrlt]
      have hm_pos_mod : 1 ≤ m % q ^ j := by
        apply Nat.pos_of_ne_zero
        intro h0
        exact hnm (dvd_trans (dvd_pow_self q (by omega)) (Nat.dvd_of_mod_eq_zero h0))
      have hm1_mod : (m - 1) % q ^ j = m % q ^ j - 1 := by
        have hdiv : m = q ^ j * (m / q ^ j) + m % q ^ j := (Nat.div_add_mod m _).symm
        have heq : m - 1 = (m % q ^ j - 1) + q ^ j * (m / q ^ j) := by omega
        rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
        have := Nat.mod_lt m (pow_pos hq.pos j); omega
      rw [hm1_mod] at hlt
      have h1 : (m % q ^ j) * q ^ s ≤ (b % q ^ j) * q ^ s := Nat.mul_le_mul_right _ (by omega)
      omega
    · intro i hi; dsimp only; simp at hi; omega
    · intro j hj; dsimp only; simp at hj; omega

/-! ### 2. Computable finite checks for `thm:g3-pascal-mod3-all-n` -/

private def primesLt128 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
   97, 101, 103, 107, 109, 113, 127]

private lemma primesLt128_spec : ∀ p ∈ primesLt128, p.Prime ∧ p < 128 := by
  intro p hp
  simp only [primesLt128, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> exact ⟨by norm_num, by omega⟩

private def hasAllMod3Small (n : ℕ) : Bool :=
  (List.range 3).all fun t =>
    primesLt128.any fun p => p < n && lowBorrows 2 7 n p % 3 == t

private def isExcLt128 (n : ℕ) : Bool :=
  n < 4 || n == 4 || n == 5 || n == 7 || n == 8 || n == 9 || n == 10 || n == 11 || n == 15 ||
  n == 16 || n == 17 || n == 18 || n == 23 || n == 31 || n == 32 || n == 33 || n == 47 ||
  n == 63 || n == 64 || n == 95 || n == 127

private def checkG3Small : Bool :=
  (List.range 128).all fun n => isExcLt128 n || hasAllMod3Small n

private lemma checkG3Small_ok : checkG3Small = true := by decide

private def hasAllMod3Res128 (r vQ : ℕ) : Bool :=
  (List.range 3).all fun t =>
    primesLt128.any fun p =>
      (if p ≤ r then lowBorrows 2 7 r p else lowBorrows 2 7 r p + vQ) % 3 == t

private def checkG3Res128 : Bool :=
  (List.range 128).all fun r =>
    r % 32 == 0 || r % 32 == 31 ||
    (List.range 3).all fun vQ => hasAllMod3Res128 r vQ

private lemma checkG3Res128_ok : checkG3Res128 = true := by decide

private def checkG3BlockBMod8 : Bool :=
  ([0, 2, 4, 6] : List ℕ).all fun r =>
    (List.range 3).all fun vQ =>
      (List.range 3).all fun t =>
        (List.range 6).any fun b =>
          (if b ≤ r then lowBorrows 2 3 r b else lowBorrows 2 3 r b + vQ) % 3 == t

private lemma checkG3BlockBMod8_ok : checkG3BlockBMod8 = true := by decide

/-- Odd prime in `(b * 2^s, (b + 1) * 2^s)` for `0 ≤ b ≤ 5` and `s ≥ 5`, unconditional via Nagura 1952. -/
private lemma exists_odd_prime_pow2_block5 {b s : ℕ} (hb : b ≤ 5) (hs : 5 ≤ s) :
    ∃ p, p.Prime ∧ p % 2 = 1 ∧ b * 2 ^ s < p ∧ p < (b + 1) * 2 ^ s := by
  have h2s : 32 ≤ 2 ^ s := le_trans (by norm_num : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by omega) hs)
  rcases Nat.eq_zero_or_pos b with rfl | hb1
  · exact ⟨3, by decide, by decide, by omega, by omega⟩
  · have hx : 25 ≤ b * 2 ^ s := by nlinarith
    obtain ⟨p, hp, hlo, hhi⟩ := nagura_1952 hx
    have hhi' : p < (b + 1) * 2 ^ s := by
      have : 6 * (b * 2 ^ s) ≤ 5 * ((b + 1) * 2 ^ s) := by nlinarith
      omega
    have hodd : p % 2 = 1 := by
      have hp2 : p ≠ 2 := by omega
      rcases Nat.mod_two_eq_zero_or_one p with he | ho
      · exfalso
        have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero he
        rcases hp.eq_one_or_self_of_dvd 2 hd with h1 | h2 <;> omega
      · exact ho
    exact ⟨p, hp, hodd, hlo, hhi'⟩

/-- Every even `k ≥ 4` covers `{0, 1, 2} mod 3` via `v_2(C(k, b))` for `b ∈ {0, ..., min(k - 1, 5)}`. -/
private lemma even_k_ge4_covers_mod3 {k : ℕ} (hk4 : 4 ≤ k) (hke : k % 2 = 0) (t : ℕ) (ht : t < 3) :
    ∃ b ≤ 5, b < k ∧ padicValNat 2 (k.choose b) % 3 = t := by
  rcases lt_or_ge k 8 with hlt8 | hk8
  · have hk46 : k = 4 ∨ k = 6 := by omega
    rcases hk46 with rfl | rfl
    · interval_cases t
      · exact ⟨0, by omega, by omega, by rw [kummer_card Nat.prime_two (by omega) (by norm_num : 4 < 2 ^ 3)]; decide⟩
      · exact ⟨2, by omega, by omega, by rw [kummer_card Nat.prime_two (by omega) (by norm_num : 4 < 2 ^ 3)]; decide⟩
      · exact ⟨1, by omega, by omega, by rw [kummer_card Nat.prime_two (by omega) (by norm_num : 4 < 2 ^ 3)]; decide⟩
    · interval_cases t
      · exact ⟨0, by omega, by omega, by rw [kummer_card Nat.prime_two (by omega) (by norm_num : 6 < 2 ^ 3)]; decide⟩
      · exact ⟨1, by omega, by omega, by rw [kummer_card Nat.prime_two (by omega) (by norm_num : 6 < 2 ^ 3)]; decide⟩
      · exact ⟨3, by omega, by omega, by rw [kummer_card Nat.prime_two (by omega) (by norm_num : 6 < 2 ^ 3)]; decide⟩
  · let Q := k / 8
    let r := k % 8
    have hQ : 1 ≤ Q := by omega
    have hr_mem : r ∈ ([0, 2, 4, 6] : List ℕ) := by
      have : r = 0 ∨ r = 2 ∨ r = 4 ∨ r = 6 := by omega
      rcases this with h | h | h | h <;> simp [h]
    have hkeq : k = Q * 2 ^ 3 + r := by
      have := Nat.div_add_mod k 8; norm_num; omega
    have h1 := List.all_eq_true.mp checkG3BlockBMod8_ok r hr_mem
    have h2 := List.all_eq_true.mp h1 (padicValNat 2 Q % 3) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
    have h3 := List.all_eq_true.mp h2 t (List.mem_range.mpr ht)
    rw [List.any_eq_true] at h3
    obtain ⟨b, hb_mem, hb_ok⟩ := h3
    rw [List.mem_range] at hb_mem
    refine ⟨b, by omega, by omega, ?_⟩
    by_cases hbr : b ≤ r
    · rw [if_pos hbr, beq_iff_eq] at hb_ok
      rw [hkeq, (kummer_split_low Nat.prime_two (k := 3) (Q := Q) (r := r) (u := b) (by norm_num; omega) (by norm_num; omega)).1 hbr,
        kummer_card Nat.prime_two (b := 3) hbr (by norm_num; omega)]
      exact hb_ok
    · rw [if_neg hbr, beq_iff_eq] at hb_ok
      rw [hkeq, (kummer_split_low Nat.prime_two (k := 3) (Q := Q) (r := r) (u := b) (by norm_num; omega) (by norm_num; omega)).2 hQ (by omega)]
      rw [Nat.add_mod] at hb_ok ⊢
      simp at hb_ok; omega

/-! ### 3. Main Theorem `thm:g3-pascal-mod3-all-n` (100% Unconditional) -/

/-- **Theorem `thm:g3-pascal-mod3-all-n`** (D3, unconditional): for every `n ≥ 4`,
`{v_2(C(n, p)) mod 3 : p < n prime} = {0, 1, 2}` if and only if `n` does not belong to
`{2^k - 1 : k ≥ 3} ∪ {2^k : k ≥ 2} ∪ {3 * 2^k - 1 : k ≥ 2} ∪ {5, 9, 10, 17, 18, 33}`. -/
theorem thm_g3_pascal_mod3_all_n {n : ℕ} (hn : 4 ≤ n) :
    (∀ t < 3, ∃ p, p.Prime ∧ p < n ∧ padicValNat 2 (n.choose p) % 3 = t) ↔
    (¬ (∃ k ≥ 3, n = 2 ^ k - 1) ∧
     ¬ (∃ k ≥ 2, n = 2 ^ k) ∧
     ¬ (∃ k ≥ 2, n = 3 * 2 ^ k - 1) ∧
     n ≠ 5 ∧ n ≠ 9 ∧ n ≠ 10 ∧ n ≠ 17 ∧ n ≠ 18 ∧ n ≠ 33) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · intro hall
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨p, -, hlt, hv⟩ := hall 1 (by omega)
      have h0 : padicValNat 2 ((2 ^ k - 1).choose p) = 0 := by
        simpa using padicValNat_choose_special_eq_zero Nat.prime_two (d := 1) (k := k) le_rfl (by omega) (by simpa using hlt.le)
      rw [h0] at hv; omega
    · rintro ⟨k, hk, rfl⟩
      -- Every prime `p < 2^k` has `v_2(C(2^k, p)) = k - 1` (if `p = 2`) or `k` (if `p` odd),
      -- so `(k + 1) % 3` never occurs!
      obtain ⟨p, hp, hlt, hv⟩ := hall ((k + 1) % 3) (Nat.mod_lt _ (by omega))
      have hval := padicValNat_choose_mul_pow Nat.prime_two (A := 1) (z := k) (B := p) le_rfl hp.pos hlt
      simp only [one_mul, Nat.padicValNat_def, padicValNat.eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 1), add_zero] at hval
      rw [Nat.padicValNat_def] at hv
      rcases eq_or_ne p 2 with rfl | hp2
      · rw [Nat.multiplicity_self (by norm_num)] at hval
        omega
      · have hnot2 : ¬ (2 ∣ p) := fun hd => hp2 ((hp.eq_one_or_self_of_dvd 2 hd).resolve_left (by decide)).symm
        rw [padicValNat.eq_zero_of_not_dvd hnot2, Nat.sub_zero] at hval
        omega
    · rintro ⟨k, hk, rfl⟩
      -- `n = 3 * 2^k - 1 = 2 * 2^k + (2^k - 1)`: by `kummer_split_allmax`, `v_2(C(n, p)) = v_2(C(2, p / 2^k)) ∈ {0, 1}`!
      obtain ⟨p, -, hlt, hv⟩ := hall 2 (by omega)
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      have hneq : 3 * 2 ^ k - 1 = 2 * 2 ^ k + (2 ^ k - 1) := by omega
      have hB : p / 2 ^ k ≤ 2 := by
        have : p < 3 * 2 ^ k := by omega
        have := (Nat.div_lt_iff_lt_mul h2k).mpr this
        omega
      have hp_eq : p = (p / 2 ^ k) * 2 ^ k + p % 2 ^ k := by
        rw [mul_comm]; exact (Nat.div_add_mod p (2 ^ k)).symm
      rw [hneq, hp_eq, kummer_split_allmax Nat.prime_two (Nat.mod_lt p h2k) hB] at hv
      have hle1 : padicValNat 2 ((2 : ℕ).choose (p / 2 ^ k)) ≤ 1 := by
        rw [kummer_card Nat.prime_two hB (by norm_num : 2 < 2 ^ 2)]
        have : ∀ b ≤ 2, lowBorrows 2 2 2 b ≤ 1 := by decide
        exact this _ hB
      omega
    · rintro rfl; obtain ⟨p, hp, hlt, hv⟩ := hall 0 (by omega)
      rw [kummer_card Nat.prime_two hlt.le (by norm_num : 5 < 2 ^ 3)] at hv
      have : ∀ p < 5, p.Prime → lowBorrows 2 3 5 p % 3 ≠ 0 := by decide
      exact this p hlt hp hv
    · rintro rfl; obtain ⟨p, hp, hlt, hv⟩ := hall 0 (by omega)
      rw [kummer_card Nat.prime_two hlt.le (by norm_num : 9 < 2 ^ 4)] at hv
      have : ∀ p < 9, p.Prime → lowBorrows 2 4 9 p % 3 ≠ 0 := by decide
      exact this p hlt hp hv
    · rintro rfl; obtain ⟨p, hp, hlt, hv⟩ := hall 1 (by omega)
      rw [kummer_card Nat.prime_two hlt.le (by norm_num : 10 < 2 ^ 4)] at hv
      have : ∀ p < 10, p.Prime → lowBorrows 2 4 10 p % 3 ≠ 1 := by decide
      exact this p hlt hp hv
    · rintro rfl; obtain ⟨p, hp, hlt, hv⟩ := hall 1 (by omega)
      rw [kummer_card Nat.prime_two hlt.le (by norm_num : 17 < 2 ^ 5)] at hv
      have : ∀ p < 17, p.Prime → lowBorrows 2 5 17 p % 3 ≠ 1 := by decide
      exact this p hlt hp hv
    · rintro rfl; obtain ⟨p, hp, hlt, hv⟩ := hall 2 (by omega)
      rw [kummer_card Nat.prime_two hlt.le (by norm_num : 18 < 2 ^ 5)] at hv
      have : ∀ p < 18, p.Prime → lowBorrows 2 5 18 p % 3 ≠ 2 := by decide
      exact this p hlt hp hv
    · rintro rfl; obtain ⟨p, hp, hlt, hv⟩ := hall 2 (by omega)
      rw [kummer_card Nat.prime_two hlt.le (by norm_num : 33 < 2 ^ 6)] at hv
      have : ∀ p < 33, p.Prime → lowBorrows 2 6 33 p % 3 ≠ 2 := by decide
      exact this p hlt hp hv
  · rintro ⟨hno_m1, hno_p2, hno_3m1, hn5, hn9, hn10, hn17, hn18, hn33⟩ t ht
    rcases lt_or_ge n 128 with hlt128 | hn128
    · -- Direct finite verification for `4 ≤ n < 128`
      have h := List.all_eq_true.mp checkG3Small_ok n (List.mem_range.mpr hlt128)
      rw [Bool.or_eq_true] at h
      rcases h with hexc | hok
      · exfalso
        unfold isExcLt128 at hexc
        simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hexc
        rcases hexc with (((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
        · omega
        · exact hno_p2 ⟨2, by omega, by omega⟩
        · exact hn5 h
        · exact hno_m1 ⟨3, by omega, by omega⟩
        · exact hno_p2 ⟨3, by omega, by omega⟩
        · exact hn9 h
        · exact hn10 h
        · exact hno_3m1 ⟨2, by omega, by omega⟩
        · exact hno_m1 ⟨4, by omega, by omega⟩
        · exact hno_p2 ⟨4, by omega, by omega⟩
        · exact hn17 h
        · exact hn18 h
        · exact hno_3m1 ⟨3, by omega, by omega⟩
        · exact hno_m1 ⟨5, by omega, by omega⟩
        · exact hno_p2 ⟨5, by omega, by omega⟩
        · exact hn33 h
        · exact hno_3m1 ⟨4, by omega, by omega⟩
        · exact hno_m1 ⟨6, by omega, by omega⟩
        · exact hno_p2 ⟨6, by omega, by omega⟩
        · exact hno_3m1 ⟨5, by omega, by omega⟩
        · exact hno_m1 ⟨7, by omega, by omega⟩
      · have ht_ok := List.all_eq_true.mp hok t (List.mem_range.mpr ht)
        rw [List.any_eq_true] at ht_ok
        obtain ⟨p, hp_mem, hp_ok⟩ := ht_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp_ok
        refine ⟨p, (primesLt128_spec p hp_mem).1, hp_ok.1, ?_⟩
        rw [kummer_card Nat.prime_two (b := 7) hp_ok.1.le (by norm_num; exact hlt128)]
        exact hp_ok.2
    · -- `n ≥ 128`: mod-128 residue sieve
      let Q := n / 128
      let r := n % 128
      have hQ : 1 ≤ Q := by omega
      have hr : r < 128 := Nat.mod_lt n (by omega)
      have hneq : n = Q * 2 ^ 7 + r := by
        have := Nat.div_add_mod n 128; norm_num; omega
      have hres := List.all_eq_true.mp checkG3Res128_ok r (List.mem_range.mpr hr)
      simp only [Bool.or_eq_true, beq_iff_eq] at hres
      rcases hres with (hr0 | hr31) | hok
      · -- Case A: `32 ∣ n`. Write `n = m * 2^s` with `s ≥ 5`, `m` odd (`m ≥ 3` since `n ≠ 2^s`).
        let s := multiplicity 2 n
        have hs5 : 5 ≤ s := (multiplicity_dvd_iff_le (by omega : n ≠ 0)).mp (show 2 ^ 5 ∣ n by rw [show (2 ^ 5 : ℕ) = 32 by norm_num]; exact Nat.dvd_of_mod_eq_zero (by omega))
        have hdvd : 2 ^ s ∣ n := pow_multiplicity_dvd 2 n
        rcases hdvd with ⟨m, hm⟩
        have hm_pos : 1 ≤ m := by
          by_contra h0; push_neg at h0
          have hm0 : m = 0 := by omega
          rw [hm0, mul_zero] at hm; omega
        have hm_odd : ¬ (2 ∣ m) := by
          rintro ⟨c, rfl⟩
          have : 2 ^ (s + 1) ∣ n := ⟨c, by rw [pow_succ]; linarith⟩
          have := (multiplicity_dvd_iff_le (by omega : n ≠ 0)).mp this
          omega
        have hm_ge3 : 3 ≤ m := by
          by_contra hlt; push_neg at hlt
          have hm1 : m = 1 := by
            have : m ≠ 2 := fun h => hm_odd (by rw [h])
            omega
          rw [hm1, mul_one] at hm
          exact hno_p2 ⟨s, by omega, hm⟩
        let k := m - 1
        have hke : k % 2 = 0 := by
          have : m % 2 = 1 := by
            rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
            · exact absurd (Nat.dvd_of_mod_eq_zero h0) hm_odd
            · exact h1
          omega
        -- Subcase `k = 2` (`m = 3`): `p = 2` gives `s - 1`, `p = 3` gives `s`, prime in `(2^s, 2*2^s)` gives `s + 1`!
        rcases lt_or_ge k 4 with hk2 | hk4
        · have hk_eq2 : k = 2 := by omega
          have hm_eq3 : m = 3 := by omega
          have h2s : 32 ≤ 2 ^ s := le_trans (by norm_num : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by omega) hs5)
          -- Compare `t` with `(s - 1) % 3`, `s % 3`, `(s + 1) % 3`:
          have htri : t = (s - 1) % 3 ∨ t = s % 3 ∨ t = (s + 1) % 3 := by omega
          rcases htri with ht1 | ht2 | ht3
          · -- `p = 2` gives `s - 1`
            refine ⟨2, Nat.prime_two, by omega, ?_⟩
            have hv := padicValNat_choose_mul_pow Nat.prime_two (A := m) (z := s) (B := 2) hm_pos (by omega) (by omega)
            rw [mul_comm] at hv; rw [← hm] at hv
            rw [hv, Nat.padicValNat_def, Nat.padicValNat_def, Nat.multiplicity_self (by norm_num),
              padicValNat.eq_zero_of_not_dvd hm_odd, add_zero]; omega
          · -- `p = 3` gives `s`
            refine ⟨3, by decide, by omega, ?_⟩
            have hv := padicValNat_choose_mul_pow Nat.prime_two (A := m) (z := s) (B := 3) hm_pos (by omega) (by omega)
            rw [mul_comm] at hv; rw [← hm] at hv
            rw [hv, Nat.padicValNat_def, Nat.padicValNat_def, padicValNat.eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3),
              padicValNat.eq_zero_of_not_dvd hm_odd, Nat.sub_zero, add_zero]; omega
          · -- Prime `p ∈ (1 * 2^s, 2 * 2^s)` gives `s + v_2(C(2, 1)) = s + 1`
            obtain ⟨p, hp, hpodd, hlo, hhi⟩ := exists_odd_prime_pow2_block5 (b := 1) (s := s) (by omega) hs5
            have hp_div : p / 2 ^ s = 1 := by
              have h1 := (Nat.le_div_iff_mul_le (pow_pos (by omega) s)).mpr (show 1 * 2 ^ s ≤ p by omega)
              have h2 := (Nat.div_lt_iff_lt_mul (pow_pos (by omega) s)).mpr hhi
              omega
            have hp_eq : p = 1 * 2 ^ s + p % 2 ^ s := by
              have := Nat.div_add_mod p (2 ^ s); rw [hp_div, mul_comm] at this; omega
            have hrem_odd : ¬ (2 ∣ p % 2 ^ s) := by
              have h2d : 2 ∣ 2 ^ s := dvd_pow_self 2 (by omega)
              intro hd
              have : 2 ∣ p := by rw [hp_eq]; exact dvd_add (dvd_mul_of_dvd_right h2d 1) hd
              omega
            have hrem_pos : 1 ≤ p % 2 ^ s := Nat.pos_of_ne_zero (fun h0 => hrem_odd (by rw [h0]; exact dvd_zero 2))
            have hval : padicValNat 2 (n.choose p) = s + 1 := by
              rw [hm, mul_comm (2 ^ s) m, hp_eq,
                kummer_split_zero_block Nat.prime_two hm_pos hm_odd (by omega) (by omega) hrem_pos (Nat.mod_lt p (pow_pos (by omega) s)) hrem_odd]
              have hc : padicValNat 2 ((m - 1).choose 1) = 1 := by
                rw [show m - 1 = 2 by omega, Nat.choose_one_right, Nat.padicValNat_def, Nat.multiplicity_self (by norm_num)]
              rw [hc]
            refine ⟨p, hp, ?_, by rw [hval]; omega⟩
            have : 2 * 2 ^ s ≤ 3 * 2 ^ s := Nat.mul_le_mul_right _ (by omega)
            rw [hm, hm_eq3, mul_comm]; omega
        · -- `k ≥ 4` even: `even_k_ge4_covers_mod3` gives `b ≤ 5, b < k` with `v_2(C(k, b)) ≡ (t + 3 - s % 3) % 3`!
          let t' := (t + 3 - s % 3) % 3
          obtain ⟨b, hb5, hbk, hvb⟩ := even_k_ge4_covers_mod3 hk4 hke t' (Nat.mod_lt _ (by omega))
          obtain ⟨p, hp, hpodd, hlo, hhi⟩ := exists_odd_prime_pow2_block5 hb5 hs5
          have hp_div : p / 2 ^ s = b := by
            have h1 := (Nat.le_div_iff_mul_le (pow_pos (by omega) s)).mpr (show b * 2 ^ s ≤ p by omega)
            have h2 := (Nat.div_lt_iff_lt_mul (pow_pos (by omega) s)).mpr hhi
            omega
          have hp_eq : p = b * 2 ^ s + p % 2 ^ s := by
            have := Nat.div_add_mod p (2 ^ s); rw [hp_div, mul_comm] at this; omega
          have hrem_odd : ¬ (2 ∣ p % 2 ^ s) := by
            have h2d : 2 ∣ 2 ^ s := dvd_pow_self 2 (by omega)
            intro hd
            have : 2 ∣ p := by rw [hp_eq]; exact dvd_add (dvd_mul_of_dvd_right h2d b) hd
            omega
          have hrem_pos : 1 ≤ p % 2 ^ s := Nat.pos_of_ne_zero (fun h0 => hrem_odd (by rw [h0]; exact dvd_zero 2))
          have hval : padicValNat 2 (n.choose p) = s + padicValNat 2 (k.choose b) := by
            rw [hm, mul_comm (2 ^ s) m, hp_eq,
              kummer_split_zero_block Nat.prime_two hm_pos hm_odd (by omega) (by omega) hrem_pos (Nat.mod_lt p (pow_pos (by omega) s)) hrem_odd]
          refine ⟨p, hp, ?_, by rw [hval]; omega⟩
          have : (b + 1) * 2 ^ s ≤ m * 2 ^ s := Nat.mul_le_mul_right _ (by omega)
          rw [hm, mul_comm]; omega
      · -- Case B: `32 ∣ n + 1`. Write `n = m * 2^s - 1` with `s ≥ 5`, `m` odd (`m ≥ 5` since `n ≠ 2^s - 1, 3 * 2^s - 1`).
        let s := multiplicity 2 (n + 1)
        have hs5 : 5 ≤ s := (multiplicity_dvd_iff_le (by omega : n + 1 ≠ 0)).mp (show 2 ^ 5 ∣ n + 1 by rw [show (2 ^ 5 : ℕ) = 32 by norm_num]; exact Nat.dvd_of_mod_eq_zero (by omega))
        have hdvd : 2 ^ s ∣ n + 1 := pow_multiplicity_dvd 2 (n + 1)
        rcases hdvd with ⟨m, hm⟩
        have hm_pos : 1 ≤ m := by
          by_contra h0; push_neg at h0
          have hm0 : m = 0 := by omega
          rw [hm0, mul_zero] at hm; omega
        have hm_odd : ¬ (2 ∣ m) := by
          rintro ⟨c, rfl⟩
          have : 2 ^ (s + 1) ∣ n + 1 := ⟨c, by rw [pow_succ]; linarith⟩
          have := (multiplicity_dvd_iff_le (by omega : n + 1 ≠ 0)).mp this
          omega
        have hm_ge5 : 5 ≤ m := by
          by_contra hlt; push_neg at hlt
          have hm13 : m = 1 ∨ m = 3 := by
            have : m % 2 = 1 := by
              rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
              · exact absurd (Nat.dvd_of_mod_eq_zero h0) hm_odd
              · exact h1
            omega
          rcases hm13 with rfl | rfl
          · exact hno_m1 ⟨s, by omega, by rw [mul_one] at hm; omega⟩
          · exact hno_3m1 ⟨s, by omega, by rw [mul_comm] at hm; omega⟩
        let k := m - 1
        have hk4 : 4 ≤ k := by omega
        have hke : k % 2 = 0 := by
          have : m % 2 = 1 := by
            rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
            · exact absurd (Nat.dvd_of_mod_eq_zero h0) hm_odd
            · exact h1
          omega
        have hneq_b : n = k * 2 ^ s + (2 ^ s - 1) := by
          have h2s : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by omega)
          have h1 : n + 1 = m * 2 ^ s := by rw [hm, mul_comm]
          have h2 : m * 2 ^ s = k * 2 ^ s + 2 ^ s := by
            rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hm_pos]
          omega
        obtain ⟨b, hb5, hbk, hvb⟩ := even_k_ge4_covers_mod3 hk4 hke t ht
        obtain ⟨p, hp, -, hlo, hhi⟩ := exists_odd_prime_pow2_block5 hb5 hs5
        have hp_div : p / 2 ^ s = b := by
          have h1 := (Nat.le_div_iff_mul_le (pow_pos (by omega) s)).mpr (show b * 2 ^ s ≤ p by omega)
          have h2 := (Nat.div_lt_iff_lt_mul (pow_pos (by omega) s)).mpr hhi
          omega
        have hp_eq : p = b * 2 ^ s + p % 2 ^ s := by
          have := Nat.div_add_mod p (2 ^ s); rw [hp_div, mul_comm] at this; omega
        have hval : padicValNat 2 (n.choose p) = padicValNat 2 (k.choose b) := by
          rw [hneq_b, hp_eq, kummer_split_allmax Nat.prime_two (Nat.mod_lt p (pow_pos (by omega) s)) hbk.le]
        refine ⟨p, hp, ?_, by rw [hval]; exact hvb⟩
        have : (b + 1) * 2 ^ s ≤ k * 2 ^ s := Nat.mul_le_mul_right _ hbk
        omega
      · -- Regular residue mod 128: `hasAllMod3Res128 r (v_2(Q) % 3) = true`
        have hvQ_ok := List.all_eq_true.mp hok (padicValNat 2 Q % 3) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
        have ht_ok := List.all_eq_true.mp hvQ_ok t (List.mem_range.mpr ht)
        rw [List.any_eq_true] at ht_ok
        obtain ⟨p, hp_mem, hp_ok⟩ := ht_ok
        obtain ⟨hp, hplt⟩ := primesLt128_spec p hp_mem
        refine ⟨p, hp, by omega, ?_⟩
        by_cases hpr : p ≤ r
        · rw [if_pos hpr, beq_iff_eq] at hp_ok
          rw [hneq, (kummer_split_low Nat.prime_two (k := 7) (Q := Q) (r := r) (u := p) (by norm_num; exact hr) (by norm_num; exact hplt)).1 hpr,
            kummer_card Nat.prime_two (b := 7) hpr (by norm_num; exact hr)]
          exact hp_ok
        · rw [if_neg hpr, beq_iff_eq] at hp_ok
          rw [hneq, (kummer_split_low Nat.prime_two (k := 7) (Q := Q) (r := r) (u := p) (by norm_num; exact hr) (by norm_num; exact hplt)).2 hQ (by omega)]
          rw [Nat.add_mod] at hp_ok ⊢
          simp at hp_ok; omega

end D3KummerMod3
end DigitSums

#print axioms DigitSums.D3KummerMod3.kummer_split_zero_block
#print axioms DigitSums.D3KummerMod3.thm_g3_pascal_mod3_all_n
