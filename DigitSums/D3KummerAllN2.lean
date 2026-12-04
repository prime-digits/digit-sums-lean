import DigitSums.D3KummerMod3

/-!
# D3 Every-n Theorems, Part 3: `thm:i1b-pascal-mod4-all-n` and `thm:i1c-pascal-base3-mod3-all-n`

Formalizes two every-`n` theorems of V2 (Pascal; source D3 `primes_in_pascals_triangle.tex`),
both using only the single published analytic input `DigitSums.PrimeGaps.Dusart2010Prop68`
(via `PrimeGaps.rohrbach_weis_of_dusart` and unconditional `PrimeGaps.nagura_1952`):

1. `thm_i1b_pascal_mod4_all_n`: Theorem `thm:i1b-pascal-mod4-all-n` (`v_2(C(n, p)) mod 4`).
2. `thm_i1c_pascal_base3_mod3_all_n`: Theorem `thm:i1c-pascal-base3-mod3-all-n` (`3 ∣ v_3(C(n, p))`).
-/

namespace DigitSums
namespace D3KummerAllN2

open Finset PrimeGaps D3KummerAllN1 D3KummerMod3

/-! ### 1. `thm:i1b-pascal-mod4-all-n` (`v_2(C(n, p)) mod 4`) -/

private def primesLt256 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
   97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
   191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251]

private lemma primesLt256_spec : ∀ p ∈ primesLt256, p.Prime ∧ p < 256 := by
  intro p hp
  simp only [primesLt256, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by omega⟩

private def isI1bExcBool (n : ℕ) : Bool :=
  let fam : List ℕ :=
    [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 23, 24, 27, 29, 31, 32, 33, 34, 39,
     47, 48, 55, 63, 64, 67, 68, 79, 95, 96, 111, 127, 128, 159, 191, 192, 223, 255]
  n < 4 || fam.contains n

private def hasAllMod4Small (n : ℕ) : Bool :=
  (List.range 4).all fun t =>
    primesLt256.any fun p => p < n && lowBorrows 2 8 n p % 4 == t

private def checkI1bSmall : Bool :=
  (List.range 256).all fun n => isI1bExcBool n || hasAllMod4Small n

set_option maxRecDepth 2000 in
private lemma checkI1bSmall_ok : checkI1bSmall = true := by decide

private def hasAllMod4Res256 (r vQ : ℕ) : Bool :=
  (List.range 4).all fun t =>
    primesLt256.any fun p =>
      (if p ≤ r then lowBorrows 2 8 r p else lowBorrows 2 8 r p + vQ) % 4 == t

private def checkI1bRes256 : Bool :=
  (List.range 256).all fun r =>
    r % 32 == 0 || r % 32 == 31 ||
    (List.range 4).all fun vQ => hasAllMod4Res256 r vQ

set_option maxRecDepth 2000 in
private lemma checkI1bRes256_ok : checkI1bRes256 = true := by decide

private def checkI1bKMod16 : Bool :=
  ([0, 2, 4, 6, 8, 10, 12, 14] : List ℕ).all fun r =>
    (List.range 4).all fun vQ =>
      (List.range 4).all fun t =>
        (List.range 12).any fun b =>
          (if b ≤ r then lowBorrows 2 4 r b else lowBorrows 2 4 r b + vQ) % 4 == t

private lemma checkI1bKMod16_ok : checkI1bKMod16 = true := by decide

private def checkI1bSmallK : Bool :=
  ([8, 10, 12, 14] : List ℕ).all fun k =>
    (List.range 4).all fun t =>
      (List.range (min k 12)).any fun b => lowBorrows 2 4 k b % 4 == t

private lemma checkI1bSmallK_ok : checkI1bSmallK = true := by decide

private lemma exists_odd_prime_pow2_block11 (hD : Dusart2010Prop68) {b s : ℕ}
    (hb : b ≤ 11) (hs : 5 ≤ s) :
    ∃ p, p.Prime ∧ p % 2 = 1 ∧ b * 2 ^ s < p ∧ p < (b + 1) * 2 ^ s := by
  have h2s : 32 ≤ 2 ^ s := le_trans (by norm_num : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by omega) hs)
  rcases Nat.eq_zero_or_pos b with rfl | hb1
  · exact ⟨3, by decide, by decide, by omega, by omega⟩
  · rcases le_or_gt b 3 with hb3 | hb4
    · have hx : 25 ≤ b * 2 ^ s := by nlinarith
      obtain ⟨p, hp, hlo, hhi⟩ := nagura_1952 hx
      have hhi' : p < (b + 1) * 2 ^ s := by
        have : 6 * (b * 2 ^ s) ≤ 5 * ((b + 1) * 2 ^ s) := by nlinarith
        omega
      have hodd : p % 2 = 1 := by
        have hp2 : p ≠ 2 := by omega
        rcases Nat.mod_two_eq_zero_or_one p with he | ho
        · exfalso; rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero he) with h1 | h2 <;> omega
        · exact ho
      exact ⟨p, hp, hodd, hlo, hhi'⟩
    · have hx : 118 ≤ b * 2 ^ s := by nlinarith
      obtain ⟨p, hp, hlo, hhi⟩ := rohrbach_weis_of_dusart hD hx
      have hhi' : p < (b + 1) * 2 ^ s := by
        have : 14 * (b * 2 ^ s) ≤ 13 * ((b + 1) * 2 ^ s) := by nlinarith
        omega
      have hodd : p % 2 = 1 := by
        have hp2 : p ≠ 2 := by omega
        rcases Nat.mod_two_eq_zero_or_one p with he | ho
        · exfalso; rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero he) with h1 | h2 <;> omega
        · exact ho
      exact ⟨p, hp, hodd, hlo, hhi'⟩

private lemma even_k_ge8_covers_mod4 {k : ℕ} (hk8 : 8 ≤ k) (hke : k % 2 = 0) (t : ℕ) (ht : t < 4) :
    ∃ b ≤ 11, b < k ∧ padicValNat 2 (k.choose b) % 4 = t := by
  rcases lt_or_ge k 16 with hlt16 | hk16
  · have hk_mem : k ∈ ([8, 10, 12, 14] : List ℕ) := by
      have : k = 8 ∨ k = 10 ∨ k = 12 ∨ k = 14 := by omega
      rcases this with h | h | h | h <;> simp [h]
    have h1 := List.all_eq_true.mp checkI1bSmallK_ok k hk_mem
    have h2 := List.all_eq_true.mp h1 t (List.mem_range.mpr ht)
    rw [List.any_eq_true] at h2
    obtain ⟨b, hb_mem, hb_ok⟩ := h2
    rw [List.mem_range] at hb_mem
    rw [beq_iff_eq] at hb_ok
    refine ⟨b, by omega, by omega, ?_⟩
    rw [kummer_card Nat.prime_two (b := 4) (by omega) (by norm_num; exact hlt16)]
    exact hb_ok
  · let Q := k / 16
    let r := k % 16
    have hQ : 1 ≤ Q := by omega
    have hr_mem : r ∈ ([0, 2, 4, 6, 8, 10, 12, 14] : List ℕ) := by
      have : r = 0 ∨ r = 2 ∨ r = 4 ∨ r = 6 ∨ r = 8 ∨ r = 10 ∨ r = 12 ∨ r = 14 := by omega
      rcases this with h | h | h | h | h | h | h | h <;> simp [h]
    have hkeq : k = Q * 2 ^ 4 + r := by
      have := Nat.div_add_mod k 16; norm_num; omega
    have h1 := List.all_eq_true.mp checkI1bKMod16_ok r hr_mem
    have h2 := List.all_eq_true.mp h1 (padicValNat 2 Q % 4) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
    have h3 := List.all_eq_true.mp h2 t (List.mem_range.mpr ht)
    rw [List.any_eq_true] at h3
    obtain ⟨b, hb_mem, hb_ok⟩ := h3
    rw [List.mem_range] at hb_mem
    refine ⟨b, by omega, by omega, ?_⟩
    by_cases hbr : b ≤ r
    · rw [if_pos hbr, beq_iff_eq] at hb_ok
      rw [hkeq, (kummer_split_low Nat.prime_two (k := 4) (Q := Q) (r := r) (u := b) (by norm_num; omega) (by norm_num; omega)).1 hbr,
        kummer_card Nat.prime_two (b := 4) hbr (by norm_num; omega)]
      exact hb_ok
    · rw [if_neg hbr, beq_iff_eq] at hb_ok
      rw [hkeq, (kummer_split_low Nat.prime_two (k := 4) (Q := Q) (r := r) (u := b) (by norm_num; omega) (by norm_num; omega)).2 hQ (by omega)]
      rw [Nat.add_mod] at hb_ok ⊢
      simp at hb_ok; omega

/-- **Theorem `thm:i1b-pascal-mod4-all-n`** (D3, from `Dusart2010Prop68`): for every `n ≥ 4`,
`{v_2(C(n, p)) mod 4 : p < n prime} = {0, 1, 2, 3}` if and only if `n` does not belong to
the six infinite families `{2^k - 1 (k ≥ 3), 2^k (k ≥ 2), 3·2^k - 1, 3·2^k, 5·2^k - 1, 7·2^k - 1 (k ≥ 1)}`
nor to `{10, 17, 18, 29, 33, 34, 67, 68}`. -/
theorem thm_i1b_pascal_mod4_all_n (hD : Dusart2010Prop68) {n : ℕ} (hn : 4 ≤ n) :
    (∀ t < 4, ∃ p, p.Prime ∧ p < n ∧ padicValNat 2 (n.choose p) % 4 = t) ↔
    (¬ (∃ k ≥ 3, n = 2 ^ k - 1) ∧
     ¬ (∃ k ≥ 2, n = 2 ^ k) ∧
     ¬ (∃ k ≥ 1, n = 3 * 2 ^ k - 1) ∧
     ¬ (∃ k ≥ 1, n = 3 * 2 ^ k) ∧
     ¬ (∃ k ≥ 1, n = 5 * 2 ^ k - 1) ∧
     ¬ (∃ k ≥ 1, n = 7 * 2 ^ k - 1) ∧
     n ≠ 10 ∧ n ≠ 17 ∧ n ≠ 18 ∧ n ≠ 29 ∧ n ≠ 33 ∧ n ≠ 34 ∧ n ≠ 67 ∧ n ≠ 68) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · intro hall
    -- Helper for `d * 2^k - 1` (`d ∈ {1, 3, 5, 7}`): `v_2(C(n, p)) = v_2(C(d - 1, p / 2^k)) ≤ 2`!
    have hfam_m1 : ∀ d k, d ∈ ([1, 3, 5, 7] : List ℕ) → 1 ≤ k → n = d * 2 ^ k - 1 → False := by
      intro d k hd hk hneq
      obtain ⟨p, -, hlt, hv⟩ := hall 3 (by omega)
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      have hd1 : 1 ≤ d := by simp at hd; rcases hd with rfl | rfl | rfl | rfl <;> omega
      have hsplit : n = (d - 1) * 2 ^ k + (2 ^ k - 1) := by
        have : (d - 1) * 2 ^ k + 2 ^ k = d * 2 ^ k := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hd1]
        omega
      have hB : p / 2 ^ k ≤ d - 1 := by
        have : p < d * 2 ^ k := by omega
        have := (Nat.div_lt_iff_lt_mul h2k).mpr this
        omega
      have hp_eq : p = (p / 2 ^ k) * 2 ^ k + p % 2 ^ k := by
        rw [mul_comm]; exact (Nat.div_add_mod p (2 ^ k)).symm
      rw [hsplit, hp_eq, kummer_split_allmax Nat.prime_two (Nat.mod_lt p h2k) hB] at hv
      have hle2 : padicValNat 2 ((d - 1).choose (p / 2 ^ k)) ≤ 2 := by
        have hdlt : d - 1 < 2 ^ 3 := by simp at hd; rcases hd with rfl | rfl | rfl | rfl <;> omega
        rw [kummer_card Nat.prime_two (b := 3) hB hdlt]
        have : ∀ m ∈ ([0, 2, 4, 6] : List ℕ), ∀ b ≤ m, lowBorrows 2 3 m b ≤ 2 := by decide
        exact this (d - 1) (by simp at hd; rcases hd with rfl | rfl | rfl | rfl <;> simp) _ hB
      omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨k, hk, h⟩; exact hfam_m1 1 k (by simp) (by omega) (by simpa using h)
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨p, hp, hlt, hv⟩ := hall ((k + 1) % 4) (Nat.mod_lt _ (by omega))
      have hval := padicValNat_choose_mul_pow Nat.prime_two (A := 1) (z := k) (B := p) le_rfl hp.pos hlt
      simp only [one_mul, Nat.padicValNat_def, padicValNat.eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 1), add_zero] at hval
      rw [Nat.padicValNat_def] at hv
      rcases eq_or_ne p 2 with rfl | hp2
      · rw [Nat.multiplicity_self (by norm_num)] at hval; omega
      · have hnot2 : ¬ (2 ∣ p) := fun hd => hp2 ((hp.eq_one_or_self_of_dvd 2 hd).resolve_left (by decide)).symm
        rw [padicValNat.eq_zero_of_not_dvd hnot2, Nat.sub_zero] at hval; omega
    · rintro ⟨k, hk, h⟩; exact hfam_m1 3 k (by simp) hk h
    · rintro ⟨k, hk, rfl⟩
      -- `n = 3 * 2^k`: `p = 2` gives `k - 1`, odd `p` gives `k + v_2(C(2, p/2^k)) ∈ {k, k + 1}`, so `(k + 2) % 4` never occurs!
      obtain ⟨p, hp, hlt, hv⟩ := hall ((k + 2) % 4) (Nat.mod_lt _ (by omega))
      rcases eq_or_ne p 2 with rfl | hp2
      · rcases Nat.eq_or_lt_of_le hk with rfl | hk2
        · -- `k = 1`, `n = 6`, `p = 2`
          rw [kummer_card Nat.prime_two (b := 3) (by omega) (by norm_num : 3 * 2 ^ 1 < 2 ^ 3)] at hv
          exact absurd hv (by decide)
        · have hval := padicValNat_choose_mul_pow Nat.prime_two (A := 3) (z := k) (B := 2) (by omega) (by omega)
            (lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by omega) hk2))
          rw [hval, Nat.padicValNat_def, Nat.padicValNat_def, Nat.multiplicity_self (by norm_num),
            padicValNat.eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3), add_zero] at hv
          omega
      · have hnot2 : ¬ (2 ∣ p) := fun hd => hp2 ((hp.eq_one_or_self_of_dvd 2 hd).resolve_left (by decide)).symm
        have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
        have hB : p / 2 ^ k ≤ 2 := by
          have := (Nat.div_lt_iff_lt_mul h2k).mpr hlt; omega
        have hp_eq : p = (p / 2 ^ k) * 2 ^ k + p % 2 ^ k := by
          rw [mul_comm]; exact (Nat.div_add_mod p (2 ^ k)).symm
        have hrem_odd : ¬ (2 ∣ p % 2 ^ k) := by
          have h2d : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
          intro hd; exact hnot2 (by rw [hp_eq]; exact dvd_add (dvd_mul_of_dvd_right h2d _) hd)
        have hrem_pos : 1 ≤ p % 2 ^ k := Nat.pos_of_ne_zero (fun h0 => hrem_odd (by rw [h0]; exact dvd_zero 2))
        rw [hp_eq, kummer_split_zero_block Nat.prime_two (by omega) (by decide : ¬ 2 ∣ 3) hk hB hrem_pos (Nat.mod_lt p h2k) hrem_odd] at hv
        have hle1 : padicValNat 2 ((3 - 1 : ℕ).choose (p / 2 ^ k)) ≤ 1 := by
          rw [kummer_card Nat.prime_two (b := 2) hB (by norm_num : 3 - 1 < 2 ^ 2)]
          have : ∀ b ≤ 2, lowBorrows 2 2 2 b ≤ 1 := by decide
          exact this _ hB
        omega
    · rintro ⟨k, hk, h⟩; exact hfam_m1 5 k (by simp) hk h
    · rintro ⟨k, hk, h⟩; exact hfam_m1 7 k (by simp) hk h
    · rintro rfl; obtain ⟨p, hp, hlt, hv⟩ := hall 1 (by omega)
      rw [kummer_card Nat.prime_two (b := 4) hlt.le (by norm_num)] at hv
      exact (by decide : ∀ p < 10, p.Prime → lowBorrows 2 4 10 p % 4 ≠ 1) p hlt hp hv
    · rintro rfl; obtain ⟨p, hp, hlt, hv⟩ := hall 1 (by omega)
      rw [kummer_card Nat.prime_two (b := 5) hlt.le (by norm_num)] at hv
      exact (by decide : ∀ p < 17, p.Prime → lowBorrows 2 5 17 p % 4 ≠ 1) p hlt hp hv
    · rintro rfl; obtain ⟨p, hp, hlt, hv⟩ := hall 2 (by omega)
      rw [kummer_card Nat.prime_two (b := 5) hlt.le (by norm_num)] at hv
      exact (by decide : ∀ p < 18, p.Prime → lowBorrows 2 5 18 p % 4 ≠ 2) p hlt hp hv
    · rintro rfl; obtain ⟨p, hp, hlt, hv⟩ := hall 3 (by omega)
      rw [kummer_card Nat.prime_two (b := 5) hlt.le (by norm_num)] at hv
      exact (by decide : ∀ p < 29, p.Prime → lowBorrows 2 5 29 p % 4 ≠ 3) p hlt hp hv
    · rintro rfl; obtain ⟨p, hp, hlt, hv⟩ := hall 2 (by omega)
      rw [kummer_card Nat.prime_two (b := 6) hlt.le (by norm_num)] at hv
      exact (by decide : ∀ p < 33, p.Prime → lowBorrows 2 6 33 p % 4 ≠ 2) p hlt hp hv
    · rintro rfl; obtain ⟨p, hp, hlt, hv⟩ := hall 3 (by omega)
      rw [kummer_card Nat.prime_two (b := 6) hlt.le (by norm_num)] at hv
      exact (by decide : ∀ p < 34, p.Prime → lowBorrows 2 6 34 p % 4 ≠ 3) p hlt hp hv
    · rintro rfl; obtain ⟨p, hp, hlt, hv⟩ := hall 1 (by omega)
      rw [kummer_card Nat.prime_two (b := 7) hlt.le (by norm_num)] at hv
      exact (by decide : ∀ p < 67, p.Prime → lowBorrows 2 7 67 p % 4 ≠ 1) p hlt hp hv
    · rintro rfl; obtain ⟨p, hp, hlt, hv⟩ := hall 3 (by omega)
      rw [kummer_card Nat.prime_two (b := 7) hlt.le (by norm_num)] at hv
      exact (by decide : ∀ p < 68, p.Prime → lowBorrows 2 7 68 p % 4 ≠ 3) p hlt hp hv
  · rintro ⟨hno_m1, hno_p2, hno_3m1, hno_3p2, hno_5m1, hno_7m1, hn10, hn17, hn18, hn29, hn33, hn34, hn67, hn68⟩ t ht
    rcases lt_or_ge n 256 with hlt256 | hn256
    · have h := List.all_eq_true.mp checkI1bSmall_ok n (List.mem_range.mpr hlt256)
      rw [Bool.or_eq_true] at h
      rcases h with hexc | hok
      · exfalso
        unfold isI1bExcBool at hexc
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem, List.mem_cons,
          List.not_mem_nil, or_false] at hexc
        rcases hexc with hlt4 | hexc
        · omega
        · rcases hexc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl
          · exact hno_p2 ⟨2, by omega, by norm_num⟩
          · exact hno_3m1 ⟨1, by omega, by norm_num⟩
          · exact hno_3p2 ⟨1, by omega, by norm_num⟩
          · exact hno_m1 ⟨3, by omega, by norm_num⟩
          · exact hno_p2 ⟨3, by omega, by norm_num⟩
          · exact hno_5m1 ⟨1, by omega, by norm_num⟩
          · exact hn10 rfl
          · exact hno_3m1 ⟨2, by omega, by norm_num⟩
          · exact hno_3p2 ⟨2, by omega, by norm_num⟩
          · exact hno_7m1 ⟨1, by omega, by norm_num⟩
          · exact hno_m1 ⟨4, by omega, by norm_num⟩
          · exact hno_p2 ⟨4, by omega, by norm_num⟩
          · exact hn17 rfl
          · exact hn18 rfl
          · exact hno_5m1 ⟨2, by omega, by norm_num⟩
          · exact hno_3m1 ⟨3, by omega, by norm_num⟩
          · exact hno_3p2 ⟨3, by omega, by norm_num⟩
          · exact hno_7m1 ⟨2, by omega, by norm_num⟩
          · exact hn29 rfl
          · exact hno_m1 ⟨5, by omega, by norm_num⟩
          · exact hno_p2 ⟨5, by omega, by norm_num⟩
          · exact hn33 rfl
          · exact hn34 rfl
          · exact hno_5m1 ⟨3, by omega, by norm_num⟩
          · exact hno_3m1 ⟨4, by omega, by norm_num⟩
          · exact hno_3p2 ⟨4, by omega, by norm_num⟩
          · exact hno_7m1 ⟨3, by omega, by norm_num⟩
          · exact hno_m1 ⟨6, by omega, by norm_num⟩
          · exact hno_p2 ⟨6, by omega, by norm_num⟩
          · exact hn67 rfl
          · exact hn68 rfl
          · exact hno_5m1 ⟨4, by omega, by norm_num⟩
          · exact hno_3m1 ⟨5, by omega, by norm_num⟩
          · exact hno_3p2 ⟨5, by omega, by norm_num⟩
          · exact hno_7m1 ⟨4, by omega, by norm_num⟩
          · exact hno_m1 ⟨7, by omega, by norm_num⟩
          · exact hno_p2 ⟨7, by omega, by norm_num⟩
          · exact hno_5m1 ⟨5, by omega, by norm_num⟩
          · exact hno_3m1 ⟨6, by omega, by norm_num⟩
          · exact hno_3p2 ⟨6, by omega, by norm_num⟩
          · exact hno_7m1 ⟨5, by omega, by norm_num⟩
          · exact hno_m1 ⟨8, by omega, by norm_num⟩
      · have ht_ok := List.all_eq_true.mp hok t (List.mem_range.mpr ht)
        rw [List.any_eq_true] at ht_ok
        obtain ⟨p, hp_mem, hp_ok⟩ := ht_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp_ok
        refine ⟨p, (primesLt256_spec p hp_mem).1, hp_ok.1, ?_⟩
        rw [kummer_card Nat.prime_two (b := 8) hp_ok.1.le (by norm_num; exact hlt256)]
        exact hp_ok.2
    · -- `n ≥ 256`: mod-256 residue sieve
      let Q := n / 256
      let r := n % 256
      have hQ : 1 ≤ Q := by omega
      have hr : r < 256 := Nat.mod_lt n (by omega)
      have hneq : n = Q * 2 ^ 8 + r := by
        have := Nat.div_add_mod n 256; norm_num; omega
      have hres := List.all_eq_true.mp checkI1bRes256_ok r (List.mem_range.mpr hr)
      simp only [Bool.or_eq_true, beq_iff_eq] at hres
      rcases hres with (hr0 | hr31) | hok
      · -- Case A: `32 ∣ n`, write `n = m * 2^s` with `s ≥ 5`, `m` odd (`m ≥ 5` since `n ≠ 2^s, 3 * 2^s`).
        let s := multiplicity 2 n
        have hs5 : 5 ≤ s := (multiplicity_dvd_iff_le (by omega : n ≠ 0)).mp
          (by rw [show (2 ^ 5 : ℕ) = 32 by norm_num]; exact Nat.dvd_of_mod_eq_zero (by omega))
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
        have hm_ge5 : 5 ≤ m := by
          by_contra hlt; push_neg at hlt
          have hm13 : m = 1 ∨ m = 3 := by
            have : m % 2 = 1 := by
              rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
              · exact absurd (Nat.dvd_of_mod_eq_zero h0) hm_odd
              · exact h1
            omega
          rcases hm13 with rfl | rfl
          · exact hno_p2 ⟨s, by omega, by rw [mul_one] at hm; exact hm⟩
          · exact hno_3p2 ⟨s, by omega, by rw [mul_comm] at hm; exact hm⟩
        let k := m - 1
        have hke : k % 2 = 0 := by
          have : m % 2 = 1 := by
            rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
            · exact absurd (Nat.dvd_of_mod_eq_zero h0) hm_odd
            · exact h1
          omega
        have h2s : 32 ≤ 2 ^ s := le_trans (by norm_num : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by omega) hs5)
        -- If `t = (s - 1) % 4`, `p = 2` handles it immediately for ALL `k ≥ 4`!
        by_cases hts1 : t = (s - 1) % 4
        · refine ⟨2, Nat.prime_two, by omega, ?_⟩
          have hv := padicValNat_choose_mul_pow Nat.prime_two (A := m) (z := s) (B := 2) hm_pos (by omega) (by omega)
          rw [mul_comm] at hv; rw [← hm] at hv
          rw [hv, Nat.padicValNat_def, Nat.padicValNat_def, Nat.multiplicity_self (by norm_num),
            padicValNat.eq_zero_of_not_dvd hm_odd, add_zero]; omega
        · -- Otherwise `t' := (t + 4 - s % 4) % 4 ∈ {0, 1, 2}`!
          let t' := (t + 4 - s % 4) % 4
          have ht'_lt : t' < 4 := Nat.mod_lt _ (by omega)
          have ht'_ne3 : t' ≠ 3 := by omega
          have hex_b : ∃ b ≤ 11, b < k ∧ padicValNat 2 (k.choose b) % 4 = t' := by
            rcases lt_or_ge k 8 with hlt8 | hk8
            · have hk46 : k = 4 ∨ k = 6 := by omega
              rcases hk46 with hk4 | hk6
              · rw [hk4]
                have ht'012 : t' = 0 ∨ t' = 1 ∨ t' = 2 := by omega
                rcases ht'012 with h0 | h1 | h2
                · exact ⟨0, by omega, by omega, by rw [h0, kummer_card Nat.prime_two (b := 3) (by omega) (by norm_num)]; decide⟩
                · exact ⟨2, by omega, by omega, by rw [h1, kummer_card Nat.prime_two (b := 3) (by omega) (by norm_num)]; decide⟩
                · exact ⟨1, by omega, by omega, by rw [h2, kummer_card Nat.prime_two (b := 3) (by omega) (by norm_num)]; decide⟩
              · rw [hk6]
                have ht'012 : t' = 0 ∨ t' = 1 ∨ t' = 2 := by omega
                rcases ht'012 with h0 | h1 | h2
                · exact ⟨0, by omega, by omega, by rw [h0, kummer_card Nat.prime_two (b := 3) (by omega) (by norm_num)]; decide⟩
                · exact ⟨1, by omega, by omega, by rw [h1, kummer_card Nat.prime_two (b := 3) (by omega) (by norm_num)]; decide⟩
                · exact ⟨3, by omega, by omega, by rw [h2, kummer_card Nat.prime_two (b := 3) (by omega) (by norm_num)]; decide⟩
            · exact even_k_ge8_covers_mod4 hk8 hke t' ht'_lt
          obtain ⟨b, hb11, hbk, hvb⟩ := hex_b
          obtain ⟨p, hp, hpodd, hlo, hhi⟩ := exists_odd_prime_pow2_block11 hD hb11 hs5
          have hp_div : p / 2 ^ s = b := by
            have h1 := (Nat.le_div_iff_mul_le (pow_pos (by omega) s)).mpr (show b * 2 ^ s ≤ p by omega)
            have h2 := (Nat.div_lt_iff_lt_mul (pow_pos (by omega) s)).mpr hhi
            omega
          have hp_eq : p = b * 2 ^ s + p % 2 ^ s := by
            have := Nat.div_add_mod p (2 ^ s); rw [hp_div, mul_comm] at this; omega
          have hrem_odd : ¬ (2 ∣ p % 2 ^ s) := by
            have h2d : 2 ∣ 2 ^ s := dvd_pow_self 2 (by omega)
            intro hd; have : 2 ∣ p := by rw [hp_eq]; exact dvd_add (dvd_mul_of_dvd_right h2d b) hd
            omega
          have hrem_pos : 1 ≤ p % 2 ^ s := Nat.pos_of_ne_zero (fun h0 => hrem_odd (by rw [h0]; exact dvd_zero 2))
          have hval : padicValNat 2 (n.choose p) = s + padicValNat 2 (k.choose b) := by
            rw [hm, mul_comm (2 ^ s) m, hp_eq,
              kummer_split_zero_block Nat.prime_two hm_pos hm_odd (by omega) (by omega) hrem_pos (Nat.mod_lt p (pow_pos (by omega) s)) hrem_odd]
          refine ⟨p, hp, ?_, by rw [hval]; omega⟩
          have : (b + 1) * 2 ^ s ≤ m * 2 ^ s := Nat.mul_le_mul_right _ (by omega)
          rw [hm, mul_comm]; omega
      · -- Case B: `32 ∣ n + 1`, write `n = m * 2^s - 1` with `s ≥ 5`, `m` odd (`m ≥ 9`).
        let s := multiplicity 2 (n + 1)
        have hs5 : 5 ≤ s := (multiplicity_dvd_iff_le (by omega : n + 1 ≠ 0)).mp
          (by rw [show (2 ^ 5 : ℕ) = 32 by norm_num]; exact Nat.dvd_of_mod_eq_zero (by omega))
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
        have hm_ge9 : 9 ≤ m := by
          by_contra hlt; push_neg at hlt
          have hm1357 : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 := by
            have : m % 2 = 1 := by
              rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
              · exact absurd (Nat.dvd_of_mod_eq_zero h0) hm_odd
              · exact h1
            omega
          rcases hm1357 with rfl | rfl | rfl | rfl
          · exact hno_m1 ⟨s, by omega, by rw [mul_one] at hm; omega⟩
          · exact hno_3m1 ⟨s, by omega, by rw [mul_comm] at hm; omega⟩
          · exact hno_5m1 ⟨s, by omega, by rw [mul_comm] at hm; omega⟩
          · exact hno_7m1 ⟨s, by omega, by rw [mul_comm] at hm; omega⟩
        let k := m - 1
        have hk8 : 8 ≤ k := by omega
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
        obtain ⟨b, hb11, hbk, hvb⟩ := even_k_ge8_covers_mod4 hk8 hke t ht
        obtain ⟨p, hp, -, hlo, hhi⟩ := exists_odd_prime_pow2_block11 hD hb11 hs5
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
      · -- Regular residue mod 256
        have hvQ_ok := List.all_eq_true.mp hok (padicValNat 2 Q % 4) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
        have ht_ok := List.all_eq_true.mp hvQ_ok t (List.mem_range.mpr ht)
        rw [List.any_eq_true] at ht_ok
        obtain ⟨p, hp_mem, hp_ok⟩ := ht_ok
        obtain ⟨hp, hplt⟩ := primesLt256_spec p hp_mem
        refine ⟨p, hp, by omega, ?_⟩
        by_cases hpr : p ≤ r
        · rw [if_pos hpr, beq_iff_eq] at hp_ok
          rw [hneq, (kummer_split_low Nat.prime_two (k := 8) (Q := Q) (r := r) (u := p) (by norm_num; exact hr) (by norm_num; exact hplt)).1 hpr,
            kummer_card Nat.prime_two (b := 8) hpr (by norm_num; exact hr)]
          exact hp_ok
        · rw [if_neg hpr, beq_iff_eq] at hp_ok
          rw [hneq, (kummer_split_low Nat.prime_two (k := 8) (Q := Q) (r := r) (u := p) (by norm_num; exact hr) (by norm_num; exact hplt)).2 hQ (by omega)]
          rw [Nat.add_mod] at hp_ok ⊢
          simp at hp_ok; omega

/-! ### 2. `thm:i1c-pascal-base3-mod3-all-n` (`3 ∣ v_3(C(n, p))`) -/

private def checkI1cMMod27 : Bool :=
  (List.range 27).all fun r =>
    r % 3 == 2 ||
    (List.range 3).all fun vQ =>
      (List.range 10).any fun i =>
        let b := i + 1
        (if b ≤ r then lowBorrows 3 3 r b else lowBorrows 3 3 r b + vQ) % 3 == 1

private lemma checkI1cMMod27_ok : checkI1cMMod27 = true := by decide

private def checkI1cSmallM : Bool :=
  (List.range 28).all fun m =>
    m < 4 || m % 3 == 0 ||
    (List.range (min m 11)).any fun b => 1 ≤ b && lowBorrows 3 3 (m - 1) b % 3 == 1

private lemma checkI1cSmallM_ok : checkI1cSmallM = true := by decide

private lemma exists_prime_base3_block10 (hD : Dusart2010Prop68) {b k : ℕ}
    (hb1 : 1 ≤ b) (hb10 : b ≤ 10) (hk2 : 2 ≤ k) (hk_ne3 : k ≠ 3) (hk_ne4 : k ≠ 4) :
    ∃ p, p.Prime ∧ ¬ (3 ∣ p) ∧ b * 3 ^ k < p ∧ p < (b + 1) * 3 ^ k := by
  rcases eq_or_ne k 2 with rfl | hk_ne2
  · have hb_cases : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 := by omega
    rcases hb_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨11, by decide, by decide, by norm_num, by norm_num⟩
    · exact ⟨19, by decide, by decide, by norm_num, by norm_num⟩
    · exact ⟨29, by decide, by decide, by norm_num, by norm_num⟩
    · exact ⟨37, by decide, by decide, by norm_num, by norm_num⟩
    · exact ⟨47, by decide, by decide, by norm_num, by norm_num⟩
    · exact ⟨59, by decide, by decide, by norm_num, by norm_num⟩
    · exact ⟨67, by decide, by decide, by norm_num, by norm_num⟩
    · exact ⟨73, by decide, by decide, by norm_num, by norm_num⟩
    · exact ⟨83, by decide, by decide, by norm_num, by norm_num⟩
    · exact ⟨97, by decide, by decide, by norm_num, by norm_num⟩
  · have hk5 : 5 ≤ k := by omega
    have h3k : 243 ≤ 3 ^ k := le_trans (by norm_num : 243 ≤ 3 ^ 5) (Nat.pow_le_pow_right (by omega) hk5)
    have hx : 118 ≤ b * 3 ^ k := by nlinarith
    obtain ⟨p, hp, hlo, hhi⟩ := rohrbach_weis_of_dusart hD hx
    have hhi' : p < (b + 1) * 3 ^ k := by
      have : 14 * (b * 3 ^ k) ≤ 13 * ((b + 1) * 3 ^ k) := by nlinarith
      omega
    have hnot3 : ¬ (3 ∣ p) := by
      intro hd
      rcases hp.eq_one_or_self_of_dvd 3 hd with h1 | h3 <;> omega
    exact ⟨p, hp, hnot3, hlo, hhi'⟩

/-- **Theorem `thm:i1c-pascal-base3-mod3-all-n`** (D3, from `Dusart2010Prop68`): for every `n ≥ 4`,
there exists a prime `p < n` with `3 ∣ v_3(C(n, p))` if and only if
`n ∉ {3^(3a+2), 2 * 3^(3a+2) : a ≥ 0} ∪ {10, 19}`. -/
theorem thm_i1c_pascal_base3_mod3_all_n (hD : Dusart2010Prop68) {n : ℕ} (hn : 4 ≤ n) :
    (∃ p, p.Prime ∧ p < n ∧ padicValNat 3 (n.choose p) % 3 = 0) ↔
    (¬ (∃ a : ℕ, n = 3 ^ (3 * a + 2)) ∧
     ¬ (∃ a : ℕ, n = 2 * 3 ^ (3 * a + 2)) ∧
     n ≠ 10 ∧ n ≠ 19) := by
  have h3p : Nat.Prime 3 := by decide
  haveI : Fact (Nat.Prime 3) := ⟨h3p⟩
  constructor
  · rintro ⟨p, hp, hlt, hv⟩
    have hfam : ∀ c a, (c = 1 ∨ c = 2) → n = c * 3 ^ (3 * a + 2) → False := by
      intro c a hc hneq
      have hc1 : 1 ≤ c := by rcases hc with rfl | rfl <;> omega
      have h3nc : ¬ (3 ∣ c) := by rcases hc with rfl | rfl <;> decide
      rcases eq_or_ne p 3 with rfl | hp3
      · have h3k : 3 < 3 ^ (3 * a + 2) := lt_of_lt_of_le (by norm_num : 3 < 3 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
        have hval := padicValNat_choose_mul_pow h3p (A := c) (z := 3 * a + 2) (B := 3) hc1 (by omega) h3k
        rw [hneq, hval, Nat.padicValNat_def, Nat.padicValNat_def, Nat.multiplicity_self (by norm_num),
          padicValNat.eq_zero_of_not_dvd h3nc, add_zero] at hv
        omega
      · have hnot3 : ¬ (3 ∣ p) := fun hd => hp3 ((hp.eq_one_or_self_of_dvd 3 hd).resolve_left (by decide)).symm
        have h3k : 1 ≤ 3 ^ (3 * a + 2) := Nat.one_le_pow _ 3 (by omega)
        have hB : p / 3 ^ (3 * a + 2) ≤ c - 1 := by
          have : p < c * 3 ^ (3 * a + 2) := by omega
          have := (Nat.div_lt_iff_lt_mul h3k).mpr this; omega
        have hp_eq : p = (p / 3 ^ (3 * a + 2)) * 3 ^ (3 * a + 2) + p % 3 ^ (3 * a + 2) := by
          rw [mul_comm]; exact (Nat.div_add_mod p _).symm
        have hrem_n3 : ¬ (3 ∣ p % 3 ^ (3 * a + 2)) := by
          have h3d : 3 ∣ 3 ^ (3 * a + 2) := dvd_pow_self 3 (by omega)
          intro hd; exact hnot3 (by rw [hp_eq]; exact dvd_add (dvd_mul_of_dvd_right h3d _) hd)
        have hrem_pos : 1 ≤ p % 3 ^ (3 * a + 2) := Nat.pos_of_ne_zero (fun h0 => hrem_n3 (by rw [h0]; exact dvd_zero 3))
        rw [hneq, hp_eq, kummer_split_zero_block h3p hc1 h3nc (by omega) hB hrem_pos (Nat.mod_lt p h3k) hrem_n3] at hv
        have h0 : padicValNat 3 ((c - 1).choose (p / 3 ^ (3 * a + 2))) = 0 := by
          have hlt3 : c - 1 < 3 ^ 1 := by rcases hc with rfl | rfl <;> omega
          rw [kummer_card h3p (b := 1) hB hlt3]
          have : ∀ m ≤ 1, ∀ b ≤ m, lowBorrows 3 1 m b = 0 := by decide
          exact this (c - 1) (by rcases hc with rfl | rfl <;> omega) _ hB
        rw [h0, add_zero] at hv; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨a, h⟩; exact hfam 1 a (Or.inl rfl) (by simpa using h)
    · rintro ⟨a, h⟩; exact hfam 2 a (Or.inr rfl) h
    · rintro rfl
      rw [kummer_card h3p (b := 3) hlt.le (by norm_num : 10 < 3 ^ 3)] at hv
      exact (by decide : ∀ p < 10, p.Prime → lowBorrows 3 3 10 p % 3 ≠ 0) p hlt hp hv
    · rintro rfl
      rw [kummer_card h3p (b := 3) hlt.le (by norm_num : 19 < 3 ^ 3)] at hv
      exact (by decide : ∀ p < 19, p.Prime → lowBorrows 3 3 19 p % 3 ≠ 0) p hlt hp hv
  · rintro ⟨hno1, hno2, hn10, hn19⟩
    let q := n / 27
    let r := n % 27
    have hr : r < 27 := Nat.mod_lt n (by omega)
    have hneq : n = q * 3 ^ 3 + r := by
      have := Nat.div_add_mod n 27; norm_num; omega
    -- Partition `r mod 27` into the paper's 4 classes:
    by_cases hr2 : r % 3 = 2
    · -- Class 1: `r % 3 = 2`, take `p = 2` -> `v_3(C(n, 2)) = 0`!
      refine ⟨2, by decide, by omega, ?_⟩
      have h2r : 2 ≤ r := by omega
      rw [hneq, (kummer_split_low h3p (k := 3) (Q := q) (r := r) (u := 2) (by norm_num; exact hr) (by norm_num)).1 h2r,
        kummer_card h3p (b := 3) h2r (by norm_num; exact hr)]
      have : ∀ r < 27, r % 3 = 2 → lowBorrows 3 3 r 2 = 0 := by decide
      rw [this r hr hr2]
    · by_cases hr3467 : r % 9 = 3 ∨ r % 9 = 4 ∨ r % 9 = 6 ∨ r % 9 = 7
      · -- Class 2: `r % 9 ∈ {3, 4, 6, 7}`, take `p = 3` -> `v_3(C(n, 3)) = 0`!
        refine ⟨3, h3p, by omega, ?_⟩
        have h3r : 3 ≤ r := by omega
        rw [hneq, (kummer_split_low h3p (k := 3) (Q := q) (r := r) (u := 3) (by norm_num; exact hr) (by norm_num)).1 h3r,
          kummer_card h3p (b := 3) h3r (by norm_num; exact hr)]
        have : ∀ r < 27, (r % 9 = 3 ∨ r % 9 = 4 ∨ r % 9 = 6 ∨ r % 9 = 7) → lowBorrows 3 3 r 3 = 0 := by decide
        rw [this r hr hr3467]
      · by_cases hr1_10_19 : r = 1 ∨ r = 10 ∨ r = 19
        · -- Class 3: `r ∈ {1, 10, 19}`
          have hq1 : 1 ≤ q := by rcases hr1_10_19 with h | h | h <;> omega
          rcases hr1_10_19 with hr1 | hr10 | hr19
          · -- `r = 1`: `p ∈ {2, 3, 19}` give `v_3(q) + 3, v_3(q) + 2, v_3(q) + 1`
            have hmod := Nat.mod_lt (padicValNat 3 q) (by omega : 0 < 3)
            have h3cases : padicValNat 3 q % 3 = 0 ∨ padicValNat 3 q % 3 = 1 ∨ padicValNat 3 q % 3 = 2 := by omega
            rcases h3cases with hv0 | hv1 | hv2
            · refine ⟨2, by decide, by omega, ?_⟩
              rw [hneq, hr1, (kummer_split_low h3p (k := 3) (Q := q) (r := 1) (u := 2) (by norm_num) (by norm_num)).2 hq1 (by omega)]
              have : lowBorrows 3 3 1 2 = 3 := by decide
              omega
            · refine ⟨3, h3p, by omega, ?_⟩
              rw [hneq, hr1, (kummer_split_low h3p (k := 3) (Q := q) (r := 1) (u := 3) (by norm_num) (by norm_num)).2 hq1 (by omega)]
              have : lowBorrows 3 3 1 3 = 2 := by decide
              omega
            · refine ⟨19, by decide, by omega, ?_⟩
              rw [hneq, hr1, (kummer_split_low h3p (k := 3) (Q := q) (r := 1) (u := 19) (by norm_num) (by norm_num)).2 hq1 (by omega)]
              have : lowBorrows 3 3 1 19 = 1 := by decide
              omega
          · -- `r = 10`: `p ∈ {11, 13, 19}` give `v_3(q) + 3, v_3(q) + 2, v_3(q) + 1`
            have h3cases : padicValNat 3 q % 3 = 0 ∨ padicValNat 3 q % 3 = 1 ∨ padicValNat 3 q % 3 = 2 := by omega
            rcases h3cases with hv0 | hv1 | hv2
            · refine ⟨11, by decide, by omega, ?_⟩
              rw [hneq, hr10, (kummer_split_low h3p (k := 3) (Q := q) (r := 10) (u := 11) (by norm_num) (by norm_num)).2 hq1 (by omega)]
              have : lowBorrows 3 3 10 11 = 3 := by decide
              omega
            · refine ⟨13, by decide, by omega, ?_⟩
              rw [hneq, hr10, (kummer_split_low h3p (k := 3) (Q := q) (r := 10) (u := 13) (by norm_num) (by norm_num)).2 hq1 (by omega)]
              have : lowBorrows 3 3 10 13 = 2 := by decide
              omega
            · refine ⟨19, by decide, by omega, ?_⟩
              rw [hneq, hr10, (kummer_split_low h3p (k := 3) (Q := q) (r := 10) (u := 19) (by norm_num) (by norm_num)).2 hq1 (by omega)]
              have : lowBorrows 3 3 10 19 = 1 := by decide
              omega
          · -- `r = 19`: `p = 19 < n` gives `v_3(C(n, 19)) = v_3(C(19, 19)) = 0`!
            refine ⟨19, by decide, by omega, ?_⟩
            rw [hneq, hr19, (kummer_split_low h3p (k := 3) (Q := q) (r := 19) (u := 19) (by norm_num) (by norm_num)).1 le_rfl,
              Nat.choose_self, Nat.padicValNat_def, padicValNat.eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 1)]
        · -- Class 4: `9 ∣ n` (`r ∈ {0, 9, 18}`). Write `n = m * 3^k` with `k ≥ 2`, `3 ∤ m`.
          have h9n : 9 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
          let k := multiplicity 3 n
          have hk2 : 2 ≤ k := (multiplicity_dvd_iff_le (by omega : n ≠ 0)).mp (by rw [show (3 ^ 2 : ℕ) = 9 by norm_num]; exact h9n)
          have hdvd : 3 ^ k ∣ n := pow_multiplicity_dvd 3 n
          rcases hdvd with ⟨m, hm⟩
          have hm_pos : 1 ≤ m := by
            by_contra h0; push_neg at h0
            have hm0 : m = 0 := by omega
            rw [hm0, mul_zero] at hm; omega
          have hm_n3 : ¬ (3 ∣ m) := by
            rintro ⟨c, rfl⟩
            have : 3 ^ (k + 1) ∣ n := ⟨c, by rw [pow_succ]; linarith⟩
            have := (multiplicity_dvd_iff_le (by omega : n ≠ 0)).mp this
            omega
          have h3k9 : 9 ≤ 3 ^ k := le_trans (by norm_num : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by omega) hk2)
          have hk_mod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
          rcases hk_mod with hk0 | hk1 | hk2_mod
          · -- `k ≡ 0 (mod 3)`: `p = 2` gives `v_3(C(n, 2)) = k ≡ 0 (mod 3)`
            refine ⟨2, by decide, by omega, ?_⟩
            have hv := padicValNat_choose_mul_pow h3p (A := m) (z := k) (B := 2) hm_pos (by omega) (by omega)
            rw [mul_comm] at hv; rw [← hm] at hv
            rw [hv, Nat.padicValNat_def, Nat.padicValNat_def, padicValNat.eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2),
              padicValNat.eq_zero_of_not_dvd hm_n3, Nat.sub_zero, add_zero]; exact hk0
          · -- `k ≡ 1 (mod 3)`: `p = 3` gives `v_3(C(n, 3)) = k - 1 ≡ 0 (mod 3)`
            refine ⟨3, h3p, by omega, ?_⟩
            have hv := padicValNat_choose_mul_pow h3p (A := m) (z := k) (B := 3) hm_pos (by omega) (by omega)
            rw [mul_comm] at hv; rw [← hm] at hv
            rw [hv, Nat.padicValNat_def, Nat.padicValNat_def, Nat.multiplicity_self (by norm_num),
              padicValNat.eq_zero_of_not_dvd hm_n3, add_zero]; omega
          · -- `k ≡ 2 (mod 3)`: `m ≥ 4` since `m ∈ {1, 2}` are excluded and `3 ∤ m`.
            have hm4 : 4 ≤ m := by
              by_contra hlt; push_neg at hlt
              have hm12 : m = 1 ∨ m = 2 := by
                have : m ≠ 3 := fun h => hm_n3 (by rw [h])
                omega
              have hk_eq : k = 3 * (k / 3) + 2 := by omega
              rcases hm12 with rfl | rfl
              · exact hno1 ⟨k / 3, by rw [← hk_eq]; rw [mul_one] at hm; exact hm⟩
              · exact hno2 ⟨k / 3, by rw [← hk_eq]; rw [mul_comm] at hm; exact hm⟩
            -- Exhibit `1 ≤ b ≤ 10`, `b < m` with `v_3(C(m - 1, b)) % 3 = 1`!
            have hex_b : ∃ b, 1 ≤ b ∧ b ≤ 10 ∧ b < m ∧ padicValNat 3 ((m - 1).choose b) % 3 = 1 := by
              rcases lt_or_ge m 28 with hmlt | hm28
              · have h := List.all_eq_true.mp checkI1cSmallM_ok m (List.mem_range.mpr hmlt)
                simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at h
                rcases h with (h1 | h2) | ⟨b, hb_mem, hb1, hlb⟩
                · omega
                · exact absurd (Nat.dvd_of_mod_eq_zero h2) hm_n3
                · rw [List.mem_range] at hb_mem
                  refine ⟨b, hb1, by omega, by omega, ?_⟩
                  rw [kummer_card h3p (b := 3) (by omega) (by norm_num; omega)]
                  exact hlb
              · let Qm := (m - 1) / 27
                let rm := (m - 1) % 27
                have hQm : 1 ≤ Qm := by omega
                have hrm : rm < 27 := Nat.mod_lt _ (by omega)
                have hrm_ne2 : rm % 3 ≠ 2 := by
                  have : m % 3 ≠ 0 := fun h0 => hm_n3 (Nat.dvd_of_mod_eq_zero h0)
                  omega
                have hmeq : m - 1 = Qm * 3 ^ 3 + rm := by
                  have := Nat.div_add_mod (m - 1) 27; norm_num; omega
                have h1 := List.all_eq_true.mp checkI1cMMod27_ok rm (List.mem_range.mpr hrm)
                simp only [Bool.or_eq_true, beq_iff_eq] at h1
                rcases h1 with h2 | hok
                · omega
                · have h2 := List.all_eq_true.mp hok (padicValNat 3 Qm % 3) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
                  rw [List.any_eq_true] at h2
                  obtain ⟨i, hi_mem, hi_ok⟩ := h2
                  rw [List.mem_range] at hi_mem
                  let b := i + 1
                  refine ⟨b, by omega, by omega, by omega, ?_⟩
                  by_cases hbr : b ≤ rm
                  · rw [if_pos hbr, beq_iff_eq] at hi_ok
                    rw [hmeq, (kummer_split_low h3p (k := 3) (Q := Qm) (r := rm) (u := b) (by norm_num; exact hrm) (by norm_num; omega)).1 hbr,
                      kummer_card h3p (b := 3) hbr (by norm_num; exact hrm)]
                    exact hi_ok
                  · rw [if_neg hbr, beq_iff_eq] at hi_ok
                    change (lowBorrows 3 3 rm b + padicValNat 3 Qm % 3) % 3 = 1 at hi_ok
                    rw [hmeq, (kummer_split_low h3p (k := 3) (Q := Qm) (r := rm) (u := b) (by norm_num; exact hrm) (by norm_num; omega)).2 hQm (by omega)]
                    rw [Nat.add_mod] at hi_ok ⊢
                    simp only [Nat.mod_mod] at hi_ok; omega
            obtain ⟨b, hb1, hb10, hbm, hvb⟩ := hex_b
            obtain ⟨p, hp, hnot3, hlo, hhi⟩ := exists_prime_base3_block10 hD hb1 hb10 hk2 (by omega) (by omega)
            have hp_div : p / 3 ^ k = b := by
              have h1 := (Nat.le_div_iff_mul_le (pow_pos h3p.pos k)).mpr (show b * 3 ^ k ≤ p by omega)
              have h2 := (Nat.div_lt_iff_lt_mul (pow_pos h3p.pos k)).mpr hhi
              omega
            have hp_eq : p = b * 3 ^ k + p % 3 ^ k := by
              have := Nat.div_add_mod p (3 ^ k); rw [hp_div, mul_comm] at this; omega
            have hrem_n3 : ¬ (3 ∣ p % 3 ^ k) := by
              have h3d : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
              intro hd; exact hnot3 (by rw [hp_eq]; exact dvd_add (dvd_mul_of_dvd_right h3d b) hd)
            have hrem_pos : 1 ≤ p % 3 ^ k := Nat.pos_of_ne_zero (fun h0 => hrem_n3 (by rw [h0]; exact dvd_zero 3))
            have hval : padicValNat 3 (n.choose p) = k + padicValNat 3 ((m - 1).choose b) := by
              rw [hm, mul_comm (3 ^ k) m, hp_eq,
                kummer_split_zero_block h3p hm_pos hm_n3 (by omega) (by omega) hrem_pos (Nat.mod_lt p (pow_pos h3p.pos k)) hrem_n3]
            refine ⟨p, hp, ?_, by rw [hval]; omega⟩
            have : (b + 1) * 3 ^ k ≤ m * 3 ^ k := Nat.mul_le_mul_right _ hbm
            rw [hm, mul_comm]; omega

end D3KummerAllN2
end DigitSums

#print axioms DigitSums.D3KummerAllN2.thm_i1b_pascal_mod4_all_n
#print axioms DigitSums.D3KummerAllN2.thm_i1c_pascal_base3_mod3_all_n
