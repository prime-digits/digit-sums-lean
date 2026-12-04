import DigitSums.D3KummerMod3

/-!
# D3 Every-n Theorems, Part 4: The K1 Theorems (`thm:k1-odd-base7-all-n` & `thm:k1-base2-mod5-all-n`)

Formalizes the two K1 all-`n` theorems of V2 (Pascal; source D3 `primes_in_pascals_triangle.tex`),
both using only the single published analytic input `DigitSums.PrimeGaps.Dusart2010Prop68`
(via `PrimeGaps.rohrbach_weis_of_dusart` and `PrimeGaps.dusart_17_16`):

1. `thm_k1_odd_base7_all_n`: Theorem `thm:k1-odd-base7-all-n` (odd `v_7(C(n, p))` for all `n ≥ 3`).
2. `thm_k1_base2_mod5_all_n`: Theorem `thm:k1-base2-mod5-all-n` (`5 ∣ v_2(C(n, p))` for all `n ≥ 4`).
-/

namespace DigitSums
namespace D3KummerK1

open Finset PrimeGaps D3KummerAllN1 D3KummerMod3

/-! ### 1. `thm:k1-odd-base7-all-n` (Odd `v_7(C(n, p))`) -/

private def primesLt49 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

private lemma primesLt49_spec : ∀ p ∈ primesLt49, p.Prime ∧ p < 49 := by
  intro p hp
  simp only [primesLt49, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> exact ⟨by norm_num, by omega⟩

private def isK1Base7ExcLt49 (n : ℕ) : Bool :=
  n < 3 || ([3, 4, 5, 6, 12, 13, 20, 27, 34, 41, 48] : List ℕ).contains n

private def checkK1Base7Small : Bool :=
  (List.range 49).all fun n =>
    isK1Base7ExcLt49 n || primesLt49.any fun p => p < n && lowBorrows 7 2 n p % 2 == 1

private lemma checkK1Base7Small_ok : checkK1Base7Small = true := by decide

private def checkK1Base7Res49 : Bool :=
  (List.range 49).all fun r =>
    r % 7 == 6 ||
    (List.range 2).all fun vQ =>
      primesLt49.any fun p =>
        (if p ≤ r then lowBorrows 7 2 r p else lowBorrows 7 2 r p + vQ) % 2 == 1

private lemma checkK1Base7Res49_ok : checkK1Base7Res49 = true := by decide

private def checkK1Base7MMod49 : Bool :=
  (List.range 49).all fun r =>
    r % 7 == 6 ||
    (List.range 2).all fun vQ =>
      (List.range 10).any fun i =>
        let k := i + 1
        (if k ≤ r then lowBorrows 7 2 r k else lowBorrows 7 2 r k + vQ) % 2 == 1

private lemma checkK1Base7MMod49_ok : checkK1Base7MMod49 = true := by decide

private def checkK1Base7SmallM : Bool :=
  (List.range 49).all fun M =>
    M < 7 || M % 7 == 6 ||
    (List.range (min M 11)).any fun k => 1 ≤ k && lowBorrows 7 2 M k % 2 == 1

private lemma checkK1Base7SmallM_ok : checkK1Base7SmallM = true := by decide

private lemma exists_prime_base7_block10 (hD : Dusart2010Prop68) {k j0 : ℕ}
    (hk1 : 1 ≤ k) (hk10 : k ≤ 10) (hj0 : 1 ≤ j0) :
    ∃ p, p.Prime ∧ k * 7 ^ j0 < p ∧ p < (k + 1) * 7 ^ j0 := by
  rcases lt_or_ge j0 3 with hlt3 | hj3
  · have hj12 : j0 = 1 ∨ j0 = 2 := by omega
    rcases hj12 with rfl | rfl
    · have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
    · have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨101, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨149, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨197, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨251, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨307, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨347, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨397, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨443, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨491, by norm_num, by norm_num, by norm_num⟩
  · have h7j : 343 ≤ 7 ^ j0 := le_trans (by norm_num : 343 ≤ 7 ^ 3) (Nat.pow_le_pow_right (by omega) hj3)
    have hx : 118 ≤ k * 7 ^ j0 := by nlinarith
    obtain ⟨p, hp, hlo, hhi⟩ := rohrbach_weis_of_dusart hD hx
    have hhi' : p < (k + 1) * 7 ^ j0 := by
      have : 14 * (k * 7 ^ j0) ≤ 13 * ((k + 1) * 7 ^ j0) := by nlinarith
      omega
    exact ⟨p, hp, hlo, hhi'⟩

/-- **Theorem `thm:k1-odd-base7-all-n`** (D3, from `Dusart2010Prop68`): for every `n ≥ 3`,
there exists a prime `p < n` with `Odd (padicValNat 7 (n.choose p))` if and only if
`n ∉ {d * 7^k - 1 : 1 ≤ d ≤ 6, k ≥ 1} ∪ {3, 4, 5, 12}`. -/
theorem thm_k1_odd_base7_all_n (hD : Dusart2010Prop68) {n : ℕ} (hn : 3 ≤ n) :
    (∃ p, p.Prime ∧ p < n ∧ Odd (padicValNat 7 (n.choose p))) ↔
    (¬ (∃ d k, 1 ≤ d ∧ d ≤ 6 ∧ 1 ≤ k ∧ n = d * 7 ^ k - 1) ∧
     n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 5 ∧ n ≠ 12) := by
  have h7p : Nat.Prime 7 := by decide
  haveI : Fact (Nat.Prime 7) := ⟨h7p⟩
  constructor
  · rintro ⟨p, hp, hlt, hodd⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨d, k, hd1, hd6, hk1, rfl⟩
      have h0 := padicValNat_choose_special_eq_zero h7p hd1 (by omega) hlt.le
      rw [h0] at hodd; exact Nat.not_odd_zero hodd
    · rintro rfl; rw [kummer_card h7p (b := 2) hlt.le (by norm_num)] at hodd
      have := (by decide : ∀ p < 3, p.Prime → lowBorrows 7 2 3 p % 2 = 0) p hlt hp
      rcases hodd with ⟨t, ht⟩; omega
    · rintro rfl; rw [kummer_card h7p (b := 2) hlt.le (by norm_num)] at hodd
      have := (by decide : ∀ p < 4, p.Prime → lowBorrows 7 2 4 p % 2 = 0) p hlt hp
      rcases hodd with ⟨t, ht⟩; omega
    · rintro rfl; rw [kummer_card h7p (b := 2) hlt.le (by norm_num)] at hodd
      have := (by decide : ∀ p < 5, p.Prime → lowBorrows 7 2 5 p % 2 = 0) p hlt hp
      rcases hodd with ⟨t, ht⟩; omega
    · rintro rfl; rw [kummer_card h7p (b := 2) hlt.le (by norm_num)] at hodd
      have := (by decide : ∀ p < 12, p.Prime → lowBorrows 7 2 12 p % 2 = 0) p hlt hp
      rcases hodd with ⟨t, ht⟩; omega
  · rintro ⟨hno_fam, hn3, hn4, hn5, hn12⟩
    rcases lt_or_ge n 49 with hlt49 | hn49
    · have h := List.all_eq_true.mp checkK1Base7Small_ok n (List.mem_range.mpr hlt49)
      rw [Bool.or_eq_true] at h
      rcases h with hexc | hok
      · exfalso
        unfold isK1Base7ExcLt49 at hexc
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem, List.mem_cons,
          List.not_mem_nil, or_false] at hexc
        rcases hexc with hlt3 | hexc
        · omega
        · rcases hexc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hn3 rfl
          · exact hn4 rfl
          · exact hn5 rfl
          · exact hno_fam ⟨1, 1, by omega, by omega, by omega, by norm_num⟩
          · exact hn12 rfl
          · exact hno_fam ⟨2, 1, by omega, by omega, by omega, by norm_num⟩
          · exact hno_fam ⟨3, 1, by omega, by omega, by omega, by norm_num⟩
          · exact hno_fam ⟨4, 1, by omega, by omega, by omega, by norm_num⟩
          · exact hno_fam ⟨5, 1, by omega, by omega, by omega, by norm_num⟩
          · exact hno_fam ⟨6, 1, by omega, by omega, by omega, by norm_num⟩
          · exact hno_fam ⟨1, 2, by omega, by omega, by omega, by norm_num⟩
      · rw [List.any_eq_true] at hok
        obtain ⟨p, hp_mem, hp_ok⟩ := hok
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp_ok
        refine ⟨p, (primesLt49_spec p hp_mem).1, hp_ok.1, ?_⟩
        rw [kummer_card h7p (b := 2) hp_ok.1.le (by norm_num; exact hlt49)]
        exact Nat.odd_iff.mpr hp_ok.2
    · -- `n ≥ 49`: split on `n % 7 ≠ 6` vs `n % 7 = 6`
      by_cases hmod6 : n % 7 = 6
      · -- Case 2: `n % 7 = 6`, so `j0 := multiplicity 7 (n + 1) ≥ 1`, `n = M * 7^j0 + (7^j0 - 1)`, `7 ∤ (M + 1)`.
        let j0 := multiplicity 7 (n + 1)
        have hj0 : 1 ≤ j0 := (multiplicity_dvd_iff_le (show n + 1 ≠ 0 by omega)).mp
          (by rw [pow_one]; exact Nat.dvd_of_mod_eq_zero (by omega))
        have hdvd : 7 ^ j0 ∣ n + 1 := pow_multiplicity_dvd 7 (n + 1)
        rcases hdvd with ⟨m, hm⟩
        have hm_pos : 1 ≤ m := by
          by_contra h0; push_neg at h0
          have hm0 : m = 0 := by omega
          rw [hm0, mul_zero] at hm; omega
        have h7nm : ¬ (7 ∣ m) := by
          rintro ⟨c, rfl⟩
          have : 7 ^ (j0 + 1) ∣ n + 1 := ⟨c, by rw [pow_succ]; linarith⟩
          have := (multiplicity_dvd_iff_le (show n + 1 ≠ 0 by omega)).mp this
          omega
        let M := m - 1
        have hM7 : 7 ≤ M := by
          by_contra hlt; push_neg at hlt
          have hM_ne6 : M ≠ 6 := fun h => h7nm (by omega : 7 ∣ m)
          have hM_ne0 : M ≠ 0 := by
            intro h0
            have hm1 : m = 1 := by omega
            exact hno_fam ⟨1, j0, by omega, by omega, hj0, by rw [hm1, mul_one] at hm; omega⟩
          have hm_le6 : m ≤ 6 := by omega
          exact hno_fam ⟨m, j0, hm_pos, hm_le6, hj0, by rw [mul_comm] at hm; omega⟩
        have hM_mod : M % 7 ≠ 6 := by
          have : m % 7 ≠ 0 := fun h0 => h7nm (Nat.dvd_of_mod_eq_zero h0)
          omega
        have hneq_M : n = M * 7 ^ j0 + (7 ^ j0 - 1) := by
          have h7j : 1 ≤ 7 ^ j0 := Nat.one_le_pow j0 7 (by omega)
          have h1 : n + 1 = m * 7 ^ j0 := by rw [hm, mul_comm]
          have h2 : m * 7 ^ j0 = M * 7 ^ j0 + 7 ^ j0 := by
            rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hm_pos]
          omega
        -- Find `1 ≤ k ≤ 10`, `k < M` with `v_7(C(M, k)) % 2 = 1`:
        have hex_k : ∃ k, 1 ≤ k ∧ k ≤ 10 ∧ k < M ∧ padicValNat 7 (M.choose k) % 2 = 1 := by
          rcases lt_or_ge M 49 with hMlt | hM49
          · have h := List.all_eq_true.mp checkK1Base7SmallM_ok M (List.mem_range.mpr hMlt)
            simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at h
            rcases h with (h1 | h2) | ⟨k, hk_mem, hk1, hlb⟩
            · omega
            · omega
            · rw [List.mem_range] at hk_mem
              refine ⟨k, hk1, by omega, by omega, ?_⟩
              rw [kummer_card h7p (b := 2) (by omega) (by norm_num; exact hMlt)]
              exact hlb
          · let Qm := M / 49
            let rm := M % 49
            have hQm : 1 ≤ Qm := by omega
            have hrm : rm < 49 := Nat.mod_lt _ (by omega)
            have hMeq : M = Qm * 7 ^ 2 + rm := by
              have := Nat.div_add_mod M 49; norm_num; omega
            have h1 := List.all_eq_true.mp checkK1Base7MMod49_ok rm (List.mem_range.mpr hrm)
            simp only [Bool.or_eq_true, beq_iff_eq] at h1
            rcases h1 with h6 | hok
            · omega
            · have h2 := List.all_eq_true.mp hok (padicValNat 7 Qm % 2) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
              rw [List.any_eq_true] at h2
              obtain ⟨i, hi_mem, hi_ok⟩ := h2
              rw [List.mem_range] at hi_mem
              let k := i + 1
              refine ⟨k, by omega, by omega, by omega, ?_⟩
              by_cases hkr : k ≤ rm
              · rw [if_pos hkr, beq_iff_eq] at hi_ok
                rw [hMeq, (kummer_split_low h7p (k := 2) (Q := Qm) (r := rm) (u := k) (by norm_num; exact hrm) (by norm_num; omega)).1 hkr,
                  kummer_card h7p (b := 2) hkr (by norm_num; exact hrm)]
                exact hi_ok
              · rw [if_neg hkr, beq_iff_eq] at hi_ok
                change (lowBorrows 7 2 rm k + padicValNat 7 Qm % 2) % 2 = 1 at hi_ok
                rw [hMeq, (kummer_split_low h7p (k := 2) (Q := Qm) (r := rm) (u := k) (by norm_num; exact hrm) (by norm_num; omega)).2 hQm (by omega)]
                rw [Nat.add_mod] at hi_ok ⊢
                simp only [Nat.mod_mod] at hi_ok; omega
        obtain ⟨k, hk1, hk10, hkM, hvk⟩ := hex_k
        obtain ⟨p, hp, hlo, hhi⟩ := exists_prime_base7_block10 hD hk1 hk10 hj0
        have hp_div : p / 7 ^ j0 = k := by
          have h1 := (Nat.le_div_iff_mul_le (pow_pos h7p.pos j0)).mpr (show k * 7 ^ j0 ≤ p by omega)
          have h2 := (Nat.div_lt_iff_lt_mul (pow_pos h7p.pos j0)).mpr hhi
          omega
        have hp_eq : p = k * 7 ^ j0 + p % 7 ^ j0 := by
          have := Nat.div_add_mod p (7 ^ j0); rw [hp_div, mul_comm] at this; omega
        have hval : padicValNat 7 (n.choose p) = padicValNat 7 (M.choose k) := by
          rw [hneq_M, hp_eq, kummer_split_allmax h7p (Nat.mod_lt p (pow_pos h7p.pos j0)) hkM.le]
        refine ⟨p, hp, ?_, by rw [hval]; exact Nat.odd_iff.mpr hvk⟩
        have : (k + 1) * 7 ^ j0 ≤ M * 7 ^ j0 := Nat.mul_le_mul_right _ hkM
        omega
      · -- Case 1: `n % 7 ≠ 6`: mod-49 residue check
        let Q := n / 49
        let r := n % 49
        have hQ : 1 ≤ Q := by omega
        have hr : r < 49 := Nat.mod_lt n (by omega)
        have hneq : n = Q * 7 ^ 2 + r := by
          have := Nat.div_add_mod n 49; norm_num; omega
        have h1 := List.all_eq_true.mp checkK1Base7Res49_ok r (List.mem_range.mpr hr)
        simp only [Bool.or_eq_true, beq_iff_eq] at h1
        rcases h1 with h6 | hok
        · omega
        · have h2 := List.all_eq_true.mp hok (padicValNat 7 Q % 2) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
          rw [List.any_eq_true] at h2
          obtain ⟨p, hp_mem, hp_ok⟩ := h2
          obtain ⟨hp, hplt⟩ := primesLt49_spec p hp_mem
          refine ⟨p, hp, by omega, ?_⟩
          by_cases hpr : p ≤ r
          · rw [if_pos hpr, beq_iff_eq] at hp_ok
            rw [hneq, (kummer_split_low h7p (k := 2) (Q := Q) (r := r) (u := p) (by norm_num; exact hr) (by norm_num; exact hplt)).1 hpr,
              kummer_card h7p (b := 2) hpr (by norm_num; exact hr)]
            exact Nat.odd_iff.mpr hp_ok
          · rw [if_neg hpr, beq_iff_eq] at hp_ok
            rw [hneq, (kummer_split_low h7p (k := 2) (Q := Q) (r := r) (u := p) (by norm_num; exact hr) (by norm_num; exact hplt)).2 hQ (by omega)]
            exact Nat.odd_iff.mpr (by rw [Nat.add_mod] at hp_ok ⊢; simp only [Nat.mod_mod] at hp_ok; omega)

/-! ### 2. `thm:k1-base2-mod5-all-n` (`5 ∣ v_2(C(n, p))`) -/

private def primesLt512 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
   97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
   191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
   283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397,
   401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509]

private lemma primesLt512_spec : ∀ p ∈ primesLt512, p.Prime ∧ p < 512 := by
  intro p hp
  simp only [primesLt512, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by omega⟩

private def isK1Mod5ExcLt512 (n : ℕ) : Bool :=
  n < 4 || ([4, 5, 8, 9, 12, 16, 17, 20, 24, 28, 33, 41, 128, 256, 384] : List ℕ).contains n

private def checkK1Mod5SmallAux (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all fun i =>
    let n := lo + i
    isK1Mod5ExcLt512 n || primesLt512.any fun p => p < n && lowBorrows 2 9 n p % 5 == 0

set_option maxRecDepth 2000 in
private lemma checkK1Mod5Small1 : checkK1Mod5SmallAux 0 256 = true := by decide

set_option maxRecDepth 2000 in
private lemma checkK1Mod5Small2 : checkK1Mod5SmallAux 256 512 = true := by decide

private def checkK1Mod5ResAux (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all fun i =>
    let r := lo + i
    r % 128 == 0 ||
    (List.range 5).all fun vQ =>
      primesLt512.any fun p =>
        (if p ≤ r then lowBorrows 2 9 r p else lowBorrows 2 9 r p + vQ) % 5 == 0

set_option maxRecDepth 2000 in
private lemma checkK1Mod5Res1 : checkK1Mod5ResAux 0 256 = true := by decide

set_option maxRecDepth 2000 in
private lemma checkK1Mod5Res2 : checkK1Mod5ResAux 256 512 = true := by decide

private def checkK1Mod5KMod32 : Bool :=
  ([1, 2, 3] : List ℕ).all fun t =>
    (List.range 16).all fun j =>
      let r := 2 * j
      (List.range 5).all fun vQ =>
        (List.range 16).any fun i =>
          let q := i + 1
          (if q ≤ r then lowBorrows 2 5 r q else lowBorrows 2 5 r q + vQ) % 5 == t

private lemma checkK1Mod5KMod32_ok : checkK1Mod5KMod32 = true := by decide

private def checkK1Mod5SmallK : Bool :=
  ([1, 2, 3] : List ℕ).all fun t =>
    let kmin := if t == 1 then 3 else if t == 2 then 5 else 9
    (List.range 16).all fun j =>
      let k := 2 * j + 1
      k < kmin ||
      (List.range (min k 17)).any fun q => 1 ≤ q && lowBorrows 2 5 (k - 1) q % 5 == t

private lemma checkK1Mod5SmallK_ok : checkK1Mod5SmallK = true := by decide

private lemma exists_odd_prime_pow2_block16 (hD : Dusart2010Prop68) {q s : ℕ}
    (hq1 : 1 ≤ q) (hq16 : q ≤ 16) (hs : 7 ≤ s) :
    ∃ p, p.Prime ∧ p % 2 = 1 ∧ q * 2 ^ s < p ∧ p < (q + 1) * 2 ^ s := by
  have h2s : 128 ≤ 2 ^ s := le_trans (by norm_num : 128 ≤ 2 ^ 7) (Nat.pow_le_pow_right (by omega) hs)
  rcases le_or_gt q 12 with hq12 | hq13
  · -- `1 ≤ q ≤ 12`, `s ≥ 7`: `q * 2^s ≥ 128 ≥ 118` and `14 * q ≤ 13 * (q + 1)`, so Rohrbach–Weis applies!
    have hx : 118 ≤ q * 2 ^ s := by nlinarith
    obtain ⟨p, hp, hlo, hhi⟩ := rohrbach_weis_of_dusart hD hx
    have hhi' : p < (q + 1) * 2 ^ s := by
      have : 14 * (q * 2 ^ s) ≤ 13 * ((q + 1) * 2 ^ s) := by nlinarith
      omega
    have hodd : p % 2 = 1 := by
      have hp2 : p ≠ 2 := by omega
      rcases Nat.mod_two_eq_zero_or_one p with he | ho
      · exfalso; rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero he) with h1 | h2 <;> omega
      · exact ho
    exact ⟨p, hp, hodd, hlo, hhi'⟩
  · -- `13 ≤ q ≤ 16`: for `s ≥ 15`, `q * 2^s ≥ 13 * 32768 = 425984 ≥ 396738`, so `dusart_17_16` applies!
    rcases lt_or_ge s 15 with hslt | hs15
    · -- Direct witnesses for `7 ≤ s ≤ 14`, `13 ≤ q ≤ 16`
      have hs_cases : s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 := by omega
      have hq_cases : q = 13 ∨ q = 14 ∨ q = 15 ∨ q = 16 := by omega
      rcases hs_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hq_cases with rfl | rfl | rfl | rfl
      · exact ⟨1667, by norm_num, by decide, by norm_num, by norm_num⟩
      · exact ⟨1801, by norm_num, by decide, by norm_num, by norm_num⟩
      · exact ⟨1931, by norm_num, by decide, by norm_num, by norm_num⟩
      · exact ⟨2053, by norm_num, by decide, by norm_num, by norm_num⟩
      · exact ⟨3329, by norm_num, by decide, by norm_num, by norm_num⟩
      · exact ⟨3593, by norm_num, by decide, by norm_num, by norm_num⟩
      · exact ⟨3847, by norm_num, by decide, by norm_num, by norm_num⟩
      · exact ⟨4099, by norm_num, by decide, by norm_num, by norm_num⟩
      · exact ⟨6659, by norm_num, by decide, by norm_num, by norm_num⟩
      · exact ⟨7177, by norm_num, by decide, by norm_num, by norm_num⟩
      · exact ⟨7681, by norm_num, by decide, by norm_num, by norm_num⟩
      · exact ⟨8209, by norm_num, by decide, by norm_num, by norm_num⟩
      · exact ⟨13313, by norm_num, by decide, by norm_num, by norm_num⟩
      · exact ⟨14341, by norm_num, by decide, by norm_num, by norm_num⟩
      · exact ⟨15361, by norm_num, by decide, by norm_num, by norm_num⟩
      · exact ⟨16411, by norm_num, by decide, by norm_num, by norm_num⟩
      · exact ⟨26627, by norm_num, by decide, by norm_num, by norm_num⟩
      · exact ⟨28687, by norm_num, by decide, by norm_num, by norm_num⟩
      · exact ⟨30727, by norm_num, by decide, by norm_num, by norm_num⟩
      · exact ⟨32771, by norm_num, by decide, by norm_num, by norm_num⟩
      · exact ⟨53267, by norm_num, by decide, by norm_num, by norm_num⟩
      · exact ⟨57347, by norm_num, by decide, by norm_num, by norm_num⟩
      · exact ⟨61441, by norm_num, by decide, by norm_num, by norm_num⟩
      · exact ⟨65537, by norm_num, by decide, by norm_num, by norm_num⟩
      · exact ⟨106501, by norm_num, by decide, by norm_num, by norm_num⟩
      · exact ⟨114689, by norm_num, by decide, by norm_num, by norm_num⟩
      · exact ⟨122887, by norm_num, by decide, by norm_num, by norm_num⟩
      · exact ⟨131101, by norm_num, by decide, by norm_num, by norm_num⟩
      · exact ⟨212999, by norm_num, by decide, by norm_num, by norm_num⟩
      · exact ⟨229393, by norm_num, by decide, by norm_num, by norm_num⟩
      · exact ⟨245771, by norm_num, by decide, by norm_num, by norm_num⟩
      · exact ⟨262147, by norm_num, by decide, by norm_num, by norm_num⟩
    · have h2s15 : 32768 ≤ 2 ^ s := le_trans (by norm_num : 32768 ≤ 2 ^ 15) (Nat.pow_le_pow_right (by omega) hs15)
      have hx : 396738 ≤ q * 2 ^ s := by nlinarith
      obtain ⟨p, hp, hlo, hhi⟩ := dusart_17_16 hD hx
      have hhi' : p < (q + 1) * 2 ^ s := by
        have : 17 * (q * 2 ^ s) ≤ 16 * ((q + 1) * 2 ^ s) := by nlinarith
        omega
      have hodd : p % 2 = 1 := by
        have hp2 : p ≠ 2 := by omega
        rcases Nat.mod_two_eq_zero_or_one p with he | ho
        · exfalso; rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero he) with h1 | h2 <;> omega
        · exact ho
      exact ⟨p, hp, hodd, hlo, hhi'⟩

/-- **Theorem `thm:k1-base2-mod5-all-n`** (D3, from `Dusart2010Prop68`): for every `n ≥ 4`,
there exists a prime `p < n` with `5 ∣ v_2(C(n, p))` if and only if
`n ∉ {d * 2^(5a + 2) : 1 ≤ d ≤ 7, a ≥ 0} ∪ {5, 9, 17, 33, 41}`. -/
theorem thm_k1_base2_mod5_all_n (hD : Dusart2010Prop68) {n : ℕ} (hn : 4 ≤ n) :
    (∃ p, p.Prime ∧ p < n ∧ padicValNat 2 (n.choose p) % 5 = 0) ↔
    (¬ (∃ d a, 1 ≤ d ∧ d ≤ 7 ∧ n = d * 2 ^ (5 * a + 2)) ∧
     n ≠ 5 ∧ n ≠ 9 ∧ n ≠ 17 ∧ n ≠ 33 ∧ n ≠ 41) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · rintro ⟨p, hp, hlt, hv⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨d, a, hd1, hd7, rfl⟩
      -- Write `d * 2^(5a+2) = k * 2^s` with `k` odd:
      -- `d ∈ {1,3,5,7}` -> `(s = 5a+2, k = d)`, `d ∈ {2,6}` -> `(s = 5a+3, k = d/2)`, `d = 4` -> `(s = 5a+4, k = 1)`.
      have hcase : ∃ k s, k % 2 = 1 ∧ 2 ≤ s ∧ d * 2 ^ (5 * a + 2) = k * 2 ^ s ∧
          ((s % 5 = 2 ∧ k ≤ 7) ∨ (s % 5 = 3 ∧ k ≤ 3) ∨ (s % 5 = 4 ∧ k = 1)) := by
        have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
        rcases hd_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, 5 * a + 2, by omega, by omega, rfl, Or.inl ⟨by omega, by omega⟩⟩
        · exact ⟨1, 5 * a + 3, by omega, by omega, by rw [one_mul, pow_succ']; ring, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
        · exact ⟨3, 5 * a + 2, by omega, by omega, rfl, Or.inl ⟨by omega, by omega⟩⟩
        · exact ⟨1, 5 * a + 4, by omega, by omega, by rw [one_mul, pow_succ', pow_succ']; ring, Or.inr (Or.inr ⟨by omega, rfl⟩)⟩
        · exact ⟨5, 5 * a + 2, by omega, by omega, rfl, Or.inl ⟨by omega, by omega⟩⟩
        · exact ⟨3, 5 * a + 3, by omega, by omega, by rw [pow_succ']; ring, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
        · exact ⟨7, 5 * a + 2, by omega, by omega, rfl, Or.inl ⟨by omega, by omega⟩⟩
      obtain ⟨k, s, hkodd, hs2, hks, hbound⟩ := hcase
      rw [hks] at hlt hv
      have h2nk : ¬ (2 ∣ k) := fun hd => by obtain ⟨c, rfl⟩ := hd; omega
      rcases eq_or_ne p 2 with rfl | hp2
      · have h2s : 2 < 2 ^ s := lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by omega) hs2)
        have hval := padicValNat_choose_mul_pow Nat.prime_two (A := k) (z := s) (B := 2) (by omega) (by omega) h2s
        rw [hval, Nat.padicValNat_def, Nat.padicValNat_def, Nat.multiplicity_self (by norm_num),
          padicValNat.eq_zero_of_not_dvd h2nk, add_zero] at hv
        rcases hbound with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      · have hnot2 : ¬ (2 ∣ p) := fun hd => hp2 ((hp.eq_one_or_self_of_dvd 2 hd).resolve_left (by decide)).symm
        have h2s : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by omega)
        have hB : p / 2 ^ s ≤ k - 1 := by
          have := (Nat.div_lt_iff_lt_mul h2s).mpr hlt; omega
        have hp_eq : p = (p / 2 ^ s) * 2 ^ s + p % 2 ^ s := by
          rw [mul_comm]; exact (Nat.div_add_mod p (2 ^ s)).symm
        have hrem_odd : ¬ (2 ∣ p % 2 ^ s) := by
          have h2d : 2 ∣ 2 ^ s := dvd_pow_self 2 (by omega)
          intro hd; exact hnot2 (by rw [hp_eq]; exact dvd_add (dvd_mul_of_dvd_right h2d _) hd)
        have hrem_pos : 1 ≤ p % 2 ^ s := Nat.pos_of_ne_zero (fun h0 => hrem_odd (by rw [h0]; exact dvd_zero 2))
        rw [hp_eq, kummer_split_zero_block Nat.prime_two (by omega) h2nk (by omega) hB hrem_pos (Nat.mod_lt p h2s) hrem_odd] at hv
        rcases hbound with ⟨hsmod, hk7⟩ | ⟨hsmod, hk3⟩ | ⟨hsmod, rfl⟩
        · have hle2 : padicValNat 2 ((k - 1).choose (p / 2 ^ s)) ≤ 2 := by
            rw [kummer_card Nat.prime_two (b := 3) hB (by norm_num; omega)]
            have : ∀ m < 8, m % 2 = 0 → ∀ b ≤ m, lowBorrows 2 3 m b ≤ 2 := by decide
            exact this (k - 1) (by omega) (by omega) _ hB
          omega
        · have hle1 : padicValNat 2 ((k - 1).choose (p / 2 ^ s)) ≤ 1 := by
            rw [kummer_card Nat.prime_two (b := 2) hB (by norm_num; omega)]
            have : ∀ m < 4, m % 2 = 0 → ∀ b ≤ m, lowBorrows 2 2 m b ≤ 1 := by decide
            exact this (k - 1) (by omega) (by omega) _ hB
          omega
        · have hB0 : p / 2 ^ s = 0 := Nat.eq_zero_of_le_zero hB
          rw [hB0, Nat.sub_self, Nat.choose_self, Nat.padicValNat_def, padicValNat.eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 1)] at hv
          omega
    · rintro rfl; rw [kummer_card Nat.prime_two (b := 3) hlt.le (by norm_num)] at hv
      exact (by decide : ∀ p < 5, p.Prime → lowBorrows 2 3 5 p % 5 ≠ 0) p hlt hp hv
    · rintro rfl; rw [kummer_card Nat.prime_two (b := 4) hlt.le (by norm_num)] at hv
      exact (by decide : ∀ p < 9, p.Prime → lowBorrows 2 4 9 p % 5 ≠ 0) p hlt hp hv
    · rintro rfl; rw [kummer_card Nat.prime_two (b := 5) hlt.le (by norm_num)] at hv
      exact (by decide : ∀ p < 17, p.Prime → lowBorrows 2 5 17 p % 5 ≠ 0) p hlt hp hv
    · rintro rfl; rw [kummer_card Nat.prime_two (b := 6) hlt.le (by norm_num)] at hv
      exact (by decide : ∀ p < 33, p.Prime → lowBorrows 2 6 33 p % 5 ≠ 0) p hlt hp hv
    · rintro rfl; rw [kummer_card Nat.prime_two (b := 6) hlt.le (by norm_num)] at hv
      exact (by decide : ∀ p < 41, p.Prime → lowBorrows 2 6 41 p % 5 ≠ 0) p hlt hp hv
  · rintro ⟨hno_fam, hn5, hn9, hn17, hn33, hn41⟩
    rcases lt_or_ge n 512 with hlt512 | hn512
    · -- Direct finite verification for `4 ≤ n < 512`
      have hsmall : isK1Mod5ExcLt512 n = true ∨
          (primesLt512.any fun p => p < n && lowBorrows 2 9 n p % 5 == 0) = true := by
        rcases lt_or_ge n 256 with hlt256 | hn256
        · have h := List.all_eq_true.mp checkK1Mod5Small1 n (List.mem_range.mpr (by omega))
          simpa [Bool.or_eq_true] using h
        · have h := List.all_eq_true.mp checkK1Mod5Small2 (n - 256) (List.mem_range.mpr (by omega))
          have heq : 256 + (n - 256) = n := by omega
          simpa [heq, Bool.or_eq_true] using h
      rcases hsmall with hexc | hok
      · exfalso
        unfold isK1Mod5ExcLt512 at hexc
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem, List.mem_cons,
          List.not_mem_nil, or_false] at hexc
        rcases hexc with hlt4 | hexc
        · omega
        · rcases hexc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hno_fam ⟨1, 0, by omega, by omega, by norm_num⟩
          · exact hn5 rfl
          · exact hno_fam ⟨2, 0, by omega, by omega, by norm_num⟩
          · exact hn9 rfl
          · exact hno_fam ⟨3, 0, by omega, by omega, by norm_num⟩
          · exact hno_fam ⟨4, 0, by omega, by omega, by norm_num⟩
          · exact hn17 rfl
          · exact hno_fam ⟨5, 0, by omega, by omega, by norm_num⟩
          · exact hno_fam ⟨6, 0, by omega, by omega, by norm_num⟩
          · exact hno_fam ⟨7, 0, by omega, by omega, by norm_num⟩
          · exact hn33 rfl
          · exact hn41 rfl
          · exact hno_fam ⟨1, 1, by omega, by omega, by norm_num⟩
          · exact hno_fam ⟨2, 1, by omega, by omega, by norm_num⟩
          · exact hno_fam ⟨3, 1, by omega, by omega, by norm_num⟩
      · rw [List.any_eq_true] at hok
        obtain ⟨p, hp_mem, hp_ok⟩ := hok
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp_ok
        refine ⟨p, (primesLt512_spec p hp_mem).1, hp_ok.1, ?_⟩
        rw [kummer_card Nat.prime_two (b := 9) hp_ok.1.le (by norm_num; exact hlt512)]
        exact hp_ok.2
    · -- `n ≥ 512`: split on `128 ∣ n` vs `128 ∤ n`
      by_cases h128 : n % 128 = 0
      · -- Case 2: `128 ∣ n`. Write `n = k * 2^s` with `s ≥ 7`, `k` odd.
        let s := multiplicity 2 n
        have hs7 : 7 ≤ s := (multiplicity_dvd_iff_le (by omega : n ≠ 0)).mp
          (by rw [show (2 ^ 7 : ℕ) = 128 by norm_num]; exact Nat.dvd_of_mod_eq_zero h128)
        have hdvd : 2 ^ s ∣ n := pow_multiplicity_dvd 2 n
        rcases hdvd with ⟨k, hk⟩
        have hk_pos : 1 ≤ k := by
          by_contra h0; push_neg at h0
          have hk0 : k = 0 := by omega
          rw [hk0, mul_zero] at hk; omega
        have hk_odd : ¬ (2 ∣ k) := by
          rintro ⟨c, rfl⟩
          have : 2 ^ (s + 1) ∣ n := ⟨c, by rw [pow_succ]; linarith⟩
          have := (multiplicity_dvd_iff_le (by omega : n ≠ 0)).mp this
          omega
        have hk_mod2 : k % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
          · exact absurd (Nat.dvd_of_mod_eq_zero h0) hk_odd
          · exact h1
        have h2s : 128 ≤ 2 ^ s := le_trans (by norm_num : 128 ≤ 2 ^ 7) (Nat.pow_le_pow_right (by omega) hs7)
        have hs_mod : s % 5 = 0 ∨ s % 5 = 1 ∨ s % 5 = 2 ∨ s % 5 = 3 ∨ s % 5 = 4 := by omega
        rcases hs_mod with hs0 | hs1 | hs234
        · -- `s ≡ 0 (mod 5)`: `p = 3` gives `v_2(C(n, 3)) = s ≡ 0 (mod 5)`
          refine ⟨3, by decide, by omega, ?_⟩
          have hv := padicValNat_choose_mul_pow Nat.prime_two (A := k) (z := s) (B := 3) hk_pos (by omega) (by omega)
          rw [mul_comm] at hv; rw [← hk] at hv
          rw [hv, Nat.padicValNat_def, Nat.padicValNat_def, padicValNat.eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3),
            padicValNat.eq_zero_of_not_dvd hk_odd, Nat.sub_zero, add_zero]; exact hs0
        · -- `s ≡ 1 (mod 5)`: `p = 2` gives `v_2(C(n, 2)) = s - 1 ≡ 0 (mod 5)`
          refine ⟨2, Nat.prime_two, by omega, ?_⟩
          have hv := padicValNat_choose_mul_pow Nat.prime_two (A := k) (z := s) (B := 2) hk_pos (by omega) (by omega)
          rw [mul_comm] at hv; rw [← hk] at hv
          rw [hv, Nat.padicValNat_def, Nat.padicValNat_def, Nat.multiplicity_self (by norm_num),
            padicValNat.eq_zero_of_not_dvd hk_odd, add_zero]; omega
        · -- `s % 5 ∈ {2, 3, 4}`: let `t := 5 - s % 5 ∈ {1, 2, 3}`
          let t := 5 - s % 5
          have ht_mem : t ∈ ([1, 2, 3] : List ℕ) := by
            rcases hs234 with h | h | h <;> simp [t, h]
          have hk_min : (t = 1 → 3 ≤ k) ∧ (t = 2 → 5 ≤ k) ∧ (t = 3 → 9 ≤ k) := by
            refine ⟨?_, ?_, ?_⟩
            · intro ht1
              by_contra hlt; push_neg at hlt
              have hk1 : k = 1 := by omega
              have h2eq : 2 ^ s = 2 ^ (5 * (s / 5) + 2) * 4 := by
                calc 2 ^ s = 2 ^ ((5 * (s / 5) + 2) + 2) := by congr 1; omega
                  _ = 2 ^ (5 * (s / 5) + 2) * 4 := by rw [pow_add]; ring
              exact hno_fam ⟨4, s / 5, by omega, by omega, by rw [hk, hk1, h2eq]; ring⟩
            · intro ht2
              by_contra hlt; push_neg at hlt
              have hk13 : k = 1 ∨ k = 3 := by omega
              have h2eq : 2 ^ s = 2 ^ (5 * (s / 5) + 2) * 2 := by
                calc 2 ^ s = 2 ^ ((5 * (s / 5) + 2) + 1) := by congr 1; omega
                  _ = 2 ^ (5 * (s / 5) + 2) * 2 := by rw [pow_add]; ring
              rcases hk13 with rfl | rfl
              · exact hno_fam ⟨2, s / 5, by omega, by omega, by rw [hk, h2eq]; ring⟩
              · exact hno_fam ⟨6, s / 5, by omega, by omega, by rw [hk, h2eq]; ring⟩
            · intro ht3
              by_contra hlt; push_neg at hlt
              have hk1357 : k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7 := by omega
              have h2eq : 2 ^ s = 2 ^ (5 * (s / 5) + 2) := by congr 1; omega
              rcases hk1357 with rfl | rfl | rfl | rfl
              · exact hno_fam ⟨1, s / 5, by omega, by omega, by rw [hk, h2eq]; ring⟩
              · exact hno_fam ⟨3, s / 5, by omega, by omega, by rw [hk, h2eq]; ring⟩
              · exact hno_fam ⟨5, s / 5, by omega, by omega, by rw [hk, h2eq]; ring⟩
              · exact hno_fam ⟨7, s / 5, by omega, by omega, by rw [hk, h2eq]; ring⟩
          -- Find `1 ≤ q ≤ 16`, `q < k` with `v_2(C(k - 1, q)) % 5 = t`:
          have hex_q : ∃ q, 1 ≤ q ∧ q ≤ 16 ∧ q < k ∧ padicValNat 2 ((k - 1).choose q) % 5 = t := by
            rcases lt_or_ge k 33 with hklt | hk33
            · have h1 := List.all_eq_true.mp checkK1Mod5SmallK_ok t ht_mem
              have hjlt : (k - 1) / 2 < 16 := by omega
              have h2 := List.all_eq_true.mp h1 ((k - 1) / 2) (List.mem_range.mpr hjlt)
              have hk_eq : 2 * ((k - 1) / 2) + 1 = k := by omega
              simp only [hk_eq, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h2
              rcases h2 with hsmall | ⟨q, hq_mem, hq1, hlb⟩
              · exfalso
                rcases hs234 with h | h | h
                · have ht3 : t = 3 := by omega
                  simp [ht3] at hsmall; have := hk_min.2.2 ht3; omega
                · have ht2 : t = 2 := by omega
                  simp [ht2] at hsmall; have := hk_min.2.1 ht2; omega
                · have ht1 : t = 1 := by omega
                  simp [ht1] at hsmall; have := hk_min.1 ht1; omega
              · rw [List.mem_range] at hq_mem
                refine ⟨q, hq1, by omega, by omega, ?_⟩
                rw [kummer_card Nat.prime_two (b := 5) (by omega) (by norm_num; omega)]
                exact hlb
            · let Qk := (k - 1) / 32
              let rk := (k - 1) % 32
              have hQk : 1 ≤ Qk := by omega
              have hrk : rk < 32 := Nat.mod_lt _ (by omega)
              have hrk_even : rk % 2 = 0 := by omega
              have hkeq : k - 1 = Qk * 2 ^ 5 + rk := by
                have := Nat.div_add_mod (k - 1) 32; norm_num; omega
              have h1 := List.all_eq_true.mp checkK1Mod5KMod32_ok t ht_mem
              have h2 := List.all_eq_true.mp h1 (rk / 2) (List.mem_range.mpr (by omega))
              have hrk_eq : 2 * (rk / 2) = rk := by omega
              simp only [hrk_eq] at h2
              have h3 := List.all_eq_true.mp h2 (padicValNat 2 Qk % 5) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
              rw [List.any_eq_true] at h3
              obtain ⟨i, hi_mem, hi_ok⟩ := h3
              rw [List.mem_range] at hi_mem
              let q := i + 1
              refine ⟨q, by omega, by omega, by omega, ?_⟩
              by_cases hqr : q ≤ rk
              · rw [if_pos hqr, beq_iff_eq] at hi_ok
                rw [hkeq, (kummer_split_low Nat.prime_two (k := 5) (Q := Qk) (r := rk) (u := q) (by norm_num; exact hrk) (by norm_num; omega)).1 hqr,
                  kummer_card Nat.prime_two (b := 5) hqr (by norm_num; exact hrk)]
                exact hi_ok
              · rw [if_neg hqr, beq_iff_eq] at hi_ok
                change (lowBorrows 2 5 rk q + padicValNat 2 Qk % 5) % 5 = t at hi_ok
                rw [hkeq, (kummer_split_low Nat.prime_two (k := 5) (Q := Qk) (r := rk) (u := q) (by norm_num; exact hrk) (by norm_num; omega)).2 hQk (by omega)]
                rw [Nat.add_mod] at hi_ok ⊢
                simp only [Nat.mod_mod] at hi_ok; omega
          obtain ⟨q, hq1, hq16, hqk, hvq⟩ := hex_q
          obtain ⟨p, hp, hpodd, hlo, hhi⟩ := exists_odd_prime_pow2_block16 hD hq1 hq16 hs7
          have hp_div : p / 2 ^ s = q := by
            have h1 := (Nat.le_div_iff_mul_le (pow_pos (by omega) s)).mpr (show q * 2 ^ s ≤ p by omega)
            have h2 := (Nat.div_lt_iff_lt_mul (pow_pos (by omega) s)).mpr hhi
            omega
          have hp_eq : p = q * 2 ^ s + p % 2 ^ s := by
            have := Nat.div_add_mod p (2 ^ s); rw [hp_div, mul_comm] at this; omega
          have hrem_odd : ¬ (2 ∣ p % 2 ^ s) := by
            have h2d : 2 ∣ 2 ^ s := dvd_pow_self 2 (by omega)
            intro hd; have : 2 ∣ p := by rw [hp_eq]; exact dvd_add (dvd_mul_of_dvd_right h2d q) hd
            omega
          have hrem_pos : 1 ≤ p % 2 ^ s := Nat.pos_of_ne_zero (fun h0 => hrem_odd (by rw [h0]; exact dvd_zero 2))
          have hval : padicValNat 2 (n.choose p) = s + padicValNat 2 ((k - 1).choose q) := by
            rw [hk, mul_comm (2 ^ s) k, hp_eq,
              kummer_split_zero_block Nat.prime_two hk_pos hk_odd (by omega) (by omega) hrem_pos (Nat.mod_lt p (pow_pos (by omega) s)) hrem_odd]
          refine ⟨p, hp, ?_, by rw [hval]; omega⟩
          have : (q + 1) * 2 ^ s ≤ k * 2 ^ s := Nat.mul_le_mul_right _ hqk
          rw [hk, mul_comm]; omega
      · -- Case 1: `128 ∤ n`: mod-512 residue sieve
        let Q := n / 512
        let r := n % 512
        have hQ : 1 ≤ Q := by omega
        have hr : r < 512 := Nat.mod_lt n (by omega)
        have hneq : n = Q * 2 ^ 9 + r := by
          have := Nat.div_add_mod n 512; norm_num; omega
        have hres : (r % 128 == 0) = true ∨
            ((List.range 5).all fun vQ =>
              primesLt512.any fun p =>
                (if p ≤ r then lowBorrows 2 9 r p else lowBorrows 2 9 r p + vQ) % 5 == 0) = true := by
          rcases lt_or_ge r 256 with hr256 | hr256
          · have h := List.all_eq_true.mp checkK1Mod5Res1 r (List.mem_range.mpr (by omega))
            simpa [Bool.or_eq_true] using h
          · have h := List.all_eq_true.mp checkK1Mod5Res2 (r - 256) (List.mem_range.mpr (by omega))
            have heq : 256 + (r - 256) = r := by omega
            simpa [heq, Bool.or_eq_true] using h
        rcases hres with h0 | hok
        · rw [beq_iff_eq] at h0; omega
        · have h2 := List.all_eq_true.mp hok (padicValNat 2 Q % 5) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
          rw [List.any_eq_true] at h2
          obtain ⟨p, hp_mem, hp_ok⟩ := h2
          obtain ⟨hp, hplt⟩ := primesLt512_spec p hp_mem
          refine ⟨p, hp, by omega, ?_⟩
          by_cases hpr : p ≤ r
          · rw [if_pos hpr, beq_iff_eq] at hp_ok
            rw [hneq, (kummer_split_low Nat.prime_two (k := 9) (Q := Q) (r := r) (u := p) (by norm_num; exact hr) (by norm_num; exact hplt)).1 hpr,
              kummer_card Nat.prime_two (b := 9) hpr (by norm_num; exact hr)]
            exact hp_ok
          · rw [if_neg hpr, beq_iff_eq] at hp_ok
            rw [hneq, (kummer_split_low Nat.prime_two (k := 9) (Q := Q) (r := r) (u := p) (by norm_num; exact hr) (by norm_num; exact hplt)).2 hQ (by omega)]
            rw [Nat.add_mod] at hp_ok ⊢
            simp only [Nat.mod_mod] at hp_ok; omega

end D3KummerK1
end DigitSums

#print axioms DigitSums.D3KummerK1.thm_k1_odd_base7_all_n
#print axioms DigitSums.D3KummerK1.thm_k1_base2_mod5_all_n
