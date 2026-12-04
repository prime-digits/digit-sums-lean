import DigitSums.BothParitiesUnconditional
import DigitSums.PrimeGaps
import DigitSums.Obstructions

/-!
# D3 Every-n Theorems, Part 1 (100% Unconditional — Zero Hypothesis Props)

Formalizes the universal Kummer borrow-counting infrastructure and four of the five
completely unconditional every-`n` theorems of V2 (Pascal; source D3 `primes_in_pascals_triangle.tex`):

1. `prop_bothparities`: Proposition `prop:bothparities` directly in terms of `padicValNat 2 (n.choose p)`.
2. `thm_j1_even_all_odd_primes`: Theorem `thm:j1-even-all-odd-primes` (even `v_q(C(n,p))` for all odd primes `q ≥ 3`).
3. `thm_i1_pascal_base3_mod2_all_n`: Theorem `thm:i1-pascal-base3-mod2-all-n` (`v_3(C(n,p)) mod 2`).
4. `thm_j1_odd_base5_all_n`: Theorem `thm:j1-odd-base5-all-n` (odd `v_5(C(n,p))`).

Every theorem in this file has **ZERO** hypothesis Props (Nagura 1952 is proved unconditionally
in `DigitSums.PrimeGaps`).
-/

namespace DigitSums
namespace D3KummerAllN1

open Finset PrimeGaps

/-! ### 1. Universal Kummer Borrow-Counting Infrastructure -/

/-- Exact borrow count in base `q` below position `k`: number of `i ∈ [1, k]` with `n % q^i < u % q^i`. -/
def lowBorrows (q k n u : ℕ) : ℕ :=
  ((Ico 1 (k + 1)).filter (fun i => n % q ^ i < u % q ^ i)).card

lemma mod_carry_iff_lt {M n u : ℕ} (hM : 0 < M) (hun : u ≤ n) :
    M ≤ u % M + (n - u) % M ↔ n % M < u % M := by
  have h1 : u % M < M := Nat.mod_lt u hM
  have h2 : (n - u) % M < M := Nat.mod_lt (n - u) hM
  have hsum : (u % M + (n - u) % M) % M = n % M := by
    rw [← Nat.add_mod, Nat.add_sub_of_le hun]
  constructor
  · intro hge
    have : n % M = u % M + (n - u) % M - M := by
      rw [← hsum, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro hlt
    by_contra hltM
    push_neg at hltM
    have : n % M = u % M + (n - u) % M := by
      rw [← hsum, Nat.mod_eq_of_lt hltM]
    omega

/-- **Kummer's Theorem** for any prime `q`, `u ≤ n`, and `n < q^b`:
`padicValNat q (n.choose u) = lowBorrows q b n u`. -/
theorem kummer_card {q : ℕ} (hq : q.Prime) {n u b : ℕ} (hun : u ≤ n) (hnb : n < q ^ b) :
    padicValNat q (n.choose u) = lowBorrows q b n u := by
  haveI : Fact q.Prime := ⟨hq⟩
  rw [Nat.padicValNat_def]
  have hlog : Nat.log q n < b + 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact lt_trans (Nat.log_lt_of_lt_pow (by omega) hnb) (Nat.lt_succ_self b)
  rw [multiplicity_choose hun hlog]
  unfold lowBorrows
  congr 1
  ext i
  simp only [mem_filter, mem_Ico]
  refine and_congr_right fun hi => ?_
  exact mod_carry_iff_lt (pow_pos hq.pos i) hun

/-- `padicValNat 2 (n.choose u) = kappa n u` for `u ≤ n`. -/
theorem padicValNat_two_choose_eq_kappa {n u : ℕ} (hun : u ≤ n) :
    padicValNat 2 (n.choose u) = kappa n u := by
  have h := s_add u (n - u)
  rw [Nat.add_sub_of_le hun] at h
  unfold kappa
  omega

/-- Number of `j ∈ [1, m]` with `q^j ∣ Q` equals `padicValNat q Q` when `1 ≤ Q < q^m`. -/
lemma card_dvd_pow_eq_padicValNat {q : ℕ} (hq : q.Prime) {Q m : ℕ} (hQ : 1 ≤ Q) (hQm : Q < q ^ m) :
    ((Ico 1 (m + 1)).filter (fun j => q ^ j ∣ Q)).card = padicValNat q Q := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hQ0 : Q ≠ 0 := by omega
  rw [Nat.padicValNat_def]
  have hv_lt : multiplicity q Q < m := by
    by_contra hge; push_neg at hge
    have hdvd : q ^ m ∣ Q := dvd_trans (pow_dvd_pow q hge) (pow_multiplicity_dvd q Q)
    have hle : q ^ m ≤ Q := Nat.le_of_dvd (by omega) hdvd
    omega
  have hset : (Ico 1 (m + 1)).filter (fun j => q ^ j ∣ Q) = Ico 1 (multiplicity q Q + 1) := by
    ext j
    simp only [mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨hj1, _⟩, hdvd⟩
      have hle : j ≤ multiplicity q Q := (multiplicity_dvd_iff_le hQ0).mp hdvd
      omega
    · rintro ⟨hj1, hj2⟩
      refine ⟨⟨hj1, by omega⟩, (multiplicity_dvd_iff_le hQ0).mpr (by omega)⟩
  rw [hset, Nat.card_Ico]; omega

/-- **Low-block splitting lemma**: for `n = Q * q^k + r` (`r < q^k`, `Q ≥ 1`) and `u < q^k`:
- if `u ≤ r`, then `padicValNat q (n.choose u) = padicValNat q (r.choose u)`;
- if `r < u`, then `padicValNat q (n.choose u) = lowBorrows q k r u + padicValNat q Q`. -/
theorem kummer_split_low {q : ℕ} (hq : q.Prime) {k Q r u : ℕ}
    (hr : r < q ^ k) (hu : u < q ^ k) :
    (u ≤ r → padicValNat q ((Q * q ^ k + r).choose u) = padicValNat q (r.choose u)) ∧
    (1 ≤ Q → r < u → padicValNat q ((Q * q ^ k + r).choose u) = lowBorrows q k r u + padicValNat q Q) := by
  have hqk_pos : 0 < q ^ k := pow_pos hq.pos k
  have h1 : ∀ i, 1 ≤ i → i ≤ k → (Q * q ^ k + r) % q ^ i = r % q ^ i := by
    intro i _ hik
    have hdvd : q ^ i ∣ q ^ k := pow_dvd_pow q hik
    rcases hdvd with ⟨t, ht⟩
    rw [ht, show Q * (q ^ i * t) + r = r + q ^ i * (Q * t) by ring, Nat.add_mul_mod_self_left]
  constructor
  · intro hur
    obtain ⟨m, hm⟩ : ∃ m, Q * q ^ k + r < q ^ (k + m) := by
      refine ⟨Q * q ^ k + r + 1, ?_⟩
      calc Q * q ^ k + r < Q * q ^ k + r + 1 := Nat.lt_succ_self _
        _ < q ^ (Q * q ^ k + r + 1) := Nat.lt_pow_self hq.one_lt
        _ ≤ q ^ (k + (Q * q ^ k + r + 1)) := Nat.pow_le_pow_right hq.pos (by omega)
    rw [kummer_card hq (by omega) hm, kummer_card hq hur hr]
    unfold lowBorrows
    have hfilt : (Ico 1 (k + m + 1)).filter (fun i => (Q * q ^ k + r) % q ^ i < u % q ^ i) =
        (Ico 1 (k + 1)).filter (fun i => r % q ^ i < u % q ^ i) := by
      ext i
      simp only [mem_filter, mem_Ico]
      constructor
      · rintro ⟨⟨hi1, him⟩, hlt⟩
        rcases le_or_gt i k with hik | hki
        · rw [h1 i hi1 hik] at hlt
          exact ⟨⟨hi1, by omega⟩, hlt⟩
        · have hmodu : u % q ^ i = u := Nat.mod_eq_of_lt (lt_of_lt_of_le hu (Nat.pow_le_pow_right hq.pos hki.le))
          have hdvd : q ^ k ∣ q ^ i := pow_dvd_pow q hki.le
          have hmodn : (Q * q ^ k + r) % q ^ i = (Q % q ^ (i - k)) * q ^ k + r := by
            have hpow : q ^ i = q ^ (i - k) * q ^ k := by rw [← pow_add, Nat.sub_add_cancel hki.le]
            rw [hpow]
            have hdiv : Q = q ^ (i - k) * (Q / q ^ (i - k)) + Q % q ^ (i - k) := (Nat.div_add_mod Q _).symm
            conv_lhs => rw [hdiv]
            have : (q ^ (i - k) * (Q / q ^ (i - k)) + Q % q ^ (i - k)) * q ^ k + r =
                ((Q % q ^ (i - k)) * q ^ k + r) + (q ^ (i - k) * q ^ k) * (Q / q ^ (i - k)) := by ring
            rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
            have hltQ : Q % q ^ (i - k) < q ^ (i - k) := Nat.mod_lt Q (pow_pos hq.pos _)
            calc (Q % q ^ (i - k)) * q ^ k + r
                < (Q % q ^ (i - k)) * q ^ k + q ^ k := Nat.add_lt_add_left hr _
              _ = (Q % q ^ (i - k) + 1) * q ^ k := by ring
              _ ≤ q ^ (i - k) * q ^ k := Nat.mul_le_mul_right _ hltQ
          rw [hmodu, hmodn] at hlt
          omega
      · rintro ⟨⟨hi1, hik⟩, hlt⟩
        refine ⟨⟨hi1, by omega⟩, ?_⟩
        rw [h1 i hi1 (by omega)]
        exact hlt
    rw [hfilt]
  · intro hQ hru
    obtain ⟨m, hmQ⟩ : ∃ m, Q < q ^ m := ⟨Q + 1, lt_trans (Nat.lt_succ_self Q) (Nat.lt_pow_self hq.one_lt)⟩
    have hm : Q * q ^ k + r < q ^ (k + m) := by
      rw [pow_add, mul_comm (q ^ k)]
      calc Q * q ^ k + r < Q * q ^ k + q ^ k := Nat.add_lt_add_left hr _
        _ = (Q + 1) * q ^ k := by ring
        _ ≤ q ^ m * q ^ k := Nat.mul_le_mul_right _ hmQ
    have hun : u ≤ Q * q ^ k + r := by
      have : q ^ k ≤ Q * q ^ k := Nat.le_mul_of_pos_left _ hQ
      omega
    rw [kummer_card hq hun hm]
    unfold lowBorrows
    have hsplit : Ico 1 (k + m + 1) = Ico 1 (k + 1) ∪ Ico (k + 1) (k + m + 1) :=
      (Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
    rw [hsplit, filter_union, card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive 1 (k + 1) (k + m + 1)))]
    congr 1
    · congr 1
      ext i; simp only [mem_filter, mem_Ico]
      refine and_congr_right fun hi => ?_
      rw [h1 i hi.1 (by omega)]
    · rw [← card_dvd_pow_eq_padicValNat hq hQ hmQ]
      apply card_nbij' (fun i => i - k) (fun j => j + k)
      · intro i hi
        simp only [Finset.mem_coe, mem_filter, mem_Ico] at hi ⊢
        obtain ⟨⟨hi1, hi2⟩, hlt⟩ := hi
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hki : k < i := by omega
        have hmodu : u % q ^ i = u := Nat.mod_eq_of_lt (lt_of_lt_of_le hu (Nat.pow_le_pow_right hq.pos hki.le))
        have hpow : q ^ i = q ^ (i - k) * q ^ k := by rw [← pow_add, Nat.sub_add_cancel hki.le]
        have hmodn : (Q * q ^ k + r) % q ^ i = (Q % q ^ (i - k)) * q ^ k + r := by
          rw [hpow]
          have hdiv : Q = q ^ (i - k) * (Q / q ^ (i - k)) + Q % q ^ (i - k) := (Nat.div_add_mod Q _).symm
          conv_lhs => rw [hdiv]
          have : (q ^ (i - k) * (Q / q ^ (i - k)) + Q % q ^ (i - k)) * q ^ k + r =
              ((Q % q ^ (i - k)) * q ^ k + r) + (q ^ (i - k) * q ^ k) * (Q / q ^ (i - k)) := by ring
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
          have hltQ : Q % q ^ (i - k) < q ^ (i - k) := Nat.mod_lt Q (pow_pos hq.pos _)
          calc (Q % q ^ (i - k)) * q ^ k + r
              < (Q % q ^ (i - k)) * q ^ k + q ^ k := Nat.add_lt_add_left hr _
            _ = (Q % q ^ (i - k) + 1) * q ^ k := by ring
            _ ≤ q ^ (i - k) * q ^ k := Nat.mul_le_mul_right _ hltQ
        rw [hmodu, hmodn] at hlt
        have hzero : Q % q ^ (i - k) = 0 := by
          by_contra hne
          have : 1 ≤ Q % q ^ (i - k) := Nat.pos_of_ne_zero hne
          have : q ^ k ≤ (Q % q ^ (i - k)) * q ^ k := Nat.le_mul_of_pos_left _ this
          omega
        exact Nat.dvd_of_mod_eq_zero hzero
      · intro j hj
        simp only [Finset.mem_coe, mem_filter, mem_Ico] at hj ⊢
        obtain ⟨⟨hj1, hj2⟩, hdvd⟩ := hj
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hpow : q ^ (j + k) = q ^ j * q ^ k := pow_add q j k
        have hmodu : u % q ^ (j + k) = u := Nat.mod_eq_of_lt (lt_of_lt_of_le hu (Nat.pow_le_pow_right hq.pos (by omega)))
        rcases hdvd with ⟨t, ht⟩
        have hmodn : (Q * q ^ k + r) % q ^ (j + k) = r := by
          rw [ht, hpow, show q ^ j * t * q ^ k + r = r + (q ^ j * q ^ k) * t by ring,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
          rw [← hpow]; exact lt_of_lt_of_le hr (Nat.pow_le_pow_right hq.pos (by omega : k ≤ j + k))
        rw [hmodu, hmodn]; exact hru
      · intro i hi
        dsimp only; simp at hi; omega
      · intro j hj
        dsimp only; simp at hj; omega

/-- **Carry-free block splitting**: if `n = Q * q^k + (q^k - 1)` and `u = B * q^k + c` with
`c < q^k` and `B ≤ Q`, then `padicValNat q (n.choose u) = padicValNat q (Q.choose B)`. -/
theorem kummer_split_allmax {q : ℕ} (hq : q.Prime) {k Q B c : ℕ}
    (hc : c < q ^ k) (hBQ : B ≤ Q) :
    padicValNat q ((Q * q ^ k + (q ^ k - 1)).choose (B * q ^ k + c)) = padicValNat q (Q.choose B) := by
  have hqk : 1 ≤ q ^ k := Nat.one_le_pow k q hq.pos
  obtain ⟨m, hmQ⟩ : ∃ m, Q < q ^ m := ⟨Q + 1, lt_trans (Nat.lt_succ_self Q) (Nat.lt_pow_self hq.one_lt)⟩
  have hm : Q * q ^ k + (q ^ k - 1) < q ^ (k + m) := by
    rw [pow_add, mul_comm (q ^ k)]
    calc Q * q ^ k + (q ^ k - 1) < Q * q ^ k + q ^ k := Nat.add_lt_add_left (by omega) _
      _ = (Q + 1) * q ^ k := by ring
      _ ≤ q ^ m * q ^ k := Nat.mul_le_mul_right _ hmQ
  have hun : B * q ^ k + c ≤ Q * q ^ k + (q ^ k - 1) := by
    have : B * q ^ k ≤ Q * q ^ k := Nat.mul_le_mul_right _ hBQ
    omega
  rw [kummer_card hq hun hm, kummer_card hq hBQ hmQ]
  unfold lowBorrows
  -- For `1 ≤ i ≤ k`, `(Q * q^k + (q^k - 1)) % q^i = q^i - 1 ≥ u % q^i`, so zero carries below `k`.
  have hsplit : Ico 1 (k + m + 1) = Ico 1 (k + 1) ∪ Ico (k + 1) (k + m + 1) :=
    (Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
  rw [hsplit, filter_union, card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive 1 (k + 1) (k + m + 1)))]
  have hlow0 : ((Ico 1 (k + 1)).filter (fun i => (Q * q ^ k + (q ^ k - 1)) % q ^ i < (B * q ^ k + c) % q ^ i)).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro i hi
    rw [mem_Ico] at hi
    have hqi : 1 ≤ q ^ i := Nat.one_le_pow i q hq.pos
    have hdvd : q ^ i ∣ q ^ k := pow_dvd_pow q (by omega)
    rcases hdvd with ⟨t, ht⟩
    have ht1 : 1 ≤ t := by
      by_contra h0; push_neg at h0
      have ht0 : t = 0 := by omega
      rw [ht0, mul_zero] at ht; omega
    have hmodn : (Q * q ^ k + (q ^ k - 1)) % q ^ i = q ^ i - 1 := by
      have heq : Q * q ^ k + (q ^ k - 1) = (q ^ i - 1) + q ^ i * ((Q + 1) * t - 1) := by
        have h1 : Q * q ^ k + q ^ k = (Q + 1) * q ^ k := by ring
        have h2 : (Q + 1) * q ^ k = q ^ i * ((Q + 1) * t) := by rw [ht]; ring
        have h3 : 1 ≤ (Q + 1) * t := by nlinarith
        have h4 : q ^ i * ((Q + 1) * t - 1) + q ^ i = q ^ i * ((Q + 1) * t) := by
          zify [h3]; ring
        omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmodn]
    have hlt := Nat.mod_lt (B * q ^ k + c) (pow_pos hq.pos i)
    omega
  rw [hlow0, zero_add]
  apply card_nbij' (fun i => i - k) (fun j => j + k)
  · intro i hi
    simp only [Finset.mem_coe, mem_filter, mem_Ico] at hi ⊢
    obtain ⟨⟨hi1, hi2⟩, hlt⟩ := hi
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hki : k < i := by omega
    have hpow : q ^ i = q ^ (i - k) * q ^ k := by rw [← pow_add, Nat.sub_add_cancel hki.le]
    have hmod : ∀ X d, d < q ^ k → (X * q ^ k + d) % q ^ i = (X % q ^ (i - k)) * q ^ k + d := by
      intro X d hd
      rw [hpow]
      have hdiv : X = q ^ (i - k) * (X / q ^ (i - k)) + X % q ^ (i - k) := (Nat.div_add_mod X _).symm
      conv_lhs => rw [hdiv]
      have : (q ^ (i - k) * (X / q ^ (i - k)) + X % q ^ (i - k)) * q ^ k + d =
          ((X % q ^ (i - k)) * q ^ k + d) + (q ^ (i - k) * q ^ k) * (X / q ^ (i - k)) := by ring
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
      have hltX : X % q ^ (i - k) < q ^ (i - k) := Nat.mod_lt X (pow_pos hq.pos _)
      calc (X % q ^ (i - k)) * q ^ k + d < (X % q ^ (i - k)) * q ^ k + q ^ k := Nat.add_lt_add_left hd _
        _ = (X % q ^ (i - k) + 1) * q ^ k := by ring
        _ ≤ q ^ (i - k) * q ^ k := Nat.mul_le_mul_right _ hltX
    rw [hmod Q (q ^ k - 1) (by omega), hmod B c hc] at hlt
    by_contra hge; push_neg at hge
    have : (B % q ^ (i - k)) * q ^ k ≤ (Q % q ^ (i - k)) * q ^ k := Nat.mul_le_mul_right _ hge
    omega
  · intro j hj
    simp only [Finset.mem_coe, mem_filter, mem_Ico] at hj ⊢
    obtain ⟨⟨hj1, hj2⟩, hlt⟩ := hj
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hpow : q ^ (j + k) = q ^ j * q ^ k := pow_add q j k
    have hmod : ∀ X d, d < q ^ k → (X * q ^ k + d) % q ^ (j + k) = (X % q ^ j) * q ^ k + d := by
      intro X d hd
      rw [hpow]
      have hdiv : X = q ^ j * (X / q ^ j) + X % q ^ j := (Nat.div_add_mod X _).symm
      conv_lhs => rw [hdiv]
      have : (q ^ j * (X / q ^ j) + X % q ^ j) * q ^ k + d =
          ((X % q ^ j) * q ^ k + d) + (q ^ j * q ^ k) * (X / q ^ j) := by ring
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
      have hltX : X % q ^ j < q ^ j := Nat.mod_lt X (pow_pos hq.pos _)
      calc (X % q ^ j) * q ^ k + d < (X % q ^ j) * q ^ k + q ^ k := Nat.add_lt_add_left hd _
        _ = (X % q ^ j + 1) * q ^ k := by ring
        _ ≤ q ^ j * q ^ k := Nat.mul_le_mul_right _ hltX
    rw [hmod Q (q ^ k - 1) (by omega), hmod B c hc]
    have : (Q % q ^ j + 1) * q ^ k ≤ (B % q ^ j) * q ^ k := Nat.mul_le_mul_right _ hlt
    have : (Q % q ^ j) * q ^ k + q ^ k = (Q % q ^ j + 1) * q ^ k := by ring
    omega
  · intro i hi; dsimp only; simp at hi; omega
  · intro j hj; dsimp only; simp at hj; omega

/-- Carry-free integers `n = d * q^k - 1` (`1 ≤ d ≤ q - 1`, `k ≥ 1`) have `v_q(C(n, u)) = 0` for all `u ≤ n`. -/
lemma padicValNat_choose_special_eq_zero {q : ℕ} (hq : q.Prime) {d k u : ℕ}
    (hd1 : 1 ≤ d) (hd : d ≤ q - 1) (hu : u ≤ d * q ^ k - 1) :
    padicValNat q ((d * q ^ k - 1).choose u) = 0 := by
  have hqk : 1 ≤ q ^ k := Nat.one_le_pow k q hq.pos
  have heq : d * q ^ k - 1 = (d - 1) * q ^ k + (q ^ k - 1) := by
    have : (d - 1) * q ^ k + q ^ k = d * q ^ k := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hd1]
    omega
  have hB : u / q ^ k ≤ d - 1 := by
    have hdq : 1 ≤ d * q ^ k := Nat.mul_pos hd1 hqk
    have : u < d * q ^ k := by omega
    have hlt : u / q ^ k < d := (Nat.div_lt_iff_lt_mul (by omega)).mpr this
    omega
  have hu_eq : u = (u / q ^ k) * q ^ k + u % q ^ k := by
    rw [mul_comm]; exact (Nat.div_add_mod u (q ^ k)).symm
  rw [heq, hu_eq, kummer_split_allmax hq (Nat.mod_lt u (by omega)) hB]
  -- Now `(d - 1).choose (u / q^k)` where `d - 1 < q`: zero borrows!
  have hdlt : d - 1 < q ^ 1 := by simp; omega
  rw [kummer_card hq hB hdlt]
  unfold lowBorrows
  rw [card_eq_zero, filter_eq_empty_iff]
  intro i hi
  rw [mem_Ico] at hi
  have hi1 : i = 1 := by omega
  subst hi1
  simp only [pow_one, Nat.mod_eq_of_lt (show d - 1 < q by omega),
    Nat.mod_eq_of_lt (show u / q ^ k < q by omega), not_lt]
  exact hB

/-- Valuation of `(A * q^z).choose B` when `1 ≤ B < q^z` and `1 ≤ A`:
equals `(z - padicValNat q B) + padicValNat q A`. -/
lemma padicValNat_choose_mul_pow {q : ℕ} (hq : q.Prime) {A z B : ℕ}
    (hA : 1 ≤ A) (hB1 : 1 ≤ B) (hBz : B < q ^ z) :
    padicValNat q ((A * q ^ z).choose B) = (z - padicValNat q B) + padicValNat q A := by
  have hqz : 0 < q ^ z := pow_pos hq.pos z
  have h := (kummer_split_low hq (k := z) (Q := A) (r := 0) (u := B) hqz hBz).2 hA hB1
  rw [add_zero] at h
  rw [h]
  congr 1
  unfold lowBorrows
  have hcompl : ((Ico 1 (z + 1)).filter (fun i => 0 % q ^ i < B % q ^ i)).card +
      ((Ico 1 (z + 1)).filter (fun i => q ^ i ∣ B)).card = z := by
    have hdisj : Disjoint ((Ico 1 (z + 1)).filter (fun i => 0 % q ^ i < B % q ^ i))
        ((Ico 1 (z + 1)).filter (fun i => q ^ i ∣ B)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [mem_filter] at hi1 hi2
      have : B % q ^ i = 0 := Nat.mod_eq_zero_of_dvd hi2.2
      simp [this] at hi1
    have hunion : (Ico 1 (z + 1)).filter (fun i => 0 % q ^ i < B % q ^ i) ∪
        (Ico 1 (z + 1)).filter (fun i => q ^ i ∣ B) = Ico 1 (z + 1) := by
      ext i
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hd : q ^ i ∣ B
        · exact Or.inr ⟨h, hd⟩
        · exact Or.inl ⟨h, by rw [Nat.zero_mod]; exact Nat.pos_of_ne_zero (fun h0 => hd (Nat.dvd_of_mod_eq_zero h0))⟩
    rw [← card_union_of_disjoint hdisj, hunion, Nat.card_Ico]; omega
  rw [card_dvd_pow_eq_padicValNat hq hB1 hBz] at hcompl
  omega

/-! ### 2. `prop:bothparities` directly for `padicValNat 2 (n.choose p)` -/

/-- **Proposition `prop:bothparities`** (D3, unconditional): for every `n ≥ 4`,
`{v_2(C(n, p)) mod 2 : p < n prime} = {0, 1}` if and only if `n ≠ 5` and `n + 1` is not a power of `2`. -/
theorem prop_bothparities {n : ℕ} (hn : 4 ≤ n) :
    ((∃ p, p.Prime ∧ p < n ∧ Even (padicValNat 2 (n.choose p))) ∧
     (∃ p, p.Prime ∧ p < n ∧ Odd (padicValNat 2 (n.choose p)))) ↔
    (n ≠ 5 ∧ ¬ ∃ k, n + 1 = 2 ^ k) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · rintro ⟨⟨p1, hp1, hlt1, hev⟩, ⟨p2, hp2, hlt2, hodd⟩⟩
    constructor
    · rintro rfl
      have hp1_cases : p1 = 2 ∨ p1 = 3 := by
        have := hp1.two_le
        have : p1 ≠ 4 := fun h => by subst h; exact absurd hp1 (by decide)
        omega
      rcases hp1_cases with rfl | rfl
      · have : padicValNat 2 (Nat.choose 5 2) = 1 := by
          rw [show Nat.choose 5 2 = 2 * 5 by decide, Nat.padicValNat_def, Nat.multiplicity_mul (by norm_num) (by norm_num),
            Nat.multiplicity_self (by norm_num), padicValNat.eq_zero_of_not_dvd (by decide), add_zero]
        rw [this] at hev; exact absurd hev (by decide)
      · have : padicValNat 2 (Nat.choose 5 3) = 1 := by
          rw [show Nat.choose 5 3 = 2 * 5 by decide, Nat.padicValNat_def, Nat.multiplicity_mul (by norm_num) (by norm_num),
            Nat.multiplicity_self (by norm_num), padicValNat.eq_zero_of_not_dvd (by decide), add_zero]
        rw [this] at hev; exact absurd hev (by decide)
    · rintro ⟨k, hk⟩
      have h1 : padicValNat 2 (n.choose p2) = 0 := by
        have hnk : n = 1 * 2 ^ k - 1 := by omega
        have hle : p2 ≤ 1 * 2 ^ k - 1 := by omega
        rw [hnk]
        exact padicValNat_choose_special_eq_zero Nat.prime_two le_rfl (by omega) hle
      rw [h1] at hodd
      exact Nat.not_odd_zero hodd
  · rintro ⟨hn5, hpow⟩
    obtain ⟨⟨p1, hp1, hlt1, hev⟩, ⟨p2, hp2, hlt2, hodd⟩⟩ := both_parities_unconditional hn hn5 hpow
    exact ⟨⟨p1, hp1, hlt1, by rwa [padicValNat_two_choose_eq_kappa hlt1.le]⟩,
           ⟨p2, hp2, hlt2, by rwa [padicValNat_two_choose_eq_kappa hlt2.le]⟩⟩

/-! ### 3. `thm:j1-even-all-odd-primes` (Unconditional, zero prime-gap theorems) -/

/-- **Theorem `thm:j1-even-all-odd-primes`** (D3): for any odd prime `q ≥ 3` and `n ≥ 3`:
- if `n ≠ q`, there exists `p ∈ {2, q}` with `p < n` and `Even (padicValNat q (n.choose p))`;
- if `n = q`, every prime `p < q` has `padicValNat q (q.choose p) = 1`. -/
theorem thm_j1_even_all_odd_primes {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) {n : ℕ} (hn : 3 ≤ n) :
    (n ≠ q → ∃ p, (p = 2 ∨ p = q) ∧ p < n ∧ Even (padicValNat q (n.choose p))) ∧
    (n = q → ∀ p, p.Prime → p < q → padicValNat q (q.choose p) = 1) := by
  constructor
  · intro hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- `3 ≤ n < q`: `p = 2` gives `v_q(C(n, 2)) = 0`
      refine ⟨2, Or.inl rfl, by omega, ?_⟩
      have hv0 : padicValNat q (n.choose 2) = 0 := by
        rw [kummer_card hq (by omega) (show n < q ^ 1 by simp; omega)]
        unfold lowBorrows
        rw [card_eq_zero, filter_eq_empty_iff]
        intro i hi; rw [mem_Ico] at hi
        have hi1 : i = 1 := by omega
        subst hi1; simp [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (show 2 < q by omega)]; omega
      rw [hv0]; exact ⟨0, rfl⟩
    · -- `n ≥ q + 1`: write `n = Q * q + n0` with `Q ≥ 1`, `n0 < q`.
      let Q := n / q
      let n0 := n % q
      have hQ : 1 ≤ Q := Nat.div_pos (by omega) hq.pos
      have hn0 : n0 < q := Nat.mod_lt n hq.pos
      have hneq : n = Q * q ^ 1 + n0 := by
        rw [pow_one, mul_comm]; exact (Nat.div_add_mod n q).symm
      rcases le_or_gt 2 n0 with hn02 | hn01
      · -- `n0 ≥ 2`: `p = 2` causes no borrow at position 0
        refine ⟨2, Or.inl rfl, by omega, ?_⟩
        rw [hneq, (kummer_split_low hq (k := 1) (Q := Q) (r := n0) (u := 2) (by simpa) (by simp; omega)).1 hn02]
        have hv0 : padicValNat q (n0.choose 2) = 0 := by
          rw [kummer_card hq hn02 (show n0 < q ^ 1 by simp; omega)]
          unfold lowBorrows
          rw [card_eq_zero, filter_eq_empty_iff]
          intro i hi; rw [mem_Ico] at hi
          have hi1 : i = 1 := by omega
          subst hi1; simp [Nat.mod_eq_of_lt hn0, Nat.mod_eq_of_lt (show 2 < q by omega)]; omega
        rw [hv0]; exact ⟨0, rfl⟩
      · -- `n0 ∈ {0, 1}`: compare `p = 2` (`v = 1 + v_q(Q)`) vs `p = q` (`v = v_q(Q)`).
        have hv2 : padicValNat q (n.choose 2) = 1 + padicValNat q Q := by
          rw [hneq, (kummer_split_low hq (k := 1) (Q := Q) (r := n0) (u := 2) (by simpa) (by simp; omega)).2 hQ (by omega)]
          have hlb : lowBorrows q 1 n0 2 = 1 := by
            unfold lowBorrows
            have hset : (Ico 1 2).filter (fun i => n0 % q ^ i < 2 % q ^ i) = {1} := by
              ext i; simp only [mem_filter, mem_Ico, mem_singleton]
              constructor
              · rintro ⟨⟨h1, h2⟩, _⟩; omega
              · rintro rfl; refine ⟨⟨le_rfl, by omega⟩, ?_⟩
                simp [Nat.mod_eq_of_lt hn0, Nat.mod_eq_of_lt (show 2 < q by omega)]; omega
            rw [hset, card_singleton]
          rw [hlb]
        have hvq : padicValNat q (n.choose q) = padicValNat q Q := by
          -- `n = (Q / 1) * q + n0`, `q = 1 * q + 0`, `0 ≤ n0`:
          -- Use `kummer_card` directly with `i = 1` having `n % q = n0 ≥ 0 = q % q`, and for `i ≥ 2`:
          -- `(Q * q + n0) % q^i < q % q^i (= q) ↔ q^(i-1) ∣ Q`? No, `n0 < q` so `n % q^i < q ↔ (Q % q^(i-1)) = 0 ∧ n0 < q`!
          -- Wait: if `Q % q^(i-1) = 0`, then `n % q^i = n0 < q = q % q^i`!
          -- YES!! For `i ≥ 2`, `n % q^i < q ↔ q^(i-1) ∣ Q`!
          obtain ⟨m, hmQ⟩ : ∃ m, Q < q ^ m := ⟨Q + 1, lt_trans (Nat.lt_succ_self Q) (Nat.lt_pow_self hq.one_lt)⟩
          have hm : Q * q ^ 1 + n0 < q ^ (1 + m) := by
            rw [pow_add, pow_one, mul_comm q]
            calc Q * q + n0 < Q * q + q := Nat.add_lt_add_left hn0 _
              _ = (Q + 1) * q := by ring
              _ ≤ q ^ m * q := Nat.mul_le_mul_right _ hmQ
          rw [hneq, kummer_card hq (by omega) hm, ← card_dvd_pow_eq_padicValNat hq hQ hmQ]
          unfold lowBorrows
          have hsplit : Ico 1 (1 + m + 1) = Ico 1 2 ∪ Ico 2 (1 + m + 1) :=
            (Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
          rw [hsplit, filter_union, card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive 1 2 (1 + m + 1)))]
          have h1_empty : ((Ico 1 2).filter (fun i => (Q * q ^ 1 + n0) % q ^ i < q % q ^ i)).card = 0 := by
            rw [card_eq_zero, filter_eq_empty_iff]
            intro i hi; rw [mem_Ico] at hi
            have hi1 : i = 1 := by omega
            subst hi1; simp
          rw [h1_empty, zero_add]
          apply card_nbij' (fun i => i - 1) (fun j => j + 1)
          · intro i hi
            simp only [Finset.mem_coe, mem_filter, mem_Ico] at hi ⊢
            obtain ⟨⟨hi1, hi2⟩, hlt⟩ := hi
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            have hq2 : q < q ^ i := by calc q = q ^ 1 := (pow_one q).symm
              _ < q ^ i := Nat.pow_lt_pow_right hq.one_lt (by omega)
            have hmodq : q % q ^ i = q := Nat.mod_eq_of_lt hq2
            have hpow : q ^ i = q ^ (i - 1) * q := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
            have hmodn : (Q * q ^ 1 + n0) % q ^ i = (Q % q ^ (i - 1)) * q + n0 := by
              rw [pow_one, hpow]
              have hdiv : Q = q ^ (i - 1) * (Q / q ^ (i - 1)) + Q % q ^ (i - 1) := (Nat.div_add_mod Q _).symm
              conv_lhs => rw [hdiv]
              have : (q ^ (i - 1) * (Q / q ^ (i - 1)) + Q % q ^ (i - 1)) * q + n0 =
                  ((Q % q ^ (i - 1)) * q + n0) + (q ^ (i - 1) * q) * (Q / q ^ (i - 1)) := by ring
              rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
              have hltQ : Q % q ^ (i - 1) < q ^ (i - 1) := Nat.mod_lt Q (pow_pos hq.pos _)
              calc (Q % q ^ (i - 1)) * q + n0 < (Q % q ^ (i - 1)) * q + q := Nat.add_lt_add_left hn0 _
                _ = (Q % q ^ (i - 1) + 1) * q := by ring
                _ ≤ q ^ (i - 1) * q := Nat.mul_le_mul_right _ hltQ
            rw [hmodq, hmodn] at hlt
            have hzero : Q % q ^ (i - 1) = 0 := by
              by_contra hne0
              have : 1 ≤ Q % q ^ (i - 1) := Nat.pos_of_ne_zero hne0
              have : q ≤ (Q % q ^ (i - 1)) * q := Nat.le_mul_of_pos_left _ this
              omega
            exact Nat.dvd_of_mod_eq_zero hzero
          · intro j hj
            simp only [Finset.mem_coe, mem_filter, mem_Ico] at hj ⊢
            obtain ⟨⟨hj1, hj2⟩, hdvd⟩ := hj
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            have hq2 : q < q ^ (j + 1) := by
              calc q = q ^ 1 := (pow_one q).symm
                _ < q ^ (j + 1) := Nat.pow_lt_pow_right hq.one_lt (by omega)
            have hmodq : q % q ^ (j + 1) = q := Nat.mod_eq_of_lt hq2
            rcases hdvd with ⟨t, ht⟩
            have hmodn : (Q * q ^ 1 + n0) % q ^ (j + 1) = n0 := by
              rw [pow_one, ht, pow_succ, show q ^ j * t * q + n0 = n0 + (q ^ j * q) * t by ring,
                Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
              exact lt_trans hn0 hq2
            rw [hmodq, hmodn]; exact hn0
          · intro i hi; dsimp only; simp at hi; omega
          · intro j hj; dsimp only; simp at hj; omega
        rcases Nat.even_or_odd (padicValNat q Q) with hev | hodd
        · exact ⟨q, Or.inr rfl, hgt, by rwa [hvq]⟩
        · refine ⟨2, Or.inl rfl, by omega, ?_⟩
          rw [hv2]
          rcases hodd with ⟨t, ht⟩
          exact ⟨t + 1, by omega⟩
  · intro hnq p hp hlt
    have hv := (kummer_split_low hq (k := 1) (Q := 1) (r := 0) (u := p) (by simpa using hq.pos) (by simpa)).2 le_rfl hp.pos
    simp only [one_mul, pow_one, add_zero] at hv
    rw [hv, Nat.padicValNat_def, padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt Nat.one_pos hq.one_lt), add_zero]
    unfold lowBorrows
    have hset : (Ico 1 2).filter (fun i => 0 % q ^ i < p % q ^ i) = {1} := by
      ext i; simp only [mem_filter, mem_Ico, mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, _⟩; omega
      · rintro rfl; refine ⟨⟨le_rfl, by omega⟩, ?_⟩
        simp [Nat.mod_eq_of_lt hlt, hp.pos]
    rw [hset, card_singleton]

/-! ### 4. `thm:i1-pascal-base3-mod2-all-n` (Unconditional via Nagura 1952) -/

/-- Helper: every `n ≥ 4` not of the form `2 * 3^k - 1` or `3^(k+1) - 1` (`k ≥ 1`) has a unique
decomposition `n = A * 3^(j+1) + nj * 3^j + (3^j - 1)` with `nj ∈ {0, 1}` and `A ≥ 1`. -/
private lemma base3_decomp {n : ℕ} (hn : 4 ≤ n)
    (hno2 : ¬ ∃ k ≥ 1, n = 2 * 3 ^ k - 1) (hno3 : ¬ ∃ k ≥ 1, n = 3 ^ (k + 1) - 1) :
    ∃ j A nj, nj ≤ 1 ∧ 1 ≤ A ∧ n = A * 3 ^ (j + 1) + nj * 3 ^ j + (3 ^ j - 1) := by
  -- Let `j = padicValNat 3 (n + 1)` (the number of trailing 2-digits of `n` in base 3).
  let j := multiplicity 3 (n + 1)
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hdvd : 3 ^ j ∣ n + 1 := pow_multiplicity_dvd 3 (n + 1)
  rcases hdvd with ⟨m, hm⟩
  have hm_pos : 1 ≤ m := by
    by_contra h0; push_neg at h0; interval_cases m; simp at hm
  have h3ndvd : ¬ (3 ∣ m) := by
    intro h3m
    rcases h3m with ⟨t, rfl⟩
    have hdiv : 3 ^ (j + 1) ∣ n + 1 := ⟨t, by rw [pow_succ]; linarith⟩
    have := (multiplicity_dvd_iff_le (show n + 1 ≠ 0 by omega)).mp hdiv
    omega
  let A := (m - 1) / 3
  let nj := (m - 1) % 3
  have hnj : nj ≤ 1 := by
    have : m % 3 ≠ 0 := fun h0 => h3ndvd (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hm_eq : m = 3 * A + nj + 1 := by
    have := Nat.div_add_mod (m - 1) 3; omega
  have hneq : n = A * 3 ^ (j + 1) + nj * 3 ^ j + (3 ^ j - 1) := by
    have h3j : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by omega)
    have hmul : n + 1 = (3 * A + nj + 1) * 3 ^ j := by rw [hm, hm_eq, mul_comm]
    have hexp : (3 * A + nj + 1) * 3 ^ j = A * 3 ^ (j + 1) + nj * 3 ^ j + 3 ^ j := by
      rw [pow_succ]; ring
    omega
  have hA : 1 ≤ A := by
    by_contra hA0; push_neg at hA0
    have hAeq : A = 0 := by omega
    rw [hAeq, zero_mul, zero_add] at hneq
    rcases Nat.eq_zero_or_pos j with hj0 | hj
    · rw [hj0] at hneq; simp at hneq; omega
    · interval_cases nj
      · simp at hneq
        -- `n = 3^j - 1`: since `n ≥ 4`, `j ≥ 2`, so `j = (j - 1) + 1` with `j - 1 ≥ 1`.
        have hj2 : 2 ≤ j := by
          by_contra hlt; push_neg at hlt
          have hj1 : j = 1 := by omega
          rw [hj1] at hneq; simp at hneq; omega
        exact hno3 ⟨j - 1, by omega, by rw [Nat.sub_add_cancel (by omega)]; exact hneq⟩
      · exact hno2 ⟨j, hj, by
          have : 1 * 3 ^ j + (3 ^ j - 1) = 2 * 3 ^ j - 1 := by
            have : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by omega); omega
          omega⟩
  exact ⟨j, A, nj, hnj, hA, hneq⟩

/-- Prime in `(b * 3^j, (b + 1) * 3^j)` for `b ∈ {1, 2, 3}` and `j ≥ 1`, unconditional via Nagura 1952. -/
private lemma exists_prime_base3_block {b j : ℕ} (hb1 : 1 ≤ b) (hb3 : b ≤ 3) (hj : 1 ≤ j) :
    ∃ p, p.Prime ∧ b * 3 ^ j < p ∧ p < (b + 1) * 3 ^ j := by
  rcases lt_or_ge j 3 with hj_small | hj3
  · interval_cases j <;> interval_cases b
    · exact ⟨5, by decide, by omega, by omega⟩
    · exact ⟨7, by decide, by omega, by omega⟩
    · exact ⟨11, by decide, by omega, by omega⟩
    · exact ⟨11, by decide, by omega, by omega⟩
    · exact ⟨19, by decide, by omega, by omega⟩
    · exact ⟨29, by decide, by omega, by omega⟩
  · have hx : 25 ≤ b * 3 ^ j := by
      have : 27 ≤ 3 ^ j := le_trans (by norm_num : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by omega) hj3)
      nlinarith
    obtain ⟨p, hp, hlo, hhi⟩ := nagura_1952 hx
    refine ⟨p, hp, hlo, ?_⟩
    have : 6 * (b * 3 ^ j) ≤ 5 * ((b + 1) * 3 ^ j) := by nlinarith
    omega

/-- **Theorem `thm:i1-pascal-base3-mod2-all-n`** (D3, unconditional): for every `n ≥ 4`,
`{v_3(C(n, p)) mod 2 : p < n prime} = {0, 1}` if and only if
`n ∉ {2 * 3^k - 1 : k ≥ 1} ∪ {3^(k+1) - 1 : k ≥ 1}`. -/
theorem thm_i1_pascal_base3_mod2_all_n {n : ℕ} (hn : 4 ≤ n) :
    ((∃ p, p.Prime ∧ p < n ∧ Even (padicValNat 3 (n.choose p))) ∧
     (∃ p, p.Prime ∧ p < n ∧ Odd (padicValNat 3 (n.choose p)))) ↔
    (¬ (∃ k ≥ 1, n = 2 * 3 ^ k - 1) ∧ ¬ (∃ k ≥ 1, n = 3 ^ (k + 1) - 1)) := by
  have h3p : Nat.Prime 3 := by decide
  constructor
  · rintro ⟨-, ⟨p, hp, hlt, hodd⟩⟩
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hv0 := padicValNat_choose_special_eq_zero h3p (d := 2) (k := k) (by omega) (by omega) hlt.le
      rw [hv0] at hodd; exact Nat.not_odd_zero hodd
    · rintro ⟨k, hk, rfl⟩
      have hv0 := padicValNat_choose_special_eq_zero h3p (d := 1) (k := k + 1) le_rfl (by decide) (by simpa using hlt.le)
      rw [one_mul] at hv0; rw [hv0] at hodd; exact Nat.not_odd_zero hodd
  · rintro ⟨hno2, hno3⟩
    -- Even valuation exists directly from `thm_j1_even_all_odd_primes` (since `n ≥ 4 ≠ 3`)!
    obtain ⟨pe, hpe_eq, hpe_lt, hpe_ev⟩ := (thm_j1_even_all_odd_primes h3p le_rfl (n := n) (by omega)).1 (by omega)
    have hpe_prime : pe.Prime := by rcases hpe_eq with rfl | rfl <;> decide
    refine ⟨⟨pe, hpe_prime, hpe_lt, hpe_ev⟩, ?_⟩
    -- Now find an odd valuation!
    obtain ⟨j, A, nj, hnj, hA, hneq⟩ := base3_decomp hn hno2 hno3
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · -- Case 1: `j = 0`, `n = 3*A + nj`, `nj ∈ {0, 1}`. Compare `p = 2` (`1 + v_3(A)`) vs `p = 3` (`v_3(A)`).
      simp only [pow_zero, Nat.sub_self, add_zero, mul_one, zero_add, pow_one] at hneq
      have hv2 : padicValNat 3 (n.choose 2) = 1 + padicValNat 3 A := by
        have h := (kummer_split_low h3p (k := 1) (Q := A) (r := nj) (u := 2) (by omega) (by omega)).2 hA (by omega)
        rw [pow_one] at h
        rw [hneq, h]
        have hlb : lowBorrows 3 1 nj 2 = 1 := by
          unfold lowBorrows
          have hset : (Ico 1 2).filter (fun i => nj % 3 ^ i < 2 % 3 ^ i) = {1} := by
            ext i; simp only [mem_filter, mem_Ico, mem_singleton]
            constructor
            · rintro ⟨⟨h1, h2⟩, _⟩; omega
            · rintro rfl; refine ⟨⟨le_rfl, by omega⟩, ?_⟩; omega
          rw [hset, card_singleton]
        rw [hlb]
      have hv3 : padicValNat 3 (n.choose 3) = padicValNat 3 A := by
        -- `n = A * 3 + nj` (`nj ≤ 1`), `3 = 1 * 3 + 0`:
        -- Directly from `kummer_split_allmax`? No, `nj` might be `0` or `1`!
        -- Wait: we ALREADY proved this exact identity in `thm_j1_even_all_odd_primes`!
        -- Even simpler: `padicValNat 3 ((3 * A + nj).choose 3)`: use `Nat.choose_three_right`? No, `v_3(n) = v_3(A)+1` if `nj=0`, `v_3(n-1)=v_3(A)+1` if `nj=1`!
        -- Wait: `C(n, 3) = n*(n-1)*(n-2)/6`, and `v_3(6) = 1`, and among `n, n-1, n-2` ONLY ONE is divisible by 3,
        -- namely `3*A`, so `v_3(n*(n-1)*(n-2)) = v_3(3*A) = 1 + v_3(A)`, hence `v_3(C(n,3)) = v_3(A)`!!
        -- OH! THAT'S 3 LINES!
        haveI : Fact (Nat.Prime 3) := ⟨h3p⟩
        have hmul : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
          have := Nat.descFactorial_eq_factorial_mul_choose n 3
          simp [Nat.descFactorial_succ, Nat.factorial] at this
          linarith
        have h6 : padicValNat 3 6 = 1 := by rw [show (6 : ℕ) = 3 * 2 by norm_num, Nat.padicValNat_def, Nat.multiplicity_mul (by norm_num) (by norm_num), Nat.multiplicity_self (by norm_num), padicValNat.eq_zero_of_not_dvd (by decide), add_zero]
        have hc_pos : 0 < n.choose 3 := Nat.choose_pos (by omega)
        have hval := congrArg (padicValNat 3) hmul
        simp only [Nat.padicValNat_def] at hval h6 ⊢
        rw [Nat.multiplicity_mul (by norm_num) hc_pos.ne', h6,
          Nat.multiplicity_mul (Nat.mul_ne_zero (by omega) (by omega)) (by omega),
          Nat.multiplicity_mul (by omega) (by omega)] at hval
        interval_cases nj
        · -- `n = 3*A`, so `3 ∤ (3A-1)` and `3 ∤ (3A-2)`
          have h1 : multiplicity 3 (n - 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
          have h2 : multiplicity 3 (n - 2) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
          have h0 : multiplicity 3 n = 1 + multiplicity 3 A := by
            have hn3A : n = 3 * A := by omega
            rw [hn3A, Nat.multiplicity_mul (by norm_num) (by omega), Nat.multiplicity_self h3p.one_lt]
          omega
        · -- `n = 3*A + 1`, so `n - 1 = 3*A`, `3 ∤ n`, `3 ∤ (n - 2)`
          have h0 : multiplicity 3 n = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
          have h2 : multiplicity 3 (n - 2) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
          have h1 : multiplicity 3 (n - 1) = 1 + multiplicity 3 A := by
            have : n - 1 = 3 * A := by omega
            rw [this, Nat.multiplicity_mul (by norm_num) (by omega), Nat.multiplicity_self h3p.one_lt]
          omega
      rcases Nat.even_or_odd (padicValNat 3 A) with hev | hodd
      · refine ⟨2, by decide, by omega, ?_⟩
        rw [hv2]; rcases hev with ⟨t, ht⟩; exact ⟨t, by omega⟩
      · exact ⟨3, by decide, by omega, by rwa [hv3]⟩
    · -- Case 2: `j ≥ 1`.
      -- Write `n = (3 * A + nj) * 3^j + (3^j - 1)`.
      -- By `kummer_split_allmax`, for ANY `u = B * 3^j + c` with `c < 3^j` and `B ≤ 3 * A + nj`:
      -- `padicValNat 3 (n.choose u) = padicValNat 3 ((3 * A + nj).choose B)`!
      have hneq' : n = (3 * A + nj) * 3 ^ j + (3 ^ j - 1) := by
        rw [hneq, pow_succ]; ring
      rcases Nat.even_or_odd (padicValNat 3 A) with hev | hodd
      · -- Subcase 2a: `v_3(A)` is even. Take `B = nj + 1 ∈ {1, 2}` and prime `p ∈ (B * 3^j, (B + 1) * 3^j)`.
        obtain ⟨p, hp, hlo, hhi⟩ := exists_prime_base3_block (b := nj + 1) (j := j) (by omega) (by omega) hj
        have hp_lt : p < n := by
          have : (nj + 1 + 1) * 3 ^ j ≤ (3 * A + nj) * 3 ^ j := Nat.mul_le_mul_right _ (by omega)
          omega
        have hp_div : p / 3 ^ j = nj + 1 := by
          have h1 := (Nat.le_div_iff_mul_le (pow_pos h3p.pos j)).mpr (show (nj + 1) * 3 ^ j ≤ p by omega)
          have h2 := (Nat.div_lt_iff_lt_mul (pow_pos h3p.pos j)).mpr hhi
          omega
        have hp_eq : p = (nj + 1) * 3 ^ j + p % 3 ^ j := by
          have := Nat.div_add_mod p (3 ^ j); rw [hp_div, mul_comm] at this; omega
        have hval : padicValNat 3 (n.choose p) = 1 + padicValNat 3 A := by
          rw [hneq', hp_eq, kummer_split_allmax h3p (Nat.mod_lt p (pow_pos h3p.pos j)) (by omega)]
          have h := (kummer_split_low h3p (k := 1) (Q := A) (r := nj) (u := nj + 1) (by omega) (by omega)).2 hA (by omega)
          rw [pow_one, mul_comm A 3] at h
          rw [h]
          have hlb : lowBorrows 3 1 nj (nj + 1) = 1 := by
            unfold lowBorrows
            have hset : (Ico 1 2).filter (fun i => nj % 3 ^ i < (nj + 1) % 3 ^ i) = {1} := by
              ext i; simp only [mem_filter, mem_Ico, mem_singleton]
              constructor
              · rintro ⟨⟨h1, h2⟩, _⟩; omega
              · rintro rfl; refine ⟨⟨le_rfl, by omega⟩, ?_⟩; omega
            rw [hset, card_singleton]
          rw [hlb]
        refine ⟨p, hp, hp_lt, ?_⟩
        rw [hval]; rcases hev with ⟨t, ht⟩; exact ⟨t, by omega⟩
      · -- Subcase 2b: `v_3(A)` is odd (so `3 ∣ A`, `A ≥ 3`). Take `B = 3` and prime `p ∈ (3 * 3^j, 4 * 3^j)`.
        haveI : Fact (Nat.Prime 3) := ⟨h3p⟩
        have h3A : 3 ∣ A := by
          rw [Nat.padicValNat_def] at hodd
          have hpos : 1 ≤ multiplicity 3 A := by rcases hodd with ⟨t, ht⟩; omega
          simpa using (multiplicity_dvd_iff_le (p := 3) (n := 1) (by omega)).mpr hpos
        have hA3 : 3 ≤ A := Nat.le_of_dvd (by omega) h3A
        obtain ⟨p, hp, hlo, hhi⟩ := exists_prime_base3_block (b := 3) (j := j) (by omega) le_rfl hj
        have hp_lt : p < n := by
          have : 4 * 3 ^ j ≤ (3 * A + nj) * 3 ^ j := Nat.mul_le_mul_right _ (by omega)
          omega
        have hp_div : p / 3 ^ j = 3 := by
          have h1 := (Nat.le_div_iff_mul_le (pow_pos h3p.pos j)).mpr (show 3 * 3 ^ j ≤ p by omega)
          have h2 := (Nat.div_lt_iff_lt_mul (pow_pos h3p.pos j)).mpr hhi
          omega
        have hp_eq : p = 3 * 3 ^ j + p % 3 ^ j := by
          have := Nat.div_add_mod p (3 ^ j); rw [hp_div, mul_comm] at this; omega
        have hval : padicValNat 3 (n.choose p) = padicValNat 3 A := by
          rw [hneq', hp_eq, kummer_split_allmax h3p (Nat.mod_lt p (pow_pos h3p.pos j)) (by omega)]
          -- Same 3-line `C(3*A + nj, 3)` calculation!
          set M := 3 * A + nj with hM_def
          change padicValNat 3 (M.choose 3) = padicValNat 3 A
          have hmul : 6 * M.choose 3 = M * (M - 1) * (M - 2) := by
            have := Nat.descFactorial_eq_factorial_mul_choose M 3
            simp [Nat.descFactorial_succ, Nat.factorial] at this; linarith
          have h6 : padicValNat 3 6 = 1 := by rw [show (6 : ℕ) = 3 * 2 by norm_num, Nat.padicValNat_def, Nat.multiplicity_mul (by norm_num) (by norm_num), Nat.multiplicity_self (by norm_num), padicValNat.eq_zero_of_not_dvd (by decide), add_zero]
          have hc_pos : 0 < M.choose 3 := Nat.choose_pos (by omega)
          have hvalM := congrArg (padicValNat 3) hmul
          simp only [Nat.padicValNat_def] at hvalM h6 ⊢
          rw [Nat.multiplicity_mul (by norm_num) hc_pos.ne', h6,
            Nat.multiplicity_mul (Nat.mul_ne_zero (by omega) (by omega)) (by omega), Nat.multiplicity_mul (by omega) (by omega)] at hvalM
          interval_cases nj
          · have h1 : multiplicity 3 (M - 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
            have h2 : multiplicity 3 (M - 2) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
            have h0 : multiplicity 3 M = 1 + multiplicity 3 A := by
              have : M = 3 * A := by omega
              rw [this, Nat.multiplicity_mul (by norm_num) (by omega), Nat.multiplicity_self h3p.one_lt]
            omega
          · have h0 : multiplicity 3 M = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
            have h2 : multiplicity 3 (M - 2) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
            have h1 : multiplicity 3 (M - 1) = 1 + multiplicity 3 A := by
              have : M - 1 = 3 * A := by omega
              rw [this, Nat.multiplicity_mul (by norm_num) (by omega), Nat.multiplicity_self h3p.one_lt]
            omega
        exact ⟨p, hp, hp_lt, by rwa [hval]⟩

/-! ### 5. `thm:j1-odd-base5-all-n` (Unconditional via Nagura 1952) -/

private def base5SmallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

private def base5ResidueOK (r vQ : ℕ) : Bool :=
  base5SmallPrimes.any fun p =>
    if p ≤ r then (lowBorrows 5 2 r p) % 2 == 1
    else (lowBorrows 5 2 r p + vQ) % 2 == 1

private def base5PrimesLt125 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]

private lemma base5PrimesLt125_prime : ∀ p ∈ base5PrimesLt125, p.Prime := by
  intro p hp
  simp only [base5PrimesLt125, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> norm_num

private def checkBase5Res : Bool :=
  (List.range 24).all fun r =>
    (List.range 2).all fun vQ =>
      ((r == 4 || r == 9 || r == 14 || r == 19) && vQ == 1) || base5ResidueOK r vQ

private lemma checkBase5Res_ok : checkBase5Res = true := by decide

private lemma base5_residue_check (r : ℕ) (hr : r < 24) (vQ : ℕ) (hv : vQ < 2) :
    ((r = 4 ∨ r = 9 ∨ r = 14 ∨ r = 19) ∧ vQ = 1) ∨ base5ResidueOK r vQ = true := by
  have h := List.all_eq_true.mp checkBase5Res_ok r (List.mem_range.mpr hr)
  have h2 := List.all_eq_true.mp h vQ (List.mem_range.mpr hv)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h2
  rcases h2 with ⟨h4, hv1⟩ | hok
  · left; exact ⟨by omega, hv1⟩
  · right; exact hok

private def checkBase5Small : Bool :=
  (List.range 125).all fun n =>
    n < 3 || n == 3 || n == 4 || n == 8 || n == 9 || n == 13 || n == 14 || n == 18 || n == 19 ||
    n == 24 || n == 49 || n == 74 || n == 99 || n == 124 ||
    base5PrimesLt125.any (fun p => p < n && lowBorrows 5 3 n p % 2 == 1)

private lemma checkBase5Small_ok : checkBase5Small = true := by decide

private lemma base5_small_check (n : ℕ) (hn3 : 3 ≤ n) (hn125 : n < 125) :
    (n = 3 ∨ n = 4 ∨ n = 8 ∨ n = 9 ∨ n = 13 ∨ n = 14 ∨ n = 18 ∨ n = 19 ∨
     n = 24 ∨ n = 49 ∨ n = 74 ∨ n = 99 ∨ n = 124) ∨
    ∃ p ∈ base5PrimesLt125, p < n ∧ lowBorrows 5 3 n p % 2 = 1 := by
  have h := List.all_eq_true.mp checkBase5Small_ok n (List.mem_range.mpr hn125)
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with (((((((((((((h1 | h1) | h1) | h1) | h1) | h1) | h1) | h1) | h1) | h1) | h1) | h1) | h1) | h1) | ⟨p, hp, hlt, hlb⟩
  · omega
  · left; left; exact h1
  · left; right; left; exact h1
  · left; right; right; left; exact h1
  · left; right; right; right; left; exact h1
  · left; right; right; right; right; left; exact h1
  · left; right; right; right; right; right; left; exact h1
  · left; right; right; right; right; right; right; left; exact h1
  · left; right; right; right; right; right; right; right; left; exact h1
  · left; right; right; right; right; right; right; right; right; left; exact h1
  · left; right; right; right; right; right; right; right; right; right; left; exact h1
  · left; right; right; right; right; right; right; right; right; right; right; left; exact h1
  · left; right; right; right; right; right; right; right; right; right; right; right; left; exact h1
  · left; right; right; right; right; right; right; right; right; right; right; right; right; exact h1
  · right; exact ⟨p, hp, hlt, hlb⟩

/-- **Theorem `thm:j1-odd-base5-all-n`** (D3, unconditional): for every `n ≥ 3`,
there exists a prime `p < n` with `Odd (padicValNat 5 (n.choose p))` if and only if
`n ∉ {d * 5^k - 1 : 1 ≤ d ≤ 4, k ≥ 1} ∪ {3, 8, 13, 18}`. -/
theorem thm_j1_odd_base5_all_n {n : ℕ} (hn : 3 ≤ n) :
    (∃ p, p.Prime ∧ p < n ∧ Odd (padicValNat 5 (n.choose p))) ↔
    (¬ (∃ d k, 1 ≤ d ∧ d ≤ 4 ∧ 1 ≤ k ∧ n = d * 5 ^ k - 1) ∧
     n ≠ 3 ∧ n ≠ 8 ∧ n ≠ 13 ∧ n ≠ 18) := by
  have h5p : Nat.Prime 5 := by decide
  haveI : Fact (Nat.Prime 5) := ⟨h5p⟩
  constructor
  · rintro ⟨p, hp, hlt, hodd⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨d, k, hd1, hd4, hk1, rfl⟩
      have hv0 := padicValNat_choose_special_eq_zero h5p hd1 (by omega) hlt.le
      rw [hv0] at hodd; exact Nat.not_odd_zero hodd
    · rintro rfl
      rw [kummer_card h5p hlt.le (by norm_num : 3 < 5 ^ 2)] at hodd
      have : ∀ p < 3, p.Prime → lowBorrows 5 2 3 p % 2 = 0 := by decide
      have := this p hlt hp; rcases hodd with ⟨t, ht⟩; omega
    · rintro rfl
      rw [kummer_card h5p hlt.le (by norm_num : 8 < 5 ^ 2)] at hodd
      have : ∀ p < 8, p.Prime → lowBorrows 5 2 8 p % 2 = 0 := by decide
      have := this p hlt hp; rcases hodd with ⟨t, ht⟩; omega
    · rintro rfl
      rw [kummer_card h5p hlt.le (by norm_num : 13 < 5 ^ 2)] at hodd
      have : ∀ p < 13, p.Prime → lowBorrows 5 2 13 p % 2 = 0 := by decide
      have := this p hlt hp; rcases hodd with ⟨t, ht⟩; omega
    · rintro rfl
      rw [kummer_card h5p hlt.le (by norm_num : 18 < 5 ^ 2)] at hodd
      have : ∀ p < 18, p.Prime → lowBorrows 5 2 18 p % 2 = 0 := by decide
      have := this p hlt hp; rcases hodd with ⟨t, ht⟩; omega
  · rintro ⟨hno_fam, hn3, hn8, hn13, hn18⟩
    rcases lt_or_ge n 125 with hsmall | h125
    · -- Direct finite verification for `3 ≤ n < 125`
      rcases base5_small_check n hn hsmall with hex | ⟨p, hp_mem, hlt, hlb⟩
      · exfalso
        rcases hex with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hn3 rfl
        · exact hno_fam ⟨1, 1, by omega, by omega, by omega, by norm_num⟩
        · exact hn8 rfl
        · exact hno_fam ⟨2, 1, by omega, by omega, by omega, by norm_num⟩
        · exact hn13 rfl
        · exact hno_fam ⟨3, 1, by omega, by omega, by omega, by norm_num⟩
        · exact hn18 rfl
        · exact hno_fam ⟨4, 1, by omega, by omega, by omega, by norm_num⟩
        · exact hno_fam ⟨1, 2, by omega, by omega, by omega, by norm_num⟩
        · exact hno_fam ⟨2, 2, by omega, by omega, by omega, by norm_num⟩
        · exact hno_fam ⟨3, 2, by omega, by omega, by omega, by norm_num⟩
        · exact hno_fam ⟨4, 2, by omega, by omega, by omega, by norm_num⟩
        · exact hno_fam ⟨1, 3, by omega, by omega, by omega, by norm_num⟩
      · refine ⟨p, base5PrimesLt125_prime p hp_mem, hlt, ?_⟩
        rw [kummer_card h5p hlt.le (show n < 5 ^ 3 by omega)]
        exact Nat.odd_iff.mpr hlb
    · -- `n ≥ 125`: split on `n % 25 < 24` (Case 1) vs `n % 25 = 24` (Case 2)
      rcases lt_or_ge (n % 25) 24 with hr24 | hr24
      · -- Case 1: `n = 25 * Q + r` with `Q ≥ 5`, `r ≤ 23`.
        let Q := n / 25
        let r := n % 25
        have hQ : 5 ≤ Q := by omega
        have hr : r < 25 := by omega
        have hneq : n = Q * 5 ^ 2 + r := by
          have := Nat.div_add_mod n 25; norm_num; omega
        rcases base5_residue_check r hr24 (padicValNat 5 Q % 2) (Nat.mod_lt _ (by omega)) with
          ⟨hr_sp, hvQ_odd⟩ | hok
        · -- `r ∈ {4, 9, 14, 19}` and `padicValNat 5 Q % 2 = 1`: take `p = 29`!
          -- `n - 29 = 25*(Q - 1) + (r - 4)`, and `29 = 1 * 25 + 4` with `4 ≤ r`!
          -- Even simpler: `n = (5 * (Q/1) + r/5) * 5 + 4`, `29 = 5 * 5 + 4`:
          -- By `kummer_split_allmax` at `k = 1` (`4 = 5^1 - 1`)!
          -- `padicValNat 5 (n.choose 29) = padicValNat 5 ((5 * Q + r / 5).choose 5)`!
          -- Wait: `5 * Q + r / 5`: `r/5 ∈ {0, 1, 2, 3} < 5`, and we choose `5`!
          -- Better: `r = 5 * t + 4` (`t ∈ {0, 1, 2, 3}`), `29 = 5 * 5 + 4`, so `kummer_split_allmax` at `k = 1` gives
          -- `padicValNat 5 ((5 * Q + t).choose 5)`!
          -- And `5 * Q + t` with `u = 5`: `t < 5`, so by `kummer_card` at `k = 1`, `v_5(C(5Q+t, 5)) = v_5(Q)` (same as `hvq` in `thm_j1_even`)!
          have hr4 : r % 5 = 4 := by
            rcases hr_sp with h | h | h | h <;> omega
          let t := r / 5
          have ht : t < 5 := by omega
          have hneq5 : n = (Q * 5 + t) * 5 ^ 1 + (5 ^ 1 - 1) := by
            have := Nat.div_add_mod r 5; norm_num at *; omega
          have h29 : (29 : ℕ) = 5 * 5 ^ 1 + 4 := by norm_num
          have hval : padicValNat 5 (n.choose 29) = padicValNat 5 Q := by
            rw [hneq5, h29, kummer_split_allmax h5p (by norm_num : 4 < 5 ^ 1) (by omega)]
            -- Now prove `padicValNat 5 ((Q * 5 + t).choose 5) = padicValNat 5 Q`:
            -- `5! * C(M, 5) = M*(M-1)*(M-2)*(M-3)*(M-4)`, `v_5(5!) = 1`, and among the 5 consecutive
            -- integers `M, ..., M-4`, ONLY `Q * 5` is divisible by 5 (since `t ≤ 4`)!
            set M := Q * 5 + t with hM_def
            change padicValNat 5 (M.choose 5) = padicValNat 5 Q
            have hM : 25 ≤ M := by omega
            have hmul : 120 * M.choose 5 = M * (M - 1) * (M - 2) * (M - 3) * (M - 4) := by
              have := Nat.descFactorial_eq_factorial_mul_choose M 5
              simp [Nat.descFactorial_succ, Nat.factorial] at this; linarith
            have h120 : padicValNat 5 120 = 1 := by rw [show (120 : ℕ) = 5 * 24 by norm_num, Nat.padicValNat_def, Nat.multiplicity_mul (by norm_num) (by norm_num), Nat.multiplicity_self (by norm_num), padicValNat.eq_zero_of_not_dvd (by decide), add_zero]
            have hc_pos : 0 < M.choose 5 := Nat.choose_pos (by omega)
            have hvm := congrArg (padicValNat 5) hmul
            simp only [Nat.padicValNat_def] at hvm h120 ⊢
            have hM0 : M ≠ 0 := by omega
            have hM1 : M - 1 ≠ 0 := by omega
            have hM2 : M - 2 ≠ 0 := by omega
            have hM3 : M - 3 ≠ 0 := by omega
            have hM4 : M - 4 ≠ 0 := by omega
            rw [Nat.multiplicity_mul (by norm_num) hc_pos.ne', h120,
              Nat.multiplicity_mul (Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero hM0 hM1) hM2) hM3) hM4,
              Nat.multiplicity_mul (Nat.mul_ne_zero (Nat.mul_ne_zero hM0 hM1) hM2) hM3,
              Nat.multiplicity_mul (Nat.mul_ne_zero hM0 hM1) hM2,
              Nat.multiplicity_mul hM0 hM1] at hvm
            have hQ5 : multiplicity 5 (Q * 5) = multiplicity 5 Q + 1 := by
              rw [Nat.multiplicity_mul (by omega) (by norm_num), Nat.multiplicity_self h5p.one_lt]
            interval_cases t
            · have h1 : multiplicity 5 (M - 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
              have h2 : multiplicity 5 (M - 2) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
              have h3 : multiplicity 5 (M - 3) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
              have h4 : multiplicity 5 (M - 4) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
              have h0 : multiplicity 5 M = multiplicity 5 Q + 1 := by
                have : M = Q * 5 := by omega
                rw [this, hQ5]
              omega
            · have h0 : multiplicity 5 M = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
              have h2 : multiplicity 5 (M - 2) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
              have h3 : multiplicity 5 (M - 3) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
              have h4 : multiplicity 5 (M - 4) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
              have h1 : multiplicity 5 (M - 1) = multiplicity 5 Q + 1 := by
                have : M - 1 = Q * 5 := by omega
                rw [this, hQ5]
              omega
            · have h0 : multiplicity 5 M = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
              have h1 : multiplicity 5 (M - 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
              have h3 : multiplicity 5 (M - 3) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
              have h4 : multiplicity 5 (M - 4) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
              have h2 : multiplicity 5 (M - 2) = multiplicity 5 Q + 1 := by
                have : M - 2 = Q * 5 := by omega
                rw [this, hQ5]
              omega
            · have h0 : multiplicity 5 M = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
              have h1 : multiplicity 5 (M - 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
              have h2 : multiplicity 5 (M - 2) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
              have h4 : multiplicity 5 (M - 4) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
              have h3 : multiplicity 5 (M - 3) = multiplicity 5 Q + 1 := by
                have : M - 3 = Q * 5 := by omega
                rw [this, hQ5]
              omega
            · have h0 : multiplicity 5 M = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
              have h1 : multiplicity 5 (M - 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
              have h2 : multiplicity 5 (M - 2) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
              have h3 : multiplicity 5 (M - 3) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
              have h4 : multiplicity 5 (M - 4) = multiplicity 5 Q + 1 := by
                have : M - 4 = Q * 5 := by omega
                rw [this, hQ5]
              omega
          exact ⟨29, by decide, by omega, by rw [hval]; exact Nat.odd_iff.mpr hvQ_odd⟩
        · -- `base5ResidueOK r (padicValNat 5 Q % 2) = true`: extract the witnessing prime `p ∈ base5SmallPrimes`!
          unfold base5ResidueOK at hok
          rw [List.any_eq_true] at hok
          obtain ⟨p, hp_mem, hp_ok⟩ := hok
          have hp : p.Prime ∧ p < 25 := by
            simp only [base5SmallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp_mem
            rcases hp_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by omega⟩
          refine ⟨p, hp.1, by omega, ?_⟩
          by_cases hpr : p ≤ r
          · rw [if_pos hpr, beq_iff_eq] at hp_ok
            rw [hneq, (kummer_split_low h5p (k := 2) (Q := Q) (r := r) (u := p) (by norm_num; omega) (by norm_num; omega)).1 hpr,
              kummer_card h5p hpr (show r < 5 ^ 2 by norm_num; exact hr)]
            exact Nat.odd_iff.mpr hp_ok
          · rw [if_neg hpr, beq_iff_eq] at hp_ok
            rw [hneq, (kummer_split_low h5p (k := 2) (Q := Q) (r := r) (u := p) (by norm_num; omega) (by norm_num; omega)).2 (by omega) (by omega)]
            exact Nat.odd_iff.mpr (by rw [Nat.add_mod] at hp_ok ⊢; simp at hp_ok; omega)
      · -- Case 2: `n % 25 = 24`, so `j0 := padicValNat 5 (n + 1) ≥ 2`!
        let j0 := multiplicity 5 (n + 1)
        have hj0 : 2 ≤ j0 := (multiplicity_dvd_iff_le (show n + 1 ≠ 0 by omega)).mp (show 5 ^ 2 ∣ n + 1 by norm_num; omega)
        have hdvd : 5 ^ j0 ∣ n + 1 := pow_multiplicity_dvd 5 (n + 1)
        rcases hdvd with ⟨m, hm⟩
        have hm_pos : 1 ≤ m := by
          by_contra h0; push_neg at h0; interval_cases m; simp at hm
        have h5ndvd : ¬ (5 ∣ m) := by
          rintro ⟨t, rfl⟩
          have : 5 ^ (j0 + 1) ∣ n + 1 := ⟨t, by rw [pow_succ]; linarith⟩
          have := (multiplicity_dvd_iff_le (show n + 1 ≠ 0 by omega)).mp this
          omega
        let Q := (m - 1) / 5
        let nj := (m - 1) % 5
        have hnj : nj ≤ 3 := by
          have : m % 5 ≠ 0 := fun h0 => h5ndvd (Nat.dvd_of_mod_eq_zero h0)
          omega
        have hm_eq : m = 5 * Q + nj + 1 := by
          have := Nat.div_add_mod (m - 1) 5; omega
        have hQ : 1 ≤ Q := by
          by_contra hQ0; push_neg at hQ0
          have hQe : Q = 0 := by omega
          rw [hQe, mul_zero, zero_add] at hm_eq
          have h5j : 1 ≤ 5 ^ j0 := Nat.one_le_pow j0 5 (by omega)
          have hn_eq : n = (nj + 1) * 5 ^ j0 - 1 := by
            have : n + 1 = (nj + 1) * 5 ^ j0 := by rw [hm, hm_eq, mul_comm]
            omega
          exact hno_fam ⟨nj + 1, j0, by omega, by omega, by omega, hn_eq⟩
        have hneq : n = (5 * Q + nj) * 5 ^ j0 + (5 ^ j0 - 1) := by
          have h5j : 1 ≤ 5 ^ j0 := Nat.one_le_pow j0 5 (by omega)
          have hmul : n + 1 = (5 * Q + nj + 1) * 5 ^ j0 := by rw [hm, hm_eq, mul_comm]
          have : (5 * Q + nj + 1) * 5 ^ j0 = (5 * Q + nj) * 5 ^ j0 + 5 ^ j0 := by ring
          omega
        -- Compare `v_5(Q)` even vs odd!
        rcases Nat.even_or_odd (padicValNat 5 Q) with hev | hodd
        · -- `v_5(Q)` even: take prime `p ∈ ((nj + 1) * 5^j0, (nj + 2) * 5^j0)` via Nagura 1952!
          have hx : 25 ≤ (nj + 1) * 5 ^ j0 := by
            have : 25 ≤ 5 ^ j0 := le_trans (by norm_num : 25 ≤ 5 ^ 2) (Nat.pow_le_pow_right (by omega) hj0)
            nlinarith
          obtain ⟨p, hp, hlo, hhi⟩ := nagura_1952 hx
          have hhi' : p < (nj + 2) * 5 ^ j0 := by
            have : 6 * ((nj + 1) * 5 ^ j0) ≤ 5 * ((nj + 2) * 5 ^ j0) := by nlinarith
            omega
          have hp_lt : p < n := by
            have : (nj + 2) * 5 ^ j0 ≤ (5 * Q + nj) * 5 ^ j0 := Nat.mul_le_mul_right _ (by omega)
            omega
          have hp_div : p / 5 ^ j0 = nj + 1 := by
            have h1 := (Nat.le_div_iff_mul_le (pow_pos h5p.pos j0)).mpr (show (nj + 1) * 5 ^ j0 ≤ p by omega)
            have h2 := (Nat.div_lt_iff_lt_mul (pow_pos h5p.pos j0)).mpr hhi'
            omega
          have hp_eq : p = (nj + 1) * 5 ^ j0 + p % 5 ^ j0 := by
            have := Nat.div_add_mod p (5 ^ j0); rw [hp_div, mul_comm] at this; omega
          have hval : padicValNat 5 (n.choose p) = 1 + padicValNat 5 Q := by
            rw [hneq, hp_eq, kummer_split_allmax h5p (Nat.mod_lt p (pow_pos h5p.pos j0)) (by omega)]
            have h := (kummer_split_low h5p (k := 1) (Q := Q) (r := nj) (u := nj + 1) (by omega) (by omega)).2 hQ (by omega)
            rw [pow_one, mul_comm Q 5] at h
            rw [h]
            have hlb : lowBorrows 5 1 nj (nj + 1) = 1 := by
              unfold lowBorrows
              have hset : (Ico 1 2).filter (fun i => nj % 5 ^ i < (nj + 1) % 5 ^ i) = {1} := by
                ext i; simp only [mem_filter, mem_Ico, mem_singleton]
                constructor
                · rintro ⟨⟨h1, h2⟩, _⟩; omega
                · rintro rfl; refine ⟨⟨le_rfl, by omega⟩, ?_⟩; omega
              rw [hset, card_singleton]
            rw [hlb]
          refine ⟨p, hp, hp_lt, ?_⟩
          rw [hval]; rcases hev with ⟨t, ht⟩; exact ⟨t, by omega⟩
        · -- `v_5(Q)` odd: so `5 ∣ Q`, `Q ≥ 5`. Take prime `p ∈ (5 * 5^j0, 6 * 5^j0)` via Nagura 1952!
          have h5Q : 5 ∣ Q := by
            rw [Nat.padicValNat_def] at hodd
            have hpos : 1 ≤ multiplicity 5 Q := by rcases hodd with ⟨t, ht⟩; omega
            simpa using (multiplicity_dvd_iff_le (p := 5) (n := 1) (by omega)).mpr hpos
          have hQ5 : 5 ≤ Q := Nat.le_of_dvd (by omega) h5Q
          have hx : 25 ≤ 5 * 5 ^ j0 := by
            have : 25 ≤ 5 ^ j0 := le_trans (by norm_num : 25 ≤ 5 ^ 2) (Nat.pow_le_pow_right (by omega) hj0)
            omega
          obtain ⟨p, hp, hlo, hhi⟩ := nagura_1952 hx
          have hhi' : p < 6 * 5 ^ j0 := by omega
          have hp_lt : p < n := by
            have : 6 * 5 ^ j0 ≤ (5 * Q + nj) * 5 ^ j0 := Nat.mul_le_mul_right _ (by omega)
            omega
          have hp_div : p / 5 ^ j0 = 5 := by
            have h1 := (Nat.le_div_iff_mul_le (pow_pos h5p.pos j0)).mpr (show 5 * 5 ^ j0 ≤ p by omega)
            have h2 := (Nat.div_lt_iff_lt_mul (pow_pos h5p.pos j0)).mpr hhi'
            omega
          have hp_eq : p = 5 * 5 ^ j0 + p % 5 ^ j0 := by
            have := Nat.div_add_mod p (5 ^ j0); rw [hp_div, mul_comm] at this; omega
          have hval : padicValNat 5 (n.choose p) = padicValNat 5 Q := by
            rw [hneq, hp_eq, kummer_split_allmax h5p (Nat.mod_lt p (pow_pos h5p.pos j0)) (by omega)]
            -- `padicValNat 5 ((5 * Q + nj).choose 5) = padicValNat 5 Q`
            set M := 5 * Q + nj with hM_def
            change padicValNat 5 (M.choose 5) = padicValNat 5 Q
            have hM : 25 ≤ M := by omega
            have hmul : 120 * M.choose 5 = M * (M - 1) * (M - 2) * (M - 3) * (M - 4) := by
              have := Nat.descFactorial_eq_factorial_mul_choose M 5
              simp [Nat.descFactorial_succ, Nat.factorial] at this; linarith
            have h120 : padicValNat 5 120 = 1 := by rw [show (120 : ℕ) = 5 * 24 by norm_num, Nat.padicValNat_def, Nat.multiplicity_mul (by norm_num) (by norm_num), Nat.multiplicity_self (by norm_num), padicValNat.eq_zero_of_not_dvd (by decide), add_zero]
            have hc_pos : 0 < M.choose 5 := Nat.choose_pos (by omega)
            have hvm := congrArg (padicValNat 5) hmul
            simp only [Nat.padicValNat_def] at hvm h120 ⊢
            have hM0 : M ≠ 0 := by omega
            have hM1 : M - 1 ≠ 0 := by omega
            have hM2 : M - 2 ≠ 0 := by omega
            have hM3 : M - 3 ≠ 0 := by omega
            have hM4 : M - 4 ≠ 0 := by omega
            rw [Nat.multiplicity_mul (by norm_num) hc_pos.ne', h120,
              Nat.multiplicity_mul (Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero hM0 hM1) hM2) hM3) hM4,
              Nat.multiplicity_mul (Nat.mul_ne_zero (Nat.mul_ne_zero hM0 hM1) hM2) hM3,
              Nat.multiplicity_mul (Nat.mul_ne_zero hM0 hM1) hM2,
              Nat.multiplicity_mul hM0 hM1] at hvm
            have hQ5v : multiplicity 5 (5 * Q) = 1 + multiplicity 5 Q := by
              rw [Nat.multiplicity_mul (by norm_num) (by omega), Nat.multiplicity_self h5p.one_lt]
            interval_cases nj
            · have h1 : multiplicity 5 (M - 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
              have h2 : multiplicity 5 (M - 2) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
              have h3 : multiplicity 5 (M - 3) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
              have h4 : multiplicity 5 (M - 4) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
              have h0 : multiplicity 5 M = 1 + multiplicity 5 Q := by
                have : M = 5 * Q := by omega
                rw [this, hQ5v]
              omega
            · have h0 : multiplicity 5 M = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
              have h2 : multiplicity 5 (M - 2) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
              have h3 : multiplicity 5 (M - 3) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
              have h4 : multiplicity 5 (M - 4) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
              have h1 : multiplicity 5 (M - 1) = 1 + multiplicity 5 Q := by
                have : M - 1 = 5 * Q := by omega
                rw [this, hQ5v]
              omega
            · have h0 : multiplicity 5 M = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
              have h1 : multiplicity 5 (M - 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
              have h3 : multiplicity 5 (M - 3) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
              have h4 : multiplicity 5 (M - 4) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
              have h2 : multiplicity 5 (M - 2) = 1 + multiplicity 5 Q := by
                have : M - 2 = 5 * Q := by omega
                rw [this, hQ5v]
              omega
            · have h0 : multiplicity 5 M = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
              have h1 : multiplicity 5 (M - 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
              have h2 : multiplicity 5 (M - 2) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
              have h4 : multiplicity 5 (M - 4) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
              have h3 : multiplicity 5 (M - 3) = 1 + multiplicity 5 Q := by
                have : M - 3 = 5 * Q := by omega
                rw [this, hQ5v]
              omega
          exact ⟨p, hp, hp_lt, by rwa [hval]⟩

end D3KummerAllN1
end DigitSums

#print axioms DigitSums.D3KummerAllN1.prop_bothparities
#print axioms DigitSums.D3KummerAllN1.thm_j1_even_all_odd_primes
#print axioms DigitSums.D3KummerAllN1.thm_i1_pascal_base3_mod2_all_n
#print axioms DigitSums.D3KummerAllN1.thm_j1_odd_base5_all_n
