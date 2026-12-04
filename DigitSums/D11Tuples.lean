import Mathlib

/-!
# D11 §7 and D12 §8: the printed admissible tuples, the digit guard, dense divisibility

Papers: `papers/D11-level-half/level_half.tex` (Section 7, "Bounded gaps with a digit
congruence") and `papers/D12-block-functions/block_functions.tex` (Section 8, "Bounded gaps",
and Appendix "The 154-tuples").

* `Admissible`, the Boolean checker `checkAdm` with a missed-residue certificate, and its
  correctness `admissible_of_checkAdm` (primes `p > k` by pigeonhole, `misses_of_length_lt`).
* Digit sums `sg g n = (Nat.digits g n).sum`, block-additive functions `Phi`, `u11`, and the
  Rudin–Shapiro sequence `rs`, with computable bridges (`digits_sum_eq_dsumN`, `Phi_eq_PhiN`).
* The six printed 154-tuples (extracted from the `.tex` sources by script), each with
  admissibility, ordering, endpoints, diameter and the stated digit conditions checked by
  kernel `decide`: `d11Base2_spec`, `d11Base10_spec`, `d11Parity_spec`, `d12RS_spec`,
  `d12Joint1_spec`, `d12Joint2_spec`.
* D12 Lemma `lem:guard` (`guard`), its Rudin–Shapiro form `rs_guard`, and D11 eq. `eq:gp_carry`
  (`sg_add_of_dvd`).
* D11 Corollary `cor:gp_numbers`(3), the tuple `1 + Q g^j` (`cor_gp_numbers_tuple`).
* D11 Lemma `lem:gp_dense`: the greedy split (`gp_dense_split`), the level inequality
  (`gp_dense_level`) and automatic coprimality (`gp_dense_auto_coprime`).
* D11 Theorem `thm:gp_main`: the elementary steps of the deduction (`gp_crit_step`,
  `eventually_pos_of_main_term`, `gp_positivity`, `gp_consecutive_pair`, `gp_main_pair_digits`).
  The analytic inputs (Lemmas `lem:gp_main`, `lem:gp_error`, the value of `M_k`) are not
  formalized; these theorems are the deduction with those inputs abstracted as real numbers.
-/

namespace DigitSums
namespace D11Tuples

/-! ## Admissibility -/

/-- A finite list `H` of natural numbers is *admissible* if for every prime `p` it misses
some residue class modulo `p`. -/
def Admissible (H : List ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ a < p, ∀ h ∈ H, h % p ≠ a

/-- Pigeonhole: a list shorter than `p` misses a class modulo `p`. -/
theorem misses_of_length_lt (H : List ℕ) (p : ℕ) (hp : H.length < p) :
    ∃ a < p, ∀ h ∈ H, h % p ≠ a := by
  classical
  have hcard : (H.map (· % p)).toFinset.card < (Finset.range p).card := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt ((List.toFinset_card_le _).trans (by simp)) hp
  obtain ⟨a, ha, hna⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨a, Finset.mem_range.mp ha, fun h hh he => hna ?_⟩
  simp only [List.mem_toFinset, List.mem_map]
  exact ⟨h, hh, he⟩

/-- The Boolean checker: every certificate entry `(p, a)` has `2 ≤ p`, `a < p` and no element
of `H` is `≡ a (mod p)`; every `m ∈ [2, k]` is divisible by some certificate modulus; and
`H` has length `≤ k`. -/
def checkAdm (k : ℕ) (H : List ℕ) (cert : List (ℕ × ℕ)) : Bool :=
  (H.length ≤ k) &&
  cert.all (fun c => 2 ≤ c.1 && c.2 < c.1 && H.all (fun h => h % c.1 != c.2)) &&
  (List.range (k + 1)).all (fun m => m < 2 || cert.any (fun c => m % c.1 == 0))

theorem admissible_of_checkAdm (k : ℕ) (H : List ℕ) (cert : List (ℕ × ℕ))
    (hc : checkAdm k H cert = true) : Admissible H := by
  simp only [checkAdm, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq, bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨hlen, hcert⟩, hcov⟩ := hc
  intro p hp
  by_cases hpk : p ≤ k
  · rcases hcov p (by omega) with h2 | ⟨c, hc, hdiv⟩
    · exact absurd hp.two_le (by omega)
    · obtain ⟨⟨h2, hlt⟩, hall⟩ := hcert c hc
      have hdvd : c.1 ∣ p := Nat.dvd_of_mod_eq_zero hdiv
      have : c.1 = p := ((Nat.dvd_prime hp).mp hdvd).resolve_left (by omega)
      subst this
      exact ⟨c.2, hlt, fun h hh => hall h hh⟩
  · exact misses_of_length_lt H p (by omega)

/-! ## Digits -/

/-- The base-`g` digit of `n` at position `m`. -/
def dig (g n m : ℕ) : ℕ := n / g ^ m % g

/-- The digit sum computed from the first `N` positions. -/
def dsumN (g N n : ℕ) : ℕ := ((List.range N).map (dig g n)).sum

/-- For `n < g^N` the Mathlib digit sum `(Nat.digits g n).sum` equals `dsumN g N n`. -/
theorem digits_sum_eq_dsumN (g : ℕ) (hg : 2 ≤ g) :
    ∀ N n : ℕ, n < g ^ N → (Nat.digits g n).sum = dsumN g N n := by
  intro N
  induction N with
  | zero => intro n hn; simp at hn; subst hn; simp [dsumN]
  | succ N ih =>
    intro n hn
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      have : dig g 0 = fun _ => 0 := funext fun m => by simp [dig]
      simp [dsumN, this]
    · have hd : n / g < g ^ N := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; rwa [← pow_succ]
      obtain ⟨b, rfl⟩ : ∃ b, g = b + 2 := ⟨g - 2, by omega⟩
      rw [Nat.digits_def' (by omega) hpos, List.sum_cons, ih _ hd]
      simp only [dsumN, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
      congr 1
      · simp [dig]
      · congr 1
        apply List.map_congr_left
        intro m _
        simp [dig, Nat.div_div_eq_div_mul, pow_succ', Function.comp]

/-! ## Block-additive functions (D12 §1) and the digit guard (D12 Lemma `lem:guard`) -/

/-- The window of `r` consecutive base-`g` digits of `n` starting at position `m`. -/
def window (g r n m : ℕ) : Fin r → ℕ := fun j => dig g n (m + j)

/-- `Φ_r` truncated to the block start positions `m < N`. -/
def PhiN (g r : ℕ) (φ : (Fin r → ℕ) → ℤ) (N n : ℕ) : ℤ :=
  ((List.range N).map fun m => φ (window g r n m)).sum

/-- The block-additive function `Φ_r(n) = Σ_{m ≥ 0} φ(ε_m(n), …, ε_{m+r-1}(n))` (D12 §1).
Block start positions `m ≥ n + 1` read only zero digits, so the sum over `m ≤ n` is the full sum
when `φ(0, …, 0) = 0` (see `Phi_eq_PhiN`). -/
def Phi (g r : ℕ) (φ : (Fin r → ℕ) → ℤ) (n : ℕ) : ℤ := PhiN g r φ (n + 1) n

theorem dig_eq_zero_of_lt {g n m : ℕ} (h : n < g ^ m) : dig g n m = 0 := by
  simp [dig, Nat.div_eq_of_lt h]

theorem window_eq_zero {g r n m N : ℕ} (hg : 1 ≤ g) (hn : n < g ^ N) (hm : N ≤ m) :
    window g r n m = 0 := by
  funext j
  exact dig_eq_zero_of_lt (lt_of_lt_of_le hn (Nat.pow_le_pow_right hg (by omega)))

theorem PhiN_stable {g r : ℕ} (φ : (Fin r → ℕ) → ℤ) (hφ : φ 0 = 0) {n N : ℕ} (hg : 1 ≤ g)
    (hn : n < g ^ N) (d : ℕ) : PhiN g r φ (N + d) n = PhiN g r φ N n := by
  unfold PhiN
  rw [List.range_add, List.map_append, List.sum_append, List.map_map]
  have : ((List.range d).map ((fun m => φ (window g r n m)) ∘ (N + ·))).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    simp only [List.mem_map, Function.comp] at hx
    obtain ⟨m, _, rfl⟩ := hx
    rw [window_eq_zero hg hn (by omega), hφ]
  rw [this, add_zero]

theorem lt_pow_succ_self {g : ℕ} (hg : 2 ≤ g) (n : ℕ) : n < g ^ (n + 1) :=
  lt_of_lt_of_le (Nat.lt_pow_self (by omega : 1 < g))
    (Nat.pow_le_pow_right (by omega) (by omega))

/-- `Φ_r(n)` may be computed from any `N` with `n < g^N`. -/
theorem Phi_eq_PhiN {g r : ℕ} (φ : (Fin r → ℕ) → ℤ) (hφ : φ 0 = 0) (hg : 2 ≤ g) {n N : ℕ}
    (hn : n < g ^ N) : Phi g r φ n = PhiN g r φ N n := by
  unfold Phi
  have h1 := PhiN_stable φ hφ (by omega) hn (n + 1)
  have h2 := PhiN_stable φ hφ (by omega) (lt_pow_succ_self hg n) N
  rw [Nat.add_comm (n + 1) N] at h2
  rw [← h2, h1]

/-- The base-`g` digit sum `s_g(n)` (Mathlib's digit list). -/
def sg (g n : ℕ) : ℕ := (Nat.digits g n).sum

/-- For `r = 1`, `φ(a) = a`, the block-additive function is the digit sum `s_g`. -/
theorem Phi_one_eq_sg {g : ℕ} (hg : 2 ≤ g) (n : ℕ) :
    Phi g 1 (fun w => (w 0 : ℤ)) n = sg g n := by
  rw [Phi_eq_PhiN _ (by simp) hg (lt_pow_succ_self hg n), sg,
    digits_sum_eq_dsumN g hg (n + 1) n (lt_pow_succ_self hg n)]
  simp [PhiN, dsumN, window, Nat.cast_list_sum, List.map_map]
  rfl

/-- Digits of `n + h` when `g^S ∣ n` and `h < g^S`. -/
theorem dig_add_of_dvd {g S n h : ℕ} (hg : 2 ≤ g) (hn : g ^ S ∣ n) (hh : h < g ^ S) (j : ℕ) :
    dig g (n + h) j = (if j < S then dig g h j else dig g n j) ∧
      (j < S → dig g n j = 0) := by
  obtain ⟨q, rfl⟩ := hn
  have hgpos : 0 < g := by omega
  by_cases hj : j < S
  · have hsplit : g ^ S * q = g ^ j * (g * (g ^ (S - j - 1) * q)) := by
      rw [← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_add]
      congr 2; omega
    simp only [hj, ite_true, true_implies, dig]
    rw [hsplit]
    constructor
    · rw [Nat.add_comm, Nat.add_mul_div_left _ _ (pow_pos hgpos j), Nat.add_mul_mod_self_left]
    · rw [Nat.mul_div_cancel_left _ (pow_pos hgpos j), Nat.mul_mod_right]
  · simp only [hj, ite_false, false_implies, and_true, dig]
    have hjS : g ^ j = g ^ S * g ^ (j - S) := by rw [← pow_add]; congr 1; omega
    rw [hjS, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.add_comm,
      Nat.add_mul_div_left _ _ (pow_pos hgpos S), Nat.div_eq_of_lt hh, zero_add,
      Nat.mul_div_cancel_left _ (pow_pos hgpos S)]

/-- **Digit guard.** Paper: D12 §8.1, Lemma `lem:guard`. For `0 ≤ h < g^{R}` and
`n ≡ 0 (mod g^{R + r - 1})`, `Φ_r(n + h) = Φ_r(n) + Φ_r(h)`, for every `φ` with
`φ(0, …, 0) = 0`. (The paper also assumes `R ≥ 1`; this is not needed.) -/
theorem guard {g r R n h : ℕ} (hg : 2 ≤ g) (hr : 1 ≤ r) (φ : (Fin r → ℕ) → ℤ) (hφ : φ 0 = 0)
    (hh : h < g ^ R) (hn : g ^ (R + r - 1) ∣ n) :
    Phi g r φ (n + h) = Phi g r φ n + Phi g r φ h := by
  set S := R + r - 1 with hS
  have hRS : g ^ R ≤ g ^ S := Nat.pow_le_pow_right (by omega) (by omega)
  have hhS : h < g ^ S := lt_of_lt_of_le hh hRS
  have hd := fun j => dig_add_of_dvd hg hn hhS j
  have hh0 : ∀ j, R ≤ j → dig g h j = 0 := fun j hj =>
    dig_eq_zero_of_lt (lt_of_lt_of_le hh (Nat.pow_le_pow_right (by omega) hj))
  -- termwise identity
  have hterm : ∀ m, φ (window g r (n + h) m) = φ (window g r n m) + φ (window g r h m) := by
    intro m
    by_cases hm : m < R
    · have e1 : window g r (n + h) m = window g r h m := by
        funext j; simp only [window]; rw [(hd _).1, if_pos (by omega)]
      have e2 : window g r n m = 0 := by
        funext j; simp only [window, Pi.zero_apply]; exact (hd _).2 (by omega)
      rw [e1, e2, hφ, zero_add]
    · have e1 : window g r (n + h) m = window g r n m := by
        funext j; simp only [window]; rw [(hd _).1]
        split_ifs with hj
        · rw [hh0 _ (by omega), (hd _).2 hj]
        · rfl
      have e2 : window g r h m = 0 := by
        funext j; simp only [window, Pi.zero_apply]; exact hh0 _ (by omega)
      rw [e1, e2, hφ, add_zero]
  obtain ⟨N, hN⟩ : ∃ N, n + h < g ^ N := ⟨n + h + 1, lt_pow_succ_self hg _⟩
  rw [Phi_eq_PhiN φ hφ hg hN, Phi_eq_PhiN φ hφ hg (n := n) (N := N) (by omega),
    Phi_eq_PhiN φ hφ hg (n := h) (N := N) (by omega)]
  simp only [PhiN, hterm, List.sum_map_add]

/-- The carry-free identity (D11 eq. `eq:gp_carry`): `s_g(n + h) = s_g(n) + s_g(h)` for
`g^ν ∣ n` and `h < g^ν`. -/
theorem sg_add_of_dvd {g ν n h : ℕ} (hg : 2 ≤ g) (hh : h < g ^ ν) (hn : g ^ ν ∣ n) :
    sg g (n + h) = sg g n + sg g h := by
  have := guard (R := ν) (r := 1) hg le_rfl (fun w => (w 0 : ℤ)) (by simp) hh
    (by simpa using hn)
  rw [Phi_one_eq_sg hg, Phi_one_eq_sg hg, Phi_one_eq_sg hg] at this
  exact_mod_cast this

/-- `u_{11}(n)`, the number of (overlapping) blocks `11` in binary (`g = r = 2`,
`φ(a, a') = a a'`). -/
def phi11 : (Fin 2 → ℕ) → ℤ := fun w => ((w 0 * w 1 : ℕ) : ℤ)

def u11 (n : ℕ) : ℤ := Phi 2 2 phi11 n

/-- The Rudin–Shapiro sequence `r(n) = (-1)^{u_{11}(n)}`. -/
def rs (n : ℕ) : ℤ := (-1) ^ (u11 n).toNat

theorem u11_nonneg (n : ℕ) : 0 ≤ u11 n := by
  unfold u11 Phi PhiN
  apply List.sum_nonneg
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨m, _, rfl⟩ := hx
  simp only [phi11]
  positivity

theorem rs_eq (n : ℕ) : rs n = if u11 n % 2 = 0 then 1 else -1 := by
  unfold rs
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (u11_nonneg n)
  rw [hk, Int.toNat_natCast]
  rcases Nat.even_or_odd k with he | ho
  · rw [he.neg_one_pow, if_pos]; obtain ⟨t, rfl⟩ := he; push_cast; omega
  · rw [ho.neg_one_pow, if_neg]; obtain ⟨t, rfl⟩ := ho; push_cast; omega

/-- D12, remark after Lemma `lem:guard`: `r(n + h) = r(n) r(h)` for `h < 2^R`, `2^{R+1} ∣ n`. -/
theorem rs_guard {R n h : ℕ} (hh : h < 2 ^ R) (hn : 2 ^ (R + 1) ∣ n) :
    rs (n + h) = rs n * rs h := by
  have hu : u11 (n + h) = u11 n + u11 h :=
    guard (R := R) (r := 2) le_rfl (by norm_num) phi11 (by simp [phi11]) hh (by simpa using hn)
  unfold rs
  rw [hu, Int.toNat_add (u11_nonneg n) (u11_nonneg h), pow_add]


/-! ## The printed 154-tuples -/

/-- `H` is an admissible `k`-tuple `h_1 < ⋯ < h_k` with `h_1 = lo`, `h_k = hi` (so its diameter
is `hi - lo`). -/
def IsAdmTuple (H : List ℕ) (k lo hi : ℕ) : Prop :=
  H.length = k ∧ H.Pairwise (· < ·) ∧ H.head? = some lo ∧ H.getLast? = some hi ∧
    (∀ h ∈ H, lo ≤ h ∧ h ≤ hi) ∧ Admissible H

theorem isAdmTuple_of_check (H : List ℕ) (k lo hi : ℕ) (cert : List (ℕ × ℕ))
    (h1 : H.length = k) (h2 : List.IsChain (· < ·) H) (h3 : H.head? = some lo)
    (h4 : H.getLast? = some hi)
    (h5 : H.all (fun h => decide (lo ≤ h) && decide (h ≤ hi)) = true)
    (h6 : checkAdm k H cert = true) : IsAdmTuple H k lo hi := by
  refine ⟨h1, List.isChain_iff_pairwise.mp h2, h3, h4, fun h hh => ?_,
    admissible_of_checkAdm k H cert h6⟩
  have := List.all_eq_true.mp h5 h hh
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using this

theorem sg_of_dsumN {g N h c : ℕ} (hg : 2 ≤ g) (hh : h < g ^ N) (e : dsumN g N h = c) :
    sg g h = c := by
  rw [sg, digits_sum_eq_dsumN g hg N h hh, e]

theorem rs_of_PhiN {N h : ℕ} (hh : h < 2 ^ N) :
    rs h = if PhiN 2 2 phi11 N h % 2 = 0 then 1 else -1 := by
  rw [rs_eq, u11, Phi_eq_PhiN phi11 (by simp [phi11]) le_rfl hh]

/-- D11 §7.5, base-2 tuple (154 odd integers in [207, 2729], six binary 1s); extracted by script from the .tex source. -/
def d11Base2 : List ℕ :=
  [207, 215, 237, 243, 287, 303, 317, 335, 363, 377, 399, 413, 429, 437, 455, 459,
   467, 473, 483, 485, 489, 497, 543, 567, 573, 599, 605, 627, 633, 663, 669, 683,
   693, 717, 723, 725, 795, 797, 807, 819, 825, 839, 857, 867, 873, 903, 915, 917,
   933, 945, 963, 965, 969, 977, 993, 1083, 1115, 1127, 1133, 1139, 1145, 1179, 1197, 1203,
   1209, 1227, 1229, 1235, 1253, 1257, 1265, 1307, 1319, 1323, 1325, 1355, 1365, 1379, 1385, 1419,
   1427, 1433, 1445, 1475, 1505, 1559, 1563, 1575, 1587, 1589, 1593, 1607, 1619, 1637, 1677, 1683,
   1685, 1689, 1713, 1799, 1817, 1827, 1829, 1859, 1865, 1889, 1923, 1925, 1929, 1937, 1953, 1985,
   2079, 2103, 2127, 2139, 2165, 2205, 2219, 2253, 2259, 2265, 2277, 2289, 2327, 2333, 2343, 2349,
   2355, 2357, 2375, 2379, 2387, 2393, 2417, 2445, 2453, 2457, 2469, 2499, 2505, 2513, 2529, 2583,
   2589, 2613, 2643, 2645, 2649, 2673, 2699, 2709, 2723, 2729]

/-- Missed residues `(p, a)` for the primes `p ≤ 154`, for `d11Base2`. -/
def d11Base2Cert : List (ℕ × ℕ) :=
  [(2, 0), (3, 1), (5, 1), (7, 1), (11, 7), (13, 11), (17, 1), (19, 7), (23, 17), (29, 28), (31, 28), (37, 0), (41, 24), (43, 1), (47, 0), (53, 18), (59, 4), (61, 6), (67, 9), (71, 23), (73, 0), (79, 2), (83, 0), (89, 0), (97, 1), (101, 1), (103, 7), (107, 4), (109, 3), (113, 0), (127, 0), (131, 1), (137, 0), (139, 0), (149, 1), (151, 3)]

/-- D11 §7.5, base-10 tuple (154 integers in [783, 9261], prime to 10, decimal digit sum 18); extracted by script from the .tex source. -/
def d11Base10 : List ℕ :=
  [783, 819, 873, 891, 909, 927, 963, 1179, 1197, 1287, 1467, 1539, 1557, 1593, 1629, 1719,
   1773, 1809, 1827, 1881, 1953, 1971, 2079, 2097, 2169, 2187, 2259, 2277, 2349, 2457, 2529, 2547,
   2583, 2691, 2709, 2763, 2781, 2817, 2907, 2943, 2961, 3159, 3177, 3267, 3339, 3393, 3447, 3519,
   3537, 3573, 3609, 3663, 3681, 3717, 3771, 3807, 3843, 3861, 3933, 3951, 4059, 4077, 4149, 4167,
   4239, 4293, 4329, 4347, 4527, 4563, 4581, 4653, 4671, 4707, 4743, 4833, 4851, 4941, 5049, 5067,
   5157, 5229, 5247, 5283, 5319, 5337, 5373, 5481, 5553, 5571, 5751, 5823, 5841, 5913, 5931, 6057,
   6093, 6183, 6219, 6237, 6291, 6309, 6327, 6381, 6417, 6471, 6543, 6561, 6633, 6723, 6741, 6813,
   6921, 7047, 7083, 7119, 7137, 7209, 7227, 7317, 7353, 7371, 7443, 7461, 7551, 7623, 7641, 7713,
   7731, 7803, 8019, 8073, 8091, 8127, 8217, 8253, 8271, 8307, 8343, 8433, 8451, 8613, 8631, 8721,
   8811, 8901, 9009, 9063, 9081, 9117, 9153, 9207, 9243, 9261]

/-- Missed residues `(p, a)` for the primes `p ≤ 154`, for `d11Base10`. -/
def d11Base10Cert : List (ℕ × ℕ) :=
  [(2, 0), (3, 1), (5, 0), (7, 1), (11, 8), (13, 6), (17, 4), (19, 10), (23, 13), (29, 22), (31, 9), (37, 36), (41, 39), (43, 14), (47, 14), (53, 40), (59, 21), (61, 9), (67, 49), (71, 3), (73, 3), (79, 34), (83, 8), (89, 10), (97, 6), (101, 1), (103, 33), (107, 1), (109, 4), (113, 2), (127, 0), (131, 14), (137, 2), (139, 0), (149, 0), (151, 4)]

/-- D11 Remark rem:gp_parity tuple (154 odd integers in [729, 2061], s_2 even); extracted by script from the .tex source. -/
def d11Parity : List ℕ :=
  [729, 735, 741, 753, 759, 771, 785, 791, 795, 801, 813, 819, 825, 833, 845, 851,
   869, 873, 893, 903, 909, 915, 921, 945, 951, 965, 969, 983, 999, 1005, 1013, 1023,
   1035, 1043, 1049, 1055, 1065, 1071, 1079, 1083, 1085, 1091, 1103, 1121, 1133, 1151, 1155, 1169,
   1175, 1179, 1181, 1191, 1203, 1209, 1215, 1223, 1229, 1235, 1251, 1253, 1263, 1275, 1289, 1295,
   1313, 1319, 1331, 1343, 1355, 1365, 1379, 1391, 1415, 1419, 1433, 1439, 1443, 1445, 1455, 1463,
   1475, 1481, 1499, 1511, 1515, 1523, 1529, 1539, 1541, 1545, 1551, 1553, 1559, 1565, 1569, 1575,
   1581, 1589, 1593, 1599, 1611, 1613, 1631, 1641, 1655, 1659, 1665, 1683, 1685, 1695, 1701, 1719,
   1725, 1743, 1751, 1761, 1779, 1781, 1785, 1793, 1803, 1805, 1811, 1823, 1833, 1839, 1841, 1851,
   1853, 1859, 1883, 1889, 1919, 1923, 1925, 1929, 1935, 1949, 1965, 1971, 1985, 1991, 1995, 2003,
   2009, 2015, 2021, 2031, 2033, 2043, 2045, 2049, 2055, 2061]

/-- Missed residues `(p, a)` for the primes `p ≤ 154`, for `d11Parity`. -/
def d11ParityCert : List (ℕ × ℕ) :=
  [(2, 0), (3, 1), (5, 2), (7, 2), (11, 6), (13, 10), (17, 7), (19, 5), (23, 15), (29, 0), (31, 2), (37, 16), (41, 9), (43, 38), (47, 32), (53, 26), (59, 16), (61, 41), (67, 62), (71, 1), (73, 19), (79, 2), (83, 1), (89, 6), (97, 3), (101, 7), (103, 2), (107, 18), (109, 12), (113, 1), (127, 0), (131, 8), (137, 13), (139, 5), (149, 1), (151, 0)]

/-- D12 Appendix, Rudin–Shapiro tuple H_RS (154 odd integers in [6799, 8233], r = +1); extracted by script from the .tex source. -/
def d12RS : List ℕ :=
  [6799, 6803, 6809, 6827, 6829, 6833, 6845, 6847, 6853, 6857, 6865, 6883, 6893, 6895, 6907, 6913,
   6917, 6929, 6943, 6949, 6977, 6983, 6985, 6997, 7007, 7019, 7025, 7037, 7043, 7055, 7075, 7085,
   7093, 7099, 7103, 7105, 7127, 7133, 7139, 7147, 7153, 7159, 7163, 7169, 7177, 7205, 7207, 7219,
   7225, 7237, 7249, 7253, 7259, 7267, 7279, 7285, 7295, 7313, 7319, 7327, 7333, 7337, 7363, 7373,
   7375, 7385, 7393, 7397, 7399, 7417, 7429, 7433, 7445, 7457, 7463, 7489, 7495, 7505, 7517, 7523,
   7537, 7543, 7547, 7555, 7565, 7567, 7595, 7597, 7613, 7615, 7637, 7639, 7643, 7645, 7663, 7679,
   7693, 7699, 7705, 7715, 7723, 7727, 7729, 7735, 7747, 7757, 7769, 7777, 7795, 7819, 7823, 7853,
   7867, 7873, 7879, 7895, 7903, 7907, 7919, 7925, 7933, 7943, 7945, 7963, 7973, 7975, 7987, 8005,
   8009, 8017, 8023, 8027, 8035, 8063, 8075, 8077, 8083, 8089, 8099, 8107, 8117, 8119, 8125, 8129,
   8155, 8159, 8183, 8189, 8197, 8209, 8213, 8215, 8225, 8233]

/-- Missed residues `(p, a)` for the primes `p ≤ 154`, for `d12RS`. -/
def d12RSCert : List (ℕ × ℕ) :=
  [(2, 0), (3, 0), (5, 1), (7, 3), (11, 6), (13, 11), (17, 1), (19, 11), (23, 12), (29, 24), (31, 12), (37, 5), (41, 4), (43, 14), (47, 13), (53, 12), (59, 33), (61, 5), (67, 4), (71, 10), (73, 1), (79, 1), (83, 36), (89, 3), (97, 2), (101, 4), (103, 7), (107, 4), (109, 3), (113, 3), (127, 3), (131, 4), (137, 4), (139, 3), (149, 0), (151, 7)]

/-- D12 Appendix, joint tuple of the first kind (154 odd integers, r = -1, s_2 odd); extracted by script from the .tex source. -/
def d12Joint1 : List ℕ :=
  [4365, 4371, 4387, 4399, 4401, 4407, 4411, 4431, 4449, 4455, 4467, 4485, 4507, 4509, 4519, 4557,
   4569, 4581, 4585, 4621, 4627, 4675, 4687, 4705, 4711, 4729, 4779, 4789, 4801, 4807, 4821, 4831,
   4855, 4861, 4869, 4887, 4897, 4921, 4929, 4935, 4959, 4975, 4977, 5005, 5017, 5041, 5047, 5061,
   5065, 5079, 5085, 5101, 5109, 5131, 5139, 5155, 5167, 5169, 5179, 5181, 5199, 5235, 5241, 5251,
   5311, 5347, 5359, 5367, 5379, 5391, 5419, 5421, 5439, 5481, 5535, 5541, 5545, 5571, 5607, 5619,
   5625, 5641, 5655, 5659, 5661, 5689, 5697, 5727, 5731, 5745, 5755, 5757, 5761, 5767, 5797, 5827,
   5839, 5857, 5881, 5899, 5901, 5907, 5937, 5947, 5949, 5967, 5985, 5991, 6009, 6021, 6025, 6039,
   6049, 6055, 6091, 6105, 6117, 6121, 6145, 6151, 6165, 6175, 6181, 6217, 6231, 6235, 6237, 6261,
   6271, 6277, 6289, 6301, 6349, 6355, 6405, 6409, 6417, 6427, 6439, 6451, 6457, 6465, 6471, 6495,
   6499, 6511, 6525, 6541, 6577, 6597, 6601, 6609, 6615, 6637]

/-- Missed residues `(p, a)` for the primes `p ≤ 154`, for `d12Joint1`. -/
def d12Joint1Cert : List (ℕ × ℕ) :=
  [(2, 0), (3, 2), (5, 3), (7, 2), (11, 6), (13, 1), (17, 6), (19, 15), (23, 12), (29, 9), (31, 18), (37, 7), (41, 11), (43, 40), (47, 43), (53, 39), (59, 12), (61, 26), (67, 14), (71, 2), (73, 1), (79, 59), (83, 1), (89, 8), (97, 2), (101, 2), (103, 4), (107, 1), (109, 2), (113, 6), (127, 0), (131, 2), (137, 5), (139, 2), (149, 0), (151, 0)]

/-- D12 Appendix, joint tuple of the second kind (154 odd integers, r = +1, s_2 = 7); extracted by script from the .tex source. -/
def d12Joint2 : List ℕ :=
  [823, 827, 847, 883, 923, 925, 935, 947, 953, 979, 1135, 1147, 1183, 1255, 1267, 1273,
   1367, 1373, 1387, 1397, 1423, 1453, 1493, 1507, 1583, 1595, 1597, 1615, 1639, 1657, 1679, 1709,
   1717, 1735, 1763, 1777, 1819, 1843, 1849, 1933, 1939, 1945, 1969, 2143, 2167, 2207, 2255, 2279,
   2297, 2335, 2395, 2413, 2477, 2485, 2545, 2647, 2653, 2669, 2717, 2765, 2869, 2893, 2899, 2905,
   2965, 3119, 3127, 3133, 3175, 3187, 3193, 3215, 3245, 3253, 3299, 3313, 3343, 3373, 3403, 3493,
   3497, 3607, 3623, 3655, 3683, 3719, 3733, 3779, 3809, 3859, 3889, 3907, 3973, 3977, 3985, 4219,
   4303, 4327, 4345, 4439, 4445, 4459, 4495, 4523, 4579, 4639, 4699, 4715, 4717, 4759, 4765, 4775,
   4787, 4793, 4813, 4825, 4837, 4879, 4907, 4909, 4939, 4969, 5033, 5059, 5089, 5207, 5213, 5227,
   5237, 5275, 5287, 5299, 5305, 5353, 5399, 5405, 5447, 5489, 5515, 5539, 5573, 5585, 5675, 5677,
   5707, 5737, 5779, 5795, 5809, 5833, 5909, 5929, 5957, 5969]

/-- Missed residues `(p, a)` for the primes `p ≤ 154`, for `d12Joint2`. -/
def d12Joint2Cert : List (ℕ × ℕ) :=
  [(2, 0), (3, 0), (5, 1), (7, 3), (11, 5), (13, 5), (17, 4), (19, 8), (23, 11), (29, 18), (31, 7), (37, 31), (41, 32), (43, 39), (47, 22), (53, 15), (59, 17), (61, 36), (67, 14), (71, 4), (73, 1), (79, 7), (83, 2), (89, 1), (97, 2), (101, 3), (103, 6), (107, 2), (109, 0), (113, 0), (127, 1), (131, 0), (137, 8), (139, 0), (149, 1), (151, 1)]

section Tuples
-- Kernel evaluation (`decide`) of the checkers on 154-element lists needs a deeper recursion
-- limit; the checks themselves take about a second each.
set_option maxRecDepth 100000

/-- Paper: D11 §7.5 (Numerical values), the base-2 tuple used in Corollary `cor:gp_numbers`(1).
Lean-checked: 154 strictly increasing integers in `[207, 2729]` (diameter `2729 - 207 = 2522`),
admissible, all odd (prime to `g = 2`), all with exactly six binary digits `1`. -/
theorem d11Base2_spec :
    IsAdmTuple d11Base2 154 207 2729 ∧ 2729 - 207 = 2522 ∧
      ∀ h ∈ d11Base2, Nat.Coprime h 2 ∧ sg 2 h = 6 := by
  refine ⟨isAdmTuple_of_check _ _ _ _ d11Base2Cert (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide), by norm_num, ?_⟩
  have hall : d11Base2.all (fun h => Nat.gcd h 2 == 1 && decide (h < 2 ^ 12) &&
      dsumN 2 12 h == 6) = true := by decide
  intro h hh
  have := List.all_eq_true.mp hall h hh
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  exact ⟨this.1.1, sg_of_dsumN le_rfl this.1.2 this.2⟩

/-- Paper: D11 §7.5, the base-10 tuple used in Corollary `cor:gp_numbers`(2).
Lean-checked: 154 strictly increasing integers in `[783, 9261]` (diameter `8478`), admissible,
all prime to `10`, all with decimal digit sum `18`. -/
theorem d11Base10_spec :
    IsAdmTuple d11Base10 154 783 9261 ∧ 9261 - 783 = 8478 ∧
      ∀ h ∈ d11Base10, Nat.Coprime h 10 ∧ sg 10 h = 18 := by
  refine ⟨isAdmTuple_of_check _ _ _ _ d11Base10Cert (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide), by norm_num, ?_⟩
  have hall : d11Base10.all (fun h => Nat.gcd h 10 == 1 && decide (h < 10 ^ 4) &&
      dsumN 10 4 h == 18) = true := by decide
  intro h hh
  have := List.all_eq_true.mp hall h hh
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  exact ⟨this.1.1, sg_of_dsumN (by norm_num) this.1.2 this.2⟩

/-- Paper: D11 Remark `rem:gp_parity`. Lean-checked: 154 strictly increasing integers in
`[729, 2061]` (diameter `1332`), admissible, all odd, all with `s_2(h)` even. -/
theorem d11Parity_spec :
    IsAdmTuple d11Parity 154 729 2061 ∧ 2061 - 729 = 1332 ∧
      ∀ h ∈ d11Parity, Nat.Coprime h 2 ∧ sg 2 h % 2 = 0 := by
  refine ⟨isAdmTuple_of_check _ _ _ _ d11ParityCert (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide), by norm_num, ?_⟩
  have hall : d11Parity.all (fun h => Nat.gcd h 2 == 1 && decide (h < 2 ^ 12) &&
      dsumN 2 12 h % 2 == 0) = true := by decide
  intro h hh
  have := List.all_eq_true.mp hall h hh
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  exact ⟨this.1.1, by rw [sg_of_dsumN le_rfl this.1.2 rfl]; exact this.2⟩

/-- Paper: D12 §8.2 and Appendix `app:tuple`, the Rudin–Shapiro tuple `H_RS` of Theorem D.
Lean-checked: 154 strictly increasing integers in `[6799, 8233]` (diameter `1434`), admissible,
all odd, all with `r(h) = +1`, and all `< 2^14` (so Lemma `lem:guard` applies with `R_2 = 14`). -/
theorem d12RS_spec :
    IsAdmTuple d12RS 154 6799 8233 ∧ 8233 - 6799 = 1434 ∧
      ∀ h ∈ d12RS, Nat.Coprime h 2 ∧ rs h = 1 ∧ h < 2 ^ 14 := by
  refine ⟨isAdmTuple_of_check _ _ _ _ d12RSCert (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide), by norm_num, ?_⟩
  have hall : d12RS.all (fun h => Nat.gcd h 2 == 1 && decide (h < 2 ^ 14) &&
      decide (PhiN 2 2 phi11 14 h % 2 = 0)) = true := by decide
  intro h hh
  have := List.all_eq_true.mp hall h hh
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  exact ⟨this.1.1, by rw [rs_of_PhiN this.1.2, if_pos this.2], this.1.2⟩

/-- Paper: D12 Appendix, joint tuple of the first kind (Corollary `cor:joint`(3)).
Lean-checked: 154 strictly increasing integers in `[4365, 6637]` (diameter `2272`), admissible,
all odd, `< 2^13`, with `r(h) = -1` and `s_2(h)` odd. -/
theorem d12Joint1_spec :
    IsAdmTuple d12Joint1 154 4365 6637 ∧ 6637 - 4365 = 2272 ∧
      ∀ h ∈ d12Joint1, Nat.Coprime h 2 ∧ rs h = -1 ∧ sg 2 h % 2 = 1 ∧ h < 2 ^ 13 := by
  refine ⟨isAdmTuple_of_check _ _ _ _ d12Joint1Cert (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide), by norm_num, ?_⟩
  have hall : d12Joint1.all (fun h => Nat.gcd h 2 == 1 && decide (h < 2 ^ 13) &&
      decide (PhiN 2 2 phi11 13 h % 2 = 1) && dsumN 2 13 h % 2 == 1) = true := by decide
  intro h hh
  have := List.all_eq_true.mp hall h hh
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
  refine ⟨h1, by rw [rs_of_PhiN h2, if_neg (by omega)], ?_, h2⟩
  rw [sg_of_dsumN le_rfl h2 rfl]; exact h4

/-- Paper: D12 Appendix, joint tuple of the second kind (Corollary `cor:joint`(3)).
Lean-checked: 154 strictly increasing integers in `[823, 5969]` (diameter `5146`), admissible,
all odd, `< 2^13`, with `r(h) = +1` and `s_2(h) = 7`. -/
theorem d12Joint2_spec :
    IsAdmTuple d12Joint2 154 823 5969 ∧ 5969 - 823 = 5146 ∧
      ∀ h ∈ d12Joint2, Nat.Coprime h 2 ∧ rs h = 1 ∧ sg 2 h = 7 ∧ h < 2 ^ 13 := by
  refine ⟨isAdmTuple_of_check _ _ _ _ d12Joint2Cert (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide), by norm_num, ?_⟩
  have hall : d12Joint2.all (fun h => Nat.gcd h 2 == 1 && decide (h < 2 ^ 13) &&
      decide (PhiN 2 2 phi11 13 h % 2 = 0) && dsumN 2 13 h == 7) = true := by decide
  intro h hh
  have := List.all_eq_true.mp hall h hh
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
  exact ⟨h1, by rw [rs_of_PhiN h2, if_pos h3], sg_of_dsumN le_rfl h2 h4, h2⟩

end Tuples


/-! ## D11 Corollary `cor:gp_numbers`(3): the tuple `h_j = 1 + Q g^j` -/

theorem sg_mul_base {g : ℕ} (hg : 2 ≤ g) (x : ℕ) : sg g (x * g) = sg g x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · unfold sg
    rw [Nat.digits_def' (by omega) (Nat.mul_pos hx (by omega)), Nat.mul_mod_left,
      Nat.mul_div_cancel _ (by omega : 0 < g), List.sum_cons, zero_add]

theorem sg_mul_pow {g : ℕ} (hg : 2 ≤ g) (x : ℕ) : ∀ m, sg g (x * g ^ m) = sg g x
  | 0 => by simp
  | m + 1 => by rw [pow_succ, ← mul_assoc, sg_mul_base hg, sg_mul_pow hg x m]

theorem sg_one {g : ℕ} (hg : 2 ≤ g) : sg g 1 = 1 := by
  unfold sg
  rw [Nat.digits_def' (by omega) one_pos, Nat.mod_eq_of_lt (by omega),
    Nat.div_eq_of_lt (by omega)]
  simp

/-- Paper: D11 Corollary `cor:gp_numbers`(3), the explicit tuple. With `Q := ∏_{p ≤ k} p`
(`primorial k`), the integers `h_j := 1 + Q g^j` (`1 ≤ j ≤ k`) form an admissible `k`-tuple
(strictly increasing), are prime to `g`, have digit sum `1 + s_g(Q)`, and lie in
`[1 + Q g, 1 + Q g^k]` (so the diameter is `≤ Q g^k ≤ Q g^{k+1}`). The analytic part of (3)
(Maynard's bound `M_k ≥ log k - 2 log log k - 2`) is not formalized here. -/
theorem cor_gp_numbers_tuple (g k : ℕ) (hg : 2 ≤ g) :
    let H := (List.range k).map (fun i => 1 + primorial k * g ^ (i + 1))
    H.length = k ∧ H.Pairwise (· < ·) ∧ Admissible H ∧
      ∀ h ∈ H, Nat.Coprime h g ∧ sg g h = 1 + sg g (primorial k) ∧
        1 + primorial k * g ≤ h ∧ h ≤ 1 + primorial k * g ^ k := by
  intro H
  have hQ : 0 < primorial k := primorial_pos k
  refine ⟨by simp [H], ?_, ?_, ?_⟩
  · simp only [H, List.pairwise_map]
    refine List.Pairwise.imp (fun {a b} hab => ?_) (List.pairwise_lt_range (n := k))
    have : g ^ (a + 1) < g ^ (b + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    have := Nat.mul_lt_mul_of_pos_left this hQ
    omega
  · intro p hp
    by_cases hpk : p ≤ k
    · refine ⟨0, hp.pos, fun h hh => ?_⟩
      simp only [H, List.mem_map, List.mem_range] at hh
      obtain ⟨i, _, rfl⟩ := hh
      have hdvd : p ∣ primorial k := by
        unfold primorial
        exact Finset.dvd_prod_of_mem _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)
      obtain ⟨c, hc⟩ := hdvd
      rw [hc, mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.one_lt]
      exact one_ne_zero
    · exact misses_of_length_lt H p (by simp [H]; omega)
  · intro h hh
    simp only [H, List.mem_map, List.mem_range] at hh
    obtain ⟨i, hi, rfl⟩ := hh
    have hmod : (1 + primorial k * g ^ (i + 1)) % g = 1 := by
      rw [pow_succ, ← mul_assoc, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hmod, Nat.gcd_one_left]
    · have h1 : (1 : ℕ) < g ^ 1 := by rw [pow_one]; omega
      have h2 : g ^ 1 ∣ primorial k * g ^ (i + 1) :=
        Dvd.dvd.mul_left (pow_dvd_pow g (by omega)) _
      rw [Nat.add_comm, sg_add_of_dvd hg h1 h2, sg_mul_pow hg, sg_one hg, Nat.add_comm]
    · have : g ^ 1 ≤ g ^ (i + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have := Nat.mul_le_mul_left (primorial k) this
      simp only [pow_one] at this; omega
    · have : g ^ (i + 1) ≤ g ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      have := Nat.mul_le_mul_left (primorial k) this
      omega

/-! ## D11 Lemma `lem:gp_dense` (dense divisibility): the greedy split -/

/-- The greedy split of D11 Lemma `lem:gp_dense`. The list holds pairs `(Q_l, q_l)` in the
chosen order; indices go into `𝓛₁` as long as `∏_{l ∈ 𝓛₁} 2 Q_l ≤ D₁`, and from the first
rejected index on, all indices go into `𝓛₂`. (`acc` is the running product.) -/
noncomputable def greedy (D₁ : ℝ) : ℝ → List (ℝ × ℝ) → List (ℝ × ℝ) × List (ℝ × ℝ)
  | _, [] => ([], [])
  | acc, x :: t =>
    if acc * (2 * x.1) ≤ D₁ then
      ((x :: (greedy D₁ (acc * (2 * x.1)) t).1), (greedy D₁ (acc * (2 * x.1)) t).2)
    else ([], x :: t)

/-- `∏ 2 Q_l` over a list of pairs. -/
noncomputable def prod2 (l : List (ℝ × ℝ)) : ℝ := (l.map fun x => 2 * x.1).prod

theorem greedy_spec (D₁ : ℝ) :
    ∀ (L : List (ℝ × ℝ)) (acc : ℝ), acc ≤ D₁ →
      (greedy D₁ acc L).1 ++ (greedy D₁ acc L).2 = L ∧
      acc * prod2 (greedy D₁ acc L).1 ≤ D₁ ∧
      (∀ x t, (greedy D₁ acc L).2 = x :: t → D₁ < acc * prod2 (greedy D₁ acc L).1 * (2 * x.1))
  | [], acc, h => by simp [greedy, prod2, h]
  | x :: t, acc, h => by
    by_cases hx : acc * (2 * x.1) ≤ D₁
    · obtain ⟨h1, h2, h3⟩ := greedy_spec D₁ t (acc * (2 * x.1)) hx
      simp only [greedy, hx, if_true, List.cons_append, h1, true_and]
      refine ⟨?_, fun y s hy => ?_⟩
      · simpa [prod2, mul_assoc] using h2
      · have := h3 y s hy; simpa [prod2, mul_assoc] using this
    · simp only [greedy, hx, if_false, List.nil_append, true_and]
      refine ⟨by simpa [prod2] using h, fun y s hy => ?_⟩
      simp only [List.cons.injEq] at hy
      obtain ⟨rfl, rfl⟩ := hy
      simpa [prod2] using lt_of_not_ge hx

theorem prod_map_le_prod_map {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ x ∈ l, 0 ≤ f x ∧ f x ≤ g x) : (l.map f).prod ≤ (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    have hf : 0 ≤ (t.map f).prod := by
      apply List.prod_nonneg
      intro y hy
      simp only [List.mem_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact (h z (by simp [hz])).1
    exact mul_le_mul ha.2 ht hf (ha.1.trans ha.2)

/-- Paper: D11 §7.3, Lemma `lem:gp_dense`, the split `D = D₁ D₂` (the real-number core of the
proof). Let the pairs `(Q_l, q_l)` satisfy `0 < Q_l ≤ q_l < 2 Q_l`, `q_l ≤ A`, `∏ q_l ≤ P`, and
let `1 ≤ D₁ ≤ D` (i.e. `D₁, D₂ ≥ 1`) and `2^{(#indices) + 1} P A ≤ D`. Then the greedy split `(𝓛₁, 𝓛₂)` satisfies
`∏_{𝓛₁} q_l ≤ D₁` and `∏_{𝓛₂} q_l ≤ D / D₁ = D₂`. (In the paper `#indices = k - 1`,
`A = x^{θη_* - 2κ}`, `P = x^{θ - 2κ}`; see `gp_dense_level` for `2^k P A ≤ D`.) The partition
depends only on the `Q_l` and on `D₁`. -/
theorem gp_dense_split (L : List (ℝ × ℝ)) (A P D₁ D : ℝ)
    (hL : ∀ x ∈ L, 0 < x.1 ∧ x.1 ≤ x.2 ∧ x.2 < 2 * x.1 ∧ x.2 ≤ A)
    (hP : (L.map Prod.snd).prod ≤ P) (hD₁ : 1 ≤ D₁) (hD₁D : D₁ ≤ D)
    (hlev : 2 ^ (L.length + 1) * P * A ≤ D) :
    (greedy D₁ 1 L).1 ++ (greedy D₁ 1 L).2 = L ∧
      ((greedy D₁ 1 L).1.map Prod.snd).prod ≤ D₁ ∧
      ((greedy D₁ 1 L).2.map Prod.snd).prod ≤ D / D₁ := by
  obtain ⟨h1, h2, h3⟩ := greedy_spec D₁ L 1 hD₁
  set a := (greedy D₁ 1 L).1
  set b := (greedy D₁ 1 L).2
  have hD₁pos : 0 < D₁ := by linarith
  have hmemL : ∀ x, x ∈ a ∨ x ∈ b → x ∈ L := fun x hx => by
    rw [← h1]; exact List.mem_append.mpr hx
  have hle2 : ∀ l : List (ℝ × ℝ), (∀ x ∈ l, x ∈ L) → (l.map Prod.snd).prod ≤ prod2 l :=
    fun l hl => prod_map_le_prod_map l _ _ fun x hx => by
      obtain ⟨h0, h1', h2', _⟩ := hL x (hl x hx); constructor <;> linarith
  have hprod2_nonneg : ∀ l : List (ℝ × ℝ), (∀ x ∈ l, x ∈ L) → 0 ≤ prod2 l := fun l hl =>
    List.prod_nonneg (by
      intro y hy; simp only [List.mem_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy; have := (hL z (hl z hz)).1; linarith)
  refine ⟨h1, (hle2 a fun x hx => hmemL x (Or.inl hx)).trans (by simpa using h2), ?_⟩
  rw [le_div_iff₀ hD₁pos]
  rcases hb : b with _ | ⟨x, t⟩
  · simpa using hD₁D
  · have hx3 := h3 x t hb
    rw [← hb]
    have hxL : x ∈ L := hmemL x (Or.inr (by rw [hb]; simp))
    obtain ⟨hx0, hx1, _, hxA⟩ := hL x hxL
    have hbnn := hprod2_nonneg b fun y hy => hmemL y (Or.inr hy)
    have hann := hprod2_nonneg a fun y hy => hmemL y (Or.inl hy)
    have hsplit : prod2 L = prod2 a * prod2 b := by
      conv_lhs => rw [← h1]
      simp [prod2, List.map_append, List.prod_append]
    have hLq : prod2 L ≤ 2 ^ L.length * (L.map Prod.snd).prod := by
      have : prod2 L ≤ (L.map fun x => 2 * x.2).prod :=
        prod_map_le_prod_map L _ _ fun y hy => by
          obtain ⟨h0, h1', _, _⟩ := hL y hy; constructor <;> linarith
      refine this.trans (le_of_eq ?_)
      clear this hsplit h1 h2 h3 hb hmemL hle2 hprod2_nonneg hbnn hann hxL hx3 hP hL
      induction L with
      | nil => simp
      | cons y l ih => simp [List.prod_cons, pow_succ]; ring
    have hP0 : 0 ≤ (L.map Prod.snd).prod := List.prod_nonneg (by
      intro y hy; simp only [List.mem_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy; have := hL z hz; linarith)
    have hb_le := hle2 b fun y hy => hmemL y (Or.inr hy)
    calc (b.map Prod.snd).prod * D₁ ≤ prod2 b * D₁ :=
          mul_le_mul_of_nonneg_right hb_le hD₁pos.le
      _ ≤ prod2 b * (prod2 a * (2 * x.1)) :=
          mul_le_mul_of_nonneg_left (by simpa using hx3.le) hbnn
      _ ≤ prod2 b * (prod2 a * (2 * A)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hann) hbnn
      _ = prod2 L * (2 * A) := by rw [hsplit]; ring
      _ ≤ (2 ^ L.length * P) * (2 * A) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact hLq.trans (mul_le_mul_of_nonneg_left hP (by positivity))
      _ = 2 ^ (L.length + 1) * P * A := by ring
      _ ≤ D := hlev


/-- Paper: D11 Lemma `lem:gp_dense`, the displayed level inequality: with
`θ (1 + η_*) = 1/2 - ε`, `x ≥ 1` and `2^k ≤ x^{4κ}` (true for large `x`, the fixed margin `κ`
absorbing `2^k`), `2^k x^{θ - 2κ} x^{θη_* - 2κ} ≤ X^{1/2 - ε} = D` with `X = 3x`. -/
theorem gp_dense_level (x θ η κ ε : ℝ) (k : ℕ) (hx : 1 ≤ x) (hθ : θ * (1 + η) = 1 / 2 - ε)
    (hε : ε ≤ 1 / 2) (hk : (2 : ℝ) ^ k ≤ x ^ (4 * κ)) :
    (2 : ℝ) ^ k * x ^ (θ - 2 * κ) * x ^ (θ * η - 2 * κ) ≤ (3 * x) ^ (1 / 2 - ε) := by
  have hx0 : 0 < x := by linarith
  calc (2 : ℝ) ^ k * x ^ (θ - 2 * κ) * x ^ (θ * η - 2 * κ)
      ≤ x ^ (4 * κ) * x ^ (θ - 2 * κ) * x ^ (θ * η - 2 * κ) := by
        gcongr
    _ = x ^ (1 / 2 - ε) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; linarith
    _ ≤ (3 * x) ^ (1 / 2 - ε) :=
        Real.rpow_le_rpow hx0.le (by linarith) (by linarith)

/-- Paper: D11 Lemma `lem:gp_dense`, automatic coprimality. Let the shifts `h_l` be distinct with
`|h_l - h_{l'}| < B`, and let every prime factor of every `q_l` be `≥ B` (in the paper `B = w`
and `w > h_k`). If `𝓛₁, 𝓛₂` are disjoint and `gcd(∏_{𝓛₁} q_l, ∏_{𝓛₂} q_l) > 1`, the
congruences `n ≡ h_i - h_l (mod q_l)`, `l ∈ 𝓛₁ ∪ 𝓛₂`, have no common solution. -/
theorem gp_dense_auto_coprime {ι : Type*} [DecidableEq ι] (L₁ L₂ : Finset ι)
    (hdisj : Disjoint L₁ L₂) (q : ι → ℕ) (h : ι → ℤ) (hi : ℤ) (B : ℕ)
    (hinj : ∀ l ∈ L₁ ∪ L₂, ∀ l' ∈ L₁ ∪ L₂, h l = h l' → l = l')
    (hB : ∀ l ∈ L₁ ∪ L₂, ∀ l' ∈ L₁ ∪ L₂, |h l - h l'| < B)
    (hprime : ∀ l ∈ L₁ ∪ L₂, ∀ p : ℕ, p.Prime → p ∣ q l → B ≤ p)
    (hgcd : 1 < Nat.gcd (∏ l ∈ L₁, q l) (∏ l ∈ L₂, q l)) :
    ¬ ∃ n : ℤ, ∀ l ∈ L₁ ∪ L₂, n ≡ hi - h l [ZMOD q l] := by
  rintro ⟨n, hn⟩
  set G := Nat.gcd (∏ l ∈ L₁, q l) (∏ l ∈ L₂, q l)
  have hp : (Nat.minFac G).Prime := Nat.minFac_prime (by omega)
  set p := Nat.minFac G
  have hpG : p ∣ G := Nat.minFac_dvd G
  obtain ⟨l, hl, hpl⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp
    (hpG.trans (Nat.gcd_dvd_left _ _))
  obtain ⟨l', hl', hpl'⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp
    (hpG.trans (Nat.gcd_dvd_right _ _))
  have hll' : l ≠ l' := fun e => Finset.disjoint_left.mp hdisj hl (e ▸ hl')
  have hmem : l ∈ L₁ ∪ L₂ := Finset.mem_union_left _ hl
  have hmem' : l' ∈ L₁ ∪ L₂ := Finset.mem_union_right _ hl'
  have e1 : n ≡ hi - h l [ZMOD p] := (hn l hmem).of_dvd (Int.natCast_dvd_natCast.mpr hpl)
  have e2 : n ≡ hi - h l' [ZMOD p] := (hn l' hmem').of_dvd (Int.natCast_dvd_natCast.mpr hpl')
  have e3 : (p : ℤ) ∣ h l - h l' := by
    have := (e1.symm.trans e2)
    have := Int.ModEq.dvd this
    have e : hi - h l' - (hi - h l) = h l - h l' := by ring
    rwa [e] at this
  have hBp : (B : ℤ) ≤ p := by exact_mod_cast hprime l hmem p hp hpl
  have habs : |h l - h l'| < p := lt_of_lt_of_le (hB l hmem l' hmem') hBp
  have := Int.eq_zero_of_abs_lt_dvd e3 habs
  exact hll' (hinj l hmem l' hmem' (by linarith))

/-! ## D11 Theorem `thm:gp_main`: the deduction from the analytic inputs -/

/-- Paper: D11 proof of Theorem `thm:gp_main`, choice of `ϱ`. If `M > 2(m-1)/θ` (criterion
`eq:gp_crit`, with `M = Σ J_i(F)/I(F)`) and the regularisation `eq:gp_f4` gives
`Σ J̃_i / Ĩ ≥ (θ/2) M - ϱ`, then for `ϱ := ((θ/2) M - (m - 1))/2 > 0` one gets
`Σ J̃_i > (m - 1) Ĩ`. -/
theorem gp_crit_step (θ M m It Jt : ℝ) (hθ : 0 < θ) (hM : 2 * (m - 1) / θ < M) (hI : 0 < It)
    (hreg : θ / 2 * M - (θ / 2 * M - (m - 1)) / 2 ≤ Jt / It) :
    0 < (θ / 2 * M - (m - 1)) / 2 ∧ (m - 1) * It < Jt := by
  have h1 : m - 1 < θ / 2 * M := by
    rw [div_lt_iff₀ hθ] at hM; linarith
  refine ⟨by linarith, ?_⟩
  have h2 : m - 1 < Jt / It := by linarith
  rwa [lt_div_iff₀ hI] at h2

/-- Paper: D11 proof of Theorem `thm:gp_main`, "for large `x`": a quantity of the form
`c(x) (δ + o(1))` with `c(x) > 0` and `δ = Σ J̃_i - (m-1) Ĩ > 0` is eventually positive. -/
theorem eventually_pos_of_main_term (c e : ℝ → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hc : ∀ᶠ x in Filter.atTop, 0 < c x) (he : Filter.Tendsto e Filter.atTop (nhds 0)) :
    ∀ᶠ x in Filter.atTop, 0 < c x * (δ + e x) := by
  have : ∀ᶠ x in Filter.atTop, -δ < e x :=
    he.eventually (lt_mem_nhds (by linarith))
  filter_upwards [hc, this] with x h1 h2
  exact mul_pos h1 (by linarith)

/-- Paper: D11 proof of Theorem `thm:gp_main`, the positivity step. Let `ν ≥ 0` on a finite set
`s` of `n`, and for each `n` and `i < k` let `w n i` (`= ϖ(n + h_i)`) satisfy `w n i ≤ L`
(`L = log 3x`) and `w n i = 0` unless `n + h_i` is prime (`isP n i`). If
`Σ_n ν(n) Σ_i w n i > (m - 1) L Σ_n ν(n)` (that is, `Σ_i S₂^{(i)} - (m-1) log(3x) S₁ > 0`),
then some `n ∈ s` has at least `m` indices `i` with `n + h_i` prime. -/
theorem gp_positivity {ι : Type*} (s : Finset ι) (k m : ℕ) (ν : ι → ℝ) (w : ι → Fin k → ℝ)
    (isP : ι → Fin k → Prop) [∀ n i, Decidable (isP n i)] (L : ℝ) (hL : 0 ≤ L)
    (hν : ∀ n ∈ s, 0 ≤ ν n) (hw : ∀ n ∈ s, ∀ i, w n i ≤ L ∧ (¬ isP n i → w n i = 0))
    (hpos : ((m : ℝ) - 1) * L * ∑ n ∈ s, ν n < ∑ n ∈ s, ν n * ∑ i, w n i) :
    ∃ n ∈ s, m ≤ (Finset.univ.filter (isP n)).card := by
  by_contra hcon
  push Not at hcon
  have hb : ∀ n ∈ s, ν n * ∑ i, w n i ≤ ν n * (((m : ℝ) - 1) * L) := by
    intro n hn
    apply mul_le_mul_of_nonneg_left _ (hν n hn)
    have hc := hcon n hn
    have e : ∑ i ∈ Finset.univ.filter (isP n), w n i = ∑ i, w n i :=
      Finset.sum_filter_of_ne (fun i _ hne => by
        by_contra hp; exact hne ((hw n hn i).2 hp))
    rw [← e]
    calc ∑ i ∈ Finset.univ.filter (isP n), w n i
        ≤ (Finset.univ.filter (isP n)).card • L :=
          Finset.sum_le_card_nsmul _ _ _ (fun i _ => (hw n hn i).1)
      _ = ((Finset.univ.filter (isP n)).card : ℝ) * L := by rw [nsmul_eq_mul]
      _ ≤ ((m : ℝ) - 1) * L := by
          apply mul_le_mul_of_nonneg_right _ hL
          have : (Finset.univ.filter (isP n)).card + 1 ≤ m := hc
          have : (((Finset.univ.filter (isP n)).card + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast this
          push_cast at this; linarith
  have := Finset.sum_le_sum hb
  rw [← Finset.sum_mul] at this
  linarith

/-- Paper: D11 proof of Theorem `thm:gp_main` (and D12 proof of Theorem D), the
consecutive-primes step for `m = 2` (the case used in Corollary `cor:gp_numbers`, Remark
`rem:gp_parity` and D12). If every `n + t` with `h₁ < t < h_k`, `t ∉ H` is composite and at
least two of the `n + h`, `h ∈ H`, are prime, then two of them, `n + h < n + h'`, are consecutive
primes with `h' - h ≤ h_k - h₁`. -/
theorem gp_consecutive_pair (H : Finset ℕ) (h₁ hk n : ℕ) (hH : ∀ h ∈ H, h₁ ≤ h ∧ h ≤ hk)
    (hcomp : ∀ t, h₁ < t → t < hk → t ∉ H → ¬ (n + t).Prime)
    (htwo : 2 ≤ (H.filter fun h => (n + h).Prime).card) :
    ∃ h ∈ H, ∃ h' ∈ H, h < h' ∧ (n + h).Prime ∧ (n + h').Prime ∧ h' - h ≤ hk - h₁ ∧
      ∀ q, n + h < q → q < n + h' → ¬ q.Prime := by
  set T := H.filter fun h => (n + h).Prime
  have hT : T.Nonempty := Finset.card_pos.mp (by omega)
  set a := T.min' hT
  have haT : a ∈ T := T.min'_mem hT
  have hT' : (T.erase a).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem haT]; omega)
  set b := (T.erase a).min' hT'
  have hbT' : b ∈ T.erase a := (T.erase a).min'_mem hT'
  have hbT : b ∈ T := Finset.mem_of_mem_erase hbT'
  have hba : b ≠ a := Finset.ne_of_mem_erase hbT'
  have hab : a < b := lt_of_le_of_ne (T.min'_le b hbT) (Ne.symm hba)
  have haH := (Finset.mem_filter.mp haT)
  have hbH := (Finset.mem_filter.mp hbT)
  refine ⟨a, haH.1, b, hbH.1, hab, haH.2, hbH.2, ?_, ?_⟩
  · have := hH a haH.1; have := hH b hbH.1; omega
  · intro q hq1 hq2 hqp
    obtain ⟨t, rfl⟩ : ∃ t, q = n + t := ⟨q - n, by omega⟩
    have h1t : h₁ < t := by have := hH a haH.1; omega
    have htk : t < hk := by have := hH b hbH.1; omega
    by_cases htH : t ∈ H
    · have htT : t ∈ T.erase a :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr ⟨htH, hqp⟩⟩
      have := (T.erase a).min'_le t htT
      omega
    · exact hcomp t h1t htk htH hqp

/-- Paper: D11 Theorem `thm:gp_main`, final step for `m = 2` (combining `eq:gp_carry` with
`gp_consecutive_pair`): if moreover `g^ν ∣ n`, every `h ∈ H` is `< g^ν` with `s_g(h) = c₀`, and
`s_g(n) ≡ a₀ - c₀ (mod b)`, the two consecutive primes have equal digit sum `s_g(n) + c₀`,
which is `≡ a₀ (mod b)`. -/
theorem gp_main_pair_digits (g ν b a₀ c₀ : ℕ) (hg : 2 ≤ g) (H : Finset ℕ) (h₁ hk n : ℕ)
    (hH : ∀ h ∈ H, h₁ ≤ h ∧ h ≤ hk) (hHν : ∀ h ∈ H, h < g ^ ν) (hc : ∀ h ∈ H, sg g h = c₀)
    (hn : g ^ ν ∣ n) (hna : (sg g n + c₀) % b = a₀ % b)
    (hcomp : ∀ t, h₁ < t → t < hk → t ∉ H → ¬ (n + t).Prime)
    (htwo : 2 ≤ (H.filter fun h => (n + h).Prime).card) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q - p ≤ hk - h₁ ∧ (∀ r, p < r → r < q → ¬ r.Prime) ∧
      sg g p = sg g q ∧ sg g p % b = a₀ % b := by
  obtain ⟨h, hh, h', hh', hlt, hp, hq, hd, hcons⟩ := gp_consecutive_pair H h₁ hk n hH hcomp htwo
  refine ⟨n + h, n + h', hp, hq, by omega, by omega, hcons, ?_, ?_⟩
  · rw [sg_add_of_dvd hg (hHν h hh) hn, sg_add_of_dvd hg (hHν h' hh') hn, hc h hh, hc h' hh']
  · rw [sg_add_of_dvd hg (hHν h hh) hn, hc h hh, hna]

#print axioms admissible_of_checkAdm
#print axioms digits_sum_eq_dsumN
#print axioms Phi_eq_PhiN
#print axioms Phi_one_eq_sg
#print axioms guard
#print axioms sg_add_of_dvd
#print axioms rs_guard
#print axioms d11Base2_spec
#print axioms d11Base10_spec
#print axioms d11Parity_spec
#print axioms d12RS_spec
#print axioms d12Joint1_spec
#print axioms d12Joint2_spec
#print axioms cor_gp_numbers_tuple
#print axioms gp_dense_split
#print axioms gp_dense_level
#print axioms gp_dense_auto_coprime
#print axioms gp_crit_step
#print axioms eventually_pos_of_main_term
#print axioms gp_positivity
#print axioms gp_consecutive_pair
#print axioms gp_main_pair_digits

end D11Tuples
end DigitSums
