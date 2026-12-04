import Mathlib
import DigitSums.Obstructions

/-!
# D7 (small gaps between primes with equal binary digit sums): the finite core

Paper: `papers/D7-small-gaps/small_gaps.tex`.

* §2 (`sec:tuples`): the fifty odd numbers `r_1 < … < r_50` below `2^11`, each of binary digit
  sum `6`, admissible, width `554`; the no-carry identity `s(2^k u + r) = s(u) + s(r)` for
  `r < 2^k`.
* §4 (`sec:consecutive`): the `228` odd `t` with `711 < t < 1265` not among the `r_i`, and the
  arithmetic of the device of Banks–Freiberg–Turnage-Butterbaugh.
* §5 (`sec:EH`): the tuples `{19, 25, 35, 37, 41}` and `{3, 5, 9}`.
* The deduction of `thm:gap554` (i), (ii) and `thm:gapEH` (i), (ii) from the Polymath input
  `claim:polymath`, which is taken as a named hypothesis `PolymathDHL`.

`s` is the binary digit sum `DigitSums.s n = (Nat.digits 2 n).sum` of `DigitSums.Obstructions`.
-/

namespace DigitSums
namespace D7Tuples

/-! ## Digit sums: a structural evaluator and the no-carry identity -/

/-- Binary digit sum read from the lowest `k` positions (structural recursion, so the kernel
evaluates it with `decide`). -/
def bsum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => n % 2 + bsum k (n / 2)

theorem s_two_mul_add (n b : ℕ) (hb : b < 2) : s (2 * n + b) = s n + b := by
  rcases Nat.eq_zero_or_pos (2 * n + b) with h0 | hpos
  · have hn : n = 0 := by omega
    have hb0 : b = 0 := by omega
    subst hn hb0; simp
  · unfold s
    rw [Nat.digits_of_two_le_of_pos le_rfl hpos, List.sum_cons]
    have h1 : (2 * n + b) % 2 = b := by omega
    have h2 : (2 * n + b) / 2 = n := by omega
    rw [h1, h2]; ring

theorem s_eq_mod_add_div (n : ℕ) : s n = n % 2 + s (n / 2) := by
  have := s_two_mul_add (n / 2) (n % 2) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod] at this
  rw [this]; ring

/-- `bsum k n` is the digit sum for `n < 2^k`. -/
theorem s_eq_bsum : ∀ k n : ℕ, n < 2 ^ k → s n = bsum k n := by
  intro k
  induction k with
  | zero => intro n hn; simp at hn; subst hn; simp [bsum]
  | succ k ih =>
    intro n hn
    rw [s_eq_mod_add_div, bsum, ih (n / 2) (by rw [pow_succ] at hn; omega)]

/-- **No-carry identity** (D7 §2): for `r < 2^k`, `s(2^k u + r) = s(u) + s(r)`. -/
theorem s_pow_mul_add (k u r : ℕ) (hr : r < 2 ^ k) : s (2 ^ k * u + r) = s u + s r := by
  induction k generalizing r with
  | zero => simp at hr; subst hr; simp
  | succ k ih =>
    have hr2 : r / 2 < 2 ^ k := by rw [pow_succ] at hr; omega
    have hsplit : 2 ^ (k + 1) * u + r = 2 * (2 ^ k * u + r / 2) + r % 2 := by
      rw [pow_succ]; have := Nat.div_add_mod r 2; nlinarith
    rw [hsplit, s_two_mul_add _ _ (Nat.mod_lt _ (by norm_num)), ih _ hr2, s_eq_mod_add_div r]
    ring

/-- The form used in D7 §2: `s(2^11 u + r) = s(u) + s(r)` for `r < 2^11`. -/
theorem s_two_pow_eleven_mul_add (u r : ℕ) (hr : r < 2 ^ 11) :
    s (2 ^ 11 * u + r) = s u + s r :=
  s_pow_mul_add 11 u r hr

/-! ## Admissibility and a proved-correct checker -/

/-- A list `H` of natural numbers is *admissible* if for every prime `p` it misses some residue
class modulo `p` (D7 §1, after [Pol14]). -/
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

/-- Checker: each certificate pair `(p, a)` has `2 ≤ p`, `a < p` and no element of `H` is
`≡ a (mod p)`; each `m ∈ [2, K]` is divisible by some certificate modulus; `H.length ≤ K`. -/
def checkAdm (K : ℕ) (H : List ℕ) (cert : List (ℕ × ℕ)) : Bool :=
  (H.length ≤ K) &&
  cert.all (fun c => 2 ≤ c.1 && c.2 < c.1 && H.all (fun h => h % c.1 != c.2)) &&
  (List.range (K + 1)).all (fun m => m < 2 || cert.any (fun c => m % c.1 == 0))

theorem admissible_of_checkAdm (K : ℕ) (H : List ℕ) (cert : List (ℕ × ℕ))
    (hc : checkAdm K H cert = true) : Admissible H := by
  simp only [checkAdm, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq, bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨hlen, hcert⟩, hcov⟩ := hc
  intro p hp
  by_cases hpk : p ≤ K
  · rcases hcov p (by omega) with h2 | ⟨c, hc, hdiv⟩
    · exact absurd hp.two_le (by omega)
    · obtain ⟨⟨h2, hlt⟩, hall⟩ := hcert c hc
      have hdvd : c.1 ∣ p := Nat.dvd_of_mod_eq_zero hdiv
      have : c.1 = p := ((Nat.dvd_prime hp).mp hdvd).resolve_left (by omega)
      subst this
      exact ⟨c.2, hlt, fun h hh => hall h hh⟩
  · exact misses_of_length_lt H p (by omega)

/-- Checker for the digit data: every element is odd, `< 2^k`, and has digit sum `d`. -/
def checkDigits (k d : ℕ) (H : List ℕ) : Bool :=
  H.all (fun h => h % 2 == 1 && decide (h < 2 ^ k) && bsum k h == d)

theorem digits_of_checkDigits (k d : ℕ) (H : List ℕ) (hc : checkDigits k d H = true) :
    ∀ h ∈ H, h % 2 = 1 ∧ h < 2 ^ k ∧ s h = d := by
  intro h hh
  simp only [checkDigits, List.all_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc h hh
  exact ⟨h1, h2, by rw [s_eq_bsum k h h2]; exact h3⟩

/-! ## The fifty-tuple of D7 §2 -/

/-- The fifty odd numbers `r_1 < … < r_50` printed in D7 §2. -/
def r50 : List ℕ :=
  [711, 717, 725, 741, 753, 783, 791, 795, 797, 807, 821, 825, 843, 845, 851, 857, 867, 873,
   881, 903, 915, 917, 921, 933, 945, 965, 977, 993, 1055, 1071, 1083, 1085, 1103, 1115, 1127,
   1131, 1133, 1145, 1167, 1175, 1181, 1197, 1203, 1223, 1235, 1241, 1251, 1253, 1257, 1265]

/-- Missed classes: `0` mod `2`, and one class modulo each odd prime up to `47` (found by
search; each is checked by `checkAdm`). -/
def cert50 : List (ℕ × ℕ) :=
  [(2, 0), (3, 1), (5, 4), (7, 1), (11, 6), (13, 8), (17, 4), (19, 17), (23, 3), (29, 19),
   (31, 2), (37, 4), (41, 0), (43, 1), (47, 7)]


theorem r50_length : r50.length = 50 := by decide

/-- The `r_i` are strictly increasing (hence distinct). -/
theorem r50_sorted : r50.Pairwise (· < ·) := by decide

theorem r50_nodup : r50.Nodup := r50_sorted.imp (fun h => Nat.ne_of_lt h)

/-- Each `r_i` is odd, below `2^11`, and has binary digit sum `6` (D7 §2). -/
theorem r50_digits : ∀ r ∈ r50, r % 2 = 1 ∧ r < 2 ^ 11 ∧ s r = 6 :=
  digits_of_checkDigits 11 6 r50 (by decide)

/-- The fifty-tuple is admissible (D7 §2): it misses a class modulo every prime `p ≤ 50`
(certificate `cert50`), and fifty numbers miss a class modulo every prime `p > 50`. -/
theorem r50_admissible : Admissible r50 := admissible_of_checkAdm 50 r50 cert50 (by decide)

/-- Width: `r_1 = 711`, `r_50 = 1265`, every `r_i` lies in `[711, 1265]`, and `1265 - 711 = 554`. -/
theorem r50_width : r50.head? = some 711 ∧ r50.getLast? = some 1265 ∧
    (∀ r ∈ r50, 711 ≤ r ∧ r ≤ 1265) ∧ 1265 - 711 = 554 := by decide

/-- **Equal digit sums transported along the tuple** (D7 §2): for every `u ≥ 0` and every `i`,
`s(2^11 u + r_i) = s(u) + 6`. -/
theorem r50_shift (u : ℕ) : ∀ r ∈ r50, s (2 ^ 11 * u + r) = s u + 6 := by
  intro r hr
  obtain ⟨-, hlt, hs⟩ := r50_digits r hr
  rw [s_two_pow_eleven_mul_add u r hlt, hs]

/-! ## The bookkeeping of D7 §4 -/

/-- The odd `t` with `lo < t < hi` that are not in `H` (as a list). -/
def gaps (H : List ℕ) (lo hi : ℕ) : List ℕ :=
  ((List.range hi).filter (fun t => lo < t && t % 2 == 1 && !(H.contains t)))

theorem mem_gaps {H : List ℕ} {lo hi t : ℕ} :
    t ∈ gaps H lo hi ↔ lo < t ∧ t < hi ∧ t % 2 = 1 ∧ t ∉ H := by
  simp [gaps, List.mem_filter, List.mem_range, and_comm, and_left_comm]

/-- **D7 §4**: exactly `228` odd numbers `t` with `711 < t < 1265` are not among the `r_i`. -/
theorem r50_gaps_card : (gaps r50 711 1265).length = 228 := by decide +kernel

/-- D7 §4: for such `t` and every `r_i`, `0 < |r_i - t| < 554`. -/
theorem r50_gaps_diff : ∀ t ∈ gaps r50 711 1265, ∀ r ∈ r50, r ≠ t ∧ r < t + 554 ∧ t < r + 554 := by
  decide +kernel

/-- D7 §4, the arithmetic of the device of [BFT15]: if `p > 554` is prime, `p ∣ b + t` and
`0 < |r - t| < 554`, then `p ∤ b + r`. -/
theorem not_dvd_of_dvd_shift {p b t r : ℕ} (hp : 554 < p) (ht : p ∣ b + t) (hrt : r ≠ t)
    (h1 : r < t + 554) (h2 : t < r + 554) : ¬ p ∣ b + r := by
  intro hr
  rcases lt_or_gt_of_ne hrt with h | h
  · have : p ∣ t - r := by
      have := Nat.dvd_sub ht hr
      rwa [show b + t - (b + r) = t - r by omega] at this
    exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
  · have : p ∣ r - t := by
      have := Nat.dvd_sub hr ht
      rwa [show b + r - (b + t) = r - t by omega] at this
    exact absurd (Nat.le_of_dvd (by omega) this) (by omega)

/-! ## The tuples of D7 §5 -/

/-- The five-tuple of D7 §5. -/
def r5 : List ℕ := [19, 25, 35, 37, 41]

/-- The three-tuple of D7 §5. -/
def r3 : List ℕ := [3, 5, 9]

/-- D7 §5: `19, 25, 35, 37, 41` are odd, below `2^6`, of binary digit sum `3`, distinct, of width
`22`, and admissible (missing `0` mod `2`, `0` mod `3`, `3` mod `5`). -/
theorem r5_facts : r5.length = 5 ∧ r5.Pairwise (· < ·) ∧
    (∀ r ∈ r5, r % 2 = 1 ∧ r < 2 ^ 6 ∧ s r = 3) ∧ (∀ r ∈ r5, 19 ≤ r ∧ r ≤ 41) ∧
    41 - 19 = 22 ∧ Admissible r5 :=
  ⟨by decide, by decide, digits_of_checkDigits 6 3 r5 (by decide), by decide, by decide,
    admissible_of_checkAdm 5 r5 [(2, 0), (3, 0), (5, 3)] (by decide)⟩

/-- D7 §5: `3, 5, 9` are odd, below `2^4`, of binary digit sum `2`, distinct, of width `6`, and
admissible (missing `0` mod `2`, `1` mod `3`). -/
theorem r3_facts : r3.length = 3 ∧ r3.Pairwise (· < ·) ∧
    (∀ r ∈ r3, r % 2 = 1 ∧ r < 2 ^ 4 ∧ s r = 2) ∧ (∀ r ∈ r3, 3 ≤ r ∧ r ≤ 9) ∧
    9 - 3 = 6 ∧ Admissible r3 :=
  ⟨by decide, by decide, digits_of_checkDigits 4 2 r3 (by decide), by decide, by decide,
    admissible_of_checkAdm 3 r3 [(2, 0), (3, 1)] (by decide)⟩

/-- D7 §5, the small primes of the device of [BFT15] for the five-tuple: the conditions
`(b + r, 15) = 1` for `r ∈ r5` force `b ≡ 0 (mod 3)`, `b ≡ 2 (mod 5)`; then `3` divides
`b + 21, b + 27, b + 33, b + 39` and `5` divides `b + 23`; `b ≡ 4 (mod 7)`, `b ≡ 4 (mod 11)` keep
`(b + r, 77) = 1` and give `7 ∣ b + 31`, `11 ∣ b + 29`. Checked over all residues mod `1155`. -/
theorem r5_small_primes : ∀ b < 1155,
    ((∀ r ∈ r5, Nat.Coprime (b + r) 15) → b % 3 = 0 ∧ b % 5 = 2) ∧
    (b % 3 = 0 ∧ b % 5 = 2 → 3 ∣ b + 21 ∧ 3 ∣ b + 27 ∧ 3 ∣ b + 33 ∧ 3 ∣ b + 39 ∧ 5 ∣ b + 23) ∧
    (b % 7 = 4 ∧ b % 11 = 4 → (∀ r ∈ r5, Nat.Coprime (b + r) 77) ∧ 7 ∣ b + 31 ∧ 11 ∣ b + 29) := by
  decide +kernel

/-- D7 §5 for the three-tuple: `(b + r, 3) = 1` for `r ∈ r3` forces `b ≡ 2 (mod 3)`, and then
`3 ∣ b + 7`. -/
theorem r3_small_primes : ∀ b < 3,
    ((∀ r ∈ r3, Nat.Coprime (b + r) 3) → b % 3 = 2) ∧ (b % 3 = 2 → 3 ∣ b + 7) := by
  decide

/-! ## The Polymath input (`claim:polymath`) as a named hypothesis -/

/-- `w = ⌊log log log x⌋` (as a natural number; primes `p ≤ w` are the primes `p ≤ log log log x`). -/
noncomputable def wOf (x : ℝ) : ℕ := ⌊Real.log (Real.log (Real.log x))⌋₊

/-- `W' = lcm(2^M, W)` with `W = ∏_{p ≤ log log log x} p` (D7 §3: "`W' = 2^{M-1} W`, the least
common multiple of `2^M` and `W`"; the two agree once `w ≥ 2`). -/
noncomputable def Wp (M : ℕ) (x : ℝ) : ℕ := Nat.lcm (2 ^ M) (primorial (wOf x))

/-- **The Polymath input**, D7 §3, Theorem `claim:polymath` (conclusion of parts (i)–(iii)) for a
given `k` and `M`:

"Let `k ≥ 2` and `M ≥ 1` be fixed, and let `{h_1, …, h_k}` be an admissible `k`-tuple of odd
integers. For each large `x` let `b = b(x)` be a residue class modulo `W'` with `b ≡ 0 (mod 2^M)`
and `(b + h_i, W') = 1` for `i = 1, …, k`. … then for every large `x` there is `n ∈ [x, 2x]` with
`n ≡ b (mod W')` such that at least two of the numbers `n + h_1, …, n + h_k` are prime."

Since `b(x)` is arbitrary, "for every large `x`" is uniform in `b`: there is `X₀` (depending on
the tuple, `k`, `M`) such that every `x ≥ X₀` and every admissible class `b` work; this is the
form below. The tuple is restricted to natural numbers (a special case of the source, so the
hypothesis is weaker than the source's statement). D7 proves:
* `PolymathDHL 50 M` for every `M ≥ 1` (part (i), modulo [Pol14]);
* `PolymathDHL 5 M` under `EH[ϑ]`, `ϑ > 0.99942` (part (ii));
* `PolymathDHL 3 M` under `GEH[ϑ]`, `ϑ ≥ 1 - 2.8·10⁻⁸` (part (iii), using `lem:e38-geh`).
None of this is formalized: it is the hypothesis. -/
def PolymathDHL (k M : ℕ) : Prop :=
  ∀ H : List ℕ, H.length = k → H.Nodup → (∀ h ∈ H, h % 2 = 1) → Admissible H →
  ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ b : ℕ, b % 2 ^ M = 0 →
    (∀ h ∈ H, Nat.Coprime (b + h) (Wp M x)) →
    ∃ n : ℕ, x ≤ n ∧ (n : ℝ) ≤ 2 * x ∧ n % Wp M x = b % Wp M x ∧
      ∃ h₁ ∈ H, ∃ h₂ ∈ H, h₁ ≠ h₂ ∧ (n + h₁).Prime ∧ (n + h₂).Prime

theorem large_w (A : ℕ) : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → A ≤ wOf x := by
  refine ⟨Real.exp (Real.exp (Real.exp A)), fun x hx => ?_⟩
  have h1 : Real.exp (Real.exp A) ≤ Real.log x := by
    rw [← Real.log_exp (Real.exp (Real.exp A))]
    exact Real.log_le_log (Real.exp_pos _) hx
  have h2 : Real.exp A ≤ Real.log (Real.log x) := by
    rw [← Real.log_exp (Real.exp A)]
    exact Real.log_le_log (Real.exp_pos _) h1
  have h3 : (A : ℝ) ≤ Real.log (Real.log (Real.log x)) := by
    rw [← Real.log_exp (A : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) h2
  exact Nat.le_floor h3

theorem prime_dvd_Wp {M q : ℕ} {x : ℝ} (hq : q.Prime) (h : q ∣ Wp M x) : q = 2 ∨ q ≤ wOf x := by
  have h' : q ∣ 2 ^ M * primorial (wOf x) := h.trans (Nat.lcm_dvd_mul _ _)
  rcases (Nat.Prime.dvd_mul hq).1 h' with h2 | hp
  · left; exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h2)
  · right
    have : q ∈ (primorial (wOf x)).primeFactors :=
      Nat.mem_primeFactors.2 ⟨hq, hp, primorial_ne_zero _⟩
    rw [primeFactors_primorial] at this
    exact (Nat.mem_primesLE.1 this).1

theorem dvd_Wp {M q : ℕ} {x : ℝ} (hq : q.Prime) (hw : q ≤ wOf x) : q ∣ Wp M x := by
  refine dvd_trans ?_ (Nat.dvd_lcm_right _ _)
  rw [primorial_eq_prod_primesLE]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_primesLE.2 ⟨hw, hq⟩)

theorem dvd_add_of_modEq {q b c : ℕ} (hc : c ≤ q) (hb : b ≡ q - c [MOD q]) : q ∣ b + c := by
  have h1 : b + c ≡ q - c + c [MOD q] := Nat.ModEq.add_right c hb
  rw [show q - c + c = q by omega] at h1
  exact (Nat.modEq_zero_iff_dvd).1 (h1.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl))

theorem mod_eq_of_dvd_add {q b c h : ℕ} (hc : c < q) (h1 : q ∣ b + c) (h2 : q ∣ b + h) :
    h % q = c := by
  have : b + h ≡ b + c [MOD q] :=
    (Nat.modEq_zero_iff_dvd.2 h2).trans (Nat.modEq_zero_iff_dvd.2 h1).symm
  have := Nat.ModEq.add_left_cancel' b this
  rw [this, Nat.mod_eq_of_lt hc]

/-! ## The deduction of `thm:gap554` and `thm:gapEH` from the Polymath input -/

/-- **Generic deduction** (D7 §2, §4, §5): an admissible tuple `H` of odd numbers below `2^M`
with a common digit sum `d`, smallest element `lo` and largest `hi`, together with
`PolymathDHL H.length M`, gives infinitely many pairs of *consecutive* primes `p < q` with
`s(p) = s(q)` and `q - p ≤ hi - lo`.

The proof is the device of [BFT15] as in D7 §4, with the auxiliary primes `p_t` (one for each odd
`t ∈ (lo, hi)` not in `H`) chosen by Bertrand's postulate in disjoint ranges `(2^{t+hi}, 2^{t+hi+1}]`.
(For the short tuples D7 §5 uses the small primes `3, 5, 7, 11` instead; any choice works.) -/
theorem consecutive_of_polymath (H : List ℕ) (M d lo hi : ℕ) (hM : 1 ≤ M) (hnd : H.Nodup)
    (hdig : ∀ h ∈ H, h % 2 = 1 ∧ h < 2 ^ M ∧ s h = d) (hadm : Admissible H)
    (hlo : lo ∈ H) (hhi : hi ∈ H) (hrange : ∀ h ∈ H, lo ≤ h ∧ h ≤ hi)
    (hP : PolymathDHL H.length M) (N : ℕ) :
    ∃ p q : ℕ, N ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ (∀ m, p < m → m < q → ¬ m.Prime) ∧
      s p = s q ∧ q - p ≤ hi - lo := by
  classical
  obtain ⟨X₀, hX₀⟩ := hP H rfl hnd (fun h hh => (hdig h hh).1) hadm
  -- the auxiliary primes `P t`
  have hB : ∀ t : ℕ, ∃ p, p.Prime ∧ 2 ^ (t + hi) < p ∧ p ≤ 2 * 2 ^ (t + hi) := fun t =>
    Nat.exists_prime_lt_and_le_two_mul _ (by positivity)
  choose P hPp hPlo hPhi using hB
  have hPinj : ∀ t t', P t = P t' → t = t' := by
    intro t t' he
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : 2 * 2 ^ (t + hi) ≤ 2 ^ (t' + hi) := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have := hPhi t; have := hPlo t'; omega
    · have : 2 * 2 ^ (t' + hi) ≤ 2 ^ (t + hi) := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have := hPhi t'; have := hPlo t; omega
  have hPbig : ∀ t, 1 ≤ t → hi < P t ∧ 2 < P t := by
    intro t ht
    have h1 : hi < 2 ^ hi := Nat.lt_two_pow_self
    have h2 : 2 ^ hi ≤ 2 ^ (t + hi) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ 1 ≤ 2 ^ (t + hi) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := hPlo t
    omega
  set G := gaps H lo hi with hG
  set A : ℕ := (G.map P).sum + 3 with hA
  have hPA : ∀ t ∈ G, P t ≤ A := by
    intro t ht
    have : P t ≤ (G.map P).sum := List.le_sum_of_mem (List.mem_map.2 ⟨t, ht, rfl⟩)
    omega
  obtain ⟨X₁, hX₁⟩ := large_w A
  set x : ℝ := max (max X₀ X₁) (max (N : ℝ) (A : ℝ)) with hx
  have hxX₀ : X₀ ≤ x := le_trans (le_max_left _ _) (le_max_left _ _)
  have hxX₁ : X₁ ≤ x := le_trans (le_max_right _ _) (le_max_left _ _)
  have hxN : (N : ℝ) ≤ x := le_trans (le_max_left _ _) (le_max_right _ _)
  have hxA : (A : ℝ) ≤ x := le_trans (le_max_right _ _) (le_max_right _ _)
  have hw : A ≤ wOf x := hX₁ x hxX₁
  -- missed classes
  have hc0 : ∀ q, ∃ c, q.Prime → c < q ∧ ∀ h ∈ H, h % q ≠ c := by
    intro q
    by_cases hq : q.Prime
    · obtain ⟨c, hc, hh⟩ := hadm q hq; exact ⟨c, fun _ => ⟨hc, hh⟩⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose c hc using hc0
  -- the residues and moduli for the Chinese remainder theorem
  let a : ℕ → ℕ := fun q =>
    if q = 2 then 0 else if h : ∃ t ∈ G, P t = q then q - Classical.choose h % q else q - c q
  let m : ℕ → ℕ := fun q => if q = 2 then 2 ^ M else q
  let T : Finset ℕ := insert 2 (Nat.primesLE (wOf x))
  have hTp : ∀ q ∈ T, q.Prime := by
    intro q hq
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact Nat.prime_two
    · exact Nat.prime_of_mem_primesLE hq
  have hs : ∀ q ∈ T, m q ≠ 0 := by
    intro q hq
    by_cases h2 : q = 2
    · simp [m, h2]
    · simp only [m, h2, ite_false]; exact (hTp q hq).ne_zero
  have pp : Set.Pairwise (T : Set ℕ) (Function.onFun Nat.Coprime m) := by
    intro q hq q' hq' hne
    have hpq := hTp q hq
    have hpq' := hTp q' hq'
    have hcop : Nat.Coprime q q' := (Nat.coprime_primes hpq hpq').2 hne
    simp only [Function.onFun, m]
    by_cases h2 : q = 2
    · have h2' : q' ≠ 2 := fun h => hne (h2.trans h.symm)
      simp only [h2, h2', ite_true, ite_false]
      subst h2; exact Nat.Coprime.pow_left M hcop
    · by_cases h2' : q' = 2
      · simp only [h2, h2', ite_true, ite_false]
        subst h2'; exact Nat.Coprime.pow_right M hcop
      · simp only [h2, h2', ite_false]; exact hcop
  obtain ⟨b, hb⟩ := Nat.chineseRemainderOfFinset a m T hs pp
  have hb2 : b % 2 ^ M = 0 := by
    have := hb 2 (Finset.mem_insert_self _ _)
    simpa [m, a, Nat.ModEq] using this
  have hbeven : 2 ∣ b :=
    (dvd_pow_self 2 (by omega : M ≠ 0)).trans (Nat.dvd_of_mod_eq_zero hb2)
  -- the residue of `b` at an odd prime `q ≤ w`
  have hbq : ∀ q, q.Prime → q ≠ 2 → q ≤ wOf x → b ≡ a q [MOD q] := by
    intro q hq hq2 hqw
    have := hb q (Finset.mem_insert_of_mem (Nat.mem_primesLE.2 ⟨hqw, hq⟩))
    simpa [m, hq2] using this
  have hcop : ∀ h ∈ H, Nat.Coprime (b + h) (Wp M x) := by
    intro h hh
    apply Nat.coprime_of_dvd
    intro q hq hqb hqW
    have hhodd := (hdig h hh).1
    by_cases hq2 : q = 2
    · subst hq2; omega
    rcases prime_dvd_Wp hq hqW with h2 | hqw
    · exact hq2 h2
    have hbq' := hbq q hq hq2 hqw
    by_cases hex : ∃ t ∈ G, P t = q
    · have hchoose := Classical.choose_spec hex
      set t := Classical.choose hex
      have hbq'' : b ≡ q - t % q [MOD q] := by simpa [a, hq2, hex] using hbq'
      have htG := mem_gaps.1 hchoose.1
      have hPt : hi < P t := (hPbig t (by omega)).1
      rw [hchoose.2] at hPt
      have hmod := mod_eq_of_dvd_add (Nat.mod_lt _ hq.pos)
        (dvd_add_of_modEq (Nat.mod_lt _ hq.pos).le hbq'') hqb
      rw [Nat.mod_eq_of_lt (by have := (hrange h hh).2; omega),
        Nat.mod_eq_of_lt (by omega)] at hmod
      exact htG.2.2.2 (hmod ▸ hh)
    · have hbq'' : b ≡ q - c q [MOD q] := by simpa [a, hq2, hex] using hbq'
      have hcq := hc q hq
      exact hcq.2 h hh (mod_eq_of_dvd_add hcq.1 (dvd_add_of_modEq hcq.1.le hbq'') hqb)
  obtain ⟨n, hxn, -, hnb, h₁, h₁H, h₂, h₂H, hne, hp₁, hp₂⟩ := hX₀ x hxX₀ b hb2 hcop
  have hnbW : n ≡ b [MOD Wp M x] := hnb
  have hn2M : 2 ^ M ∣ n := by
    have := Nat.ModEq.of_dvd (Nat.dvd_lcm_left _ _) hnbW
    have hb0 : b ≡ 0 [MOD 2 ^ M] := by simpa [Nat.ModEq] using hb2
    exact Nat.modEq_zero_iff_dvd.1 (this.trans hb0)
  have hneven : 2 ∣ n := (dvd_pow_self 2 (by omega : M ≠ 0)).trans hn2M
  have hnA : A ≤ n := by exact_mod_cast hxA.trans hxn
  have hnN : N ≤ n := by exact_mod_cast hxN.trans hxn
  -- every `n + t` with `t` a gap is composite
  have hgap : ∀ t ∈ G, P t ∣ n + t ∧ 2 ≤ P t ∧ P t < n + t := by
    intro t ht
    have htG := mem_gaps.1 ht
    have hPt := hPbig t (by omega)
    have hPw : P t ≤ wOf x := (hPA t ht).trans hw
    have hP2 : P t ≠ 2 := by omega
    have hex : ∃ t' ∈ G, P t' = P t := ⟨t, ht, rfl⟩
    have hchoose := Classical.choose_spec hex
    have ht' : Classical.choose hex = t := hPinj _ _ hchoose.2
    have hbP : b ≡ P t - t % P t [MOD P t] := by
      have := hbq (P t) (hPp t) hP2 hPw
      simpa [a, hP2, hex, ht'] using this
    have hnP : n ≡ P t - t % P t [MOD P t] := (Nat.ModEq.of_dvd (dvd_Wp (hPp t) hPw) hnbW).trans hbP
    have h1 : P t ∣ n + t % P t := dvd_add_of_modEq (Nat.mod_lt _ (hPp t).pos).le hnP
    have h2 : n + t ≡ n + t % P t [MOD P t] := Nat.ModEq.add_left n (Nat.mod_modEq t _).symm
    refine ⟨(Nat.modEq_zero_iff_dvd).1 (h2.trans ((Nat.modEq_zero_iff_dvd).2 h1)), by omega, ?_⟩
    have := hPA t ht; omega
  -- the primes in `[n + lo, n + hi]` are among the `n + h`, `h ∈ H`
  have honly : ∀ j, lo ≤ j → j ≤ hi → (n + j).Prime → j ∈ H := by
    intro j hlj hjh hpr
    by_contra hjH
    rcases Nat.even_or_odd j with hje | hjo
    · have h2 : 2 ∣ n + j := dvd_add hneven (even_iff_two_dvd.1 hje)
      rcases hpr.eq_one_or_self_of_dvd 2 h2 with h | h
      · omega
      · omega
    · have hjlo : j ≠ lo := fun h => hjH (h ▸ hlo)
      have hjhi : j ≠ hi := fun h => hjH (h ▸ hhi)
      have hjG : j ∈ G := mem_gaps.2 ⟨by omega, by omega, Nat.odd_iff.1 hjo, hjH⟩
      obtain ⟨hd, h2, hlt⟩ := hgap j hjG
      rcases hpr.eq_one_or_self_of_dvd _ hd with h | h <;> omega
  have hsn : ∀ h ∈ H, s (n + h) = s (n / 2 ^ M) + d := by
    intro h hh
    obtain ⟨-, hlt, hsd⟩ := hdig h hh
    conv_lhs => rw [← Nat.mul_div_cancel' hn2M]
    rw [s_pow_mul_add M _ h hlt, hsd]
  have key : ∀ a₀ ∈ H, ∀ c₀ ∈ H, a₀ < c₀ → (n + a₀).Prime → (n + c₀).Prime →
      ∃ p q : ℕ, N ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ (∀ m, p < m → m < q → ¬ m.Prime) ∧
        s p = s q ∧ q - p ≤ hi - lo := by
    intro a₀ ha₀ c₀ hc₀ hac hpa hpc
    have hex : ∃ j, n + a₀ < j ∧ j.Prime := ⟨n + c₀, by omega, hpc⟩
    obtain ⟨hlt, hqp⟩ := Nat.find_spec hex
    have hle : Nat.find hex ≤ n + c₀ := Nat.find_min' hex ⟨by omega, hpc⟩
    have hra := hrange a₀ ha₀
    have hrc := hrange c₀ hc₀
    have hqH : Nat.find hex - n ∈ H := by
      apply honly _ (by omega) (by omega)
      rwa [show n + (Nat.find hex - n) = Nat.find hex by omega]
    refine ⟨n + a₀, Nat.find hex, by omega, hlt, hpa, hqp, ?_, ?_, ?_⟩
    · intro j hj1 hj2 hj
      exact Nat.find_min hex hj2 ⟨hj1, hj⟩
    · rw [hsn a₀ ha₀, ← hsn _ hqH, show n + (Nat.find hex - n) = Nat.find hex by omega]
    · have := (hrange _ hqH).2; omega
  rcases lt_or_gt_of_ne hne with h | h
  · exact key h₁ h₁H h₂ h₂H h hp₁ hp₂
  · exact key h₂ h₂H h₁ h₁H h hp₂ hp₁

/-- **Theorem `thm:gap554` (ii)** (D7 §1; proof in §2 and §4). Paper: D7 §1.1, Theorem
\ref{thm:gap554}(ii) (label `thm:gap554`). From the Polymath input `claim:polymath`(i) with
`k = 50`, `M = 11` (hypothesis `PolymathDHL 50 11`): there are infinitely many pairs of
consecutive primes `p < q` with `s(p) = s(q)` and `q - p ≤ 554`.
Covered: the whole deduction from the hypothesis (tuple data, no carries, choice of the class `b`
by the Chinese remainder theorem, the device of [BFT15]). Not covered: `claim:polymath` itself. -/
theorem gap554_ii (hP : PolymathDHL 50 11) (N : ℕ) :
    ∃ p q : ℕ, N ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ (∀ m, p < m → m < q → ¬ m.Prime) ∧
      s p = s q ∧ q - p ≤ 554 := by
  have := consecutive_of_polymath r50 11 6 711 1265 (by norm_num) r50_nodup r50_digits
    r50_admissible (by decide) (by decide) (r50_width.2.2.1) (r50_length ▸ hP) N
  simpa using this

/-- **Theorem `thm:gap554` (i)** (D7 §1; proof in §2). Paper: D7 §1.1, Theorem
\ref{thm:gap554}(i) (label `thm:gap554`). From `PolymathDHL 50 11`: there are infinitely many
pairs of primes `p < q` with `s(p) = s(q)` and `q - p ≤ 554`. (A corollary of part (ii).)
Not covered: `claim:polymath` itself. -/
theorem gap554_i (hP : PolymathDHL 50 11) (N : ℕ) :
    ∃ p q : ℕ, N ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ s p = s q ∧ q - p ≤ 554 := by
  obtain ⟨p, q, h1, h2, h3, h4, -, h6, h7⟩ := gap554_ii hP N
  exact ⟨p, q, h1, h2, h3, h4, h6, h7⟩

/-- **Theorem `thm:gapEH` (i)** (D7 §1; proof in §5). Paper: D7 §1.1, Theorem \ref{thm:gapEH}(i)
(label `thm:gapEH`). From `claim:polymath`(ii) with `k = 5`, `M = 6` (which D7 derives from
`EH[ϑ]`, `ϑ > 0.99942`; here the hypothesis `PolymathDHL 5 6`): infinitely many pairs of
consecutive primes `p < q` with `s(p) = s(q)` and `q - p ≤ 22`.
Not covered: `EH[ϑ]` and the passage from it to `PolymathDHL 5 6`. -/
theorem gapEH_i (hP : PolymathDHL 5 6) (N : ℕ) :
    ∃ p q : ℕ, N ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ (∀ m, p < m → m < q → ¬ m.Prime) ∧
      s p = s q ∧ q - p ≤ 22 := by
  have := consecutive_of_polymath r5 6 3 19 41 (by norm_num) (r5_facts.2.1.imp Nat.ne_of_lt)
    r5_facts.2.2.1 r5_facts.2.2.2.2.2 (by decide) (by decide) r5_facts.2.2.2.1
    (r5_facts.1 ▸ hP) N
  simpa using this

/-- **Theorem `thm:gapEH` (ii)** (D7 §1; proof in §5). Paper: D7 §1.1, Theorem \ref{thm:gapEH}(ii)
(label `thm:gapEH`). From `claim:polymath`(iii) with `k = 3`, `M = 4` (which D7 derives from
`GEH[ϑ]`, `ϑ ≥ 1 - 2.8·10⁻⁸`, and `lem:e38-geh`; here the hypothesis `PolymathDHL 3 4`):
infinitely many pairs of consecutive primes `p < q` with `s(p) = s(q)` and `q - p ≤ 6`.
Not covered: `GEH[ϑ]`, `lem:e38-geh`, and the passage to `PolymathDHL 3 4`. -/
theorem gapEH_ii (hP : PolymathDHL 3 4) (N : ℕ) :
    ∃ p q : ℕ, N ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ (∀ m, p < m → m < q → ¬ m.Prime) ∧
      s p = s q ∧ q - p ≤ 6 := by
  have := consecutive_of_polymath r3 4 2 3 9 (by norm_num) (r3_facts.2.1.imp Nat.ne_of_lt)
    r3_facts.2.2.1 r3_facts.2.2.2.2.2 (by decide) (by decide) r3_facts.2.2.2.1
    (r3_facts.1 ▸ hP) N
  simpa using this

end D7Tuples
end DigitSums

#print axioms DigitSums.D7Tuples.s_pow_mul_add
#print axioms DigitSums.D7Tuples.s_two_pow_eleven_mul_add
#print axioms DigitSums.D7Tuples.r50_length
#print axioms DigitSums.D7Tuples.r50_sorted
#print axioms DigitSums.D7Tuples.r50_nodup
#print axioms DigitSums.D7Tuples.r50_digits
#print axioms DigitSums.D7Tuples.r50_admissible
#print axioms DigitSums.D7Tuples.r50_width
#print axioms DigitSums.D7Tuples.r50_shift
#print axioms DigitSums.D7Tuples.r50_gaps_card
#print axioms DigitSums.D7Tuples.r50_gaps_diff
#print axioms DigitSums.D7Tuples.not_dvd_of_dvd_shift
#print axioms DigitSums.D7Tuples.r5_facts
#print axioms DigitSums.D7Tuples.r3_facts
#print axioms DigitSums.D7Tuples.r5_small_primes
#print axioms DigitSums.D7Tuples.r3_small_primes
#print axioms DigitSums.D7Tuples.consecutive_of_polymath
#print axioms DigitSums.D7Tuples.gap554_i
#print axioms DigitSums.D7Tuples.gap554_ii
#print axioms DigitSums.D7Tuples.gapEH_i
#print axioms DigitSums.D7Tuples.gapEH_ii
