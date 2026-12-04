import Mathlib

/-!
# S006 Module A: Carry-Free Admissible Tuple Construction (`L055`)

Formalizes **Lemma A (Carry-Free Admissible Tuple)** from
`notes/exchange/scoping/out/gemini/S006/THEOREM_SKETCH_LARGE_BASE.md` (§2, Module A)
for every base `b ≥ 3`, every forbidden digit `a₀ < b`, and every `k ≥ 1`.

## Construction (explicit, zero missing hypotheses)
* `r0 b a₀`: unit modulo `b` avoiding `a₀` (`1` if `a₀ ≠ 1`, else `b - 1`; both are coprime to `b`
  and distinct since `b ≥ 3`).
* `d1 a₀`, `d2 a₀`: two distinct allowed digits `d1 < d2 < b` avoiding `a₀`
  (`(1, 2)` if `a₀ = 0`, `(0, 2)` if `a₀ = 1`, `(0, 1)` if `a₀ ≥ 2`), with `Δ = d2 - d1 ∈ {1, 2}`.
* `P b k := ∏ p ∈ (Finset.range (k + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ b), p`
  (equals `1` automatically if the filter is empty), `L b k := Nat.totient (P b k) ≥ 1`,
  `M b k := 1 + (k + P b k) * L b k ≥ 2`.
* For `i : Fin k`, the exponent set `I_i := { (i + 1 + t) * L | t < P } ⊆ {L, 2L, …, (k+P-1)L} ⊆ {1, …, M-1}`
  has exact cardinality `P`, yielding
  `r := r0 + ∑ j ∈ Ico 1 M, d1 * b ^ j` and `h i := ∑ t ∈ range P, Δ * b ^ ((i + 1 + t) * L)`.

## Targets proved (all `whole`)
1. `carry_free_no_carry`: `r + h i < b ^ M`, and for any `n` with `n % b ^ M = r`,
   `(n + h i) / b ^ M = n / b ^ M` and `(n + h i) % b ^ M = r + h i`.
2. `bottom_digits_avoid` & `digits_closure`: for every `j < M`, the `j`-th base-`b` digit
   `((n + h i) / b ^ j) % b ≠ a₀` (including internal zeros when `a₀ = 0`), and
   `a₀ ∉ Nat.digits b (n + h i)` whenever `a₀ ∉ Nat.digits b (n / b ^ M)`.
3. `coprime_r_add_h` & `coprime_n_add_h`: `Nat.Coprime (r + h i) b` and `Nat.Coprime (n + h i) b`.
4. `h_strictMono` & `h_admissible`: `h` is strictly increasing and admissible
   (`∀ p, p.Prime → ∃ a < p, ∀ i : Fin k, h i % p ≠ a`, covering `p ∣ b`, `p ≤ k ∧ ¬ p ∣ b`, `p > k`).
5. `lemmaA_carry_free_admissible_tuple`: combined existential statement matching Lemma A verbatim.

Zero `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, or `unsafe`.
-/

set_option autoImplicit false

namespace DigitSums.S006CarryFree

open Finset

/-! ## Section 1: Explicit Parameters `r0`, `d1`, `d2`, `P`, `L`, `M`, `r`, `h` -/

/-- The `j`-th base-`b` digit of `x`: `(x / b ^ j) % b`. -/
def digit (b j x : ℕ) : ℕ :=
  (x / b ^ j) % b

/-- Admissibility of a `k`-tuple `h : Fin k → ℕ`: for every prime `p`, `h` misses at least
one residue class modulo `p`. -/
def IsAdmissible {k : ℕ} (h : Fin k → ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ a : ℕ, a < p ∧ ∀ i : Fin k, h i % p ≠ a

/-- Explicit unit `r₀ ∈ {1, …, b-1} \ {a₀}` coprime to `b` (for `b ≥ 3`). -/
def r0 (b a₀ : ℕ) : ℕ :=
  if a₀ = 1 then b - 1 else 1

/-- Lower allowed digit `d₁ ∈ {0, …, b-1} \ {a₀}` (for `b ≥ 3`). -/
def d1 (a₀ : ℕ) : ℕ :=
  if a₀ = 0 then 1 else 0

/-- Upper allowed digit `d₂ ∈ {0, …, b-1} \ {a₀}` with `d₁ < d₂` (for `b ≥ 3`). -/
def d2 (a₀ : ℕ) : ℕ :=
  if a₀ ≤ 1 then 2 else 1

/-- Digit step `Δ = d₂ - d₁ ∈ {1, 2}`. -/
def delta (a₀ : ℕ) : ℕ :=
  d2 a₀ - d1 a₀

/-- Product of all primes `p ≤ k` not dividing `b` (`= 1` if empty). -/
def P (b k : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (k + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ b), p

/-- Euler totient `L = φ(P)`. -/
def L (b k : ℕ) : ℕ :=
  Nat.totient (P b k)

/-- Suffix length `M = 1 + (k + P) * L`. -/
def M (b k : ℕ) : ℕ :=
  1 + (k + P b k) * L b k

/-- Fixed length-`M` suffix `r = r₀ + ∑_{j=1}^{M-1} d₁ b^j`. -/
def suffixR (b a₀ k : ℕ) : ℕ :=
  r0 b a₀ + ∑ j ∈ Finset.Ico 1 (M b k), d1 a₀ * b ^ j

/-- Exponent set `I_i = {(i + 1 + t) * L | t < P}` for `i : Fin k`. -/
def expSet (b k : ℕ) (i : Fin k) : Finset ℕ :=
  (Finset.range (P b k)).image (fun t => ((i : ℕ) + 1 + t) * L b k)

/-- The `i`-th shift `h_i = ∑_{t < P} Δ * b^{(i + 1 + t) * L}`. -/
def shiftH (b a₀ k : ℕ) (i : Fin k) : ℕ :=
  ∑ t ∈ Finset.range (P b k), delta a₀ * b ^ (((i : ℕ) + 1 + t) * L b k)

/-- Combined `j`-th digit of `r + h_i` for `j < M`. -/
def combinedDigit (b a₀ k : ℕ) (i : Fin k) (j : ℕ) : ℕ :=
  if j = 0 then r0 b a₀
  else if j ∈ expSet b k i then d2 a₀
  else d1 a₀

/-! ## Section 2: Basic Properties of `r0`, `d1`, `d2`, `P`, `L`, `M` -/

lemma r0_props {b a₀ : ℕ} (hb : 3 ≤ b) :
    1 ≤ r0 b a₀ ∧ r0 b a₀ < b ∧ r0 b a₀ ≠ a₀ ∧ Nat.Coprime (r0 b a₀) b := by
  unfold r0
  split_ifs with h
  · refine ⟨by omega, by omega, by omega, ?_⟩
    exact (Nat.coprime_self_sub_left (by omega : 1 ≤ b)).mpr (Nat.coprime_one_left b)
  · exact ⟨le_rfl, by omega, Ne.symm h, Nat.coprime_one_left b⟩

lemma d1_d2_props {b a₀ : ℕ} (hb : 3 ≤ b) :
    d1 a₀ < d2 a₀ ∧ d2 a₀ < b ∧ d1 a₀ ≠ a₀ ∧ d2 a₀ ≠ a₀ ∧
    1 ≤ delta a₀ ∧ d1 a₀ + delta a₀ = d2 a₀ := by
  unfold delta
  unfold d1 d2
  split_ifs <;> omega

lemma P_pos (b k : ℕ) : 0 < P b k := by
  unfold P
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.1 hp).2.1.pos

lemma P_coprime_b (b k : ℕ) : Nat.Coprime b (P b k) := by
  unfold P
  refine Nat.Coprime.prod_right fun p hp => ?_
  have ⟨hprime, hndvd⟩ := (Finset.mem_filter.1 hp).2
  exact (hprime.coprime_iff_not_dvd.2 hndvd).symm

lemma dvd_P_of_prime {b k p : ℕ} (hp : p.Prime) (hpk : p ≤ k) (hnb : ¬ p ∣ b) :
    p ∣ P b k := by
  unfold P
  exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hp, hnb⟩)

lemma L_pos (b k : ℕ) : 0 < L b k :=
  Nat.totient_pos.2 (P_pos b k)

lemma M_ge_two {b k : ℕ} (hk : 1 ≤ k) : 2 ≤ M b k := by
  unfold M
  have hP := P_pos b k
  have hL := L_pos b k
  nlinarith

lemma exp_mem_Ico {b k : ℕ} (i : Fin k) {t : ℕ} (ht : t < P b k) :
    ((i : ℕ) + 1 + t) * L b k ∈ Finset.Ico 1 (M b k) := by
  rw [Finset.mem_Ico]
  have hL := L_pos b k
  have hi : (i : ℕ) < k := i.isLt
  unfold M
  constructor
  · nlinarith
  · have hsum : (i : ℕ) + 1 + t ≤ k + P b k := by omega
    have hmul : ((i : ℕ) + 1 + t) * L b k ≤ (k + P b k) * L b k := Nat.mul_le_mul_right _ hsum
    omega

lemma expSet_subset_Ico (b k : ℕ) (i : Fin k) :
    expSet b k i ⊆ Finset.Ico 1 (M b k) := by
  intro j hj
  rcases Finset.mem_image.1 hj with ⟨t, ht, rfl⟩
  exact exp_mem_Ico i (Finset.mem_range.1 ht)

lemma shiftH_eq_sum_expSet (b a₀ k : ℕ) (i : Fin k) :
    shiftH b a₀ k i = ∑ j ∈ expSet b k i, delta a₀ * b ^ j := by
  unfold shiftH expSet
  rw [Finset.sum_image]
  intro t₁ _ t₂ _ heq
  have hL := L_pos b k
  have h1 : (i : ℕ) + 1 + t₁ = (i : ℕ) + 1 + t₂ := Nat.eq_of_mul_eq_mul_right hL heq
  omega

/-! ## Section 3: Base-`b` Positional Expansion Lemmas -/

/-- Exact value and digit extraction for any base-`b` polynomial `∑_{j < M} c j * b ^ j`
with `c j < b` for all `j < M`. -/
lemma base_poly_lt {b : ℕ} (hb : 2 ≤ b) :
    ∀ (M : ℕ) (c : ℕ → ℕ), (∀ j < M, c j < b) →
      ∑ j ∈ Finset.range M, c j * b ^ j < b ^ M
  | 0, _, _ => by simp
  | M + 1, c, hc => by
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := base_poly_lt hb M c (fun j hj => hc j (by omega))
    have h2 : c M + 1 ≤ b := hc M (by omega)
    have h3 : (c M + 1) * b ^ M ≤ b * b ^ M := Nat.mul_le_mul_right _ h2
    have h4 : c M * b ^ M + b ^ M = (c M + 1) * b ^ M := by ring
    have h5 : b * b ^ M = b ^ M * b := Nat.mul_comm _ _
    omega

lemma base_poly_digit {b : ℕ} (hb : 2 ≤ b) {M : ℕ} {c : ℕ → ℕ}
    (hc : ∀ j < M, c j < b) {m : ℕ} {j : ℕ} (hj : j < M) :
    digit b j (b ^ M * m + ∑ l ∈ Finset.range M, c l * b ^ l) = c j := by
  unfold digit
  have hsplit : ∑ l ∈ Finset.range M, c l * b ^ l =
      (∑ l ∈ Finset.range j, c l * b ^ l) +
      c j * b ^ j +
      (∑ l ∈ Finset.Ico (j + 1) M, c l * b ^ l) := by
    have h1 := (Finset.sum_range_add_sum_Ico (fun l => c l * b ^ l) (show j + 1 ≤ M by omega)).symm
    rw [Finset.sum_range_succ] at h1
    exact h1
  set lo := ∑ l ∈ Finset.range j, c l * b ^ l
  have hlo_lt : lo < b ^ j := base_poly_lt hb j c (fun l hl => hc l (by omega))
  have hhi_dvd : b ^ (j + 1) ∣ b ^ M * m + ∑ l ∈ Finset.Ico (j + 1) M, c l * b ^ l := by
    refine dvd_add ?_ ?_
    · exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow b (by omega)) m
    · refine Finset.dvd_sum fun l hl => ?_
      have hl' : j + 1 ≤ l := (Finset.mem_Ico.1 hl).1
      exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow b hl') (c l)
  rcases hhi_dvd with ⟨Q, hQ⟩
  have hbj_pos : 0 < b ^ j := Nat.pow_pos (by omega)
  have hval : b ^ M * m + ∑ l ∈ Finset.range M, c l * b ^ l =
      lo + b ^ j * (c j + b * Q) := by
    rw [hsplit]
    have hpow : b ^ (j + 1) = b ^ j * b := pow_succ b j
    calc b ^ M * m + (lo + c j * b ^ j + ∑ l ∈ Finset.Ico (j + 1) M, c l * b ^ l)
        = (b ^ M * m + ∑ l ∈ Finset.Ico (j + 1) M, c l * b ^ l) + lo + c j * b ^ j := by ring
      _ = b ^ j * b * Q + lo + c j * b ^ j := by rw [hQ, hpow]
      _ = lo + b ^ j * (c j + b * Q) := by ring
  rw [hval, Nat.add_mul_div_left _ _ hbj_pos, Nat.div_eq_of_lt hlo_lt, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc j hj)]

/-- Exact base-`b` expansion of `r + h_i`. -/
lemma suffixR_add_shiftH_eq {b a₀ k : ℕ} (hb : 3 ≤ b) (hk : 1 ≤ k) (i : Fin k) :
    suffixR b a₀ k + shiftH b a₀ k i =
      ∑ j ∈ Finset.range (M b k), combinedDigit b a₀ k i j * b ^ j := by
  have hM1 : 1 ≤ M b k := le_trans (by omega) (M_ge_two (b := b) hk)
  have hhd := d1_d2_props (a₀ := a₀) hb
  have hsub := expSet_subset_Ico b k i
  unfold suffixR
  rw [shiftH_eq_sum_expSet]
  have hrange : ∑ j ∈ Finset.range (M b k), combinedDigit b a₀ k i j * b ^ j =
      combinedDigit b a₀ k i 0 * b ^ 0 +
      ∑ j ∈ Finset.Ico 1 (M b k), combinedDigit b a₀ k i j * b ^ j := by
    rw [← Finset.sum_range_add_sum_Ico (fun j => combinedDigit b a₀ k i j * b ^ j) hM1]
    simp
  rw [hrange]
  simp only [combinedDigit, ↓reduceIte, pow_zero, mul_one]
  rw [add_assoc]
  congr 1
  have hsum_ite : ∑ j ∈ Finset.Ico 1 (M b k), (if j ∈ expSet b k i then delta a₀ * b ^ j else 0) =
      ∑ j ∈ expSet b k i, delta a₀ * b ^ j := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub]
  rw [← hsum_ite, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj0 : j ≠ 0 := by have := (Finset.mem_Ico.1 hj).1; omega
  simp only [hj0, ↓reduceIte]
  split_ifs
  · rw [← add_mul, hhd.2.2.2.2.2]
  · simp

lemma combinedDigit_props {b a₀ k : ℕ} (hb : 3 ≤ b) (i : Fin k) (j : ℕ) :
    combinedDigit b a₀ k i j < b ∧ combinedDigit b a₀ k i j ≠ a₀ := by
  have hr := r0_props (a₀ := a₀) hb
  have hd := d1_d2_props (a₀ := a₀) hb
  unfold combinedDigit
  split_ifs
  · exact ⟨hr.2.1, hr.2.2.1⟩
  · exact ⟨hd.2.1, hd.2.2.2.1⟩
  · exact ⟨lt_trans hd.1 hd.2.1, hd.2.2.1⟩

/-! ## Section 4: The Four Targets of L055 -/

/-- **Target 1 (No carry into position `M`)**: `r + h_i < b ^ M`, and for every `n ≡ r (mod b ^ M)`,
adding `h_i` produces zero carry into position `M`:
`(n + h_i) / b ^ M = n / b ^ M` and `(n + h_i) % b ^ M = r + h_i`. -/
theorem carry_free_no_carry {b a₀ k : ℕ} (hb : 3 ≤ b) (hk : 1 ≤ k) (i : Fin k) :
    suffixR b a₀ k + shiftH b a₀ k i < b ^ M b k ∧
    ∀ n : ℕ, n % b ^ M b k = suffixR b a₀ k →
      (n + shiftH b a₀ k i) / b ^ M b k = n / b ^ M b k ∧
      (n + shiftH b a₀ k i) % b ^ M b k = suffixR b a₀ k + shiftH b a₀ k i := by
  have hlt : suffixR b a₀ k + shiftH b a₀ k i < b ^ M b k := by
    rw [suffixR_add_shiftH_eq hb hk i]
    exact base_poly_lt (by omega) (M b k) (combinedDigit b a₀ k i)
      (fun j _ => (combinedDigit_props hb i j).1)
  refine ⟨hlt, fun n hn => ?_⟩
  have hdecomp : n = b ^ M b k * (n / b ^ M b k) + suffixR b a₀ k := by
    have := Nat.div_add_mod n (b ^ M b k)
    omega
  have hsum : n + shiftH b a₀ k i =
      (suffixR b a₀ k + shiftH b a₀ k i) + b ^ M b k * (n / b ^ M b k) := by omega
  have hbM_pos : 0 < b ^ M b k := Nat.pow_pos (by omega)
  constructor
  · rw [hsum, Nat.add_mul_div_left _ _ hbM_pos, Nat.div_eq_of_lt hlt, zero_add]
  · rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- **Target 2a (Bottom `M` digits avoid `a₀`, including internal zeros when `a₀ = 0`)**:
for every `n ≡ r (mod b ^ M)` and every position `j < M`, `digit b j (n + h_i) ≠ a₀`. -/
theorem bottom_digits_avoid {b a₀ k : ℕ} (hb : 3 ≤ b) (hk : 1 ≤ k) (i : Fin k)
    {n : ℕ} (hn : n % b ^ M b k = suffixR b a₀ k) {j : ℕ} (hj : j < M b k) :
    digit b j (n + shiftH b a₀ k i) ≠ a₀ := by
  have hdecomp : n + shiftH b a₀ k i =
      b ^ M b k * (n / b ^ M b k) + (suffixR b a₀ k + shiftH b a₀ k i) := by
    have := Nat.div_add_mod n (b ^ M b k)
    omega
  rw [hdecomp, suffixR_add_shiftH_eq hb hk i,
    base_poly_digit (by omega) (fun l _ => (combinedDigit_props hb i l).1) hj]
  exact (combinedDigit_props hb i j).2

/-- Upper digits (`j ≥ M`) of `n + h_i` are identical to those of `n / b ^ M`. -/
theorem upper_digits_eq {b a₀ k : ℕ} (hb : 3 ≤ b) (hk : 1 ≤ k) (i : Fin k)
    {n : ℕ} (hn : n % b ^ M b k = suffixR b a₀ k) {j : ℕ} (hj : M b k ≤ j) :
    digit b j (n + shiftH b a₀ k i) = digit b (j - M b k) (n / b ^ M b k) := by
  unfold digit
  have hpow : b ^ j = b ^ M b k * b ^ (j - M b k) := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  rw [hpow, ← Nat.div_div_eq_div_mul, ((carry_free_no_carry hb hk i).2 n hn).1]

private lemma mem_digits_iff_exists_digit {b : ℕ} (hb : 2 ≤ b) (d : ℕ) :
    ∀ x : ℕ, d ∈ Nat.digits b x ↔ ∃ j : ℕ, 0 < x / b ^ j ∧ digit b j x = d := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hxpos : 0 < x := Nat.pos_of_ne_zero hx
      rw [Nat.digits_def' (by omega) hxpos, List.mem_cons, ih (x / b) (Nat.div_lt_self hxpos (by omega))]
      constructor
      · rintro (rfl | ⟨j, hjpos, hjdig⟩)
        · exact ⟨0, by simpa using hxpos, by simp [digit]⟩
        · refine ⟨j + 1, ?_, ?_⟩
          · rwa [pow_succ', ← Nat.div_div_eq_div_mul]
          · unfold digit at hjdig ⊢
            rwa [pow_succ', ← Nat.div_div_eq_div_mul]
      · rintro ⟨j, hjpos, hjdig⟩
        cases j with
        | zero =>
          left; simpa [digit] using hjdig.symm
        | succ j =>
          right
          refine ⟨j, ?_, ?_⟩
          · rwa [pow_succ', ← Nat.div_div_eq_div_mul] at hjpos
          · unfold digit at hjdig ⊢
            rwa [pow_succ', ← Nat.div_div_eq_div_mul] at hjdig

/-- **Target 2b (Exact `Nat.digits` closure)**: if `n ≡ r (mod b ^ M)` and `a₀ ∉ Nat.digits b (n / b ^ M)`,
then `a₀ ∉ Nat.digits b (n + h_i)` (including all internal zeros when `a₀ = 0`). -/
theorem digits_closure {b a₀ k : ℕ} (hb : 3 ≤ b) (hk : 1 ≤ k) (i : Fin k)
    {n : ℕ} (hn : n % b ^ M b k = suffixR b a₀ k)
    (hm : a₀ ∉ Nat.digits b (n / b ^ M b k)) :
    a₀ ∉ Nat.digits b (n + shiftH b a₀ k i) := by
  intro hmem
  obtain ⟨j, hjpos, hjdig⟩ := (mem_digits_iff_exists_digit (by omega) a₀ _).1 hmem
  by_cases hjM : j < M b k
  · exact bottom_digits_avoid hb hk i hn hjM hjdig
  · push Not at hjM
    rw [upper_digits_eq hb hk i hn hjM] at hjdig
    have hm_pos : 0 < (n / b ^ M b k) / b ^ (j - M b k) := by
      have hpow : b ^ j = b ^ M b k * b ^ (j - M b k) := by
        rw [← pow_add, Nat.add_sub_of_le hjM]
      rwa [hpow, ← Nat.div_div_eq_div_mul, ((carry_free_no_carry hb hk i).2 n hn).1] at hjpos
    exact hm ((mem_digits_iff_exists_digit (by omega) a₀ _).2 ⟨j - M b k, hm_pos, hjdig⟩)

/-- **Target 3a**: `gcd(r + h_i, b) = 1`. -/
theorem coprime_r_add_h {b a₀ k : ℕ} (hb : 3 ≤ b) (hk : 1 ≤ k) (i : Fin k) :
    Nat.Coprime (suffixR b a₀ k + shiftH b a₀ k i) b := by
  have hmod : (suffixR b a₀ k + shiftH b a₀ k i) % b = r0 b a₀ % b := by
    have h0 := base_poly_digit (b := b) (by omega) (M := M b k) (c := combinedDigit b a₀ k i)
      (fun l _ => (combinedDigit_props hb i l).1) (m := 0) (j := 0) (by have := M_ge_two (b := b) hk; omega)
    unfold digit at h0
    simp only [mul_zero, zero_add, pow_zero, Nat.div_one] at h0
    have h0_eq : combinedDigit b a₀ k i 0 = r0 b a₀ := rfl
    rw [h0_eq] at h0
    rw [suffixR_add_shiftH_eq hb hk i, h0, Nat.mod_eq_of_lt (r0_props hb).2.1]
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm]
  exact (r0_props hb).2.2.2.gcd_eq_one

/-- **Target 3b**: `gcd(n + h_i, b) = 1` for every `n ≡ r (mod b ^ M)`. -/
theorem coprime_n_add_h {b a₀ k : ℕ} (hb : 3 ≤ b) (hk : 1 ≤ k) (i : Fin k)
    {n : ℕ} (hn : n % b ^ M b k = suffixR b a₀ k) :
    Nat.Coprime (n + shiftH b a₀ k i) b := by
  have hdecomp : n + shiftH b a₀ k i =
      (suffixR b a₀ k + shiftH b a₀ k i) + b ^ M b k * (n / b ^ M b k) := by
    have := Nat.div_add_mod n (b ^ M b k); omega
  have hb_dvd : b ∣ b ^ M b k * (n / b ^ M b k) :=
    dvd_mul_of_dvd_left (dvd_pow_self b (by have := M_ge_two (b := b) hk; omega)) _
  rcases hb_dvd with ⟨q, hq⟩
  rw [hdecomp, hq]
  exact (Nat.coprime_add_mul_left_left _ _ _).2 (coprime_r_add_h hb hk i)

/-- **Strict monotonicity (distinctness) of `h`**: `h_0 < h_1 < … < h_{k-1}`. -/
theorem h_strictMono {b a₀ k : ℕ} (hb : 3 ≤ b) : StrictMono (shiftH b a₀ k) := by
  have hstep : ∀ i : Fin k, shiftH b a₀ k i =
      b ^ ((i : ℕ) * L b k) * ∑ t ∈ Finset.range (P b k), delta a₀ * b ^ ((1 + t) * L b k) := by
    intro i
    unfold shiftH
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hexp : ((i : ℕ) + 1 + t) * L b k = (i : ℕ) * L b k + (1 + t) * L b k := by ring
    rw [hexp, pow_add]; ring
  have hbase_pos : 0 < ∑ t ∈ Finset.range (P b k), delta a₀ * b ^ ((1 + t) * L b k) := by
    have h0 : 0 ∈ Finset.range (P b k) := Finset.mem_range.2 (P_pos b k)
    have hterm : 0 < delta a₀ * b ^ ((1 + 0) * L b k) :=
      Nat.mul_pos (d1_d2_props (a₀ := a₀) hb).2.2.2.2.1 (Nat.pow_pos (by omega))
    exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun t => delta a₀ * b ^ ((1 + t) * L b k)) (fun _ _ => Nat.zero_le _) h0)
  intro i₁ i₂ hlt
  rw [hstep i₁, hstep i₂]
  apply Nat.mul_lt_mul_of_pos_right _ hbase_pos
  exact Nat.pow_lt_pow_right (by omega) (Nat.mul_lt_mul_of_pos_right hlt (L_pos b k))

/-- **Target 4 (Admissibility of `{h_0, …, h_{k-1}}`)**: for every prime `p`,
the shifts `h_i` miss at least one residue class modulo `p` (covering `p ∣ b`,
`p ≤ k ∧ ¬ p ∣ b`, and `p > k`). -/
theorem h_admissible {b a₀ k : ℕ} (_hb : 3 ≤ b) : IsAdmissible (shiftH b a₀ k) := by
  intro p hp
  by_cases hpb : p ∣ b
  · -- Case 1: `p ∣ b` ⇒ every `h_i ≡ 0 (mod p)`, so residue class `1` is missed
    refine ⟨1, hp.one_lt, fun i => ?_⟩
    have hdvd : p ∣ shiftH b a₀ k i := by
      unfold shiftH
      refine Finset.dvd_sum fun t _ => ?_
      have hexp_pos : 0 < ((i : ℕ) + 1 + t) * L b k := Nat.mul_pos (by omega) (L_pos b k)
      exact dvd_mul_of_dvd_right (dvd_pow hpb hexp_pos.ne') _
    rw [Nat.mod_eq_zero_of_dvd hdvd]
    omega
  · by_cases hpk : p ≤ k
    · -- Case 2: `p ≤ k` and `¬ p ∣ b` ⇒ `p ∣ P`, `b^L ≡ 1 (mod p)`, `h_i ≡ P * Δ ≡ 0 (mod p)`
      refine ⟨1, hp.one_lt, fun i => ?_⟩
      have hpP : p ∣ P b k := dvd_P_of_prime hp hpk hpb
      have heuler : b ^ L b k ≡ 1 [MOD P b k] :=
        Nat.ModEq.pow_totient (P_coprime_b b k)
      have hbL_mod : b ^ L b k ≡ 1 [MOD p] := heuler.of_dvd hpP
      have hterm_mod : ∀ t : ℕ, delta a₀ * b ^ (((i : ℕ) + 1 + t) * L b k) ≡ delta a₀ [MOD p] := by
        intro t
        have hpow : b ^ (((i : ℕ) + 1 + t) * L b k) ≡ 1 [MOD p] := by
          rw [mul_comm, pow_mul]
          simpa using hbL_mod.pow ((i : ℕ) + 1 + t)
        simpa using hpow.mul_left (delta a₀)
      have hsum_mod : shiftH b a₀ k i ≡ ∑ _t ∈ Finset.range (P b k), delta a₀ [MOD p] := by
        unfold shiftH
        exact Nat.ModEq.sum fun t _ => hterm_mod t
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum_mod
      have hzero : P b k * delta a₀ ≡ 0 [MOD p] :=
        Nat.modEq_zero_iff_dvd.2 (dvd_mul_of_dvd_left hpP _)
      have hhi0 : shiftH b a₀ k i ≡ 0 [MOD p] := hsum_mod.trans hzero
      have hmod0 : shiftH b a₀ k i % p = 0 := by simpa [Nat.ModEq] using hhi0
      omega
    · -- Case 3: `p > k` ⇒ image of `Fin k` in `range p` has card ≤ k < p, so some `a < p` is missed
      push Not at hpk
      set img : Finset ℕ := Finset.univ.image (fun i : Fin k => shiftH b a₀ k i % p)
      have hsub : img ⊆ Finset.range p := by
        intro x hx
        rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
        exact Finset.mem_range.2 (Nat.mod_lt _ hp.pos)
      have hcard_lt : img.card < (Finset.range p).card := by
        calc img.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
          _ = k := Fintype.card_fin k
          _ < p := hpk
          _ = (Finset.range p).card := (Finset.card_range p).symm
      obtain ⟨a, ha_range, ha_nmem⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      refine ⟨a, Finset.mem_range.1 ha_range, fun i heq => ha_nmem ?_⟩
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, heq⟩

/-- **Lemma A (Carry-Free Admissible Tuple, complete existential statement)**:
For every `b ≥ 3`, `a₀ < b`, and `k ≥ 1`, there exist `M ≥ 2`, `r < b ^ M`, and a strictly
increasing admissible `k`-tuple `h : Fin k → ℕ` satisfying carry-freeness, bottom-`M` digit
avoidance (including internal zeros when `a₀ = 0`), `Nat.digits` closure, and coprimality to `b`. -/
theorem lemmaA_carry_free_admissible_tuple {b a₀ k : ℕ} (hb : 3 ≤ b) (_ha₀ : a₀ < b) (hk : 1 ≤ k) :
    ∃ (M_val r_val : ℕ) (h_val : Fin k → ℕ),
      2 ≤ M_val ∧
      r_val < b ^ M_val ∧
      StrictMono h_val ∧
      IsAdmissible h_val ∧
      (∀ i : Fin k, r_val + h_val i < b ^ M_val) ∧
      (∀ i : Fin k, Nat.Coprime (r_val + h_val i) b) ∧
      (∀ i : Fin k, ∀ n : ℕ, n % b ^ M_val = r_val →
        (n + h_val i) / b ^ M_val = n / b ^ M_val ∧
        (n + h_val i) % b ^ M_val = r_val + h_val i ∧
        (∀ j < M_val, digit b j (n + h_val i) ≠ a₀) ∧
        Nat.Coprime (n + h_val i) b ∧
        (a₀ ∉ Nat.digits b (n / b ^ M_val) → a₀ ∉ Nat.digits b (n + h_val i))) := by
  refine ⟨M b k, suffixR b a₀ k, shiftH b a₀ k, M_ge_two hk, ?_, h_strictMono hb, h_admissible hb,
    fun i => (carry_free_no_carry hb hk i).1,
    fun i => coprime_r_add_h hb hk i,
    fun i n hn => ?_⟩
  · have hlt := (carry_free_no_carry (a₀ := a₀) hb hk ⟨0, hk⟩).1
    omega
  · obtain ⟨hdiv, hmod⟩ := (carry_free_no_carry hb hk i).2 n hn
    exact ⟨hdiv, hmod, fun j hj => bottom_digits_avoid hb hk i hn hj,
      coprime_n_add_h hb hk i hn, fun hm => digits_closure hb hk i hn hm⟩

/-! ## Axiom Audit -/

#print axioms carry_free_no_carry
#print axioms bottom_digits_avoid
#print axioms upper_digits_eq
#print axioms digits_closure
#print axioms coprime_r_add_h
#print axioms coprime_n_add_h
#print axioms h_strictMono
#print axioms h_admissible
#print axioms lemmaA_carry_free_admissible_tuple

end DigitSums.S006CarryFree
