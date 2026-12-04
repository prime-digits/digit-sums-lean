import DigitSums.PaperIIbParityPairs
import DigitSums.Obstructions
import DigitSums.Base3
import DigitSums.Shells

/-!
# D4: base-`q` carries, exceptional families, and the parity corollary

Paper: `papers/D4-goldbach-almost-all/goldbach_almost_all.tex` (D4).

Base `q` (Section 7):
* `sq q n` is the base-`q` digit sum (`Nat.digits`); `qcarry q a b j = ⌊(a mod q^j + b mod q^j)/q^j⌋`
  is the carry into position `j` of the addition `a + b` in base `q`, and `qkappa q a b` is the
  number of carries. `qcarry_digit` shows that these carries satisfy the paper's recursion
  `δ_j(a) + δ_j(b) + c_j = δ_j(a+b) + q c_{j+1}` (with `c_0 = 0`, `qcarry_zero`), so `qkappa` is
  the paper's `κ_q`.
* `lem_e20_freq_a`, `lem_e20_freq_a_cong`, `lem_e20_freq_b`, `lem_e20_freq_b_sum`,
  `lem_e20_freq_c`, `lem_e20_freq_d`, `lem_e20_freq_d_card`: Lemma `lem:e20-freq` (a)-(d)
  (Legendre's formula in base `q` from Mathlib gives (a)).
* `lem_e20_chain_step`: the transition entries of Lemma `lem:e20-chain` (one digit position);
  the product formula and (i)-(iii) are not formalized.
* `prop_e20_ninem`: Proposition `prop:e20-ninem` (`q = 3`, `n = 9^m - 1`).
* `prop_goldq_families_a`, `_b1`, `_b2`, `_b3`, `_c1`, `_c2`: Proposition `prop:goldq-families`,
  all six families, through `qkappa_eq` (exactly `K` carries when `q ∤ u₁u₂`,
  `u₁ + u₂ < q^{K+1}` and `(u₁ + u₂) mod q^j ≤ 1` for `1 ≤ j ≤ K`).

Section 5.2: `cor_paritypairs_dyadic` and `cor_paritypairs` (Corollary `cor:paritypairs`), from
`paritypairs` (P1, `PaperIIbParityPairs`) and the stated consequence of P6, taken as the
hypothesis `P6exc`. The pairs that are not pairs of primes are bounded elementarily
(`Wnp_le`, `Wnp_le_block`: weight at most `2 ⌊√m⌋ ⌊log₂ m⌋ (log m)²`), and the dyadic blocks are
summed with `dyadic_sum_bound`.
-/

namespace DigitSums
namespace D4Families
open Finset ArithmeticFunction

/-! ## Base-`q` digit sums and carries -/

/-- The base-`q` digit sum `s_q(n)`. -/
def sq (q n : ℕ) : ℕ := (Nat.digits q n).sum

/-- The carry into position `j` of the addition `a + b` in base `q`:
`⌊(a mod q^j + b mod q^j) / q^j⌋` (it is `0` or `1`, `qcarry_le_one`). -/
def qcarry (q a b j : ℕ) : ℕ := (a % q ^ j + b % q ^ j) / q ^ j

/-- The number of carries `κ_q` in the addition `a + b` in base `q` (the carries into the positions
`1, …, a + b + 1`; no carry occurs beyond, `qcarry_eq_zero_of_lt`). -/
def qkappa (q a b : ℕ) : ℕ := ∑ i ∈ range (a + b + 1), qcarry q a b (i + 1)

/-- The base-`q` digit at position `j`. -/
def qdig (q j x : ℕ) : ℕ := x / q ^ j % q

theorem sq_two (n : ℕ) : sq 2 n = s n := rfl
theorem sq_three (n : ℕ) : sq 3 n = s3 n := rfl

theorem qcarry_le_one {q : ℕ} (hq : 1 ≤ q) (a b j : ℕ) : qcarry q a b j ≤ 1 := by
  unfold qcarry
  have hQ : 0 < q ^ j := pow_pos (by omega) _
  have h1 := Nat.mod_lt a hQ
  have h2 := Nat.mod_lt b hQ
  have : (a % q ^ j + b % q ^ j) / q ^ j < 2 := by
    rw [Nat.div_lt_iff_lt_mul hQ]; omega
  omega

@[simp] theorem qcarry_zero (q a b : ℕ) : qcarry q a b 0 = 0 := by simp [qcarry, Nat.mod_one]

theorem qcarry_eq_zero_of_lt {q a b j : ℕ} (h : a + b < q ^ j) : qcarry q a b j = 0 := by
  unfold qcarry
  apply Nat.div_eq_of_lt
  calc a % q ^ j + b % q ^ j ≤ a + b := Nat.add_le_add (Nat.mod_le _ _) (Nat.mod_le _ _)
    _ < q ^ j := h

/-- `⌊(a+b)/Q⌋ = ⌊a/Q⌋ + ⌊b/Q⌋ + carry`. -/
theorem add_div_pow (q a b j : ℕ) (hq : 1 ≤ q) :
    (a + b) / q ^ j = a / q ^ j + b / q ^ j + qcarry q a b j := by
  have hQ : 0 < q ^ j := pow_pos (by omega) _
  unfold qcarry
  have ea := Nat.mod_add_div a (q ^ j)
  have eb := Nat.mod_add_div b (q ^ j)
  have : a + b = (a % q ^ j + b % q ^ j) + q ^ j * (a / q ^ j + b / q ^ j) := by
    rw [mul_add]; omega
  rw [this, Nat.add_mul_div_left _ _ hQ]
  ring

/-- The carries satisfy the paper's recursion: `δ_j(a) + δ_j(b) + c_j = δ_j(a+b) + q c_{j+1}`. -/
theorem qcarry_digit {q : ℕ} (hq : 1 ≤ q) (a b j : ℕ) :
    qdig q j a + qdig q j b + qcarry q a b j = qdig q j (a + b) + q * qcarry q a b (j + 1) := by
  have hQ : 0 < q ^ j := pow_pos (by omega) _
  have hq0 : 0 < q := by omega
  -- carries in terms of the quotients
  have h1 := add_div_pow q a b j hq
  have h2 := add_div_pow q a b (j + 1) hq
  unfold qdig
  set A := a / q ^ j
  set B := b / q ^ j
  set c := qcarry q a b j
  have eA : a / q ^ (j + 1) = A / q := by rw [pow_succ, Nat.div_div_eq_div_mul]
  have eB : b / q ^ (j + 1) = B / q := by rw [pow_succ, Nat.div_div_eq_div_mul]
  have eS : (a + b) / q ^ (j + 1) = (A + B + c) / q := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul, h1]
  rw [eA, eB, eS] at h2
  rw [h1]
  have k1 := Nat.mod_add_div A q
  have k2 := Nat.mod_add_div B q
  have k3 := Nat.mod_add_div (A + B + c) q
  -- `q * carry_{j+1} = q * ((A+B+c)/q - A/q - B/q)`
  have : q * qcarry q a b (j + 1) = q * ((A + B + c) / q) - q * (A / q) - q * (B / q) := by
    rw [h2]; rw [mul_add, mul_add]; omega
  rw [this]
  have hle : q * (A / q) + q * (B / q) ≤ q * ((A + B + c) / q) := by
    rw [← mul_add]; apply Nat.mul_le_mul_left
    apply (Nat.le_div_iff_mul_le hq0).2
    have := Nat.div_mul_le_self A q
    have := Nat.div_mul_le_self B q
    rw [add_mul]; omega
  omega

/-- Legendre's formula in base `q`, over any range covering the digits. -/
theorem legendre_q {q : ℕ} (hq : 2 ≤ q) {n N : ℕ} (hN : n + 1 ≤ N) :
    (q - 1) * ∑ i ∈ range N, n / q ^ (i + 1) = n - sq q n := by
  have h := Nat.sub_one_mul_sum_log_div_pow_eq_sub_sum_digits (p := q) n
  unfold sq
  rw [← h]
  congr 1
  symm
  apply Finset.sum_subset
  · intro i hi
    simp only [mem_range] at hi ⊢
    have : Nat.log q n ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact (Nat.log_lt_self q hn.ne').le
    omega
  · intro i _ hi
    simp only [mem_range, not_lt] at hi
    apply Nat.div_eq_of_lt
    calc n < q ^ (Nat.log q n).succ := Nat.lt_pow_succ_log_self (by omega) n
      _ ≤ q ^ (i + 1) := Nat.pow_le_pow_right (by omega) (by omega)

theorem sq_le (q n : ℕ) : sq q n ≤ n := Nat.digit_sum_le q n

/-- **Lemma `lem:e20-freq` (a), base form**: `s_q(a) + s_q(b) = s_q(a+b) + (q-1) κ_q(a, b)`. -/
theorem sq_add (q : ℕ) (hq : 2 ≤ q) (a b : ℕ) :
    sq q a + sq q b = sq q (a + b) + (q - 1) * qkappa q a b := by
  set N := a + b + 1
  have hS : ∑ i ∈ range N, (a + b) / q ^ (i + 1) =
      ∑ i ∈ range N, a / q ^ (i + 1) + ∑ i ∈ range N, b / q ^ (i + 1) + qkappa q a b := by
    unfold qkappa
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl (fun i _ => add_div_pow q a b (i + 1) (by omega))
  have la := legendre_q hq (n := a) (N := N) (by omega)
  have lb := legendre_q hq (n := b) (N := N) (by omega)
  have lab := legendre_q hq (n := a + b) (N := N) (by omega)
  rw [hS, mul_add, mul_add] at lab
  have := sq_le q a
  have := sq_le q b
  have := sq_le q (a + b)
  omega

/-! ## Lemma `lem:e20-freq` -/

/-- `D_n(u) = s_q(u) - s_q(n - u)`. -/
def Dq (q n u : ℕ) : ℤ := (sq q u : ℤ) - sq q (n - u)

/-- **Lemma `lem:e20-freq` (a)**, first statement. Paper: D4 §7.1, Lemma \ref{lem:e20-freq}
(label `lem:e20-freq`): for `0 ≤ u ≤ n`, `s_q(u) + s_q(n-u) = s_q(n) + (q-1) κ_q(n,u)`, where
`κ_q(n,u)` is the number of carries in the addition of `u` and `n - u` (Lean: `qkappa q u (n-u)`).
Stated for every `q ≥ 2` (the paper's `n ≥ 2` is not needed). -/
theorem lem_e20_freq_a {q : ℕ} (hq : 2 ≤ q) {n u : ℕ} (hu : u ≤ n) :
    sq q u + sq q (n - u) = sq q n + (q - 1) * qkappa q u (n - u) := by
  have := sq_add q hq u (n - u)
  rwa [Nat.add_sub_cancel' hu] at this

/-- `s_q(x) ≡ x (mod q - 1)`. -/
theorem sq_modEq {q : ℕ} (hq : 2 ≤ q) (x : ℕ) : sq q x ≡ x [MOD q - 1] := by
  rcases Nat.lt_or_ge q 3 with h | h
  · have : q - 1 = 1 := by omega
    rw [this]; exact Nat.modEq_one
  · exact (Nat.modEq_digits_sum (q - 1) q (by
      rw [Nat.mod_eq_sub_mod (by omega), show q - (q - 1) = 1 by omega]
      exact Nat.mod_eq_of_lt (by omega)) x).symm

theorem sq_intModEq {q : ℕ} (hq : 2 ≤ q) (x : ℕ) : ((q : ℤ) - 1) ∣ (sq q x : ℤ) - x := by
  have h := (Nat.modEq_iff_dvd' (sq_le q x)).1 (sq_modEq hq x)
  have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by push_cast [show 1 ≤ q by omega]; ring
  rw [← hq1]
  have := Int.natCast_dvd_natCast.2 h
  rw [Nat.cast_sub (sq_le q x)] at this
  rw [show (sq q x : ℤ) - x = -((x : ℤ) - sq q x) by ring]
  exact (dvd_neg).2 this

/-- **Lemma `lem:e20-freq` (a)**, second statement: `D_n(u) ≡ 2u - n (mod q - 1)`. -/
theorem lem_e20_freq_a_cong {q : ℕ} (hq : 2 ≤ q) {n u : ℕ} (hu : u ≤ n) :
    ((q : ℤ) - 1) ∣ Dq q n u - (2 * u - n) := by
  have h1 := sq_intModEq hq u
  have h2 := sq_intModEq hq (n - u)
  rw [Nat.cast_sub hu] at h2
  have : Dq q n u - (2 * u - n) = ((sq q u : ℤ) - u) - ((sq q (n - u) : ℤ) - (n - u)) := by
    unfold Dq; ring
  rw [this]
  exact dvd_sub h1 h2

/-! ### `e(x)` at integers and the frequencies -/

theorem ee_int (k : ℤ) : ee (k : ℝ) = 1 := by
  unfold ee
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

theorem ee_add_int (x : ℝ) (k : ℤ) : ee (x + k) = ee x := by
  rw [ee_add, ee_int, mul_one]

theorem ee_nat_mul (n : ℕ) (x : ℝ) : ee (n * x) = ee x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, ee_add, ih, pow_succ]

/-- **Lemma `lem:e20-freq` (b)**, first statement. Paper: D4 §7.1, Lemma \ref{lem:e20-freq}
(label `lem:e20-freq`): for every integer `j`, `e(j D_n(u)/(q-1)) = e(j(2u-n)/(q-1))`. -/
theorem lem_e20_freq_b {q : ℕ} (hq : 2 ≤ q) {n u : ℕ} (hu : u ≤ n) (j : ℤ) :
    ee (j * (Dq q n u : ℝ) / ((q : ℝ) - 1)) = ee (j * (2 * (u : ℝ) - n) / ((q : ℝ) - 1)) := by
  obtain ⟨k, hk⟩ := lem_e20_freq_a_cong hq hu
  have hq1 : ((q : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hkR : (Dq q n u : ℝ) = 2 * (u : ℝ) - n + ((q : ℝ) - 1) * k := by
    have : (Dq q n u : ℝ) = ((Dq q n u - (2 * u - n) : ℤ) : ℝ) + ((2 * u - n : ℤ) : ℝ) := by
      push_cast; ring
    rw [this, hk]; push_cast; ring
  rw [hkR, show (j : ℝ) * (2 * (u : ℝ) - n + ((q : ℝ) - 1) * k) / ((q : ℝ) - 1) =
      j * (2 * (u : ℝ) - n) / ((q : ℝ) - 1) + ((j * k : ℤ) : ℝ) by
    push_cast; field_simp]
  exact ee_add_int _ _

/-- **Lemma `lem:e20-freq` (b)**, second statement:
`∑_{j=0}^{q-2} e(j D_n(u)/(q-1)) = (q-1) · 1[2u ≡ n (mod q-1)]`. -/
theorem lem_e20_freq_b_sum {q : ℕ} (hq : 2 ≤ q) {n u : ℕ} (hu : u ≤ n) :
    ∑ j ∈ range (q - 1), ee ((j : ℝ) * (Dq q n u : ℝ) / ((q : ℝ) - 1)) =
      ((q : ℂ) - 1) * (if ((q : ℤ) - 1) ∣ (2 * (u : ℤ) - n) then 1 else 0) := by
  have hq1 : ((q : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  set ζ := ee ((2 * (u : ℝ) - n) / ((q : ℝ) - 1))
  have hterm : ∀ j : ℕ, ee ((j : ℝ) * (Dq q n u : ℝ) / ((q : ℝ) - 1)) = ζ ^ j := by
    intro j
    have := lem_e20_freq_b hq hu (j : ℤ)
    push_cast at this
    rw [this, ← ee_nat_mul]; congr 1; ring
  rw [sum_congr rfl (fun j _ => hterm j)]
  have hcastq : ((q - 1 : ℕ) : ℂ) = (q : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q)]; simp
  split_ifs with hd
  · obtain ⟨k, hk⟩ := hd
    have : ζ = 1 := by
      rw [ee_eq_one_iff]; refine ⟨k, ?_⟩
      have : (2 * (u : ℝ) - n) = ((q : ℝ) - 1) * k := by exact_mod_cast hk
      rw [this]; field_simp
    rw [this]; simp [hcastq]
  · have hζ1 : ζ ≠ 1 := by
      intro h
      obtain ⟨k, hk⟩ := (ee_eq_one_iff _).1 h
      apply hd
      refine ⟨k, ?_⟩
      have : (2 * (u : ℝ) - n) = ((q : ℝ) - 1) * k := by
        field_simp at hk; linarith
      exact_mod_cast this
    have hζq : ζ ^ (q - 1) = 1 := by
      rw [← ee_nat_mul, ee_eq_one_iff]
      refine ⟨2 * u - n, ?_⟩
      rw [Nat.cast_sub (by omega : 1 ≤ q)]; push_cast; field_simp
    rw [geom_sum_eq hζ1, hζq]; simp

/-- **Lemma `lem:e20-freq` (c)**. Paper: D4 §7.1, Lemma \ref{lem:e20-freq} (label `lem:e20-freq`):
for `α = (2j+1)/(2(q-1))` with `j ∈ ℤ`,
`e(α D_n(u)) = e(α s_q(n)) (-1)^{κ_q(n,u)} e(-(2j+1)(n-u)/(q-1))`. -/
theorem lem_e20_freq_c {q : ℕ} (hq : 2 ≤ q) {n u : ℕ} (hu : u ≤ n) (j : ℤ) :
    ee ((2 * j + 1) / (2 * ((q : ℝ) - 1)) * (Dq q n u : ℝ)) =
      ee ((2 * j + 1) / (2 * ((q : ℝ) - 1)) * (sq q n : ℝ)) * (-1) ^ (qkappa q u (n - u)) *
        ee (-((2 * j + 1) * ((n : ℝ) - u)) / ((q : ℝ) - 1)) := by
  have hq1 : ((q : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  set κ := qkappa q u (n - u)
  have ha := lem_e20_freq_a hq hu
  have haR : (sq q u : ℝ) + sq q (n - u) = sq q n + ((q : ℝ) - 1) * κ := by
    have : ((sq q u + sq q (n - u) : ℕ) : ℝ) = ((sq q n + (q - 1) * κ : ℕ) : ℝ) := by rw [ha]
    push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at this
    linarith
  obtain ⟨t, ht⟩ := sq_intModEq hq (n - u)
  have htR : (sq q (n - u) : ℝ) = ((n : ℝ) - u) + ((q : ℝ) - 1) * t := by
    have : ((sq q (n - u) : ℤ) : ℝ) - (((n - u : ℕ) : ℤ) : ℝ) = (((q : ℤ) - 1) * t : ℤ) := by
      rw [← ht]; push_cast; ring
    push_cast [Nat.cast_sub hu] at this
    linarith
  have hD : (Dq q n u : ℝ) = sq q n + ((q : ℝ) - 1) * κ - 2 * sq q (n - u) := by
    unfold Dq; push_cast; linarith
  have key : (2 * j + 1) / (2 * ((q : ℝ) - 1)) * (Dq q n u : ℝ) =
      ((2 * j + 1) / (2 * ((q : ℝ) - 1)) * (sq q n : ℝ) + κ * (1 / 2) +
        (-((2 * j + 1) * ((n : ℝ) - u)) / ((q : ℝ) - 1))) + ((j * κ - (2 * j + 1) * t : ℤ) : ℝ) := by
    rw [hD, htR]; push_cast; field_simp; ring
  rw [key, ee_add_int, ee_add, ee_add, ee_nat_mul, ee_half]

/-- `N_q(n)`: the number of residues `a` modulo `q - 1` with `2a ≡ n (mod q - 1)` that are prime
to `q - 1`. -/
def Nq (q n : ℕ) : ℕ :=
  ((range (q - 1)).filter (fun a => (2 * a) % (q - 1) = n % (q - 1) ∧ Nat.Coprime a (q - 1))).card

/-- **Lemma `lem:e20-freq` (d)**, first statement. Paper: D4 §7.1, Lemma \ref{lem:e20-freq}
(label `lem:e20-freq`): if `D_n(p) = 0` for a prime `p ∤ q - 1` (and `p ≤ n`), then `N_q(n) ≥ 1`. -/
theorem lem_e20_freq_d {q : ℕ} (hq : 2 ≤ q) {n p : ℕ} (hpn : p ≤ n) (hp : p.Prime)
    (hpq : ¬ p ∣ q - 1) (hD : Dq q n p = 0) : 1 ≤ Nq q n := by
  have hc := lem_e20_freq_a_cong hq hpn
  rw [hD, zero_sub] at hc
  have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by push_cast [show 1 ≤ q by omega]; ring
  have hmod : (2 * p) % (q - 1) = n % (q - 1) := by
    have : ((q - 1 : ℕ) : ℤ) ∣ (2 * p : ℕ) - (n : ℤ) := by
      rw [hq1]; push_cast; exact (dvd_neg).1 (by simpa [neg_sub] using hc)
    have h2 : ((2 * p % (q - 1) : ℕ) : ℤ) = ((n % (q - 1) : ℕ) : ℤ) := by
      push_cast; exact ((Int.modEq_iff_dvd).2 this).symm
    exact_mod_cast h2
  apply Finset.card_pos.2
  refine ⟨p % (q - 1), ?_⟩
  rw [mem_filter, mem_range]
  refine ⟨Nat.mod_lt _ (by omega), ?_, ?_⟩
  · rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hmod]
  · rw [Nat.Coprime, ← Nat.gcd_rec]
    exact (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 hpq))

/-- **Lemma `lem:e20-freq` (d)**, second statement: if `N_q(n) = 0`, the number of primes `p < n`
with `s_q(p) = s_q(n - p)` is at most the number of distinct prime factors of `q - 1`. -/
theorem lem_e20_freq_d_card {q : ℕ} (hq : 2 ≤ q) {n : ℕ} (hN : Nq q n = 0) :
    ((range n).filter (fun p => p.Prime ∧ sq q p = sq q (n - p))).card ≤
      (q - 1).primeFactors.card := by
  apply Finset.card_le_card
  intro p hp
  rw [mem_filter, mem_range] at hp
  rw [Nat.mem_primeFactors]
  refine ⟨hp.2.1, ?_, by omega⟩
  by_contra hdvd
  have := lem_e20_freq_d hq hp.1.le hp.2.1 hdvd (by unfold Dq; rw [hp.2.2]; ring)
  omega

/-! ## Exceptional families -/

theorem sq_add_mul {q r t : ℕ} (hq : 2 ≤ q) (hr : r < q) : sq q (r + q * t) = r + sq q t := by
  unfold sq
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · rcases Nat.eq_zero_or_pos t with rfl | ht0
    · simp
    · rw [Nat.digits_add q (by omega) 0 t (by omega) (Or.inr ht0.ne')]; simp
  · rw [Nat.digits_add q (by omega) r t hr (Or.inl hr0.ne')]; simp

theorem sq_add_pow_mul {q : ℕ} (hq : 2 ≤ q) :
    ∀ {L r t : ℕ}, r < q ^ L → sq q (r + q ^ L * t) = sq q r + sq q t := by
  intro L
  induction L with
  | zero => intro r t hr; simp at hr; subst hr; simp [sq]
  | succ L ih =>
    intro r t hr
    have hq0 : 0 < q := by omega
    have h1 : r + q ^ (L + 1) * t = r % q + q * (r / q + q ^ L * t) := by
      rw [pow_succ]; have := Nat.mod_add_div r q
      rw [mul_add, ← mul_assoc, mul_comm q (q ^ L)]; omega
    have h2 : r = r % q + q * (r / q) := (Nat.mod_add_div r q).symm
    have hr3 : r / q < q ^ L := by
      rw [pow_succ] at hr; exact (Nat.div_lt_iff_lt_mul hq0).2 hr
    rw [h1, sq_add_mul hq (Nat.mod_lt _ hq0), ih hr3]
    conv_rhs => rw [h2, sq_add_mul hq (Nat.mod_lt _ hq0)]
    ring

/-- `s_q(d · q^K) = s_q(d)`. -/
theorem sq_pow_mul {q : ℕ} (hq : 2 ≤ q) (K d : ℕ) : sq q (q ^ K * d) = sq q d := by
  have := sq_add_pow_mul hq (L := K) (r := 0) (t := d) (pow_pos (by omega) _)
  simpa [sq] using this

/-- The carry count of a split `a + b` with `q ∤ a`, `q ∤ b`, when `a + b < q^{K+1}` and
`(a + b) mod q^j ≤ 1` for `1 ≤ j ≤ K`: there are exactly `K` carries. -/
theorem qkappa_eq {q K a b : ℕ} (hq : 2 ≤ q) (ha : ¬ q ∣ a) (hb : ¬ q ∣ b)
    (hlt : a + b < q ^ (K + 1)) (hmod : ∀ j, 1 ≤ j → j ≤ K → (a + b) % q ^ j ≤ 1) :
    qkappa q a b = K := by
  have hone : ∀ j, 1 ≤ j → j ≤ K → qcarry q a b j = 1 := by
    intro j hj1 hjK
    have hQ : 0 < q ^ j := pow_pos (by omega) _
    have hdvd : q ∣ q ^ j := dvd_pow_self q (by omega)
    have hx : a % q ^ j ≠ 0 := fun h => ha (dvd_trans hdvd (Nat.dvd_of_mod_eq_zero h))
    have hy : b % q ^ j ≠ 0 := fun h => hb (dvd_trans hdvd (Nat.dvd_of_mod_eq_zero h))
    have hxl := Nat.mod_lt a hQ
    have hyl := Nat.mod_lt b hQ
    have hm := hmod j hj1 hjK
    rw [Nat.add_mod] at hm
    have hx' := Nat.pos_of_ne_zero hx
    have hy' := Nat.pos_of_ne_zero hy
    have hge : q ^ j ≤ a % q ^ j + b % q ^ j := by
      by_contra h
      rw [Nat.mod_eq_of_lt (show a % q ^ j + b % q ^ j < q ^ j by omega)] at hm
      omega
    have := qcarry_le_one (by omega : 1 ≤ q) a b j
    have : 1 ≤ qcarry q a b j := by
      unfold qcarry; exact (Nat.le_div_iff_mul_le hQ).2 (by omega)
    omega
  have hzero : ∀ j, K + 1 ≤ j → qcarry q a b j = 0 := fun j hj =>
    qcarry_eq_zero_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hj))
  have hKle : K ≤ a + b + 1 := by
    rcases Nat.eq_zero_or_pos K with h | h
    · omega
    · have h1 := hone K h le_rfl
      unfold qcarry at h1
      have hQ : 0 < q ^ K := pow_pos (by omega) _
      have : q ^ K ≤ a % q ^ K + b % q ^ K := by
        by_contra hc; rw [Nat.div_eq_of_lt (by omega)] at h1; omega
      have := Nat.mod_le a (q ^ K)
      have := Nat.mod_le b (q ^ K)
      have := Nat.lt_pow_self (by omega : 1 < q) (n := K)
      omega
  unfold qkappa
  rw [← Finset.sum_range_add_sum_Ico _ hKle]
  rw [sum_congr rfl (fun i hi => hone (i + 1) (by omega) (by simp at hi; omega)),
    sum_congr rfl (fun i hi => hzero (i + 1) (by simp at hi; omega))]
  simp

/-- `N_3(n) = 1` for even `n`. -/
theorem Nq_three_even {n : ℕ} (hn : n % 2 = 0) : Nq 3 n = 1 := by
  unfold Nq; rw [show 3 - 1 = 2 from rfl, hn]; decide

/-- **Proposition `prop:e20-ninem`**. Paper: D4 §7.4, Proposition \ref{prop:e20-ninem}
(label `prop:e20-ninem`): for `q = 3`, `m ≥ 2` and `n = 9^m - 1`, `N_3(n) = 1`, and no prime
`p < n` satisfies `s_3(p) = s_3(n - p)`. Fully covered. -/
theorem prop_e20_ninem {m : ℕ} (hm : 2 ≤ m) :
    Nq 3 (9 ^ m - 1) = 1 ∧ ∀ p, p < 9 ^ m - 1 → p.Prime → sq 3 p ≠ sq 3 (9 ^ m - 1 - p) := by
  have h9 : 9 ^ m = 3 ^ (2 * m) := by rw [pow_mul]; norm_num
  have hpos : 0 < 9 ^ m := by positivity
  refine ⟨Nq_three_even ?_, ?_⟩
  · have : 9 ^ m % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    omega
  · intro p hp hprime heq
    have hc := s3_complement (L := 2 * m) (m := p) (by rw [← h9]; omega)
    rw [← h9] at hc
    rw [sq_three, sq_three] at heq
    have hs : s3 p = 2 * m := by omega
    have hpar := sq_modEq (by norm_num : 2 ≤ 3) p
    rw [sq_three, hs, show 3 - 1 = 2 from rfl] at hpar
    have hpe : p % 2 = 0 := by unfold Nat.ModEq at hpar; omega
    have hp2 : p = 2 := (hprime.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero hpe)).resolve_left
      (by norm_num) |>.symm
    subst hp2
    have : s3 2 = 2 := by decide
    omega

/-- **Proposition `prop:goldq-families` (a)**. Paper: D4 §7.5, Proposition
\ref{prop:goldq-families} (label `prop:goldq-families`): for `q = 2` and `m = 4^j`, `j ≥ 2`,
`N_2(m) = 1` and `m` is not `p₁ + p₂` with `s_2(p₁) = s_2(p₂)` (from `Obstructions`). -/
theorem prop_goldq_families_a {j : ℕ} (hj : 2 ≤ j) :
    Nq 2 (4 ^ j) = 1 ∧ ∀ p₁ p₂, p₁.Prime → p₂.Prime → p₁ + p₂ = 4 ^ j → sq 2 p₁ ≠ sq 2 p₂ := by
  refine ⟨?_, fun p₁ p₂ h1 h2 h => four_pow_not_sum_two_primes_equal_s hj h1 h2 h⟩
  unfold Nq; rw [show 2 - 1 = 1 from rfl, Nat.mod_one]; decide

/-- A prime divisible by `3` is `3`. -/
private theorem prime_three_of_dvd {p : ℕ} (hp : p.Prime) (h : 3 ∣ p) : p = 3 :=
  ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h).symm

/-- An even prime is `2`. -/
private theorem prime_two_of_even {p : ℕ} (hp : p.Prime) (h : p % 2 = 0) : p = 2 :=
  ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (Nat.dvd_of_mod_eq_zero h)).symm

/-- The core of (b): if `u₁ + u₂ = m`, `3 ∤ u₁ u₂`, the addition has `K` carries with `K` odd and
`s_3(m) = 2`, then `s_3(u₁) = s_3(u₂)` forces `u₁` even. -/
private theorem even_of_three_carries {K u₁ u₂ : ℕ} (hK : Odd K) (h3a : ¬ 3 ∣ u₁)
    (h3b : ¬ 3 ∣ u₂) (hlt : u₁ + u₂ < 3 ^ (K + 1))
    (hmod : ∀ j, 1 ≤ j → j ≤ K → (u₁ + u₂) % 3 ^ j ≤ 1) (hs : sq 3 (u₁ + u₂) = 2)
    (heq : sq 3 u₁ = sq 3 u₂) : u₁ % 2 = 0 := by
  have hk := qkappa_eq (by norm_num : 2 ≤ 3) h3a h3b hlt hmod
  have hsum := sq_add 3 (by norm_num) u₁ u₂
  rw [hk, hs] at hsum
  obtain ⟨i, rfl⟩ := hK
  have hval : sq 3 u₁ = 2 * i + 2 := by omega
  have hpar := sq_modEq (by norm_num : 2 ≤ 3) u₁
  rw [hval, show 3 - 1 = 2 from rfl] at hpar
  unfold Nat.ModEq at hpar; omega

/-- **Proposition `prop:goldq-families` (b)**, first family. Paper: D4 §7.5, Proposition
\ref{prop:goldq-families} (label `prop:goldq-families`): for `q = 3`, `m = 2 · 3^K` with `K ≥ 3`
odd, `N_3(m) = 1` and `m` is not `p₁ + p₂` with `s_3(p₁) = s_3(p₂)`. -/
theorem prop_goldq_families_b1 {K : ℕ} (hK : Odd K) (hK3 : 3 ≤ K) :
    Nq 3 (2 * 3 ^ K) = 1 ∧
      ∀ p₁ p₂, p₁.Prime → p₂.Prime → p₁ + p₂ = 2 * 3 ^ K → sq 3 p₁ ≠ sq 3 p₂ := by
  refine ⟨Nq_three_even (by omega), ?_⟩
  have h27 : 27 ≤ 3 ^ K := by
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ K := Nat.pow_le_pow_right (by norm_num) hK3
  -- the case `3 ∣ p`
  have h3 : ∀ a b, a.Prime → b.Prime → a + b = 2 * 3 ^ K → ¬ 3 ∣ a := by
    intro a b ha hb hab hd
    have ha3 := prime_three_of_dvd ha hd
    subst ha3
    have : 3 ∣ b := by
      have : 3 ∣ 2 * 3 ^ K := Dvd.dvd.mul_left (dvd_pow_self 3 (by omega)) 2
      exact (Nat.dvd_add_right (dvd_refl 3)).1 (by rw [hab]; exact this)
    have := prime_three_of_dvd hb this
    omega
  intro p₁ p₂ h1 h2 h heq
  have ha := h3 p₁ p₂ h1 h2 h
  have hb := h3 p₂ p₁ h2 h1 (by omega)
  have hs : sq 3 (p₁ + p₂) = 2 := by
    rw [h, mul_comm, sq_pow_mul (by norm_num)]; decide
  have hlt : p₁ + p₂ < 3 ^ (K + 1) := by rw [h, pow_succ]; omega
  have hmod : ∀ j, 1 ≤ j → j ≤ K → (p₁ + p₂) % 3 ^ j ≤ 1 := by
    intro j _ hjK
    rw [h, Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (Nat.pow_dvd_pow 3 hjK) 2)]; omega
  have he := even_of_three_carries hK ha hb hlt hmod hs heq
  have := prime_two_of_even h1 he
  subst this
  have hp2 : p₂ % 2 = 0 := by omega
  have := prime_two_of_even h2 hp2
  omega

/-- **Proposition `prop:goldq-families` (b)**, second family: for `q = 3`, `m = 3^K + 1` with
`K ≥ 3` odd, `N_3(m) = 1` and `m` is not `p₁ + p₂` with `s_3(p₁) = s_3(p₂)`. -/
theorem prop_goldq_families_b2 {K : ℕ} (hK : Odd K) (hK3 : 3 ≤ K) :
    Nq 3 (3 ^ K + 1) = 1 ∧
      ∀ p₁ p₂, p₁.Prime → p₂.Prime → p₁ + p₂ = 3 ^ K + 1 → sq 3 p₁ ≠ sq 3 p₂ := by
  have hodd : 3 ^ K % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  refine ⟨Nq_three_even (by omega), ?_⟩
  have h27 : 27 ≤ 3 ^ K := by
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ K := Nat.pow_le_pow_right (by norm_num) hK3
  -- `s_3(3^K - 2) = 2K - 1`
  have hs32 : sq 3 (3 ^ K - 2) = 2 * K - 1 := by
    have := s3_complement (L := K) (m := 1) (by omega)
    rw [show 3 ^ K - 1 - 1 = 3 ^ K - 2 by omega] at this
    rw [sq_three]; have h1 : s3 1 = 1 := by decide
    omega
  have h3 : ∀ a b, a.Prime → b.Prime → a + b = 3 ^ K + 1 → ¬ 3 ∣ a ∨ sq 3 a ≠ sq 3 b := by
    intro a b ha hb hab
    by_cases hd : 3 ∣ a
    · right
      have ha3 := prime_three_of_dvd ha hd
      subst ha3
      rw [show b = 3 ^ K - 2 by omega, hs32]
      have : sq 3 3 = 1 := by decide
      omega
    · left; exact hd
  intro p₁ p₂ h1 h2 h heq
  rcases h3 p₁ p₂ h1 h2 h with ha | hne
  · rcases h3 p₂ p₁ h2 h1 (by omega) with hb | hne
    · have hs : sq 3 (p₁ + p₂) = 2 := by
        rw [h, add_comm, mul_one (3 ^ K) |>.symm, sq_add_pow_mul (by norm_num) (by omega)]; decide
      have hlt : p₁ + p₂ < 3 ^ (K + 1) := by rw [h, pow_succ]; omega
      have hmod : ∀ j, 1 ≤ j → j ≤ K → (p₁ + p₂) % 3 ^ j ≤ 1 := by
        intro j hj1 hjK
        rw [h, Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 3 hjK), zero_add,
          Nat.mod_mod]
        exact Nat.mod_le _ _
      have he := even_of_three_carries hK ha hb hlt hmod hs heq
      have := prime_two_of_even h1 he
      subst this
      have := prime_two_of_even h2 (by omega)
      omega
    · exact hne heq.symm
  · exact hne heq

/-- **Proposition `prop:goldq-families` (b)**, third family: for `q = 3`, `m = 9^k - 1` with
`k ≥ 2`, `N_3(m) = 1` and `m` is not `p₁ + p₂` with `s_3(p₁) = s_3(p₂)`. -/
theorem prop_goldq_families_b3 {k : ℕ} (hk : 2 ≤ k) :
    Nq 3 (9 ^ k - 1) = 1 ∧
      ∀ p₁ p₂, p₁.Prime → p₂.Prime → p₁ + p₂ = 9 ^ k - 1 → sq 3 p₁ ≠ sq 3 p₂ := by
  obtain ⟨hN, hp⟩ := prop_e20_ninem hk
  refine ⟨hN, fun p₁ p₂ h1 h2 h => ?_⟩
  have := h2.two_le
  have := hp p₁ (by omega) h1
  rwa [show 9 ^ k - 1 - p₁ = p₂ by omega] at this

/-- `N_4(n) = 1` when `3 ∤ n`. -/
theorem Nq_four {n : ℕ} (hn : n % 3 ≠ 0) : Nq 4 n = 1 := by
  unfold Nq; rw [show 4 - 1 = 3 from rfl]
  have : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases this with h | h <;> rw [h] <;> decide

/-- The core of (c): an odd split of `m` in base 4 with `K` carries and `s_4(m) + 3K` odd has
unequal digit sums. -/
private theorem four_ne {K u₁ u₂ : ℕ} (ha : u₁ % 2 = 1) (hb : u₂ % 2 = 1)
    (hlt : u₁ + u₂ < 4 ^ (K + 1)) (hmod : ∀ j, 1 ≤ j → j ≤ K → (u₁ + u₂) % 4 ^ j ≤ 1)
    (hodd : (sq 4 (u₁ + u₂) + 3 * K) % 2 = 1) : sq 4 u₁ ≠ sq 4 u₂ := by
  have h4a : ¬ 4 ∣ u₁ := by omega
  have h4b : ¬ 4 ∣ u₂ := by omega
  have hk := qkappa_eq (by norm_num : 2 ≤ 4) h4a h4b hlt hmod
  have hsum := sq_add 4 (by norm_num) u₁ u₂
  rw [hk, show 4 - 1 = 3 from rfl] at hsum
  omega

/-- **Proposition `prop:goldq-families` (c)**, first family. Paper: D4 §7.5, Proposition
\ref{prop:goldq-families} (label `prop:goldq-families`): for `q = 4`, `m = 4^{2j}` with `j ≥ 1`,
`N_4(m) = 1` and `m` is not `p₁ + p₂` with `s_4(p₁) = s_4(p₂)`. -/
theorem prop_goldq_families_c1 {j : ℕ} (hj : 1 ≤ j) :
    Nq 4 (4 ^ (2 * j)) = 1 ∧
      ∀ p₁ p₂, p₁.Prime → p₂.Prime → p₁ + p₂ = 4 ^ (2 * j) → sq 4 p₁ ≠ sq 4 p₂ := by
  have hm3 : 4 ^ (2 * j) % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have h16 : 16 ≤ 4 ^ (2 * j) := by
    calc 16 = 4 ^ 2 := by norm_num
      _ ≤ 4 ^ (2 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hev : 4 ^ (2 * j) % 2 = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_pow (by norm_num : 2 ∣ 4) (by omega))
  refine ⟨Nq_four (by omega), ?_⟩
  intro p₁ p₂ h1 h2 h heq
  rcases h1.eq_two_or_odd with r1 | r1
  · subst r1; have := prime_two_of_even h2 (by omega); omega
  rcases h2.eq_two_or_odd with r2 | r2
  · subst r2; have := prime_two_of_even h1 (by omega); omega
  refine four_ne (K := 2 * j) r1 r2 ?_ ?_ ?_ heq
  · rw [h]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  · intro i _ hi; rw [h, Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 4 hi)]; omega
  · rw [h, show 4 ^ (2 * j) = 4 ^ (2 * j) * 1 by ring, sq_pow_mul (by norm_num)]
    rw [show sq 4 1 = 1 by decide]; omega

/-- **Proposition `prop:goldq-families` (c)**, second family: for `q = 4`, `m = 2 · 4^{2j+1}` with
`j ≥ 1`, `N_4(m) = 1` and `m` is not `p₁ + p₂` with `s_4(p₁) = s_4(p₂)`. -/
theorem prop_goldq_families_c2 {j : ℕ} (hj : 1 ≤ j) :
    Nq 4 (2 * 4 ^ (2 * j + 1)) = 1 ∧
      ∀ p₁ p₂, p₁.Prime → p₂.Prime → p₁ + p₂ = 2 * 4 ^ (2 * j + 1) → sq 4 p₁ ≠ sq 4 p₂ := by
  have hm3 : 4 ^ (2 * j + 1) % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have h16 : 16 ≤ 4 ^ (2 * j + 1) := by
    calc 16 = 4 ^ 2 := by norm_num
      _ ≤ 4 ^ (2 * j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨Nq_four (by omega), ?_⟩
  intro p₁ p₂ h1 h2 h heq
  rcases h1.eq_two_or_odd with r1 | r1
  · subst r1; have := prime_two_of_even h2 (by omega); omega
  rcases h2.eq_two_or_odd with r2 | r2
  · subst r2; have := prime_two_of_even h1 (by omega); omega
  refine four_ne (K := 2 * j + 1) r1 r2 ?_ ?_ ?_ heq
  · rw [h, pow_succ 4 (2 * j + 1)]; omega
  · intro i _ hi
    rw [h, Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (Nat.pow_dvd_pow 4 hi) 2)]; omega
  · rw [h, mul_comm, sq_pow_mul (by norm_num), show sq 4 2 = 2 by decide]; omega

/-! ## Corollary `cor:paritypairs`

### Polynomial against exponential -/

/-- `x^a x^A ≤ C ρ^x` for all `x ∈ ℕ`, when `ρ > 1`. -/
theorem poly_exp (a : ℕ) {A ρ : ℝ} (hA : 0 ≤ A) (hρ : 1 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℕ, (x : ℝ) ^ a * (x : ℝ) ^ A ≤ C * ρ ^ x := by
  have hb : 0 < Real.log ρ := Real.log_pos hρ
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((a : ℝ) + A) (Real.log ρ) hb
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  set N' := max N 1
  refine ⟨max 1 (N' ^ a * N' ^ A), by positivity, fun x => ?_⟩
  have hρx : (1 : ℝ) ≤ ρ ^ x := one_le_pow₀ hρ.le
  rcases le_or_gt N' x with h | h
  · have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) h
    have hx0 : (0 : ℝ) < x := by linarith
    have h1 := hN x (le_trans (le_max_left _ _) h)
    have hexp : Real.exp (Real.log ρ * x) = ρ ^ x := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
    have hpos := Real.exp_pos (Real.log ρ * x)
    rw [show -Real.log ρ * x = -(Real.log ρ * x) by ring, Real.exp_neg,
      mul_inv_lt_iff₀ hpos, one_mul, hexp, Real.rpow_add hx0, Real.rpow_natCast] at h1
    calc _ ≤ ρ ^ x := h1.le
      _ ≤ max 1 (N' ^ a * N' ^ A) * ρ ^ x :=
          le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  · have hN0 : (0 : ℝ) ≤ N' := le_trans zero_le_one (le_max_right _ _)
    have e1 : (x : ℝ) ^ a ≤ N' ^ a := pow_le_pow_left₀ (by positivity) h.le a
    have e2 : (x : ℝ) ^ A ≤ N' ^ A := Real.rpow_le_rpow (by positivity) h.le hA
    calc (x : ℝ) ^ a * (x : ℝ) ^ A ≤ N' ^ a * N' ^ A :=
          mul_le_mul e1 e2 (by positivity) (by positivity)
      _ ≤ max 1 (N' ^ a * N' ^ A) := le_max_right _ _
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hρx

/-- For `X = 2^L`: `L^a X^{1-b} ≤ C X / L^A` for all `L ≥ 1`, when `b > 0`. -/
theorem poly_exp_block (a : ℕ) {A b : ℝ} (hA : 0 ≤ A) (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, 1 ≤ L →
      (L : ℝ) ^ a * ((2 : ℝ) ^ L) ^ (1 - b) ≤ C * (2 : ℝ) ^ L / (L : ℝ) ^ A := by
  obtain ⟨C, hC, h⟩ := poly_exp a hA (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hb)
  refine ⟨C, hC, fun L hL => ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  set X : ℝ := (2 : ℝ) ^ L with hX
  have hXp : 0 < X := by positivity
  have hY : X ^ b = ((2 : ℝ) ^ b) ^ L := by
    rw [hX, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), mul_comm]
  have hYp : 0 < X ^ b := Real.rpow_pos_of_pos hXp _
  have hLA : 0 < (L : ℝ) ^ A := Real.rpow_pos_of_pos hL0 _
  rw [Real.rpow_sub hXp, Real.rpow_one, mul_div_assoc', div_le_div_iff₀ hYp hLA]
  have := h L
  rw [← hY] at this
  have hXnn : 0 ≤ X := hXp.le
  calc (L : ℝ) ^ a * X * (L : ℝ) ^ A = ((L : ℝ) ^ a * (L : ℝ) ^ A) * X := by ring
    _ ≤ (C * X ^ b) * X := mul_le_mul_of_nonneg_right this hXnn
    _ = C * X * X ^ b := by ring

/-! ### Pairs that are not pairs of primes -/

/-- The part of `r₂(m)` from the pairs `(u, m - u)` that are not both prime. -/
noncomputable def Wnp (m : ℕ) : ℝ :=
  ∑ u ∈ Ioo 0 m, if u.Prime ∧ (m - u).Prime then 0 else Λ u * Λ (m - u)

/-- The proper prime powers in `[1, m]` number at most `⌊√m⌋ ⌊log₂ m⌋`. -/
theorem card_properPrimePow_le (m : ℕ) :
    ((Icc 1 m).filter (fun v => IsPrimePow v ∧ ¬ v.Prime)).card ≤ Nat.sqrt m * Nat.log 2 m := by
  have hsub : (Icc 1 m).filter (fun v => IsPrimePow v ∧ ¬ v.Prime) ⊆
      (Icc 1 (Nat.sqrt m) ×ˢ Icc 2 (Nat.log 2 m)).image (fun x => x.1 ^ x.2) := by
    intro v hv
    rw [mem_filter, mem_Icc] at hv
    obtain ⟨⟨_, hvm⟩, hpp, hnp⟩ := hv
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
    have hk2 : 2 ≤ k := by
      by_contra h
      have : k = 1 := by omega
      subst this; exact hnp (by simpa using hp)
    rw [mem_image]
    refine ⟨(p, k), ?_, rfl⟩
    rw [mem_product, mem_Icc, mem_Icc]
    have hp1 := hp.one_lt
    refine ⟨⟨by omega, Nat.le_sqrt.2 ?_⟩, ⟨hk2, Nat.le_log_of_pow_le (by norm_num) ?_⟩⟩
    · calc p * p = p ^ 2 := by ring
        _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk2
        _ ≤ m := hvm
    · calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        _ ≤ m := hvm
  calc _ ≤ _ := card_le_card hsub
    _ ≤ (Icc 1 (Nat.sqrt m) ×ˢ Icc 2 (Nat.log 2 m)).card := card_image_le
    _ = Nat.sqrt m * (Nat.log 2 m + 1 - 2) := by rw [card_product, Nat.card_Icc, Nat.card_Icc]; simp
    _ ≤ Nat.sqrt m * Nat.log 2 m := Nat.mul_le_mul_left _ (by omega)

theorem Wnp_le (m : ℕ) :
    Wnp m ≤ 2 * ((Nat.sqrt m * Nat.log 2 m : ℕ) : ℝ) * Real.log m ^ 2 := by
  set PP := (Icc 1 m).filter (fun v => IsPrimePow v ∧ ¬ v.Prime)
  set T := (Ioo 0 m).filter (fun u => (IsPrimePow u ∧ ¬ u.Prime) ∨
    (IsPrimePow (m - u) ∧ ¬ (m - u).Prime))
  have hlog : ∀ u, u ≤ m → Λ u ≤ Real.log m := fun u hu =>
    vonMangoldt_le_log.trans (by
      rcases Nat.eq_zero_or_pos u with rfl | h
      · simp; exact Real.log_natCast_nonneg m
      · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hu))
  have hterm : ∀ u ∈ Ioo 0 m, (if u.Prime ∧ (m - u).Prime then 0 else Λ u * Λ (m - u)) ≤
      if u ∈ T then Real.log m ^ 2 else 0 := by
    intro u hu
    have hu' := mem_Ioo.1 hu
    have hT : u ∈ T ↔ ((IsPrimePow u ∧ ¬ u.Prime) ∨ (IsPrimePow (m - u) ∧ ¬ (m - u).Prime)) := by
      simp [T, hu]
    have h0 : 0 ≤ Λ u * Λ (m - u) := mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
    split_ifs with h1 h2 h2
    · exact sq_nonneg _
    · exact le_rfl
    · calc Λ u * Λ (m - u) ≤ Real.log m * Real.log m :=
            mul_le_mul (hlog u hu'.2.le) (hlog _ (Nat.sub_le _ _)) vonMangoldt_nonneg
              (Real.log_natCast_nonneg m)
        _ = Real.log m ^ 2 := by ring
    · -- not both prime, not in `T`: one factor vanishes
      rw [hT] at h2
      by_cases ha : Λ u = 0
      · rw [ha, zero_mul]
      by_cases hb : Λ (m - u) = 0
      · rw [hb, mul_zero]
      exfalso
      have pa := vonMangoldt_ne_zero_iff.1 ha
      have pb := vonMangoldt_ne_zero_iff.1 hb
      apply h1
      constructor
      · by_contra hc; exact h2 (Or.inl ⟨pa, hc⟩)
      · by_contra hc; exact h2 (Or.inr ⟨pb, hc⟩)
  have hT : T.card ≤ 2 * PP.card := by
    have h1 : T ⊆ (Ioo 0 m).filter (fun u => IsPrimePow u ∧ ¬ u.Prime) ∪
        ((Ioo 0 m).filter (fun u => IsPrimePow (m - u) ∧ ¬ (m - u).Prime)) := by
      rw [← filter_or]
    have h2 : (Ioo 0 m).filter (fun u => IsPrimePow u ∧ ¬ u.Prime) ⊆ PP := by
      intro u hu; simp only [mem_filter, mem_Ioo, PP, mem_Icc] at hu ⊢
      exact ⟨⟨by omega, by omega⟩, hu.2⟩
    have h3 : (Ioo 0 m).filter (fun u => IsPrimePow (m - u) ∧ ¬ (m - u).Prime) ⊆
        PP.image (fun v => m - v) := by
      intro u hu
      simp only [mem_filter, mem_Ioo] at hu
      rw [mem_image]
      refine ⟨m - u, ?_, by omega⟩
      simp only [PP, mem_filter, mem_Icc]
      exact ⟨⟨by omega, by omega⟩, hu.2⟩
    calc T.card ≤ _ := card_le_card h1
      _ ≤ _ := card_union_le _ _
      _ ≤ PP.card + PP.card := add_le_add (card_le_card h2) ((card_le_card h3).trans card_image_le)
      _ = 2 * PP.card := by ring
  have hPP := card_properPrimePow_le m
  unfold Wnp
  calc _ ≤ ∑ u ∈ Ioo 0 m, (if u ∈ T then Real.log m ^ 2 else 0) := sum_le_sum hterm
    _ = T.card * Real.log m ^ 2 := by
        rw [sum_ite_mem, sum_const, nsmul_eq_mul]
        congr 2
        rw [inter_eq_right.2 (filter_subset _ _)]
    _ ≤ (2 * PP.card : ℕ) * Real.log m ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (sq_nonneg _)
    _ ≤ (2 * (Nat.sqrt m * Nat.log 2 m) : ℕ) * Real.log m ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left 2 hPP) (sq_nonneg _)
    _ = _ := by push_cast; ring

/-- In the dyadic block: for `1 ≤ m ≤ X = 2^L`, the weight of the pairs that are not pairs of
primes is at most `2 L³ X^{1/2}`. -/
theorem Wnp_le_block {L m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ 2 ^ L) :
    Wnp m ≤ 2 * (L : ℝ) ^ 3 * ((2 : ℝ) ^ L) ^ (1 - 1 / 2 : ℝ) := by
  refine (Wnp_le m).trans ?_
  have hmR : (m : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hs : ((Nat.sqrt m : ℕ) : ℝ) ≤ ((2 : ℝ) ^ L) ^ (1 - 1 / 2 : ℝ) := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    exact Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_le_sqrt hmR)
  have hl : ((Nat.log 2 m : ℕ) : ℝ) ≤ L := by
    have : Nat.log 2 m ≤ L := by
      calc Nat.log 2 m ≤ Nat.log 2 (2 ^ L) := Nat.log_mono_right hm
        _ = L := Nat.log_pow (by norm_num) L
    exact_mod_cast this
  have hlg : Real.log m ≤ L := by
    calc Real.log m ≤ Real.log ((2 : ℝ) ^ L) := Real.log_le_log hm0 hmR
      _ = L * Real.log 2 := by rw [Real.log_pow]
      _ ≤ L * 1 := mul_le_mul_of_nonneg_left (by
          have := Real.log_two_lt_d9; linarith) (Nat.cast_nonneg _)
      _ = L := mul_one _
  have hlg0 : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  push_cast
  have hsq : Real.log m ^ 2 ≤ (L : ℝ) ^ 2 := pow_le_pow_left₀ hlg0 hlg 2
  calc 2 * ((Nat.sqrt m : ℝ) * (Nat.log 2 m : ℝ)) * Real.log m ^ 2 ≤
      2 * (((2 : ℝ) ^ L) ^ (1 - 1 / 2 : ℝ) * L) * (L : ℝ) ^ 2 := by
        gcongr
    _ = _ := by ring

/-- If the part of `r₂(m)` from the pairs with property `P` exceeds `Wnp m`, some pair of primes
`(p, m - p)` has property `P`. -/
theorem exists_prime_pair {m : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (h : Wnp m < ∑ u ∈ Ioo 0 m, if P u then Λ u * Λ (m - u) else 0) :
    ∃ u ∈ Ioo 0 m, u.Prime ∧ (m - u).Prime ∧ P u := by
  by_contra hno
  push Not at hno
  apply absurd h
  rw [not_lt]
  unfold Wnp
  apply sum_le_sum
  intro u hu
  have h0 : 0 ≤ Λ u * Λ (m - u) := mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  by_cases hp : P u
  · have : ¬ (u.Prime ∧ (m - u).Prime) := fun hh => hno u hu hh.1 hh.2 hp
    simp [hp, this]
  · simp only [hp, ite_false]
    split_ifs <;> simp [h0]

/-- **The consequence of P6 used in D4** (D4 §2.1, after P6; [Zac, Theorem 4.1], [Vau, §3.2]):
for every `A > 0`, all even `m ∈ (X/2, X]` outside a set of size `O_A(X (log X)^{-A})` satisfy
`r₂(m) ≥ m`. Stated for `X = 2^L`, where `log X = L log 2`, so that `O_A(X (log X)^{-A})` and
`O_A(X L^{-A})` are the same condition. Only this consequence of P6 is used by the paper after
Theorem `thm:paritypairs`. -/
def P6exc : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ L : ℕ, 1 ≤ L →
    (((Ioc (2 ^ (L - 1)) (2 ^ L)).filter (fun m => Even m ∧ rG2 m < m)).card : ℝ) ≤
      C * (2 : ℝ) ^ L / (L : ℝ) ^ A

/-- The conclusion of Corollary `cor:paritypairs` for one `m`: `m` is a sum of two primes with
both digit sums even, a sum of two primes with both digit sums odd, and a sum of two primes with
digit sums of different parity, and the three parts `r₀₀(m)`, `r₁₁(m)`, `r₀₁(m)` of
`r₂(m) = ∑ Λ(u₁)Λ(u₂)` carry the proportions `1/4`, `1/4`, `1/2` up to `2 m^{-c₁/16}`. -/
def ParityGood (c₁ : ℝ) (m : ℕ) : Prop :=
  (∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + p₂ = m ∧ s p₁ % 2 = 0 ∧ s p₂ % 2 = 0) ∧
  (∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + p₂ = m ∧ s p₁ % 2 = 1 ∧ s p₂ % 2 = 1) ∧
  (∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + p₂ = m ∧ s p₁ % 2 ≠ s p₂ % 2) ∧
  |rG00 m / rG2 m - 1 / 4| ≤ 2 * (m : ℝ) ^ (-(c₁ / 16)) ∧
  |rG11 m / rG2 m - 1 / 4| ≤ 2 * (m : ℝ) ^ (-(c₁ / 16)) ∧
  |rG01 m / rG2 m - 1 / 2| ≤ 2 * (m : ℝ) ^ (-(c₁ / 16))

open Classical in
/-- **Corollary `cor:paritypairs`, dyadic form.** Paper: D4 §5.2, the paragraph "What the theorem
says about primes" before Corollary \ref{cor:paritypairs} (label `cor:paritypairs`): given P1
(`P1K c₁ K₁`, with `0 < c₁ ≤ 1 ≤ K₁`) and the consequence `P6exc` of P6, for every `A > 0` the even
`m ∈ (X/2, X]`, `X = 2^L`, that are not `ParityGood c₁ m` number `O_A(X / L^A)`.
The proportions are those of the `Λ`-weights `r₀₀/r₂`, `r₁₁/r₂`, `r₀₁/r₂`, with the paper's
implied constant `2`; the existence of the three kinds of prime pairs uses the bound
`Wnp_le_block` for the pairs that are not pairs of primes (in place of the paper's
`4√m (ln m)²`). -/
theorem cor_paritypairs_dyadic {c₁ K₁ : ℝ} (hP1 : P1K c₁ K₁) (hc₁ : 0 < c₁) (hc₁1 : c₁ ≤ 1)
    (hK₁ : 1 ≤ K₁) (hP6 : P6exc) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ L : ℕ, 1 ≤ L →
      (((Ioc (2 ^ (L - 1)) (2 ^ L)).filter (fun m => Even m ∧ ¬ ParityGood c₁ m)).card : ℝ) ≤
        C * (2 : ℝ) ^ L / (L : ℝ) ^ A := by
  obtain ⟨C6, hC6⟩ := hP6 A hA
  obtain ⟨Ca, hCa0, hCa⟩ := poly_exp_block 9 hA.le (show 0 < 3 * c₁ / 8 by positivity)
  obtain ⟨Cb, hCb0, hCb⟩ := poly_exp_block 0 hA.le (show 0 < c₁ / 16 by positivity)
  obtain ⟨Cc, hCc0, hCc⟩ := poly_exp_block 3 hA.le (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨max C6 0 + 2 * K₁ ^ 2 * Ca + 8 * Cb + 16 * Cc, fun L hL => ?_⟩
  set X : ℝ := (2 : ℝ) ^ L with hX
  have hXp : 0 < X := by positivity
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hLA : 0 < (L : ℝ) ^ A := Real.rpow_pos_of_pos hL0 _
  have hQ : 0 ≤ X / (L : ℝ) ^ A := by positivity
  set Y := X ^ (1 - c₁ / 16) with hYdef
  set B := (Ioc (2 ^ (L - 1)) (2 ^ L)).filter (fun m => Even m ∧ ¬ ParityGood c₁ m)
  set S6 := (Ioc (2 ^ (L - 1)) (2 ^ L)).filter (fun m => Even m ∧ rG2 m < m)
  set SP := (Icc 1 (2 ^ L)).filter (fun m => ¬ (|rG00 m - rG2 m / 4| ≤ (2 ^ L : ℝ) ^ (1 - c₁ / 16) ∧
        |rG11 m - rG2 m / 4| ≤ (2 ^ L : ℝ) ^ (1 - c₁ / 16) ∧
        |rG01 m - rG2 m / 2| ≤ (2 ^ L : ℝ) ^ (1 - c₁ / 16)))
  have hPP : (SP.card : ℝ) ≤ 2 * K₁ ^ 2 * L ^ 9 * X ^ (1 - 3 * c₁ / 8) := paritypairs hP1 hc₁1 hK₁ hL
  have h6 : (S6.card : ℝ) ≤ C6 * X / (L : ℝ) ^ A := hC6 L hL
  have hPPb : (SP.card : ℝ) ≤ 2 * K₁ ^ 2 * Ca * X / (L : ℝ) ^ A := by
    have := hCa L hL
    calc (SP.card : ℝ) ≤ 2 * K₁ ^ 2 * ((L : ℝ) ^ 9 * X ^ (1 - 3 * c₁ / 8)) := by
          rw [← mul_assoc]; exact hPP
      _ ≤ 2 * K₁ ^ 2 * (Ca * X / (L : ℝ) ^ A) := by gcongr
      _ = _ := by ring
  have hbY : Y ≤ Cb * X / (L : ℝ) ^ A := by
    have := hCb L hL; rwa [pow_zero, one_mul] at this
  have hbW : (L : ℝ) ^ 3 * X ^ (1 - 1 / 2 : ℝ) ≤ Cc * X / (L : ℝ) ^ A := hCc L hL
  have htot : (max C6 0 + 2 * K₁ ^ 2 * Ca) * (X / (L : ℝ) ^ A) ≤
      (max C6 0 + 2 * K₁ ^ 2 * Ca + 8 * Cb + 16 * Cc) * X / (L : ℝ) ^ A := by
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_right _ hQ
    nlinarith
  by_cases hT : 2 * (L : ℝ) ^ 3 * X ^ (1 - 1 / 2 : ℝ) + Y < X / 8
  · have hsub : B ⊆ S6 ∪ SP := by
      intro m hm
      simp only [B, mem_filter, mem_Ioc] at hm
      obtain ⟨⟨hm1, hm2⟩, hmev, hbad⟩ := hm
      rw [mem_union]
      by_contra hno
      rw [not_or] at hno
      obtain ⟨hn6, hnP⟩ := hno
      have hm1' : 1 ≤ m := (lt_of_le_of_lt (Nat.one_le_two_pow) hm1).le
      have hr2 : (m : ℝ) ≤ rG2 m := by
        by_contra h; exact hn6 (mem_filter.2 ⟨mem_Ioc.2 ⟨hm1, hm2⟩, hmev, not_le.1 h⟩)
      have hineq : |rG00 m - rG2 m / 4| ≤ Y ∧ |rG11 m - rG2 m / 4| ≤ Y ∧
          |rG01 m - rG2 m / 2| ≤ Y := by
        by_contra h
        exact hnP (mem_filter.2 ⟨mem_Icc.2 ⟨hm1', hm2⟩, h⟩)
      obtain ⟨i00, i11, i01⟩ := hineq
      have hmX : X / 2 < m := by
        have : ((2 ^ (L - 1) : ℕ) : ℝ) < m := by exact_mod_cast hm1
        have e : X = 2 * ((2 ^ (L - 1) : ℕ) : ℝ) := by
          rw [hX]; push_cast; rw [← pow_succ']; congr 1; omega
        linarith
      have hmX' : (m : ℝ) ≤ X := by rw [hX]; exact_mod_cast hm2
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1'
      have hW := Wnp_le_block hm1' hm2
      rw [← hX] at hW
      have hR : 0 < rG2 m := lt_of_lt_of_le hm0 hr2
      rw [abs_le] at i00 i11 i01
      apply hbad
      -- the ratio bounds
      have hYm : Y ≤ 2 * (m : ℝ) ^ (-(c₁ / 16)) * m := by
        have e1 : Y = X * X ^ (-(c₁ / 16)) := by
          rw [hYdef, sub_eq_add_neg, Real.rpow_add hXp, Real.rpow_one]
        have e2 : X ^ (-(c₁ / 16)) ≤ (m : ℝ) ^ (-(c₁ / 16)) :=
          Real.rpow_le_rpow_of_nonpos hm0 hmX' (by linarith)
        have e3 : 0 ≤ X ^ (-(c₁ / 16)) := by positivity
        rw [e1]; nlinarith
      have hratio : ∀ r c : ℝ, |r - rG2 m * c| ≤ Y → |r / rG2 m - c| ≤ 2 * (m : ℝ) ^ (-(c₁ / 16)) := by
        intro r c h
        rw [show r / rG2 m - c = (r - rG2 m * c) / rG2 m by field_simp, abs_div, abs_of_pos hR,
          div_le_iff₀ hR]
        have : 0 ≤ 2 * (m : ℝ) ^ (-(c₁ / 16)) := by positivity
        nlinarith
      have hWlt : Wnp m < X / 8 - Y := by linarith
      refine ⟨?_, ?_, ?_, hratio _ _ ?_, hratio _ _ ?_, hratio _ _ ?_⟩
      · obtain ⟨u, hu, hp1, hp2, hP⟩ := exists_prime_pair (m := m)
          (fun u => s u % 2 = 0 ∧ s (m - u) % 2 = 0) (by
            show Wnp m < rG00 m
            linarith)
        exact ⟨u, m - u, hp1, hp2, by have := mem_Ioo.1 hu; omega, hP.1, hP.2⟩
      · obtain ⟨u, hu, hp1, hp2, hP⟩ := exists_prime_pair (m := m)
          (fun u => s u % 2 = 1 ∧ s (m - u) % 2 = 1) (by
            show Wnp m < rG11 m
            linarith)
        exact ⟨u, m - u, hp1, hp2, by have := mem_Ioo.1 hu; omega, hP.1, hP.2⟩
      · obtain ⟨u, hu, hp1, hp2, hP⟩ := exists_prime_pair (m := m)
          (fun u => s u % 2 ≠ s (m - u) % 2) (by
            show Wnp m < rG01 m
            linarith)
        exact ⟨u, m - u, hp1, hp2, by have := mem_Ioo.1 hu; omega, hP⟩
      · rw [show rG2 m * (1 / 4) = rG2 m / 4 by ring, abs_le]; constructor <;> linarith
      · rw [show rG2 m * (1 / 4) = rG2 m / 4 by ring, abs_le]; constructor <;> linarith
      · rw [show rG2 m * (1 / 2) = rG2 m / 2 by ring, abs_le]; constructor <;> linarith
    have hcard : (B.card : ℝ) ≤ S6.card + SP.card := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    calc (B.card : ℝ) ≤ S6.card + SP.card := hcard
      _ ≤ max C6 0 * (X / (L : ℝ) ^ A) + 2 * K₁ ^ 2 * Ca * (X / (L : ℝ) ^ A) := by
          have : C6 * X / (L : ℝ) ^ A ≤ max C6 0 * (X / (L : ℝ) ^ A) := by
            rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hQ
          rw [mul_div_assoc] at hPPb
          linarith
      _ = (max C6 0 + 2 * K₁ ^ 2 * Ca) * (X / (L : ℝ) ^ A) := by ring
      _ ≤ _ := htot
  · -- below the threshold: the whole block
    rw [not_lt] at hT
    have hB : (B.card : ℝ) ≤ X := by
      have : B.card ≤ 2 ^ L := by
        calc B.card ≤ (Ioc (2 ^ (L - 1)) (2 ^ L)).card := card_filter_le _ _
          _ = 2 ^ L - 2 ^ (L - 1) := Nat.card_Ioc _ _
          _ ≤ 2 ^ L := Nat.sub_le _ _
      rw [hX]; exact_mod_cast this
    have h0 : 0 ≤ (max C6 0 + 2 * K₁ ^ 2 * Ca) * (X / (L : ℝ) ^ A) := by
      apply mul_nonneg _ hQ; have := le_max_right C6 0; positivity
    calc (B.card : ℝ) ≤ X := hB
      _ ≤ 16 * ((L : ℝ) ^ 3 * X ^ (1 - 1 / 2 : ℝ)) + 8 * Y := by linarith
      _ ≤ 16 * (Cc * X / (L : ℝ) ^ A) + 8 * (Cb * X / (L : ℝ) ^ A) := by gcongr
      _ ≤ (max C6 0 + 2 * K₁ ^ 2 * Ca + 8 * Cb + 16 * Cc) * X / (L : ℝ) ^ A := by
          simp only [mul_div_assoc] at h0 ⊢
          linarith

/-- `∑_{L=1}^{M} 2^L / L^A ≤ D 2^M / M^A`. -/
theorem dyadic_sum_bound {A : ℝ} (hA : 0 < A) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ M : ℕ, 1 ≤ M →
      ∑ L ∈ Icc 1 M, (2 : ℝ) ^ L / (L : ℝ) ^ A ≤ D * (2 : ℝ) ^ M / (M : ℝ) ^ A := by
  obtain ⟨C, hC, hpe⟩ := poly_exp 0 hA.le (show (1 : ℝ) < 3 / 2 by norm_num)
  refine ⟨6 * C, by positivity, fun M hM => ?_⟩
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hMA : 0 < (M : ℝ) ^ A := Real.rpow_pos_of_pos hM0 _
  set Q := (2 : ℝ) ^ M / (M : ℝ) ^ A
  have hterm : ∀ L ∈ Icc 1 M, (2 : ℝ) ^ L / (L : ℝ) ^ A ≤ Q * (3 * C / 2) * (3 / 4 : ℝ) ^ (M - L) := by
    intro L hL
    rw [mem_Icc] at hL
    set k := M - L with hk
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL.1
    have hLA : 0 < (L : ℝ) ^ A := Real.rpow_pos_of_pos hL0 _
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    -- `M^A ≤ L^A (k+1)^A`
    have hML : (M : ℝ) ^ A ≤ (L : ℝ) ^ A * ((k : ℝ) + 1) ^ A := by
      rw [← Real.mul_rpow hL0.le hk1.le]
      apply Real.rpow_le_rpow hM0.le _ hA.le
      have : M ≤ L * (k + 1) := by
        rw [hk]
        have : L * (M - L + 1) = L * (M - L) + L := by ring
        rw [this]; nlinarith [Nat.sub_add_cancel hL.2, hL.1]
      exact_mod_cast this
    have hpk := hpe (k + 1)
    simp only [pow_zero, one_mul] at hpk
    push_cast at hpk
    have h2M : (2 : ℝ) ^ M = 2 ^ L * 2 ^ k := by rw [← pow_add]; congr 1; omega
    have hkA : 0 < ((k : ℝ) + 1) ^ A := Real.rpow_pos_of_pos hk1 _
    -- `2^L/L^A ≤ 2^L (k+1)^A / M^A`
    have s1 : (2 : ℝ) ^ L / (L : ℝ) ^ A ≤ 2 ^ L * ((k : ℝ) + 1) ^ A / (M : ℝ) ^ A := by
      rw [div_le_div_iff₀ hLA hMA]
      calc (2 : ℝ) ^ L * (M : ℝ) ^ A ≤ 2 ^ L * ((L : ℝ) ^ A * ((k : ℝ) + 1) ^ A) :=
            mul_le_mul_of_nonneg_left hML (by positivity)
        _ = _ := by ring
    have s2 : 2 ^ L * ((k : ℝ) + 1) ^ A / (M : ℝ) ^ A = Q * (((k : ℝ) + 1) ^ A / 2 ^ k) := by
      simp only [Q]; rw [h2M]; field_simp
    have s3 : ((k : ℝ) + 1) ^ A / 2 ^ k ≤ (3 * C / 2) * (3 / 4 : ℝ) ^ k := by
      rw [div_le_iff₀ (by positivity)]
      calc ((k : ℝ) + 1) ^ A ≤ C * (3 / 2) ^ (k + 1) := hpk
        _ = (3 * C / 2) * (3 / 4 : ℝ) ^ k * 2 ^ k := by
            rw [pow_succ, show (3 / 2 : ℝ) = (3 / 4) * 2 by norm_num, mul_pow]; ring
    calc _ ≤ _ := s1
      _ = _ := s2
      _ ≤ Q * ((3 * C / 2) * (3 / 4 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left s3 (by positivity)
      _ = _ := by ring
  have hgeo : ∑ L ∈ Icc 1 M, (3 / 4 : ℝ) ^ (M - L) ≤ 4 := by
    have hre : ∑ L ∈ Icc 1 M, (3 / 4 : ℝ) ^ (M - L) = ∑ k ∈ range M, (3 / 4 : ℝ) ^ k := by
      apply Finset.sum_bij' (fun L _ => M - L) (fun k _ => M - k)
      · intro L hL; simp only [mem_Icc] at hL; simp only [mem_range]; omega
      · intro k hk; simp only [mem_range] at hk; simp only [mem_Icc]; omega
      · intro L hL; simp only [mem_Icc] at hL; omega
      · intro k hk; simp only [mem_range] at hk; omega
      · intro L _; rfl
    rw [hre]
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := M) (show (0 : ℝ) ≤ 3 / 4 by norm_num)
      (show (3 / 4 : ℝ) < 1 by norm_num)
    rw [← range_eq_Ico] at this
    norm_num at this ⊢
    linarith
  calc ∑ L ∈ Icc 1 M, (2 : ℝ) ^ L / (L : ℝ) ^ A
      ≤ ∑ L ∈ Icc 1 M, Q * (3 * C / 2) * (3 / 4 : ℝ) ^ (M - L) := sum_le_sum hterm
    _ = Q * (3 * C / 2) * ∑ L ∈ Icc 1 M, (3 / 4 : ℝ) ^ (M - L) := by rw [mul_sum]
    _ ≤ Q * (3 * C / 2) * 4 := mul_le_mul_of_nonneg_left hgeo (by positivity)
    _ = 6 * C * (2 : ℝ) ^ M / (M : ℝ) ^ A := by simp only [Q]; ring

open Classical in
/-- **Corollary `cor:paritypairs`**. Paper: D4 §5.2, Corollary \ref{cor:paritypairs}
(label `cor:paritypairs`): given P1 (`P1K c₁ K₁`, `0 < c₁ ≤ 1 ≤ K₁`) and the consequence `P6exc`
of P6, for every `A > 0` all even `m ≤ N` outside a set of `O_A(N / (log N)^A)` of them are a sum
of two primes with both digit sums even, a sum of two primes with both digit sums odd, and a sum
of two primes with digit sums of different parity, and `r₀₀(m)/r₂(m)`, `r₁₁(m)/r₂(m)`,
`r₀₁(m)/r₂(m)` are `1/4`, `1/4`, `1/2` up to `2 m^{-c₁/16}` (`ParityGood`).
Covered: the statement, for the `Λ`-weighted proportions (the paper's "weight" of the three kinds
of Goldbach pairs is read as these `Λ`-weights; the version with prime pairs only differs by the
weight `Wnp m`, which is not formalized as a separate statement). -/
theorem cor_paritypairs {c₁ K₁ : ℝ} (hP1 : P1K c₁ K₁) (hc₁ : 0 < c₁) (hc₁1 : c₁ ≤ 1)
    (hK₁ : 1 ≤ K₁) (hP6 : P6exc) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
      (((Icc 1 N).filter (fun m => Even m ∧ ¬ ParityGood c₁ m)).card : ℝ) ≤
        C * N / (Real.log N) ^ A := by
  obtain ⟨C0, hC0⟩ := cor_paritypairs_dyadic hP1 hc₁ hc₁1 hK₁ hP6 hA
  obtain ⟨D, hD, hsum⟩ := dyadic_sum_bound hA
  set C0' := max C0 0
  refine ⟨C0' * D * 2, fun N hN => ?_⟩
  set M := Nat.log 2 N + 1 with hMdef
  have hM1 : 1 ≤ M := by omega
  set blk := fun L : ℕ => (Ioc (2 ^ (L - 1)) (2 ^ L)).filter (fun m => Even m ∧ ¬ ParityGood c₁ m)
  have hsub : (Icc 1 N).filter (fun m => Even m ∧ ¬ ParityGood c₁ m) ⊆ (Icc 1 M).biUnion blk := by
    intro m hm
    rw [mem_filter, mem_Icc] at hm
    obtain ⟨⟨hm1, hmN⟩, hev, hbad⟩ := hm
    have hm2 : 2 ≤ m := by
      rcases Nat.lt_or_ge m 2 with h | h
      · exfalso; have : m = 1 := by omega
        subst this; exact absurd hev (by decide)
      · exact h
    rw [mem_biUnion]
    refine ⟨Nat.log 2 (m - 1) + 1, ?_, ?_⟩
    · rw [mem_Icc]
      exact ⟨by omega, by have := Nat.log_mono_right (b := 2) (show m - 1 ≤ N by omega); omega⟩
    · simp only [blk, mem_filter, mem_Ioc, Nat.add_sub_cancel]
      refine ⟨⟨?_, ?_⟩, hev, hbad⟩
      · have := Nat.pow_log_le_self 2 (show m - 1 ≠ 0 by omega); omega
      · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (m - 1); omega
  have hcard : (((Icc 1 N).filter (fun m => Even m ∧ ¬ ParityGood c₁ m)).card : ℝ) ≤
      ∑ L ∈ Icc 1 M, ((blk L).card : ℝ) := by
    have := (card_le_card hsub).trans card_biUnion_le
    exact_mod_cast this
  have hblk : ∀ L ∈ Icc 1 M, ((blk L).card : ℝ) ≤ C0' * ((2 : ℝ) ^ L / (L : ℝ) ^ A) := by
    intro L hL
    rw [mem_Icc] at hL
    have := hC0 L hL.1
    have hq : 0 ≤ (2 : ℝ) ^ L / (L : ℝ) ^ A := by positivity
    calc ((blk L).card : ℝ) ≤ C0 * (2 : ℝ) ^ L / (L : ℝ) ^ A := this
      _ = C0 * ((2 : ℝ) ^ L / (L : ℝ) ^ A) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hq
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
  have h2M : (2 : ℝ) ^ M ≤ 2 * N := by
    have : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
    have : 2 ^ M ≤ 2 * N := by rw [hMdef, pow_succ]; omega
    exact_mod_cast this
  have hlogM : Real.log N ≤ M := by
    have hlt : N < 2 ^ M := Nat.lt_pow_succ_log_self (by norm_num) N
    have : Real.log N < Real.log ((2 : ℝ) ^ M) :=
      Real.log_lt_log hN0 (by exact_mod_cast hlt)
    rw [Real.log_pow] at this
    have := Real.log_two_lt_d9
    nlinarith
  have hpowA : (Real.log N) ^ A ≤ (M : ℝ) ^ A := Real.rpow_le_rpow hlogN.le hlogM hA.le
  have hlA : 0 < (Real.log N) ^ A := Real.rpow_pos_of_pos hlogN _
  have hC0' : 0 ≤ C0' := le_max_right _ _
  calc _ ≤ ∑ L ∈ Icc 1 M, ((blk L).card : ℝ) := hcard
    _ ≤ ∑ L ∈ Icc 1 M, C0' * ((2 : ℝ) ^ L / (L : ℝ) ^ A) := sum_le_sum hblk
    _ = C0' * ∑ L ∈ Icc 1 M, (2 : ℝ) ^ L / (L : ℝ) ^ A := by rw [mul_sum]
    _ ≤ C0' * (D * (2 : ℝ) ^ M / (M : ℝ) ^ A) := mul_le_mul_of_nonneg_left (hsum M hM1) hC0'
    _ ≤ C0' * (D * (2 * N) / (Real.log N) ^ A) := by
        apply mul_le_mul_of_nonneg_left _ hC0'
        rw [mul_div_assoc, mul_div_assoc]
        apply mul_le_mul_of_nonneg_left _ hD
        exact div_le_div₀ (by positivity) h2M hlA hpowA
    _ = C0' * D * 2 * N / (Real.log N) ^ A := by ring

/-! ## One step of the chain of carries (Lemma `lem:e20-chain`, the transition entries) -/

/-- `σ_k(β) = ∑_{t=0}^{k-1} e(β(2t - k + 1))`. -/
noncomputable def sigmaK (k : ℕ) (β : ℝ) : ℂ := ∑ t ∈ range k, ee (β * (2 * (t : ℝ) - k + 1))

/-- **Lemma `lem:e20-chain`, the transition entries.** Paper: D4 §7.1, proof of Lemma
\ref{lem:e20-chain} (label `lem:e20-chain`): at a position with digit `d = n_j < q` and incoming
carry `c ∈ {0,1}`, the digits `u` with `u + c ≤ d` (outgoing carry `0`, `v = d - c - u`,
`u - v = 2u - (d - c)`) contribute `∑ e(β(u - v)) = σ_{d - c + 1}(β)`, and the digits with
`u + c > d` (outgoing carry `1`, `v = d - c - u + q`) contribute `σ_{q - 1 - d + c}(β)`.
These are `q` times the matrix entries `M_j(β)[c,0]`, `M_j(β)[c,1]`. Not covered: the Markov-chain
product formula for `Φ_n(β)` itself and the consequences (i)-(iii). -/
theorem lem_e20_chain_step {q d c : ℕ} (hd : d < q) (hc : c ≤ 1) (β : ℝ) :
    (∑ u ∈ range q, if u + c ≤ d then ee (β * (2 * (u : ℝ) - ((d : ℝ) - c))) else 0) =
        sigmaK (d + 1 - c) β ∧
    (∑ u ∈ range q, if d < u + c then ee (β * (2 * (u : ℝ) - ((d : ℝ) - c) - q)) else 0) =
        sigmaK (q - 1 - d + c) β := by
  set k := d + 1 - c with hk
  have hkq : k ≤ q := by omega
  have hkR : (k : ℝ) = d + 1 - c := by
    rw [hk, Nat.cast_sub (by omega)]; push_cast; ring
  constructor
  · rw [sum_ite, sum_const_zero, add_zero]
    have : (range q).filter (fun u => u + c ≤ d) = range k := by
      ext u; simp only [mem_filter, mem_range]; omega
    rw [this]
    unfold sigmaK
    apply sum_congr rfl
    intro u _
    congr 1; rw [hkR]; ring
  · rw [sum_ite, sum_const_zero, add_zero]
    have : (range q).filter (fun u => d < u + c) = Ico k q := by
      ext u; simp only [mem_filter, mem_range, mem_Ico]; omega
    rw [this, sum_Ico_eq_sum_range]
    have hk' : q - 1 - d + c = q - k := by omega
    rw [hk']
    unfold sigmaK
    apply sum_congr rfl
    intro t _
    congr 1
    rw [Nat.cast_sub hkq]; push_cast; rw [hkR]; ring

end D4Families
end DigitSums
#print axioms DigitSums.D4Families.qcarry_digit
#print axioms DigitSums.D4Families.sq_add
#print axioms DigitSums.D4Families.lem_e20_freq_a
#print axioms DigitSums.D4Families.lem_e20_freq_a_cong
#print axioms DigitSums.D4Families.lem_e20_freq_b
#print axioms DigitSums.D4Families.lem_e20_freq_b_sum
#print axioms DigitSums.D4Families.lem_e20_freq_c
#print axioms DigitSums.D4Families.lem_e20_freq_d
#print axioms DigitSums.D4Families.lem_e20_freq_d_card
#print axioms DigitSums.D4Families.lem_e20_chain_step
#print axioms DigitSums.D4Families.prop_e20_ninem
#print axioms DigitSums.D4Families.prop_goldq_families_a
#print axioms DigitSums.D4Families.prop_goldq_families_b1
#print axioms DigitSums.D4Families.prop_goldq_families_b2
#print axioms DigitSums.D4Families.prop_goldq_families_b3
#print axioms DigitSums.D4Families.prop_goldq_families_c1
#print axioms DigitSums.D4Families.prop_goldq_families_c2
#print axioms DigitSums.D4Families.Wnp_le_block
#print axioms DigitSums.D4Families.cor_paritypairs_dyadic
#print axioms DigitSums.D4Families.cor_paritypairs
