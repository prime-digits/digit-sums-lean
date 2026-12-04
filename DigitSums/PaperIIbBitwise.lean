import DigitSums.Obstructions

/-!
# Paper IIb: the bitwise facts about digit sums and carries

Paper: `papers/paper-IIb-primes/two_summands_primes.tex`, Section 1.4 (Sierpiński's triangle),
Section 4 ("odd entries") and Section 7.2 (`n ⊕ p`). `s` is the binary digit sum; `a &&& b` and
`a ^^^ b` are bitwise AND and XOR. Kummer's theorem `s(a) + s(b) = s(a + b) + v₂ C(a+b, a)` is
`s_add` (`Obstructions.lean`); with `a = u`, `b = n - u` it says `κ(n, u) = v₂ C(n, u)`.

* `s_xor_add_two_s_and`: `s(a ⊕ b) + 2 s(a ∧ b) = s(a) + s(b)`.
* `add_eq_xor_add_two_and`: `a + b = (a ⊕ b) + 2 (a ∧ b)`.
* `carry_free_iff`: `a + b` has no carry, `s(a + b) = s(a) + s(b)`, exactly when `a ∧ b = 0`.
* `choose_odd_iff`: for `u ≤ n`, `C(n, u)` is odd exactly when `u ∧ (n - u) = 0`.
* `s_eq_s_xor_iff`: `s(p) = s(n ⊕ p)` exactly when `2 s(n ∧ p) = s(n)`; none if `s(n)` is odd
  (`s_ne_s_xor_of_odd`).
* `sierpinski_odd`: for odd `p, q`: `p ∧ q = 1` exactly when `(p - 1) ∧ (q - 1) = 0`, and then
  `C(p + q - 2, p - 1)` is odd.
-/

namespace DigitSums

theorem s_div_two (x : ℕ) : s x = s (x / 2) + x % 2 := by
  conv_lhs => rw [← Nat.div_add_mod x 2]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h]
  · rw [add_zero, s_two_mul, add_zero]
  · rw [s_two_mul_add_one]

theorem s_eq_zero_iff (x : ℕ) : s x = 0 ↔ x = 0 := by
  constructor
  · intro h
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      by_contra hx
      rw [s_div_two] at h
      have h1 : x % 2 = 0 := by omega
      have h2 : s (x / 2) = 0 := by omega
      have h3 := ih (x / 2) (by omega) h2
      omega
  · rintro rfl; simp [s]

theorem s_add_le (x y : ℕ) : s (x + y) ≤ s x + s y := by
  have := s_add x y; omega

theorem xor_mod_two' (a b : ℕ) : (a ^^^ b) % 2 = a % 2 ^^^ b % 2 := by
  simpa using Nat.xor_mod_two_pow (a := a) (b := b) (n := 1)

theorem and_mod_two' (a b : ℕ) : (a &&& b) % 2 = a % 2 &&& b % 2 := by
  simpa using Nat.and_mod_two_pow (a := a) (b := b) (n := 1)

/-- The bit identity behind both statements below. -/
theorem mod_two_xor_and (a b : ℕ) :
    (a ^^^ b) % 2 + 2 * ((a &&& b) % 2) = a % 2 + b % 2 := by
  rw [xor_mod_two', and_mod_two']
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> rw [ha, hb] <;> decide

/-- **`s(a ⊕ b) + 2 s(a ∧ b) = s(a) + s(b)`.** -/
theorem s_xor_add_two_s_and : ∀ a b : ℕ, s (a ^^^ b) + 2 * s (a &&& b) = s a + s b := by
  intro a b
  induction h : a + b using Nat.strong_induction_on generalizing a b with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos (a + b) with h0 | hpos
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; simp [s]
    · have hlt : a / 2 + b / 2 < m := by omega
      have IH := ih _ hlt (a / 2) (b / 2) rfl
      rw [s_div_two (a ^^^ b), s_div_two (a &&& b), s_div_two a, s_div_two b, Nat.xor_div_two,
        Nat.and_div_two]
      have := mod_two_xor_and a b
      omega

/-- **`a + b = (a ⊕ b) + 2 (a ∧ b)`.** -/
theorem add_eq_xor_add_two_and : ∀ a b : ℕ, a + b = (a ^^^ b) + 2 * (a &&& b) := by
  intro a b
  induction h : a + b using Nat.strong_induction_on generalizing a b with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos (a + b) with h0 | hpos
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; simp; omega
    · have hlt : a / 2 + b / 2 < m := by omega
      have IH := ih _ hlt (a / 2) (b / 2) rfl
      have ex := Nat.div_add_mod (a ^^^ b) 2
      have en := Nat.div_add_mod (a &&& b) 2
      have ea := Nat.div_add_mod a 2
      have eb := Nat.div_add_mod b 2
      rw [Nat.xor_div_two] at ex
      rw [Nat.and_div_two] at en
      have := mod_two_xor_and a b
      omega

/-- **No carry exactly when `a ∧ b = 0`.** -/
theorem carry_free_iff (a b : ℕ) : s (a + b) = s a + s b ↔ a &&& b = 0 := by
  have hx := s_xor_add_two_s_and a b
  have he := add_eq_xor_add_two_and a b
  constructor
  · intro h
    have h1 := s_add_le (a ^^^ b) (2 * (a &&& b))
    rw [← he, s_two_mul] at h1
    have h2 : s (a &&& b) = 0 := by omega
    exact (s_eq_zero_iff _).1 h2
  · intro h
    rw [h] at hx he
    rw [he, mul_zero, add_zero]
    have : s 0 = 0 := by simp [s]
    rw [this] at hx
    omega

/-- **Odd binomial coefficients**: for `u ≤ n`, `C(n, u)` is odd exactly when `u ∧ (n - u) = 0`
(no carry in `u + (n - u)`; Kummer). -/
theorem choose_odd_iff {n u : ℕ} (hu : u ≤ n) : Odd (n.choose u) ↔ u &&& (n - u) = 0 := by
  rw [← carry_free_iff]
  have hk := s_add u (n - u)
  rw [show u + (n - u) = n by omega, Nat.padicValNat_def] at hk
  have hC : n.choose u ≠ 0 := (Nat.choose_pos hu).ne'
  rw [Nat.odd_iff, show u + (n - u) = n by omega]
  constructor
  · intro hodd
    have : multiplicity 2 (n.choose u) = 0 :=
      multiplicity_eq_zero_of_not_dvd (fun hd => by omega)
    omega
  · intro hs
    have h0 : multiplicity 2 (n.choose u) = 0 := by omega
    by_contra hne
    have hd : 2 ∣ n.choose u := by omega
    have := multiplicity_pos_of_dvd hd
      (Nat.finiteMultiplicity_iff.2 ⟨by norm_num, Nat.pos_of_ne_zero hC⟩)
    omega

/-- **Section 7.2**: `s(p) = s(n ⊕ p)` exactly when `2 s(n ∧ p) = s(n)`. -/
theorem s_eq_s_xor_iff (n p : ℕ) : s p = s (n ^^^ p) ↔ 2 * s (n &&& p) = s n := by
  have := s_xor_add_two_s_and n p
  omega

theorem s_ne_s_xor_of_odd {n : ℕ} (hn : s n % 2 = 1) (p : ℕ) : s p ≠ s (n ^^^ p) := by
  rw [Ne, s_eq_s_xor_iff]
  omega

/-- **Section 1.4 (Sierpiński)**: for odd `p, q`, `p ∧ q = 1` exactly when `(p - 1) ∧ (q - 1) = 0`;
then `C(p + q - 2, p - 1)` is odd. -/
theorem sierpinski_odd {p q : ℕ} (hp : p % 2 = 1) (hq : q % 2 = 1) :
    (p &&& q = 1 ↔ (p - 1) &&& (q - 1) = 0) ∧
      ((p - 1) &&& (q - 1) = 0 → Odd ((p + q - 2).choose (p - 1))) := by
  refine ⟨?_, fun h => ?_⟩
  · have e1 := Nat.div_add_mod (p &&& q) 2
    have e2 := Nat.div_add_mod ((p - 1) &&& (q - 1)) 2
    rw [Nat.and_div_two] at e1 e2
    have h1 : (p &&& q) % 2 = 1 := by rw [and_mod_two', hp, hq]; decide
    have h2 : ((p - 1) &&& (q - 1)) % 2 = 0 := by
      rw [and_mod_two', show (p - 1) % 2 = 0 by omega, show (q - 1) % 2 = 0 by omega]; decide
    have h3 : (p - 1) / 2 = p / 2 := by omega
    have h4 : (q - 1) / 2 = q / 2 := by omega
    rw [h3, h4] at e2
    omega
  · rw [choose_odd_iff (by omega), show p + q - 2 - (p - 1) = q - 1 by omega]
    exact h

end DigitSums

#print axioms DigitSums.s_xor_add_two_s_and
#print axioms DigitSums.add_eq_xor_add_two_and
#print axioms DigitSums.carry_free_iff
#print axioms DigitSums.choose_odd_iff
#print axioms DigitSums.s_eq_s_xor_iff
#print axioms DigitSums.s_ne_s_xor_of_odd
#print axioms DigitSums.sierpinski_odd
