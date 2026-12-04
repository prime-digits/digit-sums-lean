import DigitSums.FewRuns

/-!
# Paper IIb, Section 4: "Both parities occur, for every n"

Paper: `papers/paper-IIb-primes/two_summands_primes.tex`, Section `sec:carryparity`, the paragraph
"Both parities occur, for every n".

`both_parities`: let `n ≥ 4`, `n ≠ 5`, with `n + 1` not a power of `2`. Then there are primes
`p, p' < n` with `κ(n, p)` even and `κ(n, p')` odd, where `κ(n, u) = s(u) + s(n - u) - s(n)` is
the number of carries in `u + (n - u)` (`kappa`, `ParityCarries.lean`). The paper uses that for
every `N > 1` each of `(N, 2N)` and `(2N, 3N)` contains a prime (Shevelev, Greathouse and Moses,
Theorem 1). Bertrand's postulate, the first half, is in Mathlib; the second half is the hypothesis `hSGM`
here (it is used only for `N` a power of `2`), proved in `PrimeTwoThree.lean`;
`both_parities_unconditional` (`BothParitiesUnconditional.lean`) is the theorem without it.
`only_one_parity`: for `n = 2^k - 1` every `u ≤ n` has `κ(n, u) = 0`, and for `n = 5` both primes
below `n` give an odd `κ`; `exactly_one_parity`: so for `2^k - 1` (`k ≥ 2`) and for `5` exactly one
of the two parities occurs. The fact (F1) and the formula `κ = z - v₂(b)` are proved only in the
instances the proof uses.

The proof is the paper's: `n = A 2^{j+z} + 2^j - 1` with `A` odd, `j ≥ 0`, `z ≥ 1`;
`κ(n, u) = 0` for `u < 2^j` (`kappa_low`), and `κ(n, u) = s(b) + s(2^z - b) - 1` for
`u = 2^j b + c`, `c < 2^j`, `1 ≤ b < 2^z` (`kappa_shape`; the paper's `z - v₂(b)` for the values
`b = 1, 2, 3` that are used); then the paper's four cases.
-/

namespace DigitSums

/-! ### Digit sums -/

theorem s_two_pow_sub_one (m : ℕ) : s (2 ^ m - 1) = m := by
  have := s_add_eq_of_add_eq_two_pow_sub_one (k := m) (a := 2 ^ m - 1) (b := 0) (by simp)
  simpa using this

theorem s_complement {m c : ℕ} (hc : c < 2 ^ m) : s c + s (2 ^ m - 1 - c) = m :=
  s_add_eq_of_add_eq_two_pow_sub_one (by omega)

theorem s_pred_of_odd {B : ℕ} (hB : Odd B) : s (B - 1) + 1 = s B := by
  obtain ⟨B', rfl⟩ := hB
  rw [show 2 * B' + 1 - 1 = 2 * B' by omega, s_two_mul, s_two_mul_add_one]

theorem s_two_pow_sub_two {z : ℕ} (hz : 1 ≤ z) : s (2 ^ z - 2) = z - 1 := by
  have e : 2 ^ z - 2 = 2 * (2 ^ (z - 1) - 1) := by
    have : 2 ^ z = 2 * 2 ^ (z - 1) := by rw [← pow_succ']; congr 1; omega
    have : 1 ≤ 2 ^ (z - 1) := Nat.one_le_two_pow
    omega
  rw [e, s_two_mul, s_two_pow_sub_one]

theorem s_two_pow_sub_three {z : ℕ} (hz : 2 ≤ z) : s (2 ^ z - 3) = z - 1 := by
  have e : 2 ^ z - 3 = 2 * (2 * (2 ^ (z - 2) - 1)) + 1 := by
    have : 2 ^ z = 4 * 2 ^ (z - 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    have : 1 ≤ 2 ^ (z - 2) := Nat.one_le_two_pow
    omega
  rw [e, s_two_mul_add_one, s_two_mul, s_two_pow_sub_one]; omega

/-! ### `κ(n, u)` for `n = A 2^{j+z} + 2^j - 1` -/

theorem s_shape_n {A j z : ℕ} : s (A * 2 ^ (j + z) + 2 ^ j - 1) = s A + j := by
  have hP : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have e : A * 2 ^ (j + z) + 2 ^ j - 1 = (2 ^ j - 1) + 2 ^ j * (0 + 2 ^ z * A) := by
    have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have h : A * 2 ^ (j + z) = 2 ^ j * (0 + 2 ^ z * A) := by rw [pow_add]; ring
    omega
  rw [e, s_add_two_pow_mul (by omega), s_add_two_pow_mul (by positivity), s_two_pow_sub_one]
  simp; ring

/-- `κ(n, u) = 0` for `u < 2^j`: the digits of `u` are among those of `n`. -/
theorem kappa_low {A j z u : ℕ} (hu : u < 2 ^ j) :
    kappa (A * 2 ^ (j + z) + 2 ^ j - 1) u = 0 := by
  have hn := s_shape_n (A := A) (j := j) (z := z)
  have e : A * 2 ^ (j + z) + 2 ^ j - 1 - u = (2 ^ j - 1 - u) + 2 ^ j * (0 + 2 ^ z * A) := by
    have h : A * 2 ^ (j + z) = 2 ^ j * (0 + 2 ^ z * A) := by rw [pow_add]; ring
    have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    omega
  have hs : s (A * 2 ^ (j + z) + 2 ^ j - 1 - u) = (j - s u) + s A := by
    have hc := s_complement hu
    rw [e, s_add_two_pow_mul (by omega), s_add_two_pow_mul (by positivity)]
    simp; omega
  have hc := s_complement hu
  unfold kappa
  rw [hs, hn]; omega

/-- `κ(n, u) = s(b) + s(2^z - b) - 1` for `u = 2^j b + c`, `c < 2^j`, `1 ≤ b < 2^z`, `A` odd. -/
theorem kappa_shape {A j z b c : ℕ} (hA : Odd A) (hc : c < 2 ^ j) (hb1 : 1 ≤ b)
    (hb : b < 2 ^ z) :
    kappa (A * 2 ^ (j + z) + 2 ^ j - 1) (2 ^ j * b + c) = s b + s (2 ^ z - b) - 1 := by
  have hn := s_shape_n (A := A) (j := j) (z := z)
  have hA1 : 1 ≤ A := hA.pos
  have hP : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have e : A * 2 ^ (j + z) + 2 ^ j - 1 - (2 ^ j * b + c) =
      (2 ^ j - 1 - c) + 2 ^ j * ((2 ^ z - b) + 2 ^ z * (A - 1)) := by
    have hX : (2 ^ z - b) + 2 ^ z * (A - 1) + b = 2 ^ z * A := by
      have : 2 ^ z * (A - 1) + 2 ^ z = 2 ^ z * A := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
    have hPX : 2 ^ j * ((2 ^ z - b) + 2 ^ z * (A - 1)) + 2 ^ j * b = 2 ^ j * (2 ^ z * A) := by
      rw [← mul_add, hX]
    have hAP : A * 2 ^ (j + z) = 2 ^ j * (2 ^ z * A) := by rw [pow_add]; ring
    omega
  have hsu : s (2 ^ j * b + c) = s c + s b := by
    rw [add_comm, s_add_two_pow_mul hc]
  have hsn : s (A * 2 ^ (j + z) + 2 ^ j - 1 - (2 ^ j * b + c)) =
      (j - s c) + s (2 ^ z - b) + s (A - 1) := by
    rw [e, s_add_two_pow_mul (by omega), s_add_two_pow_mul (by omega)]
    have := s_complement hc
    omega
  have hcomp := s_complement hc
  have hpred := s_pred_of_odd hA
  unfold kappa
  rw [hsn, hn, hsu]
  omega

/-! ### The theorem -/

/-- **"Both parities occur, for every n"** (Paper IIb, Section 4): assume, as the paper cites,
that for every `N > 1` there is a prime in `(2N, 3N)`. Let `n ≥ 4`, `n ≠ 5`, with `n + 1` not a
power of `2`. Then there are primes `p, p' < n` with `κ(n, p)` even and `κ(n, p')` odd. -/
theorem both_parities (hSGM : ∀ N : ℕ, 1 < N → ∃ p, p.Prime ∧ 2 * N < p ∧ p < 3 * N)
    {n : ℕ} (hn : 4 ≤ n) (hn5 : n ≠ 5) (hpow : ¬ ∃ k, n + 1 = 2 ^ k) :
    (∃ p, p.Prime ∧ p < n ∧ Even (kappa n p)) ∧ (∃ p, p.Prime ∧ p < n ∧ Odd (kappa n p)) := by
  -- `n = A 2^{j+z} + 2^j - 1`
  obtain ⟨j, m, hm, hnm⟩ := Nat.exists_eq_two_pow_mul_odd (show n + 1 ≠ 0 by omega)
  have hm1 : m ≠ 1 := by rintro rfl; exact hpow ⟨j, by rw [hnm, mul_one]⟩
  have hm3 : 3 ≤ m := by obtain ⟨t, rfl⟩ := hm; omega
  obtain ⟨z, A, hA, hmA⟩ := Nat.exists_eq_two_pow_mul_odd (show m - 1 ≠ 0 by omega)
  have hz : 1 ≤ z := by
    by_contra h
    have : z = 0 := by omega
    subst this
    obtain ⟨t, ht⟩ := hm; obtain ⟨t', ht'⟩ := hA
    simp at hmA; omega
  have hA1 : 1 ≤ A := hA.pos
  have hP : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hnA : n = A * 2 ^ (j + z) + 2 ^ j - 1 := by
    have h1 : n + 1 = 2 ^ j * (2 ^ z * A + 1) := by rw [hnm, ← hmA]; congr 1; omega
    have h2 : 2 ^ j * (2 ^ z * A + 1) = A * 2 ^ (j + z) + 2 ^ j := by rw [pow_add]; ring
    omega
  have hnlow : 2 ^ (j + z) ≤ n := by
    have : 2 ^ (j + z) ≤ A * 2 ^ (j + z) := Nat.le_mul_of_pos_left _ hA1
    omega
  have hpowz : 2 ≤ 2 ^ z := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ z := Nat.pow_le_pow_right (by norm_num) hz
  -- `κ(n, 2^j b + c)` from `kappa_shape`
  have hk : ∀ b c, c < 2 ^ j → 1 ≤ b → b < 2 ^ z →
      kappa n (2 ^ j * b + c) = s b + s (2 ^ z - b) - 1 := by
    intro b c hc hb1 hb
    rw [hnA]; exact kappa_shape hA hc hb1 hb
  have hklow : ∀ u, u < 2 ^ j → kappa n u = 0 := by
    intro u hu; rw [hnA]; exact kappa_low hu
  rcases (by omega : 2 ≤ j ∨ j = 1 ∨ (j = 0 ∧ 2 ≤ z) ∨ (j = 0 ∧ z = 1)) with hj | hj | ⟨hj, hz2⟩ |
    ⟨hj, hz1⟩
  · -- (i) `j ≥ 2`: `κ(n, 3) = 0`, and a prime with `b = 1` or `b = 2`
    have h4 : 4 ≤ 2 ^ j := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    refine ⟨⟨3, Nat.prime_three, by omega, by rw [hklow 3 (by omega)]; exact ⟨0, rfl⟩⟩, ?_⟩
    rcases Nat.even_or_odd z with hze | hzo
    · -- `z` even: a prime in `(2^{j+1}, 3 · 2^j)`, `b = 2`
      have hz2 : 2 ≤ z := by obtain ⟨t, ht⟩ := hze; omega
      obtain ⟨p, hp, hp1, hp2⟩ := hSGM (2 ^ j) (by omega)
      have h4z : 4 ≤ 2 ^ z := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ z := Nat.pow_le_pow_right (by norm_num) hz2
      have hpn : p < n := by
        have : 3 * 2 ^ j ≤ 2 ^ (j + z) := by rw [pow_add]; nlinarith
        omega
      refine ⟨p, hp, hpn, ?_⟩
      have h := hk 2 (p - 2 * 2 ^ j) (by omega) (by norm_num) (by omega)
      rw [show 2 ^ j * 2 + (p - 2 * 2 ^ j) = p by omega, s_two_pow_sub_two hz, s_two] at h
      rw [h]
      obtain ⟨t, ht⟩ := hze
      exact ⟨t - 1, by omega⟩
    · -- `z` odd: a prime in `(2^j, 2^{j+1})`, `b = 1`
      obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ j) (by positivity)
      have hp2' : p < 2 * 2 ^ j := by
        rcases Nat.lt_or_ge p (2 * 2 ^ j) with h | h
        · exact h
        · exfalso
          have hpe : p = 2 * 2 ^ j := by omega
          have : 2 ∣ p := ⟨2 ^ j, hpe⟩
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 this
          omega
      have hpn : p < n := by
        have : 2 * 2 ^ j ≤ 2 ^ (j + z) := by rw [pow_add]; nlinarith
        omega
      refine ⟨p, hp, hpn, ?_⟩
      have h := hk 1 (p - 2 ^ j) (by omega) le_rfl (by omega)
      rw [show 2 ^ j * 1 + (p - 2 ^ j) = p by omega, s_two_pow_sub_one, s_one] at h
      rw [h]; simpa using hzo
  · -- (ii) `j = 1`
    subst hj
    have hk3 : kappa n 3 = z := by
      have h := hk 1 1 (by norm_num) le_rfl (by omega)
      rw [s_two_pow_sub_one, s_one] at h
      norm_num at h; omega
    rcases (by omega : 2 ≤ z ∨ z = 1) with hz2 | hz1
    · have h4z : 4 ≤ 2 ^ z := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ z := Nat.pow_le_pow_right (by norm_num) hz2
      have hk5 : kappa n 5 = z - 1 := by
        have h := hk 2 1 (by norm_num) (by norm_num) (by omega)
        rw [s_two_pow_sub_two hz, s_two] at h
        norm_num at h; omega
      have h9 : 9 ≤ n := by
        have h8 : 8 ≤ 2 ^ (1 + z) := by
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ (1 + z) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 8 ≤ A * 2 ^ (1 + z) := le_trans h8 (Nat.le_mul_of_pos_left _ hA1)
        have h21 : (2 : ℕ) ^ 1 = 2 := by norm_num
        rw [h21] at hnA
        omega
      rcases Nat.even_or_odd z with hze | hzo
      · exact ⟨⟨3, Nat.prime_three, by omega, by rw [hk3]; exact hze⟩,
          ⟨5, by norm_num, by omega, by rw [hk5]; obtain ⟨t, ht⟩ := hze; exact ⟨t - 1, by omega⟩⟩⟩
      · exact ⟨⟨5, by norm_num, by omega, by rw [hk5]; obtain ⟨t, ht⟩ := hzo; exact ⟨t, by omega⟩⟩,
          ⟨3, Nat.prime_three, by omega, by rw [hk3]; exact hzo⟩⟩
    · -- `z = 1`: `n = 8 A' + 5`, `κ(n, 5) = 0`, `κ(n, 3) = 1`
      subst hz1
      obtain ⟨A', rfl⟩ := hA
      have hn' : n = 5 + 2 ^ 3 * A' := by rw [hnA]; ring_nf; omega
      have hk5 : kappa n 5 = 0 := by
        unfold kappa
        rw [hn', show 5 + 2 ^ 3 * A' - 5 = 0 + 2 ^ 3 * A' by omega,
          s_add_two_pow_mul (by norm_num), s_add_two_pow_mul (by norm_num), s_five]
        simp
      have hA'0 : 1 ≤ A' := by
        by_contra h; apply hn5; have : A' = 0 := by omega
        rw [hn', this]; norm_num
      refine ⟨⟨5, by norm_num, by omega, by rw [hk5]; exact ⟨0, rfl⟩⟩,
        ⟨3, Nat.prime_three, by omega, by rw [hk3]; exact odd_one⟩⟩
  · -- (iii) `j = 0`, `z ≥ 2`: `κ(n, 3) = z`, `κ(n, 2) = z - 1`
    subst hj
    have h4z : 4 ≤ 2 ^ z := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ z := Nat.pow_le_pow_right (by norm_num) hz2
    have hk3 : kappa n 3 = z := by
      have h := hk 3 0 (by norm_num) (by norm_num) (by omega)
      rw [s_two_pow_sub_three hz2, s_three] at h
      norm_num at h; omega
    have hk2 : kappa n 2 = z - 1 := by
      have h := hk 2 0 (by norm_num) (by norm_num) (by omega)
      rw [s_two_pow_sub_two hz, s_two] at h
      norm_num at h; omega
    rcases Nat.even_or_odd z with hze | hzo
    · exact ⟨⟨3, Nat.prime_three, by omega, by rw [hk3]; exact hze⟩,
        ⟨2, Nat.prime_two, by omega, by rw [hk2]; obtain ⟨t, ht⟩ := hze; exact ⟨t - 1, by omega⟩⟩⟩
    · exact ⟨⟨2, Nat.prime_two, by omega, by rw [hk2]; obtain ⟨t, ht⟩ := hzo; exact ⟨t, by omega⟩⟩,
        ⟨3, Nat.prime_three, by omega, by rw [hk3]; exact hzo⟩⟩
  · -- (iv) `j = 0`, `z = 1`: `n = 2A`, `A = B 2^w + 1`; `κ(n, 3) = w + 1`, `κ(n, 5) = w`
    subst hj; subst hz1
    have hA3 : 3 ≤ A := by
      obtain ⟨t, rfl⟩ := hA
      by_contra h; have : t = 0 := by omega
      subst this; norm_num at hnA; omega
    obtain ⟨w, B, hB, hAB⟩ := Nat.exists_eq_two_pow_mul_odd (show A - 1 ≠ 0 by omega)
    have hw : 1 ≤ w := by
      by_contra h
      have : w = 0 := by omega
      subst this
      obtain ⟨t, ht⟩ := hB; obtain ⟨t', ht'⟩ := hA
      simp at hAB; omega
    have hB1 : 1 ≤ B := hB.pos
    have hn2 : n = 2 + 2 ^ (w + 1) * B := by
      have : A = 2 ^ w * B + 1 := by omega
      rw [hnA, this, pow_succ]; ring_nf; omega
    have hw2 : 4 ≤ 2 ^ (w + 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (w + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsn : s (2 + 2 ^ (w + 1) * B) = 1 + s B := by
      rw [s_add_two_pow_mul (by omega), s_two]
    have hpred := s_pred_of_odd hB
    have hmul : 2 ^ (w + 1) * B = 2 ^ (w + 1) * (B - 1) + 2 ^ (w + 1) := by
      rw [← Nat.mul_succ]; congr 1; omega
    have hk3 : kappa n 3 = w + 1 := by
      have e : 2 + 2 ^ (w + 1) * B - 3 = (2 ^ (w + 1) - 1) + 2 ^ (w + 1) * (B - 1) := by omega
      unfold kappa
      rw [hn2, e, s_add_two_pow_mul (by omega), s_two_pow_sub_one, hsn, s_three]
      omega
    have hk5 : kappa n 5 = w := by
      have e : 2 + 2 ^ (w + 1) * B - 5 = (2 ^ (w + 1) - 3) + 2 ^ (w + 1) * (B - 1) := by omega
      unfold kappa
      rw [hn2, e, s_add_two_pow_mul (by omega), s_two_pow_sub_three (by omega), hsn, s_five]
      omega
    have h6 : 6 ≤ n := by rw [hn2]; nlinarith
    rcases Nat.even_or_odd w with hwe | hwo
    · exact ⟨⟨5, by norm_num, by omega, by rw [hk5]; exact hwe⟩,
        ⟨3, Nat.prime_three, by omega, by rw [hk3]; exact hwe.add_one⟩⟩
    · exact ⟨⟨3, Nat.prime_three, by omega, by rw [hk3]; exact hwo.add_one⟩,
        ⟨5, by norm_num, by omega, by rw [hk5]; exact hwo⟩⟩

/-- The exceptions of the paragraph: for `n = 2^k - 1` there are no carries at all, and for
`n = 5` both primes below `n` give an odd number of carries. -/
theorem only_one_parity :
    (∀ k u : ℕ, u ≤ 2 ^ k - 1 → kappa (2 ^ k - 1) u = 0) ∧
    (∀ p, p.Prime → p < 5 → Odd (kappa 5 p)) := by
  refine ⟨fun k u hu => ?_, fun p hp hp5 => ?_⟩
  · unfold kappa
    have := s_add_eq_of_add_eq_two_pow_sub_one (k := k) (a := u) (b := 2 ^ k - 1 - u) (by omega)
    rw [s_two_pow_sub_one]; omega
  · rcases (show p = 2 ∨ p = 3 by
      interval_cases p <;> first | omega | (exfalso; norm_num at hp)) with rfl | rfl
    · unfold kappa; rw [show 5 - 2 = 3 by rfl, s_two, s_three, s_five]; decide
    · unfold kappa; rw [show 5 - 3 = 2 by rfl, s_two, s_three, s_five]; decide

/-- The same, with existence: for `n = 2^k - 1`, `k ≥ 2`, the even parity occurs (at `p = 2`) and
the odd one never does; for `n = 5` the odd parity occurs and the even one never does. -/
theorem exactly_one_parity :
    (∀ k : ℕ, 2 ≤ k → (∃ p, p.Prime ∧ p < 2 ^ k - 1 ∧ Even (kappa (2 ^ k - 1) p)) ∧
      ¬ ∃ p, p.Prime ∧ p < 2 ^ k - 1 ∧ Odd (kappa (2 ^ k - 1) p)) ∧
    ((∃ p, p.Prime ∧ p < 5 ∧ Odd (kappa 5 p)) ∧ ¬ ∃ p, p.Prime ∧ p < 5 ∧ Even (kappa 5 p)) := by
  obtain ⟨h1, h2⟩ := only_one_parity
  refine ⟨fun k hk => ⟨?_, ?_⟩, ⟨2, Nat.prime_two, by norm_num, h2 2 Nat.prime_two (by norm_num)⟩,
    ?_⟩
  · have h4 : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    exact ⟨2, Nat.prime_two, by omega, by rw [h1 k 2 (by omega)]; exact ⟨0, rfl⟩⟩
  · rintro ⟨p, hp, hpn, hodd⟩
    rw [h1 k p hpn.le] at hodd
    exact Nat.not_odd_zero hodd
  · rintro ⟨p, hp, hp5, hev⟩
    exact (Nat.not_even_iff_odd.2 (h2 p hp hp5)) hev

end DigitSums

#print axioms DigitSums.exactly_one_parity
#print axioms DigitSums.both_parities
#print axioms DigitSums.only_one_parity
