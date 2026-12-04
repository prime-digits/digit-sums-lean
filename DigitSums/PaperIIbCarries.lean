import DigitSums.BothParities
import DigitSums.LemmaA2

/-!
# Paper IIb: the number of carries below a power of 2, and (eq:kappasmall)

Paper: `papers/paper-IIb-primes/two_summands_primes.tex`, Section 4.2 ("Both parities occur, for
every `n`"), equation (eq:kappasmall), and the remark on `n = 2^k`.

* `s_add_s_two_pow_sub`: for odd `b'` and `2^v b' < 2^z`, `s(2^v b') + s(2^z - 2^v b') = z - v + 1`:
  the addition `b + (2^z - b)` carries exactly at the positions `v_2(b), …, z - 1`.
* `kappa_two_pow`: `κ(2^k, 2^v u') = k - v` for odd `u'` with `2^v u' < 2^k`; in particular
  `κ(2^k, p) = k` for odd `p < 2^k` (`kappa_two_pow_odd`).
* `kappa_small`: (eq:kappasmall) in general: for `n = A 2^{j+z} + 2^j - 1` with `A` odd and
  `u = 2^j b + c`, `0 ≤ c < 2^j`, `b = 2^v b'` with `b'` odd and `b < 2^z`: `κ(n, u) = z - v`.
  (`BothParities.lean` had this only for `b = 1, 2, 3`.)
-/

namespace DigitSums

/-- `s(2^v b') + s(2^z - 2^v b') = z - v + 1` for odd `b'`. -/
theorem s_add_s_two_pow_sub {z v b' : ℕ} (hb' : b' % 2 = 1) (hb : 2 ^ v * b' < 2 ^ z) :
    s (2 ^ v * b') + s (2 ^ z - 2 ^ v * b') = z - v + 1 := by
  have hb1 : 1 ≤ b' := by omega
  have hvz : v < z := by
    by_contra h
    push Not at h
    have : 2 ^ z ≤ 2 ^ v * b' :=
      (Nat.pow_le_pow_right (by norm_num) h).trans (Nat.le_mul_of_pos_right _ hb1)
    omega
  obtain ⟨m, hm⟩ : ∃ m, z = v + m := ⟨z - v, by omega⟩
  subst hm
  have hb'm : b' < 2 ^ m := by
    rw [pow_add] at hb
    exact lt_of_mul_lt_mul_left hb (Nat.zero_le _)
  have e1 : 2 ^ (v + m) - 2 ^ v * b' = (2 ^ m - 1 - (b' - 1)) * 2 ^ v := by
    rw [pow_add, show 2 ^ m - 1 - (b' - 1) = 2 ^ m - b' by omega, Nat.sub_mul, mul_comm (2 ^ m),
      mul_comm b']
  rw [e1, mul_comm (2 ^ v) b', s_mul_two_pow, s_mul_two_pow]
  have hc := s_complement (m := m) (c := b' - 1) (by omega)
  have hp := s_pred_of_odd (B := b') (Nat.odd_iff.2 hb')
  omega

theorem s_two_pow' : ∀ k : ℕ, s (2 ^ k) = 1
  | 0 => s_one
  | k + 1 => by rw [pow_succ', s_two_mul, s_two_pow' k]

/-- **`κ(2^k, u) = k - v_2(u)`**: for odd `u'` with `2^v u' < 2^k`. -/
theorem kappa_two_pow {k v u' : ℕ} (hu' : u' % 2 = 1) (hu : 2 ^ v * u' < 2 ^ k) :
    kappa (2 ^ k) (2 ^ v * u') = k - v := by
  have h := s_add_s_two_pow_sub hu' hu
  unfold kappa
  rw [s_two_pow']
  omega

/-- `κ(2^k, p) = k` for odd `p < 2^k`: so `p + q = 2^k` with `p, q` odd has `k` carries, and
`s(p) + s(q) = k + 1`. -/
theorem kappa_two_pow_odd {k p : ℕ} (hp : p % 2 = 1) (hpk : p < 2 ^ k) : kappa (2 ^ k) p = k := by
  have := kappa_two_pow (v := 0) (k := k) (u' := p) hp (by simpa using hpk)
  simpa using this

/-- **(eq:kappasmall)**: `κ(n, u) = z - v_2(b)` for `n = A 2^{j+z} + 2^j - 1` (`A` odd),
`u = 2^j b + c`, `c < 2^j`, `b = 2^v b'` (`b'` odd), `b < 2^z`. -/
theorem kappa_small {A j z v b' c : ℕ} (hA : Odd A) (hc : c < 2 ^ j) (hb' : b' % 2 = 1)
    (hb : 2 ^ v * b' < 2 ^ z) :
    kappa (A * 2 ^ (j + z) + 2 ^ j - 1) (2 ^ j * (2 ^ v * b') + c) = z - v := by
  have hb1 : 1 ≤ 2 ^ v * b' := Nat.mul_pos (Nat.two_pow_pos v) (by omega)
  rw [kappa_shape hA hc hb1 hb]
  have := s_add_s_two_pow_sub hb' hb
  omega

end DigitSums

#print axioms DigitSums.s_add_s_two_pow_sub
#print axioms DigitSums.kappa_two_pow
#print axioms DigitSums.kappa_two_pow_odd
#print axioms DigitSums.kappa_small
