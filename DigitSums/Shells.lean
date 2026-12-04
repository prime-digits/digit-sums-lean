import Mathlib

/-!
# Paper IIb, Proposition `prop:shells`: the dyadic shells of the Goldbach count at `2^k`

Paper: `papers/paper-IIb-primes/two_summands_primes.tex`, Proposition `prop:shells`.

For `k ≥ 2`, with `r^odd(2^k)` the number of ordered pairs `(p, q)` of odd primes with
`p + q = 2^k`, `π* = π(2^k) - 1` the number of odd primes below `2^k`, and, for `2 ≤ j ≤ k` and
odd residues `a` modulo `2^{j-1}`,
`w_j(a) = Σ_{p < 2^k odd prime, p ≡ a (2^{j-1})} (-1)^{ε_{j-1}(p)}` (`ε_{j-1}(p)` the binary digit
`j - 1` of `p`) and `(R w_j)(a) = w_j(-a mod 2^{j-1})`:
`r^odd(2^k) = 2^{1-k} (π*)² - Σ_{j=2}^k 2^{j-1-k} ⟨w_j, R w_j⟩` (`prop_shells`).

The identity holds for every finite set `S` of odd numbers below `2^k` in place of the odd primes
(`shells_identity`, in the form `2^k r = 2 (#S)² - Σ_j 2^{j-1} ⟨w_j, R w_j⟩`); primality is not
used. The proof is the paper's telescoping over `j` of the number `E_j` of ordered pairs with
`2^j ∣ p + q`, arranged pair by pair: for odd `p`, `q` with `2^{j-1} ∣ p + q`, the low parts add up
to exactly `2^{j-1}`, so `2^j ∣ p + q` exactly when the digits `j - 1` of `p` and `q` differ; hence
`⟨w_j, R w_j⟩ = E_{j-1} - 2 E_j` (`sign_pair`, `inner_eq_pairs`). The paper states the proposition
for `k ≥ 4`. Not formalized: the second sentence of the proposition (the size of the shells
`j ≤ j_*` under GRH).
-/

namespace DigitSums

open Finset

/-- The signed count `Σ_{p ∈ S, p mod M = a} (-1)^{⌊p/M⌋ mod 2}`; with `M = 2^{j-1}` and
`0 ≤ a < M` this is `w_j(a)`. -/
def wsum (S : Finset ℕ) (M a : ℕ) : ℤ :=
  ∑ p ∈ S.filter (fun p => p % M = a), (-1 : ℤ) ^ (p / M % 2)

/-- `w_j(a)` for a set `S`: `(-1)` to the binary digit `j - 1`, summed over `p ∈ S` with
`p ≡ a (mod 2^{j-1})`. -/
def shellW (S : Finset ℕ) (j a : ℕ) : ℤ := wsum S (2 ^ (j - 1)) a

/-- `⟨w_j, R w_j⟩ = Σ_{a odd mod 2^{j-1}} w_j(a) w_j(-a mod 2^{j-1})`. -/
def shellInner (S : Finset ℕ) (j : ℕ) : ℤ :=
  ∑ a ∈ (range (2 ^ (j - 1))).filter Odd,
    shellW S j a * shellW S j ((2 ^ (j - 1) - a) % 2 ^ (j - 1))

/-- The number of ordered pairs `(p, q) ∈ S²` with `p + q = n`. -/
def pairCount (S : Finset ℕ) (n : ℕ) : ℕ := ((S ×ˢ S).filter (fun pq => pq.1 + pq.2 = n)).card

theorem dvd_add_iff_mod {M p q : ℕ} (hM : 0 < M) : M ∣ p + q ↔ q % M = (M - p % M) % M := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  have hr := Nat.mod_lt p hM
  have hs := Nat.mod_lt q hM
  rcases Nat.eq_zero_or_pos (p % M) with h0 | hpos
  · rw [h0, Nat.sub_zero, Nat.mod_self, zero_add, Nat.mod_eq_of_lt hs]
  · rw [Nat.mod_eq_of_lt (show M - p % M < M by omega)]
    rcases lt_or_ge (p % M + q % M) M with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]; omega

/-- For odd `p` and even `M`, the product of the signs `(-1)^{⌊p/M⌋ mod 2}` and
`(-1)^{⌊q/M⌋ mod 2}` (for `M = 2^{j-1}`, the binary digits `j - 1`), on the pairs with
`M ∣ p + q`, is `[M ∣ p + q] - 2 [2M ∣ p + q]`. -/
theorem sign_pair {M p q : ℕ} (hM : 0 < M) (hMe : 2 ∣ M) (hp : Odd p) :
    (if M ∣ p + q then (-1 : ℤ) ^ (p / M % 2) * (-1) ^ (q / M % 2) else 0) =
      (if M ∣ p + q then 1 else 0) - 2 * (if 2 * M ∣ p + q then 1 else 0) := by
  by_cases hd : M ∣ p + q
  · have h2 : p % M % 2 = 1 := by rw [Nat.mod_mod_of_dvd p hMe]; exact Nat.odd_iff.1 hp
    have hr := Nat.mod_lt p hM
    have hqm := (dvd_add_iff_mod hM).1 hd
    have hsum : p % M + q % M = M := by
      rw [hqm, Nat.mod_eq_of_lt (show M - p % M < M by omega)]; omega
    have hpq : p + q = M * (p / M + q / M + 1) := by
      have e1 := Nat.div_add_mod p M
      have e2 := Nat.div_add_mod q M
      rw [mul_add, mul_add, mul_one]; omega
    have hdiv : 2 * M ∣ p + q ↔ p / M % 2 + q / M % 2 = 1 := by
      rw [hpq, mul_comm 2 M, Nat.mul_dvd_mul_iff_left hM]
      generalize p / M = a
      generalize q / M = b
      omega
    simp only [hd, ↓reduceIte]
    rcases Nat.mod_two_eq_zero_or_one (p / M) with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one (q / M) with hb | hb <;>
      simp [ha, hb, hdiv]
  · have h2 : ¬ 2 * M ∣ p + q := fun h => hd ((dvd_mul_left M 2).trans h)
    simp [hd, h2]

/-- The inner product as a sum over pairs: for even `M` and a set `S` of odd numbers,
`Σ_{a odd < M} w(a) w(-a mod M) = Σ_{p, q ∈ S, M ∣ p + q} (-1)^{ε(p) + ε(q)}`. -/
theorem inner_eq_pairs {S : Finset ℕ} {M : ℕ} (hM : 0 < M) (hMe : 2 ∣ M)
    (hS : ∀ p ∈ S, Odd p) :
    ∑ a ∈ (range M).filter Odd, wsum S M a * wsum S M ((M - a) % M) =
      ∑ p ∈ S, ∑ q ∈ S,
        (if M ∣ p + q then (-1 : ℤ) ^ (p / M % 2) * (-1) ^ (q / M % 2) else 0) := by
  have hq : ∀ p, (∑ q ∈ S,
      if M ∣ p + q then (-1 : ℤ) ^ (p / M % 2) * (-1) ^ (q / M % 2) else 0) =
        (-1 : ℤ) ^ (p / M % 2) * wsum S M ((M - p % M) % M) := by
    intro p
    rw [wsum, mul_sum, sum_filter]
    apply sum_congr rfl; intro q _
    simp only [dvd_add_iff_mod hM]
  rw [sum_congr rfl (fun p _ => hq p)]
  have hmaps : ∀ p ∈ S, p % M ∈ (range M).filter Odd := by
    intro p hp
    simp only [mem_filter, mem_range]
    refine ⟨Nat.mod_lt _ hM, Nat.odd_iff.2 ?_⟩
    rw [Nat.mod_mod_of_dvd p hMe]; exact Nat.odd_iff.1 (hS p hp)
  rw [← sum_fiberwise_of_maps_to hmaps]
  apply sum_congr rfl; intro a _
  rw [show wsum S M a = ∑ p ∈ S.filter (fun p => p % M = a), (-1 : ℤ) ^ (p / M % 2) from rfl,
    sum_mul]
  apply sum_congr rfl; intro p hp
  rw [(mem_filter.1 hp).2]

theorem telescope (E : ℕ → ℤ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Icc 2 k, (2 : ℤ) ^ (j - 1) * (E (j - 1) - 2 * E j) = 2 * E 1 - 2 ^ k * E k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0; simp
    · rw [sum_Icc_succ_top (by omega), ih hpos, Nat.add_sub_cancel]
      ring

/-- **The identity of Proposition `prop:shells`** for any finite set `S` of odd numbers below
`2^k`: `2^k r = 2 (#S)² - Σ_{j=2}^k 2^{j-1} ⟨w_j, R w_j⟩`. -/
theorem shells_identity {S : Finset ℕ} {k : ℕ} (hk : 1 ≤ k) (hS : ∀ p ∈ S, Odd p ∧ p < 2 ^ k) :
    (2 ^ k : ℤ) * pairCount S (2 ^ k) =
      2 * (S.card : ℤ) ^ 2 - ∑ j ∈ Icc 2 k, (2 : ℤ) ^ (j - 1) * shellInner S j := by
  set E : ℕ → ℤ := fun i => ∑ p ∈ S, ∑ q ∈ S, (if 2 ^ i ∣ p + q then (1 : ℤ) else 0) with hE
  have hodd : ∀ p ∈ S, Odd p := fun p hp => (hS p hp).1
  have hinner : ∀ j ∈ Icc 2 k, shellInner S j = E (j - 1) - 2 * E j := by
    intro j hj
    have hj2 : 2 ≤ j := (mem_Icc.1 hj).1
    have hM : 0 < 2 ^ (j - 1) := by positivity
    have hMe : 2 ∣ 2 ^ (j - 1) := dvd_pow_self 2 (by omega)
    have h2M : 2 * 2 ^ (j - 1) = 2 ^ j := by rw [← pow_succ']; congr 1; omega
    rw [shellInner, show (∑ a ∈ (range (2 ^ (j - 1))).filter Odd,
        shellW S j a * shellW S j ((2 ^ (j - 1) - a) % 2 ^ (j - 1))) =
        ∑ a ∈ (range (2 ^ (j - 1))).filter Odd,
          wsum S (2 ^ (j - 1)) a * wsum S (2 ^ (j - 1)) ((2 ^ (j - 1) - a) % 2 ^ (j - 1)) from rfl,
      inner_eq_pairs hM hMe hodd]
    rw [hE]
    simp only
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl; intro p hp
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl; intro q _
    rw [sign_pair hM hMe (hodd p hp), h2M]
  have hE1 : E 1 = (S.card : ℤ) ^ 2 := by
    have : ∀ p ∈ S, ∀ q ∈ S, (if 2 ^ 1 ∣ p + q then (1 : ℤ) else 0) = 1 := by
      intro p hp q hq
      have : 2 ∣ p + q := even_iff_two_dvd.1 ((hodd p hp).add_odd (hodd q hq))
      simp [this]
    rw [hE]; simp only
    rw [sum_congr rfl (fun p hp => sum_congr rfl (fun q hq => this p hp q hq))]
    simp [sq]
  have hEk : E k = pairCount S (2 ^ k) := by
    have key : ∀ p ∈ S, ∀ q ∈ S, (2 ^ k ∣ p + q ↔ p + q = 2 ^ k) := by
      intro p hp q hq
      have h1 := hS p hp
      have h2 := hS q hq
      have hp1 : 1 ≤ p := h1.1.pos
      constructor
      · rintro ⟨c, hc⟩
        generalize (2 : ℕ) ^ k = X at *
        rcases c with _ | _ | c
        · simp at hc; omega
        · simpa using hc
        · have := Nat.mul_le_mul_left X (show 2 ≤ c + 1 + 1 by omega)
          omega
      · intro h; rw [h]
    rw [hE, pairCount, card_filter, sum_product]
    push_cast
    apply sum_congr rfl; intro p hp
    apply sum_congr rfl; intro q hq
    simp only [key p hp q hq]
  rw [sum_congr rfl (fun j hj => by rw [hinner j hj]), telescope E hk, hE1, hEk]
  ring

/-- `π(2^k) - 1` is the number of odd primes below `2^k`, for `k ≥ 2`. -/
theorem primeCounting_sub_one {k : ℕ} (hk : 2 ≤ k) :
    Nat.primeCounting (2 ^ k) - 1 = ((range (2 ^ k)).filter (fun p => p.Prime ∧ Odd p)).card := by
  have h4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hnp : ¬ (2 ^ k).Prime := by
    intro hp
    rcases hp.eq_one_or_self_of_dvd 2 (dvd_pow_self 2 (by omega)) with h | h
    · omega
    · rw [← h] at h4; omega
  have hpc : Nat.primeCounting (2 ^ k) = ((range (2 ^ k)).filter Nat.Prime).card := by
    rw [Nat.primeCounting, ← Nat.primesBelow_card_eq_primeCounting', Nat.primesBelow,
      range_add_one, filter_insert, ite_eq_right hnp]
  have hsplit : (range (2 ^ k)).filter Nat.Prime =
      insert 2 ((range (2 ^ k)).filter (fun p => p.Prime ∧ Odd p)) := by
    ext p
    simp only [mem_filter, mem_range, mem_insert]
    constructor
    · rintro ⟨hp, hpr⟩
      rcases hpr.eq_two_or_odd' with h | h
      · left; exact h
      · right; exact ⟨hp, hpr, h⟩
    · rintro (h | ⟨hp, hpr, _⟩)
      · subst h; exact ⟨by omega, Nat.prime_two⟩
      · exact ⟨hp, hpr⟩
  rw [hpc, hsplit, card_insert_of_notMem]
  · rfl
  · simp only [mem_filter, not_and]
    intro _ _ h; exact (Nat.not_odd_iff_even.2 even_two) h

/-- **Proposition `prop:shells`** (the identity): for `k ≥ 2`, with `r^odd(2^k)` the number of
ordered pairs of odd primes with `p + q = 2^k`, `π* = π(2^k) - 1`, and `w_j`, `R w_j` formed over
the odd primes below `2^k`,
`r^odd(2^k) = 2^{1-k} (π*)² - Σ_{j=2}^k 2^{j-1-k} ⟨w_j, R w_j⟩`. -/
theorem prop_shells {k : ℕ} (hk : 2 ≤ k) :
    (({pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧ Odd pq.1 ∧ Odd pq.2 ∧ pq.1 + pq.2 = 2 ^ k}.ncard :
        ℕ) : ℚ) =
      (2 : ℚ) ^ (1 - (k : ℤ)) * ((Nat.primeCounting (2 ^ k) - 1 : ℕ) : ℚ) ^ 2 -
        ∑ j ∈ Icc 2 k, (2 : ℚ) ^ ((j : ℤ) - 1 - k) *
          (shellInner ((range (2 ^ k)).filter (fun p => p.Prime ∧ Odd p)) j : ℚ) := by
  set S := (range (2 ^ k)).filter (fun p => p.Prime ∧ Odd p) with hSdef
  have hS : ∀ p ∈ S, Odd p ∧ p < 2 ^ k := by
    intro p hp; simp only [hSdef, mem_filter, mem_range] at hp; exact ⟨hp.2.2, hp.1⟩
  have hset : {pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧ Odd pq.1 ∧ Odd pq.2 ∧ pq.1 + pq.2 = 2 ^ k} =
      ↑((S ×ˢ S).filter (fun pq => pq.1 + pq.2 = 2 ^ k)) := by
    ext ⟨p, q⟩
    simp only [Set.mem_ofPred_eq, coe_filter, mem_product, hSdef, mem_filter, mem_range]
    constructor
    · rintro ⟨hp, hq, hpo, hqo, hs⟩
      have := hp.two_le; have := hq.two_le
      exact ⟨⟨⟨by omega, hp, hpo⟩, ⟨by omega, hq, hqo⟩⟩, hs⟩
    · rintro ⟨⟨⟨_, hp, hpo⟩, ⟨_, hq, hqo⟩⟩, hs⟩
      exact ⟨hp, hq, hpo, hqo, hs⟩
  rw [hset, Set.ncard_coe_finset, primeCounting_sub_one hk]
  have hid := shells_identity (by omega : 1 ≤ k) hS
  have hidQ : (2 ^ k : ℚ) * (pairCount S (2 ^ k) : ℚ) =
      2 * (S.card : ℚ) ^ 2 - ∑ j ∈ Icc 2 k, (2 : ℚ) ^ (j - 1) * (shellInner S j : ℚ) := by
    exact_mod_cast hid
  have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
  have hz1 : (2 : ℚ) ^ (1 - (k : ℤ)) = 2 / 2 ^ k := by
    rw [zpow_sub₀ two_ne_zero, zpow_one, zpow_natCast]
  have hzj : ∀ j ∈ Icc 2 k, (2 : ℚ) ^ ((j : ℤ) - 1 - k) = 2 ^ (j - 1) / 2 ^ k := by
    intro j hj
    have hj1 : 1 ≤ j := by have := (mem_Icc.1 hj).1; omega
    rw [show (j : ℤ) - 1 - k = ((j - 1 : ℕ) : ℤ) - k by rw [Nat.cast_sub hj1]; push_cast; ring,
      zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]
  rw [hz1, sum_congr rfl (fun j hj => by rw [hzj j hj])]
  unfold pairCount at hidQ
  field_simp
  rw [← sum_div] at *
  field_simp
  linear_combination hidQ

end DigitSums

#print axioms DigitSums.shells_identity
#print axioms DigitSums.prop_shells
