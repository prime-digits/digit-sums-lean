import DigitSums.Classification

/-!
# The quantitative part of Paper IIa, Section 2

Paper: `papers/paper-IIa-elementary/two_summands_elementary.tex`.

This file adds to `Classification.lean` the lower bounds of Lemma 3 (b),
`N^{(d)}(M) ≥ 2^L / (32 √L)`, and of Theorem 1 (i), `N_4(n) ≥ n / (128 √L)`, together with the
counting form of Lemma 2 that they rest on.

Method. Instead of probabilities we count the `x < 2^n` by the state of the chain after `n`
positions: the carry `c_n`, the parity of `V_n = #{1 ≤ j ≤ n : c_j = 1}`, the number `U_n` of stuck
positions below `n`, and the signed sum `D_n` of the stuck bits. Adding the digit at position `n`
changes the state by one step of the chain (`count_succ`). From this:

* `R_mul_two_pow` : given `c_n` and `U_n = u`, the number of `x` with `D_n = δ` is the binomial
  count `B u δ` times `2^{-u}` times the number of `x` with that `c_n` and `U_n` (this is the
  counting content of Lemma 1 (d) that the proof uses: the stuck bits are independent and uniform
  given the carries);
* `P_lower` (Lemma 2, counting form, for any `L` whose top digit is `1` with a `0` below it, counted
  with `V_L`) and `parity_count` (Lemma 2 with the paper's hypotheses `M ≥ 2`, `M ≠ 2^k - 1`,
  `L = L(M)`): `#{x < 2^L : c_L = 0, W ≡ π (mod 2)} ≥ 2^L / 16`;
* `four_pow_le_B_sq` (`(eq:binom)` in the form `4^U ≤ 4 L B(U, d)^2`, with `B_choose`);
* `Nd_ge`, `Nd_ge'` (Lemma 3 (b)) and `N4_ge` (Theorem 1 (i), lower bound);
* `lemma_count` and `theorem_F_i`: Lemma 3 and Theorem 1 (i) stated as in the paper.
-/

namespace DigitSums

open Finset

/-! ### The state of the chain after `n` positions -/

/-- `V_n`: the number of `j ∈ {1, …, n}` with `c_j = 1`. -/
def V (M x n : ℕ) : ℕ := ∑ j ∈ Ico 1 (n + 1), if carry M x j = 1 then 1 else 0

/-- `D_n`: the sum of `2 ε_j - 1` over the stuck positions `j < n`. -/
def Dst (M x n : ℕ) : ℤ :=
  ∑ j ∈ range n, if carry M x j ≠ bit M j then 2 * (bit x j : ℤ) - 1 else 0

theorem U_eq_sum (M x n : ℕ) :
    U M x n = ∑ j ∈ range n, if carry M x j ≠ bit M j then 1 else 0 := by
  rw [U, card_eq_sum_ones, sum_filter]

theorem Dst_eq_filter (M x n : ℕ) :
    Dst M x n =
      ∑ j ∈ (range n).filter (fun j => carry M x j ≠ bit M j), (2 * (bit x j : ℤ) - 1) := by
  rw [Dst, sum_filter]

/-- If `c_L = 0` then `V_L = W`. -/
theorem V_eq_W {M x L : ℕ} (h : carry M x L = 0) : V M x L = W M x L := by
  rw [W, card_eq_sum_ones, sum_filter, V]
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  · rw [sum_Ico_succ_top (by omega), h]
    simp

/-- The carry after one more position. -/
def stepC (m c ε : ℕ) : ℕ := if c = m then ε else c

section transition

variable {M x n ε : ℕ}

theorem bit_add_two_pow_mul_lt (hx : x < 2 ^ n) {i : ℕ} (hi : i < n) :
    bit (x + 2 ^ n * ε) i = bit x i := by
  rw [← bit_mod_two_pow (x := x + 2 ^ n * ε) hi, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hx]

theorem bit_add_two_pow_mul_self (hx : x < 2 ^ n) (hε : ε ≤ 1) :
    bit (x + 2 ^ n * ε) n = ε := by
  have hp : 0 < 2 ^ n := by positivity
  rw [bit, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx]
  omega

theorem carry_add_two_pow_mul (hx : x < 2 ^ n) {j : ℕ} (hj : j ≤ n) :
    carry M (x + 2 ^ n * ε) j = carry M x j :=
  carry_congr_of_free_bits (L := n) (fun _i hi _ => bit_add_two_pow_mul_lt hx hi) j hj

theorem carry_add_two_pow_mul_succ (hx : x < 2 ^ n) (hε : ε ≤ 1) :
    carry M (x + 2 ^ n * ε) (n + 1) = stepC (bit M n) (carry M x n) ε := by
  simp only [carry, stepC, carry_add_two_pow_mul hx le_rfl, bit_add_two_pow_mul_self hx hε]

theorem V_add_two_pow_mul_succ (hx : x < 2 ^ n) (hε : ε ≤ 1) :
    V M (x + 2 ^ n * ε) (n + 1) =
      V M x n + if stepC (bit M n) (carry M x n) ε = 1 then 1 else 0 := by
  rw [V, sum_Ico_succ_top (by omega), carry_add_two_pow_mul_succ hx hε, V]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [carry_add_two_pow_mul hx (by simp at hj; omega)]

theorem U_add_two_pow_mul_succ (hx : x < 2 ^ n) :
    U M (x + 2 ^ n * ε) (n + 1) = U M x n + if carry M x n ≠ bit M n then 1 else 0 := by
  rw [U_eq_sum, sum_range_succ, U_eq_sum, carry_add_two_pow_mul hx le_rfl]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [carry_add_two_pow_mul hx (by simp at hj; omega)]

theorem Dst_add_two_pow_mul_succ (hx : x < 2 ^ n) (hε : ε ≤ 1) :
    Dst M (x + 2 ^ n * ε) (n + 1) =
      Dst M x n + if carry M x n ≠ bit M n then 2 * (ε : ℤ) - 1 else 0 := by
  rw [Dst, sum_range_succ, Dst, carry_add_two_pow_mul hx le_rfl, bit_add_two_pow_mul_self hx hε]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hj' : j < n := by simpa using hj
  rw [carry_add_two_pow_mul hx hj'.le, bit_add_two_pow_mul_lt hx hj']

end transition

/-- Splitting `x < 2^(n+1)` by its top digit. -/
theorem card_filter_range_two_pow_succ (n : ℕ) (F : ℕ → Prop) [DecidablePred F] :
    ((range (2 ^ (n + 1))).filter F).card =
      ((range (2 ^ n)).filter (fun x => F (x + 2 ^ n * 0))).card +
        ((range (2 ^ n)).filter (fun x => F (x + 2 ^ n * 1))).card := by
  simp only [card_eq_sum_ones, sum_filter, mul_zero, add_zero, mul_one]
  rw [pow_succ, mul_two, sum_range_add]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [add_comm]

/-- One step of the chain, for counting: a condition on the state after `n + 1` positions is
counted through the state after `n` positions and the digit `ε` at position `n`. -/
theorem count_succ (M n : ℕ) (F : ℕ → ℕ → ℕ → ℤ → Prop) [∀ a b c d, Decidable (F a b c d)] :
    ((range (2 ^ (n + 1))).filter
        (fun y => F (carry M y (n + 1)) (V M y (n + 1)) (U M y (n + 1)) (Dst M y (n + 1)))).card =
      ∑ ε ∈ range 2, ((range (2 ^ n)).filter (fun x =>
        F (stepC (bit M n) (carry M x n) ε)
          (V M x n + if stepC (bit M n) (carry M x n) ε = 1 then 1 else 0)
          (U M x n + if carry M x n ≠ bit M n then 1 else 0)
          (Dst M x n + if carry M x n ≠ bit M n then 2 * (ε : ℤ) - 1 else 0))).card := by
  rw [card_filter_range_two_pow_succ, sum_range_succ, sum_range_one]
  congr 1
  · apply congrArg card
    apply filter_congr
    intro x hx
    have hx' : x < 2 ^ n := by simpa using hx
    rw [carry_add_two_pow_mul_succ hx' (by norm_num), V_add_two_pow_mul_succ hx' (by norm_num),
      U_add_two_pow_mul_succ hx', Dst_add_two_pow_mul_succ hx' (by norm_num)]
  · apply congrArg card
    apply filter_congr
    intro x hx
    have hx' : x < 2 ^ n := by simpa using hx
    rw [carry_add_two_pow_mul_succ hx' le_rfl, V_add_two_pow_mul_succ hx' le_rfl,
      U_add_two_pow_mul_succ hx', Dst_add_two_pow_mul_succ hx' le_rfl]

/-- Splitting a count by the carry `c_n ∈ {0, 1}`. -/
theorem card_split_carry (M n N : ℕ) (G : ℕ → Prop) [DecidablePred G] :
    ((range N).filter G).card =
      ((range N).filter (fun x => carry M x n = 0 ∧ G x)).card +
        ((range N).filter (fun x => carry M x n = 1 ∧ G x)).card := by
  rw [← card_union_of_disjoint]
  · rw [← filter_or]
    apply congrArg card
    apply filter_congr
    intro x _
    have := carry_le_one M x n
    constructor
    · intro h
      rcases (by omega : carry M x n = 0 ∨ carry M x n = 1) with h' | h'
      · exact Or.inl ⟨h', h⟩
      · exact Or.inr ⟨h', h⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  · rw [disjoint_filter]
    rintro x - ⟨h1, -⟩ ⟨h2, -⟩
    omega

/-! ### Lemma 2, counting form -/

/-- `P n c v = #{x < 2^n : c_n = c, V_n % 2 = v}` (used with `v < 2`). -/
def P (M n c v : ℕ) : ℕ :=
  ((range (2 ^ n)).filter (fun x => carry M x n = c ∧ V M x n % 2 = v)).card

theorem P_succ (M n c v : ℕ) :
    P M (n + 1) c v =
      ((range (2 ^ n)).filter (fun x => stepC (bit M n) (carry M x n) 0 = c ∧
        (V M x n + if stepC (bit M n) (carry M x n) 0 = 1 then 1 else 0) % 2 = v)).card +
      ((range (2 ^ n)).filter (fun x => stepC (bit M n) (carry M x n) 1 = c ∧
        (V M x n + if stepC (bit M n) (carry M x n) 1 = 1 then 1 else 0) % 2 = v)).card := by
  have h := count_succ M n (fun a b _ _ => a = c ∧ b % 2 = v)
  rw [P, h, sum_range_succ, sum_range_one]

theorem P_split (M n v : ℕ) :
    ((range (2 ^ n)).filter (fun x => V M x n % 2 = v)).card = P M n 0 v + P M n 1 v := by
  rw [card_split_carry M n]
  rfl

theorem P_total (M n : ℕ) : P M n 0 0 + P M n 0 1 + P M n 1 0 + P M n 1 1 = 2 ^ n := by
  have h0 := P_split M n 0
  have h1 := P_split M n 1
  have := card_filter_add_card_filter_not (s := range (2 ^ n)) (fun x => V M x n % 2 = 0)
  have e : ((range (2 ^ n)).filter (fun x => ¬ V M x n % 2 = 0)) =
      (range (2 ^ n)).filter (fun x => V M x n % 2 = 1) := by
    apply filter_congr; intro x _; omega
  rw [e, card_range] at this
  omega

theorem P_zero_zero_zero (M : ℕ) : P M 0 0 0 = 1 := by
  simp [P, V]

/-- A zero digit keeps `#{c = 0}` fixed. -/
theorem P_succ_zero_of_bit_zero {M n : ℕ} (hm : bit M n = 0) (v : ℕ) :
    P M (n + 1) 0 v = P M n 0 v := by
  rw [P_succ, hm]
  have e1 : ((range (2 ^ n)).filter (fun x => stepC 0 (carry M x n) 0 = 0 ∧
      (V M x n + if stepC 0 (carry M x n) 0 = 1 then 1 else 0) % 2 = v)) =
      (range (2 ^ n)).filter (fun x => carry M x n = 0 ∧ V M x n % 2 = v) := by
    apply filter_congr; intro x _
    have := carry_le_one M x n
    rcases (by omega : carry M x n = 0 ∨ carry M x n = 1) with h | h <;> simp [h, stepC]
  have e2 : ((range (2 ^ n)).filter (fun x => stepC 0 (carry M x n) 1 = 0 ∧
      (V M x n + if stepC 0 (carry M x n) 1 = 1 then 1 else 0) % 2 = v)) = ∅ := by
    rw [filter_eq_empty_iff]; intro x _
    have := carry_le_one M x n
    rcases (by omega : carry M x n = 0 ∨ carry M x n = 1) with h | h <;> simp [h, stepC]
  rw [e1, e2, card_empty, add_zero]
  rfl

/-- A zero digit: `#{c = 1}` collects every `x` with carry 0 and digit 1, and every `x` with
carry 1, with the parity of `V` changed. -/
theorem P_succ_one_of_bit_zero {M n v : ℕ} (hm : bit M n = 0) (hv : v < 2) :
    P M (n + 1) 1 v = P M n 0 (1 - v) + 2 * P M n 1 (1 - v) := by
  rw [P_succ, hm]
  have e1 : ((range (2 ^ n)).filter (fun x => stepC 0 (carry M x n) 0 = 1 ∧
      (V M x n + if stepC 0 (carry M x n) 0 = 1 then 1 else 0) % 2 = v)) =
      (range (2 ^ n)).filter (fun x => carry M x n = 1 ∧ V M x n % 2 = 1 - v) := by
    apply filter_congr; intro x _
    have := carry_le_one M x n
    rcases (by omega : carry M x n = 0 ∨ carry M x n = 1) with h | h <;> simp [h, stepC]; omega
  have e2 : ((range (2 ^ n)).filter (fun x => stepC 0 (carry M x n) 1 = 1 ∧
      (V M x n + if stepC 0 (carry M x n) 1 = 1 then 1 else 0) % 2 = v)) =
      (range (2 ^ n)).filter (fun x => V M x n % 2 = 1 - v) := by
    apply filter_congr; intro x _
    have := carry_le_one M x n
    rcases (by omega : carry M x n = 0 ∨ carry M x n = 1) with h | h <;> simp [h, stepC] <;> omega
  rw [e1, e2, P_split]
  simp only [P]
  ring

/-- A one digit: `#{c = 0}` collects every `x` with carry 0, and every `x` with carry 1 and
digit 0. -/
theorem P_succ_zero_of_bit_one {M n : ℕ} (hm : bit M n = 1) (v : ℕ) :
    P M (n + 1) 0 v = 2 * P M n 0 v + P M n 1 v := by
  rw [P_succ, hm]
  have e1 : ((range (2 ^ n)).filter (fun x => stepC 1 (carry M x n) 0 = 0 ∧
      (V M x n + if stepC 1 (carry M x n) 0 = 1 then 1 else 0) % 2 = v)) =
      (range (2 ^ n)).filter (fun x => V M x n % 2 = v) := by
    apply filter_congr; intro x _
    have := carry_le_one M x n
    rcases (by omega : carry M x n = 0 ∨ carry M x n = 1) with h | h <;> simp [h, stepC]
  have e2 : ((range (2 ^ n)).filter (fun x => stepC 1 (carry M x n) 1 = 0 ∧
      (V M x n + if stepC 1 (carry M x n) 1 = 1 then 1 else 0) % 2 = v)) =
      (range (2 ^ n)).filter (fun x => carry M x n = 0 ∧ V M x n % 2 = v) := by
    apply filter_congr; intro x _
    have := carry_le_one M x n
    rcases (by omega : carry M x n = 0 ∨ carry M x n = 1) with h | h <;> simp [h, stepC]
  rw [e1, e2, P_split]
  simp only [P]
  ring

/-- A one digit: `#{c = 1}` is the set of `x` with carry 1 and digit 1, with the parity changed. -/
theorem P_succ_one_of_bit_one {M n v : ℕ} (hm : bit M n = 1) (hv : v < 2) :
    P M (n + 1) 1 v = P M n 1 (1 - v) := by
  rw [P_succ, hm]
  have e1 : ((range (2 ^ n)).filter (fun x => stepC 1 (carry M x n) 0 = 1 ∧
      (V M x n + if stepC 1 (carry M x n) 0 = 1 then 1 else 0) % 2 = v)) = ∅ := by
    rw [filter_eq_empty_iff]; intro x _
    have := carry_le_one M x n
    rcases (by omega : carry M x n = 0 ∨ carry M x n = 1) with h | h <;> simp [h, stepC]
  have e2 : ((range (2 ^ n)).filter (fun x => stepC 1 (carry M x n) 1 = 1 ∧
      (V M x n + if stepC 1 (carry M x n) 1 = 1 then 1 else 0) % 2 = v)) =
      (range (2 ^ n)).filter (fun x => carry M x n = 1 ∧ V M x n % 2 = 1 - v) := by
    apply filter_congr; intro x _
    have := carry_le_one M x n
    rcases (by omega : carry M x n = 0 ∨ carry M x n = 1) with h | h <;> simp [h, stepC]; omega
  rw [e1, e2, card_empty, zero_add]
  rfl

/-- Along a block of digits `1`, `#{c = 0}` at least doubles at each position. -/
theorem P_ones_iter {M a : ℕ} (v : ℕ) : ∀ k, (∀ j, a ≤ j → j < a + k → bit M j = 1) →
    2 ^ k * P M a 0 v ≤ P M (a + k) 0 v := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro h
    have ih := ih (fun j h1 h2 => h j h1 (by omega))
    rw [← add_assoc, P_succ_zero_of_bit_one (h (a + k) (by omega) (by omega)), pow_succ]
    nlinarith

/-- Along a block of digits `0`, `#{c = 0}` does not change. -/
theorem P_zeros_zero {M a : ℕ} (v : ℕ) : ∀ k, (∀ j, a ≤ j → j < a + k → bit M j = 0) →
    P M (a + k) 0 v = P M a 0 v := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro h
    rw [← add_assoc, P_succ_zero_of_bit_zero (h (a + k) (by omega) (by omega)),
      ih (fun j h1 h2 => h j h1 (by omega))]

/-- After `k ≥ 2` digits `0` starting from position `a`, the carry is `1` with either parity of
`V` for at least `2^(k-2) (2 P_a(0, v+k) + P_a(0, v+k+1))` values of `x` (the carry became `1` at
the first or at the second position of the block). -/
theorem P_zeros_one {M a : ℕ} : ∀ k, 2 ≤ k → (∀ j, a ≤ j → j < a + k → bit M j = 0) →
    ∀ v < 2, 2 ^ (k - 2) * (2 * P M a 0 ((v + k) % 2) + P M a 0 ((v + k + 1) % 2)) ≤
      P M (a + k) 1 v := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro h v hv
    have h0 := h a le_rfl (by omega)
    have h1 := h (a + 1) (by omega) (by omega)
    rw [show a + 2 = a + 1 + 1 by ring, P_succ_one_of_bit_zero h1 hv,
      P_succ_zero_of_bit_zero h0, P_succ_one_of_bit_zero h0 (by omega),
      show (v + 2) % 2 = 1 - (1 - v) by omega, show (v + 2 + 1) % 2 = 1 - v by omega]
    simp only [Nat.sub_self, pow_zero, one_mul]
    omega
  | succ k hk ih =>
    intro h v hv
    have hk1 := h (a + k) (by omega) (by omega)
    have ih := ih (fun j h1 h2 => h j h1 (by omega)) (1 - v) (by omega)
    rw [show a + (k + 1) = a + k + 1 by ring, P_succ_one_of_bit_zero hk1 hv,
      P_zeros_zero (1 - v) k (fun j h1 h2 => h j h1 (by omega))]
    rw [show (1 - v + k) % 2 = (v + (k + 1)) % 2 by omega,
      show (1 - v + k + 1) % 2 = (v + (k + 1) + 1) % 2 by omega] at ih
    rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ]
    nlinarith

/-- Before the block of zeros: `c = 0` for at least half of the `x`. -/
theorem P_prefix {M z₀ : ℕ} (h : z₀ = 0 ∨ bit M (z₀ - 1) = 1) :
    2 ^ z₀ ≤ 2 * (P M z₀ 0 0 + P M z₀ 0 1) := by
  rcases Nat.eq_zero_or_pos z₀ with h0 | h0
  · subst h0; rw [P_zero_zero_zero]; omega
  · obtain ⟨w, rfl⟩ : ∃ w, z₀ = w + 1 := ⟨z₀ - 1, by omega⟩
    replace h := h.resolve_left (by omega)
    simp only [Nat.add_sub_cancel] at h
    rw [P_succ_zero_of_bit_one h, P_succ_zero_of_bit_one h, pow_succ]
    have := P_total M w
    omega

/-- **Lemma 2** (`lem:parity`), counting form. If the top digit of `M` below `L` is `1` and some
digit below `L - 1` is `0`, then for each parity `v`, at least `2^L / 16` of the `x < 2^L` have
`c_L = 0` and `V_L ≡ v (mod 2)`. -/
theorem P_lower {M L v : ℕ} (hv : v < 2) (htop : bit M (L - 1) = 1)
    (hz : ∃ j, j + 2 ≤ L ∧ bit M j = 0) : 2 ^ L ≤ 16 * P M L 0 v := by
  classical
  obtain ⟨j, hjL, hj⟩ := hz
  set z := Nat.findGreatest (fun j => bit M j = 0) (L - 2) with hzdef
  have hz0 : bit M z = 0 := Nat.findGreatest_spec (P := fun j => bit M j = 0) (by omega) hj
  have hzle : z ≤ L - 2 := Nat.findGreatest_le _
  have hones : ∀ i, z < i → i < L → bit M i = 1 := by
    intro i h1 h2
    rcases (by omega : i ≤ L - 2 ∨ i = L - 1) with h3 | h3
    · have := Nat.findGreatest_is_greatest (P := fun j => bit M j = 0) h1 h3
      have := bit_le_one M i
      omega
    · rw [h3]; exact htop
  rcases (by omega : z + 3 ≤ L ∨ z + 2 = L) with hr | hr
  · -- at least two digits `1` above the top zero
    obtain ⟨k, hk⟩ : ∃ k, L = z + 3 + k := ⟨L - z - 3, by omega⟩
    have h1 := hones (z + 1) (by omega) (by omega)
    have h2 := hones (z + 2) (by omega) (by omega)
    have hiter := P_ones_iter (M := M) (a := z + 3) v k
      (fun i hi1 hi2 => hones i (by omega) (by omega))
    have e3 : P M (z + 3) 0 v = 4 * P M (z + 1) 0 v + 2 * P M (z + 1) 1 v
        + P M (z + 1) 1 (1 - v) := by
      rw [show z + 3 = z + 1 + 1 + 1 by ring, P_succ_zero_of_bit_one h2,
        P_succ_one_of_bit_one h1 hv, P_succ_zero_of_bit_one h1]
      ring
    rw [P_succ_zero_of_bit_zero hz0, P_succ_one_of_bit_zero hz0 hv,
      P_succ_one_of_bit_zero hz0 (by omega), show 1 - (1 - v) = v by omega] at e3
    have htot := P_total M z
    have hP3 : 2 * 2 ^ z ≤ P M (z + 3) 0 v := by
      rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> simp at e3 <;> omega
    rw [← hk] at hiter
    rw [hk, pow_add, pow_add, ← hk]
    have : 2 ^ k * (2 * 2 ^ z) ≤ 2 ^ k * P M (z + 3) 0 v := Nat.mul_le_mul_left _ hP3
    nlinarith
  · -- exactly one digit `1` above the top zero: look at the whole block of zeros below it
    have hex : ∃ j, j ≤ z ∧ ∀ i, j ≤ i → i ≤ z → bit M i = 0 :=
      ⟨z, le_rfl, fun i h1 h2 => by rw [show i = z by omega]; exact hz0⟩
    set z₀ := Nat.find hex with hz₀def
    obtain ⟨hz₀le, hzeros⟩ := Nat.find_spec hex
    have hpre : z₀ = 0 ∨ bit M (z₀ - 1) = 1 := by
      rcases Nat.eq_zero_or_pos z₀ with h | h
      · exact Or.inl h
      · right
        have hmin := Nat.find_min hex (show z₀ - 1 < z₀ by omega)
        have := bit_le_one M (z₀ - 1)
        by_contra hne
        apply hmin
        refine ⟨by omega, fun i h1 h2 => ?_⟩
        rcases (by omega : i = z₀ - 1 ∨ z₀ ≤ i) with h3 | h3
        · rw [h3]; omega
        · exact hzeros i h3 h2
    obtain ⟨b, hb⟩ : ∃ b, z + 1 = z₀ + b := ⟨z + 1 - z₀, by omega⟩
    have hzb : ∀ i, z₀ ≤ i → i < z₀ + b → bit M i = 0 :=
      fun i h1 h2 => hzeros i h1 (by omega)
    have htop' : bit M (z + 1) = 1 := hones (z + 1) (by omega) (by omega)
    have hfin : P M L 0 v = 2 * P M z₀ 0 v + P M (z₀ + b) 1 v := by
      rw [show L = z + 1 + 1 by omega, P_succ_zero_of_bit_one htop', hb,
        P_zeros_zero v b hzb]
    have hpref := P_prefix hpre
    rw [hfin, show L = z₀ + b + 1 by omega]
    rcases (by omega : b = 1 ∨ 2 ≤ b) with rfl | hb2
    · have e := P_succ_one_of_bit_zero (hzb z₀ le_rfl (by omega)) hv
      rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> simp at e <;>
        rw [pow_succ, pow_succ] <;> omega
    · have hz1 := P_zeros_one b hb2 hzb v hv
      have hpair : P M z₀ 0 ((v + b) % 2) + P M z₀ 0 ((v + b + 1) % 2)
          = P M z₀ 0 0 + P M z₀ 0 1 := by
        rcases Nat.mod_two_eq_zero_or_one (v + b) with h | h
        · rw [h, show (v + b + 1) % 2 = 1 by omega]
        · rw [h, show (v + b + 1) % 2 = 0 by omega, add_comm]
      obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b - 2, by omega⟩
      simp only [show c + 2 - 2 = c by omega] at hz1
      rw [show z₀ + (c + 2) + 1 = z₀ + c + 3 by ring, pow_add, pow_add]
      have hc : 2 ^ c * 2 ^ z₀ ≤ 2 ^ c * (2 * (P M z₀ 0 0 + P M z₀ 0 1)) :=
        Nat.mul_le_mul_left _ hpref
      have hp2 : 2 ^ c * (P M z₀ 0 ((v + (c + 2)) % 2) + P M z₀ 0 ((v + (c + 2) + 1) % 2))
          = 2 ^ c * (P M z₀ 0 0 + P M z₀ 0 1) := by rw [hpair]
      have hA : 0 ≤ 2 ^ c * P M z₀ 0 ((v + (c + 2)) % 2) := Nat.zero_le _
      nlinarith

/-! ### Given the carries, the stuck bits are independent and uniform (Lemma 1 (d), counted) -/

/-- `Q n c u = #{x < 2^n : c_n = c, U_n = u}`. -/
def Q (M n c u : ℕ) : ℕ :=
  ((range (2 ^ n)).filter (fun x => carry M x n = c ∧ U M x n = u)).card

/-- `R n c u δ = #{x < 2^n : c_n = c, U_n = u, D_n = δ}`. -/
def R (M n c u : ℕ) (δ : ℤ) : ℕ :=
  ((range (2 ^ n)).filter (fun x => carry M x n = c ∧ U M x n = u ∧ Dst M x n = δ)).card

/-- `B u δ`: the number of sign sequences of length `u` with sum `δ`. -/
def B : ℕ → ℤ → ℕ
  | 0, δ => if δ = 0 then 1 else 0
  | u + 1, δ => B u (δ - 1) + B u (δ + 1)

theorem R_succ (M n c u : ℕ) (δ : ℤ) (hc : c ≤ 1) :
    R M (n + 1) c u δ = R M n (bit M n) u δ +
      (if c ≠ bit M n ∧ 1 ≤ u then R M n c (u - 1) (δ + 1) + R M n c (u - 1) (δ - 1) else 0) := by
  have h := count_succ M n (fun a _ b d => a = c ∧ b = u ∧ d = δ)
  rw [R, h, sum_range_succ, sum_range_one]
  simp only [R, card_filter]
  have hm := bit_le_one M n
  by_cases hcu : c ≠ bit M n ∧ 1 ≤ u
  · rw [ite_eq_left hcu, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    have := carry_le_one M x n
    simp only [stepC]
    split_ifs <;> omega
  · rw [ite_eq_right hcu, add_zero, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    have := carry_le_one M x n
    simp only [stepC]
    split_ifs <;> omega

theorem Q_succ (M n c u : ℕ) (hc : c ≤ 1) :
    Q M (n + 1) c u = Q M n (bit M n) u +
      (if c ≠ bit M n ∧ 1 ≤ u then 2 * Q M n c (u - 1) else 0) := by
  have h := count_succ M n (fun a _ b _ => a = c ∧ b = u)
  rw [Q, h, sum_range_succ, sum_range_one]
  simp only [Q, card_filter]
  have hm := bit_le_one M n
  by_cases hcu : c ≠ bit M n ∧ 1 ≤ u
  · rw [ite_eq_left hcu, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    have := carry_le_one M x n
    simp only [stepC]
    split_ifs <;> omega
  · rw [ite_eq_right hcu, add_zero, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    have := carry_le_one M x n
    simp only [stepC]
    split_ifs <;> omega

theorem R_zero (M c u : ℕ) (δ : ℤ) :
    R M 0 c u δ = if c = 0 ∧ u = 0 ∧ δ = 0 then 1 else 0 := by
  simp only [R, pow_zero, range_one, card_filter, sum_singleton, carry_zero]
  simp [U, Dst]
  split_ifs <;> omega

theorem Q_zero (M c u : ℕ) : Q M 0 c u = if c = 0 ∧ u = 0 then 1 else 0 := by
  simp only [Q, pow_zero, range_one, card_filter, sum_singleton, carry_zero]
  simp [U]
  split_ifs <;> omega

/-- **Lemma 1 (d), counted.** Given `c_n = c` and `U_n = u`, the signed sum `D_n` of the stuck bits
is distributed as a sum of `u` independent uniform signs:
`#{x < 2^n : c_n = c, U_n = u, D_n = δ} · 2^u = #{x < 2^n : c_n = c, U_n = u} · B u δ`. -/
theorem R_mul_two_pow (M n : ℕ) : ∀ c u δ, c ≤ 1 → 2 ^ u * R M n c u δ = Q M n c u * B u δ := by
  induction n with
  | zero =>
    intro c u δ _
    rw [R_zero, Q_zero]
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · simp only [B, pow_zero, one_mul]
      split_ifs <;> simp_all
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp
  | succ n ih =>
    intro c u δ hc
    have hm := bit_le_one M n
    rw [R_succ M n c u δ hc, Q_succ M n c u hc]
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · simp only [show ¬ (1 ≤ 0) by omega, and_false, ite_false, add_zero]
      exact ih _ _ _ hm
    · obtain ⟨w, rfl⟩ : ∃ w, u = w + 1 := ⟨u - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      by_cases hcm : c ≠ bit M n
      · have h1 := ih c w (δ + 1) hc
        have h2 := ih c w (δ - 1) hc
        have h3 := ih (bit M n) (w + 1) δ hm
        rw [ite_eq_left ⟨hcm, by omega⟩, ite_eq_left ⟨hcm, by omega⟩, mul_add, h3, add_mul,
          show B (w + 1) δ = B w (δ - 1) + B w (δ + 1) from rfl, pow_succ]
        nlinarith
      · rw [ite_eq_right (by tauto), ite_eq_right (by tauto), add_zero, add_zero]
        exact ih _ _ _ hm

/-! ### The binomial estimate `(eq:binom)` -/

theorem B_eq_zero : ∀ (u : ℕ) (δ : ℤ), ((u : ℤ) < δ ∨ δ < -(u : ℤ)) → B u δ = 0 := by
  intro u
  induction u with
  | zero => intro δ h; simp only [B]; split_ifs <;> omega
  | succ u ih =>
    intro δ h
    simp only [B]
    rw [ih _ (by push_cast at h; omega), ih _ (by push_cast at h; omega)]

/-- `B u (2k - u) = C(u, k)`. -/
theorem B_choose : ∀ (u k : ℕ), k ≤ u → B u (2 * (k : ℤ) - u) = u.choose k := by
  intro u
  induction u with
  | zero => intro k hk; obtain rfl : k = 0 := by omega
            simp [B]
  | succ u ih =>
    intro k hk
    simp only [B]
    rcases k with _ | j
    · rw [B_eq_zero u _ (by push_cast; omega), show (2 * ((0 : ℕ) : ℤ) - ((u + 1 : ℕ) : ℤ) + 1)
        = 2 * ((0 : ℕ) : ℤ) - (u : ℤ) by push_cast; ring, ih 0 (by omega)]
      simp
    · rw [show 2 * ((j + 1 : ℕ) : ℤ) - ((u + 1 : ℕ) : ℤ) - 1 = 2 * (j : ℤ) - u by push_cast; ring,
        show 2 * ((j + 1 : ℕ) : ℤ) - ((u + 1 : ℕ) : ℤ) + 1 = 2 * ((j + 1 : ℕ) : ℤ) - u by
          push_cast; ring,
        ih j (by omega), Nat.choose_succ_succ]
      rcases (by omega : j + 1 ≤ u ∨ j = u) with h | rfl
      · rw [ih (j + 1) h]
      · rw [B_eq_zero j _ (by push_cast; omega), Nat.choose_succ_self]

/-- `16^t ≤ 4 t C(2t, t)^2` for `t ≥ 1`. -/
theorem sixteen_pow_le_centralBinom_sq : ∀ t : ℕ, 1 ≤ t → 16 ^ t ≤ 4 * t * t.centralBinom ^ 2 := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => simp [Nat.centralBinom, Nat.choose]
  | succ t ht ih =>
    have hrec := Nat.succ_mul_centralBinom_succ t
    have hpos : 0 < t + 1 := by omega
    apply Nat.le_of_mul_le_mul_left _ hpos
    have : (t + 1) * (4 * (t + 1) * (t + 1).centralBinom ^ 2)
        = 4 * ((t + 1) * (t + 1).centralBinom) ^ 2 := by ring
    rw [this, hrec, pow_succ]
    nlinarith

/-- The estimate `(eq:binom)` in the form used: if `u ≤ L`, `L ≥ 1`, `d ∈ {-1, 0, 1}` and
`u ≡ d (mod 2)`, then `4^u ≤ 4 L B(u, d)^2`, that is `2^{-u} B(u, d) ≥ 1/(2 √L)`. -/
theorem four_pow_le_B_sq {u L : ℕ} {d : ℤ} (hd : -1 ≤ d ∧ d ≤ 1) (huL : u ≤ L) (hL : 1 ≤ L)
    (hpar : (u : ℤ) % 2 = d % 2) : 4 ^ u ≤ 4 * L * B u d ^ 2 := by
  rcases Nat.even_or_odd' u with ⟨t, rfl | rfl⟩
  · -- `u = 2t`, `d = 0`
    have hd0 : d = 0 := by push_cast at hpar; omega
    subst hd0
    have hB : B (2 * t) 0 = t.centralBinom := by
      rw [Nat.centralBinom_eq_two_mul_choose, ← B_choose (2 * t) t (by omega)]
      congr 1; push_cast; ring
    rw [hB]
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · simp; omega
    · have := sixteen_pow_le_centralBinom_sq t htpos
      rw [pow_mul, show (4 : ℕ) ^ 2 = 16 by norm_num]
      calc 16 ^ t ≤ 4 * t * t.centralBinom ^ 2 := this
        _ ≤ 4 * L * t.centralBinom ^ 2 := by gcongr; omega
  · -- `u = 2t + 1`, `d = ±1`
    have hB : B (2 * t + 1) d = (2 * t + 1).choose t := by
      rcases (by push_cast at hpar; omega : d = -1 ∨ d = 1) with rfl | rfl
      · rw [← B_choose (2 * t + 1) t (by omega)]; congr 1; push_cast; ring
      · rw [← Nat.choose_symm_half, ← B_choose (2 * t + 1) (t + 1) (by omega)]
        congr 1; push_cast; ring
    have hC : (t + 1).centralBinom = 2 * (2 * t + 1).choose t := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (t + 1) = (2 * t + 1) + 1 by ring,
        Nat.choose_succ_succ, Nat.choose_symm_half]
      ring
    have := sixteen_pow_le_centralBinom_sq (t + 1) (by omega)
    rw [hC, hB] at *
    rw [show (4 : ℕ) ^ (2 * t + 1) = 16 ^ t * 4 by rw [pow_succ, pow_mul]; norm_num]
    rw [pow_succ] at this
    have hL' : t + 1 ≤ L := by omega
    have h2 : 4 * (t + 1) * (2 * (2 * t + 1).choose t) ^ 2
        ≤ 4 * L * (2 * (2 * t + 1).choose t) ^ 2 := by gcongr
    nlinarith

/-! ### Lemma 3 (b): `N^{(d)}(M) ≥ 2^L / (32 √L)` -/

/-- `N^{(d)}(M)` counted on `x < 2^L` through the chain (Lemma 1 (a), (b)). -/
theorem Nd_eq_card {M L : ℕ} (hM : M < 2 ^ L) (d : ℤ) :
    Nd d M = ((range (2 ^ L)).filter (fun x => carry M x L = 0 ∧ Dst M x L = d)).card := by
  unfold Nd
  congr 1
  ext x
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨hx, hd⟩
    have hxM : x ≤ M := by omega
    have hxL : x < 2 ^ L := by omega
    refine ⟨hxL, (chain_a_le_iff hxL hM).1 hxM, ?_⟩
    rw [Dst_eq_filter, ← chain_b hxL hM hxM]; exact hd
  · rintro ⟨hxL, hc, hd⟩
    have hxM := (chain_a_le_iff hxL hM).2 hc
    refine ⟨by omega, ?_⟩
    rw [chain_b hxL hM hxM, ← Dst_eq_filter]; exact hd

theorem U_le (M x L : ℕ) : U M x L ≤ L := by
  have := card_filter_le (range L) (fun j => carry M x j ≠ bit M j)
  rw [card_range] at this
  exact this

theorem card_eq_sum_R (M L : ℕ) (d : ℤ) :
    ((range (2 ^ L)).filter (fun x => carry M x L = 0 ∧ Dst M x L = d)).card =
      ∑ u ∈ range (L + 1), R M L 0 u d := by
  rw [card_eq_sum_card_fiberwise (f := fun x => U M x L) (t := range (L + 1))]
  · apply sum_congr rfl
    intro u _
    rw [R, filter_filter]
    congr 1
    apply filter_congr
    intro x _
    tauto
  · intro x _
    simp only [coe_range, Set.mem_Iio]
    have := U_le M x L
    omega

theorem card_eq_sum_Q (M L : ℕ) (d : ℤ) :
    ((range (2 ^ L)).filter (fun x => carry M x L = 0 ∧ (U M x L : ℤ) % 2 = d % 2)).card =
      ∑ u ∈ range (L + 1), if (u : ℤ) % 2 = d % 2 then Q M L 0 u else 0 := by
  rw [card_eq_sum_card_fiberwise (f := fun x => U M x L) (t := range (L + 1))]
  · apply sum_congr rfl
    intro u _
    rw [filter_filter]
    split_ifs with h
    · rw [Q]
      congr 1
      apply filter_congr
      intro x _
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by rw [h3]; exact h⟩, h3⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      rintro x _ ⟨⟨_, h2⟩, h3⟩
      rw [h3] at h2
      exact h h2
  · intro x _
    simp only [coe_range, Set.mem_Iio]
    have := U_le M x L
    omega

/-- Combining the binomial count with `(eq:binom)`:
`N^{(d)}(M) ≥ #{x < 2^L : c_L = 0, U ≡ d (mod 2)} / (2 √L)`. -/
theorem Nd_ge_card_div {M L : ℕ} (hM : M < 2 ^ L) (hL : 1 ≤ L) {d : ℤ} (hd : -1 ≤ d ∧ d ≤ 1) :
    (((range (2 ^ L)).filter (fun x => carry M x L = 0 ∧ (U M x L : ℤ) % 2 = d % 2)).card : ℝ)
      / (2 * √(L : ℝ)) ≤ Nd d M := by
  rw [Nd_eq_card hM, card_eq_sum_R, card_eq_sum_Q]
  push_cast
  rw [sum_div]
  apply sum_le_sum
  intro u hu
  have huL : u ≤ L := by simp at hu; omega
  have hsL : 0 < √(L : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hL)
  split_ifs with hpar
  · have hB := four_pow_le_B_sq hd huL hL hpar
    have hRQ := R_mul_two_pow M L 0 u d (by norm_num)
    have hRQ' : (2 : ℝ) ^ u * R M L 0 u d = Q M L 0 u * B u d := by exact_mod_cast hRQ
    have hB' : (4 : ℝ) ^ u ≤ 4 * L * (B u d : ℝ) ^ 2 := by exact_mod_cast hB
    have key : (2 : ℝ) ^ u ≤ 2 * √(L : ℝ) * B u d := by
      rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (two_ne_zero)]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm u 2, pow_mul]
      norm_num
      linarith
    rw [div_le_iff₀ (by positivity)]
    have hQ : (0 : ℝ) ≤ Q M L 0 u := by positivity
    have h2u : (0 : ℝ) < 2 ^ u := by positivity
    have : (Q M L 0 u : ℝ) * 2 ^ u ≤ Q M L 0 u * (2 * √(L : ℝ) * B u d) :=
      mul_le_mul_of_nonneg_left key hQ
    nlinarith
  · rw [zero_div]; positivity

/-- If every digit of `M` below `L` is `1`, every position is stuck with carry `0`. -/
theorem carry_eq_zero_of_ones {M L x : ℕ} (h : ∀ j < L, bit M j = 1) :
    ∀ j ≤ L, carry M x j = 0 := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    have ih := ih (by omega)
    simp only [carry, ih, h j (by omega)]
    simp

theorem bit_eq_ite_testBit (n j : ℕ) : bit n j = if n.testBit j then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq, bit]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ j) with h | h <;> simp [h]

theorem bit_two_pow_sub_one {k j : ℕ} (h : j < k) : bit (2 ^ k - 1) j = 1 := by
  rw [bit_eq_ite_testBit, Nat.testBit_two_pow_sub_one]; simp [h]

/-- The top digit of `M` below `L(M)` is `1`. -/
theorem bit_size_sub_one {M : ℕ} (hM : 1 ≤ M) : bit M (M.size - 1) = 1 := by
  have hs : 0 < M.size := Nat.size_pos.2 hM
  have h1 : 2 ^ (M.size - 1) ≤ M := Nat.lt_size.1 (by omega)
  have h2 : M < 2 ^ M.size := Nat.lt_size_self M
  have h3 : 2 ^ M.size = 2 * 2 ^ (M.size - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [bit, Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]

/-- If all digits of `M` below `L` are `1` and `M < 2^L`, then `M = 2^L - 1`. -/
theorem eq_two_pow_sub_one_of_ones {M L : ℕ} (hM : M < 2 ^ L) (h : ∀ j < L, bit M j = 1) :
    M + 1 = 2 ^ L := by
  have e1 := mod_two_pow_eq_sum M L
  have e2 := mod_two_pow_eq_sum (2 ^ L - 1) L
  have hp : 0 < 2 ^ L := by positivity
  rw [Nat.mod_eq_of_lt hM] at e1
  rw [Nat.mod_eq_of_lt (by omega)] at e2
  have : ∑ j ∈ range L, bit M j * 2 ^ j = ∑ j ∈ range L, bit (2 ^ L - 1) j * 2 ^ j := by
    apply sum_congr rfl
    intro j hj
    simp only [mem_range] at hj
    rw [h j hj, bit_two_pow_sub_one hj]
  omega

/-- **Lemma 3 (b)** (`lem:count`). For `d ∈ {-1, 0, 1}` and `M ≥ 1` not of the form `2^k - 1` with
`k ≢ d (mod 2)`, `N^{(d)}(M) ≥ 2^L / (32 √L)` with `L = L(M)` (`Nat.size M`, the number of binary
digits). -/
theorem Nd_ge {d : ℤ} (hd : -1 ≤ d ∧ d ≤ 1) {M : ℕ} (hM : 1 ≤ M)
    (h : ¬ ∃ k : ℕ, M = 2 ^ k - 1 ∧ ¬ (k : ℤ) ≡ d [ZMOD 2]) :
    (2 : ℝ) ^ M.size / (32 * √(M.size : ℝ)) ≤ Nd d M := by
  classical
  set L := M.size with hLdef
  have hL : 1 ≤ L := Nat.size_pos.2 hM
  have hML : M < 2 ^ L := Nat.lt_size_self M
  have hsL : 0 < √(L : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hL)
  have hmain := Nd_ge_card_div hML hL hd
  set E := ((range (2 ^ L)).filter
    (fun x => carry M x L = 0 ∧ (U M x L : ℤ) % 2 = d % 2)).card with hEdef
  -- it suffices that `16 E ≥ 2^L`
  suffices hE : 2 ^ L ≤ 16 * E by
    refine le_trans ?_ hmain
    have hE' : (2 : ℝ) ^ L ≤ 16 * E := by exact_mod_cast hE
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have htop : bit M (L - 1) = 1 := bit_size_sub_one hM
  by_cases hones : ∀ j < L, bit M j = 1
  · -- `M = 2^L - 1`: every `x` has `c_L = 0` and `U = L`, and `L ≡ d`
    have hM1 := eq_two_pow_sub_one_of_ones hML hones
    have hpar : (L : ℤ) % 2 = d % 2 := by
      by_contra hne
      exact h ⟨L, by omega, by unfold Int.ModEq; omega⟩
    have hall : E = 2 ^ L := by
      rw [hEdef, filter_true_of_mem, card_range]
      intro x _
      have hc := carry_eq_zero_of_ones (x := x) hones
      refine ⟨hc L le_rfl, ?_⟩
      have hU : U M x L = L := by
        rw [U, filter_true_of_mem, card_range]
        intro j hj
        simp only [mem_range] at hj
        rw [hc j hj.le, hones j hj]; omega
      rw [hU]; exact hpar
    omega
  · -- some digit below the top one is `0`: Lemma 2
    push Not at hones
    obtain ⟨j, hjL, hj⟩ := hones
    have hj' : bit M j = 0 := by have := bit_le_one M j; omega
    have hjL2 : j + 2 ≤ L := by
      rcases (by omega : j + 2 ≤ L ∨ j = L - 1) with h' | h'
      · exact h'
      · rw [h'] at hj'; omega
    obtain ⟨v, hv, hvpar⟩ : ∃ v : ℕ, v < 2 ∧ ((s M : ℤ) + (v : ℤ)) % 2 = d % 2 := by
      by_cases hc : ((s M : ℤ) - d) % 2 = 0
      · exact ⟨0, by omega, by omega⟩
      · exact ⟨1, by omega, by omega⟩
    have hP := P_lower (M := M) (L := L) (v := v) hv htop ⟨j, hjL2, hj'⟩
    have hsub : P M L 0 v ≤ E := by
      apply card_le_card
      intro x hx
      simp only [mem_filter] at hx ⊢
      obtain ⟨hx, hc, hV⟩ := hx
      refine ⟨hx, hc, ?_⟩
      have hcc := chain_c (x := x) hML
      rw [← V_eq_W hc] at hcc
      unfold Nat.ModEq at hcc
      omega
    omega

/-- Lemma 3 (b) in the form `N^{(d)}(M) ≥ (M + 1) / (32 √L)`. -/
theorem Nd_ge' {d : ℤ} (hd : -1 ≤ d ∧ d ≤ 1) {M : ℕ} (hM : 1 ≤ M)
    (h : ¬ ∃ k : ℕ, M = 2 ^ k - 1 ∧ ¬ (k : ℤ) ≡ d [ZMOD 2]) :
    ((M : ℝ) + 1) / (32 * √(M.size : ℝ)) ≤ Nd d M := by
  refine le_trans ?_ (Nd_ge hd hM h)
  have hL : 1 ≤ M.size := Nat.size_pos.2 hM
  have hsL : 0 < √(M.size : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hL)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have := Nat.lt_size_self M
  have : ((M : ℝ) + 1) ≤ 2 ^ M.size := by exact_mod_cast this
  exact this

/-! ### Theorem 1 (i): `N_4(n) ≥ n / (128 √L)` -/

/-- Lemma 3 (b) with the denominator `√L(n)` for any `n ≥ M`. -/
theorem Nd_ge_of_ne_zero {d : ℤ} (hd : -1 ≤ d ∧ d ≤ 1) {M n : ℕ} (hM : 1 ≤ M) (hMn : M ≤ n)
    (h0 : Nd d M ≠ 0) : ((M : ℝ) + 1) / (32 * √(n.size : ℝ)) ≤ Nd d M := by
  have hbad : ¬ ∃ k : ℕ, M = 2 ^ k - 1 ∧ ¬ (k : ℤ) ≡ d [ZMOD 2] := by
    rintro ⟨k, hk, hk'⟩
    exact h0 (by rw [hk]; exact Nd_eq_zero_of_mersenne hk')
  refine le_trans ?_ (Nd_ge' hd hM hbad)
  have hL : 1 ≤ M.size := Nat.size_pos.2 hM
  have hsL : 0 < √(M.size : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hL)
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have : (M.size : ℝ) ≤ n.size := by exact_mod_cast Nat.size_le_size hMn
  have := Real.sqrt_le_sqrt this
  linarith

theorem le_of_div_thirty_two {N a n s : ℝ} (hs : 0 < s) (hN : a / (32 * s) ≤ N)
    (ha : n ≤ 4 * a) : n / (128 * s) ≤ N := by
  refine le_trans ?_ hN
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **Theorem 1 (i)** (`thm:F`), the lower bound: for every `n ≥ 25` that is not `2^k - 1` with `k`
odd nor `4^j + 1` with `j ≥ 1`, `N_4(n) ≥ n / (128 √L)` with `L = L(n)`. -/
theorem N4_ge {n : ℕ} (hn : 25 ≤ n)
    (hfam : ¬ ((∃ k, Odd k ∧ n = 2 ^ k - 1) ∨ (∃ j, 1 ≤ j ∧ n = 4 ^ j + 1))) :
    (n : ℝ) / (128 * √(n.size : ℝ)) ≤ N4 n := by
  have hN : N4 n ≠ 0 := fun h => hfam ((N4_eq_zero_iff (by omega)).1 h)
  have hL : 1 ≤ n.size := Nat.size_pos.2 (by omega)
  have hs : 0 < √(n.size : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hL)
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h4 | h4 | h4 | h4
  · rw [N4_eq_shapes_zero h4 (by omega)] at hN ⊢
    by_cases h1 : Nd 0 ((n - 2) / 2) = 0
    · have h2 : Nd 0 ((n - 4) / 4) ≠ 0 := by omega
      have hb := Nd_ge_of_ne_zero (by norm_num) (by omega) (by omega : (n - 4) / 4 ≤ n) h2
      refine le_of_div_thirty_two hs (le_trans hb (by push_cast; linarith)) ?_
      have : 4 * ((n - 4) / 4 + 1) = n := by omega
      have : (4 : ℝ) * (((n - 4) / 4 : ℕ) + 1) = n := by exact_mod_cast this
      linarith
    · have hb := Nd_ge_of_ne_zero (by norm_num) (by omega) (by omega : (n - 2) / 2 ≤ n) h1
      refine le_of_div_thirty_two hs (le_trans hb (by push_cast; linarith)) ?_
      have : 2 * ((n - 2) / 2 + 1) = n := by omega
      have : (2 : ℝ) * (((n - 2) / 2 : ℕ) + 1) = n := by exact_mod_cast this
      linarith
  · rw [N4_eq_shapes_one h4 (by omega)] at hN ⊢
    have hz : ¬ ∃ k, (n - 5) / 4 + 1 = 2 ^ k ∧ k % 2 = 0 := by
      intro hk
      apply hN
      rw [(Nd_pm_one_eq_zero_iff (Or.inl rfl) _).2 hk, (Nd_pm_one_eq_zero_iff (Or.inr rfl) _).2 hk]
    have hm1 : Nd (-1) ((n - 5) / 4) ≠ 0 := fun h => hz ((Nd_pm_one_eq_zero_iff (Or.inl rfl) _).1 h)
    have hp1 : Nd 1 ((n - 5) / 4) ≠ 0 := fun h => hz ((Nd_pm_one_eq_zero_iff (Or.inr rfl) _).1 h)
    have hb1 := Nd_ge_of_ne_zero (by norm_num) (by omega) (by omega : (n - 5) / 4 ≤ n) hm1
    have hb2 := Nd_ge_of_ne_zero (by norm_num) (by omega) (by omega : (n - 5) / 4 ≤ n) hp1
    refine le_of_div_thirty_two (a := 2 * ((((n - 5) / 4 : ℕ) : ℝ) + 1)) hs ?_ ?_
    · push_cast
      rw [mul_div_assoc]
      linarith
    · have : 4 * ((n - 5) / 4 + 1) + 1 = n := by omega
      have : (4 : ℝ) * (((n - 5) / 4 : ℕ) + 1) + 1 = n := by exact_mod_cast this
      have : (25 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
  · rw [N4_eq_shapes_two h4] at hN ⊢
    have hb := Nd_ge_of_ne_zero (by norm_num) (by omega) (by omega : (n - 2) / 2 ≤ n) hN
    refine le_of_div_thirty_two hs hb ?_
    have : 2 * ((n - 2) / 2 + 1) = n := by omega
    have : (2 : ℝ) * (((n - 2) / 2 : ℕ) + 1) = n := by exact_mod_cast this
    linarith
  · rw [N4_eq_shapes_three h4] at hN ⊢
    have h0 : Nd 0 ((n - 3) / 4) ≠ 0 := by omega
    have hb := Nd_ge_of_ne_zero (by norm_num) (by omega) (by omega : (n - 3) / 4 ≤ n) h0
    refine le_of_div_thirty_two (a := 2 * ((((n - 3) / 4 : ℕ) : ℝ) + 1)) hs ?_ ?_
    · push_cast
      rw [mul_div_assoc]
      linarith
    · have : 4 * ((n - 3) / 4 + 1) = n + 1 := by omega
      have : (4 : ℝ) * (((n - 3) / 4 : ℕ) + 1) = n + 1 := by exact_mod_cast this
      linarith

/-! ### Lemma 2 in the paper's terms -/

/-- If `M ≥ 1` is not of the form `2^k - 1`, some digit of `M` below its top digit is `0`. -/
theorem exists_zero_digit {M : ℕ} (hM : 1 ≤ M) (hmer : ¬ IsMersenne M) :
    ∃ j, j + 2 ≤ M.size ∧ bit M j = 0 := by
  have htop : bit M (M.size - 1) = 1 := bit_size_sub_one hM
  by_contra hno
  apply hmer
  refine ⟨M.size, eq_two_pow_sub_one_of_ones (Nat.lt_size_self M) ?_⟩
  intro j hj
  have := bit_le_one M j
  rcases (by omega : j + 2 ≤ M.size ∨ j = M.size - 1) with h | h
  · by_contra hne
    exact hno ⟨j, h, by omega⟩
  · rw [h]; exact htop

/-- **Lemma 2** (`lem:parity`), as stated in the paper but counted: let `M ≥ 2` not be of the
form `2^k - 1` and `L = L(M)`; for each parity `π`, at least `2^L / 16` of the
`x ∈ {0, …, 2^L - 1}` have `c_L = 0` and `W ≡ π (mod 2)`. -/
theorem parity_count {M : ℕ} (hM : 2 ≤ M) (hmer : ¬ IsMersenne M) {π : ℕ} (hπ : π < 2) :
    2 ^ M.size ≤
      16 * ((range (2 ^ M.size)).filter
        (fun x => carry M x M.size = 0 ∧ W M x M.size % 2 = π)).card := by
  have hP := P_lower (M := M) (L := M.size) (v := π) hπ (bit_size_sub_one (by omega))
    (exists_zero_digit (by omega) hmer)
  have : P M M.size 0 π = ((range (2 ^ M.size)).filter
      (fun x => carry M x M.size = 0 ∧ W M x M.size % 2 = π)).card := by
    rw [P]
    congr 1
    apply filter_congr
    intro x _
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← V_eq_W h1]; exact h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [V_eq_W h1]; exact h2⟩
  omega

/-! ### Lemma 3 and Theorem 1 (i) as stated in the paper -/

/-- **Lemma 3** (`lem:count`). Let `M ≥ 0`, `L = L(M)`, `d ∈ {-1, 0, 1}`.
(a) If `M = 2^k - 1` with `k ≢ d (mod 2)` then `N^{(d)}(M) = 0`.
(b) In all other cases with `M ≥ 1`, `N^{(d)}(M) ≥ 2^L / (32 √L) ≥ (M + 1) / (32 √L)`. -/
theorem lemma_count {d : ℤ} (hd : -1 ≤ d ∧ d ≤ 1) (M : ℕ) :
    ((∃ k : ℕ, M = 2 ^ k - 1 ∧ ¬ (k : ℤ) ≡ d [ZMOD 2]) → Nd d M = 0) ∧
    (1 ≤ M → ¬ (∃ k : ℕ, M = 2 ^ k - 1 ∧ ¬ (k : ℤ) ≡ d [ZMOD 2]) →
      (2 : ℝ) ^ M.size / (32 * √(M.size : ℝ)) ≤ Nd d M ∧
      ((M : ℝ) + 1) / (32 * √(M.size : ℝ)) ≤ Nd d M) :=
  ⟨fun ⟨k, hk, hk'⟩ => by rw [hk]; exact Nd_eq_zero_of_mersenne hk',
   fun hM h => ⟨Nd_ge hd hM h, Nd_ge' hd hM h⟩⟩

/-- **Theorem 1 (i)** (`thm:F`). If `n = 2^k - 1` with `k` odd, or `n = 4^j + 1` with `j ≥ 1`, then
`N_4(n) = 0` and hence `T(n) = 0`. For every other `n ≥ 25`, `N_4(n) ≥ n / (128 √L)`,
`L = L(n)`. -/
theorem theorem_F_i (n : ℕ) :
    (((∃ k, Odd k ∧ n = 2 ^ k - 1) ∨ (∃ j, 1 ≤ j ∧ n = 4 ^ j + 1)) → N4 n = 0 ∧ T n = 0) ∧
    (25 ≤ n → ¬ ((∃ k, Odd k ∧ n = 2 ^ k - 1) ∨ (∃ j, 1 ≤ j ∧ n = 4 ^ j + 1)) →
      (n : ℝ) / (128 * √(n.size : ℝ)) ≤ N4 n) :=
  ⟨N4_eq_zero_and_T_eq_zero_of_family, fun hn h => N4_ge hn h⟩

end DigitSums

#print axioms DigitSums.R_mul_two_pow
#print axioms DigitSums.P_lower
#print axioms DigitSums.parity_count
#print axioms DigitSums.four_pow_le_B_sq
#print axioms DigitSums.Nd_ge
#print axioms DigitSums.Nd_ge'
#print axioms DigitSums.N4_ge
#print axioms DigitSums.lemma_count
#print axioms DigitSums.theorem_F_i
