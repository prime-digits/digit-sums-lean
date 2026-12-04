import Mathlib

/-!
# Paper I, Remark `rem:floor3`: the floor in base 3

Paper: `papers/paper-I-three-summands/digit_sums_three_primes.tex`, Remark `rem:floor3`.

Let `𝓜₃` be the set of primes `p` with `s₃(p) = ⌊log₃ p⌋`. For every odd `j ≥ 3`, no integer
`n` with `3^j - 6 · 3^{(j-1)/2} < n < 3^j` is a sum of three primes of `𝓜₃` (`remark_floor3`);
in particular the exceptions are infinite (`floor3_infinite`: `3^j - 2` is odd and lies in the
window; `floor3_set_infinite` states it as a `Set.Infinite`). Also: every `p ∈ 𝓜₃` has
`⌊log₃ p⌋` odd (`InM3_log_odd`; its proof uses `s₃(p) ≡ p (mod 2)` and `2 ∉ 𝓜₃`); the largest
integer with at most `2t` ternary digits and digit sum at most `2t - 1` is `3^{2t} - 2 · 3^t`
(`le_of_s3_le` and `s3_extremal`). Not formalized: the count "about `√(3n)`" of the exceptions
below each odd power, their density zero, and the conjectural sentence of the remark.

The proof is the paper's; the bound for numbers with a small ternary digit sum is proved through
the complement `3^L - 1 - m`, whose digit sum is `2L - s₃(m)` (`s3_complement`).
-/

namespace DigitSums

/-- The ternary digit sum. -/
def s3 (n : ℕ) : ℕ := (Nat.digits 3 n).sum

/-- `p ∈ 𝓜₃`: `p` is prime and `s₃(p) = ⌊log₃ p⌋`. -/
def InM3 (p : ℕ) : Prop := p.Prime ∧ s3 p = ⌊Real.logb 3 p⌋₊

theorem s3_add_mul {r q : ℕ} (hr : r < 3) : s3 (r + 3 * q) = r + s3 q := by
  unfold s3
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · rcases Nat.eq_zero_or_pos q with rfl | hq0
    · simp
    · rw [Nat.digits_add 3 (by norm_num) 0 q (by norm_num) (Or.inr hq0.ne')]; simp
  · rw [Nat.digits_add 3 (by norm_num) r q hr (Or.inl hr0.ne')]; simp

theorem s3_add_pow_mul : ∀ {L r q : ℕ}, r < 3 ^ L → s3 (r + 3 ^ L * q) = s3 r + s3 q := by
  intro L
  induction L with
  | zero => intro r q hr; simp at hr; subst hr; simp [s3]
  | succ L ih =>
    intro r q hr
    have h1 : r + 3 ^ (L + 1) * q = r % 3 + 3 * (r / 3 + 3 ^ L * q) := by
      rw [pow_succ]; have := Nat.mod_add_div r 3; ring_nf; omega
    have h2 : r = r % 3 + 3 * (r / 3) := (Nat.mod_add_div r 3).symm
    have hr3 : r / 3 < 3 ^ L := by rw [pow_succ] at hr; omega
    rw [h1, s3_add_mul (Nat.mod_lt _ (by norm_num)), ih hr3]
    conv_rhs => rw [h2, s3_add_mul (Nat.mod_lt _ (by norm_num))]
    ring

/-- For `m < 3^L`, the digit sum of the complement `3^L - 1 - m` is `2L - s₃(m)`. -/
theorem s3_complement : ∀ {L m : ℕ}, m < 3 ^ L → s3 m + s3 (3 ^ L - 1 - m) = 2 * L := by
  intro L
  induction L with
  | zero => intro m hm; simp at hm; subst hm; simp [s3]
  | succ L ih =>
    intro m hm
    have hq : m / 3 < 3 ^ L := by rw [pow_succ] at hm; omega
    have hr : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have e1 : m = m % 3 + 3 * (m / 3) := (Nat.mod_add_div m 3).symm
    have hP : 1 ≤ 3 ^ L := Nat.one_le_pow _ _ (by norm_num)
    have e2 : 3 ^ (L + 1) - 1 - m = (2 - m % 3) + 3 * (3 ^ L - 1 - m / 3) := by
      rw [pow_succ]; omega
    have hA : s3 m = m % 3 + s3 (m / 3) := by
      conv_lhs => rw [e1]
      exact s3_add_mul hr
    rw [e2, s3_add_mul (by omega), hA]
    have := ih hq
    omega

theorem s3_le {L m : ℕ} (hm : m < 3 ^ L) : s3 m ≤ 2 * L := by
  have := s3_complement hm; omega

theorem s3_eq_zero : ∀ {m : ℕ}, s3 m = 0 → m = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro h
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rfl
    have e : m = m % 3 + 3 * (m / 3) := (Nat.mod_add_div m 3).symm
    have hs : s3 m = m % 3 + s3 (m / 3) := by
      conv_lhs => rw [e]
      exact s3_add_mul (Nat.mod_lt _ (by norm_num))
    have h1 : s3 (m / 3) = 0 := by omega
    have h2 := ih (m / 3) (by omega) h1
    omega

/-- A number below `2 · 3^t - 1` has ternary digit sum at most `2t`. -/
theorem s3_le_of_lt {t x : ℕ} (hx : x < 2 * 3 ^ t - 1) : s3 x ≤ 2 * t := by
  rcases Nat.lt_or_ge x (3 ^ t) with h | h
  · exact s3_le h
  · -- `x = y + 3^t` with `y < 3^t - 1`
    have hy : x - 3 ^ t < 3 ^ t := by omega
    have e : x = (x - 3 ^ t) + 3 ^ t * 1 := by omega
    rw [e, s3_add_pow_mul hy, show s3 1 = 1 by simp [s3]]
    have hc := s3_complement hy
    have hne : 3 ^ t - 1 - (x - 3 ^ t) ≠ 0 := by omega
    have : s3 (3 ^ t - 1 - (x - 3 ^ t)) ≠ 0 := fun h0 => hne (s3_eq_zero h0)
    omega

/-- **The bound used in the remark**: a number with at most `2t` ternary digits and digit sum at
most `2t - 1` is at most `3^{2t} - 2 · 3^t`. -/
theorem le_of_s3_le {t m : ℕ} (hm : m < 3 ^ (2 * t)) (hs : s3 m ≤ 2 * t - 1) (ht : 1 ≤ t) :
    m ≤ 3 ^ (2 * t) - 2 * 3 ^ t := by
  have hc := s3_complement hm
  have hbig : 2 * t + 1 ≤ s3 (3 ^ (2 * t) - 1 - m) := by omega
  have hge : 2 * 3 ^ t - 1 ≤ 3 ^ (2 * t) - 1 - m := by
    by_contra h
    push Not at h
    have := s3_le_of_lt h
    omega
  have h3 : 2 * 3 ^ t ≤ 3 ^ (2 * t) := by
    have e : 3 ^ (2 * t) = 3 ^ t * 3 ^ t := by rw [two_mul, pow_add]
    have : 3 ≤ 3 ^ t := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ t := Nat.pow_le_pow_right (by norm_num) ht
    rw [e]; nlinarith
  omega

/-- The bound of `le_of_s3_le` is attained: `3^{2t} - 2 · 3^t` has digit sum `2t - 1` (its
ternary digits are `t - 1` twos, a one and `t` zeros). -/
theorem s3_extremal {t : ℕ} (ht : 1 ≤ t) : s3 (3 ^ (2 * t) - 2 * 3 ^ t) = 2 * t - 1 := by
  have h3 : 3 ≤ 3 ^ t := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ t := Nat.pow_le_pow_right (by norm_num) ht
  have e2 : 3 ^ (2 * t) = 3 ^ t * 3 ^ t := by rw [two_mul, pow_add]
  have hle : 2 * 3 ^ t ≤ 3 ^ (2 * t) := by rw [e2]; nlinarith
  have hlt : 3 ^ (2 * t) - 2 * 3 ^ t < 3 ^ (2 * t) := by omega
  have hc := s3_complement hlt
  have hcomp : 3 ^ (2 * t) - 1 - (3 ^ (2 * t) - 2 * 3 ^ t) = (3 ^ t - 1) + 3 ^ t * 1 := by omega
  rw [hcomp, s3_add_pow_mul (by omega), show s3 1 = 1 by simp [s3]] at hc
  have hall : s3 (3 ^ t - 1) = 2 * t := by
    have := s3_complement (L := t) (m := 0) (by positivity)
    simpa [s3] using this
  omega

/-- `⌊log₃ p⌋ = Nat.log 3 p`. -/
theorem floor_logb3 (p : ℕ) : ⌊Real.logb 3 p⌋₊ = Nat.log 3 p := by
  have := Real.natFloor_logb_natCast 3 p
  simpa using this

/-- Every `p ∈ 𝓜₃` has `⌊log₃ p⌋` odd (inside the proof: `s₃(p) ≡ p (mod 2)` and `2 ∉ 𝓜₃`). -/
theorem InM3_log_odd {p : ℕ} (h : InM3 p) : Odd (Nat.log 3 p) := by
  have hs : s3 p = Nat.log 3 p := by rw [h.2, floor_logb3]
  have hmod := Nat.modEq_digits_sum 2 3 (by norm_num) p
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : s3 2 = 2 := by simp [s3]
    have : Nat.log 3 2 = 0 := by simp [Nat.log_eq_zero_iff]
    omega
  have hodd : p % 2 = 1 := by
    rcases h.1.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  rw [← hs]
  unfold Nat.ModEq at hmod
  unfold s3
  rw [Nat.odd_iff]; omega

/-- A prime of `𝓜₃` below `3^j`, `j` odd, is at most `3^{j-1} - 2 · 3^{(j-1)/2}`. -/
theorem InM3_le {p j : ℕ} (h : InM3 p) (hj : Odd j) (hj3 : 3 ≤ j) (hpj : p < 3 ^ j) :
    p ≤ 3 ^ (j - 1) - 2 * 3 ^ ((j - 1) / 2) := by
  have hlog := InM3_log_odd h
  have hs : s3 p = Nat.log 3 p := by rw [h.2, floor_logb3]
  have hp0 : p ≠ 0 := h.1.ne_zero
  have hlj : Nat.log 3 p < j := Nat.log_lt_of_lt_pow hp0 hpj
  obtain ⟨t, rfl⟩ := hj
  have hl : Nat.log 3 p ≤ 2 * t - 1 := by
    obtain ⟨u, hu⟩ := hlog; omega
  have hpt : p < 3 ^ (2 * t) := by
    have := Nat.lt_pow_succ_log_self (b := 3) (by norm_num) p
    calc p < 3 ^ (Nat.log 3 p + 1) := this
      _ ≤ 3 ^ (2 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [show 2 * t + 1 - 1 = 2 * t by omega, show 2 * t / 2 = t by omega]
  exact le_of_s3_le hpt (by omega) (by omega)

/-- **Remark `rem:floor3`** (Paper I): for every odd `j ≥ 3`, no integer `n` with
`3^j - 6 · 3^{(j-1)/2} < n < 3^j` is a sum of three primes `p` with `s₃(p) = ⌊log₃ p⌋`. -/
theorem remark_floor3 {j n : ℕ} (hj : Odd j) (hj3 : 3 ≤ j)
    (hlow : 3 ^ j - 6 * 3 ^ ((j - 1) / 2) < n) (hupp : n < 3 ^ j) :
    ¬ ∃ p₁ p₂ p₃, InM3 p₁ ∧ InM3 p₂ ∧ InM3 p₃ ∧ n = p₁ + p₂ + p₃ := by
  rintro ⟨p₁, p₂, p₃, h₁, h₂, h₃, rfl⟩
  have b₁ := InM3_le h₁ hj hj3 (by omega)
  have b₂ := InM3_le h₂ hj hj3 (by omega)
  have b₃ := InM3_le h₃ hj hj3 (by omega)
  obtain ⟨t, rfl⟩ := hj
  rw [show 2 * t + 1 - 1 = 2 * t by omega, show 2 * t / 2 = t by omega] at b₁ b₂ b₃ hlow
  have e : 3 ^ (2 * t + 1) = 3 * 3 ^ (2 * t) := by rw [pow_succ]; ring
  have h3 : 2 * 3 ^ t ≤ 3 ^ (2 * t) := by
    have e' : 3 ^ (2 * t) = 3 ^ t * 3 ^ t := by rw [two_mul, pow_add]
    have : 3 ≤ 3 ^ t := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [e']; nlinarith
  rw [e] at hlow hupp
  omega

/-- The exceptions of the remark are infinite: for every odd `j ≥ 3`, `3^j - 2` is an odd integer
in the window. -/
theorem floor3_infinite {j : ℕ} (hj : Odd j) (hj3 : 3 ≤ j) :
    Odd (3 ^ j - 2) ∧ ¬ ∃ p₁ p₂ p₃, InM3 p₁ ∧ InM3 p₂ ∧ InM3 p₃ ∧ 3 ^ j - 2 = p₁ + p₂ + p₃ := by
  have h9 : 27 ≤ 3 ^ j := by
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) hj3
  refine ⟨?_, remark_floor3 hj hj3 ?_ (by omega)⟩
  · have : Odd (3 ^ j) := Odd.pow (by decide)
    obtain ⟨k, hk⟩ := this
    exact ⟨k - 1, by omega⟩
  · have : 1 ≤ 3 ^ ((j - 1) / 2) := Nat.one_le_pow _ _ (by norm_num)
    omega

/-- The set of odd exceptions is infinite. -/
theorem floor3_set_infinite :
    {n : ℕ | Odd n ∧ ¬ ∃ p₁ p₂ p₃, InM3 p₁ ∧ InM3 p₂ ∧ InM3 p₃ ∧ n = p₁ + p₂ + p₃}.Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := fun t : ℕ => 3 ^ (2 * t + 3) - 2)
  · intro a b h
    simp only at h
    have ha : 27 ≤ 3 ^ (2 * a + 3) := by
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ 3 ^ (2 * a + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hb : 27 ≤ 3 ^ (2 * b + 3) := by
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ 3 ^ (2 * b + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : 3 ^ (2 * a + 3) = 3 ^ (2 * b + 3) := by omega
    have h2 := Nat.pow_right_injective (by norm_num : 2 ≤ 3) h1
    omega
  · intro t
    exact floor3_infinite ⟨t + 1, by ring⟩ (by omega)

end DigitSums

#print axioms DigitSums.remark_floor3
#print axioms DigitSums.floor3_infinite
#print axioms DigitSums.floor3_set_infinite
#print axioms DigitSums.s3_extremal
