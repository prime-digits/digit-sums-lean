import DigitSums.ForcingBlocks
import DigitSums.Coalesce
import DigitSums.Toggles
import DigitSums.Classification

/-!
# Paper IV, Section 2.1–2.2 on real digits: the carry recursion and the block formula

Paper: `papers/paper-IV-progressions/long_progressions.tex`, Sections `sec:setting` and
`sec:carrylemma` (the text before Lemma `lem:forcing`).

* `eps2 z i`: the `2`-adic digit `ε_i(z) ∈ {0, 1}` of an integer `z` (possibly negative), with
  `z mod 2^n = ∑_{i<n} ε_i(z) 2^i` (`emod_two_pow_eq_sum`); for `z = n ≥ 0` these are the binary
  digits (`eps2_natCast`).
* For one form `φ(x) = W c · x + β` (`x ∈ ℕ^t`, `c ∈ ℤ^t`, `β ∈ ℤ`), the carries `κ_i` and outputs
  `o_i` read from the bottom bit (`fcarry`, `fout`; the input at level `i` is `flvl`), with `κ_0 = 0`,
  `o_i = (W c · x_(i) + ε_i(β) + κ_i) mod 2` and `κ_{i+1} = ⌊(W c · x_(i) + ε_i(β) + κ_i)/2⌋`.
* `carry_telescope`: `∑_{k<r} o_{i₀+k} 2^k + 2^r κ_{i₀+r} = ∑_{k<r} 2^k (W c · x_(i₀+k) + ε_{i₀+k}(β)) + κ_{i₀}`.
* `out_eq_eps2`: `o_i = ε_i(φ(x))` for every `i`; `s_phi_eq`: `s(φ(x)) = ∑_{i<L} o_i` when
  `0 ≤ φ(x) < 2^L`.
* `abs_carry_le`: `|κ_i| ≤ A_t + 1` with `A_t = t C₀ W`, for `|c_e| ≤ C₀`.
* `block_formula`: on a block of `r` levels `[i₀, i₀ + r)`, with content `U_e = ⌊x_e/2^{i₀}⌋ mod 2^r` and
  `β^blk = ⌊β/2^{i₀}⌋ mod 2^r`, the carry leaving the block is `⌊(W c · U + β^blk + κ_{i₀})/2^r⌋` and
  the outputs are the binary digits of `(W c · U + β^blk + κ_{i₀}) mod 2^r`.
* `block_carry_zeros`, `block_carry_ones`: on a window where the digits of `β` are all `0`, the
  carry leaving the block is `blockCarry W r c U κ_{i₀}` (the definition used in
  `ForcingBlocks.lean`, `Coalesce.lean`, `Toggles.lean`); where they are all `1`, the relabeled
  carry `κ - 1` satisfies the same formula (`block_carry_window` for both).
* The three lemmas of Section 2 on real digits: `forcing_real` (`lem:forcing`), `coalesce_real`
  (`lem:coalesce` (a)) and `toggles_real` (`lem:T`, with `block_digit_sum`: the digit sum of a block's
  outputs is `sOut R (W c · U + κ̃)`).
-/

namespace DigitSums

open Finset

/-! ### `2`-adic digits -/

/-- The `2`-adic digit `ε_i(z) ∈ {0, 1}` of an integer `z`. -/
def eps2 (z : ℤ) (i : ℕ) : ℤ := z / 2 ^ i % 2

theorem eps2_zero_or_one (z : ℤ) (i : ℕ) : eps2 z i = 0 ∨ eps2 z i = 1 :=
  Int.emod_two_eq_zero_or_one _

theorem eps2_nonneg (z : ℤ) (i : ℕ) : 0 ≤ eps2 z i := by
  rcases eps2_zero_or_one z i with h | h <;> simp [h]

theorem eps2_le_one (z : ℤ) (i : ℕ) : eps2 z i ≤ 1 := by
  rcases eps2_zero_or_one z i with h | h <;> simp [h]

/-- `z mod 2^{n+1} = z mod 2^n + 2^n ε_n(z)`. -/
theorem emod_two_pow_succ (z : ℤ) (n : ℕ) : z % 2 ^ (n + 1) = z % 2 ^ n + 2 ^ n * eps2 z n := by
  unfold eps2
  have h2n : (0 : ℤ) < 2 ^ n := by positivity
  have hz := (Int.mul_ediv_add_emod z (2 ^ n)).symm
  have hq := (Int.mul_ediv_add_emod (z / 2 ^ n) 2).symm
  have hr0 : 0 ≤ z % 2 ^ n := Int.emod_nonneg _ h2n.ne'
  have hr1 : z % 2 ^ n < 2 ^ n := Int.emod_lt_of_pos _ h2n
  have hb0 : 0 ≤ z / 2 ^ n % 2 := Int.emod_nonneg _ (by norm_num)
  have hb1 : z / 2 ^ n % 2 ≤ 1 := by
    have := Int.emod_lt_of_pos (z / 2 ^ n) (by norm_num : (0 : ℤ) < 2); omega
  have hz' : z = (z % 2 ^ n + 2 ^ n * (z / 2 ^ n % 2)) + 2 ^ (n + 1) * (z / 2 ^ n / 2) := by
    rw [pow_succ]; linear_combination hz + 2 ^ n * hq
  conv_lhs => rw [hz']
  rw [Int.add_mul_emod_self_left]
  have hb : 2 ^ n * (z / 2 ^ n % 2) ≤ 2 ^ n * 1 := mul_le_mul_of_nonneg_left hb1 h2n.le
  apply Int.emod_eq_of_lt (by positivity)
  rw [pow_succ]; linarith

/-- `z mod 2^n = ∑_{i<n} ε_i(z) 2^i`. -/
theorem emod_two_pow_eq_sum (z : ℤ) (n : ℕ) : z % 2 ^ n = ∑ i ∈ range n, eps2 z i * 2 ^ i := by
  induction n with
  | zero => simp
  | succ n ih => rw [emod_two_pow_succ, ih, sum_range_succ]; ring

theorem eps2_natCast (n i : ℕ) : eps2 (n : ℤ) i = (bit n i : ℤ) := by
  unfold eps2 bit; push_cast; rfl

/-- `ε_k(⌊z/2^a⌋) = ε_{a+k}(z)`. -/
theorem eps2_ediv (z : ℤ) (a k : ℕ) : eps2 (z / 2 ^ a) k = eps2 z (a + k) := by
  unfold eps2
  rw [Int.ediv_ediv_of_nonneg (by positivity), ← pow_add]

/-- `bit ⌊x/2^a⌋ k = bit x (a + k)`. -/
theorem bit_div (x a k : ℕ) : bit (x / 2 ^ a) k = bit x (a + k) := by
  unfold bit; rw [Nat.div_div_eq_div_mul, ← pow_add]

/-- `∑_{k<r} bit y k · 2^k = y mod 2^r`. -/
theorem sum_bit_eq_mod (y r : ℕ) : ∑ k ∈ range r, (bit y k : ℤ) * 2 ^ k = ((y % 2 ^ r : ℕ) : ℤ) := by
  have h := emod_two_pow_eq_sum (y : ℤ) r
  simp only [eps2_natCast] at h
  rw [← h]; push_cast; rfl

/-- `∑_{k<r} 2^k = 2^r - 1`. -/
theorem sum_two_pow_int (r : ℕ) : ∑ k ∈ range r, (2 : ℤ) ^ k = 2 ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih => rw [sum_range_succ, ih, pow_succ]; ring

/-! ### The carry recursion for one form -/

variable {t : ℕ}

/-- The input of the form at level `i`: `W c · x_(i)`, with `x_(i)` the digits of `x` at level `i`. -/
def flvl (W : ℕ) (c : Fin t → ℤ) (x : Fin t → ℕ) (i : ℕ) : ℤ :=
  (W : ℤ) * dotZ c (fun e => bit (x e) i)

/-- The carries `κ_i` of `φ(x) = W c · x + β` read from the bottom bit. -/
def fcarry (W : ℕ) (c : Fin t → ℤ) (x : Fin t → ℕ) (β : ℤ) : ℕ → ℤ
  | 0 => 0
  | i + 1 => (flvl W c x i + eps2 β i + fcarry W c x β i) / 2

/-- The outputs `o_i = (W c · x_(i) + ε_i(β) + κ_i) mod 2`. -/
def fout (W : ℕ) (c : Fin t → ℤ) (x : Fin t → ℕ) (β : ℤ) (i : ℕ) : ℤ :=
  (flvl W c x i + eps2 β i + fcarry W c x β i) % 2

theorem out_zero_or_one (W : ℕ) (c : Fin t → ℤ) (x : Fin t → ℕ) (β : ℤ) (i : ℕ) :
    fout W c x β i = 0 ∨ fout W c x β i = 1 := Int.emod_two_eq_zero_or_one _

/-- The telescoping identity, from any level `i₀`. -/
theorem carry_telescope (W : ℕ) (c : Fin t → ℤ) (x : Fin t → ℕ) (β : ℤ) (i₀ r : ℕ) :
    ∑ k ∈ range r, fout W c x β (i₀ + k) * 2 ^ k + 2 ^ r * fcarry W c x β (i₀ + r) =
      ∑ k ∈ range r, 2 ^ k * (flvl W c x (i₀ + k) + eps2 β (i₀ + k)) + fcarry W c x β i₀ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, sum_range_succ]
    have h := Int.emod_add_mul_ediv (flvl W c x (i₀ + r) + eps2 β (i₀ + r) + fcarry W c x β (i₀ + r)) 2
    have hc : fcarry W c x β (i₀ + (r + 1)) =
        (flvl W c x (i₀ + r) + eps2 β (i₀ + r) + fcarry W c x β (i₀ + r)) / 2 := rfl
    have ho : fout W c x β (i₀ + r) =
        (flvl W c x (i₀ + r) + eps2 β (i₀ + r) + fcarry W c x β (i₀ + r)) % 2 := rfl
    rw [hc, ho, pow_succ]
    linear_combination ih + 2 ^ r * h

/-- `∑_{k<r} 2^k (W c · x_(i₀+k)) = W c · U` with `U_e = ⌊x_e/2^{i₀}⌋ mod 2^r`. -/
theorem sum_lvl (W : ℕ) (c : Fin t → ℤ) (x : Fin t → ℕ) (i₀ r : ℕ) :
    ∑ k ∈ range r, 2 ^ k * flvl W c x (i₀ + k) =
      (W : ℤ) * dotZ c (fun e => x e / 2 ^ i₀ % 2 ^ r) := by
  unfold flvl dotZ
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  have h := sum_bit_eq_mod (x e / 2 ^ i₀) r
  simp only [bit_div] at h
  rw [← h, mul_sum, mul_sum]
  apply sum_congr rfl
  intro k _
  ring

/-- `∑_{k<r} 2^k ε_{i₀+k}(β) = ⌊β/2^{i₀}⌋ mod 2^r`. -/
theorem sum_eps2 (β : ℤ) (i₀ r : ℕ) :
    ∑ k ∈ range r, 2 ^ k * eps2 β (i₀ + k) = β / 2 ^ i₀ % 2 ^ r := by
  rw [emod_two_pow_eq_sum]
  apply sum_congr rfl
  intro k _
  rw [eps2_ediv]; ring

/-- `0 ≤ ∑_{k<r} o_{i₀+k} 2^k < 2^r`. -/
theorem sum_out_bounds (W : ℕ) (c : Fin t → ℤ) (x : Fin t → ℕ) (β : ℤ) (i₀ r : ℕ) :
    0 ≤ ∑ k ∈ range r, fout W c x β (i₀ + k) * 2 ^ k ∧
      ∑ k ∈ range r, fout W c x β (i₀ + k) * 2 ^ k < 2 ^ r := by
  constructor
  · apply sum_nonneg; intro k _
    rcases out_zero_or_one W c x β (i₀ + k) with h | h <;> rw [h] <;> positivity
  · have : ∑ k ∈ range r, fout W c x β (i₀ + k) * 2 ^ k ≤ ∑ k ∈ range r, (2 : ℤ) ^ k := by
      apply sum_le_sum; intro k _
      rcases out_zero_or_one W c x β (i₀ + k) with h | h <;> rw [h] <;> simp
    rw [sum_two_pow_int] at this; linarith

/-- **The block formula** (the paragraph before Lemma `lem:forcing`): on the block
`[i₀, i₀ + r)`, with content `U_e = ⌊x_e/2^{i₀}⌋ mod 2^r` and `β^blk = ⌊β/2^{i₀}⌋ mod 2^r`, the carry
leaving the block is `⌊(W c · U + β^blk + κ_{i₀})/2^r⌋`, and the outputs are the binary digits of
`(W c · U + β^blk + κ_{i₀}) mod 2^r`. -/
theorem block_formula (W : ℕ) (c : Fin t → ℤ) (x : Fin t → ℕ) (β : ℤ) (i₀ r : ℕ) :
    fcarry W c x β (i₀ + r) = ((W : ℤ) * dotZ c (fun e => x e / 2 ^ i₀ % 2 ^ r) +
        β / 2 ^ i₀ % 2 ^ r + fcarry W c x β i₀) / 2 ^ r ∧
    ∑ k ∈ range r, fout W c x β (i₀ + k) * 2 ^ k = ((W : ℤ) * dotZ c (fun e => x e / 2 ^ i₀ % 2 ^ r) +
        β / 2 ^ i₀ % 2 ^ r + fcarry W c x β i₀) % 2 ^ r := by
  have htel := carry_telescope W c x β i₀ r
  have hsplit : ∑ k ∈ range r, 2 ^ k * (flvl W c x (i₀ + k) + eps2 β (i₀ + k)) =
      ∑ k ∈ range r, 2 ^ k * flvl W c x (i₀ + k) + ∑ k ∈ range r, 2 ^ k * eps2 β (i₀ + k) := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro k _; ring
  rw [hsplit, sum_lvl, sum_eps2] at htel
  obtain ⟨h0, h1⟩ := sum_out_bounds W c x β i₀ r
  obtain ⟨hq, hr⟩ := (Int.ediv_emod_unique (by positivity : (0 : ℤ) < 2 ^ r)).2 ⟨htel, h0, h1⟩
  exact ⟨hq.symm, hr.symm⟩

/-- `∑_{k<n} o_k 2^k = φ(x) mod 2^n`. -/
theorem sum_out_eq_emod (W : ℕ) (c : Fin t → ℤ) (x : Fin t → ℕ) (β : ℤ) (n : ℕ) :
    ∑ k ∈ range n, fout W c x β k * 2 ^ k = ((W : ℤ) * dotZ c x + β) % 2 ^ n := by
  have h := (block_formula W c x β 0 n).2
  simp only [zero_add, pow_zero, Nat.div_one, Int.ediv_one] at h
  rw [h, show fcarry W c x β 0 = 0 from rfl, add_zero]
  have h1 : dotZ c x - dotZ c (fun e => x e % 2 ^ n) = 2 ^ n * dotZ c (fun e => x e / 2 ^ n) := by
    unfold dotZ
    rw [← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro e _
    have hx : ((x e : ℕ) : ℤ) = 2 ^ n * ((x e / 2 ^ n : ℕ) : ℤ) + ((x e % 2 ^ n : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod (x e) (2 ^ n)).symm
    rw [hx]; ring
  have h2 := Int.mul_ediv_add_emod β (2 ^ n)
  have hd : (2 : ℤ) ^ n ∣ ((W : ℤ) * dotZ c x + β) -
      ((W : ℤ) * dotZ c (fun e => x e % 2 ^ n) + β % 2 ^ n) :=
    ⟨(W : ℤ) * dotZ c (fun e => x e / 2 ^ n) + β / 2 ^ n, by linear_combination (W : ℤ) * h1 - h2⟩
  exact Int.modEq_iff_dvd.2 hd

/-- **The outputs are the digits of `φ(x)`**: `o_i = ε_i(W c · x + β)` for every `i`. -/
theorem out_eq_eps2 (W : ℕ) (c : Fin t → ℤ) (x : Fin t → ℕ) (β : ℤ) (i : ℕ) :
    fout W c x β i = eps2 ((W : ℤ) * dotZ c x + β) i := by
  have h1 := sum_out_eq_emod W c x β (i + 1)
  have h0 := sum_out_eq_emod W c x β i
  rw [sum_range_succ, emod_two_pow_succ, ← h0] at h1
  have h2 : (2 : ℤ) ^ i ≠ 0 := by positivity
  have : fout W c x β i * 2 ^ i = eps2 ((W : ℤ) * dotZ c x + β) i * 2 ^ i := by linarith
  exact mul_right_cancel₀ h2 this

/-- `s(φ(x)) = ∑_{i<L} o_i` when `0 ≤ φ(x) < 2^L`. -/
theorem s_phi_eq (W : ℕ) (c : Fin t → ℤ) (x : Fin t → ℕ) (β : ℤ) {L : ℕ}
    (h0 : 0 ≤ (W : ℤ) * dotZ c x + β) (hL : (W : ℤ) * dotZ c x + β < 2 ^ L) :
    (s ((W : ℤ) * dotZ c x + β).toNat : ℤ) = ∑ i ∈ range L, fout W c x β i := by
  set φ := (W : ℤ) * dotZ c x + β with hφ
  have hφn : ((φ.toNat : ℕ) : ℤ) = φ := Int.toNat_of_nonneg h0
  have hlt : φ.toNat < 2 ^ L := by
    have : ((φ.toNat : ℕ) : ℤ) < ((2 ^ L : ℕ) : ℤ) := by rw [hφn]; exact_mod_cast hL
    exact_mod_cast this
  rw [s_eq_sum_bit hlt]
  push_cast
  apply sum_congr rfl
  intro i _
  rw [out_eq_eps2, ← hφ, ← eps2_natCast, hφn]

/-- **The carry bound**: with `|c_e| ≤ C₀`, every carry satisfies `|κ_i| ≤ A_t + 1`,
`A_t = t C₀ W`. -/
theorem abs_carry_le (W : ℕ) {C₀ : ℕ} (c : Fin t → ℤ) (hc : ∀ e, |c e| ≤ C₀) (x : Fin t → ℕ)
    (β : ℤ) (i : ℕ) : |fcarry W c x β i| ≤ (t * C₀ * W : ℕ) + 1 := by
  have hlvl : ∀ i, |flvl W c x i| ≤ (t * C₀ * W : ℕ) := by
    intro i
    unfold flvl
    have hb : ∀ e, bit (x e) i ≤ 1 := fun e => by unfold bit; omega
    have h := abs_dotZ_le (m' := 1) hc hb
    rw [abs_mul, Nat.abs_cast]
    calc (W : ℤ) * |dotZ c (fun e => bit (x e) i)| ≤ (W : ℤ) * ((C₀ * t * 1 : ℕ) : ℤ) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = ((t * C₀ * W : ℕ) : ℤ) := by push_cast; ring
  induction i with
  | zero => simp [fcarry]; positivity
  | succ i ih =>
    have hl := hlvl i
    have he0 := eps2_nonneg β i
    have he1 := eps2_le_one β i
    show |(flvl W c x i + eps2 β i + fcarry W c x β i) / 2| ≤ _
    rw [abs_le] at ih hl ⊢
    constructor <;> omega

/-- **A window of `0`s**: if the digits of `β` are `0` on `[i₀, i₀ + r)`, the carry leaving the
block is `blockCarry W r c U κ_{i₀}` (the formula of `ForcingBlocks.lean`), with `U` the content
of `x` on the block. -/
theorem block_carry_zeros (W : ℕ) (c : Fin t → ℤ) (x : Fin t → ℕ) (β : ℤ) (i₀ r : ℕ)
    (hβ : ∀ k < r, eps2 β (i₀ + k) = 0) :
    fcarry W c x β (i₀ + r) =
      blockCarry W r c (fun e => x e / 2 ^ i₀ % 2 ^ r) (fcarry W c x β i₀) := by
  have hblk : β / 2 ^ i₀ % 2 ^ r = 0 := by
    rw [← sum_eps2]
    apply sum_eq_zero; intro k hk
    rw [hβ k (mem_range.1 hk), mul_zero]
  rw [(block_formula W c x β i₀ r).1, hblk, add_zero]
  rfl

/-- **A window of `1`s**: if the digits of `β` are `1` on `[i₀, i₀ + r)`, the relabeled carries
`κ - 1` satisfy the formula of `ForcingBlocks.lean`:
`κ_{i₀+r} - 1 = blockCarry W r c U (κ_{i₀} - 1)`. -/
theorem block_carry_ones (W : ℕ) (c : Fin t → ℤ) (x : Fin t → ℕ) (β : ℤ) (i₀ r : ℕ)
    (hβ : ∀ k < r, eps2 β (i₀ + k) = 1) :
    fcarry W c x β (i₀ + r) - 1 =
      blockCarry W r c (fun e => x e / 2 ^ i₀ % 2 ^ r) (fcarry W c x β i₀ - 1) := by
  have hblk : β / 2 ^ i₀ % 2 ^ r = 2 ^ r - 1 := by
    rw [← sum_eps2, ← sum_two_pow_int]
    apply sum_congr rfl; intro k hk
    rw [hβ k (mem_range.1 hk), mul_one]
  rw [(block_formula W c x β i₀ r).1, hblk]
  unfold blockCarry
  have h2r : (2 : ℤ) ^ r ≠ 0 := by positivity
  rw [show (W : ℤ) * dotZ c (fun e => x e / 2 ^ i₀ % 2 ^ r) + (2 ^ r - 1) + fcarry W c x β i₀ =
      ((W : ℤ) * dotZ c (fun e => x e / 2 ^ i₀ % 2 ^ r) + (fcarry W c x β i₀ - 1)) + 1 * 2 ^ r by
      ring, Int.add_mul_ediv_right _ _ h2r]
  ring

/-- **A window of constant digits `b ∈ {0, 1}`**: the relabeled carries `κ - b` satisfy the
formula of `ForcingBlocks.lean`: `κ_{i₀+r} - b = blockCarry W r c U (κ_{i₀} - b)`. -/
theorem block_carry_window (W : ℕ) (c : Fin t → ℤ) (x : Fin t → ℕ) (β : ℤ) (i₀ r : ℕ) {b : ℤ}
    (hb : b = 0 ∨ b = 1) (hβ : ∀ k < r, eps2 β (i₀ + k) = b) :
    fcarry W c x β (i₀ + r) - b =
      blockCarry W r c (fun e => x e / 2 ^ i₀ % 2 ^ r) (fcarry W c x β i₀ - b) := by
  rcases hb with rfl | rfl
  · simp only [sub_zero]; exact block_carry_zeros W c x β i₀ r hβ
  · exact block_carry_ones W c x β i₀ r hβ

/-- **Lemma `lem:forcing` on real digits.** Let `v₀ ∈ {0, …, m'}^t` with `c · v₀ ≠ 0`,
`2^r ≥ 4W(C₀ + 2)² t m'`, `U₀ = (C₀ + 2) v₀`, and let the digits of `β` be constant (`b ∈ {0, 1}`)
on the levels `[i₀, i₀ + 2r)`. (i) If `x` has content `U₀` on the two blocks `[i₀, i₀ + r)` and
`[i₀ + r, i₀ + 2r)`, the relabeled carry `κ_{i₀+2r} - b` is `c*` (`cstar c v₀`), whatever `κ_{i₀}`.
(ii) If `κ_{i₀} - b = c*` and `x` has content `U₀` or `U₀ + e_{e₀}` on `[i₀, i₀ + r)`, then
`κ_{i₀+r} - b = c*`. The entering carries are in range by `abs_carry_le`. -/
theorem forcing_real {C₀ W m' r : ℕ} (hW : 1 ≤ W) (c : Fin t → ℤ) (hc : ∀ e, |c e| ≤ C₀)
    (v₀ : Fin t → ℕ) (hv : ∀ e, v₀ e ≤ m') (hcv : dotZ c v₀ ≠ 0)
    (hr : 4 * W * (C₀ + 2) ^ 2 * t * m' ≤ 2 ^ r) (x : Fin t → ℕ) (β : ℤ) (i₀ : ℕ) {b : ℤ}
    (hb : b = 0 ∨ b = 1) (hβ : ∀ k < 2 * r, eps2 β (i₀ + k) = b) :
    ((∀ e, x e / 2 ^ i₀ % 2 ^ r = (C₀ + 2) * v₀ e) →
      (∀ e, x e / 2 ^ (i₀ + r) % 2 ^ r = (C₀ + 2) * v₀ e) →
      fcarry W c x β (i₀ + 2 * r) - b = cstar c v₀) ∧
    (fcarry W c x β i₀ - b = cstar c v₀ →
      ((fun e => x e / 2 ^ i₀ % 2 ^ r) = (fun e => (C₀ + 2) * v₀ e) ∨
        ∃ e₀, (fun e => x e / 2 ^ i₀ % 2 ^ r) =
          Function.update (fun e => (C₀ + 2) * v₀ e) e₀ ((C₀ + 2) * v₀ e₀ + 1)) →
      fcarry W c x β (i₀ + r) - b = cstar c v₀) := by
  obtain ⟨hF1, hF2, hF3⟩ := lemma_forcing hW c hc v₀ hv hcv hr
  have hw1 := block_carry_window W c x β i₀ r hb (fun k hk => hβ k (by omega))
  have hw2 := block_carry_window W c x β (i₀ + r) r hb (fun k hk => by
    rw [show i₀ + r + k = i₀ + (r + k) by omega]; exact hβ (r + k) (by omega))
  refine ⟨fun hU1 hU2 => ?_, fun hκ hU => ?_⟩
  · have hU1' : (fun e => x e / 2 ^ i₀ % 2 ^ r) = (fun e => (C₀ + 2) * v₀ e) := funext hU1
    have hU2' : (fun e => x e / 2 ^ (i₀ + r) % 2 ^ r) = (fun e => (C₀ + 2) * v₀ e) := funext hU2
    rw [hU1'] at hw1
    rw [hU2', hw1] at hw2
    rw [show i₀ + 2 * r = i₀ + r + r by ring, hw2]
    have hk := abs_carry_le W c hc x β i₀
    rw [abs_le] at hk
    apply hF1 <;> rcases hb with rfl | rfl <;> omega
  · rw [hw1, hκ]
    rcases hU with h | ⟨e₀, h⟩
    · rw [h]; exact hF2
    · rw [h]; exact hF3 e₀

/-- **Lemma `lem:coalesce` (a) on real digits**: if the content `U` of `x` on the block
`[i₀, i₀ + r)` is coalescing (for the digits `β_j^{blk} = ⌊β_j/2^{i₀}⌋ mod 2^r` of the `β_j` there,
with `A = t C₀ W`), then the carry of each form at level `i₀ + r` is
`⌊(W c_j · U + β_j^{blk})/2^r⌋`: it depends on `x` only through `U`, not on the digits of `x` below
`i₀`. -/
theorem coalesce_real {m W r C₀ : ℕ} (c : Fin m → Fin t → ℤ) (hc : ∀ j e, |c j e| ≤ C₀)
    (β : Fin m → ℤ) (x : Fin t → ℕ) (i₀ : ℕ)
    (hU : IsCoalescing W r (t * C₀ * W) c (fun j => (β j / 2 ^ i₀ % 2 ^ r).toNat)
      (fun e => x e / 2 ^ i₀ % 2 ^ r)) (j : Fin m) :
    fcarry W (c j) x (β j) (i₀ + r) =
      ((W : ℤ) * dotZ (c j) (fun e => x e / 2 ^ i₀ % 2 ^ r) + β j / 2 ^ i₀ % 2 ^ r) / 2 ^ r := by
  have hb : (((β j / 2 ^ i₀ % 2 ^ r).toNat : ℕ) : ℤ) = β j / 2 ^ i₀ % 2 ^ r :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
  have h := coalescing_carry hU j (abs_carry_le W (c j) (hc j) x (β j) i₀)
  simp only [hb] at h
  rw [(block_formula W (c j) x (β j) i₀ r).1, h]

/-- `ε_k(z mod 2^R) = ε_k(z)` for `k < R`. -/
theorem eps2_emod (z : ℤ) {R k : ℕ} (hk : k < R) : eps2 (z % 2 ^ R) k = eps2 z k := by
  unfold eps2
  have h2k : (2 : ℤ) ^ k ≠ 0 := by positivity
  have hsplit : (2 : ℤ) ^ R = 2 ^ k * (2 * 2 ^ (R - k - 1)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have e := Int.emod_add_mul_ediv z (2 ^ R)
  have hz : z = z % 2 ^ R + 2 ^ k * (2 * (2 ^ (R - k - 1) * (z / 2 ^ R))) := by
    linear_combination -e + (z / 2 ^ R) * hsplit
  conv_rhs => rw [hz]
  rw [Int.add_mul_ediv_left _ _ h2k, Int.add_mul_emod_self_left]

/-- **The digit sum of a block's outputs**: on a window where the digits of `β` all equal `b`,
`∑_{k<R} o_{i₀+k} = s((W c · U + κ̃) mod 2^R)` (`sOut` of `Toggles.lean`), with `U` the content of
`x` on the block and `κ̃ = κ_{i₀} - b` the relabeled entering carry. -/
theorem block_digit_sum (W : ℕ) (c : Fin t → ℤ) (x : Fin t → ℕ) (β : ℤ) (i₀ R : ℕ) {b : ℤ}
    (hβ : ∀ k < R, eps2 β (i₀ + k) = b) :
    ∑ k ∈ range R, fout W c x β (i₀ + k) =
      (sOut R ((W : ℤ) * dotZ c (fun e => x e / 2 ^ i₀ % 2 ^ R) + (fcarry W c x β i₀ - b)) : ℤ) := by
  set φ := (W : ℤ) * dotZ c x + β with hφ
  set N := (W : ℤ) * dotZ c (fun e => x e / 2 ^ i₀ % 2 ^ R) + (fcarry W c x β i₀ - b) with hN
  have hblk : β / 2 ^ i₀ % 2 ^ R = b * (2 ^ R - 1) := by
    rw [← sum_eps2, ← sum_two_pow_int, mul_sum]
    apply sum_congr rfl; intro k hk
    rw [hβ k (mem_range.1 hk)]; ring
  have h2 := (block_formula W c x β i₀ R).2
  rw [hblk, show (W : ℤ) * dotZ c (fun e => x e / 2 ^ i₀ % 2 ^ R) + b * (2 ^ R - 1) +
      fcarry W c x β i₀ = N + b * 2 ^ R by rw [hN]; ring, Int.add_mul_emod_self_right] at h2
  -- the outputs are the digits of `⌊φ/2^{i₀}⌋`
  have hout : ∀ k, fout W c x β (i₀ + k) = eps2 (φ / 2 ^ i₀) k := by
    intro k; rw [out_eq_eps2, eps2_ediv]
  have hV : φ / 2 ^ i₀ % 2 ^ R = N % 2 ^ R := by
    rw [emod_two_pow_eq_sum, ← h2]
    apply sum_congr rfl; intro k _; rw [hout]
  have hV0 : 0 ≤ N % 2 ^ R := Int.emod_nonneg _ (by positivity)
  have hVlt : (N % 2 ^ R).toNat < 2 ^ R := by
    have h := Int.emod_lt_of_pos N (by positivity : (0 : ℤ) < 2 ^ R)
    have : (((N % 2 ^ R).toNat : ℕ) : ℤ) < ((2 ^ R : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hV0]; exact_mod_cast h
    exact_mod_cast this
  unfold sOut
  rw [s_eq_sum_bit hVlt]
  push_cast
  apply sum_congr rfl
  intro k hk
  rw [← eps2_natCast, Int.toNat_of_nonneg hV0, ← hV, eps2_emod _ (mem_range.1 hk), hout]

/-- **Lemma `lem:T` on real digits.** In the setting of `lemma_toggles`, let the digits of `β` be
all `b ∈ {0, 1}` on the block `[i₀, i₀ + R)`, and let `x`, `x'` have contents `X_M = 2^M Y + Z` and
`X_{M+1} = 2^{M+1} Y + Z` there, each entered with the relabeled carry `c*`. Then both leave the
relabeled carry `c*`, and the digit sums of their outputs on the block differ by `δ(Y, Z)`. -/
theorem toggles_real {C₀ W m M R : ℕ} (hW : 1 ≤ W) (c : Fin t → ℤ) (hC : ∀ e, |c e| ≤ C₀)
    (Y : Fin t → ℕ) (hY : ∀ e, Y e ≤ m + 1) (hcY : dotZ c Y ≠ 0) (Z : Fin t → ℤ)
    (hZ : 4 * W * |dotZZ c Z| < 2 ^ M) (hX0 : ∀ e, 0 ≤ 2 ^ M * (Y e : ℤ) + Z e)
    (hR : 2 ^ (M + 5) * (W * C₀ * t * (m + 1)) ≤ 2 ^ R)
    (x x' : Fin t → ℕ) (β : ℤ) (i₀ : ℕ) {b : ℤ} (hb : b = 0 ∨ b = 1)
    (hβ : ∀ k < R, eps2 β (i₀ + k) = b)
    (hx : ∀ e, x e / 2 ^ i₀ % 2 ^ R = (2 ^ M * (Y e : ℤ) + Z e).toNat)
    (hx' : ∀ e, x' e / 2 ^ i₀ % 2 ^ R = (2 ^ (M + 1) * (Y e : ℤ) + Z e).toNat)
    (hκ : fcarry W c x β i₀ - b = if 0 < dotZ c Y then 0 else -1)
    (hκ' : fcarry W c x' β i₀ - b = if 0 < dotZ c Y then 0 else -1) :
    fcarry W c x β (i₀ + R) - b = (if 0 < dotZ c Y then 0 else -1) ∧
    fcarry W c x' β (i₀ + R) - b = (if 0 < dotZ c Y then 0 else -1) ∧
    ∑ k ∈ range R, fout W c x' β (i₀ + k) - ∑ k ∈ range R, fout W c x β (i₀ + k) =
      deltaT (dotZ c Y) (dotZZ c Z) := by
  obtain ⟨h1, h2, h3⟩ := lemma_toggles hW c hC Y hY hcY Z hZ hX0 hR
  have hU : (fun e => x e / 2 ^ i₀ % 2 ^ R) = fun e => (2 ^ M * (Y e : ℤ) + Z e).toNat := funext hx
  have hU' : (fun e => x' e / 2 ^ i₀ % 2 ^ R) =
      fun e => (2 ^ (M + 1) * (Y e : ℤ) + Z e).toNat := funext hx'
  have w1 := block_carry_window W c x β i₀ R hb hβ
  have w2 := block_carry_window W c x' β i₀ R hb hβ
  have d1 := block_digit_sum W c x β i₀ R hβ
  have d2 := block_digit_sum W c x' β i₀ R hβ
  rw [hU, hκ] at w1 d1
  rw [hU', hκ'] at w2 d2
  refine ⟨w1.trans h1, w2.trans h2, ?_⟩
  rw [d1, d2]
  exact h3

end DigitSums

#print axioms DigitSums.out_eq_eps2
#print axioms DigitSums.block_formula
#print axioms DigitSums.block_carry_ones
#print axioms DigitSums.forcing_real
#print axioms DigitSums.coalesce_real
#print axioms DigitSums.toggles_real
