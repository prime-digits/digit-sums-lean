import Mathlib
import DigitSums.H1.EndBlockDigits

/-!
# Paper 1 v4.3, `prop:struct-decomp`: digit-block arithmetic

Elementary digit identities used to rewrite the run phases of the terminal (light) part,
`e(u(⌊m/B^i⌋ - B^{j-i}⌊m/B^j⌋)/r')` in the grouped radix `B = b^h`, as base-`b` block values,
and to split a block value into a frozen part and a free run `x_R`.

Unconditional; no `sorry`.
-/

namespace DigitSums.H1.StructDecomp

open scoped BigOperators
open Finset DigitSums.H1.EndBlock

/-- Base-`b` value of the positions `[p, q)`: `∑_{s ∈ [p,q)} ε_s(m) b^{s-p}`. -/
def bval (b p q m : ℕ) : ℕ := ∑ s ∈ Ico p q, dig b s m * b ^ (s - p)

lemma dig_div_pow (b k p m : ℕ) : dig b k (m / b ^ p) = dig b (p + k) m := by
  unfold dig
  rw [Nat.div_div_eq_div_mul, ← pow_add]

/-- `⌊m/b^p⌋ mod b^L` is the base-`b` value of positions `[p, p+L)`. -/
lemma div_pow_mod_eq_bval (b p L m : ℕ) : (m / b ^ p) % b ^ L = bval b p (p + L) m := by
  rw [mod_pow_eq_sum_dig, bval, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dig_div_pow]

/-- The paper's run expression: `⌊m/B^i⌋ - B^{j-i}⌊m/B^j⌋ = ⌊m/B^i⌋ mod B^{j-i}` (as reals). -/
lemma run_expr_eq_mod (B i j m : ℕ) (hij : i ≤ j) :
    ((m / B ^ i : ℕ) : ℝ) - (B : ℝ) ^ (j - i) * ((m / B ^ j : ℕ) : ℝ) =
      (((m / B ^ i) % B ^ (j - i) : ℕ) : ℝ) := by
  have hj : m / B ^ j = (m / B ^ i) / B ^ (j - i) := by
    rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' hij]
  have key := Nat.mod_add_div (m / B ^ i) (B ^ (j - i))
  rw [hj]
  have := congrArg (Nat.cast : ℕ → ℝ) key
  push_cast at this
  linarith

/-- In the grouped radix `B = b^h`, letters `[i, j)` of `m` are base-`b` positions `[hi, hj)`. -/
lemma run_expr_eq_bval (b h i j m : ℕ) (hij : i ≤ j) :
    ((m / (b ^ h) ^ i : ℕ) : ℝ) - ((b ^ h : ℕ) : ℝ) ^ (j - i) * ((m / (b ^ h) ^ j : ℕ) : ℝ) =
      (bval b (h * i) (h * j) m : ℝ) := by
  rw [run_expr_eq_mod _ _ _ _ hij, ← pow_mul, ← pow_mul, div_pow_mod_eq_bval]
  congr 2
  rw [Nat.mul_sub, Nat.add_sub_cancel' (Nat.mul_le_mul_left h hij)]

/-- The base-`B` letter `ℓ` of `m` is the base-`b` value of positions `[hℓ, h(ℓ+1))`. -/
lemma letter_eq_bval (b h ℓ m : ℕ) :
    (m / (b ^ h) ^ ℓ) % b ^ h = bval b (h * ℓ) (h * (ℓ + 1)) m := by
  rw [← pow_mul, div_pow_mod_eq_bval]
  ring_nf

/-- A block value determined by digit values: if `dig b s m = dv s` on `[p,q)` then
`bval b p q m = ∑_{s∈[p,q)} dv s b^{s-p}`. -/
lemma bval_congr {b p q m : ℕ} {dv : ℕ → ℕ} (h : ∀ s ∈ Ico p q, dig b s m = dv s) :
    bval b p q m = ∑ s ∈ Ico p q, dv s * b ^ (s - p) :=
  Finset.sum_congr rfl fun s hs => by rw [h s hs]

/-- Splitting a block `[p,q)` at a free run `[st, st+len) ⊆ [p,q)` (or `len = 0`):
`bval = ∑_{s ∉ run} ε_s b^{s-p} + b^{st-p} x_R`, with `x_R = ∑_{k<len} ε_{st+k} b^k`. -/
lemma bval_split (b p q st len m : ℕ) (hst : p ≤ st) (hend : len = 0 ∨ st + len ≤ q) :
    bval b p q m =
      (∑ s ∈ (Ico p q).filter (fun s => ¬ (st ≤ s ∧ s < st + len)), dig b s m * b ^ (s - p)) +
        b ^ (st - p) * ∑ k ∈ range len, dig b (st + k) m * b ^ k := by
  unfold bval
  rw [← Finset.sum_filter_add_sum_filter_not (Ico p q) (fun s => st ≤ s ∧ s < st + len), add_comm]
  congr 1
  have hset : (Ico p q).filter (fun s => st ≤ s ∧ s < st + len) = Ico st (st + len) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro ⟨h1, h2⟩
      rcases hend with h0 | h0
      · omega
      · exact ⟨⟨by omega, by omega⟩, h1, h2⟩
  rw [hset, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
  simp only [Nat.add_sub_cancel_left]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : st + k - p = (st - p) + k := by omega
  rw [this, pow_add]; ring

end DigitSums.H1.StructDecomp
