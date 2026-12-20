/-
  ReadB/Encode.lean — reading the fields of the language 𝒫 (paper §9, Definition of 𝒫):
  segments of `List.ofFn`, binary header integers, coefficient vectors, exclusive-or of blocks.
-/
import ReadB.Spec

open Polynomial Finset

namespace ReadB

/-! ### Segments -/

theorem seg_ofFn {N : ℕ} (x : Fin N → Bool) (start len : ℕ) (h : start + len ≤ N) :
    seg (List.ofFn x) start len = List.ofFn (fun j : Fin len => x ⟨start + j, by omega⟩) := by
  apply List.ext_getElem
  · simp [seg]; omega
  · intro i h1 h2
    simp [seg]

/-! ### Header integers (most significant bit first) -/

theorem foldl_bits_affine (L : List Bool) (a : ℕ) :
    L.foldl (fun acc b => 2 * acc + if b then 1 else 0) a
      = a * 2 ^ L.length + L.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0 := by
  induction L generalizing a with
  | nil => simp
  | cons b L ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, ih (2 * 0 + _)]
    ring

theorem bitsNat_testBit : ∀ (ℓ D : ℕ), D < 2 ^ ℓ →
    bitsNat (List.ofFn (fun j : Fin ℓ => D.testBit (ℓ - 1 - j))) = D
  | 0, D, h => by simp [bitsNat]; omega
  | ℓ + 1, D, h => by
    unfold bitsNat
    rw [List.ofFn_succ, List.foldl_cons, foldl_bits_affine, List.length_ofFn]
    have hrest : (List.ofFn fun j : Fin ℓ => D.testBit (ℓ + 1 - 1 - (j.succ : ℕ)))
        = List.ofFn fun j : Fin ℓ => (D % 2 ^ ℓ).testBit (ℓ - 1 - j) := by
      congr 1; ext j
      rw [Nat.testBit_mod_two_pow]
      simp only [Fin.val_succ]
      have : ℓ + 1 - 1 - (j + 1) = ℓ - 1 - j := by omega
      rw [this]
      simp; omega
    rw [hrest]
    have ih := bitsNat_testBit ℓ (D % 2 ^ ℓ) (Nat.mod_lt _ (by positivity))
    unfold bitsNat at ih
    rw [ih]
    simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel]
    have hd := Nat.div_add_mod D (2 ^ ℓ)
    have hq : D / 2 ^ ℓ < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [pow_succ] at h; linarith
    rw [Nat.testBit_eq_decide_div_mod_eq]  -- testBit ℓ = decide (D / 2^ℓ % 2 = 1)
    rcases (show D / 2 ^ ℓ = 0 ∨ D / 2 ^ ℓ = 1 by
        generalize D / 2 ^ ℓ = q at hq ⊢; omega) with h0 | h1
    · rw [h0] at hd ⊢; simp; omega
    · rw [h1] at hd ⊢; simp; omega

/-! ### Coefficient vectors -/

theorem bitsPoly_ofFn {n : ℕ} (f : Fin n → Bool) :
    bitsPoly (List.ofFn f) = ∑ j : Fin n, if f j then (X : (ZMod 2)[X]) ^ (j : ℕ) else 0 := by
  unfold bitsPoly
  exact Fintype.sum_equiv (finCongr (List.length_ofFn)) _ _ (fun j => by simp <;> rfl)

/-! ### Exclusive-or of blocks -/

/-- `bxor b s j` = exclusive-or of `b 0 j, …, b (s-1) j`. -/
def bxor {n : ℕ} (b : ℕ → Fin n → Bool) : ℕ → Fin n → Bool
  | 0 => fun _ => false
  | s + 1 => fun j => xor (bxor b s j) (b s j)

theorem zipWith_xor_ofFn {n : ℕ} (f g : Fin n → Bool) :
    List.zipWith xor (List.ofFn f) (List.ofFn g) = List.ofFn fun j => xor (f j) (g j) := by
  apply List.ext_getElem <;> simp

theorem xorBlocks_ofFn {n : ℕ} (b : ℕ → Fin n → Bool) (s : ℕ) :
    xorBlocks n s (fun p => List.ofFn (b p)) = List.ofFn (bxor b s) := by
  unfold xorBlocks
  induction s with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, bxor]
    apply List.ext_getElem <;> simp
  | succ s ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, bxor]
    exact zipWith_xor_ofFn _ _

/-- Replacing block `p < s` by `y` exclusive-ors `y` into the sum of the other blocks. -/
theorem bxor_update {n : ℕ} (b : ℕ → Fin n → Bool) (p : ℕ) (y : Fin n → Bool) :
    ∀ s, p < s → ∀ j, bxor (fun q => if q = p then y else b q) s j
      = xor (y j) (bxor (fun q => if q = p then (fun _ => false) else b q) s j) := by
  intro s
  induction s with
  | zero => intro h; omega
  | succ s ih =>
    intro hp j
    simp only [bxor]
    by_cases hsp : s = p
    · subst hsp
      simp only [if_true]
      -- below p the two sums agree
      have hagree : ∀ t, t ≤ s → bxor (fun q => if q = s then y else b q) t j
          = bxor (fun q => if q = s then (fun _ => false) else b q) t j := by
        intro t
        induction t with
        | zero => intro _; rfl
        | succ t iht =>
          intro ht
          simp only [bxor]
          rw [iht (by omega)]
          simp [show t ≠ s by omega]
      rw [hagree s le_rfl]
      cases y j <;> simp
    · have hp' : p < s := by omega
      rw [ih hp' j]
      simp only [show s ≠ p from hsp, if_false]
      cases y j <;> simp

end ReadB
