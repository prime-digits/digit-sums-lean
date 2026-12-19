import Mathlib
import DigitSums.H1A.InternalSpecs

/-!
# Arithmetic of operands and carries (`ColumnArith`)

Two elementary steps of the column bound in Paper 1 v4.3 `prop:sampler` (`P1v43.tex` l. 415):

* `sum_piFinset_range_mod`: "assign each nuisance an independent uniform operand
  `t_i ∈ [0, L)`; then `∑_i t_i mod L` is uniform in `[0, L)`" — exactly,
  `∑_{t ∈ [0,L)^{s+1}} f((∑ t_i) mod L) = L^s ∑_{t<L} f t`.
* `blockWord_sum`: the block word of a sum of nonnegative integers is the sum of the block words
  plus the *carry quotient* `(∑_i (a_i mod 2^{lo})) / 2^{lo}`, and `carry_lt_card`: the carry is
  less than the number of summands.  After the carry (and the wrap quotient) is fixed by a
  Fourier expansion, every table is a function of cyclic block sums of the operands with fixed
  offsets, which is the special form `ColumnCS.specF` used in `ColumnDecouple`.
-/

namespace ColumnCS

open Finset DigitSums.H1A.InternalSpecs
open scoped BigOperators

noncomputable section

/-- A shift modulo `L` permutes `[0, L)`. -/
lemma sum_range_add_mod {M : Type*} [AddCommMonoid M] (L c : ℕ) (g : ℕ → M) :
    ∑ t ∈ range L, g ((t + c) % L) = ∑ t ∈ range L, g t := by
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL; simp
  refine sum_nbij' (fun t => (t + c) % L) (fun t => (t + (L - c % L)) % L) ?_ ?_ ?_ ?_ ?_
  · intro t _; simp [Nat.mod_lt _ hL]
  · intro t _; simp [Nat.mod_lt _ hL]
  · intro t ht
    have ht' : t < L := mem_range.1 (mem_coe.1 ht)
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hc : c % L < L := Nat.mod_lt _ hL
    have : t + c + (L - c % L) = t + L * (c / L) + L := by
      have := Nat.div_add_mod c L; omega
    rw [this, Nat.add_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht']
  · intro t ht
    have ht' : t < L := mem_range.1 (mem_coe.1 ht)
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hc : c % L < L := Nat.mod_lt _ hL
    have : t + (L - c % L) + c = t + L * (c / L) + L := by
      have := Nat.div_add_mod c L; omega
    rw [this, Nat.add_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht']
  · intro t _; rfl

/-- **Operand splitting.**  `∑_{t ∈ [0,L)^{s+1}} f((∑ t_i) mod L) = L^s ∑_{t<L} f t`. -/
theorem sum_piFinset_range_mod {M : Type*} [AddCommMonoid M] (L : ℕ) (f : ℕ → M) :
    ∀ s : ℕ, ∑ t ∈ Fintype.piFinset (fun _ : Fin (s + 1) => range L), f ((∑ i, t i) % L) =
      L ^ s • ∑ t ∈ range L, f t := by
  intro s
  induction s generalizing f with
  | zero =>
    have e : ∑ t ∈ Fintype.piFinset (fun _ : Fin 1 => range L), f ((∑ i, t i) % L) =
        ∑ t ∈ range L, f (t % L) := by
      refine sum_nbij' (fun t => t 0) (fun x => fun _ => x) ?_ ?_ ?_ ?_ ?_
      · intro t ht; exact mem_coe.2 ((Fintype.mem_piFinset.1 (mem_coe.1 ht)) 0)
      · intro x hx; exact mem_coe.2 (Fintype.mem_piFinset.2 fun _ => mem_coe.1 hx)
      · intro t _; funext i; rw [Fin.fin_one_eq_zero i]
      · intro x _; rfl
      · intro t _; simp
    rw [e, pow_zero, one_smul]
    refine sum_congr rfl fun t ht => ?_
    rw [Nat.mod_eq_of_lt (mem_range.1 ht)]
  | succ s ih =>
    have hsplit : ∀ t : Fin (s + 2) → ℕ, (∑ i, t i) = t 0 + ∑ i : Fin (s + 1), t i.succ :=
      fun t => Fin.sum_univ_succ t
    -- split off the first operand
    have e : ∑ t ∈ Fintype.piFinset (fun _ : Fin (s + 2) => range L), f ((∑ i, t i) % L) =
        ∑ x ∈ range L, ∑ ρ ∈ Fintype.piFinset (fun _ : Fin (s + 1) => range L),
          f ((x + ∑ i, ρ i) % L) := by
      rw [← sum_product']
      refine sum_nbij' (fun t => (t 0, Fin.tail t)) (fun p => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
      · intro t ht
        have := Fintype.mem_piFinset.1 (mem_coe.1 ht)
        exact mem_coe.2 (mem_product.2 ⟨this 0, Fintype.mem_piFinset.2 fun i => this i.succ⟩)
      · intro p hp
        have hp' := mem_product.1 (mem_coe.1 hp)
        refine mem_coe.2 (Fintype.mem_piFinset.2 fun i => ?_)
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using hp'.1
        · simpa using (Fintype.mem_piFinset.1 hp'.2) j
      · intro t _; exact Fin.cons_self_tail t
      · intro p _; simp
      · intro t _; simp [hsplit, Fin.tail]
    rw [e, sum_comm]
    have e2 : ∀ ρ : Fin (s + 1) → ℕ, ∑ x ∈ range L, f ((x + ∑ i, ρ i) % L) =
        ∑ x ∈ range L, f x := fun ρ => sum_range_add_mod L _ f
    rw [sum_congr rfl fun ρ _ => e2 ρ, sum_const, Fintype.card_piFinset]
    simp [pow_succ, mul_smul]

/-! ## Carries -/

/-- `(∑ a_i) / 2^p = ∑ (a_i / 2^p) + carry`, `carry = (∑ a_i mod 2^p) / 2^p`. -/
lemma sum_div_two_pow {ι : Type*} (s : Finset ι) (a : ι → ℕ) (p : ℕ) :
    (∑ i ∈ s, a i) / 2 ^ p =
      ∑ i ∈ s, a i / 2 ^ p + (∑ i ∈ s, a i % 2 ^ p) / 2 ^ p := by
  have h : ∑ i ∈ s, a i = 2 ^ p * ∑ i ∈ s, a i / 2 ^ p + ∑ i ∈ s, a i % 2 ^ p := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => (Nat.div_add_mod (a i) (2 ^ p)).symm
  rw [h, Nat.mul_add_div (by positivity)]

/-- The carry quotient is smaller than the number of summands. -/
lemma carry_lt_card {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (a : ι → ℕ) (p : ℕ) :
    (∑ i ∈ s, a i % 2 ^ p) / 2 ^ p < s.card := by
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  calc ∑ i ∈ s, a i % 2 ^ p < ∑ _i ∈ s, 2 ^ p :=
        sum_lt_sum_of_nonempty hs fun i _ => Nat.mod_lt _ (by positivity)
    _ = s.card * 2 ^ p := by rw [sum_const, smul_eq_mul]

/-- **Block word of a sum.**  For any partition block `j`, the block word of `∑_i a_i` is the
sum of the block words of the `a_i` plus the carry quotient into the block start. -/
theorem blockWord_sum {b : ℕ} (lo hi : Fin b → ℕ) (j : Fin b) {ι : Type*} (s : Finset ι)
    (a : ι → ℕ) :
    blockWord lo hi j (∑ i ∈ s, a i) =
      ∑ i ∈ s, blockWord lo hi j (a i) +
        (((∑ i ∈ s, a i % 2 ^ lo j) / 2 ^ lo j : ℕ) : ZMod (2 ^ (hi j - lo j))) := by
  unfold blockWord
  simp only [ZMod.natCast_mod]
  rw [sum_div_two_pow s a (lo j)]
  push_cast
  rfl

end

end ColumnCS
