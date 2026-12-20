/-
  ReadB/MarkAlg.lean — algebra for lem:mark (paper §9): an irreducible modulus of degree n over
  𝔽₂, coefficient bits, and the marking predicate as membership of a value in a "good" set.
-/
import ReadB.Language

open Polynomial Finset

namespace ReadB

/-- There is a monic irreducible polynomial of every degree `n ≥ 1` over `𝔽₂`. -/
theorem exists_irreducible_monic (n : ℕ) (hn : n ≠ 0) :
    ∃ g : (ZMod 2)[X], g.Monic ∧ Irreducible g ∧ g.natDegree = n := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (ZMod 2) (GaloisField 2 n)
  have hint : IsIntegral (ZMod 2) α := Algebra.IsIntegral.isIntegral α
  refine ⟨minpoly (ZMod 2) α, minpoly.monic hint, minpoly.irreducible hint, ?_⟩
  rw [← IntermediateField.adjoin.finrank hint, hα, IntermediateField.finrank_top',
    GaloisField.finrank 2 hn]

/-- Coefficients of the polynomial of a word. -/
theorem coeff_bitsPoly_ofFn {n : ℕ} (ξ : Fin n → Bool) (k : ℕ) :
    (bitsPoly (List.ofFn ξ)).coeff k = if h : k < n then (if ξ ⟨k, h⟩ then 1 else 0) else 0 := by
  rw [bitsPoly_ofFn, finset_sum_coeff]
  by_cases h : k < n
  · rw [dif_pos h, Finset.sum_eq_single ⟨k, h⟩]
    · by_cases hx : ξ ⟨k, h⟩ <;> simp [hx]
    · intro j _ hj
      have : k ≠ (j : ℕ) := fun e => hj (Fin.ext e.symm)
      by_cases hx : ξ j <;> simp [hx, coeff_X_pow, this]
    · simp
  · rw [dif_neg h]
    apply sum_eq_zero
    intro j _
    have := j.2
    have : k ≠ (j : ℕ) := by omega
    by_cases hx : ξ j <;> simp [hx, coeff_X_pow, this]

theorem degree_bitsPoly_ofFn_lt {n : ℕ} (ξ : Fin n → Bool) :
    (bitsPoly (List.ofFn ξ)).degree < n := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_bitsPoly_ofFn, dif_neg (by omega)]

/-- The bits of a polynomial of degree `< n`. -/
def coeffBits {n : ℕ} (P : (ZMod 2)[X]) : Word n := fun j => decide (P.coeff j = 1)

theorem bitsPoly_coeffBits {n : ℕ} (P : (ZMod 2)[X]) (hP : P.degree < n) :
    bitsPoly (List.ofFn (coeffBits (n := n) P)) = P := by
  ext k
  rw [coeff_bitsPoly_ofFn]
  split_ifs with h1 h2
  · simp only [coeffBits, decide_eq_true_eq] at h2; exact h2.symm
  · simp only [coeffBits, decide_eq_true_eq] at h2
    have : ∀ c : ZMod 2, c ≠ 1 → c = 0 := by decide
    exact (this _ h2).symm
  · exact (Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hP (by exact_mod_cast
      (show n ≤ k by omega)))).symm

/-- A monic polynomial of degree `n` is `y^n` plus its lower coefficient bits. -/
theorem monic_eq_X_pow_add_bits {n : ℕ} {g : (ZMod 2)[X]} (hg : g.Monic) (hdeg : g.natDegree = n) :
    X ^ n + bitsPoly (List.ofFn (coeffBits (n := n) g)) = g := by
  have hdg : g.degree = n := by rw [Polynomial.degree_eq_natDegree hg.ne_zero, hdeg]
  have hlow : (g - X ^ n).degree < (n : WithBot ℕ) := by
    have := Polynomial.degree_sub_lt (p := g) (q := X ^ n) (by rw [hdg, degree_X_pow])
      hg.ne_zero (by rw [hg.leadingCoeff, leadingCoeff_X_pow])
    rwa [hdg] at this
  have hb : bitsPoly (List.ofFn (coeffBits (n := n) g)) = g - X ^ n := by
    rw [← bitsPoly_coeffBits (g - X ^ n) hlow]
    congr 2
    funext j
    simp only [coeffBits, coeff_sub, coeff_X_pow, show (j : ℕ) ≠ n by omega, if_false, sub_zero]
  rw [hb]; ring

end ReadB
