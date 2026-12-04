import Mathlib
import DigitSums.D8RowB2f

/-!
# D8 Row 3, continued (work package D8-B6, part 2): Input V preliminaries

Paper: `papers-staging/D8-central-without-note/central_without_the_note.tex` (md5 9f926721…),
Lemma `pviv-lem:parity_trunc` (c) (borrow truncation).
-/

set_option autoImplicit false

namespace DigitSums.D8RowB2g

open Finset DigitSums.D8RowB2b DigitSums.D8RowB2f

theorem bor_eq_gb (n j u : ℕ) : bor n j u = gb n 0 u j := by
  unfold bor gb; rw [add_zero]

/-- **Lemma `pviv-lem:parity_trunc` (c), first assertion** (borrow truncation): if
`B_ω < B`, `y₀ mod 2^λ < 2^λ - B` and `(n - y₀) mod 2^λ ≥ B` (integer subtraction), then
`c_j(y₀ + B_ω) = c_j(y₀)` for every `j ≥ λ`. -/
theorem parity_trunc_c (n lam B y0 b : ℕ) (hb : b < B) (h1 : y0 % 2 ^ lam + B < 2 ^ lam)
    (h2 : (B : ℤ) ≤ ((n : ℤ) - y0) % 2 ^ lam) : ∀ j, lam ≤ j → bor n j (y0 + b) = bor n j y0 := by
  intro j hj
  obtain ⟨i, rfl⟩ : ∃ i, j = lam + i := ⟨j - lam, by omega⟩
  rw [bor_eq_gb, bor_eq_gb, gb_split n 0 (y0 + b) lam i (by norm_num),
    gb_split n 0 y0 lam i (by norm_num)]
  have hP : 0 < 2 ^ lam := by positivity
  have hmod : (y0 + b) % 2 ^ lam = y0 % 2 ^ lam + b := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show b < 2 ^ lam by omega), Nat.mod_eq_of_lt (by omega)]
  have hdiv : (y0 + b) / 2 ^ lam = y0 / 2 ^ lam := by
    have e1 := Nat.div_add_mod y0 (2 ^ lam)
    have : y0 + b = (y0 % 2 ^ lam + b) + 2 ^ lam * (y0 / 2 ^ lam) := by omega
    rw [this, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt (by omega), zero_add]
  have hc : gb n 0 (y0 + b) lam = gb n 0 y0 lam := by
    unfold gb
    rw [hmod, add_zero, add_zero]
    have hN : n % 2 ^ lam < 2 ^ lam := Nat.mod_lt _ hP
    by_cases hle : y0 % 2 ^ lam ≤ n % 2 ^ lam
    · -- `(n - y₀) mod 2^λ = n mod 2^λ - y₀ mod 2^λ ≥ B > b`
      have hz : ((n : ℤ) - y0) % 2 ^ lam = ((n % 2 ^ lam - y0 % 2 ^ lam : ℕ) : ℤ) := by
        rw [Int.sub_emod, Nat.cast_sub hle]
        push_cast
        apply Int.emod_eq_of_lt
        · have : ((y0 % 2 ^ lam : ℕ) : ℤ) ≤ ((n % 2 ^ lam : ℕ) : ℤ) := by exact_mod_cast hle
          push_cast at this; linarith
        · have : ((n % 2 ^ lam : ℕ) : ℤ) < 2 ^ lam := by exact_mod_cast hN
          push_cast at this
          have : (0 : ℤ) ≤ ((y0 % 2 ^ lam : ℕ) : ℤ) := by positivity
          push_cast at this; linarith
      rw [hz] at h2
      have : B ≤ n % 2 ^ lam - y0 % 2 ^ lam := by exact_mod_cast h2
      rw [if_neg (by omega), if_neg (by omega)]
    · rw [if_pos (by omega), if_pos (by omega)]
  rw [hc, hdiv]

/-- **Lemma `pviv-lem:parity_trunc` (c), second assertion**: under the same hypotheses, for an even
number of shifts `B_ω ∈ [0, B)` (`1 ≤ λ ≤ L`),
`Π_ω (-1)^{C(y₀ + B_ω)} = Π_ω V_λ(y₀ + B_ω)`. -/
theorem parity_trunc_c_prod {ι : Type*} (S : Finset ι) (hS : Even S.card) (n L lam B y0 : ℕ)
    (Bw : ι → ℕ) (hBw : ∀ ω ∈ S, Bw ω < B) (hlam : 1 ≤ lam) (hlamL : lam ≤ L)
    (h1 : y0 % 2 ^ lam + B < 2 ^ lam) (h2 : (B : ℤ) ≤ ((n : ℤ) - y0) % 2 ^ lam) :
    ∏ ω ∈ S, ((-1 : ℂ) ^ (Cb n L (y0 + Bw ω))) = ∏ ω ∈ S, Vl n lam (y0 + Bw ω) := by
  have hsplit : ∀ y, Cb n L y = (∑ j ∈ Ico 1 lam, bor n j y) + ∑ j ∈ Ico lam L, bor n j y := by
    intro y; unfold Cb; rw [sum_Ico_consecutive _ hlam hlamL]
  set ε : ℂ := (-1) ^ (∑ j ∈ Ico lam L, bor n j y0)
  have hε : ∀ ω ∈ S, (-1 : ℂ) ^ (Cb n L (y0 + Bw ω)) = Vl n lam (y0 + Bw ω) * ε := by
    intro ω hω
    rw [hsplit, pow_add]
    unfold Vl
    congr 2
    apply sum_congr rfl; intro j hj
    exact parity_trunc_c n lam B y0 (Bw ω) (hBw ω hω) h1 h2 j (mem_Ico.1 hj).1
  rw [prod_congr rfl hε, prod_mul_distrib, prod_const]
  have : ε ^ S.card = 1 := by
    obtain ⟨k, hk⟩ := hS
    rw [hk, ← two_mul, pow_mul, show ε ^ 2 = 1 by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]]
    simp
  rw [this, mul_one]

end DigitSums.D8RowB2g

#print axioms DigitSums.D8RowB2g.parity_trunc_c
#print axioms DigitSums.D8RowB2g.parity_trunc_c_prod
