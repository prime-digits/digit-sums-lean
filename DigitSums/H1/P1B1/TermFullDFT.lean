import Mathlib
import DigitSums.H1.P1B1.TermFullAddExp

/-!
# prop:term-full Step 3: exact DFT of periodic factors and multiplying out
(Duet E, thread b1poly, 20 Dec 2026)

Paper 1 (v4.2, prop:term-full, Step 3): "Factors with `j ≤ l + log_b(M_F^{1/2}) + 2` have exact DFT on
`ℤ/b^{j-l}ℤ` … Multiplying out yields `∑_θ c_θ e(θ m)` with `∑_θ |c_θ| ≤ …`."

* `dft_periodic`: a `P`-periodic `G : ℕ → ℂ` equals `∑_{t < P} Ĝ(t) e(t x/P)`,
  `Ĝ(t) = P⁻¹ ∑_{y<P} G(y) e(-t y/P)` (from additive orthogonality).
* `dft_mass_le`: `∑_t |Ĝ(t)| ≤ P · max|G|` (trivial bound).
* `prod_expand`: a product over `i ∈ ι` (finite) of exponential sums
  `g_i(x) = ∑_{t ∈ S_i} c_i(t) e(θ_i(t) x)` is the exponential sum over tuples `τ ∈ ∏ S_i` with
  coefficient `∏ c_i(τ_i)` and frequency `∑ θ_i(τ_i)`; `prod_expand_mass`: its coefficient mass is
  `∏_i ∑_t |c_i(t)|` exactly.
* `prod_periodic_expand`: a product of periodic factors (periods `P_i`) is
  `∑_τ (∏ Ĝ_i(τ_i)) e((∑ τ_i/P_i) x)` with mass `∏_i ∑_t |Ĝ_i(t)|`.

The Fejér replacement of the remaining (non-exactly-periodic) factors and the Shiu bound on jump
neighbourhoods are not done here.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace DigitSums.H1.P1B1.TermFullDFT

open Finset
open scoped BigOperators
open DigitSums.H1.EndBlock DigitSums.H1.P1B1.TermFullAddExp

lemma ee_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) : ee (∑ i ∈ s, a i) = ∏ i ∈ s, ee (a i) := by
  unfold ee
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [mul_sum]

/-- DFT coefficient `Ĝ(t) = P⁻¹ ∑_{y<P} G(y) e(-t y/P)`. -/
noncomputable def dftC (G : ℕ → ℂ) (P t : ℕ) : ℂ :=
  (1 / (P : ℂ)) * ∑ y ∈ range P, G y * ee (-((t : ℝ) / P * y))

/-- **Exact DFT of a periodic function.** -/
theorem dft_periodic {P : ℕ} (hP : 1 ≤ P) (G : ℕ → ℂ) (hG : ∀ x, G x = G (x % P)) (x : ℕ) :
    G x = ∑ t ∈ range P, dftC G P t * ee ((t : ℝ) / P * x) := by
  -- `G x = ∑_{y<P} G y [x ≡ y]`
  have h1 : G x = ∑ y ∈ range P, G y * (if x % P = y % P then (1 : ℂ) else 0) := by
    rw [sum_eq_single (x % P)]
    · rw [Nat.mod_mod, if_pos rfl, mul_one, ← hG]
    · intro y hy hne
      rw [Nat.mod_eq_of_lt (mem_range.mp hy)]
      rw [if_neg (fun h => hne h.symm), mul_zero]
    · intro h; exact absurd (mem_range.2 (Nat.mod_lt x (by omega))) h
  rw [h1]
  simp_rw [orth_ee hP x]
  simp only [dftC]
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  refine sum_congr rfl fun y _ => ?_
  rw [show (t : ℝ) / P * ((x : ℝ) - y) = -((t : ℝ) / P * y) + (t : ℝ) / P * x by ring, ee_add]
  ring

/-- Trivial mass bound `∑_t |Ĝ(t)| ≤ P · M` when `|G| ≤ M` on `[0,P)`. -/
theorem dft_mass_le {P : ℕ} (hP : 1 ≤ P) (G : ℕ → ℂ) {M : ℝ} (hM : ∀ y < P, ‖G y‖ ≤ M) :
    ∑ t ∈ range P, ‖dftC G P t‖ ≤ P * M := by
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hone : ∀ t, ‖dftC G P t‖ ≤ M := by
    intro t
    unfold dftC
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    calc 1 / (P : ℝ) * ‖∑ y ∈ range P, G y * ee (-((t : ℝ) / P * y))‖
        ≤ 1 / (P : ℝ) * ∑ y ∈ range P, M := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine (norm_sum_le _ _).trans (sum_le_sum fun y hy => ?_)
          rw [norm_mul, TermFullAddExp.norm_ee, mul_one]; exact hM y (mem_range.mp hy)
      _ = M := by rw [sum_const, card_range, nsmul_eq_mul]; field_simp
  calc ∑ t ∈ range P, ‖dftC G P t‖ ≤ ∑ t ∈ range P, M := sum_le_sum fun t _ => hone t
    _ = P * M := by rw [sum_const, card_range, nsmul_eq_mul]

/-- **Multiplying out** a finite product of exponential sums. -/
theorem prod_expand {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
    (S : ∀ i, Finset (κ i)) (c : ∀ i, κ i → ℂ) (θ : ∀ i, κ i → ℝ) (x : ℝ) :
    ∏ i, ∑ t ∈ S i, c i t * ee (θ i t * x) =
      ∑ τ ∈ Fintype.piFinset S, (∏ i, c i (τ i)) * ee ((∑ i, θ i (τ i)) * x) := by
  rw [prod_univ_sum]
  refine sum_congr rfl fun τ _ => ?_
  rw [prod_mul_distrib, sum_mul, ee_sum]

/-- The coefficient mass of the multiplied-out sum is the product of the masses. -/
theorem prod_expand_mass {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
    (S : ∀ i, Finset (κ i)) (c : ∀ i, κ i → ℂ) :
    ∑ τ ∈ Fintype.piFinset S, ‖∏ i, c i (τ i)‖ = ∏ i, ∑ t ∈ S i, ‖c i t‖ := by
  rw [prod_univ_sum]
  refine sum_congr rfl fun τ _ => ?_
  rw [norm_prod]

/-- **Product of periodic factors.** -/
theorem prod_periodic_expand {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → ℕ)
    (hP : ∀ i, 1 ≤ P i) (G : ι → ℕ → ℂ) (hG : ∀ i x, G i x = G i (x % P i)) (x : ℕ) :
    ∏ i, G i x = ∑ τ ∈ Fintype.piFinset (fun i => range (P i)),
      (∏ i, dftC (G i) (P i) (τ i)) * ee ((∑ i, ((τ i : ℕ) : ℝ) / P i) * x) := by
  have h : ∀ i, G i x = ∑ t ∈ range (P i), dftC (G i) (P i) t * ee ((t : ℝ) / P i * x) :=
    fun i => dft_periodic (hP i) (G i) (hG i) x
  rw [prod_congr rfl fun i _ => h i]
  exact prod_expand (κ := fun _ => ℕ) (fun i => range (P i)) (fun i t => dftC (G i) (P i) t)
    (fun i t => (t : ℝ) / P i) (x : ℝ)

end DigitSums.H1.P1B1.TermFullDFT

#print axioms DigitSums.H1.P1B1.TermFullDFT.dft_periodic
#print axioms DigitSums.H1.P1B1.TermFullDFT.dft_mass_le
#print axioms DigitSums.H1.P1B1.TermFullDFT.prod_expand
#print axioms DigitSums.H1.P1B1.TermFullDFT.prod_expand_mass
#print axioms DigitSums.H1.P1B1.TermFullDFT.prod_periodic_expand
