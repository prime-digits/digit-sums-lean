import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.Q2Frequencies
import DigitSums.H1.SquaredMass
import DigitSums.H1.DivisorMass
import DigitSums.H1.TernaryCoreSum

/-!
# (Q2), steps 3–4: the grouped coefficients `m_T` and their masses `M_T`

Source: `/tmp/final/P1.tex`, proof of (Q2), ll. 2284–2288: "For `T = β - α` modulo one set
`M_T = Σ_{β-α=T} |c_β c_α|`. Then `M_T ≪ N^{o(1)}/den(T)` and `Σ_T M_T² ≤ N^{o(1)}`."

Nodes 3 and 4 (`Q2SmallDen`, `Q2Diagonal`) take a grouped coefficient `m r u l` with
`‖m r u l‖ ≤ M r u` over reduced frequencies `u/r`. This file supplies it for the frequency
expansion of node 1:
* `mFreq A v T l = Σ_{β - α ≡ T} c_β c̄_α e(βl)` (over the index set of `pairMass`);
* `mFreq_norm_le`: `‖mFreq A v T l‖ ≤ Bv² · pairMass A T` when `‖v‖ ≤ Bv`;
* `pairMass_bounds`: for every `ε > 0`, `Σ_{r ≤ 4A²} Σ*_{u mod r} pairMass A (u/r)² ≤ C A^ε` and
  `pairMass A (u/r) ≤ C A^ε / r` for reduced `u/r`.
So `M r u := Bv² pairMass A (u/r)` gives `Σ M² ≤ Bv⁴ C A^ε` (the `Σ_{r,u} M r u²` of nodes 3, 4) and
`M r u ≤ Bv² C A^ε / r` (the `C_m / r` of node 4).

Rigor: proved in Lean (standard axioms).
-/

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

open Classical in
/-- The grouped coefficient `m_T(l) = Σ_{β - α ≡ T} c_β c̄_α e(βl)`, `β = v/b`, `α = u/a`
reduced with denominators `≤ 2A` (the same index set as `pairMass`). -/
def mFreq (A : ℝ) (v : ℕ → ℂ) (T : ℚ) (l : ℤ) : ℂ :=
  ∑ ab ∈ (Finset.Icc 1 ⌊2 * A⌋₊ ×ˢ Finset.Icc 1 ⌊2 * A⌋₊),
    ∑ uv ∈ ((Finset.range ab.1 ×ˢ Finset.range ab.2).filter (fun uv : ℕ × ℕ =>
        Nat.Coprime uv.1 ab.1 ∧ Nat.Coprime uv.2 ab.2 ∧
        ∃ z : ℤ, (uv.2 : ℚ) / ab.2 - (uv.1 : ℚ) / ab.1 = T + z)),
      cFreq A v ab.2 * (starRingEnd ℂ) (cFreq A v ab.1) * Spec.e ((uv.2 : ℝ) / ab.2 * l)

/-- `‖m_T(l)‖ ≤ Bv² · pairMass A T`: the paper's `M_T` bounds every grouped coefficient.

Rigor: proved in Lean (standard axioms). -/
theorem mFreq_norm_le (A : ℝ) (hA : 1 ≤ A) (v : ℕ → ℂ) (Bv : ℝ) (hv : ∀ x, ‖v x‖ ≤ Bv)
    (T : ℚ) (l : ℤ) : ‖mFreq A v T l‖ ≤ Bv ^ 2 * pairMass A T := by
  classical
  unfold mFreq pairMass
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun ab hab => ?_))
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun uv _ => ?_))
  have hab' := Finset.mem_product.1 hab
  have ha := (Finset.mem_Icc.1 hab'.1).1
  have hb := (Finset.mem_Icc.1 hab'.2).1
  rw [norm_mul, norm_mul, TernaryLargeAux.norm_e, mul_one, Complex.norm_conj, mul_comm]
  exact pair_coeff_le A hA v Bv hv ab.1 ab.2 ha hb

/-- The two mass bounds in the form nodes 3 and 4 use: for every `ε > 0` there is `C` with
`Σ_{r ≤ 4A²} Σ*_{u mod r} pairMass A (u/r)² ≤ C A^ε` and `pairMass A (u/r) ≤ C A^ε / r`
(`/tmp/final/P1.tex` ll. 2286–2288).

Rigor: proved in Lean (standard axioms). -/
theorem pairMass_bounds (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : ℝ, 1 ≤ A →
      (∑ r ∈ Finset.Icc 1 ⌊4 * A ^ 2⌋₊,
        ∑ u ∈ (Finset.range r).filter (fun u : ℕ => Nat.Coprime u r),
          (pairMass A ((u : ℚ) / r)) ^ 2 ≤ C * A ^ ε) ∧
      ∀ r u : ℕ, 1 ≤ r → Nat.Coprime u r → pairMass A ((u : ℚ) / r) ≤ C * A ^ ε / r := by
  obtain ⟨C1, hC1⟩ := squared_mass ε hε
  obtain ⟨C2, hC2⟩ := pair_mass_bound ε hε
  refine ⟨max (max C1 C2) 0, le_max_right _ _, fun A hA => ⟨?_, ?_⟩⟩
  · refine (hC1 A hA).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith) _)
    exact (le_max_left _ _).trans (le_max_left _ _)
  · intro r u hr hcop
    have h := hC2 A hA ((u : ℚ) / r)
    rw [SquaredMassAux.den_div u r hr hcop] at h
    refine le_trans (by unfold pairMass; exact h) ?_
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith) _)
    exact (le_max_right _ _).trans (le_max_left _ _)

end DigitSums.H1
