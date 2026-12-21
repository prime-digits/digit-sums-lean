import DigitSums.H4P.HL.UR.H4P_UrDualElim
import DigitSums.H4.GeomSum
import DigitSums.H4.WeylInverse

/-!
# DualIns4 (N6c ingredient): the Fejér average over the `y`-shift kills a resonant linear phase

In `ExtDualQ0` (DualIns4_Ext) the `r` new cube directions are `y`-translates `Q σ_j` of the
terminal corners.  Per fixed `σ` they are GLUED to the zero corner (the abstract slopes coincide
modulo the block modulus, so the identity-line clause of `claimPQ_block_deletion_T9` fails at the
corners `(0, ω')`, `ω' ≠ 0`); the core `BCorePQU` cannot be applied per `σ`.  The resonant terms
they produce carry a linear phase `e(θ σ)` with `θ = n a₀ / b^v`, and the first clause of `T9`
gives `dist1 θ ≥ Y^{-1/4}`.  The Fejér average over `σ` makes such a term small:

* **`fejer_phase_le`**: `‖Σ_{|σ|<J} Fej_J(σ) e(θ σ)‖ ≤ 1 / (4 J² dist1(θ)²)` for `θ ∉ ℤ`;
* **`fejer_phase_le_of_dist`**: with `dist1 θ ≥ δ > 0`: `≤ 1 / (4 J² δ²)`.
-/

open Finset BigOperators

namespace H4P.HL.UR.DC.DualIns4

open H4P.HL.UR

noncomputable section

theorem sum_Ico_int_eq_nat (J : ℕ) (f : ℤ → ℂ) :
    ∑ t ∈ Ico (0 : ℤ) J, f t = ∑ n ∈ Finset.Ico 0 (0 + J), f (n : ℤ) := by
  refine (Finset.sum_nbij' (fun n : ℕ => (n : ℤ)) (fun t : ℤ => t.toNat) ?_ ?_ ?_ ?_ ?_).symm
  · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
  · intro t ht; simp only [Finset.mem_Ico] at ht ⊢; omega
  · intro n hn; simp
  · intro t ht; simp only [Finset.mem_Ico] at ht; exact Int.toNat_of_nonneg ht.1
  · intro n hn; rfl

theorem spec_e_sub (a c : ℝ) : H4.Spec.e (a - c) = H4.Spec.e a * H4.Spec.e (-c) := by
  unfold H4.Spec.e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **PROVED**: the Fejér average of a linear phase. -/
theorem fejer_phase_le (J : ℕ) (hJ : 1 ≤ J) (θ : ℝ) (hθ : ∀ z : ℤ, θ ≠ z) :
    ‖∑ s ∈ Ioo (-(J : ℤ)) J, (fejerWeight J s : ℂ) * H4.Spec.e (θ * s)‖
      ≤ 1 / (4 * (J : ℝ) ^ 2 * H4.dist1 θ ^ 2) := by
  have hd : 0 < H4.dist1 θ := by
    unfold H4.dist1
    exact abs_pos.mpr (sub_ne_zero.mpr (hθ _))
  have hθ' : ∀ z : ℤ, -θ ≠ z := fun z h => hθ (-z) (by push_cast; linarith)
  have hdneg : H4.dist1 (-θ) = H4.dist1 θ := H4.wi_dist1_neg θ
  rw [← avg_diff_eq_fejer_sum J hJ (fun s => H4.Spec.e (θ * s))]
  set S : ℂ := ∑ t ∈ Ico (0 : ℤ) J, H4.Spec.e (θ * t) with hS
  set S' : ℂ := ∑ t ∈ Ico (0 : ℤ) J, H4.Spec.e (-θ * t) with hS'
  have hfac : ∑ t ∈ Ico (0 : ℤ) J, ∑ t' ∈ Ico (0 : ℤ) J, H4.Spec.e (θ * ((t' - t : ℤ) : ℝ))
      = S * S' := by
    rw [hS, hS', Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun t _ => ?_
    rw [show θ * ((t' - t : ℤ) : ℝ) = θ * t' - θ * t by push_cast; ring, spec_e_sub]
    congr 2
    ring
  have hSb : ‖S‖ ≤ 1 / (2 * H4.dist1 θ) := by
    rw [hS, sum_Ico_int_eq_nat J (fun t => H4.Spec.e (θ * t))]
    simpa using H4.norm_sum_e_le_inv θ hθ 0 J
  have hS'b : ‖S'‖ ≤ 1 / (2 * H4.dist1 θ) := by
    rw [hS', sum_Ico_int_eq_nat J (fun t => H4.Spec.e (-θ * t)), ← hdneg]
    simpa using H4.norm_sum_e_le_inv (-θ) hθ' 0 J
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  rw [hfac, norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have hB : 0 ≤ 1 / (2 * H4.dist1 θ) := by positivity
  calc ((J : ℝ) ^ 2)⁻¹ * (‖S‖ * ‖S'‖)
      ≤ ((J : ℝ) ^ 2)⁻¹ * (1 / (2 * H4.dist1 θ) * (1 / (2 * H4.dist1 θ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hSb hS'b (norm_nonneg _) hB) (by positivity)
    _ = 1 / (4 * (J : ℝ) ^ 2 * H4.dist1 θ ^ 2) := by
        field_simp
        ring

/-- **PROVED**: with a lower bound `δ` for `dist1 θ`. -/
theorem fejer_phase_le_of_dist (J : ℕ) (hJ : 1 ≤ J) (θ δ : ℝ) (hδ : 0 < δ)
    (hθ : δ ≤ H4.dist1 θ) :
    ‖∑ s ∈ Ioo (-(J : ℤ)) J, (fejerWeight J s : ℂ) * H4.Spec.e (θ * s)‖
      ≤ 1 / (4 * (J : ℝ) ^ 2 * δ ^ 2) := by
  have hθz : ∀ z : ℤ, θ ≠ z := by
    intro z hz
    have : H4.dist1 θ = 0 := by
      unfold H4.dist1; rw [hz, round_intCast]; simp
    linarith
  refine (fejer_phase_le J hJ θ hθz).trans ?_
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  apply one_div_le_one_div_of_le (by positivity)
  have : δ ^ 2 ≤ H4.dist1 θ ^ 2 := pow_le_pow_left₀ hδ.le hθ 2
  nlinarith [sq_nonneg (J : ℝ)]

end

end H4P.HL.UR.DC.DualIns4

#print axioms H4P.HL.UR.DC.DualIns4.fejer_phase_le
#print axioms H4P.HL.UR.DC.DualIns4.fejer_phase_le_of_dist
