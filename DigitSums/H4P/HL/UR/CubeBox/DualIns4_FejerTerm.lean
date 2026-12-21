import DigitSums.H4P.HL.UR.CubeBox.DualIns4_Fejer
import DigitSums.H4.IntAll

/-!
# Q13078 step B: the Fejér-σ terminal

The Fejér weight is the law of `t' - t` for independent uniform `t, t' ∈ [0, J)`, so the Fejér mass of
a residue class of `⌊L β σ⌋ mod L` is exactly the mass bounded by `claim_block_deletion_step_free`.
-/

open Finset Polynomial
open scoped Classical

namespace H4P.HL.UR.DC.DualIns4

open H4P.HL.UR

noncomputable section

theorem fejer_residue_mass (L J H : ℕ) (hL : 1 ≤ L) (hJ : 1 ≤ J) (β δ : ℝ) (hδ : 0 < δ)
    (htest : ∀ h : ℕ, 1 ≤ h → h ≤ H → δ ≤ H4.dist1 ((h : ℝ) * β)) (k : ZMod L) :
    ∑ σ ∈ Ioo (-(J : ℤ)) J, fejerWeight J σ *
        (if (((⌊(L : ℝ) * (β * (σ : ℝ))⌋ : ℤ) : ZMod L) = k) then 1 else 0)
      ≤ 1 / L + 8 / ((H : ℝ) + 1) + (1 + Real.log H) / (J * δ) := by
  have hsf := H4.Int.claim_block_deletion_step_free L J H hL hJ β δ hδ htest k
  have hinj : Function.Injective (fun τ : ℕ => (τ : ℤ)) := Nat.cast_injective
  have hid := avg_diff_eq_fejer_sum J hJ
    (fun s => if (((⌊(L : ℝ) * (β * (s : ℝ))⌋ : ℤ) : ZMod L) = k) then (1 : ℂ) else 0)
  have hcast : (((∑ σ ∈ Ioo (-(J : ℤ)) J, fejerWeight J σ *
        (if (((⌊(L : ℝ) * (β * (σ : ℝ))⌋ : ℤ) : ZMod L) = k) then 1 else 0) : ℝ)) : ℂ)
      = ∑ s ∈ Ioo (-(J : ℤ)) J, (fejerWeight J s : ℂ) *
        (if (((⌊(L : ℝ) * (β * (s : ℝ))⌋ : ℤ) : ZMod L) = k) then (1 : ℂ) else 0) := by
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  -- convert the double sum over Ico to the image of range
  have hIco : ∀ (f : ℤ → ℂ), ∑ t ∈ Ico (0 : ℤ) J, f t =
      ∑ a ∈ (Finset.range J).image (fun τ : ℕ => (τ : ℤ)), f a := by
    intro f
    rw [Finset.sum_image (fun x _ y _ h => hinj h)]
    rw [sum_Ico_int_eq_nat J f, zero_add, Finset.range_eq_Ico]
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hsf
  have key : (∑ σ ∈ Ioo (-(J : ℤ)) J, fejerWeight J σ *
        (if (((⌊(L : ℝ) * (β * (σ : ℝ))⌋ : ℤ) : ZMod L) = k) then 1 else 0) : ℝ)
      = ∑ a ∈ (Finset.range J).image (fun τ : ℕ => (τ : ℤ)),
          ∑ a' ∈ (Finset.range J).image (fun τ : ℕ => (τ : ℤ)),
        ((J : ℝ))⁻¹ * ((J : ℝ))⁻¹ *
        (if (((⌊(L : ℝ) * (β * ((a - a' : ℤ) : ℝ))⌋ : ℤ) : ZMod L) = k) then 1 else 0) := by
    apply Complex.ofReal_injective
    rw [hcast, ← hid, hIco (fun t => ∑ t' ∈ Ico (0 : ℤ) J, _)]
    simp_rw [hIco (fun t' => (if _ then (1 : ℂ) else 0))]
    push_cast
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    split_ifs <;> simp [inv_pow]
    ring
  rw [key]
  exact hsf


/-- the product Fejér mass of a residue vector: coordinates are independent. -/
theorem fejer_residue_mass_pi {r : ℕ} (L J H : ℕ) (hL : 1 ≤ L) (hJ : 1 ≤ J) (β δ : ℝ) (hδ : 0 < δ)
    (htest : ∀ h : ℕ, 1 ≤ h → h ≤ H → δ ≤ H4.dist1 ((h : ℝ) * β)) (k : Fin r → ZMod L) :
    ∑ σ ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J),
        (∏ j : Fin r, fejerWeight J (σ j)) *
          (if (∀ j, (((⌊(L : ℝ) * (β * ((σ j : ℤ) : ℝ))⌋ : ℤ) : ZMod L) = k j)) then 1 else 0)
      ≤ (1 / L + 8 / ((H : ℝ) + 1) + (1 + Real.log H) / (J * δ)) ^ r := by
  have e : ∀ σ : Fin r → ℤ, (∏ j : Fin r, fejerWeight J (σ j)) *
        (if (∀ j, (((⌊(L : ℝ) * (β * ((σ j : ℤ) : ℝ))⌋ : ℤ) : ZMod L) = k j)) then 1 else 0)
      = ∏ j : Fin r, (fejerWeight J (σ j) *
        (if (((⌊(L : ℝ) * (β * ((σ j : ℤ) : ℝ))⌋ : ℤ) : ZMod L) = k j) then 1 else 0)) := by
    intro σ
    rw [Finset.prod_mul_distrib]
    congr 1
    by_cases h : ∀ j, (((⌊(L : ℝ) * (β * ((σ j : ℤ) : ℝ))⌋ : ℤ) : ZMod L) = k j)
    · rw [if_pos h]; exact (Finset.prod_eq_one fun j _ => by rw [if_pos (h j)]).symm
    · rw [if_neg h]; push_neg at h
      obtain ⟨j, hj⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by rw [if_neg hj])).symm
  simp_rw [e]
  rw [← Finset.prod_univ_sum (fun _ : Fin r => Ioo (-(J : ℤ)) J)
    (fun j s => fejerWeight J s * (if (((⌊(L : ℝ) * (β * (s : ℝ))⌋ : ℤ) : ZMod L) = k j) then (1 : ℝ) else 0))]
  set ε : ℝ := 1 / (L : ℝ) + 8 / ((H : ℝ) + 1) + (1 + Real.log H) / (J * δ) with hε
  have hprod : ∏ j : Fin r, ε = ε ^ r := by simp
  rw [← hprod]
  refine Finset.prod_le_prod₀ ?_ ?_
  · intro j _
    exact Finset.sum_nonneg fun s _ => mul_nonneg (fejerWeight_nonneg J s)
      (ite_nonneg zero_le_one le_rfl)
  · intro j _
    exact fejer_residue_mass L J H hL hJ β δ hδ htest (k j)

end

end H4P.HL.UR.DC.DualIns4

#print axioms H4P.HL.UR.DC.DualIns4.fejer_residue_mass
#print axioms H4P.HL.UR.DC.DualIns4.fejer_residue_mass_pi
