import DigitSums.H4P.HL.UR.CubeBox.IntMCQD6_Main

/-!
# App. G, `d = 2` pairs (IntMCPQ9): a trivial lower bound for INT's cube terminal

**`cubeCarry_ge_inv`**: for `K' ≥ 1` and constant carries, `cubeCarry ≥ L^{-1}` (`L = b^{Lx}`, every
`γ`): on the slice `h₀ = 0` the vertices `ω` and `ω ⊕ e₀` coincide with opposite conjugation, so
the cube product is `1` there, and the slice has `L^{K'-1}` of the `L^{K'}` directions.

Used in `IntMCPQ9_Pow` to show that ANY per-sample power saving in `L` gives the window node.
-/

open Finset

namespace H4P.HL.UR.DC.IntMCQ

open H4 H4.GCSAux

/-- **PROVED**: a cube product whose first direction vanishes is `1` for a unimodular function. -/
theorem prod_cpow_slice {s L : ℕ} (f : ZMod L → ℂ) (hf : ∀ v, ‖f v‖ = 1) (x : ZMod L)
    (h : Fin s → ZMod L) :
    ∏ ω : Fin (s + 1) → Bool,
      cpow ω (f (cvert x (Fin.insertNth 0 (0 : ZMod L) h : Fin (s + 1) → ZMod L) ω)) = 1 := by
  rw [prod_split 0]
  simp only [cvert_insertNth, cpow_insertNth, ite_false, ite_true, Bool.false_eq_true]
  simp only [add_zero]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun ω _ => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_cpow, hf]
  simp

/-- **PROVED**: `cubeCarry ≥ L^{-1}` for `K' ≥ 1` and the zero carry array (every `γ`). -/
theorem cubeCarry_ge_inv (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (Lx K' : ℕ) (hK : 1 ≤ K') :
    ((b ^ Lx : ℕ) : ℝ)⁻¹ ≤ H4.Int.cubeCarry b hb γ Lx K' (fun _ => 0) := by
  obtain ⟨s, rfl⟩ : ∃ s, K' = s + 1 := ⟨K' - 1, by omega⟩
  haveI : NeZero (b ^ Lx) := ⟨pow_ne_zero _ (by omega)⟩
  set L : ℕ := b ^ Lx with hLdef
  have hL0 : (0 : ℝ) < (L : ℝ) := by exact_mod_cast pow_pos (by omega : 0 < b) _
  have hLc : ((L : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos (by omega : 0 < b) Lx).ne'
  unfold H4.Int.cubeCarry
  set T : (Fin (s + 1) → ZMod L) → ℝ := fun hh =>
    ‖((L : ℕ) : ℂ)⁻¹ * ∑ x : ZMod L, ∏ ω : Fin (s + 1) → Bool,
      cpow ω (Spec.e (γ * ((Nat.digits b (cvert x hh ω + ((0 : ℕ) : ZMod L)).val).sum : ℝ)))‖
    with hT
  have hslice : ∀ h' : Fin s → ZMod L, T (Fin.insertNth 0 (0 : ZMod L) h') = 1 := by
    intro h'
    have hx : ∀ x : ZMod L, ∏ ω : Fin (s + 1) → Bool,
        cpow ω (Spec.e (γ * ((Nat.digits b (cvert x (Fin.insertNth 0 (0 : ZMod L) h' :
          Fin (s + 1) → ZMod L) ω).val).sum : ℝ))) = 1 :=
      fun x => prod_cpow_slice (fun v : ZMod L => Spec.e (γ * ((Nat.digits b v.val).sum : ℝ)))
        (fun v => H4.norm_e _) x h'
    simp only [hT, Nat.cast_zero, add_zero, hx, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one]
    rw [inv_mul_cancel₀ hLc, norm_one]
  have hT0 : ∀ hh, 0 ≤ T hh := fun hh => norm_nonneg _
  have hsum : ((L : ℕ) : ℝ) ^ s ≤ ∑ hh : Fin (s + 1) → ZMod L, T hh := by
    rw [← (Fin.insertNthEquiv (fun _ => ZMod L) 0).sum_comp, Fintype.sum_prod_type]
    have h1 : ∑ h' : Fin s → ZMod L, T ((Fin.insertNthEquiv (fun _ => ZMod L) 0) ((0 : ZMod L), h'))
        ≤ ∑ t : ZMod L, ∑ h' : Fin s → ZMod L,
          T ((Fin.insertNthEquiv (fun _ => ZMod L) 0) (t, h')) :=
      Finset.single_le_sum (f := fun t : ZMod L => ∑ h' : Fin s → ZMod L,
          T ((Fin.insertNthEquiv (fun _ => ZMod L) 0) (t, h')))
        (fun t _ => Finset.sum_nonneg fun h' _ => hT0 _) (Finset.mem_univ (0 : ZMod L))
    refine le_trans (le_of_eq ?_) h1
    simp only [Fin.insertNthEquiv_apply, hslice, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; ring
  calc ((L : ℕ) : ℝ)⁻¹ = ((L : ℕ) : ℝ)⁻¹ ^ (s + 1) * ((L : ℕ) : ℝ) ^ s := by
        rw [pow_succ, inv_pow]; field_simp
    _ ≤ ((L : ℕ) : ℝ)⁻¹ ^ (s + 1) * ∑ hh : Fin (s + 1) → ZMod L, T hh :=
        mul_le_mul_of_nonneg_left hsum (by positivity)

end H4P.HL.UR.DC.IntMCQ

#print axioms H4P.HL.UR.DC.IntMCQ.prod_cpow_slice
#print axioms H4P.HL.UR.DC.IntMCQ.cubeCarry_ge_inv
