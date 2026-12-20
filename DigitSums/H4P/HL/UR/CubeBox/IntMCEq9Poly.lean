import DigitSums.H4P.HL.UR.CubeBox.IntMCEq9Base

/-!
# mcL (G3-CORNERS §13.3): the label polynomials and the new same-path polynomial

`g_ι = (P(m · + ρ_ι))'` (the slope polynomial of the label `ι`, `MC.labG`). PROVED:
* `MC.labP_coeff`: `coeff_k P(m · + r) = (hasseDeriv k P)(r) m^k` (Taylor);
* `MC.labG_top`: `g_ι` has degree `d - 1` and leading coefficient `A0 = a_d m^d d`, the same for
  every label;
* `MC.labG_diff`: `g_{lab0} - g_ι` has degree `d - 2` and leading coefficient
  `a_d d (ρ_{lab0} - ρ_ι) m^{d-1} (d-1)` (the Taylor step (N3) of G3-CORNERS §13.3; nonzero
  exactly when `ρ_ι ≠ ρ_{lab0}`, the only use of non-degeneracy);
* `MC.natDeg_lead_of`: the degree/leading-coefficient criterion used for the five tests.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4.Int H4.IntU
open scoped Classical

namespace MC

theorem natDeg_lead_of (f : ℤ[X]) (e : ℕ) (c : ℤ) (h0 : f.coeff e = c) (hc : c ≠ 0)
    (hz : ∀ n, e < n → f.coeff n = 0) : f.natDegree = e ∧ f.leadingCoeff = c := by
  have hle : f.natDegree ≤ e := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    exact hz n (by exact_mod_cast hn)
  have heq : f.natDegree = e :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [h0]; exact hc)
  exact ⟨heq, by rw [Polynomial.leadingCoeff, heq, h0]⟩

variable (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ)

/-- the slope polynomial of the label `ι`. -/
noncomputable def labG (ι : Fin q → Bool) : ℤ[X] := derivative (labCtx ct m ρ ι).P

theorem labP_coeff (ι : Fin q → Bool) (k : ℕ) :
    (labCtx ct m ρ ι).P.coeff k = (hasseDeriv k ct.P).eval (ρ ι) * (m : ℤ) ^ k := by
  have e : (labCtx ct m ρ ι).P = (taylor (ρ ι) ct.P).comp (Polynomial.C (m : ℤ) * X) := by
    show ct.P.comp (Polynomial.C (m : ℤ) * X + Polynomial.C (ρ ι)) = _
    rw [taylor_apply, comp_assoc]
    congr 1
    simp [add_comp]
  rw [e, comp_C_mul_X_coeff, taylor_coeff]

theorem labG_coeff (ι : Fin q → Bool) (n : ℕ) :
    (labG ct m ρ ι).coeff n = (hasseDeriv (n + 1) ct.P).eval (ρ ι) * (m : ℤ) ^ (n + 1) *
      ((n : ℤ) + 1) := by
  unfold labG
  rw [coeff_derivative, labP_coeff]

theorem labG_high (ι : Fin q → Bool) (n : ℕ) (hn : ct.P.natDegree ≤ n) :
    (labG ct m ρ ι).coeff n = 0 := by
  rw [labG_coeff, hasseDeriv_eq_zero_of_lt_natDegree _ _ (by omega)]
  simp

/-- `g_ι` has degree `d - 1`, leading coefficient `a_d m^d d`, for every label. -/
theorem labG_top (hm : 1 ≤ m) (hd : 1 ≤ ct.P.natDegree) (hP0 : ct.P.leadingCoeff ≠ 0)
    (ι : Fin q → Bool) :
    (labG ct m ρ ι).coeff (ct.P.natDegree - 1) =
      ct.P.leadingCoeff * (m : ℤ) ^ ct.P.natDegree * (ct.P.natDegree : ℤ) ∧
    (labG ct m ρ ι).natDegree = ct.P.natDegree - 1 ∧
    (labG ct m ρ ι).leadingCoeff =
      ct.P.leadingCoeff * (m : ℤ) ^ ct.P.natDegree * (ct.P.natDegree : ℤ) := by
  have hc : (labG ct m ρ ι).coeff (ct.P.natDegree - 1) =
      ct.P.leadingCoeff * (m : ℤ) ^ ct.P.natDegree * (ct.P.natDegree : ℤ) := by
    rw [labG_coeff, show ct.P.natDegree - 1 + 1 = ct.P.natDegree by omega,
      hasseDeriv_natDegree_eq_C, eval_C]
    push_cast [show ct.P.natDegree - 1 + 1 = ct.P.natDegree by omega]
    rw [Nat.cast_sub hd]; push_cast; ring
  have hne : ct.P.leadingCoeff * (m : ℤ) ^ ct.P.natDegree * (ct.P.natDegree : ℤ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hP0 (pow_ne_zero _ (by exact_mod_cast (by omega : m ≠ 0))))
      (by exact_mod_cast (by omega : ct.P.natDegree ≠ 0))
  obtain ⟨h1, h2⟩ := natDeg_lead_of _ _ _ hc hne
    (fun n hn => labG_high ct m ρ ι n (by omega))
  exact ⟨hc, h1, h2⟩

/-- the Taylor coefficient `(hasseDeriv (d-1) P)(r) = a_{d-1} + d a_d r`, as a difference. -/
theorem hasse_sub (hd : 1 ≤ ct.P.natDegree) (r s : ℤ) :
    (hasseDeriv (ct.P.natDegree - 1) ct.P).eval r - (hasseDeriv (ct.P.natDegree - 1) ct.P).eval s
      = ct.P.leadingCoeff * (ct.P.natDegree : ℤ) * (r - s) := by
  have hdeg0 : (hasseDeriv (ct.P.natDegree - 1) ct.P).natDegree < 2 := by
    have := natDegree_hasseDeriv_le ct.P (ct.P.natDegree - 1)
    omega
  set H := hasseDeriv (ct.P.natDegree - 1) ct.P with hH
  have hdeg : H.natDegree < 2 := hdeg0
  have hev : ∀ z, H.eval z = H.coeff 0 + H.coeff 1 * z := by
    intro z
    rw [Polynomial.eval_eq_sum_range' (n := 2) hdeg]
    simp [Finset.sum_range_succ]
  have h1 : H.coeff 1 = ct.P.leadingCoeff * (ct.P.natDegree : ℤ) := by
    rw [hH, hasseDeriv_coeff, show 1 + (ct.P.natDegree - 1) = ct.P.natDegree by omega]
    rw [Nat.choose_symm (by omega : 1 ≤ ct.P.natDegree), Nat.choose_one_right,
      Polynomial.leadingCoeff]
    push_cast; ring
  rw [hev, hev, h1]; ring

/-- **(N3)**: `g_{lab0} - g_ι` has degree `d - 2` and leading coefficient
`a_d d (ρ_{lab0} - ρ_ι) m^{d-1} (d - 1)`, provided `ρ_ι ≠ ρ_{lab0}` (`d ≥ 3`). -/
theorem labG_diff (hm : 1 ≤ m) (hd : 3 ≤ ct.P.natDegree) (hP0 : ct.P.leadingCoeff ≠ 0)
    (ι : Fin q → Bool) (hρ : ρ (lab0 q) ≠ ρ ι) :
    (labG ct m ρ (lab0 q) - labG ct m ρ ι).natDegree = ct.P.natDegree - 2 ∧
    (labG ct m ρ (lab0 q) - labG ct m ρ ι).leadingCoeff =
      ct.P.leadingCoeff * (ct.P.natDegree : ℤ) * (ρ (lab0 q) - ρ ι) *
        (m : ℤ) ^ (ct.P.natDegree - 1) * ((ct.P.natDegree : ℤ) - 1) := by
  have hc : (labG ct m ρ (lab0 q) - labG ct m ρ ι).coeff (ct.P.natDegree - 2) =
      ct.P.leadingCoeff * (ct.P.natDegree : ℤ) * (ρ (lab0 q) - ρ ι) *
        (m : ℤ) ^ (ct.P.natDegree - 1) * ((ct.P.natDegree : ℤ) - 1) := by
    rw [coeff_sub, labG_coeff, labG_coeff, show ct.P.natDegree - 2 + 1 = ct.P.natDegree - 1 by
      omega]
    have := hasse_sub ct (by omega) (ρ (lab0 q)) (ρ ι)
    have e : ((ct.P.natDegree - 2 : ℕ) : ℤ) + 1 = (ct.P.natDegree : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega)]; ring
    rw [e]
    linear_combination ((m : ℤ) ^ (ct.P.natDegree - 1) * ((ct.P.natDegree : ℤ) - 1)) * this
  have hne : ct.P.leadingCoeff * (ct.P.natDegree : ℤ) * (ρ (lab0 q) - ρ ι) *
      (m : ℤ) ^ (ct.P.natDegree - 1) * ((ct.P.natDegree : ℤ) - 1) ≠ 0 := by
    have h1 : (ct.P.natDegree : ℤ) ≠ 0 := by exact_mod_cast (by omega : ct.P.natDegree ≠ 0)
    have h2 : ρ (lab0 q) - ρ ι ≠ 0 := sub_ne_zero.2 hρ
    have h3 : (m : ℤ) ^ (ct.P.natDegree - 1) ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (by omega : m ≠ 0))
    have h4 : (ct.P.natDegree : ℤ) - 1 ≠ 0 := by
      have : (3 : ℤ) ≤ ct.P.natDegree := by exact_mod_cast hd
      omega
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hP0 h1) h2) h3) h4
  refine natDeg_lead_of _ _ _ hc hne (fun n hn => ?_)
  rw [coeff_sub]
  rcases Nat.lt_or_ge n ct.P.natDegree with h | h
  · have hn1 : n = ct.P.natDegree - 1 := by omega
    subst hn1
    rw [(labG_top ct m ρ hm (by omega) hP0 _).1, (labG_top ct m ρ hm (by omega) hP0 _).1, sub_self]
  · rw [labG_high ct m ρ _ n h, labG_high ct m ρ _ n h, sub_self]

end MC

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.MC.labP_coeff
#print axioms H4P.HL.UR.DC.IntMC.MC.labG_top
#print axioms H4P.HL.UR.DC.IntMC.MC.hasse_sub
#print axioms H4P.HL.UR.DC.IntMC.MC.labG_diff
