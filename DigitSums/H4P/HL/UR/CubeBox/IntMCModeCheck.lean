import DigitSums.H4P.HL.UR.CubeBox.IntMCModeGen

/-!
# G4 corner family (thread mode): check of `MG.mode_grouped` on the public grouped phase

`mode_ct_check` is `Ctx.claim_eq4_mode_ct` (one start corner, INT §4 ¶2) re-derived from the
abstract grouped-family bound `MG.mode_grouped` with `G = claim_eq4_g`, `Q r j = P^{[r+j]}`,
`top r j = C(d, r+j) a_d`, `Bθ = A 2^d a_d` (the same hypotheses and conclusion as the public lemma).
-/

open Finset Polynomial
open scoped Classical

namespace H4P.HL.UR.DC.IntMC

namespace MG

open H4 H4.Int

set_option maxHeartbeats 4000000 in
theorem mode_ct_check (ct : Ctx) (hbc : 2 ≤ ct.b) (hdc : 3 ≤ ct.d)
    (hlead : 0 < ct.P.leadingCoeff)
    (κ : ℝ) (hκ : 0 < κ) (C0 K : ℝ) (hC0 : 0 < C0) (hK : 0 < K) (IB : IBOK ct.d C0 K)
    (A : ℕ) (hcardA : ct.active.card ≤ A) (hsep : ct.claim_eq4_SepD κ)
    (ha : 2 ≤ ct.Xr ^ (min κ (mu ct.d) / 4 / K))
    (hb' : 2 * C0 + 3 ≤ ct.Xr ^ (3 * mu ct.d / 4))
    (hc' : 2 * C0 * A * (2 ^ ct.d * (ct.P.leadingCoeff : ℝ)) + 1 ≤ ct.Xr ^ (κ / 2))
    (hd' : C0 * 2 ^ ct.d + 1 ≤ ct.Xr ^ (3 * κ / 4))
    (n : ct.active → ℤ) (hn : n ∈ ct.claim_eq4_box ⌊ct.Xr ^ (κ / 4)⌋₊) (hnz : ¬ ct.zeroMode n)
    (n' : ct.active → ℤ) :
    ‖((range (4 * ct.Xn)).card : ℂ)⁻¹ * ((ct.Mset.card : ℂ) ^ 2)⁻¹ *
        ∑ x ∈ range (4 * ct.Xn), ∑ m ∈ ct.Mset, ∑ m' ∈ ct.Mset,
          Spec.e (ct.claim_eq4_Phi n x m - ct.claim_eq4_Phi n' x m')‖
      ≤ ct.Xr ^ (-(min κ (mu ct.d) / 4 / K)) := by
  have hlead' : (0 : ℝ) < (ct.P.leadingCoeff : ℝ) := by exact_mod_cast hlead
  have hlead1 : (1 : ℝ) ≤ (ct.P.leadingCoeff : ℝ) := by exact_mod_cast hlead
  set X := ct.Xr with hXdef
  have hXb : X = (ct.b : ℝ) ^ ct.ν := rfl
  have hX1 : 1 ≤ X := ct.claim_eq4_Xr_ge_one hbc
  have hX0 : 0 < X := by linarith
  have hb1 : (1 : ℝ) ≤ ct.b := by exact_mod_cast (by omega : 1 ≤ ct.b)
  set Bθ : ℝ := A * (2 ^ ct.d * (ct.P.leadingCoeff : ℝ)) with hBθ
  have hnz' : ∃ r j, ct.claim_eq4_g n r j ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hnz fun r j => hcon r j
  refine mode_grouped ct hbc hdc κ hκ C0 K hC0 hK IB (ct.claim_eq4_Phi n) (ct.claim_eq4_Phi n')
    (ct.claim_eq4_A n) (ct.claim_eq4_A n') (ct.claim_eq4_Phi_poly n) (ct.claim_eq4_Phi_poly n')
    (ct.claim_eq4_g n) (fun r j i => (((hasseDeriv (r + j) ct.P).coeff i : ℤ) : ℝ))
    (fun r j => ((ct.d.choose (r + j) : ℕ) : ℝ) * (ct.P.leadingCoeff : ℝ))
    (fun r i => rfl) ?_ ?_ hnz' Bθ (by positivity) ?_ ha hb' (by rw [hBθ]; linarith) hd'
  · intro r j i h
    rw [hasseDeriv_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt
      (by unfold Ctx.d at h; omega : ct.P.natDegree < i + (r + j))]
    simp
  · intro r j h
    rw [hasseDeriv_coeff, show ct.d - r - j + (r + j) = ct.d by omega]
    push_cast
    rfl
  · intro r j0 hj0
    obtain ⟨τ0, _, hτ0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj0
    have hc0 : τ0.1.1 = r ∧ τ0.1.2.1 = j0 := by
      by_contra h; exact hτ0 (if_neg h)
    have hmem := ct.claim_eq4_mem_active τ0.2
    rw [hc0.1, hc0.2] at hmem
    have hr2 : 2 ≤ r := hmem.1
    have hrj0 : r + j0 ≤ ct.d := hmem.2
    set s := ct.d - r - j0 with hs
    have hsR : (s : ℝ) = (ct.d : ℝ) - r - j0 := by
      rw [hs, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    have hch1 : (1 : ℝ) ≤ ((ct.d.choose (r + j0) : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.choose_pos hrj0).ne'
    have hch2 : ((ct.d.choose (r + j0) : ℕ) : ℝ) ≤ 2 ^ ct.d := by
      exact_mod_cast Nat.choose_le_two_pow ct.d (r + j0)
    have h0 := abs_nonneg (ct.claim_eq4_g n r j0)
    have htop : |((ct.d.choose (r + j0) : ℕ) : ℝ) * (ct.P.leadingCoeff : ℝ)|
        = ((ct.d.choose (r + j0) : ℕ) : ℝ) * (ct.P.leadingCoeff : ℝ) :=
      abs_of_pos (by positivity)
    refine ⟨by omega, hrj0, ?_, ?_⟩
    · set Dm : ℤ := ⌊((s : ℝ) + r * mu ct.d - κ) * ct.ν⌋ with hDm
      have hDle : ∀ τ : ct.active, τ.1.1 = r → τ.1.2.1 = j0 → τ.1.2.2 ≤ Dm := by
        intro τ h1 h2
        have := (hsep τ.1 τ.2).2
        rw [h1, h2] at this
        apply Int.le_floor.mpr
        have e : ((ct.d : ℝ) - r - j0 + r * mu ct.d - κ) = ((s : ℝ) + r * mu ct.d - κ) := by
          rw [hsR]
        rw [e] at this
        exact_mod_cast this
      have hglow := ct.claim_eq4_g_lower hbc n r j0 Dm hDle hj0
      have hbDm : X ^ (-((s : ℝ) + r * mu ct.d - κ)) ≤ (ct.b : ℝ) ^ (-Dm) := by
        rw [hXb, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0:ℝ) ≤ ct.b),
          ← Real.rpow_intCast]
        apply Real.rpow_le_rpow_of_exponent_le hb1
        have := Int.floor_le (((s : ℝ) + r * mu ct.d - κ) * ct.ν)
        push_cast
        linarith
      rw [abs_mul, htop]
      have hcl : (1 : ℝ) ≤ ((ct.d.choose (r + j0) : ℕ) : ℝ) * (ct.P.leadingCoeff : ℝ) := by
        nlinarith
      calc X ^ (-((s : ℝ) + r * mu ct.d - κ)) ≤ |ct.claim_eq4_g n r j0| := hbDm.trans hglow
        _ ≤ _ := le_mul_of_one_le_right h0 hcl
    · set N := ⌊X ^ (κ / 4)⌋₊ with hN
      have hnb : ∀ τ : ct.active, |(n τ : ℝ)| ≤ X ^ (κ / 4) := by
        intro τ
        have h := (Fintype.mem_piFinset.mp hn) τ
        rw [Finset.mem_Icc] at h
        have h' : |n τ| ≤ (N : ℤ) := abs_le.mpr ⟨h.1, h.2⟩
        have h'' : |(n τ : ℝ)| ≤ (N : ℝ) := by exact_mod_cast h'
        exact h''.trans (Nat.floor_le (Real.rpow_nonneg hX0.le _))
      have hgup := ct.claim_eq4_g_upper hbc n r j0 (κ * ct.ν) (X ^ (κ / 4))
        (fun τ _ _ => (hsep τ.1 τ.2).1) hnb
      have hbκ : (ct.b : ℝ) ^ (-(κ * ct.ν)) = X ^ (-κ) := by
        rw [hXb, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0:ℝ) ≤ ct.b)]; ring_nf
      rw [hbκ] at hgup
      have hcardR : (ct.active.card : ℝ) ≤ A := by exact_mod_cast hcardA
      have hx0 : 0 ≤ X ^ (-(3 * κ / 4)) := Real.rpow_nonneg hX0.le _
      have hg1 : |ct.claim_eq4_g n r j0| ≤ A * X ^ (-(3 * κ / 4)) := by
        refine hgup.trans ?_
        have e : X ^ (κ / 4) * X ^ (-κ) = X ^ (-(3 * κ / 4)) := by
          rw [← Real.rpow_add hX0]; ring_nf
        calc (ct.active.card : ℝ) * X ^ (κ / 4) * X ^ (-κ)
            = (ct.active.card : ℝ) * X ^ (-(3 * κ / 4)) := by rw [mul_assoc, e]
          _ ≤ A * X ^ (-(3 * κ / 4)) := mul_le_mul_of_nonneg_right hcardR hx0
      have htop2 : ((ct.d.choose (r + j0) : ℕ) : ℝ) * (ct.P.leadingCoeff : ℝ)
          ≤ 2 ^ ct.d * (ct.P.leadingCoeff : ℝ) := by gcongr
      rw [abs_mul, htop, hBθ]
      calc |ct.claim_eq4_g n r j0| * (((ct.d.choose (r + j0) : ℕ) : ℝ) * (ct.P.leadingCoeff : ℝ))
          ≤ (A * X ^ (-(3 * κ / 4))) * (2 ^ ct.d * (ct.P.leadingCoeff : ℝ)) :=
            mul_le_mul hg1 htop2 (by positivity) (by positivity)
        _ = _ := by ring

end MG

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.MG.mode_ct_check
