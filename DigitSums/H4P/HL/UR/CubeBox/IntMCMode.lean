import DigitSums.H4P.HL.UR.CubeBox.IntMCEq4Var
import DigitSums.H4P.HL.UR.CubeBox.IntMCModeGen

/-!
# G4 corner family (thread mode): `ModeMC` PROVED, hence `Eq4MCP` and `MassMCP`

G3-CORNERS §14.1. With `P̂(x) = P(m x + ρ₀)`, the phase of a mode is
`Φ_n(x, M) = Σ_{(r, j')} M^r Q̂_{r+j'}(x) G_{r j'}(n)` (`PhiM_group`), where
`Q̂_i(x) = m^i P^{[i]}(m x + ρ₀)` is a polynomial in `x` of degree `≤ d − i` with top coefficient
`C(d, i) a_d m^d` (`Qh_coeff_top`; `ρ₀` does not enter). The grouped coefficients `G = gP` satisfy
* `m^d b^{D_max} G ∈ ℤ`, so `G ≠ 0 ⇒ m^d |G| ≥ b^{−D_max}` (`gP_lower`; the `m^d` cancels against the
  top coefficient);
* `|G| ≤ |activeP| N b^{−D_min}` (`gP_upper`; `m^{−(j'−j)} ≤ 1`), the top coefficient costs
  `m^d ≤ b^d` more than INT's.
`MG.mode_grouped` (the public argument for an abstract grouped family) then gives `modeMC_holds`.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4 H4.Int H4.IntU
open scoped Classical

noncomputable section

namespace MC

variable (ct : Ctx) (mf : ℕ)

/-- `Q̂_i(x) = m^i P^{[i]}(m x + c)` as a polynomial in `x`. -/
def Qh (c : ℤ) (i : ℕ) : ℤ[X] :=
  Polynomial.C ((mf : ℤ) ^ i) * (hasseDeriv i ct.P).comp (Polynomial.C (mf : ℤ) * X + Polynomial.C c)

theorem Qh_eval (c : ℤ) (i : ℕ) (x : ℤ) :
    (Qh ct mf c i).eval x = (mf : ℤ) ^ i * (hasseDeriv i ct.P).eval ((mf : ℤ) * x + c) := by
  simp [Qh, eval_comp]

theorem Qh_natDegree (c : ℤ) (i : ℕ) : (Qh ct mf c i).natDegree ≤ ct.d - i := by
  unfold Qh
  refine (natDegree_C_mul_le _ _).trans ?_
  refine natDegree_comp_le.trans ?_
  have h1 := natDegree_hasseDeriv_le ct.P i
  have h2 : (Polynomial.C (mf : ℤ) * X + Polynomial.C c).natDegree ≤ 1 := natDegree_linear_le
  calc (hasseDeriv i ct.P).natDegree * (Polynomial.C (mf : ℤ) * X + Polynomial.C c).natDegree
      ≤ (ct.P.natDegree - i) * 1 := Nat.mul_le_mul h1 h2
    _ = ct.d - i := by rw [mul_one]; rfl

theorem Qh_coeff_high (c : ℤ) (i k : ℕ) (h : ct.d < k + i) : (Qh ct mf c i).coeff k = 0 := by
  by_cases hi : i ≤ ct.d
  · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (Qh_natDegree ct mf c i) (by omega))
  · have : hasseDeriv i ct.P = 0 :=
      hasseDeriv_eq_zero_of_lt_natDegree ct.P i (by unfold Ctx.d at hi; omega)
    simp [Qh, this]

theorem Qh_coeff_top (hmf : mf ≠ 0) (hP : ct.P ≠ 0) (c : ℤ) (i : ℕ) (hi : i ≤ ct.d) :
    (Qh ct mf c i).coeff (ct.d - i) =
      (mf : ℤ) ^ ct.d * (ct.d.choose i : ℤ) * ct.P.leadingCoeff := by
  unfold Qh
  rw [coeff_C_mul]
  set H := hasseDeriv i ct.P with hH
  have hHc : H.coeff (ct.d - i) = (ct.d.choose i : ℤ) * ct.P.leadingCoeff := by
    rw [hH, hasseDeriv_coeff, show ct.d - i + i = ct.d by omega]
    rfl
  have hlc : ct.P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
  have hch : (ct.d.choose i : ℤ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi).ne'
  have hHdeg : H.natDegree = ct.d - i := by
    apply le_antisymm (natDegree_hasseDeriv_le ct.P i)
    apply le_natDegree_of_ne_zero
    change H.coeff (ct.d - i) ≠ 0
    rw [hHc]; exact mul_ne_zero hch hlc
  have hm0 : (mf : ℤ) ≠ 0 := by exact_mod_cast hmf
  have hlin : (Polynomial.C (mf : ℤ) * X + Polynomial.C c).natDegree = 1 := natDegree_linear hm0
  have key := coeff_comp_degree_mul_degree (p := H)
    (q := Polynomial.C (mf : ℤ) * X + Polynomial.C c) (by rw [hlin]; norm_num)
  rw [hlin, mul_one, hHdeg, leadingCoeff_linear hm0] at key
  rw [key, Polynomial.leadingCoeff, hHdeg, hHc]
  have : (mf : ℤ) ^ ct.d = (mf : ℤ) ^ i * (mf : ℤ) ^ (ct.d - i) := by
    rw [← pow_add]; congr 1; omega
  rw [this]; ring

variable {q : ℕ} (ρ : (Fin q → Bool) → ℤ)

/-- the coefficient of `M^r x^i` in the phase of a mode (`S⁺` form). -/
def AP (c : ℤ) (n : activeP ct → ℤ) (r i : ℕ) : ℝ :=
  ∑ j ∈ range (ct.d + 1), gP ct mf n r j * (((Qh ct mf c (r + j)).coeff i : ℤ) : ℝ)

theorem PhiM_poly (hmf : mf ≠ 0) (n : activeP ct → ℤ) :
    MG.PolyForm ct.d (PhiM ct mf ρ n) (AP ct mf (ρ (lab0 q)) n) := by
  intro x M
  rw [PhiM_group ct mf ρ hmf, Finset.sum_product]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold AP
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hdeg : (Qh ct mf (ρ (lab0 q)) (r + j)).natDegree < ct.d + 1 :=
    lt_of_le_of_lt (Qh_natDegree ct mf _ _) (by omega)
  have hq : ((((Qh ct mf (ρ (lab0 q)) (r + j)).eval x : ℤ)) : ℝ) =
      (mf : ℝ) ^ (r + j) *
        (((hasseDeriv (r + j) ct.P).eval ((mf : ℤ) * x + ρ (lab0 q)) : ℤ) : ℝ) := by
    rw [Qh_eval]; push_cast; ring
  have hev : ((((Qh ct mf (ρ (lab0 q)) (r + j)).eval x : ℤ)) : ℝ)
      = ∑ i ∈ range (ct.d + 1),
          ((((Qh ct mf (ρ (lab0 q)) (r + j)).coeff i : ℤ)) : ℝ) * (x : ℝ) ^ i := by
    rw [eval_eq_sum_range' hdeg x]
    push_cast
    rfl
  calc (M : ℝ) ^ r * (mf : ℝ) ^ (r + j) *
        (((hasseDeriv (r + j) ct.P).eval ((mf : ℤ) * x + ρ (lab0 q)) : ℤ) : ℝ) * gP ct mf n r j
      = (M : ℝ) ^ r * ((((Qh ct mf (ρ (lab0 q)) (r + j)).eval x : ℤ)) : ℝ) * gP ct mf n r j := by
        rw [hq]; ring
    _ = _ := by
        rw [hev, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring

/-- **Lower bound** (G3-CORNERS §14.1 item 2): `m^d b^{D_max} G ∈ ℤ`, so `G ≠ 0` gives
`b^{−D_max} ≤ m^d |G|`. -/
theorem gP_lower (hb : 2 ≤ ct.b) (hmf : 1 ≤ mf) (n : activeP ct → ℤ) (r j : ℕ) (Dm : ℤ)
    (hD : ∀ τ : activeP ct, τ.1.1 = r → τ.1.2.2.1 = j → τ.1.2.2.2 ≤ Dm)
    (hne : gP ct mf n r j ≠ 0) :
    (ct.b : ℝ) ^ (-Dm) ≤ (mf : ℝ) ^ ct.d * |gP ct mf n r j| := by
  have hb0 : (0 : ℝ) < ct.b := by
    have : (2 : ℝ) ≤ ct.b := by exact_mod_cast hb
    linarith
  have hm0 : (0 : ℝ) < mf := by exact_mod_cast hmf
  have hbpos : (0 : ℝ) < (ct.b : ℝ) ^ Dm := zpow_pos hb0 _
  have hmpos : (0 : ℝ) < (mf : ℝ) ^ ct.d := pow_pos hm0 _
  set N : ℤ := ∑ τ : activeP ct, if τ.1.1 = r ∧ τ.1.2.2.1 = j then
    n τ * (mf : ℤ) ^ (ct.d - (τ.1.2.2.1 - τ.1.2.1)) * (ct.b : ℤ) ^ (Dm - τ.1.2.2.2).toNat
    else 0 with hN
  have hcast : (mf : ℝ) ^ ct.d * (ct.b : ℝ) ^ Dm * gP ct mf n r j = (N : ℝ) := by
    rw [hN, gP, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun τ _ => ?_
    split_ifs with hc
    · have hmem := mem_activeP ct τ.2
      have hjj := hmem.2.1
      have hjd : τ.1.2.2.1 ≤ ct.d := by omega
      have e1 : (((ct.d - (τ.1.2.2.1 - τ.1.2.1) : ℕ) : ℤ)) = (ct.d : ℤ) + -((τ.1.2.2.1 : ℤ) - τ.1.2.1) := by
        omega
      have e2 : (((Dm - τ.1.2.2.2).toNat : ℕ) : ℤ) = Dm + -τ.1.2.2.2 :=
        by rw [Int.toNat_of_nonneg (by linarith [hD τ hc.1 hc.2])]; ring
      rw [← zpow_natCast (mf : ℝ) (ct.d - (τ.1.2.2.1 - τ.1.2.1)),
        ← zpow_natCast (ct.b : ℝ) ((Dm - τ.1.2.2.2).toNat), e1, e2,
        zpow_add₀ hm0.ne', zpow_add₀ hb0.ne', zpow_natCast]
      ring
    · simp
  have hNne : N ≠ 0 := by
    intro h0
    apply hne
    rw [h0] at hcast
    simp only [Int.cast_zero] at hcast
    rcases mul_eq_zero.mp hcast with h | h
    · exact absurd h (mul_pos hmpos hbpos).ne'
    · exact h
  have h1 : (1 : ℝ) ≤ |(N : ℝ)| := by
    have : (1 : ℤ) ≤ |N| := Int.one_le_abs hNne
    exact_mod_cast this
  rw [← hcast, abs_mul, abs_mul, abs_of_pos hbpos, abs_of_pos hmpos] at h1
  rw [zpow_neg, inv_le_iff_one_le_mul₀ hbpos]
  linarith

/-- **Upper bound** (G3-CORNERS §14.1 item 3): `|G| ≤ |activeP| N b^{−D_min}`. -/
theorem gP_upper (hb : 2 ≤ ct.b) (hmf : 1 ≤ mf) (n : activeP ct → ℤ) (r j : ℕ) (Dl Nb : ℝ)
    (hD : ∀ τ : activeP ct, τ.1.1 = r → τ.1.2.2.1 = j → Dl ≤ (τ.1.2.2.2 : ℝ))
    (hn : ∀ τ : activeP ct, |(n τ : ℝ)| ≤ Nb) :
    |gP ct mf n r j| ≤ (activeP ct).card * Nb * (ct.b : ℝ) ^ (-Dl) := by
  have hb1 : (1 : ℝ) ≤ ct.b := by
    have : (2 : ℝ) ≤ ct.b := by exact_mod_cast hb
    linarith
  have hm1 : (1 : ℝ) ≤ mf := by exact_mod_cast hmf
  unfold gP
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hc : ∀ τ : activeP ct, |(if τ.1.1 = r ∧ τ.1.2.2.1 = j then
      (n τ : ℝ) * (mf : ℝ) ^ (-((τ.1.2.2.1 : ℤ) - τ.1.2.1)) * (ct.b : ℝ) ^ (-τ.1.2.2.2) else 0)|
        ≤ Nb * (ct.b : ℝ) ^ (-Dl) := by
    intro τ
    have hNb : 0 ≤ Nb := le_trans (abs_nonneg _) (hn τ)
    have hpos : 0 ≤ (ct.b : ℝ) ^ (-Dl) := Real.rpow_nonneg (by linarith) _
    split_ifs with h
    · have hb0 : (0 : ℝ) < ct.b := by linarith
      have hjj := (mem_activeP ct τ.2).2.1
      have hmz0 : (0 : ℝ) < (mf : ℝ) ^ (-((τ.1.2.2.1 : ℤ) - τ.1.2.1)) := zpow_pos (by linarith) _
      have hmz1 : (mf : ℝ) ^ (-((τ.1.2.2.1 : ℤ) - τ.1.2.1)) ≤ 1 :=
        zpow_le_one_of_nonpos₀ hm1 (by omega)
      rw [abs_mul, abs_mul, abs_of_pos (zpow_pos hb0 _), abs_of_pos hmz0]
      have hbD : (ct.b : ℝ) ^ (-τ.1.2.2.2) ≤ (ct.b : ℝ) ^ (-Dl) := by
        rw [← Real.rpow_intCast]
        apply Real.rpow_le_rpow_of_exponent_le hb1
        push_cast
        linarith [hD τ h.1 h.2]
      have hz : 0 ≤ (ct.b : ℝ) ^ (-τ.1.2.2.2) := (zpow_pos hb0 _).le
      calc |(n τ : ℝ)| * (mf : ℝ) ^ (-((τ.1.2.2.1 : ℤ) - τ.1.2.1)) * (ct.b : ℝ) ^ (-τ.1.2.2.2)
          ≤ Nb * 1 * (ct.b : ℝ) ^ (-Dl) := by
            gcongr
            exact hn τ
        _ = Nb * (ct.b : ℝ) ^ (-Dl) := by ring
    · rw [abs_zero]; positivity
  refine (Finset.sum_le_sum fun τ _ => hc τ).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  ring

/-- the top coefficient `m^d C(d, r+j) a_d` of `Q̂_{r+j}`. -/
def topMC (r j : ℕ) : ℝ :=
  (((mf : ℤ) ^ ct.d * (ct.d.choose (r + j) : ℤ) * ct.P.leadingCoeff : ℤ) : ℝ)

set_option maxHeartbeats 4000000 in
/-- the two bounds of G3-CORNERS §14.1 for a non-zero grouped coefficient (items 2, 3). -/
theorem pick (hbc : 2 ≤ ct.b) (hlead : 0 < ct.P.leadingCoeff) (κ : ℝ) (hκ : 0 < κ)
    (hsep : SepDP ct κ) (hmf1 : 1 ≤ mf) (hmfb : mf ≤ ct.b) (n : activeP ct → ℤ)
    (hn : n ∈ boxP ct ⌊ct.Xr ^ (κ / 4)⌋₊) (A : ℕ) (hcardA : (activeP ct).card ≤ A)
    (r j0 : ℕ) (hj0 : gP ct mf n r j0 ≠ 0) :
    1 ≤ r ∧ r + j0 ≤ ct.d ∧
      ct.Xr ^ (-(((ct.d - r - j0 : ℕ) : ℝ) + r * mu ct.d - κ)) ≤ |gP ct mf n r j0 * topMC ct mf r j0| ∧
      |gP ct mf n r j0 * topMC ct mf r j0| ≤
        (A * (2 ^ ct.d * (ct.P.leadingCoeff : ℝ) * (ct.b : ℝ) ^ ct.d)) * ct.Xr ^ (-(3 * κ / 4)) := by
  have hlead' : (0 : ℝ) < (ct.P.leadingCoeff : ℝ) := by exact_mod_cast hlead
  have hlead1 : (1 : ℝ) ≤ (ct.P.leadingCoeff : ℝ) := by exact_mod_cast hlead
  set X := ct.Xr with hXdef
  have hXb : X = (ct.b : ℝ) ^ ct.ν := rfl
  have hX1 : 1 ≤ X := ct.claim_eq4_Xr_ge_one hbc
  have hX0 : 0 < X := by linarith
  have hb1 : (1 : ℝ) ≤ ct.b := by exact_mod_cast (by omega : 1 ≤ ct.b)
  have hmfR : (1 : ℝ) ≤ mf := by exact_mod_cast hmf1
  have hmfbR : (mf : ℝ) ≤ ct.b := by exact_mod_cast hmfb
  have hj0' := hj0
  unfold gP at hj0'
  obtain ⟨τ0, _, hτ0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj0'
  have hc0 : τ0.1.1 = r ∧ τ0.1.2.2.1 = j0 := by
    by_contra h; exact hτ0 (if_neg h)
  have hmem := mem_activeP ct τ0.2
  rw [hc0.1, hc0.2] at hmem
  have hr2 : 2 ≤ r := hmem.1
  have hrj0 : r + j0 ≤ ct.d := hmem.2.2
  set s := ct.d - r - j0 with hs
  have hsR : (s : ℝ) = (ct.d : ℝ) - r - j0 := by
    rw [hs, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  have hch1 : (1 : ℝ) ≤ ((ct.d.choose (r + j0) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.choose_pos hrj0).ne'
  have hch2 : ((ct.d.choose (r + j0) : ℕ) : ℝ) ≤ 2 ^ ct.d := by
    exact_mod_cast Nat.choose_le_two_pow ct.d (r + j0)
  have hmd0 : 0 ≤ (mf : ℝ) ^ ct.d := by positivity
  have htopabs : |topMC ct mf r j0|
      = (mf : ℝ) ^ ct.d * ((ct.d.choose (r + j0) : ℕ) : ℝ) * (ct.P.leadingCoeff : ℝ) := by
    unfold topMC
    push_cast
    rw [abs_of_pos (by positivity)]
  have h0 := abs_nonneg (gP ct mf n r j0)
  refine ⟨by omega, hrj0, ?_, ?_⟩
  · -- lower bound
    set Dm : ℤ := ⌊((s : ℝ) + r * mu ct.d - κ) * ct.ν⌋ with hDm
    have hDle : ∀ τ : activeP ct, τ.1.1 = r → τ.1.2.2.1 = j0 → τ.1.2.2.2 ≤ Dm := by
      intro τ h1 h2
      have := (hsep τ.1 τ.2).2
      rw [h1, h2] at this
      apply Int.le_floor.mpr
      have e : ((ct.d : ℝ) - r - j0 + r * mu ct.d - κ) = ((s : ℝ) + r * mu ct.d - κ) := by
        rw [hsR]
      rw [e] at this
      exact_mod_cast this
    have hglow := gP_lower ct mf hbc hmf1 n r j0 Dm hDle hj0
    have hbDm : X ^ (-((s : ℝ) + r * mu ct.d - κ)) ≤ (ct.b : ℝ) ^ (-Dm) := by
      rw [hXb, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0:ℝ) ≤ ct.b),
        ← Real.rpow_intCast]
      apply Real.rpow_le_rpow_of_exponent_le hb1
      have := Int.floor_le (((s : ℝ) + r * mu ct.d - κ) * ct.ν)
      push_cast
      linarith
    rw [abs_mul, htopabs]
    have hcl : (1 : ℝ) ≤ ((ct.d.choose (r + j0) : ℕ) : ℝ) * (ct.P.leadingCoeff : ℝ) := by
      nlinarith
    have h2 : 0 ≤ (mf : ℝ) ^ ct.d * |gP ct mf n r j0| := mul_nonneg hmd0 h0
    calc X ^ (-((s : ℝ) + r * mu ct.d - κ)) ≤ (mf : ℝ) ^ ct.d * |gP ct mf n r j0| :=
          hbDm.trans hglow
      _ ≤ (mf : ℝ) ^ ct.d * |gP ct mf n r j0| *
            (((ct.d.choose (r + j0) : ℕ) : ℝ) * (ct.P.leadingCoeff : ℝ)) :=
          le_mul_of_one_le_right h2 hcl
      _ = |gP ct mf n r j0| *
            ((mf : ℝ) ^ ct.d * ((ct.d.choose (r + j0) : ℕ) : ℝ) * (ct.P.leadingCoeff : ℝ)) := by
          ring
  · -- upper bound
    set N := ⌊X ^ (κ / 4)⌋₊ with hN
    have hnb : ∀ τ : activeP ct, |(n τ : ℝ)| ≤ X ^ (κ / 4) := by
      intro τ
      have h := (Fintype.mem_piFinset.mp hn) τ
      rw [Finset.mem_Icc] at h
      have h' : |n τ| ≤ (N : ℤ) := abs_le.mpr ⟨h.1, h.2⟩
      have h'' : |(n τ : ℝ)| ≤ (N : ℝ) := by exact_mod_cast h'
      exact h''.trans (Nat.floor_le (Real.rpow_nonneg hX0.le _))
    have hgup := gP_upper ct mf hbc hmf1 n r j0 (κ * ct.ν) (X ^ (κ / 4))
      (fun τ _ _ => (hsep τ.1 τ.2).1) hnb
    have hbκ : (ct.b : ℝ) ^ (-(κ * ct.ν)) = X ^ (-κ) := by
      rw [hXb, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0:ℝ) ≤ ct.b)]; ring_nf
    rw [hbκ] at hgup
    have hcardR : ((activeP ct).card : ℝ) ≤ A := by exact_mod_cast hcardA
    have hg1 : |gP ct mf n r j0| ≤ A * X ^ (-(3 * κ / 4)) := by
      refine hgup.trans ?_
      have e : X ^ (κ / 4) * X ^ (-κ) = X ^ (-(3 * κ / 4)) := by
        rw [← Real.rpow_add hX0]; ring_nf
      have hx0 : 0 ≤ X ^ (-(3 * κ / 4)) := Real.rpow_nonneg hX0.le _
      calc ((activeP ct).card : ℝ) * X ^ (κ / 4) * X ^ (-κ)
          = ((activeP ct).card : ℝ) * X ^ (-(3 * κ / 4)) := by rw [mul_assoc, e]
        _ ≤ A * X ^ (-(3 * κ / 4)) := mul_le_mul_of_nonneg_right hcardR hx0
    have hmd : (mf : ℝ) ^ ct.d ≤ (ct.b : ℝ) ^ ct.d := pow_le_pow_left₀ (by linarith) hmfbR _
    have htop2 : (mf : ℝ) ^ ct.d * ((ct.d.choose (r + j0) : ℕ) : ℝ) * (ct.P.leadingCoeff : ℝ)
        ≤ 2 ^ ct.d * (ct.P.leadingCoeff : ℝ) * (ct.b : ℝ) ^ ct.d := by
      have h2 : (0 : ℝ) ≤ ((ct.d.choose (r + j0) : ℕ) : ℝ) := by positivity
      calc (mf : ℝ) ^ ct.d * ((ct.d.choose (r + j0) : ℕ) : ℝ) * (ct.P.leadingCoeff : ℝ)
          ≤ (ct.b : ℝ) ^ ct.d * 2 ^ ct.d * (ct.P.leadingCoeff : ℝ) := by gcongr
        _ = _ := by ring
    rw [abs_mul, htopabs]
    have hx0 : 0 ≤ X ^ (-(3 * κ / 4)) := Real.rpow_nonneg hX0.le _
    have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
    calc |gP ct mf n r j0| *
          ((mf : ℝ) ^ ct.d * ((ct.d.choose (r + j0) : ℕ) : ℝ) * (ct.P.leadingCoeff : ℝ))
        ≤ (A * X ^ (-(3 * κ / 4))) * (2 ^ ct.d * (ct.P.leadingCoeff : ℝ) * (ct.b : ℝ) ^ ct.d) :=
          mul_le_mul hg1 htop2 (by positivity) (by positivity)
      _ = _ := by ring

end MC

set_option maxHeartbeats 4000000 in
/-- **`ModeMC` PROVED** (G3-CORNERS §14.1): the `S⁺` mode bound, `κ' = min(κ, μ)/(4K)` with `K` from
`inverse_box 3 d 2`, the offset exponent arbitrary (`η = 1`; `ρ₀` enters lower coefficients only). -/
theorem modeMC_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ) : ModeMC b d q := by
  intro κ hκ
  obtain ⟨C0, K, hC0, hK, IB⟩ := MG.ibok_exists d
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hμ : 0 < mu d := by unfold mu lam; split_ifs <;> positivity
  refine ⟨min κ (mu d) / 4 / K, by positivity, 1, one_pos, ?_⟩
  intro P hPd hlead pr bands A ν1 hyp
  subst hPd
  have hlead' : (0 : ℝ) < (P.leadingCoeff : ℝ) := by exact_mod_cast hlead
  have hP0 : P ≠ 0 := by
    intro h; rw [h, leadingCoeff_zero] at hlead; exact lt_irrefl _ hlead
  set Bθ : ℝ := A * (2 ^ P.natDegree * (P.leadingCoeff : ℝ) * (b : ℝ) ^ P.natDegree) with hBθ
  have hBθ0 : 0 ≤ Bθ := by positivity
  obtain ⟨νa, ha⟩ := claim_eq4_eventually_large b hb (min κ (mu P.natDegree) / 4 / K) 2
    (by positivity)
  obtain ⟨νb, hb'⟩ := claim_eq4_eventually_large b hb (3 * mu P.natDegree / 4) (2 * C0 + 3)
    (by positivity)
  obtain ⟨νc, hc'⟩ := claim_eq4_eventually_large b hb (κ / 2) (2 * C0 * Bθ + 1) (by positivity)
  obtain ⟨νd, hd'⟩ := claim_eq4_eventually_large b hb (3 * κ / 4) (C0 * 2 ^ P.natDegree + 1)
    (by positivity)
  refine ⟨max (max ν1 νa) (max (max νb νc) νd), ?_⟩
  intro ν hν mf ρ hF n hn hnz n'
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνa : νa ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνb : νb ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hν
  have hνc : νc ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hν
  have hνd : νd ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  obtain ⟨hcardA, hsep⟩ := hyp ν hν1
  have hmf1 : 1 ≤ mf := hF.1
  have hmfb : mf < b := hF.2.1
  have hmf0 : mf ≠ 0 := by omega
  have hnz' : ∃ r j, MC.gP (claim_eq4_ct b P pr bands ν) mf n r j ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hnz fun r j => hcon r j
  exact MG.mode_grouped (claim_eq4_ct b P pr bands ν) hb hd κ hκ C0 K hC0 hK IB
    (MC.PhiM (claim_eq4_ct b P pr bands ν) mf ρ n) (MC.PhiM (claim_eq4_ct b P pr bands ν) mf ρ n')
    (MC.AP (claim_eq4_ct b P pr bands ν) mf (ρ (lab0 q)) n)
    (MC.AP (claim_eq4_ct b P pr bands ν) mf (ρ (lab0 q)) n')
    (MC.PhiM_poly _ mf ρ hmf0 n) (MC.PhiM_poly _ mf ρ hmf0 n')
    (MC.gP (claim_eq4_ct b P pr bands ν) mf n)
    (fun r j i => (((MC.Qh (claim_eq4_ct b P pr bands ν) mf (ρ (lab0 q)) (r + j)).coeff i : ℤ) : ℝ))
    (MC.topMC (claim_eq4_ct b P pr bands ν) mf)
    (fun r i => rfl)
    (fun r j i h => by
      rw [MC.Qh_coeff_high _ mf _ (r + j) i (by omega), Int.cast_zero])
    (fun r j h => by
      rw [show (claim_eq4_ct b P pr bands ν).d - r - j = (claim_eq4_ct b P pr bands ν).d - (r + j)
        by omega, MC.Qh_coeff_top _ mf hmf0 hP0 _ (r + j) h]
      try rfl)
    hnz' Bθ hBθ0
    (fun r j hj => MC.pick (claim_eq4_ct b P pr bands ν) mf hb hlead κ hκ hsep hmf1 hmfb.le n hn
      A hcardA r j hj)
    (ha ν hνa) (hb' ν hνb) (hc' ν hνc) (hd' ν hνd)

/-- **PROVED**: the `S⁺` variance bound (4) in `RegimeUP` form. -/
theorem eq4MCP_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ) : Eq4MCP b d q :=
  eq4MCP_of_mode b hb d hd q (modeMC_holds b hb d hd q)

/-- **PROVED**: the family mass node (`RegimeUP` form). -/
theorem massMCP_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ) : MassMCP b d q :=
  massMCP_of_eq4 b hb d q (eq4MCP_holds b hb d hd q)

/-- **G4 assembly without the mode node** (PROVED): `StabilityMCP` and the seven §6–§8 family nodes
give `MCSingle`, `d ≥ 3`, `u₀, c, η` before `P`. -/
theorem mcSingle_of_openS (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ) (hSt : StabilityMCP b d q)
    (hSch : HSchedMCP b d q) (hSM : HStartMonoMCP b d γ q) (hCa : HCauchyMCP b d γ q)
    (hCn : HCancelMCP b d γ q) (hFi : HFinishMCP b d γ q)
    (h9 : Eq9MCP b d q) (hbd : BlockDelMCP b hb d γ 1 q) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MCSingle b P γ q u₀ c η :=
  mcSingle_of_openM b hb d hd γ hγ q (modeMC_holds b hb d hd q) hSt hSch hSM hCa hCn hFi h9 hbd

end

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.MC.Qh_eval
#print axioms H4P.HL.UR.DC.IntMC.MC.Qh_natDegree
#print axioms H4P.HL.UR.DC.IntMC.MC.Qh_coeff_high
#print axioms H4P.HL.UR.DC.IntMC.MC.Qh_coeff_top
#print axioms H4P.HL.UR.DC.IntMC.MC.PhiM_poly
#print axioms H4P.HL.UR.DC.IntMC.MC.gP_lower
#print axioms H4P.HL.UR.DC.IntMC.MC.gP_upper
#print axioms H4P.HL.UR.DC.IntMC.MC.pick
#print axioms H4P.HL.UR.DC.IntMC.modeMC_holds
#print axioms H4P.HL.UR.DC.IntMC.eq4MCP_holds
#print axioms H4P.HL.UR.DC.IntMC.massMCP_holds
#print axioms H4P.HL.UR.DC.IntMC.mcSingle_of_openS
