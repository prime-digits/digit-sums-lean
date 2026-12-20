import Mathlib
import DigitSums.H4.IntPQC_eq9

/-!
# PQClose (Q10117): `claimPQ_eq9` for the quadratic pair, from the mixed-harmonic lemma

`H4/IntPQC_eq9.lean` (Q8010b) proves every piece of `claimPQ_eq9` except the mixed-harmonic
sub-lemma, whose statement it records as the `Prop` `H4.IntPQ.MixedHarm` (it used to be the sorried
theorem `claimPQ_eq9_mixed_harm`; `MixedHarm` was defined here as its type). This file proves the
two declarations that sit downstream of that sub-lemma (`claimPQ_eq9_bnd_T3path`,
`claimPQ_eq9_of`), verbatim, with the sub-lemma as an explicit hypothesis `harm : MixedHarm`
(check: `#print axioms` at the end shows only the standard axioms). `H4L.PQ.mixed_harm` proves
`MixedHarm`; `H4/PairChain.lean` then gives the legacy names their sorry-free proofs.

The declarations are placed in namespace `H4.IntPQ` (new names, suffix `_of_harm`) so that the
copied proofs elaborate exactly as in the source file.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPQ

open H4.Int H4.IntP
open H4.IntQ (muQ BexQ)

noncomputable section

set_option maxHeartbeats 2000000 in
/-- mixed test at `ω ≠ 0`, either label: Fejér majorant `claim_eq9_fejer` + harmonics
`claimPQ_eq9_mixed_harm` (INT `claim_eq9_mixed_path`). -/
theorem claimPQ_eq9_bnd_T3path_of_harm (harm : MixedHarm) (h5 : claimPQ_eq5quad) (hst : claimPQ_stability)
    (hms : claimPQ_mass) : claimPQ_eq9_Est claimPQ_eq9_F5 := by
  intro b hb P hd hlead γ hγ D u hu
  refine pregimeQ_mono (pregimeQ_and
    (harm h5 hst hms b hb P hd hlead γ hγ D u hu)
    (pregimeQ_and (hms b hb P hd hlead γ hγ D u hu) (claimPQ_L_growth_holds b hb P hd u hu))) ?_
  rintro pp ⟨hharm, hms, hLg⟩ ν1 bands hbands
  obtain ⟨θh, hθh, ℓ1, hℓ1, HH⟩ := hharm ν1 bands hbands
  obtain ⟨cm, hcm, Cm, hCm, νm, Hm⟩ := hms ν1 bands hbands
  obtain ⟨θY, hθY, νY, HY⟩ := hLg ν1 bands hbands 1 one_pos
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb (0.249 * θY) (by positivity) 16
  refine ⟨min θh (0.001 * θY), lt_min hθh (by positivity), ℓ1, hℓ1, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨C, hC, νh, HC⟩ := HH ℓ hℓ hℓ' Nmax
  refine ⟨4 * (1 + Cm) + 4 * C, by positivity, max (max νh νm) (max νY (max n2 1)),
    fun ν hν K hK N hN s hs l n hl1 hl2 hn1 hn2 v hv i ω => ?_⟩
  have hνh : νh ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνm : νm ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνY : νY ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hn2' : n2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hν
  have hν1 : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hν
  set pc : PCtx := ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ with hpc
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1' : (1 : ℝ) < X := one_lt_pow₀ hb1 (by omega)
  have hX1 : (1 : ℝ) ≤ X := hX1'.le
  have hX0 : (0 : ℝ) < X := by linarith
  have hRHS0 : 0 ≤ (4 * (1 + Cm) + 4 * C) * X ^ (-min θh (0.001 * θY)) := by positivity
  by_cases hω : ω = fun _ => false
  · exact (claimPQ_eq9_smass_true pc s _ fun _ _ _ _ _ _ _ => Or.inl hω).trans hRHS0
  have hY : X ^ θY ≤ (pc.base.Y : ℝ) := by
    have h1 : X ^ θY ≤ (pc.L 1 : ℝ) := HY ν hνY K hK
    have h2 := claim_eq9_L_le_Y pc.base hb
    have h3 : 1 < X ^ θY := Real.one_lt_rpow hX1' hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (pc.base.Y : ℝ) < X ^ θY := max_lt h3 hlt
    have : (pc.L 1 : ℝ) ≤ max 1 (pc.base.Y : ℝ) := h2
    linarith
  have hY0 : (0 : ℝ) < pc.base.Y := lt_of_lt_of_le (by positivity) hY
  have hY1 : (1 : ℝ) ≤ pc.base.Y := le_trans (Real.one_le_rpow hX1 hθY.le) hY
  set Hn : ℕ := ⌊(pc.base.Y : ℝ) ^ (0.001 : ℝ)⌋₊ with hHn
  have hYa : (1 : ℝ) ≤ (pc.base.Y : ℝ) ^ (0.001 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
  have hHle : (Hn : ℝ) ≤ (pc.base.Y : ℝ) ^ (0.001 : ℝ) := Nat.floor_le (by positivity)
  have hHlt : (pc.base.Y : ℝ) ^ (0.001 : ℝ) < Hn + 1 := Nat.lt_floor_add_one _
  have hδ : claimPQ_eq9_Yq pc ≤ 1 / (8 * ((Hn : ℝ) + 1)) := by
    have h16 : (16 : ℝ) ≤ (pc.base.Y : ℝ) ^ (0.249 : ℝ) := by
      have := H2 ν hn2'
      calc (16 : ℝ) ≤ X ^ (0.249 * θY) := this
        _ = (X ^ θY) ^ (0.249 : ℝ) := by rw [← Real.rpow_mul hX0.le]; ring_nf
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hY (by norm_num)
    have hH1 : (Hn : ℝ) + 1 ≤ 2 * (pc.base.Y : ℝ) ^ (0.001 : ℝ) := by linarith
    have hsplit : (pc.base.Y : ℝ) ^ (0.25 : ℝ) =
        (pc.base.Y : ℝ) ^ (0.249 : ℝ) * (pc.base.Y : ℝ) ^ (0.001 : ℝ) := by
      rw [← Real.rpow_add hY0]; norm_num
    have hq : claimPQ_eq9_Yq pc = ((pc.base.Y : ℝ) ^ (0.25 : ℝ))⁻¹ := by
      unfold claimPQ_eq9_Yq; rw [Real.rpow_neg hY0.le]; norm_num
    rw [hq, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul,
      hsplit]
    have hp : 0 < (pc.base.Y : ℝ) ^ (0.001 : ℝ) := by positivity
    nlinarith
  set θs : ℕ → ℕ → ℤ → ℕ → (Fin pc.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℝ :=
    fun k1 k2 x M u t t' => claimPQ_eq9_mphase pc s x M k1 k2 u t t' l n v i ω with hθs
  have h1 := claimPQ_eq9_smass_anti pc s
    (fun k1 k2 x M u t t' => claimPQ_eq9_Yq pc ≤ dist1 (θs k1 k2 x M u t t'))
    (fun k1 k2 x M u t t' => (ω = fun _ => false) ∨ claimPQ_eq9_T3 pc s x M k1 k2 u t t' l n v i ω)
    (fun k1 k2 x M u t t' h => Or.inr (Or.inr h))
  set PS := pc.kbox ×ˢ (pc.kbox ×ˢ (pc.xret ×ˢ (Q2.Mset pc ×ˢ (pc.base.ubox ×ˢ
      (pc.tbox s ×ˢ pc.tbox s))))) with hPS
  set wp : ℕ × ℕ × ℕ × ℕ × (Fin pc.base.H → ℕ) × (Fin N → ℕ) × (Fin N → ℕ) → ℝ :=
    fun p => Q2.lawW pc s p.2.2.1 p.2.2.2.1 p.1 p.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2
    with hwp
  set θp : ℕ × ℕ × ℕ × ℕ × (Fin pc.base.H → ℕ) × (Fin N → ℕ) × (Fin N → ℕ) → ℝ :=
    fun p => θs p.1 p.2.1 (p.2.2.1 : ℤ) p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2
    with hθp
  have h2 : claimPQ_eq9_smass pc s
      (fun k1 k2 x M u t t' => claimPQ_eq9_Yq pc ≤ dist1 (θs k1 k2 x M u t t')) ≤
      ∑ p ∈ PS, (if claimPQ_eq9_Yq pc < dist1 (θp p) then 0 else wp p) := by
    rw [hPS, claimPQ_eq9_flat pc s (fun k1 k2 x M u t t' =>
      if claimPQ_eq9_Yq pc < dist1 (θs k1 k2 (x : ℤ) M u t t') then 0
      else Q2.lawW pc s x M k1 k2 u t t')]
    unfold claimPQ_eq9_smass
    refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ =>
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => Finset.sum_le_sum fun u _ =>
      Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ => ?_
    have hw := Q2.lawW_nonneg pc s (x : ℤ) M k1 k2 u t t'
    by_cases ha : claimPQ_eq9_Yq pc ≤ dist1 (θs k1 k2 (x : ℤ) M u t t')
    · rw [if_pos ha]; split_ifs <;> linarith
    · rw [if_neg ha, if_neg (fun h => ha h.le)]
  have hε : ∀ m : ℤ, m ≠ 0 → |m| ≤ Hn →
      ‖∑ p ∈ PS, (wp p : ℂ) * DigitSums.ErdosTuran.e (m * θp p)‖ ≤ C * X ^ (-θh) := by
    intro m hm hmH
    have hmY : (|m| : ℝ) ≤ (pc.base.Y : ℝ) ^ (0.001 : ℝ) := by
      have : (|m| : ℝ) ≤ (Hn : ℝ) := by exact_mod_cast hmH
      linarith
    have := HC ν hνh K hK N hN s hs l n hl1 hl2 hn1 hn2 v hv i ω hω m hm hmY
    refine le_of_eq_of_le ?_ this
    unfold claimPQ_eq9_hsum
    rw [hPS, claimPQ_eq9_flat pc s (fun k1 k2 x M u t t' =>
      ((Q2.lawW pc s x M k1 k2 u t t' : ℝ) : ℂ) *
        DigitSums.ErdosTuran.e (m * θs k1 k2 (x : ℤ) M u t t'))]
    simp only [H4.pac_e_eq, hθs]
    rfl
  have hfej := claim_eq9_fejer PS wp (fun p => Q2.lawW_nonneg pc s _ _ _ _ _ _ _) θp Hn
    (claimPQ_eq9_Yq pc) hδ (C * X ^ (-θh)) (by positivity) hε
  have hW : ∑ p ∈ PS, wp p ≤ 1 + Cm := by
    have e : ∑ p ∈ PS, wp p = Q2.lawMass pc s := by
      rw [hPS, claimPQ_eq9_flat pc s (fun k1 k2 x M u t t' => Q2.lawW pc s x M k1 k2 u t t')]; rfl
    rw [e]
    refine (claimPQ_eq9_lawMass_le pc s hs).trans ?_
    have hjw0 : ∀ (x : ℤ) M k1 k2, 0 ≤ Q2.jw pc x M k1 k2 := fun x M k1 k2 => Q2.jw_nonneg pc x M k1 k2
    have hm1 : |∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 - 1| ≤ Cm * X ^ (-cm) := (Hm ν hνm K hK).1
    have hsub : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc,
        Q2.jw pc x M k1 k2 ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 := by
      refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
        Finset.sum_nonneg fun M _ => hjw0 _ _ _ _
      intro x hx
      have : 2 * pc.b * pc.Xn ≤ pc.xN := by unfold PCtx.xN; nlinarith
      simp only [PCtx.xret, Finset.mem_Ico, Finset.mem_range] at hx ⊢
      omega
    have hXc : X ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have := le_abs_self (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 - 1)
    have : Cm * X ^ (-cm) ≤ Cm := mul_le_of_le_one_right hCm hXc
    linarith
  have hHX : X ^ (0.001 * θY) ≤ (Hn : ℝ) + 1 := by
    calc X ^ (0.001 * θY) = (X ^ θY) ^ (0.001 : ℝ) := by rw [← Real.rpow_mul hX0.le]; ring_nf
      _ ≤ (pc.base.Y : ℝ) ^ (0.001 : ℝ) := Real.rpow_le_rpow (by positivity) hY (by norm_num)
      _ ≤ _ := hHlt.le
  have hW0 : 0 ≤ ∑ p ∈ PS, wp p := Finset.sum_nonneg fun p _ => Q2.lawW_nonneg pc s _ _ _ _ _ _ _
  have hfirst : 4 * (∑ p ∈ PS, wp p) / ((Hn : ℝ) + 1) ≤ 4 * (1 + Cm) * X ^ (-(0.001 * θY)) := by
    rw [Real.rpow_neg hX0.le, div_le_iff₀ (by positivity)]
    have hp : 0 < X ^ (0.001 * θY) := by positivity
    calc 4 * (∑ p ∈ PS, wp p) ≤ 4 * (1 + Cm) := by linarith
      _ = 4 * (1 + Cm) * ((X ^ (0.001 * θY))⁻¹ * X ^ (0.001 * θY)) := by
          rw [inv_mul_cancel₀ hp.ne']; ring
      _ ≤ 4 * (1 + Cm) * (X ^ (0.001 * θY))⁻¹ * ((Hn : ℝ) + 1) := by
          rw [← mul_assoc]; gcongr
  have hpow : ∀ e, min θh (0.001 * θY) ≤ e → X ^ (-e) ≤ X ^ (-min θh (0.001 * θY)) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have a1 := mul_le_mul_of_nonneg_left (hpow _ (min_le_right _ _))
    (by positivity : (0 : ℝ) ≤ 4 * (1 + Cm))
  have a2 := mul_le_mul_of_nonneg_left (hpow _ (min_le_left _ _))
    (by positivity : (0 : ℝ) ≤ 4 * C)
  change claimPQ_eq9_F5 pc ℓ N s l n v i ω ≤ (4 * (1 + Cm) + 4 * C) * X ^ (-min θh (0.001 * θY))
  refine le_trans h1 (le_trans h2 (le_trans hfej ?_))
  nlinarith


/-! ## Assembly -/

theorem claimPQ_eq9_of_harm (harm : MixedHarm) (h5 : claimPQ_eq5quad) (hst : claimPQ_stability)
    (hms : claimPQ_mass) : claimPQ_eq9 := by
  intro b hb P hd hlead γ hγ D u hu
  have e1 := claimPQ_eq9_bnd_T1 h5 hst hms b hb P hd hlead γ hγ D u hu
  have e2 := claimPQ_eq9_bnd_T2 h5 hst hms b hb P hd hlead γ hγ D u hu
  have e3 := claimPQ_eq9_bnd_T3same h5 hst hms b hb P hd hlead γ hγ D u hu
  have e4 := claimPQ_eq9_bnd_T3lab h5 hst hms b hb P hd hlead γ hγ D u hu
  have e5 := claimPQ_eq9_bnd_T3path_of_harm harm h5 hst hms b hb P hd hlead γ hγ D u hu
  refine pregimeQ_mono (pregimeQ_and (claimPQ_eq9_basic b P) (pregimeQ_and e1 (pregimeQ_and e2
    (pregimeQ_and e3 (pregimeQ_and e4 e5))))) ?_
  rintro pp ⟨⟨hη, hχ, hχ1⟩, h1, h2, h3, h4, h5⟩ ν1 bands hbands
  set pcs : ℕ → ℕ → PCtx := fun ν K => ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ with hpcs
  have hX : ∀ ν K, 1 ≤ (pcs ν K).Xr := fun ν K =>
    one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hall := claimPQ_eq9_bnd_max b u pcs hX _ _
    (claimPQ_eq9_bnd_max b u pcs hX _ _
      (claimPQ_eq9_bnd_max b u pcs hX _ _
        (claimPQ_eq9_bnd_max b u pcs hX _ _ (h1 ν1 bands hbands) (h2 ν1 bands hbands))
        (h3 ν1 bands hbands)) (h4 ν1 bands hbands)) (h5 ν1 bands hbands)
  obtain ⟨θ, hθ, ℓ1, hℓ1, H⟩ := hall
  refine ⟨min ℓ1 (θ / (800 * pp.η1)), lt_min hℓ1 (by positivity), fun ℓ hℓ hℓ0 Nmax => ?_⟩
  obtain ⟨C, hC, ν0, HC⟩ := H ℓ hℓ (lt_of_lt_of_le hℓ0 (min_le_left _ _)) Nmax
  have hℓθ : 100 * (ℓ * pp.η1) ≤ θ / 8 := by
    have h := lt_of_lt_of_le hℓ0 (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h
    nlinarith
  refine ⟨θ / 2, by positivity, 90 * (2 + 1 / (θ / 4 * Real.log 2)) * 2 ^ Nmax * C, ?_, ν0,
    fun ν hν K hK N hN s hs => ?_⟩
  · have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  exact claimPQ_eq9_step (pcs ν K) hb hη hχ hχ1 θ ℓ hθ hℓ hℓθ C hC Nmax hN s
    (fun l n a1 a2 a3 a4 v hv i ω => HC ν hν K hK N hN s hs l n a1 a2 a3 a4 v hv i ω)

end

end H4.IntPQ

#print axioms H4.IntPQ.claimPQ_eq9_of_harm
