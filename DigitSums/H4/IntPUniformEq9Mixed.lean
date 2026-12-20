import Mathlib
import DigitSums.H4.IntPUniformEq9Tweyl
import DigitSums.H4.IntPUniformEq9Exc
import DigitSums.H4.IntPUniformBlockU

/-!
# G2 pairs, eq9 (thread peq9): the mixed test at `ω ≠ 0`; `Eq9PU` PROVED

Ports of `claimP_eq9_moved` (`min θ_b θ_c`, `ℓ_c`), `claimP_eq9_mixed_harm` (`min θ_c (θ_Y/2)`)
and `claimP_eq9_bnd_T3path` (`min θ_h (θ_Y/1000)`), savings before `P`.  Conclusions:
`eq9_bndF5PU`, `eq9PU_holds` (the open node `Eq9PU` closed) and
`pairEst_deg3_uniform_of_blockDel2` (the uniform pair estimate for `d ≥ 3` from the two
block-deletion nodes `BDeletePU`, `BDensityPU` only).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPU

open H4.Int H4.IntP

noncomputable section

set_option maxHeartbeats 2000000 in
/-- `claimP_eq9_moved`, uniform form. -/
theorem eq9_movedPU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : 3 ≤ d) (u : ℝ) (hu : 0 < u) :
    PRegimeU d (fun pp => ∃ θ : ℝ, 0 < θ ∧ ∃ ℓ1 : ℝ, 0 < ℓ1 ∧
      ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ1 → ForPPU b d u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
      ∀ (hh : Fin (pcs ν K).base.H) (l m : ℤ), 1 ≤ |l| → |l| ≤ ((pcs ν K).L ℓ : ℤ) ^ 100 →
        m ≠ 0 → (|m| : ℝ) ≤ ((pcs ν K).base.Y : ℝ) ^ (0.001 : ℝ) →
        ∃ Λ : ℕ → ℕ → ℕ → ℕ → (Fin (pcs ν K).base.H → ℕ) → ℝ,
          (∀ (k1 k2 x M : ℕ) (uu : Fin (pcs ν K).base.H → ℕ) (lb : Bool) (p : ℕ) (c : ℤ),
            claimP_eq9_tsG (pcs ν K).base (((pcs ν K).lab (kOf k1 k2 lb)).dlaw hh M p c) hh M
              ((x : ℤ) + ∑ h : Fin (pcs ν K).base.H, (pcs ν K).base.q h M * (uu h : ℤ))
              (((m * l : ℤ) : ℝ) / ((pcs ν K).b : ℝ) ^ (pcs ν K).base.B)
              (Pk (pcs ν K).P (kOf k1 k2 false)) ≤ Λ k1 k2 x M uu) ∧
          ∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox, ∑ x ∈ (pcs ν K).xret,
            ∑ M ∈ (pcs ν K).base.Mset, ∑ uu ∈ (pcs ν K).base.ubox,
              (pcs ν K).jw x M k1 k2 * (∏ h : Fin (pcs ν K).H, (((pcs ν K).base.R h : ℝ))⁻¹) *
                Λ k1 k2 x M uu
            ≤ C * (pcs ν K).Xr ^ (-θ))) := by
  refine pregimeU_mono (pregimeU_and (eq9_tweylPU b hb d hd0 u hu)
    (pregimeU_and (eq9_excmassPU b hb d hd0 u hu) (massPU_holds b hb d hd0 u hu))) ?_
  rintro pp ⟨⟨θb, hθb, htw⟩, ⟨θc, hθc, ℓc, hℓc, hex⟩, ⟨cm, hcm, hms⟩⟩
  refine ⟨min θb θc, lt_min hθb hθc, ℓc, hℓc, fun ℓ hℓ hℓ' => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cb, hCb, νb, HB⟩ := htw P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cc, hCc, νc, HC⟩ := hex ℓ hℓ hℓ' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cm, hCm, νm, Hm⟩ := hms P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  have hd : 3 ≤ P.natDegree := hd0
  refine ⟨Cc + Cb * (1 + Cm), by positivity, max (max νb νc) νm,
    fun ν hν K hK hh l m hl1 hl2 hm hmY => ?_⟩
  have hνb : νb ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνc : νc ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνm : νm ≤ ν := le_trans (le_max_right _ _) hν
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1 : (1 : ℝ) ≤ X := one_le_pow₀ hb1
  have hCbX : 0 ≤ Cb * X ^ (-θb) := by positivity
  set E : ℕ → ℕ → ℕ → ℕ → (Fin pc.base.H → ℕ) → Prop := fun k1 k2 x M uu =>
    k1 ∈ pc.kbox ∧ k2 ∈ pc.kbox ∧ ¬ claimP_eq9_exc pc hh M (kOf k1 k2 false)
      ((x : ℤ) + ∑ h : Fin pc.base.H, pc.base.q h M * (uu h : ℤ)) (m * l) with hE
  refine ⟨fun k1 k2 x M uu => if E k1 k2 x M uu then Cb * X ^ (-θb) else 1, ?_, ?_⟩
  · intro k1 k2 x M uu lb p c
    by_cases hEk : E k1 k2 x M uu
    · exact le_trans (HB ν hνb K hK hh M p c _ (m * l) k1 k2 lb hEk.1 hEk.2.1 hEk.2.2)
        (le_of_eq (if_pos hEk).symm)
    · exact le_trans (claimP_eq9_tsG_le_one pc _ hh M p c _ _ _) (le_of_eq (if_neg hEk).symm)
  · have hjw0 : ∀ (x : ℤ) M k1 k2, 0 ≤ pc.jw x M k1 k2 := fun x M k1 k2 => pc.jw_nonneg x M k1 k2
    have hP0 : 0 ≤ ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ :=
      Finset.prod_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
    have hpt : ∀ k1 ∈ pc.kbox, ∀ k2 ∈ pc.kbox, ∀ (x M : ℕ) (uu : Fin pc.base.H → ℕ),
        pc.jw x M k1 k2 * (∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
          (if E k1 k2 x M uu then Cb * X ^ (-θb) else 1) ≤
        (if claimP_eq9_exc pc hh M (kOf k1 k2 false)
            ((x : ℤ) + ∑ h : Fin pc.base.H, pc.base.q h M * (uu h : ℤ)) (m * l)
          then pc.jw x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ else 0) +
        Cb * X ^ (-θb) * (pc.jw x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) := by
      intro k1 hk1 k2 hk2 x M uu
      have h0 : 0 ≤ pc.jw x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ :=
        mul_nonneg (hjw0 _ _ _ _) hP0
      by_cases hex' : claimP_eq9_exc pc hh M (kOf k1 k2 false)
          ((x : ℤ) + ∑ h : Fin pc.base.H, pc.base.q h M * (uu h : ℤ)) (m * l)
      · have hnE : ¬ E k1 k2 x M uu := fun h => h.2.2 hex'
        rw [if_neg hnE, if_pos hex']
        nlinarith
      · have hEk : E k1 k2 x M uu := ⟨hk1, hk2, hex'⟩
        rw [if_pos hEk, if_neg hex']
        nlinarith
    have hsumu := claimP_eq9_sumu pc
    have h5 : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
        ∑ uu ∈ pc.base.ubox, pc.jw x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ ≤
        1 + Cm := by
      have hm1 : |∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 - 1| ≤ Cm * X ^ (-cm) := (Hm ν hνm K hK).1
      have hsub : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
          ∑ uu ∈ pc.base.ubox, pc.jw x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ ≤
          ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
            ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 := by
        refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => ?_
        refine le_trans (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ =>
          (show ∑ uu ∈ pc.base.ubox, pc.jw x M k1 k2 * ∏ h : Fin pc.H,
              ((pc.base.R h : ℝ))⁻¹ ≤ pc.jw x M k1 k2 by
            rw [← Finset.mul_sum]
            have := hjw0 x M k1 k2
            nlinarith)) ?_
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
          Finset.sum_nonneg fun M _ => hjw0 _ _ _ _
        intro x hx
        have : 2 * pc.b * pc.Xn ≤ pc.xN := by unfold PCtx.xN; nlinarith
        simp only [PCtx.xret, Finset.mem_Ico, Finset.mem_range] at hx ⊢
        omega
      have hXc : X ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
      have := le_abs_self (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 - 1)
      have : Cm * X ^ (-cm) ≤ Cm := mul_le_of_le_one_right hCm hXc
      linarith
    have hexc := HC ν hνc K hK hh l m hl1 hl2 hm hmY
    have hpow : ∀ e, min θb θc ≤ e → X ^ (-e) ≤ X ^ (-min θb θc) :=
      fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have a1 := mul_le_mul_of_nonneg_left (hpow θc (min_le_right _ _)) hCc
    have a2 := mul_le_mul_of_nonneg_left (hpow θb (min_le_left _ _))
      (by positivity : (0 : ℝ) ≤ Cb * (1 + Cm))
    calc _ ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
          ∑ uu ∈ pc.base.ubox,
          ((if claimP_eq9_exc pc hh M (kOf k1 k2 false)
              ((x : ℤ) + ∑ h : Fin pc.base.H, pc.base.q h M * (uu h : ℤ)) (m * l)
            then pc.jw x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ else 0) +
          Cb * X ^ (-θb) * (pc.jw x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹)) :=
          Finset.sum_le_sum fun k1 hk1 => Finset.sum_le_sum fun k2 hk2 =>
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ =>
              Finset.sum_le_sum fun uu _ => hpt k1 hk1 k2 hk2 x M uu
      _ = (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
            ∑ uu ∈ pc.base.ubox,
            (if claimP_eq9_exc pc hh M (kOf k1 k2 false)
                ((x : ℤ) + ∑ h : Fin pc.base.H, pc.base.q h M * (uu h : ℤ)) (m * l)
              then pc.jw x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ else 0)) +
          Cb * X ^ (-θb) * ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
            ∑ uu ∈ pc.base.ubox, pc.jw x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ Cc * X ^ (-θc) + Cb * X ^ (-θb) * (1 + Cm) :=
          add_le_add hexc (mul_le_mul_of_nonneg_left h5 hCbX)
      _ ≤ (Cc + Cb * (1 + Cm)) * X ^ (-min θb θc) := by nlinarith

set_option maxHeartbeats 2000000 in
/-- `claimP_eq9_mixed_harm`, uniform form. -/
theorem eq9_mixed_harmPU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : 3 ≤ d) (u : ℝ) (hu : 0 < u) :
    PRegimeU d (fun pp => ∃ θ : ℝ, 0 < θ ∧ ∃ ℓ1 : ℝ, 0 < ℓ1 ∧
      ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ1 → ∀ Nmax : ℕ, ForPPU b d u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ K, Kok b u ν K → ∀ N ≤ Nmax, ∀ s : PSched (pcs ν K).H N, (pcs ν K).SchedOKP s →
        ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ ((pcs ν K).L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
        |n| ≤ ((pcs ν K).L ℓ : ℤ) ^ 100 → ∀ v ∈ (pcs ν K).base.endpts ℓ, ∀ i : Bool,
        ∀ ω : Fin N → Bool, (ω ≠ fun _ => false) → ∀ m : ℤ, m ≠ 0 →
        (|m| : ℝ) ≤ ((pcs ν K).base.Y : ℝ) ^ (0.001 : ℝ) →
          claimP_eq9_hsum (pcs ν K) s l n v i ω m ≤ C * (pcs ν K).Xr ^ (-θ))) := by
  refine pregimeU_mono (pregimeU_and (eq9_basic2PU d)
    (pregimeU_and (eq9_movedPU b hb d hd0 u hu)
      (pregimeU_and (massPU_holds b hb d hd0 u hu) (lGrowthPU_holds b hb d hd0 u hu)))) ?_
  rintro pp ⟨⟨hη, hη', hχ, hχ1⟩, ⟨θc, hθc, ℓc, hℓc, hmv⟩, ⟨cm, hcm, hms⟩, hLg⟩
  obtain ⟨θY, hθY, HY'⟩ := hLg 1 one_pos
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb θY hθY 2
  refine ⟨min θc (θY / 2), lt_min hθc (by positivity), ℓc, hℓc, fun ℓ hℓ hℓ' Nmax => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cc, hCc, νc, HC⟩ := hmv ℓ hℓ hℓ' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cm, hCm, νm, Hm⟩ := hms P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νY, HY⟩ := HY' P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  have hd : 3 ≤ P.natDegree := hd0
  refine ⟨Cc + 4 * (1 + Cm), by positivity, max (max νc νm) (max νY (max n2 1)),
    fun ν hν K hK N hN s hs l n hl1 hl2 hn1 hn2 v hv i ω hω m hm hmY => ?_⟩
  have hνc : νc ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνm : νm ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνY : νY ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hn2' : n2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hν
  have hν1 : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hν
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1' : (1 : ℝ) < X := one_lt_pow₀ hb1 (by omega)
  have hX1 : (1 : ℝ) ≤ X := hX1'.le
  have hX0 : (0 : ℝ) < X := by linarith
  have hjw0 : ∀ (x : ℤ) M k1 k2, 0 ≤ pc.jw x M k1 k2 := fun x M k1 k2 => pc.jw_nonneg x M k1 k2
  have h5 : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
      pc.jw x M k1 k2 ≤ 1 + Cm := by
    have hm1 : |∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 - 1| ≤ Cm * X ^ (-cm) := (Hm ν hνm K hK).1
    have hsub : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
        pc.jw x M k1 k2 ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 := by
      refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
        Finset.sum_nonneg fun M _ => hjw0 _ _ _ _
      intro x hx
      have : 2 * pc.b * pc.Xn ≤ pc.xN := by unfold PCtx.xN; nlinarith
      simp only [PCtx.xret, Finset.mem_Ico, Finset.mem_range] at hx ⊢
      omega
    have hXc : X ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have := le_abs_self (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 - 1)
    have : Cm * X ^ (-cm) ≤ Cm := mul_le_of_le_one_right hCm hXc
    linarith
  have hY : X ^ θY ≤ (pc.base.Y : ℝ) := by
    have h1 : X ^ θY ≤ (pc.L 1 : ℝ) := HY ν hνY K hK
    have h2 := claim_eq9_L_le_Y pc.base hb
    have h3 : 1 < X ^ θY := Real.one_lt_rpow hX1' hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (pc.base.Y : ℝ) < X ^ θY := max_lt h3 hlt
    have : (pc.L 1 : ℝ) ≤ max 1 (pc.base.Y : ℝ) := h2
    linarith
  have hX2 : 2 ≤ X ^ θY := H2 ν hn2'
  have hθη : ∀ hh : Fin pc.base.H, θY ≤ pc.base.η hh := by
    intro hh
    have hηH : pc.base.η pc.base.H ≤ pc.base.η hh := by
      unfold Ctx.η
      have : pc.pr.χ ^ (2 * pc.base.H) ≤ pc.pr.χ ^ (2 * (hh : ℕ)) :=
        pow_le_pow_of_le_one hχ.le hχ1 (by
          have h2 : (hh : ℕ) < pc.bd.H := hh.2
          show 2 * (hh : ℕ) ≤ 2 * pc.bd.H; omega)
      exact mul_le_mul_of_nonneg_right this hη.le
    have hYle : (pc.base.Y : ℝ) ≤ X ^ pc.base.η pc.base.H := by
      show ((⌊X ^ pc.base.η pc.base.H⌋₊ : ℕ) : ℝ) ≤ X ^ pc.base.η pc.base.H
      exact Nat.floor_le (by positivity)
    have : X ^ θY ≤ X ^ pc.base.η pc.base.H := hY.trans hYle
    have := (Real.rpow_le_rpow_left_iff hX1').1 this
    linarith
  have hG1 : ∀ hh : Fin pc.base.H, 1 ≤ pc.base.G hh := by
    intro hh
    show 1 ≤ ⌊X ^ (pc.base.η hh / 2)⌋₊
    refine Nat.le_floor ?_
    push_cast
    exact Real.one_le_rpow hX1 (by have := hθη hh; linarith)
  have hR1 : ∀ hh : Fin pc.base.H, 1 ≤ pc.base.R hh := by
    intro hh
    show 1 ≤ ⌊X ^ pc.base.η hh⌋₊
    refine Nat.le_floor ?_
    push_cast
    exact Real.one_le_rpow hX1 (by have := hθη hh; linarith)
  have h6 : ∀ hh : Fin pc.base.H, (pc.base.G hh : ℝ) / pc.base.R hh ≤ 2 * X ^ (-(θY / 2)) := by
    intro hh
    have hθη' := hθη hh
    set η := pc.base.η hh with hηdef
    have hXη2 : 2 ≤ X ^ η := hX2.trans (Real.rpow_le_rpow_of_exponent_le hX1 hθη')
    have hG : (pc.base.G hh : ℝ) ≤ X ^ (η / 2) := by
      show ((⌊X ^ (η / 2)⌋₊ : ℕ) : ℝ) ≤ X ^ (η / 2)
      exact Nat.floor_le (by positivity)
    have hR : X ^ η / 2 ≤ (pc.base.R hh : ℝ) := by
      show X ^ η / 2 ≤ ((⌊X ^ η⌋₊ : ℕ) : ℝ)
      have := Nat.sub_one_lt_floor (X ^ η)
      linarith
    have hRpos : (0 : ℝ) < pc.base.R hh := by linarith
    have hsq : X ^ (η / 2) * X ^ (η / 2) = X ^ η := by rw [← Real.rpow_add hX0]; ring_nf
    have hneg : X ^ (-(η / 2)) * X ^ (η / 2) = 1 := by rw [← Real.rpow_add hX0]; simp
    have hp : 0 < X ^ (η / 2) := by positivity
    have hmono : X ^ (-(η / 2)) ≤ X ^ (-(θY / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    rw [div_le_iff₀ hRpos]
    calc (pc.base.G hh : ℝ) ≤ X ^ (η / 2) := hG
      _ = 2 * X ^ (-(η / 2)) * (X ^ η / 2) := by
          rw [← hsq]; field_simp; nlinarith [hneg]
      _ ≤ 2 * X ^ (-(θY / 2)) * (pc.base.R hh : ℝ) := by gcongr
  have HC' := fun hh : Fin pc.base.H => HC ν hνc K hK hh l m hl1 hl2 hm hmY
  choose Λ hΛ1 hΛ2 using HC'
  obtain ⟨hh, hmove⟩ := claimP_eq9_move pc hG1 hR1 s hs l n v i ω hω m Λ
    (fun hh k1 k2 x M uu lb p c => hΛ1 hh k1 k2 x M uu lb p c)
  have hpow : ∀ e, min θc (θY / 2) ≤ e → X ^ (-e) ≤ X ^ (-min θc (θY / 2)) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have a1 := mul_le_mul_of_nonneg_left (hpow θc (min_le_left _ _)) hCc
  have a3 := mul_le_mul_of_nonneg_left (hpow (θY / 2) (min_le_right _ _))
    (by positivity : (0 : ℝ) ≤ 4 * (1 + Cm))
  have hM0 : 0 ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
      pc.jw x M k1 k2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => hjw0 _ _ _ _
  have herr : 2 * ((pc.base.G hh : ℝ) / pc.base.R hh) * ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
      ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 ≤ 4 * (1 + Cm) * X ^ (-(θY / 2)) := by
    have := h6 hh
    have hGR : 0 ≤ (pc.base.G hh : ℝ) / pc.base.R hh := by positivity
    calc _ ≤ 2 * (2 * X ^ (-(θY / 2))) * (1 + Cm) := by gcongr
      _ = _ := by ring
  have hmain := le_trans hmove (add_le_add (hΛ2 hh) herr)
  change claimP_eq9_hsum pc s l n v i ω m ≤ (Cc + 4 * (1 + Cm)) * X ^ (-min θc (θY / 2))
  have hmain' : claimP_eq9_hsum pc s l n v i ω m ≤
      Cc * X ^ (-θc) + 4 * (1 + Cm) * X ^ (-(θY / 2)) := hmain
  nlinarith

set_option maxHeartbeats 2000000 in
/-- **PROVED**: the mixed test at `ω ≠ 0` (`claimP_eq9_bnd_T3path`), uniform form. -/
theorem eq9_bndF5PU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : 3 ≤ d) (u : ℝ) (hu : 0 < u) :
    Eq9BndPU b d u claimP_eq9_F5 := by
  refine pregimeU_mono (pregimeU_and (eq9_mixed_harmPU b hb d hd0 u hu)
    (pregimeU_and (massPU_holds b hb d hd0 u hu) (lGrowthPU_holds b hb d hd0 u hu))) ?_
  rintro pp ⟨⟨θh, hθh, ℓ1, hℓ1, hharm⟩, ⟨cm, hcm, hms⟩, hLg⟩
  obtain ⟨θY, hθY, HY'⟩ := hLg 1 one_pos
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb (0.249 * θY) (by positivity) 16
  refine ⟨min θh (0.001 * θY), lt_min hθh (by positivity), ℓ1, hℓ1, fun ℓ hℓ hℓ' Nmax => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, νh, HC⟩ := hharm ℓ hℓ hℓ' Nmax P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cm, hCm, νm, Hm⟩ := hms P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νY, HY⟩ := HY' P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  have hd : 3 ≤ P.natDegree := hd0
  refine ⟨4 * (1 + Cm) + 4 * C, by positivity, max (max νh νm) (max νY (max n2 1)),
    fun ν hν K hK N hN s hs l n hl1 hl2 hn1 hn2 v hv i ω => ?_⟩
  have hνh : νh ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνm : νm ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνY : νY ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hn2' : n2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hν
  have hν1 : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hν
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1' : (1 : ℝ) < X := one_lt_pow₀ hb1 (by omega)
  have hX1 : (1 : ℝ) ≤ X := hX1'.le
  have hX0 : (0 : ℝ) < X := by linarith
  have hRHS0 : 0 ≤ (4 * (1 + Cm) + 4 * C) * X ^ (-min θh (0.001 * θY)) := by positivity
  by_cases hω : ω = fun _ => false
  · exact (claimP_eq9_smass_true pc s _ fun _ _ _ _ _ _ _ => Or.inl hω).trans hRHS0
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
  have hδ : claimP_eq9_Yq pc ≤ 1 / (8 * ((Hn : ℝ) + 1)) := by
    have h16 : (16 : ℝ) ≤ (pc.base.Y : ℝ) ^ (0.249 : ℝ) := by
      have := H2 ν hn2'
      calc (16 : ℝ) ≤ X ^ (0.249 * θY) := this
        _ = (X ^ θY) ^ (0.249 : ℝ) := by rw [← Real.rpow_mul hX0.le]; ring_nf
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hY (by norm_num)
    have hH1 : (Hn : ℝ) + 1 ≤ 2 * (pc.base.Y : ℝ) ^ (0.001 : ℝ) := by linarith
    have hsplit : (pc.base.Y : ℝ) ^ (0.25 : ℝ) =
        (pc.base.Y : ℝ) ^ (0.249 : ℝ) * (pc.base.Y : ℝ) ^ (0.001 : ℝ) := by
      rw [← Real.rpow_add hY0]; norm_num
    have hq : claimP_eq9_Yq pc = ((pc.base.Y : ℝ) ^ (0.25 : ℝ))⁻¹ := by
      unfold claimP_eq9_Yq; rw [Real.rpow_neg hY0.le]; norm_num
    rw [hq, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul,
      hsplit]
    have hp : 0 < (pc.base.Y : ℝ) ^ (0.001 : ℝ) := by positivity
    nlinarith
  set θs : ℕ → ℕ → ℤ → ℕ → (Fin pc.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℝ :=
    fun k1 k2 x M u t t' => claimP_eq9_mphase pc s x M k1 k2 u t t' l n v i ω with hθs
  have h1 := claimP_eq9_smass_anti pc s
    (fun k1 k2 x M u t t' => claimP_eq9_Yq pc ≤ dist1 (θs k1 k2 x M u t t'))
    (fun k1 k2 x M u t t' => (ω = fun _ => false) ∨ claimP_eq9_T3 pc s x M k1 k2 u t t' l n v i ω)
    (fun k1 k2 x M u t t' h => Or.inr (Or.inr h))
  set PS := pc.kbox ×ˢ (pc.kbox ×ˢ (pc.xret ×ˢ (pc.base.Mset ×ˢ (pc.base.ubox ×ˢ
      (pc.tbox s ×ˢ pc.tbox s))))) with hPS
  set wp : ℕ × ℕ × ℕ × ℕ × (Fin pc.base.H → ℕ) × (Fin N → ℕ) × (Fin N → ℕ) → ℝ :=
    fun p => pc.lawW s p.2.2.1 p.2.2.2.1 p.1 p.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2
    with hwp
  set θp : ℕ × ℕ × ℕ × ℕ × (Fin pc.base.H → ℕ) × (Fin N → ℕ) × (Fin N → ℕ) → ℝ :=
    fun p => θs p.1 p.2.1 (p.2.2.1 : ℤ) p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2
    with hθp
  have h2 : claimP_eq9_smass pc s
      (fun k1 k2 x M u t t' => claimP_eq9_Yq pc ≤ dist1 (θs k1 k2 x M u t t')) ≤
      ∑ p ∈ PS, (if claimP_eq9_Yq pc < dist1 (θp p) then 0 else wp p) := by
    rw [hPS, claimP_eq9_flat pc s (fun k1 k2 x M u t t' =>
      if claimP_eq9_Yq pc < dist1 (θs k1 k2 (x : ℤ) M u t t') then 0
      else pc.lawW s x M k1 k2 u t t')]
    unfold claimP_eq9_smass
    refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ =>
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => Finset.sum_le_sum fun u _ =>
      Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ => ?_
    have hw := pc.lawW_nonneg s (x : ℤ) M k1 k2 u t t'
    by_cases ha : claimP_eq9_Yq pc ≤ dist1 (θs k1 k2 (x : ℤ) M u t t')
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
    unfold claimP_eq9_hsum
    rw [hPS, claimP_eq9_flat pc s (fun k1 k2 x M u t t' =>
      ((pc.lawW s x M k1 k2 u t t' : ℝ) : ℂ) *
        DigitSums.ErdosTuran.e (m * θs k1 k2 (x : ℤ) M u t t'))]
    simp only [H4.pac_e_eq, hθs]
    rfl
  have hfej := claim_eq9_fejer PS wp (fun p => pc.lawW_nonneg s _ _ _ _ _ _ _) θp Hn
    (claimP_eq9_Yq pc) hδ (C * X ^ (-θh)) (by positivity) hε
  have hW : ∑ p ∈ PS, wp p ≤ 1 + Cm := by
    have e : ∑ p ∈ PS, wp p = pc.lawMass s := by
      rw [hPS, claimP_eq9_flat pc s (fun k1 k2 x M u t t' => pc.lawW s x M k1 k2 u t t')]; rfl
    rw [e]
    refine (claimP_eq9_lawMass_le pc s hs).trans ?_
    have hjw0 : ∀ (x : ℤ) M k1 k2, 0 ≤ pc.jw x M k1 k2 := fun x M k1 k2 => pc.jw_nonneg x M k1 k2
    have hm1 : |∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 - 1| ≤ Cm * X ^ (-cm) := (Hm ν hνm K hK).1
    have hsub : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
        pc.jw x M k1 k2 ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 := by
      refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
        Finset.sum_nonneg fun M _ => hjw0 _ _ _ _
      intro x hx
      have : 2 * pc.b * pc.Xn ≤ pc.xN := by unfold PCtx.xN; nlinarith
      simp only [PCtx.xret, Finset.mem_Ico, Finset.mem_range] at hx ⊢
      omega
    have hXc : X ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have := le_abs_self (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 - 1)
    have : Cm * X ^ (-cm) ≤ Cm := mul_le_of_le_one_right hCm hXc
    linarith
  have hHX : X ^ (0.001 * θY) ≤ (Hn : ℝ) + 1 := by
    calc X ^ (0.001 * θY) = (X ^ θY) ^ (0.001 : ℝ) := by rw [← Real.rpow_mul hX0.le]; ring_nf
      _ ≤ (pc.base.Y : ℝ) ^ (0.001 : ℝ) := Real.rpow_le_rpow (by positivity) hY (by norm_num)
      _ ≤ _ := hHlt.le
  have hW0 : 0 ≤ ∑ p ∈ PS, wp p := Finset.sum_nonneg fun p _ => pc.lawW_nonneg s _ _ _ _ _ _ _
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
  change claimP_eq9_F5 pc ℓ N s l n v i ω ≤ (4 * (1 + Cm) + 4 * C) * X ^ (-min θh (0.001 * θY))
  refine le_trans h1 (le_trans h2 (le_trans hfej ?_))
  nlinarith


/-- **PROVED**: `Eq9PU` (the uniform pair eq9 claim, `d ≥ 3`): `ℓ0` and the saving before `P`. -/
theorem eq9PU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : 3 ≤ d) (u : ℝ) (hu : 0 < u) :
    Eq9PU b d u :=
  eq9PU_of_F5 b hb d hd0 u hu (eq9_bndF5PU b hb d hd0 u hu)

/-- **G2 pairs** (`d ≥ 3`): the uniform pair estimate from the two remaining block-deletion nodes
`BDeletePU`, `BDensityPU` (the eq9 node is closed by `eq9PU_holds`). -/
theorem pairEst_deg3_uniform_of_blockDel2 (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (u : ℝ) (hu : 0 < u) (D : ℕ)
    (hA : BDeletePU b d γ D u) (hDn : BDensityPU b d D u) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
      PairEstC b P γ u D c :=
  pairEst_deg3_uniform_of_open3 b hb d hd γ hγ u hu D (eq9PU_holds b hb d hd u hu) hA hDn

end

end H4.IntPU

#print axioms H4.IntPU.eq9_movedPU
#print axioms H4.IntPU.eq9_mixed_harmPU
#print axioms H4.IntPU.eq9_bndF5PU
#print axioms H4.IntPU.eq9PU_holds
#print axioms H4.IntPU.pairEst_deg3_uniform_of_blockDel2
