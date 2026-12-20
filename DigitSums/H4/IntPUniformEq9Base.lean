import Mathlib
import DigitSums.H4.IntPUniformEq9Count
import DigitSums.H4.IntPUniformStab

/-!
# G2 pairs, eq9 (thread peq9): transfer, base estimate and the distinguished-corner tests

Ports of `claimP_eq9_transfer` (saving `min c₂ c_m` from `StabilityPU`, `MassPU`),
`claimP_eq9_base` (`min θ c`, `θ` from `eq9_countPU`) and `claimP_eq9_easy` (`θ` of the base,
`ℓ1 = 10⁻⁵`), with the savings before `P`.  Conclusions: the per-test bounds
`eq9_bndF2PU`, `eq9_bndF3PU`, `eq9_bndF4PU` (tests `T2`, `T3same`, `T3lab`) and `eq9_bndF1zPU`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPU

open H4.Int H4.IntP

noncomputable section

/-- `claimP_eq9_basic3`, uniform form. -/
theorem eq9_basic3PU (d : ℕ) (hd : 3 ≤ d) :
    PRegimeU d (fun pp => 0 < pp.η1 ∧ pp.η1 ≤ 2 * lam d / (pp.m : ℝ) ^ pp.k / 10 ∧
      pp.η1 ≤ 1 / 1000 ∧ 0 < pp.χ ∧ pp.χ ≤ 1) := by
  intro m E hE a0 c0 l' ha hc0
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨0, fun k _ _ => ⟨min (2 * lam d / (m : ℝ) ^ k / 10) (1 / 1000), ?_,
    fun η1 h1 h2 => ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h2.le.trans (min_le_left _ _),
      h2.le.trans (min_le_right _ _), h3, h4.le⟩⟩⟩⟩
  refine lt_min ?_ (by norm_num)
  unfold lam
  have : (0 : ℝ) < (m : ℝ) ^ k := by positivity
  positivity

/-- `claimP_eq9_transfer`, uniform form: the saving `min c₂ c_m` before `P`. -/
theorem eq9_transferPU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : 3 ≤ d) (u : ℝ) (hu : 0 < u) :
    PRegimeU d (fun pp => ∃ c : ℝ, 0 < c ∧ ForPPU b d u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ∀ F : ℕ → ℕ → ℤ → Prop,
        claimP_eq9_tmass (pcs ν K) F ≤ (∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox,
          (((Finset.range (pcs ν K).xN).filter (fun x : ℕ => ¬ F k1 k2 x)).card : ℝ)) /
          (((pcs ν K).xN : ℝ) * ((pcs ν K).K : ℝ) ^ 2) + C * (pcs ν K).Xr ^ (-c))) := by
  refine pregimeU_mono (pregimeU_and (eq9_basic3PU d hd0)
    (pregimeU_and (stabilityPU_holds b hb d hd0 u hu) (massPU_holds b hb d hd0 u hu))) ?_
  rintro pp ⟨⟨hη, hηΔ, -, hχ, hχ1⟩, ⟨c2, hc2, hst⟩, ⟨cm, hcm, hms⟩⟩
  refine ⟨min c2 cm, lt_min hc2 hcm, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C2, hC2, ν2, H2⟩ := hst P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cm, hCm, νm, Hm⟩ := hms P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  refine ⟨C2 + Cm, by positivity, max ν2 νm, fun ν hν K hK F => ?_⟩
  exact claimP_eq9_transfer_ct ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ hb hη hηΔ hχ hχ1
    c2 C2 cm Cm hC2 hCm (H2 ν (le_trans (le_max_left _ _) hν) K hK)
    (Hm ν (le_trans (le_max_right _ _) hν) K hK).2 F

/-- `claimP_eq9_base`, uniform form: `θ` before `P`. -/
theorem eq9_basePU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : 3 ≤ d) (u : ℝ) (hu : 0 < u) :
    PRegimeU d (fun pp => ∃ θ : ℝ, 0 < θ ∧ ForPPU b d u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ∀ (k k' : ℤ) (w : ℕ), (k ≠ 0 ∨ k' ≠ 0) →
        w ≤ (pcs ν K).base.A →
        (|(k : ℝ)| + |(k' : ℝ)|) * ((pcs ν K).base.Y : ℝ) ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w →
        claimP_eq9_bmass (pcs ν K) k k' w ≤ C * (pcs ν K).Xr ^ (-θ))) := by
  refine pregimeU_mono (pregimeU_and (eq9_transferPU b hb d hd0 u hu)
    (lGrowthPU_holds b hb d hd0 u hu)) ?_
  rintro pp ⟨⟨c, hc, htr⟩, hLg⟩
  obtain ⟨θY, hθY, HL'⟩ := hLg 1 one_pos
  obtain ⟨θ, hθ, Hk'⟩ := eq9_countPU b hb d hd0 u hu θY hθY
  refine ⟨min θ c, lt_min hθ hc, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, νt, Ht⟩ := htr P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HL' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Ck, hCk, νk, Hk⟩ := Hk' P hPd
  refine ⟨Ck + C, by positivity, max (max νt νL) (max νk 1),
    fun ν hν K hK k k' w hk hw hkw => ?_⟩
  have hνt : νt ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνk : νk ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν1 : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hX1 : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ hb1.le
  have hY : ((b : ℝ) ^ ν) ^ θY ≤ (pc.base.Y : ℝ) := by
    have h1 : ((b : ℝ) ^ ν) ^ θY ≤ (pc.L 1 : ℝ) := HL ν hνL K hK
    have h2 := claim_eq9_L_le_Y pc.base hb
    have h3 : 1 < ((b : ℝ) ^ ν) ^ θY := Real.one_lt_rpow (one_lt_pow₀ hb1 (by omega)) hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (pc.base.Y : ℝ) < ((b : ℝ) ^ ν) ^ θY := max_lt h3 hlt
    have : (pc.L 1 : ℝ) ≤ max 1 (pc.base.Y : ℝ) := h2
    linarith
  have hbw : (b : ℝ) ^ w ≤ ((b : ℝ) ^ ν) ^ (0.9 : ℝ) := by
    have hwA : w ≤ ⌊(0.9 : ℝ) * ν⌋₊ := hw
    calc (b : ℝ) ^ w ≤ (b : ℝ) ^ (⌊(0.9 : ℝ) * ν⌋₊) := pow_le_pow_right₀ hb1.le hwA
      _ = (b : ℝ) ^ ((⌊(0.9 : ℝ) * ν⌋₊ : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (b : ℝ) ^ ((0.9 : ℝ) * ν) :=
          Real.rpow_le_rpow_of_exponent_le hb1.le (Nat.floor_le (by positivity))
      _ = ((b : ℝ) ^ ν) ^ (0.9 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
  have h1 := Ht ν hνt K hK (fun k1 k2 z => claimP_eq9_Yq pc ≤
    dist1 (((k : ℝ) * claimP_eq9_a0 pc k1 k2 false z + (k' : ℝ) * claimP_eq9_a0 pc k1 k2 true z)
      / (pc.b : ℝ) ^ w))
  have h2 := Hk ν hνk K hK (pc.base.Y : ℝ) hY k k' w hk hbw hkw
  have h2' : (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
      (((Finset.range pc.xN).filter (fun x : ℕ => ¬ (claimP_eq9_Yq pc ≤
        dist1 (((k : ℝ) * claimP_eq9_a0 pc k1 k2 false x + (k' : ℝ) * claimP_eq9_a0 pc k1 k2 true x)
          / (pc.b : ℝ) ^ w)))).card : ℝ)) / ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)
      ≤ Ck * ((b : ℝ) ^ ν) ^ (-θ) := h2
  have hpow : ∀ e, min θ c ≤ e → ((b : ℝ) ^ ν) ^ (-e) ≤ ((b : ℝ) ^ ν) ^ (-min θ c) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have a1 := mul_le_mul_of_nonneg_left (hpow θ (min_le_left _ _)) hCk
  have a2 := mul_le_mul_of_nonneg_left (hpow c (min_le_right _ _)) hC
  have h1' : claimP_eq9_bmass pc k k' w ≤ _ := h1
  show claimP_eq9_bmass pc k k' w ≤ (Ck + C) * ((b : ℝ) ^ ν) ^ (-min θ c)
  have h1'' : claimP_eq9_bmass pc k k' w ≤ _ + C * ((b : ℝ) ^ ν) ^ (-c) := h1'
  nlinarith

/-- `claimP_eq9_easy`, uniform form (`θ` of the base, `ℓ1 = 10⁻⁵`, before `P`). -/
theorem eq9_easyPU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : 3 ≤ d) (u : ℝ) (hu : 0 < u) :
    Eq9BndPU b d u (fun pc ℓ N s l n v i ω => max (max (max (claimP_eq9_F1z pc ℓ N s l n v i ω)
      (claimP_eq9_F2 pc ℓ N s l n v i ω)) (claimP_eq9_F3 pc ℓ N s l n v i ω))
      (claimP_eq9_F4 pc ℓ N s l n v i ω)) := by
  refine pregimeU_mono (pregimeU_and (eq9_basic2PU d)
    (pregimeU_and (eq9_basePU b hb d hd0 u hu) (lGrowthPU_holds b hb d hd0 u hu))) ?_
  rintro pp ⟨⟨hη, hη', hχ, hχ1⟩, ⟨θ, hθ, hbase⟩, hLg⟩
  refine ⟨θ, hθ, 1 / 100000, by norm_num, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨θ', hθ', HL'⟩ := hLg ℓ hℓ
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, νb, HB⟩ := hbase P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HL' P hPd hlead CP hCP ν1 bands hbands
  refine ⟨C, hC, max (max νb νL) 100,
    fun ν hν K hK N hN s hs l n hl1 hl2 hn1 hn2 v hv i ω => ?_⟩
  have hνb : νb ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hν100 : 100 ≤ ν := le_trans (le_max_right _ _) hν
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hlexp : 1 ≤ pc.lexp ℓ := by
    by_contra h0
    have h0' : pc.lexp ℓ = 0 := by omega
    have hL := HL ν hνL K hK
    have hL1 : (pc.L ℓ : ℝ) = 1 := by
      show ((b ^ pc.lexp ℓ : ℕ) : ℝ) = 1
      rw [h0']; simp
    have hX : (1 : ℝ) < (b : ℝ) ^ ν := one_lt_pow₀ hb1 (by omega)
    have := Real.one_lt_rpow hX hθ'
    have hL' : ((b : ℝ) ^ ν) ^ θ' ≤ (pc.L ℓ : ℝ) := hL
    rw [hL1] at hL'
    linarith
  have hE0 : 0 ≤ C * pc.Xr ^ (-θ) := by
    have : (0 : ℝ) ≤ pc.Xr := by show (0 : ℝ) ≤ (b : ℝ) ^ ν; positivity
    positivity
  obtain ⟨e1, e2, e3, e4⟩ := claimP_eq9_easy_ct pc hb hη' hη hχ hχ1 ℓ hℓ hℓ'.le hlexp hν100 s hs
    l n hl1 hl2 hn1 hn2 v hv i ω _ hE0 (fun k k' w hk hw hkw => HB ν hνb K hK k k' w hk hw hkw)
  exact max_le (max_le (max_le e1 e2) e3) e4

/-- **PROVED**: the second test (`claimP_eq9_bnd_T2`), uniform form. -/
theorem eq9_bndF2PU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : 3 ≤ d) (u : ℝ) (hu : 0 < u) :
    Eq9BndPU b d u claimP_eq9_F2 :=
  eq9_bnd_monoPU b d u claimP_eq9_F2 _ (fun _ _ _ _ _ _ _ _ _ => (le_max_right _ _).trans
    ((le_max_left _ _).trans (le_max_left _ _))) (eq9_easyPU b hb d hd0 u hu)

/-- **PROVED**: the mixed test, label 1, corner 0 (`claimP_eq9_bnd_T3same`), uniform form. -/
theorem eq9_bndF3PU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : 3 ≤ d) (u : ℝ) (hu : 0 < u) :
    Eq9BndPU b d u claimP_eq9_F3 :=
  eq9_bnd_monoPU b d u claimP_eq9_F3 _ (fun _ _ _ _ _ _ _ _ _ => (le_max_right _ _).trans
    (le_max_left _ _)) (eq9_easyPU b hb d hd0 u hu)

/-- **PROVED**: the mixed test, label 2, corner 0 (`claimP_eq9_bnd_T3lab`), uniform form. -/
theorem eq9_bndF4PU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : 3 ≤ d) (u : ℝ) (hu : 0 < u) :
    Eq9BndPU b d u claimP_eq9_F4 :=
  eq9_bnd_monoPU b d u claimP_eq9_F4 _ (fun _ _ _ _ _ _ _ _ _ => le_max_right _ _)
    (eq9_easyPU b hb d hd0 u hu)

/-- **PROVED**: the first test at the distinguished corner, uniform form. -/
theorem eq9_bndF1zPU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : 3 ≤ d) (u : ℝ) (hu : 0 < u) :
    Eq9BndPU b d u claimP_eq9_F1z :=
  eq9_bnd_monoPU b d u claimP_eq9_F1z _ (fun _ _ _ _ _ _ _ _ _ => (le_max_left _ _).trans
    ((le_max_left _ _).trans (le_max_left _ _))) (eq9_easyPU b hb d hd0 u hu)

end

end H4.IntPU

#print axioms H4.IntPU.eq9_transferPU
#print axioms H4.IntPU.eq9_basePU
#print axioms H4.IntPU.eq9_easyPU
#print axioms H4.IntPU.eq9_bndF2PU
#print axioms H4.IntPU.eq9_bndF3PU
#print axioms H4.IntPU.eq9_bndF4PU
#print axioms H4.IntPU.eq9_bndF1zPU
