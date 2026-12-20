import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_StabMain

/-!
# App. G, pairs (`d ≥ 3`): `StabilityMCPP` from `Eq4MCPP` (INT §5 for the `S⁺` pair weight)

* **`stabilityMCPP_of_eq4 : Eq4MCPP → StabilityMCPP`** (PROVED): port of the public
  `stabilityPU_holds` over `PRegimeUP` (`SepOK⁺` as input), with `stPP_main` in place of
  `claimP_stability_main`, the mass half from `margMCPP_of_eq4`, offsets `|ρ| ≤ X^η`,
  `η = min(η₄, η_m, 1)`;
* **`mcPair_of_open4`**: `Eq4MCPP`, `HighMCPP`, `Eq9MCPP`, `BlockDelMCPP` → `MCPair`
  (`mcPair_of_open3` with `StabilityMCPP` discharged).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU

noncomputable section

set_option maxHeartbeats 4000000 in
/-- **PROVED**: `StabilityMCPP` from `Eq4MCPP` (the `stabilityPU_holds` proof for the `S⁺` pair
weight; saving `min(9Δ, 0.05, c_m)` and offset exponent `min(η₄, η_m, 1)` before `P`; `k ≥ ⌈1/c₀⌉+1`
with `c₀` the `SepOK⁺` constant, an input of `PRegimeUP`). -/
theorem stabilityMCPP_of_eq4 (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : 3 ≤ d) (q : ℕ) (u : ℝ)
    (hu : 0 < u) (h4 : Eq4MCPP b d q u) : StabilityMCPP b d q u := by
  have hMg := margMCPP_of_eq4 b hb d q u hu h4
  intro m E hE a0 c0 l' ha hc0
  obtain ⟨k1, hk1⟩ := pregimeUP_and h4 hMg m E hE a0 c0 l' ha hc0
  refine ⟨max k1 (⌈1 / c0⌉₊ + 1), fun k hk hl => ?_⟩
  obtain ⟨e1, he1, H1⟩ := hk1 k (le_trans (le_max_left _ _) hk) hl
  refine ⟨e1, he1, fun η1 hη hη' => ?_⟩
  obtain ⟨x1, hx1, G1⟩ := H1 η1 hη hη'
  refine ⟨x1, hx1, fun χ hχ hχ' => ?_⟩
  obtain ⟨⟨c1, hc1, η4, hη4, F1⟩, ⟨cm, hcm, ηm, hηm, F2⟩⟩ := G1 χ hχ hχ'
  have hk : ⌈1 / c0⌉₊ + 1 ≤ k := le_trans (le_max_right _ _) hk
  have hΔpos : 0 < 9 * (2 * lam d / (m : ℝ) ^ k) := by
    have hl0 := claim_stability_lam_pos d (by omega)
    have hm0 : (0 : ℝ) < m := by
      have := claim_stability_m_ge d m E (by omega) hE; exact_mod_cast (by omega : 0 < m)
    positivity
  refine ⟨min (min (9 * (2 * lam d / (m : ℝ) ^ k)) 0.05) cm,
    lt_min (lt_min hΔpos (by norm_num)) hcm, min (min η4 ηm) 1,
    lt_min (lt_min hη4 hηm) one_pos, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  have hd : 3 ≤ P.natDegree := hd0
  dsimp only [pwithCP] at hbands ⊢
  obtain ⟨C1, hC1, ν01, hE4⟩ := F1 P rfl hlead CP hCP ν1 bands hbands
  obtain ⟨Cm, hCm, ν02, hMs⟩ := F2 P rfl hlead CP hCP ν1 bands hbands
  set pp : PPrm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpp
  set d := P.natDegree with hdd
  have hd1 : 1 ≤ d := by omega
  have hm2 : 2 ≤ m := claim_stability_m_ge d m E hd1 hE
  have hm1 : 1 ≤ m := by omega
  have hEm : ∀ x ∈ E, x < m := hE.2.1
  have hlam : 0 < lam d := claim_stability_lam_pos d hd1
  have hmk1 : (1 : ℝ) ≤ (m : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hm1)
  set Δ : ℝ := 2 * lam d / (m : ℝ) ^ k with hΔdef
  have hΔ : 0 < Δ := by rw [hΔdef]; positivity
  have hΔle : Δ ≤ 2 * lam d := by rw [hΔdef]; exact div_le_self (by positivity) hmk1
  have hΔc : 20 * (d : ℝ) * Δ ≤ c0 := by
    have hk' : ⌈1 / c0⌉₊ + 1 ≤ k := hk
    have hkc : 1 / c0 < k := by
      have h1 := Nat.le_ceil (1 / c0)
      have h2 : ((⌈1 / c0⌉₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk'
      push_cast at h2; linarith
    have hmk : (k : ℝ) ≤ (m : ℝ) ^ k := by
      have : k < 2 ^ k := Nat.lt_two_pow_self
      have : 2 ^ k ≤ m ^ k := Nat.pow_le_pow_left hm2 k
      exact_mod_cast (by omega : k ≤ m ^ k)
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    have e : 20 * (d : ℝ) * Δ = 0.04 / (m : ℝ) ^ k := by
      rw [hΔdef]; unfold lam; field_simp; ring
    rw [e, div_le_iff₀ (by linarith)]
    have : 1 < c0 * k := by rwa [div_lt_iff₀' hc0] at hkc
    nlinarith
  set Hn : ℕ := ⌊4 * (3 * (d : ℝ) + 1 + CP) / Δ⌋₊ with hHndef
  set Kl := claimP_stability_Kl P (6 * b) with hKldef
  have hKl0 : 0 ≤ Kl := claimP_stability_Kl_nonneg P _ (by positivity)
  set Cst : ℝ := 2 ^ (2 * d) * (2 + 2 ^ d * Kl) with hCst
  set Nc : ℕ := (d + 1) ^ 3 * (Hn + 1) ^ d with hNc
  set T1 : ℝ := 2 * (8 ^ (Nc * 2) * (((Nc * 2 : ℕ) : ℝ) * (((Hn : ℝ) + 1) * (d * Cst)))) with hT1
  have hT10 : 0 ≤ T1 := by positivity
  obtain ⟨νa, hνa⟩ := claim_stability_eventually b hb (9 * Δ) (by positivity) (((Hn : ℝ) + 1) * (d * Cst))
  obtain ⟨νb, hνb⟩ := claim_stability_eventually b hb 0.05 (by norm_num) (2 * ((Hn : ℝ) + 1))
  obtain ⟨νc, hνcdef⟩ : ∃ n : ℕ, n = ⌈((d : ℝ) + 1) / c0⌉₊ + 1 := ⟨_, rfl⟩
  refine ⟨T1 * (1 + Real.sqrt C1) + 2 * ((Hn : ℝ) + 2) + Cm * 2, by positivity,
    max (max (max ν1 ν01) (max ν02 1)) (max (max νa νb) νc), fun ν hν K hK ρ hρ => ?_⟩
  have hν1' : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hν)
  have hν01 : ν01 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hν)
  have hν02 : ν02 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hν)
  have hνone : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hν)
  have hνa' : νa ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hν)
  have hνb' : νb ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hν)
  have hνc' : νc ≤ ν := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hν)
  set pc : PCtx := ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ with hpc
  intro uu y hu' hy'
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  obtain ⟨ht0, ht2⟩ := tv_bounds hb hνone hK1 hK.2
  have hB : BandsOKP pc.P pc.pr pc.ν pc.t pc.bd := hbands ν hν1' K hK
  obtain ⟨ha1, ha2, hS⟩ := ha (tv b ν K) ht0 ht2
  set X := (b : ℝ) ^ ν with hX
  have hXr : pc.Xr = X := rfl
  have hX1 : 1 ≤ X := claim_stability_Xr_ge pc.base hb
  have hX0 : 0 < X := by linarith
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hXne : X ≠ 1 := by
    rw [hX]; exact ne_of_gt (one_lt_pow₀ hb1 (by omega))
  have hKX : (pc.K : ℝ) = pc.Xr ^ pc.t := by
    change (K : ℝ) = X ^ (Real.logb X K)
    rw [Real.rpow_logb hX0 hXne (by exact_mod_cast hK1)]
  have hΔeq : pc.base.Δ = Δ := rfl
  -- H ≤ Hn
  have hHn : pc.H ≤ Hn := by
    have h1 := claimP_stability_H_bound pc.P pc.pr pc.ν pc.t pc.bd hB
    have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hνone
    change ((bands ν K).H : ℝ) * (Δ * ν / 4) ≤ (topP d ν (tv b ν K) CP : ℝ) at h1
    have htop : (topP d ν (tv b ν K) CP : ℝ) ≤ (3 * (d : ℝ) + 1 + CP) * ν := by
      unfold topP
      push_cast
      have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (d : ℝ) * (1 + tv b ν K) * ν by positivity)
      have : (d : ℝ) * (1 + tv b ν K) * ν ≤ 3 * d * ν := by
        have : (0 : ℝ) ≤ d * ν := by positivity
        nlinarith
      have hCP0 : (0 : ℝ) ≤ CP := by positivity
      nlinarith
    apply Nat.le_floor
    rw [le_div_iff₀ hΔ]
    have : ((bands ν K).H : ℝ) * Δ / 4 * ν ≤ (3 * (d : ℝ) + 1 + CP) * ν := by nlinarith
    have := le_of_mul_le_mul_right this (by linarith)
    change ((bands ν K).H : ℝ) * Δ ≤ 4 * (3 * (d : ℝ) + 1 + CP)
    linarith
  have hνc0 : ((d : ℝ) + 1) < c0 * ν := by
    have h1 : ((d : ℝ) + 1) / c0 < ν := by
      have h1 := Nat.le_ceil (((d : ℝ) + 1) / c0)
      have h2 : ((⌈((d : ℝ) + 1) / c0⌉₊ + 1 : ℕ) : ℝ) ≤ ν := by rw [← hνcdef]; exact_mod_cast hνc'
      push_cast at h2; linarith
    rwa [div_lt_iff₀ hc0, mul_comm] at h1
  have hsmall : ((Hn : ℝ) + 1) * (pc.d * (2 ^ (2 * pc.d) * (2 + 2 ^ pc.d *
      claimP_stability_Kl pc.P (6 * pc.b))) * pc.Xr ^ (-(9 * pc.base.Δ))) ≤ 1 := by
    have h1 := hνa ν hνa'
    change ((Hn : ℝ) + 1) * (d * Cst * X ^ (-(9 * Δ))) ≤ 1
    rw [Real.rpow_neg hX0.le]
    have hpos : 0 < X ^ (9 * Δ) := Real.rpow_pos_of_pos hX0 _
    rw [← mul_assoc, ← mul_assoc, mul_inv_le_iff₀ hpos, one_mul]
    linarith
  have hSX : 2 * ((Hn : ℝ) + 1) * pc.Xr ^ (0.95 : ℝ) ≤ pc.Xr := by
    have h1 := hνb ν hνb'
    rw [hXr]
    calc 2 * ((Hn : ℝ) + 1) * X ^ (0.95 : ℝ) ≤ X ^ (0.05 : ℝ) * X ^ (0.95 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = X := by rw [← Real.rpow_add hX0, show (0.05 : ℝ) + 0.95 = 1 by norm_num, Real.rpow_one]
  have hρ4 : FamOKP b ν η4 ρ :=
    famOKP_mono (by omega) (le_trans (min_le_left _ _) (min_le_left _ _)) hρ
  have hρm : FamOKP b ν ηm ρ :=
    famOKP_mono (by omega) (le_trans (min_le_left _ _) (min_le_right _ _)) hρ
  obtain ⟨h4all, hZ4, hZ1⟩ := hE4 ν hν01 K hK ρ hρ4
  have h4w := h4all 4 (by simp)
  have hmass := (hMs ν hν02 K hK ρ hρm).2
  have hρX : |((ρ (lab0 q) : ℤ) : ℝ)| ≤ pc.Xr := by
    have h1 := hρ.2 (lab0 q)
    rw [Int.cast_abs] at h1
    refine h1.trans ?_
    rw [hXr]
    calc X ^ (min (min η4 ηm) 1) ≤ X ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (min_le_right _ _)
      _ = X := Real.rpow_one X
  have hmain := stPP_main pc ρ hb hd hB ht0 hK1 hKX c0 l' hS hl ha1 ha2 hEm hρX hm1 hΔ hΔle hΔc
    Hn hHn hνone hνc0 hsmall hSX _ h4w hZ4 hZ1 _ hmass uu y hu' hy'
  refine hmain.trans ?_
  set c2 := min (min (9 * Δ) 0.05) cm
  have hc2a : c2 ≤ 9 * Δ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hc2b : c2 ≤ 0.05 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hc2c : c2 ≤ cm := min_le_right _ _
  have hXa : X ^ (-(9 * Δ)) ≤ X ^ (-c2) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hXb : X ^ (-(0.05 : ℝ)) ≤ X ^ (-c2) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hXc : X ^ (-cm) ≤ X ^ (-c2) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hXc1 : X ^ (-c1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
  have hsq : Real.sqrt (C1 * X ^ (-c1)) ≤ Real.sqrt C1 :=
    Real.sqrt_le_sqrt (by nlinarith [Real.rpow_nonneg hX0.le (-c1)])
  have hX95 : X ^ (0.95 : ℝ) = X ^ (-(0.05 : ℝ)) * X := by
    rw [← Real.rpow_add_one hX0.ne']; norm_num
  have hX95' : 1 ≤ X ^ (0.95 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
  change 2 * (8 ^ (Nc * 2) * (((Nc * 2 : ℕ) : ℝ) * (((Hn : ℝ) + 1) * (d * Cst * X ^ (-(9 * Δ)))))) *
      (1 + Real.sqrt (C1 * X ^ (-c1))) + 2 * ((2 * (2 * ((Hn : ℝ) + 1) * X ^ (0.95 : ℝ)) + 2) / (4 * X)
        + Cm * X ^ (-cm)) ≤ (T1 * (1 + Real.sqrt C1) + 2 * ((Hn : ℝ) + 2) + Cm * 2) * X ^ (-c2)
  have e1 : 2 * (8 ^ (Nc * 2) * (((Nc * 2 : ℕ) : ℝ) * (((Hn : ℝ) + 1) * (d * Cst * X ^ (-(9 * Δ))))))
      = T1 * X ^ (-(9 * Δ)) := by rw [hT1]; ring
  rw [e1]
  have hsq0 := Real.sqrt_nonneg (C1 * X ^ (-c1))
  have hp1 : T1 * X ^ (-(9 * Δ)) * (1 + Real.sqrt (C1 * X ^ (-c1))) ≤ T1 * X ^ (-c2) * (1 + Real.sqrt C1) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hXa hT10) (by linarith) (by positivity) (by positivity)
  have hp2 : (2 * (2 * ((Hn : ℝ) + 1) * X ^ (0.95 : ℝ)) + 2) / (4 * X) ≤ ((Hn : ℝ) + 2) * X ^ (-c2) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : ((Hn : ℝ) + 2) * X ^ (-(0.05 : ℝ)) * (4 * X) = 4 * ((Hn : ℝ) + 2) * X ^ (0.95 : ℝ) := by
      rw [hX95]; ring
    have h2 : ((Hn : ℝ) + 2) * X ^ (-(0.05 : ℝ)) * (4 * X) ≤ ((Hn : ℝ) + 2) * X ^ (-c2) * (4 * X) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXb (by positivity)) (by positivity)
    nlinarith
  have hp3 : Cm * X ^ (-cm) ≤ Cm * X ^ (-c2) := mul_le_mul_of_nonneg_left hXc hCm
  nlinarith


/-- **`MCPair` for `d ≥ 3`, current state** (PROVED): from `Eq4MCPP`, `HighMCPP`, `Eq9MCPP`,
`BlockDelMCPP` (`StabilityMCPP` now a theorem of `Eq4MCPP`). -/
theorem mcPair_of_open4 (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ) (u : ℝ) (hu : 0 < u)
    (h4 : Eq4MCPP b d q u) (hH : HighMCPP b d γ 0 q u)
    (h9 : Eq9MCPP b d q u) (hbd : BlockDelMCPP b hb d γ 0 q u) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MCPair b P γ q u c η :=
  mcPair_of_open3 b hb d hd γ hγ q u hu h4 (stabilityMCPP_of_eq4 b hb d hd q u hu h4) hH h9 hbd

end

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.stabilityMCPP_of_eq4
#print axioms H4P.HL.UR.DC.IntMCPD.mcPair_of_open4
