import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_ModeMain

/-!
# App. G, pairs (`d ≥ 3`): `ModeMCPP` and `Eq4MCPP` PROVED (Duet seat, 20 Dec)

* PROVED **`modeMCPP_holds : ModeMCPP b d q u`** (port of `claimP_eq4_mode`): `κ' = min(κ, μ, u)/(4K)`
  with `K` from `inverse_box 5 (3d) 2` (fixed before `P`), offset exponent `η = 1`
  (`|ρ₀| ≤ X ≤ 2 xN`, the shifted `y`-window is admissible for the inverse box);
* PROVED **`eq4MCPP_holds`** (`eq4MCPP_of_mode` + `modeMCPP_holds`) and
  **`mcPair_of_open4_holds`**: `StabilityMCPP`, `HighMCPP`, `Eq9MCPP`, `BlockDelMCPP` → `MCPair`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU

noncomputable section

set_option maxHeartbeats 4000000 in
/-- **`ModeMCPP` PROVED** (the `S⁺` pair mode bound; port of `claimP_eq4_mode`). -/
theorem modeMCPP_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : 3 ≤ d) (q : ℕ) (u : ℝ)
    (hu : 0 < u) : ModeMCPP b d q u := by
  intro κ hκ
  obtain ⟨C0, Kx, hC0, hKx, IB⟩ := inverse_box 5 (3 * d) 2 (by norm_num)
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd0
  have hμ : 0 < mu d := by unfold mu lam; split_ifs <;> positivity
  refine ⟨min (min κ (mu d)) u / 4 / Kx, by positivity, 1, one_pos, ?_⟩
  intro P hPd hlead pp bands A ν1 hyp
  subst hPd
  have hd : 3 ≤ P.natDegree := hd0
  set m4 : ℝ := min (min κ (mu P.natDegree)) u / 4 with hm4
  have hm40 : 0 < m4 := by positivity
  have hlead' : (0 : ℝ) < (P.leadingCoeff : ℝ) := by exact_mod_cast hlead
  obtain ⟨νa, ha⟩ := claim_eq4_eventually_large b hb (m4 / Kx) 2 (by positivity)
  obtain ⟨νb, hb'⟩ := claim_eq4_eventually_large b hb (3 * mu P.natDegree / 4) (2 * C0 + 3)
    (by positivity)
  obtain ⟨νc, hc'⟩ := claim_eq4_eventually_large b hb (κ / 2)
    (2 * C0 * A * (2 ^ P.natDegree * (P.leadingCoeff : ℝ)) + 1) (by positivity)
  obtain ⟨νd, hd'⟩ := claim_eq4_eventually_large b hb (3 * κ / 4) (C0 * 2 ^ P.natDegree + 1)
    (by positivity)
  obtain ⟨νe, he'⟩ := claim_eq4_eventually_large b hb (3 * u / 4) C0 (by positivity)
  refine ⟨max (max ν1 (max νa 1)) (max (max νb νc) (max νd νe)), fun ν hν K hK ρ hρ => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνa : νa ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνone : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνb : νb ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hν
  have hνc : νc ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hν
  have hνd : νd ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνe : νe ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  obtain ⟨hcardA, hsep⟩ := hyp ν hν1 K hK
  intro n hn hnz n'
  let pc := claimP_eq4_pc b P pp bands ν K
  have hK1 : 1 ≤ pc.K := Kok_one_le hb hu hK
  have hX2 : (2 : ℝ) ≤ (b : ℝ) ^ ν := by
    have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
    calc (2 : ℝ) ≤ b := hb2
      _ = (b : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (b : ℝ) ^ ν := pow_le_pow_right₀ (by linarith) hνone
  have hKt : ((pc.K : ℝ)) = pc.Xr ^ pc.t := by
    show (K : ℝ) = ((b : ℝ) ^ ν) ^ (Real.logb ((b : ℝ) ^ ν) K)
    have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
    rw [Real.rpow_logb (by linarith) (by linarith) hK0]
  have hKu : pc.Xr ^ u ≤ pc.K := hK.1
  -- the offset stays within the inverse box: `|ρ₀| ≤ X ≤ 2 xN`
  have hρ0 : |((ρ (lab0 q) : ℤ) : ℝ)| ≤ 2 * (pc.xN : ℝ) := by
    have h1 := hρ.2 (lab0 q)
    rw [Real.rpow_one, Int.cast_abs] at h1
    have hxN : (pc.xN : ℝ) = 4 * (b : ℝ) * (b : ℝ) ^ ν := by
      show ((4 * b * b ^ ν : ℕ) : ℝ) = _
      push_cast; ring
    rw [hxN]
    have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith
  exact PPE.mode_pc pc ρ hb hd hlead hK1 hKt κ hκ u hu hKu C0 Kx hC0 hKx IB A hcardA hsep hρ0
    (ha ν hνa) (hb' ν hνb) (hc' ν hνc) (hd' ν hνd) (he' ν hνe) n hn hnz n'

/-- **PROVED**: the `S⁺` pair variance bound `Eq4MCPP` (`d ≥ 3`). -/
theorem eq4MCPP_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : 3 ≤ d) (q : ℕ) (u : ℝ)
    (hu : 0 < u) : Eq4MCPP b d q u :=
  eq4MCPP_of_mode b hb d hd0 q u hu (modeMCPP_holds b hb d hd0 q u hu)

/-- **`MCPair` for `d ≥ 3`, with (4) closed** (PROVED): from `StabilityMCPP`, `HighMCPP`,
`Eq9MCPP`, `BlockDelMCPP`. -/
theorem mcPair_of_open4_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ) (u : ℝ) (hu : 0 < u)
    (hSt : StabilityMCPP b d q u) (hH : HighMCPP b d γ 0 q u)
    (h9 : Eq9MCPP b d q u) (hbd : BlockDelMCPP b hb d γ 0 q u) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MCPair b P γ q u c η :=
  mcPair_of_open4_mode b hb d hd γ hγ q u hu (modeMCPP_holds b hb d hd q u hu) hSt hH h9 hbd

end

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.modeMCPP_holds
#print axioms H4P.HL.UR.DC.IntMCPD.eq4MCPP_holds
#print axioms H4P.HL.UR.DC.IntMCPD.mcPair_of_open4_holds
