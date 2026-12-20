import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_Eq4Var

/-!
# App. G, pairs (`d ≥ 3`): `Eq4MCPP` from the `S⁺` pair mode bound (Duet seat, 20 Dec)

* OPEN `ModeMCPP` (closed `Prop`): the `S⁺` pair mode bound on the box `(k₁, k₂, x, M, M')`
  (`H4.IntPU.eq4_modePU` with `activePP`, grouping per `(r, j')`, phases at `x + ρ₀`); `κ'` and the
  offset exponent `η` are chosen after the separation `κ` and before `P`;
* PROVED **`eq4MCPP_of_mode : ModeMCPP → Eq4MCPP`** (the `eq4PU_holds` proof, through
  `PPE.coreP`, `countPP`, `sepDPP_holds`, `PPE.mass_le`, `PPE.ZPP_bounds`);
* PROVED **`mcPair_of_open4_mode`**: `ModeMCPP`, `StabilityMCPP`, `HighMCPP`, `Eq9MCPP`,
  `BlockDelMCPP` → `MCPair` (`d ≥ 3`).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU

noncomputable section

/-- **OPEN**: the `S⁺` pair mode bound (`eq4_modePU` for `activePP`). Given the separation `κ`,
a saving `κ'` and an offset exponent `η` are fixed before `P`; for every `P` of degree `d`
(lead `> 0`), every choice and band family with at most `A` active `S⁺` pair slots, all separated
by `κ`, every offset family with `|ρ| ≤ X^η`, and every pair mode `n` of the box `|n| ≤ X^{κ/4}`
that is not a zero mode for both labels, the `(k₁, k₂, x, M, M')` mean of `e(Φ_n − Φ_{n'})` is at
most `X^{-κ'}`. -/
def ModeMCPP (b d q : ℕ) (u : ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ κ' : ℝ, 0 < κ' ∧ ∃ η : ℝ, 0 < η ∧
    ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
      ∀ (pp : PPrm) (bands : ℕ → ℕ → Bands) (A ν1 : ℕ),
      (∀ ν, ν1 ≤ ν → ∀ K, Kok b u ν K →
        (PMC.activePP (claimP_eq4_pc b P pp bands ν K)).card ≤ A ∧
        SepDPP (claimP_eq4_pc b P pp bands ν K) κ) →
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ →
          PPE.ModeBdP (claimP_eq4_pc b P pp bands ν K) ρ
            ⌊(claimP_eq4_pc b P pp bands ν K).Xr ^ (κ / 4)⌋₊
            ((claimP_eq4_pc b P pp bands ν K).Xr ^ (-κ'))

set_option maxHeartbeats 8000000 in
/-- **PROVED** (conditional on `ModeMCPP`): `Eq4MCPP` (the `eq4PU_holds` proof with the `S⁺` pair
weight; saving `min κ' (c₀/8) / 2` before `P`, `k` after `c₀⁺`). -/
theorem eq4MCPP_of_mode (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : 3 ≤ d) (q : ℕ) (u : ℝ)
    (hu : 0 < u) (hmode : ModeMCPP b d q u) : Eq4MCPP b d q u := by
  intro m E hE a0 c0 l' ha hc0
  have ha12 : ∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam d ≤ a0 s ∧ a0 s ≤ 2 * lam d :=
    fun s h0 h2 => ⟨(ha s h0 h2).1, (ha s h0 h2).2.1⟩
  obtain ⟨κ', hκ', ηm, hηm, Hmode⟩ := hmode (c0 / 2) (by positivity)
  obtain ⟨Cρ, hCρ, Hcount⟩ := countPP b hb d hd0 u hu
  have hζ0 : 0 < c0 / 2 / 4 := by positivity
  set mn : ℝ := min κ' (c0 / 2 / 4) with hmn
  have hmn0 : 0 < mn := lt_min hκ' hζ0
  have hmn1 : mn ≤ κ' := min_le_left _ _
  have hmn2 : mn ≤ c0 / 2 / 4 := min_le_right _ _
  obtain ⟨k1, hk1⟩ := exists_pow_lt_of_lt_one (show 0 < mn / 16 / (Cρ + 1) by positivity)
    (show (1 / 10 : ℝ) < 1 by norm_num)
  refine ⟨max k1 1, fun k hk hl => ⟨1, one_pos, fun η1 _ _ => ⟨1, one_pos, fun χ _ _ => ?_⟩⟩⟩
  refine ⟨mn / 2, by positivity, ηm, hηm, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  have hd : 3 ≤ P.natDegree := hd0
  dsimp only [pwithCP] at hbands ⊢
  have hk1' : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hρk : Cρ * (1 / 10 : ℝ) ^ k ≤ mn / 16 := by
    have h1 : (1 / 10 : ℝ) ^ k ≤ (1 / 10) ^ k1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_trans (le_max_left _ _) hk)
    have h2 : (1 / 10 : ℝ) ^ k1 * (Cρ + 1) < mn / 16 := by
      rwa [lt_div_iff₀ (by positivity)] at hk1
    have h3 : (0 : ℝ) ≤ (1 / 10) ^ k := by positivity
    nlinarith
  set pp : PPrm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpp
  obtain ⟨ν2, hcnt⟩ := Hcount P rfl m E hE a0 ha12 CP k hk1' η1 χ ν1 bands hbands
  obtain ⟨ν3, hsep⟩ := sepDPP_holds b hb P hd u hu pp hE c0 hc0 l' ha hl hk1' ν1 bands hbands
  have hm1 : 1 ≤ m := hE.1
  have hlam0 : 0 < lam P.natDegree := by
    unfold lam; have : (3 : ℝ) ≤ P.natDegree := by exact_mod_cast hd
    positivity
  set Δ0 : ℝ := 2 * lam P.natDegree / (m : ℝ) ^ k with hΔ0def
  have hΔ0 : 0 < Δ0 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    positivity
  have hΔpc : ∀ ν K, (claimP_eq4_pc b P pp bands ν K).base.Δ = Δ0 := fun ν K => rfl
  set A : ℕ := ⌈Cρ / (20 * Δ0)⌉₊ with hA
  have hcard : ∀ ν, max ν2 ν3 ≤ ν → ∀ K, Kok b u ν K →
      (PMC.activePP (claimP_eq4_pc b P pp bands ν K)).card ≤ A := by
    intro ν hν K hK
    have hsum := hcnt ν (le_trans (le_max_left _ _) hν) K hK
    set pc := claimP_eq4_pc b P pp bands ν K
    have hlow := Finset.card_nsmul_le_sum (PMC.activePP pc)
      (fun τ => 10 * ((τ.1 : ℝ) + τ.2.2.1) * pc.base.Δ) (20 * Δ0) (fun τ hτ => by
        have := (PPE.mem_activePP pc hτ).1
        have h2 : (2 : ℝ) ≤ τ.1 := by exact_mod_cast this
        have h3 : (0 : ℝ) ≤ τ.2.2.1 := Nat.cast_nonneg _
        show 20 * Δ0 ≤ 10 * ((τ.1 : ℝ) + τ.2.2.1) * pc.base.Δ
        rw [hΔpc]; nlinarith)
    rw [nsmul_eq_mul] at hlow
    have hp : (1 / 10 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hc : ((PMC.activePP pc).card : ℝ) ≤ Cρ / (20 * Δ0) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    exact_mod_cast hc.trans (Nat.le_ceil _)
  obtain ⟨ν4, Hm⟩ := Hmode P rfl hlead pp bands A (max ν2 ν3)
    (fun ν hν K hK => ⟨hcard ν hν K hK, hsep ν (le_trans (le_max_right _ _) hν) K hK⟩)
  -- smallness of the tent widths
  set qq : ℝ := (b : ℝ) ^ (-(20 * Δ0)) with hq
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hq0 : 0 ≤ qq := Real.rpow_nonneg (by linarith) _
  have hq1 : qq < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb1 (by linarith)
  obtain ⟨ν5, hν5⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 8 by norm_num) hq1
  refine ⟨2 * 1 + 32 * (A : ℝ) ^ 2, by positivity,
    max (max ν4 (max ν2 ν3)) ν5, fun ν hν K hK ρ hρ => ?_⟩
  have hν4 : ν4 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hν23 : max ν2 ν3 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hν5' : ν5 ≤ ν := le_trans (le_max_right _ _) hν
  set pc := claimP_eq4_pc b P pp bands ν K with hpc
  change (∀ w ∈ ({1, 4} : Finset ℝ),
      ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹ *
        ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          (((pc.base.Mset.card : ℝ))⁻¹ * ∑ M ∈ pc.base.Mset, PMC.WPP pc ρ w x M k1 k2
            - PMC.ZPP pc w) ^ 2
        ≤ (2 * 1 + 32 * (A : ℝ) ^ 2) * pc.Xr ^ (-(mn / 2))) ∧
      PMC.ZPP pc 4 ≤ PMC.ZPP pc 1 ∧ 1 ≤ PMC.ZPP pc 1
  have hbc : 2 ≤ pc.b := hb
  refine ⟨fun w hw => ?_, PPE.ZPP_bounds pc hbc⟩
  have hw' : w = 1 ∨ w = 4 := by simpa using hw
  have hw1 : 1 ≤ w := by rcases hw' with h | h <;> rw [h] <;> norm_num
  have hw4 : w ≤ 4 := by rcases hw' with h | h <;> rw [h] <;> norm_num
  have hY1 : 1 ≤ pc.Xr := pc.base.claim_eq4_Xr_ge_one hbc
  have hY0 : 0 < pc.Xr := by linarith
  have hσ : ∀ τ : PMC.activePP pc, PPE.sg pc w τ ≤ 1 / 2 := by
    intro τ
    have h2 : (2 : ℝ) ≤ τ.1.1 := by exact_mod_cast (PPE.mem_activePP pc τ.2).1
    have h3 : (0 : ℝ) ≤ τ.1.2.2.1 := Nat.cast_nonneg _
    have hle : MC.sigP pc.base τ.1 ≤ pc.Xr ^ (-(20 * Δ0)) := by
      unfold MC.sigP
      apply Real.rpow_le_rpow_of_exponent_le hY1
      rw [hΔpc]; nlinarith
    have hXq : pc.Xr ^ (-(20 * Δ0)) = qq ^ ν := by
      show ((b : ℝ) ^ ν) ^ (-(20 * Δ0)) = _
      rw [hq, ← Real.rpow_natCast ((b : ℝ) ^ _), ← Real.rpow_natCast (b : ℝ) ν,
        ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith), mul_comm]
    have hqν : qq ^ ν ≤ qq ^ ν5 := pow_le_pow_of_le_one hq0 hq1.le hν5'
    have hs0 := (MC.sigP_pos pc.base hbc τ.1).le
    show w * MC.sigP pc.base τ.1 ≤ 1 / 2
    nlinarith
  have hσ0 : ∀ τ, 0 < PPE.sg pc w τ := PPE.sg_pos pc hbc w (by linarith)
  have hM := pc.base.claim_eq4_Mset_nonempty hbc
  have hX : 0 < pc.xN := by
    unfold PCtx.xN PCtx.Xn; have : 0 < b ^ ν := pow_pos (by omega) _
    show 0 < 4 * b * b ^ ν
    positivity
  have hK0 : 0 < pc.K := Kok_one_le hb hu hK
  set N : ℕ := ⌊pc.Xr ^ (c0 / 2 / 4)⌋₊ with hN
  set β : ℝ := 1 * pc.Xr ^ (-κ') with hβ
  have hβ0 : 0 ≤ β := mul_nonneg zero_le_one (Real.rpow_nonneg hY0.le _)
  have hcore := PPE.coreP pc ρ hbc w (by linarith) hσ N β hβ0 hM hX hK0 (by
    rw [hβ, one_mul]; exact Hm ν hν4 K hK ρ hρ)
  refine hcore.trans ?_
  have hmass0 : 0 ≤ claimP_eq4_mass (PPE.sg pc w) :=
    Finset.prod_nonneg fun τ _ => (inv_pos.mpr (hσ0 τ)).le
  have hmass : claimP_eq4_mass (PPE.sg pc w) ≤ pc.Xr ^ (mn / 16) := by
    refine (PPE.mass_le pc hbc w hw1).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le hY1
    exact (hcnt ν (le_trans (le_max_left _ _) hν23) K hK).trans hρk
  have hε0 : 0 ≤ claimP_eq4_mass (PPE.sg pc w) - claimP_eq4_tmass (PPE.sg pc w) N := by
    linarith [claimP_eq4_tmass_le _ hσ0 hσ N]
  have hε : claimP_eq4_mass (PPE.sg pc w) - claimP_eq4_tmass (PPE.sg pc w) N
      ≤ (A : ℝ) * claimP_eq4_mass (PPE.sg pc w) ^ 3 / ((N : ℝ) + 1) := by
    refine (claimP_eq4_eps_le _ hσ0 hσ N).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [Fintype.card_coe]
    exact_mod_cast hcard ν hν23 K hK
  have hNb : pc.Xr ^ (c0 / 2 / 4) ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  exact claimP_eq4_final_arith pc.Xr _ _ β 1 A ((N : ℝ) + 1) (mn / 16) (c0 / 2 / 4) κ' (mn / 2)
    hY1 hmass0 hmass hε0 hε (by positivity) hNb zero_le_one rfl (by linarith) (by linarith)

/-- **`MCPair` for `d ≥ 3`, with (4) reduced to the mode bound** (PROVED): from `ModeMCPP`,
`StabilityMCPP`, `HighMCPP`, `Eq9MCPP`, `BlockDelMCPP`. -/
theorem mcPair_of_open4_mode (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ) (u : ℝ) (hu : 0 < u)
    (hmo : ModeMCPP b d q u) (hSt : StabilityMCPP b d q u) (hH : HighMCPP b d γ 0 q u)
    (h9 : Eq9MCPP b d q u) (hbd : BlockDelMCPP b hb d γ 0 q u) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MCPair b P γ q u c η :=
  mcPair_of_open3 b hb d hd γ hγ q u hu (eq4MCPP_of_mode b hb d hd q u hu hmo) hSt hH h9 hbd

end

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.eq4MCPP_of_mode
#print axioms H4P.HL.UR.DC.IntMCPD.mcPair_of_open4_mode
