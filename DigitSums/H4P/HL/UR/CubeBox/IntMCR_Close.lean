import DigitSums.H4P.HL.UR.CubeBox.IntMCCauchyFin
import DigitSums.H4P.HL.UR.CubeBox.IntMCStabEq9
import DigitSums.H4P.HL.UR.CubeBox.IntMCEq9MixedGen
import DigitSums.H4P.HL.UR.CubeBox.IntMCMode
import DigitSums.H4P.HL.UR.CubeBox.IntMCHighD
import DigitSums.H4P.HL.UR.CubeBox.IntMCBlockDen

/-!
# Thread D-R (hand-off E→D items 2 and 3): the corner family over `RegimeUP`, `d ≥ 3`

Item 3 (the §6/§8 nodes in `RegimeUP` form):
* `hSchedMCP_holds`, `hStartMonoMCP_holds`, `hFinishMCP_holds`, `blockDelMCP_holds` (PROVED):
  the unguarded nodes are theorems (`hSchedMC_holds`, `hStartMonoMC_holds`, `hFinishMC_holds`,
  `blockDelMC_holds`), lifted by `regimeUP_of_U` (`…P_of`);
* `hCauchyMCP_of_mass : MassMCP → HCauchyMCP` (PROVED): `hCauchyMC_of_mass` rerun over
  `RegimeUP` (the proof reads the regime only through `and`, `intro` and the `RegimeU` fact
  `hRatioU_holds`, lifted by `regimeUP_of_U`); `hCauchyMCP_holds` with `massMCP_holds`.

Item 2 (the §7 chain over `RegimeUP`):
* `eq9MCP_of_bndP : StabilityMCP → MassMCP → Eq9BndMCP F4P → Eq9MCP` (PROVED): `eq9MCP_of_F4`
  (thread stab, the guarded chain `eq9PolyBaseMC_of`, `eq9F1pMC_of`, `eq9W_of_parts` lifted by
  `regimeUP_of_guardU`) applied with the guard `G4` := the body of the `Eq9BndMCP` statement
  itself: the guarded bound `RegimeU d (G4 → G4)` is trivial and `RegimeUP d G4` is the hypothesis;
* `eq9MCP_of_eq5 : Eq5MCP → Eq9MCP` (PROVED; `eq9F4MCP_of` with `stabilityMCP_of_mode`,
  `massMCP_holds`, `modeMC_holds`).

Assembly: **`mcSingle_of_eq5`** : `Eq5MCP b d q → MCSingle` (`d ≥ 3`, `u₀, c, η` before `P`),
via `mcSingle_of_openC`. The only open node is `Eq5MCP` (INT (5) under the `S⁺` weight).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4 H4.Int H4.IntU
open scoped Classical

/-! ### Item 3: the structural §6 nodes and §8 -/

/-- **PROVED**: `HSchedMCP`. -/
theorem hSchedMCP_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ) : HSchedMCP b d q :=
  hSchedMCP_of b d q (hSchedMC_holds b hb d hd q)

/-- **PROVED**: `HStartMonoMCP`. -/
theorem hStartMonoMCP_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (γ : ℝ) (q : ℕ) :
    HStartMonoMCP b d γ q :=
  hStartMonoMCP_of b d γ q (hStartMonoMC_holds b (by omega) d γ q)

/-- **PROVED**: `HFinishMCP`. -/
theorem hFinishMCP_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) (q : ℕ) :
    HFinishMCP b d γ q :=
  hFinishMCP_of b d γ q (hFinishMC_holds b hb d hd γ q)

/-- **PROVED**: `BlockDelMCP` (G3-CORNERS §8, mcL's `blockDelMC_holds` lifted). -/
theorem blockDelMCP_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) (D q : ℕ) :
    BlockDelMCP b hb d γ D q :=
  blockDelMCP_of b hb d γ D q (blockDelMC_holds b hb d hd γ D q)

set_option maxHeartbeats 2000000 in
/-- **`HCauchyMCP` from `MassMCP`** (PROVED): `hCauchyMC_of_mass` over `RegimeUP`, proof
verbatim (the separation input is now `SepOK⁺`; it is not read). -/
theorem hCauchyMCP_of_mass (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) (q : ℕ)
    (hMa : MassMCP b d q) : HCauchyMCP b d γ q := by
  have H := regimeUP_and hMa (regimeUP_of_U (hRatioU_holds b hb d hd))
  intro mm E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := H mm E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H2⟩ := hk k hk1 hk2
  refine ⟨η0, hη0, fun η1 hη1a hη1b => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H2 η1 hη1a hη1b
  refine ⟨χ0, hχ0, fun χ hχa hχb => ?_⟩
  obtain ⟨⟨cM, hcM, ηM, hηM, hMa'⟩, ⟨cr, hcr, hRa⟩⟩ := G χ hχa hχb
  intro Nmax
  refine ⟨cr, hcr, ηM, hηM, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands _hCPM
  obtain ⟨CM, _, νM, hMν⟩ := hMa' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cr, hCr, νR, hRν⟩ := hRa P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, hL⟩ := claim_high_bands_deleted_small b hb CM cM hcM
  dsimp (config := { zeta := false }) only [withCP] at hMν hRν ⊢
  set pr : Prm := ⟨mm, E, a0, k, CP, η1, χ⟩ with hpr
  refine ⟨2 + 64 * Cr, by linarith, max νM (max νR νL), fun ν hν => ?_⟩
  have hνM : νM ≤ ν := le_trans (le_max_left _ _) hν
  have hνR : νR ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  intro Rp m ρ hFam ε N hN ms hsOK hsINT k hk
  have hb1 : 1 ≤ ct.b := by show 1 ≤ b; omega
  have hη : 0 ≤ ct.pr.η1 := hη1a.le
  have hR := claim_high_bands_deleted_R_one_le ct hb1 hη
  have hG := claim_high_bands_deleted_G_one_le' ct hb1 hη
  have hY : 1 ≤ ct.Y := claim_high_bands_deleted_R_one_le ct hb1 hη _
  have hjw : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, MC.jwP ct m ρ x M ≤ 2 := by
    have hm := (hMν ν hνM m ρ hFam).1
    have := (abs_le.1 hm).2
    have h3 := hL ν hνL
    linarith
  have hrat := hRν ν hνR (ms.s.band ⟨k, hk⟩) (ms.s.band ⟨k, hk⟩).2
  have hstep := MC.cauchyCtP ct m ρ hR hG hY hjw ms hsOK hsINT.1 ⟨k, hk⟩ ε γ Rp
  have hhc : claim_high_bands_deleted_hc ct ms.s k = (ms.s.band ⟨k, hk⟩ : ℕ) := by
    unfold claim_high_bands_deleted_hc; rw [dif_pos hk]
  rw [hhc]
  have hXc : 0 ≤ ((b : ℝ) ^ ν) ^ (-cr) := Real.rpow_nonneg (by positivity) _
  have hP1 := MC.PhiP_nonneg ct m ρ ms (k + 1) k (ms.s.band ⟨k, hk⟩) ε γ Rp
  have hE : 16 * (ct.G (ms.s.band ⟨k, hk⟩) : ℝ) / ct.R (ms.s.band ⟨k, hk⟩)
      ≤ 16 * (Cr * ((b : ℝ) ^ ν) ^ (-cr)) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hrat (by norm_num)
  refine hstep.trans ?_
  nlinarith [mul_nonneg hCr hP1, mul_nonneg hCr hXc]

/-- **PROVED**: `HCauchyMCP` (with `massMCP_holds`). -/
theorem hCauchyMCP_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) (q : ℕ) :
    HCauchyMCP b d γ q :=
  hCauchyMCP_of_mass b hb d hd γ q (massMCP_holds b hb d hd q)

/-! ### Item 2: the §7 chain over `RegimeUP` -/

/-- the body of an `Eq9BndMCP` statement at a regime point. -/
def Eq9BndBodyMC (b d q : ℕ) (F : MC.FTy q) (pr : Prm) : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ ∃ ℓ1 : ℝ, 0 < ℓ1 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ1 →
    ∀ Nmax : ℕ, ∃ η : ℝ, 0 < η ∧ ForPU b d pr (fun _ cts =>
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ,
      FamOK b ν η m ρ → ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q, (cts ν).SchedOK ms.s →
      ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ ((cts ν).L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
        |n| ≤ ((cts ν).L ℓ : ℤ) ^ 100 → ∀ v ∈ (cts ν).endpts ℓ, ∀ ω : Fin N → Bool,
          ∀ ι : Fin q → Bool, F (cts ν) m ρ ℓ N ms l n v ω ι ≤ C * (cts ν).Xr ^ (-θ))

/-- an `Eq9BndMCP` statement is an `Eq9BndMC` statement guarded by its own body. -/
theorem eq9BndMC_selfGuard (b d q : ℕ) (F : MC.FTy q) :
    Eq9BndMC (Eq9BndBodyMC b d q F) b d q F :=
  stP_regimeU_triv (fun _ g => g)

/-- **PROVED** (item 2): `Eq9MCP` from `StabilityMCP`, `MassMCP` and the `RegimeUP` form of the
`F4P` bound (the output of `eq9F4MCP_of`). -/
theorem eq9MCP_of_bndP (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ)
    (hS : StabilityMCP b d q) (hM : MassMCP b d q) (h4 : Eq9BndMCP b d q MC.F4P) :
    Eq9MCP b d q :=
  eq9MCP_of_F4 b hb d hd q hS hM (Eq9BndBodyMC b d q MC.F4P) h4
    (eq9BndMC_selfGuard b d q MC.F4P)

/-- **PROVED** (item 2): `Eq9MCP` from `Eq5MCP` alone. -/
theorem eq9MCP_of_eq5 (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ)
    (h5 : Eq5MCP b d q) : Eq9MCP b d q := by
  have hS := stabilityMCP_of_mode b hb d hd q (modeMC_holds b hb d hd q)
  have hM := massMCP_holds b hb d hd q
  exact eq9MCP_of_bndP b hb d hd q hS hM (eq9F4MCP_of b hb d hd q hS hM h5)

/-! ### Assembly -/

/-- **`MCSingle` for `d ≥ 3` from `Eq5MCP` alone** (PROVED): every other corner-family node is
now a theorem (`modeMC_holds`, `stabilityMCP_of_mode`, the four structural nodes above,
`hCauchyMCP_holds`, `eq9MCP_of_eq5`, `blockDelMCP_holds`; `HCancelMCP` inside
`mcSingle_of_openC`). `u₀, c, η` before `P`. -/
theorem mcSingle_of_eq5 (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ) (h5 : Eq5MCP b d q) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MCSingle b P γ q u₀ c η := by
  have hmo := modeMC_holds b hb d hd q
  exact mcSingle_of_openC b hb d hd γ hγ q hmo (stabilityMCP_of_mode b hb d hd q hmo)
    (hSchedMCP_holds b hb d hd q) (hStartMonoMCP_holds b hb d γ q)
    (hCauchyMCP_holds b hb d hd γ q) (hFinishMCP_holds b hb d hd γ q)
    (eq9MCP_of_eq5 b hb d hd q h5) (blockDelMCP_holds b hb d hd γ 1 q)

/-- the same through `mcSingle_of_openMS` (consistency of the two entry points). -/
theorem mcSingle_of_eq5MS (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ) (h5 : Eq5MCP b d q) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MCSingle b P γ q u₀ c η := by
  have hmo := modeMC_holds b hb d hd q
  have hS := stabilityMCP_of_mode b hb d hd q hmo
  have hM := massMCP_holds b hb d hd q
  exact mcSingle_of_openMS b hb d hd γ hγ q hmo (Eq9BndBodyMC b d q MC.F4P)
    (eq9F4MCP_of b hb d hd q hS hM h5) (eq9BndMC_selfGuard b d q MC.F4P)
    (hSchedMCP_holds b hb d hd q) (hStartMonoMCP_holds b hb d γ q)
    (hCauchyMCP_holds b hb d hd γ q) (hCancelMCP_of_mass_stab b hb d hd γ q hM hS)
    (hFinishMCP_holds b hb d hd γ q) (blockDelMCP_holds b hb d hd γ 1 q)

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.hSchedMCP_holds
#print axioms H4P.HL.UR.DC.IntMC.hStartMonoMCP_holds
#print axioms H4P.HL.UR.DC.IntMC.hFinishMCP_holds
#print axioms H4P.HL.UR.DC.IntMC.blockDelMCP_holds
#print axioms H4P.HL.UR.DC.IntMC.hCauchyMCP_of_mass
#print axioms H4P.HL.UR.DC.IntMC.hCauchyMCP_holds
#print axioms H4P.HL.UR.DC.IntMC.eq9MCP_of_bndP
#print axioms H4P.HL.UR.DC.IntMC.eq9MCP_of_eq5
#print axioms H4P.HL.UR.DC.IntMC.mcSingle_of_eq5
#print axioms H4P.HL.UR.DC.IntMC.mcSingle_of_eq5MS
