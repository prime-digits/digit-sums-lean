import DigitSums.H4P.HL.UR.CubeBox.IntMCPModel
import DigitSums.H4.IntPQUniform

/-!
# App. G, pairs in degree `d = 2`: the corner-family model and `mcPairQ_of_claims` (Part B)

The `d ≥ 3` pair proof (`IntMCPD_*`, `IntMCP*`) runs on the base context of `H4.IntP`, whose
`μ/B` are INT's (`mu d`, `Bex d ν`): at `d = 2` those give `μ = λ`, `B = ⌊.5ν⌋`, which is not the
PR choice (`IntPairQuadSkeleton`: `μ = .05`, `B = ⌊.03ν⌋`, `M ∈ C2.Mset`). So at `d = 2` every node
whose statement mentions `PMC.jwPP`, `PMC.modelPP`, `PMC.termPP`, `PRegimeUP`, `SepOKPPlus` or
INT's bands (`claimP_bands_exist`, `3 ≤ d`) is restated on the `H4.IntPQ.Q2` base, as `H4.IntPQU`
does for the one-corner pair family.

Reused unchanged (degree-free): `IntMCP.MCPairCoreU`, `IntMCP.mcPair_of_core` (top layer),
`IntMCP.famP2`, `IntMCP.FamOKP`, `IntMCP.PMSched`, and from the `PMC` model the label contexts
`PMC.labC`, `PMC.FpF`, `PMC.FlowF`, `PMC.phiPP`, `PMC.tboxPP`, `PMC.tmeanPP`, `PMC.SchedOKPP`;
from `H4`: `IntPQU.PRegimeQU` (+ `pick/and/mono`), `IntPU.ForPPU`, `claimPQ_separation_exists_holds`,
`claimPQ_bands_exist_holds`, `claimP_CP_exists_holds`, `claim_haight_exists`, `final_bound`.

At `d = 2` the `S⁺` slots `(r, j, j', D)` have `r = 2`, `j = j' = 0`, so `S⁺ = S` and the slot
function `M² (P_k)₂ /b^D = M² a₂ k²/b^D` does not depend on `x` nor on the corner offset
(`d1220-scripts/mcpq_checks.py`, check 1); the family law is the `Q2` pair law.

Here (no `sorry`):
* model `PMCQ.*`: `activePPQ` (`μ = .05`), `WPPQ`, `ZPPQ`, `jwPPQ` (`M ∈ Q2.Mset`), `modelPPQ`,
  `lawWPPQ`, `termPPQ`, `lawMassPPQ`;
* closed claims (savings, `η`, `p`, `Nmax` before `P`): `SamplingMCPQ`, `HighMCPQ`, `LowMCPQ`;
* **PROVED** `mcPairCoreQ_of_claims` (the `mcPairCoreU_of_claims` / `pairCoreQU_of_claims` proof)
  and `mcPairQ_of_claims : SamplingMCPQ → HighMCPQ → LowMCPQ → MCPair` (`d = 2`, `c, η` before `P`).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPQ

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU H4.IntPQ H4.IntPQU

noncomputable section

namespace PMCQ

variable (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ)

/-- pair `S⁺` slots, active below `(d − r − j' + rμ + dt)ν` with PR's `μ = .05`. -/
def activePPQ : Finset (ℕ × ℕ × ℕ × ℤ) :=
  (MC.slotsP pc.base).filter fun τ =>
    0 < τ.2.2.2 ∧
      (τ.2.2.2 : ℝ) < ((pc.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * H4.IntQ.muQ + pc.d * pc.t) * pc.ν

def WPPQ (w : ℝ) (x : ℤ) (M k1 k2 : ℕ) : ℝ :=
  ∏ τ ∈ activePPQ pc, (H4.ptent (w * MC.sigP pc.base τ) (PMC.phiPP pc ρ k1 τ x M) *
    H4.ptent (w * MC.sigP pc.base τ) (PMC.phiPP pc ρ k2 τ x M))

def WextPPQ (w : ℝ) (x : ℤ) (M k1 k2 : ℕ) : ℝ :=
  if 0 ≤ x ∧ x < (pc.xN : ℤ) then WPPQ pc ρ w x M k1 k2 else 0

def zeroModePPQ (n : activePPQ pc → ℤ) : Prop :=
  ∀ r j' : ℕ, (∑ τ : activePPQ pc, if τ.1.1 = r ∧ τ.1.2.2.1 = j' then
      (n τ : ℝ) * (pc.b : ℝ) ^ (-τ.1.2.2.2) else 0) = 0

def ZPPQ (w : ℝ) : ℝ :=
  ∑' n : (activePPQ pc → ℤ) × (activePPQ pc → ℤ),
    if zeroModePPQ pc n.1 ∧ zeroModePPQ pc n.2 then
      (∏ τ : activePPQ pc, H4.ptentCoeff (w * MC.sigP pc.base τ.1) (n.1 τ)) *
        ∏ τ : activePPQ pc, H4.ptentCoeff (w * MC.sigP pc.base τ.1) (n.2 τ)
    else 0

/-- joint law of `(x, M, k₁, k₂)`, `M ∈ Q2.Mset` (`μ = .05`). -/
def jwPPQ (x : ℤ) (M k1 k2 : ℕ) : ℝ :=
  WextPPQ pc ρ 1 x M k1 k2 / ZPPQ pc 1 / ((pc.xN : ℝ) * (Q2.Mset pc).card * (pc.K : ℝ) ^ 2)

def modelPPQ (γ : ℝ) (ε : (Fin q → Bool) → ℕ) (Rf : ℕ → ℕ → ℝ[X]) (a a' : ℕ → ℕ → ℕ) : ℝ :=
  ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ Q2.Mset pc,
    jwPPQ pc ρ x M k1 k2 *
      (if (a k1 k2 : ℝ) + pc.Xr ^ (0.95 : ℝ) ≤ x ∧ (x : ℝ) + pc.Xr ^ (0.95 : ℝ) ≤ a' k1 k2
        then 1 else 0) *
      ‖((∏ h : Fin pc.H, (pc.base.R h : ℂ)) * pc.base.Y)⁻¹ *
        ∑ u ∈ pc.base.ubox, ∑ y ∈ Finset.range pc.base.Y,
          PMC.FpF pc ρ γ ε (Rf k1 k2) k1 k2 (pc.base.pos x M u y)‖

def lawWPPQ {N : ℕ} (s : PMSched pc.H N q) (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.H → ℕ)
    (t t' : Fin N → ℕ) : ℝ :=
  jwPPQ pc ρ x M k1 k2 * (∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
    ∏ i, ((PMC.labC pc ρ (kOf k1 k2 (s.lab i).1) (s.lab i).2).dlaw (s.band i) M (s.hi i)
            (pc.base.cornerPos s.toSched x M u t t' i) (t i) *
          (PMC.labC pc ρ (kOf k1 k2 (s.lab i).1) (s.lab i).2).dlaw (s.band i) M (s.hi i)
            (pc.base.cornerPos s.toSched x M u t t' i) (t' i))

def termPPQ {N : ℕ} (s : PMSched pc.H N q) (γ : ℝ) (ε : (Fin q → Bool) → ℕ)
    (Rf : ℕ → ℕ → ℝ[X]) : ℝ :=
  ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc, ∑ u ∈ pc.base.ubox,
    ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
      lawWPPQ pc ρ s x M k1 k2 u t t' * PMC.tmeanPP pc ρ s γ ε (Rf k1 k2) x M k1 k2 u t t'

def lawMassPPQ {N : ℕ} (s : PMSched pc.H N q) : ℝ :=
  ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc, ∑ u ∈ pc.base.ubox,
    ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s, lawWPPQ pc ρ s x M k1 k2 u t t'

end PMCQ

/-! ## The three family claims at `d = 2` (closed `Prop`s; OPEN) -/

/-- sampling for the `d = 2` pair family (`SamplingMCPP` on the `Q2` base). OPEN. -/
def SamplingMCPQ (b : ℕ) (γ : ℝ) (D q : ℕ) (u : ℝ) : Prop :=
  PRegimeQU 2 (fun pp => ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧ ForPPU b 2 u pp (fun P pcs =>
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
      ∀ a a' : ℕ → ℕ → ℕ, (∀ k1 k2, b ^ ν ≤ a k1 k2 ∧ a' k1 k2 ≤ 2 * b ^ (ν + 1)) →
      ∀ Rf : ℕ → ℕ → ℝ[X], (∀ k1 k2, (Rf k1 k2).natDegree ≤ D) →
      ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ → ∀ ε : (Fin q → Bool) → ℕ,
        ∑ k1 ∈ Ico K (2 * K), ∑ k2 ∈ Ico K (2 * K),
          ‖∑ x ∈ Ico (a k1 k2) (a' k1 k2), famP2 b P γ k1 k2 ρ ε (Rf k1 k2) x‖
        ≤ (K : ℝ) ^ 2 * (4 * b * (b : ℝ) ^ ν * PMCQ.modelPPQ (pcs ν K) ρ γ ε Rf a a'
            + C * ((b : ℝ) ^ ν) ^ (1 - c))))

/-- high bands deleted for the `d = 2` pair family (`HighMCPP` on the `Q2` base). OPEN. -/
def HighMCPQ (b : ℕ) (γ : ℝ) (D q : ℕ) (u : ℝ) : Prop :=
  PRegimeQU 2 (fun pp => ∃ p : ℕ, 1 ≤ p ∧ ∃ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPPU b 2 u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
      ∀ a a' : ℕ → ℕ → ℕ, (∀ k1 k2, b ^ ν ≤ a k1 k2 ∧ a' k1 k2 ≤ 2 * b ^ (ν + 1)) →
      ∀ Rf : ℕ → ℕ → ℝ[X], (∀ k1 k2, (Rf k1 k2).natDegree ≤ D) →
      ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ → ∀ ε : (Fin q → Bool) → ℕ,
        ∃ N ≤ Nmax, ∃ s : PMSched (pcs ν K).H N q, PMC.SchedOKPP (pcs ν K) s ∧
          (PMCQ.modelPPQ (pcs ν K) ρ γ ε Rf a a') ^ p
            ≤ C * PMCQ.termPPQ (pcs ν K) ρ s γ ε Rf + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- the terminal quantity of the `d = 2` pair family is power-small (`LowMCPP` on `Q2`). OPEN. -/
def LowMCPQ (b : ℕ) (γ : ℝ) (D q : ℕ) (u : ℝ) : Prop :=
  PRegimeQU 2 (fun pp => ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPPU b 2 u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
      ∀ Rf : ℕ → ℕ → ℝ[X], (∀ k1 k2, (Rf k1 k2).natDegree ≤ D) →
      ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ → ∀ ε : (Fin q → Bool) → ℕ,
      ∀ N ≤ Nmax, ∀ s : PMSched (pcs ν K).H N q, PMC.SchedOKPP (pcs ν K) s →
        PMCQ.termPPQ (pcs ν K) ρ s γ ε Rf ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-! ## The assembly -/

/-- **PROVED**: the all-pair corner-family bound at radix scales for `d = 2` from the three family
claims (`mcPairCoreU_of_claims` with `PRegimeQU`, PR's separation and bands). -/
theorem mcPairCoreQ_of_claims (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (u : ℝ) (hu : 0 < u) (D q : ℕ)
    (hS : SamplingMCPQ b γ D q u) (hH : HighMCPQ b γ D q u) (hL : LowMCPQ b γ D q u) :
    MCPairCoreU b 2 γ D q u := by
  obtain ⟨m, E, hE⟩ := claim_haight_exists 2 (by norm_num)
  obtain ⟨a0, c0, hc0, l', hs⟩ := claimPQ_separation_exists_holds 2 rfl m E hE
  obtain ⟨pp, ⟨⟨c1, hc1, ηS, hηS, FS⟩, ⟨p, hp, Nmax, c2, hc2, ηH, hηH, FH⟩, FL⟩, hm, hEE, ha0,
      hk⟩ := pregimeQU_pick (pregimeQU_and hS (pregimeQU_and hH hL)) m E hE a0 c0 l' hs hc0
  obtain ⟨c3, hc3, ηL, hηL, FL'⟩ := FL Nmax
  have hc' : 0 < min c2 c3 := lt_min hc2 hc3
  set η := min ηS (min ηH ηL) with hηdef
  have hη : 0 < η := lt_min hηS (lt_min hηH hηL)
  refine ⟨min c1 (min c2 c3 / p), lt_min hc1 (div_pos hc' (by exact_mod_cast hp)), η, hη, ?_⟩
  intro P hPd hlead
  obtain ⟨CP, hCP⟩ := claimP_CP_exists_holds b hb P
  have hE' : HaightOK P.natDegree (pwithCP pp CP).m (pwithCP pp CP).E := by
    show HaightOK P.natDegree pp.m pp.E
    rw [hm, hEE, hPd]; exact hE
  have ha' : ∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam P.natDegree ≤ (pwithCP pp CP).a0 s ∧
      (pwithCP pp CP).a0 s ≤ 2 * lam P.natDegree := by
    intro s h0 h2
    show lam P.natDegree ≤ pp.a0 s ∧ pp.a0 s ≤ 2 * lam P.natDegree
    rw [ha0, hPd]; exact ⟨(hs s h0 h2).1, (hs s h0 h2).2.1⟩
  obtain ⟨ν1, bands, hbands⟩ :=
    claimPQ_bands_exist_holds b hb P hPd u hu (pwithCP pp CP) hE' ha' hk
  obtain ⟨C1, hC1, ν01, hS'⟩ := FS P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C2, hC2, ν02, hH'⟩ := FH P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C3, hC3, ν03, hL'⟩ := FL' P hPd hlead CP hCP ν1 bands hbands
  set K1 : ℝ := (b : ℝ) ^ p * (C2 * C3 + C2) with hK1
  have hK10 : 0 ≤ K1 := by positivity
  refine ⟨4 * K1 ^ ((p : ℝ)⁻¹) + C1, max ν01 (max ν02 ν03), ?_⟩
  intro ν hν K hK a a' haa Rf hRf ρ hρ hρb ε
  have hν1 : ν01 ≤ ν := le_trans (le_max_left _ _) hν
  have hν2 : ν02 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν3 : ν03 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  have hX : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hF : FamOKP b ν η ρ := ⟨hρ, hρb⟩
  have hFS : FamOKP b ν ηS ρ := famOKP_mono (by omega) (min_le_left _ _) hF
  have hFH : FamOKP b ν ηH ρ :=
    famOKP_mono (by omega) ((min_le_right _ _).trans (min_le_left _ _)) hF
  have hFL : FamOKP b ν ηL ρ :=
    famOKP_mono (by omega) ((min_le_right _ _).trans (min_le_right _ _)) hF
  have h1 := hS' ν hν1 K hK a a' haa Rf hRf ρ hFS ε
  obtain ⟨N, hN, s, hs, h2⟩ := hH' ν hν2 K hK a a' haa Rf hRf ρ hFH ε
  have h3 := hL' ν hν3 K hK Rf hRf ρ hFL ε N hN s hs
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  set Mo : ℝ := (b : ℝ) * PMCQ.modelPPQ pc ρ γ ε Rf a a' with hMo
  have h2' : (PMCQ.modelPPQ pc ρ γ ε Rf a a') ^ p
      ≤ (C2 * C3 + C2) * ((b : ℝ) ^ ν) ^ (-(min c2 c3)) := by
    have e3 : ((b : ℝ) ^ ν) ^ (-c3) ≤ ((b : ℝ) ^ ν) ^ (-(min c2 c3)) :=
      Real.rpow_le_rpow_of_exponent_le hX (by have := min_le_right c2 c3; linarith)
    have e2 : ((b : ℝ) ^ ν) ^ (-c2) ≤ ((b : ℝ) ^ ν) ^ (-(min c2 c3)) :=
      Real.rpow_le_rpow_of_exponent_le hX (by have := min_le_left c2 c3; linarith)
    have := mul_le_mul_of_nonneg_left h3 hC2
    have := mul_le_mul_of_nonneg_left e3 (mul_nonneg hC2 hC3)
    have := mul_le_mul_of_nonneg_left e2 hC2
    nlinarith
  have h2'' : Mo ^ p ≤ K1 * ((b : ℝ) ^ ν) ^ (-(min c2 c3)) := by
    rw [hMo, mul_pow, hK1, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2' (by positivity)
  have hfb := final_bound ((b : ℝ) ^ ν) Mo (4 * (b : ℝ) ^ ν * Mo + C1 * ((b : ℝ) ^ ν) ^ (1 - c1))
    C1 c1 K1 (min c2 c3) p hX hp hC1 hK10 le_rfl h2''
  have hK2 : (0 : ℝ) ≤ (K : ℝ) ^ 2 := by positivity
  have hrw : 4 * (b : ℝ) * (b : ℝ) ^ ν * PMCQ.modelPPQ pc ρ γ ε Rf a a'
      = 4 * (b : ℝ) ^ ν * Mo := by rw [hMo]; ring
  rw [hrw] at h1
  calc _ ≤ _ := h1
    _ ≤ (K : ℝ) ^ 2 * ((4 * K1 ^ ((p : ℝ)⁻¹) + C1) *
          ((b : ℝ) ^ ν) ^ (1 - min c1 (min c2 c3 / p))) := mul_le_mul_of_nonneg_left hfb hK2
    _ = _ := by ring

/-- **The `d = 2` pair skeleton**: the three family claims give `MCPair` for every quadratic `P`,
saving and offset exponent before `P` (for each `u > 0`). -/
theorem mcPairQ_of_claims (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (q : ℕ) (u : ℝ) (hu : 0 < u)
    (hS : SamplingMCPQ b γ 0 q u) (hH : HighMCPQ b γ 0 q u) (hL : LowMCPQ b γ 0 q u) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff → MCPair b P γ q u c η :=
  mcPair_of_core b hb 2 γ q u hu (mcPairCoreQ_of_claims b hb γ u hu 0 q hS hH hL)

end

end H4P.HL.UR.DC.IntMCPQ

#print axioms H4P.HL.UR.DC.IntMCPQ.mcPairCoreQ_of_claims
#print axioms H4P.HL.UR.DC.IntMCPQ.mcPairQ_of_claims
