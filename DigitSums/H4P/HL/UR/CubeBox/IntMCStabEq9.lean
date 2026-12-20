import DigitSums.H4P.HL.UR.CubeBox.IntMCStab
import DigitSums.H4P.HL.UR.CubeBox.IntMCEq9Final

/-!
# Thread stab: the `Eq9` assembly over `RegimeUP`, and the corner family without `StabilityMCP`

The `Eq9` chain (`eq9PolyBaseMC_of`, `eq9F1pMC_of`, `eq9W_of_parts`) is proved in the guard form
`RegimeU d (fun pr => G pr → …)` for **any** guard `G`. A guarded statement lifts to `RegimeUP`
as soon as the guard itself holds in `RegimeUP` form (`regimeUP_of_guardU`). Taking for `G` the
conjunction of the `RegimeUP` hypotheses' own bodies (stability, mass, the `F4P` guard), the
hypotheses become trivial guarded statements (`stP_regimeU_triv`), so the whole chain runs over
`RegimeUP` with no proof copied:

* `stP_regimeU_triv`, `regimeUP_of_guardU`, `regimeUP_sepPlusAt` (PROVED);
* **`eq9MCP_of_F4`** (PROVED): `StabilityMCP → MassMCP → (F4P bound under a guard holding in
  RegimeUP form, e.g. unguarded or `SepPlusAt`) → Eq9MCP` — the `RegimeUP` form of
  `eq9MC_of_F4` (which consumes the unguarded `StabilityMC`; that form is not reachable by the INT
  route, whose stability step needs `SepOK⁺` as an input, G3-CORNERS §13–§14);
* **`mcSingle_of_openMS`** (PROVED): `ModeMC`, the `F4P` bound, the five §6 nodes and
  `BlockDelMCP` give `MCSingle` (`d ≥ 3`, `u₀, c, η` before `P`): `StabilityMCP` and `Eq9MCP`
  are no longer open inputs.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4 H4.Int H4.IntU
open scoped Classical

theorem stP_regimeU_triv {d : ℕ} {Φ : Prm → Prop} (h : ∀ pr, Φ pr) : RegimeU d Φ :=
  fun _ _ _ _ _ _ _ _ _ _ => ⟨0, fun _ _ _ => ⟨1, one_pos, fun _ _ _ => ⟨1, one_pos,
    fun _ _ _ => h _⟩⟩⟩

/-- a guarded `RegimeU` statement holds in `RegimeUP` form when its guard does. -/
theorem regimeUP_of_guardU {d : ℕ} {G Φ : Prm → Prop} (h : RegimeU d (fun pr => G pr → Φ pr))
    (hG : RegimeUP d G) : RegimeUP d Φ :=
  regimeUP_mono (regimeUP_and (regimeUP_of_U h) hG) (fun _ H => H.1 H.2)

/-- the guard `SepPlusAt` holds in `RegimeUP` form (its input is `SepOK⁺`). -/
theorem regimeUP_sepPlusAt (d : ℕ) : RegimeUP d (SepPlusAt d) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  exact ⟨0, fun k _ hl => ⟨1, one_pos, fun _ _ _ => ⟨1, one_pos,
    fun _ _ _ => ⟨c0, hc0, l', hl, hs⟩⟩⟩⟩

/-- the body of `StabilityMCP` at a regime point. -/
def StabBodyMC (b d q : ℕ) (pr : Prm) : Prop :=
  ∃ c2 : ℝ, 0 < c2 ∧ ∃ η : ℝ, 0 < η ∧ ForPU b d pr (fun _ cts =>
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ,
      FamOK b ν η m ρ → ∀ (u : Fin (cts ν).H → ℕ → ℤ) (y : ℕ → ℤ),
        (∀ h M, (|u h M| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        (∀ M, (|y M| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        ∑ x ∈ Finset.Ico (-((cts ν).Xn : ℤ)) (5 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset,
          |MC.WextP (cts ν) m ρ 1
              (x + ∑ h : Fin (cts ν).H, (cts ν).q h M * u h M + ((cts ν).Q : ℤ) * y M) M
            - MC.WextP (cts ν) m ρ 1 x M| / MC.ZP (cts ν) m 1
              / (4 * ((cts ν).Xn : ℝ) * (cts ν).Mset.card)
          ≤ C * ((b : ℝ) ^ ν) ^ (-c2))

/-- the body of `MassMCP` at a regime point. -/
def MassBodyMC (b d q : ℕ) (pr : Prm) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧ ForPU b d pr (fun _ cts =>
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ,
      FamOK b ν η m ρ →
        |∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset, MC.jwP (cts ν) m ρ x M - 1|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c) ∧
        ∑ x ∈ Finset.range (4 * (cts ν).Xn),
            |∑ M ∈ (cts ν).Mset, MC.jwP (cts ν) m ρ x M - ((4 * (cts ν).Xn : ℕ) : ℝ)⁻¹|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c))

/-- **PROVED**: `Eq9MCP` from `StabilityMCP`, `MassMCP` and the open `F4P` bound under any guard
`G4` that holds in `RegimeUP` form (`fun _ => True`, or `SepPlusAt d` via `regimeUP_sepPlusAt`). -/
theorem eq9MCP_of_F4 (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ)
    (hS : StabilityMCP b d q) (hM : MassMCP b d q) (G4 : Prm → Prop) (hG4 : RegimeUP d G4)
    (h4 : Eq9BndMC G4 b d q MC.F4P) : Eq9MCP b d q := by
  set G : Prm → Prop := fun pr => StabBodyMC b d q pr ∧ MassBodyMC b d q pr ∧ G4 pr with hGdef
  have hGP : RegimeUP d G := regimeUP_and hS (regimeUP_and hM hG4)
  have hS' : RegimeU d (fun pr => G pr → StabBodyMC b d q pr) := stP_regimeU_triv (fun _ g => g.1)
  have hM' : RegimeU d (fun pr => G pr → MassBodyMC b d q pr) := stP_regimeU_triv (fun _ g => g.2.1)
  have hB := eq9PolyBaseMC_of G b hb d hd q hS' hM'
  have h1p := eq9F1pMC_of G b hb d hd q hB hM'
  have h4' : Eq9BndMC G b d q MC.F4P := regimeU_mono h4 (fun _ H g => H g.2.2)
  exact regimeUP_of_guardU (eq9W_of_parts G b hb d hd q hB h1p h4') hGP

/-- **PROVED**: the unguarded `F4P` bound suffices. -/
theorem eq9MCP_of_F4U (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ)
    (hS : StabilityMCP b d q) (hM : MassMCP b d q)
    (h4 : Eq9BndMC (fun _ => True) b d q MC.F4P) : Eq9MCP b d q :=
  eq9MCP_of_F4 b hb d hd q hS hM (fun _ => True) (regimeUP_of_U (stP_regimeU_triv fun _ => trivial)) h4

/-- **PROVED**: the `SepOK⁺`-guarded `F4P` bound suffices. -/
theorem eq9MCP_of_F4G (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ)
    (hS : StabilityMCP b d q) (hM : MassMCP b d q)
    (h4 : Eq9BndMC (SepPlusAt d) b d q MC.F4P) : Eq9MCP b d q :=
  eq9MCP_of_F4 b hb d hd q hS hM (SepPlusAt d) (regimeUP_sepPlusAt d) h4

/-- **PROVED**: `Eq9MCP` from the mode bound and the `F4P` bound (any guard holding in `RegimeUP`
form): stability and mass are now theorems of `ModeMC`. -/
theorem eq9MCP_of_mode (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ)
    (hmo : ModeMC b d q) (G4 : Prm → Prop) (hG4 : RegimeUP d G4)
    (h4 : Eq9BndMC G4 b d q MC.F4P) : Eq9MCP b d q :=
  eq9MCP_of_F4 b hb d hd q (stabilityMCP_of_mode b hb d hd q hmo)
    (massMCP_of_eq4 b hb d q (eq4MCP_of_mode b hb d hd q hmo)) G4 hG4 h4

/-- **Corner-family assembly after thread stab** (PROVED): `ModeMC`, the `F4P` bound (under any
guard holding in `RegimeUP` form), the five §6 nodes and `BlockDelMCP` give `MCSingle`
(`d ≥ 3`, `u₀, c, η` before `P`). -/
theorem mcSingle_of_openMS (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ)
    (hmo : ModeMC b d q) (G4 : Prm → Prop) (hG4 : RegimeUP d G4)
    (h4 : Eq9BndMC G4 b d q MC.F4P)
    (hSch : HSchedMCP b d q) (hSM : HStartMonoMCP b d γ q) (hCa : HCauchyMCP b d γ q)
    (hCn : HCancelMCP b d γ q) (hFi : HFinishMCP b d γ q)
    (hbd : BlockDelMCP b hb d γ 1 q) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MCSingle b P γ q u₀ c η :=
  mcSingle_of_openM b hb d hd γ hγ q hmo (stabilityMCP_of_mode b hb d hd q hmo) hSch hSM hCa hCn
    hFi (eq9MCP_of_mode b hb d hd q hmo G4 hG4 h4) hbd

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.regimeUP_of_guardU
#print axioms H4P.HL.UR.DC.IntMC.eq9MCP_of_F4
#print axioms H4P.HL.UR.DC.IntMC.eq9MCP_of_F4U
#print axioms H4P.HL.UR.DC.IntMC.eq9MCP_of_F4G
#print axioms H4P.HL.UR.DC.IntMC.eq9MCP_of_mode
#print axioms H4P.HL.UR.DC.IntMC.mcSingle_of_openMS
