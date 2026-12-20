import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ7_Win

/-!
# App. G, `d = 2` pairs (IntMCPQ9): the window node from a per-sample power saving

`BlockDelMCPQwin` (IntMCPQ7_Win) asks, per window sample passing `pass9PPQ`, for a bound of
`tmean^{2^{K'}}` by INT's cube terminal `cubeCarry` plus `C X^{-c}`.  Its terminal does not depend
on the sample, so in the window the cube is never needed: any per-sample power saving in `X`
suffices.

Here (no `sorry`):

* `WinDecayMCPQ b γ D q u` (OPEN, a sufficient form of the window node, cube-free): on the window
  `¬ IdGapNZ`, every passing sample has `tmeanPP ≤ C X^{-c}`;
* **`blockDelMCPQwin_of_decay`**: `WinDecayMCPQ → BlockDelMCPQwin` (`K' = 1`, `Kmax = 1`, the
  cube term is dropped as it is `≥ 0`);
* **`mcPairQ_of_decay`**: `Eq9MCPQ → WinDecayMCPQ → MCPair` (`d = 2`, every `u > 0`; `MCPair` is
  unchanged, via `mcPairQ_of_win`).

Why this form (see `d1220-scripts/mcpq9_window_route.py`, `.out`): in the glue part of the window
(which is all of the full window up to a band of width `≈ 4·10^{-4}` in `u`) the retained `B`-block
of the first-dilate labels is the single-label cube `cfgCube(σ, ε, φ)` at the SAMPLE's shift `φ`;
`terminalCfgQ_holds` controls only its average over `φ`, and at glued `φ` it equals `1`
(`IntMCPQ9_Glued.cfgCube_glued_eq_one`), whereas the node's terminal `cubeCarry` is power-small.
So the single-label cube route does not give the per-sample node.  The full `tmean` at those
glued samples is still `≈ Y^{-1/2}` (toy, Part C), consistent with `WinDecayMCPQ`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPQ

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU H4.IntPQ H4.IntPQU

noncomputable section

/-- the window node in cube-free form: a per-sample power saving on `¬ IdGapNZ`. OPEN
(sufficient for `BlockDelMCPQwin`, `blockDelMCPQwin_of_decay`). -/
def WinDecayMCPQ (b : ℕ) (γ : ℝ) (D q : ℕ) (u : ℝ) : Prop :=
  PRegimeQU 2 (fun pp => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 → ∀ Nmax : ℕ,
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPPU b 2 u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ Rf : ℕ → ℕ → ℝ[X], (∀ k1 k2, (Rf k1 k2).natDegree ≤ D) →
        ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ → ∀ ε : (Fin q → Bool) → ℕ,
        ∀ N ≤ Nmax, ∀ s : PMSched (pcs ν K).H N q, PMC.SchedOKPP (pcs ν K) s →
        ∀ k1 ∈ (pcs ν K).kbox, ∀ k2 ∈ (pcs ν K).kbox, ∀ x ∈ (pcs ν K).xret,
        ∀ M ∈ Q2.Mset (pcs ν K), ∀ uu ∈ (pcs ν K).base.ubox,
        ∀ t ∈ PMC.tboxPP (pcs ν K) s, ∀ t' ∈ PMC.tboxPP (pcs ν K) s,
          ¬ PMCQ.IdGapNZ (pcs ν K) ρ ℓ k1 →
          PMCQ.pass9PPQ (pcs ν K) ρ s ℓ x M k1 k2 uu t t' →
            PMC.tmeanPP (pcs ν K) ρ s γ ε (Rf k1 k2) x M k1 k2 uu t t'
              ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-- the squaring step: `0 ≤ T ≤ C X^{-c}`, `X ≥ 1` give `T^2 ≤ C^2 X^{-c}`. -/
theorem sq_le_of_decay (T C X c : ℝ) (hT : 0 ≤ T) (hC : 0 ≤ C) (hX : 1 ≤ X) (hc : 0 < c)
    (h : T ≤ C * X ^ (-c)) : T ^ 2 ≤ C ^ 2 * X ^ (-c) := by
  have hX0 : 0 < X := by linarith
  have h0 : 0 ≤ X ^ (-c) := Real.rpow_nonneg hX0.le _
  have h1 : X ^ (-c) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX (by linarith)
  have h2 : T ^ 2 ≤ (C * X ^ (-c)) ^ 2 := pow_le_pow_left₀ hT h 2
  have h3 : (C * X ^ (-c)) ^ 2 = C ^ 2 * X ^ (-c) * X ^ (-c) := by ring
  have h4 : C ^ 2 * X ^ (-c) * X ^ (-c) ≤ C ^ 2 * X ^ (-c) :=
    mul_le_of_le_one_right (by positivity) h1
  linarith

/-- **PROVED**: the cube-free window node gives the window node (`K' = 1`). -/
theorem blockDelMCPQwin_of_decay (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D q : ℕ) (u : ℝ)
    (h : WinDecayMCPQ b γ D q u) : BlockDelMCPQwin b hb γ D q u := by
  refine pregimeQU_mono h ?_
  rintro pp ⟨ℓ0, hℓ0, H⟩
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨c, hc, η, hη, H1⟩ := H ℓ hℓ hℓ' Nmax
  refine ⟨1, fun ρc hρ hρ' => ⟨c, hc, η, hη, ?_⟩⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν0, H2⟩ := H1 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨C ^ 2, by positivity, ν0, fun ν hν K hK Rf hRf ρ hF ε N hN s hs k1 hk1 k2 hk2 x hx
    M hM uu huu t ht t' ht' hw hp => ?_⟩
  have hT := H2 ν hν K hK Rf hRf ρ hF ε N hN s hs k1 hk1 k2 hk2 x hx M hM uu huu t ht t' ht'
    hw hp
  refine ⟨1, le_rfl, le_rfl, ?_⟩
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  have hX : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hT0 : 0 ≤ PMC.tmeanPP pc ρ s γ ε (Rf k1 k2) x M k1 k2 uu t t' := by
    unfold PMC.tmeanPP; exact norm_nonneg _
  have hsq := sq_le_of_decay _ C _ c hT0 hC hX hc hT
  have hS : 0 ≤ ∑ κ : (Fin 1 → Bool) → Fin (1 + 1),
      cubeCarry b hb γ (pc.lexp ℓ) 1 (fun ω => (κ ω : ℕ)) :=
    Finset.sum_nonneg fun κ _ => by unfold cubeCarry; positivity
  have hLr : 0 ≤ ((pc.L ℓ : ℕ) : ℝ) ^ (((1 : ℕ) : ℝ) * ρc) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hfirst : 0 ≤ C ^ 2 * ((pc.L ℓ : ℕ) : ℝ) ^ (((1 : ℕ) : ℝ) * ρc) *
      ∑ κ : (Fin 1 → Bool) → Fin (1 + 1),
        cubeCarry b hb γ (pc.lexp ℓ) 1 (fun ω => (κ ω : ℕ)) := by positivity
  rw [pow_one]
  linarith

/-- **PROVED**: the `d = 2` pair skeleton with open inputs `Eq9MCPQ` and the cube-free window
node (`MCPair` unchanged). -/
theorem mcPairQ_of_decay (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ) (u : ℝ) (hu : 0 < u)
    (h9 : Eq9MCPQ b q u) (hw : WinDecayMCPQ b γ 0 q u) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff → MCPair b P γ q u c η :=
  mcPairQ_of_win b hb γ hγ q u hu h9 (blockDelMCPQwin_of_decay b hb γ 0 q u hw)

end

end H4P.HL.UR.DC.IntMCPQ

#print axioms H4P.HL.UR.DC.IntMCPQ.sq_le_of_decay
#print axioms H4P.HL.UR.DC.IntMCPQ.blockDelMCPQwin_of_decay
#print axioms H4P.HL.UR.DC.IntMCPQ.mcPairQ_of_decay
