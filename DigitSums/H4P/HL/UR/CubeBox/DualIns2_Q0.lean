import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ8_Main

/-!
# DualIns2 (Paper 4 `lem:dual-insert`, `d = 2` pairs): the offset-free corner family

`lem:dual-insert` (paper v8.0, §4) carries the dual functions as `1`-bounded factors through the
difference-basis construction and removes them only at the terminal corners, by `r` unrestricted
`y`-shift steps.  So the construction itself runs on the PLAIN pair sum: no Fejér cube offsets
become corners.  In Lean this is the corner family with `q = 0` offsets.

At `q = 0` the only label is `lab0`, so the window `¬ IdGapNZ` of IntMCPQ7 is EMPTY.

Here (no `sorry`):

* **`idGapNZ_q0`**: `PMCQ.IdGapNZ pc ρ ℓ k₁` holds for every `ρ : (Fin 0 → Bool) → ℤ`;
* **`blockDelMCPQwin_q0`**: `BlockDelMCPQwin b hb γ D 0 u` (every `u`, `D`);
* **`mcPair_q0_deg2`**: for `u > 0`, `∃ c η > 0` with `MCPair b P γ 0 u c η` for every quadratic
  `P` (savings before `P`): the plain `d = 2` pair box
  `Σ_{k₁,k₂ non-res} |Σ_{y<Y} e(γ s_b(P(k₁(a+y))) − γ s_b(P(k₂(a+y))))| ≤ C K² X^{1−c}`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.DualIns2

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4P.HL.UR.DC.IntMCPQ
open H4 H4.Int H4.IntP H4.IntPU H4.IntPQ H4.IntPQU

noncomputable section

/-- every label is `lab0` when there are no offsets. -/
theorem eq_lab0_q0 (ι : Fin 0 → Bool) : ι = lab0 0 := funext fun i => i.elim0

/-- **PROVED**: with no offsets the identity-gap test holds vacuously (no corner `ι ≠ lab0`). -/
theorem idGapNZ_q0 (pc : PCtx) (ρ : (Fin 0 → Bool) → ℤ) (ℓ : ℝ) (k1 : ℕ) :
    PMCQ.IdGapNZ pc ρ ℓ k1 := by
  intro l n _ _ _ _ v _ ι hι
  exact absurd (eq_lab0_q0 ι) hι

/-- **PROVED**: the window node is trivial at `q = 0` (its window is empty). -/
theorem blockDelMCPQwin_q0 (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D : ℕ) (u : ℝ) (hu : 0 < u) :
    BlockDelMCPQwin b hb γ D 0 u := by
  refine pregimeQU_mono (blockDelMCPQgap_holds b hb γ D 0 u hu) ?_
  rintro pp ⟨ℓ0, hℓ0, H⟩
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨Kmax, H1⟩ := H ℓ hℓ hℓ' Nmax
  refine ⟨Kmax, fun ρc hρ hρ' => ?_⟩
  obtain ⟨c, hc, η, hη, H2⟩ := H1 ρc hρ hρ'
  refine ⟨c, hc, η, hη, fun P hPd hlead CP hCP ν1 bands hbands => ?_⟩
  obtain ⟨C, hC, ν0, H3⟩ := H2 P hPd hlead CP hCP ν1 bands hbands
  exact ⟨C, hC, ν0, fun ν hν K hK Rf hRf ρ hF ε N hN s hs k1 hk1 k2 hk2 x hx M hM uu huu
    t ht t' ht' hw hp => absurd (idGapNZ_q0 _ ρ ℓ k1) hw⟩

/-- **PROVED**: the plain (offset-free) `d = 2` pair box, savings before `P`. -/
theorem mcPair_q0_deg2 (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z)
    (u : ℝ) (hu : 0 < u) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff → MCPair b P γ 0 u c η :=
  mcPairQ_of_win b hb γ hγ 0 u hu (eq9MCPQ_holds b hb 0 u hu) (blockDelMCPQwin_q0 b hb γ 0 u hu)

end

end H4P.HL.UR.DC.DualIns2

#print axioms H4P.HL.UR.DC.DualIns2.idGapNZ_q0
#print axioms H4P.HL.UR.DC.DualIns2.blockDelMCPQwin_q0
#print axioms H4P.HL.UR.DC.DualIns2.mcPair_q0_deg2
