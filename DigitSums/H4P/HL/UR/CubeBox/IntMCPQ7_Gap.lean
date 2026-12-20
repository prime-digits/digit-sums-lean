import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ5_BlockDel
import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_BlockDel
import DigitSums.H4.IntPQUniformBlockDen
import DigitSums.H4.IntPQUniformBlockK

/-!
# App. G, `d = 2` pairs (IntMCPQ7): `BlockDelMCPQ` on the large-gap `k₁` (public §8 core)

Here (no `sorry`):

* **`PMCQ.not_IdGapOK`**: the condition `IdGapOK` of `IntMCPQ5_BlockDel` is FALSE for every `k₁`
  as soon as `Y ≥ 1` and `B ∈ C2.endpts` (it quantifies over `ι = lab0` too, where the gap is
  `0` and `dist1 0 = 0 < Y^{-1/4}`).  So `pass9Plus` is empty identically and the split
  "`IdGapOK` / window" of `IntMCPQ5` has an empty first part.  The right condition drops
  `ι = lab0` (that corner is the zero corner of the public core):
* `PMCQ.IdGapNZ pc ρ ℓ k₁`: `IdGapOK` restricted to `ι ≠ lab0`;
* `T9Q_of_pass`: `pass9PPQ ∧ IdGapNZ` gives the public abstract tests (9)
  `claimPQ_block_deletion_T9` of the pair instance `spQ` (= `IntMCPD.PB.spP`, read as `d = 2`
  affine data);
* `tmeanPP_eq_absQ`: `tmeanPP` is the abstract mean of `spQ`;
* `BlockDelMCPQgap`: `BlockDelMCPQ` with the extra hypothesis `IdGapNZ (pcs ν K) ρ ℓ k₁`;
* **`blockDelMCPQgap_holds`** (`u > 0`): `BlockDelMCPQgap b hb γ D q u`, from the public `d = 2`
  core `BCorePQU` (proved from `bDeletePQU_holds`, `bUniformPQU_holds`, `bDensityPQU_holds`,
  `bJYPQU_holds`, `bKboundPQU_holds`).

The open part of `BlockDelMCPQ` is therefore exactly the window `k₁ ∈ [K, 2K)` with
`¬ IdGapNZ k₁` (see `d1220-scripts/mcpq7_window.py` for its size: full density at small `K`).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPQ

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU H4.IntPQ H4.IntPQU
open H4P.HL.UR.DC.IntMCPD.PB

noncomputable section

namespace PMCQ

variable (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ)

/-- **PROVED**: `IdGapOK` never holds (when `Y ≥ 1` and `B` is an endpoint): its `ι = lab0`
instance asks `Y^{-1/4} ≤ dist1 0`. -/
theorem not_IdGapOK (hb : 1 ≤ pc.b) (hY : 1 ≤ pc.base.Y) (ℓ : ℝ) (k1 : ℕ)
    (hB : Q2.B pc ∈ H4.IntQ.C2.endpts pc.base ℓ) : ¬ IdGapOK pc ρ ℓ k1 := by
  intro h
  have hL : (1 : ℤ) ≤ (pc.L ℓ : ℤ) ^ 100 := by
    have : 1 ≤ pc.L ℓ := by
      unfold PCtx.L Ctx.L; exact Nat.one_le_pow _ _ (show 0 < pc.base.b by exact hb)
    exact one_le_pow₀ (by exact_mod_cast this)
  have h1 := h 1 (-1) (by norm_num) (by simpa using hL) (by norm_num) (by simpa using hL)
    (Q2.B pc) hB (lab0 q) (by push_cast; ring)
  have hz : H4.dist1 (-(((1 : ℤ) : ℝ) * ((2 * pc.P.leadingCoeff * (k1 : ℤ) ^ 2 *
      (ρ (lab0 q) - ρ (lab0 q)) : ℤ) : ℝ)) / (pc.b : ℝ) ^ Q2.B pc) = 0 := by
    simp [H4.dist1]
  rw [hz] at h1
  have hYp : (0 : ℝ) < (pc.base.Y : ℝ) := by exact_mod_cast hY
  have : (0 : ℝ) < (pc.base.Y : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hYp _
  linarith

/-- **PROVED**: hence the strengthened pass set `pass9Plus` of `IntMCPQ3` is always empty. -/
theorem not_pass9Plus_all (hd : pc.P.natDegree = 2) (hb : 1 ≤ pc.b) (hY : 1 ≤ pc.base.Y)
    {N : ℕ} (s : PMSched pc.H N q) (ℓ : ℝ) (hB : Q2.B pc ∈ H4.IntQ.C2.endpts pc.base ℓ)
    (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) :
    ¬ pass9Plus pc ρ s ℓ x M k1 k2 u t t' := by
  rw [pass9Plus_iff pc ρ hd]
  exact fun h => not_IdGapOK pc ρ hb hY ℓ k1 hB h.2

/-- the identity-line test at the first-dilate corners `ι ≠ lab0` (the non-zero corners). -/
def IdGapNZ (ℓ : ℝ) (k1 : ℕ) : Prop :=
  ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ (pc.L ℓ : ℤ) ^ 100 → 1 ≤ |n| → |n| ≤ (pc.L ℓ : ℤ) ^ 100 →
    ∀ v ∈ H4.IntQ.C2.endpts pc.base ℓ, ∀ ι : Fin q → Bool, ι ≠ lab0 q →
      (l : ℝ) / (pc.b : ℝ) ^ Q2.B pc + n / (pc.b : ℝ) ^ v = 0 →
        (pc.base.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤ H4.dist1 (-((l : ℝ) *
          ((2 * pc.P.leadingCoeff * (k1 : ℤ) ^ 2 * (ρ ι - ρ (lab0 q)) : ℤ) : ℝ)) /
            (pc.b : ℝ) ^ Q2.B pc)

end PMCQ

section inst

variable (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (s : PMSched pc.H N q)
  (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.base.H → ℕ) (t t' : Fin N → ℕ)

/-- the pair instance `spP`, read as `d = 2` abstract affine data. -/
def spQ (ε : (Fin q → Bool) → ℕ) : claimPQ_block_deletion_Smp (N + (1 + q)) :=
  ⟨(spP pc ρ s x M k1 k2 u t t' ε).m, (spP pc ρ s x M k1 k2 u t t' ε).a⟩

/-- **PROVED**: `pass9PPQ` and the non-zero-corner identity test give the public `d = 2` tests. -/
theorem T9Q_of_pass (hd : pc.P.natDegree = 2) (ℓ : ℝ) (ε : (Fin q → Bool) → ℕ)
    (hp : PMCQ.pass9PPQ pc ρ s ℓ x M k1 k2 u t t') (hg : PMCQ.IdGapNZ pc ρ ℓ k1) :
    claimPQ_block_deletion_T9 pc.base ℓ (spQ pc ρ s x M k1 k2 u t t' ε) := by
  intro l n hl1 hl2 hn1 hn2 v hv ω'
  set p := (encE N q).symm ω' with hpdef
  have hω' : ω' = encE N q p := by rw [hpdef, Equiv.apply_symm_apply]
  obtain ⟨h1, h2, h3⟩ := hp l n hl1 hl2 hn1 hn2 v hv p.1 (xor (p.2.1 0) (flP ε p.2.2)) p.2.2
  have ha : ∀ w, ((claimPQ_block_deletion_a pc.base (spQ pc ρ s x M k1 k2 u t t' ε) w : ℤ) : ℝ)
      = (((derivative (PMC.labC pc ρ (kOf k1 k2 (decP ε ((encE N q).symm w)).2.1)
          (decP ε ((encE N q).symm w)).2.2).P).eval
            (pc.base.zc s.toSched x M u t t' (decP ε ((encE N q).symm w)).1) : ℤ) : ℝ) := by
    intro w; rfl
  have h0 := decP_zero (N := N) (q := q) ε
  beta_reduce at h1 h2 h3 ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [ha, ← hpdef]; exact h1
  · rw [ha, h0]; exact h2
  · rcases h3 with ⟨⟨hω, hi⟩, he⟩ | h3
    · by_cases hι : p.2.2 = lab0 q
      · left
        refine ⟨?_, he⟩
        have hj : p.2.1 0 = false := by
          rw [hι, flP_lab0] at hi; simpa using hi
        have hj' : p.2.1 = fun _ => false := by
          funext i; rw [Subsingleton.elim i 0]; exact hj
        rw [hω', ← encE_zero]
        congr 1
        ext1
        · exact hω
        · ext1
          · exact hj'
          · exact hι
      · right
        rw [ha, ha, h0, ← hpdef]
        have hdec : decP ε p = (p.1, (xor (p.2.1 0) (flP ε p.2.2), p.2.2)) := rfl
        rw [hdec]
        simp only [hω, hi]
        have hk : kOf k1 k2 false = k1 := rfl
        rw [hk]
        have key := PMCQ.idLine_value pc ρ hd k1 p.2.2
          (pc.base.zc s.toSched x M u t t' fun _ => false) l n v he
        have hg' := hg l n hl1 hl2 hn1 hn2 v hv p.2.2 hι he
        rw [← key] at hg'
        exact hg'
    · right
      rw [ha, ha, h0, ← hpdef]
      exact h3

/-- **PROVED**: `tmeanPP` is the abstract `d = 2` pair mean of the instance `spQ`. -/
theorem tmeanPP_eq_absQ (hb : 2 ≤ pc.b) (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (Rp : ℝ[X]) :
    PMC.tmeanPP pc ρ s γ ε Rp x M k1 k2 u t t' =
      ‖H4.avg pc.base.Y (fun y : ℤ => H4.Spec.e ((RpP pc s x M u t t' ε Rp).eval (y : ℝ)) *
        claimPQ_block_deletion_F0 pc.base (spQ pc ρ s x M k1 k2 u t t' ε) γ y)‖ := by
  rw [tmeanPP_eq_abs pc ρ s x M k1 k2 u t t' hb ε γ Rp]
  rfl

end inst

/-- `BlockDelMCPQ` restricted to the first dilates `k₁` with `IdGapNZ` (the non-window part). -/
def BlockDelMCPQgap (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D q : ℕ) (u : ℝ) : Prop :=
  PRegimeQU 2 (fun pp => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 → ∀ Nmax : ℕ, ∃ Kmax : ℕ,
    ∀ ρc : ℝ, 0 < ρc → ρc < 1 / 10 → ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPPU b 2 u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ Rf : ℕ → ℕ → ℝ[X], (∀ k1 k2, (Rf k1 k2).natDegree ≤ D) →
        ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ → ∀ ε : (Fin q → Bool) → ℕ,
        ∀ N ≤ Nmax, ∀ s : PMSched (pcs ν K).H N q, PMC.SchedOKPP (pcs ν K) s →
        ∀ k1 ∈ (pcs ν K).kbox, ∀ k2 ∈ (pcs ν K).kbox, ∀ x ∈ (pcs ν K).xret,
        ∀ M ∈ Q2.Mset (pcs ν K), ∀ uu ∈ (pcs ν K).base.ubox,
        ∀ t ∈ PMC.tboxPP (pcs ν K) s, ∀ t' ∈ PMC.tboxPP (pcs ν K) s,
          PMCQ.IdGapNZ (pcs ν K) ρ ℓ k1 →
          PMCQ.pass9PPQ (pcs ν K) ρ s ℓ x M k1 k2 uu t t' →
          ∃ K', 1 ≤ K' ∧ K' ≤ Kmax ∧
            (PMC.tmeanPP (pcs ν K) ρ s γ ε (Rf k1 k2) x M k1 k2 uu t t') ^ (2 ^ K')
              ≤ C * ((pcs ν K).L ℓ : ℝ) ^ ((K' : ℝ) * ρc) *
                  ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
                    cubeCarry b hb γ ((pcs ν K).lexp ℓ) K' (fun ω => (κ ω : ℕ))
                + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- **PROVED** (`u > 0`): `BlockDelMCPQ` on the `k₁` with `IdGapNZ`, from the public `d = 2`
pair core `BCorePQU` applied to the instance `spQ` (`N + (1 + q)` corner coordinates). -/
theorem blockDelMCPQgap_holds (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D q : ℕ) (u : ℝ) (hu : 0 < u) :
    BlockDelMCPQgap b hb γ D q u := by
  have hC : BCorePQU b hb 2 γ D u := bCorePQU_of b hb 2 γ D u
    (bDeletePQU_holds b hb 2 rfl γ D u hu) (bUniformPQU_holds b hb 2 rfl γ D u hu)
    (bDensityPQU_holds b hb 2 rfl D u hu) (bJYPQU_holds b hb 2 rfl u hu)
    (bKboundPQU_holds b hb 2 rfl u hu)
  refine pregimeQU_mono hC ?_
  rintro pp ⟨ℓ0, hℓ0, H⟩
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨Kmax, H2⟩ := H ℓ hℓ hℓ' (Nmax + (1 + q))
  refine ⟨Kmax, fun ρc hρ hρ' => ?_⟩
  obtain ⟨c, hc, H3⟩ := H2 ρc hρ hρ'
  refine ⟨c, hc, 1, one_pos, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC0, ν0, H4⟩ := H3 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨C, hC0, ν0, fun ν hν K hK Rf hRf ρ hF ε N hN s hs k1 hk1 k2 hk2 x hx M hM uu huu
    t ht t' ht' hg hp => ?_⟩
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  obtain ⟨K', h1, h2, h3⟩ := H4 ν hν K hK (RpP pc s x M uu t t' ε (Rf k1 k2))
    ((RpP_deg pc s x M uu t t' ε (Rf k1 k2)).trans (hRf k1 k2)) (N + (1 + q)) (by omega)
    (spQ pc ρ s x M k1 k2 uu t t' ε) (T9Q_of_pass pc ρ s x M k1 k2 uu t t' hPd ℓ ε hp hg)
  refine ⟨K', h1, h2, ?_⟩
  rw [tmeanPP_eq_absQ pc ρ s x M k1 k2 uu t t' hb ε γ (Rf k1 k2)]
  exact h3

end

end H4P.HL.UR.DC.IntMCPQ

#print axioms H4P.HL.UR.DC.IntMCPQ.PMCQ.not_IdGapOK
#print axioms H4P.HL.UR.DC.IntMCPQ.PMCQ.not_pass9Plus_all
#print axioms H4P.HL.UR.DC.IntMCPQ.T9Q_of_pass
#print axioms H4P.HL.UR.DC.IntMCPQ.tmeanPP_eq_absQ
#print axioms H4P.HL.UR.DC.IntMCPQ.blockDelMCPQgap_holds
