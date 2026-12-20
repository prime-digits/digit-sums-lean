import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ7_Gap
import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ4_Mark

/-!
# App. G, `d = 2` pairs (IntMCPQ7): `BlockDelMCPQ` reduced to the small-gap window

Here (no `sorry`):

* `BlockDelMCPQwin`: `BlockDelMCPQ` restricted to the window `¬ IdGapNZ (pcs ν K) ρ ℓ k₁`
  (OPEN);
* **`blockDelMCPQ_of_gap_win`**: `BlockDelMCPQgap → BlockDelMCPQwin → BlockDelMCPQ`;
* **`blockDelMCPQ_of_win`**: `BlockDelMCPQwin → BlockDelMCPQ` (`u > 0`; the gap part is
  `blockDelMCPQgap_holds`);
* **`blockDelMCPQwin_of`**: `BlockDelMCPQ → BlockDelMCPQwin` (so the reduction is an equivalence);
* **`PMCQ.kbox_window_of_small`**: `8|a₂|K²|σ_ι| < Y^{-1/4} b^B` puts all of `[K, 2K)` in the window;
* **`mcPairQ_of_win`**: `Eq9MCPQ → BlockDelMCPQwin → MCPair` (`d = 2`, every `u > 0`);
* **`PMCQ.not_IdGapNZ_of_small`**: if one offset gap has `2|a₂|k₁²|ρ_ι − ρ_lab0| < Y^{-1/4} b^B`
  (`ι ≠ lab0`), then `k₁` is in the window.  With `|σ| = 1` (allowed by `FamOKP`) this holds for
  EVERY `k₁ ∈ [K, 2K)` once `8|a₂|K² < Y^{-1/4} U`, i.e. `K ≲ X^{(.03 − y/4)/2}`: at those
  scales the window has full `k₁`-density and cannot be deleted by counting (see
  `d1220-scripts/mcpq7_window.py`).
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

/-- **PROVED**: a small offset gap at one corner `ι ≠ lab0` puts `k₁` in the window. -/
theorem not_IdGapNZ_of_small (hb : 1 ≤ pc.b) (ℓ : ℝ) (k1 : ℕ) (ι : Fin q → Bool)
    (hι : ι ≠ lab0 q) (hB : Q2.B pc ∈ H4.IntQ.C2.endpts pc.base ℓ)
    (hsmall : 2 * |(pc.P.leadingCoeff : ℝ)| * (k1 : ℝ) ^ 2 * |((ρ ι - ρ (lab0 q) : ℤ) : ℝ)|
      < (pc.base.Y : ℝ) ^ (-(1 / 4 : ℝ)) * (pc.b : ℝ) ^ Q2.B pc) :
    ¬ IdGapNZ pc ρ ℓ k1 := by
  intro h
  have hb0 : (0 : ℝ) < pc.b := by exact_mod_cast (by omega : 0 < pc.b)
  have hU : (0 : ℝ) < (pc.b : ℝ) ^ Q2.B pc := pow_pos hb0 _
  have hL : (1 : ℤ) ≤ (pc.L ℓ : ℤ) ^ 100 := by
    have : 1 ≤ pc.L ℓ := by
      unfold PCtx.L Ctx.L; exact Nat.one_le_pow _ _ (show 0 < pc.base.b by exact hb)
    exact one_le_pow₀ (by exact_mod_cast this)
  have h1 := h 1 (-1) (by norm_num) (by simpa using hL) (by norm_num) (by simpa using hL)
    (Q2.B pc) hB ι hι (by push_cast; ring)
  set g : ℤ := 2 * pc.P.leadingCoeff * (k1 : ℤ) ^ 2 * (ρ ι - ρ (lab0 q)) with hg
  have e : -(((1 : ℤ) : ℝ) * (g : ℝ)) / (pc.b : ℝ) ^ Q2.B pc
      = -((g : ℝ) / (pc.b : ℝ) ^ Q2.B pc) := by push_cast; ring
  rw [e] at h1
  have h2 := dist1_le_abs (-((g : ℝ) / (pc.b : ℝ) ^ Q2.B pc))
  rw [abs_neg, abs_div, abs_of_pos hU] at h2
  have h3 : |(g : ℝ)|
      = 2 * |(pc.P.leadingCoeff : ℝ)| * (k1 : ℝ) ^ 2 * |((ρ ι - ρ (lab0 q) : ℤ) : ℝ)| := by
    rw [hg]; push_cast
    rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k1 : ℝ) ^ 2)]
  rw [h3] at h2
  have h4 : 2 * |(pc.P.leadingCoeff : ℝ)| * (k1 : ℝ) ^ 2 * |((ρ ι - ρ (lab0 q) : ℤ) : ℝ)| /
      (pc.b : ℝ) ^ Q2.B pc < (pc.base.Y : ℝ) ^ (-(1 / 4 : ℝ)) := (div_lt_iff₀ hU).2 hsmall
  linarith

/-- **PROVED**: if `8|a₂|K²|ρ_ι − ρ_lab0| < Y^{-1/4} b^B` for one `ι ≠ lab0`, the whole first-dilate
box `[K, 2K)` is in the window. -/
theorem kbox_window_of_small (hb : 1 ≤ pc.b) (ℓ : ℝ) (ι : Fin q → Bool)
    (hι : ι ≠ lab0 q) (hB : Q2.B pc ∈ H4.IntQ.C2.endpts pc.base ℓ)
    (hsmall : 8 * |(pc.P.leadingCoeff : ℝ)| * (pc.K : ℝ) ^ 2 * |((ρ ι - ρ (lab0 q) : ℤ) : ℝ)|
      < (pc.base.Y : ℝ) ^ (-(1 / 4 : ℝ)) * (pc.b : ℝ) ^ Q2.B pc) :
    ∀ k1 ∈ pc.kbox, ¬ IdGapNZ pc ρ ℓ k1 := by
  intro k1 hk1
  refine not_IdGapNZ_of_small pc ρ hb ℓ k1 ι hι hB (lt_of_le_of_lt ?_ hsmall)
  have hk : k1 < 2 * pc.K := (Finset.mem_Ico.1 hk1).2
  have hk' : (k1 : ℝ) ≤ 2 * (pc.K : ℝ) := by exact_mod_cast hk.le
  have hk2 : (k1 : ℝ) ^ 2 ≤ 4 * (pc.K : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k1]
  have h0 : 0 ≤ 2 * |(pc.P.leadingCoeff : ℝ)| * |((ρ ι - ρ (lab0 q) : ℤ) : ℝ)| := by positivity
  nlinarith

end PMCQ

/-- `BlockDelMCPQ` on the window `¬ IdGapNZ` (the open part). OPEN. -/
def BlockDelMCPQwin (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D q : ℕ) (u : ℝ) : Prop :=
  PRegimeQU 2 (fun pp => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 → ∀ Nmax : ℕ, ∃ Kmax : ℕ,
    ∀ ρc : ℝ, 0 < ρc → ρc < 1 / 10 → ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPPU b 2 u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ Rf : ℕ → ℕ → ℝ[X], (∀ k1 k2, (Rf k1 k2).natDegree ≤ D) →
        ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ → ∀ ε : (Fin q → Bool) → ℕ,
        ∀ N ≤ Nmax, ∀ s : PMSched (pcs ν K).H N q, PMC.SchedOKPP (pcs ν K) s →
        ∀ k1 ∈ (pcs ν K).kbox, ∀ k2 ∈ (pcs ν K).kbox, ∀ x ∈ (pcs ν K).xret,
        ∀ M ∈ Q2.Mset (pcs ν K), ∀ uu ∈ (pcs ν K).base.ubox,
        ∀ t ∈ PMC.tboxPP (pcs ν K) s, ∀ t' ∈ PMC.tboxPP (pcs ν K) s,
          ¬ PMCQ.IdGapNZ (pcs ν K) ρ ℓ k1 →
          PMCQ.pass9PPQ (pcs ν K) ρ s ℓ x M k1 k2 uu t t' →
          ∃ K', 1 ≤ K' ∧ K' ≤ Kmax ∧
            (PMC.tmeanPP (pcs ν K) ρ s γ ε (Rf k1 k2) x M k1 k2 uu t t') ^ (2 ^ K')
              ≤ C * ((pcs ν K).L ℓ : ℝ) ^ ((K' : ℝ) * ρc) *
                  ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
                    cubeCarry b hb γ ((pcs ν K).lexp ℓ) K' (fun ω => (κ ω : ℕ))
                + C * ((b : ℝ) ^ ν) ^ (-c)))

theorem rhs_mono (C C' Lr S X c c' : ℝ) (hC : 0 ≤ C) (hCC : C ≤ C') (hLr : 0 ≤ Lr)
    (hS : 0 ≤ S) (hX : 1 ≤ X) (hc : c' ≤ c) :
    C * Lr * S + C * X ^ (-c) ≤ C' * Lr * S + C' * X ^ (-c') := by
  have hXc : X ^ (-c) ≤ X ^ (-c') := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hX0 : 0 ≤ X ^ (-c) := Real.rpow_nonneg (by linarith) _
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hLr) hS)
    (mul_le_mul hCC hXc hX0 (le_trans hC hCC))

/-- **PROVED**: the gap part and the window part give `BlockDelMCPQ`. -/
theorem blockDelMCPQ_of_gap_win (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D q : ℕ) (u : ℝ)
    (hg : BlockDelMCPQgap b hb γ D q u) (hw : BlockDelMCPQwin b hb γ D q u) :
    BlockDelMCPQ b hb γ D q u := by
  refine pregimeQU_mono (pregimeQU_and hg hw) ?_
  rintro pp ⟨⟨ℓ1, hℓ1, G⟩, ⟨ℓ2, hℓ2, W⟩⟩
  refine ⟨min ℓ1 ℓ2, lt_min hℓ1 hℓ2, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨K1, G1⟩ := G ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_left _ _)) Nmax
  obtain ⟨K2, W1⟩ := W ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_right _ _)) Nmax
  refine ⟨max K1 K2, fun ρc hρ hρ' => ?_⟩
  obtain ⟨c1, hc1, η1, hη1, G2⟩ := G1 ρc hρ hρ'
  obtain ⟨c2, hc2, η2, hη2, W2⟩ := W1 ρc hρ hρ'
  refine ⟨min c1 c2, lt_min hc1 hc2, min η1 η2, lt_min hη1 hη2, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C1, hC1, ν01, G3⟩ := G2 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C2, hC2, ν02, W3⟩ := W2 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨C1 + C2, by positivity, max ν01 ν02, fun ν hν K hK Rf hRf ρ hF ε N hN s hs k1 hk1
    k2 hk2 x hx M hM uu huu t ht t' ht' hp => ?_⟩
  have hF1 : FamOKP b ν η1 ρ := famOKP_mono (by omega) (min_le_left _ _) hF
  have hF2 : FamOKP b ν η2 ρ := famOKP_mono (by omega) (min_le_right _ _) hF
  have hX : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hS : ∀ K' : ℕ, 0 ≤ ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
      cubeCarry b hb γ ((⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ : PCtx).lexp ℓ) K'
        (fun ω => (κ ω : ℕ)) :=
    fun K' => Finset.sum_nonneg fun κ _ => by unfold cubeCarry; positivity
  have hLr : ∀ K' : ℕ, 0 ≤ (((⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ : PCtx).L ℓ
      : ℕ) : ℝ) ^ ((K' : ℝ) * ρc) := fun K' => Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases hgap : PMCQ.IdGapNZ (⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ : PCtx) ρ ℓ k1
  · obtain ⟨K', h1, h2, h3⟩ := G3 ν (le_trans (le_max_left _ _) hν) K hK Rf hRf ρ hF1 ε N hN s
      hs k1 hk1 k2 hk2 x hx M hM uu huu t ht t' ht' hgap hp
    exact ⟨K', h1, h2.trans (le_max_left _ _), h3.trans (rhs_mono _ _ _ _ _ _ _ hC1
      (by linarith) (hLr K') (hS K') hX (min_le_left _ _))⟩
  · obtain ⟨K', h1, h2, h3⟩ := W3 ν (le_trans (le_max_right _ _) hν) K hK Rf hRf ρ hF2 ε N hN s
      hs k1 hk1 k2 hk2 x hx M hM uu huu t ht t' ht' hgap hp
    exact ⟨K', h1, h2.trans (le_max_right _ _), h3.trans (rhs_mono _ _ _ _ _ _ _ hC2
      (by linarith) (hLr K') (hS K') hX (min_le_right _ _))⟩


/-- **PROVED**: conversely `BlockDelMCPQ` gives the window node (so, for `u > 0`, the two are
equivalent: nothing is lost by the reduction). -/
theorem blockDelMCPQwin_of (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D q : ℕ) (u : ℝ)
    (h : BlockDelMCPQ b hb γ D q u) : BlockDelMCPQwin b hb γ D q u := by
  refine pregimeQU_mono h ?_
  rintro pp ⟨ℓ0, hℓ0, H⟩
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨Kmax, H1⟩ := H ℓ hℓ hℓ' Nmax
  refine ⟨Kmax, fun ρc hρ hρ' => ?_⟩
  obtain ⟨c, hc, η, hη, H2⟩ := H1 ρc hρ hρ'
  refine ⟨c, hc, η, hη, fun P hPd hlead CP hCP ν1 bands hbands => ?_⟩
  obtain ⟨C, hC, ν0, H3⟩ := H2 P hPd hlead CP hCP ν1 bands hbands
  exact ⟨C, hC, ν0, fun ν hν K hK Rf hRf ρ hF ε N hN s hs k1 hk1 k2 hk2 x hx M hM uu huu
    t ht t' ht' _ hp => H3 ν hν K hK Rf hRf ρ hF ε N hN s hs k1 hk1 k2 hk2 x hx M hM uu huu
      t ht t' ht' hp⟩

/-- **PROVED** (`u > 0`): the window part alone gives `BlockDelMCPQ`. -/
theorem blockDelMCPQ_of_win (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D q : ℕ) (u : ℝ) (hu : 0 < u)
    (hw : BlockDelMCPQwin b hb γ D q u) : BlockDelMCPQ b hb γ D q u :=
  blockDelMCPQ_of_gap_win b hb γ D q u (blockDelMCPQgap_holds b hb γ D q u hu) hw

/-- **PROVED**: the `d = 2` pair skeleton with open inputs `Eq9MCPQ` and the window node. -/
theorem mcPairQ_of_win (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ) (u : ℝ) (hu : 0 < u)
    (h9 : Eq9MCPQ b q u) (hw : BlockDelMCPQwin b hb γ 0 q u) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff → MCPair b P γ q u c η :=
  mcPairQ_of_two b hb γ hγ q u hu h9 (blockDelMCPQ_of_win b hb γ 0 q u hu hw)

end

end H4P.HL.UR.DC.IntMCPQ

#print axioms H4P.HL.UR.DC.IntMCPQ.PMCQ.not_IdGapNZ_of_small
#print axioms H4P.HL.UR.DC.IntMCPQ.blockDelMCPQ_of_gap_win
#print axioms H4P.HL.UR.DC.IntMCPQ.blockDelMCPQ_of_win
#print axioms H4P.HL.UR.DC.IntMCPQ.mcPairQ_of_win
#print axioms H4P.HL.UR.DC.IntMCPQ.PMCQ.kbox_window_of_small
#print axioms H4P.HL.UR.DC.IntMCPQ.blockDelMCPQwin_of
