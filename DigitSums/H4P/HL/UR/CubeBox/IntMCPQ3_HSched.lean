import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_HSched
import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ3_High
import DigitSums.H4.IntPQC_high_bands_deleted

/-!
# App. G, pairs in degree `d = 2` (IntMCPQ3): `HSchedMCPQ` PROVED

The one-context schedule `IntMCPD.PH.schedPP_exists` is degree-free (bands `BandsOKP`, `Dl`); at
`d = 2` the band count is the public `claimPQ_high_bands_deleted_Hbound` (`1 ≤ deg P`), and the
small parameters come from `paramsQU2` (the `paramsUP` proof over `PRegimeQU 2`).

**`hSchedMCPQ_holds : HSchedMCPQ b q u`** (`b ≥ 2`, `u > 0`; `Nmax = Bk (Kn · 2·2^q) Hmax`
before `P`).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPQ

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU H4.IntPQ H4.IntPQU

noncomputable section

/-- the small-parameter facts used by the schedule, over `PRegimeQU 2`. -/
theorem paramsQU2 :
    PRegimeQU 2 (fun pp => 0 < pp.η1 ∧ pp.η1 ≤ 2 * lam 2 / (pp.m : ℝ) ^ pp.k / 80 ∧
      0 < pp.χ ∧ pp.χ ≤ 1 ∧ HaightOK 2 pp.m pp.E) := by
  intro m E hE a0 c0 l' ha hc0
  have hm : (0 : ℝ) < m := by exact_mod_cast hE.1
  refine ⟨0, fun k _ _ => ⟨2 * lam 2 / (m : ℝ) ^ k / 80, ?_,
    fun η1 h1 h2 => ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h2.le, h3, h4.le, hE⟩⟩⟩⟩
  have : 0 < lam 2 := by unfold lam; positivity
  positivity

set_option maxHeartbeats 4000000 in
/-- **`HSchedMCPQ` PROVED** (`b ≥ 2`, `u > 0`). -/
theorem hSchedMCPQ_holds (b : ℕ) (hb : 2 ≤ b) (q : ℕ) (u : ℝ) (hu : 0 < u) :
    HSchedMCPQ b q u := by
  refine pregimeQU_mono paramsQU2 ?_
  rintro pp ⟨hη1, hηΔ, hχ, hχ1, hE⟩
  have hm1 : (1 : ℝ) ≤ pp.m := by exact_mod_cast hE.1
  set Δ : ℝ := 2 * lam 2 / (pp.m : ℝ) ^ pp.k with hΔdef
  have hΔ : 0 < Δ := by rw [hΔdef]; unfold lam; positivity
  set Hmax : ℕ := ⌈4 * (3 * ((2 : ℕ) : ℝ) + 3) / Δ⌉₊ with hHmax
  set cs : ℝ := pp.χ ^ (2 * Hmax + 1) * pp.η1 with hcs
  have hcs0 : 0 < cs := by positivity
  set Kn : ℕ := ⌈3 * Δ / cs⌉₊ with hKn
  refine ⟨claim_high_bands_deleted_Bk (Kn * Fintype.card (Bool × (Fin q → Bool))) Hmax, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  refine ⟨ν1 + CP + 1 + ⌈2 / cs⌉₊ + (⌈80 / (19 * Δ)⌉₊ + 1), fun ν hν K hK => ?_⟩
  have hν1 : ν1 ≤ ν := by omega
  have hνone : 1 ≤ ν := by omega
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  have hB : BandsOKP pc.P pc.pr pc.ν pc.t pc.bd := hbands ν hν1 K hK
  obtain ⟨ht0, ht2⟩ := tv_bounds hb hνone (Kok_one_le hb hu hK) hK.2
  have hDl : Dl pc.P.natDegree pc.pr = Δ := by
    show Dl P.natDegree _ = Δ
    rw [hPd]; rfl
  have hH : pc.H ≤ Hmax := by
    have := claimPQ_high_bands_deleted_Hbound P (by omega) ((pwithCP pp CP).at b ν K) hE.1 ν
      (tv b ν K) ht0 ht2 (bands ν K) hB (by show CP ≤ ν; omega) hνone
    have e : Dl P.natDegree ((pwithCP pp CP).at b ν K) = Δ := hDl
    rw [e, hPd] at this
    exact this
  have hνcs : 2 / (pc.pr.χ ^ (2 * Hmax + 1) * pc.pr.η1) ≤ pc.ν := by
    have := Nat.le_ceil (2 / cs)
    have h2 : ((⌈2 / cs⌉₊ : ℕ) : ℝ) ≤ ν := by exact_mod_cast (show ⌈2 / cs⌉₊ ≤ ν by omega)
    show 2 / cs ≤ (ν : ℝ)
    linarith
  have hνd : 80 / (19 * Dl pc.P.natDegree pc.pr) < pc.ν := by
    rw [hDl]
    have := Nat.le_ceil (80 / (19 * Δ))
    have h2 : ((⌈80 / (19 * Δ)⌉₊ : ℕ) : ℝ) + 1 ≤ ν := by
      exact_mod_cast (show ⌈80 / (19 * Δ)⌉₊ + 1 ≤ ν by omega)
    show 80 / (19 * Δ) < (ν : ℝ)
    linarith
  have hηΔ' : pc.pr.η1 ≤ Dl pc.P.natDegree pc.pr / 80 := by rw [hDl]; exact hηΔ
  have hΔ' : 0 < Dl pc.P.natDegree pc.pr := by rw [hDl]; exact hΔ
  have := IntMCPD.PH.schedPP_exists pc q Hmax hH hB hη1 hηΔ' hχ hχ1 hΔ' hνcs hνd
  rw [hDl] at this
  exact this

end

end H4P.HL.UR.DC.IntMCPQ

#print axioms H4P.HL.UR.DC.IntMCPQ.hSchedMCPQ_holds
