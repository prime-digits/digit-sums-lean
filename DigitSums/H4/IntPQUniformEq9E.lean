import Mathlib
import DigitSums.H4.IntPQUniformEq9D
import DigitSums.H4.IntPQUniformEq4
import DigitSums.H4L.PQMixedHarm
import DigitSums.H4.IntPQC_eq5quad

/-!
# G2 pairs `d = 2`: the last per-test estimate and `pairEst_quad_uniform`

Ports of `claimPQ_eq5quad_holds` (`c1 = τ₀/2`, `τ₀ = min(1/2000, u/2)/κ`, `κ` from
`claimPQ_eq5quad_box`; the `k` threshold from `eq4_countPQU`), of `H4L.PQ.mixed_harm` (the
public proof of the open sub-lemma of `IntPQC_eq9.lean`; saving `min(θ_Y/8, c1/2, 1/2000)`,
`θ_Y = χ^{2H_max} η₁`, `H_max = ⌈4(3d+3)/Δ⌉`) and of `claimPQ_eq9_bnd_T3path`
(`min θ_h (θ_Y/1000)`), every exponent before `P`.

**Main result**: `H4.IntPQU.pairEst_quad_uniform`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPQU

open H4.Int H4.IntPQ H4.IntPU
open H4.IntP hiding claimP_eq4_Ico_sum claimP_eq4_R3 claimP_eq4_Xi claimP_eq4_e1 claimP_eq4_e2 claimP_eq4_e3 claimP_eq4_e4 claimP_eq4_hasse_eval claimP_eq4_kbox_card claimP_eq4_mono claimP_eq4_pc claimP_eq4_sum_pi5
open H4.IntQ (muQ BexQ)
open H4L.PQMH
noncomputable section

/-- `claimPQ_eq5quad`, uniform form: `c1` before the regime and before `P`. -/
def Eq5quadPQU (b d : ℕ) (u : ℝ) : Prop :=
  ∃ c1 : ℝ, 0 < c1 ∧
    PRegimeQU d (fun pp => ForPPU b d u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ∀ h : Fin (pcs ν K).H, ∀ j : Bool,
        ∀ p : ℕ, 2 * (pcs ν K).base.A ≤ p → p ≤ (pcs ν K).top →
        ∀ v : ℤ, v ≠ 0 → (|v| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (0.002 : ℝ) →
        ∀ n : (Fin (pcs ν K).H → ℕ) × ℕ → ℤ,
          (∀ α, (|n α| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (0.002 : ℝ)) →
        ∀ uu : Fin (pcs ν K).H → ℕ, (∀ i, uu i < (pcs ν K).base.R i) →
        ‖∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox, ∑ x ∈ Finset.range (pcs ν K).xN,
          ∑ M ∈ Q2.Mset (pcs ν K), (Q2.jw (pcs ν K) x M k1 k2 : ℂ) *
            Spec.e ((v : ℝ) * 2 * (P.leadingCoeff : ℝ) * (k1 : ℝ) ^ 2 *
                ((pcs ν K).base.q h M : ℝ) / (b : ℝ) ^ Q2.B (pcs ν K)
              + ∑ α ∈ ((pcs ν K).lab (kOf k1 k2 j)).monos h,
                  (n α : ℝ) * ((pcs ν K).lab (kOf k1 k2 j)).fco h M p
                    ((x : ℤ) + ∑ i : Fin (pcs ν K).H,
                      (if i < h then (pcs ν K).base.q i M * (uu i : ℤ) else 0)) α)‖
          ≤ C * ((b : ℝ) ^ ν) ^ (-c1)))

set_option maxHeartbeats 8000000 in
theorem eq5quadPQU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (u : ℝ) (hu : 0 < u) :
    Eq5quadPQU b d u := by
  obtain ⟨Cb, κ, hCb, hκ, Hbox⟩ := claimPQ_eq5quad_box
  have hmin : 0 < min (1 / 2000 : ℝ) (u / 2) := lt_min (by norm_num) (by linarith)
  set τ0 : ℝ := min (1 / 2000 : ℝ) (u / 2) / κ with hτ0def
  have hτ0 : 0 < τ0 := div_pos hmin hκ
  have hτκ : τ0 * κ = min (1 / 2000 : ℝ) (u / 2) := by
    rw [hτ0def]; field_simp
  refine ⟨τ0 / 2, by positivity, ?_⟩
  intro m E hE a0 c0 l' ha hc0
  have ha12 : ∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam d ≤ a0 s ∧ a0 s ≤ 2 * lam d :=
    fun s h0 h2 => ⟨(ha s h0 h2).1, (ha s h0 h2).2.1⟩
  obtain ⟨Cρ, hCρ, Hcount⟩ := eq4_countPQU b hb d hd u hu
  obtain ⟨k1, hk1⟩ := exists_pow_lt_of_lt_one (show 0 < τ0 / 8 / (Cρ + 1) by positivity)
    (show (1 / 10 : ℝ) < 1 by norm_num)
  refine ⟨max k1 1, fun k hk hl => ⟨1, one_pos, fun η1 _ _ => ⟨1, one_pos, fun χ _ _ => ?_⟩⟩⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  dsimp (config := { zeta := false, beta := false }) only [pwithCP] at hbands ⊢
  have hk1' : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hρk : Cρ * (1 / 10 : ℝ) ^ k ≤ τ0 / 8 := by
    have h1 : (1 / 10 : ℝ) ^ k ≤ (1 / 10) ^ k1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_trans (le_max_left _ _) hk)
    have h2 : (1 / 10 : ℝ) ^ k1 * (Cρ + 1) < τ0 / 8 := by
      rwa [lt_div_iff₀ (by positivity)] at hk1
    have h3 : (0 : ℝ) ≤ (1 / 10) ^ k := by positivity
    nlinarith
  set pp : PPrm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpp
  obtain ⟨ν2, hcnt⟩ := Hcount P rfl m E hE a0 ha12 CP k hk1' η1 χ ν1 bands hbands
  have hm1 : 1 ≤ m := hE.1
  have hlam : lam P.natDegree = 1 / 2000 := by unfold lam; rw [hd]; norm_num
  have hlam0 : 0 < lam P.natDegree := by rw [hlam]; norm_num
  set Δ0 : ℝ := 2 * lam P.natDegree / (m : ℝ) ^ k with hΔ0def
  have hΔ0 : 0 < Δ0 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    positivity
  set qv : ℝ := (b : ℝ) ^ (-(20 * Δ0)) with hqv
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hq0 : 0 ≤ qv := Real.rpow_nonneg (by linarith) _
  have hq1 : qv < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb1 (by linarith)
  obtain ⟨ν5, hν5⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 8 by norm_num) hq1
  set Hm : ℕ := ⌈4 * (3 * (P.natDegree : ℝ) + 3) / Δ0⌉₊ with hHm
  obtain ⟨νa, hνa⟩ := H4.Int.claim_eq5_large b hb τ0 hτ0 2
  obtain ⟨νb, hνb⟩ := H4.Int.claim_eq5_large b hb (u / 2) (by linarith) Cb
  obtain ⟨νc, hνc⟩ := H4.Int.claim_eq5_large b hb 0.0005 (by norm_num) Cb
  obtain ⟨νd, hνd⟩ := H4.Int.claim_eq5_large b hb 0.019 (by norm_num) 3
  obtain ⟨νe, hνe⟩ := H4.Int.claim_eq5_large b hb 0.0245 (by norm_num)
    (4 * (2 * (P.coeff 2 : ℝ) + 1))
  obtain ⟨νf, hνf⟩ := H4.Int.claim_eq5_large b hb 0.75 (by norm_num)
    (16 * (b : ℝ) * (P.coeff 2 : ℝ) * ((Hm : ℝ) + 1))
  refine ⟨1, zero_le_one, max (max (max ν1 ν2) (max ν5 (max CP 1000)))
    (max (max νa νb) (max (max νc νd) (max νe νf))), ?_⟩
  intro ν hν K hK h j p hp _ v hv hv' n hn uu _
  simp only [max_le_iff] at hν
  obtain ⟨⟨⟨hν1, hν2⟩, hν5', hνCP, hν1000⟩, ⟨hνa', hνb'⟩, ⟨hνc', hνd'⟩, hνe', hνf'⟩ := hν
  set pc : PCtx := ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ with hpc
  have hB : BandsOKP P (pp.at b ν K) ν (tv b ν K) (bands ν K) := hbands ν hν1 K hK
  have hνone : 1 ≤ ν := by omega
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  obtain ⟨ht0, ht2⟩ := tv_bounds hb hνone hK1 hK.2
  have hY1 : 1 ≤ pc.Xr := pc.base.claim_eq4_Xr_ge_one hb
  have hX0 : 0 < pc.Xr := by linarith
  -- tent widths are small
  have hσ : ∀ τ : Q2.activeP pc, claimPQ_eq5quad_sg pc τ ≤ 1 / 2 := by
    intro τ
    have h2 : (2 : ℝ) ≤ τ.1.1 := by
      exact_mod_cast (pc.base.claim_eq4_mem_slots (Finset.mem_filter.mp τ.2).1).1
    have h3 : (0 : ℝ) ≤ τ.1.2.1 := Nat.cast_nonneg _
    have hle : pc.base.sig τ.1 ≤ pc.Xr ^ (-(20 * Δ0)) := by
      unfold Ctx.sig
      apply Real.rpow_le_rpow_of_exponent_le hY1
      have : pc.base.Δ = Δ0 := rfl
      rw [this]; nlinarith
    have hXq : pc.Xr ^ (-(20 * Δ0)) = qv ^ ν := by
      show ((b : ℝ) ^ ν) ^ (-(20 * Δ0)) = _
      rw [hqv, ← Real.rpow_natCast ((b : ℝ) ^ _), ← Real.rpow_natCast (b : ℝ) ν,
        ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith), mul_comm]
    have hqν : qv ^ ν ≤ qv ^ ν5 := pow_le_pow_of_le_one hq0 hq1.le hν5'
    have hs0 := (pc.base.claim_eq4_sig_pos hb τ.1).le
    show 1 * pc.base.sig τ.1 ≤ 1 / 2
    nlinarith
  -- Fourier mass
  have hmass : claimP_eq4_mass (claimPQ_eq5quad_sg pc) ≤ pc.Xr ^ (τ0 / 8) := by
    refine (claimPQ_eq5quad_mass_le pc hb).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le hY1
    exact (hcnt ν hν2 K hK).trans hρk
  -- band data
  have hH : pc.H ≤ Hm :=
    claimPQ_eq5quad_Hbound P hd (pp.at b ν K) hm1 ν (tv b ν K) ht0 ht2 (bands ν K) hB hνCP hνone
  have hah : (pc.bd.a h : ℝ) ≤ 0.0015 * pc.ν := by
    have hat := ha12 (tv b ν K) ht0 ht2
    have := claimPQ_eq5quad_a_le P (pp.at b ν K) ν (bands ν K) hE hat.1 hat.2 (tv b ν K) hB h h.2
    rw [hlam] at this
    show ((bands ν K).a h : ℝ) ≤ 0.0015 * ν
    linarith
  -- sizes
  have hpow : (pc.Xr ^ τ0) ^ κ = pc.Xr ^ (min (1 / 2000 : ℝ) (u / 2)) := by
    rw [← Real.rpow_mul hX0.le, hτκ]
  have hmon : ∀ a b' : ℝ, a ≤ b' → pc.Xr ^ a ≤ pc.Xr ^ b' := fun a b' hab =>
    Real.rpow_le_rpow_of_exponent_le hY1 hab
  have hCbc : Cb ≤ pc.Xr ^ (0.0005 : ℝ) := hνc ν hνc'
  have hCbu : Cb ≤ pc.Xr ^ (u / 2) := hνb ν hνb'
  have hCT1 : Cb * (pc.Xr ^ τ0) ^ κ ≤ pc.Xr ^ (0.001 : ℝ) := by
    rw [hpow]
    have h1 : pc.Xr ^ (min (1 / 2000 : ℝ) (u / 2)) ≤ pc.Xr ^ (0.0005 : ℝ) :=
      hmon _ _ ((min_le_left _ _).trans (by norm_num))
    have h2 : pc.Xr ^ (0.0005 : ℝ) * pc.Xr ^ (0.0005 : ℝ) = pc.Xr ^ (0.001 : ℝ) := by
      rw [← Real.rpow_add hX0]; norm_num
    rw [← h2]
    exact mul_le_mul hCbc h1 (by positivity) (by positivity)
  have hCTu : Cb * (pc.Xr ^ τ0) ^ κ ≤ pc.Xr ^ u := by
    rw [hpow]
    have h1 : pc.Xr ^ (min (1 / 2000 : ℝ) (u / 2)) ≤ pc.Xr ^ (u / 2) :=
      hmon _ _ (min_le_right _ _)
    have h2 : pc.Xr ^ (u / 2) * pc.Xr ^ (u / 2) = pc.Xr ^ u := by
      rw [← Real.rpow_add hX0]; ring_nf
    rw [← h2]
    exact mul_le_mul hCbu h1 (by positivity) (by positivity)
  have hscale := claimPQ_eq5quad_scale pc hb hd hlead hK1 u hK.1 hσ τ0 hτ0 hmass Cb κ hCb hκ
    Hbox (hνa ν hνa') hCT1 hCTu Hm hH hν1000 (hνd ν hνd') (hνe ν hνe') (hνf ν hνf') h hah j p hp
    v hv hv' n hn uu
  rw [one_mul]
  exact hscale

/-- the small-parameter facts for the mixed harmonics (uniform form of
`H4L.PQ.mixed_harm_params`), given `c1`. -/
theorem mixed_harm_paramsQU (d : ℕ) (c1 : ℝ) (hc1 : 0 < c1) :
    PRegimeQU d (fun pp => 0 < pp.η1 ∧ pp.η1 ≤ c1 ∧ pp.η1 ≤ 1 / 1000 ∧ 0 < pp.χ ∧ pp.χ ≤ 1 ∧
      HaightOK d pp.m pp.E ∧
      pp.χ * ((2 : ℝ) ^ (⌈4 * (3 * (d : ℝ) + 3) / (2 * lam d /
          (pp.m : ℝ) ^ pp.k)⌉₊ + 1) *
        ((⌈4 * (3 * (d : ℝ) + 3) / (2 * lam d /
          (pp.m : ℝ) ^ pp.k)⌉₊ : ℝ) + 5)) ≤ 1 / 64) := by
  intro m E hE a0 c0 l' ha hc0
  refine ⟨0, fun k _ _ => ⟨min c1 (1 / 1000), lt_min hc1 (by norm_num), fun η1 h1 h2 => ?_⟩⟩
  set Hm : ℕ := ⌈4 * (3 * (d : ℝ) + 3) / (2 * lam d / (m : ℝ) ^ k)⌉₊ with hHm
  have hA : (0 : ℝ) < (2 : ℝ) ^ (Hm + 1) * ((Hm : ℝ) + 5) := by positivity
  refine ⟨min 1 (1 / (64 * ((2 : ℝ) ^ (Hm + 1) * ((Hm : ℝ) + 5)))), lt_min one_pos (by positivity),
    fun χ h3 h4 => ⟨h1, (h2.trans_le (min_le_left _ _)).le, (h2.trans_le (min_le_right _ _)).le,
      h3, (h4.trans_le (min_le_left _ _)).le, hE, ?_⟩⟩
  have h5 : χ ≤ 1 / (64 * ((2 : ℝ) ^ (Hm + 1) * ((Hm : ℝ) + 5))) :=
    (h4.trans_le (min_le_right _ _)).le
  show χ * ((2 : ℝ) ^ (Hm + 1) * ((Hm : ℝ) + 5)) ≤ 1 / 64
  rw [le_div_iff₀ (by positivity)] at h5
  linarith

/-- `claimPQ_eq9_mixed_harm` (`H4.IntPQ.MixedHarm`), uniform form: `θ`, `ℓ1` before `P`. -/
def HarmQU (b d : ℕ) (u : ℝ) : Prop :=
  PRegimeQU d (fun pp => ∃ θ : ℝ, 0 < θ ∧ ∃ ℓ1 : ℝ, 0 < ℓ1 ∧
    ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ1 → ∀ Nmax : ℕ, ForPPU b d u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ K, Kok b u ν K → ∀ N ≤ Nmax, ∀ s : PSched (pcs ν K).H N, (pcs ν K).SchedOKP s →
        ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ ((pcs ν K).L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
        |n| ≤ ((pcs ν K).L ℓ : ℤ) ^ 100 → ∀ v ∈ H4.IntQ.C2.endpts (pcs ν K).base ℓ, ∀ i : Bool,
        ∀ ω : Fin N → Bool, (ω ≠ fun _ => false) → ∀ m : ℤ, m ≠ 0 →
        (|m| : ℝ) ≤ ((pcs ν K).base.Y : ℝ) ^ (0.001 : ℝ) →
          claimPQ_eq9_hsum (pcs ν K) s l n v i ω m ≤ C * (pcs ν K).Xr ^ (-θ)))

set_option maxHeartbeats 8000000 in
theorem harmQU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (u : ℝ) (hu : 0 < u) :
    HarmQU b d u := by
  obtain ⟨c1, hc1, H5⟩ := eq5quadPQU_holds b hb d hd u hu
  have H := pregimeQU_and H5 (pregimeQU_and (massPQU_holds b hb d hd u hu)
    (mixed_harm_paramsQU d c1 hc1))
  refine pregimeQU_mono H ?_
  rintro pp ⟨hE5, ⟨cm, hcm, hMs⟩, hη1, hηc, hη', hχ, hχ1, hE, hχs⟩
  set Hmax : ℕ := ⌈4 * (3 * (d : ℝ) + 3) / (2 * lam d / (pp.m : ℝ) ^ pp.k)⌉₊ with hHmax
  have hm1 : 1 ≤ pp.m := hE.1
  set θY : ℝ := pp.χ ^ (2 * Hmax) * pp.η1 with hθYdef
  have hθY : 0 < θY := by positivity
  set cs : ℝ := pp.χ ^ (2 * Hmax + 1) * pp.η1 with hcs
  have hcs0 : 0 < cs := by positivity
  set θ : ℝ := min (min (θY / 8) (c1 / 2)) (1 / 2000) with hθdef
  have hθ : 0 < θ := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  refine ⟨θ, hθ, 1 / 100000, by norm_num, fun ℓ hℓ hℓ1 Nmax => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C5, hC5, ν5, h5b⟩ := hE5 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cm, hCm, νm, hmass⟩ := hMs P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  set A1 : ℝ := (10 : ℝ) ^ (2 ^ (Hmax + 1) + 1) with hA1
  set C : ℝ := A1 * (4 * (1 + Cm) + 4 * C5) + (1 + Cm) * (A1 * (16 + 2 * ((2 : ℝ) ^ (Hmax + 1)))) +
    (1 + Cm) * (4 + 2 * (Nmax : ℝ)) with hCdef
  have hC0 : 0 ≤ C := by positivity
  obtain ⟨νa, hνa⟩ := claimP_high_bands_deleted_tend b hb (θY / 2) (by positivity) 2
  obtain ⟨νb, hνb⟩ := claimP_high_bands_deleted_tend b hb (1 / 1000) (by norm_num) 2
  set ν0 : ℕ := ν1 + ν5 + νm + CP + 1 + ⌈2 / cs⌉₊ + νa + νb with hν0
  refine ⟨C, hC0, ν0, fun ν hν K hK N hN s hs l n hl1 hl2 hn1 hn2 v hv i ω hω m hm hmY => ?_⟩
  have hν1 : ν1 ≤ ν := by omega
  have hνone : 1 ≤ ν := by omega
  have hνCP : CP ≤ ν := by omega
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  have hB : BandsOKP pc.P pc.pr pc.ν pc.t pc.bd := hbands ν hν1 K hK
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  obtain ⟨ht0, ht2⟩ := tv_bounds hb hνone hK1 hK.2
  have hH : pc.H ≤ Hmax :=
    claimPQ_high_bands_deleted_Hbound P (by omega) ((pwithCP pp CP).at b ν K) hm1 ν (tv b ν K) ht0 ht2
      (bands ν K) hB hνCP hνone
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hX1 : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ hb1.le
  -- mass
  have hmF : mF pc ≤ 1 + Cm := by
    have h := (hmass ν (by omega) K hK).1
    have hp : ((b : ℝ) ^ ν) ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have h' : mF pc - 1 ≤ Cm * ((b : ℝ) ^ ν) ^ (-cm) := (le_abs_self _).trans h
    have : Cm * ((b : ℝ) ^ ν) ^ (-cm) ≤ Cm := by
      calc Cm * ((b : ℝ) ^ ν) ^ (-cm) ≤ Cm * 1 := mul_le_mul_of_nonneg_left hp hCm
        _ = Cm := mul_one _
    linarith
  -- eq5quad at this scale
  have H5at : Eq5At pc c1 C5 := fun h j p hp1 hp2 v' hv' hv'' n' hn' uu huu =>
    h5b ν (by omega) K hK h j p hp1 hp2 v' hv' hv'' n' hn' uu huu
  -- η-facts
  have hχle : ∀ e1 e2 : ℕ, e1 ≤ e2 → pp.χ ^ e2 ≤ pp.χ ^ e1 := fun e1 e2 he =>
    pow_le_pow_of_le_one hχ.le hχ1 he
  have hθη : ∀ hh : Fin pc.base.H, θY ≤ pc.base.η hh := by
    intro hh
    have hh' : (hh : ℕ) < Hmax := lt_of_lt_of_le hh.2 hH
    show pp.χ ^ (2 * Hmax) * pp.η1 ≤ pp.χ ^ (2 * (hh : ℕ)) * pp.η1
    exact mul_le_mul_of_nonneg_right (hχle _ _ (by omega)) hη1.le
  have hwd : ∀ hh : Fin pc.base.H, 1 ≤ 4 * pc.base.wd hh := by
    intro hh
    have hh' : (hh : ℕ) < Hmax := lt_of_lt_of_le hh.2 hH
    have hcsle : cs ≤ pp.χ * (pp.χ ^ (2 * (hh : ℕ)) * pp.η1) := by
      show pp.χ ^ (2 * Hmax + 1) * pp.η1 ≤ pp.χ * (pp.χ ^ (2 * (hh : ℕ)) * pp.η1)
      rw [← mul_assoc, ← pow_succ']
      exact mul_le_mul_of_nonneg_right (hχle _ _ (by omega)) hη1.le
    have hνc : 2 / cs ≤ (ν : ℝ) := by
      have := Nat.le_ceil (2 / cs)
      have h2 : ((⌈2 / cs⌉₊ : ℕ) : ℝ) ≤ ν := by exact_mod_cast (show ⌈2 / cs⌉₊ ≤ ν by omega)
      linarith
    have h2 : 2 ≤ cs * ν := by
      rw [div_le_iff₀ hcs0] at hνc
      linarith
    show 1 ≤ 4 * (pp.χ * (pp.χ ^ (2 * (hh : ℕ)) * pp.η1) * ν)
    have : cs * ν ≤ pp.χ * (pp.χ ^ (2 * (hh : ℕ)) * pp.η1) * ν :=
      mul_le_mul_of_nonneg_right hcsle (by positivity)
    linarith
  have hX2 : 2 ≤ pc.Xr ^ (θY / 2) := hνa ν (by omega)
  have hX3 : 2 ≤ pc.Xr ^ (1 / 1000 : ℝ) := hνb ν (by omega)
  have hsb := scale_bound pc hd hb hK1 hνone hη1 hη' hχ hχ1 Hmax hH hχs c1 C5 Cm θY hc1 hC5 hCm
    hθY hηc H5at hmF hθη hX2 hX3 hwd hB ℓ hℓ (by linarith) Nmax N hN s hs l n hl1 hl2 v i ω hω m
    hm hmY
  exact hsb

set_option maxHeartbeats 4000000 in
theorem t3pathQU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (u : ℝ) (hu : 0 < u) :
    EstQU b d u claimPQ_eq9_F5 := by
  refine pregimeQU_mono (pregimeQU_and (harmQU_holds b hb d hd u hu)
    (pregimeQU_and (massPQU_holds b hb d hd u hu) (lGrowthPQU_holds b hb d hd u hu))) ?_
  rintro pp ⟨⟨θh, hθh, ℓ1, hℓ1, HH⟩, ⟨cm, hcm, Hm0⟩, hLg⟩
  obtain ⟨θY, hθY, HY0⟩ := hLg 1 one_pos
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb (0.249 * θY) (by positivity) 16
  refine ⟨min θh (0.001 * θY), lt_min hθh (by positivity), ℓ1, hℓ1, fun ℓ hℓ hℓ' Nmax => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, νh, HC⟩ := HH ℓ hℓ hℓ' Nmax P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cm, hCm, νm, Hm⟩ := Hm0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νY, HY⟩ := HY0 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨4 * (1 + Cm) + 4 * C, by positivity, max (max νh νm) (max νY (max n2 1)),
    fun ν hν K hK N hN s hs l n hl1 hl2 hn1 hn2 v hv i ω => ?_⟩
  have hνh : νh ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνm : νm ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνY : νY ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hn2' : n2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hν
  have hν1 : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hν
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1' : (1 : ℝ) < X := one_lt_pow₀ hb1 (by omega)
  have hX1 : (1 : ℝ) ≤ X := hX1'.le
  have hX0 : (0 : ℝ) < X := by linarith
  have hRHS0 : 0 ≤ (4 * (1 + Cm) + 4 * C) * X ^ (-min θh (0.001 * θY)) := by positivity
  by_cases hω : ω = fun _ => false
  · exact (claimPQ_eq9_smass_true pc s _ fun _ _ _ _ _ _ _ => Or.inl hω).trans hRHS0
  have hY : X ^ θY ≤ (pc.base.Y : ℝ) := by
    have h1 : X ^ θY ≤ (pc.L 1 : ℝ) := HY ν hνY K hK
    have h2 := claim_eq9_L_le_Y pc.base hb
    have h3 : 1 < X ^ θY := Real.one_lt_rpow hX1' hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (pc.base.Y : ℝ) < X ^ θY := max_lt h3 hlt
    have : (pc.L 1 : ℝ) ≤ max 1 (pc.base.Y : ℝ) := h2
    linarith
  have hY0 : (0 : ℝ) < pc.base.Y := lt_of_lt_of_le (by positivity) hY
  have hY1 : (1 : ℝ) ≤ pc.base.Y := le_trans (Real.one_le_rpow hX1 hθY.le) hY
  set Hn : ℕ := ⌊(pc.base.Y : ℝ) ^ (0.001 : ℝ)⌋₊ with hHn
  have hYa : (1 : ℝ) ≤ (pc.base.Y : ℝ) ^ (0.001 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
  have hHle : (Hn : ℝ) ≤ (pc.base.Y : ℝ) ^ (0.001 : ℝ) := Nat.floor_le (by positivity)
  have hHlt : (pc.base.Y : ℝ) ^ (0.001 : ℝ) < Hn + 1 := Nat.lt_floor_add_one _
  have hδ : claimPQ_eq9_Yq pc ≤ 1 / (8 * ((Hn : ℝ) + 1)) := by
    have h16 : (16 : ℝ) ≤ (pc.base.Y : ℝ) ^ (0.249 : ℝ) := by
      have := H2 ν hn2'
      calc (16 : ℝ) ≤ X ^ (0.249 * θY) := this
        _ = (X ^ θY) ^ (0.249 : ℝ) := by rw [← Real.rpow_mul hX0.le]; ring_nf
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hY (by norm_num)
    have hH1 : (Hn : ℝ) + 1 ≤ 2 * (pc.base.Y : ℝ) ^ (0.001 : ℝ) := by linarith
    have hsplit : (pc.base.Y : ℝ) ^ (0.25 : ℝ) =
        (pc.base.Y : ℝ) ^ (0.249 : ℝ) * (pc.base.Y : ℝ) ^ (0.001 : ℝ) := by
      rw [← Real.rpow_add hY0]; norm_num
    have hq : claimPQ_eq9_Yq pc = ((pc.base.Y : ℝ) ^ (0.25 : ℝ))⁻¹ := by
      unfold claimPQ_eq9_Yq; rw [Real.rpow_neg hY0.le]; norm_num
    rw [hq, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul,
      hsplit]
    have hp : 0 < (pc.base.Y : ℝ) ^ (0.001 : ℝ) := by positivity
    nlinarith
  set θs : ℕ → ℕ → ℤ → ℕ → (Fin pc.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℝ :=
    fun k1 k2 x M u t t' => claimPQ_eq9_mphase pc s x M k1 k2 u t t' l n v i ω with hθs
  have h1 := claimPQ_eq9_smass_anti pc s
    (fun k1 k2 x M u t t' => claimPQ_eq9_Yq pc ≤ dist1 (θs k1 k2 x M u t t'))
    (fun k1 k2 x M u t t' => (ω = fun _ => false) ∨ claimPQ_eq9_T3 pc s x M k1 k2 u t t' l n v i ω)
    (fun k1 k2 x M u t t' h => Or.inr (Or.inr h))
  set PS := pc.kbox ×ˢ (pc.kbox ×ˢ (pc.xret ×ˢ (Q2.Mset pc ×ˢ (pc.base.ubox ×ˢ
      (pc.tbox s ×ˢ pc.tbox s))))) with hPS
  set wp : ℕ × ℕ × ℕ × ℕ × (Fin pc.base.H → ℕ) × (Fin N → ℕ) × (Fin N → ℕ) → ℝ :=
    fun p => Q2.lawW pc s p.2.2.1 p.2.2.2.1 p.1 p.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2
    with hwp
  set θp : ℕ × ℕ × ℕ × ℕ × (Fin pc.base.H → ℕ) × (Fin N → ℕ) × (Fin N → ℕ) → ℝ :=
    fun p => θs p.1 p.2.1 (p.2.2.1 : ℤ) p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2
    with hθp
  have h2 : claimPQ_eq9_smass pc s
      (fun k1 k2 x M u t t' => claimPQ_eq9_Yq pc ≤ dist1 (θs k1 k2 x M u t t')) ≤
      ∑ p ∈ PS, (if claimPQ_eq9_Yq pc < dist1 (θp p) then 0 else wp p) := by
    rw [hPS, claimPQ_eq9_flat pc s (fun k1 k2 x M u t t' =>
      if claimPQ_eq9_Yq pc < dist1 (θs k1 k2 (x : ℤ) M u t t') then 0
      else Q2.lawW pc s x M k1 k2 u t t')]
    unfold claimPQ_eq9_smass
    refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ =>
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => Finset.sum_le_sum fun u _ =>
      Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ => ?_
    have hw := Q2.lawW_nonneg pc s (x : ℤ) M k1 k2 u t t'
    by_cases ha : claimPQ_eq9_Yq pc ≤ dist1 (θs k1 k2 (x : ℤ) M u t t')
    · rw [if_pos ha]; split_ifs <;> linarith
    · rw [if_neg ha, if_neg (fun h => ha h.le)]
  have hε : ∀ m : ℤ, m ≠ 0 → |m| ≤ Hn →
      ‖∑ p ∈ PS, (wp p : ℂ) * DigitSums.ErdosTuran.e (m * θp p)‖ ≤ C * X ^ (-θh) := by
    intro m hm hmH
    have hmY : (|m| : ℝ) ≤ (pc.base.Y : ℝ) ^ (0.001 : ℝ) := by
      have : (|m| : ℝ) ≤ (Hn : ℝ) := by exact_mod_cast hmH
      linarith
    have := HC ν hνh K hK N hN s hs l n hl1 hl2 hn1 hn2 v hv i ω hω m hm hmY
    refine le_of_eq_of_le ?_ this
    unfold claimPQ_eq9_hsum
    rw [hPS, claimPQ_eq9_flat pc s (fun k1 k2 x M u t t' =>
      ((Q2.lawW pc s x M k1 k2 u t t' : ℝ) : ℂ) *
        DigitSums.ErdosTuran.e (m * θs k1 k2 (x : ℤ) M u t t'))]
    simp only [H4.pac_e_eq, hθs]
    rfl
  have hfej := claim_eq9_fejer PS wp (fun p => Q2.lawW_nonneg pc s _ _ _ _ _ _ _) θp Hn
    (claimPQ_eq9_Yq pc) hδ (C * X ^ (-θh)) (by positivity) hε
  have hW : ∑ p ∈ PS, wp p ≤ 1 + Cm := by
    have e : ∑ p ∈ PS, wp p = Q2.lawMass pc s := by
      rw [hPS, claimPQ_eq9_flat pc s (fun k1 k2 x M u t t' => Q2.lawW pc s x M k1 k2 u t t')]; rfl
    rw [e]
    refine (claimPQ_eq9_lawMass_le pc s hs).trans ?_
    have hjw0 : ∀ (x : ℤ) M k1 k2, 0 ≤ Q2.jw pc x M k1 k2 := fun x M k1 k2 => Q2.jw_nonneg pc x M k1 k2
    have hm1 : |∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 - 1| ≤ Cm * X ^ (-cm) := (Hm ν hνm K hK).1
    have hsub : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc,
        Q2.jw pc x M k1 k2 ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 := by
      refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
        Finset.sum_nonneg fun M _ => hjw0 _ _ _ _
      intro x hx
      have : 2 * pc.b * pc.Xn ≤ pc.xN := by unfold PCtx.xN; nlinarith
      simp only [PCtx.xret, Finset.mem_Ico, Finset.mem_range] at hx ⊢
      omega
    have hXc : X ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have := le_abs_self (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 - 1)
    have : Cm * X ^ (-cm) ≤ Cm := mul_le_of_le_one_right hCm hXc
    linarith
  have hHX : X ^ (0.001 * θY) ≤ (Hn : ℝ) + 1 := by
    calc X ^ (0.001 * θY) = (X ^ θY) ^ (0.001 : ℝ) := by rw [← Real.rpow_mul hX0.le]; ring_nf
      _ ≤ (pc.base.Y : ℝ) ^ (0.001 : ℝ) := Real.rpow_le_rpow (by positivity) hY (by norm_num)
      _ ≤ _ := hHlt.le
  have hW0 : 0 ≤ ∑ p ∈ PS, wp p := Finset.sum_nonneg fun p _ => Q2.lawW_nonneg pc s _ _ _ _ _ _ _
  have hfirst : 4 * (∑ p ∈ PS, wp p) / ((Hn : ℝ) + 1) ≤ 4 * (1 + Cm) * X ^ (-(0.001 * θY)) := by
    rw [Real.rpow_neg hX0.le, div_le_iff₀ (by positivity)]
    have hp : 0 < X ^ (0.001 * θY) := by positivity
    calc 4 * (∑ p ∈ PS, wp p) ≤ 4 * (1 + Cm) := by linarith
      _ = 4 * (1 + Cm) * ((X ^ (0.001 * θY))⁻¹ * X ^ (0.001 * θY)) := by
          rw [inv_mul_cancel₀ hp.ne']; ring
      _ ≤ 4 * (1 + Cm) * (X ^ (0.001 * θY))⁻¹ * ((Hn : ℝ) + 1) := by
          rw [← mul_assoc]; gcongr
  have hpow : ∀ e, min θh (0.001 * θY) ≤ e → X ^ (-e) ≤ X ^ (-min θh (0.001 * θY)) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have a1 := mul_le_mul_of_nonneg_left (hpow _ (min_le_right _ _))
    (by positivity : (0 : ℝ) ≤ 4 * (1 + Cm))
  have a2 := mul_le_mul_of_nonneg_left (hpow _ (min_le_left _ _))
    (by positivity : (0 : ℝ) ≤ 4 * C)
  change claimPQ_eq9_F5 pc ℓ N s l n v i ω ≤ (4 * (1 + Cm) + 4 * C) * X ^ (-min θh (0.001 * θY))
  refine le_trans h1 (le_trans h2 (le_trans hfej ?_))
  nlinarith

/-- **G2 for the pair family in degree 2 (PROVED)**: Paper 4's pair estimate for `d = 2`, one
`D`, with the saving `c` chosen before `P`. -/
theorem pairEst_quad_uniform (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (u : ℝ) (hu : 0 < u) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff →
      PairEstC b P γ u D c :=
  pairEst_quad_uniform_of_T3path b hb γ hγ u hu D (t3pathQU b hb 2 rfl u hu)

/-- check: the uniform statement gives the public `H4.PairEst` for every quadratic `P`. -/
theorem pairEst_quad_of_uniform (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (u : ℝ)
    (hu : 0 < u) : H4.PairEst b P γ u :=
  pairEst_of_uniform b 2 γ u (fun D => pairEst_quad_uniform b hb γ hγ u hu D) P hd hlead

end

end H4.IntPQU

#print axioms H4.IntPQU.eq5quadPQU_holds
#print axioms H4.IntPQU.mixed_harm_paramsQU
#print axioms H4.IntPQU.harmQU_holds
#print axioms H4.IntPQU.t3pathQU
#print axioms H4.IntPQU.pairEst_quad_uniform
#print axioms H4.IntPQU.pairEst_quad_of_uniform
