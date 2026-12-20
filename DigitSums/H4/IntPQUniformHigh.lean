import Mathlib
import DigitSums.H4.IntPQUniformGuard
import DigitSums.H4.IntPQUniformEq6
import DigitSums.H4.IntPQUniformSamp
import DigitSums.H4.IntPQC_high_bands_deleted

/-!
# G2 pairs `d = 2`: `claimPQ_high_bands_deleted` with `p`, `Nmax` and the saving before `P`

Port of `claimPQ_high_bands_deleted_of`: `c4 = min c40 c40' / 2` (guard, Cauchy step),
`H_max = ⌈4(3d+3)/Δ⌉`, `Nmax = Bk(2⌈3Δ/c_s⌉, H_max)`, `p = 2^Nmax`, saving `min c_g (η_s/2)`,
all before `P`; `C_P`, `r0` (from `P`) and the mass/guard constants enter after `P`.
Conclusion: `pairEst_quad_uniform_of_eq9_blockDel`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPQU

open H4.Int H4.IntPQ H4.IntPU
open H4.IntP hiding claimP_eq4_Ico_sum claimP_eq4_R3 claimP_eq4_Xi claimP_eq4_e1 claimP_eq4_e2 claimP_eq4_e3 claimP_eq4_e4 claimP_eq4_hasse_eval claimP_eq4_kbox_card claimP_eq4_mono claimP_eq4_pc claimP_eq4_sum_pi5
open H4.IntQ (muQ BexQ)
noncomputable section

local notation "QP[" pc "," k1 "," k2 "," s "]" =>
  claimPQ_high_bands_deleted_mkQ pc k1 k2 (claimP_high_bands_deleted_lbOf s)

/-- the small-parameter facts of `claimPQ_high_bands_deleted_params`, uniform form. -/
theorem high_paramsPQU (d : ℕ) (hd : d = 2) :
    PRegimeQU d (fun pp => 0 < pp.η1 ∧ pp.η1 ≤ 2 * lam 3 / (pp.m : ℝ) ^ pp.k / 80 ∧
      0 < pp.χ ∧ pp.χ ≤ 1 ∧ HaightOK d pp.m pp.E ∧
      (∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam d ≤ pp.a0 s ∧ pp.a0 s ≤ 2 * lam d)) := by
  intro m E hE a0 c0 l' ha hc0
  have hm : (0 : ℝ) < m := by exact_mod_cast hE.1
  refine ⟨0, fun k _ _ => ⟨2 * lam 3 / (m : ℝ) ^ k / 80, by unfold lam; positivity,
    fun η1 h1 h2 => ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h2.le, h3, h4.le, hE,
      fun s h0 h2' => ⟨(ha s h0 h2').1, (ha s h0 h2').2.1⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
/-- **PROVED**: `HighPQU` (proof of `claimPQ_high_bands_deleted_of`, `p`, `Nmax` and the saving
before `P`). -/
theorem highPQU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (γ : ℝ) (D : ℕ) (u : ℝ)
    (hu : 0 < u) : HighPQU b d γ D u := by
  have H := pregimeQU_and (massPQU_holds b hb d hd u hu)
    (pregimeQU_and (guardPQU_holds b hb d hd u hu)
      (pregimeQU_and (cauchyPQU_holds b hb d hd u hu) (high_paramsPQU d hd)))
  refine pregimeQU_mono H ?_
  rintro pp ⟨⟨cm, hcm, hMs⟩, ⟨c40, hc40, hgd⟩, ⟨c40', hc40', hcs⟩, hη1, hηΔ3, hχ, hχ1, hE, ha⟩
  set c4 : ℝ := min c40 c40' / 2 with hc4
  have hc4p : 0 < c4 := by positivity
  have hc4a : c4 < c40 := by have := min_le_left c40 c40'; rw [hc4]; linarith
  have hc4b : c4 < c40' := by have := min_le_right c40 c40'; rw [hc4]; linarith
  obtain ⟨cg, hcg, hgd'⟩ := hgd c4 hc4p hc4a
  have hcs' := hcs c4 hc4p hc4b
  have hd0 : (0 : ℝ) < d := by rw [hd]; norm_num
  have hm1 : (1 : ℝ) ≤ pp.m := by exact_mod_cast hE.1
  set Δ : ℝ := 2 * lam d / (pp.m : ℝ) ^ pp.k with hΔdef
  have hΔ : 0 < Δ := by rw [hΔdef]; unfold lam; positivity
  have hΔle : Δ ≤ 1 / 1000 := by
    have hmk : (1 : ℝ) ≤ (pp.m : ℝ) ^ pp.k := one_le_pow₀ hm1
    have hl : lam d ≤ 1 / 2000 := by unfold lam; rw [hd]; norm_num
    have hl0 : 0 ≤ lam d := by unfold lam; positivity
    rw [hΔdef, div_le_iff₀ (by positivity)]
    nlinarith
  set Δ3 : ℝ := 2 * lam 3 / (pp.m : ℝ) ^ pp.k with hΔ3def
  have hΔ3 : 0 < Δ3 := by rw [hΔ3def]; unfold lam; positivity
  have hΔ3le : Δ3 ≤ Δ := by
    rw [hΔ3def, hΔdef]
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold lam; rw [hd]; norm_num
  have hηΔ : pp.η1 ≤ Δ / 80 := by
    have : pp.η1 ≤ Δ3 / 80 := hηΔ3
    linarith
  have hη1' : pp.η1 ≤ 1 / 100 := by
    have : pp.η1 ≤ Δ / 80 := hηΔ
    linarith
  set Hmax : ℕ := ⌈4 * (3 * (d : ℝ) + 3) / Δ⌉₊ with hHmax
  set cs : ℝ := pp.χ ^ (2 * Hmax + 1) * pp.η1 with hcs
  have hcs0 : 0 < cs := by positivity
  set Kn : ℕ := ⌈3 * Δ / cs⌉₊ with hKn
  set Nmax : ℕ := claim_high_bands_deleted_Bk (2 * Kn) Hmax with hNmax
  set ηs : ℝ := (min 1 pp.χ) ^ (2 * Hmax) * pp.η1 with hηs
  have hηs0 : 0 < ηs := by
    have : 0 < min 1 pp.χ := lt_min one_pos hχ
    positivity
  set c : ℝ := min cg (ηs / 2) with hc
  have hc0 : 0 < c := lt_min hcg (by positivity)
  refine ⟨2 ^ Nmax, Nat.one_le_two_pow, Nmax, c, hc0, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  set d := P.natDegree with hdd
  obtain ⟨Cm, hCm, νm, hmass⟩ := hMs P rfl hlead CP hCP ν1 bands hbands
  obtain ⟨Cg, hCg, νg, hg⟩ := hgd' P rfl hlead CP hCP ν1 bands hbands
  obtain ⟨νc, hcsν⟩ := hcs' P rfl hlead CP hCP ν1 bands hbands
  have hCPok : CPOKP b P CP := hCP
  obtain ⟨r0, hr0⟩ := claim_high_bands_deleted_P_nonneg P (by omega) hlead
  set C' : ℝ := 2 * 2 ^ Nmax * (Cg + 8 * Nmax * Hmax) + 64 with hC'
  have hC'0 : 0 ≤ C' := by positivity
  set GG : ℝ := claim_high_bands_deleted_G 2 Nmax with hGG
  have hGG1 : 1 ≤ GG := claim_high_bands_deleted_G_one_le 2 (by norm_num) Nmax
  -- eventual conditions
  obtain ⟨νa, hνa⟩ := claimP_high_bands_deleted_tend b hb ηs hηs0 2
  obtain ⟨νs, hνs⟩ := claimP_high_bands_deleted_tend b hb (3 * Δ3 / 80) (by positivity)
    (1 + (Nmax : ℝ))
  obtain ⟨νr1, hνr1⟩ := claimP_high_bands_deleted_tend b hb 0.09 (by norm_num)
    (2 * (2 * (Hmax : ℝ) + 2 * Nmax + 1))
  obtain ⟨νr2, hνr2⟩ := claimP_high_bands_deleted_tend b hb 1 one_pos (2 * |r0|)
  obtain ⟨νs1, hνs1⟩ := claim_high_bands_deleted_small b hb Cm cm hcm
  obtain ⟨νs2, hνs2⟩ := claim_high_bands_deleted_small b hb C' c hc0
  set ν0 : ℕ := ν1 + νm + νg + νc + CP + 200 + ⌈2 / cs⌉₊ + (⌈80 / (19 * Δ)⌉₊ + 1) + νa + νs +
    νr1 + νr2 + νs1 + νs2 with hν0
  refine ⟨2 ^ (2 ^ Nmax) * GG * (1 + C'),
    by positivity, ν0, ?_⟩
  intro ν hν K hK aa aa' haa Rf hRf
  have hν1 : ν1 ≤ ν := by omega
  have hνm : νm ≤ ν := by omega
  have hνg : νg ≤ ν := by omega
  have hνc : νc ≤ ν := by omega
  have hνCP : CP ≤ ν := by omega
  have hν200 : 200 ≤ ν := by omega
  have hνone : 1 ≤ ν := by omega
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  show ∃ N ≤ Nmax, ∃ s : PSched pc.H N, pc.SchedOKP s ∧
    Q2.model pc γ Rf aa aa' ^ (2 ^ Nmax) ≤ 2 ^ (2 ^ Nmax) * GG * (1 + C') * Q2.term pc s γ Rf +
      2 ^ (2 ^ Nmax) * GG * (1 + C') * X ^ (-c)
  have hB : BandsOKP pc.P pc.pr pc.ν pc.t pc.bd := hbands ν hν1 K hK
  obtain ⟨ht0, ht2⟩ := tv_bounds hb hνone (Kok_one_le hb hu hK) hK.2
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  have hH : pc.H ≤ Hmax :=
    claimPQ_high_bands_deleted_Hbound P (by omega) ((pwithCP pp CP).at b ν K) hE.1 ν (tv b ν K) ht0 ht2 (bands ν K) hB
      hνCP hνone
  have hνcs : 2 / (pc.pr.χ ^ (2 * Hmax + 1) * pc.pr.η1) ≤ pc.ν := by
    have := Nat.le_ceil (2 / cs)
    have h2 : ((⌈2 / cs⌉₊ : ℕ) : ℝ) ≤ ν := by exact_mod_cast (show ⌈2 / cs⌉₊ ≤ ν by omega)
    show 2 / cs ≤ (ν : ℝ)
    linarith
  have hνd : 80 / (19 * Dl pc.P.natDegree pc.pr) < pc.ν := by
    have := Nat.le_ceil (80 / (19 * Δ))
    have h2 : ((⌈80 / (19 * Δ)⌉₊ : ℕ) : ℝ) + 1 ≤ ν := by
      exact_mod_cast (show ⌈80 / (19 * Δ)⌉₊ + 1 ≤ ν by omega)
    show 80 / (19 * Δ) < (ν : ℝ)
    linarith
  obtain ⟨N, hN, s, hOK, hINT0⟩ := claimP_high_bands_deleted_sched pc Hmax hH hB hη1 hηΔ hχ hχ1 hΔ
    hνcs hνd
  have hINT : ∀ k1 k2, claimP_high_bands_deleted_INT (QP[pc, k1, k2, s]) s.toSched :=
    fun k1 k2 => claimPQ_high_bands_deleted_INT_eq pc s k1 k2 (hINT0 k1 k2)
  refine ⟨N, hN, s, hOK, ?_⟩
  -- basic facts
  have hbη : 0 ≤ pc.base.pr.η1 := hη1.le
  have hR : ∀ h, 1 ≤ pc.base.R h :=
    claim_high_bands_deleted_R_one_le pc.base (by show 1 ≤ b; omega) hbη
  have hG : ∀ h, 1 ≤ pc.base.G h :=
    claim_high_bands_deleted_G_one_le' pc.base (by show 1 ≤ b; omega) hbη
  have hY : 1 ≤ pc.base.Y := hR _
  have hmass2 : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
      ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 ≤ 2 := by
    have h1 := (hmass ν hνm K hK).1
    have h2 := hνs1 ν (by omega)
    have := (abs_le.1 h1).2
    linarith
  -- ratio
  set ε : ℝ := 2 * X ^ (-(ηs / 2)) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hεr : ∀ h : Fin pc.base.H, (pc.base.G h : ℝ) / pc.base.R h ≤ ε := fun h =>
    claimP_high_bands_deleted_ratio_ct pc.base hb Hmax hH hη1 hχ (hνa ν (by omega)) h h.2
  -- guard
  set g : ℝ := Cg * X ^ (-cg) with hgdef
  have hg0 : 0 ≤ g := by positivity
  have hwdm : ∀ h : Fin pc.base.H, pc.base.wd (pc.H - 1) ≤ pc.base.wd h := by
    intro h
    show pp.χ * (pp.χ ^ (2 * (pc.H - 1)) * pp.η1) * ν ≤ pp.χ * (pp.χ ^ (2 * (h : ℕ)) * pp.η1) * ν
    have hk' : (h : ℕ) ≤ pc.H - 1 := Nat.le_sub_one_of_lt h.2
    have : pp.χ ^ (2 * (pc.H - 1)) ≤ pp.χ ^ (2 * (h : ℕ)) :=
      pow_le_of_le_one' hχ.le hχ1 (Nat.mul_le_mul_left 2 hk')
    have hν0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
    have : pp.χ * (pp.χ ^ (2 * (pc.H - 1)) * pp.η1) ≤ pp.χ * (pp.χ ^ (2 * (h : ℕ)) * pp.η1) := by
      apply mul_le_mul_of_nonneg_left _ hχ.le
      exact mul_le_mul_of_nonneg_right this hη1.le
    exact mul_le_mul_of_nonneg_right this hν0
  have hguard : ∀ k : Fin N, ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
      ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 *
        (((pc.base.ubox ×ˢ Finset.range pc.base.Y).filter (fun uy =>
          dist1 ((((Pk pc.P (kOf k1 k2 (s.lab k))).eval (pc.base.pos x M uy.1 uy.2) : ℤ) : ℝ) /
            (pc.b : ℝ) ^ (s.lo k)) ≤ ((pc.b : ℝ) ^ pc.ν) ^ (-c4))).card : ℝ) /
          ((∏ h : Fin pc.base.H, (pc.base.R h : ℝ)) * pc.base.Y) ≤ g := by
    intro k
    have hOKk := hOK k
    have hlo1 : (1.79 : ℝ) * ν ≤ s.lo k := by
      have h1 := hOKk.1
      have h2 := claimP_high_bands_deleted_bot_ge P ((pwithCP pp CP).at b ν K) ν (bands ν K) (tv b ν K) hB
        (s.band k) (s.band k).2
      have h3 : (0.9 : ℝ) * ν - 1 ≤ (Aex ν : ℝ) := by
        unfold Aex; have := Nat.sub_one_lt_floor ((0.9 : ℝ) * ν); linarith
      have h4 : ((2 * Aex ν : ℕ) : ℝ) ≤ s.lo k := by exact_mod_cast h2.trans h1
      push_cast at h4
      have h5 : (200 : ℝ) ≤ ν := by exact_mod_cast hν200
      linarith
    have hlo2 : (s.lo k : ℝ) + pc.base.wd (pc.H - 1) ≤ pc.top := by
      have h1 := hOKk.2.2.2.1
      have h2 := hOKk.2.2.1
      have h3 := claimP_high_bands_deleted_top_le P ((pwithCP pp CP).at b ν K) ν (bands ν K) (tv b ν K) hB
        (s.band k) (s.band k).2
      have h4 : (s.hi k : ℝ) ≤ pc.top := by exact_mod_cast h2.trans h3
      have h5 := hwdm (s.band k)
      linarith
    exact hg ν hνg K hK (s.lab k) (s.lo k) hlo1 hlo2
  -- hsmall
  have hsmall : ∀ i : Fin pc.base.H, (pc.base.R i : ℝ) + N * pc.base.G i ≤
      ((pc.b : ℝ) ^ pc.ν) ^ ((claimPQ_high_bands_deleted_b3 pc).Δ / 20) := by
    have hηh : ∀ h : ℕ, pc.base.η h ≤ pp.η1 := by
      intro h
      show pp.χ ^ (2 * h) * pp.η1 ≤ pp.η1
      have : pp.χ ^ (2 * h) ≤ 1 := pow_le_one₀ hχ.le hχ1
      nlinarith
    have hηh0 : ∀ h : ℕ, 0 ≤ pc.base.η h := fun h => by
      show 0 ≤ pp.χ ^ (2 * h) * pp.η1
      positivity
    have hXrn : 0 ≤ pc.base.Xr := hX0.le
    have hηΔ3' : pp.η1 ≤ Δ3 / 80 := hηΔ3
    have hRle : ∀ h : ℕ, (pc.base.R h : ℝ) ≤ X ^ (Δ3 / 80) := by
      intro h
      refine (Nat.floor_le (Real.rpow_nonneg hXrn _)).trans ?_
      exact Real.rpow_le_rpow_of_exponent_le hX1 ((hηh h).trans hηΔ3')
    have hGle : ∀ h : ℕ, (pc.base.G h : ℝ) ≤ X ^ (Δ3 / 80) := by
      intro h
      refine (Nat.floor_le (Real.rpow_nonneg hXrn _)).trans ?_
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by
        have := hηh h; have := hηh0 h; linarith)
    intro i
    have hNr : (N : ℝ) ≤ Nmax := by exact_mod_cast hN
    have h1 := hνs ν (by omega)
    have hsplit : X ^ (Δ3 / 20) = X ^ (Δ3 / 80) * X ^ (3 * Δ3 / 80) := by
      rw [← Real.rpow_add hX0]; congr 1; ring
    have h80 : 0 ≤ X ^ (Δ3 / 80) := by positivity
    rw [claimPQ_high_bands_deleted_b3_Δ]
    show (pc.base.R i : ℝ) + N * pc.base.G i ≤ X ^ (Δ3 / 20)
    rw [hsplit]
    calc (pc.base.R i : ℝ) + N * pc.base.G i ≤ X ^ (Δ3 / 80) + Nmax * X ^ (Δ3 / 80) := by
          have := hGle i
          have := hRle i
          nlinarith [Nat.cast_nonneg (α := ℝ) (pc.base.G i), Nat.cast_nonneg (α := ℝ) N]
      _ = X ^ (Δ3 / 80) * (1 + Nmax) := by ring
      _ ≤ X ^ (Δ3 / 80) * X ^ (3 * Δ3 / 80) := mul_le_mul_of_nonneg_left h1 h80
  -- cauchy step
  have hΔ32 : ((pc.b : ℝ) ^ pc.ν) ^ ((claimPQ_high_bands_deleted_b3 pc).Δ / 20) ≤
      ((pc.b : ℝ) ^ pc.ν) ^ (pc.base.Δ / 20) := by
    rw [claimPQ_high_bands_deleted_b3_Δ]
    show X ^ (Δ3 / 20) ≤ X ^ (Δ / 20)
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hCSq : ∀ k1 ∈ pc.kbox, ∀ k2 ∈ pc.kbox,
      claimP_high_bands_deleted_CSP (QP[pc, k1, k2, s]) c4 := by
    intro k1 hk1 k2 hk2 x M hM hwt ii hh lo hi hlo hhi hw1 hw2 v hv uh huh ul hul y hy Δt hΔt htent hunm
    have hjw : Q2.jw pc x M k1 k2 ≠ 0 := hwt
    have hWx : (0 ≤ x ∧ x < (pc.xN : ℤ)) ∧ Q2.W pc 1 x M k1 k2 ≠ 0 := by
      unfold Q2.jw Q2.Wext at hjw
      by_cases hc : 0 ≤ x ∧ x < (pc.xN : ℤ)
      · rw [if_pos hc] at hjw
        exact ⟨hc, fun h => hjw (by rw [h]; simp)⟩
      · rw [if_neg hc] at hjw; simp at hjw
    have hM' : M ∈ Q2.Mset pc := by
      rw [← claimPQ_high_bands_deleted_Mset_eq pc k1 k2 (claimP_high_bands_deleted_lbOf s)]
      exact hM
    exact hcsν ν hνc K hK x hWx.1.1 hWx.1.2 M hM' k1 hk1 k2 hk2 hWx.2 ii hh lo hi hlo hhi hw1 hw2
      v (fun i => (hv i).trans hΔ32) uh (huh.trans hΔ32) ul hul y hy Δt hΔt htent hunm
  -- range
  have hrange := fun k1 hk1 k2 hk2 => claimPQ_high_bands_deleted_range pc hb Hmax Nmax hH hE
    (ha (tv b ν K) ht0 ht2).1 (ha (tv b ν K) ht0 ht2).2 hB hη1 hη1' hχ hχ1 hd hCPok r0 hr0
    (hνr1 ν (by omega)) (by have := hνr2 ν (by omega); rwa [Real.rpow_one] at this) hK1 hK.2
    hνone hN s.toSched k1 k2 hk1 hk2
  -- windows
  have hwin : ∀ k1 k2, pc.Xn ≤ aa k1 k2 ∧ aa' k1 k2 ≤ 2 * pc.b * pc.Xn := by
    intro k1 k2
    obtain ⟨h1, h2⟩ := haa k1 k2
    refine ⟨h1, ?_⟩
    have : 2 * b ^ (ν + 1) = 2 * b * b ^ ν := by ring
    show aa' k1 k2 ≤ 2 * b * b ^ ν
    omega
  -- the error
  have hXc : X ^ (-cg) ≤ X ^ (-c) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by simp only [neg_le_neg_iff]; exact min_le_left _ _)
  have hXη : X ^ (-(ηs / 2)) ≤ X ^ (-c) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by simp only [neg_le_neg_iff]; exact min_le_right _ _)
  have hXc0 : 0 ≤ X ^ (-c) := by positivity
  have hEbd : 2 * (2 : ℝ) ^ N * (g + 4 * N * (Hmax * ε)) + 32 * ε ≤ C' * X ^ (-c) := by
    have hNr : (N : ℝ) ≤ Nmax := by exact_mod_cast hN
    have h2N : (2 : ℝ) ^ N ≤ 2 ^ Nmax := pow_le_pow_right₀ (by norm_num) hN
    have hg' : g ≤ Cg * X ^ (-c) := mul_le_mul_of_nonneg_left hXc hCg
    have hε' : ε ≤ 2 * X ^ (-c) := by rw [hε]; linarith
    have hH0 : (0 : ℝ) ≤ Hmax := Nat.cast_nonneg _
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have e1 : 4 * (N : ℝ) * (Hmax * ε) ≤ 8 * Nmax * Hmax * X ^ (-c) := by
      have := mul_le_mul_of_nonneg_left hε' (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hN0) hH0)
      have h3 : 4 * (N : ℝ) * Hmax * (2 * X ^ (-c)) ≤ 4 * Nmax * Hmax * (2 * X ^ (-c)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ hH0
        linarith
      nlinarith
    have e2 : g + 4 * N * (Hmax * ε) ≤ (Cg + 8 * Nmax * Hmax) * X ^ (-c) := by nlinarith
    have e3 : 2 * (2 : ℝ) ^ N * (g + 4 * N * (Hmax * ε)) ≤ 2 * 2 ^ Nmax * ((Cg + 8 * Nmax * Hmax) * X ^ (-c)) := by
      apply mul_le_mul (by linarith) e2 (by positivity) (by positivity)
    rw [hC']
    nlinarith
  have hE1 : C' * X ^ (-c) ≤ 1 := hνs2 ν (by omega)
  obtain ⟨hmain, hm0, hm2, ht0'⟩ := claimPQ_high_bands_deleted_scale pc hb s hOK hINT hR hG hY hmass2
    ε hε0 hεr Hmax hH c4 g hg0 hguard hsmall hCSq hrange γ Rf aa aa' hwin (C' * X ^ (-c)) hEbd hE1
  have hlift := claim_high_bands_deleted_lift _ _ hm0 hm2 le_rfl N Nmax hN
  have hGN : claim_high_bands_deleted_G 2 N ≤ GG := claim_high_bands_deleted_G_mono 2 (by norm_num) hN
  have hE0' : 0 ≤ C' * X ^ (-c) := by positivity
  calc Q2.model pc γ Rf aa aa' ^ (2 ^ Nmax) ≤ 2 ^ (2 ^ Nmax) * Q2.model pc γ Rf aa aa' ^ (2 ^ N) := hlift
    _ ≤ 2 ^ (2 ^ Nmax) * (claim_high_bands_deleted_G 2 N * (Q2.term pc s γ Rf + C' * X ^ (-c))) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ ≤ 2 ^ (2 ^ Nmax) * (GG * (Q2.term pc s γ Rf + C' * X ^ (-c))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right hGN (by positivity)
    _ ≤ _ := by
        have h1 : 0 ≤ (2 : ℝ) ^ (2 ^ Nmax) * GG := by positivity
        have h2 : Q2.term pc s γ Rf ≤ (1 + C') * Q2.term pc s γ Rf := by nlinarith
        have h3 : C' * X ^ (-c) ≤ (1 + C') * X ^ (-c) := by nlinarith
        have := mul_le_mul_of_nonneg_left (add_le_add h2 h3) h1
        nlinarith

example : type_of% @claimPQ_high_bands_deleted_of =
    (claimPQ_mass → claimPQ_guard → claimPQ_cauchy_step → claimPQ_high_bands_deleted) := rfl


/-- **G2 pairs `d = 2`**: the uniform pair estimate from the two open uniform nodes `Eq9PQU`
and `BlockDelPQU` (sampling, high-band deletion and mass are proved in uniform form). -/
theorem pairEst_quad_uniform_of_eq9_blockDel (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (u : ℝ) (hu : 0 < u) (D : ℕ)
    (h9U : Eq9PQU b 2 u) (hbdU : BlockDelPQU b hb 2 γ D u) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff →
      PairEstC b P γ u D c :=
  pairEst_quad_uniform_of_open b hb 2 rfl γ hγ u hu D (samplingPQU_holds b hb 2 rfl γ D u hu)
    (highPQU_holds b hb 2 rfl γ D u hu) h9U hbdU (massPQU_holds b hb 2 rfl u hu)

end

end H4.IntPQU

#print axioms H4.IntPQU.high_paramsPQU
#print axioms H4.IntPQU.highPQU_holds
#print axioms H4.IntPQU.pairEst_quad_uniform_of_eq9_blockDel
