import Mathlib
import DigitSums.H4.IntPQUniformEq9C
import DigitSums.H4.IntPQUniformStab

/-!
# G2 pairs `d = 2`: transfer, base and the four easy per-test estimates (uniform)

Ports of `claimPQ_eq9_transfer` (saving `min c₂ c_m`), `claimPQ_eq9_base` (`min θ c`, `θ` from
`count2QU` with `θ_Y` of `L` growth at `ℓ = 1`), `claimPQ_eq9_easy` (`θ`, `ℓ1 = 10⁻⁵`),
`claimPQ_eq9_bnd_T1path` (`min θ_b (θ_Y/2)`), and `claimPQ_eq9_bnd_T1/T2/T3same/T3lab`, all
exponents before `P`.  Conclusion: `pairEst_quad_uniform_of_T3path`, the uniform `d = 2` pair
estimate from the one remaining per-test estimate `EstQU … claimPQ_eq9_F5` (mixed tests at
`ω ≠ 0`, the node that the public proof closes with `H4L.PQ.mixed_harm`).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPQU

open H4.Int H4.IntPQ H4.IntPU
open H4.IntP hiding claimP_eq4_Ico_sum claimP_eq4_R3 claimP_eq4_Xi claimP_eq4_e1 claimP_eq4_e2 claimP_eq4_e3 claimP_eq4_e4 claimP_eq4_hasse_eval claimP_eq4_kbox_card claimP_eq4_mono claimP_eq4_pc claimP_eq4_sum_pi5
open H4.IntQ (muQ BexQ)
noncomputable section

theorem eq9_basic3QU (d : ℕ) (hd : d = 2) :
    PRegimeQU d (fun pp => 0 < pp.η1 ∧ pp.η1 ≤ 2 * lam d / (pp.m : ℝ) ^ pp.k / 10 ∧
      pp.η1 ≤ 1 / 1000 ∧ 0 < pp.χ ∧ pp.χ ≤ 1) := by
  intro m E hE a0 c0 l' ha hc0
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  have hd0 : (0 : ℝ) < d := by rw [hd]; norm_num
  refine ⟨0, fun k _ _ => ⟨min (2 * lam d / (m : ℝ) ^ k / 10) (1 / 1000), ?_,
    fun η1 h1 h2 => ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h2.le.trans (min_le_left _ _),
      h2.le.trans (min_le_right _ _), h3, h4.le⟩⟩⟩⟩
  refine lt_min ?_ (by norm_num)
  unfold lam
  have : (0 : ℝ) < (m : ℝ) ^ k := by positivity
  positivity

/-- `claimPQ_eq9_transfer`, uniform form. -/
def TransferQU (b d : ℕ) (u : ℝ) : Prop :=
  PRegimeQU d (fun pp => ∃ c : ℝ, 0 < c ∧ ForPPU b d u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ∀ F : ℕ → ℕ → ℤ → Prop,
        claimPQ_eq9_tmass (pcs ν K) F ≤ (∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox,
          (((Finset.range (pcs ν K).xN).filter (fun x : ℕ => ¬ F k1 k2 x)).card : ℝ)) /
          (((pcs ν K).xN : ℝ) * ((pcs ν K).K : ℝ) ^ 2) + C * (pcs ν K).Xr ^ (-c)))

set_option maxHeartbeats 2000000 in
theorem transferQU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (u : ℝ) (hu : 0 < u) :
    TransferQU b d u := by
  refine pregimeQU_mono (pregimeQU_and (eq9_basic3QU d hd)
    (pregimeQU_and (stabilityPQU_holds b hb d hd u hu) (massPQU_holds b hb d hd u hu))) ?_
  rintro pp ⟨⟨hη, hηΔ, -, hχ, hχ1⟩, ⟨c2, hc2, Hst⟩, ⟨cm, hcm, Hms⟩⟩
  refine ⟨min c2 cm, lt_min hc2 hcm, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C2, hC2, ν2, H2⟩ := Hst P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cm, hCm, νm, Hm⟩ := Hms P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  refine ⟨C2 + Cm, by positivity, max ν2 νm, fun ν hν K hK F => ?_⟩
  exact claimPQ_eq9_transfer_ct ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ hb hη hηΔ hχ hχ1
    c2 C2 cm Cm hC2 hCm (H2 ν (le_trans (le_max_left _ _) hν) K hK)
    (Hm ν (le_trans (le_max_right _ _) hν) K hK).2 F

/-- `claimPQ_eq9_base`, uniform form: `θ` before `P`. -/
def BaseQU (b d : ℕ) (u : ℝ) : Prop :=
  PRegimeQU d (fun pp => ∃ θ : ℝ, 0 < θ ∧ ForPPU b d u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ∀ (k k' : ℤ) (w : ℕ), (k ≠ 0 ∨ k' ≠ 0) →
        w ≤ (pcs ν K).base.A →
        (|(k : ℝ)| + |(k' : ℝ)|) * ((pcs ν K).base.Y : ℝ) ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w →
        claimPQ_eq9_bmass (pcs ν K) k k' w ≤ C * (pcs ν K).Xr ^ (-θ)))

set_option maxHeartbeats 4000000 in
theorem baseQU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (u : ℝ) (hu : 0 < u) :
    BaseQU b d u := by
  refine pregimeQU_mono (pregimeQU_and (transferQU_holds b hb d hd u hu)
    (lGrowthPQU_holds b hb d hd u hu)) ?_
  rintro pp ⟨⟨c, hc, Ht0⟩, hLg⟩
  obtain ⟨θY, hθY, HL0⟩ := hLg 1 one_pos
  obtain ⟨θ, hθ, Hk0⟩ := count2QU b hb d hd u hu θY hθY
  refine ⟨min θ c, lt_min hθ hc, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, νt, Ht⟩ := Ht0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Ck, hCk, νk, Hk⟩ := Hk0 P hPd
  refine ⟨Ck + C, by positivity, max (max νt νL) (max νk 1),
    fun ν hν K hK k k' w hk hw hkw => ?_⟩
  have hνt : νt ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνk : νk ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν1 : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hX1 : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ hb1.le
  have hY : ((b : ℝ) ^ ν) ^ θY ≤ (pc.base.Y : ℝ) := by
    have h1 : ((b : ℝ) ^ ν) ^ θY ≤ (pc.L 1 : ℝ) := HL ν hνL K hK
    have h2 := claim_eq9_L_le_Y pc.base hb
    have h3 : 1 < ((b : ℝ) ^ ν) ^ θY := Real.one_lt_rpow (one_lt_pow₀ hb1 (by omega)) hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (pc.base.Y : ℝ) < ((b : ℝ) ^ ν) ^ θY := max_lt h3 hlt
    have : (pc.L 1 : ℝ) ≤ max 1 (pc.base.Y : ℝ) := h2
    linarith
  have hbw : (b : ℝ) ^ w ≤ ((b : ℝ) ^ ν) ^ (0.9 : ℝ) := by
    have hwA : w ≤ ⌊(0.9 : ℝ) * ν⌋₊ := hw
    calc (b : ℝ) ^ w ≤ (b : ℝ) ^ (⌊(0.9 : ℝ) * ν⌋₊) := pow_le_pow_right₀ hb1.le hwA
      _ = (b : ℝ) ^ ((⌊(0.9 : ℝ) * ν⌋₊ : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (b : ℝ) ^ ((0.9 : ℝ) * ν) :=
          Real.rpow_le_rpow_of_exponent_le hb1.le (Nat.floor_le (by positivity))
      _ = ((b : ℝ) ^ ν) ^ (0.9 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
  have h1 := Ht ν hνt K hK (fun k1 k2 z => claimPQ_eq9_Yq pc ≤
    dist1 (((k : ℝ) * claimPQ_eq9_a0 pc k1 k2 false z + (k' : ℝ) * claimPQ_eq9_a0 pc k1 k2 true z)
      / (pc.b : ℝ) ^ w))
  have h2 := Hk ν hνk K hK (pc.base.Y : ℝ) hY k k' w hk hbw hkw
  have h2' : (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
      (((Finset.range pc.xN).filter (fun x : ℕ => ¬ (claimPQ_eq9_Yq pc ≤
        dist1 (((k : ℝ) * claimPQ_eq9_a0 pc k1 k2 false x + (k' : ℝ) * claimPQ_eq9_a0 pc k1 k2 true x)
          / (pc.b : ℝ) ^ w)))).card : ℝ)) / ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)
      ≤ Ck * ((b : ℝ) ^ ν) ^ (-θ) := h2
  have hpow : ∀ e, min θ c ≤ e → ((b : ℝ) ^ ν) ^ (-e) ≤ ((b : ℝ) ^ ν) ^ (-min θ c) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have a1 := mul_le_mul_of_nonneg_left (hpow θ (min_le_left _ _)) hCk
  have a2 := mul_le_mul_of_nonneg_left (hpow c (min_le_right _ _)) hC
  have h1' : claimPQ_eq9_bmass pc k k' w ≤ _ := h1
  show claimPQ_eq9_bmass pc k k' w ≤ (Ck + C) * ((b : ℝ) ^ ν) ^ (-min θ c)
  have h1'' : claimPQ_eq9_bmass pc k k' w ≤ _ + C * ((b : ℝ) ^ ν) ^ (-c) := h1'
  nlinarith

set_option maxHeartbeats 4000000 in
theorem easyQU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (u : ℝ) (hu : 0 < u) :
    EstQU b d u (fun pc ℓ N s l n v i ω => max (max (max (claimPQ_eq9_F1z pc ℓ N s l n v i ω)
      (claimPQ_eq9_F2 pc ℓ N s l n v i ω)) (claimPQ_eq9_F3 pc ℓ N s l n v i ω))
      (claimPQ_eq9_F4 pc ℓ N s l n v i ω)) := by
  refine pregimeQU_mono (pregimeQU_and (eq9_basic2QU d)
    (pregimeQU_and (baseQU_holds b hb d hd u hu) (lGrowthPQU_holds b hb d hd u hu))) ?_
  rintro pp ⟨⟨hη, hη', hχ, hχ1⟩, ⟨θ, hθ, HB0⟩, hLg⟩
  refine ⟨θ, hθ, 1 / 100000, by norm_num, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨θ', hθ', HL0⟩ := hLg ℓ hℓ
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, νb, HB⟩ := HB0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨C, hC, max (max νb νL) 100,
    fun ν hν K hK N hN s hs l n hl1 hl2 hn1 hn2 v hv i ω => ?_⟩
  have hνb : νb ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hν100 : 100 ≤ ν := le_trans (le_max_right _ _) hν
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hlexp : 1 ≤ pc.lexp ℓ := by
    by_contra h0
    have h0' : pc.lexp ℓ = 0 := by omega
    have hL := HL ν hνL K hK
    have hL1 : (pc.L ℓ : ℝ) = 1 := by
      show ((b ^ pc.lexp ℓ : ℕ) : ℝ) = 1
      rw [h0']; simp
    have hX : (1 : ℝ) < (b : ℝ) ^ ν := one_lt_pow₀ hb1 (by omega)
    have := Real.one_lt_rpow hX hθ'
    have hL' : ((b : ℝ) ^ ν) ^ θ' ≤ (pc.L ℓ : ℝ) := hL
    rw [hL1] at hL'
    linarith
  have hE0 : 0 ≤ C * pc.Xr ^ (-θ) := by
    have : (0 : ℝ) ≤ pc.Xr := by show (0 : ℝ) ≤ (b : ℝ) ^ ν; positivity
    positivity
  obtain ⟨e1, e2, e3, e4⟩ := claimPQ_eq9_easy_ct pc hb hη' hη hχ hχ1 ℓ hℓ hℓ'.le hlexp hν100 s hs
    l n hl1 hl2 hn1 hn2 v hv i ω _ hE0 (fun k k' w hk hw hkw => HB ν hνb K hK k k' w hk hw hkw)
  exact max_le (max_le (max_le e1 e2) e3) e4

set_option maxHeartbeats 4000000 in
theorem t1pathQU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (u : ℝ) (hu : 0 < u) :
    EstQU b d u claimPQ_eq9_F1p := by
  refine pregimeQU_mono (pregimeQU_and (eq9_basic2QU d)
    (pregimeQU_and (baseQU_holds b hb d hd u hu)
      (pregimeQU_and (massPQU_holds b hb d hd u hu) (lGrowthPQU_holds b hb d hd u hu)))) ?_
  rintro pp ⟨⟨hη, hη', hχ, hχ1⟩, ⟨θb, hθb, HB0⟩, ⟨cm, hcm, Hm0⟩, hLg⟩
  obtain ⟨θY, hθY, HY0⟩ := hLg 1 one_pos
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb θY hθY 2
  refine ⟨min θb (θY / 2), lt_min hθb (by positivity), 1 / 100000, by norm_num,
    fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨θ', hθ', HL0⟩ := hLg ℓ hℓ
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cb, hCb, νb, HB⟩ := HB0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cm, hCm, νm, Hm⟩ := Hm0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νY, HY⟩ := HY0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨Cb + (1 + Cm) * (Nmax * 2), by positivity,
    max (max (max νb νm) (max νY νL)) (max n2 100),
    fun ν hν K hK N hN s hs l n hl1 hl2 hn1 hn2 v hv i ω => ?_⟩
  have hνb : νb ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hν
  have hνm : νm ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hν
  have hνY : νY ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hn2' : n2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν100 : 100 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1' : (1 : ℝ) < X := one_lt_pow₀ hb1 (by omega)
  have hX1 : (1 : ℝ) ≤ X := hX1'.le
  have hX0 : (0 : ℝ) < X := by linarith
  have hlexp : 1 ≤ pc.lexp ℓ := by
    by_contra h0
    have h0' : pc.lexp ℓ = 0 := by omega
    have hL : X ^ θ' ≤ (pc.L ℓ : ℝ) := HL ν hνL K hK
    have hL1 : (pc.L ℓ : ℝ) = 1 := by
      show ((b ^ pc.lexp ℓ : ℕ) : ℝ) = 1
      rw [h0']; simp
    have := Real.one_lt_rpow hX1' hθ'
    rw [hL1] at hL
    linarith
  obtain ⟨hv0B, hBA, -, h4⟩ := H4.IntQ.eq9_num pc.base hb hη' hη hχ hχ1 ℓ hℓ hℓ'.le hlexp hν100
  obtain ⟨hv0v, hvA⟩ := H4.IntQ.eq9_mem_endpts pc.base ℓ (hv0B.trans hBA) v hv
  have hpow : ∀ e, min θb (θY / 2) ≤ e → X ^ (-e) ≤ X ^ (-min θb (θY / 2)) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hRHS0 : 0 ≤ (Cb + (1 + Cm) * (Nmax * 2)) * X ^ (-min θb (θY / 2)) := by positivity
  by_cases hω : ω = fun _ => false
  · exact (claimPQ_eq9_smass_true pc s _ fun _ _ _ _ _ _ _ => Or.inl hω).trans hRHS0
  set E : ℕ → ℕ → ℤ → Prop := fun k1 k2 z => claimPQ_eq9_Yq pc ≤
    dist1 (n * claimPQ_eq9_a0 pc k1 k2 i z / (b : ℝ) ^ v) with hE
  have h1 := claimPQ_eq9_smass_anti pc s
    (fun k1 k2 x M u t t' => E k1 k2 (pc.zc s x M u t t' ω))
    (fun k1 k2 x M u t t' => (ω = fun _ => false) ∨ claimPQ_eq9_T1 pc s x M k1 k2 u t t' n v i ω)
    (fun k1 k2 x M u t t' h => Or.inr h)
  have h2 := claimPQ_eq9_undo pc s hs ω E
  -- base term
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn1
  have hb1' : (1 : ℝ) ≤ b := hb1.le
  have hsn : 2 * (|(n : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ)) ≤ (b : ℝ) ^ v :=
    (h4 n hn2).trans (pow_le_pow_right₀ hb1' hv0v)
  have hnn : (0 : ℝ) ≤ |(n : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ) := by positivity
  have h3 : claimPQ_eq9_tmass pc E ≤ Cb * X ^ (-θb) := by
    cases i
    · rw [claimPQ_eq9_tmass_congr pc E _ (fun k1 k2 z => by
        show _ ↔ claimPQ_eq9_Yq pc ≤ dist1 (((n : ℝ) * claimPQ_eq9_a0 pc k1 k2 false z +
          ((0 : ℤ) : ℝ) * claimPQ_eq9_a0 pc k1 k2 true z) / (pc.b : ℝ) ^ v)
        simp only [hE, Int.cast_zero, zero_mul, add_zero]; rfl)]
      refine HB ν hνb K hK n 0 v (Or.inl hn0) hvA ?_
      simp only [Int.cast_zero, abs_zero, add_zero]
      show |(n : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ) ≤ (b : ℝ) ^ v
      linarith
    · rw [claimPQ_eq9_tmass_congr pc E _ (fun k1 k2 z => by
        show _ ↔ claimPQ_eq9_Yq pc ≤ dist1 ((((0 : ℤ) : ℝ) * claimPQ_eq9_a0 pc k1 k2 false z +
          (n : ℝ) * claimPQ_eq9_a0 pc k1 k2 true z) / (pc.b : ℝ) ^ v)
        simp only [hE, Int.cast_zero, zero_mul, zero_add]; rfl)]
      refine HB ν hνb K hK 0 n v (Or.inr hn0) hvA ?_
      simp only [Int.cast_zero, abs_zero, zero_add]
      show |(n : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ) ≤ (b : ℝ) ^ v
      linarith
  -- mass
  have hjw0 : ∀ (x : ℤ) M k1 k2, 0 ≤ Q2.jw pc x M k1 k2 := fun x M k1 k2 => Q2.jw_nonneg pc x M k1 k2
  have h5 : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc,
      Q2.jw pc x M k1 k2 ≤ 1 + Cm := by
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
  -- Y ≥ X^θY and G/R
  have hY : X ^ θY ≤ (pc.base.Y : ℝ) := by
    have h1 : X ^ θY ≤ (pc.L 1 : ℝ) := HY ν hνY K hK
    have h2 := claim_eq9_L_le_Y pc.base hb
    have h3 : 1 < X ^ θY := Real.one_lt_rpow hX1' hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (pc.base.Y : ℝ) < X ^ θY := max_lt h3 hlt
    have : (pc.L 1 : ℝ) ≤ max 1 (pc.base.Y : ℝ) := h2
    linarith
  have hX2 : 2 ≤ X ^ θY := H2 ν hn2'
  have h6 : ∀ hh : Fin pc.H, (pc.base.G hh : ℝ) / pc.base.R hh ≤ 2 * X ^ (-(θY / 2)) := by
    intro hh
    have hηH : pc.base.η pc.base.H ≤ pc.base.η hh := by
      unfold Ctx.η
      have : pc.pr.χ ^ (2 * pc.base.H) ≤ pc.pr.χ ^ (2 * (hh : ℕ)) :=
        pow_le_pow_of_le_one hχ.le hχ1 (by
          have h2 : (hh : ℕ) < pc.bd.H := hh.2
          show 2 * (hh : ℕ) ≤ 2 * pc.bd.H; omega)
      exact mul_le_mul_of_nonneg_right this hη.le
    have hYle : (pc.base.Y : ℝ) ≤ X ^ pc.base.η pc.base.H := by
      show ((⌊X ^ pc.base.η pc.base.H⌋₊ : ℕ) : ℝ) ≤ X ^ pc.base.η pc.base.H
      exact Nat.floor_le (by positivity)
    have hθη : θY ≤ pc.base.η hh := by
      have : X ^ θY ≤ X ^ pc.base.η pc.base.H := hY.trans hYle
      have := (Real.rpow_le_rpow_left_iff hX1').1 this
      linarith
    set η := pc.base.η hh with hηdef
    have hXη2 : 2 ≤ X ^ η := hX2.trans (Real.rpow_le_rpow_of_exponent_le hX1 hθη)
    have hG : (pc.base.G hh : ℝ) ≤ X ^ (η / 2) := by
      show ((⌊X ^ (η / 2)⌋₊ : ℕ) : ℝ) ≤ X ^ (η / 2)
      exact Nat.floor_le (by positivity)
    have hR : X ^ η / 2 ≤ (pc.base.R hh : ℝ) := by
      show X ^ η / 2 ≤ ((⌊X ^ η⌋₊ : ℕ) : ℝ)
      have := Nat.sub_one_lt_floor (X ^ η)
      linarith
    have hRpos : (0 : ℝ) < pc.base.R hh := by linarith
    have hsq : X ^ (η / 2) * X ^ (η / 2) = X ^ η := by rw [← Real.rpow_add hX0]; ring_nf
    have hneg : X ^ (-(η / 2)) * X ^ (η / 2) = 1 := by rw [← Real.rpow_add hX0]; simp
    have hp : 0 < X ^ (η / 2) := by positivity
    have hmono : X ^ (-(η / 2)) ≤ X ^ (-(θY / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    rw [div_le_iff₀ hRpos]
    calc (pc.base.G hh : ℝ) ≤ X ^ (η / 2) := hG
      _ = 2 * X ^ (-(η / 2)) * (X ^ η / 2) := by
          rw [← hsq]; field_simp; nlinarith [hneg]
      _ ≤ 2 * X ^ (-(θY / 2)) * (pc.base.R hh : ℝ) := by gcongr
  have h7 : ∑ i : Fin N, (pc.base.G (s.band i) : ℝ) / pc.base.R (s.band i) ≤
      Nmax * 2 * X ^ (-(θY / 2)) := by
    calc ∑ i : Fin N, (pc.base.G (s.band i) : ℝ) / pc.base.R (s.band i)
        ≤ ∑ _i : Fin N, 2 * X ^ (-(θY / 2)) := Finset.sum_le_sum fun i _ => h6 _
      _ = N * (2 * X ^ (-(θY / 2))) := by simp
      _ ≤ Nmax * (2 * X ^ (-(θY / 2))) := by
          gcongr
      _ = _ := by ring
  have hS0 : 0 ≤ ∑ i : Fin N, (pc.base.G (s.band i) : ℝ) / pc.base.R (s.band i) :=
    Finset.sum_nonneg fun i _ => by positivity
  have a1 := mul_le_mul_of_nonneg_left (hpow θb (min_le_left _ _)) hCb
  have a2 := hpow (θY / 2) (min_le_right _ _)
  have h8 : (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc,
      Q2.jw pc x M k1 k2) * ∑ i : Fin N, (pc.base.G (s.band i) : ℝ) / pc.base.R (s.band i) ≤
      (1 + Cm) * (Nmax * 2) * X ^ (-min θb (θY / 2)) := by
    calc _ ≤ (1 + Cm) * (Nmax * 2 * X ^ (-(θY / 2))) := mul_le_mul h5 h7 hS0 (by positivity)
      _ = (1 + Cm) * (Nmax * 2) * X ^ (-(θY / 2)) := by ring
      _ ≤ _ := by gcongr
  show claimPQ_eq9_F1p pc ℓ N s l n v i ω ≤ _
  refine le_trans h1 (le_trans h2 ?_)
  refine le_trans (add_le_add h3 h8) ?_
  change _ ≤ (Cb + (1 + Cm) * (Nmax * 2)) * X ^ (-min θb (θY / 2))
  nlinarith

theorem t1QU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (u : ℝ) (hu : 0 < u) :
    EstQU b d u claimPQ_eq9_F1 := by
  refine pregimeQU_mono (pregimeQU_and (easyQU b hb d hd u hu) (t1pathQU b hb d hd u hu)) ?_
  rintro pp ⟨h1, h2⟩
  have hz := bndQU_mono b d u pp claimPQ_eq9_F1z _
    (fun pc ℓ N s l n v i ω => (le_max_left _ _).trans ((le_max_left _ _).trans
      (le_max_left _ _))) h1
  refine bndQU_mono b d u pp claimPQ_eq9_F1 _ ?_ (bndQU_max b d hb u pp _ _ hz h2)
  intro pc ℓ N s l n v i ω
  by_cases hω : ω = fun _ => false
  · refine le_trans (le_of_eq ?_) (le_max_left _ _)
    simp only [claimPQ_eq9_F1, claimPQ_eq9_F1z, claimPQ_eq9_smass, hω]
    simp
  · refine le_trans (le_of_eq ?_) (le_max_right _ _)
    simp only [claimPQ_eq9_F1, claimPQ_eq9_F1p, claimPQ_eq9_smass, hω]
    simp

theorem t2QU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (u : ℝ) (hu : 0 < u) :
    EstQU b d u claimPQ_eq9_F2 :=
  pregimeQU_mono (easyQU b hb d hd u hu) fun pp h => bndQU_mono b d u pp claimPQ_eq9_F2 _
    (fun _ _ _ _ _ _ _ _ _ => (le_max_right _ _).trans ((le_max_left _ _).trans
      (le_max_left _ _))) h

theorem t3sameQU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (u : ℝ) (hu : 0 < u) :
    EstQU b d u claimPQ_eq9_F3 :=
  pregimeQU_mono (easyQU b hb d hd u hu) fun pp h => bndQU_mono b d u pp claimPQ_eq9_F3 _
    (fun _ _ _ _ _ _ _ _ _ => (le_max_right _ _).trans (le_max_left _ _)) h

theorem t3labQU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (u : ℝ) (hu : 0 < u) :
    EstQU b d u claimPQ_eq9_F4 :=
  pregimeQU_mono (easyQU b hb d hd u hu) fun pp h => bndQU_mono b d u pp claimPQ_eq9_F4 _
    (fun _ _ _ _ _ _ _ _ _ => le_max_right _ _) h

/-- **G2 pairs `d = 2`**: the uniform pair estimate from the remaining per-test estimate
(mixed tests at `ω ≠ 0`). -/
theorem pairEst_quad_uniform_of_T3path (b : ℕ) (hb : 2 ≤ b)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (u : ℝ) (hu : 0 < u) (D : ℕ)
    (e5 : EstQU b 2 u claimPQ_eq9_F5) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff →
      PairEstC b P γ u D c :=
  pairEst_quad_uniform_of_est b hb γ hγ u hu D (t1QU b hb 2 rfl u hu) (t2QU b hb 2 rfl u hu)
    (t3sameQU b hb 2 rfl u hu) (t3labQU b hb 2 rfl u hu) e5

end

end H4.IntPQU

#print axioms H4.IntPQU.transferQU_holds
#print axioms H4.IntPQU.baseQU_holds
#print axioms H4.IntPQU.easyQU
#print axioms H4.IntPQU.t1pathQU
#print axioms H4.IntPQU.t1QU
#print axioms H4.IntPQU.t2QU
#print axioms H4.IntPQU.t3sameQU
#print axioms H4.IntPQU.t3labQU
#print axioms H4.IntPQU.pairEst_quad_uniform_of_T3path
