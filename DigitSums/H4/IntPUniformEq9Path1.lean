import Mathlib
import DigitSums.H4.IntPUniformEq9Base

/-!
# G2 pairs, eq9 (thread peq9): the first test at corners `ω ≠ 0`

Port of `claimP_eq9_bnd_T1path` (saving `min θ_b (θ_Y/2)`, `ℓ1 = 10⁻⁵`, before `P`) and of
`claimP_eq9_bnd_T1`.  Conclusion: `eq9_bndF1PU`, the per-test bound for the first test, PROVED.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPU

open H4.Int H4.IntP

noncomputable section

set_option maxHeartbeats 2000000 in
/-- `claimP_eq9_bnd_T1path`, uniform form. -/
theorem eq9_bndF1pPU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : 3 ≤ d) (u : ℝ) (hu : 0 < u) :
    Eq9BndPU b d u claimP_eq9_F1p := by
  refine pregimeU_mono (pregimeU_and (eq9_basic2PU d)
    (pregimeU_and (eq9_basePU b hb d hd0 u hu)
      (pregimeU_and (massPU_holds b hb d hd0 u hu) (lGrowthPU_holds b hb d hd0 u hu)))) ?_
  rintro pp ⟨⟨hη, hη', hχ, hχ1⟩, ⟨θb, hθb, hbase⟩, ⟨cm, hcm, hms⟩, hLg⟩
  obtain ⟨θY, hθY, HY'⟩ := hLg 1 one_pos
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb θY hθY 2
  refine ⟨min θb (θY / 2), lt_min hθb (by positivity), 1 / 100000, by norm_num,
    fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨θ', hθ', HL'⟩ := hLg ℓ hℓ
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cb, hCb, νb, HB⟩ := hbase P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cm, hCm, νm, Hm⟩ := hms P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νY, HY⟩ := HY' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HL' P hPd hlead CP hCP ν1 bands hbands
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
  obtain ⟨hv0B, hBA, -, h4⟩ := claim_eq9_num pc.base hb hη' hη hχ hχ1 ℓ hℓ hℓ'.le hlexp hν100
  obtain ⟨hv0v, hvA⟩ := claim_eq9_mem_endpts pc.base ℓ (hv0B.trans hBA) v hv
  have hpow : ∀ e, min θb (θY / 2) ≤ e → X ^ (-e) ≤ X ^ (-min θb (θY / 2)) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hRHS0 : 0 ≤ (Cb + (1 + Cm) * (Nmax * 2)) * X ^ (-min θb (θY / 2)) := by positivity
  by_cases hω : ω = fun _ => false
  · exact (claimP_eq9_smass_true pc s _ fun _ _ _ _ _ _ _ => Or.inl hω).trans hRHS0
  set E : ℕ → ℕ → ℤ → Prop := fun k1 k2 z => claimP_eq9_Yq pc ≤
    dist1 (n * claimP_eq9_a0 pc k1 k2 i z / (b : ℝ) ^ v) with hE
  have h1 := claimP_eq9_smass_anti pc s
    (fun k1 k2 x M u t t' => E k1 k2 (pc.zc s x M u t t' ω))
    (fun k1 k2 x M u t t' => (ω = fun _ => false) ∨ claimP_eq9_T1 pc s x M k1 k2 u t t' n v i ω)
    (fun k1 k2 x M u t t' h => Or.inr h)
  have h2 := claimP_eq9_undo pc s hs ω E
  -- base term
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn1
  have hb1' : (1 : ℝ) ≤ b := hb1.le
  have hsn : 2 * (|(n : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ)) ≤ (b : ℝ) ^ v :=
    (h4 n hn2).trans (pow_le_pow_right₀ hb1' hv0v)
  have hnn : (0 : ℝ) ≤ |(n : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ) := by positivity
  have h3 : claimP_eq9_tmass pc E ≤ Cb * X ^ (-θb) := by
    cases i
    · rw [claimP_eq9_tmass_congr pc E _ (fun k1 k2 z => by
        show _ ↔ claimP_eq9_Yq pc ≤ dist1 (((n : ℝ) * claimP_eq9_a0 pc k1 k2 false z +
          ((0 : ℤ) : ℝ) * claimP_eq9_a0 pc k1 k2 true z) / (pc.b : ℝ) ^ v)
        simp only [hE, Int.cast_zero, zero_mul, add_zero]; rfl)]
      refine HB ν hνb K hK n 0 v (Or.inl hn0) hvA ?_
      simp only [Int.cast_zero, abs_zero, add_zero]
      show |(n : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ) ≤ (b : ℝ) ^ v
      linarith
    · rw [claimP_eq9_tmass_congr pc E _ (fun k1 k2 z => by
        show _ ↔ claimP_eq9_Yq pc ≤ dist1 ((((0 : ℤ) : ℝ) * claimP_eq9_a0 pc k1 k2 false z +
          (n : ℝ) * claimP_eq9_a0 pc k1 k2 true z) / (pc.b : ℝ) ^ v)
        simp only [hE, Int.cast_zero, zero_mul, zero_add]; rfl)]
      refine HB ν hνb K hK 0 n v (Or.inr hn0) hvA ?_
      simp only [Int.cast_zero, abs_zero, zero_add]
      show |(n : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ) ≤ (b : ℝ) ^ v
      linarith
  -- mass
  have hjw0 : ∀ (x : ℤ) M k1 k2, 0 ≤ pc.jw x M k1 k2 := fun x M k1 k2 => pc.jw_nonneg x M k1 k2
  have h5 : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
      pc.jw x M k1 k2 ≤ 1 + Cm := by
    have hm1 : |∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 - 1| ≤ Cm * X ^ (-cm) := (Hm ν hνm K hK).1
    have hsub : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
        pc.jw x M k1 k2 ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 := by
      refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
        Finset.sum_nonneg fun M _ => hjw0 _ _ _ _
      intro x hx
      have : 2 * pc.b * pc.Xn ≤ pc.xN := by unfold PCtx.xN; nlinarith
      simp only [PCtx.xret, Finset.mem_Ico, Finset.mem_range] at hx ⊢
      omega
    have hXc : X ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have := le_abs_self (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 - 1)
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
  have h8 : (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
      pc.jw x M k1 k2) * ∑ i : Fin N, (pc.base.G (s.band i) : ℝ) / pc.base.R (s.band i) ≤
      (1 + Cm) * (Nmax * 2) * X ^ (-min θb (θY / 2)) := by
    calc _ ≤ (1 + Cm) * (Nmax * 2 * X ^ (-(θY / 2))) := mul_le_mul h5 h7 hS0 (by positivity)
      _ = (1 + Cm) * (Nmax * 2) * X ^ (-(θY / 2)) := by ring
      _ ≤ _ := by gcongr
  show claimP_eq9_F1p pc ℓ N s l n v i ω ≤ _
  refine le_trans h1 (le_trans h2 ?_)
  refine le_trans (add_le_add h3 h8) ?_
  change _ ≤ (Cb + (1 + Cm) * (Nmax * 2)) * X ^ (-min θb (θY / 2))
  nlinarith

/-- **PROVED**: the first test, either label, all corners (`claimP_eq9_bnd_T1`), uniform form. -/
theorem eq9_bndF1PU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : 3 ≤ d) (u : ℝ) (hu : 0 < u) :
    Eq9BndPU b d u claimP_eq9_F1 := by
  refine eq9_bnd_monoPU b d u claimP_eq9_F1 _ ?_
    (eq9_bnd_maxPU b hb d u _ _ (eq9_bndF1zPU b hb d hd0 u hu) (eq9_bndF1pPU b hb d hd0 u hu))
  intro pc ℓ N s l n v i ω
  by_cases hω : ω = fun _ => false
  · refine le_trans (le_of_eq ?_) (le_max_left _ _)
    simp only [claimP_eq9_F1, claimP_eq9_F1z, claimP_eq9_smass, hω]
    simp
  · refine le_trans (le_of_eq ?_) (le_max_right _ _)
    simp only [claimP_eq9_F1, claimP_eq9_F1p, claimP_eq9_smass, hω]
    simp

end

end H4.IntPU

#print axioms H4.IntPU.eq9_bndF1pPU
#print axioms H4.IntPU.eq9_bndF1PU
