import DigitSums.H4P.HL.UR.CubeBox.IntMCEq9MixedMove
import DigitSums.H4.IntUniformEq9Mixed
import DigitSums.H4P.HL.UR.CubeBox.IntMCBlockU

/-!
# f4p: the tent-weighted Weyl bound for the family (port of `eq9_tweylU`)

The conditional mean `MC.tsumP` of `e(κ g_{lab0}(z - q_h t))` under the draw law (8) of **any**
label `ιL` is a power of `X`, unless `z` is exceptional (7) for the quadratic coefficient of the
distinguished polynomial `g_{lab0}` (`claim_eq9_exc (labCtx lab0)`). The law's polynomial enters
only through the tent widths (`dco`, label-free) and the tent frequencies (`fco`, linear in `t`),
so the proof of `eq9_tweylU` reads verbatim (G3-CORNERS §7, mcL's note: `g_{lab0}` at `z_0`).

PROVED: `eq9_tweylMC` (saving and constants before `P`, uniform in `m ≥ 1`, `ρ`, `ιL`).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4.Int H4.IntU
open scoped Classical

set_option maxHeartbeats 4000000 in
/-- **PROVED**: the family Weyl bound for the moved distinguished phase. -/
theorem eq9_tweylMC (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ) :
    RegimeU d (fun pr => ∃ θ : ℝ, 0 < θ ∧ ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ (m : ℕ) (ρ : (Fin q → Bool) → ℤ), 1 ≤ m →
        ∀ (ιL : Fin q → Bool) (hh : Fin (cts ν).H) (M p : ℕ) (c z k : ℤ),
        ¬ claim_eq9_exc (MC.labCtx (cts ν) m ρ (lab0 q)) hh M z k →
        MC.tsumP (cts ν) m ρ ιL hh M p c z ((k : ℝ) / ((cts ν).b : ℝ) ^ (cts ν).B)
          ≤ C * (cts ν).Xr ^ (-θ))) := by
  obtain ⟨Cw, Kw, hCw, hKw, HW0⟩ := eq9_weylstepU d hd
  set τ : ℝ := 1 / (400 * (Kw + 1)) with hτdef
  have hτ : 0 < τ := by positivity
  have hτK : 2 * τ * Kw ≤ 1 / 100 := by
    rw [hτdef, show 2 * (1 / (400 * (Kw + 1))) * Kw = Kw / (200 * (Kw + 1)) by field_simp; ring,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hb2 : RegimeU d (fun pr => 0 < pr.η1 ∧ pr.η1 ≤ 1 / 1000 ∧ 0 < pr.χ ∧ pr.χ ≤ 1) := by
    intro m E hE a0 c0 l' ha1 ha2 hc0 hs
    exact ⟨0, fun k _ _ => ⟨1 / 1000, by norm_num, fun η1 h1 h2 =>
      ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h2.le, h3, h4.le⟩⟩⟩⟩
  refine regimeU_mono (regimeU_and hb2 (regimeU_and (eq9_widthsU b hb d hd τ hτ)
    (lGrowthU_holds b hb d hd))) ?_
  rintro pr ⟨⟨hη, hη', hχ, hχ1⟩, hwid, hLg⟩
  obtain ⟨θY, hθY, HY0⟩ := hLg 1 one_pos
  refine ⟨τ * (θY / 4), by positivity, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  have HW0' := HW0
  obtain ⟨νw, HWd⟩ := hwid P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νY, HY⟩ := HY0 P hPd hlead CP hCP ν1 bands hbands
  -- G large
  obtain ⟨n1, H1⟩ := claim_eq9_tend b hb (θY / 4) (by positivity) (max 2 ((Cw + 1) ^ (25 : ℕ)))
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb (θY / 4) (by positivity) (2 ^ (1 / (2 * τ)) + 2)
  obtain ⟨n3, H3⟩ := claim_eq9_tend b hb (θY / 4) (by positivity) 2
  refine ⟨1, by norm_num, max (max νw νY) (max (max n1 n2) (max n3 1)),
    fun ν hν m ρ hm ιL hh M p c z k hexc => ?_⟩
  have hνw : νw ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνY : νY ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hn1 : n1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))) hν
  have hn2 : n2 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))) hν
  have hn3 : n3 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hν
  have hν1 : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hν
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  set ct0 : Ctx := MC.labCtx ct m ρ (lab0 q) with hct0
  set ctL : Ctx := MC.labCtx ct m ρ ιL with hctL
  set P0 : ℤ[X] := ct0.P with hP0
  have hP0d : P0.natDegree = d := by
    have := MC.labCtx_d ct m ρ hm (lab0 q)
    exact this.trans hPd
  have hB0 : ct0.B = ct.B := MC.labCtx_B ct m ρ hm (lab0 q)
  have hmonos : ctL.monos hh = ct.monos hh := by
    unfold Ctx.monos
    rw [MC.labCtx_d ct m ρ hm ιL]
    rfl
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1' : (1 : ℝ) < X := one_lt_pow₀ hb1 (by omega)
  have hX1 : (1 : ℝ) ≤ X := hX1'.le
  have hX0 : (0 : ℝ) < X := by linarith
  -- lower bound for G
  have hY : X ^ θY ≤ (ct.Y : ℝ) := by
    have h1 := HY ν hνY
    have h2 := claim_eq9_L_le_Y ct hb
    have h3 : 1 < X ^ θY := Real.one_lt_rpow hX1' hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (ct.Y : ℝ) < X ^ θY := max_lt h3 hlt
    have : (ct.L 1 : ℝ) ≤ max 1 (ct.Y : ℝ) := h2
    linarith
  have hθη : θY ≤ ct.η hh := by
    have hηH : ct.η ct.H ≤ ct.η hh := by
      unfold Ctx.η
      have : ct.pr.χ ^ (2 * ct.H) ≤ ct.pr.χ ^ (2 * (hh : ℕ)) :=
        pow_le_pow_of_le_one hχ.le hχ1 (by have := hh.2; change (hh : ℕ) < ct.H at this; omega)
      exact mul_le_mul_of_nonneg_right this hη.le
    have hYle : (ct.Y : ℝ) ≤ X ^ ct.η ct.H := by
      show ((⌊X ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ X ^ ct.η ct.H
      exact Nat.floor_le (by positivity)
    have : X ^ θY ≤ X ^ ct.η ct.H := hY.trans hYle
    have := (Real.rpow_le_rpow_left_iff hX1').1 this
    linarith
  set Gn := ct.G hh with hGn
  have hGX : X ^ (θY / 4) ≤ (Gn : ℝ) := by
    have e1 : X ^ (θY / 2) ≤ X ^ (ct.η hh / 2) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have e2 : X ^ (ct.η hh / 2) - 1 < (Gn : ℝ) := Nat.sub_one_lt_floor _
    have e3 : X ^ (θY / 2) = X ^ (θY / 4) * X ^ (θY / 4) := by rw [← Real.rpow_add hX0]; ring_nf
    have e4 := H3 ν hn3
    nlinarith
  have hG2 : 2 ≤ (Gn : ℝ) := le_trans (le_trans (le_max_left _ _) (H1 ν hn1)) hGX
  have hGpos : (0 : ℝ) < Gn := by linarith
  have hG1n : 1 ≤ Gn := by exact_mod_cast (by linarith : (1 : ℝ) ≤ Gn)
  have hGC : (Cw + 1) ^ (25 : ℕ) ≤ (Gn : ℝ) := le_trans (le_trans (le_max_right _ _) (H1 ν hn1)) hGX
  have hCw04 : Cw ≤ (Gn : ℝ) ^ (0.04 : ℝ) := by
    have : (Cw + 1) ≤ (Gn : ℝ) ^ (0.04 : ℝ) := by
      calc Cw + 1 = ((Cw + 1) ^ (25 : ℕ)) ^ (0.04 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hGC (by norm_num)
    linarith
  set T : ℝ := (Gn : ℝ) ^ (2 * τ) with hT
  have hT2 : 2 ≤ T := by
    have h := H2 ν hn2
    have hGb : 2 ^ (1 / (2 * τ)) ≤ (Gn : ℝ) := by linarith
    calc (2 : ℝ) = (2 ^ (1 / (2 * τ))) ^ (2 * τ) := by
          rw [← Real.rpow_mul (by norm_num)]; field_simp; norm_num
      _ ≤ T := Real.rpow_le_rpow (by positivity) hGb (by positivity)
  have hTK : T ^ Kw ≤ (Gn : ℝ) ^ (0.01 : ℝ) := by
    rw [hT, ← Real.rpow_mul hGpos.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hCT : Cw * T ^ Kw ≤ (Gn : ℝ) ^ (0.05 : ℝ) := by
    calc Cw * T ^ Kw ≤ (Gn : ℝ) ^ (0.04 : ℝ) * (Gn : ℝ) ^ (0.01 : ℝ) :=
          mul_le_mul hCw04 hTK (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hGpos]; norm_num
  have hG05 : (Gn : ℝ) ^ (0.05 : ℝ) ≤ Gn := by
    calc (Gn : ℝ) ^ (0.05 : ℝ) ≤ (Gn : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = Gn := Real.rpow_one _
  -- the Weyl step for every linear twist
  set κ : ℝ := (k : ℝ) / (b : ℝ) ^ ct.B with hκ
  have HW := HW0' P0 hP0d
  set qq : ℤ := ct.q hh M with hq
  have hweyl : ∀ θ : ℝ, ‖∑ t ∈ Finset.range Gn,
      H4.Spec.e (κ * (((derivative P0).eval (z - qq * t) : ℤ) : ℝ) + θ * t)‖ ≤ Gn / T := by
    intro θ
    refine (HW Gn T κ z qq hT2 ((hCT.trans hG05)) ?_ θ).le
    intro v hv1 hvC
    unfold claim_eq9_exc at hexc
    push_neg at hexc
    have h1 : (Gn : ℝ) ^ (-(1.9 : ℝ)) < H4.dist1 ((v : ℝ) * k * (ct.q hh M : ℝ) ^ 2 *
        (((hasseDeriv 2 (derivative ct0.P)).eval z : ℤ) : ℝ) / (ct.b : ℝ) ^ ct0.B) :=
      hexc v hv1 (hvC.trans hCT)
    have e : (v : ℝ) * k * (ct.q hh M : ℝ) ^ 2 *
        (((hasseDeriv 2 (derivative ct0.P)).eval z : ℤ) : ℝ) / (ct.b : ℝ) ^ ct0.B =
        v * (κ * (qq : ℝ) ^ 2 * (((hasseDeriv 2 (derivative P0)).eval z : ℤ) : ℝ)) := by
      have hb0 : ct.b = b := rfl
      rw [hκ, hq, hB0, hb0]; ring
    rw [e] at h1
    refine lt_of_le_of_lt ?_ h1
    rw [div_le_iff₀ (by positivity), ← Real.rpow_natCast, ← Real.rpow_add hGpos]
    calc Cw * T ^ Kw ≤ (Gn : ℝ) ^ (0.05 : ℝ) := hCT
      _ ≤ (Gn : ℝ) ^ ((-(1.9 : ℝ)) + ((2 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  -- sizes
  obtain ⟨hδ, hPw⟩ := HWd ν hνw hh
  set S := ctL.monos hh with hS
  have hδ' : ∀ α ∈ S, 0 < ctL.dco hh α ∧ ctL.dco hh α ≤ 1 / 2 := by
    rw [hmonos]; exact hδ
  have hPw' : (2 : ℝ) ^ (S.card + 1) * ∏ α ∈ S, (⌈4 / ctL.dco hh α⌉₊ : ℝ) ≤ (Gn : ℝ) ^ τ := by
    rw [hmonos]; exact hPw
  set w : ℕ → ℝ := fun t => ∏ α ∈ S, max 0 (1 - H4.dist1 (ctL.fco hh M p c α * t) / ctL.dco hh α)
    with hw
  have hnorm := claim_eq9_normalizer S Gn hG1n (fun α => ctL.fco hh M p c α) (fun α => ctL.dco hh α)
    (fun α hα => ⟨(hδ' α hα).1, by linarith [(hδ' α hα).2]⟩)
  have htent := claim_eq9_tentsum' S Gn (fun α => ctL.fco hh M p c α) (fun α => ctL.dco hh α) hδ'
    (fun t => κ * (((derivative P0).eval (z - qq * t) : ℤ) : ℝ)) (Gn / T) hweyl
  set Z : ℝ := ∑ t ∈ Finset.range Gn, w t with hZ
  set W : ℝ := (2 : ℝ) ^ (S.card + 1) * ∏ α ∈ S, (⌈4 / ctL.dco hh α⌉₊ : ℝ) with hW
  have hW0 : 0 < W := by
    rw [hW]
    refine mul_pos (by positivity) (Finset.prod_pos fun α hα => ?_)
    have := (hδ' α hα).1
    exact_mod_cast Nat.ceil_pos.2 (by positivity)
  have hZpos : 0 < Z := by
    have : (Gn : ℝ) ≤ W * Z := hnorm
    by_contra h0; push_neg at h0; nlinarith
  have heq : MC.tsumP ct m ρ ιL hh M p c z κ =
      Z⁻¹ * ‖∑ t ∈ Finset.range Gn, ((w t : ℝ) : ℂ) *
        H4.Spec.e (κ * (((derivative P0).eval (z - qq * t) : ℤ) : ℝ))‖ := by
    unfold MC.tsumP
    rw [← abs_of_pos (inv_pos.2 hZpos), ← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    have e1 : ctL.G hh = Gn := rfl
    simp only [Ctx.dlaw, Ctx.dwt, ← hctL, ← hct0, ← hP0, e1, hw, hZ, hq]
    push_cast
    ring
  change MC.tsumP ct m ρ ιL hh M p c z κ ≤ 1 * X ^ (-(τ * (θY / 4)))
  rw [heq, one_mul]
  have hfin : Z⁻¹ * ‖∑ t ∈ Finset.range Gn, ((w t : ℝ) : ℂ) *
      H4.Spec.e (κ * (((derivative P0).eval (z - qq * t) : ℤ) : ℝ))‖ ≤ (Gn : ℝ) ^ (-τ) := by
    calc _ ≤ Z⁻¹ * (Gn / T) := mul_le_mul_of_nonneg_left htent (by positivity)
      _ ≤ (W / Gn) * (Gn / T) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [inv_le_iff_one_le_mul₀ hZpos, div_mul_eq_mul_div, le_div_iff₀ hGpos]
          linarith [hnorm]
      _ = W / T := by field_simp
      _ ≤ (Gn : ℝ) ^ τ / T := by gcongr
      _ = (Gn : ℝ) ^ (-τ) := by
          rw [hT, div_eq_iff (by positivity), ← Real.rpow_add hGpos]; ring_nf
  refine hfin.trans ?_
  calc (Gn : ℝ) ^ (-τ) ≤ (X ^ (θY / 4)) ^ (-τ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hGX (by linarith)
    _ = X ^ (-(τ * (θY / 4))) := by rw [← Real.rpow_mul hX0.le]; ring_nf


end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.eq9_tweylMC
