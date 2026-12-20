import DigitSums.H4P.HL.UR.CubeBox.IntMCEq9Single

/-!
# mcL: `F1pP` (the first test on the paths `ω ≠ 0`) from (B) and the family mass

`eq9F1pMC_of` (PROVED, any guard): port of `H4.IntU.eq9SinglePathU_holds`; the path shifts are
undone with `MC.undoP` (each step's draw law is that of its label), the base term is (B) for
`f = n g_ι` (degree `d - 1`, leading coefficient `n a_d m^d d`), the mass term uses the first
half of the family mass node, and `G_h/R_h ≤ 2 X^{-θ_Y/2}` is unchanged.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4.Int H4.IntU
open scoped Classical

set_option maxHeartbeats 4000000 in
/-- **PROVED** (any guard): the first test on the paths `ω ≠ 0`. -/
theorem eq9F1pMC_of (G : Prm → Prop) (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ)
    (hB : Eq9PolyBaseMC G b d q)
    (hM : RegimeU d (fun pr => G pr → ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧ ForPU b d pr
      (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ,
        ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
        |∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset, MC.jwP (cts ν) m ρ x M - 1|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c) ∧
        ∑ x ∈ Finset.range (4 * (cts ν).Xn),
            |∑ M ∈ (cts ν).Mset, MC.jwP (cts ν) m ρ x M - ((4 * (cts ν).Xn : ℕ) : ℝ)⁻¹|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c)))) :
    Eq9BndMC G b d q MC.F1pP := by
  have hb2 : RegimeU d (fun pr => 0 < pr.η1 ∧ pr.η1 ≤ 1 / 1000 ∧ 0 < pr.χ ∧ pr.χ ≤ 1) := by
    intro m E hE a0 c0 l' ha1 ha2 hc0 hs
    exact ⟨0, fun k _ _ => ⟨1 / 1000, by norm_num, fun η1 h1 h2 =>
      ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h2.le, h3, h4.le⟩⟩⟩⟩
  unfold Eq9BndMC
  refine regimeU_mono (regimeU_and hb2 (regimeU_and hB
    (regimeU_and hM (lGrowthU_holds b hb d hd)))) ?_
  rintro pr ⟨⟨hη, hη', hχ, hχ1⟩, hB', hM', hLg⟩ hg
  obtain ⟨θb, hθb, ηB, hηB, hbase⟩ := hB' hg
  obtain ⟨cm, hcm, ηM, hηM, hms⟩ := hM' hg
  obtain ⟨θY, hθY, HY0⟩ := hLg 1 one_pos
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb θY hθY 2
  refine ⟨min θb (θY / 2), lt_min hθb (by positivity), 1 / 100000, by norm_num,
    fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨θ', hθ', HL0⟩ := hLg ℓ hℓ
  refine ⟨min ηB ηM, lt_min hηB hηM, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cb, hCb, νb, HB⟩ := hbase P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cm, hCm, νm, Hm⟩ := hms P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νY, HY⟩ := HY0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  set K1 : ℝ := |(P.leadingCoeff : ℝ)| * (b : ℝ) ^ d * (d : ℝ) with hK1
  obtain ⟨νK, HK⟩ := claim_eq9_tend b hb (θY / 1000) (by positivity) K1
  refine ⟨Cb + (1 + Cm) * (Nmax * 2), by positivity,
    max (max (max νb νm) (max νY νL)) (max (max n2 νK) 100),
    fun ν hν m ρ hF N hN ms hs l n hl1 hl2 hn1 hn2 v hv ω ι => ?_⟩
  have hνb : νb ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hν
  have hνm : νm ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hν
  have hνY : νY ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hn2' : n2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))) hν
  have hνK : νK ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))) hν
  have hν100 : 100 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1' : (1 : ℝ) < X := one_lt_pow₀ hb1 (by omega)
  have hX1 : (1 : ℝ) ≤ X := hX1'.le
  have hX0 : (0 : ℝ) < X := by linarith
  have hlexp : 1 ≤ ct.lexp ℓ := by
    by_contra h0
    have h0' : ct.lexp ℓ = 0 := by omega
    have hL := HL ν hνL
    have hL1 : (ct.L ℓ : ℝ) = 1 := by
      show ((b ^ ct.lexp ℓ : ℕ) : ℝ) = 1
      rw [h0']; simp
    have := Real.one_lt_rpow hX1' hθ'
    rw [hL1] at hL
    linarith
  obtain ⟨hv0B, hBA, -, h4⟩ := claim_eq9_num ct hb hη' hη hχ hχ1 ℓ hℓ hℓ'.le hlexp hν100
  obtain ⟨hv0v, hvA⟩ := claim_eq9_mem_endpts ct ℓ (hv0B.trans hBA) v hv
  have hpow : ∀ e, min θb (θY / 2) ≤ e → X ^ (-e) ≤ X ^ (-min θb (θY / 2)) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hRHS0 : 0 ≤ (Cb + (1 + Cm) * (Nmax * 2)) * X ^ (-min θb (θY / 2)) := by positivity
  by_cases hω : ω = fun _ => false
  · exact (MC.smassP_true ct m ρ ms _ fun _ _ _ _ _ => Or.inl hω).le.trans hRHS0
  set E : ℤ → Prop := fun z => (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
    H4.dist1 (n * (((MC.labG ct m ρ ι).eval z : ℤ) : ℝ) / (b : ℝ) ^ v) with hE
  have h1 := MC.smassP_anti ct m ρ ms (fun x M u t t' => E (ct.zc ms.s x M u t t' ω))
    (fun x M u t t' => (ω = fun _ => false) ∨ MC.T1P ct m ρ ms x M u t t' n v ω ι)
    (fun x M u t t' h => Or.inr h)
  have h2 := MC.undoP ct m ρ ms hs ω E
  -- Y ≥ X^θY
  have hY : X ^ θY ≤ (ct.Y : ℝ) := by
    have h1 := HY ν hνY
    have h2 := claim_eq9_L_le_Y ct hb
    have h3 : 1 < X ^ θY := Real.one_lt_rpow hX1' hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (ct.Y : ℝ) < X ^ θY := max_lt h3 hlt
    have : (ct.L 1 : ℝ) ≤ max 1 (ct.Y : ℝ) := h2
    linarith
  have hY0 : (0 : ℝ) < ct.Y := lt_of_lt_of_le (Real.rpow_pos_of_pos hX0 _) hY
  have hY001 : X ^ (θY / 1000) ≤ (ct.Y : ℝ) ^ (0.001 : ℝ) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hX0.le θY) hY (by norm_num : (0 : ℝ) ≤ 0.001)
    rw [← Real.rpow_mul hX0.le] at h
    convert h using 2; ring
  -- base term
  have hb1' : 1 ≤ b := by omega
  have hFb : FamOK b ν ηB m ρ := famOK_mono hb1' (min_le_left _ _) hF
  have hFm : FamOK b ν ηM m ρ := famOK_mono hb1' (min_le_right _ _) hF
  obtain ⟨hm1, hmb, -, -⟩ := hF
  have hPd' : ct.P.natDegree = d := hPd
  have hlc : ct.P.leadingCoeff = P.leadingCoeff := rfl
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn1
  obtain ⟨hgc, hgd, hgl⟩ := MC.labG_top ct m ρ hm1 (by rw [hPd']; omega)
    (by rw [hlc]; exact hlead.ne') ι
  obtain ⟨e1, e2⟩ := MC.C_mul_lead n hn0 (MC.labG ct m ρ ι)
  have hTop : |(((ct.P.leadingCoeff * (m : ℤ) ^ ct.P.natDegree * (ct.P.natDegree : ℤ)) : ℤ) : ℝ)|
      ≤ (ct.Y : ℝ) ^ (0.001 : ℝ) := by
    rw [hPd', hlc]
    push_cast
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ d),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ))]
    have hmb' : (m : ℝ) ≤ b := by exact_mod_cast hmb.le
    have hpm : (m : ℝ) ^ d ≤ (b : ℝ) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hmb' d
    have : |(P.leadingCoeff : ℝ)| * (m : ℝ) ^ d * (d : ℝ) ≤ K1 := by
      rw [hK1]; gcongr
    linarith [HK ν hνK]
  have hAw : (b : ℝ) ^ ct.A ≤ ((b : ℝ) ^ ν) ^ (0.9 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    refine Real.rpow_le_rpow_of_exponent_le hb1.le ?_
    have : (ct.A : ℝ) ≤ 0.9 * ct.ν := by
      unfold Ctx.A Aex; exact Nat.floor_le (by positivity)
    have hνe : (ct.ν : ℝ) = ν := rfl
    linarith
  have hEe : E = fun z => (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      H4.dist1 ((((Polynomial.C n * MC.labG ct m ρ ι).eval z : ℤ) : ℝ) / (b : ℝ) ^ v) := by
    funext z
    rw [hE, eval_mul, eval_C]; push_cast; rfl
  have h3 : MC.bmassP ct m ρ E ≤ Cb * X ^ (-θb) := by
    rw [hEe]
    refine HB ν hνb m ρ hFb _ v (by rw [e1, hgd, hPd']; omega) (by rw [e1, hgd, hPd'])
      ((pow_le_pow_right₀ hb1.le hvA).trans hAw) ?_
    refine MC.lead_num _ hY0 _ (n : ℝ) _ ?_ ?_
    · rw [e2, hgl]
      rw [Int.cast_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left hTop (abs_nonneg _)
    · have := (h4 n hn2).trans (pow_le_pow_right₀ hb1.le hv0v)
      have h' : (|n| : ℝ) = |(n : ℝ)| := by push_cast; rfl
      rw [h'] at this
      have : (0 : ℝ) ≤ |(n : ℝ)| * (ct.Y : ℝ) ^ (0.008 : ℝ) := by positivity
      show |(n : ℝ)| * (ct.Y : ℝ) ^ (0.008 : ℝ) ≤ (b : ℝ) ^ v
      linarith
  -- mass
  have hjw0 : ∀ (x : ℤ) M, 0 ≤ MC.jwP ct m ρ x M := fun x M => MC.jwP_nonneg ct m ρ x M
  have h5 : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, MC.jwP ct m ρ x M ≤ 1 + Cm := by
    have hm1 := (Hm ν hνm m ρ hFm).1
    have hsub : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, MC.jwP ct m ρ x M ≤
        ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, MC.jwP ct m ρ x M := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
        Finset.sum_nonneg fun M _ => hjw0 _ _
      intro x hx
      simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢
      omega
    have hXc : X ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have := le_abs_self (∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, MC.jwP ct m ρ x M - 1)
    have : Cm * X ^ (-cm) ≤ Cm := mul_le_of_le_one_right hCm hXc
    have hm1' : |∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, MC.jwP ct m ρ x M - 1|
        ≤ Cm * X ^ (-cm) := hm1
    linarith
  -- G/R
  have hX2 : 2 ≤ X ^ θY := H2 ν hn2'
  have h6 : ∀ hh : Fin ct.H, (ct.G hh : ℝ) / ct.R hh ≤ 2 * X ^ (-(θY / 2)) := by
    intro hh
    have hηH : ct.η ct.H ≤ ct.η hh := by
      unfold Ctx.η
      have : ct.pr.χ ^ (2 * ct.H) ≤ ct.pr.χ ^ (2 * (hh : ℕ)) :=
        pow_le_pow_of_le_one hχ.le hχ1 (by have := hh.2; omega)
      exact mul_le_mul_of_nonneg_right this hη.le
    have hYle : (ct.Y : ℝ) ≤ X ^ ct.η ct.H := by
      show ((⌊X ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ X ^ ct.η ct.H
      exact Nat.floor_le (by positivity)
    have hθη : θY ≤ ct.η hh := by
      have : X ^ θY ≤ X ^ ct.η ct.H := hY.trans hYle
      have := (Real.rpow_le_rpow_left_iff hX1').1 this
      linarith
    set η := ct.η hh with hηdef
    have hXη2 : 2 ≤ X ^ η := hX2.trans (Real.rpow_le_rpow_of_exponent_le hX1 hθη)
    have hG : (ct.G hh : ℝ) ≤ X ^ (η / 2) := by
      show ((⌊X ^ (η / 2)⌋₊ : ℕ) : ℝ) ≤ X ^ (η / 2)
      exact Nat.floor_le (by positivity)
    have hR : X ^ η / 2 ≤ (ct.R hh : ℝ) := by
      show X ^ η / 2 ≤ ((⌊X ^ η⌋₊ : ℕ) : ℝ)
      have := Nat.sub_one_lt_floor (X ^ η)
      linarith
    have hRpos : (0 : ℝ) < ct.R hh := by linarith
    have hsq : X ^ (η / 2) * X ^ (η / 2) = X ^ η := by rw [← Real.rpow_add hX0]; ring_nf
    have hneg : X ^ (-(η / 2)) * X ^ (η / 2) = 1 := by rw [← Real.rpow_add hX0]; simp
    have hp : 0 < X ^ (η / 2) := by positivity
    have hmono : X ^ (-(η / 2)) ≤ X ^ (-(θY / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    rw [div_le_iff₀ hRpos]
    calc (ct.G hh : ℝ) ≤ X ^ (η / 2) := hG
      _ = 2 * X ^ (-(η / 2)) * (X ^ η / 2) := by
          rw [← hsq]; field_simp; nlinarith [hneg]
      _ ≤ 2 * X ^ (-(θY / 2)) * (ct.R hh : ℝ) := by gcongr
  have h7 : ∑ i : Fin N, (ct.G (ms.s.band i) : ℝ) / ct.R (ms.s.band i) ≤
      Nmax * 2 * X ^ (-(θY / 2)) := by
    calc ∑ i : Fin N, (ct.G (ms.s.band i) : ℝ) / ct.R (ms.s.band i)
        ≤ ∑ _i : Fin N, 2 * X ^ (-(θY / 2)) := Finset.sum_le_sum fun i _ => h6 _
      _ = N * (2 * X ^ (-(θY / 2))) := by simp
      _ ≤ Nmax * (2 * X ^ (-(θY / 2))) := by
          gcongr
      _ = _ := by ring
  have hS0 : 0 ≤ ∑ i : Fin N, (ct.G (ms.s.band i) : ℝ) / ct.R (ms.s.band i) :=
    Finset.sum_nonneg fun i _ => by positivity
  have a1 := mul_le_mul_of_nonneg_left (hpow θb (min_le_left _ _)) hCb
  have a2 := hpow (θY / 2) (min_le_right _ _)
  have h8 : (∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, MC.jwP ct m ρ x M) *
      ∑ i : Fin N, (ct.G (ms.s.band i) : ℝ) / ct.R (ms.s.band i) ≤
      (1 + Cm) * (Nmax * 2) * X ^ (-min θb (θY / 2)) := by
    calc _ ≤ (1 + Cm) * (Nmax * 2 * X ^ (-(θY / 2))) := mul_le_mul h5 h7 hS0 (by positivity)
      _ = (1 + Cm) * (Nmax * 2) * X ^ (-(θY / 2)) := by ring
      _ ≤ _ := by gcongr
  show MC.F1pP ct m ρ ℓ N ms l n v ω ι ≤ _
  refine le_trans h1 (le_trans h2 ?_)
  refine le_trans (add_le_add h3 h8) ?_
  change _ ≤ (Cb + (1 + Cm) * (Nmax * 2)) * X ^ (-min θb (θY / 2))
  nlinarith

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.eq9F1pMC_of
