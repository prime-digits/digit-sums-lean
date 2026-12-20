import DigitSums.H4.IntQUniformF

/-!
# G2 for degree 2: the §7 node `Eq9SinglePathQUd` (PROVED)

Port of `eq9_single_path` (corners `ω ≠ 0` of the first test): the savings `θ_b` (base,
`IntQUniformF`) and `θ_Y` (`L` growth) are chosen before `P`.
-/

open Finset Polynomial
open scoped Classical

namespace H4.IntQU

open H4.Int
open H4.IntQ
open H4.IntU (withCP ForPU)

noncomputable section

theorem eq9_basic2QUd (d : ℕ) :
    RegimeQU d (fun pr => 0 < pr.η1 ∧ pr.η1 ≤ 1 / 1000 ∧ 0 < pr.χ ∧ pr.χ ≤ 1) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  exact ⟨0, fun k _ _ => ⟨1 / 1000, by norm_num, fun η1 h1 h2 =>
    ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h2.le, h3, h4.le⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
theorem eq9_single_pathQUd (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) :
    Eq9SinglePathQUd b d := by
  unfold Eq9SinglePathQUd Eq9BndQUd
  refine regimeQU_mono (regimeQU_and (eq9_basic2QUd d)
    (regimeQU_and (eq9_baseQUd b hb d hd)
      (regimeQU_and (massQUd_holds b hb d hd) (lGrowthQU_holds b hb d (by omega))))) ?_
  rintro pr ⟨⟨hη, hη', hχ, hχ1⟩, ⟨θb, hθb, hbase⟩, ⟨cm, hcm, hms⟩, hLg⟩
  obtain ⟨θY, hθY, HY0⟩ := hLg 1 one_pos
  obtain ⟨n2, H2⟩ := eq9_tend b hb θY hθY 2
  refine ⟨min θb (θY / 2), lt_min hθb (by positivity), 1 / 100000, by norm_num,
    fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨θ', hθ', HL0⟩ := hLg ℓ hℓ
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cb, hCb, νb, HB⟩ := hbase P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cm, hCm, νm, Hm⟩ := hms P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νY, HY⟩ := HY0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  have hd : P.natDegree = 2 := hd
  refine ⟨Cb + (1 + Cm) * (Nmax * 2), by positivity,
    max (max (max νb νm) (max νY νL)) (max n2 100),
    fun ν hν N hN s hs l n hl1 hl2 hn1 hn2 v hv ω => ?_⟩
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
  obtain ⟨hv0B, hBA, -, h4⟩ := eq9_num ct hb hη' hη hχ hχ1 ℓ hℓ hℓ'.le hlexp hν100
  obtain ⟨hv0v, hvA⟩ := eq9_mem_endpts ct ℓ (hv0B.trans hBA) v hv
  have hpow : ∀ e, min θb (θY / 2) ≤ e → X ^ (-e) ≤ X ^ (-min θb (θY / 2)) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hRHS0 : 0 ≤ (Cb + (1 + Cm) * (Nmax * 2)) * X ^ (-min θb (θY / 2)) := by positivity
  by_cases hω : ω = fun _ => false
  · exact (eq9_smass_true ct s _ fun _ _ _ _ _ => Or.inl hω).trans hRHS0
  set E : ℤ → Prop := fun z => eq9_Yq ct ≤
    dist1 (n * (((derivative P).eval z : ℤ) : ℝ) / (b : ℝ) ^ v) with hE
  have h1 := eq9_smass_anti ct s (fun x M u t t' => E (ct.zc s x M u t t' ω))
    (fun x M u t t' => (ω = fun _ => false) ∨ eq9_T1 ct s x M u t t' n v ω)
    (fun x M u t t' h => Or.inr h)
  have h2 := eq9_undo ct s hs ω E
  -- base term
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn1
  have hb1' : (1 : ℝ) ≤ b := hb1.le
  have h3 : eq9_bmass ct n v ≤ Cb * X ^ (-θb) := by
    refine HB ν hνb n v hn0 hvA ?_
    have := (h4 n hn2).trans (pow_le_pow_right₀ hb1' hv0v)
    have : (0 : ℝ) ≤ (|n| : ℝ) * (ct.Y : ℝ) ^ (0.008 : ℝ) := by positivity
    show (|n| : ℝ) * (ct.Y : ℝ) ^ (0.008 : ℝ) ≤ (b : ℝ) ^ v
    linarith
  -- mass
  have hjw0 : ∀ (x : ℤ) M, 0 ≤ C2.jw ct x M := fun x M => C2.jw_nonneg ct x M
  have h5 : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), C2.jw ct x M ≤ 1 + Cm := by
    have hm1 := (Hm ν hνm).1
    have hsub : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), C2.jw ct x M ≤
        ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), C2.jw ct x M := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
        Finset.sum_nonneg fun M _ => hjw0 _ _
      intro x hx
      simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢
      omega
    have hXc : X ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have := le_abs_self (∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), C2.jw ct x M - 1)
    have : Cm * X ^ (-cm) ≤ Cm := mul_le_of_le_one_right hCm hXc
    have hm1' : |∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), C2.jw ct x M - 1|
        ≤ Cm * X ^ (-cm) := hm1
    linarith
  -- Y ≥ X^θY and G/R
  have hY : X ^ θY ≤ (ct.Y : ℝ) := by
    have h1 := HY ν hνY
    have h2 := eq9_L_le_Y ct hb
    have h3 : 1 < X ^ θY := Real.one_lt_rpow hX1' hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (ct.Y : ℝ) < X ^ θY := max_lt h3 hlt
    have : (ct.L 1 : ℝ) ≤ max 1 (ct.Y : ℝ) := h2
    linarith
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
  have h7 : ∑ i : Fin N, (ct.G (s.band i) : ℝ) / ct.R (s.band i) ≤ Nmax * 2 * X ^ (-(θY / 2)) := by
    calc ∑ i : Fin N, (ct.G (s.band i) : ℝ) / ct.R (s.band i)
        ≤ ∑ _i : Fin N, 2 * X ^ (-(θY / 2)) := Finset.sum_le_sum fun i _ => h6 _
      _ = N * (2 * X ^ (-(θY / 2))) := by simp
      _ ≤ Nmax * (2 * X ^ (-(θY / 2))) := by
          gcongr
      _ = _ := by ring
  have hM0 : 0 ≤ ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), C2.jw ct x M :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ => hjw0 _ _
  have hS0 : 0 ≤ ∑ i : Fin N, (ct.G (s.band i) : ℝ) / ct.R (s.band i) :=
    Finset.sum_nonneg fun i _ => by positivity
  have a1 := mul_le_mul_of_nonneg_left (hpow θb (min_le_left _ _)) hCb
  have a2 := hpow (θY / 2) (min_le_right _ _)
  have h8 : (∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), C2.jw ct x M) *
      ∑ i : Fin N, (ct.G (s.band i) : ℝ) / ct.R (s.band i) ≤
      (1 + Cm) * (Nmax * 2) * X ^ (-min θb (θY / 2)) := by
    calc _ ≤ (1 + Cm) * (Nmax * 2 * X ^ (-(θY / 2))) := mul_le_mul h5 h7 hS0 (by positivity)
      _ = (1 + Cm) * (Nmax * 2) * X ^ (-(θY / 2)) := by ring
      _ ≤ _ := by gcongr
  have hbm : eq9_bmass ct n v = ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ (C2.Mset ct),
      ∑ u ∈ ct.ubox, (if E ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) then 0
        else C2.jw ct x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) := rfl
  show eq9_F1p ct ℓ N s l n v ω ≤ _
  refine le_trans h1 (le_trans h2 ?_)
  refine le_trans (add_le_add (le_of_eq_of_le hbm.symm h3) h8) ?_
  change _ ≤ (Cb + (1 + Cm) * (Nmax * 2)) * X ^ (-min θb (θY / 2))
  nlinarith

/-- **PROVED**: `Eq9SinglePathQUd b 2`. -/
theorem eq9SinglePathQU_holds (b : ℕ) (hb : 2 ≤ b) : Eq9SinglePathQUd b 2 :=
  eq9_single_pathQUd b hb 2 rfl

/-- the quadratic uniform theorem from the one remaining open §7 node `Eq9MixedPathQUd`. -/
theorem integers_quadratic_uniform_of_mixed (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (hMP : Eq9MixedPathQUd b 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff →
      ∃ C : ℝ, ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν → ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * ((b : ℝ) ^ ν) ^ (1 - c) :=
  integers_quadratic_uniform_of_paths b hb γ hγ D (eq9SinglePathQU_holds b hb) hMP

/-- the uniform dilated single estimate in degree 2 from `Eq9MixedPathQUd` alone. -/
theorem single_quad_uniform_of_mixed (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (hMP : Eq9MixedPathQUd b 2) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff →
      H4.SingleEstDC b P γ u₀ c D :=
  single_quad_uniform_of_eq9 b hb γ hγ D (eq9BaseQU_holds b hb) (eq9SinglePathQU_holds b hb) hMP

end

end H4.IntQU

#print axioms H4.IntQU.eq9_basic2QUd
#print axioms H4.IntQU.eq9_single_pathQUd
#print axioms H4.IntQU.eq9SinglePathQU_holds
#print axioms H4.IntQU.integers_quadratic_uniform_of_mixed
#print axioms H4.IntQU.single_quad_uniform_of_mixed
