import DigitSums.H4.IntUniformEq9Exc

/-!
# G2a: `claim_eq9_mixed_path` in the uniform form (`Eq9MixedPathU`)

Ports of `H4.Int.claim_eq9_mixed_harm` (saving `min(min θ_tweyl θ_exc) (θ_Y/2)`, `ℓ₁ = ℓ_exc`,
before `P`) and `claim_eq9_mixed_path` (saving `min θ_harm (θ_Y/1000)` before `P`).
-/

open Finset Polynomial
open scoped Classical

namespace H4.IntU

open H4.Int

noncomputable section

set_option maxHeartbeats 2000000 in
/-- `claim_eq9_mixed_harm`, uniform form. -/
theorem eq9_mixedHarmU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) :
    RegimeU d (fun pr => ∃ θ : ℝ, 0 < θ ∧ ∃ ℓ1 : ℝ, 0 < ℓ1 ∧
      ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ1 → ∀ Nmax : ℕ, ForPU b d pr (fun _ cts =>
        ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
        ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ ((cts ν).L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
        |n| ≤ ((cts ν).L ℓ : ℤ) ^ 100 → ∀ v ∈ (cts ν).endpts ℓ, ∀ ω : Fin N → Bool,
        (ω ≠ fun _ => false) → ∀ m : ℤ, m ≠ 0 → (|m| : ℝ) ≤ ((cts ν).Y : ℝ) ^ (0.001 : ℝ) →
          claim_eq9_hsum (cts ν) s l n v ω m ≤ C * (cts ν).Xr ^ (-θ))) := by
  have hb2 : RegimeU d (fun pr => 0 < pr.η1 ∧ pr.η1 ≤ 1 / 1000 ∧ 0 < pr.χ ∧ pr.χ ≤ 1) := by
    intro m E hE a0 c0 l' ha1 ha2 hc0 hs
    exact ⟨0, fun k _ _ => ⟨1 / 1000, by norm_num, fun η1 h1 h2 =>
      ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h2.le, h3, h4.le⟩⟩⟩⟩
  refine regimeU_mono (regimeU_and hb2 (regimeU_and (eq9_tweylU b hb d hd)
      (regimeU_and (eq9_excmassU b hb d hd)
        (regimeU_and (massU_holds b hb d hd) (lGrowthU_holds b hb d hd))))) ?_
  rintro pr ⟨⟨hη, hη', hχ, hχ1⟩, ⟨θb, hθb, htw⟩, ⟨θc, hθc, ℓc, hℓc, hex⟩, ⟨cm, hcm, hms⟩, hLg⟩
  obtain ⟨θY, hθY, HY0⟩ := hLg 1 one_pos
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb θY hθY 2
  refine ⟨min (min θb θc) (θY / 2), lt_min (lt_min hθb hθc) (by positivity), ℓc, hℓc,
    fun ℓ hℓ hℓ' Nmax => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cb, hCb, νb, HB⟩ := htw P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cc, hCc, νc, HC⟩ := hex ℓ hℓ hℓ' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cm, hCm, νm, Hm⟩ := hms P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νY, HY⟩ := HY0 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨Cc + Cb * (1 + Cm) + 4 * (1 + Cm), by positivity,
    max (max (max νb νc) (max νm νY)) (max n2 1),
    fun ν hν N hN s hs l n hl1 hl2 hn1 hn2 v hv ω hω m hm hmY => ?_⟩
  have hνb : νb ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hν
  have hνc : νc ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hν
  have hνm : νm ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hνY : νY ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hn2' : n2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν1 : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1' : (1 : ℝ) < X := one_lt_pow₀ hb1 (by omega)
  have hX1 : (1 : ℝ) ≤ X := hX1'.le
  have hX0 : (0 : ℝ) < X := by linarith
  have hjw0 : ∀ (x : ℤ) M, 0 ≤ ct.jw x M := fun x M => ct.jw_nonneg x M
  -- mass
  have h5 : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M ≤ 1 + Cm := by
    have hm1 := (Hm ν hνm).1
    have hsub : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M ≤
        ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
        Finset.sum_nonneg fun M _ => hjw0 _ _
      intro x hx
      simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢
      omega
    have hXc : X ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have := le_abs_self (∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M - 1)
    have : Cm * X ^ (-cm) ≤ Cm := mul_le_of_le_one_right hCm hXc
    have hm1' : |∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M - 1|
        ≤ Cm * X ^ (-cm) := hm1
    linarith
  have hM0 : 0 ≤ ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ => hjw0 _ _
  -- Y ≥ X^θY and G/R
  have hY : X ^ θY ≤ (ct.Y : ℝ) := by
    have h1 := HY ν hνY
    have h2 := claim_eq9_L_le_Y ct hb
    have h3 : 1 < X ^ θY := Real.one_lt_rpow hX1' hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (ct.Y : ℝ) < X ^ θY := max_lt h3 hlt
    have : (ct.L 1 : ℝ) ≤ max 1 (ct.Y : ℝ) := h2
    linarith
  have hX2 : 2 ≤ X ^ θY := H2 ν hn2'
  have hθη : ∀ hh : Fin ct.H, θY ≤ ct.η hh := by
    intro hh
    have hηH : ct.η ct.H ≤ ct.η hh := by
      unfold Ctx.η
      have : ct.pr.χ ^ (2 * ct.H) ≤ ct.pr.χ ^ (2 * (hh : ℕ)) :=
        pow_le_pow_of_le_one hχ.le hχ1 (by have := hh.2; omega)
      exact mul_le_mul_of_nonneg_right this hη.le
    have hYle : (ct.Y : ℝ) ≤ X ^ ct.η ct.H := by
      show ((⌊X ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ X ^ ct.η ct.H
      exact Nat.floor_le (by positivity)
    have : X ^ θY ≤ X ^ ct.η ct.H := hY.trans hYle
    have := (Real.rpow_le_rpow_left_iff hX1').1 this
    linarith
  have hG1 : ∀ hh : Fin ct.H, 1 ≤ ct.G hh := by
    intro hh
    show 1 ≤ ⌊X ^ (ct.η hh / 2)⌋₊
    refine Nat.le_floor ?_
    push_cast
    exact Real.one_le_rpow hX1 (by have := hθη hh; linarith)
  have h6 : ∀ hh : Fin ct.H, (ct.G hh : ℝ) / ct.R hh ≤ 2 * X ^ (-(θY / 2)) := by
    intro hh
    have hθη' := hθη hh
    set η := ct.η hh with hηdef
    have hXη2 : 2 ≤ X ^ η := hX2.trans (Real.rpow_le_rpow_of_exponent_le hX1 hθη')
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
  have hR1 : ∀ hh : Fin ct.H, 1 ≤ ct.R hh := by
    intro hh
    show 1 ≤ ⌊X ^ ct.η hh⌋₊
    refine Nat.le_floor ?_
    push_cast
    exact Real.one_le_rpow hX1 (by have := hθη hh; linarith)
  -- the move
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Fin ct.H → ℕ → ℕ → (Fin ct.H → ℕ) → ℝ, Λ = fun (hh : Fin ct.H) (x M : ℕ) (u : Fin ct.H → ℕ) =>
    if claim_eq9_exc ct hh M ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) (m * l) then 1
    else Cb * X ^ (-θb) := ⟨_, rfl⟩
  obtain ⟨hh, hmove⟩ := claim_eq9_move ct hG1 hR1 s hs l n v ω hω m Λ (by
    intro hh x M u p c
    simp only [hΛ]
    split_ifs with he
    · exact claim_eq9_tsum_le_one _ _ _ _ _ _ _
    · exact HB ν hνb hh M p c _ (m * l) he)
  have hP0 : 0 ≤ ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ :=
    Finset.prod_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
  have hsumu : ∑ u ∈ ct.ubox, ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ ≤ 1 := by
    unfold Ctx.ubox
    rw [← Finset.prod_univ_sum (ι := Fin ct.H) (fun h => Finset.range (ct.R h))
      (fun h (_ : ℕ) => ((ct.R h : ℝ))⁻¹)]
    refine Finset.prod_le_one₀ (fun h _ => ?_) fun h _ => ?_
    · exact Finset.sum_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      by_cases h0 : (ct.R h : ℝ) = 0
      · simp [h0]
      · rw [mul_inv_cancel₀ h0]
  have hCbX : 0 ≤ Cb * X ^ (-θb) := by positivity
  have hsplit : (∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
      ct.jw x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * Λ hh x M u) ≤
      Cc * X ^ (-θc) + Cb * X ^ (-θb) * (1 + Cm) := by
    have hexc := HC ν hνc hh l m hl1 hl2 hm hmY
    have e1 : ∀ (x M : ℕ) (u : Fin ct.H → ℕ), ct.jw x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * Λ hh x M u ≤
        (if claim_eq9_exc ct hh M ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) (m * l)
          then ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ else 0) +
        Cb * X ^ (-θb) * (ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) := by
      intro x M u
      have h0 : 0 ≤ ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ := mul_nonneg (hjw0 _ _) hP0
      simp only [hΛ]
      split_ifs
      · nlinarith
      · linarith
    have e2 : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
        ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ ≤ 1 + Cm := by
      refine le_trans ?_ h5
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => ?_
      rw [← Finset.mul_sum]
      calc ct.jw x M * _ ≤ ct.jw x M * 1 := mul_le_mul_of_nonneg_left hsumu (hjw0 _ _)
        _ = _ := mul_one _
    calc _ ≤ ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
          ((if claim_eq9_exc ct hh M ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) (m * l)
            then ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ else 0) +
          Cb * X ^ (-θb) * (ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹)) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ =>
            Finset.sum_le_sum fun u _ => e1 x M u
      _ = (∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
            (if claim_eq9_exc ct hh M ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) (m * l)
              then ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ else 0)) +
          ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
            Cb * X ^ (-θb) * (ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) := by
          simp only [Finset.sum_add_distrib]
      _ ≤ Cc * X ^ (-θc) + Cb * X ^ (-θb) * (1 + Cm) := by
          refine add_le_add hexc ?_
          have eq : (∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
              Cb * X ^ (-θb) * (ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹)) =
              Cb * X ^ (-θb) * ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
                ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ := by
            simp only [Finset.mul_sum]
          rw [eq]
          exact mul_le_mul_of_nonneg_left e2 hCbX
  have hpow : ∀ e, min (min θb θc) (θY / 2) ≤ e → X ^ (-e) ≤ X ^ (-min (min θb θc) (θY / 2)) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have a1 := mul_le_mul_of_nonneg_left (hpow θc (le_trans (min_le_left _ _) (min_le_right _ _))) hCc
  have a2 := mul_le_mul_of_nonneg_left
    (hpow θb (le_trans (min_le_left _ _) (min_le_left _ _))) (by positivity : (0 : ℝ) ≤ Cb * (1 + Cm))
  have a3 := mul_le_mul_of_nonneg_left (hpow (θY / 2) (min_le_right _ _))
    (by positivity : (0 : ℝ) ≤ 4 * (1 + Cm))
  have herr : 2 * ((ct.G hh : ℝ) / ct.R hh) * ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn),
      ∑ M ∈ ct.Mset, ct.jw x M ≤ 4 * (1 + Cm) * X ^ (-(θY / 2)) := by
    have := h6 hh
    have hGR : 0 ≤ (ct.G hh : ℝ) / ct.R hh := by positivity
    calc _ ≤ 2 * (2 * X ^ (-(θY / 2))) * (1 + Cm) := by gcongr
      _ = _ := by ring
  change claim_eq9_hsum ct s l n v ω m ≤ (Cc + Cb * (1 + Cm) + 4 * (1 + Cm)) *
    X ^ (-min (min θb θc) (θY / 2))
  refine le_trans hmove ?_
  have : Cb * X ^ (-θb) * (1 + Cm) = Cb * (1 + Cm) * X ^ (-θb) := by ring
  linarith

set_option maxHeartbeats 2000000 in
/-- **PROVED**: `claim_eq9_mixed_path` in the uniform form. -/
theorem eq9MixedPathU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) : Eq9MixedPathU b d := by
  unfold Eq9MixedPathU Eq9BndU
  refine regimeU_mono (regimeU_and (eq9_mixedHarmU b hb d hd)
    (regimeU_and (massU_holds b hb d hd) (lGrowthU_holds b hb d hd))) ?_
  rintro pr ⟨⟨θh, hθh, ℓ1, hℓ1, HH⟩, ⟨cm, hcm, hms⟩, hLg⟩
  obtain ⟨θY, hθY, HY0⟩ := hLg 1 one_pos
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb (0.249 * θY) (by positivity) 16
  refine ⟨min θh (0.001 * θY), lt_min hθh (by positivity), ℓ1, hℓ1, fun ℓ hℓ hℓ' Nmax => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, νh, HC⟩ := HH ℓ hℓ hℓ' Nmax P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cm, hCm, νm, Hm⟩ := hms P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νY, HY⟩ := HY0 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨4 * (1 + Cm) + 4 * C, by positivity, max (max νh νm) (max νY (max n2 1)),
    fun ν hν N hN s hs l n hl1 hl2 hn1 hn2 v hv ω => ?_⟩
  have hνh : νh ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνm : νm ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνY : νY ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hn2' : n2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hν
  have hν1 : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hν
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1' : (1 : ℝ) < X := one_lt_pow₀ hb1 (by omega)
  have hX1 : (1 : ℝ) ≤ X := hX1'.le
  have hX0 : (0 : ℝ) < X := by linarith
  have hRHS0 : 0 ≤ (4 * (1 + Cm) + 4 * C) * X ^ (-min θh (0.001 * θY)) := by positivity
  by_cases hω : ω = fun _ => false
  · exact (claim_eq9_smass_true ct s _ fun _ _ _ _ _ => Or.inl hω).trans hRHS0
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
  have hY0 : (0 : ℝ) < ct.Y := lt_of_lt_of_le (by positivity) hY
  have hY1 : (1 : ℝ) ≤ ct.Y := le_trans (Real.one_le_rpow hX1 hθY.le) hY
  -- parameters of the majorant
  set Hn : ℕ := ⌊(ct.Y : ℝ) ^ (0.001 : ℝ)⌋₊ with hHn
  have hYa : (1 : ℝ) ≤ (ct.Y : ℝ) ^ (0.001 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
  have hHle : (Hn : ℝ) ≤ (ct.Y : ℝ) ^ (0.001 : ℝ) := Nat.floor_le (by positivity)
  have hHlt : (ct.Y : ℝ) ^ (0.001 : ℝ) < Hn + 1 := Nat.lt_floor_add_one _
  have hδ : claim_eq9_Yq ct ≤ 1 / (8 * ((Hn : ℝ) + 1)) := by
    have h16 : (16 : ℝ) ≤ (ct.Y : ℝ) ^ (0.249 : ℝ) := by
      have := H2 ν hn2'
      calc (16 : ℝ) ≤ X ^ (0.249 * θY) := this
        _ = (X ^ θY) ^ (0.249 : ℝ) := by rw [← Real.rpow_mul hX0.le]; ring_nf
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hY (by norm_num)
    have hH1 : (Hn : ℝ) + 1 ≤ 2 * (ct.Y : ℝ) ^ (0.001 : ℝ) := by linarith
    have hsplit : (ct.Y : ℝ) ^ (0.25 : ℝ) = (ct.Y : ℝ) ^ (0.249 : ℝ) * (ct.Y : ℝ) ^ (0.001 : ℝ) := by
      rw [← Real.rpow_add hY0]; norm_num
    have hq : claim_eq9_Yq ct = ((ct.Y : ℝ) ^ (0.25 : ℝ))⁻¹ := by
      unfold claim_eq9_Yq; rw [Real.rpow_neg hY0.le]; norm_num
    rw [hq, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul, hsplit]
    have hp : 0 < (ct.Y : ℝ) ^ (0.001 : ℝ) := by positivity
    nlinarith
  -- reduction to an arc of the phase
  set θs : ℤ → ℕ → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℝ :=
    fun x M u t t' => claim_eq9_mphase ct s x M u t t' l n v ω with hθs
  have h1 := claim_eq9_smass_anti ct s
    (fun x M u t t' => claim_eq9_Yq ct ≤ dist1 (θs x M u t t'))
    (fun x M u t t' => (ω = fun _ => false) ∨ claim_eq9_T3 ct s x M u t t' l n v ω)
    (fun x M u t t' h => Or.inr (Or.inr h))
  set PS := Finset.Ico ct.Xn (2 * ct.Xn) ×ˢ (ct.Mset ×ˢ (ct.ubox ×ˢ (ct.tbox s ×ˢ ct.tbox s)))
    with hPS
  set wp : ℕ × ℕ × (Fin ct.H → ℕ) × (Fin N → ℕ) × (Fin N → ℕ) → ℝ :=
    fun p => ct.lawW s p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 with hwp
  set θp : ℕ × ℕ × (Fin ct.H → ℕ) × (Fin N → ℕ) × (Fin N → ℕ) → ℝ :=
    fun p => θs (p.1 : ℤ) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 with hθp
  have h2 : claim_eq9_smass ct s (fun x M u t t' => claim_eq9_Yq ct ≤ dist1 (θs x M u t t')) ≤
      ∑ p ∈ PS, (if claim_eq9_Yq ct < dist1 (θp p) then 0 else wp p) := by
    rw [hPS, claim_eq9_flat ct s (fun x M u t t' =>
      if claim_eq9_Yq ct < dist1 (θs (x : ℤ) M u t t') then 0 else ct.lawW s x M u t t')]
    unfold claim_eq9_smass
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => Finset.sum_le_sum fun u _ =>
      Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ => ?_
    have hw := ct.lawW_nonneg s (x : ℤ) M u t t'
    by_cases ha : claim_eq9_Yq ct ≤ dist1 (θs (x : ℤ) M u t t')
    · rw [if_pos ha]; split_ifs <;> linarith
    · rw [if_neg ha, if_neg (fun h => ha h.le)]
  have hε : ∀ m : ℤ, m ≠ 0 → |m| ≤ Hn →
      ‖∑ p ∈ PS, (wp p : ℂ) * DigitSums.ErdosTuran.e (m * θp p)‖ ≤ C * X ^ (-θh) := by
    intro m hm hmH
    have hmY : (|m| : ℝ) ≤ (ct.Y : ℝ) ^ (0.001 : ℝ) := by
      have : (|m| : ℝ) ≤ (Hn : ℝ) := by exact_mod_cast hmH
      linarith
    have := HC ν hνh N hN s hs l n hl1 hl2 hn1 hn2 v hv ω hω m hm hmY
    refine le_of_eq_of_le ?_ this
    unfold claim_eq9_hsum
    rw [hPS, claim_eq9_flat ct s (fun x M u t t' =>
      ((ct.lawW s x M u t t' : ℝ) : ℂ) * DigitSums.ErdosTuran.e (m * θs (x : ℤ) M u t t'))]
    simp only [H4.pac_e_eq, hθs]
    rfl
  have hfej := claim_eq9_fejer PS wp (fun p => ct.lawW_nonneg s _ _ _ _ _) θp Hn
    (claim_eq9_Yq ct) hδ (C * X ^ (-θh)) (by positivity) hε
  -- total mass
  have hW : ∑ p ∈ PS, wp p ≤ 1 + Cm := by
    have e : ∑ p ∈ PS, wp p = ct.lawMass s := by
      rw [hPS, claim_eq9_flat ct s (fun x M u t t' => ct.lawW s x M u t t')]; rfl
    rw [e]
    refine (claim_law_mass_ctx ct (ct.Z_nonneg 1) s hs).trans ?_
    have hm1 := (Hm ν hνm).1
    have hXc : X ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have := le_abs_self (∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M - 1)
    have : Cm * X ^ (-cm) ≤ Cm := mul_le_of_le_one_right hCm hXc
    have hm1' : |∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M - 1|
        ≤ Cm * X ^ (-cm) := hm1
    linarith
  have hHX : X ^ (0.001 * θY) ≤ (Hn : ℝ) + 1 := by
    calc X ^ (0.001 * θY) = (X ^ θY) ^ (0.001 : ℝ) := by rw [← Real.rpow_mul hX0.le]; ring_nf
      _ ≤ (ct.Y : ℝ) ^ (0.001 : ℝ) := Real.rpow_le_rpow (by positivity) hY (by norm_num)
      _ ≤ _ := hHlt.le
  have hW0 : 0 ≤ ∑ p ∈ PS, wp p := Finset.sum_nonneg fun p _ => ct.lawW_nonneg s _ _ _ _ _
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
  have a1 := mul_le_mul_of_nonneg_left (hpow _ (min_le_right _ _)) (by positivity : (0 : ℝ) ≤ 4 * (1 + Cm))
  have a2 := mul_le_mul_of_nonneg_left (hpow _ (min_le_left _ _)) (by positivity : (0 : ℝ) ≤ 4 * C)
  change claim_eq9_F4 ct ℓ N s l n v ω ≤ (4 * (1 + Cm) + 4 * C) * X ^ (-min θh (0.001 * θY))
  refine le_trans h1 (le_trans h2 (le_trans hfej ?_))
  nlinarith

end

end H4.IntU

#print axioms H4.IntU.eq9_mixedHarmU
#print axioms H4.IntU.eq9MixedPathU_holds
