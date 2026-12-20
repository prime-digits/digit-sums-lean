import DigitSums.H4P.HL.UR.CubeBox.IntMCEq9MixedExc

/-!
# f4p: the mixed test on the paths `ω ≠ 0` for the family (`F4P`), and `Eq9MC` with it

* `eq9_mixedHarmMC` (PROVED from the family stability and mass bodies and `Eq5MC`, any guard
  `G`): port of `eq9_mixedHarmU` — the draw move `MC.moveP` (each step's label law), the family
  Weyl bound `eq9_tweylMC` off the exceptional set, and `eq9_excmassMC` on it;
* `eq9F4MC_of` (PROVED, same inputs): **the `F4P` bound `Eq9BndMC G b d q MC.F4P`** (port of
  `eq9MixedPathU_holds`: Fejér/Erdős–Turán over the family law, `MC.lawMassP_le`);
* `eq9MC_of_SM5` / `eq9MCG_of_SM5` (PROVED): `Eq9MC` (resp. the guarded `Eq9MCG`) from
  `StabilityMC`, `MassMC` (resp. `…G`) and `Eq5MC` alone (via mcL's `eq9MC_of_F4`, `eq9MCG_of_F4`).

The only open input added is `Eq5MC` (the `S⁺` rerun of INT (5), G3-CORNERS §4), which the
one-corner proof also uses (`eq9_eq5uU`).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4.Int H4.IntU
open scoped Classical

set_option maxHeartbeats 4000000 in
/-- **PROVED**: the harmonics of the family mixed phase at `(ω ≠ 0, ι)` are power-small
(port of `eq9_mixedHarmU`). -/
theorem eq9_mixedHarmMC (G : Prm → Prop) (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ)
    (hS : (RegimeU d (fun pr => G pr → ∃ c2 : ℝ, 0 < c2 ∧ ∃ η : ℝ, 0 < η ∧ ForPU b d pr
      (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ,
        ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ → ∀ (u : Fin (cts ν).H → ℕ → ℤ) (y : ℕ → ℤ),
        (∀ h M, (|u h M| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        (∀ M, (|y M| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        ∑ x ∈ Finset.Ico (-((cts ν).Xn : ℤ)) (5 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset,
          |MC.WextP (cts ν) m ρ 1
              (x + ∑ h : Fin (cts ν).H, (cts ν).q h M * u h M + ((cts ν).Q : ℤ) * y M) M
            - MC.WextP (cts ν) m ρ 1 x M| / MC.ZP (cts ν) m 1
              / (4 * ((cts ν).Xn : ℝ) * (cts ν).Mset.card)
          ≤ C * ((b : ℝ) ^ ν) ^ (-c2)))))
    (hM : (RegimeU d (fun pr => G pr → ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧ ForPU b d pr
      (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ,
        ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
        |∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset, MC.jwP (cts ν) m ρ x M - 1|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c) ∧
        ∑ x ∈ Finset.range (4 * (cts ν).Xn),
            |∑ M ∈ (cts ν).Mset, MC.jwP (cts ν) m ρ x M - ((4 * (cts ν).Xn : ℕ) : ℝ)⁻¹|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c)))))
    (h5 : Eq5MC G b d q) :
    RegimeU d (fun pr => G pr → ∃ θ : ℝ, 0 < θ ∧ ∃ ℓ1 : ℝ, 0 < ℓ1 ∧
      ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ1 → ∀ Nmax : ℕ, ∃ η : ℝ, 0 < η ∧ ForPU b d pr (fun _ cts =>
        ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ,
        FamOK b ν η m ρ → ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q, (cts ν).SchedOK ms.s →
        ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ ((cts ν).L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
        |n| ≤ ((cts ν).L ℓ : ℤ) ^ 100 → ∀ v ∈ (cts ν).endpts ℓ, ∀ ω : Fin N → Bool,
        (ω ≠ fun _ => false) → ∀ ι : Fin q → Bool, ∀ k : ℤ, k ≠ 0 →
        (|k| : ℝ) ≤ ((cts ν).Y : ℝ) ^ (0.001 : ℝ) →
          MC.hsumP (cts ν) m ρ ms l n v ω ι k ≤ C * (cts ν).Xr ^ (-θ))) := by
  have hb2 : RegimeU d (fun pr => 0 < pr.η1 ∧ pr.η1 ≤ 1 / 1000 ∧ 0 < pr.χ ∧ pr.χ ≤ 1) := by
    intro m E hE a0 c0 l' ha1 ha2 hc0 hs
    exact ⟨0, fun k _ _ => ⟨1 / 1000, by norm_num, fun η1 h1 h2 =>
      ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h2.le, h3, h4.le⟩⟩⟩⟩
  refine regimeU_mono (regimeU_and hb2 (regimeU_and (eq9_tweylMC b hb d hd q)
      (regimeU_and (eq9_excmassMC G b hb d hd q hS hM h5)
        (regimeU_and hM (lGrowthU_holds b hb d hd))))) ?_
  rintro pr ⟨⟨hη, hη', hχ, hχ1⟩, ⟨θb, hθb, htw⟩, hex', hM', hLg⟩ hg
  obtain ⟨θc, hθc, ℓc, hℓc, hex⟩ := hex' hg
  obtain ⟨cm, hcm, ηm, hηm, hms⟩ := hM' hg
  obtain ⟨θY, hθY, HY0⟩ := hLg 1 one_pos
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb θY hθY 2
  refine ⟨min (min θb θc) (θY / 2), lt_min (lt_min hθb hθc) (by positivity), ℓc, hℓc,
    fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨ηc, hηc, hexP⟩ := hex ℓ hℓ hℓ'
  refine ⟨min ηc ηm, lt_min hηc hηm, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cb, hCb, νb, HB⟩ := htw P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cc, hCc, νc, HC⟩ := hexP P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cm, hCm, νm, Hm⟩ := hms P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νY, HY⟩ := HY0 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨Cc + Cb * (1 + Cm) + 4 * (1 + Cm), by positivity,
    max (max (max νb νc) (max νm νY)) (max n2 1),
    fun ν hν m ρ hF N hN ms hs l n hl1 hl2 hn1 hn2 v hv ω hω ι k hk0 hkY => ?_⟩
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
  have hb1' : 1 ≤ b := by omega
  have hFc : FamOK b ν ηc m ρ := famOK_mono hb1' (min_le_left _ _) hF
  have hFm : FamOK b ν ηm m ρ := famOK_mono hb1' (min_le_right _ _) hF
  have hm1 : 1 ≤ m := hF.1
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  set ct0 : Ctx := MC.labCtx ct m ρ (lab0 q) with hct0
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1' : (1 : ℝ) < X := one_lt_pow₀ hb1 (by omega)
  have hX1 : (1 : ℝ) ≤ X := hX1'.le
  have hX0 : (0 : ℝ) < X := by linarith
  have hjw0 : ∀ (x : ℤ) M, 0 ≤ MC.jwP ct m ρ x M := fun x M => MC.jwP_nonneg ct m ρ x M
  -- mass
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
  have hM0 : 0 ≤ ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, MC.jwP ct m ρ x M :=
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
    if claim_eq9_exc ct0 hh M ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) (k * l) then 1
    else Cb * X ^ (-θb) := ⟨_, rfl⟩
  obtain ⟨hh, hmove⟩ := MC.moveP ct m ρ hG1 hR1 ms hs l n v ω hω ι k Λ (by
    intro ιL hh x M u p c
    simp only [hΛ]
    split_ifs with he
    · exact MC.tsumP_le_one ct m ρ ιL hh M p c _ _
    · exact HB ν hνb m ρ hm1 ιL hh M p c _ (k * l) he)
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
      MC.jwP ct m ρ x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * Λ hh x M u) ≤
      Cc * X ^ (-θc) + Cb * X ^ (-θb) * (1 + Cm) := by
    have hexc := HC ν hνc m ρ hFc hh l k hl1 hl2 hk0 hkY
    have e1 : ∀ (x M : ℕ) (u : Fin ct.H → ℕ), MC.jwP ct m ρ x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * Λ hh x M u ≤
        (if claim_eq9_exc ct0 hh M ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) (k * l)
          then MC.jwP ct m ρ x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ else 0) +
        Cb * X ^ (-θb) * (MC.jwP ct m ρ x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) := by
      intro x M u
      have h0 : 0 ≤ MC.jwP ct m ρ x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ := mul_nonneg (hjw0 _ _) hP0
      simp only [hΛ]
      split_ifs
      · nlinarith
      · linarith
    have e2 : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
        MC.jwP ct m ρ x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ ≤ 1 + Cm := by
      refine le_trans ?_ h5
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => ?_
      rw [← Finset.mul_sum]
      calc MC.jwP ct m ρ x M * _ ≤ MC.jwP ct m ρ x M * 1 := mul_le_mul_of_nonneg_left hsumu (hjw0 _ _)
        _ = _ := mul_one _
    calc _ ≤ ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
          ((if claim_eq9_exc ct0 hh M ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) (k * l)
            then MC.jwP ct m ρ x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ else 0) +
          Cb * X ^ (-θb) * (MC.jwP ct m ρ x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹)) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ =>
            Finset.sum_le_sum fun u _ => e1 x M u
      _ = (∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
            (if claim_eq9_exc ct0 hh M ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) (k * l)
              then MC.jwP ct m ρ x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ else 0)) +
          ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
            Cb * X ^ (-θb) * (MC.jwP ct m ρ x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) := by
          simp only [Finset.sum_add_distrib]
      _ ≤ Cc * X ^ (-θc) + Cb * X ^ (-θb) * (1 + Cm) := by
          refine add_le_add hexc ?_
          have eq : (∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
              Cb * X ^ (-θb) * (MC.jwP ct m ρ x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹)) =
              Cb * X ^ (-θb) * ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
                MC.jwP ct m ρ x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ := by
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
      ∑ M ∈ ct.Mset, MC.jwP ct m ρ x M ≤ 4 * (1 + Cm) * X ^ (-(θY / 2)) := by
    have := h6 hh
    have hGR : 0 ≤ (ct.G hh : ℝ) / ct.R hh := by positivity
    calc _ ≤ 2 * (2 * X ^ (-(θY / 2))) * (1 + Cm) := by gcongr
      _ = _ := by ring
  change MC.hsumP ct m ρ ms l n v ω ι k ≤ (Cc + Cb * (1 + Cm) + 4 * (1 + Cm)) *
    X ^ (-min (min θb θc) (θY / 2))
  refine le_trans hmove ?_
  have : Cb * X ^ (-θb) * (1 + Cm) = Cb * (1 + Cm) * X ^ (-θb) := by ring
  linarith


set_option maxHeartbeats 4000000 in
/-- **PROVED**: the `F4P` bound (family form of `claim_eq9_mixed_path`), from the family
stability and mass bodies and `Eq5MC`, under any guard `G` (port of `eq9MixedPathU_holds`). -/
theorem eq9F4MC_of (G : Prm → Prop) (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ)
    (hS : (RegimeU d (fun pr => G pr → ∃ c2 : ℝ, 0 < c2 ∧ ∃ η : ℝ, 0 < η ∧ ForPU b d pr
      (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ,
        ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ → ∀ (u : Fin (cts ν).H → ℕ → ℤ) (y : ℕ → ℤ),
        (∀ h M, (|u h M| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        (∀ M, (|y M| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        ∑ x ∈ Finset.Ico (-((cts ν).Xn : ℤ)) (5 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset,
          |MC.WextP (cts ν) m ρ 1
              (x + ∑ h : Fin (cts ν).H, (cts ν).q h M * u h M + ((cts ν).Q : ℤ) * y M) M
            - MC.WextP (cts ν) m ρ 1 x M| / MC.ZP (cts ν) m 1
              / (4 * ((cts ν).Xn : ℝ) * (cts ν).Mset.card)
          ≤ C * ((b : ℝ) ^ ν) ^ (-c2)))))
    (hM : (RegimeU d (fun pr => G pr → ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧ ForPU b d pr
      (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ,
        ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
        |∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset, MC.jwP (cts ν) m ρ x M - 1|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c) ∧
        ∑ x ∈ Finset.range (4 * (cts ν).Xn),
            |∑ M ∈ (cts ν).Mset, MC.jwP (cts ν) m ρ x M - ((4 * (cts ν).Xn : ℕ) : ℝ)⁻¹|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c)))))
    (h5 : Eq5MC G b d q) : Eq9BndMC G b d q MC.F4P := by
  unfold Eq9BndMC
  refine regimeU_mono (regimeU_and (eq9_mixedHarmMC G b hb d hd q hS hM h5)
    (regimeU_and hM (lGrowthU_holds b hb d hd))) ?_
  rintro pr ⟨hH', hM', hLg⟩ hg
  obtain ⟨θh, hθh, ℓ1, hℓ1, HH⟩ := hH' hg
  obtain ⟨cm, hcm, ηm, hηm, hms⟩ := hM' hg
  obtain ⟨θY, hθY, HY0⟩ := hLg 1 one_pos
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb (0.249 * θY) (by positivity) 16
  refine ⟨min θh (0.001 * θY), lt_min hθh (by positivity), ℓ1, hℓ1, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨ηh, hηh, HH'⟩ := HH ℓ hℓ hℓ' Nmax
  refine ⟨min ηh ηm, lt_min hηh hηm, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, νh, HC⟩ := HH' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cm, hCm, νm, Hm⟩ := hms P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νY, HY⟩ := HY0 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨4 * (1 + Cm) + 4 * C, by positivity, max (max νh νm) (max νY (max n2 1)),
    fun ν hν m ρ hF N hN ms hs l n hl1 hl2 hn1 hn2 v hv ω ι => ?_⟩
  have hνh : νh ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνm : νm ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνY : νY ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hn2' : n2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hν
  have hν1 : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hν
  have hb1' : 1 ≤ b := by omega
  have hFh : FamOK b ν ηh m ρ := famOK_mono hb1' (min_le_left _ _) hF
  have hFm : FamOK b ν ηm m ρ := famOK_mono hb1' (min_le_right _ _) hF
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1' : (1 : ℝ) < X := one_lt_pow₀ hb1 (by omega)
  have hX1 : (1 : ℝ) ≤ X := hX1'.le
  have hX0 : (0 : ℝ) < X := by linarith
  have hRHS0 : 0 ≤ (4 * (1 + Cm) + 4 * C) * X ^ (-min θh (0.001 * θY)) := by positivity
  by_cases hω : ω = fun _ => false
  · exact (MC.smassP_true ct m ρ ms _ fun _ _ _ _ _ => Or.inl hω).le.trans hRHS0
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
    fun x M u t t' => MC.mphaseP ct m ρ ms x M u t t' l n v ω ι with hθs
  have h1 := MC.smassP_anti ct m ρ ms
    (fun x M u t t' => claim_eq9_Yq ct ≤ H4.dist1 (θs x M u t t'))
    (fun x M u t t' => (ω = fun _ => false) ∨ MC.T3P ct m ρ ms x M u t t' l n v ω ι)
    (fun x M u t t' h => Or.inr (Or.inr h))
  set PS := Finset.Ico ct.Xn (2 * ct.Xn) ×ˢ (ct.Mset ×ˢ (ct.ubox ×ˢ (ct.tbox ms.s ×ˢ ct.tbox ms.s)))
    with hPS
  set wp : ℕ × ℕ × (Fin ct.H → ℕ) × (Fin N → ℕ) × (Fin N → ℕ) → ℝ :=
    fun p => MC.lawWP ct m ρ ms p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 with hwp
  set θp : ℕ × ℕ × (Fin ct.H → ℕ) × (Fin N → ℕ) × (Fin N → ℕ) → ℝ :=
    fun p => θs (p.1 : ℤ) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 with hθp
  have h2 : MC.smassP ct m ρ ms (fun x M u t t' => claim_eq9_Yq ct ≤ H4.dist1 (θs x M u t t')) ≤
      ∑ p ∈ PS, (if claim_eq9_Yq ct < H4.dist1 (θp p) then 0 else wp p) := by
    rw [hPS, claim_eq9_flat ct ms.s (fun x M u t t' =>
      if claim_eq9_Yq ct < H4.dist1 (θs (x : ℤ) M u t t') then 0 else MC.lawWP ct m ρ ms x M u t t')]
    unfold MC.smassP
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => Finset.sum_le_sum fun u _ =>
      Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ => ?_
    have hw := MC.lawWP_nonneg ct m ρ ms (x : ℤ) M u t t'
    by_cases ha : claim_eq9_Yq ct ≤ H4.dist1 (θs (x : ℤ) M u t t')
    · rw [if_pos ha]; split_ifs <;> linarith
    · rw [if_neg ha, if_neg (fun h => ha h.le)]
  have hε : ∀ k : ℤ, k ≠ 0 → |k| ≤ Hn →
      ‖∑ p ∈ PS, (wp p : ℂ) * DigitSums.ErdosTuran.e (k * θp p)‖ ≤ C * X ^ (-θh) := by
    intro k hk hkH
    have hkY : (|k| : ℝ) ≤ (ct.Y : ℝ) ^ (0.001 : ℝ) := by
      have : (|k| : ℝ) ≤ (Hn : ℝ) := by exact_mod_cast hkH
      linarith
    have := HC ν hνh m ρ hFh N hN ms hs l n hl1 hl2 hn1 hn2 v hv ω hω ι k hk hkY
    refine le_of_eq_of_le ?_ this
    unfold MC.hsumP
    rw [hPS, claim_eq9_flat ct ms.s (fun x M u t t' =>
      ((MC.lawWP ct m ρ ms x M u t t' : ℝ) : ℂ) * DigitSums.ErdosTuran.e (k * θs (x : ℤ) M u t t'))]
    simp only [H4.pac_e_eq, hθs]
    rfl
  have hfej := claim_eq9_fejer PS wp (fun p => MC.lawWP_nonneg ct m ρ ms _ _ _ _ _) θp Hn
    (claim_eq9_Yq ct) hδ (C * X ^ (-θh)) (by positivity) hε
  -- total mass
  have hW : ∑ p ∈ PS, wp p ≤ 1 + Cm := by
    have e : ∑ p ∈ PS, wp p = MC.lawMassP ct m ρ ms := by
      rw [hPS, claim_eq9_flat ct ms.s (fun x M u t t' => MC.lawWP ct m ρ ms x M u t t')]; rfl
    rw [e]
    refine (MC.lawMassP_le ct m ρ ms hs).trans ?_
    have hm1 := (Hm ν hνm m ρ hFm).1
    have hXc : X ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have := le_abs_self (∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, MC.jwP ct m ρ x M - 1)
    have : Cm * X ^ (-cm) ≤ Cm := mul_le_of_le_one_right hCm hXc
    have hm1' : |∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, MC.jwP ct m ρ x M - 1|
        ≤ Cm * X ^ (-cm) := hm1
    linarith
  have hHX : X ^ (0.001 * θY) ≤ (Hn : ℝ) + 1 := by
    calc X ^ (0.001 * θY) = (X ^ θY) ^ (0.001 : ℝ) := by rw [← Real.rpow_mul hX0.le]; ring_nf
      _ ≤ (ct.Y : ℝ) ^ (0.001 : ℝ) := Real.rpow_le_rpow (by positivity) hY (by norm_num)
      _ ≤ _ := hHlt.le
  have hW0 : 0 ≤ ∑ p ∈ PS, wp p := Finset.sum_nonneg fun p _ => MC.lawWP_nonneg ct m ρ ms _ _ _ _ _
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
  change MC.F4P ct m ρ ℓ N ms l n v ω ι ≤ (4 * (1 + Cm) + 4 * C) * X ^ (-min θh (0.001 * θY))
  refine le_trans h1 (le_trans h2 (le_trans hfej ?_))
  nlinarith


/-- **PROVED**: `Eq9MC` from `StabilityMC`, `MassMC` and the open `Eq5MC` (unguarded). -/
theorem eq9MC_of_SM5 (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ)
    (hS : StabilityMC b d q) (hM : MassMC b d q) (h5 : Eq5MC (fun _ => True) b d q) :
    Eq9MC b d q :=
  eq9MC_of_F4 b hb d hd q hS hM
    (eq9F4MC_of (fun _ => True) b hb d hd q (regimeU_mono hS (fun _ h _ => h))
      (regimeU_mono hM (fun _ h _ => h)) h5)

/-- **PROVED**: the guarded form (mcA's `Eq9MCG`), from `StabilityMCG`, `MassMCG` and the
guarded `Eq5MC`. -/
theorem eq9MCG_of_SM5 (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ)
    (hS : StabilityMCG b d q) (hM : MassMCG b d q) (h5 : Eq5MC (SepPlusAt d) b d q) :
    Eq9MCG b d q :=
  eq9MCG_of_F4 b hb d hd q hS hM (eq9F4MC_of (SepPlusAt d) b hb d hd q hS hM h5)

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.eq9_mixedHarmMC
#print axioms H4P.HL.UR.DC.IntMC.eq9F4MC_of
#print axioms H4P.HL.UR.DC.IntMC.eq9MC_of_SM5
#print axioms H4P.HL.UR.DC.IntMC.eq9MCG_of_SM5
