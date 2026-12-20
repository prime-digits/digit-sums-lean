import DigitSums.H4P.HL.UR.CubeBox.IntMCLow

/-!
# G4 (App. G plan): `SamplingMC` split into `MassMC` and `StabilityMC`

Written check: `notes/duet/lean-E-1219/G3-CORNERS.md` (§4, §5, §6 ¶2).

* `samplingMC_at` (PROVED): the sampling step of INT §6 ¶2 at one scale for the family summand
  `famF` and the `S⁺` law `jwP` (the abstract step `claim_sampling_core` applied to them, as
  `claim_sampling_at` does for one corner);
* `StabilityMC` (OPEN, closed `Prop`): INT §5 stability for the `S⁺` weight `W⁺` (shifts by
  `q_h u_h` and `Q y` move the `x`-law by a power; G3-CORNERS §5: `S⁺` is closed under the
  descendants, so the INT argument reads verbatim);
* `samplingMC_of_parts : MassMC → StabilityMC → SamplingMC` (PROVED, port of
  `H4.IntU.samplingU_holds`);
* `mcSingle_of_parts_SL`: `HighMC`, `Eq9MC`, `BlockDelMC`, `MassMC`, `StabilityMC` → `MCSingle`.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4.Int H4.IntU
open scoped Classical

/-- INT §5 (stability) for the `S⁺` weight, uniform form. OPEN (G3-CORNERS §5). -/
def StabilityMC (b d q : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ c2 : ℝ, 0 < c2 ∧ ∃ η : ℝ, 0 < η ∧ ForPU b d pr (fun _ cts =>
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ,
      FamOK b ν η m ρ → ∀ (u : Fin (cts ν).H → ℕ → ℤ) (y : ℕ → ℤ),
        (∀ h M, (|u h M| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        (∀ M, (|y M| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        ∑ x ∈ Finset.Ico (-((cts ν).Xn : ℤ)) (5 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset,
          |MC.WextP (cts ν) m ρ 1
              (x + ∑ h : Fin (cts ν).H, (cts ν).q h M * u h M + ((cts ν).Q : ℤ) * y M) M
            - MC.WextP (cts ν) m ρ 1 x M| / MC.ZP (cts ν) m 1
              / (4 * ((cts ν).Xn : ℝ) * (cts ν).Mset.card)
          ≤ C * ((b : ℝ) ^ ν) ^ (-c2)))

/-- **PROVED**: the sampling step at one scale for the family (port of `claim_sampling_at`). -/
theorem samplingMC_at (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ)
    (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (Rp : ℝ[X]) (a a' : ℕ) (hXn : 1 ≤ ct.Xn)
    (ha : ct.Xn ≤ a) (ha' : a' ≤ 2 * ct.Xn) (em εs : ℝ)
    (hem : ∑ x ∈ range (4 * ct.Xn),
      |∑ M ∈ ct.Mset, MC.jwP ct m ρ x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹| ≤ em)
    (hes : ∀ (u : Fin ct.H → ℕ → ℤ) (y : ℕ → ℤ),
      (∀ h M, (|u h M| : ℝ) ≤ ct.Xr ^ (ct.Δ / 10)) → (∀ M, (|y M| : ℝ) ≤ ct.Xr ^ (ct.Δ / 10)) →
      ∑ x ∈ Ico (-(ct.Xn : ℤ)) (5 * ct.Xn), ∑ M ∈ ct.Mset,
        |MC.WextP ct m ρ 1 (x + ∑ h : Fin ct.H, ct.q h M * u h M + (ct.Q : ℤ) * y M) M
            - MC.WextP ct m ρ 1 x M|
          / MC.ZP ct m 1 / (4 * (ct.Xn : ℝ) * ct.Mset.card) ≤ εs)
    (hu : ∀ u ∈ ct.ubox, ∀ h, (u h : ℝ) ≤ ct.Xr ^ (ct.Δ / 10))
    (hy : ∀ y < ct.Y, (y : ℝ) ≤ ct.Xr ^ (ct.Δ / 10))
    (hS : ∀ M ∈ ct.Mset, ∀ u ∈ ct.ubox, ∀ y < ct.Y,
      ((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) + (ct.Q : ℤ) * y : ℤ) : ℝ) < ct.Xr ^ (0.95 : ℝ) ∧
      ∑ h : Fin ct.H, ct.q h M * (u h : ℤ) + (ct.Q : ℤ) * y ≤ ct.Xn)
    (hR : ∀ h, 1 ≤ ct.R h) (hY : 1 ≤ ct.Y) :
    ‖∑ n ∈ Ico a a', famF ct.b ct.P γ m ρ ε Rp n‖ ≤ 4 * ct.Xn * MC.modelMC ct m ρ ε γ Rp a a'
      + 4 * ct.Xn * (2 * em + εs) + 4 * (⌈ct.Xr ^ (0.95 : ℝ)⌉₊ : ℝ) := by
  set T := ct.ubox ×ˢ range ct.Y with hTdef
  have hT : T.Nonempty := by
    refine ⟨(fun _ => 0, 0), ?_⟩
    simp only [hTdef, Finset.mem_product, Ctx.ubox, Fintype.mem_piFinset, Finset.mem_range]
    exact ⟨fun h => by have := hR h; omega, by omega⟩
  set S : (Fin ct.H → ℕ) × ℕ → ℕ → ℤ :=
    fun i M => ∑ h : Fin ct.H, ct.q h M * (i.1 h : ℤ) + (ct.Q : ℤ) * i.2 with hSdef
  set f : ℤ → ℂ := fun n => famF ct.b ct.P γ m ρ ε Rp n.toNat with hfdef
  have hJs : ∀ x M, ¬ (0 ≤ x ∧ x < 4 * (ct.Xn : ℤ)) → MC.jwP ct m ρ x M = 0 := by
    intro x M hx
    unfold MC.jwP MC.WextP
    rw [if_neg hx]; simp
  have hf : ∀ n, ‖f n‖ ≤ 1 := by
    intro n; simp only [hfdef]; rw [MC.norm_famF]
  have hS0 : ∀ i ∈ T, ∀ M ∈ ct.Mset, 0 ≤ S i M := by
    intro i _ M _
    simp only [hSdef]
    refine add_nonneg (Finset.sum_nonneg fun h _ => mul_nonneg ?_ (by positivity)) (by positivity)
    unfold Ctx.q; positivity
  have hSρ : ∀ i ∈ T, ∀ M ∈ ct.Mset, (S i M : ℝ) < ct.Xr ^ (0.95 : ℝ) := by
    intro i hi M hM
    rw [hTdef, Finset.mem_product, Finset.mem_range] at hi
    exact (hS M hM i.1 hi.1 i.2 hi.2).1
  have hSX : ∀ i ∈ T, ∀ M ∈ ct.Mset, S i M ≤ ct.Xn := by
    intro i hi M hM
    rw [hTdef, Finset.mem_product, Finset.mem_range] at hi
    exact (hS M hM i.1 hi.1 i.2 hi.2).2
  have hes' : ∀ i ∈ T, ∑ x ∈ Ico (-(ct.Xn : ℤ)) (5 * ct.Xn), ∑ M ∈ ct.Mset,
      |MC.jwP ct m ρ (x + S i M) M - MC.jwP ct m ρ x M| ≤ εs := by
    intro i hi
    rw [hTdef, Finset.mem_product, Finset.mem_range] at hi
    have hb := hes (fun h _ => (i.1 h : ℤ)) (fun _ => (i.2 : ℤ))
      (fun h _ => by simpa using hu i.1 hi.1 h) (fun _ => by simpa using hy i.2 hi.2)
    refine le_of_eq_of_le (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => ?_) hb
    have hZ := MC.ZP_nonneg ct m 1
    have hK : (0 : ℝ) ≤ 4 * (ct.Xn : ℝ) * ct.Mset.card := by positivity
    unfold MC.jwP
    rw [← sub_div, ← sub_div, abs_div, abs_div, abs_of_nonneg hZ, abs_of_nonneg hK, add_assoc]
  have core := claim_sampling_core ct.Xn hXn ct.Mset (MC.jwP ct m ρ) (MC.jwP_nonneg ct m ρ) hJs
    f hf a a' ha ha' (ct.Xr ^ (0.95 : ℝ)) (by unfold Ctx.Xr; positivity) T hT S hS0 hSρ hSX
    em εs hem hes'
  have hsum : ∑ n ∈ Ico a a', famF ct.b ct.P γ m ρ ε Rp n = ∑ n ∈ Ico a a', f n := by
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hfdef, Int.toNat_natCast]
  rw [hsum]
  refine core.trans (le_of_eq ?_)
  have hc : ((T.card : ℕ) : ℂ) = (∏ h : Fin ct.H, (ct.R h : ℂ)) * ct.Y := by
    rw [hTdef, Finset.card_product, Finset.card_range, Ctx.ubox, Fintype.card_piFinset]
    simp
  have e : ∀ (x : ℕ) (M : ℕ), ((T.card : ℂ))⁻¹ * ∑ i ∈ T, f (x + S i M)
      = ((∏ h : Fin ct.H, (ct.R h : ℂ)) * ct.Y)⁻¹ *
          ∑ u ∈ ct.ubox, ∑ y ∈ range ct.Y,
            famF ct.b ct.P γ m ρ ε Rp (ct.pos x M u y).toNat := by
    intro x M
    rw [hc, hTdef, Finset.sum_product]
    simp only [hSdef, hfdef, Ctx.pos, add_assoc]
  unfold MC.modelMC
  simp only [e]

set_option maxHeartbeats 2000000 in
/-- **PROVED** (conditional on `MassMC`, `StabilityMC`): `SamplingMC` (the proof of
`H4.IntU.samplingU_holds` for the family summand and the `S⁺` law; the sampling step is
`samplingMC_at`). -/
theorem samplingMC_of_parts (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) (D q : ℕ)
    (hMass : MassMC b d q) (hStab : StabilityMC b d q) : SamplingMC b d γ D q := by
  have hreg := regimeU_and hMass hStab
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := hreg m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨k0, fun k hk0 hkl => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk0 hkl
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  have hd3' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hlamd : 0 < lam d := by unfold lam; positivity
  have hlam'd : lam d ≤ 1 / 3000 := by
    unfold lam
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set Δ : ℝ := 2 * lam d / (m : ℝ) ^ k with hΔdef
  have hΔ : 0 < Δ := by positivity
  refine ⟨min η0 (min (Δ / 10) (1 / 1000)),
    lt_min hη0 (lt_min (by positivity) (by norm_num)), fun η1 h1 h2 => ?_⟩
  have h2a : η1 < η0 := lt_of_lt_of_le h2 (min_le_left _ _)
  have h2b : η1 < Δ / 10 := lt_of_lt_of_le h2 ((min_le_right _ _).trans (min_le_left _ _))
  have h2c : η1 < 1 / 1000 := lt_of_lt_of_le h2 ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨χ0, hχ0, G⟩ := H η1 h1 h2a
  refine ⟨min χ0 1, lt_min hχ0 one_pos, fun χ hχ hχ' => ?_⟩
  obtain ⟨⟨cm, hcm, ηm, hηm, Gm⟩, ⟨c2, hc2, ηs, hηs, Gs⟩⟩ := G χ hχ (lt_of_lt_of_le hχ' (min_le_left _ _))
  have hχ1 : χ ≤ 1 := (lt_of_lt_of_le hχ' (min_le_right _ _)).le
  have hc : 0 < min (min cm c2) (1 / 20) := lt_min (lt_min hcm hc2) (by norm_num)
  refine ⟨min (min cm c2) (1 / 20), hc, min ηm ηs, lt_min hηm hηs, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  have hd3 : (3 : ℝ) ≤ P.natDegree := hd3'
  have hlam : 0 < lam P.natDegree := hlamd
  have hlam' : lam P.natDegree ≤ 1 / 3000 := hlam'd
  obtain ⟨Cm, hCm, νm, HM⟩ := Gm P rfl hlead CP hCP ν1 bands hbands
  obtain ⟨Cs, hCs, νs, HS⟩ := Gs P rfl hlead CP hCP ν1 bands hbands
  dsimp (config := { zeta := false }) only [withCP] at hbands HM HS ⊢
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  have hDl : Dl P.natDegree pr = Δ := rfl
  set HB : ℝ := 4 * ((P.natDegree : ℝ) + 1) / Δ with hHB
  have hHB0 : 0 ≤ HB := by positivity
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < b := by linarith
  have tend : ∀ s : ℝ, 0 < s → ∀ K : ℝ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → K ≤ ((b : ℝ) ^ ν) ^ s := by
    intro s hs K
    have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ s) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hs).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
    exact Filter.eventually_atTop.1 (ht.eventually_ge_atTop K)
  obtain ⟨νa, hνa⟩ := tend 0.049 (by norm_num) 2
  obtain ⟨νb, hνb⟩ := tend 0.849 (by norm_num) (4 * HB + 1)
  refine ⟨8 * Cm + 4 * Cs + 8, by positivity,
    max (max ν1 (max CP 1)) (max (max νm νs) (max νa νb)), ?_⟩
  intro ν hν a a' ha ha' Rp hRp mf ρ hF ε
  have hFm : FamOK b ν ηm mf ρ := famOK_mono (by omega) (min_le_left _ _) hF
  have hFs : FamOK b ν ηs mf ρ := famOK_mono (by omega) (min_le_right _ _) hF
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνone : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνm : νm ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hν
  have hνs : νs ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hν
  have hνa' : νa ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνb' : νb ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  have hXr : ct.Xr = X := rfl
  have hXnr : (ct.Xn : ℝ) = X := by simp [Ctx.Xn, ct, X]
  have hXn1 : 1 ≤ ct.Xn := by
    have : (1 : ℝ) ≤ ct.Xn := by rw [hXnr]; exact hX1
    exact_mod_cast this
  have hBν := hbands ν hν1
  have hctΔ : ct.Δ = Δ := rfl
  -- coordinates
  have hηle : ∀ h : ℕ, ct.η h ≤ η1 := by
    intro h
    show χ ^ (2 * h) * η1 ≤ η1
    have : χ ^ (2 * h) ≤ 1 := pow_le_one₀ hχ.le hχ1
    nlinarith
  have hη0' : ∀ h : ℕ, 0 ≤ ct.η h := fun h => by
    show 0 ≤ χ ^ (2 * h) * η1
    positivity
  have hRle : ∀ h : ℕ, (ct.R h : ℝ) ≤ X ^ η1 := by
    intro h
    refine (Nat.floor_le (Real.rpow_nonneg hX0.le _)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hX1 (hηle h)
  have hR1 : ∀ h : ℕ, 1 ≤ ct.R h := by
    intro h
    exact Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hX1 (hη0' h))
  have hXηΔ : X ^ η1 ≤ X ^ (Δ / 10) := Real.rpow_le_rpow_of_exponent_le hX1 h2b.le
  have hXη3 : X ^ η1 ≤ X ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 h2c.le
  have hu : ∀ u ∈ ct.ubox, ∀ h, (u h : ℝ) ≤ ct.Xr ^ (ct.Δ / 10) := by
    intro u hu h
    rw [Ctx.ubox, Fintype.mem_piFinset] at hu
    have h1 : u h < ct.R h := Finset.mem_range.1 (hu h)
    have h2 : (u h : ℝ) ≤ ct.R h := by exact_mod_cast h1.le
    rw [hXr, hctΔ]
    calc (u h : ℝ) ≤ ct.R h := h2
      _ ≤ X ^ η1 := hRle h
      _ ≤ X ^ (Δ / 10) := hXηΔ
  have huX : ∀ u ∈ ct.ubox, ∀ h, (u h : ℝ) ≤ X ^ (1 / 1000 : ℝ) := by
    intro u hu h
    rw [Ctx.ubox, Fintype.mem_piFinset] at hu
    have h1 : u h < ct.R h := Finset.mem_range.1 (hu h)
    have h2 : (u h : ℝ) ≤ ct.R h := by exact_mod_cast h1.le
    calc (u h : ℝ) ≤ ct.R h := h2
      _ ≤ X ^ η1 := hRle h
      _ ≤ X ^ (1 / 1000 : ℝ) := hXη3
  have hy : ∀ y < ct.Y, (y : ℝ) ≤ ct.Xr ^ (ct.Δ / 10) := by
    intro y hy
    have h2 : (y : ℝ) ≤ ct.Y := by exact_mod_cast hy.le
    rw [hXr, hctΔ]
    calc (y : ℝ) ≤ ct.Y := h2
      _ ≤ X ^ η1 := hRle ct.H
      _ ≤ X ^ (Δ / 10) := hXηΔ
  have hyX : ∀ y < ct.Y, (y : ℝ) ≤ X ^ (1 / 1000 : ℝ) := by
    intro y hy
    have h2 : (y : ℝ) ≤ ct.Y := by exact_mod_cast hy.le
    calc (y : ℝ) ≤ ct.Y := h2
      _ ≤ X ^ η1 := hRle ct.H
      _ ≤ X ^ (1 / 1000 : ℝ) := hXη3
  -- sizes of `b^{a_h}`, `M`, `Q`, `H`
  have hal : ∀ h : Fin ct.H, (b : ℝ) ^ (ct.bd.a h) ≤ X ^ (1 / 1000 : ℝ) := by
    intro h
    obtain ⟨-, -, -, -, l, -, -, e, he, e', -, -, hae⟩ := hBν.2.2.2.2 h h.2
    apply claim_sampling_powle b ν _ (by omega)
    have hemk : (e : ℝ) < (m : ℝ) ^ k := by
      exact_mod_cast claim_sampling_digitSet_lt m E k hE.2.1 e he
    have hmk : (0 : ℝ) < (m : ℝ) ^ k := by positivity
    have hfr : (e : ℝ) / (m : ℝ) ^ k ≤ 1 := (div_le_one hmk).2 hemk.le
    have hfr0 : 0 ≤ (e : ℝ) / (m : ℝ) ^ k := by positivity
    have hν0 : (0 : ℝ) ≤ ν := by positivity
    have hlo : 0 ≤ (a0 + lam P.natDegree * e / (m : ℝ) ^ k) * ν := by
      have : 0 ≤ lam P.natDegree * e / (m : ℝ) ^ k := by positivity
      nlinarith
    show ((bands ν).a h : ℝ) ≤ 1 / 1000 * ν
    rw [hae]
    refine (Nat.floor_le hlo).trans ?_
    have : lam P.natDegree * e / (m : ℝ) ^ k ≤ lam P.natDegree := by
      rw [mul_div_assoc]; nlinarith
    nlinarith
  have hMle : ∀ M ∈ ct.Mset, (M : ℝ) ≤ 2 * X ^ (1 / 20 : ℝ) := by
    intro M hM
    rw [Ctx.Mset, Finset.mem_Icc] at hM
    have h1 : (M : ℝ) ≤ 2 * ct.Xr ^ mu ct.d :=
      (Nat.cast_le.2 hM.2).trans (Nat.floor_le (by unfold Ctx.Xr; positivity))
    have hmu : mu ct.d ≤ 1 / 20 := by
      unfold mu
      split_ifs
      · norm_num
      · show lam P.natDegree ≤ 1 / 20
        linarith
    rw [hXr] at h1
    have := Real.rpow_le_rpow_of_exponent_le hX1 hmu
    linarith
  have hQ : (ct.Q : ℝ) ≤ X ^ (0.9 : ℝ) := by
    show ((b ^ Aex ν : ℕ) : ℝ) ≤ X ^ (0.9 : ℝ)
    push_cast
    apply claim_sampling_powle b ν _ (by omega)
    exact Nat.floor_le (by positivity)
  have hHle : (ct.H : ℝ) ≤ HB := by
    rw [hHB, ← hDl]
    exact claim_sampling_Hbound P pr ν (bands ν) hBν (by rw [hDl]; exact hΔ) hνCP hνone
  -- the shift bound
  have hXa := hνa ν hνa'
  have hXb := hνb ν hνb'
  have hS : ∀ M ∈ ct.Mset, ∀ u ∈ ct.ubox, ∀ y < ct.Y,
      ((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) + (ct.Q : ℤ) * y : ℤ) : ℝ) < ct.Xr ^ (0.95 : ℝ) ∧
      ∑ h : Fin ct.H, ct.q h M * (u h : ℤ) + (ct.Q : ℤ) * y ≤ ct.Xn := by
    intro M hM u hu y hy
    have hterm : ∀ h : Fin ct.H, ((ct.q h M * (u h : ℤ) : ℤ) : ℝ) ≤ 2 * X ^ (0.052 : ℝ) := by
      intro h
      have e1 : ((ct.q h M * (u h : ℤ) : ℤ) : ℝ) = (b : ℝ) ^ (ct.bd.a h) * M * u h := by
        unfold Ctx.q; push_cast; rfl
      rw [e1]
      have hp : X ^ (1 / 1000 : ℝ) * (2 * X ^ (1 / 20 : ℝ)) * X ^ (1 / 1000 : ℝ)
          = 2 * X ^ (0.052 : ℝ) := by
        rw [show (0.052 : ℝ) = 1 / 1000 + 1 / 20 + 1 / 1000 by norm_num,
          Real.rpow_add hX0, Real.rpow_add hX0]
        ring
      rw [← hp]
      have hu0 : (0 : ℝ) ≤ u h := by positivity
      have hM0 : (0 : ℝ) ≤ M := by positivity
      exact mul_le_mul (mul_le_mul (hal h) (hMle M hM) hM0 (by positivity)) (huX u hu h) hu0
        (by positivity)
    have hsum : ((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) : ℤ) : ℝ) ≤ HB * (2 * X ^ (0.052 : ℝ)) := by
      rw [Int.cast_sum]
      calc ∑ h : Fin ct.H, ((ct.q h M * (u h : ℤ) : ℤ) : ℝ)
          ≤ ∑ h : Fin ct.H, 2 * X ^ (0.052 : ℝ) := Finset.sum_le_sum fun h _ => hterm h
        _ = (ct.H : ℝ) * (2 * X ^ (0.052 : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ HB * (2 * X ^ (0.052 : ℝ)) := mul_le_mul_of_nonneg_right hHle (by positivity)
    have hQy : (((ct.Q : ℤ) * y : ℤ) : ℝ) ≤ X ^ (0.901 : ℝ) := by
      push_cast
      have hp : X ^ (0.9 : ℝ) * X ^ (1 / 1000 : ℝ) = X ^ (0.901 : ℝ) := by
        rw [← Real.rpow_add hX0]; norm_num
      rw [← hp]
      exact mul_le_mul (hQ) (hyX y hy) (by positivity) (by positivity)
    have hsplit1 : X ^ (0.901 : ℝ) = X ^ (0.849 : ℝ) * X ^ (0.052 : ℝ) := by
      rw [← Real.rpow_add hX0]; norm_num
    have hsplit2 : X ^ (0.95 : ℝ) = X ^ (0.049 : ℝ) * X ^ (0.901 : ℝ) := by
      rw [← Real.rpow_add hX0]; norm_num
    have hp52 : 0 < X ^ (0.052 : ℝ) := by positivity
    have hp901 : 0 < X ^ (0.901 : ℝ) := by positivity
    have k1 : HB * (2 * X ^ (0.052 : ℝ)) ≤ X ^ (0.901 : ℝ) / 2 := by
      rw [hsplit1]
      have := mul_le_mul_of_nonneg_right hXb hp52.le
      nlinarith
    have k2 : 2 * X ^ (0.901 : ℝ) ≤ X ^ (0.95 : ℝ) := by
      rw [hsplit2]; exact mul_le_mul_of_nonneg_right hXa hp901.le
    have hlt : ((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) + (ct.Q : ℤ) * y : ℤ) : ℝ)
        < X ^ (0.95 : ℝ) := by
      rw [Int.cast_add]
      linarith
    refine ⟨by rw [hXr]; exact hlt, ?_⟩
    have h95 : X ^ (0.95 : ℝ) ≤ X := by
      calc X ^ (0.95 : ℝ) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        _ = X := Real.rpow_one X
    have : ((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) + (ct.Q : ℤ) * y : ℤ) : ℝ) ≤ ((ct.Xn : ℤ) : ℝ) := by
      rw [Int.cast_natCast, hXnr]; linarith
    exact_mod_cast this
  -- the sampling step at scale `ν`
  have hmain := samplingMC_at ct mf ρ ε γ Rp a a' hXn1 ha ha' (Cm * X ^ (-cm)) (Cs * X ^ (-c2))
    (HM ν hνm mf ρ hFm).2 (fun u y hu hy => HS ν hνs mf ρ hFs u y hu hy) hu hy hS hR1 (hR1 _)
  rw [hXnr, hXr] at hmain
  refine hmain.trans ?_
  set c := min (min cm c2) (1 / 20 : ℝ) with hcdef
  have hcm' : c ≤ cm := (min_le_left _ _).trans (min_le_left _ _)
  have hc2' : c ≤ c2 := (min_le_left _ _).trans (min_le_right _ _)
  have hc20 : c ≤ 1 / 20 := min_le_right _ _
  have ex : ∀ t : ℝ, c ≤ t → X * X ^ (-t) ≤ X ^ (1 - c) := by
    intro t ht
    rw [show X * X ^ (-t) = X ^ (1 - t) by
      rw [sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_one]]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have e1 := ex cm hcm'
  have e2 := ex c2 hc2'
  have hceil : (⌈X ^ (0.95 : ℝ)⌉₊ : ℝ) ≤ 2 * X ^ (1 - c) := by
    have h1 : (⌈X ^ (0.95 : ℝ)⌉₊ : ℝ) < X ^ (0.95 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : X ^ (0.95 : ℝ) ≤ X ^ (1 - c) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have h3 : 1 ≤ X ^ (1 - c) := Real.one_le_rpow hX1 (by linarith)
    linarith
  have k1 := mul_le_mul_of_nonneg_left e1 hCm
  have k2 := mul_le_mul_of_nonneg_left e2 hCs
  have hrw : 4 * X * (2 * (Cm * X ^ (-cm)) + Cs * X ^ (-c2))
      = 8 * (Cm * (X * X ^ (-cm))) + 4 * (Cs * (X * X ^ (-c2))) := by ring
  rw [hrw]
  nlinarith


/-- **G4 assembly, sampling and low parts split**. -/
theorem mcSingle_of_parts_SL (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ)
    (hH : HighMC b d γ 1 q) (h9 : Eq9MC b d q) (hbd : BlockDelMC b hb d γ 1 q)
    (hM : MassMC b d q) (hSt : StabilityMC b d q) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MCSingle b P γ q u₀ c η :=
  mcSingle_of_claims_low b hb d hd γ hγ q (samplingMC_of_parts b hb d hd γ 1 q hM hSt) hH h9 hbd hM

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.samplingMC_at
#print axioms H4P.HL.UR.DC.IntMC.samplingMC_of_parts
#print axioms H4P.HL.UR.DC.IntMC.mcSingle_of_parts_SL
