import DigitSums.H4P.HL.UR.CubeBox.IntMCQ
import DigitSums.H4.IntQUniformA

/-!
# App. G, degree 2: `SamplingMCQ` PROVED (no open input)

At d = 2 the law of `(x, M)` is the IntQ law `C2.jw` (no `S⁺`, no active slot), so the sampling
step of INT §6 ¶2 for the family summand needs only the IntQ mass and stability bounds
(`H4.IntQU.massQU_holds`, `stabilityQU_holds`), which do not see labels or offsets
(G3-CORNERS §15.1).

* `samplingMCQ_at`: the sampling step at one scale (`claim_sampling_core` with `f = famF`,
  `J = C2.jw`);
* `samplingMCQ_of : MassQU → StabilityQU → SamplingMCQ`, **`samplingMCQ_holds`**;
* the assembly with the remaining open nodes is `IntMCQFinal.mcSingleQ_of_open`.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMCQ

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC
open H4.Int
open H4.IntQ
open H4.IntU (withCP ForPU)
open H4.IntQU (RegimeQU regimeQU_and regimeQU_mono MassQU StabilityQU massQU_holds stabilityQU_holds)
open scoped Classical

/-- **PROVED**: the sampling step at one scale for the family (port of `IntMC.samplingMC_at` to the IntQ law). -/
theorem samplingMCQ_at (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ)
    (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (Rp : ℝ[X]) (a a' : ℕ) (hXn : 1 ≤ ct.Xn)
    (ha : ct.Xn ≤ a) (ha' : a' ≤ 2 * ct.Xn) (em εs : ℝ)
    (hem : ∑ x ∈ range (4 * ct.Xn),
      |∑ M ∈ C2.Mset ct, C2.jw ct x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹| ≤ em)
    (hes : ∀ (u : Fin ct.H → ℕ → ℤ) (y : ℕ → ℤ),
      (∀ h M, (|u h M| : ℝ) ≤ ct.Xr ^ (ct.Δ / 10)) → (∀ M, (|y M| : ℝ) ≤ ct.Xr ^ (ct.Δ / 10)) →
      ∑ x ∈ Ico (-(ct.Xn : ℤ)) (5 * ct.Xn), ∑ M ∈ C2.Mset ct,
        |C2.Wext ct 1 (x + ∑ h : Fin ct.H, ct.q h M * u h M + (ct.Q : ℤ) * y M) M
            - C2.Wext ct 1 x M|
          / C2.Z ct 1 / (4 * (ct.Xn : ℝ) * (C2.Mset ct).card) ≤ εs)
    (hu : ∀ u ∈ ct.ubox, ∀ h, (u h : ℝ) ≤ ct.Xr ^ (ct.Δ / 10))
    (hy : ∀ y < ct.Y, (y : ℝ) ≤ ct.Xr ^ (ct.Δ / 10))
    (hS : ∀ M ∈ C2.Mset ct, ∀ u ∈ ct.ubox, ∀ y < ct.Y,
      ((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) + (ct.Q : ℤ) * y : ℤ) : ℝ) < ct.Xr ^ (0.95 : ℝ) ∧
      ∑ h : Fin ct.H, ct.q h M * (u h : ℤ) + (ct.Q : ℤ) * y ≤ ct.Xn)
    (hR : ∀ h, 1 ≤ ct.R h) (hY : 1 ≤ ct.Y) :
    ‖∑ n ∈ Ico a a', famF ct.b ct.P γ m ρ ε Rp n‖ ≤ 4 * ct.Xn * MCQ.modelQ ct m ρ ε γ Rp a a'
      + 4 * ct.Xn * (2 * em + εs) + 4 * (⌈ct.Xr ^ (0.95 : ℝ)⌉₊ : ℝ) := by
  set T := ct.ubox ×ˢ range ct.Y with hTdef
  have hT : T.Nonempty := by
    refine ⟨(fun _ => 0, 0), ?_⟩
    simp only [hTdef, Finset.mem_product, Ctx.ubox, Fintype.mem_piFinset, Finset.mem_range]
    exact ⟨fun h => by have := hR h; omega, by omega⟩
  set S : (Fin ct.H → ℕ) × ℕ → ℕ → ℤ :=
    fun i M => ∑ h : Fin ct.H, ct.q h M * (i.1 h : ℤ) + (ct.Q : ℤ) * i.2 with hSdef
  set f : ℤ → ℂ := fun n => famF ct.b ct.P γ m ρ ε Rp n.toNat with hfdef
  have hJs : ∀ x M, ¬ (0 ≤ x ∧ x < 4 * (ct.Xn : ℤ)) → C2.jw ct x M = 0 := by
    intro x M hx
    unfold C2.jw C2.Wext
    rw [if_neg hx]; simp
  have hf : ∀ n, ‖f n‖ ≤ 1 := by
    intro n; simp only [hfdef]; rw [MC.norm_famF]
  have hS0 : ∀ i ∈ T, ∀ M ∈ C2.Mset ct, 0 ≤ S i M := by
    intro i _ M _
    simp only [hSdef]
    refine add_nonneg (Finset.sum_nonneg fun h _ => mul_nonneg ?_ (by positivity)) (by positivity)
    unfold Ctx.q; positivity
  have hSρ : ∀ i ∈ T, ∀ M ∈ C2.Mset ct, (S i M : ℝ) < ct.Xr ^ (0.95 : ℝ) := by
    intro i hi M hM
    rw [hTdef, Finset.mem_product, Finset.mem_range] at hi
    exact (hS M hM i.1 hi.1 i.2 hi.2).1
  have hSX : ∀ i ∈ T, ∀ M ∈ C2.Mset ct, S i M ≤ ct.Xn := by
    intro i hi M hM
    rw [hTdef, Finset.mem_product, Finset.mem_range] at hi
    exact (hS M hM i.1 hi.1 i.2 hi.2).2
  have hes' : ∀ i ∈ T, ∑ x ∈ Ico (-(ct.Xn : ℤ)) (5 * ct.Xn), ∑ M ∈ C2.Mset ct,
      |C2.jw ct (x + S i M) M - C2.jw ct x M| ≤ εs := by
    intro i hi
    rw [hTdef, Finset.mem_product, Finset.mem_range] at hi
    have hb := hes (fun h _ => (i.1 h : ℤ)) (fun _ => (i.2 : ℤ))
      (fun h _ => by simpa using hu i.1 hi.1 h) (fun _ => by simpa using hy i.2 hi.2)
    refine le_of_eq_of_le (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => ?_) hb
    have hZ := C2.Z_nonneg ct 1
    have hK : (0 : ℝ) ≤ 4 * (ct.Xn : ℝ) * (C2.Mset ct).card := by positivity
    unfold C2.jw
    rw [← sub_div, ← sub_div, abs_div, abs_div, abs_of_nonneg hZ, abs_of_nonneg hK, add_assoc]
  have core := claim_sampling_core ct.Xn hXn (C2.Mset ct) (C2.jw ct) (C2.jw_nonneg ct) hJs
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
  unfold MCQ.modelQ
  simp only [e]

set_option maxHeartbeats 4000000 in
/-- **PROVED** (from the IntQ mass and stability, which do not see labels): `SamplingMCQ`
(the proof of `H4.IntQU.samplingQU_of` with the family summand; offset exponent `η = 1`, unused). -/
theorem samplingMCQ_of (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D q : ℕ)
    (hmass : MassQU b) (hstab : StabilityQU b) : SamplingMCQ b γ D q := by
  have hreg := regimeQU_and hmass hstab
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := hreg m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨k0, fun k hk0 hkl => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk0 hkl
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  have hlamv2 : lam 2 = 1 / 2000 := by unfold lam; norm_num
  set Δ2 : ℝ := 2 * lam 2 / (m : ℝ) ^ k with hΔ2def
  have hΔ2 : 0 < Δ2 := by rw [hΔ2def, hlamv2]; positivity
  refine ⟨min η0 (min (Δ2 / 10) (1 / 1000)),
    lt_min hη0 (lt_min (by positivity) (by norm_num)), fun η1 h1 h2 => ?_⟩
  have h2a : η1 < η0 := lt_of_lt_of_le h2 (min_le_left _ _)
  have h2b2 : η1 < Δ2 / 10 := lt_of_lt_of_le h2 ((min_le_right _ _).trans (min_le_left _ _))
  have h2c : η1 < 1 / 1000 := lt_of_lt_of_le h2 ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨χ0, hχ0, G⟩ := H η1 h1 h2a
  refine ⟨min χ0 1, lt_min hχ0 one_pos, fun χ hχ hχ' => ?_⟩
  obtain ⟨⟨cm, hcm, FM⟩, ⟨c2, hc2, FS⟩⟩ := G χ hχ (lt_of_lt_of_le hχ' (min_le_left _ _))
  have hχ1 : χ ≤ 1 := (lt_of_lt_of_le hχ' (min_le_right _ _)).le
  have hc : 0 < min (min cm c2) (1 / 20) := lt_min (lt_min hcm hc2) (by norm_num)
  refine ⟨min (min cm c2) (1 / 20), hc, 1, one_pos, fun P hd hlead CP hCP ν1 bands hbands => ?_⟩
  obtain ⟨Cm, hCm, νm, HM⟩ := FM P hd hlead CP hCP ν1 bands hbands
  obtain ⟨Cs, hCs, νs, HS⟩ := FS P hd hlead CP hCP ν1 bands hbands
  dsimp (config := { zeta := false }) only [withCP] at HM HS hbands ⊢
  have hE : HaightOK P.natDegree m E := by rw [hd]; exact hE
  have ha1 : lam P.natDegree ≤ a0 := by rw [hd]; exact ha1
  have ha2 : a0 ≤ 2 * lam P.natDegree := by rw [hd]; exact ha2
  have hlamv : lam P.natDegree = 1 / 2000 := by rw [hd]; exact hlamv2
  have hlam : 0 < lam P.natDegree := by rw [hlamv]; norm_num
  set Δ : ℝ := 2 * lam P.natDegree / (m : ℝ) ^ k with hΔdef
  have hΔ : 0 < Δ := by positivity
  have hΔΔ2 : Δ = Δ2 := by rw [hΔdef, hΔ2def, hd]
  have h2b : η1 < Δ / 10 := by rw [hΔΔ2]; exact h2b2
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
  obtain ⟨νb, hνb⟩ := tend 0.848 (by norm_num) (4 * HB + 1)
  refine ⟨8 * Cm + 4 * Cs + 8, by positivity,
    max (max ν1 (max CP 1)) (max (max νm νs) (max νa νb)), ?_⟩
  intro ν hν a a' ha ha' Rp hRp mf ρ _hF ε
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
  -- sizes of `b^{a_h}` (`a_h ≤ 3λν = .0015ν ≤ .002ν` at `d = 2`), `M`, `Q`, `H`
  have hal : ∀ h : Fin ct.H, (b : ℝ) ^ (ct.bd.a h) ≤ X ^ (1 / 500 : ℝ) := by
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
    show ((bands ν).a h : ℝ) ≤ 1 / 500 * ν
    rw [hae]
    refine (Nat.floor_le hlo).trans ?_
    have : lam P.natDegree * e / (m : ℝ) ^ k ≤ lam P.natDegree := by
      rw [mul_div_assoc]; nlinarith
    have hs3 : a0 + lam P.natDegree * e / (m : ℝ) ^ k ≤ 1 / 500 := by
      have ha2' := ha2
      rw [hlamv] at this ha2' ⊢
      linarith
    exact mul_le_mul_of_nonneg_right hs3 hν0
  have hMle : ∀ M ∈ C2.Mset ct, (M : ℝ) ≤ 2 * X ^ (1 / 20 : ℝ) := by
    intro M hM
    rw [C2.Mset, Finset.mem_Icc] at hM
    have h1 : (M : ℝ) ≤ 2 * ct.Xr ^ muQ :=
      (Nat.cast_le.2 hM.2).trans (Nat.floor_le (by unfold Ctx.Xr; positivity))
    rw [hXr, show muQ = (1 / 20 : ℝ) by unfold muQ; norm_num] at h1
    exact h1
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
  have hS : ∀ M ∈ C2.Mset ct, ∀ u ∈ ct.ubox, ∀ y < ct.Y,
      ((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) + (ct.Q : ℤ) * y : ℤ) : ℝ) < ct.Xr ^ (0.95 : ℝ) ∧
      ∑ h : Fin ct.H, ct.q h M * (u h : ℤ) + (ct.Q : ℤ) * y ≤ ct.Xn := by
    intro M hM u hu y hy
    have hterm : ∀ h : Fin ct.H, ((ct.q h M * (u h : ℤ) : ℤ) : ℝ) ≤ 2 * X ^ (0.053 : ℝ) := by
      intro h
      have e1 : ((ct.q h M * (u h : ℤ) : ℤ) : ℝ) = (b : ℝ) ^ (ct.bd.a h) * M * u h := by
        unfold Ctx.q; push_cast; rfl
      rw [e1]
      have hp : X ^ (1 / 500 : ℝ) * (2 * X ^ (1 / 20 : ℝ)) * X ^ (1 / 1000 : ℝ)
          = 2 * X ^ (0.053 : ℝ) := by
        rw [show (0.053 : ℝ) = 1 / 500 + 1 / 20 + 1 / 1000 by norm_num,
          Real.rpow_add hX0, Real.rpow_add hX0]
        ring
      rw [← hp]
      have hu0 : (0 : ℝ) ≤ u h := by positivity
      have hM0 : (0 : ℝ) ≤ M := by positivity
      exact mul_le_mul (mul_le_mul (hal h) (hMle M hM) hM0 (by positivity)) (huX u hu h) hu0
        (by positivity)
    have hsum : ((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) : ℤ) : ℝ) ≤ HB * (2 * X ^ (0.053 : ℝ)) := by
      rw [Int.cast_sum]
      calc ∑ h : Fin ct.H, ((ct.q h M * (u h : ℤ) : ℤ) : ℝ)
          ≤ ∑ h : Fin ct.H, 2 * X ^ (0.053 : ℝ) := Finset.sum_le_sum fun h _ => hterm h
        _ = (ct.H : ℝ) * (2 * X ^ (0.053 : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ HB * (2 * X ^ (0.053 : ℝ)) := mul_le_mul_of_nonneg_right hHle (by positivity)
    have hQy : (((ct.Q : ℤ) * y : ℤ) : ℝ) ≤ X ^ (0.901 : ℝ) := by
      push_cast
      have hp : X ^ (0.9 : ℝ) * X ^ (1 / 1000 : ℝ) = X ^ (0.901 : ℝ) := by
        rw [← Real.rpow_add hX0]; norm_num
      rw [← hp]
      exact mul_le_mul (hQ) (hyX y hy) (by positivity) (by positivity)
    have hsplit1 : X ^ (0.901 : ℝ) = X ^ (0.848 : ℝ) * X ^ (0.053 : ℝ) := by
      rw [← Real.rpow_add hX0]; norm_num
    have hsplit2 : X ^ (0.95 : ℝ) = X ^ (0.049 : ℝ) * X ^ (0.901 : ℝ) := by
      rw [← Real.rpow_add hX0]; norm_num
    have hp53 : 0 < X ^ (0.053 : ℝ) := by positivity
    have hp901 : 0 < X ^ (0.901 : ℝ) := by positivity
    have k1 : HB * (2 * X ^ (0.053 : ℝ)) ≤ X ^ (0.901 : ℝ) / 2 := by
      rw [hsplit1]
      have := mul_le_mul_of_nonneg_right hXb hp53.le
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
    have : ((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) + (ct.Q : ℤ) * y : ℤ) : ℝ)
        ≤ ((ct.Xn : ℤ) : ℝ) := by
      rw [Int.cast_natCast, hXnr]; linarith
    exact_mod_cast this
  -- the sampling step at scale `ν`
  have hmain := samplingMCQ_at ct mf ρ ε γ Rp a a' hXn1 ha ha' (Cm * X ^ (-cm)) (Cs * X ^ (-c2))
    (HM ν hνm).2 (fun u y hu hy => HS ν hνs u y hu hy) hu hy hS hR1 (hR1 _)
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



/-- **PROVED**: `SamplingMCQ` holds (no open input). -/
theorem samplingMCQ_holds (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D q : ℕ) : SamplingMCQ b γ D q :=
  samplingMCQ_of b hb γ D q (massQU_holds b hb) (stabilityQU_holds b hb)

end H4P.HL.UR.DC.IntMCQ

#print axioms H4P.HL.UR.DC.IntMCQ.samplingMCQ_at
#print axioms H4P.HL.UR.DC.IntMCQ.samplingMCQ_of
#print axioms H4P.HL.UR.DC.IntMCQ.samplingMCQ_holds
