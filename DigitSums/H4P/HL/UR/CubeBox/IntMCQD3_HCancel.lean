import DigitSums.H4P.HL.UR.CubeBox.IntMCQD3_HPoint

/-!
# App. G, d = 2, §6 cancellation (MCQD3): `HCancelMCQ` from a Cauchy-step node and a guard node

Port of `IntMC.hCancelMC_of_parts` (`IntMCHighG`) to the d = 2 family: the stage law is
`MQH.lawKQ` (`(x, M)` from `C2.jw`), the `(x, M)` mass is the proved `H4.IntQU.massQUd_holds`, the
band count is `hbound_explicitQU`, the ratio `G_h/R_h` is `hRatioQUd_holds`.

Nodes (closed `Prop`s, general `d` with `d = 2` used; `CauchyStepMCQd b 2 q` etc.):
* `CauchyStepMCQd`: `MQC.CSAtQ` for every label (INT (6) for `P(m · + ρ ι)` on the support of
  `C2.W`, i.e. of the weight of `P` itself), `c40` and `η` before `P`;
* `GuardMCQd`: the guard count of every label `P(m · + ρ ι)` under the IntQ law `C2.jw`.

**`hCancelMCQd_of_parts : CauchyStepMCQd → GuardMCQd → HCancelMCQd`** and
**`hCancelMCQ_of_parts : CauchyStepMCQd b 2 q → GuardMCQd b 2 q → HCancelMCQ b γ q`** (PROVED).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMCQD2

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCQ
open H4.Int H4.IntQ
open H4.IntU (withCP ForPU)
open H4.IntQU (RegimeQU regimeQU_and regimeQU_mono massQUd_holds hbound_explicitQU hRatioQUd_holds
  hParamsQUd hMfactsQUd)
open scoped Classical

/-- INT (6) per label on the support of the IntQ weight `C2.W` (d = 2), `c40` and `η`
before `P`. -/
def CauchyStepMCQd (b d q : ℕ) : Prop :=
  RegimeQU d (fun pr => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 → c4 < c40 → ∃ η : ℝ, 0 < η ∧
    ForPU b d pr (fun P cts => CPOKM b P (cts 0).pr.CP → ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ → ∀ ι : Fin q → Bool,
        MQC.CSAtQ (cts ν) m ρ ι c4))

/-- the guard count (INT §6 ¶3) of every label under the IntQ law `C2.jw` (d = 2), `c40`, the saving and `η`
before `P` (G3-CORNERS §6: each label `P(m x + ρ ι)` has degree `d` and leading coefficient
`a_d m^d`). -/
def GuardMCQd (b d q : ℕ) : Prop :=
  RegimeQU d (fun pr => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 → c4 < c40 → ∃ c : ℝ, 0 < c ∧
    ∃ η : ℝ, 0 < η ∧ ForPU b d pr (fun P cts => CPOKM b P (cts 0).pr.CP → ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
      ∀ ι : Fin q → Bool, ∀ l : ℕ, (1.79 : ℝ) * ν ≤ l →
        (l : ℝ) + (cts ν).wd ((cts ν).H - 1) ≤ P.natDegree * ν + (cts ν).pr.CP →
        ∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ C2.Mset (cts ν), C2.jw (cts ν) x M *
          ((((cts ν).ubox ×ˢ Finset.range (cts ν).Y).filter (fun uy =>
            H4.dist1 (((P.eval ((m : ℤ) * (cts ν).pos x M uy.1 uy.2 + ρ ι) : ℤ) : ℝ) / (b : ℝ) ^ l)
              ≤ ((b : ℝ) ^ ν) ^ (-c4))).card : ℝ) /
            ((∏ h : Fin (cts ν).H, ((cts ν).R h : ℝ)) * (cts ν).Y)
          ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-- `HCancelMCQ` with the degree as a variable (`HCancelMCQd b 2 γ q` is `HCancelMCQ b γ q`). -/
def HCancelMCQd (b d : ℕ) (γ : ℝ) (q : ℕ) : Prop :=
  RegimeQU d (fun pr => ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPU b d pr (fun P cts => CPOKM b P (cts 0).pr.CP → ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Rp : ℝ[X], ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ,
      FamOK b ν η m ρ → ∀ ε : (Fin q → Bool) → ℕ, ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q,
        (cts ν).SchedOK ms.s → MC.INTP (cts ν) ms → ∀ k < N,
          MQH.PhiHQ (cts ν) m ρ ms (k + 1) k (claim_high_bands_deleted_hc (cts ν) ms.s k) ε γ Rp
            ≤ MQH.PhiHQ (cts ν) m ρ ms (k + 1) (k + 1)
                (claim_high_bands_deleted_hc (cts ν) ms.s k) ε γ Rp
              + C * ((b : ℝ) ^ ν) ^ (-c)))

theorem hCancelMCQ_iff (b : ℕ) (γ : ℝ) (q : ℕ) : HCancelMCQd b 2 γ q ↔ HCancelMCQ b γ q := Iff.rfl

set_option maxHeartbeats 4000000 in
/-- **`HCancelMCQd` PROVED** (d = 2) from the family Cauchy step and the family guard (the
`(x, M)` mass is the proved IntQ `massQUd_holds`). -/
theorem hCancelMCQd_of_parts (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (γ : ℝ) (q : ℕ)
    (hCS : CauchyStepMCQd b d q) (hGd : GuardMCQd b d q) :
    HCancelMCQd b d γ q := by
  have H := regimeQU_and hCS (regimeQU_and hGd (regimeQU_and (massQUd_holds b hb d hd)
    (regimeQU_and (hRatioQUd_holds b hb d hd) (regimeQU_and (hParamsQUd d hd) (hMfactsQUd d)))))
  intro mm E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := H mm E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0', hη0', H2⟩ := hk k hk1 hk2
  refine ⟨η0', hη0', fun η1 hη1a hη1b => ?_⟩
  obtain ⟨χ0', hχ0', G⟩ := H2 η1 hη1a hη1b
  refine ⟨χ0', hχ0', fun χ hχa hχb => ?_⟩
  obtain ⟨⟨c40, hc40, hcs⟩, ⟨c40', hc40', hgd⟩, ⟨cM, hcM, hMa'⟩, ⟨cr, hcr, hRa⟩,
    ⟨hη0, hηΔ, hχ0, hχ1⟩, hm1, _, _⟩ := G χ hχa hχb
  intro Nmax
  set c4 : ℝ := min c40 c40' / 2 with hc4
  have hc4p : 0 < c4 := by positivity
  have hc4a : c4 < c40 := by
    have := min_le_left c40 c40'; rw [hc4]; linarith
  have hc4b : c4 < c40' := by
    have := min_le_right c40 c40'; rw [hc4]; linarith
  obtain ⟨ηC, hηC, hcs'⟩ := hcs c4 hc4p hc4a
  obtain ⟨cg, hcg, ηG, hηG, hg0⟩ := hgd c4 hc4p hc4b
  refine ⟨min cg cr, lt_min hcg hcr, min ηC ηG, lt_min hηC hηG, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands hCPM
  obtain ⟨ν2, hcsν⟩ := hcs' P hPd hlead CP hCP ν1 bands hbands hCPM
  obtain ⟨Cg, hCg, ν3, hg⟩ := hg0 P hPd hlead CP hCP ν1 bands hbands hCPM
  obtain ⟨CM, _, νM, hMν⟩ := hMa' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cr, hCr, νR, hr⟩ := hRa P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, hLm⟩ := claim_high_bands_deleted_small b hb CM cM hcM
  subst hPd
  dsimp (config := { zeta := false }) only [withCP] at hbands hcsν hg hMν hr hη0 hηΔ hχ0 hχ1 hm1 ⊢
  set pr : Prm := ⟨mm, E, a0, k, CP, η1, χ⟩ with hpr
  replace hη0 : 0 < pr.η1 := hη0
  replace hηΔ : pr.η1 ≤ Dl P.natDegree pr / 80 := hηΔ
  replace hχ0 : 0 < pr.χ := hχ0
  replace hχ1 : pr.χ ≤ 1 := hχ1
  replace hm1 : 1 ≤ pr.m := hm1
  obtain ⟨Hmax, hHmax⟩ : ∃ Hmax : ℕ, ∀ ν, ν1 ≤ ν → pr.CP ≤ ν → 1 ≤ ν → (bands ν).H ≤ Hmax :=
    ⟨_, hbound_explicitQU P hd pr hm1 ν1 bands hbands⟩
  set Δ : ℝ := Dl P.natDegree pr with hΔdef
  have hΔ : 0 < Δ := by linarith
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht1 : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ (3 * Δ / 80)) Filter.atTop
      Filter.atTop := (tendsto_rpow_atTop (by positivity)).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  obtain ⟨νa, hνa⟩ := Filter.eventually_atTop.1 (ht1.eventually_ge_atTop (1 + (Nmax : ℝ)))
  refine ⟨2 * (2 ^ Nmax * (Cg + 8 * Nmax * (Hmax * Cr))), by positivity,
    max (max ν1 (max CP 200)) (max (max ν2 ν3) (max (max νM νR) (max νL νa))), fun ν hν => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hν200 : 200 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνr : max (max ν2 ν3) (max (max νM νR) (max νL νa)) ≤ ν := le_trans (le_max_right _ _) hν
  have hν2 : ν2 ≤ ν := by omega
  have hν3 : ν3 ≤ ν := by omega
  have hνM : νM ≤ ν := by omega
  have hνR : νR ≤ ν := by omega
  have hνL : νL ≤ ν := by omega
  have hνa' : νa ≤ ν := by omega
  have hH := hHmax ν hν1 hνCP (by omega)
  have hBOK := hbands ν hν1
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  intro Rp m ρ hFam ε N hN ms hsOK hsINT k' hk'
  have hb1' : 1 ≤ b := by omega
  have hFC : FamOK b ν ηC m ρ :=
    famOK_mono hb1' (min_le_left _ _) hFam
  have hFG : FamOK b ν ηG m ρ :=
    famOK_mono hb1' (min_le_right _ _) hFam
  have hbc : 1 ≤ ct.b := hb1'
  have hηc : 0 ≤ ct.pr.η1 := hη0.le
  have hR := claim_high_bands_deleted_R_one_le ct hbc hηc
  have hG := claim_high_bands_deleted_G_one_le' ct hbc hηc
  have hY : 1 ≤ ct.Y := claim_high_bands_deleted_R_one_le ct hbc hηc _
  have hb2 : 2 ≤ ct.b := hb
  have hjw : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), C2.jw ct x M ≤ 2 := by
    have hm := (hMν ν hνM).1
    have := (abs_le.1 hm).2
    have h3 := hLm ν hνL
    linarith
  -- `R_i + N G_i ≤ X^{Δ/20}`
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  have hXrn : 0 ≤ ct.Xr := hX0.le
  have hηh : ∀ h : ℕ, ct.η h ≤ pr.η1 := by
    intro h
    show pr.χ ^ (2 * h) * pr.η1 ≤ pr.η1
    have : pr.χ ^ (2 * h) ≤ 1 := pow_le_one₀ hχ0.le hχ1
    nlinarith
  have hηh0 : ∀ h : ℕ, 0 ≤ ct.η h := fun h => by
    show 0 ≤ pr.χ ^ (2 * h) * pr.η1
    positivity
  have hRle : ∀ h : ℕ, (ct.R h : ℝ) ≤ X ^ (Δ / 80) := by
    intro h
    refine (Nat.floor_le (Real.rpow_nonneg hXrn _)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hX1 ((hηh h).trans hηΔ)
  have hGle : ∀ h : ℕ, (ct.G h : ℝ) ≤ X ^ (Δ / 80) := by
    intro h
    refine (Nat.floor_le (Real.rpow_nonneg hXrn _)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [hηh h, hηh0 h])
  have hsmall : ∀ i : Fin ct.H, (ct.R i : ℝ) + N * ct.G i ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 20) := by
    intro i
    have hNr : (N : ℝ) ≤ Nmax := by exact_mod_cast hN
    have h1 := hνa ν hνa'
    have hsplit : X ^ (Δ / 20) = X ^ (Δ / 80) * X ^ (3 * Δ / 80) := by
      rw [← Real.rpow_add hX0]; congr 1; ring
    have h80 : 0 ≤ X ^ (Δ / 80) := by positivity
    show (ct.R i : ℝ) + N * ct.G i ≤ X ^ (Δ / 20)
    rw [hsplit]
    calc (ct.R i : ℝ) + N * ct.G i ≤ X ^ (Δ / 80) + Nmax * X ^ (Δ / 80) := by
          have := hGle i
          have := hRle i
          nlinarith [Nat.cast_nonneg (α := ℝ) (ct.G i), Nat.cast_nonneg (α := ℝ) N]
      _ = X ^ (Δ / 80) * (1 + Nmax) := by ring
      _ ≤ X ^ (Δ / 80) * X ^ (3 * Δ / 80) := mul_le_mul_of_nonneg_left h1 h80
  set kk : Fin N := ⟨k', hk'⟩ with hkk
  have hhc : claim_high_bands_deleted_hc ct ms.s k' = (ms.s.band kk : ℕ) := by
    unfold claim_high_bands_deleted_hc; rw [dif_pos hk']
  rw [hhc]
  have hCSk : MQC.CSAtQ ct m ρ (ms.lab kk) c4 := hcsν ν hν2 m ρ hFC (ms.lab kk)
  -- pointwise cancellation
  have hstep : ∀ x M u t t', M ∈ (C2.Mset ct) → u ∈ ct.ubox → t ∈ ct.tbox ms.s → t' ∈ ct.tbox ms.s →
      MQH.lawKQ ct m ρ ms (k' + 1) x M u t t' *
        ‖MC.innerP ct m ρ ms (k' + 1) k' (ms.s.band kk) ε γ Rp x M u t t'‖ ≤
      MQH.lawKQ ct m ρ ms (k' + 1) x M u t t' *
        ‖MC.innerP ct m ρ ms (k' + 1) (k' + 1) (ms.s.band kk) ε γ Rp x M u t t'‖ +
      2 * (MQH.lawKQ ct m ρ ms (k' + 1) x M u t t' * MC.mfracP ct m ρ ms kk c4 x M u t t') := by
    intro x M u t t' hM hu ht ht'
    have hL0 := MQH.lawKQ_nonneg ct m ρ ms (k' + 1) x M u t t'
    by_cases hL : MQH.lawKQ ct m ρ ms (k' + 1) x M u t t' = 0
    · rw [hL]; simp
    · have hW := MQC.wordAgreeQ ct m ρ hb2 hR hY ms hsOK hsINT kk c4 x M hM u t t' ht ht' hL
        hsmall hCSk
      have hpt := MC.innerDiffP ct m ρ hR hY ms hsINT.1 kk ε γ Rp c4 x M u t t' hW
      have := mul_le_mul_of_nonneg_left hpt hL0
      linarith
  unfold MQH.PhiHQ
  have h1 := Finset.sum_le_sum fun x (_ : x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn)) =>
    Finset.sum_le_sum fun M (hM : M ∈ (C2.Mset ct)) => Finset.sum_le_sum fun u (hu : u ∈ ct.ubox) =>
      Finset.sum_le_sum fun t (ht : t ∈ ct.tbox ms.s) =>
        Finset.sum_le_sum fun t' (ht' : t' ∈ ct.tbox ms.s) => hstep x M u t t' hM hu ht ht'
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  -- the guard stage
  have hback := MQC.guardBackwardQ ct m ρ hR hG hY hjw ms hsOK hsINT kk c4
  have hlo1 : (1.79 : ℝ) * ν ≤ ms.s.lo kk := by
    have h1' := (hsOK kk).1
    have h2 := claim_high_bands_deleted_bot_ge P pr ν (bands ν) hBOK (ms.s.band kk) (ms.s.band kk).2
    have h3 : (0.9 : ℝ) * ν - 1 ≤ (Aex ν : ℝ) := by
      unfold Aex; have := Nat.sub_one_lt_floor ((0.9 : ℝ) * ν); linarith
    have h4 : ((2 * Aex ν : ℕ) : ℝ) ≤ ms.s.lo kk := by exact_mod_cast h2.trans h1'
    push_cast at h4
    have h5 : (200 : ℝ) ≤ ν := by exact_mod_cast hν200
    linarith
  have hlo2 : (ms.s.lo kk : ℝ) + ct.wd (ct.H - 1) ≤ P.natDegree * ν + pr.CP := by
    have h1' := (hsOK kk).2.2.2.1
    have h2 := (hsOK kk).2.2.1
    have h3 := claim_high_bands_deleted_top_le P pr ν (bands ν) hBOK (ms.s.band kk) (ms.s.band kk).2
    have hwd : ct.wd (ct.H - 1) ≤ ct.wd (ms.s.band kk) := by
      show pr.χ * (pr.χ ^ (2 * (ct.H - 1)) * pr.η1) * ν ≤
        pr.χ * (pr.χ ^ (2 * (ms.s.band kk : ℕ)) * pr.η1) * ν
      have hk'' : (ms.s.band kk : ℕ) ≤ ct.H - 1 := Nat.le_sub_one_of_lt (ms.s.band kk).2
      have : pr.χ ^ (2 * (ct.H - 1)) ≤ pr.χ ^ (2 * (ms.s.band kk : ℕ)) :=
        pow_le_of_le_one' hχ0.le hχ1 (Nat.mul_le_mul_left 2 hk'')
      have hν0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
      have : pr.χ * (pr.χ ^ (2 * (ct.H - 1)) * pr.η1) ≤
          pr.χ * (pr.χ ^ (2 * (ms.s.band kk : ℕ)) * pr.η1) := by
        apply mul_le_mul_of_nonneg_left _ hχ0.le
        exact mul_le_mul_of_nonneg_right this hη0.le
      exact mul_le_mul_of_nonneg_right this hν0
    have h4 : (ms.s.hi kk : ℝ) ≤ P.natDegree * ν + pr.CP := by exact_mod_cast h2.trans h3
    linarith
  have hgk := hg ν hν3 m ρ hFG (ms.lab kk) (ms.s.lo kk) hlo1 hlo2
  have hrat : ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h ≤ Hmax * (Cr * ((b : ℝ) ^ ν) ^ (-cr)) := by
    calc _ ≤ ∑ h : Fin ct.H, Cr * ((b : ℝ) ^ ν) ^ (-cr) :=
          Finset.sum_le_sum fun h _ => hr ν hνR h h.2
      _ = ct.H * (Cr * ((b : ℝ) ^ ν) ^ (-cr)) := by simp
      _ ≤ Hmax * (Cr * ((b : ℝ) ^ ν) ^ (-cr)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hH
  have hXc : ((b : ℝ) ^ ν) ^ (-cg) ≤ ((b : ℝ) ^ ν) ^ (-min cg cr) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by simp only [neg_le_neg_iff]; exact min_le_left _ _)
  have hXcr : ((b : ℝ) ^ ν) ^ (-cr) ≤ ((b : ℝ) ^ ν) ^ (-min cg cr) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by simp only [neg_le_neg_iff]; exact min_le_right _ _)
  have hX0' : 0 ≤ ((b : ℝ) ^ ν) ^ (-min cg cr) := Real.rpow_nonneg (by positivity) _
  have hNr : (N : ℝ) ≤ Nmax := by exact_mod_cast hN
  have h2N : (2 : ℝ) ^ N ≤ 2 ^ Nmax := pow_le_pow_right₀ (by norm_num) hN
  have hin : (∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), C2.jw ct x M *
          (((ct.ubox ×ˢ Finset.range ct.Y).filter (fun uy =>
            H4.dist1 (((ct.P.eval ((m : ℤ) * ct.pos x M uy.1 uy.2 + ρ (ms.lab kk)) : ℤ) : ℝ) /
              (ct.b : ℝ) ^ (ms.s.lo kk)) ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-c4))).card : ℝ) /
            ((∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y)
        + 8 * N * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h) ≤
      (Cg + 8 * Nmax * (Hmax * Cr)) * ((b : ℝ) ^ ν) ^ (-min cg cr) := by
    have e1 := mul_le_mul_of_nonneg_left hXc hCg
    have e2 : 8 * (N : ℝ) * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h ≤
        8 * Nmax * (Hmax * Cr) * ((b : ℝ) ^ ν) ^ (-min cg cr) := by
      have hs0 : 0 ≤ ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h := by positivity
      calc 8 * (N : ℝ) * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h
          ≤ 8 * Nmax * (Hmax * (Cr * ((b : ℝ) ^ ν) ^ (-cr))) :=
            mul_le_mul (by linarith) hrat hs0 (by positivity)
        _ ≤ 8 * Nmax * (Hmax * (Cr * ((b : ℝ) ^ ν) ^ (-min cg cr))) := by
            gcongr
        _ = _ := by ring
    have : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), C2.jw ct x M *
          (((ct.ubox ×ˢ Finset.range ct.Y).filter (fun uy =>
            H4.dist1 (((ct.P.eval ((m : ℤ) * ct.pos x M uy.1 uy.2 + ρ (ms.lab kk)) : ℤ) : ℝ) /
              (ct.b : ℝ) ^ (ms.s.lo kk)) ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-c4))).card : ℝ) /
            ((∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y) ≤ Cg * ((b : ℝ) ^ ν) ^ (-cg) := hgk
    nlinarith
  have hin0 : 0 ≤ (Cg + 8 * Nmax * (Hmax * Cr)) * ((b : ℝ) ^ ν) ^ (-min cg cr) := by positivity
  have hgm : ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), ∑ u ∈ ct.ubox,
      ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, MQH.lawKQ ct m ρ ms (k' + 1) x M u t t' *
        MC.mfracP ct m ρ ms kk c4 x M u t t'
      ≤ 2 ^ Nmax * (Cg + 8 * Nmax * (Hmax * Cr)) * ((b : ℝ) ^ ν) ^ (-min cg cr) := by
    refine hback.trans ?_
    calc _ ≤ (2 : ℝ) ^ N * ((Cg + 8 * Nmax * (Hmax * Cr)) * ((b : ℝ) ^ ν) ^ (-min cg cr)) :=
          mul_le_mul_of_nonneg_left hin (by positivity)
      _ ≤ (2 : ℝ) ^ Nmax * ((Cg + 8 * Nmax * (Hmax * Cr)) * ((b : ℝ) ^ ν) ^ (-min cg cr)) :=
          mul_le_mul_of_nonneg_right h2N hin0
      _ = _ := by ring
  have := mul_le_mul_of_nonneg_left hgm (by norm_num : (0 : ℝ) ≤ 2)
  linarith

/-- **`HCancelMCQ` PROVED** from the two d = 2 family nodes. -/
theorem hCancelMCQ_of_parts (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (q : ℕ)
    (hCS : CauchyStepMCQd b 2 q) (hGd : GuardMCQd b 2 q) : HCancelMCQ b γ q :=
  hCancelMCQd_of_parts b hb 2 rfl γ q hCS hGd

end H4P.HL.UR.DC.IntMCQD2

#print axioms H4P.HL.UR.DC.IntMCQD2.hCancelMCQd_of_parts
#print axioms H4P.HL.UR.DC.IntMCQD2.hCancelMCQ_of_parts
