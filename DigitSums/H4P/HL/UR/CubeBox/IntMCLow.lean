import DigitSums.H4P.HL.UR.CubeBox.IntMC

/-!
# G4 (App. G plan): `LowMC` split into `Eq9MC`, `BlockDelMC`, `LawMassMC`

Written check: `notes/duet/lean-E-1219/G3-CORNERS.md` (§7, §8).

The corner-family INT model of `IntMC.lean` (slot set `S⁺`, schedule over path × label).
Here:

* basic facts of the family law: `MC.ZP_nonneg`, `MC.jwP_nonneg`, `MC.lawWP_nonneg`,
  `MC.norm_flowFam`, `MC.tmeanP_le_one`, `MC.norm_famF`;
* `MC.lawMassP_le` (PROVED, port of `claim_law_mass_ctx`): the family sampling law restricted to
  `x ∈ [X, 2X)` has mass at most the `(x, M)`-mass of `W⁺/Z⁺` (each label's draw law (8) is a
  probability on the same box `[0, G_h)`);
* the new open nodes (closed `Prop`s, savings and offset exponent before `P`): `MassMC` (the
  `S⁺` law has mass `1` and uniform `x`-marginal up to a power), `Eq9MC` (failing samples of the
  tests (9) over (path, label), incl. the new same-path case), `BlockDelMC` (§8 for every
  corner);
* `lawMassMC_of_mass : MassMC → LawMassMC` (PROVED);
* `lowMC_of_parts : Eq9MC → BlockDelMC → LawMassMC → LowMC` (PROVED, port of
  `H4.IntU.lowU_of_eq9_blockDel`; `L` growth and `terminal_uniform` reused unchanged);
* `mcSingle_of_claims_low`: `SamplingMC → HighMC → Eq9MC → BlockDelMC → MassMC → MCSingle`.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4.Int H4.IntU
open scoped Classical

namespace MC

variable (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ)

theorem ZP_nonneg (w : ℝ) : 0 ≤ ZP ct m w := by
  unfold ZP
  refine tsum_nonneg fun n => ?_
  split_ifs
  · exact Finset.prod_nonneg fun τ _ => H4.ptentCoeff_nonneg _ _
  · exact le_rfl

theorem jwP_nonneg (x : ℤ) (M : ℕ) : 0 ≤ jwP ct m ρ x M := by
  unfold jwP
  refine div_nonneg (div_nonneg ?_ (ZP_nonneg ct m 1)) (by positivity)
  unfold WextP
  split_ifs
  · unfold WP
    refine Finset.prod_nonneg fun τ _ => ?_
    unfold H4.ptent
    have : 0 ≤ 1 * sigP ct τ := by unfold sigP Ctx.Xr; positivity
    exact mul_nonneg (inv_nonneg.2 this) (le_max_left _ _)
  · exact le_rfl

theorem lawWP_nonneg {N : ℕ} (ms : MSched ct.H N q) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ)
    (t t' : Fin N → ℕ) : 0 ≤ lawWP ct m ρ ms x M u t t' := by
  unfold lawWP
  refine mul_nonneg (mul_nonneg (jwP_nonneg ct m ρ x M) ?_) ?_
  · exact Finset.prod_nonneg fun _ _ => by positivity
  · exact Finset.prod_nonneg fun i _ =>
      mul_nonneg (Ctx.dlaw_nonneg _ _ _ _ _ _) (Ctx.dlaw_nonneg _ _ _ _ _ _)

theorem norm_e' (t : ℝ) : ‖e t‖ = 1 := by
  rw [e_eq_spec]; exact H4.GCSAux.norm_e' t

theorem norm_flowFam (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (Rp : ℝ[X]) (z : ℤ) :
    ‖flowFam ct m ρ ε γ Rp z‖ = 1 := by
  unfold flowFam
  rw [norm_mul, norm_prod, norm_e', one_mul]
  exact Finset.prod_eq_one fun ι _ => by rw [norm_conjPow, norm_e']

theorem norm_famF (b : ℕ) (P : ℤ[X]) (γ : ℝ) (ε : (Fin q → Bool) → ℕ) (R : ℝ[X]) (x : ℕ) :
    ‖famF b P γ m ρ ε R x‖ = 1 := by
  unfold famF
  rw [norm_mul, norm_prod, norm_e', one_mul]
  exact Finset.prod_eq_one fun ι _ => by rw [norm_conjPow, norm_e']

theorem tmeanP_le_one {N : ℕ} (ms : MSched ct.H N q) (ε : (Fin q → Bool) → ℕ) (γ : ℝ)
    (Rp : ℝ[X]) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) :
    tmeanP ct m ρ ms ε γ Rp x M u t t' ≤ 1 := by
  unfold tmeanP
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have h : ‖∑ y ∈ Finset.range ct.Y, ∏ ω : Fin N → Bool,
      H4.cpow ω (flowFam ct m ρ ε γ Rp (ct.zc ms.s x M u t t' ω + (ct.Q : ℤ) * y))‖ ≤ ct.Y := by
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ y ∈ Finset.range ct.Y, ‖∏ ω : Fin N → Bool,
        H4.cpow ω (flowFam ct m ρ ε γ Rp (ct.zc ms.s x M u t t' ω + (ct.Q : ℤ) * y))‖ = 1 :=
      fun y _ => by
        rw [norm_prod]
        exact Finset.prod_eq_one fun ω _ => by
          rw [H4.GCSAux.norm_cpow]; exact norm_flowFam ct m ρ ε γ Rp _
    rw [Finset.sum_congr rfl h1]
    simp
  rcases Nat.eq_zero_or_pos ct.Y with h0 | hpos
  · simp [h0]
  · calc ((ct.Y : ℝ))⁻¹ * _ ≤ ((ct.Y : ℝ))⁻¹ * ct.Y := mul_le_mul_of_nonneg_left h (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)

/-- **PROVED** (port of `claim_law_mass_ctx`): the family sampling law on `x ∈ [X, 2X)` has
mass at most the `(x, M)`-mass of `W⁺/Z⁺`. -/
theorem lawMassP_le {N : ℕ} (ms : MSched ct.H N q) (hs : ct.SchedOK ms.s) :
    lawMassP ct m ρ ms ≤ ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, jwP ct m ρ x M := by
  have hjw : ∀ x M, 0 ≤ jwP ct m ρ x M := jwP_nonneg ct m ρ
  have hdraw : ∀ (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ),
      ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, ∏ i,
        ((labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
            (ct.cornerPos ms.s x M u t t' i) (t i) *
          (labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
            (ct.cornerPos ms.s x M u t t' i) (t' i)) ≤ 1 := by
    intro x M u
    have hdw0 : ∀ (ι : Fin q → Bool) (hb : Fin ct.H) (M p : ℕ) (c : ℤ) (t : ℕ),
        0 ≤ (labCtx ct m ρ ι).dwt hb M p c t := fun ι hb M p c t =>
      Finset.prod_nonneg fun _ _ => le_max_left _ _
    have hdl1 : ∀ (ι : Fin q → Bool) (hb : Fin ct.H) (M p : ℕ) (c : ℤ),
        ∑ t ∈ Finset.range (ct.G hb), (labCtx ct m ρ ι).dlaw hb M p c t ≤ 1 := by
      intro ι hb M p c
      unfold Ctx.dlaw
      rw [← Finset.sum_div]
      exact div_le_one_of_le₀ le_rfl (Finset.sum_nonneg fun _ _ => hdw0 _ _ _ _ _ _)
    refine claim_law_mass_abs (fun i => Finset.range (ct.G (ms.s.band i)))
      (fun i => (ms.s.band i : ℕ))
      (fun i t t' => (labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
          (ct.cornerPos ms.s x M u t t' i) (t i) *
        (labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
          (ct.cornerPos ms.s x M u t t' i) (t' i))
      (fun i t t' => mul_nonneg (Ctx.dlaw_nonneg _ _ _ _ _ _) (Ctx.dlaw_nonneg _ _ _ _ _ _)) ?_ ?_
    · intro i t t' t2 t2' h
      have hc : ct.cornerPos ms.s x M u t t' i = ct.cornerPos ms.s x M u t2 t2' i := by
        unfold Ctx.cornerPos
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : ms.s.corner i j = true
        · have hlt := (hs i).2.2.2.2 j hj
          have := h j (Or.inl (by exact_mod_cast hlt))
          simp [hj, this.1, this.2]
        · simp [hj]
      rw [hc, (h i (Or.inr rfl)).1, (h i (Or.inr rfl)).2]
    · intro i t t'
      have hc : ∀ a b, ct.cornerPos ms.s x M u (Function.update t i a) (Function.update t' i b) i
          = ct.cornerPos ms.s x M u t t' i := by
        intro a b
        unfold Ctx.cornerPos
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hji : j = i
        · subst hji
          have : ms.s.corner j j = false := by
            by_contra hh
            have := (hs j).2.2.2.2 j (by simpa using hh)
            exact lt_irrefl _ this
          simp [this]
        · simp [Function.update_of_ne hji]
      simp only [hc, Function.update_self]
      rw [← Finset.sum_mul_sum]
      exact mul_le_one₀ (hdl1 _ _ _ _ _) (Finset.sum_nonneg fun _ _ => Ctx.dlaw_nonneg _ _ _ _ _ _)
        (hdl1 _ _ _ _ _)
  have hux : ∀ (x : ℤ) (M : ℕ), ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
      lawWP ct m ρ ms x M u t t' ≤ jwP ct m ρ x M := by
    intro x M
    have hA : ∀ u, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, lawWP ct m ρ ms x M u t t'
        ≤ jwP ct m ρ x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ := by
      intro u
      have hA0 : 0 ≤ jwP ct m ρ x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ :=
        mul_nonneg (hjw _ _) (Finset.prod_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _))
      calc ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, lawWP ct m ρ ms x M u t t'
          = (jwP ct m ρ x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) *
            ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, ∏ i,
              ((labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
                (ct.cornerPos ms.s x M u t t' i) (t i) *
              (labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
                (ct.cornerPos ms.s x M u t t' i) (t' i)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.mul_sum]
            rfl
        _ ≤ (jwP ct m ρ x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * 1 :=
            mul_le_mul_of_nonneg_left (hdraw x M u) hA0
        _ = _ := mul_one _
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
    calc ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, lawWP ct m ρ ms x M u t t'
        ≤ ∑ u ∈ ct.ubox, jwP ct m ρ x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ :=
          Finset.sum_le_sum fun u _ => hA u
      _ = jwP ct m ρ x M * ∑ u ∈ ct.ubox, ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ := by
          rw [Finset.mul_sum]
      _ ≤ jwP ct m ρ x M * 1 := mul_le_mul_of_nonneg_left hsumu (hjw _ _)
      _ = _ := mul_one _
  unfold lawMassP
  calc _ ≤ ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, jwP ct m ρ x M :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => hux x M
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
          Finset.sum_nonneg fun M _ => hjw _ _
        intro x hx
        simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢
        omega

end MC

/-! ### The open nodes of §4 (mass), §7 and §8 for the family -/

/-- INT §4 consequence (`claim_mass`) for the `S⁺` law: total mass `1` and uniform
`x`-marginal, up to a power. OPEN (the `S⁺` rerun of `massU_holds`, from (4) with `S⁺`). -/
def MassMC (b d q : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧ ForPU b d pr (fun _ cts =>
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ,
      FamOK b ν η m ρ →
        |∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset, MC.jwP (cts ν) m ρ x M - 1|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c) ∧
        ∑ x ∈ Finset.range (4 * (cts ν).Xn),
            |∑ M ∈ (cts ν).Mset, MC.jwP (cts ν) m ρ x M - ((4 * (cts ν).Xn : ℕ) : ℝ)⁻¹|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-- `claim_law_mass` for the family (no constants). -/
def LawMassMC (b d q : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ η : ℝ, 0 < η ∧ ForPU b d pr (fun _ cts => ∀ Nmax : ℕ, ∃ ν0 : ℕ,
    ∀ ν, ν0 ≤ ν → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
      ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q, (cts ν).SchedOK ms.s →
        MC.lawMassP (cts ν) m ρ ms ≤ 2))

/-- (9) for the family: the samples failing a test over (path, label) carry power-small law
mass. OPEN (G3-CORNERS §7: the INT cases plus the same-path / other-label case). -/
def Eq9MC (b d q : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 → ∀ Nmax : ℕ,
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
      ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q, (cts ν).SchedOK ms.s →
        MC.failMassP (cts ν) m ρ ms ℓ ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-- INT §8 for the family (block deletion at every corner, terminal cube of the corner
`(0, lab0)`). OPEN (G3-CORNERS §8). -/
def BlockDelMC (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (γ : ℝ) (D q : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∃ Kmax : ℕ, ∀ ϱ : ℝ, 0 < ϱ → ϱ < 1 / 10 → ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ Rp : ℝ[X], Rp.natDegree ≤ D → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
      ∀ ε : (Fin q → Bool) → ℕ, ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q,
        (cts ν).SchedOK ms.s →
        ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox,
        ∀ t ∈ (cts ν).tbox ms.s, ∀ t' ∈ (cts ν).tbox ms.s,
          MC.pass9P (cts ν) m ρ ms ℓ x M u t t' →
          ∃ K', 1 ≤ K' ∧ K' ≤ Kmax ∧
            (MC.tmeanP (cts ν) m ρ ms ε γ Rp x M u t t') ^ (2 ^ K')
              ≤ C * ((cts ν).L ℓ : ℝ) ^ ((K' : ℝ) * ϱ) *
                  ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
                    cubeCarry b hb γ ((cts ν).lexp ℓ) K' (fun ω => (κ ω : ℕ))
                + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- **PROVED**: the mass bound gives the family law-mass bound (via `MC.lawMassP_le`). -/
theorem lawMassMC_of_mass (b : ℕ) (hb : 2 ≤ b) (d q : ℕ) (h : MassMC b d q) :
    LawMassMC b d q := by
  refine regimeU_mono h ?_
  intro pr ⟨c, hc, η, hη, F⟩
  refine ⟨η, hη, fun P hPd hlead CP hCP ν1 bands hbands Nmax => ?_⟩
  obtain ⟨C, hC, ν02, H2⟩ := F P hPd hlead CP hCP ν1 bands hbands
  have hlim : Filter.Tendsto (fun ν : ℕ => C * ((b : ℝ) ^ ν) ^ (-c)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun ν : ℕ => (b : ℝ) ^ ν) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hb)
    have h2 := (tendsto_rpow_neg_atTop hc).comp h1
    simpa using h2.const_mul C
  obtain ⟨ν03, H3⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds one_pos))
  refine ⟨max ν02 ν03, fun ν hν m ρ hF N _ ms hs => ?_⟩
  have hm := (H2 ν (le_trans (le_max_left _ _) hν) m ρ hF).1
  have h3 := H3 ν (le_trans (le_max_right _ _) hν)
  have hl := MC.lawMassP_le _ m ρ ms hs
  have := (abs_le.1 hm).2
  linarith

set_option maxHeartbeats 2000000 in
/-- **PROVED** (conditional on `Eq9MC`, `BlockDelMC`, `LawMassMC`): `LowMC` (the proof of
`H4.IntU.lowU_of_eq9_blockDel` for the family; `L` growth and `terminal_uniform` are reused,
`tmeanP ≤ 1`, `lawWP ≥ 0` above). -/
theorem lowMC_of_parts (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D q : ℕ)
    (h9 : Eq9MC b d q) (hbd : BlockDelMC b hb d γ D q) (hlm : LawMassMC b d q) :
    LowMC b d γ D q := by
  have hR := regimeU_and h9 (regimeU_and hbd (regimeU_and hlm (lGrowthU_holds b hb d hd)))
  intro mm Eh hEh a0 c0 l' ha1 ha2 hc0 hsep
  obtain ⟨k0, hk⟩ := hR mm Eh hEh a0 c0 l' ha1 ha2 hc0 hsep
  refine ⟨k0, fun k hk0 hl => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk0 hl
  refine ⟨η0, hη0, fun η1 hη1a hη1b => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 hη1a hη1b
  refine ⟨χ0, hχ0, fun χ hχa hχb => ?_⟩
  obtain ⟨⟨ℓ0, hℓ0, H9⟩, ⟨ℓ1, hℓ1, HB⟩, ⟨ηM, hηM, hlm'⟩, hLg⟩ := G χ hχa hχb
  intro Nmax
  have hℓpos : 0 < min ℓ0 ℓ1 / 2 := half_pos (lt_min hℓ0 hℓ1)
  have hℓ0' : min ℓ0 ℓ1 / 2 < ℓ0 := by have := min_le_left ℓ0 ℓ1; linarith
  have hℓ1' : min ℓ0 ℓ1 / 2 < ℓ1 := by have := min_le_right ℓ0 ℓ1; linarith
  set ℓ := min ℓ0 ℓ1 / 2 with hℓ
  obtain ⟨c9, hc9, η9, hη9, H9'⟩ := H9 ℓ hℓpos hℓ0' Nmax
  obtain ⟨Kmax, HB'⟩ := HB ℓ hℓpos hℓ1' Nmax
  obtain ⟨c5, hc5, C5, hC5, HT⟩ := terminal_uniform b hb γ hγ Kmax
  have hρpos : 0 < min (1 / 20) (c5 / (2 * (Kmax + 1))) := lt_min (by norm_num) (by positivity)
  have hρ1 : min (1 / 20) (c5 / (2 * (Kmax + 1))) < 1 / 10 :=
    lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set ϱ := min (1 / 20 : ℝ) (c5 / (2 * (Kmax + 1))) with hϱ
  obtain ⟨cB, hcB, ηB, hηB, HB''⟩ := HB' ϱ hρpos hρ1
  obtain ⟨θ, hθ, HL⟩ := hLg ℓ hℓpos
  set Nκ : ℝ := (((Kmax + 1) ^ (2 ^ Kmax) : ℕ) : ℝ) with hNκ
  have hc6 : 0 < min (θ * c5 / 2) cB := lt_min (by positivity) hcB
  set c6 := min (θ * c5 / 2) cB with hc6def
  set qq : ℝ := (((2 ^ Kmax : ℕ) : ℝ))⁻¹ with hqq
  have hq0 : 0 < qq := by positivity
  set η := min η9 (min ηB ηM) with hηdef
  have hη : 0 < η := lt_min hη9 (lt_min hηB hηM)
  refine ⟨min c9 (c6 * qq), lt_min hc9 (mul_pos hc6 hq0), η, hη, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C9, hC9, ν9, H9''⟩ := H9' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨CB, hCB, νB, HB3⟩ := HB'' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL'⟩ := HL P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νM, HM⟩ := hlm' P hPd hlead CP hCP ν1 bands hbands Nmax
  dsimp (config := { zeta := false }) only [withCP] at H9'' HB3 HL' HM ⊢
  set pr : Prm := ⟨mm, Eh, a0, k, CP, η1, χ⟩ with hpr
  set E : ℝ := CB * Nκ * C5 + CB with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨C9 + 2 * E ^ qq, add_nonneg hC9 (by positivity), max ν9 (max νB (max νL νM)), ?_⟩
  intro ν hν Rp hRp m ρ hF ε N hN ms hs
  have hb1' : 1 ≤ b := by omega
  have hF9 : FamOK b ν η9 m ρ := famOK_mono hb1' (min_le_left _ _) hF
  have hFB : FamOK b ν ηB m ρ :=
    famOK_mono hb1' ((min_le_right _ _).trans (min_le_left _ _)) hF
  have hFM : FamOK b ν ηM m ρ :=
    famOK_mono hb1' ((min_le_right _ _).trans (min_le_right _ _)) hF
  have hν9 : ν9 ≤ ν := le_trans (le_max_left _ _) hν
  have hνB : νB ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνL : νL ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνM : νM ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  revert ms
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  intro ms hs
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hb0 : (0 : ℝ) < b := by linarith
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  set ε' : ℝ := (E * X ^ (-c6)) ^ qq with hε'
  have hε'0 : 0 ≤ ε' := by positivity
  have hLr : X ^ θ ≤ (ct.L ℓ : ℝ) := HL' ν hνL
  have hXθ : 0 < X ^ θ := by positivity
  have hLr1 : 1 ≤ (ct.L ℓ : ℝ) := le_trans (Real.one_le_rpow hX hθ.le) hLr
  have hLpos : 0 < (ct.L ℓ : ℝ) := by linarith
  have hLb : (ct.L ℓ : ℝ) = (b : ℝ) ^ (ct.lexp ℓ) := by unfold Ctx.L; push_cast; rfl
  have hpass : ∀ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∀ M ∈ ct.Mset, ∀ u ∈ ct.ubox,
      ∀ t ∈ ct.tbox ms.s, ∀ t' ∈ ct.tbox ms.s, MC.pass9P ct m ρ ms ℓ x M u t t' →
        MC.tmeanP ct m ρ ms ε γ Rp x M u t t' ≤ ε' := by
    intro x hx M hM u hu t ht t' ht' hp
    obtain ⟨K', hK1, hK2, hbd'⟩ :=
      HB3 ν hνB Rp hRp m ρ hFB ε N hN ms hs x hx M hM u hu t ht t' ht' hp
    have hsum : ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
        cubeCarry b hb γ (ct.lexp ℓ) K' (fun ω => (κ ω : ℕ))
          ≤ Nκ * (C5 * (ct.L ℓ : ℝ) ^ (-c5)) := by
      have hterm : ∀ κ : (Fin K' → Bool) → Fin (K' + 1),
          cubeCarry b hb γ (ct.lexp ℓ) K' (fun ω => (κ ω : ℕ)) ≤ C5 * (ct.L ℓ : ℝ) ^ (-c5) := by
        intro κ
        refine (HT K' hK1 hK2 (ct.lexp ℓ) _).trans (le_of_eq ?_)
        rw [hLb, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
        congr 2; ring
      refine (Finset.sum_le_card_nsmul _ _ _ fun κ _ => hterm κ).trans ?_
      rw [nsmul_eq_mul, Finset.card_univ]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [hNκ]
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      exact_mod_cast Nat.pow_le_pow_of_le (by omega) (Nat.pow_le_pow_right (by norm_num) hK2)
        |>.trans (Nat.pow_le_pow_left (by omega) _)
    have hK'ρ : (K' : ℝ) * ϱ ≤ c5 / 2 := by
      have hK : (K' : ℝ) ≤ Kmax := by exact_mod_cast hK2
      have hρle : ϱ ≤ c5 / (2 * (Kmax + 1)) := min_le_right _ _
      have hpos : (0 : ℝ) < 2 * (Kmax + 1) := by positivity
      have : ϱ * (2 * (Kmax + 1)) ≤ c5 := by
        have := (le_div_iff₀ hpos).1 hρle; linarith
      nlinarith [hρpos.le]
    have hLρ : (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ϱ) * (ct.L ℓ : ℝ) ^ (-c5) ≤ X ^ (-c6) := by
      rw [← Real.rpow_add hLpos]
      calc (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ϱ + -c5) ≤ (ct.L ℓ : ℝ) ^ (-(c5 / 2)) :=
            Real.rpow_le_rpow_of_exponent_le hLr1 (by linarith)
        _ ≤ (X ^ θ) ^ (-(c5 / 2)) := Real.rpow_le_rpow_of_nonpos hXθ hLr (by linarith)
        _ = X ^ (-(θ * c5 / 2)) := by rw [← Real.rpow_mul hX0.le]; congr 1; ring
        _ ≤ X ^ (-c6) := Real.rpow_le_rpow_of_exponent_le hX
            (by have := min_le_left (θ * c5 / 2) cB; linarith)
    have hX6b : X ^ (-cB) ≤ X ^ (-c6) :=
      Real.rpow_le_rpow_of_exponent_le hX (by have := min_le_right (θ * c5 / 2) cB; linarith)
    have h1 := mul_le_mul_of_nonneg_left hsum
      (show 0 ≤ CB * (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ϱ) by positivity)
    have h3 := mul_le_mul_of_nonneg_left hLρ (show 0 ≤ CB * Nκ * C5 by positivity)
    have h4 := mul_le_mul_of_nonneg_left hX6b hCB
    have hEX : E * X ^ (-c6) = CB * Nκ * C5 * X ^ (-c6) + CB * X ^ (-c6) := by rw [hE]; ring
    have h2 : CB * (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ϱ) * (Nκ * (C5 * (ct.L ℓ : ℝ) ^ (-c5)))
        = CB * Nκ * C5 * ((ct.L ℓ : ℝ) ^ ((K' : ℝ) * ϱ) * (ct.L ℓ : ℝ) ^ (-c5)) := by ring
    have htm : (MC.tmeanP ct m ρ ms ε γ Rp x M u t t') ^ (2 ^ K') ≤ E * X ^ (-c6) := by
      rw [hEX]; linarith
    have ht0 : 0 ≤ MC.tmeanP ct m ρ ms ε γ Rp x M u t t' := norm_nonneg _
    have ht1 := MC.tmeanP_le_one ct m ρ ms ε γ Rp x M u t t'
    have htm' : (MC.tmeanP ct m ρ ms ε γ Rp x M u t t') ^ (2 ^ Kmax) ≤ E * X ^ (-c6) :=
      (pow_le_of_le_one' ht0 ht1 (Nat.pow_le_pow_right (by norm_num) hK2)).trans htm
    have hroot := Real.pow_rpow_inv_natCast ht0 (by positivity : (2 ^ Kmax : ℕ) ≠ 0)
    rw [← hroot]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast htm') hq0.le
  have hterm : MC.termP ct m ρ ms ε γ Rp
      ≤ MC.failMassP ct m ρ ms ℓ + ε' * MC.lawMassP ct m ρ ms := by
    have hle : MC.termP ct m ρ ms ε γ Rp ≤ ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset,
        ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
          ((if MC.pass9P ct m ρ ms ℓ x M u t t' then 0 else MC.lawWP ct m ρ ms x M u t t')
            + ε' * MC.lawWP ct m ρ ms x M u t t') := by
      unfold MC.termP
      gcongr with x hx M hM u hu t ht t' ht'
      have hw := MC.lawWP_nonneg ct m ρ ms x M u t t'
      have h1 := MC.tmeanP_le_one ct m ρ ms ε γ Rp x M u t t'
      split_ifs with hp
      · have := hpass x hx M hM u hu t ht t' ht' hp
        nlinarith
      · nlinarith
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hle
    unfold MC.failMassP MC.lawMassP
    exact hle
  have hfail := H9'' ν hν9 m ρ hF9 N hN ms hs
  have hmass := HM ν hνM m ρ hFM N hN ms hs
  have hε'eq : ε' = E ^ qq * X ^ (-c6 * qq) := by
    rw [hε', Real.mul_rpow hE0 (by positivity), ← Real.rpow_mul hX0.le]
  have hc : min c9 (c6 * qq) ≤ c9 := min_le_left _ _
  have hc' : min c9 (c6 * qq) ≤ c6 * qq := min_le_right _ _
  have e9 : X ^ (-c9) ≤ X ^ (-(min c9 (c6 * qq))) :=
    Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have e6 : X ^ (-c6 * qq) ≤ X ^ (-(min c9 (c6 * qq))) :=
    Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hEq0 : 0 ≤ E ^ qq := by positivity
  have k1 := mul_le_mul_of_nonneg_left e9 hC9
  have k2 := mul_le_mul_of_nonneg_left e6 hEq0
  have k3 := mul_le_mul_of_nonneg_left hmass hε'0
  rw [hε'eq] at k3
  nlinarith

/-- **G4 assembly, low part split**: `SamplingMC`, `HighMC`, `Eq9MC`, `BlockDelMC`, `MassMC`
give `MCSingle` (`d ≥ 3`, `u₀`, saving, offset exponent before `P`). -/
theorem mcSingle_of_claims_low (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ)
    (hS : SamplingMC b d γ 1 q) (hH : HighMC b d γ 1 q) (h9 : Eq9MC b d q)
    (hbd : BlockDelMC b hb d γ 1 q) (hM : MassMC b d q) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MCSingle b P γ q u₀ c η :=
  mcSingle_of_claims b hb d hd γ q hS hH
    (lowMC_of_parts b hb d hd γ hγ 1 q h9 hbd (lawMassMC_of_mass b hb d q hM))

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.MC.ZP_nonneg
#print axioms H4P.HL.UR.DC.IntMC.MC.jwP_nonneg
#print axioms H4P.HL.UR.DC.IntMC.MC.lawWP_nonneg
#print axioms H4P.HL.UR.DC.IntMC.MC.norm_flowFam
#print axioms H4P.HL.UR.DC.IntMC.MC.norm_famF
#print axioms H4P.HL.UR.DC.IntMC.MC.tmeanP_le_one
#print axioms H4P.HL.UR.DC.IntMC.MC.lawMassP_le
#print axioms H4P.HL.UR.DC.IntMC.lawMassMC_of_mass
#print axioms H4P.HL.UR.DC.IntMC.lowMC_of_parts
#print axioms H4P.HL.UR.DC.IntMC.mcSingle_of_claims_low
