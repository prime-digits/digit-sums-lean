import DigitSums.H4P.HL.UR.CubeBox.IntMCHigh

/-!
# G5 (App. G plan): `HStartMonoMC` (start and monotonicity of the family stage quantity)

Port of `H4.Int.claim_high_bands_deleted_start` and `claim_high_bands_deleted_mono` to the
corner family (`MC.PhiP`, `MC.innerP`, `MC.lawKP`, `MC.FdP`). Structural: no saving, no `P`
input beyond `b ≥ 1`, `η₁ ≥ 0` (so `R_h, G_h, Y ≥ 1`).

* `MC.innerP_eq`, `MC.innerP_avg`, `MC.lawKP_agree` (the draw law of a step reads only the
  coordinates of strictly earlier bands; the label changes the law, not its arguments);
* `MC.startP` (`modelMC ≤ PhiP 0 0 0`), `MC.monoP`;
* **`hStartMonoMC_holds : HStartMonoMC b d γ q`** (PROVED, for every `b ≥ 1`).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4.Int H4.IntU
open scoped Classical

namespace MC

variable (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ)

/-- the copy sum at a full coordinate vector. -/
noncomputable def SP {N : ℕ} (ms : MSched ct.H N q) (k kd : ℕ) (ε : (Fin q → Bool) → ℕ)
    (γ : ℝ) (Rp : ℝ[X]) (x : ℤ) (M : ℕ) (t t' : Fin N → ℕ) (u' : Fin ct.H → ℕ) : ℂ :=
  ∑ y ∈ Finset.range ct.Y,
    ∏ ω ∈ Finset.univ.filter (fun ω : Fin N → Bool => ∀ i : Fin N, k ≤ (i : ℕ) → ω i = false),
      H4.cpow ω (FdP ct m ρ ms kd ω ε γ Rp (ct.zc ms.s x M u' t t' ω + (ct.Q : ℤ) * y))

theorem innerP_eq {N : ℕ} (ms : MSched ct.H N q) (k kd hc : ℕ) (ε : (Fin q → Bool) → ℕ)
    (γ : ℝ) (Rp : ℝ[X]) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) :
    innerP ct m ρ ms k kd hc ε γ Rp x M u t t' =
      (((claim_high_bands_deleted_Pc ct hc * ct.Y : ℝ) : ℂ))⁻¹ *
        ∑ u' ∈ claim_high_bands_deleted_T ct hc u, SP ct m ρ ms k kd ε γ Rp x M t t' u' := by
  unfold innerP claim_high_bands_deleted_Pc claim_high_bands_deleted_T SP
  congr 2
  push_cast
  congr 1
  refine Finset.prod_congr rfl fun h _ => ?_
  split_ifs <;> simp

theorem innerP_avg (hR : ∀ h, 1 ≤ ct.R h) (hY : 1 ≤ ct.Y)
    {N : ℕ} (ms : MSched ct.H N q) (k kd hc hc' : ℕ) (ε : (Fin q → Bool) → ℕ) (γ : ℝ)
    (Rp : ℝ[X]) (hle : hc ≤ hc')
    (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (hu : u ∈ ct.ubox) (t t' : Fin N → ℕ) :
    innerP ct m ρ ms k kd hc ε γ Rp x M u t t' =
      ((claim_high_bands_deleted_Pc ct hc : ℝ) : ℂ)⁻¹ *
        ∑ v ∈ claim_high_bands_deleted_T ct hc u,
          innerP ct m ρ ms k kd hc' ε γ Rp x M v t t' := by
  set Sf := SP ct m ρ ms k kd ε γ Rp x M t t' with hSf
  simp only [innerP_eq]
  rw [← Finset.mul_sum]
  have hswap : ∑ v ∈ claim_high_bands_deleted_T ct hc u, ∑ u' ∈ claim_high_bands_deleted_T ct hc' v, Sf u'
      = ∑ u' ∈ claim_high_bands_deleted_T ct hc u, ∑ v ∈ claim_high_bands_deleted_T ct hc' u', Sf u' := by
    refine Finset.sum_comm' fun v u' => ?_
    simp only [claim_high_bands_deleted_T_mem]
    constructor
    · rintro ⟨⟨hv, hvu⟩, hu', hu'v⟩
      refine ⟨⟨hv, fun h hh => (hu'v h hh).symm⟩, hu', fun h hh => ?_⟩
      rw [hu'v h (by omega), hvu h hh]
    · rintro ⟨⟨hv, hvu'⟩, hu', hu'u⟩
      refine ⟨⟨hv, fun h hh => ?_⟩, hu', fun h hh => (hvu' h hh).symm⟩
      rw [hvu' h (by omega), hu'u h hh]
  rw [hswap]
  have hcnt : ∀ u' ∈ claim_high_bands_deleted_T ct hc u,
      ∑ v ∈ claim_high_bands_deleted_T ct hc' u', Sf u'
        = ((claim_high_bands_deleted_Pc ct hc' : ℝ) : ℂ) * Sf u' := by
    intro u' hu'
    rw [Finset.sum_const, nsmul_eq_mul]
    have hu'b : u' ∈ ct.ubox := ((claim_high_bands_deleted_T_mem ct hc u u').1 hu').1
    rw [← claim_high_bands_deleted_T_card ct hc' u' hu'b]
    push_cast; rfl
  rw [Finset.sum_congr rfl hcnt, ← Finset.mul_sum]
  have hP := claim_high_bands_deleted_Pc_pos ct hR hc
  have hP' := claim_high_bands_deleted_Pc_pos ct hR hc'
  have hYp : (0 : ℝ) < ct.Y := by exact_mod_cast hY
  push_cast
  have h1 : ((claim_high_bands_deleted_Pc ct hc : ℂ)) ≠ 0 := by exact_mod_cast hP.ne'
  have h2 : ((claim_high_bands_deleted_Pc ct hc' : ℂ)) ≠ 0 := by exact_mod_cast hP'.ne'
  have h3 : ((ct.Y : ℂ)) ≠ 0 := by exact_mod_cast hYp.ne'
  field_simp
  rfl

/-- the family stage law reads only coordinates below `hc` when every step taken lies in a band
`≤ hc` (each step's law is that of its label, at the same formal-corner position). -/
theorem lawKP_agree {N : ℕ} (ms : MSched ct.H N q) (k hc : ℕ)
    (hband : ∀ i : Fin N, (i : ℕ) < k → (ms.s.band i : ℕ) ≤ hc) (x : ℤ) (M : ℕ)
    (u v : Fin ct.H → ℕ) (huv : ∀ h : Fin ct.H, (h : ℕ) < hc → v h = u h) (t t' : Fin N → ℕ) :
    lawKP ct m ρ ms k x M v t t' = lawKP ct m ρ ms k x M u t t' := by
  unfold lawKP
  refine congrArg (HMul.hMul _) (Finset.prod_congr rfl fun i _ => ?_)
  split_ifs with hi
  · have hsum : (∑ h : Fin ct.H, (if h < ms.s.band i then ct.q h M * (v h : ℤ) else 0))
        = ∑ h : Fin ct.H, (if h < ms.s.band i then ct.q h M * (u h : ℤ) else 0) := by
      refine Finset.sum_congr rfl fun h _ => ?_
      split_ifs with hh
      · rw [huv h (lt_of_lt_of_le (Fin.lt_def.1 hh) (hband i hi))]
      · rfl
    have hc : ct.cornerPos ms.s x M v t t' i = ct.cornerPos ms.s x M u t t' i := by
      unfold Ctx.cornerPos
      rw [hsum]
    rw [hc]
  all_goals rfl

/-- moving coordinates `u_h`, `hc ≤ h < hc'`, from inner to outer (triangle inequality). -/
theorem monoP (hR : ∀ h, 1 ≤ ct.R h) (hY : 1 ≤ ct.Y) {N : ℕ} (ms : MSched ct.H N q)
    (k kd hc hc' : ℕ) (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (Rp : ℝ[X])
    (hle : hc ≤ hc') (hband : ∀ i : Fin N, (i : ℕ) < k → (ms.s.band i : ℕ) ≤ hc) :
    PhiP ct m ρ ms k kd hc ε γ Rp ≤ PhiP ct m ρ ms k kd hc' ε γ Rp := by
  unfold PhiP
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => ?_
  rw [Finset.sum_comm, Finset.sum_comm (s := ct.ubox)]
  conv_rhs => rw [Finset.sum_comm, Finset.sum_comm (s := ct.ubox)]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun t' _ => ?_
  set L := fun u => lawKP ct m ρ ms k x M u t t' with hL
  set I' := fun v => ‖innerP ct m ρ ms k kd hc' ε γ Rp x M v t t'‖ with hI'
  have hP := claim_high_bands_deleted_Pc_pos ct hR hc
  have hstep : ∀ u ∈ ct.ubox, L u * ‖innerP ct m ρ ms k kd hc ε γ Rp x M u t t'‖
      ≤ ∑ v ∈ claim_high_bands_deleted_T ct hc u,
          (claim_high_bands_deleted_Pc ct hc)⁻¹ * (L v * I' v) := by
    intro u hu
    rw [innerP_avg ct m ρ hR hY ms k kd hc hc' ε γ Rp hle x M u hu t t',
      norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hP.le]
    have hL0 : 0 ≤ L u := lawKP_nonneg ct m ρ ms k x M u t t'
    calc L u * ((claim_high_bands_deleted_Pc ct hc)⁻¹ *
          ‖∑ v ∈ claim_high_bands_deleted_T ct hc u,
            innerP ct m ρ ms k kd hc' ε γ Rp x M v t t'‖)
        ≤ L u * ((claim_high_bands_deleted_Pc ct hc)⁻¹ *
            ∑ v ∈ claim_high_bands_deleted_T ct hc u, I' v) := by
          apply mul_le_mul_of_nonneg_left _ hL0
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hP.le)
      _ = ∑ v ∈ claim_high_bands_deleted_T ct hc u,
            (claim_high_bands_deleted_Pc ct hc)⁻¹ * (L v * I' v) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v hv => ?_
          have hv' := ((claim_high_bands_deleted_T_mem ct hc u v).1 hv).2
          rw [hL]; simp only
          rw [lawKP_agree ct m ρ ms k hc hband x M u v hv' t t']
          ring
  refine (Finset.sum_le_sum hstep).trans (le_of_eq ?_)
  have hswap : ∑ u ∈ ct.ubox, ∑ v ∈ claim_high_bands_deleted_T ct hc u,
        (claim_high_bands_deleted_Pc ct hc)⁻¹ * (L v * I' v)
      = ∑ v ∈ ct.ubox, ∑ u ∈ claim_high_bands_deleted_T ct hc v,
        (claim_high_bands_deleted_Pc ct hc)⁻¹ * (L v * I' v) := by
    refine Finset.sum_comm' fun u v => ?_
    simp only [claim_high_bands_deleted_T_mem]
    constructor
    · rintro ⟨hu, hv, hvu⟩; exact ⟨⟨hu, fun h hh => (hvu h hh).symm⟩, hv⟩
    · rintro ⟨⟨hu, huv⟩, hv⟩; exact ⟨hu, hv, fun h hh => (huv h hh).symm⟩
  rw [hswap]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Finset.sum_const, nsmul_eq_mul, claim_high_bands_deleted_T_card ct hc v hv]
  field_simp
  rfl

theorem conjPow_one (k : ℕ) : conjPow k 1 = 1 := by
  unfold conjPow; split_ifs <;> simp

/-- §6 ¶2 (start) for the family: the model is at most the stage-`0` quantity. -/
theorem startP (hb : 1 ≤ ct.b) (hR : ∀ h, 1 ≤ ct.R h) (hG : ∀ h, 1 ≤ ct.G h)
    {N : ℕ} (ms : MSched ct.H N q) (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (Rp : ℝ[X]) (a a' : ℕ)
    (ha : ct.Xn ≤ a) (ha' : a' ≤ 2 * ct.Xn) :
    modelMC ct m ρ ε γ Rp a a' ≤ PhiP ct m ρ ms 0 0 0 ε γ Rp := by
  set I : ℤ → ℕ → ℂ := fun x M => ((∏ h : Fin ct.H, (ct.R h : ℂ)) * ct.Y)⁻¹ *
    ∑ u ∈ ct.ubox, ∑ y ∈ Finset.range ct.Y,
      famF ct.b ct.P γ m ρ ε Rp (ct.pos x M u y).toNat with hI
  set g : ℤ → ℝ := fun x => ∑ M ∈ ct.Mset, jwP ct m ρ x M * ‖I x M‖ with hg
  have hg0 : ∀ x, 0 ≤ g x := fun x => Finset.sum_nonneg fun M _ =>
    mul_nonneg (jwP_nonneg ct m ρ x M) (norm_nonneg _)
  have hin : ∀ x M u t t', innerP ct m ρ ms 0 0 0 ε γ Rp x M u t t' = I x M := by
    intro x M u t t'
    have hω : (Finset.univ.filter fun ω : Fin N → Bool => ∀ i : Fin N, 0 ≤ (i : ℕ) → ω i = false)
        = {fun _ => false} := by
      ext ω; simp [funext_iff]
    have hu : ct.ubox.filter (fun u' => ∀ h : Fin ct.H, (h : ℕ) < 0 → u' h = u h) = ct.ubox := by
      apply Finset.filter_true_of_mem; intro u' _ h hh; exact absurd hh (Nat.not_lt_zero _)
    have hdel : ∀ ω ι, delsP ct ms 0 ω ι = ∅ := by
      intro ω ι; unfold delsP; simp
    have hcp : ∀ z : ℂ, H4.cpow (fun _ : Fin N => false) z = z := by
      intro z; unfold H4.cpow; simp
    have hprod : (∏ h : Fin ct.H, (if 0 ≤ (h : ℕ) then (ct.R h : ℂ) else 1))
        = ∏ h : Fin ct.H, (ct.R h : ℂ) :=
      Finset.prod_congr rfl fun h _ => if_pos (Nat.zero_le _)
    have he0 : H4.Spec.e 0 = 1 := by simp [H4.Spec.e]
    unfold innerP
    rw [hω, hu, hprod, hI]
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun u' _ =>
      Finset.sum_congr rfl fun y _ => ?_)
    rw [Finset.prod_singleton, hcp]
    unfold FdP
    simp only [hdel, Finset.sum_empty, mul_zero, neg_zero, he0, conjPow_one,
      Finset.prod_const_one, mul_one]
    congr 2
    unfold Ctx.zc Ctx.pos
    simp
  have hlaw : ∀ x M u (t t' : Fin N → ℕ), lawKP ct m ρ ms 0 x M u t t' =
      jwP ct m ρ x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * (if t = 0 ∧ t' = 0 then 1 else 0) := by
    intro x M u t t'
    unfold lawKP
    simp only [Nat.not_lt_zero, if_false]
    rw [Fintype.prod_boole]
    congr 2
    simp [funext_iff, forall_and]
  have h0t : (0 : Fin N → ℕ) ∈ ct.tbox ms.s := by
    unfold Ctx.tbox; rw [Fintype.mem_piFinset]; intro i
    simp only [Pi.zero_apply, Finset.mem_range]; exact hG _
  have hRne : (∏ h : Fin ct.H, (ct.R h : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun h _ => by have := hR h; positivity
  have hPhi : PhiP ct m ρ ms 0 0 0 ε γ Rp
      = ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), g x := by
    unfold PhiP
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hg]
    refine Finset.sum_congr rfl fun M _ => ?_
    simp only [hin, hlaw]
    have hts : ∀ c : ℝ, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
        c * (if t = 0 ∧ t' = 0 then (1 : ℝ) else 0) = c := by
      intro c
      rw [Finset.sum_eq_single (0 : Fin N → ℕ)]
      · rw [Finset.sum_eq_single (0 : Fin N → ℕ)]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd h0t h
      · intro b _ hb
        exact Finset.sum_eq_zero fun t' _ => by simp [hb]
      · intro h; exact absurd h0t h
    have hts' : ∀ u : Fin ct.H → ℕ, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
        jwP ct m ρ x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) *
          (if t = 0 ∧ t' = 0 then (1 : ℝ) else 0) * ‖I x M‖
          = jwP ct m ρ x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * ‖I x M‖ := by
      intro u
      have := hts (jwP ct m ρ x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * ‖I x M‖)
      rw [← this]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
      ring
    rw [Finset.sum_congr rfl fun u _ => hts' u, Finset.sum_const, nsmul_eq_mul,
      claim_high_bands_deleted_card_ubox, Finset.prod_inv_distrib]
    field_simp
  rw [hPhi]
  set S := (Finset.range (4 * ct.Xn)).filter (fun x : ℕ => ct.Xn ≤ x ∧ x < 2 * ct.Xn) with hS
  have h1 : modelMC ct m ρ ε γ Rp a a' ≤ ∑ x ∈ S, g x := by
    unfold modelMC
    rw [hS, Finset.sum_filter]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with hc hx
    · simp only [hg, hI]
      refine Finset.sum_le_sum fun M _ => ?_
      rw [mul_one]
    · exfalso; apply hx
      obtain ⟨hc1, hc2⟩ := hc
      have hX95 : 0 < ct.Xr ^ (0.95 : ℝ) :=
        Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (claim_high_bands_deleted_Xr_one_le ct hb)) _
      have ha1 : (ct.Xn : ℝ) ≤ a := by exact_mod_cast ha
      have ha2 : (a' : ℝ) ≤ 2 * ct.Xn := by exact_mod_cast ha'
      constructor
      · have : (ct.Xn : ℝ) ≤ x := by linarith
        exact_mod_cast this
      · have : (x : ℝ) < 2 * ct.Xn := by linarith
        exact_mod_cast this
    · simp only [mul_zero, zero_mul, Finset.sum_const_zero]; exact hg0 _
    · simp
  have h2 : ∑ x ∈ S, g x = ∑ z ∈ S.image (fun x : ℕ => (x : ℤ)), g z :=
    (Finset.sum_image fun x _ y _ hxy => by exact_mod_cast hxy).symm
  have h3 : S.image (fun x : ℕ => (x : ℤ)) ⊆ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn) := by
    intro z hz
    simp only [Finset.mem_image, hS, Finset.mem_filter, Finset.mem_range] at hz
    obtain ⟨x, ⟨_, hx1, hx2⟩, rfl⟩ := hz
    simp only [Finset.mem_Ico]; constructor <;> omega
  rw [h2] at h1
  exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg h3 fun z _ _ => hg0 z)

end MC

/-- **`HStartMonoMC` PROVED** (structural; `ν₀ = 0`). -/
theorem hStartMonoMC_holds (b : ℕ) (hb : 1 ≤ b) (d : ℕ) (γ : ℝ) (q : ℕ) :
    HStartMonoMC b d γ q := by
  intro mm E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 hη1 _ => ⟨1, one_pos, fun χ _ _ => ?_⟩⟩⟩
  intro P _ _ CP _ ν1 bands _
  refine ⟨0, fun ν _ => ?_⟩
  intro m ρ ε Rp N ms
  set ct : Ctx := ⟨b, P, withCP ⟨mm, E, a0, k, 0, η1, χ⟩ CP, ν, bands ν⟩ with hct
  have hb1 : 1 ≤ ct.b := hb
  have hη : 0 ≤ ct.pr.η1 := hη1.le
  have hR := claim_high_bands_deleted_R_one_le ct hb1 hη
  have hG := claim_high_bands_deleted_G_one_le' ct hb1 hη
  have hY : 1 ≤ ct.Y := claim_high_bands_deleted_R_one_le ct hb1 hη _
  refine ⟨fun a a' ha ha' => MC.startP ct m ρ hb1 hR hG ms ε γ Rp a a' ha ha', ?_⟩
  intro k' kd hc hc' hle hband
  exact MC.monoP ct m ρ hR hY ms k' kd hc hc' ε γ Rp hle hband

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.MC.innerP_avg
#print axioms H4P.HL.UR.DC.IntMC.MC.lawKP_agree
#print axioms H4P.HL.UR.DC.IntMC.MC.monoP
#print axioms H4P.HL.UR.DC.IntMC.MC.startP
#print axioms H4P.HL.UR.DC.IntMC.hStartMonoMC_holds
