import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_High

/-!
# App. G, pairs (`d ≥ 3`): `HStartMonoMCPP` (start and monotonicity of the pair stage quantity)

Port of `IntMC.hStartMonoMC_holds` (`MC.innerP_avg`, `MC.lawKP_agree`, `MC.monoP`, `MC.startP`)
to the pair corner family (`PH.PhiPP`, `PH.innerPP`, `PH.lawKPP`, `PH.FdPP`); the pair sum over
`(k₁, k₂)` is outermost, and per pair the argument is verbatim. Structural: no saving, no `P`
input beyond `b ≥ 1`, `η₁ ≥ 0`.

**`hStartMonoMCPP_holds : HStartMonoMCPP b d γ q u`** (PROVED, every `b ≥ 1`).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU

noncomputable section

namespace PH

variable (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ)

/-- the copy sum at a full coordinate vector. -/
def SPP {N : ℕ} (s : PMSched pc.H N q) (k kd : ℕ) (γ : ℝ) (ε : (Fin q → Bool) → ℕ)
    (Rp : ℝ[X]) (x : ℤ) (M k1 k2 : ℕ) (t t' : Fin N → ℕ) (u' : Fin pc.base.H → ℕ) : ℂ :=
  ∑ y ∈ Finset.range pc.base.Y,
    ∏ ω ∈ Finset.univ.filter (fun ω : Fin N → Bool => ∀ i : Fin N, k ≤ (i : ℕ) → ω i = false),
      H4.cpow ω (FdPP pc ρ s kd ω γ ε Rp k1 k2
        (pc.base.zc s.toSched x M u' t t' ω + (pc.base.Q : ℤ) * y))

theorem innerPP_eq {N : ℕ} (s : PMSched pc.H N q) (k kd hc : ℕ) (γ : ℝ)
    (ε : (Fin q → Bool) → ℕ) (Rp : ℝ[X]) (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.base.H → ℕ)
    (t t' : Fin N → ℕ) :
    innerPP pc ρ s k kd hc γ ε Rp x M k1 k2 u t t' =
      (((claim_high_bands_deleted_Pc pc.base hc * pc.base.Y : ℝ) : ℂ))⁻¹ *
        ∑ u' ∈ claim_high_bands_deleted_T pc.base hc u,
          SPP pc ρ s k kd γ ε Rp x M k1 k2 t t' u' := by
  unfold innerPP claim_high_bands_deleted_Pc claim_high_bands_deleted_T SPP
  congr 2
  push_cast
  congr 1
  refine Finset.prod_congr rfl fun h _ => ?_
  split_ifs <;> simp

theorem innerPP_avg (hR : ∀ h, 1 ≤ pc.base.R h) (hY : 1 ≤ pc.base.Y)
    {N : ℕ} (s : PMSched pc.H N q) (k kd hc hc' : ℕ) (γ : ℝ) (ε : (Fin q → Bool) → ℕ)
    (Rp : ℝ[X]) (hle : hc ≤ hc')
    (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.base.H → ℕ) (hu : u ∈ pc.base.ubox) (t t' : Fin N → ℕ) :
    innerPP pc ρ s k kd hc γ ε Rp x M k1 k2 u t t' =
      ((claim_high_bands_deleted_Pc pc.base hc : ℝ) : ℂ)⁻¹ *
        ∑ v ∈ claim_high_bands_deleted_T pc.base hc u,
          innerPP pc ρ s k kd hc' γ ε Rp x M k1 k2 v t t' := by
  set Sf := SPP pc ρ s k kd γ ε Rp x M k1 k2 t t' with hSf
  have hR' : ∑ v ∈ claim_high_bands_deleted_T pc.base hc u,
        innerPP pc ρ s k kd hc' γ ε Rp x M k1 k2 v t t'
      = ∑ v ∈ claim_high_bands_deleted_T pc.base hc u,
        (((claim_high_bands_deleted_Pc pc.base hc' * pc.base.Y : ℝ) : ℂ))⁻¹ *
          ∑ u' ∈ claim_high_bands_deleted_T pc.base hc' v, Sf u' :=
    Finset.sum_congr rfl fun v _ => innerPP_eq pc ρ s k kd hc' γ ε Rp x M k1 k2 v t t'
  rw [hR', innerPP_eq]
  rw [← Finset.mul_sum]
  have hswap : ∑ v ∈ claim_high_bands_deleted_T pc.base hc u,
        ∑ u' ∈ claim_high_bands_deleted_T pc.base hc' v, Sf u'
      = ∑ u' ∈ claim_high_bands_deleted_T pc.base hc u,
        ∑ v ∈ claim_high_bands_deleted_T pc.base hc' u', Sf u' := by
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
  have hcnt : ∀ u' ∈ claim_high_bands_deleted_T pc.base hc u,
      ∑ v ∈ claim_high_bands_deleted_T pc.base hc' u', Sf u'
        = ((claim_high_bands_deleted_Pc pc.base hc' : ℝ) : ℂ) * Sf u' := by
    intro u' hu'
    rw [Finset.sum_const, nsmul_eq_mul]
    have hu'b : u' ∈ pc.base.ubox := ((claim_high_bands_deleted_T_mem pc.base hc u u').1 hu').1
    rw [← claim_high_bands_deleted_T_card pc.base hc' u' hu'b]
    push_cast; rfl
  rw [Finset.sum_congr rfl hcnt, ← Finset.mul_sum]
  have hP := claim_high_bands_deleted_Pc_pos pc.base hR hc
  have hP' := claim_high_bands_deleted_Pc_pos pc.base hR hc'
  have hYp : (0 : ℝ) < pc.base.Y := by exact_mod_cast hY
  push_cast
  have h1 : ((claim_high_bands_deleted_Pc pc.base hc : ℂ)) ≠ 0 := by exact_mod_cast hP.ne'
  have h2 : ((claim_high_bands_deleted_Pc pc.base hc' : ℂ)) ≠ 0 := by exact_mod_cast hP'.ne'
  have h3 : ((pc.base.Y : ℂ)) ≠ 0 := by exact_mod_cast hYp.ne'
  field_simp
  rfl

/-- the pair stage law reads only coordinates below `hc` when every step taken lies in a band
`≤ hc`. -/
theorem lawKPP_agree {N : ℕ} (s : PMSched pc.H N q) (k hc : ℕ)
    (hband : ∀ i : Fin N, (i : ℕ) < k → (s.band i : ℕ) ≤ hc) (x : ℤ) (M k1 k2 : ℕ)
    (u v : Fin pc.base.H → ℕ) (huv : ∀ h : Fin pc.base.H, (h : ℕ) < hc → v h = u h) (t t' : Fin N → ℕ) :
    lawKPP pc ρ s k x M k1 k2 v t t' = lawKPP pc ρ s k x M k1 k2 u t t' := by
  unfold lawKPP
  refine congrArg (HMul.hMul _) (Finset.prod_congr rfl fun i _ => ?_)
  split_ifs with hi
  · have hsum : (∑ h : Fin pc.base.H,
          (if h < s.band i then pc.base.q h M * (v h : ℤ) else 0))
        = ∑ h : Fin pc.base.H, (if h < s.band i then pc.base.q h M * (u h : ℤ) else 0) := by
      refine Finset.sum_congr rfl fun h _ => ?_
      split_ifs with hh
      · rw [huv h (lt_of_lt_of_le (Fin.lt_def.1 hh) (hband i hi))]
      · rfl
    have hc : pc.base.cornerPos s.toSched x M v t t' i
        = pc.base.cornerPos s.toSched x M u t t' i := by
      unfold Ctx.cornerPos
      rw [hsum]
    rw [hc]
  all_goals rfl

/-- moving coordinates `u_h`, `hc ≤ h < hc'`, from inner to outer (triangle inequality). -/
theorem monoPP (hR : ∀ h, 1 ≤ pc.base.R h) (hY : 1 ≤ pc.base.Y) {N : ℕ}
    (s : PMSched pc.H N q) (k kd hc hc' : ℕ) (γ : ℝ) (ε : (Fin q → Bool) → ℕ)
    (Rf : ℕ → ℕ → ℝ[X])
    (hle : hc ≤ hc') (hband : ∀ i : Fin N, (i : ℕ) < k → (s.band i : ℕ) ≤ hc) :
    PhiPP pc ρ s k kd hc γ ε Rf ≤ PhiPP pc ρ s k kd hc' γ ε Rf := by
  unfold PhiPP
  refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ =>
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => ?_
  rw [Finset.sum_comm, Finset.sum_comm (s := pc.base.ubox)]
  conv_rhs => rw [Finset.sum_comm, Finset.sum_comm (s := pc.base.ubox)]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun t' _ => ?_
  set L := fun u => lawKPP pc ρ s k x M k1 k2 u t t' with hL
  set I' := fun v => ‖innerPP pc ρ s k kd hc' γ ε (Rf k1 k2) x M k1 k2 v t t'‖ with hI'
  have hP := claim_high_bands_deleted_Pc_pos pc.base hR hc
  have hstep : ∀ u ∈ pc.base.ubox,
      L u * ‖innerPP pc ρ s k kd hc γ ε (Rf k1 k2) x M k1 k2 u t t'‖
      ≤ ∑ v ∈ claim_high_bands_deleted_T pc.base hc u,
          (claim_high_bands_deleted_Pc pc.base hc)⁻¹ * (L v * I' v) := by
    intro u hu
    rw [innerPP_avg pc ρ hR hY s k kd hc hc' γ ε (Rf k1 k2) hle x M k1 k2 u hu t t',
      norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hP.le]
    have hL0 : 0 ≤ L u := lawKPP_nonneg pc ρ s k x M k1 k2 u t t'
    calc L u * ((claim_high_bands_deleted_Pc pc.base hc)⁻¹ *
          ‖∑ v ∈ claim_high_bands_deleted_T pc.base hc u,
            innerPP pc ρ s k kd hc' γ ε (Rf k1 k2) x M k1 k2 v t t'‖)
        ≤ L u * ((claim_high_bands_deleted_Pc pc.base hc)⁻¹ *
            ∑ v ∈ claim_high_bands_deleted_T pc.base hc u, I' v) := by
          apply mul_le_mul_of_nonneg_left _ hL0
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hP.le)
      _ = ∑ v ∈ claim_high_bands_deleted_T pc.base hc u,
            (claim_high_bands_deleted_Pc pc.base hc)⁻¹ * (L v * I' v) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v hv => ?_
          have hv' := ((claim_high_bands_deleted_T_mem pc.base hc u v).1 hv).2
          rw [hL]; simp only
          rw [lawKPP_agree pc ρ s k hc hband x M k1 k2 u v hv' t t']
          ring
  refine (Finset.sum_le_sum hstep).trans (le_of_eq ?_)
  have hswap : ∑ u ∈ pc.base.ubox, ∑ v ∈ claim_high_bands_deleted_T pc.base hc u,
        (claim_high_bands_deleted_Pc pc.base hc)⁻¹ * (L v * I' v)
      = ∑ v ∈ pc.base.ubox, ∑ u ∈ claim_high_bands_deleted_T pc.base hc v,
        (claim_high_bands_deleted_Pc pc.base hc)⁻¹ * (L v * I' v) := by
    refine Finset.sum_comm' fun u v => ?_
    simp only [claim_high_bands_deleted_T_mem]
    constructor
    · rintro ⟨hu, hv, hvu⟩; exact ⟨⟨hu, fun h hh => (hvu h hh).symm⟩, hv⟩
    · rintro ⟨⟨hu, huv⟩, hv⟩; exact ⟨hu, hv, fun h hh => (huv h hh).symm⟩
  rw [hswap]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Finset.sum_const, nsmul_eq_mul, claim_high_bands_deleted_T_card pc.base hc v hv]
  field_simp
  rfl

theorem conjPow_one' (k : ℕ) : conjPow k 1 = 1 := by
  unfold conjPow; split_ifs <;> simp

theorem e_zero' : e 0 = 1 := by rw [e_eq_spec]; simp [H4.Spec.e]

/-- §6 ¶2 (start) for the pair family: the model is at most the stage-`0` quantity. -/
theorem startPP (hb : 1 ≤ pc.b) (hR : ∀ h, 1 ≤ pc.base.R h) (hG : ∀ h, 1 ≤ pc.base.G h)
    {N : ℕ} (s : PMSched pc.H N q) (γ : ℝ) (ε : (Fin q → Bool) → ℕ) (Rf : ℕ → ℕ → ℝ[X])
    (a a' : ℕ → ℕ → ℕ) (haa : ∀ k1 k2, pc.Xn ≤ a k1 k2 ∧ a' k1 k2 ≤ 2 * pc.b * pc.Xn) :
    PMC.modelPP pc ρ γ ε Rf a a' ≤ PhiPP pc ρ s 0 0 0 γ ε Rf := by
  set I : ℕ → ℕ → ℤ → ℕ → ℂ := fun k1 k2 x M =>
    ((∏ h : Fin pc.H, (pc.base.R h : ℂ)) * pc.base.Y)⁻¹ *
      ∑ u ∈ pc.base.ubox, ∑ y ∈ Finset.range pc.base.Y,
        PMC.FpF pc ρ γ ε (Rf k1 k2) k1 k2 (pc.base.pos x M u y) with hI
  set g : ℕ → ℕ → ℕ → ℝ := fun k1 k2 x =>
    ∑ M ∈ pc.base.Mset, PMC.jwPP pc ρ x M k1 k2 * ‖I k1 k2 x M‖ with hg
  have hg0 : ∀ k1 k2 x, 0 ≤ g k1 k2 x := fun k1 k2 x => Finset.sum_nonneg fun M _ =>
    mul_nonneg (jwPP_nonneg pc ρ _ M k1 k2) (norm_nonneg _)
  have hin : ∀ k1 k2 (x : ℤ) M (u : Fin pc.base.H → ℕ) (t t' : Fin N → ℕ),
      innerPP pc ρ s 0 0 0 γ ε (Rf k1 k2) x M k1 k2 u t t' = I k1 k2 x M := by
    intro k1 k2 x M u t t'
    have hω : (Finset.univ.filter fun ω : Fin N → Bool => ∀ i : Fin N, 0 ≤ (i : ℕ) → ω i = false)
        = {fun _ => false} := by
      ext ω; simp [funext_iff]
    have hu : pc.base.ubox.filter (fun u' => ∀ h : Fin pc.H, (h : ℕ) < 0 → u' h = u h)
        = pc.base.ubox := by
      apply Finset.filter_true_of_mem; intro u' _ h hh; exact absurd hh (Nat.not_lt_zero _)
    have hdel : ∀ ω lb, delsPP pc s 0 ω lb = ∅ := by
      intro ω lb; unfold delsPP; simp
    have hcp : ∀ z : ℂ, H4.cpow (fun _ : Fin N => false) z = z := by
      intro z; unfold H4.cpow; simp
    have hprod : (∏ h : Fin pc.H, (if 0 ≤ (h : ℕ) then (pc.base.R h : ℂ) else 1))
        = ∏ h : Fin pc.H, (pc.base.R h : ℂ) :=
      Finset.prod_congr rfl fun h _ => if_pos (Nat.zero_le _)
    unfold innerPP
    rw [hω]
    simp only [hprod, Nat.not_lt_zero, false_implies, implies_true, Finset.filter_true, hI]
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun u' _ =>
      Finset.sum_congr rfl fun y _ => ?_)
    rw [Finset.prod_singleton, hcp]
    unfold FdPP
    simp only [hdel, Finset.sum_empty, mul_zero, sub_zero, neg_zero, e_zero', conjPow_one',
      Finset.prod_const_one, mul_one]
    congr 1
    unfold Ctx.zc Ctx.pos
    simp
  have hlaw : ∀ (x : ℤ) M k1 k2 (u : Fin pc.base.H → ℕ) (t t' : Fin N → ℕ),
      lawKPP pc ρ s 0 x M k1 k2 u t t' =
      PMC.jwPP pc ρ x M k1 k2 * (∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
        (if t = 0 ∧ t' = 0 then 1 else 0) := by
    intro x M k1 k2 u t t'
    unfold lawKPP
    simp only [Nat.not_lt_zero, if_false]
    rw [Fintype.prod_boole]
    congr 2
    simp [funext_iff, forall_and]
  have h0t : (0 : Fin N → ℕ) ∈ PMC.tboxPP pc s := by
    unfold PMC.tboxPP; rw [Fintype.mem_piFinset]; intro i
    simp only [Pi.zero_apply, Finset.mem_range]; exact hG _
  have hRne : (∏ h : Fin pc.H, (pc.base.R h : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun h _ => by have := hR h; positivity
  have hPhi : PhiPP pc ρ s 0 0 0 γ ε Rf
      = ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, g k1 k2 x := by
    unfold PhiPP
    refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ =>
      Finset.sum_congr rfl fun x _ => ?_
    simp only [hg]
    refine Finset.sum_congr rfl fun M _ => ?_
    simp only [hin, hlaw]
    have hts : ∀ c : ℝ, ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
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
    have hts' : ∀ u : Fin pc.base.H → ℕ, ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
        PMC.jwPP pc ρ x M k1 k2 * (∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
          (if t = 0 ∧ t' = 0 then (1 : ℝ) else 0) * ‖I k1 k2 x M‖
          = PMC.jwPP pc ρ x M k1 k2 * (∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
              ‖I k1 k2 x M‖ := by
      intro u
      have := hts (PMC.jwPP pc ρ x M k1 k2 * (∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
        ‖I k1 k2 x M‖)
      rw [← this]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
      ring
    rw [Finset.sum_congr rfl fun u _ => hts' u, Finset.sum_const, nsmul_eq_mul,
      claim_high_bands_deleted_card_ubox, Finset.prod_inv_distrib]
    have e : (∏ x : Fin pc.base.H, (pc.base.R x : ℝ)) = ∏ h : Fin pc.H, (pc.base.R h : ℝ) := rfl
    rw [e]
    field_simp
  rw [hPhi]
  unfold PMC.modelPP
  refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => ?_
  have hsub : pc.xret ⊆ Finset.range pc.xN := by
    intro x hx
    simp only [PCtx.xret, Finset.mem_Ico] at hx
    simp only [Finset.mem_range, PCtx.xN]
    have : 2 * pc.b * pc.Xn ≤ 4 * pc.b * pc.Xn := by
      have := Nat.zero_le (pc.b * pc.Xn); nlinarith
    omega
  have hX95 : 0 < pc.Xr ^ (0.95 : ℝ) := by
    have : (1 : ℝ) ≤ pc.Xr := by unfold PCtx.Xr; exact one_le_pow₀ (by exact_mod_cast hb)
    exact Real.rpow_pos_of_pos (by linarith) _
  have hXX : (pc.Xn : ℝ) = (pc.b : ℝ) ^ pc.ν := by unfold PCtx.Xn; push_cast; rfl
  calc ∑ x ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset,
        PMC.jwPP pc ρ x M k1 k2 *
          (if (a k1 k2 : ℝ) + pc.Xr ^ (0.95 : ℝ) ≤ x ∧ (x : ℝ) + pc.Xr ^ (0.95 : ℝ) ≤ a' k1 k2
            then 1 else 0) *
          ‖((∏ h : Fin pc.H, (pc.base.R h : ℂ)) * pc.base.Y)⁻¹ *
            ∑ u ∈ pc.base.ubox, ∑ y ∈ Finset.range pc.base.Y,
              PMC.FpF pc ρ γ ε (Rf k1 k2) k1 k2 (pc.base.pos x M u y)‖
      ≤ ∑ x ∈ Finset.range pc.xN, (if x ∈ pc.xret then g k1 k2 x else 0) := by
        refine Finset.sum_le_sum fun x _ => ?_
        split_ifs with hc hx
        · simp only [hg, hI]
          refine Finset.sum_le_sum fun M _ => ?_
          rw [mul_one]
        · exfalso; apply hx
          obtain ⟨hc1, hc2⟩ := hc
          have ha1 : (pc.Xn : ℝ) ≤ a k1 k2 := by exact_mod_cast (haa k1 k2).1
          have ha2 : (a' k1 k2 : ℝ) ≤ 2 * pc.b * pc.Xn := by exact_mod_cast (haa k1 k2).2
          simp only [PCtx.xret, Finset.mem_Ico]
          constructor
          · have : (pc.Xn : ℝ) ≤ x := by linarith
            exact_mod_cast this
          · have : (x : ℝ) < 2 * pc.b * pc.Xn := by linarith
            exact_mod_cast this
        · simp only [mul_zero, zero_mul, Finset.sum_const_zero]; exact hg0 _ _ _
        · simp
    _ = ∑ x ∈ pc.xret, g k1 k2 x := by
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub]

end PH

/-- **`HStartMonoMCPP` PROVED** (structural; `ν₀ = 0`). -/
theorem hStartMonoMCPP_holds (b : ℕ) (hb : 1 ≤ b) (d : ℕ) (γ : ℝ) (q : ℕ) (u : ℝ) :
    HStartMonoMCPP b d γ q u := by
  intro mm E hE a0 c0 l' ha hc0
  refine ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 hη1 _ => ⟨1, one_pos, fun χ _ _ => ?_⟩⟩⟩
  intro P _ _ CP _ ν1 bands _
  refine ⟨0, fun ν _ K _ => ?_⟩
  intro ρ ε Rf N s
  set pc : PCtx := ⟨b, P, (pwithCP ⟨mm, E, a0, k, 0, η1, χ⟩ CP).at b ν K, ν, K, bands ν K⟩
    with hpc
  have hb1 : 1 ≤ pc.base.b := hb
  have hη : 0 ≤ pc.base.pr.η1 := hη1.le
  have hR := claim_high_bands_deleted_R_one_le pc.base hb1 hη
  have hG := claim_high_bands_deleted_G_one_le' pc.base hb1 hη
  have hY : 1 ≤ pc.base.Y := claim_high_bands_deleted_R_one_le pc.base hb1 hη _
  refine ⟨fun a a' haa => PH.startPP pc ρ hb1 hR hG s γ ε Rf a a' fun k1 k2 => ?_, ?_⟩
  · refine ⟨(haa k1 k2).1, ?_⟩
    have := (haa k1 k2).2
    show a' k1 k2 ≤ 2 * b * b ^ ν
    calc a' k1 k2 ≤ 2 * b ^ (ν + 1) := this
      _ = 2 * b * b ^ ν := by ring
  · intro k' kd hc hc' hle hband
    exact PH.monoPP pc ρ hR hY s k' kd hc hc' γ ε Rf hle hband

end

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.PH.monoPP
#print axioms H4P.HL.UR.DC.IntMCPD.PH.startPP
#print axioms H4P.HL.UR.DC.IntMCPD.hStartMonoMCPP_holds
