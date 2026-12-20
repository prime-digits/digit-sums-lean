import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_Eq9Asm
import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_StabFinal

/-!
# Duet D3 (20 Dec): `Eq9MCPP`, `d ≥ 3` — the pair transfer `eq9_transferMCPP`

Port of `claimP_eq9_transfer_ct` / `eq9_transferPU` to the `S⁺` pair weight (`PMC.WextPP`,
`PMC.ZPP`, `PMC.jwPP`): the `(k₁, k₂, x, M, u)`-part of the pair-family law of an event of
`z_0 = x + Σ_h q_h u_h` is at most its uniform `(k₁, k₂, x)` density plus a power of `X`.

* `PMC9.wextPP_nonneg`, `PMC9.tmass`, `PMC9.transfer_ct` (one scale; generated from the public
  proof by `d1220-scripts/mcpp_eq9_gen_transfer.py`, renaming the weight only);
* **`eq9_transferMCPP : StabilityMCPP → MargMCPP → (transfer, saving `min c₂ c_m` and offset
  exponent `min η₂ η_m` before `P`)`**, and `eq9_transferMCPP_of_eq4` (from `Eq4MCPP` alone, via
  `stabilityMCPP_of_eq4`, `margMCPP_of_eq4`).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCP

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC
open H4 H4.Int H4.IntP H4.IntPU

noncomputable section

namespace PMC9

theorem wextPP_nonneg (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (x : ℤ) (M k1 k2 : ℕ) :
    0 ≤ PMC.WextPP pc ρ 1 x M k1 k2 := by
  unfold PMC.WextPP
  split_ifs
  · unfold PMC.WPP
    refine Finset.prod_nonneg fun τ _ => ?_
    have : 0 ≤ 1 * MC.sigP pc.base τ := by unfold MC.sigP Ctx.Xr; positivity
    unfold H4.ptent
    exact mul_nonneg (mul_nonneg (inv_nonneg.2 this) (le_max_left _ _))
      (mul_nonneg (inv_nonneg.2 this) (le_max_left _ _))
  · exact le_rfl

/-- mass, in the `(k₁, k₂, x, M, u)`-part of the pair-family law, of the samples where `F` fails
at `z_0 = x + ∑ q_h u_h`. -/
def tmass (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (F : ℕ → ℕ → ℤ → Prop) : ℝ :=
  ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset, ∑ u ∈ pc.base.ubox,
    if F k1 k2 ((x : ℤ) + ∑ h : Fin pc.H, pc.base.q h M * (u h : ℤ)) then 0
    else PMC.jwPP pc ρ x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹

set_option maxHeartbeats 4000000 in
/-- **PROVED**: the transfer at one scale, for the `S⁺` pair weight. -/
theorem transfer_ct (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (hb : 2 ≤ pc.b) (hη : 0 < pc.pr.η1)
    (hηΔ : pc.pr.η1 ≤ pc.base.Δ / 10) (hχ : 0 < pc.pr.χ) (hχ1 : pc.pr.χ ≤ 1)
    (c2 C2 cm Cm : ℝ) (hC2 : 0 ≤ C2) (hCm : 0 ≤ Cm)
    (hst : ∀ (uu : Fin pc.H → ℕ → ℕ → ℕ → ℤ) (y : ℕ → ℕ → ℕ → ℤ),
        (∀ h M k1 k2, (|uu h M k1 k2| : ℝ) ≤ pc.Xr ^ (pc.base.Δ / 10)) →
        (∀ M k1 k2, (|y M k1 k2| : ℝ) ≤ pc.Xr ^ (pc.base.Δ / 10)) →
        ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
          ∑ x ∈ Finset.Ico (-(pc.Xn : ℤ)) (pc.xN + pc.Xn), ∑ M ∈ pc.base.Mset,
            |PMC.WextPP pc ρ 1 (x + ∑ h : Fin pc.H, pc.base.q h M * uu h M k1 k2
                + (pc.base.Q : ℤ) * y M k1 k2) M k1 k2 - PMC.WextPP pc ρ 1 x M k1 k2| / PMC.ZPP pc 1 /
              ((pc.xN : ℝ) * pc.base.Mset.card * (pc.K : ℝ) ^ 2)
          ≤ C2 * pc.Xr ^ (-c2))
    (hms : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        |∑ M ∈ pc.base.Mset, PMC.jwPP pc ρ x M k1 k2 - ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹|
          ≤ Cm * pc.Xr ^ (-cm))
    (F : ℕ → ℕ → ℤ → Prop) :
    tmass pc ρ F ≤ (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
        (((Finset.range pc.xN).filter (fun x : ℕ => ¬ F k1 k2 x)).card : ℝ)) /
        ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2) + (C2 + Cm) * pc.Xr ^ (-min c2 cm) := by
  have hb1 : (1 : ℝ) ≤ pc.b := by exact_mod_cast (by omega : 1 ≤ pc.b)
  have hX1 : 1 ≤ pc.Xr := one_le_pow₀ hb1
  have hX0 : 0 ≤ pc.Xr := by linarith
  have hZ0 : 0 ≤ PMC.ZPP pc 1 := ZPP_nonneg pc 1
  set Dd : ℝ := (pc.xN : ℝ) * pc.base.Mset.card * (pc.K : ℝ) ^ 2 with hDd
  have hD0 : 0 ≤ Dd := by positivity
  set N0 : ℝ := (pc.xN : ℝ) * (pc.K : ℝ) ^ 2 with hN0
  have hjw : ∀ (x : ℤ) M k1 k2, PMC.jwPP pc ρ x M k1 k2 = PMC.WextPP pc ρ 1 x M k1 k2 / PMC.ZPP pc 1 / Dd :=
    fun x M k1 k2 => rfl
  have hW0 := wextPP_nonneg pc ρ
  have hWs : ∀ (x : ℤ) M k1 k2, PMC.WextPP pc ρ 1 x M k1 k2 ≠ 0 → 0 ≤ x ∧ x < (pc.xN : ℤ) := by
    intro x M k1 k2 h
    unfold PMC.WextPP at h
    split_ifs at h with h1
    · exact h1
    · exact absurd rfl h
  set Kb : ℝ := (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
        (((Finset.range pc.xN).filter (fun x : ℕ => ¬ F k1 k2 x)).card : ℝ)) / N0
      + (C2 + Cm) * pc.Xr ^ (-min c2 cm) with hKb
  have hpow : ∀ c, min c2 cm ≤ c → pc.Xr ^ (-c) ≤ pc.Xr ^ (-min c2 cm) := fun c hc =>
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hper : ∀ u ∈ pc.base.ubox, ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret,
      ∑ M ∈ pc.base.Mset,
      (if F k1 k2 ((x : ℤ) + ∑ h : Fin pc.H, pc.base.q h M * (u h : ℤ)) then 0
        else PMC.jwPP pc ρ x M k1 k2) ≤ Kb := by
    intro u hu
    set S : ℕ → ℤ := fun M => ∑ h : Fin pc.H, pc.base.q h M * (u h : ℤ) with hS
    have hu' : ∀ (h : Fin pc.H) (M k1 k2 : ℕ),
        (|((u h : ℕ) : ℤ)| : ℝ) ≤ pc.Xr ^ (pc.base.Δ / 10) := by
      intro h M k1 k2
      have hR : u h < pc.base.R h := by
        have := Fintype.mem_piFinset.1 hu h
        simpa using this
      have e1 : ((u h : ℕ) : ℝ) ≤ pc.Xr ^ pc.base.η h := by
        have : ((u h : ℕ) : ℝ) < (pc.base.R h : ℝ) := by exact_mod_cast hR
        have h2 : (pc.base.R h : ℝ) ≤ pc.Xr ^ pc.base.η h := by
          unfold Ctx.R; exact Nat.floor_le (Real.rpow_nonneg hX0 _)
        linarith
      have hηh : pc.base.η h ≤ pc.base.Δ / 10 := by
        unfold Ctx.η
        have : pc.pr.χ ^ (2 * (h : ℕ)) ≤ 1 := pow_le_one₀ hχ.le hχ1
        have : pc.pr.χ ^ (2 * (h : ℕ)) * pc.pr.η1 ≤ pc.pr.η1 := by nlinarith
        exact this.trans hηΔ
      have e2 : pc.Xr ^ pc.base.η h ≤ pc.Xr ^ (pc.base.Δ / 10) :=
        Real.rpow_le_rpow_of_exponent_le hX1 hηh
      push_cast
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact e1.trans e2
    have hst' := hst (fun h _ _ _ => ((u h : ℕ) : ℤ)) (fun _ _ _ => 0) hu' (fun _ _ _ => by
      simp only [abs_zero, Int.cast_zero]; positivity)
    simp only [mul_zero, add_zero] at hst'
    have hsplit : ∀ k1 k2 (x : ℕ) M, (if F k1 k2 ((x : ℤ) + S M) then 0 else PMC.jwPP pc ρ x M k1 k2) ≤
        (if F k1 k2 ((x : ℤ) + S M) then 0 else PMC.WextPP pc ρ 1 ((x : ℤ) + S M) M k1 k2 / PMC.ZPP pc 1 / Dd)
        + |PMC.WextPP pc ρ 1 ((x : ℤ) + S M) M k1 k2 - PMC.WextPP pc ρ 1 x M k1 k2| / PMC.ZPP pc 1 / Dd := by
      intro k1 k2 x M
      have hE : 0 ≤ |PMC.WextPP pc ρ 1 ((x : ℤ) + S M) M k1 k2 - PMC.WextPP pc ρ 1 x M k1 k2| / PMC.ZPP pc 1 / Dd := by
        positivity
      split_ifs
      · linarith
      · rw [hjw, ← add_div, ← add_div]
        refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ hZ0) hD0
        have := le_abs_self (PMC.WextPP pc ρ 1 x M k1 k2 - PMC.WextPP pc ρ 1 ((x : ℤ) + S M) M k1 k2)
        rw [abs_sub_comm] at this
        linarith
    -- main part, per pair
    have hmain1 : ∀ k1 k2, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
        (if F k1 k2 ((x : ℤ) + S M) then 0 else PMC.WextPP pc ρ 1 ((x : ℤ) + S M) M k1 k2 / PMC.ZPP pc 1 / Dd)
        ≤ ∑ x ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset,
            (if F k1 k2 (x : ℤ) then 0 else PMC.jwPP pc ρ x M k1 k2) := by
      intro k1 k2
      rw [Finset.sum_comm]
      have h1 : ∀ M ∈ pc.base.Mset, ∑ x ∈ pc.xret,
          (if F k1 k2 ((x : ℤ) + S M) then 0 else PMC.WextPP pc ρ 1 ((x : ℤ) + S M) M k1 k2 / PMC.ZPP pc 1 / Dd)
          ≤ ∑ x ∈ Finset.range pc.xN, (if F k1 k2 (x : ℤ) then 0 else PMC.jwPP pc ρ x M k1 k2) := by
        intro M _
        refine claim_eq9_shift _ (S M) pc.xN
          (fun z => if F k1 k2 z then 0 else PMC.WextPP pc ρ 1 z M k1 k2 / PMC.ZPP pc 1 / Dd)
          (fun z => ?_) (fun z hz => ?_)
        · split_ifs
          · exact le_rfl
          · exact div_nonneg (div_nonneg (hW0 _ _ _ _) hZ0) hD0
        · split_ifs at hz with hF
          · exact absurd rfl hz
          · have : PMC.WextPP pc ρ 1 z M k1 k2 ≠ 0 := by
              intro h0; apply hz; rw [h0]; simp
            exact hWs z M k1 k2 this
      refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
      exact Finset.sum_comm
    have hmain2 : ∀ k1 k2, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset,
          (if F k1 k2 (x : ℤ) then 0 else PMC.jwPP pc ρ x M k1 k2)
        ≤ (((Finset.range pc.xN).filter (fun x : ℕ => ¬ F k1 k2 x)).card : ℝ) / N0 +
          ∑ x ∈ Finset.range pc.xN, |∑ M ∈ pc.base.Mset, PMC.jwPP pc ρ x M k1 k2 - N0⁻¹| := by
      intro k1 k2
      have h2 : ∀ x ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset,
          (if F k1 k2 (x : ℤ) then 0 else PMC.jwPP pc ρ x M k1 k2)
          ≤ (if F k1 k2 (x : ℤ) then 0 else N0⁻¹) +
            |∑ M ∈ pc.base.Mset, PMC.jwPP pc ρ x M k1 k2 - N0⁻¹| := by
        intro x _
        split_ifs
        · simp
        · have := le_abs_self (∑ M ∈ pc.base.Mset, PMC.jwPP pc ρ x M k1 k2 - N0⁻¹)
          linarith
      refine (Finset.sum_le_sum h2).trans ?_
      rw [Finset.sum_add_distrib]
      refine add_le_add (le_of_eq ?_) le_rfl
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
        div_eq_mul_inv]
    have hmain : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
        (if F k1 k2 ((x : ℤ) + S M) then 0 else PMC.WextPP pc ρ 1 ((x : ℤ) + S M) M k1 k2 / PMC.ZPP pc 1 / Dd)
        ≤ (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
            (((Finset.range pc.xN).filter (fun x : ℕ => ¬ F k1 k2 x)).card : ℝ)) / N0
          + Cm * pc.Xr ^ (-cm) := by
      calc _ ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
            ((((Finset.range pc.xN).filter (fun x : ℕ => ¬ F k1 k2 x)).card : ℝ) / N0 +
              ∑ x ∈ Finset.range pc.xN, |∑ M ∈ pc.base.Mset, PMC.jwPP pc ρ x M k1 k2 - N0⁻¹|) :=
            Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ =>
              (hmain1 k1 k2).trans (hmain2 k1 k2)
        _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_div]
        _ ≤ _ := add_le_add le_rfl hms
    have herr : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
        |PMC.WextPP pc ρ 1 ((x : ℤ) + S M) M k1 k2 - PMC.WextPP pc ρ 1 x M k1 k2| / PMC.ZPP pc 1 / Dd
        ≤ C2 * pc.Xr ^ (-c2) := by
      refine le_trans ?_ hst'
      refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => ?_
      have hinj : Set.InjOn (fun x : ℕ => (x : ℤ)) ((pc.xret : Finset ℕ) : Set ℕ) := by
        intro x _ y _ h; simpa using h
      rw [← Finset.sum_image (f := fun z : ℤ => ∑ M ∈ pc.base.Mset,
        |PMC.WextPP pc ρ 1 (z + S M) M k1 k2 - PMC.WextPP pc ρ 1 z M k1 k2| / PMC.ZPP pc 1 / Dd) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ =>
        Finset.sum_nonneg fun M _ => by positivity)
      intro z hz
      simp only [Finset.mem_image, PCtx.xret, Finset.mem_Ico] at hz
      obtain ⟨x, ⟨h1, h2⟩, rfl⟩ := hz
      rw [Finset.mem_Ico]
      have : 2 * pc.b * pc.Xn ≤ pc.xN := by unfold PCtx.xN; nlinarith
      constructor <;> push_cast <;> omega
    calc _ ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
          ((if F k1 k2 ((x : ℤ) + S M) then 0
              else PMC.WextPP pc ρ 1 ((x : ℤ) + S M) M k1 k2 / PMC.ZPP pc 1 / Dd) +
            |PMC.WextPP pc ρ 1 ((x : ℤ) + S M) M k1 k2 - PMC.WextPP pc ρ 1 x M k1 k2| / PMC.ZPP pc 1 / Dd) :=
          Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ =>
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => hsplit k1 k2 x M
      _ = _ + _ := by simp only [Finset.sum_add_distrib]
      _ ≤ _ := add_le_add hmain herr
      _ ≤ Kb := by
          rw [hKb]
          have a1 := mul_le_mul_of_nonneg_left (hpow cm (min_le_right _ _)) hCm
          have a2 := mul_le_mul_of_nonneg_left (hpow c2 (min_le_left _ _)) hC2
          nlinarith
  -- average over u
  have hK0 : 0 ≤ Kb := by
    have h1 : 0 ≤ (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
        (((Finset.range pc.xN).filter (fun x : ℕ => ¬ F k1 k2 x)).card : ℝ)) / N0 :=
      div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
        (by positivity)
    have h2 : 0 ≤ (C2 + Cm) * pc.Xr ^ (-min c2 cm) :=
      mul_nonneg (add_nonneg hC2 hCm) (Real.rpow_nonneg hX0 _)
    exact add_nonneg h1 h2
  have hsumu : ∑ u ∈ pc.base.ubox, ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ ≤ 1 := by
    unfold Ctx.ubox
    refine le_trans (le_of_eq (Finset.prod_univ_sum (ι := Fin pc.base.H)
      (fun h => Finset.range (pc.base.R h)) (fun h (_ : ℕ) => ((pc.base.R h : ℝ))⁻¹)).symm) ?_
    refine Finset.prod_le_one₀ (fun h _ => ?_) fun h _ => ?_
    · exact Finset.sum_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      by_cases h0 : (pc.base.R h : ℝ) = 0
      · simp [h0]
      · rw [mul_inv_cancel₀ h0]
  have hP0 : 0 ≤ ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ :=
    Finset.prod_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
  calc tmass pc ρ F
      = ∑ u ∈ pc.base.ubox, (∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
          ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
            (if F k1 k2 ((x : ℤ) + ∑ h : Fin pc.H, pc.base.q h M * (u h : ℤ)) then 0
              else PMC.jwPP pc ρ x M k1 k2) := by
        unfold tmass
        rw [claimP_eq9_swap5]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ =>
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => ?_
        split_ifs
        · simp
        · ring
    _ ≤ ∑ u ∈ pc.base.ubox, (∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) * Kb :=
        Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hper u hu) hP0
    _ = (∑ u ∈ pc.base.ubox, ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) * Kb := by
        rw [Finset.sum_mul]
    _ ≤ 1 * Kb := mul_le_mul_of_nonneg_right hsumu hK0
    _ = Kb := one_mul Kb

end PMC9

/-- `eq9_basic3PU`, `RegimeUP` form. -/
theorem eq9_basic3MCPP (d : ℕ) (hd : 3 ≤ d) :
    PRegimeUP d (fun pp => 0 < pp.η1 ∧ pp.η1 ≤ 2 * lam d / (pp.m : ℝ) ^ pp.k / 10 ∧
      pp.η1 ≤ 1 / 1000 ∧ 0 < pp.χ ∧ pp.χ ≤ 1) := by
  intro m E hE a0 c0 l' ha hc0
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨0, fun k _ _ => ⟨min (2 * lam d / (m : ℝ) ^ k / 10) (1 / 1000), ?_,
    fun η1 h1 h2 => ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h2.le.trans (min_le_left _ _),
      h2.le.trans (min_le_right _ _), h3, h4.le⟩⟩⟩⟩
  refine lt_min ?_ (by norm_num)
  unfold lam
  have : (0 : ℝ) < (m : ℝ) ^ k := by positivity
  positivity

/-- **PROVED**: the pair-family transfer (`eq9_transferPU` for the `S⁺` pair weight), from
`StabilityMCPP` and `MargMCPP`; saving `min c₂ c_m` and offset exponent `min η₂ η_m` before `P`. -/
theorem eq9_transferMCPP (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : 3 ≤ d) (q : ℕ) (u : ℝ)
    (hS : IntMCPD.StabilityMCPP b d q u) (hM : IntMCPD.MargMCPP b d q u) :
    PRegimeUP d (fun pp => ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧ ForPPU b d u pp (fun P pcs =>
      ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ → ∀ F : ℕ → ℕ → ℤ → Prop,
        PMC9.tmass (pcs ν K) ρ F ≤ (∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox,
          (((Finset.range (pcs ν K).xN).filter (fun x : ℕ => ¬ F k1 k2 x)).card : ℝ)) /
          (((pcs ν K).xN : ℝ) * ((pcs ν K).K : ℝ) ^ 2) + C * (pcs ν K).Xr ^ (-c))) := by
  refine pregimeUP_mono (pregimeUP_and (eq9_basic3MCPP d hd0) (pregimeUP_and hS hM)) ?_
  rintro pp ⟨⟨hη, hηΔ, -, hχ, hχ1⟩, ⟨c2, hc2, η2, hη2, hst⟩, ⟨cm, hcm, ηm, hηm, hms⟩⟩
  refine ⟨min c2 cm, lt_min hc2 hcm, min η2 ηm, lt_min hη2 hηm, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C2, hC2, ν2, H2⟩ := hst P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cm, hCm, νm, Hm⟩ := hms P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  refine ⟨C2 + Cm, by positivity, max ν2 νm, fun ν hν K hK ρ hρ F => ?_⟩
  have hb1 : 1 ≤ b := by omega
  exact PMC9.transfer_ct ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ ρ hb hη hηΔ hχ hχ1
    c2 C2 cm Cm hC2 hCm
    (H2 ν (le_trans (le_max_left _ _) hν) K hK ρ (famOKP_mono hb1 (min_le_left _ _) hρ))
    (Hm ν (le_trans (le_max_right _ _) hν) K hK ρ (famOKP_mono hb1 (min_le_right _ _) hρ)).2 F

/-- **PROVED**: the pair-family transfer from `Eq4MCPP` alone. -/
theorem eq9_transferMCPP_of_eq4 (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : 3 ≤ d) (q : ℕ) (u : ℝ)
    (hu : 0 < u) (h4 : IntMCPD.Eq4MCPP b d q u) :
    PRegimeUP d (fun pp => ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧ ForPPU b d u pp (fun P pcs =>
      ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ → ∀ F : ℕ → ℕ → ℤ → Prop,
        PMC9.tmass (pcs ν K) ρ F ≤ (∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox,
          (((Finset.range (pcs ν K).xN).filter (fun x : ℕ => ¬ F k1 k2 x)).card : ℝ)) /
          (((pcs ν K).xN : ℝ) * ((pcs ν K).K : ℝ) ^ 2) + C * (pcs ν K).Xr ^ (-c))) :=
  eq9_transferMCPP b hb d hd0 q u (IntMCPD.stabilityMCPP_of_eq4 b hb d hd0 q u hu h4)
    (IntMCPD.margMCPP_of_eq4 b hb d q u hu h4)

end

end H4P.HL.UR.DC.IntMCP

#print axioms H4P.HL.UR.DC.IntMCP.PMC9.transfer_ct
#print axioms H4P.HL.UR.DC.IntMCP.eq9_transferMCPP
#print axioms H4P.HL.UR.DC.IntMCP.eq9_transferMCPP_of_eq4
