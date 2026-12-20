import DigitSums.H4P.HL.UR.CubeBox.IntMCEq9MixedTweyl

/-!
# f4p: the exceptional set (7) for the family (port of `eq9_transferMU`, `eq9_excmassU`)

* `MC.transferM` (PROVED): from the family stability body (`StabilityMC`), the `(x, M, u)`-part
  of the family law of an event of `(z_0, M)` is at most its `W⁺/Z⁺`-mass in `(x, M)` plus the
  stability error (the event may depend on `M`, unlike `eq9_transferMC`).
* `Eq5MC G b d q` (**OPEN**, the `S⁺` rerun of INT (5) for `P̂ = P(m · + ρ_{lab0})`,
  G3-CORNERS §4 "(5): for `P̂` … OPEN in Lean"): the harmonics of the quadratic coefficient
  `v q_h(M)² P̂'_2(x)/b^B` are power-small against `W⁺/Z⁺`, the saving `c₁` chosen before `η₁`
  (recorded as `10 η₁ < c₁` at the regime point, which INT's order `c₁` before `η₁` implies).
* `eq9_excmassMC` (PROVED from `StabilityMC`, `MassMC`, `Eq5MC`, any guard): the family-law mass
  of the exceptional set `claim_eq9_exc (labCtx lab0)` at `z_0` is a power (port of
  `eq9_excmassU`: transfer, union over `v ≤ G_h^{0.05}`, Fejér with (5)).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4.Int H4.IntU
open scoped Classical

namespace MC

variable (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ)

set_option maxHeartbeats 2000000 in
/-- **PROVED**: transfer of an `M`-dependent event of `z_0` from the `(x, M, u)`-law to the
`(x, M)`-law `W⁺/Z⁺`, at the cost of the stability error. -/
theorem transferM (hb : 2 ≤ ct.b) (hη : 0 < ct.pr.η1) (hχ : 0 < ct.pr.χ) (hχ1 : ct.pr.χ ≤ 1) (hηΔ : ct.pr.η1 ≤ ct.Δ / 10)
    (C2 c2 : ℝ)
    (hstab : ∀ (u : Fin ct.H → ℕ → ℤ) (y : ℕ → ℤ),
        (∀ h M, (|u h M| : ℝ) ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 10)) →
        (∀ M, (|y M| : ℝ) ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 10)) →
        ∑ x ∈ Finset.Ico (-(ct.Xn : ℤ)) (5 * ct.Xn), ∑ M ∈ ct.Mset,
          |WextP ct m ρ 1 (x + ∑ h : Fin ct.H, ct.q h M * u h M + (ct.Q : ℤ) * y M) M
            - WextP ct m ρ 1 x M| / ZP ct m 1 / (4 * (ct.Xn : ℝ) * ct.Mset.card)
          ≤ C2 * ((ct.b : ℝ) ^ ct.ν) ^ (-c2))
    (E : ℤ → ℕ → Prop) :
    ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
      (if E ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) M
        then jwP ct m ρ x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ else 0)
    ≤ (∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
        (if E (x : ℤ) M then jwP ct m ρ x M else 0)) + C2 * ((ct.b : ℝ) ^ ct.ν) ^ (-c2) := by
  have hb0 : (0 : ℝ) ≤ ct.Xr := by unfold Ctx.Xr; positivity
  have hZ0 : 0 ≤ ZP ct m 1 := ZP_nonneg ct m 1
  set D : ℝ := 4 * (ct.Xn : ℝ) * ct.Mset.card with hD
  have hD0 : 0 ≤ D := by positivity
  have hjw : ∀ (x : ℤ) M, jwP ct m ρ x M = WextP ct m ρ 1 x M / ZP ct m 1 / D :=
    fun x M => rfl
  have hW0 : ∀ (x : ℤ) M, 0 ≤ WextP ct m ρ 1 x M := by
    intro x M
    unfold WextP
    split_ifs
    · unfold WP
      refine Finset.prod_nonneg fun τ _ => ?_
      unfold H4.ptent
      have : 0 ≤ 1 * sigP ct τ := by unfold sigP Ctx.Xr; positivity
      exact mul_nonneg (inv_nonneg.2 this) (le_max_left _ _)
    · exact le_rfl
  have hWs : ∀ (x : ℤ) M, WextP ct m ρ 1 x M ≠ 0 → 0 ≤ x ∧ x < 4 * (ct.Xn : ℤ) := by
    intro x M h
    unfold WextP at h
    split_ifs at h with h1
    · exact h1
    · exact absurd rfl h
  have hX1 : (1 : ℝ) ≤ ct.Xr := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ ct.b))
  set K : ℝ := (∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
        (if E (x : ℤ) M then jwP ct m ρ x M else 0)) + C2 * ((ct.b : ℝ) ^ ct.ν) ^ (-c2) with hK
  have hC0 : 0 ≤ C2 * ((ct.b : ℝ) ^ ct.ν) ^ (-c2) := by
    have h := hstab (fun _ _ => 0) (fun _ => 0)
      (fun _ _ => by simp only [abs_zero, Int.cast_zero]; positivity)
      (fun _ => by simp only [abs_zero, Int.cast_zero]; positivity)
    refine le_trans ?_ h
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ => by positivity
  have hK0 : 0 ≤ K := by
    rw [hK]
    refine add_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ => ?_) hC0
    split_ifs
    · exact jwP_nonneg ct m ρ _ _
    · exact le_rfl
  have hper : ∀ u ∈ ct.ubox, ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset,
      (if E ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) M then jwP ct m ρ x M else 0)
        ≤ K := by
    intro u hu
    set S : ℕ → ℤ := fun M => ∑ h : Fin ct.H, ct.q h M * (u h : ℤ) with hS
    have hu' : ∀ (h : Fin ct.H) (M : ℕ),
        (|((u h : ℕ) : ℤ)| : ℝ) ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 10) := by
      intro h M
      have hR : u h < ct.R h := by
        have := Fintype.mem_piFinset.1 hu h
        simpa using this
      have e1 : ((u h : ℕ) : ℝ) ≤ ct.Xr ^ ct.η h := by
        have : ((u h : ℕ) : ℝ) < (ct.R h : ℝ) := by exact_mod_cast hR
        have h2 : (ct.R h : ℝ) ≤ ct.Xr ^ ct.η h := by
          unfold Ctx.R; exact Nat.floor_le (Real.rpow_nonneg hb0 _)
        linarith
      have hηh : ct.η h ≤ ct.Δ / 10 := by
        unfold Ctx.η
        have : ct.pr.χ ^ (2 * (h : ℕ)) ≤ 1 := pow_le_one₀ hχ.le hχ1
        have : ct.pr.χ ^ (2 * (h : ℕ)) * ct.pr.η1 ≤ ct.pr.η1 := by nlinarith
        exact this.trans hηΔ
      have e2 : ct.Xr ^ ct.η h ≤ ct.Xr ^ (ct.Δ / 10) :=
        Real.rpow_le_rpow_of_exponent_le hX1 hηh
      push_cast
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact e1.trans e2
    have hst' := hstab (fun h _ => ((u h : ℕ) : ℤ)) (fun _ => 0) hu' (fun _ => by
      simp only [abs_zero, Int.cast_zero]; positivity)
    simp only [mul_zero, add_zero] at hst'
    have hsplit : ∀ (x : ℕ) M, (if E ((x : ℤ) + S M) M then jwP ct m ρ x M else 0) ≤
        (if E ((x : ℤ) + S M) M
          then WextP ct m ρ 1 ((x : ℤ) + S M) M / ZP ct m 1 / D else 0) +
        |WextP ct m ρ 1 ((x : ℤ) + S M) M - WextP ct m ρ 1 x M| / ZP ct m 1 / D := by
      intro x M
      have hE : 0 ≤ |WextP ct m ρ 1 ((x : ℤ) + S M) M - WextP ct m ρ 1 x M|
          / ZP ct m 1 / D := by positivity
      split_ifs
      · rw [hjw, ← add_div, ← add_div]
        refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ hZ0) hD0
        have := le_abs_self (WextP ct m ρ 1 x M - WextP ct m ρ 1 ((x : ℤ) + S M) M)
        rw [abs_sub_comm] at this
        linarith
      · linarith
    have hmain : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset,
        (if E ((x : ℤ) + S M) M
          then WextP ct m ρ 1 ((x : ℤ) + S M) M / ZP ct m 1 / D else 0)
        ≤ ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
            (if E (x : ℤ) M then jwP ct m ρ x M else 0) := by
      rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range (4 * ct.Xn))]
      refine Finset.sum_le_sum fun M _ => ?_
      refine claim_eq9_shift _ (S M) (4 * ct.Xn)
        (fun z => if E z M then WextP ct m ρ 1 z M / ZP ct m 1 / D else 0)
        (fun z => ?_) (fun z hz => ?_)
      · split_ifs
        · exact div_nonneg (div_nonneg (hW0 _ _) hZ0) hD0
        · exact le_rfl
      · split_ifs at hz with hF
        · have : WextP ct m ρ 1 z M ≠ 0 := by
            intro h0; apply hz; rw [h0]; simp
          have := hWs z M this
          exact ⟨this.1, by exact_mod_cast this.2⟩
        · exact absurd rfl hz
    have herr : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset,
        |WextP ct m ρ 1 ((x : ℤ) + S M) M - WextP ct m ρ 1 x M| / ZP ct m 1 / D
          ≤ C2 * ((ct.b : ℝ) ^ ct.ν) ^ (-c2) := by
      refine le_trans ?_ hst'
      have hinj : Set.InjOn (fun x : ℕ => (x : ℤ))
          ((Finset.Ico ct.Xn (2 * ct.Xn) : Finset ℕ) : Set ℕ) := by
        intro x _ y _ h; simpa using h
      rw [← Finset.sum_image (f := fun z : ℤ => ∑ M ∈ ct.Mset,
        |WextP ct m ρ 1 (z + S M) M - WextP ct m ρ 1 z M| / ZP ct m 1 / D) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ =>
        Finset.sum_nonneg fun M _ => by positivity)
      intro z hz
      simp only [Finset.mem_image, Finset.mem_Ico] at hz
      obtain ⟨x, ⟨h1, h2⟩, rfl⟩ := hz
      rw [Finset.mem_Ico]
      constructor <;> omega
    calc ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset,
          (if E ((x : ℤ) + S M) M then jwP ct m ρ x M else 0)
        ≤ ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset,
          ((if E ((x : ℤ) + S M) M
              then WextP ct m ρ 1 ((x : ℤ) + S M) M / ZP ct m 1 / D else 0) +
            |WextP ct m ρ 1 ((x : ℤ) + S M) M - WextP ct m ρ 1 x M| / ZP ct m 1 / D) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => hsplit x M
      _ = _ + _ := by simp only [Finset.sum_add_distrib]
      _ ≤ K := add_le_add hmain herr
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
  have hP0 : 0 ≤ ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ :=
    Finset.prod_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
  calc ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
        (if E ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) M
          then jwP ct m ρ x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ else 0)
      = ∑ u ∈ ct.ubox, (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) *
          ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset,
            (if E ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) M
              then jwP ct m ρ x M else 0) := by
        refine Eq.trans (Finset.sum_congr rfl fun x _ => Finset.sum_comm) ?_
        refine Eq.trans Finset.sum_comm ?_
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun M _ => ?_
        split_ifs <;> ring
    _ ≤ ∑ u ∈ ct.ubox, (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * K :=
        Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hper u hu) hP0
    _ = (∑ u ∈ ct.ubox, ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * K := by rw [Finset.sum_mul]
    _ ≤ 1 * K := mul_le_mul_of_nonneg_right hsumu hK0
    _ = K := one_mul K

end MC

/-- **OPEN** (the `S⁺` rerun of INT (5) for `P̂ = P(m · + ρ_{lab0})`, G3-CORNERS §4): the
harmonics of the quadratic coefficient `v q_h(M)² P̂'_2(x)/b^B` against the family law
`W⁺/Z⁺` of `(x, M)` are power-small, for `0 < |v| ≤ X^{0.01}` and every band `h`. The saving
`c₁` is INT's (chosen after `k`, before `η₁`); at the regime point this is recorded as
`10 η₁ < c₁`. Guard `G` on the regime point as in `Eq9BndMC`. -/
def Eq5MC (G : Prm → Prop) (b d q : ℕ) : Prop :=
  RegimeU d (fun pr => G pr → ∃ c1 : ℝ, 0 < c1 ∧ 10 * pr.η1 < c1 ∧ ∃ η : ℝ, 0 < η ∧
    ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ,
      ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ → ∀ h < (cts ν).H, ∀ v : ℤ, v ≠ 0 →
        (|v| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (0.01 : ℝ) →
        ‖∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset,
            ((MC.jwP (cts ν) m ρ x M : ℝ) : ℂ) *
            H4.Spec.e (v * ((cts ν).q h M : ℝ) ^ 2 *
              (((hasseDeriv 2 (derivative (MC.labCtx (cts ν) m ρ (lab0 q)).P)).eval (x : ℤ) : ℤ) : ℝ)
                / (b : ℝ) ^ (cts ν).B)‖
          ≤ C * ((b : ℝ) ^ ν) ^ (-c1)))

set_option maxHeartbeats 4000000 in
/-- **PROVED** (from the family stability and mass bodies and `Eq5MC`, any guard `G`): the
family-law mass of the exceptional set (7) of the distinguished quadratic coefficient at `z_0`
is a power (port of `eq9_excmassU`; saving `min(min c₂ (c₅/2)) (θ_Y/4)`, `ℓ₁ = 1/1000`). -/
theorem eq9_excmassMC (G : Prm → Prop) (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ)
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
    RegimeU d (fun pr => G pr → ∃ θ : ℝ, 0 < θ ∧ ∃ ℓ1 : ℝ, 0 < ℓ1 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ1 →
      ∃ η : ℝ, 0 < η ∧ ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
        ∀ (hh : Fin (cts ν).H) (l k : ℤ), 1 ≤ |l| → |l| ≤ ((cts ν).L ℓ : ℤ) ^ 100 → k ≠ 0 →
        (|k| : ℝ) ≤ ((cts ν).Y : ℝ) ^ (0.001 : ℝ) →
        ∑ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset, ∑ u ∈ (cts ν).ubox,
          (if claim_eq9_exc (MC.labCtx (cts ν) m ρ (lab0 q)) hh M
              ((x : ℤ) + ∑ h : Fin (cts ν).H, (cts ν).q h M * (u h : ℤ)) (k * l)
            then MC.jwP (cts ν) m ρ x M * ∏ h : Fin (cts ν).H, (((cts ν).R h : ℝ))⁻¹ else 0)
          ≤ C * (cts ν).Xr ^ (-θ))) := by
  have hb2 : RegimeU d (fun pr => 0 < pr.η1 ∧ pr.η1 ≤ 1 / 1000 ∧ 0 < pr.χ ∧ pr.χ ≤ 1) := by
    intro m E hE a0 c0 l' ha1 ha2 hc0 hs
    exact ⟨0, fun k _ _ => ⟨1 / 1000, by norm_num, fun η1 h1 h2 =>
      ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h2.le, h3, h4.le⟩⟩⟩⟩
  refine regimeU_mono (regimeU_and hb2 (regimeU_and (eq9_basic3U d hd) (regimeU_and hS
    (regimeU_and hM (regimeU_and h5 (lGrowthU_holds b hb d hd)))))) ?_
  rintro pr ⟨⟨hη, hη', hχ, hχ1⟩, ⟨_, hηΔ0, _, _⟩, hS', hM', h5', hLg⟩ hg
  obtain ⟨c2, hc2, ηs, hηs, hst⟩ := hS' hg
  obtain ⟨cm, hcm, ηm, hηm, hms⟩ := hM' hg
  obtain ⟨c5, hc5, hηc, η5, hη5, H5⟩ := h5' hg
  obtain ⟨θY, hθY, HY0⟩ := hLg 1 one_pos
  set η1 := pr.η1 with hη1def
  set χ := pr.χ with hχdef
  refine ⟨min (min c2 (c5 / 2)) (θY / 4), lt_min (lt_min hc2 (by positivity)) (by positivity),
    1 / 1000, by norm_num, fun ℓ hℓ hℓ' => ⟨min (min ηs ηm) η5,
      lt_min (lt_min hηs hηm) hη5, ?_⟩⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C2, hC2, νs, Hs⟩ := hst P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cm, hCm, νm, Hm⟩ := hms P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C5, hC5, ν5, H5'⟩ := H5 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νY, HY⟩ := HY0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb (θY / 4) (by positivity) 16
  refine ⟨C2 + 64 * (1 + Cm) + 4 * C5, by positivity,
    max (max (max νs νm) (max νY ν5)) (max n2 1), fun ν hν m ρ hF hh l k hl1 hl2 hk0 hkY => ?_⟩
  have hνs : νs ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hν
  have hνm : νm ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hν
  have hνY : νY ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hν5 : ν5 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hn2' : n2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν1 : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  have hb1' : 1 ≤ b := by omega
  have hFs : FamOK b ν ηs m ρ :=
    famOK_mono hb1' (le_trans (min_le_left _ _) (min_le_left _ _)) hF
  have hFm : FamOK b ν ηm m ρ :=
    famOK_mono hb1' (le_trans (min_le_left _ _) (min_le_right _ _)) hF
  have hF5 : FamOK b ν η5 m ρ := famOK_mono hb1' (min_le_right _ _) hF
  have hm1 : 1 ≤ m := hF.1
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  set ct0 : Ctx := MC.labCtx ct m ρ (lab0 q) with hct0
  have hB0 : ct0.B = ct.B := MC.labCtx_B ct m ρ hm1 (lab0 q)
  have hηΔ : ct.pr.η1 ≤ ct.Δ / 10 := by
    have h := hηΔ0
    rw [← hPd] at h
    exact h
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1' : (1 : ℝ) < X := one_lt_pow₀ hb1 (by omega)
  have hX1 : (1 : ℝ) ≤ X := hX1'.le
  have hX0 : (0 : ℝ) < X := by linarith
  have hrp : ∀ e1 e2 : ℝ, e1 ≤ e2 → X ^ e1 ≤ X ^ e2 := fun e1 e2 he =>
    Real.rpow_le_rpow_of_exponent_le hX1 he
  have hY : X ^ θY ≤ (ct.Y : ℝ) := by
    have h1 := HY ν hνY
    have h2 := claim_eq9_L_le_Y ct hb
    have h3 : 1 < X ^ θY := Real.one_lt_rpow hX1' hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (ct.Y : ℝ) < X ^ θY := max_lt h3 hlt
    have : (ct.L 1 : ℝ) ≤ max 1 (ct.Y : ℝ) := h2
    linarith
  have hηH1 : ct.η ct.H ≤ η1 := by
    show χ ^ (2 * ct.H) * η1 ≤ η1
    have : χ ^ (2 * ct.H) ≤ 1 := pow_le_one₀ hχ.le hχ1
    nlinarith
  have hθη : θY ≤ ct.η hh := by
    have hηH : ct.η ct.H ≤ ct.η hh := by
      show χ ^ (2 * ct.H) * η1 ≤ χ ^ (2 * (hh : ℕ)) * η1
      have : χ ^ (2 * ct.H) ≤ χ ^ (2 * (hh : ℕ)) :=
        pow_le_pow_of_le_one hχ.le hχ1 (by have := hh.2; change (hh : ℕ) < ct.H at this; omega)
      exact mul_le_mul_of_nonneg_right this hη.le
    have hYle : (ct.Y : ℝ) ≤ X ^ ct.η ct.H := by
      show ((⌊X ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ X ^ ct.η ct.H
      exact Nat.floor_le (by positivity)
    have : X ^ θY ≤ X ^ ct.η ct.H := hY.trans hYle
    have := (Real.rpow_le_rpow_left_iff hX1').1 this
    linarith
  set η := ct.η hh with hηdef
  have hη1' : η ≤ η1 := by
    show χ ^ (2 * (hh : ℕ)) * η1 ≤ η1
    have : χ ^ (2 * (hh : ℕ)) ≤ 1 := pow_le_one₀ hχ.le hχ1
    nlinarith
  set Gn := ct.G hh with hGn
  have hGX : X ^ (θY / 4) ≤ (Gn : ℝ) := by
    have e1 : X ^ (θY / 2) ≤ X ^ (η / 2) := hrp _ _ (by linarith)
    have e2 : X ^ (η / 2) - 1 < (Gn : ℝ) := Nat.sub_one_lt_floor _
    have e3 : X ^ (θY / 2) = X ^ (θY / 4) * X ^ (θY / 4) := by rw [← Real.rpow_add hX0]; ring_nf
    have e4 := H2 ν hn2'
    nlinarith
  have hG16 : (16 : ℝ) ≤ Gn := (H2 ν hn2').trans hGX
  have hGpos : (0 : ℝ) < Gn := by linarith
  have hGup : (Gn : ℝ) ≤ X ^ (η / 2) := by
    show ((⌊X ^ (ct.η hh / 2)⌋₊ : ℕ) : ℝ) ≤ X ^ (η / 2)
    exact Nat.floor_le (by positivity)
  set kk : ℤ := k * l with hkk
  set δ : ℝ := (Gn : ℝ) ^ (-(1.9 : ℝ)) with hδdef
  set V : ℕ := ⌊(Gn : ℝ) ^ (0.05 : ℝ)⌋₊ with hV
  set θv : ℕ → ℕ → ℕ → ℝ := fun v x M => v * kk * (ct.q hh M : ℝ) ^ 2 *
    (((hasseDeriv 2 (derivative ct0.P)).eval (x : ℤ) : ℤ) : ℝ) / (ct.b : ℝ) ^ ct0.B with hθv
  have hjw0 : ∀ (x : ℤ) M, 0 ≤ MC.jwP ct m ρ x M := fun x M => MC.jwP_nonneg ct m ρ x M
  -- step 1: transfer
  have ht := MC.transferM ct m ρ hb hη hχ hχ1 hηΔ C2 c2 (Hs ν hνs m ρ hFs)
    (fun z M => claim_eq9_exc ct0 hh M z kk)
  -- step 2: union over v
  have hunion : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
      (if claim_eq9_exc ct0 hh M (x : ℤ) kk then MC.jwP ct m ρ x M else 0) ≤
      ∑ v ∈ Finset.Icc 1 V, ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
        (if H4.dist1 (θv v x M) ≤ δ then MC.jwP ct m ρ x M else 0) := by
    rw [Finset.sum_comm (s := Finset.Icc 1 V)]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.sum_comm (s := Finset.Icc 1 V)]
    refine Finset.sum_le_sum fun M _ => ?_
    have hnn : ∀ v ∈ Finset.Icc 1 V, 0 ≤ (if H4.dist1 (θv v x M) ≤ δ then MC.jwP ct m ρ x M else 0) :=
      fun v _ => by split_ifs <;> [exact hjw0 _ _; exact le_rfl]
    split_ifs with hex
    · obtain ⟨v, hv1, hvG, hdv⟩ := hex
      have hvV : v ∈ Finset.Icc 1 V := Finset.mem_Icc.2 ⟨hv1, Nat.le_floor hvG⟩
      refine le_trans ?_ (Finset.single_le_sum hnn hvV)
      have : H4.dist1 (θv v x M) ≤ δ := hdv
      rw [if_pos this]
    · exact Finset.sum_nonneg hnn
  -- the mass
  have hW : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, MC.jwP ct m ρ x M ≤ 1 + Cm := by
    have hm1 := (Hm ν hνm m ρ hFm).1
    have hXc : X ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have := le_abs_self (∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, MC.jwP ct m ρ x M - 1)
    have : Cm * X ^ (-cm) ≤ Cm := mul_le_of_le_one_right hCm hXc
    have hm1' : |∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, MC.jwP ct m ρ x M - 1|
        ≤ Cm * X ^ (-cm) := hm1
    linarith
  -- size of the multipliers
  have hk : (|kk| : ℝ) ≤ X ^ (0.101 * η1) := by
    have hYa : (ct.Y : ℝ) ≤ X ^ η1 := by
      have : (ct.Y : ℝ) ≤ X ^ ct.η ct.H := by
        show ((⌊X ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ X ^ ct.η ct.H
        exact Nat.floor_le (by positivity)
      exact this.trans (hrp _ _ hηH1)
    have hm' : (|k| : ℝ) ≤ X ^ (0.001 * η1) := by
      refine hkY.trans ?_
      calc ((ct.Y : ℝ)) ^ (0.001 : ℝ) ≤ (X ^ η1) ^ (0.001 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hYa (by norm_num)
        _ = X ^ (0.001 * η1) := by rw [← Real.rpow_mul hX0.le]; ring_nf
    have hL := claim_eq9_L_le ct hb ℓ hℓ.le hη hχ hχ1
    have hl' : (|l| : ℝ) ≤ X ^ (0.1 * η1) := by
      have h1 : (|l| : ℝ) ≤ ((ct.L ℓ : ℝ)) ^ 100 := by
        have : ((|l| : ℤ) : ℝ) ≤ (((ct.L ℓ : ℤ) ^ 100 : ℤ) : ℝ) := by exact_mod_cast hl2
        push_cast at this; exact this
      refine h1.trans ?_
      calc ((ct.L ℓ : ℝ)) ^ 100 ≤ (X ^ (ℓ * η1)) ^ (100 : ℕ) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hL 100
        _ = X ^ (ℓ * η1 * 100) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_cast
        _ ≤ X ^ (0.1 * η1) := hrp _ _ (by
            have := mul_le_mul_of_nonneg_right hℓ'.le hη.le; linarith)
    rw [hkk]; push_cast
    rw [abs_mul]
    calc |(k : ℝ)| * |(l : ℝ)| ≤ X ^ (0.001 * η1) * X ^ (0.1 * η1) :=
          mul_le_mul hm' hl' (abs_nonneg _) (by positivity)
      _ = X ^ (0.101 * η1) := by rw [← Real.rpow_add hX0]; ring_nf
  -- step 3: the Fejér majorant for each v
  set H : ℕ := ⌊(Gn : ℝ) ^ (1.9 : ℝ) / 16⌋₊ with hHdef
  have hG1 : (1 : ℝ) ≤ Gn := by linarith
  have hG19 : (Gn : ℝ) ≤ (Gn : ℝ) ^ (1.9 : ℝ) := by
    calc (Gn : ℝ) = (Gn : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hG1 (by norm_num)
  have hGp : 0 < (Gn : ℝ) ^ (1.9 : ℝ) := by positivity
  have hHlt : (Gn : ℝ) ^ (1.9 : ℝ) / 16 < H + 1 := Nat.lt_floor_add_one _
  have hHle : (H : ℝ) ≤ (Gn : ℝ) ^ (1.9 : ℝ) / 16 := Nat.floor_le (by positivity)
  have hδinv : δ = ((Gn : ℝ) ^ (1.9 : ℝ))⁻¹ := by rw [hδdef, Real.rpow_neg hGpos.le]
  have hδH : δ ≤ 1 / (8 * ((H : ℝ) + 1)) := by
    rw [hδinv, inv_eq_one_div, div_le_div_iff₀ hGp (by positivity)]
    linarith
  have hstep3 : ∀ v ∈ Finset.Icc 1 V, ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
      (if H4.dist1 (θv v x M) ≤ δ then MC.jwP ct m ρ x M else 0) ≤
      64 * (1 + Cm) * δ + 4 * (C5 * X ^ (-c5)) := by
    intro v hv
    have hv1 : 1 ≤ v := (Finset.mem_Icc.1 hv).1
    have hvV : v ≤ V := (Finset.mem_Icc.1 hv).2
    set S := Finset.range (4 * ct.Xn) ×ˢ ct.Mset with hS
    have hε : ∀ r : ℤ, r ≠ 0 → |r| ≤ H →
        ‖∑ p ∈ S, ((MC.jwP ct m ρ p.1 p.2 : ℝ) : ℂ) * DigitSums.ErdosTuran.e (r * θv v p.1 p.2)‖ ≤
          C5 * X ^ (-c5) := by
      intro r hr hrH
      have hl0 : l ≠ 0 := by rintro rfl; simp at hl1
      have hne : r * (v : ℤ) * kk ≠ 0 :=
        mul_ne_zero (mul_ne_zero hr (by exact_mod_cast (by omega : v ≠ 0)))
          (mul_ne_zero hk0 hl0)
      have hsz : |(((r * (v : ℤ) * kk : ℤ)) : ℝ)| ≤ X ^ (0.01 : ℝ) := by
        have hr' : (|r| : ℝ) ≤ (Gn : ℝ) ^ (1.9 : ℝ) := by
          have : (|r| : ℝ) ≤ (H : ℝ) := by exact_mod_cast hrH
          linarith
        have hv' : (v : ℝ) ≤ (Gn : ℝ) ^ (0.05 : ℝ) := by
          have : (v : ℝ) ≤ (V : ℝ) := by exact_mod_cast hvV
          exact this.trans (Nat.floor_le (by positivity))
        have hG195 : (Gn : ℝ) ^ (1.9 : ℝ) * (Gn : ℝ) ^ (0.05 : ℝ) ≤ X ^ (0.975 * η1) := by
          rw [← Real.rpow_add hGpos]
          calc (Gn : ℝ) ^ ((1.9 : ℝ) + 0.05) ≤ (X ^ (η / 2)) ^ ((1.9 : ℝ) + 0.05) :=
                Real.rpow_le_rpow hGpos.le hGup (by norm_num)
            _ = X ^ (0.975 * η) := by rw [← Real.rpow_mul hX0.le]; ring_nf
            _ ≤ X ^ (0.975 * η1) := hrp _ _ (by linarith)
        have e : |(((r * (v : ℤ) * kk : ℤ)) : ℝ)| = |(r : ℝ)| * (v : ℝ) * |(kk : ℝ)| := by
          push_cast; rw [abs_mul, abs_mul, Nat.abs_cast]
        rw [e]
        calc |(r : ℝ)| * (v : ℝ) * |(kk : ℝ)| ≤ (Gn : ℝ) ^ (1.9 : ℝ) * (Gn : ℝ) ^ (0.05 : ℝ) *
              X ^ (0.101 * η1) :=
            mul_le_mul (mul_le_mul hr' hv' (Nat.cast_nonneg _) (by positivity)) hk (abs_nonneg _)
              (by positivity)
          _ ≤ X ^ (0.975 * η1) * X ^ (0.101 * η1) :=
              mul_le_mul_of_nonneg_right hG195 (by positivity)
          _ = X ^ (1.076 * η1) := by rw [← Real.rpow_add hX0]; ring_nf
          _ ≤ X ^ (0.01 : ℝ) := hrp _ _ (by linarith)
      have h5 := H5' ν hν5 m ρ hF5 hh hh.2 (r * (v : ℤ) * kk) hne hsz
      refine le_of_eq_of_le ?_ h5
      rw [hS, Finset.sum_product]
      refine congrArg norm (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => ?_)
      have harg : (r : ℝ) * θv v x M = ((r * (v : ℤ) * kk : ℤ) : ℝ) * (ct.q hh M : ℝ) ^ 2 *
          (((hasseDeriv 2 (derivative ct0.P)).eval (x : ℤ) : ℤ) : ℝ) / (ct.b : ℝ) ^ ct.B := by
        simp only [hθv]; rw [hB0]; push_cast; ring
      rw [← H4.pac_e_eq, harg]
    have hfej := claim_eq9_fejer S (fun p => MC.jwP ct m ρ p.1 p.2) (fun p => hjw0 _ _)
      (fun p => θv v p.1 p.2) H δ hδH (C5 * X ^ (-c5)) (by positivity) hε
    have hlhs : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
        (if H4.dist1 (θv v x M) ≤ δ then MC.jwP ct m ρ x M else 0) =
        ∑ p ∈ S, (if δ < H4.dist1 (θv v p.1 p.2) then 0 else MC.jwP ct m ρ p.1 p.2) := by
      rw [hS, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => ?_
      by_cases hd : H4.dist1 (θv v x M) ≤ δ
      · rw [if_pos hd, if_neg (not_lt.2 hd)]
      · rw [if_neg hd, if_pos (lt_of_not_ge hd)]
    have hWS : ∑ p ∈ S, MC.jwP ct m ρ p.1 p.2 ≤ 1 + Cm := by
      rw [hS, Finset.sum_product]; exact hW
    have hWS0 : 0 ≤ ∑ p ∈ S, MC.jwP ct m ρ p.1 p.2 := Finset.sum_nonneg fun p _ => hjw0 _ _
    rw [hlhs]
    refine hfej.trans ?_
    have hH1 : (0 : ℝ) < (H : ℝ) + 1 := by positivity
    have : 4 * (∑ p ∈ S, MC.jwP ct m ρ p.1 p.2) / ((H : ℝ) + 1) ≤ 64 * (1 + Cm) * δ := by
      rw [div_le_iff₀ hH1, hδinv]
      have h1 : 4 * (∑ p ∈ S, MC.jwP ct m ρ p.1 p.2) ≤ 4 * (1 + Cm) := by linarith
      have h2 : 4 * (1 + Cm) = 64 * (1 + Cm) * ((Gn : ℝ) ^ (1.9 : ℝ))⁻¹ *
          ((Gn : ℝ) ^ (1.9 : ℝ) / 16) := by field_simp; ring
      have h3 : 64 * (1 + Cm) * ((Gn : ℝ) ^ (1.9 : ℝ))⁻¹ * ((Gn : ℝ) ^ (1.9 : ℝ) / 16) ≤
          64 * (1 + Cm) * ((Gn : ℝ) ^ (1.9 : ℝ))⁻¹ * ((H : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hHlt.le (by positivity)
      linarith
    linarith
  -- step 4: assemble
  have hsum4 : ∑ v ∈ Finset.Icc 1 V, ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
      (if H4.dist1 (θv v x M) ≤ δ then MC.jwP ct m ρ x M else 0) ≤
      (Gn : ℝ) ^ (0.05 : ℝ) * (64 * (1 + Cm) * δ + 4 * (C5 * X ^ (-c5))) := by
    refine (Finset.sum_le_sum hstep3).trans ?_
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have : ((V + 1 - 1 : ℕ) : ℝ) ≤ (Gn : ℝ) ^ (0.05 : ℝ) := by
      rw [Nat.add_sub_cancel]; exact Nat.floor_le (by positivity)
    exact mul_le_mul_of_nonneg_right this (by rw [hδinv]; positivity)
  have hA : (Gn : ℝ) ^ (0.05 : ℝ) * δ ≤ X ^ (-(θY / 4)) := by
    rw [hδdef, ← Real.rpow_add hGpos]
    calc (Gn : ℝ) ^ ((0.05 : ℝ) + -(1.9 : ℝ)) ≤ (Gn : ℝ) ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hG1 (by norm_num)
      _ ≤ (X ^ (θY / 4)) ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hGX (by norm_num)
      _ = X ^ (-(θY / 4)) := by rw [← Real.rpow_mul hX0.le]; ring_nf
  have hB : (Gn : ℝ) ^ (0.05 : ℝ) * X ^ (-c5) ≤ X ^ (-(c5 / 2)) := by
    have : (Gn : ℝ) ^ (0.05 : ℝ) ≤ X ^ (0.025 * η1) := by
      calc (Gn : ℝ) ^ (0.05 : ℝ) ≤ (X ^ (η / 2)) ^ (0.05 : ℝ) :=
            Real.rpow_le_rpow hGpos.le hGup (by norm_num)
        _ = X ^ (0.025 * η) := by rw [← Real.rpow_mul hX0.le]; ring_nf
        _ ≤ X ^ (0.025 * η1) := hrp _ _ (by linarith)
    calc (Gn : ℝ) ^ (0.05 : ℝ) * X ^ (-c5) ≤ X ^ (0.025 * η1) * X ^ (-c5) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = X ^ (0.025 * η1 + -c5) := by rw [← Real.rpow_add hX0]
      _ ≤ X ^ (-(c5 / 2)) := hrp _ _ (by linarith)
  have hpow : ∀ e, min (min c2 (c5 / 2)) (θY / 4) ≤ e →
      X ^ (-e) ≤ X ^ (-min (min c2 (c5 / 2)) (θY / 4)) := fun e he => hrp _ _ (by linarith)
  have a1 := mul_le_mul_of_nonneg_left (hpow c2 (le_trans (min_le_left _ _) (min_le_left _ _))) hC2
  have a2 := mul_le_mul_of_nonneg_left (hpow (θY / 4) (min_le_right _ _))
    (by positivity : (0 : ℝ) ≤ 64 * (1 + Cm))
  have a3 := mul_le_mul_of_nonneg_left (hpow (c5 / 2) (le_trans (min_le_left _ _) (min_le_right _ _)))
    (by positivity : (0 : ℝ) ≤ 4 * C5)
  have hht : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
      (if claim_eq9_exc ct0 hh M ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) kk
        then MC.jwP ct m ρ x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ else 0) ≤
      (∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
        (if claim_eq9_exc ct0 hh M (x : ℤ) kk then MC.jwP ct m ρ x M else 0)) + C2 * X ^ (-c2) := ht
  change _ ≤ (C2 + 64 * (1 + Cm) + 4 * C5) * X ^ (-min (min c2 (c5 / 2)) (θY / 4))
  refine hht.trans ?_
  have hC : (Gn : ℝ) ^ (0.05 : ℝ) * (64 * (1 + Cm) * δ + 4 * (C5 * X ^ (-c5))) =
      64 * (1 + Cm) * ((Gn : ℝ) ^ (0.05 : ℝ) * δ) + 4 * C5 * ((Gn : ℝ) ^ (0.05 : ℝ) * X ^ (-c5)) := by
    ring
  have b1 := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 64 * (1 + Cm))
  have b2 := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 4 * C5)
  have := hunion.trans hsum4
  linarith


end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.eq9_excmassMC
#print axioms H4P.HL.UR.DC.IntMC.MC.transferM
