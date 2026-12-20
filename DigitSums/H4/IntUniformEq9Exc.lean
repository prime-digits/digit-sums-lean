import DigitSums.H4.IntUniformEq9Tweyl

/-!
# G2a: `claim_eq9_excmass` in the uniform form

Ports of `H4.Int.claim_eq9_transferM` (saving `min c₂ c_m` before `P`), `claim_eq9_eq5u`
(INT (5) with `c₁` fixed after `k` and before `η₁`, from `eq5_scaleU`, whose `c₁` is chosen
before `P`) and `claim_eq9_excmass` (saving `min(min c_tr (c₅/2)) (θ_Y/4)`, `ℓ₁ = 1/1000`,
before `P`). Proofs are the public ones with the choices moved above `intro P`.
-/

open Finset Polynomial
open scoped Classical

namespace H4.IntU

open H4.Int

noncomputable section

set_option maxHeartbeats 2000000 in
/-- `claim_eq9_transferM`, uniform form. -/
theorem eq9_transferMU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) :
    RegimeU d (fun pr => ∃ c : ℝ, 0 < c ∧ ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ F : ℤ → ℕ → Prop,
        ∑ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset, ∑ u ∈ (cts ν).ubox,
          (if F ((x : ℤ) + ∑ h : Fin (cts ν).H, (cts ν).q h M * (u h : ℤ)) M then 0
            else (cts ν).jw x M * ∏ h : Fin (cts ν).H, (((cts ν).R h : ℝ))⁻¹)
        ≤ (∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset,
            (if F (x : ℤ) M then 0 else (cts ν).jw x M)) + C * (cts ν).Xr ^ (-c))) := by
  refine regimeU_mono (regimeU_and (eq9_basic3U d hd)
    (regimeU_and (stabilityU_holds b hb d hd) (massU_holds b hb d hd))) ?_
  rintro pr ⟨⟨hη, hηΔ, hχ, hχ1⟩, ⟨c2, hc2, hst⟩, ⟨cm, hcm, hms⟩⟩
  refine ⟨min c2 cm, lt_min hc2 hcm, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  obtain ⟨C2, hC2, ν2, H2⟩ := hst P rfl hlead CP hCP ν1 bands hbands
  obtain ⟨Cm, hCm, νm, Hm⟩ := hms P rfl hlead CP hCP ν1 bands hbands
  refine ⟨C2 + Cm, by positivity, max ν2 νm, fun ν hν F => ?_⟩
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  have hηc : 0 < ct.pr.η1 := hη
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hX1 : 1 ≤ ct.Xr := one_le_pow₀ hb1
  have hX0 : 0 ≤ ct.Xr := by linarith
  have hZ0 : 0 ≤ ct.Z 1 := ct.Z_nonneg 1
  set D : ℝ := 4 * (ct.Xn : ℝ) * ct.Mset.card with hD
  have hD0 : 0 ≤ D := by positivity
  have hjw : ∀ (x : ℤ) M, ct.jw x M = ct.Wext 1 x M / ct.Z 1 / D := fun x M => rfl
  have hW0 : ∀ (x : ℤ) M, 0 ≤ ct.Wext 1 x M := by
    intro x M
    unfold Ctx.Wext
    split_ifs
    · unfold Ctx.W
      refine Finset.prod_nonneg fun τ _ => ?_
      unfold ptent
      have : 0 ≤ 1 * ct.sig τ := by unfold Ctx.sig Ctx.Xr; positivity
      exact mul_nonneg (inv_nonneg.2 this) (le_max_left _ _)
    · exact le_rfl
  have hWs : ∀ (x : ℤ) M, ct.Wext 1 x M ≠ 0 → 0 ≤ x ∧ x < 4 * (ct.Xn : ℤ) := by
    intro x M h
    unfold Ctx.Wext at h
    split_ifs at h with h1
    · exact h1
    · exact absurd rfl h
  -- the error bounds
  have hstab := H2 ν (le_trans (le_max_left _ _) hν)
  set T0 : ℝ := ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
      (if F (x : ℤ) M then 0 else ct.jw x M) with hT0
  have hT00 : 0 ≤ T0 := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ => by
    split_ifs
    · exact le_rfl
    · exact ct.jw_nonneg _ _
  set K : ℝ := T0 + (C2 + Cm) * ct.Xr ^ (-min c2 cm) with hK
  have hpow : ∀ c, min c2 cm ≤ c → ct.Xr ^ (-c) ≤ ct.Xr ^ (-min c2 cm) := fun c hc =>
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  -- per u
  have hper : ∀ u ∈ ct.ubox, ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset,
      (if F ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) M then 0 else ct.jw x M) ≤ K := by
    intro u hu
    set S : ℕ → ℤ := fun M => ∑ h : Fin ct.H, ct.q h M * (u h : ℤ) with hS
    -- stability with the shift u
    have hu' : ∀ (h : Fin ct.H) (M : ℕ), (|((u h : ℕ) : ℤ)| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (ct.Δ / 10) := by
      intro h M
      have hR : u h < ct.R h := by
        have := Fintype.mem_piFinset.1 hu h
        simpa using this
      have e1 : ((u h : ℕ) : ℝ) ≤ ct.Xr ^ ct.η h := by
        have : ((u h : ℕ) : ℝ) < (ct.R h : ℝ) := by exact_mod_cast hR
        have h2 : (ct.R h : ℝ) ≤ ct.Xr ^ ct.η h := by
          unfold Ctx.R; exact Nat.floor_le (Real.rpow_nonneg hX0 _)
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
    -- pointwise split
    have hsplit : ∀ (x : ℕ) M, (if F ((x : ℤ) + S M) M then 0 else ct.jw x M) ≤
        (if F ((x : ℤ) + S M) M then 0 else ct.Wext 1 ((x : ℤ) + S M) M / ct.Z 1 / D) +
        |ct.Wext 1 ((x : ℤ) + S M) M - ct.Wext 1 x M| / ct.Z 1 / D := by
      intro x M
      have hE : 0 ≤ |ct.Wext 1 ((x : ℤ) + S M) M - ct.Wext 1 x M| / ct.Z 1 / D := by positivity
      split_ifs
      · linarith
      · rw [hjw, ← add_div, ← add_div]
        refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ hZ0) hD0
        have := le_abs_self (ct.Wext 1 x M - ct.Wext 1 ((x : ℤ) + S M) M)
        rw [abs_sub_comm] at this
        linarith
    -- main part
    have hmain : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset,
        (if F ((x : ℤ) + S M) M then 0 else ct.Wext 1 ((x : ℤ) + S M) M / ct.Z 1 / D)
        ≤ T0 + Cm * ct.Xr ^ (-cm) := by
      rw [Finset.sum_comm]
      have h1 : ∀ M ∈ ct.Mset, ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn),
          (if F ((x : ℤ) + S M) M then 0 else ct.Wext 1 ((x : ℤ) + S M) M / ct.Z 1 / D)
          ≤ ∑ x ∈ Finset.range (4 * ct.Xn), (if F (x : ℤ) M then 0 else ct.jw x M) := by
        intro M _
        refine claim_eq9_shift _ (S M) (4 * ct.Xn)
          (fun z => if F z M then 0 else ct.Wext 1 z M / ct.Z 1 / D) (fun z => ?_) (fun z hz => ?_)
        · split_ifs
          · exact le_rfl
          · exact div_nonneg (div_nonneg (hW0 _ _) hZ0) hD0
        · split_ifs at hz with hF
          · exact absurd rfl hz
          · have : ct.Wext 1 z M ≠ 0 := by
              intro h0; apply hz; rw [h0]; simp
            have := hWs z M this
            exact ⟨this.1, by exact_mod_cast this.2⟩
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_comm]
      have : 0 ≤ Cm * ct.Xr ^ (-cm) := by positivity
      linarith
    -- error part
    have herr : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset,
        |ct.Wext 1 ((x : ℤ) + S M) M - ct.Wext 1 x M| / ct.Z 1 / D ≤ C2 * ct.Xr ^ (-c2) := by
      refine le_trans ?_ hst'
      have hinj : Set.InjOn (fun x : ℕ => (x : ℤ)) ((Finset.Ico ct.Xn (2 * ct.Xn) : Finset ℕ) : Set ℕ) := by
        intro x _ y _ h; simpa using h
      rw [← Finset.sum_image (f := fun z : ℤ => ∑ M ∈ ct.Mset,
        |ct.Wext 1 (z + S M) M - ct.Wext 1 z M| / ct.Z 1 / D) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ =>
        Finset.sum_nonneg fun M _ => by positivity)
      intro z hz
      simp only [Finset.mem_image, Finset.mem_Ico] at hz
      obtain ⟨x, ⟨h1, h2⟩, rfl⟩ := hz
      rw [Finset.mem_Ico]
      change -(ct.Xn : ℤ) ≤ (x : ℤ) ∧ (x : ℤ) < 5 * (ct.Xn : ℤ)
      constructor <;> omega
    calc ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset,
          (if F ((x : ℤ) + S M) M then 0 else ct.jw x M)
        ≤ ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset,
          ((if F ((x : ℤ) + S M) M then 0 else ct.Wext 1 ((x : ℤ) + S M) M / ct.Z 1 / D) +
            |ct.Wext 1 ((x : ℤ) + S M) M - ct.Wext 1 x M| / ct.Z 1 / D) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => hsplit x M
      _ = _ + _ := by simp only [Finset.sum_add_distrib]
      _ ≤ _ := add_le_add hmain herr
      _ ≤ K := by
          rw [hK]
          have a1 := mul_le_mul_of_nonneg_left (hpow cm (min_le_right _ _)) hCm
          have a2 := mul_le_mul_of_nonneg_left (hpow c2 (min_le_left _ _)) hC2
          nlinarith
  -- average over u
  have hK0 : 0 ≤ K := by rw [hK]; positivity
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
        (if F ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) M then 0
          else ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹)
      = ∑ u ∈ ct.ubox, (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) *
          ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset,
            (if F ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) M then 0 else ct.jw x M) := by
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

/-- `claim_eq9_eq5u`, uniform form: `c₁` after `k`, before `η₁`, `χ` and `P`. -/
theorem eq9_eq5uU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) :
    ∀ m E, HaightOK d m E → ∀ a0 c0 : ℝ, ∀ l' : ℕ,
      lam d ≤ a0 → a0 ≤ 2 * lam d → 0 < c0 → SepOK d m E a0 c0 l' →
      ∃ k0 : ℕ, ∀ k, k0 ≤ k → l' ≤ k → ∃ c1 : ℝ, 0 < c1 ∧
        ∃ η0 : ℝ, 0 < η0 ∧ ∀ η1 : ℝ, 0 < η1 → η1 < η0 → ∃ χ0 : ℝ, 0 < χ0 ∧ ∀ χ : ℝ, 0 < χ →
          χ < χ0 → ForPU b d ⟨m, E, a0, k, 0, η1, χ⟩ (fun P cts => ∃ C : ℝ, 0 ≤ C ∧
            ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ h < (cts ν).H, ∀ v : ℤ, v ≠ 0 →
              (|v| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (0.01 : ℝ) →
              ‖∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset, ((cts ν).jw x M : ℂ) *
                  Spec.e (v * ((cts ν).q h M : ℝ) ^ 2 *
                    (((hasseDeriv 2 (derivative P)).eval (x : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ (cts ν).B)‖
                ≤ C * ((b : ℝ) ^ ν) ^ (-c1)) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨β0, hβ0, c1, hc1, Hs⟩ := eq5_scaleU b hb d hd
  obtain ⟨k1, hk1⟩ := claim_eq5_kchoice d m E (by omega) hE β0 hβ0
  obtain ⟨k2, hk2⟩ := eq4U_holds b hb d hd m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨max k1 (max k2 1), fun k hk hl => ⟨c1, hc1, ?_⟩⟩
  obtain ⟨η0, hη0, H⟩ := hk2 k (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk) hl
  refine ⟨η0, hη0, fun η1 h1 h2 => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 h1 h2
  refine ⟨χ0, hχ0, fun χ hχ hχ' => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨_, _, F⟩ := G χ hχ hχ'
  obtain ⟨_, _, ν0', hZ⟩ := F P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  obtain ⟨C, hC, ν0, Hν⟩ := Hs P rfl hlead ⟨m, E, a0, k, CP, η1, χ⟩ hE ha1 ha2
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk)
    (hk1 k (le_trans (le_max_left _ _) hk))
  refine ⟨C, hC, max ν0 (max ν0' ν1), fun ν hν => ?_⟩
  exact Hν ν (le_trans (le_max_left _ _) hν) (bands ν)
    (hbands ν (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν))
    (hZ ν (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν)).2.2

set_option maxHeartbeats 2000000 in
/-- **PROVED**: `claim_eq9_excmass` in the uniform form. -/
theorem eq9_excmassU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) :
    RegimeU d (fun pr => ∃ θ : ℝ, 0 < θ ∧ ∃ ℓ1 : ℝ, 0 < ℓ1 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ1 →
      ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ (hh : Fin (cts ν).H) (l m : ℤ), 1 ≤ |l| → |l| ≤ ((cts ν).L ℓ : ℤ) ^ 100 → m ≠ 0 →
        (|m| : ℝ) ≤ ((cts ν).Y : ℝ) ^ (0.001 : ℝ) →
        ∑ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset, ∑ u ∈ (cts ν).ubox,
          (if claim_eq9_exc (cts ν) hh M ((x : ℤ) + ∑ h : Fin (cts ν).H, (cts ν).q h M * (u h : ℤ))
              (m * l)
            then (cts ν).jw x M * ∏ h : Fin (cts ν).H, (((cts ν).R h : ℝ))⁻¹ else 0)
          ≤ C * (cts ν).Xr ^ (-θ))) := by
  have hb2 : RegimeU d (fun pr => 0 < pr.η1 ∧ pr.η1 ≤ 1 / 1000 ∧ 0 < pr.χ ∧ pr.χ ≤ 1) := by
    intro m E hE a0 c0 l' ha1 ha2 hc0 hs
    exact ⟨0, fun k _ _ => ⟨1 / 1000, by norm_num, fun η1 h1 h2 =>
      ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h2.le, h3, h4.le⟩⟩⟩⟩
  intro mm E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k1, Hk1⟩ := eq9_eq5uU b hb d hd mm E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k2, Hk2⟩ := regimeU_and hb2 (regimeU_and (eq9_transferMU b hb d hd)
    (regimeU_and (massU_holds b hb d hd) (lGrowthU_holds b hb d hd)))
    mm E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨max k1 k2, fun k hk hl => ?_⟩
  obtain ⟨c5, hc5, η5, hη5, H5⟩ := Hk1 k (le_of_max_le_left hk) hl
  obtain ⟨η6, hη6, H6⟩ := Hk2 k (le_of_max_le_right hk) hl
  refine ⟨min (min η5 η6) (c5 / 10), lt_min (lt_min hη5 hη6) (by positivity), fun η1 h1 h2 => ?_⟩
  obtain ⟨χ5, hχ5, G5⟩ := H5 η1 h1 (lt_of_lt_of_le h2 (le_trans (min_le_left _ _) (min_le_left _ _)))
  obtain ⟨χ6, hχ6, G6⟩ := H6 η1 h1
    (lt_of_lt_of_le h2 (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hηc : η1 < c5 / 10 := lt_of_lt_of_le h2 (min_le_right _ _)
  refine ⟨min χ5 χ6, lt_min hχ5 hχ6, fun χ hχ hχ' => ?_⟩
  have g5 := G5 χ hχ (lt_of_lt_of_le hχ' (min_le_left _ _))
  obtain ⟨⟨hη, hη', hχp, hχ1⟩, htr, hms, hLg⟩ := G6 χ hχ (lt_of_lt_of_le hχ' (min_le_right _ _))
  obtain ⟨ctr, hctr, htr⟩ := htr
  obtain ⟨cm, hcm, hms⟩ := hms
  obtain ⟨θY, hθY, HY0⟩ := hLg 1 one_pos
  refine ⟨min (min ctr (c5 / 2)) (θY / 4), lt_min (lt_min hctr (by positivity)) (by positivity),
    1 / 1000, by norm_num, fun ℓ hℓ hℓ' => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C5, hC5, ν5, H5'⟩ := g5 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Ctr, hCtr, νt, Ht⟩ := htr P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cm, hCm, νm, Hm⟩ := hms P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νY, HY⟩ := HY0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb (θY / 4) (by positivity) 16
  refine ⟨Ctr + 64 * (1 + Cm) + 4 * C5, by positivity,
    max (max (max νt νm) (max νY ν5)) (max n2 1), fun ν hν hh l m hl1 hl2 hm hmY => ?_⟩
  have hνt : νt ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hν
  have hνm : νm ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hν
  have hνY : νY ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hν5 : ν5 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hn2' : n2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν1 : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  set ct : Ctx := ⟨b, P, withCP ⟨mm, E, a0, k, 0, η1, χ⟩ CP, ν, bands ν⟩ with hct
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
  set kk : ℤ := m * l with hkk
  set δ : ℝ := (Gn : ℝ) ^ (-(1.9 : ℝ)) with hδdef
  set V : ℕ := ⌊(Gn : ℝ) ^ (0.05 : ℝ)⌋₊ with hV
  set θv : ℕ → ℕ → ℕ → ℝ := fun v x M => v * kk * (ct.q hh M : ℝ) ^ 2 *
    (((hasseDeriv 2 (derivative ct.P)).eval (x : ℤ) : ℤ) : ℝ) / (ct.b : ℝ) ^ ct.B with hθv
  have hjw0 : ∀ (x : ℤ) M, 0 ≤ ct.jw x M := fun x M => ct.jw_nonneg x M
  -- step 1: transfer
  have ht := Ht ν hνt (fun z M => ¬ claim_eq9_exc ct hh M z kk)
  simp only [ite_not] at ht
  -- step 2: union over v
  have hunion : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
      (if claim_eq9_exc ct hh M (x : ℤ) kk then ct.jw x M else 0) ≤
      ∑ v ∈ Finset.Icc 1 V, ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
        (if dist1 (θv v x M) ≤ δ then ct.jw x M else 0) := by
    rw [Finset.sum_comm (s := Finset.Icc 1 V)]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.sum_comm (s := Finset.Icc 1 V)]
    refine Finset.sum_le_sum fun M _ => ?_
    have hnn : ∀ v ∈ Finset.Icc 1 V, 0 ≤ (if dist1 (θv v x M) ≤ δ then ct.jw x M else 0) :=
      fun v _ => by split_ifs <;> [exact hjw0 _ _; exact le_rfl]
    split_ifs with hex
    · obtain ⟨v, hv1, hvG, hdv⟩ := hex
      have hvV : v ∈ Finset.Icc 1 V := Finset.mem_Icc.2 ⟨hv1, Nat.le_floor hvG⟩
      refine le_trans ?_ (Finset.single_le_sum hnn hvV)
      have : dist1 (θv v x M) ≤ δ := by simpa [hθv] using hdv
      rw [if_pos this]
    · exact Finset.sum_nonneg hnn
  -- the mass
  have hW : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M ≤ 1 + Cm := by
    have hm1 := (Hm ν hνm).1
    have hXc : X ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have := le_abs_self (∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M - 1)
    have : Cm * X ^ (-cm) ≤ Cm := mul_le_of_le_one_right hCm hXc
    have hm1' : |∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M - 1|
        ≤ Cm * X ^ (-cm) := hm1
    linarith
  -- size of the multipliers
  have hk : (|kk| : ℝ) ≤ X ^ (0.101 * η1) := by
    have hYa : (ct.Y : ℝ) ≤ X ^ η1 := by
      have : (ct.Y : ℝ) ≤ X ^ ct.η ct.H := by
        show ((⌊X ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ X ^ ct.η ct.H
        exact Nat.floor_le (by positivity)
      exact this.trans (hrp _ _ hηH1)
    have hm' : (|m| : ℝ) ≤ X ^ (0.001 * η1) := by
      refine hmY.trans ?_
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
    calc |(m : ℝ)| * |(l : ℝ)| ≤ X ^ (0.001 * η1) * X ^ (0.1 * η1) :=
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
      (if dist1 (θv v x M) ≤ δ then ct.jw x M else 0) ≤
      64 * (1 + Cm) * δ + 4 * (C5 * X ^ (-c5)) := by
    intro v hv
    have hv1 : 1 ≤ v := (Finset.mem_Icc.1 hv).1
    have hvV : v ≤ V := (Finset.mem_Icc.1 hv).2
    set S := Finset.range (4 * ct.Xn) ×ˢ ct.Mset with hS
    have hε : ∀ r : ℤ, r ≠ 0 → |r| ≤ H →
        ‖∑ p ∈ S, ((ct.jw p.1 p.2 : ℝ) : ℂ) * DigitSums.ErdosTuran.e (r * θv v p.1 p.2)‖ ≤
          C5 * X ^ (-c5) := by
      intro r hr hrH
      have hl0 : l ≠ 0 := by rintro rfl; simp at hl1
      have hne : r * (v : ℤ) * kk ≠ 0 :=
        mul_ne_zero (mul_ne_zero hr (by exact_mod_cast (by omega : v ≠ 0)))
          (mul_ne_zero hm hl0)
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
      have h5 := H5' ν hν5 hh hh.2 (r * (v : ℤ) * kk) hne hsz
      refine le_of_eq_of_le ?_ h5
      rw [hS, Finset.sum_product]
      refine congrArg norm (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => ?_)
      have harg : (r : ℝ) * θv v x M = ((r * (v : ℤ) * kk : ℤ) : ℝ) * (ct.q hh M : ℝ) ^ 2 *
          (((hasseDeriv 2 (derivative ct.P)).eval (x : ℤ) : ℤ) : ℝ) / (ct.b : ℝ) ^ ct.B := by
        simp only [hθv]; push_cast; ring
      rw [← H4.pac_e_eq, harg]
    have hfej := claim_eq9_fejer S (fun p => ct.jw p.1 p.2) (fun p => hjw0 _ _)
      (fun p => θv v p.1 p.2) H δ hδH (C5 * X ^ (-c5)) (by positivity) hε
    have hlhs : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
        (if dist1 (θv v x M) ≤ δ then ct.jw x M else 0) =
        ∑ p ∈ S, (if δ < dist1 (θv v p.1 p.2) then 0 else ct.jw p.1 p.2) := by
      rw [hS, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => ?_
      by_cases hd : dist1 (θv v x M) ≤ δ
      · rw [if_pos hd, if_neg (not_lt.2 hd)]
      · rw [if_neg hd, if_pos (lt_of_not_ge hd)]
    have hWS : ∑ p ∈ S, ct.jw p.1 p.2 ≤ 1 + Cm := by
      rw [hS, Finset.sum_product]; exact hW
    have hWS0 : 0 ≤ ∑ p ∈ S, ct.jw p.1 p.2 := Finset.sum_nonneg fun p _ => hjw0 _ _
    rw [hlhs]
    refine hfej.trans ?_
    have hH1 : (0 : ℝ) < (H : ℝ) + 1 := by positivity
    have : 4 * (∑ p ∈ S, ct.jw p.1 p.2) / ((H : ℝ) + 1) ≤ 64 * (1 + Cm) * δ := by
      rw [div_le_iff₀ hH1, hδinv]
      have h1 : 4 * (∑ p ∈ S, ct.jw p.1 p.2) ≤ 4 * (1 + Cm) := by linarith
      have h2 : 4 * (1 + Cm) = 64 * (1 + Cm) * ((Gn : ℝ) ^ (1.9 : ℝ))⁻¹ *
          ((Gn : ℝ) ^ (1.9 : ℝ) / 16) := by field_simp; ring
      have h3 : 64 * (1 + Cm) * ((Gn : ℝ) ^ (1.9 : ℝ))⁻¹ * ((Gn : ℝ) ^ (1.9 : ℝ) / 16) ≤
          64 * (1 + Cm) * ((Gn : ℝ) ^ (1.9 : ℝ))⁻¹ * ((H : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hHlt.le (by positivity)
      linarith
    linarith
  -- step 4: assemble
  have hsum4 : ∑ v ∈ Finset.Icc 1 V, ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
      (if dist1 (θv v x M) ≤ δ then ct.jw x M else 0) ≤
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
  have hpow : ∀ e, min (min ctr (c5 / 2)) (θY / 4) ≤ e →
      X ^ (-e) ≤ X ^ (-min (min ctr (c5 / 2)) (θY / 4)) := fun e he => hrp _ _ (by linarith)
  have a1 := mul_le_mul_of_nonneg_left (hpow ctr (le_trans (min_le_left _ _) (min_le_left _ _))) hCtr
  have a2 := mul_le_mul_of_nonneg_left (hpow (θY / 4) (min_le_right _ _))
    (by positivity : (0 : ℝ) ≤ 64 * (1 + Cm))
  have a3 := mul_le_mul_of_nonneg_left (hpow (c5 / 2) (le_trans (min_le_left _ _) (min_le_right _ _)))
    (by positivity : (0 : ℝ) ≤ 4 * C5)
  have hht : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
      (if claim_eq9_exc ct hh M ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) kk
        then ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ else 0) ≤
      (∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
        (if claim_eq9_exc ct hh M (x : ℤ) kk then ct.jw x M else 0)) + Ctr * X ^ (-ctr) := ht
  change _ ≤ (Ctr + 64 * (1 + Cm) + 4 * C5) * X ^ (-min (min ctr (c5 / 2)) (θY / 4))
  refine hht.trans ?_
  have hC : (Gn : ℝ) ^ (0.05 : ℝ) * (64 * (1 + Cm) * δ + 4 * (C5 * X ^ (-c5))) =
      64 * (1 + Cm) * ((Gn : ℝ) ^ (0.05 : ℝ) * δ) + 4 * C5 * ((Gn : ℝ) ^ (0.05 : ℝ) * X ^ (-c5)) := by
    ring
  have b1 := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 64 * (1 + Cm))
  have b2 := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 4 * C5)
  have := hunion.trans hsum4
  linarith

end

end H4.IntU

#print axioms H4.IntU.eq9_transferMU
#print axioms H4.IntU.eq9_eq5uU
#print axioms H4.IntU.eq9_excmassU
