import DigitSums.H4P.HL.UR.CubeBox.IntMCPSep
import DigitSums.H4.IntPUniformLow

/-!
# App. G, pairs (`d ≥ 3`): splitting `LowMCPP` (the `lowPU_of_parts` proof for the family)

* `PMC` facts: `ZPP_nonneg`, `jwPP_nonneg`, `lawWPP_nonneg`, `norm_FlowF`, `tmeanPP_le_one`.
* closed nodes (savings, `ℓ0`, `Kmax` and `η` before `P`): `Eq9MCPP` (G3 §7 for the pair family:
  failing samples), `BlockDelMCPP` (G3 §8: passing samples), `LawMassMCPP` (law mass `≤ 2`).
* PROVED: `lowMCPP_of_parts : Eq9MCPP → BlockDelMCPP → LawMassMCPP → LowMCPP` (`L` growth is the
  base context's, reused from `lGrowthPU_holds`; the terminal cube is `terminal_uniform`), and
  `mcPair_of_open` (five open family nodes → `MCPair`, `d ≥ 3`, savings and `η` before `P`).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCP

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC
open H4 H4.Int H4.IntP H4.IntPU

noncomputable section

theorem norm_eP (t : ℝ) : ‖e t‖ = 1 := by
  rw [e_eq_spec]; exact H4.GCSAux.norm_e' t

section facts

variable (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ)

theorem ZPP_nonneg (w : ℝ) : 0 ≤ PMC.ZPP pc w := by
  unfold PMC.ZPP
  refine tsum_nonneg fun n => ?_
  split_ifs
  · exact mul_nonneg (Finset.prod_nonneg fun τ _ => H4.ptentCoeff_nonneg _ _)
      (Finset.prod_nonneg fun τ _ => H4.ptentCoeff_nonneg _ _)
  · exact le_rfl

theorem jwPP_nonneg (x : ℤ) (M k1 k2 : ℕ) : 0 ≤ PMC.jwPP pc ρ x M k1 k2 := by
  unfold PMC.jwPP
  refine div_nonneg (div_nonneg ?_ (ZPP_nonneg pc 1)) (by positivity)
  unfold PMC.WextPP
  split_ifs
  · unfold PMC.WPP
    refine Finset.prod_nonneg fun τ _ => ?_
    have : 0 ≤ 1 * MC.sigP pc.base τ := by unfold MC.sigP Ctx.Xr; positivity
    unfold H4.ptent
    exact mul_nonneg (mul_nonneg (inv_nonneg.2 this) (le_max_left _ _))
      (mul_nonneg (inv_nonneg.2 this) (le_max_left _ _))
  · exact le_rfl

theorem lawWPP_nonneg {N : ℕ} (s : PMSched pc.H N q) (x : ℤ) (M k1 k2 : ℕ)
    (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) : 0 ≤ PMC.lawWPP pc ρ s x M k1 k2 u t t' := by
  unfold PMC.lawWPP
  refine mul_nonneg (mul_nonneg (jwPP_nonneg pc ρ x M k1 k2) ?_) ?_
  · exact Finset.prod_nonneg fun _ _ => by positivity
  · exact Finset.prod_nonneg fun i _ =>
      mul_nonneg (Ctx.dlaw_nonneg _ _ _ _ _ _) (Ctx.dlaw_nonneg _ _ _ _ _ _)

theorem norm_FlowF (γ : ℝ) (ε : (Fin q → Bool) → ℕ) (Rp : ℝ[X]) (k1 k2 : ℕ) (z : ℤ) :
    ‖PMC.FlowF pc ρ γ ε Rp k1 k2 z‖ = 1 := by
  unfold PMC.FlowF
  rw [norm_mul, norm_prod, norm_eP, one_mul]
  exact Finset.prod_eq_one fun ι _ => by rw [norm_conjPow, norm_eP]

theorem norm_famP2 (b : ℕ) (P : ℤ[X]) (γ : ℝ) (k1 k2 : ℕ) (ε : (Fin q → Bool) → ℕ) (R : ℝ[X])
    (x : ℕ) : ‖famP2 b P γ k1 k2 ρ ε R x‖ = 1 := by
  unfold famP2
  rw [norm_mul, norm_prod, norm_eP, one_mul]
  exact Finset.prod_eq_one fun ι _ => by rw [norm_conjPow, norm_eP]

theorem tmeanPP_le_one {N : ℕ} (s : PMSched pc.H N q) (γ : ℝ) (ε : (Fin q → Bool) → ℕ)
    (Rp : ℝ[X]) (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) :
    PMC.tmeanPP pc ρ s γ ε Rp x M k1 k2 u t t' ≤ 1 := by
  unfold PMC.tmeanPP
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have h : ‖∑ y ∈ Finset.range pc.base.Y, ∏ ω : Fin N → Bool, H4.cpow ω
      (PMC.FlowF pc ρ γ ε Rp k1 k2 (pc.base.zc s.toSched x M u t t' ω + (pc.base.Q : ℤ) * y))‖
      ≤ pc.base.Y := by
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ y ∈ Finset.range pc.base.Y, ‖∏ ω : Fin N → Bool, H4.cpow ω
        (PMC.FlowF pc ρ γ ε Rp k1 k2 (pc.base.zc s.toSched x M u t t' ω + (pc.base.Q : ℤ) * y))‖
        = 1 := fun y _ => by
      rw [norm_prod]
      exact Finset.prod_eq_one fun ω _ => by
        rw [H4.GCSAux.norm_cpow]; exact norm_FlowF pc ρ γ ε Rp k1 k2 _
    rw [Finset.sum_congr rfl h1]
    simp
  rcases Nat.eq_zero_or_pos pc.base.Y with h0 | hpos
  · simp [h0]
  · calc ((pc.base.Y : ℝ))⁻¹ * _ ≤ ((pc.base.Y : ℝ))⁻¹ * pc.base.Y :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)

end facts

/-! ## The three low nodes for the pair family -/

/-- failing samples (tests (9) over (path, (dilate, corner))) are rare. OPEN. -/
def Eq9MCPP (b d q : ℕ) (u : ℝ) : Prop :=
  PRegimeUP d (fun pp => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 → ∀ Nmax : ℕ,
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧ ForPPU b d u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ →
        ∀ N ≤ Nmax, ∀ s : PMSched (pcs ν K).H N q, PMC.SchedOKPP (pcs ν K) s →
          PMC.failMassPP (pcs ν K) ρ s ℓ ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-- passing samples: blocks of every corner deleted, terminal cube left. OPEN. -/
def BlockDelMCPP (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (γ : ℝ) (D q : ℕ) (u : ℝ) : Prop :=
  PRegimeUP d (fun pp => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 → ∀ Nmax : ℕ, ∃ Kmax : ℕ,
    ∀ ρc : ℝ, 0 < ρc → ρc < 1 / 10 → ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPPU b d u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ Rf : ℕ → ℕ → ℝ[X], (∀ k1 k2, (Rf k1 k2).natDegree ≤ D) →
        ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ → ∀ ε : (Fin q → Bool) → ℕ,
        ∀ N ≤ Nmax, ∀ s : PMSched (pcs ν K).H N q, PMC.SchedOKPP (pcs ν K) s →
        ∀ k1 ∈ (pcs ν K).kbox, ∀ k2 ∈ (pcs ν K).kbox, ∀ x ∈ (pcs ν K).xret,
        ∀ M ∈ (pcs ν K).base.Mset, ∀ uu ∈ (pcs ν K).base.ubox,
        ∀ t ∈ PMC.tboxPP (pcs ν K) s, ∀ t' ∈ PMC.tboxPP (pcs ν K) s,
          PMC.pass9PP (pcs ν K) ρ s ℓ x M k1 k2 uu t t' →
          ∃ K', 1 ≤ K' ∧ K' ≤ Kmax ∧
            (PMC.tmeanPP (pcs ν K) ρ s γ ε (Rf k1 k2) x M k1 k2 uu t t') ^ (2 ^ K')
              ≤ C * ((pcs ν K).L ℓ : ℝ) ^ ((K' : ℝ) * ρc) *
                  ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
                    cubeCarry b hb γ ((pcs ν K).lexp ℓ) K' (fun ω => (κ ω : ℕ))
                + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- the family sampling law has mass `≤ 2`. OPEN (port of `lawMassPU_holds` from the `S⁺` pair
mass). -/
def LawMassMCPP (b d q : ℕ) (u : ℝ) : Prop :=
  PRegimeUP d (fun pp => ∃ η : ℝ, 0 < η ∧ ForPPU b d u pp (fun P pcs => ∀ Nmax : ℕ,
    ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ →
      ∀ N ≤ Nmax, ∀ s : PMSched (pcs ν K).H N q, PMC.SchedOKPP (pcs ν K) s →
        PMC.lawMassPP (pcs ν K) ρ s ≤ 2))

set_option maxHeartbeats 2000000 in
/-- **PROVED**: `LowMCPP` from the three low nodes (the `lowPU_of_parts` proof; `η` the min of
the three). -/
theorem lowMCPP_of_parts (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D q : ℕ) (u : ℝ) (hu : 0 < u)
    (h9U : Eq9MCPP b d q u) (hbdU : BlockDelMCPP b hb d γ D q u) (hlmU : LawMassMCPP b d q u) :
    LowMCPP b d γ D q u := by
  refine pregimeUP_mono (pregimeUP_and h9U (pregimeUP_and hbdU
    (pregimeUP_and hlmU (pregimeUP_of_U (lGrowthPU_holds b hb d hd u hu))))) ?_
  rintro pp ⟨⟨ℓ0, hℓ0, H9⟩, ⟨ℓ1, hℓ1, HB⟩, ⟨ηM, hηM, hlm⟩, hLg⟩ Nmax
  have hℓpos : 0 < min ℓ0 ℓ1 / 2 := half_pos (lt_min hℓ0 hℓ1)
  have hℓ0' : min ℓ0 ℓ1 / 2 < ℓ0 := by have := min_le_left ℓ0 ℓ1; linarith
  have hℓ1' : min ℓ0 ℓ1 / 2 < ℓ1 := by have := min_le_right ℓ0 ℓ1; linarith
  set ℓ := min ℓ0 ℓ1 / 2 with hℓ
  obtain ⟨c9, hc9, η9, hη9, H9a⟩ := H9 ℓ hℓpos hℓ0' Nmax
  obtain ⟨Kmax, HB'⟩ := HB ℓ hℓpos hℓ1' Nmax
  obtain ⟨c5, hc5, C5, hC5, HT⟩ := terminal_uniform b hb γ hγ Kmax
  have hρpos : 0 < min (1 / 20) (c5 / (2 * (Kmax + 1))) := lt_min (by norm_num) (by positivity)
  have hρ1 : min (1 / 20) (c5 / (2 * (Kmax + 1))) < 1 / 10 :=
    lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set ρ := min (1 / 20 : ℝ) (c5 / (2 * (Kmax + 1))) with hρ
  obtain ⟨cB, hcB, ηB, hηB, HBa⟩ := HB' ρ hρpos hρ1
  obtain ⟨θ, hθ, HLa⟩ := hLg ℓ hℓpos
  set Nκ : ℝ := (((Kmax + 1) ^ (2 ^ Kmax) : ℕ) : ℝ) with hNκ
  have hc6 : 0 < min (θ * c5 / 2) cB := lt_min (by positivity) hcB
  set c6 := min (θ * c5 / 2) cB with hc6def
  set q : ℝ := (((2 ^ Kmax : ℕ) : ℝ))⁻¹ with hq
  have hq0 : 0 < q := by positivity
  refine ⟨min c9 (c6 * q), lt_min hc9 (mul_pos hc6 hq0), min η9 (min ηB ηM),
    lt_min hη9 (lt_min hηB hηM), ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C9, hC9, ν9, H9'⟩ := H9a P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨CB, hCB, νB, HB''⟩ := HBa P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HLa P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νM, HM⟩ := hlm P hPd hlead CP hCP ν1 bands hbands Nmax
  set E : ℝ := CB * Nκ * C5 + CB with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨C9 + 2 * E ^ q, add_nonneg hC9 (by positivity), max ν9 (max νB (max νL νM)), ?_⟩
  intro ν hν K hK Rf hRf ρo hρo ε N hN s hs
  have hρ9 : FamOKP b ν η9 ρo := famOKP_mono (by omega) (min_le_left _ _) hρo
  have hρB : FamOKP b ν ηB ρo :=
    famOKP_mono (by omega) ((min_le_right _ _).trans (min_le_left _ _)) hρo
  have hρM : FamOKP b ν ηM ρo :=
    famOKP_mono (by omega) ((min_le_right _ _).trans (min_le_right _ _)) hρo

  have hν9 : ν9 ≤ ν := le_trans (le_max_left _ _) hν
  have hνB : νB ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνL : νL ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνM : νM ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hb0 : (0 : ℝ) < b := by linarith
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  set ε' : ℝ := (E * X ^ (-c6)) ^ q with hε'
  have hε'0 : 0 ≤ ε' := by positivity
  have hLr : X ^ θ ≤ (pc.L ℓ : ℝ) := HL ν hνL K hK
  have hXθ : 0 < X ^ θ := by positivity
  have hLr1 : 1 ≤ (pc.L ℓ : ℝ) := le_trans (Real.one_le_rpow hX hθ.le) hLr
  have hLpos : 0 < (pc.L ℓ : ℝ) := by linarith
  have hLb : (pc.L ℓ : ℝ) = (b : ℝ) ^ (pc.lexp ℓ) := by
    unfold PCtx.L PCtx.lexp Ctx.L; push_cast; rfl
  have hpass : ∀ k1 ∈ pc.kbox, ∀ k2 ∈ pc.kbox, ∀ x ∈ pc.xret, ∀ M ∈ pc.base.Mset,
      ∀ uu ∈ pc.base.ubox, ∀ t ∈ PMC.tboxPP pc s, ∀ t' ∈ PMC.tboxPP pc s, PMC.pass9PP pc ρo s ℓ x M k1 k2 uu t t' →
        PMC.tmeanPP pc ρo s γ ε (Rf k1 k2) x M k1 k2 uu t t' ≤ ε' := by
    intro k1 hk1 k2 hk2 x hx M hM uu hu' t ht t' ht' hp
    obtain ⟨K', hK1, hK2, hbd'⟩ :=
      HB'' ν hνB K hK Rf hRf ρo hρB ε N hN s hs k1 hk1 k2 hk2 x hx M hM uu hu' t ht t' ht' hp
    have hsum : ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
        cubeCarry b hb γ (pc.lexp ℓ) K' (fun ω => (κ ω : ℕ))
          ≤ Nκ * (C5 * (pc.L ℓ : ℝ) ^ (-c5)) := by
      have hterm : ∀ κ : (Fin K' → Bool) → Fin (K' + 1),
          cubeCarry b hb γ (pc.lexp ℓ) K' (fun ω => (κ ω : ℕ)) ≤ C5 * (pc.L ℓ : ℝ) ^ (-c5) := by
        intro κ
        refine (HT K' hK1 hK2 (pc.lexp ℓ) _).trans (le_of_eq ?_)
        rw [hLb, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
        congr 2; ring
      refine (Finset.sum_le_card_nsmul _ _ _ fun κ _ => hterm κ).trans ?_
      rw [nsmul_eq_mul, Finset.card_univ]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [hNκ]
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      exact_mod_cast Nat.pow_le_pow_of_le (by omega) (Nat.pow_le_pow_right (by norm_num) hK2)
        |>.trans (Nat.pow_le_pow_left (by omega) _)
    have hK'ρ : (K' : ℝ) * ρ ≤ c5 / 2 := by
      have hK : (K' : ℝ) ≤ Kmax := by exact_mod_cast hK2
      have hρle : ρ ≤ c5 / (2 * (Kmax + 1)) := min_le_right _ _
      have hpos : (0 : ℝ) < 2 * (Kmax + 1) := by positivity
      have : ρ * (2 * (Kmax + 1)) ≤ c5 := by
        have := (le_div_iff₀ hpos).1 hρle; linarith
      nlinarith [hρpos.le]
    have hLρ : (pc.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) * (pc.L ℓ : ℝ) ^ (-c5) ≤ X ^ (-c6) := by
      rw [← Real.rpow_add hLpos]
      calc (pc.L ℓ : ℝ) ^ ((K' : ℝ) * ρ + -c5) ≤ (pc.L ℓ : ℝ) ^ (-(c5 / 2)) :=
            Real.rpow_le_rpow_of_exponent_le hLr1 (by linarith)
        _ ≤ (X ^ θ) ^ (-(c5 / 2)) := Real.rpow_le_rpow_of_nonpos hXθ hLr (by linarith)
        _ = X ^ (-(θ * c5 / 2)) := by rw [← Real.rpow_mul hX0.le]; congr 1; ring
        _ ≤ X ^ (-c6) := Real.rpow_le_rpow_of_exponent_le hX
            (by have := min_le_left (θ * c5 / 2) cB; linarith)
    have hX6b : X ^ (-cB) ≤ X ^ (-c6) :=
      Real.rpow_le_rpow_of_exponent_le hX (by have := min_le_right (θ * c5 / 2) cB; linarith)
    have h1 := mul_le_mul_of_nonneg_left hsum
      (show 0 ≤ CB * (pc.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) by positivity)
    have h3 := mul_le_mul_of_nonneg_left hLρ (show 0 ≤ CB * Nκ * C5 by positivity)
    have h4 := mul_le_mul_of_nonneg_left hX6b hCB
    have hEX : E * X ^ (-c6) = CB * Nκ * C5 * X ^ (-c6) + CB * X ^ (-c6) := by rw [hE]; ring
    have h2 : CB * (pc.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) * (Nκ * (C5 * (pc.L ℓ : ℝ) ^ (-c5)))
        = CB * Nκ * C5 * ((pc.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) * (pc.L ℓ : ℝ) ^ (-c5)) := by ring
    have htm : (PMC.tmeanPP pc ρo s γ ε (Rf k1 k2) x M k1 k2 uu t t') ^ (2 ^ K') ≤ E * X ^ (-c6) := by
      rw [hEX]; linarith
    have ht0 : 0 ≤ PMC.tmeanPP pc ρo s γ ε (Rf k1 k2) x M k1 k2 uu t t' := norm_nonneg _
    have ht1 := tmeanPP_le_one pc ρo s γ ε (Rf k1 k2) x M k1 k2 uu t t'
    have htm' : (PMC.tmeanPP pc ρo s γ ε (Rf k1 k2) x M k1 k2 uu t t') ^ (2 ^ Kmax) ≤ E * X ^ (-c6) :=
      (pow_le_of_le_one' ht0 ht1 (Nat.pow_le_pow_right (by norm_num) hK2)).trans htm
    have hroot := Real.pow_rpow_inv_natCast ht0 (by positivity : (2 ^ Kmax : ℕ) ≠ 0)
    rw [← hroot]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast htm') hq0.le
  have hterm : PMC.termPP pc ρo s γ ε Rf ≤ PMC.failMassPP pc ρo s ℓ + ε' * PMC.lawMassPP pc ρo s := by
    have hle : PMC.termPP pc ρo s γ ε Rf ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret,
        ∑ M ∈ pc.base.Mset, ∑ uu ∈ pc.base.ubox, ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
          ((if PMC.pass9PP pc ρo s ℓ x M k1 k2 uu t t' then 0 else PMC.lawWPP pc ρo s x M k1 k2 uu t t')
            + ε' * PMC.lawWPP pc ρo s x M k1 k2 uu t t') := by
      unfold PMC.termPP
      gcongr with k1 hk1 k2 hk2 x hx M hM uu hu' t ht t' ht'
      have hw := lawWPP_nonneg pc ρo s x M k1 k2 uu t t'
      have h1 := tmeanPP_le_one pc ρo s γ ε (Rf k1 k2) x M k1 k2 uu t t'
      split_ifs with hp
      · have := hpass k1 hk1 k2 hk2 x hx M hM uu hu' t ht t' ht' hp
        nlinarith
      · nlinarith
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hle
    unfold PMC.failMassPP PMC.lawMassPP
    exact hle
  have hfail := H9' ν hν9 K hK ρo hρ9 N hN s hs
  have hmass := HM ν hνM K hK ρo hρM N hN s hs
  have hε'eq : ε' = E ^ q * X ^ (-c6 * q) := by
    rw [hε', Real.mul_rpow hE0 (by positivity), ← Real.rpow_mul hX0.le]
  have hc : min c9 (c6 * q) ≤ c9 := min_le_left _ _
  have hc' : min c9 (c6 * q) ≤ c6 * q := min_le_right _ _
  have e9 : X ^ (-c9) ≤ X ^ (-(min c9 (c6 * q))) :=
    Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have e6 : X ^ (-c6 * q) ≤ X ^ (-(min c9 (c6 * q))) :=
    Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hEq0 : 0 ≤ E ^ q := by positivity
  have k1 := mul_le_mul_of_nonneg_left e9 hC9
  have k2 := mul_le_mul_of_nonneg_left e6 hEq0
  have k3 := mul_le_mul_of_nonneg_left hmass hε'0
  rw [hε'eq] at k3
  nlinarith

/-- **The pair skeleton, current state** (`d ≥ 3`): five open family nodes give `MCPair` with
the saving and the offset exponent before `P` (separation and the low assembly are proved). -/
theorem mcPair_of_open (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ) (u : ℝ) (hu : 0 < u)
    (hS : SamplingMCPP b d γ 0 q u) (hH : HighMCPP b d γ 0 q u) (h9 : Eq9MCPP b d q u)
    (hbd : BlockDelMCPP b hb d γ 0 q u) (hlm : LawMassMCPP b d q u) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MCPair b P γ q u c η :=
  mcPair_of_claims3 b hb d hd γ q u hu hS hH (lowMCPP_of_parts b hb d hd γ hγ 0 q u hu h9 hbd hlm)

end

end H4P.HL.UR.DC.IntMCP

#print axioms H4P.HL.UR.DC.IntMCP.ZPP_nonneg
#print axioms H4P.HL.UR.DC.IntMCP.jwPP_nonneg
#print axioms H4P.HL.UR.DC.IntMCP.lawWPP_nonneg
#print axioms H4P.HL.UR.DC.IntMCP.norm_FlowF
#print axioms H4P.HL.UR.DC.IntMCP.norm_famP2
#print axioms H4P.HL.UR.DC.IntMCP.tmeanPP_le_one
#print axioms H4P.HL.UR.DC.IntMCP.lowMCPP_of_parts
#print axioms H4P.HL.UR.DC.IntMCP.mcPair_of_open
