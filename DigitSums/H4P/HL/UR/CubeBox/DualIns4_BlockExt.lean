import DigitSums.H4P.HL.UR.CubeBox.DualIns4_Ext
import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ_Low

/-!
# DualIns4 (N6c, per sample): `ExtDualQ0` from a per-sample block deletion of the extended cube

The law-averaged extended terminal `ExtDualQ0` (DualIns4_Ext) follows, exactly as `LowMCPQ` does
(`lowMCPQ_of_parts`), from the failing-sample bound `Eq9MCPQ` (PROVED, `eq9MCPQ_holds`), the law
mass (PROVED) and a PER-SAMPLE block deletion for the extended mean `tmeanExt` on the passing
samples (`BlockDelExtQ0`, OPEN), whose terminal is INT's `cubeCarry` (closed by
`terminal_uniform`).

Here (no `sorry`):
* `tmeanExt_le_one` (`|termA| ≤ 1`, Fejér weights of total mass `1`);
* `BlockDelExtQ0` (OPEN): `BlockDelMCPQ` at `q = 0` with `tmeanPP` replaced by `tmeanExt`
  (one Fejér scale `1 ≤ J ≤ Y` per schedule);
* **`extDualQ0_of_blockExt`**: `BlockDelExtQ0 → ExtDualQ0`;
* **`deg2DualPairGe3_of_blockExt`** and the rows `ur_uniform_holds_of_blockExt`,
  `prime_tuples_holds_of_blockExt`, `dual_insert_holds_of_blockExt` from `BlockDelExtQ0All`.

`BlockDelExtQ0` is the `q = 0` block deletion (`BlockDelMCPQ`, PROVED at `q = 0` from `BCorePQU`)
for the `(N + r)`-cube whose `r` extra directions are the Fejér-averaged `y`-translates; per `σ`
those directions are glued to the zero corner (the identity-line clause of `T9` fails at
`(0, ω')`), so `BCorePQU` does not apply per `σ`; see `DualIns4_Fejer.fejer_phase_le` for the
averaging mechanism.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.DualIns4

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4P.HL.UR.DC.IntMCPQ
open H4 H4.Int H4.IntP H4.IntPU H4.IntPQ H4.IntPQU
open H4P.SpecHL (conjPow cubeWeight)
open H4P.HL.UR (fejerWeight cubeProdZ)

noncomputable section

theorem norm_termA_le (pc : PCtx) {N : ℕ} (z : (Fin N → Bool) → ℤ) (Q : ℤ) (γ : ℝ) (Rp : ℝ[X])
    (k1 k2 : ℕ) (Y : ℕ) (y : ℤ) :
    ‖termA N z Q (PMC.FlowF pc (fun _ : Fin 0 → Bool => (0 : ℤ)) γ (fun _ => 0) Rp k1 k2) Y y‖
      ≤ 1 := by
  unfold termA
  split_ifs
  · rw [norm_prod]
    exact le_of_eq (Finset.prod_eq_one fun ω _ => by
      rw [H4.GCSAux.norm_cpow, norm_FlowF])
  · simp

theorem tmeanExt_le_one (pc : PCtx) {N : ℕ} (s : PMSched pc.H N 0) (γ : ℝ) (Rp : ℝ[X])
    (r J : ℕ) (hJ : 1 ≤ J) (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) :
    tmeanExt pc s γ Rp r J x M k1 k2 u t t' ≤ 1 := by
  unfold tmeanExt
  have hin : ∀ σ : Fin r → ℤ,
      ‖((pc.base.Y : ℂ))⁻¹ * ∑ y ∈ Ico (0 : ℤ) pc.base.Y,
        cubeProdZ (termA N (fun ω => pc.base.zc s.toSched x M u t t' ω) (pc.base.Q : ℤ)
          (PMC.FlowF pc (fun _ : Fin 0 → Bool => (0 : ℤ)) γ (fun _ => 0) Rp k1 k2) pc.base.Y)
          y σ‖ ≤ 1 := by
    intro σ
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos pc.base.Y with h0 | hpos
    · simp [h0]
    · have hY : (0 : ℝ) < pc.base.Y := by exact_mod_cast hpos
      have hS : ‖∑ y ∈ Ico (0 : ℤ) pc.base.Y,
          cubeProdZ (termA N (fun ω => pc.base.zc s.toSched x M u t t' ω) (pc.base.Q : ℤ)
            (PMC.FlowF pc (fun _ : Fin 0 → Bool => (0 : ℤ)) γ (fun _ => 0) Rp k1 k2) pc.base.Y)
            y σ‖ ≤ pc.base.Y := by
        refine (norm_sum_le _ _).trans
          ((Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun y _ => ?_).trans (le_of_eq ?_))
        · unfold cubeProdZ
          rw [norm_prod]
          exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun ω _ => by
            rw [norm_conjPow]; exact norm_termA_le pc _ _ γ Rp k1 k2 _ _
        · simp
      calc ((pc.base.Y : ℝ))⁻¹ * _ ≤ ((pc.base.Y : ℝ))⁻¹ * pc.base.Y :=
            mul_le_mul_of_nonneg_left hS (by positivity)
        _ = 1 := inv_mul_cancel₀ hY.ne'
  have hmass : ∑ σ ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J),
      ∏ j : Fin r, fejerWeight J (σ j) = 1 := by
    rw [← Finset.prod_univ_sum (fun _ : Fin r => Ioo (-(J : ℤ)) J) (fun _ s => fejerWeight J s)]
    exact Finset.prod_eq_one fun j _ => fejerWeight_sum_eq_one J hJ
  calc _ ≤ ∑ σ ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J),
        (∏ j : Fin r, fejerWeight J (σ j)) * 1 :=
        Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hin σ)
          (Finset.prod_nonneg fun j _ => fejerWeight_nonneg J (σ j))
    _ = 1 := by simp only [mul_one]; exact hmass

/-- **OPEN (N6c per sample)**: block deletion for the extended mean on the passing samples,
`q = 0` (`BlockDelMCPQ` with `tmeanPP → tmeanExt`, one Fejér scale per schedule). -/
def BlockDelExtQ0 (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D r : ℕ) (u : ℝ) : Prop :=
  PRegimeQU 2 (fun pp => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 → ∀ Nmax : ℕ, ∃ Kmax : ℕ,
    ∀ ρc : ℝ, 0 < ρc → ρc < 1 / 10 → ∃ c : ℝ, 0 < c ∧
    ForPPU b 2 u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ Rf : ℕ → ℕ → ℝ[X], (∀ k1 k2, (Rf k1 k2).natDegree ≤ D) →
        ∀ N ≤ Nmax, ∀ s : PMSched (pcs ν K).H N 0, PMC.SchedOKPP (pcs ν K) s →
        ∃ J : ℕ, 1 ≤ J ∧ J ≤ (pcs ν K).base.Y ∧
        ∀ k1 ∈ (pcs ν K).kbox, ∀ k2 ∈ (pcs ν K).kbox, ∀ x ∈ (pcs ν K).xret,
        ∀ M ∈ Q2.Mset (pcs ν K), ∀ uu ∈ (pcs ν K).base.ubox,
        ∀ t ∈ PMC.tboxPP (pcs ν K) s, ∀ t' ∈ PMC.tboxPP (pcs ν K) s,
          PMCQ.pass9PPQ (pcs ν K) (fun _ : Fin 0 → Bool => (0 : ℤ)) s ℓ x M k1 k2 uu t t' →
          ∃ K', 1 ≤ K' ∧ K' ≤ Kmax ∧
            (tmeanExt (pcs ν K) s γ (Rf k1 k2) r J x M k1 k2 uu t t') ^ (2 ^ K')
              ≤ C * ((pcs ν K).L ℓ : ℝ) ^ ((K' : ℝ) * ρc) *
                  ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
                    cubeCarry b hb γ ((pcs ν K).lexp ℓ) K' (fun ω => (κ ω : ℕ))
                + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- **OPEN**: `BlockDelExtQ0` for every admissible `(b, γ, D, r ≥ 3, u > 0)`. -/
def BlockDelExtQ0All : Prop :=
  ∀ b : ℕ, ∀ hb : 2 ≤ b, ∀ γ : ℝ, (∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) → ∀ D r : ℕ, 3 ≤ r →
    ∀ u : ℝ, 0 < u → BlockDelExtQ0 b hb γ D r u

set_option maxHeartbeats 8000000 in
/-- **PROVED**: `ExtDualQ0` from `BlockDelExtQ0` (the `lowMCPQ_of_parts` proof with
`tmeanPP → tmeanExt`, `Eq9MCPQ` and the law mass PROVED). -/
theorem extDualQ0_of_blockExt (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D r : ℕ) (u : ℝ) (hu : 0 < u)
    (hbdU : BlockDelExtQ0 b hb γ D r u) : ExtDualQ0 b γ D r u := by
  have h9U : Eq9MCPQ b 0 u := eq9MCPQ_holds b hb 0 u hu
  have hlmU : LawMassMCPQ b 0 u :=
    lawMassMCPQ_of_mass b hb 0 u (massMCPQ_of_marg b 0 u (margMCPQ_holds b hb 0 u hu))
  refine pregimeQU_mono (pregimeQU_and h9U (pregimeQU_and hbdU
    (pregimeQU_and hlmU (lGrowthPQU_holds b hb 2 rfl u hu)))) ?_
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
  obtain ⟨cB, hcB, HBa⟩ := HB' ρ hρpos hρ1
  obtain ⟨θ, hθ, HLa⟩ := hLg ℓ hℓpos
  set Nκ : ℝ := (((Kmax + 1) ^ (2 ^ Kmax) : ℕ) : ℝ) with hNκ
  have hc6 : 0 < min (θ * c5 / 2) cB := lt_min (by positivity) hcB
  set c6 := min (θ * c5 / 2) cB with hc6def
  set q : ℝ := (((2 ^ Kmax : ℕ) : ℝ))⁻¹ with hq
  have hq0 : 0 < q := by positivity
  refine ⟨min c9 (c6 * q), lt_min hc9 (mul_pos hc6 hq0), ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C9, hC9, ν9, H9'⟩ := H9a P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨CB, hCB, νB, HB''⟩ := HBa P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HLa P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νM, HM⟩ := hlm P hPd hlead CP hCP ν1 bands hbands Nmax
  set E : ℝ := CB * Nκ * C5 + CB with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨C9 + 2 * E ^ q, add_nonneg hC9 (by positivity), max ν9 (max νB (max νL νM)), ?_⟩
  intro ν hν K hK Rf hRf N hN s hs
  set ρo : (Fin 0 → Bool) → ℤ := fun _ => 0 with hρo
  have hinj : Function.Injective ρo := fun ω ω' _ => Subsingleton.elim ω ω'
  have hρ9 : FamOKP b ν η9 ρo := ⟨hinj, fun ω => by simp [hρo]; positivity⟩
  have hρM : FamOKP b ν ηM ρo := ⟨hinj, fun ω => by simp [hρo]; positivity⟩
  have hν9 : ν9 ≤ ν := le_trans (le_max_left _ _) hν
  have hνB : νB ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνL : νL ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνM : νM ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  obtain ⟨J, hJ1, hJY, HJ⟩ := HB'' ν hνB K hK Rf hRf N hN s hs
  refine ⟨J, hJ1, hJY, ?_⟩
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
  have hpass : ∀ k1 ∈ pc.kbox, ∀ k2 ∈ pc.kbox, ∀ x ∈ pc.xret, ∀ M ∈ Q2.Mset pc,
      ∀ uu ∈ pc.base.ubox, ∀ t ∈ PMC.tboxPP pc s, ∀ t' ∈ PMC.tboxPP pc s,
        PMCQ.pass9PPQ pc ρo s ℓ x M k1 k2 uu t t' →
        tmeanExt pc s γ (Rf k1 k2) r J x M k1 k2 uu t t' ≤ ε' := by
    intro k1 hk1 k2 hk2 x hx M hM uu hu' t ht t' ht' hp
    obtain ⟨K', hK1, hK2, hbd'⟩ := HJ k1 hk1 k2 hk2 x hx M hM uu hu' t ht t' ht' hp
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
    have htm : (tmeanExt pc s γ (Rf k1 k2) r J x M k1 k2 uu t t') ^ (2 ^ K') ≤ E * X ^ (-c6) := by
      rw [hEX]; linarith
    have ht0 : 0 ≤ tmeanExt pc s γ (Rf k1 k2) r J x M k1 k2 uu t t' :=
      tmeanExt_nonneg pc s γ (Rf k1 k2) r J x M k1 k2 uu t t'
    have ht1 := tmeanExt_le_one pc s γ (Rf k1 k2) r J hJ1 x M k1 k2 uu t t'
    have htm' : (tmeanExt pc s γ (Rf k1 k2) r J x M k1 k2 uu t t') ^ (2 ^ Kmax) ≤ E * X ^ (-c6) :=
      (pow_le_of_le_one' ht0 ht1 (Nat.pow_le_pow_right (by norm_num) hK2)).trans htm
    have hroot := Real.pow_rpow_inv_natCast ht0 (by positivity : (2 ^ Kmax : ℕ) ≠ 0)
    rw [← hroot]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast htm') hq0.le
  have hterm : termExtQ0 pc s γ Rf r J
      ≤ PMCQ.failMassPPQ pc ρo s ℓ + ε' * PMCQ.lawMassPPQ pc ρo s := by
    have hle : termExtQ0 pc s γ Rf r J ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret,
        ∑ M ∈ Q2.Mset pc, ∑ uu ∈ pc.base.ubox, ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
          ((if PMCQ.pass9PPQ pc ρo s ℓ x M k1 k2 uu t t' then 0
              else PMCQ.lawWPPQ pc ρo s x M k1 k2 uu t t')
            + ε' * PMCQ.lawWPPQ pc ρo s x M k1 k2 uu t t') := by
      unfold termExtQ0
      gcongr with k1 hk1 k2 hk2 x hx M hM uu hu' t ht t' ht'
      have hw := PMCQ.lawWPPQ_nonneg pc ρo s x M k1 k2 uu t t'
      have h1 := tmeanExt_le_one pc s γ (Rf k1 k2) r J hJ1 x M k1 k2 uu t t'
      split_ifs with hp
      · have := hpass k1 hk1 k2 hk2 x hx M hM uu hu' t ht t' ht' hp
        nlinarith
      · nlinarith
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hle
    unfold PMCQ.failMassPPQ PMCQ.lawMassPPQ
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

/-- **PROVED**: `Deg2DualPairGe3` from the per-sample extended block deletion. -/
theorem deg2DualPairGe3_of_blockExt (h : BlockDelExtQ0All) : DualIns3.Deg2DualPairGe3 :=
  deg2DualPairGe3_of_ext fun b hb γ hγ D r hr u hu =>
    extDualQ0_of_blockExt b hb γ hγ D r u hu (h b hb γ hγ D r hr u hu)

/-- **Row 1.3 / 1.4: `thm:ur-uniform`** (frozen spec) from `BlockDelExtQ0All`. -/
theorem ur_uniform_holds_of_blockExt (h : BlockDelExtQ0All) :
    type_of% @H4P.SpecHL.ur_uniform :=
  DualIns3.ur_uniform_holds_or_reduced3 (deg2DualPairGe3_of_blockExt h)

/-- **Row 4.1: `cor:prime-tuples`** (frozen spec) from `BlockDelExtQ0All` and [KKL26]. -/
theorem prime_tuples_holds_of_blockExt (h : BlockDelExtQ0All)
    (hKKL : H4P.HL.UR.KKL26_PolyPET) : type_of% @H4P.SpecHL.prime_tuples :=
  DualIns3.prime_tuples_holds_or_reduced3 (deg2DualPairGe3_of_blockExt h) hKKL

/-- **`lem:dual-insert`** (`DualBoxInput`) from `BlockDelExtQ0All`. -/
theorem dual_insert_holds_of_blockExt (h : BlockDelExtQ0All) : DualBoxInput :=
  DualIns3.dual_insert_holds_or_reduced3 (deg2DualPairGe3_of_blockExt h)

end

end H4P.HL.UR.DC.DualIns4

#print axioms H4P.HL.UR.DC.DualIns4.tmeanExt_le_one
#print axioms H4P.HL.UR.DC.DualIns4.extDualQ0_of_blockExt
#print axioms H4P.HL.UR.DC.DualIns4.deg2DualPairGe3_of_blockExt
#print axioms H4P.HL.UR.DC.DualIns4.ur_uniform_holds_of_blockExt
#print axioms H4P.HL.UR.DC.DualIns4.prime_tuples_holds_of_blockExt
#print axioms H4P.HL.UR.DC.DualIns4.dual_insert_holds_of_blockExt
