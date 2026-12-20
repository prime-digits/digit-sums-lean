import DigitSums.H4.IntQUniformC
import DigitSums.H4.IntQC_block_deletion

/-!
# G2 for degree 2: §8 (block deletion) in uniform form

Port of the Regime-level part of `IntQC_block_deletion.lean`: each proof is the three-way merge of
the public degree-2 proof with the `d ≥ 3` uniform port in `H4.IntU` (`bKboundU_holds`, …,
`blockDelU_holds`); `ℓ0`, `Kmax`, `E0`, `θ` and the savings are chosen before `P`.  The ct-level
lemmas `H4.IntQ.block_deletion_*` are used unchanged.  Statements carry a degree variable `d`
with `d = 2`.
-/

open Finset Polynomial
open scoped Classical

namespace H4.IntQU

open H4.Int
open H4.IntQ
open H4.IntU (withCP ForPU guard_countU)

noncomputable section

def BlockDelQUd (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (γ : ℝ) (D : ℕ) : Prop :=
  RegimeQU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∃ Kmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → ∃ c : ℝ, 0 < c ∧
    ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ Rp : ℝ[X], Rp.natDegree ≤ D → ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N,
        (cts ν).SchedOK s →
        ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ C2.Mset (cts ν), ∀ u ∈ (cts ν).ubox,
        ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, C2.pass9 (cts ν) s ℓ x M u t t' →
          ∃ K', 1 ≤ K' ∧ K' ≤ Kmax ∧
            ((cts ν).tmean s γ Rp x M u t t') ^ (2 ^ K')
              ≤ C * ((cts ν).L ℓ : ℝ) ^ ((K' : ℝ) * ρ) *
                  ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
                    cubeCarry b hb γ ((cts ν).lexp ℓ) K' (fun ω => (κ ω : ℕ))
                + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- `block_deletion_Kbound`, uniform form: the endpoint bound `E0` before `P`. -/
def BKboundQUd (b d : ℕ) : Prop :=
  RegimeQU d (fun pr => ∀ ℓ : ℝ, 0 < ℓ → ∃ E0 : ℕ, ForPU b d pr (fun _ cts => ∃ ν0 : ℕ,
      ∀ ν, ν0 ≤ ν → (C2.endpts (cts ν) ℓ).card ≤ E0))

theorem bKboundQUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) : BKboundQUd b d := by
  refine regimeQU_mono (lGrowthQU_holds b hb d (by omega)) ?_
  intro pr h ℓ hℓ
  obtain ⟨θ, hθ, H0⟩ := h ℓ hℓ
  refine ⟨⌈1 / θ⌉₊ + 2, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨ν0, H⟩ := H0 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨max ν0 1, fun ν hν => ?_⟩
  have hν0 : ν0 ≤ ν := le_trans (le_max_left _ _) hν
  have hν1 : 1 ≤ ν := le_trans (le_max_right _ _) hν
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hL := H ν hν0
  beta_reduce at hL ⊢
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  -- `ℓ'' ≥ θ ν`
  have hlex : θ * ν ≤ ct.lexp ℓ := by
    have : ((b : ℝ) ^ ν) ^ θ ≤ (b : ℝ) ^ ((ct.lexp ℓ : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; simpa [Ctx.L] using hL
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)] at this
    have := (Real.rpow_le_rpow_left_iff hb1).1 this
    linarith
  have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hν1
  have hlex1 : 1 ≤ ct.lexp ℓ := by
    have : (0 : ℝ) < ct.lexp ℓ := lt_of_lt_of_le (by positivity) hlex
    exact_mod_cast this
  have hAν : ct.A ≤ ν := by
    unfold Ctx.A Aex
    apply Nat.floor_le_of_le
    nlinarith
  have hAq : ct.A / ct.lexp ℓ ≤ ⌈1 / θ⌉₊ := by
    apply Nat.div_le_of_le_mul
    have h1 : (ct.A : ℝ) ≤ ct.lexp ℓ * ⌈1 / θ⌉₊ := by
      have hA' : (ct.A : ℝ) ≤ ν := by exact_mod_cast hAν
      have hc : 1 / θ ≤ (⌈1 / θ⌉₊ : ℝ) := Nat.le_ceil _
      have : (ν : ℝ) ≤ ct.lexp ℓ * (1 / θ) := by
        rw [mul_one_div, le_div_iff₀ hθ]; linarith
      calc (ct.A : ℝ) ≤ ν := hA'
        _ ≤ ct.lexp ℓ * (1 / θ) := this
        _ ≤ ct.lexp ℓ * ⌈1 / θ⌉₊ := by gcongr
    exact_mod_cast h1
  unfold C2.endpts
  refine (Finset.card_insert_le _ _).trans ?_
  have hcard : ((Finset.range (ct.A + 1)).filter fun v =>
      (C2.v0 ct) ℓ ≤ v ∧ (ct.lexp ℓ ∣ v - (C2.v0 ct) ℓ)).card ≤ (Finset.range (ct.A / ct.lexp ℓ + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun v => (v - (C2.v0 ct) ℓ) / ct.lexp ℓ) ?_ ?_
    · intro v hv
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hv
      simp only [Finset.coe_range, Set.mem_Iio]
      have : (v - (C2.v0 ct) ℓ) / ct.lexp ℓ ≤ ct.A / ct.lexp ℓ := Nat.div_le_div_right (by omega)
      omega
    · intro v hv w hw hvw
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hv hw
      have e1 := Nat.div_mul_cancel hv.2.2
      have e2 := Nat.div_mul_cancel hw.2.2
      simp only at hvw
      rw [hvw] at e1
      omega
  rw [Finset.card_range] at hcard
  omega

/-- `block_deletion_JY`, uniform form: the saving `θ/2` before `P`. -/
def BJYQUd (b d : ℕ) : Prop :=
  RegimeQU d (fun pr => ∃ c : ℝ, 0 < c ∧ ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        1 ≤ (cts ν).J ∧ ((cts ν).J : ℝ) / (cts ν).Y ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

theorem bJYQUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) : BJYQUd b d := by
  refine regimeQU_mono (lGrowthQU_holds b hb d (by omega)) ?_
  intro pr h
  obtain ⟨θ, hθ, H0⟩ := h 1 one_pos
  refine ⟨θ / 2, by positivity, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨ν0, H⟩ := H0 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨1, zero_le_one, max ν0 1, fun ν hν => ?_⟩
  have hν0 : ν0 ≤ ν := le_trans (le_max_left _ _) hν
  have hν1 : 1 ≤ ν := le_trans (le_max_right _ _) hν
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 < X := one_lt_pow₀ hb1 (by omega)
  have hXθ : 1 < X ^ θ := Real.one_lt_rpow hX1 hθ
  have hL := H ν hν0
  beta_reduce at hL ⊢
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  have hY1 : 1 ≤ ct.Y := by
    by_contra hY
    have hY0 : ct.Y = 0 := by omega
    have : (ct.L 1 : ℝ) = 1 := by
      simp [Ctx.L, Ctx.lexp, hY0]
    rw [this] at hL
    linarith
  have hYr : (1 : ℝ) ≤ ct.Y := by exact_mod_cast hY1
  have hLY : (ct.L 1 : ℝ) ≤ ct.Y := by
    have hlog : 0 ≤ Real.logb b ct.Y := Real.logb_nonneg hb1 hYr
    unfold Ctx.L Ctx.lexp
    push_cast
    rw [← Real.rpow_natCast]
    calc (b : ℝ) ^ ((⌊1 * Real.logb (ct.b : ℝ) ct.Y⌋₊ : ℕ) : ℝ)
        ≤ (b : ℝ) ^ (Real.logb b ct.Y) := by
          refine Real.rpow_le_rpow_of_exponent_le hb1.le ?_
          rw [one_mul]; exact Nat.floor_le hlog
      _ = ct.Y := Real.rpow_logb (by linarith) hb1.ne' (by linarith)
  have hYX : X ^ θ ≤ ct.Y := hL.trans hLY
  refine ⟨Nat.sqrt_pos.2 (by omega), ?_⟩
  have hsq : ((ct.J : ℕ) : ℝ) ≤ Real.sqrt ct.Y := Real.nat_sqrt_le_real_sqrt
  have hsY : 0 < Real.sqrt ct.Y := Real.sqrt_pos.2 (by linarith)
  have hXs : X ^ (θ / 2) ≤ Real.sqrt ct.Y := by
    rw [show θ / 2 = θ * (1 / 2) by ring, Real.rpow_mul (by linarith), ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hYX
  have hXs0 : 0 < X ^ (θ / 2) := by positivity
  calc ((ct.J : ℕ) : ℝ) / ct.Y ≤ Real.sqrt ct.Y / ct.Y := by gcongr
    _ = (Real.sqrt ct.Y)⁻¹ := by
        rw [div_eq_iff (by linarith)]
        field_simp
        rw [Real.sq_sqrt (by linarith)]
    _ ≤ (X ^ (θ / 2))⁻¹ := inv_anti₀ hXs0 hXs
    _ = 1 * X ^ (-(θ / 2)) := by rw [Real.rpow_neg (by linarith), one_mul]

/-- `block_deletion_delete`, uniform form (open). -/
def BDeleteQUd (b d : ℕ) (γ : ℝ) (D : ℕ) : Prop :=
  RegimeQU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → ∃ c : ℝ, 0 < c ∧
    ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ C2.Mset (cts ν), ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, C2.pass9 (cts ν) s ℓ x M u t t' →
    ∀ τ ∈ Fintype.piFinset (block_deletion_T (cts ν) s x M u t t' ℓ ρ D),
    ∀ τ' ∈ Fintype.piFinset (block_deletion_T (cts ν) s x M u t t' ℓ ρ D),
      ‖avg (cts ν).Y (claim_block_deletion_cube _ (τ - τ')
          (claim_block_deletion_F0 (cts ν) s x M u t t' γ))‖
        ≤ ‖avg (cts ν).Y (claim_block_deletion_cube _ (τ - τ')
            (block_deletion_g (cts ν) s x M u t t' γ ℓ))‖ + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- `block_deletion_uniform`, uniform form (open). -/
def BUniformQUd (b d : ℕ) (γ : ℝ) (D : ℕ) : Prop :=
  RegimeQU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → ∃ c : ℝ, 0 < c ∧
    ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ C2.Mset (cts ν), ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, C2.pass9 (cts ν) s ℓ x M u t t' →
    ∀ τ ∈ Fintype.piFinset (block_deletion_T (cts ν) s x M u t t' ℓ ρ D),
    ∀ τ' ∈ Fintype.piFinset (block_deletion_T (cts ν) s x M u t t' ℓ ρ D),
      ‖avg (cts ν).Y (claim_block_deletion_cube _ (τ - τ')
          (block_deletion_g (cts ν) s x M u t t' γ ℓ))‖
        ≤ ‖claim_block_deletion_Phi b γ ((cts ν).lexp ℓ) _
            (block_deletion_alpha (cts ν) s x M u t t' (τ - τ'))‖
          + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- `block_deletion_density`, uniform form (open; no saving, `ℓ0` before `P`). -/
def BDensityQUd (b d : ℕ) (D : ℕ) : Prop :=
  RegimeQU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
    ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ C2.Mset (cts ν), ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, C2.pass9 (cts ν) s ℓ x M u t t' →
    ∀ n : Fin (block_deletion_K (cts ν) (N := N) ℓ D) → ZMod (b ^ (cts ν).lexp ℓ),
      claim_block_deletion_E (block_deletion_T (cts ν) s x M u t t' ℓ ρ D)
          (block_deletion_π (cts ν) s x M u t t' ℓ ρ D)
          (fun h => if claim_block_deletion_nvec b ((cts ν).lexp ℓ) _
              (block_deletion_alpha (cts ν) s x M u t t' h) = n then 1 else 0)
        ≤ C * ((cts ν).L ℓ : ℝ) ^ ((block_deletion_K (cts ν) (N := N) ℓ D : ℝ) * ρ) *
            ((b ^ (cts ν).lexp ℓ : ℕ) : ℝ)⁻¹ ^ (block_deletion_K (cts ν) (N := N) ℓ D)))

/-- `block_deletion_core`, uniform form. -/
def BCoreQUd (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (γ : ℝ) (D : ℕ) : Prop :=
  RegimeQU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∃ Kmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → ∃ c : ℝ, 0 < c ∧
    ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ Rp : ℝ[X], Rp.natDegree ≤ D → ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N,
        (cts ν).SchedOK s →
        ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ C2.Mset (cts ν), ∀ u ∈ (cts ν).ubox,
        ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, C2.pass9 (cts ν) s ℓ x M u t t' →
          ∃ K', 1 ≤ K' ∧ K' ≤ Kmax ∧
            (claim_block_deletion_tAff (cts ν) s γ Rp x M u t t') ^ (2 ^ K')
              ≤ C * ((cts ν).L ℓ : ℝ) ^ ((K' : ℝ) * ρ) *
                  ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
                    cubeCarry b hb γ ((cts ν).lexp ℓ) K' (fun ω => (κ ω : ℕ))
                + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- **PROVED** (conditional on `BDeleteQUd`, `BUniformQUd`, `BDensityQUd`): the proof of
`block_deletion_core` with `ℓ0`, `Kmax = 2^Nmax E0 + D + 2` and the saving before `P`. -/
theorem bCoreQUd_of (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (γ : ℝ) (D : ℕ)
    (hDelU : BDeleteQUd b d γ D) (hUniU : BUniformQUd b d γ D) (hDenU : BDensityQUd b d D) :
    BCoreQUd b hb d γ D := by
  refine regimeQU_mono (regimeQU_and hDelU (regimeQU_and hUniU (regimeQU_and hDenU
    (regimeQU_and (bJYQUd_holds b hb d hd) (bKboundQUd_holds b hb d hd))))) ?_
  rintro pr ⟨⟨ℓa, hℓa, HA⟩, ⟨ℓu, hℓu, HU⟩, ⟨ℓd, hℓd, HD⟩, ⟨cJ, hcJ, HJ0⟩, HK⟩
  refine ⟨min (min ℓa ℓu) ℓd, lt_min (lt_min hℓa hℓu) hℓd, fun ℓ hℓ hℓ' Nmax => ?_⟩
  have hℓa' : ℓ < ℓa := lt_of_lt_of_le hℓ' (le_trans (min_le_left _ _) (min_le_left _ _))
  have hℓu' : ℓ < ℓu := lt_of_lt_of_le hℓ' (le_trans (min_le_left _ _) (min_le_right _ _))
  have hℓd' : ℓ < ℓd := lt_of_lt_of_le hℓ' (min_le_right _ _)
  obtain ⟨E0, HK0⟩ := HK ℓ hℓ
  refine ⟨2 ^ Nmax * E0 + D + 2, fun ρ hρ hρ' => ?_⟩
  obtain ⟨ca, hca, HA0⟩ := HA ℓ hℓ hℓa' Nmax ρ hρ hρ'
  obtain ⟨cu, hcu, HU0⟩ := HU ℓ hℓ hℓu' Nmax ρ hρ hρ'
  have HD0 := HD ℓ hℓ hℓd' Nmax ρ hρ hρ'
  set Kmax := 2 ^ Nmax * E0 + D + 2 with hKmax
  set c := min cJ (min ca cu) with hc
  have hc0 : 0 < c := lt_min hcJ (lt_min hca hcu)
  refine ⟨c, hc0, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨CJ, hCJ, νJ, HJ⟩ := HJ0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νK, HK'⟩ := HK0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Ca, hCa, νa, HA'⟩ := HA0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cu, hCu, νu, HU'⟩ := HU0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cd, hCd, νd, HD'⟩ := HD0 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨Cd + (Ca + Cu + 2 ^ Kmax * (10 * CJ)), by positivity,
    max (max νJ νK) (max νa (max νu νd)), ?_⟩
  intro ν hν
  have hνJ : νJ ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνK : νK ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνa : νa ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνu : νu ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνd : νd ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  intro Rp hRp N hN s hs x hx M hM u hu t ht t' ht' hp
  obtain ⟨hJ1, hJY'⟩ := HJ ν hνJ
  have hE0 := HK' ν hνK
  set K' := block_deletion_K ct (N := N) ℓ D with hK'
  have hK1 : D + 2 ≤ K' := block_deletion_K_ge ct N ℓ D
  have hKle : K' ≤ Kmax := by
    have h1 := block_deletion_K_le ct N ℓ D
    have h2 : 2 ^ N * ((C2.endpts ct) ℓ).card ≤ 2 ^ Nmax * E0 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hN) hE0
    omega
  refine ⟨K', by omega, hKle, ?_⟩
  rw [claim_block_deletion_tAff_eq]
  set T := block_deletion_T ct s x M u t t' ℓ ρ D with hT
  set π := block_deletion_π ct s x M u t t' ℓ ρ D with hπ
  have hπ0 : ∀ i τ, 0 ≤ π i τ := block_deletion_π_nonneg ct s x M u t t' ℓ ρ D
  have hπ1 : ∀ i, ∑ τ ∈ T i, π i τ = 1 := block_deletion_π_sum ct s x M u t t' ℓ ρ D hJ1
  have hTb : ∀ i, ∀ τ ∈ T i, |τ| ≤ ct.J := fun i =>
    block_deletion_Tstep_bound ct s x M u t t' ℓ ρ _
  have hJleY : ct.J ≤ ct.Y := Nat.sqrt_le_self _
  have hY1 : 1 ≤ ct.Y := le_trans hJ1 hJleY
  set F := claim_block_deletion_F ct s x M u t t' γ Rp with hF
  set F0 := claim_block_deletion_F0 ct s x M u t t' γ with hF0
  set g := block_deletion_g ct s x M u t t' γ ℓ with hg
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  -- (vdC)
  have hvdc := claim_block_deletion_vdc ct.Y hY1 ct.J K' T π hπ0 hπ1 hTb F
    (claim_block_deletion_F_norm ct s x M u t t' γ Rp)
  -- (b) polynomial phase
  have hdeg : (claim_block_deletion_Spoly ct s x M u t t' Rp).degree < K' := by
    refine Polynomial.degree_le_natDegree.trans_lt ?_
    have := (claim_block_deletion_Spoly_deg ct s x M u t t' Rp).trans hRp
    exact_mod_cast (show (claim_block_deletion_Spoly ct s x M u t t' Rp).natDegree < K' by omega)
  have hFe : F = fun y : ℤ => Spec.e ((claim_block_deletion_Spoly ct s x M u t t' Rp).eval (y : ℝ)) * F0 y :=
    funext fun y => claim_block_deletion_F_eq ct s x M u t t' γ Rp y
  have hpoly : ∀ h, claim_block_deletion_cube K' h F = claim_block_deletion_cube K' h F0 := by
    intro h; rw [hFe]; exact claim_block_deletion_poly K' h _ hdeg F0
  have h1 : claim_block_deletion_E T π (fun h => ‖avg ct.Y (claim_block_deletion_cube K' h F)‖)
      = claim_block_deletion_E T π (fun h => ‖avg ct.Y (claim_block_deletion_cube K' h F0)‖) := by
    simp only [hpoly]
  -- (a)
  have h2 : claim_block_deletion_E T π (fun h => ‖avg ct.Y (claim_block_deletion_cube K' h F0)‖)
      ≤ claim_block_deletion_E T π (fun h => ‖avg ct.Y (claim_block_deletion_cube K' h g)‖)
        + Ca * X ^ (-ca) := by
    rw [← claim_block_deletion_E_const T π hπ1]
    exact claim_block_deletion_E_mono T π hπ0 _ _ fun τ hτ τ' hτ' =>
      HA' ν hνa N hN s hs x hx M hM u hu t ht t' ht' hp τ hτ τ' hτ'
  -- (c)
  have h3 : claim_block_deletion_E T π (fun h => ‖avg ct.Y (claim_block_deletion_cube K' h g)‖)
      ≤ claim_block_deletion_E T π (fun h => ‖claim_block_deletion_Phi b γ (ct.lexp ℓ) K'
          (block_deletion_alpha ct s x M u t t' h)‖) + Cu * X ^ (-cu) := by
    rw [← claim_block_deletion_E_const T π hπ1]
    exact claim_block_deletion_E_mono T π hπ0 _ _ fun τ hτ τ' hτ' =>
      HU' ν hνu N hN s hs x hx M hM u hu t ht t' ht' hp τ hτ τ' hτ'
  -- (d)
  have : NeZero (b ^ ct.lexp ℓ) := ⟨pow_ne_zero _ (by omega)⟩
  have h4 := claim_block_deletion_d b hb γ (ct.lexp ℓ) K' T π hπ0
    (block_deletion_alpha ct s x M u t t') (Cd * (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ρ))
    (HD' ν hνd N hN s hs x hx M hM u hu t ht t' ht' hp)
  -- errors
  have hr0 : (0 : ℝ) ≤ (ct.J : ℝ) / ct.Y := by positivity
  have hr1 : (ct.J : ℝ) / ct.Y ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hY1)]; exact_mod_cast hJleY
  have herr : 2 ^ K' * (6 * (ct.J : ℝ) / ct.Y + 4 * ((ct.J : ℝ) / ct.Y) ^ 2)
      ≤ 2 ^ Kmax * (10 * CJ) * X ^ (-cJ) := by
    have e1 : 6 * (ct.J : ℝ) / ct.Y + 4 * ((ct.J : ℝ) / ct.Y) ^ 2 ≤ 10 * ((ct.J : ℝ) / ct.Y) := by
      rw [mul_div_assoc]; nlinarith
    have e2 : (2 : ℝ) ^ K' ≤ 2 ^ Kmax := pow_le_pow_right₀ (by norm_num) hKle
    calc _ ≤ (2 : ℝ) ^ Kmax * (10 * ((ct.J : ℝ) / ct.Y)) :=
          mul_le_mul e2 e1 (by positivity) (by positivity)
      _ ≤ 2 ^ Kmax * (10 * (CJ * X ^ (-cJ))) := by gcongr
      _ = _ := by ring
  have hXc : ∀ c' : ℝ, c ≤ c' → X ^ (-c') ≤ X ^ (-c) := fun c' h =>
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hXa := hXc ca (le_trans (min_le_right _ _) (min_le_left _ _))
  have hXu := hXc cu (le_trans (min_le_right _ _) (min_le_right _ _))
  have hXJ := hXc cJ (min_le_left _ _)
  have hSig : 0 ≤ (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) * ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
      cubeCarry b hb γ (ct.lexp ℓ) K' (fun ω => (κ ω : ℕ)) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun κ _ =>
      claim_block_deletion_cubeCarry_nonneg b hb γ _ _ _)
  have hXp : 0 ≤ X ^ (-c) := by positivity
  have hCa0 : 0 ≤ Ca * X ^ (-ca) := by positivity
  have hCu0 : 0 ≤ Cu * X ^ (-cu) := by positivity
  have k1 : Ca * X ^ (-ca) ≤ Ca * X ^ (-c) := mul_le_mul_of_nonneg_left hXa hCa
  have k2 : Cu * X ^ (-cu) ≤ Cu * X ^ (-c) := mul_le_mul_of_nonneg_left hXu hCu
  have k3 : 2 ^ Kmax * (10 * CJ) * X ^ (-cJ) ≤ 2 ^ Kmax * (10 * CJ) * X ^ (-c) :=
    mul_le_mul_of_nonneg_left hXJ (by positivity)
  have k4 : Cd * ((ct.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) * ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
      cubeCarry b hb γ (ct.lexp ℓ) K' (fun ω => (κ ω : ℕ))) ≤
      (Cd + (Ca + Cu + 2 ^ Kmax * (10 * CJ))) * ((ct.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) *
        ∑ κ : (Fin K' → Bool) → Fin (K' + 1), cubeCarry b hb γ (ct.lexp ℓ) K' (fun ω => (κ ω : ℕ))) :=
    mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ Ca + Cu + 2 ^ Kmax * (10 * CJ) by positivity]) hSig
  have k5 : (Ca + Cu + 2 ^ Kmax * (10 * CJ)) * X ^ (-c) ≤
      (Cd + (Ca + Cu + 2 ^ Kmax * (10 * CJ))) * X ^ (-c) :=
    mul_le_mul_of_nonneg_right (by linarith) hXp
  rw [h1] at hvdc
  calc ‖avg ct.Y F‖ ^ (2 ^ K')
      ≤ Cd * (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) * ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
          cubeCarry b hb γ (ct.lexp ℓ) K' (fun ω => (κ ω : ℕ))
        + Ca * X ^ (-ca) + Cu * X ^ (-cu) + 2 ^ Kmax * (10 * CJ) * X ^ (-cJ) := by linarith
    _ ≤ _ := by nlinarith

/-- **PROVED** (from `BCoreQUd`): `BlockDelU` (the proof of `claim_block_deletion`). -/
theorem blockDelQUd_of_core (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (γ : ℝ) (D : ℕ)
    (hC : BCoreQUd b hb d γ D) : BlockDelQUd b hb d γ D := by
  refine regimeQU_mono hC ?_
  intro pr h
  obtain ⟨ℓ0, hℓ0, H⟩ := h
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨Kmax, H2⟩ := H ℓ hℓ hℓ' Nmax
  refine ⟨Kmax, fun ρ hρ hρ' => ?_⟩
  obtain ⟨c, hc, H3⟩ := H2 ρ hρ hρ'
  refine ⟨c, hc, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν0, H4⟩ := H3 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨C, hC, ν0, fun ν hν Rp hRp N hN s hs x hx M hM u hu t ht t' ht' hp => ?_⟩
  rw [claim_block_deletion_tmean _ hb]
  exact H4 ν hν Rp hRp N hN s hs x hx M hM u hu t ht t' ht' hp

/-- `block_deletion_LY`, uniform form: `θ` before `P`. -/
def BLYQUd (b d : ℕ) : Prop :=
  RegimeQU d (fun pr => ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 → ∃ θ : ℝ, 0 < θ ∧ ForPU b d pr (fun _ cts =>
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ((b : ℝ) ^ ν) ^ θ ≤ ((cts ν).L ℓ : ℝ) ∧
        ((b : ℝ) ^ ν) ^ θ ≤ ((cts ν).Y : ℝ) ∧ ((cts ν).L ℓ : ℝ) ≤ (cts ν).Y ∧ 1 ≤ (cts ν).lexp ℓ))

theorem bLYQUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) : BLYQUd b d := by
  refine regimeQU_mono (lGrowthQU_holds b hb d (by omega)) ?_
  intro pr h ℓ hℓ hℓ1
  obtain ⟨θ1, hθ1, G1⟩ := h ℓ hℓ
  obtain ⟨θ2, hθ2, G2⟩ := h 1 one_pos
  refine ⟨min θ1 θ2, lt_min hθ1 hθ2, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨ν2, H1⟩ := G1 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨ν3, H2⟩ := G2 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨max (max ν2 ν3) 1, fun ν hν => ?_⟩
  have hν2 : ν2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hν3 : ν3 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hν1 : 1 ≤ ν := le_trans (le_max_right _ _) hν
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 < X := one_lt_pow₀ hb1 (by omega)
  have hL1 := H1 ν hν2
  have hL2 := H2 ν hν3
  beta_reduce at hL1 hL2 ⊢
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  have hXθ1 : 1 < X ^ θ2 := Real.one_lt_rpow hX1 hθ2
  have hY1 : 1 ≤ ct.Y := by
    by_contra hY
    have hY0 : ct.Y = 0 := by omega
    have : (ct.L 1 : ℝ) = 1 := by simp [Ctx.L, Ctx.lexp, hY0]
    rw [this] at hL2; linarith
  have hYr : (1 : ℝ) ≤ ct.Y := by exact_mod_cast hY1
  have hlog : 0 ≤ Real.logb b ct.Y := Real.logb_nonneg hb1 hYr
  have hLle : ∀ ℓ' : ℝ, 0 ≤ ℓ' → ℓ' ≤ 1 → (ct.L ℓ' : ℝ) ≤ ct.Y := by
    intro ℓ' h0 h1
    unfold Ctx.L Ctx.lexp
    push_cast
    rw [← Real.rpow_natCast]
    calc (b : ℝ) ^ ((⌊ℓ' * Real.logb (ct.b : ℝ) ct.Y⌋₊ : ℕ) : ℝ)
        ≤ (b : ℝ) ^ (Real.logb b ct.Y) := by
          refine Real.rpow_le_rpow_of_exponent_le hb1.le ?_
          refine (Nat.floor_le (by positivity)).trans ?_
          show ℓ' * Real.logb b ct.Y ≤ Real.logb b ct.Y
          nlinarith
      _ = ct.Y := Real.rpow_logb (by linarith) hb1.ne' (by linarith)
  have hθX : ∀ θ, min θ1 θ2 ≤ θ → X ^ min θ1 θ2 ≤ X ^ θ := fun θ h =>
    Real.rpow_le_rpow_of_exponent_le hX1.le h
  refine ⟨(hθX θ1 (min_le_left _ _)).trans hL1, (hθX θ2 (min_le_right _ _)).trans
    (hL2.trans (hLle 1 zero_le_one le_rfl)), hLle ℓ hℓ.le hℓ1, ?_⟩
  by_contra h0
  have h00 : ct.lexp ℓ = 0 := by omega
  have : (ct.L ℓ : ℝ) = 1 := by simp [Ctx.L, h00]
  rw [this] at hL1
  have := Real.one_lt_rpow hX1 hθ1
  linarith

/-- `block_deletion_scales`, uniform form (no constants). -/
def BScalesQUd (b d : ℕ) : Prop :=
  RegimeQU d (fun pr => ForPU b d pr (fun _ cts => ∀ ℓ : ℝ, 0 < ℓ → ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ((⌈(0.01 : ℝ) * Real.logb (cts ν).b (cts ν).Y⌉₊ : ℕ) : ℝ) < 0.01 * ν + 1 ∧
      ((cts ν).lexp ℓ : ℝ) ≤ ℓ * ν ∧ (0.03 : ℝ) * ν - 1 < C2.B (cts ν) ∧ C2.B (cts ν) ≤ (cts ν).A))

theorem bScalesQUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) : BScalesQUd b d := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 hη1 hη1' => ⟨1, one_pos, fun χ hχ hχ' => ?_⟩⟩⟩
  intro P hPd hlead CP hCP ν1 bands hbands ℓ hℓ
  dsimp (config := { zeta := false }) only [withCP] at hbands ⊢
  refine ⟨1, fun ν hν => ?_⟩
  beta_reduce
  set ct : Ctx := ⟨b, P, ⟨m, E, a0, k, CP, η1, χ⟩, ν, bands ν⟩ with hct
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hηH : ct.η ct.H ≤ 1 := by
    show χ ^ (2 * ct.H) * η1 ≤ 1
    have : χ ^ (2 * ct.H) ≤ 1 := pow_le_one₀ hχ.le hχ'.le
    nlinarith
  have hYX : (ct.Y : ℝ) ≤ X := by
    show ((⌊X ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ X
    have h0 : 0 ≤ ct.η ct.H := by show 0 ≤ χ ^ (2 * ct.H) * η1; positivity
    calc ((⌊X ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ X ^ ct.η ct.H := Nat.floor_le (by positivity)
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 hηH
      _ = X := Real.rpow_one X
  have hlog : Real.logb b ct.Y ≤ ν := by
    rcases Nat.eq_zero_or_pos ct.Y with h0 | h0
    · rw [h0]; simp
    · have hYp : (0 : ℝ) < ct.Y := by exact_mod_cast h0
      calc Real.logb b ct.Y ≤ Real.logb b X := Real.logb_le_logb_of_le hb1 hYp hYX
        _ = ν := by rw [hX, Real.logb_pow, Real.logb_self_eq_one hb1, mul_one]
  have hlog0 : 0 ≤ Real.logb b ct.Y := by
    rcases Nat.eq_zero_or_pos ct.Y with h0 | h0
    · rw [h0]; simp
    · exact Real.logb_nonneg hb1 (by exact_mod_cast h0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 0.01 * Real.logb ct.b ct.Y by
      show (0 : ℝ) ≤ 0.01 * Real.logb b ct.Y; positivity)
    have h2 : (0.01 : ℝ) * Real.logb ct.b ct.Y ≤ 0.01 * ν := by
      show (0.01 : ℝ) * Real.logb b ct.Y ≤ 0.01 * ν; linarith
    linarith
  · show ((⌊ℓ * Real.logb b ct.Y⌋₊ : ℕ) : ℝ) ≤ ℓ * ν
    exact (Nat.floor_le (by positivity)).trans (by nlinarith)
  · have h1 : (0.03 : ℝ) * ν - 1 < ⌊(0.03 : ℝ) * ν⌋₊ := Nat.sub_one_lt_floor _
    have hB5 : ⌊(0.03 : ℝ) * ν⌋₊ ≤ (C2.B ct) := le_rfl
    have : ((⌊(0.03 : ℝ) * ν⌋₊ : ℕ) : ℝ) ≤ (C2.B ct) := by exact_mod_cast hB5
    linarith
  · show BexQ ν ≤ Aex ν
    unfold BexQ Aex
    exact Nat.floor_le_floor (by nlinarith)

/-- `block_deletion_Bmem`, uniform form (no constants). -/
def BBmemQUd (b d : ℕ) : Prop :=
  RegimeQU d (fun pr => ForPU b d pr (fun _ cts => ∀ ℓ : ℝ, 0 < ℓ → ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      C2.v0 (cts ν) ℓ ≤ (cts ν).A ∧ C2.B (cts ν) ∈ C2.endpts (cts ν) ℓ))

theorem bBmemQUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) : BBmemQUd b d := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 hη1 hη1' => ⟨1, one_pos, fun χ hχ hχ' => ?_⟩⟩⟩
  intro P hPd hlead CP hCP ν1 bands hbands ℓ hℓ
  dsimp (config := { zeta := false }) only [withCP] at hbands ⊢
  refine ⟨100, fun ν hν => ?_⟩
  beta_reduce
  set ct : Ctx := ⟨b, P, ⟨m, E, a0, k, CP, η1, χ⟩, ν, bands ν⟩ with hct
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hνr : (100 : ℝ) ≤ ν := by exact_mod_cast hν
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  -- `Y ≤ X`
  have hηH : ct.η ct.H ≤ 1 := by
    show χ ^ (2 * ct.H) * η1 ≤ 1
    have : χ ^ (2 * ct.H) ≤ 1 := pow_le_one₀ hχ.le hχ'.le
    nlinarith
  have hYX : (ct.Y : ℝ) ≤ X := by
    show ((⌊X ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ X
    have h0 : 0 ≤ ct.η ct.H := by show 0 ≤ χ ^ (2 * ct.H) * η1; positivity
    calc ((⌊X ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ X ^ ct.η ct.H := Nat.floor_le (by positivity)
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 hηH
      _ = X := Real.rpow_one X
  have hlog : Real.logb b ct.Y ≤ ν := by
    rcases Nat.eq_zero_or_pos ct.Y with h0 | h0
    · rw [h0]; simp
    · have hYp : (0 : ℝ) < ct.Y := by exact_mod_cast h0
      calc Real.logb b ct.Y ≤ Real.logb b X := Real.logb_le_logb_of_le hb1 hYp hYX
        _ = ν := by rw [hX, Real.logb_pow, Real.logb_self_eq_one hb1, mul_one]
  set c : ℕ := ⌈(0.01 : ℝ) * Real.logb ct.b ct.Y⌉₊ with hc
  have hlog0 : 0 ≤ (0.01 : ℝ) * Real.logb ct.b ct.Y := by
    rcases Nat.eq_zero_or_pos ct.Y with h0 | h0
    · show 0 ≤ (0.01 : ℝ) * Real.logb b ct.Y; rw [h0]; simp
    · have : (1 : ℝ) ≤ ct.Y := by exact_mod_cast h0
      exact mul_nonneg (by norm_num) (Real.logb_nonneg hb1 this)
  have hcr : (c : ℝ) < 0.01 * ν + 1 := by
    have := Nat.ceil_lt_add_one hlog0
    have h2 : (0.01 : ℝ) * Real.logb ct.b ct.Y ≤ 0.01 * ν := by
      show (0.01 : ℝ) * Real.logb b ct.Y ≤ 0.01 * ν; linarith
    rw [hc]; linarith
  -- `c ≤ B ≤ A`
  have hB5 : ⌊(0.03 : ℝ) * ν⌋₊ ≤ (C2.B ct) := le_rfl
  have hcB : c ≤ (C2.B ct) := by
    have h1 : (0.03 : ℝ) * ν - 1 < ⌊(0.03 : ℝ) * ν⌋₊ := Nat.sub_one_lt_floor _
    have h2 : (c : ℝ) < ⌊(0.03 : ℝ) * ν⌋₊ := by linarith
    have h3 : c < ⌊(0.03 : ℝ) * ν⌋₊ := by exact_mod_cast h2
    omega
  have hBA : (C2.B ct) ≤ ct.A := by
    show BexQ ν ≤ Aex ν
    unfold BexQ Aex
    exact Nat.floor_le_floor (by nlinarith)
  -- the residue
  set L' : ℕ := ct.lexp ℓ with hL'
  set r : ℤ := (((C2.B ct) : ℤ) - c) % (L' : ℤ) with hr
  set q : ℤ := (((C2.B ct) : ℤ) - c) / (L' : ℤ) with hq
  have hrq : r + L' * q = ((C2.B ct) : ℤ) - c := Int.emod_add_mul_ediv _ _
  have hBc : (0 : ℤ) ≤ ((C2.B ct) : ℤ) - c := by omega
  have hq0 : 0 ≤ q := Int.ediv_nonneg hBc (by positivity)
  have hr0 : 0 ≤ r := by
    rcases Nat.eq_zero_or_pos L' with h0 | h0
    · rw [hr, h0]; simp; omega
    · exact Int.emod_nonneg _ (by exact_mod_cast h0.ne')
  have hLq : (0 : ℤ) ≤ L' * q := by positivity
  have hv0 : (C2.v0 ct) ℓ = c + r.toNat := rfl
  have hrn : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
  have hv0B : (C2.v0 ct) ℓ ≤ (C2.B ct) := by rw [hv0]; omega
  have hdvd : L' ∣ (C2.B ct) - (C2.v0 ct) ℓ := by
    have : (((C2.B ct) - (C2.v0 ct) ℓ : ℕ) : ℤ) = (L' : ℤ) * q := by
      rw [Nat.cast_sub hv0B, hv0]; push_cast; rw [hrn]; linarith
    have h2 : (L' : ℤ) ∣ (((C2.B ct) - (C2.v0 ct) ℓ : ℕ) : ℤ) := ⟨q, this⟩
    exact_mod_cast h2
  refine ⟨le_trans hv0B hBA, ?_⟩
  unfold C2.endpts
  refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hv0B, hdvd⟩)

/-- `block_deletion_uniform`, uniform form: **PROVED** (`ℓ0 = 1/100`, saving `θ/4` from `LY`). -/
theorem bUniformQUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) : BUniformQUd b d γ D := by
  refine regimeQU_mono (regimeQU_and (bLYQUd_holds b hb d hd)
    (regimeQU_and (bScalesQUd_holds b hb d hd) (bKboundQUd_holds b hb d hd))) ?_
  rintro pr ⟨hLY, hSc, hK⟩
  refine ⟨1 / 100, by norm_num, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨θ, hθ, HL0⟩ := hLY ℓ hℓ (by linarith)
  obtain ⟨E0, HK0⟩ := hK ℓ hℓ
  set Kmax := 2 ^ Nmax * E0 + D + 2 with hKmax
  refine ⟨θ / 4, by positivity, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νS, HS⟩ := hSc P hPd hlead CP hCP ν1 bands hbands ℓ hℓ
  obtain ⟨νK, HK⟩ := HK0 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨2 ^ (Kmax + 1) * 14, by positivity, max (max νL νS) (max νK 200), ?_⟩
  intro ν hν N hN s hs x hx M hM u hu t ht t' ht' hp τ hτ τ' hτ'
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνS : νS ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνK : νK ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν200 : 200 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  obtain ⟨hLX, hYX, -, hl1⟩ := HL ν hνL
  obtain ⟨hc, hlν, hB5, hBA⟩ := HS ν hνS
  have hE0 := HK ν hνK
  have hνr : (200 : ℝ) ≤ ν := by exact_mod_cast hν200
  have hcB : ⌈(0.01 : ℝ) * Real.logb (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y⌉₊ + (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ < (C2.B (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx)) := by
    have h1 : ((⌈(0.01 : ℝ) * Real.logb (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y⌉₊ + (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ : ℕ) : ℝ) < (C2.B (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx)) := by
      push_cast
      have : ℓ * ν ≤ ν / 100 := by nlinarith
      linarith
    exact_mod_cast h1
  obtain ⟨hlB, hprevB, hBE, -, -⟩ := block_deletion_prev_B (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) ℓ hl1 hcB hBA
  have hu := block_deletion_uniform_ct (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) hb s x M u t t' γ ℓ θ hθ hℓ (by linarith) hLX hYX
    hlB hBA hprevB hBE hp _ (τ - τ')
  refine hu.trans (add_le_add le_rfl ?_)
  have hKle : block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D ≤ Kmax := by
    have := block_deletion_K_le (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) N ℓ D
    have h4 : 2 ^ N * ((C2.endpts (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx)) ℓ).card ≤ 2 ^ Nmax * E0 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hN) hE0
    omega
  have h2 : (2 : ℝ) ^ (block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D + 1) ≤ 2 ^ (Kmax + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : (0 : ℝ) ≤ ((b : ℝ) ^ ν) ^ (-(θ / 4)) := by positivity
  calc (2 : ℝ) ^ (block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D + 1) * 14 * (((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).ν) ^ (-(θ / 4))
      ≤ 2 ^ (Kmax + 1) * 14 * ((b : ℝ) ^ ν) ^ (-(θ / 4)) := by
        apply mul_le_mul_of_nonneg_right _ h3
        linarith

/-- `block_deletion_guard_arc`, uniform form. -/
def BGuardArcQUd (b d : ℕ) (D : ℕ) : Prop :=
  RegimeQU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → ∃ c : ℝ, 0 < c ∧
    ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ C2.Mset (cts ν), ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, C2.pass9 (cts ν) s ℓ x M u t t' →
    ∀ p ∈ block_deletion_del (cts ν) (N := N) ℓ, p.2 ≠ C2.v0 (cts ν) ℓ → ∀ σ : ℤ,
      ((((Finset.range (cts ν).Y).filter (fun y : ℕ =>
          dist1 (((claim_block_deletion_m (cts ν) s x M u t t' p.1
              + claim_block_deletion_a (cts ν) s x M u t t' p.1 * ((y : ℤ) + σ) : ℤ) : ℝ)
            / ((cts ν).b : ℝ) ^ block_deletion_prev (cts ν) ℓ p.2)
          ≤ ((cts ν).L ℓ : ℝ) ^ (-1 - ρ) / 5 * ((cts ν).b : ℝ) ^ p.2
            / ((cts ν).b : ℝ) ^ block_deletion_prev (cts ν) ℓ p.2)).card : ℕ) : ℝ)
        ≤ C * ((b : ℝ) ^ ν) ^ (-c) * (cts ν).Y))

set_option maxHeartbeats 2000000 in
theorem bGuardArcQUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (D : ℕ) : BGuardArcQUd b d D := by
  refine regimeQU_mono (regimeQU_and (bLYQUd_holds b hb d hd) (bBmemQUd_holds b hb d hd)) ?_
  rintro pr ⟨hLY, hBm⟩
  refine ⟨1, one_pos, fun ℓ hℓ hℓ1 Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨θ, hθ, HL0⟩ := hLY ℓ hℓ hℓ1.le
  refine ⟨min (θ * ρ) (θ / 2), lt_min (by positivity) (by positivity), ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νB, HB⟩ := hBm P hPd hlead CP hCP ν1 bands hbands ℓ hℓ
  refine ⟨410, by norm_num, max νL νB, ?_⟩
  intro ν hν N hN s hs x hx M hM u hu t ht t' ht' hp p hpdel hpv0 σ
  obtain ⟨hLX, hYX, hLY', hl1⟩ := HL ν (le_trans (le_max_left _ _) hν)
  have hv0A := (HB ν (le_trans (le_max_right _ _) hν)).1
  exact block_deletion_guard_arc_ct (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) hb s x M u t t' ℓ ρ θ hρ hθ
    hLX hYX hLY' hl1 hv0A hp p hpdel hpv0 σ

/-- `block_deletion_guard`, uniform form. -/
def BGuardQUd (b d : ℕ) (γ : ℝ) (D : ℕ) : Prop :=
  RegimeQU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → ∃ c : ℝ, 0 < c ∧
    ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ C2.Mset (cts ν), ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, C2.pass9 (cts ν) s ℓ x M u t t' →
    ∀ τ ∈ Fintype.piFinset (block_deletion_T (cts ν) s x M u t t' ℓ ρ D),
    ∀ τ' ∈ Fintype.piFinset (block_deletion_T (cts ν) s x M u t t' ℓ ρ D),
      ((((Finset.range (cts ν).Y).filter (fun y : ℕ =>
          ∃ p ∈ block_deletion_del (cts ν) (N := N) ℓ,
          ∃ j, (block_deletion_steps (cts ν) (N := N) ℓ D).get j = some p ∧
          ∃ S : Fin (block_deletion_K (cts ν) (N := N) ℓ D) → Bool, S j = false ∧
            block_deletion_phi (cts ν) s x M u t t' γ ℓ p
                ((y : ℤ) + (∑ i, if S i then (τ - τ') i else 0) + (τ - τ') j) ≠
              block_deletion_phi (cts ν) s x M u t t' γ ℓ p
                ((y : ℤ) + ∑ i, if S i then (τ - τ') i else 0))).card : ℕ) : ℝ)
        ≤ C * ((b : ℝ) ^ ν) ^ (-c) * (cts ν).Y))

set_option maxHeartbeats 2000000 in
theorem bGuardQUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (γ : ℝ) (D : ℕ) :
    BGuardQUd b d γ D := by
  refine regimeQU_mono (regimeQU_and (bGuardArcQUd_holds b hb d hd D) (bKboundQUd_holds b hb d hd)) ?_
  rintro pr ⟨⟨ℓ0, hℓ0, HA⟩, hK⟩
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨c, hc, HA0⟩ := HA ℓ hℓ hℓ' Nmax ρ hρ hρ'
  obtain ⟨E0, HK0⟩ := hK ℓ hℓ
  set Kmax := 2 ^ Nmax * E0 + D + 2 with hKmax
  refine ⟨c, hc, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν0, HA'⟩ := HA0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νK, HK'⟩ := HK0 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨((2 ^ Nmax * E0 * 2 ^ Kmax : ℕ) : ℝ) * C, by positivity, max ν0 νK, ?_⟩
  intro ν hν N hN s hs x hx M hM u hu t ht t' ht' hp τ hτ τ' hτ'
  have harc := HA' ν (le_trans (le_max_left _ _) hν) N hN s hs x hx M hM u hu t ht t' ht' hp
  have hE0 := HK' ν (le_trans (le_max_right _ _) hν)
  have hbct : 2 ≤ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b := hb
  set η : ℝ := ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℝ) ^ (-1 - ρ) / 5 with hη
  set I := ((block_deletion_del (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ).filter (fun p => p.2 ≠ (C2.v0 (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx)) ℓ)) ×ˢ
    (Finset.univ : Finset (Fin (block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D) → Bool)) with hI
  set Arc : ((Fin N → Bool) × ℕ) × (Fin (block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D) → Bool) → Finset ℕ := fun q =>
    (Finset.range (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y).filter (fun y : ℕ =>
      dist1 (((claim_block_deletion_m (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' q.1.1
          + claim_block_deletion_a (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' q.1.1
            * ((y : ℤ) + ∑ i, if q.2 i then (τ - τ') i else 0) : ℤ) : ℝ)
        / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ block_deletion_prev (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) ℓ q.1.2)
      ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℝ) ^ (-1 - ρ) / 5 * ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ q.1.2
        / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ block_deletion_prev (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) ℓ q.1.2) with hArc
  have hArcC : ∀ q ∈ I, ((Arc q).card : ℝ) ≤ C * ((b : ℝ) ^ ν) ^ (-c) * (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y := by
    intro q hq
    obtain ⟨hq1, -⟩ := Finset.mem_product.1 hq
    obtain ⟨hpdel, hpv0⟩ := Finset.mem_filter.1 hq1
    exact harc q.1 hpdel hpv0 _
  have hcardI : (I.card : ℝ) ≤ ((2 ^ Nmax * E0 * 2 ^ Kmax : ℕ) : ℝ) := by
    have h1 : I.card ≤ (block_deletion_del (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ).card * 2 ^ (block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D) := by
      rw [hI, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
    have h2 : (block_deletion_del (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ).card ≤ 2 ^ Nmax * E0 := by
      unfold block_deletion_del
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hN) hE0
    have h3 : (block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D) ≤ Kmax := by
      have := block_deletion_K_le (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) N ℓ D
      have h4 : 2 ^ N * ((C2.endpts (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx)) ℓ).card ≤ 2 ^ Nmax * E0 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hN) hE0
      omega
    have h5 : 2 ^ (block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D) ≤ 2 ^ Kmax := Nat.pow_le_pow_right (by norm_num) h3
    exact_mod_cast h1.trans (Nat.mul_le_mul h2 h5)
  have hsub : ((Finset.range (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y).filter (fun y : ℕ =>
      ∃ p ∈ block_deletion_del (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ,
      ∃ j, (block_deletion_steps (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D).get j = some p ∧
      ∃ S : Fin (block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D) → Bool, S j = false ∧
        block_deletion_phi (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' γ ℓ p
            ((y : ℤ) + (∑ i, if S i then (τ - τ') i else 0) + (τ - τ') j) ≠
          block_deletion_phi (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' γ ℓ p
            ((y : ℤ) + ∑ i, if S i then (τ - τ') i else 0))) ⊆ I.biUnion Arc := by
    intro y hy
    obtain ⟨hyY, p, hpdel, j, hj, S, hSj, hne⟩ := Finset.mem_filter.1 hy
    have hpE : p.2 ∈ (C2.endpts (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx)) ℓ := (Finset.mem_product.1 (Finset.mem_filter.1 hpdel).1).2
    have hpv : p.2 ≤ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).A := block_deletion_endpts_le (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) ℓ _ hpE
    have hτj : τ j ∈ block_deletion_T (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D j := Fintype.mem_piFinset.1 hτ j
    have hτ'j : τ' j ∈ block_deletion_T (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D j := Fintype.mem_piFinset.1 hτ' j
    have hTj : block_deletion_T (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D j =
        block_deletion_Tstep (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ (some p) := by
      unfold block_deletion_T; rw [hj]
    rw [hTj] at hτj hτ'j
    simp only [block_deletion_Tstep] at hτj hτ'j
    by_cases h0 : p.2 = (C2.v0 (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx)) ℓ
    · exfalso
      rw [if_pos h0] at hτj hτ'j
      obtain ⟨n, hn, hnτ⟩ := Finset.mem_image.1 hτj
      obtain ⟨n', hn', hnτ'⟩ := Finset.mem_image.1 hτ'j
      have hd1 := (Finset.mem_filter.1 hn).2
      have hd2 := (Finset.mem_filter.1 hn').2
      apply hne
      refine block_deletion_phi_shift0 (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) hbct s x M u t t' γ ℓ p hpv _ _ ?_
      change _ ∣ τ j - τ' j
      rw [← hnτ, ← hnτ', h0]
      exact dvd_sub (by exact_mod_cast hd1) (by exact_mod_cast hd2)
    · rw [if_neg h0] at hτj hτ'j
      obtain ⟨n, hn, hnτ⟩ := Finset.mem_image.1 hτj
      obtain ⟨n', hn', hnτ'⟩ := Finset.mem_image.1 hτ'j
      have hd1 := (Finset.mem_filter.1 hn).2
      have hd2 := (Finset.mem_filter.1 hn').2
      refine Finset.mem_biUnion.2 ⟨(p, S), Finset.mem_product.2
        ⟨Finset.mem_filter.2 ⟨hpdel, h0⟩, Finset.mem_univ _⟩, ?_⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Finset.mem_range.1 hyY), ?_⟩
      by_contra hfar
      push_neg at hfar
      apply hne
      refine block_deletion_phi_shift (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) hbct s x M u t t' γ ℓ p hpv _ _ η ?_ hfar
      change dist1 (_ * (((τ j - τ' j : ℤ)) : ℝ) / _) ≤ _
      have e : (claim_block_deletion_a (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' p.1 : ℝ) * (((τ j - τ' j : ℤ)) : ℝ)
          / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ p.2 = (claim_block_deletion_a (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' p.1 : ℝ) * (n : ℝ)
            / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ p.2 - (claim_block_deletion_a (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' p.1 : ℝ) * (n' : ℝ)
            / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ p.2 := by
        rw [← hnτ, ← hnτ']; push_cast; ring
      rw [e]
      refine (claim_block_deletion_dist1_sub _ _).trans ?_
      rw [hη]; linarith
  have hfin := Finset.card_le_card hsub
  have hbu := Finset.card_biUnion_le (s := I) (t := Arc)
  have hsum : (∑ q ∈ I, ((Arc q).card : ℝ)) ≤ I.card * (C * ((b : ℝ) ^ ν) ^ (-c) * (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hArcC
  have hX0 : 0 ≤ C * ((b : ℝ) ^ ν) ^ (-c) * (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y := by positivity
  calc _ ≤ ((I.biUnion Arc).card : ℝ) := by exact_mod_cast hfin
    _ ≤ ∑ q ∈ I, ((Arc q).card : ℝ) := by exact_mod_cast hbu
    _ ≤ I.card * (C * ((b : ℝ) ^ ν) ^ (-c) * (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y) := hsum
    _ ≤ ((2 ^ Nmax * E0 * 2 ^ Kmax : ℕ) : ℝ) * (C * ((b : ℝ) ^ ν) ^ (-c) * (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y) :=
        mul_le_mul_of_nonneg_right hcardI hX0
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
theorem bDeleteQUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (γ : ℝ) (D : ℕ) :
    BDeleteQUd b d γ D := by
  refine regimeQU_mono (regimeQU_and (bGuardQUd_holds b hb d hd γ D) (bBmemQUd_holds b hb d hd)) ?_
  rintro pr ⟨⟨ℓ0, hℓ0, HG⟩, hBm⟩
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨c, hc, HG0⟩ := HG ℓ hℓ hℓ' Nmax ρ hρ hρ'
  refine ⟨c, hc, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν0, HG'⟩ := HG0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νB, HB'⟩ := hBm P hPd hlead CP hCP ν1 bands hbands ℓ hℓ
  refine ⟨2 * C, by positivity, max ν0 νB, ?_⟩
  intro ν hν N hN s hs x hx M hM u hu t ht t' ht' hp τ hτ τ' hτ'
  have hbad := HG' ν (le_trans (le_max_left _ _) hν) N hN s hs x hx M hM u hu t ht t' ht' hp
    τ hτ τ' hτ'
  have hBmem := (HB' ν (le_trans (le_max_right _ _) hν)).2
  have hbct : 2 ≤ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b := hb
  have hφn : ∀ p z, ‖block_deletion_phi (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' γ ℓ p z‖ = 1 :=
    fun p z => by simp only [block_deletion_phi, GCSAux.norm_cpow, H4.norm_e]
  have hsplit := block_deletion_F0_eq (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) hbct s x M u t t' γ ℓ
  have hF0n : ∀ z, ‖claim_block_deletion_F0 (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' γ z‖ ≤ 1 :=
    fun z => by rw [hsplit, norm_prod]; exact le_of_eq (Finset.prod_eq_one fun p _ => hφn p z)
  have hgn : ∀ z, ‖block_deletion_g (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' γ ℓ z‖ ≤ 1 :=
    fun z => le_of_eq (hφn _ z)
  have key := claim_block_deletion_avg_close _ _ _
    (claim_block_deletion_cube_norm _ (τ - τ') _ hF0n) (claim_block_deletion_cube_norm _ (τ - τ') _ hgn)
    _ ?_ _ hbad (by positivity)
  · linarith
  intro y hyY hy
  have hfilt : ((Finset.univ : Finset (Fin N → Bool)) ×ˢ (C2.endpts (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx)) ℓ).filter
      (fun p => p.1 = (fun _ => false) ∧ p.2 = (C2.B (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx)))
        = {((fun _ => false), (C2.B (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx)))} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨_, h1, h2⟩; exact Prod.ext h1 h2
    · rintro rfl; exact ⟨hBmem, rfl, rfl⟩
  rw [show claim_block_deletion_F0 (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' γ = fun z => _ from
    funext hsplit, claim_block_deletion_cube_prod, ← Finset.prod_filter_mul_prod_filter_not _
    (fun p => p.1 = (fun _ => false) ∧ p.2 = (C2.B (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx))), hfilt,
    Finset.prod_singleton]
  have hone : ∀ p ∈ ((Finset.univ : Finset (Fin N → Bool)) ×ˢ (C2.endpts (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx)) ℓ).filter
      (fun p => ¬ (p.1 = (fun _ => false) ∧ p.2 = (C2.B (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx)))),
      claim_block_deletion_cube _ (τ - τ')
        (block_deletion_phi (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' γ ℓ p) y = 1 := by
    intro p hpdel
    have hpdel' : p ∈ block_deletion_del (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ := by
      unfold block_deletion_del; convert hpdel
    have hmem : some p ∈ block_deletion_steps (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D := by
      unfold block_deletion_steps
      exact List.mem_append_left _ (List.mem_map.2 ⟨p, Finset.mem_toList.2 hpdel', rfl⟩)
    obtain ⟨j, hj⟩ := List.mem_iff_get.1 hmem
    refine claim_block_deletion_cube_cancel _ (τ - τ') _ (hφn p) j y fun S hS => ?_
    by_contra hne
    exact hy (Finset.mem_filter.2 ⟨Finset.mem_range.2 hyY, p, hpdel', j, hj, S, hS, hne⟩)
  rw [Finset.prod_eq_one hone, mul_one]
  rfl

def BStructQUd (b d : ℕ) : Prop :=
  RegimeQU d (fun pr => ForPU b d pr (fun _ cts => ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 / 100 → ∃ ν0 : ℕ,
      ∀ ν, ν0 ≤ ν → 1 ≤ (cts ν).lexp ℓ ∧ C2.v0 (cts ν) ℓ ≤ C2.B (cts ν) ∧
        (cts ν).lexp ℓ ∣ C2.B (cts ν) - C2.v0 (cts ν) ℓ ∧ C2.B (cts ν) + (cts ν).lexp ℓ ≤ (cts ν).A))

set_option maxHeartbeats 2000000 in
theorem bStructQUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) : BStructQUd b d := by
  refine regimeQU_mono (regimeQU_and (bLYQUd_holds b hb d hd) (bScalesQUd_holds b hb d hd)) ?_
  rintro pr ⟨hLY, hSc⟩
  intro P hPd hlead CP hCP ν1 bands hbands ℓ hℓ hℓs
  obtain ⟨θ, hθ, HL0⟩ := hLY ℓ hℓ (by linarith)
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νS, HS⟩ := hSc P hPd hlead CP hCP ν1 bands hbands ℓ hℓ
  refine ⟨max (max νL νS) 300, fun ν hν => ?_⟩
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνS : νS ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hν200 : 300 ≤ ν := le_trans (le_max_right _ _) hν
  obtain ⟨-, -, -, hl1⟩ := HL ν hνL
  obtain ⟨hc, hlν, hB5, hBA⟩ := HS ν hνS
  have hνr : (300 : ℝ) ≤ ν := by exact_mod_cast hν200
  have hcB : ⌈(0.01 : ℝ) * Real.logb (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y⌉₊ + (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ < (C2.B (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx)) := by
    have h1 : ((⌈(0.01 : ℝ) * Real.logb (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y⌉₊ + (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ : ℕ) : ℝ) < (C2.B (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx)) := by
      push_cast
      have : ℓ * ν ≤ ν / 100 := by nlinarith
      linarith
    exact_mod_cast h1
  obtain ⟨-, -, -, hv0B, hdvd⟩ := block_deletion_prev_B (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) ℓ hl1 hcB hBA
  refine ⟨hl1, hv0B, hdvd, ?_⟩
  -- `B ≤ ν/2`, `A > .9ν - 1`
  have hBh : ((C2.B (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx)) : ℝ) ≤ 0.5 * ν := by
    show ((BexQ ν : ℕ) : ℝ) ≤ 0.5 * ν
    unfold BexQ
    exact (Nat.floor_le (by positivity)).trans (by nlinarith)
  have hAl : 0.9 * (ν : ℝ) - 1 < (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).A := by
    show 0.9 * (ν : ℝ) - 1 < ((Aex ν : ℕ) : ℝ)
    unfold Aex; exact Nat.sub_one_lt_floor _
  have : (((C2.B (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx)) + (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ : ℕ) : ℝ) ≤ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).A := by
    push_cast
    have : ℓ * ν ≤ ν / 100 := by nlinarith
    linarith
  exact_mod_cast this

def BBasicQUd (b d : ℕ) : Prop :=
  RegimeQU d (fun pr => ForPU b d pr (fun _ cts => ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 → ∃ ν0 : ℕ,
      ∀ ν, ν0 ≤ ν → 3 ≤ (cts ν).L ℓ ∧ 1 ≤ (cts ν).Y))

set_option maxHeartbeats 2000000 in
theorem bBasicQUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) : BBasicQUd b d := by
  refine regimeQU_mono (bLYQUd_holds b hb d hd) ?_
  rintro pr hLY
  intro P hPd hlead CP hCP ν1 bands hbands ℓ hℓ hℓ1
  obtain ⟨θ, hθ, HL0⟩ := hLY ℓ hℓ hℓ1
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ θ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hθ).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  obtain ⟨ν4, H4⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop 3)
  refine ⟨max νL ν4, fun ν hν => ?_⟩
  obtain ⟨hLX, hYX, -, -⟩ := HL ν (le_trans (le_max_left _ _) hν)
  have h3 := H4 ν (le_trans (le_max_right _ _) hν)
  have hL : (3 : ℝ) ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℝ) := le_trans h3 hLX
  have hY : (1 : ℝ) ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) := by linarith [le_trans h3 hYX]
  exact ⟨by exact_mod_cast hL, by exact_mod_cast hY⟩

def BErrQUd (b d : ℕ) : Prop :=
  RegimeQU d (fun pr => ForPU b d pr (fun _ cts => ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 / 100 → ∃ ν0 : ℕ,
      ∀ ν, ν0 ≤ ν → ∀ ρ : ℝ, 8 / ((cts ν).Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        ((cts ν).L ℓ : ℝ) ^ ρ * (((cts ν).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν).J) / ((cts ν).L ℓ : ℝ)))

set_option maxHeartbeats 2000000 in
theorem bErrQUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) : BErrQUd b d := by
  refine regimeQU_mono (bLYQUd_holds b hb d hd) ?_
  rintro pr hLY
  intro P hPd hlead CP hCP ν1 bands hbands ℓ hℓ hℓs
  obtain ⟨θ, hθ, HL0⟩ := hLY ℓ hℓ (by linarith)
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ θ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hθ).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  obtain ⟨ν4, H4⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop ((2 : ℝ) ^ 64))
  refine ⟨max νL ν4, fun ν hν ρ => ?_⟩
  obtain ⟨hLX, hYX, -, -⟩ := HL ν (le_trans (le_max_left _ _) hν)
  have hY : (2 : ℝ) ^ 64 ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) := le_trans (H4 ν (le_trans (le_max_right _ _) hν)) hYX
  have hY1 : (1 : ℝ) ≤ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y := le_trans (by norm_num) hY
  have hY0 : (0 : ℝ) < (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y := by linarith
  have hL1 : (1 : ℝ) ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (show 0 < b by omega)
  have hb1' : (1 : ℝ) < ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) := hb1
  have hLYl : ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℝ) ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) ^ (1 / 100 : ℝ) := by
    have hlog : 0 ≤ Real.logb (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y := Real.logb_nonneg hb1' hY1
    have h1 : ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℝ) ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) ^ ℓ := by
      unfold Ctx.L Ctx.lexp; push_cast
      rw [← Real.rpow_natCast]
      calc ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ ((⌊ℓ * Real.logb ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y⌋₊ : ℕ) : ℝ)
          ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ (ℓ * Real.logb (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y) :=
            Real.rpow_le_rpow_of_exponent_le hb1'.le (Nat.floor_le (by positivity))
        _ = ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) ^ ℓ := by
            rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) hb1'.ne' hY0]
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hY1 hℓs)
  exact claim_block_deletion_err_ct (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) ρ ℓ hY hL1 hLYl

def BCardQUd (b d : ℕ) (D : ℕ) : Prop :=
  RegimeQU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → ForPU b d pr (fun _ cts =>
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ C2.Mset (cts ν), ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, C2.pass9 (cts ν) s ℓ x M u t t' →
    ∀ i : Fin (block_deletion_K (cts ν) (N := N) ℓ D), ∀ p : (Fin N → Bool) × ℕ,
      (block_deletion_steps (cts ν) (N := N) ℓ D).get i = some p → p.2 ≠ C2.v0 (cts ν) ℓ →
      ((cts ν).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν).J ≤ (block_deletion_T (cts ν) s x M u t t' ℓ ρ D i).card))

set_option maxHeartbeats 2000000 in
theorem bCardQUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (D : ℕ) : BCardQUd b d D := by
  refine regimeQU_mono (bLYQUd_holds b hb d hd) ?_
  rintro pr hLY
  refine ⟨1 / 100, by norm_num, fun ℓ hℓ hℓs Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨θ, hθ, HL0⟩ := hLY ℓ hℓ (by linarith)
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ θ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hθ).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  obtain ⟨ν4, H4⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop ((2 : ℝ) ^ 160))
  refine ⟨max νL ν4, fun ν hν N hN s hs x hx M hM u hu t ht' t' ht'' hp i p hcase hv0 => ?_⟩
  obtain ⟨hLX, hYX, -, -⟩ := HL ν (le_trans (le_max_left _ _) hν)
  have h4 := H4 ν (le_trans (le_max_right _ _) hν)
  have hY : (2 : ℝ) ^ 160 ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) := le_trans h4 hYX
  have hL3 : (3 : ℝ) ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℝ) := le_trans (le_trans (by norm_num) h4) hLX
  have hY1 : (1 : ℝ) ≤ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y := le_trans (by norm_num) hY
  have hY0 : (0 : ℝ) < (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y := by linarith
  have hb1' : (1 : ℝ) < ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) := hb1
  have hLYl : ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℝ) ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) ^ (1 / 100 : ℝ) := by
    have hlog : 0 ≤ Real.logb (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y := Real.logb_nonneg hb1' hY1
    have h1 : ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℝ) ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) ^ ℓ := by
      unfold Ctx.L Ctx.lexp; push_cast
      rw [← Real.rpow_natCast]
      calc ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ ((⌊ℓ * Real.logb ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y⌋₊ : ℕ) : ℝ)
          ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ (ℓ * Real.logb (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y) :=
            Real.rpow_le_rpow_of_exponent_le hb1'.le (Nat.floor_le (by positivity))
        _ = ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) ^ ℓ := by
            rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) hb1'.ne' hY0]
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hY1 hℓs.le)
  -- `v` is an endpoint
  have hmem : some p ∈ block_deletion_steps (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D := List.mem_iff_get.2 ⟨i, hcase⟩
  have hpdel : p ∈ block_deletion_del (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ := by
    unfold block_deletion_steps at hmem
    rcases List.mem_append.1 hmem with h | h
    · obtain ⟨q, hq, hqp⟩ := List.mem_map.1 h
      rw [Option.some_inj] at hqp; rw [← hqp]; exact Finset.mem_toList.1 hq
    · exact absurd (List.eq_of_mem_replicate h) (by simp)
  have hvE : p.2 ∈ (C2.endpts (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx)) ℓ := (Finset.mem_product.1 (Finset.mem_filter.1 hpdel).1).2
  have hLc1 : (1 : ℤ) ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℤ) ^ 100 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_pow _ _ (show 0 < b by omega))
  refine block_deletion_card_ct (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D hρ hρ' hY hL3 hLYl i p hcase hv0 ?_
  intro h h1 h2
  have h9 := (hp 1 (h : ℤ) (by norm_num) (by simpa using hLc1) (by simp; omega)
    (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h2) p.2 hvE p.1).1
  rw [Int.cast_natCast] at h9
  rw [← mul_div_assoc]; exact h9

def BLowerQUd (b d : ℕ) (D : ℕ) : Prop :=
  RegimeQU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → ForPU b d pr (fun _ cts =>
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ C2.Mset (cts ν), ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, C2.pass9 (cts ν) s ℓ x M u t t' →
    ∀ i : Fin (block_deletion_K (cts ν) (N := N) ℓ D), ∀ p : (Fin N → Bool) × ℕ,
      (block_deletion_steps (cts ν) (N := N) ℓ D).get i = some p → p.2 ≠ C2.v0 (cts ν) ℓ →
      ((cts ν).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν).J ≤ (block_deletion_T (cts ν) s x M u t t' ℓ ρ D i).card ∧
      8 / ((cts ν).Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        ((cts ν).L ℓ : ℝ) ^ ρ * (((cts ν).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν).J) / ((cts ν).L ℓ : ℝ)))

set_option maxHeartbeats 2000000 in
theorem bLowerQUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (D : ℕ) : BLowerQUd b d D := by
  refine regimeQU_mono (regimeQU_and (bCardQUd_holds b hb d hd D)
    (bErrQUd_holds b hb d hd)) ?_
  rintro pr ⟨⟨ℓ0, hℓ0, HS⟩, hE⟩
  refine ⟨min ℓ0 (1 / 100), lt_min hℓ0 (by norm_num), fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨ν0, HS'⟩ := HS ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_left _ _)) Nmax ρ hρ hρ' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨ν2, HE⟩ := hE P hPd hlead CP hCP ν1 bands hbands ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_right _ _)).le
  refine ⟨max ν0 ν2, fun ν hν N hN s hs x hx M hM u hu t ht t' ht' hp i p hcase hv0 => ?_⟩
  exact ⟨HS' ν (le_trans (le_max_left _ _) hν) N hN s hs x hx M hM u hu t ht t' ht' hp i p hcase hv0,
    HE ν (le_trans (le_max_right _ _) hν) ρ⟩

def BSizesQUd (b d : ℕ) (D : ℕ) : Prop :=
  RegimeQU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → ForPU b d pr (fun _ cts =>
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ C2.Mset (cts ν), ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, C2.pass9 (cts ν) s ℓ x M u t t' →
    ∀ i : Fin (block_deletion_K (cts ν) (N := N) ℓ D), ∀ p : (Fin N → Bool) × ℕ,
      (block_deletion_steps (cts ν) (N := N) ℓ D).get i = some p → p.2 ≠ C2.v0 (cts ν) ℓ →
      3 ≤ (cts ν).L ℓ ∧ 1 ≤ (cts ν).Y ∧
      ((cts ν).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν).J ≤ (block_deletion_T (cts ν) s x M u t t' ℓ ρ D i).card ∧
      8 / ((cts ν).Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        ((cts ν).L ℓ : ℝ) ^ ρ * (((cts ν).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν).J) / ((cts ν).L ℓ : ℝ)))

set_option maxHeartbeats 2000000 in
theorem bSizesQUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (D : ℕ) : BSizesQUd b d D := by
  refine regimeQU_mono (regimeQU_and (bLowerQUd_holds b hb d hd D)
    (bBasicQUd_holds b hb d hd)) ?_
  rintro pr ⟨⟨ℓ0, hℓ0, HS⟩, hB⟩
  refine ⟨min ℓ0 1, lt_min hℓ0 one_pos, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨ν0, HS'⟩ := HS ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_left _ _)) Nmax ρ hρ hρ' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨ν2, HB⟩ := hB P hPd hlead CP hCP ν1 bands hbands ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_right _ _)).le
  refine ⟨max ν0 ν2, fun ν hν N hN s hs x hx M hM u hu t ht t' ht' hp i p hcase hv0 => ?_⟩
  obtain ⟨h1, h2⟩ := HS' ν (le_trans (le_max_left _ _) hν) N hN s hs x hx M hM u hu t ht t' ht'
    hp i p hcase hv0
  obtain ⟨h3, h4⟩ := HB ν (le_trans (le_max_right _ _) hν)
  exact ⟨h3, h4, h1, h2⟩

def BInputsQUd (b d : ℕ) (D : ℕ) : Prop :=
  RegimeQU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → ForPU b d pr (fun _ cts =>
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ C2.Mset (cts ν), ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, C2.pass9 (cts ν) s ℓ x M u t t' →
    ∀ i : Fin (block_deletion_K (cts ν) (N := N) ℓ D), ∀ p : (Fin N → Bool) × ℕ,
      (block_deletion_steps (cts ν) (N := N) ℓ D).get i = some p → p.2 ≠ C2.v0 (cts ν) ℓ →
      3 ≤ (cts ν).L ℓ ∧ 1 ≤ (cts ν).Y ∧
      ((cts ν).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν).J ≤ (block_deletion_T (cts ν) s x M u t t' ℓ ρ D i).card ∧
      8 / ((cts ν).Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        ((cts ν).L ℓ : ℝ) ^ ρ * (((cts ν).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν).J) / ((cts ν).L ℓ : ℝ) ∧
      ∃ Ex : Finset (ℤ × ℤ), (1 + Ex.card : ℝ) ≤ 7 * ((cts ν).L ℓ : ℝ) ^ ρ ∧
        ∀ h₁ h₂ : ℤ, |h₁| ≤ (⌊1 / (6 * (((cts ν).L ℓ : ℝ) ^ (-1 - ρ) / 10))⌋₊ : ℤ) →
          |h₂| ≤ (⌊1 / (3 * (1 / ((cts ν).L ℓ : ℝ)))⌋₊ : ℤ) → (h₁, h₂) ≠ (0, 0) → (h₁, h₂) ∉ Ex →
          ((cts ν).Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
            dist1 (h₁ * ((claim_block_deletion_a (cts ν) s x M u t t' p.1 : ℝ) / ((cts ν).b : ℝ) ^ p.2)
              + h₂ * ((claim_block_deletion_a (cts ν) s x M u t t' (fun _ => false) : ℝ)
                / ((cts ν).b : ℝ) ^ C2.B (cts ν)))))

set_option maxHeartbeats 2000000 in
theorem bInputsQUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (D : ℕ) : BInputsQUd b d D := by
  refine regimeQU_mono (regimeQU_and (bSizesQUd_holds b hb d hd D)
    (bStructQUd_holds b hb d hd)) ?_
  rintro pr ⟨⟨ℓ0, hℓ0, HS⟩, hT⟩
  refine ⟨min ℓ0 (1 / 100), lt_min hℓ0 (by norm_num), fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨ν0, HS'⟩ := HS ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_left _ _)) Nmax ρ hρ hρ' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨ν2, HT⟩ := hT P hPd hlead CP hCP ν1 bands hbands ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_right _ _)).le
  refine ⟨max ν0 ν2, fun ν hν N hN s hs x hx M hM u hu t ht t' ht' hp i p hcase hv0 => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := HS' ν (le_trans (le_max_left _ _) hν) N hN s hs x hx M hM u hu t ht t' ht'
    hp i p hcase hv0
  obtain ⟨h5, h6, h7, h8⟩ := HT ν (le_trans (le_max_right _ _) hν)
  exact ⟨h1, h2, h3, h4, block_deletion_restricted_tests_ct _ hb s x M u t t' ℓ ρ D hρ hρ' h5 h6 h7 h8
    hp i p hcase hv0⟩

def BCountQUd (b d : ℕ) (D : ℕ) : Prop :=
  RegimeQU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → ForPU b d pr (fun _ cts =>
      ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ C2.Mset (cts ν), ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, C2.pass9 (cts ν) s ℓ x M u t t' →
    ∀ i : Fin (block_deletion_K (cts ν) (N := N) ℓ D), ∀ p : (Fin N → Bool) × ℕ,
      (block_deletion_steps (cts ν) (N := N) ℓ D).get i = some p → p.2 ≠ C2.v0 (cts ν) ℓ →
      ∀ c : ℝ,
      ((((block_deletion_T (cts ν) s x M u t t' ℓ ρ D i).filter (fun a : ℤ =>
          Int.fract ((claim_block_deletion_a (cts ν) s x M u t t' (fun _ => false) : ℝ) * (a : ℝ)
            / ((cts ν).b : ℝ) ^ C2.B (cts ν) - c) < 1 / ((b ^ (cts ν).lexp ℓ : ℕ) : ℝ))).card : ℕ) : ℝ)
        ≤ C * ((cts ν).L ℓ : ℝ) ^ ρ / ((cts ν).L ℓ : ℝ) *
            (block_deletion_T (cts ν) s x M u t t' ℓ ρ D i).card))

set_option maxHeartbeats 2000000 in
theorem bCountQUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (D : ℕ) : BCountQUd b d D := by
  refine regimeQU_mono (bInputsQUd_holds b hb d hd D) ?_
  rintro pr ⟨ℓ0, hℓ0, HI⟩
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨ν0, HI'⟩ := HI ℓ hℓ hℓ' Nmax ρ hρ hρ' P hPd hlead CP hCP ν1 bands hbands
  refine ⟨2017, by norm_num, ν0, fun ν hν N hN s hs x hx M hM u hu t ht t' ht' hp i p hcase hv0 c => ?_⟩
  obtain ⟨hL3, hY1, hTlow, hasy, Ex, hEx, htest⟩ := HI' ν hν N hN s hs x hx M hM u hu t ht t' ht' hp i p hcase hv0
  set Lr : ℝ := ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℝ) with hLr
  have hL3r : (3 : ℝ) ≤ Lr := by rw [hLr]; exact_mod_cast hL3
  have hL0 : (0 : ℝ) < Lr := by linarith
  set ε : ℝ := Lr ^ (-1 - ρ) / 10 with hε
  have hε0 : 0 < ε := by positivity
  have hLm : Lr ^ (-1 - ρ) ≤ 1 / 3 := by
    have h1 : Lr ^ (-1 - ρ) ≤ Lr ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_neg_one] at h1
    have : Lr⁻¹ ≤ 1 / 3 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hL3r
    linarith
  have hε6 : ε ≤ 1 / 6 := by rw [hε]; linarith
  have hw0 : 0 < 1 / Lr := by positivity
  have hw3 : 1 / Lr ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hL3r
  have hδ : (0 : ℝ) < ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have : (0 : ℝ) < ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) := by exact_mod_cast hY1
    positivity
  have hf := claim_block_deletion_fejer2 (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J
    ((claim_block_deletion_a (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' p.1 : ℝ) / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ p.2)
    ((claim_block_deletion_a (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' (fun _ => false) : ℝ) / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ (C2.B (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx)))
    c ε (1 / Lr) _ hε0 hε6 hw0 hw3 hδ Ex htest
  -- the draw set
  have hTi : block_deletion_T (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i =
      ((Finset.range (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J).filter (fun τ : ℕ =>
        dist1 ((claim_block_deletion_a (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' p.1 : ℝ) * τ / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ p.2)
          ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℝ) ^ (-1 - ρ) / 10)).image (fun τ : ℕ => (τ : ℤ)) := by
    unfold block_deletion_T; rw [hcase]
    simp only [block_deletion_Tstep, if_neg hv0]
  have hinj : Function.Injective (fun τ : ℕ => (τ : ℤ)) := Nat.cast_injective
  have hcount : (((block_deletion_T (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i).filter (fun a : ℤ =>
        Int.fract ((claim_block_deletion_a (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' (fun _ => false) : ℝ) * (a : ℝ)
          / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ (C2.B (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx)) - c) < 1 / ((b ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ : ℕ) : ℝ))).card : ℝ)
      ≤ (((Finset.range (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J).filter (fun a : ℕ =>
        dist1 ((a : ℝ) * ((claim_block_deletion_a (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' p.1 : ℝ) / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ p.2)) ≤ ε ∧
        Int.fract ((a : ℝ) * ((claim_block_deletion_a (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' (fun _ => false) : ℝ)
          / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ (C2.B (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx))) - c) < 1 / Lr)).card : ℝ) := by
    rw [hTi, Finset.filter_image, Finset.card_image_of_injective _ hinj]
    have : ∀ a ∈ Finset.range (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J, True := fun _ _ => trivial
    exact_mod_cast Finset.card_le_card (fun a ha => by
      simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := ha
      refine ⟨h1, (le_of_eq (by congr 1; push_cast; ring)).trans h2,
        lt_of_eq_of_lt (by congr 1; push_cast; ring) h3⟩)
  refine hcount.trans (hf.trans ?_)
  -- arithmetic
  have hH1 : 1 / (6 * ε) ≤ (⌊1 / (6 * ε)⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hH2 : Lr / 3 ≤ (⌊1 / (3 * (1 / Lr))⌋₊ : ℝ) + 1 := by
    have h1 := (Nat.lt_floor_add_one (1 / (3 * (1 / Lr)))).le
    have e : 1 / (3 * (1 / Lr)) = Lr / 3 := by field_simp
    calc Lr / 3 = 1 / (3 * (1 / Lr)) := e.symm
      _ ≤ _ := h1
  have hprod : 1 / (6 * ε) * (Lr / 3) ≤ ((⌊1 / (6 * ε)⌋₊ : ℝ) + 1) * ((⌊1 / (3 * (1 / Lr))⌋₊ : ℝ) + 1) :=
    mul_le_mul hH1 hH2 (by positivity) (by positivity)
  have hJ0 : (0 : ℝ) ≤ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J := by positivity
  have hEx0 : (0 : ℝ) ≤ 1 + Ex.card := by positivity
  have hmain : 16 * ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J : ℝ) * (1 + Ex.card) /
      (((⌊1 / (6 * ε)⌋₊ : ℝ) + 1) * ((⌊1 / (3 * (1 / Lr))⌋₊ : ℝ) + 1))
      ≤ 2016 * Lr ^ ρ * (ε * (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J) / Lr := by
    calc _ ≤ 16 * ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J : ℝ) * (1 + Ex.card) / (1 / (6 * ε) * (Lr / 3)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hprod
      _ = 288 * (ε * (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J) * (1 + Ex.card) / Lr := by field_simp; ring
      _ ≤ 288 * (ε * (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J) * (7 * Lr ^ ρ) / Lr := by
          apply div_le_div_of_nonneg_right _ hL0.le
          exact mul_le_mul_of_nonneg_left hEx (by positivity)
      _ = 2016 * Lr ^ ρ * (ε * (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J) / Lr := by ring
  have hT : ε * (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J ≤ ((block_deletion_T (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i).card : ℝ) := hTlow
  have hfac : 0 ≤ Lr ^ ρ / Lr := by positivity
  calc _ ≤ 2016 * Lr ^ ρ * (ε * (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J) / Lr + Lr ^ ρ * (ε * (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J) / Lr := add_le_add hmain hasy
    _ = 2017 * (Lr ^ ρ / Lr) * (ε * (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J) := by ring
    _ ≤ 2017 * (Lr ^ ρ / Lr) * ((block_deletion_T (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i).card : ℝ) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
    _ = _ := by ring

def BStepDrawnQUd (b d : ℕ) (D : ℕ) : Prop :=
  RegimeQU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → ForPU b d pr (fun _ cts =>
      ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ C2.Mset (cts ν), ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, C2.pass9 (cts ν) s ℓ x M u t t' →
    ∀ i : Fin (block_deletion_K (cts ν) (N := N) ℓ D), ∀ p : (Fin N → Bool) × ℕ,
      (block_deletion_steps (cts ν) (N := N) ℓ D).get i = some p → p.2 ≠ C2.v0 (cts ν) ℓ →
      ∀ k : ZMod (b ^ (cts ν).lexp ℓ),
      ∑ a ∈ block_deletion_T (cts ν) s x M u t t' ℓ ρ D i,
        ∑ a' ∈ block_deletion_T (cts ν) s x M u t t' ℓ ρ D i,
          block_deletion_π (cts ν) s x M u t t' ℓ ρ D i a *
            block_deletion_π (cts ν) s x M u t t' ℓ ρ D i a' *
            (if (((⌊(b : ℝ) ^ (cts ν).lexp ℓ * ((claim_block_deletion_a (cts ν) s x M u t t'
                (fun _ => false) : ℝ) * ((a - a' : ℤ) : ℝ) / ((cts ν).b : ℝ) ^ C2.B (cts ν))⌋ : ℤ) :
                  ZMod (b ^ (cts ν).lexp ℓ)) = k) then 1 else 0)
        ≤ C * ((cts ν).L ℓ : ℝ) ^ ρ / ((cts ν).L ℓ : ℝ)))

set_option maxHeartbeats 2000000 in
theorem bStepDrawnQUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (D : ℕ) : BStepDrawnQUd b d D := by
  refine regimeQU_mono (bCountQUd_holds b hb d hd D) ?_
  rintro pr ⟨ℓ0, hℓ0, HR⟩
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν0, HR'⟩ := HR ℓ hℓ hℓ' Nmax ρ hρ hρ' P hPd hlead CP hCP ν1 bands hbands
  refine ⟨C, hC, ν0, fun ν hν N hN s hs x hx M hM u hu t ht t' ht' hp i p hcase hv0 k => ?_⟩
  have hcnt := HR' ν hν N hN s hs x hx M hM u hu t ht t' ht' hp i p hcase hv0
  have hL1 : 1 ≤ b ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ := Nat.one_le_pow _ _ (by omega)
  have hLr : (0 : ℝ) < ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℝ) := by exact_mod_cast (show 0 < (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ from hL1)
  refine claim_block_deletion_avg_count _ _ (fun a ha => by
    unfold block_deletion_π; rw [if_pos ha]) _ (fun a a' => by split_ifs <;> norm_num)
    _ (by positivity) ?_
  intro a' _
  rw [Finset.sum_boole]
  refine le_trans (le_of_eq ?_) (hcnt ((claim_block_deletion_a (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' (fun _ => false) : ℝ)
    * (a' : ℝ) / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ (C2.B (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx)) + ((k.val : ℕ) : ℝ) / ((b ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ : ℕ) : ℝ)))
  congr 2
  apply Finset.filter_congr
  intro a _
  have hres := claim_block_deletion_res_iff (b ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ) hL1
    ((claim_block_deletion_a (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' (fun _ => false) : ℝ) * ((a - a' : ℤ) : ℝ) / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ (C2.B (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx))) k
  have hbL : (b : ℝ) ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ = ((b ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ : ℕ) : ℝ) := by push_cast; ring
  rw [hbL, hres]
  have e : (claim_block_deletion_a (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' (fun _ => false) : ℝ) * ((a - a' : ℤ) : ℝ) / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ (C2.B (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx))
      - ((k.val : ℕ) : ℝ) / ((b ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ : ℕ) : ℝ)
      = (claim_block_deletion_a (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' (fun _ => false) : ℝ) * (a : ℝ) / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ (C2.B (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx))
        - ((claim_block_deletion_a (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' (fun _ => false) : ℝ) * (a' : ℝ) / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ (C2.B (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx))
          + ((k.val : ℕ) : ℝ) / ((b ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ : ℕ) : ℝ)) := by push_cast; ring
  rw [e]

def BStepDensityQUd (b d : ℕ) (D : ℕ) : Prop :=
  RegimeQU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → ForPU b d pr (fun _ cts =>
      ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ C2.Mset (cts ν), ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, C2.pass9 (cts ν) s ℓ x M u t t' →
    ∀ i : Fin (block_deletion_K (cts ν) (N := N) ℓ D), ∀ k : ZMod (b ^ (cts ν).lexp ℓ),
      ∑ a ∈ block_deletion_T (cts ν) s x M u t t' ℓ ρ D i,
        ∑ a' ∈ block_deletion_T (cts ν) s x M u t t' ℓ ρ D i,
          block_deletion_π (cts ν) s x M u t t' ℓ ρ D i a *
            block_deletion_π (cts ν) s x M u t t' ℓ ρ D i a' *
            (if (((⌊(b : ℝ) ^ (cts ν).lexp ℓ * ((claim_block_deletion_a (cts ν) s x M u t t'
                (fun _ => false) : ℝ) * ((a - a' : ℤ) : ℝ) / ((cts ν).b : ℝ) ^ C2.B (cts ν))⌋ : ℤ) :
                  ZMod (b ^ (cts ν).lexp ℓ)) = k) then 1 else 0)
        ≤ C * ((cts ν).L ℓ : ℝ) ^ ρ / ((cts ν).L ℓ : ℝ)))

set_option maxHeartbeats 2000000 in
theorem bStepDensityQUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (D : ℕ) :
    BStepDensityQUd b d D := by
  refine regimeQU_mono (regimeQU_and (bStepDrawnQUd_holds b hb d hd D)
    (regimeQU_and (bLYQUd_holds b hb d hd) (bBmemQUd_holds b hb d hd))) ?_
  rintro pr ⟨⟨ℓ1, hℓ1, HS⟩, hLY, hBm⟩
  refine ⟨min ℓ1 (1 / 100), lt_min hℓ1 (by norm_num), fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  have hℓ1' : ℓ < ℓ1 := lt_of_lt_of_le hℓ' (min_le_left _ _)
  have hℓs : ℓ ≤ 1 / 100 := (lt_of_lt_of_le hℓ' (min_le_right _ _)).le
  obtain ⟨θ, hθ, HL0⟩ := hLY ℓ hℓ (by linarith)
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C1, hC1, ν2, HS'⟩ := HS ℓ hℓ hℓ1' Nmax ρ hρ hρ' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νB, HB⟩ := hBm P hPd hlead CP hCP ν1 bands hbands ℓ hℓ
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ θ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hθ).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  obtain ⟨ν4, H4⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop ((2 : ℝ) ^ 16))
  refine ⟨max C1 (27 + 34 * (b : ℝ)), by positivity, max (max ν2 νL) (max νB ν4), ?_⟩
  intro ν hν N hN s hs x hx M hM u hu t ht' t' ht'' hp i k
  have hν2 : ν2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνB : νB ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν4 : ν4 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  have hL1 : (1 : ℝ) ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (show 0 < b by omega)
  have hL0 : (0 : ℝ) < ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℝ) := by linarith
  have hρL : (1 : ℝ) ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℝ) ^ ρ := Real.one_le_rpow hL1 hρ.le
  rcases hcase : (block_deletion_steps (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D).get i with _ | p
  · -- the unrestricted step
    obtain ⟨hLX, hYX, hLYr, hl1⟩ := HL ν hνL
    have hBE := (HB ν hνB).2
    have hY16 : (16 : ℝ) ≤ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y := le_trans (by norm_num) (le_trans (H4 ν hν4) hYX)
    have hY0 : (0 : ℝ) < (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y := by linarith
    have hY1 : (1 : ℝ) ≤ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y := by linarith
    have hJ1 : 1 ≤ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J := by
      have : 1 ≤ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y := by exact_mod_cast hY1
      exact Nat.sqrt_pos.2 (by omega)
    have hTi : block_deletion_T (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i =
        (Finset.range (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ)) := by
      unfold block_deletion_T; rw [hcase]; rfl
    set β : ℝ := (claim_block_deletion_a (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' (fun _ => false) : ℝ) / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ (C2.B (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx)) with hβ
    set δ : ℝ := ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) ^ (-(1 / 4 : ℝ)) with hδ
    have hδ0 : 0 < δ := by positivity
    have htest : ∀ h : ℕ, 1 ≤ h → h ≤ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ ^ 100 → δ ≤ dist1 ((h : ℝ) * β) := by
      intro h h1 h2
      have hLc : (1 : ℤ) ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℤ) ^ 100 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ from
        Nat.one_le_pow _ _ (show 0 < b by omega)))
      have h9 := hp 1 (h : ℤ) (by norm_num) (by simpa using hLc) (by simp; omega)
        (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h2) (C2.B (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx)) hBE (fun _ => false)
      have := h9.1
      rw [Int.cast_natCast] at this
      rw [hβ, ← mul_div_assoc]
      exact this
    have hfree := claim_block_deletion_step_free (b ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ) (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ ^ 100)
      (Nat.one_le_pow _ _ (show 0 < b by omega)) hJ1 β δ hδ0 htest k
    have hsum_eq : ∑ a ∈ block_deletion_T (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i,
        ∑ a' ∈ block_deletion_T (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i,
          block_deletion_π (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i a *
            block_deletion_π (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i a' *
            (if (((⌊(b : ℝ) ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ * ((claim_block_deletion_a (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t'
                (fun _ => false) : ℝ) * ((a - a' : ℤ) : ℝ) / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ (C2.B (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx)))⌋ : ℤ) :
                  ZMod (b ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ)) = k) then 1 else 0)
        = ∑ a ∈ (Finset.range (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ)),
            ∑ a' ∈ (Finset.range (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ)),
            (((Finset.range (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ))).card : ℝ)⁻¹ *
              (((Finset.range (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ))).card : ℝ)⁻¹ *
              (if (((⌊((b ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ : ℕ) : ℝ) * (β * ((a - a' : ℤ) : ℝ))⌋ : ℤ) :
                ZMod (b ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ)) = k) then 1 else 0) := by
      rw [hTi]
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun a' ha' => ?_
      have hπa : block_deletion_π (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i a =
          (((Finset.range (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ))).card : ℝ)⁻¹ := by
        unfold block_deletion_π; rw [hTi, if_pos ha]
      have hπa' : block_deletion_π (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i a' =
          (((Finset.range (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ))).card : ℝ)⁻¹ := by
        unfold block_deletion_π; rw [hTi, if_pos ha']
      rw [hπa, hπa']
      congr 4
      rw [hβ]; push_cast; ring
    rw [hsum_eq]
    refine hfree.trans ?_
    -- asymptotics
    set Lr : ℝ := ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℝ) with hLr
    have hLrb : ((b ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ : ℕ) : ℝ) = Lr := rfl
    rw [hLrb]
    have hb1' : (1 : ℝ) < ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) := hb1
    have hLYl : Lr ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) ^ ℓ := by
      have hlog : 0 ≤ Real.logb (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y := Real.logb_nonneg hb1' hY1
      rw [hLr]; unfold Ctx.L Ctx.lexp; push_cast
      rw [← Real.rpow_natCast]
      calc ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ ((⌊ℓ * Real.logb ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y⌋₊ : ℕ) : ℝ)
          ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ (ℓ * Real.logb (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y) :=
            Real.rpow_le_rpow_of_exponent_le hb1'.le (Nat.floor_le (by positivity))
        _ = ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) ^ ℓ := by
            rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) hb1'.ne' hY0]
    set q : ℝ := ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) ^ (1 / 8 : ℝ) with hq
    have hq1 : 1 ≤ q := Real.one_le_rpow hY1 (by norm_num)
    have hq0 : 0 < q := by linarith
    have hYq : ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) = q ^ 8 := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
    have hδq : δ = (q ^ 2)⁻¹ := by
      rw [hδ, hYq, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
      have e8 : ((8 : ℕ) : ℝ) * -(1 / 4 : ℝ) = -((2 : ℕ) : ℝ) := by norm_num
      rw [e8, Real.rpow_neg hq0.le, Real.rpow_natCast]
    have hJq : q ^ 4 / 2 ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J : ℝ) := by
      have hs : Real.sqrt ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) = q ^ 4 := by
        rw [hYq, show q ^ 8 = (q ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      have h1 : q ^ 4 < ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J : ℝ) + 1 := by
        have := Real.real_sqrt_lt_nat_sqrt_succ (a := (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y)
        rw [hs] at this
        exact_mod_cast this
      have : (2 : ℝ) ≤ q ^ 4 := by
        have h16 : (16 : ℝ) ≤ q ^ 8 := by rw [← hYq]; exact hY16
        by_contra hlt
        push_neg at hlt
        have hq4 : 0 ≤ q ^ 4 := by positivity
        have : q ^ 8 < 16 := by
          calc q ^ 8 = q ^ 4 * q ^ 4 := by ring
            _ < 2 * 2 := mul_lt_mul'' hlt hlt hq4 hq4
            _ < 16 := by norm_num
        linarith
      linarith
    have hlogH : 1 + Real.log (((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ ^ 100 : ℕ) : ℝ) ≤ 9 * q := by
      push_cast
      rw [Real.log_pow]
      have h1 : Real.log Lr ≤ ℓ * Real.log (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y := by
        have := Real.log_le_log hL0 hLYl
        rwa [Real.log_rpow hY0] at this
      have h2 : Real.log (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y ≤ 8 * q := by
        have := Real.log_le_rpow_div hY0.le (show (0 : ℝ) < 1 / 8 by norm_num)
        rw [hq]; linarith [show ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) ^ (1 / 8 : ℝ) / (1 / 8) = 8 * ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) ^ (1 / 8 : ℝ) by ring]
      have h3 : 0 ≤ Real.log (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y := Real.log_nonneg hY1
      have h4 : ℓ * Real.log (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y ≤ (1 / 100) * Real.log (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y := mul_le_mul_of_nonneg_right hℓs h3
      push_cast
      linarith
    have hLq : Lr ≤ q := by
      calc Lr ≤ ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y : ℝ) ^ ℓ := hLYl
        _ ≤ q := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
    have hlogpos : 0 ≤ Real.log (((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ ^ 100 : ℕ) : ℝ) := Real.log_natCast_nonneg _
    have t2 : 8 / ((((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ ^ 100 : ℕ) : ℝ) + 1) ≤ 8 / Lr := by
      apply div_le_div_of_nonneg_left (by norm_num) hL0
      have : Lr ≤ Lr ^ 100 := le_self_pow₀ hL1 (by norm_num)
      push_cast; rw [← hLr]; linarith
    have t3 : (1 + Real.log (((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ ^ 100 : ℕ) : ℝ)) / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J * δ) ≤ 18 / Lr := by
      rw [hδq, div_le_div_iff₀ (by positivity) hL0]
      have hJ0 : (0 : ℝ) < (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J := by exact_mod_cast hJ1
      have e : ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J : ℝ) * (q ^ 2)⁻¹ ≥ q ^ 2 / 2 := by
        rw [ge_iff_le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        nlinarith
      have : (1 + Real.log (((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ ^ 100 : ℕ) : ℝ)) * Lr ≤ 9 * q * q := by
        exact mul_le_mul hlogH hLq hL0.le (by positivity)
      nlinarith
    calc 1 / Lr + 8 / ((((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ ^ 100 : ℕ) : ℝ) + 1) + (1 + Real.log (((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ ^ 100 : ℕ) : ℝ)) / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).J * δ)
        ≤ 1 / Lr + 8 / Lr + 18 / Lr := by linarith
      _ = 27 / Lr := by ring
      _ ≤ max C1 (27 + 34 * (b : ℝ)) * Lr ^ ρ / Lr := by
          rw [mul_div_assoc, div_eq_mul_one_div 27 Lr]
          have hb0 : (0 : ℝ) ≤ b := by positivity
          apply mul_le_mul (le_trans (by linarith) (le_max_right _ _)) _ (by positivity) (by positivity)
          rw [div_eq_mul_one_div (Lr ^ ρ) Lr]
          exact le_mul_of_one_le_left (by positivity) hρL
  · by_cases h0 : p.2 = (C2.v0 (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx)) ℓ
    · -- the bottom step
      obtain ⟨hLX, hYX, hLYr, hl1⟩ := HL ν hνL
      have hBE := (HB ν hνB).2
      have hY16 : (2 : ℝ) ^ 16 ≤ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).Y := le_trans (H4 ν hν4) hYX
      refine (block_deletion_step_bottom_ct (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) hb s x M u t t' ℓ ρ D hℓ hℓs hρ hY16 hl1 hBE hp
        i p hcase h0 k).trans ?_
      rw [mul_div_assoc, mul_div_assoc]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right _ _)) (by positivity)
      show (9 + 34 * (b : ℝ)) ≤ 27 + 34 * (b : ℝ)
      linarith
    · -- restricted steps
      refine (HS' ν hν2 N hN s hs x hx M hM u hu t ht' t' ht'' hp i p hcase h0 k).trans ?_
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- `block_deletion_density`, uniform form: **PROVED**. -/
theorem bDensityQUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (D : ℕ) : BDensityQUd b d D := by
  refine regimeQU_mono (regimeQU_and (bStepDensityQUd_holds b hb d hd D) (bKboundQUd_holds b hb d hd)) ?_
  rintro pr ⟨⟨ℓ0, hℓ0, HS⟩, hK⟩
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨E0, HK0⟩ := hK ℓ hℓ
  set Kmax := 2 ^ Nmax * E0 + D + 2 with hKmax
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C0, hC0, ν0, HS'⟩ := HS ℓ hℓ hℓ' Nmax ρ hρ hρ' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νK, HK'⟩ := HK0 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨(max C0 1) ^ Kmax, by positivity, max ν0 νK, ?_⟩
  intro ν hν N hN s hs x hx M hM u hu t ht t' ht' hp n
  have hstep := HS' ν (le_trans (le_max_left _ _) hν) N hN s hs x hx M hM u hu t ht t' ht' hp
  have hE0 := HK' ν (le_trans (le_max_right _ _) hν)
  have hKle : block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D ≤ Kmax := by
    have h4 : 2 ^ N * ((C2.endpts (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx)) ℓ).card ≤ 2 ^ Nmax * E0 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hN) hE0
    calc block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D
        ≤ 2 ^ N * ((C2.endpts (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx)) ℓ).card + D + 2 :=
          block_deletion_K_le (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) N ℓ D
      _ ≤ 2 ^ Nmax * E0 + D + 2 := by omega
      _ = Kmax := hKmax.symm
  -- the indicator of the direction vector is a product of one-coordinate indicators
  obtain ⟨F, hF⟩ : ∃ F : Fin (block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D) → ℤ → ℝ, F = fun i (c : ℤ) =>
      if (((⌊(b : ℝ) ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ * ((claim_block_deletion_a (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' (fun _ => false) : ℝ)
        * ((c : ℤ) : ℝ) / ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).b : ℝ) ^ (C2.B (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx)))⌋ : ℤ) : ZMod (b ^ (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ)) = n i) then (1 : ℝ) else 0 :=
    ⟨_, rfl⟩
  have hind : (fun h : Fin (block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D) → ℤ =>
      if claim_block_deletion_nvec b ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ) _
          (block_deletion_alpha (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' h) = n then (1 : ℝ) else 0)
      = fun h => ∏ i, F i (h i) := by
    funext h
    rw [hF]
    by_cases heq : claim_block_deletion_nvec b ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ) _
        (block_deletion_alpha (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' h) = n
    · rw [if_pos heq]
      symm
      refine Finset.prod_eq_one fun i _ => ?_
      have := congrFun heq i
      simp only [claim_block_deletion_nvec, block_deletion_alpha] at this
      simp only
      rw [if_pos this]
    · rw [if_neg heq]
      symm
      obtain ⟨i, hi⟩ : ∃ i, claim_block_deletion_nvec b ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).lexp ℓ) _
          (block_deletion_alpha (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' h) i ≠ n i := by
        by_contra hall; push_neg at hall; exact heq (funext hall)
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [claim_block_deletion_nvec, block_deletion_alpha] at hi
      simp only
      rw [if_neg hi]
  rw [hind, claim_block_deletion_E_prod]
  set Lr : ℝ := ((⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx).L ℓ : ℝ) with hLr
  have hL1 : (1 : ℝ) ≤ Lr := by
    rw [hLr]; exact_mod_cast Nat.one_le_pow _ _ (show 0 < b by omega)
  have hL0 : (0 : ℝ) < Lr := by linarith
  have hC1 : (1 : ℝ) ≤ max C0 1 := le_max_right _ _
  have hfac : ∀ i : Fin (block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D), ∑ a ∈ block_deletion_T (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i,
      ∑ a' ∈ block_deletion_T (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i,
        block_deletion_π (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i a *
          block_deletion_π (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i a' * F i (a - a')
        ≤ max C0 1 * (Lr ^ ρ / Lr) := by
    intro i
    rw [hF]
    refine (hstep i (n i)).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hnn : ∀ i : Fin (block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D), 0 ≤ ∑ a ∈ block_deletion_T (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i,
      ∑ a' ∈ block_deletion_T (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i,
        block_deletion_π (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i a *
          block_deletion_π (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i a' * F i (a - a') := by
    intro i
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun a' _ => ?_
    refine mul_nonneg (mul_nonneg (block_deletion_π_nonneg _ _ _ _ _ _ _ _ _ _ _ _)
      (block_deletion_π_nonneg _ _ _ _ _ _ _ _ _ _ _ _)) ?_
    rw [hF]; simp only; split_ifs <;> norm_num
  have hpowL : (Lr ^ ρ) ^ (block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D) = Lr ^ (((block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D) : ℝ) * ρ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, mul_comm]
  calc _ ≤ ∏ _i : Fin (block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D), max C0 1 * (Lr ^ ρ / Lr) :=
        Finset.prod_le_prod₀ (fun i _ => hnn i) (fun i _ => hfac i)
    _ = (max C0 1) ^ (block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D) * (Lr ^ (((block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D) : ℝ) * ρ) * (Lr⁻¹) ^ (block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, div_eq_mul_inv, mul_pow,
          hpowL]
    _ ≤ (max C0 1) ^ Kmax * (Lr ^ (((block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D) : ℝ) * ρ) * (Lr⁻¹) ^ (block_deletion_K (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) (N := N) ℓ D)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC1 hKle) (by positivity)
    _ = _ := by
        rw [hLr]; unfold Ctx.L; push_cast; ring

/-- **PROVED**: `BlockDelU` (the whole §8 block-deletion chain in the uniform form). -/
theorem blockDelQUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) : BlockDelQUd b hb d γ D :=
  blockDelQUd_of_core b hb d γ D (bCoreQUd_of b hb d hd γ D (bDeleteQUd_holds b hb d hd γ D)
    (bUniformQUd_holds b hb d hd γ hγ D) (bDensityQUd_holds b hb d hd D))

/-- **PROVED**: `BlockDelQU` (uniform `claimQ_block_deletion`). -/
theorem blockDelQU_holds (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z)
    (D : ℕ) : BlockDelQU b hb γ D :=
  blockDelQUd_holds b hb 2 rfl γ hγ D

end

end H4.IntQU

#print axioms H4.IntQU.bKboundQUd_holds
#print axioms H4.IntQU.bJYQUd_holds
#print axioms H4.IntQU.bCoreQUd_of
#print axioms H4.IntQU.blockDelQUd_of_core
#print axioms H4.IntQU.bLYQUd_holds
#print axioms H4.IntQU.bScalesQUd_holds
#print axioms H4.IntQU.bBmemQUd_holds
#print axioms H4.IntQU.bUniformQUd_holds
#print axioms H4.IntQU.bGuardArcQUd_holds
#print axioms H4.IntQU.bGuardQUd_holds
#print axioms H4.IntQU.bDeleteQUd_holds
#print axioms H4.IntQU.bStructQUd_holds
#print axioms H4.IntQU.bBasicQUd_holds
#print axioms H4.IntQU.bErrQUd_holds
#print axioms H4.IntQU.bCardQUd_holds
#print axioms H4.IntQU.bLowerQUd_holds
#print axioms H4.IntQU.bSizesQUd_holds
#print axioms H4.IntQU.bInputsQUd_holds
#print axioms H4.IntQU.bCountQUd_holds
#print axioms H4.IntQU.bStepDrawnQUd_holds
#print axioms H4.IntQU.bStepDensityQUd_holds
#print axioms H4.IntQU.bDensityQUd_holds
#print axioms H4.IntQU.blockDelQUd_holds
#print axioms H4.IntQU.blockDelQU_holds
