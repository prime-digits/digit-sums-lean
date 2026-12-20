import Mathlib
import DigitSums.H4.IntPUniformBlock

/-!
# G2 pairs: the block-deletion bookkeeping inputs `BKboundPU`, `BJYPU` (proved)

Ports of `claimP_block_deletion_Kbound` (`E0 = ⌈1/θ⌉ + 2`, `θ` from `lGrowthPU_holds`) and
`claimP_block_deletion_JY` (saving `θ/2`, `θ` for `ℓ = 1`), both before `P`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPU

open H4.Int H4.IntP

noncomputable section

/-- **PROVED**: `BKboundPU` (proof of `claimP_block_deletion_Kbound`, `E0` before `P`). -/
theorem bKboundPU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (u : ℝ) (hu : 0 < u) :
    BKboundPU b d u := by
  refine pregimeU_mono (lGrowthPU_holds b hb d hd u hu) ?_
  intro pr h ℓ hℓ
  obtain ⟨θ, hθ, h'⟩ := h ℓ hℓ
  refine ⟨⌈1 / θ⌉₊ + 2, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨ν0, H⟩ := h' P hPd hlead CP hCP ν1 bands hbands
  refine ⟨max ν0 1, fun ν hν K hK => ?_⟩
  have hν0 : ν0 ≤ ν := le_trans (le_max_left _ _) hν
  have hν1 : 1 ≤ ν := le_trans (le_max_right _ _) hν
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hL : ((b : ℝ) ^ ν) ^ θ
      ≤ ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) := H ν hν0 K hK
  beta_reduce at hL ⊢
  set ct : Ctx := ⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ with hct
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
  unfold Ctx.endpts
  refine (Finset.card_insert_le _ _).trans ?_
  have hcard : ((Finset.range (ct.A + 1)).filter fun v =>
      ct.v0 ℓ ≤ v ∧ (ct.lexp ℓ ∣ v - ct.v0 ℓ)).card ≤ (Finset.range (ct.A / ct.lexp ℓ + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun v => (v - ct.v0 ℓ) / ct.lexp ℓ) ?_ ?_
    · intro v hv
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hv
      simp only [Finset.coe_range, Set.mem_Iio]
      have : (v - ct.v0 ℓ) / ct.lexp ℓ ≤ ct.A / ct.lexp ℓ := Nat.div_le_div_right (by omega)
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

/-- **PROVED**: `BJYPU` (proof of `claimP_block_deletion_JY`, saving `θ/2` before `P`). -/
theorem bJYPU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (u : ℝ) (hu : 0 < u) :
    BJYPU b d u := by
  refine pregimeU_mono (lGrowthPU_holds b hb d hd u hu) ?_
  intro pr h
  obtain ⟨θ, hθ, h'⟩ := h 1 one_pos
  refine ⟨θ / 2, by positivity, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨ν0, H⟩ := h' P hPd hlead CP hCP ν1 bands hbands
  refine ⟨1, zero_le_one, max ν0 1, fun ν hν K hK => ?_⟩
  have hν0 : ν0 ≤ ν := le_trans (le_max_left _ _) hν
  have hν1 : 1 ≤ ν := le_trans (le_max_right _ _) hν
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 < X := one_lt_pow₀ hb1 (by omega)
  have hXθ : 1 < X ^ θ := Real.one_lt_rpow hX1 hθ
  have hL : ((b : ℝ) ^ ν) ^ θ
      ≤ ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).L 1 : ℝ) := H ν hν0 K hK
  beta_reduce at hL ⊢
  set ct : Ctx := ⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ with hct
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

/-- **G2 pairs**: the uniform pair estimate from `Eq9PU` and the three remaining block-deletion
inputs `BDeletePU`, `BUniformPU`, `BDensityPU`. -/
theorem pairEst_deg3_uniform_of_open5 (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (u : ℝ) (hu : 0 < u) (D : ℕ)
    (h9U : Eq9PU b d u) (hA : BDeletePU b d γ D u) (hU : BUniformPU b d γ D u)
    (hDn : BDensityPU b d D u) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
      PairEstC b P γ u D c :=
  pairEst_deg3_uniform_of_eq9_blockParts b hb d hd γ hγ u hu D h9U hA hU hDn
    (bJYPU_holds b hb d hd u hu) (bKboundPU_holds b hb d hd u hu)

end

end H4.IntPU

#print axioms H4.IntPU.bKboundPU_holds
#print axioms H4.IntPU.bJYPU_holds
#print axioms H4.IntPU.pairEst_deg3_uniform_of_open5
