import DigitSums.H1.D1220.R73_RowFromMid

/-!
# Row 7.3(b): the range of `Hyp_ExpSumAP_MidHeight` that the row needs, and its polylog cut

`R73Row.spec7_frozen_of_weil_bv_mid` takes `θ ∈ (1/3, 4/9)` from the frozen statement and a FREE
`σ₀ ∈ (0, 1/2)` (the frozen statement does not mention `σ₀`). This file proves:

* `mid_mono`: `Hyp_ExpSumAP_MidHeight θ σ₀ → θ' ≤ θ → σ₀' ≤ σ₀ → Hyp_ExpSumAP_MidHeight θ' σ₀'`.
  So the row needs, for each `θ < 4/9`, the node at ONE (arbitrarily small) `σ₀ > 0`.
* `mid_of_polylog`: the node follows from `Hyp_ExpSumAP_MidHeight_Polylog θ σ₀`, the same bound
  required only for `R ≥ (log N)^20`; below that the trivial bound
  `B7TinyCount.sum_maxAPMod_trivial` suffices (with `B` raised by `4`).
* `spec7_frozen_of_weil_bv_midPolylog`: the frozen Spec 7 from Weil-Kloosterman,
  `Pub_BombieriVinogradov`, `Hyp_BV_SmoothDenomTwist θ` and `∃ σ₀ > 0, Hyp_ExpSumAP_MidHeight_Polylog θ σ₀`.

`Hyp_ExpSumAP_MidHeight_Polylog` is NOT proved here; it is an open node.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace R73Mid

open Real Finset
open SpecB7LargeBase B7WireCore B7FourierSplit B7LargeBaseWire B7LowHeightSplit B7TinyCount
open DigitSums.H1.Spec (heightAtLeast dnint)
open scoped Classical

set_option linter.unusedVariables false

/-- **Open node (polylog cut of `Hyp_ExpSumAP_MidHeight`).** Verbatim `Hyp_ExpSumAP_MidHeight θ σ₀`
with the extra hypothesis `(log N)^20 ≤ R`. -/
def Hyp_ExpSumAP_MidHeight_Polylog (θ σ₀ : ℝ) : Prop :=
  ∀ (f : ArithWeight) (r b : ℕ), 2 ≤ r → 2 * r < b →
    ∃ B C : ℝ, 0 ≤ B ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ ξ R : ℝ, 1 ≤ R →
      (Real.log (N : ℝ)) ^ (20 : ℝ) ≤ R →
      heightAtLeast (N : ℝ) ξ R → ¬ heightAtLeast (N : ℝ) ξ ((b : ℝ) * (N : ℝ) ^ σ₀) →
        ∑ q ∈ modSet N θ (rad (b * r)),
          maxAPMod N q (deltaAP (stdWeightVal f) (fun n => SpecB7LargeBase.e (ξ * (n : ℝ)))) ≤
            C * (N : ℝ) * (Real.log (N : ℝ)) ^ B * R ^ (-(1 / 10 : ℝ))

/-- `modSet` grows with `θ`. -/
lemma modSet_mono {N : ℕ} (hN : 1 ≤ N) {θ' θ : ℝ} (h : θ' ≤ θ) (W : ℕ) :
    modSet N θ' W ⊆ modSet N θ W := by
  intro q hq
  simp only [modSet, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
  refine ⟨⟨hq.1.1, le_trans hq.1.2 (Nat.floor_le_floor ?_)⟩, hq.2⟩
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) h

/-- The sum over `modSet` is monotone in `θ`. -/
lemma sum_modSet_mono {N : ℕ} (hN : 1 ≤ N) {θ' θ : ℝ} (h : θ' ≤ θ) (W : ℕ)
    (t : ℕ → ℕ → ℕ → ℂ) :
    ∑ q ∈ modSet N θ' W, maxAPMod N q t ≤ ∑ q ∈ modSet N θ W, maxAPMod N q t :=
  Finset.sum_le_sum_of_subset_of_nonneg (modSet_mono hN h W)
    (fun q _ _ => maxAPMod_nonneg N q t)

/-- The upper-height condition weakens as `σ₀` decreases. -/
lemma not_hal_mono {N : ℕ} (hN : 1 ≤ N) {b : ℕ} {σ₀' σ₀ ξ : ℝ} (h : σ₀' ≤ σ₀)
    (hn : ¬ heightAtLeast (N : ℝ) ξ ((b : ℝ) * (N : ℝ) ^ σ₀')) :
    ¬ heightAtLeast (N : ℝ) ξ ((b : ℝ) * (N : ℝ) ^ σ₀) := by
  intro hh
  apply hn
  refine hal_anti hh ?_
  have : (N : ℝ) ^ σ₀' ≤ (N : ℝ) ^ σ₀ :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) h
  exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg b)

/-- **Monotonicity of the node** in `θ` and `σ₀`. -/
theorem mid_mono {θ σ₀ θ' σ₀' : ℝ} (hθ : θ' ≤ θ) (hσ : σ₀' ≤ σ₀)
    (hM : Hyp_ExpSumAP_MidHeight θ σ₀) : Hyp_ExpSumAP_MidHeight θ' σ₀' := by
  intro f r b hr hb
  obtain ⟨B, C, hB, hC, hb'⟩ := hM f r b hr hb
  refine ⟨B, C, hB, hC, fun N hN ξ R hR h1 h2 => ?_⟩
  have hN1 : 1 ≤ N := by omega
  exact le_trans (sum_modSet_mono hN1 hθ _ _) (hb' N hN ξ R hR h1 (not_hal_mono hN1 hσ h2))

/-- **Monotonicity of the polylog node** in `θ` and `σ₀`. -/
theorem polylog_mono {θ σ₀ θ' σ₀' : ℝ} (hθ : θ' ≤ θ) (hσ : σ₀' ≤ σ₀)
    (hM : Hyp_ExpSumAP_MidHeight_Polylog θ σ₀) : Hyp_ExpSumAP_MidHeight_Polylog θ' σ₀' := by
  intro f r b hr hb
  obtain ⟨B, C, hB, hC, hb'⟩ := hM f r b hr hb
  refine ⟨B, C, hB, hC, fun N hN ξ R hR hRL h1 h2 => ?_⟩
  have hN1 : 1 ≤ N := by omega
  exact le_trans (sum_modSet_mono hN1 hθ _ _)
    (hb' N hN ξ R hR hRL h1 (not_hal_mono hN1 hσ h2))

/-- Below `(log N)^20`: `R^{-1/10} ≥ (log N)^{-2}`. -/
lemma rpow_neg_tenth_ge {L R : ℝ} (hL : 0 < L) (hR : 1 ≤ R) (hRL : R < L ^ (20 : ℝ)) :
    (L ^ 2)⁻¹ ≤ R ^ (-(1 / 10 : ℝ)) := by
  have hR0 : 0 < R := by linarith
  have h1 : R ^ (1 / 10 : ℝ) < (L ^ (20 : ℝ)) ^ (1 / 10 : ℝ) :=
    Real.rpow_lt_rpow hR0.le hRL (by norm_num)
  have h2 : (L ^ (20 : ℝ)) ^ (1 / 10 : ℝ) = L ^ 2 := by
    rw [← Real.rpow_mul hL.le]
    norm_num
  rw [h2] at h1
  rw [Real.rpow_neg hR0.le]
  have hp : 0 < R ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hR0 _
  exact inv_anti₀ hp h1.le

/-- **The node from its polylog cut** (any `θ ≤ 1`, any `σ₀`). -/
theorem mid_of_polylog {θ σ₀ : ℝ} (hθ : θ ≤ 1)
    (hP : Hyp_ExpSumAP_MidHeight_Polylog θ σ₀) : Hyp_ExpSumAP_MidHeight θ σ₀ := by
  intro f r b hr hb
  obtain ⟨B, C, hB, hC, hbd⟩ := hP f r b hr hb
  set l2 : ℝ := Real.log 2 with hl2def
  have hl2 : 0 < l2 := Real.log_pos (by norm_num)
  set K : ℝ := 2 * (1 + 1 / l2) * (1 + 2 / l2) / l2 ^ B with hK
  have hl2B : 0 < l2 ^ B := Real.rpow_pos_of_pos hl2 B
  have hKpos : 0 < K := by
    rw [hK]; positivity
  refine ⟨B + 4, C / l2 ^ (4 : ℕ) + K, by linarith, by positivity, ?_⟩
  intro N hN ξ R hR h1 h2
  set L : ℝ := Real.log (N : ℝ) with hLdef
  have hLl2 : l2 ≤ L := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hL : 0 < L := lt_of_lt_of_le hl2 hLl2
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hR0 : 0 < R := by linarith
  have hRp : 0 < R ^ (-(1 / 10 : ℝ)) := Real.rpow_pos_of_pos hR0 _
  have hLB4 : L ^ (B + 4) = L ^ B * L ^ (4 : ℕ) := by
    rw [Real.rpow_add hL, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hLB : 0 < L ^ B := Real.rpow_pos_of_pos hL B
  have hL4 : l2 ^ (4 : ℕ) ≤ L ^ (4 : ℕ) := pow_le_pow_left₀ hl2.le hLl2 4
  have hl24 : 0 < l2 ^ (4 : ℕ) := pow_pos hl2 4
  set S := ∑ q ∈ modSet N θ (rad (b * r)),
    maxAPMod N q (deltaAP (stdWeightVal f) (fun n => SpecB7LargeBase.e (ξ * (n : ℝ)))) with hS
  have hKterm : 0 ≤ K * (N : ℝ) * L ^ (B + 4) * R ^ (-(1 / 10 : ℝ)) := by positivity
  have hCterm : 0 ≤ C / l2 ^ (4 : ℕ) * (N : ℝ) * L ^ (B + 4) * R ^ (-(1 / 10 : ℝ)) := by
    positivity
  have hsplit : (C / l2 ^ (4 : ℕ) + K) * (N : ℝ) * L ^ (B + 4) * R ^ (-(1 / 10 : ℝ)) =
      C / l2 ^ (4 : ℕ) * (N : ℝ) * L ^ (B + 4) * R ^ (-(1 / 10 : ℝ)) +
        K * (N : ℝ) * L ^ (B + 4) * R ^ (-(1 / 10 : ℝ)) := by ring
  rw [hsplit]
  by_cases hRL : L ^ (20 : ℝ) ≤ R
  · -- the polylog node
    have h := hbd N hN ξ R hR hRL h1 h2
    have hcmp : C * (N : ℝ) * L ^ B * R ^ (-(1 / 10 : ℝ)) ≤
        C / l2 ^ (4 : ℕ) * (N : ℝ) * L ^ (B + 4) * R ^ (-(1 / 10 : ℝ)) := by
      rw [hLB4]
      have hq : C * L ^ B ≤ C / l2 ^ (4 : ℕ) * (L ^ B * L ^ (4 : ℕ)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hl24]
        have : C * L ^ B * l2 ^ (4 : ℕ) ≤ C * L ^ B * L ^ (4 : ℕ) :=
          mul_le_mul_of_nonneg_left hL4 (by positivity)
        linarith
      have := mul_le_mul_of_nonneg_right hq (le_of_lt (mul_pos hNpos hRp))
      nlinarith
    linarith
  · -- the trivial bound
    rw [not_le] at hRL
    have htriv := sum_maxAPMod_trivial f (fun n => SpecB7LargeBase.e (ξ * (n : ℝ)))
      (fun n => by rw [norm_spec_e]) hN hθ (rad (b * r))
    have hRinv := rpow_neg_tenth_ge hL hR hRL
    -- `2 (1+L)(2+L) ≤ K L^{B+2}`
    have hA : 1 + L ≤ L * (1 + 1 / l2) := by
      have : 1 ≤ L / l2 := (one_le_div hl2).mpr hLl2
      have : L * (1 / l2) = L / l2 := by ring
      nlinarith
    have hA' : 2 + L ≤ L * (1 + 2 / l2) := by
      have : 1 ≤ L / l2 := (one_le_div hl2).mpr hLl2
      have : L * (2 / l2) = 2 * (L / l2) := by ring
      nlinarith
    have hB1 : l2 ^ B ≤ L ^ B := Real.rpow_le_rpow hl2.le hLl2 hB
    have hc1 : 0 ≤ 1 + 1 / l2 := by positivity
    have hc2 : 0 ≤ 1 + 2 / l2 := by positivity
    have hpoly : 2 * (1 + L) * (2 + L) ≤ K * (L ^ B * L ^ 2) := by
      have e1 : 2 * (1 + L) * (2 + L) ≤ 2 * (L * (1 + 1 / l2)) * (L * (1 + 2 / l2)) := by
        have h0 : 0 ≤ 1 + L := by linarith
        have := mul_le_mul hA hA' (by linarith) (by positivity)
        nlinarith
      have e2 : 2 * (L * (1 + 1 / l2)) * (L * (1 + 2 / l2)) =
          (2 * (1 + 1 / l2) * (1 + 2 / l2)) * L ^ 2 := by ring
      have e3 : (2 * (1 + 1 / l2) * (1 + 2 / l2)) * L ^ 2 ≤ K * (L ^ B * L ^ 2) := by
        rw [hK, div_mul_eq_mul_div, le_div_iff₀ hl2B]
        have hc : 0 ≤ 2 * (1 + 1 / l2) * (1 + 2 / l2) * L ^ 2 := by positivity
        have := mul_le_mul_of_nonneg_left hB1 hc
        nlinarith
      linarith
    -- `K L^{B+2} ≤ K L^{B+4} R^{-1/10}`
    have hfin : K * (N : ℝ) * (L ^ B * L ^ 2) ≤
        K * (N : ℝ) * L ^ (B + 4) * R ^ (-(1 / 10 : ℝ)) := by
      rw [hLB4]
      have hL2 : 0 < L ^ 2 := by positivity
      have hx : L ^ 2 ≤ L ^ (4 : ℕ) * R ^ (-(1 / 10 : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hRinv (le_of_lt (pow_pos hL 4))
        have e : L ^ (4 : ℕ) * (L ^ 2)⁻¹ = L ^ 2 := by
          field_simp
        linarith
      have hKN : 0 ≤ K * (N : ℝ) * L ^ B := by positivity
      have := mul_le_mul_of_nonneg_left hx hKN
      nlinarith
    have hNt : 2 * (N : ℝ) * (1 + L) * (2 + L) ≤ K * (N : ℝ) * (L ^ B * L ^ 2) := by
      have := mul_le_mul_of_nonneg_left hpoly hNpos.le
      nlinarith
    linarith

/-- **Row 7.3(b) from Weil, BV, the smooth-denominator twist and the polylog node at one `σ₀ > 0`.** -/
theorem spec7_frozen_of_weil_bv_midPolylog
    (hW : DigitSums.H1.RedM.WeilKloosterman)
    (hBV : Pub_BombieriVinogradov)
    (θ ε : ℝ) (hθ : 1 / 3 < θ ∧ θ < 4 / 9)
    (hε : 0 < ε ∧ ε < min (4 / 9 - θ) (1 / 10))
    (hBVt : B7TinySplit.Hyp_BV_SmoothDenomTwist θ)
    (hP : ∃ σ₀ : ℝ, 0 < σ₀ ∧ Hyp_ExpSumAP_MidHeight_Polylog θ σ₀) :
    ∃ (δ_star : ℝ) (hδ : 0 < δ_star ∧ δ_star ≤ 1 / 20),
      ∀ (f : ArithWeight) (r b : ℕ) (hr : 2 ≤ r) (hb : 2 * r < b)
        (hcond1 : 2 * Real.log ((r : ℝ) * (5 + Real.log (b : ℝ))) / Real.log (b : ℝ) < 1 / 20)
        (hcond2 : ((1 / 2) * Real.log (r : ℝ) + Real.log (Mp b 1)) / Real.log (b : ℝ) < (1 / 2) * δ_star)
        (A₀ : ℝ) (hA₀ : 0 < A₀),
        Spec_cor_large_base_full_b stdWeightVal f r b hr hb θ ε δ_star A₀
          hθ hε hδ hcond1 hcond2 hA₀ := by
  obtain ⟨σ₀, hσ₀, hPσ⟩ := hP
  have hσ' : 0 < min σ₀ (1 / 4) ∧ min σ₀ (1 / 4) < 1 / 2 :=
    ⟨lt_min hσ₀ (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  have hθ1 : θ ≤ 1 := by linarith [hθ.2]
  exact R73Row.spec7_frozen_of_weil_bv_mid hW hBV θ ε (min σ₀ (1 / 4)) hθ hε hσ' hBVt
    (mid_of_polylog hθ1 (polylog_mono le_rfl (min_le_left _ _) hPσ))

end R73Mid

#print axioms R73Mid.mid_mono
#print axioms R73Mid.mid_of_polylog
#print axioms R73Mid.spec7_frozen_of_weil_bv_midPolylog
