import DigitSums.H4P.HL.E.R13_MinorParts
import DigitSums.H4P.HL.E.R13_MajorKernel
import DigitSums.H4P.HL.C_T7b

/-!
# R13.5f (seat r13): `OneHatTail` — the `1̂` tail on the minor arcs

Paper: `H4-final-v7.3.tex`, proof of `lem:parseval-sharp`, l.282:
`∫_{𝔪'} |1̂(β)|² dβ ≪ ∫_{‖β‖ > L^{2D}/X'} ‖β‖^{-2} dβ`.

We prove the named child `H4P.HL.E.R13.Minor.OneHatTail` (R13_MinorParts):
for an integer interval `[a, b]`, `ρ > 0`, `V ≥ 1` and a measurable `Mc ⊆ {‖β‖ > ρ}`,
`∫_{[t, t+1/V]} 1_{Mc} |Ê_{a,b}|² ≤ 1/ρ`.

Proof: `|Ê(β)| ≤ 1/(2‖β‖)` (geometric sum and `|e(x) - 1| ≥ 4‖x‖`), so the integrand is at most
the `1`-periodic function `g(β) = 1_{‖β‖>ρ}/(4‖β‖²)`; an interval of length `≤ 1` is inside a
period, and `∫_{-1/2}^{1/2} g = ½(1/ρ - 2) ≤ 1/ρ`.
-/

open Finset MeasureTheory Filter

namespace H4P.HL.E.R13.OneHat

open H4P.SpecHL H4P.HL H4P.HL.E.R13

/-- `Icc a b = a + [0, L)` with `L = (b + 1 - a).toNat`. -/
theorem Icc_eq_image (a b : ℤ) :
    Finset.Icc a b = (Finset.range (b + 1 - a).toNat).image (fun i : ℕ => a + (i : ℤ)) := by
  ext n
  simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(n - a).toNat, by omega, by omega⟩
  · rintro ⟨i, hi, rfl⟩
    constructor <;> omega

/-- **`|Ê_{a,b}(β)| ≤ 1/(2‖β‖)`.** -/
theorem norm_Ehat_le (a b : ℤ) (β : ℝ) (hβ : 0 < distZ β) :
    ‖Minor.Ehat a b β‖ ≤ 1 / (2 * distZ β) := by
  set L := (b + 1 - a).toNat
  set z : ℂ := e (-β) with hz
  have hterm : ∀ i : ℕ, e (-(((a + (i : ℤ) : ℤ) : ℝ) * β)) = e (-((a : ℝ) * β)) * z ^ i := by
    intro i
    rw [hz, ← e_nat_mul, ← e_add']
    congr 1
    push_cast; ring
  have hE : Minor.Ehat a b β = e (-((a : ℝ) * β)) * ∑ i ∈ range L, z ^ i := by
    unfold Minor.Ehat
    rw [Icc_eq_image, sum_image (fun i _ j _ h => by simpa using h), mul_sum]
    exact sum_congr rfl fun i _ => hterm i
  have hz1 : ‖z‖ = 1 := by rw [hz]; exact norm_e _
  have hgeom : (∑ i ∈ range L, z ^ i) * (z - 1) = z ^ L - 1 := geom_sum_mul z L
  have hzL : ‖z ^ L - 1‖ ≤ 2 := by
    calc ‖z ^ L - 1‖ ≤ ‖z ^ L‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hz1, one_pow, norm_one]; norm_num
  have hz4 : 4 * distZ β ≤ ‖z - 1‖ := by
    have h := DigitSums.H4P.HL.C.norm_e_sub_one_ge (-β)
    rw [R13Major.distZ_neg] at h
    rw [hz]; exact h
  have hpos : 0 < ‖z - 1‖ := by linarith
  have hsum : ‖∑ i ∈ range L, z ^ i‖ ≤ 1 / (2 * distZ β) := by
    have h1 : ‖∑ i ∈ range L, z ^ i‖ * ‖z - 1‖ ≤ 2 := by
      rw [← norm_mul, hgeom]; exact hzL
    rw [le_div_iff₀ (by linarith)]
    have h2 : ‖∑ i ∈ range L, z ^ i‖ * (4 * distZ β) ≤ ‖∑ i ∈ range L, z ^ i‖ * ‖z - 1‖ :=
      mul_le_mul_of_nonneg_left hz4 (norm_nonneg _)
    nlinarith [norm_nonneg (∑ i ∈ range L, z ^ i)]
  rw [hE, norm_mul, norm_e, one_mul]
  exact hsum

/-- The majorant `g(β) = 1_{‖β‖ > ρ} / (4‖β‖²)`. -/
noncomputable def gTail (ρ : ℝ) (β : ℝ) : ℝ := if ρ < distZ β then 1 / (4 * distZ β ^ 2) else 0

theorem distZ_le_half (x : ℝ) : distZ x ≤ 1 / 2 := abs_sub_round x

theorem distZ_le_abs (x : ℝ) : distZ x ≤ |x| := by
  unfold distZ
  have := round_le x 0
  simpa using this

/-- `|x| ≤ ‖x‖` for `|x| ≤ 1/2`. -/
theorem abs_le_distZ' {x : ℝ} (hx : |x| ≤ 1 / 2) : |x| ≤ distZ x := by
  unfold distZ
  rcases eq_or_ne (round x) 0 with h | h
  · rw [h]; simp
  · have h1 : (1 : ℝ) ≤ |((round x : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |round x| := Int.one_le_abs h
      exact_mod_cast this
    have h2 : |((round x : ℤ) : ℝ)| - |x| ≤ |((round x : ℤ) : ℝ) - x| :=
      abs_sub_abs_le_abs_sub _ _
    rw [abs_sub_comm] at h2
    linarith

theorem gTail_periodic (ρ : ℝ) : Function.Periodic (gTail ρ) 1 := by
  intro x
  unfold gTail
  have h : distZ (x + 1) = distZ x := by
    have := R13Major.distZ_add_int x 1
    simpa using this
  rw [h]

theorem gTail_nonneg (ρ x : ℝ) : 0 ≤ gTail ρ x := by
  unfold gTail; split_ifs <;> positivity

theorem gTail_le (ρ : ℝ) (hρ : 0 < ρ) (x : ℝ) : gTail ρ x ≤ 1 / (4 * ρ ^ 2) := by
  unfold gTail
  split_ifs with h
  · exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le h.le 2) (by norm_num))
  · positivity

theorem measurable_gTail (ρ : ℝ) : Measurable (gTail ρ) := by
  unfold gTail
  refine Measurable.ite (measurableSet_lt measurable_const measurable_distZ) ?_ measurable_const
  exact measurable_const.div (measurable_const.mul (measurable_distZ.pow_const 2))

theorem integrableOn_gTail (ρ : ℝ) (hρ : 0 < ρ) (a b : ℝ) :
    IntegrableOn (gTail ρ) (Set.Icc a b) := by
  refine Measure.integrableOn_of_bounded (M := 1 / (4 * ρ ^ 2)) ?_
    (measurable_gTail ρ).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  · exact (measure_Icc_lt_top).ne
  · rw [Real.norm_eq_abs, abs_of_nonneg (gTail_nonneg ρ x)]; exact gTail_le ρ hρ x

theorem intervalIntegrable_gTail (ρ : ℝ) (hρ : 0 < ρ) (a b : ℝ) :
    IntervalIntegrable (gTail ρ) volume a b :=
  (integrableOn_gTail ρ hρ (a ⊓ b) (a ⊔ b)).intervalIntegrable

/-- `∫_u^v 1/(4x²) = 1/(4u) - 1/(4v)` on an interval not containing `0`. -/
theorem integral_inv_sq (u v : ℝ) (huv : u ≤ v) (h0 : 0 < u ∨ v < 0) :
    ∫ x in u..v, 1 / (4 * x ^ 2) = 1 / (4 * u) - 1 / (4 * v) := by
  have hne : ∀ x ∈ Set.uIcc u v, x ≠ 0 := by
    intro x hx
    rw [Set.uIcc_of_le huv, Set.mem_Icc] at hx
    rcases h0 with h | h
    · exact (lt_of_lt_of_le h hx.1).ne'
    · exact (lt_of_le_of_lt hx.2 h).ne
  have hderiv : ∀ x ∈ Set.uIcc u v, HasDerivAt (fun x : ℝ => -(1 / (4 * x))) (1 / (4 * x ^ 2)) x := by
    intro x hx
    have hx0 := hne x hx
    have h1 : HasDerivAt (fun x : ℝ => 4 * x) 4 x := by
      simpa using (hasDerivAt_id x).const_mul (4 : ℝ)
    have h2 := (h1.inv (by positivity : (4 : ℝ) * x ≠ 0)).neg
    convert h2 using 1
    · funext y; simp [one_div]
    · field_simp
  have hcont : ContinuousOn (fun x : ℝ => 1 / (4 * x ^ 2)) (Set.uIcc u v) := by
    refine ContinuousOn.div continuousOn_const (continuousOn_const.mul (continuousOn_pow 2)) ?_
    intro x hx
    have := hne x hx
    exact mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (pow_ne_zero 2 this)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  ring

theorem integral_gTail_le (ρ : ℝ) (hρ : 0 < ρ) :
    ∫ x in (-(1 / 2) : ℝ)..(1 / 2), gTail ρ x ≤ 1 / ρ := by
  by_cases hρ2 : 1 / 2 ≤ ρ
  · have h0 : ∀ x, gTail ρ x = 0 := fun x => by
      unfold gTail
      rw [if_neg (not_lt.2 ((distZ_le_half x).trans hρ2))]
    simp only [h0, intervalIntegral.integral_zero]
    positivity
  push_neg at hρ2
  have hI := intervalIntegrable_gTail ρ hρ
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI _ (-ρ)) (hI (-ρ) _),
    ← intervalIntegral.integral_add_adjacent_intervals (hI (-ρ) ρ) (hI ρ _)]
  -- the middle piece vanishes
  have hmid : ∫ x in (-ρ)..ρ, gTail ρ x = 0 := by
    have : ∀ x ∈ Set.uIcc (-ρ) ρ, gTail ρ x = 0 := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith), Set.mem_Icc] at hx
      unfold gTail
      rw [if_neg]
      push_neg
      exact (distZ_le_abs x).trans (abs_le.2 ⟨hx.1, hx.2⟩)
    rw [intervalIntegral.integral_congr this, intervalIntegral.integral_zero]
  -- the outer pieces
  have hpt : ∀ x, |x| ≤ 1 / 2 → x ≠ 0 → gTail ρ x ≤ 1 / (4 * x ^ 2) := by
    intro x hx hx0
    unfold gTail
    split_ifs with h
    · have h1 : |x| ≤ distZ x := abs_le_distZ' hx
      have h2 : |x| ^ 2 ≤ distZ x ^ 2 := pow_le_pow_left₀ (abs_nonneg x) h1 2
      rw [sq_abs] at h2
      exact one_div_le_one_div_of_le
        (mul_pos (by norm_num) (lt_of_le_of_ne (sq_nonneg x) (Ne.symm (pow_ne_zero 2 hx0))))
        (by linarith)
    · positivity
  have hleft : ∫ x in (-(1 / 2) : ℝ)..(-ρ), gTail ρ x ≤ 1 / (4 * ρ) - 1 / 2 := by
    have h1 : ∫ x in (-(1 / 2) : ℝ)..(-ρ), gTail ρ x ≤ ∫ x in (-(1 / 2) : ℝ)..(-ρ), 1 / (4 * x ^ 2) := by
      refine intervalIntegral.integral_mono_on (by linarith) (hI _ _) ?_ ?_
      · refine ContinuousOn.intervalIntegrable ?_
        refine ContinuousOn.div continuousOn_const (continuousOn_const.mul (continuousOn_pow 2)) ?_
        intro x hx
        rw [Set.uIcc_of_le (by linarith), Set.mem_Icc] at hx
        have : x < 0 := by linarith
        exact mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (pow_ne_zero 2 this.ne)
      · intro x hx
        rw [Set.mem_Icc] at hx
        exact hpt x (abs_le.2 ⟨hx.1, by linarith⟩) (by linarith)
    rw [integral_inv_sq _ _ (by linarith) (Or.inr (by linarith))] at h1
    have e1 : 1 / (4 * -ρ) = -(1 / (4 * ρ)) := by rw [mul_neg, div_neg]
    have e2 : 1 / (4 * -(1 / 2 : ℝ)) = -(1 / 2) := by norm_num
    rw [e1, e2] at h1
    linarith
  have hright : ∫ x in ρ..(1 / 2), gTail ρ x ≤ 1 / (4 * ρ) - 1 / 2 := by
    have h1 : ∫ x in ρ..(1 / 2), gTail ρ x ≤ ∫ x in ρ..(1 / 2), 1 / (4 * x ^ 2) := by
      refine intervalIntegral.integral_mono_on (by linarith) (hI _ _) ?_ ?_
      · refine ContinuousOn.intervalIntegrable ?_
        refine ContinuousOn.div continuousOn_const (continuousOn_const.mul (continuousOn_pow 2)) ?_
        intro x hx
        rw [Set.uIcc_of_le (by linarith), Set.mem_Icc] at hx
        have : 0 < x := by linarith
        exact mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (pow_ne_zero 2 this.ne')
      · intro x hx
        rw [Set.mem_Icc] at hx
        exact hpt x (abs_le.2 ⟨by linarith, hx.2⟩) (by linarith)
    rw [integral_inv_sq _ _ (by linarith) (Or.inl hρ)] at h1
    have e2 : 1 / (4 * (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [e2] at h1
    linarith
  rw [hmid]
  have : 1 / (4 * ρ) = (1 / ρ) / 4 := by field_simp
  have hρ' : 0 < 1 / ρ := by positivity
  linarith

/-- **R13.5f: `OneHatTail` (PROVED here).** -/
theorem oneHatTail : Minor.OneHatTail := by
  intro a b ρ V hρ hV Mc hMc hsub t
  have hV' : 1 / V ≤ 1 := by rw [div_le_one (by linarith)]; exact hV
  have hV0 : 0 < 1 / V := by positivity
  -- pointwise
  have hpt : ∀ β, Mc.indicator (fun β => ‖Minor.Ehat a b β‖ ^ 2) β ≤ gTail ρ β := by
    intro β
    by_cases hβ : β ∈ Mc
    · rw [Set.indicator_of_mem hβ]
      have hd : ρ < distZ β := hsub hβ
      have hd0 : 0 < distZ β := lt_trans hρ hd
      unfold gTail
      rw [if_pos hd]
      have h1 := norm_Ehat_le a b β hd0
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      calc ‖Minor.Ehat a b β‖ ^ 2 ≤ (1 / (2 * distZ β)) ^ 2 := h2
        _ = 1 / (4 * distZ β ^ 2) := by field_simp; ring
    · rw [Set.indicator_of_notMem hβ]; exact gTail_nonneg ρ β
  have hint1 : IntegrableOn (gTail ρ) (Set.Icc t (t + 1 / V)) := integrableOn_gTail ρ hρ _ _
  calc ∫ β in Set.Icc t (t + 1 / V), Mc.indicator (fun β => ‖Minor.Ehat a b β‖ ^ 2) β
      ≤ ∫ β in Set.Icc t (t + 1 / V), gTail ρ β := by
        refine setIntegral_mono_on ?_ hint1 measurableSet_Icc fun β _ => hpt β
        refine hint1.mono' ?_ (ae_of_all _ fun β => ?_)
        · refine (Measurable.indicator ?_ hMc).aestronglyMeasurable
          exact ((continuous_finsetSum _ fun n _ => continuous_e.comp
            (continuous_const.mul continuous_id).neg).norm.pow 2).measurable
        · rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => sq_nonneg _) β)]
          exact hpt β
    _ ≤ ∫ β in Set.Icc t (t + 1), gTail ρ β := by
        refine setIntegral_mono_set (integrableOn_gTail ρ hρ _ _)
          (ae_of_all _ fun β => gTail_nonneg ρ β) ?_
        exact Filter.Eventually.of_forall fun x hx => Set.Icc_subset_Icc le_rfl (by linarith) hx
    _ = ∫ β in t..t + 1, gTail ρ β := by
        rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
    _ = ∫ β in (-(1 / 2) : ℝ)..(-(1 / 2) + 1), gTail ρ β :=
        (gTail_periodic ρ).intervalIntegral_add_eq t (-(1 / 2))
    _ ≤ 1 / ρ := by
        have : (-(1 / 2) + 1 : ℝ) = 1 / 2 := by norm_num
        rw [this]
        exact integral_gTail_le ρ hρ

end H4P.HL.E.R13.OneHat
