import DigitSums.H4P.SpecD5.Joint
import DigitSums.H4P.HL.D.G10_ShortLift

/-!
# H4P.SpecD5.LMS_Gallagher — reduction of `thm:lms-all-scales` to a window mean-square node

Plan: `d1220-docs/p4v8/LMS-PLAN.md`. Paper 4 v8, Appendix `app:lms` (l.1300–1307).

* **N1** `lmsAt_le_windowSq`: `LMS` at one centre is at most `(4/U²) · ∑_m |W_U[a^θ](m)|²`
  with `U = ⌊V/6⌋` (the tree's Gallagher lemma `H4P.HL.D.G10.gallagher_torus`, translated to the
  centre `θ`). This replaces the paper's use of [Gal70, Lemma 1]; no literature input.
* **N2** `lmsAt_le_trivial`, `lmsAt_le_poly`: the trivial bound, used for `2 ≤ X < X₀`.
* **N3** `WindowNode` (OPEN): the window bound `I(θ) ≪ X U² X^{-δ}` (paper l.1307,
  "It suffices to prove …"), proved in the paper by Steps 1–5 of `app:lms`.
* `lms_all_scales_of_window : WindowNode → Spec_thm_lms_all_scales`.

Numerical falsification of N1/N2: `d1220-scripts/lms_nodes_check.py`.
-/

open Finset MeasureTheory

namespace H4P.SpecD5.LMS

open H4P.SpecHL H4P.SpecD5

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The summation range `X < n ≤ 4X` of `Schi4`. -/
noncomputable def lmsSet (X : ℝ) : Finset ℕ := Ioc ⌊X⌋₊ ⌊4 * X⌋₊

/-- `a^θ_n = Λ(n) χ(n) e(nθ)`. -/
noncomputable def coefθ (χ : ℕ → ℂ) (θ : ℝ) (n : ℕ) : ℂ := (vM n : ℂ) * χ n * e (n * θ)

/-- The paper's `I(θ) = ‖W_U[a^θ]‖²`, with windows `m - U < n ≤ m` (`G10.Gw`), `m < ⌊4X⌋+1+U`
(all other windows are empty). -/
noncomputable def windowSq (χ : ℕ → ℂ) (X : ℝ) (U : ℕ) (θ : ℝ) : ℝ :=
  ∑ m ∈ range (⌊4 * X⌋₊ + 1 + U), ‖H4P.HL.D.G10.Gw (lmsSet X) (coefθ χ θ) U m‖ ^ 2

lemma lmsSet_subset (X : ℝ) : lmsSet X ⊆ range (⌊4 * X⌋₊ + 1) := by
  intro n hn
  simp only [lmsSet, mem_Ioc] at hn
  exact mem_range.mpr (by omega)

lemma Schi4_shift (χ : ℕ → ℂ) (X θ β : ℝ) :
    Schi4 χ X (θ + β) = ∑ n ∈ lmsSet X, coefθ χ θ n * e (n * β) := by
  unfold Schi4 lmsSet coefθ
  refine sum_congr rfl (fun n _ => ?_)
  rw [mul_add, DigitSums.H4P.HL.C.e_add]
  ring

lemma continuous_Schi4 (χ : ℕ → ℂ) (X : ℝ) : Continuous (fun α => Schi4 χ X α) := by
  unfold Schi4
  exact continuous_finsetSum _ (fun n _ => continuous_const.mul
    (DigitSums.H4P.HL.C.continuous_e.comp (continuous_const.mul continuous_id)))

/-- **N1 (Gallagher, translated to the centre `θ`).** For `V ≥ 6` and `U = ⌊V/6⌋`:
`∫_{|α-θ|≤1/V} |S_χ(α)|² dα ≤ (4/U²) ∑_m |W_U[a^θ](m)|²`. -/
theorem lmsAt_le_windowSq (χ : ℕ → ℂ) (X V θ : ℝ) (hV : 6 ≤ V) :
    lmsAt χ X V θ ≤ 4 / (⌊V / 6⌋₊ : ℝ) ^ 2 * windowSq χ X ⌊V / 6⌋₊ θ := by
  have hV0 : 0 < V := by linarith
  set U := ⌊V / 6⌋₊ with hU
  have hU1 : 1 ≤ U := Nat.le_floor (by norm_num; linarith)
  have hUV : (U : ℝ) ≤ V / 6 := Nat.floor_le (by positivity)
  -- change of variables `α = θ + β`
  have hcv : lmsAt χ X V θ =
      ∫ β in Set.Icc (-(1 / V)) (-(1 / V) + 2 / V), ‖Schi4 χ X (θ + β)‖ ^ 2 := by
    have hc : Continuous (fun α => ‖Schi4 χ X α‖ ^ 2) := (continuous_Schi4 χ X).norm.pow 2
    have hpos1 : 0 < 1 / V := by positivity
    have hpos2 : 0 < 2 / V := by positivity
    have h1 : θ - 1 / V ≤ θ + 1 / V := by linarith
    have h2 : -(1 / V) ≤ -(1 / V) + 2 / V := by linarith
    unfold lmsAt
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h1,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h2,
      intervalIntegral.integral_comp_add_left (fun α => ‖Schi4 χ X α‖ ^ 2) θ]
    congr 1; ring
  rw [hcv]
  simp_rw [Schi4_shift]
  have hℓ : 2 / V ≤ 1 := by rw [div_le_one hV0]; linarith
  have hI : ∀ β ∈ Set.Icc (-(1 / V)) (-(1 / V) + 2 / V), (U : ℝ) * |β| ≤ 1 / 6 := by
    intro β hβ
    have hr : -(1 / V) + 2 / V = 1 / V := by ring
    have hb : |β| ≤ 1 / V := by
      rw [abs_le]; constructor <;> [linarith [hβ.1]; linarith [hβ.2, hr]]
    calc (U : ℝ) * |β| ≤ (V / 6) * (1 / V) :=
          mul_le_mul hUV hb (abs_nonneg _) (by positivity)
      _ = 1 / 6 := by field_simp
  exact H4P.HL.D.G10.gallagher_torus (lmsSet X) (⌊4 * X⌋₊ + 1) (lmsSet_subset X)
    (coefθ χ θ) U hU1 (-(1 / V)) (2 / V) hℓ hI

/-- `|S_χ(α)| ≤ ∑_{n} Λ(n)` for `|χ| ≤ 1`. -/
lemma norm_Schi4_le (χ : ℕ → ℂ) (hχ : ∀ n, ‖χ n‖ ≤ 1) (X α : ℝ) :
    ‖Schi4 χ X α‖ ≤ ∑ n ∈ lmsSet X, vM n := by
  unfold Schi4
  refine (norm_sum_le _ _).trans (sum_le_sum (fun n _ => ?_))
  have hv : 0 ≤ vM n := ArithmeticFunction.vonMangoldt_nonneg
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hv,
    norm_e, mul_one]
  exact mul_le_of_le_one_right hv (hχ n)

/-- **N2 (trivial bound).** `LMS ≤ (2/V) (∑ Λ(n))²` for `|χ| ≤ 1`, `V > 0`. -/
theorem lmsAt_le_trivial (χ : ℕ → ℂ) (hχ : ∀ n, ‖χ n‖ ≤ 1) (X V θ : ℝ) (hV : 0 < V) :
    lmsAt χ X V θ ≤ 2 / V * (∑ n ∈ lmsSet X, vM n) ^ 2 := by
  set B := ∑ n ∈ lmsSet X, vM n
  have hc : Continuous (fun α => ‖Schi4 χ X α‖ ^ 2) := (continuous_Schi4 χ X).norm.pow 2
  have hpos1 : 0 < 1 / V := by positivity
  have h1 : θ - 1 / V ≤ θ + 1 / V := by linarith
  unfold lmsAt
  calc ∫ α in Set.Icc (θ - 1 / V) (θ + 1 / V), ‖Schi4 χ X α‖ ^ 2
      ≤ ∫ α in Set.Icc (θ - 1 / V) (θ + 1 / V), B ^ 2 :=
        setIntegral_mono_on hc.integrableOn_Icc continuous_const.integrableOn_Icc
          measurableSet_Icc (fun α _ => pow_le_pow_left₀ (norm_nonneg _)
            (norm_Schi4_le χ hχ X α) 2)
    _ = 2 / V * B ^ 2 := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le h1, smul_eq_mul]
        congr 1; ring

lemma sum_vM_le (X : ℝ) (hX : 0 ≤ X) : ∑ n ∈ lmsSet X, vM n ≤ (4 * X) ^ 2 := by
  have hfl : (⌊4 * X⌋₊ : ℝ) ≤ 4 * X := Nat.floor_le (by positivity)
  calc ∑ n ∈ lmsSet X, vM n ≤ ∑ _n ∈ lmsSet X, (⌊4 * X⌋₊ : ℝ) := by
        refine sum_le_sum (fun n hn => ?_)
        have hn' : n ≤ ⌊4 * X⌋₊ := (mem_Ioc.mp hn).2
        have hn1 : 1 ≤ n := by have := (mem_Ioc.mp hn).1; omega
        calc vM n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
          _ ≤ (n : ℝ) := by
              have : (0 : ℝ) < n := by exact_mod_cast hn1
              linarith [Real.log_le_sub_one_of_pos this]
          _ ≤ (⌊4 * X⌋₊ : ℝ) := by exact_mod_cast hn'
    _ = ((lmsSet X).card : ℝ) * (⌊4 * X⌋₊ : ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (4 * X) * (4 * X) := by
        have hc : ((lmsSet X).card : ℝ) ≤ (⌊4 * X⌋₊ : ℝ) := by
          unfold lmsSet; rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le _ _
        exact mul_le_mul (hc.trans hfl) hfl (by positivity) (by positivity)
    _ = (4 * X) ^ 2 := by ring

/-- **N2'.** For `|χ| ≤ 1`, `X ≥ 0`, `V ≥ 1`: `LMS ≤ 2 (4X)⁴`. -/
theorem lmsAt_le_poly (χ : ℕ → ℂ) (hχ : ∀ n, ‖χ n‖ ≤ 1) (X V θ : ℝ) (hX : 0 ≤ X)
    (hV : 1 ≤ V) : lmsAt χ X V θ ≤ 2 * (4 * X) ^ 4 := by
  have hB0 : 0 ≤ ∑ n ∈ lmsSet X, vM n :=
    sum_nonneg (fun n _ => ArithmeticFunction.vonMangoldt_nonneg)
  refine (lmsAt_le_trivial χ hχ X V θ (by linarith)).trans ?_
  have hB := sum_vM_le X hX
  have h2V : 2 / V ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  calc 2 / V * (∑ n ∈ lmsSet X, vM n) ^ 2 ≤ 2 * ((4 * X) ^ 2) ^ 2 :=
        mul_le_mul h2V (pow_le_pow_left₀ hB0 hB 2) (by positivity) (by norm_num)
    _ = 2 * (4 * X) ^ 4 := by ring

lemma norm_chiDig (b : ℕ) (γ : ℝ) (n : ℕ) : ‖chiDig b γ n‖ ≤ 1 := by
  rw [chiDig, norm_e]

/-! ### N3: the window node (OPEN) and the reduction -/

/-- **N3 (OPEN).** The window bound of `app:lms` (l.1307: "It suffices to prove
`I(θ) ≪ X U² X^{-δ}` uniformly in `θ`"), at `U = ⌊V/6⌋`, for all large `X`. -/
def WindowNode : Prop :=
  ∀ (b : ℕ) (γ : ℝ), 2 ≤ b → CertifiedPhase b γ → Lit_Alp26_GRH →
    ∀ β₀ : ℝ, 0 < β₀ → β₀ ≤ 1 → ∃ δ : ℝ, 0 < δ ∧ ∃ C X₀ : ℝ,
      ∀ X : ℝ, X₀ ≤ X → ∀ V : ℝ, X ^ β₀ ≤ V → V ≤ X → ∀ θ : ℝ,
        windowSq (chiDig b γ) X ⌊V / 6⌋₊ θ ≤ C * X * (⌊V / 6⌋₊ : ℝ) ^ 2 * X ^ (-δ)

/-- **Reduction.** `WindowNode → Spec_thm_lms_all_scales`. -/
theorem lms_all_scales_of_window (hW : WindowNode) : Spec_thm_lms_all_scales := by
  intro b γ hb hcert hGRH β₀ hβ₀ hβ₁
  obtain ⟨δ, hδ, C, X₀, hW'⟩ := hW b γ hb hcert hGRH β₀ hβ₀ hβ₁
  set δ' := min δ 1
  have hδ' : 0 < δ' := lt_min hδ one_pos
  have hδ'1 : δ' ≤ 1 := min_le_right _ _
  have hδ'δ : δ' ≤ δ := min_le_left _ _
  set C' := max C 0
  set X₁ : ℝ := max X₀ (max 2 ((6 : ℝ) ^ (1 / β₀)))
  refine ⟨δ', hδ', max (4 * C') (2 * (4 * X₁) ^ 4), ?_⟩
  intro X hX V hV1 hV2 θ
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hrpow1 : 1 ≤ X ^ (1 - δ') := Real.one_le_rpow hX1 (by linarith)
  by_cases hbig : X₁ ≤ X
  · -- large `X`: `V ≥ 6`, then N1 and N3
    have h6 : (6 : ℝ) ≤ X ^ β₀ := by
      have : (6 : ℝ) ^ (1 / β₀) ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hbig
      calc (6 : ℝ) = ((6 : ℝ) ^ (1 / β₀)) ^ β₀ := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hβ₀.ne', Real.rpow_one]
        _ ≤ X ^ β₀ := Real.rpow_le_rpow (by positivity) this hβ₀.le
    have hV6 : 6 ≤ V := h6.trans hV1
    have hU1 : 1 ≤ ⌊V / 6⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hUpos : (0 : ℝ) < (⌊V / 6⌋₊ : ℝ) := by exact_mod_cast hU1
    have hw := hW' X (le_trans (le_max_left _ _) hbig) V hV1 hV2 θ
    have hw' : windowSq (chiDig b γ) X ⌊V / 6⌋₊ θ ≤
        C' * X * (⌊V / 6⌋₊ : ℝ) ^ 2 * X ^ (-δ) := by
      refine hw.trans ?_
      have : 0 ≤ X * (⌊V / 6⌋₊ : ℝ) ^ 2 * X ^ (-δ) := by positivity
      have h := mul_le_mul_of_nonneg_right (le_max_left C 0) this
      linarith [h]
    calc lmsAt (chiDig b γ) X V θ
        ≤ 4 / (⌊V / 6⌋₊ : ℝ) ^ 2 * windowSq (chiDig b γ) X ⌊V / 6⌋₊ θ :=
          lmsAt_le_windowSq _ X V θ hV6
      _ ≤ 4 / (⌊V / 6⌋₊ : ℝ) ^ 2 * (C' * X * (⌊V / 6⌋₊ : ℝ) ^ 2 * X ^ (-δ)) :=
          mul_le_mul_of_nonneg_left hw' (by positivity)
      _ = 4 * C' * X ^ (1 - δ) := by
          rw [sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_one]
          field_simp
      _ ≤ 4 * C' * X ^ (1 - δ') := by
          have : X ^ (1 - δ) ≤ X ^ (1 - δ') :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
          exact mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ max (4 * C') (2 * (4 * X₁) ^ 4) * X ^ (1 - δ') :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · -- bounded `X`: trivial bound
    rw [not_le] at hbig
    have hV1' : 1 ≤ V := le_trans (Real.one_le_rpow hX1 hβ₀.le) hV1
    calc lmsAt (chiDig b γ) X V θ ≤ 2 * (4 * X) ^ 4 :=
          lmsAt_le_poly _ (norm_chiDig b γ) X V θ hX0.le hV1'
      _ ≤ 2 * (4 * X₁) ^ 4 := by gcongr
      _ ≤ max (4 * C') (2 * (4 * X₁) ^ 4) := le_max_right _ _
      _ ≤ max (4 * C') (2 * (4 * X₁) ^ 4) * X ^ (1 - δ') :=
          le_mul_of_one_le_right (le_trans (by positivity) (le_max_right _ _)) hrpow1

end H4P.SpecD5.LMS

#print axioms H4P.SpecD5.LMS.lmsAt_le_windowSq
#print axioms H4P.SpecD5.LMS.lmsAt_le_poly
#print axioms H4P.SpecD5.LMS.lms_all_scales_of_window
