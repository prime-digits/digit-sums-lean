import DigitSums.H4P.HL.E.R13_Fourier

/-!
# R13.4 (Duet E): the major/minor split of `∬ F(α) F(β) K(β-α)` in `lem:parseval-sharp`

Paper: `notes/duet/out/D/h4-v7.2/H4-final-v7.3.tex`, proof of `lem:parseval-sharp`, l.277–279 and
the first words of the two bullets (l.280, l.287):

> set `𝔐'_{2b,2D}` to be the major arcs for `X'` (around `a₀/q₀` with `q₀ ≤ L^{2b}`, radius
> `L^{2D}/X'`) and `𝔪' = 𝕋 \ 𝔐'`.
> *Minor-arc regime (`β ∈ 𝔪'` or `α ∈ 𝔪'`): By symmetry assume `β ∈ 𝔪'`.* …
> `sup_α ∫_{𝔪'} |f̂(β)|² K(β-α) dβ ≪ …`. Multiplying by `(X')^{-2} ∫_𝕋 |f̂(α)|² dα` …
> *Major-arc regime (`α, β ∈ 𝔐'`).* …

## Main results (DRAFT: written, not compiled)

* `majP X X' b D` — `𝔐'` with `L = log X`: `α` within `(log X)^D / X'` of some `a/q₀`,
  `1 ≤ q₀ ≤ (log X)^b`, `(a, q₀) = 1` (the paper's `𝔐'_{2b,2D}` is `majP X X' (2b) (2D)`).
* `measurableSet_majP`.
* `split_le` (**R13.4**, "by symmetry"): for continuous `0 ≤ F ≤ C_F`, continuous even
  `0 ≤ K ≤ 1`, measurable `M`, if `∫₀¹ 1_{Mᶜ}(x) F(x) K(x-γ) dx ≤ m` for every `γ`, then
  `∫₀¹∫₀¹ F(α)F(β)K(β-α) ≤ ∫₀¹∫₀¹ 1_M(α)F(α) 1_M(β)F(β) K(β-α) + 2 (∫₀¹ F) m`.
  The identity `F(α)F(β) = 1_M F(α) 1_M F(β) + 1_{Mᶜ}F(α) F(β) + 1_M F(α) 1_{Mᶜ}F(β)` splits the
  integral; the last two terms are bounded by Fubini (`integral_prod`, `integral_prod_symm`) and
  the evenness of `K` (this is the paper's "by symmetry").
-/

open Finset MeasureTheory Filter
open scoped ComplexConjugate

namespace H4P.HL.E.R13

open H4P.SpecHL H4P.HL

/-- `𝔐'` (l.277) with `L = log X`: `α` is within `(log X)^D / X'` of a reduced fraction `a/q₀`,
`1 ≤ q₀ ≤ (log X)^b`. The paper's `𝔐'_{2b_arc, 2D_arc}` is `majP X X' (2 b_arc) (2 D_arc)`. -/
def majP (X X' b D : ℝ) : Set ℝ :=
  {α | ∃ q₀ : ℕ, 1 ≤ q₀ ∧ (q₀ : ℝ) ≤ Real.log X ^ b ∧
    ∃ a : ℤ, Int.gcd a q₀ = 1 ∧ distZ (α - a / q₀) ≤ Real.log X ^ D / X'}

theorem measurable_distZ : Measurable distZ := by
  have h : distZ = fun t : ℝ => |t - (((⌊t + 1 / 2⌋ : ℤ)) : ℝ)| := by
    funext t; unfold distZ; rw [round_eq]
  rw [h]
  exact continuous_abs.measurable.comp (measurable_id.sub
    ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
      (Int.measurable_floor.comp (measurable_id.add_const _))))

theorem measurableSet_majP (X X' b D : ℝ) : MeasurableSet (majP X X' b D) := by
  classical
  have h : majP X X' b D = ⋃ q₀ : ℕ, ⋃ a : ℤ,
      {α : ℝ | (1 ≤ q₀ ∧ (q₀ : ℝ) ≤ Real.log X ^ b ∧ Int.gcd a q₀ = 1) ∧
        distZ (α - a / q₀) ≤ Real.log X ^ D / X'} := by
    ext α
    simp only [majP, Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · rintro ⟨q₀, h1, h2, a, h3, h4⟩; exact ⟨q₀, a, ⟨h1, h2, h3⟩, h4⟩
    · rintro ⟨q₀, a, ⟨h1, h2, h3⟩, h4⟩; exact ⟨q₀, h1, h2, a, h3, h4⟩
  rw [h]
  refine MeasurableSet.iUnion fun q₀ => MeasurableSet.iUnion fun a => ?_
  by_cases hP : (1 ≤ q₀ ∧ (q₀ : ℝ) ≤ Real.log X ^ b ∧ Int.gcd a q₀ = 1)
  · simp only [hP, true_and]
    exact measurableSet_le (measurable_distZ.comp (measurable_id.sub_const _)) measurable_const
  · simp only [hP, false_and, Set.setOf_false]
    exact MeasurableSet.empty

/-- `μ₀₁` = Lebesgue measure on `(0, 1]` (so `∫ x in 0..1, g x = ∫ x, g x ∂μ₀₁`). -/
noncomputable abbrev μ01 : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

/-- **R13.4 (l.280: "By symmetry assume `β ∈ 𝔪'`")**: the minor-arc part of
`∬ F(α)F(β)K(β-α)` is at most `2 (∫ F) · sup_γ ∫_{Mᶜ} F(x) K(x-γ) dx`. -/
theorem split_le (F K : ℝ → ℝ) (hFc : Continuous F) (hF0 : ∀ x, 0 ≤ F x) (CF : ℝ)
    (hFb : ∀ x, F x ≤ CF) (hKc : Continuous K) (hK0 : ∀ x, 0 ≤ K x) (hK1 : ∀ x, K x ≤ 1)
    (hKe : ∀ x, K (-x) = K x) (M : Set ℝ) (hM : MeasurableSet M) (m : ℝ)
    (hm : ∀ γ : ℝ, ∫ x in (0 : ℝ)..1, Mᶜ.indicator F x * K (x - γ) ≤ m) :
    ∫ α in (0 : ℝ)..1, ∫ β in (0 : ℝ)..1, F α * F β * K (β - α) ≤
      (∫ α in (0 : ℝ)..1, ∫ β in (0 : ℝ)..1, M.indicator F α * M.indicator F β * K (β - α)) +
        2 * (∫ α in (0 : ℝ)..1, F α) * m := by
  classical
  -- the two pieces of `F`
  have hAm : Measurable (M.indicator F) := hFc.measurable.indicator hM
  have hBm : Measurable (Mᶜ.indicator F) := hFc.measurable.indicator hM.compl
  have hA0 : ∀ x, 0 ≤ M.indicator F x := fun x => by
    rw [Set.indicator_apply]; split_ifs
    · exact hF0 x
    · exact le_rfl
  have hB0 : ∀ x, 0 ≤ Mᶜ.indicator F x := fun x => by
    rw [Set.indicator_apply]; split_ifs
    · exact hF0 x
    · exact le_rfl
  have hAF : ∀ x, M.indicator F x ≤ F x := fun x => by
    rw [Set.indicator_apply]; split_ifs
    · exact le_rfl
    · exact hF0 x
  have hBF : ∀ x, Mᶜ.indicator F x ≤ F x := fun x => by
    rw [Set.indicator_apply]; split_ifs
    · exact le_rfl
    · exact hF0 x
  have hAB : ∀ x, M.indicator F x + Mᶜ.indicator F x = F x := fun x =>
    Set.indicator_self_add_compl_apply M F x
  have hCF : 0 ≤ CF := (hF0 0).trans (hFb 0)
  have hAb : ∀ x, M.indicator F x ≤ CF := fun x => (hAF x).trans (hFb x)
  have hBb : ∀ x, Mᶜ.indicator F x ≤ CF := fun x => (hBF x).trans (hFb x)
  -- `m ≥ 0`
  have hm0 : 0 ≤ m := (intervalIntegral.integral_nonneg zero_le_one fun x _ =>
    mul_nonneg (hB0 x) (hK0 _)).trans (hm 0)
  -- integrability on the product
  have hint : ∀ g : ℝ → ℝ, Measurable g → (∀ x, 0 ≤ g x) → (∀ x, g x ≤ CF) →
      ∀ h : ℝ → ℝ, Measurable h → (∀ x, 0 ≤ h x) → (∀ x, h x ≤ CF) →
      Integrable (fun p : ℝ × ℝ => g p.1 * h p.2 * K (p.2 - p.1)) (μ01.prod μ01) := by
    intro g hg hg0 hgb h hh hh0 hhb
    refine Integrable.of_bound ?_ (CF * CF * 1) (Eventually.of_forall fun p => ?_)
    · exact (((hg.comp measurable_fst).mul (hh.comp measurable_snd)).mul
        (hKc.measurable.comp (measurable_snd.sub measurable_fst))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hg0 _) (hh0 _)) (hK0 _))]
      exact mul_le_mul (mul_le_mul (hgb _) (hhb _) (hh0 _) hCF) (hK1 _) (hK0 _)
        (mul_nonneg hCF hCF)
  have hiter : ∀ G : ℝ → ℝ → ℝ, Integrable (fun p : ℝ × ℝ => G p.1 p.2) (μ01.prod μ01) →
      ∫ α in (0 : ℝ)..1, ∫ β in (0 : ℝ)..1, G α β = ∫ p, G p.1 p.2 ∂(μ01.prod μ01) := by
    intro G hG
    simp_rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact (integral_prod _ hG).symm
  have iFF := hint F hFc.measurable hF0 hFb F hFc.measurable hF0 hFb
  have iAA := hint _ hAm hA0 hAb _ hAm hA0 hAb
  have iBF := hint _ hBm hB0 hBb F hFc.measurable hF0 hFb
  have iAB := hint _ hAm hA0 hAb _ hBm hB0 hBb
  have eFF : ∫ α in (0 : ℝ)..1, ∫ β in (0 : ℝ)..1, F α * F β * K (β - α) =
      ∫ p, F p.1 * F p.2 * K (p.2 - p.1) ∂(μ01.prod μ01) :=
    hiter (fun α β => F α * F β * K (β - α)) iFF
  have eAA : ∫ α in (0 : ℝ)..1, ∫ β in (0 : ℝ)..1,
        M.indicator F α * M.indicator F β * K (β - α) =
      ∫ p, M.indicator F p.1 * M.indicator F p.2 * K (p.2 - p.1) ∂(μ01.prod μ01) :=
    hiter (fun α β => M.indicator F α * M.indicator F β * K (β - α)) iAA
  -- the pointwise identity
  have hsplit : ∀ p : ℝ × ℝ, F p.1 * F p.2 * K (p.2 - p.1) =
      (M.indicator F p.1 * M.indicator F p.2 * K (p.2 - p.1) +
        Mᶜ.indicator F p.1 * F p.2 * K (p.2 - p.1)) +
      M.indicator F p.1 * Mᶜ.indicator F p.2 * K (p.2 - p.1) := by
    intro p
    have h1 := hAB p.1
    have h2 := hAB p.2
    calc F p.1 * F p.2 * K (p.2 - p.1)
        = (M.indicator F p.1 + Mᶜ.indicator F p.1) *
            (M.indicator F p.2 + Mᶜ.indicator F p.2) * K (p.2 - p.1) := by rw [h1, h2]
      _ = _ := by rw [← h2]; ring
  have i12 : Integrable (fun p : ℝ × ℝ => M.indicator F p.1 * M.indicator F p.2 * K (p.2 - p.1) +
      Mᶜ.indicator F p.1 * F p.2 * K (p.2 - p.1)) (μ01.prod μ01) := iAA.add iBF
  have hsum : ∫ p, F p.1 * F p.2 * K (p.2 - p.1) ∂(μ01.prod μ01) =
      ∫ p, M.indicator F p.1 * M.indicator F p.2 * K (p.2 - p.1) ∂(μ01.prod μ01) +
      ∫ p, Mᶜ.indicator F p.1 * F p.2 * K (p.2 - p.1) ∂(μ01.prod μ01) +
      ∫ p, M.indicator F p.1 * Mᶜ.indicator F p.2 * K (p.2 - p.1) ∂(μ01.prod μ01) := by
    rw [← integral_add iAA iBF, ← integral_add i12 iAB]
    exact integral_congr_ae (Eventually.of_forall hsplit)
  -- `∫ F`
  have hFi : Integrable (fun x => F x * m) μ01 := (hFc.mul continuous_const).integrableOn_Ioc
  have eF : ∫ x, F x * m ∂μ01 = (∫ α in (0 : ℝ)..1, F α) * m := by
    rw [integral_mul_const, intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  -- the `β`-minor piece
  have hAB' : ∫ p, M.indicator F p.1 * Mᶜ.indicator F p.2 * K (p.2 - p.1) ∂(μ01.prod μ01) ≤
      (∫ α in (0 : ℝ)..1, F α) * m := by
    rw [integral_prod _ iAB, ← eF]
    refine integral_mono_of_nonneg (Eventually.of_forall fun α => ?_) hFi
      (Eventually.of_forall fun α => ?_)
    · exact integral_nonneg fun β => mul_nonneg (mul_nonneg (hA0 _) (hB0 _)) (hK0 _)
    · have e1 : ∫ β, M.indicator F α * Mᶜ.indicator F β * K (β - α) ∂μ01 =
          M.indicator F α * ∫ β in (0 : ℝ)..1, Mᶜ.indicator F β * K (β - α) := by
        rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun β => ?_)
        try dsimp only
        ring
      try dsimp only
      rw [e1]
      calc M.indicator F α * ∫ β in (0 : ℝ)..1, Mᶜ.indicator F β * K (β - α)
          ≤ M.indicator F α * m := mul_le_mul_of_nonneg_left (hm α) (hA0 α)
        _ ≤ F α * m := mul_le_mul_of_nonneg_right (hAF α) hm0
  -- the `α`-minor piece (Fubini + `K` even)
  have hBF' : ∫ p, Mᶜ.indicator F p.1 * F p.2 * K (p.2 - p.1) ∂(μ01.prod μ01) ≤
      (∫ α in (0 : ℝ)..1, F α) * m := by
    rw [integral_prod_symm _ iBF, ← eF]
    refine integral_mono_of_nonneg (Eventually.of_forall fun β => ?_) hFi
      (Eventually.of_forall fun β => ?_)
    · exact integral_nonneg fun α => mul_nonneg (mul_nonneg (hB0 _) (hF0 _)) (hK0 _)
    · have e1 : ∫ α, Mᶜ.indicator F α * F β * K (β - α) ∂μ01 =
          F β * ∫ α in (0 : ℝ)..1, Mᶜ.indicator F α * K (α - β) := by
        rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun α => ?_)
        try dsimp only
        rw [show β - α = -(α - β) by ring, hKe]
        ring
      try dsimp only
      rw [e1]
      exact mul_le_mul_of_nonneg_left (hm β) (hF0 β)
  rw [eFF, eAA, hsum]
  linarith
end H4P.HL.E.R13
