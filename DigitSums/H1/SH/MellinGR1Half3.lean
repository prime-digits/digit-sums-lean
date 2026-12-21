import Mathlib

/-!
# Q13277, part 3: Cauchy–Schwarz chain (abstract)

`int_cs`: `∫ f g ≤ √(∫ f²) √(∫ g²)` for nonnegative `f, g` with `f², g²` integrable
(discriminant argument; no `L^p` machinery).
`cs_chain`: the three-factor bound of Step 2 of the Type II theorem:
`∑_i w_i ∑_ψ c_ψ ∫_S F X_{iψ} Y_{iψ} ≤ √XX · √(∑_ψ c_ψ² ∫_S F²) · √(∑_ψ ∫_S ∑_i w_i Y_{iψ}²)`.
-/
open MeasureTheory Finset
noncomputable section
namespace DigitSums.H1.SH.R1Half

lemma int_cs {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun a => f a ^ 2) μ) (hg2 : Integrable (fun a => g a ^ 2) μ) :
    ∫ a, f a * g a ∂μ ≤ Real.sqrt (∫ a, f a ^ 2 ∂μ) * Real.sqrt (∫ a, g a ^ 2 ∂μ) := by
  have hfg : Integrable (fun a => f a * g a) μ := by
    refine ((hf2.add hg2).const_mul (1 / 2 : ℝ)).mono' (hf.mul hg) (Filter.Eventually.of_forall fun a => ?_)
    rw [Real.norm_eq_abs, abs_le]
    simp only [Pi.add_apply]
    constructor <;> nlinarith [sq_nonneg (f a - g a), sq_nonneg (f a + g a)]
  set A := ∫ a, f a ^ 2 ∂μ
  set C := ∫ a, g a ^ 2 ∂μ
  set I := ∫ a, f a * g a ∂μ
  have hA : 0 ≤ A := integral_nonneg fun a => sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun a => sq_nonneg _
  have hq : ∀ x : ℝ, 0 ≤ A * x * x + (-2 * I) * x + C := by
    intro x
    have h0 : 0 ≤ ∫ a, (x * f a - g a) ^ 2 ∂μ := integral_nonneg fun a => sq_nonneg _
    have : ∫ a, (x * f a - g a) ^ 2 ∂μ = A * x * x + (-2 * I) * x + C := by
      have e : ∀ a, (x * f a - g a) ^ 2 = x ^ 2 * f a ^ 2 + (-2 * x) * (f a * g a) + g a ^ 2 := fun a => by ring
      simp_rw [e]
      have i1 : Integrable (fun a => x ^ 2 * f a ^ 2) μ := hf2.const_mul _
      have i2 : Integrable (fun a => (-2 * x) * (f a * g a)) μ := hfg.const_mul _
      have h3 := integral_add (i1.add i2) hg2
      have h4 := integral_add i1 i2
      simp only [Pi.add_apply] at h3 h4
      rw [h3, h4, integral_const_mul, integral_const_mul]
      ring
    linarith
  have hq' : ∀ x : ℝ, 0 ≤ A * (x * x) + (-2 * I) * x + C := fun x => by have := hq x; linarith
  have hd := discrim_le_zero hq'
  unfold discrim at hd
  have hI2 : I ^ 2 ≤ A * C := by nlinarith
  calc I ≤ |I| := le_abs_self _
    _ = Real.sqrt (I ^ 2) := (Real.sqrt_sq_eq_abs I).symm
    _ ≤ Real.sqrt (A * C) := Real.sqrt_le_sqrt hI2
    _ = _ := Real.sqrt_mul hA C

lemma intOn_of_cont {S : Set ℝ} {B : ℝ} (hS : S ⊆ Set.Icc (-B) B) {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f S := (hf.continuousOn.integrableOn_Icc (a := -B) (b := B)).mono_set hS

/-- **Cauchy–Schwarz chain** (Step 2 of the Type II theorem). `S ⊆ [-B, B]` is the `t`-shell. -/
theorem cs_chain {ι κ : Type*} (I : Finset ι) (Ψs : Finset κ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (c : κ → ℝ) (hc : ∀ ψ, 0 ≤ c ψ) {S : Set ℝ} (hSm : MeasurableSet S) {B : ℝ} (hS : S ⊆ Set.Icc (-B) B)
    (Fw : ℝ → ℝ) (hFc : Continuous Fw) (hF0 : ∀ t, 0 ≤ Fw t)
    (X Y : ι → κ → ℝ → ℝ) (hXc : ∀ i ψ, Continuous (X i ψ)) (hYc : ∀ i ψ, Continuous (Y i ψ))
    (hX0 : ∀ i ψ t, 0 ≤ X i ψ t) (hY0 : ∀ i ψ t, 0 ≤ Y i ψ t)
    (XX : ℝ) (hXX : ∀ ψ ∈ Ψs, ∀ t ∈ S, ∑ i ∈ I, w i * X i ψ t ^ 2 ≤ XX) :
    ∑ i ∈ I, w i * ∑ ψ ∈ Ψs, c ψ * ∫ t in S, Fw t * X i ψ t * Y i ψ t
      ≤ Real.sqrt XX * Real.sqrt (∑ ψ ∈ Ψs, c ψ ^ 2 * ∫ t in S, Fw t ^ 2) *
        Real.sqrt (∑ ψ ∈ Ψs, ∫ t in S, ∑ i ∈ I, w i * Y i ψ t ^ 2) := by
  set Yp : κ → ℝ → ℝ := fun ψ t => Real.sqrt (∑ i ∈ I, w i * Y i ψ t ^ 2) with hYp
  have hYpc : ∀ ψ, Continuous (Yp ψ) := fun ψ =>
    Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => continuous_const.mul ((hYc i ψ).pow 2))
  have hYp2 : ∀ ψ t, Yp ψ t ^ 2 = ∑ i ∈ I, w i * Y i ψ t ^ 2 := fun ψ t =>
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have hint : ∀ {f : ℝ → ℝ}, Continuous f → IntegrableOn f S := fun hf => intOn_of_cont hS hf
  have hFY : ∀ ψ, Integrable (fun t => Fw t * Yp ψ t) (volume.restrict S) := fun ψ => hint (hFc.mul (hYpc ψ))
  have hF2 : Integrable (fun t => Fw t ^ 2) (volume.restrict S) := hint (hFc.pow 2)
  have hY2 : ∀ ψ, Integrable (fun t => Yp ψ t ^ 2) (volume.restrict S) := fun ψ => hint ((hYpc ψ).pow 2)
  have hterm : ∀ i ψ, Integrable (fun t => w i * (Fw t * X i ψ t * Y i ψ t)) (volume.restrict S) := fun i ψ =>
    hint (continuous_const.mul ((hFc.mul (hXc i ψ)).mul (hYc i ψ)))
  -- Step A: interchange
  have eA : ∑ i ∈ I, w i * ∑ ψ ∈ Ψs, c ψ * ∫ t in S, Fw t * X i ψ t * Y i ψ t
      = ∑ ψ ∈ Ψs, c ψ * ∫ t in S, ∑ i ∈ I, w i * (Fw t * X i ψ t * Y i ψ t) := by
    have : ∀ i ψ, w i * (c ψ * ∫ t in S, Fw t * X i ψ t * Y i ψ t)
        = c ψ * ∫ t in S, w i * (Fw t * X i ψ t * Y i ψ t) := fun i ψ => by
      rw [integral_const_mul]; ring
    simp_rw [Finset.mul_sum, this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [← Finset.mul_sum, integral_finsetSum _ fun i _ => hterm i ψ]
  rw [eA]
  -- Step B: pointwise bound
  have hpt : ∀ ψ ∈ Ψs, ∀ t ∈ S, ∑ i ∈ I, w i * (Fw t * X i ψ t * Y i ψ t) ≤ Fw t * (Real.sqrt XX * Yp ψ t) := by
    intro ψ hψ t ht
    have h1 : ∑ i ∈ I, w i * (X i ψ t * Y i ψ t) ≤ Real.sqrt (∑ i ∈ I, w i * X i ψ t ^ 2) * Yp ψ t := by
      have := Real.sum_mul_le_sqrt_mul_sqrt I (fun i => Real.sqrt (w i) * X i ψ t) (fun i => Real.sqrt (w i) * Y i ψ t)
      have e2 : ∀ i, Real.sqrt (w i) * X i ψ t * (Real.sqrt (w i) * Y i ψ t) = w i * (X i ψ t * Y i ψ t) := fun i => by
        have := Real.mul_self_sqrt (hw i)
        calc Real.sqrt (w i) * X i ψ t * (Real.sqrt (w i) * Y i ψ t) = (Real.sqrt (w i) * Real.sqrt (w i)) * (X i ψ t * Y i ψ t) := by ring
          _ = _ := by rw [this]
      have e3 : ∀ (Z : ι → ℝ), ∑ i ∈ I, (Real.sqrt (w i) * Z i) ^ 2 = ∑ i ∈ I, w i * Z i ^ 2 := fun Z =>
        Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hw i)]
      simp only [e2, e3] at this
      exact this
    have h2 : Real.sqrt (∑ i ∈ I, w i * X i ψ t ^ 2) ≤ Real.sqrt XX := Real.sqrt_le_sqrt (hXX ψ hψ t ht)
    have h3 : ∑ i ∈ I, w i * (X i ψ t * Y i ψ t) ≤ Real.sqrt XX * Yp ψ t :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
    have e4 : ∑ i ∈ I, w i * (Fw t * X i ψ t * Y i ψ t) = Fw t * ∑ i ∈ I, w i * (X i ψ t * Y i ψ t) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e4]
    exact mul_le_mul_of_nonneg_left h3 (hF0 t)
  have hB : ∀ ψ ∈ Ψs, ∫ t in S, ∑ i ∈ I, w i * (Fw t * X i ψ t * Y i ψ t)
      ≤ Real.sqrt XX * ∫ t in S, Fw t * Yp ψ t := by
    intro ψ hψ
    have : ∫ t in S, Fw t * (Real.sqrt XX * Yp ψ t) = Real.sqrt XX * ∫ t in S, Fw t * Yp ψ t := by
      rw [← integral_const_mul]; congr 1; ext t; ring
    rw [← this]
    refine setIntegral_mono_on (integrable_finsetSum _ fun i _ => hterm i ψ) ?_ hSm (hpt ψ hψ)
    have := (hFY ψ).const_mul (Real.sqrt XX)
    refine this.congr (Filter.Eventually.of_forall fun t => ?_)
    simp only; ring
  -- Step C: Cauchy–Schwarz in t, then in ψ
  have hC : ∀ ψ ∈ Ψs, ∫ t in S, Fw t * Yp ψ t
      ≤ Real.sqrt (∫ t in S, Fw t ^ 2) * Real.sqrt (∫ t in S, ∑ i ∈ I, w i * Y i ψ t ^ 2) := by
    intro ψ _
    have := int_cs (μ := volume.restrict S) hFc.aestronglyMeasurable (hYpc ψ).aestronglyMeasurable hF2 (hY2 ψ)
    simp_rw [hYp2] at this
    exact this
  calc ∑ ψ ∈ Ψs, c ψ * ∫ t in S, ∑ i ∈ I, w i * (Fw t * X i ψ t * Y i ψ t)
      ≤ ∑ ψ ∈ Ψs, c ψ * (Real.sqrt XX * (Real.sqrt (∫ t in S, Fw t ^ 2) * Real.sqrt (∫ t in S, ∑ i ∈ I, w i * Y i ψ t ^ 2))) := by
        refine Finset.sum_le_sum fun ψ hψ => mul_le_mul_of_nonneg_left ((hB ψ hψ).trans ?_) (hc ψ)
        exact mul_le_mul_of_nonneg_left (hC ψ hψ) (Real.sqrt_nonneg _)
    _ = Real.sqrt XX * ∑ ψ ∈ Ψs, (c ψ * Real.sqrt (∫ t in S, Fw t ^ 2)) * Real.sqrt (∫ t in S, ∑ i ∈ I, w i * Y i ψ t ^ 2) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ψ _ => by ring
    _ ≤ Real.sqrt XX * (Real.sqrt (∑ ψ ∈ Ψs, (c ψ * Real.sqrt (∫ t in S, Fw t ^ 2)) ^ 2) *
          Real.sqrt (∑ ψ ∈ Ψs, (Real.sqrt (∫ t in S, ∑ i ∈ I, w i * Y i ψ t ^ 2)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (Real.sqrt_nonneg _)
    _ = _ := by
        have e5 : ∑ ψ ∈ Ψs, (c ψ * Real.sqrt (∫ t in S, Fw t ^ 2)) ^ 2 = ∑ ψ ∈ Ψs, c ψ ^ 2 * ∫ t in S, Fw t ^ 2 :=
          Finset.sum_congr rfl fun ψ _ => by
            rw [mul_pow, Real.sq_sqrt (setIntegral_nonneg hSm fun t _ => sq_nonneg _)]
        have e6 : ∑ ψ ∈ Ψs, (Real.sqrt (∫ t in S, ∑ i ∈ I, w i * Y i ψ t ^ 2)) ^ 2 = ∑ ψ ∈ Ψs, ∫ t in S, ∑ i ∈ I, w i * Y i ψ t ^ 2 :=
          Finset.sum_congr rfl fun ψ _ => Real.sq_sqrt (setIntegral_nonneg hSm fun t _ =>
            Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _))
        rw [e5, e6]; ring

end DigitSums.H1.SH.R1Half
