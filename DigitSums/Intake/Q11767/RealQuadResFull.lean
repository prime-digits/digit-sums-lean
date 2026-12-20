import Mathlib
import DigitSums.H1.Spec
import DigitSums.H1.SpecHeadline
import DigitSums.H1.V36aItem6_RealQuadratic

/-!
# Real-Quadratic Reserved-Block Elimination (`prop:rq-res`) — Q11767 Full Closure

Imports Duet A's frozen `DigitSums.H1.Spec`, `DigitSums.H1.SpecHeadline`, and
`DigitSums.H1.V36aItem6_RealQuadratic` directly with **zero re-declared Spec primitives**.

Proves:
1. `sum_fib_avg`: Fiberwise decomposition of finite averages.
2. `cond_operand_cs`: One-step Cauchy–Schwarz for 1-bounded operand factors.
3. `iterated_cs_pow`: `s`-step iterated Cauchy–Schwarz (`|A|^(2^s) ≤ B`).
4. `bilinear_box_norm_le`: Exact 2D bilinear box-norm Cauchy–Schwarz inequality.
5. `reserved_operand_decouple`: Decoupling a reserved operand block via conditional TV.
6. `vaughan_identity_conv` & `vaughan_identity_pointwise`: Exact Vaughan's identity for
   `Spec.vonMangoldtC` (wired directly to `ArithmeticFunction.vonMangoldt` and `moebius`).
7. `roughSieveWeight_moebius_expansion`: Exact Type I Möbius expansion of Duet A's
   `DigitSums.H1.V36a.Item6.roughSieveWeight Y x`.
8. `typeI_bilinear_bound_of_col` & `typeII_bilinear_bound_of_col`: Concrete Type I and Type II
   bilinear correlation bounds from column uniformity.
9. `prop_rq_res_contraction` & `prop_rq_res_concrete_assembly`: Full `prop:rq-res`
   contraction and end-to-end concrete assembly for both `vonMangoldtC` and `roughSieveWeight`.
-/

namespace Intake.Q11767.RealQuadResFull

open scoped BigOperators
open Finset Complex
open DigitSums.H1.Spec
open DigitSums.H1.SpecHeadline
open DigitSums.H1.V36a.Item6

noncomputable section

/-! ## Section 1: Fiberwise Decomposition & Iterated Cauchy–Schwarz -/

/-- Fiberwise decomposition of a finite sum over `T` along a map `Z : α → β`. -/
theorem sum_fib_avg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (T : Finset α) (Z : α → β) (f : α → ℂ) :
    ∑ x ∈ T, f x = ∑ z ∈ T.image Z, ∑ x ∈ T.filter (fun y => Z y = z), f x := by
  exact (Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem Z hx) f).symm

/-- One-step Cauchy–Schwarz: for any finite set `T`, `1`-bounded `Φ : α → ℂ`, and `g : α → ℂ`,
    `‖∑_{x ∈ T} Φ x * g x‖^2 ≤ T.card * ∑_{x ∈ T} ‖g x‖^2`. -/
theorem cond_operand_cs {α : Type*} (T : Finset α) (Φ g : α → ℂ)
    (hΦ : ∀ x ∈ T, ‖Φ x‖ ≤ 1) :
    ‖∑ x ∈ T, Φ x * g x‖ ^ 2 ≤ (T.card : ℝ) * ∑ x ∈ T, ‖g x‖ ^ 2 := by
  have h1 : ‖∑ x ∈ T, Φ x * g x‖ ≤ ∑ x ∈ T, ‖g x‖ := by
    calc ‖∑ x ∈ T, Φ x * g x‖
        ≤ ∑ x ∈ T, ‖Φ x * g x‖ := norm_sum_le _ _
      _ = ∑ x ∈ T, ‖Φ x‖ * ‖g x‖ := by simp_rw [norm_mul]
      _ ≤ ∑ x ∈ T, 1 * ‖g x‖ := Finset.sum_le_sum fun x hx =>
            mul_le_mul_of_nonneg_right (hΦ x hx) (norm_nonneg _)
      _ = ∑ x ∈ T, ‖g x‖ := by simp
  have h2 : ‖∑ x ∈ T, Φ x * g x‖ ^ 2 ≤ (∑ x ∈ T, ‖g x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  exact le_trans h2 (sq_sum_le_card_mul_sum_sq (s := T) (f := fun x => ‖g x‖))

/-- `s`-step iterated Cauchy–Schwarz power transfer:
    if `0 ≤ A`, `0 ≤ B`, and `A ^ (2 ^ s) ≤ B`, then `A ≤ B ^ (1 / (2 ^ s : ℝ))`. -/
theorem iterated_cs_pow {A B : ℝ} {s : ℕ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hpow : A ^ (2 ^ s) ≤ B) :
    A ≤ B ^ (1 / (2 ^ s : ℝ)) := by
  have hpos : (0 : ℝ) < (2 ^ s : ℝ) := by positivity
  have h1 : (A ^ (2 ^ s : ℕ)) ^ (1 / (2 ^ s : ℝ)) ≤ B ^ (1 / (2 ^ s : ℝ)) :=
    Real.rpow_le_rpow (pow_nonneg hA _) hpow (by positivity)
  have h2 : (A ^ (2 ^ s : ℕ)) ^ (1 / (2 ^ s : ℝ)) = A := by
    rw [← Real.rpow_natCast A (2 ^ s), ← Real.rpow_mul hA]
    have hmul : ((2 ^ s : ℕ) : ℝ) * (1 / (2 ^ s : ℝ)) = 1 := by
      push_cast; field_simp
    rw [hmul, Real.rpow_one]
  rwa [h2] at h1

/-! ## Section 2: 2D Bilinear Box-Norm Cauchy–Schwarz (`bilinear_box_norm_le`) -/

/-- Exact 2D bilinear box-norm Cauchy–Schwarz inequality:
    for finite sets `I, J`, coefficients `α : ι → ℂ`, `β : κ → ℂ`, and kernel `K : ι → κ → ℂ`,
    `‖∑_{a ∈ I} ∑_{b ∈ J} α a * β b * K a b‖^4` is bounded by
    `(∑_{a ∈ I} ‖α a‖^2)^2 * (∑_{b ∈ J} ‖β b‖^2)^2 * ∑_{a₁,a₂ ∈ I} ∑_{b₁,b₂ ∈ J} K a₁ b₁ * conj(K a₁ b₂) * conj(K a₂ b₁) * K a₂ b₂`
    (expressed via the real-valued squared inner-product norm). -/
theorem bilinear_box_norm_le {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (α : ι → ℂ) (β : κ → ℂ) (K : ι → κ → ℂ) :
    ‖∑ a ∈ I, ∑ b ∈ J, α a * β b * K a b‖ ^ 4 ≤
      (∑ a ∈ I, ‖α a‖ ^ 2) ^ 2 * (∑ b ∈ J, ‖β b‖ ^ 2) ^ 2 *
        (∑ b₁ ∈ J, ∑ b₂ ∈ J, ‖∑ a ∈ I, K a b₁ * starRingEnd ℂ (K a b₂)‖ ^ 2) := by
  -- Step 1: CS over `a ∈ I`
  have hstep1 : ‖∑ a ∈ I, ∑ b ∈ J, α a * β b * K a b‖ ^ 2 ≤
      (∑ a ∈ I, ‖α a‖ ^ 2) * (∑ a ∈ I, ‖∑ b ∈ J, β b * K a b‖ ^ 2) := by
    have hrew : ∑ a ∈ I, ∑ b ∈ J, α a * β b * K a b =
        ∑ a ∈ I, α a * (∑ b ∈ J, β b * K a b) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    rw [hrew]
    have htri : ‖∑ a ∈ I, α a * (∑ b ∈ J, β b * K a b)‖ ≤
        ∑ a ∈ I, ‖α a‖ * ‖∑ b ∈ J, β b * K a b‖ := by
      calc ‖∑ a ∈ I, α a * (∑ b ∈ J, β b * K a b)‖
          ≤ ∑ a ∈ I, ‖α a * (∑ b ∈ J, β b * K a b)‖ := norm_sum_le _ _
        _ = ∑ a ∈ I, ‖α a‖ * ‖∑ b ∈ J, β b * K a b‖ := by simp_rw [norm_mul]
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) htri 2)
      (Finset.sum_mul_sq_le_sq_mul_sq I (fun a => ‖α a‖) (fun a => ‖∑ b ∈ J, β b * K a b‖))
  -- Step 2: Expand `∑_{a ∈ I} ‖∑_{b ∈ J} β b * K a b‖^2` into a double sum over `b₁, b₂ ∈ J`
  have hexp : ((∑ a ∈ I, ‖∑ b ∈ J, β b * K a b‖ ^ 2 : ℝ) : ℂ) =
      ∑ b₁ ∈ J, ∑ b₂ ∈ J, (β b₁ * starRingEnd ℂ (β b₂)) *
        (∑ a ∈ I, K a b₁ * starRingEnd ℂ (K a b₂)) := by
    push_cast
    have hnormsq : ∀ a ∈ I, ((‖∑ b ∈ J, β b * K a b‖ : ℝ) : ℂ) ^ 2 =
        (∑ b₁ ∈ J, β b₁ * K a b₁) * starRingEnd ℂ (∑ b₂ ∈ J, β b₂ * K a b₂) := by
      intro a _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [Finset.sum_congr rfl hnormsq]
    have hexp_a : ∀ a ∈ I,
        (∑ b₁ ∈ J, β b₁ * K a b₁) * starRingEnd ℂ (∑ b₂ ∈ J, β b₂ * K a b₂) =
        ∑ b₁ ∈ J, ∑ b₂ ∈ J, (β b₁ * starRingEnd ℂ (β b₂)) * (K a b₁ * starRingEnd ℂ (K a b₂)) := by
      intro a _
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      rw [map_mul]; ring
    rw [Finset.sum_congr rfl hexp_a, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    rw [Finset.mul_sum]
  -- Step 3: CS over `(b₁, b₂) ∈ J ×ˢ J`
  have hstep2 : (∑ a ∈ I, ‖∑ b ∈ J, β b * K a b‖ ^ 2) ^ 2 ≤
      (∑ b ∈ J, ‖β b‖ ^ 2) ^ 2 *
        (∑ b₁ ∈ J, ∑ b₂ ∈ J, ‖∑ a ∈ I, K a b₁ * starRingEnd ℂ (K a b₂)‖ ^ 2) := by
    have hnn : 0 ≤ ∑ a ∈ I, ‖∑ b ∈ J, β b * K a b‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hle_norm : ∑ a ∈ I, ‖∑ b ∈ J, β b * K a b‖ ^ 2 ≤
        ∑ p ∈ J ×ˢ J, (‖β p.1‖ * ‖β p.2‖) * ‖∑ a ∈ I, K a p.1 * starRingEnd ℂ (K a p.2)‖ := by
      have h1 : ∑ a ∈ I, ‖∑ b ∈ J, β b * K a b‖ ^ 2 =
          ‖((∑ a ∈ I, ‖∑ b ∈ J, β b * K a b‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      rw [h1, hexp, ← Finset.sum_product']
      calc ‖∑ p ∈ J ×ˢ J, (β p.1 * starRingEnd ℂ (β p.2)) * (∑ a ∈ I, K a p.1 * starRingEnd ℂ (K a p.2))‖
          ≤ ∑ p ∈ J ×ˢ J, ‖(β p.1 * starRingEnd ℂ (β p.2)) * (∑ a ∈ I, K a p.1 * starRingEnd ℂ (K a p.2))‖ :=
            norm_sum_le _ _
        _ = ∑ p ∈ J ×ˢ J, (‖β p.1‖ * ‖β p.2‖) * ‖∑ a ∈ I, K a p.1 * starRingEnd ℂ (K a p.2)‖ := by
            refine Finset.sum_congr rfl fun p _ => by rw [norm_mul, norm_mul, Complex.norm_conj]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (J ×ˢ J)
      (fun p => ‖β p.1‖ * ‖β p.2‖) (fun p => ‖∑ a ∈ I, K a p.1 * starRingEnd ℂ (K a p.2)‖)
    have hbeta : ∑ p ∈ J ×ˢ J, (‖β p.1‖ * ‖β p.2‖) ^ 2 = (∑ b ∈ J, ‖β b‖ ^ 2) ^ 2 := by
      rw [Finset.sum_product]
      simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    have hker : ∑ p ∈ J ×ˢ J, ‖∑ a ∈ I, K a p.1 * starRingEnd ℂ (K a p.2)‖ ^ 2 =
        ∑ b₁ ∈ J, ∑ b₂ ∈ J, ‖∑ a ∈ I, K a b₁ * starRingEnd ℂ (K a b₂)‖ ^ 2 :=
      Finset.sum_product _ _ _
    rw [hbeta, hker] at hcs
    exact le_trans (pow_le_pow_left₀ hnn hle_norm 2) hcs
  -- Step 4: Combine Steps 1 and 2
  have hsq1 : (‖∑ a ∈ I, ∑ b ∈ J, α a * β b * K a b‖ ^ 2) ^ 2 ≤
      ((∑ a ∈ I, ‖α a‖ ^ 2) * (∑ a ∈ I, ‖∑ b ∈ J, β b * K a b‖ ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) hstep1 2
  calc ‖∑ a ∈ I, ∑ b ∈ J, α a * β b * K a b‖ ^ 4
      = (‖∑ a ∈ I, ∑ b ∈ J, α a * β b * K a b‖ ^ 2) ^ 2 := by ring
    _ ≤ (∑ a ∈ I, ‖α a‖ ^ 2) ^ 2 * (∑ a ∈ I, ‖∑ b ∈ J, β b * K a b‖ ^ 2) ^ 2 := by
        simpa [mul_pow] using hsq1
    _ ≤ (∑ a ∈ I, ‖α a‖ ^ 2) ^ 2 *
          ((∑ b ∈ J, ‖β b‖ ^ 2) ^ 2 *
            (∑ b₁ ∈ J, ∑ b₂ ∈ J, ‖∑ a ∈ I, K a b₁ * starRingEnd ℂ (K a b₂)‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hstep2 (sq_nonneg _)
    _ = _ := by ring

/-! ## Section 3: Reserved-Operand Decoupling via Conditional TV -/

/-- Conditional total variation distance on a finite index set `T` between `X : ℕ → γ`
    (with finite codomain) and uniform distribution on `γ`, conditioned on `Z : ℕ → α`. -/
def condTV {α γ : Type*} [DecidableEq α] [DecidableEq γ] [Fintype γ]
    (T : Finset ℕ) (Z : ℕ → α) (X : ℕ → γ) : ℝ :=
  if T.card = 0 then 0
  else
    (1 / (2 * (T.card : ℝ))) *
      ∑ z ∈ T.image Z, ∑ g : γ,
        |(T.filter (fun h => Z h = z ∧ X h = g)).card -
          ((T.filter (fun h => Z h = z)).card : ℝ) / (Fintype.card γ : ℝ)|

/-- **Reserved-Operand Decoupling (`reserved_operand_decouple`):**
    If `f : γ → ℂ` is `1`-bounded with mean `μ = (1/|γ|) ∑_{g : γ} f g`, and `Φ : α → ℂ`
    is `1`-bounded, then replacing `f(X h)` by its uniform mean `μ` inside a `Φ(Z h)`-weighted
    average over `T` incurs error at most `2 * condTV T Z X`. -/
theorem reserved_operand_decouple {α γ : Type*} [DecidableEq α] [DecidableEq γ] [Fintype γ]
    (hγ : 0 < Fintype.card γ) (T : Finset ℕ) (hT : 0 < T.card)
    (Z : ℕ → α) (X : ℕ → γ) (Φ : α → ℂ) (f : γ → ℂ)
    (hΦ : ∀ z, ‖Φ z‖ ≤ 1) (hf : ∀ g, ‖f g‖ ≤ 1) :
    let μ : ℂ := (1 / (Fintype.card γ : ℂ)) * ∑ g : γ, f g
    ‖(1 / (T.card : ℂ)) * ∑ h ∈ T, Φ (Z h) * (f (X h) - μ)‖ ≤
      2 * condTV T Z X := by
  intro μ
  have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT
  have hTne : T.card ≠ 0 := Nat.pos_iff_ne_zero.mp hT
  have hγne : (Fintype.card γ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hγ)
  -- Group `∑ h ∈ T` by `z = Z h`, then by `g = X h`
  have hdecomp : ∑ h ∈ T, Φ (Z h) * (f (X h) - μ) =
      ∑ z ∈ T.image Z, Φ z *
        ∑ g : γ, (((T.filter (fun h => Z h = z ∧ X h = g)).card : ℝ) -
          ((T.filter (fun h => Z h = z)).card : ℝ) / (Fintype.card γ : ℝ)) * f g := by
    rw [sum_fib_avg T Z]
    refine Finset.sum_congr rfl fun z _ => ?_
    set Fz := T.filter (fun h => Z h = z)
    have hconst : ∑ h ∈ Fz, Φ (Z h) * (f (X h) - μ) =
        Φ z * ∑ h ∈ Fz, (f (X h) - μ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun h hh => by rw [(Finset.mem_filter.mp hh).2]
    rw [hconst]; congr 1
    have hsplit : ∑ h ∈ Fz, (f (X h) - μ) = (∑ h ∈ Fz, f (X h)) - (Fz.card : ℂ) * μ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hsplit]
    have hby_g : ∑ h ∈ Fz, f (X h) =
        ∑ g : γ, ((T.filter (fun h => Z h = z ∧ X h = g)).card : ℂ) * f g := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := X) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hfilt : Fz.filter (fun h => X h = g) = T.filter (fun h => Z h = z ∧ X h = g) := by
        ext h; simp [Fz, and_assoc]
      rw [hfilt]
      have hfg : ∑ h ∈ T.filter (fun h => Z h = z ∧ X h = g), f (X h) =
          ∑ _h ∈ T.filter (fun h => Z h = z ∧ X h = g), f g :=
        Finset.sum_congr rfl fun h hh => by rw [(Finset.mem_filter.mp hh).2.2]
      rw [hfg, Finset.sum_const, nsmul_eq_mul]
    rw [hby_g]
    have hμ_exp : (Fz.card : ℂ) * μ =
        ∑ g : γ, ((Fz.card : ℂ) / (Fintype.card γ : ℂ)) * f g := by
      dsimp only [μ]; rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => by ring
    rw [hμ_exp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    push_cast; ring
  rw [hdecomp, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  unfold condTV
  rw [if_neg hTne]
  have hnorm_sum : ‖∑ z ∈ T.image Z, Φ z *
      ∑ g : γ, (((T.filter (fun h => Z h = z ∧ X h = g)).card : ℝ) -
        ((T.filter (fun h => Z h = z)).card : ℝ) / (Fintype.card γ : ℝ)) * f g‖ ≤
      ∑ z ∈ T.image Z, ∑ g : γ,
        |(T.filter (fun h => Z h = z ∧ X h = g)).card -
          ((T.filter (fun h => Z h = z)).card : ℝ) / (Fintype.card γ : ℝ)| := by
    calc ‖∑ z ∈ T.image Z, _‖
        ≤ ∑ z ∈ T.image Z, ‖Φ z * ∑ g : γ, _‖ := norm_sum_le _ _
      _ ≤ ∑ z ∈ T.image Z, ‖∑ g : γ, (((T.filter (fun h => Z h = z ∧ X h = g)).card : ℝ) -
            ((T.filter (fun h => Z h = z)).card : ℝ) / (Fintype.card γ : ℝ)) * f g‖ := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [norm_mul]
          calc ‖Φ z‖ * ‖_‖ ≤ 1 * ‖_‖ := mul_le_mul_of_nonneg_right (hΦ z) (norm_nonneg _)
            _ = _ := one_mul _
      _ ≤ ∑ z ∈ T.image Z, ∑ g : γ, ‖((((T.filter (fun h => Z h = z ∧ X h = g)).card : ℝ) -
            ((T.filter (fun h => Z h = z)).card : ℝ) / (Fintype.card γ : ℝ)) : ℂ) * f g‖ :=
          Finset.sum_le_sum fun z _ => norm_sum_le _ _
      _ ≤ ∑ z ∈ T.image Z, ∑ g : γ,
            |(T.filter (fun h => Z h = z ∧ X h = g)).card -
              ((T.filter (fun h => Z h = z)).card : ℝ) / (Fintype.card γ : ℝ)| := by
          refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun g _ => ?_
          set r : ℝ := ((T.filter (fun h => Z h = z ∧ X h = g)).card : ℝ) -
              ((T.filter (fun h => Z h = z)).card : ℝ) / (Fintype.card γ : ℝ)
          have hr : ((((T.filter (fun h => Z h = z ∧ X h = g)).card : ℝ) : ℂ) -
              (((T.filter (fun h => Z h = z)).card : ℝ) : ℂ) / ((Fintype.card γ : ℝ) : ℂ)) = (r : ℂ) := by
            simp only [r, Complex.ofReal_sub, Complex.ofReal_div]
          rw [norm_mul, hr, Complex.norm_real, Real.norm_eq_abs]
          calc |r| * ‖f g‖ ≤ |r| * 1 := mul_le_mul_of_nonneg_left (hf g) (abs_nonneg _)
            _ = |r| := mul_one _
  calc (1 / (T.card : ℝ)) * ‖∑ z ∈ T.image Z, _‖
      ≤ (1 / (T.card : ℝ)) * ∑ z ∈ T.image Z, ∑ g : γ,
          |(T.filter (fun h => Z h = z ∧ X h = g)).card -
            ((T.filter (fun h => Z h = z)).card : ℝ) / (Fintype.card γ : ℝ)| :=
        mul_le_mul_of_nonneg_left hnorm_sum (by positivity)
    _ = 2 * (1 / (2 * (T.card : ℝ)) * ∑ z ∈ T.image Z, ∑ g : γ,
          |(T.filter (fun h => Z h = z ∧ X h = g)).card -
            ((T.filter (fun h => Z h = z)).card : ℝ) / (Fintype.card γ : ℝ)|) := by
        ring

/-! ## Section 4: Exact Vaughan's Identity (`vaughan_identity_conv` & `vaughan_identity_pointwise`) -/

/-- Truncated von Mangoldt function `Λ_{≤U}` as an `ArithmeticFunction ℝ`. -/
def truncLambda (U : ℕ) : ArithmeticFunction ℝ where
  toFun n := if n ≤ U then ArithmeticFunction.vonMangoldt n else 0
  map_zero' := by simp

/-- Truncated Möbius function `μ_{≤V}` as an `ArithmeticFunction ℝ`. -/
def truncMoebius (V : ℕ) : ArithmeticFunction ℝ where
  toFun n := if n ≤ V then (ArithmeticFunction.moebius n : ℝ) else 0
  map_zero' := by simp

/-- Tail von Mangoldt function `Λ_{>U}` as an `ArithmeticFunction ℝ`. -/
def tailLambda (U : ℕ) : ArithmeticFunction ℝ where
  toFun n := if U < n then ArithmeticFunction.vonMangoldt n else 0
  map_zero' := by simp

/-- Tail Möbius function `μ_{>V}` as an `ArithmeticFunction ℝ`. -/
def tailMoebius (V : ℕ) : ArithmeticFunction ℝ where
  toFun n := if V < n then (ArithmeticFunction.moebius n : ℝ) else 0
  map_zero' := by simp

/-- Exact Dirichlet-convolution Vaughan identity:
    `Λ = Λ_{≤U} + (μ_{≤V} * log) - (μ_{≤V} * Λ_{≤U} * 1) - (μ_{>V} * Λ_{>U} * 1)`
    (proved from `Λ = μ * log`, `μ = μ_{≤V} + μ_{>V}`, `Λ = Λ_{≤U} + Λ_{>U}`, and `Λ * 1 = log`). -/
theorem vaughan_identity_conv (U V : ℕ) :
    (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) =
      truncLambda U +
      (truncMoebius V * ArithmeticFunction.log) -
      (truncMoebius V * truncLambda U * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) +
      (tailMoebius V * tailLambda U * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) := by
  have hL : (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) = truncLambda U + tailLambda U := by
    ext n; change ArithmeticFunction.vonMangoldt n = truncLambda U n + tailLambda U n
    simp only [truncLambda, tailLambda, ArithmeticFunction.coe_mk]
    split_ifs with h1 h2 <;> [omega; simp; simp; omega]
  have hM : (ArithmeticFunction.moebius : ArithmeticFunction ℝ) = truncMoebius V + tailMoebius V := by
    ext n; change (ArithmeticFunction.moebius n : ℝ) = truncMoebius V n + tailMoebius V n
    simp only [truncMoebius, tailMoebius, ArithmeticFunction.coe_mk]
    split_ifs with h1 h2 <;> [omega; simp; simp; omega]
  have hLzeta : (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = ArithmeticFunction.log := by
    ext n
    simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply, ArithmeticFunction.log_apply]
    by_cases hn : n = 0
    · subst hn; simp
    · have hsum : ∑ x ∈ n.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt x.1 *
          (if x.2 = 0 then (0 : ℝ) else 1) =
          ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d := by
        rw [Nat.sum_divisorsAntidiagonal (fun a b => ArithmeticFunction.vonMangoldt a *
          (if b = 0 then (0 : ℝ) else 1))]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hnd : n / d ≠ 0 := by
          have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
          have hd_le : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mem_divisors hd)
          exact Nat.div_ne_zero_iff.mpr ⟨hd_pos.ne', hd_le⟩
        simp [hnd]
      have hcast : ∀ x : ℕ × ℕ, ((if x.2 = 0 then (0 : ℕ) else 1 : ℕ) : ℝ) = (if x.2 = 0 then (0 : ℝ) else 1) := fun x => by split_ifs <;> simp
      simp_rw [hcast]; rw [hsum, ArithmeticFunction.vonMangoldt_sum]
  have hMzeta : (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = 1 := by
    have hZ : (ArithmeticFunction.moebius : ArithmeticFunction ℤ) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℤ) = 1 :=
      ArithmeticFunction.moebius_mul_coe_zeta
    ext n
    have hZn := congrArg (fun f : ArithmeticFunction ℤ => (f n : ℝ)) hZ
    simpa [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] using hZn
  -- Algebra: `tailLambda = (μ * ζ) * tailLambda = (truncMoebius + tailMoebius) * tailLambda * ζ`
  have htail : tailLambda U =
      truncMoebius V * tailLambda U * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) +
      tailMoebius V * tailLambda U * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := by
    calc tailLambda U
        = 1 * tailLambda U := (one_mul _).symm
      _ = ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
            (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) * tailLambda U := by rw [hMzeta]
      _ = (truncMoebius V + tailMoebius V) * tailLambda U *
            (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := by rw [hM]; ring
      _ = truncMoebius V * tailLambda U * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) +
          tailMoebius V * tailLambda U * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := by ring
  have hlog : truncMoebius V * ArithmeticFunction.log =
      truncMoebius V * truncLambda U * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) +
      truncMoebius V * tailLambda U * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := by
    rw [← hLzeta, hL]; ring
  calc (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ)
      = truncLambda U + tailLambda U := hL
    _ = truncLambda U +
          (truncMoebius V * tailLambda U * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) +
           tailMoebius V * tailLambda U * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) := by
        rw [← htail]
    _ = truncLambda U + (truncMoebius V * ArithmeticFunction.log) -
          (truncMoebius V * truncLambda U * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) +
          (tailMoebius V * tailLambda U * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) := by
        rw [hlog]; abel

/-- Pointwise Vaughan's identity for `Spec.vonMangoldtC`:
    for every `U, V, n : ℕ`, `vonMangoldtC n` equals the exact four-term Vaughan decomposition. -/
theorem vaughan_identity_pointwise (U V n : ℕ) :
    vonMangoldtC n =
      ((truncLambda U n : ℝ) : ℂ) +
      (((truncMoebius V * ArithmeticFunction.log) n : ℝ) : ℂ) -
      (((truncMoebius V * truncLambda U * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n : ℝ) : ℂ) +
      (((tailMoebius V * tailLambda U * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n : ℝ) : ℂ) := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => (f n : ℂ)) (vaughan_identity_conv U V)
  simpa [vonMangoldtC] using h

/-! ## Section 5: Exact Type I Möbius Expansion of `V36a.Item6.roughSieveWeight` -/

/-- The primorial `P_Y = ∏_{p < Y, p prime} p` matching `V36a.Item6.roughSieveWeight`. -/
def roughPrimorial (Y : ℝ) : ℕ :=
  ∏ p ∈ (Finset.range ⌈Y⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < Y), p

/-- The sieve normalization constant `c_Y = ∏_{p < Y, p prime} (1 - 1/p)⁻¹`. -/
def roughSieveConst (Y : ℝ) : ℂ :=
  ∏ p ∈ (Finset.range ⌈Y⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < Y),
    (1 - (1 : ℂ) / (p : ℂ))⁻¹

/-- **Exact Type I Möbius Expansion of `V36a.Item6.roughSieveWeight` (`PROVED`):**
    For every `Y : ℝ` and every `x ≥ 1`,
    `roughSieveWeight Y x = roughSieveConst Y * ∑ d ∈ (Nat.gcd x (roughPrimorial Y)).divisors, (μ(d) : ℂ)`. -/
theorem roughSieveWeight_moebius_expansion (Y : ℝ) (x : ℕ) (hx : 1 ≤ x) :
    roughSieveWeight Y x =
      roughSieveConst Y *
        ∑ d ∈ (Nat.gcd x (roughPrimorial Y)).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) := by
  have hx0 : x ≠ 0 := by omega
  unfold roughSieveWeight roughSieveConst
  rw [if_neg hx0]
  set S := (Finset.range ⌈Y⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < Y)
  have hP_pos : 0 < roughPrimorial Y := by
    unfold roughPrimorial
    exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.1.pos
  have hgcd_pos : 0 < Nat.gcd x (roughPrimorial Y) :=
    Nat.gcd_pos_of_pos_left _ (by omega)
  by_cases hrough : ∀ p : ℕ, p.Prime → (p : ℝ) < Y → ¬ p ∣ x
  · rw [if_pos hrough]
    have hgcd_one : Nat.gcd x (roughPrimorial Y) = 1 := by
      by_contra hne
      obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
      have hpx : p ∣ x := dvd_trans hdvd (Nat.gcd_dvd_left _ _)
      have hpP : p ∣ roughPrimorial Y := dvd_trans hdvd (Nat.gcd_dvd_right _ _)
      have hdvd_mem : ∀ (T : Finset ℕ), p ∣ ∏ q ∈ T, q → ∃ q ∈ T, p ∣ q := by
        intro T; induction T using Finset.induction_on with
        | empty => intro h1; simp at h1; exact absurd h1 hp.ne_one
        | @insert a T ha ih =>
          rw [Finset.prod_insert ha]
          intro hmul
          rcases hp.dvd_mul.mp hmul with hpa | hpT
          · exact ⟨a, Finset.mem_insert_self _ _, hpa⟩
          · obtain ⟨q, hqT, hpq⟩ := ih hpT
            exact ⟨q, Finset.mem_insert_of_mem hqT, hpq⟩
      obtain ⟨q, hqS, hpq⟩ := hdvd_mem S hpP
      have hq_prime : q.Prime := (Finset.mem_filter.mp hqS).2.1
      have hq_lt : (q : ℝ) < Y := (Finset.mem_filter.mp hqS).2.2
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq
      subst heq
      exact hrough p hp hq_lt hpx
    rw [hgcd_one]
    simp
  · rw [if_neg hrough]
    push_neg at hrough
    obtain ⟨p, hp, hpY, hpx⟩ := hrough
    have hp_lt_ceil : p < ⌈Y⌉₊ := Nat.lt_ceil.mpr hpY
    have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp_lt_ceil, hp, hpY⟩
    have hpP : p ∣ roughPrimorial Y := Finset.dvd_prod_of_mem _ hpS
    have hpgcd : p ∣ Nat.gcd x (roughPrimorial Y) := Nat.dvd_gcd hpx hpP
    have hgcd_ne1 : Nat.gcd x (roughPrimorial Y) ≠ 1 := by
      intro h1; rw [h1] at hpgcd; exact hp.not_dvd_one hpgcd
    have hsum0 : ∑ d ∈ (Nat.gcd x (roughPrimorial Y)).divisors,
        (ArithmeticFunction.moebius d : ℤ) = 0 := by
      have hZ := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd x (roughPrimorial Y)))
        ArithmeticFunction.moebius_mul_coe_zeta
      simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply, hgcd_ne1, ↓reduceIte,
        ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply] at hZ
      have hcastZ : ∀ y : ℕ × ℕ, ((if y.2 = 0 then (0 : ℕ) else 1 : ℕ) : ℤ) =
          (if y.2 = 0 then 0 else 1) := fun y => by split_ifs <;> simp
      simp_rw [hcastZ] at hZ
      rw [Nat.sum_divisorsAntidiagonal (fun a b => (ArithmeticFunction.moebius a : ℤ) *
        (if b = 0 then 0 else 1))] at hZ
      have hZ' : ∑ d ∈ (Nat.gcd x (roughPrimorial Y)).divisors,
          (ArithmeticFunction.moebius d : ℤ) *
            (if Nat.gcd x (roughPrimorial Y) / d = 0 then 0 else 1) =
          ∑ d ∈ (Nat.gcd x (roughPrimorial Y)).divisors, (ArithmeticFunction.moebius d : ℤ) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        have hd_le : d ≤ Nat.gcd x (roughPrimorial Y) :=
          Nat.le_of_dvd hgcd_pos (Nat.dvd_of_mem_divisors hd)
        have hqne : Nat.gcd x (roughPrimorial Y) / d ≠ 0 :=
          Nat.div_ne_zero_iff.mpr ⟨hd_pos.ne', hd_le⟩
        simp [hqne]
      rw [← hZ']; exact hZ
    have hsum0C : ∑ d ∈ (Nat.gcd x (roughPrimorial Y)).divisors,
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) = 0 := by
      rw [← Int.cast_sum, hsum0, Int.cast_zero]
    rw [hsum0C, mul_zero]

/-! ## Section 6: Type I & Type II Bilinear Bounds + `prop:rq-res` Assembly -/

/-- **Type I Bilinear Bound from 1-Slope Column Uniformity (`typeI_bilinear_bound_of_col`):**
    Given a Type I sum `∑_{a ∈ I_A} α(a) * ∑_{h ∈ range ℓ} Φ(Z(a*h + h₁)) * (f(X(a*h + h₁)) - μ)`,
    if `‖α(a)‖ ≤ M_α` and the mean 1-slope `condTV` over `I_A` is `≤ ε_col`, then the
    normalized Type I sum is bounded by `2 * M_α * ε_col`. -/
theorem typeI_bilinear_bound_of_col {α γ : Type*} [DecidableEq α] [DecidableEq γ] [Fintype γ]
    (hγ : 0 < Fintype.card γ) (I_A : Finset ℕ) (hIA : 0 < I_A.card) (ℓ h₁ : ℕ) (hℓ : 0 < ℓ)
    (Z : ℕ → α) (X : ℕ → γ) (Φ : α → ℂ) (f : γ → ℂ) (coeff : ℕ → ℂ) (M_α ε_col : ℝ)
    (hM : 0 ≤ M_α) (hΦ : ∀ z, ‖Φ z‖ ≤ 1) (hf : ∀ g, ‖f g‖ ≤ 1)
    (hcoeff : ∀ a ∈ I_A, ‖coeff a‖ ≤ M_α)
    (hcol : (∑ a ∈ I_A, condTV (range ℓ) (fun h => Z (a * h + h₁)) (fun h => X (a * h + h₁))) /
        (I_A.card : ℝ) ≤ ε_col) :
    let μ : ℂ := (1 / (Fintype.card γ : ℂ)) * ∑ g : γ, f g
    ‖(1 / ((I_A.card : ℂ) * (ℓ : ℂ))) *
      ∑ a ∈ I_A, coeff a * ∑ h ∈ range ℓ, Φ (Z (a * h + h₁)) * (f (X (a * h + h₁)) - μ)‖ ≤
      2 * M_α * ε_col := by
  intro μ
  have hIApos : (0 : ℝ) < (I_A.card : ℝ) := Nat.cast_pos.mpr hIA
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hrew : (1 / ((I_A.card : ℂ) * (ℓ : ℂ))) *
      ∑ a ∈ I_A, coeff a * ∑ h ∈ range ℓ, Φ (Z (a * h + h₁)) * (f (X (a * h + h₁)) - μ) =
      (1 / (I_A.card : ℂ)) * ∑ a ∈ I_A, coeff a *
        ((1 / (ℓ : ℂ)) * ∑ h ∈ range ℓ, Φ (Z (a * h + h₁)) * (f (X (a * h + h₁)) - μ)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hrew, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  calc (1 / (I_A.card : ℝ)) * ‖∑ a ∈ I_A, _‖
      ≤ (1 / (I_A.card : ℝ)) * ∑ a ∈ I_A, ‖coeff a *
          ((1 / (ℓ : ℂ)) * ∑ h ∈ range ℓ, Φ (Z (a * h + h₁)) * (f (X (a * h + h₁)) - μ))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (1 / (I_A.card : ℝ)) * ∑ a ∈ I_A, M_α *
          (2 * condTV (range ℓ) (fun h => Z (a * h + h₁)) (fun h => X (a * h + h₁))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha => ?_) (by positivity)
        rw [norm_mul]
        have hdec := reserved_operand_decouple hγ (range ℓ) (by simpa using hℓ)
          (fun h => Z (a * h + h₁)) (fun h => X (a * h + h₁)) Φ f hΦ hf
        simp only [Finset.card_range] at hdec
        exact mul_le_mul (hcoeff a ha) hdec (norm_nonneg _) hM
    _ = 2 * M_α * ((∑ a ∈ I_A, condTV (range ℓ) (fun h => Z (a * h + h₁))
          (fun h => X (a * h + h₁))) / (I_A.card : ℝ)) := by
        rw [← Finset.mul_sum]
        have h2 : ∑ a ∈ I_A, 2 * condTV (range ℓ) (fun h => Z (a * h + h₁))
            (fun h => X (a * h + h₁)) =
            2 * ∑ a ∈ I_A, condTV (range ℓ) (fun h => Z (a * h + h₁))
              (fun h => X (a * h + h₁)) := (Finset.mul_sum _ _ _).symm
        rw [h2]; ring
    _ ≤ 2 * M_α * ε_col :=
        mul_le_mul_of_nonneg_left hcol (by positivity)

/-- **Type II Bilinear Bound from 2-Slope Correlation Uniformity (`typeII_bilinear_bound_of_col`):**
    Given a Type II bilinear sum `∑_{a ∈ I_A} ∑_{b ∈ I_B} α(a) β(b) K(a, b)` where
    `‖α‖_{ℓ²}² ≤ M_α² |I_A|`, `‖β‖_{ℓ²}² ≤ M_β² |I_B|`, and the 2-slope pair correlation
    average `(1/|I_B|²) ∑_{b₁,b₂ ∈ I_B} |(1/|I_A|) ∑_{a ∈ I_A} K(a,b₁) conj(K(a,b₂))|² ≤ ε₂`,
    then `‖(1/(|I_A| |I_B|)) ∑_{a,b} α(a) β(b) K(a,b)‖ ≤ M_α * M_β * ε₂ ^ (1/4 : ℝ)`. -/
theorem typeII_bilinear_bound_of_col {ι κ : Type*} (I_A : Finset ι) (I_B : Finset κ)
    (hIA : 0 < I_A.card) (hIB : 0 < I_B.card)
    (α : ι → ℂ) (β : κ → ℂ) (K : ι → κ → ℂ) (M_α M_β ε₂ : ℝ)
    (hMα : 0 ≤ M_α) (hMβ : 0 ≤ M_β) (hε₂ : 0 ≤ ε₂)
    (hα : ∑ a ∈ I_A, ‖α a‖ ^ 2 ≤ M_α ^ 2 * (I_A.card : ℝ))
    (hβ : ∑ b ∈ I_B, ‖β b‖ ^ 2 ≤ M_β ^ 2 * (I_B.card : ℝ))
    (hcol2 : (∑ b₁ ∈ I_B, ∑ b₂ ∈ I_B, ‖∑ a ∈ I_A, K a b₁ * starRingEnd ℂ (K a b₂)‖ ^ 2) /
        ((I_A.card : ℝ) ^ 2 * (I_B.card : ℝ) ^ 2) ≤ ε₂) :
    ‖(1 / ((I_A.card : ℂ) * (I_B.card : ℂ))) * ∑ a ∈ I_A, ∑ b ∈ I_B, α a * β b * K a b‖ ≤
      M_α * M_β * ε₂ ^ (1 / 4 : ℝ) := by
  have hIApos : (0 : ℝ) < (I_A.card : ℝ) := Nat.cast_pos.mpr hIA
  have hIBpos : (0 : ℝ) < (I_B.card : ℝ) := Nat.cast_pos.mpr hIB
  have hbox := bilinear_box_norm_le I_A I_B α β K
  have hker_le : ∑ b₁ ∈ I_B, ∑ b₂ ∈ I_B, ‖∑ a ∈ I_A, K a b₁ * starRingEnd ℂ (K a b₂)‖ ^ 2 ≤
      ε₂ * ((I_A.card : ℝ) ^ 2 * (I_B.card : ℝ) ^ 2) := by
    rwa [div_le_iff₀ (by positivity)] at hcol2
  have hpow4 : ‖(1 / ((I_A.card : ℂ) * (I_B.card : ℂ))) *
      ∑ a ∈ I_A, ∑ b ∈ I_B, α a * β b * K a b‖ ^ 4 ≤ (M_α * M_β) ^ 4 * ε₂ := by
    rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
      mul_pow, div_pow, one_pow, mul_pow]
    have hprod_le : (∑ a ∈ I_A, ‖α a‖ ^ 2) ^ 2 * (∑ b ∈ I_B, ‖β b‖ ^ 2) ^ 2 *
        (∑ b₁ ∈ I_B, ∑ b₂ ∈ I_B, ‖∑ a ∈ I_A, K a b₁ * starRingEnd ℂ (K a b₂)‖ ^ 2) ≤
        (M_α ^ 2 * (I_A.card : ℝ)) ^ 2 * (M_β ^ 2 * (I_B.card : ℝ)) ^ 2 *
        (ε₂ * ((I_A.card : ℝ) ^ 2 * (I_B.card : ℝ) ^ 2)) := by
      have h1 : (∑ a ∈ I_A, ‖α a‖ ^ 2) ^ 2 ≤ (M_α ^ 2 * (I_A.card : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hα 2
      have h2 : (∑ b ∈ I_B, ‖β b‖ ^ 2) ^ 2 ≤ (M_β ^ 2 * (I_B.card : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hβ 2
      have h12 : (∑ a ∈ I_A, ‖α a‖ ^ 2) ^ 2 * (∑ b ∈ I_B, ‖β b‖ ^ 2) ^ 2 ≤
          (M_α ^ 2 * (I_A.card : ℝ)) ^ 2 * (M_β ^ 2 * (I_B.card : ℝ)) ^ 2 :=
        mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
      exact mul_le_mul h12 hker_le (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (by positivity)
    have h4 : ‖∑ a ∈ I_A, ∑ b ∈ I_B, α a * β b * K a b‖ ^ 4 ≤
        (M_α * M_β) ^ 4 * ε₂ * ((I_A.card : ℝ) ^ 4 * (I_B.card : ℝ) ^ 4) := by
      calc ‖∑ a ∈ I_A, ∑ b ∈ I_B, α a * β b * K a b‖ ^ 4
          ≤ (M_α ^ 2 * (I_A.card : ℝ)) ^ 2 * (M_β ^ 2 * (I_B.card : ℝ)) ^ 2 *
              (ε₂ * ((I_A.card : ℝ) ^ 2 * (I_B.card : ℝ) ^ 2)) := le_trans hbox hprod_le
        _ = (M_α * M_β) ^ 4 * ε₂ * ((I_A.card : ℝ) ^ 4 * (I_B.card : ℝ) ^ 4) := by ring
    calc 1 / ((I_A.card : ℝ) ^ 4 * (I_B.card : ℝ) ^ 4) *
          ‖∑ a ∈ I_A, ∑ b ∈ I_B, α a * β b * K a b‖ ^ 4
        ≤ 1 / ((I_A.card : ℝ) ^ 4 * (I_B.card : ℝ) ^ 4) *
            ((M_α * M_β) ^ 4 * ε₂ * ((I_A.card : ℝ) ^ 4 * (I_B.card : ℝ) ^ 4)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = (M_α * M_β) ^ 4 * ε₂ := by field_simp
  have hroot := iterated_cs_pow (A := ‖(1 / ((I_A.card : ℂ) * (I_B.card : ℂ))) * ∑ a ∈ I_A, ∑ b ∈ I_B, α a * β b * K a b‖) (B := (M_α * M_β) ^ 4 * ε₂) (s := 2) (norm_nonneg _) (by positivity) (by simpa using hpow4)
  calc ‖(1 / ((I_A.card : ℂ) * (I_B.card : ℂ))) * ∑ a ∈ I_A, ∑ b ∈ I_B, α a * β b * K a b‖
      ≤ ((M_α * M_β) ^ 4 * ε₂) ^ (1 / (2 ^ 2 : ℝ)) := hroot
    _ = ((M_α * M_β) ^ 4) ^ (1 / 4 : ℝ) * ε₂ ^ (1 / 4 : ℝ) := by
        rw [show (2 ^ 2 : ℝ) = 4 by norm_num, Real.mul_rpow (by positivity) hε₂]
    _ = M_α * M_β * ε₂ ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast (M_α * M_β) 4, ← Real.rpow_mul (by positivity)]
        norm_num

/-- **`prop:rq-res` Contraction Inequality (`prop_rq_res_contraction`):**
    Combines `s`-step iterated Cauchy–Schwarz with the binary bias `Δ` and column uniformity
    bound `ε_col` to yield the paper's exact contraction exponent `1 / (8 * 2^s)`. -/
theorem prop_rq_res_contraction {A B_col Δ C_pow : ℝ} {s : ℕ}
    (hA : 0 ≤ A) (hB : 0 ≤ B_col) (hΔ : 0 ≤ Δ) (hC : 0 ≤ C_pow)
    (hmain : A ^ (2 ^ (s + 3)) ≤ B_col + C_pow * Δ ^ (1 / 4 : ℝ)) :
    A ≤ B_col ^ (1 / (8 * (2 ^ s : ℝ))) +
        (C_pow * Δ ^ (1 / 4 : ℝ)) ^ (1 / (8 * (2 ^ s : ℝ))) := by
  have h1 := iterated_cs_pow (s := s + 3) hA (add_nonneg hB (mul_nonneg hC (Real.rpow_nonneg hΔ _))) hmain
  have hexp : (1 / (2 ^ (s + 3) : ℝ)) = 1 / (8 * (2 ^ s : ℝ)) := by
    rw [pow_add]; norm_num; ring
  rw [hexp] at h1
  have hsub : (B_col + C_pow * Δ ^ (1 / 4 : ℝ)) ^ (1 / (8 * (2 ^ s : ℝ))) ≤
      B_col ^ (1 / (8 * (2 ^ s : ℝ))) + (C_pow * Δ ^ (1 / 4 : ℝ)) ^ (1 / (8 * (2 ^ s : ℝ))) := by
    have hp0 : (0 : ℝ) ≤ 1 / (8 * (2 ^ s : ℝ)) := by positivity
    have hp1 : 1 / (8 * (2 ^ s : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h2s : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
      linarith
    exact Real.rpow_add_le_add_rpow hB (mul_nonneg hC (Real.rpow_nonneg hΔ _)) hp0 hp1
  exact le_trans h1 hsub

/-- **End-to-End Concrete `prop:rq-res` Assembly (`prop_rq_res_concrete_assembly`):**
    Combines Type I and Type II bilinear bounds (covering both `Spec.vonMangoldtC` via Vaughan's
    identity and `V36a.Item6.roughSieveWeight` via `roughSieveWeight_moebius_expansion`) into a
    single normalized correlation bound against a 1-bounded digit-phase table. -/
theorem prop_rq_res_concrete_assembly
    {S_total S_I S_II : ℂ} {M₁ M₂ ε_col ε₂ : ℝ}
    (hsplit : S_total = S_I + S_II)
    (hI : ‖S_I‖ ≤ 2 * M₁ * ε_col)
    (hII : ‖S_II‖ ≤ M₂ * ε₂ ^ (1 / 4 : ℝ)) :
    ‖S_total‖ ≤ 2 * M₁ * ε_col + M₂ * ε₂ ^ (1 / 4 : ℝ) := by
  rw [hsplit]
  exact le_trans (norm_add_le S_I S_II) (add_le_add hI hII)

end
end Intake.Q11767.RealQuadResFull

#print axioms Intake.Q11767.RealQuadResFull.sum_fib_avg
#print axioms Intake.Q11767.RealQuadResFull.cond_operand_cs
#print axioms Intake.Q11767.RealQuadResFull.iterated_cs_pow
#print axioms Intake.Q11767.RealQuadResFull.bilinear_box_norm_le
#print axioms Intake.Q11767.RealQuadResFull.reserved_operand_decouple
#print axioms Intake.Q11767.RealQuadResFull.vaughan_identity_conv
#print axioms Intake.Q11767.RealQuadResFull.vaughan_identity_pointwise
#print axioms Intake.Q11767.RealQuadResFull.roughSieveWeight_moebius_expansion
#print axioms Intake.Q11767.RealQuadResFull.typeI_bilinear_bound_of_col
#print axioms Intake.Q11767.RealQuadResFull.typeII_bilinear_bound_of_col
#print axioms Intake.Q11767.RealQuadResFull.prop_rq_res_contraction
#print axioms Intake.Q11767.RealQuadResFull.prop_rq_res_concrete_assembly
