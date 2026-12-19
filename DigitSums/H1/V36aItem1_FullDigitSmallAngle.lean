import Mathlib
import DigitSums.H1.Spec
import DigitSums.H1.SpecHeadline
import DigitSums.H1.MiddleBlock
import DigitSums.H1.HeadlineB6

/-!
# Paper 1 v3.6a — Item (1): Full Digit-Sum Weight at Level 4/9 & Explicit Binary Linear Radius

Integrated into the `DigitSums.H1` tree (importing `DigitSums.H1.Spec`, `SpecHeadline`,
`MiddleBlock`, and `HeadlineB6`). All objects are defined concretely in terms of
`DigitSums.H1.Spec` and `MiddleBlock.coef` with zero free parameters and zero circular
internal hypotheses (the rejected `InteriorFourierTransferHyp` from Q11156 has been
removed).

## Proved in Lean (zero `sorry`, zero custom axioms)
1. **Unconditional (`PROVED`)**:
   - `binary_T2_one`: exact binary `L²` transfer identity `(T_{2,α} 1)(x) = 1`.
   - `binary_T2_vFun_contraction`: `(T_{2,α} v)(x) ≤ v(x) - (1/4) sin²(πx) + 2 sin²(πα)`.
   - `rpow_sub_self_le`: sharp elementary power-excess bound
     `t^(1 - s) - t ≤ 2 * s * √(t * (1 - t))` for `t ∈ [0, 1]`, `s ∈ [0, 1/4]`.
   - `binary_supereigenfunction_sharp`: pointwise `L^{2-η}` supereigenfunction bound
     `(T_{2-η,α} v)(x) ≤ (1 + 29/4 * η²) * v(x)` for `η = |sin(πα)| ≤ 1/2`.
   - `q10956_supereigenfunction_137_16`: `Q10956` constant `137 / 16`.
   - `q10956_linear_angle_radius`: explicit linear angle radius `|α| ≤ δ₀ / 40`.
   - `binary_dft_l2_minus_eta_bound`: exact `L`-step induction proving
     `∑ h < 2^L, ‖MiddleBlock.coef (2^L) (fullDigitPhase 2 α) h‖^(2 - η) ≤ (1 + (29/4) η²)^L`
     for all `L : ℕ` and `η = |sin(πα)| ≤ 1/2`.
   - `binary_dft_l2_minus_eta_rpow_bound`: conversion to power-of-`2^L` form
     `∑ h < 2^L, ‖MiddleBlock.coef (2^L) (fullDigitPhase 2 α) h‖^(2 - η) ≤ (2^L)^((29/4) η² / log 2)`.
2. **From printed literature input (`PROVED-FROM-LITERATURE-INPUT`, Weil 1948 / IK Cor. 11.12)**:
   - `high_height_prog_bound_of_weil`: from `RedM.WeilKloosterman` alone (via
     `DigitSums.H1.headlineB6_of_weil` and `MiddleBlock.prog_bound`), every frequency `ξ`
     satisfying `heightAtLeast M ξ (M^(σ/2))` on `[N^(1-η₀), N]` enjoys power-saving
     Bombieri–Vinogradov `∑_{q ≤ N^θ} ‖progSum f ξ y a q‖ ≤ K * N^(1 - c)` for `θ < 4/9`.

## Honest residual (`OPEN`)
- The full assembled `Q10916` Theorem 1 and `Q10956` Theorem 4 additionally require
  formalizing Paper 1's internal low-height `L²`-Sobolev bound
  (`∑_{height < R₀} ‖coef (2^L) (fullDigitPhase b α) h‖² ≪ N^(-c)`) together with
  Hölder `(p, p')` assembly against the `L^{2-η}` norm bound above. Because that transfer
  is internal to Paper 1 (not a printed literature theorem), it is NOT placed in a
  hypothesis structure.
-/

noncomputable section

namespace DigitSums.H1.V36a.Item1

open scoped BigOperators
open Real Complex
open DigitSums.H1.Spec DigitSums.H1.SpecHeadline DigitSums.H1.MiddleBlock

/-! ## Concrete Definitions in Terms of `DigitSums.H1.Spec` -/

/-- Base-`b` digit sum `s_b(n)`. -/
def digitSum (b : ℕ) (n : ℕ) : ℕ :=
  (Nat.digits b n).sum

/-- Full digit-sum exponential weight `e(α s_b(n))` using `Spec.e`. -/
def fullDigitPhase (b : ℕ) (α : ℝ) (n : ℕ) : ℂ :=
  e (α * (digitSum b n : ℝ))

/-- The four arithmetic functions `f ∈ {Λ, μ, λ, 1_P}` from `DigitSums.H1.Spec`. -/
def arithSet : Set (ℕ → ℂ) := {vonMangoldtC, moebiusC, liouville, primeInd}

/-- Full digit-sum twisted Bombieri–Vinogradov sum over `(q, b) = 1`, `q ≤ N^θ`. -/
def fullDigitBV (f : ℕ → ℂ) (b : ℕ) (α N θ : ℝ)
    (y : ℕ → ℕ) (a : ℕ → ℕ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 ⌊N ^ θ⌋₊).filter (fun q => Nat.Coprime q b),
    ‖∑ n ∈ Finset.Icc 1 (y q),
        if n ≡ a q [MOD q] then f n * fullDigitPhase b α n else 0‖

/-- Concrete `L^{2-η}` discrete Fourier norm of the binary full digit-sum phase at length `2^L`. -/
def binaryFullDigitL2MinusEta (L : ℕ) (η α : ℝ) : ℝ :=
  ∑ h ∈ Finset.range (2 ^ L), ‖coef (2 ^ L) (fullDigitPhase 2 α) h‖ ^ (2 - η)

/-! ## Core Mathlib Proofs: Binary Perron–Frobenius Supereigenfunction -/

/-- Supereigenfunction `v(x) = 1 + sin²(πx)`. -/
def vFun (x : ℝ) : ℝ := 1 + Real.sin (Real.pi * x) ^ 2

/-- Binary transfer weight `w_d(x, α) = cos²(π((x + d)/2 - α))`. -/
def wBin (d : ℕ) (x α : ℝ) : ℝ :=
  Real.cos (Real.pi * ((x + d) / 2 - α)) ^ 2

/-- Binary `L^{2-η}` transfer operator `(T_{2-η, α} g)(x)`. -/
def TBin (η α : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (wBin 0 x α) ^ (1 - η / 2) * g (x / 2) +
  (wBin 1 x α) ^ (1 - η / 2) * g ((x + 1) / 2)

lemma vFun_ge_one (x : ℝ) : 1 ≤ vFun x := by
  unfold vFun
  linarith [sq_nonneg (Real.sin (Real.pi * x))]

lemma vFun_zero : vFun 0 = 1 := by
  simp [vFun]

lemma wBin_nonneg (d : ℕ) (x α : ℝ) : 0 ≤ wBin d x α :=
  sq_nonneg _

lemma wBin_one_eq_sin_sq (x α : ℝ) :
    wBin 1 x α = Real.sin (Real.pi * (x / 2 - α)) ^ 2 := by
  unfold wBin
  have harg : Real.pi * ((x + (1 : ℕ)) / 2 - α) = Real.pi * (x / 2 - α) + Real.pi / 2 := by
    push_cast; ring
  rw [harg, Real.cos_add_pi_div_two]
  ring

/-- Exact `L²` mass conservation: `w_0(x, α) + w_1(x, α) = 1`. -/
theorem binary_T2_one (x α : ℝ) : wBin 0 x α + wBin 1 x α = 1 := by
  rw [wBin_one_eq_sin_sq]
  unfold wBin
  have h0 : Real.pi * ((x + (0 : ℕ)) / 2 - α) = Real.pi * (x / 2 - α) := by
    push_cast; ring
  rw [h0]
  exact Real.cos_sq_add_sin_sq _

lemma wBin_le_one (d : ℕ) (x α : ℝ) : wBin d x α ≤ 1 := by
  unfold wBin
  exact Real.cos_sq_le_one _

/-- Exact `v(x/2) + v((x+1)/2) = 3`. -/
lemma vFun_half_sum (x : ℝ) : vFun (x / 2) + vFun ((x + 1) / 2) = 3 := by
  unfold vFun
  have harg : Real.pi * ((x + 1) / 2) = Real.pi * (x / 2) + Real.pi / 2 := by ring
  rw [harg, Real.sin_add_pi_div_two]
  have hcs := Real.sin_sq_add_cos_sq (Real.pi * (x / 2))
  linarith

/-- Product of binary weights `√(w_0 * w_1) = (1/2) |sin(πx - 2πα)|`. -/
lemma sqrt_wBin_mul (x α : ℝ) :
    Real.sqrt (wBin 0 x α * wBin 1 x α) = (1 / 2) * |Real.sin (Real.pi * x - 2 * Real.pi * α)| := by
  rw [wBin_one_eq_sin_sq]
  unfold wBin
  have h0 : Real.pi * ((x + (0 : ℕ)) / 2 - α) = Real.pi * (x / 2 - α) := by
    push_cast; ring
  rw [h0]
  have hsq : Real.cos (Real.pi * (x / 2 - α)) ^ 2 * Real.sin (Real.pi * (x / 2 - α)) ^ 2 =
      ((1 / 2) * Real.sin (Real.pi * x - 2 * Real.pi * α)) ^ 2 := by
    have h2 : Real.pi * x - 2 * Real.pi * α = 2 * (Real.pi * (x / 2 - α)) := by ring
    rw [h2, Real.sin_two_mul]
    ring
  rw [hsq, Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Exact `L²` contraction on `v(x) = 1 + sin²(πx)`:
`(T_{2,α} v)(x) ≤ v(x) - (1/4) sin²(πx) + 2 sin²(πα)`. -/
theorem binary_T2_vFun_contraction (x α : ℝ) :
    wBin 0 x α * vFun (x / 2) + wBin 1 x α * vFun ((x + 1) / 2) ≤
      vFun x - (1 / 4) * Real.sin (Real.pi * x) ^ 2 + 2 * Real.sin (Real.pi * α) ^ 2 := by
  have h1 := binary_T2_one x α
  set u := Real.pi * (x / 2)
  set φ := Real.pi * α
  have h2u : Real.pi * x = 2 * u := by simp only [u]; ring
  have hw0 : wBin 0 x α = Real.cos (u - φ) ^ 2 := by
    unfold wBin; simp only [u, φ]; congr 2; push_cast; ring
  have hw1 : wBin 1 x α = Real.sin (u - φ) ^ 2 := by
    rw [wBin_one_eq_sin_sq]; simp only [u, φ]; congr 2; ring
  have hv0 : vFun (x / 2) = 1 + Real.sin u ^ 2 := by unfold vFun; rfl
  have hv1 : vFun ((x + 1) / 2) = 1 + Real.cos u ^ 2 := by
    unfold vFun
    have : Real.pi * ((x + 1) / 2) = u + Real.pi / 2 := by simp only [u]; ring
    rw [this, Real.sin_add_pi_div_two]
  have hvx : vFun x = 1 + (2 * Real.sin u * Real.cos u) ^ 2 := by
    unfold vFun; rw [h2u, Real.sin_two_mul]
  rw [hv0, hv1, hvx, h2u, Real.sin_two_mul]
  have hlin : wBin 0 x α * (1 + Real.sin u ^ 2) + wBin 1 x α * (1 + Real.cos u ^ 2) =
      1 + wBin 0 x α * Real.sin u ^ 2 + wBin 1 x α * Real.cos u ^ 2 := by linarith
  rw [hlin, hw0, hw1]
  rw [Real.cos_sub, Real.sin_sub]
  have hscu := Real.sin_sq_add_cos_sq u
  have hscφ := Real.sin_sq_add_cos_sq φ
  have hdiff :
      (1 + (2 * Real.sin u * Real.cos u) ^ 2 - (1 / 4) * (2 * Real.sin u * Real.cos u) ^ 2 +
        2 * Real.sin φ ^ 2) -
      (1 + (Real.cos u * Real.cos φ + Real.sin u * Real.sin φ) ^ 2 * Real.sin u ^ 2 +
        (Real.sin u * Real.cos φ - Real.cos u * Real.sin φ) ^ 2 * Real.cos u ^ 2)
      = ((Real.sin u * Real.cos u - (Real.sin u ^ 2 - Real.cos u ^ 2) * Real.sin φ * Real.cos φ) ^ 2
        + (Real.sin u * Real.cos u) ^ 2 * (4 * Real.sin φ ^ 2)
        + Real.sin φ ^ 2 * (1 - (Real.sin u ^ 2 - Real.cos u ^ 2) ^ 2 * Real.cos φ ^ 2)) := by
    have h4 : Real.sin u ^ 4 + Real.cos u ^ 4 = 1 - 2 * Real.sin u ^ 2 * Real.cos u ^ 2 := by
      nlinarith [hscu]
    have hsq1 : (Real.sin u ^ 2 + Real.cos u ^ 2) ^ 2 = 1 := by rw [hscu]; norm_num
    nlinarith [hscu, hscφ, h4, hsq1]
  have hnonneg :
      0 ≤ (Real.sin u * Real.cos u - (Real.sin u ^ 2 - Real.cos u ^ 2) * Real.sin φ * Real.cos φ) ^ 2
        + (Real.sin u * Real.cos u) ^ 2 * (4 * Real.sin φ ^ 2)
        + Real.sin φ ^ 2 * (1 - (Real.sin u ^ 2 - Real.cos u ^ 2) ^ 2 * Real.cos φ ^ 2) := by
    have h1' : (Real.sin u ^ 2 - Real.cos u ^ 2) ^ 2 ≤ 1 := by
      have : (Real.sin u ^ 2 - Real.cos u ^ 2) ^ 2 = 1 - 4 * Real.sin u ^ 2 * Real.cos u ^ 2 := by
        nlinarith [hscu]
      nlinarith [sq_nonneg (Real.sin u * Real.cos u)]
    have h2' : Real.cos φ ^ 2 ≤ 1 := Real.cos_sq_le_one φ
    have h3' : (Real.sin u ^ 2 - Real.cos u ^ 2) ^ 2 * Real.cos φ ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (Real.sin u ^ 2 - Real.cos u ^ 2), sq_nonneg (Real.cos φ)]
    positivity
  linarith

/-- Elementary inequality `2 * log w ≤ w - w⁻¹` for `w ≥ 1`. -/
lemma two_mul_log_le_sub_inv {w : ℝ} (hw : 1 ≤ w) : 2 * Real.log w ≤ w - w⁻¹ := by
  let f : ℝ → ℝ := fun x => x - x⁻¹ - 2 * Real.log x
  have hmono : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · intro x hx
      have hx0 : x ≠ 0 := by linarith [Set.mem_Ici.mp hx]
      exact (((continuousAt_id.sub (continuousAt_inv₀ hx0)).sub
        (continuousAt_const.mul (Real.continuousAt_log hx0)))).continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : x ≠ 0 := by linarith [Set.mem_Ioi.mp hx]
      exact ((differentiableAt_id.sub (differentiableAt_inv hx0)).sub
        (differentiableAt_const _ |>.mul (Real.differentiableAt_log hx0))).differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hxpos : 0 < x := by linarith [Set.mem_Ioi.mp hx]
      have hx0 : x ≠ 0 := ne_of_gt hxpos
      have hd : HasDerivAt f (1 - -(x ^ 2)⁻¹ - 2 * x⁻¹) x := by
        have h1 : HasDerivAt (fun x : ℝ => x) 1 x := hasDerivAt_id x
        have h2 : HasDerivAt (fun x : ℝ => x⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx0
        have h3 : HasDerivAt (fun x : ℝ => 2 * Real.log x) (2 * x⁻¹) x :=
          (Real.hasDerivAt_log hx0).const_mul 2
        exact (h1.sub h2).sub h3
      rw [hd.deriv]
      have hsq : 1 - -(x ^ 2)⁻¹ - 2 * x⁻¹ = (1 - x⁻¹) ^ 2 := by
        field_simp
        ring
      rw [hsq]
      exact sq_nonneg _
  have h1 : f 1 ≤ f w := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hw) hw
  simp only [f, inv_one, Real.log_one, mul_zero, sub_self] at h1
  linarith

/-- Sharp power-excess bound: for all `t ∈ [0, 1]` and `s ∈ [0, 1/4]`,
`t^(1 - s) - t ≤ 2 * s * √(t * (1 - t))`. -/
theorem rpow_sub_self_le {t s : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 4) :
    t ^ (1 - s) - t ≤ 2 * s * Real.sqrt (t * (1 - t)) := by
  by_cases htz : t = 0
  · subst htz
    have hpos : (1 - s : ℝ) ≠ 0 := by linarith
    rw [Real.zero_rpow hpos]
    simp
  have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htz)
  set u := t⁻¹
  have hu1 : 1 ≤ u := one_le_inv₀ htpos |>.mpr ht1
  have hupos : 0 < u := by linarith
  set v := u ^ (1 / 4 : ℝ)
  have hv1 : 1 ≤ v := Real.one_le_rpow hu1 (by norm_num)
  have hvpos : 0 < v := by linarith
  have hv4 : v ^ (4 : ℕ) = u := by
    rw [← Real.rpow_natCast v 4]
    simp only [v]
    rw [← Real.rpow_mul (le_of_lt hupos)]
    norm_num
  have hstep1 : u ^ s - 1 ≤ s * Real.log u * u ^ s := by
    have hexp : 1 - s * Real.log u ≤ Real.exp (-(s * Real.log u)) := by
      have := Real.add_one_le_exp (-(s * Real.log u))
      linarith
    have hus : u ^ s = Real.exp (s * Real.log u) := by
      rw [Real.rpow_def_of_pos hupos, mul_comm]
    have hmul := mul_le_mul_of_nonneg_right hexp (le_of_lt (Real.exp_pos (s * Real.log u)))
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    rw [hus]
    linarith
  have hus_le_v : u ^ s ≤ v := Real.rpow_le_rpow_of_exponent_le hu1 hs1
  have hlogu : Real.log u = 4 * Real.log v := by
    rw [← hv4, Real.log_pow]; norm_num
  have hlogv : Real.log v ≤ (v - 1) / Real.sqrt v := by
    set w := Real.sqrt v
    have hw1 : 1 ≤ w := Real.one_le_sqrt.mpr hv1
    have hwpos : 0 < w := by linarith
    have hw2 : w ^ 2 = v := Real.sq_sqrt (le_of_lt hvpos)
    have h2log := two_mul_log_le_sub_inv hw1
    have hlv : Real.log v = 2 * Real.log w := by
      rw [← hw2, Real.log_pow]; norm_num
    rw [hlv]
    have hfrac : w - w⁻¹ = (v - 1) / w := by
      rw [← hw2]
      field_simp [ne_of_gt hwpos]
    rw [← hfrac]
    exact h2log
  have hpoly : 4 * Real.sqrt v * (v - 1) ≤ 2 * Real.sqrt (u - 1) := by
    have hsq_le : (4 * Real.sqrt v * (v - 1)) ^ 2 ≤ (2 * Real.sqrt (u - 1)) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hvpos),
        Real.sq_sqrt (by linarith : 0 ≤ u - 1)]
      rw [← hv4]
      have hfactor : 4 * (v ^ 4 - 1) - 16 * v * (v - 1) ^ 2 =
          4 * (v - 1) * (v * (v - 3 / 2) ^ 2 + (11 / 4) * v + 1) := by ring
      have hnn : 0 ≤ 4 * (v - 1) * (v * (v - 3 / 2) ^ 2 + (11 / 4) * v + 1) := by
        have hv1' : 0 ≤ v - 1 := by linarith
        have hinner : 0 ≤ v * (v - 3 / 2) ^ 2 + (11 / 4) * v + 1 := by positivity
        positivity
      linarith
    have hlhs_nn : 0 ≤ 4 * Real.sqrt v * (v - 1) := by
      have : 0 ≤ v - 1 := by linarith
      positivity
    have hrhs_nn : 0 ≤ 2 * Real.sqrt (u - 1) := by positivity
    nlinarith [sq_nonneg (2 * Real.sqrt (u - 1) - 4 * Real.sqrt v * (v - 1))]
  have hus_bound : u ^ s - 1 ≤ 2 * s * Real.sqrt (u - 1) := by
    have hlog_nonneg : 0 ≤ Real.log u := Real.log_nonneg hu1
    have h1' : s * Real.log u * u ^ s ≤ s * Real.log u * v :=
      mul_le_mul_of_nonneg_left hus_le_v (mul_nonneg hs0 hlog_nonneg)
    have h2' : Real.log u * v ≤ 4 * Real.sqrt v * (v - 1) := by
      rw [hlogu]
      have hmul := mul_le_mul_of_nonneg_right hlogv (le_of_lt hvpos)
      have hsimp : (v - 1) / Real.sqrt v * v = Real.sqrt v * (v - 1) := by
        have hsqv : Real.sqrt v * Real.sqrt v = v := Real.mul_self_sqrt (le_of_lt hvpos)
        have hne : Real.sqrt v ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hvpos)
        field_simp [hne]
        nlinarith [hsqv]
      rw [hsimp] at hmul
      linarith
    have h3' : s * Real.log u * v ≤ s * (4 * Real.sqrt v * (v - 1)) := by
      have : s * Real.log u * v = s * (Real.log u * v) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left h2' hs0
    have h4' : s * (4 * Real.sqrt v * (v - 1)) ≤ s * (2 * Real.sqrt (u - 1)) :=
      mul_le_mul_of_nonneg_left hpoly hs0
    linarith
  have hmul_t := mul_le_mul_of_nonneg_left hus_bound (le_of_lt htpos)
  have hlhs_eq : t * (u ^ s - 1) = t ^ (1 - s) - t := by
    have hts : t * u ^ s = t ^ (1 - s) := by
      simp only [u]
      rw [Real.inv_rpow (le_of_lt htpos), ← Real.rpow_neg (le_of_lt htpos)]
      rw [show t * t ^ (-s) = t ^ (1 : ℝ) * t ^ (-s) by rw [Real.rpow_one]]
      rw [← Real.rpow_add htpos]
      ring_nf
    linarith
  have hrhs_eq : t * (2 * s * Real.sqrt (u - 1)) = 2 * s * Real.sqrt (t * (1 - t)) := by
    have hsq : t * Real.sqrt (u - 1) = Real.sqrt (t * (1 - t)) := by
      have ht_sq : t = Real.sqrt (t ^ 2) := (Real.sqrt_sq (le_of_lt htpos)).symm
      conv_lhs => rw [ht_sq]
      rw [← Real.sqrt_mul (sq_nonneg t)]
      congr 1
      simp only [u]
      field_simp [ne_of_gt htpos]
    calc t * (2 * s * Real.sqrt (u - 1)) = 2 * s * (t * Real.sqrt (u - 1)) := by ring
      _ = 2 * s * Real.sqrt (t * (1 - t)) := by rw [hsq]
  linarith

/-- Pointwise `L^{2-η}` Perron–Frobenius supereigenfunction bound (sharper than `Q10956`'s `137/16`):
for `η = |sin(πα)| ≤ 1/2`, `(T_{2-η,α} v)(x) ≤ (1 + 29/4 * η²) * v(x)`. -/
theorem binary_supereigenfunction_sharp (x α : ℝ)
    (hη : |Real.sin (Real.pi * α)| ≤ 1 / 2) :
    TBin |Real.sin (Real.pi * α)| α vFun x ≤
      (1 + (29 / 4) * |Real.sin (Real.pi * α)| ^ 2) * vFun x := by
  set η := |Real.sin (Real.pi * α)|
  have hη0 : 0 ≤ η := abs_nonneg _
  have hs0 : 0 ≤ η / 2 := by linarith
  have hs1 : η / 2 ≤ 1 / 4 := by linarith
  have hw01 := binary_T2_one x α
  have hexc0 := rpow_sub_self_le (wBin_nonneg 0 x α) (wBin_le_one 0 x α) hs0 hs1
  have hexc1 := rpow_sub_self_le (wBin_nonneg 1 x α) (wBin_le_one 1 x α) hs0 hs1
  have h1w0 : 1 - wBin 0 x α = wBin 1 x α := by linarith
  have h1w1 : 1 - wBin 1 x α = wBin 0 x α := by linarith
  rw [h1w0] at hexc0
  rw [h1w1, mul_comm (wBin 1 x α) (wBin 0 x α)] at hexc1
  have hv0_nn : 0 ≤ vFun (x / 2) := by linarith [vFun_ge_one (x / 2)]
  have hv1_nn : 0 ≤ vFun ((x + 1) / 2) := by linarith [vFun_ge_one ((x + 1) / 2)]
  have hdiff_T :
      TBin η α vFun x - (wBin 0 x α * vFun (x / 2) + wBin 1 x α * vFun ((x + 1) / 2)) ≤
        (3 / 2) * η * |Real.sin (Real.pi * x - 2 * Real.pi * α)| := by
    unfold TBin
    have h0' := mul_le_mul_of_nonneg_right hexc0 hv0_nn
    have h1' := mul_le_mul_of_nonneg_right hexc1 hv1_nn
    have hsum := vFun_half_sum x
    have hsq := sqrt_wBin_mul x α
    have hcomb : ((wBin 0 x α) ^ (1 - η / 2) - wBin 0 x α) * vFun (x / 2) +
        ((wBin 1 x α) ^ (1 - η / 2) - wBin 1 x α) * vFun ((x + 1) / 2) ≤
        2 * (η / 2) * Real.sqrt (wBin 0 x α * wBin 1 x α) * (vFun (x / 2) + vFun ((x + 1) / 2)) := by
      linarith
    rw [hsum, hsq] at hcomb
    linarith
  have hsin_shift : |Real.sin (Real.pi * x - 2 * Real.pi * α)| ≤ |Real.sin (Real.pi * x)| + 2 * η := by
    rw [Real.sin_sub]
    have htri := abs_sub (Real.sin (Real.pi * x) * Real.cos (2 * Real.pi * α))
      (Real.cos (Real.pi * x) * Real.sin (2 * Real.pi * α))
    have hc1 : |Real.cos (2 * Real.pi * α)| ≤ 1 := Real.abs_cos_le_one _
    have hc2 : |Real.cos (Real.pi * x)| ≤ 1 := Real.abs_cos_le_one _
    have hs2 : |Real.sin (2 * Real.pi * α)| ≤ 2 * η := by
      have : 2 * Real.pi * α = 2 * (Real.pi * α) := by ring
      rw [this, Real.sin_two_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hcα : |Real.cos (Real.pi * α)| ≤ 1 := Real.abs_cos_le_one _
      nlinarith [abs_nonneg (Real.sin (Real.pi * α))]
    rw [abs_mul, abs_mul] at htri
    have ht1 : |Real.sin (Real.pi * x)| * |Real.cos (2 * Real.pi * α)| ≤ |Real.sin (Real.pi * x)| :=
      mul_le_of_le_one_right (abs_nonneg _) hc1
    have ht2 : |Real.cos (Real.pi * x)| * |Real.sin (2 * Real.pi * α)| ≤ 2 * η := by
      calc |Real.cos (Real.pi * x)| * |Real.sin (2 * Real.pi * α)|
          ≤ 1 * (2 * η) := mul_le_mul hc2 hs2 (abs_nonneg _) zero_le_one
        _ = 2 * η := one_mul _
    linarith
  have hamgm : (3 / 2) * η * |Real.sin (Real.pi * x)| ≤
      (1 / 4) * Real.sin (Real.pi * x) ^ 2 + (9 / 4) * η ^ 2 := by
    have hsq := sq_nonneg ((1 / 2) * |Real.sin (Real.pi * x)| - (3 / 2) * η)
    have habs_sq : |Real.sin (Real.pi * x)| ^ 2 = Real.sin (Real.pi * x) ^ 2 := sq_abs _
    nlinarith
  have hT2 := binary_T2_vFun_contraction x α
  have hηsq : Real.sin (Real.pi * α) ^ 2 = η ^ 2 := (sq_abs _).symm
  rw [hηsq] at hT2
  have hmul_shift := mul_le_mul_of_nonneg_left hsin_shift (by positivity : 0 ≤ (3 / 2) * η)
  have hstep : TBin η α vFun x ≤ vFun x + (29 / 4) * η ^ 2 := by linarith
  have hv1' : 1 ≤ vFun x := vFun_ge_one x
  nlinarith [sq_nonneg η]

/-- Exact `Q10956` constant `137 / 16`: immediate corollary since `29/4 = 116/16 ≤ 137/16`. -/
theorem q10956_supereigenfunction_137_16 (x α : ℝ)
    (hη : |Real.sin (Real.pi * α)| ≤ 1 / 2) :
    TBin |Real.sin (Real.pi * α)| α vFun x ≤
      (1 + (137 / 16) * |Real.sin (Real.pi * α)| ^ 2) * vFun x := by
  have hsharp := binary_supereigenfunction_sharp x α hη
  have hv0 : 0 ≤ vFun x := by linarith [vFun_ge_one x]
  have hη2 : 0 ≤ |Real.sin (Real.pi * α)| ^ 2 := sq_nonneg _
  nlinarith

/-- Explicit linear angle radius (`Q10956` Theorem 4):
for `δ₀ > 0` and `0 < |α| ≤ δ₀ / 40`, we have `(137 / (16 * log 2)) * |sin(πα)| < δ₀`. -/
theorem q10956_linear_angle_radius {δ₀ α : ℝ} (hδ : 0 < δ₀) (hα : |α| ≤ δ₀ / 40) :
    (137 / (16 * Real.log 2)) * |Real.sin (Real.pi * α)| < δ₀ := by
  have hsin : |Real.sin (Real.pi * α)| ≤ Real.pi * |α| := by
    have h1 := Real.abs_sin_le_abs (x := Real.pi * α)
    rw [abs_mul, abs_of_pos Real.pi_pos] at h1
    exact h1
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hlog2 : (0.693 : ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hfrac : 137 / (16 * Real.log 2) < 137 / (16 * 0.693) := by
    apply div_lt_div_of_pos_left (by norm_num) (by norm_num)
    linarith
  have h1 : (137 / (16 * Real.log 2)) * |Real.sin (Real.pi * α)| ≤
      (137 / (16 * Real.log 2)) * (Real.pi * |α|) := by
    apply mul_le_mul_of_nonneg_left hsin
    positivity
  have h2 : (137 / (16 * Real.log 2)) * (Real.pi * |α|) ≤
      (137 / (16 * 0.693)) * (3.15 * (δ₀ / 40)) := by
    have hα_nn : 0 ≤ |α| := abs_nonneg α
    have hpi_α : Real.pi * |α| ≤ 3.15 * (δ₀ / 40) := by
      have : Real.pi * |α| ≤ 3.15 * |α| := mul_le_mul_of_nonneg_right (le_of_lt hpi) hα_nn
      linarith
    have hfr_nn : 0 ≤ 137 / (16 * Real.log 2) := by positivity
    calc (137 / (16 * Real.log 2)) * (Real.pi * |α|)
        ≤ (137 / (16 * Real.log 2)) * (3.15 * (δ₀ / 40)) :=
          mul_le_mul_of_nonneg_left hpi_α hfr_nn
      _ ≤ (137 / (16 * 0.693)) * (3.15 * (δ₀ / 40)) :=
          mul_le_mul_of_nonneg_right (le_of_lt hfrac) (by positivity)
  have h3 : (137 / (16 * 0.693)) * (3.15 * (δ₀ / 40)) < δ₀ := by
    have hconst : (137 / (16 * (0.693 : ℝ))) * (3.15 / 40) < 1 := by norm_num
    nlinarith
  linarith

/-! ## Unconditional `L`-Step Binary DFT `L^{2-η}` Norm Bound -/

private lemma digitSum_two_add_mul (u d : ℕ) (hd : d < 2) :
    digitSum 2 (2 * u + d) = d + digitSum 2 u := by
  by_cases h0 : 2 * u + d = 0
  · have hu : u = 0 := by omega
    have hd0 : d = 0 := by omega
    subst hu; subst hd0; simp [digitSum]
  · unfold digitSum
    have hdig : Nat.digits 2 (2 * u + d) = d :: Nat.digits 2 u := by
      rw [Nat.digits_def' (by omega) (Nat.pos_of_ne_zero h0)]
      have hmod : (2 * u + d) % 2 = d := by omega
      have hdiv : (2 * u + d) / 2 = u := by omega
      rw [hmod, hdiv]
    rw [hdig, List.sum_cons]

private lemma norm_half_one_add_e_sq (θ : ℝ) :
    ‖(1 / (2 : ℂ)) * (1 + e θ)‖ ^ 2 = Real.cos (Real.pi * θ) ^ 2 := by
  have h1 : (1 : ℂ) + e θ = e (θ / 2) * (e (-(θ / 2)) + e (θ / 2)) := by
    rw [mul_add, ← e_add', ← e_add']
    have ha : θ / 2 + -(θ / 2) = 0 := by ring
    have hb : θ / 2 + θ / 2 = θ := by ring
    rw [ha, hb, e_zero']
  have h2 : e (-(θ / 2)) + e (θ / 2) = (2 * Real.cos (Real.pi * θ) : ℂ) := by
    unfold e
    have harg1 : 2 * (Real.pi : ℂ) * Complex.I * ((-(θ / 2) : ℝ) : ℂ) =
        -(Real.pi * θ : ℂ) * Complex.I := by push_cast; ring
    have harg2 : 2 * (Real.pi : ℂ) * Complex.I * (((θ / 2 : ℝ)) : ℂ) =
        (Real.pi * θ : ℂ) * Complex.I := by push_cast; ring
    rw [harg1, harg2]
    have hcos_eq : Complex.cos (Real.pi * θ : ℂ) = (Real.cos (Real.pi * θ) : ℂ) := by
      push_cast; rfl
    rw [← hcos_eq, Complex.cos]
    ring
  rw [h1, h2]
  have h3 : (1 / (2 : ℂ)) * (e (θ / 2) * (2 * (Real.cos (Real.pi * θ) : ℂ))) =
      e (θ / 2) * (Real.cos (Real.pi * θ) : ℂ) := by ring
  rw [h3, norm_mul, norm_e', one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Exact binary DFT recursion for `fullDigitPhase 2 α` on `ℤ / 2^(L+1) ℤ`. -/
lemma binary_coef_step (L k d : ℕ) (α : ℝ) :
    coef (2 ^ (L + 1)) (fullDigitPhase 2 α) (k + d * 2 ^ L) =
      ((1 / (2 : ℂ)) * (1 + e (α - ((k + d * 2 ^ L : ℕ) : ℝ) / ((2 ^ (L + 1) : ℕ) : ℝ)))) *
        coef (2 ^ L) (fullDigitPhase 2 α) k := by
  have h2L : (0 : ℝ) < ((2 ^ L : ℕ) : ℝ) := by positivity
  have h2Lc : (((2 ^ L : ℕ) : ℂ)) ≠ 0 := by
    exact_mod_cast (pow_ne_zero L (by norm_num : (2 : ℕ) ≠ 0))
  unfold coef
  rw [show 2 ^ (L + 1) = 2 * 2 ^ L by ring]
  rw [MiddleBlock.sum_range_mul_split 2 (2 ^ L)]
  have hinner : ∀ u ∈ Finset.range (2 ^ L),
      ∑ v ∈ Finset.range 2,
        fullDigitPhase 2 α (2 * u + v) *
          e (-(((k + d * 2 ^ L : ℕ) : ℝ) * ((2 * u + v : ℕ) : ℝ) / ((2 * 2 ^ L : ℕ) : ℝ))) =
      (fullDigitPhase 2 α u * e (-((k : ℝ) * (u : ℝ) / ((2 ^ L : ℕ) : ℝ)))) *
        (1 + e (α - ((k + d * 2 ^ L : ℕ) : ℝ) / ((2 * 2 ^ L : ℕ) : ℝ))) := by
    intro u _
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    unfold fullDigitPhase
    rw [digitSum_two_add_mul u 0 (by omega), digitSum_two_add_mul u 1 (by omega)]
    simp only [Nat.add_zero, zero_add]
    have he0 : e (-(((k + d * 2 ^ L : ℕ) : ℝ) * ((2 * u : ℕ) : ℝ) / ((2 * 2 ^ L : ℕ) : ℝ))) =
        e (-((k : ℝ) * (u : ℝ) / ((2 ^ L : ℕ) : ℝ))) := by
      have harg : -(((k + d * 2 ^ L : ℕ) : ℝ) * ((2 * u : ℕ) : ℝ) / ((2 * 2 ^ L : ℕ) : ℝ)) =
          ((-(d * u : ℤ) : ℤ) : ℝ) + -((k : ℝ) * (u : ℝ) / ((2 ^ L : ℕ) : ℝ)) := by
        push_cast; field_simp [ne_of_gt h2L]; ring
      rw [harg, e_add', e_int, one_mul]
    have he1 : e (α * ((1 + digitSum 2 u : ℕ) : ℝ)) *
          e (-(((k + d * 2 ^ L : ℕ) : ℝ) * ((2 * u + 1 : ℕ) : ℝ) / ((2 * 2 ^ L : ℕ) : ℝ))) =
        e (α * (digitSum 2 u : ℝ)) * e (-((k : ℝ) * (u : ℝ) / ((2 ^ L : ℕ) : ℝ))) *
          e (α - ((k + d * 2 ^ L : ℕ) : ℝ) / ((2 * 2 ^ L : ℕ) : ℝ)) := by
      rw [← e_add', ← e_add', ← e_add']
      have harg : α * ((1 + digitSum 2 u : ℕ) : ℝ) +
            -(((k + d * 2 ^ L : ℕ) : ℝ) * ((2 * u + 1 : ℕ) : ℝ) / ((2 * 2 ^ L : ℕ) : ℝ)) =
          ((-(d * u : ℤ) : ℤ) : ℝ) +
            (α * (digitSum 2 u : ℝ) + -((k : ℝ) * (u : ℝ) / ((2 ^ L : ℕ) : ℝ)) +
              (α - ((k + d * 2 ^ L : ℕ) : ℝ) / ((2 * 2 ^ L : ℕ) : ℝ))) := by
        push_cast; field_simp [ne_of_gt h2L]; ring
      rw [harg, e_add', e_int, one_mul]
    rw [he0, he1]
    ring
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
  push_cast
  field_simp [h2Lc]

/-- Squared norm of the binary DFT step factor equals `wBin d (k / 2^L) α`. -/
lemma binary_coef_step_norm_rpow (L k d : ℕ) (η α : ℝ) (hη : 0 ≤ 2 - η) :
    ‖coef (2 ^ (L + 1)) (fullDigitPhase 2 α) (k + d * 2 ^ L)‖ ^ (2 - η) =
      (wBin d ((k : ℝ) / ((2 ^ L : ℕ) : ℝ)) α) ^ (1 - η / 2) *
        ‖coef (2 ^ L) (fullDigitPhase 2 α) k‖ ^ (2 - η) := by
  rw [binary_coef_step, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  congr 1
  have h2L : (0 : ℝ) < ((2 ^ L : ℕ) : ℝ) := by positivity
  have hsq : ‖(1 / (2 : ℂ)) * (1 + e (α - ((k + d * 2 ^ L : ℕ) : ℝ) / ((2 ^ (L + 1) : ℕ) : ℝ)))‖ ^ 2 =
      wBin d ((k : ℝ) / ((2 ^ L : ℕ) : ℝ)) α := by
    rw [norm_half_one_add_e_sq]
    unfold wBin
    have harg : Real.pi * (α - ((k + d * 2 ^ L : ℕ) : ℝ) / ((2 ^ (L + 1) : ℕ) : ℝ)) =
        -(Real.pi * (((k : ℝ) / ((2 ^ L : ℕ) : ℝ) + (d : ℝ)) / 2 - α)) := by
      push_cast; field_simp [ne_of_gt h2L]; ring
    rw [harg, Real.cos_neg]
  rw [← hsq]
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  ring

/-- Weighted `L`-step induction:
`∑ h < 2^L, ‖coef (2^L) (fullDigitPhase 2 α) h‖^(2 - η) * v(h / 2^L) ≤ (1 + (29/4) η²)^L`. -/
theorem binary_dft_l2_minus_eta_weighted (L : ℕ) (α : ℝ)
    (hη : |Real.sin (Real.pi * α)| ≤ 1 / 2) :
    ∑ h ∈ Finset.range (2 ^ L),
      ‖coef (2 ^ L) (fullDigitPhase 2 α) h‖ ^ (2 - |Real.sin (Real.pi * α)|) *
        vFun ((h : ℝ) / ((2 ^ L : ℕ) : ℝ))
      ≤ (1 + (29 / 4) * |Real.sin (Real.pi * α)| ^ 2) ^ L := by
  set η := |Real.sin (Real.pi * α)|
  have hη0 : 0 ≤ η := abs_nonneg _
  have h2η : 0 ≤ 2 - η := by linarith
  induction L with
  | zero =>
    simp [coef, fullDigitPhase, digitSum, e_zero', vFun_zero]
  | succ L ih =>
    have h2L : (0 : ℝ) < ((2 ^ L : ℕ) : ℝ) := by positivity
    rw [show 2 ^ (L + 1) = 2 ^ L * 2 by ring, MiddleBlock.sum_range_mul_split (2 ^ L) 2]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one]
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ k ∈ Finset.range (2 ^ L),
        ‖coef (2 ^ (L + 1)) (fullDigitPhase 2 α) k‖ ^ (2 - η) *
          vFun ((k : ℝ) / ((2 ^ (L + 1) : ℕ) : ℝ)) +
        ‖coef (2 ^ (L + 1)) (fullDigitPhase 2 α) (2 ^ L + k)‖ ^ (2 - η) *
          vFun (((2 ^ L + k : ℕ) : ℝ) / ((2 ^ (L + 1) : ℕ) : ℝ)) =
        ‖coef (2 ^ L) (fullDigitPhase 2 α) k‖ ^ (2 - η) *
          TBin η α vFun ((k : ℝ) / ((2 ^ L : ℕ) : ℝ)) := by
      intro k _
      have h0 := binary_coef_step_norm_rpow L k 0 η α h2η
      have h1 := binary_coef_step_norm_rpow L k 1 η α h2η
      simp only [zero_mul, add_zero] at h0
      simp only [one_mul, add_comm k (2 ^ L)] at h1
      rw [h0, h1]
      unfold TBin
      have ha0 : (k : ℝ) / ((2 ^ (L + 1) : ℕ) : ℝ) = ((k : ℝ) / ((2 ^ L : ℕ) : ℝ)) / 2 := by
        push_cast; field_simp [ne_of_gt h2L]; ring
      have ha1 : ((2 ^ L + k : ℕ) : ℝ) / ((2 ^ (L + 1) : ℕ) : ℝ) =
          (((k : ℝ) / ((2 ^ L : ℕ) : ℝ)) + 1) / 2 := by
        push_cast; field_simp [ne_of_gt h2L]; ring
      rw [ha0, ha1]
      ring
    have hsum_eq :
        (∑ k ∈ Finset.range (2 ^ L),
          (‖coef (2 ^ (L + 1)) (fullDigitPhase 2 α) k‖ ^ (2 - η) *
            vFun ((k : ℝ) / ((2 ^ (L + 1) : ℕ) : ℝ)) +
          ‖coef (2 ^ (L + 1)) (fullDigitPhase 2 α) (2 ^ L + k)‖ ^ (2 - η) *
            vFun (((2 ^ L + k : ℕ) : ℝ) / ((2 ^ (L + 1) : ℕ) : ℝ)))) =
        ∑ k ∈ Finset.range (2 ^ L),
          ‖coef (2 ^ L) (fullDigitPhase 2 α) k‖ ^ (2 - η) *
            TBin η α vFun ((k : ℝ) / ((2 ^ L : ℕ) : ℝ)) :=
      Finset.sum_congr rfl hterm
    rw [show 2 ^ L * 2 = 2 ^ (L + 1) by ring]
    rw [hsum_eq]
    have hstep :
        ∑ k ∈ Finset.range (2 ^ L),
          ‖coef (2 ^ L) (fullDigitPhase 2 α) k‖ ^ (2 - η) *
            TBin η α vFun ((k : ℝ) / ((2 ^ L : ℕ) : ℝ)) ≤
        ∑ k ∈ Finset.range (2 ^ L),
          ‖coef (2 ^ L) (fullDigitPhase 2 α) k‖ ^ (2 - η) *
            ((1 + (29 / 4) * η ^ 2) * vFun ((k : ℝ) / ((2 ^ L : ℕ) : ℝ))) := by
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_left
        (binary_supereigenfunction_sharp ((k : ℝ) / ((2 ^ L : ℕ) : ℝ)) α hη)
        (Real.rpow_nonneg (norm_nonneg _) _)
    have hpull :
        ∑ k ∈ Finset.range (2 ^ L),
          ‖coef (2 ^ L) (fullDigitPhase 2 α) k‖ ^ (2 - η) *
            ((1 + (29 / 4) * η ^ 2) * vFun ((k : ℝ) / ((2 ^ L : ℕ) : ℝ))) =
        (1 + (29 / 4) * η ^ 2) *
          ∑ k ∈ Finset.range (2 ^ L),
            ‖coef (2 ^ L) (fullDigitPhase 2 α) k‖ ^ (2 - η) *
              vFun ((k : ℝ) / ((2 ^ L : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _; ring
    rw [hpull] at hstep
    calc _ ≤ (1 + (29 / 4) * η ^ 2) *
              ∑ k ∈ Finset.range (2 ^ L),
                ‖coef (2 ^ L) (fullDigitPhase 2 α) k‖ ^ (2 - η) *
                  vFun ((k : ℝ) / ((2 ^ L : ℕ) : ℝ)) := hstep
      _ ≤ (1 + (29 / 4) * η ^ 2) * (1 + (29 / 4) * η ^ 2) ^ L :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (1 + (29 / 4) * η ^ 2) ^ (L + 1) := by ring

/-- **Unconditional `L`-Step Binary DFT `L^{2-η}` Norm Bound (`PROVED`):**
For every `L : ℕ` and every `α : ℝ` with `η = |sin(πα)| ≤ 1/2`,
`∑ h < 2^L, ‖coef (2^L) (fullDigitPhase 2 α) h‖^(2 - η) ≤ (1 + (29/4) η²)^L`. -/
theorem binary_dft_l2_minus_eta_bound (L : ℕ) (α : ℝ)
    (hη : |Real.sin (Real.pi * α)| ≤ 1 / 2) :
    binaryFullDigitL2MinusEta L |Real.sin (Real.pi * α)| α ≤
      (1 + (29 / 4) * |Real.sin (Real.pi * α)| ^ 2) ^ L := by
  unfold binaryFullDigitL2MinusEta
  calc ∑ h ∈ Finset.range (2 ^ L),
          ‖coef (2 ^ L) (fullDigitPhase 2 α) h‖ ^ (2 - |Real.sin (Real.pi * α)|)
      ≤ ∑ h ∈ Finset.range (2 ^ L),
          ‖coef (2 ^ L) (fullDigitPhase 2 α) h‖ ^ (2 - |Real.sin (Real.pi * α)|) *
            vFun ((h : ℝ) / ((2 ^ L : ℕ) : ℝ)) := by
        apply Finset.sum_le_sum
        intro h _
        exact le_mul_of_one_le_right (Real.rpow_nonneg (norm_nonneg _) _) (vFun_ge_one _)
    _ ≤ (1 + (29 / 4) * |Real.sin (Real.pi * α)| ^ 2) ^ L :=
        binary_dft_l2_minus_eta_weighted L α hη

/-- **Power-of-`2^L` Form of the Binary `L^{2-η}` Norm Bound (`PROVED`):**
`binaryFullDigitL2MinusEta L η α ≤ (2^L)^((29/4) * η² / log 2)` for `η = |sin(πα)| ≤ 1/2`. -/
theorem binary_dft_l2_minus_eta_rpow_bound (L : ℕ) (α : ℝ)
    (hη : |Real.sin (Real.pi * α)| ≤ 1 / 2) :
    binaryFullDigitL2MinusEta L |Real.sin (Real.pi * α)| α ≤
      ((2 ^ L : ℕ) : ℝ) ^ ((29 / 4) * |Real.sin (Real.pi * α)| ^ 2 / Real.log 2) := by
  set η := |Real.sin (Real.pi * α)|
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := binary_dft_l2_minus_eta_bound L α hη
  have h2 : (1 + (29 / 4) * η ^ 2) ^ L ≤ Real.exp ((L : ℝ) * ((29 / 4) * η ^ 2)) := by
    have hexp : 1 + (29 / 4) * η ^ 2 ≤ Real.exp ((29 / 4) * η ^ 2) := by
      have := Real.add_one_le_exp ((29 / 4) * η ^ 2)
      linarith
    calc (1 + (29 / 4) * η ^ 2) ^ L
        ≤ (Real.exp ((29 / 4) * η ^ 2)) ^ L := pow_le_pow_left₀ (by positivity) hexp L
      _ = Real.exp ((L : ℝ) * ((29 / 4) * η ^ 2)) := by rw [← Real.exp_natCast_mul]
  have h3 : Real.exp ((L : ℝ) * ((29 / 4) * η ^ 2)) =
      ((2 ^ L : ℕ) : ℝ) ^ ((29 / 4) * η ^ 2 / Real.log 2) := by
    have h2L_pos : (0 : ℝ) < ((2 ^ L : ℕ) : ℝ) := by positivity
    rw [Real.rpow_def_of_pos h2L_pos]
    congr 1
    push_cast
    rw [Real.log_pow]
    field_simp [ne_of_gt hlog2]
  linarith

/-! ## High-Height Progression Bound from `RedM.WeilKloosterman` (Literature Input Only) -/

/-- **High-height Bombieri–Vinogradov transfer from Weil's Kloosterman bound (`PROVED-FROM-LITERATURE-INPUT`):**
From the sole printed literature input `RedM.WeilKloosterman` (Weil 1948 / Iwaniec–Kowalski Cor. 11.12),
for every `θ ∈ (0, 4/9)` and `σ > 0`, any frequency `ξ` whose height on `[N^(1 - η₀), N]` is at least
`M^(σ/2)` satisfies power-saving Bombieri–Vinogradov `∑_{q ≤ N^θ} ‖progSum f ξ y a q‖ ≤ K * N^(1 - c)`
for all `f ∈ {Λ, μ, λ}`. -/
theorem high_height_prog_bound_of_weil (hW : RedM.WeilKloosterman)
    (θ σ : ℝ) (hθ1 : 0 < θ) (hθ2 : θ < 4 / 9) (hσ1 : 0 < σ) (hσ2 : σ < 1 / 2) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ < 1 ∧
      ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 ≤ K ∧
        ∀ (N : ℕ), 2 ≤ N → (2 : ℝ) ≤ (N : ℝ) ^ (1 - η₀) →
        ∀ (ξ : ℝ), (∀ M : ℝ, (N : ℝ) ^ (1 - η₀) ≤ M → M ≤ N → heightAtLeast M ξ (M ^ (σ / 2))) →
        ∀ f ∈ ({vonMangoldtC, moebiusC, liouville} : Set (ℕ → ℂ)),
        ∀ (a y : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) → (∀ q, y q ≤ N) →
          ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ⌋₊, ‖progSum f ξ y a q‖ ≤
            (1 + Real.log N) * (2 * (N : ℝ) ^ (1 - η₀) * (1 + Real.log N) + (N : ℝ) ^ θ) +
            (Real.log N / Real.log 2) *
              ((2 + Real.log N / Real.log 2) * (K * (N : ℝ) ^ (1 - c))) := by
  have hI : headlineInterior := (DigitSums.H1.headlineB6_of_weil hW).1
  set θ' := (θ + 4 / 9) / 2 with hθ'
  have hθ'0 : 0 < θ' := by rw [hθ']; linarith
  have hθ'1 : θ' < 4 / 9 := by rw [hθ']; linarith
  obtain ⟨c0, hc0, K0, hK0⟩ := hI θ' hθ'0 hθ'1 (σ / 2) (by linarith) (by linarith)
  have hIB := MiddleBlock.intBound_of θ' (σ / 2) c0 K0 hK0
  set η₀ := min (1 / 2) ((θ' - θ) / θ') with hη₀
  have hη₀_pos : 0 < η₀ := lt_min (by norm_num) (div_pos (by rw [hθ']; linarith) hθ'0)
  have hη₀_lt1 : η₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hη₀_θ : θ ≤ (1 - η₀) * θ' := by
    have h1 : η₀ ≤ (θ' - θ) / θ' := min_le_right _ _
    have h2 : η₀ * θ' ≤ θ' - θ := by rwa [le_div_iff₀ hθ'0] at h1
    nlinarith
  refine ⟨η₀, hη₀_pos, hη₀_lt1, min c0 (1 / 2), lt_min hc0 (by norm_num),
    max K0 0, le_max_right _ _, ?_⟩
  intro N hN2 hX0 ξ hξ f hf a y ha hy
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < N := by linarith
  have hX0N : (N : ℝ) ^ (1 - η₀) ≤ N := by
    calc (N : ℝ) ^ (1 - η₀) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = N := Real.rpow_one _
  have hθX : (N : ℝ) ^ θ ≤ ((N : ℝ) ^ (1 - η₀)) ^ θ' := by
    rw [← Real.rpow_mul hNpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hN1 hη₀_θ
  exact MiddleBlock.prog_bound θ θ' (σ / 2) (min c0 (1 / 2)) (max K0 0) hIB
    (le_trans (min_le_right _ _) (by norm_num)) (le_max_right _ _)
    hθ1.le (by linarith) hθ'0.le N ((N : ℝ) ^ (1 - η₀)) hX0 hX0N hθX ξ hξ f hf a ha y hy

end DigitSums.H1.V36a.Item1

#print axioms DigitSums.H1.V36a.Item1.binary_T2_one
#print axioms DigitSums.H1.V36a.Item1.binary_T2_vFun_contraction
#print axioms DigitSums.H1.V36a.Item1.rpow_sub_self_le
#print axioms DigitSums.H1.V36a.Item1.binary_supereigenfunction_sharp
#print axioms DigitSums.H1.V36a.Item1.q10956_supereigenfunction_137_16
#print axioms DigitSums.H1.V36a.Item1.q10956_linear_angle_radius
#print axioms DigitSums.H1.V36a.Item1.binary_dft_l2_minus_eta_bound
#print axioms DigitSums.H1.V36a.Item1.binary_dft_l2_minus_eta_rpow_bound
#print axioms DigitSums.H1.V36a.Item1.high_height_prog_bound_of_weil
