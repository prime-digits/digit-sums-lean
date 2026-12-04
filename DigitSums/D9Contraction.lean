import DigitSums.D9Finish5
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Matrix.Basic

/-!
# D9: Fourier Contraction Clauses (`lem:bgr-phi`, `lem:bgr-2step`, `lem:bgr-3step-add`, `lem:bgr-pairing`)

Paper: `papers/D9-carries/carries_every_base.tex` (Section 4).

This module formalizes the contraction inequalities left open in D9's Formal-verification paragraph:
1. `phi_g_bound` (`lem:bgr-phi`): `|φ_g(θ)| ≤ exp(-4 θ² / g)` for `g ≥ 2`, `|θ| ≤ 1/2`.
2. `two_step_interior_contraction` (`lem:bgr-2step`): full complex 2-step interior-digit
   transfer-matrix contraction `‖M(b₁, zω) M(b₂, z^g ω)‖_∞ ≤ 1 - 1 / (16 π² g⁷)` for all `g ≥ 3`,
   `b₁, b₂ ∈ {1, …, g-2}`, `ω = e((2k+1)/(g-1))`, and `θ ∈ ℝ`.
3. `three_step_add_contraction` and `three_step_prod_contraction` (`lem:bgr-3step-add`):
   full `θ`-perturbation extending `D9Finish5.three_step_one` from `z = 1` to all `θ ∈ ℝ`:
   `‖M(b₁, z) M(b₂, z^g) M(b₃, z^{g²})‖_∞ ≤ 1 - 1 / (16 π² g⁹)` for every non-flat `(b₁, b₂)`
   and `b₃ < g`, plus the greedy `⌊(N₀ - 1)/3⌋` disjoint 3-block matrix-product contraction bound.
4. `pairing_block_contraction`, `pairing_block_contraction_univ`, and `pairing_block_contraction_int`
   (`lem:bgr-pairing` contraction clause): the single-block pairing contraction
   `≤ 1 - 2 g⁻⁵ (1 - |cos(π m (g-1) α)|)` and the universal bound `≤ 1 - g⁻⁵ ‖2(g-1)α‖²`
   for `m ∈ {1, 2}`, together with `K`-block product induction.
-/

namespace DigitSums
namespace D9Contraction

open DigitSums.D9Finish5 Finset Real

/-! ## 1. Distance to the nearest integer and basic `e(x) = exp(2πix)` estimates -/

/-- Distance from `x : ℝ` to the nearest integer: `‖x‖ = |x - round x|`. -/
noncomputable def distInt (x : ℝ) : ℝ := |x - round x|

theorem distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

theorem distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := abs_sub_round x

theorem distInt_le_abs_sub_int (x : ℝ) (k : ℤ) : distInt x ≤ |x - k| := by
  unfold distInt
  by_cases h : k = round x
  · rw [h]
  · have h1 : (1 : ℝ) ≤ |(round x : ℝ) - (k : ℝ)| := by
      have hz : (1 : ℤ) ≤ |round x - k| := by
        rcases le_or_gt 0 (round x - k) with h0 | h0
        · rw [abs_of_nonneg h0]; omega
        · rw [abs_of_neg h0]; omega
      exact_mod_cast hz
    have h2 : |x - round x| ≤ 1 / 2 := abs_sub_round x
    have h3 : |(round x : ℝ) - (k : ℝ)| ≤ |x - round x| + |x - k| := by
      have e : (round x : ℝ) - (k : ℝ) = -(x - round x) + (x - k) := by ring
      rw [e]; exact (abs_add_le _ _).trans (by rw [abs_neg])
    linarith

theorem distInt_le_abs (x : ℝ) : distInt x ≤ |x| := by
  simpa using distInt_le_abs_sub_int x 0

theorem distInt_nat_mul_le (m : ℕ) (x : ℝ) : distInt ((m : ℝ) * x) ≤ (m : ℝ) * distInt x := by
  have h := distInt_le_abs_sub_int ((m : ℝ) * x) ((m : ℤ) * round x)
  calc distInt ((m : ℝ) * x)
      ≤ |(m : ℝ) * x - ((m : ℤ) * round x : ℤ)| := h
    _ = |(m : ℝ) * (x - round x)| := by push_cast; ring_nf
    _ = (m : ℝ) * |x - round x| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    _ = (m : ℝ) * distInt x := rfl

theorem distInt_mul_eq_of_lt {g : ℕ} (hg : 1 ≤ g) {θ : ℝ}
    (hθ : distInt θ < 1 / (4 * (g : ℝ))) :
    distInt ((g : ℝ) * θ) = (g : ℝ) * distInt θ := by
  have hg_pos : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  set r := θ - round θ
  have hr : |r| = distInt θ := rfl
  have hgr : |(g : ℝ) * r| < 1 / 4 := by
    rw [abs_mul, abs_of_pos hg_pos, hr]
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * g)).mp hθ
    linarith
  have hround : round ((g : ℝ) * θ) = (g : ℤ) * round θ := by
    rw [round_eq_iff, Set.mem_Ico]
    have hsplit : (g : ℝ) * θ - ((g : ℤ) * round θ : ℤ) = (g : ℝ) * r := by
      push_cast; simp only [r]; ring
    have hab := abs_lt.mp hgr
    constructor <;> linarith
  unfold distInt
  rw [hround]
  have hsplit : (g : ℝ) * θ - (((g : ℤ) * round θ : ℤ) : ℝ) = (g : ℝ) * r := by
    push_cast; simp only [r]; ring
  rw [hsplit, abs_mul, abs_of_pos hg_pos]

theorem ee_eq_exp_I (x : ℝ) : ee x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
  unfold ee; congr 1; push_cast; ring

theorem norm_ee (x : ℝ) : ‖ee x‖ = 1 := by
  rw [ee_eq_exp_I, Complex.norm_exp_ofReal_mul_I]

theorem ee_pow_nat (x : ℝ) (n : ℕ) : (ee x) ^ n = ee ((n : ℝ) * x) := by
  unfold ee
  rw [← Complex.exp_nat_mul]
  congr 1; push_cast; ring

theorem ee_sub_int (x : ℝ) (k : ℤ) : ee (x - k) = ee x := by
  have h : x - (k : ℝ) = x + ((-k : ℤ) : ℝ) := by push_cast; ring
  rw [h, ee_add, ee_int, mul_one]

/-- `‖e(x) - 1‖ ≤ 2 π ‖x‖`. -/
theorem norm_ee_sub_one_le (x : ℝ) : ‖ee x - 1‖ ≤ 2 * Real.pi * distInt x := by
  set r := x - round x
  have he : ee x = ee r := (ee_sub_int x (round x)).symm
  rw [he, ee_eq_exp_I]
  set t : ℝ := 2 * Real.pi * r
  have hsq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 ≤ t ^ 2 := by
    rw [Complex.exp_mul_I]
    have hre : (Complex.cos t + Complex.sin t * Complex.I - 1).re = Real.cos t - 1 := by
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
    have him : (Complex.cos t + Complex.sin t * Complex.I - 1).im = Real.sin t := by
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have htrig : (Real.cos t - 1) * (Real.cos t - 1) + Real.sin t * Real.sin t =
        4 * (Real.sin (t / 2)) ^ 2 := by
      have hc : Real.cos t = 1 - 2 * (Real.sin (t / 2)) ^ 2 := by
        have := Real.cos_two_mul' (t / 2)
        have h2 : 2 * (t / 2) = t := by ring
        rw [h2] at this
        have hsc := Real.sin_sq_add_cos_sq (t / 2)
        linarith
      have hsc := Real.sin_sq_add_cos_sq t
      nlinarith
    rw [htrig]
    have hsin : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
    have hsin2 : (Real.sin (t / 2)) ^ 2 ≤ (t / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    linarith
  have h1 : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ |t| := by
    nlinarith [norm_nonneg (Complex.exp ((t : ℂ) * Complex.I) - 1), abs_nonneg t, sq_abs t]
  have ht : |t| = 2 * Real.pi * distInt x := by
    simp only [t, distInt, r, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  linarith

/-- `‖1 + e(x)‖ = 2 |cos(π x)|`. -/
theorem norm_one_add_ee (x : ℝ) : ‖1 + ee x‖ = 2 * |Real.cos (Real.pi * x)| := by
  have hsq : ‖1 + ee x‖ ^ 2 = (2 * |Real.cos (Real.pi * x)|) ^ 2 := by
    rw [ee_eq_exp_I, Complex.exp_mul_I]
    set t : ℝ := 2 * Real.pi * x
    have hre : (1 + (Complex.cos t + Complex.sin t * Complex.I)).re = 1 + Real.cos t := by
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
    have him : (1 + (Complex.cos t + Complex.sin t * Complex.I)).im = Real.sin t := by
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hsc := Real.sin_sq_add_cos_sq t
    have hc : Real.cos t = 2 * (Real.cos (Real.pi * x)) ^ 2 - 1 := by
      have := Real.cos_two_mul (Real.pi * x)
      have h2 : 2 * (Real.pi * x) = t := by ring
      rw [h2] at this; exact this
    rw [mul_pow, sq_abs]
    nlinarith
  have hnn1 : 0 ≤ ‖1 + ee x‖ := norm_nonneg _
  have hnn2 : 0 ≤ 2 * |Real.cos (Real.pi * x)| := by positivity
  nlinarith

/-- Jordan's inequality on `[-1/2, 1/2]`: `2 |r| ≤ |sin(π r)|` for `|r| ≤ 1/2`. -/
theorem two_mul_abs_le_abs_sin_pi {r : ℝ} (hr : |r| ≤ 1 / 2) :
    2 * |r| ≤ |Real.sin (Real.pi * r)| := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hu : 0 ≤ Real.pi * |r| ∧ Real.pi * |r| ≤ Real.pi / 2 := by
    constructor <;> nlinarith [abs_nonneg r]
  have hJ := Real.mul_le_sin hu.1 hu.2
  have h1 : 2 / Real.pi * (Real.pi * |r|) = 2 * |r| := by field_simp [ne_of_gt hpi]
  rw [h1] at hJ
  rcases le_or_gt 0 r with hr0 | hr0
  · rw [abs_of_nonneg hr0] at hJ ⊢
    exact hJ.trans (le_abs_self _)
  · rw [abs_of_neg hr0] at hJ ⊢
    have hneg : Real.sin (Real.pi * (-r)) = -Real.sin (Real.pi * r) := by
      rw [mul_neg, Real.sin_neg]
    rw [hneg] at hJ
    exact hJ.trans (neg_le_abs _)

/-- `1 - |cos(π x)| ≥ 2 ‖x‖²` for every `x : ℝ`. -/
theorem one_sub_abs_cos_pi_ge (x : ℝ) :
    2 * (distInt x) ^ 2 ≤ 1 - |Real.cos (Real.pi * x)| := by
  set r := x - round x
  have hr : |r| ≤ 1 / 2 := abs_sub_round x
  have hcos_eq : |Real.cos (Real.pi * x)| = |Real.cos (Real.pi * r)| := by
    have hx : Real.pi * x = Real.pi * r + (round x : ℤ) * Real.pi := by
      simp only [r]; ring
    rw [hx, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [hcos_eq]
  have hsin := two_mul_abs_le_abs_sin_pi hr
  have hsin_sq : 4 * (distInt x) ^ 2 ≤ (Real.sin (Real.pi * r)) ^ 2 := by
    have h1 : (2 * |r|) ^ 2 ≤ |Real.sin (Real.pi * r)| ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsin 2
    have h2 : (2 * |r|) ^ 2 = 4 * (distInt x) ^ 2 := by
      simp only [distInt, r, mul_pow, sq_abs]; norm_num
    rw [sq_abs] at h1; linarith
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * r)
  have hc1 : |Real.cos (Real.pi * r)| ≤ 1 := Real.abs_cos_le_one _
  have hfact : (1 - |Real.cos (Real.pi * r)|) * (1 + |Real.cos (Real.pi * r)|) =
      (Real.sin (Real.pi * r)) ^ 2 := by
    nlinarith [sq_abs (Real.cos (Real.pi * r))]
  nlinarith [abs_nonneg (Real.cos (Real.pi * r))]

/-- `‖1 + e(x)‖ ≤ 2 - 4 ‖x‖²`. -/
theorem norm_one_add_ee_le (x : ℝ) : ‖1 + ee x‖ ≤ 2 - 4 * (distInt x) ^ 2 := by
  rw [norm_one_add_ee]
  linarith [one_sub_abs_cos_pi_ge x]

/-! ## 2. Lemma `lem:bgr-phi` -/

/-- The centered base-`g` digit characteristic function `φ_g(θ)`. -/
noncomputable def phi_g (g : ℕ) (θ : ℝ) : ℂ :=
  (1 / (g : ℂ)) * ∑ k ∈ range g, ee (θ * ((k : ℝ) - ((g : ℝ) - 1) / 2))

/-- **Lemma `lem:bgr-phi`.**
Paper: D9 §4.5, Lemma \ref{lem:bgr-phi}: for `g ≥ 2` and `|θ| ≤ 1/2`,
`|φ_g(θ)| ≤ exp(-4 θ² / g)`.  100% unconditional. -/
theorem phi_g_bound {g : ℕ} (hg : 2 ≤ g) {θ : ℝ} (hθ : |θ| ≤ 1 / 2) :
    ‖phi_g g θ‖ ≤ Real.exp (-4 * θ ^ 2 / (g : ℝ)) := by
  have hg_pos : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  -- Factor out the global phase `ee (-θ * (g - 1) / 2)`
  have hshift : ‖phi_g g θ‖ = (1 / (g : ℝ)) * ‖∑ k ∈ range g, ee (θ * (k : ℝ))‖ := by
    unfold phi_g
    have hfac : ∑ k ∈ range g, ee (θ * ((k : ℝ) - ((g : ℝ) - 1) / 2)) =
        ee (-(θ * (((g : ℝ) - 1) / 2))) * ∑ k ∈ range g, ee (θ * (k : ℝ)) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [← ee_add]; congr 1; ring
    rw [hfac, norm_mul, norm_mul, norm_ee, one_mul, one_div, norm_inv, Complex.norm_natCast, one_div]
  -- Compute `‖∑_{k < g} ee (θ k)‖² = g² - ∑_{k, k' < g} (1 - cos(2πθ(k - k')))`
  have hsum_sq : ‖∑ k ∈ range g, ee (θ * (k : ℝ))‖ ^ 2 =
      (g : ℝ) ^ 2 - ∑ k ∈ range g, ∑ k' ∈ range g,
        (1 - Real.cos (2 * Real.pi * θ * ((k : ℝ) - (k' : ℝ)))) := by
    have hre : (∑ k ∈ range g, ee (θ * (k : ℝ))).re =
        ∑ k ∈ range g, Real.cos (2 * Real.pi * θ * (k : ℝ)) := by
      rw [Complex.re_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [ee_eq_exp_I, Complex.exp_mul_I]
      simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
        Complex.sin_ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      congr 1; ring
    have him : (∑ k ∈ range g, ee (θ * (k : ℝ))).im =
        ∑ k ∈ range g, Real.sin (2 * Real.pi * θ * (k : ℝ)) := by
      rw [Complex.im_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [ee_eq_exp_I, Complex.exp_mul_I]
      simp only [Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, Complex.sin_ofReal_re,
        Complex.sin_ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
      congr 1; ring
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him, sum_mul_sum, sum_mul_sum,
      ← sum_add_distrib]
    have hinner : ∀ k ∈ range g,
        (∑ k' ∈ range g, Real.cos (2 * Real.pi * θ * k) * Real.cos (2 * Real.pi * θ * k')) +
        (∑ k' ∈ range g, Real.sin (2 * Real.pi * θ * k) * Real.sin (2 * Real.pi * θ * k')) =
        ∑ k' ∈ range g, Real.cos (2 * Real.pi * θ * ((k : ℝ) - (k' : ℝ))) := by
      intro k _
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k' _ => ?_
      rw [← Real.cos_sub]; congr 1; ring
    rw [sum_congr rfl hinner]
    have hsub : ∑ k ∈ range g, ∑ k' ∈ range g,
        (1 - Real.cos (2 * Real.pi * θ * ((k : ℝ) - (k' : ℝ)))) =
        (g : ℝ) ^ 2 - ∑ k ∈ range g, ∑ k' ∈ range g,
          Real.cos (2 * Real.pi * θ * ((k : ℝ) - (k' : ℝ))) := by
      simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
      ring
    linarith
  -- Lower bound the double sum by the `2(g - 1)` adjacent pairs `(k, k+1)` and `(k+1, k)`
  have h1sub : 2 * (g - 1 : ℕ) * (1 - Real.cos (2 * Real.pi * θ)) ≤
      ∑ k ∈ range g, ∑ k' ∈ range g,
        (1 - Real.cos (2 * Real.pi * θ * ((k : ℝ) - (k' : ℝ)))) := by
    -- Split by `k' = k + 1` (for `k < g - 1`) and `k' = k - 1` (for `1 ≤ k < g`)
    have hterm_nn : ∀ k k' : ℕ, 0 ≤ 1 - Real.cos (2 * Real.pi * θ * ((k : ℝ) - (k' : ℝ))) := by
      intro k k'; linarith [Real.cos_le_one (2 * Real.pi * θ * ((k : ℝ) - (k' : ℝ)))]
    have hrow : ∀ k ∈ range g,
        ((if k + 1 < g then 1 - Real.cos (2 * Real.pi * θ) else 0) +
         (if 1 ≤ k then 1 - Real.cos (2 * Real.pi * θ) else 0)) ≤
        ∑ k' ∈ range g, (1 - Real.cos (2 * Real.pi * θ * ((k : ℝ) - (k' : ℝ)))) := by
      intro k hk
      rw [mem_range] at hk
      by_cases h1 : k + 1 < g <;> by_cases h2 : 1 ≤ k
      · simp only [h1, h2, ↓reduceIte]
        have hmem1 : k + 1 ∈ range g := mem_range.mpr h1
        have hmem2 : k - 1 ∈ range g := mem_range.mpr (by omega)
        have hne : k + 1 ≠ k - 1 := by omega
        have hsub : ({k + 1, k - 1} : Finset ℕ) ⊆ range g := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hle := sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hterm_nn k x)
        rw [sum_pair hne] at hle
        have hc1 : Real.cos (2 * Real.pi * θ * ((k : ℝ) - ((k + 1 : ℕ) : ℝ))) =
            Real.cos (2 * Real.pi * θ) := by
          have : 2 * Real.pi * θ * ((k : ℝ) - ((k + 1 : ℕ) : ℝ)) = -(2 * Real.pi * θ) := by
            push_cast; ring
          rw [this, Real.cos_neg]
        have hc2 : Real.cos (2 * Real.pi * θ * ((k : ℝ) - ((k - 1 : ℕ) : ℝ))) =
            Real.cos (2 * Real.pi * θ) := by
          have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub h2
          rw [this]; congr 1; ring
        rw [hc1, hc2] at hle; exact hle
      · simp only [h1, h2, ↓reduceIte, add_zero]
        have hmem1 : k + 1 ∈ range g := mem_range.mpr h1
        have hle := single_le_sum (fun x _ => hterm_nn k x) hmem1
        have hc1 : Real.cos (2 * Real.pi * θ * ((k : ℝ) - ((k + 1 : ℕ) : ℝ))) =
            Real.cos (2 * Real.pi * θ) := by
          have : 2 * Real.pi * θ * ((k : ℝ) - ((k + 1 : ℕ) : ℝ)) = -(2 * Real.pi * θ) := by
            push_cast; ring
          rw [this, Real.cos_neg]
        rw [hc1] at hle; exact hle
      · simp only [h1, h2, ↓reduceIte, zero_add]
        have hmem2 : k - 1 ∈ range g := mem_range.mpr (by omega)
        have hle := single_le_sum (fun x _ => hterm_nn k x) hmem2
        have hc2 : Real.cos (2 * Real.pi * θ * ((k : ℝ) - ((k - 1 : ℕ) : ℝ))) =
            Real.cos (2 * Real.pi * θ) := by
          have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub h2
          rw [this]; congr 1; ring
        rw [hc2] at hle; exact hle
      · simp only [h1, h2, ↓reduceIte, add_zero]
        exact sum_nonneg fun x _ => hterm_nn k x
    have hsum_rows := sum_le_sum hrow
    have hcount1 : ∑ k ∈ range g, (if k + 1 < g then 1 - Real.cos (2 * Real.pi * θ) else 0) =
        ((g - 1 : ℕ) : ℝ) * (1 - Real.cos (2 * Real.pi * θ)) := by
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
      congr 1; norm_cast
      have : (range g).filter (fun k => k + 1 < g) = range (g - 1) := by
        ext k; simp only [mem_filter, mem_range]; omega
      rw [this, card_range]
    have hcount2 : ∑ k ∈ range g, (if 1 ≤ k then 1 - Real.cos (2 * Real.pi * θ) else 0) =
        ((g - 1 : ℕ) : ℝ) * (1 - Real.cos (2 * Real.pi * θ)) := by
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
      congr 1; norm_cast
      have : (range g).filter (fun k => 1 ≤ k) = Ico 1 g := by
        ext k; simp only [mem_filter, mem_range, mem_Ico]; omega
      rw [this, Nat.card_Ico]
    rw [sum_add_distrib, hcount1, hcount2] at hsum_rows
    linarith
  -- `1 - cos(2πθ) = 2 sin²(πθ) ≥ 8 θ²`
  have hcos_lb : 8 * θ ^ 2 ≤ 1 - Real.cos (2 * Real.pi * θ) := by
    have hsin := two_mul_abs_le_abs_sin_pi hθ
    have hsin2 : 4 * θ ^ 2 ≤ (Real.sin (Real.pi * θ)) ^ 2 := by
      have : (2 * |θ|) ^ 2 ≤ |Real.sin (Real.pi * θ)| ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsin 2
      rw [mul_pow, sq_abs, sq_abs] at this; linarith
    have hc : Real.cos (2 * Real.pi * θ) = 1 - 2 * (Real.sin (Real.pi * θ)) ^ 2 := by
      have := Real.cos_two_mul' (Real.pi * θ)
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * θ)
      have h2 : 2 * (Real.pi * θ) = 2 * Real.pi * θ := by ring
      rw [h2] at this; linarith
    linarith
  -- Combine into `‖phi_g g θ‖² ≤ 1 - 8 θ² / g ≤ exp(-8 θ² / g)`
  have hg1 : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := Nat.cast_sub (by omega)
  have hsq_le : ‖phi_g g θ‖ ^ 2 ≤ 1 - 8 * θ ^ 2 / (g : ℝ) := by
    rw [hshift, mul_pow, hsum_sq]
    have h1 : 16 * ((g : ℝ) - 1) * θ ^ 2 ≤
        ∑ k ∈ range g, ∑ k' ∈ range g,
          (1 - Real.cos (2 * Real.pi * θ * ((k : ℝ) - (k' : ℝ)))) := by
      have hnn : (0 : ℝ) ≤ (g - 1 : ℕ) := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left hcos_lb (by linarith : (0 : ℝ) ≤ 2 * (g - 1 : ℕ))
      rw [hg1] at this h1sub; linarith
    have h2 : 8 * (g : ℝ) * θ ^ 2 ≤ 16 * ((g : ℝ) - 1) * θ ^ 2 := by
      have hgr : (2 : ℝ) ≤ g := by exact_mod_cast hg
      nlinarith [sq_nonneg θ]
    have hnum : ‖∑ k ∈ range g, ee (θ * (k : ℝ))‖ ^ 2 ≤ (g : ℝ) ^ 2 - 8 * (g : ℝ) * θ ^ 2 := by
      linarith
    have hdiv : (1 / (g : ℝ)) ^ 2 * ((g : ℝ) ^ 2 - 8 * (g : ℝ) * θ ^ 2) =
        1 - 8 * θ ^ 2 / (g : ℝ) := by field_simp [ne_of_gt hg_pos]
    calc (1 / (g : ℝ)) ^ 2 * ((g : ℝ) ^ 2 - ∑ k ∈ range g, ∑ k' ∈ range g,
            (1 - Real.cos (2 * Real.pi * θ * ((k : ℝ) - (k' : ℝ)))))
        ≤ (1 / (g : ℝ)) ^ 2 * ((g : ℝ) ^ 2 - 8 * (g : ℝ) * θ ^ 2) := by
          gcongr; linarith
      _ = 1 - 8 * θ ^ 2 / (g : ℝ) := hdiv
  have hexp : 1 - 8 * θ ^ 2 / (g : ℝ) ≤ (Real.exp (-4 * θ ^ 2 / (g : ℝ))) ^ 2 := by
    rw [← Real.exp_nat_mul]
    have harg : (2 : ℕ) * (-4 * θ ^ 2 / (g : ℝ)) = -(8 * θ ^ 2 / (g : ℝ)) := by push_cast; ring
    rw [harg]
    linarith [Real.add_one_le_exp (-(8 * θ ^ 2 / (g : ℝ)))]
  have hfinal_sq : ‖phi_g g θ‖ ^ 2 ≤ (Real.exp (-4 * θ ^ 2 / (g : ℝ))) ^ 2 := hsq_le.trans hexp
  nlinarith [norm_nonneg (phi_g g θ), Real.exp_pos (-4 * θ ^ 2 / (g : ℝ))]

/-! ## 3. Complex transfer matrices `M(b, w)` and `ℓ^∞` operator norm -/

/-- The `2 × 2` carry-parity transfer matrix `M(b, w)` of Lemmas `lem:bgr-2step` and
`lem:bgr-3step-add`, with empty sums equal to `0` when `b = 0` or `b = g - 1`. -/
noncomputable def matM (g b : ℕ) (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    (1 / (g : ℂ)) * match i, j with
      | 0, 0 => ∑ u ∈ range (b + 1), w ^ u
      | 0, 1 => -(∑ u ∈ Ico (b + 1) g, w ^ u)
      | 1, 0 => ∑ u ∈ range b, w ^ u
      | 1, 1 => -(∑ u ∈ Ico b g, w ^ u)

/-- The `ℓ^∞` operator norm (maximum row `ℓ¹` sum) of a `2 × 2` complex matrix. -/
noncomputable def infNorm (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  max (‖A 0 0‖ + ‖A 0 1‖) (‖A 1 0‖ + ‖A 1 1‖)

theorem infNorm_nonneg (A : Matrix (Fin 2) (Fin 2) ℂ) : 0 ≤ infNorm A :=
  le_trans (add_nonneg (norm_nonneg _) (norm_nonneg _)) (le_max_left _ _)

theorem infNorm_le_iff {A : Matrix (Fin 2) (Fin 2) ℂ} {c : ℝ} :
    infNorm A ≤ c ↔ ‖A 0 0‖ + ‖A 0 1‖ ≤ c ∧ ‖A 1 0‖ + ‖A 1 1‖ ≤ c :=
  max_le_iff

theorem infNorm_one : infNorm (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  simp [infNorm]

theorem infNorm_add_le (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    infNorm (A + B) ≤ infNorm A + infNorm B := by
  rw [infNorm_le_iff]
  have hA0 : ‖A 0 0‖ + ‖A 0 1‖ ≤ infNorm A := le_max_left _ _
  have hA1 : ‖A 1 0‖ + ‖A 1 1‖ ≤ infNorm A := le_max_right _ _
  have hB0 : ‖B 0 0‖ + ‖B 0 1‖ ≤ infNorm B := le_max_left _ _
  have hB1 : ‖B 1 0‖ + ‖B 1 1‖ ≤ infNorm B := le_max_right _ _
  constructor
  · have t0 := norm_add_le (A 0 0) (B 0 0)
    have t1 := norm_add_le (A 0 1) (B 0 1)
    simp only [Matrix.add_apply]; linarith
  · have t0 := norm_add_le (A 1 0) (B 1 0)
    have t1 := norm_add_le (A 1 1) (B 1 1)
    simp only [Matrix.add_apply]; linarith

theorem infNorm_mul_le (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    infNorm (A * B) ≤ infNorm A * infNorm B := by
  rw [infNorm_le_iff]
  have hA0 : ‖A 0 0‖ + ‖A 0 1‖ ≤ infNorm A := le_max_left _ _
  have hA1 : ‖A 1 0‖ + ‖A 1 1‖ ≤ infNorm A := le_max_right _ _
  have hB0 : ‖B 0 0‖ + ‖B 0 1‖ ≤ infNorm B := le_max_left _ _
  have hB1 : ‖B 1 0‖ + ‖B 1 1‖ ≤ infNorm B := le_max_right _ _
  have row_le : ∀ i : Fin 2, ‖(A * B) i 0‖ + ‖(A * B) i 1‖ ≤
      (‖A i 0‖ + ‖A i 1‖) * infNorm B := by
    intro i
    have e0 : (A * B) i 0 = A i 0 * B 0 0 + A i 1 * B 1 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    have e1 : (A * B) i 1 = A i 0 * B 0 1 + A i 1 * B 1 1 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [e0, e1]
    have n0 : ‖A i 0 * B 0 0 + A i 1 * B 1 0‖ ≤ ‖A i 0‖ * ‖B 0 0‖ + ‖A i 1‖ * ‖B 1 0‖ :=
      (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
    have n1 : ‖A i 0 * B 0 1 + A i 1 * B 1 1‖ ≤ ‖A i 0‖ * ‖B 0 1‖ + ‖A i 1‖ * ‖B 1 1‖ :=
      (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
    have hnn0 := norm_nonneg (A i 0)
    have hnn1 := norm_nonneg (A i 1)
    nlinarith
  exact ⟨(row_le 0).trans (mul_le_mul_of_nonneg_right hA0 (infNorm_nonneg B)),
         (row_le 1).trans (mul_le_mul_of_nonneg_right hA1 (infNorm_nonneg B))⟩

/-- Block-sum bound for consecutive powers of `w = e(φ)`:
if `a + 2 ≤ b`, then `‖∑_{u ∈ [a, b)} w^u‖ ≤ (b - a) - 4 ‖φ‖²`. -/
theorem norm_sum_pow_Ico_contraction {a b : ℕ} (hab : a + 2 ≤ b) (φ : ℝ) :
    ‖∑ u ∈ Ico a b, (ee φ) ^ u‖ ≤ ((b - a : ℕ) : ℝ) - 4 * (distInt φ) ^ 2 := by
  have hsplit : Ico a b = insert a (insert (a + 1) (Ico (a + 2) b)) := by
    ext u; simp only [mem_Ico, mem_insert]; omega
  have hna : a ∉ insert (a + 1) (Ico (a + 2) b) := by simp
  have hna1 : a + 1 ∉ Ico (a + 2) b := by simp
  rw [hsplit, sum_insert hna, sum_insert hna1, ← add_assoc]
  have hpair : ‖(ee φ) ^ a + (ee φ) ^ (a + 1)‖ ≤ 2 - 4 * (distInt φ) ^ 2 := by
    have hfac : (ee φ) ^ a + (ee φ) ^ (a + 1) = (ee φ) ^ a * (1 + ee φ) := by ring
    rw [hfac, norm_mul, norm_pow, norm_ee, one_pow, one_mul]
    exact norm_one_add_ee_le φ
  have htail : ‖∑ u ∈ Ico (a + 2) b, (ee φ) ^ u‖ ≤ ((b - (a + 2) : ℕ) : ℝ) := by
    calc ‖∑ u ∈ Ico (a + 2) b, (ee φ) ^ u‖
        ≤ ∑ u ∈ Ico (a + 2) b, ‖(ee φ) ^ u‖ := norm_sum_le _ _
      _ = ∑ _u ∈ Ico (a + 2) b, (1 : ℝ) := by
          refine sum_congr rfl fun u _ => ?_; rw [norm_pow, norm_ee, one_pow]
      _ = ((b - (a + 2) : ℕ) : ℝ) := by simp [Nat.card_Ico]
  have hcast : ((b - a : ℕ) : ℝ) = 2 + ((b - (a + 2) : ℕ) : ℝ) := by
    norm_cast; omega
  calc ‖(ee φ) ^ a + (ee φ) ^ (a + 1) + ∑ u ∈ Ico (a + 2) b, (ee φ) ^ u‖
      ≤ ‖(ee φ) ^ a + (ee φ) ^ (a + 1)‖ + ‖∑ u ∈ Ico (a + 2) b, (ee φ) ^ u‖ := norm_add_le _ _
    _ ≤ (2 - 4 * (distInt φ) ^ 2) + ((b - (a + 2) : ℕ) : ℝ) := add_le_add hpair htail
    _ = ((b - a : ℕ) : ℝ) - 4 * (distInt φ) ^ 2 := by linarith

theorem norm_sum_pow_Ico_le (a b : ℕ) (φ : ℝ) :
    ‖∑ u ∈ Ico a b, (ee φ) ^ u‖ ≤ ((b - a : ℕ) : ℝ) := by
  calc ‖∑ u ∈ Ico a b, (ee φ) ^ u‖
      ≤ ∑ u ∈ Ico a b, ‖(ee φ) ^ u‖ := norm_sum_le _ _
    _ = ∑ _u ∈ Ico a b, (1 : ℝ) := by
        refine sum_congr rfl fun u _ => ?_; rw [norm_pow, norm_ee, one_pow]
    _ = ((b - a : ℕ) : ℝ) := by simp [Nat.card_Ico]

/-- Single-step contraction: for `g ≥ 3`, `b < g`, and any `φ : ℝ`,
`‖M(b, e(φ))‖_∞ ≤ 1 - (4 / g) ‖φ‖²`. -/
theorem infNorm_matM_le_contraction {g b : ℕ} (hg : 3 ≤ g) (hb : b < g) (φ : ℝ) :
    infNorm (matM g b (ee φ)) ≤ 1 - 4 / (g : ℝ) * (distInt φ) ^ 2 := by
  have hg_pos : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have row_bound : ∀ m : ℕ, m ≤ g →
      (1 / (g : ℝ)) * (‖∑ u ∈ range m, (ee φ) ^ u‖ + ‖∑ u ∈ Ico m g, (ee φ) ^ u‖) ≤
      1 - 4 / (g : ℝ) * (distInt φ) ^ 2 := by
    intro m hm
    rw [← Nat.Ico_zero_eq_range]
    have hsum_len : ((m - 0 : ℕ) : ℝ) + ((g - m : ℕ) : ℝ) = (g : ℝ) := by norm_cast; omega
    have hnum : ‖∑ u ∈ Ico 0 m, (ee φ) ^ u‖ + ‖∑ u ∈ Ico m g, (ee φ) ^ u‖ ≤
        (g : ℝ) - 4 * (distInt φ) ^ 2 := by
      rcases le_or_gt 2 m with hm2 | hm2
      · have h1 := norm_sum_pow_Ico_contraction (a := 0) (b := m) (by omega) φ
        have h2 := norm_sum_pow_Ico_le m g φ
        linarith
      · have h1 := norm_sum_pow_Ico_le 0 m φ
        have h2 := norm_sum_pow_Ico_contraction (a := m) (b := g) (by omega) φ
        linarith
    calc (1 / (g : ℝ)) * (‖∑ u ∈ Ico 0 m, (ee φ) ^ u‖ + ‖∑ u ∈ Ico m g, (ee φ) ^ u‖)
        ≤ (1 / (g : ℝ)) * ((g : ℝ) - 4 * (distInt φ) ^ 2) :=
          mul_le_mul_of_nonneg_left hnum (by positivity)
      _ = 1 - 4 / (g : ℝ) * (distInt φ) ^ 2 := by field_simp [ne_of_gt hg_pos]
  rw [infNorm_le_iff]
  simp only [matM, Matrix.of_apply, norm_mul, norm_neg, one_div, norm_inv, Complex.norm_natCast]
  rw [← mul_add, ← mul_add]
  have e : (g : ℝ)⁻¹ = 1 / (g : ℝ) := (one_div _).symm
  rw [e]
  exact ⟨row_bound (b + 1) (by omega), row_bound b (by omega)⟩

/-- `‖M(b, e(φ))‖_∞ ≤ 1` for `g ≥ 3`, `b < g`, `φ ∈ ℝ`. -/
theorem infNorm_matM_le_one {g b : ℕ} (hg : 3 ≤ g) (hb : b < g) (φ : ℝ) :
    infNorm (matM g b (ee φ)) ≤ 1 := by
  have h := infNorm_matM_le_contraction hg hb φ
  have hnn : 0 ≤ 4 / (g : ℝ) * (distInt φ) ^ 2 := by positivity
  linarith

/-- Perturbation bound: `‖M(b, e(φ)) - M(b, 1)‖_∞ ≤ π g ‖φ‖`. -/
theorem infNorm_matM_sub_one_le {g b : ℕ} (hg : 1 ≤ g) (hb : b < g) (φ : ℝ) :
    infNorm (matM g b (ee φ) - matM g b 1) ≤ Real.pi * (g : ℝ) * distInt φ := by
  have hg_pos : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hsum_diff : ∀ m : ℕ, m ≤ g →
      (1 / (g : ℝ)) * (‖∑ u ∈ range m, ((ee φ) ^ u - 1)‖ + ‖∑ u ∈ Ico m g, ((ee φ) ^ u - 1)‖) ≤
      Real.pi * (g : ℝ) * distInt φ := by
    intro m hm
    have h1 : ‖∑ u ∈ range m, ((ee φ) ^ u - 1)‖ ≤ ∑ u ∈ range m, ‖(ee φ) ^ u - 1‖ :=
      norm_sum_le _ _
    have h2 : ‖∑ u ∈ Ico m g, ((ee φ) ^ u - 1)‖ ≤ ∑ u ∈ Ico m g, ‖(ee φ) ^ u - 1‖ :=
      norm_sum_le _ _
    have hunion : (∑ u ∈ range m, ‖(ee φ) ^ u - 1‖) + (∑ u ∈ Ico m g, ‖(ee φ) ^ u - 1‖) =
        ∑ u ∈ range g, ‖(ee φ) ^ u - 1‖ := by
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
        sum_Ico_consecutive (fun u => ‖(ee φ) ^ u - 1‖) (Nat.zero_le m) hm]
    have hterm : ∀ u ∈ range g, ‖(ee φ) ^ u - 1‖ ≤ 2 * Real.pi * (u : ℝ) * distInt φ := by
      intro u _
      rw [ee_pow_nat]
      calc ‖ee ((u : ℝ) * φ) - 1‖
          ≤ 2 * Real.pi * distInt ((u : ℝ) * φ) := norm_ee_sub_one_le _
        _ ≤ 2 * Real.pi * ((u : ℝ) * distInt φ) :=
            mul_le_mul_of_nonneg_left (distInt_nat_mul_le u φ) (by positivity)
        _ = 2 * Real.pi * (u : ℝ) * distInt φ := by ring
    have hsum_u : ∑ u ∈ range g, (u : ℝ) = (g : ℝ) * ((g : ℝ) - 1) / 2 := by
      have hnat : 2 * ∑ u ∈ range g, u = g * (g - 1) := by
        rw [mul_comm, Finset.sum_range_id_mul_two]
      have hreal : (2 : ℝ) * ∑ u ∈ range g, (u : ℝ) = (g : ℝ) * ((g : ℝ) - 1) := by
        have hcast : ((2 * ∑ u ∈ range g, u : ℕ) : ℝ) = ((g * (g - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast [Nat.cast_sub hg] at hcast
        exact hcast
      linarith
    have htot : ∑ u ∈ range g, ‖(ee φ) ^ u - 1‖ ≤
        Real.pi * (g : ℝ) * ((g : ℝ) - 1) * distInt φ := by
      calc ∑ u ∈ range g, ‖(ee φ) ^ u - 1‖
          ≤ ∑ u ∈ range g, (2 * Real.pi * distInt φ) * (u : ℝ) := by
            refine sum_le_sum fun u hu => ?_; linarith [hterm u hu]
        _ = (2 * Real.pi * distInt φ) * ∑ u ∈ range g, (u : ℝ) := (mul_sum ..).symm
        _ = (2 * Real.pi * distInt φ) * ((g : ℝ) * ((g : ℝ) - 1) / 2) := by rw [hsum_u]
        _ = Real.pi * (g : ℝ) * ((g : ℝ) - 1) * distInt φ := by ring
    calc (1 / (g : ℝ)) * (‖∑ u ∈ range m, ((ee φ) ^ u - 1)‖ + ‖∑ u ∈ Ico m g, ((ee φ) ^ u - 1)‖)
        ≤ (1 / (g : ℝ)) * (Real.pi * (g : ℝ) * ((g : ℝ) - 1) * distInt φ) := by
          gcongr; linarith
      _ = Real.pi * ((g : ℝ) - 1) * distInt φ := by field_simp [ne_of_gt hg_pos]
      _ ≤ Real.pi * (g : ℝ) * distInt φ := by
          have hnn : 0 ≤ Real.pi * distInt φ := mul_nonneg (le_of_lt Real.pi_pos) (distInt_nonneg φ)
          nlinarith
  rw [infNorm_le_iff]
  have hsub_entry : ∀ (S : Finset ℕ),
      (1 / (g : ℂ)) * (∑ u ∈ S, (ee φ) ^ u) - (1 / (g : ℂ)) * (∑ u ∈ S, (1 : ℂ) ^ u) =
      (1 / (g : ℂ)) * (∑ u ∈ S, ((ee φ) ^ u - 1)) := by
    intro S; rw [← mul_sub, ← sum_sub_distrib]; congr 1
    refine sum_congr rfl fun u _ => by simp
  have hsub_neg : ∀ (S : Finset ℕ),
      (1 / (g : ℂ)) * (-(∑ u ∈ S, (ee φ) ^ u)) - (1 / (g : ℂ)) * (-(∑ u ∈ S, (1 : ℂ) ^ u)) =
      -((1 / (g : ℂ)) * (∑ u ∈ S, ((ee φ) ^ u - 1))) := by
    intro S; rw [← hsub_entry S]; ring
  have e : (g : ℝ)⁻¹ = 1 / (g : ℝ) := (one_div _).symm
  constructor
  · simp only [Matrix.sub_apply, matM, Matrix.of_apply]
    rw [hsub_entry, hsub_neg, norm_neg, norm_mul, norm_mul, one_div, norm_inv,
      Complex.norm_natCast, ← mul_add, e]
    exact hsum_diff (b + 1) (by omega)
  · simp only [Matrix.sub_apply, matM, Matrix.of_apply]
    rw [hsub_entry, hsub_neg, norm_neg, norm_mul, norm_mul, one_div, norm_inv,
      Complex.norm_natCast, ← mul_add, e]
    exact hsum_diff b (by omega)

/-! ## 4. Connecting `matM g b 1` to `D9Finish5.vM g b` -/

/-- Row-vector multiplication `v ↦ v · matM g b 1` agrees with `D9Finish5.vM g b`. -/
theorem matM_one_eq_vM {g b : ℕ} (hb : b < g) (v : ℚ × ℚ) :
    let w := vM g b v
    ((w.1 : ℂ), (w.2 : ℂ)) =
      ((v.1 : ℂ) * matM g b 1 0 0 + (v.2 : ℂ) * matM g b 1 1 0,
       (v.1 : ℂ) * matM g b 1 0 1 + (v.2 : ℂ) * matM g b 1 1 1) := by
  simp only [vM, matM, Matrix.of_apply, one_pow, sum_const, card_range, Nat.card_Ico,
    nsmul_eq_mul, mul_one, Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
    Rat.cast_neg, Rat.cast_natCast, Rat.cast_one]
  have h1 : ((g - (b + 1) : ℕ) : ℂ) = (g : ℂ) - 1 - (b : ℂ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h2 : ((g - b : ℕ) : ℂ) = (g : ℂ) - (b : ℂ) := by
    rw [Nat.cast_sub (by omega)]
  rw [h1, h2]
  have hg_ne : (g : ℂ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
  ext <;> field_simp [hg_ne] <;> push_cast <;> ring

/-- Casting `D9Finish5.l1` of a rational vector to `ℂ` norms. -/
theorem l1_eq_norm_add (v : ℚ × ℚ) :
    (l1 v : ℝ) = ‖(v.1 : ℂ)‖ + ‖(v.2 : ℂ)‖ := by
  unfold l1
  push_cast
  simp only [Complex.norm_ratCast]

/-- `‖M(b₁, 1) M(b₂, 1)‖_∞ ≤ 1 - 2/g²` for interior `b₁ ∈ {1, …, g-2}` and any `b₂ < g`. -/
theorem infNorm_two_step_one {g b1 b2 : ℕ} (hg : 3 ≤ g)
    (h1lo : 1 ≤ b1) (h1hi : b1 + 2 ≤ g) (h2 : b2 < g) :
    infNorm (matM g b1 1 * matM g b2 1) ≤ 1 - 2 / (g : ℝ) ^ 2 := by
  have row_eq : ∀ c : Fin 2,
      ‖(matM g b1 1 * matM g b2 1) c 0‖ + ‖(matM g b1 1 * matM g b2 1) c 1‖ =
      (l1 (vM g b2 (vM g b1 (if c = 0 then (1, 0) else (0, 1)))) : ℝ) := by
    intro c
    rw [l1_eq_norm_add]
    have h1 := matM_one_eq_vM (by omega : b1 < g) (if c = 0 then (1, 0) else (0, 1))
    have h2' := matM_one_eq_vM h2 (vM g b1 (if c = 0 then (1, 0) else (0, 1)))
    have e0 : (matM g b1 1 * matM g b2 1) c 0 =
        ((vM g b2 (vM g b1 (if c = 0 then (1, 0) else (0, 1)))).1 : ℂ) := by
      have p1 := congrArg Prod.fst h2'
      have q1 := congrArg Prod.fst h1
      have q2 := congrArg Prod.snd h1
      dsimp only at p1 q1 q2
      rw [p1, q1, q2]
      fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have e1 : (matM g b1 1 * matM g b2 1) c 1 =
        ((vM g b2 (vM g b1 (if c = 0 then (1, 0) else (0, 1)))).2 : ℂ) := by
      have p2 := congrArg Prod.snd h2'
      have q1 := congrArg Prod.fst h1
      have q2 := congrArg Prod.snd h1
      dsimp only at p2 q1 q2
      rw [p2, q1, q2]
      fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [e0, e1]
  rw [infNorm_le_iff]
  have hrow_le : ∀ c : Fin 2,
      (l1 (vM g b2 (vM g b1 (if c = 0 then (1, 0) else (0, 1)))) : ℝ) ≤ 1 - 2 / (g : ℝ) ^ 2 := by
    intro c
    have hq : l1 (vM g b2 (vM g b1 (if c = 0 then (1, 0) else (0, 1)))) ≤ 1 - 2 / (g : ℚ) ^ 2 := by
      have hrow : vM g b1 (if c = 0 then (1, 0) else (0, 1)) =
          ((1 : ℚ) * ((b1 + 1 - c.val : ℕ) : ℚ) / g,
           -((1 : ℚ) * ((g - (b1 + 1 - c.val) : ℕ) : ℚ)) / g) := by
        fin_cases c
        · simp only [vM]; simp; rw [Nat.cast_sub (by omega)]; push_cast; ring
        · simp only [vM]; simp; rw [Nat.cast_sub (by omega)]; ring
      rw [hrow]
      exact l1_row_step hg h2 (by omega) (by omega) (by omega) 1 (Or.inl rfl)
    have hqr : (l1 (vM g b2 (vM g b1 (if c = 0 then (1, 0) else (0, 1)))) : ℝ) ≤
        ((1 - 2 / (g : ℚ) ^ 2 : ℚ) : ℝ) := by exact_mod_cast hq
    simpa using hqr
  rw [row_eq 0, row_eq 1]
  exact ⟨hrow_le 0, hrow_le 1⟩

/-- `‖M(b₁, 1) M(b₂, 1) M(b₃, 1)‖_∞ ≤ 1 - 2/g²` for every non-flat `(b₁, b₂)` and `b₃ < g`
(lifted directly from `D9Finish5.three_step_one`). -/
theorem infNorm_three_step_one {g b1 b2 b3 : ℕ} (hg : 3 ≤ g)
    (h1 : b1 < g) (h2 : b2 < g) (h3 : b3 < g)
    (hnf : ¬ (b1 = 0 ∧ b2 = 0) ∧ ¬ (b1 = g - 1 ∧ b2 = g - 1)) :
    infNorm (matM g b1 1 * matM g b2 1 * matM g b3 1) ≤ 1 - 2 / (g : ℝ) ^ 2 := by
  have row_eq : ∀ c : Fin 2,
      ‖(matM g b1 1 * matM g b2 1 * matM g b3 1) c 0‖ +
      ‖(matM g b1 1 * matM g b2 1 * matM g b3 1) c 1‖ =
      (l1 (vM g b3 (vM g b2 (vM g b1 (if c = 0 then (1, 0) else (0, 1))))) : ℝ) := by
    intro c
    rw [l1_eq_norm_add]
    have s1 := matM_one_eq_vM h1 (if c = 0 then (1, 0) else (0, 1))
    have s2 := matM_one_eq_vM h2 (vM g b1 (if c = 0 then (1, 0) else (0, 1)))
    have s3 := matM_one_eq_vM h3 (vM g b2 (vM g b1 (if c = 0 then (1, 0) else (0, 1))))
    have e0 : (matM g b1 1 * matM g b2 1 * matM g b3 1) c 0 =
        ((vM g b3 (vM g b2 (vM g b1 (if c = 0 then (1, 0) else (0, 1))))).1 : ℂ) := by
      have p3 := congrArg Prod.fst s3
      have p21 := congrArg Prod.fst s2; have p22 := congrArg Prod.snd s2
      have p11 := congrArg Prod.fst s1; have p12 := congrArg Prod.snd s1
      dsimp only at p3 p21 p22 p11 p12
      rw [p3, p21, p22, p11, p12]
      fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have e1 : (matM g b1 1 * matM g b2 1 * matM g b3 1) c 1 =
        ((vM g b3 (vM g b2 (vM g b1 (if c = 0 then (1, 0) else (0, 1))))).2 : ℂ) := by
      have p3 := congrArg Prod.snd s3
      have p21 := congrArg Prod.fst s2; have p22 := congrArg Prod.snd s2
      have p11 := congrArg Prod.fst s1; have p12 := congrArg Prod.snd s1
      dsimp only at p3 p21 p22 p11 p12
      rw [p3, p21, p22, p11, p12]
      fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [e0, e1]
  rw [infNorm_le_iff, row_eq 0, row_eq 1]
  have h0 : (l1 (vM g b3 (vM g b2 (vM g b1 (if (0 : Fin 2) = 0 then (1, 0) else (0, 1))))) : ℝ) ≤
      ((1 - 2 / (g : ℚ) ^ 2 : ℚ) : ℝ) := by exact_mod_cast three_step_one hg h1 h2 h3 hnf 0
  have h1' : (l1 (vM g b3 (vM g b2 (vM g b1 (if (1 : Fin 2) = 0 then (1, 0) else (0, 1))))) : ℝ) ≤
      ((1 - 2 / (g : ℚ) ^ 2 : ℚ) : ℝ) := by exact_mod_cast three_step_one hg h1 h2 h3 hnf 1
  exact ⟨by simpa using h0, by simpa using h1'⟩

/-! ## 5. Lemma `lem:bgr-2step` (full complex 2-step interior-digit contraction) -/

/-- **Lemma `lem:bgr-2step` (Universal 2-step interior-digit Fourier contraction).**
Paper: D9 §4.7, Lemma \ref{lem:bgr-2step}: for `g ≥ 3`, every `(b₁, b₂) ∈ {1, …, g-2}²`,
every `k`, `ω = e((2k+1)/(g-1))`, and every `θ ∈ ℝ` (`z = e(θ)`),
`‖M(b₁, z ω) M(b₂, z^g ω)‖_∞ ≤ 1 - 1 / (16 π² g⁷)`.  100% unconditional. -/
theorem two_step_interior_contraction {g b1 b2 k : ℕ} (hg : 3 ≤ g)
    (h1lo : 1 ≤ b1) (h1hi : b1 + 2 ≤ g) (h2lo : 1 ≤ b2) (h2hi : b2 + 2 ≤ g) (θ : ℝ) :
    let z := ee θ
    let ω := ee ((2 * (k : ℝ) + 1) / ((g : ℝ) - 1))
    infNorm (matM g b1 (z * ω) * matM g b2 (z ^ g * ω)) ≤
      1 - 1 / (16 * Real.pi ^ 2 * (g : ℝ) ^ 7) := by
  intro z ω
  have hgr : (3 : ℝ) ≤ g := by exact_mod_cast hg
  have hg_pos : (0 : ℝ) < g := by linarith
  have hpi : 3 < Real.pi := Real.pi_gt_three
  -- `z * ω = ee θ₁` and `z^g * ω = ee (g * θ₁)` since `ω^(g - 1) = 1`
  set θ1 : ℝ := θ + (2 * (k : ℝ) + 1) / ((g : ℝ) - 1)
  have hzw : z * ω = ee θ1 := (ee_add θ _).symm
  have hzgw : z ^ g * ω = ee ((g : ℝ) * θ1) := by
    have h1 : z ^ g * ω = ee ((g : ℝ) * θ + (2 * (k : ℝ) + 1) / ((g : ℝ) - 1)) := by
      simp only [z, ω]; rw [ee_pow_nat, ← ee_add]
    have h2 : (g : ℝ) * θ1 = ((g : ℝ) * θ + (2 * (k : ℝ) + 1) / ((g : ℝ) - 1)) +
        ((2 * (k : ℤ) + 1 : ℤ) : ℝ) := by
      have hg1 : (g : ℝ) - 1 ≠ 0 := by linarith
      simp only [θ1]; push_cast; field_simp [hg1]; ring
    rw [h1, h2, ee_add ((g : ℝ) * θ + (2 * (k : ℝ) + 1) / ((g : ℝ) - 1)), ee_int (2 * (k : ℤ) + 1), mul_one]
  rw [hzw, hzgw]
  set δ1 : ℝ := 1 / (8 * Real.pi * (g : ℝ) ^ 4)
  by_cases hA : distInt θ1 ≤ δ1
  · -- Regime 1: `‖θ₁‖ ≤ δ₁`
    have hsplit : matM g b1 (ee θ1) * matM g b2 (ee ((g : ℝ) * θ1)) =
        matM g b1 1 * matM g b2 1 +
        (matM g b1 (ee θ1) - matM g b1 1) * matM g b2 (ee ((g : ℝ) * θ1)) +
        matM g b1 1 * (matM g b2 (ee ((g : ℝ) * θ1)) - matM g b2 1) := by
      noncomm_ring
    rw [hsplit]
    have h0 := infNorm_two_step_one hg h1lo h1hi (by omega : b2 < g)
    have hM1 : infNorm (matM g b1 1) ≤ 1 := by
      have : (1 : ℂ) = ee 0 := by simp [ee]
      rw [this]; exact infNorm_matM_le_one hg (by omega) 0
    have hM2 : infNorm (matM g b2 (ee ((g : ℝ) * θ1))) ≤ 1 :=
      infNorm_matM_le_one hg (by omega) _
    have hd1 : infNorm (matM g b1 (ee θ1) - matM g b1 1) ≤ Real.pi * (g : ℝ) * δ1 :=
      (infNorm_matM_sub_one_le (by omega) (by omega) θ1).trans
        (mul_le_mul_of_nonneg_left hA (by positivity))
    have hd2 : infNorm (matM g b2 (ee ((g : ℝ) * θ1)) - matM g b2 1) ≤
        Real.pi * (g : ℝ) ^ 2 * δ1 := by
      have hdg := distInt_nat_mul_le g θ1
      calc infNorm (matM g b2 (ee ((g : ℝ) * θ1)) - matM g b2 1)
          ≤ Real.pi * (g : ℝ) * distInt ((g : ℝ) * θ1) :=
            infNorm_matM_sub_one_le (by omega) (by omega) _
        _ ≤ Real.pi * (g : ℝ) * ((g : ℝ) * distInt θ1) := by gcongr
        _ ≤ Real.pi * (g : ℝ) * ((g : ℝ) * δ1) := by gcongr
        _ = Real.pi * (g : ℝ) ^ 2 * δ1 := by ring
    have htri : infNorm (matM g b1 1 * matM g b2 1 +
        (matM g b1 (ee θ1) - matM g b1 1) * matM g b2 (ee ((g : ℝ) * θ1)) +
        matM g b1 1 * (matM g b2 (ee ((g : ℝ) * θ1)) - matM g b2 1)) ≤
        infNorm (matM g b1 1 * matM g b2 1) +
        infNorm ((matM g b1 (ee θ1) - matM g b1 1) * matM g b2 (ee ((g : ℝ) * θ1))) +
        infNorm (matM g b1 1 * (matM g b2 (ee ((g : ℝ) * θ1)) - matM g b2 1)) :=
      (infNorm_add_le _ _).trans (add_le_add (infNorm_add_le _ _) le_rfl)
    have hm1 := (infNorm_mul_le (matM g b1 (ee θ1) - matM g b1 1)
      (matM g b2 (ee ((g : ℝ) * θ1)))).trans
      (mul_le_mul hd1 hM2 (infNorm_nonneg _) (by positivity))
    have hm2 := (infNorm_mul_le (matM g b1 1)
      (matM g b2 (ee ((g : ℝ) * θ1)) - matM g b2 1)).trans
      (mul_le_mul hM1 hd2 (infNorm_nonneg _) (by positivity))
    have herr : Real.pi * (g : ℝ) * δ1 + Real.pi * (g : ℝ) ^ 2 * δ1 ≤ 1 / (g : ℝ) ^ 2 := by
      simp only [δ1]
      have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      have hg_ne : (g : ℝ) ≠ 0 := ne_of_gt hg_pos
      have hsimp : Real.pi * (g : ℝ) * (1 / (8 * Real.pi * (g : ℝ) ^ 4)) +
          Real.pi * (g : ℝ) ^ 2 * (1 / (8 * Real.pi * (g : ℝ) ^ 4)) =
          ((g : ℝ) + 1) / (8 * (g : ℝ) ^ 3) := by field_simp [hpi_ne, hg_ne]; ring
      rw [hsimp, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hcmp : 1 / (16 * Real.pi ^ 2 * (g : ℝ) ^ 7) ≤ 1 / (g : ℝ) ^ 2 := by
      apply one_div_le_one_div_of_le (by positivity)
      have hg5 : (1 : ℝ) ≤ (g : ℝ) ^ 5 := one_le_pow₀ (by linarith)
      have hpi2 : (1 : ℝ) ≤ 16 * Real.pi ^ 2 := by nlinarith
      calc (g : ℝ) ^ 2 = 1 * (g : ℝ) ^ 2 * 1 := by ring
        _ ≤ (16 * Real.pi ^ 2) * (g : ℝ) ^ 2 * (g : ℝ) ^ 5 := by gcongr
        _ = 16 * Real.pi ^ 2 * (g : ℝ) ^ 7 := by ring
    have h2div : 2 / (g : ℝ) ^ 2 = 2 * (1 / (g : ℝ) ^ 2) := by ring
    linarith
  · push Not at hA
    by_cases hB : distInt θ1 < 1 / (4 * (g : ℝ))
    · -- Regime 2: `δ₁ < ‖θ₁‖ < 1/(4g)`
      have heq := distInt_mul_eq_of_lt (by omega : 1 ≤ g) hB
      have hgt : 1 / (8 * Real.pi * (g : ℝ) ^ 3) < distInt ((g : ℝ) * θ1) := by
        rw [heq]
        have h1 : (g : ℝ) * δ1 = 1 / (8 * Real.pi * (g : ℝ) ^ 3) := by
          simp only [δ1]; field_simp [ne_of_gt Real.pi_pos, ne_of_gt hg_pos]
        rw [← h1]
        exact mul_lt_mul_of_pos_left hA hg_pos
      have hM1 := infNorm_matM_le_one hg (by omega : b1 < g) θ1
      have hM2 := infNorm_matM_le_contraction hg (by omega : b2 < g) ((g : ℝ) * θ1)
      have hsq : (1 / (8 * Real.pi * (g : ℝ) ^ 3)) ^ 2 ≤ (distInt ((g : ℝ) * θ1)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (le_of_lt hgt) 2
      have hval : 4 / (g : ℝ) * (1 / (8 * Real.pi * (g : ℝ) ^ 3)) ^ 2 =
          1 / (16 * Real.pi ^ 2 * (g : ℝ) ^ 7) := by
        field_simp [ne_of_gt Real.pi_pos, ne_of_gt hg_pos]; ring
      have hM2' : infNorm (matM g b2 (ee ((g : ℝ) * θ1))) ≤
          1 - 1 / (16 * Real.pi ^ 2 * (g : ℝ) ^ 7) := by
        have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 / (g : ℝ))
        linarith
      calc infNorm (matM g b1 (ee θ1) * matM g b2 (ee ((g : ℝ) * θ1)))
          ≤ infNorm (matM g b1 (ee θ1)) * infNorm (matM g b2 (ee ((g : ℝ) * θ1))) :=
            infNorm_mul_le _ _
        _ ≤ 1 * (1 - 1 / (16 * Real.pi ^ 2 * (g : ℝ) ^ 7)) :=
            mul_le_mul hM1 hM2' (infNorm_nonneg _) (by norm_num)
        _ = 1 - 1 / (16 * Real.pi ^ 2 * (g : ℝ) ^ 7) := one_mul _
    · -- Regime 3: `‖θ₁‖ ≥ 1/(4g)`
      push Not at hB
      have hM1 := infNorm_matM_le_contraction hg (by omega : b1 < g) θ1
      have hM2 := infNorm_matM_le_one hg (by omega : b2 < g) ((g : ℝ) * θ1)
      have hsq : (1 / (4 * (g : ℝ))) ^ 2 ≤ (distInt θ1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hB 2
      have hval : 4 / (g : ℝ) * (1 / (4 * (g : ℝ))) ^ 2 = 1 / (4 * (g : ℝ) ^ 3) := by
        field_simp [ne_of_gt hg_pos]
      have hcmp : 1 / (16 * Real.pi ^ 2 * (g : ℝ) ^ 7) ≤ 1 / (4 * (g : ℝ) ^ 3) := by
        apply one_div_le_one_div_of_le (by positivity)
        have hg4 : (1 : ℝ) ≤ (g : ℝ) ^ 4 := one_le_pow₀ (by linarith)
        have hpi2 : (4 : ℝ) ≤ 16 * Real.pi ^ 2 := by nlinarith
        calc 4 * (g : ℝ) ^ 3 = 4 * (g : ℝ) ^ 3 * 1 := by ring
          _ ≤ (16 * Real.pi ^ 2) * (g : ℝ) ^ 3 * (g : ℝ) ^ 4 := by gcongr
          _ = 16 * Real.pi ^ 2 * (g : ℝ) ^ 7 := by ring
      have hM1' : infNorm (matM g b1 (ee θ1)) ≤ 1 - 1 / (16 * Real.pi ^ 2 * (g : ℝ) ^ 7) := by
        have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 / (g : ℝ))
        linarith
      calc infNorm (matM g b1 (ee θ1) * matM g b2 (ee ((g : ℝ) * θ1)))
          ≤ infNorm (matM g b1 (ee θ1)) * infNorm (matM g b2 (ee ((g : ℝ) * θ1))) :=
            infNorm_mul_le _ _
        _ ≤ (1 - 1 / (16 * Real.pi ^ 2 * (g : ℝ) ^ 7)) * 1 :=
            mul_le_mul hM1' hM2 (infNorm_nonneg _) (by
              have : 1 / (16 * Real.pi ^ 2 * (g : ℝ) ^ 7) ≤ 1 := by
                rw [div_le_one (by positivity)]
                have hg7 : (1 : ℝ) ≤ (g : ℝ) ^ 7 := one_le_pow₀ (by linarith)
                nlinarith
              linarith)
        _ = 1 - 1 / (16 * Real.pi ^ 2 * (g : ℝ) ^ 7) := mul_one _

/-! ## 6. Lemma `lem:bgr-3step-add` (full `θ`-perturbation and matrix-product bound) -/

/-- **Lemma `lem:bgr-3step-add`, first claim (full `θ ∈ ℝ`).**
Paper: D9 §4.16, Lemma \ref{lem:bgr-3step-add}: for every `g ≥ 3`, every non-flat pair `(b₁, b₂)`,
every `b₃ ∈ {0, …, g-1}`, and every `θ ∈ ℝ` (`z = e(θ)`),
`‖M(b₁, z) M(b₂, z^g) M(b₃, z^{g²})‖_∞ ≤ 1 - 1 / (16 π² g⁹)`.  100% unconditional. -/
theorem three_step_add_contraction {g b1 b2 b3 : ℕ} (hg : 3 ≤ g)
    (h1 : b1 < g) (h2 : b2 < g) (h3 : b3 < g)
    (hnf : ¬ (b1 = 0 ∧ b2 = 0) ∧ ¬ (b1 = g - 1 ∧ b2 = g - 1)) (θ : ℝ) :
    let z := ee θ
    infNorm (matM g b1 z * matM g b2 (z ^ g) * matM g b3 (z ^ (g ^ 2))) ≤
      1 - 1 / (16 * Real.pi ^ 2 * (g : ℝ) ^ 9) := by
  intro z
  have hgr : (3 : ℝ) ≤ g := by exact_mod_cast hg
  have hg_pos : (0 : ℝ) < g := by linarith
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hzg : z ^ g = ee ((g : ℝ) * θ) := ee_pow_nat θ g
  have hzg2 : z ^ (g ^ 2) = ee (((g ^ 2 : ℕ) : ℝ) * θ) := ee_pow_nat θ (g ^ 2)
  rw [hzg, hzg2]
  set A1 := matM g b1 (ee θ)
  set A2 := matM g b2 (ee ((g : ℝ) * θ))
  set A3 := matM g b3 (ee (((g ^ 2 : ℕ) : ℝ) * θ))
  set B1 := matM g b1 1
  set B2 := matM g b2 1
  set B3 := matM g b3 1
  have hA1_le : infNorm A1 ≤ 1 := infNorm_matM_le_one hg h1 _
  have hA2_le : infNorm A2 ≤ 1 := infNorm_matM_le_one hg h2 _
  have hA3_le : infNorm A3 ≤ 1 := infNorm_matM_le_one hg h3 _
  have hB1_le : infNorm B1 ≤ 1 := by
    have : (1 : ℂ) = ee 0 := by simp [ee]
    simp only [B1, this]; exact infNorm_matM_le_one hg h1 0
  have hB2_le : infNorm B2 ≤ 1 := by
    have : (1 : ℂ) = ee 0 := by simp [ee]
    simp only [B2, this]; exact infNorm_matM_le_one hg h2 0
  have hc9_le1 : 1 / (16 * Real.pi ^ 2 * (g : ℝ) ^ 9) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hg9 : (1 : ℝ) ≤ (g : ℝ) ^ 9 := one_le_pow₀ (by linarith)
    nlinarith
  set δ1 : ℝ := 1 / (8 * Real.pi * (g : ℝ) ^ 5)
  by_cases hA : distInt θ ≤ δ1
  · -- Regime 1: `‖θ‖ ≤ δ₁`
    have hsplit : A1 * A2 * A3 =
        B1 * B2 * B3 +
        (A1 - B1) * (A2 * A3) +
        B1 * ((A2 - B2) * A3) +
        (B1 * B2) * (A3 - B3) := by
      noncomm_ring
    rw [hsplit]
    have h0 := infNorm_three_step_one hg h1 h2 h3 hnf
    have hd1 : infNorm (A1 - B1) ≤ Real.pi * (g : ℝ) * δ1 :=
      (infNorm_matM_sub_one_le (by omega) h1 θ).trans
        (mul_le_mul_of_nonneg_left hA (by positivity))
    have hd2 : infNorm (A2 - B2) ≤ Real.pi * (g : ℝ) ^ 2 * δ1 := by
      calc infNorm (A2 - B2)
          ≤ Real.pi * (g : ℝ) * distInt ((g : ℝ) * θ) :=
            infNorm_matM_sub_one_le (by omega) h2 _
        _ ≤ Real.pi * (g : ℝ) * ((g : ℝ) * distInt θ) := by
            gcongr; exact distInt_nat_mul_le g θ
        _ ≤ Real.pi * (g : ℝ) * ((g : ℝ) * δ1) := by gcongr
        _ = Real.pi * (g : ℝ) ^ 2 * δ1 := by ring
    have hd3 : infNorm (A3 - B3) ≤ Real.pi * (g : ℝ) ^ 3 * δ1 := by
      calc infNorm (A3 - B3)
          ≤ Real.pi * (g : ℝ) * distInt (((g ^ 2 : ℕ) : ℝ) * θ) :=
            infNorm_matM_sub_one_le (by omega) h3 _
        _ ≤ Real.pi * (g : ℝ) * (((g ^ 2 : ℕ) : ℝ) * distInt θ) := by
            gcongr; exact distInt_nat_mul_le (g ^ 2) θ
        _ ≤ Real.pi * (g : ℝ) * (((g ^ 2 : ℕ) : ℝ) * δ1) := by gcongr
        _ = Real.pi * (g : ℝ) ^ 3 * δ1 := by push_cast; ring
    have hA23 : infNorm (A2 * A3) ≤ 1 :=
      (infNorm_mul_le A2 A3).trans (by nlinarith [infNorm_nonneg A2, infNorm_nonneg A3])
    have hB12 : infNorm (B1 * B2) ≤ 1 :=
      (infNorm_mul_le B1 B2).trans (by nlinarith [infNorm_nonneg B1, infNorm_nonneg B2])
    have hm1 : infNorm ((A1 - B1) * (A2 * A3)) ≤ Real.pi * (g : ℝ) * δ1 :=
      (infNorm_mul_le _ _).trans (mul_le_mul hd1 hA23 (infNorm_nonneg _) (by positivity)) |>.trans (by linarith)
    have hm2 : infNorm (B1 * ((A2 - B2) * A3)) ≤ Real.pi * (g : ℝ) ^ 2 * δ1 := by
      have h23 : infNorm ((A2 - B2) * A3) ≤ Real.pi * (g : ℝ) ^ 2 * δ1 :=
        (infNorm_mul_le _ _).trans (mul_le_mul hd2 hA3_le (infNorm_nonneg _) (by positivity)) |>.trans (by linarith)
      exact (infNorm_mul_le _ _).trans (mul_le_mul hB1_le h23 (infNorm_nonneg _) (by positivity)) |>.trans (by linarith)
    have hm3 : infNorm ((B1 * B2) * (A3 - B3)) ≤ Real.pi * (g : ℝ) ^ 3 * δ1 :=
      (infNorm_mul_le _ _).trans (mul_le_mul hB12 hd3 (infNorm_nonneg _) (by positivity)) |>.trans (by linarith)
    have htri : infNorm (B1 * B2 * B3 + (A1 - B1) * (A2 * A3) +
        B1 * ((A2 - B2) * A3) + (B1 * B2) * (A3 - B3)) ≤
        infNorm (B1 * B2 * B3) + infNorm ((A1 - B1) * (A2 * A3)) +
        infNorm (B1 * ((A2 - B2) * A3)) + infNorm ((B1 * B2) * (A3 - B3)) := by
      have t1 := infNorm_add_le (B1 * B2 * B3 + (A1 - B1) * (A2 * A3) + B1 * ((A2 - B2) * A3))
        ((B1 * B2) * (A3 - B3))
      have t2 := infNorm_add_le (B1 * B2 * B3 + (A1 - B1) * (A2 * A3)) (B1 * ((A2 - B2) * A3))
      have t3 := infNorm_add_le (B1 * B2 * B3) ((A1 - B1) * (A2 * A3))
      linarith
    have herr : Real.pi * (g : ℝ) * δ1 + Real.pi * (g : ℝ) ^ 2 * δ1 + Real.pi * (g : ℝ) ^ 3 * δ1 ≤
        1 / (g : ℝ) ^ 2 := by
      simp only [δ1]
      have hsimp : Real.pi * (g : ℝ) * (1 / (8 * Real.pi * (g : ℝ) ^ 5)) +
          Real.pi * (g : ℝ) ^ 2 * (1 / (8 * Real.pi * (g : ℝ) ^ 5)) +
          Real.pi * (g : ℝ) ^ 3 * (1 / (8 * Real.pi * (g : ℝ) ^ 5)) =
          ((g : ℝ) ^ 2 + (g : ℝ) + 1) / (8 * (g : ℝ) ^ 4) := by
        field_simp [ne_of_gt Real.pi_pos, ne_of_gt hg_pos]; ring
      rw [hsimp, div_le_div_iff₀ (by positivity) (by positivity)]
      have hg2 : (9 : ℝ) ≤ (g : ℝ) ^ 2 := by nlinarith
      have hg4 : (g : ℝ) ^ 4 = (g : ℝ) ^ 2 * (g : ℝ) ^ 2 := by ring
      nlinarith
    have hcmp : 1 / (16 * Real.pi ^ 2 * (g : ℝ) ^ 9) ≤ 1 / (g : ℝ) ^ 2 := by
      apply one_div_le_one_div_of_le (by positivity)
      have hg7 : (1 : ℝ) ≤ (g : ℝ) ^ 7 := one_le_pow₀ (by linarith)
      have hpi2 : (1 : ℝ) ≤ 16 * Real.pi ^ 2 := by nlinarith
      calc (g : ℝ) ^ 2 = 1 * (g : ℝ) ^ 2 * 1 := by ring
        _ ≤ (16 * Real.pi ^ 2) * (g : ℝ) ^ 2 * (g : ℝ) ^ 7 := by gcongr
        _ = 16 * Real.pi ^ 2 * (g : ℝ) ^ 9 := by ring
    have h0' : infNorm (B1 * B2 * B3) ≤ 1 - 2 / (g : ℝ) ^ 2 := h0
    have h2div : 2 / (g : ℝ) ^ 2 = 2 * (1 / (g : ℝ) ^ 2) := by ring
    linarith
  · push Not at hA
    by_cases hB : distInt θ < 1 / (4 * (g : ℝ))
    · -- Regime 2: `δ₁ < ‖θ‖ < 1/(4g)`
      have heq := distInt_mul_eq_of_lt (by omega : 1 ≤ g) hB
      have hgt : 1 / (8 * Real.pi * (g : ℝ) ^ 4) < distInt ((g : ℝ) * θ) := by
        rw [heq]
        have h1 : (g : ℝ) * δ1 = 1 / (8 * Real.pi * (g : ℝ) ^ 4) := by
          simp only [δ1]; field_simp [ne_of_gt Real.pi_pos, ne_of_gt hg_pos]
        rw [← h1]
        exact mul_lt_mul_of_pos_left hA hg_pos
      have hA2c := infNorm_matM_le_contraction hg h2 ((g : ℝ) * θ)
      have hsq : (1 / (8 * Real.pi * (g : ℝ) ^ 4)) ^ 2 ≤ (distInt ((g : ℝ) * θ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (le_of_lt hgt) 2
      have hval : 4 / (g : ℝ) * (1 / (8 * Real.pi * (g : ℝ) ^ 4)) ^ 2 =
          1 / (16 * Real.pi ^ 2 * (g : ℝ) ^ 9) := by
        field_simp [ne_of_gt Real.pi_pos, ne_of_gt hg_pos]; ring
      have hA2' : infNorm A2 ≤ 1 - 1 / (16 * Real.pi ^ 2 * (g : ℝ) ^ 9) := by
        have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 / (g : ℝ))
        linarith
      have h12 : infNorm (A1 * A2) ≤ 1 - 1 / (16 * Real.pi ^ 2 * (g : ℝ) ^ 9) :=
        (infNorm_mul_le A1 A2).trans
          (mul_le_mul hA1_le hA2' (infNorm_nonneg A2) (by norm_num)) |>.trans (by linarith)
      exact (infNorm_mul_le (A1 * A2) A3).trans
        (mul_le_mul h12 hA3_le (infNorm_nonneg A3) (by linarith)) |>.trans (by linarith)
    · -- Regime 3: `‖θ‖ ≥ 1/(4g)`
      push Not at hB
      have hA1c := infNorm_matM_le_contraction hg h1 θ
      have hsq : (1 / (4 * (g : ℝ))) ^ 2 ≤ (distInt θ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hB 2
      have hval : 4 / (g : ℝ) * (1 / (4 * (g : ℝ))) ^ 2 = 1 / (4 * (g : ℝ) ^ 3) := by
        field_simp [ne_of_gt hg_pos]
      have hcmp : 1 / (16 * Real.pi ^ 2 * (g : ℝ) ^ 9) ≤ 1 / (4 * (g : ℝ) ^ 3) := by
        apply one_div_le_one_div_of_le (by positivity)
        have hg6 : (1 : ℝ) ≤ (g : ℝ) ^ 6 := one_le_pow₀ (by linarith)
        have hpi2 : (4 : ℝ) ≤ 16 * Real.pi ^ 2 := by nlinarith
        calc 4 * (g : ℝ) ^ 3 = 4 * (g : ℝ) ^ 3 * 1 := by ring
          _ ≤ (16 * Real.pi ^ 2) * (g : ℝ) ^ 3 * (g : ℝ) ^ 6 := by gcongr
          _ = 16 * Real.pi ^ 2 * (g : ℝ) ^ 9 := by ring
      have hA1' : infNorm A1 ≤ 1 - 1 / (16 * Real.pi ^ 2 * (g : ℝ) ^ 9) := by
        have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 / (g : ℝ))
        linarith
      have hA23 : infNorm (A2 * A3) ≤ 1 :=
        (infNorm_mul_le A2 A3).trans (by nlinarith [infNorm_nonneg A2, infNorm_nonneg A3])
      rw [Matrix.mul_assoc]
      exact (infNorm_mul_le A1 (A2 * A3)).trans
        (mul_le_mul hA1' hA23 (infNorm_nonneg _) (by linarith)) |>.trans (by linarith)

/-- Whether a pair of base-`g` digits `(d₁, d₂)` is non-flat:
`(d₁, d₂) ∉ {(0, 0), (g - 1, g - 1)}`. -/
def IsNonFlat (g d1 d2 : ℕ) : Prop :=
  ¬ (d1 = 0 ∧ d2 = 0) ∧ ¬ (d1 = g - 1 ∧ d2 = g - 1)

instance (g d1 d2 : ℕ) : Decidable (IsNonFlat g d1 d2) := by
  unfold IsNonFlat; infer_instance

/-- Number of non-flat adjacent pairs `(d j, d (j + 1))` with `j, j + 1 ∈ [a, a + len)`
(i.e. `a ≤ j` and `j + 1 < a + len`). -/
def countNonFlat (g : ℕ) (d : ℕ → ℕ) (a len : ℕ) : ℕ :=
  ((range (len - 1)).filter (fun k => IsNonFlat g (d (a + k)) (d (a + k + 1)))).card

/-- Ordered matrix product `∏_{k=0}^{len-1} M(d (a + k), e(g^(a+k) θ))`. -/
noncomputable def matProd (g : ℕ) (d : ℕ → ℕ) (θ : ℝ) : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | _, 0 => 1
  | a, len + 1 => matM g (d a) (ee ((g : ℝ) ^ a * θ)) * matProd g d θ (a + 1) len

theorem countNonFlat_step_flat {g : ℕ} (d : ℕ → ℕ) (a len : ℕ)
    (hflat : ¬ IsNonFlat g (d a) (d (a + 1))) :
    countNonFlat g d a (len + 1) = countNonFlat g d (a + 1) len := by
  cases len with
  | zero => simp [countNonFlat]
  | succ m =>
    unfold countNonFlat
    simp only [Nat.add_sub_cancel]
    have hbij : ((range (m + 1)).filter (fun k => IsNonFlat g (d (a + k)) (d (a + k + 1)))).card =
        ((range m).filter (fun k => IsNonFlat g (d (a + 1 + k)) (d (a + 1 + k + 1)))).card := by
      refine Finset.card_bij (fun k _ => k - 1) ?_ ?_ ?_
      · intro k hk
        simp only [mem_filter, mem_range] at hk ⊢
        have hk0 : k ≠ 0 := by
          intro h0; subst h0; simp only [add_zero] at hk; exact hflat hk.2
        refine ⟨by omega, ?_⟩
        have e1 : a + 1 + (k - 1) = a + k := by omega
        rw [e1]; exact hk.2
      · intro k1 hk1 k2 hk2 heq
        simp only [mem_filter, mem_range] at hk1 hk2
        have h1 : k1 ≠ 0 := by intro h0; subst h0; simp only [add_zero] at hk1; exact hflat hk1.2
        have h2 : k2 ≠ 0 := by intro h0; subst h0; simp only [add_zero] at hk2; exact hflat hk2.2
        omega
      · intro j hj
        simp only [mem_filter, mem_range] at hj
        refine ⟨j + 1, ?_, by omega⟩
        simp only [mem_filter, mem_range]
        refine ⟨by omega, ?_⟩
        have e1 : a + (j + 1) = a + 1 + j := by omega
        rw [e1]; exact hj.2
    exact hbij

theorem countNonFlat_step_three {g : ℕ} (d : ℕ → ℕ) (a len : ℕ) :
    countNonFlat g d a (len + 3) ≤ countNonFlat g d (a + 3) len + 3 := by
  unfold countNonFlat
  have hsub : (range (len + 3 - 1)).filter (fun k => IsNonFlat g (d (a + k)) (d (a + k + 1))) ⊆
      ({0, 1, 2} : Finset ℕ) ∪
      ((range (len - 1)).filter (fun k => IsNonFlat g (d (a + 3 + k)) (d (a + 3 + k + 1)))).image
        (· + 3) := by
    intro k hk
    simp only [mem_filter, mem_range] at hk
    by_cases hk3 : k < 3
    · apply mem_union_left
      simp only [mem_insert, mem_singleton]; omega
    · apply mem_union_right
      rw [mem_image]
      refine ⟨k - 3, ?_, by omega⟩
      simp only [mem_filter, mem_range]
      refine ⟨by omega, ?_⟩
      have e1 : a + 3 + (k - 3) = a + k := by omega
      rw [e1]; exact hk.2
  calc ((range (len + 3 - 1)).filter (fun k => IsNonFlat g (d (a + k)) (d (a + k + 1)))).card
      ≤ (({0, 1, 2} : Finset ℕ) ∪
        ((range (len - 1)).filter (fun k => IsNonFlat g (d (a + 3 + k)) (d (a + 3 + k + 1)))).image
          (· + 3)).card := card_le_card hsub
    _ ≤ ({0, 1, 2} : Finset ℕ).card +
        (((range (len - 1)).filter (fun k => IsNonFlat g (d (a + 3 + k)) (d (a + 3 + k + 1)))).image
          (· + 3)).card := card_union_le _ _
    _ ≤ 3 + ((range (len - 1)).filter (fun k => IsNonFlat g (d (a + 3 + k)) (d (a + 3 + k + 1)))).card := by
        have hc3 : ({0, 1, 2} : Finset ℕ).card = 3 := by decide
        rw [hc3]
        exact Nat.add_le_add_left card_image_le 3
    _ = ((range (len - 1)).filter (fun k => IsNonFlat g (d (a + 3 + k)) (d (a + 3 + k + 1)))).card + 3 :=
        Nat.add_comm _ _

/-- **Lemma `lem:bgr-3step-add`, second claim (greedy 3-block matrix-product contraction).**
Paper: D9 §4.16, proof of Lemma \ref{lem:bgr-3step-add}: for any digit sequence `d : ℕ → ℕ`
with `d j < g` and any interval `[a, a + len)` containing `N₀ = countNonFlat g d a len` non-flat
pairs, the ordered transfer-matrix product satisfies
`‖∏_{j ∈ [a, a + len)} M(d j, e(g^j θ))‖_∞ ≤ (1 - 1 / (16 π² g⁹))^((N₀ - 1) / 3)`.
100% unconditional. -/
theorem three_step_prod_contraction {g : ℕ} (hg : 3 ≤ g) (d : ℕ → ℕ) (hd : ∀ j, d j < g)
    (θ : ℝ) (len a : ℕ) :
    infNorm (matProd g d θ a len) ≤
      (1 - 1 / (16 * Real.pi ^ 2 * (g : ℝ) ^ 9)) ^ ((countNonFlat g d a len - 1) / 3) := by
  have hgr : (3 : ℝ) ≤ g := by exact_mod_cast hg
  have hpi : 3 < Real.pi := Real.pi_gt_three
  set ρ : ℝ := 1 - 1 / (16 * Real.pi ^ 2 * (g : ℝ) ^ 9)
  have hρ_nn : 0 ≤ ρ := by
    have hc : 1 / (16 * Real.pi ^ 2 * (g : ℝ) ^ 9) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hg9 : (1 : ℝ) ≤ (g : ℝ) ^ 9 := one_le_pow₀ (by linarith)
      nlinarith
    linarith
  have hρ_le1 : ρ ≤ 1 := by
    have : 0 < 1 / (16 * Real.pi ^ 2 * (g : ℝ) ^ 9) := by positivity
    linarith
  induction len using Nat.strongRecOn generalizing a with
  | ind len ih =>
    match len with
    | 0 =>
      simp [matProd, infNorm_one, countNonFlat]
    | 1 =>
      simp only [matProd, mul_one, countNonFlat, Nat.sub_self, range_zero, filter_empty,
        card_empty, Nat.zero_sub, Nat.zero_div, pow_zero]
      exact infNorm_matM_le_one hg (hd a) _
    | 2 =>
      have hcnt : countNonFlat g d a 2 ≤ 1 := by
        unfold countNonFlat
        exact (card_filter_le _ _).trans (by simp)
      have hexp : (countNonFlat g d a 2 - 1) / 3 = 0 := by omega
      rw [hexp, pow_zero]
      simp only [matProd, mul_one]
      exact (infNorm_mul_le _ _).trans (by
        have h1 := infNorm_matM_le_one hg (hd a) ((g : ℝ) ^ a * θ)
        have h2 := infNorm_matM_le_one hg (hd (a + 1)) ((g : ℝ) ^ (a + 1) * θ)
        nlinarith [infNorm_nonneg (matM g (d a) (ee ((g : ℝ) ^ a * θ))),
                   infNorm_nonneg (matM g (d (a + 1)) (ee ((g : ℝ) ^ (a + 1) * θ)))])
    | m + 3 =>
      by_cases hnf : IsNonFlat g (d a) (d (a + 1))
      · -- Peel off the 3-block `[a, a + 3)` and recurse on `[a + 3, a + m + 3)`
        have hprod : matProd g d θ a (m + 3) =
            (matM g (d a) (ee ((g : ℝ) ^ a * θ)) *
             matM g (d (a + 1)) (ee ((g : ℝ) ^ (a + 1) * θ)) *
             matM g (d (a + 2)) (ee ((g : ℝ) ^ (a + 2) * θ))) *
            matProd g d θ (a + 3) m := by
          simp only [matProd, Matrix.mul_assoc]
        rw [hprod]
        have h3 : infNorm (matM g (d a) (ee ((g : ℝ) ^ a * θ)) *
            matM g (d (a + 1)) (ee ((g : ℝ) ^ (a + 1) * θ)) *
            matM g (d (a + 2)) (ee ((g : ℝ) ^ (a + 2) * θ))) ≤ ρ := by
          have h := three_step_add_contraction hg (hd a) (hd (a + 1)) (hd (a + 2)) hnf
            ((g : ℝ) ^ a * θ)
          have e1 : (ee ((g : ℝ) ^ a * θ)) ^ g = ee ((g : ℝ) ^ (a + 1) * θ) := by
            rw [ee_pow_nat]; congr 1; ring
          have e2 : (ee ((g : ℝ) ^ a * θ)) ^ (g ^ 2) = ee ((g : ℝ) ^ (a + 2) * θ) := by
            rw [ee_pow_nat]; congr 1; push_cast; ring
          simpa only [e1, e2] using h
        have hrec := ih m (by omega) (a + 3)
        have hcnt := countNonFlat_step_three (g := g) d a m
        have hexp : (countNonFlat g d a (m + 3) - 1) / 3 ≤
            (countNonFlat g d (a + 3) m - 1) / 3 + 1 := by omega
        calc infNorm _
            ≤ ρ * ρ ^ ((countNonFlat g d (a + 3) m - 1) / 3) :=
              (infNorm_mul_le _ _).trans (mul_le_mul h3 hrec (infNorm_nonneg _) hρ_nn)
          _ = ρ ^ ((countNonFlat g d (a + 3) m - 1) / 3 + 1) := by rw [pow_succ']
          _ ≤ ρ ^ ((countNonFlat g d a (m + 3) - 1) / 3) :=
              pow_le_pow_of_le_one hρ_nn hρ_le1 hexp
      · -- Peel off the single factor at `a` and recurse on `[a + 1, a + m + 3)`
        have hprod : matProd g d θ a (m + 3) =
            matM g (d a) (ee ((g : ℝ) ^ a * θ)) * matProd g d θ (a + 1) (m + 2) := rfl
        rw [hprod]
        have h1 := infNorm_matM_le_one hg (hd a) ((g : ℝ) ^ a * θ)
        have hrec := ih (m + 2) (by omega) (a + 1)
        have hcnt := countNonFlat_step_flat d a (m + 2) hnf
        rw [hcnt]
        calc infNorm _
            ≤ 1 * ρ ^ ((countNonFlat g d (a + 1) (m + 2) - 1) / 3) :=
              (infNorm_mul_le _ _).trans (mul_le_mul h1 hrec (infNorm_nonneg _) (by norm_num))
          _ = ρ ^ ((countNonFlat g d (a + 1) (m + 2) - 1) / 3) := one_mul _

/-! ## 7. Lemma `lem:bgr-pairing` contraction clause -/

/-- Single-block pairing contraction: if `Y₁ ≠ Y₂` in `Fin (g^5)` satisfy
`|F Y₂ - F Y₁| = J`, then the average of `e(α F(Y))` over `Fin (g^5)` has norm at most
`1 - 2 g⁻⁵ (1 - |cos(π J α)|)`. -/
theorem pairing_block_contraction {g : ℕ} (hg : 1 ≤ g) (F : Fin (g ^ 5) → ℤ) (α : ℝ)
    {Y1 Y2 : Fin (g ^ 5)} (hne : Y1 ≠ Y2) {J : ℕ}
    (hjump : |F Y2 - F Y1| = (J : ℤ)) :
    ‖(1 / ((g ^ 5 : ℕ) : ℂ)) * ∑ Y : Fin (g ^ 5), ee (α * (F Y : ℝ))‖ ≤
      1 - 2 / ((g ^ 5 : ℕ) : ℝ) * (1 - |Real.cos (Real.pi * (J : ℝ) * α)|) := by
  have hg5_pos : (0 : ℝ) < (g ^ 5 : ℕ) := by exact_mod_cast (pow_pos (by omega : 0 < g) 5)
  have hcard : 2 ≤ (univ : Finset (Fin (g ^ 5))).card := by
    have : ({Y1, Y2} : Finset (Fin (g ^ 5))).card ≤ (univ : Finset (Fin (g ^ 5))).card :=
      card_le_card (subset_univ _)
    rwa [card_pair hne] at this
  set S : Finset (Fin (g ^ 5)) := (univ.erase Y1).erase Y2
  have hsplit : ∑ Y : Fin (g ^ 5), ee (α * (F Y : ℝ)) =
      (ee (α * (F Y1 : ℝ)) + ee (α * (F Y2 : ℝ))) +
      ∑ Y ∈ S, ee (α * (F Y : ℝ)) := by
    have h1 := Finset.add_sum_erase univ (fun Y => ee (α * (F Y : ℝ))) (mem_univ Y1)
    have hmem2 : Y2 ∈ univ.erase Y1 := mem_erase.mpr ⟨hne.symm, mem_univ Y2⟩
    have h2 := Finset.add_sum_erase (univ.erase Y1) (fun Y => ee (α * (F Y : ℝ))) hmem2
    rw [← h1, ← h2, add_assoc]
  have hpair : ‖ee (α * (F Y1 : ℝ)) + ee (α * (F Y2 : ℝ))‖ =
      2 * |Real.cos (Real.pi * (J : ℝ) * α)| := by
    have hfac : ee (α * (F Y1 : ℝ)) + ee (α * (F Y2 : ℝ)) =
        ee (α * (F Y1 : ℝ)) * (1 + ee (α * ((F Y2 - F Y1 : ℤ) : ℝ))) := by
      rw [mul_add, mul_one, ← ee_add]; congr 2; push_cast; ring
    rw [hfac, norm_mul, norm_ee, one_mul, norm_one_add_ee]
    have hcos : Real.cos (Real.pi * (α * ((F Y2 - F Y1 : ℤ) : ℝ))) =
        Real.cos (Real.pi * (J : ℝ) * α) := by
      rcases le_or_gt 0 (F Y2 - F Y1) with h | h
      · have hEq : F Y2 - F Y1 = (J : ℤ) := by rw [← hjump, abs_of_nonneg h]
        have hEqR : ((F Y2 - F Y1 : ℤ) : ℝ) = (J : ℝ) := by exact_mod_cast hEq
        rw [hEqR, show Real.pi * (α * (J : ℝ)) = Real.pi * (J : ℝ) * α by ring]
      · have hEq : F Y2 - F Y1 = -(J : ℤ) := by have := abs_of_neg h; omega
        have hEqR : ((F Y2 - F Y1 : ℤ) : ℝ) = -(J : ℝ) := by exact_mod_cast hEq
        rw [hEqR, show Real.pi * (α * -(J : ℝ)) = -(Real.pi * (J : ℝ) * α) by ring, Real.cos_neg]
    rw [hcos]
  have hScard : (S.card : ℝ) = ((g ^ 5 : ℕ) : ℝ) - 2 := by
    have hmem2 : Y2 ∈ univ.erase Y1 := mem_erase.mpr ⟨hne.symm, mem_univ Y2⟩
    have hSc : S.card = g ^ 5 - 2 := by
      simp only [S, card_erase_of_mem hmem2, card_erase_of_mem (mem_univ Y1), card_univ,
        Fintype.card_fin]
      omega
    have hg2 : 2 ≤ g ^ 5 := by simpa [Fintype.card_fin] using hcard
    rw [hSc, Nat.cast_sub hg2]; push_cast; ring
  have hrest : ‖∑ Y ∈ S, ee (α * (F Y : ℝ))‖ ≤ ((g ^ 5 : ℕ) : ℝ) - 2 := by
    calc ‖∑ Y ∈ S, ee (α * (F Y : ℝ))‖
        ≤ ∑ Y ∈ S, ‖ee (α * (F Y : ℝ))‖ := norm_sum_le _ _
      _ = (S.card : ℝ) := by simp [norm_ee]
      _ = ((g ^ 5 : ℕ) : ℝ) - 2 := hScard
  have htot : ‖ee (α * (F Y1 : ℝ)) + ee (α * (F Y2 : ℝ)) + ∑ Y ∈ S, ee (α * (F Y : ℝ))‖ ≤
      2 * |Real.cos (Real.pi * (J : ℝ) * α)| + (((g ^ 5 : ℕ) : ℝ) - 2) := by
    exact (norm_add_le _ _).trans (by rw [hpair]; exact add_le_add le_rfl hrest)
  rw [norm_mul, one_div, norm_inv, Complex.norm_natCast, hsplit]
  calc ((g ^ 5 : ℕ) : ℝ)⁻¹ * ‖ee (α * (F Y1 : ℝ)) + ee (α * (F Y2 : ℝ)) +
          ∑ Y ∈ S, ee (α * (F Y : ℝ))‖
      ≤ ((g ^ 5 : ℕ) : ℝ)⁻¹ * (2 * |Real.cos (Real.pi * (J : ℝ) * α)| + (((g ^ 5 : ℕ) : ℝ) - 2)) :=
        mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr (le_of_lt hg5_pos))
    _ = 1 - 2 / ((g ^ 5 : ℕ) : ℝ) * (1 - |Real.cos (Real.pi * (J : ℝ) * α)|) := by
        field_simp [ne_of_gt hg5_pos]; ring

/-- Cosine lower bound for `lem:bgr-pairing`(i): for `m ∈ {1, 2}`,
`1 - |cos(π m (g - 1) α)| ≥ (1/2) ‖2 (g - 1) α‖²`. -/
theorem one_sub_abs_cos_ge_half_dist_sq {g m : ℕ} (hm : m = 1 ∨ m = 2) (α : ℝ) :
    (1 / 2 : ℝ) * (distInt (2 * ((g : ℝ) - 1) * α)) ^ 2 ≤
      1 - |Real.cos (Real.pi * (m : ℝ) * ((g : ℝ) - 1) * α)| := by
  rcases hm with rfl | rfl
  · have h := one_sub_abs_cos_pi_ge (((g : ℝ) - 1) * α)
    have hd : distInt (2 * ((g : ℝ) - 1) * α) ≤ 2 * distInt (((g : ℝ) - 1) * α) := by
      have := distInt_nat_mul_le 2 (((g : ℝ) - 1) * α)
      simpa [mul_assoc] using this
    have hsq : (distInt (2 * ((g : ℝ) - 1) * α)) ^ 2 ≤ 4 * (distInt (((g : ℝ) - 1) * α)) ^ 2 := by
      have := pow_le_pow_left₀ (distInt_nonneg _) hd 2
      linarith
    have harg : Real.pi * ((1 : ℕ) : ℝ) * ((g : ℝ) - 1) * α = Real.pi * (((g : ℝ) - 1) * α) := by
      push_cast; ring
    rw [harg]; linarith
  · have h := one_sub_abs_cos_pi_ge (2 * ((g : ℝ) - 1) * α)
    have harg : Real.pi * ((2 : ℕ) : ℝ) * ((g : ℝ) - 1) * α = Real.pi * (2 * ((g : ℝ) - 1) * α) := by
      push_cast; ring
    rw [harg]
    nlinarith [sq_nonneg (distInt (2 * ((g : ℝ) - 1) * α))]

/-- **Lemma `lem:bgr-pairing` universal single-block contraction.**
Paper: D9 §4.7, Lemma \ref{lem:bgr-pairing}: if `|F Y₂ - F Y₁| = m (g - 1)` with `m ∈ {1, 2}`,
then the block average has norm `≤ 1 - g⁻⁵ ‖2(g-1)α‖²`. -/
theorem pairing_block_contraction_univ {g m : ℕ} (hg : 3 ≤ g) (hm : m = 1 ∨ m = 2)
    (F : Fin (g ^ 5) → ℤ) (α : ℝ) {Y1 Y2 : Fin (g ^ 5)} (hne : Y1 ≠ Y2)
    (hjump : |F Y2 - F Y1| = (m : ℤ) * ((g : ℤ) - 1)) :
    ‖(1 / ((g ^ 5 : ℕ) : ℂ)) * ∑ Y : Fin (g ^ 5), ee (α * (F Y : ℝ))‖ ≤
      1 - (1 / ((g ^ 5 : ℕ) : ℝ)) * (distInt (2 * ((g : ℝ) - 1) * α)) ^ 2 := by
  have hJ : |F Y2 - F Y1| = ((m * (g - 1) : ℕ) : ℤ) := by
    rw [hjump]; push_cast [Nat.cast_sub (by omega : 1 ≤ g)]; ring
  have h1 := pairing_block_contraction (by omega : 1 ≤ g) F α hne hJ
  have h2 := one_sub_abs_cos_ge_half_dist_sq (g := g) hm α
  have hcast : ((m * (g - 1) : ℕ) : ℝ) = (m : ℝ) * ((g : ℝ) - 1) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ g)]; ring
  rw [hcast] at h1
  have harg : Real.pi * ((m : ℝ) * ((g : ℝ) - 1)) * α =
      Real.pi * (m : ℝ) * ((g : ℝ) - 1) * α := by ring
  rw [harg] at h1
  have hg5_pos : (0 : ℝ) < (g ^ 5 : ℕ) := by exact_mod_cast (pow_pos (by omega : 0 < g) 5)
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 / ((g ^ 5 : ℕ) : ℝ))
  have hsimp : 2 / ((g ^ 5 : ℕ) : ℝ) * (1 / 2 * (distInt (2 * ((g : ℝ) - 1) * α)) ^ 2) =
      1 / ((g ^ 5 : ℕ) : ℝ) * (distInt (2 * ((g : ℝ) - 1) * α)) ^ 2 := by ring
  linarith

/-- **Lemma `lem:bgr-pairing` `K`-block induction:** if `K` independent factors each have norm
`≤ c` (with `0 ≤ c`), their product has norm `≤ c^K`. -/
theorem pairing_product_contraction {K : ℕ} (f : Fin K → ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ i, ‖f i‖ ≤ c) :
    ‖∏ i : Fin K, f i‖ ≤ c ^ K := by
  induction K with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, norm_mul, pow_succ']
    exact mul_le_mul (hf 0) (ih (fun i => f i.succ) (fun i => hf i.succ))
      (norm_nonneg _) hc

end D9Contraction
end DigitSums

#print axioms DigitSums.D9Contraction.phi_g_bound
#print axioms DigitSums.D9Contraction.two_step_interior_contraction
#print axioms DigitSums.D9Contraction.three_step_add_contraction
#print axioms DigitSums.D9Contraction.three_step_prod_contraction
#print axioms DigitSums.D9Contraction.pairing_block_contraction
#print axioms DigitSums.D9Contraction.pairing_block_contraction_univ
#print axioms DigitSums.D9Contraction.pairing_product_contraction
