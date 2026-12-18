import Mathlib

/-!
# Node R8.6 (Duet E, seat r8c): elementary bounds for `ζ` near `1` and finite Euler products

Paper: `H4-final-v7.3.tex`, l.329 ("the bounds `|ζ(1+σ+it)| ≪ σ^{-1}` … together with the rapid
decay of `ϑ`"; "`∏_a ζ(1+z_a+z'_a)/(ζ(1+z_a)ζ(1+z'_a)) = (log R)^{-ρ} ∏_a (…)(1 + o(1))`").
Only the following elementary facts are used (no Input):

* `zsum_near_one` : `‖ζ(1+s) - 1/s‖ ≤ 4` for `Re s > 0`, `‖s‖ ≤ 1` (`ζ` as the Dirichlet series);
* `zR_le` : `∑ n^{-σ} ≤ 1/(σ-1) + 4` for `1 < σ ≤ 2`;
* `FY` (the Euler product over primes `< Y`) : `‖FY s‖, ‖FY s⁻¹‖ ≤ ∑ n^{-Re s}`, and
  `‖ζ(s) - FY s‖ ≤ Y^{-(σ-1)/2} ∑ n^{-(1+σ)/2}`.

STATUS: PROVED (compiled by seat r8c; no `sorry`).
-/

open Real Complex Filter Topology Finset

namespace H4P.HL.E.R8c

/-- `ζ(z) = ∑ n^{-z}` as a Dirichlet series (the `n = 0` term is `0` for `z ≠ 0`). -/
noncomputable def zsum (z : ℂ) : ℂ := ∑' n : ℕ, (n : ℂ) ^ (-z)

/-- `∑ n^{-σ}` (real). -/
noncomputable def zR (σ : ℝ) : ℝ := ∑' n : ℕ, ‖(n : ℂ) ^ (-(σ : ℂ))‖

theorem norm_natCast_cpow (n : ℕ) (z : ℂ) (hz : z.re ≠ 0) :
    ‖(n : ℂ) ^ (-z)‖ = (n : ℝ) ^ (-z.re) := by
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_nonneg (Nat.cast_nonneg n)
    (by simpa using hz)]
  simp

theorem summable_norm_cpow {z : ℂ} (hz : 1 < z.re) :
    Summable fun n : ℕ => ‖(n : ℂ) ^ (-z)‖ := by
  have := summable_riemannZetaSummand hz
  simpa [riemannZetaSummandHom] using this

theorem summable_cpow {z : ℂ} (hz : 1 < z.re) : Summable fun n : ℕ => (n : ℂ) ^ (-z) :=
  (summable_norm_cpow hz).of_norm

/-- One step of the comparison of `∑ n^{-1-s}` with `∫ x^{-1-s} dx`. -/
theorem term_bound {s : ℂ} (hs : 0 < s.re) (hs1 : ‖s‖ ≤ 1) (x : ℝ) (hx : 1 ≤ x) :
    ‖(x : ℂ) ^ (-(1 + s)) - ((x : ℂ) ^ (-s) - ((x + 1 : ℝ) : ℂ) ^ (-s)) / s‖ ≤ 2 / x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  set lx := Real.log x
  set ℓ := Real.log (x + 1) - Real.log x with hℓ
  have hc1 : (x : ℂ) ^ (-(1 + s)) = (1 / x : ℂ) * cexp (-s * lx) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx0.ne'), ← Complex.ofReal_log hx0.le]
    rw [show (Real.log x : ℂ) * -(1 + s) = -(Real.log x : ℂ) + -s * lx by ring, Complex.exp_add]
    congr 1
    rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hx0]; simp
  have hc2 : (x : ℂ) ^ (-s) = cexp (-s * lx) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx0.ne'), ← Complex.ofReal_log hx0.le]
    congr 1; simp only [lx]; ring
  have hc3 : ((x + 1 : ℝ) : ℂ) ^ (-s) = cexp (-s * lx) * cexp (-s * ℓ) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (by linarith : (0 : ℝ) < x + 1).ne'),
      ← Complex.ofReal_log (by linarith : (0 : ℝ) ≤ x + 1), ← Complex.exp_add]
    congr 1; rw [hℓ]; push_cast; ring
  rw [hc1, hc2, hc3]
  have key : (1 / x : ℂ) * cexp (-s * lx) - (cexp (-s * lx) - cexp (-s * lx) * cexp (-s * ℓ)) / s =
      cexp (-s * lx) * ((cexp (-s * ℓ) - 1 - (-s * ℓ)) + s * ((1 / x : ℂ) - ℓ)) / s := by
    field_simp; ring
  rw [key, norm_div, norm_mul]
  have hE : ‖cexp (-s * lx)‖ ≤ 1 := by
    rw [Complex.norm_exp]
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ lx := Real.log_nonneg hx
    simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    nlinarith
  -- bounds on `ℓ = log(1 + 1/x)`
  have hℓ1 : ℓ ≤ 1 / x := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (x + 1) / x)
    rw [Real.log_div (by linarith) hx0.ne'] at h
    have : (x + 1) / x - 1 = 1 / x := by field_simp; ring
    linarith
  have hℓ2 : 1 / (x + 1) ≤ ℓ := by
    have h := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < (x + 1) / x)
    rw [Real.log_div (by linarith) hx0.ne'] at h
    have : 1 - ((x + 1) / x)⁻¹ = 1 / (x + 1) := by field_simp; ring
    linarith
  have hℓ0 : 0 ≤ ℓ := le_trans (by positivity) hℓ2
  have hsℓ : ‖-s * (ℓ : ℂ)‖ ≤ 1 := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hℓ0]
    have : ℓ ≤ 1 := hℓ1.trans (by rw [div_le_one hx0]; exact hx)
    nlinarith [norm_nonneg s]
  have h1 := Complex.norm_exp_sub_one_sub_id_le hsℓ
  have h2 : ‖s * ((1 / x : ℂ) - ℓ)‖ ≤ ‖s‖ * (1 / x ^ 2) := by
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have e : (1 / x : ℂ) - ℓ = ((1 / x - ℓ : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have : 1 / x - 1 / (x + 1) ≤ 1 / x ^ 2 := by
      rw [div_sub_div _ _ hx0.ne' (by linarith)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have h3 : ‖-s * (ℓ : ℂ)‖ ^ 2 ≤ ‖s‖ ^ 2 * (1 / x ^ 2) := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hℓ0, mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have : ℓ ^ 2 ≤ (1 / x) ^ 2 := pow_le_pow_left₀ hℓ0 hℓ1 2
    simpa [div_pow] using this
  have hsum : ‖(cexp (-s * ℓ) - 1 - (-s * ℓ)) + s * ((1 / x : ℂ) - ℓ)‖ ≤
      ‖s‖ * (2 / x ^ 2) := by
    calc _ ≤ ‖cexp (-s * ℓ) - 1 - (-s * ℓ)‖ + ‖s * ((1 / x : ℂ) - ℓ)‖ := norm_add_le _ _
      _ ≤ ‖s‖ ^ 2 * (1 / x ^ 2) + ‖s‖ * (1 / x ^ 2) := by linarith
      _ ≤ ‖s‖ * (2 / x ^ 2) := by
          have : ‖s‖ ^ 2 ≤ ‖s‖ := by nlinarith [norm_nonneg s]
          have hx2 : 0 ≤ 1 / x ^ 2 := by positivity
          have : ‖s‖ ^ 2 * (1 / x ^ 2) ≤ ‖s‖ * (1 / x ^ 2) := mul_le_mul_of_nonneg_right this hx2
          have e : ‖s‖ * (2 / x ^ 2) = ‖s‖ * (1 / x ^ 2) + ‖s‖ * (1 / x ^ 2) := by ring
          linarith
  rw [div_le_iff₀ hsn]
  calc ‖cexp (-s * lx)‖ * ‖(cexp (-s * ℓ) - 1 - (-s * ℓ)) + s * ((1 / x : ℂ) - ℓ)‖
      ≤ 1 * (‖s‖ * (2 / x ^ 2)) :=
        mul_le_mul hE hsum (norm_nonneg _) zero_le_one
    _ = 2 / x ^ 2 * ‖s‖ := by ring

theorem summable_inv_sq_succ : Summable fun n : ℕ => (2 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
  have := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
    (Nat.succ_injective)
  have := this.mul_left 2
  refine this.congr fun n => ?_
  simp [Function.comp, div_eq_mul_inv]

theorem tsum_inv_sq_succ_le : ∑' n : ℕ, (2 : ℝ) / ((n : ℝ) + 1) ^ 2 ≤ 4 := by
  have h := hasSum_zeta_two
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero] at h
  have h2 : HasSum (fun n : ℕ => (2 : ℝ) / ((n : ℝ) + 1) ^ 2) (2 * (π ^ 2 / 6)) := by
    have := h.mul_left 2
    simp only [zero_pow (two_ne_zero), div_zero, sub_zero] at this
    refine this.congr_fun fun n => ?_
    push_cast; ring
  rw [h2.tsum_eq]
  have := Real.pi_lt_d2
  have := Real.pi_pos
  nlinarith

/-- **`ζ(1+s) = 1/s + O(1)`** with an explicit constant. -/
theorem zsum_near_one {s : ℂ} (hs : 0 < s.re) (hs1 : ‖s‖ ≤ 1) :
    ‖zsum (1 + s) - 1 / s‖ ≤ 4 := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have hre : 1 < (1 + s).re := by simp; linarith
  set a : ℕ → ℂ := fun n => (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s) with ha
  set b : ℕ → ℂ := fun n => (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-(1 + s)) with hb
  set τ : ℕ → ℂ := fun n => b n - (a n - a (n + 1)) / s with hτ
  have hbsum : Summable b := by
    have := (summable_cpow hre).comp_injective Nat.succ_injective
    refine this.congr fun n => ?_
    simp [hb, Function.comp]
  have hτsum : Summable τ := by
    refine Summable.of_norm_bounded summable_inv_sq_succ fun n => ?_
    have := term_bound hs hs1 ((n : ℝ) + 1) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    simpa [hτ, ha, hb, add_assoc, one_add_one_eq_two] using this
  -- `∑ (a n - a (n+1)) / s = 1 / s`
  have hdsum : Summable fun n => (a n - a (n + 1)) / s := by
    refine (hbsum.sub hτsum).congr fun n => ?_
    simp [hτ]
  have hlim : Tendsto a atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have e : ∀ n : ℕ, ‖a n‖ = ((n : ℝ) + 1) ^ (-s.re) := by
      intro n
      rw [ha]; dsimp only
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      simp
    simp_rw [e]
    have := (tendsto_rpow_neg_atTop hs).comp (tendsto_natCast_atTop_atTop.atTop_add
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)))
    exact this
  have hd : ∑' n, (a n - a (n + 1)) / s = 1 / s := by
    have h1 := hdsum.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun N => ∑ i ∈ range N, (a i - a (i + 1)) / s) atTop (𝓝 ((a 0 - 0) / s)) := by
      have e : ∀ N, ∑ i ∈ range N, (a i - a (i + 1)) / s = (a 0 - a N) / s := by
        intro N
        rw [← Finset.sum_div, Finset.sum_range_sub']
      simp_rw [e]
      exact ((tendsto_const_nhds.sub hlim).div_const s)
    have := tendsto_nhds_unique h1 h2
    rw [this]
    simp [ha]
  have hz : zsum (1 + s) = ∑' n, b n := by
    rw [zsum, (summable_cpow hre).tsum_eq_zero_add]
    have h0 : (0 : ℂ) ^ (-(1 + s)) = 0 := by
      apply Complex.zero_cpow
      intro h
      have := congrArg Complex.re h
      simp at this; linarith
    rw [Nat.cast_zero, h0, zero_add]
    congr 1; ext n; simp [hb]
  have hsplit : ∑' n, b n = ∑' n, τ n + ∑' n, (a n - a (n + 1)) / s := by
    rw [← hτsum.tsum_add hdsum]; congr 1; ext n; simp [hτ]
  rw [hz, hsplit, hd, add_sub_cancel_right]
  calc ‖∑' n, τ n‖ ≤ ∑' n : ℕ, (2 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
        refine tsum_of_norm_bounded summable_inv_sq_succ.hasSum fun n => ?_
        have := term_bound hs hs1 ((n : ℝ) + 1) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
        simpa [hτ, ha, hb, add_assoc, one_add_one_eq_two] using this
    _ ≤ 4 := tsum_inv_sq_succ_le

theorem zsum_ofReal {σ : ℝ} (hσ : 1 < σ) : zsum (σ : ℂ) = (zR σ : ℂ) := by
  rw [zsum, zR, Complex.ofReal_tsum]
  congr 1; ext n
  rw [norm_natCast_cpow n _ (by simp; linarith)]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
  simp

/-- `∑ n^{-σ} ≤ 1/(σ-1) + 4` for `1 < σ ≤ 2`. -/
theorem zR_le {σ : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 2) : zR σ ≤ 1 / (σ - 1) + 4 := by
  have h := zsum_near_one (s := ((σ - 1 : ℝ) : ℂ)) (by simp; linarith)
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith)
  have e : (1 : ℂ) + ((σ - 1 : ℝ) : ℂ) = (σ : ℂ) := by push_cast; ring
  rw [e, zsum_ofReal hσ] at h
  have e2 : (zR σ : ℂ) - 1 / ((σ - 1 : ℝ) : ℂ) = ((zR σ - 1 / (σ - 1) : ℝ) : ℂ) := by
    push_cast; ring
  rw [e2, Complex.norm_real, Real.norm_eq_abs] at h
  linarith [(abs_le.mp h).2]

theorem zR_nonneg (σ : ℝ) : 0 ≤ zR σ := tsum_nonneg fun _ => norm_nonneg _

/-! ## Finite Euler products -/

/-- `FY Y s = ∏_{p < Y} (1 - p^{-s})⁻¹`. -/
noncomputable def FY (Y : ℕ) (s : ℂ) : ℂ := ∏ p ∈ Y.primesBelow, (1 - (p : ℂ) ^ (-s))⁻¹

theorem FY_eq_tsum {s : ℂ} (hs : 1 < s.re) (Y : ℕ) :
    FY Y s = ∑' m : Y.smoothNumbers, (m : ℂ) ^ (-s) := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have := EulerProduct.prod_primesBelow_geometric_eq_tsum_smoothNumbers
    (f := (riemannZetaSummandHom hs0 : ℕ →* ℂ))
    (summable_norm_cpow hs).of_norm Y
  simpa [FY, riemannZetaSummandHom] using this

theorem norm_cpow_prime_lt_one {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) :
    (p : ℝ) ^ (-σ) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

theorem norm_cpow_eq {p : ℕ} (hp : 0 < p) (s : ℂ) : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hp)]
  simp

/-- `∏_{p<Y} (1 - p^{-σ})⁻¹ ≤ ∑ n^{-σ}`. -/
theorem prod_le_zR {σ : ℝ} (hσ : 1 < σ) (Y : ℕ) :
    ∏ p ∈ Y.primesBelow, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ zR σ := by
  have h := FY_eq_tsum (s := (σ : ℂ)) (by simpa using hσ) Y
  have e : FY Y σ = ((∏ p ∈ Y.primesBelow, (1 - (p : ℝ) ^ (-σ))⁻¹ : ℝ) : ℂ) := by
    rw [FY]; push_cast
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow (Nat.cast_nonneg p)]
  have hpos : 0 ≤ ∏ p ∈ Y.primesBelow, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
    refine Finset.prod_nonneg fun p hp => ?_
    have := norm_cpow_prime_lt_one (Nat.prime_of_mem_primesBelow hp) (by linarith : 0 < σ)
    have : 0 < 1 - (p : ℝ) ^ (-σ) := by linarith
    positivity
  have h1 : ∏ p ∈ Y.primesBelow, (1 - (p : ℝ) ^ (-σ))⁻¹ = ‖FY Y σ‖ := by
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
  rw [h1, h]
  have hsum : Summable fun n : ℕ => ‖(n : ℂ) ^ (-(σ : ℂ))‖ := summable_norm_cpow (by simpa using hσ)
  calc ‖∑' m : Y.smoothNumbers, (m : ℂ) ^ (-(σ : ℂ))‖
      ≤ ∑' m : Y.smoothNumbers, ‖(m : ℂ) ^ (-(σ : ℂ))‖ :=
        norm_tsum_le_tsum_norm (hsum.subtype _)
    _ ≤ zR σ := by
        rw [zR]
        exact Summable.tsum_subtype_le (fun n : ℕ => ‖(n : ℂ) ^ (-(σ : ℂ))‖) Y.smoothNumbers
          (fun _ => norm_nonneg _) hsum

theorem norm_one_sub_inv_le {z : ℂ} {x : ℝ} (hz : ‖z‖ = x) (hx : x < 1) :
    ‖(1 - z)⁻¹‖ ≤ (1 - x)⁻¹ := by
  have h1 : 1 - x ≤ ‖1 - z‖ := by
    have := norm_sub_norm_le (1 : ℂ) z
    simp at this; linarith
  rw [norm_inv]
  exact inv_anti₀ (by linarith) h1

/-- `‖FY s‖ ≤ ∑ n^{-Re s}`. -/
theorem norm_FY_le {s : ℂ} (hs : 1 < s.re) (Y : ℕ) : ‖FY Y s‖ ≤ zR s.re := by
  refine le_trans ?_ (prod_le_zR hs Y)
  rw [FY, norm_prod]
  refine Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) fun p hp => ?_
  have hp' := Nat.prime_of_mem_primesBelow hp
  exact norm_one_sub_inv_le (norm_cpow_eq hp'.pos s)
    (norm_cpow_prime_lt_one hp' (by linarith))

/-- `‖FY s⁻¹‖ ≤ ∑ n^{-Re s}`. -/
theorem norm_FY_inv_le {s : ℂ} (hs : 1 < s.re) (Y : ℕ) : ‖(FY Y s)⁻¹‖ ≤ zR s.re := by
  refine le_trans ?_ (prod_le_zR hs Y)
  rw [FY, ← Finset.prod_inv_distrib, norm_prod]
  refine Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) fun p hp => ?_
  have hp' := Nat.prime_of_mem_primesBelow hp
  have hx := norm_cpow_prime_lt_one hp' (σ := s.re) (by linarith)
  have hx0 : 0 ≤ (p : ℝ) ^ (-s.re) := by positivity
  rw [inv_inv]
  calc ‖1 - (p : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-s)‖ := norm_sub_le _ _
    _ = 1 + (p : ℝ) ^ (-s.re) := by rw [norm_cpow_eq hp'.pos]; simp
    _ ≤ (1 - (p : ℝ) ^ (-s.re))⁻¹ := by
        rw [le_inv_comm₀ (by linarith) (by linarith)]
        have : (1 + (p : ℝ) ^ (-s.re))⁻¹ * (1 + (p : ℝ) ^ (-s.re)) = 1 :=
          inv_mul_cancel₀ (by linarith)
        rw [inv_eq_one_div, le_div_iff₀ (by linarith)]
        nlinarith

theorem FY_ne_zero {s : ℂ} (hs : 1 < s.re) (Y : ℕ) : FY Y s ≠ 0 := by
  rw [FY]
  refine Finset.prod_ne_zero_iff.mpr fun p hp => inv_ne_zero ?_
  have hp' := Nat.prime_of_mem_primesBelow hp
  intro h
  have : ‖(p : ℂ) ^ (-s)‖ = 1 := by rw [← sub_eq_zero.mp h]; simp
  rw [norm_cpow_eq hp'.pos] at this
  linarith [norm_cpow_prime_lt_one hp' (σ := s.re) (by linarith)]

theorem le_of_not_smooth {Y n : ℕ} (hn : n ≠ 0) (hs : n ∉ Y.smoothNumbers) : Y ≤ n := by
  rw [Nat.mem_smoothNumbers] at hs
  push Not at hs
  obtain ⟨p, hp, hpY⟩ := hs hn
  exact hpY.trans (Nat.le_of_mem_primeFactorsList hp)

/-- **Tail of the Euler product.** `‖ζ(s) - FY s‖ ≤ Y^{-(σ-1)/2} ∑ n^{-(1+σ)/2}`. -/
theorem norm_zsum_sub_FY {s : ℂ} (hs : 1 < s.re) {Y : ℕ} (hY : 1 ≤ Y) :
    ‖zsum s - FY Y s‖ ≤ (Y : ℝ) ^ (-((s.re - 1) / 2)) * zR ((1 + s.re) / 2) := by
  set σ := s.re
  have hσ' : 1 < (1 + σ) / 2 := by linarith
  have hsum := summable_cpow hs
  have hsumN := summable_norm_cpow hs
  have hsum2 : Summable fun n : ℕ => ‖(n : ℂ) ^ (-(((1 + σ) / 2 : ℝ) : ℂ))‖ :=
    summable_norm_cpow (by simpa using hσ')
  rw [zsum, FY_eq_tsum hs, _root_.tsum_subtype Y.smoothNumbers (fun n : ℕ => (n : ℂ) ^ (-s)), ← hsum.tsum_sub (hsum.indicator _)]
  have hbound : ∀ n : ℕ, ‖(n : ℂ) ^ (-s) - Y.smoothNumbers.indicator (fun n : ℕ => (n : ℂ) ^ (-s)) n‖ ≤
      (Y : ℝ) ^ (-((σ - 1) / 2)) * ‖(n : ℂ) ^ (-(((1 + σ) / 2 : ℝ) : ℂ))‖ := by
    intro n
    by_cases hn : n ∈ Y.smoothNumbers
    · rw [Set.indicator_of_mem hn, sub_self, norm_zero]; positivity
    · rw [Set.indicator_of_notMem hn, sub_zero]
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        have : (0 : ℂ) ^ (-s) = 0 := Complex.zero_cpow (by
          intro h; have := congrArg Complex.re h; simp at this; linarith)
        rw [Nat.cast_zero, this, norm_zero]; positivity
      have hYn := le_of_not_smooth hpos.ne' hn
      rw [norm_cpow_eq hpos, norm_cpow_eq hpos]
      simp only [Complex.ofReal_re]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hpos
      have e : (n : ℝ) ^ (-σ) = (n : ℝ) ^ (-((σ - 1) / 2)) * (n : ℝ) ^ (-((1 + σ) / 2)) := by
        rw [← Real.rpow_add (by linarith)]; ring_nf
      rw [e]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hY) (by exact_mod_cast hYn)
        (by linarith)
  calc ‖∑' n : ℕ, ((n : ℂ) ^ (-s) - Y.smoothNumbers.indicator (fun n : ℕ => (n : ℂ) ^ (-s)) n)‖
      ≤ ∑' n : ℕ, (Y : ℝ) ^ (-((σ - 1) / 2)) * ‖(n : ℂ) ^ (-(((1 + σ) / 2 : ℝ) : ℂ))‖ :=
        tsum_of_norm_bounded (hsum2.mul_left _).hasSum hbound
    _ = _ := by rw [tsum_mul_left, zR]

end H4P.HL.E.R8c
