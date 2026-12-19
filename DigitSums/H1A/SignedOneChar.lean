import Mathlib
import DigitSums.H1A.SignedOneGrowth
import DigitSums.H1A.GapLetterInputs
/-!
# The function `g_χ` for characters modulo `2^k` (`SignedOneChar`)

For `χ` modulo `2^k` we put
* `gχ χ s = L(s, χ)` for `χ ≠ 1`;
* `gχ 1 s = (1 - 2^{-s}) ζ₁(s) / (s + 1)`, `ζ₁(s) = (s-1)ζ(s)` (Mathlib `riemannZeta₁`),
  i.e. `(s-1) L(s, χ₀)/(s+1)` (v4.3 l. 1093: "using `(s-1)ζ(s)/(s+1)` near the pole");
* `Fχ χ s = (s-1)/(s+1)` for `χ = 1`, else `1`.

Proved:
* `LSeries_mu_eq` : `Σ χ(n)μ(n) n^{-s} = Fχ/gχ` for `Re s > 1`;
* `gχ_differentiableOn` : holomorphic on `Re s > 1/2`;
* `log_gχ_le` : `log ‖gχ z‖ ≤ max(1-σ,0) log M + log(4(log M + 4))`, `M = 2^k(T + 6)`, for
  `1/2 ≤ σ ≤ 2`, `|t| ≤ T + 2`;
* `gχ_center_lower` : `‖gχ(1+δ+it)‖ ≥ δ²/8` for `0 < δ ≤ 1`;
* `gχ_zero` : a zero `ρ` of `gχ` with `Re ρ > 0` has `Re ρ < 1` and is a zero of the primitive
  `L(s, χ*)` of positive multiplicity (so it lies in `GapLetter.zbox`).
-/

namespace SignedOne

open Complex
open scoped Classical

noncomputable section

variable {k : ℕ}

instance neZero_two_pow (k : ℕ) : NeZero (2 ^ k) := ⟨by positivity⟩

def gχ (χ : DirichletCharacter ℂ (2 ^ k)) (s : ℂ) : ℂ :=
  if χ = 1 then (1 - (2 : ℂ) ^ (-s)) * riemannZeta₁ s / (s + 1) else DirichletCharacter.LFunction χ s

def Fχ (χ : DirichletCharacter ℂ (2 ^ k)) (s : ℂ) : ℂ := if χ = 1 then (s - 1) / (s + 1) else 1

lemma one_sub_two_cpow_ne {s : ℂ} (hs : 0 < s.re) : 1 - (2 : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h1 : (2 : ℂ) ^ (-s) = 1 := by linear_combination -h
  have := congrArg norm h1
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    at this
  simp only [neg_re, norm_one] at this
  have : (2 : ℝ) ^ (-s.re) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  linarith

lemma norm_one_sub_two_cpow_le {s : ℂ} (hs : 0 ≤ s.re) : ‖1 - (2 : ℂ) ^ (-s)‖ ≤ 2 := by
  refine le_trans (norm_sub_le _ _) ?_
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
  simp only [norm_one, neg_re]
  have : (2 : ℝ) ^ (-s.re) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  linarith

lemma Fχ_norm_le (χ : DirichletCharacter ℂ (2 ^ k)) {s : ℂ} (hs : 0 ≤ s.re) : ‖Fχ χ s‖ ≤ 1 := by
  unfold Fχ
  split_ifs
  · have hs1 : s + 1 ≠ 0 := by intro h; have := congrArg re h; simp at this; linarith
    rw [norm_div, div_le_one (norm_pos_iff.mpr hs1)]
    -- `|s-1|² ≤ |s+1|²`
    have h1 : ‖s - 1‖ ^ 2 ≤ ‖s + 1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp; nlinarith
    by_contra hc; push Not at hc
    nlinarith [norm_nonneg (s + 1), norm_nonneg (s - 1)]
  · simp

lemma gχ_differentiableOn (χ : DirichletCharacter ℂ (2 ^ k)) :
    DifferentiableOn ℂ (gχ χ) {s : ℂ | 1 / 2 < s.re} := by
  intro s hs
  have hs : 1 / 2 < s.re := hs
  apply DifferentiableAt.differentiableWithinAt
  unfold gχ
  by_cases h : χ = 1
  · simp only [h, ite_true]
    have hs1 : s + 1 ≠ 0 := by intro h0; have := congrArg re h0; simp at this; linarith
    have h1 : DifferentiableAt ℂ (fun s : ℂ => (1 - (2 : ℂ) ^ (-s)) * riemannZeta₁ s) s :=
      ((differentiableAt_const _).sub ((differentiableAt_id.neg).const_cpow
        (Or.inl (by norm_num)))).mul (differentiable_riemannZeta₁ s)
    have h2 : DifferentiableAt ℂ (fun s : ℂ => s + 1) s := differentiableAt_id.add_const 1
    exact h1.div h2 hs1
  · simp only [h, ite_false]
    exact DirichletCharacter.differentiable_LFunction h s

/-- `L(s, χ₀) = (1 - 2^{-s}) ζ(s)` modulo `2^k`, `k ≥ 1`. -/
lemma LFunction_one_two_pow {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : s ≠ 1) :
    DirichletCharacter.LFunction (1 : DirichletCharacter ℂ (2 ^ k)) s =
      (1 - (2 : ℂ) ^ (-s)) * riemannZeta s := by
  have := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := 2 ^ k) hs
  rw [Nat.primeFactors_prime_pow (by omega) Nat.prime_two] at this
  simpa using this

lemma LSeries_mu_eq {k : ℕ} (hk : 1 ≤ k) (χ : DirichletCharacter ℂ (2 ^ k)) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (fun n => χ n * (ArithmeticFunction.moebius n : ℂ)) s = Fχ χ s / gχ χ s := by
  have hmul := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  have hL : LSeries (fun n => χ n) s = DirichletCharacter.LFunction χ s :=
    (DirichletCharacter.LFunction_eq_LSeries χ hs).symm
  have hfun : ((fun n : ℕ => χ n) * fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) =
      fun n : ℕ => χ (n : ZMod (2 ^ k)) * (ArithmeticFunction.moebius n : ℂ) := rfl
  rw [hfun, hL] at hmul
  have hLne : DirichletCharacter.LFunction χ s ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
  have hinv : LSeries (fun n => χ n * (ArithmeticFunction.moebius n : ℂ)) s =
      (DirichletCharacter.LFunction χ s)⁻¹ := by
    rw [← mul_eq_one_iff_eq_inv₀ hLne, mul_comm]
    exact hmul
  rw [hinv]
  unfold Fχ gχ
  by_cases h : χ = 1
  · subst h
    simp only [ite_true]
    have hs1 : s ≠ 1 := by intro h0; rw [h0] at hs; simp at hs
    have hsm : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hsp : s + 1 ≠ 0 := by intro h0; have := congrArg re h0; simp at this; linarith
    have h2 : 1 - (2 : ℂ) ^ (-s) ≠ 0 := one_sub_two_cpow_ne (by linarith)
    rw [LFunction_one_two_pow hk hs1, riemannZeta_eq_inv_sub_mul hs1] at hLne ⊢
    have hz : riemannZeta₁ s ≠ 0 := by
      intro h0; rw [h0] at hLne; simp at hLne
    field_simp
  · simp only [h, ite_false]; rw [one_div]

lemma LSeries_mu_norm_le (χ : DirichletCharacter ℂ (2 ^ k)) {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries (fun n => χ n * (ArithmeticFunction.moebius n : ℂ)) s‖ ≤ 1 + 1 / (s.re - 1) := by
  have hσ : 0 < s.re - 1 := by linarith
  obtain ⟨hsum, hle⟩ := tsum_rpow_tail_le (K := 1) le_rfl hσ
  have hterm : ∀ n : ℕ, ‖LSeries.term (fun n => χ n * (ArithmeticFunction.moebius n : ℂ)) s (n + 1)‖ ≤
      ((n + 1 : ℕ) : ℝ) ^ (-(s.re - 1) - 1) := by
    intro n
    rw [LSeries.norm_term_eq, ite_eq_right (by omega)]
    have h1 : ‖χ ((n + 1 : ℕ) : ZMod (2 ^ k)) * (ArithmeticFunction.moebius (n + 1) : ℂ)‖ ≤ 1 := by
      rw [norm_mul]
      have := DirichletCharacter.norm_le_one χ ((n + 1 : ℕ) : ZMod (2 ^ k))
      have h2 : ‖(ArithmeticFunction.moebius (n + 1) : ℂ)‖ ≤ 1 := by
        have := ArithmeticFunction.abs_moebius_le_one (n := n + 1)
        rw [show ((ArithmeticFunction.moebius (n + 1) : ℤ) : ℂ) =
          (((ArithmeticFunction.moebius (n + 1) : ℤ) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_eq_abs]
        exact_mod_cast this
      nlinarith [norm_nonneg (χ ((n + 1 : ℕ) : ZMod (2 ^ k))),
        norm_nonneg (ArithmeticFunction.moebius (n + 1) : ℂ)]
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ s.re := by positivity
    calc _ ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ s.re := div_le_div_of_nonneg_right h1 hpos.le
      _ = _ := by rw [one_div, ← Real.rpow_neg (by positivity)]; ring_nf
  have hsumN : Summable (fun n : ℕ =>
      ‖LSeries.term (fun n => χ n * (ArithmeticFunction.moebius n : ℂ)) s (n + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum
  have hsummable : LSeriesSummable (fun n => χ n * (ArithmeticFunction.moebius n : ℂ)) s := by
    unfold LSeriesSummable
    rw [← summable_nat_add_iff 1]
    exact Summable.of_norm hsumN
  unfold LSeries
  rw [← hsummable.sum_add_tsum_nat_add 1]
  simp only [Finset.range_one, Finset.sum_singleton, LSeries.term_zero, zero_add]
  refine le_trans (norm_tsum_le_tsum_norm hsumN) ?_
  refine le_trans (hsumN.tsum_le_tsum hterm hsum) ?_
  simpa using hle


lemma LSeries_norm_le_of_bdd (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries f s‖ ≤ 1 + 1 / (s.re - 1) := by
  have hσ : 0 < s.re - 1 := by linarith
  obtain ⟨hsum, hle⟩ := tsum_rpow_tail_le (K := 1) le_rfl hσ
  have hterm : ∀ n : ℕ, ‖LSeries.term f s (n + 1)‖ ≤ ((n + 1 : ℕ) : ℝ) ^ (-(s.re - 1) - 1) := by
    intro n
    rw [LSeries.norm_term_eq, ite_eq_right (by omega)]
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ s.re := by positivity
    calc _ ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ s.re := div_le_div_of_nonneg_right (hf _) hpos.le
      _ = _ := by rw [one_div, ← Real.rpow_neg (by positivity)]; ring_nf
  have hsumN : Summable (fun n : ℕ => ‖LSeries.term f s (n + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum
  have hsummable : LSeriesSummable f s := by
    unfold LSeriesSummable
    rw [← summable_nat_add_iff 1]
    exact Summable.of_norm hsumN
  unfold LSeries
  rw [← hsummable.sum_add_tsum_nat_add 1]
  simp only [Finset.range_one, Finset.sum_singleton, LSeries.term_zero, zero_add]
  refine le_trans (norm_tsum_le_tsum_norm hsumN) ?_
  refine le_trans (hsumN.tsum_le_tsum hterm hsum) ?_
  simpa using hle

/-! ## Growth and the centre-line lower bound -/

lemma log_le_of_le' {y B : ℝ} (hB : 1 ≤ B) (hy : 0 ≤ y) (h : y ≤ B) : Real.log y ≤ Real.log B := by
  rcases hy.eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]; exact Real.log_nonneg hB
  · exact Real.log_le_log h0 h

lemma norm_sub_one_le_norm_add_one {z : ℂ} (hz : 0 ≤ z.re) : ‖z - 1‖ ≤ ‖z + 1‖ := by
  have h1 : ‖z - 1‖ ^ 2 ≤ ‖z + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp; nlinarith
  by_contra hc; push Not at hc
  nlinarith [norm_nonneg (z + 1), norm_nonneg (z - 1)]

lemma one_le_norm_add_one {z : ℂ} (hz : 0 ≤ z.re) : 1 ≤ ‖z + 1‖ := by
  have := Complex.abs_re_le_norm (z + 1)
  simp at this; rw [abs_of_nonneg (by linarith)] at this; linarith

/-- **Growth of `gχ`**. -/
theorem gχ_norm_le (hk : 1 ≤ k) (χ : DirichletCharacter ℂ (2 ^ k)) {T : ℝ} (hT : 0 ≤ T) {z : ℂ}
    (h1 : 1 / 2 ≤ z.re) (h2 : z.re ≤ 2) (him : |z.im| ≤ T + 2) :
    ‖gχ χ z‖ ≤ 4 * ((2 : ℝ) ^ k * (T + 6)) ^ max (1 - z.re) 0 *
      (Real.log ((2 : ℝ) ^ k * (T + 6)) + 4) := by
  set M : ℝ := (2 : ℝ) ^ k * (T + 6) with hM
  have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hM1 : 1 ≤ M := by rw [hM]; nlinarith
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hceil : ((⌈|z.im|⌉₊ + 3 : ℕ) : ℝ) ≤ T + 6 := by
    push_cast
    have := Nat.ceil_lt_add_one (abs_nonneg z.im)
    linarith
  set e := max (1 - z.re) 0 with he
  have he0 : 0 ≤ e := le_max_right _ _
  have hmono : ∀ N : ℝ, 1 ≤ N → N ≤ M → N ^ e * (Real.log N + 4) ≤ M ^ e * (Real.log M + 4) := by
    intro N hN hNM
    apply mul_le_mul (Real.rpow_le_rpow (by linarith) hNM he0)
      (by linarith [Real.log_le_log (by linarith) hNM]) (by linarith [Real.log_nonneg hN])
      (Real.rpow_nonneg (by linarith) _)
  have hBnn : 0 ≤ M ^ e * (Real.log M + 4) := by positivity
  unfold gχ
  split_ifs with hχ
  · -- principal
    have hz0 : 0 ≤ z.re := by linarith
    have hzp : z + 1 ≠ 0 := by
      intro h0; have := one_le_norm_add_one hz0; rw [h0, norm_zero] at this; linarith
    rw [norm_div, norm_mul]
    have hA := norm_one_sub_two_cpow_le hz0
    have hZ := zeta₁_norm_le h1 h2
    have hK1 : (1 : ℝ) ≤ ((⌈|z.im|⌉₊ + 3 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈|z.im|⌉₊]
    have hKM : ((⌈|z.im|⌉₊ + 3 : ℕ) : ℝ) ≤ M := by
      rw [hM]; nlinarith
    have hZ' : ‖riemannZeta₁ z‖ ≤ (‖z - 1‖ + 1) * (M ^ e * (Real.log M + 4)) := by
      refine le_trans hZ ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hmono _ hK1 hKM) (by positivity)
    have hn1 := one_le_norm_add_one hz0
    have hratio : (‖z - 1‖ + 1) / ‖z + 1‖ ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have := norm_sub_one_le_norm_add_one hz0
      linarith
    calc ‖1 - (2 : ℂ) ^ (-z)‖ * ‖riemannZeta₁ z‖ / ‖z + 1‖
        ≤ 2 * ((‖z - 1‖ + 1) * (M ^ e * (Real.log M + 4))) / ‖z + 1‖ :=
          div_le_div_of_nonneg_right (mul_le_mul hA hZ' (norm_nonneg _) (by norm_num))
            (by linarith)
      _ = 2 * ((‖z - 1‖ + 1) / ‖z + 1‖) * (M ^ e * (Real.log M + 4)) := by ring
      _ ≤ 2 * 2 * (M ^ e * (Real.log M + 4)) := by gcongr
      _ = _ := by ring
  · -- non-principal
    have hL := LFunction_norm_le hχ h1 h2
    have hN1 : (1 : ℝ) ≤ ((2 ^ k * (⌈|z.im|⌉₊ + 3) : ℕ) : ℝ) := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) ⌈|z.im|⌉₊]
    have hNM : ((2 ^ k * (⌈|z.im|⌉₊ + 3) : ℕ) : ℝ) ≤ M := by
      have : ((2 ^ k * (⌈|z.im|⌉₊ + 3) : ℕ) : ℝ) = (2 : ℝ) ^ k * ((⌈|z.im|⌉₊ + 3 : ℕ) : ℝ) := by
        push_cast; ring
      rw [this, hM]; exact mul_le_mul_of_nonneg_left hceil (by positivity)
    calc _ ≤ _ := hL
      _ ≤ M ^ e * (Real.log M + 4) := hmono _ hN1 hNM
      _ ≤ _ := by linarith

theorem log_gχ_le (hk : 1 ≤ k) (χ : DirichletCharacter ℂ (2 ^ k)) {T : ℝ} (hT : 0 ≤ T) {z : ℂ}
    (h1 : 1 / 2 ≤ z.re) (h2 : z.re ≤ 2) (him : |z.im| ≤ T + 2) :
    Real.log ‖gχ χ z‖ ≤ max (1 - z.re) 0 * Real.log ((2 : ℝ) ^ k * (T + 6)) +
      Real.log (4 * (Real.log ((2 : ℝ) ^ k * (T + 6)) + 4)) := by
  set M : ℝ := (2 : ℝ) ^ k * (T + 6) with hM
  have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hM1 : 1 ≤ M := by rw [hM]; nlinarith
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hB := gχ_norm_le hk χ hT h1 h2 him
  rw [← hM] at hB
  have hB1 : 1 ≤ 4 * M ^ max (1 - z.re) 0 * (Real.log M + 4) := by
    have : 1 ≤ M ^ max (1 - z.re) 0 := Real.one_le_rpow hM1 (le_max_right _ _)
    nlinarith
  refine le_trans (log_le_of_le' hB1 (norm_nonneg _) hB) (le_of_eq ?_)
  have hMe : 0 < M ^ max (1 - z.re) 0 := by positivity
  rw [show 4 * M ^ max (1 - z.re) 0 * (Real.log M + 4) =
      M ^ max (1 - z.re) 0 * (4 * (Real.log M + 4)) by ring,
    Real.log_mul hMe.ne' (by positivity), Real.log_rpow (by linarith)]

/-- **Lower bound on the centre line**. -/
theorem gχ_center_lower (hk : 1 ≤ k) (χ : DirichletCharacter ℂ (2 ^ k)) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (t : ℝ) :
    gχ χ (((1 + δ : ℝ) : ℂ) + t * I) ≠ 0 ∧ δ ^ 2 / 8 ≤ ‖gχ χ (((1 + δ : ℝ) : ℂ) + t * I)‖ := by
  set s : ℂ := ((1 + δ : ℝ) : ℂ) + t * I with hs
  have hre : s.re = 1 + δ := by simp [hs]
  have him : s.im = t := by simp [hs]
  have hs1 : 1 < s.re := by rw [hre]; linarith
  have hEq := LSeries_mu_eq hk χ hs1
  have hLS := LSeries_mu_norm_le χ hs1
  rw [hre, show 1 + δ - 1 = δ by ring] at hLS
  -- the L-series does not vanish
  have hmul := DirichletCharacter.LSeries.mul_mu_eq_one χ hs1
  have hfun : ((fun n : ℕ => χ n) * fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) =
      fun n : ℕ => χ (n : ZMod (2 ^ k)) * (ArithmeticFunction.moebius n : ℂ) := rfl
  rw [hfun] at hmul
  have hLSne : LSeries (fun n : ℕ => χ (n : ZMod (2 ^ k)) * (ArithmeticFunction.moebius n : ℂ)) s ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmul; exact zero_ne_one hmul
  -- `‖F‖ ≥ δ/4`
  have hF : δ / 4 ≤ ‖Fχ χ s‖ := by
    unfold Fχ
    split_ifs
    · have hsp : s + 1 ≠ 0 := by intro h0; have := congrArg re h0; simp [hre] at this; linarith
      rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr hsp)]
      have hsq : (δ / 4 * ‖s + 1‖) ^ 2 ≤ ‖s - 1‖ ^ 2 := by
        rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [add_re, one_re, add_im, one_im, sub_re, sub_im, hre, him]
        have e1 : (δ / 4) ^ 2 ≤ 1 / 16 := by nlinarith
        have e2 : (1 + δ + 1) * (1 + δ + 1) ≤ 9 := by nlinarith
        nlinarith [sq_nonneg t, sq_nonneg δ, mul_le_mul e1 e2 (by positivity) (by norm_num)]
      by_contra hc; push Not at hc
      nlinarith [norm_nonneg (s - 1), norm_nonneg (s + 1), hδ]
    · simp; linarith
  have hFne : Fχ χ s ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hF; linarith
  have hgne : gχ χ s ≠ 0 := by
    intro h0; rw [h0, div_zero] at hEq; exact hLSne hEq
  refine ⟨hgne, ?_⟩
  have hg : ‖gχ χ s‖ = ‖Fχ χ s‖ /
      ‖LSeries (fun n : ℕ => χ (n : ZMod (2 ^ k)) * (ArithmeticFunction.moebius n : ℂ)) s‖ := by
    rw [hEq, norm_div, div_div_cancel₀ (norm_ne_zero_iff.mpr hFne)]
  rw [hg, le_div_iff₀ (norm_pos_iff.mpr hLSne)]
  have h1 : δ ^ 2 / 8 * (1 + 1 / δ) ≤ δ / 4 := by
    rw [mul_add, mul_one, show δ ^ 2 / 8 * (1 / δ) = δ / 8 by field_simp]
    nlinarith
  calc δ ^ 2 / 8 * ‖LSeries (fun n : ℕ => χ (n : ZMod (2 ^ k)) * (ArithmeticFunction.moebius n : ℂ)) s‖
      ≤ δ ^ 2 / 8 * (1 + 1 / δ) := mul_le_mul_of_nonneg_left hLS (by positivity)
    _ ≤ δ / 4 := h1
    _ ≤ _ := hF

/-! ## Zeros of `gχ` -/

lemma LFunction_eq_zeta_of_level_one {d : ℕ} [NeZero d] (ψ : DirichletCharacter ℂ d) (hd : d = 1) :
    DirichletCharacter.LFunction ψ = riemannZeta := by
  subst hd; exact DirichletCharacter.LFunction_modOne_eq

lemma zeta_order_ne_top {ρ : ℂ} (hρ : ρ ≠ 1) : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
  intro htop
  rw [analyticOrderAt_eq_top] at htop
  -- then `ζ₁` vanishes near `ρ`, hence everywhere
  have hev : ∀ᶠ z in nhds ρ, riemannZeta₁ z = 0 := by
    have hne : ∀ᶠ z in nhds ρ, z ≠ 1 := isOpen_compl_singleton.mem_nhds hρ
    filter_upwards [htop, hne] with z hz hz1
    have := riemannZeta_eq_inv_sub_mul hz1
    rw [hz] at this
    have hs : (z - 1)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hz1)
    exact (mul_eq_zero.mp this.symm).resolve_left hs
  have han : AnalyticOnNhd ℂ riemannZeta₁ Set.univ :=
    fun z _ => differentiable_riemannZeta₁.analyticAt z
  have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ ρ) hev (Set.mem_univ (1 : ℂ))
  simp at this

/-- **Zeros of `gχ`**. -/
theorem gχ_zero (hk : 1 ≤ k) (χ : DirichletCharacter ℂ (2 ^ k)) {ρ : ℂ} (hρ : gχ χ ρ = 0)
    (hre : 0 < ρ.re) : ρ.re < 1 ∧ GapLetter.zmult χ.primitiveCharacter ρ ≠ 0 := by
  have : NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero χ⟩
  unfold gχ at hρ
  split_ifs at hρ with hχ
  · -- principal: a zero of `ζ`
    have hsp : ρ + 1 ≠ 0 := by intro h0; have := congrArg re h0; simp at this; linarith
    have h2 := one_sub_two_cpow_ne hre
    have hz1 : riemannZeta₁ ρ = 0 := by
      rcases mul_eq_zero.mp ((div_eq_zero_iff.mp hρ).resolve_right hsp) with h | h
      · exact absurd h h2
      · exact h
    have hρ1 : ρ ≠ 1 := by intro h0; rw [h0, riemannZeta₁_one] at hz1; exact one_ne_zero hz1
    have hz : riemannZeta ρ = 0 := by rw [riemannZeta_eq_inv_sub_mul hρ1, hz1, mul_zero]
    have hcond : χ.conductor = 1 := by rw [hχ]; exact DirichletCharacter.conductor_one
    have hLz := LFunction_eq_zeta_of_level_one χ.primitiveCharacter hcond
    refine ⟨?_, ?_⟩
    · by_contra hc; push Not at hc
      exact riemannZeta_ne_zero_of_one_le_re hc hz
    · unfold GapLetter.zmult H4P.HL.D.Inputs.MV07.zeroMult
      rw [dite_eq_right (NeZero.ne _), hLz]
      have han : AnalyticAt ℂ riemannZeta ρ :=
        (differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton) ρ hρ1
      have h0 : analyticOrderAt riemannZeta ρ ≠ 0 := by
        rw [Ne, han.analyticOrderAt_eq_zero]; exact fun h => h hz
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (zeta_order_ne_top hρ1)
      rw [← hm] at h0 ⊢
      simp only [ENat.toNat_natCast]
      exact_mod_cast h0
  · -- non-principal
    have hprim1 : χ.primitiveCharacter ≠ 1 := by
      intro h1
      apply hχ
      rw [← DirichletCharacter.changeLevel_primitiveCharacter χ, h1]
      exact DirichletCharacter.changeLevel_one _
    have hcl := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter
      (s := ρ) (Or.inl hprim1)
    rw [DirichletCharacter.changeLevel_primitiveCharacter, hρ,
      Nat.primeFactors_prime_pow (by omega) Nat.prime_two] at hcl
    simp only [Finset.prod_singleton] at hcl
    have hfac : 1 - χ.primitiveCharacter (2 : ℕ) * (2 : ℂ) ^ (-ρ) ≠ 0 := by
      intro h0
      have h1 : χ.primitiveCharacter (2 : ℕ) * (2 : ℂ) ^ (-ρ) = 1 := by linear_combination -h0
      have := congrArg norm h1
      rw [norm_mul, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)] at this
      simp only [neg_re, norm_one] at this
      have hc := DirichletCharacter.norm_le_one χ.primitiveCharacter ((2 : ℕ) : ZMod χ.conductor)
      have hlt : (2 : ℝ) ^ (-ρ.re) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      have : ‖χ.primitiveCharacter ((2 : ℕ) : ZMod χ.conductor)‖ * (2 : ℝ) ^ (-ρ.re) < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) hc) hlt
      linarith
    have hLp : DirichletCharacter.LFunction χ.primitiveCharacter ρ = 0 := by
      rcases mul_eq_zero.mp hcl.symm with h | h
      · exact h
      · exact absurd h hfac
    refine ⟨?_, ?_⟩
    · by_contra hc; push Not at hc
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hc hρ
    · exact (GapLetter.zmult_pos_of_zero hprim1 hLp).ne'

end

end SignedOne

#print axioms SignedOne.gχ_zero
