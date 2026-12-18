import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.DivisorFourier
import DigitSums.H1.DivisorMass
import DigitSums.H1.SquaredMass
import DigitSums.H1.TernaryDefs

/-!
# (Q2), step 1: the frequency expansion of the divisor sum

Source: `Paper1-v2.5-final.tex`, proof of (Q2), "From a sampled square to two short linear
forms", first paragraph: "Expand the periodic part of g as `Σ_β c_β e(βw)`, over reduced rationals
of denominator at most `2A`. Divisibility gives `|c_β| ≤ N^{o(1)}/den(β)`. … Then
`M_T ≪ N^{o(1)}/den(T)` and `Σ_T M_T² ≤ N^{o(1)}`."

* `q2_freq_expand`: `divW A v w = Σ_{r ≤ 2A} Σ*_{b mod r} cFreq A v r · e(bw/r)`, with
  `cFreq A v r = Σ_{x∼A, r∣x} v_x/x`. So `c_β = cFreq A v (den β)` depends only on `den β`.
* `cFreq_bound`: `‖cFreq A v r‖ ≤ 2 Bv / r` when `‖v‖ ≤ Bv` (here `Bv = Bd η N^η` gives the
  paper's `N^{o(1)}`).
* `pair_coeff_le`: `‖c_a‖‖c_b‖ ≤ Bv² (2/a)(2/b)`, so `M_T ≤ Bv² · pairMass A T`. With
  `pair_mass_bound` (`pairMass A T ≤ C A^ε / den T`) and `squared_mass`
  (`Σ_T pairMass A T² ≤ C A^ε`), both already proved, this is the paper's bound on `M_T`.

Rigor: [Formal] (Lean, fully proved).
-/

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

/-- The Fourier coefficient of the divisor sum at a reduced fraction of denominator `r`. -/
def cFreq (A : ℝ) (v : ℕ → ℂ) (r : ℕ) : ℂ :=
  ∑ x ∈ (Spec.dy A).filter (fun x : ℕ => r ∣ x), v x / (x : ℂ)

/-- The frequency expansion of `divW` over reduced fractions `b/r`, `r ≤ 2A`. -/
theorem q2_freq_expand (A : ℝ) (hA : 0 ≤ A) (v : ℕ → ℂ) (w : ℕ) :
    divW A v w = ∑ r ∈ Icc 1 ⌊2 * A⌋₊, ∑ b ∈ (range r).filter (fun b : ℕ => Nat.Coprime b r),
      cFreq A v r * Spec.e ((b : ℝ) * (w : ℤ) / r) := by
  have h := divisor_fourier A hA v (w : ℤ)
  unfold divW cFreq
  rw [← h]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Int.natCast_dvd_natCast]

/-- `|c_β| ≤ 2 Bv / den β`. -/
theorem cFreq_bound (A : ℝ) (hA : 1 ≤ A) (v : ℕ → ℂ) (Bv : ℝ) (hv : ∀ x, ‖v x‖ ≤ Bv)
    (r : ℕ) (hr : 1 ≤ r) : ‖cFreq A v r‖ ≤ 2 * Bv / r := by
  have hB0 : 0 ≤ Bv := (norm_nonneg _).trans (hv 0)
  rcases hB0.eq_or_lt with h0 | hpos
  · have hv0 : ∀ x, v x = 0 := fun x => norm_le_zero_iff.mp (h0 ▸ hv x)
    unfold cFreq; simp [hv0, ← h0]
  · set v' : ℕ → ℂ := fun x => v x / (Bv : ℂ) with hv'
    have hBc : (Bv : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hv'1 : ∀ x, ‖v' x‖ ≤ 1 := by
      intro x
      rw [hv', norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
        div_le_one hpos]
      exact hv x
    have hb := divisor_coeff_bound A hA v' hv'1 r hr
    have he : cFreq A v r = (Bv : ℂ) * ∑ x ∈ (Spec.dy A).filter (fun x : ℕ => r ∣ x), v' x / (x : ℂ) := by
      unfold cFreq; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _; rw [hv']; field_simp
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    calc Bv * ‖∑ x ∈ (Spec.dy A).filter (fun x : ℕ => r ∣ x), v' x / (x : ℂ)‖
        ≤ Bv * (2 / r) := mul_le_mul_of_nonneg_left hb hpos.le
      _ = 2 * Bv / r := by ring

/-- `|c_α c_β| ≤ Bv² (2/a)(2/b)`: the pair mass `M_T` is at most `Bv² · pairMass A T`. -/
theorem pair_coeff_le (A : ℝ) (hA : 1 ≤ A) (v : ℕ → ℂ) (Bv : ℝ) (hv : ∀ x, ‖v x‖ ≤ Bv)
    (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ‖cFreq A v a‖ * ‖cFreq A v b‖ ≤ Bv ^ 2 * ((2 / (a : ℝ)) * (2 / (b : ℝ))) := by
  have hB0 : 0 ≤ Bv := (norm_nonneg _).trans (hv 0)
  have h1 := cFreq_bound A hA v Bv hv a ha
  have h2 := cFreq_bound A hA v Bv hv b hb
  calc ‖cFreq A v a‖ * ‖cFreq A v b‖ ≤ (2 * Bv / a) * (2 * Bv / b) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = Bv ^ 2 * ((2 / (a : ℝ)) * (2 / (b : ℝ))) := by ring

end DigitSums.H1
