import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Intake Q11757: delivery file `Q11757_DuetAGroupedRadixPush.lean`, imported verbatim except
namespace `Q11757` -> `Intake.Q11757`. Literature enters only through the hypothesis
structures `Lit_*` (taken as explicit arguments; never axioms or instances).
Tree status and bridges: `DigitSums/Intake/Q11757/Bridge.lean`. -/

/-
  Q11757_DuetAGroupedRadixPush.lean — Task Q11757 (SPINE-SWEEP-LEAN, One-More-Step Push)
  Direct attack on upstream residual ND-LEAN-901 (grouped-radix B = b^m and
  progression-modulus v = v_0 + q*w versions of Duet A row_bound / pair_good, which
  blocks prop:high-full -> ND-LEAN-005 -> ND-LEAN-001):
    1. `grouped_radix_mod_eq_sum_digits`: Exact base-b block-digit identity
         n % (b^m) = ∑_{i < m} ((n / b^i) % b) * b^i   (b ≥ 2, m ≥ 0).
    2. `grouped_radix_block_digit`: Exact j-th base-B (B = b^m) digit identity
         (n / (b^m)^j) % (b^m) = ∑_{i < m} ((n / b^(j*m + i)) % b) * b^i.
    3. `progression_exp_sum_norm_eq`: Exact unimodular phase factoring for v = v_0 + q*w:
         ‖∑_{w < W} e((v_0 + q*w) * ξ)‖ = ‖∑_{w < W} e(w * (q*ξ))‖.
    4. `progression_row_bound_geom_kernel`: Unconditional Mathlib geometric-series
       row-bound kernel for progression-modulus exponential sums:
         ‖∑_{w < W} e((v_0 + q*w) * ξ)‖ ≤ 2 / ‖1 - e(q*ξ)‖   whenever e(q*ξ) ≠ 1.

  Zero sorry, zero custom axioms.
-/


open scoped BigOperators
open Finset

namespace Intake.Q11757

/-! ### 1. Exact Grouped-Radix B = b^m Digit Identity (ND-LEAN-901, Part 1) -/

/-- Exact base-b block-digit decomposition: for any b ≥ 1 and m : ℕ,
    n % (b^m) = ∑_{i < m} ((n / b^i) % b) * b^i. -/
theorem grouped_radix_mod_eq_sum_digits (b : ℕ) (hb : 1 ≤ b) :
    ∀ (m n : ℕ), n % (b ^ m) = ∑ i ∈ Finset.range m, ((n / b ^ i) % b) * b ^ i := by
  intro m
  induction m with
  | zero =>
    intro n
    simp [Nat.mod_one]
  | succ m ih =>
    intro n
    rw [Finset.sum_range_succ, ← ih n]
    have hpow_pos : 0 < b ^ m := Nat.pow_pos hb
    have hdiv : n % (b ^ m * b) = n % (b ^ m) + b ^ m * ((n / b ^ m) % b) := by
      have h1 : n = b ^ m * (n / b ^ m) + n % (b ^ m) := (Nat.div_add_mod n (b ^ m)).symm
      have h2 : n / b ^ m = b * ((n / b ^ m) / b) + (n / b ^ m) % b :=
        (Nat.div_add_mod (n / b ^ m) b).symm
      have h3 : n = (b ^ m * b) * ((n / b ^ m) / b) + (n % (b ^ m) + b ^ m * ((n / b ^ m) % b)) := by
        calc
          n = b ^ m * (b * ((n / b ^ m) / b) + (n / b ^ m) % b) + n % (b ^ m) := by
                conv_lhs => rw [h1, h2]
          _ = (b ^ m * b) * ((n / b ^ m) / b) + (n % (b ^ m) + b ^ m * ((n / b ^ m) % b)) := by
                ring
      have hlt : n % (b ^ m) + b ^ m * ((n / b ^ m) % b) < b ^ m * b := by
        have ha : n % (b ^ m) < b ^ m := Nat.mod_lt n hpow_pos
        have hb' : (n / b ^ m) % b < b := Nat.mod_lt _ (by omega)
        have hle : (n / b ^ m) % b + 1 ≤ b := hb'
        nlinarith
      conv_lhs => rw [h3]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [pow_succ, hdiv]
    ring

/-- Exact j-th base-B (B = b^m) digit identity:
    (n / (b^m)^j) % (b^m) = ∑_{i < m} ((n / b^(j*m + i)) % b) * b^i. -/
theorem grouped_radix_block_digit (b m j n : ℕ) (hb : 1 ≤ b) :
    (n / (b ^ m) ^ j) % (b ^ m) =
      ∑ i ∈ Finset.range m, ((n / b ^ (j * m + i)) % b) * b ^ i := by
  rw [grouped_radix_mod_eq_sum_digits b hb m (n / (b ^ m) ^ j)]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Nat.div_div_eq_div_mul, ← pow_mul, ← pow_add, mul_comm m j]

/-! ### 2. Progression-Modulus v = v_0 + q*w Exponential-Sum Reduction (ND-LEAN-901, Part 2) -/

/-- Standard additive character e(t) = exp(2πi t). -/
noncomputable def eChar (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

lemma norm_eChar (t : ℝ) : ‖eChar t‖ = 1 := by
  unfold eChar
  have h : (2 * Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma eChar_add (x y : ℝ) : eChar (x + y) = eChar x * eChar y := by
  unfold eChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eChar_nat_mul (w : ℕ) (θ : ℝ) : eChar ((w : ℝ) * θ) = (eChar θ) ^ w := by
  induction w with
  | zero =>
    unfold eChar
    simp
  | succ w ih =>
    have hcast : ((w + 1 : ℕ) : ℝ) * θ = (w : ℝ) * θ + θ := by
      push_cast; ring
    rw [hcast, eChar_add, ih, pow_succ]

/-- Exact unimodular phase factoring for progression-modulus v = v_0 + q*w:
    ‖∑_{w < W} e((v_0 + q*w) * ξ)‖ = ‖∑_{w < W} e(w * (q*ξ))‖. -/
theorem progression_exp_sum_norm_eq (v₀ q W : ℕ) (ξ : ℝ) :
    ‖∑ w ∈ Finset.range W, eChar (((v₀ + q * w : ℕ) : ℝ) * ξ)‖ =
      ‖∑ w ∈ Finset.range W, eChar ((w : ℝ) * ((q : ℝ) * ξ))‖ := by
  have hrewrite :
      (∑ w ∈ Finset.range W, eChar (((v₀ + q * w : ℕ) : ℝ) * ξ)) =
        eChar ((v₀ : ℝ) * ξ) * ∑ w ∈ Finset.range W, eChar ((w : ℝ) * ((q : ℝ) * ξ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro w _
    have harg : (((v₀ + q * w : ℕ) : ℝ) * ξ) = (v₀ : ℝ) * ξ + (w : ℝ) * ((q : ℝ) * ξ) := by
      push_cast; ring
    rw [harg, eChar_add]
  rw [hrewrite, norm_mul, norm_eChar, one_mul]

/-- Exact geometric-series identity: (1 - z) * ∑_{w < W} z^w = 1 - z^W in ℂ. -/
lemma one_sub_mul_geom_sum (z : ℂ) (W : ℕ) :
    (1 - z) * (∑ w ∈ Finset.range W, z ^ w) = 1 - z ^ W := by
  induction W with
  | zero => simp
  | succ W ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- Unconditional progression-modulus row-bound geometric-series kernel (ND-LEAN-901):
    For any v₀, q, W : ℕ and ξ : ℝ with e(q*ξ) ≠ 1,
      ‖∑_{w < W} e((v₀ + q*w) * ξ)‖ ≤ 2 / ‖1 - e(q*ξ)‖. -/
theorem progression_row_bound_geom_kernel (v₀ q W : ℕ) (ξ : ℝ)
    (hne : eChar ((q : ℝ) * ξ) ≠ 1) :
    ‖∑ w ∈ Finset.range W, eChar (((v₀ + q * w : ℕ) : ℝ) * ξ)‖
      ≤ 2 / ‖1 - eChar ((q : ℝ) * ξ)‖ := by
  rw [progression_exp_sum_norm_eq]
  set z : ℂ := eChar ((q : ℝ) * ξ)
  have hsum_pow : (∑ w ∈ Finset.range W, eChar ((w : ℝ) * ((q : ℝ) * ξ))) =
      ∑ w ∈ Finset.range W, z ^ w := by
    refine Finset.sum_congr rfl ?_
    intro w _
    exact eChar_nat_mul w ((q : ℝ) * ξ)
  rw [hsum_pow]
  have h1z_ne : (1 - z) ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have h1z_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr h1z_ne
  have hgeom := one_sub_mul_geom_sum z W
  have hnorm_prod : ‖1 - z‖ * ‖∑ w ∈ Finset.range W, z ^ w‖ = ‖1 - z ^ W‖ := by
    rw [← norm_mul, hgeom]
  have hnum_le : ‖1 - z ^ W‖ ≤ 2 := by
    calc
      ‖1 - z ^ W‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ W‖ := norm_sub_le _ _
      _ = 1 + ‖z‖ ^ W := by rw [norm_one, norm_pow]
      _ = 1 + 1 ^ W := by rw [norm_eChar]
      _ = 2 := by norm_num
  rw [le_div_iff₀ h1z_pos]
  linarith

end Intake.Q11757
