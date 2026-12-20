import Mathlib
import DigitSums.H1A.VaughanEngine2
import DigitSums.H1A.Spec
/-!
# The Möbius identity of v4.3 (eq. `mu-identity`) and its triangle bound (`SignedEMobId`)

v4.3 ll. 1012–1017: with `m = μ·1_{[1,V]}`, `b' = μ − m`,
`μ = 2m − m⋆m⋆1 + b'⋆(b'⋆1)`.  In the names of `H1AVaughan`:
`μ = 2·muLe V − (muLe V ⋆ muLe V) ⋆ ζ + muGt V ⋆ (muGt V ⋆ ζ)` (`mob_identity`), and the
bilinear triangle bound `mob_triangle` on any finite set `S ⊆ [1, N]` against any weight `E`
(the `μ` analogue of `H1AVaughan.vaughan_triangle`).  The Type I coefficient
`(muLe V ⋆ muLe V)(a)` is bounded by `τ(a)` (`abs_muLe_muLe_le`) and vanishes for `a > V²`;
the Type II coefficients are `muGt V` (`|·| ≤ 1`, zero up to `V`) and `muGt V ⋆ ζ`
(`|·| ≤ τ`, zero up to `V`).  Weight-generic: it serves both the signed sampler and the
signed minor-arc bound.
-/

namespace SignedE

open Finset ArithmeticFunction H1AVaughan
open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable section

lemma muLe_add_muGt (V : ℕ) :
    muLe V + muGt V = ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) := by
  ext m
  simp only [ArithmeticFunction.add_apply, ArithmeticFunction.intCoe_apply]
  show (if m ≤ V then ((ArithmeticFunction.moebius m : ℤ) : ℝ) else 0) +
    (if V < m then ((ArithmeticFunction.moebius m : ℤ) : ℝ) else 0) = _
  by_cases h : m ≤ V
  · rw [if_pos h, if_neg (by omega), add_zero]
  · rw [if_neg h, if_pos (by omega), zero_add]

/-- **v4.3 eq. (mu-identity)** for `μ`. -/
theorem mob_identity (V : ℕ) :
    ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) =
      muLe V + muLe V - (muLe V * muLe V) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) +
        muGt V * (muGt V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) := by
  have h1 : (muLe V + muGt V) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = 1 := by
    rw [muLe_add_muGt]; exact ArithmeticFunction.coe_moebius_mul_coe_zeta
  rw [← muLe_add_muGt V]
  linear_combination (muLe V - muGt V) * h1

lemma weightMob_eq_identity (V m : ℕ) :
    DigitSums.H1A.Spec.weightMob m =
      2 * muLe V m - ((muLe V * muLe V) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) m +
        (muGt V * (muGt V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ))) m := by
  have h2 : ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) +
      (muLe V * muLe V) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) =
      muLe V + muLe V + muGt V * (muGt V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) := by
    rw [mob_identity V]; ring
  have h := congrArg (fun f : ArithmeticFunction ℝ => f m) h2
  simp only [ArithmeticFunction.intCoe_apply, ArithmeticFunction.add_apply] at h
  unfold DigitSums.H1A.Spec.weightMob
  linarith

/-- `|(muLe V ⋆ muLe V)(a)| ≤ τ(a)`. -/
lemma abs_muLe_muLe_le (V a : ℕ) : |(muLe V * muLe V) a| ≤ (a.divisors.card : ℝ) := by
  rw [ArithmeticFunction.mul_apply]
  calc |∑ x ∈ a.divisorsAntidiagonal, muLe V x.1 * muLe V x.2|
      ≤ ∑ x ∈ a.divisorsAntidiagonal, |muLe V x.1 * muLe V x.2| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ a.divisorsAntidiagonal, (1 : ℝ) := sum_le_sum fun x _ => by
        rw [abs_mul]
        have h : ∀ y, |muLe V y| ≤ 1 := fun y => by
          show |(if y ≤ V then ((ArithmeticFunction.moebius y : ℤ) : ℝ) else 0)| ≤ 1
          split_ifs
          · exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          · simp
        nlinarith [h x.1, h x.2, abs_nonneg (muLe V x.1), abs_nonneg (muLe V x.2)]
    _ = a.divisors.card := by
        rw [sum_const, nsmul_eq_mul, mul_one, ← Nat.map_div_right_divisors, card_map]

/-- `(muLe V ⋆ muLe V)(a) = 0` for `a > V²`. -/
lemma muLe_muLe_eq_zero {V a : ℕ} (ha : V * V < a) : (muLe V * muLe V) a = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun x hx => ?_
  have hx' := Nat.mem_divisorsAntidiagonal.1 hx
  show (if x.1 ≤ V then ((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) else 0) *
    (if x.2 ≤ V then ((ArithmeticFunction.moebius x.2 : ℤ) : ℝ) else 0) = 0
  by_cases h1 : x.1 ≤ V
  · by_cases h2 : x.2 ≤ V
    · exfalso
      have : x.1 * x.2 ≤ V * V := Nat.mul_le_mul h1 h2
      omega
    · rw [if_neg h2, mul_zero]
  · rw [if_neg h1, zero_mul]

lemma abs_muGt_le_one (V a : ℕ) : |muGt V a| ≤ 1 := by
  show |(if V < a then ((ArithmeticFunction.moebius a : ℤ) : ℝ) else 0)| ≤ 1
  split_ifs
  · exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  · simp

lemma muGt_eq_zero {V a : ℕ} (ha : a ≤ V) : muGt V a = 0 := by
  show (if V < a then ((ArithmeticFunction.moebius a : ℤ) : ℝ) else 0) = 0
  rw [if_neg (by omega)]

lemma abs_muGt_zeta_le (V b : ℕ) :
    |(muGt V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b| ≤ (b.divisors.card : ℝ) := by
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  calc |∑ d ∈ b.divisors, muGt V d| ≤ ∑ d ∈ b.divisors, |muGt V d| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ b.divisors, (1 : ℝ) := sum_le_sum fun d _ => abs_muGt_le_one V d
    _ = b.divisors.card := by simp

lemma muGt_zeta_eq_zero {V b : ℕ} (h : b ≤ V) :
    (muGt V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b = 0 := by
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  refine sum_eq_zero fun d hd => muGt_eq_zero (le_trans (Nat.divisor_le hd) h)

/-- **Triangle bound from the Möbius identity** (the `μ` analogue of `vaughan_triangle`). -/
theorem mob_triangle (V : ℕ) (E : ℕ → ℂ) (S : Finset ℕ) (N : ℕ)
    (hS : ∀ m ∈ S, 1 ≤ m ∧ m ≤ N) :
    ‖∑ m ∈ S, ((DigitSums.H1A.Spec.weightMob m : ℝ) : ℂ) * E m‖ ≤
      2 * ‖∑ m ∈ S, ((muLe V m : ℝ) : ℂ) * E m‖
      + ∑ a ∈ Icc 1 N, |(muLe V * muLe V) a| *
          ‖∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ S),
            (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) b : ℝ) : ℂ) * E (a * b)‖
      + ‖∑ a ∈ Icc 1 N, ((muGt V a : ℝ) : ℂ) *
          ∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ S),
            (((muGt V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b : ℝ) : ℂ) *
              E (a * b)‖ := by
  have hpt : ∀ m, ((DigitSums.H1A.Spec.weightMob m : ℝ) : ℂ) * E m =
      2 * (((muLe V m : ℝ) : ℂ) * E m) -
        (((((muLe V * muLe V) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) m : ℝ) : ℂ) * E m) +
        ((((muGt V * (muGt V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ))) m : ℝ) : ℂ) *
          E m) := by
    intro m
    rw [weightMob_eq_identity V m]
    push_cast
    ring
  rw [sum_congr rfl fun m _ => hpt m, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    conv_sum_eq_bilinear _ _ E S N hS, conv_sum_eq_bilinear _ _ E S N hS]
  have hC := typeI_bound (fun a => (muLe V * muLe V) a)
    (fun b => (ArithmeticFunction.zeta : ArithmeticFunction ℝ) b) E (Icc 1 N)
    (fun a => (Icc 1 N).filter (fun b => a * b ∈ S))
  have hD := bilinear_factor (fun a => muGt V a)
    (fun b => (muGt V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b) E (Icc 1 N)
    (fun a => (Icc 1 N).filter (fun b => a * b ∈ S))
  try simp only at hC hD
  rw [hD]
  refine le_trans (norm_add_le _ _) (add_le_add ?_ le_rfl)
  refine le_trans (norm_sub_le _ _) (add_le_add ?_ hC)
  rw [norm_mul]; simp

end

end SignedE

#print axioms SignedE.mob_identity
#print axioms SignedE.mob_triangle
