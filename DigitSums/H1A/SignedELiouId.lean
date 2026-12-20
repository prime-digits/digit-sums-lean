import Mathlib
import DigitSums.H1A.SignedEMobId
import DigitSums.H1A.SignedEFamily
/-!
# The Liouville identity of v4.3 (eq. `mu-identity`, second half) and its triangle bound
(`SignedELiouId`)

v4.3 ll. 1008–1013: with `m = μ·1_{[1,U]}`, `S = 1_□·1_{[1,U]}`, `c = 1⋆m − δ₁`,
`λ = S⋆m + 1_□⋆m − 1⋆S⋆m⋆m − (λ − S⋆m)⋆c`.
Since `c = −(μ_{>U} ⋆ 1)` (`(μ_{≤U} + μ_{>U}) ⋆ 1 = δ₁`), in the names of `H1AVaughan`:
`λ = sqLe U ⋆ muLe U + sq ⋆ muLe U − sqLe U ⋆ ((muLe U ⋆ muLe U) ⋆ ζ)
      + (λ − sqLe U ⋆ muLe U) ⋆ (muGt U ⋆ ζ)` (`liou_identity`; it is an algebraic identity in
`λ ⋆ 1 = 1_□` and `μ ⋆ 1 = δ₁`), and the triangle bound `liou_triangle` (the `λ` analogue of
`mob_triangle`).  Supporting facts: `sqLe U ⋆ muLe U` is supported on `[1, U²]`
(`sqLe_muLe_eq_zero`) and equals `λ` on `[1, U]` (`sqLe_muLe_eq_liou`), so the Type II
coefficient `λ − sqLe U ⋆ muLe U` vanishes up to `U` and is bounded by `2τ`
(`abs_liouMinus_le`).
-/

namespace SignedE

open Finset ArithmeticFunction H1AVaughan DigitSums.H1A.Spec
open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable section

/-- `λ` as a real arithmetic function. -/
def liouR : ArithmeticFunction ℝ := (liouAF : ArithmeticFunction ℝ)

/-- `1_□` as a real arithmetic function. -/
def sqR : ArithmeticFunction ℝ := (sqAF : ArithmeticFunction ℝ)

/-- `1_□ · 1_{[1,U]}`. -/
def sqLe (U : ℕ) : ArithmeticFunction ℝ := ⟨fun n => if n ≤ U then sqR n else 0, by simp⟩

/-- `ζ` over `ℝ`. -/
abbrev zR : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)

lemma liouR_apply (n : ℕ) : liouR n = weightLiouville n := by
  rw [weightLiouville_eq]; unfold liouR; rw [ArithmeticFunction.intCoe_apply]

lemma sqR_apply (n : ℕ) : sqR n = if n ≠ 0 ∧ IsSquare n then 1 else 0 := by
  unfold sqR; rw [ArithmeticFunction.intCoe_apply]
  show (((if n ≠ 0 ∧ IsSquare n then 1 else 0 : ℤ)) : ℝ) = _
  split_ifs <;> simp

lemma sqLe_apply (U n : ℕ) : sqLe U n = if n ≤ U then sqR n else 0 := rfl

lemma liouR_mul_zeta : liouR * zR = sqR := by
  ext n
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) liou_mul_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply] at h
  unfold liouR sqR
  rw [ArithmeticFunction.intCoe_apply, ← h]
  push_cast
  refine sum_congr rfl fun d _ => ?_
  rw [ArithmeticFunction.intCoe_apply]

lemma mu_zR : ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) * zR = 1 :=
  ArithmeticFunction.coe_moebius_mul_coe_zeta

lemma liouR_eq_sq_mu :
    liouR = sqR * ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) := by
  rw [← liouR_mul_zeta, mul_assoc, mul_comm zR, mu_zR, mul_one]

/-- **v4.3 eq. (mu-identity)**, the Liouville half. -/
theorem liou_identity (U : ℕ) :
    liouR = sqLe U * muLe U + sqR * muLe U - sqLe U * ((muLe U * muLe U) * zR) +
      (liouR - sqLe U * muLe U) * (muGt U * zR) := by
  have h1 : (muLe U + muGt U) * zR = 1 := by
    rw [muLe_add_muGt]; exact mu_zR
  have h2 := liouR_mul_zeta
  linear_combination (-(liouR - sqLe U * muLe U)) * h1 + muLe U * h2

lemma weightLiouville_eq_identity (U m : ℕ) :
    weightLiouville m = (sqLe U * muLe U) m + (sqR * muLe U) m -
      (sqLe U * ((muLe U * muLe U) * zR)) m + ((liouR - sqLe U * muLe U) * (muGt U * zR)) m := by
  rw [← liouR_apply]
  have h := congrArg (fun f : ArithmeticFunction ℝ => f m) (liou_identity U)
  simp only [_root_.add_apply, _root_.sub_apply] at h
  exact h

lemma abs_sqR_le (n : ℕ) : |sqR n| ≤ 1 := by
  rw [sqR_apply]; split_ifs <;> simp

lemma sqR_nonneg (n : ℕ) : 0 ≤ sqR n := by
  rw [sqR_apply]; split_ifs <;> norm_num

lemma abs_sqLe_le (U n : ℕ) : |sqLe U n| ≤ 1 := by
  rw [sqLe_apply]; split_ifs
  · exact abs_sqR_le n
  · simp

lemma abs_muLe_le (U n : ℕ) : |muLe U n| ≤ 1 := by
  show |(if n ≤ U then ((ArithmeticFunction.moebius n : ℤ) : ℝ) else 0)| ≤ 1
  split_ifs
  · exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  · simp

/-- `sqLe U ⋆ muLe U` vanishes beyond `U²`. -/
lemma sqLe_muLe_eq_zero {U a : ℕ} (ha : U * U < a) : (sqLe U * muLe U) a = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun x hx => ?_
  have hx' := Nat.mem_divisorsAntidiagonal.1 hx
  rw [sqLe_apply]
  show (if x.1 ≤ U then sqR x.1 else 0) *
    (if x.2 ≤ U then ((ArithmeticFunction.moebius x.2 : ℤ) : ℝ) else 0) = 0
  by_cases h1 : x.1 ≤ U
  · by_cases h2 : x.2 ≤ U
    · exfalso
      have : x.1 * x.2 ≤ U * U := Nat.mul_le_mul h1 h2
      omega
    · rw [if_neg h2, mul_zero]
  · rw [if_neg h1, zero_mul]

/-- `sqLe U ⋆ muLe U = λ` on `[1, U]`. -/
lemma sqLe_muLe_eq_liou {U a : ℕ} (ha : a ≤ U) : (sqLe U * muLe U) a = liouR a := by
  rw [liouR_eq_sq_mu, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  refine sum_congr rfl fun x hx => ?_
  have hx' := Nat.mem_divisorsAntidiagonal.1 hx
  have h1 : x.1 ≤ a := Nat.le_of_dvd (by omega) ⟨x.2, hx'.1.symm⟩
  have h2 : x.2 ≤ a := Nat.le_of_dvd (by omega) ⟨x.1, by rw [mul_comm]; exact hx'.1.symm⟩
  rw [sqLe_apply, if_pos (by omega), ArithmeticFunction.intCoe_apply]
  show sqR x.1 * (if x.2 ≤ U then ((ArithmeticFunction.moebius x.2 : ℤ) : ℝ) else 0) = _
  rw [if_pos (by omega)]

lemma abs_sqLe_muLe_le (U a : ℕ) : |(sqLe U * muLe U) a| ≤ (a.divisors.card : ℝ) := by
  rw [ArithmeticFunction.mul_apply]
  calc |∑ x ∈ a.divisorsAntidiagonal, sqLe U x.1 * muLe U x.2|
      ≤ ∑ x ∈ a.divisorsAntidiagonal, |sqLe U x.1 * muLe U x.2| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ a.divisorsAntidiagonal, (1 : ℝ) := sum_le_sum fun x _ => by
        rw [abs_mul]
        nlinarith [abs_sqLe_le U x.1, abs_muLe_le U x.2, abs_nonneg (sqLe U x.1),
          abs_nonneg (muLe U x.2)]
    _ = a.divisors.card := by
        rw [sum_const, nsmul_eq_mul, mul_one, ← Nat.map_div_right_divisors, card_map]

/-- The Type II coefficient `λ − sqLe U ⋆ muLe U` vanishes up to `U`. -/
lemma liouMinus_eq_zero {U a : ℕ} (ha : a ≤ U) : (liouR - sqLe U * muLe U) a = 0 := by
  rw [_root_.sub_apply, sqLe_muLe_eq_liou ha, sub_self]

/-- `|λ − sqLe U ⋆ muLe U| ≤ 2τ` on `a ≥ 1`. -/
lemma abs_liouMinus_le (U : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    |(liouR - sqLe U * muLe U) a| ≤ 2 * (a.divisors.card : ℝ) := by
  rw [_root_.sub_apply]
  have h1 : |liouR a| ≤ 1 := by rw [liouR_apply]; exact abs_weightLiouville_le a
  have h2 := abs_sqLe_muLe_le U a
  have h3 : (1 : ℝ) ≤ a.divisors.card := by
    have : 1 ≤ a.divisors.card := Finset.card_pos.2 ⟨1, Nat.one_mem_divisors.2 (by omega)⟩
    exact_mod_cast this
  calc |liouR a - (sqLe U * muLe U) a| ≤ |liouR a| + |(sqLe U * muLe U) a| := abs_sub _ _
    _ ≤ _ := by linarith

/-- **Triangle bound from the Liouville identity** (the `λ` analogue of `mob_triangle`). -/
theorem liou_triangle (U : ℕ) (E : ℕ → ℂ) (S : Finset ℕ) (N : ℕ)
    (hS : ∀ m ∈ S, 1 ≤ m ∧ m ≤ N) :
    ‖∑ m ∈ S, ((weightLiouville m : ℝ) : ℂ) * E m‖ ≤
      ‖∑ m ∈ S, (((sqLe U * muLe U) m : ℝ) : ℂ) * E m‖
      + ‖∑ m ∈ S, (((sqR * muLe U) m : ℝ) : ℂ) * E m‖
      + ∑ s ∈ Icc 1 N, |sqLe U s| *
          ‖∑ t ∈ (Icc 1 N).filter (fun t => s * t ∈ S),
            ((((muLe U * muLe U) * zR) t : ℝ) : ℂ) * E (s * t)‖
      + ‖∑ a ∈ Icc 1 N, (((liouR - sqLe U * muLe U) a : ℝ) : ℂ) *
          ∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ S),
            (((muGt U * zR) b : ℝ) : ℂ) * E (a * b)‖ := by
  have hpt : ∀ m, ((weightLiouville m : ℝ) : ℂ) * E m =
      ((((sqLe U * muLe U) m : ℝ) : ℂ) * E m) + ((((sqR * muLe U) m : ℝ) : ℂ) * E m) -
        ((((sqLe U * ((muLe U * muLe U) * zR)) m : ℝ) : ℂ) * E m) +
        ((((liouR - sqLe U * muLe U) * (muGt U * zR)) m : ℝ) : ℂ) * E m := by
    intro m
    rw [weightLiouville_eq_identity U m]
    push_cast
    ring
  rw [sum_congr rfl fun m _ => hpt m, sum_add_distrib, sum_sub_distrib, sum_add_distrib,
    conv_sum_eq_bilinear (sqLe U) ((muLe U * muLe U) * zR) E S N hS,
    conv_sum_eq_bilinear (liouR - sqLe U * muLe U) (muGt U * zR) E S N hS]
  have hC := typeI_bound (fun a => sqLe U a)
    (fun b => ((muLe U * muLe U) * zR) b) E (Icc 1 N)
    (fun a => (Icc 1 N).filter (fun b => a * b ∈ S))
  have hD := bilinear_factor (fun a => (liouR - sqLe U * muLe U) a)
    (fun b => (muGt U * zR) b) E (Icc 1 N)
    (fun a => (Icc 1 N).filter (fun b => a * b ∈ S))
  try simp only at hC hD
  rw [hD]
  refine le_trans (norm_add_le _ _) (add_le_add ?_ le_rfl)
  refine le_trans (norm_sub_le _ _) (add_le_add ?_ hC)
  exact norm_add_le _ _

end

end SignedE

#print axioms SignedE.liou_identity
#print axioms SignedE.liou_triangle
#print axioms SignedE.abs_liouMinus_le
