import Mathlib
import DigitSums.H1A.ColumnFinalTypeII
import DigitSums.H1A.VaughanEngine2

/-!
# Vaughan assembly for one instance (`ColumnFinalVaughan`, step G9d)

`vaughan_triangle` with `U = 2^{uE}`, `V = 2^{vE}`: the small-`m` term is trivial, the two Type I
terms are `typeI_total` (weights `log` and `1`), the Type II term is `typeII_total`.
-/

namespace ColumnCS

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler H1ADivisor H1AVaughan
open scoped BigOperators ComplexConjugate

noncomputable section

lemma abs_muGt_zeta_le' (V b : ℕ) :
    |(muGt V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b| ≤ (b.divisors.card : ℝ) := by
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  calc |∑ d ∈ b.divisors, muGt V d| ≤ ∑ d ∈ b.divisors, |muGt V d| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ b.divisors, (1 : ℝ) := sum_le_sum fun d _ => by
        show |(if V < d then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0)| ≤ 1
        split_ifs
        · exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        · simp
    _ = b.divisors.card := by simp

lemma muGt_zeta_zero' {V b : ℕ} (h : b ≤ V) :
    (muGt V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b = 0 := by
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  refine sum_eq_zero fun d hd => ?_
  show (if V < d then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0) = 0
  rw [if_neg (by have := Nat.divisor_le hd; omega)]

lemma log_le_n {n a : ℕ} (ha : a ≤ 2 ^ n) : Real.log a ≤ n := by
  rcases Nat.eq_zero_or_pos a with h | h
  · subst h; simp
  have h1 : Real.log a ≤ Real.log ((2 : ℝ) ^ n) :=
    Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast ha)
  rw [Real.log_pow] at h1
  have := Real.log_two_lt_d9
  have : (0 : ℝ) ≤ n := by positivity
  nlinarith

lemma col_even_empty (n L U a : ℕ) (ha : a % 2 = 0) : col n L U a = ∅ :=
  typeI_column_even n L U a ha

namespace ColSetting

variable (Q : ColSetting)

lemma n_pos : 1 ≤ Q.P.n := by have := Q.hl1; have := Q.hln; omega

/-- **Vaughan assembly.** -/
theorem vaughan_bound (L U : ℕ) (hL : 1 ≤ L) (uE vE : ℕ)
    (hu : (Q.P.E + 1) * Q.P.Wmax + Q.P.F ≤ uE)
    (hv : 3 * Q.P.l + Q.Lam0 + Q.P.W₀ + Q.P.l + 1 ≤ vE)
    (hI : uE + vE + 3 * Q.P.l + Q.Lam0 + Q.P.W₀ + Q.P.l ≤ Q.P.n) :
    ‖∑ m ∈ oddSet Q.P.n L U, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Q.E m‖ ≤
      2 ^ uE * Q.P.n * Q.M0 +
      2 * (((Q.P.n : ℝ) + 1) * (Q.P.n * Q.P.n * 2 ^ Q.P.n * (2 * (Q.M * Q.Bp) + Q.Brest * Q.M0))) +
      ((Q.P.n : ℝ) + 1) * (((Q.P.n : ℝ) + 2) ^ 3 * 2 ^ Q.P.n *
        (Q.M * Real.sqrt (2 * Q.Bp) + Q.M0 * Real.sqrt Q.Trest)) := by
  have hn1 := Q.n_pos
  have hM0 := Q.hM0
  have hS : ∀ m ∈ oddSet Q.P.n L U, 1 ≤ m ∧ m ≤ 2 ^ Q.P.n := by
    intro m hm
    simp only [oddSet, mem_filter, mem_range] at hm
    exact ⟨by omega, hm.1.le⟩
  have hV := vaughan_triangle (2 ^ uE) (2 ^ vE) Q.E (oddSet Q.P.n L U) (2 ^ Q.P.n) hS
  refine hV.trans ?_
  -- shared facts
  have hAmax : 2 ^ (uE + vE) ≤ 2 ^ Q.P.n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsmallI : ∀ i, 2 ^ i ≤ 2 ^ (uE + vE) → i + 3 * Q.P.l + Q.Lam0 + Q.P.W₀ ≤ Q.P.n := by
    intro i hi
    have := (Nat.pow_le_pow_iff_right (by norm_num)).1 hi
    omega
  have hal : ∀ a, a ≤ 2 ^ (uE + vE) → a * 2 ^ Q.P.l ≤ 2 ^ Q.P.n := by
    intro a ha
    calc a * 2 ^ Q.P.l ≤ 2 ^ (uE + vE) * 2 ^ Q.P.l := Nat.mul_le_mul_right _ ha
      _ = 2 ^ (uE + vE + Q.P.l) := (pow_add 2 (uE + vE) Q.P.l).symm
      _ ≤ 2 ^ Q.P.n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hnR : (1 : ℝ) ≤ Q.P.n := by exact_mod_cast hn1
  set X : ℝ := ((Q.P.n : ℝ) + 1) * (Q.P.n * Q.P.n * 2 ^ Q.P.n * (2 * (Q.M * Q.Bp) + Q.Brest * Q.M0))
  set Y : ℝ := ((Q.P.n : ℝ) + 1) * (((Q.P.n : ℝ) + 2) ^ 3 * 2 ^ Q.P.n *
        (Q.M * Real.sqrt (2 * Q.Bp) + Q.M0 * Real.sqrt Q.Trest))
  refine le_of_le_of_eq (add_le_add (add_le_add (add_le_add
    (?_ : _ ≤ 2 ^ uE * (Q.P.n : ℝ) * Q.M0) (?_ : _ ≤ X)) (?_ : _ ≤ X)) (?_ : _ ≤ Y)) (by ring)
  · -- small `m`
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ m ∈ oddSet Q.P.n L U, ‖((lamLe (2 ^ uE) m : ℝ) : ℂ) * Q.E m‖ ≤
        if m ≤ 2 ^ uE then (Q.P.n : ℝ) * Q.M0 else 0 := by
      intro m hm
      have hm' := hm
      simp only [oddSet, mem_filter, mem_range] at hm'
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      show |(if m ≤ 2 ^ uE then ArithmeticFunction.vonMangoldt m else 0)| * ‖Q.E m‖ ≤ _
      split_ifs
      · rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_mul (vonMangoldt_le_nat_of_lt_two_pow hn1 hm'.1)
          (Q.hE m (mem_range.2 hm'.1) hm'.2.2.2) (norm_nonneg _) (by positivity)
      · simp
    refine (sum_le_sum hpt).trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hc : (((oddSet Q.P.n L U).filter (fun m => m ≤ 2 ^ uE)).card : ℝ) ≤ 2 ^ uE := by
      have : (oddSet Q.P.n L U).filter (fun m => m ≤ 2 ^ uE) ⊆ Icc 1 (2 ^ uE) := by
        intro m hm
        obtain ⟨hm1, hm2⟩ := mem_filter.1 hm
        exact mem_Icc.2 ⟨(hS m hm1).1, hm2⟩
      have := card_le_card this
      rw [Nat.card_Icc, Nat.add_sub_cancel] at this
      exact_mod_cast this
    have := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ Q.P.n * Q.M0)
    linarith
  · -- Type I, weight `log`
    have h := Q.typeI_total (2 ^ (uE + vE)) hAmax hsmallI (fun a => muLe (2 ^ vE) a)
      (fun a => by
        show |(if a ≤ 2 ^ vE then ((ArithmeticFunction.moebius a : ℤ) : ℝ) else 0)| ≤ _
        split_ifs
        · exact le_trans (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one) hnR
        · simp)
      (fun a ha => by
        show (if a ≤ 2 ^ vE then ((ArithmeticFunction.moebius a : ℤ) : ℝ) else 0) = 0
        rw [if_neg]
        have : 2 ^ vE ≤ 2 ^ (uE + vE) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega)
      (fun a => ‖∑ b ∈ col Q.P.n L U a, ((ArithmeticFunction.log b : ℝ) : ℂ) * Q.E (a * b)‖)
      (fun _ => norm_nonneg _)
      (fun a ha => by simp [col_even_empty _ _ _ _ ha])
      (fun i a _ ho haA hg => Q.row_log i a ho (hal a haA) hg L U)
      (fun a ha1 _ => Q.row_trivial a (by omega) L U (fun b => ArithmeticFunction.log b)
        (fun b hb => by
          rw [ArithmeticFunction.log_apply, abs_of_nonneg (Real.log_natCast_nonneg b)]
          exact log_le_n (col_mem _ _ _ _ hb).2.1))
    exact h
  · -- Type I, weight `1`
    have h := Q.typeI_total (2 ^ (uE + vE)) hAmax hsmallI (fun a => (muLe (2 ^ vE) * lamLe (2 ^ uE)) a)
      (fun a => by
        by_cases ha : a ≤ 2 ^ (uE + vE)
        · exact (abs_muLe_lamLe_le _ _ a).trans (log_le_n (ha.trans hAmax))
        · push Not at ha
          rw [muLe_lamLe_eq_zero (by rw [← pow_add]; exact ha)]; simp)
      (fun a ha => muLe_lamLe_eq_zero (by rw [← pow_add]; exact ha))
      (fun a => ‖∑ b ∈ col Q.P.n L U a,
        (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) b : ℝ) : ℂ) * Q.E (a * b)‖)
      (fun _ => norm_nonneg _)
      (fun a ha => by simp [col_even_empty _ _ _ _ ha])
      (fun i a _ ho haA hg => Q.row_one i a ho (hal a haA) hg L U)
      (fun a ha1 _ => Q.row_trivial a (by omega) L U
        (fun b => (ArithmeticFunction.zeta : ArithmeticFunction ℝ) b)
        (fun b hb => by
          rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
          split_ifs <;> simp [hnR]))
    exact h
  · -- Type II
    have e : ∑ a ∈ Icc 1 (2 ^ Q.P.n), ((lamGt (2 ^ uE) a : ℝ) : ℂ) *
        ∑ b ∈ (Icc 1 (2 ^ Q.P.n)).filter (fun b => a * b ∈ oddSet Q.P.n L U),
          (((muGt (2 ^ vE) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b : ℝ) : ℂ) *
            Q.E (a * b) =
        ∑ a ∈ Icc 1 (2 ^ Q.P.n),
          (((if a ≤ 2 ^ Q.P.n then lamGt (2 ^ uE) a else 0 : ℝ)) : ℂ) *
          ∑ b ∈ col Q.P.n L U a,
            (((muGt (2 ^ vE) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b : ℝ) : ℂ) *
              Q.E (a * b) := by
      refine sum_congr rfl fun a ha => ?_
      rw [if_pos (mem_Icc.1 ha).2]; rfl
    rw [e]
    exact Q.typeII_total L U uE vE _ _
      (fun a => by
        split_ifs with ha
        · show |(if 2 ^ uE < a then ArithmeticFunction.vonMangoldt a else 0)| ≤ _
          split_ifs
          · rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact ArithmeticFunction.vonMangoldt_le_log.trans (log_le_n ha)
          · simp
        · simp)
      (fun a ha => by
        split_ifs
        · show (if 2 ^ uE < a then ArithmeticFunction.vonMangoldt a else 0) = 0
          rw [if_neg (by omega)]
        · rfl)
      (fun b => abs_muGt_zeta_le' _ b) (fun b hb => muGt_zeta_zero' hb) hu hv

end ColSetting

end

end ColumnCS
