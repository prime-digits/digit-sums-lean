import Mathlib
import DigitSums.H1A.VinogradovTypeII
import DigitSums.H1A.DivisorMoment
/-!
# Assembled Type II minor-arc bound for `Σ Λ(m) e(mθ)` (Q9117 persist round, RESIDUAL item 2)

`typeII_vinogradov`: the Type II term of Vaughan's identity (`vaughan_triangle`) for the linear
phase `e(mθ)`, `1 ≤ m ≤ N`, is bounded by a sum over dyadic blocks `b ∈ [2^j, 2^{j+1})` of
`√( K_j log²K_j · 2^{j+1} H(2^{j+1})³ · (K_j + 2(2^{j+1}/⌊v/2⌋ + 1)(2K_j + 4v H_v)) )`,
with `K_j = ⌊N/2^j⌋`, for `|θ − a₀/v| ≤ 1/v²`, `(a₀, v) = 1`, `v ≥ 2`.
-/

namespace H1AVinogradov

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler ComplexConjugate
  H1AVaughan H1ADivisor
open scoped BigOperators

noncomputable section

theorem muGt_zeta_eq (V b : ℕ) :
    (muGt V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b = ∑ d ∈ b.divisors, muGt V d :=
  ArithmeticFunction.coe_mul_zeta_apply

theorem abs_muGt_zeta_le (V b : ℕ) :
    |(muGt V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b| ≤ (b.divisors.card : ℝ) := by
  rw [muGt_zeta_eq]
  calc |∑ d ∈ b.divisors, muGt V d| ≤ ∑ d ∈ b.divisors, |muGt V d| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ b.divisors, (1 : ℝ) := sum_le_sum fun d _ => by
        show |(if V < d then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0)| ≤ 1
        split_ifs
        · exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        · simp
    _ = b.divisors.card := by simp

/-- Dyadic block of `[1, N]`. -/
def blk (N j : ℕ) : Finset ℕ := (Icc 1 N).filter (fun b => Nat.log 2 b = j)

theorem blk_sub (N j : ℕ) : blk N j ⊆ Ico (2 ^ j) (2 * 2 ^ j) := by
  intro b hb
  obtain ⟨hbI, hlog⟩ := mem_filter.mp hb
  have hb0 : b ≠ 0 := by have := (mem_Icc.mp hbI).1; omega
  refine mem_Ico.mpr ⟨?_, ?_⟩
  · rw [← hlog]; exact Nat.pow_log_le_self 2 hb0
  · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) b
    rw [hlog, pow_succ] at this; linarith

theorem sum_dyadic (N : ℕ) (f : ℕ → ℂ) :
    ∑ b ∈ Icc 1 N, f b = ∑ j ∈ range (Nat.log 2 N + 1), ∑ b ∈ blk N j, f b := by
  unfold blk
  refine (sum_fiberwise_of_maps_to (g := fun b => Nat.log 2 b) ?_ f).symm
  intro b hb
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp hb).2))

/-- **Assembled Type II minor-arc bound.** -/
theorem typeII_vinogradov (N U V : ℕ) (θ : ℝ) (a₀ : ℤ) (v : ℕ) (hv : 2 ≤ v)
    (hcop : IsCoprime a₀ (v : ℤ)) (happ : |θ - a₀ / v| ≤ 1 / (v : ℝ) ^ 2) :
    ‖∑ a ∈ Icc 1 N, ((lamGt U a : ℝ) : ℂ) *
        ∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ Icc 1 N),
          (((muGt V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b : ℝ) : ℂ) *
            eC (((a * b : ℕ) : ℝ) * θ)‖ ≤
      ∑ j ∈ range (Nat.log 2 N + 1),
        Real.sqrt (((N / 2 ^ j : ℕ) : ℝ) * Real.log ((N / 2 ^ j : ℕ) : ℝ) ^ 2 *
          (((2 * 2 ^ j : ℕ) : ℝ) * Hs (2 * 2 ^ j) ^ 3) *
          (((N / 2 ^ j : ℕ) : ℝ) + 2 * ((((2 * 2 ^ j) / (v / 2) : ℕ) + 1 : ℝ) *
            (2 * ((N / 2 ^ j : ℕ) : ℝ) + 4 * v * ∑ k ∈ range (v + 1), 1 / ((k : ℝ) + 1))))) := by
  set α : ℕ → ℂ := fun a => ((lamGt U a : ℝ) : ℂ)
  set β : ℕ → ℂ := fun b =>
    (((muGt V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b : ℝ) : ℂ)
  -- (i) filter → cutPhase
  have hinner : ∀ a ∈ Icc 1 N,
      ∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ Icc 1 N), β b * eC (((a * b : ℕ) : ℝ) * θ) =
        ∑ b ∈ Icc 1 N, β b * cutPhase N θ (a * b) := by
    intro a ha
    rw [sum_filter]
    refine sum_congr rfl fun b hb => ?_
    have h1 := (mem_Icc.mp ha).1; have h2 := (mem_Icc.mp hb).1
    unfold cutPhase
    by_cases hab : a * b ≤ N
    · rw [if_pos (mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), hab⟩), if_pos hab]
    · rw [if_neg (fun h => hab (mem_Icc.mp h).2), if_neg hab, mul_zero]
  rw [sum_congr rfl fun a ha => by rw [hinner a ha]]
  -- (ii)+(iii) dyadic split and swap
  have hsplit : ∑ a ∈ Icc 1 N, α a * ∑ b ∈ Icc 1 N, β b * cutPhase N θ (a * b) =
      ∑ j ∈ range (Nat.log 2 N + 1), ∑ a ∈ Icc 1 N, α a * ∑ b ∈ blk N j, β b * cutPhase N θ (a * b) := by
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_dyadic N (fun b => β b * cutPhase N θ (a * b)), mul_sum]
  rw [hsplit]
  refine le_trans (norm_sum_le _ _) (sum_le_sum fun j _ => ?_)
  set K := N / 2 ^ j
  -- (v) restrict a ≤ K
  have hrestrict : ∑ a ∈ Icc 1 N, α a * ∑ b ∈ blk N j, β b * cutPhase N θ (a * b) =
      ∑ a ∈ Icc 1 K, α a * ∑ b ∈ blk N j, β b * cutPhase N θ (a * b) := by
    symm
    apply sum_subset
    · intro a ha; exact mem_Icc.mpr ⟨(mem_Icc.mp ha).1, le_trans (mem_Icc.mp ha).2 (Nat.div_le_self _ _)⟩
    · intro a _ haK
      have haK' : K < a := by
        by_contra h; push_neg at h
        exact haK (mem_Icc.mpr ⟨by have := (mem_Icc.mp ‹a ∈ Icc 1 N›).1; omega, h⟩)
      refine mul_eq_zero_of_right _ (sum_eq_zero fun b hb => ?_)
      have hbB := (mem_Ico.mp (blk_sub N j hb)).1
      unfold cutPhase
      rw [if_neg, mul_zero]
      intro hle
      have h2 : N < a * 2 ^ j := by
        have := (Nat.div_lt_iff_lt_mul (by positivity)).mp haK'; linarith
      have : a * 2 ^ j ≤ a * b := Nat.mul_le_mul_left _ hbB
      omega
  rw [hrestrict]
  -- (vi) block bound
  have hblock := typeII_vinogradov_block N K (2 ^ j) (blk N j) (blk_sub N j) θ a₀ v hv hcop happ α β
  -- (vii) α second moment
  have hα : ∑ a ∈ Icc 1 K, ‖α a‖ ^ 2 ≤ (K : ℝ) * Real.log K ^ 2 := lamGt_sq_sum_le U K
  -- (viii) β second moment
  have hβpt : ∀ b, ‖β b‖ ^ 2 ≤ (b.divisors.card : ℝ) ^ 2 := by
    intro b
    simp only [β]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h := abs_muGt_zeta_le V b
    have h0 := abs_nonneg ((muGt V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b)
    nlinarith [sq_abs ((muGt V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b)]
  have hβ : ∑ b ∈ blk N j, ‖β b‖ ^ 2 ≤ ((2 * 2 ^ j : ℕ) : ℝ) * Hs (2 * 2 ^ j) ^ 3 := by
    calc ∑ b ∈ blk N j, ‖β b‖ ^ 2 ≤ ∑ b ∈ blk N j, (b.divisors.card : ℝ) ^ 2 :=
          sum_le_sum fun b _ => hβpt b
      _ ≤ ∑ b ∈ Icc 1 (2 * 2 ^ j), (b.divisors.card : ℝ) ^ 2 := by
          apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
          intro b hb
          have := mem_Ico.mp (blk_sub N j hb)
          have h1 := (mem_Icc.mp (mem_filter.mp hb).1).1
          exact mem_Icc.mpr ⟨h1, by omega⟩
      _ ≤ _ := divisor_sq_sum _
  have hH : 0 ≤ ∑ k ∈ range (v + 1), 1 / ((k : ℝ) + 1) := sum_nonneg fun _ _ => by positivity
  have hrest_nn : 0 ≤ ((K : ℝ) + 2 * ((((2 * 2 ^ j) / (v / 2) : ℕ) + 1 : ℝ) *
      (2 * (K : ℝ) + 4 * v * ∑ k ∈ range (v + 1), 1 / ((k : ℝ) + 1)))) :=
    add_nonneg (Nat.cast_nonneg _) (mul_nonneg zero_le_two (mul_nonneg (by positivity)
      (add_nonneg (by positivity) (mul_nonneg (by positivity) hH))))
  have hAB_nn : 0 ≤ (K : ℝ) * Real.log K ^ 2 * (((2 * 2 ^ j : ℕ) : ℝ) * Hs (2 * 2 ^ j) ^ 3) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Hs_nonneg _) 3))
  rw [Real.le_sqrt (norm_nonneg _) (mul_nonneg hAB_nn hrest_nn)]
  refine le_trans hblock ?_
  apply mul_le_mul _ (le_of_eq (by push_cast; ring)) hrest_nn hAB_nn
  exact mul_le_mul hα hβ (sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

end

end H1AVinogradov

#print axioms H1AVinogradov.typeII_vinogradov
