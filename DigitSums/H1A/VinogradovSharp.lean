import Mathlib
import DigitSums.H1A.VinogradovMinor
/-!
# Sharp Type II range and the non-vacuous minor-arc bound (Q9117 persist round)

`typeII_vinogradov` (VinogradovAssembly.lean) sums the Type II block bound over every dyadic `j`.
That is a true bound, but it is vacuous: blocks with `b ≤ V` or `a ≤ U` cost about `N log^{5/2} N` each
(work/minor_rhs_eval.out). Here those blocks are shown to be zero, since `(μ_{>V} * 1)(b) = 0` for
`b ≤ V` and `Λ_{>U}(a) = 0` for `a ≤ U`. `vinogradov_minor_sharp` is `vinogradov_minor` with that sharp
Type II term.
-/

namespace H1AVinogradov

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler ComplexConjugate
  H1AVaughan H1ADivisor
open scoped BigOperators

noncomputable section

theorem lamGt_eq_zero {U a : ℕ} (h : a ≤ U) : lamGt U a = 0 := by
  show (if U < a then ArithmeticFunction.vonMangoldt a else 0) = 0
  rw [if_neg (by omega)]

theorem muGt_eq_zero {V d : ℕ} (h : d ≤ V) : muGt V d = 0 := by
  show (if V < d then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0) = 0
  rw [if_neg (by omega)]

theorem muGt_zeta_zero {V b : ℕ} (h : b ≤ V) :
    (muGt V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b = 0 := by
  rw [muGt_zeta_eq]
  exact sum_eq_zero fun d hd => muGt_eq_zero (le_trans (Nat.divisor_le hd) h)

/-- Type II bound restricted to the blocks where both coefficient sequences can be nonzero. -/
def typeIIBoundSharp (N U V v : ℕ) : ℝ :=
  ∑ j ∈ range (Nat.log 2 N + 1),
    if V + 1 < 2 * 2 ^ j ∧ U < N / 2 ^ j then
    Real.sqrt (((N / 2 ^ j : ℕ) : ℝ) * Real.log ((N / 2 ^ j : ℕ) : ℝ) ^ 2 *
      (((2 * 2 ^ j : ℕ) : ℝ) * Hs (2 * 2 ^ j) ^ 3) *
      (((N / 2 ^ j : ℕ) : ℝ) + 2 * ((((2 * 2 ^ j) / (v / 2) : ℕ) + 1 : ℝ) *
        (2 * ((N / 2 ^ j : ℕ) : ℝ) + 4 * v * ∑ k ∈ range (v + 1), 1 / ((k : ℝ) + 1)))))
    else 0

/-- **Assembled Type II minor-arc bound, sharp range.** -/
theorem typeII_vinogradov_sharp (N U V : ℕ) (θ : ℝ) (a₀ : ℤ) (v : ℕ) (hv : 2 ≤ v)
    (hcop : IsCoprime a₀ (v : ℤ)) (happ : |θ - a₀ / v| ≤ 1 / (v : ℝ) ^ 2) :
    ‖∑ a ∈ Icc 1 N, ((lamGt U a : ℝ) : ℂ) *
        ∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ Icc 1 N),
          (((muGt V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b : ℝ) : ℂ) *
            eC (((a * b : ℕ) : ℝ) * θ)‖ ≤ typeIIBoundSharp N U V v := by
  unfold typeIIBoundSharp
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
  split_ifs with hcond
  swap
  · have h0 : ∑ a ∈ Icc 1 K, α a * ∑ b ∈ blk N j, β b * cutPhase N θ (a * b) = 0 := by
      refine sum_eq_zero fun a ha => ?_
      rcases not_and_or.mp hcond with h1 | h2
      · refine mul_eq_zero_of_right _ (sum_eq_zero fun b hb => ?_)
        have := (mem_Ico.mp (blk_sub N j hb)).2
        simp only [β]; rw [muGt_zeta_zero (by omega)]; simp
      · refine mul_eq_zero_of_left ?_ _
        simp only [α]; rw [lamGt_eq_zero (by have := (mem_Icc.mp ha).2; omega)]; simp
    rw [h0, norm_zero]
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

/-- **Vinogradov's minor-arc bound, explicit, with the sharp Type II range.** -/
theorem vinogradov_minor_sharp (N U V : ℕ) (hU : 1 ≤ U) (hV : 1 ≤ V) (θ : ℝ) (a₀ : ℤ) (v : ℕ)
    (hv : 2 ≤ v) (hcop : IsCoprime a₀ (v : ℤ)) (happ : |θ - a₀ / v| ≤ 1 / (v : ℝ) ^ 2) :
    ‖∑ m ∈ Icc 1 N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * eC ((m : ℝ) * θ)‖ ≤
      U * Real.log U
      + ∑ j ∈ range (Nat.log 2 N + 1),
          (if 2 ^ j ≤ V then 2 * Real.log N * blockI N v j else 0)
      + ∑ j ∈ range (Nat.log 2 N + 1),
          (if 2 ^ j ≤ U * V then Real.log ((U * V : ℕ) : ℝ) * blockI N v j else 0)
      + typeIIBoundSharp N U V v := by
  have hS : ∀ m ∈ Icc 1 N, 1 ≤ m ∧ m ≤ N := fun m hm => mem_Icc.mp hm
  have htri := vaughan_triangle U V (fun m : ℕ => eC ((m : ℝ) * θ)) (Icc 1 N) N hS
  beta_reduce at htri
  have hA := small_primes_bound U N hU (fun m : ℕ => eC ((m : ℝ) * θ)) (Icc 1 N) hS 1 zero_le_one
    (fun m _ => le_of_eq (eC_norm _))
  beta_reduce at hA
  have heC : ∀ a b : ℕ, eC (((a * b : ℕ) : ℝ) * θ) = eC ((b : ℝ) * ((a : ℝ) * θ)) := by
    intro a b; congr 1; push_cast; ring
  -- Type I, `log b` weight
  have hB : ∑ a ∈ Icc 1 N, |muLe V a| *
        ‖∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ Icc 1 N),
          ((ArithmeticFunction.log b : ℝ) : ℂ) * eC (((a * b : ℕ) : ℝ) * θ)‖ ≤
      ∑ j ∈ range (Nat.log 2 N + 1), (if 2 ^ j ≤ V then 2 * Real.log N * blockI N v j else 0) := by
    refine typeI_dyadic N V v (fun a => muLe V a) (fun a => ‖∑ b ∈ (Icc 1 N).filter
        (fun b => a * b ∈ Icc 1 N), ((ArithmeticFunction.log b : ℝ) : ℂ) *
          eC (((a * b : ℕ) : ℝ) * θ)‖) (2 * Real.log N) (fun a h => muLe_eq_zero h) ?_
    intro j _
    beta_reduce
    have hcol : ∀ a ∈ blk N j, |muLe V a| * ‖∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ Icc 1 N),
          ((ArithmeticFunction.log b : ℝ) : ℂ) * eC (((a * b : ℕ) : ℝ) * θ)‖ =
        ‖((muLe V a : ℝ) : ℂ)‖ *
          ‖∑ b ∈ Icc 1 (N / a), ((Real.log b : ℝ) : ℂ) * eC ((b : ℝ) * ((a : ℝ) * θ))‖ := by
      intro a ha
      have ha1 : 1 ≤ a := le_trans Nat.one_le_two_pow (mem_Ico.mp (blk_sub N j ha)).1
      rw [col_filter_eq N a ha1, Complex.norm_real, Real.norm_eq_abs]
      refine congrArg (|muLe V a| * ·) (congrArg norm (sum_congr rfl fun b _ => ?_))
      rw [ArithmeticFunction.log_apply, heC]
    rw [sum_congr rfl hcol]
    have hc : ∀ a, ‖((muLe V a : ℝ) : ℂ)‖ ≤ 1 := fun a => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_muLe_le_one V a
    unfold blockI
    split_ifs with h4
    · have := typeI_log_small_block N (2 ^ j) (blk N j) (blk_sub N j) θ a₀ v hv h4 hcop happ
        (fun a => ((muLe V a : ℝ) : ℂ)) 1 hc
      rw [one_mul] at this; exact this
    · have := typeI_log_block N (2 ^ j) Nat.one_le_two_pow (blk N j) (blk_sub N j) θ a₀ v hv
        hcop happ (fun a => ((muLe V a : ℝ) : ℂ)) 1 hc
      rw [one_mul] at this; exact this
  -- Type I, weight 1
  have hlogUV : 0 ≤ Real.log ((U * V : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hC : ∑ a ∈ Icc 1 N, |(muLe V * lamLe U) a| *
        ‖∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ Icc 1 N),
          (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) b : ℝ) : ℂ) *
            eC (((a * b : ℕ) : ℝ) * θ)‖ ≤
      ∑ j ∈ range (Nat.log 2 N + 1),
        (if 2 ^ j ≤ U * V then Real.log ((U * V : ℕ) : ℝ) * blockI N v j else 0) := by
    refine typeI_dyadic N (U * V) v (fun a => (muLe V * lamLe U) a) (fun a => ‖∑ b ∈ (Icc 1 N).filter
        (fun b => a * b ∈ Icc 1 N), (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) b : ℝ) : ℂ) *
          eC (((a * b : ℕ) : ℝ) * θ)‖) (Real.log ((U * V : ℕ) : ℝ))
          (fun a h => muLe_lamLe_eq_zero h) ?_
    intro j _
    beta_reduce
    have hcol : ∀ a ∈ blk N j, |(muLe V * lamLe U) a| *
        ‖∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ Icc 1 N),
          (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) b : ℝ) : ℂ) *
            eC (((a * b : ℕ) : ℝ) * θ)‖ =
        ‖(((muLe V * lamLe U) a : ℝ) : ℂ)‖ *
          ‖∑ b ∈ Icc 1 (N / a), eC ((b : ℝ) * ((a : ℝ) * θ))‖ := by
      intro a ha
      have ha1 : 1 ≤ a := le_trans Nat.one_le_two_pow (mem_Ico.mp (blk_sub N j ha)).1
      rw [col_filter_eq N a ha1, Complex.norm_real, Real.norm_eq_abs]
      refine congrArg (|(muLe V * lamLe U) a| * ·) (congrArg norm (sum_congr rfl fun b hb => ?_))
      have hb1 := (mem_Icc.mp hb).1
      rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne (by omega), heC]
      push_cast; rw [one_mul]
    rw [sum_congr rfl hcol]
    have hc : ∀ a, ‖(((muLe V * lamLe U) a : ℝ) : ℂ)‖ ≤ Real.log ((U * V : ℕ) : ℝ) := fun a => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      by_cases h : a ≤ U * V
      · exact le_trans (abs_muLe_lamLe_le U V a) (log_nat_monotone h)
      · rw [muLe_lamLe_eq_zero (by omega), abs_zero]; exact hlogUV
    unfold blockI
    split_ifs with h4
    · exact typeI_small_block N (2 ^ j) (blk N j) (blk_sub N j) θ a₀ v hv h4 hcop happ
        (fun a => (((muLe V * lamLe U) a : ℝ) : ℂ)) _ hc
    · exact typeI_vinogradov_block N (2 ^ j) Nat.one_le_two_pow (blk N j) (blk_sub N j) θ a₀ v hv
        hcop happ (fun a => (((muLe V * lamLe U) a : ℝ) : ℂ)) _ hc
  -- Type II
  have hII := typeII_vinogradov_sharp N U V θ a₀ v hv hcop happ
  linarith [htri, hA, hB, hC, hII]

end

end H1AVinogradov

#print axioms H1AVinogradov.typeII_vinogradov_sharp
#print axioms H1AVinogradov.vinogradov_minor_sharp
