import Mathlib
import DigitSums.H1A.VinogradovTypeI
import DigitSums.H1A.VinogradovAssembly
import DigitSums.H1A.VaughanEngine2
/-!
# Vinogradov's minor-arc bound for `Σ_{m≤N} Λ(m) e(mθ)`, fully explicit (Q9117 persist round,
RESIDUAL item 2(c))

`vinogradov_minor`: for `1 ≤ U`, `1 ≤ V`, `|θ − a₀/v| ≤ 1/v²`, `(a₀, v) = 1`, `v ≥ 2`,
`‖Σ_{1≤m≤N} Λ(m) e(mθ)‖ ≤ U log U + Σ_{j : 2^j ≤ V} 2 log N · I_j + Σ_{j : 2^j ≤ UV} log(UV) · I_j + II`,
where `I_j = 4v H_v` if `4·2^j ≤ v` and `(2^{j+1}/⌊v/2⌋ + 1)(2⌊N/2^j⌋ + 4v H_v)` otherwise
(`H_v = Σ_{k≤v} 1/(k+1)`), and `II` is the assembled Type II bound of `typeII_vinogradov`.
Vaughan's identity (`vaughan_triangle`), the Type I blocks (`VinogradovTypeII.lean`,
`VinogradovTypeI.lean`) and the Type II assembly (`VinogradovAssembly.lean`); no axioms beyond
`propext`, `Classical.choice`, `Quot.sound`.
-/

namespace H1AVinogradov

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler ComplexConjugate
  H1AVaughan H1ADivisor
open scoped BigOperators

noncomputable section

/-- Small primes `m ≤ U` (from `vaughan_engine`). -/
theorem small_primes_bound (U N : ℕ) (hU : 1 ≤ U) (E : ℕ → ℂ) (S : Finset ℕ)
    (hS : ∀ m ∈ S, 1 ≤ m ∧ m ≤ N) (M₀ : ℝ) (hM₀ : 0 ≤ M₀) (hE : ∀ m ∈ S, ‖E m‖ ≤ M₀) :
    ‖∑ m ∈ S, ((lamLe U m : ℝ) : ℂ) * E m‖ ≤ M₀ * U * Real.log U := by
    have hlogU : 0 ≤ Real.log U := Real.log_nonneg (by exact_mod_cast hU)
    calc ‖∑ m ∈ S, ((lamLe U m : ℝ) : ℂ) * E m‖
        ≤ ∑ m ∈ S, ‖((lamLe U m : ℝ) : ℂ) * E m‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ (range (U + 1)).filter (fun m => m ∈ S), M₀ * Real.log U := by
          rw [← sum_filter_add_sum_filter_not S (fun m => m ≤ U)]
          have hz : ∑ m ∈ S.filter (fun m => ¬ m ≤ U), ‖((lamLe U m : ℝ) : ℂ) * E m‖ = 0 :=
            sum_eq_zero fun m hm => by
              rw [lamLe_eq_zero (by have := (mem_filter.mp hm).2; omega)]; simp
          rw [hz, add_zero]
          have hset : S.filter (fun m => m ≤ U) = (range (U + 1)).filter (fun m => m ∈ S) := by
            ext m; simp only [mem_filter, mem_range]; constructor
            · rintro ⟨h1, h2⟩; exact ⟨by omega, h1⟩
            · rintro ⟨h1, h2⟩; exact ⟨h2, by omega⟩
          rw [hset]
          refine sum_le_sum fun m hm => ?_
          have hmS := (mem_filter.mp hm).2
          have hmU : m ≤ U := by have := (mem_filter.mp hm).1; rw [mem_range] at this; omega
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (lamLe_nonneg U m), mul_comm]
          refine mul_le_mul (hE m hmS) ?_ (lamLe_nonneg U m) hM₀
          calc lamLe U m ≤ ArithmeticFunction.vonMangoldt m := lamLe_le U m
            _ ≤ Real.log m := ArithmeticFunction.vonMangoldt_le_log
            _ ≤ Real.log U := by
                rcases Nat.eq_zero_or_pos m with h0 | hpos
                · rw [h0]; simp; exact hlogU
                · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hmU)
      _ ≤ ∑ _m ∈ Icc 1 U, M₀ * Real.log U := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro m hm
            have hmS := (mem_filter.mp hm).2
            have hmU := (mem_filter.mp hm).1; rw [mem_range] at hmU
            exact mem_Icc.mpr ⟨(hS m hmS).1, by omega⟩
          · intro _ _ _; exact mul_nonneg hM₀ hlogU
      _ = M₀ * U * Real.log U := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring

theorem sum_dyadic_gen {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∑ b ∈ Icc 1 N, f b = ∑ j ∈ range (Nat.log 2 N + 1), ∑ b ∈ blk N j, f b := by
  unfold blk
  refine (sum_fiberwise_of_maps_to (g := fun b => Nat.log 2 b) ?_ f).symm
  intro b hb
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp hb).2))

theorem col_filter_eq (N a : ℕ) (ha : 1 ≤ a) :
    (Icc 1 N).filter (fun b => a * b ∈ Icc 1 N) = Icc 1 (N / a) := by
  ext b
  simp only [mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨h1, _⟩, _, h3⟩
    exact ⟨h1, (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact h3)⟩
  · rintro ⟨h1, h2⟩
    have h3 : b * a ≤ N := (Nat.le_div_iff_mul_le (by omega)).mp h2
    exact ⟨⟨h1, le_trans h2 (Nat.div_le_self _ _)⟩,
      Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega)), by rw [mul_comm]; exact h3⟩

/-- Size of the `j`-th dyadic Type I block. -/
def blockI (N v j : ℕ) : ℝ :=
  if 4 * 2 ^ j ≤ v then 4 * v * ∑ k ∈ range (v + 1), 1 / ((k : ℝ) + 1)
  else ((((2 * 2 ^ j) / (v / 2) : ℕ) + 1 : ℝ) *
        (2 * (N / 2 ^ j : ℕ) + 4 * v * ∑ k ∈ range (v + 1), 1 / ((k : ℝ) + 1)))

/-- The assembled Type II bound of `typeII_vinogradov`. -/
def typeIIBound (N v : ℕ) : ℝ :=
  ∑ j ∈ range (Nat.log 2 N + 1),
    Real.sqrt (((N / 2 ^ j : ℕ) : ℝ) * Real.log ((N / 2 ^ j : ℕ) : ℝ) ^ 2 *
      (((2 * 2 ^ j : ℕ) : ℝ) * Hs (2 * 2 ^ j) ^ 3) *
      (((N / 2 ^ j : ℕ) : ℝ) + 2 * ((((2 * 2 ^ j) / (v / 2) : ℕ) + 1 : ℝ) *
        (2 * ((N / 2 ^ j : ℕ) : ℝ) + 4 * v * ∑ k ∈ range (v + 1), 1 / ((k : ℝ) + 1)))))

/-- Dyadic decomposition of a Type I sum whose coefficients vanish above `T`. -/
theorem typeI_dyadic (N T v : ℕ) (κ : ℕ → ℝ) (X : ℕ → ℝ) (W : ℝ)
    (hκ0 : ∀ a, T < a → κ a = 0)
    (hblk : ∀ j, 2 ^ j ≤ T → ∑ a ∈ blk N j, |κ a| * X a ≤ W * blockI N v j) :
    ∑ a ∈ Icc 1 N, |κ a| * X a ≤
      ∑ j ∈ range (Nat.log 2 N + 1), if 2 ^ j ≤ T then W * blockI N v j else 0 := by
  rw [sum_dyadic_gen N (fun a => |κ a| * X a)]
  refine sum_le_sum fun j _ => ?_
  split_ifs with h
  · exact hblk j h
  · refine le_of_eq (sum_eq_zero fun a ha => ?_)
    have := (mem_Ico.mp (blk_sub N j ha)).1
    rw [hκ0 a (by omega), abs_zero, zero_mul]

/-- **Vinogradov's minor-arc bound, explicit.** -/
theorem vinogradov_minor (N U V : ℕ) (hU : 1 ≤ U) (hV : 1 ≤ V) (θ : ℝ) (a₀ : ℤ) (v : ℕ)
    (hv : 2 ≤ v) (hcop : IsCoprime a₀ (v : ℤ)) (happ : |θ - a₀ / v| ≤ 1 / (v : ℝ) ^ 2) :
    ‖∑ m ∈ Icc 1 N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * eC ((m : ℝ) * θ)‖ ≤
      U * Real.log U
      + ∑ j ∈ range (Nat.log 2 N + 1),
          (if 2 ^ j ≤ V then 2 * Real.log N * blockI N v j else 0)
      + ∑ j ∈ range (Nat.log 2 N + 1),
          (if 2 ^ j ≤ U * V then Real.log ((U * V : ℕ) : ℝ) * blockI N v j else 0)
      + typeIIBound N v := by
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
  have hII := typeII_vinogradov N U V θ a₀ v hv hcop happ
  unfold typeIIBound
  linarith [htri, hA, hB, hC, hII]

end

end H1AVinogradov

#print axioms H1AVinogradov.vinogradov_minor
