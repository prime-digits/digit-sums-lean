import Mathlib
import DigitSums.H1A.LetterRedMinorB
import DigitSums.H1A.VinogradovSharp
/-!
# Assembled Type II bound on a short-interval progression
-/

namespace LetterRed

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler ComplexConjugate
  H1AVaughan H1ADivisor
open scoped BigOperators

noncomputable section

/-- The bracket of `typeII_block` for the block `B`. -/
def bracketII (N Y q B v : ℕ) : ℝ :=
  ((Y : ℝ) / (B * q) + 3) + 2 * ((((⌊8 * B * (Y : ℝ) / (N * q)⌋₊) / (v / 2) : ℕ) : ℝ) + 1) *
    (2 * ((Y : ℝ) / (B * q) + 3) + 4 * v * Hv v)

theorem typeII_total {N X Y q x R : ℕ} (hN1 : 1 ≤ N) (hX : 1 ≤ X) (hNX : N ≤ 4 * X)
    (hXY : X + Y ≤ N) (hq : 1 ≤ q) (hx : Nat.Coprime x q) (θ : ℝ) (a₀ : ℤ) (v : ℕ) (hv : 2 ≤ v)
    (hcop : IsCoprime a₀ (v : ℤ)) (happ : |(q : ℝ) ^ 2 * θ - a₀ / v| ≤ 1 / (v : ℝ) ^ 2) :
    ‖∑ a ∈ Icc 1 N, ((lamGt R a : ℝ) : ℂ) *
        ∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ apS X Y q x),
          (((muGt R * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b : ℝ) : ℂ) *
            eC (θ * ((a * b : ℕ) : ℝ))‖ ≤
      ∑ j ∈ range (Nat.log 2 N + 1),
        (if R < 2 * 2 ^ j ∧ R < N / 2 ^ j then
          Real.sqrt (((N / 2 ^ j : ℕ) : ℝ) * Real.log ((N / 2 ^ j : ℕ) : ℝ) ^ 2 *
            (((2 * 2 ^ j : ℕ) : ℝ) * Hs (2 * 2 ^ j) ^ 3) * bracketII N Y q (2 ^ j) v)
        else 0) := by
  set α : ℕ → ℂ := fun a => ((lamGt R a : ℝ) : ℂ)
  set β : ℕ → ℂ := fun b =>
    (((muGt R * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b : ℝ) : ℂ)
  have hinner : ∀ a ∈ Icc 1 N,
      ∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ apS X Y q x), β b * eC (θ * ((a * b : ℕ) : ℝ)) =
        ∑ b ∈ Icc 1 N, β b * Fs X Y q x θ (a * b) := by
    intro a _
    rw [sum_filter]
    refine sum_congr rfl fun b _ => ?_
    unfold Fs; split_ifs <;> simp
  rw [sum_congr rfl fun a ha => by rw [hinner a ha]]
  have hsplit : ∑ a ∈ Icc 1 N, α a * ∑ b ∈ Icc 1 N, β b * Fs X Y q x θ (a * b) =
      ∑ j ∈ range (Nat.log 2 N + 1), ∑ a ∈ Icc 1 N, α a *
        ∑ b ∈ H1AVinogradov.blk N j, β b * Fs X Y q x θ (a * b) := by
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [H1AVinogradov.sum_dyadic N (fun b => β b * Fs X Y q x θ (a * b)), mul_sum]
  rw [hsplit]
  refine le_trans (norm_sum_le _ _) (sum_le_sum fun j _ => ?_)
  set K := N / 2 ^ j
  set B := 2 ^ j
  have hB1 : 1 ≤ B := Nat.one_le_two_pow
  have hrestrict : ∑ a ∈ Icc 1 N, α a * ∑ b ∈ H1AVinogradov.blk N j, β b * Fs X Y q x θ (a * b) =
      ∑ a ∈ Icc 1 K, α a * ∑ b ∈ H1AVinogradov.blk N j, β b * Fs X Y q x θ (a * b) := by
    symm
    apply sum_subset
    · intro a ha; exact mem_Icc.mpr ⟨(mem_Icc.mp ha).1, le_trans (mem_Icc.mp ha).2 (Nat.div_le_self _ _)⟩
    · intro a haN haK
      have haK' : K < a := by
        by_contra h; push Not at h
        exact haK (mem_Icc.mpr ⟨(mem_Icc.mp haN).1, h⟩)
      refine mul_eq_zero_of_right _ (sum_eq_zero fun b hb => ?_)
      have hbB := (mem_Ico.mp (H1AVinogradov.blk_sub N j hb)).1
      unfold Fs
      rw [if_neg, mul_zero]
      intro hm
      have hm' := (mem_Ico.1 (mem_filter.1 hm).1).2
      have h2 : N < a * B := (Nat.div_lt_iff_lt_mul (by positivity)).mp haK'
      have : a * B ≤ a * b := Nat.mul_le_mul_left _ hbB
      omega
  rw [hrestrict]
  split_ifs with hcond
  swap
  · -- a vanishing block
    rw [not_and_or] at hcond
    rcases hcond with h | h
    · push Not at h
      rw [sum_eq_zero, norm_zero]
      intro a _
      refine mul_eq_zero_of_right _ (sum_eq_zero fun b hb => ?_)
      have hbB := (mem_Ico.mp (H1AVinogradov.blk_sub N j hb)).2
      simp only [β, H1AVinogradov.muGt_zeta_zero (show b ≤ R by omega)]; simp
    · push Not at h
      rw [sum_eq_zero, norm_zero]
      intro a ha
      have := (mem_Icc.1 ha).2
      simp only [α, H1AVinogradov.lamGt_eq_zero (show a ≤ R by omega)]; simp
  have hblock := typeII_block hN1 hX hNX hq hx hB1 (H1AVinogradov.blk N j)
    (H1AVinogradov.blk_sub N j) θ a₀ v hv hcop happ α β (K := K) (X := X) (Y := Y) (x := x)
  have hα : ∑ a ∈ Icc 1 K, ‖α a‖ ^ 2 ≤ (K : ℝ) * Real.log K ^ 2 := lamGt_sq_sum_le R K
  have hβpt : ∀ b, ‖β b‖ ^ 2 ≤ (b.divisors.card : ℝ) ^ 2 := by
    intro b
    simp only [β]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h := H1AVinogradov.abs_muGt_zeta_le R b
    have h0 := abs_nonneg ((muGt R * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b)
    nlinarith [sq_abs ((muGt R * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b)]
  have hβ : ∑ b ∈ H1AVinogradov.blk N j, ‖β b‖ ^ 2 ≤ ((2 * B : ℕ) : ℝ) * Hs (2 * B) ^ 3 := by
    calc ∑ b ∈ H1AVinogradov.blk N j, ‖β b‖ ^ 2
        ≤ ∑ b ∈ H1AVinogradov.blk N j, (b.divisors.card : ℝ) ^ 2 := sum_le_sum fun b _ => hβpt b
      _ ≤ ∑ b ∈ Icc 1 (2 * B), (b.divisors.card : ℝ) ^ 2 := by
          apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
          intro b hb
          have := mem_Ico.mp (H1AVinogradov.blk_sub N j hb)
          have h1 := (mem_Icc.mp (mem_filter.mp hb).1).1
          exact mem_Icc.mpr ⟨h1, by omega⟩
      _ ≤ _ := divisor_sq_sum _
  have hbr : 0 ≤ bracketII N Y q B v := by unfold bracketII Hv; positivity
  rw [← Real.sqrt_sq (norm_nonneg _)]
  apply Real.sqrt_le_sqrt
  refine le_trans hblock ?_
  unfold bracketII at hbr ⊢
  apply mul_le_mul_of_nonneg_right _ hbr
  exact mul_le_mul hα hβ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

end

end LetterRed
