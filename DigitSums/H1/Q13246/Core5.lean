import Mathlib
import DigitSums.H1.Q13246.Euler
import DigitSums.H1.Q13246.LogSum
import DigitSums.H1.Q13246.Core1
import DigitSums.H1.Q13246.Core2
import DigitSums.H1.Q13246.Core3
import DigitSums.H1.Q13246.Core4

open Real MeasureTheory
noncomputable section
namespace DigitSums.H1.Q13246

/-- pair sum `P_j(u)` -/
def pairq (u : ℝ) (j : ℕ) : ℝ := qk u j + qk u (-((j : ℤ) + 1))

/-- `ℓ_j = log(π²(j+1/2)²)` -/
def ell (j : ℕ) : ℝ := Real.log (π ^ 2 * ((j : ℝ) + 1 / 2) ^ 2)

theorem pairq_half (j : ℕ) : pairq (1 / 2) j = 2 * (1 / (π ^ 2 * ((j : ℝ) + 1 / 2) ^ 2)) := by
  unfold pairq
  rw [qk_half, qk_half]
  push_cast
  have : (-((j : ℝ) + 1) + 1 / 2) ^ 2 = ((j : ℝ) + 1 / 2) ^ 2 := by ring
  rw [this]; ring

theorem ell_nonneg_sub (j : ℕ) : ell 0 ≤ ell j := by
  unfold ell
  have hpi := Real.pi_pos
  apply Real.log_le_log (by positivity)
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h : ((0 : ℕ) : ℝ) + 1 / 2 ≤ (j : ℝ) + 1 / 2 := by simp
  have : (((0 : ℕ) : ℝ) + 1 / 2) ^ 2 ≤ ((j : ℝ) + 1 / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h 2
  nlinarith [sq_nonneg π]

theorem hasSum_pairq (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) : HasSum (fun j : ℕ => pairq u j) 1 :=
  (qk_hasSum_one u hu0 hu1).nat_add_neg_add_one

/-- pairwise tangent inequality -/
theorem pair_tangent (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (j : ℕ) :
    Real.negMulLog (qk u j) + Real.negMulLog (qk u (-((j : ℤ) + 1))) ≤
      2 * Real.negMulLog (1 / (π ^ 2 * ((j : ℝ) + 1 / 2) ^ 2)) +
        (ell j - 1) * (pairq u j - pairq (1 / 2) j) := by
  have hpi := Real.pi_pos
  set r := 1 / (π ^ 2 * ((j : ℝ) + 1 / 2) ^ 2) with hr
  have hrpos : 0 < r := by rw [hr]; positivity
  have hlr : -Real.log r = ell j := by
    rw [hr, ell, one_div, Real.log_inv, neg_neg]
  have h1 := negMulLog_tangent (qk_nonneg u j) hrpos
  have h2 := negMulLog_tangent (qk_nonneg u (-((j : ℤ) + 1))) hrpos
  rw [hlr] at h1 h2
  rw [pairq_half]
  unfold pairq
  nlinarith [h1, h2]


theorem pairD_nonpos (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (j : ℕ) (hj : 1 ≤ j) :
    pairq u j - pairq (1 / 2) j ≤ 0 := by
  rw [pairq_half]; have := pair_le u hu0 hu1 j hj; unfold pairq; linarith

/-- pair entropy sum -/
def aU (u : ℝ) (j : ℕ) : ℝ := Real.negMulLog (qk u j) + Real.negMulLog (qk u (-((j : ℤ) + 1)))

/-- pair difference -/
def Dd (u : ℝ) (j : ℕ) : ℝ := pairq u j - pairq (1 / 2) j

theorem aU_half (j : ℕ) :
    aU (1 / 2) j = 2 * Real.negMulLog (1 / (π ^ 2 * ((j : ℝ) + 1 / 2) ^ 2)) := by
  unfold aU
  rw [qk_half, qk_half]; push_cast
  have : (-((j : ℝ) + 1) + 1 / 2) ^ 2 = ((j : ℝ) + 1 / 2) ^ 2 := by ring
  rw [this]; ring

theorem aU_le (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (j : ℕ) :
    aU u j ≤ aU (1 / 2) j + (ell 0 - 1) * Dd u j := by
  have h1 := pair_tangent u hu0 hu1 j
  rw [aU_half]
  have h3 : (ell j - 1) * Dd u j ≤ (ell 0 - 1) * Dd u j := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact le_refl _
    · have hD0 : Dd u j ≤ 0 := pairD_nonpos u hu0 hu1 j hj
      have := ell_nonneg_sub j
      nlinarith
  have h4 : aU u j ≤ 2 * Real.negMulLog (1 / (π ^ 2 * ((j : ℝ) + 1 / 2) ^ 2)) +
      (ell j - 1) * Dd u j := h1
  linarith

/-- the cross-entropy / majorization-lite step: entropy at `u` is at most entropy at `1/2` -/
theorem cross_entropy_le (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    ∑' k : ℤ, Real.negMulLog (qk u k) ≤ ∑' k : ℤ, Real.negMulLog (qk (1 / 2) k) := by
  have hs_u := summable_negMulLog_qk u hu0 hu1
  have hs_h := summable_negMulLog_qk (1 / 2) (by norm_num) (by norm_num)
  have hu : HasSum (aU u) (∑' k : ℤ, Real.negMulLog (qk u k)) := hs_u.hasSum.nat_add_neg_add_one
  have hh : HasSum (aU (1 / 2)) (∑' k : ℤ, Real.negMulLog (qk (1 / 2) k)) :=
    hs_h.hasSum.nat_add_neg_add_one
  have hP1 := hasSum_pairq u hu0 hu1
  have hP2 := hasSum_pairq (1 / 2) (by norm_num) (by norm_num)
  have hDsum : HasSum (Dd u) 0 := by
    have := hP1.sub hP2
    have e : (1 : ℝ) - 1 = 0 := by norm_num
    rw [e] at this
    exact this
  have hf := hu.tendsto_sum_nat
  have hg := hh.tendsto_sum_nat.add (hDsum.tendsto_sum_nat.const_mul (ell 0 - 1))
  have hmain : ∀ N, ∑ j ∈ Finset.range N, aU u j ≤
      ∑ j ∈ Finset.range N, aU (1 / 2) j + (ell 0 - 1) * ∑ j ∈ Finset.range N, Dd u j := by
    intro N
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => aU_le u hu0 hu1 j
  have := le_of_tendsto_of_tendsto' hf hg hmain
  simpa using this

end DigitSums.H1.Q13246
end
