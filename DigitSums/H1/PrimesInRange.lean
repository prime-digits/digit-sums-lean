import Mathlib
import DigitSums.H1.Defs

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace PrimesInRangeAux

lemma theta_diff_le (L : ℝ) (hL : 1 ≤ L) :
    Chebyshev.theta (4 * L) - Chebyshev.theta L ≤
      (((Finset.Ioc ⌊L⌋₊ ⌊4 * L⌋₊).filter (fun p : ℕ => p.Prime)).card : ℝ) * Real.log (4 * L) := by
  have hab : ⌊L⌋₊ ≤ ⌊4 * L⌋₊ := Nat.floor_le_floor (by linarith)
  have h1 : Chebyshev.theta (4 * L) =
      ∑ p ∈ Ioc 0 ⌊L⌋₊ with p.Prime, Real.log p +
      ∑ p ∈ Ioc ⌊L⌋₊ ⌊4 * L⌋₊ with p.Prime, Real.log p := by
    unfold Chebyshev.theta
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hab]
  have h2 : Chebyshev.theta L = ∑ p ∈ Ioc 0 ⌊L⌋₊ with p.Prime, Real.log p := rfl
  rw [h1, h2, add_sub_cancel_left]
  have := Finset.sum_le_card_nsmul
    ((Finset.Ioc ⌊L⌋₊ ⌊4 * L⌋₊).filter (fun p : ℕ => p.Prime)) (fun p : ℕ => Real.log p)
    (Real.log (4 * L)) (by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
      have hp0 : (0:ℝ) < p := by exact_mod_cast hp.2.pos
      have hple : (p : ℝ) ≤ 4 * L := (Nat.le_floor_iff (by linarith)).1 hp.1.2
      exact Real.log_le_log hp0 hple)
  rw [nsmul_eq_mul] at this
  exact this

end PrimesInRangeAux

theorem primes_in_range : ∃ c L0 : ℝ, 0 < c ∧ ∀ L : ℝ, L0 ≤ L →
    c * L / Real.log L ≤
      (((Finset.Ioc ⌊L⌋₊ ⌊4 * L⌋₊).filter (fun p : ℕ => p.Prime)).card : ℝ) := by
  refine ⟨1 / 4, 10 ^ 8, by norm_num, ?_⟩
  intro L hL
  have hL1 : (1:ℝ) ≤ L := by linarith [hL, (by norm_num : (1:ℝ) ≤ 10 ^ 8)]
  have hLpos : 0 < L := by linarith
  have hlogL : 0 < Real.log L := Real.log_pos (by nlinarith [hL])
  -- t = L^(1/4)
  set t : ℝ := √(√L) with ht
  have hsL : 0 ≤ √L := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = √L := Real.sq_sqrt hsL
  have hsL2 : (√L) ^ 2 = L := Real.sq_sqrt hLpos.le
  have ht4 : t ^ 4 = L := by
    have : t ^ 4 = (t ^ 2) ^ 2 := by ring
    rw [this, ht2, hsL2]
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht100 : 100 ≤ t := by
    by_contra h
    push Not at h
    have : t ^ 4 < 100 ^ 4 := by gcongr
    rw [ht4] at this
    norm_num at this
    linarith
  have hlogt : Real.log t ≤ t := by
    have := Real.log_le_sub_one_of_pos (show 0 < t by linarith)
    linarith
  have hlogLt : Real.log L ≤ 4 * t := by
    rw [← ht4, Real.log_pow]; push_cast; linarith
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl2 : (0.69:ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hl2' : Real.log 2 < 0.7 := by
    have := Real.log_two_lt_d9; linarith
  have hL4 : (4:ℝ) ≤ L := by linarith [(by norm_num : (4:ℝ) ≤ 10 ^ 8)]
  have hlog4L : Real.log (4 * L) ≤ 2 * Real.log L := by
    rw [Real.log_mul (by norm_num) hLpos.ne']
    have := Real.log_le_log (by norm_num) hL4
    linarith
  have hlog42 : Real.log (4 * L + 2) ≤ 2 * Real.log L := by
    have h2 : 2 * Real.log L = Real.log (L ^ 2) := by
      rw [Real.log_pow]; push_cast; ring
    rw [h2]
    apply Real.log_le_log (by positivity)
    nlinarith
  have hsq : √(4 * L) = 2 * t ^ 2 := by
    rw [ht2, show (4:ℝ) * L = 2 ^ 2 * L by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hth := Chebyshev.theta_ge' (x := 4 * L) (by linarith)
  have hthL := Chebyshev.theta_le_log4_mul_x (x := L) hLpos.le
  have hkey := PrimesInRangeAux.theta_diff_le L hL1
  rw [hsq] at hth
  have hlogpos : 0 < Real.log (4 * L) := Real.log_pos (by linarith)
  have hA : 2 * (2 * t ^ 2) * Real.log (4 * L) ≤ 32 * t ^ 3 := by
    have : Real.log (4 * L) ≤ 8 * t := by linarith
    have h2 : 0 ≤ 2 * (2 * t ^ 2) := by positivity
    calc 2 * (2 * t ^ 2) * Real.log (4 * L) ≤ 2 * (2 * t ^ 2) * (8 * t) :=
          mul_le_mul_of_nonneg_left this h2
      _ = 32 * t ^ 3 := by ring
  have hD : L * Real.log 2 ≤ Chebyshev.theta (4 * L) - Chebyshev.theta L := by
    have e1 : (0:ℝ) ≤ 8 * t := by positivity
    have e2 : 32 * t ^ 3 + 8 * t + 0.7 ≤ 0.69 * t ^ 4 := by
      nlinarith [pow_pos (show (0:ℝ) < t by linarith) 3, pow_pos (show (0:ℝ) < t by linarith) 2]
    have e3 : (0.69:ℝ) * L ≤ L * Real.log 2 := by nlinarith
    rw [hlog4] at hthL
    nlinarith
  have hcard0 : (0:ℝ) ≤ (((Finset.Ioc ⌊L⌋₊ ⌊4 * L⌋₊).filter (fun p : ℕ => p.Prime)).card : ℝ) :=
    Nat.cast_nonneg _
  rw [div_le_iff₀ hlogL]
  set N : ℝ := (((Finset.Ioc ⌊L⌋₊ ⌊4 * L⌋₊).filter (fun p : ℕ => p.Prime)).card : ℝ)
  have h5 : N * Real.log (4 * L) ≤ N * (2 * Real.log L) := mul_le_mul_of_nonneg_left hlog4L hcard0
  nlinarith

end DigitSums.H1
