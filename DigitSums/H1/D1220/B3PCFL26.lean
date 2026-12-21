import DigitSums.H1.D1220.B3PCFL25
import DigitSums.H1.D1220.B3PerCyl

/-!
# D1220 / (b3): Q13198, the collar `l = ⌈κ n⌉` and the eventual numerical facts
-/

namespace D1220.B3

open scoped BigOperators Classical
open Finset Filter

theorem kappa_facts (b : ℕ) (ε : ℝ) (hb : 2 ≤ b) (hε : 0 < ε) :
    0 < kappaQ1 b ε ∧ kappaQ1 b ε ≤ 1 / 100 ∧ kappaQ1 b ε ≤ ε / 10000 := by
  have hlb : 0 < Real.log b := Real.log_pos (by exact_mod_cast hb)
  unfold kappaQ1
  refine ⟨?_, ?_, ?_⟩
  · refine lt_min (div_pos (lt_min (by norm_num) (by positivity)) (by positivity)) (lt_min (by norm_num) (by positivity))
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

theorem collar_facts (b : ℕ) (ε : ℝ) (hb : 2 ≤ b) (hε : 0 < ε) (n : ℕ) :
    kappaQ1 b ε * n ≤ collar b ε n ∧ (collar b ε n : ℝ) ≤ kappaQ1 b ε * n + 1 := by
  unfold collar
  have hk := (kappa_facts b ε hb hε).1
  refine ⟨Nat.le_ceil _, ?_⟩
  exact (Nat.ceil_lt_add_one (by positivity)).le

theorem collar_two_le (b : ℕ) (ε : ℝ) (hb : 2 ≤ b) (hε : 0 < ε) (n : ℕ) (hn : 3 ≤ n) :
    2 * collar b ε n ≤ n := by
  have h := collar_facts b ε hb hε n
  have hk := kappa_facts b ε hb hε
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have : (2 * collar b ε n : ℝ) ≤ n := by nlinarith [h.2, hk.2.1]
  exact_mod_cast this

theorem eventually_theta (b : ℕ) (ε : ℝ) (hb : 2 ≤ b) (hε : 0 < ε) :
    ∃ n0 : ℕ, ∀ n ≥ n0,
      ((b ^ n : ℕ) : ℝ) ^ (1 - ε) ≤
        ((b ^ (n - 2 * collar b ε n) : ℕ) : ℝ) * ((((b ^ n : ℕ) : ℝ)) ^ (-(ε / 3))) ^ 2 := by
  refine ⟨⌈8 / ε⌉₊ + 3, fun n hn => ?_⟩
  have h3 : 3 ≤ n := by omega
  have hl2 := collar_two_le b ε hb hε n h3
  have hcf := collar_facts b ε hb hε n
  have hk := kappa_facts b ε hb hε
  set l := collar b ε n with hl
  have hb0 : (0 : ℝ) < b := by positivity
  have hlogb : 0 < Real.log b := Real.log_pos (by exact_mod_cast hb)
  have hnR : (8 / ε : ℝ) ≤ n := by
    have := Nat.le_ceil (8 / ε)
    have h : ((⌈8 / ε⌉₊ + 3 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h; linarith
  have hεn : 8 ≤ ε * n := by
    have := mul_le_mul_of_nonneg_left hnR hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at this
  have key : (2 * l : ℝ) ≤ ε * n / 3 := by
    have hk2 := hk.2.2
    have : kappaQ1 b ε * n ≤ ε / 10000 * n := mul_le_mul_of_nonneg_right hk2 (Nat.cast_nonneg _)
    nlinarith [hcf.2, hεn]
  have hBpos : (0 : ℝ) < ((b ^ n : ℕ) : ℝ) := by positivity
  have hMzpos : (0 : ℝ) < ((b ^ (n - 2 * l) : ℕ) : ℝ) := by positivity
  have hθpos : (0 : ℝ) < ((((b ^ n : ℕ) : ℝ)) ^ (-(ε / 3))) ^ 2 := by positivity
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul hMzpos.ne' hθpos.ne',
    Real.log_pow, Real.log_rpow hBpos, Real.log_rpow hBpos]
  push_cast
  rw [Real.log_pow, Real.log_pow]
  have hnl : ((n - 2 * l : ℕ) : ℝ) = n - 2 * l := by
    rw [Nat.cast_sub hl2]; push_cast; ring
  rw [hnl]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right key hlogb.le]

theorem eventually_S (b : ℕ) (ε BF : ℝ) (hb : 2 ≤ b) (hε : 0 < ε) :
    ∃ n0 : ℕ, ∀ n ≥ n0, S0F BF n ≤ 2 ^ collar b ε n := by
  have hk := kappa_facts b ε hb hε
  have hc : 0 < kappaQ1 b ε * Real.log 2 := mul_pos hk.1 (Real.log_pos (by norm_num))
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (BF / 8) _ hc
  have hev := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).and
    (eventually_ge_atTop (1 : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨max ⌈N⌉₊ 1, fun n hn => ?_⟩
  have hnN : N ≤ (n : ℝ) := by
    have h1 : (⌈N⌉₊ : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
    exact (Nat.le_ceil N).trans h1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  obtain ⟨h1, -⟩ := hN n hnN
  have hn0 : (0 : ℝ) < n := by linarith
  have h2 : (n : ℝ) ^ (BF / 8) ≤ Real.exp (kappaQ1 b ε * Real.log 2 * n) := by
    have := h1
    rw [neg_mul, Real.exp_neg] at this
    have hexp := Real.exp_pos (kappaQ1 b ε * Real.log 2 * n)
    rw [← div_eq_mul_inv, div_lt_one hexp] at this
    exact this.le
  have h3 : S0F BF n ≤ (n : ℝ) ^ (BF / 8) := by
    unfold S0F MF
    have hfl : (⌊(n : ℝ) ^ BF⌋₊ : ℝ) ≤ (n : ℝ) ^ BF := Nat.floor_le (by positivity)
    calc ((⌊(n : ℝ) ^ BF⌋₊ : ℝ)) ^ ((1 : ℝ) / 8) ≤ ((n : ℝ) ^ BF) ^ ((1 : ℝ) / 8) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hfl (by norm_num)
      _ = (n : ℝ) ^ (BF / 8) := by rw [← Real.rpow_mul hn0.le]; ring_nf
  have h4 : Real.exp (kappaQ1 b ε * Real.log 2 * n) ≤ (2 : ℝ) ^ collar b ε n := by
    have hcf := (collar_facts b ε hb hε n).1
    have : (2 : ℝ) ^ ((kappaQ1 b ε * n : ℝ)) ≤ (2 : ℝ) ^ ((collar b ε n : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hcf
    rw [Real.rpow_natCast] at this
    refine le_trans (le_of_eq ?_) this
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1; ring
  exact h3.trans (h2.trans h4)

theorem eventually_M (BF K : ℝ) (hBF : 0 < BF) :
    ∃ n0 : ℕ, ∀ n ≥ n0, K ≤ MF BF n ^ ((1 : ℝ) / 2) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ BF) atTop atTop :=
    (tendsto_rpow_atTop hBF).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => ⌊(n : ℝ) ^ BF⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp h1
  have h3 : Tendsto (fun n : ℕ => ((⌊(n : ℝ) ^ BF⌋₊ : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h2
  have h4 : Tendsto (fun n : ℕ => ((⌊(n : ℝ) ^ BF⌋₊ : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp h3
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h4.eventually_ge_atTop K)
  exact ⟨N, fun n hn => hN n hn⟩

end D1220.B3
