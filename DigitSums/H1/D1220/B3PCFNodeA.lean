import DigitSums.H1.D1220.B3PCFCore2
import DigitSums.H1.D1220.B3SamplerAssembly

/-!
# D1220 / (b3): PCF-7c (node level), part A: large-`n` facts
-/

namespace D1220.B3

open SpecB1B5
open scoped BigOperators Classical
open Finset Filter Topology

theorem eval_norm_le (b n l : ℕ) (f : TwCyl) (m : ℕ) : ‖f.eval b n l m‖ ≤ 1 := by
  unfold TwCyl.eval
  split_ifs
  · refine list_prod_norm_le_one _ fun x hx => ?_
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    rw [ePhase_eq_ep, norm_ep]
  · simp

theorem typeISum_zero_U (W : ℕ) (G : ℕ → ℂ) (I : Finset ℕ) (Q0 : ℕ) (α : ℕ → ℂ) :
    typeISum W G I 0 Q0 α = 0 := by
  unfold typeISum
  refine Finset.sum_eq_zero fun q _ => ?_
  have : ∀ a, typeIDisc G I 0 α q a = 0 := by
    intro a; unfold typeIDisc; simp
  have h := maxUnitNorm_le (q := q) (g := fun a => typeIDisc G I 0 α q a) (x := 0) le_rfl
    (fun a _ => by rw [this a]; simp)
  exact le_antisymm h (maxUnitNorm_nonneg _ _)

theorem typeISum_zero_Q (W : ℕ) (G : ℕ → ℂ) (I : Finset ℕ) (U0 : ℕ) (α : ℕ → ℂ) :
    typeISum W G I U0 0 α = 0 := by
  unfold typeISum; simp

/-- Large `n`: `2 l ≤ n` and `2 ⌊n^{B_F}⌋ ≤ b^l`. -/
theorem large_n (b : ℕ) (hb : 2 ≤ b) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1 / 100) (BF : ℝ) :
    ∃ n1 : ℕ, 3 ≤ n1 ∧ ∀ n : ℕ, n1 ≤ n →
      2 * collar b ε n ≤ n ∧ 2 * ⌊(n : ℝ) ^ BF⌋₊ ≤ b ^ collar b ε n := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hlog : 0 < Real.log b := Real.log_pos hb1
  have hκ := kappaQ1_pos hb hε
  have hb' : 0 < kappaQ1 b ε * Real.log b := mul_pos hκ hlog
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero BF (kappaQ1 b ε * Real.log b) hb').eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp h
  refine ⟨max 3 ⌈X0⌉₊, le_max_left _ _, fun n hn => ⟨?_, ?_⟩⟩
  · have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
    have h1 := collar_le hb hε n
    have h2 : (collar b ε n : ℝ) ≤ n / 2 := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      nlinarith
    have : ((2 * collar b ε n : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  · have hnX : X0 ≤ (n : ℝ) := by
      have : ⌈X0⌉₊ ≤ n := (le_max_right _ _).trans hn
      exact (Nat.le_ceil X0).trans (by exact_mod_cast this)
    have hn0 : (0 : ℝ) < n := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
      linarith
    have hs := hX0 (n : ℝ) hnX
    -- n^BF * exp(-κ log b * n) < 1/2
    have hexp : Real.exp (kappaQ1 b ε * Real.log b * n) = (b : ℝ) ^ (kappaQ1 b ε * n) := by
      rw [Real.rpow_def_of_pos (by linarith)]; congr 1; ring
    have h2 : 2 * (n : ℝ) ^ BF < (b : ℝ) ^ (kappaQ1 b ε * n) := by
      have hpos := Real.exp_pos (kappaQ1 b ε * Real.log b * n)
      have : (n : ℝ) ^ BF * Real.exp (-(kappaQ1 b ε * Real.log b) * n) < 1 / 2 := hs
      rw [show -(kappaQ1 b ε * Real.log b) * n = -(kappaQ1 b ε * Real.log b * n) by ring,
        Real.exp_neg] at this
      rw [← hexp]
      rw [← div_eq_mul_inv, div_lt_iff₀ hpos] at this
      linarith
    have h3 : (b : ℝ) ^ (kappaQ1 b ε * n) ≤ (b : ℝ) ^ (collar b ε n : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le hb1.le
      unfold collar; exact Nat.le_ceil _
    have h4 : ((⌊(n : ℝ) ^ BF⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) ^ BF := Nat.floor_le (by positivity)
    have h5 : (b : ℝ) ^ (collar b ε n : ℝ) = (b : ℝ) ^ (collar b ε n) := Real.rpow_natCast _ _
    have : ((2 * ⌊(n : ℝ) ^ BF⌋₊ : ℕ) : ℝ) ≤ ((b ^ collar b ε n : ℕ) : ℝ) := by
      push_cast; rw [← h5]; linarith
    exact_mod_cast this

end D1220.B3
