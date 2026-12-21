import DigitSums.H1.D1220.B3PCFL12

/-!
# D1220 / (b3): Q13198, P3 core: one dyadic block of the large regime

`Σ_t ω_t tailG(φ t) ≤ √R · √(6 (W + D') L)` when `φ : T → [1, W]` and `Σ_w ρ(w)² ≤ R`.
-/

namespace D1220.B3

open SpecB1B5
open scoped BigOperators Classical
open Finset

theorem tailG_mono_L (c : ℤ) (M : ℕ) (L L' w : ℕ) (h : L ≤ L') :
    tailG c M L w ≤ tailG c M L' w := by
  unfold tailG
  split_ifs
  · exact le_rfl
  · exact min_le_min_right _ (by exact_mod_cast h)

theorem large_block {ι : Type*} (T : Finset ι) (W D L : ℕ) (hD : 1 ≤ D) (hL : 1 ≤ L) (φ : ι → ℕ)
    (hφ : ∀ t ∈ T, φ t ∈ Icc 1 W) (ω : ι → ℝ) (R : ℝ)
    (hρ : ∑ w ∈ Icc 1 W, (∑ t ∈ T.filter (fun t => φ t = w), ω t) ^ 2 ≤ R) :
    ∑ t ∈ T, ω t * tailG 1 D L (φ t) ≤ Real.sqrt R * Real.sqrt (6 * ((W : ℝ) + D) * L) := by
  have h := cs_fiber T (Icc 1 W) φ hφ ω (tailG 1 D L)
  refine h.trans ?_
  refine mul_le_mul (Real.sqrt_le_sqrt hρ) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)
  have h2 := tailG_sq_sum 1 D hD (by simp) L hL 1 W
  have e : Icc 1 W = Ico 1 (1 + W) := by ext x; simp [mem_Icc, mem_Ico]; omega
  rw [e]
  have := h2
  push_cast at this
  nlinarith [this]

end D1220.B3
