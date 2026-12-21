import DigitSums.H1.D1220.B3PCFL10

/-!
# D1220 / (b3): Q13198, the divisor-weighted Cauchy-Schwarz skeleton of bullet 3

`Σ_{t ∈ T} ω(t) G(φ t) ≤ (Σ_{w∈W} ρ(w)²)^{1/2} (Σ_{w∈W} G(w)²)^{1/2}` where `ρ(w) = Σ_{φ t = w} ω(t)`.
-/

namespace D1220.B3

open scoped BigOperators Classical
open Finset

theorem cs_fiber {ι : Type*} (T : Finset ι) (W : Finset ℕ) (φ : ι → ℕ) (hφ : ∀ t ∈ T, φ t ∈ W)
    (ω : ι → ℝ) (G : ℕ → ℝ) :
    ∑ t ∈ T, ω t * G (φ t) ≤
      Real.sqrt (∑ w ∈ W, (∑ t ∈ T.filter (fun t => φ t = w), ω t) ^ 2) *
        Real.sqrt (∑ w ∈ W, G w ^ 2) := by
  have h1 : ∑ t ∈ T, ω t * G (φ t) = ∑ w ∈ W, (∑ t ∈ T.filter (fun t => φ t = w), ω t) * G w := by
    rw [← sum_fiberwise_of_maps_to hφ]
    refine sum_congr rfl fun w _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun t ht => ?_
    rw [(mem_filter.1 ht).2]
  rw [h1, ← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]
  refine Real.le_sqrt_of_sq_le ?_
  exact sum_mul_sq_le_sq_mul_sq W _ _

end D1220.B3
