import Mathlib
import DigitSums.H4.Q13261.FKFinal
import DigitSums.H4.Q13261.FKGen1
import DigitSums.H4.Q13261.FKGen2
import DigitSums.H4.Q13261.FKGen3
import DigitSums.H4.Q13261.FKGen4
import DigitSums.H4.Q13261.FKGen5

/-!
# Q13313 / FKGen8: Fejér–Khintchine (i) `I_2(μ;H) ≤ 4 s_2` for an arbitrary finite measure on `[0,1)`
-/

namespace Q13313

open MeasureTheory Finset Filter Topology

theorem FK_i_general (μ : Measure ℝ) [IsFiniteMeasure μ] (hs : μ (Set.Ico (0 : ℝ) 1)ᶜ = 0)
    (H : ℕ) [NeZero H] :
    ImomG μ H 1 ≤ 4 * ∑ k : Fin H, (μ.real (Set.Ico ((k : ℝ) / H) (((k : ℝ) + 1) / H))) ^ 2 := by
  have t1 := tend_Imom μ hs H 1
  refine le_of_tendsto t1 (Filter.Eventually.of_forall fun K => ?_)
  have := partI (H := H) (ι := Fin (H * (K + 1))) (gm μ (H * (K + 1))) (gx (H * (K + 1)))
    (fun j => measureReal_nonneg) (gx_nonneg_lt _)
  refine this.trans (le_of_eq ?_)
  unfold s2
  congr 1
  exact sum_congr rfl fun k _ => by rw [arcMass_gen μ hs H K (H * (K + 1)) rfl k]

end Q13313
