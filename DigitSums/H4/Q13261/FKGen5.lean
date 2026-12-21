import Mathlib
import DigitSums.H4.Q13261.FKFinal
import DigitSums.H4.Q13261.FKGen1
import DigitSums.H4.Q13261.FKGen2
import DigitSums.H4.Q13261.FKGen3
import DigitSums.H4.Q13261.FKGen4

/-!
# Q13313 / FKGen5: Fejér–Khintchine (ii) for an arbitrary finite measure on `[0,1)` (strict slack)
-/

namespace Q13313

open MeasureTheory Finset Filter Topology

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

lemma tend_coeff (hs : μ (Set.Ico (0 : ℝ) 1)ᶜ = 0) (H : ℕ) [NeZero H] (h : ℤ) :
    Tendsto (fun K : ℕ => muHat (gm μ (H * (K + 1))) (gx (H * (K + 1))) h) atTop (𝓝 (muHatG μ h)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun K => norm_nonneg _) (fun K => coeff_close μ hs (H * (K + 1)) h) ?_
  have hH := NeZero.pos H
  have hn : Tendsto (fun K : ℕ => H * (K + 1)) atTop atTop :=
    tendsto_atTop_mono (fun K => by simp only [id]; nlinarith) tendsto_id
  have hat : Tendsto (fun K : ℕ => ((H * (K + 1) : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have := (hat.const_div_atTop (2 * Real.pi * |(h : ℝ)| * μ.real Set.univ))
  refine this.congr fun K => ?_
  ring

lemma tend_Imom (hs : μ (Set.Ico (0 : ℝ) 1)ᶜ = 0) (H : ℕ) [NeZero H] (r : ℕ) :
    Tendsto (fun K : ℕ => Imom H r (gm μ (H * (K + 1))) (gx (H * (K + 1)))) atTop (𝓝 (ImomG μ H r)) := by
  unfold Imom ImomG
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun h _ => Tendsto.const_mul _ ?_)
  exact ((continuous_norm.pow (2 * r)).tendsto _).comp (tend_coeff μ hs H h)

end Q13313
