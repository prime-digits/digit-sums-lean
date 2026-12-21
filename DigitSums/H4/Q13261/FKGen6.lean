import Mathlib
import DigitSums.H4.Q13261.FKFinal
import DigitSums.H4.Q13261.FKGen1
import DigitSums.H4.Q13261.FKGen2
import DigitSums.H4.Q13261.FKGen3
import DigitSums.H4.Q13261.FKGen4
import DigitSums.H4.Q13261.FKGen5

/-!
# Q13313 / FKGen6: **Fejér–Khintchine (ii) for an arbitrary finite measure μ on [0,1)**

`FK_general`: `μ` a finite (non-negative) Borel measure on `ℝ` with `μ(ℝ∖[0,1)) = 0`, `H, r ≥ 1`,
`E` an upper bound for the masses of the arcs `[k/H,(k+1)/H)`, `M = ⌈4√r⌉`, and the strict
dispersion hypothesis `8 r M E² < I_2(μ;H)`. Then
`I_{2r}(μ;H) ≥ (2/5) r! (I_2/(8M))^r` and `((1/18) r^{1/4} I_2^{1/2})^{2r} ≤ I_{2r}`.
-/

namespace Q13313

open MeasureTheory Finset Filter Topology

theorem FK_general (μ : Measure ℝ) [IsFiniteMeasure μ] (hs : μ (Set.Ico (0 : ℝ) 1)ᶜ = 0)
    (H : ℕ) [NeZero H] (r : ℕ) (hr : 1 ≤ r) (E : ℝ) (hE0 : 0 ≤ E)
    (hE : ∀ k : Fin H, μ.real (Set.Ico ((k : ℝ) / H) (((k : ℝ) + 1) / H)) ≤ E)
    (hdisp : 8 * (r : ℝ) * (⌈4 * Real.sqrt r⌉₊ : ℕ) * E ^ 2 < ImomG μ H 1) :
    (2 / 5) * (r.factorial : ℝ) * (ImomG μ H 1 / (8 * (⌈4 * Real.sqrt r⌉₊ : ℕ))) ^ r ≤ ImomG μ H r ∧
    ((1 / 18) * Real.sqrt (Real.sqrt r) * Real.sqrt (ImomG μ H 1)) ^ (2 * r) ≤ ImomG μ H r := by
  set M : ℕ := ⌈4 * Real.sqrt r⌉₊ with hM
  have t1 := tend_Imom μ hs H 1
  have tr := tend_Imom μ hs H r
  have ev : ∀ᶠ K : ℕ in atTop,
      (2 / 5) * (r.factorial : ℝ) * (Imom H 1 (gm μ (H * (K + 1))) (gx (H * (K + 1))) / (8 * M)) ^ r ≤
        Imom H r (gm μ (H * (K + 1))) (gx (H * (K + 1))) ∧
      ((1 / 18) * Real.sqrt (Real.sqrt r) *
        Real.sqrt (Imom H 1 (gm μ (H * (K + 1))) (gx (H * (K + 1))))) ^ (2 * r) ≤
        Imom H r (gm μ (H * (K + 1))) (gx (H * (K + 1))) := by
    filter_upwards [t1.eventually (lt_mem_nhds hdisp)] with K hK
    exact FK_ii (H := H) (ι := Fin (H * (K + 1))) r hr (gm μ (H * (K + 1))) (gx (H * (K + 1)))
      (fun j => measureReal_nonneg) (gx_nonneg_lt _) E hE0
      (fun k => by rw [arcMass_gen μ hs H K (H * (K + 1)) rfl k]; exact hE k) hK.le
  constructor
  · refine le_of_tendsto_of_tendsto ?_ tr (ev.mono fun K h => h.1)
    exact (((t1.div_const _).pow r).const_mul _)
  · refine le_of_tendsto_of_tendsto ?_ tr (ev.mono fun K h => h.2)
    exact ((((t1.sqrt).const_mul _)).pow _)

end Q13313
