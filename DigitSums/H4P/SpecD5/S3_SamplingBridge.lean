import DigitSums.H4P.SpecD5.S3_Nodes
import DigitSums.H4P.SpecD5.N35_Riesz

/-!
# Q13143: `SamplingNode` (N3.5, `lem:sampling`) is PROVED, from `N35.lem_sampling_uncond`
(Q13108: no literature input).  Bridge between the sup form with `c : ℤ → ℂ`, frequencies in
`[-n,n]`, and the point-sample form of `S3.SamplingNode` (frequencies `-r`, `r ≤ n`).
-/

open Finset

namespace H4P.SpecD5.LMS.S3

open H4P.SpecD5.N35 in
/-- re-indexing: `∑_{r ≤ n} c_r e(-r t) = trig_n(c')(t)` with `c'_k = c_{-k}` on `[-n,0]`. -/
lemma sum_eq_trig (n : ℕ) (c : ℕ → ℂ) (t : ℝ) :
    ∑ r ∈ range (n + 1), c r * H4P.SpecHL.e (-(r : ℝ) * t) =
      trig n (fun k : ℤ => if k ≤ 0 then c (-k).toNat else 0) t := by
  unfold trig
  have himg : (range (n + 1)).image (fun r : ℕ => -(r : ℤ)) ⊆ Finset.Icc (-(n : ℤ)) n := by
    intro k hk
    simp only [mem_image, mem_range] at hk
    obtain ⟨r, hr, rfl⟩ := hk
    simp only [Finset.mem_Icc]
    omega
  rw [← Finset.sum_subset himg]
  · rw [Finset.sum_image (by intro a _ b _ h; simpa using h)]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    have h0 : (-(r : ℤ)) ≤ 0 := by omega
    simp only [h0, ite_true]
    have : (-(-(r : ℤ))).toNat = r := by simp
    rw [this]
    unfold ee H4P.SpecHL.e
    congr 2
  · intro k hk hk'
    have : ¬ k ≤ 0 := by
      intro hk0
      apply hk'
      simp only [mem_image, mem_range]
      simp only [Finset.mem_Icc] at hk
      refine ⟨(-k).toNat, by omega, by omega⟩
    simp [this]

/-- **N3.5 `lem:sampling`**, proved (no hypothesis): `S3.SamplingNode`. -/
theorem samplingNode_proved : SamplingNode := by
  intro n c p δ R y x hp hδ0 hδ1 hsep hx
  set c' : ℤ → ℂ := fun k : ℤ => if k ≤ 0 then c (-k).toNat else 0 with hc'
  have hT : ∀ t, ∑ r ∈ range (n + 1), c r * H4P.SpecHL.e (-(r : ℝ) * t) = H4P.SpecD5.N35.trig n c' t :=
    fun t => sum_eq_trig n c t
  have hy : ∀ i j, i ≠ j → ∀ m : ℤ, δ ≤ |y i - y j - m| := by
    intro i j hij m
    refine le_trans (hsep i j hij) ?_
    unfold nd
    exact round_le _ _
  have key := H4P.SpecD5.N35.lem_sampling_uncond n c' hp y hδ0 hδ1 hy
  simp_rw [hT]
  refine le_trans ?_ key
  refine Finset.sum_le_sum (fun i _ => ?_)
  have hcont : Continuous (H4P.SpecD5.N35.trig n c') := H4P.SpecD5.N35.continuous_trig n c'
  have hbdd : BddAbove ((fun x => ‖H4P.SpecD5.N35.trig n c' x‖ ^ p) ''
      Set.Icc (y i - δ / 2) (y i + δ / 2)) := by
    apply IsCompact.bddAbove_image isCompact_Icc
    exact (hcont.norm.rpow_const (fun _ => Or.inr (by linarith))).continuousOn
  set m := round (x i - y i) with hm
  have hper : H4P.SpecD5.N35.trig n c' (x i) = H4P.SpecD5.N35.trig n c' (x i - m) := by
    have hp1 : Function.Periodic (H4P.SpecD5.N35.trig n c') 1 :=
      fun z => H4P.SpecD5.N35.trig_periodic n c' z
    have := (hp1.int_mul m) (x i - m)
    simp only [mul_one] at this
    rw [← this]
    congr 1
    ring
  have hmem : x i - m ∈ Set.Icc (y i - δ / 2) (y i + δ / 2) := by
    have h1 : |x i - y i - m| ≤ δ / 2 := by
      have := hx i
      unfold nd at this
      simpa [hm] using this
    rw [abs_le] at h1
    constructor <;> linarith [h1.1, h1.2]
  rw [hper]
  exact le_csSup hbdd ⟨x i - m, hmem, rfl⟩

end H4P.SpecD5.LMS.S3

#print axioms H4P.SpecD5.LMS.S3.samplingNode_proved
