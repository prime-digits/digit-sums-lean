import Mathlib
/-!
# `ζ` has no zeros near `Re s = 1` for `|Im s| ≤ 3` (from Mathlib, ineffective constant)

Replaces the use of [MV, Thm 6.6] in v4.3 l. 993 (only the range `|γ| < 3` is needed there):
by compactness, `ζ(s) ≠ 0` on `Re s ≥ 1` (Mathlib) and `(s − 1)ζ(s) → 1` at `s = 1` give a
`c > 0` with no zero in `1 − c < Re s < 1`, `|Im s| ≤ 3`.
-/

namespace GapLetter

open Filter Topology

theorem zeta_local : ∃ c > (0 : ℝ), ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≤ 3 → ρ.re < 1 →
    c ≤ 1 - ρ.re := by
  by_contra hcon
  push Not at hcon
  have hseq : ∀ n : ℕ, ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ |ρ.im| ≤ 3 ∧ ρ.re < 1 ∧
      1 - ρ.re < 1 / ((n : ℝ) + 1) := fun n => hcon _ (by positivity)
  choose ρ hz him hre hclose using hseq
  have hre0 : ∀ n, 0 ≤ (ρ n).re := by
    intro n; have := hclose n
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith
  set K : Set ℂ := {s | 0 ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ 3}
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have e : K = {s : ℂ | 0 ≤ s.re} ∩ ({s : ℂ | s.re ≤ 1} ∩ {s : ℂ | |s.im| ≤ 3}) := rfl
      rw [e]
      exact (isClosed_le continuous_const Complex.continuous_re).inter
        ((isClosed_le Complex.continuous_re continuous_const).inter
          (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const))
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨4, fun s hs => ?_⟩
      simp only [Metric.mem_closedBall, dist_zero_right]
      obtain ⟨h1, h2, h3⟩ := hs
      calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
        _ ≤ 4 := by rw [abs_of_nonneg h1]; linarith
  obtain ⟨a, haK, φ, hφ, hlim⟩ := hKc.tendsto_subseq
    (fun n => ⟨hre0 n, (hre n).le, him n⟩ : ∀ n, ρ n ∈ K)
  -- the real parts tend to `1`
  have hre1 : Tendsto (fun n => (ρ (φ n)).re) atTop (𝓝 1) := by
    have hb : Tendsto (fun n : ℕ => 1 - 1 / (((φ n : ℕ) : ℝ) + 1)) atTop (𝓝 1) := by
      have : Tendsto (fun n : ℕ => 1 / (((φ n : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
        have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        exact h1.comp hφ.tendsto_atTop
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hb tendsto_const_nhds
      (fun n => ?_) (fun n => (hre (φ n)).le)
    have := hclose (φ n); linarith
  have hare : a.re = 1 := by
    have := (Complex.continuous_re.tendsto a).comp hlim
    exact tendsto_nhds_unique this hre1
  by_cases ha1 : a = 1
  · subst ha1
    have hne : ∀ n, ρ (φ n) ≠ 1 := fun n h => by have := hre (φ n); rw [h] at this; simp at this
    have hlim' : Tendsto (ρ ∘ φ) atTop (𝓝[≠] (1 : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hne⟩
    have := riemannZeta_residue_one.comp hlim'
    have hz0 : (fun s => (s - 1) * riemannZeta s) ∘ (ρ ∘ φ) = fun _ => 0 := by
      ext n; simp [hz]
    rw [hz0] at this
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds this)
  · have hc : ContinuousAt riemannZeta a := (differentiableAt_riemannZeta ha1).continuousAt
    have := hc.tendsto.comp hlim
    have hz0 : riemannZeta ∘ (ρ ∘ φ) = fun _ => 0 := by ext n; simp [hz]
    rw [hz0] at this
    have hza : riemannZeta a = 0 := tendsto_nhds_unique tendsto_const_nhds this |>.symm
    exact riemannZeta_ne_zero_of_one_le_re (s := a) (le_of_eq hare.symm) hza

end GapLetter

#print axioms GapLetter.zeta_local
