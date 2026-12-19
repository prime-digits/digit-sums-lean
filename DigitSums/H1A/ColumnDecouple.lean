import Mathlib
import DigitSums.H1A.ColumnBox

/-!
# Decoupling theorem for the column bound (`ColumnDecouple`)

Assembles `ColumnCS`, `ColumnTV`, `ColumnBox` into the decoupling step of the column bound of
Paper 1 v4.3 `prop:sampler` (`P1v43.tex` l. 427), in repaired form:

`column_decoupling`: with operands `ω i` uniform on `S i`, conditioning labels `Z i`, nuisances
`H q` that see operand `q` only through `Z q (ω q)`, and `F = specF` (distinguished table `G` at
`y ω + ∑_i e_{asg i} X i (ω i)`, `y` a function of the labels), if every coordinate of `G` is
assigned to some operand then
```
  ‖E F ∏ H‖ ^ (2^(k+1)) ≤ Re □avg(G; sCount asg) + 2 ∑_i condTV i ,
  ‖E F ∏ H‖ ≤ ‖G‖_□(sCount asg) + (2 ∑_i condTV i) ^ (1 / 2^(k+1)) .
```
`column_decoupling_u`: the form used in the paper, with `u` bounding every box norm of orders in
`[2, smax]` and every coordinate assigned between `2` and `smax` times.
`nuisanceOK_attach_phases`: one-operand phases (the separated Fourier phases of the carry/wrap
indicators) can be attached to nuisances of *other* operands without violating `NuisanceOK`.
-/

namespace ColumnCS

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dBox
open scoped BigOperators ComplexConjugate

noncomputable section

/-- **Decoupling (power form).** -/
theorem column_decoupling_pow {t : ℕ} (mw : Fin t → ℕ) (k : ℕ) (asg : Fin (k + 1) → Fin t)
    (hsurj : ∀ r, ∃ i, asg i = r) (S : Fin (k + 1) → Finset ℕ) (hS : ∀ i, (S i).Nonempty)
    (Z : Fin (k + 1) → ℕ → ℕ) (X : (i : Fin (k + 1)) → ℕ → ZMod (2 ^ mw (asg i)))
    (y : (Fin (k + 1) → ℕ) → Cyc mw)
    (hy : ∀ ω ω' : Fin (k + 1) → ℕ, (∀ i, Z i (ω i) = Z i (ω' i)) → y ω = y ω')
    (G : Cyc mw → ℂ) (hG : ∀ Y, ‖G Y‖ ≤ 1)
    (H : Fin (k + 1) → (Fin (k + 1) → ℕ) → ℂ) (hH : NuisanceOK Z H) :
    opAvgNorm S (specF mw asg X y G) H ^ (2 ^ (k + 1)) ≤
      (cartesianBoxAvg mw (sCount asg) G).re + 2 * ∑ i, condTV (S i) (Z i) (X i) := by
  have h1 := cond_operand_cauchy_schwarz k S Z hS (specF mw asg X y G) H hH
  have h2 := cond_vs_ideal mw (k + 1) asg S Z X y G hS hG hy
  rw [idealCube_eq_boxAvg mw (k + 1) asg hsurj S hS y G] at h2
  have h3 := (abs_le.1 h2).2
  linarith

lemma sum_sCount {t k : ℕ} (asg : Fin k → Fin t) : ∑ r, sCount asg r = k := by
  unfold sCount
  rw [← card_eq_sum_card_fiberwise (f := asg) (s := univ) (t := univ) (fun _ _ => mem_univ _)]
  simp

/-- **Decoupling (root form).** -/
theorem column_decoupling {t : ℕ} (mw : Fin t → ℕ) (k : ℕ) (asg : Fin (k + 1) → Fin t)
    (hsurj : ∀ r, ∃ i, asg i = r) (S : Fin (k + 1) → Finset ℕ) (hS : ∀ i, (S i).Nonempty)
    (Z : Fin (k + 1) → ℕ → ℕ) (X : (i : Fin (k + 1)) → ℕ → ZMod (2 ^ mw (asg i)))
    (y : (Fin (k + 1) → ℕ) → Cyc mw)
    (hy : ∀ ω ω' : Fin (k + 1) → ℕ, (∀ i, Z i (ω i) = Z i (ω' i)) → y ω = y ω')
    (G : Cyc mw → ℂ) (hG : ∀ Y, ‖G Y‖ ≤ 1)
    (H : Fin (k + 1) → (Fin (k + 1) → ℕ) → ℂ) (hH : NuisanceOK Z H) :
    opAvgNorm S (specF mw asg X y G) H ≤
      cartesianBoxNorm mw (sCount asg) G +
        (2 * ∑ i, condTV (S i) (Z i) (X i)) ^ ((1 : ℝ) / (2 : ℝ) ^ (k + 1)) := by
  have hpow := column_decoupling_pow mw k asg hsurj S hS Z X y hy G hG H hH
  set m : ℕ := 2 ^ (k + 1) with hm
  have hm0 : m ≠ 0 := by positivity
  set δ : ℝ := 2 * ∑ i, condTV (S i) (Z i) (X i)
  have hδ : 0 ≤ δ := mul_nonneg (by norm_num) (sum_nonneg fun i _ => condTV_nonneg _ _ _)
  set N := cartesianBoxNorm mw (sCount asg) G
  have hN0 : 0 ≤ N := by
    simp only [N, cartesianBoxNorm_eq_avg]; positivity
  have hNm : N ^ m = ‖cartesianBoxAvg mw (sCount asg) G‖ := by
    simp only [N, cartesianBoxNorm_eq_avg, sum_sCount]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    have : (1 : ℝ) / (2 : ℝ) ^ (k + 1) * (m : ℝ) = 1 := by
      simp only [hm]; push_cast; field_simp
    rw [this, Real.rpow_one]
  set b : ℝ := δ ^ ((1 : ℝ) / (2 : ℝ) ^ (k + 1))
  have hb0 : 0 ≤ b := Real.rpow_nonneg hδ _
  have hbm : b ^ m = δ := by
    simp only [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ]
    have : (1 : ℝ) / (2 : ℝ) ^ (k + 1) * (m : ℝ) = 1 := by
      simp only [hm]; push_cast; field_simp
    rw [this, Real.rpow_one]
  have hA0 : 0 ≤ opAvgNorm S (specF mw asg X y G) H := by unfold opAvgNorm; positivity
  have hfin : opAvgNorm S (specF mw asg X y G) H ^ m ≤ (N + b) ^ m := by
    calc _ ≤ (cartesianBoxAvg mw (sCount asg) G).re + δ := hpow
      _ ≤ ‖cartesianBoxAvg mw (sCount asg) G‖ + δ := by
          linarith [Complex.re_le_norm (cartesianBoxAvg mw (sCount asg) G)]
      _ = N ^ m + b ^ m := by rw [hNm, hbm]
      _ ≤ (N + b) ^ m := pow_add_pow_le hN0 hb0 hm0
  exact (pow_le_pow_iff_left₀ hA0 (add_nonneg hN0 hb0) hm0).1 hfin

/-- **Decoupling, in the form used by the paper**: every coordinate of the distinguished table
is assigned between `2` and `smax` times and `u` bounds all its box norms of orders in
`[2, smax]`. -/
theorem column_decoupling_u {t : ℕ} (mw : Fin t → ℕ) (k smax : ℕ) (asg : Fin (k + 1) → Fin t)
    (hcount : ∀ r, 2 ≤ sCount asg r ∧ sCount asg r ≤ smax)
    (S : Fin (k + 1) → Finset ℕ) (hS : ∀ i, (S i).Nonempty)
    (Z : Fin (k + 1) → ℕ → ℕ) (X : (i : Fin (k + 1)) → ℕ → ZMod (2 ^ mw (asg i)))
    (y : (Fin (k + 1) → ℕ) → Cyc mw)
    (hy : ∀ ω ω' : Fin (k + 1) → ℕ, (∀ i, Z i (ω i) = Z i (ω' i)) → y ω = y ω')
    (G : Cyc mw → ℂ) (hG : ∀ Y, ‖G Y‖ ≤ 1) (u : ℝ)
    (hu : ∀ s : Fin t → ℕ, (∀ r, 2 ≤ s r ∧ s r ≤ smax) → cartesianBoxNorm mw s G ≤ u)
    (H : Fin (k + 1) → (Fin (k + 1) → ℕ) → ℂ) (hH : NuisanceOK Z H) :
    opAvgNorm S (specF mw asg X y G) H ≤
      u + (2 * ∑ i, condTV (S i) (Z i) (X i)) ^ ((1 : ℝ) / (2 : ℝ) ^ (k + 1)) := by
  have hsurj : ∀ r, ∃ i, asg i = r := by
    intro r
    have h := (hcount r).1
    unfold sCount at h
    obtain ⟨i, hi⟩ := card_pos.1 (by omega : 0 < (univ.filter (fun i => asg i = r)).card)
    exact ⟨i, (mem_filter.1 hi).2⟩
  have := column_decoupling mw k asg hsurj S hS Z X y hy G hG H hH
  linarith [hu (sCount asg) hcount]

/-- **Attaching one-operand phases.**  With at least two operands, bounded one-operand phases
`φ i (ω i)` can be attached to the nuisance of the *next* operand (cyclically); the resulting
nuisances still satisfy `NuisanceOK`, and their product is `∏ H · ∏ φ`. -/
lemma nuisanceOK_attach_phases {k : ℕ} (Z : Fin (k + 2) → ℕ → ℕ)
    (H : Fin (k + 2) → (Fin (k + 2) → ℕ) → ℂ) (hH : NuisanceOK Z H)
    (φ : Fin (k + 2) → ℕ → ℂ) (hφ : ∀ i x, ‖φ i x‖ ≤ 1) :
    NuisanceOK Z (fun q ω => H q ω * φ (finRotate (k + 2) q) (ω (finRotate (k + 2) q))) ∧
    ∀ ω : Fin (k + 2) → ℕ,
      ∏ q, (H q ω * φ (finRotate (k + 2) q) (ω (finRotate (k + 2) q))) =
        (∏ q, H q ω) * ∏ i, φ i (ω i) := by
  have hrot : ∀ q : Fin (k + 2), finRotate (k + 2) q ≠ q := by
    intro q h
    rw [finRotate_apply] at h
    have h1 : (1 : Fin (k + 2)) = 0 := by
      have := congrArg (· - q) h; simpa using this
    exact absurd h1 (by simp)
  refine ⟨⟨fun q ω => ?_, fun q ω ω' hω hz => ?_⟩, fun ω => ?_⟩
  · rw [norm_mul]
    calc _ ≤ (1 : ℝ) * 1 := mul_le_mul (hH.1 q ω) (hφ _ _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · simp only
    rw [hH.2 q ω ω' hω hz, hω _ (hrot q)]
  · rw [prod_mul_distrib]
    congr 1
    exact Equiv.prod_comp (finRotate (k + 2)) (fun i => φ i (ω i))

end

end ColumnCS
