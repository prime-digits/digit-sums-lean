import Mathlib
import DigitSums.H1.RecurrenceLinear

/-!
# Small conductors in the zero mode of `prop:both`: few hits, by `lem:rec` and the height

Source: `/tmp/final/P1.tex`, proof of `prop:both`, ll. 2196–2209: "Geometric summation with smooth
weights gives `≺ A N^{-9κ}` unless `‖α p n l' d‖ < N^{10κ}/A`. … For the other `n`, group
`p|n| ≪ PW = B` with divisor multiplicity. For each `l'd ≤ N^{5κ}` a fraction `≥ N^{-10κ}` of
hits would give, by Lemma `lem:rec`, a multiplier of size `N^{O(κ)}` with distance
`≪ N^{O(κ)}/(AB)` for `α`, impossible for `κ` sufficiently small in terms of the margins and `σ`."

`small_conductor_hits`, with `a = N^κ` (so `h_N(α) ≥ N^σ ≥ a^32` once `κ ≤ σ/32`):
if `A, X ≥ a^100`, `N ≤ a·AX`, `1 ≤ k' ≤ a^5` (the text's `k' = l'd`), and `a` exceeds a fixed
constant, then fewer than `X/a^10` integers `m ∈ [0, X]` satisfy `‖α k' m‖ ≤ a^10/A`.
The exponents are those of the text (`N^{5κ}`, `N^{10κ}`), made explicit.

Rigor: proved in Lean (standard axioms); `lem:rec` enters through the proved `rec_linear`.
-/

open Finset
open scoped BigOperators

noncomputable section

namespace DigitSums.H1.RedM

/-- **Few hits at small conductors** (`prop:both`, ll. 2205–2209).

Rigor: proved in Lean (standard axioms). -/
theorem small_conductor_hits : ∃ A0 : ℝ, ∀ (N α A X a : ℝ) (k' : ℕ), 2 ≤ N → A0 ≤ a →
    Spec.heightAtLeast N α (a ^ 32) → a ^ 100 ≤ A → a ^ 100 ≤ X → N ≤ a * (A * X) →
    1 ≤ k' → (k' : ℝ) ≤ a ^ 5 →
    ∀ S : Finset ℤ, (∀ m ∈ S, 0 ≤ (m : ℝ) ∧ (m : ℝ) ≤ X ∧
        Spec.dnint (α * k' * m) ≤ a ^ 10 / A) →
      (S.card : ℝ) < X / a ^ 10 := by
  obtain ⟨C0, C', hC0, hC', hrec⟩ := rec_linear
  refine ⟨2 + C0 + 2 * C', ?_⟩
  intro N α A X a k' hN ha hH hA hX hAX hk1 hk' S hS
  have hN0 : 0 < N := by linarith
  have ha2 : 2 ≤ a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX
  by_contra hcon
  push Not at hcon
  set T := a ^ 10 with hT
  set E := a ^ 10 / A with hE
  have hT2 : 2 ≤ T := by
    have : a ≤ a ^ 10 := by
      calc a = a ^ 1 := (pow_one a).symm
        _ ≤ a ^ 10 := pow_le_pow_right₀ ha1 (by norm_num)
    linarith
  have hE0 : 0 < E := by positivity
  have hC0a : C0 * a ^ 60 ≤ a ^ 61 := by
    have : a ^ 61 = a * a ^ 60 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hT6 : T ^ 6 = a ^ 60 := by rw [hT]; ring
  have hX6 : C0 * T ^ 6 ≤ X := by
    rw [hT6]
    have : a ^ 61 ≤ a ^ 100 := pow_le_pow_right₀ ha1 (by norm_num)
    linarith
  have hEinv : C0 * T ^ 6 ≤ E⁻¹ := by
    rw [hT6, hE, inv_div, le_div_iff₀ (by positivity)]
    have h1 : a ^ 61 * a ^ 10 ≤ a ^ 100 := by
      rw [← pow_add]; exact pow_le_pow_right₀ ha1 (by norm_num)
    have h2 : C0 * a ^ 60 * a ^ 10 ≤ a ^ 61 * a ^ 10 :=
      mul_le_mul_of_nonneg_right hC0a (by positivity)
    linarith
  have hmem : ∀ x ∈ S, (0 : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ 0 + X ∧
      Spec.dnint ((α * k') * x + 0) ≤ E := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hS x hx
    exact ⟨h1, by linarith, by rw [add_zero]; exact h3⟩
  obtain ⟨k, hk1', hkC, hkd⟩ := hrec X E T (α * k') 0 0 hT2 hE0 hX6 hEinv S hmem
    (by rw [hT]; exact hcon)
  -- the multiplier j = k k'
  have hj1 : 1 ≤ k * k' := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero
    (Nat.one_le_iff_ne_zero.mp hk1') (Nat.one_le_iff_ne_zero.mp hk1))
  have hht := hH (k * k') hj1
  have hjα : ((k * k' : ℕ) : ℝ) * α = (k : ℝ) * (α * k') := by push_cast; ring
  rw [hjα] at hht
  -- distance bound: N ‖kk'α‖ ≤ C' a^31
  have hNd : N * Spec.dnint ((k : ℝ) * (α * k')) ≤ C' * a ^ 31 := by
    have h1 : N * Spec.dnint ((k : ℝ) * (α * k')) ≤ N * (C' * T ^ 2 * E / X) :=
      mul_le_mul_of_nonneg_left hkd hN0.le
    have h2 : N * (C' * T ^ 2 * E / X) = C' * a ^ 30 * (N / (A * X)) := by
      rw [hT, hE]; field_simp
    have h3 : N / (A * X) ≤ a := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h4 : C' * a ^ 30 * (N / (A * X)) ≤ C' * a ^ 30 * a :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : C' * a ^ 30 * a = C' * a ^ 31 := by ring
    linarith
  -- size of the multiplier: k k' ≤ C' a^15
  have hjsize : ((k * k' : ℕ) : ℝ) ≤ C' * a ^ 15 := by
    push_cast
    have : (k : ℝ) ≤ C' * a ^ 10 := hkC
    calc (k : ℝ) * k' ≤ (C' * a ^ 10) * a ^ 5 :=
          mul_le_mul this hk' (by positivity) (by positivity)
      _ = C' * a ^ 15 := by ring
  have h15 : C' * a ^ 15 ≤ C' * a ^ 31 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by norm_num)) hC'.le
  have hfin : 2 * C' * a ^ 31 < a ^ 32 := by
    have h2C : 2 * C' < a := by linarith
    calc 2 * C' * a ^ 31 < a * a ^ 31 := mul_lt_mul_of_pos_right h2C (pow_pos ha0 31)
      _ = a ^ 32 := by ring
  have hsum : ((k * k' : ℕ) : ℝ) + N * Spec.dnint ((k : ℝ) * (α * k')) ≤ 2 * C' * a ^ 31 := by
    linarith only [hjsize, h15, hNd]
  exact lt_irrefl _ (lt_of_le_of_lt (hht.trans hsum) hfin)

end DigitSums.H1.RedM
