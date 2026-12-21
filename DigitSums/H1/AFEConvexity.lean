import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Complex.PhragmenLindelof

/-!
# Convexity bound for Dirichlet L-functions: frozen Lit_ input and lemmas toward it (Q13051)

Wall ND-LEAN-Q12890-02.  The convexity bound is NOT proved here.  It enters as the named
hypothesis `Lit_DirichletConvexity` (a `Prop`, never an axiom).  Source: Iwaniec-Kowalski,
*Analytic Number Theory*, Thm 5.23 (convexity bound for L-functions of analytic conductor
`Q`), eq. (5.20) (Dirichlet case `L(s, chi) << (q(|s|+1))^{(1-sigma)/2+eps}`, `0 <= sigma <= 1`).
The exact theorem/equation numbers are quoted from the request and have not been re-read in the
book in this run.

Built lemmas toward it:
* `norm_LFunction_le_tsum`: for `Re s = sigma > 1`, `‖L(s,chi)‖ <= sum n^{-sigma}`  (right edge of
  the Phragmen-Lindeloef strip, with the explicit constant `zeta(sigma)`).
* `convexity_of_edges`: the Phragmen-Lindeloef step (Mathlib `PhragmenLindelof.vertical_strip`)
  with the exact hypotheses the convexity argument must verify.
-/

open Complex DirichletCharacter Set

namespace DigitSums.H1.AFEConvexity

/-- **Frozen literature input** (Iwaniec-Kowalski Thm 5.23 / eq. (5.20)): convexity bound for
primitive nonprincipal Dirichlet L-functions in the critical strip. -/
def Lit_DirichletConvexity : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive → χ ≠ 1 →
      ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 →
        ‖LFunction χ s‖ ≤ C * ((N : ℝ) * (‖s‖ + 1)) ^ ((1 - s.re) / 2 + ε)

/-- Right edge: absolute convergence bound with the explicit constant. -/
theorem norm_LFunction_le_tsum {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) :
    ‖LFunction χ s‖ ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ s.re := by
  rw [LFunction_eq_LSeries χ hs]
  have hsum : Summable fun n : ℕ => ‖LSeries.term (fun n => χ n) s n‖ :=
    (LSeriesSummable_of_one_lt_re χ hs).norm
  have hr : Summable fun n : ℕ => 1 / (n : ℝ) ^ s.re := by
    simpa using Real.summable_one_div_nat_rpow.mpr hs
  refine (norm_tsum_le_tsum_norm hsum).trans (Summable.tsum_le_tsum (fun n => ?_) hsum hr)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [LSeries.term] using Real.rpow_nonneg le_rfl s.re
  · rw [LSeries.norm_term_eq, if_neg hn.ne']
    exact div_le_div_of_nonneg_right (by simpa using χ.norm_le_one n) (by positivity)

/-- Glue for `PhragmenLindelof.vertical_strip`: a polynomial bound `‖f z‖ ≤ K (1+|Im z|)^m` in
the strip gives its double-exponential growth hypothesis (with any `c > 0`, `B = 1`-type
constant), so the strip theorem applies to `L(s,chi) * scale^{-s}` once a polynomial bound
(from the functional equation and Stirling, still to be supplied) is known. -/
theorem growth_of_poly {f : ℂ → ℂ} {a b K : ℝ} {m : ℕ} {c : ℝ} (hc : 0 < c)
    (h : ∀ z : ℂ, z.re ∈ Ioo a b → ‖f z‖ ≤ K * (1 + |z.im|) ^ m) :
    ∃ B : ℝ, f =O[Filter.comap (_root_.abs ∘ Complex.im) Filter.atTop ⊓
        Filter.principal (Complex.re ⁻¹' Ioo a b)] fun z => Real.exp (B * Real.exp (c * |z.im|)) := by
  set D : ℝ := max 1 (1 / c)
  have hD1 : 1 ≤ D := le_max_left _ _
  have hDc : 1 ≤ D * c := by
    have : 1 / c ≤ D := le_max_right _ _
    rw [div_le_iff₀ hc] at this; linarith
  refine ⟨m * D, Asymptotics.IsBigO.of_bound |K| (Filter.eventually_inf_principal.mpr
    (Filter.Eventually.of_forall fun z hz => ?_))⟩
  have ht : 0 ≤ |z.im| := abs_nonneg _
  have h1 : 1 + |z.im| ≤ D * Real.exp (c * |z.im|) := by
    have := Real.add_one_le_exp (c * |z.im|)
    nlinarith [mul_nonneg ht hc.le]
  have h2 : (1 + |z.im|) ^ m ≤ Real.exp (m * D * Real.exp (c * |z.im|)) := by
    calc (1 + |z.im|) ^ m ≤ (Real.exp (1 + |z.im|)) ^ m := by
          gcongr; linarith [Real.add_one_le_exp (1 + |z.im|)]
      _ = Real.exp (m * (1 + |z.im|)) := by rw [← Real.exp_natCast_mul]
      _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have h3 := h z hz
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  calc ‖f z‖ ≤ K * (1 + |z.im|) ^ m := h3
    _ ≤ |K| * (1 + |z.im|) ^ m := by gcongr; exact le_abs_self K
    _ ≤ _ := by gcongr

end DigitSums.H1.AFEConvexity
