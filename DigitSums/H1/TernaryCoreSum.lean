import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.TernaryDefs
import DigitSums.H1.TernaryExpand
import DigitSums.H1.TernarySplit
import DigitSums.H1.TernaryLarge

/-!
# The second moment of `coreInner` over `q ∼ Q`, `z ∼ C`, split into three parts

Source: `Paper1-v2.5-final.tex`, proof of `thm:quarter`: after Cauchy in `q, z`, the square
`Σ_{q,z} |Σ_w …|²` is the diagonal plus the `d ≤ D₀` and `d > D₀` parts of the shifted
correlations (`coreInner_sq_split`). This node sums that identity over `z`, takes real parts,
and bounds the diagonal by `diag_sum_le`. It also defines the variance `V` of (Q2).

Rigor: [Formal] (Lean, fully proved).
-/

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

/-- The `z`-range for modulus `q`: `z ∼ C`, `(z, q) = 1`. -/
def zRange (C : ℝ) (q : ℕ) : Finset ℕ := (Spec.dy C).filter (fun z => Nat.Coprime z q)

/-- The `h`-range for modulus `q`: `0 < |h| ≤ ⌊8W⌋/q`. -/
def hRange (W : ℝ) (q : ℕ) : Finset ℤ :=
  (Icc (-((⌊8 * W⌋₊ / q : ℕ) : ℤ)) ((⌊8 * W⌋₊ / q : ℕ) : ℤ)).erase 0

/-- The variance `V` of (Q2): `Σ_{q∼Q} q⁻¹ Σ_{0<|h|} Σ_{d|q, d>D₀} Σ*_{j mod d} |S(qh, j/d)|²`,
for `g = gT ψ W A v` on `1 ≤ w ≤ ⌊8W⌋`. -/
def Vsum (ψ : ℝ → ℝ) (A W Q D0 : ℝ) (v : ℕ → ℂ) : ℝ :=
  ∑ q ∈ Spec.dyadic Q, ∑ h ∈ hRange W q,
    ∑ d ∈ q.divisors.filter (fun d : ℕ => ¬ (d : ℝ) ≤ D0),
      ∑ j ∈ (range d).filter (fun j => Nat.Coprime j d),
        (1 / (q : ℝ)) * ‖corrS (gT ψ W A v ⌊8 * W⌋₊) ⌊8 * W⌋₊ ((q : ℤ) * h) ((j : ℝ) / d)‖ ^ 2

namespace TernaryCoreSumAux

lemma mem_dyadic_ge (Q : ℝ) (hQ : 0 ≤ Q) (q : ℕ) (hq : q ∈ Spec.dyadic Q) : Q < q ∧ 1 ≤ q := by
  unfold Spec.dyadic at hq
  rw [Finset.mem_Ioc] at hq
  refine ⟨(Nat.floor_lt hQ).1 hq.1, ?_⟩
  omega

end TernaryCoreSumAux

open TernaryCoreSumAux in
/-- The square summed over `q ∼ Q`, `z ∼ C`: diagonal, plus the two denominator ranges. -/
theorem sumsq_split (ψ : ℝ → ℝ) (W ξ θ A D0 C Q : ℝ) (v : ℕ → ℂ) (bq : ℕ → ℕ) (hC : 0 ≤ C)
    (hCQ : C ≤ Q) (hb : ∀ q, Nat.Coprime (bq q) q) :
    ∑ q ∈ Spec.dyadic Q, ∑ z ∈ zRange C q, ‖coreInner ψ W ξ θ A v q z (bq q)‖ ^ 2 ≤
      ∑ q ∈ Spec.dyadic Q, ∑ w ∈ Icc (1 : ℤ) ⌊8 * W⌋₊, ‖gT ψ W A v ⌊8 * W⌋₊ w‖ ^ 2
      + ∑ q ∈ Spec.dyadic Q, ∑ h ∈ hRange W q, ‖∑ z ∈ zRange C q,
          Spec.e ((ξ * z + θ) * ((q : ℤ) * h : ℤ)) *
            denPart (gT ψ W A v ⌊8 * W⌋₊) ⌊8 * W⌋₊ q z (bq q) ((q : ℤ) * h)
              (fun d => (d : ℝ) ≤ D0)‖
      + ∑ q ∈ Spec.dyadic Q, ‖∑ z ∈ zRange C q, ∑ h ∈ hRange W q,
          Spec.e ((ξ * z + θ) * ((q : ℤ) * h : ℤ)) *
            denPart (gT ψ W A v ⌊8 * W⌋₊) ⌊8 * W⌋₊ q z (bq q) ((q : ℤ) * h)
              (fun d => ¬ (d : ℝ) ≤ D0)‖ := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q hq
  obtain ⟨hQq, hq1⟩ := mem_dyadic_ge Q (le_trans hC hCQ) q hq
  have hCq : C ≤ q := le_trans hCQ hQq.le
  set f := gT ψ W A v ⌊8 * W⌋₊
  set M' := ⌊8 * W⌋₊
  set b := bq q
  -- the identity, summed over `z`
  have hsplit : ∀ z ∈ zRange C q, ((‖coreInner ψ W ξ θ A v q z b‖ ^ 2 : ℝ) : ℂ) =
      (∑ w ∈ Icc (1 : ℤ) M', if (q : ℤ) ∣ (z : ℤ) * w - b then ((‖f w‖ ^ 2 : ℝ) : ℂ) else 0)
      + (∑ h ∈ hRange W q, Spec.e ((ξ * z + θ) * ((q : ℤ) * h : ℤ)) *
          denPart f M' q z b ((q : ℤ) * h) (fun d => (d : ℝ) ≤ D0))
      + ∑ h ∈ hRange W q, Spec.e ((ξ * z + θ) * ((q : ℤ) * h : ℤ)) *
          denPart f M' q z b ((q : ℤ) * h) (fun d => ¬ (d : ℝ) ≤ D0) := by
    intro z hz
    have hzc : Nat.Coprime z q := (Finset.mem_filter.1 hz).2
    rw [coreInner_sq_split ψ W ξ θ A D0 v q z b hq1 hzc, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    unfold hRange
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [mul_add]
  have hre : ∑ z ∈ zRange C q, ‖coreInner ψ W ξ θ A v q z b‖ ^ 2 =
      (∑ z ∈ zRange C q, ((‖coreInner ψ W ξ θ A v q z b‖ ^ 2 : ℝ) : ℂ)).re := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl (fun z _ => (Complex.ofReal_re _).symm)
  rw [hre, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Complex.add_re, Complex.add_re]
  have hdiag : (∑ z ∈ zRange C q, ∑ w ∈ Icc (1 : ℤ) M',
      if (q : ℤ) ∣ (z : ℤ) * w - b then ((‖f w‖ ^ 2 : ℝ) : ℂ) else 0).re ≤
      ∑ w ∈ Icc (1 : ℤ) M', ‖f w‖ ^ 2 := by
    have : (∑ z ∈ zRange C q, ∑ w ∈ Icc (1 : ℤ) M',
        if (q : ℤ) ∣ (z : ℤ) * w - b then ((‖f w‖ ^ 2 : ℝ) : ℂ) else 0).re =
        ∑ z ∈ zRange C q, ∑ w ∈ Icc (1 : ℤ) M',
          (if (q : ℤ) ∣ (z : ℤ) * w - b then ‖f w‖ ^ 2 else 0) := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      split_ifs <;> simp only [Complex.ofReal_re, Complex.zero_re]
    rw [this]
    exact diag_sum_le q b C hC hCq (hb q) M' (fun w => ‖f w‖ ^ 2) (fun w => sq_nonneg _)
  have hsmall : (∑ z ∈ zRange C q, ∑ h ∈ hRange W q, Spec.e ((ξ * z + θ) * ((q : ℤ) * h : ℤ)) *
      denPart f M' q z b ((q : ℤ) * h) (fun d => (d : ℝ) ≤ D0)).re ≤
      ∑ h ∈ hRange W q, ‖∑ z ∈ zRange C q, Spec.e ((ξ * z + θ) * ((q : ℤ) * h : ℤ)) *
        denPart f M' q z b ((q : ℤ) * h) (fun d => (d : ℝ) ≤ D0)‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [Finset.sum_comm]
    exact norm_sum_le _ _
  have hlarge := Complex.re_le_norm (∑ z ∈ zRange C q, ∑ h ∈ hRange W q,
      Spec.e ((ξ * z + θ) * ((q : ℤ) * h : ℤ)) *
        denPart f M' q z b ((q : ℤ) * h) (fun d => ¬ (d : ℝ) ≤ D0))
  linarith

open TernaryCoreSumAux in
/-- The `d > D₀` part: Cauchy with weight `1/q` and Parseval on inverse residues give
`≤ (s/2) V + (1/2s) Σ_q #h #z`. -/
theorem large_total (ψ : ℝ → ℝ) (W ξ θ A D0 C Q s : ℝ) (v : ℕ → ℂ) (bq : ℕ → ℕ) (hs : 0 < s)
    (hC : 0 ≤ C) (hCQ : C ≤ Q) (hb : ∀ q, Nat.Coprime (bq q) q) :
    ∑ q ∈ Spec.dyadic Q, ‖∑ z ∈ zRange C q, ∑ h ∈ hRange W q,
        Spec.e ((ξ * z + θ) * ((q : ℤ) * h : ℤ)) *
          denPart (gT ψ W A v ⌊8 * W⌋₊) ⌊8 * W⌋₊ q z (bq q) ((q : ℤ) * h)
            (fun d => ¬ (d : ℝ) ≤ D0)‖
      ≤ s / 2 * Vsum ψ A W Q D0 v +
        1 / (2 * s) * ∑ q ∈ Spec.dyadic Q, ((hRange W q).card : ℝ) * (zRange C q).card := by
  have hq1 : ∀ q ∈ Spec.dyadic Q, 1 ≤ q := fun q hq => (mem_dyadic_ge Q (le_trans hC hCQ) q hq).2
  refine (large_le (gT ψ W A v ⌊8 * W⌋₊) ⌊8 * W⌋₊ (Spec.dyadic Q) (zRange C) (hRange W) bq ξ θ s
    hs (fun d => ¬ (d : ℝ) ≤ D0) hq1).trans ?_
  unfold Vsum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q hq
  obtain ⟨hQq, hq1'⟩ := mem_dyadic_ge Q (le_trans hC hCQ) q hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1'
  set X : ℤ → ℕ → ℕ → ℝ := fun h d j =>
    ‖corrS (gT ψ W A v ⌊8 * W⌋₊) ⌊8 * W⌋₊ ((q : ℤ) * h) ((j : ℝ) / d)‖ ^ 2 with hX
  set Y : ℤ → ℕ → ℕ → ℝ := fun h d j =>
    ‖zPhase ξ θ (zRange C q) q (bq q) ((q : ℤ) * h) ((j : ℝ) / d)‖ ^ 2 with hY
  set Ds := q.divisors.filter (fun d : ℕ => ¬ (d : ℝ) ≤ D0)
  have e1 : ∑ h ∈ hRange W q, ∑ d ∈ Ds, ∑ j ∈ (range d).filter (fun j => Nat.Coprime j d),
      (1 / (q : ℝ)) * (s / 2 * X h d j + 1 / (2 * s) * Y h d j)
      = s / 2 * ∑ h ∈ hRange W q, ∑ d ∈ Ds, ∑ j ∈ (range d).filter (fun j => Nat.Coprime j d),
          (1 / (q : ℝ)) * X h d j
        + 1 / (2 * s) * (1 / (q : ℝ)) * ∑ h ∈ hRange W q, ∑ d ∈ Ds,
          ∑ j ∈ (range d).filter (fun j => Nat.Coprime j d), Y h d j := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun d _ =>
      Finset.sum_congr rfl (fun j _ => ?_)))
    ring
  have hYb : ∑ h ∈ hRange W q, ∑ d ∈ Ds, ∑ j ∈ (range d).filter (fun j => Nat.Coprime j d),
      Y h d j ≤ ((hRange W q).card : ℝ) * (q * (zRange C q).card) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro h _
    exact zPhase_parseval ξ θ C (zRange C q) q (bq q) ((q : ℤ) * h) hq1' hC
      (le_trans hCQ hQq.le) (hb q) (Finset.filter_subset _ _)
      (fun z hz => (Finset.mem_filter.1 hz).2) (fun d => ¬ (d : ℝ) ≤ D0)
  rw [e1]
  apply add_le_add le_rfl
  calc 1 / (2 * s) * (1 / (q : ℝ)) * _
      ≤ 1 / (2 * s) * (1 / (q : ℝ)) * (((hRange W q).card : ℝ) * (q * (zRange C q).card)) :=
        mul_le_mul_of_nonneg_left hYb (by positivity)
    _ = 1 / (2 * s) * (((hRange W q).card : ℝ) * (zRange C q).card) := by field_simp

end DigitSums.H1
