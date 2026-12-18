import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.DivisorFourier
import DigitSums.H1.TernaryDefs
import DigitSums.H1.TernaryExpand
import DigitSums.H1.TernaryDenGroup

/-!
# `thm:quarter`, step (c): diagonal, small and large denominators

Source: `Paper1-v2.5-final.tex`, proof of `thm:quarter`: "The diagonal costs `O(QCK N^{o(1)})`.
Writing the difference as `qh`, additive orthogonality gives for the rest … For `d ≤ D₀` …
Above `D₀` …".

For one modulus `q` and one `z` coprime to `q`, the square `|coreInner|²` splits exactly as
* the diagonal `h = 0`, which is `Σ_{w : q | zw - b} |g(w)|²`, plus
* for `h ≠ 0`, the part with reduced denominators `d ≤ D₀` plus the part with `d > D₀`.

The diagonal summed over `z ∼ C` is at most `Σ_w |g(w)|²` when `C ≤ q` and `(b,q) = 1`, since
the `z` in one shell with `zw ≡ b (mod q)` are congruent modulo `q` and differ by less than `q`.
Rigor: proved.
-/

open Finset

noncomputable section

namespace DigitSums.H1

/-- `(1/q) Σ_{d | q, P d} Σ*_{j<d} e(-j z̄ b/d) S(l, j/d)`. -/
def denPart (f : ℤ → ℂ) (M' q z b : ℕ) (l : ℤ) (P : ℕ → Prop) [DecidablePred P] : ℂ :=
  (1 / (q : ℂ)) * ∑ d ∈ q.divisors.filter P, ∑ j ∈ (range d).filter (fun j => Nat.Coprime j d),
    Spec.e (-((j : ℝ) * zinv q z * b / d)) * corrS f M' l ((j : ℝ) / d)

namespace TernarySplitAux

open TernaryDenGroupAux TernaryExpandAux

lemma inner_den (f : ℤ → ℂ) (M' q z b : ℕ) (hq : 1 ≤ q) (hz : Nat.Coprime z q) (l : ℤ) :
    ∑ a ∈ range q, Spec.e (-((a : ℝ) * b / q)) * corrS f M' l ((a : ℝ) * z / q)
      = ∑ d ∈ q.divisors, ∑ j ∈ (range d).filter (fun j => Nat.Coprime j d),
          Spec.e (-((j : ℝ) * zinv q z * b / d)) * corrS f M' l ((j : ℝ) / d) := by
  rw [subst_inv q z b hq hz _ (fun t n => corrS_periodic _ _ _ t n)]
  have := sum_range_den q hq (fun t => Spec.e (-(t * zinv q z * b)) * corrS f M' l t)
  convert this using 2 with a _ d _
  · congr 2; ring
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 2; ring

lemma e_zero : Spec.e 0 = 1 := by unfold Spec.e; simp

lemma diag_eq (f : ℤ → ℂ) (M' q z b : ℕ) (hq : 1 ≤ q) :
    (1 / (q : ℂ)) * ∑ a ∈ range q, Spec.e (-((a : ℝ) * b / q)) *
        corrS f M' ((q : ℤ) * 0) ((a : ℝ) * z / q)
      = ∑ w ∈ Icc (1 : ℤ) M', if (q : ℤ) ∣ (z : ℤ) * w - b then ((‖f w‖ ^ 2 : ℝ) : ℂ) else 0 := by
  have h0 := ortho q hq z b (Icc (1 : ℤ) M') (fun w => f w * (starRingEnd ℂ) (f w))
  have hn : ∀ w, ((‖f w‖ ^ 2 : ℝ) : ℂ) = f w * (starRingEnd ℂ) (f w) := by
    intro w; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [hn]
  rw [h0]
  congr 1
  refine Finset.sum_congr rfl (fun a _ => ?_)
  congr 1
  unfold corrS
  refine Finset.sum_congr rfl (fun w _ => ?_)
  simp

/-- Two `z` in `(C, 2C]` with `zw ≡ b (mod q)`, `(b,q) = 1` and `C ≤ q` coincide. -/
lemma diag_card (q b : ℕ) (C : ℝ) (hC : 0 ≤ C) (hCq : C ≤ q) (hb : Nat.Coprime b q) (w : ℤ) :
    ((Spec.dy C).filter (fun z : ℕ => (q : ℤ) ∣ (z : ℤ) * w - b)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro z hz z' hz'
  simp only [Finset.mem_filter, Spec.dy, Finset.mem_range] at hz hz'
  obtain ⟨⟨hz1, hz2⟩, hdz⟩ := hz
  obtain ⟨⟨hz1', hz2'⟩, hdz'⟩ := hz'
  have hbq : IsCoprime (b : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.2 hb
  have hwq : IsCoprime w (q : ℤ) := by
    obtain ⟨k, hk⟩ := hdz
    obtain ⟨u, v, huv⟩ := hbq
    refine ⟨u * z, v - u * k, ?_⟩
    have hb' : (b : ℤ) = z * w - q * k := by linarith
    rw [hb'] at huv; linarith
  have hd : (q : ℤ) ∣ ((z : ℤ) - z') * w := by
    have := dvd_sub hdz hdz'; convert this using 1; ring
  have hd' : (q : ℤ) ∣ (z : ℤ) - z' := hwq.symm.dvd_of_dvd_mul_right hd
  have h2 : (z : ℝ) ≤ 2 * C := by
    have := Nat.floor_le (show (0 : ℝ) ≤ 2 * C by linarith)
    have h' : (z : ℝ) ≤ ⌊2 * C⌋₊ := by exact_mod_cast (Nat.lt_succ_iff.mp hz1)
    linarith
  have h2' : (z' : ℝ) ≤ 2 * C := by
    have := Nat.floor_le (show (0 : ℝ) ≤ 2 * C by linarith)
    have h' : (z' : ℝ) ≤ ⌊2 * C⌋₊ := by exact_mod_cast (Nat.lt_succ_iff.mp hz1')
    linarith
  have habs : |((z : ℤ) - z')| < q := by
    have hr : |((z : ℝ) - z')| < q := by
      rw [abs_lt]; constructor <;> linarith
    exact_mod_cast hr
  have := Int.eq_zero_of_abs_lt_dvd hd' habs
  omega

end TernarySplitAux

open TernarySplitAux TernaryExpandAux in
/-- The exact split of `|coreInner|²` into the diagonal, the denominators `d ≤ D₀` and the
denominators `d > D₀`. -/
theorem coreInner_sq_split (ψ : ℝ → ℝ) (W ξ θ A D0 : ℝ) (v : ℕ → ℂ) (q z b : ℕ) (hq : 1 ≤ q)
    (hz : Nat.Coprime z q) :
    (((‖coreInner ψ W ξ θ A v q z b‖ ^ 2 : ℝ)) : ℂ)
      = (∑ w ∈ Icc (1 : ℤ) ⌊8 * W⌋₊, if (q : ℤ) ∣ (z : ℤ) * w - b then
            ((‖gT ψ W A v ⌊8 * W⌋₊ w‖ ^ 2 : ℝ) : ℂ) else 0)
        + ∑ h ∈ (Icc (-((⌊8 * W⌋₊ / q : ℕ) : ℤ)) ((⌊8 * W⌋₊ / q : ℕ) : ℤ)).erase 0,
            Spec.e ((ξ * z + θ) * ((q : ℤ) * h : ℤ)) *
              (denPart (gT ψ W A v ⌊8 * W⌋₊) ⌊8 * W⌋₊ q z b ((q : ℤ) * h) (fun d => (d : ℝ) ≤ D0)
               + denPart (gT ψ W A v ⌊8 * W⌋₊) ⌊8 * W⌋₊ q z b ((q : ℤ) * h)
                  (fun d => ¬ (d : ℝ) ≤ D0)) := by
  rw [coreInner_sq ψ W ξ θ A v q z b hq hz]
  have hmem : (0 : ℤ) ∈ Icc (-((⌊8 * W⌋₊ / q : ℕ) : ℤ)) ((⌊8 * W⌋₊ / q : ℕ) : ℤ) := by
    have : (0 : ℤ) ≤ ((⌊8 * W⌋₊ / q : ℕ) : ℤ) := Int.natCast_nonneg _
    rw [Finset.mem_Icc]; constructor <;> linarith
  rw [← Finset.add_sum_erase _ _ hmem]
  congr 1
  · have : Spec.e ((ξ * z + θ) * (((q : ℤ) * 0 : ℤ) : ℝ)) = 1 := by simp [e_zero]
    rw [this, one_mul, diag_eq _ _ q z b hq]
  · refine Finset.sum_congr rfl (fun h _ => ?_)
    congr 1
    unfold denPart
    rw [← mul_add, inner_den _ _ q z b hq hz, Finset.sum_filter_add_sum_filter_not]

open TernarySplitAux in
/-- The diagonal summed over `z ∼ C` coprime to `q`. -/
theorem diag_sum_le (q b : ℕ) (C : ℝ) (hC : 0 ≤ C) (hCq : C ≤ q) (hb : Nat.Coprime b q) (M' : ℕ)
    (F : ℤ → ℝ) (hF : ∀ w, 0 ≤ F w) :
    ∑ z ∈ (Spec.dy C).filter (fun z => Nat.Coprime z q),
        ∑ w ∈ Icc (1 : ℤ) M', (if (q : ℤ) ∣ (z : ℤ) * w - b then F w else 0)
      ≤ ∑ w ∈ Icc (1 : ℤ) M', F w := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun w _ => ?_)
  rw [← Finset.sum_filter]
  have hc : ((Spec.dy C).filter (fun z => Nat.Coprime z q)).filter
      (fun z : ℕ => (q : ℤ) ∣ (z : ℤ) * w - b) ⊆ (Spec.dy C).filter (fun z : ℕ => (q : ℤ) ∣ (z : ℤ) * w - b) := by
    intro z hz; simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1.1, hz.2⟩
  have hcard := le_trans (Finset.card_le_card hc) (diag_card q b C hC hCq hb w)
  rw [Finset.sum_const, nsmul_eq_mul]
  have : ((((Spec.dy C).filter (fun z => Nat.Coprime z q)).filter
      (fun z : ℕ => (q : ℤ) ∣ (z : ℤ) * w - b)).card : ℝ) ≤ 1 := by exact_mod_cast hcard
  nlinarith [hF w]

end DigitSums.H1
