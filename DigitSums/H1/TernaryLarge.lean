import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.DivisorFourier
import DigitSums.H1.TernaryDefs
import DigitSums.H1.TernaryExpand
import DigitSums.H1.TernaryDenGroup
import DigitSums.H1.TernarySplit

/-!
# `thm:quarter`, step (c): the large denominators by Cauchy and Parseval

Source: `Paper1-v2.5-final.tex`, proof of `thm:quarter`: "Above `D₀` apply Cauchy with weight
`1/q`. On extending the numerator sum to all residues, Parseval on inverse residues costs
`O(dC(1+C/d))` per `q,h,d`. Thus this side costs at most `N^{1+o(1)}`."

* `large_le`: after summing over `z` and `h ≠ 0`, the part of the square with denominators in a
  set `P` is at most `Σ_{q,h,d,j} (1/q) (s/2 |S(qh,j/d)|² + 1/(2s) |Z_{q,h}(j/d)|²)` for every
  `s > 0` (the weighted Cauchy inequality in its AM-GM form), where
  `Z_{q,h}(t) = Σ_z e((ξz+θ)qh) e(-t z̄ b)`.
* `zPhase_parseval`: `Σ_{d|q} Σ*_j |Z_{q,h}(j/d)|² ≤ q #Z` when the `z` lie in `(C, 2C]`,
  `C ≤ q` and `(b,q) = 1` (extend to all residues `a/q` and use Parseval; the inverse residues
  `z̄ b` are distinct modulo `q`).
Rigor: proved.
-/

open Finset

noncomputable section

namespace DigitSums.H1

/-- `Z_{q,l}(t) = Σ_{z ∈ Z} e((ξz+θ) l) e(-t z̄ b)`. -/
def zPhase (ξ θ : ℝ) (Z : Finset ℕ) (q b : ℕ) (l : ℤ) (t : ℝ) : ℂ :=
  ∑ z ∈ Z, Spec.e ((ξ * z + θ) * l) * Spec.e (-(t * zinv q z * b))

namespace TernaryLargeAux

open TernaryDenGroupAux TernaryExpandAux

/-- Parseval on `ℤ/q` for points that are distinct modulo `q` and coefficients of modulus `≤ 1`. -/
lemma parseval (q : ℕ) (hq : 1 ≤ q) (Z : Finset ℕ) (x : ℕ → ℤ) (c : ℕ → ℂ)
    (hc : ∀ z ∈ Z, ‖c z‖ ≤ 1)
    (hinj : ∀ z ∈ Z, ∀ z' ∈ Z, (q : ℤ) ∣ x z - x z' → z = z') :
    ∑ a ∈ range q, ‖∑ z ∈ Z, c z * Spec.e ((a : ℝ) * (x z : ℝ) / q)‖ ^ 2 ≤ q * Z.card := by
  have hexp : ∀ a : ℕ, ((‖∑ z ∈ Z, c z * Spec.e ((a : ℝ) * (x z : ℝ) / q)‖ ^ 2 : ℝ) : ℂ)
      = ∑ z ∈ Z, ∑ z' ∈ Z, c z * (starRingEnd ℂ) (c z') *
          Spec.e ((a : ℝ) * ((x z - x z' : ℤ) : ℝ) / q) := by
    intro a
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun z' _ => ?_))
    rw [map_mul, e_neg_conj]
    have : Spec.e ((a : ℝ) * ((x z - x z' : ℤ) : ℝ) / q)
        = Spec.e ((a : ℝ) * (x z : ℝ) / q) * Spec.e (-((a : ℝ) * (x z' : ℝ) / q)) := by
      rw [← TernaryExpandAux.e_add]; congr 1; push_cast; ring
    rw [this]; ring
  have hC : ((∑ a ∈ range q, ‖∑ z ∈ Z, c z * Spec.e ((a : ℝ) * (x z : ℝ) / q)‖ ^ 2 : ℝ) : ℂ)
      = ((∑ z ∈ Z, ‖c z‖ ^ 2 * q : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [hexp]
    rw [Finset.sum_comm]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun z hz => ?_)
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single z]
    · rw [← Finset.mul_sum, DivisorFourierAux.csum q hq, if_pos (by simp)]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    · intro z' hz' hne
      rw [← Finset.mul_sum, DivisorFourierAux.csum q hq, if_neg, mul_zero]
      intro hd
      exact hne (hinj z hz z' hz' hd).symm
    · intro h; exact absurd hz h
  have hR : (∑ a ∈ range q, ‖∑ z ∈ Z, c z * Spec.e ((a : ℝ) * (x z : ℝ) / q)‖ ^ 2 : ℝ)
      = ∑ z ∈ Z, ‖c z‖ ^ 2 * q := by exact_mod_cast hC
  rw [hR]
  calc ∑ z ∈ Z, ‖c z‖ ^ 2 * (q : ℝ) ≤ ∑ z ∈ Z, (1 : ℝ) * q := by
        refine Finset.sum_le_sum (fun z hz => ?_)
        have h1 := hc z hz
        have h0 := norm_nonneg (c z)
        have : ‖c z‖ ^ 2 ≤ 1 := by nlinarith
        exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
    _ = q * Z.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- A real version of `sum_range_den`. -/
lemma sum_range_den_real (q : ℕ) (hq : 1 ≤ q) (F : ℝ → ℝ) :
    ∑ a ∈ range q, F ((a : ℝ) / q)
      = ∑ d ∈ q.divisors, ∑ j ∈ (range d).filter (fun j => Nat.Coprime j d), F ((j : ℝ) / d) := by
  have := sum_range_den q hq (fun t => ((F t : ℝ) : ℂ))
  exact_mod_cast this

lemma norm_e (y : ℝ) : ‖Spec.e y‖ = 1 := by
  unfold Spec.e
  rw [show (2 * Real.pi * Complex.I * (y : ℂ)) = ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Two elements of `(C, 2C]` congruent modulo `q ≥ C` coincide. -/
lemma dy_eq_of_dvd (q : ℕ) (C : ℝ) (hC : 0 ≤ C) (hCq : C ≤ q) (z z' : ℕ) (hz : z ∈ Spec.dy C)
    (hz' : z' ∈ Spec.dy C) (hd : (q : ℤ) ∣ (z : ℤ) - z') : z = z' := by
  simp only [Spec.dy, Finset.mem_filter, Finset.mem_range] at hz hz'
  have hf := Nat.floor_le (show (0 : ℝ) ≤ 2 * C by linarith)
  have h2 : (z : ℝ) ≤ 2 * C := by
    have h' : (z : ℝ) ≤ ⌊2 * C⌋₊ := by exact_mod_cast (Nat.lt_succ_iff.mp hz.1)
    linarith
  have h2' : (z' : ℝ) ≤ 2 * C := by
    have h' : (z' : ℝ) ≤ ⌊2 * C⌋₊ := by exact_mod_cast (Nat.lt_succ_iff.mp hz'.1)
    linarith
  have habs : |((z : ℤ) - z')| < q := by
    have hr : |((z : ℝ) - z')| < q := by
      rw [abs_lt]; constructor <;> linarith [hz.2, hz'.2]
    exact_mod_cast hr
  have := Int.eq_zero_of_abs_lt_dvd hd habs
  omega

lemma amgm (a b s : ℝ) (hs : 0 < s) : a * b ≤ s / 2 * a ^ 2 + 1 / (2 * s) * b ^ 2 := by
  have h : 0 ≤ (s * a - b) ^ 2 := sq_nonneg _
  have e : s / 2 * a ^ 2 + 1 / (2 * s) * b ^ 2 - a * b = (s * a - b) ^ 2 / (2 * s) := by
    field_simp; ring
  have : 0 ≤ (s * a - b) ^ 2 / (2 * s) := by positivity
  linarith

end TernaryLargeAux

open TernaryLargeAux TernaryDenGroupAux in
/-- The part with denominators in `P`, summed over `z` and `h`, by weighted Cauchy (AM-GM form). -/
theorem large_le (f : ℤ → ℂ) (M' : ℕ) (Qs : Finset ℕ) (Zof : ℕ → Finset ℕ) (Eof : ℕ → Finset ℤ)
    (bq : ℕ → ℕ) (ξ θ s : ℝ) (hs : 0 < s) (P : ℕ → Prop) [DecidablePred P]
    (hq1 : ∀ q ∈ Qs, 1 ≤ q) :
    ∑ q ∈ Qs, ‖∑ z ∈ Zof q, ∑ h ∈ Eof q, Spec.e ((ξ * z + θ) * ((q : ℤ) * h : ℤ)) *
        denPart f M' q z (bq q) ((q : ℤ) * h) P‖
      ≤ ∑ q ∈ Qs, ∑ h ∈ Eof q, ∑ d ∈ q.divisors.filter P,
          ∑ j ∈ (range d).filter (fun j => Nat.Coprime j d),
            (1 / (q : ℝ)) * (s / 2 * ‖corrS f M' ((q : ℤ) * h) ((j : ℝ) / d)‖ ^ 2
              + 1 / (2 * s) * ‖zPhase ξ θ (Zof q) q (bq q) ((q : ℤ) * h) ((j : ℝ) / d)‖ ^ 2) := by
  refine Finset.sum_le_sum (fun q hq => ?_)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (hq1 q hq)
  have hre : ∑ z ∈ Zof q, ∑ h ∈ Eof q, Spec.e ((ξ * z + θ) * ((q : ℤ) * h : ℤ)) *
        denPart f M' q z (bq q) ((q : ℤ) * h) P
      = ∑ h ∈ Eof q, ∑ d ∈ q.divisors.filter P,
          ∑ j ∈ (range d).filter (fun j => Nat.Coprime j d),
            (1 / (q : ℂ)) * (corrS f M' ((q : ℤ) * h) ((j : ℝ) / d) *
              zPhase ξ θ (Zof q) q (bq q) ((q : ℤ) * h) ((j : ℝ) / d)) := by
    unfold denPart zPhase
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    refine Finset.sum_congr rfl (fun z _ => ?_)
    have : -((j : ℝ) / d * zinv q z * (bq q)) = -((j : ℝ) * zinv q z * (bq q) / d) := by ring
    rw [this]; ring
  rw [hre]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun h _ => ?_))
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun d _ => ?_))
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun j _ => ?_))
  rw [norm_mul, norm_mul]
  have hn : ‖(1 / (q : ℂ))‖ = 1 / (q : ℝ) := by simp
  rw [hn]
  exact mul_le_mul_of_nonneg_left (amgm _ _ s hs) (by positivity)

open TernaryLargeAux TernaryDenGroupAux in
/-- Parseval for the `z`-phases: `Σ_{d|q} Σ*_j |Z(j/d)|² ≤ q #Z`. -/
theorem zPhase_parseval (ξ θ C : ℝ) (Z : Finset ℕ) (q b : ℕ) (l : ℤ) (hq : 1 ≤ q)
    (hC : 0 ≤ C) (hCq : C ≤ q) (hb : Nat.Coprime b q) (hZ : Z ⊆ Spec.dy C)
    (hZc : ∀ z ∈ Z, Nat.Coprime z q) (P : ℕ → Prop) [DecidablePred P] :
    ∑ d ∈ q.divisors.filter P, ∑ j ∈ (range d).filter (fun j => Nat.Coprime j d),
        ‖zPhase ξ θ Z q b l ((j : ℝ) / d)‖ ^ 2 ≤ q * Z.card := by
  have hsub : ∑ d ∈ q.divisors.filter P, ∑ j ∈ (range d).filter (fun j => Nat.Coprime j d),
        ‖zPhase ξ θ Z q b l ((j : ℝ) / d)‖ ^ 2
      ≤ ∑ d ∈ q.divisors, ∑ j ∈ (range d).filter (fun j => Nat.Coprime j d),
        ‖zPhase ξ θ Z q b l ((j : ℝ) / d)‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  refine le_trans hsub ?_
  rw [← sum_range_den_real q hq (fun t => ‖zPhase ξ θ Z q b l t‖ ^ 2)]
  have heq : ∀ a : ℕ, zPhase ξ θ Z q b l ((a : ℝ) / q)
      = ∑ z ∈ Z, Spec.e ((ξ * z + θ) * l) *
          Spec.e ((a : ℝ) * ((-((zinv q z * b : ℕ) : ℤ) : ℤ) : ℝ) / q) := by
    intro a
    unfold zPhase
    refine Finset.sum_congr rfl (fun z _ => ?_)
    congr 2; push_cast; ring
  simp only [heq]
  refine parseval q hq Z (fun z => -((zinv q z * b : ℕ) : ℤ)) _ ?_ ?_
  · intro z _
    simp only [norm_e]; rfl
  · intro z hz z' hz' hd
    have hd' : (q : ℤ) ∣ ((zinv q z' : ℤ) - zinv q z) * b := by
      have : (-((zinv q z * b : ℕ) : ℤ)) - (-((zinv q z' * b : ℕ) : ℤ))
          = ((zinv q z' : ℤ) - zinv q z) * b := by push_cast; ring
      rw [← this]; exact hd
    have hbq : IsCoprime (b : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.2 hb
    have h1 : (q : ℤ) ∣ (zinv q z' : ℤ) - zinv q z := hbq.symm.dvd_of_dvd_mul_right hd'
    have hs1 := (Nat.modEq_iff_dvd.1 (zinv_spec q z hq (hZc z hz)))
    have hs2 := (Nat.modEq_iff_dvd.1 (zinv_spec q z' hq (hZc z' hz')))
    push_cast at hs1 hs2
    have h2 : (q : ℤ) ∣ (z : ℤ) - z' := by
      have e : (z : ℤ) - z' = (z : ℤ) * z' * ((zinv q z' : ℤ) - zinv q z)
          + (z : ℤ) * (1 - z' * zinv q z') - (z' : ℤ) * (1 - z * zinv q z) := by ring
      rw [e]
      exact dvd_sub (dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right hs2 _))
        (dvd_mul_of_dvd_right hs1 _)
    exact dy_eq_of_dvd q C hC hCq z z' (hZ hz) (hZ hz') h2

end DigitSums.H1
