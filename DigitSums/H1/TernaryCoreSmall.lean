import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.DiophantineMean
import DigitSums.H1.FreeFactor
import DigitSums.H1.TernaryDefs
import DigitSums.H1.TernaryExpand
import DigitSums.H1.TernarySplit
import DigitSums.H1.TernaryAP
import DigitSums.H1.TernarySmall
import DigitSums.H1.TernaryD3
import DigitSums.H1.TernaryCoreSum

/-!
# The `d ≤ D₀` part of the second moment, reduced to the `D3` sum

Source: `Paper1-v2.5-final.tex`, proof of `thm:quarter`, the `d ≤ D₀` branch: with
`m = ke | q`, the progression sum is `≪ C min(1, (C/m ‖ξ m q h‖)⁻¹)` when `m ≤ L₀`; otherwise
`e > E₀` (as `k ≤ d ≤ D₀` and `D₀ E₀ ≤ L₀`) and the trivial count costs `C/E₀ + 2D₀`. The
divisor multiplicities are bounded by `T ≥ τ(q)`.

Rigor: [Formal] (Lean, fully proved).
-/

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

/-- The bound used for the progression sums: `3(C/m) min(1, (C/m ‖mα‖)⁻¹)` for `m ≤ L₀`,
and `C/m + 2` otherwise. -/
def bndFun (C L0 α : ℝ) (m : ℕ) : ℝ :=
  if (m : ℝ) ≤ L0 then 3 * (C / m) * sawMin (C / m) (m * α) else C / m + 2

namespace TernaryCoreSmallAux

lemma saw_nonneg (J x : ℝ) (hJ : 0 ≤ J) : 0 ≤ sawMin J x := FreeFactorAux.sawMin_nonneg J x hJ

lemma bnd_nonneg (C L0 α : ℝ) (hC : 0 ≤ C) (m : ℕ) : 0 ≤ bndFun C L0 α m := by
  unfold bndFun
  split_ifs
  · have := saw_nonneg (C / m) (m * α) (by positivity)
    positivity
  · positivity

lemma bnd_ap (C L0 α : ℝ) (hC : 0 ≤ C) (hL0C : L0 ≤ C) (m z0 : ℕ) (hm : 1 ≤ m) :
    ‖∑ z ∈ (Spec.dy C).filter (fun z : ℕ => (m : ℤ) ∣ (z : ℤ) - z0), Spec.e (α * z)‖
      ≤ bndFun C L0 α m := by
  unfold bndFun
  split_ifs with h
  · exact ap_sum_saw C m hm (le_trans h hL0C) z0 α
  · exact (ap_sum_le C hC m hm z0 α).1

/-- One term `k · B(ek)`. -/
lemma term_le (q d k e : ℕ) (_hq : q ≠ 0) (hd : d ∈ q.divisors) (hk : k ∈ d.divisors)
    (he : e ∈ q.divisors) (C L0 E0 D0 α : ℝ) (hC : 0 < C) (hE0 : 0 < E0) (hdD : (d : ℝ) ≤ D0)
    (hDE : D0 * E0 ≤ L0) :
    (k : ℝ) * (if Nat.Coprime e k then bndFun C L0 α (e * k) else 0) ≤
      3 * C * (if e * k ∣ q ∧ ((e * k : ℕ) : ℝ) ≤ L0 then
        sawMin (C / (e * k : ℕ)) ((e * k : ℕ) * α) else 0) + (C / E0 + 2 * D0) := by
  have hk1 : 1 ≤ k := Nat.pos_of_mem_divisors hk
  have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
  have hkd : k ≤ d := Nat.divisor_le hk
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have he1R : (1 : ℝ) ≤ e := by exact_mod_cast he1
  have hkD : (k : ℝ) ≤ D0 := le_trans (by exact_mod_cast hkd) hdD
  have hD0 : 0 ≤ D0 := by linarith
  have hR : 0 ≤ C / E0 + 2 * D0 := by positivity
  have hF : 0 ≤ (if e * k ∣ q ∧ ((e * k : ℕ) : ℝ) ≤ L0 then
      sawMin (C / (e * k : ℕ)) ((e * k : ℕ) * α) else 0) := by
    split_ifs
    · exact saw_nonneg _ _ (by positivity)
    · exact le_rfl
  by_cases hc : Nat.Coprime e k
  · rw [if_pos hc]
    have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hekq : e * k ∣ q :=
      hc.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_divisors he)
        ((Nat.dvd_of_mem_divisors hk).trans hdq)
    unfold bndFun
    by_cases hL : ((e * k : ℕ) : ℝ) ≤ L0
    · -- `m = ek ≤ L₀`
      rw [if_pos hL, if_pos ⟨hekq, hL⟩]
      have hsaw := saw_nonneg (C / ((e * k : ℕ) : ℝ)) (((e * k : ℕ) : ℝ) * α) (by positivity)
      have : (k : ℝ) * (3 * (C / ((e * k : ℕ) : ℝ)) *
          sawMin (C / ((e * k : ℕ) : ℝ)) (((e * k : ℕ) : ℝ) * α)) =
          3 * (C / e) * sawMin (C / ((e * k : ℕ) : ℝ)) (((e * k : ℕ) : ℝ) * α) := by
        push_cast; field_simp
      rw [this]
      have hCe : C / e ≤ C := div_le_self hC.le he1R
      nlinarith
    · -- `m = ek > L₀`, hence `e > E₀`
      rw [if_neg hL]
      have heE : E0 < e := by
        by_contra hcon
        push Not at hcon
        apply hL
        push_cast
        calc (e : ℝ) * k ≤ E0 * D0 := mul_le_mul hcon hkD (by positivity) hE0.le
          _ = D0 * E0 := by ring
          _ ≤ L0 := hDE
      have h1 : (k : ℝ) * (C / ((e * k : ℕ) : ℝ) + 2) = C / e + 2 * k := by
        push_cast; field_simp
      rw [h1]
      have h2 : C / e ≤ C / E0 := div_le_div_of_nonneg_left hC.le hE0 heE.le
      nlinarith
  · rw [if_neg hc, mul_zero]
    positivity

/-- For fixed `k ≥ 1`, the `e`-sum is at most the sum over `m | q`, `m ≤ L₀`. -/
lemma e_sum_le (q k : ℕ) (hq : q ≠ 0) (hk : 1 ≤ k) (C L0 α : ℝ) (hC : 0 ≤ C) :
    ∑ e ∈ q.divisors, (if e * k ∣ q ∧ ((e * k : ℕ) : ℝ) ≤ L0 then
        sawMin (C / (e * k : ℕ)) ((e * k : ℕ) * α) else 0) ≤
      ∑ m ∈ q.divisors.filter (fun m : ℕ => (m : ℝ) ≤ L0), sawMin (C / m) (m * α) := by
  rw [← Finset.sum_filter]
  rw [← Finset.sum_image (f := fun m : ℕ => sawMin (C / m) (m * α))
    (s := q.divisors.filter (fun e => e * k ∣ q ∧ ((e * k : ℕ) : ℝ) ≤ L0)) (g := fun e => e * k)
    (by intro a _ b _ hab; exact Nat.eq_of_mul_eq_mul_right hk hab)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro m hm
    simp only [Finset.mem_image, Finset.mem_filter] at hm
    obtain ⟨e, ⟨_, hek, hL⟩, rfl⟩ := hm
    simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨hek, hq⟩, hL⟩
  · intro m _ _; exact saw_nonneg _ _ (by positivity)

/-- The divisor sums of `small_le`, with `T ≥ τ(q)`. -/
lemma divsum_le (q : ℕ) (hq : 1 ≤ q) (C L0 E0 D0 α T : ℝ) (hC : 0 < C) (hE0 : 0 < E0)
    (hD0 : 0 ≤ D0) (hDE : D0 * E0 ≤ L0) (hT : (q.divisors.card : ℝ) ≤ T) :
    ∑ d ∈ q.divisors.filter (fun d : ℕ => (d : ℝ) ≤ D0), ∑ k ∈ d.divisors, ∑ e ∈ q.divisors,
        (k : ℝ) * (if Nat.Coprime e k then bndFun C L0 α (e * k) else 0) ≤
      3 * C * T ^ 2 * ∑ m ∈ q.divisors.filter (fun m : ℕ => (m : ℝ) ≤ L0),
          sawMin (C / m) (m * α) + (C / E0 + 2 * D0) * T ^ 3 := by
  have hq0 : q ≠ 0 := by omega
  set Ds := q.divisors.filter (fun d : ℕ => (d : ℝ) ≤ D0) with hDs
  set S := ∑ m ∈ q.divisors.filter (fun m : ℕ => (m : ℝ) ≤ L0), sawMin (C / m) (m * α)
  set F : ℕ → ℕ → ℝ := fun k e => if e * k ∣ q ∧ ((e * k : ℕ) : ℝ) ≤ L0 then
    sawMin (C / (e * k : ℕ)) ((e * k : ℕ) * α) else 0 with hFdef
  have hFnn : ∀ k e, 0 ≤ F k e := by
    intro k e; simp only [hFdef]; split_ifs
    · exact saw_nonneg _ _ (by positivity)
    · exact le_rfl
  have hT0 : 0 ≤ T := le_trans (by positivity) hT
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun m _ => saw_nonneg _ _ (by positivity))
  have hDsT : (Ds.card : ℝ) ≤ T :=
    le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hT
  have hDd : ∀ d ∈ Ds, (d : ℝ) ≤ D0 := fun d hd => (Finset.mem_filter.1 hd).2
  -- termwise bound
  have h1 : ∑ d ∈ Ds, ∑ k ∈ d.divisors, ∑ e ∈ q.divisors,
      (k : ℝ) * (if Nat.Coprime e k then bndFun C L0 α (e * k) else 0) ≤
      ∑ d ∈ Ds, ∑ k ∈ d.divisors, ∑ e ∈ q.divisors, (3 * C * F k e + (C / E0 + 2 * D0)) := by
    apply Finset.sum_le_sum; intro d hd
    apply Finset.sum_le_sum; intro k hk
    apply Finset.sum_le_sum; intro e he
    exact term_le q d k e hq0 (Finset.mem_filter.1 hd).1 hk he C L0 E0 D0 α hC hE0 (hDd d hd) hDE
  refine h1.trans ?_
  have hR : 0 ≤ C / E0 + 2 * D0 := by positivity
  have hd : ∀ d ∈ Ds, ∑ k ∈ d.divisors, ∑ e ∈ q.divisors, (3 * C * F k e + (C / E0 + 2 * D0))
      ≤ 3 * C * (T * S) + (C / E0 + 2 * D0) * T ^ 2 := by
    intro d hd
    have hdq : d ∣ q := Nat.dvd_of_mem_divisors (Finset.mem_filter.1 hd).1
    have hdT : (d.divisors.card : ℝ) ≤ T :=
      le_trans (by exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hq0 hdq)) hT
    have e1 : ∑ k ∈ d.divisors, ∑ e ∈ q.divisors, (3 * C * F k e + (C / E0 + 2 * D0)) =
        3 * C * ∑ k ∈ d.divisors, ∑ e ∈ q.divisors, F k e +
          (d.divisors.card : ℝ) * ((q.divisors.card : ℝ) * (C / E0 + 2 * D0)) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [e1]
    have h2 : ∑ k ∈ d.divisors, ∑ e ∈ q.divisors, F k e ≤ T * S := by
      calc ∑ k ∈ d.divisors, ∑ e ∈ q.divisors, F k e
          ≤ ∑ k ∈ q.divisors, ∑ e ∈ q.divisors, F k e :=
            Finset.sum_le_sum_of_subset_of_nonneg (Nat.divisors_subset_of_dvd hq0 hdq)
              (fun k _ _ => Finset.sum_nonneg (fun e _ => hFnn k e))
        _ ≤ ∑ k ∈ q.divisors, S := by
            apply Finset.sum_le_sum; intro k hk
            exact e_sum_le q k hq0 (Nat.pos_of_mem_divisors hk) C L0 α hC.le
        _ = q.divisors.card * S := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ T * S := mul_le_mul_of_nonneg_right hT hS0
    have h3 : (d.divisors.card : ℝ) * ((q.divisors.card : ℝ) * (C / E0 + 2 * D0)) ≤
        T * (T * (C / E0 + 2 * D0)) :=
      mul_le_mul hdT (mul_le_mul_of_nonneg_right hT hR) (by positivity) hT0
    nlinarith
  calc ∑ d ∈ Ds, ∑ k ∈ d.divisors, ∑ e ∈ q.divisors, (3 * C * F k e + (C / E0 + 2 * D0))
      ≤ ∑ d ∈ Ds, (3 * C * (T * S) + (C / E0 + 2 * D0) * T ^ 2) := Finset.sum_le_sum hd
    _ = Ds.card * (3 * C * (T * S) + (C / E0 + 2 * D0) * T ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ T * (3 * C * (T * S) + (C / E0 + 2 * D0) * T ^ 2) :=
        mul_le_mul_of_nonneg_right hDsT (by positivity)
    _ = 3 * C * T ^ 2 * S + (C / E0 + 2 * D0) * T ^ 3 := by ring

end TernaryCoreSmallAux

open TernaryCoreSmallAux in
/-- The `d ≤ D₀` part of the second moment, bounded by the `D3` sum and a trivial remainder. -/
theorem small_total (ψ : ℝ → ℝ) (W ξ θ A C Q D0 L0 E0 G T : ℝ) (v : ℕ → ℂ) (bq : ℕ → ℕ)
    (hb : ∀ q, Nat.Coprime (bq q) q) (hG : ∀ w, ‖gT ψ W A v ⌊8 * W⌋₊ w‖ ≤ G) (hC : 0 < C)
    (hCQ : C ≤ Q) (hL0C : L0 ≤ C) (hE0 : 0 < E0) (hD0 : 0 ≤ D0) (hDE : D0 * E0 ≤ L0)
    (hT : ∀ q ∈ Spec.dyadic Q, (q.divisors.card : ℝ) ≤ T) :
    ∑ q ∈ Spec.dyadic Q, ∑ h ∈ hRange W q, ‖∑ z ∈ zRange C q,
        Spec.e ((ξ * z + θ) * ((q : ℤ) * h : ℤ)) *
          denPart (gT ψ W A v ⌊8 * W⌋₊) ⌊8 * W⌋₊ q z (bq q) ((q : ℤ) * h)
            (fun d => (d : ℝ) ≤ D0)‖
      ≤ (⌊8 * W⌋₊ * G ^ 2) / Q * (3 * C * T ^ 2 * d3Sum ξ C Q L0 (hRange W) +
          (C / E0 + 2 * D0) * T ^ 3 * ∑ q ∈ Spec.dyadic Q, ((hRange W q).card : ℝ)) := by
  have hQ : 0 < Q := lt_of_lt_of_le hC hCQ
  have hG0 : 0 ≤ G := le_trans (norm_nonneg _) (hG 0)
  have hR : 0 ≤ C / E0 + 2 * D0 := by positivity
  set R := C / E0 + 2 * D0
  set P := (⌊8 * W⌋₊ * G ^ 2 : ℝ)
  have hP : 0 ≤ P := by positivity
  have hterm : ∀ q ∈ Spec.dyadic Q, ∀ h ∈ hRange W q, ‖∑ z ∈ zRange C q,
      Spec.e ((ξ * z + θ) * ((q : ℤ) * h : ℤ)) *
        denPart (gT ψ W A v ⌊8 * W⌋₊) ⌊8 * W⌋₊ q z (bq q) ((q : ℤ) * h)
          (fun d => (d : ℝ) ≤ D0)‖ ≤
      P / Q * (3 * C * T ^ 2 * ∑ m ∈ q.divisors.filter (fun m : ℕ => (m : ℝ) ≤ L0),
        sawMin (C / m) ((m : ℝ) * (ξ * (((q : ℤ) * h : ℤ) : ℝ))) + R * T ^ 3) := by
    intro q hq h _
    obtain ⟨hQq, hq1⟩ := TernaryCoreSumAux.mem_dyadic_ge Q hQ.le q hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    set α := ξ * (((q : ℤ) * h : ℤ) : ℝ)
    have hs := small_le (gT ψ W A v ⌊8 * W⌋₊) G hG ⌊8 * W⌋₊ q (bq q) hq1 (hb q) C ξ θ D0
      ((q : ℤ) * h) (bndFun C L0 α) (bnd_nonneg C L0 α hC.le)
      (fun m z0 hm => bnd_ap C L0 α hC.le hL0C m z0 hm)
    have hd := divsum_le q hq1 C L0 E0 D0 α T hC hE0 hD0 hDE (hT q hq)
    have hX : 0 ≤ 3 * C * T ^ 2 * ∑ m ∈ q.divisors.filter (fun m : ℕ => (m : ℝ) ≤ L0),
        sawMin (C / m) ((m : ℝ) * α) + R * T ^ 3 := by
      have hT0 : 0 ≤ T := le_trans (by positivity) (hT q hq)
      have : 0 ≤ ∑ m ∈ q.divisors.filter (fun m : ℕ => (m : ℝ) ≤ L0),
          sawMin (C / m) ((m : ℝ) * α) :=
        Finset.sum_nonneg (fun m _ => saw_nonneg _ _ (by positivity))
      positivity
    refine hs.trans ?_
    calc (1 / (q : ℝ)) * P * _ ≤ (1 / (q : ℝ)) * P * (3 * C * T ^ 2 *
          ∑ m ∈ q.divisors.filter (fun m : ℕ => (m : ℝ) ≤ L0), sawMin (C / m) ((m : ℝ) * α)
          + R * T ^ 3) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ ≤ P / Q * (3 * C * T ^ 2 *
          ∑ m ∈ q.divisors.filter (fun m : ℕ => (m : ℝ) ≤ L0), sawMin (C / m) ((m : ℝ) * α)
          + R * T ^ 3) := by
          apply mul_le_mul_of_nonneg_right _ hX
          rw [one_div_mul_eq_div]
          exact div_le_div_of_nonneg_left hP hQ hQq.le
  refine (Finset.sum_le_sum (fun q hq => Finset.sum_le_sum (hterm q hq))).trans (le_of_eq ?_)
  unfold d3Sum
  have e : ∀ q, ((hRange W q).card : ℝ) = ∑ h ∈ hRange W q, (1 : ℝ) := by simp
  simp only [e, mul_add, Finset.mul_sum, Finset.sum_add_distrib, mul_one]

end DigitSums.H1
