import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.CoprimeIndicator
import DigitSums.H1.HolderTwo
import DigitSums.H1.RamanujanTotient
import DigitSums.H1.LargeSieve

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace WeightedALSAux

theorem e_zero : Spec.e 0 = 1 := by
  simp [Spec.e]

theorem ram_zero (q : ℕ) : ramanujan q 0 = (Nat.totient q : ℂ) := by
  unfold ramanujan
  simp only [Spec.e, Int.cast_zero, mul_zero, zero_div, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rw [Nat.totient]
  congr 1
  ext k
  simp [Nat.coprime_comm]

/-- Pointwise additive orthogonality (copy of the AdditiveOrthogonality helper, for a single `n`). -/
theorem point (q : ℕ) (hq : 1 ≤ q) (a n : ℕ) (x : ℂ) :
    (if n ≡ a [MOD q] then x else 0)
      - (1 / (Nat.totient q : ℂ)) * (if Nat.Coprime n q then x else 0)
    = (1 / (q : ℂ)) * ∑ k ∈ Finset.Ico 1 q,
        (Spec.e (-((k : ℝ) * a / q)) - ramanujan q k / (Nat.totient q : ℂ)) *
          Spec.e ((k : ℝ) * ((n : ℕ) : ℤ) / q) * x := by
  have hφ : (Nat.totient q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq).ne'
  have h1 : (if n ≡ a [MOD q] then (1 : ℂ) else 0)
      = (1 / (q : ℂ)) * ∑ k ∈ Finset.range q,
          Spec.e (-((k : ℝ) * a / q)) * Spec.e ((k : ℝ) * ((n : ℕ) : ℤ) / q) := by
    have := CoprimeIndicator_aux_sum q hq (((n : ℕ) : ℤ) - a)
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hiff : n ≡ a [MOD q] ↔ (q : ℤ) ∣ ((n : ℕ) : ℤ) - a := by
      rw [Nat.modEq_iff_dvd, ← dvd_neg]; simp
    simp only [← CoprimeIndicator_aux_e_add] at *
    have e2 : ∀ k ∈ Finset.range q, Spec.e (-((k : ℝ) * a / q) + (k : ℝ) * ((n : ℕ) : ℤ) / q)
        = Spec.e ((k : ℝ) * ((((n : ℕ) : ℤ) - a : ℤ)) / q) := by
      intro k _
      congr 1; push_cast; ring
    rw [Finset.sum_congr rfl e2, this]
    by_cases h : n ≡ a [MOD q]
    · rw [if_pos h, if_pos (hiff.mp h)]; field_simp
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]; simp
  have h2 := coprime_indicator_fourier q hq ((n : ℕ) : ℤ)
  have hc : IsCoprime (((n : ℕ) : ℤ)) (q : ℤ) ↔ Nat.Coprime n q :=
    Nat.isCoprime_iff_coprime
  rw [if_congr hc rfl rfl] at h2
  have hx : ∀ (P : Prop) [Decidable P], (if P then x else 0) = (if P then (1 : ℂ) else 0) * x := by
    intro P _; split_ifs <;> simp
  rw [hx, hx, h1, h2]
  have hr : Finset.range q = insert 0 (Finset.Ico 1 q) := by
    ext k; simp; omega
  have h0 : (0 : ℕ) ∉ Finset.Ico 1 q := by simp
  have hmerge : (1 / (q : ℂ) * ∑ k ∈ Finset.range q,
          Spec.e (-((k : ℝ) * a / q)) * Spec.e ((k : ℝ) * ((n : ℕ) : ℤ) / q)) * x
        - 1 / (Nat.totient q : ℂ) * ((1 / (q : ℂ) * ∑ k ∈ Finset.range q,
          ramanujan q k * Spec.e ((k : ℝ) * ((n : ℕ) : ℤ) / q)) * x)
      = (1 / (q : ℂ)) * ∑ k ∈ Finset.range q,
        (Spec.e (-((k : ℝ) * a / q)) - ramanujan q k / (Nat.totient q : ℂ)) *
          Spec.e ((k : ℝ) * ((n : ℕ) : ℤ) / q) * x := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hmerge, hr, Finset.sum_insert h0]
  have hz : (Spec.e (-(((0 : ℕ) : ℝ) * a / q)) - ramanujan q ((0 : ℕ) : ℤ) / (Nat.totient q : ℂ)) = 0 := by
    have : (-(((0 : ℕ) : ℝ) * a / q)) = 0 := by simp
    rw [this, e_zero]
    simp only [Nat.cast_zero, ram_zero, div_self hφ, sub_self]
  rw [hz]
  simp

/-- The exponential sum `F(β) = Σ_{0<n≤N} g(n) e(nβ)`. -/
def F (g : ℕ → ℂ) (N : ℕ) (β : ℝ) : ℂ := ∑ n ∈ Finset.Ioc 0 N, g n * Spec.e ((n : ℝ) * β)

theorem delta_eq (g : ℕ → ℂ) (α : ℝ) (N q a : ℕ) (hq : 1 ≤ q) :
    Spec.Delta (fun n => g n * Spec.e (α * n)) 1 N q a
      = (1 / (q : ℂ)) * ∑ k ∈ Finset.Ico 1 q,
        (Spec.e (-((k : ℝ) * a / q)) - ramanujan q k / (Nat.totient q : ℂ)) *
          F g N (α + (k : ℝ) / q) := by
  unfold Spec.Delta
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [point q hq a]
  have hI : Finset.Icc 1 N = Finset.Ioc 0 N := by ext n; simp; omega
  rw [hI, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold F
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h : (n : ℝ) * (α + (k : ℝ) / q) = α * n + (k : ℝ) * (((n : ℕ) : ℤ) : ℝ) / q := by
    push_cast; ring
  rw [h, CoprimeIndicator_aux_e_add]
  ring

theorem delta_le (g : ℕ → ℂ) (α : ℝ) (N q a : ℕ) (hq : 1 ≤ q) :
    ‖Spec.Delta (fun n => g n * Spec.e (α * n)) 1 N q a‖
      ≤ 2 / (q : ℝ) * ∑ k ∈ Finset.Ico 1 q, ‖F g N (α + (k : ℝ) / q)‖ := by
  rw [delta_eq g α N q a hq, norm_mul]
  have hnq : ‖(1 / (q : ℂ))‖ = 1 / (q : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [hnq]
  calc 1 / (q : ℝ) * ‖∑ k ∈ Finset.Ico 1 q,
        (Spec.e (-((k : ℝ) * a / q)) - ramanujan q k / (Nat.totient q : ℂ)) *
          F g N (α + (k : ℝ) / q)‖
      ≤ 1 / (q : ℝ) * ∑ k ∈ Finset.Ico 1 q, 2 * ‖F g N (α + (k : ℝ) / q)‖ := by
        gcongr
        apply norm_sum_le_of_le
        intro k _
        rw [norm_mul]
        have hh := holder_two q hq k a
        rw [Int.cast_natCast, Int.cast_natCast] at hh
        exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)
    _ = 2 / (q : ℝ) * ∑ k ∈ Finset.Ico 1 q, ‖F g N (α + (k : ℝ) / q)‖ := by
        rw [← Finset.mul_sum]; ring

/-- Distance to the nearest integer of a non-integral fraction with denominator `D`. -/
theorem dnint_ge (A : ℤ) (D : ℕ) (hD : 0 < D) (hnot : ∀ m : ℤ, (A : ℝ) / D ≠ m) :
    1 / (D : ℝ) ≤ Spec.dnint ((A : ℝ) / D) := by
  unfold Spec.dnint
  set m := round ((A : ℝ) / D)
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hne : A - m * D ≠ 0 := by
    intro h0
    apply hnot m
    have : (A : ℝ) = m * D := by exact_mod_cast (sub_eq_zero.mp h0)
    rw [this]; field_simp
  have h1 : (1 : ℝ) ≤ |((A - m * D : ℤ) : ℝ)| := by
    have := Int.one_le_abs hne
    exact_mod_cast this
  have heq : (A : ℝ) / D - m = ((A - m * D : ℤ) : ℝ) / D := by
    push_cast; field_simp
  rw [heq, abs_div, abs_of_pos hDR]
  exact div_le_div_of_nonneg_right h1 hDR.le

theorem dyadic_bounds (Q : ℝ) (hQ : 0 ≤ Q) (q : ℕ) (hq : q ∈ Spec.dyadic Q) :
    Q < q ∧ (q : ℝ) ≤ 2 * Q := by
  unfold Spec.dyadic at hq
  rw [Finset.mem_Ioc] at hq
  refine ⟨(Nat.floor_lt hQ).mp hq.1, ?_⟩
  have h2 : (0 : ℝ) ≤ 2 * Q := by linarith
  exact (Nat.le_floor_iff h2).mp hq.2

/-- Number of multiples of `r` in `(Q, 2Q]`. -/
theorem card_mult_le (Q : ℝ) (hQ : 0 < Q) (r : ℕ) (hr : 0 < r) :
    (((Spec.dyadic Q).filter (fun q => r ∣ q)).card : ℝ) ≤ Q / r + 1 := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hsub : (((Spec.dyadic Q).filter (fun q => r ∣ q)).card)
      ≤ (Finset.Ioc ⌊Q / r⌋₊ ⌊2 * Q / r⌋₊).card := by
    apply Finset.card_le_card_of_injOn (fun q => q / r)
    · intro q hq
      rw [Finset.mem_coe, Finset.mem_filter] at hq
      obtain ⟨hq1, hq2⟩ := hq
      have hb := dyadic_bounds Q hQ.le q hq1
      obtain ⟨d, rfl⟩ := hq2
      rw [Finset.mem_coe, Finset.mem_Ioc]
      show ⌊Q / ↑r⌋₊ < r * d / r ∧ r * d / r ≤ ⌊2 * Q / ↑r⌋₊
      rw [Nat.mul_div_cancel_left d hr]
      push_cast at hb
      constructor
      · rw [Nat.floor_lt (by positivity)]
        rw [div_lt_iff₀ hrR]; linarith
      · apply Nat.le_floor
        rw [le_div_iff₀ hrR]; linarith
    · intro q hq q' hq' h
      simp only [Finset.mem_coe, Finset.mem_filter] at hq hq'
      have e1 := Nat.div_mul_cancel hq.2
      have e2 := Nat.div_mul_cancel hq'.2
      simp only at h
      rw [← e1, ← e2, h]
  rw [Nat.card_Ioc] at hsub
  have hm : (Q / r) - 1 < (⌊Q / r⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (Q / r); linarith
  have hM : (⌊2 * Q / r⌋₊ : ℝ) ≤ 2 * Q / r := Nat.floor_le (by positivity)
  calc (((Spec.dyadic Q).filter (fun q => r ∣ q)).card : ℝ)
      ≤ ((⌊2 * Q / r⌋₊ - ⌊Q / r⌋₊ : ℕ) : ℝ) := by exact_mod_cast hsub
    _ ≤ Q / r + 1 := by
        by_cases hle : ⌊Q / r⌋₊ ≤ ⌊2 * Q / r⌋₊
        · rw [Nat.cast_sub hle]
          have : 2 * Q / r = 2 * (Q / r) := by ring
          linarith
        · rw [Nat.sub_eq_zero_of_le (by omega)]
          simp only [Nat.cast_zero]; positivity

theorem harmonic_bound (B : ℕ) :
    (∑ r ∈ Finset.Icc 1 B, (1 : ℝ) / r) ≤ 1 + Real.log B := by
  have h := harmonic_le_one_add_log B
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa [one_div] using h

/-- Reduction of a fraction `k/q` to lowest terms, as `(denominator, numerator)`. -/
def red (x : ℕ × ℕ) : ℕ × ℕ := (x.1 / Nat.gcd x.2 x.1, x.2 / Nat.gcd x.2 x.1)

/-- Pairs `(q, k)` with `q ∈ (Q, 2Q]`, `1 ≤ k < q`. -/
def Sset (Q : ℝ) : Finset (ℕ × ℕ) :=
  (Spec.dyadic Q ×ˢ Finset.range (⌊2 * Q⌋₊ + 1)).filter (fun x => x.2 ∈ Finset.Ico 1 x.1)

/-- Reduced fractions `b/r` with `1 ≤ b < r ≤ B`. -/
def Tset (B : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 B ×ˢ Finset.range B).filter (fun y => 1 ≤ y.2 ∧ y.2 < y.1 ∧ Nat.Coprime y.2 y.1)

def wt (Q : ℝ) (y : ℕ × ℕ) : ℝ := ∑ x ∈ (Sset Q).filter (fun x => red x = y), 2 / (x.1 : ℝ)

theorem dyadic_le (Q : ℝ) (q : ℕ) (hq : q ∈ Spec.dyadic Q) : q ≤ ⌊2 * Q⌋₊ := by
  unfold Spec.dyadic at hq
  exact (Finset.mem_Ioc.mp hq).2

theorem red_spec (x : ℕ × ℕ) (hx : 0 < x.1) :
    Nat.gcd x.2 x.1 * (red x).1 = x.1 ∧ Nat.gcd x.2 x.1 * (red x).2 = x.2 ∧ 0 < Nat.gcd x.2 x.1 :=
  ⟨Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _), Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    Nat.gcd_pos_of_pos_right _ hx⟩

theorem red_maps (Q : ℝ) (hQ : 0 ≤ Q) : ∀ x ∈ Sset Q, red x ∈ Tset ⌊2 * Q⌋₊ := by
  intro x hx
  obtain ⟨q, k⟩ := x
  simp only [Sset, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hx
  obtain ⟨⟨hqQ, _⟩, hk1, hkq⟩ := hx
  have hqB := dyadic_le Q q hqQ
  have hq0 : 0 < q := by omega
  obtain ⟨h1, h2, hdpos⟩ := red_spec (q, k) hq0
  simp only at h1 h2 hdpos
  set d := Nat.gcd k q
  have hdk : d ≤ k := Nat.gcd_le_left _ (by omega)
  have hjq : (red (q, k)).2 < (red (q, k)).1 := by
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    rw [h1, h2]; exact hkq
  have hj1 : 1 ≤ (red (q, k)).2 := Nat.div_pos hdk hdpos
  have hq'le : (red (q, k)).1 ≤ q := Nat.div_le_self _ _
  have hcop : Nat.Coprime (red (q, k)).2 (red (q, k)).1 := Nat.coprime_div_gcd_div_gcd hdpos
  simp only [Tset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
  refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, hj1, hjq, hcop⟩

theorem ratio_eq (x y : ℕ × ℕ) (hx : 0 < x.1) (hxy : red x = y) :
    (x.2 : ℝ) / x.1 = (y.2 : ℝ) / y.1 := by
  obtain ⟨h1, h2, hd⟩ := red_spec x hx
  rw [hxy] at h1 h2
  have hdR : (0 : ℝ) < Nat.gcd x.2 x.1 := by exact_mod_cast hd
  have e1 : (x.1 : ℝ) = (Nat.gcd x.2 x.1 : ℝ) * y.1 := by exact_mod_cast h1.symm
  have e2 : (x.2 : ℝ) = (Nat.gcd x.2 x.1 : ℝ) * y.2 := by exact_mod_cast h2.symm
  rw [e1, e2, mul_div_mul_left _ _ hdR.ne']

/-- Grouping of `(q, k)` by the reduced fraction `k/q = b/r`. -/
theorem grouping (Q : ℝ) (hQ : 0 ≤ Q) (Φ : ℝ → ℝ) :
    ∑ q ∈ Spec.dyadic Q, 2 / (q : ℝ) * ∑ k ∈ Finset.Ico 1 q, Φ ((k : ℝ) / q)
      = ∑ y ∈ Tset ⌊2 * Q⌋₊, wt Q y * Φ ((y.2 : ℝ) / y.1) := by
  have h1 : ∑ q ∈ Spec.dyadic Q, 2 / (q : ℝ) * ∑ k ∈ Finset.Ico 1 q, Φ ((k : ℝ) / q)
      = ∑ x ∈ Sset Q, 2 / (x.1 : ℝ) * Φ ((x.2 : ℝ) / x.1) := by
    simp only [Finset.mul_sum]
    symm
    apply Finset.sum_finset_product' (Sset Q) (Spec.dyadic Q) (fun q => Finset.Ico 1 q)
      (f := fun q k => 2 / (q : ℝ) * Φ ((k : ℝ) / q))
    intro x
    simp only [Sset, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      have := dyadic_le Q _ h1
      exact ⟨⟨h1, by omega⟩, h3⟩
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (red_maps Q hQ)]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold wt
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mem_filter] at hx
  have hx1 : 0 < x.1 := by
    have hq := hx.1
    simp only [Sset, Finset.mem_filter, Finset.mem_Ico] at hq
    omega
  rw [ratio_eq x y hx1 hx.2]

theorem wt_le (Q : ℝ) (hQ : 1 ≤ Q) (y : ℕ × ℕ) (hy : y ∈ Tset ⌊2 * Q⌋₊) :
    wt Q y ≤ 6 / (y.1 : ℝ) := by
  have hQ0 : (0 : ℝ) < Q := by linarith
  simp only [Tset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hy
  obtain ⟨⟨⟨hr1, hrB⟩, _⟩, _, _, _⟩ := hy
  have hr : 0 < y.1 := by omega
  have hrR : (0 : ℝ) < y.1 := by exact_mod_cast hr
  have hrB' : (y.1 : ℝ) ≤ 2 * Q := by
    have : (y.1 : ℝ) ≤ ⌊2 * Q⌋₊ := by exact_mod_cast hrB
    linarith [Nat.floor_le (show (0 : ℝ) ≤ 2 * Q by linarith)]
  set fib := (Sset Q).filter (fun x => red x = y)
  have hmem : ∀ x ∈ fib, x.1 ∈ Spec.dyadic Q ∧ 0 < x.1 := by
    intro x hx
    simp only [fib, Sset, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hx
    exact ⟨hx.1.1.1, by omega⟩
  have hcard : (fib.card : ℝ) ≤ Q / y.1 + 1 := by
    have h := card_mult_le Q hQ0 y.1 hr
    have hle : fib.card ≤ ((Spec.dyadic Q).filter (fun q => y.1 ∣ q)).card := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro x hx
        rw [Finset.mem_coe] at hx
        have hm := hmem x hx
        have hxy : red x = y := (Finset.mem_filter.mp hx).2
        obtain ⟨h1, _, _⟩ := red_spec x hm.2
        rw [hxy] at h1
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨hm.1, ⟨_, by rw [← h1, mul_comm]⟩⟩
      · intro x hx x' hx' hxx
        rw [Finset.mem_coe] at hx hx'
        have hm := hmem x hx
        have hm' := hmem x' hx'
        have hxy : red x = y := (Finset.mem_filter.mp hx).2
        have hxy' : red x' = y := (Finset.mem_filter.mp hx').2
        obtain ⟨h1, h2, _⟩ := red_spec x hm.2
        obtain ⟨h1', h2', _⟩ := red_spec x' hm'.2
        rw [hxy] at h1 h2
        rw [hxy'] at h1' h2'
        have hdd : Nat.gcd x.2 x.1 = Nat.gcd x'.2 x'.1 := by
          apply Nat.eq_of_mul_eq_mul_right hr
          rw [h1, h1', hxx]
        apply Prod.ext hxx
        rw [← h2, ← h2', hdd]
    calc (fib.card : ℝ) ≤ (((Spec.dyadic Q).filter (fun q => y.1 ∣ q)).card : ℝ) := by
          exact_mod_cast hle
      _ ≤ _ := h
  calc wt Q y = ∑ x ∈ fib, 2 / (x.1 : ℝ) := rfl
    _ ≤ ∑ x ∈ fib, 2 / Q := by
        apply Finset.sum_le_sum
        intro x hx
        have hb := dyadic_bounds Q hQ0.le x.1 (hmem x hx).1
        exact div_le_div_of_nonneg_left (by norm_num) hQ0 hb.1.le
    _ = (fib.card : ℝ) * (2 / Q) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Q / y.1 + 1) * (2 / Q) := by gcongr
    _ = 2 / y.1 + 2 / Q := by field_simp
    _ ≤ 6 / y.1 := by
        have : 2 / Q ≤ 4 / (y.1 : ℝ) := by
          rw [div_le_div_iff₀ hQ0 hrR]; linarith
        have h6 : (6 : ℝ) / y.1 = 2 / y.1 + 4 / y.1 := by ring
        linarith

theorem sum_inv_sq_le (B : ℕ) :
    ∑ y ∈ Tset B, (1 : ℝ) / (y.1 : ℝ) ^ 2 ≤ 1 + Real.log B := by
  set U := (Finset.Icc 1 B ×ˢ Finset.range B).filter (fun y : ℕ × ℕ => y.2 < y.1)
  have hsub : Tset B ⊆ U := by
    intro y hy
    simp only [Tset, U, Finset.mem_filter] at hy ⊢
    exact ⟨hy.1, hy.2.2.1⟩
  have hU : ∑ y ∈ U, (1 : ℝ) / (y.1 : ℝ) ^ 2
      = ∑ r ∈ Finset.Icc 1 B, ∑ b ∈ Finset.range r, (1 : ℝ) / (r : ℝ) ^ 2 := by
    apply Finset.sum_finset_product' U (Finset.Icc 1 B) (fun r => Finset.range r)
      (f := fun r _ => (1 : ℝ) / (r : ℝ) ^ 2)
    intro y
    simp only [U, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
  calc ∑ y ∈ Tset B, (1 : ℝ) / (y.1 : ℝ) ^ 2 ≤ ∑ y ∈ U, (1 : ℝ) / (y.1 : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ r ∈ Finset.Icc 1 B, (1 : ℝ) / r := by
        rw [hU]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr1 : (0 : ℝ) < r := by
          have : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          exact_mod_cast this
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
    _ ≤ 1 + Real.log B := harmonic_bound B

theorem reduced_eq (b r b' r' : ℕ) (hr : 0 < r) (hc : Nat.Coprime b r)
    (hc' : Nat.Coprime b' r') (h : b * r' = b' * r) : r = r' ∧ b = b' := by
  have h1 : r ∣ r' := by
    have : r ∣ r' * b := ⟨b', by rw [mul_comm r' b, h, mul_comm]⟩
    exact hc.symm.dvd_of_dvd_mul_right this
  have h2 : r' ∣ r := by
    have : r' ∣ r * b' := ⟨b, by rw [mul_comm r b', ← h, mul_comm]⟩
    exact hc'.symm.dvd_of_dvd_mul_right this
  have hrr := Nat.dvd_antisymm h1 h2
  refine ⟨hrr, ?_⟩
  subst hrr
  exact Nat.eq_of_mul_eq_mul_right hr h

/-- Spacing of the points `b/r`. -/
theorem spacing (B : ℕ) (y y' : ℕ × ℕ) (hy : y ∈ Tset B) (hy' : y' ∈ Tset B) (hne : y ≠ y')
    (α : ℝ) :
    1 / (B : ℝ) ^ 2 ≤ Spec.dnint ((α + (y.2 : ℝ) / y.1) - (α + (y'.2 : ℝ) / y'.1)) := by
  simp only [Tset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hy hy'
  obtain ⟨⟨⟨hr1, hrB⟩, _⟩, hb1, hbr, hc⟩ := hy
  obtain ⟨⟨⟨hr1', hrB'⟩, _⟩, hb1', hbr', hc'⟩ := hy'
  have hr : (0 : ℝ) < y.1 := by exact_mod_cast (show 0 < y.1 by omega)
  have hr' : (0 : ℝ) < y'.1 := by exact_mod_cast (show 0 < y'.1 by omega)
  have hD : 0 < y.1 * y'.1 := Nat.mul_pos (by omega) (by omega)
  have heq : (α + (y.2 : ℝ) / y.1) - (α + (y'.2 : ℝ) / y'.1)
      = (((y.2 * y'.1 : ℕ) : ℤ) - ((y'.2 * y.1 : ℕ) : ℤ) : ℤ) / ((y.1 * y'.1 : ℕ) : ℝ) := by
    push_cast
    field_simp
    ring
  rw [heq]
  have hnot : ∀ m : ℤ, ((((y.2 * y'.1 : ℕ) : ℤ) - ((y'.2 * y.1 : ℕ) : ℤ) : ℤ) : ℝ)
      / ((y.1 * y'.1 : ℕ) : ℝ) ≠ m := by
    intro m hm
    rw [← heq] at hm
    have hf1 : (y.2 : ℝ) / y.1 < 1 := by
      rw [div_lt_one hr]; exact_mod_cast hbr
    have hf1' : (y'.2 : ℝ) / y'.1 < 1 := by
      rw [div_lt_one hr']; exact_mod_cast hbr'
    have hf0 : 0 ≤ (y.2 : ℝ) / y.1 := by positivity
    have hf0' : 0 ≤ (y'.2 : ℝ) / y'.1 := by positivity
    have hm1 : (m : ℝ) < 1 := by linarith
    have hm2 : (-1 : ℝ) < m := by linarith
    have hm0 : m = 0 := by
      have a1 : m < 1 := by exact_mod_cast hm1
      have a2 : -1 < m := by exact_mod_cast hm2
      omega
    rw [hm0] at hm
    simp only [Int.cast_zero] at hm
    have hfrac : (y.2 : ℝ) / y.1 = (y'.2 : ℝ) / y'.1 := by linarith
    rw [div_eq_div_iff hr.ne' hr'.ne'] at hfrac
    have hnat : y.2 * y'.1 = y'.2 * y.1 := by exact_mod_cast hfrac
    obtain ⟨e1, e2⟩ := reduced_eq y.2 y.1 y'.2 y'.1 (by omega) hc hc' hnat
    exact hne (Prod.ext e1 e2)
  refine le_trans ?_ (dnint_ge _ _ hD hnot)
  have hB : (0 : ℝ) < (B : ℝ) := by
    have : 0 < B := by omega
    exact_mod_cast this
  rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast hD)]
  have a1 : (y.1 : ℝ) ≤ B := by exact_mod_cast hrB
  have a2 : (y'.1 : ℝ) ≤ B := by exact_mod_cast hrB'
  push_cast
  nlinarith [mul_le_mul a1 a2 hr'.le hB.le]

/-- The large-sieve statement (as in `LargeSieve.lean`), used as a hypothesis. -/
def LSStmt : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (N0 N : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 →
    ∀ (S : Finset ℝ), (∀ α ∈ S, ∀ β ∈ S, α ≠ β → δ ≤ Spec.dnint (α - β)) →
    ∀ (a : ℕ → ℂ),
      (∑ α ∈ S, ‖∑ n ∈ Finset.Ioc N0 (N0 + N), a n * Spec.e ((n : ℝ) * α)‖ ^ 2)
        ≤ C * ((N : ℝ) + 1 / δ) * ∑ n ∈ Finset.Ioc N0 (N0 + N), ‖a n‖ ^ 2

theorem main_of_ls (hLS : LSStmt) : ∃ C : ℝ, 0 < C ∧ ∀ (Q x α : ℝ), 1 ≤ Q → 2 ≤ x →
    ∀ (g : ℕ → ℂ), (∀ n : ℕ, ¬ (x < n ∧ (n : ℝ) ≤ 2 * x) → g n = 0) →
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) →
      ∑ q ∈ Spec.dyadic Q, ‖Spec.Delta (fun n => g n * Spec.e (α * n)) 1 ⌊2 * x⌋₊ q (a q)‖
        ≤ C * Real.sqrt (Real.log (2 * Q)) * Real.sqrt (x + Q ^ 2) *
            Real.sqrt (∑ n ∈ Finset.range (⌊2 * x⌋₊ + 1), ‖g n‖ ^ 2) := by
  obtain ⟨C0, hC0, hls⟩ := hLS
  refine ⟨Real.sqrt 108 * Real.sqrt (4 * C0), by positivity, ?_⟩
  intro Q x α hQ hx g _ a ha
  have hQ0 : (0 : ℝ) < Q := by linarith
  set N := ⌊2 * x⌋₊ with hN
  set B := ⌊2 * Q⌋₊ with hB
  have hB1 : 1 ≤ B := by
    apply Nat.le_floor; push_cast; linarith
  have hBR1 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hBR2 : (B : ℝ) ≤ 2 * Q := Nat.floor_le (by linarith)
  have hNR : (N : ℝ) ≤ 2 * x := Nat.floor_le (by linarith)
  set Φ : ℝ → ℝ := fun t => ‖F g N (α + t)‖ with hΦ
  set u : ℕ × ℕ → ℝ := fun y => Φ ((y.2 : ℝ) / y.1) with hu
  -- step 1: per-modulus bound and grouping
  have step1 : ∑ q ∈ Spec.dyadic Q, ‖Spec.Delta (fun n => g n * Spec.e (α * n)) 1 N q (a q)‖
      ≤ ∑ y ∈ Tset B, wt Q y * u y := by
    rw [hB, ← grouping Q hQ0.le Φ]
    apply Finset.sum_le_sum
    intro q hq
    have hq1 : 1 ≤ q := by
      have := (dyadic_bounds Q hQ0.le q hq).1
      have : (1 : ℝ) < q := by linarith
      exact_mod_cast this.le
    exact delta_le g α N q (a q) hq1
  -- step 2: Cauchy–Schwarz
  have step2 : ∑ y ∈ Tset B, wt Q y * u y
      ≤ Real.sqrt (∑ y ∈ Tset B, wt Q y ^ 2) * Real.sqrt (∑ y ∈ Tset B, u y ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  -- step 3: weights
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogQ : Real.log 2 ≤ Real.log (2 * Q) := Real.log_le_log (by norm_num) (by linarith)
  have hlogB : Real.log B ≤ Real.log (2 * Q) := Real.log_le_log (by linarith) hBR2
  have step3 : ∑ y ∈ Tset B, wt Q y ^ 2 ≤ 108 * Real.log (2 * Q) := by
    calc ∑ y ∈ Tset B, wt Q y ^ 2 ≤ ∑ y ∈ Tset B, 36 * ((1 : ℝ) / (y.1 : ℝ) ^ 2) := by
          apply Finset.sum_le_sum
          intro y hy
          have h0 : 0 ≤ wt Q y := Finset.sum_nonneg fun x _ => by positivity
          have h6 := wt_le Q hQ y hy
          calc wt Q y ^ 2 ≤ (6 / (y.1 : ℝ)) ^ 2 := pow_le_pow_left₀ h0 h6 2
            _ = 36 * ((1 : ℝ) / (y.1 : ℝ) ^ 2) := by ring
      _ = 36 * ∑ y ∈ Tset B, (1 : ℝ) / (y.1 : ℝ) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ 36 * (1 + Real.log B) := by gcongr; exact sum_inv_sq_le B
      _ ≤ 108 * Real.log (2 * Q) := by nlinarith
  -- step 4: large sieve
  set pt : ℕ × ℕ → ℝ := fun y => α + (y.2 : ℝ) / y.1 with hpt
  have hsp : ∀ y ∈ Tset B, ∀ y' ∈ Tset B, y ≠ y' → 1 / (B : ℝ) ^ 2 ≤ Spec.dnint (pt y - pt y') :=
    fun y hy y' hy' hne => spacing B y y' hy hy' hne α
  have hδ : (0 : ℝ) < 1 / (B : ℝ) ^ 2 := by positivity
  have hinj : Set.InjOn pt (Tset B) := by
    intro y hy y' hy' heq
    by_contra hne
    have := hsp y hy y' hy' hne
    rw [heq, sub_self] at this
    unfold Spec.dnint at this
    simp at this
    linarith
  have step4 : ∑ y ∈ Tset B, u y ^ 2
      ≤ C0 * ((N : ℝ) + 1 / (1 / (B : ℝ) ^ 2)) * ∑ n ∈ Finset.Ioc 0 (0 + N), ‖g n‖ ^ 2 := by
    have h := hls 0 N (1 / (B : ℝ) ^ 2) hδ
      (by rw [div_le_one (by positivity)]; nlinarith) ((Tset B).image pt) ?_ g
    · rw [Finset.sum_image hinj] at h
      refine le_trans (le_of_eq ?_) h
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [hu, hΦ, hpt, F, zero_add]
    · intro β hβ β' hβ' hne
      rw [Finset.mem_image] at hβ hβ'
      obtain ⟨y, hy, rfl⟩ := hβ
      obtain ⟨y', hy', rfl⟩ := hβ'
      exact hsp y hy y' hy' (fun h => hne (by rw [h]))
  have hgsum : ∑ n ∈ Finset.Ioc 0 (0 + N), ‖g n‖ ^ 2
      ≤ ∑ n ∈ Finset.range (N + 1), ‖g n‖ ^ 2 := by
    rw [zero_add]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn; simp at hn ⊢; omega
    · intro _ _ _; positivity
  have hG0 : 0 ≤ ∑ n ∈ Finset.range (N + 1), ‖g n‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have step5 : ∑ y ∈ Tset B, u y ^ 2
      ≤ 4 * C0 * ((x + Q ^ 2) * ∑ n ∈ Finset.range (N + 1), ‖g n‖ ^ 2) := by
    refine le_trans step4 ?_
    have hBB : 1 / (1 / (B : ℝ) ^ 2) = (B : ℝ) ^ 2 := by field_simp
    rw [hBB]
    have hNB : (N : ℝ) + (B : ℝ) ^ 2 ≤ 4 * (x + Q ^ 2) := by nlinarith
    have hNB0 : 0 ≤ (N : ℝ) + (B : ℝ) ^ 2 := by positivity
    calc C0 * ((N : ℝ) + (B : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc 0 (0 + N), ‖g n‖ ^ 2
        ≤ C0 * (4 * (x + Q ^ 2)) * ∑ n ∈ Finset.range (N + 1), ‖g n‖ ^ 2 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hNB hC0.le) hgsum
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 4 * C0 * ((x + Q ^ 2) * ∑ n ∈ Finset.range (N + 1), ‖g n‖ ^ 2) := by ring
  -- assemble
  have hlog0 : 0 ≤ Real.log (2 * Q) := by linarith
  have hxQ : 0 ≤ x + Q ^ 2 := by positivity
  calc ∑ q ∈ Spec.dyadic Q, ‖Spec.Delta (fun n => g n * Spec.e (α * n)) 1 N q (a q)‖
      ≤ Real.sqrt (∑ y ∈ Tset B, wt Q y ^ 2) * Real.sqrt (∑ y ∈ Tset B, u y ^ 2) :=
        step1.trans step2
    _ ≤ Real.sqrt (108 * Real.log (2 * Q)) *
          Real.sqrt (4 * C0 * ((x + Q ^ 2) * ∑ n ∈ Finset.range (N + 1), ‖g n‖ ^ 2)) := by
        apply mul_le_mul (Real.sqrt_le_sqrt step3) (Real.sqrt_le_sqrt step5)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt 108 * Real.sqrt (4 * C0) * Real.sqrt (Real.log (2 * Q)) * Real.sqrt (x + Q ^ 2) *
          Real.sqrt (∑ n ∈ Finset.range (N + 1), ‖g n‖ ^ 2) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by positivity), Real.sqrt_mul hxQ]
        ring

end WeightedALSAux

theorem w_als : ∃ C : ℝ, 0 < C ∧ ∀ (Q x α : ℝ), 1 ≤ Q → 2 ≤ x →
    ∀ (g : ℕ → ℂ), (∀ n : ℕ, ¬ (x < n ∧ (n : ℝ) ≤ 2 * x) → g n = 0) →
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) →
      ∑ q ∈ Spec.dyadic Q, ‖Spec.Delta (fun n => g n * Spec.e (α * n)) 1 ⌊2 * x⌋₊ q (a q)‖
        ≤ C * Real.sqrt (Real.log (2 * Q)) * Real.sqrt (x + Q ^ 2) *
            Real.sqrt (∑ n ∈ Finset.range (⌊2 * x⌋₊ + 1), ‖g n‖ ^ 2) :=
  WeightedALSAux.main_of_ls large_sieve

end DigitSums.H1
