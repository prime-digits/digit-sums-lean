import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.IntervalFourier
import DigitSums.H1.DiophantineMean

/-!
# `thm:quarter`, step (c): exponential sums over one progression in `(C, 2C]`

Source: `Paper1-v2.5-final.tex`, proof of `thm:quarter`: "The congruence in z is empty or a single
unit class modulo k … Otherwise the geometric sum costs `≪ C min(1,(C/m ‖ξmqh‖)^{-1})`".

For `m ≥ 1`, `z₀ ∈ ℕ` and real `α`, the sum `Σ_{z ∈ (C,2C], z ≡ z₀ (m)} e(αz)` has modulus at most
`C/m + 2`, and at most `1/(2‖mα‖)` when `‖mα‖ ≠ 0`. Hence, when `m ≤ C`, it is at most
`3 (C/m) sawMin(C/m, mα)`. Rigor: proved.
-/

open Finset

noncomputable section

namespace DigitSums.H1

namespace TernaryAPAux

lemma norm_e (y : ℝ) : ‖Spec.e y‖ = 1 := IntervalFourierAux.norm_e y

lemma e_add (x y : ℝ) : Spec.e (x + y) = Spec.e x * Spec.e y := IntervalFourier_aux_e_add x y

lemma mem_dy (C : ℝ) (hC : 0 ≤ C) (z : ℕ) :
    z ∈ Spec.dy C ↔ ⌊C⌋₊ < z ∧ z ≤ ⌊2 * C⌋₊ := by
  simp only [Spec.dy, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  rw [Nat.floor_lt hC]; tauto

/-- Reindexing the progression by `t = (z - z₀)/m`. -/
lemma sum_prog (C : ℝ) (hC : 0 ≤ C) (m : ℕ) (hm : 1 ≤ m) (z0 : ℕ) (G : ℤ → ℂ) :
    ∑ z ∈ (Spec.dy C).filter (fun z : ℕ => (m : ℤ) ∣ (z : ℤ) - z0), G z
      = ∑ t ∈ Finset.Ioc (((⌊C⌋₊ : ℤ) - z0) / m) (((⌊2 * C⌋₊ : ℤ) - z0) / m),
          G (z0 + m * t) := by
  have hm0 : (0 : ℤ) < m := by exact_mod_cast hm
  refine Finset.sum_nbij' (fun z => ((z : ℤ) - z0) / m) (fun t => (z0 + m * t).toNat)
    ?_ ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, mem_dy C hC] at hz
    obtain ⟨⟨h1, h2⟩, ⟨c, hc⟩⟩ := hz
    simp only [Finset.mem_Ioc]
    rw [hc, Int.mul_ediv_cancel_left _ hm0.ne']
    constructor
    · rw [Int.ediv_lt_iff_lt_mul hm0]
      have : (⌊C⌋₊ : ℤ) < z := by exact_mod_cast h1
      linarith
    · rw [Int.le_ediv_iff_mul_le hm0]
      have : (z : ℤ) ≤ ⌊2 * C⌋₊ := by exact_mod_cast h2
      linarith
  · intro t ht
    simp only [Finset.mem_Ioc] at ht
    obtain ⟨h1, h2⟩ := ht
    rw [Int.ediv_lt_iff_lt_mul hm0] at h1
    rw [Int.le_ediv_iff_mul_le hm0] at h2
    have hpos : (0 : ℤ) ≤ z0 + m * t := by
      have : (0 : ℤ) ≤ (⌊C⌋₊ : ℤ) := Int.natCast_nonneg _
      linarith
    simp only [Finset.mem_filter, mem_dy C hC]
    have hcast : (((z0 + m * t).toNat : ℕ) : ℤ) = z0 + m * t := Int.toNat_of_nonneg hpos
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have : (⌊C⌋₊ : ℤ) < ((z0 + m * t).toNat : ℕ) := by rw [hcast]; linarith
      exact_mod_cast this
    · have : (((z0 + m * t).toNat : ℕ) : ℤ) ≤ (⌊2 * C⌋₊ : ℤ) := by rw [hcast]; linarith
      exact_mod_cast this
    · rw [hcast]; exact ⟨t, by ring⟩
  · intro z hz
    simp only [Finset.mem_filter] at hz
    obtain ⟨_, ⟨c, hc⟩⟩ := hz
    rw [hc, Int.mul_ediv_cancel_left _ hm0.ne']
    have : (z0 : ℤ) + m * c = z := by linarith
    rw [this]; simp
  · intro t ht
    simp only [Finset.mem_Ioc] at ht
    obtain ⟨h1, _⟩ := ht
    rw [Int.ediv_lt_iff_lt_mul hm0] at h1
    have hpos : (0 : ℤ) ≤ z0 + m * t := by
      have : (0 : ℤ) ≤ (⌊C⌋₊ : ℤ) := Int.natCast_nonneg _
      linarith
    rw [Int.toNat_of_nonneg hpos]
    rw [show (z0 : ℤ) + m * t - z0 = m * t by ring, Int.mul_ediv_cancel_left _ hm0.ne']
  · intro z hz
    simp only [Finset.mem_filter] at hz
    obtain ⟨_, ⟨c, hc⟩⟩ := hz
    rw [hc, Int.mul_ediv_cancel_left _ hm0.ne']
    congr 1; linarith

lemma sum_Ioc_range (a b : ℤ) (G : ℤ → ℂ) :
    ∑ t ∈ Finset.Ioc a b, G t = ∑ u ∈ range (b - a).toNat, G (a + 1 + u) := by
  symm
  refine Finset.sum_nbij' (fun u => a + 1 + u) (fun t => (t - a - 1).toNat) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_range] at hu
    simp only [Finset.mem_Ioc]
    have : (u : ℤ) < (b - a).toNat := by exact_mod_cast hu
    have h2 := Int.self_le_toNat (b - a)
    constructor <;> omega
  · intro t ht
    simp only [Finset.mem_Ioc] at ht
    simp only [Finset.mem_range]
    omega
  · intro u _
    rw [show a + 1 + (u : ℤ) - a - 1 = u by ring]; simp
  · intro t ht
    simp only [Finset.mem_Ioc] at ht
    rw [Int.toNat_of_nonneg (by omega)]; ring
  · intro u _; rfl

lemma card_le (C : ℝ) (hC : 0 ≤ C) (m : ℕ) (hm : 1 ≤ m) (z0 : ℕ) :
    (((((⌊2 * C⌋₊ : ℤ) - z0) / m - (((⌊C⌋₊ : ℤ) - z0) / m)).toNat : ℕ) : ℝ) ≤ C / m + 2 := by
  have hm0 : (0 : ℤ) < m := by exact_mod_cast hm
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set a := ((⌊C⌋₊ : ℤ) - z0) / m with ha
  set b := ((⌊2 * C⌋₊ : ℤ) - z0) / m with hb
  have hb1 : b * m ≤ (⌊2 * C⌋₊ : ℤ) - z0 := Int.ediv_mul_le _ hm0.ne'
  have ha1 : (⌊C⌋₊ : ℤ) - z0 < (a + 1) * m := by
    have := Int.lt_ediv_add_one_mul_self ((⌊C⌋₊ : ℤ) - z0) hm0
    linarith
  have hbR : (b : ℝ) * m ≤ (⌊2 * C⌋₊ : ℝ) - z0 := by exact_mod_cast hb1
  have haR : (⌊C⌋₊ : ℝ) - z0 < ((a : ℝ) + 1) * m := by exact_mod_cast ha1
  have hf1 : (⌊2 * C⌋₊ : ℝ) ≤ 2 * C := Nat.floor_le (by linarith)
  have hf2 : C < (⌊C⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one C
  have hdiff : ((b : ℝ) - a) * m < C + 1 + m := by nlinarith
  have hdiff' : (b : ℝ) - a < C / m + 1 + 1 := by
    have h3 : (b : ℝ) - a < (C + 1 + m) / m := by rw [lt_div_iff₀ hmR]; linarith
    have h4 : (C + 1 + m) / m = C / m + 1 / m + 1 := by field_simp
    have h5 : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one hmR]; exact_mod_cast hm
    linarith
  rcases le_or_gt (b - a) 0 with h | h
  · rw [Int.toNat_of_nonpos h]; simp; positivity
  · have hc : (((b - a).toNat : ℕ) : ℝ) = ((b - a : ℤ) : ℝ) := by
      rw [show (((b - a).toNat : ℕ) : ℝ) = (((b - a).toNat : ℤ) : ℝ) by norm_cast,
        Int.toNat_of_nonneg h.le]
    rw [hc]; push_cast; linarith

end TernaryAPAux

open TernaryAPAux in
/-- The two bounds for a progression sum in `(C, 2C]`. -/
theorem ap_sum_le (C : ℝ) (hC : 0 ≤ C) (m : ℕ) (hm : 1 ≤ m) (z0 : ℕ) (α : ℝ) :
    ‖∑ z ∈ (Spec.dy C).filter (fun z : ℕ => (m : ℤ) ∣ (z : ℤ) - z0), Spec.e (α * z)‖ ≤ C / m + 2
    ∧ (Spec.dnint (m * α) ≠ 0 →
      ‖∑ z ∈ (Spec.dy C).filter (fun z : ℕ => (m : ℤ) ∣ (z : ℤ) - z0), Spec.e (α * z)‖
        ≤ 1 / (2 * Spec.dnint (m * α))) := by
  have hs := sum_prog C hC m hm z0 (fun z : ℤ => Spec.e (α * z))
  simp only [Int.cast_natCast] at hs
  rw [hs, sum_Ioc_range]
  set a := ((⌊C⌋₊ : ℤ) - z0) / m
  set b := ((⌊2 * C⌋₊ : ℤ) - z0) / m
  have hrew : ∀ u : ℕ, Spec.e (α * ((z0 + m * (a + 1 + u) : ℤ) : ℝ))
      = Spec.e (α * ((z0 + m * (a + 1) : ℤ) : ℝ)) * Spec.e ((u : ℕ) * ((m : ℝ) * α)) := by
    intro u; rw [← e_add]; congr 1; push_cast; ring
  simp only [hrew]
  rw [← Finset.mul_sum, norm_mul, norm_e, one_mul]
  constructor
  · refine le_trans (norm_sum_le _ _) ?_
    simp only [norm_e, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact card_le C hC m hm z0
  · intro hd
    have := IntervalFourierAux.geom_dnint 0 (b - a).toNat ((m : ℝ) * α) hd
    rw [Finset.range_eq_Ico]
    exact this

/-- When `1 ≤ m ≤ C`, the progression sum is at most `3 (C/m) sawMin(C/m, mα)`. -/
theorem ap_sum_saw (C : ℝ) (m : ℕ) (hm : 1 ≤ m) (hmC : (m : ℝ) ≤ C) (z0 : ℕ) (α : ℝ) :
    ‖∑ z ∈ (Spec.dy C).filter (fun z : ℕ => (m : ℤ) ∣ (z : ℤ) - z0), Spec.e (α * z)‖
      ≤ 3 * (C / m) * sawMin (C / m) (m * α) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hC : 0 ≤ C := by linarith
  have hJ : 1 ≤ C / m := by rw [le_div_iff₀ (by linarith)]; linarith
  obtain ⟨h1, h2⟩ := ap_sum_le C hC m hm z0 α
  unfold sawMin
  split_ifs with hd
  · linarith
  · have hdpos : 0 < Spec.dnint (m * α) := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hd)
    rcases le_total 1 (1 / (C / m * Spec.dnint (m * α))) with hle | hle
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hle]
      have := h2 hd
      have hCpos : 0 < C := by linarith
      have e : 3 * (C / m) * (1 / (C / m * Spec.dnint (m * α))) = 3 / Spec.dnint (m * α) := by
        field_simp
      rw [e]
      have : 1 / (2 * Spec.dnint (m * α)) ≤ 3 / Spec.dnint (m * α) := by
        rw [div_le_div_iff₀ (by positivity) hdpos]; nlinarith
      linarith

end DigitSums.H1
