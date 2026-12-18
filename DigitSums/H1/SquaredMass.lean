import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.DivisorMass
import DigitSums.H1.P2Subpower

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

open Classical in
/-- The pair mass `M_T` of thm:quarter (weights `2/a · 2/b`, reduced fractions with denominators `≤ 2A`). -/
def pairMass (A : ℝ) (T : ℚ) : ℝ :=
  ∑ ab ∈ (Finset.Icc 1 ⌊2 * A⌋₊ ×ˢ Finset.Icc 1 ⌊2 * A⌋₊),
    ∑ uv ∈ ((Finset.range ab.1 ×ˢ Finset.range ab.2).filter (fun uv : ℕ × ℕ =>
        Nat.Coprime uv.1 ab.1 ∧ Nat.Coprime uv.2 ab.2 ∧
        ∃ z : ℤ, (uv.2 : ℚ) / ab.2 - (uv.1 : ℚ) / ab.1 = T + z)),
      (2 / (ab.1 : ℝ)) * (2 / (ab.2 : ℝ))

namespace SquaredMassAux

lemma pairMass_nonneg (A : ℝ) (T : ℚ) : 0 ≤ pairMass A T := by
  unfold pairMass
  refine Finset.sum_nonneg (fun ab _ => Finset.sum_nonneg (fun uv _ => by positivity))

lemma den_div (u r : ℕ) (hr : 0 < r) (h : Nat.Coprime u r) : ((u : ℚ) / r).den = r := by
  have := Rat.den_div_eq_of_coprime (a := (u : ℤ)) (b := (r : ℤ)) (by exact_mod_cast hr)
    (by simpa using h)
  simpa using this

lemma log_bound (ε : ℝ) (hε : 0 < ε) (A : ℝ) (hA : 1 ≤ A) :
    1 + Real.log (4 * A ^ 2) ≤ (1 + Real.log 4 + 6 / ε) * A ^ (ε / 3) := by
  have hA0 : 0 < A := by linarith
  have hlog : Real.log (4 * A ^ 2) = Real.log 4 + 2 * Real.log A := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have h1 : Real.log A ≤ A ^ (ε / 3) / (ε / 3) :=
    Real.log_le_rpow_div hA0.le (by positivity)
  have hp : 1 ≤ A ^ (ε / 3) := Real.one_le_rpow hA (by positivity)
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h2 : 2 * Real.log A ≤ 6 / ε * A ^ (ε / 3) := by
    have : A ^ (ε / 3) / (ε / 3) = 3 / ε * A ^ (ε / 3) := by field_simp
    rw [this] at h1
    have : 2 * (3 / ε * A ^ (ε / 3)) = 6 / ε * A ^ (ε / 3) := by ring
    linarith
  rw [hlog]
  have h3 : 0 ≤ 6 / ε := by positivity
  nlinarith

end SquaredMassAux

theorem squared_mass (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ A : ℝ, 1 ≤ A →
      (∑ r ∈ Finset.Icc 1 ⌊4 * A ^ 2⌋₊, ∑ u ∈ (Finset.range r).filter (fun u : ℕ => Nat.Coprime u r),
        (pairMass A ((u : ℚ) / r)) ^ 2) ≤ C * A ^ ε := by
  obtain ⟨C0, hC0⟩ := pair_mass_bound (ε / 3) (by positivity)
  refine ⟨C0 ^ 2 * (1 + Real.log 4 + 6 / ε), ?_⟩
  intro A hA
  have hA0 : 0 < A := by linarith
  have hpp : 0 < A ^ (ε / 3) := Real.rpow_pos_of_pos hA0 _
  have hsq : (A ^ (ε / 3)) ^ 2 = A ^ (2 * (ε / 3)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA0.le]; push_cast; ring_nf
  have hkey : ∀ r ∈ Finset.Icc 1 ⌊4 * A ^ 2⌋₊,
      ∑ u ∈ (Finset.range r).filter (fun u : ℕ => Nat.Coprime u r),
        (pairMass A ((u : ℚ) / r)) ^ 2 ≤ C0 ^ 2 * (A ^ (ε / 3)) ^ 2 / r := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
    have hterm : ∀ u ∈ (Finset.range r).filter (fun u : ℕ => Nat.Coprime u r),
        (pairMass A ((u : ℚ) / r)) ^ 2 ≤ C0 ^ 2 * (A ^ (ε / 3)) ^ 2 / (r : ℝ) ^ 2 := by
      intro u hu
      have hcop := (Finset.mem_filter.mp hu).2
      have hb := hC0 A hA ((u : ℚ) / r)
      rw [SquaredMassAux.den_div u r hr1 hcop] at hb
      have h0 := SquaredMassAux.pairMass_nonneg A ((u : ℚ) / r)
      have hb' : pairMass A ((u : ℚ) / r) ≤ C0 * A ^ (ε / 3) / r := by
        unfold pairMass; convert hb using 1
      calc (pairMass A ((u : ℚ) / r)) ^ 2 ≤ (C0 * A ^ (ε / 3) / r) ^ 2 :=
            pow_le_pow_left₀ h0 hb' 2
        _ = _ := by ring
    calc _ ≤ ∑ u ∈ (Finset.range r).filter (fun u : ℕ => Nat.Coprime u r),
          C0 ^ 2 * (A ^ (ε / 3)) ^ 2 / (r : ℝ) ^ 2 := Finset.sum_le_sum hterm
      _ = (((Finset.range r).filter (fun u : ℕ => Nat.Coprime u r)).card : ℝ) *
          (C0 ^ 2 * (A ^ (ε / 3)) ^ 2 / (r : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (r : ℝ) * (C0 ^ 2 * (A ^ (ε / 3)) ^ 2 / (r : ℝ) ^ 2) := by
          gcongr
          calc _ ≤ (Finset.range r).card := Finset.card_filter_le _ _
            _ = r := Finset.card_range r
      _ = _ := by field_simp
  calc _ ≤ ∑ r ∈ Finset.Icc 1 ⌊4 * A ^ 2⌋₊, C0 ^ 2 * (A ^ (ε / 3)) ^ 2 / (r : ℝ) :=
        Finset.sum_le_sum hkey
    _ = C0 ^ 2 * (A ^ (ε / 3)) ^ 2 * ∑ r ∈ Finset.Icc 1 ⌊4 * A ^ 2⌋₊, (1 : ℝ) / r := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => by ring)
    _ ≤ C0 ^ 2 * (A ^ (ε / 3)) ^ 2 * (1 + Real.log 4 + 6 / ε) * A ^ (ε / 3) := by
        have hh := P2SubpowerAux.harm_le ⌊4 * A ^ 2⌋₊
        have hlg : Real.log (⌊4 * A ^ 2⌋₊ : ℕ) ≤ Real.log (4 * A ^ 2) := by
          rcases Nat.eq_zero_or_pos ⌊4 * A ^ 2⌋₊ with h | h
          · rw [h]; simp; exact Real.log_nonneg (by nlinarith)
          · exact Real.log_le_log (by exact_mod_cast h) (Nat.floor_le (by positivity))
        have hb := SquaredMassAux.log_bound ε hε A hA
        have hnn : 0 ≤ C0 ^ 2 * (A ^ (ε / 3)) ^ 2 := by positivity
        calc _ ≤ C0 ^ 2 * (A ^ (ε / 3)) ^ 2 * ((1 + Real.log 4 + 6 / ε) * A ^ (ε / 3)) := by
              gcongr; linarith
          _ = _ := by ring
    _ = C0 ^ 2 * (1 + Real.log 4 + 6 / ε) * A ^ ε := by
        have : A ^ ε = A ^ (2 * (ε / 3)) * A ^ (ε / 3) := by
          rw [← Real.rpow_add hA0]; ring_nf
        rw [this, ← hsq]; ring

end DigitSums.H1
