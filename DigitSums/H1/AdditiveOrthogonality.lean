import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.CoprimeIndicator

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

theorem AdditiveOrthogonality_aux_e_zero : Spec.e 0 = 1 := by
  simp [Spec.e]

theorem AdditiveOrthogonality_aux_ram_zero (q : ℕ) : ramanujan q 0 = (Nat.totient q : ℂ) := by
  unfold ramanujan
  simp only [Spec.e, Int.cast_zero, mul_zero, zero_div, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rw [Nat.totient]
  congr 1
  ext k
  simp [Nat.coprime_comm]

theorem AdditiveOrthogonality_aux_point (q : ℕ) (hq : 1 ≤ q) (a p m : ℕ) (x : ℂ) :
    (if p * m ≡ a [MOD q] then x else 0)
      - (1 / (Nat.totient q : ℂ)) * (if Nat.Coprime (p * m) q then x else 0)
    = (1 / (q : ℂ)) * ∑ k ∈ Finset.Ico 1 q,
        (Spec.e (-((k : ℝ) * a / q)) - ramanujan q k / (Nat.totient q : ℂ)) *
          Spec.e ((k : ℝ) * ((p * m : ℕ) : ℤ) / q) * x := by
  have hφ : (Nat.totient q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq).ne'
  have h1 : (if p * m ≡ a [MOD q] then (1 : ℂ) else 0)
      = (1 / (q : ℂ)) * ∑ k ∈ Finset.range q,
          Spec.e (-((k : ℝ) * a / q)) * Spec.e ((k : ℝ) * ((p * m : ℕ) : ℤ) / q) := by
    have := CoprimeIndicator_aux_sum q hq (((p * m : ℕ) : ℤ) - a)
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hiff : p * m ≡ a [MOD q] ↔ (q : ℤ) ∣ ((p * m : ℕ) : ℤ) - a := by
      rw [Nat.modEq_iff_dvd, ← dvd_neg]; simp
    simp only [← CoprimeIndicator_aux_e_add] at *
    have e2 : ∀ k ∈ Finset.range q, Spec.e (-((k : ℝ) * a / q) + (k : ℝ) * ((p * m : ℕ) : ℤ) / q)
        = Spec.e ((k : ℝ) * ((((p * m : ℕ) : ℤ) - a : ℤ)) / q) := by
      intro k _
      congr 1; push_cast; ring
    rw [Finset.sum_congr rfl e2, this]
    by_cases h : p * m ≡ a [MOD q]
    · rw [if_pos h, if_pos (hiff.mp h)]; field_simp
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]; simp
  have h2 := coprime_indicator_fourier q hq ((p * m : ℕ) : ℤ)
  have hc : IsCoprime (((p * m : ℕ) : ℤ)) (q : ℤ) ↔ Nat.Coprime (p * m) q :=
    Nat.isCoprime_iff_coprime
  rw [if_congr hc rfl rfl] at h2
  have hx : ∀ (P : Prop) [Decidable P], (if P then x else 0) = (if P then (1 : ℂ) else 0) * x := by
    intro P _; split_ifs <;> simp
  rw [hx, hx, h1, h2]
  have hr : Finset.range q = insert 0 (Finset.Ico 1 q) := by
    ext k; simp; omega
  have h0 : (0 : ℕ) ∉ Finset.Ico 1 q := by simp
  have hmerge : (1 / (q : ℂ) * ∑ k ∈ Finset.range q,
          Spec.e (-((k : ℝ) * a / q)) * Spec.e ((k : ℝ) * ((p * m : ℕ) : ℤ) / q)) * x
        - 1 / (Nat.totient q : ℂ) * ((1 / (q : ℂ) * ∑ k ∈ Finset.range q,
          ramanujan q k * Spec.e ((k : ℝ) * ((p * m : ℕ) : ℤ) / q)) * x)
      = (1 / (q : ℂ)) * ∑ k ∈ Finset.range q,
        (Spec.e (-((k : ℝ) * a / q)) - ramanujan q k / (Nat.totient q : ℂ)) *
          Spec.e ((k : ℝ) * ((p * m : ℕ) : ℤ) / q) * x := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hmerge, hr, Finset.sum_insert h0]
  have hz : (Spec.e (-(((0 : ℕ) : ℝ) * a / q)) - ramanujan q ((0 : ℕ) : ℤ) / (Nat.totient q : ℂ)) = 0 := by
    have : (-(((0 : ℕ) : ℝ) * a / q)) = 0 := by simp
    rw [this, AdditiveOrthogonality_aux_e_zero]
    simp only [Nat.cast_zero, AdditiveOrthogonality_aux_ram_zero, div_self hφ, sub_self]
  rw [hz]
  simp

theorem AdditiveOrthogonality_aux_noncop (q : ℕ) (a : ℕ) (ha : Nat.Coprime a q) (p m : ℕ)
    (hp : ¬ Nat.Coprime p q) (x : ℂ) :
    (if p * m ≡ a [MOD q] then x else 0)
      - (1 / (Nat.totient q : ℂ)) * (if Nat.Coprime (p * m) q then x else 0) = 0 := by
  have hn : ¬ Nat.Coprime (p * m) q := fun h => hp ((Nat.coprime_mul_iff_left.mp h).1)
  have hn2 : ¬ p * m ≡ a [MOD q] := by
    intro h
    apply hn
    have := Nat.ModEq.gcd_eq h
    unfold Nat.Coprime
    rw [this]; exact ha
  rw [if_neg hn, if_neg hn2]; simp

theorem additive_orthogonality (q : ℕ) (hq : 1 ≤ q) (a : ℕ) (ha : Nat.Coprime a q)
    (P M : Finset ℕ) (α β : ℕ → ℂ) (θ : ℝ) :
    (∑ p ∈ P, ∑ m ∈ M, if p * m ≡ a [MOD q] then α p * β m * Spec.e ((p : ℝ) * m * θ) else 0)
      - (1 / (Nat.totient q : ℂ)) *
        (∑ p ∈ P, ∑ m ∈ M,
          if Nat.Coprime (p * m) q then α p * β m * Spec.e ((p : ℝ) * m * θ) else 0)
    = (1 / (q : ℂ)) * ∑ k ∈ Finset.Ico 1 q,
        (Spec.e (-((k : ℝ) * a / q)) - ramanujan q k / (Nat.totient q : ℂ)) *
          ∑ p ∈ P.filter (fun p : ℕ => Nat.Coprime p q),
            α p * ∑ m ∈ M, β m * Spec.e ((p : ℝ) * m * (θ + (k : ℝ) / q)) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have step1 : ∀ p ∈ P, (∑ m ∈ M, if p * m ≡ a [MOD q] then α p * β m * Spec.e ((p : ℝ) * m * θ) else 0)
      - (1 / (Nat.totient q : ℂ)) * (∑ m ∈ M,
          if Nat.Coprime (p * m) q then α p * β m * Spec.e ((p : ℝ) * m * θ) else 0)
      = if Nat.Coprime p q then (1 / (q : ℂ)) * ∑ k ∈ Finset.Ico 1 q,
        (Spec.e (-((k : ℝ) * a / q)) - ramanujan q k / (Nat.totient q : ℂ)) *
          (α p * ∑ m ∈ M, β m * Spec.e ((p : ℝ) * m * (θ + (k : ℝ) / q))) else 0 := by
    intro p _
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    by_cases hp : Nat.Coprime p q
    · rw [if_pos hp]
      have : ∀ m ∈ M, (if p * m ≡ a [MOD q] then α p * β m * Spec.e ((p : ℝ) * m * θ) else 0)
          - (1 / (Nat.totient q : ℂ)) * (if Nat.Coprime (p * m) q then α p * β m * Spec.e ((p : ℝ) * m * θ) else 0)
          = (1 / (q : ℂ)) * ∑ k ∈ Finset.Ico 1 q,
        (Spec.e (-((k : ℝ) * a / q)) - ramanujan q k / (Nat.totient q : ℂ)) *
          (β m * (α p * Spec.e ((p : ℝ) * m * (θ + (k : ℝ) / q)))) := by
        intro m _
        rw [AdditiveOrthogonality_aux_point q hq a p m]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        have h : (p : ℝ) * m * (θ + (k : ℝ) / q) = p * m * θ + (k : ℝ) * (((p * m : ℕ) : ℤ) : ℝ) / q := by
          push_cast; ring
        rw [h, CoprimeIndicator_aux_e_add]
        push_cast
        ring
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    · rw [if_neg hp]
      exact Finset.sum_eq_zero fun m _ => AdditiveOrthogonality_aux_noncop q a ha p m hp _
  rw [Finset.sum_congr rfl step1, ← Finset.sum_filter]
  simp only [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]

end DigitSums.H1
