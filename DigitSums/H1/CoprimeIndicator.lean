import Mathlib
import DigitSums.H1.Defs

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

theorem CoprimeIndicator_aux_e_add (x y : ℝ) : Spec.e (x + y) = Spec.e x * Spec.e y := by
  unfold Spec.e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem CoprimeIndicator_aux_zeta (q : ℕ) (hq : 1 ≤ q) (m : ℤ) (k : ℕ) :
    Spec.e ((k : ℝ) * m / q) = (Complex.exp (2 * Real.pi * Complex.I * m / q)) ^ k := by
  unfold Spec.e
  rw [← Complex.exp_nat_mul]
  congr 1
  have : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp

theorem CoprimeIndicator_aux_sum (q : ℕ) (hq : 1 ≤ q) (m : ℤ) :
    ∑ k ∈ Finset.range q, Spec.e ((k : ℝ) * m / q) = if (q : ℤ) ∣ m then (q : ℂ) else 0 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [CoprimeIndicator_aux_zeta q hq m]
  set ζ := Complex.exp (2 * Real.pi * Complex.I * m / q) with hζ
  have hζq : ζ ^ q = 1 := by
    rw [hζ, ← Complex.exp_nat_mul]
    have : (q : ℂ) * (2 * Real.pi * Complex.I * m / q) = m * (2 * Real.pi * Complex.I) := by
      field_simp
    rw [this]
    exact Complex.exp_int_mul_two_pi_mul_I m
  by_cases hd : (q : ℤ) ∣ m
  · rw [if_pos hd]
    obtain ⟨t, ht⟩ := hd
    have : ζ = 1 := by
      rw [hζ, ht]
      have : 2 * (Real.pi : ℂ) * Complex.I * ((q * t : ℤ) : ℂ) / q = t * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I t
    simp [this]
  · rw [if_neg hd]
    have hne : ζ ≠ 1 := by
      intro h
      rw [hζ, Complex.exp_eq_one_iff] at h
      obtain ⟨n, hn⟩ := h
      apply hd
      refine ⟨n, ?_⟩
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have : (m : ℂ) = q * n := by
        rw [div_eq_iff hq0] at hn
        apply mul_left_cancel₀ hpi
        linear_combination hn
      exact_mod_cast this
    rw [geom_sum_eq hne, hζq]
    simp

theorem coprime_indicator_fourier (q : ℕ) (hq : 1 ≤ q) (n : ℤ) :
    (if IsCoprime n (q : ℤ) then (1 : ℂ) else 0)
      = (1 / (q : ℂ)) * ∑ k ∈ Finset.range q, ramanujan q k * Spec.e ((k : ℝ) * n / q) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have step : ∑ k ∈ Finset.range q, ramanujan q k * Spec.e ((k : ℝ) * n / q)
      = ∑ j ∈ (Finset.range q).filter (fun k => Nat.Coprime k q),
          (if (q : ℤ) ∣ (j : ℤ) + n then (q : ℂ) else 0) := by
    unfold ramanujan
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← CoprimeIndicator_aux_sum q hq ((j : ℤ) + n)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← CoprimeIndicator_aux_e_add]
    congr 1
    push_cast
    ring
  rw [step]
  -- reduce to counting
  have hcop_iff : ∀ j : ℕ, (q : ℤ) ∣ (j : ℤ) + n → (Nat.Coprime j q ↔ IsCoprime n (q : ℤ)) := by
    intro j hj
    obtain ⟨t, ht⟩ := hj
    have hn : n = (q : ℤ) * t - j := by linarith
    rw [Nat.coprime_comm, Nat.isCoprime_iff_coprime.symm]
    rw [isCoprime_comm]
    have h1 : IsCoprime (n : ℤ) (q : ℤ) ↔ IsCoprime (-(j : ℤ)) (q : ℤ) := by
      rw [hn, sub_eq_add_neg, add_comm]
      exact IsCoprime.add_mul_left_left_iff
    rw [h1, IsCoprime.neg_left_iff]
  by_cases hc : IsCoprime n (q : ℤ)
  · rw [if_pos hc]
    set j0 : ℕ := ((-n) % (q : ℤ)).toNat with hj0
    have hj0nn : 0 ≤ (-n) % (q : ℤ) := Int.emod_nonneg _ hqz
    have hj0z : (j0 : ℤ) = (-n) % (q : ℤ) := by rw [hj0]; exact Int.toNat_of_nonneg hj0nn
    have hj0lt : j0 < q := by
      have := Int.emod_lt_of_pos (-n) (by exact_mod_cast hq : (0 : ℤ) < q)
      omega
    have hdvd0 : (q : ℤ) ∣ (j0 : ℤ) + n :=
      ⟨-((-n) / (q : ℤ)), by rw [hj0z, Int.emod_def]; ring⟩
    have hmem : j0 ∈ (Finset.range q).filter (fun k => Nat.Coprime k q) := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hj0lt, (hcop_iff j0 hdvd0).mpr hc⟩
    rw [Finset.sum_eq_single_of_mem j0 hmem]
    · rw [if_pos hdvd0]; field_simp
    · intro j hj hne
      rw [Finset.mem_filter, Finset.mem_range] at hj
      rw [if_neg]
      intro hd
      apply hne
      have h3 : (q : ℤ) ∣ (j : ℤ) - j0 := by
        have := dvd_sub hd hdvd0
        simpa using this
      have : (j0 : ℤ) ≡ (j : ℤ) [ZMOD q] := Int.modEq_iff_dvd.mpr (by simpa using h3)
      exact ((Int.natCast_modEq_iff.mp this).symm).eq_of_lt_of_lt hj.1 hj0lt
  · rw [if_neg hc]
    symm
    rw [Finset.sum_eq_zero]
    · simp
    · intro j hj
      rw [Finset.mem_filter] at hj
      rw [if_neg]
      intro hd
      exact hc ((hcop_iff j hd).mp hj.2)

end DigitSums.H1
