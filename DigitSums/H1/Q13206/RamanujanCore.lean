import Mathlib

/-!
# Q13206: finite algebraic core of the Poisson–Ramanujan majorant identity

`1_{(n,q)=1} = ∑_{d | q} (μ(d)/d) ∑_{r' mod d} e(r' n / d)` (used in the proof of `thm:collective-level`,
Step 1, to expand `1_{(n,q)=1}` before Poisson summation), and the orthogonality
`∑_{r < d} e(r n/d) = d · 1_{d | n}` it rests on.
-/

open Finset
open scoped BigOperators

namespace DigitSums.H1.Q13206.RamanujanCore

/-- `∑_{r<d} e(rn/d) = d` if `d ∣ n`, and `0` otherwise. -/
theorem sum_exp_mod (d : ℕ) (hd : 0 < d) (n : ℤ) :
    ∑ r ∈ range d, Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) * n / d)) =
      if (d : ℤ) ∣ n then (d : ℂ) else 0 := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  set x : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) / d)) with hx
  have hterm : ∀ r ∈ range d, Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) * n / d)) = x ^ r := by
    intro r _
    rw [hx, ← Complex.exp_natCast_mul]; congr 1; field_simp
  rw [Finset.sum_congr rfl hterm]
  have hxd : x ^ d = 1 := by
    rw [hx, ← Complex.exp_natCast_mul]
    have : (d : ℂ) * (2 * Real.pi * Complex.I * ((n : ℂ) / d)) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  by_cases hdn : (d : ℤ) ∣ n
  · obtain ⟨k, hk⟩ := id hdn
    have : x = 1 := by
      rw [hx, ← Complex.exp_int_mul_two_pi_mul_I k]
      congr 1
      rw [hk]; push_cast; field_simp
    rw [this]; simp [hdn]
  · have hne : x ≠ 1 := by
      intro h1
      apply hdn
      rw [hx, Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      refine ⟨k, ?_⟩
      have : (n : ℂ) = d * k := by
        have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
        field_simp at hk
        linear_combination hk
      exact_mod_cast this
    rw [geom_sum_eq hne, hxd]; simp [hdn]

/-- `1_{(n,q)=1} = ∑_{d | q} (μ(d)/d) ∑_{r mod d} e(rn/d)`. -/
theorem coprime_indicator_fourier (q : ℕ) (hq : 0 < q) (n : ℕ) :
    (if Nat.Coprime n q then (1 : ℂ) else 0) =
      ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) / d *
        ∑ r ∈ range d, Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) * n / d)) := by
  have h1 : ∀ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) / d *
        ∑ r ∈ range d, Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) * n / d)) =
      if d ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0 := by
    intro d hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
    have := sum_exp_mod d hdpos (n : ℤ)
    push_cast at this
    rw [this]
    by_cases hdn : d ∣ n
    · have : (d : ℤ) ∣ (n : ℤ) := by exact_mod_cast hdn
      simp [hdn, this]; field_simp
    · have : ¬ (d : ℤ) ∣ (n : ℤ) := by exact_mod_cast hdn
      simp [hdn, this]
  rw [Finset.sum_congr rfl h1]
  -- ∑_{d | q, d | n} μ(d) = ∑_{d | gcd(n,q)} μ(d) = [gcd = 1]
  have h2 : ∑ d ∈ q.divisors, (if d ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) =
      ∑ d ∈ (Nat.gcd n q).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdq, hq0⟩, hdn⟩
      exact ⟨Nat.dvd_gcd hdn hdq, by
        intro h0; exact hq0 (Nat.eq_zero_of_gcd_eq_zero_right h0)⟩
    · rintro ⟨hd, hg0⟩
      exact ⟨⟨hd.trans (Nat.gcd_dvd_right _ _), hq.ne'⟩, hd.trans (Nat.gcd_dvd_left _ _)⟩
  rw [h2]
  have h3 : ∑ d ∈ (Nat.gcd n q).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) =
      (((∑ d ∈ (Nat.gcd n q).divisors, ArithmeticFunction.moebius d : ℤ)) : ℂ) := by push_cast; rfl
  rw [h3]
  have h4 : (∑ d ∈ (Nat.gcd n q).divisors, ArithmeticFunction.moebius d : ℤ) =
      if Nat.gcd n q = 1 then 1 else 0 := by
    have : ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) = 1 := ArithmeticFunction.moebius_mul_coe_zeta
    have h5 := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd n q)) this
    simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h5
    rw [h5]
  rw [h4]
  by_cases hc : Nat.Coprime n q <;> simp [hc, Nat.Coprime] at *

end DigitSums.H1.Q13206.RamanujanCore
