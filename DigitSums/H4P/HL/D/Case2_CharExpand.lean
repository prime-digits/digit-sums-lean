import Mathlib
import DigitSums.H4P.HL.D.Case2_FromLift

/-!
# Case 2 of `lem:grh-L2`: towards the character expansion (Duet D), first building block

Paper: `final-papers/v7.1/H4-final-v7.1.tex`, l.265–270: "Expanding `e(an/q)` on `(n,q) = 1` into
… Dirichlet characters …". The subtraction `μ(q) y / φ(q)` in the lift (l.263) is matched by the
principal-character term of the expansion `e(an/q) = φ(q)^{-1} ∑_χ τ(χ̄) χ(a) χ(n)` only because
`τ(χ̄₀) = ∑_{x mod q, (x,q)=1} e(x/q) = μ(q)` (Ramanujan's sum `c_q(1)`). The paper uses this
silently; it is not in Mathlib. This file proves it:

* `sum_e_range`: `∑_{y<m} e(y/m) = 1_{m=1}` (`m ≥ 1`);
* `ramanujan_one`: `∑_{x<q, (x,q)=1} e(x/q) = μ(q)` (`q ≥ 1`).

The rest of the character expansion (`LiftMeanSquare` from the GRH short-interval mean square
G11) is NOT done here (time box).
-/

open Finset
open H4P.SpecHL

namespace H4P.HL.D.Case2

/-- `∑_{y<m} e(y/m) = 1_{m=1}` for `m ≥ 1`. -/
theorem sum_e_range (m : ℕ) (hm : 1 ≤ m) :
    ∑ y ∈ range m, e ((y : ℝ) / m) = if m = 1 then 1 else 0 := by
  split_ifs with h1
  · subst h1; simp [e]
  · have hm2 : 2 ≤ m := by omega
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    set ζ := e (1 / (m : ℝ)) with hζ
    have hpow : ∀ y : ℕ, e ((y : ℝ) / m) = ζ ^ y := by
      intro y
      rw [hζ, ← e_pow]; congr 1; ring
    simp_rw [hpow]
    have hβ : |1 / (m : ℝ)| ≤ 1 / 2 := by
      rw [abs_of_pos (by positivity), div_le_div_iff₀ hm0 (by norm_num)]
      exact_mod_cast (show 1 * 2 ≤ 1 * m by omega)
    have hne := norm_e_sub_one_ge (1 / (m : ℝ)) hβ
    have hζ1 : ζ ≠ 1 := by
      intro h
      rw [← hζ, h, sub_self, norm_zero] at hne
      have : 0 < |1 / (m : ℝ)| := by rw [abs_of_pos (by positivity)]; positivity
      linarith
    have hζm : ζ ^ m = 1 := by
      rw [← hpow, div_self hm0.ne']
      simp [e]
    rw [geom_sum_eq hζ1, hζm, sub_self, zero_div]

/-- `∑_{d | n} μ(d) = 1_{n=1}`. -/
lemma sum_divisors_moebius (n : ℕ) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℂ => f n)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  rw [← h]
  apply sum_congr rfl; intro d _; simp

/-- **Ramanujan's sum `c_q(1) = μ(q)`.** `∑_{0 ≤ x < q, (x,q)=1} e(x/q) = μ(q)` for `q ≥ 1`. -/
theorem ramanujan_one (q : ℕ) (hq : 1 ≤ q) :
    ∑ x ∈ (range q).filter (fun x => Nat.Coprime x q), e ((x : ℝ) / q) =
      (ArithmeticFunction.moebius q : ℂ) := by
  have hq0 : q ≠ 0 := by omega
  -- step 1: insert `∑_{d | (x,q)} μ(d)`
  have h1 : ∑ x ∈ (range q).filter (fun x => Nat.Coprime x q), e ((x : ℝ) / q) =
      ∑ x ∈ range q, ∑ d ∈ q.divisors,
        (if d ∣ x then (ArithmeticFunction.moebius d : ℂ) * e ((x : ℝ) / q) else 0) := by
    rw [sum_filter]
    apply sum_congr rfl; intro x _
    have hg : ∑ d ∈ q.divisors,
        (if d ∣ x then (ArithmeticFunction.moebius d : ℂ) * e ((x : ℝ) / q) else 0) =
        (∑ d ∈ (Nat.gcd x q).divisors, (ArithmeticFunction.moebius d : ℂ)) * e ((x : ℝ) / q) := by
      rw [sum_mul, ← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext d
      simp only [mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hdq, _⟩, hdx⟩
        exact ⟨Nat.dvd_gcd hdx hdq, Nat.gcd_ne_zero_right hq0⟩ -- d ∣ gcd
      · rintro ⟨hd, _⟩
        exact ⟨⟨(Nat.dvd_gcd_iff.mp hd).2, hq0⟩, (Nat.dvd_gcd_iff.mp hd).1⟩
    rw [hg, sum_divisors_moebius]
    unfold Nat.Coprime
    split_ifs <;> simp
  rw [h1, sum_comm]
  -- step 2: the inner sum over multiples of `d`
  have h2 : ∀ d ∈ q.divisors, ∑ x ∈ range q,
      (if d ∣ x then (ArithmeticFunction.moebius d : ℂ) * e ((x : ℝ) / q) else 0) =
      (ArithmeticFunction.moebius d : ℂ) * (if q / d = 1 then 1 else 0) := by
    intro d hd
    have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    obtain ⟨m, hm⟩ := hdq
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; omega
      · exact h
    have hqd : q / d = m := by rw [hm]; exact Nat.mul_div_cancel_left m hd0
    rw [hqd, ← sum_e_range m hm1, mul_sum, ← sum_filter]
    have himg : (range q).filter (fun x => d ∣ x) = (range m).image (fun y => d * y) := by
      ext x
      simp only [mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨hx, y, rfl⟩
        refine ⟨y, ?_, rfl⟩
        rw [hm] at hx
        exact Nat.lt_of_mul_lt_mul_left hx
      · rintro ⟨y, hy, rfl⟩
        refine ⟨?_, dvd_mul_right d y⟩
        rw [hm]; exact Nat.mul_lt_mul_of_pos_left hy hd0
    rw [himg, sum_image (fun y _ z _ h => Nat.eq_of_mul_eq_mul_left hd0 h)]
    apply sum_congr rfl; intro y _
    congr 2
    have hd0' : (0 : ℝ) < d := by exact_mod_cast hd0
    have hm0' : (0 : ℝ) < m := by exact_mod_cast hm1
    rw [hm]; push_cast; field_simp
  rw [sum_congr rfl h2, sum_eq_single q]
  · rw [Nat.div_self (by omega), ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one]
  · intro d hd hdq
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have : q / d ≠ 1 := by
      intro h
      apply hdq
      have := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
      rw [h, one_mul] at this; exact this
    simp [this]
  · intro h; exact absurd (Nat.mem_divisors_self q hq0) h

end H4P.HL.D.Case2

#print axioms H4P.HL.D.Case2.ramanujan_one
