import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.RamanujanFormula

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace RamanujanGcdAux

open ArithmeticFunction

/-- `e ↦ 1/e` on integers coprime to `s`, zero otherwise (multiplicative). -/
def fs (s : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun e => if Nat.Coprime e s then ((e : ℝ))⁻¹ else 0, by split_ifs <;> simp⟩

lemma fs_apply (s e : ℕ) : fs s e = if Nat.Coprime e s then ((e : ℝ))⁻¹ else 0 := rfl

lemma fs_mult (s : ℕ) : (fs s).IsMultiplicative := by
  refine ⟨by simp [fs_apply], fun {m n} _ => ?_⟩
  simp only [fs_apply, Nat.coprime_mul_iff_left]
  by_cases hm : m.Coprime s
  · by_cases hn : n.Coprime s
    · rw [if_pos ⟨hm, hn⟩, if_pos hm, if_pos hn]; push_cast; ring
    · rw [if_neg (fun h => hn h.2), if_neg hn, mul_zero]
  · rw [if_neg (fun h => hm h.1), if_neg hm, zero_mul]

lemma sum_bound (g s : ℕ) (hg : g ≠ 0) :
    |∑ e ∈ g.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℝ) * fs s e| ≤ 1 := by
  rw [← (fs_mult s).prodPrimeFactors_one_sub _ hg]
  have h01 : ∀ p ∈ g.primeFactors, 0 ≤ 1 - fs s p ∧ 1 - fs s p ≤ 1 := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
    rw [fs_apply]
    split_ifs
    · constructor
      · have : ((p : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
        linarith
      · have : 0 ≤ ((p : ℝ))⁻¹ := by positivity
        linarith
    · constructor <;> norm_num
  rw [abs_le]
  constructor
  · have := Finset.prod_nonneg fun p hp => (h01 p hp).1
    linarith
  · exact Finset.prod_le_one₀ (fun p hp => (h01 p hp).1) (fun p hp => (h01 p hp).2)

lemma moebius_mul_eq (e s : ℕ) :
    (ArithmeticFunction.moebius (e * s) : ℤ) =
      if Nat.Coprime e s then ArithmeticFunction.moebius e * ArithmeticFunction.moebius s
      else 0 := by
  split_ifs with h
  · exact isMultiplicative_moebius.map_mul_of_coprime h
  · apply moebius_eq_zero_of_not_squarefree
    intro hsq
    exact h (Nat.squarefree_mul_iff.mp hsq).1

end RamanujanGcdAux

open RamanujanGcdAux in
theorem ramanujan_norm_le_gcd (r : ℕ) (hr : 1 ≤ r) (n : ℤ) :
    ‖ramanujan r n‖ ≤ (Int.gcd n r : ℝ) := by
  rw [ramanujan_eq r hr n]
  set g := Int.gcd n r with hgdef
  have hgr : g ∣ r := by
    have := Int.gcd_dvd_right n (r : ℤ)
    exact_mod_cast this
  have hg0 : g ≠ 0 := by
    rintro h
    rw [h] at hgr
    have := Nat.eq_zero_of_zero_dvd hgr
    omega
  obtain ⟨s, hs⟩ := hgr
  have hset : r.divisors.filter (fun d : ℕ => (d : ℤ) ∣ n) = g.divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdr, _⟩, hdn⟩
      exact ⟨Int.dvd_gcd hdn (Int.natCast_dvd_natCast.mpr hdr), hg0⟩
    · rintro ⟨hdg, _⟩
      refine ⟨⟨dvd_trans hdg ⟨s, hs⟩, by omega⟩, ?_⟩
      exact dvd_trans (Int.natCast_dvd_natCast.mpr hdg) (Int.gcd_dvd_left n r)
  rw [hset, ← Nat.sum_div_divisors g]
  have hterm : ∀ e ∈ g.divisors,
      (((g / e : ℕ) : ℕ) : ℂ) * ((ArithmeticFunction.moebius (r / (g / e)) : ℤ) : ℂ) =
        (((g : ℝ) * (ArithmeticFunction.moebius s : ℝ) *
          (((ArithmeticFunction.moebius e : ℤ) : ℝ) * fs s e) : ℝ) : ℂ) := by
    intro e he
    have heg : e ∣ g := Nat.dvd_of_mem_divisors he
    have hepos : 0 < e := Nat.pos_of_mem_divisors he
    have hge : g / e * e = g := Nat.div_mul_cancel heg
    have hgepos : 0 < g / e := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hg0) heg) hepos
    have hrd : r / (g / e) = e * s := by
      have hr' : r = g / e * (e * s) := by rw [hs, ← Nat.mul_assoc, hge]
      rw [hr', Nat.mul_div_cancel_left _ hgepos]
    rw [hrd, moebius_mul_eq, fs_apply]
    have hcast : (((g / e : ℕ)) : ℂ) = (g : ℂ) / (e : ℂ) := by
      rw [Nat.cast_div heg (by exact_mod_cast hepos.ne')]
    have he0 : (e : ℂ) ≠ 0 := by exact_mod_cast hepos.ne'
    split_ifs
    · rw [hcast]
      push_cast
      field_simp
    · simp
  rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
    ← Finset.mul_sum, abs_mul, abs_mul]
  have h1 : |(ArithmeticFunction.moebius s : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have h2 := sum_bound g s hg0
  have hg : |(g : ℝ)| = g := abs_of_nonneg (by positivity)
  rw [hg]
  have hgnn : (0 : ℝ) ≤ g := by positivity
  calc (g : ℝ) * |(ArithmeticFunction.moebius s : ℝ)| *
        |∑ e ∈ g.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℝ) * fs s e|
      ≤ (g : ℝ) * 1 * 1 := by gcongr
    _ = g := by ring

end DigitSums.H1
