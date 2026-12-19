import Mathlib
import DigitSums.H1A.ColumnFinalRows

/-!
# Type I sums (`ColumnFinalTypeI`, step G9b)

Rows are split into dyadic blocks `[2^i, 2^{i+1})`; good rows get the column bound, bad rows
(at most a `2^{-W₀}` proportion, `bad_rows`) the trivial bound.
-/

namespace ColumnCS

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler
open scoped BigOperators ComplexConjugate

noncomputable section

namespace ColSetting

variable (Q : ColSetting)

/-- The rest constant of the row sums. -/
def Brest : ℝ := (2 ^ (Q.P.F + 1) + 12 * 4 ^ Q.P.b * Q.C1) / 2 ^ Q.P.W₀

lemma C1_nonneg : 0 ≤ Q.C1 := by unfold C1; positivity

lemma Brest_nonneg : 0 ≤ Q.Brest := by unfold Brest; have := Q.C1_nonneg; positivity

lemma fib_sub (N i : ℕ) : (Icc 1 N).filter (fun a => Nat.log 2 a = i) ⊆ Ico (2 ^ i) (2 * 2 ^ i) := by
  intro b hb
  obtain ⟨hbI, hlog⟩ := mem_filter.mp hb
  have hb0 : b ≠ 0 := by have := (mem_Icc.mp hbI).1; omega
  refine mem_Ico.mpr ⟨?_, ?_⟩
  · rw [← hlog]; exact Nat.pow_log_le_self 2 hb0
  · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) b
    rw [hlog, pow_succ] at this; linarith

open Classical in
/-- **One dyadic block of a Type I sum.** -/
theorem typeI_block (Amax : ℕ) (hAn : Amax ≤ 2 ^ Q.P.n)
    (hsmall : ∀ i, 2 ^ i ≤ Amax → i + 3 * Q.P.l + Q.Lam0 + Q.P.W₀ ≤ Q.P.n)
    (c : ℕ → ℝ) (hc : ∀ a, |c a| ≤ Q.P.n) (hc0 : ∀ a, Amax < a → c a = 0)
    (Fr : ℕ → ℝ) (hF0 : ∀ a, 0 ≤ Fr a) (hFeven : ∀ a, a % 2 = 0 → Fr a = 0)
    (hFgood : ∀ i a, 2 ^ i ≤ a → a % 2 = 1 → a ≤ Amax → Q.goodRow i a →
      Fr a ≤ Q.P.n * (((2 : ℝ) ^ Q.P.n / a + 1) * (Q.M * Q.Bp) +
        2 ^ (3 * Q.P.l) * (Q.Lp i : ℝ) * Q.M0))
    (hFtriv : ∀ a, 1 ≤ a → a ≤ Amax → Fr a ≤ Q.P.n * (((2 : ℝ) ^ Q.P.n / a + 1) * Q.M0))
    (i : ℕ) :
    ∑ a ∈ (Icc 1 (2 ^ Q.P.n)).filter (fun a => Nat.log 2 a = i), |c a| * Fr a ≤
      Q.P.n * Q.P.n * 2 ^ Q.P.n * (2 * (Q.M * Q.Bp) + Q.Brest * Q.M0) := by
  set fib := (Icc 1 (2 ^ Q.P.n)).filter (fun a => Nat.log 2 a = i)
  have hfib := fib_sub (2 ^ Q.P.n) i
  have hBp := Q.Bp_nonneg
  have hM := Q.hM
  have hM0 := Q.hM0
  have hn0 : (0 : ℝ) ≤ Q.P.n := by positivity
  have hRHS : 0 ≤ (Q.P.n : ℝ) * Q.P.n * 2 ^ Q.P.n * (2 * (Q.M * Q.Bp) + Q.Brest * Q.M0) := by
    have := Q.Brest_nonneg; positivity
  by_cases hA : 2 ^ i ≤ Amax
  swap
  · rw [sum_eq_zero fun a ha => by
      rw [hc0 a (by have := (mem_Ico.1 (hfib ha)).1; omega)]; simp]
    exact hRHS
  set Xi : ℝ := ((2 : ℝ) ^ Q.P.n / 2 ^ i + 1) * (Q.M * Q.Bp) + 2 ^ (3 * Q.P.l) * (Q.Lp i : ℝ) * Q.M0
  set Yi : ℝ := ((2 : ℝ) ^ Q.P.n / 2 ^ i + 1) * Q.M0
  set bad := (Ico (2 ^ i) (2 * 2 ^ i)).filter (fun a => ¬ Q.goodRow i a)
  have hXi : 0 ≤ Xi := by positivity
  have hYi : 0 ≤ Yi := by positivity
  have hpt : ∀ a ∈ fib, |c a| * Fr a ≤
      Q.P.n * Q.P.n * Xi + (if a ∈ bad then Q.P.n * Q.P.n * Yi else 0) := by
    intro a ha
    obtain ⟨ha1, ha2⟩ := mem_Ico.1 (hfib ha)
    have hapos : (0 : ℝ) < a := by have : 0 < 2 ^ i := by positivity
                                   exact_mod_cast (by omega : 0 < a)
    have hdiv : (2 : ℝ) ^ Q.P.n / a ≤ 2 ^ Q.P.n / 2 ^ i :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast ha1)
    have hrest : 0 ≤ (if a ∈ bad then (Q.P.n : ℝ) * Q.P.n * Yi else 0) := by
      split_ifs <;> positivity
    rcases Nat.mod_two_eq_zero_or_one a with he | ho
    · rw [hFeven a he, mul_zero]; positivity
    by_cases hAa : Amax < a
    · rw [hc0 a hAa, abs_zero, zero_mul]; positivity
    push Not at hAa
    have hca : |c a| * Fr a ≤ Q.P.n * Fr a := mul_le_mul_of_nonneg_right (hc a) (hF0 a)
    by_cases hg : Q.goodRow i a
    · have h1 := hFgood i a ha1 ho hAa hg
      have h2 : Fr a ≤ Q.P.n * Xi := h1.trans (mul_le_mul_of_nonneg_left (by
        unfold Xi; gcongr) hn0)
      nlinarith
    · have hb : a ∈ bad := mem_filter.2 ⟨mem_Ico.2 ⟨ha1, ha2⟩, hg⟩
      rw [if_pos hb]
      have h1 := hFtriv a (by omega) hAa
      have h2 : Fr a ≤ Q.P.n * Yi := h1.trans (mul_le_mul_of_nonneg_left (by
        unfold Yi; gcongr) hn0)
      have : (0 : ℝ) ≤ Q.P.n * Q.P.n * Xi := by positivity
      nlinarith
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib, sum_const, ← sum_filter, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hc1 : (fib.card : ℝ) ≤ 2 ^ i := by
    have := card_le_card hfib
    rw [Nat.card_Ico, show 2 * 2 ^ i - 2 ^ i = 2 ^ i by omega] at this
    exact_mod_cast this
  have hc2 : ((fib.filter (fun a => a ∈ bad)).card : ℝ) ≤ 4 ^ Q.P.b * (6 * 2 ^ i * Q.C1 / 2 ^ Q.P.W₀) := by
    refine le_trans ?_ (Q.bad_rows i)
    exact_mod_cast card_le_card (fun a ha => (mem_filter.1 ha).2)
  have hin : (2 : ℝ) ^ i ≤ 2 ^ Q.P.n := by exact_mod_cast hA.trans hAn
  have hloss := Q.loss i (hsmall i hA)
  push_cast at hloss
  have hpi : (0 : ℝ) < 2 ^ i := by positivity
  have e1 : (2 : ℝ) ^ i * Xi = (2 ^ Q.P.n + 2 ^ i) * (Q.M * Q.Bp) +
      2 ^ i * 2 ^ (3 * Q.P.l) * (Q.Lp i : ℝ) * Q.M0 := by
    unfold Xi; field_simp
  have e2 : 4 ^ Q.P.b * (6 * 2 ^ i * Q.C1 / 2 ^ Q.P.W₀) * Yi =
      (2 ^ Q.P.n + 2 ^ i) * (6 * 4 ^ Q.P.b * Q.C1 / 2 ^ Q.P.W₀) * Q.M0 := by
    unfold Yi; field_simp
  have hC := Q.C1_nonneg
  have k1 : (2 : ℝ) ^ i * Xi ≤ 2 * 2 ^ Q.P.n * (Q.M * Q.Bp) +
      2 ^ (Q.P.F + 1) * 2 ^ Q.P.n / 2 ^ Q.P.W₀ * Q.M0 := by
    rw [e1]
    have : (0 : ℝ) ≤ Q.M * Q.Bp := mul_nonneg hM hBp
    have := mul_le_mul_of_nonneg_right hloss hM0
    nlinarith
  have k2 : 4 ^ Q.P.b * (6 * 2 ^ i * Q.C1 / 2 ^ Q.P.W₀) * Yi ≤
      2 * 2 ^ Q.P.n * (6 * 4 ^ Q.P.b * Q.C1 / 2 ^ Q.P.W₀) * Q.M0 := by
    rw [e2]
    have : (0 : ℝ) ≤ 6 * 4 ^ Q.P.b * Q.C1 / 2 ^ Q.P.W₀ := by positivity
    have := mul_nonneg this hM0
    nlinarith
  have hfinal : (fib.card : ℝ) * (Q.P.n * Q.P.n * Xi) +
      ((fib.filter (fun a => a ∈ bad)).card : ℝ) * (Q.P.n * Q.P.n * Yi) ≤
      Q.P.n * Q.P.n * ((2 : ℝ) ^ i * Xi + 4 ^ Q.P.b * (6 * 2 ^ i * Q.C1 / 2 ^ Q.P.W₀) * Yi) := by
    have hnn : (0 : ℝ) ≤ Q.P.n * Q.P.n := by positivity
    have a1 := mul_le_mul_of_nonneg_right hc1 (mul_nonneg hnn hXi)
    have a2 := mul_le_mul_of_nonneg_right hc2 (mul_nonneg hnn hYi)
    nlinarith
  refine hfinal.trans ?_
  have hnn : (0 : ℝ) ≤ Q.P.n * Q.P.n := by positivity
  have := add_le_add k1 k2
  have e3 : (Q.P.n : ℝ) * Q.P.n * 2 ^ Q.P.n * (2 * (Q.M * Q.Bp) + Q.Brest * Q.M0) =
      Q.P.n * Q.P.n * (2 * 2 ^ Q.P.n * (Q.M * Q.Bp) + 2 ^ (Q.P.F + 1) * 2 ^ Q.P.n / 2 ^ Q.P.W₀ * Q.M0 +
        2 * 2 ^ Q.P.n * (6 * 4 ^ Q.P.b * Q.C1 / 2 ^ Q.P.W₀) * Q.M0) := by
    unfold Brest; field_simp; ring
  rw [e3]
  exact mul_le_mul_of_nonneg_left this hnn

/-- **Type I sum** over all rows. -/
theorem typeI_total (Amax : ℕ) (hAn : Amax ≤ 2 ^ Q.P.n)
    (hsmall : ∀ i, 2 ^ i ≤ Amax → i + 3 * Q.P.l + Q.Lam0 + Q.P.W₀ ≤ Q.P.n)
    (c : ℕ → ℝ) (hc : ∀ a, |c a| ≤ Q.P.n) (hc0 : ∀ a, Amax < a → c a = 0)
    (Fr : ℕ → ℝ) (hF0 : ∀ a, 0 ≤ Fr a) (hFeven : ∀ a, a % 2 = 0 → Fr a = 0)
    (hFgood : ∀ i a, 2 ^ i ≤ a → a % 2 = 1 → a ≤ Amax → Q.goodRow i a →
      Fr a ≤ Q.P.n * (((2 : ℝ) ^ Q.P.n / a + 1) * (Q.M * Q.Bp) +
        2 ^ (3 * Q.P.l) * (Q.Lp i : ℝ) * Q.M0))
    (hFtriv : ∀ a, 1 ≤ a → a ≤ Amax → Fr a ≤ Q.P.n * (((2 : ℝ) ^ Q.P.n / a + 1) * Q.M0)) :
    ∑ a ∈ Icc 1 (2 ^ Q.P.n), |c a| * Fr a ≤
      ((Q.P.n : ℝ) + 1) * (Q.P.n * Q.P.n * 2 ^ Q.P.n * (2 * (Q.M * Q.Bp) + Q.Brest * Q.M0)) := by
  rw [← sum_fiberwise_of_maps_to (s := Icc 1 (2 ^ Q.P.n)) (t := range (Q.P.n + 1))
    (g := fun a => Nat.log 2 a) (fun a ha => by
      rw [mem_range]
      have := Nat.log_mono_right (b := 2) (mem_Icc.1 ha).2
      rw [Nat.log_pow (by norm_num)] at this; omega)]
  refine (sum_le_sum fun i _ => Q.typeI_block Amax hAn hsmall c hc hc0 Fr hF0 hFeven hFgood
    hFtriv i).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]; push_cast; exact le_rfl

end ColSetting

end

end ColumnCS
