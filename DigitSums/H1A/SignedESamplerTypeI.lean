import Mathlib
import DigitSums.H1A.ColumnFinalMain
/-!
# The `τ`-weighted Type I sum of the signed sampler (`SignedESamplerTypeI`)

v4.3 ll. 1027–1061: in the Möbius identity the Type I coefficient `(m ⋆ m)(a)` is only bounded
by `τ(a)` (not by `log a`).  `typeI_total_tau` is `ColumnCS.ColSetting.typeI_total` with the
hypothesis `|c a| ≤ n` replaced by `|c a| ≤ τ(a)`:

* good rows of the block `[2^i, 2^{i+1})`: `Σ_{a ≤ 2^{i+1}} τ(a) ≤ 2^{i+1} H(2^{i+1})
  ≤ 2^{i+1}(n+3)` (`tau_sum_le`);
* bad rows (at most `4^b · 6 · 2^i C₁ / 2^{W₀}` of them, `bad_rows`): Cauchy–Schwarz against the
  divisor second moment `Σ τ² ≤ K H(K)³`, giving the loss `√(2^{-W₀})` (absorbed by `eps1`
  later, `sqrt_inv_pow_le_eps1`).
-/

namespace SignedE

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler H1ADivisor ColumnCS
open scoped BigOperators

noncomputable section

/-- `Σ_{1 ≤ b ≤ B} τ(b) ≤ B · H(B)`. -/
lemma tau_sum_le (B : ℕ) : ∑ b ∈ Icc 1 B, (b.divisors.card : ℝ) ≤ B * Hs B := by
  have step : ∑ b ∈ Icc 1 B, (b.divisors.card : ℝ) =
      ∑ d ∈ Icc 1 B, (((Icc 1 B).filter (fun b => d ∣ b)).card : ℝ) := by
    rw [sum_congr rfl fun b hb => card_divisors_eq B b hb, sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [step]
  calc ∑ d ∈ Icc 1 B, (((Icc 1 B).filter (fun b => d ∣ b)).card : ℝ)
      ≤ ∑ d ∈ Icc 1 B, (B : ℝ) / d := sum_le_sum fun d _ => count_multiples B d
    _ = B * Hs B := by
        unfold Hs; rw [mul_sum]; refine sum_congr rfl fun d _ => ?_; ring

lemma tau_one_le (b : ℕ) (hb : 1 ≤ b) : (1 : ℝ) ≤ (b.divisors.card : ℝ) := by
  have : 1 ∈ b.divisors := Nat.mem_divisors.2 ⟨one_dvd _, by omega⟩
  exact_mod_cast card_pos.2 ⟨1, this⟩

namespace TauI

variable (Q : ColSetting)

open Classical in
/-- **One dyadic block of a `τ`-weighted Type I sum.** -/
theorem typeI_block_tau (Amax : ℕ) (hAn : Amax ≤ 2 ^ Q.P.n)
    (hsmall : ∀ i, 2 ^ i ≤ Amax → i + 3 * Q.P.l + Q.Lam0 + Q.P.W₀ ≤ Q.P.n)
    (c : ℕ → ℝ) (hc : ∀ a, |c a| ≤ (a.divisors.card : ℝ)) (hc0 : ∀ a, Amax < a → c a = 0)
    (Fr : ℕ → ℝ) (hF0 : ∀ a, 0 ≤ Fr a) (hFeven : ∀ a, a % 2 = 0 → Fr a = 0)
    (hFgood : ∀ i a, 2 ^ i ≤ a → a % 2 = 1 → a ≤ Amax → Q.goodRow i a →
      Fr a ≤ Q.P.n * (((2 : ℝ) ^ Q.P.n / a + 1) * (Q.M * Q.Bp) +
        2 ^ (3 * Q.P.l) * (Q.Lp i : ℝ) * Q.M0))
    (hFtriv : ∀ a, 1 ≤ a → a ≤ Amax → Fr a ≤ Q.P.n * (((2 : ℝ) ^ Q.P.n / a + 1) * Q.M0))
    (i : ℕ) :
    ∑ a ∈ (Icc 1 (2 ^ Q.P.n)).filter (fun a => Nat.log 2 a = i), |c a| * Fr a ≤
      Q.P.n * 2 ^ Q.P.n * (2 * ((Q.P.n : ℝ) + 3) * (2 * (Q.M * Q.Bp) + Q.Brest * Q.M0) +
        24 * 4 ^ Q.P.b * Q.C1 * ((Q.P.n : ℝ) + 3) ^ 3 * Q.M0 * Real.sqrt (1 / 2 ^ Q.P.W₀)) := by
  set fib := (Icc 1 (2 ^ Q.P.n)).filter (fun a => Nat.log 2 a = i) with hfibdef
  have hfib := ColSetting.fib_sub (2 ^ Q.P.n) i
  have hBp := Q.Bp_nonneg
  have hM := Q.hM
  have hM0 := Q.hM0
  have hC := Q.C1_nonneg
  have hn0 : (0 : ℝ) ≤ Q.P.n := by positivity
  have hRHS : 0 ≤ (Q.P.n : ℝ) * 2 ^ Q.P.n * (2 * ((Q.P.n : ℝ) + 3) * (2 * (Q.M * Q.Bp) +
      Q.Brest * Q.M0) + 24 * 4 ^ Q.P.b * Q.C1 * ((Q.P.n : ℝ) + 3) ^ 3 * Q.M0 *
        Real.sqrt (1 / 2 ^ Q.P.W₀)) := by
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
  set τ : ℕ → ℝ := fun a => (a.divisors.card : ℝ) with hτ
  have hτ0 : ∀ a, 0 ≤ τ a := fun a => by positivity
  have hpt : ∀ a ∈ fib, |c a| * Fr a ≤
      τ a * (Q.P.n * Xi) + (if a ∈ bad then τ a * (Q.P.n * Yi) else 0) := by
    intro a ha
    obtain ⟨ha1, ha2⟩ := mem_Ico.1 (hfib ha)
    have hapos : (0 : ℝ) < a := by have : 0 < 2 ^ i := by positivity
                                   exact_mod_cast (by omega : 0 < a)
    have hdiv : (2 : ℝ) ^ Q.P.n / a ≤ 2 ^ Q.P.n / 2 ^ i :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast ha1)
    have hrest : 0 ≤ (if a ∈ bad then τ a * (Q.P.n * Yi) else 0) := by
      split_ifs
      · exact mul_nonneg (hτ0 a) (by positivity)
      · exact le_rfl
    have hgood0 : 0 ≤ τ a * (Q.P.n * Xi) := mul_nonneg (hτ0 a) (by positivity)
    rcases Nat.mod_two_eq_zero_or_one a with he | ho
    · rw [hFeven a he, mul_zero]; linarith
    by_cases hAa : Amax < a
    · rw [hc0 a hAa, abs_zero, zero_mul]; linarith
    push Not at hAa
    have hca : |c a| * Fr a ≤ τ a * Fr a := mul_le_mul_of_nonneg_right (hc a) (hF0 a)
    by_cases hg : Q.goodRow i a
    · have h1 := hFgood i a ha1 ho hAa hg
      have h2 : Fr a ≤ Q.P.n * Xi := h1.trans (mul_le_mul_of_nonneg_left (by
        unfold Xi; gcongr) hn0)
      have := mul_le_mul_of_nonneg_left h2 (hτ0 a)
      linarith
    · have hb : a ∈ bad := mem_filter.2 ⟨mem_Ico.2 ⟨ha1, ha2⟩, hg⟩
      rw [if_pos hb]
      have h1 := hFtriv a (by omega) hAa
      have h2 : Fr a ≤ Q.P.n * Yi := h1.trans (mul_le_mul_of_nonneg_left (by
        unfold Yi; gcongr) hn0)
      have := mul_le_mul_of_nonneg_left h2 (hτ0 a)
      linarith
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib, ← sum_filter, ← sum_mul, ← sum_mul]
  -- the two `τ` sums
  have hin : 2 ^ i ≤ 2 ^ Q.P.n := hA.trans hAn
  have hHs : Hs (2 * 2 ^ i) ≤ (Q.P.n : ℝ) + 3 := by
    have := Hs_le_n (2 * 2 ^ i) (Q.P.n + 1) (by rw [pow_succ]; omega)
    push_cast at this; linarith
  have hsub2 : fib ⊆ Icc 1 (2 * 2 ^ i) := by
    intro a ha
    obtain ⟨h1, h2⟩ := mem_Ico.1 (hfib ha)
    exact mem_Icc.2 ⟨le_trans Nat.one_le_two_pow h1, h2.le⟩
  have hS1 : ∑ a ∈ fib, τ a ≤ 2 * 2 ^ i * ((Q.P.n : ℝ) + 3) := by
    calc ∑ a ∈ fib, τ a ≤ ∑ a ∈ Icc 1 (2 * 2 ^ i), τ a :=
          sum_le_sum_of_subset_of_nonneg hsub2 fun a _ _ => hτ0 a
      _ ≤ ((2 * 2 ^ i : ℕ) : ℝ) * Hs (2 * 2 ^ i) := tau_sum_le _
      _ ≤ _ := by
          push_cast
          exact mul_le_mul_of_nonneg_left hHs (by positivity)
  set fb := fib.filter (fun a => a ∈ bad) with hfb
  have hcb : (fb.card : ℝ) ≤ 4 ^ Q.P.b * (6 * 2 ^ i * Q.C1 / 2 ^ Q.P.W₀) := by
    refine le_trans ?_ (Q.bad_rows i)
    exact_mod_cast card_le_card (fun a ha => (mem_filter.1 ha).2)
  have hsq : ∑ a ∈ fb, τ a ^ 2 ≤ 2 * 2 ^ i * ((Q.P.n : ℝ) + 3) ^ 3 := by
    calc ∑ a ∈ fb, τ a ^ 2 ≤ ∑ a ∈ Icc 1 (2 * 2 ^ i), τ a ^ 2 :=
          sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans hsub2)
            fun a _ _ => sq_nonneg _
      _ ≤ ((2 * 2 ^ i : ℕ) : ℝ) * Hs (2 * 2 ^ i) ^ 3 := divisor_sq_sum _
      _ ≤ _ := by
          push_cast
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Hs_nonneg _) hHs 3) (by positivity)
  set G : ℝ := 12 * 4 ^ Q.P.b * Q.C1 * ((Q.P.n : ℝ) + 3) ^ 3 with hG
  have hG1 : 1 ≤ G := by
    have h3 : (3 : ℝ) ≤ Q.C1 := by
      unfold ColSetting.C1
      have : (0 : ℝ) ≤ ((Q.P.No : ℝ) + 4) * 2 ^ (Q.P.F + 3) := by positivity
      linarith
    have h4 : (1 : ℝ) ≤ 4 ^ Q.P.b := one_le_pow₀ (by norm_num)
    have h5 : (1 : ℝ) ≤ ((Q.P.n : ℝ) + 3) ^ 3 := one_le_pow₀ (by linarith)
    rw [hG]
    have : (1 : ℝ) ≤ 4 ^ Q.P.b * Q.C1 := by nlinarith
    have : (1 : ℝ) ≤ 4 ^ Q.P.b * Q.C1 * ((Q.P.n : ℝ) + 3) ^ 3 := by nlinarith
    nlinarith
  have hS2 : ∑ a ∈ fb, τ a ≤ 2 ^ i * (G * Real.sqrt (1 / 2 ^ Q.P.W₀)) := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := fb) (f := τ)
    have hprod : (fb.card : ℝ) * ∑ a ∈ fb, τ a ^ 2 ≤ (2 ^ i) ^ 2 * (G * (1 / 2 ^ Q.P.W₀)) := by
      calc (fb.card : ℝ) * ∑ a ∈ fb, τ a ^ 2
          ≤ (4 ^ Q.P.b * (6 * 2 ^ i * Q.C1 / 2 ^ Q.P.W₀)) * (2 * 2 ^ i * ((Q.P.n : ℝ) + 3) ^ 3) :=
            mul_le_mul hcb hsq (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = _ := by rw [hG]; field_simp; ring
    have h0 : 0 ≤ ∑ a ∈ fb, τ a := sum_nonneg fun a _ => hτ0 a
    have hle : ∑ a ∈ fb, τ a ≤ Real.sqrt ((2 ^ i) ^ 2 * (G * (1 / 2 ^ Q.P.W₀))) :=
      Real.le_sqrt_of_sq_le (hcs.trans hprod)
    refine hle.trans ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (sqrt_mul_le_of_one_le hG1 (by positivity)) (by positivity)
  -- combine
  have hloss := Q.loss i (hsmall i hA)
  push_cast at hloss
  have hpi : (0 : ℝ) < 2 ^ i := by positivity
  have hpn : (2 : ℝ) ^ i ≤ 2 ^ Q.P.n := by exact_mod_cast hin
  have e1 : (2 : ℝ) ^ i * Xi = (2 ^ Q.P.n + 2 ^ i) * (Q.M * Q.Bp) +
      2 ^ i * 2 ^ (3 * Q.P.l) * (Q.Lp i : ℝ) * Q.M0 := by
    unfold Xi; field_simp
  have k1 : (2 : ℝ) ^ i * Xi ≤ 2 ^ Q.P.n * (2 * (Q.M * Q.Bp) + Q.Brest * Q.M0) := by
    rw [e1]
    have hMB : (0 : ℝ) ≤ Q.M * Q.Bp := mul_nonneg hM hBp
    have h1 := mul_le_mul_of_nonneg_right hloss hM0
    have hBr : (2 : ℝ) ^ (Q.P.F + 1) * 2 ^ Q.P.n / 2 ^ Q.P.W₀ ≤ 2 ^ Q.P.n * Q.Brest := by
      unfold ColSetting.Brest
      have e : (2 : ℝ) ^ (Q.P.F + 1) * 2 ^ Q.P.n / 2 ^ Q.P.W₀ =
          2 ^ Q.P.n * (2 ^ (Q.P.F + 1) / 2 ^ Q.P.W₀) := by ring
      rw [e]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : (0 : ℝ) ≤ 12 * 4 ^ Q.P.b * Q.C1 := by positivity
      linarith
    have h2 := mul_le_mul_of_nonneg_right hBr hM0
    nlinarith
  have k2 : (2 : ℝ) ^ i * Yi ≤ 2 * 2 ^ Q.P.n * Q.M0 := by
    have e2 : (2 : ℝ) ^ i * Yi = (2 ^ Q.P.n + 2 ^ i) * Q.M0 := by unfold Yi; field_simp
    rw [e2]; nlinarith
  have hA1 : (∑ a ∈ fib, τ a) * (Q.P.n * Xi) ≤
      Q.P.n * (2 * ((Q.P.n : ℝ) + 3)) * (2 ^ i * Xi) := by
    have := mul_le_mul_of_nonneg_right hS1 (mul_nonneg hn0 hXi)
    nlinarith
  have hA2 : (∑ a ∈ fb, τ a) * (Q.P.n * Yi) ≤
      Q.P.n * (G * Real.sqrt (1 / 2 ^ Q.P.W₀)) * (2 ^ i * Yi) := by
    have := mul_le_mul_of_nonneg_right hS2 (mul_nonneg hn0 hYi)
    nlinarith
  have hsq0 : 0 ≤ Real.sqrt (1 / 2 ^ Q.P.W₀) := Real.sqrt_nonneg _
  have hG0 : 0 ≤ G := by linarith
  have b1 := mul_le_mul_of_nonneg_left k1 (by positivity : (0 : ℝ) ≤ Q.P.n * (2 * ((Q.P.n : ℝ) + 3)))
  have b2 := mul_le_mul_of_nonneg_left k2
    (by positivity : (0 : ℝ) ≤ Q.P.n * (G * Real.sqrt (1 / 2 ^ Q.P.W₀)))
  have e3 : (Q.P.n : ℝ) * 2 ^ Q.P.n * (2 * ((Q.P.n : ℝ) + 3) * (2 * (Q.M * Q.Bp) +
      Q.Brest * Q.M0) + 24 * 4 ^ Q.P.b * Q.C1 * ((Q.P.n : ℝ) + 3) ^ 3 * Q.M0 *
        Real.sqrt (1 / 2 ^ Q.P.W₀)) =
      Q.P.n * (2 * ((Q.P.n : ℝ) + 3)) * (2 ^ Q.P.n * (2 * (Q.M * Q.Bp) + Q.Brest * Q.M0)) +
      Q.P.n * (G * Real.sqrt (1 / 2 ^ Q.P.W₀)) * (2 * 2 ^ Q.P.n * Q.M0) := by
    rw [hG]; ring
  rw [e3]
  linarith

/-- **`τ`-weighted Type I sum** over all rows. -/
theorem typeI_total_tau (Amax : ℕ) (hAn : Amax ≤ 2 ^ Q.P.n)
    (hsmall : ∀ i, 2 ^ i ≤ Amax → i + 3 * Q.P.l + Q.Lam0 + Q.P.W₀ ≤ Q.P.n)
    (c : ℕ → ℝ) (hc : ∀ a, |c a| ≤ (a.divisors.card : ℝ)) (hc0 : ∀ a, Amax < a → c a = 0)
    (Fr : ℕ → ℝ) (hF0 : ∀ a, 0 ≤ Fr a) (hFeven : ∀ a, a % 2 = 0 → Fr a = 0)
    (hFgood : ∀ i a, 2 ^ i ≤ a → a % 2 = 1 → a ≤ Amax → Q.goodRow i a →
      Fr a ≤ Q.P.n * (((2 : ℝ) ^ Q.P.n / a + 1) * (Q.M * Q.Bp) +
        2 ^ (3 * Q.P.l) * (Q.Lp i : ℝ) * Q.M0))
    (hFtriv : ∀ a, 1 ≤ a → a ≤ Amax → Fr a ≤ Q.P.n * (((2 : ℝ) ^ Q.P.n / a + 1) * Q.M0)) :
    ∑ a ∈ Icc 1 (2 ^ Q.P.n), |c a| * Fr a ≤
      ((Q.P.n : ℝ) + 1) * (Q.P.n * 2 ^ Q.P.n * (2 * ((Q.P.n : ℝ) + 3) *
        (2 * (Q.M * Q.Bp) + Q.Brest * Q.M0) +
        24 * 4 ^ Q.P.b * Q.C1 * ((Q.P.n : ℝ) + 3) ^ 3 * Q.M0 * Real.sqrt (1 / 2 ^ Q.P.W₀))) := by
  rw [← sum_fiberwise_of_maps_to (s := Icc 1 (2 ^ Q.P.n)) (t := range (Q.P.n + 1))
    (g := fun a => Nat.log 2 a) (fun a ha => by
      rw [mem_range]
      have := Nat.log_mono_right (b := 2) (mem_Icc.1 ha).2
      rw [Nat.log_pow (by norm_num)] at this; omega)]
  refine (sum_le_sum fun i _ => typeI_block_tau Q Amax hAn hsmall c hc hc0 Fr hF0 hFeven hFgood
    hFtriv i).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]; push_cast; exact le_rfl

end TauI

end

end SignedE

#print axioms SignedE.tau_sum_le
#print axioms SignedE.TauI.typeI_total_tau
