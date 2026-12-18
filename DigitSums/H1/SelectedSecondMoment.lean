import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.GcdSum
import DigitSums.H1.TauSixMean

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace SelectedSecondMomentAux

lemma modEq_lcm {n m L1 L2 : ℕ} (h1 : n ≡ m [MOD L1]) (h2 : n ≡ m [MOD L2]) :
    n ≡ m [MOD Nat.lcm L1 L2] := by
  rw [Nat.modEq_iff_dvd] at h1 h2 ⊢
  rw [Int.natCast_dvd] at h1 h2 ⊢
  exact Nat.lcm_dvd h1 h2

lemma count_le (M q1 q2 r1 r2 : ℕ) :
    ((Finset.Icc 1 M).filter (fun n => n ≡ r1 [MOD q1] ∧ n ≡ r2 [MOD q2])).card
      ≤ M / Nat.lcm q1 q2 + 1 := by
  set S := (Finset.Icc 1 M).filter (fun n => n ≡ r1 [MOD q1] ∧ n ≡ r2 [MOD q2]) with hS
  rcases S.eq_empty_or_nonempty with h | ⟨n0, hn0⟩
  · rw [h]; simp
  set L := Nat.lcm q1 q2
  have hmod : ∀ n ∈ S, n % L = n0 % L := by
    intro n hn
    rw [hS, Finset.mem_filter] at hn hn0
    exact modEq_lcm (hn.2.1.trans hn0.2.1.symm) (hn.2.2.trans hn0.2.2.symm)
  have hcard : S.card ≤ (Finset.range (M / L + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun n => n / L)
    · intro n hn
      have hn' := Finset.mem_coe.1 hn
      rw [hS, Finset.mem_filter, Finset.mem_Icc] at hn'
      show n / L ∈ (Finset.range (M / L + 1) : Set ℕ)
      rw [Finset.mem_coe, Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hn'.1.2)
    · intro n hn m hm hnm
      simp only at hnm
      have e1 := Nat.div_add_mod n L
      have e2 := Nat.div_add_mod m L
      rw [hmod n hn] at e1
      rw [hmod m hm] at e2
      rw [← e1, ← e2, hnm]
  simpa using hcard

lemma sq_expand (D : Finset ℕ) (M : ℕ) (b : ℕ → ℕ) :
    (∑ n ∈ Finset.Icc 1 M, ((D.filter (fun q : ℕ => n ≡ b q [MOD q])).card) ^ 2)
      = ∑ x ∈ D ×ˢ D, ((Finset.Icc 1 M).filter
          (fun n => n ≡ b x.1 [MOD x.1] ∧ n ≡ b x.2 [MOD x.2])).card := by
  calc (∑ n ∈ Finset.Icc 1 M, ((D.filter (fun q : ℕ => n ≡ b q [MOD q])).card) ^ 2)
      = ∑ n ∈ Finset.Icc 1 M, ∑ x ∈ D ×ˢ D,
          (if (n ≡ b x.1 [MOD x.1] ∧ n ≡ b x.2 [MOD x.2]) then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro n _
        rw [sq, ← Finset.card_product, ← Finset.filter_product, Finset.card_filter]
    _ = ∑ x ∈ D ×ˢ D, ∑ n ∈ Finset.Icc 1 M,
          (if (n ≡ b x.1 [MOD x.1] ∧ n ≡ b x.2 [MOD x.2]) then 1 else 0) := Finset.sum_comm
    _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.card_filter]

lemma dyadic_gt (Q : ℝ) (hQ : 0 ≤ Q) (q : ℕ) (hq : q ∈ Spec.dyadic Q) : Q < q := by
  unfold Spec.dyadic at hq
  rw [Finset.mem_Ioc] at hq
  have h1 : Q < (⌊Q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Q
  have h2 : (⌊Q⌋₊ : ℝ) + 1 ≤ q := by exact_mod_cast hq.1
  linarith

lemma dyadic_le (Q : ℝ) (hQ : 0 ≤ Q) (q : ℕ) (hq : q ∈ Spec.dyadic Q) : q ≤ ⌊2 * Q⌋₊ := by
  unfold Spec.dyadic at hq
  exact (Finset.mem_Ioc.1 hq).2

lemma dyadic_card (Q : ℝ) (hQ : 1 ≤ Q) : ((Spec.dyadic Q).card : ℝ) ≤ 2 * Q := by
  unfold Spec.dyadic
  rw [Nat.card_Ioc]
  have hab : ⌊Q⌋₊ ≤ ⌊2 * Q⌋₊ := Nat.floor_le_floor (by linarith)
  rw [Nat.cast_sub hab]
  have f1 : (⌊2 * Q⌋₊ : ℝ) ≤ 2 * Q := Nat.floor_le (by linarith)
  have f2 : Q - 1 < (⌊Q⌋₊ : ℝ) := Nat.sub_one_lt_floor _
  linarith

lemma gcd_le_sum (U q1 q2 : ℕ) (h1 : 1 ≤ q1) (hU : q1 ≤ U) :
    (Nat.gcd q1 q2 : ℝ) ≤ ∑ d ∈ Finset.Icc 1 U, (if (d ∣ q1 ∧ d ∣ q2) then (d : ℝ) else 0) := by
  have hg : 1 ≤ Nat.gcd q1 q2 := Nat.gcd_pos_of_pos_left _ h1
  have hgU : Nat.gcd q1 q2 ≤ U := le_trans (Nat.le_of_dvd h1 (Nat.gcd_dvd_left _ _)) hU
  have hmem : Nat.gcd q1 q2 ∈ Finset.Icc 1 U := Finset.mem_Icc.2 ⟨hg, hgU⟩
  have := Finset.single_le_sum (f := fun d => (if (d ∣ q1 ∧ d ∣ q2) then (d : ℝ) else 0))
    (fun d _ => by positivity) hmem
  simpa [Nat.gcd_dvd_left, Nat.gcd_dvd_right] using this

lemma gcd_pair_sum (Q : ℝ) (hQ : 1 ≤ Q) :
    (∑ x ∈ Spec.dyadic Q ×ˢ Spec.dyadic Q, (Nat.gcd x.1 x.2 : ℝ))
      ≤ 9 * Q ^ 2 * (1 + Real.log (2 * Q)) := by
  set D := Spec.dyadic Q
  set U := ⌊2 * Q⌋₊
  have hQ0 : (0 : ℝ) < Q := by linarith
  have step1 : (∑ x ∈ D ×ˢ D, (Nat.gcd x.1 x.2 : ℝ))
      ≤ ∑ x ∈ D ×ˢ D, ∑ d ∈ Finset.Icc 1 U,
          (if (d ∣ x.1 ∧ d ∣ x.2) then (d : ℝ) else 0) := by
    apply Finset.sum_le_sum
    intro x hx
    rw [Finset.mem_product] at hx
    have hgt := dyadic_gt Q hQ0.le x.1 hx.1
    have h1 : 1 ≤ x.1 := by
      have : (0 : ℝ) < x.1 := by linarith
      exact_mod_cast this
    exact gcd_le_sum U x.1 x.2 h1 (dyadic_le Q hQ0.le x.1 hx.1)
  have step2 : (∑ x ∈ D ×ˢ D, ∑ d ∈ Finset.Icc 1 U,
          (if (d ∣ x.1 ∧ d ∣ x.2) then (d : ℝ) else 0))
      = ∑ d ∈ Finset.Icc 1 U, (d : ℝ) * (((D.filter (fun q => d ∣ q)).card : ℝ)) ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      Finset.filter_product (p := fun q => d ∣ q) (q := fun q => d ∣ q), Finset.card_product]
    push_cast
    ring
  have step3 : ∀ d ∈ Finset.Icc 1 U,
      (d : ℝ) * (((D.filter (fun q => d ∣ q)).card : ℝ)) ^ 2 ≤ 9 * Q ^ 2 * (1 / (d : ℝ)) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.1 hd).1
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    rcases GcdSum_aux_real Q hQ0 d hd1 with h | h
    · have h0 : (0 : ℝ) ≤ ((D.filter (fun q => d ∣ q)).card : ℝ) := Nat.cast_nonneg _
      calc (d : ℝ) * (((D.filter (fun q => d ∣ q)).card : ℝ)) ^ 2
          ≤ (d : ℝ) * (3 * Q / d) ^ 2 := by gcongr
        _ = 9 * Q ^ 2 * (1 / (d : ℝ)) := by field_simp; ring
    · rw [h]; simp; positivity
  have step4 : (∑ d ∈ Finset.Icc 1 U, 9 * Q ^ 2 * (1 / (d : ℝ)))
      ≤ 9 * Q ^ 2 * (1 + Real.log (2 * Q)) := by
    rw [← Finset.mul_sum]
    have h := P2SubpowerAux.harm_le U
    have hl := TauSixMeanAux.log_floor_le (2 * Q) (by linarith)
    have : (0 : ℝ) ≤ 9 * Q ^ 2 := by positivity
    apply mul_le_mul_of_nonneg_left _ this
    linarith
  calc _ ≤ _ := step1
    _ = _ := step2
    _ ≤ _ := Finset.sum_le_sum step3
    _ ≤ _ := step4

end SelectedSecondMomentAux

open SelectedSecondMomentAux in
theorem selected_second_moment : ∃ C : ℝ, ∀ (Q N c : ℝ), 1 ≤ Q → 1 ≤ c → Q ^ 2 ≤ N →
    ∀ b : ℕ → ℕ,
      (∑ n ∈ Finset.Icc 1 ⌊c * N⌋₊,
          (((Spec.dyadic Q).filter (fun q : ℕ => n ≡ b q [MOD q])).card : ℝ) ^ 2)
        ≤ C * c * N * (1 + Real.log (2 * Q)) ^ 2 := by
  refine ⟨13, ?_⟩
  intro Q N c hQ hc hQN b
  set D := Spec.dyadic Q
  set M := ⌊c * N⌋₊
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hN : 1 ≤ N := by nlinarith
  have hcN : N ≤ c * N := by nlinarith
  have hcN0 : (0 : ℝ) ≤ c * N := by nlinarith
  have hA := sq_expand D M b
  have hA' : (∑ n ∈ Finset.Icc 1 M, (((D.filter (fun q : ℕ => n ≡ b q [MOD q])).card : ℝ) ^ 2))
      = ∑ x ∈ D ×ˢ D, (((Finset.Icc 1 M).filter
          (fun n => n ≡ b x.1 [MOD x.1] ∧ n ≡ b x.2 [MOD x.2])).card : ℝ) := by
    exact_mod_cast hA
  rw [hA']
  have hB : ∀ x ∈ D ×ˢ D, (((Finset.Icc 1 M).filter
          (fun n => n ≡ b x.1 [MOD x.1] ∧ n ≡ b x.2 [MOD x.2])).card : ℝ)
        ≤ c * N / Q ^ 2 * (Nat.gcd x.1 x.2 : ℝ) + 1 := by
    intro x hx
    rw [Finset.mem_product] at hx
    have g1 := dyadic_gt Q hQ0.le x.1 hx.1
    have g2 := dyadic_gt Q hQ0.le x.2 hx.2
    have hcount := count_le M x.1 x.2 (b x.1) (b x.2)
    have hcount' : (((Finset.Icc 1 M).filter
          (fun n => n ≡ b x.1 [MOD x.1] ∧ n ≡ b x.2 [MOD x.2])).card : ℝ)
          ≤ ((M / Nat.lcm x.1 x.2 : ℕ) : ℝ) + 1 := by exact_mod_cast hcount
    have hdiv : ((M / Nat.lcm x.1 x.2 : ℕ) : ℝ) ≤ (M : ℝ) / (Nat.lcm x.1 x.2 : ℝ) :=
      Nat.cast_div_le
    have hM : (M : ℝ) ≤ c * N := Nat.floor_le hcN0
    have hx1 : (0 : ℝ) < x.1 := by linarith
    have hx2 : (0 : ℝ) < x.2 := by linarith
    have hgl : (Nat.gcd x.1 x.2 : ℝ) * (Nat.lcm x.1 x.2 : ℝ) = (x.1 : ℝ) * x.2 := by
      exact_mod_cast Nat.gcd_mul_lcm x.1 x.2
    have hL0 : (0 : ℝ) < (Nat.lcm x.1 x.2 : ℝ) := by
      have n1 : 0 < x.1 := by exact_mod_cast hx1
      have n2 : 0 < x.2 := by exact_mod_cast hx2
      exact_mod_cast Nat.lcm_pos n1 n2
    have hG0 : (0 : ℝ) ≤ (Nat.gcd x.1 x.2 : ℝ) := Nat.cast_nonneg _
    have hQQ : Q ^ 2 ≤ (x.1 : ℝ) * x.2 := by nlinarith
    have key : (M : ℝ) / (Nat.lcm x.1 x.2 : ℝ) ≤ c * N / Q ^ 2 * (Nat.gcd x.1 x.2 : ℝ) := by
      rw [div_le_iff₀ hL0]
      have hQ2 : (0 : ℝ) < Q ^ 2 := by positivity
      calc (M : ℝ) ≤ c * N := hM
        _ = c * N / Q ^ 2 * Q ^ 2 := by field_simp
        _ ≤ c * N / Q ^ 2 * ((x.1 : ℝ) * x.2) := by gcongr
        _ = c * N / Q ^ 2 * (Nat.gcd x.1 x.2 : ℝ) * (Nat.lcm x.1 x.2 : ℝ) := by
          rw [← hgl]; ring
    linarith
  have hC := gcd_pair_sum Q hQ
  have hDc := dyadic_card Q hQ
  have hlog : 0 ≤ Real.log (2 * Q) := Real.log_nonneg (by linarith)
  calc (∑ x ∈ D ×ˢ D, (((Finset.Icc 1 M).filter
          (fun n => n ≡ b x.1 [MOD x.1] ∧ n ≡ b x.2 [MOD x.2])).card : ℝ))
      ≤ ∑ x ∈ D ×ˢ D, (c * N / Q ^ 2 * (Nat.gcd x.1 x.2 : ℝ) + 1) := Finset.sum_le_sum hB
    _ = c * N / Q ^ 2 * (∑ x ∈ D ×ˢ D, (Nat.gcd x.1 x.2 : ℝ)) + ((D.card : ℝ)) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_product]
        push_cast; ring
    _ ≤ c * N / Q ^ 2 * (9 * Q ^ 2 * (1 + Real.log (2 * Q))) + (2 * Q) ^ 2 := by
        have h0 : (0 : ℝ) ≤ c * N / Q ^ 2 := by positivity
        have h1 : (0 : ℝ) ≤ (D.card : ℝ) := Nat.cast_nonneg _
        gcongr
    _ = 9 * (c * N) * (1 + Real.log (2 * Q)) + 4 * Q ^ 2 := by
        field_simp; ring
    _ ≤ 13 * c * N * (1 + Real.log (2 * Q)) ^ 2 := by
        have e1 : 1 + Real.log (2 * Q) ≤ (1 + Real.log (2 * Q)) ^ 2 := by nlinarith
        have e2 : (1 : ℝ) ≤ (1 + Real.log (2 * Q)) ^ 2 := by nlinarith
        have : 9 * (c * N) * (1 + Real.log (2 * Q)) ≤ 9 * (c * N) * (1 + Real.log (2 * Q)) ^ 2 :=
          mul_le_mul_of_nonneg_left e1 (by positivity)
        have : 4 * Q ^ 2 ≤ 4 * (c * N) * (1 + Real.log (2 * Q)) ^ 2 := by nlinarith
        nlinarith

end DigitSums.H1
