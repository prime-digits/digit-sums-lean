import DigitSums.H1.D1220.B3PCFL19

/-!
# D1220 / (b3): Q13198, the two sums of `Bd`: small part (`uq_sum_small`) and large part (`large_sum_le`)
-/

namespace D1220.B3

open SpecB1B5 D1220.B3Div
open scoped BigOperators Classical
open Finset

theorem sPart_dvd_of_le (b u l : ℕ) (S : ℝ) (hb2 : 2 ≤ b) (hS : S ≤ 2 ^ l)
    (hs : (sPart b u : ℝ) ≤ S) : sPart b u ∣ b ^ l := by
  refine dvd_pow_of_le_two_pow b u l _ hb2 (Nat.gcd_dvd_right _ _) ?_
  exact_mod_cast hs.trans hS

/-- Pointwise comparison for the small part. -/
theorem partA_point (b n l j C0 J u q : ℕ) (S : ℝ) (hu0 : 0 < u) (hq : 0 < q) (hJ : 1 ≤ J) :
    (if (sPart b u : ℝ) ≤ S then (tauK C0 u : ℝ) else 0) *
      (((b ^ (n - 2 * l) / ((u / sPart b u) * q) + 1 : ℕ) : ℝ) +
        ((b ^ (j - 1 - l) : ℕ) : ℝ) * (1 + Real.log J) / (((u / sPart b u) * q : ℕ) : ℝ)) ≤
    (tauK C0 u : ℝ) * (1 + (((b ^ (n - 2 * l) : ℕ) : ℝ) +
        ((b ^ (j - 1 - l) : ℕ) : ℝ) * (1 + Real.log J)) *
      (if (sPart b u : ℝ) ≤ S then (sPart b u : ℝ) else 0) / ((u : ℝ) * q)) := by
  have hτ : (0 : ℝ) ≤ tauK C0 u := Nat.cast_nonneg _
  have hlog : 0 ≤ Real.log J := Real.log_nonneg (by exact_mod_cast hJ)
  have hMz : (0 : ℝ) ≤ ((b ^ (n - 2 * l) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hD : (0 : ℝ) ≤ ((b ^ (j - 1 - l) : ℕ) : ℝ) := Nat.cast_nonneg _
  by_cases hs : (sPart b u : ℝ) ≤ S
  · rw [if_pos hs, if_pos hs]
    have hg0 : 0 < sPart b u := Nat.gcd_pos_of_pos_left _ hu0
    have hgu : sPart b u ∣ u := Nat.gcd_dvd_left _ _
    have hu' : 0 < u / sPart b u := Nat.div_pos (Nat.le_of_dvd hu0 hgu) hg0
    have hP : (0 : ℝ) < (((u / sPart b u) * q : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hu' hq
    have hG : (0 : ℝ) < (sPart b u : ℝ) := by exact_mod_cast hg0
    have hu : (u : ℝ) = (sPart b u : ℝ) * ((u / sPart b u : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hgu).symm
    have hdiv : ((b ^ (n - 2 * l) / ((u / sPart b u) * q) : ℕ) : ℝ) ≤
        ((b ^ (n - 2 * l) : ℕ) : ℝ) / (((u / sPart b u) * q : ℕ) : ℝ) := Nat.cast_div_le
    have e : (1 + (((b ^ (n - 2 * l) : ℕ) : ℝ) + ((b ^ (j - 1 - l) : ℕ) : ℝ) * (1 + Real.log J)) *
        (sPart b u : ℝ) / ((u : ℝ) * q)) =
        1 + (((b ^ (n - 2 * l) : ℕ) : ℝ) + ((b ^ (j - 1 - l) : ℕ) : ℝ) * (1 + Real.log J)) /
          (((u / sPart b u) * q : ℕ) : ℝ) := by
      rw [hu]; push_cast
      have hU : (0 : ℝ) < ((u / sPart b u : ℕ) : ℝ) := by exact_mod_cast hu'
      have hq' : (0 : ℝ) < q := by exact_mod_cast hq
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hτ
    push_cast at hdiv hP ⊢
    have : ((b ^ (j - 1 - l) : ℕ) : ℝ) * (1 + Real.log J) / (((u / sPart b u : ℕ) : ℝ) * q) =
        ((b ^ (j - 1 - l) : ℕ) : ℝ) * (1 + Real.log J) / (((u / sPart b u : ℕ) : ℝ) * q) := rfl
    rw [add_div]
    linarith [hdiv]
  · rw [if_neg hs, if_neg hs]
    simp only [zero_mul, mul_zero, zero_div, add_zero, mul_one]
    exact hτ

theorem partA_sum (b n l j C0 J U0 Q0 : ℕ) (S : ℝ) (hb2 : 2 ≤ b) (hS : S ≤ 2 ^ l) (hJ : 1 ≤ J) :
    ∑ q ∈ Icc 1 Q0, ∑ u ∈ Icc 1 U0, (if (sPart b u : ℝ) ≤ S then (tauK C0 u : ℝ) else 0) *
      (((b ^ (n - 2 * l) / ((u / sPart b u) * q) + 1 : ℕ) : ℝ) +
        ((b ^ (j - 1 - l) : ℕ) : ℝ) * (1 + Real.log J) / (((u / sPart b u) * q : ℕ) : ℝ)) ≤
    (Q0 : ℝ) * ((U0 : ℝ) * Lg U0 ^ C0) +
      (((b ^ (n - 2 * l) : ℕ) : ℝ) + ((b ^ (j - 1 - l) : ℕ) : ℝ) * (1 + Real.log J)) * Lg Q0 *
        (((b ^ l).divisors.card : ℝ) * Lg U0) ^ C0 := by
  have hlog : 0 ≤ Real.log J := Real.log_nonneg (by exact_mod_cast hJ)
  have hE : 0 ≤ ((b ^ (n - 2 * l) : ℕ) : ℝ) + ((b ^ (j - 1 - l) : ℕ) : ℝ) * (1 + Real.log J) := by
    positivity
  refine le_trans (sum_le_sum fun q hq => sum_le_sum fun u hu =>
    partA_point b n l j C0 J u q S (mem_Icc.1 hu).1 (mem_Icc.1 hq).1 hJ) ?_
  refine uq_sum_small C0 U0 Q0 (b ^ l) (pow_pos (by omega) l) _ hE
    (fun u => if (sPart b u : ℝ) ≤ S then (sPart b u : ℝ) else 0)
    (fun u => by split_ifs <;> positivity) (fun u => ?_)
  by_cases hs : (sPart b u : ℝ) ≤ S
  · rw [if_pos hs]
    have hd := sPart_dvd_of_le b u l S hb2 hS hs
    have : sPart b u ∣ Nat.gcd u (b ^ l) := Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hd
    by_cases hu0 : u = 0
    · subst hu0; simp [sPart]; exact_mod_cast Nat.one_le_pow _ _ (by omega)
    · exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hu0)) this
  · rw [if_neg hs]; exact Nat.cast_nonneg _

theorem trW_eq (b : ℕ) (t : ℕ × ℕ × ℕ) : trW b t = t.2.2 * trP b t := by
  unfold trW trP; ring

theorem partB_sum (b n l j C0 J U0 Q0 : ℕ) (S : ℝ) (hb2 : 2 ≤ b) (hS : S ≤ 2 ^ l) :
    ∑ q ∈ Icc 1 Q0, ∑ u ∈ Icc 1 U0, (if (sPart b u : ℝ) ≤ S then (tauK C0 u : ℝ) else 0) *
      ∑ h ∈ Ico 1 J, tailG 1 (b ^ (j - 1 - l)) (b ^ (n - 2 * l) / ((u / sPart b u) * q) + 1)
        (h * ((u / sPart b u) * q)) ≤
    ∑ t ∈ tripSet b l U0 Q0 J, (tauK C0 t.1 : ℝ) *
      tailG 1 (b ^ (j - 1 - l)) (b ^ (n - 2 * l) / trP b t + 1) (trW b t) := by
  set f : ℕ × ℕ × ℕ → ℝ := fun t => (if (sPart b t.1 : ℝ) ≤ S then (tauK C0 t.1 : ℝ) else 0) *
      tailG 1 (b ^ (j - 1 - l)) (b ^ (n - 2 * l) / trP b t + 1) (trW b t) with hf
  have h1 : ∑ q ∈ Icc 1 Q0, ∑ u ∈ Icc 1 U0, (if (sPart b u : ℝ) ≤ S then (tauK C0 u : ℝ) else 0) *
      ∑ h ∈ Ico 1 J, tailG 1 (b ^ (j - 1 - l)) (b ^ (n - 2 * l) / ((u / sPart b u) * q) + 1)
        (h * ((u / sPart b u) * q)) =
      ∑ t ∈ (Icc 1 U0) ×ˢ (Icc 1 Q0) ×ˢ (Ico 1 J), f t := by
    calc _ = ∑ q ∈ Icc 1 Q0, ∑ u ∈ Icc 1 U0, ∑ h ∈ Ico 1 J, f (u, q, h) := by
          refine sum_congr rfl fun q _ => sum_congr rfl fun u _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun h _ => ?_
          simp only [hf, trW_eq]
          rfl
      _ = ∑ u ∈ Icc 1 U0, ∑ q ∈ Icc 1 Q0, ∑ h ∈ Ico 1 J, f (u, q, h) := sum_comm
      _ = _ := by
          rw [sum_product]
          refine sum_congr rfl fun u _ => ?_
          rw [sum_product]
  have h2 : ∑ t ∈ (Icc 1 U0) ×ˢ (Icc 1 Q0) ×ˢ (Ico 1 J), f t = ∑ t ∈ tripSet b l U0 Q0 J, f t := by
    symm
    refine sum_subset (filter_subset _ _) fun t ht hnt => ?_
    have hs : ¬ (sPart b t.1 : ℝ) ≤ S := fun hs => hnt (by
      unfold tripSet; rw [mem_filter]; exact ⟨ht, sPart_dvd_of_le b t.1 l S hb2 hS hs⟩)
    simp [hf, hs]
  rw [h1, h2]
  refine sum_le_sum fun t ht => ?_
  simp only [hf]
  refine mul_le_mul_of_nonneg_right ?_ (tailG_nonneg _ _ _ _)
  split_ifs <;> simp

end D1220.B3
