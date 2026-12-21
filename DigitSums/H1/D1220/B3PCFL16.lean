import DigitSums.H1.D1220.B3PCFL15

/-!
# D1220 / (b3): Q13198, one dyadic block `2^i ≤ u'q < 2^(i+1)` of the large regime
-/

namespace D1220.B3

open SpecB1B5 D1220.B3Div
open scoped BigOperators Classical
open Finset

/-- The triples `(u,q,h)` of the large regime. -/
def tripSet (b l U0 Q0 J : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Icc 1 U0) ×ˢ (Icc 1 Q0) ×ˢ (Ico 1 J)).filter (fun t => sPart b t.1 ∣ b ^ l)

def trP (b : ℕ) (t : ℕ × ℕ × ℕ) : ℕ := (t.1 / sPart b t.1) * t.2.1

def trW (b : ℕ) (t : ℕ × ℕ × ℕ) : ℕ := t.2.2 * (t.1 / sPart b t.1) * t.2.1

theorem tripSet_facts (b l U0 Q0 J : ℕ) (t : ℕ × ℕ × ℕ) (ht : t ∈ tripSet b l U0 Q0 J) :
    1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 ∧ sPart b t.1 ∣ b ^ l ∧ t.1 ≤ U0 ∧ t.2.1 ≤ Q0 ∧ t.2.2 < J := by
  unfold tripSet at ht
  rw [mem_filter, mem_product, mem_product, mem_Icc, mem_Icc, mem_Ico] at ht
  obtain ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩, h7⟩ := ht
  exact ⟨h1, h3, h5, h7, h2, h4, h6⟩

theorem trP_pos_le (b l U0 Q0 J : ℕ) (hb : 0 < b) (t : ℕ × ℕ × ℕ) (ht : t ∈ tripSet b l U0 Q0 J) :
    1 ≤ trP b t ∧ trP b t ≤ U0 * Q0 := by
  obtain ⟨h1, h3, h5, h7, h2, h4, h6⟩ := tripSet_facts b l U0 Q0 J t ht
  have hd : sPart b t.1 ∣ t.1 := Nat.gcd_dvd_left _ _
  have hg : 0 < sPart b t.1 := Nat.gcd_pos_of_pos_left _ (by omega)
  have hu' : 1 ≤ t.1 / sPart b t.1 := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hg
  have hu'le : t.1 / sPart b t.1 ≤ U0 := (Nat.div_le_self _ _).trans h2
  unfold trP
  exact ⟨Nat.mul_pos hu' (by omega), Nat.mul_le_mul hu'le h4⟩

/-- Block bound. -/
theorem block_bound (b l C0 U0 Q0 J D Mz i : ℕ) (hb : 0 < b) (hJ : 1 ≤ J) (hD : 1 ≤ D)
    (hi : 2 ^ i ≤ U0 * Q0) :
    ∑ t ∈ (tripSet b l U0 Q0 J).filter (fun t => Nat.log 2 (trP b t) = i),
        (tauK C0 t.1 : ℝ) * tailG 1 D (Mz / trP b t + 1) (trW b t) ≤
      Real.sqrt (6 * (∑ g ∈ (b ^ l).divisors, (tauK C0 g : ℝ)) ^ 2 *
        Lg (2 * J * (U0 * Q0)) ^ ((C0 + 2) * (C0 + 2)) *
        (2 * (J : ℝ) * ((Mz : ℝ) + (U0 * Q0 : ℕ))) * (2 * (J : ℝ) * ((U0 * Q0 : ℕ) : ℝ) + D)) := by
  set Ti := (tripSet b l U0 Q0 J).filter (fun t => Nat.log 2 (trP b t) = i) with hTi
  set A : ℝ := ∑ g ∈ (b ^ l).divisors, (tauK C0 g : ℝ) with hA
  set X : ℕ := U0 * Q0 with hX
  set W : ℕ := J * 2 ^ (i + 1) with hW
  set Li : ℕ := Mz / 2 ^ i + 1 with hLi
  have hmem : ∀ t ∈ Ti, 2 ^ i ≤ trP b t ∧ trP b t < 2 ^ (i + 1) ∧ 1 ≤ trW b t ∧ trW b t ≤ W := by
    intro t ht
    rw [hTi, mem_filter] at ht
    have hP := trP_pos_le b l U0 Q0 J hb t ht.1
    have hf := tripSet_facts b l U0 Q0 J t ht.1
    have h1 : 2 ^ (Nat.log 2 (trP b t)) ≤ trP b t := Nat.pow_log_le_self 2 (by omega)
    have h2 : trP b t < 2 ^ (Nat.log 2 (trP b t) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    rw [ht.2] at h1 h2
    refine ⟨h1, h2, ?_, ?_⟩
    · unfold trW; rw [mul_assoc]; exact Nat.mul_pos (by omega) (by have := hP.1; unfold trP at this; exact this)
    · unfold trW
      rw [mul_assoc]
      have : t.2.2 ≤ J := hf.2.2.2.2.2.2.le
      calc t.2.2 * (t.1 / sPart b t.1 * t.2.1) = t.2.2 * trP b t := rfl
        _ ≤ J * 2 ^ (i + 1) := Nat.mul_le_mul this h2.le
  have hmono : ∀ t ∈ Ti, tailG 1 D (Mz / trP b t + 1) (trW b t) ≤ tailG 1 D Li (trW b t) := by
    intro t ht
    refine tailG_mono_L _ _ _ _ _ ?_
    have h0 := (hmem t ht).1
    rw [hLi]
    have h3 : Mz / trP b t ≤ Mz / 2 ^ i := Nat.div_le_div_left h0 (by positivity)
    exact Nat.add_le_add_right h3 1
  have hρ : ∑ w ∈ Icc 1 W, (∑ t ∈ Ti.filter (fun t => trW b t = w), (tauK C0 t.1 : ℝ)) ^ 2 ≤
      A ^ 2 * ((W : ℝ) * Lg W ^ ((C0 + 2) * (C0 + 2))) := by
    calc _ ≤ ∑ w ∈ Icc 1 W, (A * (tauK (C0 + 2) w : ℝ)) ^ 2 := by
          refine sum_le_sum fun w hw => ?_
          have hw1 := (mem_Icc.1 hw).1
          have hr := rho_bound b l C0 w hb hw1 Ti (by
            intro t ht
            have := tripSet_facts b l U0 Q0 J t (mem_filter.1 ht).1
            exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩)
          have hnn : 0 ≤ ∑ t ∈ Ti.filter (fun t => trW b t = w), (tauK C0 t.1 : ℝ) :=
            sum_nonneg fun _ _ => Nat.cast_nonneg _
          exact pow_le_pow_left₀ hnn hr 2
      _ = A ^ 2 * ∑ w ∈ Icc 1 W, (tauK (C0 + 2) w : ℝ) ^ 2 := by
          rw [mul_sum]; refine sum_congr rfl fun w _ => ?_; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_tauK_sq_le W (C0 + 2)) (sq_nonneg _)
  have hLi1 : 1 ≤ Li := by rw [hLi]; exact Nat.succ_pos _
  have hD1 : 1 ≤ D := hD
  have hφ : ∀ t ∈ Ti, trW b t ∈ Icc 1 W := fun t ht => by
    have := hmem t ht; exact mem_Icc.2 ⟨this.2.2.1, this.2.2.2⟩
  have hstep1 : ∑ t ∈ Ti, (tauK C0 t.1 : ℝ) * tailG 1 D (Mz / trP b t + 1) (trW b t) ≤
      ∑ t ∈ Ti, (tauK C0 t.1 : ℝ) * tailG 1 D Li (trW b t) :=
    sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hmono t ht) (Nat.cast_nonneg _)
  have hstep2 := large_block Ti W D Li hD1 hLi1 (trW b) hφ (fun t => (tauK C0 t.1 : ℝ)) _ hρ
  refine hstep1.trans (hstep2.trans ?_)
  have hR0 : 0 ≤ A ^ 2 * ((W : ℝ) * Lg W ^ ((C0 + 2) * (C0 + 2))) := by
    have := Lg_nonneg W; positivity
  rw [← Real.sqrt_mul hR0]
  refine Real.sqrt_le_sqrt ?_
  -- numeric core
  have h2i : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have hXi : ((2 ^ i : ℕ) : ℝ) ≤ ((U0 * Q0 : ℕ) : ℝ) := by exact_mod_cast hi
  have hdiv : ((Mz / 2 ^ i : ℕ) : ℝ) * 2 ^ i ≤ Mz := by
    exact_mod_cast Nat.div_mul_le_self Mz (2 ^ i)
  have hWR : (W : ℝ) = J * 2 ^ (i + 1) := by rw [hW]; push_cast; ring
  have hLiR : (Li : ℝ) = ((Mz / 2 ^ i : ℕ) : ℝ) + 1 := by rw [hLi]; push_cast; rfl
  have hWL : (W : ℝ) * Li ≤ 2 * J * ((Mz : ℝ) + (U0 * Q0 : ℕ)) := by
    rw [hWR, hLiR, pow_succ]
    push_cast at hXi ⊢
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
    nlinarith [mul_nonneg hJ0 (sub_nonneg.2 hdiv), mul_nonneg hJ0 (sub_nonneg.2 hXi)]
  have hWD : (W : ℝ) + D ≤ 2 * J * ((U0 * Q0 : ℕ) : ℝ) + D := by
    rw [hWR, pow_succ]
    push_cast at hXi ⊢
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
    nlinarith [mul_nonneg hJ0 (sub_nonneg.2 hXi)]
  have hLg : Lg W ^ ((C0 + 2) * (C0 + 2)) ≤ Lg (2 * J * (U0 * Q0)) ^ ((C0 + 2) * (C0 + 2)) := by
    refine pow_le_pow_left₀ (Lg_nonneg _) (Lg_mono ?_) _
    rw [hW]
    have : 2 ^ (i + 1) ≤ 2 * (U0 * Q0) := by rw [pow_succ]; omega
    calc J * 2 ^ (i + 1) ≤ J * (2 * (U0 * Q0)) := Nat.mul_le_mul_left _ this
      _ = 2 * J * (U0 * Q0) := by ring
  have hLgn := Lg_nonneg W
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hLi0 : (0 : ℝ) ≤ Li := Nat.cast_nonneg _
  have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have hpowW : 0 ≤ Lg W ^ ((C0 + 2) * (C0 + 2)) := by positivity
  calc A ^ 2 * ((W : ℝ) * Lg W ^ ((C0 + 2) * (C0 + 2))) * (6 * ((W : ℝ) + D) * Li)
      = 6 * A ^ 2 * Lg W ^ ((C0 + 2) * (C0 + 2)) * ((W : ℝ) * Li) * ((W : ℝ) + D) := by ring
    _ ≤ 6 * A ^ 2 * Lg (2 * J * (U0 * Q0)) ^ ((C0 + 2) * (C0 + 2)) *
          (2 * (J : ℝ) * ((Mz : ℝ) + (U0 * Q0 : ℕ))) * (2 * (J : ℝ) * ((U0 * Q0 : ℕ) : ℝ) + D) := by
        have hA2 : 0 ≤ A ^ 2 := sq_nonneg _
        have hLg' := Lg_nonneg (2 * J * (U0 * Q0))
        have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
        have hM0 : (0 : ℝ) ≤ Mz := Nat.cast_nonneg _
        have hX0 : (0 : ℝ) ≤ ((U0 * Q0 : ℕ) : ℝ) := Nat.cast_nonneg _
        have e1 : 6 * A ^ 2 * Lg W ^ ((C0 + 2) * (C0 + 2)) ≤
            6 * A ^ 2 * Lg (2 * J * (U0 * Q0)) ^ ((C0 + 2) * (C0 + 2)) :=
          mul_le_mul_of_nonneg_left hLg (by positivity)
        refine mul_le_mul (mul_le_mul e1 hWL (by positivity) (by positivity)) hWD (by positivity)
          (by positivity)

end D1220.B3
