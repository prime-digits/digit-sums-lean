import DigitSums.H4P.SpecD5.S3_Bucket

/-!
# Q13143: `∑_{q ≤ D} 1/φ(q) ≪ 1 + log D` (arithmetic input of eq:arc-ii; elementary, no literature).
Proof: `1/φ(q) = (1/q) ∏_{p∣q} (1 + 1/(p-1)) = (1/q) ∑_{t ⊆ P(q)} ∏_{p∈t} 1/(p-1)`, swap sums,
`t ⊆ P(q) ⇒ ∏t ∣ q`, harmonic sum, `∏_p (1 + 1/(p(p-1))) ≤ e`.
-/

open Finset

namespace H4P.SpecD5.LMS.S3

lemma inv_totient_eq (q : ℕ) (hq : 1 ≤ q) :
    (1 : ℝ) / (Nat.totient q : ℝ) =
      (1 / (q : ℝ)) * ∏ p ∈ q.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
  have h := Nat.totient_eq_mul_prod_factors q
  have h' : (Nat.totient q : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - ((p : ℝ))⁻¹) := by
    have := congrArg (fun x : ℚ => (x : ℝ)) h
    simpa using this
  rw [h']
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hprod : ∀ p ∈ q.primeFactors, (1 - ((p : ℝ))⁻¹) ≠ 0 := by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : ((p : ℝ))⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) h2
    linarith
  have e1 : ∀ p ∈ q.primeFactors, (1 + 1 / ((p : ℝ) - 1)) = (1 - ((p : ℝ))⁻¹)⁻¹ := by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  rw [Finset.prod_congr rfl e1, Finset.prod_inv_distrib, one_div, one_div, mul_inv]

lemma telesc (D : ℕ) : ∑ n ∈ Icc 2 D, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 1 := by
  have key : ∀ D : ℕ, 1 ≤ D →
      ∑ n ∈ Icc 2 D, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 1 - 1 / (D : ℝ) := by
    intro D hD
    induction D, hD using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hk0 : (k : ℝ) ≠ 0 := ne_of_gt (by linarith)
      have e : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1)) =
          1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
        have h1 : ((k + 1 : ℕ) : ℝ) - 1 = k := by push_cast; ring
        have h2 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [h1, h2]
        have h3 : (k : ℝ) + 1 ≠ 0 := by linarith
        field_simp
        ring
      rw [e]
      push_cast
      linarith
  rcases Nat.eq_zero_or_pos D with h | h
  · subst h; simp
  · have := key D h
    have : (0 : ℝ) ≤ 1 / (D : ℝ) := by positivity
    linarith

lemma harm_le (D : ℕ) (hD : 1 ≤ D) : ∑ m ∈ Icc 1 D, (1 : ℝ) / m ≤ 2 * (1 + Real.log D) := by
  have h := sum_inv_le (D + 1)
  have e : Icc 1 D = Ico 1 (D + 1) := by ext x; simp [Nat.lt_succ_iff]
  rw [e]
  refine le_trans h ?_
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have h1 : Real.log ((D : ℝ) + 1) ≤ Real.log D + Real.log 2 := by
    rw [← Real.log_mul (by linarith) (by norm_num)]
    exact Real.log_le_log (by linarith) (by linarith)
  have h2 := Real.log_two_lt_d9
  have h0 : 0 ≤ Real.log D := Real.log_nonneg hD'
  push_cast
  linarith

theorem sum_inv_totient_le (D : ℕ) (hD : 1 ≤ D) :
    ∑ q ∈ Icc 1 D, (1 : ℝ) / (Nat.totient q : ℝ) ≤ 6 * (1 + Real.log D) := by
  classical
  set PP : Finset ℕ := (Icc 2 D).filter Nat.Prime with hPP
  set w : Finset ℕ → ℝ := fun t => ∏ p ∈ t, 1 / ((p : ℝ) - 1) with hw
  set v : Finset ℕ → ℝ := fun t => ∏ p ∈ t, 1 / ((p : ℝ) * ((p : ℝ) - 1)) with hv
  have hPq : ∀ q ∈ Icc 1 D, q.primeFactors ⊆ PP := by
    intro q hq p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hpq : p ∣ q := Nat.dvd_of_mem_primeFactors hp
    simp only [mem_Icc] at hq
    simp only [hPP, mem_filter, mem_Icc]
    exact ⟨⟨hp'.two_le, le_trans (Nat.le_of_dvd (by omega) hpq) hq.2⟩, hp'⟩
  -- step a
  have ha : ∀ q ∈ Icc 1 D, (1 : ℝ) / (Nat.totient q : ℝ) =
      ∑ t ∈ PP.powerset, if t ⊆ q.primeFactors then (1 / (q : ℝ)) * w t else 0 := by
    intro q hq
    have hq1 : 1 ≤ q := (mem_Icc.1 hq).1
    rw [inv_totient_eq q hq1, Finset.prod_one_add, Finset.mul_sum]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext t
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h => ⟨h.trans (hPq q hq), h⟩, fun h => h.2⟩
  have hb : ∑ q ∈ Icc 1 D, (1 : ℝ) / (Nat.totient q : ℝ) =
      ∑ t ∈ PP.powerset, ∑ q ∈ Icc 1 D, if t ⊆ q.primeFactors then (1 / (q : ℝ)) * w t else 0 := by
    rw [Finset.sum_congr rfl ha, Finset.sum_comm]
  rw [hb]
  -- step c/d
  have hc : ∀ t ∈ PP.powerset, (∑ q ∈ Icc 1 D, if t ⊆ q.primeFactors then (1 / (q : ℝ)) * w t else 0)
      ≤ v t * (2 * (1 + Real.log D)) := by
    intro t ht
    have htP : ∀ p ∈ t, p.Prime := by
      intro p hp
      have := mem_powerset.1 ht hp
      simp only [hPP, mem_filter] at this
      exact this.2
    have hw0 : 0 ≤ w t := by
      refine Finset.prod_nonneg (fun p hp => ?_)
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (htP p hp).two_le
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    set d : ℕ := ∏ p ∈ t, p with hd
    have hdpos : 0 < d := Finset.prod_pos (fun p hp => (htP p hp).pos)
    have hdR : (d : ℝ) = ∏ p ∈ t, (p : ℝ) := by rw [hd]; push_cast; rfl
    have hwv : w t * (1 / (d : ℝ)) = v t := by
      rw [hdR, hw, hv, one_div, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (htP p hp).two_le
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
    have hdiv : ∀ q ∈ Icc 1 D, t ⊆ q.primeFactors → d ∣ q := by
      intro q hq hsub
      exact Finset.prod_primes_dvd q (fun p hp => (htP p hp).prime)
        (fun p hp => Nat.dvd_of_mem_primeFactors (hsub hp))
    calc (∑ q ∈ Icc 1 D, if t ⊆ q.primeFactors then (1 / (q : ℝ)) * w t else 0)
        ≤ ∑ q ∈ (Icc 1 D).filter (fun q => d ∣ q), (1 / (q : ℝ)) * w t := by
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro q hq
          simp only [mem_filter] at hq ⊢
          exact ⟨hq.1, hdiv q hq.1 hq.2⟩
      _ ≤ ∑ q ∈ (Icc 1 D).image (fun m => d * m), (1 / (q : ℝ)) * w t := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro q hq
          simp only [mem_filter, mem_Icc] at hq
          obtain ⟨⟨hq1, hq2⟩, m, rfl⟩ := hq
          simp only [mem_image, mem_Icc]
          refine ⟨m, ⟨?_, ?_⟩, rfl⟩
          · rcases Nat.eq_zero_or_pos m with h0 | h0
            · subst h0; simp at hq1
            · exact h0
          · exact le_trans (Nat.le_mul_of_pos_left m hdpos) hq2
      _ = ∑ m ∈ Icc 1 D, (1 / ((d * m : ℕ) : ℝ)) * w t := by
          rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hdpos h)]
      _ = (w t * (1 / (d : ℝ))) * ∑ m ∈ Icc 1 D, (1 : ℝ) / m := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun m _ => ?_)
          push_cast
          ring
      _ ≤ v t * (2 * (1 + Real.log D)) := by
          rw [hwv]
          exact mul_le_mul_of_nonneg_left (harm_le D hD) (by
            rw [← hwv]; exact mul_nonneg hw0 (by positivity))
  refine le_trans (Finset.sum_le_sum hc) ?_
  rw [← Finset.sum_mul]
  have hsum : ∑ t ∈ PP.powerset, v t = ∏ p ∈ PP, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [Finset.prod_one_add]
  have hexp : ∏ p ∈ PP, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 3 := by
    calc ∏ p ∈ PP, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1)))
        ≤ ∏ p ∈ PP, Real.exp (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
          refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
          · have h2 : (2 : ℝ) ≤ p := by
              simp only [hPP, mem_filter, mem_Icc] at hp
              exact_mod_cast hp.1.1
            have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            positivity
          · linarith [Real.add_one_le_exp (1 / ((p : ℝ) * ((p : ℝ) - 1)))]
      _ = Real.exp (∑ p ∈ PP, 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by rw [Real.exp_sum]
      _ ≤ Real.exp 1 := by
          apply Real.exp_le_exp.2
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n hn _ => ?_)) (telesc D)
          · intro p hp
            simp only [hPP, mem_filter] at hp
            exact hp.1
          · have h2 : (2 : ℝ) ≤ n := by
              simp only [mem_Icc] at hn
              exact_mod_cast hn.1
            have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
            positivity
      _ ≤ 3 := by
          have := Real.exp_one_lt_d9
          linarith
  rw [hsum]
  have hlog : 0 ≤ 2 * (1 + Real.log D) := by
    have : 0 ≤ Real.log D := Real.log_nonneg (by exact_mod_cast hD)
    linarith
  calc _ ≤ 3 * (2 * (1 + Real.log D)) := mul_le_mul_of_nonneg_right hexp hlog
    _ = 6 * (1 + Real.log D) := by ring

end H4P.SpecD5.LMS.S3

#print axioms H4P.SpecD5.LMS.S3.sum_inv_totient_le
