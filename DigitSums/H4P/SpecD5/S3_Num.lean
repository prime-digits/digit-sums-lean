import Mathlib

/-! Q13046 / N3.9 Step 3: elementary number-theoretic lemmas (no literature input).
* `prod_one_sub_inv_ge`, `totient_mul_log_ge`: `q ≤ φ(q) (log₂ q + 1)`.
-/

open Finset

namespace H4P.SpecD5.LMS.S3

/-- `∏_{p∈S}(1-1/p) ≥ 1/(|S|+1)` for a finite set `S` of integers `≥ 2`. -/
theorem prod_one_sub_inv_ge : ∀ S : Finset ℕ, (∀ x ∈ S, 2 ≤ x) →
    1 / ((S.card : ℝ) + 1) ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
  intro S
  induction S using Finset.induction_on_max with
  | empty => intro _; simp
  | insert p S hlt ih =>
    intro hS
    have hpS : p ∉ S := fun h => lt_irrefl _ (hlt p h)
    have hS2 : ∀ x ∈ S, 2 ≤ x := fun x hx => hS x (mem_insert_of_mem hx)
    have hp2 : 2 ≤ p := hS p (mem_insert_self _ _)
    have ih' := ih hS2
    -- card of insert p S ≤ p - 1
    have hsub : insert p S ⊆ Icc 2 p := by
      intro x hx
      rw [mem_insert] at hx
      rcases hx with rfl | hx
      · exact mem_Icc.mpr ⟨hp2, le_rfl⟩
      · exact mem_Icc.mpr ⟨hS2 x hx, (hlt x hx).le⟩
    have hcard : (insert p S).card ≤ p - 1 := by
      have := card_le_card hsub
      simpa using this
    have hc : S.card + 2 ≤ p := by
      rw [card_insert_of_notMem hpS] at hcard; omega
    rw [prod_insert hpS, card_insert_of_notMem hpS]
    have hpR : ((S.card : ℝ) + 2) ≤ (p : ℝ) := by exact_mod_cast hc
    have hs0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have hp0 : (0 : ℝ) < p := by linarith
    have h1 : ((S.card : ℝ) + 1) / ((S.card : ℝ) + 2) ≤ 1 - 1 / (p : ℝ) := by
      rw [div_le_iff₀ (by linarith), sub_mul, one_mul, div_mul_eq_mul_div, one_mul,
        sub_eq_add_neg]
      have : (1 : ℝ) / p * ((S.card : ℝ) + 2) ≤ 1 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_one hp0]; linarith
      have : ((S.card : ℝ) + 2) / p ≤ 1 := by rwa [div_le_one hp0]
      have e : (1 - 1 / (p : ℝ)) * ((S.card : ℝ) + 2) = ((S.card : ℝ) + 2) - ((S.card : ℝ) + 2) / p := by
        field_simp
      linarith [e]
    push_cast
    calc 1 / ((S.card : ℝ) + 1 + 1)
        = (((S.card : ℝ) + 1) / ((S.card : ℝ) + 2)) * (1 / ((S.card : ℝ) + 1)) := by
          field_simp; ring
      _ ≤ (1 - 1 / (p : ℝ)) * ∏ x ∈ S, (1 - 1 / (x : ℝ)) := by
          apply mul_le_mul h1 ih' (by positivity)
          have : (0:ℝ) ≤ 1 - 1 / (p : ℝ) := by
            have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one hp0]; exact_mod_cast (by omega : 1 ≤ p)
            linarith
          linarith [h1, show (0:ℝ) ≤ ((S.card : ℝ) + 1) / ((S.card : ℝ) + 2) by positivity]

theorem omega_le_log (q : ℕ) (hq : 1 ≤ q) : q.primeFactors.card ≤ Nat.log 2 q := by
  have h1 : 2 ^ q.primeFactors.card ≤ ∏ p ∈ q.primeFactors, p := by
    have := Finset.pow_card_le_prod q.primeFactors (fun p => p) 2
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    simpa using this
  have h2 : ∏ p ∈ q.primeFactors, p ≤ q :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
  exact Nat.le_log_of_pow_le (by norm_num) (h1.trans h2)

/-- `q ≤ φ(q) (⌊log₂ q⌋ + 1)`. -/
theorem totient_mul_log_ge (q : ℕ) (hq : 1 ≤ q) :
    (q : ℝ) ≤ (Nat.totient q : ℝ) * ((Nat.log 2 q : ℝ) + 1) := by
  have h := prod_one_sub_inv_ge q.primeFactors (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have ht := Nat.totient_eq_mul_prod_factors q
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hω : (q.primeFactors.card : ℝ) ≤ Nat.log 2 q := by exact_mod_cast omega_le_log q hq
  have hprod : ∏ p ∈ q.primeFactors, (1 - ((p : ℝ))⁻¹) = ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) := by
    simp
  have ht' : (Nat.totient q : ℝ) = q * ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) := by
    have : ((Nat.totient q : ℚ) : ℝ) = ((q * ∏ p ∈ q.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by
      rw [ht]
    push_cast at this
    rw [hprod] at this
    simpa using this
  rw [ht']
  have hpos : 0 < ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) :=
    lt_of_lt_of_le (by positivity) h
  have hfin : 1 / ((q.primeFactors.card : ℝ) + 1) ≤ ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) := h
  have : 1 ≤ ((q.primeFactors.card : ℝ) + 1) * ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) := by
    rw [div_le_iff₀ (by positivity)] at hfin
    linarith
  calc (q : ℝ) = q * 1 := by ring
    _ ≤ q * (((q.primeFactors.card : ℝ) + 1) * ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ))) :=
        mul_le_mul_of_nonneg_left this hq0.le
    _ ≤ q * (((Nat.log 2 q : ℝ) + 1) * ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ hq0.le
        exact mul_le_mul_of_nonneg_right (by linarith) hpos.le
    _ = ((q : ℝ) * ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ))) * ((Nat.log 2 q : ℝ) + 1) := by ring

end H4P.SpecD5.LMS.S3

#print axioms H4P.SpecD5.LMS.S3.totient_mul_log_ge
