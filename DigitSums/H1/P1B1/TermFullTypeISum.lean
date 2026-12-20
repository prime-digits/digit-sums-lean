import Mathlib
import DigitSums.H1.P1B1.TermFullTypeIDen
import DigitSums.H1.P1B1.DivisorMoments

/-!
# prop:term-full Step 2: summing the Type I denominators over `u ≤ A`, `q ≤ Q`
(Duet E, thread b1poly, 20 Dec 2026)

From `TermFullTypeIDen.typeI_denominators_tau` (`‖D(u,q)‖ ≤ (1+τ(q))/(uφ(q)) ∑_{1<w∣uq} R(w)`)
and the divisor-moment tools of `DivisorMoments`:

* `sum_dvd_T_div_le`: `∑_{n ≤ X, w ∣ n} τ_K(n)/n ≤ τ_K(w)/w · (1 + log X)^K`.
* `pair_sum_le`: `∑_{u ≤ A} ∑_{q ≤ Q} [w ∣ uq] g(u) h(q) ≤ ∑_{n ≤ AQ, w ∣ n} ∑_{uq = n} g(u) h(q)`.
* `typeI_sum_denominators`: for `‖α_u‖ ≤ τ_{C₀}(u)`,
  `∑_{q ≤ Q} ∑_{u ≤ A, (u,q)=1} ‖α_u‖ ‖D(u,q)‖ ≤ ∑_{2 ≤ w ≤ AQ} 2 τ_{C₀+4}(w)/w · (1 + log AQ)^{C₀+4} R(w)`.

So the Type I part of term-full Step 2 is reduced to a weighted sum of `R(w)` over reduced
denominators `1 < w ≤ AQ`, weight `wt(w) = 2 τ_{C₀+4}(w)(1 + log AQ)^{C₀+4}/w`; for a cylinder
`R(w) = #Z · redSum(w)` (`TermFullTypeIDen.R_cyl`), the input of `WindowClip.digital_savings_explicit`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace DigitSums.H1.P1B1.TermFullTypeISum

open Finset
open scoped BigOperators
open DigitSums.H1.P1B1.DivisorMoments DigitSums.H1.P1B1.TermFullTypeIDen

/-- `∑_{n ≤ X, w ∣ n} τ_K(n)/n ≤ τ_K(w)/w · (1 + log X)^K`. -/
theorem sum_dvd_T_div_le (K X w : ℕ) (hw : 1 ≤ w) :
    ∑ n ∈ (Icc 1 X).filter (fun n => w ∣ n), (T K n : ℝ) / n ≤
      (T K w : ℝ) / w * (1 + Real.log X) ^ K := by
  have hwpos : (0 : ℝ) < w := by exact_mod_cast hw
  have himg : (Icc 1 X).filter (fun n => w ∣ n) ⊆ (Icc 1 X).image (fun k => w * k) := by
    intro n hn
    obtain ⟨hnX, ⟨k, rfl⟩⟩ := mem_filter.mp hn
    rw [mem_image]
    refine ⟨k, ?_, rfl⟩
    obtain ⟨h1, h2⟩ := mem_Icc.mp hnX
    have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at h1
      · exact hk
    exact mem_Icc.2 ⟨hk, le_trans (Nat.le_mul_of_pos_left k (by omega)) h2⟩
  calc ∑ n ∈ (Icc 1 X).filter (fun n => w ∣ n), (T K n : ℝ) / n
      ≤ ∑ n ∈ (Icc 1 X).image (fun k => w * k), (T K n : ℝ) / n :=
        sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
    _ ≤ ∑ k ∈ Icc 1 X, (T K (w * k) : ℝ) / ((w * k : ℕ) : ℝ) :=
        sum_image_le_of_nonneg fun _ _ => by positivity
    _ ≤ ∑ k ∈ Icc 1 X, (T K w : ℝ) / w * ((T K k : ℝ) / k) := by
        refine sum_le_sum fun k hk => ?_
        have hk1 : (0 : ℝ) < k := by exact_mod_cast (mem_Icc.mp hk).1
        rw [div_mul_div_comm, Nat.cast_mul]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast T_submul K w k
    _ = (T K w : ℝ) / w * ∑ k ∈ Icc 1 X, (T K k : ℝ) / k := by rw [mul_sum]
    _ ≤ (T K w : ℝ) / w * (1 + Real.log X) ^ K :=
        mul_le_mul_of_nonneg_left (sum_T_div_le K X) (by positivity)

/-- Pairs `(u, q) ∈ [1,A] × [1,Q]` regrouped by `n = uq`. -/
theorem pair_sum_le (A Q w : ℕ) (F : ℕ → ℕ → ℝ) (hF : ∀ u q, 0 ≤ F u q) :
    ∑ u ∈ Icc 1 A, ∑ q ∈ Icc 1 Q, (if w ∣ u * q then F u q else 0) ≤
      ∑ n ∈ (Icc 1 (A * Q)).filter (fun n => w ∣ n),
        ∑ x ∈ n.divisorsAntidiagonal, F x.1 x.2 := by
  rw [← sum_product', ← Finset.sum_biUnion]
  · rw [sum_ite, sum_const_zero, add_zero]
    apply sum_le_sum_of_subset_of_nonneg
    · intro x hx
      obtain ⟨hxP, hw⟩ := mem_filter.mp hx
      simp only [mem_product, mem_Icc] at hxP
      rw [mem_biUnion]
      refine ⟨x.1 * x.2, mem_filter.2 ⟨mem_Icc.2 ⟨Nat.mul_pos hxP.1.1 hxP.2.1,
        Nat.mul_le_mul hxP.1.2 hxP.2.2⟩, hw⟩, Nat.mem_divisorsAntidiagonal.2 ⟨rfl, ?_⟩⟩
      exact (Nat.mul_pos hxP.1.1 hxP.2.1).ne'
    · intro x _ _; exact hF _ _
  · intro n1 _ n2 _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hne ((Nat.mem_divisorsAntidiagonal.mp hx1).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hx2).1)

/-- `(1 + τ(q))/φ(q) ≤ 2 τ_4(q)/q`. -/
lemma one_add_tau_div_totient_le {q : ℕ} (hq : 1 ≤ q) :
    (1 + (q.divisors.card : ℝ)) / q.totient ≤ 2 * (T 4 q : ℝ) / q := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hK1 := DigitSums.H1.SH.K1 q
  have hτ1 : (1 : ℝ) ≤ q.divisors.card := by
    exact_mod_cast Finset.card_pos.2 ⟨1, Nat.one_mem_divisors.2 (by omega)⟩
  have h4 : ((q.divisors.card : ℝ)) ^ 2 ≤ T 4 q := by
    have := T_mul_le 2 2 q
    rw [T_two_eq_card] at this
    exact_mod_cast (by nlinarith [this] : (q.divisors.card) ^ 2 ≤ T 4 q)
  rw [div_le_div_iff₀ hφ hq0]
  calc (1 + (q.divisors.card : ℝ)) * q ≤ (2 * q.divisors.card) * q := by nlinarith
    _ ≤ (2 * q.divisors.card) * (q.totient * q.divisors.card) := by
        apply mul_le_mul_of_nonneg_left hK1; positivity
    _ = 2 * (q.divisors.card : ℝ) ^ 2 * q.totient := by ring
    _ ≤ 2 * (T 4 q : ℝ) * q.totient := by gcongr

/-- **Type I, summed over `u ≤ A` and `q ≤ Q`, in reduced denominators.** -/
theorem typeI_sum_denominators (S : Finset ℕ) (f : ℕ → ℂ) (A Q C0 : ℕ) (α : ℕ → ℂ)
    (hα : ∀ u, ‖α u‖ ≤ (T C0 u : ℝ)) (a_q : ℕ → ℕ) :
    ∑ q ∈ Icc 1 Q, ∑ u ∈ (Icc 1 A).filter (fun u => Nat.Coprime u q),
        ‖α u‖ * ‖∑ x ∈ S.filter (fun x => x % u = 0 % u ∧ x % q = a_q q % q), f x -
          ((q.totient : ℂ))⁻¹ *
            ∑ x ∈ S.filter (fun x => x % u = 0 % u ∧ Nat.Coprime x q), f x‖ ≤
      ∑ w ∈ Icc 2 (A * Q), 2 * (T (C0 + 4) w : ℝ) / w *
        (1 + Real.log (A * Q : ℕ)) ^ (C0 + 4) * R S f w := by
  set X := A * Q
  set c : ℕ → ℕ → ℝ := fun u q => (T C0 u : ℝ) * (2 * (T 4 q : ℝ) / q) / u
  have hc0 : ∀ u q, 0 ≤ c u q := fun u q => by positivity
  -- step 1: each term
  have hterm : ∀ q ∈ Icc 1 Q, ∀ u ∈ (Icc 1 A).filter (fun u => Nat.Coprime u q),
      ‖α u‖ * ‖∑ x ∈ S.filter (fun x => x % u = 0 % u ∧ x % q = a_q q % q), f x -
          ((q.totient : ℂ))⁻¹ *
            ∑ x ∈ S.filter (fun x => x % u = 0 % u ∧ Nat.Coprime x q), f x‖ ≤
        ∑ w ∈ Icc 2 X, (if w ∣ u * q then c u q else 0) * R S f w := by
    intro q hq u hu
    obtain ⟨hu', huq⟩ := mem_filter.mp hu
    have hq1 := (mem_Icc.mp hq).1
    have hu1 := (mem_Icc.mp hu').1
    have h := typeI_denominators_tau S f (a := a_q q) hu1 hq1 huq
    have hu0 : (0 : ℝ) < u := by exact_mod_cast hu1
    have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq1
    have hcoef : ‖α u‖ * ((1 + (q.divisors.card : ℝ)) / ((u : ℝ) * q.totient)) ≤ c u q := by
      have h1 := one_add_tau_div_totient_le hq1
      have : (1 + (q.divisors.card : ℝ)) / ((u : ℝ) * q.totient) =
          (1 + (q.divisors.card : ℝ)) / q.totient / u := by rw [div_div, mul_comm]
      rw [this]
      simp only [c]
      rw [mul_div_assoc']
      apply div_le_div_of_nonneg_right _ hu0.le
      exact mul_le_mul (hα u) h1 (by positivity) (Nat.cast_nonneg _)
    have hsub : ∑ w ∈ (u * q).divisors.erase 1, R S f w ≤
        ∑ w ∈ Icc 2 X, (if w ∣ u * q then (1 : ℝ) else 0) * R S f w := by
      rw [show ∑ w ∈ Icc 2 X, (if w ∣ u * q then (1 : ℝ) else 0) * R S f w =
          ∑ w ∈ (Icc 2 X).filter (fun w => w ∣ u * q), R S f w by
        rw [sum_filter]; refine sum_congr rfl fun w _ => ?_; split_ifs <;> simp]
      apply sum_le_sum_of_subset_of_nonneg _ fun w _ _ => R_nonneg S f w
      intro w hw
      obtain ⟨hw1, hwd⟩ := mem_erase.mp hw
      have hwd' := Nat.dvd_of_mem_divisors hwd
      have huq0 : 0 < u * q := Nat.mul_pos hu1 hq1
      have hw0 : 1 ≤ w := Nat.pos_of_dvd_of_pos hwd' huq0
      refine mem_filter.2 ⟨mem_Icc.2 ⟨by omega, ?_⟩, hwd'⟩
      exact (Nat.le_of_dvd huq0 hwd').trans
        (Nat.mul_le_mul (mem_Icc.mp hu').2 (mem_Icc.mp hq).2)
    have hRt : 0 ≤ ∑ w ∈ (u * q).divisors.erase 1, R S f w :=
      sum_nonneg fun w _ => R_nonneg S f w
    calc _ ≤ ‖α u‖ * ((1 + (q.divisors.card : ℝ)) / ((u : ℝ) * q.totient) *
            ∑ w ∈ (u * q).divisors.erase 1, R S f w) :=
          mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = ‖α u‖ * ((1 + (q.divisors.card : ℝ)) / ((u : ℝ) * q.totient)) *
            ∑ w ∈ (u * q).divisors.erase 1, R S f w := by ring
      _ ≤ c u q * ∑ w ∈ Icc 2 X, (if w ∣ u * q then (1 : ℝ) else 0) * R S f w :=
          mul_le_mul hcoef hsub hRt (hc0 u q)
      _ = ∑ w ∈ Icc 2 X, (if w ∣ u * q then c u q else 0) * R S f w := by
          rw [mul_sum]; refine sum_congr rfl fun w _ => ?_; split_ifs <;> simp
  -- step 2: swap and bound the weight
  have hW : ∀ w ∈ Icc 2 X, ∑ q ∈ Icc 1 Q, ∑ u ∈ Icc 1 A, (if w ∣ u * q then c u q else 0) ≤
      2 * (T (C0 + 4) w : ℝ) / w * (1 + Real.log (X : ℕ)) ^ (C0 + 4) := by
    intro w hw
    have hw1 : 1 ≤ w := by have := (mem_Icc.mp hw).1; omega
    rw [sum_comm]
    refine (pair_sum_le A Q w c hc0).trans ?_
    have hn : ∀ n ∈ (Icc 1 X).filter (fun n => w ∣ n),
        ∑ x ∈ n.divisorsAntidiagonal, c x.1 x.2 = 2 * ((T (C0 + 4) n : ℝ) / n) := by
      intro n hn
      have hn1 : 1 ≤ n := (mem_Icc.mp (mem_filter.mp hn).1).1
      rw [T_add_apply, Nat.cast_sum, sum_div, mul_sum]
      refine sum_congr rfl fun x hx => ?_
      have hx' := Nat.mem_divisorsAntidiagonal.mp hx
      have h1 : (x.1 : ℝ) ≠ 0 := by
        have : x.1 ≠ 0 := by rintro h; rw [h, zero_mul] at hx'; exact hx'.2 hx'.1.symm
        exact_mod_cast this
      have h2 : (x.2 : ℝ) ≠ 0 := by
        have : x.2 ≠ 0 := by rintro h; rw [h, mul_zero] at hx'; exact hx'.2 hx'.1.symm
        exact_mod_cast this
      simp only [c]
      rw [← hx'.1]
      push_cast
      field_simp
    rw [sum_congr rfl hn, ← mul_sum]
    have := sum_dvd_T_div_le (C0 + 4) X w hw1
    calc 2 * ∑ n ∈ (Icc 1 X).filter (fun n => w ∣ n), (T (C0 + 4) n : ℝ) / n
        ≤ 2 * ((T (C0 + 4) w : ℝ) / w * (1 + Real.log X) ^ (C0 + 4)) := by linarith
      _ = _ := by ring
  calc _ ≤ ∑ q ∈ Icc 1 Q, ∑ u ∈ (Icc 1 A).filter (fun u => Nat.Coprime u q),
        ∑ w ∈ Icc 2 X, (if w ∣ u * q then c u q else 0) * R S f w :=
        sum_le_sum fun q hq => sum_le_sum fun u hu => hterm q hq u hu
    _ ≤ ∑ q ∈ Icc 1 Q, ∑ u ∈ Icc 1 A,
        ∑ w ∈ Icc 2 X, (if w ∣ u * q then c u q else 0) * R S f w := by
        refine sum_le_sum fun q _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun u _ _ => sum_nonneg fun w _ => by
            split_ifs
            · exact mul_nonneg (hc0 _ _) (R_nonneg S f w)
            · simp
    _ = ∑ w ∈ Icc 2 X, (∑ q ∈ Icc 1 Q, ∑ u ∈ Icc 1 A, (if w ∣ u * q then c u q else 0)) *
        R S f w := by
        simp_rw [sum_mul]
        conv_rhs => rw [sum_comm]
        refine sum_congr rfl fun q _ => ?_
        exact sum_comm
    _ ≤ _ := by
        refine sum_le_sum fun w hw => ?_
        exact mul_le_mul_of_nonneg_right (hW w hw) (R_nonneg S f w)

end DigitSums.H1.P1B1.TermFullTypeISum

#print axioms DigitSums.H1.P1B1.TermFullTypeISum.sum_dvd_T_div_le
#print axioms DigitSums.H1.P1B1.TermFullTypeISum.pair_sum_le
#print axioms DigitSums.H1.P1B1.TermFullTypeISum.typeI_sum_denominators
