import DigitSums.H1.D1220.B3PCFL14
import DigitSums.H1.D1220.B3Terminal

/-!
# D1220 / (b3): Q13198, fibre bound `ρ(w) ≤ (Σ_{g ∣ b^l} τ_{C0}(g)) τ_{C0+2}(w)`
-/

namespace D1220.B3

open SpecB1B5 D1220.B3Div
open scoped BigOperators Classical
open Finset

theorem rho_bound (b l C0 w : ℕ) (hb : 0 < b) (hw : 0 < w) (T : Finset (ℕ × ℕ × ℕ))
    (hT : ∀ t ∈ T, 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 ∧ sPart b t.1 ∣ b ^ l) :
    ∑ t ∈ T.filter (fun t => t.2.2 * (t.1 / sPart b t.1) * t.2.1 = w), (tauK C0 t.1 : ℝ) ≤
      (∑ g ∈ (b ^ l).divisors, (tauK C0 g : ℝ)) * (tauK (C0 + 2) w : ℝ) := by
  set F := T.filter (fun t => t.2.2 * (t.1 / sPart b t.1) * t.2.1 = w) with hF
  have hgu : ∀ t ∈ F, sPart b t.1 ∣ t.1 := fun t _ => Nat.gcd_dvd_left _ _
  have hu'pos : ∀ t ∈ F, 1 ≤ t.1 / sPart b t.1 := by
    intro t ht
    have h1 := (hT t (mem_filter.1 ht).1)
    have hd := hgu t ht
    exact (Nat.div_pos (Nat.le_of_dvd (by omega) hd) (Nat.pos_of_dvd_of_pos hd (by omega)))
  let ψ : ℕ × ℕ × ℕ → ℕ × Σ _ : ℕ, ℕ := fun t => (sPart b t.1, ⟨t.1 / sPart b t.1, t.2.1⟩)
  have hb0 : b ^ l ≠ 0 := (pow_pos hb l).ne'
  have hinj : Set.InjOn ψ (F : Set (ℕ × ℕ × ℕ)) := by
    intro t ht t' ht' h
    simp only [ψ, Prod.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq] at h
    obtain ⟨hg, hu', hq⟩ := h
    have ht1 := hgu t ht
    have ht1' := hgu t' ht'
    have hu : t.1 = t'.1 := by
      calc t.1 = sPart b t.1 * (t.1 / sPart b t.1) := (Nat.mul_div_cancel' ht1).symm
        _ = sPart b t'.1 * (t'.1 / sPart b t'.1) := by rw [hu', hg]
        _ = t'.1 := Nat.mul_div_cancel' ht1'
    have hw1 := (mem_filter.1 ht).2
    have hw2 := (mem_filter.1 ht').2
    have hpos := hu'pos t' ht'
    have hq0 : 1 ≤ t'.2.1 := (hT t' (mem_filter.1 ht').1).2.1
    have key := hw1.trans hw2.symm
    rw [hu', hq] at key
    have k1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < t'.2.1) key
    have hh : t.2.2 = t'.2.2 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < t'.1 / sPart b t'.1) k1
    exact Prod.ext hu (Prod.ext hq hh)
  have himg : F.image ψ ⊆ (b ^ l).divisors ×ˢ (w.divisors.sigma fun u => (w / u).divisors) := by
    intro x hx
    rw [mem_image] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    have h1 := hT t (mem_filter.1 ht).1
    have hw1 := (mem_filter.1 ht).2
    have hpos := hu'pos t ht
    obtain ⟨u', hu'def⟩ : ∃ u', u' = t.1 / sPart b t.1 := ⟨_, rfl⟩
    rw [← hu'def] at hw1 hpos
    have hdv : u' ∣ w := ⟨t.2.2 * t.2.1, by rw [← hw1]; ring⟩
    have hwq : w / u' = t.2.2 * t.2.1 := by
      rw [← hw1, show t.2.2 * u' * t.2.1 = u' * (t.2.2 * t.2.1) by ring]
      exact Nat.mul_div_cancel_left _ (by omega)
    have hq1 := h1.2.1
    have hh1 := h1.2.2.1
    show (sPart b t.1, (⟨t.1 / sPart b t.1, t.2.1⟩ : Σ _ : ℕ, ℕ)) ∈ _
    rw [← hu'def, mem_product, Nat.mem_divisors, mem_sigma, Nat.mem_divisors, Nat.mem_divisors, hwq]
    refine ⟨⟨h1.2.2.2, hb0⟩, ⟨hdv, hw.ne'⟩, ⟨t.2.2, by ring⟩, by positivity⟩
  let f : (ℕ × Σ _ : ℕ, ℕ) → ℝ := fun x => (tauK C0 x.1 : ℝ) * (tauK C0 x.2.1 : ℝ)
  have h1 : ∑ t ∈ F, (tauK C0 t.1 : ℝ) ≤ ∑ t ∈ F, f (ψ t) := by
    refine sum_le_sum fun t ht => ?_
    have e : t.1 = sPart b t.1 * (t.1 / sPart b t.1) := (Nat.mul_div_cancel' (hgu t ht)).symm
    calc (tauK C0 t.1 : ℝ) = (tauK C0 (sPart b t.1 * (t.1 / sPart b t.1)) : ℝ) := by rw [← e]
      _ ≤ _ := tauK_mul_le_real _ _ _
  have h2 : ∑ t ∈ F, f (ψ t) = ∑ x ∈ F.image ψ, f x := (sum_image hinj).symm
  have h3 : ∑ x ∈ F.image ψ, f x ≤
      ∑ x ∈ (b ^ l).divisors ×ˢ (w.divisors.sigma fun u => (w / u).divisors), f x :=
    sum_le_sum_of_subset_of_nonneg himg fun x _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h4 : ∑ x ∈ (b ^ l).divisors ×ˢ (w.divisors.sigma fun u => (w / u).divisors), f x =
      (∑ g ∈ (b ^ l).divisors, (tauK C0 g : ℝ)) * (tauK (C0 + 2) w : ℝ) := by
    have hs : ∑ y ∈ w.divisors.sigma (fun u => (w / u).divisors), (tauK C0 y.1 : ℝ) =
        (tauK (C0 + 2) w : ℝ) := by
      rw [sum_sigma]
      have := tauK_conv C0 w hw.ne'
      rw [← this]
      push_cast
      refine sum_congr rfl fun u _ => ?_
      rw [sum_const, tauK_two_eq_card]
      simp [mul_comm]
    rw [sum_product, sum_mul]
    refine sum_congr rfl fun g _ => ?_
    simp only [f]
    rw [← mul_sum, hs]
  linarith [h1, h2, h3, h4]

end D1220.B3
