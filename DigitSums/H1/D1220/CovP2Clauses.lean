import Mathlib
import DigitSums.H1.D1220.CovP2WF

/-!
# Paper 1 v4.3, `thm:covering` (P2): clauses 2 and 3 from (b1), (b2) (seat D1220)
-/

open Finset
open scoped BigOperators

noncomputable section

namespace DigitSums.H1.CovP2

open DigitSums.H1.Spec

lemma eps'_facts (ε : ℝ) (hε : 0 < ε) :
    0 < min ε (1 / 200) ∧ min ε (1 / 200) < 1 / 100 ∧ min ε (1 / 200) ≤ ε :=
  ⟨lt_min hε (by norm_num), (min_le_right _ _).trans_lt (by norm_num), min_le_left _ _⟩

lemma scale_le {K' K X : ℝ} (h : K' ≤ K) (hX : 0 ≤ X) {y : ℝ} (hy : y ≤ K' * X) :
    y ≤ K * X := hy.trans (mul_le_mul_of_nonneg_right h hX)

/-- **(P2) clause 2 (`1/3 - ε`, coprime moduli) from the frozen (b1), (b2) statements.** -/
theorem p2_third_of_b1b2
    (hB1u : ∀ b r d ε A, SpecB1B5.SpecB1_unfactored b r d ε A)
    (hB2u : ∀ b r d ε A, SpecB1B5.SpecB2_unfactored b r d ε A) :
    Covering.Spec_thm_covering_P2_third := by
  intro b r d hb hr hd ε A hε hε10 hA
  obtain ⟨h1, h2, h3⟩ := eps'_facts ε hε
  obtain ⟨hμ, hli⟩ := hB2u b r d (min ε (1 / 200)) A hb hr hd h1 h2 hA
  obtain ⟨KΛ, hKΛ, hΛb⟩ := third_of_level SpecB1B5.vonMangoldtReal vonMangoldtC
    (fun m _ => vonMangoldtC_eq m) b r d hb ε _ A h3
    (hB1u b r d (min ε (1 / 200)) A hb hr hd h1 h2 hA)
  obtain ⟨Kμ, hKμ, hμb⟩ := third_of_level SpecB1B5.mobiusReal moebiusC
    (fun m _ => moebiusC_eq m) b r d hb ε _ A h3 hμ
  obtain ⟨Kli, hKli, hlib⟩ := third_of_level SpecB1B5.liouvilleReal liouville
    (fun m hm => liouville_eq m hm) b r d hb ε _ A h3 hli
  obtain ⟨KE, hKE, hEb⟩ := ppp_error b hb ε A hε hA
  have hw0 := wlog_nonneg 0
  refine ⟨KΛ + Kμ + Kli + (wlog 0 * KΛ + KE), by positivity, ?_⟩
  intro n hn t Q Qs v hQ hQs L U hL hU f hf a ha
  have hX : 0 ≤ (b : ℝ) ^ n * (n : ℝ) ^ (-A) := by positivity
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · have := hΛb n hn t Q Qs v hQ hQs L U hL hU a ha
    rw [mul_assoc] at this ⊢
    exact scale_le (by linarith [mul_nonneg hw0 hKΛ.le]) hX this
  · have := hμb n hn t Q Qs v hQ hQs L U hL hU a ha
    rw [mul_assoc] at this ⊢
    exact scale_le (by linarith [mul_nonneg hw0 hKΛ.le]) hX this
  · have := hlib n hn t Q Qs v hQ hQs L U hL hU a ha
    rw [mul_assoc] at this ⊢
    exact scale_le (by linarith [mul_nonneg hw0 hKΛ.le]) hX this
  · have := third_primeInd b r n t hb Q Qs v ε hε10 L U hL hU a
      (KΛ * (b : ℝ) ^ n * (n : ℝ) ^ (-A)) (KE * (b : ℝ) ^ n * (n : ℝ) ^ (-A))
      (fun y hy => hΛb n hn t Q Qs v hQ hQs L y hL (lt_of_le_of_lt hy hU) a ha)
      (fun D hD0 hD => hEb n hn U hU D hD0 hD)
    have hre : wlog 0 * (KΛ * (b : ℝ) ^ n * (n : ℝ) ^ (-A)) + KE * (b : ℝ) ^ n * (n : ℝ) ^ (-A)
        = (wlog 0 * KΛ + KE) * ((b : ℝ) ^ n * (n : ℝ) ^ (-A)) := by ring
    rw [hre] at this
    rw [mul_assoc]
    exact scale_le (by linarith) hX this

/-- **(P2) clause 3 (`1/2 - ε`, well-factorable) from the frozen (b1), (b2) statements**
(used at order `C₀ = 1`). -/
theorem p2_wf_of_b1b2
    (hB1w : ∀ b r d C0 ε A, SpecB1B5.SpecB1_wf b r d C0 ε A)
    (hB2w : ∀ b r d C0 ε A, SpecB1B5.SpecB2_wf b r d C0 ε A) :
    Covering.Spec_thm_covering_P2_wf := by
  intro b r d hb hr hd ε A hε hε10 hA
  obtain ⟨h1, h2, h3⟩ := eps'_facts ε hε
  have hε2 : ε ≤ 1 / 2 := by linarith
  obtain ⟨hμ, hli⟩ := hB2w b r d 1 (min ε (1 / 200)) A hb hr hd le_rfl h1 h2 hA
  obtain ⟨KΛ, hKΛ, hΛb⟩ := wf_of_level SpecB1B5.vonMangoldtReal vonMangoldtC
    (fun m _ => vonMangoldtC_eq m) b r d hb ε _ A h3 hε2
    (hB1w b r d 1 (min ε (1 / 200)) A hb hr hd le_rfl h1 h2 hA)
  obtain ⟨Kμ, hKμ, hμb⟩ := wf_of_level SpecB1B5.mobiusReal moebiusC
    (fun m _ => moebiusC_eq m) b r d hb ε _ A h3 hε2 hμ
  obtain ⟨Kli, hKli, hlib⟩ := wf_of_level SpecB1B5.liouvilleReal liouville
    (fun m hm => liouville_eq m hm) b r d hb ε _ A h3 hε2 hli
  obtain ⟨KE, hKE, hEb⟩ := ppp_error b hb ε A hε hA
  have hw0 := wlog_nonneg 0
  refine ⟨KΛ + Kμ + Kli + (wlog 0 * KΛ + KE), by positivity, ?_⟩
  intro n hn t Q Qs v hQ hQs L U a hL hU ha lam hwf f hf
  have hX : 0 ≤ (b : ℝ) ^ n * (n : ℝ) ^ (-A) := by positivity
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · have := hΛb n hn t Q Qs v hQ hQs L U a hL hU ha lam hwf
    rw [mul_assoc] at this ⊢
    exact scale_le (by linarith [mul_nonneg hw0 hKΛ.le]) hX this
  · have := hμb n hn t Q Qs v hQ hQs L U a hL hU ha lam hwf
    rw [mul_assoc] at this ⊢
    exact scale_le (by linarith [mul_nonneg hw0 hKΛ.le]) hX this
  · have := hlib n hn t Q Qs v hQ hQs L U a hL hU ha lam hwf
    rw [mul_assoc] at this ⊢
    exact scale_le (by linarith [mul_nonneg hw0 hKΛ.le]) hX this
  · have := wf_primeInd b r n t hb Q Qs v ε hε2 L U a hL lam hwf
      (KΛ * (b : ℝ) ^ n * (n : ℝ) ^ (-A)) (KE * (b : ℝ) ^ n * (n : ℝ) ^ (-A))
      (fun y hy => hΛb n hn t Q Qs v hQ hQs L y a hL (lt_of_le_of_lt hy hU) ha lam hwf)
      (fun D hD0 hD => hEb n hn U hU D hD0 hD)
    have hre : wlog 0 * (KΛ * (b : ℝ) ^ n * (n : ℝ) ^ (-A)) + KE * (b : ℝ) ^ n * (n : ℝ) ^ (-A)
        = (wlog 0 * KΛ + KE) * ((b : ℝ) ^ n * (n : ℝ) ^ (-A)) := by ring
    rw [hre] at this
    rw [mul_assoc]
    exact scale_le (by linarith) hX this

end DigitSums.H1.CovP2
