import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.RecurrenceLinear

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

/-- `min(1, (J‖x‖)^{-1})` with `1/0 = ∞`. -/
def sawMin (J x : ℝ) : ℝ := if Spec.dnint x = 0 then 1 else min 1 (1 / (J * Spec.dnint x))

namespace DiophantineMeanAux

lemma sawMin_le_one (J x : ℝ) : sawMin J x ≤ 1 := by
  unfold sawMin; split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma sawMin_le_split (J E x : ℝ) (hJ : 0 < J) (hE : 0 < E) :
    sawMin J x ≤ (if Spec.dnint x ≤ E then 1 else 0) + 1 / (J * E) := by
  have hpos : 0 ≤ 1 / (J * E) := by positivity
  split_ifs with h
  · linarith [sawMin_le_one J x]
  · push Not at h
    have hd : 0 < Spec.dnint x := lt_trans hE h
    unfold sawMin
    rw [if_neg hd.ne', zero_add]
    refine (min_le_right _ _).trans ?_
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left h.le hJ.le

lemma sum_le_split (J E ξ : ℝ) (M : ℕ) (hJ : 0 < J) (hE : 0 < E) :
    (∑ j ∈ Finset.Icc 1 M, sawMin J ((j : ℝ) * ξ)) ≤
      (((Finset.Icc 1 M).filter (fun j : ℕ => Spec.dnint ((j : ℝ) * ξ) ≤ E)).card : ℝ)
        + M * (1 / (J * E)) := by
  calc (∑ j ∈ Finset.Icc 1 M, sawMin J ((j : ℝ) * ξ))
      ≤ ∑ j ∈ Finset.Icc 1 M,
          ((if Spec.dnint ((j : ℝ) * ξ) ≤ E then (1:ℝ) else 0) + 1 / (J * E)) :=
        Finset.sum_le_sum (fun j _ => sawMin_le_split J E _ hJ hE)
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, Finset.sum_const, Nat.card_Icc]
        simp

end DiophantineMeanAux

open DiophantineMeanAux in
theorem diophantine_mean (σ η : ℝ) (hσ : 0 < σ) (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ (N ξ J Y : ℝ), 2 ≤ N → Spec.heightAtLeast N ξ (N ^ σ) →
      N ^ η ≤ J → N ^ η ≤ Y → N ≤ J * Y →
      (∑ j ∈ Finset.Icc 1 ⌊Y⌋₊, sawMin J ((j : ℝ) * ξ)) ≤ C * N ^ (-c) * Y := by
  obtain ⟨C0, C', hC0, hC', hrec⟩ := rec_linear
  set A := 2 + C0 + 2 * C' with hA
  set ρ := min σ η / 14 with hρ
  have hρpos : 0 < ρ := by positivity
  refine ⟨ρ, hρpos, 2 * A, ?_⟩
  intro N ξ J Y hN hH hJ hY hJY
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  set a := N ^ ρ with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hN0 ρ
  have hneg : N ^ (-ρ) = a⁻¹ := Real.rpow_neg hN0.le ρ
  rw [hneg]
  have hYpos : 0 < Y := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 η) hY
  have hJpos : 0 < J := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 η) hJ
  have hFl : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le hYpos.le
  have ha14 : a ^ (14:ℕ) = N ^ (ρ * 14) := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  have hσ14 : a ^ (14:ℕ) ≤ N ^ σ := by
    rw [ha14]; apply Real.rpow_le_rpow_of_exponent_le hN1
    rw [hρ]; have := min_le_left σ η; linarith
  have hη14 : a ^ (14:ℕ) ≤ N ^ η := by
    rw [ha14]; apply Real.rpow_le_rpow_of_exponent_le hN1
    rw [hρ]; have := min_le_right σ η; linarith
  rcases lt_or_ge a A with hsmall | hbig
  · -- small N: trivial bound
    have hsum : (∑ j ∈ Finset.Icc 1 ⌊Y⌋₊, sawMin J ((j : ℝ) * ξ)) ≤ Y := by
      calc (∑ j ∈ Finset.Icc 1 ⌊Y⌋₊, sawMin J ((j : ℝ) * ξ))
          ≤ ∑ j ∈ Finset.Icc 1 ⌊Y⌋₊, (1:ℝ) :=
            Finset.sum_le_sum (fun j _ => sawMin_le_one J _)
        _ = (⌊Y⌋₊ : ℝ) := by simp
        _ ≤ Y := hFl
    have h1 : 1 ≤ 2 * A * a⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ ha0]; linarith
    nlinarith
  · -- large N
    have ha2 : 2 ≤ a := by linarith
    have ha1 : 1 ≤ a := by linarith
    set E := a / J with hEdef
    have hE0 : 0 < E := by positivity
    have hJE : 1 / (J * E) = a⁻¹ := by
      rw [hEdef]; field_simp
    set H := (Finset.Icc 1 ⌊Y⌋₊).filter (fun j : ℕ => Spec.dnint ((j : ℝ) * ξ) ≤ E) with hHdef
    have hsplit := sum_le_split J E ξ ⌊Y⌋₊ hJpos hE0
    rw [hJE] at hsplit
    have hp7 : a ^ 7 ≤ a ^ 14 := pow_le_pow_right₀ ha1 (by norm_num)
    have hp13 : a ^ 7 ≤ a ^ 13 := pow_le_pow_right₀ ha1 (by norm_num)
    have hp4 : a ^ 4 ≤ a ^ 14 := pow_le_pow_right₀ ha1 (by norm_num)
    have hC0a6 : C0 * a ^ 6 ≤ a ^ 7 := by
      have : a ^ 7 = a * a ^ 6 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    -- the hit count is small
    have hHcard : (H.card : ℝ) < Y / a := by
      by_contra hcon
      push Not at hcon
      set S : Finset ℤ := H.map Nat.castEmbedding with hS
      have hScard : (S.card : ℝ) = H.card := by rw [hS, Finset.card_map]
      have hX : C0 * a ^ 6 ≤ Y := by linarith
      have hEinv : C0 * a ^ 6 ≤ E⁻¹ := by
        have : E⁻¹ = J / a := by rw [hEdef, inv_div]
        rw [this, le_div_iff₀ ha0]
        have : a ^ 13 * a = a ^ 14 := by ring
        nlinarith
      have hmem : ∀ x ∈ S, (0:ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ 0 + Y ∧
          Spec.dnint (ξ * x + 0) ≤ E := by
        intro x hx
        rw [hS, Finset.mem_map] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        rw [hHdef, Finset.mem_filter, Finset.mem_Icc] at hj
        have hjc : ((Nat.castEmbedding j : ℤ) : ℝ) = (j : ℝ) := by simp
        rw [hjc]
        refine ⟨by positivity, ?_, ?_⟩
        · have : (j : ℝ) ≤ ⌊Y⌋₊ := by exact_mod_cast hj.1.2
          linarith
        · rw [add_zero, mul_comm]; exact hj.2
      obtain ⟨k, hk1, hkC, hkd⟩ := hrec Y E a ξ 0 0 ha2 hE0 hX hEinv S hmem
        (by rw [hScard]; exact hcon)
      have hht := hH k hk1
      have hNd : N * Spec.dnint (k * ξ) ≤ C' * a ^ 3 := by
        have h1 : N * Spec.dnint (k * ξ) ≤ N * (C' * a ^ 2 * E / Y) :=
          mul_le_mul_of_nonneg_left hkd hN0.le
        have h2 : N * (C' * a ^ 2 * E / Y) = C' * a ^ 3 * (N / (J * Y)) := by
          rw [hEdef]; field_simp
        have h3 : N / (J * Y) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact hJY
        have h4 : C' * a ^ 3 * (N / (J * Y)) ≤ C' * a ^ 3 * 1 :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        linarith
      have hka : C' * a ≤ C' * a ^ 3 := by
        apply mul_le_mul_of_nonneg_left _ hC'.le
        calc a = a ^ 1 := (pow_one a).symm
          _ ≤ a ^ 3 := pow_le_pow_right₀ ha1 (by norm_num)
      have hfin : 2 * C' * a ^ 3 < a ^ 4 := by
        have : a ^ 4 = a * a ^ 3 := by ring
        rw [this]
        have h2C : 2 * C' < a := by linarith
        nlinarith [pow_pos ha0 3]
      linarith
    have : (H.card : ℝ) + ⌊Y⌋₊ * a⁻¹ ≤ 2 * A * a⁻¹ * Y := by
      have h1 : (⌊Y⌋₊ : ℝ) * a⁻¹ ≤ Y * a⁻¹ :=
        mul_le_mul_of_nonneg_right hFl (inv_nonneg.mpr ha0.le)
      have h2 : Y / a = a⁻¹ * Y := by rw [div_eq_mul_inv, mul_comm]
      have h3 : 2 * a⁻¹ * Y ≤ 2 * A * a⁻¹ * Y := by
        have : 0 ≤ a⁻¹ * Y := by positivity
        nlinarith
      linarith
    linarith

end DigitSums.H1
