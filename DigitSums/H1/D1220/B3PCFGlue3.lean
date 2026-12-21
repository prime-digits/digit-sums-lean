import DigitSums.H1.D1220.B3PCFGlue2

/-!
# D1220 / (b3): PCF-2 glue, part 3: `fac_exact`

Every factor of `eval_struct2` (digit / bounded-slope saw / step) is, on the cell `m % b^l = rz`, an exact
trigonometric sum `evalT Θ m` with `ℓ¹` mass `≤ r0 (3 + 2 log (r0 b^(j-l)))` and frequencies `c/(r0 b^j)`,
`c < r0 b^(j-l)`.
-/

namespace D1220.B3

open SpecB1B5
open scoped BigOperators Classical
open Finset

theorem dftList_pack (b l r0 rz j D t : ℕ) (hb : 0 < b) (hr : 1 ≤ r0) (hlj : l ≤ j) (Γ : ℕ → ℂ)
    (ht : (t : ℝ) * (((b ^ l : ℕ) : ℝ) * D) = (r0 : ℝ) * (b : ℝ) ^ j)
    (hDt : D * t ≤ r0 * b ^ (j - l)) (hD : 0 < D) :
    ∀ p ∈ dftList (b ^ l) D rz Γ, ∃ c : ℕ, c < r0 * b ^ (j - l) ∧ p.2 = (c : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ j) := by
  intro p hp
  unfold dftList at hp
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hp
  have hh' : h < D := List.mem_range.mp hh
  have htpos : 0 < t := by
    have hpos : (0 : ℝ) < (t : ℝ) * (((b ^ l : ℕ) : ℝ) * D) := by rw [ht]; positivity
    exact Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at hpos)
  refine ⟨h * t, ?_, ?_⟩
  · calc h * t < D * t := Nat.mul_lt_mul_of_pos_right hh' htpos
      _ ≤ _ := hDt
  · simp only
    have htR : (t : ℝ) ≠ 0 := by exact_mod_cast htpos.ne'
    rw [← ht]
    push_cast
    field_simp

theorem fac_exact (b r0 l rz j : ℕ) (hb : 2 ≤ b) (hr : 1 ≤ r0) (hrz : rz < b ^ l) (hlj : l ≤ j)
    (P : Prof2) (hsaw : ∀ w, P = .saw w → |w| ≤ 1) (hdig : ∀ c, P = .digit c → l + 1 ≤ j) :
    ∃ Θ : List (ℂ × ℝ),
      (∀ m : ℕ, m % b ^ l = rz →
        evalT Θ m = facFn2 b r0 P ((m : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ j))) ∧
      massT Θ ≤ r0 * (3 + 2 * Real.log ((r0 * b ^ (j - l) : ℕ) : ℝ)) ∧
      ∀ p ∈ Θ, ∃ c : ℕ, c < r0 * b ^ (j - l) ∧ p.2 = (c : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ j) := by
  have hb0 : 0 < b := by omega
  have hB : 0 < b ^ l := pow_pos hb0 l
  have hE : 0 < b ^ (j - l) := pow_pos hb0 _
  have hbj : (b : ℝ) ^ j = (b : ℝ) ^ l * (b : ℝ) ^ (j - l) := by rw [← pow_add]; congr 1; omega
  have hr0 : (0 : ℝ) < r0 := by exact_mod_cast hr
  have hrE : 0 < r0 * b ^ (j - l) := Nat.mul_pos hr hE
  have hlogE : 0 ≤ Real.log ((r0 * b ^ (j - l) : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hrE)
  have hr1 : (1 : ℝ) ≤ r0 := by exact_mod_cast hr
  cases P with
  | stp v =>
    refine ⟨dftList (b ^ l) (r0 * b ^ (j - l)) rz (stpSeq (b ^ (j - l)) r0 v), ?_, ?_, ?_⟩
    · intro m hm
      rw [evalT_dftList (b ^ l) _ rz hB hrE _ (stpSeq_periodic _ r0 v) m hm,
        stp_cell b r0 l j m v hb0 hr hlj]
    · rw [massT_dftList]
      refine (stpSeq_mass _ r0 v hE hr).trans ?_
      nlinarith
    · refine dftList_pack b l r0 rz j _ 1 hb0 hr hlj _ ?_ (le_of_eq (by ring)) hrE
      push_cast; rw [hbj]; try ring
  | saw w =>
    have hw := hsaw w rfl
    set c0 : ℂ := ep (w * rz / (((b ^ l : ℕ) : ℝ) * ((b ^ (j - l) : ℕ) : ℝ))) with hc0
    set Γ : ℕ → ℂ := fun k => c0 * sawSeq (b ^ (j - l)) w k with hΓ
    refine ⟨dftList (b ^ l) (b ^ (j - l)) rz Γ, ?_, ?_, ?_⟩
    · intro m hm
      rw [evalT_dftList (b ^ l) _ rz hB hE _ (fun k => by simp only [hΓ, sawSeq_periodic]) m hm,
        saw_cell b r0 l rz j m w hb0 hr hlj hm]
    · rw [massT_dftList]
      have h1 : ∑ h ∈ range (b ^ (j - l)), ‖dftCoef (b ^ (j - l)) Γ h‖ =
          ∑ h ∈ range (b ^ (j - l)), ‖dftCoef (b ^ (j - l)) (sawSeq (b ^ (j - l)) w) h‖ := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [hΓ, dftCoef_const_mul, norm_mul, hc0, norm_ep, one_mul]
      rw [h1]
      have h2 := saw_mass (b ^ (j - l)) hE w hw
      unfold sawSeq
      refine h2.trans ?_
      have hlog : Real.log ((b ^ (j - l) : ℕ) : ℝ) ≤ Real.log ((r0 * b ^ (j - l) : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast hE) (by exact_mod_cast Nat.le_mul_of_pos_left _ hr)
      have hl0 : 0 ≤ Real.log ((b ^ (j - l) : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hE)
      nlinarith
    · refine dftList_pack b l r0 rz j _ r0 hb0 hr hlj _ ?_ (le_of_eq (by ring)) hE
      push_cast; rw [hbj]; try ring
  | digit c =>
    have hj := hdig c rfl
    obtain ⟨e, rfl⟩ : ∃ e, j = l + e + 1 := ⟨j - l - 1, by omega⟩
    have hjl : l + e + 1 - l = e + 1 := by omega
    have hD : 0 < b ^ (e + 1) := pow_pos hb0 _
    have hmass : ∑ h ∈ range (b ^ (e + 1)), ‖dftCoef (b ^ (e + 1)) (digSeq b e c) h‖ ≤
        2 + Real.log ((b ^ (e + 1) : ℕ) : ℝ) := by
      by_cases hc : c < b
      · have h := digit_mass b e 1 c hb0 one_pos hc
        simp only [one_mul, Nat.cast_one] at h
        exact h
      · have hz : digSeq b e c = fun _ => 0 := by
          funext k
          unfold digSeq
          rw [if_neg]
          have := Nat.mod_lt (k / b ^ e) hb0
          omega
        rw [hz]
        simp only [dftCoef_zero, norm_zero, Finset.sum_const_zero]
        have : 0 ≤ Real.log ((b ^ (e + 1) : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hD)
        linarith
    have hE' : b ^ (l + e + 1 - l) = b ^ (e + 1) := by rw [hjl]
    refine ⟨dftList (b ^ l) (b ^ (e + 1)) rz (digSeq b e c), ?_, ?_, ?_⟩
    · intro m hm
      rw [evalT_dftList (b ^ l) _ rz hB hD _ (digSeq_periodic b e c hb0) m hm,
        dig_cell b r0 l e c m hb0 hr]
    · rw [massT_dftList]
      rw [hE']
      refine hmass.trans ?_
      have hlog : Real.log ((b ^ (e + 1) : ℕ) : ℝ) ≤ Real.log ((r0 * b ^ (e + 1) : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast hD) (by exact_mod_cast Nat.le_mul_of_pos_left _ hr)
      have hl0 : 0 ≤ Real.log ((b ^ (e + 1) : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hD)
      nlinarith
    · refine dftList_pack b l r0 rz (l + e + 1) _ r0 hb0 hr hlj _ ?_
        (by rw [hE']; exact le_of_eq (mul_comm _ _)) hD
      push_cast; rw [show l + e + 1 = l + (e + 1) by ring, pow_add]; ring

end D1220.B3
