import DigitSums.H4P.SpecD5.Joint

/-!
# `lem:onestep`(2) for `chat` (LMS-PLAN node N3.3), on the tree's own `HypH`

From `HypH b γ p ω` (`Joint.lean`): (i) `∑_{h<b^L} ‖ĉ_L(h/b^L)‖^p ≤ C_H b^{ωL}` and
(ii) `∫_0^1 ‖ĉ_k‖^p ≤ C_H b^{(ω-1)k}`. Proof ported from Q12700
(`GateD8_P4_LMS_TruncWindow.lean`, `lem_onestep_part2_*`), there stated for standalone copies of the
definitions; here against `H4P.SpecD5.{chat,Fk,HypH}`. No gaps, no literature input.
-/

open Finset Filter MeasureTheory

namespace H4P.SpecD5.LMS

open H4P.SpecHL H4P.SpecD5

private lemma intervalIntegrable_sum_fn {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume 0 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma integral_sum_interval {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    ∫ x in (0 : ℝ)..1, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in (0 : ℝ)..1, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hfa : IntervalIntegrable (f a) volume 0 1 := hf a (Finset.mem_insert_self a s)
    have hfs : IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume 0 1 :=
      intervalIntegrable_sum_fn s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [intervalIntegral.integral_add hfa hfs, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-! ### Part 2: `lem:onestep`(2) (`LMS-PLAN.md` N3.3) -/

/-- **PROVED (`lem:onestep`(2), discrete):**
    `HypH b γ p ω` directly gives `∑_{h < b^L} ‖chat b γ L (h / b^L)‖^p ≤ C_H * b^{ω L}`
    for every `L ≥ 1` (by taking `y = 0` in `Fk`). -/
theorem onestep_discrete (b : ℕ) (γ p ω : ℝ) (hH : HypH b γ p ω) :
    ∃ CH : ℝ, ∀ L : ℕ, 1 ≤ L →
      ∑ h ∈ range (b ^ L), ‖chat b γ L ((h : ℝ) / (b : ℝ) ^ L)‖ ^ p ≤ CH * (b : ℝ) ^ (ω * L) := by
  obtain ⟨CH, hCH⟩ := hH
  refine ⟨CH, fun L hL => ?_⟩
  have h0 := hCH L hL 0
  unfold Fk at h0
  simpa using h0

/-- **PROVED (`lem:onestep`(2), continuous integral):**
    For `b ≥ 2`, `p ≥ 1`, `HypH b γ p ω` implies
    `∫_0^1 ‖chat b γ k x‖^p dx ≤ C_H * b^{(ω - 1) k}` for every `k ≥ 1`. -/
theorem onestep_integral (b : ℕ) (γ p ω : ℝ) (hb : 2 ≤ b) (hp : 1 ≤ p)
    (hH : HypH b γ p ω) :
    ∃ CH : ℝ, ∀ k : ℕ, 1 ≤ k →
      ∫ x in (0 : ℝ)..1, ‖chat b γ k x‖ ^ p ≤ CH * (b : ℝ) ^ ((ω - 1) * k) := by
  obtain ⟨CH, hCH⟩ := hH
  refine ⟨CH, fun k hk => ?_⟩
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  set Q : ℕ := b ^ k
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (Nat.pow_pos (by omega : 0 < b) (n := k))
  have hQcast : (Q : ℝ) = (b : ℝ) ^ k := by push_cast [Q]; rfl
  have hcont_chat0 : Continuous (chat b γ k) := by unfold chat phiB e; fun_prop
  have hcont_chat : Continuous (fun x : ℝ => ‖chat b γ k x‖ ^ p) :=
    (continuous_norm.comp hcont_chat0).rpow_const (fun _ => Or.inr (by linarith))
  have hsplit : ∫ x in (0 : ℝ)..1, ‖chat b γ k x‖ ^ p =
      (1 / (Q : ℝ)) * ∫ y in (0 : ℝ)..1, Fk b γ p k y := by
    have hsum_int : ∫ x in (0 : ℝ)..1, ‖chat b γ k x‖ ^ p =
        ∑ r ∈ range Q, ∫ x in ((r : ℝ) / (Q : ℝ))..(((r + 1 : ℕ) : ℝ) / (Q : ℝ)),
          ‖chat b γ k x‖ ^ p := by
      have hpart := intervalIntegral.sum_integral_adjacent_intervals
        (a := fun r : ℕ => (r : ℝ) / (Q : ℝ))
        (n := Q) (f := fun x => ‖chat b γ k x‖ ^ p) (μ := volume)
        (fun r _ => hcont_chat.intervalIntegrable _ _)
      simp only [Nat.cast_zero, zero_div, div_self hQpos.ne'] at hpart
      exact hpart.symm
    rw [hsum_int]
    have hchg : ∀ r ∈ range Q,
        ∫ x in ((r : ℝ) / (Q : ℝ))..(((r + 1 : ℕ) : ℝ) / (Q : ℝ)), ‖chat b γ k x‖ ^ p =
          (1 / (Q : ℝ)) * ∫ y in (0 : ℝ)..1, ‖chat b γ k ((y + (r : ℝ)) / (b : ℝ) ^ k)‖ ^ p := by
      intro r _
      have hsub := intervalIntegral.integral_comp_mul_add
        (f := fun x => ‖chat b γ k x‖ ^ p) (a := (0 : ℝ)) (b := (1 : ℝ))
        (c := (1 / (Q : ℝ))) (d := (r : ℝ) / (Q : ℝ)) (by positivity : (1 / (Q : ℝ)) ≠ 0)
      have hlo : (1 / (Q : ℝ)) * 0 + (r : ℝ) / (Q : ℝ) = (r : ℝ) / (Q : ℝ) := by ring
      have hhi : (1 / (Q : ℝ)) * 1 + (r : ℝ) / (Q : ℝ) = ((r + 1 : ℕ) : ℝ) / (Q : ℝ) := by
        push_cast; field_simp [hQpos.ne']; ring
      rw [hlo, hhi, smul_eq_mul] at hsub
      have harg : ∀ y : ℝ, (1 / (Q : ℝ)) * y + (r : ℝ) / (Q : ℝ) = (y + (r : ℝ)) / (b : ℝ) ^ k := by
        intro y; rw [← hQcast]; field_simp [hQpos.ne']
      simp_rw [harg] at hsub
      have hinv : (1 / (Q : ℝ))⁻¹ = (Q : ℝ) := by field_simp [hQpos.ne']
      rw [hinv] at hsub
      calc
        ∫ x in ((r : ℝ) / (Q : ℝ))..(((r + 1 : ℕ) : ℝ) / (Q : ℝ)), ‖chat b γ k x‖ ^ p
            = (1 / (Q : ℝ)) * ((Q : ℝ) *
                ∫ x in ((r : ℝ) / (Q : ℝ))..(((r + 1 : ℕ) : ℝ) / (Q : ℝ)), ‖chat b γ k x‖ ^ p) := by
              field_simp [hQpos.ne']
        _ = (1 / (Q : ℝ)) * ∫ y in (0 : ℝ)..1, ‖chat b γ k ((y + (r : ℝ)) / (b : ℝ) ^ k)‖ ^ p := by
              rw [hsub]
    rw [Finset.sum_congr rfl hchg, ← Finset.mul_sum]
    congr 1
    unfold Fk
    exact (integral_sum_interval (range (b ^ k))
      (fun r y => ‖chat b γ k ((y + (r : ℝ)) / (b : ℝ) ^ k)‖ ^ p)
      (fun r _ => (hcont_chat.comp ((continuous_id.add continuous_const).div_const _)).intervalIntegrable 0 1)).symm
  rw [hsplit]
  have hintF : IntervalIntegrable (Fk b γ p k) volume 0 1 :=
    intervalIntegrable_sum_fn (range (b ^ k))
      (fun r y => ‖chat b γ k ((y + (r : ℝ)) / (b : ℝ) ^ k)‖ ^ p)
      (fun r _ => (hcont_chat.comp ((continuous_id.add continuous_const).div_const _)).intervalIntegrable 0 1)
  have hmono : ∫ y in (0 : ℝ)..1, Fk b γ p k y ≤ ∫ _y in (0 : ℝ)..1, CH * (b : ℝ) ^ (ω * k) :=
    intervalIntegral.integral_mono_on (by norm_num) hintF intervalIntegrable_const
      (fun y _ => hCH k hk y)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hmono
  calc
    (1 / (Q : ℝ)) * ∫ y in (0 : ℝ)..1, Fk b γ p k y
        ≤ (1 / (Q : ℝ)) * (CH * (b : ℝ) ^ (ω * k)) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = CH * ((b : ℝ) ^ (ω * k) / (b : ℝ) ^ (k : ℝ)) := by
          rw [hQcast, Real.rpow_natCast]; ring
    _ = CH * (b : ℝ) ^ ((ω - 1) * k) := by
          rw [← Real.rpow_sub hbpos]; congr 2; ring

end H4P.SpecD5.LMS

#print axioms H4P.SpecD5.LMS.onestep_discrete
#print axioms H4P.SpecD5.LMS.onestep_integral
