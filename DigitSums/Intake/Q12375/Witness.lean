import DigitSums.Intake.Q12375.StructDecomp

/-!
# Q13089: non-vacuity witness for the repaired `cubic_prime_factor_peel_from_bias`
(`Intake.Q12375.StructDecomp`, Section 32), at p = 2, r_next = 2, r = 4, n = 3,
Q(m) = 2 d_0 d_1 d_2 (R10959's vacuity witness).

* `Qw_phase_not_in_old_form_free`: with the GENUINE integer quadratic space and Q_next = 0, e(Q/4)
  is NOT in `peeledPhaseDict` (so a degenerate Q_next = 0 cannot satisfy the repaired conclusion).
* `Qw_phase_in_old_dict`: with the OLD space `quadPolySpace 2 3`, Q_next = 0 already works
  (that is the vacuity of the old statement).
* `Qw_phase_in_new_dict`: with Q_next = d_0 d_1 d_2 (nonzero, `Qnext_ne_zero`) and L = 0 it is in the dict.
* `witness_applies`: the repaired theorem applies to Qw (hypotheses discharged).
-/

open Intake.Q12375.EndBlock Intake.Q12375.StructDecomp Finset

namespace Intake.Q12375.Witness

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

def a3 : ℕ → ℕ → ℕ → ℤ := fun s t u => if s = 0 ∧ t = 1 ∧ u = 2 then 2 else 0

def Qw : ℕ → ℤ := cubicDigitPolyB 2 3 0 (fun _ => 0) (fun _ _ => 0) a3

def Qn : ℕ → ℤ := fun m => (dig 2 0 m : ℤ) * dig 2 1 m * dig 2 2 m

lemma Qw_eq (m : ℕ) : Qw m = 2 * Qn m := by
  simp [Qw, Qn, cubicDigitPolyB, a3, Finset.sum_range_succ]
  ring

lemma Qw_mem : Qw ∈ cubicPolySpace 2 3 :=
  cubicDigitPolyB_mem_cubicPolySpace 2 3 0 (fun _ => 0) (fun _ _ => 0) a3

lemma Qnext_ne_zero : Qn ≠ fun _ => 0 := by
  intro h
  have := congrFun h 7
  simp [Qn, dig] at this

lemma ee_eq_imp (x y : ℤ) (h : ee ((x : ℝ) / 4) = ee ((y : ℝ) / 4)) : (4 : ℤ) ∣ x - y := by
  have h1 : ee (((x - y : ℤ) : ℝ) / 4) = 1 := by
    have e1 : ((x - y : ℤ) : ℝ) / 4 = (x : ℝ) / 4 + (-((y : ℝ) / 4)) := by push_cast; ring
    rw [e1, ee_add, h, ← ee_add]
    simp [ee_zero]
  unfold ee at h1
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hk' : (((x - y : ℤ) : ℂ)) = 4 * k := by
    apply mul_right_cancel₀ hpi
    push_cast at hk ⊢
    linear_combination 4 * hk
  have : (x - y : ℤ) = 4 * k := by exact_mod_cast hk'
  exact ⟨k, this⟩

/-- Genuine integer quadratics cannot reproduce `2 d_0 d_1 d_2` modulo 4 on `{0,1}^3`. -/
lemma Qw_not_quad_mod4 (a0 : ℤ) (a1 : ℕ → ℤ) (a2 : ℕ → ℕ → ℤ)
    (h : ∀ m < 8, (4 : ℤ) ∣ Qw m - quadIntPolyB 2 3 a0 a1 a2 m) : False := by
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num)
  have h4 := h 4 (by norm_num)
  have h5 := h 5 (by norm_num)
  have h6 := h 6 (by norm_num)
  have h7 := h 7 (by norm_num)
  simp [Qw_eq, Qn, quadIntPolyB, dig, Finset.sum_range_succ] at h0 h1 h2 h3 h4 h5 h6 h7
  omega

/-- Old form: `Q_next = 0` with the mod-`p`-only space already contains `e(Q/4)` (vacuity). -/
lemma Qw_phase_in_old_dict :
    (fun m => ee ((Qw m : ℝ) / (4 : ℕ))) ∈
      peeledPhaseDict 2 4 2 3 (quadPolySpace 2 3) (fun _ => 0) := by
  refine ⟨Qw, ?_, fun m _ => ?_⟩
  · refine ⟨fun _ => 0, ⟨0, fun _ => 0, fun _ _ => 0, fun x => by simp⟩, fun m _ => ?_⟩
    rw [Qw_eq]; push_cast
    simp
    left; decide
  · simp [ee_zero]

/-- Repaired form: `Q_next = 0` with genuine integer quadratics does NOT contain `e(Q/4)`. -/
lemma Qw_phase_not_in_old_form_free :
    (fun m => ee ((Qw m : ℝ) / (4 : ℕ))) ∉
      peeledPhaseDict 2 4 2 3 (quadDigitPolySpace 2 3) (fun _ => 0) := by
  rintro ⟨L, ⟨a0, a1, a2, hL⟩, hF⟩
  refine Qw_not_quad_mod4 a0 a1 a2 fun m hm => ?_
  have := hF m (by norm_num; omega)
  simp only [ee_zero, Int.cast_zero, zero_div, Nat.cast_ofNat, one_mul] at this
  rw [hL m] at this
  exact ee_eq_imp _ _ (by simpa using this)

/-- Repaired form: with `Q_next = d_0 d_1 d_2 ≠ 0` and `L = 0` the phase IS in the dictionary. -/
lemma Qw_phase_in_new_dict :
    (fun m => ee ((Qw m : ℝ) / (4 : ℕ))) ∈
      peeledPhaseDict 2 4 2 3 (quadDigitPolySpace 2 3) Qn := by
  refine ⟨fun _ => 0, ⟨0, fun _ => 0, fun _ _ => 0, fun m => by simp [quadIntPolyB]⟩, fun m _ => ?_⟩
  simp only [Int.cast_zero, zero_div, ee_zero, mul_one]
  congr 1
  rw [Qw_eq]; push_cast; ring

/-- The repaired theorem applies to `Qw` (r = 4): hypotheses discharged, conclusion obtained. -/
theorem witness_applies :
    ∃ (R : ℕ) (Q_next : ℕ → ℤ), ((2 : ℕ) : ℝ) ^ R < ((3 : ℕ) : ℝ) ^ ((1 : ℝ) * (1 : ℕ)) ∧
      minL1MassB 2 3 (peeledPhaseDict 2 (2 * 2) 2 3 (quadDigitPolySpace 2 3) Q_next)
        (fun m => ee ((Qw m : ℝ) / ((2 * 2 : ℕ) : ℝ))) ≤ ((2 * 2 : ℕ) : ℝ) ^ R := by
  have hbias : ‖(∑ m ∈ range (2 ^ 3), ee ((Qw m : ℝ) / (2 : ℕ))) / ((2 ^ 3 : ℕ) : ℂ)‖ >
      (3 : ℕ) ^ (-(((1 : ℝ) / 128) * 1 * ((1 : ℕ) : ℝ) / 2)) := by
    have hs : ∀ m ∈ range (2 ^ 3), ee ((Qw m : ℝ) / (2 : ℕ)) = 1 := by
      intro m _
      have : (Qw m : ℝ) / (2 : ℕ) = ((Qn m : ℤ) : ℝ) := by
        rw [Qw_eq]; push_cast; ring
      rw [this, ee_int]
    rw [Finset.sum_congr rfl hs]
    simp
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  exact cubic_prime_factor_peel_from_bias (p := 2) (r_next := 2) (k := 1) (n := 3) (K := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) Qw_mem hbias

#print axioms Qw_phase_not_in_old_form_free
#print axioms Qw_phase_in_old_dict
#print axioms Qw_phase_in_new_dict
#print axioms witness_applies
#print axioms Qnext_ne_zero

end Intake.Q12375.Witness
