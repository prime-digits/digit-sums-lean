import DigitSums.H1.JointRecurrence
import DigitSums.H1.App1219.HighFullRepaired

/-!
# Q11751 `Lem_JointRecurrence_DuetA` discharged by Duet A's `joint_recurrence`

Q11751's `HighFullRepaired.lean` takes `fd-lem:joint` as the hypothesis `Lem_JointRecurrence_DuetA`,
restated in its own namespace (`dy` as a `Set`, its own `dnint`). Duet A proved the same statement
(`DigitSums.H1.joint_recurrence`, no inputs). This file checks the two statements agree
(`Spec.dy` is a `Finset` with the same elements; `dnint` is the same term) and discharges the hypothesis,
so `high_bad_tuple_count_bound_repaired` holds outright.
-/

namespace DigitSums.H1.Q11751.JointWire

open DigitSums.H1

lemma mem_specDy {A : ℝ} {n : ℕ} (h : n ∈ Q11751.HighFullRepaired.dy A) : n ∈ Spec.dy A := by
  obtain ⟨h1, h2⟩ := h
  unfold Spec.dy
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, h1⟩
  have h2A : 0 ≤ 2 * A := le_trans (Nat.cast_nonneg n) h2
  have : n ≤ ⌊2 * A⌋₊ := Nat.le_floor h2
  omega

theorem lem_joint : Q11751.HighFullRepaired.Lem_JointRecurrence_DuetA := by
  obtain ⟨T0, h⟩ := joint_recurrence
  refine ⟨T0, fun T hT g hg hgT H E D R β hH hE hEi hD hR x h0 S hS hcard => ?_⟩
  have hS' : ∀ t ∈ S, t.1 ∈ Spec.dy D ∧ t.2.1 ∈ Spec.dy R ∧ t.2.2.1 ∈ Spec.dy R ∧
      h0 t.1 t.2.1 t.2.2.1 ≤ (t.2.2.2 : ℝ) ∧ (t.2.2.2 : ℝ) ≤ h0 t.1 t.2.1 t.2.2.1 + H ∧
      Spec.dnint (x t.1 t.2.1 t.2.2.1 +
        (t.2.2.2 : ℝ) * (t.1 : ℝ) ^ 2 * (g : ℝ) ^ 2 * t.2.1 * t.2.2.1 * β) ≤ E := by
    intro t ht
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hS t ht
    exact ⟨mem_specDy a1, mem_specDy a2, mem_specDy a3, a4, a5, a6⟩
  obtain ⟨k, hk1, hkT, hk⟩ := h T hT g hg hgT H E D R β hH hE hEi hD hR x h0 S hS' hcard
  exact ⟨k, hk1, hkT, hk⟩

/-- `prop:high-full` Step 3 (Q11751 form) with no hypothesis left. -/
theorem high_bad_tuple_count_bound :
    type_of% (Q11751.HighFullRepaired.high_bad_tuple_count_bound_repaired lem_joint) :=
  Q11751.HighFullRepaired.high_bad_tuple_count_bound_repaired lem_joint

end DigitSums.H1.Q11751.JointWire

#print axioms DigitSums.H1.Q11751.JointWire.lem_joint
#print axioms DigitSums.H1.Q11751.JointWire.high_bad_tuple_count_bound
