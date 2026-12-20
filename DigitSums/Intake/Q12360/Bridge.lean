import DigitSums.Intake.Q12343.Hypotheses
import DigitSums.Intake.Q12360.SeatUDischarge
import DigitSums.Intake.Q12360.BoundUDischarge

/-! # Intake Q12360: bridge to the statement source `Intake.Q12343` (Q12343 `Hypotheses.lean`)

* `seatUVarReductionInput_trivial`: Q12343's `SeatUVarReductionInput` has an abstract `closed`
  field, so it is inhabited with `closed := True`; as stated it carries no content.
* `nebentypusKuznetsovLitInputs_any`: Q12343's `NebentypusKuznetsovLitInputs V θ_ex σ` holds for
  EVERY `V` (its `E_main` is an unconstrained existential), so it carries no content either.
* `seatUVarReductionInput_of_kuznetsov`: the faithful use of Q12360. With `closed` set to Q12360's
  concrete `SeatUVarClosed V`, a term of Q12343's `SeatUVarReductionInput` follows from Q12360's
  (different, contentful) `SeatU.NebentypusKuznetsovLitInputs V θ_ex σ` for EVERY `σ ∈ [3/2, 2]`;
  `kuznetsov_of_sigma_two` shows the σ = 2 instance gives all of them, i.e. the hypothesis needed is
  the σ = 2 envelope.
* `BoundULitInput`: Q12360 constructs no term of `Intake.Q12343.BoundULitInput V_div` for any
  `V_div`; nothing here claims it. -/

namespace Intake.Q12360.Bridge

/-- Q12343's `SeatUVarReductionInput` is inhabited trivially (`closed := True`). -/
def seatUVarReductionInput_trivial : Intake.Q12343.SeatUVarReductionInput where
  closed := fun _ _ _ _ => True
  reduces_to_exponents := by intros; trivial

/-- Q12343's `NebentypusKuznetsovLitInputs V θ_ex σ` is inhabited for every `V`. -/
noncomputable def nebentypusKuznetsovLitInputs_any (V : ℝ → ℝ → ℝ → ℝ) {θ_ex σ : ℝ}
    (hθ : 0 ≤ θ_ex) (hσ₁ : (3 : ℝ) / 2 ≤ σ) (hσ₂ : σ ≤ 2) :
    Intake.Q12343.NebentypusKuznetsovLitInputs V θ_ex σ where
  hθ_ex := hθ
  hσ_lo := hσ₁
  hσ_hi := hσ₂
  C_kuz := 1
  hC_kuz := one_pos
  kuznetsov_split := by
    intro Q H M ε hQ hH hM hHM _hε
    have hQ0 : 0 < Q := by linarith
    have hH0 : 0 < H := by linarith
    have hA : 0 < (Q * M) ^ ε := Real.rpow_pos_of_pos (by nlinarith) ε
    refine ⟨1, max 0 (V Q H M / (Q * M) ^ ε), le_max_left _ _, ?_, ?_, ?_⟩
    · have h1 : V Q H M = (Q * M) ^ ε * (V Q H M / (Q * M) ^ ε) := by field_simp
      calc V Q H M = (Q * M) ^ ε * (V Q H M / (Q * M) ^ ε) := h1
        _ ≤ (Q * M) ^ ε * max 0 (V Q H M / (Q * M) ^ ε) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) hA.le
        _ = 1 * (Q * M) ^ ε * 1 * max 0 (V Q H M / (Q * M) ^ ε) := by ring
    · have : 0 ≤ M / Q ^ 2 := by positivity
      linarith
    · have hbase : 1 ≤ M / (H * Q) := by
        rw [le_div_iff₀ (by positivity)]
        have := (le_div_iff₀ hQ0).mp hHM
        linarith
      have h1 : 1 ≤ (M / (H * Q)) ^ (2 * θ_ex) := Real.one_le_rpow hbase (by linarith)
      have h2 : 1 ≤ 1 + H / Q := by
        have : 0 ≤ H / Q := by positivity
        linarith
      nlinarith

/-- Faithful use of Q12360: Q12343's `SeatUVarReductionInput` with `closed := SeatUVarClosed V`,
from Q12360's Kuznetsov envelope at every `σ ∈ [3/2, 2]`. -/
noncomputable def seatUVarReductionInput_of_kuznetsov {V : ℝ → ℝ → ℝ → ℝ} {θ_ex : ℝ}
    (hk : ∀ σ : ℝ, (3 : ℝ) / 2 ≤ σ → σ ≤ 2 →
      Intake.Q12360.SeatU.NebentypusKuznetsovLitInputs V θ_ex σ) :
    Intake.Q12343.SeatUVarReductionInput where
  closed := fun θ α₁ α₂ α₃ => Intake.Q12360.SeatU.SeatUVarClosed V θ α₁ α₂ α₃
  reduces_to_exponents := by
    intro θ σ α₁ α₂ α₃ hθ₁ hθ₂ hσ₁ hσ₂ h1 h12 h23 h3 hsum _ _ hcond
    exact Intake.Q12360.SeatU.seatU_var_closed_of_kuznetsov (hk σ hσ₁ hσ₂) (by linarith) hθ₂
      hsum h1 h12 h23 h3 hcond

theorem seatUVarReductionInput_of_kuznetsov_closed {V : ℝ → ℝ → ℝ → ℝ} {θ_ex : ℝ}
    (hk : ∀ σ : ℝ, (3 : ℝ) / 2 ≤ σ → σ ≤ 2 →
      Intake.Q12360.SeatU.NebentypusKuznetsovLitInputs V θ_ex σ) :
    (seatUVarReductionInput_of_kuznetsov hk).closed = Intake.Q12360.SeatU.SeatUVarClosed V := rfl

/-- Q12360's Kuznetsov envelope at `σ` gives it at every `σ' ∈ [3/2, σ]` (`Q^(4-σ)` grows as `σ`
drops), so the family needed above is exactly the `σ = 2` instance. -/
noncomputable def kuznetsov_of_le {V : ℝ → ℝ → ℝ → ℝ} {θ_ex σ σ' : ℝ}
    (hk : Intake.Q12360.SeatU.NebentypusKuznetsovLitInputs V θ_ex σ)
    (h₁ : (3 : ℝ) / 2 ≤ σ') (h₂ : σ' ≤ σ) :
    Intake.Q12360.SeatU.NebentypusKuznetsovLitInputs V θ_ex σ' where
  hσ_lo := h₁
  hσ_hi := le_trans h₂ hk.hσ_hi
  hθ_nn := hk.hθ_nn
  P_ex := hk.P_ex
  P_ex_nonneg := hk.P_ex_nonneg
  P_ex_zero_loss_bound := hk.P_ex_zero_loss_bound
  P_ex_ks_bound := hk.P_ex_ks_bound
  V_kuznetsov_bound := by
    intro ε hε
    obtain ⟨C, hC, hV⟩ := hk.V_kuznetsov_bound ε hε
    refine ⟨C, hC, fun Q H M hQ hH hM => ?_⟩
    have hQ0 : 0 < Q := by linarith
    have hpow : Q ^ (4 - σ) ≤ Q ^ (4 - σ') := Real.rpow_le_rpow_of_exponent_le hQ (by linarith)
    have hP : 0 ≤ hk.P_ex Q H M := hk.P_ex_nonneg Q H M hQ0 (by linarith) (by linarith)
    have hA : 0 ≤ C * (Q * M) ^ ε := by
      have := Real.rpow_nonneg (by nlinarith : (0:ℝ) ≤ Q * M) ε
      positivity
    have hB : 0 ≤ hk.P_ex Q H M * (1 + H / Q) := by
      have : 0 ≤ 1 + H / Q := by positivity
      positivity
    have hM0 : 0 ≤ M := by linarith
    calc V Q H M ≤ C * (Q * M) ^ ε *
          (H * M ^ 2 / Q + hk.P_ex Q H M * (1 + H / Q) * Q ^ (4 - σ) * M) := hV Q H M hQ hH hM
      _ ≤ C * (Q * M) ^ ε *
          (H * M ^ 2 / Q + hk.P_ex Q H M * (1 + H / Q) * Q ^ (4 - σ') * M) := by
          apply mul_le_mul_of_nonneg_left _ hA
          have := mul_le_mul_of_nonneg_left hpow hB
          nlinarith

/-- Hence a single σ = 2 envelope yields Q12343's `SeatUVarReductionInput` (concrete `closed`). -/
noncomputable def seatUVarReductionInput_of_sigma_two {V : ℝ → ℝ → ℝ → ℝ} {θ_ex : ℝ}
    (hk2 : Intake.Q12360.SeatU.NebentypusKuznetsovLitInputs V θ_ex 2) :
    Intake.Q12343.SeatUVarReductionInput :=
  seatUVarReductionInput_of_kuznetsov fun _ h₁ h₂ => kuznetsov_of_le hk2 h₁ h₂

end Intake.Q12360.Bridge

#print axioms Intake.Q12360.Bridge.seatUVarReductionInput_trivial
#print axioms Intake.Q12360.Bridge.nebentypusKuznetsovLitInputs_any
#print axioms Intake.Q12360.Bridge.seatUVarReductionInput_of_kuznetsov
#print axioms Intake.Q12360.Bridge.seatUVarReductionInput_of_kuznetsov_closed
#print axioms Intake.Q12360.Bridge.kuznetsov_of_le
#print axioms Intake.Q12360.Bridge.seatUVarReductionInput_of_sigma_two
#print axioms Intake.Q12360.SeatU.seatU_var_closed_of_kuznetsov
#print axioms Intake.Q12360.SeatU.mac_corner_closed_below_two_fifths
#print axioms Intake.Q12360.BoundU.boundU_combined_three_term
