import DigitSums.H4P.HL.UR.CubeBox.DualIns4_FejerPi

/-!
# DualIns4 (N6c): the Fejér schedule `J = ⌊√Y⌋`, `δ = Y^{-1/4}` and the resulting pair cost

* **`fejer_sched_cost_le`**: for `Y ≥ 4`, `J = Nat.sqrt Y`, `δ = Y^{-1/4}` (the `Yq` of `T9`):
  `1 / (4 J² δ²) ≤ Y^{-1/2}`.
* **`fejer_pi_avg_norm_sched`**: `fejer_pi_avg_norm_le` at this schedule.
-/

open Finset BigOperators

namespace H4P.HL.UR.DC.DualIns4

open H4P.HL.UR

noncomputable section

theorem fejer_sched_cost_le (Y : ℕ) (hY : 4 ≤ Y) :
    1 / (4 * ((Nat.sqrt Y : ℕ) : ℝ) ^ 2 * ((Y : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2)
      ≤ (Y : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
  have hJ : 2 ≤ Nat.sqrt Y := by
    rw [Nat.le_sqrt]; omega
  have hlt : Y < (Nat.sqrt Y + 1) * (Nat.sqrt Y + 1) := Nat.lt_succ_sqrt Y
  have hlt' : (Y : ℝ) ≤ 4 * ((Nat.sqrt Y : ℕ) : ℝ) ^ 2 := by
    have h1 : (Y : ℝ) < ((Nat.sqrt Y : ℝ) + 1) * ((Nat.sqrt Y : ℝ) + 1) := by exact_mod_cast hlt
    have h2 : (2 : ℝ) ≤ (Nat.sqrt Y : ℝ) := by exact_mod_cast hJ
    nlinarith
  have hδ : ((Y : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = (Y : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  rw [hδ]
  have hpos : 0 < (Y : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hY0 _
  have hprod : (Y : ℝ) ^ (1 / 2 : ℝ) ≤ 4 * ((Nat.sqrt Y : ℕ) : ℝ) ^ 2 * (Y : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have : (Y : ℝ) * (Y : ℝ) ^ (-(1 / 2 : ℝ)) = (Y : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_one_add' hY0.le (by norm_num)]; norm_num
    rw [← this]
    exact mul_le_mul_of_nonneg_right hlt' hpos.le
  have hinv : (Y : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / (Y : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_neg hY0.le]; simp
  have hlast : 1 / (4 * ((Nat.sqrt Y : ℕ) : ℝ) ^ 2 * (Y : ℝ) ^ (-(1 / 2 : ℝ)))
      ≤ 1 / (Y : ℝ) ^ (1 / 2 : ℝ) :=
    one_div_le_one_div_of_le (Real.rpow_pos_of_pos hY0 _) hprod
  exact hlast.trans (le_of_eq hinv.symm)

theorem fejer_pi_avg_norm_sched (r Y : ℕ) (hY : 4 ≤ Y) (n : ℕ) (c : Fin n → ℂ)
    (θ : Fin n → Fin r → ℝ)
    (hsep : ∀ k k' : Fin n, k ≠ k' →
      ∃ j : Fin r, (Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤ H4.dist1 (θ k j - θ k' j)) :
    ∑ σ ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-((Nat.sqrt Y : ℕ) : ℤ)) (Nat.sqrt Y : ℕ)),
        (∏ j : Fin r, fejerWeight (Nat.sqrt Y) (σ j)) *
          ‖∑ k : Fin n, c k * H4.Spec.e (∑ j : Fin r, θ k j * (σ j : ℝ))‖
      ≤ Real.sqrt (∑ k : Fin n, ‖c k‖ ^ 2
          + (∑ k : Fin n, ‖c k‖) ^ 2 * (Y : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
  have hJ : 1 ≤ Nat.sqrt Y := by
    have : 2 ≤ Nat.sqrt Y := by rw [Nat.le_sqrt]; omega
    omega
  refine (fejer_pi_avg_norm_le r (Nat.sqrt Y) hJ n c θ _ (Real.rpow_pos_of_pos hY0 _) hsep).trans ?_
  refine Real.sqrt_le_sqrt ?_
  have := fejer_sched_cost_le Y hY
  have h0 : 0 ≤ (∑ k : Fin n, ‖c k‖) ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left this h0]

end

end H4P.HL.UR.DC.DualIns4

#print axioms H4P.HL.UR.DC.DualIns4.fejer_sched_cost_le
#print axioms H4P.HL.UR.DC.DualIns4.fejer_pi_avg_norm_sched
