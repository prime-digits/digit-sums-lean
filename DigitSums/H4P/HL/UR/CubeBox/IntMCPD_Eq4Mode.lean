import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_Eq4Main

/-!
# App. G, pairs (`d ≥ 3`): first steps of the `S⁺` pair mode bound (Duet seat, 20 Dec)

Toward `ModeMCPP` (the port of `claimP_eq4_mode_pc`):
* PROVED `PPE.hasse_shift_eval`: `(P.comp (X + c))^{[i]}(y) = P^{[i]}(y + c)` (Taylor), and
  `PPE.hasse_Pk_eval`: `(P_k)^{[i]}(z) = k^i P^{[i]}(k z)`;
* `PPE.gPP` (grouped coefficient per `(r, j')`, the quantity in `zeroModePP`);
* PROVED `PPE.phase_group`: the phase of a one-label mode is
  `Σ_{(r, j')} M^r (P_k)^{[r+j']}(x + ρ₀) G_{r j'}(n)`, the public `claimP_eq4_Phi1_group` with the
  index `j'` and the evaluation point shifted by the base offset `ρ₀ = ρ(lab0)`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU

noncomputable section

namespace PPE

variable (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ)

/-- **PROVED**: Hasse derivatives commute with a shift of the variable. -/
theorem hasse_shift_eval (p : ℤ[X]) (i : ℕ) (c y : ℤ) :
    (hasseDeriv i (p.comp (X + Polynomial.C c))).eval y = (hasseDeriv i p).eval (y + c) := by
  rw [← taylor_coeff, ← taylor_coeff, ← taylor_apply, taylor_taylor]


/-- **PROVED**: `(P_k)^{[i]}(z) = k^i P^{[i]}(k z)` for `P_k = P(k ·)`. -/
theorem hasse_Pk_eval (P : ℤ[X]) (k i : ℕ) (z : ℤ) :
    (hasseDeriv i (Pk P k)).eval z = (k : ℤ) ^ i * (hasseDeriv i P).eval ((k : ℤ) * z) := by
  rw [← taylor_coeff, ← taylor_coeff]
  have e : taylor z (Pk P k) = (taylor ((k : ℤ) * z) P).comp (Polynomial.C (k : ℤ) * X) := by
    unfold Pk
    rw [taylor_apply, taylor_apply, comp_assoc, comp_assoc]
    congr 1
    simp only [mul_comp, C_comp, X_comp, add_comp, map_mul]
    ring
  rw [e, comp_C_mul_X_coeff]
  ring

/-- grouped coefficient `G_{r j'}(n) = Σ_D n_{(r, j, j', D)} b^{-D}`. -/
def gPP (n : PMC.activePP pc → ℤ) (r j' : ℕ) : ℝ :=
  ∑ τ : PMC.activePP pc, if τ.1.1 = r ∧ τ.1.2.2.1 = j' then
    (n τ : ℝ) * (pc.b : ℝ) ^ (-τ.1.2.2.2) else 0

theorem zeroModePP_iff (n : PMC.activePP pc → ℤ) :
    PMC.zeroModePP pc n ↔ ∀ r j', gPP pc n r j' = 0 := Iff.rfl

/-- **PROVED**: the grouped form of a one-label `S⁺` pair phase. -/
theorem phase_group (n : PMC.activePP pc → ℤ) (k : ℕ) (x : ℤ) (M : ℕ) :
    ∑ τ : PMC.activePP pc, (n τ : ℝ) * ph pc ρ k x M τ =
      ∑ rj ∈ range (pc.base.d + 1) ×ˢ range (pc.base.d + 1),
        (M : ℝ) ^ rj.1 *
          (((hasseDeriv (rj.1 + rj.2) (Pk pc.P k)).eval (x + ρ (lab0 q)) : ℤ) : ℝ) *
          gPP pc n rj.1 rj.2 := by
  unfold gPP
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hmem : (τ.1.1, τ.1.2.2.1) ∈ range (pc.base.d + 1) ×ˢ range (pc.base.d + 1) := by
    have := mem_activePP pc τ.2
    simp only [Finset.mem_product, Finset.mem_range]; omega
  have : ∀ rj : ℕ × ℕ, ((M : ℝ) ^ rj.1 *
      (((hasseDeriv (rj.1 + rj.2) (Pk pc.P k)).eval (x + ρ (lab0 q)) : ℤ) : ℝ) *
      if τ.1.1 = rj.1 ∧ τ.1.2.2.1 = rj.2 then (n τ : ℝ) * (pc.b : ℝ) ^ (-τ.1.2.2.2) else 0)
      = if (τ.1.1, τ.1.2.2.1) = rj then (n τ : ℝ) * ph pc ρ k x M τ else 0 := by
    intro rj
    by_cases hc : (τ.1.1, τ.1.2.2.1) = rj
    · subst hc
      simp only [and_self, if_true]
      simp only [ph, PMC.phiPP, Ctx.phi, PMC.labC, hasse_shift_eval]
      rw [zpow_neg, div_eq_mul_inv]
      ring
    · have hc' : ¬ (τ.1.1 = rj.1 ∧ τ.1.2.2.1 = rj.2) := fun h => hc (Prod.ext h.1 h.2)
      rw [if_neg hc', if_neg hc, mul_zero]
  simp_rw [this]
  rw [Finset.sum_ite_eq, if_pos hmem]

end PPE

end

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.PPE.hasse_shift_eval
#print axioms H4P.HL.UR.DC.IntMCPD.PPE.phase_group
#print axioms H4P.HL.UR.DC.IntMCPD.PPE.hasse_Pk_eval
