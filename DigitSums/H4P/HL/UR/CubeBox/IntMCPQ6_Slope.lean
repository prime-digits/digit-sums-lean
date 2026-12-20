import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ6_F4Red

/-!
# App. G, `d = 2` pairs (IntMCPQ6): the moved slope does not see the offsets

A building block for `MixedHarmMCPQ`. At `d = 2` the label slope `g_{k,ι} = (Q_k(· + ρ_ι))'` is
linear with slope `2 a k²` independent of `ι`, so

* `PMCQ9.labPG_eval_sub`: `g_{k,ι}(z) − g_{k,ι}(z') = 2 a k² (z − z')`;
* **`PMCQ9.aPP_path`**: `a_{ω,i,ι} = a_{0,i,ι} + 2 a k_i² (z_ω − z₀)`, i.e. the moved part of the
  mixed phase is the PUBLIC (offset-free) one, and the offsets enter the phase of `T3` only through
  the path-`0` slopes, as constants given `(k₁, k₂)` and the path-`0` point.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPQ

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU H4.IntPQ H4.IntPQU

noncomputable section

namespace PMCQ9

theorem labPG_eval_sub (P : ℤ[X]) (hd : P.natDegree = 2) {q : ℕ} (ρ : (Fin q → Bool) → ℤ)
    (k : ℕ) (ι : Fin q → Bool) (z z' : ℤ) :
    (labPG P ρ k ι).eval z - (labPG P ρ k ι).eval z' =
      2 * P.leadingCoeff * (k : ℤ) ^ 2 * (z - z') := by
  rw [labPG_eval_shift, labPG_eval_shift]
  set f := derivative (Pk P k) with hf
  have hdeg : f.natDegree ≤ 1 := by
    have := claimPQ_eq9_natDegree_dPk P k
    rw [hd] at this
    exact this
  have hc : f.coeff 1 = 2 * P.leadingCoeff * (k : ℤ) ^ 2 := by
    have := claimP_eq9_coeff_top P (by omega) k
    rw [hd] at this
    rw [hf, this]; push_cast; ring
  rw [eq_X_add_C_of_natDegree_le_one hdeg]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  rw [hc]; ring

/-- **PROVED**: the moved slope is the path-`0` slope plus the offset-free `2 a k_i² (z_ω − z₀)`. -/
theorem aPP_path (pc : PCtx) (hd : pc.P.natDegree = 2) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) {N : ℕ}
    (s : PMSched pc.H N q) (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ)
    (ω : Fin N → Bool) (i : Bool) (ι : Fin q → Bool) :
    aPP pc ρ s x M k1 k2 u t t' ω i ι = aPP pc ρ s x M k1 k2 u t t' (fun _ => false) i ι +
      (((2 * pc.P.leadingCoeff * ((kOf k1 k2 i : ℕ) : ℤ) ^ 2 *
        (pc.base.zc s.toSched x M u t t' ω - pc.base.zc s.toSched x M u t t' (fun _ => false)))
          : ℤ) : ℝ) := by
  unfold aPP
  rw [labPC_P]
  have h := labPG_eval_sub pc.P hd ρ (kOf k1 k2 i) ι (pc.base.zc s.toSched x M u t t' ω)
    (pc.base.zc s.toSched x M u t t' (fun _ => false))
  rw [← h]
  push_cast
  ring

end PMCQ9

end

end H4P.HL.UR.DC.IntMCPQ

#print axioms H4P.HL.UR.DC.IntMCPQ.PMCQ9.labPG_eval_sub
#print axioms H4P.HL.UR.DC.IntMCPQ.PMCQ9.aPP_path
