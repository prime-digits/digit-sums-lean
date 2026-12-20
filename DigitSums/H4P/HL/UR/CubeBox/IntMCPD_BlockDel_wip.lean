import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_HighMain
import DigitSums.H4P.HL.UR.CubeBox.IntMCBlock

/-!
# WIP (App. G, pairs, §8): sample objects of the pair family (toward `tmeanPP = ‖avg_Y FFP‖`)

Compiles, no `sorry`. Next step (not done): `tmeanPP_eq` (port of `MC.tmeanP_eq`; needs the
bridge between `FlowF`'s `e`/`sb` and `H4.Spec.e`/`H4.Spec.sb`, as `IntMC.flow_lab`), then
`BCoreMCPP` and `blockDelMCPP_of_core` (port of `IntMCBlockCore`).

Corners `(path ω, label (i, ι))`; slope `aFP = P_{(i,ι)}'(z_ω)`, quotient `mFP = ⌊P_{(i,ι)}(z_ω)/Q⌋`,
`P_{(i,ι)} = (labC (kOf k1 k2 i) ι).P = P(k_i (· + ρ ι))`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU

noncomputable section

namespace PB

variable (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (s : PMSched pc.H N q)
  (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.base.H → ℕ) (t t' : Fin N → ℕ)

/-- corners of the pair family: (terminal path, label `(i, ι)`). -/
abbrev CorP (N q : ℕ) := (Fin N → Bool) × (Bool × (Fin q → Bool))

/-- the label polynomial of a corner. -/
def lP (c : CorP N q) : ℤ[X] := (PMC.labC pc ρ (kOf k1 k2 c.2.1) c.2.2).P

def mFP (c : CorP N q) : ℤ :=
  (lP pc ρ k1 k2 c).eval (pc.base.zc s.toSched x M u t t' c.1) / (pc.base.Q : ℤ)

def aFP (c : CorP N q) : ℤ :=
  (derivative (lP pc ρ k1 k2 c)).eval (pc.base.zc s.toSched x M u t t' c.1)

/-- the `y`-function of `tmeanPP`. -/
def FFP (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (Rp : ℝ[X]) : ℤ → ℂ := fun y =>
  ∏ ω : Fin N → Bool, H4.cpow ω
    (H4.Spec.e (Rp.eval (((pc.base.zc s.toSched x M u t t' ω + (pc.base.Q : ℤ) * y : ℤ)) : ℝ)) *
      ∏ ι : Fin q → Bool, conjPow (ε ι)
        (H4.Spec.e (γ * (H4.Spec.sb pc.b ((mFP pc ρ s x M k1 k2 u t t' (ω, (false, ι))
            + aFP pc ρ s x M k1 k2 u t t' (ω, (false, ι)) * y) % (pc.base.Q : ℤ)) : ℝ)) *
         H4.Spec.e (-(γ * (H4.Spec.sb pc.b ((mFP pc ρ s x M k1 k2 u t t' (ω, (true, ι))
            + aFP pc ρ s x M k1 k2 u t t' (ω, (true, ι)) * y) % (pc.base.Q : ℤ)) : ℝ)))))

theorem lP_eval (c : CorP N q) (z : ℤ) :
    (lP pc ρ k1 k2 c).eval z = pc.P.eval ((kOf k1 k2 c.2.1 : ℤ) * (z + ρ c.2.2)) := by
  unfold lP PMC.labC Pk
  simp [eval_comp]

/-- one label of `FlowF` is the `labC` context's `Flow` (twist `0`). -/
theorem flow_labP (hb : 2 ≤ pc.b) (i : Bool) (ι : Fin q → Bool) (γ : ℝ) (z : ℤ) :
    H4.Spec.e (γ * (H4.Spec.sb pc.b (pc.P.eval ((kOf k1 k2 i : ℤ) * (z + ρ ι))
        % (pc.b : ℤ) ^ (2 * pc.base.A)) : ℝ)) =
      (PMC.labC pc ρ (kOf k1 k2 i) ι).Flow γ 0 z := by
  unfold Ctx.Flow
  have := lP_eval pc ρ k1 k2 ((fun _ => false : Fin 0 → Bool), (i, ι)) z
  unfold lP at this
  rw [this]
  simp only [eval_zero, add_zero]
  rfl

/-- one label factor of `FlowF` at `z + Q y`: the constant part times the `FFP` factor. -/
theorem flow_splitP (hb : 2 ≤ pc.b) (i : Bool) (ι : Fin q → Bool) (γ : ℝ) (ω : Fin N → Bool)
    (y : ℕ) :
    H4.Spec.e (γ * (H4.Spec.sb pc.b (pc.P.eval ((kOf k1 k2 i : ℤ) *
        (pc.base.zc s.toSched x M u t t' ω + (pc.base.Q : ℤ) * y + ρ ι))
        % (pc.b : ℤ) ^ (2 * pc.base.A)) : ℝ)) =
      H4.Spec.e (γ * (H4.Spec.sb pc.b ((lP pc ρ k1 k2 (ω, (i, ι))).eval
          (pc.base.zc s.toSched x M u t t' ω) % (pc.base.Q : ℤ)) : ℝ)) *
      H4.Spec.e (γ * (H4.Spec.sb pc.b ((mFP pc ρ s x M k1 k2 u t t' (ω, (i, ι))
          + aFP pc ρ s x M k1 k2 u t t' (ω, (i, ι)) * y) % (pc.base.Q : ℤ)) : ℝ)) := by
  rw [flow_labP pc ρ k1 k2 hb i ι γ]
  refine (claim_block_deletion_flow (PMC.labC pc ρ (kOf k1 k2 i) ι) hb γ 0
    (pc.base.zc s.toSched x M u t t' ω) y).trans ?_
  simp only [eval_zero, add_zero]
  rfl

end PB

end

end H4P.HL.UR.DC.IntMCPD
