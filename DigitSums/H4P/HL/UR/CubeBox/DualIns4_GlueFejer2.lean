import DigitSums.H4P.HL.UR.CubeBox.DualIns4_GlueFejer
import DigitSums.H4P.HL.UR.CubeBox.DualIns4_Ext

/-!
# Q12983 continuation 2: `tmeanExt² ≤ Σ_σ W(σ) ‖A_σ‖²` (concrete Cauchy–Schwarz step)
-/

open Finset Polynomial
open scoped Classical

namespace H4P.HL.UR.DC.DualIns4

open H4P.HL.UR H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU H4.IntPQ H4.IntPQU

noncomputable section

/-- the `y`-average `A_σ` of the extended cube at the shift `σ`. -/
def extA (pc : PCtx) {N : ℕ} (s : PMSched pc.H N 0) (γ : ℝ) (Rp : ℝ[X]) (r : ℕ) (x : ℤ)
    (M k1 k2 : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) (σ : Fin r → ℤ) : ℂ :=
  ((pc.base.Y : ℂ))⁻¹ * ∑ y ∈ Ico (0 : ℤ) pc.base.Y,
    cubeProdZ (termA N (fun ω => pc.base.zc s.toSched x M u t t' ω) (pc.base.Q : ℤ)
      (PMC.FlowF pc (fun _ : Fin 0 → Bool => (0 : ℤ)) γ (fun _ => 0) Rp k1 k2) pc.base.Y) y σ

theorem tmeanExt_eq_sum (pc : PCtx) {N : ℕ} (s : PMSched pc.H N 0) (γ : ℝ) (Rp : ℝ[X])
    (r J : ℕ) (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) :
    tmeanExt pc s γ Rp r J x M k1 k2 u t t' =
      ∑ σ ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J),
        (∏ j : Fin r, fejerWeight J (σ j)) * ‖extA pc s γ Rp r x M k1 k2 u t t' σ‖ := rfl

/-- **Step 2 (concrete)**: `tmeanExt² ≤ Σ_σ W(σ) ‖A_σ‖²`. -/
theorem tmeanExt_sq_le (pc : PCtx) {N : ℕ} (s : PMSched pc.H N 0) (γ : ℝ) (Rp : ℝ[X])
    (r J : ℕ) (hJ : 1 ≤ J) (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) :
    (tmeanExt pc s γ Rp r J x M k1 k2 u t t') ^ 2 ≤
      ∑ σ ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J),
        (∏ j : Fin r, fejerWeight J (σ j)) * ‖extA pc s γ Rp r x M k1 k2 u t t' σ‖ ^ 2 := by
  rw [tmeanExt_eq_sum]
  exact fejer_cube_cs J hJ (extA pc s γ Rp r x M k1 k2 u t t')

end

end H4P.HL.UR.DC.DualIns4

#print axioms H4P.HL.UR.DC.DualIns4.tmeanExt_sq_le
