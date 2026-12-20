import DigitSums.Intake.Q12025.StructDecomp

/-!
# Intake Q12025 (supersedes R10841): relation to row P1 4.4 `prop:struct-decomp`

The tree's form of row 4.4 is `D1220.SD.node_structDecomp_of_descent :
Node_Descent b r d → Node_StructDecomp b r d` (`DigitSums/H1/D1220/SDNodes.lean`), with
`Node_Descent = S2_High ∧ S1_Light` on one exact identity for `polyCellTest b r nv t Q Qs vs`
(`Q, Qs : MvPolynomial (Fin nv) ℤ`, total degree `≤ d`, all `r ≥ 2`), uniformly in
`n ≥ n1, nv, t, Q, Qs, vs`.

**No part of that node follows from the delivery**, for these reasons (checked against the
compiled module `DigitSums/Intake/Q12025/StructDecomp.lean`):
1. *Part (i) is not the paper's part (i).*  The delivery's high part is a list of
   `HighBoxPiece`s, and a `HighBoxPiece` certifies only a pointwise bound and a small GLOBAL MEAN
   `‖avg_{[0,b^n)} eval‖ ≤ mass · u` (`havg_bound`), not a box/`U^s` norm and not membership in
   the tree's `SamplerClass` (products over grouped-radix blocks with distinguished norm `≤ u`),
   which `S2_High` and `Node_StructDecomp` require.  Proved below
   (`baseChar_highBoxPiece`): every nontrivial base character `baseChar b n mask` (`0 < mask`),
   a single Fourier character of `L¹`-mass `≤ 1` in the delivery's own sense
   (`minL1MassB_baseChar_le_one`) and a member of the delivery's own quadratic dictionary
   (`baseChar_mem_generalQuadDict`), is a `HighBoxPiece` with `u_bound = 0`.  So "high" in the
   delivery includes maximally structured functions; the delivery's dichotomy
   (`generalQuad_generalBoxDichotomy`) tests the mean, not a box norm, and its part (i) cannot
   feed `Node_SamplerTypeI`.
2. *Scope.*  Unconditional only for `d = 2` and `r ∣ b`, polynomials given in the coefficient form
   `quadDigitPolyB b n a0 a1 a2` (coefficient sequences fixed before `n`); arbitrary `d` is
   `REDUCED` to the unproved hypothesis structure `BiasImpliesSchmidtRank` (plus `hQ_in_D0`,
   `hterm`), confirmed in `prop_struct_decomp_of_biasImpliesSchmidtRank`.
3. *Uniformity and format.*  In `prop_struct_decomp_degree_two_any_base_unconditional` the
   polynomial coefficients, `t` and `k` are fixed BEFORE `∃ k' n0`, whereas the node needs constants
   uniform in `t, Q, Qs, vs`; there is no bad-specialization part (`CellBad`, `cellMass`); the
   terminal part is `ValidTwCylAnyR0` (delivery framework), not the tree's `TwCyl.WF`/`TermWF`.

The earlier triage verdict (d = 2 with r ∣ b only, own framework, arbitrary d from the unproved
`BiasImpliesSchmidtRank`) is CONFIRMED, and sharpened by point 1: even the `d = 2, r ∣ b` case
is not a special case of `S2_High`.  The module is kept in tree as a library (its digit-group
Fourier tools, `generalQuad_flat_spectrum`, `cyclicUkNorm_mono`, `ee_prod_fourier_split` are
proved, std axioms).
-/

namespace Intake.Q12025.Bridge

open Intake.Q12025.EndBlock Intake.Q12025.StructDecomp
open Finset

/-- Every `1`-bounded function with zero mean on `[0, b^n)` is a `HighBoxPiece` (with
`m_exp = 0`, `K_exp = 16`, `c_box = 1`, `mass_bound = 1`, `u_bound = 0`). -/
noncomputable def highBoxPiece_of_mean_zero (b n k : ℕ) (f : ℕ → ℂ)
    (h1 : ∀ m < b ^ n, ‖f m‖ ≤ 1) (h0 : ∑ m ∈ range (b ^ n), f m = 0) :
    HighBoxPiece b n k where
  eval := f
  m_exp := 0
  hm_nonneg := le_rfl
  K_exp := 16
  hK_pos := by norm_num
  c_box := 1
  hc_pos := one_pos
  hmargin := by norm_num
  C_mass := 1
  hC_nonneg := zero_le_one
  mass_bound := 1
  hmass_nonneg := zero_le_one
  hmass_le := by simp
  u_bound := 0
  hu_nonneg := le_rfl
  hu_le := Real.rpow_nonneg (Nat.cast_nonneg n) _
  hpointwise := h1
  havg_bound := by rw [h0]; simp

lemma baseChar_zero_mask (b n m : ℕ) : baseChar b n 0 m = 1 := by
  simp [baseChar, dig, ee_zero]

/-- A nontrivial base character has zero mean on `[0, b^n)`. -/
theorem sum_baseChar_eq_zero {b n mask : ℕ} (hb : 1 ≤ b) (h0 : 0 < mask) (hlt : mask < b ^ n) :
    ∑ m ∈ range (b ^ n), baseChar b n mask m = 0 := by
  have h := baseChar_orthogonality hb n mask 0 hlt (by positivity)
  rw [if_neg (by omega)] at h
  simpa [baseChar_zero_mask] using h

/-- **A single nontrivial base character is a `HighBoxPiece`.** -/
noncomputable def baseChar_highBoxPiece {b n mask : ℕ} (k : ℕ) (hb : 1 ≤ b) (h0 : 0 < mask)
    (hlt : mask < b ^ n) : HighBoxPiece b n k :=
  highBoxPiece_of_mean_zero b n k (baseChar b n mask)
    (fun m _ => le_of_eq (norm_baseChar b n mask m)) (sum_baseChar_eq_zero hb h0 hlt)

theorem baseChar_highBoxPiece_eval {b n mask : ℕ} (k : ℕ) (hb : 1 ≤ b) (h0 : 0 < mask)
    (hlt : mask < b ^ n) : (baseChar_highBoxPiece k hb h0 hlt).eval = baseChar b n mask := rfl

/-- ... while its `L¹`-mass in the delivery's own base dictionary is `≤ 1` (maximally
structured). -/
theorem minL1MassB_baseChar_le_one {b n mask : ℕ} (hlt : mask < b ^ n) :
    minL1MassB b n (baseDict b n) (baseChar b n mask) ≤ 1 := by
  apply csInf_le (massSetB_bddBelow b n (baseDict b n) _)
  refine ⟨{mask}, fun _ => 1, fun _ => baseChar b n mask, ?_, ?_, by simp⟩
  · intro α _; exact ⟨mask, hlt, rfl⟩
  · intro m _; simp

/-- ... and it lies in the delivery's own quadratic dictionary `generalQuadDict b n` (as a linear
digit phase `a1 s = ε_s(mask)`). -/
theorem baseChar_mem_generalQuadDict (b n mask : ℕ) :
    baseChar b n mask ∈ generalQuadDict b n := by
  refine ⟨0, fun s => (dig b s mask : ℤ), fun _ _ => 0, fun m _ => ?_⟩
  simp [baseChar, quadDigitPolyB]

end Intake.Q12025.Bridge
