import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ_Low

/-!
# App. G, pairs in degree `d = 2` (IntMCPQ3): why `BlockDelMCPQ` cannot use the public pair §8

`pass9PPQ` (`IntMCPQ_Low`) drops the mixed test on the identity line `l/U + n/b^v = 0` at every
path-0 corner `(0, (false, ι))` of the first dilate.  The public pair §8 (`H4.IntPQU.BCorePQU`, via
the abstract tests `claimPQ_block_deletion_T9`) needs that test at every corner except the zero
corner, so it cannot be applied to the family.  Here (no `sorry`):

* `deriv_eval_deg2`, `labC_deriv_eval`: slopes of the label polynomials `P(k (z + ρ ι))`;
* **`slope_gap`**: at `d = 2` the slope difference of two corners of the same dilate is
  `2 a₂ k² (ρ ι − ρ ι₀)`, independent of the sample point `z`;
* `mixedIdTest` (the dropped test, put back) and **`not_mixedIdTest`**: if
  `2 |a₂| k₁² |ρ ι − ρ lab0| < Y^{-1/4} b^B` for one `ι` and `B ∈ C2.endpts`, the test fails at
  `l = 1, n = -1, v = B`, for **every** sample `(x, M, u, t, t')`; hence the strengthened test set
  `pass9PPQ ∧ mixedIdTest` fails everywhere for such `k₁` (`not_pass9Plus`), and `Eq9` for it would
  bound the whole law mass.

Numerical side (`d1220-scripts/mcpq3_blockdel_check.py`, `.out`): the constant is
`c = 2a₂k₁²|σ|/U ≈ X^{2u+η−.03}` at `K = X^u`.  The single-family fix (retain the `U`-blocks of all
path-0 labels, label-product terminal `cfgCube` with the constant shift `σ_ι φ/L`) needs the glue
`Y L c ≪ 1`; it holds in the single family (`m < b`) but **not** for pairs once
`K ≥ X^{(.03−η−y(1+λ))/2}` (toy: glue failure rate `0` for small `k`, `.83`–`.97` for large `k`).
There is a window `1/(YL) < c < Y^{-1/4}` where the put-back test fails for every sample and the
glue fails too.  So the single-family restatement (`cfgCube` terminal for all `Kok` scales) is
NOT stated here: it is not supported for `K ≥ X^{.015}` (`MCPair` needs `X^u ≤ K ≤ X`).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPQ

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU H4.IntPQ H4.IntPQU

noncomputable section

/-- the derivative of a quadratic, evaluated. -/
theorem deriv_eval_deg2 (P : ℤ[X]) (hd : P.natDegree = 2) (w : ℤ) :
    (derivative P).eval w = 2 * P.leadingCoeff * w + P.coeff 1 := by
  have h1 : (derivative P).natDegree ≤ 1 := by
    have := natDegree_derivative_le P; omega
  rw [eq_X_add_C_of_natDegree_le_one h1]
  simp only [coeff_derivative, eval_add, eval_mul, eval_C, eval_X, leadingCoeff, hd]
  push_cast
  ring

/-- the slope of the label polynomial `P(k (z + ρ ι))`. -/
theorem labC_deriv_eval (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (k : ℕ)
    (ι : Fin q → Bool) (z : ℤ) :
    (derivative (PMC.labC pc ρ k ι).P).eval z
      = (k : ℤ) * (derivative pc.P).eval ((k : ℤ) * (z + ρ ι)) := by
  show (derivative ((Pk pc.P k).comp (X + C (ρ ι)))).eval z = _
  unfold Pk
  simp only [derivative_comp, derivative_mul, derivative_C, derivative_X, derivative_add,
    eval_mul, eval_comp, eval_add, eval_C, eval_X, eval_one, zero_mul, zero_add, mul_one, add_zero]
  ring

/-- **the d = 2 slope gap**: two corners of the same dilate at the same point differ by the
sample-independent constant `2 a₂ k² (ρ ι − ρ ι₀)`. -/
theorem slope_gap (pc : PCtx) (hd : pc.P.natDegree = 2) {q : ℕ} (ρ : (Fin q → Bool) → ℤ)
    (k : ℕ) (ι ι₀ : Fin q → Bool) (z : ℤ) :
    (derivative (PMC.labC pc ρ k ι).P).eval z - (derivative (PMC.labC pc ρ k ι₀).P).eval z
      = 2 * pc.P.leadingCoeff * (k : ℤ) ^ 2 * (ρ ι - ρ ι₀) := by
  rw [labC_deriv_eval, labC_deriv_eval, deriv_eval_deg2 _ hd, deriv_eval_deg2 _ hd]
  ring

theorem dist1_le_abs (t : ℝ) : H4.dist1 t ≤ |t| := by
  unfold H4.dist1
  have := round_le t 0
  simpa using this

namespace PMCQ

variable (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ)

/-- the mixed test on the identity line at the path-0 corners `(0, (false, ι))` of the first
dilate, which `pass9PPQ` drops (put back). -/
def mixedIdTest {N : ℕ} (s : PMSched pc.H N q) (ℓ : ℝ) (x : ℤ) (M k1 k2 : ℕ)
    (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) : Prop :=
  let a : (Fin q → Bool) → ℝ := fun ι =>
    (((derivative (PMC.labC pc ρ k1 ι).P).eval
      (pc.base.zc s.toSched x M u t t' (fun _ => false)) : ℤ) : ℝ)
  let U : ℝ := (pc.b : ℝ) ^ Q2.B pc
  let Lc : ℤ := (pc.L ℓ : ℤ) ^ 100
  let Yq : ℝ := (pc.base.Y : ℝ) ^ (-(1 / 4 : ℝ))
  ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ Lc → 1 ≤ |n| → |n| ≤ Lc →
    ∀ v ∈ H4.IntQ.C2.endpts pc.base ℓ, ∀ ι : Fin q → Bool,
      (l : ℝ) / U + n / (pc.b : ℝ) ^ v = 0 →
        Yq ≤ H4.dist1 (l * a (lab0 q) / U + n * a ι / (pc.b : ℝ) ^ v)

/-- **PROVED**: the put-back test fails for every sample as soon as one first-dilate offset gap
satisfies `2 |a₂| k₁² |ρ ι − ρ lab0| < Y^{-1/4} b^B` (and `B` is an endpoint). -/
theorem not_mixedIdTest (hd : pc.P.natDegree = 2) (hb : 1 ≤ pc.b) {N : ℕ}
    (s : PMSched pc.H N q) (ℓ : ℝ) (k1 : ℕ) (ι : Fin q → Bool)
    (hB : Q2.B pc ∈ H4.IntQ.C2.endpts pc.base ℓ)
    (hsmall : 2 * |(pc.P.leadingCoeff : ℝ)| * (k1 : ℝ) ^ 2 * |((ρ ι - ρ (lab0 q) : ℤ) : ℝ)|
      < (pc.base.Y : ℝ) ^ (-(1 / 4 : ℝ)) * (pc.b : ℝ) ^ Q2.B pc)
    (x : ℤ) (M k2 : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) :
    ¬ mixedIdTest pc ρ s ℓ x M k1 k2 u t t' := by
  intro h
  have hb0 : (0 : ℝ) < pc.b := by exact_mod_cast (by omega : 0 < pc.b)
  have hU : (0 : ℝ) < (pc.b : ℝ) ^ Q2.B pc := pow_pos hb0 _
  have hL : (1 : ℤ) ≤ (pc.L ℓ : ℤ) ^ 100 := by
    have : 1 ≤ pc.L ℓ := by
      unfold PCtx.L Ctx.L; exact Nat.one_le_pow _ _ (show 0 < pc.b by omega)
    exact one_le_pow₀ (by exact_mod_cast this)
  have h1 := h 1 (-1) (by norm_num) (by simpa using hL) (by norm_num) (by simpa using hL)
    (Q2.B pc) hB ι (by push_cast; ring)
  set z := pc.base.zc s.toSched x M u t t' (fun _ => false)
  have hg := slope_gap pc hd ρ k1 ι (lab0 q) z
  set U : ℝ := (pc.b : ℝ) ^ Q2.B pc with hUdef
  have e : ((1 : ℤ) : ℝ) * (((derivative (PMC.labC pc ρ k1 (lab0 q)).P).eval z : ℤ) : ℝ) / U
      + ((-1 : ℤ) : ℝ) * (((derivative (PMC.labC pc ρ k1 ι).P).eval z : ℤ) : ℝ) / U
      = -((2 * pc.P.leadingCoeff * (k1 : ℤ) ^ 2 * (ρ ι - ρ (lab0 q)) : ℤ) : ℝ) / U := by
    rw [← hg]; push_cast; ring
  simp only at h1
  rw [e] at h1
  have h2 := dist1_le_abs (-((2 * pc.P.leadingCoeff * (k1 : ℤ) ^ 2 * (ρ ι - ρ (lab0 q)) : ℤ) : ℝ) / U)
  rw [abs_div, abs_neg, abs_of_pos hU] at h2
  have h3 : |((2 * pc.P.leadingCoeff * (k1 : ℤ) ^ 2 * (ρ ι - ρ (lab0 q)) : ℤ) : ℝ)|
      = 2 * |(pc.P.leadingCoeff : ℝ)| * (k1 : ℝ) ^ 2 * |((ρ ι - ρ (lab0 q) : ℤ) : ℝ)| := by
    push_cast
    rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k1 : ℝ) ^ 2)]
  rw [h3] at h2
  have h4 : 2 * |(pc.P.leadingCoeff : ℝ)| * (k1 : ℝ) ^ 2 * |((ρ ι - ρ (lab0 q) : ℤ) : ℝ)| / U
      < (pc.base.Y : ℝ) ^ (-(1 / 4 : ℝ)) := (div_lt_iff₀ hU).2 hsmall
  linarith

/-- the strengthened test set: `pass9PPQ` with the identity-line mixed test put back. -/
def pass9Plus {N : ℕ} (s : PMSched pc.H N q) (ℓ : ℝ) (x : ℤ) (M k1 k2 : ℕ)
    (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) : Prop :=
  pass9PPQ pc ρ s ℓ x M k1 k2 u t t' ∧ mixedIdTest pc ρ s ℓ x M k1 k2 u t t'

/-- **PROVED**: under the same sample-free condition no sample passes the strengthened tests. -/
theorem not_pass9Plus (hd : pc.P.natDegree = 2) (hb : 1 ≤ pc.b) {N : ℕ}
    (s : PMSched pc.H N q) (ℓ : ℝ) (k1 : ℕ) (ι : Fin q → Bool)
    (hB : Q2.B pc ∈ H4.IntQ.C2.endpts pc.base ℓ)
    (hsmall : 2 * |(pc.P.leadingCoeff : ℝ)| * (k1 : ℝ) ^ 2 * |((ρ ι - ρ (lab0 q) : ℤ) : ℝ)|
      < (pc.base.Y : ℝ) ^ (-(1 / 4 : ℝ)) * (pc.b : ℝ) ^ Q2.B pc)
    (x : ℤ) (M k2 : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) :
    ¬ pass9Plus pc ρ s ℓ x M k1 k2 u t t' :=
  fun h => not_mixedIdTest pc ρ hd hb s ℓ k1 ι hB hsmall x M k2 u t t' h.2

end PMCQ

end

end H4P.HL.UR.DC.IntMCPQ

#print axioms H4P.HL.UR.DC.IntMCPQ.slope_gap
#print axioms H4P.HL.UR.DC.IntMCPQ.PMCQ.not_mixedIdTest
#print axioms H4P.HL.UR.DC.IntMCPQ.PMCQ.not_pass9Plus
