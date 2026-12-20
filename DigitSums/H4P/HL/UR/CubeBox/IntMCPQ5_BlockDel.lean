import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ3_BlockDel

/-!
# App. G, `d = 2` pairs (IntMCPQ5): the dropped identity-line test is a condition on `k₁` alone

`IntMCPQ3_BlockDel.not_pass9Plus` shows that putting the identity-line mixed test back fails every
sample once the first-dilate gap is small.  Here the exact form (no `sorry`):

* `PMCQ.IdGapOK pc ρ ℓ k₁`: the sample-free condition
  `‖l · 2a₂k₁²(ρ_ι − ρ_lab0)/U‖ ≥ Y^{-1/4}` on the line `l/U + n/b^v = 0`;
* **`PMCQ.mixedIdTest_iff`**: for quadratic `P`, the put-back test `mixedIdTest` at ANY sample
  `(x, M, u, t, t')` (and any `k₂`) is equivalent to `IdGapOK pc ρ ℓ k₁`;
* **`PMCQ.mixedIdTest_indep`**: hence it holds at one sample iff at every sample.

Consequence for `BlockDelMCPQ` (recorded, not a theorem): for each `k₁` the strengthened pass set
`pass9Plus` is either `pass9PPQ` (when `IdGapOK`) or EMPTY.  So the public pair §8 route covers the
`k₁` with `IdGapOK`, and the open part of `BlockDelMCPQ` is exactly the `k₁ ∈ [K, 2K)` with
`¬ IdGapOK` (small gap `2|a₂|k₁²|σ|/U`, or `l·gap/U` near an integer).  This is an obstruction to
the route, not a counterexample to `BlockDelMCPQ`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPQ

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU H4.IntPQ H4.IntPQU

noncomputable section

namespace PMCQ

variable (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ)

/-- the sample-free form of the identity-line test at the first dilate `k₁`. -/
def IdGapOK (ℓ : ℝ) (k1 : ℕ) : Prop :=
  ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ (pc.L ℓ : ℤ) ^ 100 → 1 ≤ |n| → |n| ≤ (pc.L ℓ : ℤ) ^ 100 →
    ∀ v ∈ H4.IntQ.C2.endpts pc.base ℓ, ∀ ι : Fin q → Bool,
      (l : ℝ) / (pc.b : ℝ) ^ Q2.B pc + n / (pc.b : ℝ) ^ v = 0 →
        (pc.base.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤ H4.dist1 (-((l : ℝ) *
          ((2 * pc.P.leadingCoeff * (k1 : ℤ) ^ 2 * (ρ ι - ρ (lab0 q)) : ℤ) : ℝ)) /
            (pc.b : ℝ) ^ Q2.B pc)

/-- on the identity line the mixed test value is `−l · gap / U`. -/
theorem idLine_value (hd : pc.P.natDegree = 2) (k1 : ℕ) (ι : Fin q → Bool) (z : ℤ)
    (l n : ℤ) (v : ℕ) (hline : (l : ℝ) / (pc.b : ℝ) ^ Q2.B pc + n / (pc.b : ℝ) ^ v = 0) :
    (l : ℝ) * (((derivative (PMC.labC pc ρ k1 (lab0 q)).P).eval z : ℤ) : ℝ) /
        (pc.b : ℝ) ^ Q2.B pc +
      n * (((derivative (PMC.labC pc ρ k1 ι).P).eval z : ℤ) : ℝ) / (pc.b : ℝ) ^ v
      = -((l : ℝ) * ((2 * pc.P.leadingCoeff * (k1 : ℤ) ^ 2 * (ρ ι - ρ (lab0 q)) : ℤ) : ℝ)) /
          (pc.b : ℝ) ^ Q2.B pc := by
  have hg := slope_gap pc hd ρ k1 ι (lab0 q) z
  set a0 : ℤ := (derivative (PMC.labC pc ρ k1 (lab0 q)).P).eval z with ha0
  set aι : ℤ := (derivative (PMC.labC pc ρ k1 ι).P).eval z with haι
  have hn : (n : ℝ) / (pc.b : ℝ) ^ v = -((l : ℝ) / (pc.b : ℝ) ^ Q2.B pc) := by linarith
  have e1 : (n : ℝ) * (aι : ℝ) / (pc.b : ℝ) ^ v = (aι : ℝ) * ((n : ℝ) / (pc.b : ℝ) ^ v) := by
    ring
  rw [e1, hn, ← hg]
  push_cast
  ring

/-- **PROVED**: for quadratic `P` the put-back identity-line test at any sample is the
sample-free condition `IdGapOK`. -/
theorem mixedIdTest_iff (hd : pc.P.natDegree = 2) {N : ℕ} (s : PMSched pc.H N q) (ℓ : ℝ)
    (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) :
    mixedIdTest pc ρ s ℓ x M k1 k2 u t t' ↔ IdGapOK pc ρ ℓ k1 := by
  unfold mixedIdTest IdGapOK
  simp only
  constructor
  · intro h l n h1 h2 h3 h4 v hv ι hline
    have := h l n h1 h2 h3 h4 v hv ι hline
    rwa [idLine_value pc ρ hd k1 ι _ l n v hline] at this
  · intro h l n h1 h2 h3 h4 v hv ι hline
    rw [idLine_value pc ρ hd k1 ι _ l n v hline]
    exact h l n h1 h2 h3 h4 v hv ι hline

/-- **PROVED**: the put-back test holds at one sample iff at every sample (same `k₁`). -/
theorem mixedIdTest_indep (hd : pc.P.natDegree = 2) {N : ℕ} (s : PMSched pc.H N q) (ℓ : ℝ)
    (x x' : ℤ) (M M' k1 k2 k2' : ℕ) (u u' : Fin pc.H → ℕ) (t t'' r r' : Fin N → ℕ) :
    mixedIdTest pc ρ s ℓ x M k1 k2 u t t'' ↔ mixedIdTest pc ρ s ℓ x' M' k1 k2' u' r r' := by
  rw [mixedIdTest_iff pc ρ hd, mixedIdTest_iff pc ρ hd]

/-- **PROVED**: the strengthened pass set is `pass9PPQ` when `IdGapOK` holds and empty otherwise. -/
theorem pass9Plus_iff (hd : pc.P.natDegree = 2) {N : ℕ} (s : PMSched pc.H N q) (ℓ : ℝ)
    (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) :
    pass9Plus pc ρ s ℓ x M k1 k2 u t t' ↔
      pass9PPQ pc ρ s ℓ x M k1 k2 u t t' ∧ IdGapOK pc ρ ℓ k1 := by
  unfold pass9Plus
  rw [mixedIdTest_iff pc ρ hd]

end PMCQ

end

end H4P.HL.UR.DC.IntMCPQ

#print axioms H4P.HL.UR.DC.IntMCPQ.PMCQ.idLine_value
#print axioms H4P.HL.UR.DC.IntMCPQ.PMCQ.mixedIdTest_iff
#print axioms H4P.HL.UR.DC.IntMCPQ.PMCQ.mixedIdTest_indep
#print axioms H4P.HL.UR.DC.IntMCPQ.PMCQ.pass9Plus_iff
