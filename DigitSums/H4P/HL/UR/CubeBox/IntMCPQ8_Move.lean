import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ6_Slope
import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ8_Core
import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_Eq4Mode
import DigitSums.H4L.PQMH_MovePair

/-!
# App. G, `d = 2` pairs (IntMCPQ8): the draw move of `T3` at `ω ≠ 0` with offsets

The label contexts of the family are the public label contexts shifted by the offset:
`labC (k, ι) = P(k(· + ρ_ι))`, so

* `labC_fco`, **`labC_dlaw`**: the draw law (8) of the label `(k, ι)` at the corner `c` is the
  public draw law of the dilate `k` at the corner `c + ρ_ι`;
* `tsG_comp`: the moved distinguished mean of `P1(· + r)` at `z` is that of `P1` at `z + r`;
* **`tsG_moved`**: the moved distinguished mean of the family is the public `Tm` at the corner
  shifted by the offset of the moved step's label (the draw move itself is in IntMCPQ8_Move2).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPQ

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU H4.IntPQ H4.IntPQU H4L.PQMH

noncomputable section

namespace PMCQ8

variable (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ)

theorem labC_P (k : ℕ) (ι : Fin q → Bool) :
    (PMC.labC pc ρ k ι).P = (Pk pc.P k).comp (X + Polynomial.C (ρ ι)) := rfl

section gen

variable (b ν : ℕ) (pr : Prm) (bd : Bands) (Q : ℤ[X]) (r : ℤ)

theorem monos_comp (hh : Fin bd.H) :
    (⟨b, Q.comp (X + Polynomial.C r), pr, ν, bd⟩ : Ctx).monos hh = (⟨b, Q, pr, ν, bd⟩ : Ctx).monos hh := by
  simp only [Ctx.monos, Ctx.d, natDegree_comp, natDegree_X_add_C, mul_one] <;> rfl

theorem hasse_comp (n : ℕ) (c : ℤ) :
    (hasseDeriv n (derivative (Q.comp (X + Polynomial.C r)))).eval c =
      (hasseDeriv n (derivative Q)).eval (c + r) := by
  rw [derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul]
  exact IntMCPD.PPE.hasse_shift_eval _ n r c

theorem fco_comp (hh : Fin bd.H) (M p : ℕ) (c : ℤ) (α : (Fin bd.H → ℕ) × ℕ) :
    (⟨b, Q.comp (X + Polynomial.C r), pr, ν, bd⟩ : Ctx).fco hh M p c α =
      (⟨b, Q, pr, ν, bd⟩ : Ctx).fco hh M p (c + r) α := by
  simp only [Ctx.fco, hasse_comp]
  rfl

theorem dco_comp (hh : Fin bd.H) (α : (Fin bd.H → ℕ) × ℕ) :
    (⟨b, Q.comp (X + Polynomial.C r), pr, ν, bd⟩ : Ctx).dco hh α =
      (⟨b, Q, pr, ν, bd⟩ : Ctx).dco hh α := rfl

theorem G_comp (hh : Fin bd.H) :
    (⟨b, Q.comp (X + Polynomial.C r), pr, ν, bd⟩ : Ctx).G hh = (⟨b, Q, pr, ν, bd⟩ : Ctx).G hh := rfl

theorem dwt_comp (hh : Fin bd.H) (M p : ℕ) (c : ℤ) (t : ℕ) :
    (⟨b, Q.comp (X + Polynomial.C r), pr, ν, bd⟩ : Ctx).dwt hh M p c t =
      (⟨b, Q, pr, ν, bd⟩ : Ctx).dwt hh M p (c + r) t := by
  unfold Ctx.dwt
  rw [monos_comp]
  refine Finset.prod_congr rfl fun α _ => ?_
  rw [fco_comp b ν pr bd Q r hh M p c α, dco_comp b ν pr bd Q r hh α]

theorem dlaw_comp (hh : Fin bd.H) (M p : ℕ) (c : ℤ) :
    (⟨b, Q.comp (X + Polynomial.C r), pr, ν, bd⟩ : Ctx).dlaw hh M p c =
      (⟨b, Q, pr, ν, bd⟩ : Ctx).dlaw hh M p (c + r) := by
  funext t
  unfold Ctx.dlaw
  rw [G_comp b ν pr bd Q r hh, dwt_comp b ν pr bd Q r hh M p c t]
  refine congrArg _ (Finset.sum_congr rfl fun t'' _ => ?_)
  exact dwt_comp b ν pr bd Q r hh M p c t''

theorem G_any (P1 P2 : ℤ[X]) (hh : Fin bd.H) :
    (⟨b, P1, pr, ν, bd⟩ : Ctx).G hh = (⟨b, P2, pr, ν, bd⟩ : Ctx).G hh := rfl

end gen

theorem labC_G (k : ℕ) (ι : Fin q → Bool) (hh : Fin pc.base.H) :
    (PMC.labC pc ρ k ι).G hh = pc.base.G hh :=
  G_any pc.b pc.ν pc.pr pc.bd _ pc.P hh

theorem labC_dlaw_sum (hG : ∀ hh : Fin pc.base.H, 1 ≤ pc.base.G hh) (k : ℕ) (ι : Fin q → Bool)
    (hh : Fin pc.base.H) (M p : ℕ) (c : ℤ) :
    ∑ a ∈ Finset.range (pc.base.G hh), (PMC.labC pc ρ k ι).dlaw hh M p c a = 1 := by
  have h1 : 1 ≤ (PMC.labC pc ρ k ι).G hh := by rw [labC_G]; exact hG hh
  have := claim_eq9_dlaw_sum (PMC.labC pc ρ k ι) hh M p c h1
  rw [labC_G] at this
  exact this

/-- **PROVED**: the draw law of the label `(k, ι)` at `c` is the public one of `k` at `c + ρ_ι`. -/
theorem labC_dlaw (k : ℕ) (ι : Fin q → Bool) (hh : Fin pc.base.H) (M p : ℕ) (c : ℤ) :
    (PMC.labC pc ρ k ι).dlaw hh M p c = (pc.lab k).dlaw hh M p (c + ρ ι) :=
  dlaw_comp pc.b pc.ν pc.pr pc.bd (Pk pc.P k) (ρ ι) hh M p c

theorem tsG_comp (ct : Ctx) (π : ℕ → ℝ) (hh : Fin ct.H) (M : ℕ) (z : ℤ) (κ : ℝ) (Q : ℤ[X])
    (r : ℤ) :
    claimPQ_eq9_tsG ct π hh M z κ (Q.comp (X + Polynomial.C r)) =
      claimPQ_eq9_tsG ct π hh M (z + r) κ Q := by
  unfold claimPQ_eq9_tsG
  refine congrArg norm (Finset.sum_congr rfl fun t _ => ?_)
  rw [derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, eval_mul, eval_one,
    one_mul, eval_comp, eval_add, eval_X, eval_C]
  rw [show z - ct.q hh M * (t : ℤ) + r = z + r - ct.q hh M * (t : ℤ) by ring]

/-- **PROVED**: the moved distinguished mean of the family is the public `Tm` at the shifted
corner `c + ρ_ι` (the offset of the distinguished label drops out). -/
theorem tsG_moved (hd : pc.P.natDegree = 2) (k1 k2 : ℕ) (j : Bool) (ιL : Fin q → Bool)
    (hh : Fin pc.base.H) (M p : ℕ) (c z : ℤ) (m l : ℤ) :
    claimPQ_eq9_tsG pc.base ((PMC.labC pc ρ (kOf k1 k2 j) ιL).dlaw hh M p c) hh M z
      (((m * l : ℤ) : ℝ) / (pc.b : ℝ) ^ (Q2.B pc)) (PMC.labC pc ρ (kOf k1 k2 false) (lab0 q)).P =
      Tm pc (kOf k1 k2 j) hh M p (c + ρ ιL) (-(thq pc m l k1 hh M)) := by
  rw [labC_dlaw, labC_P, tsG_comp, show kOf k1 k2 false = k1 from rfl, tsG_eq pc hd]
  rfl

/-- the public pair schedule underlying a family schedule (dilate labels only). -/
def toPS {H N : ℕ} (s : PMSched H N q) : PSched H N := ⟨s.toSched, fun j => (s.lab j).1⟩

end PMCQ8

end

end H4P.HL.UR.DC.IntMCPQ

#print axioms H4P.HL.UR.DC.IntMCPQ.PMCQ8.labC_dlaw
#print axioms H4P.HL.UR.DC.IntMCPQ.PMCQ8.tsG_moved
