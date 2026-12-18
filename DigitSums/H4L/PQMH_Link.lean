import DigitSums.H4L.PQMH_Core

/-! # Q10117 / mixed_harm, step 5c: the Fejér harmonics are the phases of `claimPQ_eq5quad`. -/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4L.PQMH

open H4 H4.Int H4.IntP H4.IntPQ

noncomputable section

theorem link (pc : PCtx) (hK : 1 ≤ pc.K) (hh : Fin pc.base.H) (j : Bool) (p : ℕ)
    (uu : Fin pc.base.H → ℕ) (nn : Mon pc hh → ℤ) (m l r : ℤ) (k1 k2 M x : ℕ)
    (hk1 : k1 ∈ pc.kbox) (hk2 : k2 ∈ pc.kbox) :
    r * bphase pc hh j p uu nn m l k1 k2 M x =
      ((-(r * m * l) : ℤ) : ℝ) * 2 * (pc.P.leadingCoeff : ℝ) * (k1 : ℝ) ^ 2 *
          (pc.base.q hh M : ℝ) / (pc.b : ℝ) ^ Q2.B pc +
        ∑ α ∈ (pc.lab (kOf k1 k2 j)).monos hh,
          ((next pc hh (fun a => r * nn a) α : ℤ) : ℝ) *
            (pc.lab (kOf k1 k2 j)).fco hh M p
              ((x : ℤ) + ∑ i : Fin pc.base.H, (if i < hh then pc.base.q i M * (uu i : ℤ) else 0)) α := by
  have hmon := monos_lab pc (kOf k1 k2 j) (kbox_ne_zero pc hK (kOf_mem pc hk1 hk2 j)) hh
  have hs : ∑ α ∈ pc.base.monos hh, ((next pc hh (fun a => r * nn a) α : ℤ) : ℝ) *
      (pc.lab (kOf k1 k2 j)).fco hh M p
        ((x : ℤ) + ∑ i : Fin pc.base.H, (if i < hh then pc.base.q i M * (uu i : ℤ) else 0)) α =
      ∑ α : Mon pc hh, ((r * nn α : ℤ) : ℝ) * (pc.lab (kOf k1 k2 j)).fco hh M p
        ((x : ℤ) + ∑ i : Fin pc.base.H, (if i < hh then pc.base.q i M * (uu i : ℤ) else 0)) α.1 := by
    rw [← Finset.sum_coe_sort (pc.base.monos hh)]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp [next, α.2]
  have key : r * bphase pc hh j p uu nn m l k1 k2 M x =
      ((-(r * m * l) : ℤ) : ℝ) * 2 * (pc.P.leadingCoeff : ℝ) * (k1 : ℝ) ^ 2 *
          (pc.base.q hh M : ℝ) / (pc.b : ℝ) ^ Q2.B pc +
      ∑ α : Mon pc hh, ((r * nn α : ℤ) : ℝ) * (pc.lab (kOf k1 k2 j)).fco hh M p
        ((x : ℤ) + ∑ i : Fin pc.base.H, (if i < hh then pc.base.q i M * (uu i : ℤ) else 0)) α.1 := by
    unfold bphase thq nphase corner
    rw [mul_add, Finset.mul_sum]
    congr 1
    · push_cast
      ring
    · refine Finset.sum_congr rfl fun α _ => ?_
      push_cast
      ring
  rw [key, hmon]
  congr 1
  exact hs.symm

end

end H4L.PQMH
