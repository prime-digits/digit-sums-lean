import DigitSums.H4L.PQMH_Defs

/-! # Q10117 / mixed_harm, step 1: at `d = 2` the moved distinguished phase is linear in the draw. -/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4L.PQMH

open H4 H4.Int H4.IntP H4.IntPQ

noncomputable section

/-- the quadratic case of `dPk_shift` with explicit coefficients. -/
theorem dPk_shift_aux (a b c : ℤ) (k : ℕ) (z q t : ℤ) :
    (derivative (Pk (C a * X ^ 2 + C b * X + C c) k)).eval (z - q * t) =
      (derivative (Pk (C a * X ^ 2 + C b * X + C c) k)).eval z - 2 * a * (k : ℤ) ^ 2 * q * t := by
  simp [Pk, mul_pow, derivative_mul, derivative_pow, derivative_natCast]
  ring

/-- `P_{k}'(z - q a) = P_k'(z) - 2·lead·k²·q·a` for `deg P = 2`. -/
theorem dPk_shift (P : ℤ[X]) (hd : P.natDegree = 2) (k : ℕ) (z q a : ℤ) :
    (derivative (Pk P k)).eval (z - q * a) =
      (derivative (Pk P k)).eval z - 2 * P.leadingCoeff * (k : ℤ) ^ 2 * q * a := by
  have hP : P = C (P.coeff 2) * X ^ 2 + C (P.coeff 1) * X + C (P.coeff 0) := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow, hd]
    simp [Finset.sum_range_succ]
    ring
  have hl : P.leadingCoeff = P.coeff 2 := by rw [leadingCoeff, hd]
  have h := dPk_shift_aux (P.coeff 2) (P.coeff 1) (P.coeff 0) k z q a
  rw [← hP] at h
  rw [hl, h]

/-- the moved conditional mean of the distinguished phase depends only on the draw coefficient. -/
theorem tsG_eq (pc : PCtx) (hd : pc.P.natDegree = 2) (π : ℕ → ℝ) (hh : Fin pc.base.H) (M : ℕ)
    (z : ℤ) (m l : ℤ) (k1 : ℕ) :
    claimPQ_eq9_tsG pc.base π hh M z (((m * l : ℤ) : ℝ) / (pc.b : ℝ) ^ (Q2.B pc)) (Pk pc.P k1) =
      ‖∑ a ∈ Finset.range (pc.base.G hh), ((π a : ℝ) : ℂ) *
        Spec.e (-(thq pc m l k1 hh M) * (a : ℝ))‖ := by
  unfold claimPQ_eq9_tsG
  set κ : ℝ := ((m * l : ℤ) : ℝ) / (pc.b : ℝ) ^ (Q2.B pc) with hκ
  have key : ∀ a : ℕ, Spec.e (κ * (((derivative (Pk pc.P k1)).eval
      (z - pc.base.q hh M * (a : ℤ)) : ℤ) : ℝ)) =
      Spec.e (κ * (((derivative (Pk pc.P k1)).eval z : ℤ) : ℝ)) *
        Spec.e (-(thq pc m l k1 hh M) * (a : ℝ)) := by
    intro a
    rw [dPk_shift pc.P hd, ← H4.e_add]
    congr 1
    unfold thq
    rw [← hκ]
    push_cast
    ring
  have hs : ∑ a ∈ Finset.range (pc.base.G hh), ((π a : ℝ) : ℂ) *
      Spec.e (κ * (((derivative (Pk pc.P k1)).eval (z - pc.base.q hh M * (a : ℤ)) : ℤ) : ℝ)) =
      Spec.e (κ * (((derivative (Pk pc.P k1)).eval z : ℤ) : ℝ)) *
        ∑ a ∈ Finset.range (pc.base.G hh), ((π a : ℝ) : ℂ) *
          Spec.e (-(thq pc m l k1 hh M) * (a : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [key]; ring
  rw [hs, norm_mul, H4.norm_e, one_mul]

theorem Tm_nonneg (pc : PCtx) (kk : ℕ) (hh : Fin pc.base.H) (M p : ℕ) (c : ℤ) (β : ℝ) :
    0 ≤ Tm pc kk hh M p c β := norm_nonneg _

theorem Tm_le_one (pc : PCtx) (kk : ℕ) (hh : Fin pc.base.H) (M p : ℕ) (c : ℤ) (β : ℝ) :
    Tm pc kk hh M p c β ≤ 1 := by
  unfold Tm
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ t ∈ Finset.range (pc.base.G hh), ‖(((pc.lab kk).dlaw hh M p c t : ℝ) : ℂ) *
      Spec.e (β * (t : ℝ))‖ = (pc.lab kk).dlaw hh M p c t := by
    intro t _
    rw [norm_mul, Complex.norm_real, H4.norm_e, mul_one,
      Real.norm_of_nonneg ((pc.lab kk).dlaw_nonneg hh M p c t)]
  rw [Finset.sum_congr rfl h1]
  exact claimPQ_eq9_dlaw_sum pc kk hh M p c

end

end H4L.PQMH
