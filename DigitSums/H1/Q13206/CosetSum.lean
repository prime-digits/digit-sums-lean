import Mathlib
import DigitSums.H1.Q13206.Claim21

/-!
# Q13206: Claim 2.1 applied to a coset sum (the link used in Step 2 of `thm:collective-level`)

For every weight `g` on `(ℤ/q²s)ˣ` and every bound `B` on all the character sums
`|∑_r g(r) ξ(r)| ≤ B`, the coset sum `∑_{r ≡ a (q)} g(r) e(rh/M)` is at most `√s · B` in modulus.
With `g(r) = ∑_{n≤y, n≡r (M)} f(n) e(nη)` and `B` the single-character bound of Claim 2.2 this is the
per-modulus bound `‖R_{f;q,a,y}‖_∞ ≪ N^{3/4+ε'} q^{-1/2}`.
-/

open Finset
open scoped BigOperators

noncomputable section

namespace DigitSums.H1.Q13206.CosetSum

open DigitSums.H1.Q13206.Claim21

variable (q s : ℕ) [NeZero q] [NeZero s]

theorem coset_sum_bound (h : ℤ) (a : ℕ) (g : (ZMod (q ^ 2 * s))ˣ → ℂ) (B : ℝ)
    (hB : ∀ ξ : DirichletCharacter ℂ (q ^ 2 * s),
      ‖∑ r : (ZMod (q ^ 2 * s))ˣ, g r * ξ (r : ZMod (q ^ 2 * s))‖ ≤ B) :
    ‖∑ r ∈ Aset q s a, g r * ZMod.stdAddChar ((h : ZMod (q ^ 2 * s)) * (r : ZMod (q ^ 2 * s)))‖ ≤
      Real.sqrt s * B := by
  classical
  set φ : ℂ := (Nat.totient (q ^ 2 * s) : ℂ) with hφ
  have hφ0 : φ ≠ 0 := by
    rw [hφ]; exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))).ne'
  have hφr : (0 : ℝ) < (Nat.totient (q ^ 2 * s) : ℝ) := by
    exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  -- the identity
  have hid : ∑ r ∈ Aset q s a, g r * ZMod.stdAddChar ((h : ZMod (q ^ 2 * s)) * (r : ZMod (q ^ 2 * s))) =
      φ⁻¹ * ∑ ξ : DirichletCharacter ℂ (q ^ 2 * s), fhat q s h a ξ *
        ∑ r : (ZMod (q ^ 2 * s))ˣ, g r * ξ (r : ZMod (q ^ 2 * s)) := by
    have h1 : ∀ r : (ZMod (q ^ 2 * s))ˣ,
        g r * (∑ ξ : DirichletCharacter ℂ (q ^ 2 * s), fhat q s h a ξ * ξ (r : ZMod (q ^ 2 * s))) =
        if r ∈ Aset q s a then
          φ * (g r * ZMod.stdAddChar ((h : ZMod (q ^ 2 * s)) * (r : ZMod (q ^ 2 * s)))) else 0 := by
      intro r
      rw [fhat_inversion]
      by_cases hr : r ∈ Aset q s a <;> simp [hr]; ring
    calc _ = φ⁻¹ * ∑ r : (ZMod (q ^ 2 * s))ˣ,
          g r * (∑ ξ : DirichletCharacter ℂ (q ^ 2 * s), fhat q s h a ξ * ξ (r : ZMod (q ^ 2 * s))) := by
          rw [Finset.sum_congr rfl (fun r _ => h1 r), ← Finset.sum_filter]
          · simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
            rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hφ0, one_mul]
      _ = _ := by
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun ξ _ => ?_)
          refine Finset.sum_congr rfl (fun r _ => ?_)
          ring
  rw [hid, norm_mul, norm_inv]
  have hφn : ‖φ‖ = (Nat.totient (q ^ 2 * s) : ℝ) := by
    rw [hφ]; simp
  rw [hφn]
  -- bound the character sum
  have hsum : ‖∑ ξ : DirichletCharacter ℂ (q ^ 2 * s), fhat q s h a ξ *
        ∑ r : (ZMod (q ^ 2 * s))ˣ, g r * ξ (r : ZMod (q ^ 2 * s))‖ ≤
      (∑ ξ : DirichletCharacter ℂ (q ^ 2 * s), ‖fhat q s h a ξ‖) * B := by
    calc _ ≤ ∑ ξ : DirichletCharacter ℂ (q ^ 2 * s),
          ‖fhat q s h a ξ * ∑ r : (ZMod (q ^ 2 * s))ˣ, g r * ξ (r : ZMod (q ^ 2 * s))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ ξ : DirichletCharacter ℂ (q ^ 2 * s), ‖fhat q s h a ξ‖ * B := by
          apply Finset.sum_le_sum
          intro ξ _
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hB ξ) (norm_nonneg _)
      _ = _ := by rw [Finset.sum_mul]
  have hl1 : ∑ ξ : DirichletCharacter ℂ (q ^ 2 * s), ‖fhat q s h a ξ‖ ≤
      (Nat.totient (q ^ 2 * s) : ℝ) * Real.sqrt s := by
    have := claim21_ii q s h a
    have h2 : (Nat.totient (q ^ 2 * s) : ℝ) ^ 2 * s =
        ((Nat.totient (q ^ 2 * s) : ℝ) * Real.sqrt s) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [h2] at this
    exact le_of_sq_le_sq (by simpa using this) (by positivity)
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 1)
  calc ((Nat.totient (q ^ 2 * s) : ℝ))⁻¹ * ‖∑ ξ : DirichletCharacter ℂ (q ^ 2 * s), fhat q s h a ξ *
        ∑ r : (ZMod (q ^ 2 * s))ˣ, g r * ξ (r : ZMod (q ^ 2 * s))‖
      ≤ ((Nat.totient (q ^ 2 * s) : ℝ))⁻¹ * (((Nat.totient (q ^ 2 * s) : ℝ) * Real.sqrt s) * B) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact le_trans hsum (mul_le_mul_of_nonneg_right hl1 hB0)
    _ = Real.sqrt s * B := by field_simp

end DigitSums.H1.Q13206.CosetSum
