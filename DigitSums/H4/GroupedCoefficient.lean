import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs

open Finset

namespace H4

/-- the coefficient of `x^{d-r-j0}` in `Σ_j g_j P_{r+j}` is `g_{j0} · C(d, r+j0) · lead(P)`
when `g_j = 0` for `j < j0`. -/
theorem grouped_top_coeff (P : Polynomial ℤ) (d r j0 J : ℕ) (hd : P.natDegree = d)
    (hrj : r + j0 ≤ d) (hJ : j0 ≤ J) (g : ℕ → ℝ) (hg : ∀ j < j0, g j = 0) :
    (∑ j ∈ Finset.range (J + 1),
        Polynomial.C (g j) * (Polynomial.hasseDeriv (r + j) P).map (Int.castRingHom ℝ)).coeff
          (d - r - j0)
      = g j0 * (d.choose (r + j0) : ℝ) * (P.leadingCoeff : ℝ) := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  have key : ∀ j, (Polynomial.C (g j) *
      (Polynomial.hasseDeriv (r + j) P).map (Int.castRingHom ℝ)).coeff (d - r - j0)
      = g j * (((d - r - j0 + (r + j)).choose (r + j) : ℕ) : ℝ)
          * (P.coeff (d - r - j0 + (r + j)) : ℝ) := by
    intro j
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.hasseDeriv_coeff]
    simp [mul_assoc]
  rw [Finset.sum_eq_single j0]
  · rw [key]
    have : d - r - j0 + (r + j0) = d := by omega
    rw [this, Polynomial.leadingCoeff, hd]
  · intro j _ hj
    rw [key]
    rcases lt_or_gt_of_ne hj with h | h
    · rw [hg j h]; simp
    · have : P.coeff (d - r - j0 + (r + j)) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [this]; simp
  · intro h
    exfalso; apply h
    rw [Finset.mem_range]; omega

/-- a nonzero integer combination of `b^{-D}`, `D ≤ Dmax`, has size at least `b^{-Dmax}`. -/
theorem grouped_lower (b : ℕ) (hb : 2 ≤ b) (S : Finset ℤ) (n : ℤ → ℤ) (Dmax : ℤ)
    (hS : ∀ D ∈ S, D ≤ Dmax) (hne : ∑ D ∈ S, (n D : ℝ) * (b : ℝ) ^ (-D) ≠ 0) :
    (b : ℝ) ^ (-Dmax) ≤ |∑ D ∈ S, (n D : ℝ) * (b : ℝ) ^ (-D)| := by
  have hb0 : (b : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have hbpos : (0 : ℝ) < (b : ℝ) ^ Dmax := zpow_pos (by
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb
    linarith) _
  set N : ℤ := ∑ D ∈ S, n D * (b : ℤ) ^ (Dmax - D).toNat with hN
  have hcast : ((b : ℝ) ^ Dmax) * ∑ D ∈ S, (n D : ℝ) * (b : ℝ) ^ (-D) = (N : ℝ) := by
    rw [hN, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun D hD => ?_
    have h1 : ((Dmax - D).toNat : ℤ) = Dmax - D := Int.toNat_of_nonneg (by linarith [hS D hD])
    rw [← zpow_natCast, h1]
    rw [mul_left_comm, ← zpow_add₀ hb0]
    congr 2
  have hNne : N ≠ 0 := by
    intro h0
    apply hne
    rw [h0] at hcast
    simp only [Int.cast_zero] at hcast
    rcases mul_eq_zero.mp hcast with h | h
    · exact absurd h hbpos.ne'
    · exact h
  have h1 : (1 : ℝ) ≤ |(N : ℝ)| := by
    have : (1 : ℤ) ≤ |N| := Int.one_le_abs hNne
    exact_mod_cast this
  rw [← hcast, abs_mul, abs_of_pos hbpos] at h1
  rw [zpow_neg]
  rw [inv_le_iff_one_le_mul₀ hbpos]
  linarith

theorem grouped_upper (b : ℕ) (hb : 2 ≤ b) (S : Finset ℤ) (n : ℤ → ℤ) (Dmin B : ℤ)
    (hS : ∀ D ∈ S, Dmin ≤ D) (hn : ∀ D ∈ S, |n D| ≤ B) :
    |∑ D ∈ S, (n D : ℝ) * (b : ℝ) ^ (-D)| ≤ S.card * B * (b : ℝ) ^ (-Dmin) := by
  have hb1 : (1 : ℝ) ≤ b := by
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  calc |∑ D ∈ S, (n D : ℝ) * (b : ℝ) ^ (-D)|
      ≤ ∑ D ∈ S, |(n D : ℝ) * (b : ℝ) ^ (-D)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ D ∈ S, (B : ℝ) * (b : ℝ) ^ (-Dmin) := by
        refine Finset.sum_le_sum fun D hD => ?_
        rw [abs_mul, abs_of_pos (zpow_pos (by linarith : (0:ℝ) < b) _)]
        have h1 : |(n D : ℝ)| ≤ B := by exact_mod_cast hn D hD
        have h2 : (b : ℝ) ^ (-D) ≤ (b : ℝ) ^ (-Dmin) :=
          zpow_le_zpow_right₀ hb1 (by linarith [hS D hD])
        exact mul_le_mul h1 h2 (zpow_pos (by linarith : (0:ℝ) < b) _).le
          ((abs_nonneg _).trans h1)
    _ = S.card * B * (b : ℝ) ^ (-Dmin) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

end H4
