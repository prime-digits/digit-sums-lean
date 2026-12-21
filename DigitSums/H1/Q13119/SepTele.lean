import Mathlib
import DigitSums.H1.SpecB7LargeBase
import DigitSums.H1.B7LargeBaseWire
import DigitSums.H1.B7FourierSplit
import DigitSums.H1.Q13119.SepElem

open Finset
open scoped BigOperators Classical

noncomputable section

namespace DigitSums.H1.Q13119NS.SepTele

open SpecB7LargeBase (e Phi digitAt)
open B7LargeBaseWire (norm_Phi_le_one)

/-- Telescoping: for factors of modulus at most one, `|∏ u - ∏ v| ≤ Σ |u_j - v_j|`. -/
theorem norm_prod_sub_prod_le (u v : ℕ → ℂ) (hu : ∀ j, ‖u j‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) (m : ℕ) :
    ‖∏ j ∈ range m, u j - ∏ j ∈ range m, v j‖ ≤ ∑ j ∈ range m, ‖u j - v j‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, prod_range_succ, sum_range_succ]
    have hprod : ‖∏ j ∈ range m, u j‖ ≤ 1 := by
      clear ih
      induction m with
      | zero => simp
      | succ m ih2 =>
        rw [prod_range_succ, norm_mul]
        calc ‖∏ j ∈ range m, u j‖ * ‖u m‖ ≤ 1 * 1 :=
              mul_le_mul ih2 (hu m) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    have e1 : (∏ j ∈ range m, u j) * u m - (∏ j ∈ range m, v j) * v m
        = (∏ j ∈ range m, u j) * (u m - v m) + ((∏ j ∈ range m, u j) - ∏ j ∈ range m, v j) * v m := by ring
    rw [e1]
    calc ‖(∏ j ∈ range m, u j) * (u m - v m) + ((∏ j ∈ range m, u j) - ∏ j ∈ range m, v j) * v m‖
        ≤ ‖(∏ j ∈ range m, u j) * (u m - v m)‖ + ‖((∏ j ∈ range m, u j) - ∏ j ∈ range m, v j) * v m‖ :=
          norm_add_le _ _
      _ ≤ ‖u m - v m‖ + ‖(∏ j ∈ range m, u j) - ∏ j ∈ range m, v j‖ := by
          rw [norm_mul, norm_mul]
          have h1 : ‖∏ j ∈ range m, u j‖ * ‖u m - v m‖ ≤ 1 * ‖u m - v m‖ :=
            mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
          have h2 : ‖(∏ j ∈ range m, u j) - ∏ j ∈ range m, v j‖ * ‖v m‖
              ≤ ‖(∏ j ∈ range m, u j) - ∏ j ∈ range m, v j‖ * 1 :=
            mul_le_mul_of_nonneg_left (hv m) (norm_nonneg _)
          linarith
      _ ≤ _ := by linarith

lemma norm_e_sub_e (x y : ℝ) : ‖e x - e y‖ ≤ 2 * Real.pi * |x - y| := by
  have h : e x - e y = e y * (Complex.exp (Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ)) - 1) := by
    unfold e
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast; ring
  rw [h, norm_mul]
  have hn : ‖e y‖ = 1 := B7FourierSplit.norm_spec_e y
  rw [hn, one_mul]
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (x - y))
  calc _ ≤ ‖(2 * Real.pi * (x - y) : ℝ)‖ := this
    _ = 2 * Real.pi * |x - y| := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]

/-- The digit kernel is Lipschitz: `|Φ_b(s) - Φ_b(t)| ≤ 2π b |s - t|`. -/
lemma norm_Phi_sub_le (b : ℕ) (hb : 1 ≤ b) (s t : ℝ) :
    ‖Phi b s - Phi b t‖ ≤ 2 * Real.pi * b * |s - t| := by
  unfold Phi
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have e1 : ((b : ℂ)⁻¹ * ∑ z ∈ range b, e ((z : ℝ) * s)) - (b : ℂ)⁻¹ * ∑ z ∈ range b, e ((z : ℝ) * t)
      = (b : ℂ)⁻¹ * ∑ z ∈ range b, (e ((z : ℝ) * s) - e ((z : ℝ) * t)) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  rw [e1, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum : ‖∑ z ∈ range b, (e ((z : ℝ) * s) - e ((z : ℝ) * t))‖
      ≤ ∑ z ∈ range b, 2 * Real.pi * b * |s - t| := by
    refine (norm_sum_le _ _).trans (sum_le_sum (fun z hz => ?_))
    have hz' : (z : ℝ) ≤ b := by exact_mod_cast (mem_range.mp hz).le
    calc ‖e ((z : ℝ) * s) - e ((z : ℝ) * t)‖ ≤ 2 * Real.pi * |(z : ℝ) * s - (z : ℝ) * t| :=
          norm_e_sub_e _ _
      _ = 2 * Real.pi * ((z : ℝ) * |s - t|) := by
          rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg z)]
      _ ≤ 2 * Real.pi * ((b : ℝ) * |s - t|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz' (abs_nonneg _)) (by positivity)
      _ = _ := by ring
  rw [sum_const, card_range, nsmul_eq_mul] at hsum
  calc (b : ℝ)⁻¹ * ‖∑ z ∈ range b, (e ((z : ℝ) * s) - e ((z : ℝ) * t))‖
      ≤ (b : ℝ)⁻¹ * ((b : ℝ) * (2 * Real.pi * b * |s - t|)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * Real.pi * b * |s - t| := by field_simp

lemma geom_le_pow (b : ℕ) (hb : 2 ≤ b) (m : ℕ) : ((∑ j ∈ range m, (b : ℝ) ^ j) + 1) ≤ (b : ℝ) ^ m := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    have : (1 : ℝ) ≤ (b : ℝ) ^ m := one_le_pow₀ (by linarith)
    nlinarith

/-- **Replacing `ξ` by `ξ'` on the bottom `m` digits** (the telescoping step of the proof of
`thm:separated-blocks`): `|∏_{j<m} Φ_b(α_j - b^j ξ) - ∏_{j<m} Φ_b(α_j - b^j ξ')| ≤ 2π b^{m+1} |ξ - ξ'|`. -/
theorem digitProd_replace (b : ℕ) (hb : 2 ≤ b) (α : ℕ → ℝ) (ξ ξ' : ℝ) (m : ℕ) :
    ‖∏ j ∈ range m, Phi b (α j - (b : ℝ) ^ j * ξ) - ∏ j ∈ range m, Phi b (α j - (b : ℝ) ^ j * ξ')‖
      ≤ 2 * Real.pi * (b : ℝ) ^ (m + 1) * |ξ - ξ'| := by
  have hb1 : 1 ≤ b := by omega
  have hb' : (0 : ℝ) < b := by positivity
  have hn := norm_prod_sub_prod_le (fun j => Phi b (α j - (b : ℝ) ^ j * ξ))
    (fun j => Phi b (α j - (b : ℝ) ^ j * ξ')) (fun j => norm_Phi_le_one b hb1 _)
    (fun j => norm_Phi_le_one b hb1 _) m
  refine hn.trans ?_
  have hterm : ∀ j ∈ range m, ‖Phi b (α j - (b : ℝ) ^ j * ξ) - Phi b (α j - (b : ℝ) ^ j * ξ')‖
      ≤ 2 * Real.pi * b * ((b : ℝ) ^ j * |ξ - ξ'|) := by
    intro j _
    refine (norm_Phi_sub_le b hb1 _ _).trans ?_
    have : |α j - (b : ℝ) ^ j * ξ - (α j - (b : ℝ) ^ j * ξ')| = (b : ℝ) ^ j * |ξ - ξ'| := by
      rw [show α j - (b : ℝ) ^ j * ξ - (α j - (b : ℝ) ^ j * ξ') = -((b : ℝ) ^ j * (ξ - ξ')) by ring,
        abs_neg, abs_mul, abs_of_nonneg (by positivity)]
    rw [this]
  refine (sum_le_sum hterm).trans ?_
  have hsum : ∑ i ∈ range m, 2 * Real.pi * (b : ℝ) * ((b : ℝ) ^ i * |ξ - ξ'|)
      = (2 * Real.pi * (b : ℝ) * |ξ - ξ'|) * ∑ i ∈ range m, (b : ℝ) ^ i := by
    rw [mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    ring
  rw [hsum]
  have hg := geom_le_pow b hb m
  have hS : ∑ i ∈ range m, (b : ℝ) ^ i ≤ (b : ℝ) ^ m := by linarith
  calc (2 * Real.pi * (b : ℝ) * |ξ - ξ'|) * ∑ i ∈ range m, (b : ℝ) ^ i
      ≤ (2 * Real.pi * (b : ℝ) * |ξ - ξ'|) * (b : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ = 2 * Real.pi * (b : ℝ) ^ (m + 1) * |ξ - ξ'| := by rw [pow_succ]; ring

/-- `Σ_{d ≤ D} 1/d = H_D ≤ 1 + log D`. -/
lemma sum_Icc_inv_le (D : ℕ) : ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / d ≤ 1 + Real.log D := by
  have hh : ∀ n : ℕ, ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / d = (harmonic n : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, harmonic_succ]
      push_cast
      ring
  rw [hh]
  exact harmonic_le_one_add_log D

/-- **The `log D` factor.**  Summing a per-frequency cost `(D/d) ε` over the `≤ c D/d` frequencies and the `d`
residues for each denominator `d ≤ D` costs `≤ c D² (1 + log D) ε`
(paper: `O_b(D²(log D) N^{-.4})`). -/
theorem harmonic_cost (D : ℕ) (c ε : ℝ) (hc : 0 ≤ c) (hε : 0 ≤ ε) :
    ∑ d ∈ Finset.Icc 1 D, (d : ℝ) * (c * D / d) * ((D / d) * ε) ≤ c * (D : ℝ) ^ 2 * (1 + Real.log D) * ε := by
  have h1 : ∀ d ∈ Finset.Icc 1 D, (d : ℝ) * (c * D / d) * ((D / d) * ε)
      = (c * (D : ℝ) ^ 2 * ε) * ((1 : ℝ) / d) := by
    intro d hd
    have hd0 : (d : ℝ) ≠ 0 := by
      have : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      exact_mod_cast (show d ≠ 0 by omega)
    field_simp
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  have hnn : 0 ≤ c * (D : ℝ) ^ 2 * ε := by positivity
  calc (c * (D : ℝ) ^ 2 * ε) * ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / d
      ≤ (c * (D : ℝ) ^ 2 * ε) * (1 + Real.log D) := mul_le_mul_of_nonneg_left (sum_Icc_inv_le D) hnn
    _ = _ := by ring

end DigitSums.H1.Q13119NS.SepTele
