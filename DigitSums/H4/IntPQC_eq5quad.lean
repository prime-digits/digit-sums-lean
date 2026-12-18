import Mathlib
import DigitSums.H4.IntPairQuadSkeleton
import DigitSums.H4.IntPC_eq4
import DigitSums.H4.IntQC_eq5quad

/-!
# PR "Quadratics", pair case (Q8010b, claim `claimPQ_eq5quad`)

Route (PR l.66–70, pair case):
* `W = W₁(k₁) W₁(k₂)` is expanded into truncated pair modes (tent algebra of `IntPC_eq4`); every
  active slot at `d = 2` has `(r, j) = (2, 0)`, so a mode contributes only `k_i² M²` monomials;
* for fixed `(k₂, x)` and a pair mode, the full phase is a polynomial in `(k₁, M)` of degree
  `≤ 2` in each variable; the coefficient of `k₁² M` is `v·2c·b^{a_h-B}` (magnitude in
  `[X^{-.03}, X^{-.0255}]`) plus, for the label `j = 1`, the terms `n_α f_α` that carry `k₁² M`
  (the `x`-term and the `y`-term, `O(X^{-.78})`); W contributes nothing (`M` degree two);
* INT (3) on the box `(k₁, M) ∈ [K, 2K) × [X^{.05}, 2X^{.05}]` (`H4.Int.claim_eq5_box2`) then gives
  the saving `T = X^{τ₀}` for each mode; the Fourier mass `X^{O(10^{-k})}` is beaten for `k` large.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPQ

open H4.Int H4.IntP
open H4.IntQ (muQ BexQ)

noncomputable section

/-! ## A. Polynomial facts at degree 2 -/

theorem claimPQ_eq5quad_Pk_deg (P : ℤ[X]) (hd : P.natDegree = 2) (k : ℕ) :
    (Pk P k).natDegree ≤ 2 := by
  unfold Pk
  refine natDegree_comp_le.trans ?_
  have h3 : (C (k : ℤ) * X).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
  rw [hd]; omega

theorem claimPQ_eq5quad_Pk_coeff (P : ℤ[X]) (k n : ℕ) :
    (Pk P k).coeff n = P.coeff n * (k : ℤ) ^ n := by
  unfold Pk; rw [comp_C_mul_X_coeff]

theorem claimPQ_eq5quad_d0 (Q : ℤ[X]) (hQ : Q.natDegree ≤ 2) (z : ℤ) :
    (hasseDeriv 0 (derivative Q)).eval z = Q.coeff 1 + 2 * Q.coeff 2 * z := by
  rw [hasseDeriv_zero']
  have hdeg : (derivative Q).natDegree < 2 := by
    have := natDegree_derivative_le Q; omega
  rw [eval_eq_sum_range' hdeg, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, coeff_derivative, coeff_derivative]
  push_cast
  ring

theorem claimPQ_eq5quad_d1 (Q : ℤ[X]) (hQ : Q.natDegree ≤ 2) (z : ℤ) :
    (hasseDeriv 1 (derivative Q)).eval z = 2 * Q.coeff 2 := by
  rw [hasseDeriv_one']
  have hdeg : (derivative (derivative Q)).natDegree < 1 := by
    have h1 := natDegree_derivative_le (derivative Q)
    have h2 := natDegree_derivative_le Q
    omega
  rw [eval_eq_sum_range' hdeg]
  simp [coeff_derivative]
  ring

theorem claimPQ_eq5quad_h2 (Q : ℤ[X]) (hQ : Q.natDegree ≤ 2) (z : ℤ) :
    (hasseDeriv 2 Q).eval z = Q.coeff 2 := by
  have hdeg : (hasseDeriv 2 Q).natDegree < 1 := by
    have := natDegree_hasseDeriv_le Q 2; omega
  rw [eval_eq_sum_range' hdeg]
  simp [hasseDeriv_coeff]

/-! ## B. Slots and the label phases -/

theorem claimPQ_eq5quad_slot (pc : PCtx) (hd : pc.P.natDegree = 2) (τ : ℕ × ℕ × ℤ)
    (hτ : τ ∈ Q2.activeP pc) : τ.1 = 2 ∧ τ.2.1 = 0 := by
  have := pc.base.claim_eq4_mem_slots (Finset.mem_filter.mp hτ).1
  have hd' : pc.base.d = 2 := hd
  omega

theorem claimPQ_eq5quad_phi (pc : PCtx) (hd : pc.P.natDegree = 2) (k : ℕ) (τ : ℕ × ℕ × ℤ)
    (hτ : τ ∈ Q2.activeP pc) (x : ℤ) (M : ℕ) :
    (pc.lab k).phi τ x M
      = (k : ℝ) ^ 2 * (M : ℝ) ^ 2 * ((pc.P.coeff 2 : ℝ) / (pc.b : ℝ) ^ τ.2.2) := by
  obtain ⟨h1, h2⟩ := claimPQ_eq5quad_slot pc hd τ hτ
  have hh := claimPQ_eq5quad_h2 (Pk pc.P k) (claimPQ_eq5quad_Pk_deg pc.P hd k) x
  show (M : ℝ) ^ τ.1 * (((hasseDeriv (τ.1 + τ.2.1) (Pk pc.P k)).eval x : ℤ) : ℝ) /
    (pc.b : ℝ) ^ τ.2.2 = _
  rw [h1, h2, add_zero, hh, claimPQ_eq5quad_Pk_coeff]
  push_cast
  ring

/-! ## C. The tent coefficients `f_α` of a label at `d = 2` -/

theorem claimPQ_eq5quad_lab_d (pc : PCtx) (hd : pc.P.natDegree = 2) (k : ℕ) (hk : k ≠ 0) :
    (pc.lab k).d = 2 := by
  show (Pk pc.P k).natDegree = 2
  unfold Pk
  rw [natDegree_comp, hd, natDegree_C_mul_X _ (by exact_mod_cast hk)]

theorem claimPQ_eq5quad_monos (pc : PCtx) (hd : pc.P.natDegree = 2) (k : ℕ) (hk : k ≠ 0)
    (h : Fin pc.H) : (pc.lab k).monos h = pc.base.monos h := by
  have h1 := claimPQ_eq5quad_lab_d pc hd k hk
  have h2 : pc.base.d = 2 := hd
  unfold Ctx.monos
  rw [h1, h2]
  rfl

/-- `b^{a_h}/b^p`. -/
def claimPQ_eq5quad_r (pc : PCtx) (h p : ℕ) : ℝ := (pc.b : ℝ) ^ (pc.bd.a h) / (pc.b : ℝ) ^ p

/-- per-monomial coefficient of `k² M`. -/
def claimPQ_eq5quad_a0 (pc : PCtx) (h p : ℕ) (x : ℝ) (α : (Fin pc.H → ℕ) × ℕ) : ℝ :=
  if (∑ i, α.1 i) + α.2 = 0 then claimPQ_eq5quad_r pc h p * 2 * (pc.P.coeff 2 : ℝ) * x
  else if (∑ i, α.1 i) = 0 then
    claimPQ_eq5quad_r pc h p * 2 * (pc.P.coeff 2 : ℝ) * (pc.base.Q : ℝ)
  else 0

/-- per-monomial coefficient of `k² M²`. -/
def claimPQ_eq5quad_a1 (pc : PCtx) (h p : ℕ) (S : ℝ) (α : (Fin pc.H → ℕ) × ℕ) : ℝ :=
  if (∑ i, α.1 i) + α.2 = 0 then claimPQ_eq5quad_r pc h p * 2 * (pc.P.coeff 2 : ℝ) * S
  else if (∑ i, α.1 i) = 0 then 0
  else claimPQ_eq5quad_r pc h p * 2 * (pc.P.coeff 2 : ℝ) *
    ∏ i : Fin pc.H, ((pc.b : ℝ) ^ (pc.bd.a i)) ^ (α.1 i)

/-- per-monomial coefficient of `k M`. -/
def claimPQ_eq5quad_a2 (pc : PCtx) (h p : ℕ) (α : (Fin pc.H → ℕ) × ℕ) : ℝ :=
  if (∑ i, α.1 i) + α.2 = 0 then claimPQ_eq5quad_r pc h p * (pc.P.coeff 1 : ℝ) else 0

theorem claimPQ_eq5quad_fco (pc : PCtx) (hd : pc.P.natDegree = 2) (k : ℕ) (h : Fin pc.H)
    (M p : ℕ) (x S : ℤ) (α : (Fin pc.H → ℕ) × ℕ) (hα : α ∈ pc.base.monos h) :
    (pc.lab k).fco h M p (x + (M : ℤ) * S) α
      = (k : ℝ) ^ 2 * (M : ℝ) * claimPQ_eq5quad_a0 pc h p (x : ℝ) α
        + (k : ℝ) ^ 2 * (M : ℝ) ^ 2 * claimPQ_eq5quad_a1 pc h p (S : ℝ) α
        + (k : ℝ) * (M : ℝ) * claimPQ_eq5quad_a2 pc h p α := by
  have hs : (∑ i : Fin pc.H, α.1 i) + α.2 ≤ 1 := H4.IntQ.eq5quad_monos_mem pc.base hd h α hα
  have hle : ∀ i : Fin pc.H, α.1 i ≤ ∑ j : Fin pc.H, α.1 j := fun i =>
    Finset.single_le_sum (f := α.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hfac1 : ∏ i : Fin pc.H, (((α.1 i).factorial : ℕ) : ℝ) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    have : α.1 i ≤ 1 := by have := hle i; omega
    rcases (by omega : α.1 i = 0 ∨ α.1 i = 1) with h0 | h0 <;> rw [h0] <;> rfl
  have hfac2 : ((α.2.factorial : ℕ) : ℝ) = 1 := by
    rcases (by omega : α.2 = 0 ∨ α.2 = 1) with h0 | h0 <;> rw [h0] <;> rfl
  have hfacn : (((∑ i, α.1 i) + α.2).factorial : ℝ) = 1 := by
    rcases (by omega : (∑ i, α.1 i) + α.2 = 0 ∨ (∑ i, α.1 i) + α.2 = 1) with h0 | h0 <;>
      rw [h0] <;> rfl
  have hq : ∀ i : ℕ, ((pc.base.q i M : ℤ) : ℝ) = (pc.b : ℝ) ^ (pc.bd.a i) * (M : ℝ) := by
    intro i; simp [Ctx.q, PCtx.base]
  have hprod : ∏ i : Fin pc.H, ((pc.base.q i M : ℤ) : ℝ) ^ (α.1 i)
      = (∏ i : Fin pc.H, ((pc.b : ℝ) ^ (pc.bd.a i)) ^ (α.1 i)) * (M : ℝ) ^ (∑ i, α.1 i) := by
    simp_rw [hq, mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hdeg := claimPQ_eq5quad_Pk_deg pc.P hd k
  have hc2 := claimPQ_eq5quad_Pk_coeff pc.P k 2
  have hc1 := claimPQ_eq5quad_Pk_coeff pc.P k 1
  show ((pc.base.q h M : ℤ) : ℝ) *
      (((hasseDeriv ((∑ i, α.1 i) + α.2) (derivative (Pk pc.P k))).eval (x + (M : ℤ) * S) : ℤ)
        : ℝ) *
      ((((∑ i, α.1 i) + α.2).factorial : ℝ) /
        ((∏ i : Fin pc.H, (((α.1 i).factorial : ℕ) : ℝ)) * ((α.2.factorial : ℕ) : ℝ))) *
      (∏ i : Fin pc.H, ((pc.base.q i M : ℤ) : ℝ) ^ (α.1 i)) * ((pc.base.Q : ℕ) : ℝ) ^ α.2 /
      (pc.b : ℝ) ^ p = _
  rw [hfac1, hfac2, hfacn, hprod, hq]
  unfold claimPQ_eq5quad_a0 claimPQ_eq5quad_a1 claimPQ_eq5quad_a2 claimPQ_eq5quad_r
  by_cases h0 : (∑ i, α.1 i) + α.2 = 0
  · have hA : (∑ i, α.1 i) = 0 := by omega
    have hB : α.2 = 0 := by omega
    have hall : ∀ i, α.1 i = 0 := fun i => by have := hle i; omega
    have hpi : ∏ i : Fin pc.H, ((pc.b : ℝ) ^ (pc.bd.a i)) ^ (α.1 i) = 1 :=
      Finset.prod_eq_one fun i _ => by rw [hall i, pow_zero]
    rw [if_pos h0, if_pos h0, if_pos h0, h0, claimPQ_eq5quad_d0 _ hdeg, hpi, hA, hB, hc1, hc2]
    push_cast
    field_simp
    ring
  · have h1 : (∑ i, α.1 i) + α.2 = 1 := by omega
    rw [if_neg h0, if_neg h0, if_neg h0, h1, claimPQ_eq5quad_d1 _ hdeg, hc2]
    by_cases hA : (∑ i, α.1 i) = 0
    · have hB : α.2 = 1 := by omega
      have hall : ∀ i, α.1 i = 0 := fun i => by have := hle i; omega
      have hpi : ∏ i : Fin pc.H, ((pc.b : ℝ) ^ (pc.bd.a i)) ^ (α.1 i) = 1 :=
        Finset.prod_eq_one fun i _ => by rw [hall i, pow_zero]
      rw [if_pos hA, if_pos hA, hpi, hA, hB]
      push_cast
      field_simp
      ring
    · have hA1 : (∑ i, α.1 i) = 1 := by omega
      have hB : α.2 = 0 := by omega
      rw [if_neg hA, if_neg hA, hA1, hB]
      push_cast
      field_simp
      ring

/-! ## D. INT (3) on the box `(k₁, M)` -/

/-- the phase polynomial in `(k₁, M)`. -/
def claimPQ_eq5quad_E (A21 A22 A02 A11 A01 : ℝ) (k M : ℝ) : ℝ :=
  A21 * k ^ 2 * M + A22 * k ^ 2 * M ^ 2 + A02 * M ^ 2 + A11 * k * M + A01 * M

theorem claimPQ_eq5quad_box : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
    ∀ (K p q : ℕ) (T : ℝ) (A21 A22 A02 A11 A01 : ℝ),
      2 ≤ T → C * T ^ κ ≤ K → C * T ^ κ ≤ ((q + 1 - p : ℕ) : ℝ) →
      (p : ℝ) ≤ 2 * ((q + 1 - p : ℕ) : ℝ) →
      ((K : ℝ) * ((q + 1 - p : ℕ) : ℝ)) / T ≤
        ‖∑ k1 ∈ Finset.Ico K (2 * K), ∑ M ∈ Finset.Icc p q,
          Spec.e (claimPQ_eq5quad_E A21 A22 A02 A11 A01 k1 M)‖ →
      ∃ Q : ℕ, 1 ≤ Q ∧ (Q : ℝ) ≤ C * T ^ κ ∧
        dist1 (Q * A21) ≤ C * T ^ κ * (((K : ℝ) ^ 2)⁻¹ * (((q + 1 - p : ℕ) : ℝ) ^ 1)⁻¹) := by
  obtain ⟨C, κ, hC, hκ, H⟩ := H4.Int.claim_eq5_box2 2
  refine ⟨C, κ, hC, hκ, ?_⟩
  intro K p q T A21 A22 A02 A11 A01 hT hK hL hp hS
  let cf : ℕ → ℕ → ℝ := fun i l =>
    if i = 2 ∧ l = 1 then A21 else if i = 2 ∧ l = 2 then A22
    else if i = 1 ∧ l = 1 then 2 * K * A21 + A11 else if i = 1 ∧ l = 2 then 2 * K * A22
    else if i = 0 ∧ l = 1 then (K : ℝ) ^ 2 * A21 + K * A11 + A01
    else if i = 0 ∧ l = 2 then (K : ℝ) ^ 2 * A22 + A02 else 0
  have hsum : ∑ k1 ∈ Finset.Ico K (2 * K), ∑ M ∈ Finset.Icc p q,
          Spec.e (claimPQ_eq5quad_E A21 A22 A02 A11 A01 k1 M)
      = ∑ x ∈ Finset.range K, ∑ M ∈ Finset.Icc p q,
          Spec.e (∑ i ∈ Finset.range (2 + 1), ∑ l ∈ Finset.range (2 + 1),
            cf i l * (x : ℝ) ^ i * (M : ℝ) ^ l) := by
    rw [Finset.sum_Ico_eq_sum_range, show 2 * K - K = K by omega]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => ?_
    congr 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, cf, claimPQ_eq5quad_E]
    norm_num
    push_cast
    ring
  rw [hsum] at hS
  have := H K p q T cf hT hK hL hp hS 2 1 le_rfl (by norm_num) one_ne_zero
  simpa [cf] using this

theorem claimPQ_eq5quad_dist1 (y : ℝ) (hy : |y| ≤ 1 / 4) : dist1 y = |y| := by
  have hb := abs_le.1 hy
  unfold H4.dist1
  have : round y = 0 := by
    rw [round_eq, Int.floor_eq_zero_iff]
    constructor <;> linarith
  rw [this]; simp

/-- the contradiction with (3): the box sum saves `T`. -/
theorem claimPQ_eq5quad_mode (C κ : ℝ) (hC : 0 < C) (hκ : 0 < κ)
    (Hbox : ∀ (K p q : ℕ) (T : ℝ) (A21 A22 A02 A11 A01 : ℝ),
      2 ≤ T → C * T ^ κ ≤ K → C * T ^ κ ≤ ((q + 1 - p : ℕ) : ℝ) →
      (p : ℝ) ≤ 2 * ((q + 1 - p : ℕ) : ℝ) →
      ((K : ℝ) * ((q + 1 - p : ℕ) : ℝ)) / T ≤
        ‖∑ k1 ∈ Finset.Ico K (2 * K), ∑ M ∈ Finset.Icc p q,
          Spec.e (claimPQ_eq5quad_E A21 A22 A02 A11 A01 k1 M)‖ →
      ∃ Q : ℕ, 1 ≤ Q ∧ (Q : ℝ) ≤ C * T ^ κ ∧
        dist1 (Q * A21) ≤ C * T ^ κ * (((K : ℝ) ^ 2)⁻¹ * (((q + 1 - p : ℕ) : ℝ) ^ 1)⁻¹))
    (K p q : ℕ) (T lo : ℝ) (A21 A22 A02 A11 A01 : ℝ) (hT : 2 ≤ T) (hK1 : 1 ≤ K)
    (hK : C * T ^ κ ≤ K) (hL : C * T ^ κ ≤ ((q + 1 - p : ℕ) : ℝ))
    (hp : (p : ℝ) ≤ 2 * ((q + 1 - p : ℕ) : ℝ))
    (hlo : lo ≤ |A21|) (hup : 4 * (C * T ^ κ) * |A21| ≤ 1)
    (hsm : C * T ^ κ * (((q + 1 - p : ℕ) : ℝ))⁻¹ < lo) :
    ‖∑ k1 ∈ Finset.Ico K (2 * K), ∑ M ∈ Finset.Icc p q,
        Spec.e (claimPQ_eq5quad_E A21 A22 A02 A11 A01 k1 M)‖
      ≤ ((K : ℝ) * ((q + 1 - p : ℕ) : ℝ)) / T := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨Q, hQ1, hQ, hd⟩ := Hbox K p q T A21 A22 A02 A11 A01 hT hK hL hp hlt.le
  have hQ1r : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
  have hCT : 0 < C * T ^ κ := by
    have : 0 < T := by linarith
    positivity
  have hQA : |(Q : ℝ) * A21| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ Q)]
    have : (Q : ℝ) * |A21| ≤ C * T ^ κ * |A21| :=
      mul_le_mul_of_nonneg_right hQ (abs_nonneg _)
    linarith
  rw [claimPQ_eq5quad_dist1 _ hQA, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ Q)] at hd
  have hK2 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    nlinarith
  have hL0 : 0 < ((q + 1 - p : ℕ) : ℝ) := lt_of_lt_of_le hCT hL
  have h1 : (Q : ℝ) * |A21| ≥ |A21| := by nlinarith [abs_nonneg A21]
  have h2 : C * T ^ κ * (((K : ℝ) ^ 2)⁻¹ * (((q + 1 - p : ℕ) : ℝ) ^ 1)⁻¹)
      ≤ C * T ^ κ * (((q + 1 - p : ℕ) : ℝ))⁻¹ := by
    rw [pow_one]
    apply mul_le_mul_of_nonneg_left _ hCT.le
    have : ((K : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK2
    have h3 : 0 ≤ (((q + 1 - p : ℕ) : ℝ))⁻¹ := by positivity
    nlinarith
  linarith

/-! ## E. The pair weight and its truncated Fourier expansion -/

/-- tent widths (`w = 1`). -/
def claimPQ_eq5quad_sg (pc : PCtx) : Q2.activeP pc → ℝ := fun τ => 1 * pc.base.sig τ.1

/-- slot values of label `k`. -/
def claimPQ_eq5quad_ph (pc : PCtx) (k : ℕ) (x : ℤ) (M : ℕ) : Q2.activeP pc → ℝ :=
  fun τ => (pc.lab k).phi τ.1 x M

theorem claimPQ_eq5quad_sg_pos (pc : PCtx) (hb : 2 ≤ pc.b) (τ : Q2.activeP pc) :
    0 < claimPQ_eq5quad_sg pc τ :=
  mul_pos one_pos (pc.base.claim_eq4_sig_pos hb τ.1)

theorem claimPQ_eq5quad_W_split (pc : PCtx) (x : ℤ) (M k1 k2 : ℕ) :
    Q2.W pc 1 x M k1 k2 =
      (∏ τ : Q2.activeP pc, ptent (claimPQ_eq5quad_sg pc τ) (claimPQ_eq5quad_ph pc k1 x M τ)) *
      ∏ τ : Q2.activeP pc, ptent (claimPQ_eq5quad_sg pc τ) (claimPQ_eq5quad_ph pc k2 x M τ) := by
  unfold Q2.W
  rw [← Finset.prod_coe_sort (Q2.activeP pc), Finset.prod_mul_distrib]
  rfl

theorem claimPQ_eq5quad_Z_one_le (pc : PCtx) (hb : 2 ≤ pc.b) : 1 ≤ Q2.Z pc 1 := by
  set σ := claimPQ_eq5quad_sg pc with hσ
  set f : (Q2.activeP pc → ℤ) → ℝ := fun n =>
    if Q2.zeroModeP pc n then claimP_eq4_c σ n else 0 with hf
  have hs : Summable f := claimP_eq4_Zsummable _ (claimPQ_eq5quad_sg_pos pc hb) _
  have hf0 : ∀ n, 0 ≤ f n := fun n => by
    simp only [hf]; split_ifs
    · exact claimP_eq4_c_nonneg _ _
    · exact le_rfl
  have hsn : Summable (fun n => ‖f n‖) := by
    refine hs.congr fun n => ?_
    rw [Real.norm_of_nonneg (hf0 n)]
  have hmul := tsum_mul_tsum_of_summable_norm hsn hsn
  have hZ : Q2.Z pc 1 = (∑' n, f n) * ∑' n, f n := by
    rw [hmul]
    unfold Q2.Z
    refine tsum_congr fun n => ?_
    simp only [hf, claimP_eq4_c, hσ, claimPQ_eq5quad_sg]
    by_cases h1 : Q2.zeroModeP pc n.1 <;> by_cases h2 : Q2.zeroModeP pc n.2 <;> simp [h1, h2]
  have h0 : Q2.zeroModeP pc (fun _ => 0) := by
    intro r j
    simp
  have h1 : 1 ≤ ∑' n, f n := by
    have := hs.le_tsum (fun _ : Q2.activeP pc => (0 : ℤ)) (fun n _ => hf0 n)
    refine le_trans (le_of_eq ?_) this
    simp only [hf]
    rw [if_pos h0]
    simp [claimP_eq4_c, ptentCoeff]
  rw [hZ]; nlinarith

theorem claimPQ_eq5quad_Mset_nonempty (ct : Ctx) (hb : 2 ≤ ct.b) :
    (H4.IntQ.C2.Mset ct).Nonempty := by
  unfold H4.IntQ.C2.Mset
  rw [Finset.nonempty_Icc]
  have hmu : 0 ≤ muQ := by
    unfold muQ; norm_num
  have hy : 1 ≤ ct.Xr ^ muQ := Real.one_le_rpow (ct.claim_eq4_Xr_ge_one hb) hmu
  apply Nat.le_floor
  have := Nat.ceil_lt_add_one (show 0 ≤ ct.Xr ^ muQ by linarith)
  linarith

theorem claimPQ_eq5quad_kbox_card (pc : PCtx) : pc.kbox.card = pc.K := by
  unfold PCtx.kbox; rw [Nat.card_Ico]; omega

theorem claimPQ_eq5quad_Wpair (pc : PCtx) (hb : 2 ≤ pc.b)
    (hσ : ∀ τ, claimPQ_eq5quad_sg pc τ ≤ 1 / 2) (N : ℕ) (k1 k2 : ℕ) (x : ℤ) (M : ℕ) :
    ‖((Q2.W pc 1 x M k1 k2 : ℝ) : ℂ) -
        (∑ n ∈ claimP_eq4_box N, (claimP_eq4_c (claimPQ_eq5quad_sg pc) n : ℂ) *
          Spec.e (∑ τ, (n τ : ℝ) * claimPQ_eq5quad_ph pc k1 x M τ)) *
        (∑ n ∈ claimP_eq4_box N, (claimP_eq4_c (claimPQ_eq5quad_sg pc) n : ℂ) *
          Spec.e (∑ τ, (n τ : ℝ) * claimPQ_eq5quad_ph pc k2 x M τ))‖
      ≤ 2 * claimP_eq4_mass (claimPQ_eq5quad_sg pc) *
        (claimP_eq4_mass (claimPQ_eq5quad_sg pc) -
          claimP_eq4_tmass (claimPQ_eq5quad_sg pc) N) := by
  set σ := claimPQ_eq5quad_sg pc with hσdef
  have hσ0 : ∀ τ, 0 < σ τ := claimPQ_eq5quad_sg_pos pc hb
  set mass := claimP_eq4_mass σ
  set tm := claimP_eq4_tmass σ N
  have htm_le : tm ≤ mass := claimP_eq4_tmass_le σ hσ0 hσ N
  have htm0 : 0 ≤ tm := claimP_eq4_tmass_nonneg σ N
  set T1 := ∑ n ∈ claimP_eq4_box N, (claimP_eq4_c σ n : ℂ) *
    Spec.e (∑ τ, (n τ : ℝ) * claimPQ_eq5quad_ph pc k1 x M τ)
  set T2 := ∑ n ∈ claimP_eq4_box N, (claimP_eq4_c σ n : ℂ) *
    Spec.e (∑ τ, (n τ : ℝ) * claimPQ_eq5quad_ph pc k2 x M τ)
  have hT1 : ‖T1‖ ≤ tm := claimP_eq4_Tnorm σ _ hσ0 hσ N
  rw [claimPQ_eq5quad_W_split, Complex.ofReal_mul]
  set A1 : ℂ := (((∏ τ : Q2.activeP pc, ptent (σ τ) (claimPQ_eq5quad_ph pc k1 x M τ) : ℝ)) : ℂ)
  set A2 : ℂ := (((∏ τ : Q2.activeP pc, ptent (σ τ) (claimPQ_eq5quad_ph pc k2 x M τ) : ℝ)) : ℂ)
  have h1 : ‖A1 - T1‖ ≤ mass - tm := claimP_eq4_trunc σ _ hσ0 hσ N
  have h2 : ‖A2 - T2‖ ≤ mass - tm := claimP_eq4_trunc σ _ hσ0 hσ N
  have hε0 : 0 ≤ mass - tm := by linarith
  have hT2 : ‖T2‖ ≤ tm := claimP_eq4_Tnorm σ _ hσ0 hσ N
  have hA2 : ‖A2‖ ≤ mass := by
    have := norm_sub_norm_le A2 T2
    linarith
  have e1 : A1 * A2 - T1 * T2 = (A1 - T1) * A2 + T1 * (A2 - T2) := by ring
  rw [e1]
  calc ‖(A1 - T1) * A2 + T1 * (A2 - T2)‖
      ≤ ‖A1 - T1‖ * ‖A2‖ + ‖T1‖ * ‖A2 - T2‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
    _ ≤ (mass - tm) * mass + mass * (mass - tm) :=
        add_le_add (mul_le_mul h1 hA2 (norm_nonneg _) hε0)
          (mul_le_mul (hT1.trans htm_le) h2 (norm_nonneg _) (htm0.trans htm_le))
    _ = 2 * mass * (mass - tm) := by ring

theorem claimPQ_eq5quad_norm4 {α β γ δ : Type*} (A : Finset α) (B : Finset β)
    (Cs : Finset γ) (D : Finset δ) (f : α → β → γ → δ → ℂ) (ε : ℝ)
    (h : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ Cs, ∀ d ∈ D, ‖f a b c d‖ ≤ ε) :
    ‖∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ Cs, ∑ d ∈ D, f a b c d‖
      ≤ A.card * (B.card * (Cs.card * (D.card * ε))) := by
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun a ha => ?_
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun b hb => ?_
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun c hc => ?_
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun d hd => h a ha b hb c hc d hd

theorem claimPQ_eq5quad_swap {α β γ δ : Type*} (A : Finset α) (B : Finset β)
    (Cs : Finset γ) (D : Finset δ) (f : α → β → γ → δ → ℂ) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ Cs, ∑ d ∈ D, f a b c d
      = ∑ c ∈ Cs, ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, f a b c d := by
  calc _ = ∑ a ∈ A, ∑ c ∈ Cs, ∑ b ∈ B, ∑ d ∈ D, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c ∈ Cs, ∑ a ∈ A, ∑ b ∈ B, ∑ d ∈ D, f a b c d := Finset.sum_comm
    _ = ∑ c ∈ Cs, ∑ a ∈ A, ∑ d ∈ D, ∑ b ∈ B, f a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c ∈ Cs, ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, f a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_comm

set_option maxHeartbeats 4000000 in
/-- the per-scale bound from the per-mode bound on the box `(k₁, M)`. -/
theorem claimPQ_eq5quad_core (pc : PCtx) (hb : 2 ≤ pc.b)
    (hσ : ∀ τ, claimPQ_eq5quad_sg pc τ ≤ 1 / 2) (hK : 0 < pc.K) (T : ℝ) (hT : 0 < T)
    (ψ : ℕ → ℕ → ℕ → ℕ → ℝ)
    (hmode : ∀ k2 ∈ pc.kbox, ∀ x ∈ Finset.range pc.xN, ∀ n n' : Q2.activeP pc → ℤ,
      ‖∑ k1 ∈ pc.kbox, ∑ M ∈ Q2.Mset pc,
          Spec.e (∑ τ, (n τ : ℝ) * claimPQ_eq5quad_ph pc k1 x M τ +
            ∑ τ, (n' τ : ℝ) * claimPQ_eq5quad_ph pc k2 x M τ + ψ k1 k2 x M)‖
        ≤ (pc.K : ℝ) * (Q2.Mset pc).card / T) :
    ‖∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ Q2.Mset pc,
        ((Q2.jw pc x M k1 k2 : ℝ) : ℂ) * Spec.e (ψ k1 k2 x M)‖
      ≤ claimP_eq4_mass (claimPQ_eq5quad_sg pc) ^ 2 / T := by
  set σ := claimPQ_eq5quad_sg pc with hσdef
  have hσ0 : ∀ τ, 0 < σ τ := claimPQ_eq5quad_sg_pos pc hb
  set mass := claimP_eq4_mass σ with hmass
  have hm0 : 0 ≤ mass := Finset.prod_nonneg fun τ _ => (inv_pos.mpr (hσ0 τ)).le
  have hZ1 : 1 ≤ Q2.Z pc 1 := claimPQ_eq5quad_Z_one_le pc hb
  set Z := Q2.Z pc 1 with hZ
  set Ms := Q2.Mset pc with hMs
  set Mc : ℝ := (Ms.card : ℝ) with hMc
  have hMpos : 0 < Mc := by
    have := claimPQ_eq5quad_Mset_nonempty pc.base hb
    have : 0 < Ms.card := Finset.card_pos.2 this
    rw [hMc]; exact_mod_cast this
  have hxN : 0 < (pc.xN : ℝ) := by
    have : 0 < pc.xN := by
      unfold PCtx.xN PCtx.Xn
      have : 0 < pc.b ^ pc.ν := pow_pos (by omega) _
      positivity
    exact_mod_cast this
  have hKr : 0 < (pc.K : ℝ) := by exact_mod_cast hK
  set Nn : ℝ := (pc.xN : ℝ) * Mc * (pc.K : ℝ) ^ 2 with hNn
  have hNn0 : 0 < Nn := by positivity
  have hkc : (pc.kbox.card : ℝ) = pc.K := by rw [claimPQ_eq5quad_kbox_card]
  have hjw : ∀ x ∈ Finset.range pc.xN, ∀ M k1 k2,
      Q2.jw pc x M k1 k2 = Q2.W pc 1 x M k1 k2 / Z / Nn := by
    intro x hx M k1 k2
    unfold Q2.jw Q2.Wext
    rw [if_pos ⟨by positivity, by exact_mod_cast Finset.mem_range.1 hx⟩]
  set S := ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ Ms,
        ((Q2.jw pc x M k1 k2 : ℝ) : ℂ) * Spec.e (ψ k1 k2 x M) with hS
  have key : ∀ N : ℕ, ‖S‖ ≤ mass ^ 2 / T + 2 * mass * (mass - claimP_eq4_tmass σ N) := by
    intro N
    set tm := claimP_eq4_tmass σ N with htm
    have htm_le : tm ≤ mass := claimP_eq4_tmass_le σ hσ0 hσ N
    have htm0 : 0 ≤ tm := claimP_eq4_tmass_nonneg σ N
    set T1 : ℕ → ℤ → ℕ → ℂ := fun k x M => ∑ n ∈ claimP_eq4_box N,
      (claimP_eq4_c σ n : ℂ) * Spec.e (∑ τ, (n τ : ℝ) * claimPQ_eq5quad_ph pc k x M τ) with hT1
    set c0 : ℝ := 1 / Z / Nn with hc0
    have hc00 : 0 ≤ c0 := by positivity
    set G := ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ Ms,
        (c0 : ℂ) * (T1 k1 x M * T1 k2 x M) * Spec.e (ψ k1 k2 x M) with hG
    -- the truncation error
    have hdiff : ‖S - G‖ ≤ 2 * mass * (mass - tm) := by
      have e : S - G = ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ Ms,
          ((((Q2.jw pc x M k1 k2 : ℝ) : ℂ) * Spec.e (ψ k1 k2 x M)) -
            (c0 : ℂ) * (T1 k1 x M * T1 k2 x M) * Spec.e (ψ k1 k2 x M)) := by
        simp only [hS, hG, ← Finset.sum_sub_distrib]
      rw [e]
      have hb4 := claimPQ_eq5quad_norm4 pc.kbox pc.kbox (Finset.range pc.xN) Ms
        (fun k1 k2 x M => ((((Q2.jw pc x M k1 k2 : ℝ) : ℂ) * Spec.e (ψ k1 k2 x M)) -
            (c0 : ℂ) * (T1 k1 x M * T1 k2 x M) * Spec.e (ψ k1 k2 x M)))
        (c0 * (2 * mass * (mass - tm))) (by
          intro k1 _ k2 _ x hx M _
          rw [hjw x hx M k1 k2]
          have e2 : (((Q2.W pc 1 x M k1 k2 / Z / Nn : ℝ) : ℂ) * Spec.e (ψ k1 k2 x M)) -
              (c0 : ℂ) * (T1 k1 x M * T1 k2 x M) * Spec.e (ψ k1 k2 x M)
              = (c0 : ℂ) * ((((Q2.W pc 1 x M k1 k2 : ℝ) : ℂ) - T1 k1 x M * T1 k2 x M) *
                  Spec.e (ψ k1 k2 x M)) := by
            rw [hc0]; push_cast; ring
          rw [e2, norm_mul, norm_mul, H4.norm_e_eq_one, mul_one, Complex.norm_real,
            Real.norm_of_nonneg hc00]
          exact mul_le_mul_of_nonneg_left
            (claimPQ_eq5quad_Wpair pc hb hσ N k1 k2 x M) hc00)
      refine hb4.trans ?_
      rw [hkc, Finset.card_range]
      have hZ0 : Z ≠ 0 := by positivity
      have hN0 : Nn ≠ 0 := hNn0.ne'
      have e3 : (pc.K : ℝ) * ((pc.K : ℝ) * ((pc.xN : ℝ) * (Mc * (c0 * (2 * mass * (mass - tm))))))
          = 2 * mass * (mass - tm) / Z := by
        rw [hc0]
        have : (pc.K : ℝ) * ((pc.K : ℝ) * ((pc.xN : ℝ) * Mc)) = Nn := by rw [hNn]; ring
        field_simp
        rw [← this]
        ring
      rw [e3]
      exact div_le_self (by nlinarith) hZ1
    -- the expanded sum
    have hGb : ‖G‖ ≤ mass ^ 2 / T := by
      have hre : G = ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ k1 ∈ pc.kbox, ∑ M ∈ Ms,
          (c0 : ℂ) * (T1 k1 x M * T1 k2 x M) * Spec.e (ψ k1 k2 x M) := by
        rw [hG, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k2 _ => ?_
        rw [Finset.sum_comm]
      have hin : ∀ k2 ∈ pc.kbox, ∀ x ∈ Finset.range pc.xN,
          ‖∑ k1 ∈ pc.kbox, ∑ M ∈ Ms,
            (c0 : ℂ) * (T1 k1 x M * T1 k2 x M) * Spec.e (ψ k1 k2 x M)‖
            ≤ c0 * (tm ^ 2 * ((pc.K : ℝ) * Mc / T)) := by
        intro k2 hk2 x hx
        have hexp : ∀ k1 M, (c0 : ℂ) * (T1 k1 x M * T1 k2 x M) * Spec.e (ψ k1 k2 x M)
            = ∑ n ∈ claimP_eq4_box N, ∑ n' ∈ claimP_eq4_box N,
                (c0 : ℂ) * ((claimP_eq4_c σ n : ℂ) * (claimP_eq4_c σ n' : ℂ)) *
                  Spec.e (∑ τ, (n τ : ℝ) * claimPQ_eq5quad_ph pc k1 x M τ +
                    ∑ τ, (n' τ : ℝ) * claimPQ_eq5quad_ph pc k2 x M τ + ψ k1 k2 x M) := by
          intro k1 M
          simp only [hT1]
          rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun n' _ => ?_
          rw [H4.e_add, H4.e_add]
          ring
        simp_rw [hexp]
        rw [claimPQ_eq5quad_swap]
        have hpull : ∀ n n' : Q2.activeP pc → ℤ, ∑ k1 ∈ pc.kbox, ∑ M ∈ Ms,
            (c0 : ℂ) * ((claimP_eq4_c σ n : ℂ) * (claimP_eq4_c σ n' : ℂ)) *
              Spec.e (∑ τ, (n τ : ℝ) * claimPQ_eq5quad_ph pc k1 x M τ +
                ∑ τ, (n' τ : ℝ) * claimPQ_eq5quad_ph pc k2 x M τ + ψ k1 k2 x M)
            = ((c0 * (claimP_eq4_c σ n * claimP_eq4_c σ n') : ℝ) : ℂ) *
              ∑ k1 ∈ pc.kbox, ∑ M ∈ Ms,
                Spec.e (∑ τ, (n τ : ℝ) * claimPQ_eq5quad_ph pc k1 x M τ +
                  ∑ τ, (n' τ : ℝ) * claimPQ_eq5quad_ph pc k2 x M τ + ψ k1 k2 x M) := by
          intro n n'
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k1 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun M _ => ?_
          push_cast; ring
        simp_rw [hpull]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ n ∈ claimP_eq4_box N, ‖∑ n' ∈ claimP_eq4_box N,
              ((c0 * (claimP_eq4_c σ n * claimP_eq4_c σ n') : ℝ) : ℂ) *
              ∑ k1 ∈ pc.kbox, ∑ M ∈ Ms,
                Spec.e (∑ τ, (n τ : ℝ) * claimPQ_eq5quad_ph pc k1 x M τ +
                  ∑ τ, (n' τ : ℝ) * claimPQ_eq5quad_ph pc k2 x M τ + ψ k1 k2 x M)‖
            ≤ ∑ n ∈ claimP_eq4_box N, ∑ n' ∈ claimP_eq4_box N,
                c0 * (claimP_eq4_c σ n * claimP_eq4_c σ n') * ((pc.K : ℝ) * Mc / T) := by
              refine Finset.sum_le_sum fun n _ => (norm_sum_le _ _).trans ?_
              refine Finset.sum_le_sum fun n' _ => ?_
              have hcn : 0 ≤ c0 * (claimP_eq4_c σ n * claimP_eq4_c σ n') :=
                mul_nonneg hc00 (mul_nonneg (claimP_eq4_c_nonneg _ _) (claimP_eq4_c_nonneg _ _))
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hcn]
              exact mul_le_mul_of_nonneg_left (hmode k2 hk2 x hx n n') hcn
          _ = c0 * (tm ^ 2 * ((pc.K : ℝ) * Mc / T)) := by
              have hbs := claimP_eq4_box_sum σ N
              rw [← htm] at hbs
              simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
              rw [hbs, ← Finset.sum_mul, hbs]
              ring
      rw [hre]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ k2 ∈ pc.kbox, ‖∑ x ∈ Finset.range pc.xN, ∑ k1 ∈ pc.kbox, ∑ M ∈ Ms,
              (c0 : ℂ) * (T1 k1 x M * T1 k2 x M) * Spec.e (ψ k1 k2 x M)‖
          ≤ ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, c0 * (tm ^ 2 * ((pc.K : ℝ) * Mc / T)) :=
            Finset.sum_le_sum fun k2 hk2 => (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun x hx => hin k2 hk2 x hx)
        _ = tm ^ 2 / Z / T := by
            rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              nsmul_eq_mul, hkc, hc0, hNn]
            have hZ0 : Z ≠ 0 := by positivity
            have h1 : (pc.xN : ℝ) ≠ 0 := hxN.ne'
            have h2 : Mc ≠ 0 := hMpos.ne'
            have h3 : (pc.K : ℝ) ≠ 0 := hKr.ne'
            have h4 : T ≠ 0 := hT.ne'
            field_simp
            try ring
        _ ≤ mass ^ 2 / T := by
            have h1 : tm ^ 2 ≤ mass ^ 2 := pow_le_pow_left₀ htm0 htm_le 2
            have h2 : tm ^ 2 / Z ≤ tm ^ 2 := div_le_self (by positivity) hZ1
            rw [div_le_div_iff_of_pos_right hT]
            linarith
    have := norm_sub_norm_le S G
    linarith
  -- let the truncation go to infinity
  have hσc : ∀ τ, σ τ ≤ 1 / 2 := hσ
  by_contra hlt
  push_neg at hlt
  set δ := ‖S‖ - mass ^ 2 / T with hδ
  have hδ0 : 0 < δ := by linarith
  set cd : ℝ := (Fintype.card (Q2.activeP pc) : ℝ) with hcd
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * mass * (cd * mass ^ 3) / δ)
  have hk := key N
  have he := claimP_eq4_eps_le σ hσ0 hσc N
  have hN1 : 2 * mass * (cd * mass ^ 3) / δ < (N : ℝ) + 1 := by linarith
  have hcd0 : 0 ≤ cd := Nat.cast_nonneg _
  have h3 : 2 * mass * (cd * mass ^ 3 / ((N : ℝ) + 1)) < δ := by
    rw [div_lt_iff₀ hδ0] at hN1
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    linarith
  have h4 : 2 * mass * (mass - claimP_eq4_tmass σ N)
      ≤ 2 * mass * (cd * mass ^ 3 / ((N : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left he (by positivity)
  linarith

/-! ## F. The phase as a polynomial in `(k₁, M)` -/

/-- the phase of the claim (distinguished term plus tent terms of the selected label). -/
def claimPQ_eq5quad_psi (pc : PCtx) (h : Fin pc.H) (j : Bool) (p : ℕ) (v : ℤ)
    (n : (Fin pc.H → ℕ) × ℕ → ℤ) (uu : Fin pc.H → ℕ) (k1 k2 x M : ℕ) : ℝ :=
  (v : ℝ) * 2 * (pc.P.leadingCoeff : ℝ) * (k1 : ℝ) ^ 2 * (pc.base.q h M : ℝ) /
      (pc.b : ℝ) ^ Q2.B pc
    + ∑ α ∈ (pc.lab (kOf k1 k2 j)).monos h, (n α : ℝ) * (pc.lab (kOf k1 k2 j)).fco h M p
        ((x : ℤ) + ∑ i : Fin pc.H, (if i < h then pc.base.q i M * (uu i : ℤ) else 0)) α

/-- the earlier-coordinate sum `∑_{i<h} b^{a_i} u_i`. -/
def claimPQ_eq5quad_S (pc : PCtx) (h : Fin pc.H) (uu : Fin pc.H → ℕ) : ℤ :=
  ∑ i : Fin pc.H, (if i < h then (pc.b : ℤ) ^ (pc.bd.a i) * (uu i : ℤ) else 0)

/-- the distinguished coefficient `v·2c·b^{a_h}/b^B`. -/
def claimPQ_eq5quad_beta (pc : PCtx) (h : Fin pc.H) (v : ℤ) : ℝ :=
  (v : ℝ) * 2 * (pc.P.coeff 2 : ℝ) * (pc.b : ℝ) ^ (pc.bd.a h) / (pc.b : ℝ) ^ Q2.B pc

def claimPQ_eq5quad_A0 (pc : PCtx) (h : Fin pc.H) (p : ℕ) (n : (Fin pc.H → ℕ) × ℕ → ℤ)
    (x : ℕ) : ℝ :=
  ∑ α ∈ pc.base.monos h, (n α : ℝ) * claimPQ_eq5quad_a0 pc h p (x : ℝ) α

def claimPQ_eq5quad_A1 (pc : PCtx) (h : Fin pc.H) (p : ℕ) (n : (Fin pc.H → ℕ) × ℕ → ℤ)
    (uu : Fin pc.H → ℕ) : ℝ :=
  ∑ α ∈ pc.base.monos h, (n α : ℝ) *
    claimPQ_eq5quad_a1 pc h p ((claimPQ_eq5quad_S pc h uu : ℤ) : ℝ) α

def claimPQ_eq5quad_A2 (pc : PCtx) (h : Fin pc.H) (p : ℕ) (n : (Fin pc.H → ℕ) × ℕ → ℤ) : ℝ :=
  ∑ α ∈ pc.base.monos h, (n α : ℝ) * claimPQ_eq5quad_a2 pc h p α

/-- the coefficient of `k² M²` of a pair mode on one label. -/
def claimPQ_eq5quad_Wc (pc : PCtx) (m : Q2.activeP pc → ℤ) : ℝ :=
  ∑ τ : Q2.activeP pc, (m τ : ℝ) * ((pc.P.coeff 2 : ℝ) / (pc.b : ℝ) ^ τ.1.2.2)

theorem claimPQ_eq5quad_modeph (pc : PCtx) (hd : pc.P.natDegree = 2) (m : Q2.activeP pc → ℤ)
    (k : ℕ) (x : ℤ) (M : ℕ) :
    ∑ τ, (m τ : ℝ) * claimPQ_eq5quad_ph pc k x M τ
      = (k : ℝ) ^ 2 * (M : ℝ) ^ 2 * claimPQ_eq5quad_Wc pc m := by
  unfold claimPQ_eq5quad_Wc claimPQ_eq5quad_ph
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [claimPQ_eq5quad_phi pc hd k τ.1 τ.2]
  ring

theorem claimPQ_eq5quad_fsum (pc : PCtx) (hd : pc.P.natDegree = 2) (h : Fin pc.H) (p : ℕ)
    (n : (Fin pc.H → ℕ) × ℕ → ℤ) (uu : Fin pc.H → ℕ) (k : ℕ) (hk : k ≠ 0) (x M : ℕ) :
    ∑ α ∈ (pc.lab k).monos h, (n α : ℝ) * (pc.lab k).fco h M p
        ((x : ℤ) + ∑ i : Fin pc.H, (if i < h then pc.base.q i M * (uu i : ℤ) else 0)) α
      = (k : ℝ) ^ 2 * (M : ℝ) * claimPQ_eq5quad_A0 pc h p n x
        + (k : ℝ) ^ 2 * (M : ℝ) ^ 2 * claimPQ_eq5quad_A1 pc h p n uu
        + (k : ℝ) * (M : ℝ) * claimPQ_eq5quad_A2 pc h p n := by
  have hcor : ((x : ℤ) + ∑ i : Fin pc.H, (if i < h then pc.base.q i M * (uu i : ℤ) else 0))
      = (x : ℤ) + (M : ℤ) * claimPQ_eq5quad_S pc h uu := by
    unfold claimPQ_eq5quad_S
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · simp only [Ctx.q, PCtx.base]; ring
    · simp
  rw [hcor, claimPQ_eq5quad_monos pc hd k hk h]
  have hfc : ∀ α ∈ pc.base.monos h, (n α : ℝ) * (pc.lab k).fco h M p
      ((x : ℤ) + (M : ℤ) * claimPQ_eq5quad_S pc h uu) α
      = (n α : ℝ) * ((k : ℝ) ^ 2 * (M : ℝ) * claimPQ_eq5quad_a0 pc h p ((x : ℤ) : ℝ) α
        + (k : ℝ) ^ 2 * (M : ℝ) ^ 2 *
          claimPQ_eq5quad_a1 pc h p ((claimPQ_eq5quad_S pc h uu : ℤ) : ℝ) α
        + (k : ℝ) * (M : ℝ) * claimPQ_eq5quad_a2 pc h p α) := fun α hα => by
    rw [claimPQ_eq5quad_fco pc hd k h M p (x : ℤ) _ α hα]
  refine (Finset.sum_congr rfl hfc).trans ?_
  unfold claimPQ_eq5quad_A0 claimPQ_eq5quad_A1 claimPQ_eq5quad_A2
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  push_cast
  ring

theorem claimPQ_eq5quad_phase (pc : PCtx) (hd : pc.P.natDegree = 2) (h : Fin pc.H) (j : Bool)
    (p : ℕ) (v : ℤ) (n : (Fin pc.H → ℕ) × ℕ → ℤ) (uu : Fin pc.H → ℕ)
    (m m' : Q2.activeP pc → ℤ) (k1 k2 x M : ℕ) (hk1 : k1 ≠ 0) (hk2 : k2 ≠ 0) :
    ∑ τ, (m τ : ℝ) * claimPQ_eq5quad_ph pc k1 x M τ +
        ∑ τ, (m' τ : ℝ) * claimPQ_eq5quad_ph pc k2 x M τ +
        claimPQ_eq5quad_psi pc h j p v n uu k1 k2 x M
      = claimPQ_eq5quad_E
          (claimPQ_eq5quad_beta pc h v + (bif j then 0 else claimPQ_eq5quad_A0 pc h p n x))
          (claimPQ_eq5quad_Wc pc m + (bif j then 0 else claimPQ_eq5quad_A1 pc h p n uu))
          (claimPQ_eq5quad_Wc pc m' * (k2 : ℝ) ^ 2 +
            (bif j then (k2 : ℝ) ^ 2 * claimPQ_eq5quad_A1 pc h p n uu else 0))
          (bif j then 0 else claimPQ_eq5quad_A2 pc h p n)
          (bif j then (k2 : ℝ) ^ 2 * claimPQ_eq5quad_A0 pc h p n x +
            (k2 : ℝ) * claimPQ_eq5quad_A2 pc h p n else 0)
          (k1 : ℝ) (M : ℝ) := by
  have hlc : pc.P.leadingCoeff = pc.P.coeff 2 := by
    rw [Polynomial.leadingCoeff, hd]
  have hq : ((pc.base.q h M : ℤ) : ℝ) = (pc.b : ℝ) ^ (pc.bd.a h) * (M : ℝ) := by
    simp [Ctx.q, PCtx.base]
  rw [claimPQ_eq5quad_modeph pc hd m, claimPQ_eq5quad_modeph pc hd m']
  unfold claimPQ_eq5quad_psi
  rw [hlc, hq]
  cases j
  · rw [show kOf k1 k2 false = k1 from rfl, claimPQ_eq5quad_fsum pc hd h p n uu k1 hk1 x M]
    simp only [cond_false]
    unfold claimPQ_eq5quad_E claimPQ_eq5quad_beta
    ring
  · rw [show kOf k1 k2 true = k2 from rfl, claimPQ_eq5quad_fsum pc hd h p n uu k2 hk2 x M]
    simp only [cond_true]
    unfold claimPQ_eq5quad_E claimPQ_eq5quad_beta
    ring

theorem claimPQ_eq5quad_r_nonneg (pc : PCtx) (h p : ℕ) : 0 ≤ claimPQ_eq5quad_r pc h p := by
  unfold claimPQ_eq5quad_r; positivity

theorem claimPQ_eq5quad_A0_le (pc : PCtx) (h : Fin pc.H) (p : ℕ)
    (n : (Fin pc.H → ℕ) × ℕ → ℤ) (x : ℕ) (Bx Nb : ℝ) (hc : 0 ≤ (pc.P.coeff 2 : ℝ))
    (hx : (x : ℝ) ≤ Bx) (hQ : (pc.base.Q : ℝ) ≤ Bx) (hn : ∀ α, |(n α : ℝ)| ≤ Nb) :
    |claimPQ_eq5quad_A0 pc h p n x|
      ≤ (pc.base.monos h).card * (Nb * (claimPQ_eq5quad_r pc h p * 2 * (pc.P.coeff 2 : ℝ) * Bx)) := by
  have hr := claimPQ_eq5quad_r_nonneg pc h p
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  have hQ0 : (0 : ℝ) ≤ (pc.base.Q : ℝ) := Nat.cast_nonneg _
  unfold claimPQ_eq5quad_A0
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun α _ => ?_
  rw [abs_mul]
  have ha : |claimPQ_eq5quad_a0 pc h p (x : ℝ) α|
      ≤ claimPQ_eq5quad_r pc h p * 2 * (pc.P.coeff 2 : ℝ) * Bx := by
    unfold claimPQ_eq5quad_a0
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hx (by positivity)
    · rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hQ (by positivity)
    · simp only [abs_zero]; have : 0 ≤ Bx := hx0.trans hx
      positivity
  have hN0 : 0 ≤ Nb := (abs_nonneg _).trans (hn α)
  exact mul_le_mul (hn α) ha (abs_nonneg _) hN0

/-! ## G. Grid facts (copies of IntPQC_eq4 / IntPC_high_bands_deleted lemmas, `d = 2`) -/

/-- SUB-LEMMA (INT §4, "`β ≪_d 10^{-k}`", copy of `claimPQ_eq4_count`): the total tent exponent
over the pair-active triples is `O(10^{-k})`. -/
theorem claimPQ_eq5quad_count (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 2 ≤ P.natDegree) (u : ℝ)
    (hu : 0 < u) (m : ℕ) (E : Finset ℕ) (hE : HaightOK P.natDegree m E) (a0 : ℝ → ℝ)
    (ha : ∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam P.natDegree ≤ a0 s ∧ a0 s ≤ 2 * lam P.natDegree)
    (CP : ℕ) :
    ∃ Cρ : ℝ, 0 ≤ Cρ ∧ ∀ k : ℕ, 1 ≤ k → ∀ η1 χ : ℝ, ∀ ν1 : ℕ, ∀ bands : ℕ → ℕ → Bands,
      (∀ ν, ν1 ≤ ν → ∀ K, Kok b u ν K →
        BandsOKP P ((⟨m, E, a0, k, CP, η1, χ⟩ : PPrm).at b ν K) ν (tv b ν K) (bands ν K)) →
      ∃ ν2 : ℕ, ∀ ν, ν2 ≤ ν → ∀ K, Kok b u ν K →
        ∑ τ ∈ Q2.activeP (claimP_eq4_pc b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν K),
          10 * ((τ.1 : ℝ) + τ.2.1) * (claimP_eq4_pc b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν K).base.Δ
          ≤ Cρ * (1 / 10 : ℝ) ^ k := by
  set d := P.natDegree with hdd
  have hd3 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlam0 : 0 < lam d := by unfold lam; positivity
  have hm : 1 ≤ m := hE.1
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set M' := ((nfold E d).image (· % m)).card with hM'
  have hM'm : 10 * d * M' < m := hE.2.2.2.2
  set cL : ℕ := (Icc (0 : ℤ) (lmaxP d)).card with hcL
  set Cρ : ℝ := ((d : ℝ) + 1) ^ 2 * cL * ((d : ℝ) + 1) * ((d : ℝ) + 2) * (10 * d * (2 * lam d))
    with hCρ
  refine ⟨Cρ, by positivity, fun k hk η1 χ ν1 bands hbands => ⟨max ν1 1, fun ν hν K hK => ?_⟩⟩
  set ct := (claimP_eq4_pc b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν K).base with hct
  have hν1 : ν1 ≤ ν := le_trans (le_max_left _ _) hν
  have hνone : 1 ≤ ν := le_trans (le_max_right _ _) hν
  have hB : BandsOKP ct.P ct.pr ct.ν (tv b ν K) ct.bd := hbands ν hν1 K hK
  obtain ⟨ht0, ht2⟩ := tv_bounds hb hνone (Kok_one_le hb hu hK) hK.2
  have ha0 : 0 ≤ ct.pr.a0 := by
    have := (ha (tv b ν K) ht0 ht2).1
    show 0 ≤ a0 (tv b ν K)
    linarith
  set mk : ℝ := (m : ℝ) ^ k with hmk
  have hmk0 : 0 < mk := by positivity
  set U : Finset ℕ := (range (d + 1)).biUnion (fun r => nfold (digitSet m E k) r) with hU
  set T : Finset (((ℕ × ℕ) × (ℤ × ℕ)) × ℕ) :=
    ((range (d + 1) ×ˢ range (d + 1)) ×ˢ (Icc (0 : ℤ) (lmaxP d) ×ˢ U)) ×ˢ range (d + 2) with hT
  set f : (((ℕ × ℕ) × (ℤ × ℕ)) × ℕ) → ℕ × ℕ × ℤ := fun q =>
    (q.1.1.1, q.1.1.2, ⌈(ν : ℝ) * (2 * lam d * q.1.2.1 - q.1.1.1 * ct.pr.a0 - 0.9 * q.1.1.2
      - lam d * q.1.2.2 / mk)⌉ + (q.2 : ℤ)) with hf
  have hsub : ct.slots ⊆ T.image f := by
    intro τ hτ
    obtain ⟨hr2, hrj, l, hl0, hll, σ, hσ, hlo, hhi⟩ :=
      claimP_eq4_slot_near ct _ hB hνone ha0 hm (by show 1 ≤ P.natDegree; omega) hτ
    have hrj' : τ.1 + τ.2.1 ≤ d := hrj
    set x : ℝ := (ν : ℝ) * (2 * lam d * l - τ.1 * ct.pr.a0 - 0.9 * τ.2.1 - lam d * σ / mk) with hx
    have hlo' : x ≤ τ.2.2 := hlo
    have hhi' : (τ.2.2 : ℝ) ≤ x + ((d : ℝ) + 1) := hhi
    set c := ⌈x⌉ with hc
    have hc1 : c ≤ τ.2.2 := Int.ceil_le.mpr hlo'
    have hc2 : τ.2.2 - c ≤ d + 1 := by
      have h1 : x ≤ (c : ℝ) := Int.le_ceil x
      have h2 : ((τ.2.2 - c : ℤ) : ℝ) ≤ ((d + 1 : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h2
    rw [Finset.mem_image]
    refine ⟨(((τ.1, τ.2.1), (l, σ)), (τ.2.2 - c).toNat), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (show τ.1 < d + 1 by omega),
          Finset.mem_range.mpr (show τ.2.1 < d + 1 by omega)⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hl0, hll⟩,
          Finset.mem_biUnion.mpr ⟨τ.1, Finset.mem_range.mpr (by omega), hσ⟩⟩⟩,
        Finset.mem_range.mpr (show (τ.2.2 - c).toNat < d + 2 by omega)⟩
    · simp only [hf]
      rw [Int.toNat_of_nonneg (by omega)]
      ext
      · rfl
      · rfl
      · simp only [← hc]; ring
  have hcardT : (T.card : ℝ) ≤ ((d : ℝ) + 1) ^ 2 * cL * (((d : ℝ) + 1) * ((d : ℝ) * M') ^ k)
      * ((d : ℝ) + 2) := by
    have hUc : (U.card : ℝ) ≤ ((d : ℝ) + 1) * ((d : ℝ) * M') ^ k := by
      have h1 : U.card ≤ ∑ r ∈ range (d + 1), (nfold (digitSet m E k) r).card :=
        Finset.card_biUnion_le
      have h2 : ∀ r ∈ range (d + 1), (nfold (digitSet m E k) r).card ≤ (d * M') ^ k := by
        intro r hr
        exact nfold_digitSet_card_le m d r k hm (by omega) E hE.2.1 hE.2.2.1
          (by have := Finset.mem_range.mp hr; omega)
      have h3 := h1.trans (Finset.sum_le_sum h2)
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h3
      have : ((U.card : ℕ) : ℝ) ≤ ((d + 1) * (d * M') ^ k : ℕ) := by exact_mod_cast h3
      push_cast at this; exact this
    rw [hT, Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_product,
      Finset.card_range, Finset.card_range]
    push_cast
    rw [← hcL]
    have : (0 : ℝ) ≤ cL := Nat.cast_nonneg _
    have : ((d : ℝ) + 1) * ((d : ℝ) + 1) = ((d : ℝ) + 1) ^ 2 := by ring
    calc ((d : ℝ) + 1) * ((d : ℝ) + 1) * ((cL : ℝ) * (U.card : ℝ)) * ((d : ℝ) + 2)
        ≤ ((d : ℝ) + 1) * ((d : ℝ) + 1) * ((cL : ℝ) * (((d : ℝ) + 1) * ((d : ℝ) * M') ^ k))
          * ((d : ℝ) + 2) := by gcongr
      _ = _ := by ring
  have hcardA : ((Q2.activeP (claimP_eq4_pc b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν K)).card : ℝ) ≤ T.card := by
    have : (Q2.activeP (claimP_eq4_pc b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν K)).card ≤ T.card :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans
        ((Finset.card_le_card hsub).trans Finset.card_image_le)
    exact_mod_cast this
  have hΔ : ct.Δ = 2 * lam d / mk := rfl
  have hterm : ∀ τ ∈ Q2.activeP (claimP_eq4_pc b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν K), 10 * ((τ.1 : ℝ) + τ.2.1) * ct.Δ ≤ 10 * d * (2 * lam d / mk) := by
    intro τ hτ
    have := (ct.claim_eq4_mem_slots (Finset.mem_filter.mp hτ).1).2
    have h : (τ.1 : ℝ) + τ.2.1 ≤ d := by exact_mod_cast this
    rw [hΔ]
    have : 0 ≤ 2 * lam d / mk := by positivity
    nlinarith
  calc ∑ τ ∈ Q2.activeP (claimP_eq4_pc b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν K), 10 * ((τ.1 : ℝ) + τ.2.1) * ct.Δ
      ≤ ∑ τ ∈ Q2.activeP (claimP_eq4_pc b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν K), 10 * (d : ℝ) * (2 * lam d / mk) := Finset.sum_le_sum hterm
    _ = ((Q2.activeP (claimP_eq4_pc b P ⟨m, E, a0, k, CP, η1, χ⟩ bands ν K)).card : ℝ) * (10 * d * (2 * lam d / mk)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((d : ℝ) + 1) ^ 2 * cL * (((d : ℝ) + 1) * ((d : ℝ) * M') ^ k) * ((d : ℝ) + 2))
          * (10 * d * (2 * lam d / mk)) := by
        gcongr
        exact hcardA.trans hcardT
    _ = Cρ * (((d : ℝ) * M') ^ k / mk) := by rw [hCρ]; field_simp
    _ ≤ Cρ * (1 / 10 : ℝ) ^ k := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hmk, ← div_pow]
        apply pow_le_pow_left₀ (by positivity)
        rw [div_le_iff₀ (by positivity)]
        have : ((10 * d * M' : ℕ) : ℝ) < m := by exact_mod_cast hM'm
        push_cast at this
        linarith

theorem claimPQ_eq5quad_mass_le (pc : PCtx) (hb : 2 ≤ pc.b) :
    claimP_eq4_mass (claimPQ_eq5quad_sg pc)
      ≤ pc.Xr ^ (∑ τ ∈ (Q2.activeP pc), 10 * ((τ.1 : ℝ) + τ.2.1) * pc.base.Δ) := by
  have hX0 : 0 < pc.Xr := by
    unfold PCtx.Xr; have : (0 : ℝ) < pc.b := by exact_mod_cast (by omega : 0 < pc.b)
    positivity
  rw [Real.rpow_sum_of_pos hX0, ← Finset.prod_coe_sort (Q2.activeP pc)]
  unfold claimP_eq4_mass claimPQ_eq5quad_sg
  apply Finset.prod_le_prod₀
  · intro τ _
    exact (inv_pos.mpr (mul_pos one_pos (pc.base.claim_eq4_sig_pos hb τ.1))).le
  · intro τ _
    have hs := pc.base.claim_eq4_sig_pos hb τ.1
    rw [one_mul]
    unfold Ctx.sig
    rw [Real.rpow_neg (by unfold Ctx.Xr; positivity), inv_inv]
    rfl

theorem claimPQ_eq5quad_Hbound (P : ℤ[X]) (hd : P.natDegree = 2) (pr : Prm)
    (hm : 1 ≤ pr.m) (ν : ℕ) (sv : ℝ) (hs0 : 0 ≤ sv) (hs2 : sv ≤ 2) (bd : Bands)
    (hB : BandsOKP P pr ν sv bd) (hCPν : pr.CP ≤ ν) (hν1 : 1 ≤ ν) :
    bd.H ≤ ⌈4 * (3 * (P.natDegree : ℝ) + 3) / Dl P.natDegree pr⌉₊ := by
  have hd0 : (0 : ℝ) < P.natDegree := by rw [hd]; norm_num
  have hm1 : (1 : ℝ) ≤ pr.m := by exact_mod_cast hm
  have hΔ : 0 < Dl P.natDegree pr := by unfold Dl lam; positivity
  obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hB
  have tele : ∀ n, n < bd.H → ∑ h ∈ Finset.range (n + 1),
      ((bd.top h : ℝ) - bd.bot h) = bd.top n - bd.bot 0 := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, ih (by omega), hcont n (by omega)]
      ring
  have hsum := tele (bd.H - 1) (by omega)
  rw [show bd.H - 1 + 1 = bd.H by omega, htop, hbot] at hsum
  have hlow : ∀ h ∈ Finset.range bd.H,
      Dl P.natDegree pr * ν / 4 ≤ (bd.top h : ℝ) - bd.bot h :=
    fun h hh => (hlen h (Finset.mem_range.1 hh)).1
  have hcn := Finset.card_nsmul_le_sum _ _ _ hlow
  rw [Finset.card_range, nsmul_eq_mul, hsum] at hcn
  have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hν1
  have hCPr : (pr.CP : ℝ) ≤ ν := by exact_mod_cast hCPν
  have hA : (0 : ℝ) ≤ ((2 * Aex ν : ℕ) : ℝ) := by positivity
  have htp : ((topP P.natDegree ν sv pr.CP : ℕ) : ℝ) ≤ (3 * (P.natDegree : ℝ) + 3) * ν := by
    unfold topP
    push_cast
    have h1 : (⌈(P.natDegree : ℝ) * (1 + sv) * ν⌉₊ : ℝ) < (P.natDegree : ℝ) * (1 + sv) * ν + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : (P.natDegree : ℝ) * (1 + sv) * ν ≤ (P.natDegree : ℝ) * 3 * ν := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hd0.le; linarith
    nlinarith
  push_cast at hcn hA
  have key : (bd.H : ℝ) * (Dl P.natDegree pr * ν) ≤ 4 * ((3 * (P.natDegree : ℝ) + 3) * ν) := by
    nlinarith
  have hle : (bd.H : ℝ) ≤ 4 * (3 * (P.natDegree : ℝ) + 3) / Dl P.natDegree pr := by
    rw [le_div_iff₀ hΔ]
    have hν0 : (0 : ℝ) < ν := by linarith
    nlinarith
  exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))

theorem claimPQ_eq5quad_a_le (P : ℤ[X]) (pr : Prm) (ν : ℕ) (bd : Bands)
    (hE : HaightOK P.natDegree pr.m pr.E) (ha1 : lam P.natDegree ≤ pr.a0)
    (ha2 : pr.a0 ≤ 2 * lam P.natDegree) (sv : ℝ) (hB : BandsOKP P pr ν sv bd) :
    ∀ h, h < bd.H → (bd.a h : ℝ) ≤ 3 * lam P.natDegree * ν := by
  intro h hh
  obtain ⟨_, _, _, _, hlen⟩ := hB
  obtain ⟨_, _, _, _, l, _, _, e, he, e', _, _, hae⟩ := hlen h hh
  have hm : 1 ≤ pr.m := hE.1
  have hlt : e < pr.m ^ pr.k := by
    unfold digitSet at he
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 he
    rw [Fintype.mem_piFinset] at hc
    exact claim_high_bands_deleted_digit_lt pr.m pr.k c (fun i => hE.2.1 (c i) (hc i))
  have hmk : (0 : ℝ) < (pr.m : ℝ) ^ pr.k := by
    have : (0 : ℝ) < pr.m := by exact_mod_cast hm
    positivity
  have hnn : 0 ≤ (pr.a0 + lam P.natDegree * e / (pr.m : ℝ) ^ pr.k) * ν := by
    have : 0 ≤ lam P.natDegree * e / (pr.m : ℝ) ^ pr.k := by
      unfold lam at *; positivity
    have : 0 ≤ pr.a0 := by have : 0 ≤ lam P.natDegree := by unfold lam; positivity
                           linarith
    positivity
  rw [hae]
  refine (Nat.floor_le hnn).trans ?_
  have hν : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
  have hfrac : (e : ℝ) / (pr.m : ℝ) ^ pr.k ≤ 1 := by
    rw [div_le_one hmk]; exact_mod_cast hlt.le
  have : lam P.natDegree * e / (pr.m : ℝ) ^ pr.k ≤ lam P.natDegree := by
    rw [mul_div_assoc]
    have : 0 ≤ lam P.natDegree := by unfold lam; positivity
    nlinarith
  nlinarith

/-! ## H. One scale -/

set_option maxHeartbeats 8000000 in
/-- the estimate at one scale `(ν, K)`, all "`ν` large" conditions as hypotheses. -/
theorem claimPQ_eq5quad_scale (pc : PCtx) (hb : 2 ≤ pc.b) (hd : pc.P.natDegree = 2)
    (hc : 0 < pc.P.leadingCoeff) (hK : 1 ≤ pc.K) (u : ℝ) (hKu : pc.Xr ^ u ≤ pc.K)
    (hσ : ∀ τ, claimPQ_eq5quad_sg pc τ ≤ 1 / 2) (τ0 : ℝ) (hτ0 : 0 < τ0)
    (hmass : claimP_eq4_mass (claimPQ_eq5quad_sg pc) ≤ pc.Xr ^ (τ0 / 8))
    (Cb κ : ℝ) (hCb : 0 < Cb) (hκ : 0 < κ)
    (Hbox : ∀ (K p q : ℕ) (T : ℝ) (A21 A22 A02 A11 A01 : ℝ),
      2 ≤ T → Cb * T ^ κ ≤ K → Cb * T ^ κ ≤ ((q + 1 - p : ℕ) : ℝ) →
      (p : ℝ) ≤ 2 * ((q + 1 - p : ℕ) : ℝ) →
      ((K : ℝ) * ((q + 1 - p : ℕ) : ℝ)) / T ≤
        ‖∑ k1 ∈ Finset.Ico K (2 * K), ∑ M ∈ Finset.Icc p q,
          Spec.e (claimPQ_eq5quad_E A21 A22 A02 A11 A01 k1 M)‖ →
      ∃ Q : ℕ, 1 ≤ Q ∧ (Q : ℝ) ≤ Cb * T ^ κ ∧
        dist1 (Q * A21) ≤ Cb * T ^ κ * (((K : ℝ) ^ 2)⁻¹ * (((q + 1 - p : ℕ) : ℝ) ^ 1)⁻¹))
    (hT2 : 2 ≤ pc.Xr ^ τ0) (hCT1 : Cb * (pc.Xr ^ τ0) ^ κ ≤ pc.Xr ^ (0.001 : ℝ))
    (hCTu : Cb * (pc.Xr ^ τ0) ^ κ ≤ pc.Xr ^ u)
    (Hm : ℕ) (hH : pc.H ≤ Hm) (hν : 1000 ≤ pc.ν)
    (hX1 : 3 ≤ pc.Xr ^ (0.019 : ℝ))
    (hX2 : 4 * (2 * (pc.P.coeff 2 : ℝ) + 1) ≤ pc.Xr ^ (0.0245 : ℝ))
    (hX3 : 16 * (pc.b : ℝ) * (pc.P.coeff 2 : ℝ) * ((Hm : ℝ) + 1) ≤ pc.Xr ^ (0.75 : ℝ))
    (h : Fin pc.H) (hah : (pc.bd.a h : ℝ) ≤ 0.0015 * pc.ν) (j : Bool) (p : ℕ)
    (hp : 2 * pc.base.A ≤ p) (v : ℤ) (hv : v ≠ 0) (hv' : (|v| : ℝ) ≤ pc.Xr ^ (0.002 : ℝ))
    (n : (Fin pc.H → ℕ) × ℕ → ℤ) (hn : ∀ α, (|n α| : ℝ) ≤ pc.Xr ^ (0.002 : ℝ))
    (uu : Fin pc.H → ℕ) :
    ‖∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ Q2.Mset pc,
        ((Q2.jw pc x M k1 k2 : ℝ) : ℂ) *
          Spec.e (claimPQ_eq5quad_psi pc h j p v n uu k1 k2 x M)‖
      ≤ pc.Xr ^ (-(τ0 / 2)) := by
  have hb1 : (1 : ℝ) ≤ pc.b := by exact_mod_cast (by omega : 1 ≤ pc.b)
  have hb0 : (0 : ℝ) < pc.b := by linarith
  have hX1' : 1 ≤ pc.Xr := one_le_pow₀ hb1
  have hX0 : 0 < pc.Xr := by linarith
  have hmono : ∀ a b' : ℝ, a ≤ b' → pc.Xr ^ a ≤ pc.Xr ^ b' := fun a b' hab =>
    Real.rpow_le_rpow_of_exponent_le hX1' hab
  have hT0 : 0 < pc.Xr ^ τ0 := by positivity
  have hCT0 : 0 < Cb * (pc.Xr ^ τ0) ^ κ := by positivity
  have hνr : (1000 : ℝ) ≤ pc.ν := by exact_mod_cast hν
  have hlc : pc.P.leadingCoeff = pc.P.coeff 2 := by rw [Polynomial.leadingCoeff, hd]
  have hc1 : (1 : ℝ) ≤ (pc.P.coeff 2 : ℝ) := by
    have : (1 : ℤ) ≤ pc.P.coeff 2 := hlc ▸ hc
    exact_mod_cast this
  have hc0 : (0 : ℝ) ≤ (pc.P.coeff 2 : ℝ) := by linarith
  -- powers of `b`
  have hba : (pc.b : ℝ) ^ (pc.bd.a h) ≤ pc.Xr ^ (0.0015 : ℝ) :=
    H4.Int.claim_eq5_powle pc.b pc.ν _ (by omega) _ hah
  have hB_le : (Q2.B pc : ℝ) ≤ 0.03 * pc.ν := by
    unfold Q2.B BexQ; exact Nat.floor_le (by positivity)
  have hB_ge : 0.029 * (pc.ν : ℝ) ≤ Q2.B pc := by
    have : (0.03 : ℝ) * pc.ν < (Q2.B pc : ℝ) + 1 := by
      unfold Q2.B BexQ; exact Nat.lt_floor_add_one _
    linarith
  have hbB_le : (pc.b : ℝ) ^ (Q2.B pc) ≤ pc.Xr ^ (0.03 : ℝ) :=
    H4.Int.claim_eq5_powle pc.b pc.ν _ (by omega) _ hB_le
  have hbB_ge : pc.Xr ^ (0.029 : ℝ) ≤ (pc.b : ℝ) ^ (Q2.B pc) :=
    H4.Int.claim_eq5_powge pc.b pc.ν _ (by omega) _ hB_ge
  have hA_le : (pc.base.A : ℝ) ≤ 0.9 * pc.ν := by
    unfold Ctx.A Aex; exact Nat.floor_le (by positivity)
  have hA_ge : 0.9 * (pc.ν : ℝ) < pc.base.A + 1 := by
    unfold Ctx.A Aex; exact Nat.lt_floor_add_one _
  have hbp : pc.Xr ^ (1.79 : ℝ) ≤ (pc.b : ℝ) ^ p := by
    apply H4.Int.claim_eq5_powge pc.b pc.ν _ (by omega)
    have : (2 * pc.base.A : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hQ : ((pc.base.Q : ℕ) : ℝ) ≤ pc.Xr ^ (0.9 : ℝ) := by
    have : ((pc.base.Q : ℕ) : ℝ) = (pc.b : ℝ) ^ pc.base.A := by simp [Ctx.Q, PCtx.base]
    rw [this]; exact H4.Int.claim_eq5_powle pc.b pc.ν _ (by omega) _ hA_le
  -- the set of `M`
  have hMset : Q2.Mset pc = Finset.Icc ⌈pc.Xr ^ (0.05 : ℝ)⌉₊ ⌊2 * pc.Xr ^ (0.05 : ℝ)⌋₊ := rfl
  set Y := pc.Xr ^ (0.05 : ℝ) with hY
  have hY_split : Y = pc.Xr ^ (0.001 : ℝ) * pc.Xr ^ (0.049 : ℝ) := by
    rw [hY, ← Real.rpow_add hX0]; norm_num
  have h049 : 3 ≤ pc.Xr ^ (0.049 : ℝ) := hX1.trans (hmono _ _ (by norm_num))
  have h001 : 1 ≤ pc.Xr ^ (0.001 : ℝ) := Real.one_le_rpow hX1' (by norm_num)
  have hY3 : 3 ≤ Y := by rw [hY_split]; nlinarith
  set p0 := ⌈Y⌉₊ with hp0def
  set q0 := ⌊2 * Y⌋₊ with hq0def
  have hp0 : (p0 : ℝ) < Y + 1 := Nat.ceil_lt_add_one (by positivity)
  have hq0 : 2 * Y - 1 < (q0 : ℝ) := Nat.sub_one_lt_floor _
  have hpq : p0 ≤ q0 + 1 := by
    have : (p0 : ℝ) ≤ q0 + 1 := by linarith
    exact_mod_cast this
  set Lm : ℝ := ((q0 + 1 - p0 : ℕ) : ℝ) with hLm
  have hLm_ge : Y - 1 ≤ Lm := by rw [hLm, Nat.cast_sub hpq]; push_cast; linarith
  have hcardM : ((Q2.Mset pc).card : ℝ) = Lm := by rw [hMset, Nat.card_Icc]
  -- conditions of (3)
  have hL : Cb * (pc.Xr ^ τ0) ^ κ ≤ Lm := by
    have : pc.Xr ^ (0.001 : ℝ) ≤ Y - 1 := by rw [hY_split]; nlinarith
    linarith
  have hpL : (p0 : ℝ) ≤ 2 * Lm := by linarith
  have hKc : Cb * (pc.Xr ^ τ0) ^ κ ≤ pc.K := hCTu.trans hKu
  have hsm : Cb * (pc.Xr ^ τ0) ^ κ * Lm⁻¹ < pc.Xr ^ (-(0.03 : ℝ)) := by
    have hLpos : 0 < Lm := by linarith
    have e1 : pc.Xr ^ (-(0.03 : ℝ)) * pc.Xr ^ (0.049 : ℝ) = pc.Xr ^ (0.019 : ℝ) := by
      rw [← Real.rpow_add hX0]; norm_num
    rw [← div_eq_mul_inv, div_lt_iff₀ hLpos]
    have hY2 : Y / 2 ≤ Lm := by linarith
    have h3 : pc.Xr ^ (-(0.03 : ℝ)) * (Y / 2)
        = pc.Xr ^ (0.001 : ℝ) * pc.Xr ^ (0.019 : ℝ) / 2 := by
      rw [hY_split, ← e1]; ring
    have h4 : pc.Xr ^ (0.001 : ℝ) < pc.Xr ^ (-(0.03 : ℝ)) * (Y / 2) := by
      rw [h3]; nlinarith
    have hpos3 : 0 < pc.Xr ^ (-(0.03 : ℝ)) := by positivity
    nlinarith
  -- the distinguished coefficient
  have hbB0 : 0 < (pc.b : ℝ) ^ Q2.B pc := by positivity
  have hba1 : 1 ≤ (pc.b : ℝ) ^ (pc.bd.a h) := one_le_pow₀ hb1
  have hv1 : (1 : ℝ) ≤ |(v : ℝ)| := by
    have := Int.one_le_abs hv
    rw [← Int.cast_abs]; exact_mod_cast this
  have habsβ : |claimPQ_eq5quad_beta pc h v|
      = |(v : ℝ)| * 2 * (pc.P.coeff 2 : ℝ) * (pc.b : ℝ) ^ (pc.bd.a h) / (pc.b : ℝ) ^ Q2.B pc := by
    unfold claimPQ_eq5quad_beta
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos hbB0,
      abs_of_pos (by positivity : (0 : ℝ) < (pc.b : ℝ) ^ (pc.bd.a h)), abs_of_nonneg hc0]
    norm_num
  have hnum_ge : 2 ≤ |(v : ℝ)| * 2 * (pc.P.coeff 2 : ℝ) * (pc.b : ℝ) ^ (pc.bd.a h) := by
    have h3 : 1 ≤ |(v : ℝ)| * (pc.P.coeff 2 : ℝ) := one_le_mul_of_one_le_of_one_le hv1 hc1
    have h4 : 1 ≤ (|(v : ℝ)| * (pc.P.coeff 2 : ℝ)) * (pc.b : ℝ) ^ (pc.bd.a h) :=
      one_le_mul_of_one_le_of_one_le h3 hba1
    nlinarith
  have hβ_ge : 2 / pc.Xr ^ (0.03 : ℝ) ≤ |claimPQ_eq5quad_beta pc h v| := by
    rw [habsβ]; exact div_le_div₀ (by positivity) hnum_ge hbB0 hbB_le
  have hβ_le : |claimPQ_eq5quad_beta pc h v| ≤ 2 * (pc.P.coeff 2 : ℝ) * pc.Xr ^ (-(0.0255 : ℝ)) := by
    rw [habsβ]
    have hnum : |(v : ℝ)| * 2 * (pc.P.coeff 2 : ℝ) * (pc.b : ℝ) ^ (pc.bd.a h)
        ≤ pc.Xr ^ (0.002 : ℝ) * 2 * (pc.P.coeff 2 : ℝ) * pc.Xr ^ (0.0015 : ℝ) := by
      have s1 : |(v : ℝ)| * 2 * (pc.P.coeff 2 : ℝ) ≤ pc.Xr ^ (0.002 : ℝ) * 2 * (pc.P.coeff 2 : ℝ) := by
        have := mul_le_mul_of_nonneg_right hv' (by norm_num : (0 : ℝ) ≤ 2)
        exact mul_le_mul_of_nonneg_right this hc0
      exact mul_le_mul s1 hba (by positivity)
        (mul_nonneg (mul_nonneg (by positivity) (by norm_num)) hc0)
    calc |(v : ℝ)| * 2 * (pc.P.coeff 2 : ℝ) * (pc.b : ℝ) ^ (pc.bd.a h) / (pc.b : ℝ) ^ Q2.B pc
        ≤ pc.Xr ^ (0.002 : ℝ) * 2 * (pc.P.coeff 2 : ℝ) * pc.Xr ^ (0.0015 : ℝ) /
            pc.Xr ^ (0.029 : ℝ) :=
          div_le_div₀ (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by norm_num)) hc0)
            (by positivity)) hnum (by positivity) hbB_ge
      _ = 2 * (pc.P.coeff 2 : ℝ) * pc.Xr ^ (-(0.0255 : ℝ)) := by
          have e3 : pc.Xr ^ (0.002 : ℝ) * pc.Xr ^ (0.0015 : ℝ) / pc.Xr ^ (0.029 : ℝ)
              = pc.Xr ^ (-(0.0255 : ℝ)) := by
            rw [← Real.rpow_add hX0, ← Real.rpow_sub hX0]; norm_num
          rw [← e3]; ring
  -- the tent terms carrying `k₁² M`
  have hxN : ∀ x ∈ Finset.range pc.xN, (x : ℝ) ≤ 4 * pc.b * pc.Xr := by
    intro x hx
    have h1 : x < pc.xN := Finset.mem_range.1 hx
    have h2 : (x : ℝ) < (pc.xN : ℝ) := by exact_mod_cast h1
    have h3 : (pc.xN : ℝ) = 4 * pc.b * pc.Xr := by
      simp [PCtx.xN, PCtx.Xn, PCtx.Xr]
    linarith
  have hQx : ((pc.base.Q : ℕ) : ℝ) ≤ 4 * pc.b * pc.Xr := by
    have : pc.Xr ^ (0.9 : ℝ) ≤ pc.Xr := by simpa using hmono 0.9 1 (by norm_num)
    have : pc.Xr ≤ 4 * pc.b * pc.Xr := by nlinarith
    linarith
  have hr_le : claimPQ_eq5quad_r pc h p ≤ pc.Xr ^ (0.0015 : ℝ) / pc.Xr ^ (1.79 : ℝ) := by
    unfold claimPQ_eq5quad_r
    exact div_le_div₀ (by positivity) hba (by positivity) hbp
  have hA0 : ∀ x ∈ Finset.range pc.xN, |claimPQ_eq5quad_A0 pc h p n x| ≤ pc.Xr ^ (-(0.03 : ℝ)) := by
    intro x hx
    have hn' : ∀ α, |(n α : ℝ)| ≤ pc.Xr ^ (0.002 : ℝ) := hn
    refine (claimPQ_eq5quad_A0_le pc h p n x (4 * pc.b * pc.Xr) (pc.Xr ^ (0.002 : ℝ)) hc0
      (hxN x hx) hQx hn').trans ?_
    have hcard : ((pc.base.monos h).card : ℝ) ≤ 2 * ((Hm : ℝ) + 1) := by
      have h1 := H4.IntQ.eq5quad_monos_card pc.base hd h
      have h2 : ((pc.base.monos h).card : ℝ) ≤ (pc.base.H + 1) * 2 := by exact_mod_cast h1
      have h3 : (pc.base.H : ℝ) ≤ Hm := by exact_mod_cast hH
      linarith
    have hr0 := claimPQ_eq5quad_r_nonneg pc h p
    have e : pc.Xr ^ (0.002 : ℝ) * (pc.Xr ^ (0.0015 : ℝ) / pc.Xr ^ (1.79 : ℝ)) * pc.Xr
        = pc.Xr ^ (-(0.7865 : ℝ)) := by
      rw [mul_div_assoc', ← Real.rpow_add hX0, div_mul_eq_mul_div, ← Real.rpow_add_one hX0.ne',
        ← Real.rpow_sub hX0]
      norm_num
    calc ((pc.base.monos h).card : ℝ) * (pc.Xr ^ (0.002 : ℝ) *
          (claimPQ_eq5quad_r pc h p * 2 * (pc.P.coeff 2 : ℝ) * (4 * pc.b * pc.Xr)))
        ≤ (2 * ((Hm : ℝ) + 1)) * (pc.Xr ^ (0.002 : ℝ) *
          ((pc.Xr ^ (0.0015 : ℝ) / pc.Xr ^ (1.79 : ℝ)) * 2 * (pc.P.coeff 2 : ℝ) *
            (4 * pc.b * pc.Xr))) := by
          apply mul_le_mul hcard _ (by positivity) (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ hc0
          exact mul_le_mul_of_nonneg_right hr_le (by norm_num)
      _ = (16 * (pc.b : ℝ) * (pc.P.coeff 2 : ℝ) * ((Hm : ℝ) + 1)) *
            (pc.Xr ^ (0.002 : ℝ) * (pc.Xr ^ (0.0015 : ℝ) / pc.Xr ^ (1.79 : ℝ)) * pc.Xr) := by
          ring
      _ ≤ pc.Xr ^ (0.75 : ℝ) * pc.Xr ^ (-(0.7865 : ℝ)) := by
          rw [e]; exact mul_le_mul_of_nonneg_right hX3 (by positivity)
      _ = pc.Xr ^ (-(0.0365 : ℝ)) := by rw [← Real.rpow_add hX0]; norm_num
      _ ≤ pc.Xr ^ (-(0.03 : ℝ)) := hmono _ _ (by norm_num)
  -- the per-mode bound
  have hmode : ∀ k2 ∈ pc.kbox, ∀ x ∈ Finset.range pc.xN, ∀ m m' : Q2.activeP pc → ℤ,
      ‖∑ k1 ∈ pc.kbox, ∑ M ∈ Q2.Mset pc,
          Spec.e (∑ τ, (m τ : ℝ) * claimPQ_eq5quad_ph pc k1 x M τ +
            ∑ τ, (m' τ : ℝ) * claimPQ_eq5quad_ph pc k2 x M τ +
            (fun k1 k2 x M => claimPQ_eq5quad_psi pc h j p v n uu k1 k2 x M) k1 k2 x M)‖
        ≤ (pc.K : ℝ) * (Q2.Mset pc).card / pc.Xr ^ τ0 := by
    intro k2 hk2 x hx m m'
    have hk2' : k2 ≠ 0 := by have := (Finset.mem_Ico.1 hk2).1; omega
    set A21 := claimPQ_eq5quad_beta pc h v + (bif j then 0 else claimPQ_eq5quad_A0 pc h p n x)
      with hA21
    have heq : ∑ k1 ∈ pc.kbox, ∑ M ∈ Q2.Mset pc,
          Spec.e (∑ τ, (m τ : ℝ) * claimPQ_eq5quad_ph pc k1 x M τ +
            ∑ τ, (m' τ : ℝ) * claimPQ_eq5quad_ph pc k2 x M τ +
            (fun k1 k2 x M => claimPQ_eq5quad_psi pc h j p v n uu k1 k2 x M) k1 k2 x M)
        = ∑ k1 ∈ Finset.Ico pc.K (2 * pc.K), ∑ M ∈ Finset.Icc p0 q0,
          Spec.e (claimPQ_eq5quad_E A21
            (claimPQ_eq5quad_Wc pc m + (bif j then 0 else claimPQ_eq5quad_A1 pc h p n uu))
            (claimPQ_eq5quad_Wc pc m' * (k2 : ℝ) ^ 2 +
              (bif j then (k2 : ℝ) ^ 2 * claimPQ_eq5quad_A1 pc h p n uu else 0))
            (bif j then 0 else claimPQ_eq5quad_A2 pc h p n)
            (bif j then (k2 : ℝ) ^ 2 * claimPQ_eq5quad_A0 pc h p n x +
              (k2 : ℝ) * claimPQ_eq5quad_A2 pc h p n else 0) k1 M) := by
      rw [hMset]
      refine Finset.sum_congr rfl fun k1 hk1 => Finset.sum_congr rfl fun M _ => ?_
      have hk1' : k1 ≠ 0 := by have := (Finset.mem_Ico.1 hk1).1; omega
      rw [claimPQ_eq5quad_phase pc hd h j p v n uu m m' k1 k2 x M hk1' hk2']
    rw [heq, hcardM]
    have hA0' : |(bif j then 0 else claimPQ_eq5quad_A0 pc h p n x)| ≤ pc.Xr ^ (-(0.03 : ℝ)) := by
      cases j
      · exact hA0 x hx
      · simp only [cond_true, abs_zero]; positivity
    have e2 : 2 / pc.Xr ^ (0.03 : ℝ) = 2 * pc.Xr ^ (-(0.03 : ℝ)) := by
      rw [Real.rpow_neg hX0.le]; ring
    have hlo : pc.Xr ^ (-(0.03 : ℝ)) ≤ |A21| := by
      have := abs_sub_abs_le_abs_sub (claimPQ_eq5quad_beta pc h v)
        (-(bif j then 0 else claimPQ_eq5quad_A0 pc h p n x))
      rw [sub_neg_eq_add, abs_neg] at this
      rw [hA21]
      linarith
    have hup : 4 * (Cb * (pc.Xr ^ τ0) ^ κ) * |A21| ≤ 1 := by
      have h1 : |A21| ≤ (2 * (pc.P.coeff 2 : ℝ) + 1) * pc.Xr ^ (-(0.0255 : ℝ)) := by
        rw [hA21]
        have h2 := abs_add_le (claimPQ_eq5quad_beta pc h v)
          (bif j then 0 else claimPQ_eq5quad_A0 pc h p n x)
        have h3 : pc.Xr ^ (-(0.03 : ℝ)) ≤ pc.Xr ^ (-(0.0255 : ℝ)) := hmono _ _ (by norm_num)
        nlinarith
      have h4 : pc.Xr ^ (0.001 : ℝ) * pc.Xr ^ (-(0.0255 : ℝ)) = pc.Xr ^ (-(0.0245 : ℝ)) := by
        rw [← Real.rpow_add hX0]; norm_num
      have h5 : pc.Xr ^ (0.0245 : ℝ) * pc.Xr ^ (-(0.0245 : ℝ)) = 1 := by
        rw [← Real.rpow_add hX0]; norm_num
      have h6 : 0 ≤ |A21| := abs_nonneg _
      have h7 : 0 < pc.Xr ^ (-(0.0245 : ℝ)) := by positivity
      have h8 : 4 * (Cb * (pc.Xr ^ τ0) ^ κ) * |A21|
          ≤ 4 * pc.Xr ^ (0.001 : ℝ) * ((2 * (pc.P.coeff 2 : ℝ) + 1) * pc.Xr ^ (-(0.0255 : ℝ))) := by
        apply mul_le_mul _ h1 h6 (by positivity)
        linarith
      calc 4 * (Cb * (pc.Xr ^ τ0) ^ κ) * |A21|
          ≤ 4 * pc.Xr ^ (0.001 : ℝ) * ((2 * (pc.P.coeff 2 : ℝ) + 1) * pc.Xr ^ (-(0.0255 : ℝ))) := h8
        _ = (4 * (2 * (pc.P.coeff 2 : ℝ) + 1)) * pc.Xr ^ (-(0.0245 : ℝ)) := by rw [← h4]; ring
        _ ≤ pc.Xr ^ (0.0245 : ℝ) * pc.Xr ^ (-(0.0245 : ℝ)) :=
            mul_le_mul_of_nonneg_right hX2 h7.le
        _ = 1 := h5
    exact claimPQ_eq5quad_mode Cb κ hCb hκ Hbox pc.K p0 q0 (pc.Xr ^ τ0) (pc.Xr ^ (-(0.03 : ℝ)))
      A21 _ _ _ _ hT2 hK hKc hL hpL hlo hup hsm
  have hK0 : 0 < pc.K := by omega
  refine (claimPQ_eq5quad_core pc hb hσ hK0 (pc.Xr ^ τ0) hT0
    (fun k1 k2 x M => claimPQ_eq5quad_psi pc h j p v n uu k1 k2 x M) hmode).trans ?_
  have hm0 : 0 ≤ claimP_eq4_mass (claimPQ_eq5quad_sg pc) :=
    Finset.prod_nonneg fun τ _ => (inv_pos.mpr (claimPQ_eq5quad_sg_pos pc hb τ)).le
  have hm2 : claimP_eq4_mass (claimPQ_eq5quad_sg pc) ^ 2 ≤ pc.Xr ^ (τ0 / 4) := by
    calc claimP_eq4_mass (claimPQ_eq5quad_sg pc) ^ 2 ≤ (pc.Xr ^ (τ0 / 8)) ^ 2 :=
          pow_le_pow_left₀ hm0 hmass 2
      _ = pc.Xr ^ (τ0 / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num; ring_nf
  calc claimP_eq4_mass (claimPQ_eq5quad_sg pc) ^ 2 / pc.Xr ^ τ0
      ≤ pc.Xr ^ (τ0 / 4) / pc.Xr ^ τ0 := div_le_div_of_nonneg_right hm2 hT0.le
    _ = pc.Xr ^ (τ0 / 4 - τ0) := by rw [Real.rpow_sub hX0]
    _ ≤ pc.Xr ^ (-(τ0 / 2)) := hmono _ _ (by linarith)

/-! ## I. Assembly -/

set_option maxHeartbeats 8000000 in
/-- PR "Quadratics" l.66–70, pair case: the replacement of INT (5) at `d = 2`. -/
theorem claimPQ_eq5quad_holds : claimPQ_eq5quad := by
  intro b hb P hd hlead γ hγ D u hu
  obtain ⟨Cb, κ, hCb, hκ, Hbox⟩ := claimPQ_eq5quad_box
  have hmin : 0 < min (1 / 2000 : ℝ) (u / 2) := lt_min (by norm_num) (by linarith)
  set τ0 : ℝ := min (1 / 2000 : ℝ) (u / 2) / κ with hτ0def
  have hτ0 : 0 < τ0 := div_pos hmin hκ
  have hτκ : τ0 * κ = min (1 / 2000 : ℝ) (u / 2) := by
    rw [hτ0def]; field_simp
  refine ⟨τ0 / 2, by positivity, ?_⟩
  intro m E hE a0 c0 l' ha hc0 CP hCP
  have ha12 : ∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam P.natDegree ≤ a0 s ∧ a0 s ≤ 2 * lam P.natDegree :=
    fun s h0 h2 => ⟨(ha s h0 h2).1, (ha s h0 h2).2.1⟩
  obtain ⟨Cρ, hCρ, Hcount⟩ := claimPQ_eq5quad_count b hb P (by omega) u hu m E hE a0 ha12 CP
  obtain ⟨k1, hk1⟩ := exists_pow_lt_of_lt_one (show 0 < τ0 / 8 / (Cρ + 1) by positivity)
    (show (1 / 10 : ℝ) < 1 by norm_num)
  refine ⟨max k1 1, fun k hk hl => ⟨1, one_pos, fun η1 _ _ => ⟨1, one_pos, fun χ _ _ => ?_⟩⟩⟩
  intro ν1 bands hbands
  have hk1' : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hρk : Cρ * (1 / 10 : ℝ) ^ k ≤ τ0 / 8 := by
    have h1 : (1 / 10 : ℝ) ^ k ≤ (1 / 10) ^ k1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_trans (le_max_left _ _) hk)
    have h2 : (1 / 10 : ℝ) ^ k1 * (Cρ + 1) < τ0 / 8 := by
      rwa [lt_div_iff₀ (by positivity)] at hk1
    have h3 : (0 : ℝ) ≤ (1 / 10) ^ k := by positivity
    nlinarith
  set pp : PPrm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpp
  obtain ⟨ν2, hcnt⟩ := Hcount k hk1' η1 χ ν1 bands hbands
  have hm1 : 1 ≤ m := hE.1
  have hlam : lam P.natDegree = 1 / 2000 := by unfold lam; rw [hd]; norm_num
  have hlam0 : 0 < lam P.natDegree := by rw [hlam]; norm_num
  set Δ0 : ℝ := 2 * lam P.natDegree / (m : ℝ) ^ k with hΔ0def
  have hΔ0 : 0 < Δ0 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    positivity
  set qv : ℝ := (b : ℝ) ^ (-(20 * Δ0)) with hqv
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hq0 : 0 ≤ qv := Real.rpow_nonneg (by linarith) _
  have hq1 : qv < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb1 (by linarith)
  obtain ⟨ν5, hν5⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 8 by norm_num) hq1
  set Hm : ℕ := ⌈4 * (3 * (P.natDegree : ℝ) + 3) / Δ0⌉₊ with hHm
  obtain ⟨νa, hνa⟩ := H4.Int.claim_eq5_large b hb τ0 hτ0 2
  obtain ⟨νb, hνb⟩ := H4.Int.claim_eq5_large b hb (u / 2) (by linarith) Cb
  obtain ⟨νc, hνc⟩ := H4.Int.claim_eq5_large b hb 0.0005 (by norm_num) Cb
  obtain ⟨νd, hνd⟩ := H4.Int.claim_eq5_large b hb 0.019 (by norm_num) 3
  obtain ⟨νe, hνe⟩ := H4.Int.claim_eq5_large b hb 0.0245 (by norm_num)
    (4 * (2 * (P.coeff 2 : ℝ) + 1))
  obtain ⟨νf, hνf⟩ := H4.Int.claim_eq5_large b hb 0.75 (by norm_num)
    (16 * (b : ℝ) * (P.coeff 2 : ℝ) * ((Hm : ℝ) + 1))
  refine ⟨1, zero_le_one, max (max (max ν1 ν2) (max ν5 (max CP 1000)))
    (max (max νa νb) (max (max νc νd) (max νe νf))), ?_⟩
  intro ν hν K hK h j p hp _ v hv hv' n hn uu _
  simp only [max_le_iff] at hν
  obtain ⟨⟨⟨hν1, hν2⟩, hν5', hνCP, hν1000⟩, ⟨hνa', hνb'⟩, ⟨hνc', hνd'⟩, hνe', hνf'⟩ := hν
  set pc : PCtx := ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ with hpc
  have hB : BandsOKP P (pp.at b ν K) ν (tv b ν K) (bands ν K) := hbands ν hν1 K hK
  have hνone : 1 ≤ ν := by omega
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  obtain ⟨ht0, ht2⟩ := tv_bounds hb hνone hK1 hK.2
  have hY1 : 1 ≤ pc.Xr := pc.base.claim_eq4_Xr_ge_one hb
  have hX0 : 0 < pc.Xr := by linarith
  -- tent widths are small
  have hσ : ∀ τ : Q2.activeP pc, claimPQ_eq5quad_sg pc τ ≤ 1 / 2 := by
    intro τ
    have h2 : (2 : ℝ) ≤ τ.1.1 := by
      exact_mod_cast (pc.base.claim_eq4_mem_slots (Finset.mem_filter.mp τ.2).1).1
    have h3 : (0 : ℝ) ≤ τ.1.2.1 := Nat.cast_nonneg _
    have hle : pc.base.sig τ.1 ≤ pc.Xr ^ (-(20 * Δ0)) := by
      unfold Ctx.sig
      apply Real.rpow_le_rpow_of_exponent_le hY1
      have : pc.base.Δ = Δ0 := rfl
      rw [this]; nlinarith
    have hXq : pc.Xr ^ (-(20 * Δ0)) = qv ^ ν := by
      show ((b : ℝ) ^ ν) ^ (-(20 * Δ0)) = _
      rw [hqv, ← Real.rpow_natCast ((b : ℝ) ^ _), ← Real.rpow_natCast (b : ℝ) ν,
        ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith), mul_comm]
    have hqν : qv ^ ν ≤ qv ^ ν5 := pow_le_pow_of_le_one hq0 hq1.le hν5'
    have hs0 := (pc.base.claim_eq4_sig_pos hb τ.1).le
    show 1 * pc.base.sig τ.1 ≤ 1 / 2
    nlinarith
  -- Fourier mass
  have hmass : claimP_eq4_mass (claimPQ_eq5quad_sg pc) ≤ pc.Xr ^ (τ0 / 8) := by
    refine (claimPQ_eq5quad_mass_le pc hb).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le hY1
    exact (hcnt ν hν2 K hK).trans hρk
  -- band data
  have hH : pc.H ≤ Hm :=
    claimPQ_eq5quad_Hbound P hd (pp.at b ν K) hm1 ν (tv b ν K) ht0 ht2 (bands ν K) hB hνCP hνone
  have hah : (pc.bd.a h : ℝ) ≤ 0.0015 * pc.ν := by
    have hat := ha12 (tv b ν K) ht0 ht2
    have := claimPQ_eq5quad_a_le P (pp.at b ν K) ν (bands ν K) hE hat.1 hat.2 (tv b ν K) hB h h.2
    rw [hlam] at this
    show ((bands ν K).a h : ℝ) ≤ 0.0015 * ν
    linarith
  -- sizes
  have hpow : (pc.Xr ^ τ0) ^ κ = pc.Xr ^ (min (1 / 2000 : ℝ) (u / 2)) := by
    rw [← Real.rpow_mul hX0.le, hτκ]
  have hmon : ∀ a b' : ℝ, a ≤ b' → pc.Xr ^ a ≤ pc.Xr ^ b' := fun a b' hab =>
    Real.rpow_le_rpow_of_exponent_le hY1 hab
  have hCbc : Cb ≤ pc.Xr ^ (0.0005 : ℝ) := hνc ν hνc'
  have hCbu : Cb ≤ pc.Xr ^ (u / 2) := hνb ν hνb'
  have hCT1 : Cb * (pc.Xr ^ τ0) ^ κ ≤ pc.Xr ^ (0.001 : ℝ) := by
    rw [hpow]
    have h1 : pc.Xr ^ (min (1 / 2000 : ℝ) (u / 2)) ≤ pc.Xr ^ (0.0005 : ℝ) :=
      hmon _ _ ((min_le_left _ _).trans (by norm_num))
    have h2 : pc.Xr ^ (0.0005 : ℝ) * pc.Xr ^ (0.0005 : ℝ) = pc.Xr ^ (0.001 : ℝ) := by
      rw [← Real.rpow_add hX0]; norm_num
    rw [← h2]
    exact mul_le_mul hCbc h1 (by positivity) (by positivity)
  have hCTu : Cb * (pc.Xr ^ τ0) ^ κ ≤ pc.Xr ^ u := by
    rw [hpow]
    have h1 : pc.Xr ^ (min (1 / 2000 : ℝ) (u / 2)) ≤ pc.Xr ^ (u / 2) :=
      hmon _ _ (min_le_right _ _)
    have h2 : pc.Xr ^ (u / 2) * pc.Xr ^ (u / 2) = pc.Xr ^ u := by
      rw [← Real.rpow_add hX0]; ring_nf
    rw [← h2]
    exact mul_le_mul hCbu h1 (by positivity) (by positivity)
  have hscale := claimPQ_eq5quad_scale pc hb hd hlead hK1 u hK.1 hσ τ0 hτ0 hmass Cb κ hCb hκ
    Hbox (hνa ν hνa') hCT1 hCTu Hm hH hν1000 (hνd ν hνd') (hνe ν hνe') (hνf ν hνf') h hah j p hp
    v hv hv' n hn uu
  rw [one_mul]
  exact hscale

end

end H4.IntPQ
