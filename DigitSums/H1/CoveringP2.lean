import Mathlib
import DigitSums.H1.CoveringSpec
import DigitSums.H1.TypeIIAssembly
import DigitSums.H1.MuLambdaAssembly

/-!
# Paper 1 v4.2 — Theorem `thm:covering` (P2): Structural & Re-Export Module

This module collects the proved, axiom-free structural lemmas and existing H1
building blocks underlying `Spec_thm_covering_P2` (Paper 1 v4.2, Theorem
`thm:covering` (P2), cyclic-box structural decomposition):

1. Re-exports of the already-closed unconditional H1 theorems feeding into (P2):
   - `covering_P2_typeII_closed : Spec.typeIIStatement`
   - `covering_P2_muLambdaHalf_closed : Spec.muLambdaHalfStatement`
2. Structural properties of well-factorable weights (`IsWellFactorable`):
   zero weight, unit indicator `1_{q=1}`, bounded scalar scaling, level
   monotonicity, support bound `q > D → λ q = 0`, vanishing at `q = 0`, and a
   concrete non-vacuity witness (`covering_P2_wf_nonvacuity`).
3. Algebraic properties of the arithmetic-progression discrepancy `Spec.Delta`:
   zero, additivity, scalar linearity, and exact vanishing at modulus `q = 1`.

## Exact residual for `Spec_thm_covering_P2`
All four clauses of `Spec_thm_covering_P2` (`Spec_thm_covering_P2_q1`,
`Spec_thm_covering_P2_third`, `Spec_thm_covering_P2_wf`, and
`Spec_thm_covering_P2_typeI = Spec.typeIStatement`) remain OPEN/RESIDUAL:
their proofs in Paper 1 v4.2 depend on `thm:main` (cyclic-box stretched-exponential
cancellation), `thm:level-base`, `thm:level-signed`, and `thm:typeI-level-one`
(`Spec.typeIStatement`, which is still `sorry` in the frozen `Spec.lean` tree).
-/

open scoped BigOperators
open Finset

namespace DigitSums.H1.Covering

/-! ## 1. Re-exports of proved H1 building blocks -/

/-- Unconditional Type II bilinear estimate (`Spec.typeIIStatement`), re-exported from H1. -/
theorem covering_P2_typeII_closed : Spec.typeIIStatement :=
  DigitSums.H1.typeII_proved

/-- Unconditional half-level `μ/λ` estimate (`Spec.muLambdaHalfStatement`), re-exported from H1. -/
theorem covering_P2_muLambdaHalf_closed : Spec.muLambdaHalfStatement :=
  DigitSums.H1.muLambdaHalf_proved

/-! ## 2. Structural lemmas for `IsWellFactorable` -/

/-- The identically zero weight is well-factorable of any level `D`. -/
theorem isWellFactorable_zero (D : ℝ) : IsWellFactorable D (fun _ => 0) := by
  intro D1 D2 _ _ _
  refine ⟨fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; simp
  · intro _ _; rfl
  · intro _; simp
  · intro _ _; rfl
  · intro q; simp

/-- The unit indicator `q ↦ if q = 1 then 1 else 0` is well-factorable of any level `D`. -/
theorem isWellFactorable_ind_one (D : ℝ) :
    IsWellFactorable D (fun q => if q = 1 then 1 else 0) := by
  intro D1 D2 hD1 hD2 _
  refine ⟨fun m => if m = 1 then 1 else 0, fun k => if k = 1 then 1 else 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro m; dsimp only; split_ifs <;> norm_num
  · intro m hm
    have hm1 : m ≠ 1 := by
      intro h; subst h; norm_num at hm; linarith
    simp [hm1]
  · intro k; dsimp only; split_ifs <;> norm_num
  · intro k hk
    have hk1 : k ≠ 1 := by
      intro h; subst h; norm_num at hk; linarith
    simp [hk1]
  · intro q
    by_cases hq : q = 1
    · subst hq; simp
    · dsimp only; rw [if_neg hq]
      symm
      refine Finset.sum_eq_zero fun d hd => ?_
      by_cases hd1 : d = 1
      · subst hd1
        simp only [Nat.div_one, ↓reduceIte, one_mul]
        exact if_neg hq
      · simp [hd1]

/-- Scaling a well-factorable weight by `|c| ≤ 1` preserves well-factorability. -/
theorem isWellFactorable_scale {D c : ℝ} {lam : ℕ → ℝ} (hc : |c| ≤ 1)
    (h : IsWellFactorable D lam) : IsWellFactorable D (fun q => c * lam q) := by
  intro D1 D2 hD1 hD2 hmul
  obtain ⟨α, β, hα1, hαs, hβ1, hβs, hconv⟩ := h D1 D2 hD1 hD2 hmul
  refine ⟨fun m => c * α m, β, ?_, ?_, hβ1, hβs, ?_⟩
  · intro m
    rw [abs_mul]
    calc |c| * |α m| ≤ 1 * 1 := mul_le_mul hc (hα1 m) (abs_nonneg _) (by norm_num)
      _ = 1 := one_mul 1
  · intro m hm; dsimp only; rw [hαs m hm, mul_zero]
  · intro q
    dsimp only
    rw [hconv q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by ring

/-- Well-factorability is monotone in the level `D ≤ D'` (for `1 ≤ D`). -/
theorem isWellFactorable_mono {D D' : ℝ} {lam : ℕ → ℝ} (hD : 1 ≤ D) (hle : D ≤ D')
    (h : IsWellFactorable D lam) : IsWellFactorable D' lam := by
  intro D1' D2' hD1' hD2' hmul'
  have hDpos : 0 < D := by linarith
  have hD1'_pos : 0 < D1' := by linarith
  by_cases hcase : D1' ≤ D
  · set D2 : ℝ := D / D1'
    have hD2_ge1 : 1 ≤ D2 := (one_le_div hD1'_pos).mpr hcase
    have hmul : D1' * D2 = D := mul_div_cancel₀ D hD1'_pos.ne'
    have hD2_le : D2 ≤ D2' := by
      have : D1' * D2 ≤ D1' * D2' := by rw [hmul, hmul']; exact hle
      exact le_of_mul_le_mul_left this hD1'_pos
    obtain ⟨α, β, hα1, hαs, hβ1, hβs, hconv⟩ := h D1' D2 hD1' hD2_ge1 hmul
    refine ⟨α, β, hα1, hαs, hβ1, ?_, hconv⟩
    intro k hk
    exact hβs k (lt_of_le_of_lt hD2_le hk)
  · push_neg at hcase
    obtain ⟨α, β, hα1, hαs, hβ1, hβs, hconv⟩ := h D 1 hD (le_refl 1) (mul_one D)
    refine ⟨α, β, hα1, ?_, hβ1, ?_, hconv⟩
    · intro m hm; exact hαs m (lt_trans hcase hm)
    · intro k hk; exact hβs k (lt_of_le_of_lt hD2' hk)

/-- Any well-factorable weight of level `D ≥ 1` vanishes at `q = 0`. -/
theorem isWellFactorable_zero_at_zero {D : ℝ} {lam : ℕ → ℝ} (hD : 1 ≤ D)
    (h : IsWellFactorable D lam) : lam 0 = 0 := by
  obtain ⟨α, β, _, _, _, _, hconv⟩ := h D 1 hD (le_refl 1) (mul_one D)
  rw [hconv 0]
  simp

/-- Any well-factorable weight of level `D ≥ 1` is supported on `q ≤ D`. -/
theorem isWellFactorable_support {D : ℝ} {lam : ℕ → ℝ} (hD : 1 ≤ D)
    (h : IsWellFactorable D lam) (q : ℕ) (hq : D < q) : lam q = 0 := by
  obtain ⟨α, β, _, hαs, _, hβs, hconv⟩ := h D 1 hD (le_refl 1) (mul_one D)
  rw [hconv q]
  refine Finset.sum_eq_zero fun d hd => ?_
  have hdvd : d ∣ q := Nat.dvd_of_mem_divisors hd
  have hq0 : q ≠ 0 := by
    intro h0; subst h0; norm_num at hq; linarith
  by_cases hk : q / d = 1
  · have hdq : d = q := by
      have h1 := Nat.mul_div_cancel' hdvd
      rw [hk, mul_one] at h1
      exact h1
    rw [hdq, hαs q hq, zero_mul]
  · have hkd_pos : 1 ≤ q / d := by
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hd_le : d ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hdvd
      exact Nat.div_pos hd_le hd_pos
    have hk_gt1 : (1 : ℝ) < ((q / d : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < q / d)
    rw [hβs (q / d) hk_gt1, mul_zero]

/-- Concrete non-vacuity witness for `IsWellFactorable`. -/
theorem covering_P2_wf_nonvacuity :
    ∃ lam : ℕ → ℝ, IsWellFactorable 10 lam ∧ lam 1 = 1 ∧ lam 11 = 0 := by
  refine ⟨fun q => if q = 1 then 1 else 0, isWellFactorable_ind_one 10, by simp, by simp⟩

/-! ## 3. Algebraic properties of `Spec.Delta` -/

/-- Discrepancy of the zero function is zero. -/
theorem delta_zero (L U q a : ℕ) : Spec.Delta (fun _ => 0) L U q a = 0 := by
  unfold Spec.Delta
  simp

/-- Discrepancy `Spec.Delta` is additive in the weight function. -/
theorem delta_add (f g : ℕ → ℂ) (L U q a : ℕ) :
    Spec.Delta (fun m => f m + g m) L U q a =
      Spec.Delta f L U q a + Spec.Delta g L U q a := by
  unfold Spec.Delta
  have h1 : (∑ n ∈ Finset.Icc L U, if n ≡ a [MOD q] then f n + g n else 0) =
      (∑ n ∈ Finset.Icc L U, if n ≡ a [MOD q] then f n else 0) +
      (∑ n ∈ Finset.Icc L U, if n ≡ a [MOD q] then g n else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  have h2 : (∑ n ∈ Finset.Icc L U, if Nat.Coprime n q then f n + g n else 0) =
      (∑ n ∈ Finset.Icc L U, if Nat.Coprime n q then f n else 0) +
      (∑ n ∈ Finset.Icc L U, if Nat.Coprime n q then g n else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  rw [h1, h2]; ring

/-- Discrepancy `Spec.Delta` is `ℂ`-linear in the weight function. -/
theorem delta_smul (c : ℂ) (f : ℕ → ℂ) (L U q a : ℕ) :
    Spec.Delta (fun m => c * f m) L U q a = c * Spec.Delta f L U q a := by
  unfold Spec.Delta
  have h1 : (∑ n ∈ Finset.Icc L U, if n ≡ a [MOD q] then c * f n else 0) =
      c * ∑ n ∈ Finset.Icc L U, if n ≡ a [MOD q] then f n else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  have h2 : (∑ n ∈ Finset.Icc L U, if Nat.Coprime n q then c * f n else 0) =
      c * ∑ n ∈ Finset.Icc L U, if Nat.Coprime n q then f n else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  rw [h1, h2]; ring

/-- At modulus `q = 1`, `Spec.Delta` vanishes identically for every function `f`. -/
theorem delta_q1_eq_zero (f : ℕ → ℂ) (L U a : ℕ) : Spec.Delta f L U 1 a = 0 := by
  unfold Spec.Delta
  simp [Nat.ModEq, Nat.mod_one]

end DigitSums.H1.Covering
