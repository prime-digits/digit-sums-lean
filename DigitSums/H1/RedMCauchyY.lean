import Mathlib
import DigitSums.H1.RedMPerronSep

/-!
# Cauchy in the long variable `y` with a majorant (`prop:both`, ll. 2109–2114)

Source: `/tmp/final/P1.tex`, proof of `prop:both`, ll. 2109–2114: "Cauchy in `y` with a
nonnegative smooth majorant `V(y/B)` of compact support bounds the normalized square by
`(1/(BA²)) Σ_{q₁,q₂} |G(q₁,q₂)|`. Here `G` sums `c_m c̄_{m'} V(y/B) e(α(m - m')y)` with
`my ≡ b_{q₁}, m'y ≡ b_{q₂}` in the respective moduli."

`cauchy_y` is the inequality before normalization, for an arbitrary finite set of moduli, an
arbitrary weight `V ≥ 0` on a finite set `Y' ⊇ Y` with `V ≥ 1` on `Y`:
`(Σ_q |Σ_{m∈X, y∈Y, my≡b_q (q)} c_m d_y e(αmy)|)² ≤ (Σ_{y∈Y} |d_y|²) Σ_{q₁,q₂} |G(q₁,q₂)|`,
`G(q₁,q₂) = Σ_{m,m'∈X} c_m c̄_{m'} Σ_{y∈Y'} V(y) 1_{my≡b_{q₁}(q₁), m'y≡b_{q₂}(q₂)}
 e(αmy) e(-αm'y)`. With `|d_y| ≤ N^{o(1)}` the first factor is `≤ B N^{o(1)}` and dividing by
`N² = (AB)²` gives the text's normalized square. `cauchy_y_free` restates it for `bothFree`.

Rigor: proved in Lean (standard axioms).
-/

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

namespace DigitSums.H1.RedM

/-- The correlation `G(q₁, q₂)` of `prop:both` (l. 2112), with weight `V` on `Y'`. -/
def cauchyG (X Y' : Finset ℕ) (V : ℕ → ℝ) (α : ℝ) (c : ℕ → ℂ) (b : ℕ → ℕ) (q1 q2 : ℕ) : ℂ :=
  ∑ m ∈ X, ∑ m' ∈ X, c m * conj (c m') * ∑ y ∈ Y', (V y : ℂ) *
    (if m * y ≡ b q1 [MOD q1] ∧ m' * y ≡ b q2 [MOD q2]
      then Spec.e (α * (m * y : ℕ)) * conj (Spec.e (α * (m' * y : ℕ))) else 0)

/-- The inner sum for one modulus (the `bothFree` shape for general index sets). -/
def innerXY (X Y : Finset ℕ) (α : ℝ) (c d : ℕ → ℂ) (b : ℕ → ℕ) (q : ℕ) : ℂ :=
  ∑ m ∈ X, ∑ y ∈ Y, if m * y ≡ b q [MOD q] then c m * d y * Spec.e (α * (m * y : ℕ)) else 0

/-- A phase `ε` with `|ε| ≤ 1` and `ε z = |z|`. -/
def unitPhase (z : ℂ) : ℂ := if z = 0 then 0 else conj z / (‖z‖ : ℂ)

lemma unitPhase_mul (z : ℂ) : unitPhase z * z = (‖z‖ : ℂ) := by
  unfold unitPhase
  split_ifs with h
  · simp [h]
  · have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 h)
    field_simp
    rw [Complex.conj_mul']

lemma norm_unitPhase_le (z : ℂ) : ‖unitPhase z‖ ≤ 1 := by
  unfold unitPhase
  split_ifs with h
  · simp
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_ne_zero_iff.2 h)]

/-- Reordering of a fivefold finite sum. -/
lemma sum5_perm {ι : Type*} (Y' Qs X : Finset ι) (f : ι → ι → ι → ι → ι → ℂ) :
    ∑ y ∈ Y', ∑ a ∈ Qs, ∑ b ∈ X, ∑ c ∈ Qs, ∑ d ∈ X, f y a b c d
      = ∑ c ∈ Qs, ∑ a ∈ Qs, ∑ d ∈ X, ∑ b ∈ X, ∑ y ∈ Y', f y a b c d := by
  calc _ = ∑ a ∈ Qs, ∑ y ∈ Y', ∑ b ∈ X, ∑ c ∈ Qs, ∑ d ∈ X, f y a b c d := Finset.sum_comm
    _ = ∑ a ∈ Qs, ∑ b ∈ X, ∑ y ∈ Y', ∑ c ∈ Qs, ∑ d ∈ X, f y a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a ∈ Qs, ∑ b ∈ X, ∑ c ∈ Qs, ∑ y ∈ Y', ∑ d ∈ X, f y a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a ∈ Qs, ∑ b ∈ X, ∑ c ∈ Qs, ∑ d ∈ X, ∑ y ∈ Y', f y a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a ∈ Qs, ∑ c ∈ Qs, ∑ b ∈ X, ∑ d ∈ X, ∑ y ∈ Y', f y a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c ∈ Qs, ∑ a ∈ Qs, ∑ b ∈ X, ∑ d ∈ X, ∑ y ∈ Y', f y a b c d := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- **Cauchy in `y` with a majorant** (`prop:both`, ll. 2109–2114).
Rigor: proved in Lean (standard axioms). -/
theorem cauchy_y (Qs X Y Y' : Finset ℕ) (hY : Y ⊆ Y') (V : ℕ → ℝ) (hV0 : ∀ y ∈ Y', 0 ≤ V y)
    (hV1 : ∀ y ∈ Y, 1 ≤ V y) (α : ℝ) (c d : ℕ → ℂ) (b : ℕ → ℕ) :
    (∑ q ∈ Qs, ‖innerXY X Y α c d b q‖) ^ 2
      ≤ (∑ y ∈ Y, ‖d y‖ ^ 2) * ∑ q1 ∈ Qs, ∑ q2 ∈ Qs, ‖cauchyG X Y' V α c b q1 q2‖ := by
  classical
  set ε : ℕ → ℂ := fun q => unitPhase (innerXY X Y α c d b q) with hε
  set P : ℕ → ℕ → ℕ → ℂ := fun q m y =>
    if m * y ≡ b q [MOD q] then c m * Spec.e (α * (m * y : ℕ)) else 0 with hP
  set H : ℕ → ℂ := fun y => ∑ q ∈ Qs, ε q * ∑ m ∈ X, P q m y with hH
  have hF : ∀ q, innerXY X Y α c d b q = ∑ y ∈ Y, d y * ∑ m ∈ X, P q m y := by
    intro q
    unfold innerXY
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [hP]
    split_ifs <;> ring
  have hS : ((∑ q ∈ Qs, ‖innerXY X Y α c d b q‖ : ℝ) : ℂ) = ∑ y ∈ Y, d y * H y := by
    push_cast
    have hmul : ∀ q, ε q * innerXY X Y α c d b q = (‖innerXY X Y α c d b q‖ : ℂ) :=
      fun q => unitPhase_mul _
    simp_rw [← hmul]
    simp only [hH, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hF q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have hS0 : 0 ≤ ∑ q ∈ Qs, ‖innerXY X Y α c d b q‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  -- Cauchy–Schwarz
  have hCS : (∑ q ∈ Qs, ‖innerXY X Y α c d b q‖) ^ 2
      ≤ (∑ y ∈ Y, ‖d y‖ ^ 2) * ∑ y ∈ Y, ‖H y‖ ^ 2 := by
    have h1 : ∑ q ∈ Qs, ‖innerXY X Y α c d b q‖ ≤ ∑ y ∈ Y, ‖d y‖ * ‖H y‖ := by
      have := congrArg (fun z : ℂ => ‖z‖) hS
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS0] at this
      rw [this]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl fun y _ => norm_mul _ _
    calc _ ≤ (∑ y ∈ Y, ‖d y‖ * ‖H y‖) ^ 2 := pow_le_pow_left₀ hS0 h1 2
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  -- extend to `Y'` with weight `V`
  have hext : ∑ y ∈ Y, ‖H y‖ ^ 2 ≤ ∑ y ∈ Y', V y * ‖H y‖ ^ 2 := by
    calc ∑ y ∈ Y, ‖H y‖ ^ 2 ≤ ∑ y ∈ Y, V y * ‖H y‖ ^ 2 :=
          Finset.sum_le_sum fun y hy => le_mul_of_one_le_left (sq_nonneg _) (hV1 y hy)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hY fun y hy _ =>
          mul_nonneg (hV0 y hy) (sq_nonneg _)
  -- expand the weighted square
  have hexp : ((∑ y ∈ Y', V y * ‖H y‖ ^ 2 : ℝ) : ℂ)
      = ∑ q1 ∈ Qs, ∑ q2 ∈ Qs, ε q1 * conj (ε q2) * cauchyG X Y' V α c b q1 q2 := by
    push_cast
    have hsq : ∀ y, ((‖H y‖ : ℂ)) ^ 2 = H y * conj (H y) := fun y => (Complex.mul_conj' _).symm
    simp_rw [hsq]
    simp only [hH, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, cauchyG]
    -- reorder: y outermost on the left, innermost on the right
    rw [sum5_perm]
    refine Finset.sum_congr rfl fun q1 _ => Finset.sum_congr rfl fun q2 _ =>
      Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ =>
      Finset.sum_congr rfl fun y _ => ?_
    simp only [hP]
    by_cases h1 : m * y ≡ b q1 [MOD q1] <;> by_cases h2 : m' * y ≡ b q2 [MOD q2] <;>
      simp [h1, h2] <;> ring
  have hG : ∑ y ∈ Y', V y * ‖H y‖ ^ 2
      ≤ ∑ q1 ∈ Qs, ∑ q2 ∈ Qs, ‖cauchyG X Y' V α c b q1 q2‖ := by
    have h0 : 0 ≤ ∑ y ∈ Y', V y * ‖H y‖ ^ 2 :=
      Finset.sum_nonneg fun y hy => mul_nonneg (hV0 y hy) (sq_nonneg _)
    have := congrArg (fun z : ℂ => ‖z‖) hexp
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0] at this
    rw [this]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q1 _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q2 _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have e1 := norm_unitPhase_le (innerXY X Y α c d b q1)
    have e2 := norm_unitPhase_le (innerXY X Y α c d b q2)
    calc ‖ε q1‖ * ‖ε q2‖ * ‖cauchyG X Y' V α c b q1 q2‖
        ≤ 1 * 1 * ‖cauchyG X Y' V α c b q1 q2‖ := by
          gcongr
      _ = _ := by ring
  have hd0 : 0 ≤ ∑ y ∈ Y, ‖d y‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc _ ≤ (∑ y ∈ Y, ‖d y‖ ^ 2) * ∑ y ∈ Y, ‖H y‖ ^ 2 := hCS
    _ ≤ (∑ y ∈ Y, ‖d y‖ ^ 2) * ∑ y ∈ Y', V y * ‖H y‖ ^ 2 := mul_le_mul_of_nonneg_left hext hd0
    _ ≤ _ := mul_le_mul_of_nonneg_left hG hd0

/-- `cauchy_y` for the inner sums `bothFree` of `prop:both`, with `Y = (B, 2B]`, `B = N/A`.
Rigor: proved in Lean (standard axioms). -/
theorem cauchy_y_free (A N α Q : ℝ) (c d : ℕ → ℂ) (b : ℕ → ℕ) (Y' : Finset ℕ)
    (hY : Spec.dy (N / A) ⊆ Y') (V : ℕ → ℝ) (hV0 : ∀ y ∈ Y', 0 ≤ V y)
    (hV1 : ∀ y ∈ Spec.dy (N / A), 1 ≤ V y) :
    (∑ q ∈ Spec.dyadic Q, ‖bothFree A N α c d q (b q)‖) ^ 2
      ≤ (∑ y ∈ Spec.dy (N / A), ‖d y‖ ^ 2) * ∑ q1 ∈ Spec.dyadic Q, ∑ q2 ∈ Spec.dyadic Q,
          ‖cauchyG (Spec.dy A) Y' V α c b q1 q2‖ :=
  cauchy_y (Spec.dyadic Q) (Spec.dy A) (Spec.dy (N / A)) Y' hY V hV0 hV1 α c d b

end DigitSums.H1.RedM
