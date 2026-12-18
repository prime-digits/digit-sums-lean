import DigitSums.H4P.HL.C_U6

/-!
# T12 (Duet E seat): Paper 4 Corollary 1.4 — assembly from the twisted correlation bound

STATUS: **DRAFT** (written, not compiled: `/home/claude/gate/READY` did not exist).

Paper: `H4-final-v7.3.tex`, `cor:prime-tuples`, statement l.113–120, proof l.461 (second
paragraph of the joint proof of Theorem 1.3 and Corollary 1.4).

Target: `H4P.SpecHL.prime_tuples` (statements only; its docstring records reading F16 and that it
omits the "combined with [MTW26, Thm 1.1]" sentence, which needs an outside asymptotic).

The paper's proof has three steps:
1. character expansion of the congruence indicators, nonresonance for `(m_i, b_i − 1) = 1`
   (node U6, Duet C `HL/C_U6.lean`, REPORTED proved: `tuples_discrepancy_le`);
2. PET induction + [KKL26, Thm 1.1]: each twisted correlation is `≪ ‖f̃_{i₀}‖_{U^r}^{c} + N^{-c'}`
   (node U5, OPEN; NEW INPUT REQUEST for [KKL26, Thm 1.1]);
3. Theorem 1.3 for the nonresonant slot (node T13, OPEN through T13b).
Steps 2–3 together give `CorrBoundU` below (node T14b, OPEN). This file proves the assembly
`CorrBoundU → prime_tuples` (node T14a): it is step 1 plus summing over the finitely many
nontrivial character tuples.
-/

open Finset Polynomial

namespace H4P.HL.E.T12

open H4P.SpecHL DigitSums.H4P.HL.C

/-- **Node T14b (OPEN).** Every nontrivial twisted correlation
`Corr(τ) = ∑_{x≤N, h≤H} ∏_i Λ(x+Q_i(h)) e(τ_i s_{b_i}(P_i(x+Q_i(h)))/m_i)` (Duet C's `corrT`)
is `≤ C H N^{1-δ}`, with one `δ` and `C` for all `τ ≠ 0` (finitely many, so a uniform `δ` is
no loss), uniformly for `κ₁ N^{1/d} ≤ H ≤ κ₂ N^{1/d}`. -/
def CorrBoundU {ℓ : ℕ} (d : ℕ) (Q P : Fin ℓ → ℤ[X]) (b m : Fin ℓ → ℕ) (κ₁ κ₂ : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∀ τ ∈ (tuplesT m).erase (fun _ => 0),
    ∀ N : ℕ, 1 ≤ N → ∀ H : ℕ,
      κ₁ * (N : ℝ) ^ (1 / (d : ℝ)) ≤ H → (H : ℝ) ≤ κ₂ * (N : ℝ) ^ (1 / (d : ℝ)) →
        ‖corrT Q P b m N H τ‖ ≤ C * H * (N : ℝ) ^ (1 - δ)

/-- **Node T14a.** The conclusion of `SpecHL.prime_tuples` from `CorrBoundU`. -/
theorem prime_tuples_conclusion_of_corr {ℓ : ℕ} (d : ℕ) (Q P : Fin ℓ → ℤ[X])
    (b m a : Fin ℓ → ℕ) (hm : ∀ i, 1 ≤ m i) (κ₁ κ₂ : ℝ) (h : CorrBoundU d Q P b m κ₁ κ₂) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ H : ℕ,
      κ₁ * (N : ℝ) ^ (1 / (d : ℝ)) ≤ H → (H : ℝ) ≤ κ₂ * (N : ℝ) ^ (1 / (d : ℝ)) →
        |∑ x ∈ Icc 1 N, ∑ h ∈ Icc 1 H, ∏ i, vMZ ((x : ℤ) + (Q i).eval (h : ℤ)) *
              (if sb (b i) ((P i).eval ((x : ℤ) + (Q i).eval (h : ℤ))) % m i = a i % m i
                then 1 else 0)
          - (∏ i, (1 / (m i : ℝ))) *
              ∑ x ∈ Icc 1 N, ∑ h ∈ Icc 1 H, ∏ i, vMZ ((x : ℤ) + (Q i).eval (h : ℤ))|
          ≤ C * H * (N : ℝ) ^ (1 - δ) := by
  obtain ⟨δ, hδ, C, hC⟩ := h
  have hK0 : 0 ≤ ∏ i, (1 / (m i : ℝ)) :=
    prod_nonneg fun i _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
  refine ⟨δ, hδ, (((tuplesT m).erase (fun _ => 0)).card : ℝ) * (∏ i, (1 / (m i : ℝ))) * max C 0,
    ?_⟩
  intro N hN H h1 h2
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine (tuples_discrepancy_le Q P b m a hm N H).trans ?_
  calc ∑ τ ∈ (tuplesT m).erase (fun _ => 0), (∏ i, (1 / (m i : ℝ))) * ‖corrT Q P b m N H τ‖
      ≤ ∑ τ ∈ (tuplesT m).erase (fun _ => 0),
          (∏ i, (1 / (m i : ℝ))) * (max C 0 * H * (N : ℝ) ^ (1 - δ)) := by
        refine sum_le_sum fun τ hτ => mul_le_mul_of_nonneg_left ?_ hK0
        refine (hC τ hτ N hN H h1 h2).trans ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
          (Real.rpow_nonneg hN0.le _)
    _ = (((tuplesT m).erase (fun _ => 0)).card : ℝ) * (∏ i, (1 / (m i : ℝ))) * max C 0
          * H * (N : ℝ) ^ (1 - δ) := by
        rw [sum_const, nsmul_eq_mul]; ring

/-- **Corollary 1.4 (`SpecHL.prime_tuples`, exact type) from node T14b.** CONDITIONAL on
`CorrBoundU` for all admissible data. -/
theorem prime_tuples_of_corr
    (h : ∀ d : ℕ, 1 ≤ d → ∀ (ℓ : ℕ) (Q : Fin ℓ → ℤ[X]), (∀ i, (Q i).natDegree ≤ d) →
      (∀ i i', i ≠ i' → (Q i).coeff d ≠ (Q i').coeff d) →
      ∀ P : Fin ℓ → ℤ[X], (∀ i, 1 ≤ (P i).natDegree ∧ 0 < (P i).leadingCoeff) →
      ∀ b m : Fin ℓ → ℕ, (∀ i, 2 ≤ b i) → (∀ i, 1 ≤ m i) →
      (∀ i, Nat.Coprime (m i) (b i - 1)) →
      ∀ κ₁ κ₂ : ℝ, 0 < κ₁ → κ₁ ≤ κ₂ → CorrBoundU d Q P b m κ₁ κ₂) :
    type_of% @H4P.SpecHL.prime_tuples := by
  intro d hd ℓ Q hQdeg hQ P hP b m a hb hm hcop κ₁ κ₂ hκ₁ hκ
  exact prime_tuples_conclusion_of_corr d Q P b m a hm κ₁ κ₂
    (h d hd ℓ Q hQdeg hQ P hP b m hb hm hcop κ₁ κ₂ hκ₁ hκ)

end H4P.HL.E.T12

#print axioms H4P.HL.E.T12.prime_tuples_conclusion_of_corr
#print axioms H4P.HL.E.T12.prime_tuples_of_corr
