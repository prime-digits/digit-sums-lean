import DigitSums.H1.SH.Vaughan
import DigitSums.H1.UncondTwoSidedChar

/-!
# Step 2 of `CharSmoothedStatement` (Q12961): Vaughan's identity with a non-multiplicative weight

For a Dirichlet character `χ` (completely multiplicative `lam`) and an *arbitrary* weight
`F : ℕ → ℂ` (in the application `F = Fsm b α kt kl φ N`, a function of `n` that is not
multiplicative), the sums `∑_{n ≤ X} f(n) χ(n) F(n)`, `f ∈ {Λ, μ, 1_P}`, equal
the short head `∑_{n ≤ U}` plus the Vaughan Type I / Type II sums in which the weight enters only
as `F(mk)` for `mk > U` (`Gcut U F`).  `1_P` goes through `Λ` with the weight `F / log`, with an
explicit remainder supported on proper prime powers.
No `sorry`, no `axiom`.
-/

open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

noncomputable section
namespace DigitSums.H1.SH

/-- The weight restricted to `n > U`. -/
def Gcut (U : ℕ) (F : ℕ → ℂ) (n : ℕ) : ℂ := if U < n then F n else 0

lemma Gcut_eq_zero (U : ℕ) (F : ℕ → ℂ) : ∀ n, n ≤ U → Gcut U F n = 0 := by
  intro n hn; simp [Gcut, not_lt.mpr hn]

/-- Head/tail split of a weighted sum at `U`. -/
lemma sum_head_tail (g : ℕ → ℂ) (F : ℕ → ℂ) (U X : ℕ) :
    ∑ n ∈ Icc 1 X, g n * F n
      = ∑ n ∈ Icc 1 X, (if n ≤ U then g n * F n else 0) + ∑ n ∈ Icc 1 X, g n * Gcut U F n := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  by_cases h : n ≤ U
  · simp [Gcut, h, not_lt.mpr h]
  · simp [Gcut, h, not_le.mp h]

/-- **Vaughan for `Λ` with an arbitrary weight `F`** (twist `lam` completely multiplicative). -/
theorem vaughan_lambda_weighted (U X : ℕ) (hU : 1 ≤ U) (lam : ℕ → ℂ)
    (hlam : ∀ m n, lam (m * n) = lam m * lam n) (F : ℕ → ℂ) :
    ∑ n ∈ Icc 1 X, (Λ n : ℂ) * lam n * F n
      = ∑ n ∈ Icc 1 X, (if n ≤ U then (Λ n : ℂ) * lam n * F n else 0)
        + ( ∑ b ∈ Icc 1 U, (μ b : ℂ) * lam b *
              ∑ k ∈ Icc 1 (X / b), lam k * (Real.log k : ℂ) * Gcut U F (b * k)
          - ∑ ℓ ∈ Icc 1 (U ^ 2), (cI U ℓ : ℂ) * lam ℓ *
              ∑ k ∈ Icc 1 (X / ℓ), lam k * Gcut U F (ℓ * k)
          + ∑ m ∈ Icc 1 X, ∑ k ∈ Icc 1 (X / m),
              (aII U m : ℂ) * (bIILam U k : ℂ) * lam m * lam k * Gcut U F (m * k)) := by
  have h := vaughan_lambda U X hU lam hlam (Gcut U F) (Gcut_eq_zero U F)
  rw [← h]
  exact sum_head_tail (fun n => (Λ n : ℂ) * lam n) F U X

/-- **Vaughan for `μ` with an arbitrary weight `F`.** -/
theorem vaughan_moebius_weighted (U X : ℕ) (hU : 1 ≤ U) (lam : ℕ → ℂ)
    (hlam : ∀ m n, lam (m * n) = lam m * lam n) (F : ℕ → ℂ) :
    ∑ n ∈ Icc 1 X, (μ n : ℂ) * lam n * F n
      = ∑ n ∈ Icc 1 X, (if n ≤ U then (μ n : ℂ) * lam n * F n else 0)
        + ( - ∑ ℓ ∈ Icc 1 (U ^ 2), (mmI U ℓ : ℂ) * lam ℓ *
              ∑ k ∈ Icc 1 (X / ℓ), lam k * Gcut U F (ℓ * k)
          + ∑ m ∈ Icc 1 X, ∑ k ∈ Icc 1 (X / m),
              (aII U m : ℂ) * (bIIMu U k : ℂ) * lam m * lam k * Gcut U F (m * k)) := by
  have h := vaughan_moebius U X hU lam hlam (Gcut U F) (Gcut_eq_zero U F)
  rw [← h]
  exact sum_head_tail (fun n => (μ n : ℂ) * lam n) F U X

/-- The prime indicator through `Λ`: pointwise, with the weight `F / log`. -/
lemma primeInd_pointwise (lam F : ℕ → ℂ) (n : ℕ) :
    DigitSums.H1.Spec.primeInd n * lam n * F n
      = (Λ n : ℂ) * lam n * (F n / (Real.log n : ℂ))
        - (if n.Prime then 0 else (Λ n : ℂ) * lam n * (F n / (Real.log n : ℂ))) := by
  by_cases hp : n.Prime
  · have hl : (Real.log n : ℂ) ≠ 0 := by
      have : Real.log n ≠ 0 := by
        have h2 : (1 : ℝ) < n := by exact_mod_cast hp.one_lt
        exact (Real.log_pos h2).ne'
      exact_mod_cast this
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
    simp only [DigitSums.H1.Spec.primeInd, hp, ↓reduceIte]
    field_simp
    ring
  · simp [DigitSums.H1.Spec.primeInd, hp]

/-- The remainder in `primeInd_pointwise` is supported on proper prime powers. -/
lemma primeInd_remainder_support (n : ℕ) (hp : ¬ n.Prime) (hΛ : (Λ n) ≠ 0) :
    IsPrimePow n ∧ ¬ n.Prime :=
  ⟨ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ, hp⟩

/-- **`1_P` as `Λ` with weight `F/log`, plus a proper-prime-power remainder.** -/
theorem primeInd_sum_eq (lam F : ℕ → ℂ) (X : ℕ) :
    ∑ n ∈ Icc 1 X, DigitSums.H1.Spec.primeInd n * lam n * F n
      = ∑ n ∈ Icc 1 X, (Λ n : ℂ) * lam n * (F n / (Real.log n : ℂ))
        - ∑ n ∈ Icc 1 X, (if n.Prime then 0
            else (Λ n : ℂ) * lam n * (F n / (Real.log n : ℂ))) := by
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun n _ => primeInd_pointwise lam F n

/-- **Vaughan for `1_P` with an arbitrary weight `F`** (the `Λ` identity at weight `F / log`;
the remainder is the sum over non-primes, supported on proper prime powers). -/
theorem vaughan_primeInd_weighted (U X : ℕ) (hU : 1 ≤ U) (lam : ℕ → ℂ)
    (hlam : ∀ m n, lam (m * n) = lam m * lam n) (F : ℕ → ℂ) :
    ∑ n ∈ Icc 1 X, DigitSums.H1.Spec.primeInd n * lam n * F n
      = ( ∑ n ∈ Icc 1 X, (if n ≤ U then (Λ n : ℂ) * lam n * (F n / (Real.log n : ℂ)) else 0)
        + ( ∑ b ∈ Icc 1 U, (μ b : ℂ) * lam b *
              ∑ k ∈ Icc 1 (X / b), lam k * (Real.log k : ℂ) *
                Gcut U (fun n => F n / (Real.log n : ℂ)) (b * k)
          - ∑ ℓ ∈ Icc 1 (U ^ 2), (cI U ℓ : ℂ) * lam ℓ *
              ∑ k ∈ Icc 1 (X / ℓ), lam k * Gcut U (fun n => F n / (Real.log n : ℂ)) (ℓ * k)
          + ∑ m ∈ Icc 1 X, ∑ k ∈ Icc 1 (X / m),
              (aII U m : ℂ) * (bIILam U k : ℂ) * lam m * lam k *
                Gcut U (fun n => F n / (Real.log n : ℂ)) (m * k)))
        - ∑ n ∈ Icc 1 X, (if n.Prime then 0
            else (Λ n : ℂ) * lam n * (F n / (Real.log n : ℂ))) := by
  rw [primeInd_sum_eq lam F X]
  rw [vaughan_lambda_weighted U X hU lam hlam (fun n => F n / (Real.log n : ℂ))]

/-- Character specialisation: `lam n = χ (n : ZMod q)` is completely multiplicative. -/
lemma chi_completely_multiplicative {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ∀ m n : ℕ, (fun k : ℕ => χ (k : ZMod q)) (m * n)
      = (fun k : ℕ => χ (k : ZMod q)) m * (fun k : ℕ => χ (k : ZMod q)) n := by
  intro m n; simp [Nat.cast_mul, map_mul]

/-- **The character sum of `f · Fsm` in the shape of `CharSmoothedStatement`, `f = Λ`**:
`∑_{n ≤ y} χ(n) (Λ_ℂ n · Fsm n)` equals the head plus the Vaughan Type I / Type II sums,
with `Fsm` entering only through `Gcut U (Fsm …) (mk)`. -/
theorem vaughan_Fsm_vonMangoldt {q : ℕ} (χ : DirichletCharacter ℂ q) (U y : ℕ) (hU : 1 ≤ U)
    (b : ℕ) (α : ℝ) (kt kl : ℕ) (φ : ℝ → ℝ) (N : ℝ) :
    ∑ n ∈ Icc 1 y, χ (n : ZMod q) *
        (DigitSums.H1.Spec.vonMangoldtC n * DigitSums.H1.UncondTwoSided.Fsm b α kt kl φ N n)
      = ∑ n ∈ Icc 1 y, (if n ≤ U then (Λ n : ℂ) * χ (n : ZMod q) *
            DigitSums.H1.UncondTwoSided.Fsm b α kt kl φ N n else 0)
        + ( ∑ b' ∈ Icc 1 U, (μ b' : ℂ) * χ (b' : ZMod q) *
              ∑ k ∈ Icc 1 (y / b'), χ (k : ZMod q) * (Real.log k : ℂ) *
                Gcut U (DigitSums.H1.UncondTwoSided.Fsm b α kt kl φ N) (b' * k)
          - ∑ ℓ ∈ Icc 1 (U ^ 2), (cI U ℓ : ℂ) * χ (ℓ : ZMod q) *
              ∑ k ∈ Icc 1 (y / ℓ), χ (k : ZMod q) *
                Gcut U (DigitSums.H1.UncondTwoSided.Fsm b α kt kl φ N) (ℓ * k)
          + ∑ m ∈ Icc 1 y, ∑ k ∈ Icc 1 (y / m),
              (aII U m : ℂ) * (bIILam U k : ℂ) * χ (m : ZMod q) * χ (k : ZMod q) *
                Gcut U (DigitSums.H1.UncondTwoSided.Fsm b α kt kl φ N) (m * k)) := by
  have h := vaughan_lambda_weighted U y hU (fun k : ℕ => χ (k : ZMod q))
    (chi_completely_multiplicative χ) (DigitSums.H1.UncondTwoSided.Fsm b α kt kl φ N)
  rw [← h]
  refine sum_congr rfl fun n _ => ?_
  simp only [DigitSums.H1.Spec.vonMangoldtC]
  ring

/-- Same for `f = μ`. -/
theorem vaughan_Fsm_moebius {q : ℕ} (χ : DirichletCharacter ℂ q) (U y : ℕ) (hU : 1 ≤ U)
    (b : ℕ) (α : ℝ) (kt kl : ℕ) (φ : ℝ → ℝ) (N : ℝ) :
    ∑ n ∈ Icc 1 y, χ (n : ZMod q) *
        (DigitSums.H1.Spec.moebiusC n * DigitSums.H1.UncondTwoSided.Fsm b α kt kl φ N n)
      = ∑ n ∈ Icc 1 y, (if n ≤ U then (μ n : ℂ) * χ (n : ZMod q) *
            DigitSums.H1.UncondTwoSided.Fsm b α kt kl φ N n else 0)
        + ( - ∑ ℓ ∈ Icc 1 (U ^ 2), (mmI U ℓ : ℂ) * χ (ℓ : ZMod q) *
              ∑ k ∈ Icc 1 (y / ℓ), χ (k : ZMod q) *
                Gcut U (DigitSums.H1.UncondTwoSided.Fsm b α kt kl φ N) (ℓ * k)
          + ∑ m ∈ Icc 1 y, ∑ k ∈ Icc 1 (y / m),
              (aII U m : ℂ) * (bIIMu U k : ℂ) * χ (m : ZMod q) * χ (k : ZMod q) *
                Gcut U (DigitSums.H1.UncondTwoSided.Fsm b α kt kl φ N) (m * k)) := by
  have h := vaughan_moebius_weighted U y hU (fun k : ℕ => χ (k : ZMod q))
    (chi_completely_multiplicative χ) (DigitSums.H1.UncondTwoSided.Fsm b α kt kl φ N)
  rw [← h]
  refine sum_congr rfl fun n _ => ?_
  simp only [DigitSums.H1.Spec.moebiusC]
  ring

end DigitSums.H1.SH

#print axioms DigitSums.H1.SH.vaughan_lambda_weighted
#print axioms DigitSums.H1.SH.vaughan_moebius_weighted
#print axioms DigitSums.H1.SH.vaughan_primeInd_weighted
#print axioms DigitSums.H1.SH.chi_completely_multiplicative
#print axioms DigitSums.H1.SH.vaughan_Fsm_vonMangoldt
#print axioms DigitSums.H1.SH.vaughan_Fsm_moebius
