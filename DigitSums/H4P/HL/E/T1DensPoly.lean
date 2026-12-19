import DigitSums.H4P.HL.E.T1DensGen

/-!
# T1Dens (polynomial helpers): degree, coefficient and size bounds for the box forms
-/

open Finset MvPolynomial

namespace H4P.HL.E.T1Dens

variable {σ τ : Type*}

theorem exists_eval_ne_zero (P : MvPolynomial τ ℤ) (hP : P ≠ 0) : ∃ h : τ → ℤ, eval h P ≠ 0 := by
  by_contra hc
  push Not at hc
  exact hP (MvPolynomial.funext fun x => by simp [hc x])

theorem totalDegree_term_le (e : τ → σ) (R : MvPolynomial τ ℤ) (v : σ) {n : ℕ}
    (h : R.totalDegree ≤ n) : (rename e R * X v).totalDegree ≤ n + 1 :=
  (totalDegree_mul _ _).trans (add_le_add ((totalDegree_rename_le _ _).trans h)
    (totalDegree_X (R := ℤ) v).le)

theorem coeff_term_abs_le [DecidableEq σ] (e : τ → σ) (he : Function.Injective e)
    (R : MvPolynomial τ ℤ) (v : σ) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ s, |(R.coeff s : ℝ)| ≤ B)
    (s : σ →₀ ℕ) : |((rename e R * X v).coeff s : ℝ)| ≤ B := by
  rw [coeff_mul_X']
  split_ifs
  · exact coeff_rename_abs_le e he R hB0 hB _
  · simpa using hB0

theorem coeff_sum_abs_le {κ : Type*} (K : Finset κ) (F : κ → MvPolynomial σ ℤ) (B : κ → ℝ)
    (h : ∀ k ∈ K, ∀ s, |((F k).coeff s : ℝ)| ≤ B k) (s : σ →₀ ℕ) :
    |((∑ k ∈ K, F k).coeff s : ℝ)| ≤ ∑ k ∈ K, B k := by
  rw [coeff_sum]; push_cast
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => h k hk s)

theorem coeff_sub_abs_le (F G : MvPolynomial σ ℤ) {B B' : ℝ} (hF : ∀ s, |(F.coeff s : ℝ)| ≤ B)
    (hG : ∀ s, |(G.coeff s : ℝ)| ≤ B') (s : σ →₀ ℕ) : |((F - G).coeff s : ℝ)| ≤ B + B' := by
  rw [MvPolynomial.coeff_sub]; push_cast
  exact (abs_sub _ _).trans (add_le_add (hF s) (hG s))

theorem le_sum_self (s : τ →₀ ℕ) (i : τ) : s i ≤ s.sum (fun _ e => e) := by
  classical
  by_cases hi : i ∈ s.support
  · exact Finset.single_le_sum (f := fun j => s j) (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.1 hi]; exact Nat.zero_le _

theorem card_support_le [Fintype τ] (P : MvPolynomial τ ℤ) (n : ℕ) (hdeg : P.totalDegree ≤ n) :
    #P.support ≤ (n + 1) ^ Fintype.card τ := by
  classical
  have hlt : ∀ s ∈ P.support, ∀ i, s i < n + 1 := by
    intro s hs i
    have h1 := le_totalDegree hs
    have h2 := le_sum_self s i
    omega
  calc #P.support ≤ #(univ : Finset (τ → Fin (n + 1))) := by
        refine card_le_card_of_injOn (fun s => fun i => if h : s i < n + 1 then ⟨s i, h⟩ else 0)
          (fun _ _ => mem_univ _) ?_
        intro s hs s' hs' hss
        ext i
        have := congrFun hss i
        simp only [dif_pos (hlt s hs i), dif_pos (hlt s' hs' i)] at this
        exact Fin.mk.inj this
    _ = (n + 1) ^ Fintype.card τ := by simp

/-- `|P(h)| ≤ (n+1)^{|τ|} B M^n` for `deg P ≤ n`, coefficients `≤ B`, `|h_i| ≤ M`, `M ≥ 1`. -/
theorem abs_eval_le [Fintype τ] (P : MvPolynomial τ ℤ) (n : ℕ) (hdeg : P.totalDegree ≤ n)
    {B : ℝ} (hB : ∀ s, |(P.coeff s : ℝ)| ≤ B) {Mr : ℝ} (hM1 : 1 ≤ Mr) (h : τ → ℤ)
    (hh : ∀ i, |(h i : ℝ)| ≤ Mr) :
    |((eval h P : ℤ) : ℝ)| ≤ ((n + 1) ^ Fintype.card τ : ℕ) * B * Mr ^ n := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  rw [eval_eq]; push_cast
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ s ∈ P.support, |(P.coeff s : ℝ) * ∏ i ∈ s.support, (h i : ℝ) ^ s i| ≤ B * Mr ^ n := by
    intro s hs
    rw [abs_mul, abs_prod]
    refine mul_le_mul (hB s) ?_ (by positivity) hB0
    calc ∏ i ∈ s.support, |(h i : ℝ) ^ s i| ≤ ∏ i ∈ s.support, Mr ^ s i := by
          refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hh i) _
      _ = Mr ^ (∑ i ∈ s.support, s i) := prod_pow_eq_pow_sum _ _ _
      _ ≤ Mr ^ n := pow_le_pow_right₀ hM1 ((le_totalDegree hs).trans hdeg)
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast card_support_le P n hdeg

end H4P.HL.E.T1Dens
