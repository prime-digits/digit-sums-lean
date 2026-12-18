import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs
import DigitSums.H4.GelfondOfPrimes
import DigitSums.H4.LinearDigit

open Finset

namespace H4

/-- the bound for one fixed `b`, `P`, with weight `w`. -/
def GLBound (w : Spec.Weight) (b : ℕ) (P : Polynomial ℤ) : Prop :=
  ∀ (γ : ℝ) (_ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ),
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
      ∀ R : Polynomial ℝ, R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', (w.f n : ℂ) * Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * (N : ℝ) ^ (1 - c)

lemma gl_term_small (w : Spec.Weight) (hfn : ∀ n, ‖(w.f n : ℂ)‖ ≤ 1)
    (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (hw : GLBound w b P) (m : ℕ) (hm : 1 ≤ m) (hcop : Nat.Coprime m (b - 1)) (r j : ℕ) (hj1 : 1 ≤ j) (hjm : j < m) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ C : ℝ, ∀ N : ℕ,
      ‖∑ n ∈ range N, (w.f n : ℂ) * Spec.e
          ((j : ℝ) * ((((Spec.sb b (P.eval (n : ℤ)) : ℤ) - (r : ℤ) : ℤ) : ℝ)) / m)‖
        ≤ C * ((N : ℝ) + 1) ^ (1 - c) := by
  obtain ⟨c, hc, C, N₀, h⟩ := hw ((j : ℝ) / m)
    (not_int_of_coprime b hb m hm hcop j hj1 hjm) 0
  set f : ℕ → ℂ := fun n => (w.f n : ℂ) * Spec.e (((j : ℝ) / m) * (Spec.sb b (P.eval (n : ℤ)) : ℝ)
      + (Polynomial.C (-((j : ℝ) * r / m))).eval (n : ℝ)) with hf_def
  have hf : ∀ n, ‖f n‖ ≤ 1 := by
    intro n; simp only [f, norm_mul, norm_e, mul_one]; exact hfn n
  obtain ⟨c', hc', C', hC'⟩ := dyadic_to_range f hf c C hc N₀ (by
    intro N hN a a' ha ha'
    exact h N hN a a' ha ha' (Polynomial.C (-((j : ℝ) * r / m))) (by simp))
  have key : ∀ n : ℕ, Spec.e ((j : ℝ) * ((((Spec.sb b (P.eval (n : ℤ)) : ℤ) - (r : ℤ) : ℤ) : ℝ)) / m)
      = Spec.e (((j : ℝ) / m) * (Spec.sb b (P.eval (n : ℤ)) : ℝ)
        + (Polynomial.C (-((j : ℝ) * r / m))).eval (n : ℝ)) := by
    intro n; congr 1; simp only [Polynomial.eval_C]; push_cast; ring
  refine ⟨min c' 1, lt_min hc' one_pos, min_le_right _ _, max C' 0, fun N => ?_⟩
  have hs : ∑ n ∈ range N, (w.f n : ℂ) * Spec.e
          ((j : ℝ) * ((((Spec.sb b (P.eval (n : ℤ)) : ℤ) - (r : ℤ) : ℤ) : ℝ)) / m)
        = ∑ n ∈ range N, f n := by
    apply Finset.sum_congr rfl; intro n _; simp only [f, key]
  rw [hs]
  refine (hC' N).trans ?_
  have hx : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hexp : (N + 1 : ℝ) ^ (1 - c') ≤ ((N : ℝ) + 1) ^ (1 - min c' 1) :=
    Real.rpow_le_rpow_of_exponent_le hx (by have := min_le_left c' 1; linarith)
  calc C' * ((N : ℝ) + 1) ^ (1 - c') ≤ max C' 0 * ((N : ℝ) + 1) ^ (1 - c') :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C' 0 * ((N : ℝ) + 1) ^ (1 - min c' 1) :=
        mul_le_mul_of_nonneg_left hexp (le_max_right _ _)


lemma gl_ratio_tendsto (w : Spec.Weight) (hfn : ∀ n, ‖(w.f n : ℂ)‖ ≤ 1)
    (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (hw : GLBound w b P) (m : ℕ) (hm : 1 ≤ m) (hcop : Nat.Coprime m (b - 1)) (r : ℕ)
    (D : ℕ → ℝ) (hD0 : ∀ N, 0 ≤ D N) (hDpos : ∀ᶠ N in Filter.atTop, 0 < D N)
    (hsum : ∀ N, ∑ n ∈ range N, w.f n = D N)
    (hD : ∀ c : ℝ, 0 < c → c ≤ 1 → ∀ C : ℝ,
      Filter.Tendsto (fun N : ℕ => C * ((((N : ℝ) + 1) ^ (1 - c)) / D N)) Filter.atTop (nhds 0))
    (cnt : ℕ → ℝ)
    (hcnt : ∀ N, (cnt N : ℂ) = ∑ n ∈ range N, (w.f n : ℂ) *
        (if Spec.sb b (P.eval (n : ℤ)) % m = r % m then (1 : ℂ) else 0)) :
    Filter.Tendsto (fun N : ℕ => cnt N / D N) Filter.atTop (nhds (1 / (m : ℝ))) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  set S : ℕ → ℕ → ℂ := fun j N => ∑ n ∈ range N, (w.f n : ℂ) * Spec.e
          ((j : ℝ) * ((((Spec.sb b (P.eval (n : ℤ)) : ℤ) - (r : ℤ) : ℤ) : ℝ)) / ((m' + 1 : ℕ) : ℝ))
    with hS
  have hS0 : ∀ N, S 0 N = (D N : ℂ) := by
    intro N
    simp only [S, Nat.cast_zero, zero_mul, zero_div]
    have : Spec.e 0 = 1 := by simp [Spec.e]
    simp only [this, mul_one]
    rw [← hsum N]; push_cast; rfl
  have hmain : ∀ N, (cnt N : ℂ) = (1 / ((m' + 1 : ℕ) : ℂ)) * ((D N : ℂ) + ∑ j ∈ range m', S (j + 1) N) := by
    intro N
    rw [hcnt N, count_identity (fun n => w.f n) b P (m' + 1) hm r N]
    congr 1
    rw [Finset.sum_range_succ', add_comm]
    exact congrArg₂ (· + ·) (hS0 N) rfl
  have hj : ∀ j ∈ range m', Filter.Tendsto (fun N : ℕ => S (j + 1) N / (D N : ℂ)) Filter.atTop (nhds 0) := by
    intro j hjm
    have hjm' : j < m' := Finset.mem_range.1 hjm
    obtain ⟨c, hc, hc1, C, hC⟩ := gl_term_small w hfn b hb P hd hlead hw (m' + 1) hm hcop r (j + 1)
      (by omega) (by omega)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) (hD c hc hc1 C)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hD0 N), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hC N) (hD0 N)
  have hlim : Filter.Tendsto
      (fun N : ℕ => (1 / ((m' + 1 : ℕ) : ℂ)) * (1 + ∑ j ∈ range m', S (j + 1) N / (D N : ℂ)))
      Filter.atTop (nhds ((1 / ((m' + 1 : ℕ) : ℂ)) * (1 + ∑ j ∈ range m', (0 : ℂ)))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_finsetSum _ hj))
  have hlim2 : Filter.Tendsto (fun N : ℕ => (((cnt N / D N : ℝ)) : ℂ)) Filter.atTop
      (nhds (((1 / ((m' + 1 : ℕ) : ℝ) : ℝ) : ℂ))) := by
    have e1 : (((1 / ((m' + 1 : ℕ) : ℝ) : ℝ) : ℂ))
        = (1 / ((m' + 1 : ℕ) : ℂ)) * (1 + ∑ j ∈ range m', (0 : ℂ)) := by simp
    rw [e1]
    refine hlim.congr' ?_
    filter_upwards [hDpos] with N hN
    have hN' : (D N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    push_cast
    rw [hmain N, ← Finset.sum_div]
    field_simp
    push_cast
    ring
  have := (Complex.reCLM.continuous.tendsto _).comp hlim2
  simp only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] at this
  simpa using this


/-- Gelfond's equidistribution for linear `P` over the integers (first half of `H4.Spec.gelfond`
for `natDegree P = 1`), unconditionally. -/
theorem gelfond_integers_linear (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : P.natDegree = 1)
    (hlead : 0 < P.leadingCoeff) (m : ℕ) (hm : 1 ≤ m) (hcop : Nat.Coprime m (b - 1)) (r : ℕ) :
    Filter.Tendsto (fun N : ℕ =>
        ((((range N).filter (fun n : ℕ => Spec.sb b (P.eval (n : ℤ)) % m = r % m)).card : ℝ) / N))
      Filter.atTop (nhds (1 / (m : ℝ))) := by
  have h1 : GLBound .one b P := fun γ hγ D => primes_one_linear b hb P hd hlead γ hγ D
  refine gl_ratio_tendsto .one (weight_norm_le _ (Or.inl rfl)) b hb P hd.ge hlead h1 m hm hcop r
      (fun N => (N : ℝ)) (fun N => Nat.cast_nonneg N) ?_ ?_ ?_ _ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact_mod_cast hN
  · intro N; simp [Spec.Weight.f]
  · intro c hc _ C; exact int_ratio c hc C
  · intro N
    rw [Finset.card_filter]; push_cast
    apply Finset.sum_congr rfl; intro n _
    by_cases q : Spec.sb b (P.eval (n : ℤ)) % m = r % m <;> simp [Spec.Weight.f, q]

end H4
