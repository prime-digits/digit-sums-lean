import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs
import DigitSums.H4.SbMod
import DigitSums.H4.FiniteFourierCount
import DigitSums.H4.DyadicToRange

open Finset

namespace H4

/-- the conclusion of `H4.Spec.primes`, for one weight, as a Prop. -/
def PrimesBound (w : Spec.Weight) : Prop :=
  ∀ (b : ℕ) (_ : 2 ≤ b) (P : Polynomial ℤ) (_ : 1 ≤ P.natDegree) (_ : 0 < P.leadingCoeff)
    (γ : ℝ) (_ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ),
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
      ∀ R : Polynomial ℝ, R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', (w.f n : ℂ) * Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * (N : ℝ) ^ (1 - c)

lemma weight_norm_le (w : Spec.Weight) (h : w = .one ∨ w = .primeInd) (n : ℕ) :
    ‖(w.f n : ℂ)‖ ≤ 1 := by
  rcases h with rfl | rfl
  · simp [Spec.Weight.f]
  · by_cases hp : n.Prime <;> simp [Spec.Weight.f, hp]

lemma not_int_of_coprime (b : ℕ) (hb : 2 ≤ b) (m : ℕ) (hm : 1 ≤ m)
    (hcop : Nat.Coprime m (b - 1)) (j : ℕ) (hj1 : 1 ≤ j) (hjm : j < m) (z : ℤ) :
    ((b : ℝ) - 1) * ((j : ℝ) / m) ≠ z := by
  intro h
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hb' : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have h0 : ((b : ℝ) - 1) * j = z * m := by
    field_simp at h; linarith
  have h1 : (((b - 1 : ℕ) : ℤ) * j : ℤ) = z * m := by
    have : (((b - 1 : ℕ) : ℝ)) * j = z * m := by rw [hb']; exact h0
    exact_mod_cast this
  have h2 : (m : ℤ) ∣ ((b - 1 : ℕ) : ℤ) * j := ⟨z, by rw [h1]; ring⟩
  have h3 : m ∣ (b - 1) * j := by exact_mod_cast h2
  have h4 : m ∣ j := by
    rw [mul_comm] at h3
    exact hcop.dvd_of_dvd_mul_right h3
  have := Nat.le_of_dvd (by omega) h4
  omega

lemma term_small (w : Spec.Weight) (hw : PrimesBound w) (hfn : ∀ n, ‖(w.f n : ℂ)‖ ≤ 1)
    (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (m : ℕ) (hm : 1 ≤ m) (hcop : Nat.Coprime m (b - 1)) (r j : ℕ) (hj1 : 1 ≤ j) (hjm : j < m) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ C : ℝ, ∀ N : ℕ,
      ‖∑ n ∈ range N, (w.f n : ℂ) * Spec.e
          ((j : ℝ) * ((((Spec.sb b (P.eval (n : ℤ)) : ℤ) - (r : ℤ) : ℤ) : ℝ)) / m)‖
        ≤ C * ((N : ℝ) + 1) ^ (1 - c) := by
  obtain ⟨c, hc, C, N₀, h⟩ := hw b hb P hd hlead ((j : ℝ) / m)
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

lemma count_identity (f : ℕ → ℝ) (b : ℕ) (P : Polynomial ℤ) (m : ℕ) (hm : 1 ≤ m) (r N : ℕ) :
    ∑ n ∈ range N, (f n : ℂ) *
        (if Spec.sb b (P.eval (n : ℤ)) % m = r % m then (1 : ℂ) else 0)
      = (1 / (m : ℂ)) * ∑ j ∈ range m, ∑ n ∈ range N, (f n : ℂ) * Spec.e
          ((j : ℝ) * ((((Spec.sb b (P.eval (n : ℤ)) : ℤ) - (r : ℤ) : ℤ) : ℝ)) / m) := by
  have hind : ∀ n : ℕ, (if Spec.sb b (P.eval (n : ℤ)) % m = r % m then (1 : ℂ) else 0)
      = (1 / (m : ℂ)) * ∑ j ∈ range m, Spec.e
          ((j : ℝ) * ((((Spec.sb b (P.eval (n : ℤ)) : ℤ) - (r : ℤ) : ℤ) : ℝ)) / m) := by
    intro n
    rw [← indicator_modEq_eq_sum m hm]
    have : ((Spec.sb b (P.eval (n : ℤ)) : ℤ) ≡ (r : ℤ) [ZMOD m])
        ↔ Spec.sb b (P.eval (n : ℤ)) % m = r % m := by
      rw [Int.natCast_modEq_iff]; exact Iff.rfl
    simp only [this]
  calc _ = ∑ n ∈ range N, (1 / (m : ℂ)) * ∑ j ∈ range m, (f n : ℂ) * Spec.e
          ((j : ℝ) * ((((Spec.sb b (P.eval (n : ℤ)) : ℤ) - (r : ℤ) : ℤ) : ℝ)) / m) := by
        apply Finset.sum_congr rfl; intro n _
        rw [hind n, mul_left_comm, Finset.mul_sum]
    _ = (1 / (m : ℂ)) * ∑ n ∈ range N, ∑ j ∈ range m, (f n : ℂ) * Spec.e
          ((j : ℝ) * ((((Spec.sb b (P.eval (n : ℤ)) : ℤ) - (r : ℤ) : ℤ) : ℝ)) / m) := by
        rw [Finset.mul_sum]
    _ = _ := by rw [Finset.sum_comm]

lemma ratio_tendsto (w : Spec.Weight) (hw : PrimesBound w) (hfn : ∀ n, ‖(w.f n : ℂ)‖ ≤ 1)
    (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (m : ℕ) (hm : 1 ≤ m) (hcop : Nat.Coprime m (b - 1)) (r : ℕ)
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
    obtain ⟨c, hc, hc1, C, hC⟩ := term_small w hw hfn b hb P hd hlead (m' + 1) hm hcop r (j + 1)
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

/-! ### Denominators -/

lemma int_ratio (c : ℝ) (hc : 0 < c) (C : ℝ) :
    Filter.Tendsto (fun N : ℕ => C * ((((N : ℝ) + 1) ^ (1 - c)) / (N : ℝ))) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun N : ℕ => ((N : ℝ) + 1)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 := (tendsto_rpow_neg_atTop hc).comp h1
  have h3 := h2.const_mul (|C| * 2)
  rw [mul_zero] at h3
  refine squeeze_zero_norm' ?_ h3
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < ((N : ℝ) + 1) := by linarith
  have hsplit : ((N : ℝ) + 1) ^ (1 - c) = ((N : ℝ) + 1) ^ (-c) * ((N : ℝ) + 1) := by
    rw [sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_one, mul_comm]
  have hnn : 0 ≤ ((N : ℝ) + 1) ^ (-c) := by positivity
  simp only [Function.comp]
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg C)
  rw [hsplit, mul_div_assoc, mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ hnn
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma prime_ratio (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (C : ℝ) :
    Filter.Tendsto (fun N : ℕ => C * ((((N : ℝ) + 1) ^ (1 - c)) /
      (((range N).filter Nat.Prime).card : ℝ))) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun N : ℕ => ((N - 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp (Filter.tendsto_sub_atTop_nat 1)
  have h2 := (tendsto_rpow_neg_atTop (by positivity : 0 < c / 2)).comp h1
  have h3 := h2.const_mul (|C| * (6 / (c * Real.log 2)))
  rw [mul_zero] at h3
  refine squeeze_zero_norm' ?_ h3
  filter_upwards [Filter.eventually_ge_atTop 5] with N hN
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hM4 : 4 ≤ M := by omega
  set x : ℝ := (M : ℝ) with hxdef
  have hx4 : (4 : ℝ) ≤ x := by rw [hxdef]; exact_mod_cast hM4
  have hx0 : 0 < x := by linarith
  have hcard : ((range (M + 1)).filter Nat.Prime).card = Nat.primeCounting M := by
    have := Nat.primesBelow_card_eq_primeCounting' (M + 1)
    rw [Nat.primeCounting_eq_primeCounting'_succ]
    exact this
  rw [hcard]
  set D : ℝ := (Nat.primeCounting M : ℝ) with hD
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hπ : x * Real.log 2 / Real.log x ≤ D := by
    have := Chebyshev.pi_ge_of_four_le hM4
    simpa [hxdef, hD] using this
  have hlog : Real.log x ≤ x ^ (c / 2) / (c / 2) :=
    Real.log_le_rpow_div hx0.le (by positivity)
  have hlog' : (c / 2) * Real.log x ≤ x ^ (c / 2) := by
    rw [le_div_iff₀ (by positivity)] at hlog; linarith
  have hpow1 : x ^ (1 - c / 2) * x ^ (c / 2) = x := by
    rw [← Real.rpow_add hx0]; norm_num
  have hDlow : (c * Real.log 2 / 2) * x ^ (1 - c / 2) ≤ D := by
    refine le_trans ?_ hπ
    rw [le_div_iff₀ hlogx]
    have hp : 0 ≤ x ^ (1 - c / 2) := by positivity
    calc (c * Real.log 2 / 2) * x ^ (1 - c / 2) * Real.log x
        = Real.log 2 * x ^ (1 - c / 2) * ((c / 2) * Real.log x) := by ring
      _ ≤ Real.log 2 * x ^ (1 - c / 2) * x ^ (c / 2) :=
          mul_le_mul_of_nonneg_left hlog' (by positivity)
      _ = x * Real.log 2 := by rw [mul_assoc, hpow1]; ring
  have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hDlow
  -- numerator
  have hnum : ((((M + 1 : ℕ) : ℝ) + 1)) ^ (1 - c) ≤ 3 * x ^ (1 - c) := by
    have h1 : (((M + 1 : ℕ) : ℝ) + 1) ≤ 3 * x := by push_cast; linarith
    calc ((((M + 1 : ℕ) : ℝ) + 1)) ^ (1 - c) ≤ (3 * x) ^ (1 - c) :=
          Real.rpow_le_rpow (by positivity) h1 (by linarith)
      _ = 3 ^ (1 - c) * x ^ (1 - c) := Real.mul_rpow (by norm_num) hx0.le
      _ ≤ 3 * x ^ (1 - c) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc (3 : ℝ) ^ (1 - c) ≤ 3 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 3 := Real.rpow_one 3
  have hpowmul : x ^ (-(c / 2)) * x ^ (1 - c / 2) = x ^ (1 - c) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have hratio : ((((M + 1 : ℕ) : ℝ) + 1)) ^ (1 - c) / D ≤ (6 / (c * Real.log 2)) * x ^ (-(c / 2)) := by
    rw [div_le_iff₀ hDpos]
    have hK : (6 / (c * Real.log 2)) * (c * Real.log 2 / 2) = 3 := by
      field_simp; ring
    calc _ ≤ 3 * x ^ (1 - c) := hnum
      _ = (6 / (c * Real.log 2)) * x ^ (-(c / 2)) * ((c * Real.log 2 / 2) * x ^ (1 - c / 2)) := by
          rw [← hpowmul]
          calc 3 * (x ^ (-(c / 2)) * x ^ (1 - c / 2))
              = ((6 / (c * Real.log 2)) * (c * Real.log 2 / 2)) *
                  (x ^ (-(c / 2)) * x ^ (1 - c / 2)) := by rw [hK]
            _ = _ := by ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left hDlow
          positivity
  simp only [Function.comp]
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg C)
  exact hratio

/-! ### Main theorem -/

theorem gelfond_of_primesBound (h1 : PrimesBound .one) (h2 : PrimesBound .primeInd)
    (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (m : ℕ) (hm : 1 ≤ m) (hcop : Nat.Coprime m (b - 1))
    (r : ℕ) :
    Filter.Tendsto (fun N : ℕ =>
        ((((range N).filter (fun n : ℕ => Spec.sb b (P.eval (n : ℤ)) % m = r % m)).card : ℝ) / N))
      Filter.atTop (nhds (1 / (m : ℝ))) ∧
    Filter.Tendsto (fun N : ℕ =>
        ((((range N).filter (fun n : ℕ => n.Prime ∧ Spec.sb b (P.eval (n : ℤ)) % m = r % m)).card : ℝ)
          / ((range N).filter Nat.Prime).card))
      Filter.atTop (nhds (1 / (m : ℝ))) := by
  constructor
  · refine ratio_tendsto .one h1 (weight_norm_le _ (Or.inl rfl)) b hb P hd hlead m hm hcop r
      (fun N => (N : ℝ)) (fun N => Nat.cast_nonneg N) ?_ ?_ ?_ _ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      exact_mod_cast hN
    · intro N; simp [Spec.Weight.f]
    · intro c hc _ C; exact int_ratio c hc C
    · intro N
      rw [Finset.card_filter]; push_cast
      apply Finset.sum_congr rfl; intro n _
      by_cases q : Spec.sb b (P.eval (n : ℤ)) % m = r % m <;> simp [Spec.Weight.f, q]
  · refine ratio_tendsto .primeInd h2 (weight_norm_le _ (Or.inr rfl)) b hb P hd hlead m hm hcop r
      (fun N => (((range N).filter Nat.Prime).card : ℝ)) (fun N => Nat.cast_nonneg _) ?_ ?_ ?_ _ ?_
    · filter_upwards [Filter.eventually_ge_atTop 3] with N hN
      have : 0 < ((range N).filter Nat.Prime).card :=
        Finset.card_pos.mpr ⟨2, by simp [Nat.prime_two]; omega⟩
      exact_mod_cast this
    · intro N
      rw [Finset.card_filter]; push_cast
      apply Finset.sum_congr rfl; intro n _
      by_cases p : n.Prime <;> simp [Spec.Weight.f, p]
    · intro c hc hc1 C; exact prime_ratio c hc hc1 C
    · intro N
      rw [Finset.card_filter]; push_cast
      apply Finset.sum_congr rfl; intro n _
      by_cases p : n.Prime <;> by_cases q : Spec.sb b (P.eval (n : ℤ)) % m = r % m <;>
        simp [Spec.Weight.f, p, q]

end H4
