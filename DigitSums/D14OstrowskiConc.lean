/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L052 Target 1 (Paper D14 / P17 `sarnak_numeration_and_cantor_divisors.tex`,
§4, Lemma `lem:ostrowski_conc`):
- Exact stationary mean `ostMean a > 0` for the metallic-ratio Ostrowski digit sum `s_{α_a}`.
- Exact two-term recurrence for the exponential moment generating function
  `ostMGF a N t = ∑ m ∈ range (ostQ a N), exp (t * ostSum a m)`.
- Elementary quadratic-root bound `ostMGF a N t ≤ 12 * (beta a * exp (ostMean a * t + a^2 * t^2))^N`
  for `|t| ≤ 1 / a`, yielding a self-contained Chernoff concentration inequality on `[0, q_N)`
  (with zero external/published axioms).
- `lem_ostrowski_conc`: exact statement of Lemma `lem:ostrowski_conc` as printed, with explicit
  constants `μ_a = ostMean a > 0`, `c_a > 0`, `C_a = 1`, `K_err = 2` (for `O_a(M^{3/4})`),
  and absolute O-constant `900`.
-/
import Mathlib
import DigitSums.D14Ostrowski

set_option autoImplicit false

namespace DigitSums.D14OstrowskiConc

open Finset Real
open DigitSums.D14Ostrowski

/-! ## 1. Stationary Mean `μ_a` and Elementary `exp` Bound -/

/-- Exact stationary mean `μ_a = ((a(a-1)/2) β_a + a) / (β_a² + 1)` of the metallic-ratio
Ostrowski digit sum `s_{α_a}`. For `a = 1` (Zeckendorf), `μ_1 = 1 / (φ² + 1) = (5 - √5)/10`. -/
noncomputable def ostMean (a : ℕ) : ℝ :=
  (((a : ℝ) * ((a : ℝ) - 1) / 2) * beta a + (a : ℝ)) / ((beta a) ^ 2 + 1)

lemma ostMean_pos {a : ℕ} (ha : 1 ≤ a) : 0 < ostMean a := by
  unfold ostMean
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hbpos : 0 < beta a := beta_pos ha
  have h1 : 0 ≤ ((a : ℝ) * ((a : ℝ) - 1) / 2) * beta a :=
    mul_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)) hbpos.le
  have hnum : 0 < ((a : ℝ) * ((a : ℝ) - 1) / 2) * beta a + (a : ℝ) := by linarith
  have hden : 0 < (beta a) ^ 2 + 1 := by positivity
  exact div_pos hnum hden

lemma ostMean_le_half_a {a : ℕ} (ha : 1 ≤ a) : ostMean a ≤ (a : ℝ) / 2 := by
  unfold ostMean
  have hden : 0 < (beta a) ^ 2 + 1 := by positivity
  rw [div_le_iff₀ hden]
  have hsq : (beta a) ^ 2 = (a : ℝ) * beta a + 1 := beta_sq
  have hbpos : 0 < beta a := beta_pos ha
  have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  nlinarith

lemma ostMean_linear_cancel {a : ℕ} (_ha : 1 ≤ a) :
    beta a * (((a : ℝ) * ((a : ℝ) - 1) / 2) - (a : ℝ) * ostMean a) +
      ((a : ℝ) - 2 * ostMean a) = 0 := by
  unfold ostMean
  have hden : (beta a) ^ 2 + 1 ≠ 0 := by positivity
  have hsq : (beta a) ^ 2 = (a : ℝ) * beta a + 1 := beta_sq
  field_simp [hden]
  calc (a : ℝ) * (beta a * (((a : ℝ) - 1) * ((beta a) ^ 2 + 1) - (a : ℝ) * (beta a * ((a : ℝ) - 1) + 2)) +
          2 * ((beta a) ^ 2 + 1 - (beta a * ((a : ℝ) - 1) + 2)))
      = (a : ℝ) * (beta a * (((a : ℝ) - 1) * ((a : ℝ) * beta a + 1 + 1) - (a : ℝ) * (beta a * ((a : ℝ) - 1) + 2)) +
          2 * ((a : ℝ) * beta a + 1 + 1 - (beta a * ((a : ℝ) - 1) + 2))) := by rw [hsq]
    _ = 2 * ((beta a) ^ 2 + 1) * 0 := by ring

/-- Elementary quadratic upper bound `exp x ≤ 1 + x + x^2` for `|x| ≤ 1`. -/
lemma exp_le_one_add_add_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have hb := Real.exp_bound (x := x) (n := 3) hx (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  have hle : Real.exp x - (1 + x + x ^ 2 / 2) ≤ |x| ^ 3 * (2 / 9) := by
    have h1 := (le_abs_self (Real.exp x - (1 + x + x ^ 2 / 2))).trans hb
    linarith
  have hcube : |x| ^ 3 ≤ x ^ 2 := by
    have h1 : |x| ^ 3 = |x| ^ 2 * |x| := by ring
    rw [h1, sq_abs]
    calc x ^ 2 * |x| ≤ x ^ 2 * 1 := mul_le_mul_of_nonneg_left hx (sq_nonneg x)
      _ = x ^ 2 := mul_one _
  have hnn : 0 ≤ x ^ 2 := sq_nonneg x
  linarith

/-! ## 2. Exact Recurrence for the Ostrowski Exponential MGF -/

/-- Exponential moment generating function `Z_N(t) = ∑_{m < q_N} exp(t * s_{α_a}(m))`. -/
noncomputable def ostMGF (a N : ℕ) (t : ℝ) : ℝ :=
  ∑ m ∈ range (ostQ a N), Real.exp (t * (ostSum a m : ℝ))

/-- Digit-sum shift identity on a prefix block `d * q_{N+1} + m`:
for `0 ≤ d < a` and `m < q_{N+1}`, `ostSum a (d * q_{N+1} + m) = d + ostSum a m`;
for `d = a` and `m < q_N`, `ostSum a (a * q_{N+1} + m) = a + ostSum a m`. -/
lemma ostSum_mul_ostQ_add {a N d m : ℕ} (ha : 1 ≤ a)
    (hd : (d < a ∧ m < ostQ a (N + 1)) ∨ (d = a ∧ m < ostQ a N)) :
    ostSum a (d * ostQ a (N + 1) + m) = d + ostSum a m := by
  have hmlt : m < ostQ a (N + 1) := by
    rcases hd with ⟨_, h1⟩ | ⟨_, h2⟩
    · exact h1
    · exact lt_trans h2 (ostQ_strictMono ha (Nat.lt_succ_self N))
  have hm_hi : ∀ i ≥ N + 1, ostDigit a m i = 0 := ostDigit_eq_zero_of_lt_ostQ ha hmlt
  let seq : ℕ → ℕ := fun i => if i = N + 1 then d else ostDigit a m i
  have hseq_zero : ∀ i ≥ N + 2, seq i = 0 := fun i hi => by
    dsimp [seq]; simp [show i ≠ N + 1 by omega]; exact hm_hi i (by omega)
  have hseq_adm : IsOstrowskiAdmissible a seq := by
    refine ⟨⟨N + 2, hseq_zero⟩, ?_⟩
    have hadm := (ostDigit_admissible ha m).2
    by_cases h1 : a = 1
    · subst h1; simp only [↓reduceIte] at hadm ⊢
      refine ⟨fun i => ?_, fun i hi => ?_⟩
      · dsimp [seq]; split_ifs
        · rcases hd with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        · exact hadm.1 i
      · dsimp [seq] at hi ⊢
        by_cases hi1 : i = N + 1
        · rw [hi1]; simp only [show N + 1 + 1 ≠ N + 1 by omega, ↓reduceIte]
          exact hm_hi (N + 2) (by omega)
        · simp only [hi1, ↓reduceIte] at hi
          by_cases hi2 : i + 1 = N + 1
          · simp only [hi2, ↓reduceIte]
            rcases hd with ⟨hlt, _⟩ | ⟨_, hmltN⟩
            · omega
            · exfalso
              have hmN : ostDigit 1 m N = 0 := ostDigit_eq_zero_of_lt_ostQ ha hmltN N le_rfl
              have : i = N := by omega
              rw [this] at hi; omega
          · simp only [hi2, ↓reduceIte]; exact hadm.2 i hi
    · simp only [h1, ↓reduceIte] at hadm ⊢
      refine ⟨?_, fun i => ?_, fun i hi => ?_⟩
      · dsimp [seq]; exact hadm.1
      · dsimp [seq]; split_ifs
        · rcases hd with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        · exact hadm.2.1 i
      · dsimp [seq] at hi ⊢
        by_cases hi1 : i + 1 = N + 1
        · simp only [hi1, ↓reduceIte] at hi
          simp only [show i ≠ N + 1 by omega, ↓reduceIte]
          rcases hd with ⟨hlt, _⟩ | ⟨_, hmltN⟩
          · omega
          · exact ostDigit_eq_zero_of_lt_ostQ ha hmltN i (by omega)
        · simp only [hi1, ↓reduceIte] at hi
          by_cases hi2 : i = N + 1
          · exfalso
            have := hm_hi (i + 1) (by omega); omega
          · simp only [hi2, ↓reduceIte]; exact hadm.2.2 i hi
  have hseq_sum : ∑ i ∈ range (N + 2), seq i * ostQ a i = d * ostQ a (N + 1) + m := by
    rw [Finset.sum_range_succ]
    have htop : seq (N + 1) * ostQ a (N + 1) = d * ostQ a (N + 1) := by dsimp [seq]; simp
    have hbot : ∑ i ∈ range (N + 1), seq i * ostQ a i = m := by
      have h1 : ∑ i ∈ range (N + 1), seq i * ostQ a i = ∑ i ∈ range (N + 1), ostDigit a m i * ostQ a i :=
        Finset.sum_congr rfl fun i hi => by
          dsimp [seq]; simp [show i ≠ N + 1 by rw [mem_range] at hi; omega]
      rw [h1]
      conv_rhs => rw [← ostSum_eval ha m]
      symm; refine Finset.sum_subset ?_ fun i _ hnot => ?_
      · intro i hi; rw [mem_ostSupp_iff ha] at hi; rw [mem_range]
        by_contra hge; exact hi (hm_hi i (by omega))
      · rw [mem_ostSupp_iff ha, not_not] at hnot; rw [hnot, zero_mul]
    rw [htop, hbot]; ring
  have hdig := ostDigit_eq_of_admissible ha hseq_adm hseq_zero hseq_sum
  rw [ostSum_eq_sum_range ha (N := N + 2) (fun i hi => by rw [hdig]; exact hseq_zero i hi),
      ostSum_eq_sum_range ha hm_hi]
  rw [hdig, Finset.sum_range_succ]
  have htop : seq (N + 1) = d := by dsimp [seq]; simp
  have hbot : ∑ i ∈ range (N + 1), seq i = ∑ i ∈ range (N + 1), ostDigit a m i :=
    Finset.sum_congr rfl fun i hi => by
      dsimp [seq]; simp [show i ≠ N + 1 by rw [mem_range] at hi; omega]
  rw [htop, hbot]; ring

/-- **Exact two-term recurrence for the Ostrowski MGF** (uniform for all `a ≥ 1`, `N ≥ 0`):
`Z_{N+2}(t) = (∑_{d < a} exp(t d)) * Z_{N+1}(t) + exp(t a) * Z_N(t)`. -/
theorem ostMGF_recurrence {a : ℕ} (ha : 1 ≤ a) (N : ℕ) (t : ℝ) :
    ostMGF a (N + 2) t =
      (∑ d ∈ range a, Real.exp (t * (d : ℝ))) * ostMGF a (N + 1) t +
        Real.exp (t * (a : ℝ)) * ostMGF a N t := by
  unfold ostMGF
  rw [ostQ_succ_succ, Finset.sum_range_add]
  congr 1
  · have hblocks : ∀ k ≤ a,
        ∑ m ∈ range (k * ostQ a (N + 1)), Real.exp (t * (ostSum a m : ℝ)) =
          (∑ d ∈ range k, Real.exp (t * (d : ℝ))) *
            ∑ m ∈ range (ostQ a (N + 1)), Real.exp (t * (ostSum a m : ℝ)) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, ih (by omega), Finset.sum_range_succ, add_mul]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [ostSum_mul_ostQ_add ha (Or.inl ⟨by omega, mem_range.mp hm⟩), Nat.cast_add, mul_add, Real.exp_add]
    exact hblocks a le_rfl
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [ostSum_mul_ostQ_add ha (Or.inr ⟨rfl, mem_range.mp hm⟩), Nat.cast_add, mul_add, Real.exp_add]

/-- Core quadratic-root inequality: for `|t| ≤ 1 / a`, setting `L = β_a * exp(μ_a t + a^2 t^2)`,
we have `(∑_{d < a} exp(t d)) * L + exp(t a) ≤ L^2`. -/
lemma ostMGF_char_bound {a : ℕ} (ha : 1 ≤ a) {t : ℝ} (ht : |t| ≤ 1 / (a : ℝ)) :
    let L := beta a * Real.exp (ostMean a * t + (a : ℝ) ^ 2 * t ^ 2)
    (∑ d ∈ range a, Real.exp (t * (d : ℝ))) * L + Real.exp (t * (a : ℝ)) ≤ L ^ 2 := by
  intro L
  have hbpos : 0 < beta a := beta_pos ha
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hmu_pos : 0 < ostMean a := ostMean_pos ha
  have hmu_le : ostMean a ≤ (a : ℝ) / 2 := ostMean_le_half_a ha
  have hterm_d : ∀ d ∈ range a,
      Real.exp (((d : ℝ) - ostMean a) * t) ≤ 1 + ((d : ℝ) - ostMean a) * t + (a : ℝ) ^ 2 * t ^ 2 := by
    intro d hd
    have hd_lt : d < a := mem_range.mp hd
    have hd_le : (d : ℝ) ≤ (a : ℝ) := by exact_mod_cast hd_lt.le
    have habs_coeff : |(d : ℝ) - ostMean a| ≤ (a : ℝ) := by
      rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) d]
    have habs_arg : |((d : ℝ) - ostMean a) * t| ≤ 1 := by
      rw [abs_mul]
      calc |(d : ℝ) - ostMean a| * |t| ≤ (a : ℝ) * (1 / (a : ℝ)) :=
            mul_le_mul habs_coeff ht (abs_nonneg t) ha_pos.le
        _ = 1 := mul_one_div_cancel ha_pos.ne'
    have hsq_le : (((d : ℝ) - ostMean a) * t) ^ 2 ≤ (a : ℝ) ^ 2 * t ^ 2 := by
      have h1 : ((d : ℝ) - ostMean a) ^ 2 ≤ (a : ℝ) ^ 2 := by
        rw [← sq_abs ((d : ℝ) - ostMean a)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs_coeff 2
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right h1 (sq_nonneg t)
    linarith [exp_le_one_add_add_sq habs_arg]
  have hterm_a :
      Real.exp (((a : ℝ) - 2 * ostMean a) * t) ≤ 1 + ((a : ℝ) - 2 * ostMean a) * t + (a : ℝ) ^ 2 * t ^ 2 := by
    have habs_coeff : |(a : ℝ) - 2 * ostMean a| ≤ (a : ℝ) := by
      rw [abs_le]; constructor <;> linarith
    have habs_arg : |((a : ℝ) - 2 * ostMean a) * t| ≤ 1 := by
      rw [abs_mul]
      calc |(a : ℝ) - 2 * ostMean a| * |t| ≤ (a : ℝ) * (1 / (a : ℝ)) :=
            mul_le_mul habs_coeff ht (abs_nonneg t) ha_pos.le
        _ = 1 := mul_one_div_cancel ha_pos.ne'
    have hsq_le : (((a : ℝ) - 2 * ostMean a) * t) ^ 2 ≤ (a : ℝ) ^ 2 * t ^ 2 := by
      have h1 : ((a : ℝ) - 2 * ostMean a) ^ 2 ≤ (a : ℝ) ^ 2 := by
        rw [← sq_abs ((a : ℝ) - 2 * ostMean a)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs_coeff 2
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right h1 (sq_nonneg t)
    linarith [exp_le_one_add_add_sq habs_arg]
  have hsum_d : ∑ d ∈ range a, (d : ℝ) = (a : ℝ) * ((a : ℝ) - 1) / 2 := by
    have hnat : 2 * ∑ d ∈ range a, d = a * (a - 1) := by
      have := Finset.sum_range_id_mul_two a; linarith
    have hreal : (2 : ℝ) * ∑ d ∈ range a, (d : ℝ) = (a : ℝ) * ((a : ℝ) - 1) := by
      have hcast : ((2 * ∑ d ∈ range a, d : ℕ) : ℝ) = ((a * (a - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast [Nat.cast_sub ha] at hcast
      linarith
    linarith
  have hsum_bound :
      beta a * (∑ d ∈ range a, Real.exp (((d : ℝ) - ostMean a) * t)) +
        Real.exp (((a : ℝ) - 2 * ostMean a) * t) ≤
      (beta a) ^ 2 * Real.exp ((a : ℝ) ^ 2 * t ^ 2) := by
    have hs1 : ∑ d ∈ range a, Real.exp (((d : ℝ) - ostMean a) * t) ≤
        ∑ d ∈ range a, (1 + ((d : ℝ) - ostMean a) * t + (a : ℝ) ^ 2 * t ^ 2) :=
      Finset.sum_le_sum hterm_d
    have hs2 : ∑ d ∈ range a, (1 + ((d : ℝ) - ostMean a) * t + (a : ℝ) ^ 2 * t ^ 2) =
        (a : ℝ) + ((a : ℝ) * ((a : ℝ) - 1) / 2 - (a : ℝ) * ostMean a) * t +
          (a : ℝ) * ((a : ℝ) ^ 2 * t ^ 2) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, hsum_d]
      ring
    have hcomb :
        beta a * (∑ d ∈ range a, Real.exp (((d : ℝ) - ostMean a) * t)) +
          Real.exp (((a : ℝ) - 2 * ostMean a) * t) ≤
        ((a : ℝ) * beta a + 1) * (1 + (a : ℝ) ^ 2 * t ^ 2) +
          (beta a * (((a : ℝ) * ((a : ℝ) - 1) / 2) - (a : ℝ) * ostMean a) +
            ((a : ℝ) - 2 * ostMean a)) * t := by
      have hmul := mul_le_mul_of_nonneg_left (hs1.trans_eq hs2) hbpos.le
      linarith
    rw [ostMean_linear_cancel ha, zero_mul, add_zero, ← beta_sq] at hcomb
    have hexp1 : 1 + (a : ℝ) ^ 2 * t ^ 2 ≤ Real.exp ((a : ℝ) ^ 2 * t ^ 2) := by
      linarith [Real.add_one_le_exp ((a : ℝ) ^ 2 * t ^ 2)]
    exact hcomb.trans (mul_le_mul_of_nonneg_left hexp1 (sq_nonneg (beta a)))
  have hpos_fac : 0 < Real.exp (2 * ostMean a * t + (a : ℝ) ^ 2 * t ^ 2) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right hsum_bound hpos_fac.le
  have hlhs1 : beta a * (∑ d ∈ range a, Real.exp (((d : ℝ) - ostMean a) * t)) *
      Real.exp (2 * ostMean a * t + (a : ℝ) ^ 2 * t ^ 2) =
      (∑ d ∈ range a, Real.exp (t * (d : ℝ))) * L := by
    dsimp [L]
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    have h1 : Real.exp (((d : ℝ) - ostMean a) * t) * Real.exp (2 * ostMean a * t + (a : ℝ) ^ 2 * t ^ 2) =
        Real.exp (t * (d : ℝ)) * Real.exp (ostMean a * t + (a : ℝ) ^ 2 * t ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc beta a * (Real.exp (((d : ℝ) - ostMean a) * t) *
            Real.exp (2 * ostMean a * t + (a : ℝ) ^ 2 * t ^ 2))
        = beta a * (Real.exp (t * (d : ℝ)) * Real.exp (ostMean a * t + (a : ℝ) ^ 2 * t ^ 2)) := by rw [h1]
      _ = Real.exp (t * (d : ℝ)) * (beta a * Real.exp (ostMean a * t + (a : ℝ) ^ 2 * t ^ 2)) := by ring
  have hlhs2 : Real.exp (((a : ℝ) - 2 * ostMean a) * t) *
      Real.exp (2 * ostMean a * t + (a : ℝ) ^ 2 * t ^ 2) =
      Real.exp (t * (a : ℝ)) * Real.exp ((a : ℝ) ^ 2 * t ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hrhs : (beta a) ^ 2 * Real.exp ((a : ℝ) ^ 2 * t ^ 2) *
      Real.exp (2 * ostMean a * t + (a : ℝ) ^ 2 * t ^ 2) = L ^ 2 := by
    dsimp [L]; rw [mul_pow, mul_assoc, ← Real.exp_add, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
  have hge1 : 1 ≤ Real.exp ((a : ℝ) ^ 2 * t ^ 2) := Real.one_le_exp (by positivity)
  have hB_le : Real.exp (t * (a : ℝ)) ≤ Real.exp (t * (a : ℝ)) * Real.exp ((a : ℝ) ^ 2 * t ^ 2) :=
    le_mul_of_one_le_right (Real.exp_pos _).le hge1
  rw [add_mul, hlhs1, hlhs2, hrhs] at hmul
  linarith

/-- Uniform MGF upper bound: for all `a ≥ 1`, `N ≥ 0`, and `|t| ≤ 1 / a`,
`ostMGF a N t ≤ 12 * (beta a * exp(ostMean a * t + a^2 * t^2))^N`. -/
theorem ostMGF_le {a : ℕ} (ha : 1 ≤ a) (N : ℕ) {t : ℝ} (ht : |t| ≤ 1 / (a : ℝ)) :
    ostMGF a N t ≤ 12 * (beta a * Real.exp (ostMean a * t + (a : ℝ) ^ 2 * t ^ 2)) ^ N := by
  set L := beta a * Real.exp (ostMean a * t + (a : ℝ) ^ 2 * t ^ 2)
  have hL_pos : 0 < L := mul_pos (beta_pos ha) (Real.exp_pos _)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hmu_le : ostMean a ≤ (a : ℝ) / 2 := ostMean_le_half_a ha
  have hmu_pos : 0 < ostMean a := ostMean_pos ha
  have hmu_t : -(1 / 2 : ℝ) ≤ ostMean a * t := by
    have h1 : |ostMean a * t| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hmu_pos]
      calc ostMean a * |t| ≤ ((a : ℝ) / 2) * (1 / (a : ℝ)) :=
            mul_le_mul hmu_le ht (abs_nonneg t) (by positivity)
        _ = 1 / 2 := by field_simp [ha_pos.ne']
    exact (abs_le.mp h1).1
  have hexp_ge : Real.exp (-1) ≤ Real.exp (ostMean a * t + (a : ℝ) ^ 2 * t ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ((a : ℝ) * t)])
  have he1 : Real.exp 1 ≤ 3 := by
    have h := exp_le_one_add_add_sq (x := 1) (by norm_num)
    linarith
  have hinv_e : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) he1
  induction N using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      unfold ostMGF ostQ
      simp only [range_one, sum_singleton, pow_zero, mul_one]
      have hs0 : ostSum a 0 = 0 := by
        rw [ostSum_eq_sum_range ha (N := 0) (fun i _ => by rw [ostDigit_zero ha])]; simp
      rw [hs0, Nat.cast_zero, mul_zero, Real.exp_zero]; norm_num
    | 1 =>
      rw [pow_one]
      unfold ostMGF ostQ
      by_cases h1 : a = 1
      · subst h1
        simp only [↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        have hs0 : ostSum 1 0 = 0 := by
          rw [ostSum_eq_sum_range (by omega) (N := 0) (fun i _ => by rw [ostDigit_zero (by omega)])]; simp
        have hs1 : ostSum 1 1 = 1 := by
          have hd1 : ostDigit 1 1 = fun i => if i = 0 then 1 else 0 := ostDigit_ostQ (a := 1) (by omega) 0
          rw [ostSum_eq_sum_range (by omega) (N := 1) (fun i hi => by rw [hd1]; simp [show i ≠ 0 by omega])]
          simp [hd1]
        rw [hs0, hs1, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, Real.exp_zero]
        have hht : t ≤ 1 := by have := (abs_le.mp ht).2; norm_num at this; exact this
        have hexpt : Real.exp t ≤ 3 := (Real.exp_le_exp.mpr hht).trans he1
        have hL_ge : (1 / 3 : ℝ) ≤ L := by
          dsimp [L]
          have hb1 : (1 : ℝ) < beta 1 := beta_gt_one (by omega)
          calc (1 / 3 : ℝ) = 1 * (1 / 3) := (one_mul _).symm
            _ ≤ beta 1 * Real.exp (-1) := mul_le_mul hb1.le hinv_e (by norm_num) (by linarith)
            _ ≤ beta 1 * Real.exp (ostMean 1 * t + (1 : ℝ) ^ 2 * t ^ 2) :=
                mul_le_mul_of_nonneg_left hexp_ge (by linarith)
        linarith
      · simp only [h1, ↓reduceIte]
        have hs_m : ∀ m ∈ range a, ostSum a m = m := by
          intro m hm
          have hmlt : m < a := mem_range.mp hm
          have hq1 : ostQ a 1 = a := by unfold ostQ; simp [h1]
          have hm_hi : ∀ i ≥ 1, ostDigit a m i = 0 :=
            ostDigit_eq_zero_of_lt_ostQ ha (by rw [hq1]; exact hmlt)
          have hm0 : ostDigit a m 0 = m := by
            have hev := ostSum_eval ha m
            have hsum : ∑ i ∈ ostSupp a m, ostDigit a m i * ostQ a i = ostDigit a m 0 := by
              have hsub : ostSupp a m ⊆ range 1 := by
                intro i hi; rw [mem_ostSupp_iff ha] at hi; rw [mem_range]
                by_contra hge; exact hi (hm_hi i (by omega))
              calc ∑ i ∈ ostSupp a m, ostDigit a m i * ostQ a i
                  = ∑ i ∈ range 1, ostDigit a m i * ostQ a i := by
                    refine Finset.sum_subset hsub fun i _ hnot => ?_
                    rw [mem_ostSupp_iff ha, not_not] at hnot; rw [hnot, zero_mul]
                _ = ostDigit a m 0 := by simp [ostQ]
            omega
          rw [ostSum_eq_sum_range ha hm_hi]; simp [hm0]
        have hsum_le : ∑ m ∈ range a, Real.exp (t * (ostSum a m : ℝ)) ≤ (a : ℝ) * 3 := by
          calc ∑ m ∈ range a, Real.exp (t * (ostSum a m : ℝ))
              ≤ ∑ _m ∈ range a, (3 : ℝ) := by
                refine Finset.sum_le_sum fun m hm => ?_
                rw [hs_m m hm]
                have hm_le : (m : ℝ) ≤ (a : ℝ) := by exact_mod_cast (mem_range.mp hm).le
                have htm : t * (m : ℝ) ≤ 1 := by
                  calc t * (m : ℝ) ≤ |t| * (m : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self t) (Nat.cast_nonneg m)
                    _ ≤ (1 / (a : ℝ)) * (a : ℝ) := mul_le_mul ht hm_le (Nat.cast_nonneg m) (by positivity)
                    _ = 1 := one_div_mul_cancel ha_pos.ne'
                exact (Real.exp_le_exp.mpr htm).trans he1
            _ = (a : ℝ) * 3 := by simp
        have hL_ge : (a : ℝ) / 3 ≤ L := by
          dsimp [L]
          have hba : (a : ℝ) < beta a := beta_gt_a ha
          calc (a : ℝ) / 3 = (a : ℝ) * (1 / 3) := by ring
            _ ≤ beta a * Real.exp (-1) := mul_le_mul hba.le hinv_e (by norm_num) (by linarith)
            _ ≤ beta a * Real.exp (ostMean a * t + (a : ℝ) ^ 2 * t ^ 2) :=
                mul_le_mul_of_nonneg_left hexp_ge (by linarith)
        linarith
    | k + 2 =>
      rw [ostMGF_recurrence ha k t]
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have hA_nn : 0 ≤ ∑ d ∈ range a, Real.exp (t * (d : ℝ)) :=
        Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
      have hB_nn : 0 ≤ Real.exp (t * (a : ℝ)) := (Real.exp_pos _).le
      have hchar := ostMGF_char_bound ha ht
      calc (∑ d ∈ range a, Real.exp (t * (d : ℝ))) * ostMGF a (k + 1) t +
              Real.exp (t * (a : ℝ)) * ostMGF a k t
          ≤ (∑ d ∈ range a, Real.exp (t * (d : ℝ))) * (12 * L ^ (k + 1)) +
              Real.exp (t * (a : ℝ)) * (12 * L ^ k) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 hA_nn) (mul_le_mul_of_nonneg_left h0 hB_nn)
        _ = 12 * ((∑ d ∈ range a, Real.exp (t * (d : ℝ))) * L + Real.exp (t * (a : ℝ))) * L ^ k := by
            rw [pow_succ]; ring
        _ ≤ 12 * L ^ 2 * L ^ k := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hchar (by norm_num)) (pow_nonneg hL_pos.le k)
        _ = 12 * L ^ (k + 2) := by rw [pow_add]; ring

/-! ## 3. Quantitative Bounds on `q_N` and Chernoff Tail on `[0, q_N)` -/

lemma ostQ_lower_beta {a : ℕ} (ha : 1 ≤ a) (N : ℕ) :
    (beta a) ^ N ≤ 3 * (ostQ a N : ℝ) := by
  have hb1 : 1 < beta a := beta_gt_one ha
  have hbpos : 0 < beta a := by linarith
  have hbin := ostQ_binet ha N
  have hsq : (beta a) ^ 2 = (a : ℝ) * beta a + 1 := beta_sq
  have hrem : |(-(beta a)) ^ (-((N + sigma a : ℕ) : ℤ))| ≤ (beta a)⁻¹ := by
    rw [abs_zpow, abs_neg, abs_of_pos hbpos]
    have h1 : (beta a) ^ (-((N + sigma a : ℕ) : ℤ)) ≤ (beta a) ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ hb1.le (by unfold sigma; split_ifs <;> omega)
    simpa [zpow_neg_one] using h1
  have hrem_le := le_of_abs_le hrem
  have hge_pow : (beta a) ^ (N + 1) ≤ (beta a) ^ (N + sigma a) :=
    pow_le_pow_right₀ hb1.le (by unfold sigma; split_ifs <;> omega)
  have hbin_lb : (beta a) ^ (N + 1) - (beta a)⁻¹ ≤ (ostQ a N : ℝ) * (beta a + (beta a)⁻¹) := by
    linarith
  have hpow_ge1 : (1 : ℝ) ≤ (beta a) ^ N := one_le_pow₀ hb1.le
  by_cases h1 : a = 1
  · subst h1
    have hinv_lt : (beta 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb1
    have hsum_lt : beta 1 + (beta 1)⁻¹ < 3 := by
      have hba := beta_sub_inv (a := 1) (by omega)
      nlinarith
    have hsq1 : (beta 1) ^ 2 = beta 1 + 1 := by simpa using hsq
    have h1_le : (beta 1) ^ N ≤ (beta 1) ^ (N + 2) - (beta 1)⁻¹ := by
      rw [pow_add, hsq1]
      nlinarith
    have hsig : sigma 1 = 2 := rfl
    rw [hsig] at hbin hrem_le
    have hbin_lb2 : (beta 1) ^ (N + 2) - (beta 1)⁻¹ ≤ (ostQ 1 N : ℝ) * (beta 1 + (beta 1)⁻¹) := by
      linarith
    have hq_nn : (0 : ℝ) ≤ (ostQ 1 N : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have ha2 : 2 ≤ a := by omega
    have hb2 : 2 < beta a := beta_gt_two_of_ge_two ha2
    have hinv_lt : (beta a)⁻¹ < 1 / 2 := beta_inv_lt_half_of_ge_two ha2
    have hdiff : (beta a) ^ N * (beta a + (beta a)⁻¹) / 3 ≤ (beta a) ^ (N + 1) - (beta a)⁻¹ := by
      rw [pow_succ]; nlinarith
    have hcpos : 0 < beta a + (beta a)⁻¹ := by positivity
    nlinarith

lemma ostQ_upper_beta {a : ℕ} (ha : 1 ≤ a) (N : ℕ) :
    (ostQ a N : ℝ) ≤ 2 * (beta a) ^ (N + sigma a - 1) := by
  have hb1 : 1 < beta a := beta_gt_one ha
  have hbpos : 0 < beta a := by linarith
  have hbin := ostQ_binet ha N
  have hrem : |(-(beta a)) ^ (-((N + sigma a : ℕ) : ℤ))| ≤ 1 := by
    rw [abs_zpow, abs_neg, abs_of_pos hbpos]
    exact zpow_le_one_of_nonpos₀ hb1.le (by omega)
  have hrem_ge := neg_le_of_abs_le hrem
  have hpow_ge1 : (1 : ℝ) ≤ (beta a) ^ (N + sigma a) := one_le_pow₀ hb1.le
  have hupper : (ostQ a N : ℝ) * (beta a + (beta a)⁻¹) ≤ 2 * (beta a) ^ (N + sigma a) := by
    linarith
  have hpow_split : (beta a) ^ (N + sigma a) = (beta a) ^ (N + sigma a - 1) * beta a := by
    rw [← pow_succ, show N + sigma a - 1 + 1 = N + sigma a by unfold sigma; split_ifs <;> omega]
  rw [hpow_split] at hupper
  have hinv_pos : 0 < (beta a)⁻¹ := inv_pos.mpr hbpos
  have hq_nn : (0 : ℝ) ≤ (ostQ a N : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Self-contained two-sided Chernoff concentration for `s_{α_a}(m)` on `[0, q_N)`:
for all `a ≥ 1`, `N ≥ 1`, and `u ≥ 0`,
`#{m < q_N : |s_{α_a}(m) - μ_a N| ≥ u} / q_N ≤ 72 * exp(-u^2 / (4 a^2 N))`. -/
theorem ostSum_chernoff {a N : ℕ} (ha : 1 ≤ a) (hN : 1 ≤ N) {u : ℝ} (hu : 0 ≤ u) :
    (((range (ostQ a N)).filter (fun m => u ≤ |(ostSum a m : ℝ) - ostMean a * (N : ℝ)|)).card : ℝ) /
      (ostQ a N : ℝ) ≤
    72 * Real.exp (-(u ^ 2 / (4 * (a : ℝ) ^ 2 * (N : ℝ)))) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hq_pos : (0 : ℝ) < (ostQ a N : ℝ) := by exact_mod_cast ostQ_pos ha N
  have hmu_pos : 0 < ostMean a := ostMean_pos ha
  have hmu_le : ostMean a ≤ (a : ℝ) / 2 := ostMean_le_half_a ha
  by_cases hu_big : 2 * (a : ℝ) * (N : ℝ) < u
  · have hemp : (range (ostQ a N)).filter (fun m => u ≤ |(ostSum a m : ℝ) - ostMean a * (N : ℝ)|) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro m hm
      push Not
      have hm_hi : ∀ i ≥ N, ostDigit a m i = 0 := ostDigit_eq_zero_of_lt_ostQ ha (mem_range.mp hm)
      have hs_le : ostSum a m ≤ a * N := by
        rw [ostSum_eq_sum_range ha hm_hi]
        calc ∑ i ∈ range N, ostDigit a m i
            ≤ ∑ _i ∈ range N, a := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hadm := (ostDigit_admissible ha m).2
              by_cases h1 : a = 1
              · subst h1; simp only [↓reduceIte] at hadm; exact hadm.1 i
              · simp only [h1, ↓reduceIte] at hadm; exact hadm.2.1 i
          _ = N * a := by simp
          _ = a * N := mul_comm N a
      have hs_r : (ostSum a m : ℝ) ≤ (a : ℝ) * (N : ℝ) := by exact_mod_cast hs_le
      have habs_le : |(ostSum a m : ℝ) - ostMean a * (N : ℝ)| ≤ (a : ℝ) * (N : ℝ) := by
        rw [abs_le]; constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (ostSum a m)]
      linarith
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  · push Not at hu_big
    set t : ℝ := u / (2 * (a : ℝ) ^ 2 * (N : ℝ))
    have ht_nn : 0 ≤ t := by dsimp [t]; positivity
    have ht_le : |t| ≤ 1 / (a : ℝ) := by
      rw [abs_of_nonneg ht_nn]
      dsimp [t]
      rw [div_le_div_iff₀ (by positivity) ha_pos]
      nlinarith
    have hupper :
        (((range (ostQ a N)).filter (fun m => u ≤ (ostSum a m : ℝ) - ostMean a * (N : ℝ))).card : ℝ) /
          (ostQ a N : ℝ) ≤
        36 * Real.exp (-(u ^ 2 / (4 * (a : ℝ) ^ 2 * (N : ℝ)))) := by
      set S_hi := (range (ostQ a N)).filter (fun m => u ≤ (ostSum a m : ℝ) - ostMean a * (N : ℝ))
      have hmarkov : (S_hi.card : ℝ) * Real.exp (t * (ostMean a * (N : ℝ) + u)) ≤ ostMGF a N t := by
        unfold ostMGF
        calc (S_hi.card : ℝ) * Real.exp (t * (ostMean a * (N : ℝ) + u))
            = ∑ _m ∈ S_hi, Real.exp (t * (ostMean a * (N : ℝ) + u)) := by simp
          _ ≤ ∑ m ∈ S_hi, Real.exp (t * (ostSum a m : ℝ)) := by
              refine Finset.sum_le_sum fun m hm => Real.exp_le_exp.mpr ?_
              have hcond := (mem_filter.mp hm).2
              exact mul_le_mul_of_nonneg_left (by linarith) ht_nn
          _ ≤ ∑ m ∈ range (ostQ a N), Real.exp (t * (ostSum a m : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le
      have hmgf := ostMGF_le ha N ht_le
      have hq_lb := ostQ_lower_beta ha N
      have hcomb : (S_hi.card : ℝ) * Real.exp (t * (ostMean a * (N : ℝ) + u)) ≤
          36 * (ostQ a N : ℝ) * Real.exp ((N : ℝ) * (ostMean a * t + (a : ℝ) ^ 2 * t ^ 2)) := by
        calc (S_hi.card : ℝ) * Real.exp (t * (ostMean a * (N : ℝ) + u))
            ≤ 12 * (beta a * Real.exp (ostMean a * t + (a : ℝ) ^ 2 * t ^ 2)) ^ N := hmarkov.trans hmgf
          _ = 12 * (beta a) ^ N * Real.exp ((N : ℝ) * (ostMean a * t + (a : ℝ) ^ 2 * t ^ 2)) := by
              rw [mul_pow, ← Real.exp_natCast_mul]; ring
          _ ≤ 12 * (3 * (ostQ a N : ℝ)) * Real.exp ((N : ℝ) * (ostMean a * t + (a : ℝ) ^ 2 * t ^ 2)) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hq_lb (by norm_num)) (Real.exp_pos _).le
          _ = 36 * (ostQ a N : ℝ) * Real.exp ((N : ℝ) * (ostMean a * t + (a : ℝ) ^ 2 * t ^ 2)) := by ring
      rw [div_le_iff₀ hq_pos]
      have hexp_eq : Real.exp ((N : ℝ) * (ostMean a * t + (a : ℝ) ^ 2 * t ^ 2)) /
          Real.exp (t * (ostMean a * (N : ℝ) + u)) =
          Real.exp (-(u ^ 2 / (4 * (a : ℝ) ^ 2 * (N : ℝ)))) := by
        rw [← Real.exp_sub]; congr 1
        dsimp [t]; field_simp [ha_pos.ne', hN_pos.ne']; ring
      have hdiv := (le_div_iff₀ (Real.exp_pos (t * (ostMean a * (N : ℝ) + u)))).mpr hcomb
      rw [mul_div_assoc, hexp_eq] at hdiv
      linarith
    have hlower :
        (((range (ostQ a N)).filter (fun m => u ≤ ostMean a * (N : ℝ) - (ostSum a m : ℝ))).card : ℝ) /
          (ostQ a N : ℝ) ≤
        36 * Real.exp (-(u ^ 2 / (4 * (a : ℝ) ^ 2 * (N : ℝ)))) := by
      set S_lo := (range (ostQ a N)).filter (fun m => u ≤ ostMean a * (N : ℝ) - (ostSum a m : ℝ))
      have hnt_le : |-t| ≤ 1 / (a : ℝ) := by rwa [abs_neg]
      have hmarkov : (S_lo.card : ℝ) * Real.exp ((-t) * (ostMean a * (N : ℝ) - u)) ≤ ostMGF a N (-t) := by
        unfold ostMGF
        calc (S_lo.card : ℝ) * Real.exp ((-t) * (ostMean a * (N : ℝ) - u))
            = ∑ _m ∈ S_lo, Real.exp ((-t) * (ostMean a * (N : ℝ) - u)) := by simp
          _ ≤ ∑ m ∈ S_lo, Real.exp ((-t) * (ostSum a m : ℝ)) := by
              refine Finset.sum_le_sum fun m hm => Real.exp_le_exp.mpr ?_
              have hcond := (mem_filter.mp hm).2
              nlinarith
          _ ≤ ∑ m ∈ range (ostQ a N), Real.exp ((-t) * (ostSum a m : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le
      have hmgf := ostMGF_le ha N hnt_le
      have hq_lb := ostQ_lower_beta ha N
      have hcomb : (S_lo.card : ℝ) * Real.exp ((-t) * (ostMean a * (N : ℝ) - u)) ≤
          36 * (ostQ a N : ℝ) * Real.exp ((N : ℝ) * (ostMean a * (-t) + (a : ℝ) ^ 2 * (-t) ^ 2)) := by
        calc (S_lo.card : ℝ) * Real.exp ((-t) * (ostMean a * (N : ℝ) - u))
            ≤ 12 * (beta a * Real.exp (ostMean a * (-t) + (a : ℝ) ^ 2 * (-t) ^ 2)) ^ N := hmarkov.trans hmgf
          _ = 12 * (beta a) ^ N * Real.exp ((N : ℝ) * (ostMean a * (-t) + (a : ℝ) ^ 2 * (-t) ^ 2)) := by
              rw [mul_pow, ← Real.exp_natCast_mul]; ring
          _ ≤ 12 * (3 * (ostQ a N : ℝ)) * Real.exp ((N : ℝ) * (ostMean a * (-t) + (a : ℝ) ^ 2 * (-t) ^ 2)) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hq_lb (by norm_num)) (Real.exp_pos _).le
          _ = 36 * (ostQ a N : ℝ) * Real.exp ((N : ℝ) * (ostMean a * (-t) + (a : ℝ) ^ 2 * (-t) ^ 2)) := by ring
      rw [div_le_iff₀ hq_pos]
      have hexp_eq : Real.exp ((N : ℝ) * (ostMean a * (-t) + (a : ℝ) ^ 2 * (-t) ^ 2)) /
          Real.exp ((-t) * (ostMean a * (N : ℝ) - u)) =
          Real.exp (-(u ^ 2 / (4 * (a : ℝ) ^ 2 * (N : ℝ)))) := by
        rw [← Real.exp_sub]; congr 1
        dsimp [t]; field_simp [ha_pos.ne', hN_pos.ne']; ring
      have hdiv := (le_div_iff₀ (Real.exp_pos ((-t) * (ostMean a * (N : ℝ) - u)))).mpr hcomb
      rw [mul_div_assoc, hexp_eq] at hdiv
      linarith
    have hcard_le :
        ((range (ostQ a N)).filter (fun m => u ≤ |(ostSum a m : ℝ) - ostMean a * (N : ℝ)|)).card ≤
        ((range (ostQ a N)).filter (fun m => u ≤ (ostSum a m : ℝ) - ostMean a * (N : ℝ))).card +
        ((range (ostQ a N)).filter (fun m => u ≤ ostMean a * (N : ℝ) - (ostSum a m : ℝ))).card := by
      have hsub :
          (range (ostQ a N)).filter (fun m => u ≤ |(ostSum a m : ℝ) - ostMean a * (N : ℝ)|) ⊆
          (range (ostQ a N)).filter (fun m => u ≤ (ostSum a m : ℝ) - ostMean a * (N : ℝ)) ∪
          (range (ostQ a N)).filter (fun m => u ≤ ostMean a * (N : ℝ) - (ostSum a m : ℝ)) := by
        intro m hm
        rw [mem_filter] at hm
        rw [mem_union, mem_filter, mem_filter]
        rcases le_or_gt 0 ((ostSum a m : ℝ) - ostMean a * (N : ℝ)) with hnn | hneg
        · left; refine ⟨hm.1, ?_⟩; rw [abs_of_nonneg hnn] at hm; exact hm.2
        · right; refine ⟨hm.1, ?_⟩; rw [abs_of_neg hneg] at hm; linarith
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcast :
        (((range (ostQ a N)).filter (fun m => u ≤ |(ostSum a m : ℝ) - ostMean a * (N : ℝ)|)).card : ℝ) ≤
        (((range (ostQ a N)).filter (fun m => u ≤ (ostSum a m : ℝ) - ostMean a * (N : ℝ))).card : ℝ) +
        (((range (ostQ a N)).filter (fun m => u ≤ ostMean a * (N : ℝ) - (ostSum a m : ℝ))).card : ℝ) := by
      exact_mod_cast hcard_le
    calc (((range (ostQ a N)).filter (fun m => u ≤ |(ostSum a m : ℝ) - ostMean a * (N : ℝ)|)).card : ℝ) /
            (ostQ a N : ℝ)
        ≤ ((((range (ostQ a N)).filter (fun m => u ≤ (ostSum a m : ℝ) - ostMean a * (N : ℝ))).card : ℝ) +
            (((range (ostQ a N)).filter (fun m => u ≤ ostMean a * (N : ℝ) - (ostSum a m : ℝ))).card : ℝ)) /
            (ostQ a N : ℝ) := div_le_div_of_nonneg_right hcast hq_pos.le
      _ = (((range (ostQ a N)).filter (fun m => u ≤ (ostSum a m : ℝ) - ostMean a * (N : ℝ))).card : ℝ) /
            (ostQ a N : ℝ) +
          (((range (ostQ a N)).filter (fun m => u ≤ ostMean a * (N : ℝ) - (ostSum a m : ℝ))).card : ℝ) /
            (ostQ a N : ℝ) := add_div _ _ _
      _ ≤ 72 * Real.exp (-(u ^ 2 / (4 * (a : ℝ) ^ 2 * (N : ℝ)))) := by linarith

/-! ## 4. Main Theorem: Lemma `lem:ostrowski_conc` -/

set_option maxHeartbeats 800000 in
/-- **Paper: D14 §4, Lemma `lem:ostrowski_conc` (Ostrowski Concentration on Prefix Cylinders)**:
Let `a ≥ 1` and `1 ≤ p₁ < p₂`. There exist a stationary mean `μ_a > 0` (`ostMean a`), constants
`c_a > 0`, `C_a > 0`, `K_err > 0` (depending only on `a`), and an absolute constant `900`
such that for all `M ≥ C_a * log (p₂ + 2)`, on `[0, q_M)` the set of `n` failing
`|s_{α_a}(p_ℓ n) - μ_a M| ≤ K_err * M^{3/4}` for either `ℓ ∈ {1, 2}` has density at most
`900 * exp(-c_a * M^{1/2} / (log (p₂ + 2))^2)`.

Both `O_a(M^{3/4})` and `O(exp(...))` are realized with explicit constants (`K_err = 2`,
`C_a = 1`, `900` absolute). Zero external axioms are used. -/
theorem lem_ostrowski_conc {a : ℕ} (ha : 1 ≤ a) :
    ∃ (μ_a c_a C_a K_err : ℝ),
      0 < μ_a ∧ 0 < c_a ∧ 0 < C_a ∧ 0 < K_err ∧
      ∀ {p₁ p₂ M : ℕ}, 1 ≤ p₁ → p₁ < p₂ → C_a * Real.log ((p₂ : ℝ) + 2) ≤ (M : ℝ) →
        (((range (ostQ a M)).filter (fun n =>
            K_err * (M : ℝ) ^ ((3 : ℝ) / 4) < |(ostSum a (p₁ * n) : ℝ) - μ_a * (M : ℝ)| ∨
            K_err * (M : ℝ) ^ ((3 : ℝ) / 4) < |(ostSum a (p₂ * n) : ℝ) - μ_a * (M : ℝ)|)).card : ℝ) /
          (ostQ a M : ℝ) ≤
        900 * Real.exp (-(c_a * (M : ℝ) ^ ((1 : ℝ) / 2) / (Real.log ((p₂ : ℝ) + 2)) ^ 2)) := by
  have hb1 : 1 < beta a := beta_gt_one ha
  have hbpos : 0 < beta a := by linarith
  have hlogb : 0 < Real.log (beta a) := Real.log_pos hb1
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have ha1_r : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  set D_a : ℝ := max (128 * (a : ℝ) ^ 2 * (1 / Real.log (beta a) + 7))
                     (16 * (a : ℝ) ^ 2 * (8 * Real.log (beta a) + 1) + 16)
  have hDa_ge1 : 1 ≤ D_a := by
    dsimp [D_a]
    refine le_trans ?_ (le_max_right _ _)
    have : 0 ≤ 16 * (a : ℝ) ^ 2 * (8 * Real.log (beta a) + 1) := by positivity
    linarith
  have hDa_pos : 0 < D_a := by linarith
  set c_a : ℝ := 1 / (64 * (a : ℝ) ^ 2 * D_a ^ 2)
  have hca_pos : 0 < c_a := by dsimp [c_a]; positivity
  refine ⟨ostMean a, c_a, 1, 2, ostMean_pos ha, hca_pos, by norm_num, by norm_num, ?_⟩
  intro p₁ p₂ M hp₁ hp12 hM_lo
  have hlogp_gt1 : 1 < Real.log ((p₂ : ℝ) + 2) := by
    have hge4 : (4 : ℝ) ≤ (p₂ : ℝ) + 2 := by
      have : 2 ≤ p₂ := by omega
      have : (2 : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast this
      linarith
    have he3 : Real.exp 1 < 4 := by
      have h := exp_le_one_add_add_sq (x := 1) (by norm_num)
      linarith
    have h1 : Real.exp 1 < (p₂ : ℝ) + 2 := lt_of_lt_of_le he3 hge4
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) h1
  have hlogp_pos : 0 < Real.log ((p₂ : ℝ) + 2) := by linarith
  have hM_pos_r : (1 : ℝ) < (M : ℝ) := by linarith
  have hM_pos : 1 ≤ M := by
    have : 1 < M := by exact_mod_cast hM_pos_r
    omega
  have hqM_pos : (0 : ℝ) < (ostQ a M : ℝ) := by exact_mod_cast ostQ_pos ha M
  by_cases hsmall : (M : ℝ) ^ ((1 : ℝ) / 2) ≤ D_a ^ 2 * (Real.log ((p₂ : ℝ) + 2)) ^ 2
  · have hdens_le1 :
        (((range (ostQ a M)).filter (fun n =>
            2 * (M : ℝ) ^ ((3 : ℝ) / 4) < |(ostSum a (p₁ * n) : ℝ) - ostMean a * (M : ℝ)| ∨
            2 * (M : ℝ) ^ ((3 : ℝ) / 4) < |(ostSum a (p₂ * n) : ℝ) - ostMean a * (M : ℝ)|)).card : ℝ) /
          (ostQ a M : ℝ) ≤ 1 := by
      rw [div_le_one hqM_pos]
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    have hexp_arg : c_a * (M : ℝ) ^ ((1 : ℝ) / 2) / (Real.log ((p₂ : ℝ) + 2)) ^ 2 ≤ 1 := by
      rw [div_le_one (pow_pos hlogp_pos 2)]
      have hca_le : c_a * D_a ^ 2 ≤ 1 := by
        dsimp [c_a]
        have h1 : 1 / (64 * (a : ℝ) ^ 2 * D_a ^ 2) * D_a ^ 2 = 1 / (64 * (a : ℝ) ^ 2) := by
          field_simp [hDa_pos.ne', ha_pos.ne']
        rw [h1, div_le_one (by positivity)]
        nlinarith
      calc c_a * (M : ℝ) ^ ((1 : ℝ) / 2)
          ≤ c_a * (D_a ^ 2 * (Real.log ((p₂ : ℝ) + 2)) ^ 2) := mul_le_mul_of_nonneg_left hsmall hca_pos.le
        _ = (c_a * D_a ^ 2) * (Real.log ((p₂ : ℝ) + 2)) ^ 2 := by ring
        _ ≤ 1 * (Real.log ((p₂ : ℝ) + 2)) ^ 2 := mul_le_mul_of_nonneg_right hca_le (sq_nonneg _)
        _ = (Real.log ((p₂ : ℝ) + 2)) ^ 2 := one_mul _
    have hexp_ge : (1 / 3 : ℝ) ≤
        Real.exp (-(c_a * (M : ℝ) ^ ((1 : ℝ) / 2) / (Real.log ((p₂ : ℝ) + 2)) ^ 2)) := by
      have he3 : Real.exp 1 ≤ 3 := by linarith [exp_le_one_add_add_sq (x := 1) (by norm_num)]
      have h1 : Real.exp (-1) ≤ Real.exp (-(c_a * (M : ℝ) ^ ((1 : ℝ) / 2) / (Real.log ((p₂ : ℝ) + 2)) ^ 2)) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) he3
      linarith
    linarith
  · push Not at hsmall
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hM14_gt : D_a * Real.log ((p₂ : ℝ) + 2) < (M : ℝ) ^ ((1 : ℝ) / 4) := by
      have hsq1 : ((M : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = (M : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM_nn]; norm_num
      have hsq2 : (D_a * Real.log ((p₂ : ℝ) + 2)) ^ 2 = D_a ^ 2 * (Real.log ((p₂ : ℝ) + 2)) ^ 2 := by ring
      nlinarith [Real.rpow_nonneg hM_nn ((1 : ℝ) / 4)]
    set k0 : ℕ := Int.toNat ⌈Real.log ((p₂ : ℝ) + 2) / Real.log (beta a)⌉
    set K : ℕ := k0 + 6
    have hceil_nn : 0 ≤ ⌈Real.log ((p₂ : ℝ) + 2) / Real.log (beta a)⌉ :=
      Int.ceil_nonneg (div_nonneg hlogp_pos.le hlogb.le)
    have hk0_eq : (k0 : ℝ) = (⌈Real.log ((p₂ : ℝ) + 2) / Real.log (beta a)⌉ : ℝ) := by
      dsimp [k0]; exact_mod_cast Int.toNat_of_nonneg hceil_nn
    have hK_le : (K : ℝ) ≤ (1 / Real.log (beta a) + 7) * Real.log ((p₂ : ℝ) + 2) := by
      have hcl : (⌈Real.log ((p₂ : ℝ) + 2) / Real.log (beta a)⌉ : ℝ) <
          Real.log ((p₂ : ℝ) + 2) / Real.log (beta a) + 1 := Int.ceil_lt_add_one _
      have hK_eq : (K : ℝ) = (k0 : ℝ) + 6 := by dsimp [K]; push_cast; ring
      rw [hK_eq, hk0_eq]
      have hdiv : Real.log ((p₂ : ℝ) + 2) / Real.log (beta a) = (1 / Real.log (beta a)) * Real.log ((p₂ : ℝ) + 2) := by
        ring
      nlinarith
    have hDa_ge_K : 128 * (a : ℝ) ^ 2 * (1 / Real.log (beta a) + 7) ≤ D_a := le_max_left _ _
    have hDa_ge_b : 16 * (a : ℝ) ^ 2 * (8 * Real.log (beta a) + 1) + 16 ≤ D_a := le_max_right _ _
    have hK_lt_M14 : 128 * (a : ℝ) ^ 2 * (K : ℝ) < (M : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 : 128 * (a : ℝ) ^ 2 * (K : ℝ) ≤ D_a * Real.log ((p₂ : ℝ) + 2) := by
        calc 128 * (a : ℝ) ^ 2 * (K : ℝ)
            ≤ 128 * (a : ℝ) ^ 2 * ((1 / Real.log (beta a) + 7) * Real.log ((p₂ : ℝ) + 2)) :=
              mul_le_mul_of_nonneg_left hK_le (by positivity)
          _ = (128 * (a : ℝ) ^ 2 * (1 / Real.log (beta a) + 7)) * Real.log ((p₂ : ℝ) + 2) := by ring
          _ ≤ D_a * Real.log ((p₂ : ℝ) + 2) := mul_le_mul_of_nonneg_right hDa_ge_K hlogp_pos.le
      linarith
    have hM14_ge1 : 1 ≤ (M : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hM_pos_r.le (by norm_num)
    have hM14_le_M12 : (M : ℝ) ^ ((1 : ℝ) / 4) ≤ (M : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hM_pos_r.le (by norm_num)
    have hM14_le_M34 : (M : ℝ) ^ ((1 : ℝ) / 4) ≤ (M : ℝ) ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le hM_pos_r.le (by norm_num)
    have hK_le_M : (K : ℝ) ≤ (M : ℝ) := by
      have hM14_le_M : (M : ℝ) ^ ((1 : ℝ) / 4) ≤ (M : ℝ) := by
        calc (M : ℝ) ^ ((1 : ℝ) / 4) ≤ (M : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM_pos_r.le (by norm_num)
          _ = (M : ℝ) := Real.rpow_one _
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      have hK_le_128 : (K : ℝ) ≤ 128 * (a : ℝ) ^ 2 * (K : ℝ) := by
        have h128 : (1 : ℝ) ≤ 128 * (a : ℝ) ^ 2 := by nlinarith
        exact le_mul_of_one_le_left hK_nn h128
      linarith
    set N := M + K
    have hN_pos : 1 ≤ N := by dsimp [N]; omega
    have hN_le_2M : (N : ℝ) ≤ 2 * (M : ℝ) := by dsimp [N]; push_cast; linarith
    have hmuK_le : ostMean a * (K : ℝ) ≤ (M : ℝ) ^ ((3 : ℝ) / 4) := by
      have hmu_le := ostMean_le_half_a ha
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      have hcoef : ostMean a ≤ 128 * (a : ℝ) ^ 2 := by nlinarith
      calc ostMean a * (K : ℝ)
          ≤ (128 * (a : ℝ) ^ 2) * (K : ℝ) := mul_le_mul_of_nonneg_right hcoef hK_nn
        _ ≤ (M : ℝ) ^ ((1 : ℝ) / 4) := hK_lt_M14.le
        _ ≤ (M : ℝ) ^ ((3 : ℝ) / 4) := hM14_le_M34
    have hbeta5_ge6 : (6 : ℝ) ≤ (beta a) ^ 5 := by
      have hsq : (beta a) ^ 2 = (a : ℝ) * beta a + 1 := beta_sq
      have h2 : (beta a) ^ 2 ≥ beta a + 1 := by nlinarith
      have h3 : (beta a) ^ 3 ≥ 2 * beta a + 1 := by
        have : (beta a) ^ 3 = (beta a) ^ 2 * beta a := by ring
        nlinarith
      have h4 : (beta a) ^ 4 ≥ 3 * beta a + 2 := by
        have : (beta a) ^ 4 = (beta a) ^ 3 * beta a := by ring
        nlinarith
      have h5 : (beta a) ^ 5 ≥ 5 * beta a + 3 := by
        have : (beta a) ^ 5 = (beta a) ^ 4 * beta a := by ring
        nlinarith
      linarith
    have hpq_le : ∀ p : ℕ, p ≤ p₂ → p * ostQ a M ≤ ostQ a N := by
      intro p hp
      have hk0 : Real.log ((p₂ : ℝ) + 2) / Real.log (beta a) ≤ (k0 : ℝ) := by
        rw [hk0_eq]; exact Int.le_ceil _
      have hbk0 : (p₂ : ℝ) + 2 ≤ (beta a) ^ k0 := by
        have h2 := (div_le_iff₀ hlogb).mp hk0
        rw [← Real.exp_log (by positivity : (0 : ℝ) < (p₂ : ℝ) + 2),
            ← Real.exp_log (pow_pos hbpos k0), Real.log_pow]
        exact Real.exp_le_exp.mpr h2
      have hbK_ge : ((p₂ : ℝ) + 2) * (6 * beta a) ≤ (beta a) ^ K := by
        have hK_eq : K = k0 + 6 := rfl
        have h6 : 6 * beta a ≤ (beta a) ^ 6 := by
          have : (beta a) ^ 6 = (beta a) ^ 5 * beta a := by ring
          nlinarith
        rw [hK_eq, pow_add]
        exact mul_le_mul hbk0 h6 (by positivity) (pow_nonneg hbpos.le k0)
      have hreal : (p : ℝ) * (ostQ a M : ℝ) ≤ (ostQ a N : ℝ) := by
        have h1 := ostQ_upper_beta ha M
        have h2 := ostQ_lower_beta ha N
        have hsig_le : sigma a ≤ 2 := by unfold sigma; split_ifs <;> omega
        have hpow_le : (beta a) ^ (M + sigma a - 1) ≤ (beta a) ^ (M + 1) :=
          pow_le_pow_right₀ hb1.le (by omega)
        have hqM_ub : (ostQ a M : ℝ) ≤ 2 * (beta a) ^ (M + 1) := by linarith
        have hp_le : (p : ℝ) ≤ (p₂ : ℝ) + 2 := by
          have : (p : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hp
          linarith
        have hstep : 3 * ((p : ℝ) * (ostQ a M : ℝ)) ≤ (beta a) ^ N := by
          have hN_pow : (beta a) ^ N = (beta a) ^ M * (beta a) ^ K := by dsimp [N]; rw [pow_add]
          have hM1 : (beta a) ^ (M + 1) = (beta a) ^ M * beta a := by rw [pow_succ]
          rw [hN_pow]
          calc 3 * ((p : ℝ) * (ostQ a M : ℝ))
              ≤ 3 * (((p₂ : ℝ) + 2) * (2 * (beta a) ^ (M + 1))) := by
                have hmul := mul_le_mul hp_le hqM_ub (Nat.cast_nonneg _) (by positivity)
                linarith
            _ = (beta a) ^ M * (((p₂ : ℝ) + 2) * (6 * beta a)) := by rw [hM1]; ring
            _ ≤ (beta a) ^ M * (beta a) ^ K := mul_le_mul_of_nonneg_left hbK_ge (pow_nonneg hbpos.le M)
        linarith
      exact_mod_cast hreal
    have hsingle : ∀ p : ℕ, 1 ≤ p → p ≤ p₂ →
        (((range (ostQ a M)).filter (fun n =>
            2 * (M : ℝ) ^ ((3 : ℝ) / 4) < |(ostSum a (p * n) : ℝ) - ostMean a * (M : ℝ)|)).card : ℝ) /
          (ostQ a M : ℝ) ≤
        450 * Real.exp (-(c_a * (M : ℝ) ^ ((1 : ℝ) / 2) / (Real.log ((p₂ : ℝ) + 2)) ^ 2)) := by
      intro p hp_pos hpp2
      set S_p := (range (ostQ a M)).filter (fun n =>
        2 * (M : ℝ) ^ ((3 : ℝ) / 4) < |(ostSum a (p * n) : ℝ) - ostMean a * (M : ℝ)|)
      set T_N := (range (ostQ a N)).filter (fun m =>
        (M : ℝ) ^ ((3 : ℝ) / 4) ≤ |(ostSum a m : ℝ) - ostMean a * (N : ℝ)|)
      have hcard_le : S_p.card ≤ T_N.card := by
        have hinj : Set.InjOn (fun n => p * n) (S_p : Set ℕ) := by
          intro x _ y _ hxy; exact Nat.eq_of_mul_eq_mul_left hp_pos hxy
        have himg_sub : S_p.image (fun n => p * n) ⊆ T_N := by
          intro m hm
          rcases mem_image.mp hm with ⟨n, hn, rfl⟩
          rw [mem_filter] at hn
          rw [mem_filter, mem_range]
          refine ⟨?_, ?_⟩
          · have hn_lt : n < ostQ a M := mem_range.mp hn.1
            have h1 : p * n < p * ostQ a M := Nat.mul_lt_mul_of_pos_left hn_lt hp_pos
            exact lt_of_lt_of_le h1 (hpq_le p hpp2)
          · have hN_cast : (N : ℝ) = (M : ℝ) + (K : ℝ) := by dsimp [N]; push_cast; ring
            rw [hN_cast, mul_add]
            have htri : |(ostSum a (p * n) : ℝ) - ostMean a * (M : ℝ)| ≤
                |(ostSum a (p * n) : ℝ) - (ostMean a * (M : ℝ) + ostMean a * (K : ℝ))| +
                |ostMean a * (K : ℝ)| := by
              have h1 := abs_add_le
                ((ostSum a (p * n) : ℝ) - (ostMean a * (M : ℝ) + ostMean a * (K : ℝ)))
                (ostMean a * (K : ℝ))
              have h2 : (ostSum a (p * n) : ℝ) - (ostMean a * (M : ℝ) + ostMean a * (K : ℝ)) +
                  ostMean a * (K : ℝ) = (ostSum a (p * n) : ℝ) - ostMean a * (M : ℝ) := by ring
              rwa [h2] at h1
            rw [abs_of_nonneg (mul_nonneg (ostMean_pos ha).le (Nat.cast_nonneg K))] at htri
            linarith [hn.2]
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card himg_sub
      have hchern := ostSum_chernoff ha hN_pos (u := (M : ℝ) ^ ((3 : ℝ) / 4)) (Real.rpow_nonneg hM_nn _)
      have hqN_pos : (0 : ℝ) < (ostQ a N : ℝ) := by exact_mod_cast ostQ_pos ha N
      have hratio : (ostQ a N : ℝ) / (ostQ a M : ℝ) ≤ 6 * Real.exp (((K : ℝ) + 1) * Real.log (beta a)) := by
        have h1 := ostQ_upper_beta ha N
        have h2 := ostQ_lower_beta ha M
        have hsig_le : sigma a ≤ 2 := by unfold sigma; split_ifs <;> omega
        have hpow_le : (beta a) ^ (N + sigma a - 1) ≤ (beta a) ^ (M + (K + 1)) :=
          pow_le_pow_right₀ hb1.le (by dsimp [N]; omega)
        have hqN_ub : (ostQ a N : ℝ) ≤ 2 * ((beta a) ^ M * (beta a) ^ (K + 1)) := by
          rw [← pow_add]; linarith
        have hexp_K1 : (beta a) ^ (K + 1) = Real.exp (((K : ℝ) + 1) * Real.log (beta a)) := by
          rw [← Real.exp_log (pow_pos hbpos (K + 1)), Real.log_pow]; push_cast; rfl
        rw [div_le_iff₀ hqM_pos, ← hexp_K1]
        have hpow_nn : 0 ≤ (beta a) ^ (K + 1) := pow_nonneg hbpos.le (K + 1)
        nlinarith
      have hexp_diff :
          ((K : ℝ) + 1) * Real.log (beta a) - (((M : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 / (4 * (a : ℝ) ^ 2 * (N : ℝ))) ≤
          -(c_a * (M : ℝ) ^ ((1 : ℝ) / 2) / (Real.log ((p₂ : ℝ) + 2)) ^ 2) := by
        have hsq34 : ((M : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 = (M : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 2) := by
          calc ((M : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 = (M : ℝ) ^ (((3 : ℝ) / 4) * 2) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hM_nn]; norm_num
            _ = (M : ℝ) ^ ((1 : ℝ) + (1 : ℝ) / 2) := by norm_num
            _ = (M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_add (by linarith) _ _
            _ = (M : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 2) := by rw [Real.rpow_one]
        have hcher_lb : (M : ℝ) ^ ((1 : ℝ) / 2) / (8 * (a : ℝ) ^ 2) ≤
            ((M : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 / (4 * (a : ℝ) ^ 2 * (N : ℝ)) := by
          rw [hsq34, div_le_div_iff₀ (by positivity) (by positivity)]
          have hM12_nn : 0 ≤ (M : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hM_nn _
          have h1 : (M : ℝ) ^ ((1 : ℝ) / 2) * (4 * (a : ℝ) ^ 2 * (N : ℝ)) ≤
              (M : ℝ) ^ ((1 : ℝ) / 2) * (4 * (a : ℝ) ^ 2 * (2 * (M : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN_le_2M (by positivity)) hM12_nn
          linarith
        have hK1_log : ((K : ℝ) + 1) * Real.log (beta a) ≤ (M : ℝ) ^ ((1 : ℝ) / 2) / (16 * (a : ℝ) ^ 2) := by
          have hK1_le : ((K : ℝ) + 1) * Real.log (beta a) ≤ (8 * Real.log (beta a) + 1) * Real.log ((p₂ : ℝ) + 2) := by
            have hcl : (⌈Real.log ((p₂ : ℝ) + 2) / Real.log (beta a)⌉ : ℝ) <
                Real.log ((p₂ : ℝ) + 2) / Real.log (beta a) + 1 := Int.ceil_lt_add_one _
            have hK1_eq : (K : ℝ) + 1 = (k0 : ℝ) + 7 := by dsimp [K]; push_cast; ring
            rw [hK1_eq, hk0_eq]
            have h1 : (Real.log ((p₂ : ℝ) + 2) / Real.log (beta a) + 8) * Real.log (beta a) =
                Real.log ((p₂ : ℝ) + 2) + 8 * Real.log (beta a) := by
              field_simp [hlogb.ne']
            have h2 : ((⌈Real.log ((p₂ : ℝ) + 2) / Real.log (beta a)⌉ : ℝ) + 7) * Real.log (beta a) ≤
                (Real.log ((p₂ : ℝ) + 2) / Real.log (beta a) + 8) * Real.log (beta a) :=
              mul_le_mul_of_nonneg_right (by linarith) hlogb.le
            nlinarith
          have h2 : 16 * (a : ℝ) ^ 2 * (((K : ℝ) + 1) * Real.log (beta a)) ≤ D_a * Real.log ((p₂ : ℝ) + 2) := by
            calc 16 * (a : ℝ) ^ 2 * (((K : ℝ) + 1) * Real.log (beta a))
                ≤ 16 * (a : ℝ) ^ 2 * ((8 * Real.log (beta a) + 1) * Real.log ((p₂ : ℝ) + 2)) :=
                  mul_le_mul_of_nonneg_left hK1_le (by positivity)
              _ = (16 * (a : ℝ) ^ 2 * (8 * Real.log (beta a) + 1)) * Real.log ((p₂ : ℝ) + 2) := by ring
              _ ≤ D_a * Real.log ((p₂ : ℝ) + 2) := mul_le_mul_of_nonneg_right (by linarith) hlogp_pos.le
          rw [le_div_iff₀ (by positivity)]
          linarith
        have hca_ub : c_a * (M : ℝ) ^ ((1 : ℝ) / 2) / (Real.log ((p₂ : ℝ) + 2)) ^ 2 ≤
            (M : ℝ) ^ ((1 : ℝ) / 2) / (16 * (a : ℝ) ^ 2) := by
          have hlogsq : (1 : ℝ) ≤ (Real.log ((p₂ : ℝ) + 2)) ^ 2 := by nlinarith
          have hca_le16 : c_a ≤ 1 / (16 * (a : ℝ) ^ 2) := by
            dsimp [c_a]
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hD2 : (1 : ℝ) ≤ D_a ^ 2 := by nlinarith
            nlinarith
          calc c_a * (M : ℝ) ^ ((1 : ℝ) / 2) / (Real.log ((p₂ : ℝ) + 2)) ^ 2
              ≤ c_a * (M : ℝ) ^ ((1 : ℝ) / 2) / 1 := by
                exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hlogsq
            _ = c_a * (M : ℝ) ^ ((1 : ℝ) / 2) := div_one _
            _ ≤ (1 / (16 * (a : ℝ) ^ 2)) * (M : ℝ) ^ ((1 : ℝ) / 2) :=
                mul_le_mul_of_nonneg_right hca_le16 (Real.rpow_nonneg hM_nn _)
            _ = (M : ℝ) ^ ((1 : ℝ) / 2) / (16 * (a : ℝ) ^ 2) := by ring
        have hsub : (M : ℝ) ^ ((1 : ℝ) / 2) / (16 * (a : ℝ) ^ 2) - (M : ℝ) ^ ((1 : ℝ) / 2) / (8 * (a : ℝ) ^ 2) =
            -((M : ℝ) ^ ((1 : ℝ) / 2) / (16 * (a : ℝ) ^ 2)) := by ring
        linarith
      have hcard_r : (S_p.card : ℝ) ≤ (T_N.card : ℝ) := by exact_mod_cast hcard_le
      calc (S_p.card : ℝ) / (ostQ a M : ℝ)
          ≤ (T_N.card : ℝ) / (ostQ a M : ℝ) := div_le_div_of_nonneg_right hcard_r hqM_pos.le
        _ = ((ostQ a N : ℝ) / (ostQ a M : ℝ)) * ((T_N.card : ℝ) / (ostQ a N : ℝ)) := by
            field_simp [hqM_pos.ne', hqN_pos.ne']
        _ ≤ (6 * Real.exp (((K : ℝ) + 1) * Real.log (beta a))) *
            (72 * Real.exp (-(((M : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 / (4 * (a : ℝ) ^ 2 * (N : ℝ))))) :=
            mul_le_mul hratio hchern (div_nonneg (Nat.cast_nonneg _) hqN_pos.le) (by positivity)
        _ = 432 * Real.exp (((K : ℝ) + 1) * Real.log (beta a) -
            (((M : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 / (4 * (a : ℝ) ^ 2 * (N : ℝ)))) := by
            rw [show 6 * Real.exp (((K : ℝ) + 1) * Real.log (beta a)) *
                (72 * Real.exp (-(((M : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 / (4 * (a : ℝ) ^ 2 * (N : ℝ))))) =
                432 * (Real.exp (((K : ℝ) + 1) * Real.log (beta a)) *
                Real.exp (-(((M : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 / (4 * (a : ℝ) ^ 2 * (N : ℝ))))) by ring,
                ← Real.exp_add, sub_eq_add_neg]
        _ ≤ 450 * Real.exp (-(c_a * (M : ℝ) ^ ((1 : ℝ) / 2) / (Real.log ((p₂ : ℝ) + 2)) ^ 2)) := by
            have hexp_le := Real.exp_le_exp.mpr hexp_diff
            have hpos := Real.exp_pos (-(c_a * (M : ℝ) ^ ((1 : ℝ) / 2) / (Real.log ((p₂ : ℝ) + 2)) ^ 2))
            linarith
    set S₁ := (range (ostQ a M)).filter (fun n =>
      2 * (M : ℝ) ^ ((3 : ℝ) / 4) < |(ostSum a (p₁ * n) : ℝ) - ostMean a * (M : ℝ)|)
    set S₂ := (range (ostQ a M)).filter (fun n =>
      2 * (M : ℝ) ^ ((3 : ℝ) / 4) < |(ostSum a (p₂ * n) : ℝ) - ostMean a * (M : ℝ)|)
    set S₁₂ := (range (ostQ a M)).filter (fun n =>
      2 * (M : ℝ) ^ ((3 : ℝ) / 4) < |(ostSum a (p₁ * n) : ℝ) - ostMean a * (M : ℝ)| ∨
      2 * (M : ℝ) ^ ((3 : ℝ) / 4) < |(ostSum a (p₂ * n) : ℝ) - ostMean a * (M : ℝ)|)
    have hcard_union : S₁₂.card ≤ S₁.card + S₂.card := by
      have hsub : S₁₂ ⊆ S₁ ∪ S₂ := by
        intro n hn
        rw [mem_filter] at hn
        rw [mem_union, mem_filter, mem_filter]
        rcases hn.2 with h1 | h2
        · exact Or.inl ⟨hn.1, h1⟩
        · exact Or.inr ⟨hn.1, h2⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcast : (S₁₂.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by exact_mod_cast hcard_union
    have h1 := hsingle p₁ hp₁ hp12.le
    have h2 := hsingle p₂ (by omega) le_rfl
    calc (S₁₂.card : ℝ) / (ostQ a M : ℝ)
        ≤ ((S₁.card : ℝ) + (S₂.card : ℝ)) / (ostQ a M : ℝ) := div_le_div_of_nonneg_right hcast hqM_pos.le
      _ = (S₁.card : ℝ) / (ostQ a M : ℝ) + (S₂.card : ℝ) / (ostQ a M : ℝ) := add_div _ _ _
      _ ≤ 900 * Real.exp (-(c_a * (M : ℝ) ^ ((1 : ℝ) / 2) / (Real.log ((p₂ : ℝ) + 2)) ^ 2)) := by linarith

#print axioms ostMGF_recurrence
#print axioms ostMGF_le
#print axioms ostSum_chernoff
#print axioms lem_ostrowski_conc

end DigitSums.D14OstrowskiConc
