import Mathlib
import DigitSums.D8RowResidual8
import DigitSums.D8RowResidual9

/-!
# D8-RES6: Proposition `pvcc-prop:hbot` (Proposition 6.29), Regime 2 (major arcs of `ϑ 2^t`)
and complete assembly of Row 5 of Theorem 6.31

Paper: D8 (`central_without_the_note.tex`, md5 `4d803d324a8d7a96e925c1dcff3da829`),
Proposition `pvcc-prop:hbot` (line 2184), Regime 2.
-/

set_option autoImplicit false

namespace DigitSums.D8RowResidual10

open Finset Real Complex DigitSums DigitSums.ClassicalIneq DigitSums.D8Coverage
open DigitSums.D8RowResidual DigitSums.D8RowResidual5 DigitSums.D8RowResidual8 DigitSums.D8RowResidual9 DigitSums.D8DivMoments
open scoped ArithmeticFunction.vonMangoldt

/-! ## Part 1: Partial summation & exponential bounds -/

/-- `‖eC x - 1‖ ≤ 7 * |x|` for all `x : ℝ`. -/
lemma norm_eC_sub_one_le (x : ℝ) : ‖eC x - 1‖ ≤ 7 * |x| := by
  have h1 : eC x - 1 = eC (x / 2) * (eC (x / 2) - eC (-(x / 2))) := by
    rw [mul_sub, ← eC_add, ← eC_add]
    have ha : x / 2 + x / 2 = x := by ring
    have hb : x / 2 + -(x / 2) = 0 := by ring
    rw [ha, hb, eC_zero]
  have h2 : eC (x / 2) - eC (-(x / 2)) = (2 : ℂ) * Complex.I * ((Real.sin (Real.pi * x) : ℝ) : ℂ) := by
    unfold eC
    have hp : (2 : ℂ) * ↑Real.pi * Complex.I * ↑(x / 2) = ↑(Real.pi * x) * Complex.I := by push_cast; ring
    have hm : (2 : ℂ) * ↑Real.pi * Complex.I * ↑(-(x / 2)) = ↑(-(Real.pi * x)) * Complex.I := by push_cast; ring
    rw [hp, hm, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
        Complex.ofReal_sin]
    ring
  rw [h1, norm_mul, norm_eC, one_mul, h2, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hsin_le : |Real.sin (Real.pi * x)| ≤ Real.pi * |x| := by
    calc |Real.sin (Real.pi * x)| ≤ |Real.pi * x| := Real.abs_sin_le_abs
      _ = Real.pi * |x| := by rw [abs_mul, abs_of_pos Real.pi_pos]
  have hpi : Real.pi < 3.5 := Real.pi_lt_d2.trans (by norm_num)
  nlinarith [abs_nonneg x]

/-- Abel partial summation for `eC (β * x)` on `Icc 1 N`. -/
theorem partial_summation_eC (N : ℕ) (f : ℕ → ℂ) (β : ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hS : ∀ u ∈ Icc 1 N, ‖∑ x ∈ Icc 1 u, f x‖ ≤ M) :
    ‖∑ x ∈ Icc 1 N, f x * eC (β * x)‖ ≤ (1 + 7 * (N : ℝ) * |β|) * M := by
  by_cases hN0 : N = 0
  · subst hN0; simp [hM]
  set S : ℕ → ℂ := fun u => ∑ x ∈ Icc 1 u, f x
  have hS0 : S 0 = 0 := by simp [S]
  have hdiff : ∀ x : ℕ, 1 ≤ x → f x = S x - S (x - 1) := by
    intro x hx
    simp only [S]
    have hIcc : Icc 1 x = insert x (Icc 1 (x - 1)) := by
      ext y; simp only [mem_Icc, mem_insert]; omega
    have hnot : x ∉ Icc 1 (x - 1) := by simp only [mem_Icc]; omega
    rw [hIcc, sum_insert hnot]; ring
  have habel : ∑ x ∈ Icc 1 N, f x * eC (β * x) =
      S N * eC (β * N) - ∑ u ∈ Icc 1 (N - 1), S u * (eC (β * ((u + 1 : ℕ) : ℝ)) - eC (β * u)) := by
    have h1 : ∑ x ∈ Icc 1 N, f x * eC (β * x) =
        ∑ x ∈ Icc 1 N, S x * eC (β * x) - ∑ x ∈ Icc 1 N, S (x - 1) * eC (β * x) := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl; intro x hx
      rw [hdiff x (mem_Icc.1 hx).1]; ring
    have h2 : ∑ x ∈ Icc 1 N, S (x - 1) * eC (β * x) =
        ∑ u ∈ Icc 1 (N - 1), S u * eC (β * ((u + 1 : ℕ) : ℝ)) := by
      have hsplit : Icc 1 N = insert 1 (Icc 2 N) := by ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hsplit, sum_insert (by simp), show (1 - 1 : ℕ) = 0 by rfl, hS0, zero_mul, zero_add]
      refine sum_bij (fun x _ => x - 1) ?_ ?_ ?_ ?_
      · intro x hx; simp only [mem_Icc] at hx ⊢; omega
      · intro x₁ hx₁ x₂ hx₂ heq; simp only [mem_Icc] at hx₁ hx₂; omega
      · intro u hu; simp only [mem_Icc] at hu; refine ⟨u + 1, mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
      · intro x hx; simp only [mem_Icc] at hx; rw [show x - 1 + 1 = x by omega]
    have h3 : ∑ x ∈ Icc 1 N, S x * eC (β * x) =
        S N * eC (β * N) + ∑ u ∈ Icc 1 (N - 1), S u * eC (β * u) := by
      have hsplit : Icc 1 N = insert N (Icc 1 (N - 1)) := by ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hsplit, sum_insert (by simp only [mem_Icc]; omega)]
    rw [h1, h2, h3]
    have hsub : ∑ u ∈ Icc 1 (N - 1), S u * (eC (β * ((u + 1 : ℕ) : ℝ)) - eC (β * u)) =
        ∑ u ∈ Icc 1 (N - 1), S u * eC (β * ((u + 1 : ℕ) : ℝ)) -
        ∑ u ∈ Icc 1 (N - 1), S u * eC (β * u) := by
      rw [← sum_sub_distrib]; apply sum_congr rfl; intro u _; ring
    rw [hsub]; ring
  rw [habel]
  have hstep : ∀ u ∈ Icc 1 (N - 1), ‖S u * (eC (β * ((u + 1 : ℕ) : ℝ)) - eC (β * u))‖ ≤ 7 * |β| * M := by
    intro u hu
    have huN : u ∈ Icc 1 N := mem_Icc.2 ⟨(mem_Icc.1 hu).1, by have := (mem_Icc.1 hu).2; omega⟩
    have heq : eC (β * ((u + 1 : ℕ) : ℝ)) - eC (β * u) = eC (β * u) * (eC β - 1) := by
      rw [mul_sub, mul_one, ← eC_add]; congr 1; push_cast; ring
    rw [norm_mul, heq, norm_mul, norm_eC, one_mul]
    calc ‖S u‖ * ‖eC β - 1‖ ≤ M * (7 * |β|) :=
          mul_le_mul (hS u huN) (norm_eC_sub_one_le β) (norm_nonneg _) hM
      _ = 7 * |β| * M := by ring
  calc ‖S N * eC (β * N) - ∑ u ∈ Icc 1 (N - 1), S u * (eC (β * ((u + 1 : ℕ) : ℝ)) - eC (β * u))‖
      ≤ ‖S N * eC (β * N)‖ + ‖∑ u ∈ Icc 1 (N - 1), S u * (eC (β * ((u + 1 : ℕ) : ℝ)) - eC (β * u))‖ :=
        norm_sub_le _ _
    _ ≤ M + ∑ u ∈ Icc 1 (N - 1), ‖S u * (eC (β * ((u + 1 : ℕ) : ℝ)) - eC (β * u))‖ := by
        gcongr
        · rw [norm_mul, norm_eC, mul_one]; exact hS N (mem_Icc.2 ⟨by omega, le_rfl⟩)
        · exact norm_sum_le _ _
    _ ≤ M + ∑ _u ∈ Icc 1 (N - 1), (7 * |β| * M) := by gcongr with u hu; exact hstep u hu
    _ = M + ((N - 1 : ℕ) : ℝ) * (7 * |β| * M) := by rw [sum_const, Nat.card_Icc, show N - 1 + 1 - 1 = N - 1 by omega, nsmul_eq_mul]
    _ ≤ M + (N : ℝ) * (7 * |β| * M) := by
        have hle : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 7 * |β|) hM]
    _ = (1 + 7 * (N : ℝ) * |β|) * M := by ring

/-- Abel partial summation for `Real.log k` on `Icc 1 N`. -/
theorem partial_summation_log (N : ℕ) (f : ℕ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hS : ∀ u ∈ Icc 1 N, ‖∑ x ∈ Icc 1 u, f x‖ ≤ M) :
    ‖∑ x ∈ Icc 1 N, ((Real.log x : ℝ) : ℂ) * f x‖ ≤ 2 * Real.log (max N 1 : ℕ) * M := by
  by_cases hN0 : N = 0
  · subst hN0; simp [hM]
  have hN1 : 1 ≤ N := by omega
  have hmax : max N 1 = N := max_eq_left hN1
  rw [hmax]
  set S : ℕ → ℂ := fun u => ∑ x ∈ Icc 1 u, f x
  have hS0 : S 0 = 0 := by simp [S]
  have hdiff : ∀ x : ℕ, 1 ≤ x → f x = S x - S (x - 1) := by
    intro x hx
    simp only [S]
    have hIcc : Icc 1 x = insert x (Icc 1 (x - 1)) := by ext y; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp only [mem_Icc]; omega)]; ring
  have habel : ∑ x ∈ Icc 1 N, ((Real.log x : ℝ) : ℂ) * f x =
      ((Real.log N : ℝ) : ℂ) * S N -
      ∑ u ∈ Icc 1 (N - 1), (((Real.log ((u + 1 : ℕ) : ℝ) - Real.log (u : ℝ)) : ℝ) : ℂ) * S u := by
    have h1 : ∑ x ∈ Icc 1 N, ((Real.log x : ℝ) : ℂ) * f x =
        ∑ x ∈ Icc 1 N, ((Real.log x : ℝ) : ℂ) * S x - ∑ x ∈ Icc 1 N, ((Real.log x : ℝ) : ℂ) * S (x - 1) := by
      rw [← sum_sub_distrib]; apply sum_congr rfl; intro x hx; rw [hdiff x (mem_Icc.1 hx).1]; ring
    have h2 : ∑ x ∈ Icc 1 N, ((Real.log x : ℝ) : ℂ) * S (x - 1) =
        ∑ u ∈ Icc 1 (N - 1), ((Real.log ((u + 1 : ℕ) : ℝ) : ℝ) : ℂ) * S u := by
      have hsplit : Icc 1 N = insert 1 (Icc 2 N) := by ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hsplit, sum_insert (by simp), show (1 - 1 : ℕ) = 0 by rfl, hS0, mul_zero, zero_add]
      refine sum_bij (fun x _ => x - 1) ?_ ?_ ?_ ?_
      · intro x hx; simp only [mem_Icc] at hx ⊢; omega
      · intro x₁ hx₁ x₂ hx₂ heq; simp only [mem_Icc] at hx₁ hx₂; omega
      · intro u hu; simp only [mem_Icc] at hu; refine ⟨u + 1, mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
      · intro x hx; simp only [mem_Icc] at hx; rw [show x - 1 + 1 = x by omega]
    have h3 : ∑ x ∈ Icc 1 N, ((Real.log x : ℝ) : ℂ) * S x =
        ((Real.log N : ℝ) : ℂ) * S N + ∑ u ∈ Icc 1 (N - 1), ((Real.log u : ℝ) : ℂ) * S u := by
      have hsplit : Icc 1 N = insert N (Icc 1 (N - 1)) := by ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hsplit, sum_insert (by simp only [mem_Icc]; omega)]
    rw [h1, h2, h3]
    have hsub : ∑ u ∈ Icc 1 (N - 1), (((Real.log ((u + 1 : ℕ) : ℝ) - Real.log (u : ℝ)) : ℝ) : ℂ) * S u =
        ∑ u ∈ Icc 1 (N - 1), ((Real.log ((u + 1 : ℕ) : ℝ) : ℝ) : ℂ) * S u -
        ∑ u ∈ Icc 1 (N - 1), ((Real.log u : ℝ) : ℂ) * S u := by
      rw [← sum_sub_distrib]; apply sum_congr rfl; intro u _; push_cast; ring
    rw [hsub]; ring
  rw [habel]
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  have htel : ∑ u ∈ Icc 1 (N - 1), (Real.log ((u + 1 : ℕ) : ℝ) - Real.log (u : ℝ)) = Real.log (N : ℝ) := by
    have hind : ∀ m : ℕ, 1 ≤ m → ∑ u ∈ Icc 1 (m - 1), (Real.log ((u + 1 : ℕ) : ℝ) - Real.log (u : ℝ)) = Real.log (m : ℝ) := by
      intro m; induction m with
      | zero => intro h; omega
      | succ m ih =>
        intro _
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hm1 : 1 ≤ m := by omega
          have hI : Icc 1 m = insert m (Icc 1 (m - 1)) := by ext u; simp only [mem_Icc, mem_insert]; omega
          rw [show m + 1 - 1 = m by omega, hI, sum_insert (by simp only [mem_Icc]; omega), ih hm1]
          ring
    exact hind N hN1
  calc ‖((Real.log N : ℝ) : ℂ) * S N -
          ∑ u ∈ Icc 1 (N - 1), (((Real.log ((u + 1 : ℕ) : ℝ) - Real.log (u : ℝ)) : ℝ) : ℂ) * S u‖
      ≤ ‖((Real.log N : ℝ) : ℂ) * S N‖ +
        ‖∑ u ∈ Icc 1 (N - 1), (((Real.log ((u + 1 : ℕ) : ℝ) - Real.log (u : ℝ)) : ℝ) : ℂ) * S u‖ :=
        norm_sub_le _ _
    _ ≤ Real.log (N : ℝ) * M +
        ∑ u ∈ Icc 1 (N - 1), (Real.log ((u + 1 : ℕ) : ℝ) - Real.log (u : ℝ)) * M := by
        gcongr
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn]
          exact mul_le_mul_of_nonneg_left (hS N (mem_Icc.2 ⟨hN1, le_rfl⟩)) hlog_nn
        · refine (norm_sum_le _ _).trans (sum_le_sum fun u hu => ?_)
          have hu1 : 1 ≤ u := (mem_Icc.1 hu).1
          have hdiff_nn : 0 ≤ Real.log ((u + 1 : ℕ) : ℝ) - Real.log (u : ℝ) := by
            have : Real.log (u : ℝ) ≤ Real.log ((u + 1 : ℕ) : ℝ) :=
              Real.log_le_log (by exact_mod_cast (show 0 < u by omega)) (by exact_mod_cast (show u ≤ u + 1 by omega))
            linarith
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
          exact mul_le_mul_of_nonneg_left (hS u (mem_Icc.2 ⟨hu1, by have := (mem_Icc.1 hu).2; omega⟩)) hdiff_nn
    _ = Real.log (N : ℝ) * M + (∑ u ∈ Icc 1 (N - 1), (Real.log ((u + 1 : ℕ) : ℝ) - Real.log (u : ℝ))) * M := by
        rw [sum_mul]
    _ = 2 * Real.log (N : ℝ) * M := by rw [htel]; ring

/-! ## Part 2: CRT split of `b / (2^t * r)` -/

/-- Split `b / (2^t * r) = c₁ / 2^(t + a) + c₂ / r_odd` with `r = 2^a * r_odd`, `Odd r_odd`,
and `Odd c₁` whenever `a ≥ 1` (i.e. `t < t + a`). -/
theorem crt_split {t r : ℕ} {b : ℤ} (ht : 1 ≤ t) (hr : 1 ≤ r) (hcop : b.natAbs.Coprime r) :
    ∃ (a r_odd : ℕ) (c₁ c₂ : ℤ),
      1 ≤ r_odd ∧ r_odd ≤ r ∧ 2 ^ a ≤ r ∧ Odd r_odd ∧ r = 2 ^ a * r_odd ∧
      (b : ℝ) / ((2 : ℝ) ^ t * (r : ℝ)) = (c₁ : ℝ) / (2 : ℝ) ^ (t + a) + (c₂ : ℝ) / (r_odd : ℝ) ∧
      (t < t + a → Odd c₁) := by
  set a := r.factorization 2
  set r_odd := r / 2 ^ a
  have h2a_dvd : 2 ^ a ∣ r := Nat.ordProj_dvd r 2
  have hr_eq : r = 2 ^ a * r_odd := (Nat.mul_div_cancel' h2a_dvd).symm
  have h2a_le : 2 ^ a ≤ r := Nat.le_of_dvd (by omega) h2a_dvd
  have hrodd_pos : 1 ≤ r_odd := Nat.div_pos h2a_le (by positivity)
  have hrodd_le : r_odd ≤ r := Nat.div_le_self r (2 ^ a)
  have hrodd_odd : Odd r_odd := by
    have hndvd : ¬ 2 ∣ r_odd := by
      intro h2
      have hpow_dvd : 2 ^ (a + 1) ∣ r := by
        obtain ⟨m, hm⟩ := h2
        refine ⟨m, ?_⟩
        calc r = 2 ^ a * r_odd := hr_eq
          _ = 2 ^ a * (2 * m) := by rw [hm]
          _ = 2 ^ (a + 1) * m := by rw [pow_succ]; ring
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega : r ≠ 0)).1 hpow_dvd
      omega
    rw [Nat.odd_iff]; omega
  set e := t + a
  have hcop_er : Nat.Coprime (2 ^ e) r_odd :=
    Nat.Coprime.pow_left e (Nat.coprime_two_left.2 hrodd_odd)
  have hbez := Nat.gcd_eq_gcd_ab (2 ^ e) r_odd
  rw [hcop_er.gcd_eq_one] at hbez
  set c₁ : ℤ := b * Nat.gcdB (2 ^ e) r_odd
  set c₂ : ℤ := b * Nat.gcdA (2 ^ e) r_odd
  have hlin : c₁ * (r_odd : ℤ) + c₂ * ((2 ^ e : ℕ) : ℤ) = b := by
    have h1 : ((2 ^ e : ℕ) : ℤ) * Nat.gcdA (2 ^ e) r_odd + (r_odd : ℤ) * Nat.gcdB (2 ^ e) r_odd = 1 := by
      rw [Nat.cast_one] at hbez; linarith [hbez]
    calc c₁ * (r_odd : ℤ) + c₂ * ((2 ^ e : ℕ) : ℤ)
        = b * (((2 ^ e : ℕ) : ℤ) * Nat.gcdA (2 ^ e) r_odd + (r_odd : ℤ) * Nat.gcdB (2 ^ e) r_odd) := by ring
      _ = b := by rw [h1, mul_one]
  refine ⟨a, r_odd, c₁, c₂, hrodd_pos, hrodd_le, h2a_le, hrodd_odd, hr_eq, ?_, ?_⟩
  · have hlinR : (c₁ : ℝ) * (r_odd : ℝ) + (c₂ : ℝ) * (2 : ℝ) ^ e = (b : ℝ) := by
      have := congrArg (Int.cast : ℤ → ℝ) hlin
      simpa using this
    have hden : (2 : ℝ) ^ t * (r : ℝ) = (2 : ℝ) ^ e * (r_odd : ℝ) := by
      have : (r : ℝ) = (2 : ℝ) ^ a * (r_odd : ℝ) := by exact_mod_cast hr_eq
      rw [this, ← mul_assoc, ← pow_add]
    have h2e_ne : (2 : ℝ) ^ e ≠ 0 := by positivity
    have hrodd_ne : (r_odd : ℝ) ≠ 0 := by positivity
    rw [hden, ← hlinR]; field_simp; ring
  · intro hta
    have ha1 : 1 ≤ a := by omega
    have h2r : 2 ∣ r := dvd_trans (dvd_pow_self 2 (by omega)) h2a_dvd
    have hb_odd : Odd b := by
      have h2nb : ¬ 2 ∣ b.natAbs := by
        intro h2b; have := Nat.dvd_gcd h2b h2r; rw [hcop] at this; omega
      have hmod1 : b.natAbs % 2 = 1 := by omega
      rw [Int.odd_iff]
      have h := Int.natAbs_emod_two b
      omega
    have h2e_even : Even ((2 ^ e : ℕ) : ℤ) := by
      have : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
      obtain ⟨m, hm⟩ := this
      refine ⟨m, ?_⟩; exact_mod_cast (by linarith : 2 ^ e = m + m)
    rw [Int.odd_iff] at hb_odd ⊢
    obtain ⟨m, hm⟩ := h2e_even
    have hroddZ : (r_odd : ℤ) % 2 = 1 := by
      have := Nat.odd_iff.1 hrodd_odd; exact_mod_cast this
    have hmod := congrArg (fun z : ℤ => z % 2) hlin
    rw [hm] at hmod
    have h2c : (c₂ * (m + m)) % 2 = 0 := by
      rw [show c₂ * (m + m) = 2 * (c₂ * m) by ring]; simp
    rw [Int.add_emod, h2c, add_zero, Int.emod_emod, Int.mul_emod, hroddZ, mul_one, Int.emod_emod] at hmod
    omega

/-! ## Part 3: Type I complete-block + tail bound -/

set_option maxHeartbeats 800000 in
theorem typeI_major_bound {n L t e r_odd d K : ℕ} {c₁ c₂ : ℤ}
    (ht1 : 1 ≤ t) (htL : t ≤ L) (hte : t ≤ e) (hr1 : 1 ≤ r_odd) (hrodd : Odd r_odd)
    (hc₁ : t < e → Odd c₁) (hd : Odd d) :
    ‖∑ k ∈ (Icc 1 K).filter Odd,
      (((Hbot n t (d * k) : ℤ) : ℂ) * eC ((c₁ : ℝ) * ((d * k : ℕ) : ℝ) / 2 ^ e)) *
        eC ((c₂ : ℝ) * ((d * k : ℕ) : ℝ) / r_odd)‖ ≤
      (K : ℝ) * (if t < e then 0 else (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3)) +
        (2 : ℝ) ^ e * (r_odd : ℝ) := by
  set F : ℕ → ℂ := fun w => ((Hbot n t w : ℤ) : ℂ) * eC ((c₁ : ℝ) * w / 2 ^ e)
  set G : ℕ → ℂ := fun k => F (d * k) * eC ((c₂ : ℝ) * ((d * k : ℕ) : ℝ) / r_odd)
  set M := 2 ^ e * r_odd
  have hM_pos : 0 < M := by positivity
  have hG1 : ∀ k, ‖G k‖ ≤ 1 := by
    intro k; simp only [G, F, norm_mul, D8RowResidual2.norm_Hbot, norm_eC]; norm_num
  have hF_mod : ∀ w, F (w % 2 ^ e) = F w := by
    intro w; simp only [F]
    have hH : Hbot n t (w % 2 ^ e) = Hbot n t w := by
      unfold Hbot; rw [Nat.mod_mod_of_dvd w (Nat.pow_dvd_pow 2 hte)]
    have heC : eC ((c₁ : ℝ) * ((w % 2 ^ e : ℕ) : ℝ) / 2 ^ e) = eC ((c₁ : ℝ) * w / 2 ^ e) := by
      have hdiv : (w : ℝ) = ((w % 2 ^ e : ℕ) : ℝ) + (2 : ℝ) ^ e * ((w / 2 ^ e : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mod_add_div w (2 ^ e)).symm
      have harg : (c₁ : ℝ) * w / 2 ^ e = (c₁ : ℝ) * ((w % 2 ^ e : ℕ) : ℝ) / 2 ^ e + ((c₁ * ((w / 2 ^ e : ℕ) : ℤ) : ℤ) : ℝ) := by
        have h2e : (2 : ℝ) ^ e ≠ 0 := by positivity
        rw [hdiv, Int.cast_mul, Int.cast_natCast]; field_simp
      rw [harg, eC_add, ClassicalIneq.eC_intCast, mul_one]
    rw [hH, heC]
  have hG_per : ∀ k, G (k + M) = G k := by
    intro k; simp only [G]
    have h1 : F (d * (k + M)) = F (d * k) := by
      rw [← hF_mod (d * (k + M)), ← hF_mod (d * k)]
      congr 1
      have : d * (k + M) = d * k + 2 ^ e * (d * r_odd) := by simp only [M]; ring
      rw [this, Nat.add_mul_mod_self_left]
    have h2 : eC ((c₂ : ℝ) * ((d * (k + M) : ℕ) : ℝ) / r_odd) = eC ((c₂ : ℝ) * ((d * k : ℕ) : ℝ) / r_odd) := by
      have harg : (c₂ : ℝ) * ((d * (k + M) : ℕ) : ℝ) / r_odd =
          (c₂ : ℝ) * ((d * k : ℕ) : ℝ) / r_odd + ((c₂ * ((d * 2 ^ e : ℕ) : ℤ) : ℤ) : ℝ) := by
        have hrne : (r_odd : ℝ) ≠ 0 := by positivity
        simp only [M]; push_cast; field_simp
      rw [harg, eC_add, ClassicalIneq.eC_intCast, mul_one]
    rw [h1, h2]
  set Bsum : ℂ := ∑ k ∈ (range M).filter Odd, G k
  have hBsum_fac : Bsum = (∑ w ∈ (range (2 ^ e)).filter Odd, F (d * w)) *
      (∑ v ∈ range r_odd, eC ((c₂ : ℝ) * ((d * v : ℕ) : ℝ) / r_odd)) := by
    rw [sum_mul_sum, ← sum_product']
    simp only [Bsum]
    have hcop_er : Nat.Coprime (2 ^ e) r_odd :=
      Nat.Coprime.pow_left e (Nat.coprime_two_left.2 hrodd)
    refine sum_bij (fun k _ => (k % 2 ^ e, k % r_odd)) ?_ ?_ ?_ ?_
    · intro k hk
      have hk_odd : Odd k := (mem_filter.1 hk).2
      have h2e : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
      refine mem_product.2 ⟨mem_filter.2 ⟨mem_range.2 (Nat.mod_lt k (by positivity)), ?_⟩,
        mem_range.2 (Nat.mod_lt k (by omega))⟩
      rw [Nat.odd_iff, Nat.mod_mod_of_dvd k h2e, ← Nat.odd_iff]; exact hk_odd
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 : k₁ % 2 ^ e = k₂ % 2 ^ e := congrArg Prod.fst heq
      have h2 : k₁ % r_odd = k₂ % r_odd := congrArg Prod.snd heq
      have hlt1 : k₁ < M := mem_range.1 (mem_filter.1 hk₁).1
      have hlt2 : k₂ < M := mem_range.1 (mem_filter.1 hk₂).1
      have hcrt : k₁ ≡ k₂ [MOD M] := (Nat.modEq_and_modEq_iff_modEq_mul hcop_er).1 ⟨h1, h2⟩
      exact (Nat.mod_eq_of_lt hlt1).symm.trans (Eq.trans hcrt (Nat.mod_eq_of_lt hlt2))
    · rintro ⟨w, v⟩ hwv
      simp only [mem_product, mem_filter, mem_range] at hwv
      obtain ⟨⟨hw_lt, hw_odd⟩, hv_lt⟩ := hwv
      let sol := Nat.chineseRemainder hcop_er w v
      refine ⟨sol.val % M, mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ hM_pos), ?_⟩, ?_⟩
      · have h2e : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
        have h2M : 2 ∣ M := dvd_trans h2e (dvd_mul_right _ _)
        have hmod_e : sol.val % 2 ^ e = w := Eq.trans sol.property.1 (Nat.mod_eq_of_lt hw_lt)
        rw [Nat.odd_iff, Nat.mod_mod_of_dvd _ h2M, ← Nat.mod_mod_of_dvd _ h2e, hmod_e, ← Nat.odd_iff]
        exact hw_odd
      · ext
        · rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]
          exact Eq.trans sol.property.1 (Nat.mod_eq_of_lt hw_lt)
        · rw [Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)]
          exact Eq.trans sol.property.2 (Nat.mod_eq_of_lt hv_lt)
    · intro k _
      simp only [G]
      have h1 : F (d * k) = F (d * (k % 2 ^ e)) := by
        rw [← hF_mod (d * k), ← hF_mod (d * (k % 2 ^ e))]
        congr 1; rw [Nat.mul_mod d k, Nat.mul_mod d (k % 2 ^ e), Nat.mod_mod]
      have h2 : eC ((c₂ : ℝ) * ((d * k : ℕ) : ℝ) / r_odd) = eC ((c₂ : ℝ) * ((d * (k % r_odd) : ℕ) : ℝ) / r_odd) := by
        have hdiv : (k : ℝ) = ((k % r_odd : ℕ) : ℝ) + (r_odd : ℝ) * ((k / r_odd : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mod_add_div k r_odd).symm
        have harg : (c₂ : ℝ) * ((d * k : ℕ) : ℝ) / r_odd =
            (c₂ : ℝ) * ((d * (k % r_odd) : ℕ) : ℝ) / r_odd + ((c₂ * ((d * (k / r_odd) : ℕ) : ℤ) : ℤ) : ℝ) := by
          have hrne : (r_odd : ℝ) ≠ 0 := by positivity
          rw [Nat.cast_mul, hdiv, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
          field_simp
        rw [harg, eC_add, ClassicalIneq.eC_intCast, mul_one]
      rw [h1, h2]
  have hF_shift : ∑ w ∈ (range (2 ^ e)).filter Odd, F (d * w) = ∑ w ∈ (range (2 ^ e)).filter Odd, F w := by
    haveI : NeZero (2 ^ e) := ⟨by positivity⟩
    have hcop_d : Nat.Coprime d (2 ^ e) := Nat.Coprime.pow_right e (Nat.coprime_two_right.2 hd)
    refine sum_bij (fun w _ => (d * w) % 2 ^ e) ?_ ?_ ?_ ?_
    · intro w hw
      have h2e : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
      refine mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ (by positivity)), ?_⟩
      rw [Nat.odd_iff, Nat.mod_mod_of_dvd _ h2e, ← Nat.odd_iff]
      exact hd.mul (mem_filter.1 hw).2
    · intro w₁ hw₁ w₂ hw₂ heq
      have h1 : w₁ < 2 ^ e := mem_range.1 (mem_filter.1 hw₁).1
      have h2 : w₂ < 2 ^ e := mem_range.1 (mem_filter.1 hw₂).1
      have hzm : ((d * w₁ : ℕ) : ZMod (2 ^ e)) = ((d * w₂ : ℕ) : ZMod (2 ^ e)) :=
        (ZMod.natCast_eq_natCast_iff' _ _ _).2 heq
      have hd_inv : (d : ZMod (2 ^ e)) * (d : ZMod (2 ^ e))⁻¹ = 1 := ZMod.coe_mul_inv_eq_one d hcop_d
      have hw_zm : (w₁ : ZMod (2 ^ e)) = (w₂ : ZMod (2 ^ e)) := by
        push_cast at hzm
        have h3 := congrArg (fun z => (d : ZMod (2 ^ e))⁻¹ * z) hzm
        simp only [← mul_assoc, mul_comm ((d : ZMod (2 ^ e))⁻¹) (d : ZMod (2 ^ e)), hd_inv, one_mul] at h3
        exact h3
      have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hw_zm
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; exact hmod
    · intro u hu
      have hu_lt : u < 2 ^ e := mem_range.1 (mem_filter.1 hu).1
      have hu_odd : Odd u := (mem_filter.1 hu).2
      set dinv := ((d : ZMod (2 ^ e))⁻¹).val
      set w := (dinv * u) % 2 ^ e
      have hdw : (d * w) % 2 ^ e = u := by
        have hzm : ((d * w : ℕ) : ZMod (2 ^ e)) = (u : ZMod (2 ^ e)) := by
          simp only [w, dinv, Nat.cast_mul, ZMod.natCast_mod, ZMod.natCast_zmod_val, ← mul_assoc]
          rw [ZMod.coe_mul_inv_eq_one d hcop_d, one_mul]
        have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hzm
        rwa [Nat.mod_eq_of_lt hu_lt] at this
      have hw_odd : Odd w := by
        have h2e : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
        have hdw_odd : Odd (d * w) := by
          rw [Nat.odd_iff, ← Nat.mod_mod_of_dvd (d * w) h2e, hdw, ← Nat.odd_iff]; exact hu_odd
        exact (Nat.odd_mul.1 hdw_odd).2
      exact ⟨w, mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ (by positivity)), hw_odd⟩, hdw⟩
    · intro w _; exact (hF_mod (d * w)).symm
  have hBsum_bd : ‖Bsum‖ ≤ (M : ℝ) * (if t < e then 0 else (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3)) := by
    rw [hBsum_fac, hF_shift, norm_mul]
    have hv_bd : ‖∑ v ∈ range r_odd, eC ((c₂ : ℝ) * ((d * v : ℕ) : ℝ) / r_odd)‖ ≤ (r_odd : ℝ) := by
      calc _ ≤ ∑ _v ∈ range r_odd, (1 : ℝ) := (norm_sum_le _ _).trans (sum_le_sum fun _ _ => (norm_eC _).le)
        _ = (r_odd : ℝ) := by simp
    have hF_bd : ‖∑ w ∈ (range (2 ^ e)).filter Odd, F w‖ ≤
        (2 : ℝ) ^ e * (if t < e then 0 else (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3)) := by
      by_cases hlt : t < e
      · rw [if_pos hlt, mul_zero]
        have h1_zero := Fhat_zero_of_e_gt_t (n := n) (c₁ := c₁) ht1 hlt (hc₁ hlt)
          (1 : DirichletCharacter ℂ (2 ^ e)) (by
            haveI : NeZero (2 ^ e) := ⟨by positivity⟩
            rw [DirichletCharacter.conductor_one]; exact one_dvd _)
        unfold Fhat at h1_zero
        have hne : (1 / (2 : ℂ) ^ (e - 1)) ≠ 0 := div_ne_zero one_ne_zero (pow_ne_zero _ (by norm_num))
        have hsum0 := (mul_eq_zero.1 h1_zero).resolve_left hne
        have heq : ∑ w ∈ (range (2 ^ e)).filter Odd, F w =
            ∑ w ∈ (range (2 ^ e)).filter Odd, F w * starRingEnd ℂ ((1 : DirichletCharacter ℂ (2 ^ e)) (w : ZMod (2 ^ e))) := by
          apply sum_congr rfl; intro w hw
          haveI : NeZero (2 ^ e) := ⟨by positivity⟩
          have hu : IsUnit (w : ZMod (2 ^ e)) :=
            (ZMod.isUnit_iff_coprime w (2 ^ e)).2 (Nat.Coprime.pow_right e (Nat.coprime_two_right.2 (mem_filter.1 hw).2))
          rw [MulChar.one_apply hu, map_one, mul_one]
        rw [heq, hsum0, norm_zero]
      · rw [if_neg hlt]
        have het : e = t := by omega
        subst het
        have heq_F : ∑ w ∈ (range (2 ^ e)).filter Odd, F w =
            ∑ w ∈ (range (2 ^ e)).filter Odd, ((Hbot n e w : ℤ) : ℂ) * eC (((c₁ : ℝ) / 2 ^ e) * w) :=
          sum_congr rfl fun w _ => by simp only [F]; refine congrArg (_ * ·) ?_; congr 1; ring
        rw [heq_F]
        exact Hbot_add_contract_odd (n := n) htL ((c₁ : ℝ) / 2 ^ e)
    calc ‖∑ w ∈ (range (2 ^ e)).filter Odd, F w‖ *
            ‖∑ v ∈ range r_odd, eC ((c₂ : ℝ) * ((d * v : ℕ) : ℝ) / r_odd)‖
        ≤ ((2 : ℝ) ^ e * (if t < e then 0 else (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3))) * (r_odd : ℝ) :=
          mul_le_mul hF_bd hv_bd (norm_nonneg _) (by split_ifs <;> positivity)
      _ = (M : ℝ) * (if t < e then 0 else (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3)) := by
          simp only [M]; push_cast; ring
  set q := K / M
  have hK_split : ∑ k ∈ (Icc 1 K).filter Odd, G k =
      (q : ℂ) * Bsum + ∑ k ∈ (Icc (q * M + 1) K).filter Odd, G k := by
    have hdisj : (Icc 1 K).filter Odd =
        (Icc 1 (q * M)).filter Odd ∪ (Icc (q * M + 1) K).filter Odd := by
      ext k; simp only [mem_filter, mem_union, mem_Icc]
      have hqM : q * M ≤ K := Nat.div_mul_le_self K M
      constructor
      · rintro ⟨⟨h1, h2⟩, hodd⟩
        by_cases hk : k ≤ q * M
        · exact Or.inl ⟨⟨h1, hk⟩, hodd⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hodd⟩
      · rintro (⟨⟨h1, h2⟩, hodd⟩ | ⟨⟨h1, h2⟩, hodd⟩) <;> exact ⟨⟨by omega, by omega⟩, hodd⟩
    have hdj : Disjoint ((Icc 1 (q * M)).filter Odd) ((Icc (q * M + 1) K).filter Odd) := by
      rw [disjoint_left]; intro k hk1 hk2
      simp only [mem_filter, mem_Icc] at hk1 hk2; omega
    rw [hdisj, sum_union hdj]
    congr 1
    have hind : ∀ m : ℕ, ∑ k ∈ (Icc 1 (m * M)).filter Odd, G k = (m : ℂ) * Bsum := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        have hpart : (Icc 1 ((m + 1) * M)).filter Odd =
            (Icc 1 (m * M)).filter Odd ∪ (Icc (m * M + 1) ((m + 1) * M)).filter Odd := by
          ext k; simp only [mem_filter, mem_union, mem_Icc]
          have : m * M ≤ (m + 1) * M := Nat.mul_le_mul_right M (Nat.le_succ m)
          constructor
          · rintro ⟨⟨h1, h2⟩, hodd⟩
            by_cases hk : k ≤ m * M
            · exact Or.inl ⟨⟨h1, hk⟩, hodd⟩
            · exact Or.inr ⟨⟨by omega, h2⟩, hodd⟩
          · rintro (⟨⟨h1, h2⟩, hodd⟩ | ⟨⟨h1, h2⟩, hodd⟩) <;> exact ⟨⟨by omega, by omega⟩, hodd⟩
        have hdj' : Disjoint ((Icc 1 (m * M)).filter Odd) ((Icc (m * M + 1) ((m + 1) * M)).filter Odd) := by
          rw [disjoint_left]; intro k hk1 hk2; simp only [mem_filter, mem_Icc] at hk1 hk2; omega
        rw [hpart, sum_union hdj', ih]
        have hblock : ∑ k ∈ (Icc (m * M + 1) ((m + 1) * M)).filter Odd, G k = Bsum := by
          have h2M : 2 ∣ M := dvd_trans (dvd_pow_self 2 (by omega)) (dvd_mul_right _ _)
          refine sum_bij (fun k _ => k % M) ?_ ?_ ?_ ?_
          · intro k hk
            refine mem_filter.2 ⟨mem_range.2 (Nat.mod_lt k hM_pos), ?_⟩
            rw [Nat.odd_iff, Nat.mod_mod_of_dvd k h2M, ← Nat.odd_iff]; exact (mem_filter.1 hk).2
          · intro k₁ hk₁ k₂ hk₂ heq
            simp only [mem_filter, mem_Icc] at hk₁ hk₂
            have hne1 : k₁ ≠ (m + 1) * M := by
              intro h; have hev : Even k₁ := by rw [h]; exact (even_iff_two_dvd.2 h2M).mul_left (m + 1)
              exact (Nat.not_odd_iff_even.2 hev) hk₁.2
            have hne2 : k₂ ≠ (m + 1) * M := by
              intro h; have hev : Even k₂ := by rw [h]; exact (even_iff_two_dvd.2 h2M).mul_left (m + 1)
              exact (Nat.not_odd_iff_even.2 hev) hk₂.2
            have hq1 : k₁ / M = m := by
              have hlo : m ≤ k₁ / M := (Nat.le_div_iff_mul_le hM_pos).2 (by omega)
              have hhi : k₁ / M < m + 1 := (Nat.div_lt_iff_lt_mul hM_pos).2 (by omega)
              omega
            have hq2 : k₂ / M = m := by
              have hlo : m ≤ k₂ / M := (Nat.le_div_iff_mul_le hM_pos).2 (by omega)
              have hhi : k₂ / M < m + 1 := (Nat.div_lt_iff_lt_mul hM_pos).2 (by omega)
              omega
            rw [← Nat.mod_add_div k₁ M, ← Nat.mod_add_div k₂ M, heq, hq1, hq2]
          · intro r hr
            have hr_lt : r < M := mem_range.1 (mem_filter.1 hr).1
            have hr_odd : Odd r := (mem_filter.1 hr).2
            have hr_pos : 1 ≤ r := hr_odd.pos
            refine ⟨m * M + r, mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by nlinarith⟩, ?_⟩, ?_⟩
            · have hev : Even (m * M) := (even_iff_two_dvd.2 h2M).mul_left m
              rw [add_comm]; exact hr_odd.add_even hev
            · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr_lt]
          · intro k _
            have hper_mul : ∀ s r, G (r + s * M) = G r := by
              intro s; induction s with
              | zero => intro r; simp
              | succ s ihs =>
                intro r; rw [show r + (s + 1) * M = (r + s * M) + M by ring, hG_per, ihs]
            have hdiv := (Nat.mod_add_div k M).symm
            conv_lhs => rw [hdiv, mul_comm M (k / M)]
            exact hper_mul (k / M) (k % M)
        rw [hblock]; push_cast; ring
    exact hind q
  rw [hK_split]
  have htail : ‖∑ k ∈ (Icc (q * M + 1) K).filter Odd, G k‖ ≤ (M : ℝ) := by
    calc ‖∑ k ∈ (Icc (q * M + 1) K).filter Odd, G k‖
        ≤ ∑ _k ∈ (Icc (q * M + 1) K).filter Odd, (1 : ℝ) :=
          (norm_sum_le _ _).trans (sum_le_sum fun k _ => hG1 k)
      _ = (((Icc (q * M + 1) K).filter Odd).card : ℝ) := by simp
      _ ≤ ((Icc (q * M + 1) K).card : ℝ) := by exact_mod_cast card_le_card (filter_subset _ _)
      _ ≤ (M : ℝ) := by
          rw [Nat.card_Icc]
          have hqM : q * M ≤ K := Nat.div_mul_le_self K M
          have hrem : K - q * M < M := by
            have := Nat.mod_lt K hM_pos
            have hdiv : M * q + K % M = K := Nat.div_add_mod K M
            have hmul : q * M = M * q := mul_comm q M
            omega
          exact_mod_cast (show K + 1 - (q * M + 1) ≤ M by omega)
  have hqM_le : (q : ℝ) * (M : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.div_mul_le_self K M
  calc ‖(q : ℂ) * Bsum + ∑ k ∈ (Icc (q * M + 1) K).filter Odd, G k‖
      ≤ ‖(q : ℂ) * Bsum‖ + ‖∑ k ∈ (Icc (q * M + 1) K).filter Odd, G k‖ := norm_add_le _ _
    _ ≤ (q : ℝ) * ((M : ℝ) * (if t < e then 0 else (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3))) + (M : ℝ) := by
        gcongr
        · rw [norm_mul, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left hBsum_bd (Nat.cast_nonneg q)
    _ ≤ (K : ℝ) * (if t < e then 0 else (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3)) + (2 : ℝ) ^ e * (r_odd : ℝ) := by
        have hM_eq : (M : ℝ) = (2 : ℝ) ^ e * (r_odd : ℝ) := by simp only [M]; push_cast; rfl
        rw [← mul_assoc, hM_eq]
        have hnn : 0 ≤ (if t < e then (0 : ℝ) else (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3)) := by
          split_ifs <;> positivity
        have := mul_le_mul_of_nonneg_right hqM_le hnn
        rw [hM_eq] at this
        linarith

/-! ## Part 4: Type II rectangle bound (via `D8RowResidual9`) and `D`-strip hyperbola bound -/

theorem typeII_rect_bound {n L t e K₀ A B r_odd a₁ a₂ : ℕ} {c₁ : ℤ}
    (ht1 : 1 ≤ t) (htL : t ≤ L) (hte : t ≤ e) (he2t : e ≤ 2 * t)
    (hK0_3 : 3 ≤ K₀) (hK0_t : K₀ ≤ t) (hc₁ : t < e → Odd c₁)
    (I J : Finset ℕ) (hI : I ⊆ Ioc A (2 * A)) (hJ : J ⊆ Ioc B (2 * B))
    (α β : ℕ → ℂ) :
    ‖∑ m ∈ I.filter (fun m => Odd m ∧ m % r_odd = a₁),
      ∑ k' ∈ J.filter (fun k' => Odd k' ∧ k' % r_odd = a₂),
        α m * β k' * (((Hbot n t (m * k') : ℤ) : ℂ) * eC ((c₁ : ℝ) * ((m * k' : ℕ) : ℝ) / 2 ^ e))‖ ≤
      (∑ k ∈ range (e + 1),
        (if k ≤ K₀ then
          (if t < e then 0 else (2 : ℝ) ^ (((k + 3 : ℕ) : ℝ) / 2) * (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3))
        else
          2 * Real.sqrt 2 * (2 : ℝ) ^ (-((k / 2 : ℕ) : ℝ) / 2)) *
        Real.sqrt (((A : ℝ) + (2 : ℝ) ^ k) * ((B : ℝ) + (2 : ℝ) ^ k))) *
      Real.sqrt (∑ m ∈ Ioc A (2 * A), ‖α m‖ ^ 2) *
      Real.sqrt (∑ k' ∈ Ioc B (2 * B), ‖β k'‖ ^ 2) := by
  have he1 : 1 ≤ e := le_trans ht1 hte
  haveI : NeZero (2 ^ e) := ⟨by positivity⟩
  set F : ℕ → ℂ := fun w => ((Hbot n t w : ℤ) : ℂ) * eC ((c₁ : ℝ) * w / 2 ^ e)
  have hF_mod : ∀ w, F (w % 2 ^ e) = F w := by
    intro w; simp only [F]
    have hH : Hbot n t (w % 2 ^ e) = Hbot n t w := by
      unfold Hbot; rw [Nat.mod_mod_of_dvd w (Nat.pow_dvd_pow 2 hte)]
    have heC : eC ((c₁ : ℝ) * ((w % 2 ^ e : ℕ) : ℝ) / 2 ^ e) = eC ((c₁ : ℝ) * w / 2 ^ e) := by
      have hdiv : (w : ℝ) = ((w % 2 ^ e : ℕ) : ℝ) + (2 : ℝ) ^ e * ((w / 2 ^ e : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mod_add_div w (2 ^ e)).symm
      have harg : (c₁ : ℝ) * w / 2 ^ e = (c₁ : ℝ) * ((w % 2 ^ e : ℕ) : ℝ) / 2 ^ e + ((c₁ * ((w / 2 ^ e : ℕ) : ℤ) : ℤ) : ℝ) := by
        have h2e : (2 : ℝ) ^ e ≠ 0 := by positivity
        rw [hdiv, Int.cast_mul, Int.cast_natCast]; field_simp
      rw [harg, eC_add, ClassicalIneq.eC_intCast, mul_one]
    rw [hH, heC]
  set SI := I.filter (fun m => Odd m ∧ m % r_odd = a₁)
  set SJ := J.filter (fun k' => Odd k' ∧ k' % r_odd = a₂)
  set α' : ℕ → ℂ := fun m => if m ∈ SI then α m else 0
  set β' : ℕ → ℂ := fun k' => if k' ∈ SJ then β k' else 0
  have hexpand : ∑ m ∈ SI, ∑ k' ∈ SJ, α m * β k' * F (m * k') =
      ∑ χ : DirichletCharacter ℂ (2 ^ e), Fhat e F χ *
        (∑ m ∈ Ioc A (2 * A), α' m * χ (m : ZMod (2 ^ e))) *
        (∑ k' ∈ Ioc B (2 * B), β' k' * χ (k' : ZMod (2 ^ e))) := by
    have h1 : ∀ m ∈ SI, ∀ k' ∈ SJ,
        α m * β k' * F (m * k') =
          ∑ χ : DirichletCharacter ℂ (2 ^ e), Fhat e F χ * (α m * χ (m : ZMod (2 ^ e))) * (β k' * χ (k' : ZMod (2 ^ e))) := by
      intro m hm k' hk'
      have hodd : Odd (m * k') := (mem_filter.1 hm).2.1.mul (mem_filter.1 hk').2.1
      rw [← hF_mod (m * k'), char_fourier_expansion he1 F hodd, mul_sum]
      apply sum_congr rfl; intro χ _
      rw [Nat.cast_mul, map_mul]; ring
    have h2 : ∑ m ∈ SI, ∑ k' ∈ SJ, α m * β k' * F (m * k') =
        ∑ χ : DirichletCharacter ℂ (2 ^ e), Fhat e F χ *
          (∑ m ∈ SI, α m * χ (m : ZMod (2 ^ e))) * (∑ k' ∈ SJ, β k' * χ (k' : ZMod (2 ^ e))) := by
      calc ∑ m ∈ SI, ∑ k' ∈ SJ, α m * β k' * F (m * k')
          = ∑ m ∈ SI, ∑ k' ∈ SJ, ∑ χ : DirichletCharacter ℂ (2 ^ e),
              Fhat e F χ * (α m * χ (m : ZMod (2 ^ e))) * (β k' * χ (k' : ZMod (2 ^ e))) :=
            sum_congr rfl fun m hm => sum_congr rfl fun k' hk' => h1 m hm k' hk'
        _ = ∑ χ : DirichletCharacter ℂ (2 ^ e), ∑ m ∈ SI, ∑ k' ∈ SJ,
              Fhat e F χ * (α m * χ (m : ZMod (2 ^ e))) * (β k' * χ (k' : ZMod (2 ^ e))) := by
            simp_rw [sum_comm (s := SJ)]; rw [sum_comm]
        _ = _ := by
            apply sum_congr rfl; intro χ _
            rw [mul_sum (a := Fhat e F χ), sum_mul]
            apply sum_congr rfl; intro m _
            rw [mul_sum]
    rw [h2]
    apply sum_congr rfl; intro χ _
    have hSI_sub : SI ⊆ Ioc A (2 * A) := (filter_subset _ _).trans hI
    have hSJ_sub : SJ ⊆ Ioc B (2 * B) := (filter_subset _ _).trans hJ
    have hA_eq : ∑ m ∈ Ioc A (2 * A), α' m * χ (m : ZMod (2 ^ e)) = ∑ m ∈ SI, α m * χ (m : ZMod (2 ^ e)) := by
      symm
      calc ∑ m ∈ SI, α m * χ (m : ZMod (2 ^ e))
          = ∑ m ∈ SI, α' m * χ (m : ZMod (2 ^ e)) := sum_congr rfl fun m hm => by simp [α', hm]
        _ = ∑ m ∈ Ioc A (2 * A), α' m * χ (m : ZMod (2 ^ e)) := sum_subset hSI_sub fun m _ hnot => by simp [α', hnot]
    have hB_eq : ∑ k' ∈ Ioc B (2 * B), β' k' * χ (k' : ZMod (2 ^ e)) = ∑ k' ∈ SJ, β k' * χ (k' : ZMod (2 ^ e)) := by
      symm
      calc ∑ k' ∈ SJ, β k' * χ (k' : ZMod (2 ^ e))
          = ∑ k' ∈ SJ, β' k' * χ (k' : ZMod (2 ^ e)) := sum_congr rfl fun k' hk' => by simp [β', hk']
        _ = ∑ k' ∈ Ioc B (2 * B), β' k' * χ (k' : ZMod (2 ^ e)) := sum_subset hSJ_sub fun k' _ hnot => by simp [β', hnot]
    rw [hA_eq, hB_eq]
  rw [hexpand]
  have hmaps : ∀ χ : DirichletCharacter ℂ (2 ^ e), χ.conductor.factorization 2 ∈ range (e + 1) := by
    intro χ
    have hdvd : χ.conductor ∣ 2 ^ e := χ.conductor_dvd_level
    obtain ⟨k, hke, hk_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
    rw [mem_range, hk_eq, Nat.Prime.factorization_pow Nat.prime_two]; simp; omega
  have hcond_eq : ∀ χ : DirichletCharacter ℂ (2 ^ e), χ.conductor = 2 ^ (χ.conductor.factorization 2) := by
    intro χ
    obtain ⟨k, _, hk_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 χ.conductor_dvd_level
    rw [hk_eq, Nat.Prime.factorization_pow Nat.prime_two]; simp
  rw [← sum_fiberwise_of_maps_to (fun χ _ => hmaps χ)]
  have hL2_α : ∑ m ∈ Ioc A (2 * A), ‖α' m‖ ^ 2 ≤ ∑ m ∈ Ioc A (2 * A), ‖α m‖ ^ 2 :=
    sum_le_sum fun m _ => by simp only [α']; split_ifs <;> simp [sq_nonneg]
  have hL2_β : ∑ k' ∈ Ioc B (2 * B), ‖β' k'‖ ^ 2 ≤ ∑ k' ∈ Ioc B (2 * B), ‖β k'‖ ^ 2 :=
    sum_le_sum fun k' _ => by simp only [β']; split_ifs <;> simp [sq_nonneg]
  have hshell : ∀ k ∈ range (e + 1),
      ‖∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (2 ^ e) => χ.conductor.factorization 2 = k),
          Fhat e F χ * (∑ m ∈ Ioc A (2 * A), α' m * χ (m : ZMod (2 ^ e))) *
            (∑ k' ∈ Ioc B (2 * B), β' k' * χ (k' : ZMod (2 ^ e)))‖ ≤
        ((if k ≤ K₀ then
          (if t < e then 0 else (2 : ℝ) ^ (((k + 3 : ℕ) : ℝ) / 2) * (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3))
        else
          2 * Real.sqrt 2 * (2 : ℝ) ^ (-((k / 2 : ℕ) : ℝ) / 2)) *
        Real.sqrt (((A : ℝ) + (2 : ℝ) ^ k) * ((B : ℝ) + (2 : ℝ) ^ k))) *
        Real.sqrt (∑ m ∈ Ioc A (2 * A), ‖α m‖ ^ 2) *
        Real.sqrt (∑ k' ∈ Ioc B (2 * B), ‖β k'‖ ^ 2) := by
    intro k hk
    have hke : k ≤ e := Nat.lt_succ_iff.1 (mem_range.1 hk)
    set Sk := univ.filter (fun χ : DirichletCharacter ℂ (2 ^ e) => χ.conductor.factorization 2 = k)
    set Mk : ℝ := if k ≤ K₀ then
      (if t < e then 0 else (2 : ℝ) ^ (((k + 3 : ℕ) : ℝ) / 2) * (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3))
      else 2 * Real.sqrt 2 * (2 : ℝ) ^ (-((k / 2 : ℕ) : ℝ) / 2)
    have hMk_nn : 0 ≤ Mk := by simp only [Mk]; split_ifs <;> positivity
    have hFhat_bd : ∀ χ ∈ Sk, ‖Fhat e F χ‖ ≤ Mk := by
      intro χ hχ
      have hfk : χ.conductor.factorization 2 = k := (mem_filter.1 hχ).2
      have hck : χ.conductor = 2 ^ k := by rw [hcond_eq χ, hfk]
      simp only [Mk]
      by_cases hkK : k ≤ K₀
      · rw [if_pos hkK]
        by_cases hlt : t < e
        · rw [if_pos hlt]
          have hdvd_t : χ.conductor ∣ 2 ^ t := by rw [hck]; exact Nat.pow_dvd_pow 2 (le_trans hkK hK0_t)
          rw [Fhat_zero_of_e_gt_t ht1 hlt (hc₁ hlt) χ hdvd_t, norm_zero]
        · rw [if_neg hlt]
          have het : e = t := by omega
          subst het
          exact Fhat_bound_small_k ht1 htL (le_trans hkK hK0_t) χ (by rw [hck])
      · rw [if_neg hkK]
        have hk3 : 3 ≤ k := by omega
        exact Fhat_bound_large_k ht1 hte hk3 hke (le_trans hke he2t) χ hck
    have hsub_dvd : Sk ⊆ univ.filter (fun χ : DirichletCharacter ℂ (2 ^ e) => χ.conductor ∣ 2 ^ k) := by
      intro χ hχ
      exact mem_filter.2 ⟨mem_univ _, by rw [hcond_eq χ, (mem_filter.1 hχ).2]⟩
    have hCS : ∑ χ ∈ Sk, ‖∑ m ∈ Ioc A (2 * A), α' m * χ (m : ZMod (2 ^ e))‖ *
          ‖∑ k' ∈ Ioc B (2 * B), β' k' * χ (k' : ZMod (2 ^ e))‖ ≤
        Real.sqrt (((A : ℝ) + (2 : ℝ) ^ k) * ((B : ℝ) + (2 : ℝ) ^ k)) *
        Real.sqrt (∑ m ∈ Ioc A (2 * A), ‖α m‖ ^ 2) *
        Real.sqrt (∑ k' ∈ Ioc B (2 * B), ‖β k'‖ ^ 2) := by
      have hcs_sq := sum_mul_sq_le_sq_mul_sq Sk
        (fun χ => ‖∑ m ∈ Ioc A (2 * A), α' m * χ (m : ZMod (2 ^ e))‖)
        (fun χ => ‖∑ k' ∈ Ioc B (2 * B), β' k' * χ (k' : ZMod (2 ^ e))‖)
      have hA_orth : ∑ χ ∈ Sk, ‖∑ m ∈ Ioc A (2 * A), α' m * χ (m : ZMod (2 ^ e))‖ ^ 2 ≤
          ((A : ℝ) + (2 : ℝ) ^ k) * ∑ m ∈ Ioc A (2 * A), ‖α m‖ ^ 2 := by
        calc _ ≤ ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (2 ^ e) => χ.conductor ∣ 2 ^ k),
                ‖∑ m ∈ Ioc A (2 * A), α' m * χ (m : ZMod (2 ^ e))‖ ^ 2 :=
              sum_le_sum_of_subset_of_nonneg hsub_dvd fun _ _ _ => sq_nonneg _
          _ ≤ ((A : ℝ) + (2 : ℝ) ^ k) * ∑ m ∈ Ioc A (2 * A), ‖α' m‖ ^ 2 := char_orth_sq_bound he1 hke α'
          _ ≤ ((A : ℝ) + (2 : ℝ) ^ k) * ∑ m ∈ Ioc A (2 * A), ‖α m‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hL2_α (by positivity)
      have hB_orth : ∑ χ ∈ Sk, ‖∑ k' ∈ Ioc B (2 * B), β' k' * χ (k' : ZMod (2 ^ e))‖ ^ 2 ≤
          ((B : ℝ) + (2 : ℝ) ^ k) * ∑ k' ∈ Ioc B (2 * B), ‖β k'‖ ^ 2 := by
        calc _ ≤ ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (2 ^ e) => χ.conductor ∣ 2 ^ k),
                ‖∑ k' ∈ Ioc B (2 * B), β' k' * χ (k' : ZMod (2 ^ e))‖ ^ 2 :=
              sum_le_sum_of_subset_of_nonneg hsub_dvd fun _ _ _ => sq_nonneg _
          _ ≤ ((B : ℝ) + (2 : ℝ) ^ k) * ∑ k' ∈ Ioc B (2 * B), ‖β' k'‖ ^ 2 := char_orth_sq_bound he1 hke β'
          _ ≤ ((B : ℝ) + (2 : ℝ) ^ k) * ∑ k' ∈ Ioc B (2 * B), ‖β k'‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hL2_β (by positivity)
      have hsq : (∑ χ ∈ Sk, ‖∑ m ∈ Ioc A (2 * A), α' m * χ (m : ZMod (2 ^ e))‖ *
            ‖∑ k' ∈ Ioc B (2 * B), β' k' * χ (k' : ZMod (2 ^ e))‖) ^ 2 ≤
          (Real.sqrt (((A : ℝ) + (2 : ℝ) ^ k) * ((B : ℝ) + (2 : ℝ) ^ k)) *
            Real.sqrt (∑ m ∈ Ioc A (2 * A), ‖α m‖ ^ 2) *
            Real.sqrt (∑ k' ∈ Ioc B (2 * B), ‖β k'‖ ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
            Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
            Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
        calc _ ≤ (((A : ℝ) + (2 : ℝ) ^ k) * ∑ m ∈ Ioc A (2 * A), ‖α m‖ ^ 2) *
                (((B : ℝ) + (2 : ℝ) ^ k) * ∑ k' ∈ Ioc B (2 * B), ‖β k'‖ ^ 2) :=
              hcs_sq.trans (mul_le_mul hA_orth hB_orth (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
          _ = _ := by ring
      nlinarith [sum_nonneg (s := Sk) (f := fun χ => ‖∑ m ∈ Ioc A (2 * A), α' m * χ (m : ZMod (2 ^ e))‖ *
                   ‖∑ k' ∈ Ioc B (2 * B), β' k' * χ (k' : ZMod (2 ^ e))‖) fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _),
                 show (0 : ℝ) ≤ Real.sqrt (((A : ℝ) + (2 : ℝ) ^ k) * ((B : ℝ) + (2 : ℝ) ^ k)) *
                   Real.sqrt (∑ m ∈ Ioc A (2 * A), ‖α m‖ ^ 2) *
                   Real.sqrt (∑ k' ∈ Ioc B (2 * B), ‖β k'‖ ^ 2) by positivity]
    calc ‖∑ χ ∈ Sk, Fhat e F χ * (∑ m ∈ Ioc A (2 * A), α' m * χ (m : ZMod (2 ^ e))) *
            (∑ k' ∈ Ioc B (2 * B), β' k' * χ (k' : ZMod (2 ^ e)))‖
        ≤ ∑ χ ∈ Sk, ‖Fhat e F χ‖ *
            (‖∑ m ∈ Ioc A (2 * A), α' m * χ (m : ZMod (2 ^ e))‖ *
             ‖∑ k' ∈ Ioc B (2 * B), β' k' * χ (k' : ZMod (2 ^ e))‖) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
          rw [norm_mul, norm_mul, mul_assoc]
      _ ≤ ∑ χ ∈ Sk, Mk * (‖∑ m ∈ Ioc A (2 * A), α' m * χ (m : ZMod (2 ^ e))‖ *
            ‖∑ k' ∈ Ioc B (2 * B), β' k' * χ (k' : ZMod (2 ^ e))‖) :=
          sum_le_sum fun χ hχ => mul_le_mul_of_nonneg_right (hFhat_bd χ hχ) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = Mk * ∑ χ ∈ Sk, ‖∑ m ∈ Ioc A (2 * A), α' m * χ (m : ZMod (2 ^ e))‖ *
            ‖∑ k' ∈ Ioc B (2 * B), β' k' * χ (k' : ZMod (2 ^ e))‖ := (mul_sum _ _ _).symm
      _ ≤ Mk * (Real.sqrt (((A : ℝ) + (2 : ℝ) ^ k) * ((B : ℝ) + (2 : ℝ) ^ k)) *
            Real.sqrt (∑ m ∈ Ioc A (2 * A), ‖α m‖ ^ 2) *
            Real.sqrt (∑ k' ∈ Ioc B (2 * B), ‖β k'‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hCS hMk_nn
      _ = _ := by ring
  calc ‖∑ k ∈ range (e + 1), _‖
      ≤ ∑ k ∈ range (e + 1), ‖∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (2 ^ e) => χ.conductor.factorization 2 = k), _‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ range (e + 1), _ := sum_le_sum hshell
    _ = _ := by simp_rw [← sum_mul]

theorem typeII_hyperbola_bound {n L t e K₀ A B u D r_odd : ℕ} {c₁ c₂ : ℤ}
    (ht1 : 1 ≤ t) (htL : t ≤ L) (hte : t ≤ e) (he2t : e ≤ 2 * t)
    (hK0_3 : 3 ≤ K₀) (hK0_t : K₀ ≤ t) (hc₁ : t < e → Odd c₁)
    (hD1 : 1 ≤ D) (hr1 : 1 ≤ r_odd)
    (α β : ℕ → ℂ) {Bmax : ℝ} (hBmax_nn : 0 ≤ Bmax) (hβ_le : ∀ k' ∈ Ioc B (2 * B), ‖β k'‖ ≤ Bmax) :
    ‖∑ m ∈ (Ioc A (2 * A)).filter Odd,
      ∑ k' ∈ ((Ioc B (2 * B)).filter Odd).filter (fun k' => m * k' ≤ u),
        α m * β k' * (((Hbot n t (m * k') : ℤ) : ℂ) * eC ((c₁ : ℝ) * ((m * k' : ℕ) : ℝ) / 2 ^ e)) *
          eC ((c₂ : ℝ) * ((m * k' : ℕ) : ℝ) / r_odd)‖ ≤
      (D : ℝ) * (r_odd : ℝ) ^ 2 *
        (∑ k ∈ range (e + 1),
          (if k ≤ K₀ then
            (if t < e then 0 else (2 : ℝ) ^ (((k + 3 : ℕ) : ℝ) / 2) * (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3))
          else
            2 * Real.sqrt 2 * (2 : ℝ) ^ (-((k / 2 : ℕ) : ℝ) / 2)) *
          Real.sqrt (((A : ℝ) + (2 : ℝ) ^ k) * ((B : ℝ) + (2 : ℝ) ^ k))) *
        Real.sqrt (∑ m ∈ Ioc A (2 * A), ‖α m‖ ^ 2) *
        Real.sqrt (∑ k' ∈ Ioc B (2 * B), ‖β k'‖ ^ 2) +
      ((B : ℝ) / (D : ℝ) + 1) * Bmax * ∑ m ∈ Ioc A (2 * A), ‖α m‖ := by
  set F : ℕ → ℂ := fun w => ((Hbot n t w : ℤ) : ℂ) * eC ((c₁ : ℝ) * w / 2 ^ e)
  set term : ℕ → ℕ → ℂ := fun m k' => α m * β k' * F (m * k') * eC ((c₂ : ℝ) * ((m * k' : ℕ) : ℝ) / r_odd)
  set h := B / D + 1
  have hh_pos : 1 ≤ h := Nat.succ_le_succ (Nat.zero_le _)
  have hDh_ge : B ≤ D * h := by
    have h1 := Nat.div_add_mod B D
    have h2 : B % D < D := Nat.mod_lt B (by omega)
    have h3 : D * h = D * (B / D) + D := by simp only [h, mul_add, mul_one]
    nlinarith
  set J : ℕ → Finset ℕ := fun j => Ioc (B + j * h) (min (2 * B) (B + (j + 1) * h))
  set kmin : ℕ → ℕ := fun j => B + j * h + 1
  set kmax : ℕ → ℕ := fun j => B + (j + 1) * h
  set Irect : ℕ → Finset ℕ := fun j => Ioc A (min (2 * A) (u / kmax j))
  set Istrip : ℕ → Finset ℕ := fun j => (Ioc A (2 * A)).filter (fun m => u / kmax j < m ∧ m ≤ u / kmin j)
  have hswap : ∑ m ∈ (Ioc A (2 * A)).filter Odd,
        ∑ k' ∈ ((Ioc B (2 * B)).filter Odd).filter (fun k' => m * k' ≤ u), term m k' =
      ∑ k' ∈ (Ioc B (2 * B)).filter Odd,
        ∑ m ∈ ((Ioc A (2 * A)).filter Odd).filter (fun m => m * k' ≤ u), term m k' := by
    have hL : ∀ m, ∑ k' ∈ ((Ioc B (2 * B)).filter Odd).filter (fun k' => m * k' ≤ u), term m k' =
        ∑ k' ∈ (Ioc B (2 * B)).filter Odd, if m * k' ≤ u then term m k' else 0 := fun m => sum_filter _ _
    have hR : ∀ k', ∑ m ∈ ((Ioc A (2 * A)).filter Odd).filter (fun m => m * k' ≤ u), term m k' =
        ∑ m ∈ (Ioc A (2 * A)).filter Odd, if m * k' ≤ u then term m k' else 0 := fun k' => sum_filter _ _
    simp_rw [hL, hR]; rw [sum_comm]
  rw [hswap]
  have hJ_part : ∀ f : ℕ → ℂ, ∑ k' ∈ (Ioc B (2 * B)).filter Odd, f k' =
      ∑ j ∈ range D, ∑ k' ∈ (J j).filter Odd, f k' := by
    intro f
    have hdisj : Set.PairwiseDisjoint (↑(range D) : Set ℕ) (fun j => (J j).filter Odd) := by
      intro j₁ _ j₂ _ hne
      rw [Function.onFun, disjoint_left]
      intro k' hk1 hk2
      simp only [J, mem_filter, mem_Ioc] at hk1 hk2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (j₁ + 1) * h ≤ j₂ * h := Nat.mul_le_mul_right h hlt
        omega
      · have : (j₂ + 1) * h ≤ j₁ * h := Nat.mul_le_mul_right h hgt
        omega
    have hunion : (range D).biUnion (fun j => (J j).filter Odd) = (Ioc B (2 * B)).filter Odd := by
      ext k'
      simp only [mem_biUnion, mem_range, mem_filter, mem_Ioc, J]
      constructor
      · rintro ⟨j, _, ⟨⟨h1, h2⟩, hodd⟩⟩
        exact ⟨⟨by omega, by omega⟩, hodd⟩
      · rintro ⟨⟨h1, h2⟩, hodd⟩
        set j := (k' - (B + 1)) / h
        have hj_lt : j < D := by
          rw [Nat.div_lt_iff_lt_mul (by omega : 0 < h)]
          have hsub : k' - (B + 1) < B := by omega
          exact lt_of_lt_of_le hsub hDh_ge
        refine ⟨j, hj_lt, ⟨⟨?_, ?_⟩, hodd⟩⟩
        · have hle := Nat.div_mul_le_self (k' - (B + 1)) h
          have : j * h ≤ k' - (B + 1) := hle
          omega
        · refine le_min h2 ?_
          have hdiv := Nat.div_add_mod (k' - (B + 1)) h
          have hmod := Nat.mod_lt (k' - (B + 1)) (by omega : 0 < h)
          have hmul : (j + 1) * h = h * j + h := by ring
          have hle_sub : k' - (B + 1) < h * j + h := by
            have : h * j + (k' - (B + 1)) % h = k' - (B + 1) := hdiv
            omega
          omega
    rw [← hunion, sum_biUnion hdisj]
  rw [hJ_part]
  have hsplit_j : ∀ j ∈ range D,
      ∑ k' ∈ (J j).filter Odd, ∑ m ∈ ((Ioc A (2 * A)).filter Odd).filter (fun m => m * k' ≤ u), term m k' =
      (∑ m ∈ (Irect j).filter Odd, ∑ k' ∈ (J j).filter Odd, term m k') +
      (∑ k' ∈ (J j).filter Odd, ∑ m ∈ ((Istrip j).filter Odd).filter (fun m => m * k' ≤ u), term m k') := by
    intro j _
    rw [sum_comm (s := (Irect j).filter Odd), ← sum_add_distrib]
    apply sum_congr rfl; intro k' hk'
    have hk_bounds : kmin j ≤ k' ∧ k' ≤ kmax j := by
      have := (mem_Ioc.1 (mem_filter.1 hk').1)
      simp only [J, kmin, kmax] at this ⊢; omega
    have hdisj : Disjoint ((Irect j).filter Odd) (((Istrip j).filter Odd).filter (fun m => m * k' ≤ u)) := by
      rw [disjoint_left]; intro m hm1 hm2
      simp only [Irect, Istrip, mem_filter, mem_Ioc] at hm1 hm2; omega
    have hunion : ((Ioc A (2 * A)).filter Odd).filter (fun m => m * k' ≤ u) =
        (Irect j).filter Odd ∪ ((Istrip j).filter Odd).filter (fun m => m * k' ≤ u) := by
      ext m; simp only [Irect, Istrip, mem_union, mem_filter, mem_Ioc]
      constructor
      · rintro ⟨⟨⟨hA1, hA2⟩, hodd⟩, hmk⟩
        by_cases hle : m ≤ u / kmax j
        · exact Or.inl ⟨⟨hA1, le_min hA2 hle⟩, hodd⟩
        · refine Or.inr ⟨⟨⟨⟨hA1, hA2⟩, by omega, ?_⟩, hodd⟩, hmk⟩
          rw [Nat.le_div_iff_mul_le (by simp only [kmin]; omega)]
          exact (Nat.mul_le_mul_left m hk_bounds.1).trans hmk
      · rintro (⟨⟨hA1, hA2⟩, hodd⟩ | ⟨⟨⟨⟨hA1, hA2⟩, _, _⟩, hodd⟩, hmk⟩)
        · refine ⟨⟨⟨hA1, le_trans hA2 (min_le_left _ _)⟩, hodd⟩, ?_⟩
          have hm_le : m ≤ u / kmax j := le_trans hA2 (min_le_right _ _)
          have hkmax_pos : 0 < kmax j := by simp only [kmax]; positivity
          have h1 : m * kmax j ≤ u := (Nat.le_div_iff_mul_le hkmax_pos).1 hm_le
          exact (Nat.mul_le_mul_left m hk_bounds.2).trans h1
        · exact ⟨⟨⟨hA1, hA2⟩, hodd⟩, hmk⟩
    rw [hunion, sum_union hdisj]
  rw [sum_congr rfl hsplit_j, sum_add_distrib]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · set RB := (∑ k ∈ range (e + 1),
        (if k ≤ K₀ then
          (if t < e then 0 else (2 : ℝ) ^ (((k + 3 : ℕ) : ℝ) / 2) * (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3))
        else
          2 * Real.sqrt 2 * (2 : ℝ) ^ (-((k / 2 : ℕ) : ℝ) / 2)) *
        Real.sqrt (((A : ℝ) + (2 : ℝ) ^ k) * ((B : ℝ) + (2 : ℝ) ^ k))) *
      Real.sqrt (∑ m ∈ Ioc A (2 * A), ‖α m‖ ^ 2) *
      Real.sqrt (∑ k' ∈ Ioc B (2 * B), ‖β k'‖ ^ 2)
    have hrect_j : ∀ j ∈ range D,
        ‖∑ m ∈ (Irect j).filter Odd, ∑ k' ∈ (J j).filter Odd, term m k'‖ ≤ (r_odd : ℝ) ^ 2 * RB := by
      intro j _
      have hI_sub : Irect j ⊆ Ioc A (2 * A) := fun m hm => by
        simp only [Irect, mem_Ioc] at hm ⊢; exact ⟨hm.1, le_trans hm.2 (min_le_left _ _)⟩
      have hJ_sub : J j ⊆ Ioc B (2 * B) := fun k' hk' => by
        simp only [J, mem_Ioc] at hk' ⊢; exact ⟨by omega, le_trans hk'.2 (min_le_left _ _)⟩
      have hsplit_r : ∑ m ∈ (Irect j).filter Odd, ∑ k' ∈ (J j).filter Odd, term m k' =
          ∑ a₁ ∈ range r_odd, ∑ a₂ ∈ range r_odd,
            eC ((c₂ : ℝ) * ((a₁ * a₂ : ℕ) : ℝ) / r_odd) *
              ∑ m ∈ (Irect j).filter (fun m => Odd m ∧ m % r_odd = a₁),
                ∑ k' ∈ (J j).filter (fun k' => Odd k' ∧ k' % r_odd = a₂),
                  α m * β k' * F (m * k') := by
        rw [← sum_fiberwise_of_maps_to (g := fun m => m % r_odd) (t := range r_odd)
            (fun m _ => mem_range.2 (Nat.mod_lt m (by omega)))]
        apply sum_congr rfl; intro a₁ _
        have hinner : ∀ m ∈ ((Irect j).filter Odd).filter (fun m => m % r_odd = a₁),
            ∑ k' ∈ (J j).filter Odd, term m k' =
            ∑ a₂ ∈ range r_odd,
              eC ((c₂ : ℝ) * ((a₁ * a₂ : ℕ) : ℝ) / r_odd) *
                ∑ k' ∈ (J j).filter (fun k' => Odd k' ∧ k' % r_odd = a₂), α m * β k' * F (m * k') := by
          intro m hm
          have hm_mod : m % r_odd = a₁ := (mem_filter.1 hm).2
          rw [← sum_fiberwise_of_maps_to (g := fun k' => k' % r_odd) (t := range r_odd)
              (fun k' _ => mem_range.2 (Nat.mod_lt k' (by omega)))]
          apply sum_congr rfl; intro a₂ _
          have hfil : ((J j).filter Odd).filter (fun k' => k' % r_odd = a₂) =
              (J j).filter (fun k' => Odd k' ∧ k' % r_odd = a₂) := by
            ext k'; simp [and_assoc]
          rw [hfil, mul_sum]
          apply sum_congr rfl; intro k' hk'
          have hk_mod : k' % r_odd = a₂ := (mem_filter.1 hk').2.2
          have heC_eq : eC ((c₂ : ℝ) * ((m * k' : ℕ) : ℝ) / r_odd) = eC ((c₂ : ℝ) * ((a₁ * a₂ : ℕ) : ℝ) / r_odd) := by
            have hmod_mk : (m * k') % r_odd = (a₁ * a₂) % r_odd := by
              rw [Nat.mul_mod, hm_mod, hk_mod]
            have hdiv1 : ((m * k' : ℕ) : ℝ) = (((m * k') % r_odd : ℕ) : ℝ) + (r_odd : ℝ) * (((m * k') / r_odd : ℕ) : ℝ) := by
              exact_mod_cast (Nat.mod_add_div (m * k') r_odd).symm
            have hdiv2 : ((a₁ * a₂ : ℕ) : ℝ) = (((a₁ * a₂) % r_odd : ℕ) : ℝ) + (r_odd : ℝ) * (((a₁ * a₂) / r_odd : ℕ) : ℝ) := by
              exact_mod_cast (Nat.mod_add_div (a₁ * a₂) r_odd).symm
            have harg : (c₂ : ℝ) * ((m * k' : ℕ) : ℝ) / r_odd =
                (c₂ : ℝ) * ((a₁ * a₂ : ℕ) : ℝ) / r_odd +
                  ((c₂ * (((m * k') / r_odd : ℕ) : ℤ) - c₂ * (((a₁ * a₂) / r_odd : ℕ) : ℤ) : ℤ) : ℝ) := by
              have hrne : (r_odd : ℝ) ≠ 0 := by positivity
              rw [hdiv1, hdiv2, hmod_mk, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
              field_simp; ring
            rw [harg, eC_add, ClassicalIneq.eC_intCast, mul_one]
          simp only [term, heC_eq]; ring
        rw [sum_congr rfl hinner, sum_comm]
        apply sum_congr rfl; intro a₂ _
        rw [← mul_sum]
        congr 1; apply sum_congr _ (fun _ _ => rfl)
        ext m; simp [and_assoc]
      rw [hsplit_r]
      calc ‖∑ a₁ ∈ range r_odd, ∑ a₂ ∈ range r_odd, _‖
          ≤ ∑ a₁ ∈ range r_odd, ∑ a₂ ∈ range r_odd, RB := by
            refine (norm_sum_le _ _).trans (sum_le_sum fun a₁ _ => ?_)
            refine (norm_sum_le _ _).trans (sum_le_sum fun a₂ _ => ?_)
            rw [norm_mul, norm_eC, one_mul]
            exact typeII_rect_bound ht1 htL hte he2t hK0_3 hK0_t hc₁ (Irect j) (J j) hI_sub hJ_sub α β
        _ = (r_odd : ℝ) ^ 2 * RB := by simp [sq, mul_assoc]
    calc ‖∑ j ∈ range D, ∑ m ∈ (Irect j).filter Odd, ∑ k' ∈ (J j).filter Odd, term m k'‖
        ≤ ∑ j ∈ range D, ‖∑ m ∈ (Irect j).filter Odd, ∑ k' ∈ (J j).filter Odd, term m k'‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ range D, ((r_odd : ℝ) ^ 2 * RB) := sum_le_sum hrect_j
      _ = (D : ℝ) * (r_odd : ℝ) ^ 2 * RB := by rw [sum_const, card_range, nsmul_eq_mul, mul_assoc]
      _ = _ := by simp only [RB]; ring
  · have hstrip_disj : Set.PairwiseDisjoint (↑(range D) : Set ℕ) Istrip := by
      intro j₁ _ j₂ _ hne
      rw [Function.onFun, disjoint_left]
      intro m hm1 hm2
      simp only [Istrip, mem_filter] at hm1 hm2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hk_le : kmax j₁ ≤ kmin j₂ := by
          simp only [kmax, kmin]
          have : (j₁ + 1) * h ≤ j₂ * h := Nat.mul_le_mul_right h hlt
          omega
        have hdiv : u / kmin j₂ ≤ u / kmax j₁ := Nat.div_le_div_left hk_le (by simp only [kmax]; positivity)
        omega
      · have hk_le : kmax j₂ ≤ kmin j₁ := by
          simp only [kmax, kmin]
          have : (j₂ + 1) * h ≤ j₁ * h := Nat.mul_le_mul_right h hgt
          omega
        have hdiv : u / kmin j₁ ≤ u / kmax j₂ := Nat.div_le_div_left hk_le (by simp only [kmax]; positivity)
        omega
    have hstrip_sub : (range D).biUnion Istrip ⊆ Ioc A (2 * A) := by
      intro m hm; obtain ⟨j, _, hmj⟩ := mem_biUnion.1 hm; exact (mem_filter.1 hmj).1
    have hJ_card : ∀ j ∈ range D, ((J j).card : ℝ) ≤ (B : ℝ) / (D : ℝ) + 1 := by
      intro j _
      have hcard : (J j).card ≤ h := by
        simp only [J, Nat.card_Ioc]
        have : min (2 * B) (B + (j + 1) * h) ≤ B + (j + 1) * h := min_le_right _ _
        have : B + (j + 1) * h - (B + j * h) = h := by rw [add_mul, one_mul]; omega
        omega
      have h1 : ((J j).card : ℝ) ≤ ((B / D : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
      have h2 : ((B / D : ℕ) : ℝ) ≤ (B : ℝ) / (D : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast (show 0 < D by omega))]
        exact_mod_cast Nat.div_mul_le_self B D
      linarith
    have hterm_le : ∀ m k', k' ∈ Ioc B (2 * B) → ‖term m k'‖ ≤ Bmax * ‖α m‖ := by
      intro m k' hk'
      simp only [term, F, norm_mul, D8RowResidual2.norm_Hbot, norm_eC, mul_one]
      calc ‖α m‖ * ‖β k'‖ ≤ ‖α m‖ * Bmax := mul_le_mul_of_nonneg_left (hβ_le k' hk') (norm_nonneg _)
        _ = Bmax * ‖α m‖ := mul_comm _ _
    calc ‖∑ j ∈ range D, ∑ k' ∈ (J j).filter Odd,
            ∑ m ∈ ((Istrip j).filter Odd).filter (fun m => m * k' ≤ u), term m k'‖
        ≤ ∑ j ∈ range D, ∑ k' ∈ (J j).filter Odd,
            ∑ m ∈ ((Istrip j).filter Odd).filter (fun m => m * k' ≤ u), ‖term m k'‖ := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
          refine (norm_sum_le _ _).trans (sum_le_sum fun k' _ => norm_sum_le _ _)
      _ ≤ ∑ j ∈ range D, ∑ _k' ∈ J j, ∑ m ∈ Istrip j, (Bmax * ‖α m‖) := by
          apply sum_le_sum; intro j _
          calc ∑ k' ∈ (J j).filter Odd, ∑ m ∈ ((Istrip j).filter Odd).filter (fun m => m * k' ≤ u), ‖term m k'‖
              ≤ ∑ k' ∈ (J j).filter Odd, ∑ m ∈ Istrip j, (Bmax * ‖α m‖) := by
                apply sum_le_sum; intro k' hk'
                have hkB : k' ∈ Ioc B (2 * B) := by
                  have hmem := mem_Ioc.1 (mem_filter.1 hk').1
                  exact mem_Ioc.2 ⟨by omega, le_trans hmem.2 (min_le_left _ _)⟩
                calc _ ≤ ∑ m ∈ ((Istrip j).filter Odd).filter (fun m => m * k' ≤ u), (Bmax * ‖α m‖) :=
                      sum_le_sum fun m _ => hterm_le m k' hkB
                  _ ≤ ∑ m ∈ Istrip j, (Bmax * ‖α m‖) :=
                      sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (filter_subset _ _))
                        fun _ _ _ => mul_nonneg hBmax_nn (norm_nonneg _)
            _ ≤ ∑ _k' ∈ J j, ∑ m ∈ Istrip j, (Bmax * ‖α m‖) :=
                sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                  fun _ _ _ => sum_nonneg fun _ _ => mul_nonneg hBmax_nn (norm_nonneg _)
      _ = ∑ j ∈ range D, ((J j).card : ℝ) * (Bmax * ∑ m ∈ Istrip j, ‖α m‖) := by
          apply sum_congr rfl; intro j _; rw [sum_const, nsmul_eq_mul, ← mul_sum]
      _ ≤ ∑ j ∈ range D, (((B : ℝ) / (D : ℝ) + 1) * (Bmax * ∑ m ∈ Istrip j, ‖α m‖)) := by
          apply sum_le_sum; intro j hj
          exact mul_le_mul_of_nonneg_right (hJ_card j hj) (mul_nonneg hBmax_nn (sum_nonneg fun _ _ => norm_nonneg _))
      _ = ((B : ℝ) / (D : ℝ) + 1) * Bmax * ∑ j ∈ range D, ∑ m ∈ Istrip j, ‖α m‖ := by
          simp_rw [← mul_assoc]; rw [← mul_sum]
      _ = ((B : ℝ) / (D : ℝ) + 1) * Bmax * ∑ m ∈ (range D).biUnion Istrip, ‖α m‖ := by
          rw [sum_biUnion hstrip_disj]
      _ ≤ ((B : ℝ) / (D : ℝ) + 1) * Bmax * ∑ m ∈ Ioc A (2 * A), ‖α m‖ :=
          mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hstrip_sub fun _ _ _ => norm_nonneg _) (by positivity)


/-! ## Part 5: Elementary Vaughan, divisor-moment, and asymptotic helpers -/

private lemma vonMangoldt_le_L {L m : ℕ} (hm : m ≤ 2 ^ L) : Λ m ≤ (L : ℝ) := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  · calc Λ m ≤ Real.log (m : ℝ) := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log ((2 ^ L : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hm0) (by exact_mod_cast hm)
      _ = (L : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      _ ≤ (L : ℝ) * 1 := mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_lt_d9 |>.trans (by norm_num)) (Nat.cast_nonneg L)
      _ = (L : ℝ) := mul_one _

private lemma sum_Icc_vonMangoldt_le {L U : ℕ} (hU : U ≤ 2 ^ L) :
    ∑ m ∈ Icc 1 U, Λ m ≤ (U : ℝ) * (L : ℝ) := by
  calc ∑ m ∈ Icc 1 U, Λ m ≤ ∑ _m ∈ Icc 1 U, (L : ℝ) :=
        sum_le_sum fun m hm => vonMangoldt_le_L ((mem_Icc.1 hm).2.trans hU)
    _ = (U : ℝ) * (L : ℝ) := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp

private lemma sum_tau_sq_Ioc_le {L μ : ℕ} (hL : 200 ≤ L) (hμ1 : 1 ≤ μ) (hμL : μ ≤ L) :
    ∑ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), ((tauk 2 a : ℝ)) ^ 2 ≤
      ((2 ^ (μ - 1) : ℕ) : ℝ) * (L : ℝ) ^ 3 := by
  set A := 2 ^ (μ - 1)
  have h2A_eq : 2 * A = 2 ^ μ := by
    simp only [A]; rw [← pow_succ', show μ - 1 + 1 = μ by omega]
  have h2A_ge1 : (1 : ℝ) ≤ ((2 * A : ℕ) : ℝ) := by
    have : 1 ≤ 2 * A := by rw [h2A_eq]; exact Nat.one_le_pow _ _ (by norm_num)
    exact_mod_cast this
  have hsub : Ioc A (2 * A) ⊆ Ioc 0 ⌊((2 * A : ℕ) : ℝ)⌋₊ := by
    rw [Nat.floor_natCast]; intro a ha; simp only [mem_Ioc] at ha ⊢; omega
  have hlog : Real.log ((2 * A : ℕ) : ℝ) + 3 ≤ (L : ℝ) := by
    have h1 : Real.log ((2 * A : ℕ) : ℝ) ≤ (L : ℝ) * Real.log 2 := by
      rw [h2A_eq]
      calc Real.log ((2 ^ μ : ℕ) : ℝ) = (μ : ℝ) * Real.log 2 := by
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        _ ≤ (L : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hμL) (Real.log_pos (by norm_num)).le
    have hlog2 : Real.log 2 ≤ 0.7 := le_of_lt Real.log_two_lt_d9 |>.trans (by norm_num)
    have hL200 : (200 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    nlinarith
  have hcube : (Real.log ((2 * A : ℕ) : ℝ) + 3) ^ 3 ≤ (L : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hlog 3
  have hA2 : (1 / 6 : ℝ) * ((2 * A : ℕ) : ℝ) ≤ (A : ℝ) := by
    have : ((2 * A : ℕ) : ℝ) = 2 * (A : ℝ) := by push_cast; ring
    rw [this]; linarith
  calc ∑ a ∈ Ioc A (2 * A), ((tauk 2 a : ℝ)) ^ 2
      ≤ ∑ a ∈ Ioc 0 ⌊((2 * A : ℕ) : ℝ)⌋₊, ((tauk 2 a : ℝ)) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    _ ≤ (1 / 6 : ℝ) * ((2 * A : ℕ) : ℝ) * (Real.log ((2 * A : ℕ) : ℝ) + 3) ^ 3 :=
        sum_tau_sq_le h2A_ge1
    _ ≤ (A : ℝ) * (L : ℝ) ^ 3 := mul_le_mul hA2 hcube (by positivity) (by positivity)

private lemma sum_vonMangoldt_sq_Ioc_le {L μ : ℕ} (hμ1 : 1 ≤ μ) (hμL : μ ≤ L) (hL200 : 200 ≤ L) :
    ∑ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), (Λ a : ℝ) ^ 2 ≤
      2 * ((2 ^ (μ - 1) : ℕ) : ℝ) * (L : ℝ) := by
  set A := 2 ^ (μ - 1)
  have h2A_eq : 2 * A = 2 ^ μ := by
    simp only [A]; rw [← pow_succ', show μ - 1 + 1 = μ by omega]
  by_cases hμ18 : 18 ≤ μ
  · have hsub : Ioc A (2 * A) ⊆ Icc 1 (2 ^ μ) := by
      intro a ha; simp only [mem_Ioc, mem_Icc] at ha ⊢; omega
    calc ∑ a ∈ Ioc A (2 * A), (Λ a : ℝ) ^ 2
        ≤ ∑ a ∈ Icc 1 (2 ^ μ), (Λ a : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ ≤ (2 : ℝ) ^ μ * (μ : ℝ) := DigitSums.sum_vonMangoldt_sq_le hμ18
      _ ≤ (2 : ℝ) ^ μ * (L : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hμL) (by positivity)
      _ = 2 * (A : ℝ) * (L : ℝ) := by
          have : (2 : ℝ) ^ μ = 2 * (A : ℝ) := by
            simp only [A]; push_cast; rw [← pow_succ', show μ - 1 + 1 = μ by omega]
          rw [this]
  · push Not at hμ18
    calc ∑ a ∈ Ioc A (2 * A), (Λ a : ℝ) ^ 2
        ≤ ∑ _a ∈ Ioc A (2 * A), (Real.log ((2 ^ 18 : ℕ) : ℝ)) ^ 2 := by
          apply sum_le_sum; intro a ha
          have ha0 : 0 < a := by have := (mem_Ioc.1 ha).1; omega
          have ha_le : a ≤ 2 ^ 18 := by
            have h1 : a ≤ 2 ^ μ := by have := (mem_Ioc.1 ha).2; omega
            exact h1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
          have h1 : Λ a ≤ Real.log ((2 ^ 18 : ℕ) : ℝ) :=
            ArithmeticFunction.vonMangoldt_le_log.trans
              (Real.log_le_log (by exact_mod_cast ha0) (by exact_mod_cast ha_le))
          exact pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg h1 2
      _ = (A : ℝ) * (Real.log ((2 ^ 18 : ℕ) : ℝ)) ^ 2 := by
          rw [sum_const, Nat.card_Ioc, show 2 * A - A = A by omega, nsmul_eq_mul]
      _ ≤ 2 * (A : ℝ) * (L : ℝ) := by
          have hlog18 : Real.log ((2 ^ 18 : ℕ) : ℝ) ≤ 13 := by
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
            have := Real.log_two_lt_d9; push_cast; linarith
          have hsq : (Real.log ((2 ^ 18 : ℕ) : ℝ)) ^ 2 ≤ 169 := by
            have hnn : 0 ≤ Real.log ((2 ^ 18 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
            nlinarith
          have hL200' : (200 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL200
          nlinarith [show (0 : ℝ) ≤ (A : ℝ) by positivity]

private lemma sum_Ioc_dyadic (k₁ k₂ : ℕ) (hk : k₁ ≤ k₂) {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ n ∈ Ioc (2 ^ k₁) (2 ^ k₂), f n =
      ∑ μ ∈ Icc (k₁ + 1) k₂, ∑ n ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), f n := by
  induction k₂, hk using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hsplit : Ioc (2 ^ k₁) (2 ^ (k + 1)) = Ioc (2 ^ k₁) (2 ^ k) ∪ Ioc (2 ^ k) (2 ^ (k + 1)) :=
      (Ioc_union_Ioc_eq_Ioc (Nat.pow_le_pow_right (by norm_num) hk)
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))).symm
    have hdisj : Disjoint (Ioc (2 ^ k₁) (2 ^ k)) (Ioc (2 ^ k) (2 ^ (k + 1))) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [mem_Ioc] at hx1 hx2; omega
    rw [hsplit, sum_union hdisj, ih]
    have hIcc : Icc (k₁ + 1) (k + 1) = insert (k + 1) (Icc (k₁ + 1) k) := by
      ext m; simp only [mem_Icc, mem_insert]; omega
    have hnot : k + 1 ∉ Icc (k₁ + 1) k := by simp
    rw [hIcc, sum_insert hnot, add_comm]
    congr 1
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    simp [this]


private lemma abs_moebius_le_one (a : ℕ) : |(ArithmeticFunction.moebius a : ℝ)| ≤ 1 := by
  have h : (ArithmeticFunction.moebius a : ℤ) = 0 ∨ (ArithmeticFunction.moebius a : ℤ) = 1 ∨
      (ArithmeticFunction.moebius a : ℤ) = -1 := by
    by_cases hsq : Squarefree a
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      rcases Nat.even_or_odd (ArithmeticFunction.cardFactors a) with he | ho
      · right; left; exact (he.neg_one_pow : (-1 : ℤ) ^ ArithmeticFunction.cardFactors a = 1)
      · right; right; exact (ho.neg_one_pow : (-1 : ℤ) ^ ArithmeticFunction.cardFactors a = -1)
    · left; exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
  rcases h with h | h | h <;> rw [h] <;> norm_num

private lemma abs_cGF_le_L {L U a : ℕ} (ha : a ≤ 2 ^ L) :
    let F : ArithmeticFunction ℝ := ⟨fun n => if n ≤ U then Λ n else 0, by simp⟩
    let G : ArithmeticFunction ℝ := ⟨fun n => if n ≤ U then (ArithmeticFunction.moebius n : ℝ) else 0, by simp⟩
    |(G * F) a| ≤ (L : ℝ) := by
  intro F G
  rw [ArithmeticFunction.mul_apply]
  have h1 : |∑ x ∈ a.divisorsAntidiagonal,
      (if x.1 ≤ U then (ArithmeticFunction.moebius x.1 : ℝ) else 0) *
      (if x.2 ≤ U then Λ x.2 else 0)| ≤
      ∑ x ∈ a.divisorsAntidiagonal, Λ x.2 := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [abs_mul]
    have hμ : |if x.1 ≤ U then (ArithmeticFunction.moebius x.1 : ℝ) else 0| ≤ 1 := by
      split_ifs; exact abs_moebius_le_one x.1; norm_num
    have hΛ : |if x.2 ≤ U then Λ x.2 else 0| ≤ Λ x.2 := by
      split_ifs
      · exact (abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg).le
      · simpa using ArithmeticFunction.vonMangoldt_nonneg
    exact (mul_le_mul hμ hΛ (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  have h2 : ∑ x ∈ a.divisorsAntidiagonal, Λ x.2 = ∑ d ∈ a.divisors, Λ d := by
    refine sum_bij (fun x _ => x.2) ?_ ?_ ?_ ?_
    · intro x hx; exact Nat.mem_divisors.2 ⟨⟨x.1, by linarith [(Nat.mem_divisorsAntidiagonal.1 hx).1]⟩,
        (Nat.mem_divisorsAntidiagonal.1 hx).2⟩
    · intro x hx y hy hxy
      have hx' := Nat.mem_divisorsAntidiagonal.1 hx
      have hy' := Nat.mem_divisorsAntidiagonal.1 hy
      have hx2 : x.2 ≠ 0 := fun h0 => hx'.2 (by rw [← hx'.1, h0, mul_zero])
      have hfst : x.1 = y.1 := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hx2) (by rw [hx'.1, hxy, hy'.1])
      exact Prod.ext hfst hxy
    · intro d hd
      obtain ⟨⟨k, hk⟩, ha0⟩ := Nat.mem_divisors.1 hd
      exact ⟨(k, d), Nat.mem_divisorsAntidiagonal.2 ⟨by linarith, ha0⟩, rfl⟩
    · intro _ _; rfl
  have h3 : ∑ d ∈ a.divisors, Λ d ≤ (L : ℝ) := by
    by_cases ha0 : a = 0
    · subst ha0; simp
    · rw [ArithmeticFunction.vonMangoldt_sum]
      calc Real.log (a : ℝ) ≤ Real.log ((2 ^ L : ℕ) : ℝ) :=
            Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero ha0) (by exact_mod_cast ha)
        _ = (L : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        _ ≤ (L : ℝ) * 1 := mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_lt_d9 |>.trans (by norm_num)) (Nat.cast_nonneg L)
        _ = (L : ℝ) := mul_one _
  exact h1.trans (h2 ▸ h3)

private lemma abs_apr_le_tauk2 (U a : ℕ) :
    let G : ArithmeticFunction ℝ := ⟨fun n => if n ≤ U then (ArithmeticFunction.moebius n : ℝ) else 0, by simp⟩
    |((((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - G) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) a)| ≤
      (tauk 2 a : ℝ) := by
  intro G
  rw [ArithmeticFunction.mul_apply]
  have h1 : |∑ x ∈ a.divisorsAntidiagonal,
      ((ArithmeticFunction.moebius x.1 : ℝ) -
        if x.1 ≤ U then (ArithmeticFunction.moebius x.1 : ℝ) else 0) *
      (ArithmeticFunction.zeta x.2 : ℝ)| ≤
      ∑ _x ∈ a.divisorsAntidiagonal, (1 : ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [abs_mul]
    have hμ : |(ArithmeticFunction.moebius x.1 : ℝ) -
        if x.1 ≤ U then (ArithmeticFunction.moebius x.1 : ℝ) else 0| ≤ 1 := by
      split_ifs
      · simp
      · rw [sub_zero]; exact abs_moebius_le_one x.1
    have hζ : |(ArithmeticFunction.zeta x.2 : ℝ)| ≤ 1 := by
      by_cases hx2 : x.2 = 0
      · rw [hx2]; simp
      · simp [ArithmeticFunction.zeta_apply, hx2]
    exact (mul_le_mul hμ hζ (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hcard_nat : a.divisorsAntidiagonal.card = a.divisors.card := by
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp; exact Nat.mem_divisors.2 ⟨⟨p.1, by linarith [(Nat.mem_divisorsAntidiagonal.1 hp).1]⟩,
        (Nat.mem_divisorsAntidiagonal.1 hp).2⟩
    · intro p hp q hq hpq
      have hp' := Nat.mem_divisorsAntidiagonal.1 hp
      have hq' := Nat.mem_divisorsAntidiagonal.1 hq
      have hp2 : p.2 ≠ 0 := fun h0 => hp'.2 (by rw [← hp'.1, h0, mul_zero])
      have hfst : p.1 = q.1 := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hp2) (by rw [hp'.1, hpq, hq'.1])
      exact Prod.ext hfst hpq
    · intro d hd
      obtain ⟨⟨k, hk⟩, ha0⟩ := Nat.mem_divisors.1 hd
      exact ⟨(k, d), Nat.mem_divisorsAntidiagonal.2 ⟨by linarith, ha0⟩, rfl⟩
  have hcard : (a.divisorsAntidiagonal.card : ℝ) = (tauk 2 a : ℝ) := by
    rw [hcard_nat, D8DivMoments.tauk_two_eq_sigma_zero, ArithmeticFunction.sigma_zero_apply]
  calc _ ≤ ∑ _x ∈ a.divisorsAntidiagonal, (1 : ℝ) := h1
    _ = (a.divisorsAntidiagonal.card : ℝ) := by simp
    _ = (tauk 2 a : ℝ) := hcard

private lemma vaughan_split_Icc {x U : ℕ} (hU1 : 1 ≤ U) (hUx : U ≤ x) (f : ℕ → ℂ) :
    let F : ArithmeticFunction ℝ := ⟨fun n => if n ≤ U then Λ n else 0, by simp⟩
    let G : ArithmeticFunction ℝ := ⟨fun n => if n ≤ U then (ArithmeticFunction.moebius n : ℝ) else 0, by simp⟩
    let cGF : ℕ → ℝ := fun a => (G * F) a
    let apr : ℕ → ℝ := fun a => (((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - G) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) a
    ∑ m ∈ Icc 1 x, (Λ m : ℂ) * f m =
      ∑ m ∈ Icc 1 U, (Λ m : ℂ) * f m
      + ∑ a ∈ Icc 1 U, ((ArithmeticFunction.moebius a : ℝ) : ℂ) *
          ∑ b ∈ Icc 1 (x / a), (Real.log (b : ℝ) : ℂ) * f (a * b)
      - ∑ a ∈ Icc 1 U, (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b)
      - ∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b)
      + ∑ a ∈ Ioc U x, (apr a : ℂ) *
          ∑ b ∈ (Ioc U x).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b) := by
  intro F G cGF apr
  have hvid := UstarBlock.vaughan_identity' F G
  have h1 : ∀ m ∈ Icc 1 x, (Λ m : ℂ) * f m =
      (F m : ℂ) * f m
      + ((G * ArithmeticFunction.log) m : ℂ) * f m
      - (((G * F) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) m : ℂ) * f m
      + ((((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - G) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
          (ArithmeticFunction.vonMangoldt - F)) m : ℂ) * f m := by
    intro m _
    have hm : Λ m = F m + (G * ArithmeticFunction.log) m - ((G * F) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) m +
        (((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - G) * ((Λ - F) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ))) m :=
      congrArg (fun (h : ArithmeticFunction ℝ) => h m) hvid
    have hcomm : (((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - G) * ((Λ - F) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ))) =
        (((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - G) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * (Λ - F)) := by
      ring
    rw [hcomm] at hm
    have hvC : (Λ m : ℂ) = (F m : ℂ) + ((G * ArithmeticFunction.log) m : ℂ) -
        (((G * F) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) m : ℂ) +
        ((((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - G) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
          (ArithmeticFunction.vonMangoldt - F)) m : ℂ) := by
      exact_mod_cast hm
    rw [hvC]; ring
  rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib, sum_add_distrib]
  have hP1 : ∑ m ∈ Icc 1 x, (F m : ℂ) * f m = ∑ m ∈ Icc 1 U, (Λ m : ℂ) * f m := by
    rw [← sum_subset (Icc_subset_Icc_right hUx)]
    · apply sum_congr rfl; intro m hm; simp [F, (mem_Icc.1 hm).2]
    · intro m hm hnot; simp only [mem_Icc] at hm hnot
      have : ¬ m ≤ U := by omega
      simp [F, this]
  have hconv : ∀ (h₁ h₂ : ArithmeticFunction ℝ),
      ∑ m ∈ Icc 1 x, ((h₁ * h₂) m : ℂ) * f m =
        ∑ a ∈ Icc 1 x, (h₁ a : ℂ) * ∑ b ∈ Icc 1 (x / a), (h₂ b : ℂ) * f (a * b) := by
    intro h₁ h₂
    have hLHS : ∑ m ∈ Icc 1 x, ((h₁ * h₂) m : ℂ) * f m =
        ∑ m ∈ Icc 1 x, ∑ p ∈ m.divisorsAntidiagonal, (h₁ p.1 : ℂ) * (h₂ p.2 : ℂ) * f m := by
      apply sum_congr rfl; intro m _
      rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, sum_mul]
      apply sum_congr rfl; intro p _; rw [Complex.ofReal_mul]
    rw [hLHS, sum_sigma']
    have hRHS : ∑ a ∈ Icc 1 x, (h₁ a : ℂ) * ∑ b ∈ Icc 1 (x / a), (h₂ b : ℂ) * f (a * b) =
        ∑ a ∈ Icc 1 x, ∑ b ∈ Icc 1 (x / a), (h₁ a : ℂ) * (h₂ b : ℂ) * f (a * b) := by
      apply sum_congr rfl; intro a _; rw [mul_sum]; apply sum_congr rfl; intro b _; ring
    rw [hRHS, sum_sigma']
    refine sum_bij (fun ⟨_, p⟩ _ => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨m, ⟨a, b⟩⟩ hmem
      simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at hmem ⊢
      obtain ⟨⟨hm1, hmx⟩, hab, hm0⟩ := hmem
      have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h0 => hm0 (by rw [← hab, h0, zero_mul])
      have hb1 : 1 ≤ b := Nat.pos_of_ne_zero fun h0 => hm0 (by rw [← hab, h0, mul_zero])
      exact ⟨⟨ha1, le_trans (Nat.le_mul_of_pos_right a hb1) (hab ▸ hmx)⟩,
        ⟨hb1, (Nat.le_div_iff_mul_le ha1).2 (by rw [mul_comm]; exact hab ▸ hmx)⟩⟩
    · rintro ⟨m₁, ⟨a₁, b₁⟩⟩ h₁' ⟨m₂, ⟨a₂, b₂⟩⟩ h₂' heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at h₁' h₂'
      have hm : m₁ = m₂ := by rw [← h₁'.2.1, h₂'.2.1]
      subst hm; rfl
    · rintro ⟨a, b⟩ hmem
      simp only [mem_sigma, mem_Icc] at hmem
      obtain ⟨⟨ha1, _⟩, ⟨hb1, hbx⟩⟩ := hmem
      have hab_le : a * b ≤ x := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le ha1).1 hbx
      have hab_pos : 1 ≤ a * b := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
      refine ⟨⟨a * b, (a, b)⟩, ?_, rfl⟩
      simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal]
      exact ⟨⟨hab_pos, hab_le⟩, trivial, by omega⟩
    · rintro ⟨m, ⟨a, b⟩⟩ hmem
      simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at hmem
      rw [hmem.2.1]
  have hP2 : ∑ m ∈ Icc 1 x, ((G * ArithmeticFunction.log) m : ℂ) * f m =
      ∑ a ∈ Icc 1 U, ((ArithmeticFunction.moebius a : ℝ) : ℂ) *
        ∑ b ∈ Icc 1 (x / a), (Real.log (b : ℝ) : ℂ) * f (a * b) := by
    rw [hconv G ArithmeticFunction.log, ← sum_subset (Icc_subset_Icc_right hUx)]
    · apply sum_congr rfl; intro a ha
      simp only [G, ArithmeticFunction.coe_mk, (mem_Icc.1 ha).2, ↓reduceIte]
      refine congrArg (((ArithmeticFunction.moebius a : ℝ) : ℂ) * ·) (sum_congr rfl fun b _ => ?_)
      simp [ArithmeticFunction.log_apply]
    · intro a ha hnot; simp only [mem_Icc] at ha hnot
      have : ¬ a ≤ U := by omega
      simp [G, this]
  have hP34 : ∑ m ∈ Icc 1 x, (((G * F) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) m : ℂ) * f m =
      ∑ a ∈ Icc 1 U, (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b) +
        ∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b) := by
    rw [hconv (G * F) (ArithmeticFunction.zeta : ArithmeticFunction ℝ)]
    have hGF0 : ∀ a, U ^ 2 < a → cGF a = 0 := by
      intro a ha; simp only [cGF, ArithmeticFunction.mul_apply]
      apply sum_eq_zero; intro p hp
      have hp' := (Nat.mem_divisorsAntidiagonal.1 hp).1
      by_cases h1 : p.1 ≤ U
      · have h2 : ¬ p.2 ≤ U := fun h2 => by
          have : p.1 * p.2 ≤ U * U := Nat.mul_le_mul h1 h2
          rw [hp', ← sq] at this; omega
        simp [F, h2]
      · simp [G, h1]
    have hinner : ∀ a, ∑ b ∈ Icc 1 (x / a), (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) b : ℝ) : ℂ) * f (a * b) =
        ∑ b ∈ Icc 1 (x / a), f (a * b) := by
      intro a; apply sum_congr rfl; intro b hb
      have hb0 : b ≠ 0 := by have := (mem_Icc.1 hb).1; omega
      rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, if_neg hb0]; simp
    simp_rw [hinner]
    have hsplit : Icc 1 x = Icc 1 U ∪ Ioc U x := by
      ext a; simp only [mem_Icc, mem_union, mem_Ioc]; omega
    have hdisj : Disjoint (Icc 1 U) (Ioc U x) := by
      rw [Finset.disjoint_left]; intro a ha1 ha2; simp only [mem_Icc, mem_Ioc] at ha1 ha2; omega
    rw [hsplit, sum_union hdisj]
    refine congrArg (_ + ·) ?_
    by_cases hU2x : U ^ 2 ≤ x
    · rw [← sum_subset (Ioc_subset_Ioc_right hU2x)]
      intro a ha hnot; simp only [mem_Ioc] at ha hnot
      change (cGF a : ℂ) * _ = 0; rw [hGF0 a (by omega), Complex.ofReal_zero, zero_mul]
    · push Not at hU2x
      rw [sum_subset (Ioc_subset_Ioc_right (le_of_lt hU2x))]
      intro a ha hnot; simp only [mem_Ioc] at ha hnot
      have hdiv : x / a = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdiv]; simp only [show Icc 1 0 = ∅ from rfl, sum_empty, mul_zero]
  have hP5 : ∑ m ∈ Icc 1 x,
      ((((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - G) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
        (ArithmeticFunction.vonMangoldt - F)) m : ℂ) * f m =
      ∑ a ∈ Ioc U x, (apr a : ℂ) *
        ∑ b ∈ (Ioc U x).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b) := by
    rw [hconv (((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - G) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (ArithmeticFunction.vonMangoldt - F)]
    have hapr0 : ∀ a, a ≤ U → apr a = 0 := by
      intro a ha; simp only [apr, ArithmeticFunction.mul_apply]
      apply sum_eq_zero; intro p hp
      have hp1 : p.1 ≤ U := by
        have h1 := (Nat.mem_divisorsAntidiagonal.1 hp).1
        have h2 := (Nat.mem_divisorsAntidiagonal.1 hp).2
        have hp2 : 1 ≤ p.2 := Nat.pos_of_ne_zero fun h0 => h2 (by rw [← h1, h0, mul_zero])
        exact le_trans (Nat.le_mul_of_pos_right p.1 hp2) (h1 ▸ ha)
      change ((ArithmeticFunction.moebius p.1 : ℝ) - G p.1) * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) p.2 : ℝ) = 0
      simp [G, hp1]
    have hsplit : Icc 1 x = Icc 1 U ∪ Ioc U x := by
      ext a; simp only [mem_Icc, mem_union, mem_Ioc]; omega
    have hdisj : Disjoint (Icc 1 U) (Ioc U x) := by
      rw [Finset.disjoint_left]; intro a ha1 ha2; simp only [mem_Icc, mem_Ioc] at ha1 ha2; omega
    rw [hsplit, sum_union hdisj]
    have hz : ∑ a ∈ Icc 1 U, (apr a : ℂ) * ∑ b ∈ Icc 1 (x / a), (((ArithmeticFunction.vonMangoldt - F) b : ℝ) : ℂ) * f (a * b) = 0 := by
      apply sum_eq_zero; intro a ha; rw [hapr0 a (mem_Icc.1 ha).2, Complex.ofReal_zero, zero_mul]
    rw [hz, zero_add]
    apply sum_congr rfl; intro a ha
    have ha1 : 1 ≤ a := by have := (mem_Ioc.1 ha).1; omega
    refine congrArg ((apr a : ℂ) * ·) ?_
    have hsub : (Ioc U x).filter (fun b => a * b ≤ x) ⊆ Icc 1 (x / a) := by
      intro b hb; simp only [mem_filter, mem_Ioc, mem_Icc] at hb ⊢
      exact ⟨by omega, (Nat.le_div_iff_mul_le ha1).2 (by rw [mul_comm]; exact hb.2)⟩
    rw [← sum_subset hsub]
    · apply sum_congr rfl; intro b hb
      have hbU : ¬ b ≤ U := by have := (mem_Ioc.1 (mem_filter.1 hb).1).1; omega
      change ((Λ b - F b : ℝ) : ℂ) * f (a * b) = (Λ b : ℂ) * f (a * b)
      simp [F, hbU]
    · intro b hb hnot; simp only [mem_Icc, mem_filter, mem_Ioc] at hb hnot
      have hab : a * b ≤ x := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le ha1).1 hb.2
      have hbU : b ≤ U := by
        have hbx : b ≤ x := le_trans (Nat.le_mul_of_pos_left b ha1) hab
        by_contra h; exact hnot ⟨⟨by omega, hbx⟩, hab⟩
      change ((Λ b - F b : ℝ) : ℂ) * f (a * b) = 0
      simp [F, hbU]
  rw [hP1, hP2, hP34, hP5]; ring


private lemma harmonic_sum_Icc_le (K : ℕ) :
    ∑ j ∈ Icc 1 K, (1 : ℝ) / (j : ℝ) ≤ 1 + Real.log ((max K 1 : ℕ) : ℝ) := by
  by_cases hK : K = 0
  · subst hK; simp
  · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK
    rw [max_eq_left hK1]
    have hharm : ∑ j ∈ Icc 1 K, (1 : ℝ) / (j : ℝ) = (harmonic K : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      push_cast; apply sum_congr rfl; intro j _; simp
    rw [hharm]
    have := harmonic_le_one_add_log K
    exact_mod_cast this



/-- Asymptotic domination for Regime 2: for `0 < κ ≤ 1/4`, there is `L₁ ≥ 2^20` such that
for all `L ≥ L₁`, all polynomial and `R^7` factors are absorbed by `exp(-0.004 L^κ)`,
`1 / R^2`, and `2^(-0.02 L)` with room for `exp(-(1/4) L^(κ/2))`. -/
private lemma regime2_asymp_bound {κ : ℝ} (hκ : 0 < κ) (hκ4 : κ ≤ 1 / 4) :
    ∃ L₁ : ℕ, 2 ^ 20 ≤ L₁ ∧ ∀ L : ℕ, L₁ ≤ L →
      let R := (Rk κ L : ℝ)
      R ≤ (2 : ℝ) ^ ((0.002 : ℝ) * L) ∧
      (1 / 2 : ℝ) * Real.exp ((L : ℝ) ^ (κ / 2)) ≤ R ∧
      100000 * (L : ℝ) ^ 10 * R ^ 7 * Real.exp (-0.004 * (L : ℝ) ^ κ) ≤
        Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2)) ∧
      100000 * (L : ℝ) ^ 10 / R ^ 3 ≤
        Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2)) ∧
      100000 * (L : ℝ) ^ 10 * R ^ 7 * (2 : ℝ) ^ (-(0.02 : ℝ) * L) ≤
        Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2)) ∧
      60 ≤ (L : ℝ) ^ κ := by
  -- Choose `N_pow` so `(L^(κ/2))^N_pow ≥ L^10`, i.e., `N_pow * (κ/2) ≥ 10`, e.g. `N_pow := ⌈20 / κ⌉₊ + 1`
  set Np : ℕ := ⌈20 / κ⌉₊ + 1
  -- Choose `L₁` large enough so `L^(κ/2) ≥ max 4000 (100000 * Np! * 4^Np)`
  set M_req : ℝ := max 4000 (100000 * (Nat.factorial Np : ℝ) * (4 : ℝ) ^ Np)
  set L₁ : ℕ := max (2 ^ 20) (⌈M_req ^ (2 / κ)⌉₊ + 1)
  refine ⟨L₁, le_max_left _ _, fun L hL => ?_⟩
  intro R
  have hL20 : 2 ^ 20 ≤ L := le_trans (le_max_left _ _) hL
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hL1' : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hM_pos : (0 : ℝ) < M_req := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hL_gt_Mpow : M_req ^ (2 / κ) ≤ (L : ℝ) := by
    have h1 : ⌈M_req ^ (2 / κ)⌉₊ ≤ L := le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hL)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hLκ2_ge_M : M_req ≤ (L : ℝ) ^ (κ / 2) := by
    calc M_req = (M_req ^ (2 / κ)) ^ (κ / 2) := by
          rw [← Real.rpow_mul hM_pos.le, show (2 / κ) * (κ / 2) = 1 by field_simp, Real.rpow_one]
      _ ≤ (L : ℝ) ^ (κ / 2) := Real.rpow_le_rpow (by positivity) hL_gt_Mpow (by positivity)
  have hLκ2_ge4000 : (4000 : ℝ) ≤ (L : ℝ) ^ (κ / 2) := le_trans (le_max_left _ _) hLκ2_ge_M
  have hLκ_eq : (L : ℝ) ^ κ = (L : ℝ) ^ (κ / 2) * (L : ℝ) ^ (κ / 2) := by
    rw [← Real.rpow_add hL_pos]; congr 1; ring
  have hLκ_ge60 : (60 : ℝ) ≤ (L : ℝ) ^ κ := by nlinarith
  -- `R = ⌊exp(L^(κ/2))⌋₊` bounds
  have hR_le_exp : R ≤ Real.exp ((L : ℝ) ^ (κ / 2)) := Nat.floor_le (Real.exp_pos _).le
  have hR_ge_half : (1 / 2 : ℝ) * Real.exp ((L : ℝ) ^ (κ / 2)) ≤ R := by
    have hfl : Real.exp ((L : ℝ) ^ (κ / 2)) - 1 < R := Nat.sub_one_lt_floor (Real.exp ((L : ℝ) ^ (κ / 2)))
    have hexp2 : (2 : ℝ) ≤ Real.exp ((L : ℝ) ^ (κ / 2)) := by
      linarith [Real.add_one_le_exp ((L : ℝ) ^ (κ / 2))]
    linarith
  have hR_pos : 0 < R := by linarith [Real.exp_pos ((L : ℝ) ^ (κ / 2))]
  -- `R ≤ 2^(0.002 * L)`
  have hR_le_pow : R ≤ (2 : ℝ) ^ ((0.002 : ℝ) * L) := by
    have hκ8 : (L : ℝ) ^ (κ / 2) ≤ (L : ℝ) ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1' (by linarith)
    have hL78 : (1000 : ℝ) ≤ (L : ℝ) ^ (7 / 8 : ℝ) := by
      have h1 : (2 : ℝ) ^ (20 : ℝ) ≤ (L : ℝ) := by
        rw [show (2 : ℝ) ^ (20 : ℝ) = ((2 ^ 20 : ℕ) : ℝ) by norm_num]; exact_mod_cast hL20
      calc (1000 : ℝ) ≤ (2 : ℝ) ^ (17 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (35 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = ((2 : ℝ) ^ (20 : ℝ)) ^ (7 / 8 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (L : ℝ) ^ (7 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have hL18 : (L : ℝ) ^ (1 / 8 : ℝ) ≤ (0.001 : ℝ) * L := by
      have hmul : (L : ℝ) ^ (1 / 8 : ℝ) * (1000 : ℝ) ≤ (L : ℝ) ^ (1 / 8 : ℝ) * (L : ℝ) ^ (7 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_left hL78 (by positivity)
      rw [← Real.rpow_add hL_pos, show (1 / 8 : ℝ) + 7 / 8 = 1 by norm_num, Real.rpow_one] at hmul
      linarith
    have he2 : Real.exp 1 ≤ (2 : ℝ) ^ (2 : ℝ) := by
      have := Real.exp_one_lt_d9; norm_num; linarith
    calc R ≤ Real.exp ((L : ℝ) ^ (κ / 2)) := hR_le_exp
      _ ≤ Real.exp ((0.001 : ℝ) * L) := Real.exp_le_exp.2 (hκ8.trans hL18)
      _ = (Real.exp 1) ^ ((0.001 : ℝ) * L) := by rw [← Real.exp_mul]; ring_nf
      _ ≤ ((2 : ℝ) ^ (2 : ℝ)) ^ ((0.001 : ℝ) * L) := Real.rpow_le_rpow (Real.exp_pos 1).le he2 (by positivity)
      _ = (2 : ℝ) ^ ((0.002 : ℝ) * L) := by rw [← Real.rpow_mul (by norm_num), show (2 : ℝ) * ((0.001 : ℝ) * L) = (0.002 : ℝ) * L by ring]
  -- Key polynomial vs exponential bound: `100000 * L^10 ≤ exp((1/4) * L^(κ/2))`
  have hpoly_le : 100000 * (L : ℝ) ^ 10 ≤ Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) := by
    have hfac := Real.pow_div_factorial_le_exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) (by positivity) Np
    have hNp_ge : (10 : ℝ) ≤ ((Np - 1 : ℕ) : ℝ) * (κ / 2) := by
      have h1 : (20 / κ : ℝ) ≤ (⌈20 / κ⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : Np - 1 = ⌈20 / κ⌉₊ := by omega
      rw [h2]
      calc (10 : ℝ) = (20 / κ) * (κ / 2) := by field_simp; ring
        _ ≤ (⌈20 / κ⌉₊ : ℝ) * (κ / 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
    have hL10_le : (L : ℝ) ^ 10 ≤ ((L : ℝ) ^ (κ / 2)) ^ (Np - 1) := by
      rw [← Real.rpow_natCast (L : ℝ) 10, ← Real.rpow_natCast ((L : ℝ) ^ (κ / 2)) (Np - 1),
          ← Real.rpow_mul hL_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hL1' (by push_cast; linarith)
    have hC_le : 100000 * (Nat.factorial Np : ℝ) * (4 : ℝ) ^ Np ≤ (L : ℝ) ^ (κ / 2) :=
      le_trans (le_max_right _ _) hLκ2_ge_M
    have hpow_split : ((L : ℝ) ^ (κ / 2)) ^ Np = ((L : ℝ) ^ (κ / 2)) * ((L : ℝ) ^ (κ / 2)) ^ (Np - 1) := by
      rw [← pow_succ', show Np - 1 + 1 = Np by omega]
    have h1 : 100000 * (L : ℝ) ^ 10 ≤ ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) ^ Np / (Nat.factorial Np : ℝ) := by
      rw [mul_pow, div_pow, one_pow, le_div_iff₀ (by positivity)]
      calc 100000 * (L : ℝ) ^ 10 * (Nat.factorial Np : ℝ)
          = (100000 * (Nat.factorial Np : ℝ) * (4 : ℝ) ^ Np) * (L : ℝ) ^ 10 * (1 / (4 : ℝ) ^ Np) := by
              have : (4 : ℝ) ^ Np ≠ 0 := by positivity
              field_simp
        _ ≤ ((L : ℝ) ^ (κ / 2)) * ((L : ℝ) ^ (κ / 2)) ^ (Np - 1) * (1 / (4 : ℝ) ^ Np) := by
              gcongr
        _ = 1 / (4 : ℝ) ^ Np * ((L : ℝ) ^ (κ / 2)) ^ Np := by rw [← hpow_split]; ring
    exact h1.trans hfac
  refine ⟨hR_le_pow, hR_ge_half, ?_, ?_, ?_, hLκ_ge60⟩
  · -- `100000 * L^10 * R^7 * exp(-0.004 L^κ) ≤ exp(-(1/4) L^(κ/2))`
    have hR7 : R ^ 7 ≤ Real.exp (7 * (L : ℝ) ^ (κ / 2)) := by
      calc R ^ 7 ≤ (Real.exp ((L : ℝ) ^ (κ / 2))) ^ 7 := pow_le_pow_left₀ hR_pos.le hR_le_exp 7
        _ = Real.exp (7 * (L : ℝ) ^ (κ / 2)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
    calc 100000 * (L : ℝ) ^ 10 * R ^ 7 * Real.exp (-0.004 * (L : ℝ) ^ κ)
        ≤ Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) * Real.exp (7 * (L : ℝ) ^ (κ / 2)) * Real.exp (-0.004 * (L : ℝ) ^ κ) := by
          gcongr
      _ = Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2) + 7 * (L : ℝ) ^ (κ / 2) + (-0.004 * (L : ℝ) ^ κ)) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-(1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) := by
          apply Real.exp_le_exp.2; rw [hLκ_eq]; nlinarith
  · -- `100000 * L^10 / R^3 ≤ exp(-(1/4) L^(κ/2))`
    have hR3 : (1 / 8 : ℝ) * Real.exp (3 * (L : ℝ) ^ (κ / 2)) ≤ R ^ 3 := by
      calc (1 / 8 : ℝ) * Real.exp (3 * (L : ℝ) ^ (κ / 2))
          = ((1 / 2 : ℝ) * Real.exp ((L : ℝ) ^ (κ / 2))) ^ 3 := by
              rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
        _ ≤ R ^ 3 := pow_le_pow_left₀ (by positivity) hR_ge_half 3
    rw [div_le_iff₀ (by positivity)]
    calc 100000 * (L : ℝ) ^ 10
        ≤ Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) := hpoly_le
      _ ≤ (1 / 8 : ℝ) * Real.exp ((11 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) := by
          have h8 : (8 : ℝ) ≤ Real.exp ((10 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) := by
            linarith [Real.add_one_le_exp ((10 / 4 : ℝ) * (L : ℝ) ^ (κ / 2))]
          have : Real.exp ((11 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) =
              Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) * Real.exp ((10 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [this]; nlinarith [Real.exp_pos ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2))]
      _ = Real.exp (-(1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) * ((1 / 8 : ℝ) * Real.exp (3 * (L : ℝ) ^ (κ / 2))) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (-(1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) * R ^ 3 :=
          mul_le_mul_of_nonneg_left hR3 (Real.exp_pos _).le
  · -- `100000 * L^10 * R^7 * 2^(-0.02 * L) ≤ exp(-(1/4) L^(κ/2))`
    have hR8 : R ^ 7 * Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) * Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) ≤
        (2 : ℝ) ^ ((0.02 : ℝ) * L) := by
      have h1 : Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) ≤ (2 : ℝ) ^ ((0.002 : ℝ) * L) := by
        have h2 : Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) ≤ Real.exp ((L : ℝ) ^ (κ / 2)) :=
          Real.exp_le_exp.2 (by linarith)
        have h3 : (1 / 2 : ℝ) * Real.exp ((L : ℝ) ^ (κ / 2)) ≤ (2 : ℝ) ^ ((0.002 : ℝ) * L) := hR_ge_half.trans hR_le_pow
        -- even simpler: `exp((1/4) L^(κ/2)) ≤ (1/2) * exp(L^(κ/2))`!
        have h4 : (2 : ℝ) ≤ Real.exp ((3 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) := by
          linarith [Real.add_one_le_exp ((3 / 4 : ℝ) * (L : ℝ) ^ (κ / 2))]
        have h5 : Real.exp ((L : ℝ) ^ (κ / 2)) =
            Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) * Real.exp ((3 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) := by
          rw [← Real.exp_add]; congr 1; ring
        have h6 : Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) ≤ (1 / 2 : ℝ) * Real.exp ((L : ℝ) ^ (κ / 2)) := by
          rw [h5]; nlinarith [Real.exp_pos ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2))]
        exact h6.trans h3
      calc R ^ 7 * Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) * Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2))
          ≤ ((2 : ℝ) ^ ((0.002 : ℝ) * L)) ^ 7 * (2 : ℝ) ^ ((0.002 : ℝ) * L) * (2 : ℝ) ^ ((0.002 : ℝ) * L) := by
            gcongr
        _ = (2 : ℝ) ^ ((0.018 : ℝ) * L) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ ((0.002 : ℝ) * L)) 7, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
            congr 1; push_cast; ring
        _ ≤ (2 : ℝ) ^ ((0.02 : ℝ) * L) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hmul : 100000 * (L : ℝ) ^ 10 * R ^ 7 * (2 : ℝ) ^ (-(0.02 : ℝ) * L) *
        Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) ≤ 1 := by
      calc 100000 * (L : ℝ) ^ 10 * R ^ 7 * (2 : ℝ) ^ (-(0.02 : ℝ) * L) * Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2))
          ≤ Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) * R ^ 7 * (2 : ℝ) ^ (-(0.02 : ℝ) * L) * Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) := by
            gcongr
        _ = (R ^ 7 * Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) * Real.exp ((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2))) *
            (2 : ℝ) ^ (-(0.02 : ℝ) * L) := by ring
        _ ≤ (2 : ℝ) ^ ((0.02 : ℝ) * L) * (2 : ℝ) ^ (-(0.02 : ℝ) * L) := by gcongr
        _ = 1 := by rw [← Real.rpow_add (by norm_num)]; simp
    rw [show -(1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2) = -((1 / 4 : ℝ) * (L : ℝ) ^ (κ / 2)) by ring, Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
    exact hmul

/-! ## Part 6: Regime 2 main theorem (`hbotRegime2`), `PropHbot`, and Row 5 assembly -/

set_option maxHeartbeats 1600000 in
/-- **Proposition `pvcc-prop:hbot`, Regime 2 (major arcs of `ϑ 2^t`)**:
for every `0 < κ ≤ 1/4`, `HbotRegime2 κ` holds unconditionally. -/
theorem hbotRegime2 (κ : ℝ) (hκ : 0 < κ) (hκ4 : κ ≤ 1 / 4) : HbotRegime2 κ := by
  obtain ⟨L₁, hL₁20, hAsymp⟩ := regime2_asymp_bound hκ hκ4
  refine ⟨1000, L₁, fun L hL n t hyp ϑ b r hd hMaj => ?_⟩
  obtain ⟨hn, ht1, ht2, hTj⟩ := hyp
  obtain ⟨hR_pow, hR_half, hA1, hA2, hA3, hLκ60⟩ := hAsymp L hL
  have hL20 : 2 ^ 20 ≤ L := le_trans hL₁20 hL
  have hL200 : 200 ≤ L := le_trans (by norm_num) hL20
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hL1' : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have ht_pos : 1 ≤ t := by
    have : (1 : ℝ) ≤ (t : ℝ) := by
      have hL200' : (200 : ℝ) ≤ L := by exact_mod_cast hL200
      linarith
    exact_mod_cast this
  have htL : t ≤ L := by
    have : (t : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  have hn_ge2 : 2 ≤ n := le_trans (by norm_num : 2 ≤ 2 ^ (200 - 1))
    (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hn.1)
  have h2L_le_2n : (2 : ℝ) ^ L ≤ 2 * (n : ℝ) := by
    have h1 : (2 : ℝ) ^ (L - 1) ≤ (n : ℝ) := by exact_mod_cast hn.1
    have h2 : (2 : ℝ) ^ L = 2 * (2 : ℝ) ^ (L - 1) := by rw [← pow_succ', show L - 1 + 1 = L by omega]
    linarith
  set R := Rk κ L
  have hR1 : 1 ≤ R := by
    have hexp2 : (2 : ℝ) ≤ Real.exp ((L : ℝ) ^ (κ / 2)) := by
      have : (0 : ℝ) ≤ (L : ℝ) ^ (κ / 2) := by positivity
      have h1 : (1 : ℝ) ≤ (L : ℝ) ^ (κ / 2) := Real.one_le_rpow hL1' (by positivity)
      linarith [Real.add_one_le_exp ((L : ℝ) ^ (κ / 2))]
    have : (1 : ℝ) ≤ (R : ℝ) := by linarith
    exact_mod_cast this
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast hR1
  -- CRT split of `b / (2^t * r)`
  obtain ⟨a, r_odd, c₁, c₂, hrodd1, hrodd_le, h2a_le, hrodd_odd, hr_eq, hfrac_eq, hc₁_odd⟩ :=
    crt_split ht_pos hd.1 hd.2.2.1
  set e := t + a
  have hte : t ≤ e := Nat.le_add_right t a
  have he1 : 1 ≤ e := le_trans ht_pos hte
  have hr_le_R : (r : ℝ) ≤ (R : ℝ) := by exact_mod_cast hMaj.1
  have hrodd_le_R : (r_odd : ℝ) ≤ (R : ℝ) := (by exact_mod_cast hrodd_le : (r_odd : ℝ) ≤ r).trans hr_le_R
  have h2a_le_R : (2 : ℝ) ^ a ≤ (R : ℝ) := (by exact_mod_cast h2a_le : (2 : ℝ) ^ a ≤ r).trans hr_le_R
  have ha_le : (a : ℝ) ≤ (0.002 : ℝ) * L := by
    have h1 : (2 : ℝ) ^ (a : ℝ) ≤ (2 : ℝ) ^ ((0.002 : ℝ) * L) := by
      rw [Real.rpow_natCast]; exact h2a_le_R.trans hR_pow
    exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 h1
  have he_le_036 : (e : ℝ) ≤ (0.36 : ℝ) * L := by
    have : (e : ℝ) = (t : ℝ) + (a : ℝ) := by exact_mod_cast rfl
    linarith
  have he2t : e ≤ 2 * t := by
    have : (e : ℝ) ≤ 2 * (t : ℝ) := by linarith
    exact_mod_cast this
  have heL : e ≤ L := by
    have : (e : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  -- `K₀ := ⌊L^κ / 20⌋₊`
  set K₀ := ⌊(L : ℝ) ^ κ / 20⌋₊
  have hK0_3 : 3 ≤ K₀ := by
    rw [Nat.le_floor_iff (by positivity)]; linarith
  have hK0_le : (K₀ : ℝ) ≤ (L : ℝ) ^ κ / 20 := Nat.floor_le (by positivity)
  have hK0_ge : (L : ℝ) ^ κ / 20 - 1 < (K₀ : ℝ) := Nat.sub_one_lt_floor _
  have hK0_t : K₀ ≤ t := by
    have hLκ_le_L : (L : ℝ) ^ κ ≤ (L : ℝ) := by
      calc (L : ℝ) ^ κ ≤ (L : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1' (by linarith)
        _ = (L : ℝ) := Real.rpow_one _
    have : (K₀ : ℝ) ≤ (t : ℝ) := by linarith
    exact_mod_cast this
  -- Major arc error `β := ϑ - b / (2^t * r)` satisfies `|β| ≤ R / 2^L`
  set β : ℝ := ϑ - (b : ℝ) / ((2 : ℝ) ^ t * (r : ℝ))
  have hβ_le : |β| ≤ (R : ℝ) / (2 : ℝ) ^ L := by
    have h1 := hMaj.2
    have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hd.1
    have hβ_eq : |β| = |ϑ * (2 : ℝ) ^ t - (b : ℝ) / (r : ℝ)| / (2 : ℝ) ^ t := by
      rw [eq_div_iff h2t_pos.ne']
      calc |β| * (2 : ℝ) ^ t = |β| * |(2 : ℝ) ^ t| := by rw [abs_of_pos h2t_pos]
        _ = |β * (2 : ℝ) ^ t| := (abs_mul _ _).symm
        _ = |ϑ * (2 : ℝ) ^ t - (b : ℝ) / (r : ℝ)| := by congr 1; simp only [β]; field_simp
    rw [hβ_eq, div_le_iff₀ h2t_pos]
    calc |ϑ * 2 ^ t - (b : ℝ) / r|
        ≤ (R : ℝ) / ((r : ℝ) * ((2 : ℝ) ^ L / (2 : ℝ) ^ t)) := h1
      _ ≤ (R : ℝ) / (1 * ((2 : ℝ) ^ L / (2 : ℝ) ^ t)) := by
          apply div_le_div_of_nonneg_left hR_pos.le (by positivity)
          have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hd.1
          exact mul_le_mul_of_nonneg_right hr1R (by positivity)
      _ = (R : ℝ) / (2 : ℝ) ^ L * (2 : ℝ) ^ t := by field_simp
  -- Factor `HbotSum n t ϑ` via `partial_summation_eC`
  set x := n - 1
  have hx_le : x ≤ 2 ^ L := by have := hn.2; omega
  set F : ℕ → ℂ := fun w => ((Hbot n t w : ℤ) : ℂ) * eC ((c₁ : ℝ) * w / 2 ^ e)
  set g : ℕ → ℂ := fun m => if Odd m then F m * eC ((c₂ : ℝ) * m / r_odd) else 0
  have hHbot_eq : HbotSum n t ϑ = ∑ m ∈ Icc 1 x, ((Λ m : ℂ) * g m) * eC (β * m) := by
    unfold HbotSum
    have hIco : Ico 1 n = Icc 1 x := by ext m; simp only [mem_Ico, mem_Icc]; omega
    rw [hIco, sum_filter]
    apply sum_congr rfl; intro m _
    simp only [g, F]
    split_ifs
    · have hϑ : ϑ * (m : ℝ) = (c₁ : ℝ) * m / 2 ^ e + (c₂ : ℝ) * m / r_odd + β * m := by
        have : ϑ = (c₁ : ℝ) / 2 ^ e + (c₂ : ℝ) / r_odd + β := by simp only [β]; linarith [hfrac_eq]
        rw [this]; ring
      have he_eq : D8Interfaces.e (ϑ * m) = eC ((c₁ : ℝ) * m / 2 ^ e) * eC ((c₂ : ℝ) * m / r_odd) * eC (β * m) := by
        change eC (ϑ * m) = _
        rw [hϑ, eC_add, eC_add]
      rw [he_eq]; ring
    · ring
  -- Key decay factor `M_u` for EVERY `u ∈ Icc 1 x`
  set M_u : ℝ := 500 * (2 : ℝ) ^ L * (L : ℝ) ^ 7 *
    ((R : ℝ) ^ 6 * Real.exp (-0.004 * (L : ℝ) ^ κ) + 1 / (R : ℝ) ^ 4 + (R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L))
  have hMu_nn : 0 ≤ M_u := by positivity
  -- Useful exponential comparison: `(3/4)^(Tj / 3) ≤ 2 * exp(-0.04 * L^κ)`
  have h34_exp : (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3) ≤ 2 * Real.exp (-0.04 * (L : ℝ) ^ κ) := by
    have hTj_ge : (L : ℝ) ^ κ / 6 - 1 ≤ ((Tj n L 0 ((t : ℝ) - 1) / 3 : ℕ) : ℝ) := by
      have hdiv := Nat.div_add_mod (Tj n L 0 ((t : ℝ) - 1)) 3
      have hmod : Tj n L 0 ((t : ℝ) - 1) % 3 < 3 := Nat.mod_lt _ (by norm_num)
      have h1 : (3 : ℝ) * ((Tj n L 0 ((t : ℝ) - 1) / 3 : ℕ) : ℝ) + ((Tj n L 0 ((t : ℝ) - 1) % 3 : ℕ) : ℝ) =
          (Tj n L 0 ((t : ℝ) - 1) : ℝ) := by exact_mod_cast hdiv
      have h2 : ((Tj n L 0 ((t : ℝ) - 1) % 3 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show _ ≤ 2 by omega)
      linarith
    have h34_le : (3 / 4 : ℝ) ≤ Real.exp (-0.25 : ℝ) := by
      linarith [Real.add_one_le_exp (-0.25 : ℝ)]
    calc (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3)
        = (3 / 4 : ℝ) ^ (((Tj n L 0 ((t : ℝ) - 1) / 3 : ℕ) : ℝ)) := (Real.rpow_natCast _ _).symm
      _ ≤ (3 / 4 : ℝ) ^ ((L : ℝ) ^ κ / 6 - 1) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hTj_ge
      _ = (4 / 3 : ℝ) * (3 / 4 : ℝ) ^ ((L : ℝ) ^ κ / 6) := by
          rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_one]; ring
      _ ≤ 2 * (Real.exp (-0.25 : ℝ)) ^ ((L : ℝ) ^ κ / 6) := by
          gcongr; norm_num
      _ = 2 * Real.exp (-0.25 * ((L : ℝ) ^ κ / 6)) := by rw [← Real.exp_mul]
      _ ≤ 2 * Real.exp (-0.04 * (L : ℝ) ^ κ) := by
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith only [hLκ60])) (by norm_num)
  -- Bound `‖∑ m ∈ Icc 1 u, Λ m * g m‖ ≤ M_u` for EVERY `u ∈ Icc 1 x`
  have hSu_bound : ∀ u ∈ Icc 1 x, ‖∑ m ∈ Icc 1 u, (Λ m : ℂ) * g m‖ ≤ M_u := by
    intro u hu
    have hu_le_2L : u ≤ 2 ^ L := le_trans (mem_Icc.1 hu).2 hx_le
    have hg1 : ∀ m, ‖g m‖ ≤ 1 := by
      intro m; simp only [g, F]; split_ifs
      · rw [norm_mul, norm_mul, D8RowResidual2.norm_Hbot, norm_eC, norm_eC]; norm_num
      · simp
    -- Small `u < 2^(9 * L / 10)`: trivial bound `u * L ≤ 2^(0.9 * L) * L ≤ M_u`
    by_cases hu_small : u < 2 ^ (9 * L / 10)
    · have htriv : ‖∑ m ∈ Icc 1 u, (Λ m : ℂ) * g m‖ ≤ (u : ℝ) * (L : ℝ) := by
        calc _ ≤ ∑ m ∈ Icc 1 u, ‖(Λ m : ℂ) * g m‖ := norm_sum_le _ _
          _ ≤ ∑ m ∈ Icc 1 u, Λ m := sum_le_sum fun m _ => by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
              exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hg1 m)
          _ ≤ (u : ℝ) * (L : ℝ) := sum_Icc_vonMangoldt_le hu_le_2L
      have huR : (u : ℝ) ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ (-(0.02 : ℝ) * L) := by
        have h1 : (u : ℝ) ≤ (2 : ℝ) ^ (9 * L / 10) := by exact_mod_cast hu_small.le
        have h2 : ((9 * L / 10 : ℕ) : ℝ) ≤ (0.98 : ℝ) * L := by
          have : 9 * L / 10 ≤ L := by omega
          have h3 : 10 * (9 * L / 10) ≤ 9 * L := Nat.mul_div_le (9 * L) 10
          have h4 : (10 : ℝ) * ((9 * L / 10 : ℕ) : ℝ) ≤ 9 * (L : ℝ) := by exact_mod_cast h3
          linarith
        calc (u : ℝ) ≤ (2 : ℝ) ^ ((9 * L / 10 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; exact h1
          _ ≤ (2 : ℝ) ^ ((0.98 : ℝ) * L) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
          _ = (2 : ℝ) ^ (L : ℝ) * (2 : ℝ) ^ (-(0.02 : ℝ) * L) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; ring
          _ = (2 : ℝ) ^ L * (2 : ℝ) ^ (-(0.02 : ℝ) * L) := by rw [Real.rpow_natCast]
      have hL_le_L7 : (L : ℝ) ≤ (L : ℝ) ^ 7 := by
        calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (L : ℝ) ^ 7 := pow_le_pow_right₀ hL1' (by norm_num)
      have h1_le_R6 : (1 : ℝ) ≤ (R : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hR1)
      have hterm : (u : ℝ) * (L : ℝ) ≤ (2 : ℝ) ^ L * (L : ℝ) ^ 7 * ((R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
        calc (u : ℝ) * (L : ℝ)
            ≤ ((2 : ℝ) ^ L * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) * (L : ℝ) ^ 7 :=
              mul_le_mul huR hL_le_L7 hL_pos.le (by positivity)
          _ = (2 : ℝ) ^ L * (L : ℝ) ^ 7 * (1 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by ring
          _ ≤ (2 : ℝ) ^ L * (L : ℝ) ^ 7 * ((R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by gcongr
      refine htriv.trans (hterm.trans ?_)
      simp only [M_u]
      have hnn1 : 0 ≤ (R : ℝ) ^ 6 * Real.exp (-0.004 * (L : ℝ) ^ κ) := by positivity
      have hnn2 : 0 ≤ 1 / (R : ℝ) ^ 4 := by positivity
      have hnn3 : 0 ≤ (R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L) := by positivity
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ L * (L : ℝ) ^ 7 by positivity]
    -- Large `u ≥ 2^(9 * L / 10)`: Vaughan's identity at `U = 2 ^ (L / 4)`
    push Not at hu_small
    set uL := L / 4
    set U := 2 ^ uL
    have hU1 : 1 ≤ U := Nat.one_le_pow _ _ (by norm_num)
    have hUu : U ≤ u := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hu_small
    have hU2_le_2L : U ^ 2 ≤ 2 ^ L := by
      have : U ^ 2 = 2 ^ (2 * uL) := by simp only [U, ← pow_mul, mul_comm]
      rw [this]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hVsplit := vaughan_split_Icc hU1 hUu g
    set F_v : ArithmeticFunction ℝ := ⟨fun m => if m ≤ U then Λ m else 0, by simp⟩
    set G_v : ArithmeticFunction ℝ := ⟨fun m => if m ≤ U then (ArithmeticFunction.moebius m : ℝ) else 0, by simp⟩
    set cGF : ℕ → ℝ := fun a => (G_v * F_v) a
    set apr : ℕ → ℝ := fun a => (((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - G_v) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) a
    -- Helper: `2^e * r_odd * U^2 ≤ 2^L * 2^(-0.02 * L)`
    have htail_bd : (2 : ℝ) ^ e * (r_odd : ℝ) * ((U ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ (-(0.02 : ℝ) * L) := by
      have hU2R : ((U ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((0.5 : ℝ) * L) := by
        have : U ^ 2 = 2 ^ (2 * uL) := by simp only [U, ← pow_mul, mul_comm]
        rw [this, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have h1 : 2 * uL * 2 ≤ L := by omega
        have h2 : ((2 * uL : ℕ) : ℝ) * 2 ≤ (L : ℝ) := by exact_mod_cast h1
        push_cast at h2 ⊢; linarith
      calc (2 : ℝ) ^ e * (r_odd : ℝ) * ((U ^ 2 : ℕ) : ℝ)
          ≤ (2 : ℝ) ^ ((0.36 : ℝ) * L) * (2 : ℝ) ^ ((0.002 : ℝ) * L) * (2 : ℝ) ^ ((0.5 : ℝ) * L) := by
            gcongr
            · rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he_le_036
            · exact hrodd_le_R.trans hR_pow
        _ = (2 : ℝ) ^ ((0.862 : ℝ) * L) := by
            rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ ((0.98 : ℝ) * L) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = (2 : ℝ) ^ L * (2 : ℝ) ^ (-(0.02 : ℝ) * L) := by
            rw [← Real.rpow_natCast 2 L, ← Real.rpow_add (by norm_num)]; congr 1; ring
    -- Helper: Type I inner sum `‖∑ k ∈ Icc 1 K, g (d * k)‖ ≤ K * (2 * exp(-0.04 L^κ)) + 2^e * r_odd`
    have hTypeI_inner : ∀ d K : ℕ, ‖∑ k ∈ Icc 1 K, g (d * k)‖ ≤
        (K : ℝ) * (2 * Real.exp (-0.04 * (L : ℝ) ^ κ)) + (2 : ℝ) ^ e * (r_odd : ℝ) := by
      intro d K
      by_cases hd : Odd d
      · have hfilt : ∑ k ∈ Icc 1 K, g (d * k) =
            ∑ k ∈ (Icc 1 K).filter Odd,
              (((Hbot n t (d * k) : ℤ) : ℂ) * eC ((c₁ : ℝ) * ((d * k : ℕ) : ℝ) / 2 ^ e)) *
                eC ((c₂ : ℝ) * ((d * k : ℕ) : ℝ) / r_odd) := by
          rw [sum_filter]; apply sum_congr rfl; intro k _
          simp only [g, F]; by_cases hk : Odd k
          · rw [if_pos (hd.mul hk), if_pos hk]
          · rw [if_neg (fun h => hk (Nat.odd_mul.1 h).2), if_neg hk]
        rw [hfilt]
        refine (typeI_major_bound ht_pos htL hte hrodd1 hrodd_odd hc₁_odd hd).trans ?_
        gcongr
        split_ifs
        · positivity
        · exact h34_exp
      · have hz : ∀ k ∈ Icc 1 K, g (d * k) = 0 := fun k _ => by
          simp only [g]; rw [if_neg (fun h => hd (Nat.odd_mul.1 h).1)]
        rw [sum_eq_zero hz, norm_zero]; positivity
    -- Bound Piece 1 (`m ≤ U`)
    have hP1 : ‖∑ m ∈ Icc 1 U, (Λ m : ℂ) * g m‖ ≤
        (2 : ℝ) ^ L * (L : ℝ) ^ 7 * (2 : ℝ) ^ (-(0.02 : ℝ) * L) := by
      have h1 : ‖∑ m ∈ Icc 1 U, (Λ m : ℂ) * g m‖ ≤ (U : ℝ) * (L : ℝ) := by
        calc _ ≤ ∑ m ∈ Icc 1 U, Λ m := (norm_sum_le _ _).trans (sum_le_sum fun m _ => by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
              exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hg1 m))
          _ ≤ (U : ℝ) * (L : ℝ) := sum_Icc_vonMangoldt_le (hUu.trans hu_le_2L)
      have hU_le : (U : ℝ) ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ (-(0.02 : ℝ) * L) := by
        have h1' : (U : ℝ) ≤ ((U ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_self_pow (by norm_num) U
        have h2' : (1 : ℝ) ≤ (2 : ℝ) ^ e * (r_odd : ℝ) := by
          have : 1 ≤ 2 ^ e * r_odd := Nat.mul_pos (by positivity) hrodd1
          exact_mod_cast this
        nlinarith [htail_bd]
      have hL_le : (L : ℝ) ≤ (L : ℝ) ^ 7 := by
        calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (L : ℝ) ^ 7 := pow_le_pow_right₀ hL1' (by norm_num)
      calc _ ≤ (U : ℝ) * (L : ℝ) := h1
        _ ≤ ((2 : ℝ) ^ L * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) * (L : ℝ) ^ 7 :=
            mul_le_mul hU_le hL_le hL_pos.le (by positivity)
        _ = _ := by ring
    -- Bound Piece 2 (`d ∈ Icc 1 U`, `log k` inner sum)
    have hP2 : ‖∑ d ∈ Icc 1 U, ((ArithmeticFunction.moebius d : ℝ) : ℂ) *
          ∑ k ∈ Icc 1 (u / d), (Real.log (k : ℝ) : ℂ) * g (d * k)‖ ≤
        10 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
      have hper : ∀ d ∈ Icc 1 U,
          ‖((ArithmeticFunction.moebius d : ℝ) : ℂ) * ∑ k ∈ Icc 1 (u / d), (Real.log (k : ℝ) : ℂ) * g (d * k)‖ ≤
          2 * (L : ℝ) * (((u : ℝ) / (d : ℝ)) * (2 * Real.exp (-0.04 * (L : ℝ) ^ κ)) + (2 : ℝ) ^ e * (r_odd : ℝ)) := by
        intro d hd_mem
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine (mul_le_of_le_one_left (norm_nonneg _) (abs_moebius_le_one d)).trans ?_
        have hM_nn : 0 ≤ ((u : ℝ) / (d : ℝ)) * (2 * Real.exp (-0.04 * (L : ℝ) ^ κ)) + (2 : ℝ) ^ e * (r_odd : ℝ) := by positivity
        have hlog_le : Real.log ((max (u / d) 1 : ℕ) : ℝ) ≤ (L : ℝ) := by
          have h1 : max (u / d) 1 ≤ 2 ^ L := max_le ((Nat.div_le_self u d).trans hu_le_2L) (Nat.one_le_pow _ _ (by norm_num))
          have h2 : Real.log ((max (u / d) 1 : ℕ) : ℝ) ≤ Real.log ((2 ^ L : ℕ) : ℝ) :=
            Real.log_le_log (by exact_mod_cast (show 0 < max (u / d) 1 by omega)) (by exact_mod_cast h1)
          have h3 : Real.log ((2 ^ L : ℕ) : ℝ) = (L : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
          have hlog2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.le).trans (by norm_num)
          nlinarith
        refine (partial_summation_log (u / d) (fun k => g (d * k)) hM_nn (fun v hv => ?_)).trans ?_
        · refine (hTypeI_inner d v).trans ?_
          have hv_le : (v : ℝ) ≤ (u : ℝ) / (d : ℝ) := by
            have h1 : v ≤ u / d := (mem_Icc.1 hv).2
            have hd_pos : 0 < d := (mem_Icc.1 hd_mem).1
            rw [le_div_iff₀ (by exact_mod_cast hd_pos)]
            exact_mod_cast (Nat.le_div_iff_mul_le hd_pos).1 h1
          gcongr
        · gcongr
      have hharm : ∑ d ∈ Icc 1 U, (1 / (d : ℝ)) ≤ (L : ℝ) := by
        refine (harmonic_sum_Icc_le U).trans ?_
        rw [max_eq_left hU1]
        have h1 : Real.log (U : ℝ) ≤ (L : ℝ) * Real.log 2 := by
          have : U ≤ 2 ^ L := hUu.trans hu_le_2L
          calc Real.log (U : ℝ) ≤ Real.log ((2 ^ L : ℕ) : ℝ) := Real.log_le_log (by exact_mod_cast hU1) (by exact_mod_cast this)
            _ = (L : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        have hlog2 : Real.log 2 ≤ 0.7 := (Real.log_two_lt_d9.le).trans (by norm_num)
        have h2 : (L : ℝ) * Real.log 2 ≤ (L : ℝ) * 0.7 := mul_le_mul_of_nonneg_left hlog2 hL_pos.le
        have hL200' : (200 : ℝ) ≤ L := by exact_mod_cast hL200
        linarith only [h1, h2, hL200']
      calc ‖∑ d ∈ Icc 1 U, _‖
          ≤ ∑ d ∈ Icc 1 U, (2 * (L : ℝ) * (((u : ℝ) / (d : ℝ)) * (2 * Real.exp (-0.04 * (L : ℝ) ^ κ)) + (2 : ℝ) ^ e * (r_odd : ℝ))) :=
            (norm_sum_le _ _).trans (sum_le_sum hper)
        _ = 4 * (L : ℝ) * (u : ℝ) * Real.exp (-0.04 * (L : ℝ) ^ κ) * (∑ d ∈ Icc 1 U, (1 / (d : ℝ))) +
            2 * (L : ℝ) * ((U : ℝ) * ((2 : ℝ) ^ e * (r_odd : ℝ))) := by
            have hUsum : (U : ℝ) * ((2 : ℝ) ^ e * (r_odd : ℝ)) = ∑ _d ∈ Icc 1 U, ((2 : ℝ) ^ e * (r_odd : ℝ)) := by
              rw [sum_const, Nat.card_Icc]; simp
            rw [hUsum, mul_sum, mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro d _; ring
        _ ≤ 4 * (L : ℝ) * (2 : ℝ) ^ L * Real.exp (-0.004 * (L : ℝ) ^ κ) * (L : ℝ) +
            2 * (L : ℝ) * ((2 : ℝ) ^ L * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
            have huR : (u : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hu_le_2L
            have hexp_le : Real.exp (-0.04 * (L : ℝ) ^ κ) ≤ Real.exp (-0.004 * (L : ℝ) ^ κ) :=
              Real.exp_le_exp.2 (by linarith)
            have hU_tail : (U : ℝ) * ((2 : ℝ) ^ e * (r_odd : ℝ)) ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ (-(0.02 : ℝ) * L) := by
              have hU_U2 : (U : ℝ) ≤ ((U ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_self_pow (by norm_num) U
              calc (U : ℝ) * ((2 : ℝ) ^ e * (r_odd : ℝ))
                  ≤ ((U ^ 2 : ℕ) : ℝ) * ((2 : ℝ) ^ e * (r_odd : ℝ)) := mul_le_mul_of_nonneg_right hU_U2 (by positivity)
                _ = (2 : ℝ) ^ e * (r_odd : ℝ) * ((U ^ 2 : ℕ) : ℝ) := by ring
                _ ≤ _ := htail_bd
            gcongr
        _ ≤ 10 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
            have hL1 : (L : ℝ) ≤ (L : ℝ) ^ 3 := by
              calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
                _ ≤ (L : ℝ) ^ 3 := pow_le_pow_right₀ hL1' (by norm_num)
            have hL2 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 3 := pow_le_pow_right₀ hL1' (by norm_num)
            nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ L * Real.exp (-0.004 * (L : ℝ) ^ κ) by positivity,
                       show (0 : ℝ) ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ (-(0.02 : ℝ) * L) by positivity]
    -- Bound Piece 3 + Piece 4 (`d ∈ Icc 1 (U^2)`, `cGF d`)
    have hP34 : ‖∑ d ∈ Icc 1 U, (cGF d : ℂ) * ∑ k ∈ Icc 1 (u / d), g (d * k)‖ +
        ‖∑ d ∈ Ioc U (U ^ 2), (cGF d : ℂ) * ∑ k ∈ Icc 1 (u / d), g (d * k)‖ ≤
        10 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
      have hsub_bd : ∀ S : Finset ℕ, S ⊆ Icc 1 (U ^ 2) →
          ‖∑ d ∈ S, (cGF d : ℂ) * ∑ k ∈ Icc 1 (u / d), g (d * k)‖ ≤
          5 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
        intro S hS
        have hharm2 : ∑ d ∈ Icc 1 (U ^ 2), (1 / (d : ℝ)) ≤ (L : ℝ) := by
          refine (harmonic_sum_Icc_le (U ^ 2)).trans ?_
          rw [max_eq_left (Nat.one_le_pow 2 U hU1)]
          have h1 : Real.log ((U ^ 2 : ℕ) : ℝ) ≤ (L : ℝ) * Real.log 2 := by
            calc Real.log ((U ^ 2 : ℕ) : ℝ) ≤ Real.log ((2 ^ L : ℕ) : ℝ) :=
                  Real.log_le_log (by exact_mod_cast (show 0 < U ^ 2 by positivity)) (by exact_mod_cast hU2_le_2L)
              _ = (L : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
          have hlog2 : Real.log 2 ≤ 0.7 := (Real.log_two_lt_d9.le).trans (by norm_num)
          have h2 : (L : ℝ) * Real.log 2 ≤ (L : ℝ) * 0.7 := mul_le_mul_of_nonneg_left hlog2 hL_pos.le
          have hL200' : (200 : ℝ) ≤ L := by exact_mod_cast hL200
          linarith only [h1, h2, hL200']
        calc ‖∑ d ∈ S, (cGF d : ℂ) * ∑ k ∈ Icc 1 (u / d), g (d * k)‖
            ≤ ∑ d ∈ S, (L : ℝ) * (((u : ℝ) / (d : ℝ)) * (2 * Real.exp (-0.04 * (L : ℝ) ^ κ)) + (2 : ℝ) ^ e * (r_odd : ℝ)) := by
              refine (norm_sum_le _ _).trans (sum_le_sum fun d hdS => ?_)
              have hd1 : 1 ≤ d := (mem_Icc.1 (hS hdS)).1
              have hd_le : d ≤ 2 ^ L := (mem_Icc.1 (hS hdS)).2.trans hU2_le_2L
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              have hc : |cGF d| ≤ (L : ℝ) := abs_cGF_le_L hd_le
              have hi : ‖∑ k ∈ Icc 1 (u / d), g (d * k)‖ ≤
                  ((u : ℝ) / (d : ℝ)) * (2 * Real.exp (-0.04 * (L : ℝ) ^ κ)) + (2 : ℝ) ^ e * (r_odd : ℝ) := by
                refine (hTypeI_inner d (u / d)).trans ?_
                have hdiv_le : ((u / d : ℕ) : ℝ) ≤ (u : ℝ) / (d : ℝ) := by
                  rw [le_div_iff₀ (by exact_mod_cast (show 0 < d by omega))]
                  exact_mod_cast Nat.div_mul_le_self u d
                gcongr
              exact mul_le_mul hc hi (norm_nonneg _) hL_pos.le
          _ ≤ ∑ d ∈ Icc 1 (U ^ 2), (L : ℝ) * (((u : ℝ) / (d : ℝ)) * (2 * Real.exp (-0.04 * (L : ℝ) ^ κ)) + (2 : ℝ) ^ e * (r_odd : ℝ)) :=
              sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => by positivity
          _ = 2 * (L : ℝ) * (u : ℝ) * Real.exp (-0.04 * (L : ℝ) ^ κ) * (∑ d ∈ Icc 1 (U ^ 2), (1 / (d : ℝ))) +
              (L : ℝ) * ((2 : ℝ) ^ e * (r_odd : ℝ) * ((U ^ 2 : ℕ) : ℝ)) := by
              have hcard : ((Icc 1 (U ^ 2)).card : ℝ) = ((U ^ 2 : ℕ) : ℝ) := by
                rw [Nat.card_Icc]; simp
              calc _ = ∑ d ∈ Icc 1 (U ^ 2), (2 * (L : ℝ) * (u : ℝ) * Real.exp (-0.04 * (L : ℝ) ^ κ) * (1 / (d : ℝ))) +
                       ∑ _d ∈ Icc 1 (U ^ 2), ((L : ℝ) * ((2 : ℝ) ^ e * (r_odd : ℝ))) := by
                      rw [← sum_add_distrib]; apply sum_congr rfl; intro d _; ring
                _ = _ := by rw [← mul_sum, sum_const, nsmul_eq_mul, hcard]; ring
          _ ≤ 2 * (L : ℝ) * (2 : ℝ) ^ L * Real.exp (-0.004 * (L : ℝ) ^ κ) * (L : ℝ) +
              (L : ℝ) * ((2 : ℝ) ^ L * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
              have huR : (u : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hu_le_2L
              have hexp_le : Real.exp (-0.04 * (L : ℝ) ^ κ) ≤ Real.exp (-0.004 * (L : ℝ) ^ κ) :=
                Real.exp_le_exp.2 (by linarith)
              gcongr
          _ ≤ 5 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
              have hL1 : (L : ℝ) ≤ (L : ℝ) ^ 3 := by
                calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
                  _ ≤ (L : ℝ) ^ 3 := pow_le_pow_right₀ hL1' (by norm_num)
              have hL2 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 3 := pow_le_pow_right₀ hL1' (by norm_num)
              nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ L * Real.exp (-0.004 * (L : ℝ) ^ κ) by positivity,
                         show (0 : ℝ) ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ (-(0.02 : ℝ) * L) by positivity]
      have h3 := hsub_bd (Icc 1 U) (fun d hd => mem_Icc.2 ⟨(mem_Icc.1 hd).1, (mem_Icc.1 hd).2.trans (Nat.le_self_pow (by norm_num) U)⟩)
      have h4 := hsub_bd (Ioc U (U ^ 2)) (fun d hd => mem_Icc.2 ⟨by have := (mem_Ioc.1 hd).1; omega, (mem_Ioc.1 hd).2⟩)
      linarith
    -- Bound Piece 5 (Type II: `a ∈ Ioc U u`, `b ∈ Ioc U u`, `a * b ≤ u`)
    have hP5 : ‖∑ a ∈ Ioc U u, (apr a : ℂ) *
          ∑ b ∈ (Ioc U u).filter (fun b => a * b ≤ u), (Λ b : ℂ) * g (a * b)‖ ≤
        400 * (2 : ℝ) ^ L * (L : ℝ) ^ 7 *
          ((R : ℝ) ^ 6 * Real.exp (-0.004 * (L : ℝ) ^ κ) + 1 / (R : ℝ) ^ 4 + (R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
      -- Extend `Ioc U u` to `Ioc (2 ^ uL) (2 ^ L)` with indicator `a ≤ u`, `b ≤ u`, then dyadic split!
      have huL_le_L : uL ≤ L := by omega
      have hsplit_ab : ∑ a ∈ Ioc U u, (apr a : ℂ) *
            ∑ b ∈ (Ioc U u).filter (fun b => a * b ≤ u), (Λ b : ℂ) * g (a * b) =
          ∑ μ ∈ Icc (uL + 1) L, ∑ ν ∈ Icc (uL + 1) L,
            ∑ a ∈ (Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1))).filter Odd,
              ∑ b ∈ ((Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1))).filter Odd).filter (fun b => a * b ≤ u),
                (apr a : ℂ) * (Λ b : ℂ) * F (a * b) * eC ((c₂ : ℝ) * ((a * b : ℕ) : ℝ) / r_odd) := by
        have hI_eq : ∑ a ∈ Ioc U u, (apr a : ℂ) *
              ∑ b ∈ (Ioc U u).filter (fun b => a * b ≤ u), (Λ b : ℂ) * g (a * b) =
            ∑ a ∈ Ioc (2 ^ uL) (2 ^ L), ∑ b ∈ Ioc (2 ^ uL) (2 ^ L),
              if a * b ≤ u then (apr a : ℂ) * ((Λ b : ℂ) * g (a * b)) else 0 := by
          have h1 : ∀ a ∈ Ioc U u, (apr a : ℂ) * ∑ b ∈ (Ioc U u).filter (fun b => a * b ≤ u), (Λ b : ℂ) * g (a * b) =
              ∑ b ∈ Ioc (2 ^ uL) (2 ^ L), if a * b ≤ u then (apr a : ℂ) * ((Λ b : ℂ) * g (a * b)) else 0 := by
            intro a ha
            rw [mul_sum, sum_filter]
            refine sum_subset (Ioc_subset_Ioc_right hu_le_2L) ?_
            intro b hb hnot
            have ha1 : 1 ≤ a := by have := (mem_Ioc.1 ha).1; omega
            have hbu : u < b := by
              have h1' := (mem_Ioc.1 hb).1
              by_contra hle; exact hnot (mem_Ioc.2 ⟨h1', by omega⟩)
            have hgt : ¬ a * b ≤ u := by nlinarith
            rw [if_neg hgt]
          rw [sum_congr rfl h1]
          refine sum_subset (Ioc_subset_Ioc_right hu_le_2L) ?_
          intro a ha hnot
          have hau : u < a := by
            have h1' := (mem_Ioc.1 ha).1
            by_contra hle; exact hnot (mem_Ioc.2 ⟨h1', by omega⟩)
          apply sum_eq_zero; intro b hb
          have hb1 : 1 ≤ b := by have := (mem_Ioc.1 hb).1; omega
          have hgt : ¬ a * b ≤ u := by nlinarith
          rw [if_neg hgt]
        rw [hI_eq, sum_Ioc_dyadic uL L huL_le_L]
        apply sum_congr rfl; intro μ hμ
        have hinner_dyad : ∀ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)),
            ∑ b ∈ Ioc (2 ^ uL) (2 ^ L), (if a * b ≤ u then (apr a : ℂ) * ((Λ b : ℂ) * g (a * b)) else 0) =
            ∑ ν ∈ Icc (uL + 1) L, ∑ b ∈ Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1)),
              if a * b ≤ u then (apr a : ℂ) * ((Λ b : ℂ) * g (a * b)) else 0 := by
          intro a _
          exact sum_Ioc_dyadic uL L huL_le_L _
        rw [sum_congr rfl hinner_dyad, sum_comm]
        apply sum_congr rfl; intro ν _
        rw [sum_filter]
        apply sum_congr rfl; intro a _
        by_cases ha : Odd a
        · rw [if_pos ha, sum_filter, sum_filter]
          apply sum_congr rfl; intro b _
          by_cases hb : Odd b
          · rw [if_pos hb]; split_ifs
            · simp only [g, if_pos (ha.mul hb)]; ring
            · rfl
          · rw [if_neg hb]; split_ifs
            · simp only [g, if_neg (fun h => hb (Nat.odd_mul.1 h).2)]; ring
            · rfl
        · rw [if_neg ha]; apply sum_eq_zero; intro b _
          split_ifs
          · simp only [g, if_neg (fun h => ha (Nat.odd_mul.1 h).1)]; ring
          · rfl
      rw [hsplit_ab]
      -- Bound each dyadic box `(μ, ν)` by `400 * 2^L * L^5 * (...)`
      have hbox : ∀ μ ∈ Icc (uL + 1) L, ∀ ν ∈ Icc (uL + 1) L,
          ‖∑ a ∈ (Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1))).filter Odd,
            ∑ b ∈ ((Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1))).filter Odd).filter (fun b => a * b ≤ u),
              (apr a : ℂ) * (Λ b : ℂ) * F (a * b) * eC ((c₂ : ℝ) * ((a * b : ℕ) : ℝ) / r_odd)‖ ≤
          400 * (2 : ℝ) ^ L * (L : ℝ) ^ 5 *
            ((R : ℝ) ^ 6 * Real.exp (-0.004 * (L : ℝ) ^ κ) + 1 / (R : ℝ) ^ 4 + (R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
        intro μ hμ ν hν
        set A := 2 ^ (μ - 1)
        set B := 2 ^ (ν - 1)
        have hμ1 : 1 ≤ μ := by have := (mem_Icc.1 hμ).1; omega
        have hν1 : 1 ≤ ν := by have := (mem_Icc.1 hν).1; omega
        have hμL : μ ≤ L := (mem_Icc.1 hμ).2
        have hνL : ν ≤ L := (mem_Icc.1 hν).2
        have hA_ge_U : U ≤ A := Nat.pow_le_pow_right (by norm_num) (by have := (mem_Icc.1 hμ).1; omega)
        have hB_ge_U : U ≤ B := Nat.pow_le_pow_right (by norm_num) (by have := (mem_Icc.1 hν).1; omega)
        -- If `u < A * B`, the sum is empty (0)!
        by_cases hAB_gt : u < A * B
        · have hz : ∀ a ∈ (Ioc A (2 * A)).filter Odd,
              ∑ b ∈ ((Ioc B (2 * B)).filter Odd).filter (fun b => a * b ≤ u),
                (apr a : ℂ) * (Λ b : ℂ) * F (a * b) * eC ((c₂ : ℝ) * ((a * b : ℕ) : ℝ) / r_odd) = 0 := by
            intro a ha
            apply sum_eq_zero; intro b hb
            have h1 : A < a := (mem_Ioc.1 (mem_filter.1 ha).1).1
            have h2 : B < b := (mem_Ioc.1 (mem_filter.1 (mem_filter.1 hb).1).1).1
            have h3 : a * b ≤ u := (mem_filter.1 hb).2
            have : A * B < a * b := Nat.mul_lt_mul'' h1 h2
            omega
          rw [sum_eq_zero hz, norm_zero]; positivity
        push Not at hAB_gt
        have hAB_le_2L : (A : ℝ) * (B : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hAB_gt.trans hu_le_2L
        -- L2 bounds on `apr` and `Λ`
        have hL2_α : ∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ^ 2 ≤ (A : ℝ) * (L : ℝ) ^ 3 := by
          calc ∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ^ 2
              ≤ ∑ a ∈ Ioc A (2 * A), ((tauk 2 a : ℝ)) ^ 2 := by
                apply sum_le_sum; intro a _
                rw [Complex.norm_real, Real.norm_eq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (abs_apr_le_tauk2 U a) 2
            _ ≤ (A : ℝ) * (L : ℝ) ^ 3 := sum_tau_sq_Ioc_le hL200 hμ1 hμL
        have hL2_β : ∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 2 ≤ 2 * (B : ℝ) * (L : ℝ) := by
          calc ∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 2
              = ∑ b ∈ Ioc B (2 * B), (Λ b : ℝ) ^ 2 := by
                apply sum_congr rfl; intro b _
                rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            _ ≤ 2 * (B : ℝ) * (L : ℝ) := sum_vonMangoldt_sq_Ioc_le hν1 hνL hL200
        have hL1_α : ∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ≤ (A : ℝ) * (L : ℝ) ^ 2 := by
          have hCS := sum_mul_sq_le_sq_mul_sq (Ioc A (2 * A)) (fun _ => (1 : ℝ)) (fun a => ‖(apr a : ℂ)‖)
          simp only [one_mul, one_pow, sum_const, Nat.card_Ioc, show 2 * A - A = A by omega, nsmul_eq_mul, mul_one] at hCS
          have hsq : (∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖) ^ 2 ≤ ((A : ℝ) * (L : ℝ) ^ 2) ^ 2 := by
            have hL34 : (L : ℝ) ^ 3 ≤ (L : ℝ) ^ 4 := pow_le_pow_right₀ hL1' (by norm_num)
            calc (∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖) ^ 2
                ≤ (A : ℝ) * ((A : ℝ) * (L : ℝ) ^ 3) := hCS.trans (mul_le_mul_of_nonneg_left hL2_α (Nat.cast_nonneg A))
              _ ≤ (A : ℝ) * ((A : ℝ) * (L : ℝ) ^ 4) := by gcongr
              _ = ((A : ℝ) * (L : ℝ) ^ 2) ^ 2 := by ring
          nlinarith [sum_nonneg (s := Ioc A (2 * A)) (f := fun a => ‖(apr a : ℂ)‖) fun _ _ => norm_nonneg _,
                     show (0 : ℝ) ≤ (A : ℝ) * (L : ℝ) ^ 2 by positivity]
        -- If `A * B ≤ 2^(0.9 * L)`: trivial bound!
        by_cases hAB_small : (A : ℝ) * (B : ℝ) ≤ (2 : ℝ) ^ ((0.9 : ℝ) * L)
        · have htriv : ‖∑ a ∈ (Ioc A (2 * A)).filter Odd,
              ∑ b ∈ ((Ioc B (2 * B)).filter Odd).filter (fun b => a * b ≤ u),
                (apr a : ℂ) * (Λ b : ℂ) * F (a * b) * eC ((c₂ : ℝ) * ((a * b : ℕ) : ℝ) / r_odd)‖ ≤
              (A : ℝ) * (L : ℝ) ^ 2 * ((B : ℝ) * (L : ℝ)) := by
            calc _ ≤ ∑ a ∈ (Ioc A (2 * A)).filter Odd,
                  ∑ b ∈ ((Ioc B (2 * B)).filter Odd).filter (fun b => a * b ≤ u),
                    ‖(apr a : ℂ)‖ * (L : ℝ) := by
                  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => (norm_sum_le _ _).trans (sum_le_sum fun b hb => ?_))
                  have hb_le : b ≤ 2 ^ L := by
                    have h1 : b ≤ 2 * B := (mem_Ioc.1 (mem_filter.1 (mem_filter.1 hb).1).1).2
                    have h2 : 2 * B = 2 ^ ν := by simp only [B]; rw [← pow_succ', show ν - 1 + 1 = ν by omega]
                    exact (h1.trans h2.le).trans (Nat.pow_le_pow_right (by norm_num) hνL)
                  simp only [F, norm_mul, D8RowResidual2.norm_Hbot, norm_eC, mul_one]
                  have hΛb : ‖(Λ b : ℂ)‖ ≤ (L : ℝ) := by
                    rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
                    exact vonMangoldt_le_L hb_le
                  exact mul_le_mul_of_nonneg_left hΛb (norm_nonneg _)
              _ ≤ ∑ a ∈ Ioc A (2 * A), ∑ _b ∈ Ioc B (2 * B), (‖(apr a : ℂ)‖ * (L : ℝ)) := by
                  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sum_nonneg fun _ _ => by positivity).trans ?_
                  apply sum_le_sum; intro a _
                  exact sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (filter_subset _ _)) fun _ _ _ => by positivity
              _ = (∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖) * ((B : ℝ) * (L : ℝ)) := by
                  simp_rw [sum_const, Nat.card_Ioc, show 2 * B - B = B by omega, nsmul_eq_mul]
                  rw [sum_mul]; apply sum_congr rfl; intro a _; ring
              _ ≤ (A : ℝ) * (L : ℝ) ^ 2 * ((B : ℝ) * (L : ℝ)) :=
                  mul_le_mul_of_nonneg_right hL1_α (by positivity)
          refine htriv.trans ?_
          have h09_le : (2 : ℝ) ^ ((0.9 : ℝ) * L) ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ (-(0.02 : ℝ) * L) := by
            rw [← Real.rpow_natCast 2 L, ← Real.rpow_add (by norm_num)]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          have hL35 : (L : ℝ) ^ 3 ≤ (L : ℝ) ^ 5 := pow_le_pow_right₀ hL1' (by norm_num)
          have h1R6 : (1 : ℝ) ≤ (R : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hR1)
          have hstep : (A : ℝ) * (L : ℝ) ^ 2 * ((B : ℝ) * (L : ℝ)) ≤
              (2 : ℝ) ^ L * (L : ℝ) ^ 5 * ((R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
            calc (A : ℝ) * (L : ℝ) ^ 2 * ((B : ℝ) * (L : ℝ))
                = ((A : ℝ) * (B : ℝ)) * (L : ℝ) ^ 3 := by ring
              _ ≤ ((2 : ℝ) ^ L * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) * (L : ℝ) ^ 5 :=
                  mul_le_mul (hAB_small.trans h09_le) hL35 (by positivity) (by positivity)
              _ = (2 : ℝ) ^ L * (L : ℝ) ^ 5 * (1 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by ring
              _ ≤ (2 : ℝ) ^ L * (L : ℝ) ^ 5 * ((R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by gcongr
          refine hstep.trans ?_
          have hnn1 : 0 ≤ (R : ℝ) ^ 6 * Real.exp (-0.004 * (L : ℝ) ^ κ) := by positivity
          have hnn2 : 0 ≤ 1 / (R : ℝ) ^ 4 := by positivity
          have hnn3 : 0 ≤ (R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L) := by positivity
          nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ L * (L : ℝ) ^ 5 by positivity]
        -- Main case: `2^(0.9 * L) < A * B ≤ 2^L`! Apply `typeII_hyperbola_bound` with `D = R^4`!
        push Not at hAB_small
        set D := R ^ 4
        have hD1 : 1 ≤ D := Nat.one_le_pow _ _ hR1
        have hβ_le_L : ∀ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ≤ (L : ℝ) := by
          intro b hb
          have hb_le : b ≤ 2 ^ L := by
            have h1 : b ≤ 2 * B := (mem_Ioc.1 hb).2
            have h2 : 2 * B = 2 ^ ν := by simp only [B]; rw [← pow_succ', show ν - 1 + 1 = ν by omega]
            exact (h1.trans h2.le).trans (Nat.pow_le_pow_right (by norm_num) hνL)
          rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact vonMangoldt_le_L hb_le
        have hhyp := typeII_hyperbola_bound (n := n) (L := L) (t := t) (e := e) (K₀ := K₀)
          (A := A) (B := B) (u := u) (D := D) (r_odd := r_odd) (c₁ := c₁) (c₂ := c₂)
          ht_pos htL hte he2t hK0_3 hK0_t hc₁_odd hD1 hrodd1
          (fun m => (apr m : ℂ)) (fun b => (Λ b : ℂ)) hL_pos.le hβ_le_L
        refine hhyp.trans ?_
        -- Bound the conductor sum `∑_{k=0}^e Mk * √((A + 2^k)(B + 2^k))`
        have hmin_ge : (2 : ℝ) ^ ((0.24 : ℝ) * L) ≤ min (A : ℝ) (B : ℝ) := by
          have hU_ge : (2 : ℝ) ^ ((0.24 : ℝ) * L) ≤ (U : ℝ) := by
            simp only [U, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have h1 : L ≤ 4 * uL + 3 := by omega
            have h2 : (L : ℝ) ≤ 4 * (uL : ℝ) + 3 := by exact_mod_cast h1
            have hL200' : (200 : ℝ) ≤ L := by exact_mod_cast hL200
            linarith only [h2, hL200']
          exact le_min (hU_ge.trans (by exact_mod_cast hA_ge_U)) (hU_ge.trans (by exact_mod_cast hB_ge_U))
        have hmax_ge : (2 : ℝ) ^ ((0.45 : ℝ) * L) ≤ max (A : ℝ) (B : ℝ) := by
          have hsq : ((2 : ℝ) ^ ((0.45 : ℝ) * L)) ^ 2 ≤ (max (A : ℝ) (B : ℝ)) ^ 2 := by
            have h1 : ((2 : ℝ) ^ ((0.45 : ℝ) * L)) ^ 2 = (2 : ℝ) ^ ((0.9 : ℝ) * L) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
            rw [h1]
            have h2 : (A : ℝ) * (B : ℝ) ≤ (max (A : ℝ) (B : ℝ)) ^ 2 := by
              rw [sq]; exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (Nat.cast_nonneg B) (le_trans (Nat.cast_nonneg A) (le_max_left _ _))
            linarith
          nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ ((0.45 : ℝ) * L) by positivity,
                     show (0 : ℝ) ≤ max (A : ℝ) (B : ℝ) by positivity]
        have h2e_le_max : ∀ k ≤ e, (2 : ℝ) ^ k ≤ max (A : ℝ) (B : ℝ) := by
          intro k hk
          calc (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
            _ ≤ (2 : ℝ) ^ ((0.45 : ℝ) * L) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
                have : (k : ℝ) ≤ (e : ℝ) := by exact_mod_cast hk
                linarith)
            _ ≤ max (A : ℝ) (B : ℝ) := hmax_ge
        have hAB_sym : ∀ k ≤ e, Real.sqrt (((A : ℝ) + (2 : ℝ) ^ k) * ((B : ℝ) + (2 : ℝ) ^ k)) ≤
            Real.sqrt 2 * (Real.sqrt ((A : ℝ) * (B : ℝ)) + (2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (max (A : ℝ) (B : ℝ))) := by
          intro k hk
          have hprod : ((A : ℝ) + (2 : ℝ) ^ k) * ((B : ℝ) + (2 : ℝ) ^ k) =
              (min (A : ℝ) (B : ℝ) + (2 : ℝ) ^ k) * (max (A : ℝ) (B : ℝ) + (2 : ℝ) ^ k) := by
            rcases le_total (A : ℝ) (B : ℝ) with hle | hle
            · rw [min_eq_left hle, max_eq_right hle]
            · rw [min_eq_right hle, max_eq_left hle, mul_comm]
          have hmax2 : max (A : ℝ) (B : ℝ) + (2 : ℝ) ^ k ≤ 2 * max (A : ℝ) (B : ℝ) := by linarith [h2e_le_max k hk]
          have hminmax : min (A : ℝ) (B : ℝ) * max (A : ℝ) (B : ℝ) = (A : ℝ) * (B : ℝ) := min_mul_max _ _
          have hsq : ((A : ℝ) + (2 : ℝ) ^ k) * ((B : ℝ) + (2 : ℝ) ^ k) ≤
              (Real.sqrt 2 * (Real.sqrt ((A : ℝ) * (B : ℝ)) + (2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (max (A : ℝ) (B : ℝ)))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]
            have h1 : (Real.sqrt ((A : ℝ) * (B : ℝ)) + (2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (max (A : ℝ) (B : ℝ))) ^ 2 ≥
                (A : ℝ) * (B : ℝ) + (2 : ℝ) ^ k * max (A : ℝ) (B : ℝ) := by
              have h2k : ((2 : ℝ) ^ ((k : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ k := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show ((k : ℝ) / 2) * (2 : ℕ) = (k : ℝ) by push_cast; ring, Real.rpow_natCast]
              have hsq1 : (Real.sqrt ((A : ℝ) * (B : ℝ))) ^ 2 = (A : ℝ) * (B : ℝ) := Real.sq_sqrt (by positivity)
              have hsq2 : (Real.sqrt (max (A : ℝ) (B : ℝ))) ^ 2 = max (A : ℝ) (B : ℝ) := Real.sq_sqrt (by positivity)
              have hcross : 0 ≤ 2 * Real.sqrt ((A : ℝ) * (B : ℝ)) * ((2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (max (A : ℝ) (B : ℝ))) := by positivity
              calc (Real.sqrt ((A : ℝ) * (B : ℝ)) + (2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (max (A : ℝ) (B : ℝ))) ^ 2
                  = (Real.sqrt ((A : ℝ) * (B : ℝ))) ^ 2 +
                    2 * Real.sqrt ((A : ℝ) * (B : ℝ)) * ((2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (max (A : ℝ) (B : ℝ))) +
                    ((2 : ℝ) ^ ((k : ℝ) / 2)) ^ 2 * (Real.sqrt (max (A : ℝ) (B : ℝ))) ^ 2 := by ring
                _ = (A : ℝ) * (B : ℝ) +
                    2 * Real.sqrt ((A : ℝ) * (B : ℝ)) * ((2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (max (A : ℝ) (B : ℝ))) +
                    (2 : ℝ) ^ k * max (A : ℝ) (B : ℝ) := by rw [hsq1, h2k, hsq2]
                _ ≥ (A : ℝ) * (B : ℝ) + (2 : ℝ) ^ k * max (A : ℝ) (B : ℝ) := by linarith only [hcross]
            calc ((A : ℝ) + (2 : ℝ) ^ k) * ((B : ℝ) + (2 : ℝ) ^ k)
                = (min (A : ℝ) (B : ℝ) + (2 : ℝ) ^ k) * (max (A : ℝ) (B : ℝ) + (2 : ℝ) ^ k) := hprod
              _ ≤ (min (A : ℝ) (B : ℝ) + (2 : ℝ) ^ k) * (2 * max (A : ℝ) (B : ℝ)) :=
                  mul_le_mul_of_nonneg_left hmax2 (by positivity)
              _ = 2 * (min (A : ℝ) (B : ℝ) * max (A : ℝ) (B : ℝ) + (2 : ℝ) ^ k * max (A : ℝ) (B : ℝ)) := by ring
              _ = 2 * ((A : ℝ) * (B : ℝ) + (2 : ℝ) ^ k * max (A : ℝ) (B : ℝ)) := by rw [hminmax]
              _ ≤ 2 * (Real.sqrt ((A : ℝ) * (B : ℝ)) + (2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (max (A : ℝ) (B : ℝ))) ^ 2 := by linarith
          calc Real.sqrt (((A : ℝ) + (2 : ℝ) ^ k) * ((B : ℝ) + (2 : ℝ) ^ k))
              ≤ Real.sqrt ((Real.sqrt 2 * (Real.sqrt ((A : ℝ) * (B : ℝ)) + (2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (max (A : ℝ) (B : ℝ)))) ^ 2) :=
                Real.sqrt_le_sqrt hsq
            _ = _ := Real.sqrt_sq (by positivity)
        -- Bound each shell `k ∈ range (e + 1)`
        have hshell_bd : ∀ k ∈ range (e + 1),
            (if k ≤ K₀ then
              (if t < e then 0 else (2 : ℝ) ^ (((k + 3 : ℕ) : ℝ) / 2) * (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3))
            else
              2 * Real.sqrt 2 * (2 : ℝ) ^ (-((k / 2 : ℕ) : ℝ) / 2)) *
            Real.sqrt (((A : ℝ) + (2 : ℝ) ^ k) * ((B : ℝ) + (2 : ℝ) ^ k)) ≤
            100 * Real.sqrt ((A : ℝ) * (B : ℝ)) * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
          intro k hk
          have hke : k ≤ e := Nat.lt_succ_iff.1 (mem_range.1 hk)
          by_cases hkK : k ≤ K₀
          · rw [if_pos hkK]
            -- For `k ≤ K₀`, `2^k ≤ 2^(0.24 L) ≤ min A B`, so `√((A+2^k)(B+2^k)) ≤ 2 * √(A*B)`
            have h2k_le_min : (2 : ℝ) ^ k ≤ min (A : ℝ) (B : ℝ) := by
              have h1 : (k : ℝ) ≤ (0.24 : ℝ) * L := by
                have hk1 : (k : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hkK
                have hLκ_le : (L : ℝ) ^ κ ≤ (L : ℝ) := by
                  calc (L : ℝ) ^ κ ≤ (L : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1' (by linarith)
                    _ = (L : ℝ) := Real.rpow_one _
                linarith
              calc (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
                _ ≤ (2 : ℝ) ^ ((0.24 : ℝ) * L) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
                _ ≤ min (A : ℝ) (B : ℝ) := hmin_ge
            have hsqrt_2 : Real.sqrt (((A : ℝ) + (2 : ℝ) ^ k) * ((B : ℝ) + (2 : ℝ) ^ k)) ≤ 2 * Real.sqrt ((A : ℝ) * (B : ℝ)) := by
              have hA2 : (A : ℝ) + (2 : ℝ) ^ k ≤ 2 * (A : ℝ) := by linarith [h2k_le_min.trans (min_le_left _ _)]
              have hB2 : (B : ℝ) + (2 : ℝ) ^ k ≤ 2 * (B : ℝ) := by linarith [h2k_le_min.trans (min_le_right _ _)]
              calc Real.sqrt (((A : ℝ) + (2 : ℝ) ^ k) * ((B : ℝ) + (2 : ℝ) ^ k))
                  ≤ Real.sqrt ((2 * (A : ℝ)) * (2 * (B : ℝ))) :=
                    Real.sqrt_le_sqrt (mul_le_mul hA2 hB2 (by positivity) (by positivity))
                _ = Real.sqrt (4 * ((A : ℝ) * (B : ℝ))) := by congr 1; ring
                _ = 2 * Real.sqrt ((A : ℝ) * (B : ℝ)) := by rw [Real.sqrt_mul (by norm_num)]; norm_num
            split_ifs
            · rw [zero_mul]; positivity
            · -- `2^((k+3)/2) * (3/4)^(Tj/3) ≤ 2^((K0+3)/2) * 2 * exp(-0.04 L^κ) ≤ 16 * exp(-0.004 L^κ)`
              have h2k3 : (2 : ℝ) ^ (((k + 3 : ℕ) : ℝ) / 2) ≤ 4 * Real.exp (0.03 * (L : ℝ) ^ κ) := by
                have hk_le : ((k + 3 : ℕ) : ℝ) / 2 ≤ (L : ℝ) ^ κ / 40 + 2 := by
                  have : (k : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hkK
                  push_cast; linarith
                have hlog2 : Real.log 2 ≤ 0.7 := (Real.log_two_lt_d9.le).trans (by norm_num)
                calc (2 : ℝ) ^ (((k + 3 : ℕ) : ℝ) / 2)
                    ≤ (2 : ℝ) ^ ((L : ℝ) ^ κ / 40 + 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le
                  _ = 4 * (2 : ℝ) ^ ((L : ℝ) ^ κ / 40) := by rw [Real.rpow_add (by norm_num)]; norm_num; ring
                  _ = 4 * Real.exp (Real.log 2 * ((L : ℝ) ^ κ / 40)) := by rw [Real.rpow_def_of_pos (by norm_num)]
                  _ ≤ 4 * Real.exp (0.03 * (L : ℝ) ^ κ) := by
                      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
                        have h1 : Real.log 2 * ((L : ℝ) ^ κ / 40) ≤ 0.7 * ((L : ℝ) ^ κ / 40) :=
                          mul_le_mul_of_nonneg_right hlog2 (by positivity)
                        linarith only [h1, hLκ60])) (by norm_num)
              have hprod : (2 : ℝ) ^ (((k + 3 : ℕ) : ℝ) / 2) * (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3) ≤
                  8 * Real.exp (-0.004 * (L : ℝ) ^ κ) := by
                calc _ ≤ (4 * Real.exp (0.03 * (L : ℝ) ^ κ)) * (2 * Real.exp (-0.04 * (L : ℝ) ^ κ)) :=
                      mul_le_mul h2k3 h34_exp (by positivity) (by positivity)
                  _ = 8 * Real.exp (-0.01 * (L : ℝ) ^ κ) := by
                      rw [mul_mul_mul_comm, ← Real.exp_add, show (4 : ℝ) * 2 = 8 by norm_num]
                      congr 2; ring
                  _ ≤ 8 * Real.exp (-0.004 * (L : ℝ) ^ κ) :=
                      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith only [hLκ60])) (by norm_num)
              calc _ ≤ (8 * Real.exp (-0.004 * (L : ℝ) ^ κ)) * (2 * Real.sqrt ((A : ℝ) * (B : ℝ))) :=
                    mul_le_mul hprod hsqrt_2 (Real.sqrt_nonneg _) (by positivity)
                _ = 16 * Real.sqrt ((A : ℝ) * (B : ℝ)) * Real.exp (-0.004 * (L : ℝ) ^ κ) := by ring
                _ ≤ 100 * Real.sqrt ((A : ℝ) * (B : ℝ)) * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
                    have h1 : 0 ≤ Real.sqrt ((A : ℝ) * (B : ℝ)) * Real.exp (-0.004 * (L : ℝ) ^ κ) := by positivity
                    have h2 : 0 ≤ Real.sqrt ((A : ℝ) * (B : ℝ)) * (2 : ℝ) ^ (-(0.02 : ℝ) * L) := by positivity
                    linarith
          · rw [if_neg hkK]
            have hk_gt : K₀ < k := by omega
            have h2neg : (2 : ℝ) ^ (-((k / 2 : ℕ) : ℝ) / 2) ≤ 2 * (2 : ℝ) ^ (-(k : ℝ) / 4) := by
              have hdiv : (k : ℝ) / 2 - 1 ≤ ((k / 2 : ℕ) : ℝ) := by
                have h1 := Nat.div_add_mod k 2
                have h2 : k % 2 < 2 := Nat.mod_lt k (by norm_num)
                have h3 : (2 : ℝ) * ((k / 2 : ℕ) : ℝ) + ((k % 2 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast h1
                have h4 : ((k % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show k % 2 ≤ 1 by omega)
                linarith
              calc (2 : ℝ) ^ (-((k / 2 : ℕ) : ℝ) / 2)
                  ≤ (2 : ℝ) ^ (-((k : ℝ) / 2 - 1) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                _ = (2 : ℝ) ^ ((1 / 2 : ℝ) + (-(k : ℝ) / 4)) := by congr 1; ring
                _ = (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 4) := Real.rpow_add (by norm_num) _ _
                _ ≤ 2 * (2 : ℝ) ^ (-(k : ℝ) / 4) := by
                    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                    calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                      _ = 2 := Real.rpow_one 2
            -- Term 1: `2^(-k/4) ≤ exp(-0.004 * L^κ)` (since `k > K₀ > L^κ/20 - 1 ≥ L^κ/30`, `k/4 ≥ L^κ/120`, `ln 2 / 120 > 0.005`)
            have hT1 : (2 : ℝ) ^ (-(k : ℝ) / 4) ≤ Real.exp (-0.004 * (L : ℝ) ^ κ) := by
              have hkR : (L : ℝ) ^ κ / 30 ≤ (k : ℝ) := by
                have h1 : (K₀ : ℝ) < (k : ℝ) := by exact_mod_cast hk_gt
                linarith
              have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := le_trans (by norm_num) Real.log_two_gt_d9.le
              rw [Real.rpow_def_of_pos (by norm_num)]
              apply Real.exp_le_exp.2
              have h1 : 0.69 * ((k : ℝ) / 4) ≤ Real.log 2 * ((k : ℝ) / 4) :=
                mul_le_mul_of_nonneg_right hlog2 (by positivity)
              linarith only [h1, hkR, hLκ60]
            -- Term 2: `2^(k/4) * √(max A B) ≤ 2^(-0.02 * L) * √(A * B)` (since `k/4 ≤ 0.09 L`, `√(min A B) ≥ 2^(0.12 L)`)
            have hT2 : (2 : ℝ) ^ ((k : ℝ) / 4) * Real.sqrt (max (A : ℝ) (B : ℝ)) ≤
                (2 : ℝ) ^ (-(0.02 : ℝ) * L) * Real.sqrt ((A : ℝ) * (B : ℝ)) := by
              have hsqrt_min : (2 : ℝ) ^ ((0.12 : ℝ) * L) ≤ Real.sqrt (min (A : ℝ) (B : ℝ)) := by
                have hsq : ((2 : ℝ) ^ ((0.12 : ℝ) * L)) ^ 2 ≤ min (A : ℝ) (B : ℝ) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show (0.12 : ℝ) * L * (2 : ℕ) = (0.24 : ℝ) * L by push_cast; ring]
                  exact hmin_ge
                calc (2 : ℝ) ^ ((0.12 : ℝ) * L) = Real.sqrt (((2 : ℝ) ^ ((0.12 : ℝ) * L)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
                  _ ≤ Real.sqrt (min (A : ℝ) (B : ℝ)) := Real.sqrt_le_sqrt hsq
              have h2k4 : (2 : ℝ) ^ ((k : ℝ) / 4) ≤ (2 : ℝ) ^ ((0.09 : ℝ) * L) := by
                apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
                have : (k : ℝ) ≤ (e : ℝ) := by exact_mod_cast hke
                linarith
              have hsqrt_AB : Real.sqrt ((A : ℝ) * (B : ℝ)) = Real.sqrt (min (A : ℝ) (B : ℝ)) * Real.sqrt (max (A : ℝ) (B : ℝ)) := by
                rw [← Real.sqrt_mul (by positivity), min_mul_max]
              rw [hsqrt_AB, ← mul_assoc]
              apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
              calc (2 : ℝ) ^ ((k : ℝ) / 4) ≤ (2 : ℝ) ^ ((0.09 : ℝ) * L) := h2k4
                _ ≤ (2 : ℝ) ^ ((0.10 : ℝ) * L) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                _ = (2 : ℝ) ^ (-(0.02 : ℝ) * L) * (2 : ℝ) ^ ((0.12 : ℝ) * L) := by
                    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
                _ ≤ (2 : ℝ) ^ (-(0.02 : ℝ) * L) * Real.sqrt (min (A : ℝ) (B : ℝ)) := by gcongr
            have hcomb : (2 : ℝ) ^ (-(k : ℝ) / 4) * (Real.sqrt ((A : ℝ) * (B : ℝ)) + (2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (max (A : ℝ) (B : ℝ))) ≤
                Real.sqrt ((A : ℝ) * (B : ℝ)) * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
              rw [mul_add]
              have hpow_combine : (2 : ℝ) ^ (-(k : ℝ) / 4) * ((2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (max (A : ℝ) (B : ℝ))) =
                  (2 : ℝ) ^ ((k : ℝ) / 4) * Real.sqrt (max (A : ℝ) (B : ℝ)) := by
                rw [← mul_assoc, ← Real.rpow_add (by norm_num)]; congr 2; ring
              rw [hpow_combine, mul_add]
              exact add_le_add (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hT1 (Real.sqrt_nonneg _))
                (by simpa [mul_comm] using hT2)
            calc (2 * Real.sqrt 2 * (2 : ℝ) ^ (-((k / 2 : ℕ) : ℝ) / 2)) *
                    Real.sqrt (((A : ℝ) + (2 : ℝ) ^ k) * ((B : ℝ) + (2 : ℝ) ^ k))
                ≤ (2 * Real.sqrt 2 * (2 * (2 : ℝ) ^ (-(k : ℝ) / 4))) *
                    (Real.sqrt 2 * (Real.sqrt ((A : ℝ) * (B : ℝ)) + (2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (max (A : ℝ) (B : ℝ)))) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left h2neg (by positivity)) (hAB_sym k hke) (Real.sqrt_nonneg _) (by positivity)
              _ = 8 * ((2 : ℝ) ^ (-(k : ℝ) / 4) * (Real.sqrt ((A : ℝ) * (B : ℝ)) + (2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (max (A : ℝ) (B : ℝ)))) := by
                  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
                  calc (2 * Real.sqrt 2 * (2 * (2 : ℝ) ^ (-(k : ℝ) / 4))) *
                        (Real.sqrt 2 * (Real.sqrt ((A : ℝ) * (B : ℝ)) + (2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (max (A : ℝ) (B : ℝ))))
                      = 4 * (Real.sqrt 2 * Real.sqrt 2) * ((2 : ℝ) ^ (-(k : ℝ) / 4) * (Real.sqrt ((A : ℝ) * (B : ℝ)) + (2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (max (A : ℝ) (B : ℝ)))) := by ring
                    _ = 8 * ((2 : ℝ) ^ (-(k : ℝ) / 4) * (Real.sqrt ((A : ℝ) * (B : ℝ)) + (2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (max (A : ℝ) (B : ℝ)))) := by rw [hsq2]; ring
              _ ≤ 8 * (Real.sqrt ((A : ℝ) * (B : ℝ)) * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L))) := by gcongr
              _ ≤ 100 * Real.sqrt ((A : ℝ) * (B : ℝ)) * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
                  have hnn : 0 ≤ Real.sqrt ((A : ℝ) * (B : ℝ)) * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by positivity
                  linarith only [hnn]
        -- Combine rectangle term and strip term
        have hsqrt_L2 : Real.sqrt (∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ^ 2) *
            Real.sqrt (∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 2) ≤
            Real.sqrt 2 * Real.sqrt ((A : ℝ) * (B : ℝ)) * (L : ℝ) ^ 2 := by
          calc Real.sqrt (∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ^ 2) *
                  Real.sqrt (∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 2)
              ≤ Real.sqrt ((A : ℝ) * (L : ℝ) ^ 3) * Real.sqrt (2 * (B : ℝ) * (L : ℝ)) :=
                mul_le_mul (Real.sqrt_le_sqrt hL2_α) (Real.sqrt_le_sqrt hL2_β) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            _ = Real.sqrt (2 * ((A : ℝ) * (B : ℝ)) * ((L : ℝ) ^ 2) ^ 2) := by
                rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
            _ = Real.sqrt 2 * Real.sqrt ((A : ℝ) * (B : ℝ)) * (L : ℝ) ^ 2 := by
                rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
        have he1_le_2L : ((e + 1 : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by
          have : e + 1 ≤ 2 * L := by omega
          exact_mod_cast this
        have hrect_tot : (D : ℝ) * (r_odd : ℝ) ^ 2 *
            (∑ k ∈ range (e + 1),
              (if k ≤ K₀ then
                (if t < e then 0 else (2 : ℝ) ^ (((k + 3 : ℕ) : ℝ) / 2) * (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3))
              else
                2 * Real.sqrt 2 * (2 : ℝ) ^ (-((k / 2 : ℕ) : ℝ) / 2)) *
              Real.sqrt (((A : ℝ) + (2 : ℝ) ^ k) * ((B : ℝ) + (2 : ℝ) ^ k))) *
            Real.sqrt (∑ m ∈ Ioc A (2 * A), ‖(apr m : ℂ)‖ ^ 2) *
            Real.sqrt (∑ k' ∈ Ioc B (2 * B), ‖(Λ k' : ℂ)‖ ^ 2) ≤
            300 * (2 : ℝ) ^ L * (L : ℝ) ^ 5 *
              ((R : ℝ) ^ 6 * Real.exp (-0.004 * (L : ℝ) ^ κ) + (R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
          have hsum_k : ∑ k ∈ range (e + 1),
              (if k ≤ K₀ then
                (if t < e then 0 else (2 : ℝ) ^ (((k + 3 : ℕ) : ℝ) / 2) * (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3))
              else
                2 * Real.sqrt 2 * (2 : ℝ) ^ (-((k / 2 : ℕ) : ℝ) / 2)) *
              Real.sqrt (((A : ℝ) + (2 : ℝ) ^ k) * ((B : ℝ) + (2 : ℝ) ^ k)) ≤
              2 * (L : ℝ) * (100 * Real.sqrt ((A : ℝ) * (B : ℝ)) * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L))) := by
            calc _ ≤ ∑ _k ∈ range (e + 1), (100 * Real.sqrt ((A : ℝ) * (B : ℝ)) * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L))) :=
                  sum_le_sum hshell_bd
              _ = ((e + 1 : ℕ) : ℝ) * (100 * Real.sqrt ((A : ℝ) * (B : ℝ)) * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L))) := by
                  rw [sum_const, card_range, nsmul_eq_mul]
              _ ≤ _ := mul_le_mul_of_nonneg_right he1_le_2L (by positivity)
          have hDr : (D : ℝ) * (r_odd : ℝ) ^ 2 ≤ (R : ℝ) ^ 6 := by
            have hD_eq : (D : ℝ) = (R : ℝ) ^ 4 := by simp only [D]; push_cast; rfl
            rw [hD_eq]
            calc (R : ℝ) ^ 4 * (r_odd : ℝ) ^ 2 ≤ (R : ℝ) ^ 4 * (R : ℝ) ^ 2 := by gcongr
              _ = (R : ℝ) ^ 6 := by ring
          have hsqrt2 : Real.sqrt 2 ≤ 1.5 := by
            have : (2 : ℝ) ≤ (1.5 : ℝ) ^ 2 := by norm_num
            calc Real.sqrt 2 ≤ Real.sqrt ((1.5 : ℝ) ^ 2) := Real.sqrt_le_sqrt this
              _ = 1.5 := Real.sqrt_sq (by norm_num)
          have hL35 : (L : ℝ) ^ 3 ≤ (L : ℝ) ^ 5 := pow_le_pow_right₀ hL1' (by norm_num)
          calc _ = ((D : ℝ) * (r_odd : ℝ) ^ 2) *
                (∑ k ∈ range (e + 1), _) *
                (Real.sqrt (∑ m ∈ Ioc A (2 * A), ‖(apr m : ℂ)‖ ^ 2) *
                 Real.sqrt (∑ k' ∈ Ioc B (2 * B), ‖(Λ k' : ℂ)‖ ^ 2)) := by ring
            _ ≤ (R : ℝ) ^ 6 *
                (2 * (L : ℝ) * (100 * Real.sqrt ((A : ℝ) * (B : ℝ)) * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L)))) *
                (Real.sqrt 2 * Real.sqrt ((A : ℝ) * (B : ℝ)) * (L : ℝ) ^ 2) := by
                gcongr
            _ = (200 * Real.sqrt 2) * (R : ℝ) ^ 6 * (Real.sqrt ((A : ℝ) * (B : ℝ)) * Real.sqrt ((A : ℝ) * (B : ℝ))) *
                (L : ℝ) ^ 3 * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by ring
            _ = (200 * Real.sqrt 2) * (R : ℝ) ^ 6 * ((A : ℝ) * (B : ℝ)) *
                (L : ℝ) ^ 3 * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
                rw [Real.mul_self_sqrt (by positivity)]
            _ ≤ 300 * (R : ℝ) ^ 6 * (2 : ℝ) ^ L * (L : ℝ) ^ 5 *
                (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
                have h200 : 200 * Real.sqrt 2 ≤ 300 := by linarith
                gcongr
            _ = _ := by ring
        have hstrip_tot : ((B : ℝ) / (D : ℝ) + 1) * (L : ℝ) * ∑ m ∈ Ioc A (2 * A), ‖(apr m : ℂ)‖ ≤
            100 * (2 : ℝ) ^ L * (L : ℝ) ^ 5 * (1 / (R : ℝ) ^ 4 + (R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
          have hD_eq : (D : ℝ) = (R : ℝ) ^ 4 := by simp only [D]; push_cast; rfl
          have hA_le : (A : ℝ) ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ (-(0.02 : ℝ) * L) := by
            -- Since `B ≥ 2^(0.24 L)` and `A * B ≤ 2^L`, `A ≤ 2^(0.76 L) ≤ 2^(0.98 L)`!
            have hB_ge : (2 : ℝ) ^ ((0.24 : ℝ) * L) ≤ (B : ℝ) := hmin_ge.trans (min_le_right _ _)
            have h1 : (A : ℝ) * (2 : ℝ) ^ ((0.24 : ℝ) * L) ≤ (2 : ℝ) ^ L := by
              calc (A : ℝ) * (2 : ℝ) ^ ((0.24 : ℝ) * L) ≤ (A : ℝ) * (B : ℝ) := mul_le_mul_of_nonneg_left hB_ge (Nat.cast_nonneg A)
                _ ≤ (2 : ℝ) ^ L := hAB_le_2L
            have h2 : (A : ℝ) ≤ (2 : ℝ) ^ ((0.76 : ℝ) * L) := by
              have hmul : (2 : ℝ) ^ ((0.76 : ℝ) * L) * (2 : ℝ) ^ ((0.24 : ℝ) * L) = (2 : ℝ) ^ L := by
                rw [← Real.rpow_add (by norm_num), show (0.76 : ℝ) * L + (0.24 : ℝ) * L = (L : ℝ) by ring, Real.rpow_natCast]
              have hpos : (0 : ℝ) < (2 : ℝ) ^ ((0.24 : ℝ) * L) := by positivity
              exact le_of_mul_le_mul_right (hmul.symm ▸ h1) hpos
            calc (A : ℝ) ≤ (2 : ℝ) ^ ((0.76 : ℝ) * L) := h2
              _ ≤ (2 : ℝ) ^ ((0.98 : ℝ) * L) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = (2 : ℝ) ^ L * (2 : ℝ) ^ (-(0.02 : ℝ) * L) := by
                  rw [← Real.rpow_natCast 2 L, ← Real.rpow_add (by norm_num)]; congr 1; ring
          have hL35 : (L : ℝ) ^ 3 ≤ (L : ℝ) ^ 5 := pow_le_pow_right₀ hL1' (by norm_num)
          have h1R6 : (1 : ℝ) ≤ (R : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hR1)
          calc ((B : ℝ) / (D : ℝ) + 1) * (L : ℝ) * ∑ m ∈ Ioc A (2 * A), ‖(apr m : ℂ)‖
              ≤ ((B : ℝ) / (R : ℝ) ^ 4 + 1) * (L : ℝ) * ((A : ℝ) * (L : ℝ) ^ 2) := by
                rw [hD_eq]; exact mul_le_mul_of_nonneg_left hL1_α (by positivity)
            _ = (((A : ℝ) * (B : ℝ)) * (1 / (R : ℝ) ^ 4) + (A : ℝ)) * (L : ℝ) ^ 3 := by ring
            _ ≤ ((2 : ℝ) ^ L * (1 / (R : ℝ) ^ 4) + (2 : ℝ) ^ L * ((R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L))) * (L : ℝ) ^ 5 := by
                have hA_R6 : (A : ℝ) ≤ (2 : ℝ) ^ L * ((R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
                  calc (A : ℝ) ≤ (2 : ℝ) ^ L * (1 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by linarith
                    _ ≤ (2 : ℝ) ^ L * ((R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by gcongr
                gcongr
            _ = (2 : ℝ) ^ L * (L : ℝ) ^ 5 * (1 / (R : ℝ) ^ 4 + (R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by ring
            _ ≤ 100 * (2 : ℝ) ^ L * (L : ℝ) ^ 5 * (1 / (R : ℝ) ^ 4 + (R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
                have hnn : 0 ≤ (2 : ℝ) ^ L * (L : ℝ) ^ 5 * (1 / (R : ℝ) ^ 4 + (R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by positivity
                linarith only [hnn]
        have hnn1 : 0 ≤ (2 : ℝ) ^ L * (L : ℝ) ^ 5 * ((R : ℝ) ^ 6 * Real.exp (-0.004 * (L : ℝ) ^ κ)) := by positivity
        have hnn2 : 0 ≤ (2 : ℝ) ^ L * (L : ℝ) ^ 5 * (1 / (R : ℝ) ^ 4) := by positivity
        linarith only [hrect_tot, hstrip_tot, hnn1, hnn2]
      -- Sum `hbox` over `μ, ν ∈ Icc (uL + 1) L` (at most `L^2` pairs)
      have hcard_μ : ((Icc (uL + 1) L).card : ℝ) ≤ (L : ℝ) := by
        rw [Nat.card_Icc]; exact_mod_cast (show L + 1 - (uL + 1) ≤ L by omega)
      calc ‖∑ μ ∈ Icc (uL + 1) L, ∑ ν ∈ Icc (uL + 1) L, _‖
          ≤ ∑ μ ∈ Icc (uL + 1) L, ∑ ν ∈ Icc (uL + 1) L,
              (400 * (2 : ℝ) ^ L * (L : ℝ) ^ 5 *
                ((R : ℝ) ^ 6 * Real.exp (-0.004 * (L : ℝ) ^ κ) + 1 / (R : ℝ) ^ 4 + (R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L))) := by
            refine (norm_sum_le _ _).trans (sum_le_sum fun μ hμ => (norm_sum_le _ _).trans (sum_le_sum fun ν hν => hbox μ hμ ν hν))
        _ = ((Icc (uL + 1) L).card : ℝ) * (((Icc (uL + 1) L).card : ℝ) *
              (400 * (2 : ℝ) ^ L * (L : ℝ) ^ 5 *
                ((R : ℝ) ^ 6 * Real.exp (-0.004 * (L : ℝ) ^ κ) + 1 / (R : ℝ) ^ 4 + (R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)))) := by
            simp [sum_const, nsmul_eq_mul]
        _ ≤ (L : ℝ) * ((L : ℝ) *
              (400 * (2 : ℝ) ^ L * (L : ℝ) ^ 5 *
                ((R : ℝ) ^ 6 * Real.exp (-0.004 * (L : ℝ) ^ κ) + 1 / (R : ℝ) ^ 4 + (R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)))) := by
            gcongr
        _ = _ := by ring
    -- Combine Pieces 1..5 in Vaughan's identity
    rw [hVsplit]
    have htri : ‖∑ m ∈ Icc 1 U, (Λ m : ℂ) * g m
        + ∑ a ∈ Icc 1 U, ((ArithmeticFunction.moebius a : ℝ) : ℂ) *
            ∑ b ∈ Icc 1 (u / a), (Real.log (b : ℝ) : ℂ) * g (a * b)
        - ∑ a ∈ Icc 1 U, (cGF a : ℂ) * ∑ b ∈ Icc 1 (u / a), g (a * b)
        - ∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (u / a), g (a * b)
        + ∑ a ∈ Ioc U u, (apr a : ℂ) *
            ∑ b ∈ (Ioc U u).filter (fun b => a * b ≤ u), (Λ b : ℂ) * g (a * b)‖ ≤
        ‖∑ m ∈ Icc 1 U, (Λ m : ℂ) * g m‖
        + ‖∑ a ∈ Icc 1 U, ((ArithmeticFunction.moebius a : ℝ) : ℂ) *
            ∑ b ∈ Icc 1 (u / a), (Real.log (b : ℝ) : ℂ) * g (a * b)‖
        + ‖∑ a ∈ Icc 1 U, (cGF a : ℂ) * ∑ b ∈ Icc 1 (u / a), g (a * b)‖
        + ‖∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (u / a), g (a * b)‖
        + ‖∑ a ∈ Ioc U u, (apr a : ℂ) *
            ∑ b ∈ (Ioc U u).filter (fun b => a * b ≤ u), (Λ b : ℂ) * g (a * b)‖ := by
      have h1 := norm_add_le (∑ m ∈ Icc 1 U, (Λ m : ℂ) * g m + ∑ a ∈ Icc 1 U, ((ArithmeticFunction.moebius a : ℝ) : ℂ) *
            ∑ b ∈ Icc 1 (u / a), (Real.log (b : ℝ) : ℂ) * g (a * b) - ∑ a ∈ Icc 1 U, (cGF a : ℂ) * ∑ b ∈ Icc 1 (u / a), g (a * b)
            - ∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (u / a), g (a * b))
          (∑ a ∈ Ioc U u, (apr a : ℂ) * ∑ b ∈ (Ioc U u).filter (fun b => a * b ≤ u), (Λ b : ℂ) * g (a * b))
      have h2 := norm_sub_le (∑ m ∈ Icc 1 U, (Λ m : ℂ) * g m + ∑ a ∈ Icc 1 U, ((ArithmeticFunction.moebius a : ℝ) : ℂ) *
            ∑ b ∈ Icc 1 (u / a), (Real.log (b : ℝ) : ℂ) * g (a * b) - ∑ a ∈ Icc 1 U, (cGF a : ℂ) * ∑ b ∈ Icc 1 (u / a), g (a * b))
          (∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (u / a), g (a * b))
      have h3 := norm_sub_le (∑ m ∈ Icc 1 U, (Λ m : ℂ) * g m + ∑ a ∈ Icc 1 U, ((ArithmeticFunction.moebius a : ℝ) : ℂ) *
            ∑ b ∈ Icc 1 (u / a), (Real.log (b : ℝ) : ℂ) * g (a * b))
          (∑ a ∈ Icc 1 U, (cGF a : ℂ) * ∑ b ∈ Icc 1 (u / a), g (a * b))
      have h4 := norm_add_le (∑ m ∈ Icc 1 U, (Λ m : ℂ) * g m)
          (∑ a ∈ Icc 1 U, ((ArithmeticFunction.moebius a : ℝ) : ℂ) * ∑ b ∈ Icc 1 (u / a), (Real.log (b : ℝ) : ℂ) * g (a * b))
      linarith
    refine htri.trans ?_
    have hL37 : (L : ℝ) ^ 3 ≤ (L : ℝ) ^ 7 := pow_le_pow_right₀ hL1' (by norm_num)
    have h1R6 : (1 : ℝ) ≤ (R : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hR1)
    have hP1' : (2 : ℝ) ^ L * (L : ℝ) ^ 7 * (2 : ℝ) ^ (-(0.02 : ℝ) * L) ≤
        (2 : ℝ) ^ L * (L : ℝ) ^ 7 * ((R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
      calc _ = (2 : ℝ) ^ L * (L : ℝ) ^ 7 * (1 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by ring
        _ ≤ _ := by gcongr
    have hP234 : 20 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L)) ≤
        20 * (2 : ℝ) ^ L * (L : ℝ) ^ 7 * ((R : ℝ) ^ 6 * Real.exp (-0.004 * (L : ℝ) ^ κ) + (R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
      calc 20 * (2 : ℝ) ^ L * (L : ℝ) ^ 3 * (Real.exp (-0.004 * (L : ℝ) ^ κ) + (2 : ℝ) ^ (-(0.02 : ℝ) * L))
          ≤ 20 * (2 : ℝ) ^ L * (L : ℝ) ^ 7 * (1 * Real.exp (-0.004 * (L : ℝ) ^ κ) + 1 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
            rw [one_mul, one_mul]; gcongr
        _ ≤ _ := by gcongr
    simp only [M_u]
    have hnn1 : 0 ≤ (2 : ℝ) ^ L * (L : ℝ) ^ 7 * ((R : ℝ) ^ 6 * Real.exp (-0.004 * (L : ℝ) ^ κ)) := by positivity
    have hnn2 : 0 ≤ (2 : ℝ) ^ L * (L : ℝ) ^ 7 * (1 / (R : ℝ) ^ 4) := by positivity
    have hnn3 : 0 ≤ (2 : ℝ) ^ L * (L : ℝ) ^ 7 * ((R : ℝ) ^ 6 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by positivity
    linarith
  -- Apply `partial_summation_eC` and finish with `hAsymp`!
  rw [hHbot_eq]
  have hps := partial_summation_eC x (fun m => (Λ m : ℂ) * g m) β hMu_nn hSu_bound
  have hfac : 1 + 7 * (x : ℝ) * |β| ≤ 8 * (R : ℝ) := by
    have hxR : (x : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hx_le
    have hxβ : (x : ℝ) * |β| ≤ (R : ℝ) := by
      calc (x : ℝ) * |β| ≤ (2 : ℝ) ^ L * ((R : ℝ) / (2 : ℝ) ^ L) := mul_le_mul hxR hβ_le (abs_nonneg _) (by positivity)
        _ = (R : ℝ) := by field_simp
    have hR1R : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
    linarith
  have hL710 : (L : ℝ) ^ 7 ≤ (L : ℝ) ^ 10 := pow_le_pow_right₀ hL1' (by norm_num)
  calc ‖∑ m ∈ Icc 1 x, (Λ m : ℂ) * g m * eC (β * m)‖
      ≤ (1 + 7 * (x : ℝ) * |β|) * M_u := hps
    _ ≤ (8 * (R : ℝ)) * M_u := mul_le_mul_of_nonneg_right hfac hMu_nn
    _ = 4000 * (2 : ℝ) ^ L * (L : ℝ) ^ 7 *
        ((R : ℝ) ^ 7 * Real.exp (-0.004 * (L : ℝ) ^ κ) + 1 / (R : ℝ) ^ 3 + (R : ℝ) ^ 7 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
        simp only [M_u]; field_simp; ring
    _ ≤ (2 : ℝ) ^ L * (100000 * (L : ℝ) ^ 10 * (R : ℝ) ^ 7 * Real.exp (-0.004 * (L : ℝ) ^ κ) +
        100000 * (L : ℝ) ^ 10 / (R : ℝ) ^ 3 +
        100000 * (L : ℝ) ^ 10 * (R : ℝ) ^ 7 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
        have hL710 : (L : ℝ) ^ 7 ≤ (L : ℝ) ^ 10 := pow_le_pow_right₀ hL1' (by norm_num)
        have h1 : 4000 * (L : ℝ) ^ 7 ≤ 100000 * (L : ℝ) ^ 10 := by
          linarith only [hL710, show (0 : ℝ) ≤ (L : ℝ) ^ 10 by positivity]
        have ha : 4000 * (2 : ℝ) ^ L * (L : ℝ) ^ 7 * ((R : ℝ) ^ 7 * Real.exp (-0.004 * (L : ℝ) ^ κ)) ≤
            (2 : ℝ) ^ L * (100000 * (L : ℝ) ^ 10 * (R : ℝ) ^ 7 * Real.exp (-0.004 * (L : ℝ) ^ κ)) := by
          have := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (2 : ℝ) ^ L * ((R : ℝ) ^ 7 * Real.exp (-0.004 * (L : ℝ) ^ κ)) by positivity)
          linarith
        have hb : 4000 * (2 : ℝ) ^ L * (L : ℝ) ^ 7 * (1 / (R : ℝ) ^ 3) ≤
            (2 : ℝ) ^ L * (100000 * (L : ℝ) ^ 10 / (R : ℝ) ^ 3) := by
          have := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (2 : ℝ) ^ L * (1 / (R : ℝ) ^ 3) by positivity)
          ring_nf at this ⊢; linarith
        have hc : 4000 * (2 : ℝ) ^ L * (L : ℝ) ^ 7 * ((R : ℝ) ^ 7 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) ≤
            (2 : ℝ) ^ L * (100000 * (L : ℝ) ^ 10 * (R : ℝ) ^ 7 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) := by
          have := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (2 : ℝ) ^ L * ((R : ℝ) ^ 7 * (2 : ℝ) ^ (-(0.02 : ℝ) * L)) by positivity)
          linarith
        linarith
    _ ≤ (2 : ℝ) ^ L * (3 * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith [hA1, hA2, hA3]
    _ ≤ (2 * (n : ℝ)) * (3 * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2))) :=
        mul_le_mul_of_nonneg_right h2L_le_2n (by positivity)
    _ ≤ 1000 * (n : ℝ) * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2)) := by
        have hnn : 0 ≤ (n : ℝ) * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2)) := by positivity
        linarith only [hnn]

/-- **Proposition `pvcc-prop:hbot` (Proposition 6.29)** for all `0 < κ ≤ 1/4`, combining
Regime 1 (`D8RowResidual8.hbotRegime1`) and Regime 2 (`hbotRegime2`). -/
theorem propHbot (κ : ℝ) (hκ : 0 < κ) (hκ4 : κ ≤ 1 / 4) : PropHbot κ :=
  propHbot_of_regimes (hbotRegime1 κ hκ hκ4) (hbotRegime2 κ hκ hκ4)

/-- **Row 5 of Theorem 6.31** (`D8RowResidual.Residual`), conditional only on the published
Vinogradov–Davenport input (`PublishedInputs.VinogradovDavenport`). -/
theorem residual_of_vinogradov (hV : PublishedInputs.VinogradovDavenport) :
    ∀ κ : ℝ, 0 < κ → ∀ C₄ : ℝ, 0 < C₄ → ∀ C_IV : ℝ, 0 ≤ C_IV → Residual κ (C_IV + 1) C₄ :=
  residual_of_regimes hV hbotRegime1 hbotRegime2

end DigitSums.D8RowResidual10

#print axioms DigitSums.D8RowResidual10.hbotRegime2
#print axioms DigitSums.D8RowResidual10.propHbot
#print axioms DigitSums.D8RowResidual10.residual_of_vinogradov

