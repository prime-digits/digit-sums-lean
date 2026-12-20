import Mathlib
import DigitSums.H1.SH.Counting
import DigitSums.H1.B1B5.SpecB1B5
import DigitSums.H1.P1B1.TermFullStep1

/-!
# Polylogarithmic divisor moments over `1/φ` (Duet E, thread b1poly, 20 Dec 2026)

The missing tool used three times in Paper 1, Section 5 (prop:high-full Step 0, prop:term-full
Step 1 Rankin sum and Step 2 weights, the Type II diagonal):

  `∑_{q ≤ Q} τ_k(q)/φ(q) ≤ (1 + log Q)^{2k}`.

Route (elementary, no literature input):
* `T k = ζ^k` (Dirichlet power), so `T (a+b) = T a * T b`; `tauK_eq_T` identifies it with the
  (b1) spec's `SpecB1B5.tauK`.
* `T_submul`: `τ_k(mn) ≤ τ_k(m) τ_k(n)` (divisors of `mn` are products of divisors).
* `T_mul_le`: `τ_a(n) τ_b(n) ≤ τ_{ab}(n)` (from `T_submul` and `τ_{a(b+1)} = τ_{ab} * τ_a`).
* `sum_conv_le`: `∑_{n ≤ Q} ∑_{de = n} f(d) g(e) ≤ (∑_{d ≤ Q} f)(∑_{e ≤ Q} g)` for `f, g ≥ 0`.
* `sum_inv_totient_le_log_sq`: `∑_{q ≤ Q} 1/φ(q) ≤ (1 + log Q)^2` (from `n ≤ φ(n) τ(n)`, Duet A's
  `SH.K1`, and `τ(n)/n = ∑_{de=n} 1/d · 1/e`).
* `sum_T_div_totient_le`: `∑_{q ≤ Q} τ_k(q)/φ(q) ≤ (1 + log Q)^{2k}` (by `φ(d)φ(e) ≤ φ(de)`).
* `sum_T_div_le`: `∑_{n ≤ Q} τ_k(n)/n ≤ (1 + log Q)^k`;
  `sum_T_div_sqrt_le`: `∑_{w ≤ X} τ_k(w)/√w ≤ √X (1 + log X)^k`.
* Products: `sum_T_mul_T_div_totient_le` (`τ_a τ_b` gives exponent `2ab`).

Wiring for (b1) (well-factorable weights of `SpecB1B5.IsWellFactorable`):
* `wf_norm_le_T`: `‖λ_q‖ ≤ τ_{2C₀}(q)`.
* `wf_sum_div_totient_le`: `∑_{q ≤ Q} ‖λ_q‖/φ(q) ≤ (1 + log Q)^{4C₀}` (high-full Step 0 factor).
* `wf_rankin_tail`: `∑_{q ≤ Q, τ_{C₀}(q) > Θ} ‖λ_q‖ K/φ(q) ≤ K Θ⁻¹ (1 + log Q)^{4C₀²}`
  (term-full Step 1 high-divisor tail, with the Brun–Titchmarsh bound `K/φ(q)` per `q`).
* `weight_I_sum_le`: `∑_{w ≤ X} τ_{C₀}(w) τ(w) τ_3(w)/√w ≤ √X (1 + log X)^{6C₀}`
  (term-full Step 2 weight).

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace DigitSums.H1.P1B1.DivisorMoments

open Finset ArithmeticFunction
open scoped BigOperators

/-- `τ_k = ζ^k` in the Dirichlet ring. -/
noncomputable def T (k : ℕ) : ArithmeticFunction ℕ :=
  (ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k

lemma T_zero_apply (n : ℕ) : T 0 n = if n = 1 then 1 else 0 := by
  simp [T, ArithmeticFunction.one_apply]

lemma T_succ_apply (k n : ℕ) : T (k + 1) n = ∑ d ∈ n.divisors, T k d := by
  unfold T; rw [pow_succ]; exact mul_zeta_apply

lemma T_add_apply (a b n : ℕ) :
    T (a + b) n = ∑ x ∈ n.divisorsAntidiagonal, T a x.1 * T b x.2 := by
  unfold T; rw [pow_add, ArithmeticFunction.mul_apply]

lemma T_apply_zero (k : ℕ) : T k 0 = 0 := (T k).map_zero

lemma T_one_apply {n : ℕ} (hn : n ≠ 0) : T 1 n = 1 := by
  simp [T, zeta_apply_ne hn]

lemma T_one_le (n : ℕ) : T 1 n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [T_one_apply hn.ne']

lemma T_apply_one (k : ℕ) : T k 1 = 1 := by
  unfold T; exact (isMultiplicative_zeta.pow).map_one

lemma T_two_eq_card (n : ℕ) : T 2 n = n.divisors.card := by
  rw [T_succ_apply, card_eq_sum_ones]
  refine sum_congr rfl fun d hd => ?_
  exact T_one_apply (Nat.pos_of_mem_divisors hd).ne'

/-- Identification with the (b1) spec's recursive `τ_k`. -/
theorem tauK_eq_T (k n : ℕ) : SpecB1B5.tauK k n = T k n := by
  induction k generalizing n with
  | zero => simp [SpecB1B5.tauK, T_zero_apply]
  | succ k ih => simp only [SpecB1B5.tauK, T_succ_apply, ih]

/-- Submultiplicativity `τ_k(mn) ≤ τ_k(m) τ_k(n)`. -/
theorem T_submul (k m n : ℕ) : T k (m * n) ≤ T k m * T k n := by
  induction k generalizing m n with
  | zero =>
    simp only [T_zero_apply]
    by_cases h : m * n = 1
    · rw [mul_eq_one] at h; simp [h.1, h.2]
    · simp [h]
  | succ k ih =>
    simp only [T_succ_apply]
    rw [Nat.divisors_mul, ← Finset.image_mul_product, sum_mul_sum, ← sum_product']
    calc ∑ u ∈ (m.divisors ×ˢ n.divisors).image (fun x : ℕ × ℕ => x.1 * x.2), T k u
        ≤ ∑ x ∈ m.divisors ×ˢ n.divisors, T k (x.1 * x.2) :=
          sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
      _ ≤ ∑ x ∈ m.divisors ×ˢ n.divisors, T k x.1 * T k x.2 :=
          sum_le_sum fun x _ => ih x.1 x.2

/-- `τ_a(n) τ_b(n) ≤ τ_{ab}(n)`. -/
theorem T_mul_le (a b n : ℕ) : T a n * T b n ≤ T (a * b) n := by
  induction b generalizing n with
  | zero =>
    simp only [mul_zero, T_zero_apply]
    by_cases h : n = 1
    · subst h; simp [T_apply_one]
    · simp [h]
  | succ b ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [show a * (b + 1) = a * b + a by ring, T_add_apply (a * b) a, T_add_apply b 1, mul_sum]
    refine sum_le_sum fun x hx => ?_
    have hx' := Nat.mem_divisorsAntidiagonal.mp hx
    have h1 : T a n ≤ T a x.1 * T a x.2 := by rw [← hx'.1]; exact T_submul a x.1 x.2
    have h2 : T a x.1 * T b x.1 ≤ T (a * b) x.1 := ih x.1
    calc T a n * (T b x.1 * T 1 x.2) ≤ (T a x.1 * T a x.2) * (T b x.1 * 1) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ (T_one_le _))
      _ = (T a x.1 * T b x.1) * T a x.2 := by ring
      _ ≤ T (a * b) x.1 * T a x.2 := Nat.mul_le_mul_right _ h2

/-! ### Real sums -/

/-- The convolution sum over `n ≤ Q` is at most the product of the sums over `d, e ≤ Q`. -/
theorem sum_conv_le (Q : ℕ) (f g : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) (hg : ∀ e, 0 ≤ g e) :
    ∑ n ∈ Icc 1 Q, ∑ x ∈ n.divisorsAntidiagonal, f x.1 * g x.2 ≤
      (∑ d ∈ Icc 1 Q, f d) * (∑ e ∈ Icc 1 Q, g e) := by
  rw [← Finset.sum_biUnion]
  · rw [sum_mul_sum, ← sum_product']
    apply sum_le_sum_of_subset_of_nonneg
    · intro x hx
      simp only [mem_biUnion, mem_Icc, Nat.mem_divisorsAntidiagonal] at hx
      obtain ⟨n, ⟨_, h2⟩, hxn, hn0⟩ := hx
      have h1 : x.1 ≠ 0 := by rintro h; rw [h, zero_mul] at hxn; exact hn0 hxn.symm
      have h2' : x.2 ≠ 0 := by rintro h; rw [h, mul_zero] at hxn; exact hn0 hxn.symm
      simp only [mem_product, mem_Icc]
      refine ⟨⟨Nat.one_le_iff_ne_zero.2 h1, ?_⟩, ⟨Nat.one_le_iff_ne_zero.2 h2', ?_⟩⟩
      · calc x.1 ≤ x.1 * x.2 := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h2')
          _ ≤ Q := hxn ▸ h2
      · calc x.2 ≤ x.1 * x.2 := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h1)
          _ ≤ Q := hxn ▸ h2
    · intro x _ _; exact mul_nonneg (hf _) (hg _)
  · intro n1 _ n2 _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hne ((Nat.mem_divisorsAntidiagonal.mp hx1).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hx2).1)

lemma harmonic_sum_le (Q : ℕ) : ∑ d ∈ Icc 1 Q, (1 : ℝ) / d ≤ 1 + Real.log Q := by
  have := harmonic_le_one_add_log Q
  simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at this
  simpa only [one_div] using this

lemma one_add_log_nonneg (Q : ℕ) : 0 ≤ 1 + Real.log Q := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · simp
  · have : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
    linarith

/-- `τ(n)/n = ∑_{de=n} 1/d · 1/e`. -/
lemma T_two_div_eq (n : ℕ) :
    (T 2 n : ℝ) / n = ∑ x ∈ n.divisorsAntidiagonal, (1 : ℝ) / x.1 * (1 / x.2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [show (2 : ℕ) = 1 + 1 from rfl, T_add_apply, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun x hx => ?_
  have hx' := Nat.mem_divisorsAntidiagonal.mp hx
  have h1 : x.1 ≠ 0 := by rintro h; rw [h, zero_mul] at hx'; exact hx'.2 hx'.1.symm
  have h2 : x.2 ≠ 0 := by rintro h; rw [h, mul_zero] at hx'; exact hx'.2 hx'.1.symm
  rw [T_one_apply h1, T_one_apply h2, ← hx'.1]
  push_cast
  field_simp

/-- `∑_{d ≤ Q} 1/φ(d) ≤ (1 + log Q)^2`. -/
theorem sum_inv_totient_le_log_sq (Q : ℕ) :
    ∑ d ∈ Icc 1 Q, (1 : ℝ) / d.totient ≤ (1 + Real.log Q) ^ 2 := by
  have hpt : ∀ n ∈ Icc 1 Q, (1 : ℝ) / n.totient ≤ (T 2 n : ℝ) / n := by
    intro n hn
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hφ : (0 : ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hn1
    rw [div_le_div_iff₀ hφ hnpos, one_mul, T_two_eq_card]
    have := DigitSums.H1.SH.K1 n
    linarith
  calc ∑ d ∈ Icc 1 Q, (1 : ℝ) / d.totient ≤ ∑ n ∈ Icc 1 Q, (T 2 n : ℝ) / n := sum_le_sum hpt
    _ = ∑ n ∈ Icc 1 Q, ∑ x ∈ n.divisorsAntidiagonal, (1 : ℝ) / x.1 * (1 / x.2) :=
        sum_congr rfl fun n _ => T_two_div_eq n
    _ ≤ (∑ d ∈ Icc 1 Q, (1 : ℝ) / d) * (∑ e ∈ Icc 1 Q, (1 : ℝ) / e) :=
        sum_conv_le Q (fun d => (1 : ℝ) / d) (fun e => (1 : ℝ) / e)
          (fun d => by positivity) (fun e => by positivity)
    _ ≤ (1 + Real.log Q) * (1 + Real.log Q) := by
        have h := harmonic_sum_le Q
        have h0 : 0 ≤ ∑ d ∈ Icc 1 Q, (1 : ℝ) / d := sum_nonneg fun d _ => by positivity
        exact mul_le_mul h h h0 (one_add_log_nonneg Q)
    _ = (1 + Real.log Q) ^ 2 := by ring

/-- **The polylog moment.** `∑_{q ≤ Q} τ_k(q)/φ(q) ≤ (1 + log Q)^{2k}`. -/
theorem sum_T_div_totient_le (k Q : ℕ) :
    ∑ q ∈ Icc 1 Q, (T k q : ℝ) / q.totient ≤ (1 + Real.log Q) ^ (2 * k) := by
  induction k with
  | zero =>
    simp only [T_zero_apply, mul_zero, pow_zero]
    calc ∑ q ∈ Icc 1 Q, ((if q = 1 then 1 else 0 : ℕ) : ℝ) / q.totient
        ≤ ∑ q ∈ Icc 1 Q, (if q = 1 then (1 : ℝ) else 0) := by
          refine sum_le_sum fun q _ => ?_
          by_cases h : q = 1
          · subst h; simp
          · simp [h]
      _ ≤ 1 := by
          rw [sum_ite_eq']
          split_ifs <;> norm_num
  | succ k ih =>
    have hpt : ∀ n ∈ Icc 1 Q, (T (k + 1) n : ℝ) / n.totient ≤
        ∑ x ∈ n.divisorsAntidiagonal, (T k x.1 : ℝ) / x.1.totient * (1 / x.2.totient) := by
      intro n hn
      rw [T_add_apply, Nat.cast_sum, sum_div]
      refine sum_le_sum fun x hx => ?_
      have hx' := Nat.mem_divisorsAntidiagonal.mp hx
      have h1 : x.1 ≠ 0 := by rintro h; rw [h, zero_mul] at hx'; exact hx'.2 hx'.1.symm
      have h2 : x.2 ≠ 0 := by rintro h; rw [h, mul_zero] at hx'; exact hx'.2 hx'.1.symm
      have hφ1 : (0 : ℝ) < x.1.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero h1)
      have hφ2 : (0 : ℝ) < x.2.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero h2)
      have hsup : (x.1.totient : ℝ) * x.2.totient ≤ n.totient := by
        rw [← hx'.1]; exact_mod_cast Nat.totient_super_multiplicative x.1 x.2
      rw [T_one_apply h2, Nat.cast_mul, Nat.cast_one, mul_one, div_mul_div_comm, mul_one]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hφ1 hφ2) hsup
    calc ∑ q ∈ Icc 1 Q, (T (k + 1) q : ℝ) / q.totient
        ≤ ∑ n ∈ Icc 1 Q, ∑ x ∈ n.divisorsAntidiagonal,
            (T k x.1 : ℝ) / x.1.totient * (1 / x.2.totient) := sum_le_sum hpt
      _ ≤ (∑ d ∈ Icc 1 Q, (T k d : ℝ) / d.totient) * (∑ e ∈ Icc 1 Q, (1 : ℝ) / e.totient) :=
          sum_conv_le Q _ _ (fun d => by positivity) (fun e => by positivity)
      _ ≤ (1 + Real.log Q) ^ (2 * k) * (1 + Real.log Q) ^ 2 := by
          refine mul_le_mul ih (sum_inv_totient_le_log_sq Q)
            (sum_nonneg fun e _ => by positivity) ?_
          rw [pow_mul]; positivity
      _ = (1 + Real.log Q) ^ (2 * (k + 1)) := by ring

/-- `∑_{n ≤ Q} τ_k(n)/n ≤ (1 + log Q)^k`. -/
theorem sum_T_div_le (k Q : ℕ) :
    ∑ n ∈ Icc 1 Q, (T k n : ℝ) / n ≤ (1 + Real.log Q) ^ k := by
  induction k with
  | zero =>
    simp only [T_zero_apply, pow_zero]
    calc ∑ q ∈ Icc 1 Q, ((if q = 1 then 1 else 0 : ℕ) : ℝ) / q
        ≤ ∑ q ∈ Icc 1 Q, (if q = 1 then (1 : ℝ) else 0) := by
          refine sum_le_sum fun q _ => ?_
          by_cases h : q = 1
          · subst h; simp
          · simp [h]
      _ ≤ 1 := by
          rw [sum_ite_eq']
          split_ifs <;> norm_num
  | succ k ih =>
    have hpt : ∀ n ∈ Icc 1 Q, (T (k + 1) n : ℝ) / n =
        ∑ x ∈ n.divisorsAntidiagonal, (T k x.1 : ℝ) / x.1 * (1 / x.2) := by
      intro n hn
      rw [T_add_apply, Nat.cast_sum, sum_div]
      refine sum_congr rfl fun x hx => ?_
      have hx' := Nat.mem_divisorsAntidiagonal.mp hx
      have h2 : x.2 ≠ 0 := by rintro h; rw [h, mul_zero] at hx'; exact hx'.2 hx'.1.symm
      rw [T_one_apply h2, ← hx'.1]
      push_cast
      rw [div_mul_div_comm, mul_one]
    calc ∑ n ∈ Icc 1 Q, (T (k + 1) n : ℝ) / n
        = ∑ n ∈ Icc 1 Q, ∑ x ∈ n.divisorsAntidiagonal, (T k x.1 : ℝ) / x.1 * (1 / x.2) :=
          sum_congr rfl hpt
      _ ≤ (∑ d ∈ Icc 1 Q, (T k d : ℝ) / d) * (∑ e ∈ Icc 1 Q, (1 : ℝ) / e) :=
          sum_conv_le Q _ _ (fun d => by positivity) (fun e => by positivity)
      _ ≤ (1 + Real.log Q) ^ k * (1 + Real.log Q) := by
          refine mul_le_mul ih (harmonic_sum_le Q) (sum_nonneg fun e _ => by positivity) ?_
          exact pow_nonneg (one_add_log_nonneg Q) _
      _ = (1 + Real.log Q) ^ (k + 1) := by ring

/-- `∑_{w ≤ X} τ_k(w)/√w ≤ √X (1 + log X)^k` (from `1/√w ≤ √X/w`). -/
theorem sum_T_div_sqrt_le (k X : ℕ) :
    ∑ w ∈ Icc 1 X, (T k w : ℝ) / Real.sqrt w ≤ Real.sqrt X * (1 + Real.log X) ^ k := by
  calc ∑ w ∈ Icc 1 X, (T k w : ℝ) / Real.sqrt w
      ≤ ∑ w ∈ Icc 1 X, Real.sqrt X * ((T k w : ℝ) / w) := by
        refine sum_le_sum fun w hw => ?_
        have hw1 : 1 ≤ w := (mem_Icc.mp hw).1
        have hwX : w ≤ X := (mem_Icc.mp hw).2
        have hwpos : (0 : ℝ) < w := by exact_mod_cast hw1
        have hs : 0 < Real.sqrt (w : ℝ) := Real.sqrt_pos.2 hwpos
        have hsq : Real.sqrt (w : ℝ) * Real.sqrt w = w := Real.mul_self_sqrt hwpos.le
        have hsX : Real.sqrt (w : ℝ) ≤ Real.sqrt X := Real.sqrt_le_sqrt (by exact_mod_cast hwX)
        rw [div_le_iff₀ hs]
        calc (T k w : ℝ) = Real.sqrt w * ((T k w : ℝ) / w) * Real.sqrt w := by
              field_simp; rw [Real.sq_sqrt hwpos.le]
          _ ≤ Real.sqrt X * ((T k w : ℝ) / w) * Real.sqrt w := by gcongr
    _ = Real.sqrt X * ∑ w ∈ Icc 1 X, (T k w : ℝ) / w := by rw [mul_sum]
    _ ≤ Real.sqrt X * (1 + Real.log X) ^ k :=
        mul_le_mul_of_nonneg_left (sum_T_div_le k X) (Real.sqrt_nonneg _)

/-- Products: `∑_{q ≤ Q} τ_a(q) τ_b(q)/φ(q) ≤ (1 + log Q)^{2ab}`. -/
theorem sum_T_mul_T_div_totient_le (a b Q : ℕ) :
    ∑ q ∈ Icc 1 Q, (T a q : ℝ) * T b q / q.totient ≤ (1 + Real.log Q) ^ (2 * (a * b)) := by
  refine le_trans (sum_le_sum fun q _ => ?_) (sum_T_div_totient_le (a * b) Q)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast T_mul_le a b q

/-- Weighted form: a weight bounded by `C τ_k` has `∑ wt/φ ≤ C (1 + log Q)^{2k}`. -/
theorem sum_weight_div_totient_le (k Q : ℕ) (wt : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hwt : ∀ q ∈ Icc 1 Q, wt q ≤ C * T k q) :
    ∑ q ∈ Icc 1 Q, wt q / q.totient ≤ C * (1 + Real.log Q) ^ (2 * k) := by
  calc ∑ q ∈ Icc 1 Q, wt q / q.totient ≤ ∑ q ∈ Icc 1 Q, C * ((T k q : ℝ) / q.totient) := by
        refine sum_le_sum fun q hq => ?_
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (hwt q hq) (Nat.cast_nonneg _)
    _ = C * ∑ q ∈ Icc 1 Q, (T k q : ℝ) / q.totient := by rw [mul_sum]
    _ ≤ C * (1 + Real.log Q) ^ (2 * k) := mul_le_mul_of_nonneg_left (sum_T_div_totient_le k Q) hC

/-! ### Wiring: well-factorable weights of the (b1) spec -/

/-- A well-factorable weight of level `Q₀ ≥ 1` and order `C₀` has `‖λ_q‖ ≤ τ_{2C₀}(q)`. -/
theorem wf_norm_le_T {Q0 : ℝ} {C0 : ℕ} {lam : ℕ → ℂ} (hQ0 : 1 ≤ Q0)
    (hwf : SpecB1B5.IsWellFactorable Q0 C0 lam) {q : ℕ} (hq : 1 ≤ q) :
    ‖lam q‖ ≤ (T (2 * C0) q : ℝ) := by
  obtain ⟨γ, η, _, _, hγ, hη, hlam⟩ := hwf Q0 1 hQ0 le_rfl (mul_one Q0)
  rw [hlam q hq, SpecB1B5.dirichletConv, two_mul, T_add_apply, Nat.cast_sum,
    ← Nat.sum_divisorsAntidiagonal (fun a b => γ a * η b)]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [norm_mul, Nat.cast_mul]
  exact mul_le_mul ((hγ _).trans (by rw [tauK_eq_T])) ((hη _).trans (by rw [tauK_eq_T]))
    (norm_nonneg _) (Nat.cast_nonneg _)

/-- **High-full Step 0 factor.** `∑_{q ≤ Q} ‖λ_q‖/φ(q) ≤ (1 + log Q)^{4C₀}`. -/
theorem wf_sum_div_totient_le {Q0 : ℝ} {C0 : ℕ} {lam : ℕ → ℂ} (hQ0 : 1 ≤ Q0)
    (hwf : SpecB1B5.IsWellFactorable Q0 C0 lam) (Q : ℕ) :
    ∑ q ∈ Icc 1 Q, ‖lam q‖ / q.totient ≤ (1 + Real.log Q) ^ (4 * C0) := by
  have h := sum_weight_div_totient_le (2 * C0) Q (fun q => ‖lam q‖) zero_le_one
    (fun q hq => by rw [one_mul]; exact wf_norm_le_T hQ0 hwf (mem_Icc.mp hq).1)
  rw [one_mul, show 2 * (2 * C0) = 4 * C0 by ring] at h
  exact h

/-- **Term-full Step 1 high-divisor tail.** With a per-modulus bound `K/φ(q)` (Brun–Titchmarsh on
a cell), the moduli with `τ_{C₀}(q) > Θ` contribute at most `K Θ⁻¹ (1 + log Q)^{4C₀²}`. -/
theorem wf_rankin_tail {Q0 : ℝ} {C0 : ℕ} {lam : ℕ → ℂ} (hQ0 : 1 ≤ Q0)
    (hwf : SpecB1B5.IsWellFactorable Q0 C0 lam) (Q : ℕ) {K Θ : ℝ} (hK : 0 ≤ K) (hΘ : 0 < Θ) :
    ∑ q ∈ (Icc 1 Q).filter (fun q => Θ < (T C0 q : ℝ)), ‖lam q‖ * (K / q.totient) ≤
      K * Θ⁻¹ * (1 + Real.log Q) ^ (4 * C0 ^ 2) := by
  have hR := DigitSums.H1.P1B1.TermFullStep1.rankin_tail (Icc 1 Q) (fun q => (T C0 q : ℝ))
    (fun q => ‖lam q‖ * (K / q.totient)) (fun q _ => by positivity) (fun q _ => by positivity) hΘ
  refine hR.trans ?_
  have hS : ∑ q ∈ Icc 1 Q, (T C0 q : ℝ) * (‖lam q‖ * (K / q.totient)) ≤
      K * (1 + Real.log Q) ^ (4 * C0 ^ 2) := by
    have h := sum_weight_div_totient_le (C0 * (2 * C0)) Q
      (fun q => K * ((T C0 q : ℝ) * ‖lam q‖)) hK (fun q hq => by
        have h1 := wf_norm_le_T hQ0 hwf (mem_Icc.mp hq).1
        have h2 : ((T C0 q : ℝ) * T (2 * C0) q) ≤ T (C0 * (2 * C0)) q := by
          exact_mod_cast T_mul_le C0 (2 * C0) q
        have h3 : (T C0 q : ℝ) * ‖lam q‖ ≤ T C0 q * T (2 * C0) q :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left (h3.trans h2) hK)
    rw [show 2 * (C0 * (2 * C0)) = 4 * C0 ^ 2 by ring] at h
    refine le_trans (le_of_eq (sum_congr rfl fun q _ => ?_)) h
    ring
  calc Θ⁻¹ * ∑ q ∈ Icc 1 Q, (T C0 q : ℝ) * (‖lam q‖ * (K / q.totient))
      ≤ Θ⁻¹ * (K * (1 + Real.log Q) ^ (4 * C0 ^ 2)) :=
        mul_le_mul_of_nonneg_left hS (inv_nonneg.2 hΘ.le)
    _ = K * Θ⁻¹ * (1 + Real.log Q) ^ (4 * C0 ^ 2) := by ring

/-- **Term-full Step 2 weight.** `∑_{w ≤ X} τ_{C₀}(w) τ(w) τ_3(w)/√w ≤ √X (1 + log X)^{6C₀}`. -/
theorem weight_I_sum_le (C0 X : ℕ) :
    ∑ w ∈ Icc 1 X, (T C0 w : ℝ) * T 2 w * T 3 w / Real.sqrt w ≤
      Real.sqrt X * (1 + Real.log X) ^ (C0 * 2 * 3) := by
  refine le_trans (sum_le_sum fun w _ => ?_) (sum_T_div_sqrt_le (C0 * 2 * 3) X)
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have h1 := T_mul_le C0 2 w
  have h2 := T_mul_le (C0 * 2) 3 w
  have : T C0 w * T 2 w * T 3 w ≤ T (C0 * 2 * 3) w :=
    (Nat.mul_le_mul_right _ h1).trans h2
  exact_mod_cast this

end DigitSums.H1.P1B1.DivisorMoments

#print axioms DigitSums.H1.P1B1.DivisorMoments.tauK_eq_T
#print axioms DigitSums.H1.P1B1.DivisorMoments.T_submul
#print axioms DigitSums.H1.P1B1.DivisorMoments.T_mul_le
#print axioms DigitSums.H1.P1B1.DivisorMoments.sum_conv_le
#print axioms DigitSums.H1.P1B1.DivisorMoments.sum_inv_totient_le_log_sq
#print axioms DigitSums.H1.P1B1.DivisorMoments.sum_T_div_totient_le
#print axioms DigitSums.H1.P1B1.DivisorMoments.sum_T_div_le
#print axioms DigitSums.H1.P1B1.DivisorMoments.sum_T_div_sqrt_le
#print axioms DigitSums.H1.P1B1.DivisorMoments.sum_T_mul_T_div_totient_le
#print axioms DigitSums.H1.P1B1.DivisorMoments.sum_weight_div_totient_le
#print axioms DigitSums.H1.P1B1.DivisorMoments.wf_norm_le_T
#print axioms DigitSums.H1.P1B1.DivisorMoments.wf_sum_div_totient_le
#print axioms DigitSums.H1.P1B1.DivisorMoments.wf_rankin_tail
#print axioms DigitSums.H1.P1B1.DivisorMoments.weight_I_sum_le
