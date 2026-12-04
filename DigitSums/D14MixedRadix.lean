/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L030 (Paper D14 / P17 `sarnak_numeration_and_cantor_divisors.tex`, Section 5):
- `mrQ`, `mrDigit`, `mrSum`: mixed-radix (Cantor series) denominators, digits, and digit sum `s_Q(n)`.
- `lem_mr_legendre` (`lem:mr_legendre`): Mixed-Radix Legendre Valuation Identity, showing
  `v_Q(n + 1) = min {j : ε_j(n) ≠ m_{j+1} - 1} = max {j : q_j ∣ (n + 1)}` and
  `s_Q(n) - s_Q(n + 1) + 1 = ∑_{j < v_Q(n + 1)} (m_{j+1} - 1)`.
- `lem_mixed_radix_kcube_iso` (`lem:mixed_radix_kcube_iso`): Universal Divisibility-Free
  Mixed-Radix `k`-Cube Isolation (`0` for `p₁`, `m_{j₂ + 1} - 1` for `p₂`).
-/
import Mathlib

set_option autoImplicit false

namespace DigitSums.D14MixedRadix

open Finset

/-! ## 1. Mixed-Radix Numeration Definitions & Basic Identities -/

/-- Mixed-radix denominators `q_0 = 1`, `q_{j+1} = q_j * m_{j+1}` (using 1-indexed radices `m (j + 1)`
to match D14 §1.1 notation `q_j = m_1 ⋯ m_j`). -/
def mrQ (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => mrQ m j * m (j + 1)

/-- The `j`-th mixed-radix digit `ε_j(n) = ⌊n / q_j⌋ mod m_{j+1}`. -/
def mrDigit (m : ℕ → ℕ) (n j : ℕ) : ℕ :=
  (n / mrQ m j) % m (j + 1)

/-- Mixed-radix digit sum `s_Q(n) = ∑_{j=0}^{n} ε_j(n)` (exact for all `n` when `m (j+1) ≥ 2`). -/
def mrSum (m : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ j ∈ range (n + 1), mrDigit m n j

lemma mrQ_pos {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m (j + 1)) (j : ℕ) : 0 < mrQ m j := by
  induction j with
  | zero => simp [mrQ]
  | succ j ih =>
    rw [mrQ]
    have := hm j
    positivity

lemma two_pow_le_mrQ {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m (j + 1)) (j : ℕ) : 2 ^ j ≤ mrQ m j := by
  induction j with
  | zero => simp [mrQ]
  | succ j ih =>
    rw [pow_succ, mrQ]
    exact Nat.mul_le_mul ih (hm j)

lemma mrQ_mono {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m (j + 1)) {a b : ℕ} (h : a ≤ b) :
    mrQ m a ≤ mrQ m b := by
  induction h with
  | refl => exact le_rfl
  | @step b h ih =>
    rw [mrQ]
    have := hm b
    calc mrQ m a ≤ mrQ m b := ih
      _ ≤ mrQ m b * m (b + 1) := Nat.le_mul_of_pos_right _ (by omega)

lemma mrQ_dvd_of_le {m : ℕ → ℕ} {a b : ℕ} (h : a ≤ b) : mrQ m a ∣ mrQ m b := by
  induction h with
  | refl => exact dvd_refl _
  | @step b h ih =>
    rw [mrQ]
    exact dvd_mul_of_dvd_left ih _

lemma lt_mrQ_succ {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m (j + 1)) (n : ℕ) : n < mrQ m (n + 1) := by
  have h1 : n < 2 ^ (n + 1) := lt_trans (Nat.lt_succ_self n) (Nat.lt_two_pow_self)
  exact lt_of_lt_of_le h1 (two_pow_le_mrQ hm (n + 1))

lemma mrDigit_eq_zero_of_lt {m : ℕ → ℕ} {n j : ℕ} (h : n < mrQ m j) : mrDigit m n j = 0 := by
  unfold mrDigit
  rw [Nat.div_eq_of_lt h, Nat.zero_mod]

lemma mrSum_eq_sum_range {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m (j + 1)) {n N : ℕ} (hN : n < mrQ m N) :
    mrSum m n = ∑ j ∈ range N, mrDigit m n j := by
  unfold mrSum
  set M := max (n + 1) N
  have h1 : ∑ j ∈ range (n + 1), mrDigit m n j = ∑ j ∈ range M, mrDigit m n j := by
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) ?_
    intro j _ hj
    rw [mem_range] at hj
    exact mrDigit_eq_zero_of_lt (lt_of_lt_of_le (lt_mrQ_succ hm n) (mrQ_mono hm (by omega)))
  have h2 : ∑ j ∈ range N, mrDigit m n j = ∑ j ∈ range M, mrDigit m n j := by
    refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) ?_
    intro j _ hj
    rw [mem_range] at hj
    exact mrDigit_eq_zero_of_lt (lt_of_lt_of_le hN (mrQ_mono hm (by omega)))
  rw [h1, h2]

/-- Shifted mixed-radix profile `m' j := m (j₀ + j)`. -/
def mrShift (m : ℕ → ℕ) (j₀ : ℕ) : ℕ → ℕ := fun j => m (j₀ + j)

lemma mrQ_add (m : ℕ → ℕ) (a b : ℕ) : mrQ m (a + b) = mrQ m a * mrQ (mrShift m a) b := by
  induction b with
  | zero => simp [mrQ]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, mrQ, mrQ, ih, mul_assoc]
    rfl

lemma mrDigit_add_mul_mrQ {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m (j + 1)) (k a b : ℕ) (ha : a < mrQ m k) :
    (∀ j < k, mrDigit m (a + b * mrQ m k) j = mrDigit m a j) ∧
    (∀ j, mrDigit m (a + b * mrQ m k) (k + j) = mrDigit (mrShift m k) b j) := by
  constructor
  · intro j hj
    unfold mrDigit
    obtain ⟨c, hc⟩ := mrQ_dvd_of_le (m := m) (show j + 1 ≤ k by omega)
    rw [mrQ] at hc
    have hq_pos : 0 < mrQ m j := mrQ_pos hm j
    have hdiv : (a + b * mrQ m k) / mrQ m j = a / mrQ m j + b * c * m (j + 1) := by
      have heq : a + b * mrQ m k = a + (b * c * m (j + 1)) * mrQ m j := by
        rw [hc]; ring
      rw [heq, Nat.add_mul_div_right _ _ hq_pos]
    rw [hdiv, Nat.add_mul_mod_self_right]
  · intro j
    unfold mrDigit
    rw [mrQ_add]
    have hq_pos : 0 < mrQ m k := mrQ_pos hm k
    rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hq_pos, Nat.div_eq_of_lt ha, zero_add]
    rfl

/-- Additive splitting of `mrSum` at a carry-free boundary `k`: if `a < q_k`, then
`s_Q(a + b q_k) = s_Q(a) + s_{Q'}(b)` where `Q'` is the profile shifted by `k`. -/
lemma mrSum_add_mul_mrQ {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m (j + 1)) (k a b : ℕ) (ha : a < mrQ m k) :
    mrSum m (a + b * mrQ m k) = mrSum m a + mrSum (mrShift m k) b := by
  have hm' : ∀ j, 2 ≤ mrShift m k (j + 1) := fun j => hm (k + j)
  set N := b + 1
  have hb : b < mrQ (mrShift m k) N := lt_mrQ_succ hm' b
  have htot : a + b * mrQ m k < mrQ m (k + N) := by
    rw [mrQ_add]
    have : (b + 1) * mrQ m k ≤ mrQ (mrShift m k) N * mrQ m k := Nat.mul_le_mul_right _ hb
    nlinarith
  rw [mrSum_eq_sum_range hm htot, mrSum_eq_sum_range hm ha, mrSum_eq_sum_range hm' hb,
    Finset.sum_range_add]
  obtain ⟨hlo, hhi⟩ := mrDigit_add_mul_mrQ hm k a b ha
  congr 1
  · exact Finset.sum_congr rfl fun j hj => hlo j (mem_range.mp hj)
  · exact Finset.sum_congr rfl fun j _ => hhi j

/-! ## 2. Lemma `lem:mr_legendre`: Mixed-Radix Legendre Valuation Identity -/

/-- Existence of a non-maximal digit for any `n` under `m (j + 1) ≥ 2`. -/
lemma exists_mrDigit_ne_max {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m (j + 1)) (n : ℕ) :
    ∃ j : ℕ, mrDigit m n j ≠ m (j + 1) - 1 := by
  refine ⟨n + 1, ?_⟩
  rw [mrDigit_eq_zero_of_lt (lt_mrQ_succ hm n)]
  have := hm (n + 1)
  omega

/-- Mixed-radix valuation `v_Q(n + 1) = min {j ≥ 0 : ε_j(n) ≠ m_{j+1} - 1}`. -/
noncomputable def mrVal (m : ℕ → ℕ) (hm : ∀ j, 2 ≤ m (j + 1)) (n : ℕ) : ℕ :=
  Nat.find (exists_mrDigit_ne_max hm n)

/-- **Paper: D14 §5, Lemma `lem:mr_legendre` (Mixed-Radix Legendre Valuation Identity)**:
For every `n : ℕ` and mixed-radix profile `m` with `m (j + 1) ≥ 2`:
1. `v := mrVal m hm n` satisfies `∀ j, j ≤ v ↔ mrQ m j ∣ (n + 1)` (i.e., `v = max {j : q_j ∣ (n + 1)}`).
2. `(mrSum m n : ℤ) - (mrSum m (n + 1) : ℤ) + 1 = ∑ j ∈ range v, ((m (j + 1) - 1 : ℕ) : ℤ)`. -/
theorem lem_mr_legendre {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m (j + 1)) (n : ℕ) :
    let v := mrVal m hm n
    (∀ j, j ≤ v ↔ mrQ m j ∣ (n + 1)) ∧
    ((mrSum m n : ℤ) - (mrSum m (n + 1) : ℤ) + 1 =
      ∑ j ∈ range v, ((m (j + 1) - 1 : ℕ) : ℤ)) := by
  intro v
  have hv_ne : mrDigit m n v ≠ m (v + 1) - 1 := Nat.find_spec (exists_mrDigit_ne_max hm n)
  have hv_lt : ∀ j < v, mrDigit m n j = m (j + 1) - 1 := by
    intro j hj
    by_contra hne
    exact Nat.find_min (exists_mrDigit_ne_max hm n) hj hne
  -- Key characterization: mrQ m j ∣ (n + 1) ↔ ∀ i < j, mrDigit m n i = m (i + 1) - 1
  have hdvd_iff : ∀ j, mrQ m j ∣ (n + 1) ↔ ∀ i < j, mrDigit m n i = m (i + 1) - 1 := by
    intro j
    induction j with
    | zero => simp [mrQ]
    | succ j ih =>
      constructor
      · intro hdvd i hi
        have hdvd_j : mrQ m j ∣ (n + 1) := dvd_trans (mrQ_dvd_of_le (Nat.le_succ j)) hdvd
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
        · exact (ih.mp hdvd_j) i hlt
        · -- Since mrQ m i ∣ n + 1 and mrQ m (i + 1) ∣ n + 1, we get (n / q_i + 1) % m(i+1) = 0
          rcases hdvd with ⟨k, hk⟩
          have hq_pos : 0 < mrQ m i := mrQ_pos hm i
          have hm_pos : 0 < m (i + 1) := by have := hm i; omega
          have hmul : n + 1 = k * m (i + 1) * mrQ m i := by
            rw [hk, mrQ]; ring
          have hk_pos : 1 ≤ k := by
            by_contra hk0; push Not at hk0
            have : k = 0 := by omega
            subst this; simp at hmul
          have hdiv : n / mrQ m i = k * m (i + 1) - 1 := by
            have h1 : n = mrQ m i * (k * m (i + 1) - 1) + (mrQ m i - 1) := by
              have hkm : 1 ≤ k * m (i + 1) := Nat.mul_pos hk_pos hm_pos
              zify [hkm, hq_pos]; linarith
            conv_lhs => rw [h1]
            rw [Nat.mul_add_div hq_pos, Nat.div_eq_of_lt (by omega : mrQ m i - 1 < mrQ m i), add_zero]
          unfold mrDigit
          rw [hdiv]
          have hkm : 1 ≤ k * m (i + 1) := Nat.mul_pos hk_pos hm_pos
          have hrew : k * m (i + 1) - 1 = (k - 1) * m (i + 1) + (m (i + 1) - 1) := by
            zify [hk_pos, hm_pos, hkm]; ring
          rw [hrew, mul_comm (k - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      · intro hall
        have hdvd_j : mrQ m j ∣ (n + 1) := ih.mpr fun i hi => hall i (Nat.lt_succ_of_lt hi)
        rcases hdvd_j with ⟨c, hc⟩
        have hq_pos : 0 < mrQ m j := mrQ_pos hm j
        have hc_pos : 1 ≤ c := by
          by_contra hc0; push Not at hc0
          have : c = 0 := by omega
          subst this; simp at hc
        have hdiv : n / mrQ m j = c - 1 := by
          have h1 : n = mrQ m j * (c - 1) + (mrQ m j - 1) := by
            zify [hc_pos, hq_pos]; linarith
          conv_lhs => rw [h1]
          rw [Nat.mul_add_div hq_pos, Nat.div_eq_of_lt (by omega : mrQ m j - 1 < mrQ m j), add_zero]
        have hdig := hall j (Nat.lt_succ_self j)
        unfold mrDigit at hdig
        rw [hdiv] at hdig
        have hm_pos : 0 < m (j + 1) := by have := hm j; omega
        have hdvd_c : m (j + 1) ∣ c := by
          have hmod : c % m (j + 1) = 0 := by
            have h1 : c = (c - 1) + 1 := by omega
            rw [h1, Nat.add_mod, hdig]
            have : m (j + 1) - 1 + 1 % m (j + 1) = m (j + 1) := by
              rw [Nat.mod_eq_of_lt (by have := hm j; omega)]; omega
            rw [this, Nat.mod_self]
          exact Nat.dvd_of_mod_eq_zero hmod
        rcases hdvd_c with ⟨d, hd⟩
        refine ⟨d, ?_⟩
        rw [hc, hd, mrQ]; ring
  have hchar : ∀ j, j ≤ v ↔ mrQ m j ∣ (n + 1) := by
    intro j
    rw [hdvd_iff]
    constructor
    · intro hle i hi; exact hv_lt i (lt_of_lt_of_le hi hle)
    · intro hall
      by_contra hgt; push Not at hgt
      exact hv_ne (hall v hgt)
  refine ⟨hchar, ?_⟩
  -- Digit-by-digit comparison between n and n + 1
  have hq_v_dvd : mrQ m v ∣ (n + 1) := (hchar v).mp le_rfl
  rcases hq_v_dvd with ⟨c, hc⟩
  have hqv_pos : 0 < mrQ m v := mrQ_pos hm v
  have hc_pos : 1 ≤ c := by
    by_contra hc0; push Not at hc0
    have : c = 0 := by omega
    subst this; simp at hc
  have hn_split : n = (mrQ m v - 1) + (c - 1) * mrQ m v := by
    zify [hc_pos, hqv_pos]; linarith
  have hn1_split : n + 1 = 0 + c * mrQ m v := by linarith
  have hsum_n : mrSum m n = mrSum m (mrQ m v - 1) + mrSum (mrShift m v) (c - 1) := by
    conv_lhs => rw [hn_split]
    exact mrSum_add_mul_mrQ hm v (mrQ m v - 1) (c - 1) (by omega)
  have hsum_n1 : mrSum m (n + 1) = mrSum m 0 + mrSum (mrShift m v) c := by
    conv_lhs => rw [hn1_split]
    exact mrSum_add_mul_mrQ hm v 0 c hqv_pos
  have hsum0 : mrSum m 0 = 0 := by simp [mrSum, mrDigit]
  have hsum_max : mrSum m (mrQ m v - 1) = ∑ j ∈ range v, (m (j + 1) - 1) := by
    rw [mrSum_eq_sum_range hm (by omega : mrQ m v - 1 < mrQ m v)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < v := mem_range.mp hj
    have heq := (mrDigit_add_mul_mrQ hm v (mrQ m v - 1) (c - 1) (by omega)).1 j hjlt
    rw [← hn_split] at heq
    rw [← heq, hv_lt j hjlt]
  -- For the shifted profile at c - 1 vs c: digit 0 of c - 1 is < m(v+1) - 1!
  have hc_mod_lt : (c - 1) % m (v + 1) < m (v + 1) - 1 := by
    have hdig0 : mrDigit (mrShift m v) (c - 1) 0 = mrDigit m n v := by
      have := (mrDigit_add_mul_mrQ hm v (mrQ m v - 1) (c - 1) (by omega)).2 0
      rw [← hn_split, add_zero] at this
      exact this.symm
    have hlt : mrDigit m n v < m (v + 1) := Nat.mod_lt _ (by have := hm v; omega)
    have h0 : mrDigit (mrShift m v) (c - 1) 0 = (c - 1) % m (v + 1) := by
      unfold mrDigit mrShift; simp [mrQ]
    omega
  have hsum_c : mrSum (mrShift m v) c = mrSum (mrShift m v) (c - 1) + 1 := by
    have hm' : ∀ j, 2 ≤ mrShift m v (j + 1) := fun j => hm (v + j)
    have hq1 : mrQ (mrShift m v) 1 = m (v + 1) := by simp [mrQ, mrShift]
    set r := (c - 1) % m (v + 1)
    set q := (c - 1) / m (v + 1)
    have hc1_eq : c - 1 = r + q * mrQ (mrShift m v) 1 := by
      rw [hq1, mul_comm]; exact (Nat.div_add_mod (c - 1) (m (v + 1))).symm.trans (add_comm _ _)
    have hc_eq : c = (r + 1) + q * mrQ (mrShift m v) 1 := by omega
    have hr_lt : r < mrQ (mrShift m v) 1 := by rw [hq1]; exact Nat.mod_lt _ (by have := hm v; omega)
    have hr1_lt : r + 1 < mrQ (mrShift m v) 1 := by rw [hq1]; omega
    conv_lhs => rw [hc_eq]
    conv_rhs => rw [hc1_eq]
    rw [mrSum_add_mul_mrQ hm' 1 (r + 1) q hr1_lt, mrSum_add_mul_mrQ hm' 1 r q hr_lt]
    have hsr : mrSum (mrShift m v) r = r := by
      rw [mrSum_eq_sum_range hm' hr_lt, Finset.sum_range_one]
      unfold mrDigit mrShift; simp [mrQ]; exact Nat.mod_eq_of_lt (by rw [hq1] at hr_lt; exact hr_lt)
    have hsr1 : mrSum (mrShift m v) (r + 1) = r + 1 := by
      rw [mrSum_eq_sum_range hm' hr1_lt, Finset.sum_range_one]
      unfold mrDigit mrShift; simp [mrQ]; exact Nat.mod_eq_of_lt (by rw [hq1] at hr1_lt; exact hr1_lt)
    rw [hsr, hsr1]; omega
  rw [hsum_n, hsum_n1, hsum0, zero_add, hsum_max, hsum_c]
  push_cast; ring

/-! ## 3. Lemma `lem:mixed_radix_kcube_iso`: Divisibility-Free Mixed-Radix `k`-Cube Isolation -/

/-- Alternating `k`-cube difference `Δ_h^{(k)} f(x) = ∑_{ω : Fin k → Bool} (-1)^{|ω|} f(x + ∑_{r: ω r} h r)`. -/
def kCubeDiff (k : ℕ) (f : ℕ → ℤ) (h : Fin k → ℕ) (x : ℕ) : ℤ :=
  ∑ ω : Fin k → Bool,
    (-1 : ℤ) ^ ((Finset.univ.filter (fun r => ω r = true)).card) *
      f (x + ∑ r ∈ Finset.univ.filter (fun r => ω r = true), h r)

/-- Helper: `∑_{ω : Fin k → Bool} (-1)^{|ω|} = 0` for `k ≥ 1`. -/
lemma sum_sign_bool_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    ∑ ω : Fin k → Bool, (-1 : ℤ) ^ ((Finset.univ.filter (fun r => ω r = true)).card) = 0 := by
  set r0 : Fin k := ⟨0, hk⟩
  -- Involution flipping coordinate r0 negates (-1)^{|ω|}
  have hflip : ∀ ω : Fin k → Bool,
      (-1 : ℤ) ^ ((Finset.univ.filter (fun r => Function.update ω r0 (!ω r0) r = true)).card) =
      -((-1 : ℤ) ^ ((Finset.univ.filter (fun r => ω r = true)).card)) := by
    intro ω
    by_cases h0 : ω r0 = true
    · have hcard : (Finset.univ.filter (fun r => Function.update ω r0 (!ω r0) r = true)).card + 1 =
          (Finset.univ.filter (fun r => ω r = true)).card := by
        have hsub : Finset.univ.filter (fun r => ω r = true) =
            insert r0 (Finset.univ.filter (fun r => Function.update ω r0 (!ω r0) r = true)) := by
          ext r; simp only [mem_filter, mem_univ, true_and, mem_insert]
          by_cases hr : r = r0
          · subst hr; simp [h0]
          · simp [hr]
        have hnot : r0 ∉ Finset.univ.filter (fun r => Function.update ω r0 (!ω r0) r = true) := by
          simp [h0]
        rw [hsub, Finset.card_insert_of_notMem hnot]
      rw [← hcard, pow_succ]; ring
    · have h0f : ω r0 = false := Bool.eq_false_iff.mpr h0
      have hcard : (Finset.univ.filter (fun r => Function.update ω r0 (!ω r0) r = true)).card =
          (Finset.univ.filter (fun r => ω r = true)).card + 1 := by
        have hsub : Finset.univ.filter (fun r => Function.update ω r0 (!ω r0) r = true) =
            insert r0 (Finset.univ.filter (fun r => ω r = true)) := by
          ext r; simp only [mem_filter, mem_univ, true_and, mem_insert]
          by_cases hr : r = r0
          · subst hr; simp [h0f]
          · simp [hr]
        have hnot : r0 ∉ Finset.univ.filter (fun r => ω r = true) := by simp [h0f]
        rw [hsub, Finset.card_insert_of_notMem hnot]
      rw [hcard, pow_succ]; ring
  have hsum_neg : (∑ ω : Fin k → Bool, (-1 : ℤ) ^ ((Finset.univ.filter (fun r => ω r = true)).card)) =
      -(∑ ω : Fin k → Bool, (-1 : ℤ) ^ ((Finset.univ.filter (fun r => ω r = true)).card)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun ω _ => Function.update ω r0 (!ω r0)) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro ω₁ _ ω₂ _ heq
      ext r
      by_cases hr : r = r0
      · subst hr
        have h := congrFun heq r0
        simp only [Function.update_self] at h
        cases h1 : ω₁ r0 <;> cases h2 : ω₂ r0 <;> simp_all
      · have := congrFun heq r
        simpa [Function.update_of_ne hr] using this
    · intro ω _
      refine ⟨Function.update ω r0 (!ω r0), mem_univ _, ?_⟩
      ext r
      by_cases hr : r = r0
      · subst hr; simp
      · simp [Function.update_of_ne hr]
    · intro ω _; have := hflip ω; omega
  omega

/-- Helper: if `g ω = c₀` for `ω = 0` and `g ω = c₁` for `ω ≠ 0`, then
`∑_ω (-1)^{|ω|} g ω = c₀ - c₁` for `k ≥ 1`. -/
lemma sum_sign_bool_two_val {k : ℕ} (hk : 1 ≤ k) (g : (Fin k → Bool) → ℤ) (c₀ c₁ : ℤ)
    (h0 : g (fun _ => false) = c₀)
    (hne : ∀ ω, ω ≠ (fun _ => false) → g ω = c₁) :
    ∑ ω : Fin k → Bool, (-1 : ℤ) ^ ((Finset.univ.filter (fun r => ω r = true)).card) * g ω = c₀ - c₁ := by
  have hrew : ∀ ω : Fin k → Bool,
      (-1 : ℤ) ^ ((Finset.univ.filter (fun r => ω r = true)).card) * g ω =
      (-1 : ℤ) ^ ((Finset.univ.filter (fun r => ω r = true)).card) * c₁ +
      if ω = (fun _ => false) then (c₀ - c₁) else 0 := by
    intro ω
    by_cases h : ω = (fun _ => false)
    · subst h; simp [h0]
    · simp [h, hne ω h]
  rw [Finset.sum_congr rfl fun ω _ => hrew ω, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_sign_bool_eq_zero hk, zero_mul, zero_add, Finset.sum_ite_eq']
  simp

set_option maxHeartbeats 600000 in
/-- **Paper: D14 §5, Lemma `lem:mixed_radix_kcube_iso`
(Universal Divisibility-Free Mixed-Radix `k`-Cube Isolation)**:
Under the exact parameter conditions of Lemma `lem:mixed_radix_kcube_iso`, there exist block
values `y_A, y_B` (namely `(Q₁/Q₀) * (w₁ + t_⋄ * M_split)` with `t_A = 0` and
`p₂ * t_B ≡ m_{j₂+1} - 1 [MOD m_{j₂+1} m_{j₂+2}]`) such that for every exterior
`n_lo < Q₀`, `n_hi : ℕ`, and every `h : Fin k → ℕ` with block value `Q₁ / Q₀` on `[j₀, j₃)`
(i.e. `h r = h_lo r + Q₁ + h_hi r * Q₃` with `h_lo r < Q₀`), setting
`n_A = n_lo + y_A * Q₀ + n_hi * Q₃` and `n_B = n_lo + y_B * Q₀ + n_hi * Q₃`:
- `Δ_h^{(k)} (s_Q ∘ (p₁ * ·)) n_B - Δ_h^{(k)} (s_Q ∘ (p₁ * ·)) n_A = 0`,
- `Δ_h^{(k)} (s_Q ∘ (p₂ * ·)) n_B - Δ_h^{(k)} (s_Q ∘ (p₂ * ·)) n_A = m (j₂ + 1) - 1`. -/
theorem lem_mixed_radix_kcube_iso {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m (j + 1))
    {k p₁ p₂ j₀ j₁ j₂ j₃ : ℕ}
    (hk : 1 ≤ k) (hp₁ : 1 ≤ p₁) (hp12 : p₁ < p₂)
    (hj01 : j₀ < j₁) (hj12 : j₁ < j₂) (hj23 : j₂ + 2 ≤ j₃)
    (hQ01 : (k + 1) * p₂ < mrQ m j₁ / mrQ m j₀)
    (hMsplit : k * p₂ ^ 2 < mrQ m j₂ / mrQ m j₁)
    (hcop : Nat.Coprime p₂ (m (j₂ + 1) * m (j₂ + 2))) :
    let Q₀ := mrQ m j₀
    let Q₁ := mrQ m j₁
    let Q₂ := mrQ m j₂
    let Q₃ := mrQ m j₃
    let M_split := Q₂ / Q₁
    let w₁ := (M_split - 1) / p₂
    ∃ t_B : ℕ, t_B < m (j₂ + 1) * m (j₂ + 2) ∧
      (p₂ * t_B) % (m (j₂ + 1) * m (j₂ + 2)) = m (j₂ + 1) - 1 ∧
      let z_A := w₁
      let z_B := w₁ + t_B * M_split
      let y_A := (Q₁ / Q₀) * z_A
      let y_B := (Q₁ / Q₀) * z_B
      (p₂ * (max z_A z_B + k) < Q₃ / Q₁ →
        ∀ (n_lo n_hi : ℕ) (h_lo h_hi : Fin k → ℕ),
          n_lo < Q₀ → (∀ r, h_lo r < Q₀) →
          let n_A := n_lo + y_A * Q₀ + n_hi * Q₃
          let n_B := n_lo + y_B * Q₀ + n_hi * Q₃
          let h : Fin k → ℕ := fun r => h_lo r + Q₁ + h_hi r * Q₃
          kCubeDiff k (fun x => (mrSum m (p₁ * x) : ℤ)) h n_B -
            kCubeDiff k (fun x => (mrSum m (p₁ * x) : ℤ)) h n_A = 0 ∧
          kCubeDiff k (fun x => (mrSum m (p₂ * x) : ℤ)) h n_B -
            kCubeDiff k (fun x => (mrSum m (p₂ * x) : ℤ)) h n_A = ((m (j₂ + 1) - 1 : ℕ) : ℤ)) := by
  intro Q₀ Q₁ Q₂ Q₃ M_split w₁
  -- Solve p₂ * t_B ≡ m (j₂ + 1) - 1 [MOD M_mod] using Nat.Coprime
  set M_mod := m (j₂ + 1) * m (j₂ + 2)
  have hM_mod_pos : 0 < M_mod := by
    have h1 := hm j₂; have h2 := hm (j₂ + 1); positivity
  have hm1_lt : m (j₂ + 1) - 1 < M_mod := by
    have h1 : 2 ≤ m (j₂ + 1) := hm j₂
    have h2 : 2 ≤ m (j₂ + 2) := hm (j₂ + 1)
    dsimp [M_mod]
    calc m (j₂ + 1) - 1 < m (j₂ + 1) := by omega
      _ ≤ m (j₂ + 1) * m (j₂ + 2) := Nat.le_mul_of_pos_right _ (by omega)
  -- Construct inverse of p₂ mod M_mod via ZMod
  have hunit : IsUnit (p₂ : ZMod M_mod) := (ZMod.isUnit_iff_coprime p₂ M_mod).mpr hcop
  set t_B := (((hunit.unit⁻¹ : (ZMod M_mod)ˣ) : ZMod M_mod) * ((m (j₂ + 1) - 1 : ℕ) : ZMod M_mod)).val
  have htB_lt : t_B < M_mod := by
    have : NeZero M_mod := ⟨hM_mod_pos.ne'⟩
    exact ZMod.val_lt _
  have htB_mod : (p₂ * t_B) % M_mod = m (j₂ + 1) - 1 := by
    have : NeZero M_mod := ⟨hM_mod_pos.ne'⟩
    have hZ : ((p₂ * t_B : ℕ) : ZMod M_mod) = ((m (j₂ + 1) - 1 : ℕ) : ZMod M_mod) := by
      push_cast
      dsimp [t_B]
      rw [ZMod.natCast_zmod_val, ← mul_assoc]
      have hinv : (p₂ : ZMod M_mod) * ((hunit.unit⁻¹ : (ZMod M_mod)ˣ) : ZMod M_mod) = 1 := by
        simp
      rw [hinv, one_mul]
    have hval := congrArg ZMod.val hZ
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hm1_lt] at hval
    exact hval
  refine ⟨t_B, htB_lt, htB_mod, ?_⟩
  intro z_A z_B y_A y_B hQ3 n_lo n_hi h_lo h_hi hn_lo hh_lo n_A n_B h
  -- Exact divisibility relations Q₀ ∣ Q₁ ∣ Q₂ ∣ Q₃
  have hQ0_pos : 0 < Q₀ := mrQ_pos hm j₀
  have hQ1_pos : 0 < Q₁ := mrQ_pos hm j₁
  have hQ2_pos : 0 < Q₂ := mrQ_pos hm j₂
  have hQ3_pos : 0 < Q₃ := mrQ_pos hm j₃
  have hQ1_eq : (Q₁ / Q₀) * Q₀ = Q₁ := Nat.div_mul_cancel (mrQ_dvd_of_le hj01.le)
  have hQ2_eq : M_split * Q₁ = Q₂ := Nat.div_mul_cancel (mrQ_dvd_of_le hj12.le)
  have hQ3_eq : (Q₃ / Q₁) * Q₁ = Q₃ := Nat.div_mul_cancel (mrQ_dvd_of_le (by omega : j₁ ≤ j₃))
  have hQ3_Q2 : (Q₃ / Q₂) * Q₂ = Q₃ := Nat.div_mul_cancel (mrQ_dvd_of_le (by omega : j₂ ≤ j₃))
  have hMsplit' : k * p₂ ^ 2 < M_split := hMsplit
  have hM_split_pos : 0 < M_split := by
    have : 1 ≤ k * p₂ ^ 2 := by nlinarith
    omega
  -- Key arithmetic on w₁:
  -- For 0 ≤ i ≤ k: p₁ * (w₁ + i) < M_split, while p₂ * w₁ < M_split and M_split ≤ p₂ * (w₁ + i) < 2 * M_split for 1 ≤ i ≤ k
  have hp1_div : ∀ i ≤ k, p₁ * (w₁ + i) / M_split = 0 := by
    intro i hi
    apply Nat.div_eq_of_lt
    have hw1 : p₂ * w₁ ≤ M_split - 1 := Nat.mul_div_le (M_split - 1) p₂
    have hmul : p₂ * (p₁ * (w₁ + i)) < p₂ * M_split := by
      have h1 : p₂ * (p₁ * (w₁ + i)) = p₁ * (p₂ * w₁) + p₂ * p₁ * i := by ring
      rw [h1]
      have h2 : p₁ * (p₂ * w₁) ≤ (p₂ - 1) * (M_split - 1) :=
        Nat.mul_le_mul (by omega) hw1
      have h3 : p₂ * p₁ * i ≤ p₂ * p₂ * k := Nat.mul_le_mul (Nat.mul_le_mul_left p₂ hp12.le) hi
      have h4 : (p₂ - 1) * (M_split - 1) + p₂ * p₂ * k < p₂ * M_split := by
        zify [show 1 ≤ p₂ by omega, hM_split_pos]
        have hMs : (k : ℤ) * (p₂ : ℤ) ^ 2 + 1 ≤ (M_split : ℤ) := by exact_mod_cast hMsplit'
        nlinarith
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hp2_div0 : p₂ * w₁ / M_split = 0 := by
    apply Nat.div_eq_of_lt
    have hw1 : p₂ * w₁ ≤ M_split - 1 := Nat.mul_div_le (M_split - 1) p₂
    omega
  have hp2_div_pos : ∀ i, 1 ≤ i → i ≤ k → p₂ * (w₁ + i) / M_split = 1 := by
    intro i hi1 hik
    have hlo : M_split ≤ p₂ * (w₁ + i) := by
      have hrem : M_split - 1 < p₂ * w₁ + p₂ := by
        have h := Nat.div_add_mod (M_split - 1) p₂
        have hmod : (M_split - 1) % p₂ < p₂ := Nat.mod_lt _ (by omega)
        change p₂ * w₁ + (M_split - 1) % p₂ = M_split - 1 at h
        omega
      have : p₂ * (w₁ + 1) ≤ p₂ * (w₁ + i) := Nat.mul_le_mul_left p₂ (by omega)
      have : p₂ * (w₁ + 1) = p₂ * w₁ + p₂ := by ring
      omega
    have hhi : p₂ * (w₁ + i) < 2 * M_split := by
      have hw1 : p₂ * w₁ ≤ M_split - 1 := Nat.mul_div_le (M_split - 1) p₂
      have hpi : p₂ * i ≤ k * p₂ ^ 2 := by
        have h1 : p₂ * i ≤ p₂ * k := Nat.mul_le_mul_left p₂ hik
        have h2 : p₂ * k ≤ k * p₂ ^ 2 := by
          have : 1 ≤ p₂ := by omega
          calc p₂ * k = k * p₂ := mul_comm _ _
            _ = k * (p₂ * 1) := by ring
            _ ≤ k * (p₂ * p₂) := Nat.mul_le_mul_left k (Nat.mul_le_mul_left p₂ this)
            _ = k * p₂ ^ 2 := by ring
        exact le_trans h1 h2
      have : p₂ * (w₁ + i) = p₂ * w₁ + p₂ * i := by ring
      omega
    have h1 : p₂ * (w₁ + i) = M_split + (p₂ * (w₁ + i) - M_split) := by omega
    rw [h1, Nat.add_div_left _ hM_split_pos, Nat.div_eq_of_lt (by omega)]
  -- Unified carry-free decomposition of mrSum m (p_ℓ * (n_⋄ + ∑_ω h)) for ℓ ∈ {p₁, p₂} and ⋄ ∈ {A, B}
  have hdecomp : ∀ (p : ℕ), p ≤ p₂ → ∀ (z t : ℕ), z = w₁ + t * M_split → z ≤ max z_A z_B →
      ∀ (ω : Fin k → Bool),
        let cnt := (Finset.univ.filter (fun r => ω r = true)).card
        let L_lo := p * (n_lo + ∑ r ∈ Finset.univ.filter (fun r => ω r = true), h_lo r)
        let H_hi := p * (n_hi + ∑ r ∈ Finset.univ.filter (fun r => ω r = true), h_hi r)
        let n_val := n_lo + ((Q₁ / Q₀) * z) * Q₀ + n_hi * Q₃
        mrSum m (p * (n_val + ∑ r ∈ Finset.univ.filter (fun r => ω r = true), h r)) =
          mrSum m L_lo +
          mrSum (mrShift m j₁) ((p * (w₁ + cnt)) % M_split) +
          mrSum (mrShift m j₂) (p * t + (p * (w₁ + cnt)) / M_split) +
          mrSum (mrShift m j₃) H_hi := by
    intro p hp z t hz hz_le ω cnt L_lo H_hi n_val
    have hcnt_le : cnt ≤ k := by
      calc cnt ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = k := by simp
    -- Bound L_lo < Q₁
    have hL_lt : L_lo < Q₁ := by
      have hsum_lo : ∑ r ∈ Finset.univ.filter (fun r => ω r = true), h_lo r ≤ cnt * Q₀ := by
        calc ∑ r ∈ Finset.univ.filter (fun r => ω r = true), h_lo r
            ≤ ∑ _r ∈ Finset.univ.filter (fun r => ω r = true), Q₀ :=
              Finset.sum_le_sum fun r _ => (hh_lo r).le
          _ = cnt * Q₀ := by simp [cnt]
      have h1 : n_lo + ∑ r ∈ Finset.univ.filter (fun r => ω r = true), h_lo r < (k + 1) * Q₀ := by
        have hle : cnt * Q₀ ≤ k * Q₀ := Nat.mul_le_mul_right _ hcnt_le
        have hmul : (k + 1) * Q₀ = Q₀ + k * Q₀ := by ring
        omega
      calc L_lo ≤ p₂ * (n_lo + ∑ r ∈ Finset.univ.filter (fun r => ω r = true), h_lo r) :=
            Nat.mul_le_mul_right _ hp
        _ < p₂ * ((k + 1) * Q₀) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
        _ = ((k + 1) * p₂) * Q₀ := by ring
        _ ≤ (Q₁ / Q₀) * Q₀ := Nat.mul_le_mul_right _ hQ01.le
        _ = Q₁ := hQ1_eq
    -- Express p * (n_val + ∑ h) = L_lo + (p * (z + cnt)) * Q₁ + H_hi * Q₃
    have hsum_h : ∑ r ∈ Finset.univ.filter (fun r => ω r = true), h r =
        (∑ r ∈ Finset.univ.filter (fun r => ω r = true), h_lo r) +
        cnt * Q₁ +
        (∑ r ∈ Finset.univ.filter (fun r => ω r = true), h_hi r) * Q₃ := by
      dsimp [h]
      simp_rw [Finset.sum_add_distrib]
      rw [Finset.sum_const, smul_eq_mul, ← Finset.sum_mul]
    have hmain_eq : p * (n_val + ∑ r ∈ Finset.univ.filter (fun r => ω r = true), h r) =
        (L_lo + (p * (z + cnt)) * Q₁) + H_hi * Q₃ := by
      dsimp [n_val, L_lo, H_hi]
      rw [hsum_h, mul_assoc (Q₁ / Q₀) z Q₀, mul_comm z Q₀, ← mul_assoc (Q₁ / Q₀) Q₀ z, hQ1_eq]
      ring
    -- Bound L_lo + p * (z + cnt) * Q₁ < Q₃
    have hmid_lt : L_lo + (p * (z + cnt)) * Q₁ < Q₃ := by
      have hpz : p * (z + cnt) + 1 ≤ Q₃ / Q₁ := by
        have : p * (z + cnt) ≤ p₂ * (max z_A z_B + k) :=
          Nat.mul_le_mul hp (Nat.add_le_add hz_le hcnt_le)
        omega
      calc L_lo + (p * (z + cnt)) * Q₁
          < Q₁ + (p * (z + cnt)) * Q₁ := Nat.add_lt_add_right hL_lt _
        _ = (p * (z + cnt) + 1) * Q₁ := by ring
        _ ≤ (Q₃ / Q₁) * Q₁ := Nat.mul_le_mul_right _ hpz
        _ = Q₃ := hQ3_eq
    rw [hmain_eq, mrSum_add_mul_mrQ hm j₃ _ H_hi hmid_lt,
      mrSum_add_mul_mrQ hm j₁ L_lo (p * (z + cnt)) hL_lt]
    -- Now split p * (z + cnt) at boundary j₂ - j₁ in mrShift m j₁
    have hm1 : ∀ j, 2 ≤ mrShift m j₁ (j + 1) := fun j => hm (j₁ + j)
    have hQ_shift : mrQ (mrShift m j₁) (j₂ - j₁) = M_split := by
      have h := mrQ_add m j₁ (j₂ - j₁)
      rw [Nat.add_sub_of_le hj12.le] at h
      have hmul : Q₁ * M_split = Q₁ * mrQ (mrShift m j₁) (j₂ - j₁) := by
        rw [mul_comm, hQ2_eq, ← h]
      exact Nat.eq_of_mul_eq_mul_left hQ1_pos hmul.symm
    have hrem_lt : (p * (w₁ + cnt)) % M_split < mrQ (mrShift m j₁) (j₂ - j₁) := by
      rw [hQ_shift]; exact Nat.mod_lt _ hM_split_pos
    have hdiv_eq : p * (z + cnt) =
        (p * (w₁ + cnt)) % M_split + (p * t + (p * (w₁ + cnt)) / M_split) * mrQ (mrShift m j₁) (j₂ - j₁) := by
      rw [hQ_shift, hz]
      have hdm := Nat.div_add_mod (p * (w₁ + cnt)) M_split
      have h1 : p * (w₁ + t * M_split + cnt) = p * (w₁ + cnt) + (p * t) * M_split := by ring
      rw [h1]
      conv_lhs => rw [← hdm]
      ring
    have hshift2 : mrShift (mrShift m j₁) (j₂ - j₁) = mrShift m j₂ := by
      ext j; simp [mrShift, Nat.add_sub_of_le hj12.le, ← add_assoc]
    rw [hdiv_eq, mrSum_add_mul_mrQ hm1 (j₂ - j₁) _ _ hrem_lt, hshift2]
    ring
  -- Now prove both identities!
  constructor
  · -- p₁ case: difference between B and A is independent of ω, so ∑ (-1)^{|ω|} const = 0
    unfold kCubeDiff
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ ω : Fin k → Bool,
        (-1 : ℤ) ^ ((Finset.univ.filter (fun r => ω r = true)).card) * (mrSum m (p₁ * (n_B + ∑ r ∈ Finset.univ.filter (fun r => ω r = true), h r)) : ℤ) -
        (-1 : ℤ) ^ ((Finset.univ.filter (fun r => ω r = true)).card) * (mrSum m (p₁ * (n_A + ∑ r ∈ Finset.univ.filter (fun r => ω r = true), h r)) : ℤ) =
        (-1 : ℤ) ^ ((Finset.univ.filter (fun r => ω r = true)).card) * ((mrSum (mrShift m j₂) (p₁ * t_B) : ℤ) - (mrSum (mrShift m j₂) 0 : ℤ)) := by
      intro ω
      set cnt := (Finset.univ.filter (fun r => ω r = true)).card
      have hcnt_le : cnt ≤ k := by
        calc cnt ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = k := by simp
      have hB := hdecomp p₁ hp12.le z_B t_B rfl (le_max_right _ _) ω
      have hA := hdecomp p₁ hp12.le z_A 0 (by simp [z_A]) (le_max_left _ _) ω
      dsimp only at hB hA
      rw [hp1_div cnt hcnt_le, add_zero] at hB hA
      rw [mul_zero] at hA
      dsimp only [n_A, n_B, y_A, y_B]
      rw [hB, hA]
      push_cast; ring
    rw [Finset.sum_congr rfl fun ω _ => hterm ω, ← Finset.sum_mul, sum_sign_bool_eq_zero hk, zero_mul]
  · -- p₂ case: difference is C₀ at ω = 0 and C₁ at ω ≠ 0, giving C₀ - C₁ = m(j₂+1) - 1
    unfold kCubeDiff
    rw [← Finset.sum_sub_distrib]
    set g : (Fin k → Bool) → ℤ := fun ω =>
      (mrSum m (p₂ * (n_B + ∑ r ∈ Finset.univ.filter (fun r => ω r = true), h r)) : ℤ) -
      (mrSum m (p₂ * (n_A + ∑ r ∈ Finset.univ.filter (fun r => ω r = true), h r)) : ℤ)
    have hrew : ∑ ω : Fin k → Bool,
        ((-1 : ℤ) ^ ((Finset.univ.filter (fun r => ω r = true)).card) * (mrSum m (p₂ * (n_B + ∑ r ∈ Finset.univ.filter (fun r => ω r = true), h r)) : ℤ) -
         (-1 : ℤ) ^ ((Finset.univ.filter (fun r => ω r = true)).card) * (mrSum m (p₂ * (n_A + ∑ r ∈ Finset.univ.filter (fun r => ω r = true), h r)) : ℤ)) =
      ∑ ω : Fin k → Bool, (-1 : ℤ) ^ ((Finset.univ.filter (fun r => ω r = true)).card) * g ω := by
      refine Finset.sum_congr rfl fun ω _ => by dsimp [g]; ring
    rw [hrew]
    set m' := mrShift m j₂
    have hm' : ∀ j, 2 ≤ m' (j + 1) := fun j => hm (j₂ + j)
    have hg0 : g (fun _ => false) = (mrSum m' (p₂ * t_B) : ℤ) - (mrSum m' 0 : ℤ) := by
      dsimp [g, n_A, n_B, y_A, y_B]
      have hB := hdecomp p₂ le_rfl z_B t_B rfl (le_max_right _ _) (fun _ => false)
      have hA := hdecomp p₂ le_rfl z_A 0 (by simp [z_A]) (le_max_left _ _) (fun _ => false)
      dsimp only at hB hA
      have hcnt0 : (Finset.univ.filter (fun _ : Fin k => false = true)).card = 0 := by simp
      simp only [hcnt0, add_zero, hp2_div0, mul_zero] at hB hA
      rw [hB, hA]; push_cast; ring
    have hgne : ∀ ω : Fin k → Bool, ω ≠ (fun _ => false) →
        g ω = (mrSum m' (p₂ * t_B + 1) : ℤ) - (mrSum m' 1 : ℤ) := by
      intro ω hne
      dsimp [g, n_A, n_B, y_A, y_B]
      have hB := hdecomp p₂ le_rfl z_B t_B rfl (le_max_right _ _) ω
      have hA := hdecomp p₂ le_rfl z_A 0 (by simp [z_A]) (le_max_left _ _) ω
      dsimp only at hB hA
      set cnt := (Finset.univ.filter (fun r => ω r = true)).card
      have hcnt_pos : 1 ≤ cnt := by
        by_contra h0; push Not at h0
        have he : Finset.univ.filter (fun r => ω r = true) = ∅ :=
          Finset.card_eq_zero.mp (by omega)
        apply hne; ext r
        by_contra htr
        have htr' : ω r = true := Bool.eq_true_of_not_eq_false htr
        have : r ∈ Finset.univ.filter (fun r => ω r = true) := by simp [htr']
        rw [he] at this; exact Finset.notMem_empty _ this
      have hcnt_le : cnt ≤ k := by
        calc cnt ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = k := by simp
      rw [hp2_div_pos cnt hcnt_pos hcnt_le] at hB hA
      rw [mul_zero, zero_add] at hA
      rw [hB, hA]; push_cast; ring
    rw [sum_sign_bool_two_val hk g _ _ hg0 hgne]
    -- Apply lem_mr_legendre to m' at p₂ * t_B and at 0!
    have hleg := (lem_mr_legendre hm' (p₂ * t_B)).2
    have hval1 : mrVal m' hm' (p₂ * t_B) = 1 := by
      have hchar := (lem_mr_legendre hm' (p₂ * t_B)).1
      have hd1 : mrQ m' 1 ∣ (p₂ * t_B + 1) := by
        have hq1 : mrQ m' 1 = m (j₂ + 1) := by simp [mrQ, m', mrShift]
        rw [hq1]
        have hmod1 : (p₂ * t_B) % m (j₂ + 1) = m (j₂ + 1) - 1 := by
          have hdvd : m (j₂ + 1) ∣ M_mod := dvd_mul_right _ _
          rw [← Nat.mod_mod_of_dvd (p₂ * t_B) hdvd, htB_mod,
            Nat.mod_eq_of_lt (by have := hm j₂; omega)]
        apply Nat.dvd_of_mod_eq_zero
        rw [Nat.add_mod, hmod1, Nat.mod_eq_of_lt (show 1 < m (j₂ + 1) by have := hm j₂; omega)]
        have : m (j₂ + 1) - 1 + 1 = m (j₂ + 1) := by have := hm j₂; omega
        rw [this, Nat.mod_self]
      have hnd2 : ¬(mrQ m' 2 ∣ (p₂ * t_B + 1)) := by
        have hq2 : mrQ m' 2 = M_mod := by simp [mrQ, m', mrShift, M_mod]
        rw [hq2]
        intro hdvd
        have hmod0 : (p₂ * t_B + 1) % M_mod = 0 := Nat.mod_eq_zero_of_dvd hdvd
        have h1_lt : 1 < M_mod := by
          have h1 : 2 ≤ m (j₂ + 1) := hm j₂
          have h2 : 2 ≤ m (j₂ + 2) := hm (j₂ + 1)
          dsimp [M_mod]; nlinarith
        rw [Nat.add_mod, htB_mod, Nat.mod_eq_of_lt h1_lt] at hmod0
        have hlt2 : m (j₂ + 1) - 1 + 1 < M_mod := by
          have h1 : 2 ≤ m (j₂ + 1) := hm j₂
          have h2 : 2 ≤ m (j₂ + 2) := hm (j₂ + 1)
          dsimp [M_mod]
          calc m (j₂ + 1) - 1 + 1 = m (j₂ + 1) := by omega
            _ < m (j₂ + 1) * 2 := by omega
            _ ≤ m (j₂ + 1) * m (j₂ + 2) := Nat.mul_le_mul_left _ h2
        rw [Nat.mod_eq_of_lt hlt2] at hmod0
        have := hm j₂; omega
      have hge1 : 1 ≤ mrVal m' hm' (p₂ * t_B) := (hchar 1).mpr hd1
      have hlt2 : ¬(2 ≤ mrVal m' hm' (p₂ * t_B)) := fun h => hnd2 ((hchar 2).mp h)
      omega
    rw [hval1, Finset.sum_range_one] at hleg
    have h0 : mrSum m' 0 = 0 := by simp [mrSum, mrDigit]
    have h1 : mrSum m' 1 = 1 := by
      have h1lt : 1 < mrQ m' 1 := by simp [mrQ, m', mrShift]; have := hm j₂; omega
      rw [mrSum_eq_sum_range hm' h1lt, Finset.sum_range_one]
      unfold mrDigit m' mrShift; simp [mrQ]; exact Nat.mod_eq_of_lt (by have := hm j₂; omega)
    have hm'1 : m' 1 = m (j₂ + 1) := by simp [m', mrShift]
    rw [hm'1] at hleg
    rw [h0, h1]
    push_cast; linarith

#print axioms lem_mr_legendre
#print axioms lem_mixed_radix_kcube_iso

end DigitSums.D14MixedRadix
