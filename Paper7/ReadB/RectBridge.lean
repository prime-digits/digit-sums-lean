/-
  ReadB/RectBridge.lean — bridging lemmas between the one-length theorem and the numerics:
  widths ⟹ |P_J| ≤ |J| L n / k; choice of the red set from Ḡ; the hypergeometric bound over
  (V, x) pairs; lem:few with its error terms made explicit.
-/
import Mathlib
import ReadB.AssembleMain
import ReadB.PositiveFinite
import ReadB.Numerics

open Finset Real

namespace ReadB

variable {n k : ℕ}

theorem card_PJ_le {τ : Type*} [DecidableEq τ] (t : Fin k → (Fin n → Bool) → τ)
    (S : τ → Finset (Fin n)) (J : Finset (Fin k)) (x : Fin n → Bool) {w : ℝ}
    (hw : ∀ j, ((S (t j x)).card : ℝ) ≤ w) : ((PJ t S J x).card : ℝ) ≤ J.card * w := by
  unfold PJ
  calc ((J.biUnion fun j => S (t j x)).card : ℝ) ≤ ∑ j ∈ J, ((S (t j x)).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _j ∈ J, w := sum_le_sum fun j _ => hw j
    _ = J.card * w := by rw [sum_const, nsmul_eq_mul]

theorem exists_J_of_Gbar {τ : Type*} [DecidableEq τ] (E : Finset (Fin n → Bool))
    (t : Fin k → (Fin n → Bool) → τ) (m l : ℕ) (hl : l ≤ k) {v : ℝ} (hv : v ≤ Gbar E t m l) :
    ∃ J ∈ powersetCard (k - l) (univ : Finset (Fin k)), v ≤ Phi E (tJ t J) m := by
  by_contra h
  push_neg at h
  have hC : (0 : ℝ) < ((k.choose (k - l) : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hne : (powersetCard (k - l) (univ : Finset (Fin k))).Nonempty :=
    powersetCard_nonempty.2 (by simp)
  have : Gbar E t m l < v := by
    unfold Gbar
    rw [inv_mul_lt_iff₀ hC]
    calc ∑ J ∈ powersetCard (k - l) (univ : Finset (Fin k)), Phi E (tJ t J) m
        < ∑ _J ∈ powersetCard (k - l) (univ : Finset (Fin k)), v := sum_lt_sum_of_nonempty hne h
      _ = _ := by rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-- The hypergeometric tail summed over `x`. -/
theorem hyper_pairs {τ : Type*} [DecidableEq τ] (E : Finset (Fin n → Bool))
    (P : (Fin n → Bool) → Finset (Fin n)) {m : ℕ} (hm : m ≤ n) (hn : 0 < n) (s : ℕ) {p : ℝ}
    (hp : ∀ x ∈ E, ((P x).card : ℝ) ≤ p) :
    (((powersetCard m (univ : Finset (Fin n)) ×ˢ E).filter
        (fun Vx => s ≤ (Vx.1 ∩ P Vx.2).card)).card : ℝ)
      ≤ ((n.choose m : ℕ) * E.card) * ((p * m / n) ^ s / s.factorial) := by
  classical
  set PV := powersetCard m (univ : Finset (Fin n)) with hPV
  set CV := ((n.choose m : ℕ) : ℝ) with hCV
  have hCV0 : 0 < CV := by rw [hCV]; exact_mod_cast Nat.choose_pos hm
  have : ((PV ×ˢ E).filter (fun Vx => s ≤ (Vx.1 ∩ P Vx.2).card)).card
      = ∑ x ∈ E, (PV.filter fun V => s ≤ (V ∩ P x).card).card := by
    rw [card_filter, sum_product_right]
    apply sum_congr rfl; intro x _; rw [card_filter]
  rw [this]; push_cast
  calc ∑ x ∈ E, (((PV.filter fun V => s ≤ (V ∩ P x).card).card : ℕ) : ℝ)
      ≤ ∑ _x ∈ E, CV * ((p * m / n) ^ s / s.factorial) := by
        apply sum_le_sum; intro x hx
        have ht := hyper_tail (P x) hm hn s
        rw [div_le_iff₀ hCV0] at ht
        have hq : ((P x).card : ℝ) * m / n ≤ p * m / n := by
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_right (hp x hx) (Nat.cast_nonneg _)
        have hq0 : 0 ≤ ((P x).card : ℝ) * m / n := by positivity
        calc _ ≤ _ := ht
          _ ≤ ((p * m / n) ^ s / s.factorial) * CV := by
              apply mul_le_mul_of_nonneg_right _ hCV0.le
              apply div_le_div_of_nonneg_right (pow_le_pow_left₀ hq0 hq _) (Nat.cast_nonneg _)
          _ = _ := by ring
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

theorem one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9; linarith

theorem log_two_gt : (0.69 : ℝ) < Real.log 2 := by
  have := Real.log_two_gt_d9; linarith

/-- The `(x m)^N/N!` term with `N = ⌊3xm⌋+1`. -/
theorem tail_term_le {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    (x * m) ^ (⌊3 * (x * m)⌋₊ + 1) / (⌊3 * (x * m)⌋₊ + 1).factorial
      ≤ Real.exp (-((Real.log 3 - 1) * (3 * (x * m)))) := by
  have hxm : 0 ≤ x * m := by positivity
  have hN : 3 * (x * m) ≤ ((⌊3 * (x * m)⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast; exact (Nat.lt_floor_add_one _).le
  refine (pow_div_factorial_le_of_three hxm hN).trans ?_
  apply Real.exp_le_exp.2
  have := one_lt_log_three
  nlinarith

/-- **lem:few with explicit error.** -/
theorem few_bound {τ : Type*} [DecidableEq τ] (E : Finset (Fin n → Bool)) (hE : E.Nonempty)
    (t : Fin k → (Fin n → Bool) → τ) (S : τ → Finset (Fin n))
    (hpriv : ∀ j, ∀ x ∈ E, ∀ y ∈ E, (∀ i ∈ S (t j x), y i = x i) → t j y = t j x)
    (J : Finset (Fin k)) {m : ℕ} (hm : m ≤ n) (hn : 0 < n) (hm0 : 0 < m) {x ε₁ : ℝ}
    (hx0 : 0 ≤ x) (hx : 3 * x ≤ 1 / 2) (hh : 3 * x * Real.log 2 + binEntropy (3 * x) ≤ 1 / 25)
    (hp : ∀ y ∈ E, ((PJ t S J y).card : ℝ) ≤ x * n)
    (hΔ : n * Real.log 2 - Real.log E.card ≤ ε₁ * m) :
    (((powersetCard m (univ : Finset (Fin n)) ×ˢ E).filter
        (fun Vx => Real.log (fib E (tJ t J) Vx.1 Vx.2).card < m / 2)).card : ℝ)
      / ((n.choose m : ℕ) * E.card)
      ≤ Real.exp (-((Real.log 3 - 1) * (3 * (x * m)))) + 100 * ε₁ + 2 * Real.exp (-(m / 10)) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set s0 := ⌊3 * (x * m)⌋₊ with hs0
  have hf := few_finitary E hE t S hpriv J hm hn hm0 hp s0
  refine hf.trans ?_
  have e1 : x * n * m / n = x * m := by field_simp
  rw [e1]
  have t1 := tail_term_le hx0 m
  have t2 : 100 * (n * Real.log 2 - Real.log E.card) / m ≤ 100 * ε₁ := by
    rw [div_le_iff₀ hmr]; linarith
  -- third term
  have hs0le : (s0 : ℝ) ≤ 3 * x * m := by
    have := Nat.floor_le (show 0 ≤ 3 * (x * m) by positivity); rw [hs0]; linarith
  have hC0 := sum_range_choose_two_pow_le (N := m) (s := s0) (ρ := 3 * x) (by positivity) hx hs0le
  have hceil : (⌈Real.exp (m / 2)⌉₊ : ℝ) ≤ 2 * Real.exp (m / 2) := by
    have h1 := Nat.ceil_lt_add_one (Real.exp_pos (m / 2 : ℝ)).le
    have h2 : 1 ≤ Real.exp (m / 2 : ℝ) := Real.one_le_exp (by positivity)
    linarith
  have hlog2 := log_two_gt
  have t3 : ((∑ i ∈ range (s0 + 1), m.choose i * 2 ^ i : ℕ) : ℝ) * (⌈Real.exp (m / 2)⌉₊ : ℝ)
      / Real.exp (m * Real.log 2 - m / 100) ≤ 2 * Real.exp (-(m / 10)) := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    have hA : 0 ≤ ((∑ i ∈ range (s0 + 1), m.choose i * 2 ^ i : ℕ) : ℝ) := Nat.cast_nonneg _
    calc ((∑ i ∈ range (s0 + 1), m.choose i * 2 ^ i : ℕ) : ℝ) * (⌈Real.exp (m / 2)⌉₊ : ℝ)
        ≤ (Real.exp (s0 * Real.log 2) * Real.exp (m * binEntropy (3 * x)))
          * (2 * Real.exp (m / 2)) :=
          mul_le_mul hC0 hceil (Nat.cast_nonneg _) (by positivity)
      _ = 2 * Real.exp (s0 * Real.log 2 + m * binEntropy (3 * x) + m / 2) := by
          rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ 2 * Real.exp (-(m / 10) + (m * Real.log 2 - m / 100)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Real.exp_le_exp.2
          have : (s0 : ℝ) * Real.log 2 ≤ 3 * x * m * Real.log 2 :=
            mul_le_mul_of_nonneg_right hs0le (Real.log_nonneg (by norm_num))
          nlinarith
      _ = _ := by rw [Real.exp_add]; ring
  linarith

end ReadB
