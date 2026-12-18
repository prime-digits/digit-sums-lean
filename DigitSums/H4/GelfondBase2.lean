import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs
import DigitSums.H4.GelfondOfPrimes
import DigitSums.H4.GelfondLinear
import DigitSums.H4.IntAll

open Finset

namespace H4

lemma gb2_combine (f : ℕ → ℂ) (ν N : ℕ) (hN1 : 2 ^ ν ≤ N) (hN2 : N < 2 ^ (ν + 1))
    (c : ℝ) (hc : 0 < c) (hc2 : c ≤ 1 / 2) (C : ℝ) (hC : 0 ≤ C)
    (h0 : ∀ a a' : ℕ, 2 ^ ν ≤ a → a' ≤ 2 * 2 ^ ν →
      ‖∑ n ∈ Ico a a', f n‖ ≤ C * (((2 ^ ν : ℕ) : ℝ)) ^ (1 - c))
    (h1 : ∀ a a' : ℕ, 2 ^ (ν + 1) ≤ a → a' ≤ 2 * 2 ^ (ν + 1) →
      ‖∑ n ∈ Ico a a', f n‖ ≤ C * (((2 ^ (ν + 1) : ℕ) : ℝ)) ^ (1 - c))
    (a a' : ℕ) (ha : N ≤ a) (ha' : a' ≤ 2 * N) :
    ‖∑ n ∈ Ico a a', f n‖ ≤ 3 * C * (N : ℝ) ^ (1 - c) := by
  have hx : 0 ≤ (N : ℝ) ^ (1 - c) := by positivity
  have hA : (((2 ^ ν : ℕ) : ℝ)) ^ (1 - c) ≤ (N : ℝ) ^ (1 - c) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN1) (by linarith)
  have hB : (((2 ^ (ν + 1) : ℕ) : ℝ)) ^ (1 - c) ≤ 2 * (N : ℝ) ^ (1 - c) := by
    have h2N : (((2 ^ (ν + 1) : ℕ) : ℝ)) ≤ 2 * (N : ℝ) := by
      have : 2 ^ (ν + 1) ≤ 2 * N := by rw [pow_succ]; omega
      exact_mod_cast this
    calc (((2 ^ (ν + 1) : ℕ) : ℝ)) ^ (1 - c) ≤ (2 * (N : ℝ)) ^ (1 - c) :=
          Real.rpow_le_rpow (by positivity) h2N (by linarith)
      _ = (2 : ℝ) ^ (1 - c) * (N : ℝ) ^ (1 - c) := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 * (N : ℝ) ^ (1 - c) := by
          apply mul_le_mul_of_nonneg_right _ hx
          calc (2 : ℝ) ^ (1 - c) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 2 := by simp
  have hs : 2 ^ (ν + 1) = 2 * 2 ^ ν := by ring
  have e0 : ∀ a a', 2 ^ ν ≤ a → a' ≤ 2 ^ (ν + 1) →
      ‖∑ n ∈ Ico a a', f n‖ ≤ C * (N : ℝ) ^ (1 - c) := fun a a' h h' =>
    (h0 a a' h (by omega)).trans (mul_le_mul_of_nonneg_left hA hC)
  have e1 : ∀ a a', 2 ^ (ν + 1) ≤ a → a' ≤ 2 ^ (ν + 2) →
      ‖∑ n ∈ Ico a a', f n‖ ≤ 2 * C * (N : ℝ) ^ (1 - c) := fun a a' h h' =>
    calc _ ≤ C * (((2 ^ (ν + 1) : ℕ) : ℝ)) ^ (1 - c) := h1 a a' h (by rw [← pow_succ']; exact h')
      _ ≤ C * (2 * (N : ℝ) ^ (1 - c)) := mul_le_mul_of_nonneg_left hB hC
      _ = 2 * C * (N : ℝ) ^ (1 - c) := by ring
  have hpow : 2 ^ (ν + 2) = 2 * 2 ^ (ν + 1) := by ring
  have hC3 : 0 ≤ C * (N : ℝ) ^ (1 - c) := by positivity
  have hNa : 2 ^ ν ≤ a := by omega
  rcases le_or_gt a' a with h | h
  · rw [Finset.Ico_eq_empty (by omega)]; simp; positivity
  rcases le_or_gt a' (2 ^ (ν + 1)) with h' | h'
  · have := e0 a a' hNa h'; nlinarith
  rcases le_or_gt (2 ^ (ν + 1)) a with h'' | h''
  · have := e1 a a' h'' (by omega); nlinarith
  rw [← Finset.sum_Ico_consecutive f (show a ≤ 2 ^ (ν + 1) by omega) (show 2 ^ (ν + 1) ≤ a' by omega)]
  have p1 := e0 a (2 ^ (ν + 1)) hNa le_rfl
  have p2 := e1 (2 ^ (ν + 1)) a' le_rfl (by omega)
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ C * (N : ℝ) ^ (1 - c) + 2 * C * (N : ℝ) ^ (1 - c) := add_le_add p1 p2
    _ = 3 * C * (N : ℝ) ^ (1 - c) := by ring

lemma gb2_glbound (P : Polynomial ℤ) (hd : 3 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) :
    GLBound .one 2 P := by
  intro γ hγ D
  obtain ⟨c, hc, C, ν₀, h⟩ := H4.Int.integers_from_claims 2 le_rfl P hd hlead γ
    (by simpa using hγ) D
  set c' : ℝ := min c (1 / 2) with hc'
  have hc'0 : 0 < c' := lt_min hc (by norm_num)
  have hc'2 : c' ≤ 1 / 2 := min_le_right _ _
  have hcc : c' ≤ c := min_le_left _ _
  have hsh : ∀ ν : ℕ, ν₀ ≤ ν → ∀ a a' : ℕ, 2 ^ ν ≤ a → a' ≤ 2 * 2 ^ ν →
      ∀ R : Polynomial ℝ, R.natDegree ≤ D →
      ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb 2 (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
        ≤ max C 0 * (((2 ^ ν : ℕ) : ℝ)) ^ (1 - c') := by
    intro ν hν a a' ha ha' R hR
    have := h ν hν a a' (by simpa using ha) (by simpa using ha') R hR
    refine this.trans ?_
    have h1 : (1 : ℝ) ≤ ((2 ^ ν : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have h2 : (((2 : ℕ) : ℝ) ^ ν) ^ (1 - c) ≤ (((2 ^ ν : ℕ) : ℝ)) ^ (1 - c') := by
      have : (((2 : ℕ) : ℝ) ^ ν) = (((2 ^ ν : ℕ) : ℝ)) := by push_cast; ring
      rw [this]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left h2 (le_max_right _ _))
  refine ⟨c', hc'0, 3 * max C 0, 2 ^ (ν₀ + 1), ?_⟩
  intro N hN a a' ha ha' R hR
  have hN0 : N ≠ 0 := by
    have : 0 < 2 ^ (ν₀ + 1) := by positivity
    omega
  have hlo : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 hN0
  have hhi : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hν : ν₀ + 1 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) hN
  have key := gb2_combine
    (fun n => ((Spec.Weight.one).f n : ℂ) * Spec.e (γ * (Spec.sb 2 (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ)))
    (Nat.log 2 N) N hlo hhi c' hc'0 hc'2 (max C 0) (le_max_right _ _)
    (fun a a' h1 h2 => by
      have := hsh (Nat.log 2 N) (by omega) a a' h1 h2 R hR
      simpa [Spec.Weight.f] using this)
    (fun a a' h1 h2 => by
      have := hsh (Nat.log 2 N + 1) (by omega) a a' h1 h2 R hR
      simpa [Spec.Weight.f] using this)
    a a' ha ha'
  exact key

/-- Gelfond's equidistribution over the integers for base 2 and every degree `≥ 3`
(first half of `H4.Spec.gelfond` for `b = 2`, `natDegree P ≥ 3`), unconditionally. -/
theorem gelfond_integers_base2 (P : Polynomial ℤ) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (m : ℕ) (hm : 1 ≤ m) (hcop : Nat.Coprime m (2 - 1)) (r : ℕ) :
    Filter.Tendsto (fun N : ℕ =>
        ((((range N).filter (fun n : ℕ => Spec.sb 2 (P.eval (n : ℤ)) % m = r % m)).card : ℝ) / N))
      Filter.atTop (nhds (1 / (m : ℝ))) := by
  have h1 : GLBound .one 2 P := gb2_glbound P hd hlead
  refine gl_ratio_tendsto .one (weight_norm_le _ (Or.inl rfl)) 2 le_rfl P (by omega) hlead h1 m hm hcop r
      (fun N => (N : ℝ)) (fun N => Nat.cast_nonneg N) ?_ ?_ ?_ _ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact_mod_cast hN
  · intro N; simp [Spec.Weight.f]
  · intro c hc _ C; exact int_ratio c hc C
  · intro N
    rw [Finset.card_filter]; push_cast
    apply Finset.sum_congr rfl; intro n _
    by_cases q : Spec.sb 2 (P.eval (n : ℤ)) % m = r % m <;> simp [Spec.Weight.f, q]

end H4
