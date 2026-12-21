import Mathlib

/-!
# Q13313 / FKCheb: second moment of a sum of independent mean-zero variables (finite, unnormalised)

`moment2`: for weights `w j : S → ℝ≥0`, functions `f j` with `∑ₛ w j s f j s = 0` and
`∑ₛ w j s (f j s)² ≤ v ∑ₛ w j s`:
`∑_{p : Fin n → S} (∏ⱼ w j (p j)) (∑ⱼ f j (p j))² ≤ n v ∏ⱼ ∑ₛ w j s`.
-/

namespace Q13313

open Finset

lemma sum_fin_succ_pi {S : Type*} [Fintype S] (n : ℕ) (F : (Fin (n + 1) → S) → ℝ) :
    ∑ p, F p = ∑ s : S, ∑ q : Fin n → S, F (Fin.cons s q) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => S)) F, Fintype.sum_prod_type]
  rfl

lemma moment2_shift {S : Type*} [Fintype S] (v : ℝ) :
    ∀ (n : ℕ) (w f : Fin n → S → ℝ), (∀ j s, 0 ≤ w j s) → (∀ j, ∑ s, w j s * f j s = 0) →
      (∀ j, ∑ s, w j s * (f j s) ^ 2 ≤ v * ∑ s, w j s) → 0 ≤ v →
      ∀ t : ℝ, ∑ p : Fin n → S, (∏ j, w j (p j)) * (t + ∑ j, f j (p j)) ^ 2 ≤
        (∏ j, ∑ s, w j s) * (t ^ 2 + n * v) := by
  intro n
  induction n with
  | zero => intro w f _ _ _ _ t; simp
  | succ n ih =>
    intro w f hw h0 hv hv0 t
    rw [sum_fin_succ_pi]
    simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    set T' : ℝ := ∏ j : Fin n, ∑ s, w j.succ s with hT'
    have hT'0 : 0 ≤ T' := prod_nonneg fun j _ => sum_nonneg fun s _ => hw _ _
    have hstep : ∀ s : S, ∑ q : Fin n → S, (w 0 s * ∏ j : Fin n, w j.succ (q j)) *
        (t + (f 0 s + ∑ j : Fin n, f j.succ (q j))) ^ 2 ≤
        w 0 s * (T' * ((t + f 0 s) ^ 2 + n * v)) := by
      intro s
      have := ih (fun j => w j.succ) (fun j => f j.succ) (fun j s => hw _ _) (fun j => h0 _)
        (fun j => hv _) hv0 (t + f 0 s)
      calc ∑ q : Fin n → S, (w 0 s * ∏ j : Fin n, w j.succ (q j)) *
            (t + (f 0 s + ∑ j : Fin n, f j.succ (q j))) ^ 2
          = w 0 s * ∑ q : Fin n → S, (∏ j : Fin n, w j.succ (q j)) *
            ((t + f 0 s) + ∑ j : Fin n, f j.succ (q j)) ^ 2 := by
            rw [mul_sum]; refine sum_congr rfl fun q _ => ?_; ring
        _ ≤ w 0 s * (T' * ((t + f 0 s) ^ 2 + n * v)) :=
            mul_le_mul_of_nonneg_left this (hw 0 s)
    calc ∑ s, ∑ q : Fin n → S, (w 0 s * ∏ j : Fin n, w j.succ (q j)) *
          (t + (f 0 s + ∑ j : Fin n, f j.succ (q j))) ^ 2
        ≤ ∑ s, w 0 s * (T' * ((t + f 0 s) ^ 2 + n * v)) := sum_le_sum fun s _ => hstep s
      _ = T' * (t ^ 2 * ∑ s, w 0 s + 2 * t * ∑ s, w 0 s * f 0 s + ∑ s, w 0 s * f 0 s ^ 2
            + n * v * ∑ s, w 0 s) := by
          have e : ∀ s, w 0 s * (T' * ((t + f 0 s) ^ 2 + n * v)) =
              T' * (t ^ 2 * w 0 s + 2 * t * (w 0 s * f 0 s) + w 0 s * f 0 s ^ 2
                + n * v * w 0 s) := fun s => by ring
          rw [sum_congr rfl (fun s _ => e s), ← mul_sum, sum_add_distrib, sum_add_distrib,
            sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
      _ ≤ (∑ s, w 0 s) * T' * (t ^ 2 + (n + 1 : ℕ) * v) := by
          rw [h0 0, mul_zero, add_zero]
          have hv0' := hv 0
          have hW : 0 ≤ ∑ s, w 0 s := sum_nonneg fun s _ => hw 0 s
          push_cast
          nlinarith [mul_nonneg hT'0 hW, mul_le_mul_of_nonneg_left hv0' hT'0]

end Q13313
