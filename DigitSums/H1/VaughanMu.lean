import Mathlib
import DigitSums.H1.Defs

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

open ArithmeticFunction in
def Mtr (N : ℝ) : ArithmeticFunction ℤ :=
  ⟨fun n => if (n : ℝ) ≤ Real.sqrt (2 * N) then moebius n else 0, by simp⟩

namespace VaughanMuAux
open ArithmeticFunction

lemma conv_zero {f g : ArithmeticFunction ℤ} {s : ℝ} (hs : 0 ≤ s)
    (hf : ∀ a, f a ≠ 0 → s < a) (hg : ∀ b, g b ≠ 0 → s < b)
    (d : ℕ) (hd : (d : ℝ) ≤ s * s) : (f * g) d = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Nat.mem_divisorsAntidiagonal] at hx
  by_contra hne
  have h1 : f x.1 ≠ 0 := left_ne_zero_of_mul hne
  have h2 : g x.2 ≠ 0 := right_ne_zero_of_mul hne
  have a1 := hf _ h1
  have a2 := hg _ h2
  have : ((x.1 * x.2 : ℕ) : ℝ) = (d : ℝ) := by rw [hx.1]
  push_cast at this
  nlinarith

lemma conv_zeta_zero {f g : ArithmeticFunction ℤ} {s : ℝ} (hs : 0 ≤ s)
    (hf : ∀ a, f a ≠ 0 → s < a) (hg : ∀ b, g b ≠ 0 → s < b)
    (n : ℕ) (hn : (n : ℝ) ≤ s * s) : (f * g * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n = 0 := by
  rw [coe_mul_zeta_apply]
  apply Finset.sum_eq_zero
  intro i hi
  have : i ≤ n := Nat.divisor_le hi
  apply conv_zero hs hf hg
  have : (i : ℝ) ≤ n := by exact_mod_cast this
  linarith

theorem vaughanMu_fixed (N : ℝ) (n : ℕ) (hn : (n : ℝ) ≤ 2 * N) :
    (moebius n : ℤ) = 2 * Mtr N n - (Mtr N * Mtr N * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n := by
  have hN : 0 ≤ 2 * N := le_trans (Nat.cast_nonneg n) hn
  have hss : Real.sqrt (2 * N) * Real.sqrt (2 * N) = 2 * N := Real.mul_self_sqrt hN
  have hs : 0 ≤ Real.sqrt (2 * N) := Real.sqrt_nonneg _
  have key : ((moebius - Mtr N) * (moebius - Mtr N) * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n = 0 := by
    apply VaughanMuAux.conv_zeta_zero hs _ _ n (by rw [hss]; exact hn)
    all_goals
      intro a ha
      by_contra hle
      push_neg at hle
      apply ha
      have : Mtr N a = moebius a := by
        show (if (a : ℝ) ≤ Real.sqrt (2 * N) then moebius a else 0) = _
        rw [if_pos hle]
      rw [sub_apply, this, sub_self]
  have hμζ : (moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) = 1 := moebius_mul_coe_zeta
  have alg : (moebius - Mtr N) * (moebius - Mtr N) * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)
      = moebius - (Mtr N + Mtr N) + Mtr N * Mtr N * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) := by
    have : (moebius - (Mtr N + Mtr N)) * (moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) =
        moebius - (Mtr N + Mtr N) := by rw [hμζ, mul_one]
    linear_combination (moebius - (Mtr N + Mtr N)) * hμζ
  rw [alg] at key
  simp only [sub_apply, add_apply] at key
  linarith


end VaughanMuAux


-- Node statement corrected by the orchestrator (Q8148): the original node text wrote `ζ`
-- without opening the scoped notation, so `ζ` was auto-bound (worker found this; FALSE as typed).
-- Intended statement: ζ := ArithmeticFunction.zeta.
open ArithmeticFunction in
theorem vaughanMu (N : ℝ) (n : ℕ) (hn : (n : ℝ) ≤ 2 * N) :
    (moebius n : ℤ) = 2 * Mtr N n - (Mtr N * Mtr N * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n := by
  exact VaughanMuAux.vaughanMu_fixed N n hn

end DigitSums.H1
