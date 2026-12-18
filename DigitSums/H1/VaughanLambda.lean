import Mathlib
import DigitSums.H1.Defs

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

open ArithmeticFunction in
def MtrR (N : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if (n : ℝ) ≤ Real.sqrt (2 * N) then (moebius n : ℝ) else 0, by simp⟩

open ArithmeticFunction in
def JtrR (N : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if (n : ℝ) ≤ Real.sqrt (2 * N) then vonMangoldt n else 0, by simp⟩

namespace VaughanLambdaAux
open ArithmeticFunction

lemma conv_zero {f g : ArithmeticFunction ℝ} {s : ℝ} (hs : 0 ≤ s)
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

lemma conv_zeta_zero {f g : ArithmeticFunction ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hf : ∀ a, f a ≠ 0 → s < a) (hg : ∀ b, g b ≠ 0 → s < b)
    (n : ℕ) (hn : (n : ℝ) ≤ s * s) :
    (f * g * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n = 0 := by
  rw [coe_mul_zeta_apply]
  apply Finset.sum_eq_zero
  intro i hi
  have : i ≤ n := Nat.divisor_le hi
  apply conv_zero hs hf hg
  have : (i : ℝ) ≤ n := by exact_mod_cast this
  linarith

lemma Mtr_apply (N : ℝ) (a : ℕ) :
    MtrR N a = if (a : ℝ) ≤ Real.sqrt (2 * N) then (moebius a : ℝ) else 0 := rfl

lemma Jtr_apply (N : ℝ) (a : ℕ) :
    JtrR N a = if (a : ℝ) ≤ Real.sqrt (2 * N) then vonMangoldt a else 0 := rfl

lemma supp_mu (N : ℝ) (a : ℕ)
    (ha : ((moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) a - MtrR N a ≠ 0) :
    Real.sqrt (2 * N) < a := by
  by_contra hle
  push_neg at hle
  apply ha
  rw [Mtr_apply, if_pos hle]
  simp

lemma supp_lam (N : ℝ) (a : ℕ) (ha : vonMangoldt a - JtrR N a ≠ 0) :
    Real.sqrt (2 * N) < a := by
  by_contra hle
  push_neg at hle
  apply ha
  rw [Jtr_apply, if_pos hle]
  simp

theorem vaughanLambda_fixed (N : ℝ) (n : ℕ) (hn : (n : ℝ) ≤ 2 * N) :
    vonMangoldt n = (MtrR N * ArithmeticFunction.log) n + JtrR N n
      - (MtrR N * JtrR N * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n := by
  have hN : 0 ≤ 2 * N := le_trans (Nat.cast_nonneg n) hn
  have hss : Real.sqrt (2 * N) * Real.sqrt (2 * N) = 2 * N := Real.mul_self_sqrt hN
  have hs : 0 ≤ Real.sqrt (2 * N) := Real.sqrt_nonneg _
  set m : ArithmeticFunction ℝ := ((moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) with hm
  have key : ((m - MtrR N) * (vonMangoldt - JtrR N) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n = 0 := by
    apply conv_zeta_zero hs _ _ n (by rw [hss]; exact hn)
    · intro a ha; exact supp_mu N a ha
    · intro a ha; exact supp_lam N a ha
  have hmZ : m * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = 1 := coe_moebius_mul_coe_zeta
  have hLZ : vonMangoldt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = ArithmeticFunction.log :=
    vonMangoldt_mul_zeta
  have alg : (m - MtrR N) * (vonMangoldt - JtrR N) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
      = (vonMangoldt - (MtrR N * ArithmeticFunction.log + JtrR N
          - MtrR N * JtrR N * (ArithmeticFunction.zeta : ArithmeticFunction ℝ))) := by
    linear_combination (-(MtrR N)) * hLZ + (vonMangoldt - JtrR N) * hmZ
  rw [alg] at key
  simp only [sub_apply, add_apply] at key
  linarith

end VaughanLambdaAux

-- Node statement corrected by the orchestrator (Q8148): the original node text wrote `ζ`
-- without opening the scoped notation, so `ζ` was auto-bound (worker found this; FALSE as typed).
-- Intended statement: ζ := ArithmeticFunction.zeta.
open ArithmeticFunction in
theorem vaughanLambda (N : ℝ) (n : ℕ) (hn : (n : ℝ) ≤ 2 * N) :
    vonMangoldt n = (MtrR N * ArithmeticFunction.log) n + JtrR N n
      - (MtrR N * JtrR N * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n := by
  exact VaughanLambdaAux.vaughanLambda_fixed N n hn

end DigitSums.H1
