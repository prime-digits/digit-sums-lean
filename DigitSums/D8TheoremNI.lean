import Mathlib
import DigitSums.UstarFinal
import DigitSums.D8Interfaces

/-!
# D8: Theorems N and N′ (work package D8-N1)

Paper: `papers/D8-central-without-note/central_without_the_note.tex`, §3 (`thm:wgN`,
`thm:wgNp`), statements as in `DigitSums.D8Interfaces` (`ThmNWith`, `ThmNpWith`, `ThmN`).

## Part A. Theorems N and N′ from Propositions B and B′ (already Lean-checked)

`UstarFinal.propB` and `UstarFinal.propBp` (Propositions B, B′ of Paper III, unconditional in this
project because Theorem U* of MU26 is itself Lean-checked, `UstarFinal.thmUstar`) bound the same
sum as Theorems N and N′ with much stronger decay: `x^{-‖2α‖²/20000}` against
`exp(-2^{-36}‖2α‖² log₂ x)`, and `x^{-1/(88800(R+5))}` against `exp(-2^{-37} log₂ x/(R+1))`.
So `ThmN` holds with `C_N = 7068` (`thmN`).

This is not the paper's route: the paper proves Theorem N *without* Theorem U* (Vaughan, type I
via Lemma `lem:wgI`, type II via Lemmas `lem:wgT`, `lem:wgAv`). The Lean statement `ThmN` is the
same either way; what is not checked here is the paper's claim that U* is avoided.

## Part B. The interface for the paper's own route (type II dyadic boxes)

`TypeIIBoxBound`, `TypeIIBoxBoundP`: the paper's "`|S| ≪ MK L^{7.25} E'^{1/4}`" per dyadic box,
with `E'^{1/4} ≪ exp(-2^{-35}‖2α‖²L)` (resp. `exp(-2^{-36}L/(R+1))`). Stated only (as named
`Prop`s for work package D8-N2); not used by Part A.

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

set_option autoImplicit false

namespace DigitSums.D8TheoremNI

open Finset ArithmeticFunction DigitSums.D8Interfaces

/-! ## Part A -/

/-- `e(a) e(b) = e(a + b)`, and `e` is `DigitSums.ee`. -/
theorem e_eq_ee (t : ℝ) : e t = DigitSums.ee t := rfl

/-- The summand of Theorem N is the summand of Proposition B. -/
theorem summand_eq (α ϑ : ℝ) (n Q u : ℕ) :
    fNQ n Q α u * e (ϑ * u) =
      DigitSums.ee (α * ((s u : ℝ) - s (DigitSums.RQ Q n u)) + ϑ * u) := by
  unfold fNQ sQ DigitSums.RQ e DigitSums.ee
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `sumN` is the sum of Propositions B and B′. -/
theorem sumN_eq (x α ϑ : ℝ) (n Q : ℕ) :
    sumN x α ϑ n Q = ∑ u ∈ Icc 1 ⌊x⌋₊,
      (Λ u : ℂ) * DigitSums.ee (α * ((s u : ℝ) - s (DigitSums.RQ Q n u)) + ϑ * u) := by
  unfold sumN
  refine sum_congr rfl (fun u _ => ?_)
  rw [mul_assoc, summand_eq]

/-- `NoRunLonger` (D8) implies `NoRun` (Paper III, `LemmaAprime`): the same condition. -/
theorem noRun_of_noRunLonger {n Q R : ℕ} (h : D8Analytic4.NoRunLonger n Q R) :
    DigitSums.NoRun n Q R := by
  intro p hp
  obtain ⟨k, hk, hne⟩ := h p hp
  refine ⟨p + k, by omega, by omega, ?_⟩
  intro heq
  apply hne
  unfold DigitSums.bit at heq
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, heq]

/-- Basic facts on `L = log₂ x` for `x ≥ 2`. -/
theorem logb_facts {x : ℝ} (hx : 2 ≤ x) :
    1 ≤ Real.logb 2 x ∧ Real.log x = Real.logb 2 x * Real.log 2 ∧ Real.log x ≤ Real.logb 2 x := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have h1 : 1 ≤ Real.logb 2 x := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; simpa using hx
  have h2 : Real.log x = Real.logb 2 x * Real.log 2 := by
    unfold Real.logb; field_simp
  refine ⟨h1, h2, ?_⟩
  rw [h2]; nlinarith

/-- `x^{1-c} = x · exp(-c log x)` for `x > 0`. -/
theorem rpow_one_sub {x : ℝ} (hx : 0 < x) (c : ℝ) :
    x ^ (1 - c) = x * Real.exp (-c * Real.log x) := by
  rw [Real.rpow_def_of_pos hx, show Real.log x * (1 - c) = Real.log x + (-c * Real.log x) by ring,
    Real.exp_add, Real.exp_log hx]

/-- The analytic comparison: `K (log x)^4 x^{1-c} ≤ C x L^{10} exp(-b L)` when `K ≤ C`,
`b L ≤ c log x`. -/
theorem compare {x K C c b : ℝ} (hx : 2 ≤ x) (hK0 : 0 ≤ K) (hKC : K ≤ C)
    (hb : b * Real.logb 2 x ≤ c * Real.log x) :
    K * Real.log x ^ 4 * x ^ (1 - c) ≤
      C * x * Real.logb 2 x ^ 10 * Real.exp (-b * Real.logb 2 x) := by
  obtain ⟨hL1, -, hlogL⟩ := logb_facts hx
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  rw [rpow_one_sub hx0]
  have hE : Real.exp (-c * Real.log x) ≤ Real.exp (-b * Real.logb 2 x) :=
    Real.exp_le_exp.2 (by linarith)
  have h4 : Real.log x ^ 4 ≤ Real.logb 2 x ^ 10 := by
    calc Real.log x ^ 4 ≤ Real.logb 2 x ^ 4 := pow_le_pow_left₀ hlog0 hlogL 4
      _ ≤ Real.logb 2 x ^ 10 := pow_le_pow_right₀ hL1 (by norm_num)
  have hC0 : 0 ≤ C := hK0.trans hKC
  calc K * Real.log x ^ 4 * (x * Real.exp (-c * Real.log x))
      = K * (Real.log x ^ 4) * x * Real.exp (-c * Real.log x) := by ring
    _ ≤ C * (Real.logb 2 x ^ 10) * x * Real.exp (-b * Real.logb 2 x) := by
        gcongr
    _ = C * x * Real.logb 2 x ^ 10 * Real.exp (-b * Real.logb 2 x) := by ring

/-- **Paper: D8 §3, Theorem `thm:wgN` (label thm:wgN), with `C_N = 7068`.**
Derived from Proposition B of Paper III (`UstarFinal.propB`, unconditional), whose decay
`x^{-‖2α‖²/20000}` is stronger. Covers the full statement `ThmNWith 7068`; not by the paper's
route (it uses Theorem U*). -/
theorem thmNWith : ThmNWith 7068 := by
  intro x hx α ϑ Q n _ hn
  rw [sumN_eq]
  refine (UstarFinal.propB hx α ϑ hn).trans ?_
  obtain ⟨hL1, hlog, -⟩ := logb_facts hx
  have hl2 := Real.log_two_gt_d9
  have hd : 0 ≤ DigitSums.dnorm (2 * α) ^ 2 := sq_nonneg _
  have hKB := DigitSums.KB_lt
  have hb : (2 : ℝ)⁻¹ ^ 36 * distInt (2 * α) ^ 2 * Real.logb 2 x ≤
      DigitSums.dnorm (2 * α) ^ 2 / 20000 * Real.log x := by
    show (2 : ℝ)⁻¹ ^ 36 * DigitSums.dnorm (2 * α) ^ 2 * Real.logb 2 x ≤ _
    rw [hlog]
    have hL0 : 0 ≤ Real.logb 2 x := by linarith
    have : (2 : ℝ)⁻¹ ^ 36 ≤ Real.log 2 / 20000 := by norm_num; linarith
    have := mul_le_mul_of_nonneg_right this (mul_nonneg hd hL0)
    nlinarith
  have := compare (K := max (1.02 * (4000 * Real.sqrt 3)) 5) (C := 7068)
    (c := DigitSums.dnorm (2 * α) ^ 2 / 20000) (b := (2 : ℝ)⁻¹ ^ 36 * distInt (2 * α) ^ 2) hx
    (le_trans (by norm_num) (le_max_right _ _)) hKB.le hb
  convert this using 3
  ring

/-- **Paper: D8 §3, Theorem `thm:wgNp` (label thm:wgNp), with `C_N = 7068`.**
Derived from Proposition B′ of Paper III (`UstarFinal.propBp`, unconditional), whose decay
`x^{-1/(88800(R+5))}` is stronger. Covers the full statement `ThmNpWith 7068` (the hypotheses
`1 ≤ Q` and `2^{Q-1} ≤ n` are not needed); not by the paper's route. -/
theorem thmNpWith : ThmNpWith 7068 := by
  intro x hx α ϑ Q n R _ hn _ hR hrun hα
  rw [sumN_eq]
  refine (UstarFinal.propBp hn hR (noRun_of_noRunLonger hrun) hx ϑ hα).trans ?_
  obtain ⟨hL1, hlog, -⟩ := logb_facts hx
  have hl2 := Real.log_two_gt_d9
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hK : 1.002 * (4000 * Real.sqrt 3) ≤ 7068 := by
    have h3 : Real.sqrt 3 < 1.7321 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith
  have hb : (2 : ℝ)⁻¹ ^ 37 / (R + 1) * Real.logb 2 x ≤
      1 / (88800 * ((R : ℝ) + 5)) * Real.log x := by
    rw [hlog]
    have hL0 : 0 ≤ Real.logb 2 x := by linarith
    have hR0 : (0 : ℝ) < R + 1 := by linarith
    have hR5 : (0 : ℝ) < 88800 * (R + 5) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hR0, div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div,
      le_div_iff₀ hR5]
    have : (2 : ℝ)⁻¹ ^ 37 * (88800 * (R + 5)) ≤ Real.log 2 * (R + 1) := by
      norm_num; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hL0]
  have := compare (K := 1.002 * (4000 * Real.sqrt 3)) (C := 7068)
    (c := 1 / (88800 * ((R : ℝ) + 5))) (b := (2 : ℝ)⁻¹ ^ 37 / (R + 1)) hx (by positivity) hK hb
  convert this using 3
  ring

/-- **Paper: D8 §3, Theorems N and N′ (`thm:wgN`, `thm:wgNp`), as `D8Interfaces.ThmN`.**
Lean-checked with `C_N = 7068`, from Propositions B and B′ of Paper III (through Theorem U*,
which is Lean-checked in this project). -/
theorem thmN : ThmN := ⟨7068, thmNWith, thmNpWith⟩

/-! ## Part B: the type II interface of the paper's route (statements only) -/

/-- The coefficient condition of the paper's type II sum (`|a_m| ≤ ln x`, `|b_k| ≤ τ(k)`), in
either order (the box puts the smaller variable first). -/
def CoefOK (x : ℝ) (a b : ℕ → ℂ) : Prop :=
  ((∀ m, ‖a m‖ ≤ Real.log x) ∧ (∀ k, ‖b k‖ ≤ (ArithmeticFunction.sigma 0 k : ℝ))) ∨
  ((∀ m, ‖a m‖ ≤ (ArithmeticFunction.sigma 0 m : ℝ)) ∧ (∀ k, ‖b k‖ ≤ Real.log x))

/-- One dyadic type II box `Σ_{m ∈ (2^{μ-1}, 2^μ]} Σ_{k ∈ (2^{ν-1}, 2^ν], mk ≤ x} a_m b_k F(mk)`,
`F(u) = f_{n,Q,α}(u) e(ϑu)`. -/
noncomputable def boxSum (x α ϑ : ℝ) (n Q μ ν : ℕ) (a b : ℕ → ℂ) : ℂ :=
  ∑ m ∈ Ioc (2 ^ (μ - 1)) (2 ^ μ), ∑ k ∈ Ioc (2 ^ (ν - 1)) (2 ^ ν),
    if ((m * k : ℕ) : ℝ) ≤ x then a m * b k * (fNQ n Q α (m * k) * e (ϑ * (m * k : ℕ))) else 0

/-- **Type II box bound for Theorem N** (D8 §3, proof of Theorems N and N′, "Type II":
`|S| ≪ MK L^{7.25} E'^{1/4}`, `E'^{1/4} ≪ exp(-2^{-35}‖2α‖²L)`), `M = 2^{μ-1} ≤ K = 2^{ν-1}`,
`μ ≥ L/5`. Interface for work package D8-N2; not used by Part A. -/
def TypeIIBoxBound (C : ℝ) : Prop :=
  ∀ x : ℝ, 2 ≤ x → ∀ α ϑ : ℝ, ∀ Q n : ℕ, 1 ≤ Q → n < 2 ^ Q →
  ∀ μ ν : ℕ, 1 ≤ μ → μ ≤ ν → Real.logb 2 x / 5 ≤ μ → ∀ a b : ℕ → ℂ, CoefOK x a b →
    ‖boxSum x α ϑ n Q μ ν a b‖ ≤
      C * 2 ^ (μ - 1) * 2 ^ (ν - 1) * Real.logb 2 x ^ (7.25 : ℝ) *
        Real.exp (-(2 : ℝ)⁻¹ ^ 35 * distInt (2 * α) ^ 2 * Real.logb 2 x)

/-- **Type II box bound for Theorem N′** (`E'^{1/4} ≪ exp(-2^{-36}L/(R+1))`, with the offset of
Lemma `lem:wgG`). Interface for work package D8-N2; not used by Part A. -/
def TypeIIBoxBoundP (C : ℝ) : Prop :=
  ∀ x : ℝ, 2 ≤ x → ∀ α ϑ : ℝ, ∀ Q n R : ℕ, 1 ≤ Q → n < 2 ^ Q → 2 ^ (Q - 1) ≤ n → 1 ≤ R →
  D8Analytic4.NoRunLonger n Q R → distInt (α - 1 / 2) ≤ 0.04 →
  ∀ μ ν : ℕ, 1 ≤ μ → μ ≤ ν → Real.logb 2 x / 5 ≤ μ → ∀ a b : ℕ → ℂ, CoefOK x a b →
    ‖boxSum x α ϑ n Q μ ν a b‖ ≤
      C * 2 ^ (μ - 1) * 2 ^ (ν - 1) * Real.logb 2 x ^ (7.25 : ℝ) *
        Real.exp (-(2 : ℝ)⁻¹ ^ 36 * Real.logb 2 x / (R + 1))

end DigitSums.D8TheoremNI

#print axioms DigitSums.D8TheoremNI.thmNWith
#print axioms DigitSums.D8TheoremNI.thmNpWith
#print axioms DigitSums.D8TheoremNI.thmN
