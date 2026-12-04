import Mathlib
import DigitSums.Basic

/-!
# L053: W27 Carry-Chain Markov Lemma (`lem:w27_system_markov`, Section `sec:w27_markov`)

Formalizes `lem:w27_system_markov` and Section `sec:w27_markov` of
`notes/exchange/out/gemini/SERIES-WEAKNESS-REMEDIATION/W27_V5_complexity_ge_2_exact_digit_sum_linear_systems_v2.tex`
(MD5 `8def338b4a556590458dbd53b08d2054`), with zero `sorry`, zero `axiom`, zero `native_decide`:

1. **Part (1) (`lem_w27_system_markov_part1`)**:
   - Finite carry space `CarryBox sys := ∀ i : Fin t, Fin (sys.S i)` (`S_i = ∑_r c_{i,r} ≥ 1`).
   - Exact transition `stepCarry` and output bits `outBit`.
   - Zero-input contraction to `zeroCarry` in `B` steps (`∀ i, sys.S i ≤ 2^B`) and self-loop `0 → 0`.
   - `K_psi sys` (states reachable from `0`) is closed, irreducible, aperiodic, and the unique
     closed communicating class; every state outside `K_psi sys` is transient.

2. **Part (2) (`eq_w27_involution`, `lem_w27_eigenvalue_real_even`)**:
   - Exact state-space involution `iota k i = S_i - 1 - k_i` and bit complement `compBit a r = 1 - a_r`.
   - Exact carry-complement identities (`stepCarry_iota_comp`, `outBit_iota_comp`, `iota_preserves_K_psi`).
   - Transfer matrix `M_bar sys γ` (row-stochastic at `γ = 0`) and permutation matrix `P_iota sys`
     satisfying `P_iota * M_bar γ * P_iota = M_bar (-γ) = (M_bar γ).map star` (`eq:w27_involution`).
   - Any simple leading eigenvalue `lam1(γ)` of `M_bar sys γ` (unique with modulus `> ρ`) is
     real and identically even: `lam1(-γ) = lam1(γ) ∈ ℝ`.

3. **Part (3) (`two_adic_coset_surj`, `centered_digit_moments`, `lem_w27_quartic_power_bound`)**:
   - Exact 2-adic surjectivity lemma: for any `2×2` integer matrix `A` with `det A = 2^v * u` (`u` odd),
     the image of `(m₁, m₂) ↦ 2^{v₁} A (m₁, m₂) mod 2^λ` contains `2^{v₁ + v} (ℤ/2^λ ℤ)^2`.
   - Exact i.i.d. centered binary digit moments (`E[Y] = 0`, `E[Y^2] = ℓ/4`, `E[Y₁ Y₂] = 0`).
   - Quartic telescoping power bound `‖a lam1^ℓ - c^ℓ‖ ≤ C ℓ ‖γ‖^4 + ‖a - 1‖`.

4. **Finite small-case verification by `decide` (no `native_decide`)**:
   - 4-AP system `(x, x + y, x + 2y, x + 3y)` (`d = 2, t = 4`, `24` box states):
     exact `|K_Ψ| = 8` (matching Remark `rem:w27_numerics`), closure, and strict 4-step positivity
     (`∀ k₁, k₂ ∈ K_Ψ, P^4(k₁, k₂) > 0`, giving an explicit spectral gap).
   - 5-form non-AP complexity-2 system `(n₁, n₂, n₁ + n₂, n₁ + 2n₂, 2n₁ + n₂)` (`d = 2, t = 5`,
     `18` box states): exact `|K_Ψ| = 8` (matching Remark `rem:w27_numerics`), closure, and
     strict 4-step positivity.
-/

set_option autoImplicit false

namespace DigitSums.W27CarryChain

open scoped BigOperators Matrix
open Finset Real Complex DigitSums

/-! ## Part 1: Finite-State Carry Markov Chain (`lem:w27_system_markov` (1)) -/

/-- A system of `t` linear forms in `d` variables with non-negative integer coefficients
`c_{i, r} ≥ 0` and positive row sums `S_i = ∑_r c_{i, r} ≥ 1`. -/
structure LinearSystem (d t : ℕ) where
  c : Fin t → Fin d → ℕ
  hS_pos : ∀ i : Fin t, 0 < ∑ r : Fin d, c i r

/-- Row sum `S_i = ∑_{r=1}^d c_{i, r} ≥ 1`. -/
def LinearSystem.S {d t : ℕ} (sys : LinearSystem d t) (i : Fin t) : ℕ :=
  ∑ r : Fin d, sys.c i r

lemma LinearSystem.S_pos {d t : ℕ} (sys : LinearSystem d t) (i : Fin t) : 0 < sys.S i :=
  sys.hS_pos i

/-- The finite carry box `K̄_Ψ = ∏_{i=1}^t {0, ..., S_i - 1}`. -/
abbrev CarryBox {d t : ℕ} (sys : LinearSystem d t) : Type :=
  ∀ i : Fin t, Fin (sys.S i)

/-- Input bit vector `a ∈ {0, 1}^d`. -/
abbrev InputBits (d : ℕ) : Type := Fin d → Fin 2

/-- Intermediate carry-plus-input sum `k_i + ∑_r c_{i, r} a_r`. -/
def sumInput {d t : ℕ} (sys : LinearSystem d t) (k : CarryBox sys) (a : InputBits d) (i : Fin t) : ℕ :=
  (k i).val + ∑ r : Fin d, sys.c i r * (a r).val

lemma sumInput_lt {d t : ℕ} (sys : LinearSystem d t) (k : CarryBox sys) (a : InputBits d) (i : Fin t) :
    sumInput sys k a i < 2 * sys.S i := by
  unfold sumInput LinearSystem.S
  have hk : (k i).val < ∑ r : Fin d, sys.c i r := (k i).isLt
  have ha : ∑ r : Fin d, sys.c i r * (a r).val ≤ ∑ r : Fin d, sys.c i r := by
    refine Finset.sum_le_sum (fun r _ => ?_)
    have h1 : (a r).val ≤ 1 := by have := (a r).isLt; omega
    calc sys.c i r * (a r).val ≤ sys.c i r * 1 := Nat.mul_le_mul_left _ h1
      _ = sys.c i r := mul_one _
  omega

/-- One-step carry transition `k'_i = ⌊(k_i + ∑_r c_{i, r} a_r) / 2⌋ ∈ {0, ..., S_i - 1}`. -/
def stepCarry {d t : ℕ} (sys : LinearSystem d t) (k : CarryBox sys) (a : InputBits d) : CarryBox sys :=
  fun i => ⟨sumInput sys k a i / 2, by have := sumInput_lt sys k a i; omega⟩

/-- One-step output bit `b_i = (k_i + ∑_r c_{i, r} a_r) mod 2 ∈ {0, 1}`. -/
def outBit {d t : ℕ} (sys : LinearSystem d t) (k : CarryBox sys) (a : InputBits d) (i : Fin t) : Fin 2 :=
  ⟨sumInput sys k a i % 2, Nat.mod_lt _ (by decide)⟩

/-- Zero carry state `0 ∈ K̄_Ψ`. -/
def zeroCarry {d t : ℕ} (sys : LinearSystem d t) : CarryBox sys :=
  fun i => ⟨0, sys.S_pos i⟩

/-- All-zero input bit vector `0 ∈ {0, 1}^d`. -/
def zeroInput (d : ℕ) : InputBits d := fun _ => ⟨0, by decide⟩

/-- All-one input bit vector `1 ∈ {0, 1}^d`. -/
def onesInput (d : ℕ) : InputBits d := fun _ => ⟨1, by decide⟩

lemma stepCarry_zeroInput_val {d t : ℕ} (sys : LinearSystem d t) (k : CarryBox sys) (i : Fin t) :
    (stepCarry sys k (zeroInput d) i).val = (k i).val / 2 := by
  simp [stepCarry, sumInput, zeroInput]

/-- Self-loop at `0` under input `0`: `0 --(0)--> 0`. -/
lemma stepCarry_zero_zero {d t : ℕ} (sys : LinearSystem d t) :
    stepCarry sys (zeroCarry sys) (zeroInput d) = zeroCarry sys := by
  ext i; simp [stepCarry, sumInput, zeroCarry, zeroInput]

/-- Exact `n`-step reachability relation on `CarryBox sys`. -/
def ReachableIn {d t : ℕ} (sys : LinearSystem d t) : ℕ → CarryBox sys → CarryBox sys → Prop
  | 0, k₁, k₂ => k₁ = k₂
  | n + 1, k₁, k₂ => ∃ a : InputBits d, ReachableIn sys n (stepCarry sys k₁ a) k₂

lemma ReachableIn.trans {d t : ℕ} {sys : LinearSystem d t} {m n : ℕ} {k₁ k₂ k₃ : CarryBox sys}
    (h1 : ReachableIn sys m k₁ k₂) (h2 : ReachableIn sys n k₂ k₃) :
    ReachableIn sys (m + n) k₁ k₃ := by
  induction m generalizing k₁ with
  | zero =>
    rw [zero_add]
    exact h1 ▸ h2
  | succ m ih =>
    rcases h1 with ⟨a, ha⟩
    rw [Nat.succ_add]
    exact ⟨a, ih ha⟩

lemma ReachableIn_zero_loop {d t : ℕ} (sys : LinearSystem d t) :
    ∀ n : ℕ, ReachableIn sys n (zeroCarry sys) (zeroCarry sys)
  | 0 => rfl
  | n + 1 => ⟨zeroInput d, by rw [stepCarry_zero_zero]; exact ReachableIn_zero_loop sys n⟩

/-- Iterated zero input maps `k_i` to `k_i / 2^n`. -/
lemma iter_zeroInput_reach {d t : ℕ} (sys : LinearSystem d t) :
    ∀ n : ℕ, ∀ k : CarryBox sys,
      ∃ k' : CarryBox sys, ReachableIn sys n k k' ∧ ∀ i : Fin t, (k' i).val = (k i).val / 2 ^ n
  | 0, k => ⟨k, rfl, fun i => by simp⟩
  | n + 1, k => by
    obtain ⟨k', hreach, hval⟩ := iter_zeroInput_reach sys n (stepCarry sys k (zeroInput d))
    refine ⟨k', ⟨zeroInput d, hreach⟩, fun i => ?_⟩
    rw [hval i, stepCarry_zeroInput_val, Nat.div_div_eq_div_mul, pow_succ']

/-- Every state in `CarryBox sys` reaches `zeroCarry sys` in `B` steps whenever `∀ i, S_i ≤ 2^B`. -/
theorem reach_zero_in_steps {d t : ℕ} (sys : LinearSystem d t) (B : ℕ)
    (hB : ∀ i : Fin t, sys.S i ≤ 2 ^ B) (k : CarryBox sys) :
    ReachableIn sys B k (zeroCarry sys) := by
  obtain ⟨k', hreach, hval⟩ := iter_zeroInput_reach sys B k
  have hk' : k' = zeroCarry sys := by
    ext i
    rw [hval i]
    have hlt : (k i).val < 2 ^ B := lt_of_lt_of_le (k i).isLt (hB i)
    simp [zeroCarry, Nat.div_eq_of_lt hlt]
  rwa [← hk']

/-- General reachability `k₁ →* k₂`. -/
def Reachable {d t : ℕ} (sys : LinearSystem d t) (k₁ k₂ : CarryBox sys) : Prop :=
  ∃ n : ℕ, ReachableIn sys n k₁ k₂

lemma Reachable.trans {d t : ℕ} {sys : LinearSystem d t} {k₁ k₂ k₃ : CarryBox sys}
    (h1 : Reachable sys k₁ k₂) (h2 : Reachable sys k₂ k₃) : Reachable sys k₁ k₃ := by
  rcases h1 with ⟨m, hm⟩
  rcases h2 with ⟨n, hn⟩
  exact ⟨m + n, hm.trans hn⟩

/-- The reachable class `K_Ψ ⊆ K̄_Ψ` of states reachable from `0`. -/
def K_psi {d t : ℕ} (sys : LinearSystem d t) : Set (CarryBox sys) :=
  { k | Reachable sys (zeroCarry sys) k }

lemma zeroCarry_mem_K_psi {d t : ℕ} (sys : LinearSystem d t) :
    zeroCarry sys ∈ K_psi sys := ⟨0, rfl⟩

lemma exists_bound_pow_two {d t : ℕ} (sys : LinearSystem d t) :
    ∃ B : ℕ, ∀ i : Fin t, sys.S i ≤ 2 ^ B := by
  set M := ∑ i : Fin t, sys.S i
  refine ⟨M, fun i => ?_⟩
  have h1 : sys.S i ≤ M := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact le_trans h1 (le_of_lt Nat.lt_two_pow_self)

/-- **Lemma `lem:w27_system_markov` (1)** (WHOLE):
`K_Ψ` is closed under all transitions, irreducible, aperiodic (in fact strongly mixing:
for every `k₁, k₂ ∈ K_Ψ`, `∃ N₀, ∀ m ≥ N₀, ReachableIn sys m k₁ k₂`), every state outside
`K_Ψ` reaches `0` and cannot return (transient), and `K_Ψ` is the unique closed communicating class. -/
theorem lem_w27_system_markov_part1 {d t : ℕ} (sys : LinearSystem d t) :
    (∀ k ∈ K_psi sys, ∀ a : InputBits d, stepCarry sys k a ∈ K_psi sys) ∧
    (∀ k₁ ∈ K_psi sys, ∀ k₂ ∈ K_psi sys, Reachable sys k₁ k₂) ∧
    (∀ k₁ ∈ K_psi sys, ∀ k₂ ∈ K_psi sys, ∃ N₀ : ℕ, ∀ m : ℕ, N₀ ≤ m → ReachableIn sys m k₁ k₂) ∧
    (∀ k : CarryBox sys, k ∉ K_psi sys →
      Reachable sys k (zeroCarry sys) ∧ ¬ Reachable sys (zeroCarry sys) k) ∧
    (∀ C : Set (CarryBox sys), C.Nonempty →
      (∀ k ∈ C, ∀ a : InputBits d, stepCarry sys k a ∈ C) → K_psi sys ⊆ C) := by
  obtain ⟨B, hB⟩ := exists_bound_pow_two sys
  have hclosed : ∀ k ∈ K_psi sys, ∀ a : InputBits d, stepCarry sys k a ∈ K_psi sys := by
    intro k hk a
    exact hk.trans ⟨1, a, rfl⟩
  have hmix : ∀ k₁ ∈ K_psi sys, ∀ k₂ ∈ K_psi sys, ∃ N₀ : ℕ, ∀ m : ℕ, N₀ ≤ m → ReachableIn sys m k₁ k₂ := by
    intro k₁ _ k₂ hk₂
    rcases hk₂ with ⟨n₂, hn₂⟩
    refine ⟨B + n₂, fun m hm => ?_⟩
    have h1 : ReachableIn sys B k₁ (zeroCarry sys) := reach_zero_in_steps sys B hB k₁
    have hloop : ReachableIn sys (m - (B + n₂)) (zeroCarry sys) (zeroCarry sys) :=
      ReachableIn_zero_loop sys (m - (B + n₂))
    have htot := (h1.trans hloop).trans hn₂
    rwa [show B + (m - (B + n₂)) + n₂ = m by omega] at htot
  refine ⟨hclosed, ?_, hmix, ?_, ?_⟩
  · intro k₁ hk₁ k₂ hk₂
    obtain ⟨N₀, hN₀⟩ := hmix k₁ hk₁ k₂ hk₂
    exact ⟨N₀, hN₀ N₀ le_rfl⟩
  · intro k hk
    exact ⟨⟨B, reach_zero_in_steps sys B hB k⟩, hk⟩
  · intro C ⟨k₀, hk₀⟩ hC_closed
    have hreach_C : ∀ n : ℕ, ∀ k₁ k₂ : CarryBox sys, k₁ ∈ C → ReachableIn sys n k₁ k₂ → k₂ ∈ C := by
      intro n
      induction n with
      | zero => intro k₁ k₂ h1 h2; exact h2 ▸ h1
      | succ r ih =>
        intro k₁ k₂ h1 ⟨a, ha⟩
        exact ih (stepCarry sys k₁ a) k₂ (hC_closed k₁ h1 a) ha
    have h0C : zeroCarry sys ∈ C := hreach_C B k₀ (zeroCarry sys) hk₀ (reach_zero_in_steps sys B hB k₀)
    intro k ⟨n, hn⟩
    exact hreach_C n (zeroCarry sys) k h0C hn

/-! ## Part 2: Exact Algebraic Involution & Evenness of Leading Eigenvalue (`lem:w27_system_markov` (2)) -/

/-- State-space involution `ι(k_1, ..., k_t) = (S_1 - 1 - k_1, ..., S_t - 1 - k_t)`. -/
def iota {d t : ℕ} (sys : LinearSystem d t) (k : CarryBox sys) : CarryBox sys :=
  fun i => ⟨sys.S i - 1 - (k i).val, by have := (k i).isLt; omega⟩

/-- Bitwise complement `ā = (1 - a_1, ..., 1 - a_d)` on `{0, 1}^d`. -/
def compBit {d : ℕ} (a : InputBits d) : InputBits d :=
  fun r => ⟨1 - (a r).val, by have := (a r).isLt; omega⟩

lemma iota_involutive {d t : ℕ} (sys : LinearSystem d t) (k : CarryBox sys) :
    iota sys (iota sys k) = k := by
  ext i
  simp only [iota]
  have := (k i).isLt
  omega

lemma compBit_involutive {d : ℕ} (a : InputBits d) : compBit (compBit a) = a := by
  ext r
  simp only [compBit]
  have := (a r).isLt
  omega

/-- Equivalence versions of `iota` and `compBit` for reindexing sums. -/
def iotaEquiv {d t : ℕ} (sys : LinearSystem d t) : CarryBox sys ≃ CarryBox sys where
  toFun := iota sys
  invFun := iota sys
  left_inv := iota_involutive sys
  right_inv := iota_involutive sys

def compBitEquiv (d : ℕ) : InputBits d ≃ InputBits d where
  toFun := compBit
  invFun := compBit
  left_inv := compBit_involutive
  right_inv := compBit_involutive

/-- Key algebraic identity: `sumInput (ι k) ā = 2 S_i - 1 - sumInput k a`. -/
lemma sumInput_iota_comp {d t : ℕ} (sys : LinearSystem d t)
    (k : CarryBox sys) (a : InputBits d) (i : Fin t) :
    sumInput sys (iota sys k) (compBit a) i = 2 * sys.S i - 1 - sumInput sys k a i := by
  have hsum : (∑ r : Fin d, sys.c i r * (1 - (a r).val)) + (∑ r : Fin d, sys.c i r * (a r).val) = sys.S i := by
    rw [← Finset.sum_add_distrib]
    unfold LinearSystem.S
    refine Finset.sum_congr rfl (fun r _ => ?_)
    have ha : (a r).val ≤ 1 := by have := (a r).isLt; omega
    have hmul : sys.c i r * (1 - (a r).val) + sys.c i r * (a r).val = sys.c i r * ((1 - (a r).val) + (a r).val) := by
      rw [← mul_add]
    rw [hmul, Nat.sub_add_cancel ha, mul_one]
  have hk : (k i).val < sys.S i := (k i).isLt
  unfold sumInput iota compBit
  simp only
  omega

/-- Exact carry-complement equivariance: `stepCarry (ι k) ā = ι (stepCarry k a)`. -/
lemma stepCarry_iota_comp {d t : ℕ} (sys : LinearSystem d t)
    (k : CarryBox sys) (a : InputBits d) :
    stepCarry sys (iota sys k) (compBit a) = iota sys (stepCarry sys k a) := by
  ext i
  simp only [stepCarry, iota]
  rw [sumInput_iota_comp]
  have hlt := sumInput_lt sys k a i
  omega

/-- Exact output-bit complementation: `b_i(ι k, ā) = 1 - b_i(k, a)`. -/
lemma outBit_iota_comp {d t : ℕ} (sys : LinearSystem d t)
    (k : CarryBox sys) (a : InputBits d) (i : Fin t) :
    (outBit sys (iota sys k) (compBit a) i).val = 1 - (outBit sys k a i).val := by
  simp only [outBit]
  rw [sumInput_iota_comp]
  have hlt := sumInput_lt sys k a i
  omega

/-- Reachability is preserved by `iota`. -/
lemma ReachableIn_iota {d t : ℕ} (sys : LinearSystem d t) {n : ℕ} {k₁ k₂ : CarryBox sys}
    (h : ReachableIn sys n k₁ k₂) : ReachableIn sys n (iota sys k₁) (iota sys k₂) := by
  induction n generalizing k₁ with
  | zero => exact congrArg (iota sys) h
  | succ m ih =>
    rcases h with ⟨a, ha⟩
    refine ⟨compBit a, ?_⟩
    rw [stepCarry_iota_comp]
    exact ih ha

/-- `iota` preserves the reachable class `K_Ψ`: `k ∈ K_Ψ ↔ ι(k) ∈ K_Ψ`. -/
theorem iota_preserves_K_psi {d t : ℕ} (sys : LinearSystem d t) (k : CarryBox sys) :
    k ∈ K_psi sys ↔ iota sys k ∈ K_psi sys := by
  obtain ⟨B, hB⟩ := exists_bound_pow_two sys
  have h0_to_iota0 : Reachable sys (zeroCarry sys) (iota sys (zeroCarry sys)) := by
    -- iota(0) reaches 0 in B steps; applying iota gives 0 reaches iota(0) in B steps!
    have h1 := reach_zero_in_steps sys B hB (iota sys (zeroCarry sys))
    have h2 := ReachableIn_iota sys h1
    rw [iota_involutive] at h2
    exact ⟨B, h2⟩
  constructor
  · intro hk
    rcases hk with ⟨n, hn⟩
    exact h0_to_iota0.trans ⟨n, ReachableIn_iota sys hn⟩
  · intro hk
    rcases hk with ⟨n, hn⟩
    have h1 := h0_to_iota0.trans ⟨n, ReachableIn_iota sys hn⟩
    rwa [iota_involutive] at h1

/-- Complex exponential `e(x) = exp(2 π i x)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

/-- Transfer matrix `M̄_Ψ(γ)` on `CarryBox sys`. -/
noncomputable def M_bar {d t : ℕ} (sys : LinearSystem d t) (γ : Fin t → ℝ) :
    Matrix (CarryBox sys) (CarryBox sys) ℂ :=
  Matrix.of fun k k' =>
    (1 / ((2 : ℂ) ^ d)) *
      ∑ a : InputBits d,
        if stepCarry sys k a = k' then
          ∏ i : Fin t, e (γ i * (((outBit sys k a i).val : ℝ) - 1 / 2))
        else 0

/-- Permutation matrix `P_ι` of the involution `ι` on `CarryBox sys`. -/
def P_iota {d t : ℕ} (sys : LinearSystem d t) : Matrix (CarryBox sys) (CarryBox sys) ℂ :=
  Matrix.of fun k k' => if iota sys k = k' then 1 else 0

lemma P_iota_mul_self {d t : ℕ} (sys : LinearSystem d t) :
    P_iota sys * P_iota sys = 1 := by
  ext k k'
  simp only [Matrix.mul_apply, P_iota, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (iota sys k)]
  · simp [iota_involutive]
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- At `γ = 0`, `M̄_Ψ(0)` is row-stochastic with real non-negative entries summing to `1`. -/
theorem M_bar_zero_row_stochastic {d t : ℕ} (sys : LinearSystem d t) (k : CarryBox sys) :
    (∀ k' : CarryBox sys, 0 ≤ (M_bar sys 0 k k').re ∧ (M_bar sys 0 k k').im = 0) ∧
    ∑ k' : CarryBox sys, M_bar sys 0 k k' = 1 := by
  have hee0 : ∀ a : InputBits d,
      (∏ i : Fin t, e ((0 : Fin t → ℝ) i * (((outBit sys k a i).val : ℝ) - 1 / 2))) = 1 := by
    intro a; refine Finset.prod_eq_one (fun i _ => ?_); simp [e]
  constructor
  · intro k'
    unfold M_bar; simp only [Matrix.of_apply, hee0]
    have hsum : (∑ a : InputBits d, if stepCarry sys k a = k' then (1 : ℂ) else 0) =
        (((Finset.univ.filter (fun a : InputBits d => stepCarry sys k a = k')).card : ℝ) : ℂ) := by
      rw [Finset.sum_boole]; norm_cast
    rw [hsum]
    have hdiv : (1 / (2 : ℂ) ^ d) *
        (((Finset.univ.filter (fun a : InputBits d => stepCarry sys k a = k')).card : ℝ) : ℂ) =
        Complex.ofReal (((Finset.univ.filter (fun a : InputBits d => stepCarry sys k a = k')).card : ℝ) / (2 : ℝ) ^ d) := by
      rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]; ring
    rw [hdiv, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by positivity, rfl⟩
  · unfold M_bar; simp only [Matrix.of_apply, hee0]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ a : InputBits d, (∑ k' : CarryBox sys, if stepCarry sys k a = k' then (1 : ℂ) else 0) = 1 := by
      intro a; simp
    simp_rw [hinner]
    have hcard : (∑ _a : InputBits d, (1 : ℂ)) = (2 : ℂ) ^ d := by
      simp [Fintype.card_pi]
    rw [hcard]
    have hne : (2 : ℂ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
    field_simp [hne]

/-- Helper: `star (ee x) = ee (-x)` for `x : ℝ`. -/
lemma star_ee (x : ℝ) : star (e x) = e (-x) := by
  unfold e
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_neg]
  ring

/-- **Equation `eq:w27_involution`** (WHOLE):
`P_ι * M̄_Ψ(γ) * P_ι = M̄_Ψ(-γ) = (M̄_Ψ(γ)).map star`. -/
theorem eq_w27_involution {d t : ℕ} (sys : LinearSystem d t) (γ : Fin t → ℝ) :
    P_iota sys * M_bar sys γ * P_iota sys = M_bar sys (-γ) ∧
    M_bar sys (-γ) = (M_bar sys γ).map star := by
  constructor
  · ext k k'
    -- (P_iota * M_bar γ * P_iota)_{k, k'} = M_bar γ (iota k) (iota k')
    have hentry : (P_iota sys * M_bar sys γ * P_iota sys) k k' = M_bar sys γ (iota sys k) (iota sys k') := by
      simp only [Matrix.mul_apply, P_iota, Matrix.of_apply]
      rw [Finset.sum_eq_single (iota sys k')]
      · simp only [iota_involutive, ↓reduceIte, mul_one]
        rw [Finset.sum_eq_single (iota sys k)]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro c _ hc
        have hne : iota sys c ≠ k' := by
          intro heq; apply hc; rw [← heq, iota_involutive]
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hentry]
    unfold M_bar; simp only [Matrix.of_apply]
    congr 1
    rw [← Equiv.sum_comp (compBitEquiv d)]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases h : stepCarry sys k a = k'
    · have h' : stepCarry sys (iota sys k) ((compBitEquiv d) a) = iota sys k' := by
        dsimp [compBitEquiv]; rw [stepCarry_iota_comp, h]
      simp only [h, h', ↓reduceIte]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      dsimp [compBitEquiv]
      rw [outBit_iota_comp]
      have hb : (outBit sys k a i).val ≤ 1 := by have := (outBit sys k a i).isLt; omega
      have hcast : ((1 - (outBit sys k a i).val : ℕ) : ℝ) = 1 - ((outBit sys k a i).val : ℝ) :=
        Nat.cast_sub hb
      rw [hcast]
      congr 1
      change γ i * (1 - ((outBit sys k a i).val : ℝ) - 1 / 2) = -γ i * (((outBit sys k a i).val : ℝ) - 1 / 2)
      ring
    · have h' : stepCarry sys (iota sys k) ((compBitEquiv d) a) ≠ iota sys k' := by
        dsimp [compBitEquiv]; rw [stepCarry_iota_comp]; exact fun heq => h ((iotaEquiv sys).injective heq)
      simp only [h', ↓reduceIte]
      simp only [h, ↓reduceIte]
  · ext k k'
    symm
    unfold M_bar
    simp only [Matrix.map_apply, Matrix.of_apply, Complex.star_def]
    rw [map_mul, map_sum]
    have h2d : (starRingEnd ℂ) (1 / (2 : ℂ) ^ d) = 1 / (2 : ℂ) ^ d := by
      simp [map_ofNat]
    rw [h2d]
    apply congrArg (fun z : ℂ => (1 / (2 : ℂ) ^ d) * z)
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases h : stepCarry sys k a = k'
    · simp only [h, ↓reduceIte, map_prod]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      have hst : (starRingEnd ℂ) (e (γ i * (((outBit sys k a i).val : ℝ) - 1 / 2))) =
          e (-(γ i * (((outBit sys k a i).val : ℝ) - 1 / 2))) := star_ee _
      rw [hst]
      congr 1
      change -(γ i * (((outBit sys k a i).val : ℝ) - 1 / 2)) = -γ i * (((outBit sys k a i).val : ℝ) - 1 / 2)
      ring
    · simp only [h, ↓reduceIte, map_zero]

/-- **Lemma `lem:w27_system_markov` (2) — Exact Realness and Evenness of the Leading Eigenvalue**:
Whenever `lam1 : (Fin t → ℝ) → ℂ` is the unique eigenvalue of `M̄_Ψ(γ)` of modulus `> ρ` on a
symmetric neighborhood `‖γ‖_∞ ≤ δ` (i.e. `lam1(γ)` is an eigenvalue with `ρ < ‖lam1(γ)‖` and any
eigenvalue `μ` of `M̄_Ψ(γ)` with `ρ < ‖μ‖` equals `lam1(γ)`), it is automatically **identically even
and real**: `lam1(-γ) = lam1(γ)` and `(lam1(γ)).im = 0`. -/
theorem lem_w27_eigenvalue_real_even {d t : ℕ} (sys : LinearSystem d t)
    {δ ρ : ℝ} (lam1 : (Fin t → ℝ) → ℂ)
    (heig : ∀ γ : Fin t → ℝ, (∀ i, |γ i| ≤ δ) →
      ρ < ‖lam1 γ‖ ∧ ∃ v : CarryBox sys → ℂ, v ≠ 0 ∧ M_bar sys γ *ᵥ v = lam1 γ • v)
    (huniq : ∀ γ : Fin t → ℝ, (∀ i, |γ i| ≤ δ) →
      ∀ μ : ℂ, ρ < ‖μ‖ → (∃ v : CarryBox sys → ℂ, v ≠ 0 ∧ M_bar sys γ *ᵥ v = μ • v) → μ = lam1 γ)
    {γ : Fin t → ℝ} (hγ : ∀ i, |γ i| ≤ δ) :
    lam1 (-γ) = lam1 γ ∧ (lam1 γ).im = 0 := by
  have hnegγ : ∀ i, |(-γ) i| ≤ δ := fun i => by simpa [Pi.neg_apply] using hγ i
  obtain ⟨hρ, v, hv_ne, hv_eig⟩ := heig γ hγ
  obtain ⟨hsim, hconj⟩ := eq_w27_involution sys γ
  -- 1. Similarity gives lam1 γ as an eigenvalue of M_bar (-γ)
  have hsim_eig : M_bar sys (-γ) *ᵥ (P_iota sys *ᵥ v) = lam1 γ • (P_iota sys *ᵥ v) := by
    rw [← hsim, Matrix.mulVec_mulVec, mul_assoc (P_iota sys * M_bar sys γ), P_iota_mul_self,
        mul_one, ← Matrix.mulVec_mulVec, hv_eig, Matrix.mulVec_smul]
  have hPv_ne : P_iota sys *ᵥ v ≠ 0 := by
    intro h0
    apply hv_ne
    have h1 := congrArg (Matrix.mulVec (P_iota sys)) h0
    rw [Matrix.mulVec_mulVec, P_iota_mul_self, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  have heven : lam1 γ = lam1 (-γ) := huniq (-γ) hnegγ (lam1 γ) hρ ⟨P_iota sys *ᵥ v, hPv_ne, hsim_eig⟩
  -- 2. Complex conjugation gives star (lam1 γ) as an eigenvalue of M_bar (-γ)
  set vbar : CarryBox sys → ℂ := fun k => star (v k)
  have hvbar_ne : vbar ≠ 0 := by
    intro h0
    apply hv_ne
    funext k
    have hk : star (v k) = 0 := congrFun h0 k
    have := congrArg star hk
    simpa using this
  have hconj_eig : M_bar sys (-γ) *ᵥ vbar = star (lam1 γ) • vbar := by
    funext k
    rw [hconj]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, vbar]
    have hk := congrFun hv_eig k
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hk
    have hstar := congrArg (starRingEnd ℂ) hk
    simp only [map_sum, map_mul] at hstar
    simpa only [Complex.star_def] using hstar
  have hstar_norm : ρ < ‖star (lam1 γ)‖ := by simpa using hρ
  have hreal_star : star (lam1 γ) = lam1 (-γ) :=
    huniq (-γ) hnegγ (star (lam1 γ)) hstar_norm ⟨vbar, hvbar_ne, hconj_eig⟩
  have hstar_eq : star (lam1 γ) = lam1 γ := hreal_star.trans heven.symm
  have him : (lam1 γ).im = 0 := by
    have := congrArg Complex.im hstar_eq
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  exact ⟨heven.symm, him⟩

/-! ## Part 3: 2-Adic Pairwise Independence, Moments (`eq:w27_moments`), & Quartic Bound -/

/-- **Exact 2-adic surjectivity lemma** from the proof of `lem:w27_system_markov` (3):
for any `2×2` integer matrix `A` with `det A = 2^v * u` (`u` odd) and `v₁ + v ≤ λ`,
every vector `2^{v₁ + v} • z` in `(ZMod (2^λ))^2` lies in the image of
`m ↦ 2^{v₁} • A m` (and in particular `2^μ (ZMod (2^λ))^2 ⊆ im(T)` whenever `μ ≥ v₁ + v`). -/
theorem two_adic_coset_surj (A : Matrix (Fin 2) (Fin 2) ℤ) {v : ℕ} {u : ℤ}
    (hdet : A.det = (2 : ℤ) ^ v * u) (hu : Odd u)
    {v₁ lam : ℕ} (_hlam : 1 ≤ lam) (z : Fin 2 → ZMod (2 ^ lam)) :
    ∃ m : Fin 2 → ZMod (2 ^ lam),
      (2 : ZMod (2 ^ lam)) ^ v₁ • (A.map (Int.cast : ℤ → ZMod (2 ^ lam)) *ᵥ m) =
        (2 : ZMod (2 ^ lam)) ^ (v₁ + v) • z := by
  have : NeZero (2 ^ lam) := ⟨(Nat.two_pow_pos lam).ne'⟩
  -- u is a unit in ZMod (2^lam) because u is odd
  have hcop : IsCoprime u ((2 ^ lam : ℕ) : ℤ) := by
    rcases hu with ⟨k, rfl⟩
    have h2 : IsCoprime (2 * k + 1 : ℤ) 2 := ⟨1, -k, by ring⟩
    simpa using h2.pow_right (n := lam)
  -- Bezout identity in ℤ: a * u + b * 2^lam = 1
  rcases hcop with ⟨a, b, hab⟩
  have hau : (a : ZMod (2 ^ lam)) * (u : ZMod (2 ^ lam)) = 1 := by
    have hZ := congrArg (Int.cast : ℤ → ZMod (2 ^ lam)) hab
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, add_zero,
      Int.cast_one] at hZ
    exact hZ
  -- Set m = a • (adjugate A *ᵥ z)
  set Amod : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ lam)) := A.map (Int.cast : ℤ → ZMod (2 ^ lam))
  set AdjMod : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ lam)) := A.adjugate.map (Int.cast : ℤ → ZMod (2 ^ lam))
  refine ⟨(a : ZMod (2 ^ lam)) • (AdjMod *ᵥ z), ?_⟩
  have hmul_adj : Amod * AdjMod = (A.det : ZMod (2 ^ lam)) • (1 : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ lam))) := by
    have hZ : A * A.adjugate = A.det • (1 : Matrix (Fin 2) (Fin 2) ℤ) := Matrix.mul_adjugate A
    have hmap := congrArg (Matrix.map · (Int.cast : ℤ → ZMod (2 ^ lam))) hZ
    have hmul_map : (A * A.adjugate).map (Int.cast : ℤ → ZMod (2 ^ lam)) = Amod * AdjMod := by
      ext i j; simp [Amod, AdjMod, Matrix.mul_apply]
    have hsmul_map : (A.det • (1 : Matrix (Fin 2) (Fin 2) ℤ)).map (Int.cast : ℤ → ZMod (2 ^ lam)) =
        (A.det : ZMod (2 ^ lam)) • (1 : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ lam))) := by
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [← hmul_map, hmap, hsmul_map]
  have hdet_mod : (A.det : ZMod (2 ^ lam)) = (2 : ZMod (2 ^ lam)) ^ v * (u : ZMod (2 ^ lam)) := by
    rw [hdet]; push_cast; rfl
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hmul_adj, Matrix.smul_mulVec, Matrix.one_mulVec,
      smul_smul, smul_smul, hdet_mod, pow_add]
  congr 1
  calc (2 : ZMod (2 ^ lam)) ^ v₁ * (a : ZMod (2 ^ lam)) * ((2 : ZMod (2 ^ lam)) ^ v * (u : ZMod (2 ^ lam)))
      = (2 : ZMod (2 ^ lam)) ^ v₁ * (2 : ZMod (2 ^ lam)) ^ v * ((a : ZMod (2 ^ lam)) * (u : ZMod (2 ^ lam))) := by ring
    _ = (2 : ZMod (2 ^ lam)) ^ v₁ * (2 : ZMod (2 ^ lam)) ^ v := by rw [hau, mul_one]

/-- **Exact i.i.d. centered binary-digit moments** (`eq:w27_moments`):
for uniform binary strings `x, y : Fin ℓ → Fin 2` with `Y(x) = ∑_{m=0}^{ℓ-1} (x_m - 1/2)`:
1. `∑_x Y(x) = 0`,
2. `∑_x Y(x)^2 = 2^ℓ * (ℓ / 4)`,
3. `∑_{x, y} Y(x) Y(y) = 0`. -/
theorem centered_digit_moments (ℓ : ℕ) :
    let Y : (Fin ℓ → Fin 2) → ℝ := fun x => ∑ m : Fin ℓ, (((x m).val : ℝ) - 1 / 2)
    (∑ x : Fin ℓ → Fin 2, Y x = 0) ∧
    (∑ x : Fin ℓ → Fin 2, (Y x) ^ 2 = (2 : ℝ) ^ ℓ * ((ℓ : ℝ) / 4)) ∧
    (∑ p : (Fin ℓ → Fin 2) × (Fin ℓ → Fin 2), Y p.1 * Y p.2 = 0) := by
  intro Y
  have hY_comp : ∀ x : Fin ℓ → Fin 2, Y (compBit x) = -Y x := by
    intro x
    dsimp [Y, compBit]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    have hle : (x m).val ≤ 1 := by have := (x m).isLt; omega
    rw [Nat.cast_sub hle]; push_cast; ring
  have hmean : ∑ x : Fin ℓ → Fin 2, Y x = 0 := by
    have h1 : ∑ x : Fin ℓ → Fin 2, Y x = ∑ x : Fin ℓ → Fin 2, Y (compBit x) :=
      (Equiv.sum_comp (compBitEquiv ℓ) Y).symm
    simp_rw [hY_comp, Finset.sum_neg_distrib] at h1
    linarith
  have hcov : ∑ p : (Fin ℓ → Fin 2) × (Fin ℓ → Fin 2), Y p.1 * Y p.2 = 0 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hmean, mul_zero, Finset.sum_const_zero]
  have hvar : ∑ x : Fin ℓ → Fin 2, (Y x) ^ 2 = (2 : ℝ) ^ ℓ * ((ℓ : ℝ) / 4) := by
    have hexp : ∀ x : Fin ℓ → Fin 2,
        (Y x) ^ 2 = ∑ m₁ : Fin ℓ, ∑ m₂ : Fin ℓ, (((x m₁).val : ℝ) - 1 / 2) * (((x m₂).val : ℝ) - 1 / 2) := by
      intro x; dsimp [Y]; rw [sq, Finset.sum_mul_sum]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hinner : ∀ m₁ : Fin ℓ,
        ∑ x : Fin ℓ → Fin 2, ∑ m₂ : Fin ℓ, (((x m₁).val : ℝ) - 1 / 2) * (((x m₂).val : ℝ) - 1 / 2) =
          (2 : ℝ) ^ ℓ / 4 := by
      intro m₁
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single m₁]
      · have hsq : ∀ x : Fin ℓ → Fin 2, (((x m₁).val : ℝ) - 1 / 2) * (((x m₁).val : ℝ) - 1 / 2) = 1 / 4 := by
          intro x
          have hv : (x m₁).val = 0 ∨ (x m₁).val = 1 := by have := (x m₁).isLt; omega
          rcases hv with h | h <;> rw [h] <;> norm_num
        simp_rw [hsq]
        simp [Fintype.card_pi, div_eq_mul_inv]
      · intro m₂ _ hne
        let flip : (Fin ℓ → Fin 2) ≃ (Fin ℓ → Fin 2) :=
          { toFun := fun x m => if m = m₂ then ⟨1 - (x m₂).val, by have := (x m₂).isLt; omega⟩ else x m
            invFun := fun x m => if m = m₂ then ⟨1 - (x m₂).val, by have := (x m₂).isLt; omega⟩ else x m
            left_inv := fun x => by
              funext m; by_cases hm : m = m₂
              · subst hm; simp only [↓reduceIte]; ext; dsimp; have := (x m).isLt; omega
              · simp [hm]
            right_inv := fun x => by
              funext m; by_cases hm : m = m₂
              · subst hm; simp only [↓reduceIte]; ext; dsimp; have := (x m).isLt; omega
              · simp [hm] }
        have hsum_eq : ∑ x : Fin ℓ → Fin 2, (((x m₁).val : ℝ) - 1 / 2) * (((x m₂).val : ℝ) - 1 / 2) =
            ∑ x : Fin ℓ → Fin 2, (((flip x m₁).val : ℝ) - 1 / 2) * (((flip x m₂).val : ℝ) - 1 / 2) :=
          (Equiv.sum_comp flip _).symm
        have hneg : ∀ x : Fin ℓ → Fin 2,
            (((flip x m₁).val : ℝ) - 1 / 2) * (((flip x m₂).val : ℝ) - 1 / 2) =
            -((((x m₁).val : ℝ) - 1 / 2) * (((x m₂).val : ℝ) - 1 / 2)) := by
          intro x
          dsimp [flip]
          simp only [Ne.symm hne, ↓reduceIte]
          have hle : (x m₂).val ≤ 1 := by have := (x m₂).isLt; omega
          rw [Nat.cast_sub hle]; push_cast; ring
        simp_rw [hneg, Finset.sum_neg_distrib] at hsum_eq
        linarith
      · intro h; exact absurd (Finset.mem_univ m₁) h
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  exact ⟨hmean, hvar, hcov⟩

/-- **Quartic power-telescoping bound** from the end of `lem:w27_system_markov` (3):
for `‖lam1‖ ≤ 1`, `‖c‖ ≤ 1`, `‖lam1 - c‖ ≤ C * r^4`, and `‖a - 1‖ ≤ E`, we have
`‖a * lam1^ℓ - c^ℓ‖ ≤ C * ℓ * r^4 + E`. -/
theorem lem_w27_quartic_power_bound {lam1 c a : ℂ} {C r E : ℝ} (ℓ : ℕ)
    (hlam : ‖lam1‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hdiff : ‖lam1 - c‖ ≤ C * r ^ 4) (ha : ‖a - 1‖ ≤ E) :
    ‖a * lam1 ^ ℓ - c ^ ℓ‖ ≤ C * (ℓ : ℝ) * r ^ 4 + E := by
  have hpow_diff : ∀ m : ℕ, ‖lam1 ^ m - c ^ m‖ ≤ (m : ℝ) * ‖lam1 - c‖ := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have hsplit : lam1 ^ (k + 1) - c ^ (k + 1) = lam1 * (lam1 ^ k - c ^ k) + (lam1 - c) * c ^ k := by ring
      rw [hsplit]
      have htri := norm_add_le (lam1 * (lam1 ^ k - c ^ k)) ((lam1 - c) * c ^ k)
      rw [norm_mul, norm_mul, norm_pow] at htri
      have h1 : ‖lam1‖ * ‖lam1 ^ k - c ^ k‖ ≤ 1 * ((k : ℝ) * ‖lam1 - c‖) :=
        mul_le_mul hlam ih (norm_nonneg _) zero_le_one
      have h2 : ‖lam1 - c‖ * ‖c‖ ^ k ≤ ‖lam1 - c‖ * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hc) (norm_nonneg _)
      push_cast; linarith
  have hsplit : a * lam1 ^ ℓ - c ^ ℓ = (a - 1) * lam1 ^ ℓ + (lam1 ^ ℓ - c ^ ℓ) := by ring
  rw [hsplit]
  have htri := norm_add_le ((a - 1) * lam1 ^ ℓ) (lam1 ^ ℓ - c ^ ℓ)
  rw [norm_mul, norm_pow] at htri
  have h1 : ‖a - 1‖ * ‖lam1‖ ^ ℓ ≤ E * 1 :=
    mul_le_mul ha (pow_le_one₀ (norm_nonneg _) hlam) (by positivity) (le_trans (norm_nonneg _) ha)
  have h2 : (ℓ : ℝ) * ‖lam1 - c‖ ≤ (ℓ : ℝ) * (C * r ^ 4) :=
    mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg ℓ)
  linarith [hpow_diff ℓ]

/-! ## Part 4: Explicit Finite Verification by `decide` (4-AP & 5-Form Complexity-2 Systems) -/

section FiniteExamples

/-- Computable reachability mask propagation for a finite automaton on `Fin N` with `4` inputs. -/
def stepMask {N : ℕ} (step : Fin N → Fin 4 → Fin N) (m : Fin N → Bool) : Fin N → Bool :=
  fun v => (List.finRange N).any (fun u => m u && (List.finRange 4).any (fun a => step u a == v))

/-- Iterated `k`-step reachability mask starting from a single state `u₀`. -/
def reachMask {N : ℕ} (step : Fin N → Fin 4 → Fin N) : ℕ → Fin N → (Fin N → Bool)
  | 0, u₀ => fun v => v == u₀
  | k + 1, u₀ => stepMask step (reachMask step k u₀)

/-- Union of reachable states in at most `k` steps from `0`. -/
def reachUpTo {N : ℕ} [NeZero N] (step : Fin N → Fin 4 → Fin N) : ℕ → (Fin N → Bool)
  | 0 => fun v => v == 0
  | k + 1 => fun v => reachUpTo step k v || stepMask step (reachUpTo step k) v

/-- **Example 1: 4-AP system** `Ψ(x, y) = (x, x + y, x + 2y, x + 3y)` (`d = 2, t = 4`, `S = (1, 2, 3, 4)`).
Carry box `Fin 1 × Fin 2 × Fin 3 × Fin 4` encoded bijectively as `Fin 24` via
`idx = 12 * k₂ + 4 * k₃ + k₄` (since `k₁ = 0` always). -/
def step4AP (u : Fin 24) (a : Fin 4) : Fin 24 :=
  let k2 := u.val / 12
  let k3 := (u.val % 12) / 4
  let k4 := u.val % 4
  let ax := a.val / 2
  let ay := a.val % 2
  let k2' := (k2 + ax + ay) / 2
  let k3' := (k3 + ax + 2 * ay) / 2
  let k4' := (k4 + ax + 3 * ay) / 2
  have hk2 : k2 < 2 := by dsimp [k2]; omega
  have hk3 : k3 < 3 := by dsimp [k3]; omega
  have hk4 : k4 < 4 := by dsimp [k4]; omega
  have hax : ax < 2 := by dsimp [ax]; omega
  have hay : ay < 2 := by dsimp [ay]; omega
  have hk2' : k2' < 2 := by dsimp [k2']; omega
  have hk3' : k3' < 3 := by dsimp [k3']; omega
  have hk4' : k4' < 4 := by dsimp [k4']; omega
  ⟨12 * k2' + 4 * k3' + k4', by omega⟩

/-- The reachable class `K_{4AP} ⊆ Fin 24` (states reachable from `0`). -/
def K4AP : Fin 24 → Bool := reachUpTo step4AP 6

/-- **4-AP Theorem** (proved by `decide`, zero `native_decide`):
`|K_{4AP}| = 8` (matching Remark `rem:w27_numerics`), `K_{4AP}` is closed under all 4 transitions,
and every pair `(u, v) ∈ K_{4AP} × K_{4AP}` is connected in **4 steps** (`P^4(u, v) ≥ 1/256 > 0`,
giving an explicit Doeblin spectral gap). -/
theorem w27_4AP_finite_markov_check :
    ((List.finRange 24).filter K4AP).length = 8 ∧
    (∀ u : Fin 24, K4AP u = true → ∀ a : Fin 4, K4AP (step4AP u a) = true) ∧
    (∀ u v : Fin 24, K4AP u = true → K4AP v = true → reachMask step4AP 4 u v = true) := by
  decide

/-- **Example 2: 5-form non-AP complexity-2 system**
`Ψ(n₁, n₂) = (n₁, n₂, n₁ + n₂, n₁ + 2n₂, 2n₁ + n₂)` (`d = 2, t = 5`, `S = (1, 1, 2, 3, 3)`).
Carry box `Fin 1 × Fin 1 × Fin 2 × Fin 3 × Fin 3` encoded bijectively as `Fin 18` via
`idx = 9 * k₃ + 3 * k₄ + k₅` (since `k₁ = k₂ = 0` always). -/
def step5Form (u : Fin 18) (a : Fin 4) : Fin 18 :=
  let k3 := u.val / 9
  let k4 := (u.val % 9) / 3
  let k5 := u.val % 3
  let a1 := a.val / 2
  let a2 := a.val % 2
  let k3' := (k3 + a1 + a2) / 2
  let k4' := (k4 + a1 + 2 * a2) / 2
  let k5' := (k5 + 2 * a1 + a2) / 2
  have hk3 : k3 < 2 := by dsimp [k3]; omega
  have hk4 : k4 < 3 := by dsimp [k4]; omega
  have hk5 : k5 < 3 := by dsimp [k5]; omega
  have ha1 : a1 < 2 := by dsimp [a1]; omega
  have ha2 : a2 < 2 := by dsimp [a2]; omega
  have hk3' : k3' < 2 := by dsimp [k3']; omega
  have hk4' : k4' < 3 := by dsimp [k4']; omega
  have hk5' : k5' < 3 := by dsimp [k5']; omega
  ⟨9 * k3' + 3 * k4' + k5', by omega⟩

/-- The reachable class `K_{5Form} ⊆ Fin 18` (states reachable from `0`). -/
def K5Form : Fin 18 → Bool := reachUpTo step5Form 6

/-- **5-Form Complexity-2 Theorem** (proved by `decide`, zero `native_decide`):
`|K_{5Form}| = 8` (matching Remark `rem:w27_numerics`), `K_{5Form}` is closed under all 4 transitions,
and every pair `(u, v) ∈ K_{5Form} × K_{5Form}` is connected in **4 steps** (`P^4(u, v) ≥ 1/256 > 0`,
giving an explicit Doeblin spectral gap). -/
theorem w27_5Form_finite_markov_check :
    ((List.finRange 18).filter K5Form).length = 8 ∧
    (∀ u : Fin 18, K5Form u = true → ∀ a : Fin 4, K5Form (step5Form u a) = true) ∧
    (∀ u v : Fin 18, K5Form u = true → K5Form v = true → reachMask step5Form 4 u v = true) := by
  decide

end FiniteExamples

#print axioms lem_w27_system_markov_part1
#print axioms eq_w27_involution
#print axioms lem_w27_eigenvalue_real_even
#print axioms two_adic_coset_surj
#print axioms centered_digit_moments
#print axioms lem_w27_quartic_power_bound
#print axioms w27_4AP_finite_markov_check
#print axioms w27_5Form_finite_markov_check

end DigitSums.W27CarryChain
