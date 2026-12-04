import Mathlib
import DigitSums.D8RowMidband
import DigitSums.D8Analytic5

/-!
# D8 Row 4, continuation (work package D8-MB2): Stage 1 combinatorics of Theorem `pvmb-thm:midband`

Paper: `notes/round4-2026-11-25/papers-staging/D8-central-without-note/central_without_the_note.tex`
(md5 `98ff95ca…`), Subsection `pv-sec-midband`, proof of Theorem `pvmb-thm:midband`, Stage 1:
"Since `[L/2, L - (ln L)^6)` has length `L/2 - (ln L)^6` and contains fewer than `C₀ (ln L)^4`
transitions of `n`, the pigeonhole principle yields a constant binary run `[a, b) ⊂ [L/2, L - (ln L)^6)`
of length `b - a ≥ (L/2 - (ln L)^6)/(C₀ (ln L)^4 + 1)`."

* `TT n p q`: transitions `j ∈ [p, q)` with `j + 1 < q`; `TT_eq_Tj` identifies it with
  `D8Coverage.Tj` on a real interval.
* `run_exists`: an integer interval `[p, q)` with at most `T` transitions contains a constant run
  `[a, b)` with `q - p ≤ (T + 1)(b - a)`.
* `stage1_run`: the pigeonhole step of Stage 1, as printed (with integer endpoints
  `⌈L/2⌉`, `⌈L - (ln L)^6⌉`).
* Named Props for the steps not formalized: `TaylorSplitStep1` (Step 1 of the proof of Theorem
  `thm:wgZ`, as used in Stage 1), `FloGoal` (display `pvmb-eq:Flo_goal`, the output of Stages 2–3),
  `ParityCancelExhaustiveTwo` (the `k = 2` computation; `k = 1` is proved in `D8RowMidband3`).
-/

set_option autoImplicit false

namespace DigitSums.D8RowMidband2

open Finset

/-- The transitions `j ∈ [p, q)` with `j + 1 < q` (i.e. `j, j+1 ∈ [p, q)`) of `n`. -/
def TT (n p q : ℕ) : ℕ :=
  ((Ico p q).filter (fun j => j + 1 < q ∧ bit n j ≠ bit n (j + 1))).card

/-- `n` is constant on the bits `[a, b)`. -/
def Const (n a b : ℕ) : Prop := ∀ j, a ≤ j → j < b → bit n j = bit n a

theorem const_of_noTrans {n a b : ℕ} (h : ∀ j, a ≤ j → j + 1 < b → bit n j = bit n (j + 1)) :
    Const n a b := by
  intro j hj hjb
  obtain ⟨k, rfl⟩ : ∃ k, j = a + k := ⟨j - a, by omega⟩
  clear hj
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih (by omega)]
    exact (h (a + k) (by omega) (by omega)).symm

theorem TT_zero_const {n p q : ℕ} (h : TT n p q = 0) : Const n p q := by
  apply const_of_noTrans
  intro j hj hjq
  by_contra hne
  unfold TT at h
  rw [card_eq_zero, filter_eq_empty_iff] at h
  exact h (mem_Ico.2 ⟨hj, by omega⟩) ⟨hjq, hne⟩

/-- **Pigeonhole for runs.** If `[p, q)` contains at most `T` transitions of `n`, it contains a
constant run `[a, b)` of `n` with `q - p ≤ (T + 1)(b - a)`. -/
theorem run_exists (n : ℕ) : ∀ (T p q : ℕ), p ≤ q → TT n p q ≤ T →
    ∃ a b : ℕ, p ≤ a ∧ a ≤ b ∧ b ≤ q ∧ Const n a b ∧
      ((q : ℝ) - p) ≤ ((T : ℝ) + 1) * ((b : ℝ) - a) := by
  intro T
  induction T with
  | zero =>
    intro p q hpq hT
    refine ⟨p, q, le_rfl, hpq, le_rfl, TT_zero_const (by omega), ?_⟩
    push_cast; linarith
  | succ T ih =>
    intro p q hpq hT
    by_cases h0 : TT n p q = 0
    · refine ⟨p, q, le_rfl, hpq, le_rfl, TT_zero_const h0, ?_⟩
      have : (0 : ℝ) ≤ (q : ℝ) - p := by
        have : (p : ℝ) ≤ q := by exact_mod_cast hpq
        linarith
      push_cast; nlinarith
    -- the first transition `j₀`
    set S := (Ico p q).filter (fun j => j + 1 < q ∧ bit n j ≠ bit n (j + 1)) with hS
    have hTS : S.card = TT n p q := rfl
    have hne : S.Nonempty := by
      rw [← card_pos]; omega
    set j₀ := S.min' hne
    have hj₀ : j₀ ∈ S := S.min'_mem hne
    simp only [hS, mem_filter, mem_Ico] at hj₀
    obtain ⟨⟨hpj, -⟩, hjq, -⟩ := hj₀
    have hmin : ∀ j ∈ S, j₀ ≤ j := fun j hj => S.min'_le j hj
    -- `[p, j₀ + 1)` is constant
    have hc1 : Const n p (j₀ + 1) := by
      apply const_of_noTrans
      intro j hj hj1
      by_contra hb
      have : j ∈ S := by
        simp only [hS, mem_filter, mem_Ico]; exact ⟨⟨hj, by omega⟩, by omega, hb⟩
      have := hmin j this
      omega
    -- `[j₀ + 1, q)` has at most `T` transitions
    have hT' : TT n (j₀ + 1) q ≤ T := by
      have hsub : (Ico (j₀ + 1) q).filter (fun j => j + 1 < q ∧ bit n j ≠ bit n (j + 1)) ⊆
          S.erase j₀ := by
        intro j hj
        simp only [mem_filter, mem_Ico] at hj
        simp only [hS, mem_erase, mem_filter, mem_Ico]
        exact ⟨by omega, ⟨by omega, by omega⟩, hj.2⟩
      have h1 := card_le_card hsub
      rw [card_erase_of_mem (S.min'_mem hne)] at h1
      have hT2 : TT n (j₀ + 1) q =
          ((Ico (j₀ + 1) q).filter (fun j => j + 1 < q ∧ bit n j ≠ bit n (j + 1))).card := rfl
      omega
    obtain ⟨a, b, ha, hab, hb, hc, hlen⟩ := ih (j₀ + 1) q (by omega) hT'
    have hpr : (p : ℝ) ≤ q := by exact_mod_cast hpq
    have hTr : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    by_cases hbig : ((q : ℝ) - p) ≤ ((T : ℝ) + 2) * (((j₀ + 1 : ℕ) : ℝ) - p)
    · refine ⟨p, j₀ + 1, le_rfl, by omega, by omega, hc1, ?_⟩
      push_cast at hbig ⊢; linarith
    · refine ⟨a, b, by omega, hab, hb, hc, ?_⟩
      push_cast at hbig hlen ⊢
      push Not at hbig
      -- `q - j₀ - 1 > (T+1)/(T+2) (q - p)`
      have hba : (0 : ℝ) ≤ (b : ℝ) - a := by
        have : (a : ℝ) ≤ b := by exact_mod_cast hab
        linarith
      nlinarith

/-- `TT` on `[⌈A⌉, ⌈B⌉)` is `D8Coverage.Tj` on the real interval `[A, B)`, for `0 ≤ B ≤ L`. -/
theorem TT_eq_Tj (n L : ℕ) {A B : ℝ} (hB : B ≤ L) :
    TT n ⌈A⌉₊ ⌈B⌉₊ = D8Coverage.Tj n L A B := by
  unfold TT D8Coverage.Tj
  congr 1
  ext j
  simp only [mem_filter, mem_Ico, mem_range]
  constructor
  · rintro ⟨⟨h1, -⟩, h2, h3⟩
    have h2' : ((j + 1 : ℕ) : ℝ) < B := Nat.lt_ceil.1 h2
    push_cast at h2'
    have : (j : ℝ) < L := by linarith
    exact ⟨by exact_mod_cast this, Nat.ceil_le.1 h1, h2', h3⟩
  · rintro ⟨-, h1, h2, h3⟩
    have h2' : j + 1 < ⌈B⌉₊ := Nat.lt_ceil.2 (by push_cast; exact h2)
    exact ⟨⟨Nat.ceil_le.2 h1, by omega⟩, h2', h3⟩

/-- **Stage 1 of the proof of Theorem `pvmb-thm:midband`, the pigeonhole step.** Paper: D8
Subsection 6.3, proof of Theorem `pvmb-thm:midband`, Stage 1, first display. If `n` has fewer than
`C₀ (ln L)^4` transitions in `[L/2, L - (ln L)^6)` (count `D8Coverage.Tj`), then there is a
constant run `[a, b)` of `n` with `⌈L/2⌉ ≤ a ≤ b ≤ ⌈L - (ln L)^6⌉` and
`⌈L - (ln L)^6⌉ - ⌈L/2⌉ ≤ (C₀ (ln L)^4 + 1)(b - a)`; i.e. `b - a ≥ (L/2 - (ln L)^6 - 1)/(C₀ (ln L)^4 + 1)`,
the printed bound up to the rounding of the endpoints. -/
theorem stage1_run {C₀ : ℝ} {n L : ℕ}
    (h : (D8Coverage.Tj n L ((L : ℝ) / 2) ((L : ℝ) - Real.log L ^ 6) : ℝ) < C₀ * Real.log L ^ 4)
    (hle : ⌈(L : ℝ) / 2⌉₊ ≤ ⌈(L : ℝ) - Real.log L ^ 6⌉₊) :
    ∃ a b : ℕ, ⌈(L : ℝ) / 2⌉₊ ≤ a ∧ a ≤ b ∧ b ≤ ⌈(L : ℝ) - Real.log L ^ 6⌉₊ ∧ Const n a b ∧
      ((⌈(L : ℝ) - Real.log L ^ 6⌉₊ : ℝ) - ⌈(L : ℝ) / 2⌉₊) ≤
        (C₀ * Real.log L ^ 4 + 1) * ((b : ℝ) - a) := by
  have hB : (L : ℝ) - Real.log L ^ 6 ≤ L := by
    have : 0 ≤ Real.log L ^ 6 := by positivity
    linarith
  have hT := TT_eq_Tj n L (A := (L : ℝ) / 2) hB
  obtain ⟨a, b, ha, hab, hb, hc, hlen⟩ :=
    run_exists n (D8Coverage.Tj n L ((L : ℝ) / 2) ((L : ℝ) - Real.log L ^ 6)) _ _ hle hT.le
  refine ⟨a, b, ha, hab, hb, hc, le_trans hlen ?_⟩
  have hba : (0 : ℝ) ≤ (b : ℝ) - a := by
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    linarith
  exact mul_le_mul_of_nonneg_right (by linarith) hba

/-! ## Named Props for the remaining steps -/

/-- `Y(u) = s(u) - s_L(n - u)` on `ℤ/2^L` (`u < 2^L`). -/
noncomputable def Yfun (n L u : ℕ) : ℝ := (s u : ℝ) - s ((n + 2 ^ L - u) % 2 ^ L)

/-- **Step 1 of the proof of Theorem `thm:wgZ`, as used in Stage 1 of Theorem `pvmb-thm:midband`.**
Paper (D8 Section 3, proof of Theorem `thm:wgZ`, Step 1): "On `ℤ/2^L`, `Y(u) = s(u) - s_L(n-u)`
has Wiener norm `≤ 2L²`. Let `D₀ + 1 = ⌈C ln L⌉`, `C = max(16π²eK², (2A+10)/ln 2)`,
`P = Σ_{k ≤ D₀} (2πiαY)^k/k!`, `E = e(αY) - P`. Then `‖P‖_A = exp(O((ln L)^2))` … and
`Σ_{m<n} |E(m)|² ≤ 2nL^{-2A-10}`." Stage 1 uses it with `A = 11` (`2nL^{-32}`), `α = β`,
`|β| < η = K √(ln L/L)`, `K = 5·10^5`. Stated with `D₀ := ⌈C ln L⌉₊ - 1`, an explicit constant
`C'` in `‖P‖_A ≤ exp(C' (ln L)^2)`, and the Wiener norm `D8Analytic5.W (2^L)`.
Continuation note: the moment bound `Σ_{x ≤ n} D(x)^{2k} ≤ (n+1)(2k-1)!! L^k` behind it follows
from `D8TheoremZ.Hs_repr` (the values of `D` are, with multiplicity, the sums of `k ∈ M`
independent signs, `Σ_{k∈M} 2^k = n+1`, `k ≤ L`). -/
def TaylorSplitStep1 (K : ℝ) : Prop :=
  ∃ C' : ℝ, ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, D8Coverage.InRange n L →
    ∀ β : ℝ, |β| < K * Real.sqrt (Real.log L / L) →
      let C := max (16 * Real.pi ^ 2 * Real.exp 1 * K ^ 2) ((2 * 11 + 10) / Real.log 2)
      let D₀ := ⌈C * Real.log L⌉₊ - 1
      let P : ℕ → ℂ := fun u => ∑ k ∈ range (D₀ + 1),
        (2 * Real.pi * Complex.I * (β * Yfun n L u)) ^ k / (k.factorial : ℂ)
      D8Analytic5.W (2 ^ L) P ≤ Real.exp (C' * Real.log L ^ 2) ∧
      ∑ x ∈ range n, ‖Complex.exp (2 * Real.pi * Complex.I * (β * Yfun n L x)) - P x‖ ^ 2 ≤
        2 * n * (L : ℝ) ^ (-(32 : ℝ))

/-- `F_lo(x) = (-1)^{s_{a'}(x) + s_{a'}((n - x) mod 2^{a'})}` for `x ≤ n`. -/
noncomputable def Flo (n a' x : ℕ) : ℂ := (-1 : ℂ) ^ (s (x % 2 ^ a') + s ((n - x) % 2 ^ a'))

/-- **Display `pvmb-eq:Flo_goal`** (the conclusion of Stages 2 and 3 of the proof of Theorem
`pvmb-thm:midband`): "uniformly for all `ϑ ∈ 𝕋`,
`|Σ_{1 ≤ x < n} Λ(x) F_lo(x) e(ϑx)| ≪ n exp(-2C₃ (ln L)^7)`", for `n ∈ [2^{L-1}, 2^L)` with
`T(n; [0.26L, L/2)) ≥ C₄ (ln L)^13` and every `a'` with `L/2 + 2ρ + 4 < a' ≤ L`,
`ρ = ⌊L/(ln L)^5⌋` (Stage 2 checks the hypotheses of Lemma `pvmb-lem:typeI` from these; the run
of Stage 1 enters only through `a'`). Stated with the exponent `4 (ln L)^7`: the paper's
`C₃ = 2 + o(1)` satisfies `C₃ ≥ 2`, so its bound implies this one, and Stage 1 needs only an
exponent above `C₃ (ln L)^7 + O((ln L)^2)`. -/
def FloGoal (C₄ : ℝ) : Prop :=
  ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, D8Coverage.InRange n L →
    C₄ * Real.log L ^ 13 ≤ (D8Coverage.Tj n L (0.26 * L) ((L : ℝ) / 2) : ℝ) →
    ∀ a' : ℕ, (L : ℝ) / 2 + 2 * ⌊(L : ℝ) / Real.log L ^ 5⌋₊ + 4 < a' → a' ≤ L →
    ∀ ϑ : ℝ, ‖∑ x ∈ Ico 1 n, (ArithmeticFunction.vonMangoldt x : ℂ) * Flo n a' x *
        Complex.exp (2 * Real.pi * Complex.I * (ϑ * x))‖ ≤
      C * n * Real.exp (-4 * Real.log L ^ 7)

/-- **The `k = 2` exhaustive computation of the remark after Lemma `pvmb-lem:parity_cancel`**
(D8 Subsection 6.3, "Extended borrow range": "no failure in … the `327,680,000` cases at
`k = 2`"). Named computational Prop. Independent check (Python, D8-MB, not Lean): all
`327,680,000` cases at `k = 2`, no failure (and all `819,200` at `k = 1`, which is Lean-proved in
`D8RowMidband3.parityCancelExhaustive_one`). At the `k = 1` kernel speed (about 0.25 s per block of
`400` cases) the `160,000` cases per block at `k = 2` would take tens of hours in all, so `k = 2`
needs a faster checker or the lemma's case analysis. -/
def ParityCancelExhaustiveTwo : Prop := D8RowMidband.ParityCancelExhaustive 2

end DigitSums.D8RowMidband2

#print axioms DigitSums.D8RowMidband2.run_exists
#print axioms DigitSums.D8RowMidband2.TT_eq_Tj
#print axioms DigitSums.D8RowMidband2.stage1_run
