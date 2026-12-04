import Mathlib
import DigitSums.D8Windows
import DigitSums.UstarTools

/-!
# D8 Section 5, second part (work package D8-W2): toward Theorems W5 and W14

Paper: `papers-staging/D8-central-without-note/central_without_the_note.tex`, Section 5,
Subsection `sec:wg15`.

* `lemma_wg15_V` (**Lemma `lem:wg15-V`, Lean-checked**): van der Corput along a progression, from
  the project's `UstarTools.vdc_note` (MR15 Lemma 3 with shift step `k`).
* `PCond`: the conditions (P1)–(P4) of Proposition `prop:wg15-W`.
* `w5_box_PCond` (**Lean-checked**): every type II box of the Vaughan arrangement in the proof of
  Theorem W5 (`λ = ⅓ log₂ x`, boxes `μ ≤ ν`, `μ + ν ∈ [L-Δ+1, L+1]`, `μ ≤ ⌈L/2⌉`,
  `μ ≥ ⌊(L-1)/3 - (A+4) log₂ L⌋`) satisfies (P1)–(P4) for `(μ_o, μ_i) = (μ, ν)` and the window of
  W5, for large `L`. This checks the sentence "every box satisfies (P1)–(P4) …; (P2) at `μ_min`
  follows from `σ ≤ σ_max(ρ)`".
* `w14_box_PCond` (**Lean-checked**): every type II box of the arrangement in the proof of
  Theorem W14 (`λ = λ_I`) satisfies (P1)–(P4) in the swapped orientation `(μ_o, μ_i) = (ν, μ)` on
  `W₂`, for large `L`. The larger variable is at most `max(2λ_I, L - λ_I) + 1` (it is `t ≤ 2^{2λ}`
  or `j ≤ x/t < x 2^{-λ}`); the two lower bounds on `σ₂` are exactly what (P1) needs in the two
  cases. `μ ≥ μ_min` is not needed here.
* `lemma_wg15_G` (**Lemma `lem:wg15-G`, Lean-checked**, without `ρ ≥ 24`): some offset `o < 8`
  gives `T_W(n) ≤ 8G + 24`. `G_ge_of_M0`, `decay_le`: from `T_W ≥ M₀(A)`,
  `G ≥ 2^27 (A+12) ln L` and `(1-2^{-24})^{G/4} ≤ L^{-2(A+12)}` (proof of W5).
* `PropW`, `LemmaWI`: the statements of Proposition `prop:wg15-W` and Lemma `lem:wg15-I`, as named
  `Prop`s (not proved).

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

set_option autoImplicit false

namespace DigitSums.D8Windows2

open Finset ComplexConjugate DigitSums.D8Coverage DigitSums.D8Windows

/-! ## Lemma `lem:wg15-V` -/

/-- **Lemma `lem:wg15-V`** (van der Corput along a progression). Paper: "If `z` is supported on an
interval of length `≤ N` and `dR ≤ N`, then
`|Σ_k z(k)|² ≤ (2N/R) Σ_{|r|<R} (1-|r|/R) Σ_k z(k+dr) conj z(k)`."
Here the support is `[a, a+N)`, `R ≥ 1`, and the right-hand side is written in its real form
`Σ|z|² + 2 Σ_{1≤r<R} (1-r/R) Re Σ_k z(k+dr) conj z(k)`, which is the real part of the paper's
symmetric sum (`UstarTools.fejerCorr_re_eq`; the paper's sum is real). -/
theorem lemma_wg15_V (z : ℤ → ℂ) (a : ℤ) (N d R : ℕ) (hR : 1 ≤ R) (hdR : d * R ≤ N)
    (hz : ∀ k, k ∉ Ico a (a + N) → z k = 0) :
    ‖∑ k ∈ Ico a (a + N), z k‖ ^ 2 ≤ 2 * (N : ℝ) / R *
      (∑ k ∈ Ico a (a + N), ‖z k‖ ^ 2 + 2 * ∑ r ∈ Ico 1 R, (1 - (r : ℝ) / R) *
        (∑ k ∈ Ico a (a + N), z (k + d * r) * conj (z k)).re) := by
  have h := UstarTools.vdc_note z a N d R hR hz
  have hb := UstarTools.vdc_bracket_nonneg z a N d R hR hz
  have hRR : (0 : ℝ) < R := by exact_mod_cast hR
  have hdR' : (d : ℝ) * R ≤ N := by exact_mod_cast hdR
  have hd : (0 : ℝ) ≤ d := by positivity
  have hfac : ((N : ℝ) + d * R - d) / R ≤ 2 * (N : ℝ) / R :=
    div_le_div_of_nonneg_right (by linarith) hRR.le
  exact h.trans (mul_le_mul_of_nonneg_right hfac hb)

/-! ## The conditions (P1)–(P4) of Proposition W -/

/-- **(P1)–(P4)** of Proposition `prop:wg15-W` (with `⌈log₂ m⌉ = Nat.clog 2 m`):
(P1) `μ_o ≤ σ`, `σ + 2ρ + 2 < L`; (P2) `σ ≤ 2μ_o - 9ρ - 7 - ⌈log₂(L+3)⌉`;
(P3) `2σ ≤ 2μ_o + μ_i - 11ρ - 9 - ⌈log₂(1+μ_o)⌉`;
(P4) `ρ ≥ 24`, `μ_o ≥ 3ρ + ⌈log₂(16(μ_i+3))⌉`, `σ + 4ρ + 6 ≤ μ_o + μ_i`. -/
def PCond (L μo μi σ ρ : ℕ) : Prop :=
  (μo ≤ σ ∧ σ + 2 * ρ + 2 < L) ∧
  ((σ : ℤ) ≤ 2 * μo - 9 * ρ - 7 - Nat.clog 2 (L + 3)) ∧
  (2 * (σ : ℤ) ≤ 2 * μo + μi - 11 * ρ - 9 - Nat.clog 2 (1 + μo)) ∧
  (24 ≤ ρ ∧ 3 * ρ + Nat.clog 2 (16 * (μi + 3)) ≤ μo ∧ σ + 4 * ρ + 6 ≤ μo + μi)

/-- `⌈log₂ m⌉ ≤ ℓ + 1` for `m ≤ 2L`. -/
theorem clog_le_ell_add_one {L m : ℕ} (hm : m ≤ 2 * L) : Nat.clog 2 m ≤ ell L + 1 := by
  apply Nat.clog_le_of_le_pow
  have := Nat.le_pow_clog (b := 2) (by norm_num) L
  unfold ell; rw [pow_succ]; omega

/-- `⌈log₂ m⌉ ≤ ℓ + 5` for `m ≤ 32 L`. -/
theorem clog_le_ell_add_five {L m : ℕ} (hm : m ≤ 32 * L) : Nat.clog 2 m ≤ ell L + 5 := by
  apply Nat.clog_le_of_le_pow
  have := Nat.le_pow_clog (b := 2) (by norm_num) L
  unfold ell; rw [pow_add]; norm_num; omega

/-- `log₂ L ≤ ℓ`. -/
theorem logb_le_ell {L : ℕ} (hL : 1 ≤ L) : Real.logb 2 L ≤ ell L := by
  have h1 : L ≤ 2 ^ ell L := Nat.le_pow_clog (by norm_num) L
  have h2 : (L : ℝ) ≤ (2 : ℝ) ^ ell L := by exact_mod_cast h1
  have h3 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by exact_mod_cast hL) h2
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h3

/-! ## The boxes of Theorem W5 -/

/-- **The type II boxes of Theorem W5 satisfy (P1)–(P4).** Paper: proof of Theorem
`thm:wg15-W5`: "with `μ_min = ⌊(L-1)/3 - (A+4) log₂ L⌋` every box satisfies (P1)–(P4) for
`(μ_o, μ_i) = (μ, ν)`; (P2) at `μ_min` follows from `σ ≤ σ_max(ρ)`, with margin `ℓ + 1`."
Hypotheses: the window of W5 (`ρ_A ≤ ρ ≤ L/1000`, `⌈L/2⌉ + 1 ≤ σ ≤ σ_max(ρ)`), the box
(`μ ≤ ν`, `L - Δ + 1 ≤ μ + ν ≤ L + 1`, `μ ≤ ⌈L/2⌉`, `μ ≥ μ_min`, here as
`(L-1)/3 - (A+4) log₂ L - 1 ≤ μ`, which the floor implies) and `L` large (`Big A L`). -/
theorem w5_box_PCond {A L σ ρ μ ν : ℕ} (hB : Big A L) (hρA : rhoA A L ≤ ρ)
    (hρL : (ρ : ℝ) ≤ L / 1000) (hσ1 : cL2 L + 1 ≤ σ) (hσ2 : (σ : ℤ) ≤ sigmaMax A L ρ)
    (hμν : μ ≤ ν) (hs1 : L + 1 ≤ μ + ν + Delta A L) (hs2 : μ + ν ≤ L + 1) (hμ1 : μ ≤ cL2 L)
    (hμ2 : ((L : ℝ) - 1) / 3 - (A + 4) * Real.logb 2 L - 1 ≤ μ) :
    PCond L μ ν σ ρ := by
  have hlin := hB.lin
  have hℓ := hB.1
  have hL2 : 2 ≤ L := by nlinarith
  have hlog := logb_le_ell (L := L) (by omega)
  have hc1 : Nat.clog 2 (L + 3) ≤ ell L + 1 := clog_le_ell_add_one (by omega)
  have hc2 : Nat.clog 2 (1 + μ) ≤ ell L + 1 := clog_le_ell_add_one (by omega)
  have hc3 : Nat.clog 2 (16 * (ν + 3)) ≤ ell L + 5 := clog_le_ell_add_five (by omega)
  have hru : rhoA A L = 8 * (A * ell L) + 96 * ell L := by unfold rhoA; ring
  have hD : Delta A L = A * ell L + 8 * ell L := by unfold Delta; ring
  have hcL2 : 2 * cL2 L ≤ L + 1 := by
    unfold cL2
    have : ⌈(L : ℝ) / 2⌉₊ < (L : ℝ) / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have : (2 * ⌈(L : ℝ) / 2⌉₊ : ℝ) < L + 2 := by linarith
    have : 2 * ⌈(L : ℝ) / 2⌉₊ < L + 2 := by exact_mod_cast this
    omega
  -- `3μ ≥ L - 4 - 3(A+4)ℓ` from the real hypothesis
  have hμ3 : L ≤ 3 * μ + 3 * (A * ell L) + 12 * ell L + 4 := by
    have h1 : ((L : ℝ) - 1) / 3 - (A + 4) * (ell L : ℝ) - 1 ≤ μ := by
      have : (A + 4 : ℝ) * Real.logb 2 L ≤ (A + 4) * (ell L) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      linarith
    have h2 : (L : ℝ) ≤ 3 * μ + 3 * ((A * ell L : ℕ) : ℝ) + 12 * ell L + 4 := by
      push_cast; nlinarith
    exact_mod_cast h2
  have hρL' : 1000 * ρ ≤ L := by
    have : (1000 * ρ : ℝ) ≤ L := by linarith
    exact_mod_cast this
  unfold sigmaMax at hσ2
  have hE : ((2 * L / 3 : ℕ) : ℤ) * 3 ≤ 2 * L := by
    have : 2 * L / 3 * 3 ≤ 2 * L := Nat.div_mul_le_self _ _
    exact_mod_cast this
  have hA2 : ((2 * (A : ℤ) + 10) * (ell L : ℤ)) = 2 * ((A * ell L : ℕ) : ℤ) + 10 * ell L := by
    push_cast; ring
  rw [hA2] at hσ2
  refine ⟨⟨by omega, by omega⟩, ?_, ?_, ⟨by omega, by omega, by omega⟩⟩
  · omega
  · omega

/-! ## The boxes of Theorem W14 -/

/-- **The type II boxes of Theorem W14 satisfy (P1)–(P4) in the swapped orientation.** Paper:
proof of Theorem `thm:wg15-W14`: "Type II in the swapped orientation `(μ_o, μ_i) = (ν, μ)` on
`W₂`: (P1) is the lower bound on `σ₂`, (P2) holds since `2ν ≥ L - Δ`, (P3) since
`2ν + μ ≥ ³⁄₂(L - Δ)`, (P4) since `μ + ν ≥ L - Δ`." Hypotheses: the constraints of W14 on
`σ₁, σ₂, ρ` (as in `W14Hyp`; the condition `σ₁ ≥ λ_I + 1` is not needed for the type II
boxes, only for type I), a box with `μ ≤ ν`, `L - Δ + 1 ≤ μ + ν ≤ L + 1`, and the larger
variable `ν ≤ max(2λ_I, L - λ_I) + 1`, `λ_I = L - 5 - σ₁ - 4ρ` (it is `t ≤ UV = 2^{2λ_I}` or
`j ≤ x/t < x 2^{-λ_I}`); `L` large (`Big A L`). -/
theorem w14_box_PCond {A L σ₁ σ₂ ρ μ ν : ℕ} (hB : Big A L) (hρA : rhoA A L ≤ ρ)
    (hρL : (ρ : ℝ) ≤ L / 1000)
    (h2a : (σ₁ : ℤ) + 4 * ρ + 8 ≤ σ₂)
    (h2b : 2 * (L : ℤ) - 2 * σ₁ - 8 * ρ + ((A : ℤ) + 6) * ell L - 9 ≤ σ₂)
    (h2c : (σ₂ : ℝ) ≤ 0.75 * (L : ℝ) - 0.75 * (Delta A L : ℝ) - 5.5 * ρ - 6 - (ell L : ℝ) / 2)
    (hμν : μ ≤ ν) (hs1 : L + 1 ≤ μ + ν + Delta A L) (hs2 : μ + ν ≤ L + 1)
    (hν : (ν : ℤ) ≤ max (2 * ((L : ℤ) - 5 - σ₁ - 4 * ρ)) ((L : ℤ) - ((L : ℤ) - 5 - σ₁ - 4 * ρ)) + 1) :
    PCond L ν μ σ₂ ρ := by
  have hlin := hB.lin
  have hℓ := hB.1
  have hL2 : 2 ≤ L := by nlinarith
  have hc1 : Nat.clog 2 (L + 3) ≤ ell L + 1 := clog_le_ell_add_one (by omega)
  have hc2 : Nat.clog 2 (1 + ν) ≤ ell L + 1 := clog_le_ell_add_one (by omega)
  have hc3 : Nat.clog 2 (16 * (μ + 3)) ≤ ell L + 5 := clog_le_ell_add_five (by omega)
  have hru : rhoA A L = 8 * (A * ell L) + 96 * ell L := by unfold rhoA; ring
  have hD : Delta A L = A * ell L + 8 * ell L := by unfold Delta; ring
  have hρL' : 1000 * ρ ≤ L := by
    have : (1000 * ρ : ℝ) ≤ L := by linarith
    exact_mod_cast this
  -- the real upper bound on σ₂, made integral: 4σ₂ ≤ 3L - 3Δ - 22ρ - 24 - 2ℓ
  have hσ2 : 4 * σ₂ + 3 * Delta A L + 22 * ρ + 24 + 2 * ell L ≤ 3 * L := by
    have : (4 * σ₂ + 3 * Delta A L + 22 * ρ + 24 + 2 * ell L : ℝ) ≤ 3 * L := by linarith
    exact_mod_cast this
  have hA6 : ((A : ℤ) + 6) * (ell L : ℤ) = ((A * ell L : ℕ) : ℤ) + 6 * ell L := by
    push_cast; ring
  rw [hA6] at h2b
  have hνmax : (ν : ℤ) + 2 ≤ σ₂ := by
    rcases le_total (2 * ((L : ℤ) - 5 - σ₁ - 4 * ρ)) ((L : ℤ) - ((L : ℤ) - 5 - σ₁ - 4 * ρ)) with h | h
    · rw [max_eq_right h] at hν; omega
    · rw [max_eq_left h] at hν; omega
  refine ⟨⟨by omega, by omega⟩, ?_, ?_, ⟨by omega, by omega, by omega⟩⟩
  · omega
  · omega

/-! ## Statements of Proposition W and Lemma I (not proved) -/

/-- An 8-bit window `[j, j+8)` is `n`-good if `n_j, …, n_{j+5}` are not all equal. -/
def NGood (n j : ℕ) : Prop := ∃ i < 5, bit n (j + i) ≠ bit n (j + i + 1)

open Classical in
/-- The number of `n`-good windows of the tiling `[σ+o+8i, σ+o+8i+8)`, `0 ≤ i < ⌊ρ/8⌋ - 1`, of
`[σ, σ+ρ)` (Lemma `lem:wg15-G`). -/
noncomputable def Gcount (n σ ρ o : ℕ) : ℕ :=
  ((range (ρ / 8 - 1)).filter (fun i => NGood n (σ + o + 8 * i))).card

/-- `τ(u)`, the number of divisors. -/
def tau (u : ℕ) : ℕ := u.divisors.card

/-- **Proposition `prop:wg15-W`** (window-sliding type II), as a statement: there is an absolute
`C` such that for `n ∈ [2^{L-1}, 2^L)`, `x = n - 1`, `α = ½ + δ`, `|δ| ≤ 0.04`,
`f = f_{n,L,α}`, integers `μ_o, μ_i, σ, ρ` with (P1)–(P4), `U = 2^{μ_o-1}`, `V = 2^{μ_i-1}`,
`|a_u| ≤ (ln x) τ(u)`, `|b_v| ≤ (ln x) τ(v)`, and every offset `o < 8` of the tiling,
`|Σ_{U<u≤2U} Σ_{V<v≤2V} a_u b_v f(uv) 1_{uv≤x}| ≤ C U V L^{7.25} ((1-2^{-24})^{G/4} + 2^{-ρ/8})`,
`G` the number of `n`-good windows of the tiling. (The paper says "the tiling of Lemma G"; the
proof works for any offset, which is the reading taken here.) Not proved. -/
def PropW : Prop :=
  ∃ C : ℝ, ∀ L n : ℕ, InRange n L → ∀ α : ℝ, |α - 1 / 2| ≤ 0.04 →
    ∀ μo μi σ ρ : ℕ, 1 ≤ μo → 1 ≤ μi → PCond L μo μi σ ρ →
    ∀ a b : ℕ → ℂ, (∀ u, ‖a u‖ ≤ Real.log ((n : ℝ) - 1) * tau u) →
      (∀ v, ‖b v‖ ≤ Real.log ((n : ℝ) - 1) * tau v) → ∀ o < 8,
      ‖∑ u ∈ Ioc (2 ^ (μo - 1)) (2 ^ μo), ∑ v ∈ Ioc (2 ^ (μi - 1)) (2 ^ μi),
          if u * v ≤ n - 1 then a u * b v * D8Interfaces.fNQ n L α (u * v) else 0‖ ≤
        C * (2 : ℝ) ^ (μo - 1) * (2 : ℝ) ^ (μi - 1) * (L : ℝ) ^ (7.25 : ℝ) *
          ((1 - (2 : ℝ)⁻¹ ^ 24) ^ ((Gcount n σ ρ o : ℝ) / 4) + (2 : ℝ) ^ (-(ρ : ℝ) / 8))

/-- **Lemma `lem:wg15-I`** (window type I), as a statement: for `m` odd,
`2^{μ'-1} < m ≤ 2^{μ'}`, `ρ ≥ 24`, `σ' ≥ μ'`, `N ≥ 2^{σ'+3ρ+3}`, `f' = f_{n',Q',α}` with
`Q' > σ' + 2ρ + 1`, `|α - ½| ≤ 0.04`, and every offset `o < 8`:
`|Σ_{j≤N} f'(mj)| ≤ N (8 E₁ + 14·2^{-ρ})^{1/2}` with `E₁ = (1-2^{-16})^{G'}`, `G'` the number
of `n'`-good windows of the tiling of `[σ', σ'+ρ)`. Not proved. -/
def LemmaWI : Prop :=
  ∀ m μ' ρ σ' N n' Q' : ℕ, Odd m → 2 ^ (μ' - 1) < m → m ≤ 2 ^ μ' → 24 ≤ ρ → μ' ≤ σ' →
    2 ^ (σ' + 3 * ρ + 3) ≤ N → σ' + 2 * ρ + 1 < Q' → ∀ α : ℝ, |α - 1 / 2| ≤ 0.04 → ∀ o < 8,
    ‖∑ j ∈ Icc 1 N, D8Interfaces.fNQ n' Q' α (m * j)‖ ≤
      N * Real.sqrt (8 * (1 - (2 : ℝ)⁻¹ ^ 16) ^ (Gcount n' σ' ρ o) + 14 * (2 : ℝ) ^ (-(ρ : ℝ)))

/-! ## Lemma `lem:wg15-G` (good windows) -/

/-- Each transition `p ∈ [σ+8, σ+ρ-16)` is captured (at relative position `0..4` of its tiling
window) for exactly five of the eight offsets. -/
theorem five_offsets (σ p : ℕ) (hp : σ + 8 ≤ p) :
    ∑ o ∈ range 8, (if (p - σ - o) % 8 < 5 then 1 else 0) = 5 := by
  have h : ∀ o ∈ range 8, (if (p - σ - o) % 8 < 5 then 1 else 0) =
      (if ((p - σ) % 8 + 8 - o) % 8 < 5 then 1 else 0) := by
    intro o ho
    rw [mem_range] at ho
    have : (p - σ - o) % 8 = ((p - σ) % 8 + 8 - o) % 8 := by omega
    rw [this]
  rw [sum_congr rfl h]
  have hr : (p - σ) % 8 < 8 := Nat.mod_lt _ (by norm_num)
  generalize (p - σ) % 8 = r at hr ⊢
  interval_cases r <;> decide

open Classical in
/-- **Lemma `lem:wg15-G`** (good windows). Paper: "For `W = [σ, σ+ρ)`, `ρ ≥ 24`, some offset
`o ∈ [0, 8)` makes the tiling `[σ+o+8i, σ+o+8i+8)`, `0 ≤ i < ⌊ρ/8⌋ - 1`, contain at least
`(T_W(n) - 24)/8` `n`-good windows inside `W`." Here: `T_W(n) ≤ 8 G + 24` for some `o < 8`
(the hypothesis `ρ ≥ 24` is not needed). -/
theorem lemma_wg15_G (n L σ ρ : ℕ) : ∃ o < 8, TW n L σ ρ ≤ 8 * Gcount n σ ρ o + 24 := by
  set S := TS n L (σ : ℝ) ((σ + ρ : ℕ) : ℝ)
  set T := S.filter (fun p => σ + 8 ≤ p ∧ p + 16 < σ + ρ)
  have hmem : ∀ p ∈ S, σ ≤ p ∧ p < σ + ρ ∧ bit n p ≠ bit n (p + 1) := by
    intro p hp
    simp only [S, TS, mem_filter] at hp
    refine ⟨by exact_mod_cast hp.2.1, by exact_mod_cast hp.2.2.1, hp.2.2.2.2⟩
  -- `T_W ≤ |T| + 24`
  have hTW : TW n L σ ρ ≤ T.card + 24 := by
    have h1 : TW n L σ ρ = S.card := by unfold TW; rw [Tp_eq_card]
    have h2 := card_filter_add_card_filter_not (s := S) (fun p => σ + 8 ≤ p ∧ p + 16 < σ + ρ)
    have hT : (S.filter (fun p => σ + 8 ≤ p ∧ p + 16 < σ + ρ)).card = T.card := by
      rfl
    have h3 : (S.filter (fun p => ¬ (σ + 8 ≤ p ∧ p + 16 < σ + ρ))).card ≤ 24 := by
      calc _ ≤ (Ico σ (σ + 8) ∪ Ico (σ + ρ - 16) (σ + ρ)).card := by
            apply card_le_card
            intro p hp
            simp only [mem_filter] at hp
            have := hmem p hp.1
            simp only [mem_union, mem_Ico]
            omega
        _ ≤ _ := card_union_le _ _
        _ ≤ 24 := by simp; omega
    omega
  -- double counting
  set cap : ℕ → Finset ℕ := fun o => T.filter (fun p => (p - σ - o) % 8 < 5)
  have hsum : ∑ o ∈ range 8, (cap o).card = 5 * T.card := by
    simp only [cap, card_filter]
    rw [sum_comm]
    rw [show 5 * T.card = ∑ p ∈ T, 5 by simp [mul_comm]]
    refine sum_congr rfl (fun p hp => ?_)
    simp only [T, mem_filter] at hp
    exact five_offsets σ p hp.2.1
  have hcap : ∀ o ∈ range 8, (cap o).card ≤ 5 * Gcount n σ ρ o := by
    intro o ho
    rw [mem_range] at ho
    have himg : (cap o).image (fun p => (p - σ - o) / 8) ⊆
        (range (ρ / 8 - 1)).filter (fun i => NGood n (σ + o + 8 * i)) := by
      intro i hi
      simp only [mem_image] at hi
      obtain ⟨p, hp, rfl⟩ := hi
      simp only [cap, T, mem_filter] at hp
      obtain ⟨⟨hpS, hp1, hp2⟩, hp3⟩ := hp
      have hb := (hmem p hpS).2.2
      simp only [mem_filter, mem_range]
      refine ⟨by omega, (p - σ - o) % 8, hp3, ?_⟩
      have : σ + o + 8 * ((p - σ - o) / 8) + (p - σ - o) % 8 = p := by omega
      rw [this]; exact hb
    have hfib : ∀ i ∈ (cap o).image (fun p => (p - σ - o) / 8),
        ((cap o).filter (fun p => (p - σ - o) / 8 = i)).card ≤ 5 := by
      intro i _
      calc _ ≤ ((range 5).image (fun r => σ + o + 8 * i + r)).card := by
            apply card_le_card
            intro p hp
            simp only [cap, T, mem_filter] at hp
            simp only [mem_image, mem_range]
            exact ⟨(p - σ - o) % 8, hp.1.2, by omega⟩
        _ ≤ (range 5).card := card_image_le
        _ = 5 := by simp
    calc (cap o).card ≤ 5 * ((cap o).image (fun p => (p - σ - o) / 8)).card :=
          card_le_mul_card_image _ 5 hfib
      _ ≤ 5 * Gcount n σ ρ o := by
          unfold Gcount; exact Nat.mul_le_mul_left _ (card_le_card himg)
  by_contra hcon
  push Not at hcon
  have hlt : ∑ o ∈ range 8, 5 * (8 * Gcount n σ ρ o) < ∑ o ∈ range 8, 5 * T.card := by
    apply sum_lt_sum_of_nonempty (by simp)
    intro o ho
    have := hcon o (mem_range.1 ho)
    omega
  have hle : ∑ o ∈ range 8, 5 * (8 * Gcount n σ ρ o) ≥ ∑ o ∈ range 8, 8 * (cap o).card := by
    apply sum_le_sum
    intro o ho
    have := hcap o ho
    omega
  have e1 : ∑ o ∈ range 8, 8 * (cap o).card = 40 * T.card := by rw [← mul_sum, hsum]; ring
  have e2 : ∑ o ∈ range 8, 5 * T.card = 40 * T.card := by simp; ring
  omega

/-- From the hypothesis of W5: a window with `T_W(n) ≥ M₀(A)` has, for some offset, at least
`2^27 (A+12) ln L` good windows (Paper, proof of Theorem W5: "With `G ≥ 2^27(A+12) ln L` …"). -/
theorem G_ge_of_M0 {A n L σ ρ : ℕ} (h : M0 A L ≤ TW n L σ ρ) :
    ∃ o < 8, (2 : ℝ) ^ 27 * ((A : ℝ) + 12) * Real.log L ≤ Gcount n σ ρ o := by
  obtain ⟨o, ho, hG⟩ := lemma_wg15_G n L σ ρ
  refine ⟨o, ho, ?_⟩
  have h1 : ⌈(2 : ℝ) ^ 30 * ((A : ℝ) + 12) * Real.log L⌉₊ ≤ 8 * Gcount n σ ρ o := by
    unfold M0 at h; omega
  have h2 : (2 : ℝ) ^ 30 * ((A : ℝ) + 12) * Real.log L ≤ 8 * (Gcount n σ ρ o : ℝ) := by
    have := Nat.le_ceil ((2 : ℝ) ^ 30 * ((A : ℝ) + 12) * Real.log L)
    have h1' : ((⌈(2 : ℝ) ^ 30 * ((A : ℝ) + 12) * Real.log L⌉₊ : ℕ) : ℝ) ≤
        ((8 * Gcount n σ ρ o : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h1'; linarith
  nlinarith

/-- `(1 - 2^{-24})^{G/4} ≤ L^{-2(A+12)}` when `G ≥ 2^27 (A+12) ln L`, `L ≥ 1`. -/
theorem decay_le {A L : ℕ} {G : ℝ} (hL : 1 ≤ L) (hG : (2 : ℝ) ^ 27 * ((A : ℝ) + 12) * Real.log L ≤ G) :
    (1 - (2 : ℝ)⁻¹ ^ 24) ^ (G / 4) ≤ (L : ℝ) ^ (-(2 * ((A : ℝ) + 12))) := by
  have hq0 : (0 : ℝ) < 1 - (2 : ℝ)⁻¹ ^ 24 := by norm_num
  have hq : 1 - (2 : ℝ)⁻¹ ^ 24 ≤ Real.exp (-(2 : ℝ)⁻¹ ^ 24) := by
    have := Real.add_one_le_exp (-(2 : ℝ)⁻¹ ^ 24); linarith
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL)
  have hG0 : 0 ≤ G := le_trans (by positivity) hG
  calc (1 - (2 : ℝ)⁻¹ ^ 24) ^ (G / 4) ≤ (Real.exp (-(2 : ℝ)⁻¹ ^ 24)) ^ (G / 4) :=
        Real.rpow_le_rpow hq0.le hq (by positivity)
    _ = Real.exp (-(2 : ℝ)⁻¹ ^ 24 * (G / 4)) := by rw [← Real.exp_mul]
    _ ≤ Real.exp (-(2 * ((A : ℝ) + 12)) * Real.log L) := by
        apply Real.exp_le_exp.2
        have : (2 : ℝ)⁻¹ ^ 24 * (2 ^ 27 * ((A : ℝ) + 12) * Real.log L) =
            8 * ((A : ℝ) + 12) * Real.log L := by norm_num; ring
        nlinarith
    _ = (L : ℝ) ^ (-(2 * ((A : ℝ) + 12))) := by
        rw [Real.rpow_def_of_pos hLpos]; ring_nf

end DigitSums.D8Windows2

#print axioms DigitSums.D8Windows2.lemma_wg15_V
#print axioms DigitSums.D8Windows2.w5_box_PCond
#print axioms DigitSums.D8Windows2.w14_box_PCond
#print axioms DigitSums.D8Windows2.lemma_wg15_G
#print axioms DigitSums.D8Windows2.G_ge_of_M0
#print axioms DigitSums.D8Windows2.decay_le
