import DigitSums.UstarTools

/-!
# Theorem U* (MU26), packages W21–W23: Lemma 8*, Lemma 9* and their use (Part P2)

Sources: the note's `sections/P2.tex` (Lemma `P2:lem8` = Lemma 8*, Lemma `P2:lem9` = Lemma 9*,
§`P2:use`, §`P2:interface`), and the written-out proof
`notes/round4-2026-11-25/lean-ledger/ustar/W0b-L9-P4b-full.tex` §3 (Lemma 9*, Steps 0–6,
`K₉ = 28 + 8 log 2`, the four arguments `k₁,…,k₄`). Only `q = 2`.

* `lemma8` — Lemma 8* (27*), with `K₈ = 2 + log 2`.
* `lemma9_gen` — Lemma 9* in the form (28gen); `lemma9_star` — (28*) with `K₉ = 28 + 8 log 2`;
  `K9_lt` — `K₉ < 33.546`, `K9_le_38` — `K₉ ≤ 38` (the value Part P4a uses).
* P2:use (W22–W23): `use_H_iff` ((H) ⟺ `2(μ₂-μ) ≤ μ₀`), `use_H_final` (it holds for the final
  choice of parameters), `four_args`, `notMemE9_iff`, `lemma9_four`, `sum_prod4_sub_le`
  (the telescoping (T) with the union bound), `use_U2` (`|S₂' - S₃| ≤ 8K₉Cμ₂2^{μ+ν-2ρ'}`),
  `use_U1` (`|S₁ - S₁'| ≤ 2K₈C2^{μ+ν-ρ}`), `interface_rho'`.

Inputs taken as hypotheses (named `Prop`s, see their docstrings):
* `VaalerCore` (Vaaler 1985, [MR15, Lemma 1], (V1)–(V2)); `VaalerStrong` adds the corollary
  clauses of W0b (`a_{-h} = conj a_h`, `|a_h| + |b_h| ≤ α + 1/(H+1)`,
  `Σ|a_h| ≤ 4 + (2/π) log⁺(αH)`); `VaalerStrong → VaalerCore`. Lemma 9* uses only `VaalerCore`.
* `L4Explicit` ([MR15, Lemma 4] = [MR10, Lemme 6] in the explicit form (W.1) of W0b /
  Lemma `P1:L4` of the note; package W4, not yet in Lean). Lemma `P1:L5` (W.2), (W.3) is
  *derived* here from it (`L5_one_sided`, `L5_two_sided`; the same argument is inlined in
  `sum_T9_le`).

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

namespace DigitSums.UstarLemma9

open Finset Real DigitSums DigitSums.UstarDefs DigitSums.UstarTools ComplexConjugate

/-! ## Inputs taken as hypotheses -/

/-- **Vaaler's polynomials**, (V1)–(V2) of W0b Lemma 2.5 = [MR15, Lemma 1] (Vaaler 1985,
Theorem 19 / (7.24) in the form [MR15, (16)–(17)]); the blueprint's `VaalerStrong` core.
For `0 ≤ α < 1` and an integer `H ≥ 1` there are `a, b : ℤ → ℂ` with `a₀ = α`,
`b₀ = 1/(H+1)`, `|a_h| ≤ min(α, 1/(π|h|))` for `h ≠ 0`, `|b_h| ≤ 1/(H+1)`, `a_h = b_h = 0` for
`|h| > H`; `A(x) = Σ_{|h|≤H} a_h e(hx)` and `B(x) = Σ_{|h|≤H} b_h e(hx)` are real-valued, and
`|χ_α(x) - A(x)| ≤ B(x)` for all real `x`, with `χ_α(x) = ⌊x⌋ - ⌊x-α⌋` ([MR15, (12)]). -/
def VaalerCore : Prop :=
  ∀ α : ℝ, 0 ≤ α → α < 1 → ∀ H : ℕ, 1 ≤ H → ∃ a b : ℤ → ℂ,
    a 0 = α ∧ b 0 = 1 / ((H : ℂ) + 1) ∧
    (∀ h : ℤ, h ≠ 0 → ‖a h‖ ≤ min α (1 / (π * |(h : ℝ)|))) ∧
    (∀ h : ℤ, ‖b h‖ ≤ 1 / ((H : ℝ) + 1)) ∧
    (∀ h : ℤ, (H : ℤ) < |h| → a h = 0 ∧ b h = 0) ∧
    (∀ x : ℝ, (∑ h ∈ Icc (-(H : ℤ)) H, a h * ee (h * x)).im = 0) ∧
    (∀ x : ℝ, (∑ h ∈ Icc (-(H : ℤ)) H, b h * ee (h * x)).im = 0) ∧
    (∀ x : ℝ, |chi α x - (∑ h ∈ Icc (-(H : ℤ)) H, a h * ee (h * x)).re| ≤
      (∑ h ∈ Icc (-(H : ℤ)) H, b h * ee (h * x)).re)

/-- **`VaalerStrong`** in the form W0b uses (W0b Lemma 2.5 with Corollary 2.6): `VaalerCore`
together with `a_{-h} = conj a_h`, `|a_h| + |b_h| ≤ α + 1/(H+1)` (which is `< 2α` when
`H = 1/α ≥ 2`, the only case used) and `Σ_{|h|≤H} |a_h| ≤ 4 + (2/π) log⁺(αH)`. The extra
clauses are consequences of (V1)–(V2) (W0b Corollary 2.6); they are used in Part P4b, not in
Lemma 9*. -/
def VaalerStrong : Prop :=
  ∀ α : ℝ, 0 ≤ α → α < 1 → ∀ H : ℕ, 1 ≤ H → ∃ a b : ℤ → ℂ,
    a 0 = α ∧ b 0 = 1 / ((H : ℂ) + 1) ∧
    (∀ h : ℤ, h ≠ 0 → ‖a h‖ ≤ min α (1 / (π * |(h : ℝ)|))) ∧
    (∀ h : ℤ, ‖b h‖ ≤ 1 / ((H : ℝ) + 1)) ∧
    (∀ h : ℤ, (H : ℤ) < |h| → a h = 0 ∧ b h = 0) ∧
    (∀ x : ℝ, (∑ h ∈ Icc (-(H : ℤ)) H, a h * ee (h * x)).im = 0) ∧
    (∀ x : ℝ, (∑ h ∈ Icc (-(H : ℤ)) H, b h * ee (h * x)).im = 0) ∧
    (∀ x : ℝ, |chi α x - (∑ h ∈ Icc (-(H : ℤ)) H, a h * ee (h * x)).re| ≤
      (∑ h ∈ Icc (-(H : ℤ)) H, b h * ee (h * x)).re) ∧
    (∀ h : ℤ, a (-h) = conj (a h)) ∧
    (∀ h : ℤ, ‖a h‖ + ‖b h‖ ≤ α + 1 / ((H : ℝ) + 1)) ∧
    (∑ h ∈ Icc (-(H : ℤ)) H, ‖a h‖ ≤ 4 + 2 / π * max 0 (Real.log (α * H)))

theorem VaalerStrong.core (h : VaalerStrong) : VaalerCore := by
  intro α h0 h1 H hH
  obtain ⟨a, b, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := h α h0 h1 H hH
  exact ⟨a, b, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **Lemma `P1:L4`** = [MR15, Lemma 4] = [MR10, Lemme 6], in the explicit form (W.1) of W0b
(Lemma 2.7), looser right-hand side: for `a ∈ ℤ`, `m ≥ 1`, `d = gcd(a, m)`, real `b`, `U > 0`
and a block `𝒩 = {n₀, …, n₀ + m - 1}` of `m` consecutive integers,
`Σ_{n ∈ 𝒩} min(U, |sin π(an+b)/m|⁻¹) ≤ dU + m(1 + log m)`
(with `|sin πξ|⁻¹ = ∞` for `ξ ∈ ℤ`, i.e. `minSin`). Package W4 (not yet in Lean). -/
def L4Explicit : Prop :=
  ∀ (a : ℤ) (m : ℕ), 1 ≤ m → ∀ (b U : ℝ), 0 < U → ∀ n₀ : ℤ,
    ∑ n ∈ Ico n₀ (n₀ + m), minSin U ((a * n + b) / m) ≤
      (Int.gcd a m : ℝ) * U + m * (1 + Real.log m)

/-! ## Lemma `P1:L5` from `L4Explicit` -/

/-- **Lemma `P1:L5`**, one-sided (W.2), `b_a` depending on `a`: for integers `m, A ≥ 1`,
`U > 0`, `Σ_{1≤a≤A} Σ_{0≤n<m} min(U, |sin π(an+b_a)/m|⁻¹) ≤ A(τ(m)U + m(1 + log m))`.
Paper: MU26 Part P1, Lemma `P1:L5`; W0b Lemma 2.8. Hypothesis taken: `L4Explicit`. -/
theorem L5_one_sided (hL4 : L4Explicit) {m : ℕ} (hm : 1 ≤ m) (A : ℕ) {U : ℝ} (hU : 0 < U)
    (b : ℤ → ℝ) :
    ∑ a ∈ Icc 1 A, ∑ n ∈ Ico (0 : ℤ) (0 + m), minSin U ((a * n + b a) / m) ≤
      A * (tau m * U + m * (1 + Real.log m)) := by
  have h1 : ∀ a ∈ Icc 1 A, ∑ n ∈ Ico (0 : ℤ) (0 + m), minSin U ((a * n + b a) / m) ≤
      (Nat.gcd a m : ℝ) * U + m * (1 + Real.log m) := by
    intro a _
    have := hL4 a m hm (b a) U hU 0
    rw [Int.gcd_natCast_natCast] at this
    exact_mod_cast this
  have hg := E6_gcd_sum (A := (A : ℝ)) (by positivity) hm
  rw [Nat.floor_natCast] at hg
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, ← sum_mul, sum_const, Nat.card_Icc, nsmul_eq_mul,
    show A + 1 - 1 = A by omega]
  nlinarith

/-- **Lemma `P1:L5`**, two-sided (W.3): the sum over `1 ≤ |a| ≤ A` (written as `a` and `-a`,
`1 ≤ a ≤ A`) is at most `2A(τ(m)U + m(1 + log m))`. Hypothesis taken: `L4Explicit`. -/
theorem L5_two_sided (hL4 : L4Explicit) {m : ℕ} (hm : 1 ≤ m) (A : ℕ) {U : ℝ} (hU : 0 < U)
    (b : ℤ → ℝ) :
    ∑ a ∈ Icc 1 A, (∑ n ∈ Ico (0 : ℤ) (0 + m), minSin U (((a : ℤ) * n + b a) / m) +
      ∑ n ∈ Ico (0 : ℤ) (0 + m), minSin U (((-(a : ℤ) : ℤ) * n + b (-(a : ℤ))) / m)) ≤
      2 * A * (tau m * U + m * (1 + Real.log m)) := by
  have h1 := L5_one_sided hL4 hm A hU b
  have h2 : ∀ a ∈ Icc 1 A, ∑ n ∈ Ico (0 : ℤ) (0 + m),
      minSin U (((-(a : ℤ) : ℤ) * n + b (-(a : ℤ))) / m) ≤
      (Nat.gcd a m : ℝ) * U + m * (1 + Real.log m) := by
    intro a _
    have := hL4 (-(a : ℤ)) m hm (b (-(a : ℤ))) U hU 0
    rw [Int.gcd_comm, Int.gcd_neg, Int.gcd_comm, Int.gcd_natCast_natCast] at this
    exact this
  have hg := E6_gcd_sum (A := (A : ℝ)) (by positivity) hm
  rw [Nat.floor_natCast] at hg
  have h3 : ∑ a ∈ Icc 1 A, ∑ n ∈ Ico (0 : ℤ) (0 + m),
      minSin U (((-(a : ℤ) : ℤ) * n + b (-(a : ℤ))) / m) ≤
      A * (tau m * U + m * (1 + Real.log m)) := by
    refine (sum_le_sum h2).trans ?_
    rw [sum_add_distrib, ← sum_mul, sum_const, Nat.card_Icc, nsmul_eq_mul,
      show A + 1 - 1 = A by omega]
    nlinarith
  rw [sum_add_distrib]
  push_cast at h1 h3 ⊢
  linarith

/-! ## Lemma 8* -/

/-- **Lemma 8*** (27*). Paper: MU26 Part P2, Lemma `P2:lem8` (uniform form of [MR15, Lemma 8]),
`q = 2`. Let `C ≥ 1`, `f` with the carry property with constant `C`, `μ ≥ 1`, `2ρ < ν`,
`2^{μ-1} ≤ M < 2^μ`, `𝓜 ⊆ ℤ ∩ (M/2, M]` (here `⊆ dyad M`), `𝓝 ⊆ {0, …, 2^ν - 1}`. The set of
`(m, n)` for which some `0 ≤ k < 2^{μ+ρ}` has
`f(mn+k) conj f(mn) ≠ f_{μ+2ρ}(mn+k) conj f_{μ+2ρ}(mn)` has at most
`(1 + log 2 + 2^{-ρ}) C 2^{μ+ν-ρ}` elements. Fully covered (`f` need not be unimodular). -/
theorem lemma8 {C : ℝ} {f : ℕ → ℂ} (hC : CarryConst C f) {μ ν ρ : ℕ} (hρν : 2 * ρ < ν)
    {M : ℝ} (hM1 : 1 ≤ M) (hM2 : M < 2 ^ μ) (Ms Ns : Finset ℕ) (hMs : Ms ⊆ dyad M)
    (hNs : Ns ⊆ range (2 ^ ν)) :
    (((Ms ×ˢ Ns).filter (fun p => ∃ k < 2 ^ (μ + ρ),
        f (p.1 * p.2 + k) * conj (f (p.1 * p.2)) ≠
          fper f (μ + 2 * ρ) ((p.1 * p.2 + k : ℕ) : ℤ) *
            conj (fper f (μ + 2 * ρ) ((p.1 * p.2 : ℕ) : ℤ)))).card : ℝ) ≤
      (1 + Real.log 2 + ((2 : ℝ) ^ ρ)⁻¹) * C * 2 ^ (μ + ν - ρ) := by
  set κ := μ + ρ
  set B := carrySet f (ν - ρ) κ ρ
  have hpos : ∀ m ∈ Ms, 1 ≤ m := by
    intro m hm
    have := (mem_dyad (by linarith) m).1 (hMs hm)
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  have hlt : ∀ m ∈ Ms, m < 2 ^ μ := by
    intro m hm
    have := (mem_dyad (by linarith) m).1 (hMs hm)
    have : (m : ℝ) < 2 ^ μ := by linarith
    exact_mod_cast this
  have hsub : (Ms ×ˢ Ns).filter (fun p => ∃ k < 2 ^ (μ + ρ),
        f (p.1 * p.2 + k) * conj (f (p.1 * p.2)) ≠
          fper f (μ + 2 * ρ) ((p.1 * p.2 + k : ℕ) : ℤ) *
            conj (fper f (μ + 2 * ρ) ((p.1 * p.2 : ℕ) : ℤ))) ⊆
      (Ms ×ˢ Ns).filter (fun p => p.1 * p.2 / 2 ^ κ ∈ B) := by
    intro p hp
    rw [mem_filter, mem_product] at hp
    obtain ⟨⟨hm, hn⟩, k, hk, hne⟩ := hp
    refine mem_filter.2 ⟨mem_product.2 ⟨hm, hn⟩, ?_⟩
    have hm' := hlt _ hm
    have hn' : p.2 < 2 ^ ν := mem_range.1 (hNs hn)
    have hprod : p.1 * p.2 < 2 ^ κ * 2 ^ (ν - ρ) := by
      rw [← pow_add, show κ + (ν - ρ) = μ + ν by omega, pow_add]
      exact Nat.mul_lt_mul'' hm' hn'
    have hdec := Nat.div_add_mod (p.1 * p.2) (2 ^ κ)
    refine mem_filter.2 ⟨mem_range.2 ?_, p.1 * p.2 % 2 ^ κ, Nat.mod_lt _ (by positivity), k, hk, ?_⟩
    · exact Nat.div_lt_of_lt_mul hprod
    · rw [fper_natCast, fper_natCast] at hne
      have e1 : p.1 * p.2 / 2 ^ κ * 2 ^ κ + p.1 * p.2 % 2 ^ κ = p.1 * p.2 := by
        rw [mul_comm]; exact hdec
      rw [e1, show κ + ρ = μ + 2 * ρ by omega]
      exact hne
  have hL7 := L7_general κ B Ms Ns hpos
  have hcardB : (B.card : ℝ) ≤ C * 2 ^ (ν - 2 * ρ) := by
    have := hC (ν - ρ) κ ρ (by omega)
    rw [show ν - ρ - ρ = ν - 2 * ρ by omega] at this
    exact this
  have hcardM : (Ms.card : ℝ) ≤ 2 ^ μ := by
    have h1 : (Ms.card : ℝ) ≤ (dyad M).card := by exact_mod_cast card_le_card hMs
    have h2 := (Cnt1_card_dyad hM1).2.1
    linarith
  have hharm : ∑ m ∈ Ms, 1 / (m : ℝ) ≤ 1 + Real.log 2 := by
    refine le_trans ?_ (E1_harmonic_dyadic (show 0 < M by linarith))
    exact sum_le_sum_of_subset_of_nonneg hMs (fun _ _ _ => by positivity)
  have hB0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have hfac : (Ms.card : ℝ) + 2 ^ κ * ∑ m ∈ Ms, 1 / (m : ℝ) ≤
      2 ^ μ + 2 ^ κ * (1 + Real.log 2) := by
    have : (2 : ℝ) ^ κ * ∑ m ∈ Ms, 1 / (m : ℝ) ≤ 2 ^ κ * (1 + Real.log 2) :=
      mul_le_mul_of_nonneg_left hharm (by positivity)
    linarith
  have hfac0 : 0 ≤ (2 : ℝ) ^ μ + 2 ^ κ * (1 + Real.log 2) := by
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); positivity
  calc _ ≤ (((Ms ×ˢ Ns).filter (fun p => p.1 * p.2 / 2 ^ κ ∈ B)).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ _ := hL7
    _ ≤ (2 ^ μ + 2 ^ κ * (1 + Real.log 2)) * (C * 2 ^ (ν - 2 * ρ)) :=
        mul_le_mul hfac hcardB hB0 hfac0
    _ = (1 + Real.log 2 + ((2 : ℝ) ^ ρ)⁻¹) * C * 2 ^ (μ + ν - ρ) := by
        have e1 : (2 : ℝ) ^ (μ + ν - ρ) = 2 ^ μ * 2 ^ (ν - 2 * ρ) * 2 ^ ρ := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have e2 : (2 : ℝ) ^ κ = 2 ^ μ * 2 ^ ρ := pow_add _ _ _
        rw [e1, e2]
        have : (2 : ℝ) ^ ρ ≠ 0 := by positivity
        field_simp
        ring

/-- **Lemma 8*** with `K₈ = 2 + log 2 < 2.694`. -/
theorem lemma8_K8 {C : ℝ} {f : ℕ → ℂ} (hC : CarryConst C f) (hC1 : 1 ≤ C) {μ ν ρ : ℕ}
    (hρν : 2 * ρ < ν) {M : ℝ} (hM1 : 1 ≤ M) (hM2 : M < 2 ^ μ) (Ms Ns : Finset ℕ)
    (hMs : Ms ⊆ dyad M) (hNs : Ns ⊆ range (2 ^ ν)) :
    (((Ms ×ˢ Ns).filter (fun p => ∃ k < 2 ^ (μ + ρ),
        f (p.1 * p.2 + k) * conj (f (p.1 * p.2)) ≠
          fper f (μ + 2 * ρ) ((p.1 * p.2 + k : ℕ) : ℤ) *
            conj (fper f (μ + 2 * ρ) ((p.1 * p.2 : ℕ) : ℤ)))).card : ℝ) ≤
      (2 + Real.log 2) * C * 2 ^ (μ + ν - ρ) := by
  refine (lemma8 hC hρν hM1 hM2 Ms Ns hMs hNs).trans ?_
  have : ((2 : ℝ) ^ ρ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hP : (0 : ℝ) ≤ C * 2 ^ (μ + ν - ρ) := by positivity
  nlinarith

theorem K8_lt : 2 + Real.log 2 < 2.694 := by
  have := Real.log_two_lt_d9; linarith

/-! ## Lemma 9*: definitions -/

/-- `k(m,n) = mn + am + bn + c`. -/
def kfun (a b c m n : ℤ) : ℤ := m * n + a * m + b * n + c

/-- The exceptional set `𝓔(a,b,c)` of Lemma 9*, (W.4): the `(m,n) ∈ 𝓜 × 𝓝` with, for
`k = k(m,n)`, `f_{μ₂}(k) conj f_{μ₂}(2^{μ₀} r_{μ₀,μ₂}(k)) ≠ f_{μ₁}(k) conj f_{μ₁}(2^{μ₀} r_{μ₀,μ₂}(k))`. -/
noncomputable def E9 (f : ℕ → ℂ) (μ₀ μ₁ μ₂ : ℕ) (a b c : ℤ) (Ms Ns : Finset ℤ) :
    Finset (ℤ × ℤ) :=
  (Ms ×ˢ Ns).filter (fun p =>
    fper f μ₂ (kfun a b c p.1 p.2) *
        conj (fper f μ₂ (2 ^ μ₀ * (rdig μ₀ μ₂ (kfun a b c p.1 p.2) : ℤ))) ≠
      fper f μ₁ (kfun a b c p.1 p.2) *
        conj (fper f μ₁ (2 ^ μ₀ * (rdig μ₀ μ₂ (kfun a b c p.1 p.2) : ℤ))))

/-- The set `𝓑` of Step 1, (W.5). -/
noncomputable def B9 (f : ℕ → ℂ) (μ₀ μ₁ μ₂ : ℕ) : Finset ℕ :=
  (range (2 ^ (μ₂ - μ₀))).filter (fun ℓ => ∃ k₁ < 2 ^ μ₀, ∃ k₂ < 2 ^ μ₀,
    fper f μ₂ ((ℓ * 2 ^ μ₀ + k₁ + k₂ : ℕ) : ℤ) * conj (fper f μ₂ ((ℓ * 2 ^ μ₀ + k₁ : ℕ) : ℤ)) ≠
      fper f μ₁ ((ℓ * 2 ^ μ₀ + k₁ + k₂ : ℕ) : ℤ) * conj (fper f μ₁ ((ℓ * 2 ^ μ₀ + k₁ : ℕ) : ℤ)))

/-- `T(h) = Σ_{m ∈ 𝓜} Σ_{n ∈ 𝓝} e(h k(m,n) / 2^{μ₂})` (Step 3). -/
noncomputable def T9 (μ₂ : ℕ) (a b c : ℤ) (Ms Ns : Finset ℤ) (h : ℤ) : ℂ :=
  ∑ p ∈ Ms ×ˢ Ns, ee ((h : ℝ) * (kfun a b c p.1 p.2 : ℝ) / 2 ^ μ₂)

/-! ### Step 1: `card 𝓑 ≤ C 2^{μ₂-μ₁} + 1` (W.6) -/

theorem card_B9 {C : ℝ} {f : ℕ → ℂ} (hC : CarryConst C f) {μ₀ μ₁ μ₂ : ℕ} (h01 : μ₀ ≤ μ₁)
    (h12 : μ₁ < μ₂) : ((B9 f μ₀ μ₁ μ₂).card : ℝ) ≤ C * 2 ^ (μ₂ - μ₁) + 1 := by
  have hsub : B9 f μ₀ μ₁ μ₂ ⊆
      insert (2 ^ (μ₂ - μ₀) - 1) (carrySet f (μ₂ - μ₀) μ₀ (μ₁ - μ₀)) := by
    intro ℓ hℓ
    rw [mem_insert]
    by_cases hlast : ℓ = 2 ^ (μ₂ - μ₀) - 1
    · exact Or.inl hlast
    right
    obtain ⟨hℓr, k₁, hk₁, k₂, hk₂, hne⟩ := mem_filter.1 hℓ
    have hℓr' := mem_range.1 hℓr
    have hP : 2 ^ μ₂ = 2 ^ (μ₂ - μ₀) * 2 ^ μ₀ := by rw [← pow_add]; congr 1; omega
    have hℓ2 : ℓ + 2 ≤ 2 ^ (μ₂ - μ₀) := by omega
    have hlt : ℓ * 2 ^ μ₀ + k₁ + k₂ < 2 ^ μ₂ := by
      have : (ℓ + 2) * 2 ^ μ₀ ≤ 2 ^ (μ₂ - μ₀) * 2 ^ μ₀ := Nat.mul_le_mul_right _ hℓ2
      rw [hP]; nlinarith
    have hlt' : ℓ * 2 ^ μ₀ + k₁ < 2 ^ μ₂ := by omega
    rw [fper_of_lt f hlt, fper_of_lt f hlt', fper_natCast, fper_natCast] at hne
    refine mem_filter.2 ⟨mem_range.2 hℓr', k₁, hk₁, k₂, hk₂, ?_⟩
    rw [show μ₀ + (μ₁ - μ₀) = μ₁ by omega]
    exact hne
  have h1 := card_le_card hsub
  have h2 := card_insert_le (2 ^ (μ₂ - μ₀) - 1) (carrySet f (μ₂ - μ₀) μ₀ (μ₁ - μ₀))
  have h3 := carry_card_le (κ := μ₀) hC (show μ₁ - μ₀ < μ₂ - μ₀ by omega)
  rw [show μ₂ - μ₀ - (μ₁ - μ₀) = μ₂ - μ₁ by omega] at h3
  have : ((B9 f μ₀ μ₁ μ₂).card : ℝ) ≤ (carrySet f (μ₂ - μ₀) μ₀ (μ₁ - μ₀)).card + 1 := by
    exact_mod_cast h1.trans h2
  linarith

/-! ### Step 2: `𝓔 ⊆ 𝓔'` -/

theorem E9_sub {f : ℕ → ℂ} {μ₀ μ₁ μ₂ : ℕ} (h01 : μ₀ ≤ μ₁) (h12 : μ₁ ≤ μ₂) (a b c : ℤ)
    (Ms Ns : Finset ℤ) :
    E9 f μ₀ μ₁ μ₂ a b c Ms Ns ⊆
      (Ms ×ˢ Ns).filter (fun p => rdig μ₀ μ₂ (kfun a b c p.1 p.2) ∈ B9 f μ₀ μ₁ μ₂) := by
  intro p hp
  obtain ⟨hpm, hne⟩ := mem_filter.1 hp
  refine mem_filter.2 ⟨hpm, ?_⟩
  obtain ⟨hlt, hdec⟩ := rdig_spec (le_trans h01 h12) (kfun a b c p.1 p.2)
  set k := kfun a b c p.1 p.2
  set ℓ := rdig μ₀ μ₂ k
  have h0 : (0 : ℤ) < 2 ^ μ₀ := by positivity
  set v := (k % 2 ^ μ₀).toNat
  have hv : ((v : ℕ) : ℤ) = k % 2 ^ μ₀ := Int.toNat_of_nonneg (Int.emod_nonneg _ h0.ne')
  have hvlt : v < 2 ^ μ₀ := by
    have h' := Int.emod_lt_of_pos k h0
    have : ((v : ℕ) : ℤ) < ((2 ^ μ₀ : ℕ) : ℤ) := by rw [hv]; push_cast; exact h'
    exact_mod_cast this
  refine mem_filter.2 ⟨mem_range.2 hlt, 0, by positivity, v, hvlt, ?_⟩
  have hk2 : k = ((ℓ * 2 ^ μ₀ + 0 + v : ℕ) : ℤ) + (k / 2 ^ μ₂) * 2 ^ μ₂ := by
    push_cast; rw [hv]; linarith [hdec]
  have hk1 : k = ((ℓ * 2 ^ μ₀ + 0 + v : ℕ) : ℤ) + ((k / 2 ^ μ₂) * 2 ^ (μ₂ - μ₁)) * 2 ^ μ₁ := by
    rw [mul_assoc, ← pow_add, show μ₂ - μ₁ + μ₁ = μ₂ by omega]; exact hk2
  have e2 : fper f μ₂ k = fper f μ₂ ((ℓ * 2 ^ μ₀ + 0 + v : ℕ) : ℤ) :=
    (congrArg (fper f μ₂) hk2).trans (fper_add_mul f μ₂ _ _)
  have e1 : fper f μ₁ k = fper f μ₁ ((ℓ * 2 ^ μ₀ + 0 + v : ℕ) : ℤ) :=
    (congrArg (fper f μ₁) hk1).trans (fper_add_mul f μ₁ _ _)
  have hr : (2 : ℤ) ^ μ₀ * (ℓ : ℤ) = ((ℓ * 2 ^ μ₀ + 0 : ℕ) : ℤ) := by push_cast; ring
  rw [hr, e1, e2] at hne
  exact hne

/-! ### Step 3: detection by Vaaler's polynomials (W.7) -/

/-- [MR15, (11)–(12)], the direction used: `χ_α(k/2^{μ₂} - r_{μ₀,μ₂}(k) α) = 1` for
`α = 2^{μ₀-μ₂}`. -/
theorem chi_rdig {μ₀ μ₂ : ℕ} (h : μ₀ ≤ μ₂) (k : ℤ) :
    chi ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹
      ((k : ℝ) / 2 ^ μ₂ - (rdig μ₀ μ₂ k : ℝ) * ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹) = 1 := by
  obtain ⟨-, hdec⟩ := rdig_spec h k
  set ℓ := rdig μ₀ μ₂ k
  set j := k / 2 ^ μ₂
  set v := k % 2 ^ μ₀
  have h0 : (0 : ℤ) < 2 ^ μ₀ := by positivity
  have hv0 : (0 : ℝ) ≤ v := by exact_mod_cast Int.emod_nonneg k h0.ne'
  have hv1 : (v : ℝ) < 2 ^ μ₀ := by exact_mod_cast Int.emod_lt_of_pos k h0
  have hP : (2 : ℝ) ^ μ₂ = 2 ^ μ₀ * 2 ^ (μ₂ - μ₀) := by rw [← pow_add]; congr 1; omega
  have hpos0 : (0 : ℝ) < 2 ^ μ₀ := by positivity
  have hpos1 : (0 : ℝ) < 2 ^ (μ₂ - μ₀) := by positivity
  have hkR : (k : ℝ) = j * 2 ^ μ₂ + ℓ * 2 ^ μ₀ + v := by exact_mod_cast hdec
  have hx : (k : ℝ) / 2 ^ μ₂ - (ℓ : ℝ) * ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹ = j + v / 2 ^ μ₂ := by
    rw [hkR, hP]; field_simp; ring
  have hα : ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹ = 2 ^ μ₀ / 2 ^ μ₂ := by
    rw [hP]; field_simp
  have hα1 : ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹ < 1 ∨ ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹ = 1 := by
    rcases (inv_le_one_of_one_le₀ (one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) :
      (1 : ℝ) ≤ 2 ^ (μ₂ - μ₀))).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr h
  rw [hx]
  unfold chi
  have hy0 : 0 ≤ (v : ℝ) / 2 ^ μ₂ := by positivity
  have hy1 : (v : ℝ) / 2 ^ μ₂ < 2 ^ μ₀ / 2 ^ μ₂ := div_lt_div_of_pos_right hv1 (by positivity)
  have hαle : 2 ^ μ₀ / 2 ^ μ₂ ≤ (1 : ℝ) := by
    rw [div_le_one (by positivity)]; exact pow_le_pow_right₀ (by norm_num) h
  have f1 : ⌊(j : ℝ) + v / 2 ^ μ₂⌋ = j := by
    rw [Int.floor_eq_iff]; constructor <;> linarith
  have f2 : ⌊(j : ℝ) + v / 2 ^ μ₂ - ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹⌋ = j - 1 := by
    rw [Int.floor_eq_iff, hα]; push_cast; constructor <;> linarith
  rw [f1, f2]; push_cast; ring

theorem detect (hV : VaalerCore) {μ₀ μ₂ : ℕ} (h02 : μ₀ < μ₂) (a b c : ℤ) (Ms Ns : Finset ℤ)
    (B : Finset ℕ) :
    (((Ms ×ˢ Ns).filter (fun p => rdig μ₀ μ₂ (kfun a b c p.1 p.2) ∈ B)).card : ℝ) ≤
      2 * ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹ * B.card *
        ∑ h ∈ Icc (-((2 ^ (μ₂ - μ₀) : ℕ) : ℤ)) ((2 ^ (μ₂ - μ₀) : ℕ) : ℤ),
          ‖T9 μ₂ a b c Ms Ns h‖ := by
  set H : ℕ := 2 ^ (μ₂ - μ₀) with hHdef
  set α : ℝ := ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹ with hαdef
  have hHR : (H : ℝ) = 2 ^ (μ₂ - μ₀) := by rw [hHdef]; push_cast; rfl
  have hH2 : 2 ≤ H := by
    rw [hHdef]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (μ₂ - μ₀) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hH2R : (2 : ℝ) ≤ H := by exact_mod_cast hH2
  have hα0 : 0 ≤ α := by positivity
  have hαH : α = (H : ℝ)⁻¹ := by rw [hHR]
  have hα1 : α < 1 := by rw [hαH]; exact inv_lt_one_of_one_lt₀ (by linarith)
  obtain ⟨A, Bc, hA0, -, hA, hB, -, -, -, hineq⟩ := hV α hα0 hα1 H (by omega)
  have hcoef : ∀ h : ℤ, ‖A h + Bc h‖ ≤ 2 * α := by
    intro h
    have ha : ‖A h‖ ≤ α := by
      by_cases h0 : h = 0
      · rw [h0, hA0, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα0]
      · exact (hA h h0).trans (min_le_left _ _)
    have hb : ‖Bc h‖ ≤ α := by
      refine (hB h).trans ?_
      rw [hαH, one_div]
      exact inv_anti₀ (by linarith) (by linarith)
    calc ‖A h + Bc h‖ ≤ ‖A h‖ + ‖Bc h‖ := norm_add_le _ _
      _ ≤ 2 * α := by linarith
  set I := Icc (-(H : ℤ)) (H : ℤ)
  set kk : ℤ × ℤ → ℤ := fun p => kfun a b c p.1 p.2
  set x : ℤ × ℤ → ℕ → ℝ := fun p ℓ => (kk p : ℝ) / 2 ^ μ₂ - (ℓ : ℝ) * α
  set Z : ℤ × ℤ → ℕ → ℂ := fun p ℓ => ∑ h ∈ I, (A h + Bc h) * ee (h * x p ℓ)
  -- each indicator is at most `χ_α ≤ A + B`
  have hstep : ∀ p, ∀ ℓ ∈ B, (if rdig μ₀ μ₂ (kk p) = ℓ then (1 : ℝ) else 0) ≤ (Z p ℓ).re := by
    intro p ℓ _
    have hchi : (if rdig μ₀ μ₂ (kk p) = ℓ then (1 : ℝ) else 0) ≤ chi α (x p ℓ) := by
      split_ifs with he
      · rw [← he]; exact (chi_rdig h02.le (kk p)).ge
      · exact chi_nonneg hα0 hα1 _
    have h1 := (abs_le.1 (hineq (x p ℓ))).2
    have hZ : (Z p ℓ).re = (∑ h ∈ I, A h * ee (h * x p ℓ)).re +
        (∑ h ∈ I, Bc h * ee (h * x p ℓ)).re := by
      simp only [Z, add_mul, sum_add_distrib, Complex.add_re]
    linarith
  have hcard : (((Ms ×ˢ Ns).filter (fun p => rdig μ₀ μ₂ (kk p) ∈ B)).card : ℝ) =
      ∑ p ∈ Ms ×ˢ Ns, ∑ ℓ ∈ B, (if rdig μ₀ μ₂ (kk p) = ℓ then (1 : ℝ) else 0) := by
    rw [card_filter]; push_cast
    refine sum_congr rfl (fun p _ => ?_)
    rw [sum_ite_eq]
  have hexch : ∑ p ∈ Ms ×ˢ Ns, ∑ ℓ ∈ B, Z p ℓ =
      ∑ h ∈ I, (A h + Bc h) * ((∑ ℓ ∈ B, ee (-((h : ℝ) * ℓ * α))) * T9 μ₂ a b c Ms Ns h) := by
    have e : ∀ p ℓ, Z p ℓ = ∑ h ∈ I, (A h + Bc h) *
        (ee (-((h : ℝ) * ℓ * α)) * ee ((h : ℝ) * (kk p : ℝ) / 2 ^ μ₂)) := by
      intro p ℓ
      refine sum_congr rfl (fun h _ => ?_)
      rw [← ee_add]; congr 2; simp only [x]; ring
    simp_rw [e]
    calc _ = ∑ p ∈ Ms ×ˢ Ns, ∑ h ∈ I, ∑ ℓ ∈ B, (A h + Bc h) *
          (ee (-((h : ℝ) * ℓ * α)) * ee ((h : ℝ) * (kk p : ℝ) / 2 ^ μ₂)) :=
          sum_congr rfl (fun p _ => sum_comm)
      _ = ∑ h ∈ I, ∑ p ∈ Ms ×ˢ Ns, ∑ ℓ ∈ B, (A h + Bc h) *
          (ee (-((h : ℝ) * ℓ * α)) * ee ((h : ℝ) * (kk p : ℝ) / 2 ^ μ₂)) := sum_comm
      _ = _ := by
          refine sum_congr rfl (fun h _ => ?_)
          rw [sum_comm, T9, sum_mul_sum, mul_sum]
          refine sum_congr rfl (fun ℓ _ => ?_)
          rw [mul_sum]
  calc (((Ms ×ˢ Ns).filter (fun p => rdig μ₀ μ₂ (kfun a b c p.1 p.2) ∈ B)).card : ℝ)
      = ∑ p ∈ Ms ×ˢ Ns, ∑ ℓ ∈ B, (if rdig μ₀ μ₂ (kk p) = ℓ then (1 : ℝ) else 0) := hcard
    _ ≤ ∑ p ∈ Ms ×ˢ Ns, ∑ ℓ ∈ B, (Z p ℓ).re :=
        sum_le_sum (fun p _ => sum_le_sum (fun ℓ hℓ => hstep p ℓ hℓ))
    _ = (∑ p ∈ Ms ×ˢ Ns, ∑ ℓ ∈ B, Z p ℓ).re := by
        rw [Complex.re_sum]; simp only [Complex.re_sum]
    _ ≤ ‖∑ p ∈ Ms ×ˢ Ns, ∑ ℓ ∈ B, Z p ℓ‖ := Complex.re_le_norm _
    _ = ‖∑ h ∈ I, (A h + Bc h) * ((∑ ℓ ∈ B, ee (-((h : ℝ) * ℓ * α))) *
          T9 μ₂ a b c Ms Ns h)‖ := by rw [hexch]
    _ ≤ ∑ h ∈ I, ‖(A h + Bc h) * ((∑ ℓ ∈ B, ee (-((h : ℝ) * ℓ * α))) *
          T9 μ₂ a b c Ms Ns h)‖ := norm_sum_le _ _
    _ ≤ ∑ h ∈ I, 2 * α * (B.card * ‖T9 μ₂ a b c Ms Ns h‖) := by
        refine sum_le_sum (fun h _ => ?_)
        rw [norm_mul, norm_mul]
        have hS : ‖∑ ℓ ∈ B, ee (-((h : ℝ) * ℓ * α))‖ ≤ B.card := by
          refine (norm_sum_le _ _).trans ?_
          simp [norm_ee]
        exact mul_le_mul (hcoef h) (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
          (by positivity) (by positivity)
    _ = 2 * α * B.card * ∑ h ∈ I, ‖T9 μ₂ a b c Ms Ns h‖ := by
        rw [mul_sum]; refine sum_congr rfl (fun h _ => ?_); ring

/-! ### Steps 4–5: the `h`-sum -/

theorem minSin_mono {U U' : ℝ} (h : U ≤ U') (ξ : ℝ) : minSin U ξ ≤ minSin U' ξ := by
  unfold minSin; split_ifs
  · exact h
  · exact min_le_min_right _ h

theorem minSin_add_int (U ξ : ℝ) (k : ℤ) : minSin U (ξ + k) = minSin U ξ := by
  have habs : |Real.sin (π * (ξ + k))| = |Real.sin (π * ξ)| := by
    rw [show π * (ξ + k) = π * ξ + k * π by ring, Real.sin_add_int_mul_pi, abs_mul,
      abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have h0 : Real.sin (π * (ξ + k)) = 0 ↔ Real.sin (π * ξ) = 0 := by
    rw [← abs_eq_zero, habs, abs_eq_zero]
  unfold minSin
  simp only [h0, habs]

/-- Step 5, first display: (G) over the interval `𝓜`. -/
theorem T9_le {μ μ₂ : ℕ} (a b c m₀ n₀ : ℤ) (Mc Nc : ℕ) (hMc : Mc ≤ 2 ^ μ) (h : ℤ) :
    ‖T9 μ₂ a b c (Ico m₀ (m₀ + Mc)) (Ico n₀ (n₀ + Nc)) h‖ ≤
      ∑ n ∈ Ico n₀ (n₀ + Nc), minSin (2 ^ μ) (((h : ℝ) * n + h * a) / 2 ^ μ₂) := by
  unfold T9
  rw [sum_product_right]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun n _ => ?_))
  have e : ∑ m ∈ Ico m₀ (m₀ + Mc), ee ((h : ℝ) * (kfun a b c m n : ℝ) / 2 ^ μ₂) =
      ee ((h : ℝ) * ((b * n + c : ℤ) : ℝ) / 2 ^ μ₂) *
        ∑ m ∈ Ico m₀ (m₀ + Mc), ee (m * (((h : ℝ) * n + h * a) / 2 ^ μ₂)) := by
    rw [mul_sum]; refine sum_congr rfl (fun m _ => ?_)
    rw [← ee_add]; congr 1; unfold kfun; push_cast; ring
  simp only at e ⊢
  rw [e, norm_mul, norm_ee, one_mul]
  exact (geom_sum_le m₀ Mc _).trans (minSin_mono (by exact_mod_cast hMc) _)

/-- Step 5, periods in `n` and Lemma `P1:L4`: with `J = 2^{ν-μ₂}` (truncated subtraction, so
`J = max(1, 2^{ν-μ₂})`). -/
theorem sumN_le (hL4 : L4Explicit) (μ ν μ₂ : ℕ) (a n₀ : ℤ) (Nc : ℕ) (hNc : Nc ≤ 2 ^ ν) (h : ℤ) :
    ∑ n ∈ Ico n₀ (n₀ + Nc), minSin (2 ^ μ) (((h : ℝ) * n + h * a) / 2 ^ μ₂) ≤
      ((2 ^ (ν - μ₂) : ℕ) : ℝ) *
        ((Int.gcd h ((2 ^ μ₂ : ℕ) : ℤ) : ℝ) * 2 ^ μ + 2 ^ μ₂ * (1 + μ₂ * Real.log 2)) := by
  set F : ℤ → ℝ := fun n => minSin (2 ^ μ) (((h : ℝ) * n + h * a) / 2 ^ μ₂) with hF
  have hper : ∀ n, F (n + ((2 ^ μ₂ : ℕ) : ℤ)) = F n := by
    intro n; simp only [hF]
    rw [show ((h : ℝ) * ((n + ((2 ^ μ₂ : ℕ) : ℤ) : ℤ) : ℝ) + h * a) / 2 ^ μ₂ =
        ((h : ℝ) * n + h * a) / 2 ^ μ₂ + ((h : ℤ) : ℝ) by
      push_cast; field_simp; ring]
    exact minSin_add_int _ _ _
  have hF0 : ∀ n, 0 ≤ F n := fun n => minSin_nonneg (by positivity) _
  obtain ⟨h1, -⟩ := E4_periodic_sum (m := 2 ^ μ₂) Nat.one_le_two_pow hF0 hper n₀ Nc
  have hceil : (⌈(Nc : ℝ) / ((2 ^ μ₂ : ℕ) : ℝ)⌉₊ : ℝ) ≤ ((2 ^ (ν - μ₂) : ℕ) : ℝ) := by
    have : ⌈(Nc : ℝ) / ((2 ^ μ₂ : ℕ) : ℝ)⌉₊ ≤ 2 ^ (ν - μ₂) := by
      rw [Nat.ceil_le, div_le_iff₀ (by positivity)]
      have : Nc ≤ 2 ^ (ν - μ₂) * 2 ^ μ₂ :=
        hNc.trans (by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
      exact_mod_cast this
    exact_mod_cast this
  have hL := hL4 h (2 ^ μ₂) Nat.one_le_two_pow ((h : ℝ) * a) (2 ^ μ) (by positivity) 0
  have hblock := sum_Ico_block_int hper 0
  have hL' : ∑ n ∈ range (2 ^ μ₂), F n ≤
      (Int.gcd h ((2 ^ μ₂ : ℕ) : ℤ) : ℝ) * 2 ^ μ + 2 ^ μ₂ * (1 + μ₂ * Real.log 2) := by
    rw [← hblock]
    refine le_trans (le_of_eq ?_) (hL.trans (le_of_eq ?_))
    · refine sum_congr rfl (fun n _ => ?_); simp only [hF]; push_cast; rfl
    · have e : ((2 ^ μ₂ : ℕ) : ℝ) = (2 : ℝ) ^ μ₂ := by push_cast; rfl
      rw [e, Real.log_pow]
  have hS0 : 0 ≤ ∑ n ∈ range (2 ^ μ₂), F n := sum_nonneg (fun n _ => hF0 n)
  calc _ = ∑ n ∈ Ico n₀ (n₀ + Nc), F n := rfl
    _ ≤ _ := h1
    _ ≤ _ := mul_le_mul hceil hL' hS0 (by positivity)

theorem sum_Icc_symm {M : Type*} [AddCommMonoid M] (g : ℤ → M) (H : ℕ) :
    ∑ h ∈ Icc (-(H : ℤ)) H, g h = g 0 + ∑ h ∈ Icc 1 H, (g h + g (-(h : ℤ))) := by
  induction H with
  | zero => simp
  | succ H ih =>
    have e : Icc (-((H + 1 : ℕ) : ℤ)) ((H + 1 : ℕ) : ℤ) =
        insert ((H + 1 : ℕ) : ℤ) (insert (-((H + 1 : ℕ) : ℤ)) (Icc (-(H : ℤ)) H)) := by
      ext x; simp only [mem_Icc, mem_insert]; push_cast; omega
    rw [e, sum_insert (by simp only [mem_Icc, mem_insert]; push_cast; omega),
      sum_insert (by simp only [mem_Icc]; push_cast; omega), ih, sum_Icc_succ_top (by omega)]
    push_cast
    abel

/-- Steps 4 and 5: `Σ_{|h| ≤ H} |T(h)| ≤ 2^{μ+ν} + 2JH((μ₂+1)2^μ + 2^{μ₂}(1 + μ₂ log 2))`,
`J = max(1, 2^{ν-μ₂})`. -/
theorem sum_T9_le (hL4 : L4Explicit) {μ ν μ₂ : ℕ} (a b c m₀ n₀ : ℤ) (Mc Nc : ℕ)
    (hMc : Mc ≤ 2 ^ μ) (hNc : Nc ≤ 2 ^ ν) (H : ℕ) :
    ∑ h ∈ Icc (-(H : ℤ)) H, ‖T9 μ₂ a b c (Ico m₀ (m₀ + Mc)) (Ico n₀ (n₀ + Nc)) h‖ ≤
      2 ^ (μ + ν) + 2 * ((2 ^ (ν - μ₂) : ℕ) : ℝ) * H *
        ((μ₂ + 1) * 2 ^ μ + 2 ^ μ₂ * (1 + μ₂ * Real.log 2)) := by
  set T := T9 μ₂ a b c (Ico m₀ (m₀ + Mc)) (Ico n₀ (n₀ + Nc))
  set J : ℝ := ((2 ^ (ν - μ₂) : ℕ) : ℝ)
  set R : ℝ := 2 ^ μ₂ * (1 + μ₂ * Real.log 2)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hJ0 : 0 ≤ J := by positivity
  rw [sum_Icc_symm (fun h => ‖T h‖)]
  have hT0 : ‖T 0‖ ≤ 2 ^ (μ + ν) := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_ee, sum_const, card_product, Int.card_Ico, nsmul_eq_mul, mul_one]
    have e1 : (m₀ + Mc - m₀).toNat = Mc := by omega
    have e2 : (n₀ + Nc - n₀).toNat = Nc := by omega
    rw [e1, e2, pow_add]; push_cast
    exact mul_le_mul (by exact_mod_cast hMc) (by exact_mod_cast hNc) (by positivity)
      (by positivity)
  have hTh : ∀ h : ℤ, ‖T h‖ ≤ J * ((Int.gcd h ((2 ^ μ₂ : ℕ) : ℤ) : ℝ) * 2 ^ μ + R) :=
    fun h => (T9_le a b c m₀ n₀ Mc Nc hMc h).trans (sumN_le hL4 μ ν μ₂ a n₀ Nc hNc h)
  have hpair : ∀ h ∈ Icc 1 H, ‖T (h : ℤ)‖ + ‖T (-(h : ℤ))‖ ≤
      2 * J * ((Nat.gcd h (2 ^ μ₂) : ℝ) * 2 ^ μ + R) := by
    intro h _
    have h1 := hTh h
    have h2 := hTh (-(h : ℤ))
    rw [Int.gcd_comm, Int.gcd_neg, Int.gcd_comm, Int.gcd_natCast_natCast] at h2
    rw [Int.gcd_natCast_natCast] at h1
    linarith
  have hgcd : ∑ h ∈ Icc 1 H, (Nat.gcd h (2 ^ μ₂) : ℝ) ≤ H * (μ₂ + 1) := by
    have := E6_gcd_sum (A := (H : ℝ)) (by positivity) (m := 2 ^ μ₂) Nat.one_le_two_pow
    rw [Nat.floor_natCast, tau_two_pow] at this
    push_cast at this; exact this
  have hsum : ∑ h ∈ Icc 1 H, (‖T (h : ℤ)‖ + ‖T (-(h : ℤ))‖) ≤
      2 * J * H * ((μ₂ + 1) * 2 ^ μ + R) := by
    refine (sum_le_sum hpair).trans ?_
    rw [← mul_sum, sum_add_distrib, ← sum_mul, sum_const, Nat.card_Icc, nsmul_eq_mul]
    have : (((H + 1 - 1 : ℕ)) : ℝ) = H := by congr 1
    rw [this]
    have h2 : (∑ h ∈ Icc 1 H, (Nat.gcd h (2 ^ μ₂) : ℝ)) * 2 ^ μ ≤ H * (μ₂ + 1) * 2 ^ μ :=
      mul_le_mul_of_nonneg_right hgcd (by positivity)
    nlinarith
  linarith

/-! ### Step 6: collecting -/

/-- The arithmetic of Step 6 and (W.8) ("replace `ν` by `μ`"), abstracted. -/
theorem arith9 {C cB S P Q J X E tA tB T2 Y W : ℝ} (hP : 0 < P) (hcB0 : 0 ≤ cB)
    (hcB : cB ≤ 2 * C * Q) (hS0 : 0 ≤ S) (hS : S ≤ E + 2 * J * P * X) (hC : 0 ≤ C) (hQ : 0 ≤ Q)
    (hJ0 : 0 ≤ J) (hJ : J ≤ tA) (hX0 : 0 ≤ X) (hX : X ≤ T2 * Y) (k1 : Q * E = tB * P)
    (k2 : Q * tA * T2 = W * tB) :
    2 * P⁻¹ * cB * S ≤ (4 + 8 * Y * W) * C * tB := by
  have hE0 : 0 ≤ E + 2 * J * P * X := hS0.trans hS
  have h1 : 2 * P⁻¹ * cB * S ≤ 2 * P⁻¹ * (2 * C * Q) * (E + 2 * J * P * X) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hcB (by positivity)) hS hS0
      (by have := hcB0.trans hcB; positivity)
  have h2 : 2 * P⁻¹ * (2 * C * Q) * (E + 2 * J * P * X) = 4 * C * tB + 8 * C * (Q * J * X) := by
    have : Q * E * P⁻¹ = tB := by rw [k1]; field_simp
    field_simp
    rw [← this]; field_simp; ring
  have h3 : Q * J * X ≤ Q * tA * (T2 * Y) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hJ hQ) hX hX0 (mul_nonneg hQ (hJ0.trans hJ))
  have h4 : 8 * C * (Q * J * X) ≤ 8 * C * (Q * tA * (T2 * Y)) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : 8 * C * (Q * tA * (T2 * Y)) = 8 * Y * W * C * tB := by
    rw [show Q * tA * (T2 * Y) = (Q * tA * T2) * Y by ring, k2]; ring
  linarith

theorem pow_eq_zpow_sub {a b : ℕ} (h : b ≤ a) : (2 : ℝ) ^ (a - b) = (2 : ℝ) ^ ((a : ℤ) - b) := by
  rw [← zpow_natCast, Nat.cast_sub h]

/-- **Lemma 9*** in the form (28gen). Paper: MU26 Part P2, Lemma `P2:lem9`, display
(`P2:28gen`) for `q = 2` (`τ(2^{μ₂}) = μ₂ + 1`), = W0b Lemma 3.1 (28gen); uniform form of
[MR15, Lemma 9]. Let `C ≥ 1`, `f : ℕ → 𝕌` with the carry property with constant `C`,
`μ ≥ 1`, `μ₀ ≤ μ₁ ≤ μ ≤ μ₂`, `μ ≤ ν`; `𝓜 = {m₀, …, m₀ + Mc - 1}`, `𝓝 = {n₀, …, n₀ + Nc - 1}`
sets of consecutive integers (possibly empty) with `Mc ≤ 2^μ`, `Nc ≤ 2^ν`; `(a,b,c) ∈ ℤ³`. Then
`card 𝓔(a,b,c) ≤ (4 + 8(μ₂ + 2 + μ₂ log 2) 2^{2μ₂-2μ-μ₀}) C 2^{μ+ν+μ₀-μ₁}`.
Hypotheses taken: `VaalerCore` (Vaaler / [MR15, Lemma 1]) and `L4Explicit` ([MR15, Lemma 4],
package W4). The hypothesis `μ₁ ≤ μ` is kept for fidelity; it is not used (as W0b notes). -/
theorem lemma9_gen (hV : VaalerCore) (hL4 : L4Explicit) {C : ℝ} {f : ℕ → ℂ}
    (hC : CarryConst C f) (hC1 : 1 ≤ C) {μ ν μ₀ μ₁ μ₂ : ℕ} (_hμ : 1 ≤ μ) (h01 : μ₀ ≤ μ₁)
    (h1μ : μ₁ ≤ μ) (hμ2 : μ ≤ μ₂) (hμν : μ ≤ ν) (m₀ n₀ : ℤ) (Mc Nc : ℕ) (hMc : Mc ≤ 2 ^ μ)
    (hNc : Nc ≤ 2 ^ ν) (a b c : ℤ) :
    ((E9 f μ₀ μ₁ μ₂ a b c (Ico m₀ (m₀ + Mc)) (Ico n₀ (n₀ + Nc))).card : ℝ) ≤
      (4 + 8 * (μ₂ + 2 + μ₂ * Real.log 2) * (2 : ℝ) ^ ((2 * μ₂ - 2 * μ - μ₀ : ℤ))) * C *
        (2 : ℝ) ^ ((μ + ν + μ₀ - μ₁ : ℤ)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC0 : 0 ≤ C := by linarith
  have hRHS0 : 0 ≤ (4 + 8 * (μ₂ + 2 + μ₂ * Real.log 2) * (2 : ℝ) ^ ((2 * μ₂ - 2 * μ - μ₀ : ℤ))) *
      C * (2 : ℝ) ^ ((μ + ν + μ₀ - μ₁ : ℤ)) := by
    have : 0 ≤ (μ₂ : ℝ) + 2 + μ₂ * Real.log 2 := by positivity
    have : 0 < (2 : ℝ) ^ ((2 * μ₂ - 2 * μ - μ₀ : ℤ)) := by positivity
    have : 0 < (2 : ℝ) ^ ((μ + ν + μ₀ - μ₁ : ℤ)) := by positivity
    positivity
  -- Step 0
  rcases (show μ₁ ≤ μ₂ by omega).lt_or_eq with h12 | h12
  swap
  · subst h12
    have : E9 f μ₀ μ₁ μ₁ a b c (Ico m₀ (m₀ + Mc)) (Ico n₀ (n₀ + Nc)) = ∅ := by
      rw [E9, filter_eq_empty_iff]
      intro p _ h; exact h rfl
    rw [this, card_empty, Nat.cast_zero]; exact hRHS0
  have h02 : μ₀ < μ₂ := lt_of_le_of_lt h01 h12
  set Ms := Ico m₀ (m₀ + (Mc : ℤ))
  set Ns := Ico n₀ (n₀ + (Nc : ℤ))
  have hE := card_le_card (E9_sub (f := f) h01 h12.le a b c Ms Ns)
  have hD := detect hV h02 a b c Ms Ns (B9 f μ₀ μ₁ μ₂)
  have hB := card_B9 hC h01 h12
  have hS := sum_T9_le hL4 (μ₂ := μ₂) a b c m₀ n₀ Mc Nc hMc hNc (2 ^ (μ₂ - μ₀))
  set S := ∑ h ∈ Icc (-((2 ^ (μ₂ - μ₀) : ℕ) : ℤ)) ((2 ^ (μ₂ - μ₀) : ℕ) : ℤ),
    ‖T9 μ₂ a b c Ms Ns h‖
  have hS0 : 0 ≤ S := sum_nonneg (fun _ _ => norm_nonneg _)
  have hP : (2 : ℝ) ^ (μ₂ - μ₀) = (2 : ℝ) ^ ((μ₂ : ℤ) - μ₀) := pow_eq_zpow_sub h02.le
  have hQ : (2 : ℝ) ^ (μ₂ - μ₁) = (2 : ℝ) ^ ((μ₂ : ℤ) - μ₁) := pow_eq_zpow_sub h12.le
  have hJ : (((2 ^ (ν - μ₂) : ℕ) : ℝ)) ≤ (2 : ℝ) ^ ((ν : ℤ) - μ) := by
    rw [← pow_eq_zpow_sub hμν]; push_cast
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hcB : ((B9 f μ₀ μ₁ μ₂).card : ℝ) ≤ 2 * C * (2 : ℝ) ^ (μ₂ - μ₁) := by
    have : (1 : ℝ) ≤ C * 2 ^ (μ₂ - μ₁) := by
      have := one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := μ₂ - μ₁); nlinarith
    linarith
  have hX : ((μ₂ : ℝ) + 1) * 2 ^ μ + 2 ^ μ₂ * (1 + μ₂ * Real.log 2) ≤
      (2 : ℝ) ^ μ₂ * (μ₂ + 2 + μ₂ * Real.log 2) := by
    have : ((μ₂ : ℝ) + 1) * 2 ^ μ ≤ (μ₂ + 1) * 2 ^ μ₂ :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hμ2) (by positivity)
    nlinarith
  have hmain := arith9 (C := C) (cB := (B9 f μ₀ μ₁ μ₂).card) (S := S)
    (P := (2 : ℝ) ^ (μ₂ - μ₀)) (Q := (2 : ℝ) ^ (μ₂ - μ₁)) (J := ((2 ^ (ν - μ₂) : ℕ) : ℝ))
    (X := ((μ₂ : ℝ) + 1) * 2 ^ μ + 2 ^ μ₂ * (1 + μ₂ * Real.log 2)) (E := 2 ^ (μ + ν))
    (tA := (2 : ℝ) ^ ((ν : ℤ) - μ)) (tB := (2 : ℝ) ^ ((μ + ν + μ₀ - μ₁ : ℤ))) (T2 := (2 : ℝ) ^ μ₂)
    (Y := (μ₂ + 2 + μ₂ * Real.log 2)) (W := (2 : ℝ) ^ ((2 * μ₂ - 2 * μ - μ₀ : ℤ)))
    (by positivity) (Nat.cast_nonneg _) hcB hS0 (by push_cast at hS ⊢; exact hS) hC0
    (by positivity) (Nat.cast_nonneg _) hJ (by positivity) hX
    (by
      rw [hQ, hP, ← zpow_natCast]
      rw [← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]; congr 1; push_cast; ring)
    (by
      rw [hQ, ← zpow_natCast]
      rw [← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
      congr 1; ring)
  calc ((E9 f μ₀ μ₁ μ₂ a b c Ms Ns).card : ℝ)
      ≤ (((Ms ×ˢ Ns).filter (fun p => rdig μ₀ μ₂ (kfun a b c p.1 p.2) ∈ B9 f μ₀ μ₁ μ₂)).card : ℝ) := by
        exact_mod_cast hE
    _ ≤ _ := hD
    _ ≤ _ := hmain

/-- `K₉ = 28 + 8 log 2` (W0b, Lemma 9* for `q = 2`). -/
noncomputable def K9 : ℝ := 28 + 8 * Real.log 2

theorem K9_lt : K9 < 33.546 := by
  unfold K9; have := Real.log_two_lt_d9; linarith

/-- Part P4a uses `K₉ = 38`; the note's value suffices for it. -/
theorem K9_le_38 : K9 ≤ 38 := by
  have := K9_lt; linarith

/-- **Lemma 9*** in the form (28*). Paper: MU26 Part P2, Lemma `P2:lem9`, display (28*), `q = 2`
(= W0b (28*)): under the hypotheses of `lemma9_gen` and `2(μ₂ - μ) ≤ μ₀`,
`card 𝓔(a,b,c) ≤ K₉ C μ₂ 2^{μ+ν+μ₀-μ₁}` with `K₉ = 28 + 8 log 2 < 33.546` (`K9_lt`).
Hypotheses taken: `VaalerCore`, `L4Explicit`. -/
theorem lemma9_star (hV : VaalerCore) (hL4 : L4Explicit) {C : ℝ} {f : ℕ → ℂ}
    (hC : CarryConst C f) (hC1 : 1 ≤ C) {μ ν μ₀ μ₁ μ₂ : ℕ} (hμ : 1 ≤ μ) (h01 : μ₀ ≤ μ₁)
    (h1μ : μ₁ ≤ μ) (hμ2 : μ ≤ μ₂) (hμν : μ ≤ ν) (hH : 2 * (μ₂ - μ) ≤ μ₀) (m₀ n₀ : ℤ)
    (Mc Nc : ℕ) (hMc : Mc ≤ 2 ^ μ) (hNc : Nc ≤ 2 ^ ν) (a b c : ℤ) :
    ((E9 f μ₀ μ₁ μ₂ a b c (Ico m₀ (m₀ + Mc)) (Ico n₀ (n₀ + Nc))).card : ℝ) ≤
      K9 * C * μ₂ * (2 : ℝ) ^ ((μ + ν + μ₀ - μ₁ : ℤ)) := by
  refine (lemma9_gen hV hL4 hC hC1 hμ h01 h1μ hμ2 hμν m₀ n₀ Mc Nc hMc hNc a b c).trans ?_
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hW : (2 : ℝ) ^ ((2 * μ₂ - 2 * μ - μ₀ : ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hW0 : 0 < (2 : ℝ) ^ ((2 * μ₂ - 2 * μ - μ₀ : ℤ)) := by positivity
  have hμ2R : (1 : ℝ) ≤ μ₂ := by exact_mod_cast (show 1 ≤ μ₂ by omega)
  have hY : 0 ≤ (μ₂ : ℝ) + 2 + μ₂ * Real.log 2 := by positivity
  have h1 : 4 + 8 * ((μ₂ : ℝ) + 2 + μ₂ * Real.log 2) * (2 : ℝ) ^ ((2 * μ₂ - 2 * μ - μ₀ : ℤ)) ≤
      K9 * μ₂ := by
    unfold K9
    have : 8 * ((μ₂ : ℝ) + 2 + μ₂ * Real.log 2) * (2 : ℝ) ^ ((2 * μ₂ - 2 * μ - μ₀ : ℤ)) ≤
        8 * ((μ₂ : ℝ) + 2 + μ₂ * Real.log 2) := by
      have := mul_le_mul_of_nonneg_left hW (show 0 ≤ 8 * ((μ₂ : ℝ) + 2 + μ₂ * Real.log 2) by
        positivity)
      linarith
    nlinarith
  have hT : 0 ≤ C * (2 : ℝ) ^ ((μ + ν + μ₀ - μ₁ : ℤ)) := by
    have : 0 < (2 : ℝ) ^ ((μ + ν + μ₀ - μ₁ : ℤ)) := by positivity
    positivity
  calc _ = (4 + 8 * ((μ₂ : ℝ) + 2 + μ₂ * Real.log 2) * (2 : ℝ) ^ ((2 * μ₂ - 2 * μ - μ₀ : ℤ))) *
        (C * (2 : ℝ) ^ ((μ + ν + μ₀ - μ₁ : ℤ))) := by ring
    _ ≤ K9 * μ₂ * (C * (2 : ℝ) ^ ((μ + ν + μ₀ - μ₁ : ℤ))) := mul_le_mul_of_nonneg_right h1 hT
    _ = _ := by ring

/-! ## P2:use — where Lemmas 8* and 9* are used (Part P4a) -/

/-- **(U3)**: with `μ₂ = μ + 2ρ`, `μ₁ = μ - 2ρ`, `μ₀ = μ₁ - 2ρ'`, the hypothesis
`2(μ₂ - μ) ≤ μ₀` of Lemma 9* is (H) of Part P4a, `6ρ + 2ρ' ≤ μ`.
Paper: MU26 Part P2, §`P2:use` (U3); W0b §3.1. (`2ρ + 2ρ' ≤ μ` makes the truncated
subtractions honest.) -/
theorem use_H_iff (μ ρ ρ' : ℕ) (h : 2 * ρ + 2 * ρ' ≤ μ) :
    2 * ((μ + 2 * ρ) - μ) ≤ (μ - 2 * ρ) - 2 * ρ' ↔ 6 * ρ + 2 * ρ' ≤ μ := by
  omega

/-- **(U3)**, final choice: for `μ ≥ 15`, `ρ = ⌊μ/15⌋` and `10ρ' ≤ ρ` one has `ρ ≥ 1`,
`6ρ + 2ρ' ≤ μ` (so (H) holds), `2ρ + 2ρ' ≤ μ`, and `μ₀ = μ - 2ρ - 2ρ' ≥ 64ρ/5`.
Paper: MU26 Part P2, §`P2:use` (U3). -/
theorem use_H_final {μ ρ ρ' : ℕ} (hμ : 15 ≤ μ) (hρ : ρ = μ / 15) (hρ' : 10 * ρ' ≤ ρ) :
    1 ≤ ρ ∧ 6 * ρ + 2 * ρ' ≤ μ ∧ 2 * ρ + 2 * ρ' ≤ μ ∧ 64 * ρ ≤ 5 * (μ - 2 * ρ - 2 * ρ') := by
  omega

/-- `ρ' = max(0, ⌊γ(2ρ)/10⌋)` (choice (87) with repair M1b) satisfies `10ρ' ≤ ρ` whenever
`γ(2ρ) ≤ ρ`, which is (26) at `λ = 2ρ`. Paper: MU26 Part P2, §`P2:use` (U3). -/
theorem rho'_le {γ : ℝ → ℝ} {ρ : ℕ} (hγ : γ (2 * ρ) ≤ ρ) :
    10 * ⌊γ (2 * ρ) / 10⌋₊ ≤ ρ := by
  rcases le_or_gt (γ (2 * ρ) / 10) 0 with h | h
  · rw [Nat.floor_eq_zero.2 (by linarith)]; omega
  · have h1 := Nat.floor_le h.le
    have : (10 * ⌊γ (2 * ρ) / 10⌋₊ : ℝ) ≤ ρ := by linarith
    exact_mod_cast this

/-- (U3) from (26) (`gamma_le_half`): for `f ∈ 𝓕` the choice `ρ' = ⌊γ(2ρ)/10⌋₊` has
`10ρ' ≤ ρ`. -/
theorem rho'_le_of_InF {γ : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1)
    (hF : InF γ c f) (ρ : ℕ) : 10 * ⌊γ (2 * ρ) / 10⌋₊ ≤ ρ := by
  apply rho'_le
  have := gamma_le_half hc hf hF (2 * ρ)
  push_cast at this; linarith

/-- **Interface, item 3**: for `ρ' = max(0, ⌊γ(2ρ)/10⌋)`, `2^{-2ρ'} ≤ 2² · 2^{-γ(2ρ)/5}`.
Paper: MU26 Part P2, §`P2:interface`, item 3. -/
theorem interface_rho' (g : ℝ) :
    (2 : ℝ) ^ (-(2 * (⌊g / 10⌋₊ : ℝ))) ≤ 2 ^ 2 * (2 : ℝ) ^ (-(g / 5)) := by
  have h1 : g / 10 < ⌊g / 10⌋₊ + 1 := Nat.lt_floor_add_one _
  rw [show (2 : ℝ) ^ 2 = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- The four arguments of `S₂'(r,s)` ([MR15, (61)]; W0b §3.1) as `k(m,n) = mn + am + bn + c`:
`k₁ = (m + 2^{μ₁}s)(n + r)`, `k₂ = m(n + r)`, `k₃ = (m + 2^{μ₁}s)n`, `k₄ = mn`.
Paper: MU26 Part P2, §`P2:use` (U2). -/
theorem four_args (μ₁ : ℕ) (r s m n : ℤ) :
    (m + 2 ^ μ₁ * s) * (n + r) = kfun r (2 ^ μ₁ * s) (2 ^ μ₁ * s * r) m n ∧
    m * (n + r) = kfun r 0 0 m n ∧
    (m + 2 ^ μ₁ * s) * n = kfun 0 (2 ^ μ₁ * s) 0 m n ∧
    m * n = kfun 0 0 0 m n := by
  unfold kfun; refine ⟨by ring, by ring, by ring, by ring⟩

/-- For unimodular `f`, (W.4) fails iff `f_{μ₁,μ₂}(k) = f_{μ₁,μ₂}(2^{μ₀} r_{μ₀,μ₂}(k))`
(W0b §3.1, "after multiplying out the unimodular factors"). -/
theorem notMemE9_iff {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) (μ₀ μ₁ μ₂ : ℕ) (k : ℤ) :
    (fper f μ₂ k * conj (fper f μ₂ (2 ^ μ₀ * (rdig μ₀ μ₂ k : ℤ))) =
        fper f μ₁ k * conj (fper f μ₁ (2 ^ μ₀ * (rdig μ₀ μ₂ k : ℤ)))) ↔
      fmu12 f μ₁ μ₂ k = fmu12 f μ₁ μ₂ (2 ^ μ₀ * (rdig μ₀ μ₂ k : ℤ)) := by
  unfold fmu12
  set u := fper f μ₂ k
  set v := fper f μ₂ (2 ^ μ₀ * (rdig μ₀ μ₂ k : ℤ))
  set w := fper f μ₁ k
  set z := fper f μ₁ (2 ^ μ₀ * (rdig μ₀ μ₂ k : ℤ))
  have hinv : ∀ x : ℂ, ‖x‖ = 1 → conj x = x⁻¹ := by
    intro x hx
    have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hx; norm_num at hx
    refine eq_inv_of_mul_eq_one_left ?_
    rw [Complex.conj_mul', hx]; norm_num
  have hne : ∀ x : ℂ, ‖x‖ = 1 → x ≠ 0 := by
    intro x hx h; rw [h, norm_zero] at hx; norm_num at hx
  have hv := norm_fper hf μ₂ (2 ^ μ₀ * (rdig μ₀ μ₂ k : ℤ))
  have hw := norm_fper hf μ₁ k
  have hz := norm_fper hf μ₁ (2 ^ μ₀ * (rdig μ₀ μ₂ k : ℤ))
  rw [hinv v hv, hinv w hw, hinv z hz]
  have := hne v hv; have := hne w hw; have := hne z hz
  constructor
  · intro h; field_simp at h ⊢; linear_combination h
  · intro h; field_simp at h ⊢; linear_combination h

/-- **(U2)**, the union of the four exceptional sets: in the application at [MR15, (61)]
(`μ₂ = μ + 2ρ`, `μ₁ = μ - 2ρ`, `μ₀ = μ₁ - 2ρ'`, (H): `6ρ + 2ρ' ≤ μ`, `μ ≤ ν`), for any four
shifts `(aᵢ, bᵢ, cᵢ) ∈ ℤ³` the union of the four sets `𝓔(aᵢ,bᵢ,cᵢ)` has at most
`4 K₉ C μ₂ 2^{μ+ν-2ρ'}` elements. Paper: MU26 Part P2, §`P2:use` (U2); W0b §3.1.
Hypotheses taken: `VaalerCore`, `L4Explicit`. -/
theorem lemma9_four (hV : VaalerCore) (hL4 : L4Explicit) {C : ℝ} {f : ℕ → ℂ}
    (hC : CarryConst C f) (hC1 : 1 ≤ C) {μ ν ρ ρ' : ℕ} (hμ : 1 ≤ μ) (hμν : μ ≤ ν)
    (hH : 6 * ρ + 2 * ρ' ≤ μ) (m₀ n₀ : ℤ) (Mc Nc : ℕ) (hMc : Mc ≤ 2 ^ μ) (hNc : Nc ≤ 2 ^ ν)
    (sh : Fin 4 → ℤ × ℤ × ℤ) :
    (((univ : Finset (Fin 4)).biUnion (fun i => E9 f (μ - 2 * ρ - 2 * ρ') (μ - 2 * ρ) (μ + 2 * ρ)
        (sh i).1 (sh i).2.1 (sh i).2.2 (Ico m₀ (m₀ + Mc)) (Ico n₀ (n₀ + Nc)))).card : ℝ) ≤
      4 * K9 * C * (μ + 2 * ρ : ℕ) * (2 : ℝ) ^ ((μ + ν - 2 * ρ' : ℕ)) := by
  have hone : ∀ i, ((E9 f (μ - 2 * ρ - 2 * ρ') (μ - 2 * ρ) (μ + 2 * ρ)
        (sh i).1 (sh i).2.1 (sh i).2.2 (Ico m₀ (m₀ + Mc)) (Ico n₀ (n₀ + Nc))).card : ℝ) ≤
      K9 * C * (μ + 2 * ρ : ℕ) * (2 : ℝ) ^ ((μ + ν - 2 * ρ' : ℕ)) := by
    intro i
    have := lemma9_star hV hL4 hC hC1 (μ := μ) (ν := ν) (μ₀ := μ - 2 * ρ - 2 * ρ')
      (μ₁ := μ - 2 * ρ) (μ₂ := μ + 2 * ρ) hμ (by omega) (by omega) (by omega) hμν (by omega)
      m₀ n₀ Mc Nc hMc hNc (sh i).1 (sh i).2.1 (sh i).2.2
    refine this.trans (le_of_eq ?_)
    rw [← zpow_natCast]; congr 2; push_cast [show 2 * ρ' ≤ μ + ν by omega,
      show 2 * ρ ≤ μ by omega, show 2 * ρ + 2 * ρ' ≤ μ by omega]
    omega
  calc _ ≤ ∑ i : Fin 4, ((E9 f (μ - 2 * ρ - 2 * ρ') (μ - 2 * ρ) (μ + 2 * ρ)
        (sh i).1 (sh i).2.1 (sh i).2.2 (Ico m₀ (m₀ + Mc)) (Ico n₀ (n₀ + Nc))).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _i : Fin 4, K9 * C * (μ + 2 * ρ : ℕ) * (2 : ℝ) ^ ((μ + ν - 2 * ρ' : ℕ)) :=
        sum_le_sum (fun i _ => hone i)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- **(T)** telescoping: for `|zᵢ|, |wᵢ| ≤ 1`, `|z₁z₂z₃z₄ - w₁w₂w₃w₄| ≤ Σ|zᵢ - wᵢ|`.
Paper: MU26 Part P2, §`P2:conv` (T). -/
theorem telescope4 {z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ : ℂ} (_h₁ : ‖z₁‖ ≤ 1) (h₂ : ‖z₂‖ ≤ 1) (h₃ : ‖z₃‖ ≤ 1)
    (h₄ : ‖z₄‖ ≤ 1) (g₁ : ‖w₁‖ ≤ 1) (g₂ : ‖w₂‖ ≤ 1) (g₃ : ‖w₃‖ ≤ 1) (_g₄ : ‖w₄‖ ≤ 1) :
    ‖z₁ * z₂ * z₃ * z₄ - w₁ * w₂ * w₃ * w₄‖ ≤
      ‖z₁ - w₁‖ + ‖z₂ - w₂‖ + ‖z₃ - w₃‖ + ‖z₄ - w₄‖ := by
  have e : z₁ * z₂ * z₃ * z₄ - w₁ * w₂ * w₃ * w₄ = (z₁ - w₁) * z₂ * z₃ * z₄ +
      w₁ * (z₂ - w₂) * z₃ * z₄ + w₁ * w₂ * (z₃ - w₃) * z₄ + w₁ * w₂ * w₃ * (z₄ - w₄) := by ring
  rw [e]
  refine norm_add₄_le.trans ?_
  simp only [norm_mul]
  have n1 := norm_nonneg (z₁ - w₁); have n2 := norm_nonneg (z₂ - w₂)
  have n3 := norm_nonneg (z₃ - w₃); have n4 := norm_nonneg (z₄ - w₄)
  have a2 := norm_nonneg z₂; have a3 := norm_nonneg z₃; have a4 := norm_nonneg z₄
  have b1 := norm_nonneg w₁; have b2 := norm_nonneg w₂; have b3 := norm_nonneg w₃
  have t1 : ‖z₁ - w₁‖ * ‖z₂‖ * ‖z₃‖ * ‖z₄‖ ≤ ‖z₁ - w₁‖ := by
    calc _ ≤ ‖z₁ - w₁‖ * 1 * 1 * 1 := by gcongr
      _ = _ := by ring
  have t2 : ‖w₁‖ * ‖z₂ - w₂‖ * ‖z₃‖ * ‖z₄‖ ≤ ‖z₂ - w₂‖ := by
    calc _ ≤ 1 * ‖z₂ - w₂‖ * 1 * 1 := by gcongr
      _ = _ := by ring
  have t3 : ‖w₁‖ * ‖w₂‖ * ‖z₃ - w₃‖ * ‖z₄‖ ≤ ‖z₃ - w₃‖ := by
    calc _ ≤ 1 * 1 * ‖z₃ - w₃‖ * 1 := by gcongr
      _ = _ := by ring
  have t4 : ‖w₁‖ * ‖w₂‖ * ‖w₃‖ * ‖z₄ - w₄‖ ≤ ‖z₄ - w₄‖ := by
    calc _ ≤ 1 * 1 * 1 * ‖z₄ - w₄‖ := by gcongr
      _ = _ := by ring
  linarith

/-- Two sums of terms of modulus `≤ 1` that agree outside `E` differ by at most `2 card E`
(the factor 2 of (U1), (U2): `|z - w| ≤ 2`). -/
theorem sum_sub_le_two_card {α : Type*} [DecidableEq α] (s E : Finset α) (F G : α → ℂ)
    (hF : ∀ p ∈ s, ‖F p‖ ≤ 1) (hG : ∀ p ∈ s, ‖G p‖ ≤ 1) (hFG : ∀ p ∈ s, p ∉ E → F p = G p) :
    ‖∑ p ∈ s, F p - ∑ p ∈ s, G p‖ ≤ 2 * E.card := by
  rw [← sum_sub_distrib]
  have h : ∑ p ∈ s, (F p - G p) = ∑ p ∈ s.filter (· ∈ E), (F p - G p) := by
    rw [sum_filter]; refine sum_congr rfl (fun p hp => ?_)
    split_ifs with h
    · rfl
    · rw [hFG p hp h, sub_self]
  rw [h]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ p ∈ s.filter (· ∈ E), ‖F p - G p‖ ≤ 2 := by
    intro p hp
    have hp := (mem_filter.1 hp).1
    calc ‖F p - G p‖ ≤ ‖F p‖ + ‖G p‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith [hF p hp, hG p hp]
  refine (sum_le_sum this).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_comm]
  have : (s.filter (· ∈ E)).card ≤ E.card := card_le_card (fun p hp => (mem_filter.1 hp).2)
  have : ((s.filter (· ∈ E)).card : ℝ) ≤ E.card := by exact_mod_cast this
  linarith

/-- **(U2)** (change C5 of Part P4a): replacing `f_{μ₁,μ₂}(kᵢ)` by
`f_{μ₁,μ₂}(2^{μ₀} r_{μ₀,μ₂}(kᵢ))` at all four arguments of a sum
`Σ_{(m,n) ∈ 𝓜×𝓝} ω(m,n) Π_{i<4} φᵢ(f_{μ₁,μ₂}(kᵢ))` costs at most
`8 K₉ C μ₂ 2^{μ+ν-2ρ'}`, where `ω` is any weight with `|ω| ≤ 1` and each `φᵢ` (e.g. `id` or
`conj`) maps unimodular numbers to numbers of modulus `≤ 1`. With `kᵢ` as in `four_args` this is
`|S₂'(r,s) - S₃(r,s)| ≤ 8K₉Cμ₂2^{μ+ν-2ρ'}`. Paper: MU26 Part P2, §`P2:use` (U2).
Hypotheses taken: `VaalerCore`, `L4Explicit`. -/
theorem use_U2 (hV : VaalerCore) (hL4 : L4Explicit) {C : ℝ} {f : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ = 1) (hC : CarryConst C f) (hC1 : 1 ≤ C) {μ ν ρ ρ' : ℕ} (hμ : 1 ≤ μ)
    (hμν : μ ≤ ν) (hH : 6 * ρ + 2 * ρ' ≤ μ) (m₀ n₀ : ℤ) (Mc Nc : ℕ) (hMc : Mc ≤ 2 ^ μ)
    (hNc : Nc ≤ 2 ^ ν) (sh : Fin 4 → ℤ × ℤ × ℤ) (φ : Fin 4 → ℂ → ℂ)
    (hφ : ∀ i x, ‖x‖ = 1 → ‖φ i x‖ ≤ 1) (ω : ℤ × ℤ → ℂ) (hω : ∀ p, ‖ω p‖ ≤ 1) :
    ‖∑ p ∈ Ico m₀ (m₀ + Mc) ×ˢ Ico n₀ (n₀ + Nc), ω p * ∏ i : Fin 4,
        φ i (fmu12 f (μ - 2 * ρ) (μ + 2 * ρ) (kfun (sh i).1 (sh i).2.1 (sh i).2.2 p.1 p.2)) -
      ∑ p ∈ Ico m₀ (m₀ + Mc) ×ˢ Ico n₀ (n₀ + Nc), ω p * ∏ i : Fin 4,
        φ i (fmu12 f (μ - 2 * ρ) (μ + 2 * ρ) (2 ^ (μ - 2 * ρ - 2 * ρ') *
          (rdig (μ - 2 * ρ - 2 * ρ') (μ + 2 * ρ)
            (kfun (sh i).1 (sh i).2.1 (sh i).2.2 p.1 p.2) : ℤ)))‖ ≤
      8 * K9 * C * (μ + 2 * ρ : ℕ) * (2 : ℝ) ^ ((μ + ν - 2 * ρ' : ℕ)) := by
  set E := (univ : Finset (Fin 4)).biUnion (fun i => E9 f (μ - 2 * ρ - 2 * ρ') (μ - 2 * ρ)
    (μ + 2 * ρ) (sh i).1 (sh i).2.1 (sh i).2.2 (Ico m₀ (m₀ + Mc)) (Ico n₀ (n₀ + Nc)))
  have hcard := lemma9_four hV hL4 hC hC1 hμ hμν hH m₀ n₀ Mc Nc hMc hNc sh
  have hnorm : ∀ (p : ℤ × ℤ) (y : Fin 4 → ℤ), ‖ω p * ∏ i : Fin 4,
      φ i (fmu12 f (μ - 2 * ρ) (μ + 2 * ρ) (y i))‖ ≤ 1 := by
    intro p y
    rw [norm_mul, norm_prod]
    have : ∏ i : Fin 4, ‖φ i (fmu12 f (μ - 2 * ρ) (μ + 2 * ρ) (y i))‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => hφ i _ (norm_fmu12 hf _ _ _))
    calc ‖ω p‖ * _ ≤ 1 * 1 := mul_le_mul (hω p) this (by positivity) (by norm_num)
      _ = 1 := by norm_num
  have hkey : ∀ p ∈ Ico m₀ (m₀ + Mc) ×ˢ Ico n₀ (n₀ + Nc), p ∉ E → ∀ i : Fin 4,
      fmu12 f (μ - 2 * ρ) (μ + 2 * ρ) (kfun (sh i).1 (sh i).2.1 (sh i).2.2 p.1 p.2) =
        fmu12 f (μ - 2 * ρ) (μ + 2 * ρ) (2 ^ (μ - 2 * ρ - 2 * ρ') *
          (rdig (μ - 2 * ρ - 2 * ρ') (μ + 2 * ρ)
            (kfun (sh i).1 (sh i).2.1 (sh i).2.2 p.1 p.2) : ℤ)) := by
    intro p hp hpE i
    have : p ∉ E9 f (μ - 2 * ρ - 2 * ρ') (μ - 2 * ρ) (μ + 2 * ρ) (sh i).1 (sh i).2.1 (sh i).2.2
        (Ico m₀ (m₀ + Mc)) (Ico n₀ (n₀ + Nc)) := fun h' =>
      hpE (mem_biUnion.2 ⟨i, mem_univ _, h'⟩)
    rw [E9, mem_filter, not_and, not_not] at this
    exact (notMemE9_iff hf _ _ _ _).1 (this hp)
  have h := sum_sub_le_two_card (Ico m₀ (m₀ + Mc) ×ˢ Ico n₀ (n₀ + Nc)) E
    (fun p => ω p * ∏ i : Fin 4,
        φ i (fmu12 f (μ - 2 * ρ) (μ + 2 * ρ) (kfun (sh i).1 (sh i).2.1 (sh i).2.2 p.1 p.2)))
    (fun p => ω p * ∏ i : Fin 4,
        φ i (fmu12 f (μ - 2 * ρ) (μ + 2 * ρ) (2 ^ (μ - 2 * ρ - 2 * ρ') *
          (rdig (μ - 2 * ρ - 2 * ρ') (μ + 2 * ρ)
            (kfun (sh i).1 (sh i).2.1 (sh i).2.2 p.1 p.2) : ℤ))))
    (fun p _ => hnorm p _) (fun p _ => hnorm p _) (by
      intro p hp hpE
      rw [prod_congr rfl (fun i _ => congrArg (φ i) (hkey p hp hpE i))])
  refine h.trans ?_
  linarith

/-- **(U1)** (change C3 of Part P4a): replacing `f` by `f_{μ+2ρ}` in a sum
`Σ_{(m,n) ∈ 𝓜×𝓝} ω(m,n) f(mn + k(m,n)) conj f(mn)` with `0 ≤ k(m,n) < 2^{μ+ρ}` (at (51):
`k = mr`, `1 ≤ r < 2^ρ`, `m < 2^μ`) costs at most `2 K₈ C 2^{μ+ν-ρ}`, uniformly in `k`.
Paper: MU26 Part P2, §`P2:use` (U1). Fully covered (no hypotheses beyond the carry property). -/
theorem use_U1 {C : ℝ} {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) (hC : CarryConst C f) (hC1 : 1 ≤ C)
    {μ ν ρ : ℕ} (hρν : 2 * ρ < ν) {M : ℝ} (hM1 : 1 ≤ M) (hM2 : M < 2 ^ μ) (Ms Ns : Finset ℕ)
    (hMs : Ms ⊆ dyad M) (hNs : Ns ⊆ range (2 ^ ν)) (k : ℕ × ℕ → ℕ)
    (hk : ∀ p, k p < 2 ^ (μ + ρ)) (ω : ℕ × ℕ → ℂ) (hω : ∀ p, ‖ω p‖ ≤ 1) :
    ‖∑ p ∈ Ms ×ˢ Ns, ω p * (f (p.1 * p.2 + k p) * conj (f (p.1 * p.2))) -
      ∑ p ∈ Ms ×ˢ Ns, ω p * (fper f (μ + 2 * ρ) ((p.1 * p.2 + k p : ℕ) : ℤ) *
        conj (fper f (μ + 2 * ρ) ((p.1 * p.2 : ℕ) : ℤ)))‖ ≤
      2 * (2 + Real.log 2) * C * 2 ^ (μ + ν - ρ) := by
  set E := (Ms ×ˢ Ns).filter (fun p => ∃ k < 2 ^ (μ + ρ),
        f (p.1 * p.2 + k) * conj (f (p.1 * p.2)) ≠
          fper f (μ + 2 * ρ) ((p.1 * p.2 + k : ℕ) : ℤ) *
            conj (fper f (μ + 2 * ρ) ((p.1 * p.2 : ℕ) : ℤ)))
  have hcard := lemma8_K8 hC hC1 hρν hM1 hM2 Ms Ns hMs hNs
  have hn : ∀ (p : ℕ × ℕ) (x y : ℂ), ‖x‖ = 1 → ‖y‖ = 1 → ‖ω p * (x * conj y)‖ ≤ 1 := by
    intro p x y hx hy
    rw [norm_mul, norm_mul, RCLike.norm_conj, hx, hy, mul_one, mul_one]; exact hω p
  have h := sum_sub_le_two_card (Ms ×ˢ Ns) E
    (fun p => ω p * (f (p.1 * p.2 + k p) * conj (f (p.1 * p.2))))
    (fun p => ω p * (fper f (μ + 2 * ρ) ((p.1 * p.2 + k p : ℕ) : ℤ) *
        conj (fper f (μ + 2 * ρ) ((p.1 * p.2 : ℕ) : ℤ))))
    (fun p _ => hn p _ _ (hf _) (hf _))
    (fun p _ => hn p _ _ (norm_fper hf _ _) (norm_fper hf _ _)) (by
      intro p hp hpE
      have h' : f (p.1 * p.2 + k p) * conj (f (p.1 * p.2)) =
          fper f (μ + 2 * ρ) ((p.1 * p.2 + k p : ℕ) : ℤ) *
            conj (fper f (μ + 2 * ρ) ((p.1 * p.2 : ℕ) : ℤ)) := by
        by_contra hne; exact hpE (mem_filter.2 ⟨hp, k p, hk p, hne⟩)
      rw [h'])
  refine h.trans ?_
  linarith

#print axioms VaalerStrong.core
#print axioms L5_one_sided
#print axioms L5_two_sided
#print axioms lemma8
#print axioms lemma8_K8
#print axioms K8_lt
#print axioms card_B9
#print axioms E9_sub
#print axioms chi_rdig
#print axioms detect
#print axioms sum_T9_le
#print axioms lemma9_gen
#print axioms lemma9_star
#print axioms K9_lt
#print axioms K9_le_38
#print axioms use_H_iff
#print axioms use_H_final
#print axioms rho'_le
#print axioms rho'_le_of_InF
#print axioms interface_rho'
#print axioms four_args
#print axioms notMemE9_iff
#print axioms lemma9_four
#print axioms telescope4
#print axioms sum_sub_le_two_card
#print axioms use_U2
#print axioms use_U1

end DigitSums.UstarLemma9
