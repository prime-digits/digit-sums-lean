/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L011 (Package 3 — Tier C Shared Deduction Layer for D11 / D12):
1. **Well-Factorable Sequences & Convolution Extension** (`D11-level-half/level_half.tex` §1–§2):
   - `dirConv`, `dirConv_comm`, `dirConv_assoc`, `dirConv_norm_le_divisors`
   - `IsWellFactorable`, `wf_norm_le_divisors`
   - `wf_conv_prime_extension`: extending well-factorability to `w * λ'` with `w` supported on `[1, 2P]`
     when `4 P² ≤ D` (D11 `thm:wf_bv` extension clause).
   - `dirConvPow`, `dirConvPow_add`: exact `r`-fold Dirichlet convolution splitting for `cor:smooth_shifted`.
2. **Vaughan Decomposition Along Arithmetic Progressions** (wiring `TierCVaughanVDC`):
   - `vaughanCI`, `vaughan_cI_norm_le_log`: exact `|c_I(m)| ≤ log m` bound.
   - `vaughanU`, `vaughan_u_norm_le_divisors`: exact `|u(m)| ≤ τ(m)` bound.
   - `vaughan_ap_decomposition`: exact Type I / Type II decomposition of
     `∑_{n ∈ (U, X], n ≡ a (mod d)} Λ(n) F(n)`.
3. **Type I Congruence Reduction & Cauchy–Schwarz Assembly from `TI(θ₀)`**:
   - `typeI_ap_single_class`: exact reduction of `m ∣ n ∧ n ≡ a (mod d)` to a single residue class
     modulo `lcm(m, d)` when `gcd(m, d) ∣ a` (and emptiness otherwise).
   - `typeI_cs_bound`: weighted Cauchy–Schwarz assembly from an `L¹` Type I bound `TI(θ₀)`.
4. **Type II Hyperbola Decoupling & Master `thm:wf_bv` Assembly** (wiring `TierCHyperbolaWeyl`):
   - `typeII_dyadic_hyperbola_bound`: wiring `TierCHyperbolaWeyl.hyperbola_partition_decouple_bound`
     for arithmetic-progression Type II bilinear sums.
   - `thm_wf_bv_deduction`: master D11 `thm:wf_bv` assembly combining Vaughan's identity,
     divisor-bounded Type II weights, and partitioned hyperbola decoupling.
5. **Linear-Form Extension (`lem:linear_form` (1)–(2))**:
   - `linear_form_congruence`: reduction of `c₁ n + c₂ ≡ 0 (mod d)` to `n ≡ a₀ (mod d)` for `gcd(c₁, d) = 1`.
   - `linear_form_switching_step`: exact integer offset and step preservation under `m = m₀ + c₁ q t`.
-/
import Mathlib
import DigitSums.TierCVaughanVDC
import DigitSums.TierCHyperbolaWeyl

set_option autoImplicit false

namespace DigitSums.TierCDeduction

open Finset BigOperators ArithmeticFunction

/-! ## 1. Well-Factorable Sequences & Convolution Extensions -/

/-- Dirichlet convolution on `ℕ → ℂ`: `(α * β)(d) = ∑_{d₁ ∣ d} α(d₁) β(d / d₁)`. -/
def dirConv (α β : ℕ → ℂ) (d : ℕ) : ℂ :=
  ∑ d₁ ∈ d.divisors, α d₁ * β (d / d₁)

lemma dirConv_zero (α β : ℕ → ℂ) : dirConv α β 0 = 0 := by
  simp [dirConv]

/-- Commutativity of Dirichlet convolution `dirConv`. -/
theorem dirConv_comm (α β : ℕ → ℂ) (d : ℕ) : dirConv α β d = dirConv β α d := by
  unfold dirConv
  by_cases hd : d = 0
  · subst hd; simp
  · refine Finset.sum_nbij' (fun x => d / x) (fun x => d / x) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [Nat.mem_divisors] at hx ⊢
      exact ⟨Nat.div_dvd_of_dvd hx.1, hd⟩
    · intro x hx
      rw [Nat.mem_divisors] at hx ⊢
      exact ⟨Nat.div_dvd_of_dvd hx.1, hd⟩
    · intro x hx
      exact Nat.div_div_self (Nat.mem_divisors.1 hx).1 hd
    · intro x hx
      exact Nat.div_div_self (Nat.mem_divisors.1 hx).1 hd
    · intro x hx
      rw [Nat.div_div_self (Nat.mem_divisors.1 hx).1 hd, mul_comm]

/-- Associativity of Dirichlet convolution `dirConv`. -/
theorem dirConv_assoc (α β γ : ℕ → ℂ) (d : ℕ) :
    dirConv (dirConv α β) γ d = dirConv α (dirConv β γ) d := by
  unfold dirConv
  by_cases hd : d = 0
  · subst hd; simp
  · simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun p : Σ x : ℕ, ℕ => (⟨p.2, p.1 / p.2⟩ : Σ y : ℕ, ℕ))
      (fun q : Σ y : ℕ, ℕ => (⟨q.1 * q.2, q.1⟩ : Σ x : ℕ, ℕ)) ?_ ?_ ?_ ?_ ?_
    · intro ⟨x, y⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hxd, _⟩, ⟨hyx, hx0⟩⟩ := hp
      have hyd : y ∣ d := dvd_trans hyx hxd
      refine ⟨⟨hyd, hd⟩, ?_, ?_⟩
      · obtain ⟨k, hk⟩ := hyx
        obtain ⟨m, hm⟩ := hxd
        have hy0 : y ≠ 0 := by rintro rfl; simp at hk; exact hx0 hk
        have hxy : x / y = k := by rw [hk, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hy0)]
        have hdy : d / y = k * m := by
          rw [hm, hk, mul_assoc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hy0)]
        rw [hxy, hdy]; exact dvd_mul_right k m
      · exact Nat.div_ne_zero_iff.2 ⟨by rintro rfl; exact hd (zero_dvd_iff.1 hyd),
          Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hyd⟩
    · intro ⟨y, z⟩ hq
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hq ⊢
      obtain ⟨⟨hyd, _⟩, ⟨hzdy, hdy0⟩⟩ := hq
      have hy0 : y ≠ 0 := by rintro rfl; exact hd (zero_dvd_iff.1 hyd)
      have hz0 : z ≠ 0 := by rintro rfl; exact hdy0 (zero_dvd_iff.1 hzdy)
      have hyzd : y * z ∣ d := by
        obtain ⟨m, hm⟩ := hzdy
        refine ⟨m, ?_⟩
        calc d = y * (d / y) := (Nat.mul_div_cancel' hyd).symm
          _ = y * (z * m) := by rw [hm]
          _ = y * z * m := (mul_assoc y z m).symm
      exact ⟨⟨hyzd, hd⟩, ⟨dvd_mul_right y z, mul_ne_zero hy0 hz0⟩⟩
    · intro ⟨x, y⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
      exact Sigma.ext (Nat.mul_div_cancel' hp.2.1) (heq_of_eq rfl)
    · intro ⟨y, z⟩ hq
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hq
      have hy0 : y ≠ 0 := by rintro rfl; exact hd (zero_dvd_iff.1 hq.1.1)
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left z (Nat.pos_of_ne_zero hy0)))
    · intro ⟨x, y⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
      obtain ⟨⟨hxd, _⟩, ⟨hyx, hx0⟩⟩ := hp
      have hy0 : y ≠ 0 := by rintro rfl; exact hx0 (zero_dvd_iff.1 hyx)
      have hdiv : d / y / (x / y) = d / x := by
        rw [Nat.div_div_eq_div_mul]
        obtain ⟨k, hk⟩ := hyx
        have hxy : x / y = k := by rw [hk, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hy0)]
        rw [hxy, ← hk]
      rw [hdiv]

/-- Support preservation under Dirichlet convolution: if `α` is supported on `[1, A]` and `β` on `[1, B]`,
then `dirConv α β` is supported on `[1, A * B]`. -/
lemma dirConv_supp {A B : ℝ} {α β : ℕ → ℂ}
    (hα : ∀ d : ℕ, (d = 0 ∨ A < (d : ℝ)) → α d = 0)
    (hβ : ∀ d : ℕ, (d = 0 ∨ B < (d : ℝ)) → β d = 0)
    (hA : 0 ≤ A) (_hB : 0 ≤ B) :
    ∀ d : ℕ, (d = 0 ∨ A * B < (d : ℝ)) → dirConv α β d = 0 := by
  intro d hd
  rcases hd with rfl | hdgt
  · exact dirConv_zero α β
  · unfold dirConv
    refine Finset.sum_eq_zero fun d₁ hd₁ => ?_
    have hdiv := Nat.mem_divisors.1 hd₁
    have hd_eq : (d₁ : ℝ) * ((d / d₁ : ℕ) : ℝ) = (d : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hdiv.1
    by_cases h1 : A < (d₁ : ℝ)
    · rw [hα d₁ (Or.inr h1), zero_mul]
    · push Not at h1
      have h2 : B < ((d / d₁ : ℕ) : ℝ) := by
        by_contra hle
        push Not at hle
        have hprod : (d₁ : ℝ) * ((d / d₁ : ℕ) : ℝ) ≤ A * B :=
          mul_le_mul h1 hle (Nat.cast_nonneg _) hA
        linarith
      rw [hβ (d / d₁) (Or.inr h2), mul_zero]

/-- Divisor bound for Dirichlet convolution of `1`-bounded sequences: `‖(α * β)(d)‖ ≤ τ(d)`. -/
theorem dirConv_norm_le_divisors {α β : ℕ → ℂ}
    (hα : ∀ d, ‖α d‖ ≤ 1) (hβ : ∀ d, ‖β d‖ ≤ 1) (d : ℕ) :
    ‖dirConv α β d‖ ≤ (d.divisors.card : ℝ) := by
  unfold dirConv
  calc ‖∑ d₁ ∈ d.divisors, α d₁ * β (d / d₁)‖
      ≤ ∑ d₁ ∈ d.divisors, ‖α d₁ * β (d / d₁)‖ := norm_sum_le _ _
    _ ≤ ∑ _d₁ ∈ d.divisors, (1 : ℝ) := by
        refine Finset.sum_le_sum fun d₁ _ => ?_
        rw [norm_mul]
        calc ‖α d₁‖ * ‖β (d / d₁)‖ ≤ 1 * 1 :=
              mul_le_mul (hα d₁) (hβ (d / d₁)) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    _ = (d.divisors.card : ℝ) := by simp

/-- A sequence `lam : ℕ → ℂ` is **well-factorable of level `D`** (`D11-level-half/level_half.tex` §1)
if it is supported on `[1, D]` and for every factorization `D = D₁ * D₂` with `D₁, D₂ ≥ 1`,
`lam = α * β` for `1`-bounded sequences `α, β` supported on `[1, D₁]` and `[1, D₂]`. -/
def IsWellFactorable (D : ℝ) (lam : ℕ → ℂ) : Prop :=
  (∀ d : ℕ, (d = 0 ∨ D < (d : ℝ)) → lam d = 0) ∧
  ∀ D₁ D₂ : ℝ, 1 ≤ D₁ → 1 ≤ D₂ → D₁ * D₂ = D →
    ∃ α β : ℕ → ℂ,
      (∀ d, ‖α d‖ ≤ 1) ∧ (∀ d, ‖β d‖ ≤ 1) ∧
      (∀ d : ℕ, (d = 0 ∨ D₁ < (d : ℝ)) → α d = 0) ∧
      (∀ d : ℕ, (d = 0 ∨ D₂ < (d : ℝ)) → β d = 0) ∧
      (∀ d, lam d = dirConv α β d)

/-- Any well-factorable sequence of level `D ≥ 1` satisfies `‖λ(d)‖ ≤ τ(d)`. -/
theorem wf_norm_le_divisors {D : ℝ} (hD : 1 ≤ D) {lam : ℕ → ℂ} (hwf : IsWellFactorable D lam)
    (d : ℕ) : ‖lam d‖ ≤ (d.divisors.card : ℝ) := by
  obtain ⟨α, β, hα, hβ, _, _, heq⟩ := hwf.2 1 D le_rfl hD (one_mul D)
  rw [heq d]
  exact dirConv_norm_le_divisors hα hβ d

/-- **D11 §2 (`thm:wf_bv` Well-Factorable Convolution Extension)**:
If `P ≥ 1`, `4 P² ≤ D`, `w` is `1`-bounded supported on `[1, 2 P]`, and `lam'` is well-factorable
of level `D / (2 P)`, then for every `D₁, D₂ ≥ 1` with `D₁ * D₂ = D`, `dirConv w lam'` factors as
`dirConv α β` with `α` supported on `[1, D₁]`, `β` supported on `[1, D₂]`, and one factor
`1`-bounded while the other is `τ`-bounded (`‖·‖ ≤ τ(d)`). -/
theorem wf_conv_prime_extension {D P : ℝ} (hP : 1 ≤ P) (hDP : 4 * P ^ 2 ≤ D)
    {w lam' : ℕ → ℂ}
    (hw_norm : ∀ d, ‖w d‖ ≤ 1)
    (hw_supp : ∀ d : ℕ, (d = 0 ∨ 2 * P < (d : ℝ)) → w d = 0)
    (hwf : IsWellFactorable (D / (2 * P)) lam') :
    ∀ D₁ D₂ : ℝ, 1 ≤ D₁ → 1 ≤ D₂ → D₁ * D₂ = D →
      ∃ α β : ℕ → ℂ,
        (∀ d : ℕ, (d = 0 ∨ D₁ < (d : ℝ)) → α d = 0) ∧
        (∀ d : ℕ, (d = 0 ∨ D₂ < (d : ℝ)) → β d = 0) ∧
        (∀ d, dirConv w lam' d = dirConv α β d) ∧
        (((∀ d, ‖α d‖ ≤ (d.divisors.card : ℝ)) ∧ (∀ d, ‖β d‖ ≤ 1)) ∨
         ((∀ d, ‖α d‖ ≤ 1) ∧ (∀ d, ‖β d‖ ≤ (d.divisors.card : ℝ)))) := by
  intro D₁ D₂ hD₁ hD₂ hmul
  have h2P_pos : 0 < 2 * P := by linarith
  have hmax : 2 * P ≤ D₁ ∨ 2 * P ≤ D₂ := by
    by_contra hnot
    push Not at hnot
    have hprod : D₁ * D₂ < (2 * P) * (2 * P) :=
      mul_lt_mul'' hnot.1 hnot.2 (by linarith) (by linarith)
    nlinarith
  rcases hmax with h1 | h2
  · -- Absorb w into the first factor α = w * α'
    have hD₁' : 1 ≤ D₁ / (2 * P) := (one_le_div h2P_pos).2 h1
    have hmul' : (D₁ / (2 * P)) * D₂ = D / (2 * P) := by
      rw [← hmul]; ring
    obtain ⟨α', β', hα'_n, hβ'_n, hα'_s, hβ'_s, heq⟩ := hwf.2 (D₁ / (2 * P)) D₂ hD₁' hD₂ hmul'
    refine ⟨dirConv w α', β', ?_, hβ'_s, ?_, Or.inl ⟨?_, hβ'_n⟩⟩
    · have hsupp := dirConv_supp hw_supp hα'_s (by linarith) (by linarith)
      have hprod : (2 * P) * (D₁ / (2 * P)) = D₁ := mul_div_cancel₀ D₁ h2P_pos.ne'
      simpa [hprod] using hsupp
    · intro d
      have h1' : dirConv w lam' d = dirConv w (dirConv α' β') d := by
        show ∑ d₁ ∈ d.divisors, w d₁ * lam' (d / d₁) = ∑ d₁ ∈ d.divisors, w d₁ * dirConv α' β' (d / d₁)
        exact Finset.sum_congr rfl fun d₁ _ => by rw [heq (d / d₁)]
      rw [h1', ← dirConv_assoc]
    · exact dirConv_norm_le_divisors hw_norm hα'_n
  · -- Absorb w into the second factor β = w * β'
    have hD₂' : 1 ≤ D₂ / (2 * P) := (one_le_div h2P_pos).2 h2
    have hmul' : D₁ * (D₂ / (2 * P)) = D / (2 * P) := by
      rw [← hmul]; ring
    obtain ⟨α', β', hα'_n, hβ'_n, hα'_s, hβ'_s, heq⟩ := hwf.2 D₁ (D₂ / (2 * P)) hD₁ hD₂' hmul'
    refine ⟨α', dirConv w β', hα'_s, ?_, ?_, Or.inr ⟨hα'_n, ?_⟩⟩
    · have hsupp := dirConv_supp hw_supp hβ'_s (by linarith) (by linarith)
      have hprod : (2 * P) * (D₂ / (2 * P)) = D₂ := mul_div_cancel₀ D₂ h2P_pos.ne'
      simpa [hprod] using hsupp
    · intro d
      have h1' : dirConv w lam' d = dirConv w (dirConv α' β') d := by
        show ∑ d₁ ∈ d.divisors, w d₁ * lam' (d / d₁) = ∑ d₁ ∈ d.divisors, w d₁ * dirConv α' β' (d / d₁)
        exact Finset.sum_congr rfl fun d₁ _ => by rw [heq (d / d₁)]
      have hcomm : dirConv w α' = dirConv α' w := funext (dirConv_comm w α')
      rw [h1', ← dirConv_assoc, hcomm, dirConv_assoc]
    · exact dirConv_norm_le_divisors hw_norm hβ'_n

/-- `r`-fold Dirichlet convolution power `w^{* r}` (used in `D11` `cor:smooth_shifted`). -/
def dirConvPow (w : ℕ → ℂ) : ℕ → (ℕ → ℂ)
  | 0 => fun d => if d = 1 then 1 else 0
  | r + 1 => dirConv w (dirConvPow w r)

lemma dirConv_unit_left (f : ℕ → ℂ) (d : ℕ) :
    dirConv (fun n => if n = 1 then 1 else 0) f d = if d = 0 then 0 else f d := by
  by_cases hd : d = 0
  · subst hd; simp [dirConv]
  · simp only [hd, ↓reduceIte, dirConv]
    rw [Finset.sum_eq_single 1]
    · simp
    · intro b _ hb; simp [hb]
    · intro h1; exact absurd (Nat.one_mem_divisors.2 hd) h1

/-- Exact splitting of an `(r₁ + r₂)`-fold Dirichlet convolution power:
`w^{* (r₁ + r₂)} = w^{* r₁} * w^{* r₂}` (used to establish well-factorability of `r`-fold
prime convolutions in `cor:smooth_shifted`). -/
theorem dirConvPow_add (w : ℕ → ℂ) (r₁ r₂ : ℕ) (d : ℕ) :
    dirConvPow w (r₁ + r₂) d = dirConv (dirConvPow w r₁) (dirConvPow w r₂) d := by
  induction r₁ generalizing d with
  | zero =>
    simp only [zero_add, dirConvPow]
    rw [dirConv_unit_left]
    by_cases hd : d = 0
    · subst hd
      cases r₂ with
      | zero => simp [dirConvPow]
      | succ k => simp [dirConvPow, dirConv_zero]
    · simp [hd]
  | succ r₁ ih =>
    rw [Nat.succ_add, dirConvPow, dirConvPow, dirConv_assoc]
    show ∑ d₁ ∈ d.divisors, w d₁ * dirConvPow w (r₁ + r₂) (d / d₁) =
      ∑ d₁ ∈ d.divisors, w d₁ * dirConv (dirConvPow w r₁) (dirConvPow w r₂) (d / d₁)
    exact Finset.sum_congr rfl fun d₁ _ => by rw [ih (d / d₁)]

/-! ## 2. Vaughan Decomposition Along Arithmetic Progressions & Coefficient Bounds -/

/-- Vaughan Type I coefficient `c_I(m) = (μ_{≤V} * Λ_{≤U})(m)`. -/
noncomputable def vaughanCI (U V : ℕ) : ArithmeticFunction ℝ :=
  DigitSums.TierCVaughanVDC.truncLe V (moebius : ArithmeticFunction ℝ) *
    DigitSums.TierCVaughanVDC.truncLe U vonMangoldt

/-- Vaughan Type II coefficient `u(m) = ∑_{d ∣ m, d ≤ V} μ(d)`. -/
def vaughanU (V m : ℕ) : ℝ :=
  ∑ d ∈ m.divisors.filter (fun d => d ≤ V), (moebius d : ℝ)

lemma abs_moebius_le_one (n : ℕ) : |(moebius n : ℝ)| ≤ 1 := by
  have h : |(moebius n : ℤ)| ≤ 1 := by
    by_cases hsf : Squarefree n
    · rw [moebius_apply_of_squarefree hsf]; simp
    · rw [moebius_eq_zero_of_not_squarefree hsf]; simp
  exact_mod_cast h

/-- Exact Type I coefficient bound: `|c_I(m)| ≤ log m` for every `m ≥ 1`. -/
theorem vaughan_cI_norm_le_log (U V : ℕ) {m : ℕ} (_hm : 1 ≤ m) :
    |vaughanCI U V m| ≤ Real.log (m : ℝ) := by
  unfold vaughanCI
  rw [ArithmeticFunction.mul_apply]
  calc |∑ x ∈ m.divisorsAntidiagonal,
          DigitSums.TierCVaughanVDC.truncLe V (moebius : ArithmeticFunction ℝ) x.1 *
          DigitSums.TierCVaughanVDC.truncLe U vonMangoldt x.2|
      ≤ ∑ x ∈ m.divisorsAntidiagonal,
          |DigitSums.TierCVaughanVDC.truncLe V (moebius : ArithmeticFunction ℝ) x.1 *
           DigitSums.TierCVaughanVDC.truncLe U vonMangoldt x.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ m.divisorsAntidiagonal, vonMangoldt x.2 := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [abs_mul]
        have h1 : |DigitSums.TierCVaughanVDC.truncLe V (moebius : ArithmeticFunction ℝ) x.1| ≤ 1 := by
          change |if x.1 ≤ V then (moebius x.1 : ℝ) else 0| ≤ 1
          split_ifs
          · exact abs_moebius_le_one x.1
          · simp
        have h2 : |DigitSums.TierCVaughanVDC.truncLe U vonMangoldt x.2| ≤ vonMangoldt x.2 := by
          change |if x.2 ≤ U then vonMangoldt x.2 else 0| ≤ vonMangoldt x.2
          split_ifs
          · rw [abs_of_nonneg vonMangoldt_nonneg]
          · simp [vonMangoldt_nonneg]
        calc |DigitSums.TierCVaughanVDC.truncLe V (moebius : ArithmeticFunction ℝ) x.1| *
              |DigitSums.TierCVaughanVDC.truncLe U vonMangoldt x.2|
            ≤ 1 * vonMangoldt x.2 :=
              mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = vonMangoldt x.2 := one_mul _
    _ = ∑ d ∈ m.divisors, vonMangoldt d :=
        Nat.sum_divisorsAntidiagonal' (fun _ b => vonMangoldt b)
    _ = Real.log (m : ℝ) := vonMangoldt_sum

/-- Exact Type II coefficient bound: `|u(m)| ≤ τ(m)` for every `m`. -/
theorem vaughan_u_norm_le_divisors (V m : ℕ) :
    |vaughanU V m| ≤ (m.divisors.card : ℝ) := by
  unfold vaughanU
  calc |∑ d ∈ m.divisors.filter (fun d => d ≤ V), (moebius d : ℝ)|
      ≤ ∑ d ∈ m.divisors.filter (fun d => d ≤ V), |(moebius d : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ m.divisors.filter (fun d => d ≤ V), (1 : ℝ) :=
        Finset.sum_le_sum fun d _ => abs_moebius_le_one d
    _ = ((m.divisors.filter (fun d => d ≤ V)).card : ℝ) := by simp
    _ ≤ (m.divisors.card : ℝ) := by
        exact_mod_cast Finset.card_filter_le m.divisors (fun d => d ≤ V)

/-- Helper: `vaughanCI U V m = 0` for `m > U * V`. -/
private lemma vaughanCI_eq_zero_of_gt {U V m : ℕ} (hm : U * V < m) :
    vaughanCI U V m = 0 := by
  unfold vaughanCI
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hprod : x.1 * x.2 = m := (Nat.mem_divisorsAntidiagonal.1 hx).1
  change (if x.1 ≤ V then (moebius x.1 : ℝ) else 0) * (if x.2 ≤ U then vonMangoldt x.2 else 0) = 0
  by_cases h1 : x.1 ≤ V
  · have h2 : ¬ x.2 ≤ U := by
      intro h2
      have := Nat.mul_le_mul h1 h2
      nlinarith
    simp [h2]
  · simp [h1]

/-- Helper: for `V ≥ 1`, `(μ_{>V} * ζ)(m) = if V < m then -vaughanU V m else 0`. -/
private lemma truncGt_moebius_mul_zeta {V : ℕ} (hV : 1 ≤ V) (m : ℕ) :
    (DigitSums.TierCVaughanVDC.truncGt V (moebius : ArithmeticFunction ℝ) *
      (zeta : ArithmeticFunction ℝ)) m =
    if V < m then -vaughanU V m else 0 := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  by_cases hlt : V < m
  · simp only [hlt, ↓reduceIte]
    have hm_ne_one : m ≠ 1 := by omega
    have hμζ_fn : (moebius : ArithmeticFunction ℝ) * (zeta : ArithmeticFunction ℝ) = 1 := by
      ext k
      have hz := congrArg (fun f : ArithmeticFunction ℤ => f k) moebius_mul_coe_zeta
      simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.one_apply] at hz
      simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.intCoe_apply,
        ArithmeticFunction.natCoe_apply, ArithmeticFunction.one_apply]
      exact_mod_cast hz
    have hμζ : ((moebius : ArithmeticFunction ℝ) * (zeta : ArithmeticFunction ℝ)) m = 0 := by
      rw [hμζ_fn, ArithmeticFunction.one_apply]
      simp [hm_ne_one]
    have hsplit : (DigitSums.TierCVaughanVDC.truncLe V (moebius : ArithmeticFunction ℝ) *
        (zeta : ArithmeticFunction ℝ)) m +
      (DigitSums.TierCVaughanVDC.truncGt V (moebius : ArithmeticFunction ℝ) *
        (zeta : ArithmeticFunction ℝ)) m = 0 := by
      change (DigitSums.TierCVaughanVDC.truncLe V (moebius : ArithmeticFunction ℝ) *
          (zeta : ArithmeticFunction ℝ) +
        DigitSums.TierCVaughanVDC.truncGt V (moebius : ArithmeticFunction ℝ) *
          (zeta : ArithmeticFunction ℝ)) m = 0
      rw [← add_mul, DigitSums.TierCVaughanVDC.truncLe_add_truncGt, hμζ]
    have hle_eq : (DigitSums.TierCVaughanVDC.truncLe V (moebius : ArithmeticFunction ℝ) *
        (zeta : ArithmeticFunction ℝ)) m = vaughanU V m := by
      rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b =>
        DigitSums.TierCVaughanVDC.truncLe V (moebius : ArithmeticFunction ℝ) a *
        (zeta : ArithmeticFunction ℝ) b)]
      unfold vaughanU
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_div := (Nat.mem_divisors.1 hd).1
      have hmd_ne : m / d ≠ 0 := Nat.div_ne_zero_iff.2 ⟨by
        rintro rfl; exact hm0 (zero_dvd_iff.1 hd_div),
        Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd_div⟩
      change (if d ≤ V then (moebius d : ℝ) else 0) * ((zeta (m / d) : ℕ) : ℝ) =
        if d ≤ V then (moebius d : ℝ) else 0
      simp [ArithmeticFunction.zeta_apply, hmd_ne]
    linarith
  · simp only [hlt, ↓reduceIte]
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx1_le : x.1 ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0)
      ⟨x.2, (Nat.mem_divisorsAntidiagonal.1 hx).1.symm⟩
    have hnot : ¬ V < x.1 := by omega
    change (if V < x.1 then (moebius x.1 : ℝ) else 0) * ((zeta x.2 : ℕ) : ℝ) = 0
    simp [hnot]

/-- General double-sum reindexing for Dirichlet convolution over `n ∈ Ioc U X` with `n ≡ a (mod d)`. -/
private lemma sum_ap_dirConv {X U d a : ℕ} (f g : ArithmeticFunction ℝ) (F : ℕ → ℂ) :
    ∑ n ∈ (Finset.Ioc U X).filter (fun n => n % d = a % d), ((f * g) n : ℂ) * F n =
      ∑ m ∈ Finset.Icc 1 X, (f m : ℂ) *
        ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k => U < m * k ∧ (m * k) % d = a % d),
          (g k : ℂ) * F (m * k) := by
  have h1 : ∀ n ∈ (Finset.Ioc U X).filter (fun n => n % d = a % d),
      ((f * g) n : ℂ) * F n =
        ∑ x ∈ n.divisorsAntidiagonal, (f x.1 : ℂ) * ((g x.2 : ℂ) * F (x.1 * x.2)) := by
    intro n _
    rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Nat.mem_divisorsAntidiagonal.1 hx).1, Complex.ofReal_mul, mul_assoc]
  rw [Finset.sum_congr rfl h1]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun p : Σ _ : ℕ, ℕ × ℕ => (⟨p.2.1, p.2.2⟩ : Σ _ : ℕ, ℕ))
    (fun q : Σ _ : ℕ, ℕ => (⟨q.1 * q.2, (q.1, q.2)⟩ : Σ _ : ℕ, ℕ × ℕ)) ?_ ?_ ?_ ?_ ?_
  · intro ⟨n, ⟨m, k⟩⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Ioc, Nat.mem_divisorsAntidiagonal,
      Finset.mem_Icc] at hp ⊢
    obtain ⟨⟨⟨hnU, hnX⟩, hmod⟩, ⟨hmk, hn0⟩⟩ := hp
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (by rintro rfl; simp at hmk; exact hn0 hmk.symm)
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; simp at hmk; exact hn0 hmk.symm)
    have hmX : m ≤ X := le_trans (Nat.le_mul_of_pos_right m hk1) (hmk.le.trans hnX)
    have hkX : k ≤ X / m := (Nat.le_div_iff_mul_le hm1).2 (by rw [mul_comm, hmk]; exact hnX)
    exact ⟨⟨hm1, hmX⟩, ⟨hk1, hkX⟩, by rwa [hmk], by rwa [hmk]⟩
  · intro ⟨m, k⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc,
      Nat.mem_divisorsAntidiagonal] at hq ⊢
    obtain ⟨⟨hm1, _⟩, ⟨⟨hk1, hkX⟩, hU, hmod⟩⟩ := hq
    have hmkX : m * k ≤ X := by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hm1).1 hkX
    have hmk0 : m * k ≠ 0 := by positivity
    exact ⟨⟨⟨hU, hmkX⟩, hmod⟩, ⟨trivial, hmk0⟩⟩
  · intro ⟨n, ⟨m, k⟩⟩ hp
    simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hp
    ext
    · exact hp.2.1
    · rfl
  · intro ⟨m, k⟩ _; rfl
  · intro _ _; rfl

/-- **Vaughan Decomposition Along Arithmetic Progressions** (wiring `TierCVaughanVDC.vaughan_pointwise_gt`):
For any `X U V d a : ℕ` (`1 ≤ V`) and `F : ℕ → ℂ`:
`∑_{n ∈ (U, X], n ≡ a (mod d)} Λ(n) F(n)` decomposes identically into the two Type I sums
(bounded by `m ≤ V` and `m ≤ U V`) minus the Type II bilinear sum over `m > V, k > U, m k ≤ X`. -/
theorem vaughan_ap_decomposition {X U V d a : ℕ} (hV : 1 ≤ V) (F : ℕ → ℂ) :
    ∑ n ∈ (Finset.Ioc U X).filter (fun n => n % d = a % d), (vonMangoldt n : ℂ) * F n =
      (∑ m ∈ Finset.Icc 1 V, ((moebius m : ℝ) : ℂ) *
        ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k => U < m * k ∧ (m * k) % d = a % d),
          ((Real.log (k : ℝ) : ℝ) : ℂ) * F (m * k)) -
      (∑ m ∈ Finset.Icc 1 (U * V), ((vaughanCI U V m : ℝ) : ℂ) *
        ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k => U < m * k ∧ (m * k) % d = a % d),
          F (m * k)) -
      (∑ m ∈ Finset.Icc (V + 1) X, ((vaughanU V m : ℝ) : ℂ) *
        ∑ k ∈ (Finset.Ioc U (X / m)).filter (fun k => (m * k) % d = a % d),
          (vonMangoldt k : ℂ) * F (m * k)) := by
  let S := (Finset.Ioc U X).filter (fun n => n % d = a % d)
  -- Apply TierCVaughanVDC.vaughan_pointwise_gt on every n ∈ S
  have hpt : ∑ n ∈ S, (vonMangoldt n : ℂ) * F n =
      (∑ n ∈ S, (((DigitSums.TierCVaughanVDC.truncLe V (moebius : ArithmeticFunction ℝ) *
          ArithmeticFunction.log) n : ℝ) : ℂ) * F n) -
      (∑ n ∈ S, (((vaughanCI U V * (zeta : ArithmeticFunction ℝ)) n : ℝ) : ℂ) * F n) +
      (∑ n ∈ S, ((((DigitSums.TierCVaughanVDC.truncGt V (moebius : ArithmeticFunction ℝ) *
          (zeta : ArithmeticFunction ℝ)) *
          DigitSums.TierCVaughanVDC.truncGt U vonMangoldt) n : ℝ) : ℂ) * F n) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnU : U < n := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hn).1).1
    have hvp := DigitSums.TierCVaughanVDC.vaughan_pointwise_gt (V := V) hnU
    have hcomm : ((DigitSums.TierCVaughanVDC.truncGt V (moebius : ArithmeticFunction ℝ) *
        DigitSums.TierCVaughanVDC.truncGt U vonMangoldt) * (zeta : ArithmeticFunction ℝ)) =
        (DigitSums.TierCVaughanVDC.truncGt V (moebius : ArithmeticFunction ℝ) *
          (zeta : ArithmeticFunction ℝ)) * DigitSums.TierCVaughanVDC.truncGt U vonMangoldt := by
      rw [mul_right_comm]
    rw [hcomm] at hvp
    change (vonMangoldt n : ℂ) * F n = _
    rw [hvp]
    unfold vaughanCI
    push_cast; ring
  rw [hpt]
  -- Rewrite Term 1
  have hT1 : ∑ n ∈ S, (((DigitSums.TierCVaughanVDC.truncLe V (moebius : ArithmeticFunction ℝ) *
        ArithmeticFunction.log) n : ℝ) : ℂ) * F n =
      ∑ m ∈ Finset.Icc 1 V, ((moebius m : ℝ) : ℂ) *
        ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k => U < m * k ∧ (m * k) % d = a % d),
          ((Real.log (k : ℝ) : ℝ) : ℂ) * F (m * k) := by
    rw [sum_ap_dirConv]
    refine Finset.sum_bij_ne_zero (fun m _ _ => m) ?_ ?_ ?_ ?_
    · intro m hm hne
      have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
      have hmV : m ≤ V := by
        by_contra hnot
        apply hne
        change ((if m ≤ V then (moebius m : ℝ) else 0 : ℝ) : ℂ) * _ = 0
        simp [hnot]
      exact Finset.mem_Icc.2 ⟨hm1, hmV⟩
    · intro _ _ _ _ _ _ h; exact h
    · intro m hm hne
      have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
      have hmV : m ≤ V := (Finset.mem_Icc.1 hm).2
      have hmX : m ≤ X := by
        by_contra hnot
        apply hne
        have hdiv0 : X / m = 0 := Nat.div_eq_of_lt (by omega)
        simp [hdiv0]
      refine ⟨m, Finset.mem_Icc.2 ⟨hm1, hmX⟩, ?_, rfl⟩
      simpa [DigitSums.TierCVaughanVDC.truncLe, hmV, ArithmeticFunction.log_apply] using hne
    · intro m hm hne
      have hmV : m ≤ V := by
        by_contra hnot
        apply hne
        change ((if m ≤ V then (moebius m : ℝ) else 0 : ℝ) : ℂ) * _ = 0
        simp [hnot]
      change ((if m ≤ V then (moebius m : ℝ) else 0 : ℝ) : ℂ) * _ = _
      simp only [hmV, ↓reduceIte, ArithmeticFunction.log_apply]
  -- Rewrite Term 2
  have hT2 : ∑ n ∈ S, (((vaughanCI U V * (zeta : ArithmeticFunction ℝ)) n : ℝ) : ℂ) * F n =
      ∑ m ∈ Finset.Icc 1 (U * V), ((vaughanCI U V m : ℝ) : ℂ) *
        ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k => U < m * k ∧ (m * k) % d = a % d),
          F (m * k) := by
    rw [sum_ap_dirConv]
    refine Finset.sum_bij_ne_zero (fun m _ _ => m) ?_ ?_ ?_ ?_
    · intro m hm hne
      have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
      have hmUV : m ≤ U * V := by
        by_contra hnot
        apply hne
        rw [vaughanCI_eq_zero_of_gt (by omega)]; simp
      exact Finset.mem_Icc.2 ⟨hm1, hmUV⟩
    · intro _ _ _ _ _ _ h; exact h
    · intro m hm hne
      have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
      have hmX : m ≤ X := by
        by_contra hnot
        apply hne
        have hdiv0 : X / m = 0 := Nat.div_eq_of_lt (by omega)
        simp [hdiv0]
      refine ⟨m, Finset.mem_Icc.2 ⟨hm1, hmX⟩, ?_, rfl⟩
      have hinner : ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k => U < m * k ∧ (m * k) % d = a % d),
          (((zeta : ArithmeticFunction ℝ) k : ℝ) : ℂ) * F (m * k) =
          ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k => U < m * k ∧ (m * k) % d = a % d), F (m * k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).1
        simp [ArithmeticFunction.zeta_apply, show k ≠ 0 by omega]
      rw [hinner]
      exact hne
    · intro m _ _
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).1
      simp [ArithmeticFunction.zeta_apply, show k ≠ 0 by omega]
  -- Rewrite Term 3
  have hT3 : ∑ n ∈ S, ((((DigitSums.TierCVaughanVDC.truncGt V (moebius : ArithmeticFunction ℝ) *
          (zeta : ArithmeticFunction ℝ)) *
          DigitSums.TierCVaughanVDC.truncGt U vonMangoldt) n : ℝ) : ℂ) * F n =
      -(∑ m ∈ Finset.Icc (V + 1) X, ((vaughanU V m : ℝ) : ℂ) *
        ∑ k ∈ (Finset.Ioc U (X / m)).filter (fun k => (m * k) % d = a % d),
          (vonMangoldt k : ℂ) * F (m * k)) := by
    rw [sum_ap_dirConv, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij_ne_zero (fun m _ _ => m) ?_ ?_ ?_ ?_
    · intro m hm hne
      have hmX : m ≤ X := (Finset.mem_Icc.1 hm).2
      have hmV : V < m := by
        by_contra hnot
        apply hne
        rw [truncGt_moebius_mul_zeta hV m]; simp [hnot]
      exact Finset.mem_Icc.2 ⟨by omega, hmX⟩
    · intro _ _ _ _ _ _ h; exact h
    · intro m hm hne
      have hmV : V < m := by have := (Finset.mem_Icc.1 hm).1; omega
      have hm1 : 1 ≤ m := by omega
      have hmX : m ≤ X := (Finset.mem_Icc.1 hm).2
      refine ⟨m, Finset.mem_Icc.2 ⟨hm1, hmX⟩, ?_, rfl⟩
      rw [truncGt_moebius_mul_zeta hV m]
      simp only [hmV, ↓reduceIte, Complex.ofReal_neg, neg_mul]
      intro h0
      apply hne
      have hinner : ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k => U < m * k ∧ (m * k) % d = a % d),
          ((DigitSums.TierCVaughanVDC.truncGt U vonMangoldt k : ℝ) : ℂ) * F (m * k) =
          ∑ k ∈ (Finset.Ioc U (X / m)).filter (fun k => (m * k) % d = a % d),
            (vonMangoldt k : ℂ) * F (m * k) := by
        refine Finset.sum_bij_ne_zero (fun k _ _ => k) ?_ ?_ ?_ ?_
        · intro k hk hkne
          have hkU : U < k := by
            by_contra hnot
            apply hkne
            change ((if U < k then vonMangoldt k else 0 : ℝ) : ℂ) * _ = 0
            simp [hnot]
          exact Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨hkU, (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).2⟩,
            (Finset.mem_filter.1 hk).2.2⟩
        · intro _ _ _ _ _ _ h; exact h
        · intro k hk hkne
          have hkU : U < k := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hk).1).1
          have hkX : k ≤ X / m := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hk).1).2
          have hmkU : U < m * k := lt_of_lt_of_le hkU (Nat.le_mul_of_pos_left k hm1)
          refine ⟨k, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hkX⟩, hmkU,
            (Finset.mem_filter.1 hk).2⟩, ?_, rfl⟩
          change ((if U < k then vonMangoldt k else 0 : ℝ) : ℂ) * _ ≠ 0
          simpa [hkU] using hkne
        · intro k _ hkne
          have hkU : U < k := by
            by_contra hnot
            apply hkne
            change ((if U < k then vonMangoldt k else 0 : ℝ) : ℂ) * _ = 0
            simp [hnot]
          change ((if U < k then vonMangoldt k else 0 : ℝ) : ℂ) * _ = _
          simp [hkU]
      rw [hinner] at h0
      exact h0
    · intro m hm hne
      have hmV : V < m := by
        by_contra hnot
        apply hne
        rw [truncGt_moebius_mul_zeta hV m]; simp [hnot]
      have hm1 : 1 ≤ m := by omega
      rw [truncGt_moebius_mul_zeta hV m]
      simp only [hmV, ↓reduceIte, Complex.ofReal_neg, neg_mul]
      congr 2
      refine Finset.sum_bij_ne_zero (fun k _ _ => k) ?_ ?_ ?_ ?_
      · intro k hk hkne
        have hkU : U < k := by
          by_contra hnot
          apply hkne
          change ((if U < k then vonMangoldt k else 0 : ℝ) : ℂ) * _ = 0
          simp [hnot]
        exact Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨hkU, (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).2⟩,
          (Finset.mem_filter.1 hk).2.2⟩
      · intro _ _ _ _ _ _ h; exact h
      · intro k hk hkne
        have hkU : U < k := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hk).1).1
        have hkX : k ≤ X / m := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hk).1).2
        have hmkU : U < m * k := lt_of_lt_of_le hkU (Nat.le_mul_of_pos_left k hm1)
        refine ⟨k, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hkX⟩, hmkU,
          (Finset.mem_filter.1 hk).2⟩, ?_, rfl⟩
        change ((if U < k then vonMangoldt k else 0 : ℝ) : ℂ) * _ ≠ 0
        simpa [hkU] using hkne
      · intro k _ hkne
        have hkU : U < k := by
          by_contra hnot
          apply hkne
          change ((if U < k then vonMangoldt k else 0 : ℝ) : ℂ) * _ = 0
          simp [hnot]
        change ((if U < k then vonMangoldt k else 0 : ℝ) : ℂ) * _ = _
        simp [hkU]
  rw [hT1, hT2, hT3]
  ring

/-! ## 3. Type I Congruence Reduction & Cauchy–Schwarz Assembly from `TI(θ₀)` -/

private lemma modEq_mul_left_cancel {g a b m : ℕ} (hg : 0 < g)
    (h : g * a ≡ g * b [MOD g * m]) : a ≡ b [MOD m] := by
  change a % m = b % m
  have h' : g * a % (g * m) = g * b % (g * m) := h
  rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h'
  exact Nat.eq_of_mul_eq_mul_left hg h'

/-- **Type I Congruence Reduction (`D11` §2)**:
For `m ≥ 1`, `d ≥ 1`, `a : ℕ`, if `gcd(m, d) ∣ a`, then there exists `r₀ : ℕ` such that
`m ∣ n ∧ n ≡ a (mod d)` is equivalent to the single congruence `n ≡ r₀ (mod lcm(m, d))`. -/
theorem typeI_ap_single_class {m d a : ℕ} (hm : 1 ≤ m) (_hd : 1 ≤ d)
    (hg : Nat.gcd m d ∣ a) :
    ∃ r₀ : ℕ, ∀ n : ℕ, (m ∣ n ∧ n % d = a % d) ↔ n % Nat.lcm m d = r₀ % Nat.lcm m d := by
  set g := Nat.gcd m d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d (by omega)
  have hgm : g ∣ m := Nat.gcd_dvd_left m d
  have hgd : g ∣ d := Nat.gcd_dvd_right m d
  set m' := m / g
  set d' := d / g
  set a' := a / g
  have hcop : Nat.Coprime m' d' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hm_eq : m = g * m' := (Nat.mul_div_cancel' hgm).symm
  have hd_eq : d = g * d' := (Nat.mul_div_cancel' hgd).symm
  have ha_eq : a = g * a' := (Nat.mul_div_cancel' hg).symm
  have hlcm_eq : Nat.lcm m d = g * (m' * d') := by
    have hmul : g * Nat.lcm m d = m * d := Nat.gcd_mul_lcm m d
    have hmul2 : g * (g * (m' * d')) = m * d := by
      calc g * (g * (m' * d')) = (g * m') * (g * d') := by ring
        _ = m * d := by rw [← hm_eq, ← hd_eq]
    exact Nat.eq_of_mul_eq_mul_left hg_pos (hmul.trans hmul2.symm)
  let cr := Nat.chineseRemainder hcop 0 a'
  refine ⟨g * cr.1, fun n => ?_⟩
  have hcr_m : cr.1 ≡ 0 [MOD m'] := cr.2.1
  have hcr_d : cr.1 ≡ a' [MOD d'] := cr.2.2
  change (m ∣ n ∧ n ≡ a [MOD d]) ↔ n ≡ g * cr.1 [MOD Nat.lcm m d]
  constructor
  · rintro ⟨hmn, hnad⟩
    have hgn : g ∣ n := dvd_trans hgm hmn
    set n' := n / g
    have hn_eq : n = g * n' := (Nat.mul_div_cancel' hgn).symm
    have hn'_m : n' ≡ cr.1 [MOD m'] := by
      have hm'n' : m' ∣ n' := by
        rw [hm_eq, hn_eq] at hmn
        exact (Nat.mul_dvd_mul_iff_left hg_pos).1 hmn
      have h0 : n' ≡ 0 [MOD m'] := Nat.modEq_zero_iff_dvd.2 hm'n'
      exact h0.trans hcr_m.symm
    have hn'_d : n' ≡ cr.1 [MOD d'] := by
      rw [hn_eq, ha_eq, hd_eq] at hnad
      have h1 : n' ≡ a' [MOD d'] := modEq_mul_left_cancel hg_pos hnad
      exact h1.trans hcr_d.symm
    have hn'_md : n' ≡ cr.1 [MOD m' * d'] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨hn'_m, hn'_d⟩
    rw [hn_eq, hlcm_eq]
    exact Nat.ModEq.mul_left' g hn'_md
  · intro hnlcm
    rw [hlcm_eq] at hnlcm
    have hgn : g ∣ n := by
      have hmodg : n ≡ g * cr.1 [MOD g] := hnlcm.of_dvd (dvd_mul_right g (m' * d'))
      have h0 : g * cr.1 ≡ 0 [MOD g] := Nat.modEq_zero_iff_dvd.2 (dvd_mul_right g cr.1)
      exact Nat.modEq_zero_iff_dvd.1 (hmodg.trans h0)
    set n' := n / g
    have hn_eq : n = g * n' := (Nat.mul_div_cancel' hgn).symm
    rw [hn_eq] at hnlcm
    have hn'_md : n' ≡ cr.1 [MOD m' * d'] :=
      modEq_mul_left_cancel hg_pos hnlcm
    have ⟨hn'_m, hn'_d⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hcop).2 hn'_md
    refine ⟨?_, ?_⟩
    · rw [hm_eq, hn_eq]
      exact mul_dvd_mul_left g (Nat.modEq_zero_iff_dvd.1 (hn'_m.trans hcr_m))
    · rw [hn_eq, ha_eq, hd_eq]
      exact Nat.ModEq.mul_left' g (hn'_d.trans hcr_d)

/-- Empty-class criterion: if `¬ gcd(m, d) ∣ a`, then no `n` satisfies `m ∣ n ∧ n % d = a % d`. -/
theorem typeI_ap_empty_of_not_dvd {m d a : ℕ} (hnot : ¬ Nat.gcd m d ∣ a) (n : ℕ) :
    ¬ (m ∣ n ∧ n % d = a % d) := by
  rintro ⟨hmn, hmod⟩
  apply hnot
  have hgn : Nat.gcd m d ∣ n := dvd_trans (Nat.gcd_dvd_left m d) hmn
  have hgd : Nat.gcd m d ∣ d := Nat.gcd_dvd_right m d
  have hna : n ≡ a [MOD Nat.gcd m d] := Nat.ModEq.of_dvd hgd hmod
  exact Nat.modEq_zero_iff_dvd.1 (hna.symm.trans (Nat.modEq_zero_iff_dvd.2 hgn))

/-- **Cauchy–Schwarz Assembly from `TI(θ₀)` (`D11` §2)**:
Given an `L¹` Type I bound `∑_{q ∈ Q} E(q) ≤ E_TI` and trivial per-modulus bounds `0 ≤ E(q) ≤ B(q)`,
any nonnegatively weighted sum satisfies `∑ w(q) E(q) ≤ √(∑ w(q)² B(q)) · √E_TI`. -/
theorem typeI_cs_bound {Q : Finset ℕ} {w E B : ℕ → ℝ} {E_TI : ℝ}
    (hw : ∀ q ∈ Q, 0 ≤ w q)
    (hE0 : ∀ q ∈ Q, 0 ≤ E q)
    (hEB : ∀ q ∈ Q, E q ≤ B q)
    (hTI : ∑ q ∈ Q, E q ≤ E_TI) :
    ∑ q ∈ Q, w q * E q ≤
      Real.sqrt (∑ q ∈ Q, (w q) ^ 2 * B q) * Real.sqrt E_TI := by
  have hsum_nonneg : 0 ≤ ∑ q ∈ Q, w q * E q :=
    Finset.sum_nonneg fun q hq => mul_nonneg (hw q hq) (hE0 q hq)
  have hE_TI_nonneg : 0 ≤ E_TI :=
    (Finset.sum_nonneg hE0).trans hTI
  have hB_nonneg : 0 ≤ ∑ q ∈ Q, (w q) ^ 2 * B q :=
    Finset.sum_nonneg fun q hq => mul_nonneg (sq_nonneg _) ((hE0 q hq).trans (hEB q hq))
  have hcs : (∑ q ∈ Q, w q * E q) ^ 2 ≤ (∑ q ∈ Q, (w q) ^ 2 * E q) * (∑ q ∈ Q, E q) := by
    have hrew : ∑ q ∈ Q, w q * E q = ∑ q ∈ Q, (w q * Real.sqrt (E q)) * Real.sqrt (E q) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [mul_assoc, Real.mul_self_sqrt (hE0 q hq)]
    rw [hrew]
    calc (∑ q ∈ Q, (w q * Real.sqrt (E q)) * Real.sqrt (E q)) ^ 2
        ≤ (∑ q ∈ Q, (w q * Real.sqrt (E q)) ^ 2) * (∑ q ∈ Q, (Real.sqrt (E q)) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Q (fun q => w q * Real.sqrt (E q)) (fun q => Real.sqrt (E q))
      _ = (∑ q ∈ Q, (w q) ^ 2 * E q) * (∑ q ∈ Q, E q) := by
          congr 1
          · refine Finset.sum_congr rfl fun q hq => ?_
            rw [mul_pow, Real.sq_sqrt (hE0 q hq)]
          · refine Finset.sum_congr rfl fun q hq => Real.sq_sqrt (hE0 q hq)
  have hsq : (∑ q ∈ Q, w q * E q) ^ 2 ≤ (∑ q ∈ Q, (w q) ^ 2 * B q) * E_TI := by
    refine hcs.trans ?_
    exact mul_le_mul
      (Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (hEB q hq) (sq_nonneg _))
      hTI (Finset.sum_nonneg hE0) hB_nonneg
  rw [← Real.sqrt_mul hB_nonneg]
  exact Real.le_sqrt_of_sq_le hsq

/-! ## 4. Type II Hyperbola Decoupling & Master `thm:wf_bv` Assembly -/

/-- **Type II Arithmetic-Progression Hyperbola Decoupling**
(wiring `TierCHyperbolaWeyl.hyperbola_partition_decouple_bound`):
Decouples `m * k ≤ X, m * k ≡ a (mod d)` over `m ∈ [M 0, M R)` into `R` rectangular boxes
`[M r, M (r + 1)) × [1, X / M r]` with explicit boundary-strip error. -/
theorem typeII_dyadic_hyperbola_bound {R X d a : ℕ} (M : ℕ → ℕ)
    (hM₀ : 1 ≤ M 0) (hmono : ∀ r < R, M r ≤ M (r + 1))
    (u v F : ℕ → ℂ) (hF : ∀ n, ‖F n‖ ≤ 1) :
    ‖(∑ m ∈ Finset.Ico (M 0) (M R), ∑ k ∈ Finset.Icc 1 (X / m),
        u m * v k * (if (m * k) % d = a % d then F (m * k) else 0)) -
     (∑ r ∈ Finset.range R, ∑ m ∈ Finset.Ico (M r) (M (r + 1)),
        ∑ k ∈ Finset.Icc 1 (X / M r),
          u m * v k * (if (m * k) % d = a % d then F (m * k) else 0))‖ ≤
      ∑ r ∈ Finset.range R,
        (∑ m ∈ Finset.Ico (M r) (M (r + 1)), ‖u m‖) *
          (∑ k ∈ Finset.Ioc (X / M (r + 1)) (X / M r), ‖v k‖) := by
  refine DigitSums.TierCHyperbolaWeyl.hyperbola_partition_decouple_bound M hM₀ hmono u v
    (fun m k => if (m * k) % d = a % d then F (m * k) else 0) (fun m k => ?_)
  split_ifs
  · exact hF (m * k)
  · simp

/-- **Master D11 `thm:wf_bv` Deduction Assembly**:
Combines `vaughan_ap_decomposition` (from `TierCVaughanVDC`), `vaughan_u_norm_le_divisors`,
and `typeII_dyadic_hyperbola_bound` (from `TierCHyperbolaWeyl`) to reduce the well-factorable
Bombieri–Vinogradov sum `∑_{d ∈ Dset} λ(d) ∑_{n ≤ X, n ≡ a (mod d)} Λ(n) F(n)` to:
small-`n` (`n ≤ U`), Type I (`log` and `c_I`), decoupled rectangular Type II boxes, and the
explicit hyperbolic boundary-strip error. -/
theorem thm_wf_bv_deduction {Dset : Finset ℕ} {lam F : ℕ → ℂ}
    {X U V R a : ℕ} (hV : 1 ≤ V) (hUX : U ≤ X)
    (M : ℕ → ℕ) (hM₀ : M 0 = V + 1) (hMR : M R = X + 1)
    (hmono : ∀ r < R, M r ≤ M (r + 1))
    (hF : ∀ n, ‖F n‖ ≤ 1)
    {E_small E_I1 E_I2 E_II : ℝ}
    (hSmall : ‖∑ d ∈ Dset, lam d *
      ∑ n ∈ (Finset.Icc 1 U).filter (fun n => n % d = a % d), (vonMangoldt n : ℂ) * F n‖ ≤ E_small)
    (hTypeI_log : ‖∑ d ∈ Dset, lam d *
      ∑ m ∈ Finset.Icc 1 V, ((moebius m : ℝ) : ℂ) *
        ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k => U < m * k ∧ (m * k) % d = a % d),
          ((Real.log (k : ℝ) : ℝ) : ℂ) * F (m * k)‖ ≤ E_I1)
    (hTypeI_c : ‖∑ d ∈ Dset, lam d *
      ∑ m ∈ Finset.Icc 1 (U * V), ((vaughanCI U V m : ℝ) : ℂ) *
        ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k => U < m * k ∧ (m * k) % d = a % d),
          F (m * k)‖ ≤ E_I2)
    (hTypeII_box : ‖∑ d ∈ Dset, lam d *
      ∑ r ∈ Finset.range R, ∑ m ∈ Finset.Ico (M r) (M (r + 1)),
        ∑ k ∈ Finset.Icc 1 (X / M r),
          ((vaughanU V m : ℝ) : ℂ) * (if U < k then (vonMangoldt k : ℂ) else 0) *
            (if (m * k) % d = a % d then F (m * k) else 0)‖ ≤ E_II) :
    ‖∑ d ∈ Dset, lam d *
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % d = a % d), (vonMangoldt n : ℂ) * F n‖ ≤
      E_small + E_I1 + E_I2 + E_II +
        (∑ d ∈ Dset, ‖lam d‖) *
          ∑ r ∈ Finset.range R,
            (∑ m ∈ Finset.Ico (M r) (M (r + 1)), (m.divisors.card : ℝ)) *
              (∑ k ∈ Finset.Ioc (X / M (r + 1)) (X / M r), if U < k then vonMangoldt k else 0) := by
  let S_small (d : ℕ) : ℂ :=
    ∑ n ∈ (Finset.Icc 1 U).filter (fun n => n % d = a % d), (vonMangoldt n : ℂ) * F n
  let S_I1 (d : ℕ) : ℂ :=
    ∑ m ∈ Finset.Icc 1 V, ((moebius m : ℝ) : ℂ) *
      ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k => U < m * k ∧ (m * k) % d = a % d),
        ((Real.log (k : ℝ) : ℝ) : ℂ) * F (m * k)
  let S_I2 (d : ℕ) : ℂ :=
    ∑ m ∈ Finset.Icc 1 (U * V), ((vaughanCI U V m : ℝ) : ℂ) *
      ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k => U < m * k ∧ (m * k) % d = a % d), F (m * k)
  let v_cut (k : ℕ) : ℂ := if U < k then (vonMangoldt k : ℂ) else 0
  let S_II_hyp (d : ℕ) : ℂ :=
    ∑ m ∈ Finset.Ico (M 0) (M R), ∑ k ∈ Finset.Icc 1 (X / m),
      ((vaughanU V m : ℝ) : ℂ) * v_cut k * (if (m * k) % d = a % d then F (m * k) else 0)
  let S_II_box (d : ℕ) : ℂ :=
    ∑ r ∈ Finset.range R, ∑ m ∈ Finset.Ico (M r) (M (r + 1)),
      ∑ k ∈ Finset.Icc 1 (X / M r),
        ((vaughanU V m : ℝ) : ℂ) * v_cut k * (if (m * k) % d = a % d then F (m * k) else 0)
  -- Identify the Type II sum from vaughan_ap_decomposition with S_II_hyp d
  have hII_eq : ∀ d : ℕ,
      ∑ m ∈ Finset.Icc (V + 1) X, ((vaughanU V m : ℝ) : ℂ) *
        ∑ k ∈ (Finset.Ioc U (X / m)).filter (fun k => (m * k) % d = a % d),
          (vonMangoldt k : ℂ) * F (m * k) = S_II_hyp d := by
    intro d
    dsimp only [S_II_hyp]
    have hIcc : Finset.Ico (M 0) (M R) = Finset.Icc (V + 1) X := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hIcc]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    rw [Finset.sum_filter]
    symm
    refine Finset.sum_bij_ne_zero (fun k _ _ => k) ?_ ?_ ?_ ?_
    · intro k hk hkne
      have hkU : U < k := by
        by_contra hnot
        apply hkne
        simp [v_cut, hnot]
      exact Finset.mem_Ioc.2 ⟨hkU, (Finset.mem_Icc.1 hk).2⟩
    · intro _ _ _ _ _ _ h; exact h
    · intro k hk hkne
      have hkU : U < k := (Finset.mem_Ioc.1 hk).1
      have hkX : k ≤ X / m := (Finset.mem_Ioc.1 hk).2
      refine ⟨k, Finset.mem_Icc.2 ⟨by omega, hkX⟩, ?_, rfl⟩
      simp only [v_cut, hkU, ↓reduceIte]
      split_ifs with hmod
      · rw [mul_assoc]
        simpa [hmod] using hkne
      · simp [hmod] at hkne
    · intro k _ hkne
      have hkU : U < k := by
        by_contra hnot
        apply hkne
        simp [v_cut, hnot]
      simp only [v_cut, hkU, ↓reduceIte]
      split_ifs <;> ring
  -- Split Icc 1 X into Icc 1 U and Ioc U X
  have hsplit : ∀ d : ℕ,
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % d = a % d), (vonMangoldt n : ℂ) * F n =
        S_small d + S_I1 d - S_I2 d - S_II_box d - (S_II_hyp d - S_II_box d) := by
    intro d
    have hset : (Finset.Icc 1 X).filter (fun n => n % d = a % d) =
        (Finset.Icc 1 U).filter (fun n => n % d = a % d) ∪
        (Finset.Ioc U X).filter (fun n => n % d = a % d) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hmod⟩
        by_cases h : n ≤ U
        · exact Or.inl ⟨⟨h1, h⟩, hmod⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hmod⟩
      · rintro (⟨⟨h1, h2⟩, hmod⟩ | ⟨⟨h1, h2⟩, hmod⟩)
        · exact ⟨⟨h1, h2.trans hUX⟩, hmod⟩
        · exact ⟨⟨by omega, h2⟩, hmod⟩
    have hdisj : Disjoint ((Finset.Icc 1 U).filter (fun n => n % d = a % d))
        ((Finset.Ioc U X).filter (fun n => n % d = a % d)) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
      omega
    rw [hset, Finset.sum_union hdisj, vaughan_ap_decomposition hV F, hII_eq d]
    dsimp only [S_small, S_I1, S_I2]
    ring
  -- Aggregate over d ∈ Dset
  have hagg : ∑ d ∈ Dset, lam d *
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % d = a % d), (vonMangoldt n : ℂ) * F n =
      (∑ d ∈ Dset, lam d * S_small d) +
      (∑ d ∈ Dset, lam d * S_I1 d) -
      (∑ d ∈ Dset, lam d * S_I2 d) -
      (∑ d ∈ Dset, lam d * S_II_box d) -
      (∑ d ∈ Dset, lam d * (S_II_hyp d - S_II_box d)) := by
    simp_rw [hsplit, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hagg]
  -- Bound the boundary-strip error using typeII_dyadic_hyperbola_bound
  have hstrip : ‖∑ d ∈ Dset, lam d * (S_II_hyp d - S_II_box d)‖ ≤
      (∑ d ∈ Dset, ‖lam d‖) *
        ∑ r ∈ Finset.range R,
          (∑ m ∈ Finset.Ico (M r) (M (r + 1)), (m.divisors.card : ℝ)) *
            (∑ k ∈ Finset.Ioc (X / M (r + 1)) (X / M r), if U < k then vonMangoldt k else 0) := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hhyp := typeII_dyadic_hyperbola_bound (X := X) (d := d) (a := a) M
      (by omega) hmono (fun m => ((vaughanU V m : ℝ) : ℂ)) v_cut F hF
    refine hhyp.trans (Finset.sum_le_sum fun r _ => ?_)
    refine mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    · refine Finset.sum_le_sum fun m _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact vaughan_u_norm_le_divisors V m
    · refine Finset.sum_le_sum fun k _ => ?_
      dsimp only [v_cut]
      split_ifs
      · rw [Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
      · simp
  -- Triangle inequality on the 5 terms
  have h1 := norm_sub_le ((∑ d ∈ Dset, lam d * S_small d) + (∑ d ∈ Dset, lam d * S_I1 d) -
      (∑ d ∈ Dset, lam d * S_I2 d) - (∑ d ∈ Dset, lam d * S_II_box d))
    (∑ d ∈ Dset, lam d * (S_II_hyp d - S_II_box d))
  have h2 := norm_sub_le ((∑ d ∈ Dset, lam d * S_small d) + (∑ d ∈ Dset, lam d * S_I1 d) -
      (∑ d ∈ Dset, lam d * S_I2 d)) (∑ d ∈ Dset, lam d * S_II_box d)
  have h3 := norm_sub_le ((∑ d ∈ Dset, lam d * S_small d) + (∑ d ∈ Dset, lam d * S_I1 d))
    (∑ d ∈ Dset, lam d * S_I2 d)
  have h4 := norm_add_le (∑ d ∈ Dset, lam d * S_small d) (∑ d ∈ Dset, lam d * S_I1 d)
  linarith

/-! ## 5. Linear-Form Extension (`D11` `lem:linear_form` (1)–(2)) -/

/-- **`D11` `lem:linear_form` (1)**:
When `gcd(c₁, d) = 1`, the congruence `c₁ n + c₂ ≡ 0 [ZMOD d]` is equivalent to
`n ≡ a₀ [ZMOD d]` for a unique residue class `a₀ = -c₂ · c₁⁻¹ (mod d)`. -/
theorem linear_form_congruence {c₁ d : ℕ} (hcop : Nat.Coprime c₁ d) (c₂ : ℤ) :
    ∃ a₀ : ℤ, ∀ n : ℤ, ((c₁ : ℤ) * n + c₂) ≡ 0 [ZMOD (d : ℤ)] ↔ n ≡ a₀ [ZMOD (d : ℤ)] := by
  have hbez : (c₁ : ℤ) * Nat.gcdA c₁ d + (d : ℤ) * Nat.gcdB c₁ d = 1 := by
    have h := Nat.gcd_eq_gcd_ab c₁ d
    rw [hcop.gcd_eq_one] at h
    exact h.symm
  let inv : ℤ := Nat.gcdA c₁ d
  have hinv : (c₁ : ℤ) * inv ≡ 1 [ZMOD (d : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨Nat.gcdB c₁ d, ?_⟩
    linarith
  refine ⟨-(c₂ * inv), fun n => ?_⟩
  constructor
  · intro h
    have h1 : inv * ((c₁ : ℤ) * n + c₂) ≡ inv * 0 [ZMOD (d : ℤ)] := h.mul_left inv
    have h2 : ((c₁ : ℤ) * inv) * n + c₂ * inv ≡ 0 [ZMOD (d : ℤ)] := by
      simpa [mul_add, mul_assoc, mul_left_comm, mul_comm] using h1
    have h3 : 1 * n + c₂ * inv ≡ 0 [ZMOD (d : ℤ)] :=
      ((hinv.mul_right n).add_right (c₂ * inv)).symm.trans h2
    have h4 : n + c₂ * inv - c₂ * inv ≡ 0 - c₂ * inv [ZMOD (d : ℤ)] :=
      (by simpa using h3 : n + c₂ * inv ≡ 0 [ZMOD (d : ℤ)]).sub_right (c₂ * inv)
    simpa using h4
  · intro h
    have h1 : (c₁ : ℤ) * n ≡ (c₁ : ℤ) * (-(c₂ * inv)) [ZMOD (d : ℤ)] := h.mul_left (c₁ : ℤ)
    have h2 : (c₁ : ℤ) * (-(c₂ * inv)) = -(c₂ * ((c₁ : ℤ) * inv)) := by ring
    rw [h2] at h1
    have h3 : -(c₂ * ((c₁ : ℤ) * inv)) ≡ -(c₂ * 1) [ZMOD (d : ℤ)] :=
      (hinv.mul_left c₂).neg
    have h4 : (c₁ : ℤ) * n + c₂ ≡ -c₂ + c₂ [ZMOD (d : ℤ)] :=
      (h1.trans (by simpa using h3)).add_right c₂
    simpa using h4

/-- **`D11` `lem:linear_form` (2) (Modulus-Switching & Linear-Shift Step)**:
(a) If `c₁ d₁ d₂ ∣ m k₁ - c₂`, `c₁ d₁ d₂' ∣ m k₂ - c₂`, and `gcd(m, d₁ · gcd(d₂, d₂')) = 1`,
    then `k₁ ≡ k₂ [ZMOD d₁ · gcd(d₂, d₂')]`.
(b) Along the progression `m = m₀ + c₁ q t`, if `c₁ ∣ m₀ k - c₂` (`c₁ ≠ 0`), then
    `c₁ ∣ m k - c₂` and `(m k - c₂) / c₁ = (m₀ k - c₂) / c₁ + (q k) · t` (exact integer offset
    with identical step `ξ = q k`). -/
theorem linear_form_switching_step {c₁ : ℤ} {d₁ d₂ d₂' : ℕ} {m k₁ k₂ c₂ : ℤ}
    (h1 : (c₁ * ((d₁ * d₂ : ℕ) : ℤ)) ∣ m * k₁ - c₂)
    (h2 : (c₁ * ((d₁ * d₂' : ℕ) : ℤ)) ∣ m * k₂ - c₂)
    (hcop : IsCoprime m ((d₁ * Nat.gcd d₂ d₂' : ℕ) : ℤ)) :
    k₁ ≡ k₂ [ZMOD ((d₁ * Nat.gcd d₂ d₂' : ℕ) : ℤ)] := by
  set g₀ := Nat.gcd d₂ d₂'
  have hg1 : ((d₁ * g₀ : ℕ) : ℤ) ∣ m * k₁ - c₂ := by
    have hdvd : ((d₁ * g₀ : ℕ) : ℤ) ∣ c₁ * ((d₁ * d₂ : ℕ) : ℤ) := by
      refine dvd_mul_of_dvd_right ?_ c₁
      exact_mod_cast Nat.mul_dvd_mul_left d₁ (Nat.gcd_dvd_left d₂ d₂')
    exact dvd_trans hdvd h1
  have hg2 : ((d₁ * g₀ : ℕ) : ℤ) ∣ m * k₂ - c₂ := by
    have hdvd : ((d₁ * g₀ : ℕ) : ℤ) ∣ c₁ * ((d₁ * d₂' : ℕ) : ℤ) := by
      refine dvd_mul_of_dvd_right ?_ c₁
      exact_mod_cast Nat.mul_dvd_mul_left d₁ (Nat.gcd_dvd_right d₂ d₂')
    exact dvd_trans hdvd h2
  have hsub : ((d₁ * g₀ : ℕ) : ℤ) ∣ m * (k₂ - k₁) := by
    have heq : m * (k₂ - k₁) = (m * k₂ - c₂) - (m * k₁ - c₂) := by ring
    rw [heq]
    exact dvd_sub hg2 hg1
  have hdvd_k : ((d₁ * g₀ : ℕ) : ℤ) ∣ k₂ - k₁ := hcop.symm.dvd_of_dvd_mul_left hsub
  exact Int.modEq_iff_dvd.2 hdvd_k

/-- Exact integer quotient shift `(m k - c₂) / c₁ = (m₀ k - c₂) / c₁ + (q k) · t` along
`m = m₀ + c₁ q t` when `c₁ ∣ m₀ k - c₂` (`c₁ ≠ 0`). -/
theorem linear_form_quotient_shift {c₁ m₀ k c₂ q t : ℤ} (hc₁ : c₁ ≠ 0)
    (hdvd : c₁ ∣ m₀ * k - c₂) :
    c₁ ∣ (m₀ + c₁ * q * t) * k - c₂ ∧
      ((m₀ + c₁ * q * t) * k - c₂) / c₁ = (m₀ * k - c₂) / c₁ + (q * k) * t := by
  obtain ⟨A, hA⟩ := hdvd
  have heq : (m₀ + c₁ * q * t) * k - c₂ = c₁ * (A + (q * k) * t) := by
    calc (m₀ + c₁ * q * t) * k - c₂ = (m₀ * k - c₂) + c₁ * ((q * k) * t) := by ring
      _ = c₁ * A + c₁ * ((q * k) * t) := by rw [hA]
      _ = c₁ * (A + (q * k) * t) := by ring
  refine ⟨⟨A + (q * k) * t, heq⟩, ?_⟩
  rw [heq, hA, Int.mul_ediv_cancel_left _ hc₁, Int.mul_ediv_cancel_left _ hc₁]

end DigitSums.TierCDeduction

#print axioms DigitSums.TierCDeduction.dirConv_comm
#print axioms DigitSums.TierCDeduction.dirConv_assoc
#print axioms DigitSums.TierCDeduction.dirConv_norm_le_divisors
#print axioms DigitSums.TierCDeduction.wf_norm_le_divisors
#print axioms DigitSums.TierCDeduction.wf_conv_prime_extension
#print axioms DigitSums.TierCDeduction.dirConvPow_add
#print axioms DigitSums.TierCDeduction.vaughan_cI_norm_le_log
#print axioms DigitSums.TierCDeduction.vaughan_u_norm_le_divisors
#print axioms DigitSums.TierCDeduction.vaughan_ap_decomposition
#print axioms DigitSums.TierCDeduction.typeI_ap_single_class
#print axioms DigitSums.TierCDeduction.typeI_ap_empty_of_not_dvd
#print axioms DigitSums.TierCDeduction.typeI_cs_bound
#print axioms DigitSums.TierCDeduction.typeII_dyadic_hyperbola_bound
#print axioms DigitSums.TierCDeduction.thm_wf_bv_deduction
#print axioms DigitSums.TierCDeduction.linear_form_congruence
#print axioms DigitSums.TierCDeduction.linear_form_switching_step
#print axioms DigitSums.TierCDeduction.linear_form_quotient_shift
