import DigitSums.PaperIIILemma13c
import DigitSums.LemmaApp

/-!
# Paper III: Hypothesis U from Theorem U*, and Propositions B, B′, B″

Paper: `papers/paper-III-every-n/prime_plus_integer_every_n.tex`, Section 2.6 ("Hypothesis U",
with its "Status" paragraph and Remark `rem:whygamma`), Section 4 (Proposition B), Section 7
(Proposition B′) and Section 8.1 (Proposition B″).

* `CarryConst C f`: the carry property with constant `C` (Definition 1 with `C · 2^{λ-ρ}`).
* `InF γ c f`: `f ∈ 𝓕_{γ,c}`, (7) for `κ ≤ c λ`: `|Σ_{u<2^λ} f(u 2^κ) e(-u t)| ≤ 2^{λ - γ(λ)}`.
* `ClassG γ`: `γ(λ) = a λ - b` with `0 < a ≤ 1/16`, `0 ≤ b ≤ 1/2`.
* `HypUK K`, `HypU`, `ThmUstar`: the statements as propositions, with
  `primeSum f x ϑ = Σ_{1 ≤ u ≤ x} Λ(u) f(u) e(ϑ u)` and `decay γ x = 2^{-γ(2 ⌊log₂ x / 80⌋)/20}`.
  Theorem U* of [MU26] is not proved here: it is the hypothesis `ThmUstar`.
  `HypUK_of_ThmUstar`: Theorem U* with `C = 3` gives Hypothesis U with `K_U = 4000 √3 < 6929`.
* `propB_explicit`: Proposition B from Hypothesis U with constant `K`, with `K_B = max(1.02 K, 5)`
  (`< 7068` from Theorem U*, `KB_lt`). The case `2α ∈ ℤ` uses the trivial bound `ψ(x) ≤ x log x`
  instead of the paper's `ψ(x) ≤ 1.04 x`; `5` still suffices, since `5 (log 2)³ > 1`.
* `propBp_explicit`, `propBpp_explicit`: Propositions B′ and B″, with `K_B′ = K_B″ = 1.002 K`.
* `HypUfam_of_HypUK`, `HypUfam_of_ThmUstar`: Hypothesis U_fam with `A = 0`, `B = 4`,
  `c = 1/88800`.
-/

namespace DigitSums

open Finset Real ArithmeticFunction

/-- The carry property with constant `C`. -/
def CarryConst (C : ℝ) (f : ℕ → ℂ) : Prop :=
  ∀ lam κ ρ : ℕ, ρ < lam → (((range (2 ^ lam)).filter (fun ℓ => ∃ k₁ < 2 ^ κ, ∃ k₂ < 2 ^ κ,
      f (ℓ * 2 ^ κ + k₁ + k₂) * starRingEnd ℂ (f (ℓ * 2 ^ κ + k₁)) ≠
        f ((ℓ * 2 ^ κ + k₁ + k₂) % 2 ^ (κ + ρ)) *
          starRingEnd ℂ (f ((ℓ * 2 ^ κ + k₁) % 2 ^ (κ + ρ))))).card : ℝ) ≤ C * 2 ^ (lam - ρ)

/-- `f ∈ 𝓕_{γ,c}`. -/
def InF (γ : ℝ → ℝ) (c : ℝ) (f : ℕ → ℂ) : Prop :=
  ∀ κ lam : ℕ, (κ : ℝ) ≤ c * lam → ∀ t : ℝ,
    ‖∑ u ∈ range (2 ^ lam), f (u * 2 ^ κ) * ee (-(u * t))‖ ≤ (2 : ℝ) ^ ((lam : ℝ) - γ lam)

/-- The class `𝒢`. -/
def ClassG (γ : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ a ≤ 1 / 16 ∧ 0 ≤ b ∧ b ≤ 1 / 2 ∧ ∀ l, γ l = a * l - b

/-- `Σ_{1 ≤ u ≤ x} Λ(u) f(u) e(ϑ u)`. -/
noncomputable def primeSum (f : ℕ → ℂ) (x ϑ : ℝ) : ℂ :=
  ∑ u ∈ Icc 1 ⌊x⌋₊, (Λ u : ℂ) * f u * ee (ϑ * u)

/-- `2^{-γ(2 ⌊log₂ x / 80⌋)/20}`. -/
noncomputable def decay (γ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(γ (2 * (⌊Real.logb 2 x / 80⌋₊ : ℝ)) / 20))

/-- Hypothesis U with the constant `K`. -/
def HypUK (K : ℝ) : Prop :=
  ∀ γ, ClassG γ → ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ = 1) → CarryConst 3 f → InF γ 10 f →
    ∀ x : ℝ, 2 ≤ x → ∀ ϑ : ℝ, ‖primeSum f x ϑ‖ ≤ K * Real.log x ^ 4 * x * decay γ x

/-- **Hypothesis U.** -/
def HypU : Prop := ∃ K : ℝ, HypUK K

/-- **Theorem U*** of [MU26] (`q = 2`, `K* = 4000`), as a proposition. -/
def ThmUstar : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∀ γ : ℝ → ℝ, Monotone γ → ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ = 1) → CarryConst C f →
    InF γ 10 f → ∀ x : ℝ, 2 ≤ x → ∀ ϑ : ℝ,
      ‖primeSum f x ϑ‖ ≤ 4000 * Real.sqrt C * Real.log x ^ 4 * x * decay γ x

theorem ClassG.monotone {γ : ℝ → ℝ} (h : ClassG γ) : Monotone γ := by
  obtain ⟨a, b, ha, -, -, -, hγ⟩ := h
  intro x y hxy
  rw [hγ, hγ]
  nlinarith

/-- **Hypothesis U from Theorem U*** (`C = 3`), with `K_U = 4000 √3`. -/
theorem HypUK_of_ThmUstar (h : ThmUstar) : HypUK (4000 * Real.sqrt 3) :=
  fun γ hγ f hf hc hF x hx ϑ => h 3 (by norm_num) γ hγ.monotone f hf hc hF x hx ϑ

theorem HypU_of_ThmUstar (h : ThmUstar) : HypU := ⟨_, HypUK_of_ThmUstar h⟩

theorem KU_lt : 4000 * Real.sqrt 3 < 6929 := by
  have : Real.sqrt 3 < 1.73225 := by
    rw [show (1.73225 : ℝ) = Real.sqrt (1.73225 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-! ### The decay for a linear `γ` -/

/-- For `γ(λ) = a λ - b` with `a ≥ 0` and `x ≥ 1`: `2^{-γ(2⌊log₂ x/80⌋)/20} ≤ 2^{(2a+b)/20} x^{-a/800}`
(from `2 ⌊y/80⌋ ≥ y/40 - 2`). -/
theorem decay_le_of_linear {γ : ℝ → ℝ} {a b : ℝ} (hγ : ∀ l, γ l = a * l - b) (ha : 0 ≤ a)
    {x : ℝ} (hx : 1 ≤ x) : decay γ x ≤ 2 ^ ((2 * a + b) / 20) * x ^ (-(a / 800)) := by
  unfold decay
  have hy : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hx
  have hm := Nat.lt_floor_add_one (Real.logb 2 x / 80)
  set y := Real.logb 2 x with hydef
  set m : ℝ := (⌊y / 80⌋₊ : ℝ) with hmdef
  have hexp : -(γ (2 * m) / 20) ≤ (2 * a + b) / 20 + y * (-(a / 800)) := by
    rw [hγ]; nlinarith [mul_nonneg ha (show 0 ≤ 2 * m + 2 - y / 40 by linarith)]
  calc (2 : ℝ) ^ (-(γ (2 * m) / 20)) ≤ 2 ^ ((2 * a + b) / 20 + y * (-(a / 800))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = 2 ^ ((2 * a + b) / 20) * x ^ (-(a / 800)) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num),
          Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]

theorem nonneg_of_le_mul {z K P : ℝ} (hz : 0 ≤ z) (hP : 0 < P) (h : z ≤ K * P) : 0 ≤ K := by
  by_contra hK
  push Not at hK
  nlinarith [mul_neg_of_neg_of_pos hK hP]

/-- Hypothesis U for `γ(λ) = a λ - b`: the bound `K 2^{(2a+b)/20} (log x)^4 x^{1 - a/800}`. -/
theorem hypU_linear {K a b : ℝ} (hU : HypUK K) {γ : ℝ → ℝ} (hγ : ∀ l, γ l = a * l - b)
    (ha : 0 ≤ a) (hG : ClassG γ) {f : ℕ → ℂ} (h1 : ∀ n, ‖f n‖ = 1) (hc : CarryConst 3 f)
    (hF : InF γ 10 f) {x : ℝ} (hx : 2 ≤ x) (ϑ : ℝ) :
    ‖primeSum f x ϑ‖ ≤ K * 2 ^ ((2 * a + b) / 20) * Real.log x ^ 4 * x ^ (1 - a / 800) := by
  have h := hU γ hG f h1 hc hF x hx ϑ
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hP : 0 < Real.log x ^ 4 * x * decay γ x := by unfold decay; positivity
  have hK : 0 ≤ K := nonneg_of_le_mul (norm_nonneg _) hP (h.trans_eq (by ring))
  have hd := decay_le_of_linear hγ ha (x := x) (by linarith)
  calc ‖primeSum f x ϑ‖ ≤ K * Real.log x ^ 4 * x * decay γ x := h
    _ ≤ K * Real.log x ^ 4 * x * (2 ^ ((2 * a + b) / 20) * x ^ (-(a / 800))) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
    _ = K * 2 ^ ((2 * a + b) / 20) * Real.log x ^ 4 * x ^ (1 - a / 800) := by
        rw [show (1 : ℝ) - a / 800 = 1 + -(a / 800) by ring, Real.rpow_add (by linarith),
          Real.rpow_one]; ring

/-- The trivial bound `|Σ_{u ≤ x} Λ(u) F(u)| ≤ x log x` for unimodular `F`. -/
theorem trivial_sum_le {x : ℝ} (hx : 1 ≤ x) (F : ℕ → ℂ) (hF : ∀ u, ‖F u‖ = 1) :
    ‖∑ u ∈ Icc 1 ⌊x⌋₊, (Λ u : ℂ) * F u‖ ≤ x * Real.log x := by
  calc ‖∑ u ∈ Icc 1 ⌊x⌋₊, (Λ u : ℂ) * F u‖ ≤ ∑ u ∈ Icc 1 ⌊x⌋₊, ‖(Λ u : ℂ) * F u‖ :=
        norm_sum_le _ _
    _ ≤ ∑ u ∈ Icc 1 ⌊x⌋₊, Real.log x := by
        apply sum_le_sum; intro u hu
        rw [mem_Icc] at hu
        rw [norm_mul, hF, mul_one, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
        have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hu.1
        have hux : (u : ℝ) ≤ x := (Nat.cast_le.2 hu.2).trans (Nat.floor_le (by linarith))
        exact vonMangoldt_le_log.trans (Real.log_le_log (by linarith) hux)
    _ = ⌊x⌋₊ * Real.log x := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul, show ⌊x⌋₊ + 1 - 1 = ⌊x⌋₊ by omega]
    _ ≤ x * Real.log x :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (Real.log_nonneg hx)

theorem two_rpow_le {e c : ℝ} (hc : 0 < c) (h : Real.log 2 * e ≤ 1 - c⁻¹) : (2 : ℝ) ^ e ≤ c := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  calc Real.exp (Real.log 2 * e) ≤ Real.exp (Real.log c) :=
        Real.exp_le_exp.2 (h.trans (Real.one_sub_inv_le_log_of_pos hc))
    _ = c := Real.exp_log hc

/-- `r^k ≤ 2^{-k/N}` when `r^N ≤ 1/2`. -/
theorem pow_le_two_rpow {r : ℝ} {N : ℕ} (hN : 0 < N) (h0 : 0 ≤ r) (h : r ^ N ≤ 1 / 2) (k : ℕ) :
    r ^ k ≤ (2 : ℝ) ^ (-(k : ℝ) / N) := by
  have hpos : (0 : ℝ) ≤ 2 ^ (-(k : ℝ) / N) := by positivity
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  refine (pow_le_pow_iff_left₀ (pow_nonneg h0 k) hpos hN.ne').1 ?_
  rw [← pow_mul, mul_comm k N, pow_mul, ← Real.rpow_natCast ((2 : ℝ) ^ _) N,
    ← Real.rpow_mul (by norm_num), show -(k : ℝ) / N * N = -(k : ℝ) by field_simp,
    Real.rpow_neg (by norm_num), Real.rpow_natCast]
  calc (r ^ N) ^ k ≤ (1 / 2) ^ k := pow_le_pow_left₀ (pow_nonneg h0 N) h k
    _ = ((2 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]

theorem carry_fA (Q n : ℕ) (α : ℝ) : CarryConst 3 (fA Q n α) := by
  intro lam κ ρ hρ
  exact_mod_cast lemmaA1 Q n α κ lam ρ hρ

theorem norm_fA (Q n : ℕ) (α : ℝ) (u : ℕ) : ‖fA Q n α u‖ = 1 := norm_ee _

/-- The sum of Propositions B, B′, B″ is `primeSum (fA Q n α) x ϑ`. -/
theorem sum_eq_primeSum (Q n : ℕ) (α ϑ x : ℝ) :
    ∑ u ∈ Icc 1 ⌊x⌋₊, (Λ u : ℂ) * ee (α * ((s u : ℝ) - s (RQ Q n u)) + ϑ * u) =
      primeSum (fA Q n α) x ϑ := by
  unfold primeSum fA DQ
  refine sum_congr rfl (fun u _ => ?_)
  rw [ee_add]; push_cast; ring

/-! ### Proposition B -/

/-- **Proposition B** (Paper III), from Hypothesis U with constant `K`: for `x ≥ 2`, real `α`, `ϑ`
and `0 ≤ n < 2^Q`, `|Σ_{u ≤ x} Λ(u) e(α[s(u) - s((n-u) mod 2^Q)] + ϑ u)| ≤
K_B (log x)^4 x^{1 - ‖2α‖²/20000}` with `K_B = max(1.02 K, 5)`. (`RQ Q n u = (n - u) mod 2^Q`.) -/
theorem propB_explicit {K : ℝ} (hU : HypUK K) {x : ℝ} (hx : 2 ≤ x) (α ϑ : ℝ) {Q n : ℕ}
    (hn : n < 2 ^ Q) :
    ‖∑ u ∈ Icc 1 ⌊x⌋₊, (Λ u : ℂ) * ee (α * ((s u : ℝ) - s (RQ Q n u)) + ϑ * u)‖ ≤
      max (1.02 * K) 5 * Real.log x ^ 4 * x ^ (1 - dnorm (2 * α) ^ 2 / 20000) := by
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hl2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hl2' : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hd0 : 0 ≤ dnorm (2 * α) := abs_nonneg _
  have hd1 : dnorm (2 * α) ≤ 1 / 2 := abs_sub_round _
  rcases hd0.eq_or_lt with h0 | hpos
  · -- `2α ∈ ℤ`: the trivial bound
    rw [← h0]
    have ht := trivial_sum_le (x := x) (by linarith)
      (fun u => ee (α * ((s u : ℝ) - s (RQ Q n u)) + ϑ * u)) (fun u => norm_ee _)
    have h3 : 1 ≤ 5 * Real.log x ^ 3 := by
      have := pow_le_pow_left₀ (show (0 : ℝ) ≤ 0.69 by norm_num)
        (show (0.69 : ℝ) ≤ Real.log x by linarith) 3
      nlinarith
    have hxl : 0 ≤ x * Real.log x := by positivity
    calc _ ≤ x * Real.log x := ht
      _ ≤ 5 * Real.log x ^ 4 * x := by nlinarith [mul_le_mul_of_nonneg_left h3 hxl]
      _ ≤ max (1.02 * K) 5 * Real.log x ^ 4 * x := by gcongr; exact le_max_right _ _
      _ = _ := by norm_num
  · set d := dnorm (2 * α) with hd
    set c : ℝ := 0.13 * d ^ 2 with hc
    have hc0 : 0 < c := by positivity
    have hc1 : c ≤ 0.0325 := by nlinarith
    have h1c : 0 < 1 - c := by linarith
    have hlog_le : Real.log (1 - c) ≤ -c := by
      have := Real.log_le_sub_one_of_pos h1c; linarith
    have hinv : (1 - c)⁻¹ ≤ 1.034 := by
      rw [inv_le_comm₀ h1c (by norm_num)]; norm_num; linarith
    have hlog_ge : -0.034 ≤ Real.log (1 - c) := by
      have := Real.one_sub_inv_le_log_of_pos h1c; linarith
    have hl2ne : Real.log 2 ≠ 0 := by linarith
    set g := -Real.log (1 - c) / Real.log 2 with hg
    have hlg : Real.log 2 * g = -Real.log (1 - c) := by rw [hg]; field_simp
    have hg_pos : 0 < g := div_pos (by linarith) (by linarith)
    have hg_up : g ≤ 0.05 := by rw [hg, div_le_iff₀ (by linarith)]; linarith
    have hg_lo : 0.16 * d ^ 2 ≤ g := by
      rw [hg, le_div_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hl2'.le (sq_nonneg d)]
    have h2g : (2 : ℝ) ^ (-g) = 1 - c := by
      rw [Real.rpow_def_of_pos (by norm_num), show Real.log 2 * -g = Real.log (1 - c) by
        linarith]
      exact Real.exp_log h1c
    set γ : ℝ → ℝ := fun l => g / 4 * l - 2 * g with hγdef
    have hγ : ∀ l, γ l = g / 4 * l - 2 * g := fun l => rfl
    have hG : ClassG γ := ⟨g / 4, 2 * g, by positivity, by linarith, by positivity, by linarith, hγ⟩
    have hF : InF γ 10 (fA Q n α) := by
      intro κ lam _ t
      have hA2 := lemmaA2 hn α κ lam t
      rw [← hd, ← hc] at hA2
      have hk : (lam : ℝ) ≤ 4 * ((lam / 4 - 1 : ℕ) : ℝ) + 7 := by
        have : lam ≤ 4 * (lam / 4 - 1) + 7 := by omega
        exact_mod_cast this
      calc _ ≤ 2 ^ lam * (1 - c) ^ (lam / 4 - 1) := hA2
        _ = (2 : ℝ) ^ ((lam : ℝ) + -g * ((lam / 4 - 1 : ℕ) : ℝ)) := by
            rw [← h2g, Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_mul (by norm_num),
              Real.rpow_natCast]
        _ ≤ 2 ^ ((lam : ℝ) - γ lam) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            rw [hγ]
            nlinarith [mul_nonneg hg_pos.le
              (show 0 ≤ ((lam / 4 - 1 : ℕ) : ℝ) - lam / 4 + 2 by linarith)]
    have hmain := hypU_linear hU hγ (by positivity) hG (norm_fA Q n α) (carry_fA Q n α) hF hx ϑ
    have hP : 0 < (2 : ℝ) ^ ((2 * (g / 4) + 2 * g) / 20) * Real.log x ^ 4 * x ^ (1 - g / 4 / 800) := by
      positivity
    have hK : 0 ≤ K := nonneg_of_le_mul (norm_nonneg _) hP (hmain.trans_eq (by ring))
    have h2 : (2 : ℝ) ^ ((2 * (g / 4) + 2 * g) / 20) ≤ 1.02 := by
      apply two_rpow_le (by norm_num)
      have : (1 : ℝ) - (1.02 : ℝ)⁻¹ = 1 / 51 := by norm_num
      rw [this]; nlinarith
    have hxg : x ^ (1 - g / 4 / 800) ≤ x ^ (1 - d ^ 2 / 20000) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
    rw [sum_eq_primeSum]
    calc ‖primeSum (fA Q n α) x ϑ‖
        ≤ K * 2 ^ ((2 * (g / 4) + 2 * g) / 20) * Real.log x ^ 4 * x ^ (1 - g / 4 / 800) := hmain
      _ ≤ K * 1.02 * Real.log x ^ 4 * x ^ (1 - d ^ 2 / 20000) := by gcongr
      _ = 1.02 * K * Real.log x ^ 4 * x ^ (1 - d ^ 2 / 20000) := by ring
      _ ≤ max (1.02 * K) 5 * Real.log x ^ 4 * x ^ (1 - d ^ 2 / 20000) := by
          gcongr; exact le_max_left _ _

/-- **Proposition B** from Hypothesis U: an absolute constant `K_B`. The hypothesis `1 ≤ Q` is the
paper's and is not used. -/
theorem propB (hU : HypU) : ∃ KB : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ α ϑ : ℝ, ∀ Q n : ℕ, 1 ≤ Q → n < 2 ^ Q →
    ‖∑ u ∈ Icc 1 ⌊x⌋₊, (Λ u : ℂ) * ee (α * ((s u : ℝ) - s (RQ Q n u)) + ϑ * u)‖ ≤
      KB * Real.log x ^ 4 * x ^ (1 - dnorm (2 * α) ^ 2 / 20000) := by
  obtain ⟨K, hK⟩ := hU
  exact ⟨max (1.02 * K) 5, fun x hx α ϑ Q n _ hn => propB_explicit hK hx α ϑ hn⟩

/-- **Proposition B** from Theorem U*, with `K_B = max(1.02 · 4000√3, 5) < 7068`. -/
theorem propB_of_ThmUstar (h : ThmUstar) {x : ℝ} (hx : 2 ≤ x) (α ϑ : ℝ) {Q n : ℕ}
    (hn : n < 2 ^ Q) :
    ‖∑ u ∈ Icc 1 ⌊x⌋₊, (Λ u : ℂ) * ee (α * ((s u : ℝ) - s (RQ Q n u)) + ϑ * u)‖ ≤
      max (1.02 * (4000 * Real.sqrt 3)) 5 * Real.log x ^ 4 * x ^ (1 - dnorm (2 * α) ^ 2 / 20000) :=
  propB_explicit (HypUK_of_ThmUstar h) hx α ϑ hn

theorem KB_lt : max (1.02 * (4000 * Real.sqrt 3)) 5 < 7068 := by
  have := KU_lt
  rw [max_lt_iff]; constructor <;> linarith

/-! ### Propositions B′ and B″ -/

/-- `2^λ (159/160)^{⌊λ/M⌋ - 2} ≤ 2^{λ - γ(λ)}` for `γ(λ) = (λ/M - 3)/111`, since
`(159/160)^111 ≤ 1/2`. -/
theorem decay_159 {M lam : ℕ} (hM : 0 < M) :
    (2 : ℝ) ^ lam * (159 / 160) ^ (lam / M - 2) ≤
      (2 : ℝ) ^ ((lam : ℝ) - (1 / (111 * (M : ℝ)) * lam - 3 / 111)) := by
  have hp := pow_le_two_rpow (N := 111) (by norm_num) (by norm_num)
    (show (159 / 160 : ℝ) ^ 111 ≤ 1 / 2 by norm_num) (lam / M - 2)
  simp only [Nat.cast_ofNat] at hp
  have h1 : lam < M * (lam / M + 1) := Nat.lt_mul_div_succ lam hM
  have h3 : lam ≤ M * ((lam / M - 2) + 3) := h1.le.trans (Nat.mul_le_mul_left _ (by omega))
  have h4 : (lam : ℝ) ≤ (M : ℝ) * (((lam / M - 2 : ℕ) : ℝ) + 3) := by exact_mod_cast h3
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have h5 : 1 / (111 * (M : ℝ)) * lam ≤ (((lam / M - 2 : ℕ) : ℝ) + 3) / 111 := by
    rw [show 1 / (111 * (M : ℝ)) * lam = lam / M / 111 by ring]
    gcongr
    rw [div_le_iff₀ hMr]; linarith
  calc (2 : ℝ) ^ lam * (159 / 160) ^ (lam / M - 2)
      ≤ 2 ^ lam * (2 : ℝ) ^ (-((lam / M - 2 : ℕ) : ℝ) / 111) := by gcongr
    _ = (2 : ℝ) ^ ((lam : ℝ) + -((lam / M - 2 : ℕ) : ℝ) / 111) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- Propositions B′ and B″ share this step: `γ(λ) = (λ/M - 3)/111 ∈ 𝒢`, and Hypothesis U. -/
theorem propB_runs {K : ℝ} (hU : HypUK K) {Q n M : ℕ} (hM : 6 ≤ M) {α : ℝ}
    (hF : InF (fun l => 1 / (111 * (M : ℝ)) * l - 3 / 111) 10 (fA Q n α)) {x : ℝ} (hx : 2 ≤ x)
    (ϑ : ℝ) :
    ‖∑ u ∈ Icc 1 ⌊x⌋₊, (Λ u : ℂ) * ee (α * ((s u : ℝ) - s (RQ Q n u)) + ϑ * u)‖ ≤
      1.002 * K * Real.log x ^ 4 * x ^ (1 - 1 / (88800 * (M : ℝ))) := by
  have hl2' : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hMr : (6 : ℝ) ≤ M := by exact_mod_cast hM
  set a : ℝ := 1 / (111 * (M : ℝ)) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 / 666 := by
    rw [ha]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hγ : ∀ l, (fun l => a * l - 3 / 111 : ℝ → ℝ) l = a * l - 3 / 111 := fun l => rfl
  have hG : ClassG (fun l => a * l - 3 / 111) :=
    ⟨a, 3 / 111, ha0, by linarith, by norm_num, by norm_num, hγ⟩
  have hmain := hypU_linear hU hγ ha0.le hG (norm_fA Q n α) (carry_fA Q n α) hF hx ϑ
  have hP : 0 < (2 : ℝ) ^ ((2 * a + 3 / 111) / 20) * Real.log x ^ 4 * x ^ (1 - a / 800) := by
    positivity
  have hK : 0 ≤ K := nonneg_of_le_mul (norm_nonneg _) hP (hmain.trans_eq (by ring))
  have h2 : (2 : ℝ) ^ ((2 * a + 3 / 111) / 20) ≤ 1.002 := by
    apply two_rpow_le (by norm_num)
    have : (1 : ℝ) - (1.002 : ℝ)⁻¹ = 1 / 501 := by norm_num
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left ha1 (Real.log_nonneg one_le_two)]
  have hexp : 1 - a / 800 = 1 - 1 / (88800 * (M : ℝ)) := by rw [ha]; ring
  rw [sum_eq_primeSum]
  calc ‖primeSum (fA Q n α) x ϑ‖
      ≤ K * 2 ^ ((2 * a + 3 / 111) / 20) * Real.log x ^ 4 * x ^ (1 - a / 800) := hmain
    _ ≤ K * 1.002 * Real.log x ^ 4 * x ^ (1 - a / 800) := by gcongr
    _ = 1.002 * K * Real.log x ^ 4 * x ^ (1 - 1 / (88800 * (M : ℝ))) := by rw [hexp]; ring

/-- **Proposition B′** (Paper III), from Hypothesis U with constant `K`: for `0 ≤ n < 2^Q` with no
`R + 1` consecutive equal binary digits below position `Q` (for `n` with exactly `Q` digits: no run
longer than `R`), `R ≥ 1`, `x ≥ 2`, real `ϑ` and `‖α - 1/2‖ ≤ 0.04`:
`|Σ_{u ≤ x} Λ(u) e(α[s(u) - s((n-u) mod 2^Q)] + ϑ u)| ≤ K_B′ (log x)^4 x^{1 - 1/(88800(R+5))}`
with `K_B′ = 1.002 K`. -/
theorem propBp_explicit {K : ℝ} (hU : HypUK K) {Q n R : ℕ} (hn : n < 2 ^ Q) (hR : 1 ≤ R)
    (hrun : NoRun n Q R) {x : ℝ} (hx : 2 ≤ x) (ϑ : ℝ) {α : ℝ} (hα : dnorm (α - 1 / 2) ≤ 0.04) :
    ‖∑ u ∈ Icc 1 ⌊x⌋₊, (Λ u : ℂ) * ee (α * ((s u : ℝ) - s (RQ Q n u)) + ϑ * u)‖ ≤
      1.002 * K * Real.log x ^ 4 * x ^ (1 - 1 / (88800 * ((R : ℝ) + 5))) := by
  have hF : InF (fun l => 1 / (111 * ((R + 5 : ℕ) : ℝ)) * l - 3 / 111) 10 (fA Q n α) := by
    intro κ lam _ t
    exact (lemmaAprime hn hR hrun hα κ lam t).trans (decay_159 (by omega))
  have h := propB_runs hU (M := R + 5) (by omega) hF hx ϑ
  push_cast at h
  exact h

/-- **Proposition B″** (Paper III), from Hypothesis U with constant `K`: for `Q ≥ 10^7`,
`0 ≤ n < 2^Q`, `R ≥ 14` with no `R + 1` consecutive equal binary digits below `T₀ = ⌊16Q/17⌋`,
`x ≥ 2`, real `ϑ` and `‖α - 1/2‖ ≤ 0.04`: the same sum is at most
`K_B″ (log x)^4 x^{1 - 1/(266400(R+5))}` with `K_B″ = 1.002 K`. The paper also assumes that `n` has
exactly `Q` digits; this is not needed. -/
theorem propBpp_explicit {K : ℝ} (hU : HypUK K) {Q n R : ℕ} (hQ : 10 ^ 7 ≤ Q) (hn : n < 2 ^ Q)
    (hR : 14 ≤ R) (hrun : NoRun n (16 * Q / 17) R) {x : ℝ} (hx : 2 ≤ x) (ϑ : ℝ) {α : ℝ}
    (hα : dnorm (α - 1 / 2) ≤ 0.04) :
    ‖∑ u ∈ Icc 1 ⌊x⌋₊, (Λ u : ℂ) * ee (α * ((s u : ℝ) - s (RQ Q n u)) + ϑ * u)‖ ≤
      1.002 * K * Real.log x ^ 4 * x ^ (1 - 1 / (266400 * ((R : ℝ) + 5))) := by
  have hF : InF (fun l => 1 / (111 * ((3 * (R + 5) : ℕ) : ℝ)) * l - 3 / 111) 10 (fA Q n α) := by
    intro κ lam hκ t
    have hκ' : κ ≤ 10 * lam := by exact_mod_cast hκ
    exact (lemmaApp hQ hn hR hrun hα κ lam hκ' t).trans (decay_159 (by omega))
  have h := propB_runs hU (M := 3 * (R + 5)) (by omega) hF hx ϑ
  rw [show (1 : ℝ) - 1 / (88800 * ((3 * (R + 5) : ℕ) : ℝ)) = 1 - 1 / (266400 * ((R : ℝ) + 5)) by
    push_cast; ring] at h
  exact h

/-! ### Hypothesis U_fam -/

/-- **Hypothesis U_fam** (Paper III, Remark `rem:whygamma`), with `S_n(α) = Σ_{u ≤ n-1} Λ(u)
e(α(s(u) - s(n - u)))`: `|S_n(α)| ≤ K ‖2α‖^{-A} (log n)^B n^{1 - c‖2α‖²}` for `n ≥ 2` and
`2α ∉ ℤ`, and `|S_n(α)| ≤ K (R+5)^A (log n)^B n^{1 - c/(R+5)}` for `n ≥ 2` with no run longer than
`R` and `‖α - 1/2‖ ≤ 0.04`. -/
def HypUfam (K A B c : ℝ) : Prop :=
  (∀ n : ℕ, 2 ≤ n → ∀ α : ℝ, 0 < dnorm (2 * α) →
    ‖Sn n α‖ ≤ K * dnorm (2 * α) ^ (-A) * Real.log n ^ B * (n : ℝ) ^ (1 - c * dnorm (2 * α) ^ 2)) ∧
  (∀ n R : ℕ, 2 ≤ n → NoRun n n.size R → ∀ α : ℝ, dnorm (α - 1 / 2) ≤ 0.04 →
    ‖Sn n α‖ ≤ K * ((R : ℝ) + 5) ^ A * Real.log n ^ B * (n : ℝ) ^ (1 - c / (R + 5)))

theorem RQ_of_le {Q n u : ℕ} (hn : n < 2 ^ Q) (hu : u ≤ n) : RQ Q n u = n - u := by
  unfold RQ
  rw [show ((n : ℤ) - u) = ((n - u : ℕ) : ℤ) by rw [Nat.cast_sub hu],
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (Nat.sub_le n u).trans_lt hn),
    Int.toNat_natCast]

theorem Sn_eq_sum {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    Sn n α = ∑ u ∈ Icc 1 ⌊(n : ℝ) - 1⌋₊,
      (Λ u : ℂ) * ee (α * ((s u : ℝ) - s (RQ n.size n u)) + 0 * u) := by
  have hfl : ⌊(n : ℝ) - 1⌋₊ = n - 1 := by
    rw [show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hn, Nat.cast_one],
      Nat.floor_natCast]
  have hnQ : n < 2 ^ n.size := Nat.lt_size_self n
  rw [hfl, Sn, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < n)]
  simp only [ArithmeticFunction.map_zero, Complex.ofReal_zero, zero_mul, zero_add]
  rw [show Icc 1 (n - 1) = Ico 1 n by ext u; simp only [mem_Icc, mem_Ico]; omega]
  refine sum_congr rfl (fun u hu => ?_)
  rw [mem_Ico] at hu
  rw [RQ_of_le hnQ (by omega), add_zero]

theorem Sn_two (α : ℝ) : Sn 2 α = 0 := by
  simp [Sn, Finset.sum_range_succ]

theorem bound_mono {C e x y : ℝ} (hC : 0 ≤ C) (hx : 1 ≤ x) (hxy : x ≤ y) (he : 0 ≤ e) :
    C * Real.log x ^ 4 * x ^ e ≤ C * Real.log y ^ 4 * y ^ e := by
  have h1 : Real.log x ^ 4 ≤ Real.log y ^ 4 :=
    pow_le_pow_left₀ (Real.log_nonneg hx) (Real.log_le_log (by linarith) hxy) 4
  have h2 : x ^ e ≤ y ^ e := Real.rpow_le_rpow (by linarith) hxy he
  calc C * Real.log x ^ 4 * x ^ e ≤ C * Real.log y ^ 4 * x ^ e :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC)
          (Real.rpow_nonneg (by linarith) _)
    _ ≤ C * Real.log y ^ 4 * y ^ e := mul_le_mul_of_nonneg_left h2 (mul_nonneg hC (by positivity))

/-- **Hypothesis U gives Hypothesis U_fam with `A = 0`, `B = 4`, `c = 1/88800`** (Propositions B
and B′ with `Q = L(n)`, `x = n - 1`, `ϑ = 0`). -/
theorem HypUfam_of_HypUK {K : ℝ} (hU : HypUK K) :
    HypUfam (max (max (1.02 * K) 5) (1.002 * K)) 0 4 (1 / 88800) := by
  set KF := max (max (1.02 * K) 5) (1.002 * K) with hKF
  have hKF5 : 5 ≤ KF := le_max_of_le_left (le_max_right _ _)
  have hlog4 : ∀ y : ℝ, Real.log y ^ (4 : ℝ) = Real.log y ^ 4 := fun y => by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  constructor
  · intro n hn α _
    rw [neg_zero, Real.rpow_zero, mul_one, hlog4]
    rcases (show n = 2 ∨ 3 ≤ n by omega) with rfl | hn3
    · rw [Sn_two, norm_zero]
      exact mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
    · have hnQ : n < 2 ^ n.size := Nat.lt_size_self n
      have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      have hx : (2 : ℝ) ≤ (n : ℝ) - 1 := by linarith
      have hB := propB_explicit hU hx α 0 hnQ
      rw [← Sn_eq_sum (by omega)] at hB
      have hd1 : dnorm (2 * α) ≤ 1 / 2 := abs_sub_round _
      have hd0 : 0 ≤ dnorm (2 * α) := abs_nonneg _
      have he : 0 ≤ 1 - dnorm (2 * α) ^ 2 / 20000 := by nlinarith
      have hC : 0 ≤ max (1.02 * K) 5 := le_max_of_le_right (by norm_num)
      calc ‖Sn n α‖ ≤ max (1.02 * K) 5 * Real.log ((n : ℝ) - 1) ^ 4 *
            ((n : ℝ) - 1) ^ (1 - dnorm (2 * α) ^ 2 / 20000) := hB
        _ ≤ max (1.02 * K) 5 * Real.log n ^ 4 * (n : ℝ) ^ (1 - dnorm (2 * α) ^ 2 / 20000) :=
            bound_mono hC (by linarith) (by linarith) he
        _ ≤ max (1.02 * K) 5 * Real.log n ^ 4 * (n : ℝ) ^ (1 - 1 / 88800 * dnorm (2 * α) ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith)
              (by nlinarith [sq_nonneg (dnorm (2 * α))])) (mul_nonneg hC (by positivity))
        _ ≤ KF * Real.log n ^ 4 * (n : ℝ) ^ (1 - 1 / 88800 * dnorm (2 * α) ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (le_max_left _ _) (by positivity)) (by positivity)
  · intro n R hn hrun α hα
    rw [Real.rpow_zero, mul_one, hlog4]
    have hs : 1 < n.size := Nat.lt_size.2 (by simpa using hn)
    have hR : 1 ≤ R := by
      by_contra h0
      obtain ⟨q, hq1, hq2, -⟩ := hrun 0 (by omega)
      omega
    rcases (show n = 2 ∨ 3 ≤ n by omega) with rfl | hn3
    · rw [Sn_two, norm_zero]
      exact mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
    · have hnQ : n < 2 ^ n.size := Nat.lt_size_self n
      have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      have hx : (2 : ℝ) ≤ (n : ℝ) - 1 := by linarith
      have hB := propBp_explicit hU hnQ hR hrun hx 0 hα
      rw [← Sn_eq_sum (by omega)] at hB
      have hP : 0 < Real.log ((n : ℝ) - 1) ^ 4 *
          ((n : ℝ) - 1) ^ (1 - 1 / (88800 * ((R : ℝ) + 5))) := by
        have : 0 < Real.log ((n : ℝ) - 1) := Real.log_pos (by linarith)
        positivity
      have hK : 0 ≤ 1.002 * K := nonneg_of_le_mul (norm_nonneg _) hP (hB.trans_eq (by ring))
      have he : 0 ≤ 1 - 1 / (88800 * ((R : ℝ) + 5)) := by
        have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
        have : 1 / (88800 * ((R : ℝ) + 5)) ≤ 1 := by
          rw [div_le_one (by positivity)]; nlinarith
        linarith
      calc ‖Sn n α‖ ≤ 1.002 * K * Real.log ((n : ℝ) - 1) ^ 4 *
            ((n : ℝ) - 1) ^ (1 - 1 / (88800 * ((R : ℝ) + 5))) := hB
        _ ≤ 1.002 * K * Real.log n ^ 4 * (n : ℝ) ^ (1 - 1 / (88800 * ((R : ℝ) + 5))) :=
            bound_mono hK (by linarith) (by linarith) he
        _ = 1.002 * K * Real.log n ^ 4 * (n : ℝ) ^ (1 - 1 / 88800 / ((R : ℝ) + 5)) := by
            rw [div_div]
        _ ≤ KF * Real.log n ^ 4 * (n : ℝ) ^ (1 - 1 / 88800 / ((R : ℝ) + 5)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (le_max_right _ _) (by positivity)) (by positivity)

/-- **Theorem U* gives Hypothesis U_fam** with `A = 0`, `B = 4`, `c = 1/88800` (Paper III,
Section 2.6, "Status"). -/
theorem HypUfam_of_ThmUstar (h : ThmUstar) : ∃ K, HypUfam K 0 4 (1 / 88800) :=
  ⟨_, HypUfam_of_HypUK (HypUK_of_ThmUstar h)⟩


end DigitSums

#print axioms DigitSums.HypU_of_ThmUstar
#print axioms DigitSums.KU_lt
#print axioms DigitSums.propB_explicit
#print axioms DigitSums.propB
#print axioms DigitSums.propB_of_ThmUstar
#print axioms DigitSums.KB_lt
#print axioms DigitSums.propBp_explicit
#print axioms DigitSums.propBpp_explicit
#print axioms DigitSums.HypUfam_of_HypUK
#print axioms DigitSums.HypUfam_of_ThmUstar
