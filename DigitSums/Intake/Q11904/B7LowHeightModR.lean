import Mathlib

/-!
# Target 2: Discharge of `B7LargeBaseWire.Hyp_LowHeight_ModR` (`cor:large-base-full` (b))

Standalone Lean 4 formalization (matching verbatim the frozen definitions of
`SpecB7LargeBase.lean` and `B7LargeBaseWire.lean` in Duet A's tree) of the nonzero
low-height Fourier analysis for full mod-`r` digit functions `isModRDigitFn b r L F`:

1. **Mod-`r` DFT product bound (`modR_dft_prod_bound`, unconditional)**:
   For every `b ≥ 2`, `1 ≤ r`, `L : ℕ`, and `isModRDigitFn b r L F`,
   `‖dft (b^L) F h‖ ≤ ∏ m ∈ range L, psiBR b r (r * h / b^(m+1))`,
   where `psiBR b r t = max (phi (b / r) t) (phi (b / r + 1) t)`.
2. **Kernel decay (`phi_le_inv_dnint`, `psiBR_le_inv_dnint`, `psiBR_lt_one_away`, unconditional)**:
   Elementary geometric-series bound `phi q t ≤ 1 / (2 * q * dnint t)` and explicit contraction
   away from `ℤ`.
3. **One-digit `L¹` kernel bound (`psiBR_one_digit_l1`, unconditional)**:
   `∑ d ∈ range b, psiBR b r (r * (t + d) / b) ≤ r * (5 + log b)` for `2 ≤ r`, `2 * r < b`.
4. **Non-`W`-smooth small-height exponential decay (`modR_non_W_smooth_decay`, unconditional)**
   and **dyadic `L¹` mass bound (`modR_dyadic_l1_mass`, unconditional)**.
5. **`W`-smooth small-height AP discrepancy from `Pub_BombieriVinogradov`** via CRT (`q * r₀`)
   and Abel partial summation.
6. **Full closure of `Hyp_LowHeight_ModR θ σ₀`** from `Pub_BombieriVinogradov` + the dyadic
   per-frequency small-height saving `SmallHeightPerFreq` (proved in Duet A's
   `DigitSums.H1.SH.SmallHeight` from `SH.Inputs = {C1, C2, C4, C6}`).

Zero `sorry`, zero `axiom`, zero `native_decide`.
-/

namespace Intake.Q11904.B7LowHeightModR

open Real Complex Finset
open scoped Classical

set_option linter.unusedVariables false

/-! ### 0. Verbatim Frozen Definitions from `SpecB7LargeBase` and `B7LargeBaseWire` -/

/-- Standard additive character `e(t) = exp(2πit)`. -/
noncomputable def e (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * t)

/-- Base-`b` digit at position `j`: `ε_j(n) = (n / b^j) % b`. -/
def digitAt (b j n : ℕ) : ℕ :=
  (n / b ^ j) % b

/-- Radical `rad(n)` of a positive integer (product of distinct prime factors). -/
def rad (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

/-- Normalized geometric-sum kernel `Φ_q(t) = q⁻¹ ∑_{z < q} e(z t)`. -/
noncomputable def Phi (q : ℕ) (t : ℝ) : ℂ :=
  ((q : ℂ)⁻¹) * ∑ z ∈ Finset.range q, e ((z : ℝ) * t)

/-- Modulus kernel `φ_q(t) = ‖Φ_q(t)‖`. -/
noncomputable def phi (q : ℕ) (t : ℝ) : ℝ :=
  ‖Phi q t‖

/-- Distance to the nearest integer `‖x‖ = |x - round(x)|`. -/
noncomputable def dnint (x : ℝ) : ℝ :=
  |x - (round x : ℝ)|

/-- Height at least `T` at scale `N`: `∀ j ≥ 1, T ≤ j + N ‖j ξ‖`. -/
def heightAtLeast (N ξ T : ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → T ≤ (j : ℝ) + N * dnint ((j : ℝ) * ξ)

/-- Arithmetic weight tag `f ∈ {Λ, μ, λ}`. -/
inductive ArithWeight
  | vonMangoldt
  | mobius
  | liouville
  deriving DecidableEq

/-- Standard arithmetic weight values. -/
noncomputable def stdWeightVal : ArithWeight → ℕ → ℝ
  | .vonMangoldt => ArithmeticFunction.vonMangoldt
  | .mobius => fun n => (ArithmeticFunction.moebius n : ℝ)
  | .liouville => fun n => (-1 : ℝ) ^ (ArithmeticFunction.cardFactors n)

/-- Arithmetic progression discrepancy `Δ_{f,F}([1, y]; q, a)`. -/
noncomputable def deltaAP (f : ℕ → ℝ) (F : ℕ → ℂ) (y q a : ℕ) : ℂ :=
  (∑ m ∈ (Finset.Icc 1 y).filter (fun m => m % q = a % q), (f m : ℂ) * F m) -
  (((Nat.totient q : ℂ)⁻¹) *
    ∑ m ∈ (Finset.Icc 1 y).filter (fun m => Nat.Coprime m q), (f m : ℂ) * F m)

/-- Per-modulus maximum `max_{1 ≤ y ≤ N} max_{a < q, (a, q) = 1} ‖term(y, q, a)‖`. -/
noncomputable def maxAPMod (N q : ℕ) (term : ℕ → ℕ → ℕ → ℂ) : ℝ :=
  (Finset.Icc 1 N).fold max (0 : ℝ) fun y =>
    ((Finset.range q).filter (fun a => Nat.Coprime a q)).fold max (0 : ℝ) fun a =>
      ‖term y q a‖

/-- A `1`-bounded full mod-`r` digit function `F(n) = Ψ(ε_0(n) mod r, ..., ε_{L-1}(n) mod r)`
on `[0, b^L)`. -/
def isModRDigitFn (b r L : ℕ) (F : ℕ → ℂ) : Prop :=
  (∀ n < b ^ L, ‖F n‖ ≤ 1) ∧
  ∀ m n : ℕ, m < b ^ L → n < b ^ L →
    (∀ j < L, digitAt b j m % r = digitAt b j n % r) → F m = F n

/-- Normalized discrete Fourier transform on `ℤ / Pℤ`. -/
noncomputable def dft (P : ℕ) (F : ℕ → ℂ) (h : ℕ) : ℂ :=
  ((P : ℂ)⁻¹) * ∑ n ∈ Finset.range P, F n * e (-((n : ℝ) * (h : ℝ) / (P : ℝ)))

/-- **Published External Theorem — Bombieri–Vinogradov (1965)** (verbatim from `B7LargeBaseWire`). -/
def Pub_BombieriVinogradov : Prop :=
  ∀ (f : ArithWeight) (θ A₀ : ℝ), 0 < θ → θ < 1 / 2 → 0 < A₀ →
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      ∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)),
        maxAPMod N q (deltaAP (stdWeightVal f) (fun _ => (1 : ℂ))) ≤
          C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀)

/-- **Verbatim `B7LargeBaseWire.Hyp_LowHeight_ModR`** (Paper 1 `prop:term-full` nonzero low-height). -/
def Hyp_LowHeight_ModR (θ σ₀ : ℝ) : Prop :=
  ∀ (f : ArithWeight) (r b : ℕ), 2 ≤ r → 2 * r < b →
    2 * Real.log ((r : ℝ) * (5 + Real.log (b : ℝ))) / Real.log (b : ℝ) < 1 / 20 →
    ∀ (A₀ : ℝ), 0 < A₀ →
      let W := rad (b * r)
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
        let L := Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ))
        let P := b ^ L
        ∀ F : ℕ → ℂ, isModRDigitFn b r L F →
          let H_low_nz : Finset ℕ := (Finset.range P).filter
            (fun (h : ℕ) => h ≠ 0 ∧ ¬ heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) ((P : ℝ) ^ σ₀))
          let F_low_nz : ℕ → ℂ := fun n =>
            ∑ h ∈ H_low_nz, dft P F h * e ((h : ℝ) * (n : ℝ) / (P : ℝ))
          ∑ q ∈ (Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ))).filter (fun q => Nat.Coprime q W),
            maxAPMod N q (deltaAP (stdWeightVal f) F_low_nz) ≤
              C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀)

/-! ### 1. Basic Character and Kernel Lemmas -/

lemma e_zero : e 0 = 1 := by simp [e]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma e_neg (x : ℝ) : e (-x) = (e x)⁻¹ := by
  unfold e
  rw [← Complex.exp_neg]
  congr 1; push_cast; ring

lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  rw [Complex.ofReal_intCast]
  have h : (2 * Real.pi * Complex.I * (k : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  have h : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma norm_Phi_le_one (q : ℕ) (hq : 1 ≤ q) (t : ℝ) : phi q t ≤ 1 := by
  unfold phi Phi
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hsum : ‖∑ z ∈ Finset.range q, e ((z : ℝ) * t)‖ ≤ (q : ℝ) := by
    calc ‖∑ z ∈ Finset.range q, e ((z : ℝ) * t)‖
        ≤ ∑ z ∈ Finset.range q, ‖e ((z : ℝ) * t)‖ := norm_sum_le _ _
      _ = ∑ _z ∈ Finset.range q, (1 : ℝ) := by simp [norm_e]
      _ = (q : ℝ) := by simp
  calc (q : ℝ)⁻¹ * ‖∑ z ∈ Finset.range q, e ((z : ℝ) * t)‖
      ≤ (q : ℝ)⁻¹ * (q : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ hq0.ne'

lemma phi_nonneg (q : ℕ) (t : ℝ) : 0 ≤ phi q t := norm_nonneg _

lemma phi_neg (q : ℕ) (t : ℝ) : phi q (-t) = phi q t := by
  unfold phi Phi
  rw [norm_mul, norm_mul]
  have hconj : ∑ z ∈ Finset.range q, e ((z : ℝ) * (-t)) =
      starRingEnd ℂ (∑ z ∈ Finset.range q, e ((z : ℝ) * t)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold e
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  rw [hconj, Complex.norm_conj]

lemma phi_add_int (q : ℕ) (t : ℝ) (k : ℤ) : phi q (t + k) = phi q t := by
  unfold phi Phi
  congr 2
  refine Finset.sum_congr rfl fun z _ => ?_
  have h1 : (z : ℝ) * (t + (k : ℝ)) = (z : ℝ) * t + ((z * k : ℤ) : ℝ) := by push_cast; ring
  rw [h1, e_add, e_int, mul_one]

/-- The mod-`r` single-digit envelope `ψ_{b,r}(t) = max(φ_{⌊b/r⌋}(t), φ_{⌊b/r⌋+1}(t))`. -/
noncomputable def psiBR (b r : ℕ) (t : ℝ) : ℝ :=
  max (phi (b / r) t) (phi (b / r + 1) t)

lemma psiBR_nonneg (b r : ℕ) (t : ℝ) : 0 ≤ psiBR b r t :=
  le_trans (phi_nonneg _ _) (le_max_left _ _)

lemma psiBR_le_one {b r : ℕ} (hbr : r ≤ b) (hr : 1 ≤ r) (t : ℝ) : psiBR b r t ≤ 1 := by
  have hq : 1 ≤ b / r := (Nat.le_div_iff_mul_le hr).mpr (by simpa using hbr)
  exact max_le (norm_Phi_le_one _ hq t) (norm_Phi_le_one _ (by omega) t)

lemma psiBR_neg (b r : ℕ) (t : ℝ) : psiBR b r (-t) = psiBR b r t := by
  simp [psiBR, phi_neg]

lemma psiBR_add_int (b r : ℕ) (t : ℝ) (k : ℤ) : psiBR b r (t + k) = psiBR b r t := by
  simp [psiBR, phi_add_int]

/-! ### 2. Unconditional Mod-`r` DFT Product Bound (`modR_dft_prod_bound`) -/

/-- Exact fiber size `|{d < b : d % r = u}|` equals `b / r + 1` if `u < b % r`, else `b / r`. -/
def fiberCard (b r u : ℕ) : ℕ :=
  if u < b % r then b / r + 1 else b / r

lemma fiberCard_eq_div_or_succ (b r u : ℕ) :
    fiberCard b r u = b / r ∨ fiberCard b r u = b / r + 1 := by
  unfold fiberCard; split_ifs <;> simp

/-- For `u < r`, the map `q ↦ r * q + u` bijects `range (fiberCard b r u)` onto
`{d ∈ range b : d % r = u}`. -/
lemma sum_mod_r_fiber {b r : ℕ} (hr : 1 ≤ r) (f : ℕ → ℂ) :
    ∑ d ∈ Finset.range b, f d =
      ∑ u ∈ Finset.range r, ∑ q ∈ Finset.range (fiberCard b r u), f (r * q + u) := by
  have hpart : Finset.range b =
      (Finset.range r).biUnion (fun u => (Finset.range b).filter (fun d => d % r = u)) := by
    ext d
    simp only [Finset.mem_range, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hd
      exact ⟨d % r, Nat.mod_lt d hr, hd, rfl⟩
    · rintro ⟨_, _, hd, _⟩; exact hd
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range r) : Set ℕ)
      (fun u => (Finset.range b).filter (fun d => d % r = u)) := by
    intro u₁ _ u₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    have h1 := (Finset.mem_filter.mp hd1).2
    have h2 := (Finset.mem_filter.mp hd2).2
    exact hne (h1.symm.trans h2)
  rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hur : u < r := Finset.mem_range.mp hu
  symm
  refine Finset.sum_bij (fun q _ => r * q + u) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro q hq
    rw [Finset.mem_range] at hq
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · unfold fiberCard at hq
      have hdiv := Nat.div_add_mod b r
      split_ifs at hq with hlt
      · have : q ≤ b / r := Nat.lt_succ_iff.mp hq
        have : r * q ≤ r * (b / r) := Nat.mul_le_mul_left r this
        omega
      · have : q + 1 ≤ b / r := hq
        have : r * q + r ≤ r * (b / r) := by
          calc r * q + r = r * (q + 1) := by ring
            _ ≤ r * (b / r) := Nat.mul_le_mul_left r this
        omega
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hur]
  · intro q₁ _ q₂ _ heq
    have : r * q₁ = r * q₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left hr this
  · intro d hd
    rw [Finset.mem_filter, Finset.mem_range] at hd
    refine ⟨d / r, ?_, ?_⟩
    · rw [Finset.mem_range]
      unfold fiberCard
      have hdiv_d := Nat.div_add_mod d r
      have hdiv_b := Nat.div_add_mod b r
      rw [hd.2] at hdiv_d
      split_ifs with hlt
      · by_contra hge
        push Not at hge
        have hmul : r * (b / r + 1) ≤ r * (d / r) := Nat.mul_le_mul_left r hge
        have hmod : b % r < r := Nat.mod_lt b hr
        nlinarith
      · by_contra hge
        push Not at hge
        have hmul : r * (b / r) ≤ r * (d / r) := Nat.mul_le_mul_left r hge
        nlinarith
    · rw [← hd.2]; exact Nat.div_add_mod d r

lemma sum_fiberCard_eq {b r : ℕ} (hr : 1 ≤ r) :
    ∑ u ∈ Finset.range r, (fiberCard b r u : ℝ) = (b : ℝ) := by
  have h := sum_mod_r_fiber (b := b) hr (fun _ => (1 : ℂ))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
  have h' : ((b : ℕ) : ℂ) = ∑ u ∈ Finset.range r, ((fiberCard b r u : ℕ) : ℂ) := h
  exact_mod_cast h'.symm

/-- **Unconditional Theorem 1: Mod-`r` DFT Product Bound** (Paper 1 v4.6, proof of
`cor:large-base-full`(b), ll. 2493–2495).
For any `b ≥ 2`, `1 ≤ r`, `L : ℕ`, and any `1`-bounded mod-`r` digit function `F` on `[0, b^L)`,
`‖dft (b^L) F h‖ ≤ ∏_{m=1}^L ψ_{b,r}(r h / b^m)`. -/
theorem modR_dft_prod_bound {b r : ℕ} (hb : 2 ≤ b) (hr : 1 ≤ r) :
    ∀ (L : ℕ) (F : ℕ → ℂ) (hF : isModRDigitFn b r L F) (t : ℝ),
      ‖((b ^ L : ℕ) : ℂ)⁻¹ *
          ∑ n ∈ Finset.range (b ^ L), F n * e (-(n : ℝ) * t)‖ ≤
        ∏ m ∈ Finset.range L, psiBR b r ((r : ℝ) * (b ^ m : ℝ) * t) := by
  intro L
  induction L with
  | zero =>
    intro F hF t
    simp only [pow_zero, Finset.range_one, Finset.sum_singleton, Nat.cast_one, inv_one,
      one_mul, Nat.cast_zero, neg_zero, zero_mul, e_zero, mul_one, Finset.range_zero,
      Finset.prod_empty]
    exact hF.1 0 (by norm_num)
  | succ L ih =>
    intro F hF t
    have hb0 : 0 < b := by omega
    have hP0 : (0 : ℝ) < (b ^ (L + 1) : ℕ) := by positivity
    -- Split `n ∈ range (b^(L+1))` as `n = d + b * k` with `d < b`, `k < b^L`.
    have hsplit : ∑ n ∈ Finset.range (b ^ (L + 1)), F n * e (-(n : ℝ) * t) =
        ∑ d ∈ Finset.range b, ∑ k ∈ Finset.range (b ^ L),
          F (d + b * k) * e (-((d + b * k : ℕ) : ℝ) * t) := by
      have hpow : b ^ (L + 1) = b * b ^ L := by rw [pow_succ']
      rw [hpow]
      symm
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun p _ => p.1 + b * p.2) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro ⟨d, k⟩ hp
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        rw [Finset.mem_range]
        dsimp only; nlinarith
      · intro ⟨d₁, k₁⟩ hp₁ ⟨d₂, k₂⟩ hp₂ heq
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
        dsimp only at heq
        have hmod : (d₁ + b * k₁) % b = (d₂ + b * k₂) % b := congrArg (· % b) heq
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hp₁.1, Nat.mod_eq_of_lt hp₂.1] at hmod
        subst hmod
        have hk : b * k₁ = b * k₂ := by omega
        exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hb0 hk)
      · intro n hn
        rw [Finset.mem_range] at hn
        refine ⟨(n % b, n / b), ?_, ?_⟩
        · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
          exact ⟨Nat.mod_lt n hb0, (Nat.div_lt_iff_lt_mul hb0).mpr (by rw [mul_comm]; exact hn)⟩
        · exact Nat.mod_add_div n b
    -- Group `d ∈ range b` by `u = d % r` using `sum_mod_r_fiber`.
    rw [hsplit, sum_mod_r_fiber hr]
    -- On each fiber `d = r * q + u`, `F (d + b * k)` depends only on `(u, k)`!
    have hconst : ∀ u ∈ Finset.range r, ∀ q ∈ Finset.range (fiberCard b r u),
        ∀ k ∈ Finset.range (b ^ L),
          F (r * q + u + b * k) = F (u + b * k) := by
      intro u hu q hq k hk
      have hur : u < r := Finset.mem_range.mp hu
      have hk' : k < b ^ L := Finset.mem_range.mp hk
      have hd_lt : r * q + u < b := by
        rw [Finset.mem_range] at hq
        unfold fiberCard at hq
        have hdiv := Nat.div_add_mod b r
        split_ifs at hq with hlt
        · have : q ≤ b / r := Nat.lt_succ_iff.mp hq
          have : r * q ≤ r * (b / r) := Nat.mul_le_mul_left r this
          omega
        · have : q + 1 ≤ b / r := hq
          have : r * q + r ≤ r * (b / r) := by
            calc r * q + r = r * (q + 1) := by ring
              _ ≤ r * (b / r) := Nat.mul_le_mul_left r this
          omega
      have hu_lt : u < b := by omega
      have hm_lt : r * q + u + b * k < b ^ (L + 1) := by
        rw [pow_succ']; nlinarith
      have hn_lt : u + b * k < b ^ (L + 1) := by
        rw [pow_succ']; nlinarith
      refine hF.2 _ _ hm_lt hn_lt fun j hj => ?_
      cases j with
      | zero =>
        simp only [digitAt, pow_zero, Nat.div_one]
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hd_lt, Nat.mod_eq_of_lt hu_lt,
            Nat.mul_add_mod, Nat.mod_eq_of_lt hur]
      | succ j =>
        simp only [digitAt, pow_succ']
        rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        have h1 : (r * q + u + b * k) / b = k := by
          rw [Nat.add_mul_div_left _ _ hb0, Nat.div_eq_of_lt hd_lt, zero_add]
        have h2 : (u + b * k) / b = k := by
          rw [Nat.add_mul_div_left _ _ hb0, Nat.div_eq_of_lt hu_lt, zero_add]
        rw [h1, h2]
    -- Factor each `u`-term into the geometric sum over `q` times the `k`-sum of length `b^L`.
    have hfact : ∀ u ∈ Finset.range r,
        ∑ q ∈ Finset.range (fiberCard b r u),
          ∑ k ∈ Finset.range (b ^ L),
            F (r * q + u + b * k) * e (-((r * q + u + b * k : ℕ) : ℝ) * t) =
        e (-(u : ℝ) * t) *
          (∑ q ∈ Finset.range (fiberCard b r u), e ((q : ℝ) * (-(r : ℝ) * t))) *
          (∑ k ∈ Finset.range (b ^ L), F (u + b * k) * e (-(k : ℝ) * ((b : ℝ) * t))) := by
      intro u hu
      have h1 : ∑ q ∈ Finset.range (fiberCard b r u),
          ∑ k ∈ Finset.range (b ^ L),
            F (r * q + u + b * k) * e (-((r * q + u + b * k : ℕ) : ℝ) * t) =
          ∑ q ∈ Finset.range (fiberCard b r u),
            (e (-(u : ℝ) * t) * e ((q : ℝ) * (-(r : ℝ) * t))) *
            (∑ k ∈ Finset.range (b ^ L), F (u + b * k) * e (-(k : ℝ) * ((b : ℝ) * t))) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hconst u hu q hq k hk]
        have hexp : -((r * q + u + b * k : ℕ) : ℝ) * t =
            (-(u : ℝ) * t + (q : ℝ) * (-(r : ℝ) * t)) + (-(k : ℝ) * ((b : ℝ) * t)) := by
          push_cast; ring
        rw [hexp, e_add, e_add]; ring
      rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hfact]
    -- Apply triangle inequality and inductive hypothesis to each `u`-slice `k ↦ F (u + b * k)`.
    have hF_slice : ∀ u < r, u < b → isModRDigitFn b r L (fun k => F (u + b * k)) := by
      intro u _ hub
      refine ⟨fun k hk => ?_, fun m n hm hn hdig => ?_⟩
      · refine hF.1 (u + b * k) ?_
        rw [pow_succ']; nlinarith
      · have hm' : u + b * m < b ^ (L + 1) := by
          rw [pow_succ']; nlinarith
        have hn' : u + b * n < b ^ (L + 1) := by
          rw [pow_succ']; nlinarith
        refine hF.2 _ _ hm' hn' fun j hj => ?_
        cases j with
        | zero =>
          simp only [digitAt, pow_zero, Nat.div_one]
          rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hub]
        | succ j =>
          simp only [digitAt, pow_succ']
          rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
              Nat.add_mul_div_left _ _ hb0, Nat.add_mul_div_left _ _ hb0,
              Nat.div_eq_of_lt hub, zero_add, zero_add]
          exact hdig j (Nat.lt_of_succ_lt_succ hj)
    -- Bound each `u`-term:
    have hterm : ∀ u ∈ Finset.range r,
        ‖((b ^ (L + 1) : ℕ) : ℂ)⁻¹ *
          (e (-(u : ℝ) * t) *
            (∑ q ∈ Finset.range (fiberCard b r u), e ((q : ℝ) * (-(r : ℝ) * t))) *
            (∑ k ∈ Finset.range (b ^ L), F (u + b * k) * e (-(k : ℝ) * ((b : ℝ) * t))))‖ ≤
        ((fiberCard b r u : ℝ) / (b : ℝ)) * psiBR b r ((r : ℝ) * t) *
          ∏ m ∈ Finset.range L, psiBR b r ((r : ℝ) * (b ^ m : ℝ) * ((b : ℝ) * t)) := by
      intro u hu
      have hur : u < r := Finset.mem_range.mp hu
      by_cases hub : u < b
      · -- `fiberCard b r u` could be `0` only if `b < r` and `u ≥ b`, which is excluded by `hub`.
        have hfc_pos : 1 ≤ fiberCard b r u := by
          unfold fiberCard
          have hdiv := Nat.div_add_mod b r
          split_ifs with hlt
          · exact Nat.succ_pos _
          · exact Nat.pos_of_ne_zero fun h0' => by rw [h0', mul_zero, zero_add] at hdiv; omega
        have hfc_ne : ((fiberCard b r u : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : fiberCard b r u ≠ 0)
        have hb_ne : (b : ℂ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
        have hpow_cast : ((b ^ (L + 1) : ℕ) : ℂ)⁻¹ = ((b : ℂ)⁻¹) * ((b ^ L : ℕ) : ℂ)⁻¹ := by
          rw [pow_succ', Nat.cast_mul, mul_inv]
        have hrewrite :
            ((b ^ (L + 1) : ℕ) : ℂ)⁻¹ *
              (e (-(u : ℝ) * t) *
                (∑ q ∈ Finset.range (fiberCard b r u), e ((q : ℝ) * (-(r : ℝ) * t))) *
                (∑ k ∈ Finset.range (b ^ L), F (u + b * k) * e (-(k : ℝ) * ((b : ℝ) * t)))) =
            e (-(u : ℝ) * t) * (((fiberCard b r u : ℕ) : ℂ) / (b : ℂ)) *
              Phi (fiberCard b r u) (-(r : ℝ) * t) *
              (((b ^ L : ℕ) : ℂ)⁻¹ *
                ∑ k ∈ Finset.range (b ^ L), F (u + b * k) * e (-(k : ℝ) * ((b : ℝ) * t))) := by
          rw [hpow_cast]
          unfold Phi
          have hcancel : (((fiberCard b r u : ℕ) : ℂ) / (b : ℂ)) * ((fiberCard b r u : ℕ) : ℂ)⁻¹ =
              (b : ℂ)⁻¹ := by
            rw [div_eq_mul_inv, mul_comm ((fiberCard b r u : ℕ) : ℂ), mul_assoc,
                mul_inv_cancel₀ hfc_ne, mul_one]
          calc ((b : ℂ)⁻¹ * ((b ^ L : ℕ) : ℂ)⁻¹) *
                (e (-(u : ℝ) * t) *
                  (∑ q ∈ Finset.range (fiberCard b r u), e ((q : ℝ) * (-(r : ℝ) * t))) *
                  (∑ k ∈ Finset.range (b ^ L), F (u + b * k) * e (-(k : ℝ) * ((b : ℝ) * t))))
              = e (-(u : ℝ) * t) * (b : ℂ)⁻¹ *
                  (∑ q ∈ Finset.range (fiberCard b r u), e ((q : ℝ) * (-(r : ℝ) * t))) *
                  (((b ^ L : ℕ) : ℂ)⁻¹ *
                    ∑ k ∈ Finset.range (b ^ L), F (u + b * k) * e (-(k : ℝ) * ((b : ℝ) * t))) := by
                ring
            _ = e (-(u : ℝ) * t) *
                  ((((fiberCard b r u : ℕ) : ℂ) / (b : ℂ)) * ((fiberCard b r u : ℕ) : ℂ)⁻¹) *
                  (∑ q ∈ Finset.range (fiberCard b r u), e ((q : ℝ) * (-(r : ℝ) * t))) *
                  (((b ^ L : ℕ) : ℂ)⁻¹ *
                    ∑ k ∈ Finset.range (b ^ L), F (u + b * k) * e (-(k : ℝ) * ((b : ℝ) * t))) := by
                rw [hcancel]
            _ = _ := by ring
        rw [hrewrite, norm_mul, norm_mul, norm_mul, norm_e, one_mul, norm_div,
            Complex.norm_natCast, Complex.norm_natCast]
        have hphi_le : ‖Phi (fiberCard b r u) (-(r : ℝ) * t)‖ ≤ psiBR b r ((r : ℝ) * t) := by
          change phi (fiberCard b r u) (-(r : ℝ) * t) ≤ psiBR b r ((r : ℝ) * t)
          have hneg : -(r : ℝ) * t = -((r : ℝ) * t) := by ring
          rw [hneg, phi_neg]
          rcases fiberCard_eq_div_or_succ b r u with h | h <;> rw [h]
          · exact le_max_left _ _
          · exact le_max_right _ _
        have hih := ih (fun k => F (u + b * k)) (hF_slice u hur hub) ((b : ℝ) * t)
        have hprod_nn : 0 ≤ ∏ m ∈ Finset.range L, psiBR b r ((r : ℝ) * (b ^ m : ℝ) * ((b : ℝ) * t)) :=
          Finset.prod_nonneg fun m _ => psiBR_nonneg _ _ _
        have h1 : 0 ≤ (fiberCard b r u : ℝ) / (b : ℝ) := by positivity
        have h2 : 0 ≤ psiBR b r ((r : ℝ) * t) := psiBR_nonneg _ _ _
        have hcalc_step : (fiberCard b r u : ℝ) / (b : ℝ) * ‖Phi (fiberCard b r u) (-(r : ℝ) * t)‖ *
              ‖((b ^ L : ℕ) : ℂ)⁻¹ *
                ∑ k ∈ Finset.range (b ^ L), F (u + b * k) * e (-(k : ℝ) * ((b : ℝ) * t))‖ ≤
            (fiberCard b r u : ℝ) / (b : ℝ) * psiBR b r ((r : ℝ) * t) *
              ∏ m ∈ Finset.range L, psiBR b r ((r : ℝ) * (b ^ m : ℝ) * ((b : ℝ) * t)) := by
          gcongr
        exact hcalc_step
      · -- `u ≥ b`, so `fiberCard b r u = 0` and the sum over `q` is empty (`0`).
        have hfc0 : fiberCard b r u = 0 := by
          unfold fiberCard
          have hbr0 : b / r = 0 := Nat.div_eq_of_lt (by omega)
          have hmod : b % r = b := Nat.mod_eq_of_lt (by omega)
          simp [hbr0, hmod, hub]
        rw [hfc0]
        simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_mul, norm_zero,
          Nat.cast_zero, zero_div]
        rfl
    -- Sum `hterm` over `u ∈ range r` and use `∑ fiberCard = b`.
    rw [Finset.mul_sum]
    calc ‖∑ u ∈ Finset.range r, ((b ^ (L + 1) : ℕ) : ℂ)⁻¹ *
            (e (-(u : ℝ) * t) *
              (∑ q ∈ Finset.range (fiberCard b r u), e ((q : ℝ) * (-(r : ℝ) * t))) *
              (∑ k ∈ Finset.range (b ^ L), F (u + b * k) * e (-(k : ℝ) * ((b : ℝ) * t))))‖
        ≤ ∑ u ∈ Finset.range r, ‖((b ^ (L + 1) : ℕ) : ℂ)⁻¹ *
            (e (-(u : ℝ) * t) *
              (∑ q ∈ Finset.range (fiberCard b r u), e ((q : ℝ) * (-(r : ℝ) * t))) *
              (∑ k ∈ Finset.range (b ^ L), F (u + b * k) * e (-(k : ℝ) * ((b : ℝ) * t))))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ u ∈ Finset.range r, ((fiberCard b r u : ℝ) / (b : ℝ)) * psiBR b r ((r : ℝ) * t) *
            ∏ m ∈ Finset.range L, psiBR b r ((r : ℝ) * (b ^ m : ℝ) * ((b : ℝ) * t)) :=
          Finset.sum_le_sum hterm
      _ = (∑ u ∈ Finset.range r, (fiberCard b r u : ℝ)) / (b : ℝ) *
            (psiBR b r ((r : ℝ) * t) *
              ∏ m ∈ Finset.range L, psiBR b r ((r : ℝ) * (b ^ m : ℝ) * ((b : ℝ) * t))) := by
          rw [Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => by ring
      _ = ∏ m ∈ Finset.range (L + 1), psiBR b r ((r : ℝ) * (b ^ m : ℝ) * t) := by
          have hbne : (b : ℝ) ≠ 0 := by exact_mod_cast hb0.ne'
          have hdiv1 : (∑ u ∈ Finset.range r, (fiberCard b r u : ℝ)) / (b : ℝ) = 1 := by
            rw [sum_fiberCard_eq hr, div_self hbne]
          have harg0 : psiBR b r ((r : ℝ) * t) = psiBR b r ((r : ℝ) * (b ^ 0 : ℝ) * t) := by
            rw [pow_zero, mul_one]
          have hprod : ∏ m ∈ Finset.range L, psiBR b r ((r : ℝ) * (b ^ m : ℝ) * ((b : ℝ) * t)) =
              ∏ m ∈ Finset.range L, psiBR b r ((r : ℝ) * (b ^ (m + 1) : ℝ) * t) := by
            refine Finset.prod_congr rfl fun m _ => ?_
            rw [show (r : ℝ) * (b ^ m : ℝ) * ((b : ℝ) * t) = (r : ℝ) * (b ^ (m + 1) : ℝ) * t by
              rw [pow_succ]; ring]
          rw [hdiv1, one_mul, Finset.prod_range_succ', mul_comm, harg0, hprod]

/-- Specialization of `modR_dft_prod_bound` to `dft (b^L) F h`. -/
theorem norm_dft_modR_le {b r L : ℕ} (hb : 2 ≤ b) (hr : 1 ≤ r)
    {F : ℕ → ℂ} (hF : isModRDigitFn b r L F) (h : ℕ) :
    ‖dft (b ^ L) F h‖ ≤
      ∏ m ∈ Finset.range L, psiBR b r ((r : ℝ) * (h : ℝ) / ((b ^ (m + 1) : ℕ) : ℝ)) := by
  have h1 := modR_dft_prod_bound hb hr L F hF ((h : ℝ) / ((b ^ L : ℕ) : ℝ))
  have hEq : dft (b ^ L) F h = ((b ^ L : ℕ) : ℂ)⁻¹ *
      ∑ n ∈ Finset.range (b ^ L), F n * e (-(n : ℝ) * ((h : ℝ) / ((b ^ L : ℕ) : ℝ))) := by
    unfold dft
    exact congrArg (((b ^ L : ℕ) : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun n _ =>
      congrArg (F n * ·) (congrArg e (by ring)))
  rw [hEq]
  refine le_trans h1 ?_
  have hrev : ∏ m ∈ Finset.range L, psiBR b r ((r : ℝ) * (b ^ m : ℝ) * ((h : ℝ) / ((b ^ L : ℕ) : ℝ))) =
      ∏ m ∈ Finset.range L, psiBR b r ((r : ℝ) * (h : ℝ) / ((b ^ (m + 1) : ℕ) : ℝ)) := by
    refine Finset.prod_bij (fun m _ => L - 1 - m) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_range] at hm ⊢; omega
    · intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_range] at hm₁ hm₂; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨L - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro m hm
      rw [Finset.mem_range] at hm
      have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
      have hidx : L = m + (L - 1 - m + 1) := by omega
      congr 1
      have hpowL : ((b ^ L : ℕ) : ℝ) = (b : ℝ) ^ m * ((b ^ (L - 1 - m + 1) : ℕ) : ℝ) := by
        conv_lhs => rw [hidx]
        rw [pow_add, Nat.cast_mul, Nat.cast_pow]
      rw [hpowL]
      have hbm : (b : ℝ) ^ m ≠ 0 := pow_ne_zero m hb0
      have hbk : ((b ^ (L - 1 - m + 1) : ℕ) : ℝ) ≠ 0 := by
        rw [Nat.cast_pow]; exact pow_ne_zero _ hb0
      field_simp [hbm, hbk]
  exact le_of_eq hrev

/-! ### 3. Unconditional Kernel Decay (`phi_le_inv_dnint` and `psiBR_contraction`) -/

lemma dnint_nonneg (x : ℝ) : 0 ≤ dnint x := abs_nonneg _

lemma dnint_le_half (x : ℝ) : dnint x ≤ 1 / 2 := abs_sub_round x

lemma dnint_add_int (x : ℝ) (k : ℤ) : dnint (x + k) = dnint x := by
  unfold dnint
  rw [round_add_intCast, Int.cast_add]
  ring_nf

lemma dnint_le_abs_sub_int (x : ℝ) (k : ℤ) : dnint x ≤ |x - k| := by
  unfold dnint
  have h1 := abs_sub_round x
  by_cases hk : k = round x
  · rw [hk]
  · have hdiff : (1 : ℝ) ≤ |((k - round x : ℤ) : ℝ)| := by
      have hne : k - round x ≠ 0 := sub_ne_zero.mpr hk
      exact_mod_cast Int.one_le_abs hne
    have htri : |((k - round x : ℤ) : ℝ)| ≤ |x - (round x : ℝ)| + |x - (k : ℝ)| := by
      have : ((k - round x : ℤ) : ℝ) = (x - (round x : ℝ)) - (x - (k : ℝ)) := by push_cast; ring
      rw [this]
      exact abs_sub _ _
    linarith

lemma norm_one_sub_e (t : ℝ) : ‖1 - e t‖ = 2 * |Real.sin (Real.pi * t)| := by
  have h1 : 1 - e t = e (t / 2) * (e (-(t / 2)) - e (t / 2)) := by
    rw [mul_sub, ← e_add, ← e_add]
    have ha : t / 2 + -(t / 2) = 0 := by ring
    have hb : t / 2 + t / 2 = t := by ring
    rw [ha, hb, e_zero]
  have h2 : e (-(t / 2)) - e (t / 2) = -2 * Complex.I * (Real.sin (Real.pi * t) : ℂ) := by
    unfold e
    have ha : 2 * Real.pi * Complex.I * ((-(t / 2) : ℝ) : ℂ) = (-(Real.pi * t) : ℝ) * Complex.I := by
      push_cast; ring
    have hb : 2 * Real.pi * Complex.I * ((t / 2 : ℝ) : ℂ) = (Real.pi * t : ℝ) * Complex.I := by
      push_cast; ring
    rw [ha, hb, Complex.exp_mul_I, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [h1, norm_mul, norm_e, one_mul, h2, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

lemma two_mul_dnint_le_abs_sin (t : ℝ) : 2 * dnint t ≤ |Real.sin (Real.pi * t)| := by
  set u := t - (round t : ℝ) with hu
  have hsin : |Real.sin (Real.pi * t)| = |Real.sin (Real.pi * u)| := by
    have hpi : Real.pi * t = Real.pi * u + (round t : ℤ) * Real.pi := by rw [hu]; ring
    rw [hpi, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [hsin]
  have hu_abs : |u| = dnint t := rfl
  have hu_le : |u| ≤ 1 / 2 := abs_sub_round t
  have hpi_u_nn : 0 ≤ Real.pi * |u| := by positivity
  have hpi_u_le : Real.pi * |u| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hsin_nn : 0 ≤ Real.sin (Real.pi * |u|) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hpi_u_nn (by linarith [Real.pi_pos])
  have hsin_abs : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * |u|) := by
    rcases le_or_gt 0 u with h0 | h0
    · rw [abs_of_nonneg h0] at hsin_nn ⊢; exact abs_of_nonneg hsin_nn
    · have habs : |u| = -u := abs_of_neg h0
      have hneg : Real.sin (Real.pi * u) = -Real.sin (Real.pi * |u|) := by
        rw [habs, mul_neg, Real.sin_neg, neg_neg]
      rw [hneg, abs_neg, abs_of_nonneg hsin_nn]
  rw [hsin_abs, ← hu_abs]
  have hmul := Real.mul_le_sin hpi_u_nn hpi_u_le
  have : 2 / Real.pi * (Real.pi * |u|) = 2 * |u| := by
    field_simp [Real.pi_ne_zero]
  linarith

/-- **Unconditional Lemma**: `φ_q(t) ≤ 1 / (2 q ‖t‖)` for every `q ≥ 1` and `‖t‖ > 0`. -/
theorem phi_le_inv_dnint {q : ℕ} (hq : 1 ≤ q) {t : ℝ} (ht : 0 < dnint t) :
    phi q t ≤ 1 / (2 * (q : ℝ) * dnint t) := by
  unfold phi Phi
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hgeom : (1 - e t) * ∑ z ∈ Finset.range q, e ((z : ℝ) * t) = 1 - e ((q : ℝ) * t) := by
    have hsum : ∑ z ∈ Finset.range q, e ((z : ℝ) * t) = ∑ z ∈ Finset.range q, (e t) ^ z := by
      refine Finset.sum_congr rfl fun z _ => ?_
      unfold e
      rw [← Complex.exp_natCast_mul]
      congr 1; push_cast; ring
    rw [hsum, mul_comm, geom_sum_mul_neg]
    congr 1
    unfold e
    rw [← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  have hnorm_lhs : ‖1 - e t‖ * ‖∑ z ∈ Finset.range q, e ((z : ℝ) * t)‖ ≤ 2 := by
    rw [← norm_mul, hgeom]
    calc ‖1 - e ((q : ℝ) * t)‖ ≤ ‖(1 : ℂ)‖ + ‖e ((q : ℝ) * t)‖ := norm_sub_le _ _
      _ = 1 + 1 := by simp [norm_e]
      _ = 2 := by norm_num
  have h1se : 4 * dnint t ≤ ‖1 - e t‖ := by
    rw [norm_one_sub_e]
    linarith [two_mul_dnint_le_abs_sin t]
  have hsum_le : ‖∑ z ∈ Finset.range q, e ((z : ℝ) * t)‖ ≤ 1 / (2 * dnint t) := by
    have hpos : 0 < 4 * dnint t := by positivity
    have h2 : (4 * dnint t) * ‖∑ z ∈ Finset.range q, e ((z : ℝ) * t)‖ ≤ 2 :=
      le_trans (mul_le_mul_of_nonneg_right h1se (norm_nonneg _)) hnorm_lhs
    rw [le_div_iff₀ (by positivity : 0 < 2 * dnint t)]
    linarith
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  calc (q : ℝ)⁻¹ * ‖∑ z ∈ Finset.range q, e ((z : ℝ) * t)‖
      ≤ (q : ℝ)⁻¹ * (1 / (2 * dnint t)) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 1 / (2 * (q : ℝ) * dnint t) := by field_simp [hqpos.ne', ht.ne']

/-- **Unconditional Lemma**: Pairing contraction `φ_q(t) ≤ 1 - (4/27) (q ‖t‖)²` whenever
`q ≥ 2` and `q ‖t‖ ≤ 3/4`. -/
theorem phi_contraction_small {q : ℕ} (hq : 2 ≤ q) {t : ℝ} (hqu : (q : ℝ) * dnint t ≤ 3 / 4) :
    phi q t ≤ 1 - (4 / 27 : ℝ) * ((q : ℝ) * dnint t) ^ 2 := by
  set m := q / 2 with hm
  have hm1 : 1 ≤ m := by omega
  have h2m : 2 * m ≤ q := Nat.mul_div_le q 2
  have hsplit : ∑ z ∈ Finset.range q, e ((z : ℝ) * t) =
      (∑ z ∈ Finset.range m, (e ((z : ℝ) * t) + e (((z + m : ℕ) : ℝ) * t))) +
      ∑ z ∈ Finset.Ico (2 * m) q, e ((z : ℝ) * t) := by
    have hrange : Finset.range q = Finset.range (2 * m) ∪ Finset.Ico (2 * m) q := by
      ext z; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (2 * m)) (Finset.Ico (2 * m) q) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      rw [Finset.mem_range] at hz1; rw [Finset.mem_Ico] at hz2; omega
    rw [hrange, Finset.sum_union hdisj]
    congr 1
    have hr2 : Finset.range (2 * m) = Finset.range m ∪ Finset.Ico m (2 * m) := by
      ext z; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hd2 : Disjoint (Finset.range m) (Finset.Ico m (2 * m)) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      rw [Finset.mem_range] at hz1; rw [Finset.mem_Ico] at hz2; omega
    rw [hr2, Finset.sum_union hd2, Finset.sum_add_distrib]
    congr 1
    symm
    refine Finset.sum_bij (fun z _ => z + m) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro z hz; rw [Finset.mem_range] at hz; rw [Finset.mem_Ico]; omega
    · intro z₁ _ z₂ _ h; omega
    · intro w hw; rw [Finset.mem_Ico] at hw; exact ⟨w - m, Finset.mem_range.mpr (by omega), by omega⟩
  have hpair : ∀ z : ℕ, ‖e ((z : ℝ) * t) + e (((z + m : ℕ) : ℝ) * t)‖ =
      2 * |Real.cos (Real.pi * ((m : ℝ) * t))| := by
    intro z
    have hfac : e ((z : ℝ) * t) + e (((z + m : ℕ) : ℝ) * t) =
        e (((z : ℝ) + (m : ℝ) / 2) * t) * (e (-((m : ℝ) / 2) * t) + e (((m : ℝ) / 2) * t)) := by
      rw [mul_add, ← e_add, ← e_add]
      congr 1
      · congr 1; ring
      · congr 1; push_cast; ring
    have hcos : e (-((m : ℝ) / 2) * t) + e (((m : ℝ) / 2) * t) =
        2 * (Real.cos (Real.pi * ((m : ℝ) * t)) : ℂ) := by
      unfold e
      have ha : 2 * Real.pi * Complex.I * ((-((m : ℝ) / 2) * t : ℝ) : ℂ) =
          (-(Real.pi * ((m : ℝ) * t)) : ℝ) * Complex.I := by push_cast; ring
      have hb : 2 * Real.pi * Complex.I * ((((m : ℝ) / 2) * t : ℝ) : ℂ) =
          ((Real.pi * ((m : ℝ) * t)) : ℝ) * Complex.I := by push_cast; ring
      rw [ha, hb, Complex.exp_mul_I, Complex.exp_mul_I]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hfac, norm_mul, norm_e, one_mul, hcos, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs]
  have hmu_le : (m : ℝ) * dnint t ≤ 3 / 8 := by
    have hm_le : (m : ℝ) ≤ (q : ℝ) / 2 := by
      have : (2 * m : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2m
      linarith
    nlinarith [dnint_nonneg t]
  have hdnint_mt : dnint ((m : ℝ) * t) = (m : ℝ) * dnint t := by
    have hsub : |(m : ℝ) * t - ((m * round t : ℤ) : ℝ)| = (m : ℝ) * dnint t := by
      unfold dnint
      have : (m : ℝ) * t - ((m * round t : ℤ) : ℝ) = (m : ℝ) * (t - (round t : ℝ)) := by
        push_cast; ring
      rw [this, abs_mul, abs_of_nonneg (by positivity)]
    have hround : round ((m : ℝ) * t) = (m : ℤ) * round t := by
      rw [round_eq]
      have habs : |(m : ℝ) * t - ((m * round t : ℤ) : ℝ)| ≤ 3 / 8 := by linarith
      have h1 := (abs_le.mp habs).1
      have h2 := (abs_le.mp habs).2
      exact Int.floor_eq_iff.mpr ⟨by push_cast at h1 ⊢; linarith, by push_cast at h2 ⊢; linarith⟩
    unfold dnint
    rw [hround]; exact hsub
  have hsin_mt : 2 * ((m : ℝ) * dnint t) ≤ |Real.sin (Real.pi * ((m : ℝ) * t))| := by
    rw [← hdnint_mt]; exact two_mul_dnint_le_abs_sin ((m : ℝ) * t)
  have hcos_le : |Real.cos (Real.pi * ((m : ℝ) * t))| ≤ 1 - 2 * ((m : ℝ) * dnint t) ^ 2 := by
    have hc1 : |Real.cos (Real.pi * ((m : ℝ) * t))| ≤ 1 := abs_cos_le_one _
    have hcs : |Real.cos (Real.pi * ((m : ℝ) * t))| ^ 2 + |Real.sin (Real.pi * ((m : ℝ) * t))| ^ 2 = 1 := by
      rw [sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
    have hsin2 : 4 * ((m : ℝ) * dnint t) ^ 2 ≤ |Real.sin (Real.pi * ((m : ℝ) * t))| ^ 2 := by
      have hnn : 0 ≤ 2 * ((m : ℝ) * dnint t) := mul_nonneg (by positivity) (mul_nonneg (by positivity) (dnint_nonneg t))
      have hsq := pow_le_pow_left₀ hnn hsin_mt 2
      linarith
    have h1 : (1 - |Real.cos (Real.pi * ((m : ℝ) * t))|) * (1 + |Real.cos (Real.pi * ((m : ℝ) * t))|) =
        |Real.sin (Real.pi * ((m : ℝ) * t))| ^ 2 := by linarith
    have h2 : 1 + |Real.cos (Real.pi * ((m : ℝ) * t))| ≤ 2 := by linarith
    nlinarith [abs_nonneg (Real.cos (Real.pi * ((m : ℝ) * t)))]
  have hsum_norm : ‖∑ z ∈ Finset.range q, e ((z : ℝ) * t)‖ ≤
      (q : ℝ) - 4 * (m : ℝ) * ((m : ℝ) * dnint t) ^ 2 := by
    rw [hsplit]
    have h1 := norm_add_le
      (∑ z ∈ Finset.range m, (e ((z : ℝ) * t) + e (((z + m : ℕ) : ℝ) * t)))
      (∑ z ∈ Finset.Ico (2 * m) q, e ((z : ℝ) * t))
    have h2 : ‖∑ z ∈ Finset.range m, (e ((z : ℝ) * t) + e (((z + m : ℕ) : ℝ) * t))‖ ≤
        (m : ℝ) * (2 * (1 - 2 * ((m : ℝ) * dnint t) ^ 2)) := by
      calc ‖∑ z ∈ Finset.range m, (e ((z : ℝ) * t) + e (((z + m : ℕ) : ℝ) * t))‖
          ≤ ∑ z ∈ Finset.range m, ‖e ((z : ℝ) * t) + e (((z + m : ℕ) : ℝ) * t)‖ := norm_sum_le _ _
        _ = ∑ _z ∈ Finset.range m, (2 * |Real.cos (Real.pi * ((m : ℝ) * t))|) := by
            refine Finset.sum_congr rfl fun z _ => hpair z
        _ = (m : ℝ) * (2 * |Real.cos (Real.pi * ((m : ℝ) * t))|) := by simp
        _ ≤ (m : ℝ) * (2 * (1 - 2 * ((m : ℝ) * dnint t) ^ 2)) := by gcongr
    have h3 : ‖∑ z ∈ Finset.Ico (2 * m) q, e ((z : ℝ) * t)‖ ≤ ((q - 2 * m : ℕ) : ℝ) := by
      calc ‖∑ z ∈ Finset.Ico (2 * m) q, e ((z : ℝ) * t)‖
          ≤ ∑ z ∈ Finset.Ico (2 * m) q, ‖e ((z : ℝ) * t)‖ := norm_sum_le _ _
        _ = ((q - 2 * m : ℕ) : ℝ) := by simp [norm_e, Nat.card_Ico]
    have hsub_cast : ((q - 2 * m : ℕ) : ℝ) = (q : ℝ) - 2 * (m : ℝ) := by
      rw [Nat.cast_sub h2m]; push_cast; ring
    linarith
  have hmq : (q : ℝ) / 3 ≤ (m : ℝ) := by
    have : q ≤ 3 * m := by omega
    have : (q : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast this
    linarith
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hm3 : (4 / 27 : ℝ) * (q : ℝ) ^ 3 ≤ 4 * (m : ℝ) ^ 3 := by
    have h1 : ((q : ℝ) / 3) ^ 3 ≤ (m : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hmq 3
    linarith
  unfold phi Phi
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (q : ℝ)⁻¹ * ‖∑ z ∈ Finset.range q, e ((z : ℝ) * t)‖
      ≤ (q : ℝ)⁻¹ * ((q : ℝ) - 4 * (m : ℝ) * ((m : ℝ) * dnint t) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_norm (by positivity)
    _ = 1 - (4 * (m : ℝ) ^ 3 / (q : ℝ)) * (dnint t) ^ 2 := by
        field_simp [hqpos.ne']
    _ ≤ 1 - (4 / 27 : ℝ) * ((q : ℝ) * dnint t) ^ 2 := by
        have hcoeff : (4 / 27 : ℝ) * (q : ℝ) ^ 2 ≤ 4 * (m : ℝ) ^ 3 / (q : ℝ) := by
          rw [le_div_iff₀ hqpos]; linarith
        nlinarith [sq_nonneg (dnint t)]

/-- **Unconditional Lemma**: Combined contraction of `φ_q(t)` for `q ≥ 2` and any `t`. -/
theorem phi_contraction_exp {q : ℕ} (hq : 2 ≤ q) {t δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ (q : ℝ) * dnint t) :
    phi q t ≤ Real.exp (-min (1 / 3 : ℝ) ((4 / 27 : ℝ) * δ ^ 2)) := by
  have h1 : phi q t ≤ 1 - min (1 / 3 : ℝ) ((4 / 27 : ℝ) * δ ^ 2) := by
    by_cases hqu : (q : ℝ) * dnint t ≤ 3 / 4
    · have hc := phi_contraction_small hq hqu
      have hsq : δ ^ 2 ≤ ((q : ℝ) * dnint t) ^ 2 := by nlinarith
      have hmin : min (1 / 3 : ℝ) ((4 / 27 : ℝ) * δ ^ 2) ≤ (4 / 27 : ℝ) * ((q : ℝ) * dnint t) ^ 2 :=
        le_trans (min_le_right _ _) (by nlinarith)
      linarith
    · push Not at hqu
      have ht_pos : 0 < dnint t := by
        by_contra h0
        push Not at h0
        have : dnint t = 0 := le_antisymm h0 (dnint_nonneg t)
        rw [this, mul_zero] at hqu; linarith
      have hi := phi_le_inv_dnint (by omega : 1 ≤ q) ht_pos
      have h23 : 1 / (2 * (q : ℝ) * dnint t) ≤ 2 / 3 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hmin : min (1 / 3 : ℝ) ((4 / 27 : ℝ) * δ ^ 2) ≤ 1 / 3 := min_le_left _ _
      linarith
  have hexp : 1 - min (1 / 3 : ℝ) ((4 / 27 : ℝ) * δ ^ 2) ≤
      Real.exp (-min (1 / 3 : ℝ) ((4 / 27 : ℝ) * δ ^ 2)) := by
    have := Real.add_one_le_exp (-min (1 / 3 : ℝ) ((4 / 27 : ℝ) * δ ^ 2))
    linarith
  exact le_trans h1 hexp

/-- **Unconditional Lemma**: For `2 ≤ r`, `2 * r < b`, and `3 / (8 * b) ≤ dnint t`,
`ψ_{b,r}(t) ≤ exp(-1 / (2000 * r²))`. -/
theorem psiBR_contraction_away {b r : ℕ} (hr : 2 ≤ r) (hb : 2 * r < b)
    {t : ℝ} (ht : 3 / (8 * (b : ℝ)) ≤ dnint t) :
    psiBR b r t ≤ Real.exp (-(1 : ℝ) / (2000 * (r : ℝ) ^ 2)) := by
  have hbr2 : 2 ≤ b / r := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hbr_ge : (b : ℝ) / (2 * (r : ℝ)) ≤ ((b / r : ℕ) : ℝ) := by
    have hdiv := Nat.div_add_mod b r
    have hmod : b % r < r := Nat.mod_lt b (by omega)
    have h1 : (b : ℝ) ≤ (r : ℝ) * ((b / r : ℕ) : ℝ) + (r : ℝ) := by
      have : b ≤ r * (b / r) + r := by omega
      exact_mod_cast this
    have h2 : (r : ℝ) ≤ (r : ℝ) * ((b / r : ℕ) : ℝ) := by
      have : r ≤ r * (b / r) := by nlinarith
      exact_mod_cast this
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (r : ℝ))]
    linarith
  have hdelta_le : (3 : ℝ) / (16 * (r : ℝ)) ≤ ((b / r : ℕ) : ℝ) * dnint t := by
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    calc (3 : ℝ) / (16 * (r : ℝ))
        = ((b : ℝ) / (2 * (r : ℝ))) * (3 / (8 * (b : ℝ))) := by
          field_simp [hbpos.ne', (by positivity : (r : ℝ) ≠ 0)]; ring
      _ ≤ ((b / r : ℕ) : ℝ) * dnint t :=
          mul_le_mul hbr_ge ht (by positivity) (by positivity)
  have hdelta_le' : (3 : ℝ) / (16 * (r : ℝ)) ≤ ((b / r + 1 : ℕ) : ℝ) * dnint t := by
    refine le_trans hdelta_le ?_
    have : ((b / r : ℕ) : ℝ) ≤ ((b / r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    exact mul_le_mul_of_nonneg_right this (dnint_nonneg t)
  have hexp_le : (1 : ℝ) / (2000 * (r : ℝ) ^ 2) ≤
      min (1 / 3 : ℝ) ((4 / 27 : ℝ) * ((3 : ℝ) / (16 * (r : ℝ))) ^ 2) := by
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    refine le_min ?_ ?_
    · rw [div_le_iff₀ (by positivity)]; nlinarith
    · have hcalc : (4 / 27 : ℝ) * ((3 : ℝ) / (16 * (r : ℝ))) ^ 2 = 1 / (192 * (r : ℝ) ^ 2) := by
        field_simp [(by positivity : (r : ℝ) ≠ 0)]; ring
      rw [hcalc]
      have : (192 : ℝ) * (r : ℝ) ^ 2 ≤ 2000 * (r : ℝ) ^ 2 := by nlinarith
      exact one_div_le_one_div_of_le (by positivity) this
  have hmono : Real.exp (-min (1 / 3 : ℝ) ((4 / 27 : ℝ) * ((3 : ℝ) / (16 * (r : ℝ))) ^ 2)) ≤
      Real.exp (-(1 : ℝ) / (2000 * (r : ℝ) ^ 2)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div]; linarith
  unfold psiBR
  exact max_le
    (le_trans (phi_contraction_exp hbr2 (by positivity) hdelta_le) hmono)
    (le_trans (phi_contraction_exp (by omega) (by positivity) hdelta_le') hmono)

/-! ### 4. Unconditional One-Digit `L¹` Kernel Bound & Full `L¹` Fourier Mass (`modR_l1_fourier_mass`) -/

lemma harmonic_le_one_add_log : ∀ K : ℕ, 1 ≤ K →
    ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (K : ℝ) := by
  intro K hK
  induction K with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; simp
    · have hn1 : 1 ≤ n := by omega
      have hih := ih hn1
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
      rw [hIcc, Finset.sum_insert hnotmem]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hlog_step : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        have hratio_pos : 0 < (n : ℝ) / ((n + 1 : ℕ) : ℝ) := by positivity
        have h1 := Real.log_le_sub_one_of_pos hratio_pos
        rw [Real.log_div hn_pos.ne' hn1_pos.ne'] at h1
        have hsub : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -(1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
          field_simp [hn1_pos.ne']; push_cast; ring
        rw [hsub, neg_div] at h1
        linarith
      linarith

lemma log_le_half_self {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2 := by
  have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < x / 2)
  rw [Real.log_div hx.ne' (by norm_num)] at h1
  have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  linarith

lemma psiBR_le_inv_dnint {b r : ℕ} (hr : 1 ≤ r) (hbr : r ≤ b) {t : ℝ} (ht : 0 < dnint t) :
    psiBR b r t ≤ 1 / (2 * ((b / r : ℕ) : ℝ) * dnint t) := by
  have hq : 1 ≤ b / r := (Nat.le_div_iff_mul_le hr).mpr (by simpa using hbr)
  have hqpos : (0 : ℝ) < ((b / r : ℕ) : ℝ) := by exact_mod_cast hq
  unfold psiBR
  refine max_le (phi_le_inv_dnint hq ht) ?_
  refine le_trans (phi_le_inv_dnint (by omega : 1 ≤ b / r + 1) ht) ?_
  apply one_div_le_one_div_of_le (by positivity)
  have hle : ((b / r : ℕ) : ℝ) ≤ ((b / r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
  nlinarith

/-- Within a block of `q = b / r` consecutive digits, at most `2` digits fall into any
single shell `[k * r / b, (k + 1) * r / b)` of `dnint (r * (t + d) / b)`. -/
lemma card_block_shell_le_two {b r : ℕ} (hr : 2 ≤ r) (hb : 2 * r < b) (t : ℝ) (w k : ℕ) :
    ((Finset.Ico (w * (b / r)) (w * (b / r) + b / r)).filter (fun (d : ℕ) =>
      (k : ℝ) * ((r : ℝ) / (b : ℝ)) ≤ dnint ((r : ℝ) * (t + (d : ℝ)) / (b : ℝ)) ∧
      dnint ((r : ℝ) * (t + (d : ℝ)) / (b : ℝ)) < ((k + 1 : ℕ) : ℝ) * ((r : ℝ) / (b : ℝ)))).card ≤ 2 := by
  set q := b / r with hq_def
  set step := (r : ℝ) / (b : ℝ) with hstep_def
  set x : ℕ → ℝ := fun d => (r : ℝ) * (t + (d : ℝ)) / (b : ℝ)
  set S := (Finset.Ico (w * q) (w * q + q)).filter (fun d =>
      (k : ℝ) * step ≤ dnint (x d) ∧ dnint (x d) < ((k + 1 : ℕ) : ℝ) * step)
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hstep_pos : 0 < step := by positivity
  have hdiff_bounds : ∀ d₁ d₂ : ℕ, d₁ ∈ Finset.Ico (w * q) (w * q + q) →
      d₂ ∈ Finset.Ico (w * q) (w * q + q) → d₁ < d₂ →
      step ≤ x d₂ - x d₁ ∧ x d₂ - x d₁ ≤ 1 - step := by
    intro d₁ d₂ hd₁ hd₂ hlt
    rw [Finset.mem_Ico] at hd₁ hd₂
    have hx_sub : x d₂ - x d₁ = ((d₂ - d₁ : ℕ) : ℝ) * step := by
      simp only [x, step]
      rw [Nat.cast_sub hlt.le]
      field_simp [hbpos.ne']; ring
    rw [hx_sub]
    constructor
    · have h1 : (1 : ℝ) ≤ ((d₂ - d₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d₂ - d₁)
      nlinarith
    · have hle : d₂ - d₁ ≤ q - 1 := by omega
      have hqr : q * r ≤ b := Nat.div_mul_le_self b r
      have h1 : (d₂ - d₁) * r ≤ b - r := by
        have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have : (d₂ - d₁) * r ≤ (q - 1) * r := Nat.mul_le_mul_right r hle
        have : (q - 1) * r + r = q * r := by
          rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
        omega
      have h1r : ((d₂ - d₁ : ℕ) : ℝ) * (r : ℝ) ≤ (b : ℝ) - (r : ℝ) := by
        have hbr : r ≤ b := by omega
        have hcast : (((d₂ - d₁) * r : ℕ) : ℝ) ≤ ((b - r : ℕ) : ℝ) := by exact_mod_cast h1
        rw [Nat.cast_mul, Nat.cast_sub hbr] at hcast
        exact hcast
      simp only [step]
      rw [← mul_div_assoc, div_le_iff₀ hbpos]
      have : (1 - (r : ℝ) / (b : ℝ)) * (b : ℝ) = (b : ℝ) - (r : ℝ) := by
        field_simp [hbpos.ne']
      linarith
  -- Partition `S` by the sign of `x d - round (x d)`.
  set Spos := S.filter (fun d => 0 ≤ x d - (round (x d) : ℝ))
  set Sneg := S.filter (fun d => ¬ (0 ≤ x d - (round (x d) : ℝ)))
  have hcard_eq : S.card = Spos.card + Sneg.card := by
    have hun : Spos ∪ Sneg = S := Finset.filter_union_filter_not_eq _ S
    have hdisj : Disjoint Spos Sneg := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    rw [← hun, Finset.card_union_of_disjoint hdisj]
  have hpos_le : Spos.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun d₁ hd₁ d₂ hd₂ => ?_
    by_contra hne
    wlog hlt : d₁ < d₂ generalizing d₁ d₂
    · exact this d₂ hd₂ d₁ hd₁ (Ne.symm hne) (by omega)
    have h1m := (Finset.mem_filter.mp hd₁)
    have h2m := (Finset.mem_filter.mp hd₂)
    have h1S := Finset.mem_filter.mp h1m.1
    have h2S := Finset.mem_filter.mp h2m.1
    have hu1 : x d₁ - (round (x d₁) : ℝ) = dnint (x d₁) := (abs_of_nonneg h1m.2).symm
    have hu2 : x d₂ - (round (x d₂) : ℝ) = dnint (x d₂) := (abs_of_nonneg h2m.2).symm
    have hdiff_u : |((x d₂ - (round (x d₂) : ℝ)) - (x d₁ - (round (x d₁) : ℝ)))| < step := by
      rw [hu1, hu2, abs_lt]
      have hkp : ((k + 1 : ℕ) : ℝ) * step = (k : ℝ) * step + step := by push_cast; ring
      constructor <;> linarith [h1S.2.1, h1S.2.2, h2S.2.1, h2S.2.2]
    have hdb := hdiff_bounds d₁ d₂ h1S.1 h2S.1 hlt
    set m : ℤ := round (x d₂) - round (x d₁)
    have heq : x d₂ - x d₁ = (m : ℝ) + ((x d₂ - (round (x d₂) : ℝ)) - (x d₁ - (round (x d₁) : ℝ))) := by
      simp only [m]; push_cast; ring
    rcases le_or_gt m 0 with hm | hm
    · have hm' : (m : ℝ) ≤ 0 := by exact_mod_cast hm
      linarith [(abs_lt.mp hdiff_u).2]
    · have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith [(abs_lt.mp hdiff_u).1]
  have hneg_le : Sneg.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun d₁ hd₁ d₂ hd₂ => ?_
    by_contra hne
    wlog hlt : d₁ < d₂ generalizing d₁ d₂
    · exact this d₂ hd₂ d₁ hd₁ (Ne.symm hne) (by omega)
    have h1m := (Finset.mem_filter.mp hd₁)
    have h2m := (Finset.mem_filter.mp hd₂)
    have h1S := Finset.mem_filter.mp h1m.1
    have h2S := Finset.mem_filter.mp h2m.1
    have h1neg : x d₁ - (round (x d₁) : ℝ) < 0 := not_le.mp h1m.2
    have h2neg : x d₂ - (round (x d₂) : ℝ) < 0 := not_le.mp h2m.2
    have hu1 : -(x d₁ - (round (x d₁) : ℝ)) = dnint (x d₁) := (abs_of_neg h1neg).symm
    have hu2 : -(x d₂ - (round (x d₂) : ℝ)) = dnint (x d₂) := (abs_of_neg h2neg).symm
    have hdiff_u : |((x d₂ - (round (x d₂) : ℝ)) - (x d₁ - (round (x d₁) : ℝ)))| < step := by
      rw [abs_lt]
      have hkp : ((k + 1 : ℕ) : ℝ) * step = (k : ℝ) * step + step := by push_cast; ring
      constructor <;> linarith [h1S.2.1, h1S.2.2, h2S.2.1, h2S.2.2]
    have hdb := hdiff_bounds d₁ d₂ h1S.1 h2S.1 hlt
    set m : ℤ := round (x d₂) - round (x d₁)
    have heq : x d₂ - x d₁ = (m : ℝ) + ((x d₂ - (round (x d₂) : ℝ)) - (x d₁ - (round (x d₁) : ℝ))) := by
      simp only [m]; push_cast; ring
    rcases le_or_gt m 0 with hm | hm
    · have hm' : (m : ℝ) ≤ 0 := by exact_mod_cast hm
      linarith [(abs_lt.mp hdiff_u).2]
    · have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith [(abs_lt.mp hdiff_u).1]
  omega

/-- **Unconditional Lemma**: Single-block `L¹` bound `≤ 4 + log b`. -/
lemma psiBR_block_l1 {b r : ℕ} (hr : 2 ≤ r) (hb : 2 * r < b) (t : ℝ) (w : ℕ) :
    ∑ d ∈ Finset.Ico (w * (b / r)) (w * (b / r) + b / r),
      psiBR b r ((r : ℝ) * (t + (d : ℝ)) / (b : ℝ)) ≤ 4 + Real.log (b : ℝ) := by
  set q := b / r with hq_def
  have hq2 : 2 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  have hlog_nn : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg hb1
  by_cases hq5 : q < 5
  · -- Trivial bound: at most `q ≤ 4` terms, each `≤ 1`.
    calc ∑ d ∈ Finset.Ico (w * q) (w * q + q),
          psiBR b r ((r : ℝ) * (t + (d : ℝ)) / (b : ℝ))
        ≤ ∑ _d ∈ Finset.Ico (w * q) (w * q + q), (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ => psiBR_le_one (by omega) (by omega) _
      _ = (q : ℝ) := by simp [Nat.card_Ico]
      _ ≤ 4 := by exact_mod_cast (by omega : q ≤ 4)
      _ ≤ 4 + Real.log (b : ℝ) := by linarith
  · push Not at hq5
    set step := (r : ℝ) / (b : ℝ)
    set x : ℕ → ℝ := fun d => (r : ℝ) * (t + (d : ℝ)) / (b : ℝ)
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hstep_pos : 0 < step := by positivity
    -- Partition the block by shell index `k = ⌊dnint (x d) / step⌋ ∈ range q`.
    have hshell_lt : ∀ d : ℕ, Nat.floor (dnint (x d) / step) < q := by
      intro d
      have hhalf : dnint (x d) ≤ 1 / 2 := dnint_le_half _
      have hdiv_lt : dnint (x d) / step < (q : ℝ) := by
        rw [div_lt_iff₀ hstep_pos]
        have hb_lt : (b : ℝ) < ((q + 1 : ℕ) : ℝ) * (r : ℝ) := by
          have hdiv := Nat.div_add_mod b r
          have hmod : b % r < r := Nat.mod_lt b (by omega)
          have : b < (q + 1) * r := by nlinarith
          exact_mod_cast this
        have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
        have hstep_q : (q : ℝ) * step = ((q : ℝ) * (r : ℝ)) / (b : ℝ) := by
          simp only [step]; ring
        rw [hstep_q, lt_div_iff₀ hbpos]
        push_cast at hb_lt
        nlinarith
      exact (Nat.floor_lt (div_nonneg (dnint_nonneg _) hstep_pos.le)).mpr hdiv_lt
    have hpart : ∑ d ∈ Finset.Ico (w * q) (w * q + q), psiBR b r (x d) =
        ∑ k ∈ Finset.range q,
          ∑ d ∈ (Finset.Ico (w * q) (w * q + q)).filter (fun d => Nat.floor (dnint (x d) / step) = k),
            psiBR b r (x d) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun d _ => Finset.mem_range.mpr (hshell_lt d)) _
    rw [hpart]
    -- Split `k = 0` from `k ∈ Icc 1 (q - 1)`.
    have hrange_split : Finset.range q = insert 0 (Finset.Icc 1 (q - 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange_split, Finset.sum_insert (by simp)]
    -- Bound each shell's filter by `card_block_shell_le_two`.
    have hfilter_sub : ∀ k : ℕ,
        (Finset.Ico (w * q) (w * q + q)).filter (fun d => Nat.floor (dnint (x d) / step) = k) ⊆
        (Finset.Ico (w * q) (w * q + q)).filter (fun d =>
          (k : ℝ) * step ≤ dnint (x d) ∧ dnint (x d) < ((k + 1 : ℕ) : ℝ) * step) := by
      intro k d hd
      rw [Finset.mem_filter] at hd ⊢
      refine ⟨hd.1, ?_, ?_⟩
      · have hle := Nat.floor_le (div_nonneg (dnint_nonneg (x d)) hstep_pos.le)
        rw [hd.2, le_div_iff₀ hstep_pos] at hle
        exact hle
      · have hlt := Nat.lt_floor_add_one (dnint (x d) / step)
        rw [hd.2, div_lt_iff₀ hstep_pos] at hlt
        push_cast; exact hlt
    -- `k = 0` term is `≤ 2`.
    have hk0 : ∑ d ∈ (Finset.Ico (w * q) (w * q + q)).filter (fun d => Nat.floor (dnint (x d) / step) = 0),
        psiBR b r (x d) ≤ 2 := by
      calc _ ≤ ∑ _d ∈ (Finset.Ico (w * q) (w * q + q)).filter (fun d => Nat.floor (dnint (x d) / step) = 0), (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ => psiBR_le_one (by omega) (by omega) _
        _ = (((Finset.Ico (w * q) (w * q + q)).filter (fun d => Nat.floor (dnint (x d) / step) = 0)).card : ℝ) := by simp
        _ ≤ 2 := by
            exact_mod_cast le_trans (Finset.card_le_card (hfilter_sub 0)) (card_block_shell_le_two hr hb t w 0)
    -- Each `k ≥ 1` term is `≤ (1 + 1 / q) * (1 / k)`.
    have hb_div_qr : (b : ℝ) / ((q : ℝ) * (r : ℝ)) ≤ 1 + 1 / (q : ℝ) := by
      have hdiv := Nat.div_add_mod b r
      have hmod : b % r < r := Nat.mod_lt b (by omega)
      have h1 : (b : ℝ) ≤ (q : ℝ) * (r : ℝ) + (r : ℝ) := by
        have : b ≤ q * r + r := by nlinarith
        exact_mod_cast this
      rw [div_le_iff₀ (by positivity)]
      have : (1 + 1 / (q : ℝ)) * ((q : ℝ) * (r : ℝ)) = (q : ℝ) * (r : ℝ) + (r : ℝ) := by
        field_simp [hqpos.ne']
      linarith
    have hk_pos : ∀ k ∈ Finset.Icc 1 (q - 1),
        ∑ d ∈ (Finset.Ico (w * q) (w * q + q)).filter (fun d => Nat.floor (dnint (x d) / step) = k),
          psiBR b r (x d) ≤ (1 + 1 / (q : ℝ)) * ((1 : ℝ) / (k : ℝ)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk.1
      have hterm : ∀ d ∈ (Finset.Ico (w * q) (w * q + q)).filter (fun d => Nat.floor (dnint (x d) / step) = k),
          psiBR b r (x d) ≤ (1 + 1 / (q : ℝ)) / (2 * (k : ℝ)) := by
        intro d hd
        have hd' := (Finset.mem_filter.mp (hfilter_sub k hd)).2
        have hdnint_pos : 0 < dnint (x d) := lt_of_lt_of_le (by positivity) hd'.1
        have h1 := psiBR_le_inv_dnint (b := b) (r := r) (by omega) (by omega) hdnint_pos
        have h2 : 1 / (2 * (q : ℝ) * dnint (x d)) ≤ 1 / (2 * (q : ℝ) * ((k : ℝ) * step)) := by
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith [hd'.1]
        have h3 : 1 / (2 * (q : ℝ) * ((k : ℝ) * step)) = ((b : ℝ) / ((q : ℝ) * (r : ℝ))) / (2 * (k : ℝ)) := by
          simp only [step]; field_simp [hbpos.ne', hrpos.ne', hqpos.ne', hkpos.ne']
        calc psiBR b r (x d) ≤ 1 / (2 * (q : ℝ) * dnint (x d)) := h1
          _ ≤ 1 / (2 * (q : ℝ) * ((k : ℝ) * step)) := h2
          _ = ((b : ℝ) / ((q : ℝ) * (r : ℝ))) / (2 * (k : ℝ)) := h3
          _ ≤ (1 + 1 / (q : ℝ)) / (2 * (k : ℝ)) := by gcongr
      calc ∑ d ∈ (Finset.Ico (w * q) (w * q + q)).filter (fun d => Nat.floor (dnint (x d) / step) = k), psiBR b r (x d)
          ≤ ∑ _d ∈ (Finset.Ico (w * q) (w * q + q)).filter (fun d => Nat.floor (dnint (x d) / step) = k),
              ((1 + 1 / (q : ℝ)) / (2 * (k : ℝ))) := Finset.sum_le_sum hterm
        _ = (((Finset.Ico (w * q) (w * q + q)).filter (fun d => Nat.floor (dnint (x d) / step) = k)).card : ℝ) *
              ((1 + 1 / (q : ℝ)) / (2 * (k : ℝ))) := by simp
        _ ≤ 2 * ((1 + 1 / (q : ℝ)) / (2 * (k : ℝ))) := by
            have hcard : (((Finset.Ico (w * q) (w * q + q)).filter (fun d => Nat.floor (dnint (x d) / step) = k)).card : ℝ) ≤ 2 := by
              exact_mod_cast le_trans (Finset.card_le_card (hfilter_sub k)) (card_block_shell_le_two hr hb t w k)
            gcongr
        _ = (1 + 1 / (q : ℝ)) * ((1 : ℝ) / (k : ℝ)) := by field_simp [hkpos.ne']
    have hsum_pos : ∑ k ∈ Finset.Icc 1 (q - 1),
        ∑ d ∈ (Finset.Ico (w * q) (w * q + q)).filter (fun d => Nat.floor (dnint (x d) / step) = k),
          psiBR b r (x d) ≤ (1 + 1 / (q : ℝ)) * (1 + Real.log (q : ℝ)) := by
      calc _ ≤ ∑ k ∈ Finset.Icc 1 (q - 1), (1 + 1 / (q : ℝ)) * ((1 : ℝ) / (k : ℝ)) :=
              Finset.sum_le_sum hk_pos
        _ = (1 + 1 / (q : ℝ)) * ∑ k ∈ Finset.Icc 1 (q - 1), (1 : ℝ) / (k : ℝ) := by
              rw [← Finset.mul_sum]
        _ ≤ (1 + 1 / (q : ℝ)) * (1 + Real.log ((q - 1 : ℕ) : ℝ)) := by
              gcongr; exact harmonic_le_one_add_log (q - 1) (by omega)
        _ ≤ (1 + 1 / (q : ℝ)) * (1 + Real.log (q : ℝ)) := by
              have hqm1 : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
              have hle : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
              have hlog_le : Real.log ((q - 1 : ℕ) : ℝ) ≤ Real.log (q : ℝ) := Real.log_le_log hqm1 hle
              gcongr
    have hq5r : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
    have hinv_q : 1 / (q : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hq5r
    have hlog_q_div : Real.log (q : ℝ) / (q : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hqpos]; linarith [log_le_half_self hqpos]
    have hlog_qb : Real.log (q : ℝ) ≤ Real.log (b : ℝ) := by
      refine Real.log_le_log hqpos ?_
      exact_mod_cast Nat.div_le_self b r
    have hexpand : (1 + 1 / (q : ℝ)) * (1 + Real.log (q : ℝ)) =
        1 + Real.log (q : ℝ) + 1 / (q : ℝ) + Real.log (q : ℝ) / (q : ℝ) := by ring
    linarith

/-- **Unconditional Theorem 2: One-Digit `L¹` Kernel Bound** (Paper 1 v4.6, `cor:large-base-full`(b)).
For `2 ≤ r`, `2 * r < b`, and any `t : ℝ`,
`∑_{d < b} ψ_{b,r}(r (t + d) / b) ≤ r (5 + log b)`. -/
theorem psiBR_one_digit_l1 {b r : ℕ} (hr : 2 ≤ r) (hb : 2 * r < b) (t : ℝ) :
    ∑ d ∈ Finset.range b, psiBR b r ((r : ℝ) * (t + (d : ℝ)) / (b : ℝ)) ≤
      (r : ℝ) * (5 + Real.log (b : ℝ)) := by
  set q := b / r with hq_def
  have hqpos : 0 < q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hrq_le : r * q ≤ b := Nat.mul_div_le b r
  have hsplit : Finset.range b = Finset.range (r * q) ∪ Finset.Ico (r * q) b := by
    ext d; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (r * q)) (Finset.Ico (r * q) b) := by
    rw [Finset.disjoint_left]; intro d hd1 hd2
    rw [Finset.mem_range] at hd1; rw [Finset.mem_Ico] at hd2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hblocks : Finset.range (r * q) =
      (Finset.range r).biUnion (fun w => Finset.Ico (w * q) (w * q + q)) := by
    ext d
    simp only [Finset.mem_range, Finset.mem_biUnion, Finset.mem_Ico]
    constructor
    · intro hd
      refine ⟨d / q, (Nat.div_lt_iff_lt_mul hqpos).mpr hd, ?_, ?_⟩
      · exact Nat.div_mul_le_self d q
      · have hmod := Nat.mod_lt d hqpos
        have hdiv := Nat.div_add_mod d q
        nlinarith
    · rintro ⟨w, hw, _, hlt⟩
      have : (w + 1) * q ≤ r * q := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hw)
      nlinarith
  have hdisj_b : Set.PairwiseDisjoint (↑(Finset.range r) : Set ℕ)
      (fun w => Finset.Ico (w * q) (w * q + q)) := by
    intro w₁ _ w₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro d hd1 hd2
    rw [Finset.mem_Ico] at hd1 hd2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : (w₁ + 1) * q ≤ w₂ * q := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hlt)
      nlinarith
    · have : (w₂ + 1) * q ≤ w₁ * q := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hlt)
      nlinarith
  rw [hblocks, Finset.sum_biUnion hdisj_b]
  have hmain : ∑ w ∈ Finset.range r, ∑ d ∈ Finset.Ico (w * q) (w * q + q),
      psiBR b r ((r : ℝ) * (t + (d : ℝ)) / (b : ℝ)) ≤ (r : ℝ) * (4 + Real.log (b : ℝ)) := by
    calc _ ≤ ∑ _w ∈ Finset.range r, (4 + Real.log (b : ℝ)) :=
            Finset.sum_le_sum fun w _ => psiBR_block_l1 hr hb t w
      _ = (r : ℝ) * (4 + Real.log (b : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hrem : ∑ d ∈ Finset.Ico (r * q) b, psiBR b r ((r : ℝ) * (t + (d : ℝ)) / (b : ℝ)) ≤ (r : ℝ) := by
    calc _ ≤ ∑ _d ∈ Finset.Ico (r * q) b, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => psiBR_le_one (by omega) (by omega) _
      _ = ((b - r * q : ℕ) : ℝ) := by
          simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      _ ≤ (r : ℝ) := by
          have hdiv : r * q + b % r = b := Nat.div_add_mod b r
          have hmod : b % r < r := Nat.mod_lt b (by omega)
          have : b - r * q ≤ r := by omega
          exact_mod_cast this
  linarith

/-- **Unconditional Theorem 3: Full `L¹` Fourier Mass Bound for Mod-`r` Digit Functions**.
`∑_{h < b^L} ‖dft (b^L) F h‖ ≤ (r (5 + log b))^L`. -/
theorem modR_l1_prod_bound {b r : ℕ} (hr : 2 ≤ r) (hb : 2 * r < b) :
    ∀ (L : ℕ) (t : ℝ),
      ∑ h ∈ Finset.range (b ^ L),
        ∏ m ∈ Finset.range L, psiBR b r ((r : ℝ) * (t + (h : ℝ)) / ((b ^ (m + 1) : ℕ) : ℝ)) ≤
      ((r : ℝ) * (5 + Real.log (b : ℝ))) ^ L := by
  intro L
  induction L with
  | zero =>
    intro t; simp
  | succ L ih =>
    intro t
    have hbpos : 0 < b := by omega
    have hbLpos : 0 < b ^ L := pow_pos hbpos L
    -- Split `h ∈ range (b^(L+1))` as `h = k + b^L * d` with `k < b^L`, `d < b`.
    have hsplit : ∑ h ∈ Finset.range (b ^ (L + 1)),
        ∏ m ∈ Finset.range (L + 1), psiBR b r ((r : ℝ) * (t + (h : ℝ)) / ((b ^ (m + 1) : ℕ) : ℝ)) =
        ∑ k ∈ Finset.range (b ^ L), ∑ d ∈ Finset.range b,
          ∏ m ∈ Finset.range (L + 1),
            psiBR b r ((r : ℝ) * (t + ((k + b ^ L * d : ℕ) : ℝ)) / ((b ^ (m + 1) : ℕ) : ℝ)) := by
      rw [pow_succ]
      symm
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun p _ => p.1 + b ^ L * p.2) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro ⟨k, d⟩ hp
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        rw [Finset.mem_range]; dsimp only; nlinarith
      · intro ⟨k₁, d₁⟩ hp₁ ⟨k₂, d₂⟩ hp₂ heq
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
        dsimp only at heq
        have hmod : (k₁ + b ^ L * d₁) % b ^ L = (k₂ + b ^ L * d₂) % b ^ L := congrArg (· % b ^ L) heq
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hp₁.1, Nat.mod_eq_of_lt hp₂.1] at hmod
        subst hmod
        have hd : b ^ L * d₁ = b ^ L * d₂ := by omega
        exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hbLpos hd)
      · intro h hh
        rw [Finset.mem_range] at hh
        refine ⟨(h % b ^ L, h / b ^ L), ?_, ?_⟩
        · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
          exact ⟨Nat.mod_lt h hbLpos, (Nat.div_lt_iff_lt_mul hbLpos).mpr (by rw [mul_comm]; exact hh)⟩
        · exact Nat.mod_add_div h (b ^ L)
    rw [hsplit]
    -- For `m < L`, the `d`-shift is an integer so `psiBR` is independent of `d`.
    have hfactor : ∀ k ∈ Finset.range (b ^ L),
        ∑ d ∈ Finset.range b,
          ∏ m ∈ Finset.range (L + 1),
            psiBR b r ((r : ℝ) * (t + ((k + b ^ L * d : ℕ) : ℝ)) / ((b ^ (m + 1) : ℕ) : ℝ)) =
        (∏ m ∈ Finset.range L, psiBR b r ((r : ℝ) * (t + (k : ℝ)) / ((b ^ (m + 1) : ℕ) : ℝ))) *
          ∑ d ∈ Finset.range b, psiBR b r ((r : ℝ) * ((t + (k : ℝ)) / ((b ^ L : ℕ) : ℝ) + (d : ℝ)) / (b : ℝ)) := by
      intro k _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.prod_range_succ]
      have hfirst : ∏ m ∈ Finset.range L,
            psiBR b r ((r : ℝ) * (t + ((k + b ^ L * d : ℕ) : ℝ)) / ((b ^ (m + 1) : ℕ) : ℝ)) =
          ∏ m ∈ Finset.range L,
            psiBR b r ((r : ℝ) * (t + (k : ℝ)) / ((b ^ (m + 1) : ℕ) : ℝ)) := by
        refine Finset.prod_congr rfl fun m hm => ?_
        rw [Finset.mem_range] at hm
        have hpow_div : b ^ L = b ^ (m + 1) * b ^ (L - (m + 1)) := by
          rw [← pow_add]; congr 1; omega
        have hshift : (r : ℝ) * (t + ((k + b ^ L * d : ℕ) : ℝ)) / ((b ^ (m + 1) : ℕ) : ℝ) =
            (r : ℝ) * (t + (k : ℝ)) / ((b ^ (m + 1) : ℕ) : ℝ) +
              (((r * b ^ (L - (m + 1)) * d : ℕ) : ℤ) : ℝ) := by
          have hne : ((b ^ (m + 1) : ℕ) : ℝ) ≠ 0 := by positivity
          have hcast : ((b ^ L : ℕ) : ℝ) = ((b ^ (m + 1) : ℕ) : ℝ) * ((b ^ (L - (m + 1)) : ℕ) : ℝ) := by
            exact_mod_cast hpow_div
          rw [Nat.cast_add, Nat.cast_mul, hcast]
          push_cast
          field_simp [hne]; ring
        rw [hshift, psiBR_add_int]
      have hlast : (r : ℝ) * (t + ((k + b ^ L * d : ℕ) : ℝ)) / ((b ^ (L + 1) : ℕ) : ℝ) =
          (r : ℝ) * ((t + (k : ℝ)) / ((b ^ L : ℕ) : ℝ) + (d : ℝ)) / (b : ℝ) := by
        have hbLne : ((b ^ L : ℕ) : ℝ) ≠ 0 := by positivity
        have hbne : (b : ℝ) ≠ 0 := by positivity
        have hpow : ((b ^ (L + 1) : ℕ) : ℝ) = ((b ^ L : ℕ) : ℝ) * (b : ℝ) := by
          rw [pow_succ, Nat.cast_mul]
        rw [hpow]; push_cast; field_simp [hbLne, hbne]; ring
      rw [hfirst, hlast]
    rw [Finset.sum_congr rfl hfactor]
    have hM_nn : 0 ≤ (r : ℝ) * (5 + Real.log (b : ℝ)) := by
      have : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))
      positivity
    calc ∑ k ∈ Finset.range (b ^ L),
          (∏ m ∈ Finset.range L, psiBR b r ((r : ℝ) * (t + (k : ℝ)) / ((b ^ (m + 1) : ℕ) : ℝ))) *
            ∑ d ∈ Finset.range b, psiBR b r ((r : ℝ) * ((t + (k : ℝ)) / ((b ^ L : ℕ) : ℝ) + (d : ℝ)) / (b : ℝ))
        ≤ ∑ k ∈ Finset.range (b ^ L),
          (∏ m ∈ Finset.range L, psiBR b r ((r : ℝ) * (t + (k : ℝ)) / ((b ^ (m + 1) : ℕ) : ℝ))) *
            ((r : ℝ) * (5 + Real.log (b : ℝ))) := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact mul_le_mul_of_nonneg_left (psiBR_one_digit_l1 hr hb _)
            (Finset.prod_nonneg fun m _ => psiBR_nonneg _ _ _)
      _ = (∑ k ∈ Finset.range (b ^ L),
            ∏ m ∈ Finset.range L, psiBR b r ((r : ℝ) * (t + (k : ℝ)) / ((b ^ (m + 1) : ℕ) : ℝ))) *
            ((r : ℝ) * (5 + Real.log (b : ℝ))) := by rw [← Finset.sum_mul]
      _ ≤ ((r : ℝ) * (5 + Real.log (b : ℝ))) ^ L * ((r : ℝ) * (5 + Real.log (b : ℝ))) :=
          mul_le_mul_of_nonneg_right (ih t) hM_nn
      _ = ((r : ℝ) * (5 + Real.log (b : ℝ))) ^ (L + 1) := by rw [pow_succ]

theorem modR_l1_fourier_mass {b r L : ℕ} (hr : 2 ≤ r) (hb : 2 * r < b)
    {F : ℕ → ℂ} (hF : isModRDigitFn b r L F) :
    ∑ h ∈ Finset.range (b ^ L), ‖dft (b ^ L) F h‖ ≤
      ((r : ℝ) * (5 + Real.log (b : ℝ))) ^ L := by
  calc ∑ h ∈ Finset.range (b ^ L), ‖dft (b ^ L) F h‖
      ≤ ∑ h ∈ Finset.range (b ^ L),
          ∏ m ∈ Finset.range L, psiBR b r ((r : ℝ) * (h : ℝ) / ((b ^ (m + 1) : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun h _ => norm_dft_modR_le (by omega) (by omega) hF h
    _ = ∑ h ∈ Finset.range (b ^ L),
          ∏ m ∈ Finset.range L, psiBR b r ((r : ℝ) * (0 + (h : ℝ)) / ((b ^ (m + 1) : ℕ) : ℝ)) := by
        simp only [zero_add]
    _ ≤ ((r : ℝ) * (5 + Real.log (b : ℝ))) ^ L := modR_l1_prod_bound hr hb L 0

/-! ### 5. Non-`W`-Smooth Exponential Decay & Abel Partial Summation -/

/-- **Unconditional Theorem 4**: Hit-counting exponential bound on `‖dft (b^L) F h‖`. -/
theorem norm_dft_modR_le_exp_hits {b r L : ℕ} (hr : 2 ≤ r) (hb : 2 * r < b)
    {F : ℕ → ℂ} (hF : isModRDigitFn b r L F) (h : ℕ) :
    ‖dft (b ^ L) F h‖ ≤
      Real.exp (-(((Finset.range L).filter (fun m =>
        3 / (8 * (b : ℝ)) ≤ dnint ((r : ℝ) * (h : ℝ) / ((b ^ (m + 1) : ℕ) : ℝ)))).card : ℝ) /
        (2000 * (r : ℝ) ^ 2)) := by
  set hits := (Finset.range L).filter (fun m =>
    3 / (8 * (b : ℝ)) ≤ dnint ((r : ℝ) * (h : ℝ) / ((b ^ (m + 1) : ℕ) : ℝ)))
  have hprod : ∏ m ∈ Finset.range L, psiBR b r ((r : ℝ) * (h : ℝ) / ((b ^ (m + 1) : ℕ) : ℝ)) ≤
      ∏ _m ∈ hits, Real.exp (-(1 : ℝ) / (2000 * (r : ℝ) ^ 2)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range L)
      (fun m => 3 / (8 * (b : ℝ)) ≤ dnint ((r : ℝ) * (h : ℝ) / ((b ^ (m + 1) : ℕ) : ℝ)))]
    have h1 : ∏ m ∈ hits, psiBR b r ((r : ℝ) * (h : ℝ) / ((b ^ (m + 1) : ℕ) : ℝ)) ≤
        ∏ _m ∈ hits, Real.exp (-(1 : ℝ) / (2000 * (r : ℝ) ^ 2)) := by
      have hgen : ∀ S : Finset ℕ,
          (∀ m ∈ S, psiBR b r ((r : ℝ) * (h : ℝ) / ((b ^ (m + 1) : ℕ) : ℝ)) ≤
            Real.exp (-(1 : ℝ) / (2000 * (r : ℝ) ^ 2))) →
          ∏ m ∈ S, psiBR b r ((r : ℝ) * (h : ℝ) / ((b ^ (m + 1) : ℕ) : ℝ)) ≤
          ∏ _m ∈ S, Real.exp (-(1 : ℝ) / (2000 * (r : ℝ) ^ 2)) := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hsub
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hsub a (Finset.mem_insert_self a s))
            (ih fun m hm => hsub m (Finset.mem_insert_of_mem hm))
            (Finset.prod_nonneg fun m _ => psiBR_nonneg _ _ _) (by positivity)
      exact hgen hits fun m hm => psiBR_contraction_away hr hb (Finset.mem_filter.mp hm).2
    have h2 : ∏ m ∈ (Finset.range L).filter (fun m =>
        ¬ 3 / (8 * (b : ℝ)) ≤ dnint ((r : ℝ) * (h : ℝ) / ((b ^ (m + 1) : ℕ) : ℝ))),
        psiBR b r ((r : ℝ) * (h : ℝ) / ((b ^ (m + 1) : ℕ) : ℝ)) ≤ 1 := by
      set S2 := (Finset.range L).filter (fun m =>
        ¬ 3 / (8 * (b : ℝ)) ≤ dnint ((r : ℝ) * (h : ℝ) / ((b ^ (m + 1) : ℕ) : ℝ)))
      induction S2 using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        calc psiBR b r ((r : ℝ) * (h : ℝ) / ((b ^ (a + 1) : ℕ) : ℝ)) *
              ∏ m ∈ s, psiBR b r ((r : ℝ) * (h : ℝ) / ((b ^ (m + 1) : ℕ) : ℝ))
            ≤ 1 * 1 := mul_le_mul (psiBR_le_one (by omega) (by omega) _) ih
              (Finset.prod_nonneg fun m _ => psiBR_nonneg _ _ _) (by norm_num)
          _ = 1 := one_mul 1
    have h1_nn : 0 ≤ ∏ _m ∈ hits, Real.exp (-(1 : ℝ) / (2000 * (r : ℝ) ^ 2)) := by positivity
    have h2_nn : 0 ≤ ∏ m ∈ (Finset.range L).filter (fun m =>
        ¬ 3 / (8 * (b : ℝ)) ≤ dnint ((r : ℝ) * (h : ℝ) / ((b ^ (m + 1) : ℕ) : ℝ))),
        psiBR b r ((r : ℝ) * (h : ℝ) / ((b ^ (m + 1) : ℕ) : ℝ)) :=
      Finset.prod_nonneg fun m _ => psiBR_nonneg _ _ _
    calc _ ≤ (∏ _m ∈ hits, Real.exp (-(1 : ℝ) / (2000 * (r : ℝ) ^ 2))) * 1 :=
            mul_le_mul h1 h2 h2_nn h1_nn
      _ = _ := mul_one _
  refine le_trans (norm_dft_modR_le (by omega) (by omega) hF h) (le_trans hprod ?_)
  rw [Finset.prod_const, ← Real.exp_natCast_mul]
  apply le_of_eq; congr 1; ring

lemma dnint_nat_mul_of_lt {b : ℕ} (hb : 1 ≤ b) {y : ℝ} (hy : dnint y < 1 / (2 * (b : ℝ))) :
    dnint ((b : ℝ) * y) = (b : ℝ) * dnint y := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hsub : |(b : ℝ) * y - ((b * round y : ℤ) : ℝ)| = (b : ℝ) * dnint y := by
    unfold dnint
    have : (b : ℝ) * y - ((b * round y : ℤ) : ℝ) = (b : ℝ) * (y - (round y : ℝ)) := by
      push_cast; ring
    rw [this, abs_mul, abs_of_nonneg hbpos.le]
  have hlt : |(b : ℝ) * y - ((b * round y : ℤ) : ℝ)| < 1 / 2 := by
    rw [hsub]
    have h1 := mul_lt_mul_of_pos_left hy hbpos
    have h2 : (b : ℝ) * (1 / (2 * (b : ℝ))) = 1 / 2 := by field_simp [hbpos.ne']
    linarith
  have hround : round ((b : ℝ) * y) = (b : ℤ) * round y := by
    rw [round_eq]
    have h1 := (abs_lt.mp hlt).1
    have h2 := (abs_lt.mp hlt).2
    exact Int.floor_eq_iff.mpr ⟨by push_cast at h1 ⊢; linarith, by push_cast at h2 ⊢; linarith⟩
  unfold dnint
  rw [hround]; exact hsub

lemma dnint_sub_le (u v : ℝ) : dnint u - |v| ≤ dnint (u + v) := by
  have h1 := dnint_le_abs_sub_int u (round (u + v))
  unfold dnint at h1 ⊢
  have htri : |u - (round (u + v) : ℝ)| ≤ |(u + v) - (round (u + v) : ℝ)| + |v| := by
    have : u - (round (u + v) : ℝ) = ((u + v) - (round (u + v) : ℝ)) - v := by ring
    rw [this]
    exact abs_sub _ _
  linarith

/-- **Unconditional Theorem 5 (Non-`W`-smooth window hit)**: If `r₀` has a prime factor `p` not
dividing `b * r` and `gcd(|a₀|, r₀) = 1`, then in every window of `Nat.log b r₀ + 2` shifts,
there exists `j ≤ Nat.log b r₀ + 1` with `dnint (r * b^(k₀+j) * a₀ / r₀) ≥ 1 / (2 * b)`. -/
theorem non_W_smooth_window_hit {b r r₀ p : ℕ} (hb : 2 ≤ b) (hr : 1 ≤ r) (hr₀ : 1 ≤ r₀)
    (hp : p.Prime) (hpr₀ : p ∣ r₀) (hpbr : ¬ p ∣ b * r)
    {a₀ : ℤ} (hcop : Nat.Coprime a₀.natAbs r₀) (k₀ : ℕ) :
    ∃ j ≤ Nat.log b r₀ + 1,
      1 / (2 * (b : ℝ)) ≤ dnint ((r : ℝ) * ((b ^ (k₀ + j) : ℕ) : ℝ) * ((a₀ : ℝ) / (r₀ : ℝ))) := by
  by_contra hall
  push Not at hall
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hr₀pos : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast hr₀
  set y : ℕ → ℝ := fun j => (r : ℝ) * ((b ^ (k₀ + j) : ℕ) : ℝ) * ((a₀ : ℝ) / (r₀ : ℝ))
  -- At `j = 0`, `y 0` is not an integer since `p ∣ r₀` and `¬ p ∣ r * b^k₀ * a₀`, so `dnint (y 0) ≥ 1 / r₀`.
  have hy0_ge : 1 / (r₀ : ℝ) ≤ dnint (y 0) := by
    have hnotdvd : ¬ (r₀ : ℤ) ∣ ((r : ℤ) * ((b ^ k₀ : ℕ) : ℤ) * a₀) := by
      intro hdvd
      have hpdvd : (p : ℤ) ∣ ((r : ℤ) * ((b ^ k₀ : ℕ) : ℤ) * a₀) :=
        dvd_trans (Int.natCast_dvd_natCast.mpr hpr₀) hdvd
      have hpdvd_nat : p ∣ r * b ^ k₀ * a₀.natAbs := by
        have := Int.natCast_dvd.mp hpdvd
        simpa [Int.natAbs_mul] using this
      have hp_not_b : ¬ p ∣ b := fun h => hpbr (dvd_mul_of_dvd_left h r)
      have hp_not_r : ¬ p ∣ r := fun h => hpbr (dvd_mul_of_dvd_right h b)
      have hp_not_a : ¬ p ∣ a₀.natAbs := fun h => by
        have h1 : p ∣ Nat.gcd a₀.natAbs r₀ := Nat.dvd_gcd h hpr₀
        rw [hcop.gcd_eq_one] at h1
        exact hp.not_dvd_one h1
      rcases hp.dvd_mul.mp hpdvd_nat with hrb | ha
      · rcases hp.dvd_mul.mp hrb with hr' | hbk
        · exact hp_not_r hr'
        · exact hp_not_b (hp.dvd_of_dvd_pow hbk)
      · exact hp_not_a ha
    unfold dnint
    set m := round (y 0)
    set num : ℤ := (r : ℤ) * ((b ^ k₀ : ℕ) : ℤ) * a₀ - (r₀ : ℤ) * m
    have hnum_ne : num ≠ 0 := by
      intro h0
      have heq : (r : ℤ) * ((b ^ k₀ : ℕ) : ℤ) * a₀ = (r₀ : ℤ) * m := sub_eq_zero.mp h0
      exact hnotdvd ⟨m, heq⟩
    have hnum_ge : (1 : ℝ) ≤ |(num : ℝ)| := by exact_mod_cast Int.one_le_abs hnum_ne
    have hy_eq : y 0 - (m : ℝ) = (num : ℝ) / (r₀ : ℝ) := by
      simp only [y, num, add_zero]; push_cast; field_simp [hr₀pos.ne']
    rw [hy_eq, abs_div, abs_of_pos hr₀pos]
    exact div_le_div_of_nonneg_right hnum_ge hr₀pos.le
  -- By induction on `j ≤ Nat.log b r₀ + 1`, `dnint (y j) = b ^ j * dnint (y 0)`.
  have hgrow : ∀ j ≤ Nat.log b r₀ + 1, dnint (y j) = ((b ^ j : ℕ) : ℝ) * dnint (y 0) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ihj =>
      have hprev := hall j (by omega)
      have hstep : y (j + 1) = (b : ℝ) * y j := by
        simp only [y, ← add_assoc, pow_succ, Nat.cast_mul]; ring
      rw [hstep, dnint_nat_mul_of_lt (by omega) hprev, ihj (by omega), pow_succ, Nat.cast_mul]
      ring
  set jmax := Nat.log b r₀ + 1
  have hlt := hall jmax (le_refl _)
  rw [hgrow jmax (le_refl _)] at hlt
  have hpow_gt : (r₀ : ℝ) < ((b ^ jmax : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < b) r₀
  have hge1 : 1 < ((b ^ jmax : ℕ) : ℝ) * dnint (y 0) := by
    calc (1 : ℝ) = (r₀ : ℝ) * (1 / (r₀ : ℝ)) := by field_simp [hr₀pos.ne']
      _ < ((b ^ jmax : ℕ) : ℝ) * (1 / (r₀ : ℝ)) := mul_lt_mul_of_pos_right hpow_gt (by positivity)
      _ ≤ ((b ^ jmax : ℕ) : ℝ) * dnint (y 0) := mul_le_mul_of_nonneg_left hy0_ge (by positivity)
  have hhalf : 1 / (2 * (b : ℝ)) ≤ 1 := by
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
    rw [div_le_one (by positivity)]; linarith
  linarith

lemma fold_max_ge_init {α : Type*} (s : Finset α) (b : ℝ) (g : α → ℝ) :
    b ≤ s.fold max b g := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.fold_insert ha]; exact le_trans ih (le_max_right _ _)

lemma fold_max_ge_of_mem {α : Type*} (s : Finset α) (b : ℝ) (g : α → ℝ) {x : α} (hx : x ∈ s) :
    g x ≤ s.fold max b g := by
  induction s using Finset.induction_on with
  | empty => simp at hx
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact le_max_left _ _
    · exact le_trans (ih hxs) (le_max_right _ _)

lemma fold_max_le_of {α : Type*} (s : Finset α) (b c : ℝ) (g : α → ℝ)
    (hb : b ≤ c) (hg : ∀ x ∈ s, g x ≤ c) : s.fold max b g ≤ c := by
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact max_le (hg a (Finset.mem_insert_self a s))
      (ih fun x hx => hg x (Finset.mem_insert_of_mem hx))

/-- **Unconditional Theorem 6 (Abel Partial Summation for `deltaAP`)**:
Multiplying `G` by a smooth phase `m ↦ e(m * β)` inflates `‖deltaAP f G y q a‖` by at most
`1 + 2π y |β|` times the prefix maximum `max_{1 ≤ u ≤ y} ‖deltaAP f G u q a‖`. -/
theorem norm_deltaAP_mul_e_le (f : ℕ → ℝ) (G : ℕ → ℂ) (β : ℝ) (y q a : ℕ) :
    ‖deltaAP f (fun m => G m * e ((m : ℝ) * β)) y q a‖ ≤
      (1 + 2 * Real.pi * (y : ℝ) * |β|) *
        ((Finset.Icc 1 y).fold max (0 : ℝ) fun u => ‖deltaAP f G u q a‖) := by
  set M := (Finset.Icc 1 y).fold max (0 : ℝ) fun u => ‖deltaAP f G u q a‖
  have hM_nn : 0 ≤ M := fold_max_ge_init _ _ _
  have hM_ge : ∀ u ∈ Finset.Icc 1 y, ‖deltaAP f G u q a‖ ≤ M :=
    fun _ hu => fold_max_ge_of_mem _ _ _ hu
  -- Define the per-integer increment `c m` so `deltaAP f G u q a = ∑_{m=1}^u c m`.
  set c : ℕ → ℂ := fun m =>
    (if m % q = a % q then (f m : ℂ) * G m else 0) -
    ((Nat.totient q : ℂ)⁻¹) * (if Nat.Coprime m q then (f m : ℂ) * G m else 0)
  have hdelta_eq : ∀ (u : ℕ) (H : ℕ → ℂ),
      deltaAP f (fun m => G m * H m) u q a = ∑ m ∈ Finset.Icc 1 u, c m * H m := by
    intro u H
    unfold deltaAP
    simp only [c, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
    · rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
  have hS_eq : ∀ u : ℕ, deltaAP f G u q a = ∑ m ∈ Finset.Icc 1 u, c m := by
    intro u
    simpa using hdelta_eq u (fun _ => 1)
  rw [hdelta_eq y (fun m => e ((m : ℝ) * β))]
  by_cases hy0 : y = 0
  · subst hy0; simp [hM_nn]
  · -- Exact Abel summation by parts on `Icc 1 y`.
    set S : ℕ → ℂ := fun u => ∑ m ∈ Finset.Icc 1 u, c m
    have hS0 : S 0 = 0 := by simp [S]
    have hS_step : ∀ m : ℕ, 1 ≤ m → c m = S m - S (m - 1) := by
      intro m hm
      simp only [S]
      have hIcc : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
      rw [hIcc, Finset.sum_insert hnot]; ring
    have habel : ∑ m ∈ Finset.Icc 1 y, c m * e ((m : ℝ) * β) =
        S y * e ((y : ℝ) * β) +
          ∑ m ∈ Finset.Icc 1 (y - 1), S m * (e ((m : ℝ) * β) - e (((m + 1 : ℕ) : ℝ) * β)) := by
      clear hM_nn hM_ge hdelta_eq hS_eq M
      induction y with
      | zero => exact absurd rfl hy0
      | succ n ih =>
        by_cases hn : n = 0
        · subst hn; simp [S]
        · have hn1 : 1 ≤ n := by omega
          have hIcc1 : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hIcc2 : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc1, Finset.sum_insert (by simp), ih hn, Nat.add_sub_cancel, hIcc2,
              Finset.sum_insert (by simp; omega), hS_step (n + 1) (by omega), Nat.add_sub_cancel]
          ring
    rw [habel]
    have hdiff_e : ∀ m : ℕ, ‖e ((m : ℝ) * β) - e (((m + 1 : ℕ) : ℝ) * β)‖ ≤ 2 * Real.pi * |β| := by
      intro m
      have hfac : e ((m : ℝ) * β) - e (((m + 1 : ℕ) : ℝ) * β) = e ((m : ℝ) * β) * (1 - e β) := by
        rw [mul_sub, mul_one, ← e_add]
        congr 2; push_cast; ring
      rw [hfac, norm_mul, norm_e, one_mul, norm_one_sub_e]
      have hsin : |Real.sin (Real.pi * β)| ≤ |Real.pi * β| := Real.abs_sin_le_abs
      rw [abs_mul, abs_of_pos Real.pi_pos] at hsin
      linarith
    calc ‖S y * e ((y : ℝ) * β) +
            ∑ m ∈ Finset.Icc 1 (y - 1), S m * (e ((m : ℝ) * β) - e (((m + 1 : ℕ) : ℝ) * β))‖
        ≤ ‖S y * e ((y : ℝ) * β)‖ +
            ‖∑ m ∈ Finset.Icc 1 (y - 1), S m * (e ((m : ℝ) * β) - e (((m + 1 : ℕ) : ℝ) * β))‖ :=
          norm_add_le _ _
      _ ≤ M + ∑ m ∈ Finset.Icc 1 (y - 1), ‖S m * (e ((m : ℝ) * β) - e (((m + 1 : ℕ) : ℝ) * β))‖ := by
          have h1 : ‖S y * e ((y : ℝ) * β)‖ ≤ M := by
            rw [norm_mul, norm_e, mul_one]
            change ‖∑ m ∈ Finset.Icc 1 y, c m‖ ≤ M
            rw [← hS_eq y]
            exact hM_ge y (Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩)
          linarith [norm_sum_le (Finset.Icc 1 (y - 1))
            (fun m => S m * (e ((m : ℝ) * β) - e (((m + 1 : ℕ) : ℝ) * β)))]
      _ ≤ M + ∑ _m ∈ Finset.Icc 1 (y - 1), (M * (2 * Real.pi * |β|)) := by
          gcongr with m hm
          rw [norm_mul]
          have hm_le : ‖S m‖ ≤ M := by
            change ‖∑ k ∈ Finset.Icc 1 m, c k‖ ≤ M
            rw [← hS_eq m]
            have hm' := Finset.mem_Icc.mp hm
            exact hM_ge m (Finset.mem_Icc.mpr ⟨hm'.1, by omega⟩)
          exact mul_le_mul hm_le (hdiff_e m) (norm_nonneg _) hM_nn
      _ = M + ((y - 1 : ℕ) : ℝ) * (M * (2 * Real.pi * |β|)) := by simp [Nat.card_Icc]
      _ ≤ (1 + 2 * Real.pi * (y : ℝ) * |β|) * M := by
          have hyl : ((y - 1 : ℕ) : ℝ) ≤ (y : ℝ) := by exact_mod_cast Nat.sub_le y 1
          have hnn : 0 ≤ M * (2 * Real.pi * |β|) := by positivity
          nlinarith

/-! ### 9. NEW Unconditional Exponential & Arithmetic Lemmas (`M_L`, `q ≤ φ(q) τ(q)`, `∑ 1/φ(q)`, Trivial AP) -/

private lemma norm_dft_le_one {b r L : ℕ} (hb : 2 ≤ b) {F : ℕ → ℂ} (hF : isModRDigitFn b r L F) (h : ℕ) :
    ‖dft (b ^ L) F h‖ ≤ 1 := by
  unfold dft
  have hP_pos : (0 : ℝ) < ((b ^ L : ℕ) : ℝ) := by positivity
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hsum : ‖∑ n ∈ Finset.range (b ^ L), F n * e (-((n : ℝ) * (h : ℝ) / ((b ^ L : ℕ) : ℝ)))‖ ≤
      ((b ^ L : ℕ) : ℝ) := by
    calc _ ≤ ∑ n ∈ Finset.range (b ^ L), ‖F n * e (-((n : ℝ) * (h : ℝ) / ((b ^ L : ℕ) : ℝ)))‖ :=
            norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.range (b ^ L), (1 : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [norm_mul, norm_e, mul_one]; exact hF.1 n (Finset.mem_range.mp hn)
      _ = ((b ^ L : ℕ) : ℝ) := by simp
  calc (((b ^ L : ℕ) : ℝ))⁻¹ * _ ≤ (((b ^ L : ℕ) : ℝ))⁻¹ * ((b ^ L : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ hP_pos.ne'

/-- **Unconditional Lemma**: From `2 * log (r (5 + log b)) / log b < 1 / 20`,
`M_L = (r (5 + log b))^L ≤ (r (5 + log b)) * N^(1 / 40)` for `N ≥ 2`. -/
theorem M_L_le_const_mul_N_rpow {r b : ℕ} (hr : 2 ≤ r) (hb : 2 * r < b)
    (hsmall : 2 * Real.log ((r : ℝ) * (5 + Real.log (b : ℝ))) / Real.log (b : ℝ) < 1 / 20)
    {N : ℕ} (hN : 2 ≤ N) :
    let L := Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ))
    ((r : ℝ) * (5 + Real.log (b : ℝ))) ^ L ≤
      ((r : ℝ) * (5 + Real.log (b : ℝ))) * (N : ℝ) ^ ((1 : ℝ) / 40) := by
  intro L
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  set B : ℝ := (r : ℝ) * (5 + Real.log (b : ℝ))
  have hB_gt1 : 1 < B := by
    have h2r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    dsimp only [B]; nlinarith
  have hB_pos : 0 < B := by linarith
  have hlogB_pos : 0 < Real.log B := Real.log_pos hB_gt1
  have hL_le : (L : ℝ) ≤ Real.log (N : ℝ) / Real.log (b : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg hlogN_pos.le hlogb_pos.le)).le
  have hratio : Real.log B / Real.log (b : ℝ) < 1 / 40 := by
    have h1 := (div_lt_iff₀ hlogb_pos).mp hsmall
    rw [div_lt_iff₀ hlogb_pos]; linarith
  have hexp_le : (L : ℝ) * Real.log B ≤ Real.log B + (1 / 40 : ℝ) * Real.log (N : ℝ) := by
    have h1 : (L : ℝ) * Real.log B ≤ (Real.log (N : ℝ) / Real.log (b : ℝ) + 1) * Real.log B :=
      mul_le_mul_of_nonneg_right hL_le hlogB_pos.le
    have h3 : Real.log (N : ℝ) * (Real.log B / Real.log (b : ℝ)) ≤ Real.log (N : ℝ) * (1 / 40 : ℝ) :=
      mul_le_mul_of_nonneg_left hratio.le hlogN_pos.le
    have h2 : Real.log (N : ℝ) / Real.log (b : ℝ) * Real.log B =
        Real.log (N : ℝ) * (Real.log B / Real.log (b : ℝ)) := by ring
    linarith
  rw [show B ^ L = Real.exp ((L : ℝ) * Real.log B) by
        rw [← Real.rpow_natCast B L, Real.rpow_def_of_pos hB_pos, mul_comm],
      show B * (N : ℝ) ^ ((1 : ℝ) / 40) = Real.exp (Real.log B + (1 / 40 : ℝ) * Real.log (N : ℝ)) by
        rw [Real.exp_add, Real.exp_log hB_pos, Real.rpow_def_of_pos hN_pos, mul_comm (Real.log (N : ℝ))]]
  exact Real.exp_le_exp.mpr hexp_le

lemma rpow_neg_le_log_rpow_neg {δ A₀ : ℝ} (hδ : 0 < δ) (hA₀ : 0 < A₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → (N : ℝ) ^ (-δ) ≤ C * (Real.log (N : ℝ)) ^ (-A₀) := by
  set m : ℕ := Nat.ceil A₀
  have hm : A₀ ≤ (m : ℝ) := Nat.le_ceil A₀
  set C : ℝ := (m.factorial : ℝ) / δ ^ m * (Real.log 2) ^ (A₀ - (m : ℝ))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun N hN => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_ge : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hlog2_pos hlogN_ge
  have htaylor : (δ * Real.log (N : ℝ)) ^ m / (m.factorial : ℝ) ≤ (N : ℝ) ^ δ := by
    rw [Real.rpow_def_of_pos hN_pos, mul_comm (Real.log (N : ℝ)) δ]
    exact Real.pow_div_factorial_le_exp (δ * Real.log (N : ℝ)) (by positivity) m
  rw [mul_pow] at htaylor
  have hlog_pow : (Real.log (N : ℝ)) ^ A₀ ≤
      (Real.log 2) ^ (A₀ - (m : ℝ)) * (Real.log (N : ℝ)) ^ m := by
    have h1 := Real.rpow_le_rpow_of_nonpos hlog2_pos hlogN_ge (by linarith : A₀ - (m : ℝ) ≤ 0)
    rw [show (Real.log (N : ℝ)) ^ A₀ = (Real.log (N : ℝ)) ^ (A₀ - (m : ℝ)) * (Real.log (N : ℝ)) ^ (m : ℝ) by
      rw [← Real.rpow_add hlogN_pos]; congr 1; ring, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hkey : (Real.log (N : ℝ)) ^ A₀ ≤ C * (N : ℝ) ^ δ := by
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hdm : (0 : ℝ) < δ ^ m := pow_pos hδ m
    have hstep : (Real.log (N : ℝ)) ^ m ≤ (m.factorial : ℝ) / δ ^ m * (N : ℝ) ^ δ := by
      have h1 := (div_le_iff₀ hfac).mp htaylor
      rw [div_mul_eq_mul_div, le_div_iff₀ hdm]; linarith
    calc _ ≤ (Real.log 2) ^ (A₀ - (m : ℝ)) * ((m.factorial : ℝ) / δ ^ m * (N : ℝ) ^ δ) :=
            le_trans hlog_pow (mul_le_mul_of_nonneg_left hstep (by positivity))
      _ = C * (N : ℝ) ^ δ := by dsimp only [C]; ring
  rw [Real.rpow_neg hN_pos.le, Real.rpow_neg hlogN_pos.le]
  have hNδ_pos : 0 < (N : ℝ) ^ δ := Real.rpow_pos_of_pos hN_pos δ
  have hLA_pos : 0 < (Real.log (N : ℝ)) ^ A₀ := Real.rpow_pos_of_pos hlogN_pos A₀
  have hkey' : (Real.log (N : ℝ)) ^ A₀ ≤ max 1 C * (N : ℝ) ^ δ :=
    le_trans hkey (mul_le_mul_of_nonneg_right (le_max_right _ _) hNδ_pos.le)
  rw [inv_le_iff_one_le_mul₀ hNδ_pos]
  calc (1 : ℝ) = (Real.log (N : ℝ)) ^ A₀ * ((Real.log (N : ℝ)) ^ A₀)⁻¹ := (mul_inv_cancel₀ hLA_pos.ne').symm
    _ ≤ (max 1 C * (N : ℝ) ^ δ) * ((Real.log (N : ℝ)) ^ A₀)⁻¹ :=
        mul_le_mul_of_nonneg_right hkey' (inv_nonneg.mpr hLA_pos.le)
    _ = max 1 C * ((Real.log (N : ℝ)) ^ A₀)⁻¹ * (N : ℝ) ^ δ := by ring

/-- **NEW Unconditional Arithmetic Lemma**: `q ≤ φ(q) * τ(q)` for all `q ≥ 1`. -/
theorem nat_le_totient_mul_card_divisors : ∀ q : ℕ, 1 ≤ q → q ≤ Nat.totient q * (Nat.divisors q).card := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq1
    by_cases h1 : q = 1
    · subst h1; simp
    · have hp : q.minFac.Prime := Nat.minFac_prime h1
      set p := q.minFac
      set k := q.factorization p
      have hpdvd : p ∣ q := Nat.minFac_dvd q
      have hk1 : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp (by omega) hpdvd
      have hpk_dvd : p ^ k ∣ q := Nat.ordProj_dvd q p
      set m := q / p ^ k
      have hq_eq : q = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 => by rw [hm0, mul_zero] at hq_eq; omega
      have hpk_ge2 : 2 ≤ p ^ k := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk1
      have hm_lt : m < q := by nlinarith
      have hcop : Nat.Coprime (p ^ k) m := by
        have hnotdvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp (by omega)
        exact (hp.coprime_iff_not_dvd.mpr hnotdvd).pow_left k
      have hih_m := ih m hm_lt hm1
      have hpk_bound : p ^ k ≤ Nat.totient (p ^ k) * (Nat.divisors (p ^ k)).card := by
        rw [Nat.totient_prime_pow hp (by omega : 0 < k), Nat.divisors_prime_pow hp,
            Finset.card_map, Finset.card_range]
        have h2p : p ≤ (p - 1) * (k + 1) := by
          have hp2 := hp.two_le
          have h1' : p ≤ (p - 1) * 2 := by omega
          exact le_trans h1' (Nat.mul_le_mul_left (p - 1) (by omega : 2 ≤ k + 1))
        calc p ^ k = p ^ (k - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hk1]
          _ ≤ p ^ (k - 1) * ((p - 1) * (k + 1)) := Nat.mul_le_mul_left _ h2p
          _ = p ^ (k - 1) * (p - 1) * (k + 1) := by ring
      have htot_mul : Nat.totient q = Nat.totient (p ^ k) * Nat.totient m := by
        rw [hq_eq, Nat.totient_mul hcop]
      have hdiv_mul : (Nat.divisors q).card = (Nat.divisors (p ^ k)).card * (Nat.divisors m).card := by
        rw [hq_eq]; exact hcop.card_divisors_mul
      rw [htot_mul, hdiv_mul]
      calc q = p ^ k * m := hq_eq
        _ ≤ (Nat.totient (p ^ k) * (Nat.divisors (p ^ k)).card) *
              (Nat.totient m * (Nat.divisors m).card) := Nat.mul_le_mul hpk_bound hih_m
        _ = Nat.totient (p ^ k) * Nat.totient m *
              ((Nat.divisors (p ^ k)).card * (Nat.divisors m).card) := by ring

/-- **NEW Unconditional Analytic Lemma**: `∑_{q=1}^Q 1 / φ(q) ≤ (1 + log Q)^2` for all `Q ≥ 1`. -/
theorem sum_inv_totient_le {Q : ℕ} (hQ : 1 ≤ Q) :
    ∑ q ∈ Finset.Icc 1 Q, (Nat.totient q : ℝ)⁻¹ ≤ (1 + Real.log (Q : ℝ)) ^ 2 := by
  have hstep1 : ∑ q ∈ Finset.Icc 1 Q, (Nat.totient q : ℝ)⁻¹ ≤
      ∑ q ∈ Finset.Icc 1 Q, ((Nat.divisors q).card : ℝ) / (q : ℝ) := by
    refine Finset.sum_le_sum fun q hq => ?_
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hphipos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
    have hle : (q : ℝ) ≤ (Nat.totient q : ℝ) * ((Nat.divisors q).card : ℝ) := by
      exact_mod_cast nat_le_totient_mul_card_divisors q hq1
    rw [inv_eq_one_div, div_le_div_iff₀ hphipos hqpos]
    linarith
  have hstep2 : ∑ q ∈ Finset.Icc 1 Q, ((Nat.divisors q).card : ℝ) / (q : ℝ) ≤
      (∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ)) ^ 2 := by
    have hrewrite : ∑ q ∈ Finset.Icc 1 Q, ((Nat.divisors q).card : ℝ) / (q : ℝ) =
        ∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ Finset.Icc 1 Q, if d ∣ q then (1 : ℝ) / (q : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq' := Finset.mem_Icc.mp hq
      have hsub : (Finset.Icc 1 Q).filter (fun d => d ∣ q) = Nat.divisors q := by
        ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨_, _⟩, hd⟩; exact ⟨hd, by omega⟩
        · rintro ⟨hd, _⟩
          have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (by omega)
          have hdq : d ≤ q := Nat.le_of_dvd (by omega) hd
          exact ⟨⟨hd1, by omega⟩, hd⟩
      rw [← Finset.sum_filter, hsub, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hrewrite, Finset.sum_comm, sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd' := Finset.mem_Icc.mp hd
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hmap : ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => d ∣ q), (1 : ℝ) / (q : ℝ) =
        ∑ k ∈ ((Finset.Icc 1 Q).filter (fun q => d ∣ q)).image (fun q => q / d),
          (1 : ℝ) / (d : ℝ) * ((1 : ℝ) / (k : ℝ)) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun q hq => ?_
        have hq' := Finset.mem_filter.mp hq
        have hmul : d * (q / d) = q := Nat.mul_div_cancel' hq'.2
        have hcast : (q : ℝ) = (d : ℝ) * ((q / d : ℕ) : ℝ) := by exact_mod_cast hmul.symm
        rw [hcast, one_div, one_div, one_div, mul_inv]
      · intro q₁ hq₁ q₂ hq₂ heq
        have h1 := (Finset.mem_filter.mp hq₁).2
        have h2 := (Finset.mem_filter.mp hq₂).2
        dsimp only at heq
        calc q₁ = d * (q₁ / d) := (Nat.mul_div_cancel' h1).symm
          _ = d * (q₂ / d) := by rw [heq]
          _ = q₂ := Nat.mul_div_cancel' h2
    rw [hmap]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨q, hq, rfl⟩
    have hq' := Finset.mem_filter.mp hq
    have hq_icc := Finset.mem_Icc.mp hq'.1
    have hmul : d * (q / d) = q := Nat.mul_div_cancel' hq'.2
    have hk1 : 1 ≤ q / d := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hmul; have hq1 := hq_icc.1; omega
    have hkQ : q / d ≤ Q := le_trans (Nat.div_le_self q d) hq_icc.2
    exact Finset.mem_Icc.mpr ⟨hk1, hkQ⟩
  have hharm := harmonic_le_one_add_log Q hQ
  have hnn : 0 ≤ ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  exact le_trans hstep1 (le_trans hstep2 (pow_le_pow_left₀ hnn hharm 2))

lemma abs_stdWeightVal_le_one_add_log (f : ArithWeight) {N m : ℕ} (hN : 2 ≤ N) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    |stdWeightVal f m| ≤ 1 + Real.log (N : ℝ) := by
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  cases f with
  | vonMangoldt =>
    simp only [stdWeightVal]
    rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have h1 := ArithmeticFunction.vonMangoldt_le_log (n := m)
    have h2 : Real.log (m : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hmN)
    linarith
  | mobius =>
    simp only [stdWeightVal]
    have h1 : |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by
      by_cases hsq : Squarefree m
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
        simp [abs_pow]
      · have h0 : ArithmeticFunction.moebius m = 0 := by
          simp [ArithmeticFunction.moebius, hsq]
        rw [h0]; simp
    linarith
  | liouville =>
    simp only [stdWeightVal, abs_pow, abs_neg, abs_one, one_pow]
    linarith

lemma card_Icc_mod_eq_le (y q a : ℕ) (hq : 1 ≤ q) :
    ((Finset.Icc 1 y).filter (fun m => m % q = a % q)).card ≤ y / q + 1 := by
  have hsub : ((Finset.Icc 1 y).filter (fun m => m % q = a % q)).image (fun m => m / q) ⊆
      Finset.range (y / q + 1) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
    have hm_le : m ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hm_le))
  have hinj : Set.InjOn (fun m => m / q) ((Finset.Icc 1 y).filter (fun m => m % q = a % q)) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have h1 := (Finset.mem_filter.mp hm₁).2
    have h2 := (Finset.mem_filter.mp hm₂).2
    have hd1 := Nat.div_add_mod m₁ q
    have hd2 := Nat.div_add_mod m₂ q
    dsimp only at heq
    rw [← hd1, ← hd2, heq, h1, h2]
  calc ((Finset.Icc 1 y).filter (fun m => m % q = a % q)).card
      = (((Finset.Icc 1 y).filter (fun m => m % q = a % q)).image (fun m => m / q)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (y / q + 1)).card := Finset.card_le_card hsub
    _ = y / q + 1 := Finset.card_range _

/-- **NEW Unconditional Trivial AP Sum Bound (`trivial_AP_sum_bound`)**:
For every `f ∈ {Λ, μ, λ}`, every `N ≥ 2`, every `1 ≤ Q ≤ N`, and every `1`-bounded `G : ℕ → ℂ`:
`∑_{q=1}^Q maxAPMod N q (deltaAP (stdWeightVal f) G) ≤ 4 * N * (1 + log N)^3`. -/
theorem trivial_AP_sum_bound (f : ArithWeight) {N Q : ℕ} (hN : 2 ≤ N) (hQ1 : 1 ≤ Q) (hQN : Q ≤ N)
    (G : ℕ → ℂ) (hG : ∀ m, ‖G m‖ ≤ 1) :
    ∑ q ∈ Finset.Icc 1 Q, maxAPMod N q (deltaAP (stdWeightVal f) G) ≤
      4 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 := by
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have h1logN : 0 ≤ 1 + Real.log (N : ℝ) := by linarith
  have hq_bound : ∀ q ∈ Finset.Icc 1 Q,
      maxAPMod N q (deltaAP (stdWeightVal f) G) ≤
        3 * (Nat.totient q : ℝ)⁻¹ * (N : ℝ) * (1 + Real.log (N : ℝ)) := by
    intro q hq
    have hq_icc := Finset.mem_Icc.mp hq
    have hq1 : 1 ≤ q := hq_icc.1
    have hqN : q ≤ N := le_trans hq_icc.2 hQN
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hphipos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
    have hinv_le : (q : ℝ)⁻¹ ≤ (Nat.totient q : ℝ)⁻¹ :=
      inv_anti₀ hphipos (by exact_mod_cast Nat.totient_le q)
    unfold maxAPMod
    refine fold_max_le_of _ _ _ _ (by positivity) fun y hy => ?_
    refine fold_max_le_of _ _ _ _ (by positivity) fun a _ => ?_
    have hy_icc := Finset.mem_Icc.mp hy
    unfold deltaAP
    have hterm_norm : ∀ m ∈ Finset.Icc 1 y, ‖(stdWeightVal f m : ℂ) * G m‖ ≤ 1 + Real.log (N : ℝ) := by
      intro m hm
      have hm_icc := Finset.mem_Icc.mp hm
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |stdWeightVal f m| * ‖G m‖
          ≤ (1 + Real.log (N : ℝ)) * 1 :=
            mul_le_mul (abs_stdWeightVal_le_one_add_log f hN hm_icc.1 (le_trans hm_icc.2 hy_icc.2))
              (hG m) (norm_nonneg _) h1logN
        _ = 1 + Real.log (N : ℝ) := mul_one _
    have h1 : ‖∑ m ∈ (Finset.Icc 1 y).filter (fun m => m % q = a % q), (stdWeightVal f m : ℂ) * G m‖ ≤
        2 * (q : ℝ)⁻¹ * (N : ℝ) * (1 + Real.log (N : ℝ)) := by
      have hcard : (((Finset.Icc 1 y).filter (fun m => m % q = a % q)).card : ℝ) ≤
          2 * (N : ℝ) / (q : ℝ) := by
        have h1' := card_Icc_mod_eq_le y q a hq1
        have h2' : y / q ≤ N / q := Nat.div_le_div_right hy_icc.2
        have h3' : 1 ≤ N / q := (Nat.le_div_iff_mul_le hq1).mpr (by simpa using hqN)
        have h4' : (y / q + 1) * q ≤ 2 * N := by
          have hdiv := Nat.div_mul_le_self N q
          have : y / q + 1 ≤ 2 * (N / q) := by omega
          calc (y / q + 1) * q ≤ 2 * (N / q) * q := Nat.mul_le_mul_right q this
            _ = 2 * (N / q * q) := by ring
            _ ≤ 2 * N := Nat.mul_le_mul_left 2 hdiv
        have h4r : (((Finset.Icc 1 y).filter (fun m => m % q = a % q)).card : ℝ) * (q : ℝ) ≤ 2 * (N : ℝ) := by
          exact_mod_cast le_trans (Nat.mul_le_mul_right q h1') h4'
        exact (le_div_iff₀ hqpos).mpr h4r
      calc _ ≤ ∑ m ∈ (Finset.Icc 1 y).filter (fun m => m % q = a % q), ‖(stdWeightVal f m : ℂ) * G m‖ :=
              norm_sum_le _ _
        _ ≤ ∑ _m ∈ (Finset.Icc 1 y).filter (fun m => m % q = a % q), (1 + Real.log (N : ℝ)) :=
              Finset.sum_le_sum fun m hm => hterm_norm m (Finset.mem_filter.mp hm).1
        _ = (((Finset.Icc 1 y).filter (fun m => m % q = a % q)).card : ℝ) * (1 + Real.log (N : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (N : ℝ) / (q : ℝ)) * (1 + Real.log (N : ℝ)) := mul_le_mul_of_nonneg_right hcard h1logN
        _ = 2 * (q : ℝ)⁻¹ * (N : ℝ) * (1 + Real.log (N : ℝ)) := by rw [div_eq_mul_inv]; ring
    have h2 : ‖((Nat.totient q : ℂ)⁻¹) *
        ∑ m ∈ (Finset.Icc 1 y).filter (fun m => Nat.Coprime m q), (stdWeightVal f m : ℂ) * G m‖ ≤
        (Nat.totient q : ℝ)⁻¹ * (N : ℝ) * (1 + Real.log (N : ℝ)) := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hcard : (((Finset.Icc 1 y).filter (fun m => Nat.Coprime m q)).card : ℝ) ≤ (N : ℝ) := by
        have h1' : ((Finset.Icc 1 y).filter (fun m => Nat.Coprime m q)).card ≤ y := by
          calc _ ≤ (Finset.Icc 1 y).card := Finset.card_filter_le _ _
            _ = y := by simp
        exact_mod_cast le_trans h1' hy_icc.2
      have hsum : ‖∑ m ∈ (Finset.Icc 1 y).filter (fun m => Nat.Coprime m q), (stdWeightVal f m : ℂ) * G m‖ ≤
          (N : ℝ) * (1 + Real.log (N : ℝ)) := by
        calc _ ≤ ∑ m ∈ (Finset.Icc 1 y).filter (fun m => Nat.Coprime m q), ‖(stdWeightVal f m : ℂ) * G m‖ :=
                norm_sum_le _ _
          _ ≤ ∑ _m ∈ (Finset.Icc 1 y).filter (fun m => Nat.Coprime m q), (1 + Real.log (N : ℝ)) :=
                Finset.sum_le_sum fun m hm => hterm_norm m (Finset.mem_filter.mp hm).1
          _ = (((Finset.Icc 1 y).filter (fun m => Nat.Coprime m q)).card : ℝ) * (1 + Real.log (N : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) := mul_le_mul_of_nonneg_right hcard h1logN
      calc (Nat.totient q : ℝ)⁻¹ * _
          ≤ (Nat.totient q : ℝ)⁻¹ * ((N : ℝ) * (1 + Real.log (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (Nat.totient q : ℝ)⁻¹ * (N : ℝ) * (1 + Real.log (N : ℝ)) := by ring
    calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ 2 * (q : ℝ)⁻¹ * (N : ℝ) * (1 + Real.log (N : ℝ)) +
            (Nat.totient q : ℝ)⁻¹ * (N : ℝ) * (1 + Real.log (N : ℝ)) := add_le_add h1 h2
      _ ≤ 2 * (Nat.totient q : ℝ)⁻¹ * (N : ℝ) * (1 + Real.log (N : ℝ)) +
            (Nat.totient q : ℝ)⁻¹ * (N : ℝ) * (1 + Real.log (N : ℝ)) := by gcongr
      _ = 3 * (Nat.totient q : ℝ)⁻¹ * (N : ℝ) * (1 + Real.log (N : ℝ)) := by ring
  have hlogQ_le : 1 + Real.log (Q : ℝ) ≤ 1 + Real.log (N : ℝ) := by gcongr
  have hsum_phi : ∑ q ∈ Finset.Icc 1 Q, (Nat.totient q : ℝ)⁻¹ ≤ (1 + Real.log (N : ℝ)) ^ 2 :=
    le_trans (sum_inv_totient_le hQ1) (pow_le_pow_left₀
      (by have : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ1); linarith) hlogQ_le 2)
  calc ∑ q ∈ Finset.Icc 1 Q, maxAPMod N q (deltaAP (stdWeightVal f) G)
      ≤ ∑ q ∈ Finset.Icc 1 Q, (3 * (Nat.totient q : ℝ)⁻¹ * (N : ℝ) * (1 + Real.log (N : ℝ))) :=
        Finset.sum_le_sum hq_bound
    _ = 3 * (N : ℝ) * (1 + Real.log (N : ℝ)) * ∑ q ∈ Finset.Icc 1 Q, (Nat.totient q : ℝ)⁻¹ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 3 * (N : ℝ) * (1 + Real.log (N : ℝ)) * (1 + Real.log (N : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum_phi (by positivity)
    _ = 3 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 := by ring
    _ ≤ 4 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 := by nlinarith [pow_nonneg h1logN 3]

/-- **Regime 2 Discharge Theorem (`regime2_nonsmooth_of_hits`)**:
Discharges Regime 2 (`H_nonsmooth`) unconditionally from `norm_dft_modR_le_exp_hits` and
`trivial_AP_sum_bound` with ZERO AP assumption on `H_nonsmooth`! -/
theorem regime2_nonsmooth_of_hits (f : ArithWeight) {r b L N Q : ℕ}
    (hr : 2 ≤ r) (hb : 2 * r < b) (hN : 2 ≤ N) (hQ1 : 1 ≤ Q) (hQN : Q ≤ N)
    {Qset : Finset ℕ} (hQsub : Qset ⊆ Finset.Icc 1 Q)
    {F : ℕ → ℂ} (hF : isModRDigitFn b r L F) (h : ℕ) {C_ns A₀ B_ns : ℝ}
    (hhits :
      Real.exp (-(((Finset.range L).filter (fun m =>
        3 / (8 * (b : ℝ)) ≤ dnint ((r : ℝ) * (h : ℝ) / ((b ^ (m + 1) : ℕ) : ℝ)))).card : ℝ) /
        (2000 * (r : ℝ) ^ 2)) ≤
      C_ns * (Real.log (N : ℝ)) ^ (-(A₀ + B_ns)) / (4 * (1 + Real.log (N : ℝ)) ^ 3)) :
    ∑ q ∈ Qset, ‖dft (b ^ L) F h‖ *
        maxAPMod N q (deltaAP (stdWeightVal f) (fun n => e ((h : ℝ) * (n : ℝ) / ((b ^ L : ℕ) : ℝ)))) ≤
      C_ns * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A₀ + B_ns)) := by
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have h1logN_pos : 0 < 1 + Real.log (N : ℝ) := by linarith
  have hdenom_pos : 0 < 4 * (1 + Real.log (N : ℝ)) ^ 3 := by positivity
  have hdft_le : ‖dft (b ^ L) F h‖ ≤
      C_ns * (Real.log (N : ℝ)) ^ (-(A₀ + B_ns)) / (4 * (1 + Real.log (N : ℝ)) ^ 3) :=
    le_trans (norm_dft_modR_le_exp_hits hr hb hF h) hhits
  have htriv : ∑ q ∈ Qset,
      maxAPMod N q (deltaAP (stdWeightVal f) (fun n => e ((h : ℝ) * (n : ℝ) / ((b ^ L : ℕ) : ℝ)))) ≤
      4 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 :=
    le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg hQsub fun _ _ _ => fold_max_ge_init _ _ _)
      (trivial_AP_sum_bound f hN hQ1 hQN _ fun _ => by rw [norm_e])
  rw [← Finset.mul_sum]
  calc ‖dft (b ^ L) F h‖ * ∑ q ∈ Qset, maxAPMod N q _
      ≤ (C_ns * (Real.log (N : ℝ)) ^ (-(A₀ + B_ns)) / (4 * (1 + Real.log (N : ℝ)) ^ 3)) *
          (4 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3) :=
        mul_le_mul hdft_le htriv (Finset.sum_nonneg fun _ _ => fold_max_ge_init _ _ _)
          (le_trans (norm_nonneg _) hdft_le)
    _ = C_ns * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A₀ + B_ns)) := by
        have h4 : (4 * (1 + Real.log (N : ℝ)) ^ 3 : ℝ) ≠ 0 := hdenom_pos.ne'
        field_simp [h4]

/-! ### 10. NEW Unconditional Exact CRT Identity & Abel Partial Summation (Regime 1) -/

private lemma coprime_mod_left_iff (a q : ℕ) : Nat.Coprime (a % q) q ↔ Nat.Coprime a q := by
  unfold Nat.Coprime
  rw [← Nat.gcd_rec, Nat.gcd_comm]

/-- Indicator of the residue class `m ≡ c (mod r₀)`. -/
def indMod (r₀ c m : ℕ) : ℂ :=
  if m % r₀ = c % r₀ then 1 else 0

/-- **NEW Unconditional Exact CRT Identity (`crt_deltaAP_coprime_bound`)**:
For any `f : ℕ → ℝ`, `1 ≤ y ≤ N`, `1 ≤ q`, `1 ≤ r₀`, `Nat.Coprime q r₀`, `Nat.Coprime a q`,
and `Nat.Coprime c r₀`:
`‖deltaAP f (indMod r₀ c) y q a‖ ≤ 2 * maxAPMod N (q * r₀) (deltaAP f (fun _ => 1))`
with **ZERO error term**! -/
theorem crt_deltaAP_coprime_bound (f : ℕ → ℝ) {N y q r₀ a c : ℕ}
    (hy1 : 1 ≤ y) (hyN : y ≤ N) (hq : 1 ≤ q) (hr₀ : 1 ≤ r₀)
    (hcop : Nat.Coprime q r₀) (ha : Nat.Coprime a q) (hc : Nat.Coprime c r₀) :
    ‖deltaAP f (indMod r₀ c) y q a‖ ≤ 2 * maxAPMod N (q * r₀) (deltaAP f (fun _ => (1 : ℂ))) := by
  have hqr_pos : 0 < q * r₀ := Nat.mul_pos hq hr₀
  have hphi_q_pos : 0 < Nat.totient q := Nat.totient_pos.mpr hq
  have hphi_q_ne : (Nat.totient q : ℂ) ≠ 0 := by exact_mod_cast hphi_q_pos.ne'
  have hcrt : ∀ a' : ℕ, Nat.Coprime a' q →
      ∃ b : ℕ, b < q * r₀ ∧ Nat.Coprime b (q * r₀) ∧ b % q = a' % q ∧ b % r₀ = c % r₀ := by
    intro a' ha'
    let sol := Nat.chineseRemainder hcop a' c
    refine ⟨sol.val % (q * r₀), Nat.mod_lt _ hqr_pos, ?_, ?_, ?_⟩
    · have hmod_q : (sol.val % (q * r₀)) % q = a' % q := by
        rw [Nat.mod_mul_right_mod]; exact sol.property.1
      have hmod_r : (sol.val % (q * r₀)) % r₀ = c % r₀ := by
        rw [Nat.mod_mul_left_mod]; exact sol.property.2
      have hcq : Nat.Coprime (sol.val % (q * r₀)) q := by
        rw [← coprime_mod_left_iff, hmod_q, coprime_mod_left_iff]
        exact ha'
      have hcr : Nat.Coprime (sol.val % (q * r₀)) r₀ := by
        rw [← coprime_mod_left_iff, hmod_r, coprime_mod_left_iff]
        exact hc
      exact hcq.mul_right hcr
    · rw [Nat.mod_mul_right_mod]; exact sol.property.1
    · rw [Nat.mod_mul_left_mod]; exact sol.property.2
  have hfilter_crt : ∀ (a' b : ℕ), b % q = a' % q → b % r₀ = c % r₀ →
      ((Finset.Icc 1 y).filter (fun m => m % q = a' % q)).filter (fun m => m % r₀ = c % r₀) =
        (Finset.Icc 1 y).filter (fun m => m % (q * r₀) = b % (q * r₀)) := by
    intro a' b hbq hbr
    ext m; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hm, hmq⟩, hmr⟩
      refine ⟨hm, ?_⟩
      have h1 : m ≡ b [MOD q] := hmq.trans hbq.symm
      have h2 : m ≡ b [MOD r₀] := hmr.trans hbr.symm
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
    · rintro ⟨hm, hmqr⟩
      have hboth := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mpr hmqr
      exact ⟨⟨hm, hboth.1.trans hbq⟩, hboth.2.trans hbr⟩
  have hsum_ind : ∀ S : Finset ℕ,
      ∑ m ∈ S, (f m : ℂ) * indMod r₀ c m =
        ∑ m ∈ S.filter (fun m => m % r₀ = c % r₀), (f m : ℂ) * (1 : ℂ) := by
    intro S
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold indMod; split_ifs <;> simp
  set M_qr : ℂ := ((Nat.totient (q * r₀) : ℂ)⁻¹) *
      ∑ m ∈ (Finset.Icc 1 y).filter (fun m => Nat.Coprime m (q * r₀)), (f m : ℂ) * (1 : ℂ)
  obtain ⟨b₀, hb₀_lt, hb₀_cop, hb₀_q, hb₀_r⟩ := hcrt a ha
  have hfirst : ∑ m ∈ (Finset.Icc 1 y).filter (fun m => m % q = a % q), (f m : ℂ) * indMod r₀ c m =
      deltaAP f (fun _ => (1 : ℂ)) y (q * r₀) b₀ + M_qr := by
    rw [hsum_ind, hfilter_crt a b₀ hb₀_q hb₀_r]
    unfold deltaAP; dsimp only [M_qr]; ring
  set Uq := (Finset.range q).filter (fun a' => Nat.Coprime a' q)
  have hUq_card : Uq.card = Nat.totient q := by
    dsimp only [Uq]; rw [Nat.totient_eq_card_coprime]
    refine congrArg Finset.card (Finset.filter_congr fun x _ => Nat.coprime_comm)
  have hpart : ((Finset.Icc 1 y).filter (fun m => Nat.Coprime m q)).filter (fun m => m % r₀ = c % r₀) =
      Uq.biUnion (fun a' => ((Finset.Icc 1 y).filter (fun m => m % q = a' % q)).filter (fun m => m % r₀ = c % r₀)) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_biUnion, Uq, Finset.mem_range]
    constructor
    · rintro ⟨⟨hm, hcopm⟩, hmr⟩
      refine ⟨m % q, ⟨Nat.mod_lt m hq, ?_⟩, ⟨hm, (Nat.mod_mod m q).symm⟩, hmr⟩
      rw [coprime_mod_left_iff]; exact hcopm
    · rintro ⟨a', ⟨ha'_lt, ha'_cop⟩, ⟨hm, hmq⟩, hmr⟩
      refine ⟨⟨hm, ?_⟩, hmr⟩
      rw [← coprime_mod_left_iff, hmq, Nat.mod_eq_of_lt ha'_lt]
      exact ha'_cop
  have hdisj : Set.PairwiseDisjoint (↑Uq : Set ℕ)
      (fun a' => ((Finset.Icc 1 y).filter (fun m => m % q = a' % q)).filter (fun m => m % r₀ = c % r₀)) := by
    intro a₁ ha₁ a₂ ha₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro m hm1 hm2
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hm1).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hm2).1).2
    have hl1 := (Finset.mem_range.mp (Finset.mem_filter.mp ha₁).1)
    have hl2 := (Finset.mem_range.mp (Finset.mem_filter.mp ha₂).1)
    rw [Nat.mod_eq_of_lt hl1] at h1; rw [Nat.mod_eq_of_lt hl2] at h2
    exact hne (h1.symm.trans h2)
  have hsecond : ((Nat.totient q : ℂ)⁻¹) *
      ∑ m ∈ (Finset.Icc 1 y).filter (fun m => Nat.Coprime m q), (f m : ℂ) * indMod r₀ c m =
      ((Nat.totient q : ℂ)⁻¹) *
        (∑ a' ∈ Uq, ∑ m ∈ ((Finset.Icc 1 y).filter (fun m => m % q = a' % q)).filter (fun m => m % r₀ = c % r₀),
          (f m : ℂ) * (1 : ℂ)) := by
    rw [hsum_ind, hpart, Finset.sum_biUnion hdisj]
  have hsecond_diff :
      ((Nat.totient q : ℂ)⁻¹) *
        (∑ a' ∈ Uq, ∑ m ∈ ((Finset.Icc 1 y).filter (fun m => m % q = a' % q)).filter (fun m => m % r₀ = c % r₀),
          (f m : ℂ) * (1 : ℂ)) - M_qr =
      ((Nat.totient q : ℂ)⁻¹) *
        ∑ a' ∈ Uq, ((∑ m ∈ ((Finset.Icc 1 y).filter (fun m => m % q = a' % q)).filter (fun m => m % r₀ = c % r₀),
          (f m : ℂ) * (1 : ℂ)) - M_qr) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hUq_card, nsmul_eq_mul, mul_sub,
        inv_mul_cancel_left₀ hphi_q_ne]
  have hdelta_eq : deltaAP f (indMod r₀ c) y q a =
      deltaAP f (fun _ => (1 : ℂ)) y (q * r₀) b₀ -
      ((Nat.totient q : ℂ)⁻¹) *
        ∑ a' ∈ Uq, ((∑ m ∈ ((Finset.Icc 1 y).filter (fun m => m % q = a' % q)).filter (fun m => m % r₀ = c % r₀),
          (f m : ℂ) * (1 : ℂ)) - M_qr) := by
    calc deltaAP f (indMod r₀ c) y q a
        = (deltaAP f (fun _ => (1 : ℂ)) y (q * r₀) b₀ + M_qr) -
          ((Nat.totient q : ℂ)⁻¹) *
            (∑ a' ∈ Uq, ∑ m ∈ ((Finset.Icc 1 y).filter (fun m => m % q = a' % q)).filter (fun m => m % r₀ = c % r₀),
              (f m : ℂ) * (1 : ℂ)) := by conv_lhs => unfold deltaAP; rw [hfirst, hsecond]
      _ = deltaAP f (fun _ => (1 : ℂ)) y (q * r₀) b₀ -
          (((Nat.totient q : ℂ)⁻¹) *
            (∑ a' ∈ Uq, ∑ m ∈ ((Finset.Icc 1 y).filter (fun m => m % q = a' % q)).filter (fun m => m % r₀ = c % r₀),
              (f m : ℂ) * (1 : ℂ)) - M_qr) := by ring
      _ = _ := by rw [hsecond_diff]
  rw [hdelta_eq]
  have hbound_b : ∀ b : ℕ, b < q * r₀ → Nat.Coprime b (q * r₀) →
      ‖deltaAP f (fun _ => (1 : ℂ)) y (q * r₀) b‖ ≤
        maxAPMod N (q * r₀) (deltaAP f (fun _ => (1 : ℂ))) := by
    intro b hb_lt hb_cop
    unfold maxAPMod
    exact le_trans
      (fold_max_ge_of_mem ((Finset.range (q * r₀)).filter (fun b' => Nat.Coprime b' (q * r₀))) (0 : ℝ)
        (fun b' => ‖deltaAP f (fun _ => (1 : ℂ)) y (q * r₀) b'‖)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb_lt, hb_cop⟩))
      (fold_max_ge_of_mem (Finset.Icc 1 N) (0 : ℝ)
        (fun y' => ((Finset.range (q * r₀)).filter (fun b' => Nat.Coprime b' (q * r₀))).fold max (0 : ℝ) fun b' =>
          ‖deltaAP f (fun _ => (1 : ℂ)) y' (q * r₀) b'‖)
        (Finset.mem_Icc.mpr ⟨hy1, hyN⟩))
  have hterm1 : ‖deltaAP f (fun _ => (1 : ℂ)) y (q * r₀) b₀‖ ≤
      maxAPMod N (q * r₀) (deltaAP f (fun _ => (1 : ℂ))) :=
    hbound_b b₀ hb₀_lt hb₀_cop
  have hterm2 : ‖((Nat.totient q : ℂ)⁻¹) *
      ∑ a' ∈ Uq, ((∑ m ∈ ((Finset.Icc 1 y).filter (fun m => m % q = a' % q)).filter (fun m => m % r₀ = c % r₀),
        (f m : ℂ) * (1 : ℂ)) - M_qr)‖ ≤
      maxAPMod N (q * r₀) (deltaAP f (fun _ => (1 : ℂ))) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ a' ∈ Uq, ((∑ m ∈ ((Finset.Icc 1 y).filter (fun m => m % q = a' % q)).filter (fun m => m % r₀ = c % r₀),
        (f m : ℂ) * (1 : ℂ)) - M_qr)‖ ≤
        (Nat.totient q : ℝ) * maxAPMod N (q * r₀) (deltaAP f (fun _ => (1 : ℂ))) := by
      calc _ ≤ ∑ a' ∈ Uq, ‖(∑ m ∈ ((Finset.Icc 1 y).filter (fun m => m % q = a' % q)).filter (fun m => m % r₀ = c % r₀),
                (f m : ℂ) * (1 : ℂ)) - M_qr‖ := norm_sum_le _ _
        _ ≤ ∑ _a' ∈ Uq, maxAPMod N (q * r₀) (deltaAP f (fun _ => (1 : ℂ))) := by
            refine Finset.sum_le_sum fun a' ha' => ?_
            obtain ⟨b', hb'_lt, hb'_cop, hb'_q, hb'_r⟩ := hcrt a' (Finset.mem_filter.mp ha').2
            rw [hfilter_crt a' b' hb'_q hb'_r]
            exact hbound_b b' hb'_lt hb'_cop
        _ = (Nat.totient q : ℝ) * maxAPMod N (q * r₀) (deltaAP f (fun _ => (1 : ℂ))) := by
            rw [Finset.sum_const, hUq_card, nsmul_eq_mul]
    have hphi_r_ne : (Nat.totient q : ℝ) ≠ 0 := by exact_mod_cast hphi_q_pos.ne'
    calc (Nat.totient q : ℝ)⁻¹ * _
        ≤ (Nat.totient q : ℝ)⁻¹ * ((Nat.totient q : ℝ) * maxAPMod N (q * r₀) (deltaAP f (fun _ => (1 : ℂ)))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = maxAPMod N (q * r₀) (deltaAP f (fun _ => (1 : ℂ))) := inv_mul_cancel_left₀ hphi_r_ne _
  calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
    _ ≤ maxAPMod N (q * r₀) (deltaAP f (fun _ => (1 : ℂ))) +
          maxAPMod N (q * r₀) (deltaAP f (fun _ => (1 : ℂ))) := add_le_add hterm1 hterm2
    _ = 2 * maxAPMod N (q * r₀) (deltaAP f (fun _ => (1 : ℂ))) := by ring

/-- **NEW Unconditional CRT + Abel Partial Summation Bound (`crt_abel_coprime_phase_bound`)**:
Combines `crt_deltaAP_coprime_bound` and `norm_deltaAP_mul_e_le`:
for `Nat.Coprime q r₀`, `Nat.Coprime c r₀`, and any real phase `β`:
`maxAPMod N q (deltaAP f (fun m => indMod r₀ c m * e (β * m))) ≤ 2 * (1 + 2π |β| N) * maxAPMod N (q * r₀) (deltaAP f 1)`. -/
theorem crt_abel_coprime_phase_bound (f : ℕ → ℝ) (β : ℝ) {N q r₀ c : ℕ}
    (hq : 1 ≤ q) (hr₀ : 1 ≤ r₀) (hcop : Nat.Coprime q r₀) (hc : Nat.Coprime c r₀) :
    maxAPMod N q (deltaAP f (fun m => indMod r₀ c m * e (β * (m : ℝ)))) ≤
      2 * (1 + 2 * Real.pi * |β| * (N : ℝ)) * maxAPMod N (q * r₀) (deltaAP f (fun _ => (1 : ℂ))) := by
  have hfun : (fun m : ℕ => indMod r₀ c m * e (β * (m : ℝ))) =
      (fun m : ℕ => indMod r₀ c m * e ((m : ℝ) * β)) := funext fun m => by rw [mul_comm β (m : ℝ)]
  rw [hfun]
  have hqr_nn : 0 ≤ maxAPMod N (q * r₀) (deltaAP f (fun _ => (1 : ℂ))) := fold_max_ge_init _ _ _
  have h2qr_nn : 0 ≤ 2 * maxAPMod N (q * r₀) (deltaAP f (fun _ => (1 : ℂ))) :=
    mul_nonneg (by norm_num) hqr_nn
  have hmax_ind : maxAPMod N q (deltaAP f (indMod r₀ c)) ≤
      2 * maxAPMod N (q * r₀) (deltaAP f (fun _ => (1 : ℂ))) := by
    change (Finset.Icc 1 N).fold max (0 : ℝ) (fun y =>
      ((Finset.range q).filter (fun a => Nat.Coprime a q)).fold max (0 : ℝ) fun a =>
        ‖deltaAP f (indMod r₀ c) y q a‖) ≤ _
    refine fold_max_le_of _ _ _ _ h2qr_nn fun y hy => ?_
    refine fold_max_le_of _ _ _ _ h2qr_nn fun a ha => ?_
    have hy' := Finset.mem_Icc.mp hy
    exact crt_deltaAP_coprime_bound f hy'.1 hy'.2 hq hr₀ hcop (Finset.mem_filter.mp ha).2 hc
  have hfac_nn : 0 ≤ 1 + 2 * Real.pi * |β| * (N : ℝ) := by positivity
  have h1 : maxAPMod N q (deltaAP f (fun m => indMod r₀ c m * e ((m : ℝ) * β))) ≤
      (1 + 2 * Real.pi * |β| * (N : ℝ)) * maxAPMod N q (deltaAP f (indMod r₀ c)) := by
    have hM_nn : 0 ≤ maxAPMod N q (deltaAP f (indMod r₀ c)) := fold_max_ge_init _ _ _
    have hprod_nn : 0 ≤ (1 + 2 * Real.pi * |β| * (N : ℝ)) * maxAPMod N q (deltaAP f (indMod r₀ c)) :=
      mul_nonneg hfac_nn hM_nn
    change (Finset.Icc 1 N).fold max (0 : ℝ) (fun y =>
      ((Finset.range q).filter (fun a => Nat.Coprime a q)).fold max (0 : ℝ) fun a =>
        ‖deltaAP f (fun m => indMod r₀ c m * e ((m : ℝ) * β)) y q a‖) ≤ _
    refine fold_max_le_of _ _ _ _ hprod_nn fun y hy => ?_
    refine fold_max_le_of _ _ _ _ hprod_nn fun a ha => ?_
    have hy' := Finset.mem_Icc.mp hy
    have hstep := norm_deltaAP_mul_e_le f (indMod r₀ c) β y q a
    have hfold_le : (Finset.Icc 1 y).fold max (0 : ℝ) (fun m => ‖deltaAP f (indMod r₀ c) m q a‖) ≤
        maxAPMod N q (deltaAP f (indMod r₀ c)) := by
      refine fold_max_le_of _ _ _ _ hM_nn fun m hm => ?_
      have hm' := Finset.mem_Icc.mp hm
      unfold maxAPMod
      exact le_trans
        (fold_max_ge_of_mem ((Finset.range q).filter (fun a' => Nat.Coprime a' q)) (0 : ℝ)
          (fun a' => ‖deltaAP f (indMod r₀ c) m q a'‖) ha)
        (fold_max_ge_of_mem (Finset.Icc 1 N) (0 : ℝ)
          (fun y' => ((Finset.range q).filter (fun a' => Nat.Coprime a' q)).fold max (0 : ℝ) fun a' =>
            ‖deltaAP f (indMod r₀ c) y' q a'‖)
          (Finset.mem_Icc.mpr ⟨hm'.1, le_trans hm'.2 hy'.2⟩))
    have hyN_r : (y : ℝ) ≤ (N : ℝ) := by exact_mod_cast hy'.2
    have hcoeff_le : 1 + 2 * Real.pi * (y : ℝ) * |β| ≤ 1 + 2 * Real.pi * |β| * (N : ℝ) := by
      have : 2 * Real.pi * (y : ℝ) * |β| ≤ 2 * Real.pi * (N : ℝ) * |β| := by
        have hpi : 0 ≤ 2 * Real.pi := by positivity
        have habs : 0 ≤ |β| := abs_nonneg β
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyN_r hpi) habs
      linarith
    calc ‖deltaAP f (fun m => indMod r₀ c m * e ((m : ℝ) * β)) y q a‖
        ≤ (1 + 2 * Real.pi * (y : ℝ) * |β|) *
            ((Finset.Icc 1 y).fold max (0 : ℝ) (fun m => ‖deltaAP f (indMod r₀ c) m q a‖)) := hstep
      _ ≤ (1 + 2 * Real.pi * |β| * (N : ℝ)) * maxAPMod N q (deltaAP f (indMod r₀ c)) :=
          mul_le_mul hcoeff_le hfold_le (fold_max_ge_init _ _ _) hfac_nn
  calc maxAPMod N q (deltaAP f (fun m => indMod r₀ c m * e ((m : ℝ) * β)))
      ≤ (1 + 2 * Real.pi * |β| * (N : ℝ)) * maxAPMod N q (deltaAP f (indMod r₀ c)) := h1
    _ ≤ (1 + 2 * Real.pi * |β| * (N : ℝ)) * (2 * maxAPMod N (q * r₀) (deltaAP f (fun _ => (1 : ℂ)))) :=
        mul_le_mul_of_nonneg_left hmax_ind hfac_nn
    _ = 2 * (1 + 2 * Real.pi * |β| * (N : ℝ)) * maxAPMod N (q * r₀) (deltaAP f (fun _ => (1 : ℂ))) := by ring

/-! ### 11. Collapsed Target 2 Closure (`hyp_lowHeight_modR_collapsed`) -/

private lemma deltaAP_linear_sum (f : ℕ → ℝ) (S : Finset ℕ) (c : ℕ → ℂ) (g : ℕ → ℕ → ℂ) (y q a : ℕ) :
    deltaAP f (fun m => ∑ h ∈ S, c h * g h m) y q a =
      ∑ h ∈ S, c h * deltaAP f (g h) y q a := by
  unfold deltaAP
  have h1 : ∑ m ∈ (Finset.Icc 1 y).filter (fun m => m % q = a % q),
      (f m : ℂ) * ∑ h ∈ S, c h * g h m =
      ∑ h ∈ S, c h * ∑ m ∈ (Finset.Icc 1 y).filter (fun m => m % q = a % q), (f m : ℂ) * g h m := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ((Nat.totient q : ℂ)⁻¹) * ∑ m ∈ (Finset.Icc 1 y).filter (fun m => Nat.Coprime m q),
      (f m : ℂ) * ∑ h ∈ S, c h * g h m =
      ∑ h ∈ S, c h * (((Nat.totient q : ℂ)⁻¹) *
        ∑ m ∈ (Finset.Icc 1 y).filter (fun m => Nat.Coprime m q), (f m : ℂ) * g h m) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => by ring

private lemma maxAPMod_sum_le (N q : ℕ) (f : ℕ → ℝ) (S : Finset ℕ) (c : ℕ → ℂ) (g : ℕ → ℕ → ℂ) :
    maxAPMod N q (deltaAP f (fun m => ∑ h ∈ S, c h * g h m)) ≤
      ∑ h ∈ S, ‖c h‖ * maxAPMod N q (deltaAP f (g h)) := by
  unfold maxAPMod
  have hsum_nn : 0 ≤ ∑ h ∈ S, ‖c h‖ * ((Finset.Icc 1 N).fold max (0 : ℝ) fun y =>
      ((Finset.range q).filter (fun a => Nat.Coprime a q)).fold max (0 : ℝ) fun a =>
        ‖deltaAP f (g h) y q a‖) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (fold_max_ge_init _ _ _)
  refine fold_max_le_of _ _ _ _ hsum_nn fun y hy => ?_
  refine fold_max_le_of _ _ _ _ hsum_nn fun a ha => ?_
  rw [deltaAP_linear_sum]
  calc ‖∑ h ∈ S, c h * deltaAP f (g h) y q a‖
      ≤ ∑ h ∈ S, ‖c h * deltaAP f (g h) y q a‖ := norm_sum_le _ _
    _ = ∑ h ∈ S, ‖c h‖ * ‖deltaAP f (g h) y q a‖ := Finset.sum_congr rfl fun _ _ => norm_mul _ _
    _ ≤ ∑ h ∈ S, ‖c h‖ * ((Finset.Icc 1 N).fold max (0 : ℝ) fun y' =>
          ((Finset.range q).filter (fun a' => Nat.Coprime a' q)).fold max (0 : ℝ) fun a' =>
            ‖deltaAP f (g h) y' q a'‖) := by
        refine Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact le_trans
          (fold_max_ge_of_mem ((Finset.range q).filter (fun a' => Nat.Coprime a' q)) (0 : ℝ)
            (fun a' => ‖deltaAP f (g h) y q a'‖) ha)
          (fold_max_ge_of_mem (Finset.Icc 1 N) (0 : ℝ)
            (fun y' => ((Finset.range q).filter (fun a' => Nat.Coprime a' q)).fold max (0 : ℝ) fun a' =>
              ‖deltaAP f (g h) y' q a'‖) hy)

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + (∑ x ∈ t, f x) := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hinter : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

/-- **Collapsed Low-Height Inputs (`CollapsedLowHeightInputs θ σ₀`)**:
Strictly weaker than Q11696's `LowHeightThreeRegimeInputs`:
- **Eliminates `l1_mass`** (proved unconditionally as `modR_l1_fourier_mass`).
- **Eliminates Regime 2's AP assumption** (discharged unconditionally via `regime2_nonsmooth_of_hits`
  from `norm_dft_modR_le_exp_hits` + `trivial_AP_sum_bound`). -/
structure CollapsedLowHeightInputs (θ σ₀ : ℝ) where
  hθ_pos : 0 < θ
  hθ_lt : θ < 1 / 2
  regimes :
    ∀ (f : ArithWeight) (r b : ℕ), 2 ≤ r → 2 * r < b →
      2 * Real.log ((r : ℝ) * (5 + Real.log (b : ℝ))) / Real.log (b : ℝ) < 1 / 20 →
      ∀ (A₀ : ℝ), 0 < A₀ →
      ∃ (B_s E_crt B_ns C_s C_crt C_ns_card C_ns C_med δ_SH : ℝ),
        0 ≤ B_s ∧ 0 ≤ E_crt ∧ 0 ≤ B_ns ∧
        0 < C_s ∧ 0 < C_crt ∧ 0 < C_ns_card ∧ 0 < C_ns ∧ 0 < C_med ∧ (1 / 40 : ℝ) < δ_SH ∧
        ∀ N : ℕ, 2 ≤ N →
          let L := Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ))
          let P := b ^ L
          let W := rad (b * r)
          let Qset := (Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ))).filter (fun q => Nat.Coprime q W)
          ∀ F : ℕ → ℂ, isModRDigitFn b r L F →
            let H_low_nz : Finset ℕ := (Finset.range P).filter
              (fun (h : ℕ) => h ≠ 0 ∧ ¬ heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) ((P : ℝ) ^ σ₀))
            ∃ (H_smooth H_nonsmooth H_med : Finset ℕ),
              H_low_nz ⊆ H_smooth ∪ H_nonsmooth ∪ H_med ∧
              H_med ⊆ Finset.range P ∧
              (H_smooth.card : ℝ) ≤ C_s * (Real.log (N : ℝ)) ^ B_s ∧
              (∀ h ∈ H_smooth,
                ∑ q ∈ Qset, maxAPMod N q (deltaAP (stdWeightVal f) (fun n => e ((h : ℝ) * (n : ℝ) / (P : ℝ)))) ≤
                  C_crt * (Real.log (N : ℝ)) ^ E_crt *
                    ∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ ((θ + 1 / 2) / 2))),
                      maxAPMod N q (deltaAP (stdWeightVal f) (fun _ => (1 : ℂ)))) ∧
              (H_nonsmooth.card : ℝ) ≤ C_ns_card * (Real.log (N : ℝ)) ^ B_ns ∧
              (∀ h ∈ H_nonsmooth,
                Real.exp (-(((Finset.range L).filter (fun m =>
                  3 / (8 * (b : ℝ)) ≤ dnint ((r : ℝ) * (h : ℝ) / ((b ^ (m + 1) : ℕ) : ℝ)))).card : ℝ) /
                  (2000 * (r : ℝ) ^ 2)) ≤
                C_ns * (Real.log (N : ℝ)) ^ (-(A₀ + B_ns)) / (4 * (1 + Real.log (N : ℝ)) ^ 3)) ∧
              (∀ h ∈ H_med,
                ∑ q ∈ Qset, maxAPMod N q (deltaAP (stdWeightVal f) (fun n => e ((h : ℝ) * (n : ℝ) / (P : ℝ)))) ≤
                  C_med * (N : ℝ) ^ (1 - δ_SH))

/-- **Main Target 2 Theorem (`hyp_lowHeight_modR_collapsed`)**:
Closes verbatim `Hyp_LowHeight_ModR θ σ₀` from verbatim `Pub_BombieriVinogradov` and
`CollapsedLowHeightInputs θ σ₀`. -/
theorem hyp_lowHeight_modR_collapsed {θ σ₀ : ℝ}
    (hBV : Pub_BombieriVinogradov)
    (hIn : CollapsedLowHeightInputs θ σ₀) :
    Hyp_LowHeight_ModR θ σ₀ := by
  intro f r b hr hb hsmall A₀ hA₀
  obtain ⟨B_s, E_crt, B_ns, C_s, C_crt, C_ns_card, C_ns, C_med, δ_SH,
    hBs_nn, hEcrt_nn, hBns_nn, hCs_pos, hCcrt_pos, hCnscard_pos, hCns_pos, hCmed_pos, hδ_gt, hreg⟩ :=
    hIn.regimes f r b hr hb hsmall A₀ hA₀
  set θ' : ℝ := (θ + 1 / 2) / 2
  have hθ'_pos : 0 < θ' := by dsimp only [θ']; linarith [hIn.hθ_pos]
  have hθ'_lt : θ' < 1 / 2 := by dsimp only [θ']; linarith [hIn.hθ_lt]
  set A' : ℝ := A₀ + B_s + E_crt
  have hA'_pos : 0 < A' := by dsimp only [A']; linarith
  obtain ⟨C_BV, hCBV_pos, hBV_bound⟩ := hBV f θ' A' hθ'_pos hθ'_lt hA'_pos
  obtain ⟨C_pow, hCpow_pos, hpow_le⟩ :=
    rpow_neg_le_log_rpow_neg (δ := δ_SH - 1 / 40) (A₀ := A₀) (by linarith) hA₀
  set B_base : ℝ := (r : ℝ) * (5 + Real.log (b : ℝ))
  have hlogb_nn : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))
  have hBbase_pos : 0 < B_base := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    dsimp only [B_base]; nlinarith
  set C_tot : ℝ := C_s * C_crt * C_BV + C_ns_card * C_ns + B_base * C_med * C_pow
  refine ⟨C_tot, by positivity, fun N hN => ?_⟩
  dsimp only
  intro F hF
  set L := Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ))
  set P := b ^ L
  set W := rad (b * r)
  set Q := Nat.floor ((N : ℝ) ^ θ)
  set Qset := (Finset.Icc 1 Q).filter (fun q => Nat.Coprime q W)
  set H_low_nz : Finset ℕ := (Finset.range P).filter
    (fun (h : ℕ) => h ≠ 0 ∧ ¬ heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) ((P : ℝ) ^ σ₀))
  set F_low_nz : ℕ → ℂ := fun n =>
    ∑ h ∈ H_low_nz, dft P F h * e ((h : ℝ) * (n : ℝ) / (P : ℝ))
  set M_L : ℝ := B_base ^ L
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hQ1 : 1 ≤ Q := by
    dsimp only [Q]
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ θ := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) hIn.hθ_pos.le
    exact Nat.le_floor h1
  have hQN : Q ≤ N := by
    dsimp only [Q]
    have hle : (N : ℝ) ^ θ ≤ (N : ℝ) := by
      calc (N : ℝ) ^ θ ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith [hIn.hθ_lt])
        _ = (N : ℝ) := Real.rpow_one _
    exact Nat.floor_le_of_le (by exact_mod_cast hle)
  obtain ⟨H_smooth, H_nonsmooth, H_med, hcov, hmed_sub,
    hcard_sm, hsm_bound, hcard_ns, hns_hits, hmed_bound⟩ := hreg N hN F hF
  set g : ℕ → ℝ := fun h =>
    ∑ q ∈ Qset, ‖dft P F h‖ *
      maxAPMod N q (deltaAP (stdWeightVal f) (fun n => e ((h : ℝ) * (n : ℝ) / (P : ℝ))))
  have hg_nn : ∀ h, 0 ≤ g h := fun h =>
    Finset.sum_nonneg fun q _ => mul_nonneg (norm_nonneg _) (fold_max_ge_init _ _ _)
  have htri : ∑ q ∈ Qset, maxAPMod N q (deltaAP (stdWeightVal f) F_low_nz) ≤ ∑ h ∈ H_low_nz, g h := by
    calc ∑ q ∈ Qset, maxAPMod N q (deltaAP (stdWeightVal f) F_low_nz)
        ≤ ∑ q ∈ Qset, ∑ h ∈ H_low_nz,
            ‖dft P F h‖ * maxAPMod N q (deltaAP (stdWeightVal f) (fun n => e ((h : ℝ) * (n : ℝ) / (P : ℝ)))) :=
          Finset.sum_le_sum fun q _ => maxAPMod_sum_le N q (stdWeightVal f) H_low_nz _ _
      _ = ∑ h ∈ H_low_nz, g h := Finset.sum_comm
  have hsplit : ∑ h ∈ H_low_nz, g h ≤
      (∑ h ∈ H_smooth, g h) + (∑ h ∈ H_nonsmooth, g h) + (∑ h ∈ H_med, g h) := by
    calc ∑ h ∈ H_low_nz, g h
        ≤ ∑ h ∈ H_smooth ∪ H_nonsmooth ∪ H_med, g h :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => hg_nn _)
      _ ≤ (∑ h ∈ H_smooth ∪ H_nonsmooth, g h) + (∑ h ∈ H_med, g h) :=
          sum_union_le_of_nonneg (H_smooth ∪ H_nonsmooth) H_med g hg_nn
      _ ≤ (∑ h ∈ H_smooth, g h) + (∑ h ∈ H_nonsmooth, g h) + (∑ h ∈ H_med, g h) := by
          linarith [sum_union_le_of_nonneg H_smooth H_nonsmooth g hg_nn]
  have hR1 : ∑ h ∈ H_smooth, g h ≤ (C_s * C_crt * C_BV) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀) := by
    have hBV_N := hBV_bound N hN
    have hterm : ∀ h ∈ H_smooth,
        g h ≤ C_crt * C_BV * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A₀ + B_s)) := by
      intro h hh
      have hdft1 : ‖dft P F h‖ ≤ 1 := norm_dft_le_one (by omega) hF h
      have h1 : g h ≤ ∑ q ∈ Qset,
          maxAPMod N q (deltaAP (stdWeightVal f) (fun n => e ((h : ℝ) * (n : ℝ) / (P : ℝ)))) := by
        refine Finset.sum_le_sum fun q _ => ?_
        have hnn : 0 ≤ maxAPMod N q (deltaAP (stdWeightVal f) (fun n => e ((h : ℝ) * (n : ℝ) / (P : ℝ)))) :=
          fold_max_ge_init _ _ _
        calc ‖dft P F h‖ * maxAPMod N q _ ≤ 1 * maxAPMod N q _ := mul_le_mul_of_nonneg_right hdft1 hnn
          _ = maxAPMod N q _ := one_mul _
      have hexp : (Real.log (N : ℝ)) ^ E_crt * (Real.log (N : ℝ)) ^ (-A') =
          (Real.log (N : ℝ)) ^ (-(A₀ + B_s)) := by
        rw [← Real.rpow_add hlogN_pos]; congr 1; dsimp only [A']; ring
      calc g h ≤ C_crt * (Real.log (N : ℝ)) ^ E_crt *
              ∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ')),
                maxAPMod N q (deltaAP (stdWeightVal f) (fun _ => (1 : ℂ))) := le_trans h1 (hsm_bound h hh)
        _ ≤ C_crt * (Real.log (N : ℝ)) ^ E_crt * (C_BV * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A')) :=
            mul_le_mul_of_nonneg_left hBV_N (by positivity)
        _ = C_crt * C_BV * (N : ℝ) * ((Real.log (N : ℝ)) ^ E_crt * (Real.log (N : ℝ)) ^ (-A')) := by ring
        _ = C_crt * C_BV * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A₀ + B_s)) := by rw [hexp]
    have hexp2 : (Real.log (N : ℝ)) ^ B_s * (Real.log (N : ℝ)) ^ (-(A₀ + B_s)) =
        (Real.log (N : ℝ)) ^ (-A₀) := by
      rw [← Real.rpow_add hlogN_pos]; congr 1; ring
    calc ∑ h ∈ H_smooth, g h
        ≤ ∑ _h ∈ H_smooth, (C_crt * C_BV * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A₀ + B_s))) :=
          Finset.sum_le_sum hterm
      _ = (H_smooth.card : ℝ) * (C_crt * C_BV * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A₀ + B_s))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_s * (Real.log (N : ℝ)) ^ B_s) *
            (C_crt * C_BV * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A₀ + B_s))) :=
          mul_le_mul_of_nonneg_right hcard_sm (by positivity)
      _ = (C_s * C_crt * C_BV) * (N : ℝ) *
            ((Real.log (N : ℝ)) ^ B_s * (Real.log (N : ℝ)) ^ (-(A₀ + B_s))) := by ring
      _ = (C_s * C_crt * C_BV) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀) := by rw [hexp2]
  have hR2 : ∑ h ∈ H_nonsmooth, g h ≤ (C_ns_card * C_ns) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀) := by
    have hterm : ∀ h ∈ H_nonsmooth, g h ≤ C_ns * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A₀ + B_ns)) :=
      fun h hh => regime2_nonsmooth_of_hits f hr hb hN hQ1 hQN
        (Finset.filter_subset _ _) hF h (hns_hits h hh)
    have hexp2 : (Real.log (N : ℝ)) ^ B_ns * (Real.log (N : ℝ)) ^ (-(A₀ + B_ns)) =
        (Real.log (N : ℝ)) ^ (-A₀) := by
      rw [← Real.rpow_add hlogN_pos]; congr 1; ring
    calc ∑ h ∈ H_nonsmooth, g h
        ≤ ∑ _h ∈ H_nonsmooth, (C_ns * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A₀ + B_ns))) :=
          Finset.sum_le_sum hterm
      _ = (H_nonsmooth.card : ℝ) * (C_ns * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A₀ + B_ns))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_ns_card * (Real.log (N : ℝ)) ^ B_ns) * (C_ns * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A₀ + B_ns))) :=
          mul_le_mul_of_nonneg_right hcard_ns (by positivity)
      _ = (C_ns_card * C_ns) * (N : ℝ) *
            ((Real.log (N : ℝ)) ^ B_ns * (Real.log (N : ℝ)) ^ (-(A₀ + B_ns))) := by ring
      _ = (C_ns_card * C_ns) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀) := by rw [hexp2]
  have hR3 : ∑ h ∈ H_med, g h ≤ (B_base * C_med * C_pow) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀) := by
    have hsum_dft : ∑ h ∈ H_med, ‖dft P F h‖ ≤ M_L :=
      (Finset.sum_le_sum_of_subset_of_nonneg hmed_sub (fun _ _ _ => norm_nonneg _)).trans
        (modR_l1_fourier_mass hr hb hF)
    have hML_le : M_L ≤ B_base * (N : ℝ) ^ ((1 : ℝ) / 40) :=
      M_L_le_const_mul_N_rpow hr hb hsmall hN
    have hpow_N := hpow_le N hN
    have hterm : ∀ h ∈ H_med, g h ≤ ‖dft P F h‖ * (C_med * (N : ℝ) ^ (1 - δ_SH)) := by
      intro h hh
      dsimp only [g]
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hmed_bound h hh) (norm_nonneg _)
    have hexp_N : (N : ℝ) ^ ((1 : ℝ) / 40) * (N : ℝ) ^ (1 - δ_SH) =
        (N : ℝ) * (N : ℝ) ^ (-(δ_SH - 1 / 40)) := by
      have h1 : (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      rw [← Real.rpow_add hN_pos]
      conv_rhs => arg 1; rw [h1]
      rw [← Real.rpow_add hN_pos]; congr 1; ring
    calc ∑ h ∈ H_med, g h
        ≤ ∑ h ∈ H_med, ‖dft P F h‖ * (C_med * (N : ℝ) ^ (1 - δ_SH)) := Finset.sum_le_sum hterm
      _ = (∑ h ∈ H_med, ‖dft P F h‖) * (C_med * (N : ℝ) ^ (1 - δ_SH)) := by rw [← Finset.sum_mul]
      _ ≤ (B_base * (N : ℝ) ^ ((1 : ℝ) / 40)) * (C_med * (N : ℝ) ^ (1 - δ_SH)) :=
          mul_le_mul_of_nonneg_right (le_trans hsum_dft hML_le) (by positivity)
      _ = B_base * C_med * ((N : ℝ) ^ ((1 : ℝ) / 40) * (N : ℝ) ^ (1 - δ_SH)) := by ring
      _ = B_base * C_med * ((N : ℝ) * (N : ℝ) ^ (-(δ_SH - 1 / 40))) := by rw [hexp_N]
      _ ≤ B_base * C_med * ((N : ℝ) * (C_pow * (Real.log (N : ℝ)) ^ (-A₀))) := by gcongr
      _ = (B_base * C_med * C_pow) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀) := by ring
  dsimp only [C_tot]
  linarith

/-! ### 12. Q11797 Unconditional Closure of Regime 1 (`hsm_bound`) for All Three Weights `{Λ, μ, λ}` -/

/-- Predicate: every prime factor of `r₀` divides `W₀`. -/
def isWSmooth (W₀ r₀ : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ r₀ → p ∣ W₀

/-- **Unconditional Lemma (`coprime_of_W_smooth`)**:
If `Nat.Coprime q (rad W₀)` and `r₀` is `W₀`-smooth (`1 ≤ W₀`), then `Nat.Coprime q r₀`. -/
lemma coprime_of_W_smooth {q W₀ r₀ : ℕ} (hW₀ : 1 ≤ W₀)
    (hcop : Nat.Coprime q (rad W₀)) (hsm : isWSmooth W₀ r₀) :
    Nat.Coprime q r₀ := by
  by_contra hnot
  set g := Nat.gcd q r₀
  have hg_ne1 : g ≠ 1 := hnot
  have hp : g.minFac.Prime := Nat.minFac_prime hg_ne1
  set p := g.minFac
  have hpg : p ∣ g := Nat.minFac_dvd g
  have hpq : p ∣ q := dvd_trans hpg (Nat.gcd_dvd_left q r₀)
  have hpr₀ : p ∣ r₀ := dvd_trans hpg (Nat.gcd_dvd_right q r₀)
  have hpW₀ : p ∣ W₀ := hsm p hp hpr₀
  have hp_mem : p ∈ W₀.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpW₀, by omega⟩
  have hprad : p ∣ rad W₀ := Finset.dvd_prod_of_mem _ hp_mem
  have hpgcd : p ∣ Nat.gcd q (rad W₀) := Nat.dvd_gcd hpq hprad
  rw [hcop.gcd_eq_one] at hpgcd
  exact hp.not_dvd_one hpgcd

/-- **Unconditional Lemma (`smooth_phase_decomp`)**:
Exact residue-class decomposition of a smooth-denominator phase `e((a₀ / r₀ + β) * m)` mod `r₀`. -/
lemma smooth_phase_decomp {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (a₀ : ℤ) (β : ℝ) (m : ℕ) :
    e (((a₀ : ℝ) / (r₀ : ℝ) + β) * (m : ℝ)) =
      ∑ c ∈ Finset.range r₀, e ((a₀ : ℝ) * (c : ℝ) / (r₀ : ℝ)) * (indMod r₀ c m * e (β * (m : ℝ))) := by
  have hmod_lt : m % r₀ < r₀ := Nat.mod_lt m hr₀
  have hsingle : ∑ c ∈ Finset.range r₀,
      e ((a₀ : ℝ) * (c : ℝ) / (r₀ : ℝ)) * (indMod r₀ c m * e (β * (m : ℝ))) =
      e ((a₀ : ℝ) * ((m % r₀ : ℕ) : ℝ) / (r₀ : ℝ)) * e (β * (m : ℝ)) := by
    rw [Finset.sum_eq_single (m % r₀)]
    · simp [indMod]
    · intro c hc hne
      have hc_lt : c < r₀ := Finset.mem_range.mp hc
      have hne_mod : m % r₀ ≠ c % r₀ := by rwa [Nat.mod_eq_of_lt hc_lt, ne_comm]
      simp [indMod, hne_mod]
    · intro hnot; exact absurd (Finset.mem_range.mpr hmod_lt) hnot
  rw [hsingle, ← e_add]
  have hr₀_ne : (r₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : r₀ ≠ 0)
  let qm : ℕ := m / r₀
  have hdiv : m = r₀ * qm + m % r₀ := (Nat.div_add_mod m r₀).symm
  have hdiff : ((a₀ : ℝ) / (r₀ : ℝ) + β) * (m : ℝ) =
      ((a₀ : ℝ) * ((m % r₀ : ℕ) : ℝ) / (r₀ : ℝ) + β * (m : ℝ)) + ((a₀ * (qm : ℤ) : ℤ) : ℝ) := by
    have hm_cast : (m : ℝ) = (r₀ : ℝ) * (qm : ℝ) + ((m % r₀ : ℕ) : ℝ) := by
      exact_mod_cast hdiv
    rw [hm_cast]; push_cast; field_simp [hr₀_ne]; ring
  rw [hdiff, e_add, e_int, mul_one]

/-- **Unconditional Lemma (`noncoprime_vonMangoldt_deltaAP_bound`)**:
For `¬ Nat.Coprime c r₀` and `2 ≤ N`, `1 ≤ y ≤ N`, `1 ≤ q`, `1 ≤ r₀`, the von Mangoldt
discrepancy `deltaAP Λ (indMod r₀ c) y q a` is bounded trivially by `2 * (Nat.log 2 N) * log N`
(only powers of a single prime dividing `gcd(c, r₀)` contribute!). -/
theorem noncoprime_vonMangoldt_deltaAP_bound {N y q r₀ a c : ℕ}
    (hN : 2 ≤ N) (hy1 : 1 ≤ y) (hyN : y ≤ N) (hq : 1 ≤ q) (hr₀ : 1 ≤ r₀)
    (hnot : ¬ Nat.Coprime c r₀) :
    ‖deltaAP (stdWeightVal .vonMangoldt) (indMod r₀ c) y q a‖ ≤
      2 * ((Nat.log 2 N : ℕ) : ℝ) * Real.log (N : ℝ) := by
  set g := Nat.gcd c r₀
  have hp : g.minFac.Prime := Nat.minFac_prime hnot
  set p := g.minFac
  have hpg : p ∣ g := Nat.minFac_dvd g
  have hpc : p ∣ c := dvd_trans hpg (Nat.gcd_dvd_left c r₀)
  have hpr₀ : p ∣ r₀ := dvd_trans hpg (Nat.gcd_dvd_right c r₀)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hsub_bound : ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 y →
      ‖∑ m ∈ S, (stdWeightVal .vonMangoldt m : ℂ) * indMod r₀ c m‖ ≤
        ((Nat.log 2 N : ℕ) : ℝ) * Real.log (N : ℝ) := by
    intro S hS
    set S_nz := S.filter (fun m => m % r₀ = c % r₀ ∧ ArithmeticFunction.vonMangoldt m ≠ 0)
    have hsum_eq : ∑ m ∈ S, (stdWeightVal .vonMangoldt m : ℂ) * indMod r₀ c m =
        ∑ m ∈ S_nz, (ArithmeticFunction.vonMangoldt m : ℂ) := by
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [stdWeightVal, indMod]
      by_cases hmod : m % r₀ = c % r₀
      · by_cases hnz : ArithmeticFunction.vonMangoldt m ≠ 0
        · simp [hmod, hnz]
        · push Not at hnz; simp [hmod, hnz]
      · simp [hmod]
    have hSnz_sub : S_nz ⊆ (Finset.Icc 1 (Nat.log 2 N)).image (fun k => p ^ k) := by
      intro m hm
      have hm' := Finset.mem_filter.mp hm
      have hm_icc := Finset.mem_Icc.mp (hS hm'.1)
      have hm_mod : m % r₀ = c % r₀ := hm'.2.1
      have hm_nz : ArithmeticFunction.vonMangoldt m ≠ 0 := hm'.2.2
      have hpp : IsPrimePow m := by
        by_contra hnp
        exact hm_nz (by simp [ArithmeticFunction.vonMangoldt_apply, hnp])
      obtain ⟨q', k, hq'_prime, hk_pos, hmk⟩ := hpp
      have hq'_nat : q'.Prime := Nat.prime_iff.mpr hq'_prime
      have hpm : p ∣ m := by
        have h1 : m % p = c % p := by
          have := congrArg (· % p) hm_mod
          rwa [Nat.mod_mod_of_dvd _ hpr₀, Nat.mod_mod_of_dvd _ hpr₀] at this
        exact Nat.dvd_of_mod_eq_zero (h1.trans (Nat.dvd_iff_mod_eq_zero.mp hpc))
      have hpq' : p = q' := by
        have h1 : p ∣ q' := hp.dvd_of_dvd_pow (hmk ▸ hpm)
        exact ((Nat.prime_dvd_prime_iff_eq hp hq'_nat).mp h1)
      subst hpq'
      have h2k_le : 2 ^ k ≤ N := by
        calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
          _ = m := hmk
          _ ≤ N := le_trans hm_icc.2 hyN
      have hk_le : k ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by omega) h2k_le
      exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, hmk⟩
    have hcard : S_nz.card ≤ Nat.log 2 N := by
      calc S_nz.card ≤ ((Finset.Icc 1 (Nat.log 2 N)).image (fun k => p ^ k)).card :=
            Finset.card_le_card hSnz_sub
        _ ≤ (Finset.Icc 1 (Nat.log 2 N)).card := Finset.card_image_le
        _ = Nat.log 2 N := by simp
    rw [hsum_eq]
    calc ‖∑ m ∈ S_nz, (ArithmeticFunction.vonMangoldt m : ℂ)‖
        ≤ ∑ m ∈ S_nz, ‖(ArithmeticFunction.vonMangoldt m : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ S_nz, Real.log (N : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm_icc := Finset.mem_Icc.mp (hS (Finset.mem_filter.mp hm).1)
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact le_trans ArithmeticFunction.vonMangoldt_le_log
            (Real.log_le_log (by exact_mod_cast hm_icc.1) (by exact_mod_cast le_trans hm_icc.2 hyN))
      _ = (S_nz.card : ℝ) * Real.log (N : ℝ) := by simp
      _ ≤ ((Nat.log 2 N : ℕ) : ℝ) * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlogN_nn
  unfold deltaAP
  have h1 := hsub_bound ((Finset.Icc 1 y).filter (fun m => m % q = a % q)) (Finset.filter_subset _ _)
  have h2 := hsub_bound ((Finset.Icc 1 y).filter (fun m => Nat.Coprime m q)) (Finset.filter_subset _ _)
  have hphi_ge1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hinv_le1 : (Nat.totient q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hphi_ge1
  have h2' : ‖((Nat.totient q : ℂ)⁻¹) *
      ∑ m ∈ (Finset.Icc 1 y).filter (fun m => Nat.Coprime m q), (stdWeightVal .vonMangoldt m : ℂ) * indMod r₀ c m‖ ≤
      ((Nat.log 2 N : ℕ) : ℝ) * Real.log (N : ℝ) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (Nat.totient q : ℝ)⁻¹ * _ ≤ 1 * (((Nat.log 2 N : ℕ) : ℝ) * Real.log (N : ℝ)) :=
          mul_le_mul hinv_le1 h2 (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
    _ ≤ ((Nat.log 2 N : ℕ) : ℝ) * Real.log (N : ℝ) + ((Nat.log 2 N : ℕ) : ℝ) * Real.log (N : ℝ) :=
        add_le_add h1 h2'
    _ = 2 * ((Nat.log 2 N : ℕ) : ℝ) * Real.log (N : ℝ) := by ring

/-- Helper: multiplicative inverse modulo `q` for `Nat.Coprime d q`. -/
private lemma exists_mul_mod_eq_one {d q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime d q) :
    ∃ d_inv : ℕ, (d * d_inv) % q = 1 % q ∧ Nat.Coprime d_inv q := by
  have : NeZero q := ⟨by omega⟩
  have hu : IsUnit (d : ZMod q) := (ZMod.isUnit_iff_coprime d q).mpr hcop
  let u_inv : (ZMod q)ˣ := hu.unit⁻¹
  refine ⟨(u_inv : ZMod q).val, ?_, ?_⟩
  · have hz : ((d * (u_inv : ZMod q).val : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_one]
      have hspec : (d : ZMod q) = (hu.unit : ZMod q) := hu.unit_spec.symm
      rw [hspec]
      simp only [u_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    exact (ZMod.natCast_eq_natCast_iff _ _ q).mp hz
  · have hu' : IsUnit (((u_inv : ZMod q).val : ℕ) : ZMod q) := by
      rw [ZMod.natCast_zmod_val]; exact Units.isUnit u_inv
    exact (ZMod.isUnit_iff_coprime _ q).mp hu'

/-- **Unconditional Lemma (`liouville_d_reduction`)**:
Exact `d = gcd(c, r₀)` reduction for Liouville's function `λ` on ANY residue class `c < r₀`
(coprime or non-coprime):
`‖deltaAP λ (indMod r₀ c) y q a‖ ≤ 2 * maxAPMod N (q * (r₀ / gcd c r₀)) (deltaAP λ 1)`. -/
theorem liouville_d_reduction {N y q r₀ a c : ℕ}
    (hy1 : 1 ≤ y) (hyN : y ≤ N) (hq : 1 ≤ q) (hr₀ : 1 ≤ r₀)
    (hcop : Nat.Coprime q r₀) (ha : Nat.Coprime a q) :
    ‖deltaAP (stdWeightVal .liouville) (indMod r₀ c) y q a‖ ≤
      2 * maxAPMod N (q * (r₀ / Nat.gcd c r₀)) (deltaAP (stdWeightVal .liouville) (fun _ => (1 : ℂ))) := by
  set d := Nat.gcd c r₀
  set r₀' := r₀ / d
  set c' := c / d
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_right c hr₀
  have hd_dvd_r₀ : d ∣ r₀ := Nat.gcd_dvd_right c r₀
  have hd_dvd_c : d ∣ c := Nat.gcd_dvd_left c r₀
  have hr₀_eq : d * r₀' = r₀ := Nat.mul_div_cancel' hd_dvd_r₀
  have hc_eq : d * c' = c := Nat.mul_div_cancel' hd_dvd_c
  have hr₀'_pos : 1 ≤ r₀' := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hr₀_eq; omega
  have hcop_qr₀' : Nat.Coprime q r₀' := hcop.coprime_dvd_right (by rw [← hr₀_eq]; exact dvd_mul_left r₀' d)
  have hcop_dq : Nat.Coprime d q := (hcop.coprime_dvd_right hd_dvd_r₀).symm
  have hcop_c'r₀' : Nat.Coprime c' r₀' := Nat.coprime_div_gcd_div_gcd hd_pos
  obtain ⟨d_inv, hd_inv_mod, hcop_dinv⟩ := exists_mul_mod_eq_one hq hcop_dq
  have ha_inv_cop : Nat.Coprime (a * d_inv) q := ha.mul_left hcop_dinv
  have hbij_ap :
      ∑ m ∈ (Finset.Icc 1 y).filter (fun m => m % q = a % q),
        (stdWeightVal .liouville m : ℂ) * indMod r₀ c m =
      (stdWeightVal .liouville d : ℂ) *
        ∑ k ∈ (Finset.Icc 1 (y / d)).filter (fun k => k % q = (a * d_inv) % q),
          (stdWeightVal .liouville k : ℂ) * indMod r₀' c' k := by
    have hLHS : ∑ m ∈ (Finset.Icc 1 y).filter (fun m => m % q = a % q),
        (stdWeightVal .liouville m : ℂ) * indMod r₀ c m =
        ∑ m ∈ ((Finset.Icc 1 y).filter (fun m => m % q = a % q)).filter (fun m => m % r₀ = c % r₀),
          (stdWeightVal .liouville m : ℂ) := by
      symm; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun _ _ => by unfold indMod; split_ifs <;> simp
    have hRHS : ∑ k ∈ (Finset.Icc 1 (y / d)).filter (fun k => k % q = (a * d_inv) % q),
        (stdWeightVal .liouville k : ℂ) * indMod r₀' c' k =
        ∑ k ∈ ((Finset.Icc 1 (y / d)).filter (fun k => k % q = (a * d_inv) % q)).filter (fun k => k % r₀' = c' % r₀'),
          (stdWeightVal .liouville k : ℂ) := by
      symm; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun _ _ => by unfold indMod; split_ifs <;> simp
    rw [hLHS, hRHS, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun k _ => d * k) ?_ ?_ ?_ ?_
    · intro k hk
      have hk' := Finset.mem_filter.mp hk
      have hk1 := Finset.mem_filter.mp hk'.1
      have hk_icc := Finset.mem_Icc.mp hk1.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · nlinarith
      · exact le_trans (Nat.mul_le_mul_left d hk_icc.2) (Nat.mul_div_le y d)
      · change d * k ≡ a [MOD q]
        have hk_mod : k ≡ a * d_inv [MOD q] := hk1.2
        have hd_inv : d * d_inv ≡ 1 [MOD q] := hd_inv_mod
        calc d * k ≡ d * (a * d_inv) [MOD q] := hk_mod.mul_left d
          _ = a * (d * d_inv) := by ring
          _ ≡ a * 1 [MOD q] := hd_inv.mul_left a
          _ = a := mul_one a
      · rw [← hr₀_eq, ← hc_eq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hk'.2]
    · intro k₁ _ k₂ _ heq; exact Nat.eq_of_mul_eq_mul_left hd_pos heq
    · intro m hm
      have hm' := Finset.mem_filter.mp hm
      have hm1 := Finset.mem_filter.mp hm'.1
      have hm_icc := Finset.mem_Icc.mp hm1.1
      have hdm : d ∣ m := by
        have h1 : m % d = c % d := by
          have := congrArg (· % d) hm'.2
          rwa [Nat.mod_mod_of_dvd _ hd_dvd_r₀, Nat.mod_mod_of_dvd _ hd_dvd_r₀] at this
        exact Nat.dvd_of_mod_eq_zero (h1.trans (Nat.dvd_iff_mod_eq_zero.mp hd_dvd_c))
      refine ⟨m / d, ?_, Nat.mul_div_cancel' hdm⟩
      have hmd : d * (m / d) = m := Nat.mul_div_cancel' hdm
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmd; omega
      · exact Nat.div_le_div_right hm_icc.2
      · change m / d ≡ a * d_inv [MOD q]
        have hm_mod : m ≡ a [MOD q] := hm1.2
        have hd_inv : d * d_inv ≡ 1 [MOD q] := hd_inv_mod
        calc m / d = 1 * (m / d) := (one_mul _).symm
          _ ≡ (d * d_inv) * (m / d) [MOD q] := hd_inv.symm.mul_right (m / d)
          _ = d_inv * (d * (m / d)) := by ring
          _ = d_inv * m := by rw [hmd]
          _ ≡ d_inv * a [MOD q] := hm_mod.mul_left d_inv
          _ = a * d_inv := mul_comm _ _
      · have hmod := hm'.2
        rw [← hmd, ← hr₀_eq, ← hc_eq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmod
        exact Nat.eq_of_mul_eq_mul_left hd_pos hmod
    · intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1).1
      simp only [stdWeightVal]
      rw [ArithmeticFunction.cardFactors_mul (by omega) (by omega), pow_add]
      push_cast; rfl
  have hbij_cop :
      ∑ m ∈ (Finset.Icc 1 y).filter (fun m => Nat.Coprime m q),
        (stdWeightVal .liouville m : ℂ) * indMod r₀ c m =
      (stdWeightVal .liouville d : ℂ) *
        ∑ k ∈ (Finset.Icc 1 (y / d)).filter (fun k => Nat.Coprime k q),
          (stdWeightVal .liouville k : ℂ) * indMod r₀' c' k := by
    have hLHS : ∑ m ∈ (Finset.Icc 1 y).filter (fun m => Nat.Coprime m q),
        (stdWeightVal .liouville m : ℂ) * indMod r₀ c m =
        ∑ m ∈ ((Finset.Icc 1 y).filter (fun m => Nat.Coprime m q)).filter (fun m => m % r₀ = c % r₀),
          (stdWeightVal .liouville m : ℂ) := by
      symm; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun _ _ => by unfold indMod; split_ifs <;> simp
    have hRHS : ∑ k ∈ (Finset.Icc 1 (y / d)).filter (fun k => Nat.Coprime k q),
        (stdWeightVal .liouville k : ℂ) * indMod r₀' c' k =
        ∑ k ∈ ((Finset.Icc 1 (y / d)).filter (fun k => Nat.Coprime k q)).filter (fun k => k % r₀' = c' % r₀'),
          (stdWeightVal .liouville k : ℂ) := by
      symm; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun _ _ => by unfold indMod; split_ifs <;> simp
    rw [hLHS, hRHS, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun k _ => d * k) ?_ ?_ ?_ ?_
    · intro k hk
      have hk' := Finset.mem_filter.mp hk
      have hk1 := Finset.mem_filter.mp hk'.1
      have hk_icc := Finset.mem_Icc.mp hk1.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · nlinarith
      · exact le_trans (Nat.mul_le_mul_left d hk_icc.2) (Nat.mul_div_le y d)
      · exact hcop_dq.mul_left hk1.2
      · rw [← hr₀_eq, ← hc_eq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hk'.2]
    · intro k₁ _ k₂ _ heq; exact Nat.eq_of_mul_eq_mul_left hd_pos heq
    · intro m hm
      have hm' := Finset.mem_filter.mp hm
      have hm1 := Finset.mem_filter.mp hm'.1
      have hm_icc := Finset.mem_Icc.mp hm1.1
      have hdm : d ∣ m := by
        have h1 : m % d = c % d := by
          have := congrArg (· % d) hm'.2
          rwa [Nat.mod_mod_of_dvd _ hd_dvd_r₀, Nat.mod_mod_of_dvd _ hd_dvd_r₀] at this
        exact Nat.dvd_of_mod_eq_zero (h1.trans (Nat.dvd_iff_mod_eq_zero.mp hd_dvd_c))
      refine ⟨m / d, ?_, Nat.mul_div_cancel' hdm⟩
      have hmd : d * (m / d) = m := Nat.mul_div_cancel' hdm
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmd; omega
      · exact Nat.div_le_div_right hm_icc.2
      · have hdiv_dvd : m / d ∣ m := ⟨d, by linarith⟩
        exact hm1.2.coprime_dvd_left hdiv_dvd
      · have hmod := hm'.2
        rw [← hmd, ← hr₀_eq, ← hc_eq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmod
        exact Nat.eq_of_mul_eq_mul_left hd_pos hmod
    · intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1).1
      simp only [stdWeightVal]
      rw [ArithmeticFunction.cardFactors_mul (by omega) (by omega), pow_add]
      push_cast; rfl
  have hdelta : deltaAP (stdWeightVal .liouville) (indMod r₀ c) y q a =
      (stdWeightVal .liouville d : ℂ) *
        deltaAP (stdWeightVal .liouville) (indMod r₀' c') (y / d) q (a * d_inv) := by
    unfold deltaAP; rw [hbij_ap, hbij_cop]; ring
  rw [hdelta, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hliou_abs : |stdWeightVal .liouville d| = 1 := by simp [stdWeightVal]
  rw [hliou_abs, one_mul]
  by_cases hyd : y / d = 0
  · rw [hyd]; simp [deltaAP]; unfold maxAPMod; exact fold_max_ge_init _ _ _
  · exact crt_deltaAP_coprime_bound (stdWeightVal .liouville) (Nat.pos_of_ne_zero hyd)
      (le_trans (Nat.div_le_self y d) hyN) hq hr₀'_pos hcop_qr₀' ha_inv_cop hcop_c'r₀'

/-- **Unconditional Lemma (`mobius_d_reduction`)**:
Exact `d = gcd(c, r₀)` reduction for Möbius `μ` on ANY residue class `c < r₀`
(coprime or non-coprime): setting `r₀' = r₀ / d` and `d₁ = ∏_{p ∣ d, p ∤ r₀'} p`,
`‖deltaAP μ (indMod r₀ c) y q a‖ ≤ 2 * r₀ * maxAPMod N (q * (r₀' * d₁)) (deltaAP μ 1)`
where `r₀' * d₁ ∣ r₀`! -/
theorem mobius_d_reduction {N y q r₀ a c : ℕ}
    (hy1 : 1 ≤ y) (hyN : y ≤ N) (hq : 1 ≤ q) (hr₀ : 1 ≤ r₀)
    (hcop : Nat.Coprime q r₀) (ha : Nat.Coprime a q) :
    let d := Nat.gcd c r₀
    let r₀' := r₀ / d
    let d₁ := ∏ p ∈ d.primeFactors.filter (fun p => ¬ p ∣ r₀'), p
    1 ≤ r₀' * d₁ ∧ r₀' * d₁ ∣ r₀ ∧
    ‖deltaAP (stdWeightVal .mobius) (indMod r₀ c) y q a‖ ≤
      2 * (r₀ : ℝ) * maxAPMod N (q * (r₀' * d₁)) (deltaAP (stdWeightVal .mobius) (fun _ => (1 : ℂ))) := by
  intro d r₀' d₁
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_right c hr₀
  have hd_dvd_r₀ : d ∣ r₀ := Nat.gcd_dvd_right c r₀
  have hd_dvd_c : d ∣ c := Nat.gcd_dvd_left c r₀
  have hr₀_eq : d * r₀' = r₀ := Nat.mul_div_cancel' hd_dvd_r₀
  have hc_eq : d * (c / d) = c := Nat.mul_div_cancel' hd_dvd_c
  have hr₀'_pos : 1 ≤ r₀' := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hr₀_eq; omega
  have hd₁_pos : 1 ≤ d₁ := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero)
  have hd₁_dvd_d : d₁ ∣ d := by
    have hsub : d.primeFactors.filter (fun p => ¬ p ∣ r₀') ⊆ d.primeFactors := Finset.filter_subset _ _
    have h1 : d₁ ∣ ∏ p ∈ d.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hsub
    exact dvd_trans h1 (Nat.prod_primeFactors_dvd d)
  have hr₀'d₁_dvd : r₀' * d₁ ∣ r₀ := by
    rw [← hr₀_eq, mul_comm d r₀']; exact mul_dvd_mul_left r₀' hd₁_dvd_d
  have hr₀'d₁_pos : 1 ≤ r₀' * d₁ := Nat.mul_pos hr₀'_pos hd₁_pos
  refine ⟨hr₀'d₁_pos, hr₀'d₁_dvd, ?_⟩
  by_cases hsq : Squarefree d
  · set c' := c / d
    have hcop_qr₀'d₁ : Nat.Coprime q (r₀' * d₁) := hcop.coprime_dvd_right hr₀'d₁_dvd
    have hcop_dq : Nat.Coprime d q := (hcop.coprime_dvd_right hd_dvd_r₀).symm
    have hcop_c'r₀' : Nat.Coprime c' r₀' := Nat.coprime_div_gcd_div_gcd hd_pos
    have hcop_r₀'d₁ : Nat.Coprime r₀' d₁ := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hp' := Finset.mem_filter.mp hp
      exact ((Nat.prime_of_mem_primeFactors hp'.1).coprime_iff_not_dvd.mpr hp'.2).symm
    obtain ⟨d_inv, hd_inv_mod, hcop_dinv⟩ := exists_mul_mod_eq_one hq hcop_dq
    have ha_inv_cop : Nat.Coprime (a * d_inv) q := ha.mul_left hcop_dinv
    have hcop_k_iff : ∀ k : ℕ, k % r₀' = c' % r₀' → (Nat.Coprime k d ↔ Nat.Coprime k d₁) := by
      intro k hk
      constructor
      · intro hkd; exact hkd.coprime_dvd_right hd₁_dvd_d
      · intro hkd₁
        by_contra hnot
        set g := Nat.gcd k d
        have hp : g.minFac.Prime := Nat.minFac_prime hnot
        set p := g.minFac
        have hpk : p ∣ k := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left k d)
        have hpd : p ∣ d := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right k d)
        by_cases hpr₀' : p ∣ r₀'
        · have hpc' : p ∣ c' := by
            have h1 : k % p = c' % p := by
              have := congrArg (· % p) hk
              rwa [Nat.mod_mod_of_dvd _ hpr₀', Nat.mod_mod_of_dvd _ hpr₀'] at this
            exact Nat.dvd_of_mod_eq_zero (h1.symm.trans (Nat.dvd_iff_mod_eq_zero.mp hpk))
          have hpgcd : p ∣ Nat.gcd c' r₀' := Nat.dvd_gcd hpc' hpr₀'
          rw [hcop_c'r₀'.gcd_eq_one] at hpgcd
          exact hp.not_dvd_one hpgcd
        · have hp_mem : p ∈ d.primeFactors.filter (fun p => ¬ p ∣ r₀') :=
            Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩, hpr₀'⟩
          have hpd₁ : p ∣ d₁ := Finset.dvd_prod_of_mem _ hp_mem
          have hpgcd : p ∣ Nat.gcd k d₁ := Nat.dvd_gcd hpk hpd₁
          rw [hkd₁.gcd_eq_one] at hpgcd
          exact hp.not_dvd_one hpgcd
    have hmob_mul : ∀ k : ℕ, (stdWeightVal .mobius (d * k) : ℂ) =
        if Nat.Coprime k d then (stdWeightVal .mobius d : ℂ) * (stdWeightVal .mobius k : ℂ) else 0 := by
      intro k
      split_ifs with hkd
      · simp only [stdWeightVal]
        have hmul := ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
          ArithmeticFunction.isMultiplicative_moebius hkd.symm
        rw [hmul]; push_cast; rfl
      · simp only [stdWeightVal]
        have hnsq : ¬ Squarefree (d * k) := by
          set g := Nat.gcd k d
          have hp : g.minFac.Prime := Nat.minFac_prime hkd
          set p := g.minFac
          have hpk : p ∣ k := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left k d)
          have hpd : p ∣ d := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right k d)
          intro hsf
          have hunit := hsf p (mul_dvd_mul hpd hpk)
          exact hp.not_isUnit hunit
        have h0 : ArithmeticFunction.moebius (d * k) = 0 := by
          simp [ArithmeticFunction.moebius, hnsq]
        rw [h0]; simp
    set Ud₁ := (Finset.range d₁).filter (fun u => Nat.Coprime u d₁)
    let crtClass : ℕ → ℕ := fun u => (Nat.chineseRemainder hcop_r₀'d₁ c' u).val % (r₀' * d₁)
    have hcrt_props : ∀ u ∈ Ud₁,
        Nat.Coprime (crtClass u) (r₀' * d₁) ∧
        (crtClass u) % r₀' = c' % r₀' ∧ (crtClass u) % d₁ = u % d₁ := by
      intro u hu
      have hu_cop : Nat.Coprime u d₁ := (Finset.mem_filter.mp hu).2
      let sol := Nat.chineseRemainder hcop_r₀'d₁ c' u
      have hmq : crtClass u % r₀' = c' % r₀' := by
        dsimp only [crtClass]; rw [Nat.mod_mul_right_mod]; exact sol.property.1
      have hmd₁ : crtClass u % d₁ = u % d₁ := by
        dsimp only [crtClass]; rw [Nat.mod_mul_left_mod]; exact sol.property.2
      refine ⟨?_, hmq, hmd₁⟩
      have h1 : Nat.Coprime (crtClass u) r₀' := by
        rw [← coprime_mod_left_iff, hmq, coprime_mod_left_iff]; exact hcop_c'r₀'
      have h2 : Nat.Coprime (crtClass u) d₁ := by
        rw [← coprime_mod_left_iff, hmd₁, coprime_mod_left_iff]; exact hu_cop
      exact h1.mul_right h2
    have hind_expand : ∀ k : ℕ,
        (if k % r₀' = c' % r₀' ∧ Nat.Coprime k d₁ then (1 : ℂ) else 0) =
        ∑ u ∈ Ud₁, indMod (r₀' * d₁) (crtClass u) k := by
      intro k
      by_cases hcond : k % r₀' = c' % r₀' ∧ Nat.Coprime k d₁
      · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
        have hu_mem : k % d₁ ∈ Ud₁ := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.mod_lt k hd₁_pos), (coprime_mod_left_iff k d₁).mpr hcond.2⟩
        symm
        rw [Finset.sum_eq_single (k % d₁)]
        · have hp := hcrt_props (k % d₁) hu_mem
          have heq : k % (r₀' * d₁) = crtClass (k % d₁) % (r₀' * d₁) := by
            have h1 : k ≡ crtClass (k % d₁) [MOD r₀'] := hcond.1.trans hp.2.1.symm
            have h2 : k ≡ crtClass (k % d₁) [MOD d₁] := by
              change k % d₁ = crtClass (k % d₁) % d₁
              rw [hp.2.2, Nat.mod_mod]
            exact (Nat.modEq_and_modEq_iff_modEq_mul hcop_r₀'d₁).mp ⟨h1, h2⟩
          simp [indMod, heq]
        · intro u hu hne
          have hp := hcrt_props u hu
          have hu_lt : u < d₁ := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
          have hne_mod : k % (r₀' * d₁) ≠ crtClass u % (r₀' * d₁) := by
            intro heq
            have h2 := ((Nat.modEq_and_modEq_iff_modEq_mul hcop_r₀'d₁).mpr heq).2
            change k % d₁ = crtClass u % d₁ at h2
            rw [hp.2.2, Nat.mod_eq_of_lt hu_lt] at h2
            exact hne h2.symm
          simp [indMod, hne_mod]
        · intro hnot; exact absurd hu_mem hnot
      · simp only [hcond, ite_false]
        symm
        refine Finset.sum_eq_zero fun u hu => ?_
        have hp := hcrt_props u hu
        have hu_cop : Nat.Coprime u d₁ := (Finset.mem_filter.mp hu).2
        have hne_mod : k % (r₀' * d₁) ≠ crtClass u % (r₀' * d₁) := by
          intro heq
          have hboth := (Nat.modEq_and_modEq_iff_modEq_mul hcop_r₀'d₁).mpr heq
          have h1 : k % r₀' = c' % r₀' := hboth.1.trans hp.2.1
          have h2 : Nat.Coprime k d₁ := by
            rw [← coprime_mod_left_iff, hboth.2.trans hp.2.2, coprime_mod_left_iff]; exact hu_cop
          exact hcond ⟨h1, h2⟩
        simp [indMod, hne_mod]
    have hbij_ap :
        ∑ m ∈ (Finset.Icc 1 y).filter (fun m => m % q = a % q),
          (stdWeightVal .mobius m : ℂ) * indMod r₀ c m =
        (stdWeightVal .mobius d : ℂ) *
          ∑ k ∈ (Finset.Icc 1 (y / d)).filter (fun k => k % q = (a * d_inv) % q),
            (stdWeightVal .mobius k : ℂ) * ∑ u ∈ Ud₁, (1 : ℂ) * indMod (r₀' * d₁) (crtClass u) k := by
      have hLHS : ∑ m ∈ (Finset.Icc 1 y).filter (fun m => m % q = a % q),
          (stdWeightVal .mobius m : ℂ) * indMod r₀ c m =
          ∑ m ∈ ((Finset.Icc 1 y).filter (fun m => m % q = a % q)).filter (fun m => m % r₀ = c % r₀),
            (stdWeightVal .mobius m : ℂ) := by
        symm; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun _ _ => by unfold indMod; split_ifs <;> simp
      have hRHS_filt : ∑ k ∈ (Finset.Icc 1 (y / d)).filter (fun k => k % q = (a * d_inv) % q),
          (stdWeightVal .mobius k : ℂ) * ∑ u ∈ Ud₁, (1 : ℂ) * indMod (r₀' * d₁) (crtClass u) k =
          ∑ k ∈ ((Finset.Icc 1 (y / d)).filter (fun k => k % q = (a * d_inv) % q)).filter (fun k => k % r₀' = c' % r₀'),
            (if Nat.Coprime k d then (stdWeightVal .mobius k : ℂ) else 0) := by
        symm; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp_rw [one_mul, ← hind_expand k]
        by_cases hkr : k % r₀' = c' % r₀'
        · simp only [hkr, true_and, ite_true, hcop_k_iff k hkr]
          by_cases hkd₁ : Nat.Coprime k d₁ <;> simp [hkd₁]
        · simp [hkr]
      rw [hLHS, hRHS_filt, Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun k _ => d * k) ?_ ?_ ?_ ?_
      · intro k hk
        have hk' := Finset.mem_filter.mp hk
        have hk1 := Finset.mem_filter.mp hk'.1
        have hk_icc := Finset.mem_Icc.mp hk1.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · nlinarith
        · exact le_trans (Nat.mul_le_mul_left d hk_icc.2) (Nat.mul_div_le y d)
        · change d * k ≡ a [MOD q]
          have hk_mod : k ≡ a * d_inv [MOD q] := hk1.2
          have hd_inv : d * d_inv ≡ 1 [MOD q] := hd_inv_mod
          calc d * k ≡ d * (a * d_inv) [MOD q] := hk_mod.mul_left d
            _ = a * (d * d_inv) := by ring
            _ ≡ a * 1 [MOD q] := hd_inv.mul_left a
            _ = a := mul_one a
        · rw [← hr₀_eq, ← hc_eq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hk'.2]
      · intro k₁ _ k₂ _ heq; exact Nat.eq_of_mul_eq_mul_left hd_pos heq
      · intro m hm
        have hm' := Finset.mem_filter.mp hm
        have hm1 := Finset.mem_filter.mp hm'.1
        have hm_icc := Finset.mem_Icc.mp hm1.1
        have hdm : d ∣ m := by
          have h1 : m % d = c % d := by
            have := congrArg (· % d) hm'.2
            rwa [Nat.mod_mod_of_dvd _ hd_dvd_r₀, Nat.mod_mod_of_dvd _ hd_dvd_r₀] at this
          exact Nat.dvd_of_mod_eq_zero (h1.trans (Nat.dvd_iff_mod_eq_zero.mp hd_dvd_c))
        refine ⟨m / d, ?_, Nat.mul_div_cancel' hdm⟩
        have hmd : d * (m / d) = m := Nat.mul_div_cancel' hdm
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · exact Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmd; omega
        · exact Nat.div_le_div_right hm_icc.2
        · change m / d ≡ a * d_inv [MOD q]
          have hm_mod : m ≡ a [MOD q] := hm1.2
          have hd_inv : d * d_inv ≡ 1 [MOD q] := hd_inv_mod
          calc m / d = 1 * (m / d) := (one_mul _).symm
            _ ≡ (d * d_inv) * (m / d) [MOD q] := hd_inv.symm.mul_right (m / d)
            _ = d_inv * (d * (m / d)) := by ring
            _ = d_inv * m := by rw [hmd]
            _ ≡ d_inv * a [MOD q] := hm_mod.mul_left d_inv
            _ = a * d_inv := mul_comm _ _
        · have hmod := hm'.2
          rw [← hmd, ← hr₀_eq, ← hc_eq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmod
          exact Nat.eq_of_mul_eq_mul_left hd_pos hmod
      · intro k _
        rw [hmob_mul k]; split_ifs <;> simp
    have hbij_cop :
        ∑ m ∈ (Finset.Icc 1 y).filter (fun m => Nat.Coprime m q),
          (stdWeightVal .mobius m : ℂ) * indMod r₀ c m =
        (stdWeightVal .mobius d : ℂ) *
          ∑ k ∈ (Finset.Icc 1 (y / d)).filter (fun k => Nat.Coprime k q),
            (stdWeightVal .mobius k : ℂ) * ∑ u ∈ Ud₁, (1 : ℂ) * indMod (r₀' * d₁) (crtClass u) k := by
      have hLHS : ∑ m ∈ (Finset.Icc 1 y).filter (fun m => Nat.Coprime m q),
          (stdWeightVal .mobius m : ℂ) * indMod r₀ c m =
          ∑ m ∈ ((Finset.Icc 1 y).filter (fun m => Nat.Coprime m q)).filter (fun m => m % r₀ = c % r₀),
            (stdWeightVal .mobius m : ℂ) := by
        symm; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun _ _ => by unfold indMod; split_ifs <;> simp
      have hRHS_filt : ∑ k ∈ (Finset.Icc 1 (y / d)).filter (fun k => Nat.Coprime k q),
          (stdWeightVal .mobius k : ℂ) * ∑ u ∈ Ud₁, (1 : ℂ) * indMod (r₀' * d₁) (crtClass u) k =
          ∑ k ∈ ((Finset.Icc 1 (y / d)).filter (fun k => Nat.Coprime k q)).filter (fun k => k % r₀' = c' % r₀'),
            (if Nat.Coprime k d then (stdWeightVal .mobius k : ℂ) else 0) := by
        symm; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp_rw [one_mul, ← hind_expand k]
        by_cases hkr : k % r₀' = c' % r₀'
        · simp only [hkr, true_and, ite_true, hcop_k_iff k hkr]
          by_cases hkd₁ : Nat.Coprime k d₁ <;> simp [hkd₁]
        · simp [hkr]
      rw [hLHS, hRHS_filt, Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun k _ => d * k) ?_ ?_ ?_ ?_
      · intro k hk
        have hk' := Finset.mem_filter.mp hk
        have hk1 := Finset.mem_filter.mp hk'.1
        have hk_icc := Finset.mem_Icc.mp hk1.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · nlinarith
        · exact le_trans (Nat.mul_le_mul_left d hk_icc.2) (Nat.mul_div_le y d)
        · exact hcop_dq.mul_left hk1.2
        · rw [← hr₀_eq, ← hc_eq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hk'.2]
      · intro k₁ _ k₂ _ heq; exact Nat.eq_of_mul_eq_mul_left hd_pos heq
      · intro m hm
        have hm' := Finset.mem_filter.mp hm
        have hm1 := Finset.mem_filter.mp hm'.1
        have hm_icc := Finset.mem_Icc.mp hm1.1
        have hdm : d ∣ m := by
          have h1 : m % d = c % d := by
            have := congrArg (· % d) hm'.2
            rwa [Nat.mod_mod_of_dvd _ hd_dvd_r₀, Nat.mod_mod_of_dvd _ hd_dvd_r₀] at this
          exact Nat.dvd_of_mod_eq_zero (h1.trans (Nat.dvd_iff_mod_eq_zero.mp hd_dvd_c))
        refine ⟨m / d, ?_, Nat.mul_div_cancel' hdm⟩
        have hmd : d * (m / d) = m := Nat.mul_div_cancel' hdm
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · exact Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmd; omega
        · exact Nat.div_le_div_right hm_icc.2
        · have hdiv_dvd : m / d ∣ m := ⟨d, by linarith⟩
          exact hm1.2.coprime_dvd_left hdiv_dvd
        · have hmod := hm'.2
          rw [← hmd, ← hr₀_eq, ← hc_eq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmod
          exact Nat.eq_of_mul_eq_mul_left hd_pos hmod
      · intro k _
        rw [hmob_mul k]; split_ifs <;> simp
    have hdelta : deltaAP (stdWeightVal .mobius) (indMod r₀ c) y q a =
        (stdWeightVal .mobius d : ℂ) *
          ∑ u ∈ Ud₁, deltaAP (stdWeightVal .mobius) (indMod (r₀' * d₁) (crtClass u)) (y / d) q (a * d_inv) := by
      have hlin := deltaAP_linear_sum (stdWeightVal .mobius) Ud₁ (fun _ => (1 : ℂ))
        (fun u => indMod (r₀' * d₁) (crtClass u)) (y / d) q (a * d_inv)
      simp_rw [one_mul] at hlin
      rw [← hlin]
      unfold deltaAP
      rw [hbij_ap, hbij_cop]
      simp_rw [one_mul]
      ring
    rw [hdelta, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hmob_abs : |stdWeightVal .mobius d| = 1 := by
      simp [stdWeightVal, ArithmeticFunction.moebius_apply_of_squarefree hsq, abs_pow]
    rw [hmob_abs, one_mul]
    have hUd₁_le : (Ud₁.card : ℝ) ≤ (r₀ : ℝ) := by
      have h1 : Ud₁.card ≤ d₁ := by
        calc Ud₁.card ≤ (Finset.range d₁).card := Finset.card_filter_le _ _
          _ = d₁ := Finset.card_range d₁
      have h2 : d₁ ≤ r₀ := Nat.le_of_dvd hr₀ (dvd_trans hd₁_dvd_d hd_dvd_r₀)
      exact_mod_cast le_trans h1 h2
    have hM_nn : 0 ≤ maxAPMod N (q * (r₀' * d₁)) (deltaAP (stdWeightVal .mobius) (fun _ => (1 : ℂ))) :=
      fold_max_ge_init _ _ _
    calc ‖∑ u ∈ Ud₁, deltaAP (stdWeightVal .mobius) (indMod (r₀' * d₁) (crtClass u)) (y / d) q (a * d_inv)‖
        ≤ ∑ u ∈ Ud₁, ‖deltaAP (stdWeightVal .mobius) (indMod (r₀' * d₁) (crtClass u)) (y / d) q (a * d_inv)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _u ∈ Ud₁, (2 * maxAPMod N (q * (r₀' * d₁)) (deltaAP (stdWeightVal .mobius) (fun _ => (1 : ℂ)))) := by
          refine Finset.sum_le_sum fun u hu => ?_
          by_cases hyd : y / d = 0
          · rw [hyd]; simp [deltaAP]; linarith
          · exact crt_deltaAP_coprime_bound (stdWeightVal .mobius) (Nat.pos_of_ne_zero hyd)
              (le_trans (Nat.div_le_self y d) hyN) hq hr₀'d₁_pos hcop_qr₀'d₁ ha_inv_cop (hcrt_props u hu).1
      _ = (Ud₁.card : ℝ) * (2 * maxAPMod N (q * (r₀' * d₁)) (deltaAP (stdWeightVal .mobius) (fun _ => (1 : ℂ)))) := by
          simp
      _ ≤ (r₀ : ℝ) * (2 * maxAPMod N (q * (r₀' * d₁)) (deltaAP (stdWeightVal .mobius) (fun _ => (1 : ℂ)))) :=
          mul_le_mul_of_nonneg_right hUd₁_le (by linarith)
      _ = 2 * (r₀ : ℝ) * maxAPMod N (q * (r₀' * d₁)) (deltaAP (stdWeightVal .mobius) (fun _ => (1 : ℂ))) := by ring
  · -- `¬ Squarefree d`: every `m ≡ c (mod r₀)` is divisible by `d`, hence not squarefree, so `μ(m) = 0`.
    have hzero : ∀ S : Finset ℕ,
        ∑ m ∈ S, (stdWeightVal .mobius m : ℂ) * indMod r₀ c m = 0 := by
      intro S
      refine Finset.sum_eq_zero fun m _ => ?_
      unfold indMod
      split_ifs with hmod
      · have hdm : d ∣ m := by
          have h1 : m % d = c % d := by
            have := congrArg (· % d) hmod
            rwa [Nat.mod_mod_of_dvd _ hd_dvd_r₀, Nat.mod_mod_of_dvd _ hd_dvd_r₀] at this
          exact Nat.dvd_of_mod_eq_zero (h1.trans (Nat.dvd_iff_mod_eq_zero.mp hd_dvd_c))
        have hnsq_m : ¬ Squarefree m := fun hm => hsq (hm.squarefree_of_dvd hdm)
        have h0 : ArithmeticFunction.moebius m = 0 := by simp [ArithmeticFunction.moebius, hnsq_m]
        simp [stdWeightVal, h0]
      · simp
    unfold deltaAP
    rw [hzero, hzero]
    simp only [mul_zero, sub_self, norm_zero]
    exact mul_nonneg (by positivity) (fold_max_ge_init _ _ _)

/-- **Unconditional Helper (`sum_maxAPMod_mul_le`)**:
For any `1 ≤ s`, if `∀ q ∈ Qset, 1 ≤ q ∧ q * s ≤ Q'`, then by injectivity of `q ↦ q * s`:
`∑ q ∈ Qset, maxAPMod N (q * s) term ≤ ∑ q' ∈ Icc 1 Q', maxAPMod N q' term`. -/
lemma sum_maxAPMod_mul_le {N Q' s : ℕ} (hs : 1 ≤ s) (Qset : Finset ℕ)
    (term : ℕ → ℕ → ℕ → ℂ) (hbound : ∀ q ∈ Qset, 1 ≤ q ∧ q * s ≤ Q') :
    ∑ q ∈ Qset, maxAPMod N (q * s) term ≤ ∑ q' ∈ Finset.Icc 1 Q', maxAPMod N q' term := by
  have hinj : Set.InjOn (fun q => q * s) Qset := fun q₁ _ q₂ _ heq =>
    Nat.eq_of_mul_eq_mul_right hs heq
  have hsub : Qset.image (fun q => q * s) ⊆ Finset.Icc 1 Q' := by
    intro q' hq'
    rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
    have hb := hbound q hq
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hb.1 hs, hb.2⟩
  have himg : ∑ q' ∈ Qset.image (fun q => q * s), maxAPMod N q' term =
      ∑ q ∈ Qset, maxAPMod N (q * s) term :=
    Finset.sum_image (f := fun q' => maxAPMod N q' term) hinj
  rw [← himg]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => fold_max_ge_init _ _ _

/-- **Unconditional Master Regime-1 Theorem (`regime1_smooth_per_freq_bound`)**:
Eliminates Regime 1's `hsm_bound` assumption for ALL THREE arithmetic weights `f ∈ {Λ, μ, λ}`!
For any `W₀ ≥ 1`, any `W₀`-smooth denominator `r₀ ≥ 1`, any `a₀ : ℤ`, any `β : ℝ`, and any
`Qset ⊆ {q ∈ Icc 1 Q : Nat.Coprime q (rad W₀)}` with `Q * r₀ ≤ Q'`:
`∑ q ∈ Qset, maxAPMod N q (deltaAP (stdWeightVal f) (fun m => e ((a₀ / r₀ + β) * m)))`
is bounded directly by `2 * r₀^2 * (1 + 2π |β| N) * ∑_{q' ≤ Q'} maxAPMod N q' (deltaAP f 1)`
plus the negligible `O(r₀ (1 + 2π |β| N) (log N)^2 Q)` prime-power remainder (for `f = .vonMangoldt`). -/
theorem regime1_smooth_per_freq_bound (f : ArithWeight) {N W₀ r₀ Q Q' : ℕ}
    (hN : 2 ≤ N) (hW₀ : 1 ≤ W₀) (hr₀ : 1 ≤ r₀) (hQr₀ : Q * r₀ ≤ Q')
    (Qset : Finset ℕ) (hQsub : Qset ⊆ (Finset.Icc 1 Q).filter (fun q => Nat.Coprime q (rad W₀)))
    (hsm : isWSmooth W₀ r₀) (a₀ : ℤ) (β : ℝ) :
    ∑ q ∈ Qset, maxAPMod N q (deltaAP (stdWeightVal f) (fun m => e (((a₀ : ℝ) / (r₀ : ℝ) + β) * (m : ℝ)))) ≤
      2 * (r₀ : ℝ) ^ 2 * (1 + 2 * Real.pi * |β| * (N : ℝ)) *
        (∑ q' ∈ Finset.Icc 1 Q', maxAPMod N q' (deltaAP (stdWeightVal f) (fun _ => (1 : ℂ)))) +
      2 * (r₀ : ℝ) * (1 + 2 * Real.pi * |β| * (N : ℝ)) *
        ((Nat.log 2 N : ℕ) : ℝ) * Real.log (N : ℝ) * (Q : ℝ) := by
  have hfac_nn : 0 ≤ 1 + 2 * Real.pi * |β| * (N : ℝ) := by positivity
  have hBV_nn : 0 ≤ ∑ q' ∈ Finset.Icc 1 Q', maxAPMod N q' (deltaAP (stdWeightVal f) (fun _ => (1 : ℂ))) :=
    Finset.sum_nonneg fun _ _ => fold_max_ge_init _ _ _
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hdecomp : (fun m : ℕ => e (((a₀ : ℝ) / (r₀ : ℝ) + β) * (m : ℝ))) =
      (fun m : ℕ => ∑ c ∈ Finset.range r₀,
        e ((a₀ : ℝ) * (c : ℝ) / (r₀ : ℝ)) * (indMod r₀ c m * e (β * (m : ℝ)))) :=
    funext fun m => smooth_phase_decomp hr₀ a₀ β m
  rw [hdecomp]
  -- Step 1: Triangle inequality over `c ∈ range r₀` and swap sums.
  have hstep1 : ∑ q ∈ Qset, maxAPMod N q (deltaAP (stdWeightVal f) (fun m =>
      ∑ c ∈ Finset.range r₀, e ((a₀ : ℝ) * (c : ℝ) / (r₀ : ℝ)) * (indMod r₀ c m * e (β * (m : ℝ))))) ≤
      ∑ c ∈ Finset.range r₀, ∑ q ∈ Qset,
        maxAPMod N q (deltaAP (stdWeightVal f) (fun m => indMod r₀ c m * e (β * (m : ℝ)))) := by
    calc _ ≤ ∑ q ∈ Qset, ∑ c ∈ Finset.range r₀,
              ‖e ((a₀ : ℝ) * (c : ℝ) / (r₀ : ℝ))‖ *
                maxAPMod N q (deltaAP (stdWeightVal f) (fun m => indMod r₀ c m * e (β * (m : ℝ)))) :=
            Finset.sum_le_sum fun q _ => maxAPMod_sum_le N q (stdWeightVal f) (Finset.range r₀) _ _
      _ = ∑ q ∈ Qset, ∑ c ∈ Finset.range r₀,
              maxAPMod N q (deltaAP (stdWeightVal f) (fun m => indMod r₀ c m * e (β * (m : ℝ)))) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [norm_e, one_mul]
      _ = _ := Finset.sum_comm
  -- Step 2: Abel partial summation for each `(c, q)`.
  have habel_max : ∀ (c q : ℕ),
      maxAPMod N q (deltaAP (stdWeightVal f) (fun m => indMod r₀ c m * e (β * (m : ℝ)))) ≤
      (1 + 2 * Real.pi * |β| * (N : ℝ)) * maxAPMod N q (deltaAP (stdWeightVal f) (indMod r₀ c)) := by
    intro c q
    have hfun : (fun m : ℕ => indMod r₀ c m * e (β * (m : ℝ))) =
        (fun m : ℕ => indMod r₀ c m * e ((m : ℝ) * β)) := funext fun m => by rw [mul_comm β (m : ℝ)]
    rw [hfun]
    have hM_nn : 0 ≤ maxAPMod N q (deltaAP (stdWeightVal f) (indMod r₀ c)) := fold_max_ge_init _ _ _
    change (Finset.Icc 1 N).fold max (0 : ℝ) (fun y =>
      ((Finset.range q).filter (fun a => Nat.Coprime a q)).fold max (0 : ℝ) fun a =>
        ‖deltaAP (stdWeightVal f) (fun m => indMod r₀ c m * e ((m : ℝ) * β)) y q a‖) ≤ _
    refine fold_max_le_of _ _ _ _ (mul_nonneg hfac_nn hM_nn) fun y hy => ?_
    refine fold_max_le_of _ _ _ _ (mul_nonneg hfac_nn hM_nn) fun a ha => ?_
    have hy' := Finset.mem_Icc.mp hy
    have hstep := norm_deltaAP_mul_e_le (stdWeightVal f) (indMod r₀ c) β y q a
    have hfold_le : (Finset.Icc 1 y).fold max (0 : ℝ)
        (fun m => ‖deltaAP (stdWeightVal f) (indMod r₀ c) m q a‖) ≤
        maxAPMod N q (deltaAP (stdWeightVal f) (indMod r₀ c)) := by
      refine fold_max_le_of _ _ _ _ hM_nn fun m hm => ?_
      have hm' := Finset.mem_Icc.mp hm
      unfold maxAPMod
      exact le_trans
        (fold_max_ge_of_mem ((Finset.range q).filter (fun a' => Nat.Coprime a' q)) (0 : ℝ)
          (fun a' => ‖deltaAP (stdWeightVal f) (indMod r₀ c) m q a'‖) ha)
        (fold_max_ge_of_mem (Finset.Icc 1 N) (0 : ℝ)
          (fun y' => ((Finset.range q).filter (fun a' => Nat.Coprime a' q)).fold max (0 : ℝ) fun a' =>
            ‖deltaAP (stdWeightVal f) (indMod r₀ c) y' q a'‖)
          (Finset.mem_Icc.mpr ⟨hm'.1, le_trans hm'.2 hy'.2⟩))
    have hyN_r : (y : ℝ) ≤ (N : ℝ) := by exact_mod_cast hy'.2
    have hcoeff_le : 1 + 2 * Real.pi * (y : ℝ) * |β| ≤ 1 + 2 * Real.pi * |β| * (N : ℝ) := by
      have : 2 * Real.pi * (y : ℝ) * |β| ≤ 2 * Real.pi * (N : ℝ) * |β| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyN_r (by positivity)) (abs_nonneg β)
      linarith
    calc _ ≤ (1 + 2 * Real.pi * (y : ℝ) * |β|) *
              ((Finset.Icc 1 y).fold max (0 : ℝ) (fun m => ‖deltaAP (stdWeightVal f) (indMod r₀ c) m q a‖)) := hstep
      _ ≤ (1 + 2 * Real.pi * |β| * (N : ℝ)) * maxAPMod N q (deltaAP (stdWeightVal f) (indMod r₀ c)) :=
          mul_le_mul hcoeff_le hfold_le (fold_max_ge_init _ _ _) hfac_nn
  -- Step 3: Per-residue `c ∈ range r₀` bound over `q ∈ Qset`.
  have hQcard : (Qset.card : ℝ) ≤ (Q : ℝ) := by
    have h1 : Qset.card ≤ Q := by
      calc Qset.card ≤ ((Finset.Icc 1 Q).filter (fun q => Nat.Coprime q (rad W₀))).card :=
            Finset.card_le_card hQsub
        _ ≤ (Finset.Icc 1 Q).card := Finset.card_filter_le _ _
        _ = Q := by simp
    exact_mod_cast h1
  have hper_c : ∀ c ∈ Finset.range r₀,
      ∑ q ∈ Qset, maxAPMod N q (deltaAP (stdWeightVal f) (indMod r₀ c)) ≤
      2 * (r₀ : ℝ) * (∑ q' ∈ Finset.Icc 1 Q', maxAPMod N q' (deltaAP (stdWeightVal f) (fun _ => (1 : ℂ)))) +
      2 * ((Nat.log 2 N : ℕ) : ℝ) * Real.log (N : ℝ) * (Q : ℝ) := by
    intro c _
    have hq_info : ∀ q ∈ Qset, 1 ≤ q ∧ q ≤ Q ∧ Nat.Coprime q r₀ := by
      intro q hq
      have hq' := Finset.mem_filter.mp (hQsub hq)
      have hq_icc := Finset.mem_Icc.mp hq'.1
      exact ⟨hq_icc.1, hq_icc.2, coprime_of_W_smooth hW₀ hq'.2 hsm⟩
    cases f with
    | vonMangoldt =>
      by_cases hc : Nat.Coprime c r₀
      · have hterm : ∀ q ∈ Qset,
            maxAPMod N q (deltaAP (stdWeightVal .vonMangoldt) (indMod r₀ c)) ≤
            2 * maxAPMod N (q * r₀) (deltaAP (stdWeightVal .vonMangoldt) (fun _ => (1 : ℂ))) := by
          intro q hq
          have ⟨hq1, _, hcopq⟩ := hq_info q hq
          have hnn : 0 ≤ 2 * maxAPMod N (q * r₀) (deltaAP (stdWeightVal .vonMangoldt) (fun _ => (1 : ℂ))) :=
            mul_nonneg (by norm_num) (fold_max_ge_init _ _ _)
          change (Finset.Icc 1 N).fold max (0 : ℝ) (fun y =>
            ((Finset.range q).filter (fun a => Nat.Coprime a q)).fold max (0 : ℝ) fun a =>
              ‖deltaAP (stdWeightVal .vonMangoldt) (indMod r₀ c) y q a‖) ≤ _
          refine fold_max_le_of _ _ _ _ hnn fun y hy => ?_
          refine fold_max_le_of _ _ _ _ hnn fun a ha => ?_
          have hy' := Finset.mem_Icc.mp hy
          exact crt_deltaAP_coprime_bound _ hy'.1 hy'.2 hq1 hr₀ hcopq (Finset.mem_filter.mp ha).2 hc
        have hsum_le : ∑ q ∈ Qset, maxAPMod N q (deltaAP (stdWeightVal .vonMangoldt) (indMod r₀ c)) ≤
            2 * ∑ q' ∈ Finset.Icc 1 Q', maxAPMod N q' (deltaAP (stdWeightVal .vonMangoldt) (fun _ => (1 : ℂ))) := by
          calc _ ≤ ∑ q ∈ Qset, 2 * maxAPMod N (q * r₀) (deltaAP (stdWeightVal .vonMangoldt) (fun _ => (1 : ℂ))) :=
                  Finset.sum_le_sum hterm
            _ = 2 * ∑ q ∈ Qset, maxAPMod N (q * r₀) (deltaAP (stdWeightVal .vonMangoldt) (fun _ => (1 : ℂ))) := by
                  rw [← Finset.mul_sum]
            _ ≤ 2 * ∑ q' ∈ Finset.Icc 1 Q', maxAPMod N q' (deltaAP (stdWeightVal .vonMangoldt) (fun _ => (1 : ℂ))) :=
                  mul_le_mul_of_nonneg_left
                    (sum_maxAPMod_mul_le hr₀ Qset _ fun q hq =>
                      ⟨(hq_info q hq).1, le_trans (Nat.mul_le_mul_right r₀ (hq_info q hq).2.1) hQr₀⟩)
                    (by norm_num)
        have hr₀_ge1 : (1 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr₀
        have hrem_nn : 0 ≤ 2 * ((Nat.log 2 N : ℕ) : ℝ) * Real.log (N : ℝ) * (Q : ℝ) := by positivity
        nlinarith
      · have hterm : ∀ q ∈ Qset,
            maxAPMod N q (deltaAP (stdWeightVal .vonMangoldt) (indMod r₀ c)) ≤
            2 * ((Nat.log 2 N : ℕ) : ℝ) * Real.log (N : ℝ) := by
          intro q hq
          have ⟨hq1, _, _⟩ := hq_info q hq
          have hnn : 0 ≤ 2 * ((Nat.log 2 N : ℕ) : ℝ) * Real.log (N : ℝ) := by positivity
          change (Finset.Icc 1 N).fold max (0 : ℝ) (fun y =>
            ((Finset.range q).filter (fun a => Nat.Coprime a q)).fold max (0 : ℝ) fun a =>
              ‖deltaAP (stdWeightVal .vonMangoldt) (indMod r₀ c) y q a‖) ≤ _
          refine fold_max_le_of _ _ _ _ hnn fun y hy => ?_
          refine fold_max_le_of _ _ _ _ hnn fun a _ => ?_
          have hy' := Finset.mem_Icc.mp hy
          exact noncoprime_vonMangoldt_deltaAP_bound hN hy'.1 hy'.2 hq1 hr₀ hc
        have hsum_le : ∑ q ∈ Qset, maxAPMod N q (deltaAP (stdWeightVal .vonMangoldt) (indMod r₀ c)) ≤
            2 * ((Nat.log 2 N : ℕ) : ℝ) * Real.log (N : ℝ) * (Q : ℝ) := by
          calc _ ≤ ∑ _q ∈ Qset, (2 * ((Nat.log 2 N : ℕ) : ℝ) * Real.log (N : ℝ)) := Finset.sum_le_sum hterm
            _ = (Qset.card : ℝ) * (2 * ((Nat.log 2 N : ℕ) : ℝ) * Real.log (N : ℝ)) := by simp
            _ ≤ (Q : ℝ) * (2 * ((Nat.log 2 N : ℕ) : ℝ) * Real.log (N : ℝ)) :=
                mul_le_mul_of_nonneg_right hQcard (by positivity)
            _ = 2 * ((Nat.log 2 N : ℕ) : ℝ) * Real.log (N : ℝ) * (Q : ℝ) := by ring
        have hmain_nn : 0 ≤ 2 * (r₀ : ℝ) * ∑ q' ∈ Finset.Icc 1 Q',
            maxAPMod N q' (deltaAP (stdWeightVal .vonMangoldt) (fun _ => (1 : ℂ))) := by positivity
        linarith
    | liouville =>
      set s := r₀ / Nat.gcd c r₀
      have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero fun h0 => by
        have hmul : Nat.gcd c r₀ * s = r₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_right c r₀)
        rw [h0, mul_zero] at hmul; omega
      have hs_le : s ≤ r₀ := Nat.div_le_self r₀ _
      have hterm : ∀ q ∈ Qset,
          maxAPMod N q (deltaAP (stdWeightVal .liouville) (indMod r₀ c)) ≤
          2 * maxAPMod N (q * s) (deltaAP (stdWeightVal .liouville) (fun _ => (1 : ℂ))) := by
        intro q hq
        have ⟨hq1, _, hcopq⟩ := hq_info q hq
        have hnn : 0 ≤ 2 * maxAPMod N (q * s) (deltaAP (stdWeightVal .liouville) (fun _ => (1 : ℂ))) :=
          mul_nonneg (by norm_num) (fold_max_ge_init _ _ _)
        change (Finset.Icc 1 N).fold max (0 : ℝ) (fun y =>
          ((Finset.range q).filter (fun a => Nat.Coprime a q)).fold max (0 : ℝ) fun a =>
            ‖deltaAP (stdWeightVal .liouville) (indMod r₀ c) y q a‖) ≤ _
        refine fold_max_le_of _ _ _ _ hnn fun y hy => ?_
        refine fold_max_le_of _ _ _ _ hnn fun a ha => ?_
        have hy' := Finset.mem_Icc.mp hy
        exact liouville_d_reduction hy'.1 hy'.2 hq1 hr₀ hcopq (Finset.mem_filter.mp ha).2
      have hsum_le : ∑ q ∈ Qset, maxAPMod N q (deltaAP (stdWeightVal .liouville) (indMod r₀ c)) ≤
          2 * ∑ q' ∈ Finset.Icc 1 Q', maxAPMod N q' (deltaAP (stdWeightVal .liouville) (fun _ => (1 : ℂ))) := by
        calc _ ≤ ∑ q ∈ Qset, 2 * maxAPMod N (q * s) (deltaAP (stdWeightVal .liouville) (fun _ => (1 : ℂ))) :=
                Finset.sum_le_sum hterm
          _ = 2 * ∑ q ∈ Qset, maxAPMod N (q * s) (deltaAP (stdWeightVal .liouville) (fun _ => (1 : ℂ))) := by
                rw [← Finset.mul_sum]
          _ ≤ 2 * ∑ q' ∈ Finset.Icc 1 Q', maxAPMod N q' (deltaAP (stdWeightVal .liouville) (fun _ => (1 : ℂ))) :=
                mul_le_mul_of_nonneg_left
                  (sum_maxAPMod_mul_le hs_pos Qset _ fun q hq =>
                    ⟨(hq_info q hq).1, le_trans (Nat.mul_le_mul (hq_info q hq).2.1 hs_le) hQr₀⟩)
                  (by norm_num)
      have hr₀_ge1 : (1 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr₀
      have hrem_nn : 0 ≤ 2 * ((Nat.log 2 N : ℕ) : ℝ) * Real.log (N : ℝ) * (Q : ℝ) := by positivity
      nlinarith
    | mobius =>
      set d := Nat.gcd c r₀
      set r₀' := r₀ / d
      set d₁ := ∏ p ∈ d.primeFactors.filter (fun p => ¬ p ∣ r₀'), p
      set s := r₀' * d₁
      have hs_props : 1 ≤ s ∧ s ≤ r₀ := by
        have h1 := mobius_d_reduction (N := N) (y := 1) (q := 1) (a := 1) (c := c)
          (le_refl 1) (by omega) (le_refl 1) hr₀ (Nat.coprime_one_left r₀) (Nat.coprime_one_left 1)
        exact ⟨h1.1, Nat.le_of_dvd hr₀ h1.2.1⟩
      have hterm : ∀ q ∈ Qset,
          maxAPMod N q (deltaAP (stdWeightVal .mobius) (indMod r₀ c)) ≤
          2 * (r₀ : ℝ) * maxAPMod N (q * s) (deltaAP (stdWeightVal .mobius) (fun _ => (1 : ℂ))) := by
        intro q hq
        have ⟨hq1, _, hcopq⟩ := hq_info q hq
        have hnn : 0 ≤ 2 * (r₀ : ℝ) * maxAPMod N (q * s) (deltaAP (stdWeightVal .mobius) (fun _ => (1 : ℂ))) :=
          mul_nonneg (by positivity) (fold_max_ge_init _ _ _)
        change (Finset.Icc 1 N).fold max (0 : ℝ) (fun y =>
          ((Finset.range q).filter (fun a => Nat.Coprime a q)).fold max (0 : ℝ) fun a =>
            ‖deltaAP (stdWeightVal .mobius) (indMod r₀ c) y q a‖) ≤ _
        refine fold_max_le_of _ _ _ _ hnn fun y hy => ?_
        refine fold_max_le_of _ _ _ _ hnn fun a ha => ?_
        have hy' := Finset.mem_Icc.mp hy
        exact (mobius_d_reduction hy'.1 hy'.2 hq1 hr₀ hcopq (Finset.mem_filter.mp ha).2).2.2
      have hsum_le : ∑ q ∈ Qset, maxAPMod N q (deltaAP (stdWeightVal .mobius) (indMod r₀ c)) ≤
          2 * (r₀ : ℝ) * ∑ q' ∈ Finset.Icc 1 Q', maxAPMod N q' (deltaAP (stdWeightVal .mobius) (fun _ => (1 : ℂ))) := by
        calc _ ≤ ∑ q ∈ Qset, 2 * (r₀ : ℝ) * maxAPMod N (q * s) (deltaAP (stdWeightVal .mobius) (fun _ => (1 : ℂ))) :=
                Finset.sum_le_sum hterm
          _ = 2 * (r₀ : ℝ) * ∑ q ∈ Qset, maxAPMod N (q * s) (deltaAP (stdWeightVal .mobius) (fun _ => (1 : ℂ))) := by
                rw [← Finset.mul_sum]
          _ ≤ 2 * (r₀ : ℝ) * ∑ q' ∈ Finset.Icc 1 Q', maxAPMod N q' (deltaAP (stdWeightVal .mobius) (fun _ => (1 : ℂ))) :=
                mul_le_mul_of_nonneg_left
                  (sum_maxAPMod_mul_le hs_props.1 Qset _ fun q hq =>
                    ⟨(hq_info q hq).1, le_trans (Nat.mul_le_mul (hq_info q hq).2.1 hs_props.2) hQr₀⟩)
                  (by positivity)
      have hrem_nn : 0 ≤ 2 * ((Nat.log 2 N : ℕ) : ℝ) * Real.log (N : ℝ) * (Q : ℝ) := by positivity
      linarith
  -- Step 4: Combine Steps 1–3.
  calc _ ≤ ∑ c ∈ Finset.range r₀, ∑ q ∈ Qset,
            maxAPMod N q (deltaAP (stdWeightVal f) (fun m => indMod r₀ c m * e (β * (m : ℝ)))) := hstep1
    _ ≤ ∑ c ∈ Finset.range r₀, ∑ q ∈ Qset,
            (1 + 2 * Real.pi * |β| * (N : ℝ)) * maxAPMod N q (deltaAP (stdWeightVal f) (indMod r₀ c)) :=
        Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun q _ => habel_max c q
    _ = (1 + 2 * Real.pi * |β| * (N : ℝ)) *
          ∑ c ∈ Finset.range r₀, ∑ q ∈ Qset, maxAPMod N q (deltaAP (stdWeightVal f) (indMod r₀ c)) := by
        simp_rw [← Finset.mul_sum]
    _ ≤ (1 + 2 * Real.pi * |β| * (N : ℝ)) *
          ∑ _c ∈ Finset.range r₀,
            (2 * (r₀ : ℝ) * (∑ q' ∈ Finset.Icc 1 Q', maxAPMod N q' (deltaAP (stdWeightVal f) (fun _ => (1 : ℂ)))) +
              2 * ((Nat.log 2 N : ℕ) : ℝ) * Real.log (N : ℝ) * (Q : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_c) hfac_nn
    _ = 2 * (r₀ : ℝ) ^ 2 * (1 + 2 * Real.pi * |β| * (N : ℝ)) *
          (∑ q' ∈ Finset.Icc 1 Q', maxAPMod N q' (deltaAP (stdWeightVal f) (fun _ => (1 : ℂ)))) +
        2 * (r₀ : ℝ) * (1 + 2 * Real.pi * |β| * (N : ℝ)) *
          ((Nat.log 2 N : ℕ) : ℝ) * Real.log (N : ℝ) * (Q : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- **Q11797 Minimal Low-Height Inputs (`Q11797LowHeightInputs θ σ₀`)**:
Strictly weaker than `CollapsedLowHeightInputs θ σ₀`:
- **Eliminates Regime 1's `hsm_bound`** (discharged unconditionally for ALL THREE weights
  `f ∈ {Λ, μ, λ}` from `Pub_BombieriVinogradov` + `regime1_smooth_per_freq_bound`!).
- **Eliminates `l1_mass`** (proved unconditionally as `modR_l1_fourier_mass`).
- **Eliminates Regime 2's AP assumption** (discharged unconditionally via `regime2_nonsmooth_of_hits`). -/
structure Q11797LowHeightInputs (θ σ₀ : ℝ) where
  hθ_pos : 0 < θ
  hθ_lt : θ < 1 / 2
  regimes :
    ∀ (f : ArithWeight) (r b : ℕ), 2 ≤ r → 2 * r < b →
      2 * Real.log ((r : ℝ) * (5 + Real.log (b : ℝ))) / Real.log (b : ℝ) < 1 / 20 →
      ∀ (A₀ : ℝ), 0 < A₀ →
      ∃ (B_s B_r0 B_beta B_ns C_s C_r0 C_beta C_ns_card C_ns C_med δ_SH : ℝ),
        0 ≤ B_s ∧ 0 ≤ B_r0 ∧ 0 ≤ B_beta ∧ 0 ≤ B_ns ∧
        0 < C_s ∧ 0 < C_r0 ∧ 0 < C_beta ∧ 0 < C_ns_card ∧ 0 < C_ns ∧ 0 < C_med ∧ (1 / 40 : ℝ) < δ_SH ∧
        ∀ N : ℕ, 2 ≤ N →
          let L := Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ))
          let P := b ^ L
          let W := rad (b * r)
          let Qset := (Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ))).filter (fun q => Nat.Coprime q W)
          ∀ F : ℕ → ℂ, isModRDigitFn b r L F →
            let H_low_nz : Finset ℕ := (Finset.range P).filter
              (fun (h : ℕ) => h ≠ 0 ∧ ¬ heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) ((P : ℝ) ^ σ₀))
            ∃ (H_smooth H_nonsmooth H_med : Finset ℕ),
              H_low_nz ⊆ H_smooth ∪ H_nonsmooth ∪ H_med ∧
              H_med ⊆ Finset.range P ∧
              (H_smooth.card : ℝ) ≤ C_s * (Real.log (N : ℝ)) ^ B_s ∧
              (∀ h ∈ H_smooth, ∃ (a₀ : ℤ) (r₀ : ℕ),
                1 ≤ r₀ ∧ isWSmooth (b * r) r₀ ∧
                (r₀ : ℝ) ≤ C_r0 * (Real.log (N : ℝ)) ^ B_r0 ∧
                |(h : ℝ) / (P : ℝ) - (a₀ : ℝ) / (r₀ : ℝ)| ≤ C_beta * (Real.log (N : ℝ)) ^ B_beta / (N : ℝ)) ∧
              (H_nonsmooth.card : ℝ) ≤ C_ns_card * (Real.log (N : ℝ)) ^ B_ns ∧
              (∀ h ∈ H_nonsmooth,
                Real.exp (-(((Finset.range L).filter (fun m =>
                  3 / (8 * (b : ℝ)) ≤ dnint ((r : ℝ) * (h : ℝ) / ((b ^ (m + 1) : ℕ) : ℝ)))).card : ℝ) /
                  (2000 * (r : ℝ) ^ 2)) ≤
                C_ns * (Real.log (N : ℝ)) ^ (-(A₀ + B_ns)) / (4 * (1 + Real.log (N : ℝ)) ^ 3)) ∧
              (∀ h ∈ H_med,
                ∑ q ∈ Qset, maxAPMod N q (deltaAP (stdWeightVal f) (fun n => e ((h : ℝ) * (n : ℝ) / (P : ℝ)))) ≤
                  C_med * (N : ℝ) ^ (1 - δ_SH))

/-- Helper for `hyp_lowHeight_modR_q11797`: asymptotic per-frequency Regime 1 bound for `N > N₀`. -/
private lemma regime1_large_N_per_freq
    (f : ArithWeight) {θ θ' A₀ B_s B_r0 B_beta C_r0 C_beta C_BV C_rem : ℝ}
    (hθ_pos : 0 < θ) (hθ_lt : θ < 1 / 2)
    (hA₀ : 0 < A₀) (hBs : 0 ≤ B_s) (hBr0 : 0 ≤ B_r0) (hBbeta : 0 ≤ B_beta)
    (hCr0 : 0 < C_r0) (hCbeta : 0 < C_beta) (hCBV : 0 < C_BV) (hCrem : 0 < C_rem)
    {N W₀ r₀ P h : ℕ} (hN : 2 ≤ N) (hW₀ : 1 ≤ W₀) (hr₀ : 1 ≤ r₀)
    (hsm : isWSmooth W₀ r₀) {a₀ : ℤ}
    (hr₀_le : (r₀ : ℝ) ≤ C_r0 * (Real.log (N : ℝ)) ^ B_r0)
    (hβ_le : |(h : ℝ) / (P : ℝ) - (a₀ : ℝ) / (r₀ : ℝ)| ≤ C_beta * (Real.log (N : ℝ)) ^ B_beta / (N : ℝ))
    (hQr₀ : Nat.floor ((N : ℝ) ^ θ) * r₀ ≤ Nat.floor ((N : ℝ) ^ θ'))
    (hBV_N : ∑ q' ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ')),
        maxAPMod N q' (deltaAP (stdWeightVal f) (fun _ => (1 : ℂ))) ≤
      C_BV * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A₀ + B_s + (2 * B_r0 + B_beta))))
    (hrem_N : (N : ℝ) ^ (-(1 - θ)) ≤
      C_rem * (Real.log (N : ℝ)) ^ (-(A₀ + B_s + B_r0 + B_beta + 2))) :
    let Q := Nat.floor ((N : ℝ) ^ θ)
    let Qset := (Finset.Icc 1 Q).filter (fun q => Nat.Coprime q (rad W₀))
    let C_fac := (Real.log 2) ^ (-B_beta) + 2 * Real.pi * C_beta
    ∑ q ∈ Qset, maxAPMod N q (deltaAP (stdWeightVal f) (fun n => e ((h : ℝ) * (n : ℝ) / (P : ℝ)))) ≤
      (2 * C_r0 ^ 2 * C_fac * C_BV + 2 * C_r0 * C_fac * (2 / Real.log 2) * C_rem) *
        (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A₀ + B_s)) := by
  intro Q Qset C_fac
  set β : ℝ := (h : ℝ) / (P : ℝ) - (a₀ : ℝ) / (r₀ : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN_ge : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hlog2_pos hlogN_ge
  have hCfac_pos : 0 < C_fac := by dsimp only [C_fac]; positivity
  have hphase_eq : (fun n : ℕ => e ((h : ℝ) * (n : ℝ) / (P : ℝ))) =
      (fun n : ℕ => e (((a₀ : ℝ) / (r₀ : ℝ) + β) * (n : ℝ))) :=
    funext fun n => congrArg e (by dsimp only [β]; ring)
  rw [hphase_eq]
  have hmaster := regime1_smooth_per_freq_bound f hN hW₀ hr₀ hQr₀ Qset (le_refl _) hsm a₀ β
  have hfac_le : 1 + 2 * Real.pi * |β| * (N : ℝ) ≤ C_fac * (Real.log (N : ℝ)) ^ B_beta := by
    have h1_le : (1 : ℝ) ≤ (Real.log 2) ^ (-B_beta) * (Real.log (N : ℝ)) ^ B_beta := by
      have hle := Real.rpow_le_rpow hlog2_pos.le hlogN_ge hBbeta
      rw [Real.rpow_neg hlog2_pos.le]
      have hp : 0 < (Real.log 2) ^ B_beta := Real.rpow_pos_of_pos hlog2_pos B_beta
      rw [inv_mul_eq_div, one_le_div hp]; exact hle
    have h2_le : 2 * Real.pi * |β| * (N : ℝ) ≤ 2 * Real.pi * C_beta * (Real.log (N : ℝ)) ^ B_beta := by
      have hβN : |β| * (N : ℝ) ≤ C_beta * (Real.log (N : ℝ)) ^ B_beta := (le_div_iff₀ hN_pos).mp hβ_le
      nlinarith [Real.pi_pos]
    dsimp only [C_fac]; linarith
  have hterm1 :
      2 * (r₀ : ℝ) ^ 2 * (1 + 2 * Real.pi * |β| * (N : ℝ)) *
        (∑ q' ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ')),
          maxAPMod N q' (deltaAP (stdWeightVal f) (fun _ => (1 : ℂ)))) ≤
      (2 * C_r0 ^ 2 * C_fac * C_BV) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A₀ + B_s)) := by
    have hr₀2 : (r₀ : ℝ) ^ 2 ≤ C_r0 ^ 2 * (Real.log (N : ℝ)) ^ (2 * B_r0) := by
      have hsq := pow_le_pow_left₀ (by positivity) hr₀_le 2
      rw [mul_pow, ← Real.rpow_natCast ((Real.log (N : ℝ)) ^ B_r0) 2,
          ← Real.rpow_mul hlogN_pos.le] at hsq
      simpa [mul_comm B_r0 2] using hsq
    have hBV_nn : 0 ≤ ∑ q' ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ')),
        maxAPMod N q' (deltaAP (stdWeightVal f) (fun _ => (1 : ℂ))) :=
      Finset.sum_nonneg fun _ _ => fold_max_ge_init _ _ _
    have hprod1 : 2 * (r₀ : ℝ) ^ 2 * (1 + 2 * Real.pi * |β| * (N : ℝ)) ≤
        2 * (C_r0 ^ 2 * (Real.log (N : ℝ)) ^ (2 * B_r0)) * (C_fac * (Real.log (N : ℝ)) ^ B_beta) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hr₀2 (by norm_num)) hfac_le (by positivity) (by positivity)
    have hprod2 := mul_le_mul hprod1 hBV_N hBV_nn (by positivity)
    have hexp : (Real.log (N : ℝ)) ^ (2 * B_r0) * (Real.log (N : ℝ)) ^ B_beta *
        (Real.log (N : ℝ)) ^ (-(A₀ + B_s + (2 * B_r0 + B_beta))) =
        (Real.log (N : ℝ)) ^ (-(A₀ + B_s)) := by
      rw [← Real.rpow_add hlogN_pos, ← Real.rpow_add hlogN_pos]; congr 1; ring
    calc _ ≤ _ := hprod2
      _ = (2 * C_r0 ^ 2 * C_fac * C_BV) * (N : ℝ) *
            ((Real.log (N : ℝ)) ^ (2 * B_r0) * (Real.log (N : ℝ)) ^ B_beta *
              (Real.log (N : ℝ)) ^ (-(A₀ + B_s + (2 * B_r0 + B_beta)))) := by ring
      _ = _ := by rw [hexp]
  have hterm2 :
      2 * (r₀ : ℝ) * (1 + 2 * Real.pi * |β| * (N : ℝ)) *
        ((Nat.log 2 N : ℕ) : ℝ) * Real.log (N : ℝ) * (Q : ℝ) ≤
      (2 * C_r0 * C_fac * (2 / Real.log 2) * C_rem) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A₀ + B_s)) := by
    have hnatlog : ((Nat.log 2 N : ℕ) : ℝ) ≤ (2 / Real.log 2) * Real.log (N : ℝ) := by
      have hpow : ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
      have hlog_le := Real.log_le_log (by positivity) hpow
      rw [Nat.cast_pow, Real.log_pow] at hlog_le
      have h1 : ((Nat.log 2 N : ℕ) : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 :=
        (le_div_iff₀ hlog2_pos).mpr (by simpa using hlog_le)
      have h2 : Real.log (N : ℝ) / Real.log 2 ≤ (2 / Real.log 2) * Real.log (N : ℝ) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]; nlinarith [inv_pos.mpr hlog2_pos]
      linarith
    have hQ_bound : (Q : ℝ) ≤ (N : ℝ) * (C_rem * (Real.log (N : ℝ)) ^ (-(A₀ + B_s + B_r0 + B_beta + 2))) := by
      have hQ_le : (Q : ℝ) ≤ (N : ℝ) ^ θ := Nat.floor_le (by positivity)
      have hQ_as_N : (Q : ℝ) ≤ (N : ℝ) * (N : ℝ) ^ (-(1 - θ)) := by
        refine le_trans hQ_le (le_of_eq ?_)
        conv_rhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hN_pos]; congr 1; ring
      exact le_trans hQ_as_N (mul_le_mul_of_nonneg_left hrem_N hN_pos.le)
    have hp1 : 2 * (r₀ : ℝ) * (1 + 2 * Real.pi * |β| * (N : ℝ)) ≤
        2 * (C_r0 * (Real.log (N : ℝ)) ^ B_r0) * (C_fac * (Real.log (N : ℝ)) ^ B_beta) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hr₀_le (by norm_num)) hfac_le (by positivity) (by positivity)
    have hp2 : ((Nat.log 2 N : ℕ) : ℝ) * Real.log (N : ℝ) ≤
        ((2 / Real.log 2) * Real.log (N : ℝ)) * Real.log (N : ℝ) :=
      mul_le_mul_of_nonneg_right hnatlog hlogN_pos.le
    have hp3 := mul_le_mul (mul_le_mul hp1 hp2 (by positivity) (by positivity)) hQ_bound (by positivity) (by positivity)
    have hexp : (Real.log (N : ℝ)) ^ B_r0 * (Real.log (N : ℝ)) ^ B_beta *
        Real.log (N : ℝ) * Real.log (N : ℝ) *
        (Real.log (N : ℝ)) ^ (-(A₀ + B_s + B_r0 + B_beta + 2)) =
        (Real.log (N : ℝ)) ^ (-(A₀ + B_s)) := by
      have hsq : Real.log (N : ℝ) * Real.log (N : ℝ) = (Real.log (N : ℝ)) ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
      calc (Real.log (N : ℝ)) ^ B_r0 * (Real.log (N : ℝ)) ^ B_beta *
            Real.log (N : ℝ) * Real.log (N : ℝ) *
            (Real.log (N : ℝ)) ^ (-(A₀ + B_s + B_r0 + B_beta + 2))
          = (Real.log (N : ℝ)) ^ B_r0 * (Real.log (N : ℝ)) ^ B_beta *
            (Real.log (N : ℝ) * Real.log (N : ℝ)) *
            (Real.log (N : ℝ)) ^ (-(A₀ + B_s + B_r0 + B_beta + 2)) := by ring
        _ = (Real.log (N : ℝ)) ^ B_r0 * (Real.log (N : ℝ)) ^ B_beta *
            (Real.log (N : ℝ)) ^ (2 : ℝ) *
            (Real.log (N : ℝ)) ^ (-(A₀ + B_s + B_r0 + B_beta + 2)) := by rw [hsq]
        _ = (Real.log (N : ℝ)) ^ (-(A₀ + B_s)) := by
            rw [← Real.rpow_add hlogN_pos, ← Real.rpow_add hlogN_pos, ← Real.rpow_add hlogN_pos]
            congr 1; ring
    calc _ ≤ (2 * (C_r0 * (Real.log (N : ℝ)) ^ B_r0) * (C_fac * (Real.log (N : ℝ)) ^ B_beta)) *
            (((2 / Real.log 2) * Real.log (N : ℝ)) * Real.log (N : ℝ)) *
            ((N : ℝ) * (C_rem * (Real.log (N : ℝ)) ^ (-(A₀ + B_s + B_r0 + B_beta + 2)))) := by
          simpa [mul_assoc] using hp3
      _ = (2 * C_r0 * C_fac * (2 / Real.log 2) * C_rem) * (N : ℝ) *
            ((Real.log (N : ℝ)) ^ B_r0 * (Real.log (N : ℝ)) ^ B_beta *
              Real.log (N : ℝ) * Real.log (N : ℝ) *
              (Real.log (N : ℝ)) ^ (-(A₀ + B_s + B_r0 + B_beta + 2))) := by ring
      _ = _ := by rw [hexp]
  linarith

/-- **Main Q11797 Target 2 Theorem (`hyp_lowHeight_modR_q11797`)**:
Closes verbatim `Hyp_LowHeight_ModR θ σ₀` for ALL THREE weights `f ∈ {Λ, μ, λ}` from
verbatim `Pub_BombieriVinogradov` and `Q11797LowHeightInputs θ σ₀` with **ZERO Regime-1 `hsm_bound`**! -/
theorem hyp_lowHeight_modR_q11797 {θ σ₀ : ℝ}
    (hBV : Pub_BombieriVinogradov)
    (hIn : Q11797LowHeightInputs θ σ₀) :
    Hyp_LowHeight_ModR θ σ₀ := by
  intro f r b hr hb hsmall A₀ hA₀
  obtain ⟨B_s, B_r0, B_beta, B_ns, C_s, C_r0, C_beta, C_ns_card, C_ns, C_med, δ_SH,
    hBs_nn, hBr0_nn, hBbeta_nn, hBns_nn, hCs_pos, hCr0_pos, hCbeta_pos, hCnscard_pos, hCns_pos,
    hCmed_pos, hδ_gt, hreg⟩ := hIn.regimes f r b hr hb hsmall A₀ hA₀
  set θ' : ℝ := (θ + 1 / 2) / 2
  have hθ'_pos : 0 < θ' := by dsimp only [θ']; linarith [hIn.hθ_pos]
  have hθ'_lt : θ' < 1 / 2 := by dsimp only [θ']; linarith [hIn.hθ_lt]
  have hgap_pos : 0 < θ' - θ := by dsimp only [θ']; linarith [hIn.hθ_lt]
  set A' : ℝ := A₀ + B_s + (2 * B_r0 + B_beta)
  have hA'_pos : 0 < A' := by dsimp only [A']; linarith
  obtain ⟨C_BV, hCBV_pos, hBV_bound⟩ := hBV f θ' A' hθ'_pos hθ'_lt hA'_pos
  obtain ⟨C_pow, hCpow_pos, hpow_le⟩ :=
    rpow_neg_le_log_rpow_neg (δ := δ_SH - 1 / 40) (A₀ := A₀) (by linarith) hA₀
  obtain ⟨C_r0_gap, hCr0gap_pos, hr0_gap_le⟩ :=
    rpow_neg_le_log_rpow_neg (δ := (θ' - θ) / 2) (A₀ := B_r0 + 1) (by linarith) (by linarith)
  obtain ⟨C_rem, hCrem_pos, hrem_le⟩ :=
    rpow_neg_le_log_rpow_neg (δ := 1 - θ) (A₀ := A₀ + B_s + B_r0 + B_beta + 2) (by linarith [hIn.hθ_lt]) (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set M_thresh : ℝ := max 2 (C_r0 * C_r0_gap / (Real.log 2))
  set N₀ : ℕ := Nat.ceil (M_thresh ^ (2 / (θ' - θ))) + 2
  have hlogN₀_pos : 0 < Real.log (N₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N₀))
  set C_fin : ℝ := 4 * (1 + Real.log (N₀ : ℝ)) ^ 3 * (Real.log (N₀ : ℝ)) ^ (A₀ + B_s)
  set C_fac : ℝ := (Real.log 2) ^ (-B_beta) + 2 * Real.pi * C_beta
  set C_R1_per : ℝ := max C_fin (2 * C_r0 ^ 2 * C_fac * C_BV + 2 * C_r0 * C_fac * (2 / Real.log 2) * C_rem)
  have hCfin_pos : 0 < C_fin := by positivity
  have hCR1per_pos : 0 < C_R1_per := lt_of_lt_of_le hCfin_pos (le_max_left _ _)
  set B_base : ℝ := (r : ℝ) * (5 + Real.log (b : ℝ))
  have hlogb_nn : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))
  have hBbase_pos : 0 < B_base := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    dsimp only [B_base]; nlinarith
  set C_tot : ℝ := C_s * C_R1_per + C_ns_card * C_ns + B_base * C_med * C_pow
  refine ⟨C_tot, by positivity, fun N hN => ?_⟩
  dsimp only
  intro F hF
  set L := Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ))
  set P := b ^ L
  set W := rad (b * r)
  set Q := Nat.floor ((N : ℝ) ^ θ)
  set Q' := Nat.floor ((N : ℝ) ^ θ')
  set Qset := (Finset.Icc 1 Q).filter (fun q => Nat.Coprime q W)
  set H_low_nz : Finset ℕ := (Finset.range P).filter
    (fun (h : ℕ) => h ≠ 0 ∧ ¬ heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) ((P : ℝ) ^ σ₀))
  set F_low_nz : ℕ → ℂ := fun n =>
    ∑ h ∈ H_low_nz, dft P F h * e ((h : ℝ) * (n : ℝ) / (P : ℝ))
  set M_L : ℝ := B_base ^ L
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_ge : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hlog2_pos hlogN_ge
  have hQ1 : 1 ≤ Q := Nat.le_floor (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) hIn.hθ_pos.le)
  have hQN : Q ≤ N := Nat.floor_le_of_le (by
    calc (N : ℝ) ^ θ ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith [hIn.hθ_lt])
      _ = (N : ℝ) := Real.rpow_one _)
  obtain ⟨H_smooth, H_nonsmooth, H_med, hcov, hmed_sub,
    hcard_sm, hsm_dioph, hcard_ns, hns_hits, hmed_bound⟩ := hreg N hN F hF
  set g : ℕ → ℝ := fun h =>
    ∑ q ∈ Qset, ‖dft P F h‖ *
      maxAPMod N q (deltaAP (stdWeightVal f) (fun n => e ((h : ℝ) * (n : ℝ) / (P : ℝ))))
  have hg_nn : ∀ h, 0 ≤ g h := fun h =>
    Finset.sum_nonneg fun q _ => mul_nonneg (norm_nonneg _) (fold_max_ge_init _ _ _)
  have htri : ∑ q ∈ Qset, maxAPMod N q (deltaAP (stdWeightVal f) F_low_nz) ≤ ∑ h ∈ H_low_nz, g h := by
    calc ∑ q ∈ Qset, maxAPMod N q (deltaAP (stdWeightVal f) F_low_nz)
        ≤ ∑ q ∈ Qset, ∑ h ∈ H_low_nz,
            ‖dft P F h‖ * maxAPMod N q (deltaAP (stdWeightVal f) (fun n => e ((h : ℝ) * (n : ℝ) / (P : ℝ)))) :=
          Finset.sum_le_sum fun q _ => maxAPMod_sum_le N q (stdWeightVal f) H_low_nz _ _
      _ = ∑ h ∈ H_low_nz, g h := Finset.sum_comm
  have hsplit : ∑ h ∈ H_low_nz, g h ≤
      (∑ h ∈ H_smooth, g h) + (∑ h ∈ H_nonsmooth, g h) + (∑ h ∈ H_med, g h) := by
    calc ∑ h ∈ H_low_nz, g h
        ≤ ∑ h ∈ H_smooth ∪ H_nonsmooth ∪ H_med, g h :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => hg_nn _)
      _ ≤ (∑ h ∈ H_smooth ∪ H_nonsmooth, g h) + (∑ h ∈ H_med, g h) :=
          sum_union_le_of_nonneg (H_smooth ∪ H_nonsmooth) H_med g hg_nn
      _ ≤ (∑ h ∈ H_smooth, g h) + (∑ h ∈ H_nonsmooth, g h) + (∑ h ∈ H_med, g h) := by
          linarith [sum_union_le_of_nonneg H_smooth H_nonsmooth g hg_nn]
  -- Regime 1: Unconditionally discharged via `regime1_large_N_per_freq` + `Pub_BombieriVinogradov`!
  have hR1 : ∑ h ∈ H_smooth, g h ≤ (C_s * C_R1_per) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀) := by
    have hterm : ∀ h ∈ H_smooth, g h ≤ C_R1_per * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A₀ + B_s)) := by
      intro h hh
      have hdft1 : ‖dft P F h‖ ≤ 1 := norm_dft_le_one (by omega) hF h
      have hg_le : g h ≤ ∑ q ∈ Qset,
          maxAPMod N q (deltaAP (stdWeightVal f) (fun n => e ((h : ℝ) * (n : ℝ) / (P : ℝ)))) := by
        refine Finset.sum_le_sum fun q _ => ?_
        have hnn : 0 ≤ maxAPMod N q (deltaAP (stdWeightVal f) (fun n => e ((h : ℝ) * (n : ℝ) / (P : ℝ)))) :=
          fold_max_ge_init _ _ _
        calc ‖dft P F h‖ * maxAPMod N q _ ≤ 1 * maxAPMod N q _ := mul_le_mul_of_nonneg_right hdft1 hnn
          _ = maxAPMod N q _ := one_mul _
      by_cases hN_small : N ≤ N₀
      · have htriv : ∑ q ∈ Qset,
            maxAPMod N q (deltaAP (stdWeightVal f) (fun n => e ((h : ℝ) * (n : ℝ) / (P : ℝ)))) ≤
            4 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 :=
          le_trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => fold_max_ge_init _ _ _)
            (trivial_AP_sum_bound f hN hQ1 hQN _ fun _ => by rw [norm_e])
        have hlog_le : Real.log (N : ℝ) ≤ Real.log (N₀ : ℝ) :=
          Real.log_le_log hN_pos (by exact_mod_cast hN_small)
        have hpow_ge : (Real.log (N : ℝ)) ^ (A₀ + B_s) ≤ (Real.log (N₀ : ℝ)) ^ (A₀ + B_s) :=
          Real.rpow_le_rpow hlogN_pos.le hlog_le (by linarith)
        have h1 : (1 + Real.log (N : ℝ)) ^ 3 ≤ (1 + Real.log (N₀ : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 3
        have hinv : (Real.log (N₀ : ℝ)) ^ (A₀ + B_s) * (Real.log (N : ℝ)) ^ (-(A₀ + B_s)) ≥ 1 := by
          rw [Real.rpow_neg hlogN_pos.le, ge_iff_le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos hlogN_pos _), one_mul]
          exact hpow_ge
        have hfin_bound : 4 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 ≤
            C_fin * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A₀ + B_s)) := by
          dsimp only [C_fin]
          calc 4 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3
              ≤ 4 * (N : ℝ) * (1 + Real.log (N₀ : ℝ)) ^ 3 :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (4 * (1 + Real.log (N₀ : ℝ)) ^ 3 * (N : ℝ)) * 1 := by ring
            _ ≤ (4 * (1 + Real.log (N₀ : ℝ)) ^ 3 * (N : ℝ)) *
                  ((Real.log (N₀ : ℝ)) ^ (A₀ + B_s) * (Real.log (N : ℝ)) ^ (-(A₀ + B_s))) :=
                mul_le_mul_of_nonneg_left hinv (by positivity)
            _ = _ := by ring
        calc g h ≤ C_fin * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A₀ + B_s)) := le_trans (le_trans hg_le htriv) hfin_bound
          _ ≤ C_R1_per * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A₀ + B_s)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hN_pos.le) (by positivity)
      · push Not at hN_small
        obtain ⟨a₀, r₀, hr₀, hsm_r₀, hr₀_le, hβ_le⟩ := hsm_dioph h hh
        have hQr₀_le : Q * r₀ ≤ Q' := by
          have hr₀_Ngap : (r₀ : ℝ) ≤ (N : ℝ) ^ (θ' - θ) := by
            have h1 := hr0_gap_le N hN
            have hN_gt : M_thresh ^ (2 / (θ' - θ)) < (N : ℝ) := by
              have hlt : Nat.ceil (M_thresh ^ (2 / (θ' - θ))) < N := by omega
              exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hlt)
            have hM_pos : 0 < M_thresh := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
            have hM_le : M_thresh ≤ (N : ℝ) ^ ((θ' - θ) / 2) := by
              have hpow := Real.rpow_le_rpow (by positivity) hN_gt.le (by positivity : 0 ≤ (θ' - θ) / 2)
              rw [← Real.rpow_mul hM_pos.le] at hpow
              have hcancel : (2 / (θ' - θ)) * ((θ' - θ) / 2) = 1 := by field_simp [hgap_pos.ne']
              rw [hcancel, Real.rpow_one] at hpow
              exact hpow
            have hC_le : C_r0 * C_r0_gap / Real.log 2 ≤ (N : ℝ) ^ ((θ' - θ) / 2) :=
              le_trans (le_max_right _ _) hM_le
            have hinv_log : (Real.log (N : ℝ)) ^ (-(B_r0 + 1)) =
                ((Real.log (N : ℝ)) ^ B_r0)⁻¹ * (Real.log (N : ℝ))⁻¹ := by
              rw [Real.rpow_neg hlogN_pos.le, Real.rpow_add hlogN_pos, Real.rpow_one, mul_inv]
            have hlog_pow_le : (Real.log (N : ℝ)) ^ B_r0 ≤
                C_r0_gap / Real.log 2 * (N : ℝ) ^ ((θ' - θ) / 2) := by
              have h1' : (N : ℝ) ^ (-((θ' - θ) / 2)) ≤ C_r0_gap * ((Real.log (N : ℝ)) ^ B_r0)⁻¹ * (Real.log 2)⁻¹ := by
                have hinv_le : (Real.log (N : ℝ))⁻¹ ≤ (Real.log 2)⁻¹ := inv_anti₀ hlog2_pos hlogN_ge
                rw [hinv_log] at h1
                have hmul := mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hinv_le (inv_nonneg.mpr (Real.rpow_nonneg hlogN_pos.le B_r0)))
                  hCr0gap_pos.le
                linarith [le_trans h1 hmul]
              rw [Real.rpow_neg hN_pos.le] at h1'
              have hLpos : 0 < (Real.log (N : ℝ)) ^ B_r0 := Real.rpow_pos_of_pos hlogN_pos B_r0
              have hNpos' : 0 < (N : ℝ) ^ ((θ' - θ) / 2) := Real.rpow_pos_of_pos hN_pos _
              have h2' := mul_le_mul_of_nonneg_right h1' hLpos.le
              have h3' := mul_le_mul_of_nonneg_left h2' hNpos'.le
              field_simp [hNpos'.ne', hLpos.ne', hlog2_pos.ne'] at h3'
              rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
              linarith
            calc (r₀ : ℝ) ≤ C_r0 * (Real.log (N : ℝ)) ^ B_r0 := hr₀_le
              _ ≤ C_r0 * (C_r0_gap / Real.log 2 * (N : ℝ) ^ ((θ' - θ) / 2)) :=
                  mul_le_mul_of_nonneg_left hlog_pow_le hCr0_pos.le
              _ = (C_r0 * C_r0_gap / Real.log 2) * (N : ℝ) ^ ((θ' - θ) / 2) := by ring
              _ ≤ (N : ℝ) ^ ((θ' - θ) / 2) * (N : ℝ) ^ ((θ' - θ) / 2) :=
                  mul_le_mul_of_nonneg_right hC_le (by positivity)
              _ = (N : ℝ) ^ (θ' - θ) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
          have hprod_le : ((Q * r₀ : ℕ) : ℝ) ≤ (N : ℝ) ^ θ' := by
            rw [Nat.cast_mul]
            have hQ_le : (Q : ℝ) ≤ (N : ℝ) ^ θ := Nat.floor_le (by positivity)
            calc (Q : ℝ) * (r₀ : ℝ) ≤ (N : ℝ) ^ θ * (N : ℝ) ^ (θ' - θ) :=
                  mul_le_mul hQ_le hr₀_Ngap (by positivity) (by positivity)
              _ = (N : ℝ) ^ θ' := by rw [← Real.rpow_add hN_pos]; congr 1; ring
          exact Nat.le_floor hprod_le
        have hlarge := regime1_large_N_per_freq f hIn.hθ_pos hIn.hθ_lt hA₀ hBs_nn hBr0_nn hBbeta_nn
          hCr0_pos hCbeta_pos hCBV_pos hCrem_pos hN (Nat.mul_pos (by omega) (by omega)) hr₀ hsm_r₀
          hr₀_le hβ_le hQr₀_le (hBV_bound N hN) (hrem_le N hN)
        calc g h ≤ _ := le_trans hg_le hlarge
          _ ≤ C_R1_per * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A₀ + B_s)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hN_pos.le) (by positivity)
    have hexp2 : (Real.log (N : ℝ)) ^ B_s * (Real.log (N : ℝ)) ^ (-(A₀ + B_s)) =
        (Real.log (N : ℝ)) ^ (-A₀) := by
      rw [← Real.rpow_add hlogN_pos]; congr 1; ring
    calc ∑ h ∈ H_smooth, g h
        ≤ ∑ _h ∈ H_smooth, (C_R1_per * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A₀ + B_s))) :=
          Finset.sum_le_sum hterm
      _ = (H_smooth.card : ℝ) * (C_R1_per * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A₀ + B_s))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_s * (Real.log (N : ℝ)) ^ B_s) *
            (C_R1_per * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A₀ + B_s))) :=
          mul_le_mul_of_nonneg_right hcard_sm (by positivity)
      _ = (C_s * C_R1_per) * (N : ℝ) *
            ((Real.log (N : ℝ)) ^ B_s * (Real.log (N : ℝ)) ^ (-(A₀ + B_s))) := by ring
      _ = (C_s * C_R1_per) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀) := by rw [hexp2]
  have hR2 : ∑ h ∈ H_nonsmooth, g h ≤ (C_ns_card * C_ns) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀) := by
    have hterm : ∀ h ∈ H_nonsmooth, g h ≤ C_ns * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A₀ + B_ns)) :=
      fun h hh => regime2_nonsmooth_of_hits f hr hb hN hQ1 hQN
        (Finset.filter_subset _ _) hF h (hns_hits h hh)
    have hexp2 : (Real.log (N : ℝ)) ^ B_ns * (Real.log (N : ℝ)) ^ (-(A₀ + B_ns)) =
        (Real.log (N : ℝ)) ^ (-A₀) := by
      rw [← Real.rpow_add hlogN_pos]; congr 1; ring
    calc ∑ h ∈ H_nonsmooth, g h
        ≤ ∑ _h ∈ H_nonsmooth, (C_ns * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A₀ + B_ns))) :=
          Finset.sum_le_sum hterm
      _ = (H_nonsmooth.card : ℝ) * (C_ns * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A₀ + B_ns))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_ns_card * (Real.log (N : ℝ)) ^ B_ns) * (C_ns * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A₀ + B_ns))) :=
          mul_le_mul_of_nonneg_right hcard_ns (by positivity)
      _ = (C_ns_card * C_ns) * (N : ℝ) *
            ((Real.log (N : ℝ)) ^ B_ns * (Real.log (N : ℝ)) ^ (-(A₀ + B_ns))) := by ring
      _ = (C_ns_card * C_ns) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀) := by rw [hexp2]
  have hR3 : ∑ h ∈ H_med, g h ≤ (B_base * C_med * C_pow) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀) := by
    have hsum_dft : ∑ h ∈ H_med, ‖dft P F h‖ ≤ M_L :=
      (Finset.sum_le_sum_of_subset_of_nonneg hmed_sub (fun _ _ _ => norm_nonneg _)).trans
        (modR_l1_fourier_mass hr hb hF)
    have hML_le : M_L ≤ B_base * (N : ℝ) ^ ((1 : ℝ) / 40) :=
      M_L_le_const_mul_N_rpow hr hb hsmall hN
    have hpow_N := hpow_le N hN
    have hterm : ∀ h ∈ H_med, g h ≤ ‖dft P F h‖ * (C_med * (N : ℝ) ^ (1 - δ_SH)) := by
      intro h hh
      dsimp only [g]
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hmed_bound h hh) (norm_nonneg _)
    have hexp_N : (N : ℝ) ^ ((1 : ℝ) / 40) * (N : ℝ) ^ (1 - δ_SH) =
        (N : ℝ) * (N : ℝ) ^ (-(δ_SH - 1 / 40)) := by
      have h1 : (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      rw [← Real.rpow_add hN_pos]
      conv_rhs => arg 1; rw [h1]
      rw [← Real.rpow_add hN_pos]; congr 1; ring
    calc ∑ h ∈ H_med, g h
        ≤ ∑ h ∈ H_med, ‖dft P F h‖ * (C_med * (N : ℝ) ^ (1 - δ_SH)) := Finset.sum_le_sum hterm
      _ = (∑ h ∈ H_med, ‖dft P F h‖) * (C_med * (N : ℝ) ^ (1 - δ_SH)) := by rw [← Finset.sum_mul]
      _ ≤ (B_base * (N : ℝ) ^ ((1 : ℝ) / 40)) * (C_med * (N : ℝ) ^ (1 - δ_SH)) :=
          mul_le_mul_of_nonneg_right (le_trans hsum_dft hML_le) (by positivity)
      _ = B_base * C_med * ((N : ℝ) ^ ((1 : ℝ) / 40) * (N : ℝ) ^ (1 - δ_SH)) := by ring
      _ = B_base * C_med * ((N : ℝ) * (N : ℝ) ^ (-(δ_SH - 1 / 40))) := by rw [hexp_N]
      _ ≤ B_base * C_med * ((N : ℝ) * (C_pow * (Real.log (N : ℝ)) ^ (-A₀))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_N hN_pos.le) (by positivity)
      _ = (B_base * C_med * C_pow) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀) := by ring
  dsimp only [C_tot]
  linarith

/-- **Q11797 ONE-MORE-STEP Unconditional Diophantine Counting Lemma (`card_H_smooth_le`)**:
Eliminates the `H_smooth.card` cardinality assumption completely! Any subset `H_smooth ⊆ range P`
whose elements admit rational approximations `|h/P - a₀/r₀| ≤ Δ` with `1 ≤ r₀ ≤ R₀` satisfies
`H_smooth.card ≤ ⌊R₀⌋₊ * (2 * ⌊R₀ * (1 + Δ)⌋₊ + 1) * (2 * (⌊P * Δ⌋₊ + 1) + 1)`.
For `P = b^⌈log_b N⌉ < b * N`, `R₀ = C_r0 * (log N)^B_r0`, `Δ = C_beta * (log N)^B_beta / N`,
this yields `H_smooth.card ≪ (log N)^{2 B_r0 + B_beta}` unconditionally! -/
theorem card_H_smooth_le {P : ℕ} (hP : 1 ≤ P) {R₀ Δ : ℝ} (hR₀ : 0 ≤ R₀) (hΔ : 0 ≤ Δ)
    (H_smooth : Finset ℕ) (hsub : H_smooth ⊆ Finset.range P)
    (happrox : ∀ h ∈ H_smooth, ∃ (a₀ : ℤ) (r₀ : ℕ),
      1 ≤ r₀ ∧ (r₀ : ℝ) ≤ R₀ ∧ |(h : ℝ) / (P : ℝ) - (a₀ : ℝ) / (r₀ : ℝ)| ≤ Δ) :
    H_smooth.card ≤
      Nat.floor R₀ * (2 * Nat.floor (R₀ * (1 + Δ)) + 1) * (2 * (Nat.floor ((P : ℝ) * Δ) + 1) + 1) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  set A : ℕ := Nat.floor (R₀ * (1 + Δ))
  set M : ℕ := Nat.floor ((P : ℝ) * Δ) + 1
  have hcard_Icc_int : ∀ k : ℕ, (Finset.Icc (-(k : ℤ)) (k : ℤ)).card = 2 * k + 1 := by
    intro k
    rw [Int.card_Icc]
    omega
  set cover : Finset ℕ :=
    (Finset.Icc 1 (Nat.floor R₀)).biUnion fun r₀ =>
      (Finset.Icc (-(A : ℤ)) (A : ℤ)).biUnion fun a₀ =>
        (Finset.Icc (-(M : ℤ)) (M : ℤ)).image fun d =>
          (Int.floor ((P : ℝ) * (a₀ : ℝ) / (r₀ : ℝ)) + d).toNat
  have hsub_cover : H_smooth ⊆ cover := by
    intro h hh
    rcases happrox h hh with ⟨a₀, r₀, hr₀_pos, hr₀_le, hdist⟩
    have hr₀_rpos : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast (by omega : 0 < r₀)
    have hr₀_mem : r₀ ∈ Finset.Icc 1 (Nat.floor R₀) :=
      Finset.mem_Icc.mpr ⟨hr₀_pos, Nat.le_floor hr₀_le⟩
    have hh_lt : h < P := Finset.mem_range.mp (hsub hh)
    have hhP_le : (h : ℝ) / (P : ℝ) ≤ 1 := by
      rw [div_le_one hP_pos]; exact_mod_cast hh_lt.le
    have ha₀_abs : |(a₀ : ℝ)| ≤ R₀ * (1 + Δ) := by
      have h1 : |(a₀ : ℝ) / (r₀ : ℝ)| ≤ 1 + Δ := by
        have htri : |(a₀ : ℝ) / (r₀ : ℝ)| ≤ |(h : ℝ) / (P : ℝ)| + |(h : ℝ) / (P : ℝ) - (a₀ : ℝ) / (r₀ : ℝ)| := by
          have := abs_sub_le ((a₀ : ℝ) / (r₀ : ℝ)) ((h : ℝ) / (P : ℝ)) 0
          rw [sub_zero, sub_zero, abs_sub_comm] at this
          linarith
        rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg h) hP_pos.le)] at htri
        linarith
      rw [abs_div, abs_of_pos hr₀_rpos, div_le_iff₀ hr₀_rpos] at h1
      calc |(a₀ : ℝ)| ≤ (1 + Δ) * (r₀ : ℝ) := h1
        _ ≤ (1 + Δ) * R₀ := mul_le_mul_of_nonneg_left hr₀_le (by linarith)
        _ = R₀ * (1 + Δ) := by ring
    have ha₀_mem : a₀ ∈ Finset.Icc (-(A : ℤ)) (A : ℤ) := by
      have habs_int : |a₀| ≤ (A : ℤ) := by
        have hnat : a₀.natAbs ≤ A := by
          apply Nat.le_floor
          have : (a₀.natAbs : ℝ) = |(a₀ : ℝ)| := by
            rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
          linarith
        have h1 : (a₀.natAbs : ℤ) = |a₀| := Int.natCast_natAbs a₀
        omega
      exact Finset.mem_Icc.mpr (abs_le.mp habs_int)
    set c₀ : ℤ := Int.floor ((P : ℝ) * (a₀ : ℝ) / (r₀ : ℝ))
    have hPdist : |(h : ℝ) - (P : ℝ) * (a₀ : ℝ) / (r₀ : ℝ)| ≤ (P : ℝ) * Δ := by
      have hmul : (P : ℝ) * |(h : ℝ) / (P : ℝ) - (a₀ : ℝ) / (r₀ : ℝ)| ≤ (P : ℝ) * Δ :=
        mul_le_mul_of_nonneg_left hdist hP_pos.le
      have hmul' : |(P : ℝ)| * |(h : ℝ) / (P : ℝ) - (a₀ : ℝ) / (r₀ : ℝ)| ≤ (P : ℝ) * Δ := by
        rwa [abs_of_pos hP_pos]
      rw [← abs_mul] at hmul'
      have heq : (P : ℝ) * ((h : ℝ) / (P : ℝ) - (a₀ : ℝ) / (r₀ : ℝ)) =
          (h : ℝ) - (P : ℝ) * (a₀ : ℝ) / (r₀ : ℝ) := by field_simp [hP_pos.ne']
      rwa [heq] at hmul'
    have hc₀_le : (c₀ : ℝ) ≤ (P : ℝ) * (a₀ : ℝ) / (r₀ : ℝ) := Int.floor_le _
    have hc₀_gt : (P : ℝ) * (a₀ : ℝ) / (r₀ : ℝ) < (c₀ : ℝ) + 1 := Int.lt_floor_add_one _
    have hM_gt : (P : ℝ) * Δ < (M : ℝ) := by
      have := Nat.lt_floor_add_one ((P : ℝ) * Δ)
      push_cast [M]; linarith
    have hdiff_lo : -((M : ℤ) : ℝ) < ((h : ℤ) - c₀ : ℝ) := by
      have h1 := (abs_le.mp hPdist).1
      push_cast; linarith
    have hdiff_hi : ((h : ℤ) - c₀ : ℝ) < ((M : ℤ) : ℝ) + 1 := by
      have h1 := (abs_le.mp hPdist).2
      push_cast; linarith
    have hdiff_mem : (h : ℤ) - c₀ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · have : -(M : ℤ) < (h : ℤ) - c₀ := by exact_mod_cast hdiff_lo
        omega
      · have : (h : ℤ) - c₀ < (M : ℤ) + 1 := by exact_mod_cast hdiff_hi
        omega
    rw [Finset.mem_biUnion]
    refine ⟨r₀, hr₀_mem, Finset.mem_biUnion.mpr ⟨a₀, ha₀_mem, Finset.mem_image.mpr ⟨(h : ℤ) - c₀, hdiff_mem, ?_⟩⟩⟩
    have hsum : c₀ + ((h : ℤ) - c₀) = (h : ℤ) := by ring
    change (c₀ + ((h : ℤ) - c₀)).toNat = h
    rw [hsum]; simp
  calc H_smooth.card
      ≤ cover.card := Finset.card_le_card hsub_cover
    _ ≤ ∑ _r₀ ∈ Finset.Icc 1 (Nat.floor R₀),
          ∑ _a₀ ∈ Finset.Icc (-(A : ℤ)) (A : ℤ), (2 * M + 1) := by
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun r₀ _ => ?_)
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun a₀ _ => ?_)
        exact le_trans Finset.card_image_le (by rw [hcard_Icc_int])
    _ = Nat.floor R₀ * (2 * A + 1) * (2 * M + 1) := by
        simp [hcard_Icc_int]; ring

/-! ### 13. Q11904 Unconditional Closure of Regime 2 (`hns_hits`), Regime Cardinalities, and Partition -/

/-- **Unconditional Lemma (`non_W_smooth_many_hits`)** (Q11904):
For any non-`(b*r)`-smooth reduced rational `a₀ / r₀` approximating `h / b^L` within
`1 / (8 * b)` after scaling by `r * b^(L - 1 - m)` for all `m ∈ [m_cut, L)`, the number of
digit indices `m < L` where `dnint(r * h / b^(m+1)) ≥ 3 / (8 * b)` is at least
`(L - m_cut) / (Nat.log b r₀ + 2)`. -/
theorem non_W_smooth_many_hits {b r r₀ L m_cut h : ℕ} {a₀ : ℤ}
    (hb : 2 ≤ b) (hr : 1 ≤ r) (hr₀ : 1 ≤ r₀)
    (hns : ¬ isWSmooth (b * r) r₀)
    (hcop : Nat.Coprime a₀.natAbs r₀)
    (hmcut : m_cut ≤ L)
    (hβ : ∀ m ∈ Finset.Ico m_cut L,
      (r : ℝ) * ((b ^ (L - 1 - m) : ℕ) : ℝ) *
        |(h : ℝ) / ((b ^ L : ℕ) : ℝ) - (a₀ : ℝ) / (r₀ : ℝ)| ≤ 1 / (8 * (b : ℝ))) :
    (L - m_cut) / (Nat.log b r₀ + 2) ≤
      ((Finset.range L).filter (fun m =>
        3 / (8 * (b : ℝ)) ≤ dnint ((r : ℝ) * (h : ℝ) / ((b ^ (m + 1) : ℕ) : ℝ)))).card := by
  classical
  unfold isWSmooth at hns
  push Not at hns
  obtain ⟨p, hp, hpr₀, hpbr⟩ := hns
  set w : ℕ := Nat.log b r₀ + 2
  have hw_pos : 0 < w := by omega
  set K : ℕ := (L - m_cut) / w
  set hits : Finset ℕ := (Finset.range L).filter (fun m =>
    3 / (8 * (b : ℝ)) ≤ dnint ((r : ℝ) * (h : ℝ) / ((b ^ (m + 1) : ℕ) : ℝ)))
  have hhit_ex : ∀ t : ℕ, ∃ j ≤ Nat.log b r₀ + 1,
      1 / (2 * (b : ℝ)) ≤
        dnint ((r : ℝ) * ((b ^ (t * w + j) : ℕ) : ℝ) * ((a₀ : ℝ) / (r₀ : ℝ))) :=
    fun t => non_W_smooth_window_hit hb hr hr₀ hp hpr₀ hpbr hcop (t * w)
  let jOf : ℕ → ℕ := fun t => Classical.choose (hhit_ex t)
  have hjOf_le : ∀ t, jOf t ≤ Nat.log b r₀ + 1 := fun t => (Classical.choose_spec (hhit_ex t)).1
  have hjOf_lt : ∀ t, jOf t < w := fun t => by have := hjOf_le t; omega
  have hjOf_hit : ∀ t, 1 / (2 * (b : ℝ)) ≤
      dnint ((r : ℝ) * ((b ^ (t * w + jOf t) : ℕ) : ℝ) * ((a₀ : ℝ) / (r₀ : ℝ))) :=
    fun t => (Classical.choose_spec (hhit_ex t)).2
  let φ : ℕ → ℕ := fun t => L - 1 - (t * w + jOf t)
  have hK_mul : K * w ≤ L - m_cut := Nat.div_mul_le_self (L - m_cut) w
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hmaps : ∀ t ∈ Finset.range K, φ t ∈ hits := by
    intro t ht
    rw [Finset.mem_range] at ht
    have htwj_lt : t * w + jOf t < L - m_cut := by
      have h1 : (t + 1) * w ≤ K * w := Nat.mul_le_mul_right w (by omega)
      have h2 : t * w + jOf t < (t + 1) * w := by
        have := hjOf_lt t; nlinarith
      omega
    have hm_ge : m_cut ≤ φ t := by dsimp only [φ]; omega
    have hm_lt : φ t < L := by dsimp only [φ]; omega
    have hLsub : L - 1 - φ t = t * w + jOf t := by dsimp only [φ]; omega
    have hm_mem_Ico : φ t ∈ Finset.Ico m_cut L := Finset.mem_Ico.mpr ⟨hm_ge, hm_lt⟩
    have hβm := hβ (φ t) hm_mem_Ico
    rw [hLsub] at hβm
    have hsplit : (r : ℝ) * (h : ℝ) / ((b ^ (φ t + 1) : ℕ) : ℝ) =
        (r : ℝ) * ((b ^ (t * w + jOf t) : ℕ) : ℝ) * ((a₀ : ℝ) / (r₀ : ℝ)) +
        (r : ℝ) * ((b ^ (t * w + jOf t) : ℕ) : ℝ) *
          ((h : ℝ) / ((b ^ L : ℕ) : ℝ) - (a₀ : ℝ) / (r₀ : ℝ)) := by
      have hpow_eq : (b ^ (t * w + jOf t) : ℕ) * (b ^ (φ t + 1) : ℕ) = b ^ L := by
        rw [← pow_add]; congr 1; omega
      have hpow_ne1 : ((b ^ (φ t + 1) : ℕ) : ℝ) ≠ 0 := by positivity
      have hpow_ne2 : ((b ^ L : ℕ) : ℝ) ≠ 0 := by positivity
      have hpow_r : ((b ^ (t * w + jOf t) : ℕ) : ℝ) * ((b ^ (φ t + 1) : ℕ) : ℝ) =
          ((b ^ L : ℕ) : ℝ) := by exact_mod_cast hpow_eq
      have hmul_cancel : ((b ^ (t * w + jOf t) : ℕ) : ℝ) * ((h : ℝ) / ((b ^ L : ℕ) : ℝ)) =
          (h : ℝ) / ((b ^ (φ t + 1) : ℕ) : ℝ) := by
        rw [← hpow_r]; field_simp [hpow_ne1]
      calc (r : ℝ) * (h : ℝ) / ((b ^ (φ t + 1) : ℕ) : ℝ)
          = (r : ℝ) * ((h : ℝ) / ((b ^ (φ t + 1) : ℕ) : ℝ)) := by ring
        _ = (r : ℝ) * (((b ^ (t * w + jOf t) : ℕ) : ℝ) * ((h : ℝ) / ((b ^ L : ℕ) : ℝ))) := by
            rw [← hmul_cancel]
        _ = (r : ℝ) * ((b ^ (t * w + jOf t) : ℕ) : ℝ) * ((a₀ : ℝ) / (r₀ : ℝ)) +
            (r : ℝ) * ((b ^ (t * w + jOf t) : ℕ) : ℝ) *
              ((h : ℝ) / ((b ^ L : ℕ) : ℝ) - (a₀ : ℝ) / (r₀ : ℝ)) := by ring
    have hdn : 3 / (8 * (b : ℝ)) ≤ dnint ((r : ℝ) * (h : ℝ) / ((b ^ (φ t + 1) : ℕ) : ℝ)) := by
      rw [hsplit]
      have h1 := dnint_sub_le
        ((r : ℝ) * ((b ^ (t * w + jOf t) : ℕ) : ℝ) * ((a₀ : ℝ) / (r₀ : ℝ)))
        ((r : ℝ) * ((b ^ (t * w + jOf t) : ℕ) : ℝ) *
          ((h : ℝ) / ((b ^ L : ℕ) : ℝ) - (a₀ : ℝ) / (r₀ : ℝ)))
      have habs : |(r : ℝ) * ((b ^ (t * w + jOf t) : ℕ) : ℝ) *
            ((h : ℝ) / ((b ^ L : ℕ) : ℝ) - (a₀ : ℝ) / (r₀ : ℝ))| =
          (r : ℝ) * ((b ^ (t * w + jOf t) : ℕ) : ℝ) *
            |(h : ℝ) / ((b ^ L : ℕ) : ℝ) - (a₀ : ℝ) / (r₀ : ℝ)| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
      rw [habs] at h1
      have h2 := hjOf_hit t
      have h3 : 1 / (2 * (b : ℝ)) - 1 / (8 * (b : ℝ)) = 3 / (8 * (b : ℝ)) := by
        field_simp [hb_pos.ne']; ring
      linarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt, hdn⟩
  have hinj : Set.InjOn φ ↑(Finset.range K) := by
    intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
    have h1 : t₁ * w + jOf t₁ < L - m_cut := by
      have ha : (t₁ + 1) * w ≤ K * w := Nat.mul_le_mul_right w (by omega)
      have hb' : t₁ * w + jOf t₁ < (t₁ + 1) * w := by have := hjOf_lt t₁; nlinarith
      omega
    have h2 : t₂ * w + jOf t₂ < L - m_cut := by
      have ha : (t₂ + 1) * w ≤ K * w := Nat.mul_le_mul_right w (by omega)
      have hb' : t₂ * w + jOf t₂ < (t₂ + 1) * w := by have := hjOf_lt t₂; nlinarith
      omega
    have hsum_eq : t₁ * w + jOf t₁ = t₂ * w + jOf t₂ := by
      dsimp only [φ] at heq; omega
    have hd1 : (t₁ * w + jOf t₁) / w = t₁ := by
      rw [mul_comm t₁ w, Nat.mul_add_div hw_pos, Nat.div_eq_of_lt (hjOf_lt t₁)]; omega
    have hd2 : (t₂ * w + jOf t₂) / w = t₂ := by
      rw [mul_comm t₂ w, Nat.mul_add_div hw_pos, Nat.div_eq_of_lt (hjOf_lt t₂)]; omega
    rw [← hd1, ← hd2, hsum_eq]
  simpa [K] using Finset.card_le_card_of_injOn φ hmaps hinj

private lemma log_le_two_sqrt {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ 2 * u ^ ((1 : ℝ) / 2) := by
  have h1 : Real.log (u ^ ((1 : ℝ) / 2)) ≤ u ^ ((1 : ℝ) / 2) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu _)
  rw [Real.log_rpow hu] at h1
  linarith

private lemma exp_neg_sqrt_beats_log_pow {c : ℝ} (hc : 0 < c) (E : ℝ) :
    ∃ C > 0, ∀ N : ℕ, 2 ≤ N →
      Real.exp (-c * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2)) ≤
        C * (Real.log (N : ℝ)) ^ (-E) / (4 * (1 + Real.log (N : ℝ)) ^ 3) := by
  set M : ℕ := Nat.ceil (max 0 (2 * (E + 3)))
  have hM_ge : 2 * (E + 3) ≤ (M : ℝ) :=
    le_trans (le_max_right _ _) (Nat.le_ceil _)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K_fac : ℝ := (1 / Real.log 2 + 1) ^ 3
  set C : ℝ := 4 * K_fac * (M.factorial : ℝ) * c ^ (-(M : ℝ)) *
    (Real.log 2) ^ (E + 3 - (M : ℝ) / 2)
  have hC_pos : 0 < C := by
    dsimp only [C, K_fac]
    have hfac : (0 : ℝ) < (M.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos M
    positivity
  refine ⟨C, hC_pos, fun N hN => ?_⟩
  have hlogN_ge : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hlog2_pos hlogN_ge
  set x : ℝ := c * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2)
  have hx_pos : 0 < x := mul_pos hc (Real.rpow_pos_of_pos hlogN_pos _)
  have hexp_ge : x ^ M / (M.factorial : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hx_pos.le M
  have hfac_pos : (0 : ℝ) < (M.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos M
  have hexp_neg : Real.exp (-x) ≤ (M.factorial : ℝ) / x ^ M := by
    rw [Real.exp_neg, le_div_iff₀ (pow_pos hx_pos M)]
    have h1 : Real.exp x * (Real.exp x)⁻¹ = 1 := mul_inv_cancel₀ (Real.exp_pos x).ne'
    have h2 : (x ^ M / (M.factorial : ℝ)) * (Real.exp x)⁻¹ ≤ 1 := by
      rw [← h1]
      exact mul_le_mul_of_nonneg_right hexp_ge (inv_nonneg.mpr (Real.exp_pos x).le)
    have h3 : (Real.exp x)⁻¹ * x ^ M / (M.factorial : ℝ) ≤ 1 := by
      simpa [div_mul_eq_mul_div, mul_comm] using h2
    rwa [div_le_one hfac_pos] at h3
  have hx_pow : x ^ M = c ^ (M : ℝ) * (Real.log (N : ℝ)) ^ ((M : ℝ) / 2) := by
    rw [← Real.rpow_natCast x M, Real.mul_rpow hc.le (Real.rpow_nonneg hlogN_pos.le _),
      ← Real.rpow_mul hlogN_pos.le]
    congr 2; ring
  have h1plus : 1 + Real.log (N : ℝ) ≤ (1 / Real.log 2 + 1) * Real.log (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log (N : ℝ) := by
      rw [one_div, inv_mul_eq_div, one_le_div hlog2_pos]; exact hlogN_ge
    linarith
  have h1plus3 : (1 + Real.log (N : ℝ)) ^ 3 ≤ K_fac * (Real.log (N : ℝ)) ^ 3 := by
    dsimp only [K_fac]
    calc (1 + Real.log (N : ℝ)) ^ 3
        ≤ ((1 / Real.log 2 + 1) * Real.log (N : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (by linarith) h1plus 3
      _ = (1 / Real.log 2 + 1) ^ 3 * (Real.log (N : ℝ)) ^ 3 := by ring
  have hexp_nonpos : E + 3 - (M : ℝ) / 2 ≤ 0 := by linarith
  have hrpow_cmp : (Real.log (N : ℝ)) ^ (E + 3 - (M : ℝ) / 2) ≤
      (Real.log 2) ^ (E + 3 - (M : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos hlog2_pos hlogN_ge hexp_nonpos
  have hlog_neg_M : (Real.log (N : ℝ)) ^ (-(M : ℝ) / 2) ≤
      (Real.log 2) ^ (E + 3 - (M : ℝ) / 2) * (Real.log (N : ℝ)) ^ (-E) / (Real.log (N : ℝ)) ^ 3 := by
    rw [le_div_iff₀ (pow_pos hlogN_pos 3)]
    have hlhs : (Real.log (N : ℝ)) ^ (-(M : ℝ) / 2) * (Real.log (N : ℝ)) ^ 3 =
        (Real.log (N : ℝ)) ^ (E + 3 - (M : ℝ) / 2) * (Real.log (N : ℝ)) ^ (-E) := by
      rw [← Real.rpow_natCast (Real.log (N : ℝ)) 3, ← Real.rpow_add hlogN_pos,
        ← Real.rpow_add hlogN_pos]
      congr 1; push_cast; ring
    rw [hlhs]
    exact mul_le_mul_of_nonneg_right hrpow_cmp (Real.rpow_nonneg hlogN_pos.le _)
  have hdiv_xM : (M.factorial : ℝ) / x ^ M =
      (M.factorial : ℝ) * c ^ (-(M : ℝ)) * (Real.log (N : ℝ)) ^ (-(M : ℝ) / 2) := by
    rw [hx_pow, div_eq_mul_inv, mul_inv, Real.rpow_neg hc.le,
      ← Real.rpow_neg hlogN_pos.le]
    have hneg : -((M : ℝ) / 2) = -(M : ℝ) / 2 := by ring
    rw [hneg]; ring
  have hden_pos : 0 < 4 * (1 + Real.log (N : ℝ)) ^ 3 := by positivity
  rw [le_div_iff₀ hden_pos]
  calc Real.exp (-c * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2)) * (4 * (1 + Real.log (N : ℝ)) ^ 3)
      = Real.exp (-x) * (4 * (1 + Real.log (N : ℝ)) ^ 3) := by
        dsimp only [x]; congr 2; ring
    _ ≤ ((M.factorial : ℝ) / x ^ M) * (4 * (1 + Real.log (N : ℝ)) ^ 3) :=
        mul_le_mul_of_nonneg_right hexp_neg hden_pos.le
    _ ≤ ((M.factorial : ℝ) * c ^ (-(M : ℝ)) * (Real.log (N : ℝ)) ^ (-(M : ℝ) / 2)) *
        (4 * (K_fac * (Real.log (N : ℝ)) ^ 3)) := by
        rw [hdiv_xM]
        exact mul_le_mul_of_nonneg_left (by linarith [h1plus3]) (by positivity)
    _ ≤ ((M.factorial : ℝ) * c ^ (-(M : ℝ)) *
          ((Real.log 2) ^ (E + 3 - (M : ℝ) / 2) * (Real.log (N : ℝ)) ^ (-E) /
            (Real.log (N : ℝ)) ^ 3)) *
        (4 * (K_fac * (Real.log (N : ℝ)) ^ 3)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog_neg_M (by positivity)) (by positivity)
    _ = C * (Real.log (N : ℝ)) ^ (-E) := by
        dsimp only [C]
        have h3ne : (Real.log (N : ℝ)) ^ 3 ≠ 0 := (pow_pos hlogN_pos 3).ne'
        field_simp [h3ne]

private lemma log_rpow_div_rpow_le (B α : ℝ) (hB : 0 ≤ B) (hα : 0 < α) :
    ∃ C > 0, ∀ N : ℕ, 2 ≤ N → (Real.log (N : ℝ)) ^ B ≤ C * (N : ℝ) ^ α := by
  set k : ℕ := Nat.ceil B
  have hk_ge : B ≤ (k : ℝ) := Nat.le_ceil B
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hk0 : k = 0
  · have hB0 : B = 0 := by
      have : (k : ℝ) = 0 := by exact_mod_cast hk0
      linarith
    refine ⟨1, one_pos, fun N hN => ?_⟩
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    rw [hB0, Real.rpow_zero, one_mul]
    exact Real.one_le_rpow hN1 hα.le
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hk0)
    set ε : ℝ := α / (k : ℝ)
    have hε_pos : 0 < ε := div_pos hα hk_pos
    set C : ℝ := (Real.log 2) ^ (B - (k : ℝ)) * (1 / ε) ^ k
    have hC_pos : 0 < C := by dsimp only [C]; positivity
    refine ⟨C, hC_pos, fun N hN => ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlogN_ge : Real.log 2 ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hlog2_pos hlogN_ge
    have hlog_le : Real.log (N : ℝ) ≤ (1 / ε) * (N : ℝ) ^ ε := by
      have h1 : Real.log ((N : ℝ) ^ ε) ≤ (N : ℝ) ^ ε - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos _)
      rw [Real.log_rpow hN_pos] at h1
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hε_pos]
      linarith
    have hpow_le : (Real.log (N : ℝ)) ^ k ≤ (1 / ε) ^ k * (N : ℝ) ^ α := by
      calc (Real.log (N : ℝ)) ^ k
          ≤ ((1 / ε) * (N : ℝ) ^ ε) ^ k := pow_le_pow_left₀ hlogN_pos.le hlog_le k
        _ = (1 / ε) ^ k * ((N : ℝ) ^ ε) ^ k := by ring
        _ = (1 / ε) ^ k * (N : ℝ) ^ α := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ ε) k, ← Real.rpow_mul hN_pos.le]
            congr 2; dsimp only [ε]; field_simp [hk_pos.ne']
    have hshift : (Real.log (N : ℝ)) ^ (B - (k : ℝ)) ≤ (Real.log 2) ^ (B - (k : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hlog2_pos hlogN_ge (by linarith)
    calc (Real.log (N : ℝ)) ^ B
        = (Real.log (N : ℝ)) ^ (B - (k : ℝ)) * (Real.log (N : ℝ)) ^ k := by
          rw [← Real.rpow_natCast (Real.log (N : ℝ)) k, ← Real.rpow_add hlogN_pos]
          congr 1; ring
      _ ≤ (Real.log 2) ^ (B - (k : ℝ)) * ((1 / ε) ^ k * (N : ℝ) ^ α) :=
          mul_le_mul hshift hpow_le (pow_nonneg hlogN_pos.le k) (by positivity)
      _ = C * (N : ℝ) ^ α := by dsimp only [C]; ring

/-- **Unconditional Regime-2 Decay Theorem (`non_W_smooth_hits_decay`)** (Q11904):
Discharges the `hns_hits` field of `Q11797LowHeightInputs` unconditionally for ALL `N ≥ 2`
and ALL `h` admitting a reduced non-`(b*r)`-smooth polylog rational approximation `a₀ / r₀`. -/
theorem non_W_smooth_hits_decay {b r : ℕ} {B_r0 B_beta C_r0 C_beta : ℝ}
    (hb : 2 ≤ b) (hr : 1 ≤ r) (hBr0 : 0 ≤ B_r0) (hBbeta : 0 ≤ B_beta)
    (hCr0 : 0 < C_r0) (hCbeta : 0 < C_beta) (E : ℝ) :
    ∃ C_ns > 0, ∀ N : ℕ, 2 ≤ N →
      let L := Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ))
      let P := b ^ L
      ∀ h : ℕ,
        (∃ (a₀ : ℤ) (r₀ : ℕ),
          1 ≤ r₀ ∧ ¬ isWSmooth (b * r) r₀ ∧ Nat.Coprime a₀.natAbs r₀ ∧
          (r₀ : ℝ) ≤ C_r0 * (Real.log (N : ℝ)) ^ B_r0 ∧
          |(h : ℝ) / (P : ℝ) - (a₀ : ℝ) / (r₀ : ℝ)| ≤
            C_beta * (Real.log (N : ℝ)) ^ B_beta / (N : ℝ)) →
        Real.exp (-(((Finset.range L).filter (fun m =>
          3 / (8 * (b : ℝ)) ≤ dnint ((r : ℝ) * (h : ℝ) / ((b ^ (m + 1) : ℕ) : ℝ)))).card : ℝ) /
          (2000 * (r : ℝ) ^ 2)) ≤
        C_ns * (Real.log (N : ℝ)) ^ (-E) / (4 * (1 + Real.log (N : ℝ)) ^ 3) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  -- Upper bound on window width w = Nat.log b r₀ + 2 ≤ C_w * (log N)^(1/2) for all N ≥ 2
  set C_w : ℝ := (max 0 (Real.log C_r0) / Real.log (b : ℝ) + 2) / (Real.log 2) ^ ((1 : ℝ) / 2) +
    2 * B_r0 / Real.log (b : ℝ)
  have hCw_pos : 0 < C_w := by
    dsimp only [C_w]
    have h1 : 0 < (max 0 (Real.log C_r0) / Real.log (b : ℝ) + 2) / (Real.log 2) ^ ((1 : ℝ) / 2) := by
      have hm : 0 ≤ max 0 (Real.log C_r0) := le_max_left _ _
      positivity
    have h2 : 0 ≤ 2 * B_r0 / Real.log (b : ℝ) := by positivity
    linarith
  -- Effective stretched-exponential constant c_eff > 0
  set c_eff : ℝ := (1 / (8 * Real.log (b : ℝ) * C_w)) / (2000 * (r : ℝ) ^ 2)
  have hceff_pos : 0 < c_eff := by dsimp only [c_eff]; positivity
  obtain ⟨C_asymp, hCasymp_pos, hCasymp⟩ := exp_neg_sqrt_beats_log_pow hceff_pos E
  -- Threshold N₁ for (log N)^B_beta ≤ C_bd * N^(1/4) so that 8*b*r*C_beta*(log N)^B_beta ≤ N^(1/2)
  obtain ⟨C_bd, hCbd_pos, hCbd⟩ := log_rpow_div_rpow_le B_beta (1 / 4) hBbeta (by norm_num)
  set T₁ : ℝ := (8 * (b : ℝ) * (r : ℝ) * C_beta * C_bd) ^ 4
  set T₂ : ℝ := Real.exp (max (4 * Real.log (b : ℝ)) ((8 * Real.log (b : ℝ) * C_w) ^ 2))
  set N_thr : ℕ := max 2 (Nat.ceil (max T₁ T₂))
  have hNthr_ge2 : 2 ≤ N_thr := le_max_left _ _
  have hlog_Nthr_pos : 0 < Real.log (N_thr : ℝ) :=
    lt_of_lt_of_le hlog2_pos (Real.log_le_log (by norm_num) (by exact_mod_cast hNthr_ge2))
  -- Small-N constant covering 2 ≤ N ≤ N_thr
  set C_small : ℝ := 4 * (1 + Real.log (N_thr : ℝ)) ^ 3 *
    max ((Real.log 2) ^ E) ((Real.log (N_thr : ℝ)) ^ E)
  have hCsmall_pos : 0 < C_small := by
    dsimp only [C_small]
    have h1 : 0 < (Real.log 2) ^ E := Real.rpow_pos_of_pos hlog2_pos _
    have h2 : 0 < max ((Real.log 2) ^ E) ((Real.log (N_thr : ℝ)) ^ E) := lt_of_lt_of_le h1 (le_max_left _ _)
    positivity
  refine ⟨max C_asymp C_small, lt_of_lt_of_le hCasymp_pos (le_max_left _ _), fun N hN => ?_⟩
  intro L P h ⟨a₀, r₀, hr₀, hns, hcop, hr₀_le, hβ_le⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_ge : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hlog2_pos hlogN_ge
  have hden_pos : 0 < 4 * (1 + Real.log (N : ℝ)) ^ 3 := by positivity
  by_cases hlarge : N_thr ≤ N
  · -- Large N ≥ N_thr: apply non_W_smooth_many_hits on the upper half of digits
    have hN_ge_T1 : T₁ ≤ (N : ℝ) := by
      have h1 : (Nat.ceil (max T₁ T₂) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast le_trans (le_max_right 2 _) hlarge
      exact le_trans (le_max_left T₁ T₂) (le_trans (Nat.le_ceil _) h1)
    have hN_ge_T2 : T₂ ≤ (N : ℝ) := by
      have h1 : (Nat.ceil (max T₁ T₂) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast le_trans (le_max_right 2 _) hlarge
      exact le_trans (le_max_right T₁ T₂) (le_trans (Nat.le_ceil _) h1)
    have hlogN_ge_max : max (4 * Real.log (b : ℝ)) ((8 * Real.log (b : ℝ) * C_w) ^ 2) ≤
        Real.log (N : ℝ) := by
      have h1 := Real.log_le_log (Real.exp_pos _) hN_ge_T2
      rwa [Real.log_exp] at h1
    have hlogN_ge_4logb : 4 * Real.log (b : ℝ) ≤ Real.log (N : ℝ) :=
      le_trans (le_max_left _ _) hlogN_ge_max
    have hlogN_ge_sq : (8 * Real.log (b : ℝ) * C_w) ^ 2 ≤ Real.log (N : ℝ) :=
      le_trans (le_max_right _ _) hlogN_ge_max
    -- Window width bound: (w : ℝ) ≤ C_w * (log N)^(1/2)
    set w : ℕ := Nat.log b r₀ + 2
    have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
    have hw_le : (w : ℝ) ≤ C_w * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2) := by
      have hnatlog : (Nat.log b r₀ : ℝ) ≤ Real.log (r₀ : ℝ) / Real.log (b : ℝ) := by
        rw [le_div_iff₀ hlogb_pos]
        have hpow : b ^ (Nat.log b r₀) ≤ r₀ := Nat.pow_log_le_self b (by omega)
        have hpow_r : ((b : ℝ) ^ (Nat.log b r₀)) ≤ (r₀ : ℝ) := by exact_mod_cast hpow
        have hlog_pow := Real.log_le_log (pow_pos hb_pos _) hpow_r
        rwa [Real.log_pow] at hlog_pow
      have hlogr0 : Real.log (r₀ : ℝ) ≤ max 0 (Real.log C_r0) + B_r0 * (2 * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2)) := by
        have hr0_pos : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast hr₀
        have h1 := Real.log_le_log hr0_pos hr₀_le
        rw [Real.log_mul hCr0.ne' (Real.rpow_pos_of_pos hlogN_pos _).ne',
          Real.log_rpow hlogN_pos] at h1
        have h2 := log_le_two_sqrt hlogN_pos
        have h3 : Real.log C_r0 ≤ max 0 (Real.log C_r0) := le_max_right _ _
        nlinarith
      have hsqrt_ge : (Real.log 2) ^ ((1 : ℝ) / 2) ≤ (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow hlog2_pos.le hlogN_ge (by norm_num)
      have h1_le : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2) / (Real.log 2) ^ ((1 : ℝ) / 2) := by
        rw [one_le_div (Real.rpow_pos_of_pos hlog2_pos _)]; exact hsqrt_ge
      have hw_cast : (w : ℝ) = (Nat.log b r₀ : ℝ) + 2 := by dsimp only [w]; push_cast; ring
      rw [hw_cast]
      have hstep : (Nat.log b r₀ : ℝ) + 2 ≤
          (max 0 (Real.log C_r0) / Real.log (b : ℝ) + 2) * 1 +
          (2 * B_r0 / Real.log (b : ℝ)) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2) := by
        have hdiv : Real.log (r₀ : ℝ) / Real.log (b : ℝ) ≤
            max 0 (Real.log C_r0) / Real.log (b : ℝ) +
            (2 * B_r0 / Real.log (b : ℝ)) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2) := by
          rw [div_le_iff₀ hlogb_pos]
          have : (max 0 (Real.log C_r0) / Real.log (b : ℝ) +
              2 * B_r0 / Real.log (b : ℝ) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2)) *
              Real.log (b : ℝ) =
              max 0 (Real.log C_r0) + B_r0 * (2 * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2)) := by
            field_simp [hlogb_pos.ne']
          linarith
        linarith
      have hnn : 0 ≤ max 0 (Real.log C_r0) / Real.log (b : ℝ) + 2 := by
        have : 0 ≤ max 0 (Real.log C_r0) := le_max_left _ _
        positivity
      calc (Nat.log b r₀ : ℝ) + 2
          ≤ (max 0 (Real.log C_r0) / Real.log (b : ℝ) + 2) *
              ((Real.log (N : ℝ)) ^ ((1 : ℝ) / 2) / (Real.log 2) ^ ((1 : ℝ) / 2)) +
            (2 * B_r0 / Real.log (b : ℝ)) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2) := by
            nlinarith
        _ = C_w * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2) := by dsimp only [C_w]; ring
    -- Choose upper half of digits: L_avail = ⌊log N / (2 log b)⌋, m_cut = L - L_avail
    set L_avail : ℕ := Nat.floor (Real.log (N : ℝ) / (2 * Real.log (b : ℝ)))
    have hL_avail_le_L : L_avail ≤ L := by
      have h1 : (L_avail : ℝ) ≤ Real.log (N : ℝ) / (2 * Real.log (b : ℝ)) :=
        Nat.floor_le (by positivity)
      have h2 : Real.log (N : ℝ) / (2 * Real.log (b : ℝ)) ≤ Real.log (N : ℝ) / Real.log (b : ℝ) := by
        apply div_le_div_of_nonneg_left hlogN_pos.le hlogb_pos (by linarith)
      have h3 : Real.log (N : ℝ) / Real.log (b : ℝ) ≤ (L : ℝ) := Nat.le_ceil _
      exact_mod_cast le_trans h1 (le_trans h2 h3)
    set m_cut : ℕ := L - L_avail
    have hmcut_le : m_cut ≤ L := Nat.sub_le L L_avail
    have hL_sub_mcut : L - m_cut = L_avail := by omega
    -- Verify β bound on [m_cut, L)
    have hβ_win : ∀ m ∈ Finset.Ico m_cut L,
        (r : ℝ) * ((b ^ (L - 1 - m) : ℕ) : ℝ) *
          |(h : ℝ) / ((b ^ L : ℕ) : ℝ) - (a₀ : ℝ) / (r₀ : ℝ)| ≤ 1 / (8 * (b : ℝ)) := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      have hexp_le : ((L - 1 - m : ℕ) : ℝ) ≤ Real.log (N : ℝ) / (2 * Real.log (b : ℝ)) := by
        have h1 : L - 1 - m ≤ L_avail := by omega
        exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by positivity))
      have hbpow_le : ((b ^ (L - 1 - m) : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
        have h1 : Real.log (((b ^ (L - 1 - m) : ℕ) : ℝ)) ≤ Real.log ((N : ℝ) ^ ((1 : ℝ) / 2)) := by
          rw [Nat.cast_pow, Real.log_pow, Real.log_rpow hN_pos]
          have h2 := mul_le_mul_of_nonneg_right hexp_le hlogb_pos.le
          have h3 : Real.log (N : ℝ) / (2 * Real.log (b : ℝ)) * Real.log (b : ℝ) =
              1 / 2 * Real.log (N : ℝ) := by field_simp [hlogb_pos.ne']
          linarith
        exact (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hN_pos _)).mp h1
      have hN_quarter : 8 * (b : ℝ) * (r : ℝ) * C_beta * C_bd ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
        have h1 : (8 * (b : ℝ) * (r : ℝ) * C_beta * C_bd) ^ (4 : ℝ) ≤ (N : ℝ) := by
          simpa [T₁] using hN_ge_T1
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_mul (by positivity)] at h2
        simpa using h2
      have hlogB_le : (Real.log (N : ℝ)) ^ B_beta ≤ C_bd * (N : ℝ) ^ ((1 : ℝ) / 4) := hCbd N hN
      have hprod_le : (r : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) *
          (C_beta * (Real.log (N : ℝ)) ^ B_beta / (N : ℝ)) ≤ 1 / (8 * (b : ℝ)) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (b : ℝ))]
        have hN_split : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) =
            (N : ℝ) := by
          rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
          norm_num
        have hnum : (r : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) * (C_beta * (Real.log (N : ℝ)) ^ B_beta) *
            (8 * (b : ℝ)) ≤ (N : ℝ) := by
          calc (r : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) * (C_beta * (Real.log (N : ℝ)) ^ B_beta) *
                (8 * (b : ℝ))
              ≤ (r : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) *
                (C_beta * (C_bd * (N : ℝ) ^ ((1 : ℝ) / 4))) * (8 * (b : ℝ)) := by
                have hnn : 0 ≤ (r : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) * C_beta * (8 * (b : ℝ)) := by
                  positivity
                nlinarith
            _ = (8 * (b : ℝ) * (r : ℝ) * C_beta * C_bd) *
                ((N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 4)) := by ring
            _ ≤ (N : ℝ) ^ ((1 : ℝ) / 4) *
                ((N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 4)) := by
                exact mul_le_mul_of_nonneg_right hN_quarter (by positivity)
            _ = (N : ℝ) := by linarith [hN_split]
        have hrew : (r : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) *
            (C_beta * (Real.log (N : ℝ)) ^ B_beta / (N : ℝ)) * (8 * (b : ℝ)) =
            ((r : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) * (C_beta * (Real.log (N : ℝ)) ^ B_beta) *
              (8 * (b : ℝ))) / (N : ℝ) := by ring
        rw [hrew, div_le_one hN_pos]
        exact hnum
      calc (r : ℝ) * ((b ^ (L - 1 - m) : ℕ) : ℝ) *
            |(h : ℝ) / ((b ^ L : ℕ) : ℝ) - (a₀ : ℝ) / (r₀ : ℝ)|
          ≤ (r : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) *
            (C_beta * (Real.log (N : ℝ)) ^ B_beta / (N : ℝ)) := by
            have h1 : (r : ℝ) * ((b ^ (L - 1 - m) : ℕ) : ℝ) ≤ (r : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left hbpow_le hr_pos.le
            exact mul_le_mul h1 hβ_le (abs_nonneg _) (by positivity)
        _ ≤ 1 / (8 * (b : ℝ)) := hprod_le
    -- Apply non_W_smooth_many_hits
    have hhits_nat := non_W_smooth_many_hits hb hr hr₀ hns hcop hmcut_le hβ_win
    rw [hL_sub_mcut] at hhits_nat
    -- Lower bound (L_avail / w : ℕ) ≥ (1 / (8 * log b * C_w)) * (log N)^(1/2)
    have hLav_ge : Real.log (N : ℝ) / (4 * Real.log (b : ℝ)) ≤ (L_avail : ℝ) := by
      have h1 : Real.log (N : ℝ) / (2 * Real.log (b : ℝ)) - 1 < (L_avail : ℝ) :=
        Nat.sub_one_lt_floor _
      have h2 : (1 : ℝ) ≤ Real.log (N : ℝ) / (4 * Real.log (b : ℝ)) := by
        rw [one_le_div (by positivity)]; exact hlogN_ge_4logb
      have h3 : Real.log (N : ℝ) / (2 * Real.log (b : ℝ)) =
          2 * (Real.log (N : ℝ) / (4 * Real.log (b : ℝ))) := by ring
      linarith
    have hratio_ge : (1 / (4 * Real.log (b : ℝ) * C_w)) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2) ≤
        (L_avail : ℝ) / (w : ℝ) := by
      have hsq : (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2) =
          Real.log (N : ℝ) := by
        rw [← Real.rpow_add hlogN_pos]; norm_num
      rw [le_div_iff₀ hw_pos]
      calc (1 / (4 * Real.log (b : ℝ) * C_w)) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2) * (w : ℝ)
          ≤ (1 / (4 * Real.log (b : ℝ) * C_w)) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2) *
            (C_w * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hw_le (by positivity)
        _ = ((Real.log (N : ℝ)) ^ ((1 : ℝ) / 2) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2)) /
            (4 * Real.log (b : ℝ)) := by
            field_simp [hlogb_pos.ne', hCw_pos.ne']
        _ = Real.log (N : ℝ) / (4 * Real.log (b : ℝ)) := by rw [hsq]
        _ ≤ (L_avail : ℝ) := hLav_ge
    have hsqrt_ge_thr : 8 * Real.log (b : ℝ) * C_w ≤ (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2) := by
      have h1 : (8 * Real.log (b : ℝ) * C_w) ^ (2 : ℝ) ≤ Real.log (N : ℝ) := by
        simpa using hlogN_ge_sq
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_mul (by positivity)] at h2
      simpa using h2
    have hdiv_ge : (1 / (8 * Real.log (b : ℝ) * C_w)) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2) ≤
        ((L_avail / w : ℕ) : ℝ) := by
      have hnat_div : (L_avail : ℝ) / (w : ℝ) - 1 ≤ ((L_avail / w : ℕ) : ℝ) := by
        have hrem : L_avail < (L_avail / w + 1) * w := by
          have := Nat.lt_div_mul_add (a := L_avail) (show 0 < w by omega)
          linarith
        have hrem_r : (L_avail : ℝ) < (((L_avail / w : ℕ) : ℝ) + 1) * (w : ℝ) := by
          exact_mod_cast hrem
        have hdiv_lt : (L_avail : ℝ) / (w : ℝ) < ((L_avail / w : ℕ) : ℝ) + 1 :=
          (div_lt_iff₀ hw_pos).mpr hrem_r
        linarith
      have h1_le_half : (1 : ℝ) ≤
          (1 / (8 * Real.log (b : ℝ) * C_w)) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2) := by
        rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]
        exact hsqrt_ge_thr
      have h2x : (1 / (4 * Real.log (b : ℝ) * C_w)) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2) =
          2 * ((1 / (8 * Real.log (b : ℝ) * C_w)) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2)) := by ring
      linarith
    have hhits_r : (1 / (8 * Real.log (b : ℝ) * C_w)) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2) ≤
        (((Finset.range L).filter (fun m =>
          3 / (8 * (b : ℝ)) ≤ dnint ((r : ℝ) * (h : ℝ) / ((b ^ (m + 1) : ℕ) : ℝ)))).card : ℝ) :=
      le_trans hdiv_ge (by exact_mod_cast hhits_nat)
    have hexp_le : Real.exp (-(((Finset.range L).filter (fun m =>
        3 / (8 * (b : ℝ)) ≤ dnint ((r : ℝ) * (h : ℝ) / ((b ^ (m + 1) : ℕ) : ℝ)))).card : ℝ) /
        (2000 * (r : ℝ) ^ 2)) ≤
        Real.exp (-c_eff * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2)) := by
      apply Real.exp_le_exp.mpr
      dsimp only [c_eff]
      have hdiv := div_le_div_of_nonneg_right hhits_r (by positivity : (0 : ℝ) ≤ 2000 * (r : ℝ) ^ 2)
      rw [neg_div]
      linarith [show -(1 / (8 * Real.log (b : ℝ) * C_w) / (2000 * (r : ℝ) ^ 2)) *
          (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2) =
          -(1 / (8 * Real.log (b : ℝ) * C_w) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2) /
          (2000 * (r : ℝ) ^ 2)) by ring]
    calc Real.exp (-(((Finset.range L).filter (fun m =>
          3 / (8 * (b : ℝ)) ≤ dnint ((r : ℝ) * (h : ℝ) / ((b ^ (m + 1) : ℕ) : ℝ)))).card : ℝ) /
          (2000 * (r : ℝ) ^ 2))
        ≤ Real.exp (-c_eff * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2)) := hexp_le
      _ ≤ C_asymp * (Real.log (N : ℝ)) ^ (-E) / (4 * (1 + Real.log (N : ℝ)) ^ 3) := hCasymp N hN
      _ ≤ max C_asymp C_small * (Real.log (N : ℝ)) ^ (-E) / (4 * (1 + Real.log (N : ℝ)) ^ 3) := by
          apply div_le_div_of_nonneg_right _ hden_pos.le
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hlogN_pos.le _)
  · -- Small N < N_thr: trivial exp ≤ 1 bound absorbed into C_small
    have hN_le_thr : N ≤ N_thr := by omega
    have hlogN_le_thr : Real.log (N : ℝ) ≤ Real.log (N_thr : ℝ) :=
      Real.log_le_log hN_pos (by exact_mod_cast hN_le_thr)
    have hexp_le1 : Real.exp (-(((Finset.range L).filter (fun m =>
        3 / (8 * (b : ℝ)) ≤ dnint ((r : ℝ) * (h : ℝ) / ((b ^ (m + 1) : ℕ) : ℝ)))).card : ℝ) /
        (2000 * (r : ℝ) ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        rw [neg_div]
        have hnn : (0 : ℝ) ≤ (((Finset.range L).filter (fun m =>
            3 / (8 * (b : ℝ)) ≤ dnint ((r : ℝ) * (h : ℝ) / ((b ^ (m + 1) : ℕ) : ℝ)))).card : ℝ) /
            (2000 * (r : ℝ) ^ 2) := by positivity
        linarith)
    have hlogE_le : (Real.log (N : ℝ)) ^ E ≤ max ((Real.log 2) ^ E) ((Real.log (N_thr : ℝ)) ^ E) := by
      by_cases hE : 0 ≤ E
      · exact le_trans (Real.rpow_le_rpow hlogN_pos.le hlogN_le_thr hE) (le_max_right _ _)
      · exact le_trans (Real.rpow_le_rpow_of_nonpos hlog2_pos hlogN_ge (by linarith)) (le_max_left _ _)
    have hden_le : 4 * (1 + Real.log (N : ℝ)) ^ 3 ≤ 4 * (1 + Real.log (N_thr : ℝ)) ^ 3 := by
      have h1 : (1 + Real.log (N : ℝ)) ^ 3 ≤ (1 + Real.log (N_thr : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 3
      linarith
    have h1_le_rhs : (1 : ℝ) ≤ C_small * (Real.log (N : ℝ)) ^ (-E) / (4 * (1 + Real.log (N : ℝ)) ^ 3) := by
      rw [one_le_div hden_pos]
      have hmul : (Real.log (N : ℝ)) ^ E * (Real.log (N : ℝ)) ^ (-E) = 1 := by
        rw [← Real.rpow_add hlogN_pos]; simp
      calc 4 * (1 + Real.log (N : ℝ)) ^ 3
          = (4 * (1 + Real.log (N : ℝ)) ^ 3 * (Real.log (N : ℝ)) ^ E) *
            (Real.log (N : ℝ)) ^ (-E) := by
            rw [mul_assoc, hmul, mul_one]
        _ ≤ C_small * (Real.log (N : ℝ)) ^ (-E) := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hlogN_pos.le _)
            dsimp only [C_small]
            exact mul_le_mul hden_le hlogE_le (Real.rpow_nonneg hlogN_pos.le _) (by positivity)
    exact le_trans hexp_le1 (le_trans h1_le_rhs (by
      apply div_le_div_of_nonneg_right _ hden_pos.le
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hlogN_pos.le _)))

/-- **Unconditional Polylog Diophantine Cardinality Bound (`card_diophantine_polylog`)** (Q11904):
Packages `card_H_smooth_le` into the exact polylog cardinality bound
`H.card ≤ C_card * (log N)^(2 * B_r0 + B_beta)` for both `H_smooth` and `H_nonsmooth`. -/
theorem card_diophantine_polylog {b : ℕ} {B_r0 B_beta C_r0 C_beta : ℝ}
    (hb : 2 ≤ b) (hBr0 : 0 ≤ B_r0) (hBbeta : 0 ≤ B_beta)
    (hCr0 : 0 < C_r0) (hCbeta : 0 < C_beta) :
    ∃ C_card > 0, ∀ N : ℕ, 2 ≤ N →
      let L := Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ))
      let P := b ^ L
      ∀ H : Finset ℕ, H ⊆ Finset.range P →
        (∀ h ∈ H, ∃ (a₀ : ℤ) (r₀ : ℕ), 1 ≤ r₀ ∧
          (r₀ : ℝ) ≤ C_r0 * (Real.log (N : ℝ)) ^ B_r0 ∧
          |(h : ℝ) / (P : ℝ) - (a₀ : ℝ) / (r₀ : ℝ)| ≤
            C_beta * (Real.log (N : ℝ)) ^ B_beta / (N : ℝ)) →
        (H.card : ℝ) ≤ C_card * (Real.log (N : ℝ)) ^ (2 * B_r0 + B_beta) := by
  obtain ⟨C_Δ, hCΔ_pos, hCΔ⟩ := log_rpow_div_rpow_le B_beta 1 hBbeta one_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  set K_r0 : ℝ := 2 * C_r0 * (1 + C_beta * C_Δ) + (Real.log 2) ^ (-B_r0)
  set K_beta : ℝ := 2 * (b : ℝ) * C_beta + 3 * (Real.log 2) ^ (-B_beta)
  set C_card : ℝ := C_r0 * K_r0 * K_beta
  have hCcard_pos : 0 < C_card := by dsimp only [C_card, K_r0, K_beta]; positivity
  refine ⟨C_card, hCcard_pos, fun N hN => ?_⟩
  intro L P H hsub happrox
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_ge : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hlog2_pos hlogN_ge
  have hP_pos : 1 ≤ P := Nat.one_le_pow L b (by omega)
  set R₀ : ℝ := C_r0 * (Real.log (N : ℝ)) ^ B_r0
  set Δ : ℝ := C_beta * (Real.log (N : ℝ)) ^ B_beta / (N : ℝ)
  have hR₀_nn : 0 ≤ R₀ := by dsimp only [R₀]; positivity
  have hΔ_nn : 0 ≤ Δ := by dsimp only [Δ]; positivity
  have hcard_nat := card_H_smooth_le hP_pos hR₀_nn hΔ_nn H hsub happrox
  have hcard_r : (H.card : ℝ) ≤
      ((Nat.floor R₀ : ℕ) : ℝ) * (2 * ((Nat.floor (R₀ * (1 + Δ)) : ℕ) : ℝ) + 1) *
        (2 * (((Nat.floor ((P : ℝ) * Δ) : ℕ) : ℝ) + 1) + 1) := by
    exact_mod_cast hcard_nat
  -- Bound P ≤ b * N
  have hP_le : (P : ℝ) ≤ (b : ℝ) * (N : ℝ) := by
    have hL_lt : (L : ℝ) < Real.log (N : ℝ) / Real.log (b : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hlogP : Real.log ((P : ℝ)) ≤ Real.log ((b : ℝ) * (N : ℝ)) := by
      dsimp only [P]
      rw [Nat.cast_pow, Real.log_pow, Real.log_mul hb_pos.ne' hN_pos.ne']
      have h1 := mul_le_mul_of_nonneg_right hL_lt.le hlogb_pos.le
      have h2 : (Real.log (N : ℝ) / Real.log (b : ℝ) + 1) * Real.log (b : ℝ) =
          Real.log (N : ℝ) + Real.log (b : ℝ) := by field_simp [hlogb_pos.ne']
      linarith
    exact (Real.log_le_log_iff (by exact_mod_cast hP_pos) (by positivity)).mp hlogP
  have hΔ_le : Δ ≤ C_beta * C_Δ := by
    dsimp only [Δ]
    have h1 : (Real.log (N : ℝ)) ^ B_beta ≤ C_Δ * (N : ℝ) := by
      simpa using hCΔ N hN
    rw [div_le_iff₀ hN_pos]
    nlinarith
  have h1_le_Br0 : (1 : ℝ) ≤ (Real.log 2) ^ (-B_r0) * (Real.log (N : ℝ)) ^ B_r0 := by
    have h1 : (Real.log 2) ^ B_r0 ≤ (Real.log (N : ℝ)) ^ B_r0 :=
      Real.rpow_le_rpow hlog2_pos.le hlogN_ge hBr0
    have h2 : (Real.log 2) ^ (-B_r0) * (Real.log 2) ^ B_r0 = 1 := by
      rw [← Real.rpow_add hlog2_pos]; simp
    nlinarith [Real.rpow_pos_of_pos hlog2_pos (-B_r0)]
  have h1_le_Bbeta : (1 : ℝ) ≤ (Real.log 2) ^ (-B_beta) * (Real.log (N : ℝ)) ^ B_beta := by
    have h1 : (Real.log 2) ^ B_beta ≤ (Real.log (N : ℝ)) ^ B_beta :=
      Real.rpow_le_rpow hlog2_pos.le hlogN_ge hBbeta
    have h2 : (Real.log 2) ^ (-B_beta) * (Real.log 2) ^ B_beta = 1 := by
      rw [← Real.rpow_add hlog2_pos]; simp
    nlinarith [Real.rpow_pos_of_pos hlog2_pos (-B_beta)]
  have hf1 : ((Nat.floor R₀ : ℕ) : ℝ) ≤ C_r0 * (Real.log (N : ℝ)) ^ B_r0 :=
    Nat.floor_le hR₀_nn
  have hf2 : 2 * ((Nat.floor (R₀ * (1 + Δ)) : ℕ) : ℝ) + 1 ≤
      K_r0 * (Real.log (N : ℝ)) ^ B_r0 := by
    have hfl : ((Nat.floor (R₀ * (1 + Δ)) : ℕ) : ℝ) ≤ R₀ * (1 + Δ) :=
      Nat.floor_le (by positivity)
    have hRΔ : R₀ * (1 + Δ) ≤ C_r0 * (1 + C_beta * C_Δ) * (Real.log (N : ℝ)) ^ B_r0 := by
      dsimp only [R₀]
      have h1 : 1 + Δ ≤ 1 + C_beta * C_Δ := by linarith
      nlinarith [Real.rpow_nonneg hlogN_pos.le B_r0]
    dsimp only [K_r0]
    linarith
  have hf3 : 2 * (((Nat.floor ((P : ℝ) * Δ) : ℕ) : ℝ) + 1) + 1 ≤
      K_beta * (Real.log (N : ℝ)) ^ B_beta := by
    have hfl : ((Nat.floor ((P : ℝ) * Δ) : ℕ) : ℝ) ≤ (P : ℝ) * Δ :=
      Nat.floor_le (by positivity)
    have hPΔ : (P : ℝ) * Δ ≤ (b : ℝ) * C_beta * (Real.log (N : ℝ)) ^ B_beta := by
      calc (P : ℝ) * Δ
          ≤ ((b : ℝ) * (N : ℝ)) * (C_beta * (Real.log (N : ℝ)) ^ B_beta / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hP_le hΔ_nn
        _ = (b : ℝ) * C_beta * (Real.log (N : ℝ)) ^ B_beta := by
            field_simp [hN_pos.ne']
    dsimp only [K_beta]
    linarith
  have hpow_combine : (Real.log (N : ℝ)) ^ B_r0 * (Real.log (N : ℝ)) ^ B_r0 *
      (Real.log (N : ℝ)) ^ B_beta = (Real.log (N : ℝ)) ^ (2 * B_r0 + B_beta) := by
    rw [← Real.rpow_add hlogN_pos, ← Real.rpow_add hlogN_pos]
    congr 1; ring
  calc (H.card : ℝ)
      ≤ ((Nat.floor R₀ : ℕ) : ℝ) * (2 * ((Nat.floor (R₀ * (1 + Δ)) : ℕ) : ℝ) + 1) *
          (2 * (((Nat.floor ((P : ℝ) * Δ) : ℕ) : ℝ) + 1) + 1) := hcard_r
    _ ≤ (C_r0 * (Real.log (N : ℝ)) ^ B_r0) * (K_r0 * (Real.log (N : ℝ)) ^ B_r0) *
          (K_beta * (Real.log (N : ℝ)) ^ B_beta) := by
        have h12 := mul_le_mul hf1 hf2 (by positivity) (by positivity)
        exact mul_le_mul h12 hf3 (by positivity) (by positivity)
    _ = C_card * ((Real.log (N : ℝ)) ^ B_r0 * (Real.log (N : ℝ)) ^ B_r0 *
          (Real.log (N : ℝ)) ^ B_beta) := by dsimp only [C_card]; ring
    _ = C_card * (Real.log (N : ℝ)) ^ (2 * B_r0 + B_beta) := by rw [hpow_combine]

/-- **Minimal Q11904 Input Structure (`Q11904MediumFreqOnly`)**:
Contains ONLY the Soundararajan–Harper medium-frequency bound (Regime 3) on frequencies
`h ∈ H_low_nz` that have NO polylog rational approximation `a₀ / r₀` with `r₀ ≤ C_r0 * (log N)^B_r0`
and `|h / P - a₀ / r₀| ≤ C_beta * (log N)^B_beta / N`.
- Zero `F` dependence (no `isModRDigitFn` hypothesis).
- Zero `H_smooth / H_nonsmooth / H_med` partition hypothesis.
- Zero `H_smooth.card` or `H_nonsmooth.card` cardinality hypotheses.
- Zero Regime 1 (`hsm_bound`) or Regime 2 (`hns_hits`) hypotheses. -/
structure Q11904MediumFreqOnly (θ σ₀ : ℝ) where
  hθ_pos : 0 < θ
  hθ_lt : θ < 1 / 2
  med_bound :
    ∀ (f : ArithWeight) (r b : ℕ), 2 ≤ r → 2 * r < b →
      2 * Real.log ((r : ℝ) * (5 + Real.log (b : ℝ))) / Real.log (b : ℝ) < 1 / 20 →
      ∀ (A₀ : ℝ), 0 < A₀ →
      ∃ (B_r0 B_beta C_r0 C_beta C_med δ_SH : ℝ),
        0 ≤ B_r0 ∧ 0 ≤ B_beta ∧ 0 < C_r0 ∧ 0 < C_beta ∧ 0 < C_med ∧ (1 / 40 : ℝ) < δ_SH ∧
        ∀ N : ℕ, 2 ≤ N →
          let L := Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ))
          let P := b ^ L
          let W := rad (b * r)
          let Qset := (Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ))).filter (fun q => Nat.Coprime q W)
          let H_low_nz : Finset ℕ := (Finset.range P).filter
            (fun (h : ℕ) => h ≠ 0 ∧ ¬ heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) ((P : ℝ) ^ σ₀))
          ∀ h ∈ H_low_nz,
            (¬ ∃ (a₀ : ℤ) (r₀ : ℕ), 1 ≤ r₀ ∧
              (r₀ : ℝ) ≤ C_r0 * (Real.log (N : ℝ)) ^ B_r0 ∧
              |(h : ℝ) / (P : ℝ) - (a₀ : ℝ) / (r₀ : ℝ)| ≤
                C_beta * (Real.log (N : ℝ)) ^ B_beta / (N : ℝ)) →
            ∑ q ∈ Qset, maxAPMod N q (deltaAP (stdWeightVal f) (fun n => e ((h : ℝ) * (n : ℝ) / (P : ℝ)))) ≤
              C_med * (N : ℝ) ^ (1 - δ_SH)

/-- **Main Target 2 Theorem (`hyp_lowHeight_modR_q11904`)** (Q11904):
Closes `Hyp_LowHeight_ModR θ σ₀` directly from `Pub_BombieriVinogradov` and
`Q11904MediumFreqOnly θ σ₀` alone — proving the three-regime partition, both polylog
cardinality bounds (`card_diophantine_polylog`), Regime 1 (`hyp_lowHeight_modR_q11797`),
and Regime 2 (`non_W_smooth_hits_decay`) unconditionally inside Lean 4! -/
theorem hyp_lowHeight_modR_q11904 {θ σ₀ : ℝ}
    (hBV : Pub_BombieriVinogradov)
    (hMed : Q11904MediumFreqOnly θ σ₀) :
    Hyp_LowHeight_ModR θ σ₀ := by
  classical
  refine hyp_lowHeight_modR_q11797 hBV ⟨hMed.hθ_pos, hMed.hθ_lt, ?_⟩
  intro f r b hr hbr hsmall A₀ hA₀
  have hb : 2 ≤ b := by omega
  have hr1 : 1 ≤ r := by omega
  obtain ⟨B_r0, B_beta, C_r0, C_beta, C_med, δ_SH,
    hBr0, hBbeta, hCr0, hCbeta, hCmed, hδ_SH, hmed⟩ :=
    hMed.med_bound f r b hr hbr hsmall A₀ hA₀
  set B_card : ℝ := 2 * B_r0 + B_beta
  have hBcard : 0 ≤ B_card := by dsimp only [B_card]; linarith
  obtain ⟨C_card, hCcard_pos, hcard⟩ :=
    card_diophantine_polylog hb hBr0 hBbeta hCr0 hCbeta
  obtain ⟨C_ns, hCns_pos, hns_decay⟩ :=
    non_W_smooth_hits_decay hb hr1 hBr0 hBbeta hCr0 hCbeta (A₀ + B_card)
  refine ⟨B_card, B_r0, B_beta, B_card, C_card, C_r0, C_beta, C_card, C_ns, C_med, δ_SH,
    hBcard, hBr0, hBbeta, hBcard, hCcard_pos, hCr0, hCbeta, hCcard_pos, hCns_pos, hCmed, hδ_SH,
    ?_⟩
  intro N hN L P W Qset F _hF H_low_nz
  let hasApprox : ℕ → Prop := fun h =>
    ∃ (a₀ : ℤ) (r₀ : ℕ), 1 ≤ r₀ ∧
      (r₀ : ℝ) ≤ C_r0 * (Real.log (N : ℝ)) ^ B_r0 ∧
      |(h : ℝ) / (P : ℝ) - (a₀ : ℝ) / (r₀ : ℝ)| ≤
        C_beta * (Real.log (N : ℝ)) ^ B_beta / (N : ℝ)
  let hasSmooth : ℕ → Prop := fun h =>
    ∃ (a₀ : ℤ) (r₀ : ℕ), 1 ≤ r₀ ∧ isWSmooth (b * r) r₀ ∧
      (r₀ : ℝ) ≤ C_r0 * (Real.log (N : ℝ)) ^ B_r0 ∧
      |(h : ℝ) / (P : ℝ) - (a₀ : ℝ) / (r₀ : ℝ)| ≤
        C_beta * (Real.log (N : ℝ)) ^ B_beta / (N : ℝ)
  let H_smooth : Finset ℕ := H_low_nz.filter hasSmooth
  let H_nonsmooth : Finset ℕ := H_low_nz.filter (fun h => hasApprox h ∧ ¬ hasSmooth h)
  let H_med : Finset ℕ := H_low_nz.filter (fun h => ¬ hasApprox h)
  refine ⟨H_smooth, H_nonsmooth, H_med, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Partition: H_low_nz ⊆ H_smooth ∪ H_nonsmooth ∪ H_med
    intro h hh
    simp only [Finset.mem_union, H_smooth, H_nonsmooth, H_med, Finset.mem_filter]
    by_cases ha : hasApprox h
    · by_cases hs : hasSmooth h
      · exact Or.inl (Or.inl ⟨hh, hs⟩)
      · exact Or.inl (Or.inr ⟨hh, ha, hs⟩)
    · exact Or.inr ⟨hh, ha⟩
  · -- H_med ⊆ Finset.range P
    intro h hh
    have hh1 := (Finset.mem_filter.mp hh).1
    exact (Finset.mem_filter.mp hh1).1
  · -- H_smooth.card ≤ C_card * (log N)^B_card
    refine hcard N hN H_smooth ?_ ?_
    · intro h hh
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).1
    · intro h hh
      obtain ⟨a₀, r₀, hr₀, _, hr₀_le, hβ_le⟩ := (Finset.mem_filter.mp hh).2
      exact ⟨a₀, r₀, hr₀, hr₀_le, hβ_le⟩
  · -- H_smooth Diophantine property
    intro h hh
    exact (Finset.mem_filter.mp hh).2
  · -- H_nonsmooth.card ≤ C_card * (log N)^B_card
    refine hcard N hN H_nonsmooth ?_ ?_
    · intro h hh
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).1
    · intro h hh
      exact (Finset.mem_filter.mp hh).2.1
  · -- H_nonsmooth hits decay (via gcd reduction to coprime non-(b*r)-smooth denominator)
    intro h hh
    obtain ⟨⟨a₀, r₀, hr₀, hr₀_le, hβ_le⟩, hnot_sm⟩ := (Finset.mem_filter.mp hh).2
    set g : ℕ := Nat.gcd a₀.natAbs r₀
    have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero (fun h0 => by
      have : r₀ = 0 := (Nat.gcd_eq_zero_iff.mp h0).2
      omega)
    set r₁ : ℕ := r₀ / g
    have hg_dvd_r₀ : g ∣ r₀ := Nat.gcd_dvd_right a₀.natAbs r₀
    have hg_dvd_a₀_nat : g ∣ a₀.natAbs := Nat.gcd_dvd_left a₀.natAbs r₀
    have hr₁_mul : r₁ * g = r₀ := Nat.div_mul_cancel hg_dvd_r₀
    have hr₁_pos : 1 ≤ r₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd_r₀) hg_pos
    have hr₁_le_r₀ : r₁ ≤ r₀ := Nat.div_le_self r₀ g
    have hr₁_le : (r₁ : ℝ) ≤ C_r0 * (Real.log (N : ℝ)) ^ B_r0 :=
      le_trans (by exact_mod_cast hr₁_le_r₀) hr₀_le
    have hg_dvd_a₀ : (g : ℤ) ∣ a₀ := Int.natCast_dvd.mpr hg_dvd_a₀_nat
    set a₁ : ℤ := a₀ / (g : ℤ)
    have ha₁_mul : a₁ * (g : ℤ) = a₀ := Int.ediv_mul_cancel hg_dvd_a₀
    have hfrac_eq : (a₁ : ℝ) / (r₁ : ℝ) = (a₀ : ℝ) / (r₀ : ℝ) := by
      have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
      have hr₁_ne : (r₁ : ℝ) ≠ 0 := by exact_mod_cast (by omega : r₁ ≠ 0)
      have hr₀_ne : (r₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : r₀ ≠ 0)
      have ha_r : (a₁ : ℝ) * (g : ℝ) = (a₀ : ℝ) := by exact_mod_cast ha₁_mul
      have hr_r : (r₁ : ℝ) * (g : ℝ) = (r₀ : ℝ) := by exact_mod_cast hr₁_mul
      rw [← ha_r, ← hr_r]
      field_simp [hg_ne, hr₁_ne]
    have hβ₁ : |(h : ℝ) / (P : ℝ) - (a₁ : ℝ) / (r₁ : ℝ)| ≤
        C_beta * (Real.log (N : ℝ)) ^ B_beta / (N : ℝ) := by
      rwa [hfrac_eq]
    have hcop₁ : Nat.Coprime a₁.natAbs r₁ := by
      have ha₁_abs : a₁.natAbs = a₀.natAbs / g := by
        have h1 : a₁.natAbs * g = a₀.natAbs := by
          have := congrArg Int.natAbs ha₁_mul
          simpa [Int.natAbs_mul] using this
        have h2 := Nat.mul_div_cancel a₁.natAbs (by omega : 0 < g)
        rw [h1] at h2
        exact h2.symm
      rw [ha₁_abs]
      exact Nat.coprime_div_gcd_div_gcd (by omega : 0 < g)
    have hns₁ : ¬ isWSmooth (b * r) r₁ := fun hsm₁ =>
      hnot_sm ⟨a₁, r₁, hr₁_pos, hsm₁, hr₁_le, hβ₁⟩
    exact hns_decay N hN h ⟨a₁, r₁, hr₁_pos, hns₁, hcop₁, hr₁_le, hβ₁⟩
  · -- H_med bound
    intro h hh
    obtain ⟨hh_low, hnot_approx⟩ := Finset.mem_filter.mp hh
    exact hmed N hN h hh_low hnot_approx

/-! ### 14. ONE MORE STEP (Q11904): Dirichlet's Approximation Theorem & Positive Minor-Arc Window -/

/-- **Unconditional Theorem (`exists_dirichlet_approx`)** (Q11904 ONE MORE STEP):
Dirichlet's pigeonhole approximation theorem in reduced coprime form: for every `α : ℝ` and
`Q ≥ 1`, there exist `a : ℤ` and `r : ℕ` with `1 ≤ r ≤ Q`, `Nat.Coprime a.natAbs r`, and
`|α - a / r| ≤ 1 / (r * Q)`. -/
theorem exists_dirichlet_approx (α : ℝ) {Q : ℕ} (hQ : 1 ≤ Q) :
    ∃ (a : ℤ) (r : ℕ), 1 ≤ r ∧ r ≤ Q ∧ Nat.Coprime a.natAbs r ∧
      |α - (a : ℝ) / (r : ℝ)| ≤ 1 / ((r : ℝ) * (Q : ℝ)) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  let bucket : ℕ → ℕ := fun k => Nat.floor ((Q : ℝ) * Int.fract ((k : ℝ) * α))
  have hmaps : ∀ k ∈ Finset.range (Q + 1), bucket k ∈ Finset.range Q := by
    intro k _
    rw [Finset.mem_range]
    dsimp only [bucket]
    have hf0 : 0 ≤ Int.fract ((k : ℝ) * α) := Int.fract_nonneg _
    have hf1 : Int.fract ((k : ℝ) * α) < 1 := Int.fract_lt_one _
    have hlt : (Q : ℝ) * Int.fract ((k : ℝ) * α) < (Q : ℝ) := by
      simpa using mul_lt_mul_of_pos_left hf1 hQ_pos
    exact (Nat.floor_lt (mul_nonneg hQ_pos.le hf0)).mpr hlt
  have hcard : (Finset.range Q).card < (Finset.range (Q + 1)).card := by
    simp
  obtain ⟨k₁, hk₁, k₂, hk₂, hne, hbeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hordered : ∃ j₁ j₂ : ℕ, j₁ < j₂ ∧ j₂ ≤ Q ∧ bucket j₁ = bucket j₂ := by
    rw [Finset.mem_range] at hk₁ hk₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨k₁, k₂, hlt, by omega, hbeq⟩
    · exact ⟨k₂, k₁, hgt, by omega, hbeq.symm⟩
  obtain ⟨j₁, j₂, hjlt, hj2_le, hjeq⟩ := hordered
  set r₀ : ℕ := j₂ - j₁
  have hr₀_pos : 1 ≤ r₀ := by omega
  have hr₀_le : r₀ ≤ Q := by omega
  have hr₀_rpos : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast (by omega : 0 < r₀)
  set a₀ : ℤ := Int.floor ((j₂ : ℝ) * α) - Int.floor ((j₁ : ℝ) * α)
  -- Both Q * fract(j₁ α) and Q * fract(j₂ α) lie in [m, m + 1) where m = bucket j₁
  have hfract_diff : |Int.fract ((j₂ : ℝ) * α) - Int.fract ((j₁ : ℝ) * α)| ≤ 1 / (Q : ℝ) := by
    have h1_lo : ((bucket j₁ : ℕ) : ℝ) ≤ (Q : ℝ) * Int.fract ((j₁ : ℝ) * α) :=
      Nat.floor_le (mul_nonneg hQ_pos.le (Int.fract_nonneg _))
    have h1_hi : (Q : ℝ) * Int.fract ((j₁ : ℝ) * α) < ((bucket j₁ : ℕ) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2_lo : ((bucket j₁ : ℕ) : ℝ) ≤ (Q : ℝ) * Int.fract ((j₂ : ℝ) * α) := by
      rw [hjeq]; exact Nat.floor_le (mul_nonneg hQ_pos.le (Int.fract_nonneg _))
    have h2_hi : (Q : ℝ) * Int.fract ((j₂ : ℝ) * α) < ((bucket j₁ : ℕ) : ℝ) + 1 := by
      rw [hjeq]; exact Nat.lt_floor_add_one _
    have hmul_abs : |(Q : ℝ) * (Int.fract ((j₂ : ℝ) * α) - Int.fract ((j₁ : ℝ) * α))| ≤ 1 := by
      rw [mul_sub, abs_le]
      constructor <;> linarith
    rw [abs_mul, abs_of_pos hQ_pos] at hmul_abs
    rw [le_div_iff₀ hQ_pos, mul_comm]
    exact hmul_abs
  have hlin_eq : Int.fract ((j₂ : ℝ) * α) - Int.fract ((j₁ : ℝ) * α) =
      (r₀ : ℝ) * α - (a₀ : ℝ) := by
    have hr₀_cast : (r₀ : ℝ) = (j₂ : ℝ) - (j₁ : ℝ) := by
      dsimp only [r₀]; rw [Nat.cast_sub hjlt.le]
    dsimp only [a₀]
    rw [Int.fract, Int.fract, hr₀_cast]
    push_cast
    ring
  rw [hlin_eq] at hfract_diff
  have happrox₀ : |α - (a₀ : ℝ) / (r₀ : ℝ)| ≤ 1 / ((r₀ : ℝ) * (Q : ℝ)) := by
    have hdiv : |α - (a₀ : ℝ) / (r₀ : ℝ)| = |(r₀ : ℝ) * α - (a₀ : ℝ)| / (r₀ : ℝ) := by
      rw [show α - (a₀ : ℝ) / (r₀ : ℝ) = ((r₀ : ℝ) * α - (a₀ : ℝ)) / (r₀ : ℝ) by
        field_simp [hr₀_rpos.ne']]
      rw [abs_div, abs_of_pos hr₀_rpos]
    rw [hdiv, div_le_iff₀ hr₀_rpos]
    have hrew : 1 / ((r₀ : ℝ) * (Q : ℝ)) * (r₀ : ℝ) = 1 / (Q : ℝ) := by
      field_simp [hr₀_rpos.ne', hQ_pos.ne']
    rw [hrew]; exact hfract_diff
  -- Reduce a₀ / r₀ by g = gcd(|a₀|, r₀)
  set g : ℕ := Nat.gcd a₀.natAbs r₀
  have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero fun h0 => by
    have : r₀ = 0 := (Nat.gcd_eq_zero_iff.mp h0).2
    omega
  have hg_dvd_r₀ : g ∣ r₀ := Nat.gcd_dvd_right a₀.natAbs r₀
  have hg_dvd_a₀_nat : g ∣ a₀.natAbs := Nat.gcd_dvd_left a₀.natAbs r₀
  set r : ℕ := r₀ / g
  have hr_mul : r * g = r₀ := Nat.div_mul_cancel hg_dvd_r₀
  have hr_pos : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd_r₀) hg_pos
  have hr_le_r₀ : r ≤ r₀ := Nat.div_le_self r₀ g
  have hr_le_Q : r ≤ Q := le_trans hr_le_r₀ hr₀_le
  have hg_dvd_a₀ : (g : ℤ) ∣ a₀ := Int.natCast_dvd.mpr hg_dvd_a₀_nat
  set a : ℤ := a₀ / (g : ℤ)
  have ha_mul : a * (g : ℤ) = a₀ := Int.ediv_mul_cancel hg_dvd_a₀
  have hfrac_eq : (a : ℝ) / (r : ℝ) = (a₀ : ℝ) / (r₀ : ℝ) := by
    have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
    have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    have ha_r : (a : ℝ) * (g : ℝ) = (a₀ : ℝ) := by exact_mod_cast ha_mul
    have hr_r : (r : ℝ) * (g : ℝ) = (r₀ : ℝ) := by exact_mod_cast hr_mul
    rw [← ha_r, ← hr_r]; field_simp [hg_ne, hr_ne]
  have hcop : Nat.Coprime a.natAbs r := by
    have ha_abs : a.natAbs = a₀.natAbs / g := by
      have h1 : a.natAbs * g = a₀.natAbs := by
        have := congrArg Int.natAbs ha_mul
        simpa [Int.natAbs_mul] using this
      have h2 := Nat.mul_div_cancel a.natAbs (by omega : 0 < g)
      rw [h1] at h2; exact h2.symm
    rw [ha_abs]
    exact Nat.coprime_div_gcd_div_gcd (by omega : 0 < g)
  have hbound : |α - (a : ℝ) / (r : ℝ)| ≤ 1 / ((r : ℝ) * (Q : ℝ)) := by
    rw [hfrac_eq]
    refine le_trans happrox₀ ?_
    apply one_div_le_one_div_of_le (by positivity)
    have hr_le_r₀_r : (r : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr_le_r₀
    exact mul_le_mul_of_nonneg_right hr_le_r₀_r hQ_pos.le
  exact ⟨a, r, hr_pos, hr_le_Q, hcop, hbound⟩

/-- **Unconditional Theorem (`medium_freq_dirichlet_window`)** (Q11904 ONE MORE STEP):
Every frequency `h` with no polylog rational approximation automatically lies in the positive
Soundararajan–Harper minor-arc Dirichlet denominator window
`C_r0 * (log N)^B_r0 < r₀ ≤ Q_dir`, `|h/P - a/r₀| ≤ 1 / (r₀ * Q_dir)` for ALL `N ≥ 2`! -/
theorem medium_freq_dirichlet_window {N P : ℕ} {B_r0 B_beta C_r0 C_beta : ℝ}
    (hN : 2 ≤ N) (hCr0 : 0 < C_r0) (hCbeta : 0 < C_beta) (h : ℕ)
    (hnot_approx : ¬ ∃ (a₀ : ℤ) (r₀ : ℕ), 1 ≤ r₀ ∧
      (r₀ : ℝ) ≤ C_r0 * (Real.log (N : ℝ)) ^ B_r0 ∧
      |(h : ℝ) / (P : ℝ) - (a₀ : ℝ) / (r₀ : ℝ)| ≤
        C_beta * (Real.log (N : ℝ)) ^ B_beta / (N : ℝ)) :
    let Q_dir := Nat.ceil ((N : ℝ) / (C_beta * (Real.log (N : ℝ)) ^ B_beta))
    ∃ (a : ℤ) (r₀ : ℕ), 1 ≤ r₀ ∧ Nat.Coprime a.natAbs r₀ ∧
      C_r0 * (Real.log (N : ℝ)) ^ B_r0 < (r₀ : ℝ) ∧
      (r₀ : ℝ) ≤ (Q_dir : ℝ) ∧
      |(h : ℝ) / (P : ℝ) - (a : ℝ) / (r₀ : ℝ)| ≤ 1 / ((r₀ : ℝ) * (Q_dir : ℝ)) := by
  intro Q_dir
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hden_pos : 0 < C_beta * (Real.log (N : ℝ)) ^ B_beta :=
    mul_pos hCbeta (Real.rpow_pos_of_pos hlogN_pos _)
  have hratio_pos : 0 < (N : ℝ) / (C_beta * (Real.log (N : ℝ)) ^ B_beta) :=
    div_pos hN_pos hden_pos
  have hQ_ge_ratio : (N : ℝ) / (C_beta * (Real.log (N : ℝ)) ^ B_beta) ≤ (Q_dir : ℝ) :=
    Nat.le_ceil _
  have hQ_pos : 1 ≤ Q_dir := by
    have : 0 < Q_dir := Nat.ceil_pos.mpr hratio_pos
    omega
  obtain ⟨a, r₀, hr₀_pos, hr₀_le_Q, hcop, hdist⟩ :=
    exists_dirichlet_approx ((h : ℝ) / (P : ℝ)) hQ_pos
  have hr₀_gt : C_r0 * (Real.log (N : ℝ)) ^ B_r0 < (r₀ : ℝ) := by
    by_contra hle
    push Not at hle
    have hr₀_ge1 : (1 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr₀_pos
    have hQ_rpos : (0 : ℝ) < (Q_dir : ℝ) := by exact_mod_cast (by omega : 0 < Q_dir)
    have h1 : 1 / ((r₀ : ℝ) * (Q_dir : ℝ)) ≤ 1 / (Q_dir : ℝ) := by
      apply one_div_le_one_div_of_le hQ_rpos
      nlinarith
    have h2 : 1 / (Q_dir : ℝ) ≤ C_beta * (Real.log (N : ℝ)) ^ B_beta / (N : ℝ) := by
      rw [div_le_div_iff₀ hQ_rpos hN_pos, one_mul]
      have := (div_le_iff₀ hden_pos).mp hQ_ge_ratio
      linarith
    exact hnot_approx ⟨a, r₀, hr₀_pos, hle, le_trans hdist (le_trans h1 h2)⟩
  exact ⟨a, r₀, hr₀_pos, hcop, hr₀_gt, by exact_mod_cast hr₀_le_Q, hdist⟩

/-- **Positive Minor-Arc Medium-Frequency Input (`Q11904MinorArcMediumFreq θ σ₀`)** (Q11904 ONE MORE STEP):
Replaces the negative "no polylog rational approximation" condition of `Q11904MediumFreqOnly`
with the positive standard Soundararajan–Harper minor-arc Dirichlet denominator window
`C_r0 * (log N)^B_r0 < r₀ ≤ Q_dir`, `|h/P - a/r₀| ≤ 1 / (r₀ * Q_dir)`. -/
structure Q11904MinorArcMediumFreq (θ σ₀ : ℝ) where
  hθ_pos : 0 < θ
  hθ_lt : θ < 1 / 2
  minor_arc_bound :
    ∀ (f : ArithWeight) (r b : ℕ), 2 ≤ r → 2 * r < b →
      2 * Real.log ((r : ℝ) * (5 + Real.log (b : ℝ))) / Real.log (b : ℝ) < 1 / 20 →
      ∀ (A₀ : ℝ), 0 < A₀ →
      ∃ (B_r0 B_beta C_r0 C_beta C_med δ_SH : ℝ),
        0 ≤ B_r0 ∧ 0 ≤ B_beta ∧ 0 < C_r0 ∧ 0 < C_beta ∧ 0 < C_med ∧ (1 / 40 : ℝ) < δ_SH ∧
        ∀ N : ℕ, 2 ≤ N →
          let L := Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ))
          let P := b ^ L
          let W := rad (b * r)
          let Qset := (Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ))).filter (fun q => Nat.Coprime q W)
          let Q_dir := Nat.ceil ((N : ℝ) / (C_beta * (Real.log (N : ℝ)) ^ B_beta))
          let H_low_nz : Finset ℕ := (Finset.range P).filter
            (fun (h : ℕ) => h ≠ 0 ∧ ¬ heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) ((P : ℝ) ^ σ₀))
          ∀ h ∈ H_low_nz,
            (∃ (a : ℤ) (r₀ : ℕ), 1 ≤ r₀ ∧ Nat.Coprime a.natAbs r₀ ∧
              C_r0 * (Real.log (N : ℝ)) ^ B_r0 < (r₀ : ℝ) ∧
              (r₀ : ℝ) ≤ (Q_dir : ℝ) ∧
              |(h : ℝ) / (P : ℝ) - (a : ℝ) / (r₀ : ℝ)| ≤ 1 / ((r₀ : ℝ) * (Q_dir : ℝ))) →
            ∑ q ∈ Qset, maxAPMod N q (deltaAP (stdWeightVal f) (fun n => e ((h : ℝ) * (n : ℝ) / (P : ℝ)))) ≤
              C_med * (N : ℝ) ^ (1 - δ_SH)

/-- **Main Target 2 Minor-Arc Theorem (`hyp_lowHeight_modR_q11904_minorArc`)** (Q11904 ONE MORE STEP):
Closes `Hyp_LowHeight_ModR θ σ₀` directly from `Pub_BombieriVinogradov` and
`Q11904MinorArcMediumFreq θ σ₀` via `medium_freq_dirichlet_window` and
`hyp_lowHeight_modR_q11904`! -/
theorem hyp_lowHeight_modR_q11904_minorArc {θ σ₀ : ℝ}
    (hBV : Pub_BombieriVinogradov)
    (hMin : Q11904MinorArcMediumFreq θ σ₀) :
    Hyp_LowHeight_ModR θ σ₀ := by
  refine hyp_lowHeight_modR_q11904 hBV ⟨hMin.hθ_pos, hMin.hθ_lt, ?_⟩
  intro f r b hr hbr hsmall A₀ hA₀
  obtain ⟨B_r0, B_beta, C_r0, C_beta, C_med, δ_SH,
    hBr0, hBbeta, hCr0, hCbeta, hCmed, hδ_SH, hmin⟩ :=
    hMin.minor_arc_bound f r b hr hbr hsmall A₀ hA₀
  refine ⟨B_r0, B_beta, C_r0, C_beta, C_med, δ_SH,
    hBr0, hBbeta, hCr0, hCbeta, hCmed, hδ_SH, ?_⟩
  intro N hN L P W Qset H_low_nz h hh hnot_approx
  exact hmin N hN h hh (medium_freq_dirichlet_window hN hCr0 hCbeta h hnot_approx)

end Intake.Q11904.B7LowHeightModR

#print axioms Intake.Q11904.B7LowHeightModR.modR_dft_prod_bound
#print axioms Intake.Q11904.B7LowHeightModR.modR_l1_fourier_mass
#print axioms Intake.Q11904.B7LowHeightModR.norm_dft_modR_le_exp_hits
#print axioms Intake.Q11904.B7LowHeightModR.non_W_smooth_window_hit
#print axioms Intake.Q11904.B7LowHeightModR.nat_le_totient_mul_card_divisors
#print axioms Intake.Q11904.B7LowHeightModR.sum_inv_totient_le
#print axioms Intake.Q11904.B7LowHeightModR.trivial_AP_sum_bound
#print axioms Intake.Q11904.B7LowHeightModR.regime2_nonsmooth_of_hits
#print axioms Intake.Q11904.B7LowHeightModR.crt_deltaAP_coprime_bound
#print axioms Intake.Q11904.B7LowHeightModR.norm_deltaAP_mul_e_le
#print axioms Intake.Q11904.B7LowHeightModR.crt_abel_coprime_phase_bound
#print axioms Intake.Q11904.B7LowHeightModR.hyp_lowHeight_modR_collapsed
#print axioms Intake.Q11904.B7LowHeightModR.coprime_of_W_smooth
#print axioms Intake.Q11904.B7LowHeightModR.smooth_phase_decomp
#print axioms Intake.Q11904.B7LowHeightModR.noncoprime_vonMangoldt_deltaAP_bound
#print axioms Intake.Q11904.B7LowHeightModR.liouville_d_reduction
#print axioms Intake.Q11904.B7LowHeightModR.mobius_d_reduction
#print axioms Intake.Q11904.B7LowHeightModR.regime1_smooth_per_freq_bound
#print axioms Intake.Q11904.B7LowHeightModR.hyp_lowHeight_modR_q11797
#print axioms Intake.Q11904.B7LowHeightModR.card_H_smooth_le
#print axioms Intake.Q11904.B7LowHeightModR.non_W_smooth_many_hits
#print axioms Intake.Q11904.B7LowHeightModR.non_W_smooth_hits_decay
#print axioms Intake.Q11904.B7LowHeightModR.card_diophantine_polylog
#print axioms Intake.Q11904.B7LowHeightModR.hyp_lowHeight_modR_q11904
#print axioms Intake.Q11904.B7LowHeightModR.exists_dirichlet_approx
#print axioms Intake.Q11904.B7LowHeightModR.medium_freq_dirichlet_window
#print axioms Intake.Q11904.B7LowHeightModR.hyp_lowHeight_modR_q11904_minorArc
