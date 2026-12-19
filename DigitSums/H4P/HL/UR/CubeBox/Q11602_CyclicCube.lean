import Mathlib

/-!
# Q11602_CyclicCube — Explicit cyclic digit-cube contraction (`lem:cube`, Appendix F / G.1)

Paper 4 (`H4-final-v7.5.tex`), Lemma `cube` (lines 803–827) and the `CubeBoxInput` / `DualBoxInput`
definitions from Duet A's verified tree:
- `/Users/martin/gemini-app-work/lean-A-1218-src/tree/DigitSums/H4P/HL/UR/H4P_UrDualElim.lean`
- `/Users/martin/gemini-app-work/lean-A-1218-src/tree/DigitSums/H4P/HL/UR/DCLocal.lean`
- `/Users/martin/gemini-app-work/lean-A-1218-src/tree/DigitSums/H4P/HL/UR/DCFinal.lean`

This module is self-contained against Mathlib (zero `sorry`, standard axioms only) and proves:
1. Exact digit-sum additivity `sbNat_add_mul_pow` (`s_b(r + b^m q) = s_b(r) + s_b(q)` for `r < b^m`)
   and complementation `sbNat_pow_succ_sub` (`s_b(b^{a+1} - k) = (b - 1) + s_b(b^a - k)` for
   `1 ≤ k ≤ b^a`).
2. Carry-automaton transfer recursion `carryCube_add` for the `t`-dimensional cyclic digit cube
   `carryCube b γ t m c` on `ℤ/b^mℤ` with initial carry state `c : (Fin t → Bool) → ℕ`, `c ω ≤ t`.
3. Two-path contraction `carryCube_step_contract`: over `m_* = 2a + 2` digits (`a = Nat.log b t + 1`),
   pairing `(b^a(b^a - t), b^a · 1)` and `(b^a(b^{a+1} - t), b^a · 1)` gives the explicit contraction
   `‖carryCube b γ t (m_* + m') c‖ ≤ (1 - η) * sup_{c'} ‖carryCube b γ t m' c'‖`
   with `η = (2 - ‖1 + e((b - 1)γ)‖) / b^{(t+1) m_*} > 0`.
4. **Lemma `cube` (`cyclic_digit_cube_contraction` and `cyclic_digit_cube_power_saving`)**:
   for every `b ≥ 2`, `γ ∈ ℝ` with `(b - 1)γ ∉ ℤ`, `t ≥ 2`, and `m ≥ 0`,
   `gowersNormPow t (b^m) (fun v => e (γ * sbNat b v.val)) ≤ (1 - η)^{m / m_*}`,
   yielding an explicit power saving `C * ((b^m : ℝ) ^ (-δ))` with `C, δ > 0` depending ONLY on
   `b, γ, t`.
-/

open Finset BigOperators Polynomial

namespace Q11602

/-! ### Exact definitions matching Duet A's `H4P.SpecHL` / `H4P.HL.UR` / `H4P.HL.UR.DC` -/

/-- Complex exponential `e(t) = exp(2π i t)`. Matches `H4P.SpecHL.e`. -/
noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

/-- Base-`b` digit sum on `ℕ`. -/
def sbNat (b n : ℕ) : ℕ := (Nat.digits b n).sum

/-- Base-`b` digit sum on `ℤ` (`0` for `n < 0`). Matches `H4P.SpecHL.sb`. -/
def sb (b : ℕ) (n : ℤ) : ℕ := sbNat b n.toNat

/-- Hamming weight `|ω|` of `ω : Fin r → Bool`. Matches `H4P.SpecHL.cubeWeight`. -/
def cubeWeight {r : ℕ} (ω : Fin r → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin r => ω i = true)).card

/-- Optional conjugation `𝒞^k z`. Matches `H4P.SpecHL.conjPow`. -/
def conjPow (k : ℕ) (z : ℂ) : ℂ := if Even k then z else starRingEnd ℂ z

/-- Dot product `ω · h` in `ZMod M`. Matches `H4P.SpecHL.dotZ`. -/
def dotZ {r M : ℕ} (ω : Fin r → Bool) (h : Fin r → ZMod M) : ZMod M :=
  ∑ i : Fin r, if ω i = true then h i else 0

/-- Averaged `U^r` dual function on `ZMod M`. Matches `H4P.SpecHL.dualFn`. -/
noncomputable def dualFn (r M : ℕ) [NeZero M] (g : ZMod M → ℂ) (n : ZMod M) : ℂ :=
  ((M : ℂ) ^ r)⁻¹ * ∑ h : Fin r → ZMod M,
    ∏ ω ∈ Finset.univ.filter (fun ω : Fin r → Bool => ω ≠ fun _ => false),
      conjPow (cubeWeight ω) (g (n + dotZ ω h))

/-- Discrete Fejér weight on `ℤ`. Matches `H4P.HL.UR.fejerWeight`. -/
noncomputable def fejerWeight (J : ℕ) (s : ℤ) : ℝ :=
  if |s| < (J : ℤ) then ((J : ℝ) - (|s| : ℝ)) / (J : ℝ) ^ 2 else 0

/-- `r`-dimensional cube product on `ℤ`. Matches `H4P.HL.UR.cubeProdZ`. -/
noncomputable def cubeProdZ {r : ℕ} (A : ℤ → ℂ) (y : ℤ) (s : Fin r → ℤ) : ℂ :=
  ∏ ω : Fin r → Bool, conjPow (cubeWeight ω) (A (y + ∑ j : Fin r, if ω j then s j else 0))

/-- Window of `F : ℕ → ℂ` on `[a, a + Y)`, moved to `[0, Y)`. Matches `H4P.HL.UR.DC.win`. -/
noncomputable def win (F : ℕ → ℂ) (a Y : ℕ) (y : ℤ) : ℂ :=
  if 0 ≤ y ∧ y < (Y : ℤ) then F (a + y.toNat) else 0

/-- Fejér-weighted local `r`-cube average. Matches `H4P.HL.UR.DC.locCube`. -/
noncomputable def locCube (r : ℕ) (A : ℤ → ℂ) (Y J : ℕ) : ℝ :=
  ∑ s ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J),
    (∏ j : Fin r, fejerWeight J (s j)) *
      ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖

/-- Single-dilate digit phase. Matches `H4P.HL.UR.DC.psi1`. -/
noncomputable def psi1 (b : ℕ) (P : ℤ[X]) (γ : ℝ) (k : ℕ) (R : ℝ[X]) (x : ℕ) : ℂ :=
  e (γ * (sb b (P.eval ((k * x : ℕ) : ℤ)) : ℝ) + R.eval (x : ℝ))

/-- Pair-dilate digit phase. Matches `H4P.HL.UR.DC.psi2`. -/
noncomputable def psi2 (b : ℕ) (P : ℤ[X]) (γ : ℝ) (k₁ k₂ : ℕ) (R : ℝ[X]) (x : ℕ) : ℂ :=
  e (γ * (sb b (P.eval ((k₁ * x : ℕ) : ℤ)) : ℝ) - γ * (sb b (P.eval ((k₂ * x : ℕ) : ℤ)) : ℝ)
    + R.eval (x : ℝ))

/-- Single-dilate cube box. Matches `H4P.HL.UR.DC.CubeSingle`. -/
def CubeSingle (b : ℕ) (P : ℤ[X]) (γ : ℝ) (r : ℕ) (u₀ c₁ : ℝ) (D : ℕ) : Prop :=
  ∃ C₁ : ℝ, ∃ X₁ : ℕ, ∀ X : ℕ, X₁ ≤ X → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (X : ℝ) ^ u₀ →
    ∀ a a' : ℕ, X ≤ a → a < a' → a' ≤ 2 * X → ∀ R : ℝ[X], R.natDegree ≤ D →
      ∃ J : ℕ, 1 ≤ J ∧ J ≤ a' - a ∧
        ((a' - a : ℕ) : ℝ) ^ (2 ^ r) * locCube r (win (psi1 b P γ k R) a (a' - a)) (a' - a) J
          ≤ C₁ * ((X : ℝ) ^ (1 - c₁)) ^ (2 ^ r)

/-- Pair-dilate cube box. Matches `H4P.HL.UR.DC.CubePair`. -/
def CubePair (b : ℕ) (P : ℤ[X]) (γ : ℝ) (r : ℕ) (u c₂ : ℝ) (D : ℕ) : Prop :=
  ∃ C₂ : ℝ, ∃ X₂ : ℕ, ∀ X : ℕ, X₂ ≤ X → ∀ K : ℕ, (X : ℝ) ^ u ≤ K → K ≤ X →
    ∀ a a' : ℕ → ℕ → ℕ, (∀ k₁ k₂, X ≤ a k₁ k₂ ∧ a' k₁ k₂ ≤ 2 * X) →
    ∀ R : ℕ → ℕ → ℝ[X], (∀ k₁ k₂, (R k₁ k₂).natDegree ≤ D) →
      ∃ J : ℕ → ℕ → ℕ, (∀ k₁ k₂, a k₁ k₂ < a' k₁ k₂ → 1 ≤ J k₁ k₂ ∧ J k₁ k₂ ≤ a' k₁ k₂ - a k₁ k₂) ∧
        ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ Ico K (2 * K),
          ((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℝ) ^ (2 ^ r) *
            locCube r (win (psi2 b P γ k₁ k₂ (R k₁ k₂)) (a k₁ k₂) (a' k₁ k₂ - a k₁ k₂))
              (a' k₁ k₂ - a k₁ k₂) (J k₁ k₂)
          ≤ C₂ * (K : ℝ) ^ 2 * ((X : ℝ) ^ (1 - c₂)) ^ (2 ^ r)

/-- Single-dilate dual box (`lem:dual-insert`). Matches `H4P.HL.UR.DC.DualSingle`. -/
def DualSingle (b : ℕ) (P : ℤ[X]) (γ : ℝ) (r : ℕ) (u₀ c₁ : ℝ) (D : ℕ) : Prop :=
  ∃ C₁ : ℝ, ∃ X₁ : ℕ, ∀ X : ℕ, X₁ ≤ X → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (X : ℝ) ^ u₀ →
    ∀ a a' : ℕ, X ≤ a → a' ≤ 2 * X → ∀ R : ℝ[X], R.natDegree ≤ D →
      ∀ (M : ℕ) [NeZero M] (g : ZMod M → ℂ), (∀ x, ‖g x‖ ≤ 1) →
        ‖∑ x ∈ Ico a a', psi1 b P γ k R x * dualFn r M g ((k * x : ℕ) : ZMod M)‖
          ≤ C₁ * (X : ℝ) ^ (1 - c₁)

/-! ### Basic properties of `e` and `conjPow` -/

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  have h : (2 * Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma e_zero : e 0 = 1 := by
  unfold e; simp

lemma e_neg (x : ℝ) : e (-x) = starRingEnd ℂ (e x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

lemma e_sub (x y : ℝ) : e (x - y) = e x * starRingEnd ℂ (e y) := by
  rw [sub_eq_add_neg, e_add, e_neg]

lemma conjPow_e (k : ℕ) (t : ℝ) : conjPow k (e t) = e (((-1 : ℝ) ^ k) * t) := by
  unfold conjPow
  split_ifs with hk
  · rw [hk.neg_one_pow, one_mul]
  · rw [(Nat.not_even_iff_odd.mp hk).neg_one_pow, neg_one_mul, e_neg]

lemma norm_conjPow (k : ℕ) (z : ℂ) : ‖conjPow k z‖ = ‖z‖ := by
  unfold conjPow
  split_ifs
  · rfl
  · exact Complex.norm_conj z

lemma e_eq_one_iff (t : ℝ) : e t = 1 ↔ ∃ z : ℤ, t = z := by
  unfold e
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      have h1 : (2 : ℂ) ≠ 0 := by norm_num
      have h2 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero h1 h2) Complex.I_ne_zero
    have h2 : (2 * Real.pi * Complex.I) * (t : ℂ) = (2 * Real.pi * Complex.I) * (z : ℂ) := by
      rw [hz]; ring
    have h3 : (t : ℂ) = (z : ℂ) := mul_left_cancel₀ hpi h2
    exact_mod_cast h3
  · rintro ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    push_cast; ring

lemma norm_one_add_e_lt_two {t : ℝ} (ht : ∀ z : ℤ, t ≠ z) : ‖1 + e t‖ < 2 := by
  have hne : e t ≠ 1 := by
    intro h
    obtain ⟨z, hz⟩ := (e_eq_one_iff t).mp h
    exact ht z hz
  have hcos : Real.cos (2 * Real.pi * t) < 1 := by
    have hle : Real.cos (2 * Real.pi * t) ≤ 1 := Real.cos_le_one _
    refine lt_of_le_of_ne hle ?_
    intro h1
    apply hne
    unfold e
    have harg : 2 * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]
    have hsin : Real.sin (2 * Real.pi * t) = 0 := by
      have hsq := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
      rw [h1] at hsq
      nlinarith [sq_nonneg (Real.sin (2 * Real.pi * t))]
    have hcosC : Complex.cos ((2 * Real.pi * t : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_cos, h1]; simp
    have hsinC : Complex.sin ((2 * Real.pi * t : ℝ) : ℂ) = 0 := by
      rw [← Complex.ofReal_sin, hsin]; simp
    rw [hcosC, hsinC]; simp
  have hsq : ‖1 + e t‖ ^ 2 = 2 + 2 * Real.cos (2 * Real.pi * t) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    unfold e
    have harg : 2 * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
      Complex.add_im, Complex.one_im, Complex.mul_im, zero_add]
    have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    nlinarith
  have hlt4 : ‖1 + e t‖ ^ 2 < 2 ^ 2 := by linarith
  nlinarith [norm_nonneg (1 + e t)]

lemma norm_one_add_e_neg (t : ℝ) : ‖1 + e (-t)‖ = ‖1 + e t‖ := by
  rw [e_neg]
  have h : (1 : ℂ) + starRingEnd ℂ (e t) = starRingEnd ℂ (1 + e t) := by simp
  rw [h, Complex.norm_conj]

/-! ### Base-`b` digit-sum identities -/

lemma sbNat_zero (b : ℕ) : sbNat b 0 = 0 := by
  simp [sbNat]

lemma sbNat_add_mul (b : ℕ) (hb : 2 ≤ b) (r q : ℕ) (hr : r < b) :
    sbNat b (r + b * q) = r + sbNat b q := by
  unfold sbNat
  by_cases hq : q = 0
  · subst hq
    simp only [mul_zero, add_zero, Nat.digits_zero, List.sum_nil]
    by_cases hr0 : r = 0
    · subst hr0; simp
    · rw [Nat.digits_of_lt b r hr0 hr]; simp
  · rw [Nat.digits_add b (by omega) r q hr (Or.inr hq)]
    simp

lemma sbNat_add_mul_pow (b : ℕ) (hb : 2 ≤ b) :
    ∀ (m r q : ℕ), r < b ^ m → sbNat b (r + b ^ m * q) = sbNat b r + sbNat b q := by
  intro m
  induction m with
  | zero =>
    intro r q hr
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0; simp [sbNat_zero]
  | succ m ih =>
    intro r q hr
    have hb0 : 0 < b := by omega
    have hdiv : r / b < b ^ m := by
      rw [Nat.div_lt_iff_lt_mul hb0]
      rw [pow_succ] at hr; exact hr
    have hmod : r % b < b := Nat.mod_lt r hb0
    have hsplit : r + b ^ (m + 1) * q = r % b + b * (r / b + b ^ m * q) := by
      have h1 := Nat.mod_add_div r b
      rw [pow_succ']
      linarith
    have hr_split : r = r % b + b * (r / b) := (Nat.mod_add_div r b).symm
    rw [hsplit, sbNat_add_mul b hb (r % b) (r / b + b ^ m * q) hmod, ih (r / b) q hdiv]
    conv_rhs => rw [hr_split, sbNat_add_mul b hb (r % b) (r / b) hmod]
    ring

lemma sbNat_pow (b : ℕ) (hb : 2 ≤ b) (a : ℕ) : sbNat b (b ^ a) = 1 := by
  have h := sbNat_add_mul_pow b hb a 0 1 (pow_pos (by omega) a)
  rw [zero_add, mul_one, sbNat_zero, zero_add] at h
  rw [h]
  unfold sbNat
  rw [Nat.digits_of_lt b 1 (by omega) (by omega)]
  simp

lemma sbNat_pow_succ_sub (b : ℕ) (hb : 2 ≤ b) (a k : ℕ) (hk1 : 1 ≤ k) (hka : k ≤ b ^ a) :
    sbNat b (b ^ (a + 1) - k) = (b - 1) + sbNat b (b ^ a - k) := by
  have hlt : b ^ a - k < b ^ a := by omega
  have heq : b ^ (a + 1) - k = (b ^ a - k) + b ^ a * (b - 1) := by
    have h1 : b ^ (a + 1) = b ^ a + b ^ a * (b - 1) := by
      rw [pow_succ]
      have hb1 : b = 1 + (b - 1) := by omega
      calc b ^ a * b = b ^ a * (1 + (b - 1)) := by rw [← hb1]
        _ = b ^ a + b ^ a * (b - 1) := by ring
    omega
  rw [heq, sbNat_add_mul_pow b hb a (b ^ a - k) (b - 1) hlt]
  have hsb : sbNat b (b - 1) = b - 1 := by
    unfold sbNat
    rw [Nat.digits_of_lt b (b - 1) (by omega) (by omega)]
    simp
  rw [hsb]; ring

/-! ### Alternating sign sum over `{0, 1}^t` -/

lemma sum_neg_one_pow_cubeWeight (t : ℕ) (ht : 1 ≤ t) :
    ∑ ω : Fin t → Bool, (-1 : ℝ) ^ (cubeWeight ω) = 0 := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have heq : (∑ ω : Fin (t' + 1) → Bool, (-1 : ℝ) ^ (cubeWeight ω)) =
      ∑ b₀ : Bool, ∑ ω' : Fin t' → Bool, (-1 : ℝ) ^ (cubeWeight (@Fin.cons t' (fun _ => Bool) b₀ ω')) := by
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (t' + 1) => Bool))]
    rw [Fintype.sum_prod_type]
    rfl
  rw [heq, Fintype.sum_bool]
  have hcw : ∀ (b₀ : Bool) (ω' : Fin t' → Bool),
      cubeWeight (@Fin.cons t' (fun _ => Bool) b₀ ω') =
        (if b₀ = true then 1 else 0) + cubeWeight ω' := by
    intro b₀ ω'
    unfold cubeWeight
    have hset : (Finset.univ.filter (fun i : Fin (t' + 1) => (@Fin.cons t' (fun _ => Bool) b₀ ω') i = true)) =
        (if b₀ = true then {(0 : Fin (t' + 1))} else ∅) ∪
          ((Finset.univ.filter (fun j : Fin t' => ω' j = true)).map (Fin.succEmb t')) := by
      ext i
      refine Fin.cases ?_ ?_ i
      · cases b₀ <;> simp [Fin.succEmb]
      · intro j; cases b₀ <;> simp [Fin.succEmb]
    rw [hset, Finset.card_union_of_disjoint]
    · cases b₀ <;> simp
    · rw [Finset.disjoint_left]
      intro i hi1 hi2
      cases b₀
      · simp at hi1
      · simp only [↓reduceIte, mem_singleton] at hi1
        subst hi1
        simp [Fin.succEmb] at hi2
  simp_rw [hcw]
  simp only [↓reduceIte, Bool.false_eq_true, zero_add, pow_add, pow_one, neg_one_mul]
  rw [Finset.sum_neg_distrib]
  ring

/-! ### Gowers `U^t` norm power on `ZMod L` and carry-automaton representation -/

/-- The `2^t`-th power of the Gowers `U^t(ZMod L)` norm (as a real number, `.re` of the cube sum). -/
noncomputable def gowersNormPow (t L : ℕ) [NeZero L] (g : ZMod L → ℂ) : ℝ :=
  (((L : ℂ) ^ (t + 1))⁻¹ * ∑ x : ZMod L, ∑ h : Fin t → ZMod L,
    ∏ ω : Fin t → Bool, conjPow (cubeWeight ω) (g (x + dotZ ω h))).re

/-- Carry-indexed `m`-digit `t`-cube sum for `e(γ s_b(·))` on `ℤ/b^mℤ`. -/
noncomputable def carryCube (b : ℕ) (γ : ℝ) (t m : ℕ) (c : (Fin t → Bool) → ℕ) : ℂ :=
  ((b : ℂ) ^ (m * (t + 1)))⁻¹ *
    ∑ v ∈ range (b ^ m), ∑ h ∈ Fintype.piFinset (fun _ : Fin t => range (b ^ m)),
      ∏ ω : Fin t → Bool,
        conjPow (cubeWeight ω)
          (e (γ * (sbNat b ((v + (∑ j : Fin t, if ω j then h j else 0) + c ω) % (b ^ m)) : ℝ)))

lemma carryCube_zero (b : ℕ) (γ : ℝ) (t : ℕ) (c : (Fin t → Bool) → ℕ) :
    carryCube b γ t 0 c = 1 := by
  unfold carryCube
  have hpi : Fintype.piFinset (fun _ : Fin t => range (b ^ 0)) = {fun _ => 0} := by
    ext h
    simp only [pow_zero, Fintype.mem_piFinset, mem_range, mem_singleton]
    constructor
    · intro hh; funext j; have := hh j; omega
    · rintro rfl j; exact Nat.zero_lt_one
  rw [hpi]
  simp [Nat.mod_one, sbNat_zero, e_zero, conjPow]

lemma norm_carryCube_le_one (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (t m : ℕ) (c : (Fin t → Bool) → ℕ) :
    ‖carryCube b γ t m c‖ ≤ 1 := by
  unfold carryCube
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have h1 : ‖∑ v ∈ range (b ^ m), ∑ h ∈ Fintype.piFinset (fun _ : Fin t => range (b ^ m)),
      ∏ ω : Fin t → Bool,
        conjPow (cubeWeight ω)
          (e (γ * (sbNat b ((v + (∑ j : Fin t, if ω j then h j else 0) + c ω) % (b ^ m)) : ℝ)))‖
      ≤ (b : ℝ) ^ (m * (t + 1)) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ v ∈ range (b ^ m), ‖∑ h ∈ Fintype.piFinset (fun _ : Fin t => range (b ^ m)),
            ∏ ω : Fin t → Bool, conjPow (cubeWeight ω)
              (e (γ * (sbNat b ((v + (∑ j : Fin t, if ω j then h j else 0) + c ω) % (b ^ m)) : ℝ)))‖
        ≤ ∑ _v ∈ range (b ^ m), ∑ _h ∈ Fintype.piFinset (fun _ : Fin t => range (b ^ m)), (1 : ℝ) := by
          refine Finset.sum_le_sum fun v _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
          rw [norm_prod]
          refine le_of_eq (Finset.prod_eq_one fun ω _ => ?_)
          rw [norm_conjPow, norm_e]
      _ = (b : ℝ) ^ m * ((b : ℝ) ^ m) ^ t := by
          simp [Fintype.card_piFinset]
      _ = (b : ℝ) ^ (m * (t + 1)) := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
  calc ((b : ℝ) ^ (m * (t + 1)))⁻¹ *
        ‖∑ v ∈ range (b ^ m), ∑ h ∈ Fintype.piFinset (fun _ : Fin t => range (b ^ m)),
          ∏ ω : Fin t → Bool, conjPow (cubeWeight ω)
            (e (γ * (sbNat b ((v + (∑ j : Fin t, if ω j then h j else 0) + c ω) % (b ^ m)) : ℝ)))‖
      ≤ ((b : ℝ) ^ (m * (t + 1)))⁻¹ * (b : ℝ) ^ (m * (t + 1)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 := inv_mul_cancel₀ (pow_ne_zero _ hb0)

/-- Connection between `gowersNormPow` on `ZMod (b^m)` and `carryCube b γ t m 0`. -/
lemma gowersNormPow_eq_carryCube_re (b : ℕ) (_hb : 2 ≤ b) (γ : ℝ) (t m : ℕ)
    [NeZero (b ^ m)] :
    gowersNormPow t (b ^ m) (fun v => e (γ * (sbNat b v.val : ℝ))) =
      (carryCube b γ t m (fun _ => 0)).re := by
  unfold gowersNormPow carryCube
  congr 1
  have hpow : (((b ^ m : ℕ) : ℂ) ^ (t + 1)) = (b : ℂ) ^ (m * (t + 1)) := by
    push_cast; rw [← pow_mul]
  rw [hpow]
  congr 1
  set L := b ^ m
  have : NeZero L := ‹NeZero (b ^ m)›
  have hsum_x : ∀ F : ZMod L → ℂ, ∑ x : ZMod L, F x = ∑ v ∈ range L, F (v : ZMod L) := by
    intro F
    refine Finset.sum_nbij' (fun x => x.val) (fun v => (v : ZMod L)) ?_ ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_range.2 (ZMod.val_lt x)
    · intro v _; exact Finset.mem_univ _
    · intro x _; exact ZMod.natCast_zmod_val x
    · intro v hv; exact ZMod.val_natCast_of_lt (Finset.mem_range.1 hv)
    · intro x _; congr 1; exact (ZMod.natCast_zmod_val x).symm
  rw [hsum_x]
  refine Finset.sum_congr rfl fun v _ => ?_
  refine Finset.sum_nbij' (fun (h : Fin t → ZMod L) j => (h j).val)
    (fun (h : Fin t → ℕ) j => (h j : ZMod L)) ?_ ?_ ?_ ?_ ?_
  · intro h _; simp only [Fintype.mem_piFinset, mem_range]; intro j; exact ZMod.val_lt (h j)
  · intro h _; exact Finset.mem_univ _
  · intro h _; funext j; exact ZMod.natCast_zmod_val (h j)
  · intro h hh
    simp only [Fintype.mem_piFinset, mem_range] at hh
    funext j; exact ZMod.val_natCast_of_lt (hh j)
  · intro h _
    refine Finset.prod_congr rfl fun ω _ => ?_
    have hdot : dotZ ω h = (((∑ j : Fin t, if ω j = true then (h j).val else 0) : ℕ) : ZMod L) := by
      unfold dotZ
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · exact (ZMod.natCast_zmod_val (h j)).symm
      · simp
    have hval : ((v : ZMod L) + dotZ ω h).val =
        (v + (∑ j : Fin t, if ω j = true then (h j).val else 0) + 0) % L := by
      rw [hdot, ← Nat.cast_add, add_zero, ZMod.val_natCast]
    dsimp only
    rw [hval]

/-- Carry-automaton block recursion: splitting `m₁ + m₂` digits into low `m₁` digits and high `m₂`
digits. -/
theorem carryCube_add (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (t m₁ m₂ : ℕ) (c : (Fin t → Bool) → ℕ) :
    carryCube b γ t (m₁ + m₂) c =
      ((b : ℂ) ^ (m₁ * (t + 1)))⁻¹ *
        ∑ v₁ ∈ range (b ^ m₁), ∑ h₁ ∈ Fintype.piFinset (fun _ : Fin t => range (b ^ m₁)),
          (∏ ω : Fin t → Bool,
            conjPow (cubeWeight ω)
              (e (γ * (sbNat b ((v₁ + (∑ j : Fin t, if ω j then h₁ j else 0) + c ω) % (b ^ m₁)) : ℝ)))) *
          carryCube b γ t m₂
            (fun ω => (v₁ + (∑ j : Fin t, if ω j then h₁ j else 0) + c ω) / (b ^ m₁)) := by
  have hb1 : 0 < b ^ m₁ := pow_pos (by omega) m₁
  have hb2 : 0 < b ^ m₂ := pow_pos (by omega) m₂
  -- Bijection `range (b^(m₁ + m₂)) ≃ range (b^m₁) × range (b^m₂)` via `v = v₁ + b^m₁ * v₂`
  have hsplit_nat : ∀ F : ℕ → ℂ, ∑ v ∈ range (b ^ (m₁ + m₂)), F v =
      ∑ v₁ ∈ range (b ^ m₁), ∑ v₂ ∈ range (b ^ m₂), F (v₁ + b ^ m₁ * v₂) := by
    intro F
    rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun v => (v % b ^ m₁, v / b ^ m₁))
      (fun p => p.1 + b ^ m₁ * p.2) ?_ ?_ ?_ ?_ ?_
    · intro v hv
      simp only [mem_range, mem_product] at hv ⊢
      refine ⟨Nat.mod_lt v hb1, ?_⟩
      rw [Nat.div_lt_iff_lt_mul hb1]
      simpa [pow_add, mul_comm] using hv
    · intro p hp
      simp only [mem_product, mem_range] at hp ⊢
      rw [pow_add]
      have h1 : p.2 + 1 ≤ b ^ m₂ := hp.2
      calc p.1 + b ^ m₁ * p.2 < b ^ m₁ + b ^ m₁ * p.2 := Nat.add_lt_add_right hp.1 _
        _ = b ^ m₁ * (p.2 + 1) := by ring
        _ ≤ b ^ m₁ * b ^ m₂ := Nat.mul_le_mul_left _ h1
    · intro v _; exact Nat.mod_add_div v (b ^ m₁)
    · intro p hp
      simp only [mem_product, mem_range] at hp
      ext
      · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1]
      · rw [Nat.add_mul_div_left _ _ hb1, Nat.div_eq_of_lt hp.1, zero_add]
    · intro v _; congr 1; exact (Nat.mod_add_div v (b ^ m₁)).symm
  have hsplit_pi : ∀ G : (Fin t → ℕ) → ℂ,
      ∑ h ∈ Fintype.piFinset (fun _ : Fin t => range (b ^ (m₁ + m₂))), G h =
      ∑ h₁ ∈ Fintype.piFinset (fun _ : Fin t => range (b ^ m₁)),
      ∑ h₂ ∈ Fintype.piFinset (fun _ : Fin t => range (b ^ m₂)),
        G (fun j => h₁ j + b ^ m₁ * h₂ j) := by
    intro G
    rw [← Finset.sum_product']
    refine Finset.sum_nbij'
      (fun h => (fun j => h j % b ^ m₁, fun j => h j / b ^ m₁))
      (fun p j => p.1 j + b ^ m₁ * p.2 j) ?_ ?_ ?_ ?_ ?_
    · intro h hh
      simp only [Fintype.mem_piFinset, mem_range, mem_product] at hh ⊢
      refine ⟨fun j => Nat.mod_lt _ hb1, fun j => ?_⟩
      rw [Nat.div_lt_iff_lt_mul hb1]
      simpa [pow_add, mul_comm] using hh j
    · intro p hp
      simp only [mem_product, Fintype.mem_piFinset, mem_range] at hp ⊢
      intro j
      rw [pow_add]
      have h1 : p.2 j + 1 ≤ b ^ m₂ := hp.2 j
      calc p.1 j + b ^ m₁ * p.2 j < b ^ m₁ + b ^ m₁ * p.2 j := Nat.add_lt_add_right (hp.1 j) _
        _ = b ^ m₁ * (p.2 j + 1) := by ring
        _ ≤ b ^ m₁ * b ^ m₂ := Nat.mul_le_mul_left _ h1
    · intro h _; funext j; exact Nat.mod_add_div (h j) (b ^ m₁)
    · intro p hp
      simp only [mem_product, Fintype.mem_piFinset, mem_range] at hp
      ext j
      · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hp.1 j)]
      · dsimp only; rw [Nat.add_mul_div_left _ _ hb1, Nat.div_eq_of_lt (hp.1 j), zero_add]
    · intro h _; congr 1; funext j; exact (Nat.mod_add_div (h j) (b ^ m₁)).symm
  unfold carryCube
  rw [hsplit_nat]
  simp_rw [hsplit_pi]
  -- Swap `v₂` and `h₁`, then factor out low-digit product
  have hfact : ∀ (v₁ : ℕ) (h₁ : Fin t → ℕ) (v₂ : ℕ) (h₂ : Fin t → ℕ),
      (∏ ω : Fin t → Bool, conjPow (cubeWeight ω)
        (e (γ * (sbNat b ((v₁ + b ^ m₁ * v₂ +
          (∑ j : Fin t, if ω j = true then h₁ j + b ^ m₁ * h₂ j else 0) + c ω) % b ^ (m₁ + m₂)) : ℝ)))) =
      (∏ ω : Fin t → Bool, conjPow (cubeWeight ω)
        (e (γ * (sbNat b ((v₁ + (∑ j : Fin t, if ω j = true then h₁ j else 0) + c ω) % b ^ m₁) : ℝ)))) *
      (∏ ω : Fin t → Bool, conjPow (cubeWeight ω)
        (e (γ * (sbNat b ((v₂ + (∑ j : Fin t, if ω j = true then h₂ j else 0) +
          (v₁ + (∑ j : Fin t, if ω j = true then h₁ j else 0) + c ω) / b ^ m₁) % b ^ m₂) : ℝ)))) := by
    intro v₁ h₁ v₂ h₂
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ω _ => ?_
    set L := v₁ + (∑ j : Fin t, if ω j = true then h₁ j else 0) + c ω
    set H := v₂ + (∑ j : Fin t, if ω j = true then h₂ j else 0)
    have hsum_eq : v₁ + b ^ m₁ * v₂ +
        (∑ j : Fin t, if ω j = true then h₁ j + b ^ m₁ * h₂ j else 0) + c ω =
        L % b ^ m₁ + b ^ m₁ * (H + L / b ^ m₁) := by
      have hdot : (∑ j : Fin t, if ω j = true then h₁ j + b ^ m₁ * h₂ j else 0) =
          (∑ j : Fin t, if ω j = true then h₁ j else 0) +
          b ^ m₁ * (∑ j : Fin t, if ω j = true then h₂ j else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      have hdiv := Nat.mod_add_div L (b ^ m₁)
      have hLHS : v₁ + b ^ m₁ * v₂ +
          (∑ j : Fin t, if ω j = true then h₁ j + b ^ m₁ * h₂ j else 0) + c ω = L + b ^ m₁ * H := by
        rw [hdot]; simp only [L, H]; ring
      rw [hLHS]; linarith
    have hmod_eq : (L % b ^ m₁ + b ^ m₁ * (H + L / b ^ m₁)) % b ^ (m₁ + m₂) =
        L % b ^ m₁ + b ^ m₁ * ((H + L / b ^ m₁) % b ^ m₂) := by
      rw [pow_add]
      set r := L % b ^ m₁
      set q := H + L / b ^ m₁
      have hr : r < b ^ m₁ := Nat.mod_lt L hb1
      have hq := Nat.mod_add_div q (b ^ m₂)
      have hrew : r + b ^ m₁ * q = (r + b ^ m₁ * (q % b ^ m₂)) + (b ^ m₁ * b ^ m₂) * (q / b ^ m₂) := by
        calc r + b ^ m₁ * q = r + b ^ m₁ * (q % b ^ m₂ + b ^ m₂ * (q / b ^ m₂)) := by rw [hq]
          _ = (r + b ^ m₁ * (q % b ^ m₂)) + (b ^ m₁ * b ^ m₂) * (q / b ^ m₂) := by ring
      rw [hrew, Nat.add_mul_mod_self_left]
      apply Nat.mod_eq_of_lt
      have hqlt : q % b ^ m₂ + 1 ≤ b ^ m₂ := Nat.mod_lt q hb2
      calc r + b ^ m₁ * (q % b ^ m₂) < b ^ m₁ + b ^ m₁ * (q % b ^ m₂) := Nat.add_lt_add_right hr _
        _ = b ^ m₁ * (q % b ^ m₂ + 1) := by ring
        _ ≤ b ^ m₁ * b ^ m₂ := Nat.mul_le_mul_left _ hqlt
    rw [hsum_eq, hmod_eq, sbNat_add_mul_pow b hb m₁ (L % b ^ m₁) ((H + L / b ^ m₁) % b ^ m₂) (Nat.mod_lt L hb1)]
    push_cast
    rw [mul_add, e_add]
    unfold conjPow
    split_ifs
    · rfl
    · exact map_mul (starRingEnd ℂ) _ _
  have hpow_mul : ((b : ℂ) ^ ((m₁ + m₂) * (t + 1)))⁻¹ =
      ((b : ℂ) ^ (m₁ * (t + 1)))⁻¹ * ((b : ℂ) ^ (m₂ * (t + 1)))⁻¹ := by
    rw [add_mul, pow_add, mul_inv]
  rw [hpow_mul, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v₁ _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h₁ _ => ?_
  simp_rw [hfact, ← Finset.mul_sum]
  ring

/-! ### Explicit two-path contraction over `m_* = 2a + 2` digits -/

/-- Block length `m_* = 2a + 2` where `a = Nat.log b t + 1` (so `b^a > t`). -/
def cubeBlockLen (b t : ℕ) : ℕ := 2 * (Nat.log b t + 1) + 2

/-- Contraction deficit `η = (2 - ‖1 + e((b - 1)γ)‖) / b^{(t+1) m_*}`. -/
noncomputable def cubeDeficit (b : ℕ) (γ : ℝ) (t : ℕ) : ℝ :=
  (2 - ‖1 + e (((b : ℝ) - 1) * γ)‖) / (b : ℝ) ^ (cubeBlockLen b t * (t + 1))

lemma cubeDeficit_pos (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (t : ℕ) :
    0 < cubeDeficit b γ t := by
  unfold cubeDeficit
  apply div_pos
  · linarith [norm_one_add_e_lt_two hγ]
  · exact pow_pos (by exact_mod_cast (by omega : 0 < b)) _

lemma cubeDeficit_le_one (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (t : ℕ) :
    cubeDeficit b γ t ≤ 1 := by
  unfold cubeDeficit
  have hden : (2 : ℝ) ≤ (b : ℝ) ^ (cubeBlockLen b t * (t + 1)) := by
    have h1 : 1 ≤ cubeBlockLen b t * (t + 1) := by
      unfold cubeBlockLen; nlinarith
    calc (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      _ = (b : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (b : ℝ) ^ (cubeBlockLen b t * (t + 1)) := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ b)) h1
  rw [div_le_one (by linarith)]
  linarith [norm_nonneg (1 + e (((b : ℝ) - 1) * γ))]

/-- Carry-bound invariant: if `c ω ≤ t` for all `ω`, then the next carry also satisfies `c' ω ≤ t`. -/
lemma nextCarry_le (b : ℕ) (hb : 2 ≤ b) (t m : ℕ) (c : (Fin t → Bool) → ℕ)
    (hc : ∀ ω, c ω ≤ t) (v : ℕ) (hv : v < b ^ m) (h : Fin t → ℕ) (hh : ∀ j, h j < b ^ m)
    (ω : Fin t → Bool) :
    (v + (∑ j : Fin t, if ω j = true then h j else 0) + c ω) / b ^ m ≤ t := by
  have hbm : 0 < b ^ m := pow_pos (by omega) m
  have hsum : (∑ j : Fin t, if ω j = true then h j else 0) ≤ t * (b ^ m - 1) := by
    calc (∑ j : Fin t, if ω j = true then h j else 0)
        ≤ ∑ _j : Fin t, (b ^ m - 1) := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs
          · have := hh j; omega
          · omega
      _ = t * (b ^ m - 1) := by simp
  have htot : v + (∑ j : Fin t, if ω j = true then h j else 0) + c ω < (t + 1) * b ^ m := by
    have hcω := hc ω
    have h1 : t * (b ^ m - 1) + t = t * b ^ m := by
      have : b ^ m - 1 + 1 = b ^ m := by omega
      calc t * (b ^ m - 1) + t = t * (b ^ m - 1 + 1) := by ring
        _ = t * b ^ m := by rw [this]
    have h2 : (t + 1) * b ^ m = b ^ m + t * b ^ m := by ring
    omega
  exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hbm).2 (by simpa [mul_comm] using htot))

/-- Core two-path contraction step over `m_* = cubeBlockLen b t` digits. -/
theorem carryCube_step_contract (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (t : ℕ) (ht : 2 ≤ t)
    (m' : ℕ) (M : ℝ) (hM : ∀ c', (∀ ω, c' ω ≤ t) → ‖carryCube b γ t m' c'‖ ≤ M)
    (hM0 : 0 ≤ M) (c : (Fin t → Bool) → ℕ) (hc : ∀ ω, c ω ≤ t) :
    ‖carryCube b γ t (cubeBlockLen b t + m') c‖ ≤ (1 - cubeDeficit b γ t) * M := by
  set a := Nat.log b t + 1 with ha_def
  set mstar := cubeBlockLen b t with hmstar_def
  have hba : t < b ^ a := Nat.lt_pow_succ_log_self (by omega) t
  have hb0 : 0 < b := by omega
  have hba0 : 0 < b ^ a := pow_pos hb0 a
  have hmstar_eq : mstar = a + (a + 2) := by
    rw [hmstar_def, cubeBlockLen]; omega
  -- Define the two special tuples `(v₁, h₁)` in `range (b^mstar) × piFinset (range (b^mstar))`
  set vP1 : ℕ := b ^ a * (b ^ a - t)
  set vP2 : ℕ := b ^ a * (b ^ (a + 1) - t)
  set hP : Fin t → ℕ := fun _ => b ^ a
  have hvP1_lt : vP1 < b ^ mstar := by
    rw [hmstar_eq, pow_add]
    refine Nat.mul_lt_mul_of_pos_left ?_ hba0
    calc b ^ a - t ≤ b ^ a := Nat.sub_le _ _
      _ < b ^ (a + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hvP2_lt : vP2 < b ^ mstar := by
    rw [hmstar_eq, pow_add]
    refine Nat.mul_lt_mul_of_pos_left ?_ hba0
    calc b ^ (a + 1) - t ≤ b ^ (a + 1) := Nat.sub_le _ _
      _ < b ^ (a + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hhP_lt : ∀ j : Fin t, hP j < b ^ mstar := by
    intro _
    exact Nat.pow_lt_pow_right (by omega) (by rw [hmstar_eq]; omega)
  have hvP_ne : vP1 ≠ vP2 := by
    intro heq
    have h1 : b ^ a - t = b ^ (a + 1) - t := Nat.eq_of_mul_eq_mul_left hba0 heq
    have hlt : b ^ a < b ^ (a + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  -- Check both paths have next carry `= 0`
  have hdot_hP : ∀ ω : Fin t → Bool, (∑ j : Fin t, if ω j = true then hP j else 0) =
      b ^ a * cubeWeight ω := by
    intro ω
    unfold cubeWeight
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcw_le : ∀ ω : Fin t → Bool, cubeWeight ω ≤ t := by
    intro ω; unfold cubeWeight
    calc (Finset.univ.filter (fun i : Fin t => ω i = true)).card ≤ (Finset.univ : Finset (Fin t)).card :=
          Finset.card_filter_le _ _
      _ = t := by simp
  have hP1_lt_mstar : ∀ ω, vP1 + (∑ j : Fin t, if ω j = true then hP j else 0) + c ω < b ^ mstar := by
    intro ω
    rw [hdot_hP, hmstar_eq]
    have h1 : vP1 + b ^ a * cubeWeight ω = b ^ a * (b ^ a - t + cubeWeight ω) := by
      simp only [vP1]; ring
    rw [h1, pow_add b a (a + 2)]
    have h2 : b ^ a - t + cubeWeight ω ≤ b ^ a := by have := hcw_le ω; omega
    have hcω : c ω < b ^ a := lt_of_le_of_lt (hc ω) hba
    have h3 : b ^ a + 1 ≤ b ^ (a + 2) := by
      have : b ^ a < b ^ (a + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    calc b ^ a * (b ^ a - t + cubeWeight ω) + c ω
        < b ^ a * b ^ a + b ^ a := Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ h2) hcω
      _ = b ^ a * (b ^ a + 1) := by ring
      _ ≤ b ^ a * b ^ (a + 2) := Nat.mul_le_mul_left _ h3
  have hP2_lt_mstar : ∀ ω, vP2 + (∑ j : Fin t, if ω j = true then hP j else 0) + c ω < b ^ mstar := by
    intro ω
    rw [hdot_hP, hmstar_eq]
    have h1 : vP2 + b ^ a * cubeWeight ω = b ^ a * (b ^ (a + 1) - t + cubeWeight ω) := by
      simp only [vP2]; ring
    rw [h1, pow_add b a (a + 2)]
    have h2 : b ^ (a + 1) - t + cubeWeight ω ≤ b ^ (a + 1) := by
      have := hcw_le ω
      have hta1 : t ≤ b ^ (a + 1) := le_of_lt (lt_trans hba (Nat.pow_lt_pow_right (by omega) (by omega)))
      omega
    have hcω : c ω < b ^ a := lt_of_le_of_lt (hc ω) hba
    have h3 : b ^ (a + 1) + 1 ≤ b ^ (a + 2) := by
      have : b ^ (a + 1) < b ^ (a + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    calc b ^ a * (b ^ (a + 1) - t + cubeWeight ω) + c ω
        < b ^ a * b ^ (a + 1) + b ^ a := Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ h2) hcω
      _ = b ^ a * (b ^ (a + 1) + 1) := by ring
      _ ≤ b ^ a * b ^ (a + 2) := Nat.mul_le_mul_left _ h3
  -- Define the per-tuple summand `T(v, h)`
  set Sset : Finset (ℕ × (Fin t → ℕ)) :=
    range (b ^ mstar) ×ˢ Fintype.piFinset (fun _ : Fin t => range (b ^ mstar))
  set T : ℕ × (Fin t → ℕ) → ℂ := fun p =>
    (∏ ω : Fin t → Bool, conjPow (cubeWeight ω)
      (e (γ * (sbNat b ((p.1 + (∑ j : Fin t, if ω j = true then p.2 j else 0) + c ω) % b ^ mstar) : ℝ)))) *
    carryCube b γ t m'
      (fun ω => (p.1 + (∑ j : Fin t, if ω j = true then p.2 j else 0) + c ω) / b ^ mstar)
  have hT_le : ∀ p ∈ Sset, ‖T p‖ ≤ M := by
    intro p hp
    simp only [Sset, mem_product, mem_range, Fintype.mem_piFinset] at hp
    simp only [T, norm_mul, norm_prod]
    have hprod1 : ∏ ω : Fin t → Bool,
        ‖conjPow (cubeWeight ω)
          (e (γ * (sbNat b ((p.1 + (∑ j : Fin t, if ω j = true then p.2 j else 0) + c ω) % b ^ mstar) : ℝ)))‖ = 1 := by
      refine Finset.prod_eq_one fun ω _ => ?_
      rw [norm_conjPow, norm_e]
    rw [hprod1, one_mul]
    exact hM _ (fun ω => nextCarry_le b hb t mstar c hc p.1 hp.1 p.2 hp.2 ω)
  -- Phase ratio between `T (vP2, hP)` and `T (vP1, hP)`
  have hpair_norm : ‖T (vP1, hP) + T (vP2, hP)‖ ≤ ‖1 + e (((b : ℝ) - 1) * γ)‖ * M := by
    have hdiv1 : (fun ω => (vP1 + (∑ j : Fin t, if ω j = true then hP j else 0) + c ω) / b ^ mstar) =
        fun _ => 0 := by
      funext ω; exact Nat.div_eq_of_lt (hP1_lt_mstar ω)
    have hdiv2 : (fun ω => (vP2 + (∑ j : Fin t, if ω j = true then hP j else 0) + c ω) / b ^ mstar) =
        fun _ => 0 := by
      funext ω; exact Nat.div_eq_of_lt (hP2_lt_mstar ω)
    -- Compute the digit-sum difference at each `ω`
    have hsb_diff : ∀ ω : Fin t → Bool,
        (sbNat b ((vP2 + (∑ j : Fin t, if ω j = true then hP j else 0) + c ω) % b ^ mstar) : ℝ) =
        (sbNat b ((vP1 + (∑ j : Fin t, if ω j = true then hP j else 0) + c ω) % b ^ mstar) : ℝ) +
          if ω = fun _ => true then 0 else ((b : ℝ) - 1) := by
      intro ω
      rw [Nat.mod_eq_of_lt (hP1_lt_mstar ω), Nat.mod_eq_of_lt (hP2_lt_mstar ω)]
      rw [hdot_hP]
      have hcω : c ω < b ^ a := lt_of_le_of_lt (hc ω) hba
      have h1 : vP1 + b ^ a * cubeWeight ω + c ω = c ω + b ^ a * (b ^ a - t + cubeWeight ω) := by
        simp only [vP1]; ring
      have h2 : vP2 + b ^ a * cubeWeight ω + c ω = c ω + b ^ a * (b ^ (a + 1) - t + cubeWeight ω) := by
        simp only [vP2]; ring
      rw [h1, h2, sbNat_add_mul_pow b hb a (c ω) _ hcω, sbNat_add_mul_pow b hb a (c ω) _ hcω]
      by_cases htop : ω = fun _ => true
      · subst htop
        have hcw_top : cubeWeight (fun _ : Fin t => true) = t := by
          unfold cubeWeight; simp
        rw [hcw_top, Nat.sub_add_cancel (le_of_lt hba),
          Nat.sub_add_cancel (le_of_lt (lt_trans hba (Nat.pow_lt_pow_right (by omega) (by omega)))),
          sbNat_pow b hb a, sbNat_pow b hb (a + 1)]
        simp
      · have hcw_lt : cubeWeight ω < t := by
          unfold cubeWeight
          have hne : (Finset.univ.filter (fun i : Fin t => ω i = true)) ≠ Finset.univ := by
            intro h
            apply htop; funext i
            have hi : i ∈ Finset.univ.filter (fun i : Fin t => ω i = true) := by
              rw [h]; exact Finset.mem_univ i
            exact (Finset.mem_filter.1 hi).2
          have hss : Finset.univ.filter (fun i : Fin t => ω i = true) ⊂ Finset.univ :=
            Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, hne⟩
          simpa using Finset.card_lt_card hss
        set k := t - cubeWeight ω with hk_def
        have hk1 : 1 ≤ k := by omega
        have hka : k ≤ b ^ a := by omega
        have hsub1 : b ^ a - t + cubeWeight ω = b ^ a - k := by omega
        have hsub2 : b ^ (a + 1) - t + cubeWeight ω = b ^ (a + 1) - k := by
          have : t ≤ b ^ (a + 1) := le_of_lt (lt_trans hba (Nat.pow_lt_pow_right (by omega) (by omega)))
          omega
        rw [hsub1, hsub2, sbNat_pow_succ_sub b hb a k hk1 hka]
        simp only [htop, ↓reduceIte]
        have hb1R : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
          have : 1 ≤ b := by omega
          exact Nat.cast_sub this
        push_cast [hb1R]; ring
    -- Factor out the phase ratio
    have hphase_eq :
        (∏ ω : Fin t → Bool, conjPow (cubeWeight ω)
          (e (γ * (sbNat b ((vP2 + (∑ j : Fin t, if ω j = true then hP j else 0) + c ω) % b ^ mstar) : ℝ)))) =
        e (-((-1 : ℝ) ^ t) * (((b : ℝ) - 1) * γ)) *
        (∏ ω : Fin t → Bool, conjPow (cubeWeight ω)
          (e (γ * (sbNat b ((vP1 + (∑ j : Fin t, if ω j = true then hP j else 0) + c ω) % b ^ mstar) : ℝ)))) := by
      simp_rw [conjPow_e, hsb_diff]
      have hfactor : ∀ ω : Fin t → Bool,
          e ((-1 : ℝ) ^ cubeWeight ω * (γ * ((sbNat b ((vP1 + (∑ j : Fin t, if ω j = true then hP j else 0) + c ω) % b ^ mstar) : ℝ) +
            if ω = fun _ => true then 0 else (b : ℝ) - 1))) =
          e ((-1 : ℝ) ^ cubeWeight ω * (γ * (if ω = fun _ => true then 0 else (b : ℝ) - 1))) *
          e ((-1 : ℝ) ^ cubeWeight ω * (γ * (sbNat b ((vP1 + (∑ j : Fin t, if ω j = true then hP j else 0) + c ω) % b ^ mstar) : ℝ))) := by
        intro ω; rw [← e_add]; congr 1; ring
      simp_rw [hfactor]
      rw [Finset.prod_mul_distrib]
      congr 1
      have hprod_e : ∀ (s : Finset (Fin t → Bool)) (g : (Fin t → Bool) → ℝ),
          ∏ ω ∈ s, e (g ω) = e (∑ ω ∈ s, g ω) := by
        intro s g
        induction s using Finset.induction_on with
        | empty => simp [e_zero]
        | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, e_add]
      rw [hprod_e]
      congr 1
      have hsum_alt := sum_neg_one_pow_cubeWeight t (by omega)
      have hcw_top : cubeWeight (fun _ : Fin t => true) = t := by unfold cubeWeight; simp
      have hsplit_sum :
          (∑ ω : Fin t → Bool, (-1 : ℝ) ^ cubeWeight ω * (γ * (if ω = fun _ => true then 0 else (b : ℝ) - 1))) =
          (∑ ω : Fin t → Bool, (-1 : ℝ) ^ cubeWeight ω * (γ * ((b : ℝ) - 1))) -
            (-1 : ℝ) ^ t * (γ * ((b : ℝ) - 1)) := by
        have hpt : ∀ ω : Fin t → Bool,
            (-1 : ℝ) ^ cubeWeight ω * (γ * (if ω = fun _ => true then 0 else (b : ℝ) - 1)) =
            (-1 : ℝ) ^ cubeWeight ω * (γ * ((b : ℝ) - 1)) -
              if ω = fun _ => true then (-1 : ℝ) ^ t * (γ * ((b : ℝ) - 1)) else 0 := by
          intro ω; split_ifs with h
          · subst h; rw [hcw_top]; ring
          · ring
        simp_rw [hpt]
        rw [Finset.sum_sub_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsplit_sum, ← Finset.sum_mul, hsum_alt, zero_mul]
      ring
    simp only [T, hdiv1, hdiv2, hphase_eq]
    have hcomb :
        (∏ ω : Fin t → Bool, conjPow (cubeWeight ω)
          (e (γ * (sbNat b ((vP1 + (∑ j : Fin t, if ω j = true then hP j else 0) + c ω) % b ^ mstar) : ℝ)))) *
          carryCube b γ t m' (fun _ => 0) +
        e (-((-1 : ℝ) ^ t) * (((b : ℝ) - 1) * γ)) *
          (∏ ω : Fin t → Bool, conjPow (cubeWeight ω)
            (e (γ * (sbNat b ((vP1 + (∑ j : Fin t, if ω j = true then hP j else 0) + c ω) % b ^ mstar) : ℝ)))) *
          carryCube b γ t m' (fun _ => 0) =
        (1 + e (-((-1 : ℝ) ^ t) * (((b : ℝ) - 1) * γ))) *
          ((∏ ω : Fin t → Bool, conjPow (cubeWeight ω)
            (e (γ * (sbNat b ((vP1 + (∑ j : Fin t, if ω j = true then hP j else 0) + c ω) % b ^ mstar) : ℝ)))) *
          carryCube b γ t m' (fun _ => 0)) := by ring
    rw [hcomb, norm_mul, norm_mul, norm_prod]
    have hprod1 : ∏ ω : Fin t → Bool,
        ‖conjPow (cubeWeight ω)
          (e (γ * (sbNat b ((vP1 + (∑ j : Fin t, if ω j = true then hP j else 0) + c ω) % b ^ mstar) : ℝ)))‖ = 1 := by
      refine Finset.prod_eq_one fun ω _ => ?_
      rw [norm_conjPow, norm_e]
    rw [hprod1, one_mul]
    have hnorm_e_pm : ‖1 + e (-((-1 : ℝ) ^ t) * (((b : ℝ) - 1) * γ))‖ =
        ‖1 + e (((b : ℝ) - 1) * γ)‖ := by
      rcases Nat.even_or_odd t with htE | htO
      · rw [htE.neg_one_pow]; simpa using norm_one_add_e_neg (((b : ℝ) - 1) * γ)
      · rw [htO.neg_one_pow]; simp
    rw [hnorm_e_pm]
    exact mul_le_mul_of_nonneg_left (hM (fun _ => 0) (fun _ => Nat.zero_le t)) (norm_nonneg _)
  -- Combine the paired terms and the remaining `b^{mstar(t+1)} - 2` terms
  rw [carryCube_add b hb γ t mstar m' c]
  have hsum_prod : (∑ v₁ ∈ range (b ^ mstar), ∑ h₁ ∈ Fintype.piFinset (fun _ : Fin t => range (b ^ mstar)),
      T (v₁, h₁)) = ∑ p ∈ Sset, T p := by
    dsimp only [Sset]
    rw [← Finset.sum_product]
  change ‖((b : ℂ) ^ (mstar * (t + 1)))⁻¹ *
    ∑ v₁ ∈ range (b ^ mstar), ∑ h₁ ∈ Fintype.piFinset (fun _ : Fin t => range (b ^ mstar)),
      T (v₁, h₁)‖ ≤ _
  rw [hsum_prod, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have hp1_mem : (vP1, hP) ∈ Sset := by
    simp only [Sset, mem_product, mem_range, Fintype.mem_piFinset]
    exact ⟨hvP1_lt, hhP_lt⟩
  have hp2_mem : (vP2, hP) ∈ Sset := by
    simp only [Sset, mem_product, mem_range, Fintype.mem_piFinset]
    exact ⟨hvP2_lt, hhP_lt⟩
  have hp_ne : (vP1, hP) ≠ (vP2, hP) := fun h => hvP_ne (congr_arg Prod.fst h)
  set P2 : Finset (ℕ × (Fin t → ℕ)) := {(vP1, hP), (vP2, hP)}
  have hP2_sub : P2 ⊆ Sset := by
    intro p hp; simp only [P2, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  have hsum_split : ∑ p ∈ Sset, T p = (T (vP1, hP) + T (vP2, hP)) + ∑ p ∈ Sset \ P2, T p := by
    rw [← Finset.sum_sdiff hP2_sub, add_comm]
    congr 1
    rw [Finset.sum_pair hp_ne]
  have hSset_card : Sset.card = b ^ (mstar * (t + 1)) := by
    simp only [Sset, Finset.card_product, Finset.card_range, Fintype.card_piFinset]
    simp [← pow_mul, ← pow_add, mul_add]
    ring
  have hP2_card : P2.card = 2 := Finset.card_pair hp_ne
  have hdiff_card : ((Sset \ P2).card : ℝ) = (b : ℝ) ^ (mstar * (t + 1)) - 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 hP2_sub, hSset_card, hP2_card]
    have h2le : 2 ≤ b ^ (mstar * (t + 1)) := by
      have : 1 ≤ mstar * (t + 1) := by rw [hmstar_eq]; nlinarith
      calc 2 ≤ b := hb
        _ = b ^ 1 := (pow_one b).symm
        _ ≤ b ^ (mstar * (t + 1)) := Nat.pow_le_pow_right hb0 this
    rw [Nat.cast_sub h2le]; push_cast; rfl
  have hnorm_tot : ‖∑ p ∈ Sset, T p‖ ≤
      (‖1 + e (((b : ℝ) - 1) * γ)‖ + ((b : ℝ) ^ (mstar * (t + 1)) - 2)) * M := by
    rw [hsum_split]
    refine (norm_add_le _ _).trans ?_
    have hrest : ‖∑ p ∈ Sset \ P2, T p‖ ≤ ((Sset \ P2).card : ℝ) * M := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ p ∈ Sset \ P2, ‖T p‖ ≤ ∑ _p ∈ Sset \ P2, M :=
            Finset.sum_le_sum fun p hp => hT_le p (Finset.sdiff_subset hp)
        _ = ((Sset \ P2).card : ℝ) * M := by simp [nsmul_eq_mul]
    rw [hdiff_card] at hrest
    linarith
  have hbN_pos : (0 : ℝ) < (b : ℝ) ^ (mstar * (t + 1)) :=
    pow_pos (by exact_mod_cast hb0) _
  calc ((b : ℝ) ^ (mstar * (t + 1)))⁻¹ * ‖∑ p ∈ Sset, T p‖
      ≤ ((b : ℝ) ^ (mstar * (t + 1)))⁻¹ *
          ((‖1 + e (((b : ℝ) - 1) * γ)‖ + ((b : ℝ) ^ (mstar * (t + 1)) - 2)) * M) :=
        mul_le_mul_of_nonneg_left hnorm_tot (by positivity)
    _ = (1 - cubeDeficit b γ t) * M := by
        unfold cubeDeficit
        field_simp [hbN_pos.ne']
        ring

/-- Inductive bound on `carryCube` over all `m : ℕ`. -/
theorem carryCube_bound (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (t : ℕ) (ht : 2 ≤ t) :
    ∀ (q r : ℕ) (c : (Fin t → Bool) → ℕ), (∀ ω, c ω ≤ t) →
      ‖carryCube b γ t (q * cubeBlockLen b t + r) c‖ ≤ (1 - cubeDeficit b γ t) ^ q := by
  intro q
  induction q with
  | zero =>
    intro r c _
    simp only [zero_mul, zero_add, pow_zero]
    exact norm_carryCube_le_one b hb γ t r c
  | succ q ih =>
    intro r c hc
    have heq : (q + 1) * cubeBlockLen b t + r = cubeBlockLen b t + (q * cubeBlockLen b t + r) := by
      ring
    rw [heq, pow_succ']
    have hnn : 0 ≤ (1 - cubeDeficit b γ t) ^ q :=
      pow_nonneg (sub_nonneg.2 (cubeDeficit_le_one b hb γ t)) q
    exact carryCube_step_contract b hb γ t ht (q * cubeBlockLen b t + r)
      ((1 - cubeDeficit b γ t) ^ q) (ih r) hnn c hc

/-- **Lemma `cube` (Paper 4 Appendix F, lines 803–827)**:
Explicit cyclic digit-cube contraction on `ℤ/b^mℤ` for every `b ≥ 2`, `(b - 1)γ ∉ ℤ`, `t ≥ 2`. -/
theorem cyclic_digit_cube_contraction (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (t : ℕ) (ht : 2 ≤ t) (m : ℕ) [NeZero (b ^ m)] :
    gowersNormPow t (b ^ m) (fun v => e (γ * (sbNat b v.val : ℝ))) ≤
      (1 - cubeDeficit b γ t) ^ (m / cubeBlockLen b t) := by
  rw [gowersNormPow_eq_carryCube_re b hb γ t m]
  refine (Complex.re_le_norm _).trans ?_
  have hdiv : m = (m / cubeBlockLen b t) * cubeBlockLen b t + m % cubeBlockLen b t := by
    rw [mul_comm]; exact (Nat.div_add_mod m (cubeBlockLen b t)).symm
  conv_lhs => rw [hdiv]
  exact carryCube_bound b hb γ t ht (m / cubeBlockLen b t) (m % cubeBlockLen b t)
    (fun _ => 0) (fun _ => Nat.zero_le t)

/-- Explicit power-saving form of Lemma `cube`: `C` and `δ > 0` depend ONLY on `b, γ, t`. -/
theorem cyclic_digit_cube_power_saving (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (t : ℕ) (ht : 2 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (m : ℕ) [NeZero (b ^ m)],
        gowersNormPow t (b ^ m) (fun v => e (γ * (sbNat b v.val : ℝ))) ≤
          C * ((b ^ m : ℕ) : ℝ) ^ (-δ) := by
  set η := cubeDeficit b γ t with hη_def
  set mstar := cubeBlockLen b t with hmstar_def
  have hη_pos : 0 < η := cubeDeficit_pos b hb γ hγ t
  have hη_lt1 : η < 1 := by
    unfold cubeDeficit at hη_def
    rw [hη_def, div_lt_one]
    · have hden : (2 : ℝ) < (b : ℝ) ^ (mstar * (t + 1)) := by
        have h2 : 2 ≤ mstar * (t + 1) := by unfold cubeBlockLen at hmstar_def; nlinarith
        calc (2 : ℝ) < 2 ^ 2 := by norm_num
          _ ≤ (b : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hb) 2
          _ ≤ (b : ℝ) ^ (mstar * (t + 1)) :=
            pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ b)) h2
      linarith [norm_nonneg (1 + e (((b : ℝ) - 1) * γ))]
    · exact pow_pos (by exact_mod_cast (by omega : 0 < b)) _
  have h1mη_pos : 0 < 1 - η := by linarith
  have h1mη_lt1 : 1 - η < 1 := by linarith
  have hmstar_pos : 0 < mstar := by unfold cubeBlockLen at hmstar_def; omega
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hlog_neg : Real.log (1 - η) < 0 := Real.log_neg h1mη_pos h1mη_lt1
  set δ : ℝ := -Real.log (1 - η) / ((mstar : ℝ) * Real.log (b : ℝ)) with hδ_def
  have hδ_pos : 0 < δ := by
    rw [hδ_def]; apply div_pos (by linarith) (mul_pos (by exact_mod_cast hmstar_pos) hlogb_pos)
  refine ⟨(1 - η)⁻¹, inv_pos.2 h1mη_pos, δ, hδ_pos, fun m _ => ?_⟩
  refine (cyclic_digit_cube_contraction b hb γ t ht m).trans ?_
  have hq : (m : ℝ) / (mstar : ℝ) - 1 ≤ (m / mstar : ℕ) := by
    have hdiv := Nat.div_add_mod m mstar
    have hmod : ((m % mstar : ℕ) : ℝ) < (mstar : ℝ) := by exact_mod_cast Nat.mod_lt m hmstar_pos
    have hcast : (m : ℝ) = (mstar : ℝ) * ((m / mstar : ℕ) : ℝ) + ((m % mstar : ℕ) : ℝ) := by
      exact_mod_cast hdiv.symm
    have hmstarR : (0 : ℝ) < mstar := by exact_mod_cast hmstar_pos
    rw [sub_le_iff_le_add, div_le_iff₀ hmstarR]
    linarith
  have h1 : (1 - η) ^ (m / mstar) = Real.exp (((m / mstar : ℕ) : ℝ) * Real.log (1 - η)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1mη_pos, mul_comm]
  have h2 : (1 - η)⁻¹ * ((b ^ m : ℕ) : ℝ) ^ (-δ) =
      Real.exp (((m : ℝ) / (mstar : ℝ) - 1) * Real.log (1 - η)) := by
    have hbm_pos : (0 : ℝ) < ((b ^ m : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega : 0 < b) m
    rw [Real.rpow_def_of_pos hbm_pos]
    have hinv : (1 - η)⁻¹ = Real.exp (-Real.log (1 - η)) := by
      rw [Real.exp_neg, Real.exp_log h1mη_pos]
    rw [hinv, ← Real.exp_add]
    congr 1
    have hlog_bm : Real.log ((b ^ m : ℕ) : ℝ) = (m : ℝ) * Real.log (b : ℝ) := by
      push_cast; rw [Real.log_pow]
    rw [hlog_bm, hδ_def]
    have hmstarR : (mstar : ℝ) ≠ 0 := by exact_mod_cast hmstar_pos.ne'
    field_simp [hmstarR, hlogb_pos.ne']
    ring
  rw [h1, h2]
  apply Real.exp_le_exp.2
  exact mul_le_mul_of_nonpos_right hq hlog_neg.le

end Q11602

#print axioms Q11602.cyclic_digit_cube_contraction
#print axioms Q11602.cyclic_digit_cube_power_saving
