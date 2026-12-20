/-
Q11915: Unconditional Lean 4 closure of `H4P.HL.UR.DC.CubeSingle` for degree d = 1
(Paper 4, Section 4, `lem:dual-insert` / `CubeSingle`).

Self-contained against Mathlib; reproduces exact frozen definitions from
`DigitSums/H4P/HL/UR/DCFinal.lean` and `DCLocal.lean`.
-/
import Mathlib

set_option maxHeartbeats 1600000

open scoped BigOperators
open Finset Polynomial

namespace IntMCLow1Q11915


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


/-- Gowers `U^s(ZMod L)` inner product of `2^s` functions `F : (Fin s → Bool) → ZMod L → ℂ`. -/
noncomputable def gowersIP (s L : ℕ) [NeZero L] (F : (Fin s → Bool) → ZMod L → ℂ) : ℂ :=
  ((L : ℂ) ^ (s + 1))⁻¹ * ∑ x : ZMod L, ∑ h : Fin s → ZMod L,
    ∏ ω : Fin s → Bool, conjPow (cubeWeight ω) (F ω (x + dotZ ω h))

/-! ### Basic lemmas on `e`, `conjPow`, `cubeWeight`, `dotZ` -/


lemma e_int (z : ℤ) : e (z : ℝ) = 1 := by
  unfold e
  rw [Complex.exp_eq_one_iff]
  exact ⟨z, by push_cast; ring⟩



lemma conjPow_mul (k : ℕ) (z w : ℂ) : conjPow k (z * w) = conjPow k z * conjPow k w := by
  unfold conjPow
  split_ifs
  · rfl
  · exact map_mul (starRingEnd ℂ) z w

lemma conjPow_succ (k : ℕ) (z : ℂ) : conjPow (k + 1) z = starRingEnd ℂ (conjPow k z) := by
  unfold conjPow
  by_cases hk : Even k
  · have hk1 : ¬ Even (k + 1) := by
      rw [Nat.even_add_one]; exact not_not.2 hk
    simp [hk, hk1]
  · have hk1 : Even (k + 1) := by
      rw [Nat.even_add_one]; exact hk
    simp [hk, hk1]

lemma conjPow_add (k₁ k₂ : ℕ) (z : ℂ) : conjPow (k₁ + k₂) z = conjPow k₁ (conjPow k₂ z) := by
  induction k₁ with
  | zero => simp [conjPow]
  | succ k₁ ih =>
    rw [Nat.succ_add, conjPow_succ, conjPow_succ, ih]



lemma cubeWeight_update_true {s : ℕ} (ω : Fin s → Bool) (k : Fin s) (hk : ω k = false) :
    cubeWeight (Function.update ω k true) = cubeWeight ω + 1 := by
  unfold cubeWeight
  have hset : Finset.univ.filter (fun i : Fin s => Function.update ω k true i = true) =
      insert k (Finset.univ.filter (fun i : Fin s => ω i = true)) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    by_cases hik : i = k
    · subst hik; simp [hk]
    · simp [hik, Function.update_of_ne]
  rw [hset, Finset.card_insert_of_notMem]
  simp [hk]

lemma dotZ_update_true {s L : ℕ} (ω : Fin s → Bool) (k : Fin s) (hk : ω k = false)
    (h : Fin s → ZMod L) :
    dotZ (Function.update ω k true) h = dotZ ω h + h k := by
  unfold dotZ
  have hpt : ∀ i : Fin s,
      (if Function.update ω k true i = true then h i else 0) =
      (if ω i = true then h i else 0) + (if i = k then h k else 0) := by
    intro i
    by_cases hik : i = k
    · subst hik; simp [hk]
    · simp [hik, Function.update_of_ne]
  simp_rw [hpt]
  rw [Finset.sum_add_distrib]
  simp

lemma dotZ_update_false_eq {s L : ℕ} (ω : Fin s → Bool) (k : Fin s) (hk : ω k = false)
    (h : Fin s → ZMod L) (a : ZMod L) :
    dotZ ω (Function.update h k a) = dotZ ω h := by
  unfold dotZ
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hik : i = k
  · subst hik; simp [hk]
  · simp [hik, Function.update_of_ne]

/-! ### Coordinate-splitting Cauchy-Schwarz for `gowersIP` -/

/-- Splitting `gowersIP s L F` along coordinate `k : Fin s`:
expresses `gowersIP s L F` as the normalized inner product of two `h'`-indexed sums. -/
lemma gowersIP_split_coord {s L : ℕ} [NeZero L] (k : Fin s) (F : (Fin s → Bool) → ZMod L → ℂ) :
    gowersIP s L F =
      ((L : ℂ) ^ (s - 1))⁻¹ *
        ∑ h' : {i : Fin s // i ≠ k} → ZMod L,
          (((L : ℂ)⁻¹ * ∑ x : ZMod L,
            ∏ ω ∈ Finset.univ.filter (fun ω : Fin s → Bool => ω k = false),
              conjPow (cubeWeight ω)
                (F ω (x + ∑ i : {i : Fin s // i ≠ k}, if ω i.1 = true then h' i else 0))) *
           starRingEnd ℂ ((L : ℂ)⁻¹ * ∑ y : ZMod L,
            ∏ ω ∈ Finset.univ.filter (fun ω : Fin s → Bool => ω k = false),
              conjPow (cubeWeight ω)
                (F (Function.update ω k true)
                  (y + ∑ i : {i : Fin s // i ≠ k}, if ω i.1 = true then h' i else 0)))) := by
  have hs1 : 1 ≤ s := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact k.elim0)
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  -- Equivalences splitting `Fin s → ZMod L` at `k`
  let eH : (Fin s → ZMod L) ≃ ZMod L × ({i : Fin s // i ≠ k} → ZMod L) :=
    { toFun := fun h => (h k, fun i => h i.1)
      invFun := fun p i => if hi : i = k then p.1 else p.2 ⟨i, hi⟩
      left_inv := fun h => by funext i; by_cases hi : i = k <;> simp [hi]
      right_inv := fun p => Prod.ext (by simp) (by funext i; simp [i.2]) }
  -- Split `∏ ω : Fin s → Bool` into `ω k = false` and `ω k = true`
  let S0 : Finset (Fin s → Bool) := Finset.univ.filter (fun ω => ω k = false)
  let S1 : Finset (Fin s → Bool) := Finset.univ.filter (fun ω => ω k = true)
  have hS01_disj : Disjoint S0 S1 := by
    rw [Finset.disjoint_filter]; intro ω _ h0 h1; rw [h0] at h1; exact Bool.false_ne_true h1
  have hS01_union : S0 ∪ S1 = Finset.univ := by
    ext ω; simp only [S0, S1, mem_union, mem_filter, mem_univ, true_and]
    cases ω k <;> simp
  have hS1_bij : ∀ (g : (Fin s → Bool) → ℂ),
      ∏ ω ∈ S1, g ω = ∏ ω ∈ S0, g (Function.update ω k true) := by
    intro g
    refine Finset.prod_nbij' (fun ω => Function.update ω k false)
      (fun ω => Function.update ω k true) ?_ ?_ ?_ ?_ ?_
    · intro ω _; simp [S0]
    · intro ω _; simp [S1]
    · intro ω hω
      simp only [S1, mem_filter, mem_univ, true_and] at hω
      funext i; by_cases hik : i = k
      · subst hik; simp [hω]
      · simp [hik]
    · intro ω hω
      simp only [S0, mem_filter, mem_univ, true_and] at hω
      funext i; by_cases hik : i = k
      · subst hik; simp [hω]
      · simp [hik]
    · intro ω hω
      simp only [S1, mem_filter, mem_univ, true_and] at hω
      congr 1; funext i; by_cases hik : i = k
      · subst hik; simp [hω]
      · simp [hik]
  have hdot_split : ∀ (ω : Fin s → Bool) (h0 : ZMod L) (h' : {i : Fin s // i ≠ k} → ZMod L),
      ω k = false →
      dotZ ω (eH.symm (h0, h')) = ∑ i : {i : Fin s // i ≠ k}, if ω i.1 = true then h' i else 0 := by
    intro ω h0 h' hω
    unfold dotZ
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin s => i = k)]
    have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin s => i = k),
        if ω i = true then eH.symm (h0, h') i else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [mem_filter, mem_univ, true_and] at hi; subst hi; simp [hω]
    rw [h1, zero_add]
    refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_filter.1 hi).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ heq; exact congr_arg Subtype.val heq
    · intro j _; exact ⟨j.1, by simp [j.2], rfl⟩
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      simp [eH, hi]
  unfold gowersIP
  -- Rewrite sum over `h` via `eH`, swap `x` and `h'`
  have hsum_h : ∀ x : ZMod L,
      ∑ h : Fin s → ZMod L, ∏ ω : Fin s → Bool, conjPow (cubeWeight ω) (F ω (x + dotZ ω h)) =
      ∑ h' : {i : Fin s // i ≠ k} → ZMod L, ∑ h0 : ZMod L,
        ∏ ω : Fin s → Bool, conjPow (cubeWeight ω) (F ω (x + dotZ ω (eH.symm (h0, h')))) := by
    intro x
    rw [← Equiv.sum_comp eH.symm, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [hsum_h]
  rw [Finset.sum_comm]
  have hpow : ((L : ℂ) ^ (s + 1))⁻¹ = ((L : ℂ) ^ (s - 1))⁻¹ * ((L : ℂ)⁻¹ * (L : ℂ)⁻¹) := by
    have hs_eq : s + 1 = (s - 1) + 2 := by omega
    rw [hs_eq, pow_add, pow_two]
    field_simp [hL0]
  rw [hpow, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [map_mul, map_inv₀, Complex.conj_natCast, map_sum]
  have hinner :
      ∑ x : ZMod L, ∑ h0 : ZMod L,
        ∏ ω : Fin s → Bool, conjPow (cubeWeight ω) (F ω (x + dotZ ω (eH.symm (h0, h')))) =
      (∑ x : ZMod L,
        ∏ ω ∈ S0, conjPow (cubeWeight ω)
          (F ω (x + ∑ i : {i : Fin s // i ≠ k}, if ω i.1 = true then h' i else 0))) *
      (∑ y : ZMod L,
        starRingEnd ℂ (∏ ω ∈ S0, conjPow (cubeWeight ω)
          (F (Function.update ω k true)
            (y + ∑ i : {i : Fin s // i ≠ k}, if ω i.1 = true then h' i else 0)))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    -- Change variable `h0 ↦ y = x + h0`
    refine Finset.sum_nbij' (fun h0 => x + h0) (fun y => y - x) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _; exact Finset.mem_univ _
    · intro h0 _; ring
    · intro y _; ring
    · intro h0 _
      rw [← hS01_union, Finset.prod_union hS01_disj, hS1_bij, map_prod]
      congr 1
      · refine Finset.prod_congr rfl fun ω hω => ?_
        have hω0 : ω k = false := (Finset.mem_filter.1 hω).2
        rw [hdot_split ω h0 h' hω0]
      · refine Finset.prod_congr rfl fun ω hω => ?_
        have hω0 : ω k = false := (Finset.mem_filter.1 hω).2
        rw [cubeWeight_update_true ω k hω0, conjPow_succ, dotZ_update_true ω k hω0,
          hdot_split ω h0 h' hω0]
        have heHk : eH.symm (h0, h') k = h0 := by simp [eH]
        rw [heHk]
        congr 2; ring
  rw [hinner]
  ring

/-- Special case: when `F` does not depend on coordinate `k`, `gowersIP s L F` is real and `≥ 0`. -/
lemma gowersIP_indep_coord_nonneg {s L : ℕ} [NeZero L] (k : Fin s)
    (F : (Fin s → Bool) → ZMod L → ℂ)
    (hF : ∀ ω, F (Function.update ω k true) = F (Function.update ω k false)) :
    (gowersIP s L F).im = 0 ∧ 0 ≤ (gowersIP s L F).re := by
  rw [gowersIP_split_coord k F]
  have hsame : ∀ h' : {i : Fin s // i ≠ k} → ZMod L,
      ((L : ℂ)⁻¹ * ∑ y : ZMod L,
        ∏ ω ∈ Finset.univ.filter (fun ω : Fin s → Bool => ω k = false),
          conjPow (cubeWeight ω)
            (F (Function.update ω k true)
              (y + ∑ i : {i : Fin s // i ≠ k}, if ω i.1 = true then h' i else 0))) =
      ((L : ℂ)⁻¹ * ∑ x : ZMod L,
        ∏ ω ∈ Finset.univ.filter (fun ω : Fin s → Bool => ω k = false),
          conjPow (cubeWeight ω)
            (F ω (x + ∑ i : {i : Fin s // i ≠ k}, if ω i.1 = true then h' i else 0))) := by
    intro h'
    congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.prod_congr rfl fun ω hω => ?_
    have hω0 : ω k = false := (Finset.mem_filter.1 hω).2
    have hupd : Function.update ω k false = ω := by
      funext i; by_cases hik : i = k
      · subst hik; simp [hω0]
      · simp [hik]
    rw [hF ω, hupd]
  simp_rw [hsame]
  have hterm : ∀ z : ℂ, z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hterm]
  have hcast : ((L : ℂ) ^ (s - 1))⁻¹ * ∑ h' : {i : Fin s // i ≠ k} → ZMod L,
      ((‖((L : ℂ)⁻¹ * ∑ x : ZMod L,
        ∏ ω ∈ Finset.univ.filter (fun ω : Fin s → Bool => ω k = false),
          conjPow (cubeWeight ω)
            (F ω (x + ∑ i : {i : Fin s // i ≠ k}, if ω i.1 = true then h' i else 0)))‖ ^ 2 : ℝ) : ℂ) =
      ((((L : ℝ) ^ (s - 1))⁻¹ * ∑ h' : {i : Fin s // i ≠ k} → ZMod L,
        ‖((L : ℂ)⁻¹ * ∑ x : ZMod L,
          ∏ ω ∈ Finset.univ.filter (fun ω : Fin s → Bool => ω k = false),
            conjPow (cubeWeight ω)
              (F ω (x + ∑ i : {i : Fin s // i ≠ k}, if ω i.1 = true then h' i else 0)))‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)⟩

/-- `gowersNormPow s L g` is nonnegative for every `s ≥ 1`. -/
lemma gowersNormPow_nonneg {s L : ℕ} [NeZero L] (hs : 1 ≤ s) (g : ZMod L → ℂ) :
    0 ≤ gowersNormPow s L g := by
  have h := gowersIP_indep_coord_nonneg (⟨0, hs⟩ : Fin s) (fun _ => g) (fun _ => rfl)
  exact h.2

/-- `gowersIP s L (fun _ => g) = (gowersNormPow s L g : ℂ)` for `s ≥ 1`. -/
lemma gowersIP_const_eq {s L : ℕ} [NeZero L] (hs : 1 ≤ s) (g : ZMod L → ℂ) :
    gowersIP s L (fun _ => g) = (gowersNormPow s L g : ℂ) := by
  have h := gowersIP_indep_coord_nonneg (⟨0, hs⟩ : Fin s) (fun _ => g) (fun _ => rfl)
  apply Complex.ext
  · rfl
  · simp [h.1]

/-- Single-coordinate Cauchy-Schwarz step for `gowersIP`. -/
lemma gowersIP_cs_coord {s L : ℕ} [NeZero L] (k : Fin s) (F : (Fin s → Bool) → ZMod L → ℂ) :
    ‖gowersIP s L F‖ ^ 2 ≤
      ‖gowersIP s L (fun ω => F (Function.update ω k false))‖ *
      ‖gowersIP s L (fun ω => F (Function.update ω k true))‖ := by
  let A : ({i : Fin s // i ≠ k} → ZMod L) → ℂ := fun h' =>
    (L : ℂ)⁻¹ * ∑ x : ZMod L,
      ∏ ω ∈ Finset.univ.filter (fun ω : Fin s → Bool => ω k = false),
        conjPow (cubeWeight ω)
          (F ω (x + ∑ i : {i : Fin s // i ≠ k}, if ω i.1 = true then h' i else 0))
  let B : ({i : Fin s // i ≠ k} → ZMod L) → ℂ := fun h' =>
    (L : ℂ)⁻¹ * ∑ y : ZMod L,
      ∏ ω ∈ Finset.univ.filter (fun ω : Fin s → Bool => ω k = false),
        conjPow (cubeWeight ω)
          (F (Function.update ω k true)
            (y + ∑ i : {i : Fin s // i ≠ k}, if ω i.1 = true then h' i else 0))
  have hF_eq : gowersIP s L F = ((L : ℂ) ^ (s - 1))⁻¹ * ∑ h', A h' * starRingEnd ℂ (B h') :=
    gowersIP_split_coord k F
  have hF0_eq : gowersIP s L (fun ω => F (Function.update ω k false)) =
      ((((L : ℝ) ^ (s - 1))⁻¹ * ∑ h', ‖A h'‖ ^ 2 : ℝ) : ℂ) := by
    rw [gowersIP_split_coord k]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun h' _ => ?_
    have h1 : (L : ℂ)⁻¹ * ∑ x : ZMod L,
        ∏ ω ∈ Finset.univ.filter (fun ω : Fin s → Bool => ω k = false),
          conjPow (cubeWeight ω)
            (F (Function.update ω k false)
              (x + ∑ i : {i : Fin s // i ≠ k}, if ω i.1 = true then h' i else 0)) = A h' := by
      congr 1; refine Finset.sum_congr rfl fun x _ => Finset.prod_congr rfl fun ω hω => ?_
      have hω0 : ω k = false := (Finset.mem_filter.1 hω).2
      have hupd : Function.update ω k false = ω := by
        funext i
        by_cases hik : i = k
        · subst hik; simp [hω0]
        · simp [hik]
      rw [hupd]
    have h2 : (L : ℂ)⁻¹ * ∑ y : ZMod L,
        ∏ ω ∈ Finset.univ.filter (fun ω : Fin s → Bool => ω k = false),
          conjPow (cubeWeight ω)
            (F (Function.update (Function.update ω k true) k false)
              (y + ∑ i : {i : Fin s // i ≠ k}, if ω i.1 = true then h' i else 0)) = A h' := by
      congr 1; refine Finset.sum_congr rfl fun y _ => Finset.prod_congr rfl fun ω hω => ?_
      have hω0 : ω k = false := (Finset.mem_filter.1 hω).2
      have hupd : Function.update (Function.update ω k true) k false = ω := by
        funext i
        by_cases hik : i = k
        · subst hik; simp [hω0]
        · simp [hik]
      rw [hupd]
    rw [h1, h2, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  have hF1_eq : gowersIP s L (fun ω => F (Function.update ω k true)) =
      ((((L : ℝ) ^ (s - 1))⁻¹ * ∑ h', ‖B h'‖ ^ 2 : ℝ) : ℂ) := by
    rw [gowersIP_split_coord k]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun h' _ => ?_
    have h1 : (L : ℂ)⁻¹ * ∑ x : ZMod L,
        ∏ ω ∈ Finset.univ.filter (fun ω : Fin s → Bool => ω k = false),
          conjPow (cubeWeight ω)
            (F (Function.update ω k true)
              (x + ∑ i : {i : Fin s // i ≠ k}, if ω i.1 = true then h' i else 0)) = B h' := rfl
    have h2 : (L : ℂ)⁻¹ * ∑ y : ZMod L,
        ∏ ω ∈ Finset.univ.filter (fun ω : Fin s → Bool => ω k = false),
          conjPow (cubeWeight ω)
            (F (Function.update (Function.update ω k true) k true)
              (y + ∑ i : {i : Fin s // i ≠ k}, if ω i.1 = true then h' i else 0)) = B h' := by
      congr 1; refine Finset.sum_congr rfl fun y _ => Finset.prod_congr rfl fun ω _ => ?_
      have hupd : Function.update (Function.update ω k true) k true = Function.update ω k true := by
        funext i
        by_cases hik : i = k
        · subst hik; simp
        · simp [hik]
      rw [hupd]
    rw [h1, h2, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  rw [hF_eq, hF0_eq, hF1_eq, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)),
    Real.norm_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, mul_pow]
  have hcs : ‖∑ h', A h' * starRingEnd ℂ (B h')‖ ^ 2 ≤ (∑ h', ‖A h'‖ ^ 2) * (∑ h', ‖B h'‖ ^ 2) := by
    have h1 : ‖∑ h', A h' * starRingEnd ℂ (B h')‖ ≤ ∑ h', ‖A h'‖ * ‖B h'‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun h' _ => ?_))
      rw [norm_mul, Complex.norm_conj]
    have h2 : (∑ h', ‖A h'‖ * ‖B h'‖) ^ 2 ≤ (∑ h', ‖A h'‖ ^ 2) * (∑ h', ‖B h'‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun h' => ‖A h'‖) (fun h' => ‖B h'‖)
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  calc (((L : ℝ) ^ (s - 1))⁻¹) ^ 2 * ‖∑ h', A h' * starRingEnd ℂ (B h')‖ ^ 2
      ≤ (((L : ℝ) ^ (s - 1))⁻¹) ^ 2 * ((∑ h', ‖A h'‖ ^ 2) * (∑ h', ‖B h'‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (((L : ℝ) ^ (s - 1))⁻¹ * ∑ h', ‖A h'‖ ^ 2) * (((L : ℝ) ^ (s - 1))⁻¹ * ∑ h', ‖B h'‖ ^ 2) := by
        ring

/-- **Gowers-Cauchy-Schwarz inequality** on `ZMod L` for all `s ≥ 1`. -/
theorem gowers_cauchy_schwarz {s L : ℕ} [NeZero L] (hs : 1 ≤ s)
    (F : (Fin s → Bool) → ZMod L → ℂ) :
    ‖gowersIP s L F‖ ^ (2 ^ s) ≤ ∏ ω : Fin s → Bool, gowersNormPow s L (F ω) := by
  -- Induction on `m ≤ s`: override the first `m` coordinates of `ω` by `α : Fin m → Bool`.
  have hstep : ∀ (m : ℕ) (hm : m ≤ s),
      ‖gowersIP s L F‖ ^ (2 ^ m) ≤
        ∏ α : Fin m → Bool,
          ‖gowersIP s L (fun ω => F (fun i => if hi : i.1 < m then α ⟨i.1, hi⟩ else ω i))‖ := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [pow_zero, pow_one]
      have hcard : (Finset.univ : Finset (Fin 0 → Bool)) = {fun i => i.elim0} := by
        ext α; simp only [mem_univ, mem_singleton, true_iff]; funext i; exact i.elim0
      rw [hcard, Finset.prod_singleton]
      have heq : (fun ω : Fin s → Bool => F (fun i => if hi : i.1 < 0 then (fun j : Fin 0 => j.elim0) ⟨i.1, hi⟩ else ω i)) = F := by
        funext ω; simp
      rw [heq]
    | succ m ih =>
      intro hm
      have ih' := ih (Nat.le_of_succ_le hm)
      have hsq : ‖gowersIP s L F‖ ^ (2 ^ (m + 1)) = (‖gowersIP s L F‖ ^ (2 ^ m)) ^ 2 := by
        rw [pow_succ, pow_mul]
      rw [hsq]
      refine (pow_le_pow_left₀ (by positivity) ih' 2).trans ?_
      rw [← Finset.prod_pow]
      have hcs_each : ∀ α : Fin m → Bool,
          ‖gowersIP s L (fun ω => F (fun i => if hi : i.1 < m then α ⟨i.1, hi⟩ else ω i))‖ ^ 2 ≤
          ‖gowersIP s L (fun ω => F (fun i => if hi : i.1 < m + 1 then (@Fin.snoc m (fun _ => Bool) α false) ⟨i.1, hi⟩ else ω i))‖ *
          ‖gowersIP s L (fun ω => F (fun i => if hi : i.1 < m + 1 then (@Fin.snoc m (fun _ => Bool) α true) ⟨i.1, hi⟩ else ω i))‖ := by
        intro α
        have hcs := gowersIP_cs_coord (⟨m, hm⟩ : Fin s)
          (fun ω => F (fun i => if hi : i.1 < m then α ⟨i.1, hi⟩ else ω i))
        convert hcs using 2
        · apply congr_arg norm; apply congr_arg (gowersIP s L); funext ω; apply congr_arg F; funext i
          by_cases hlt : i.1 < m
          · have hne : i ≠ ⟨m, hm⟩ := fun h => by subst h; exact Nat.lt_irrefl _ hlt
            have hlt1 : i.1 < m + 1 := Nat.lt_succ_of_lt hlt
            simp [hlt, hlt1, hne, Fin.snoc]
          · by_cases heq : i.1 = m
            · have hi_eq : i = ⟨m, hm⟩ := Fin.ext heq
              subst hi_eq
              simp [Fin.snoc]
            · have hne : i ≠ ⟨m, hm⟩ := fun h => heq (congr_arg Fin.val h)
              have hlt1 : ¬ (i.1 < m + 1) := by omega
              simp [hlt, hlt1, hne]
        · apply congr_arg norm; apply congr_arg (gowersIP s L); funext ω; apply congr_arg F; funext i
          by_cases hlt : i.1 < m
          · have hne : i ≠ ⟨m, hm⟩ := fun h => by subst h; exact Nat.lt_irrefl _ hlt
            have hlt1 : i.1 < m + 1 := Nat.lt_succ_of_lt hlt
            simp [hlt, hlt1, hne, Fin.snoc]
          · by_cases heq : i.1 = m
            · have hi_eq : i = ⟨m, hm⟩ := Fin.ext heq
              subst hi_eq
              simp [Fin.snoc]
            · have hne : i ≠ ⟨m, hm⟩ := fun h => heq (congr_arg Fin.val h)
              have hlt1 : ¬ (i.1 < m + 1) := by omega
              simp [hlt, hlt1, hne]
      have hprod_le : ∀ (T : Finset (Fin m → Bool)),
          ∏ α ∈ T, ‖gowersIP s L (fun ω => F (fun i => if hi : i.1 < m then α ⟨i.1, hi⟩ else ω i))‖ ^ 2 ≤
          ∏ α ∈ T, (‖gowersIP s L (fun ω => F (fun i => if hi : i.1 < m + 1 then (@Fin.snoc m (fun _ => Bool) α false) ⟨i.1, hi⟩ else ω i))‖ *
            ‖gowersIP s L (fun ω => F (fun i => if hi : i.1 < m + 1 then (@Fin.snoc m (fun _ => Bool) α true) ⟨i.1, hi⟩ else ω i))‖) := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | insert a T ha ihT =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hcs_each a) ihT (Finset.prod_nonneg fun _ _ => sq_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      refine (hprod_le Finset.univ).trans ?_
      rw [Finset.prod_mul_distrib]
      -- Recombine `α : Fin m → Bool` and `b : Bool` via `Fin.snoc`
      let eSnoc : (Fin m → Bool) × Bool ≃ (Fin (m + 1) → Bool) :=
        { toFun := fun p => @Fin.snoc m (fun _ => Bool) p.1 p.2
          invFun := fun β => (Fin.init β, β (Fin.last m))
          left_inv := fun p => Prod.ext (by funext i; simp [Fin.init_snoc]) (by simp [Fin.snoc_last])
          right_inv := fun β => Fin.snoc_init_self β }
      rw [← Equiv.prod_comp eSnoc, Fintype.prod_prod_type, Finset.prod_comm, Fintype.prod_bool]
      simp only [eSnoc, Equiv.coe_fn_mk, mul_comm]
      exact le_refl _
  refine (hstep s (le_refl s)).trans (le_of_eq ?_)
  refine Finset.prod_congr rfl fun ω _ => ?_
  have hconst : (fun ω' : Fin s → Bool => F (fun i => if hi : i.1 < s then ω ⟨i.1, hi⟩ else ω' i)) =
      fun _ => F ω := by
    funext ω'; congr 1; funext i; simp [i.2]
  rw [hconst, gowersIP_const_eq hs, Complex.norm_real,
    Real.norm_of_nonneg (gowersNormPow_nonneg hs (F ω))]

/-! ### Monotonicity, translation invariance, character invariance, and triangle inequality -/

/-- **Gowers monotonicity**: `‖g‖_{U^s}^{2^{s+1}} ≤ ‖g‖_{U^{s+1}}^{2^{s+1}}`, i.e.,
`gowersNormPow s L g ^ 2 ≤ gowersNormPow (s + 1) L g`. -/
theorem gowersNormPow_mono {s L : ℕ} [NeZero L] (hs : 1 ≤ s) (g : ZMod L → ℂ) :
    gowersNormPow s L g ^ 2 ≤ gowersNormPow (s + 1) L g := by
  let F : (Fin (s + 1) → Bool) → ZMod L → ℂ := fun ω x =>
    if ω 0 = false then g x else 1
  have hIP : gowersIP (s + 1) L F = (gowersNormPow s L g : ℂ) := by
    rw [gowersIP_split_coord (0 : Fin (s + 1)) F]
    have h1 : ∀ h' : {i : Fin (s + 1) // i ≠ 0} → ZMod L,
        ((L : ℂ)⁻¹ * ∑ y : ZMod L,
          ∏ ω ∈ Finset.univ.filter (fun ω : Fin (s + 1) → Bool => ω 0 = false),
            conjPow (cubeWeight ω)
              (F (Function.update ω 0 true)
                (y + ∑ i : {i : Fin (s + 1) // i ≠ 0}, if ω i.1 = true then h' i else 0))) = 1 := by
      intro h'
      have hprod1 : ∀ y : ZMod L,
          ∏ ω ∈ Finset.univ.filter (fun ω : Fin (s + 1) → Bool => ω 0 = false),
            conjPow (cubeWeight ω)
              (F (Function.update ω 0 true)
                (y + ∑ i : {i : Fin (s + 1) // i ≠ 0}, if ω i.1 = true then h' i else 0)) = 1 := by
        intro y
        refine Finset.prod_eq_one fun ω _ => ?_
        simp [F, conjPow]
      simp_rw [hprod1]
      have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
      simp [ZMod.card, hL0]
    simp_rw [h1, map_one, mul_one]
    rw [← gowersIP_const_eq hs g]
    unfold gowersIP
    have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
    -- Reindex `{i : Fin (s + 1) // i ≠ 0} ≃ Fin s` via `Fin.succ`
    let eIdx : Fin s ≃ {i : Fin (s + 1) // i ≠ 0} :=
      { toFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
        invFun := fun j => j.1.pred j.2
        left_inv := fun i => Fin.pred_succ i
        right_inv := fun j => Subtype.ext (Fin.succ_pred j.1 j.2) }
    let eH : (Fin s → ZMod L) ≃ ({i : Fin (s + 1) // i ≠ 0} → ZMod L) :=
      Equiv.arrowCongr eIdx (Equiv.refl _)
    rw [← Equiv.sum_comp eH]
    simp only [Nat.add_sub_cancel]
    have hpow : ((L : ℂ) ^ (s + 1))⁻¹ = ((L : ℂ) ^ s)⁻¹ * (L : ℂ)⁻¹ := by
      rw [pow_succ, mul_inv]
    rw [hpow, mul_assoc]
    congr 1
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h _ => ?_
    -- Bijection between `Fin s → Bool` and `{ω : Fin (s + 1) → Bool | ω 0 = false}`
    refine Finset.prod_nbij' (fun ω => Fin.tail ω) (fun ω' => Fin.cons false ω') ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _; simp
    · intro ω hω
      simp only [mem_filter, mem_univ, true_and] at hω
      funext i; refine Fin.cases ?_ ?_ i
      · simp [hω]
      · intro j; simp [Fin.tail]
    · intro ω' _; funext j; simp [Fin.tail]
    · intro ω hω
      simp only [mem_filter, mem_univ, true_and] at hω
      simp only [F, hω, ↓reduceIte]
      have hcw : cubeWeight ω = cubeWeight (Fin.tail ω) := by
        unfold cubeWeight
        refine Finset.card_bij (fun i hi => i.pred (by
          intro h0; subst h0; simp [hω] at hi)) ?_ ?_ ?_
        · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi ⊢
          simpa [Fin.tail] using hi
        · intro i₁ _ i₂ _ heq
          exact Fin.pred_inj.1 heq
        · intro j hj; refine ⟨j.succ, ?_, Fin.pred_succ j⟩
          simp only [mem_filter, mem_univ, true_and] at hj ⊢
          exact hj
      have hdot : (∑ i : {i : Fin (s + 1) // i ≠ 0}, if ω i.1 = true then eH h i else 0) =
          dotZ (Fin.tail ω) h := by
        unfold dotZ
        rw [← Equiv.sum_comp eIdx]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [eIdx, eH, Fin.tail]; rfl
      rw [hcw, hdot]
  have hcs := gowers_cauchy_schwarz (Nat.le_add_left 1 s) F
  rw [hIP, Complex.norm_real, Real.norm_of_nonneg (gowersNormPow_nonneg hs g)] at hcs
  have h1_norm : gowersNormPow (s + 1) L (fun _ => (1 : ℂ)) = 1 := by
    unfold gowersNormPow
    dsimp only
    have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
    have hprod1 : ∏ ω : Fin (s + 1) → Bool, conjPow (cubeWeight ω) (1 : ℂ) = 1 := by
      refine Finset.prod_eq_one fun _ _ => ?_
      unfold conjPow
      split_ifs
      · rfl
      · exact map_one _
    have hsum1 : ∑ _x : ZMod L, ∑ _h : Fin (s + 1) → ZMod L,
        ∏ ω : Fin (s + 1) → Bool, conjPow (cubeWeight ω) (1 : ℂ) = (L : ℂ) ^ (s + 2) := by
      simp [hprod1, ZMod.card, pow_succ']
    rw [hsum1, inv_mul_cancel₀ (pow_ne_zero _ hL0)]; rfl
  have hrhs : ∏ ω : Fin (s + 1) → Bool, gowersNormPow (s + 1) L (F ω) =
      gowersNormPow (s + 1) L g ^ (2 ^ s) := by
    have hpt : ∀ ω : Fin (s + 1) → Bool,
        gowersNormPow (s + 1) L (F ω) = if ω 0 = false then gowersNormPow (s + 1) L g else 1 := by
      intro ω; by_cases h0 : ω 0 = false
      · have : F ω = g := by funext x; simp [F, h0]
        simp [h0, this]
      · have : F ω = fun _ => 1 := by funext x; simp [F, h0]
        simp [h0, this, h1_norm]
    simp_rw [hpt]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    have hcard : (Finset.univ.filter (fun ω : Fin (s + 1) → Bool => ω 0 = false)).card =
        (Finset.univ : Finset (Fin s → Bool)).card := by
      refine Finset.card_bij (fun ω _ => Fin.tail ω) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ω₁ h₁ ω₂ h₂ heq
        simp only [mem_filter, mem_univ, true_and] at h₁ h₂
        funext i; refine Fin.cases ?_ ?_ i
        · rw [h₁, h₂]
        · intro j; exact congr_fun heq j
      · intro ω' _; refine ⟨Fin.cons false ω', by simp, by funext j; simp [Fin.tail]⟩
    rw [hcard]; simp
  rw [hrhs] at hcs
  have hpow2 : gowersNormPow s L g ^ (2 ^ (s + 1)) = (gowersNormPow s L g ^ 2) ^ (2 ^ s) := by
    rw [← pow_mul, mul_comm, ← pow_succ]
  rw [hpow2] at hcs
  by_contra hlt
  push_neg at hlt
  have hnn : 0 ≤ gowersNormPow (s + 1) L g := gowersNormPow_nonneg (by omega) g
  have hstrict : gowersNormPow (s + 1) L g ^ (2 ^ s) < (gowersNormPow s L g ^ 2) ^ (2 ^ s) :=
    pow_lt_pow_left₀ hlt hnn (by positivity)
  linarith

/-- Iterated Gowers monotonicity: for `1 ≤ r ≤ s`, `gowersNormPow r L g ^ (2 ^ (s - r)) ≤ gowersNormPow s L g`. -/
theorem gowersNormPow_mono_iter {r s L : ℕ} [NeZero L] (hr : 1 ≤ r) (hrs : r ≤ s)
    (g : ZMod L → ℂ) :
    gowersNormPow r L g ^ (2 ^ (s - r)) ≤ gowersNormPow s L g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrs
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := gowersNormPow_mono (by omega : 1 ≤ r + k) g
    have hnn : 0 ≤ gowersNormPow r L g := gowersNormPow_nonneg hr g
    calc gowersNormPow r L g ^ (2 ^ (k + 1))
        = (gowersNormPow r L g ^ (2 ^ k)) ^ 2 := by rw [pow_succ, pow_mul]
      _ ≤ gowersNormPow (r + k) L g ^ 2 := pow_le_pow_left₀ (by positivity) (ih (by omega)) 2
      _ ≤ gowersNormPow (r + k + 1) L g := h1

/-- Translation invariance of `gowersNormPow`. -/
theorem gowersNormPow_translate {s L : ℕ} [NeZero L] (g : ZMod L → ℂ) (a : ZMod L) :
    gowersNormPow s L (fun x => g (x + a)) = gowersNormPow s L g := by
  unfold gowersNormPow
  congr 2
  refine Finset.sum_nbij' (fun x => x + a) (fun y => y - a) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro _ _; exact Finset.mem_univ _
  · intro x _; ring
  · intro y _; ring
  · intro x _
    refine Finset.sum_congr rfl fun h _ => Finset.prod_congr rfl fun ω _ => ?_
    congr 2; ring

/-- Linear-character invariance of `gowersNormPow` on `ZMod L` for `s ≥ 2`. -/
theorem gowersNormPow_mul_char {s L : ℕ} [NeZero L] (hs : 2 ≤ s) (ξ : ZMod L) (g : ZMod L → ℂ) :
    gowersNormPow s L (fun x => e (((ξ * x).val : ℝ) / (L : ℝ)) * g x) = gowersNormPow s L g := by
  unfold gowersNormPow
  congr 2
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h _ => ?_
  simp_rw [conjPow_mul, Finset.prod_mul_distrib]
  have hchar1 : ∏ ω : Fin s → Bool,
      conjPow (cubeWeight ω) (e (((ξ * (x + dotZ ω h)).val : ℝ) / (L : ℝ))) = 1 := by
    -- Express `e((ξ * z).val / L)` using `ξ.val * z.val / L` (same mod 1!)
    have he_val : ∀ z : ZMod L,
        e (((ξ * z).val : ℝ) / (L : ℝ)) = e (((ξ.val : ℝ) * (z.val : ℝ)) / (L : ℝ)) := by
      intro z
      have hmod : (ξ * z).val = (ξ.val * z.val) % L := by
        rw [ZMod.val_mul]
      have hdiv := Nat.div_add_mod (ξ.val * z.val) L
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast NeZero.pos L
      have hdiff : ((ξ.val : ℝ) * (z.val : ℝ)) / (L : ℝ) =
          (((ξ * z).val : ℝ) / (L : ℝ)) + (((ξ.val * z.val / L : ℕ) : ℤ) : ℝ) := by
        rw [hmod]
        have hcast : ((ξ.val : ℝ) * (z.val : ℝ)) =
            (L : ℝ) * ((ξ.val * z.val / L : ℕ) : ℝ) + (((ξ.val * z.val) % L : ℕ) : ℝ) := by
          exact_mod_cast hdiv.symm
        have hci : (((ξ.val * z.val / L : ℕ) : ℤ) : ℝ) = ((ξ.val * z.val / L : ℕ) : ℝ) := by norm_cast
        rw [hci]; field_simp [hLpos.ne']; linarith
      rw [hdiff, e_add, e_int, mul_one]
    have he_add_zmod : ∀ a b : ZMod L,
        e (((ξ * (a + b)).val : ℝ) / (L : ℝ)) =
        e (((ξ * a).val : ℝ) / (L : ℝ)) * e (((ξ * b).val : ℝ) / (L : ℝ)) := by
      intro a b
      rw [he_val, he_val, he_val, ← e_add]
      have hmod : (a + b).val = (a.val + b.val) % L := ZMod.val_add a b
      have hdiv := Nat.div_add_mod (a.val + b.val) L
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast NeZero.pos L
      have hdiff : ((ξ.val : ℝ) * (a.val : ℝ)) / (L : ℝ) + ((ξ.val : ℝ) * (b.val : ℝ)) / (L : ℝ) =
          ((ξ.val : ℝ) * ((a + b).val : ℝ)) / (L : ℝ) +
          (((ξ.val * ((a.val + b.val) / L) : ℕ) : ℤ) : ℝ) := by
        rw [hmod]
        have hcast : (a.val : ℝ) + (b.val : ℝ) =
            (L : ℝ) * (((a.val + b.val) / L : ℕ) : ℝ) + (((a.val + b.val) % L : ℕ) : ℝ) := by
          exact_mod_cast hdiv.symm
        have hci : (((ξ.val * ((a.val + b.val) / L) : ℕ) : ℤ) : ℝ) = (ξ.val : ℝ) * (((a.val + b.val) / L : ℕ) : ℝ) := by
          norm_cast
        rw [hci]; field_simp [hLpos.ne']; nlinarith
      rw [hdiff, e_add, e_int, mul_one]
    have hprod_e : ∀ (S : Finset (Fin s → Bool)) (φ : (Fin s → Bool) → ℝ),
        ∏ ω ∈ S, e (φ ω) = e (∑ ω ∈ S, φ ω) := by
      intro S φ
      induction S using Finset.induction_on with
      | empty => simp [e_zero]
      | insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, e_add]
    -- Show each factor is `e((-1)^|ω| * ((ξ*x).val/L + ∑_j (if ω j then (ξ*h j).val/L else 0)))`
    have hfac : ∀ ω : Fin s → Bool,
        conjPow (cubeWeight ω) (e (((ξ * (x + dotZ ω h)).val : ℝ) / (L : ℝ))) =
        e (((-1 : ℝ) ^ cubeWeight ω) *
          (((ξ * x).val : ℝ) / (L : ℝ) +
            ∑ j : Fin s, if ω j = true then ((ξ * h j).val : ℝ) / (L : ℝ) else 0)) := by
      intro ω
      rw [he_add_zmod, conjPow_mul, conjPow_e]
      have hdot_e : ∀ (S : Finset (Fin s)),
          e (((ξ * (∑ j ∈ S, if ω j = true then h j else 0)).val : ℝ) / (L : ℝ)) =
          e (∑ j ∈ S, if ω j = true then ((ξ * h j).val : ℝ) / (L : ℝ) else 0) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp [e_zero]
        | insert j S hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj, he_add_zmod, ih, e_add]
          congr 1
          split_ifs
          · rfl
          · simp [e_zero]
      rw [dotZ, hdot_e Finset.univ, conjPow_e, ← e_add]
      congr 1; ring
    simp_rw [hfac, hprod_e]
    -- The exponent sums to 0 since `s ≥ 2`!
    have hexp0 : ∑ ω : Fin s → Bool, (-1 : ℝ) ^ cubeWeight ω *
        (((ξ * x).val : ℝ) / (L : ℝ) +
          ∑ j : Fin s, if ω j = true then ((ξ * h j).val : ℝ) / (L : ℝ) else 0) = 0 := by
      have hsum_alt : ∀ (k : Fin s) (φ : (Fin s → Bool) → ℝ),
          (∀ ω, φ (Function.update ω k true) = φ (Function.update ω k false)) →
          ∑ ω : Fin s → Bool, (-1 : ℝ) ^ cubeWeight ω * φ ω = 0 := by
        intro k φ hφ
        let S0 : Finset (Fin s → Bool) := Finset.univ.filter (fun ω => ω k = false)
        let S1 : Finset (Fin s → Bool) := Finset.univ.filter (fun ω => ω k = true)
        have hdisj : Disjoint S0 S1 := by
          rw [Finset.disjoint_filter]; intro ω _ h0 h1; rw [h0] at h1; exact Bool.false_ne_true h1
        have hunion : S0 ∪ S1 = Finset.univ := by
          ext ω; simp only [S0, S1, mem_union, mem_filter, mem_univ, true_and]; cases ω k <;> simp
        rw [← hunion, Finset.sum_union hdisj]
        have hS1 : ∑ ω ∈ S1, (-1 : ℝ) ^ cubeWeight ω * φ ω =
            ∑ ω ∈ S0, -((-1 : ℝ) ^ cubeWeight ω * φ ω) := by
          refine Finset.sum_nbij' (fun ω => Function.update ω k false)
            (fun ω => Function.update ω k true) ?_ ?_ ?_ ?_ ?_
          · intro _ _; simp [S0]
          · intro _ _; simp [S1]
          · intro ω hω; simp only [S1, mem_filter, mem_univ, true_and] at hω
            funext i
            by_cases hik : i = k
            · subst hik; simp [hω]
            · simp [hik]
          · intro ω hω; simp only [S0, mem_filter, mem_univ, true_and] at hω
            funext i
            by_cases hik : i = k
            · subst hik; simp [hω]
            · simp [hik]
          · intro ω hω
            simp only [S1, mem_filter, mem_univ, true_and] at hω
            have h0 : (Function.update ω k false) k = false := by simp
            have hupd : Function.update (Function.update ω k false) k true = ω := by
              funext i
              by_cases hik : i = k
              · subst hik; simp [hω]
              · simp [hik]
            have hcw : cubeWeight ω = cubeWeight (Function.update ω k false) + 1 := by
              conv_lhs => rw [← hupd]
              exact cubeWeight_update_true _ k h0
            have hφ' : φ ω = φ (Function.update ω k false) := by
              conv_lhs => rw [← hupd]
              rw [hφ (Function.update ω k false)]
              congr 1; funext i
              by_cases hik : i = k
              · subst hik; simp
              · simp [hik]
            rw [hcw, hφ', pow_succ]; ring
        rw [hS1, Finset.sum_neg_distrib, add_neg_cancel]
      simp_rw [mul_add, Finset.sum_add_distrib]
      have h1 : ∑ ω : Fin s → Bool, (-1 : ℝ) ^ cubeWeight ω * (((ξ * x).val : ℝ) / (L : ℝ)) = 0 :=
        hsum_alt ⟨0, by omega⟩ (fun _ => ((ξ * x).val : ℝ) / (L : ℝ)) (fun _ => rfl)
      have h2 : ∑ ω : Fin s → Bool, (-1 : ℝ) ^ cubeWeight ω *
          (∑ j : Fin s, if ω j = true then ((ξ * h j).val : ℝ) / (L : ℝ) else 0) = 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        -- Pick a coordinate `k ≠ j` (exists since `s ≥ 2`!)
        have hk_ex : ∃ k : Fin s, k ≠ j := by
          by_cases hj0 : j = ⟨0, by omega⟩
          · exact ⟨⟨1, by omega⟩, by intro h; rw [hj0] at h; exact absurd (congr_arg Fin.val h) (by norm_num)⟩
          · exact ⟨⟨0, by omega⟩, fun h => hj0 h.symm⟩
        obtain ⟨k, hkj⟩ := hk_ex
        exact hsum_alt k (fun ω => if ω j = true then ((ξ * h j).val : ℝ) / (L : ℝ) else 0)
          (fun ω => by simp [Function.update_of_ne hkj.symm])
      rw [h1, h2, add_zero]
    rw [hexp0, e_zero]
  rw [hchar1, one_mul]

/-- **Gowers triangle inequality for finite sums** (pure `Nat`-power form, zero `rpow`):
if `g x = ∑ ξ ∈ S, c ξ * g_ξ x` and `∀ ξ ∈ S, gowersNormPow s L (g_ξ) ≤ M` (`0 ≤ M`),
then `gowersNormPow s L g ≤ (∑ ξ ∈ S, ‖c ξ‖) ^ (2 ^ s) * M`. -/
theorem gowersNormPow_sum_le {ι : Type*} [DecidableEq ι] {s L : ℕ} [NeZero L] (hs : 1 ≤ s)
    (S : Finset ι) (c : ι → ℂ) (G : ι → ZMod L → ℂ) (M : ℝ) (hM0 : 0 ≤ M)
    (hG : ∀ ξ ∈ S, gowersNormPow s L (G ξ) ≤ M) :
    gowersNormPow s L (fun x => ∑ ξ ∈ S, c ξ * G ξ x) ≤ (∑ ξ ∈ S, ‖c ξ‖) ^ (2 ^ s) * M := by
  have hmultilin :
      gowersIP s L (fun _ => fun x => ∑ ξ ∈ S, c ξ * G ξ x) =
      ∑ ξs ∈ Fintype.piFinset (fun _ : Fin s → Bool => S),
        (∏ ω : Fin s → Bool, conjPow (cubeWeight ω) (c (ξs ω))) *
        gowersIP s L (fun ω => G (ξs ω)) := by
    unfold gowersIP
    have hprod_expand' : ∀ (x : ZMod L) (h : Fin s → ZMod L),
        ∏ ω : Fin s → Bool, conjPow (cubeWeight ω) (∑ ξ ∈ S, c ξ * G ξ (x + dotZ ω h)) =
        ∑ ξs ∈ Fintype.piFinset (fun _ : Fin s → Bool => S),
          (∏ ω : Fin s → Bool, conjPow (cubeWeight ω) (c (ξs ω))) *
          (∏ ω : Fin s → Bool, conjPow (cubeWeight ω) (G (ξs ω) (x + dotZ ω h))) := by
      intro x h
      have hconj_sum : ∀ (ω : Fin s → Bool),
          conjPow (cubeWeight ω) (∑ ξ ∈ S, c ξ * G ξ (x + dotZ ω h)) =
          ∑ ξ ∈ S, conjPow (cubeWeight ω) (c ξ) * conjPow (cubeWeight ω) (G ξ (x + dotZ ω h)) := by
        intro ω
        unfold conjPow; split_ifs
        · rfl
        · rw [map_sum]; refine Finset.sum_congr rfl fun ξ _ => map_mul _ _ _
      simp_rw [hconj_sum]
      rw [Finset.prod_univ_sum (t := fun _ => S)]
      refine Finset.sum_congr rfl fun ξs _ => ?_
      rw [Finset.prod_mul_distrib]
    simp_rw [hprod_expand']
    have hswap1 : ∀ x : ZMod L,
        ∑ h : Fin s → ZMod L, ∑ ξs ∈ Fintype.piFinset (fun _ : Fin s → Bool => S),
          (∏ ω : Fin s → Bool, conjPow (cubeWeight ω) (c (ξs ω))) *
          (∏ ω : Fin s → Bool, conjPow (cubeWeight ω) (G (ξs ω) (x + dotZ ω h))) =
        ∑ ξs ∈ Fintype.piFinset (fun _ : Fin s → Bool => S), ∑ h : Fin s → ZMod L,
          (∏ ω : Fin s → Bool, conjPow (cubeWeight ω) (c (ξs ω))) *
          (∏ ω : Fin s → Bool, conjPow (cubeWeight ω) (G (ξs ω) (x + dotZ ω h))) := by
      intro x; exact Finset.sum_comm
    simp_rw [hswap1]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξs _ => ?_
    simp_rw [← Finset.mul_sum]
    ring
  have hre : gowersNormPow s L (fun x => ∑ ξ ∈ S, c ξ * G ξ x) =
      (gowersIP s L (fun _ => fun x => ∑ ξ ∈ S, c ξ * G ξ x)).re := rfl
  rw [hre, hmultilin]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  have hterm_le : ∀ ξs ∈ Fintype.piFinset (fun _ : Fin s → Bool => S),
      ‖(∏ ω : Fin s → Bool, conjPow (cubeWeight ω) (c (ξs ω))) * gowersIP s L (fun ω => G (ξs ω))‖ ≤
      (∏ ω : Fin s → Bool, ‖c (ξs ω)‖) * M := by
    intro ξs hξs
    rw [norm_mul, norm_prod]
    simp_rw [norm_conjPow]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    have hcs := gowers_cauchy_schwarz hs (fun ω => G (ξs ω))
    have hprodM : ∏ ω : Fin s → Bool, gowersNormPow s L (G (ξs ω)) ≤ M ^ (2 ^ s) := by
      have hind : ∀ (T : Finset (Fin s → Bool)), ∏ ω ∈ T, gowersNormPow s L (G (ξs ω)) ≤ M ^ T.card := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | insert a T ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
          exact mul_le_mul (hG (ξs a) (Fintype.mem_piFinset.1 hξs a)) ih
            (Finset.prod_nonneg fun ω _ => gowersNormPow_nonneg hs _) hM0
      simpa using hind Finset.univ
    have hpow : ‖gowersIP s L (fun ω => G (ξs ω))‖ ^ (2 ^ s) ≤ M ^ (2 ^ s) := hcs.trans hprodM
    by_contra hlt
    push Not at hlt
    have hstrict : M ^ (2 ^ s) < ‖gowersIP s L (fun ω => G (ξs ω))‖ ^ (2 ^ s) :=
      pow_lt_pow_left₀ hlt hM0 (by positivity)
    linarith
  refine (Finset.sum_le_sum hterm_le).trans ?_
  rw [← Finset.sum_mul]
  have hsum_pi : ∑ ξs ∈ Fintype.piFinset (fun _ : Fin s → Bool => S), ∏ ω : Fin s → Bool, ‖c (ξs ω)‖ =
      (∑ ξ ∈ S, ‖c ξ‖) ^ (2 ^ s) := by
    rw [← Finset.prod_univ_sum (t := fun _ => S) (f := fun _ ξ => ‖c ξ‖)]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hsum_pi]

/-! ### No-wraparound discrete polynomial phase elimination on small-support cubes -/

/-- Alternating cube sum of any real polynomial of degree `< s` vanishes identically. -/
lemma poly_cube_sum_zero :
    ∀ (s : ℕ) (Q : ℝ[X]), (Q = 0 ∨ Q.natDegree < s) → ∀ (x : ℝ) (h : Fin s → ℝ),
      ∑ ω : Fin s → Bool, (-1 : ℝ) ^ cubeWeight ω *
        Q.eval (x + ∑ j : Fin s, if ω j = true then h j else 0) = 0 := by
  intro s
  induction s with
  | zero =>
    intro Q hQ _ _
    rcases hQ with rfl | hdeg
    · simp
    · omega
  | succ s ih =>
    intro Q hQ x h
    -- Split `ω` at coordinate `0`: `ω = Fin.cons b₀ ω'`
    have hsplit : (∑ ω : Fin (s + 1) → Bool, (-1 : ℝ) ^ cubeWeight ω *
        Q.eval (x + ∑ j : Fin (s + 1), if ω j = true then h j else 0)) =
        ∑ ω' : Fin s → Bool, (-1 : ℝ) ^ cubeWeight ω' *
          ((Q.comp (X + C (h 0)) - Q).eval (x + ∑ j : Fin s, if ω' j = true then h j.succ else 0)) * (-1) := by
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (s + 1) => Bool))]
      rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω' _ => ?_
      have hcw_f : cubeWeight (@Fin.cons s (fun _ => Bool) false ω') = cubeWeight ω' := by
        unfold cubeWeight
        refine Finset.card_bij (fun i hi => i.pred (by intro h0; subst h0; simp at hi)) ?_ ?_ ?_
        · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi ⊢
          have hne : i ≠ 0 := by intro h0; subst h0; simp at hi
          have hi' : (@Fin.cons s (fun _ => Bool) false ω') (i.pred hne).succ = true := by
            rwa [Fin.succ_pred]
          rw [Fin.cons_succ] at hi'; exact hi'
        · intro i₁ _ i₂ _ heq
          exact Fin.pred_inj.1 heq
        · intro j hj; refine ⟨j.succ, ?_, Fin.pred_succ j⟩
          simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact hj
      have hcw_t : cubeWeight (@Fin.cons s (fun _ => Bool) true ω') = cubeWeight ω' + 1 := by
        have hupd : @Fin.cons s (fun _ => Bool) true ω' =
            Function.update (@Fin.cons s (fun _ => Bool) false ω') 0 true := by
          funext i; refine Fin.cases ?_ ?_ i <;> simp
        rw [hupd, cubeWeight_update_true _ 0 (by simp), hcw_f]
      have hsum_f : (∑ j : Fin (s + 1), if (@Fin.cons s (fun _ => Bool) false ω') j = true then h j else 0) =
          ∑ j : Fin s, if ω' j = true then h j.succ else 0 := by
        rw [Fin.sum_univ_succ]; simp
      have hsum_t : (∑ j : Fin (s + 1), if (@Fin.cons s (fun _ => Bool) true ω') j = true then h j else 0) =
          h 0 + ∑ j : Fin s, if ω' j = true then h j.succ else 0 := by
        rw [Fin.sum_univ_succ]; simp
      change (-1 : ℝ) ^ cubeWeight (@Fin.cons s (fun _ => Bool) true ω') *
          Q.eval (x + ∑ j : Fin (s + 1), if (@Fin.cons s (fun _ => Bool) true ω') j = true then h j else 0) +
        (-1 : ℝ) ^ cubeWeight (@Fin.cons s (fun _ => Bool) false ω') *
          Q.eval (x + ∑ j : Fin (s + 1), if (@Fin.cons s (fun _ => Bool) false ω') j = true then h j else 0) = _
      rw [hcw_f, hcw_t, hsum_f, hsum_t, pow_succ]
      simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C]
      have harg : x + (h 0 + ∑ j : Fin s, if ω' j = true then h j.succ else 0) =
          (x + ∑ j : Fin s, if ω' j = true then h j.succ else 0) + h 0 := by ring
      rw [harg]; ring
    rw [hsplit]
    have hdeg_diff : (Q.comp (X + C (h 0)) - Q) = 0 ∨ (Q.comp (X + C (h 0)) - Q).natDegree < s := by
      rcases hQ with rfl | hdeg
      · left; simp
      · by_cases h0 : Q.comp (X + C (h 0)) - Q = 0
        · exact Or.inl h0
        · right
          by_cases hQ0 : Q.natDegree = 0
          · exfalso; apply h0
            rw [Polynomial.eq_C_of_natDegree_eq_zero hQ0]; simp
          · have hlt : (Q.comp (X + C (h 0)) - Q).natDegree < Q.natDegree := by
              rw [Polynomial.natDegree_lt_iff_degree_lt h0]
              have hQne : Q ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hQ0)
              have hdeg1 : (Q.comp (X + C (h 0))).degree = Q.degree := by
                rw [Polynomial.degree_comp, Polynomial.degree_X_add_C, mul_one]
                rw [Polynomial.degree_X_add_C]; exact WithBot.coe_pos.2 Nat.one_pos
              have hQcomp_ne : Q.comp (X + C (h 0)) ≠ 0 := by
                intro hcomp; rw [hcomp, Polynomial.degree_zero] at hdeg1
                exact hQne (Polynomial.degree_eq_bot.1 hdeg1.symm)
              have hlc1 : (Q.comp (X + C (h 0))).leadingCoeff = Q.leadingCoeff := by
                have hmon : (X + C (h 0) : ℝ[X]).Monic := Polynomial.monic_X_add_C _
                rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; omega)]
                simp [hmon.leadingCoeff]
              have hsub := Polynomial.degree_sub_lt_left hdeg1 hQcomp_ne hlc1
              rw [hdeg1, Polynomial.degree_eq_natDegree hQne] at hsub
              exact hsub
            omega
    simp_rw [← Finset.sum_mul]
    rw [ih (Q.comp (X + C (h 0)) - Q) hdeg_diff x (fun j => h j.succ), zero_mul]

/-- **No-wraparound discrete polynomial phase elimination**:
if `g : ZMod L → ℂ` is supported on `{v | v.val < B}` with `(s + 1) * B < L`,
then multiplying `g` by `e(Q.eval v.val)` for any `Q : ℝ[X]` with `Q = 0 ∨ Q.natDegree < s`
preserves `gowersNormPow s L g`. -/
theorem gowersNormPow_mul_poly_eq {s L B : ℕ} [NeZero L]
    (hBL : (s + 1) * B < L) (g : ZMod L → ℂ) (hsupp : ∀ v : ZMod L, B ≤ v.val → g v = 0)
    (Q : ℝ[X]) (hQ : Q = 0 ∨ Q.natDegree < s) :
    gowersNormPow s L (fun v => e (Q.eval (v.val : ℝ)) * g v) = gowersNormPow s L g := by
  unfold gowersNormPow
  congr 2
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h _ => ?_
  by_cases hall : ∀ ω : Fin s → Bool, (x + dotZ ω h).val < B
  · simp_rw [conjPow_mul, Finset.prod_mul_distrib]
    -- Reconstruct integer shifts `hZ j = (x + h j).val - x.val` with no wraparound!
    let xZ : ℤ := (x.val : ℤ)
    let hZ : Fin s → ℤ := fun j => ((x + h j).val : ℤ) - xZ
    have hval_eq : ∀ ω : Fin s → Bool,
        ((x + dotZ ω h).val : ℤ) = xZ + ∑ j : Fin s, if ω j = true then hZ j else 0 := by
      intro ω
      have hcast_hj : ∀ j : Fin s, (hZ j : ZMod L) = h j := by
        intro j; simp [hZ, xZ]
      have hmod_eq : ((xZ + ∑ j : Fin s, if ω j = true then hZ j else 0 : ℤ) : ZMod L) =
          (((x + dotZ ω h).val : ℤ) : ZMod L) := by
        simp only [Int.cast_add, Int.cast_sum, Int.cast_natCast, ZMod.natCast_zmod_val, xZ]
        unfold dotZ
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · exact hcast_hj j
        · simp
      have hdvd : (L : ℤ) ∣ (xZ + ∑ j : Fin s, if ω j = true then hZ j else 0) - ((x + dotZ ω h).val : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hmod_eq, sub_self]
      have hxB : x.val < B := by
        have := hall (fun _ => false); simpa [dotZ] using this
      have hhjB : ∀ j : Fin s, |hZ j| < (B : ℤ) := by
        intro j
        have h1 : (x + h j).val < B := by
          have := hall (fun i => decide (i = j))
          have hdot1 : dotZ (fun i => decide (i = j)) h = h j := by
            unfold dotZ; simp
          rwa [hdot1] at this
        simp only [hZ, xZ, abs_lt]; constructor <;> omega
      have hsumB : |∑ j : Fin s, if ω j = true then hZ j else 0| ≤ (s : ℤ) * (B : ℤ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ j : Fin s, |if ω j = true then hZ j else 0|
            ≤ ∑ _j : Fin s, (B : ℤ) := by
              refine Finset.sum_le_sum fun j _ => ?_
              split_ifs
              · exact le_of_lt (hhjB j)
              · simp
          _ = (s : ℤ) * (B : ℤ) := by simp
      have hωB : (x + dotZ ω h).val < B := hall ω
      have hdiff_lt : |(xZ + ∑ j : Fin s, if ω j = true then hZ j else 0) - ((x + dotZ ω h).val : ℤ)| < (L : ℤ) := by
        have hBLZ : ((s + 1 : ℕ) : ℤ) * (B : ℤ) < (L : ℤ) := by exact_mod_cast hBL
        have h1 : |xZ - ((x + dotZ ω h).val : ℤ)| < (B : ℤ) := by
          rw [abs_lt]; constructor <;> omega
        have htri : |(xZ + ∑ j : Fin s, if ω j = true then hZ j else 0) - ((x + dotZ ω h).val : ℤ)| ≤
            |xZ - ((x + dotZ ω h).val : ℤ)| + |∑ j : Fin s, if ω j = true then hZ j else 0| := by
          have : (xZ + ∑ j : Fin s, if ω j = true then hZ j else 0) - ((x + dotZ ω h).val : ℤ) =
              (xZ - ((x + dotZ ω h).val : ℤ)) + (∑ j : Fin s, if ω j = true then hZ j else 0) := by ring
          rw [this]; exact abs_add_le _ _
        push_cast at hBLZ
        linarith
      have hzero : (xZ + ∑ j : Fin s, if ω j = true then hZ j else 0) - ((x + dotZ ω h).val : ℤ) = 0 := by
        obtain ⟨q, hq⟩ := hdvd
        by_contra hne
        have hqne : q ≠ 0 := by intro hq0; apply hne; rw [hq, hq0, mul_zero]
        have h1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hqne
        have h2 : (L : ℤ) ≤ |(L : ℤ) * q| := by
          rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ L)]
          nlinarith
        rw [← hq] at h2; omega
      linarith
    have hphase1 : ∏ ω : Fin s → Bool, conjPow (cubeWeight ω) (e (Q.eval ((x + dotZ ω h).val : ℝ))) = 1 := by
      simp_rw [conjPow_e]
      have hprod_e : ∀ (S : Finset (Fin s → Bool)) (φ : (Fin s → Bool) → ℝ),
          ∏ ω ∈ S, e (φ ω) = e (∑ ω ∈ S, φ ω) := by
        intro S φ
        induction S using Finset.induction_on with
        | empty => simp [e_zero]
        | insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, e_add]
      rw [hprod_e]
      have harg : ∀ ω : Fin s → Bool,
          ((x + dotZ ω h).val : ℝ) = (xZ : ℝ) + ∑ j : Fin s, if ω j = true then (hZ j : ℝ) else 0 := by
        intro ω
        have h1 : (((x + dotZ ω h).val : ℤ) : ℝ) =
            ((xZ + ∑ j : Fin s, if ω j = true then hZ j else 0 : ℤ) : ℝ) := by
          exact_mod_cast hval_eq ω
        simpa [Int.cast_sum, apply_ite] using h1
      simp_rw [harg]
      rw [poly_cube_sum_zero s Q hQ (xZ : ℝ) (fun j => (hZ j : ℝ)), e_zero]
    rw [hphase1, one_mul]
  · push_neg at hall
    obtain ⟨ω₀, hω₀⟩ := hall
    have hg0 : g (x + dotZ ω₀ h) = 0 := hsupp _ hω₀
    have hL0 : ∏ ω : Fin s → Bool, conjPow (cubeWeight ω) (e (Q.eval ((x + dotZ ω h).val : ℝ)) * g (x + dotZ ω h)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ω₀) (by simp [hg0, conjPow])
    have hR0 : ∏ ω : Fin s → Bool, conjPow (cubeWeight ω) (g (x + dotZ ω h)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ω₀) (by simp [hg0, conjPow])
    rw [hL0, hR0]

/-! ### Carry-Array Terminal Cube Bound (Paper 4 Appendix F, lines 829–838) -/

/-- **Carry-Array Terminal Cube Bound (Paper 4 Appendix F, lines 829–838)**:
for ANY `K' ≥ 1`, ANY carry array `c : (Fin K' → Bool) → ZMod L`, and ANY `f : ZMod L → ℂ`,
the squared average over `h ∈ (ZMod L)^{K'}` of the shifted cube-sum norm is bounded by
`gowersNormPow (K' + 1) L f`.
Combined with `Q11602.cyclic_digit_cube_power_saving` at `t = K' + 1`, this unconditionally closes
the terminal `(K' + r)`-cube step of `lem:dual-insert` for ALL `d ≥ 2` and `d = 1` pair. -/
theorem carry_array_cube_bound {K' L : ℕ} [NeZero L]
    (c : (Fin K' → Bool) → ZMod L) (f : ZMod L → ℂ) :
    (((L : ℝ) ^ K')⁻¹ * ∑ h : Fin K' → ZMod L,
      ‖(L : ℂ)⁻¹ * ∑ v : ZMod L,
        ∏ ω : Fin K' → Bool, conjPow (cubeWeight ω) (f (v + dotZ ω h + c ω))‖) ^ 2
      ≤ gowersNormPow (K' + 1) L f := by
  let S : (Fin K' → ZMod L) → ℝ := fun h =>
    ‖(L : ℂ)⁻¹ * ∑ v : ZMod L,
      ∏ ω : Fin K' → Bool, conjPow (cubeWeight ω) (f (v + dotZ ω h + c ω))‖
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast NeZero.pos L
  -- Step 1: Cauchy-Schwarz over `h : Fin K' → ZMod L`
  have hcs1 : (((L : ℝ) ^ K')⁻¹ * ∑ h : Fin K' → ZMod L, S h) ^ 2 ≤
      ((L : ℝ) ^ K')⁻¹ * ∑ h : Fin K' → ZMod L, (S h) ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K' → ZMod L))
      (fun _ => (1 : ℝ)) S
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow] at h1
    rw [mul_pow]
    have hLKpos : (0 : ℝ) < (L : ℝ) ^ K' := pow_pos hLpos K'
    calc (((L : ℝ) ^ K')⁻¹) ^ 2 * (∑ h, S h) ^ 2
        ≤ (((L : ℝ) ^ K')⁻¹) ^ 2 * ((L : ℝ) ^ K' * ∑ h, S h ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = ((L : ℝ) ^ K')⁻¹ * ∑ h, S h ^ 2 := by field_simp [hLKpos.ne']
  -- Step 2: Identify `((L : ℝ)^K')⁻¹ * ∑ h, (S h)^2` with `(gowersIP (K' + 1) L F).re`
  let F : (Fin (K' + 1) → Bool) → ZMod L → ℂ := fun ω v => f (v + c (Fin.tail ω))
  have hIP_eq : gowersIP (K' + 1) L F = ((((L : ℝ) ^ K')⁻¹ * ∑ h : Fin K' → ZMod L, (S h) ^ 2 : ℝ) : ℂ) := by
    rw [gowersIP_split_coord (0 : Fin (K' + 1)) F]
    simp only [Nat.add_sub_cancel]
    let eIdx : Fin K' ≃ {i : Fin (K' + 1) // i ≠ 0} :=
      { toFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
        invFun := fun j => j.1.pred j.2
        left_inv := fun i => Fin.pred_succ i
        right_inv := fun j => Subtype.ext (Fin.succ_pred j.1 j.2) }
    let eH : (Fin K' → ZMod L) ≃ ({i : Fin (K' + 1) // i ≠ 0} → ZMod L) :=
      Equiv.arrowCongr eIdx (Equiv.refl _)
    rw [← Equiv.sum_comp eH]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    have hA : (L : ℂ)⁻¹ * ∑ x : ZMod L,
        ∏ ω ∈ Finset.univ.filter (fun ω : Fin (K' + 1) → Bool => ω 0 = false),
          conjPow (cubeWeight ω)
            (F ω (x + ∑ i : {i : Fin (K' + 1) // i ≠ 0}, if ω i.1 = true then eH h i else 0)) =
        (L : ℂ)⁻¹ * ∑ v : ZMod L,
          ∏ ω' : Fin K' → Bool, conjPow (cubeWeight ω') (f (v + dotZ ω' h + c ω')) := by
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      refine Finset.prod_nbij' (fun ω => Fin.tail ω) (fun ω' => Fin.cons false ω') ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _; simp
      · intro ω hω
        simp only [mem_filter, mem_univ, true_and] at hω
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [hω]
        · intro j; simp [Fin.tail]
      · intro ω' _; funext j; simp [Fin.tail]
      · intro ω hω
        simp only [mem_filter, mem_univ, true_and] at hω
        have hcw : cubeWeight ω = cubeWeight (Fin.tail ω) := by
          unfold cubeWeight
          refine Finset.card_bij (fun i hi => i.pred (by intro h0; subst h0; simp [hω] at hi)) ?_ ?_ ?_
          · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi ⊢
            simpa [Fin.tail] using hi
          · intro i₁ _ i₂ _ heq
            exact Fin.pred_inj.1 heq
          · intro j hj; refine ⟨j.succ, ?_, Fin.pred_succ j⟩
            simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact hj
        have hdot : (∑ i : {i : Fin (K' + 1) // i ≠ 0}, if ω i.1 = true then eH h i else 0) =
            dotZ (Fin.tail ω) h := by
          unfold dotZ; rw [← Equiv.sum_comp eIdx]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [eIdx, eH, Fin.tail]; rfl
        rw [hcw, hdot]
    have hB : (L : ℂ)⁻¹ * ∑ y : ZMod L,
        ∏ ω ∈ Finset.univ.filter (fun ω : Fin (K' + 1) → Bool => ω 0 = false),
          conjPow (cubeWeight ω)
            (F (Function.update ω 0 true)
              (y + ∑ i : {i : Fin (K' + 1) // i ≠ 0}, if ω i.1 = true then eH h i else 0)) =
        (L : ℂ)⁻¹ * ∑ v : ZMod L,
          ∏ ω' : Fin K' → Bool, conjPow (cubeWeight ω') (f (v + dotZ ω' h + c ω')) := by
      have htail : ∀ ω : Fin (K' + 1) → Bool, Fin.tail (Function.update ω 0 true) = Fin.tail ω := by
        intro ω; funext j; simp [Fin.tail, Fin.succ_ne_zero]
      have hFeq : ∀ ω x, F (Function.update ω 0 true) x = F ω x := by
        intro ω x; simp [F, htail]
      simp_rw [hFeq]; exact hA
    rw [hA, hB, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  -- Step 3: Apply Gowers-Cauchy-Schwarz + translation invariance!
  have hcs2 := gowers_cauchy_schwarz (Nat.le_add_left 1 K') F
  have hrhs : ∏ ω : Fin (K' + 1) → Bool, gowersNormPow (K' + 1) L (F ω) =
      gowersNormPow (K' + 1) L f ^ (2 ^ (K' + 1)) := by
    have htr : ∀ ω : Fin (K' + 1) → Bool, gowersNormPow (K' + 1) L (F ω) = gowersNormPow (K' + 1) L f :=
      fun ω => gowersNormPow_translate f (c (Fin.tail ω))
    simp_rw [htr]
    simp [Finset.prod_const]
  rw [hIP_eq, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)),
    hrhs] at hcs2
  have hle : ((L : ℝ) ^ K')⁻¹ * ∑ h : Fin K' → ZMod L, (S h) ^ 2 ≤ gowersNormPow (K' + 1) L f := by
    by_contra hlt
    push_neg at hlt
    have hnn : 0 ≤ gowersNormPow (K' + 1) L f := gowersNormPow_nonneg (by omega) f
    have hstrict : gowersNormPow (K' + 1) L f ^ (2 ^ (K' + 1)) <
        (((L : ℝ) ^ K')⁻¹ * ∑ h : Fin K' → ZMod L, (S h) ^ 2) ^ (2 ^ (K' + 1)) :=
      pow_lt_pow_left₀ hlt hnn (by positivity)
    linarith
  exact hcs1.trans hle



lemma e_nat_mul (n : ℕ) (t : ℝ) : e ((n : ℝ) * t) = (e t) ^ n := by
  induction n with
  | zero => simp [e_zero]
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul, e_add, ih, pow_succ]

/-- Orthogonality of additive characters on `range N`: `∑_{ξ < N} e(ξ * z / N) = N` if `N ∣ z` else `0`. -/
lemma sum_e_div_nat (N : ℕ) (hN : 0 < N) (z : ℤ) :
    ∑ ξ ∈ range N, e ((ξ : ℝ) * (z : ℝ) / (N : ℝ)) =
      if (N : ℤ) ∣ z then (N : ℂ) else 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpow : ∀ ξ : ℕ, e ((ξ : ℝ) * (z : ℝ) / (N : ℝ)) = (e ((z : ℝ) / (N : ℝ))) ^ ξ := by
    intro ξ; rw [← e_nat_mul]; congr 1; ring
  simp_rw [hpow]
  by_cases hdvd : (N : ℤ) ∣ z
  · rw [if_pos hdvd]
    obtain ⟨q, rfl⟩ := hdvd
    have h1 : e (((N : ℤ) * q : ℤ) / (N : ℝ)) = 1 := by
      have : (((N : ℤ) * q : ℤ) : ℝ) / (N : ℝ) = (q : ℝ) := by
        push_cast; field_simp [hNpos.ne']
      rw [this, e_int]
    rw [h1]; simp
  · rw [if_neg hdvd]
    have hne1 : e ((z : ℝ) / (N : ℝ)) ≠ 1 := by
      intro h1
      obtain ⟨q, hq⟩ := (e_eq_one_iff _).1 h1
      apply hdvd
      refine ⟨q, ?_⟩
      have hreal : (z : ℝ) = (N : ℝ) * (q : ℝ) := by
        have := (div_eq_iff hNpos.ne').1 hq; linarith
      exact_mod_cast hreal
    rw [geom_sum_eq hne1]
    have hN1 : (e ((z : ℝ) / (N : ℝ))) ^ N = 1 := by
      rw [← e_nat_mul]
      have : (N : ℝ) * ((z : ℝ) / (N : ℝ)) = (z : ℝ) := by field_simp [hNpos.ne']
      rw [this, e_int]
    rw [hN1, sub_self, zero_div]

/-- Norm of `1 - e(t)` equals `2 * |sin(π t)|`. -/
lemma norm_one_sub_e (t : ℝ) : ‖1 - e t‖ = 2 * |Real.sin (Real.pi * t)| := by
  have hsq : ‖1 - e t‖ ^ 2 = 4 * Real.sin (Real.pi * t) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    unfold e
    have harg : 2 * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
      Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_im, zero_add]
    have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    have hcos2 : Real.cos (2 * Real.pi * t) = 1 - 2 * Real.sin (Real.pi * t) ^ 2 := by
      have := Real.cos_two_mul' (Real.pi * t)
      have hsc1 := Real.sin_sq_add_cos_sq (Real.pi * t)
      have h2 : 2 * Real.pi * t = 2 * (Real.pi * t) := by ring
      rw [h2, this]; linarith
    nlinarith
  have hsq2 : (2 * |Real.sin (Real.pi * t)|) ^ 2 = 4 * Real.sin (Real.pi * t) ^ 2 := by
    rw [mul_pow, sq_abs]; ring
  nlinarith [norm_nonneg (1 - e t), abs_nonneg (Real.sin (Real.pi * t))]

/-- Harmonic sum bound: `∑_{m ∈ Icc 1 n} (m : ℝ)⁻¹ ≤ 1 + Real.log n` for `n ≥ 1`. -/
lemma harmonic_le_one_add_log : ∀ n : ℕ, 1 ≤ n →
    ∑ m ∈ Icc 1 n, ((m : ℝ)⁻¹) ≤ 1 + Real.log (n : ℝ) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hn1 : 1 ≤ n := by omega
      have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hih := ih hn1
      have hstep : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hratio : 0 < ((n + 1 : ℕ) : ℝ) / (n : ℝ) := div_pos hn1_pos hn_pos
        have hlog := Real.one_sub_inv_le_log_of_pos hratio
        rw [Real.log_div hn1_pos.ne' hn_pos.ne'] at hlog
        have hdiff : 1 - (((n + 1 : ℕ) : ℝ) / (n : ℝ))⁻¹ = ((n + 1 : ℕ) : ℝ)⁻¹ := by
          push_cast; field_simp [hn_pos.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]; ring
        linarith
      linarith

/-! ### Fejér weight properties and discrete Fourier representation on `ZMod (2 * Y)` -/

lemma fejerWeight_nonneg (J : ℕ) (s : ℤ) : 0 ≤ fejerWeight J s := by
  unfold fejerWeight
  split_ifs with h
  · apply div_nonneg _ (sq_nonneg _)
    have hlt : (|s| : ℝ) < (J : ℝ) := by exact_mod_cast h
    linarith
  · exact le_refl 0

private lemma sum_swap3 {α β γ : Type*} (s₁ : Finset α) (s₂ : Finset β) (s₃ : Finset γ)
    (F : α → β → γ → ℂ) :
    ∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, F a b c = ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ a ∈ s₁, F a b c := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm


/-- Sum of `fejerWeight J s` over `s ∈ Ioo (-J) J` equals `1` for `J ≥ 1`. -/
lemma sum_fejerWeight_eq_one (J : ℕ) (hJ : 1 ≤ J) :
    ∑ s ∈ Ioo (-(J : ℤ)) J, fejerWeight J s = 1 := by
  have hJ0 : (J : ℝ) ≠ 0 := by exact_mod_cast (by omega : J ≠ 0)
  have hsplit : Ioo (-(J : ℤ)) J = (Ico (0 : ℤ) J) ∪ (Ioo (-(J : ℤ)) 0) := by
    ext x; simp only [mem_Ioo, mem_union, mem_Ico]; omega
  have hdisj : Disjoint (Ico (0 : ℤ) J) (Ioo (-(J : ℤ)) 0) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_Ico, mem_Ioo] at hx1 hx2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hpos : ∑ s ∈ Ico (0 : ℤ) J, fejerWeight J s =
      ∑ k ∈ range J, ((J : ℝ) - (k : ℝ)) / (J : ℝ) ^ 2 := by
    refine Finset.sum_nbij' (fun s => s.toNat) (fun k => (k : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro s hs; simp only [mem_Ico, mem_range] at hs ⊢; omega
    · intro k hk; simp only [mem_range, mem_Ico] at hk ⊢; omega
    · intro s hs; simp only [mem_Ico] at hs; omega
    · intro k _; simp
    · intro s hs
      simp only [mem_Ico] at hs
      unfold fejerWeight
      have hsR : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs.1
      rw [if_pos (by rw [abs_of_nonneg hs.1]; exact hs.2), abs_of_nonneg hsR]
      have : (s.toNat : ℝ) = (s : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hs.1
      rw [this]
  have hneg : ∑ s ∈ Ioo (-(J : ℤ)) 0, fejerWeight J s =
      ∑ k ∈ Ico 1 J, ((J : ℝ) - (k : ℝ)) / (J : ℝ) ^ 2 := by
    refine Finset.sum_nbij' (fun s => (-s).toNat) (fun k => -(k : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro s hs; simp only [mem_Ioo, mem_Ico] at hs ⊢; omega
    · intro k hk; simp only [mem_Ico, mem_Ioo] at hk ⊢; omega
    · intro s hs; simp only [mem_Ioo] at hs; omega
    · intro k _; simp
    · intro s hs
      simp only [mem_Ioo] at hs
      unfold fejerWeight
      have hsR : (s : ℝ) < 0 := by exact_mod_cast hs.2
      rw [if_pos (by rw [abs_of_neg hs.2]; omega), abs_of_neg hsR]
      have : ((-s).toNat : ℝ) = -(s : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -s)
      rw [this]
  rw [hpos, hneg]
  have hrange : range J = insert 0 (Ico 1 J) := by
    ext k; simp only [mem_range, mem_insert, mem_Ico]; omega
  rw [hrange, Finset.sum_insert (by simp), add_assoc, ← Finset.sum_add_distrib]
  have hsum_k : ∑ k ∈ Ico 1 J, (((J : ℝ) - (k : ℝ)) / (J : ℝ) ^ 2 + ((J : ℝ) - (k : ℝ)) / (J : ℝ) ^ 2) =
      ((J : ℝ) ^ 2 - (J : ℝ)) / (J : ℝ) ^ 2 := by
    have h1 : ∑ k ∈ Ico 1 J, (((J : ℝ) - (k : ℝ)) / (J : ℝ) ^ 2 + ((J : ℝ) - (k : ℝ)) / (J : ℝ) ^ 2) =
        (2 * ∑ k ∈ Ico 1 J, ((J : ℝ) - (k : ℝ))) / (J : ℝ) ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1]
    congr 1
    have hsum_nat : 2 * ∑ k ∈ range J, k = J * (J - 1) := by
      have := Finset.sum_range_id_mul_two J; linarith
    have hsum_Ico : ∑ k ∈ Ico 1 J, (k : ℝ) = ∑ k ∈ range J, (k : ℝ) := by
      rw [hrange, Finset.sum_insert (by simp)]; simp
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, hsum_Ico]
    have hcast : 2 * ∑ k ∈ range J, (k : ℝ) = (J : ℝ) * ((J : ℝ) - 1) := by
      have h1' : ((2 * ∑ k ∈ range J, k : ℕ) : ℝ) = ((J * (J - 1) : ℕ) : ℝ) := by exact_mod_cast hsum_nat
      rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hJ] at h1'
      simpa using h1'
    have hJsub : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := Nat.cast_sub hJ
    rw [hJsub]; linarith
  rw [hsum_k]
  field_simp [hJ0]
  ring

/-! ### Discrete Fourier `L¹` mass of an arithmetic progression indicator on `ZMod L` -/

/-- Indicator of the arithmetic progression `{v₀ + M_dil * y | 0 ≤ y < Y}` in `ZMod L`. -/
noncomputable def apInd (L M_dil Y : ℕ) [NeZero L] (v₀ : ZMod L) (v : ZMod L) : ℂ :=
  ∑ y ∈ range Y, if v = v₀ + ((M_dil * y : ℕ) : ZMod L) then (1 : ℂ) else 0

/-- Exact discrete Fourier inversion for `apInd` on `ZMod L`. -/
lemma apInd_fourier_inversion (L M_dil Y : ℕ) [NeZero L] (v₀ v : ZMod L) :
    apInd L M_dil Y v₀ v =
      (L : ℂ)⁻¹ * ∑ ξ : ZMod L,
        (∑ y ∈ range Y, e (-((ξ.val : ℝ) * ((v₀ + ((M_dil * y : ℕ) : ZMod L)).val : ℝ)) / (L : ℝ))) *
        e (((ξ * v).val : ℝ) / (L : ℝ)) := by
  have hLpos : 0 < L := NeZero.pos L
  have hLposR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  -- Swap `ξ` and `y`
  have hswap :
      ∑ ξ : ZMod L,
        (∑ y ∈ range Y, e (-((ξ.val : ℝ) * ((v₀ + ((M_dil * y : ℕ) : ZMod L)).val : ℝ)) / (L : ℝ))) *
        e (((ξ * v).val : ℝ) / (L : ℝ)) =
      ∑ y ∈ range Y, ∑ ξ ∈ range L,
        e ((ξ : ℝ) * (((v.val : ℤ) - ((v₀ + ((M_dil * y : ℕ) : ZMod L)).val : ℤ) : ℤ) : ℝ) / (L : ℝ)) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine Finset.sum_nbij' (fun ξ : ZMod L => ξ.val) (fun k : ℕ => (k : ZMod L)) ?_ ?_ ?_ ?_ ?_
    · intro ξ _; exact mem_range.2 (ZMod.val_lt ξ)
    · intro _ _; exact Finset.mem_univ _
    · intro ξ _; exact ZMod.natCast_zmod_val ξ
    · intro k hk; exact ZMod.val_natCast_of_lt (mem_range.1 hk)
    · intro ξ _
      have he_val : e (((ξ * v).val : ℝ) / (L : ℝ)) = e (((ξ.val : ℝ) * (v.val : ℝ)) / (L : ℝ)) := by
        have hmod : (ξ * v).val = (ξ.val * v.val) % L := ZMod.val_mul ξ v
        have hdiv := Nat.div_add_mod (ξ.val * v.val) L
        have hcast : ((ξ.val : ℝ) * (v.val : ℝ)) =
            (L : ℝ) * ((ξ.val * v.val / L : ℕ) : ℝ) + (((ξ.val * v.val) % L : ℕ) : ℝ) := by
          exact_mod_cast hdiv.symm
        have hci : (((ξ.val * v.val / L : ℕ) : ℤ) : ℝ) = ((ξ.val * v.val / L : ℕ) : ℝ) := by norm_cast
        have hdiff : ((ξ.val : ℝ) * (v.val : ℝ)) / (L : ℝ) =
            (((ξ * v).val : ℝ) / (L : ℝ)) + (((ξ.val * v.val / L : ℕ) : ℤ) : ℝ) := by
          rw [hmod, hci]; field_simp [hLposR.ne']; linarith
        rw [hdiff, e_add, e_int, mul_one]
      rw [he_val, ← e_add]
      congr 1; push_cast; ring
  rw [hswap]
  simp_rw [sum_e_div_nat L hLpos]
  rw [Finset.mul_sum]
  unfold apInd
  refine Finset.sum_congr rfl fun y _ => ?_
  set w : ZMod L := v₀ + ((M_dil * y : ℕ) : ZMod L)
  have hiff : ((L : ℤ) ∣ ((v.val : ℤ) - (w.val : ℤ))) ↔ v = w := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_eq_zero]
  by_cases hv : v = w
  · rw [ite_eq_left hv, ite_eq_left (hiff.2 hv)]
    exact (inv_mul_cancel₀ hL0).symm
  · rw [ite_eq_right hv, ite_eq_right (fun hd => hv (hiff.1 hd)), mul_zero]

private lemma prog_fourier_inner_norm (L M_dil Y g M' L' : ℕ) [NeZero L]
    (hg_pos : 0 < g) (hL'_pos : 0 < L') (hM_eq : M_dil = g * M') (hL_eq : L = g * L')
    (v₀ : ZMod L) (ξ : ZMod L) :
    ‖∑ y ∈ range Y, e (-((ξ.val : ℝ) * ((v₀ + ((M_dil * y : ℕ) : ZMod L)).val : ℝ)) / (L : ℝ))‖ =
    ‖∑ y ∈ range Y, e (-((((ξ.val * M') % L' : ℕ) : ℝ) * (y : ℝ)) / (L' : ℝ))‖ := by
  have hL'_posR : (0 : ℝ) < (L' : ℝ) := by exact_mod_cast hL'_pos
  have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
  have hL_cast : (L : ℝ) = (g : ℝ) * (L' : ℝ) := by exact_mod_cast hL_eq
  have hM_cast : (M_dil : ℝ) = (g : ℝ) * (M' : ℝ) := by exact_mod_cast hM_eq
  have hmod_term : ∀ y : ℕ,
      e (-((ξ.val : ℝ) * ((v₀ + ((M_dil * y : ℕ) : ZMod L)).val : ℝ)) / (L : ℝ)) =
      e (-((ξ.val : ℝ) * (v₀.val : ℝ)) / (L : ℝ)) *
      e (-((((ξ.val * M') % L' : ℕ) : ℝ) * (y : ℝ)) / (L' : ℝ)) := by
    intro y
    rw [← e_add]
    have hval_add : (v₀ + ((M_dil * y : ℕ) : ZMod L)).val = (v₀.val + M_dil * y) % L := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
    have hdiv1 := Nat.div_add_mod (v₀.val + M_dil * y) L
    have hdiv2 := Nat.div_add_mod (ξ.val * M') L'
    have hcast1 : (v₀.val : ℝ) + (M_dil : ℝ) * (y : ℝ) =
        (L : ℝ) * (((v₀.val + M_dil * y) / L : ℕ) : ℝ) + (((v₀.val + M_dil * y) % L : ℕ) : ℝ) := by
      exact_mod_cast hdiv1.symm
    have hcast2 : (ξ.val : ℝ) * (M' : ℝ) =
        (L' : ℝ) * ((ξ.val * M' / L' : ℕ) : ℝ) + (((ξ.val * M') % L' : ℕ) : ℝ) := by
      exact_mod_cast hdiv2.symm
    let k : ℤ := ((ξ.val * ((v₀.val + M_dil * y) / L) : ℕ) : ℤ) - ((ξ.val * M' / L' * y : ℕ) : ℤ)
    have hdiff : -((ξ.val : ℝ) * ((v₀ + ((M_dil * y : ℕ) : ZMod L)).val : ℝ)) / (L : ℝ) =
        (-((ξ.val : ℝ) * (v₀.val : ℝ)) / (L : ℝ) +
          -((((ξ.val * M') % L' : ℕ) : ℝ) * (y : ℝ)) / (L' : ℝ)) + (k : ℝ) := by
      rw [hval_add]
      have hkR : (k : ℝ) = (ξ.val : ℝ) * (((v₀.val + M_dil * y) / L : ℕ) : ℝ) -
          ((ξ.val * M' / L' : ℕ) : ℝ) * (y : ℝ) := by
        dsimp only [k]
        rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_mul]
      rw [hkR, hL_cast]
      have hcast1' : (v₀.val : ℝ) + (g : ℝ) * (M' : ℝ) * (y : ℝ) =
          (g : ℝ) * (L' : ℝ) * (((v₀.val + M_dil * y) / L : ℕ) : ℝ) + (((v₀.val + M_dil * y) % L : ℕ) : ℝ) := by
        rw [← hM_cast, ← hL_cast]; exact hcast1
      have hkey : (ξ.val : ℝ) * (((v₀.val + M_dil * y) % L : ℕ) : ℝ) =
          (ξ.val : ℝ) * (v₀.val : ℝ) + (g : ℝ) * (((ξ.val * M') % L' : ℕ) : ℝ) * (y : ℝ) -
          (g : ℝ) * (L' : ℝ) * ((ξ.val : ℝ) * (((v₀.val + M_dil * y) / L : ℕ) : ℝ) -
            ((ξ.val * M' / L' : ℕ) : ℝ) * (y : ℝ)) := by
        have h1 : (ξ.val : ℝ) * ((v₀.val : ℝ) + (g : ℝ) * (M' : ℝ) * (y : ℝ)) =
            (ξ.val : ℝ) * ((g : ℝ) * (L' : ℝ) * (((v₀.val + M_dil * y) / L : ℕ) : ℝ) +
              (((v₀.val + M_dil * y) % L : ℕ) : ℝ)) := congr_arg ((ξ.val : ℝ) * ·) hcast1'
        have h2 : ((g : ℝ) * (y : ℝ)) * ((ξ.val : ℝ) * (M' : ℝ)) =
            ((g : ℝ) * (y : ℝ)) * ((L' : ℝ) * ((ξ.val * M' / L' : ℕ) : ℝ) +
              (((ξ.val * M') % L' : ℕ) : ℝ)) := congr_arg (((g : ℝ) * (y : ℝ)) * ·) hcast2
        linarith
      field_simp [hgR, hL'_posR.ne']
      linarith
    rw [hdiff, e_add, e_int, mul_one]
  simp_rw [hmod_term, ← Finset.mul_sum, norm_mul, norm_e, one_mul]

private lemma prog_fourier_fiber (g M' L' : ℕ) (hL'_pos : 0 < L') (hcop : Nat.Coprime M' L')
    (f : ℕ → ℝ) :
    ∑ ξ ∈ range (g * L'), f ((ξ * M') % L') = (g : ℝ) * ∑ r ∈ range L', f r := by
  have hsplit : ∑ ξ ∈ range (g * L'), f ((ξ * M') % L') =
      ∑ q ∈ range g, ∑ j ∈ range L', f (((j + L' * q) * M') % L') := by
    rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun ξ => (ξ / L', ξ % L')) (fun p => p.2 + L' * p.1) ?_ ?_ ?_ ?_ ?_
    · intro ξ hξ
      simp only [mem_range, mem_product] at hξ ⊢
      refine ⟨?_, Nat.mod_lt ξ hL'_pos⟩
      rw [Nat.div_lt_iff_lt_mul hL'_pos]; linarith
    · intro p hp
      simp only [mem_product, mem_range] at hp ⊢
      have : p.1 + 1 ≤ g := hp.1
      calc p.2 + L' * p.1 < L' + L' * p.1 := Nat.add_lt_add_right hp.2 _
        _ = L' * (p.1 + 1) := by ring
        _ ≤ L' * g := Nat.mul_le_mul_left _ this
        _ = g * L' := mul_comm _ _
    · intro ξ _; exact Nat.mod_add_div ξ L'
    · intro p hp
      simp only [mem_product, mem_range] at hp
      ext
      · rw [Nat.add_mul_div_left _ _ hL'_pos, Nat.div_eq_of_lt hp.2, zero_add]
      · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.2]
    · intro ξ _
      have hξeq : ξ % L' + L' * (ξ / L') = ξ := Nat.mod_add_div ξ L'
      simp only [hξeq]
  rw [hsplit]
  have hq_indep : ∀ q : ℕ, ∑ j ∈ range L', f (((j + L' * q) * M') % L') = ∑ r ∈ range L', f r := by
    intro q
    have hmod : ∀ j : ℕ, ((j + L' * q) * M') % L' = (j * M') % L' := by
      intro j
      have : (j + L' * q) * M' = j * M' + L' * (q * M') := by ring
      rw [this, Nat.add_mul_mod_self_left]
    simp_rw [hmod]
    have : NeZero L' := ⟨hL'_pos.ne'⟩
    have hunit : IsUnit ((M' : ZMod L')) := (ZMod.isUnit_iff_coprime M' L').2 hcop
    obtain ⟨u, hu⟩ := hunit
    have hu_mul : (u : ZMod L') * ((u⁻¹ : (ZMod L')ˣ) : ZMod L') = 1 := Units.mul_inv u
    have hu_inv_mul : ((u⁻¹ : (ZMod L')ˣ) : ZMod L') * (u : ZMod L') = 1 := Units.inv_mul u
    refine Finset.sum_nbij' (fun j => (j * M') % L') (fun r => (r * (u⁻¹ : (ZMod L')ˣ).val.val) % L')
      ?_ ?_ ?_ ?_ ?_
    · intro j _; exact mem_range.2 (Nat.mod_lt _ hL'_pos)
    · intro r _; exact mem_range.2 (Nat.mod_lt _ hL'_pos)
    · intro j hj
      rw [mem_range] at hj
      have hz : ((((j * M') % L' * (u⁻¹ : (ZMod L')ˣ).val.val) % L' : ℕ) : ZMod L') = (j : ZMod L') := by
        rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val,
          ← hu, mul_assoc, hu_mul, mul_one]
      have hlt1 : ((j * M') % L' * (u⁻¹ : (ZMod L')ˣ).val.val) % L' < L' := Nat.mod_lt _ hL'_pos
      have := congr_arg ZMod.val hz
      rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hj] at this
    · intro r hr
      rw [mem_range] at hr
      have hz : ((((r * (u⁻¹ : (ZMod L')ˣ).val.val) % L' * M') % L' : ℕ) : ZMod L') = (r : ZMod L') := by
        rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val,
          ← hu, mul_assoc, hu_inv_mul, mul_one]
      have hlt1 : ((r * (u⁻¹ : (ZMod L')ˣ).val.val) % L' * M') % L' < L' := Nat.mod_lt _ hL'_pos
      have := congr_arg ZMod.val hz
      rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hr] at this
    · intro _ _; rfl
  simp_rw [hq_indep]
  simp [nsmul_eq_mul]

private lemma prog_fourier_dirichlet_term (L' Y r : ℕ) (hL'_pos : 0 < L') (hr1 : 1 ≤ r) (hr2 : r < L') :
    ‖∑ y ∈ range Y, e (-((r : ℝ) * (y : ℝ)) / (L' : ℝ))‖ ≤
      (L' : ℝ) / (2 * ((min r (L' - r) : ℕ) : ℝ)) := by
  have hL'_posR : (0 : ℝ) < (L' : ℝ) := by exact_mod_cast hL'_pos
  have hpow : ∀ y : ℕ, e (-((r : ℝ) * (y : ℝ)) / (L' : ℝ)) = (e (-(r : ℝ) / (L' : ℝ))) ^ y := by
    intro y; rw [← e_nat_mul]; congr 1; ring
  simp_rw [hpow]
  have hne1 : e (-(r : ℝ) / (L' : ℝ)) ≠ 1 := by
    intro h1
    obtain ⟨q, hq⟩ := (e_eq_one_iff _).1 h1
    have hreal : -(r : ℝ) = (L' : ℝ) * (q : ℝ) := by
      have := (div_eq_iff hL'_posR.ne').1 hq; linarith
    have hint : -(r : ℤ) = (L' : ℤ) * q := by exact_mod_cast hreal
    have hq_neg : q ≤ -1 := by nlinarith
    have h1 : (L' : ℤ) ≤ (r : ℤ) := by nlinarith
    omega
  rw [geom_sum_eq hne1, norm_div]
  have hnum : ‖(e (-(r : ℝ) / (L' : ℝ))) ^ Y - 1‖ ≤ 2 := by
    calc ‖(e (-(r : ℝ) / (L' : ℝ))) ^ Y - 1‖
        ≤ ‖(e (-(r : ℝ) / (L' : ℝ))) ^ Y‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_pow, norm_e, one_pow, norm_one]
      _ = 2 := by norm_num
  have hden : ‖e (-(r : ℝ) / (L' : ℝ)) - 1‖ = 2 * |Real.sin (Real.pi * ((r : ℝ) / (L' : ℝ)))| := by
    rw [norm_sub_rev, norm_one_sub_e]
    have : Real.pi * (-(r : ℝ) / (L' : ℝ)) = -(Real.pi * ((r : ℝ) / (L' : ℝ))) := by ring
    rw [this, Real.sin_neg, abs_neg]
  have hsin_lb : 2 * ((min r (L' - r) : ℕ) : ℝ) / (L' : ℝ) ≤ |Real.sin (Real.pi * ((r : ℝ) / (L' : ℝ)))| := by
    let m : ℕ := min r (L' - r)
    have hm_le : 2 * m ≤ L' := by omega
    have hx_nonneg : 0 ≤ Real.pi * ((m : ℝ) / (L' : ℝ)) := by positivity
    have hx_le : Real.pi * ((m : ℝ) / (L' : ℝ)) ≤ Real.pi / 2 := by
      have h1 : (m : ℝ) / (L' : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hL'_posR (by norm_num : (0 : ℝ) < 2)]
        have : (2 * m : ℝ) ≤ (L' : ℝ) := by exact_mod_cast hm_le
        linarith
      nlinarith [Real.pi_pos]
    have hjordan := Real.mul_le_sin hx_nonneg hx_le
    have hsimp : 2 / Real.pi * (Real.pi * ((m : ℝ) / (L' : ℝ))) = 2 * (m : ℝ) / (L' : ℝ) := by
      field_simp [Real.pi_pos.ne']
    rw [hsimp] at hjordan
    have hsin_eq : Real.sin (Real.pi * ((r : ℝ) / (L' : ℝ))) = Real.sin (Real.pi * ((m : ℝ) / (L' : ℝ))) := by
      by_cases hrm : r ≤ L' - r
      · have hm_r : m = r := min_eq_left hrm
        rw [hm_r]
      · have hm_r : m = L' - r := min_eq_right (by omega)
        rw [hm_r]
        have harg : Real.pi * (((L' - r : ℕ) : ℝ) / (L' : ℝ)) =
            Real.pi - Real.pi * ((r : ℝ) / (L' : ℝ)) := by
          rw [Nat.cast_sub (le_of_lt hr2)]
          field_simp [hL'_posR.ne']
        rw [harg, Real.sin_pi_sub]
    rw [hsin_eq, abs_of_nonneg (le_trans (by positivity) hjordan)]
    exact hjordan
  have hm_pos : (0 : ℝ) < ((min r (L' - r) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < min r (L' - r))
  have hden_lb : 4 * ((min r (L' - r) : ℕ) : ℝ) / (L' : ℝ) ≤ ‖e (-(r : ℝ) / (L' : ℝ)) - 1‖ := by
    rw [hden]
    have h2 : 2 * (2 * ((min r (L' - r) : ℕ) : ℝ) / (L' : ℝ)) = 4 * ((min r (L' - r) : ℕ) : ℝ) / (L' : ℝ) := by ring
    linarith [hsin_lb, h2]
  calc ‖(e (-(r : ℝ) / (L' : ℝ))) ^ Y - 1‖ / ‖e (-(r : ℝ) / (L' : ℝ)) - 1‖
      ≤ 2 / (4 * ((min r (L' - r) : ℕ) : ℝ) / (L' : ℝ)) :=
        div_le_div₀ (by norm_num) hnum (by positivity) hden_lb
    _ = (L' : ℝ) / (2 * ((min r (L' - r) : ℕ) : ℝ)) := by
        field_simp [hL'_posR.ne', hm_pos.ne']; ring

private lemma prog_fourier_dirichlet_l1 (L' Y : ℕ) (hL'_pos : 0 < L') (hYL' : Y ≤ L') :
    (L' : ℝ)⁻¹ * ∑ r ∈ range L', ‖∑ y ∈ range Y, e (-((r : ℝ) * (y : ℝ)) / (L' : ℝ))‖ ≤
      2 + Real.log (L' : ℝ) := by
  have hL'_posR : (0 : ℝ) < (L' : ℝ) := by exact_mod_cast hL'_pos
  have hrange : range L' = insert 0 (Ico 1 L') := by
    ext r; simp only [mem_range, mem_insert, mem_Ico]; omega
  rw [hrange, Finset.sum_insert (by simp)]
  have hr0 : ‖∑ y ∈ range Y, e (-(((0 : ℕ) : ℝ) * (y : ℝ)) / (L' : ℝ))‖ = (Y : ℝ) := by
    simp [e_zero]
  have hr_nz : ∀ r ∈ Ico 1 L',
      ‖∑ y ∈ range Y, e (-((r : ℝ) * (y : ℝ)) / (L' : ℝ))‖ ≤
        (L' : ℝ) / (2 * ((min r (L' - r) : ℕ) : ℝ)) := fun r hr =>
    prog_fourier_dirichlet_term L' Y r hL'_pos (mem_Ico.1 hr).1 (mem_Ico.1 hr).2
  have hsum_nz : ∑ r ∈ Ico 1 L', ‖∑ y ∈ range Y, e (-((r : ℝ) * (y : ℝ)) / (L' : ℝ))‖ ≤
      (L' : ℝ) * ∑ m ∈ Icc 1 L', ((m : ℝ)⁻¹) := by
    refine (Finset.sum_le_sum hr_nz).trans ?_
    set half := L' / 2
    have hsplit_Ico : Ico 1 L' = (Icc 1 half) ∪ (Ico (half + 1) L') := by
      ext r; simp only [mem_Ico, mem_union, mem_Icc]; omega
    have hdisj_Ico : Disjoint (Icc 1 half) (Ico (half + 1) L') := by
      rw [Finset.disjoint_left]; intro r h1 h2; simp only [mem_Icc, mem_Ico] at h1 h2; omega
    rw [hsplit_Ico, Finset.sum_union hdisj_Ico]
    have hleft : ∑ r ∈ Icc 1 half, (L' : ℝ) / (2 * ((min r (L' - r) : ℕ) : ℝ)) ≤
        ((L' : ℝ) / 2) * ∑ m ∈ Icc 1 L', ((m : ℝ)⁻¹) := by
      have hpt : ∀ r ∈ Icc 1 half, (L' : ℝ) / (2 * ((min r (L' - r) : ℕ) : ℝ)) = ((L' : ℝ) / 2) * ((r : ℝ)⁻¹) := by
        intro r hr; simp only [mem_Icc] at hr
        have hmin : min r (L' - r) = r := min_eq_left (by omega)
        rw [hmin]; ring
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => by simp only [mem_Icc] at hr ⊢; omega)
        (fun _ _ _ => by positivity)
    have hright : ∑ r ∈ Ico (half + 1) L', (L' : ℝ) / (2 * ((min r (L' - r) : ℕ) : ℝ)) ≤
        ((L' : ℝ) / 2) * ∑ m ∈ Icc 1 L', ((m : ℝ)⁻¹) := by
      have hpt : ∀ r ∈ Ico (half + 1) L',
          (L' : ℝ) / (2 * ((min r (L' - r) : ℕ) : ℝ)) = ((L' : ℝ) / 2) * (((L' - r : ℕ) : ℝ)⁻¹) := by
        intro r hr; simp only [mem_Ico] at hr
        have hmin : min r (L' - r) = L' - r := min_eq_right (by omega)
        rw [hmin]; ring
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hbij : ∑ r ∈ Ico (half + 1) L', (((L' - r : ℕ) : ℝ)⁻¹) =
          ∑ m ∈ Icc 1 (L' - (half + 1)), ((m : ℝ)⁻¹) := by
        refine Finset.sum_nbij' (fun r => L' - r) (fun m => L' - m) ?_ ?_ ?_ ?_ ?_
        · intro r hr; simp only [mem_Ico, mem_Icc] at hr ⊢; omega
        · intro m hm; simp only [mem_Icc, mem_Ico] at hm ⊢; omega
        · intro r hr; simp only [mem_Ico] at hr; omega
        · intro m hm; simp only [mem_Icc] at hm; omega
        · intro _ _; rfl
      rw [hbij]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => by simp only [mem_Icc] at hm ⊢; omega)
        (fun _ _ _ => by positivity)
    linarith
  have hY_div : (L' : ℝ)⁻¹ * (Y : ℝ) ≤ 1 := by
    rw [inv_mul_le_iff₀ hL'_posR, mul_one]; exact_mod_cast hYL'
  have hharm := harmonic_le_one_add_log L' hL'_pos
  calc (L' : ℝ)⁻¹ * (‖∑ y ∈ range Y, e (-(((0 : ℕ) : ℝ) * (y : ℝ)) / (L' : ℝ))‖ +
          ∑ r ∈ Ico 1 L', ‖∑ y ∈ range Y, e (-((r : ℝ) * (y : ℝ)) / (L' : ℝ))‖)
      ≤ (L' : ℝ)⁻¹ * ((Y : ℝ) + (L' : ℝ) * ∑ m ∈ Icc 1 L', ((m : ℝ)⁻¹)) := by
        rw [hr0]; exact mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hsum_nz) (by positivity)
    _ = (L' : ℝ)⁻¹ * (Y : ℝ) + ∑ m ∈ Icc 1 L', ((m : ℝ)⁻¹) := by
        field_simp [hL'_posR.ne']
    _ ≤ 1 + (1 + Real.log (L' : ℝ)) := add_le_add hY_div hharm
    _ = 2 + Real.log (L' : ℝ) := by ring

/-- **Arithmetic progression Fourier `L¹` mass bound (zero `M_dil` loss)**:
for `1 ≤ M_dil`, `1 ≤ Y`, `M_dil * Y ≤ L`, the discrete Fourier `L¹` norm of `apInd L M_dil Y v₀`
is at most `2 + Real.log L`. -/
theorem prog_fourier_l1_le (L M_dil Y : ℕ) [NeZero L]
    (hM : 1 ≤ M_dil) (_hY : 1 ≤ Y) (hMYL : M_dil * Y ≤ L) (v₀ : ZMod L) :
    (L : ℝ)⁻¹ * ∑ ξ : ZMod L,
      ‖∑ y ∈ range Y, e (-((ξ.val : ℝ) * ((v₀ + ((M_dil * y : ℕ) : ZMod L)).val : ℝ)) / (L : ℝ))‖
      ≤ 2 + Real.log (L : ℝ) := by
  have hLpos : 0 < L := NeZero.pos L
  set g := Nat.gcd M_dil L
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left L hM
  have hg_dvd_M : g ∣ M_dil := Nat.gcd_dvd_left M_dil L
  have hg_dvd_L : g ∣ L := Nat.gcd_dvd_right M_dil L
  set M' := M_dil / g
  set L' := L / g
  have hM_eq : M_dil = g * M' := (Nat.mul_div_cancel' hg_dvd_M).symm
  have hL_eq : L = g * L' := (Nat.mul_div_cancel' hg_dvd_L).symm
  have hL'_pos : 0 < L' := Nat.div_pos (Nat.le_of_dvd hLpos hg_dvd_L) hg_pos
  have hL'_posR : (0 : ℝ) < (L' : ℝ) := by exact_mod_cast hL'_pos
  have hcop : Nat.Coprime M' L' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hYL' : Y ≤ L' := by
    have hM'1 : 1 ≤ M' := Nat.div_pos (Nat.le_of_dvd hM hg_dvd_M) hg_pos
    have h1 : g * (M' * Y) ≤ g * L' := by rw [← mul_assoc, ← hM_eq, ← hL_eq]; exact hMYL
    have h2 : M' * Y ≤ L' := Nat.le_of_mul_le_mul_left h1 hg_pos
    nlinarith
  have hnorm_y : ∀ ξ : ZMod L,
      ‖∑ y ∈ range Y, e (-((ξ.val : ℝ) * ((v₀ + ((M_dil * y : ℕ) : ZMod L)).val : ℝ)) / (L : ℝ))‖ =
      ‖∑ y ∈ range Y, e (-((((ξ.val * M') % L' : ℕ) : ℝ) * (y : ℝ)) / (L' : ℝ))‖ :=
    prog_fourier_inner_norm L M_dil Y g M' L' hg_pos hL'_pos hM_eq hL_eq v₀
  simp_rw [hnorm_y]
  have hsum_range : ∑ ξ : ZMod L, ‖∑ y ∈ range Y, e (-((((ξ.val * M') % L' : ℕ) : ℝ) * (y : ℝ)) / (L' : ℝ))‖ =
      ∑ ξ ∈ range L, ‖∑ y ∈ range Y, e (-((((ξ * M') % L' : ℕ) : ℝ) * (y : ℝ)) / (L' : ℝ))‖ := by
    refine Finset.sum_nbij' (fun ξ : ZMod L => ξ.val) (fun k : ℕ => (k : ZMod L)) ?_ ?_ ?_ ?_ ?_
    · intro ξ _; exact mem_range.2 (ZMod.val_lt ξ)
    · intro _ _; exact Finset.mem_univ _
    · intro ξ _; exact ZMod.natCast_zmod_val ξ
    · intro k hk; exact ZMod.val_natCast_of_lt (mem_range.1 hk)
    · intro _ _; rfl
  have hfib := prog_fourier_fiber g M' L' hL'_pos hcop
    (fun r => ‖∑ y ∈ range Y, e (-((r : ℝ) * (y : ℝ)) / (L' : ℝ))‖)
  rw [hsum_range, hL_eq, hfib]
  have hcancel : ((g * L' : ℕ) : ℝ)⁻¹ * ((g : ℝ) * ∑ r ∈ range L',
      ‖∑ y ∈ range Y, e (-((r : ℝ) * (y : ℝ)) / (L' : ℝ))‖) =
      (L' : ℝ)⁻¹ * ∑ r ∈ range L', ‖∑ y ∈ range Y, e (-((r : ℝ) * (y : ℝ)) / (L' : ℝ))‖ := by
    push_cast
    have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    field_simp [hgR, hL'_posR.ne']
  rw [hcancel]
  have hlog_le : Real.log (L' : ℝ) ≤ Real.log ((g * L' : ℕ) : ℝ) := by
    apply Real.log_le_log hL'_posR
    exact_mod_cast (Nat.le_mul_of_pos_left L' hg_pos)
  linarith [prog_fourier_dirichlet_l1 L' Y hL'_pos hYL', hlog_le]

/-! ============================================================================
    Stage 1 (Q11915): Unconditional closure of `CubeSingle` for degree `d = 1`
    ============================================================================ -/

/-- Combined carry-array terminal cube power saving (for `d ≥ 2` and `d = 1` pair):
combines `carry_array_cube_bound` with `cyclic_digit_cube_power_saving` at `t = K' + 1`. -/
theorem carry_array_digit_power_saving
    (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z)
    (K' : ℕ) (hK' : 1 ≤ K') :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (m : ℕ) [NeZero (b ^ m)] (c : (Fin K' → Bool) → ZMod (b ^ m)),
        ((((b ^ m : ℕ) : ℝ) ^ K')⁻¹ * ∑ h : Fin K' → ZMod (b ^ m),
          ‖(((b ^ m : ℕ) : ℂ)⁻¹) * ∑ v : ZMod (b ^ m),
            ∏ ω : Fin K' → Bool,
              conjPow (cubeWeight ω)
                (e (γ * (sbNat b (v + dotZ ω h + c ω).val : ℝ)))‖) ^ 2
          ≤ C * ((b ^ m : ℕ) : ℝ) ^ (-δ) := by
  obtain ⟨C, hC, δ, hδ, hcyc⟩ := cyclic_digit_cube_power_saving b hb γ hγ (K' + 1) (by omega)
  exact ⟨C, hC, δ, hδ, fun m _ c =>
    (carry_array_cube_bound c (fun v => e (γ * (sbNat b v.val : ℝ)))).trans (hcyc m)⟩

lemma fejerWeight_le_inv (J : ℕ) (hJ : 1 ≤ J) (s : ℤ) :
    fejerWeight J s ≤ (J : ℝ)⁻¹ := by
  unfold fejerWeight
  have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  split_ifs with h
  · rw [div_le_iff₀ (sq_pos_of_pos hJpos)]
    have h1 : (J : ℝ)⁻¹ * (J : ℝ) ^ 2 = (J : ℝ) := by field_simp [hJpos.ne']
    rw [h1]
    have habs : (0 : ℝ) ≤ (|s| : ℝ) := by exact_mod_cast abs_nonneg s
    linarith
  · positivity

lemma locCube_nonneg (r Y J : ℕ) (A : ℤ → ℂ) : 0 ≤ locCube r A Y J := by
  unfold locCube
  refine Finset.sum_nonneg fun s _ => mul_nonneg ?_ (norm_nonneg _)
  exact Finset.prod_nonneg fun j _ => fejerWeight_nonneg J (s j)

lemma locCube_le_one (r Y J : ℕ) (hY : 1 ≤ Y) (hJ : 1 ≤ J) (A : ℤ → ℂ)
    (hA : ∀ y : ℤ, ‖A y‖ ≤ 1) :
    locCube r A Y J ≤ 1 := by
  unfold locCube
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hterm : ∀ s ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J),
      (∏ j : Fin r, fejerWeight J (s j)) * ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖ ≤
      ∏ j : Fin r, fejerWeight J (s j) := by
    intro s _
    have hW : 0 ≤ ∏ j : Fin r, fejerWeight J (s j) :=
      Finset.prod_nonneg fun j _ => fejerWeight_nonneg J (s j)
    have hnorm : ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖ ≤ 1 := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hsum : ‖∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖ ≤ (Y : ℝ) := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ y ∈ Ico (0 : ℤ) Y, ‖cubeProdZ A y s‖
            ≤ ∑ _y ∈ Ico (0 : ℤ) Y, (1 : ℝ) := by
              refine Finset.sum_le_sum fun y _ => ?_
              unfold cubeProdZ
              rw [norm_prod]
              have hind : ∀ (T : Finset (Fin r → Bool)), ∏ ω ∈ T, ‖conjPow (cubeWeight ω) (A (y + ∑ j : Fin r, if ω j then s j else 0))‖ ≤ 1 := fun T => by
                induction T using Finset.induction_on with
                | empty => simp
                | insert a T ha ih =>
                  rw [Finset.prod_insert ha]
                  have h1 : ‖conjPow (cubeWeight a) (A (y + ∑ j : Fin r, if a j then s j else 0))‖ ≤ 1 := by rw [norm_conjPow]; exact hA _
                  calc _ ≤ 1 * 1 := mul_le_mul h1 ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
                    _ = 1 := one_mul 1
              exact hind Finset.univ
          _ = (Y : ℝ) := by simp
      calc (Y : ℝ)⁻¹ * ‖∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖
          ≤ (Y : ℝ)⁻¹ * (Y : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 1 := inv_mul_cancel₀ hYpos.ne'
    calc (∏ j : Fin r, fejerWeight J (s j)) * ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖
        ≤ (∏ j : Fin r, fejerWeight J (s j)) * 1 := mul_le_mul_of_nonneg_left hnorm hW
      _ = ∏ j : Fin r, fejerWeight J (s j) := mul_one _
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [← Finset.prod_univ_sum (t := fun _ : Fin r => Ioo (-(J : ℤ)) J) (f := fun _ s => fejerWeight J s)]
  simp_rw [sum_fejerWeight_eq_one J hJ]
  simp

/-- **Local-cube to Gowers `U^{r+1}` bridge (exact no-wraparound embedding on `ZMod L`)**:
for any `A : ℤ → ℂ` supported on `[0, Y)` lifted along the AP `v₀ + M_dil * y` to `G₀ : ZMod L → ℂ`,
provided `(r + 2) * (v₀ + M_dil * Y) < L`, we have
`locCube r A Y Y ^ 2 ≤ ((L : ℝ) / (Y : ℝ)) ^ (r + 2) * gowersNormPow (r + 1) L G₀`. -/
theorem locCube_sq_le_gowersNormPow
    (r L M_dil Y v₀ : ℕ) [NeZero L]
    (hY : 1 ≤ Y) (hM : 1 ≤ M_dil)
    (hBL : (r + 2) * (v₀ + M_dil * Y) < L)
    (A : ℤ → ℂ) (hAsupp : ∀ y : ℤ, ¬ (0 ≤ y ∧ y < (Y : ℤ)) → A y = 0)
    (G₀ : ZMod L → ℂ)
    (hG₀_on : ∀ y : ℕ, y < Y → G₀ ((v₀ + M_dil * y : ℕ) : ZMod L) = A (y : ℤ))
    (hG₀_off : ∀ v : ZMod L, (∀ y : ℕ, y < Y → v ≠ ((v₀ + M_dil * y : ℕ) : ZMod L)) → G₀ v = 0) :
    locCube r A Y Y ^ 2 ≤ ((L : ℝ) / (Y : ℝ)) ^ (r + 2) * gowersNormPow (r + 1) L G₀ := by
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast NeZero.pos L
  set Sr : Finset (Fin r → ℤ) := Fintype.piFinset (fun _ : Fin r => Ioo (-(Y : ℤ)) Y)
  let W : (Fin r → ℤ) → ℝ := fun s => ∏ j : Fin r, fejerWeight Y (s j)
  let Z : (Fin r → ℤ) → ℂ := fun s => ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s
  have hW_nn : ∀ s, 0 ≤ W s := fun s => Finset.prod_nonneg fun j _ => fejerWeight_nonneg Y (s j)
  have hW_sum : ∑ s ∈ Sr, W s = 1 := by
    dsimp only [Sr, W]
    rw [← Finset.prod_univ_sum (t := fun _ : Fin r => Ioo (-(Y : ℤ)) Y) (f := fun _ s => fejerWeight Y s)]
    simp_rw [sum_fejerWeight_eq_one Y hY]
    simp
  have hW_le : ∀ s, W s ≤ (Y : ℝ)⁻¹ ^ r := by
    intro s
    dsimp only [W]
    have hind : ∀ (T : Finset (Fin r)), ∏ j ∈ T, fejerWeight Y (s j) ≤ ∏ _j ∈ T, (Y : ℝ)⁻¹ := fun T => by
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (fejerWeight_le_inv Y hY (s a)) ih (Finset.prod_nonneg fun _ _ => fejerWeight_nonneg Y _) (by positivity)
    simpa using hind Finset.univ
  -- Step 1: Cauchy-Schwarz on `locCube r A Y Y`
  have hcs : locCube r A Y Y ^ 2 ≤ (Y : ℝ)⁻¹ ^ (r + 2) * ∑ s ∈ Sr, ‖Z s‖ ^ 2 := by
    have hloc : locCube r A Y Y = ∑ s ∈ Sr, Real.sqrt (W s) * (Real.sqrt (W s) * ‖((Y : ℂ)⁻¹) * Z s‖) := by
      unfold locCube
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hW_nn s)]
    rw [hloc]
    have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq Sr
      (fun s => Real.sqrt (W s)) (fun s => Real.sqrt (W s) * ‖((Y : ℂ)⁻¹) * Z s‖)
    have hsq1 : ∑ s ∈ Sr, Real.sqrt (W s) ^ 2 = 1 := by
      rw [← hW_sum]; exact Finset.sum_congr rfl fun s _ => Real.sq_sqrt (hW_nn s)
    have hsq2 : ∑ s ∈ Sr, (Real.sqrt (W s) * ‖((Y : ℂ)⁻¹) * Z s‖) ^ 2 =
        ∑ s ∈ Sr, W s * ((Y : ℝ)⁻¹ ^ 2 * ‖Z s‖ ^ 2) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [mul_pow, Real.sq_sqrt (hW_nn s), norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
    rw [hsq1, one_mul, hsq2] at hcs1
    refine hcs1.trans ?_
    calc ∑ s ∈ Sr, W s * ((Y : ℝ)⁻¹ ^ 2 * ‖Z s‖ ^ 2)
        ≤ ∑ s ∈ Sr, (Y : ℝ)⁻¹ ^ r * ((Y : ℝ)⁻¹ ^ 2 * ‖Z s‖ ^ 2) :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hW_le s) (by positivity)
      _ = (Y : ℝ)⁻¹ ^ (r + 2) * ∑ s ∈ Sr, ‖Z s‖ ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc, ← pow_add]
  -- Step 2: Exact bijection equating `∑ s ∈ Sr, ‖Z s‖^2` with `L^(r+2) * gowersNormPow (r+1) L G₀`
  have hid : ∑ s ∈ Sr, ‖Z s‖ ^ 2 = (L : ℝ) ^ (r + 2) * gowersNormPow (r + 1) L G₀ := by
    unfold gowersNormPow
    have hLpow_ne : (L : ℝ) ^ (r + 2) ≠ 0 := pow_ne_zero _ hLpos.ne'
    have hre_pull : (L : ℝ) ^ (r + 2) *
        ((((L : ℂ) ^ (r + 1 + 1))⁻¹ * ∑ x : ZMod L, ∑ h : Fin (r + 1) → ZMod L,
          ∏ ω : Fin (r + 1) → Bool, conjPow (cubeWeight ω) (G₀ (x + dotZ ω h))).re) =
        (∑ x : ZMod L, ∑ h : Fin (r + 1) → ZMod L,
          ∏ ω : Fin (r + 1) → Bool, conjPow (cubeWeight ω) (G₀ (x + dotZ ω h))).re := by
      have hcast : (((L : ℂ) ^ (r + 1 + 1))⁻¹) = ((((L : ℝ) ^ (r + 2))⁻¹ : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.re_ofReal_mul, ← mul_assoc, mul_inv_cancel₀ hLpow_ne, one_mul]
    rw [hre_pull]
    let T : Finset ((Fin r → ℤ) × ℕ × ℕ) := Sr ×ˢ (range Y ×ˢ range Y)
    let Φ : (Fin r → ℤ) × ℕ × ℕ → ZMod L × (Fin (r + 1) → ZMod L) := fun p =>
      (((v₀ + M_dil * p.2.1 : ℕ) : ZMod L),
        Fin.cons (((M_dil : ℤ) * ((p.2.2 : ℤ) - (p.2.1 : ℤ)) : ℤ) : ZMod L)
          (fun j => (((M_dil : ℤ) * p.1 j : ℤ) : ZMod L)))
    have hdvd_zero : ∀ d : ℤ, (L : ℤ) ∣ (M_dil : ℤ) * d → |d| < ((r + 2 : ℕ) : ℤ) * (Y : ℤ) → d = 0 := by
      intro d ⟨q, hq⟩ hlt
      by_contra hd0
      have hMd_ne : (M_dil : ℤ) * d ≠ 0 := mul_ne_zero (by omega) hd0
      have hq_ne : q ≠ 0 := fun hq0 => hMd_ne (by rw [hq, hq0, mul_zero])
      have hq1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hq_ne
      have hLle : (L : ℤ) ≤ |(M_dil : ℤ) * d| := by
        rw [hq, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ L)]
        nlinarith
      have hMd_lt : |(M_dil : ℤ) * d| < (L : ℤ) := by
        rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ M_dil)]
        have hBLZ : ((r + 2 : ℕ) : ℤ) * ((v₀ : ℤ) + (M_dil : ℤ) * (Y : ℤ)) < (L : ℤ) := by
          exact_mod_cast hBL
        nlinarith
      omega
    have hCsum :
        (∑ x : ZMod L, ∑ h : Fin (r + 1) → ZMod L,
          ∏ ω : Fin (r + 1) → Bool, conjPow (cubeWeight ω) (G₀ (x + dotZ ω h))) =
        ∑ p ∈ T, cubeProdZ A (p.2.1 : ℤ) p.1 * starRingEnd ℂ (cubeProdZ A (p.2.2 : ℤ) p.1) := by
      rw [← Fintype.sum_prod_type']
      symm
      refine Finset.sum_of_injOn Φ ?_ (fun p _ => Finset.mem_univ _) ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ hΦ
        simp only [Finset.mem_coe, T, Sr, mem_product, Fintype.mem_piFinset, mem_Ioo, mem_range] at hp₁ hp₂
        have h1 := congr_arg Prod.fst hΦ
        have h2 := congr_arg Prod.snd hΦ
        have hy1_eq : p₁.2.1 = p₂.2.1 := by
          have hlt1 : v₀ + M_dil * p₁.2.1 < L := by
            have h' : v₀ + M_dil * p₁.2.1 < v₀ + M_dil * Y := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hp₁.2.1 hM) v₀
            have h'' : v₀ + M_dil * Y ≤ (r + 2) * (v₀ + M_dil * Y) := Nat.le_mul_of_pos_left _ (by omega)
            exact lt_trans (lt_of_lt_of_le h' h'') hBL
          have hlt2 : v₀ + M_dil * p₂.2.1 < L := by
            have h' : v₀ + M_dil * p₂.2.1 < v₀ + M_dil * Y := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hp₂.2.1 hM) v₀
            have h'' : v₀ + M_dil * Y ≤ (r + 2) * (v₀ + M_dil * Y) := Nat.le_mul_of_pos_left _ (by omega)
            exact lt_trans (lt_of_lt_of_le h' h'') hBL
          have hv := congr_arg ZMod.val h1
          rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
          have hmul : M_dil * p₁.2.1 = M_dil * p₂.2.1 := by omega
          exact Nat.eq_of_mul_eq_mul_left hM hmul
        have hy2_eq : p₁.2.2 = p₂.2.2 := by
          have h20 := congr_fun h2 0
          simp only [Φ, Fin.cons_zero] at h20
          have hdvd : (L : ℤ) ∣ (M_dil : ℤ) * ((p₁.2.2 : ℤ) - (p₂.2.2 : ℤ)) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            have hsub : ((M_dil : ℤ) * ((p₁.2.2 : ℤ) - (p₂.2.2 : ℤ)) : ℤ) =
                (M_dil : ℤ) * ((p₁.2.2 : ℤ) - (p₁.2.1 : ℤ)) - (M_dil : ℤ) * ((p₂.2.2 : ℤ) - (p₂.2.1 : ℤ)) := by
              rw [hy1_eq]; ring
            rw [hsub, Int.cast_sub, h20, sub_self]
          have hd0 := hdvd_zero ((p₁.2.2 : ℤ) - (p₂.2.2 : ℤ)) hdvd (by
            have hr2 : (2 : ℤ) ≤ ((r + 2 : ℕ) : ℤ) := by omega
            have h1' : (p₁.2.2 : ℤ) < (Y : ℤ) := by exact_mod_cast hp₁.2.2
            have h2' : (p₂.2.2 : ℤ) < (Y : ℤ) := by exact_mod_cast hp₂.2.2
            rw [abs_lt]; constructor <;> nlinarith)
          omega
        have hs_eq : p₁.1 = p₂.1 := by
          funext j
          have h2j := congr_fun h2 j.succ
          simp only [Φ, Fin.cons_succ] at h2j
          have hdvd : (L : ℤ) ∣ (M_dil : ℤ) * (p₁.1 j - p₂.1 j) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            have hsub : ((M_dil : ℤ) * (p₁.1 j - p₂.1 j) : ℤ) =
                (M_dil : ℤ) * p₁.1 j - (M_dil : ℤ) * p₂.1 j := by ring
            rw [hsub, Int.cast_sub, h2j, sub_self]
          have hd0 := hdvd_zero (p₁.1 j - p₂.1 j) hdvd (by
            have hr2 : (2 : ℤ) ≤ ((r + 2 : ℕ) : ℤ) := by omega
            have h1j := hp₁.1 j; have h2j' := hp₂.1 j
            rw [abs_lt]; constructor <;> nlinarith)
          omega
        exact Prod.ext hs_eq (Prod.ext hy1_eq hy2_eq)
      · intro q _ hnot
        by_contra hne0
        have hall : ∀ ω : Fin (r + 1) → Bool, G₀ (q.1 + dotZ ω q.2) ≠ 0 := by
          intro ω h0
          apply hne0
          exact Finset.prod_eq_zero (Finset.mem_univ ω) (by simp [h0, conjPow])
        have hex : ∀ ω : Fin (r + 1) → Bool, ∃ y : ℕ, y < Y ∧ q.1 + dotZ ω q.2 = ((v₀ + M_dil * y : ℕ) : ZMod L) := by
          intro ω
          by_contra hno
          push Not at hno
          exact hall ω (hG₀_off _ hno)
        obtain ⟨y₁, hy₁, hq1⟩ := hex (fun _ => false)
        simp only [dotZ, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, add_zero] at hq1
        obtain ⟨y₂, hy₂, hq2⟩ := hex (fun i => decide (i = 0))
        have hdot0 : dotZ (fun i : Fin (r + 1) => decide (i = 0)) q.2 = q.2 0 := by unfold dotZ; simp
        rw [hdot0, hq1] at hq2
        have hq20 : q.2 0 = (((M_dil : ℤ) * ((y₂ : ℤ) - (y₁ : ℤ)) : ℤ) : ZMod L) := by
          have : q.2 0 = ((v₀ + M_dil * y₂ : ℕ) : ZMod L) - ((v₀ + M_dil * y₁ : ℕ) : ZMod L) :=
            eq_sub_of_add_eq' hq2
          rw [this]; push_cast; ring
        have hzj : ∀ j : Fin r, ∃ z : ℕ, z < Y ∧ q.1 + q.2 j.succ = ((v₀ + M_dil * z : ℕ) : ZMod L) := by
          intro j
          obtain ⟨z, hz, hqz⟩ := hex (fun i => decide (i = j.succ))
          have hdotj : dotZ (fun i : Fin (r + 1) => decide (i = j.succ)) q.2 = q.2 j.succ := by
            unfold dotZ; simp
          rw [hdotj] at hqz
          exact ⟨z, hz, hqz⟩
        choose z hz hqz using hzj
        let s : Fin r → ℤ := fun j => (z j : ℤ) - (y₁ : ℤ)
        have hs_mem : s ∈ Sr := by
          simp only [Sr, Fintype.mem_piFinset, mem_Ioo]
          intro j; have := hz j; dsimp only [s]; omega
        have hp_mem : (s, y₁, y₂) ∈ T := by
          simp only [T, mem_product, mem_range]
          exact ⟨hs_mem, hy₁, hy₂⟩
        have hΦ_eq : Φ (s, y₁, y₂) = q := by
          refine Prod.ext hq1.symm ?_
          funext i
          refine Fin.cases ?_ ?_ i
          · simp [Φ, hq20]
          · intro j
            simp only [Φ, Fin.cons_succ]
            have hqj := hqz j
            rw [hq1] at hqj
            have : q.2 j.succ = ((v₀ + M_dil * z j : ℕ) : ZMod L) - ((v₀ + M_dil * y₁ : ℕ) : ZMod L) :=
              eq_sub_of_add_eq' hqj
            rw [this]; dsimp only [s]; push_cast; ring
        exact hnot ⟨(s, y₁, y₂), hp_mem, hΦ_eq⟩
      · intro p hp
        symm
        rcases p with ⟨s, y₁, y₂⟩
        simp only [T, Sr, mem_product, Fintype.mem_piFinset, mem_Ioo, mem_range] at hp
        have hG0_at : ∀ (ω : Fin (r + 1) → Bool),
            G₀ ((Φ (s, y₁, y₂)).1 + dotZ ω (Φ (s, y₁, y₂)).2) =
            A ((if ω 0 = true then (y₂ : ℤ) else (y₁ : ℤ)) + ∑ j : Fin r, if ω j.succ = true then s j else 0) := by
          intro ω
          set u : ℤ := (if ω 0 = true then (y₂ : ℤ) else (y₁ : ℤ)) +
            ∑ j : Fin r, if ω j.succ = true then s j else 0
          have harg : (Φ (s, y₁, y₂)).1 + dotZ ω (Φ (s, y₁, y₂)).2 =
              (((v₀ : ℤ) + (M_dil : ℤ) * u : ℤ) : ZMod L) := by
            unfold dotZ
            rw [Fin.sum_univ_succ]
            simp only [Φ, Fin.cons_zero, Fin.cons_succ, u]
            cases ω 0 <;>
              simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_sum,
                Int.cast_natCast, Int.cast_sub, apply_ite, Int.cast_zero] <;>
              (rw [Nat.cast_add, Nat.cast_mul, mul_add, Finset.mul_sum]; have hsm : (∑ x : Fin r, (M_dil : ZMod L) * (if ω x.succ = true then (s x : ZMod L) else 0)) = ∑ x : Fin r, if ω x.succ = true then (M_dil : ZMod L) * (s x : ZMod L) else 0 := Finset.sum_congr rfl (fun j _ => by split_ifs <;> ring); rw [hsm]; ring)
          rw [harg]
          by_cases hu : 0 ≤ u ∧ u < (Y : ℤ)
          · have hu_nat : u = (u.toNat : ℤ) := (Int.toNat_of_nonneg hu.1).symm
            have hu_lt : u.toNat < Y := by omega
            have hcast : (((v₀ : ℤ) + (M_dil : ℤ) * u : ℤ) : ZMod L) = ((v₀ + M_dil * u.toNat : ℕ) : ZMod L) := by
              rw [hu_nat]; push_cast; rfl
            rw [hcast, hG₀_on u.toNat hu_lt, ← hu_nat]
          · rw [hAsupp u hu]
            refine hG₀_off _ fun y hy heq => ?_
            have hdvd : (L : ℤ) ∣ (M_dil : ℤ) * (u - (y : ℤ)) := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
              have hsub : ((M_dil : ℤ) * (u - (y : ℤ)) : ℤ) =
                  ((v₀ : ℤ) + (M_dil : ℤ) * u) - ((v₀ : ℤ) + (M_dil : ℤ) * (y : ℤ)) := by ring
              rw [hsub, Int.cast_sub, heq]
              push_cast; ring
            have hsum_bd : |∑ j : Fin r, if ω j.succ = true then s j else 0| ≤ (r : ℤ) * (Y : ℤ) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              calc ∑ j : Fin r, |if ω j.succ = true then s j else 0|
                  ≤ ∑ _j : Fin r, (Y : ℤ) := by
                    refine Finset.sum_le_sum fun j _ => ?_
                    split_ifs
                    · have := hp.1 j; rw [abs_le]; constructor <;> omega
                    · simp
                _ = (r : ℤ) * (Y : ℤ) := by simp
            have hbase_bd : |(if ω 0 = true then (y₂ : ℤ) else (y₁ : ℤ)) - (y : ℤ)| < (Y : ℤ) := by
              cases ω 0 <;> simp only [Bool.false_eq_true, ↓reduceIte, abs_lt] <;>
                constructor <;> omega
            have hu_y_lt : |u - (y : ℤ)| < ((r + 2 : ℕ) : ℤ) * (Y : ℤ) := by
              have hrew : u - (y : ℤ) = ((if ω 0 = true then (y₂ : ℤ) else (y₁ : ℤ)) - (y : ℤ)) +
                  (∑ j : Fin r, if ω j.succ = true then s j else 0) := by dsimp only [u]; ring
              rw [hrew]
              have htri := abs_add_le ((if ω 0 = true then (y₂ : ℤ) else (y₁ : ℤ)) - (y : ℤ))
                (∑ j : Fin r, if ω j.succ = true then s j else 0)
              push_cast
              linarith
            have hd0 := hdvd_zero (u - (y : ℤ)) hdvd hu_y_lt
            exact hu ⟨by omega, by omega⟩
        simp_rw [hG0_at]
        rw [← Equiv.prod_comp (Fin.consEquiv (fun _ : Fin (r + 1) => Bool))]
        rw [Fintype.prod_prod_type, Fintype.prod_bool]
        have hcw_f : ∀ ω' : Fin r → Bool, cubeWeight (@Fin.cons r (fun _ => Bool) false ω') = cubeWeight ω' := by
          intro ω'; unfold cubeWeight
          refine Finset.card_bij (fun i hi => i.pred (by intro h0; subst h0; simp at hi)) ?_ ?_ ?_
          · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi ⊢
            have hne : i ≠ 0 := by intro h0; subst h0; simp at hi
            have hi' : (@Fin.cons r (fun _ => Bool) false ω') (i.pred hne).succ = true := by
              rwa [Fin.succ_pred]
            rw [Fin.cons_succ] at hi'; exact hi'
          · intro i₁ _ i₂ _ heq; exact Fin.pred_inj.1 heq
          · intro j hj; refine ⟨j.succ, ?_, Fin.pred_succ j⟩
            simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact hj
        have hcw_t : ∀ ω' : Fin r → Bool, cubeWeight (@Fin.cons r (fun _ => Bool) true ω') = cubeWeight ω' + 1 := by
          intro ω'
          have hupd : @Fin.cons r (fun _ => Bool) true ω' =
              Function.update (@Fin.cons r (fun _ => Bool) false ω') 0 true := by
            funext i; refine Fin.cases ?_ ?_ i <;> simp
          rw [hupd, cubeWeight_update_true _ 0 (by simp), hcw_f]
        dsimp only [Fin.consEquiv, Equiv.coe_fn_mk]
        rw [mul_comm]
        refine congr_arg₂ (· * ·) ?_ ?_
        · unfold cubeProdZ
          refine Finset.prod_congr rfl fun ω' _ => ?_
          rw [hcw_f]; simp
        · unfold cubeProdZ
          rw [map_prod]
          refine Finset.prod_congr rfl fun ω' _ => ?_
          rw [hcw_t, conjPow_succ]; simp
    rw [hCsum]
    have hT_eval : ∑ p ∈ T, cubeProdZ A (p.2.1 : ℤ) p.1 * starRingEnd ℂ (cubeProdZ A (p.2.2 : ℤ) p.1) =
        ∑ s ∈ Sr, ((‖Z s‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [T]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_product]
      have hZeq : Z s = ∑ y ∈ range Y, cubeProdZ A (y : ℤ) s := by
        dsimp only [Z]
        refine Finset.sum_nbij' (fun y => y.toNat) (fun n => (n : ℤ)) ?_ ?_ ?_ ?_ ?_
        · intro y hy; simp only [mem_Ico, mem_range] at hy ⊢; omega
        · intro n hn; simp only [mem_range, mem_Ico] at hn ⊢; omega
        · intro y hy; simp only [mem_Ico] at hy; omega
        · intro n _; simp
        · intro y hy; simp only [mem_Ico] at hy; congr 1; omega
      rw [hZeq, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.mul_sum]
    rw [hT_eval, ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [hid] at hcs
  calc locCube r A Y Y ^ 2
      ≤ (Y : ℝ)⁻¹ ^ (r + 2) * ((L : ℝ) ^ (r + 2) * gowersNormPow (r + 1) L G₀) := hcs
    _ = ((L : ℝ) / (Y : ℝ)) ^ (r + 2) * gowersNormPow (r + 1) L G₀ := by
        rw [div_eq_mul_inv, mul_pow, ← mul_assoc, mul_comm ((Y : ℝ)⁻¹ ^ (r + 2))]

/-- Gowers `U^s` bound for `apInd L M_dil Y v₀ * f` via `apInd_fourier_inversion`,
`gowersNormPow_sum_le`, `gowersNormPow_mul_char`, and `prog_fourier_l1_le`. -/
theorem gowersNormPow_apInd_mul_le
    (s L M_dil Y : ℕ) [NeZero L]
    (hs : 2 ≤ s) (hM : 1 ≤ M_dil) (hY : 1 ≤ Y) (hMYL : M_dil * Y ≤ L)
    (v₀ : ZMod L) (f : ZMod L → ℂ) :
    gowersNormPow s L (fun v => apInd L M_dil Y v₀ v * f v) ≤
      (2 + Real.log (L : ℝ)) ^ (2 ^ s) * gowersNormPow s L f := by
  let c : ZMod L → ℂ := fun ξ =>
    (L : ℂ)⁻¹ * ∑ y ∈ range Y,
      e (-((ξ.val : ℝ) * ((v₀ + ((M_dil * y : ℕ) : ZMod L)).val : ℝ)) / (L : ℝ))
  let G : ZMod L → ZMod L → ℂ := fun ξ v =>
    e (((ξ * v).val : ℝ) / (L : ℝ)) * f v
  have hfun_eq : (fun v => apInd L M_dil Y v₀ v * f v) = fun v => ∑ ξ ∈ Finset.univ, c ξ * G ξ v := by
    funext v
    rw [apInd_fourier_inversion L M_dil Y v₀ v, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    dsimp only [c, G]; ring
  rw [hfun_eq]
  have hG_le : ∀ ξ ∈ (Finset.univ : Finset (ZMod L)),
      gowersNormPow s L (G ξ) ≤ gowersNormPow s L f := fun ξ _ =>
    le_of_eq (gowersNormPow_mul_char hs ξ f)
  have hsum_le := gowersNormPow_sum_le (by omega : 1 ≤ s) (Finset.univ : Finset (ZMod L)) c G
    (gowersNormPow s L f) (gowersNormPow_nonneg (by omega) f) hG_le
  have hc_norm : ∑ ξ : ZMod L, ‖c ξ‖ ≤ 2 + Real.log (L : ℝ) := by
    have heq : ∑ ξ : ZMod L, ‖c ξ‖ =
        (L : ℝ)⁻¹ * ∑ ξ : ZMod L,
          ‖∑ y ∈ range Y, e (-((ξ.val : ℝ) * ((v₀ + ((M_dil * y : ℕ) : ZMod L)).val : ℝ)) / (L : ℝ))‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      dsimp only [c]
      rw [norm_mul, norm_inv, Complex.norm_natCast]
    rw [heq]
    exact prog_fourier_l1_le L M_dil Y hM hY hMYL v₀
  refine hsum_le.trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hc_norm (2 ^ s))
    (gowersNormPow_nonneg (by omega) f)

private lemma two_add_log_le_rpow {t ε : ℝ} (ht : 1 ≤ t) (hε : 0 < ε) :
    2 + Real.log t ≤ (2 + ε⁻¹) * t ^ ε := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have htε_ge1 : 1 ≤ t ^ ε := Real.one_le_rpow ht hε.le
  have htε_pos : 0 < t ^ ε := lt_of_lt_of_le zero_lt_one htε_ge1
  have hlog : Real.log t ≤ ε⁻¹ * t ^ ε := by
    have h1 := Real.log_le_sub_one_of_pos htε_pos
    rw [Real.log_rpow ht_pos] at h1
    have h2 : ε * Real.log t ≤ t ^ ε := by linarith
    calc Real.log t = ε⁻¹ * (ε * Real.log t) := by field_simp [hε.ne']
      _ ≤ ε⁻¹ * t ^ ε := mul_le_mul_of_nonneg_left h2 (by positivity)
  nlinarith

/-- **Main Stage 1 Theorem (`Q11915.cubeSingle_linear`)**:
Unconditional closure of the exact frozen `H4P.HL.UR.DC.CubeSingle` for EVERY degree-1 polynomial
`P : ℤ[X]` with `0 < P.leadingCoeff`, with `u₀ > 0` and `c₁ > 0` chosen **BEFORE** `P`
(depending only on `b, γ, r, D`). -/
theorem cubeSingle_linear
    (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z)
    (r : ℕ) (hr : 2 ≤ r) (D : ℕ) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ P : ℤ[X], P.natDegree = 1 → 0 < P.leadingCoeff →
        CubeSingle b P γ r u₀ c₁ D := by
  -- Parameters depending ONLY on `b, γ, r, D` (BEFORE `P`!)
  set s : ℕ := max (r + 1) (D + 1)
  have hrs : r + 1 ≤ s := le_max_left _ _
  have hDs : D < s := Nat.lt_of_succ_le (le_max_right _ _)
  have hs2 : 2 ≤ s := by omega
  obtain ⟨Ccyc, hCcyc_pos, δ, hδ_pos, hcyc⟩ := cyclic_digit_cube_power_saving b hb γ hγ s hs2
  set E : ℕ := (r + 2) * 2 ^ (s - (r + 1))
  have hE_pos : 0 < E := Nat.mul_pos (by omega) (pow_pos (by omega) _)
  set u₀ : ℝ := δ / (4 * (E : ℝ))
  have hu₀_pos : 0 < u₀ := div_pos hδ_pos (by positivity)
  set c₁ : ℝ := min (1 / 2 : ℝ) (δ / (4 * ((E : ℝ) + ((2 ^ s : ℕ) : ℝ))))
  have hc₁_pos : 0 < c₁ := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
  have hc₁_le1 : c₁ ≤ 1 / 2 := min_le_left _ _
  have hc₁_le2 : c₁ ≤ δ / (4 * ((E : ℝ) + ((2 ^ s : ℕ) : ℝ))) := min_le_right _ _
  refine ⟨u₀, hu₀_pos, c₁, hc₁_pos, fun P hPdeg hPlc => ?_⟩
  -- Extract coefficients of linear `P(n) = a₁ * n + a₀`
  set a₁Z : ℤ := P.coeff 1
  set a₀Z : ℤ := P.coeff 0
  have ha₁Z_pos : 0 < a₁Z := by
    have : P.leadingCoeff = P.coeff 1 := by rw [Polynomial.leadingCoeff, hPdeg]
    dsimp only [a₁Z]; rwa [← this]
  set a₁ : ℕ := a₁Z.toNat
  have ha₁_pos : 1 ≤ a₁ := by omega
  have ha₁_cast : (a₁ : ℤ) = a₁Z := Int.toNat_of_nonneg (le_of_lt ha₁Z_pos)
  have hP_eval : ∀ z : ℤ, P.eval z = a₁Z * z + a₀Z := by
    intro z
    rw [Polynomial.eval_eq_sum_range, hPdeg, Finset.sum_range_succ, Finset.sum_range_one]
    simp [a₁Z, a₀Z, mul_comm, add_comm]
  -- Choose `X₁` and `C₁` (allowed to depend on `P`!)
  set a₀Abs : ℕ := a₀Z.natAbs
  set X₁ : ℕ := max 2 (a₀Abs + 1)
  set CP : ℝ := (b : ℝ) * ((s + 1 : ℕ) : ℝ) * (3 * (a₁ : ℝ))
  have hCP_pos : 0 < CP := by positivity
  set ε : ℝ := δ / (4 * ((2 ^ s : ℕ) : ℝ))
  have hε_pos : 0 < ε := div_pos hδ_pos (by positivity)
  set Clog : ℝ := (2 + ε⁻¹) ^ (2 ^ s)
  set Ktot : ℝ := CP ^ E * Clog * Ccyc
  have hKtot_pos : 0 < Ktot := by positivity
  set C₁ : ℝ := max 1 Ktot
  have hC₁_ge1 : 1 ≤ C₁ := le_max_left _ _
  refine ⟨C₁, X₁, fun X hX k hk1 hku a a' hXa haa' ha'2X R hRdeg => ?_⟩
  set Y : ℕ := a' - a
  have hY1 : 1 ≤ Y := by omega
  have hYX : Y ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hXge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
  refine ⟨Y, hY1, le_refl Y, ?_⟩
  by_cases hYshort : (Y : ℝ) ≤ (X : ℝ) ^ (1 - c₁)
  · -- Case 1: short interval — trivial from `locCube_le_one`
    have hloc1 : locCube r (win (psi1 b P γ k R) a Y) Y Y ≤ 1 := by
      refine locCube_le_one r Y Y hY1 hY1 _ fun y => ?_
      unfold win psi1
      split_ifs
      · rw [norm_e]
      · simp
    calc (Y : ℝ) ^ (2 ^ r) * locCube r (win (psi1 b P γ k R) a Y) Y Y
        ≤ (Y : ℝ) ^ (2 ^ r) * 1 := mul_le_mul_of_nonneg_left hloc1 (by positivity)
      _ = (Y : ℝ) ^ (2 ^ r) := mul_one _
      _ ≤ ((X : ℝ) ^ (1 - c₁)) ^ (2 ^ r) := pow_le_pow_left₀ (by positivity) hYshort (2 ^ r)
      _ = 1 * ((X : ℝ) ^ (1 - c₁)) ^ (2 ^ r) := (one_mul _).symm
      _ ≤ C₁ * ((X : ℝ) ^ (1 - c₁)) ^ (2 ^ r) :=
          mul_le_mul_of_nonneg_right hC₁_ge1 (by positivity)
  · -- Case 2: long interval `(X : ℝ) ^ (1 - c₁) < (Y : ℝ)`
    push Not at hYshort
    have hv0_nonneg : 0 ≤ a₁Z * ((k * a : ℕ) : ℤ) + a₀Z := by
      have hka : X ≤ k * a := by nlinarith
      have h1 : (a₀Abs : ℤ) + 1 ≤ (X : ℤ) := by exact_mod_cast (le_trans (le_max_right 2 (a₀Abs + 1)) hX)
      have h2 : -(a₀Abs : ℤ) ≤ a₀Z := by
        have := Int.le_natAbs (a := -a₀Z)
        simp only [Int.natAbs_neg] at this
        dsimp only [a₀Abs]; omega
      have h3 : (X : ℤ) ≤ a₁Z * ((k * a : ℕ) : ℤ) := by
        have hkaZ : (X : ℤ) ≤ ((k * a : ℕ) : ℤ) := by exact_mod_cast hka
        nlinarith
      omega
    set v₀ : ℕ := (a₁Z * ((k * a : ℕ) : ℤ) + a₀Z).toNat
    set M_dil : ℕ := a₁ * k
    have hM_pos : 1 ≤ M_dil := Nat.mul_pos ha₁_pos hk1
    have hP_ap : ∀ y : ℕ, P.eval ((k * (a + y) : ℕ) : ℤ) = ((v₀ + M_dil * y : ℕ) : ℤ) := by
      intro y
      rw [hP_eval]
      have hv0_cast : (v₀ : ℤ) = a₁Z * ((k * a : ℕ) : ℤ) + a₀Z := Int.toNat_of_nonneg hv0_nonneg
      have hMd_cast : ((M_dil * y : ℕ) : ℤ) = a₁Z * (k : ℤ) * (y : ℤ) := by
        dsimp only [M_dil]; push_cast; rw [ha₁_cast]
      rw [Nat.cast_add, hv0_cast, hMd_cast]; push_cast; ring
    set B : ℕ := v₀ + M_dil * Y
    -- Bound `B ≤ 3 * a₁ * X^(1 + u₀)`
    have hB_le : (B : ℝ) ≤ (3 * (a₁ : ℝ)) * (X : ℝ) ^ (1 + u₀) := by
      have hBZ : (B : ℤ) = a₁Z * ((k * a' : ℕ) : ℤ) + a₀Z := by
        have hv0_cast : (v₀ : ℤ) = a₁Z * ((k * a : ℕ) : ℤ) + a₀Z := Int.toNat_of_nonneg hv0_nonneg
        have ha' : a + Y = a' := Nat.add_sub_of_le (le_of_lt haa')
        have ha'Z : (a : ℤ) + (Y : ℤ) = (a' : ℤ) := by exact_mod_cast ha'
        have hB1 : (B : ℤ) = (v₀ : ℤ) + (a₁ : ℤ) * (k : ℤ) * (Y : ℤ) := by
          dsimp only [B, M_dil]; push_cast; ring
        rw [hB1, hv0_cast, ha₁_cast]
        push_cast; rw [← ha'Z]; ring
      have hBR : (B : ℝ) = (a₁ : ℝ) * (k : ℝ) * (a' : ℝ) + (a₀Z : ℝ) := by
        have h1 : ((B : ℤ) : ℝ) = ((a₁Z * ((k * a' : ℕ) : ℤ) + a₀Z : ℤ) : ℝ) := by exact_mod_cast hBZ
        have ha1R : (a₁Z : ℝ) = (a₁ : ℝ) := by exact_mod_cast ha₁_cast.symm
        push_cast at h1
        rw [ha1R] at h1
        linarith
      have ha'R : (a' : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast ha'2X
      have ha0R : (a₀Z : ℝ) ≤ (X : ℝ) := by
        have h1 : a₀Z ≤ (a₀Abs : ℤ) := Int.le_natAbs
        have h2 : (a₀Abs : ℤ) + 1 ≤ (X : ℤ) := by exact_mod_cast (le_trans (le_max_right 2 (a₀Abs + 1)) hX)
        exact_mod_cast (by omega : a₀Z ≤ (X : ℤ))
      have hXu : (X : ℝ) ≤ (X : ℝ) ^ (1 + u₀) := by
        conv_lhs => rw [← Real.rpow_one (X : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hXge1 (by linarith)
      have hkX : (k : ℝ) * (X : ℝ) ≤ (X : ℝ) ^ (1 + u₀) := by
        rw [Real.rpow_add hXpos, Real.rpow_one, mul_comm (X : ℝ)]
        exact mul_le_mul_of_nonneg_right hku (by positivity)
      have ha1_ge1 : (1 : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast ha₁_pos
      have h2a1 : (a₁ : ℝ) * (k : ℝ) * (a' : ℝ) ≤ 2 * (a₁ : ℝ) * (X : ℝ) ^ (1 + u₀) := by
        calc (a₁ : ℝ) * (k : ℝ) * (a' : ℝ)
            ≤ (a₁ : ℝ) * (k : ℝ) * (2 * (X : ℝ)) := mul_le_mul_of_nonneg_left ha'R (by positivity)
          _ = 2 * (a₁ : ℝ) * ((k : ℝ) * (X : ℝ)) := by ring
          _ ≤ 2 * (a₁ : ℝ) * (X : ℝ) ^ (1 + u₀) := mul_le_mul_of_nonneg_left hkX (by positivity)
      nlinarith
    -- Pick `m` so `max ((s + 1) * B) X < b ^ m`
    set N0 : ℕ := max ((s + 1) * B) X
    set m : ℕ := Nat.log b N0 + 1
    set L : ℕ := b ^ m
    have hL_pos : 0 < L := pow_pos (by omega) m
    have : NeZero L := ⟨hL_pos.ne'⟩
    have hN0_lt_L : N0 < L := Nat.lt_pow_succ_log_self (by omega) N0
    have hsBL : (s + 1) * B < L := lt_of_le_of_lt (le_max_left _ _) hN0_lt_L
    have hrBL : (r + 2) * B < L := by
      have : r + 2 ≤ s + 1 := by omega
      exact lt_of_le_of_lt (Nat.mul_le_mul_right B this) hsBL
    have hX_lt_L : X < L := lt_of_le_of_lt (le_max_right _ _) hN0_lt_L
    have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
    have hL_le : (L : ℝ) ≤ CP * (X : ℝ) ^ (1 + u₀) := by
      have hlog_le : b ^ Nat.log b N0 ≤ N0 := Nat.pow_log_le_self b (by omega : N0 ≠ 0)
      have hLm : L ≤ b * N0 := by
        dsimp only [L, m]; rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left b hlog_le
      have hN0_le : (N0 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) * (3 * (a₁ : ℝ)) * (X : ℝ) ^ (1 + u₀) := by
        have hXu : (X : ℝ) ≤ (X : ℝ) ^ (1 + u₀) := by
          conv_lhs => rw [← Real.rpow_one (X : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hXge1 (by linarith)
        have h1 : (((s + 1) * B : ℕ) : ℝ) ≤ ((s + 1 : ℕ) : ℝ) * (3 * (a₁ : ℝ)) * (X : ℝ) ^ (1 + u₀) := by
          push_cast; rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hB_le (by positivity)
        have h2 : (X : ℝ) ≤ ((s + 1 : ℕ) : ℝ) * (3 * (a₁ : ℝ)) * (X : ℝ) ^ (1 + u₀) := by
          have hs1 : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ s + 1)
          have ha1 : (1 : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast ha₁_pos
          nlinarith
        dsimp only [N0]; rw [Nat.cast_max]; exact max_le h1 h2
      have hLmR : (L : ℝ) ≤ (b : ℝ) * (N0 : ℝ) := by exact_mod_cast hLm
      calc (L : ℝ) ≤ (b : ℝ) * (N0 : ℝ) := hLmR
        _ ≤ (b : ℝ) * (((s + 1 : ℕ) : ℝ) * (3 * (a₁ : ℝ)) * (X : ℝ) ^ (1 + u₀)) :=
            mul_le_mul_of_nonneg_left hN0_le (by positivity)
        _ = CP * (X : ℝ) ^ (1 + u₀) := by dsimp only [CP]; ring
    -- Define `f`, `G₁`, `Q`, `G₀` on `ZMod L`
    let f : ZMod L → ℂ := fun v => e (γ * (sbNat b v.val : ℝ))
    let G₁ : ZMod L → ℂ := fun v => apInd L M_dil Y (v₀ : ZMod L) v * f v
    let lin : ℝ[X] := Polynomial.C ((a : ℝ) - (v₀ : ℝ) / (M_dil : ℝ)) + Polynomial.C ((M_dil : ℝ)⁻¹) * Polynomial.X
    let Q : ℝ[X] := R.comp lin
    let G₀ : ZMod L → ℂ := fun v => e (Q.eval (v.val : ℝ)) * G₁ v
    have hQ_deg : Q = 0 ∨ Q.natDegree < s := by
      right
      have hlin_deg : lin.natDegree ≤ 1 := by
        dsimp only [lin]
        refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
        refine (Polynomial.natDegree_mul_le).trans ?_
        simp
      calc Q.natDegree ≤ R.natDegree * lin.natDegree := Polynomial.natDegree_comp_le
        _ ≤ D * 1 := Nat.mul_le_mul hRdeg hlin_deg
        _ = D := mul_one D
        _ < s := hDs
    have hG₁_supp : ∀ v : ZMod L, B ≤ v.val → G₁ v = 0 := by
      intro v hv
      have hap0 : apInd L M_dil Y (v₀ : ZMod L) v = 0 := by
        unfold apInd
        refine Finset.sum_eq_zero fun y hy => ?_
        rw [mem_range] at hy
        have hlt : v₀ + M_dil * y < B := by dsimp only [B]; nlinarith
        have hltL : v₀ + M_dil * y < L := lt_trans hlt (lt_of_le_of_lt (Nat.le_mul_of_pos_left B (by omega)) hsBL)
        have hne : v ≠ (v₀ : ZMod L) + ((M_dil * y : ℕ) : ZMod L) := by
          intro heq
          have hv_eq := congr_arg ZMod.val heq
          rw [← Nat.cast_add, ZMod.val_natCast_of_lt hltL] at hv_eq
          omega
        simp only [hne, ↓reduceIte]
      simp [G₁, hap0]
    have hG₀_on : ∀ y : ℕ, y < Y → G₀ ((v₀ + M_dil * y : ℕ) : ZMod L) = win (psi1 b P γ k R) a Y (y : ℤ) := by
      intro y hy
      have hltB : v₀ + M_dil * y < B := by dsimp only [B]; nlinarith
      have hltL : v₀ + M_dil * y < L := lt_trans hltB (lt_of_le_of_lt (Nat.le_mul_of_pos_left B (by omega)) hsBL)
      have hval : (((v₀ + M_dil * y : ℕ) : ZMod L)).val = v₀ + M_dil * y := ZMod.val_natCast_of_lt hltL
      have hap1 : apInd L M_dil Y (v₀ : ZMod L) ((v₀ + M_dil * y : ℕ) : ZMod L) = 1 := by
        unfold apInd
        have huniq : ∀ y' ∈ range Y,
            (if ((v₀ + M_dil * y : ℕ) : ZMod L) = (v₀ : ZMod L) + ((M_dil * y' : ℕ) : ZMod L) then (1 : ℂ) else 0) =
            (if y' = y then (1 : ℂ) else 0) := by
          intro y' hy'
          rw [mem_range] at hy'
          have hltL' : v₀ + M_dil * y' < L := lt_trans (by dsimp only [B]; nlinarith) (lt_of_le_of_lt (Nat.le_mul_of_pos_left B (by omega)) hsBL)
          have hiff : ((v₀ + M_dil * y : ℕ) : ZMod L) = (v₀ : ZMod L) + ((M_dil * y' : ℕ) : ZMod L) ↔ y' = y := by
            constructor
            · intro heq
              have hv := congr_arg ZMod.val heq
              rw [← Nat.cast_add, ZMod.val_natCast_of_lt hltL, ZMod.val_natCast_of_lt hltL'] at hv
              have hmul : M_dil * y = M_dil * y' := by omega
              exact (Nat.eq_of_mul_eq_mul_left hM_pos hmul).symm
            · rintro rfl; push_cast; rfl
          by_cases he : y' = y
          · rw [ite_eq_left (hiff.2 he), ite_eq_left he]
          · rw [ite_eq_right (fun h => he (hiff.1 h)), ite_eq_right he]
        rw [Finset.sum_congr rfl huniq]
        simp [mem_range.2 hy]
      have hQeval : Q.eval ((((v₀ + M_dil * y : ℕ) : ZMod L)).val : ℝ) = R.eval ((a + y : ℕ) : ℝ) := by
        rw [hval]
        dsimp only [Q, lin]
        rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_C, Polynomial.eval_X]
        congr 1
        have hMR : (M_dil : ℝ) ≠ 0 := by exact_mod_cast (by omega : M_dil ≠ 0)
        push_cast; field_simp [hMR]; ring
      have hsb_eq : sb b (P.eval ((k * (a + y) : ℕ) : ℤ)) = sbNat b (v₀ + M_dil * y) := by
        unfold sb; rw [hP_ap y, Int.toNat_natCast]
      dsimp only [G₀, G₁, f]
      rw [hap1, one_mul, hQeval, hval, ← e_add]
      unfold win psi1
      have hyZ : 0 ≤ (y : ℤ) ∧ (y : ℤ) < (Y : ℤ) := ⟨Int.natCast_nonneg y, by exact_mod_cast hy⟩
      rw [ite_eq_left hyZ, Int.toNat_natCast, hsb_eq]
      congr 1; ring
    have hG₀_off : ∀ v : ZMod L, (∀ y : ℕ, y < Y → v ≠ ((v₀ + M_dil * y : ℕ) : ZMod L)) → G₀ v = 0 := by
      intro v hv
      have hap0 : apInd L M_dil Y (v₀ : ZMod L) v = 0 := by
        unfold apInd
        refine Finset.sum_eq_zero fun y hy => ?_
        have hne := hv y (mem_range.1 hy)
        have hne' : v ≠ (v₀ : ZMod L) + ((M_dil * y : ℕ) : ZMod L) := by
          simpa [Nat.cast_add] using hne
        simp only [hne', ↓reduceIte]
      simp [G₀, G₁, hap0]
    -- Chain of bounds: `locCube → U^{r+1} → U^s → strip Q → strip apInd → cyclic_digit_cube`
    have h1 : locCube r (win (psi1 b P γ k R) a Y) Y Y ^ 2 ≤
        ((L : ℝ) / (Y : ℝ)) ^ (r + 2) * gowersNormPow (r + 1) L G₀ :=
      locCube_sq_le_gowersNormPow r L M_dil Y v₀ hY1 hM_pos hrBL
        (win (psi1 b P γ k R) a Y) (fun y hy => by unfold win; rw [ite_eq_right hy])
        G₀ hG₀_on hG₀_off
    have h2 : gowersNormPow (r + 1) L G₀ ^ (2 ^ (s - (r + 1))) ≤ gowersNormPow s L G₀ :=
      gowersNormPow_mono_iter (by omega) hrs G₀
    have h3 : gowersNormPow s L G₀ = gowersNormPow s L G₁ :=
      gowersNormPow_mul_poly_eq hsBL G₁ hG₁_supp Q hQ_deg
    have hMYL : M_dil * Y ≤ L := le_of_lt (lt_of_le_of_lt (le_trans (Nat.le_add_left (M_dil * Y) v₀) (Nat.le_mul_of_pos_left B (by omega))) hsBL)
    have h4 : gowersNormPow s L G₁ ≤ (2 + Real.log (L : ℝ)) ^ (2 ^ s) * gowersNormPow s L f :=
      gowersNormPow_apInd_mul_le s L M_dil Y hs2 hM_pos hY1 hMYL (v₀ : ZMod L) f
    have h5 : gowersNormPow s L f ≤ Ccyc * (L : ℝ) ^ (-δ) := hcyc m
    -- Combine into `locCube ^ (2^(s - r)) ≤ Ktot * X ^ (-c₁ * 2^s)`
    have hloc_nn : 0 ≤ locCube r (win (psi1 b P γ k R) a Y) Y Y := locCube_nonneg r Y Y _
    have hpow_sr : 2 ^ (s - r) = 2 * 2 ^ (s - (r + 1)) := by
      have : s - r = (s - (r + 1)) + 1 := by omega
      rw [this, pow_succ']
    have hloc_pow : locCube r (win (psi1 b P γ k R) a Y) Y Y ^ (2 ^ (s - r)) ≤
        ((L : ℝ) / (Y : ℝ)) ^ E * (2 + Real.log (L : ℝ)) ^ (2 ^ s) * (Ccyc * (L : ℝ) ^ (-δ)) := by
      rw [hpow_sr, pow_mul]
      calc (locCube r (win (psi1 b P γ k R) a Y) Y Y ^ 2) ^ (2 ^ (s - (r + 1)))
          ≤ (((L : ℝ) / (Y : ℝ)) ^ (r + 2) * gowersNormPow (r + 1) L G₀) ^ (2 ^ (s - (r + 1))) :=
            pow_le_pow_left₀ (sq_nonneg _) h1 _
        _ = ((L : ℝ) / (Y : ℝ)) ^ E * gowersNormPow (r + 1) L G₀ ^ (2 ^ (s - (r + 1))) := by
            rw [mul_pow, ← pow_mul]
        _ ≤ ((L : ℝ) / (Y : ℝ)) ^ E * gowersNormPow s L G₀ :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ((L : ℝ) / (Y : ℝ)) ^ E * gowersNormPow s L G₁ := by rw [h3]
        _ ≤ ((L : ℝ) / (Y : ℝ)) ^ E * ((2 + Real.log (L : ℝ)) ^ (2 ^ s) * gowersNormPow s L f) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ ≤ ((L : ℝ) / (Y : ℝ)) ^ E * ((2 + Real.log (L : ℝ)) ^ (2 ^ s) * (Ccyc * (L : ℝ) ^ (-δ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (by positivity)) (by positivity)
        _ = ((L : ℝ) / (Y : ℝ)) ^ E * (2 + Real.log (L : ℝ)) ^ (2 ^ s) * (Ccyc * (L : ℝ) ^ (-δ)) := by
            ring
    -- Bound `(L / Y)^E ≤ CP^E * X^(E * (u₀ + c₁))`
    have hLY_le : (L : ℝ) / (Y : ℝ) ≤ CP * (X : ℝ) ^ (u₀ + c₁) := by
      have h1 : (L : ℝ) / (Y : ℝ) ≤ (CP * (X : ℝ) ^ (1 + u₀)) / (X : ℝ) ^ (1 - c₁) :=
        div_le_div₀ (by positivity) hL_le (Real.rpow_pos_of_pos hXpos _) hYshort.le
      refine h1.trans (le_of_eq ?_)
      rw [mul_div_assoc, ← Real.rpow_sub hXpos]
      congr 2; ring
    have hLY_pow : ((L : ℝ) / (Y : ℝ)) ^ E ≤ CP ^ E * (X : ℝ) ^ ((E : ℝ) * (u₀ + c₁)) := by
      calc ((L : ℝ) / (Y : ℝ)) ^ E
          ≤ (CP * (X : ℝ) ^ (u₀ + c₁)) ^ E := pow_le_pow_left₀ (by positivity) hLY_le E
        _ = CP ^ E * ((X : ℝ) ^ (u₀ + c₁)) ^ E := mul_pow _ _ _
        _ = CP ^ E * (X : ℝ) ^ ((E : ℝ) * (u₀ + c₁)) := by
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le, mul_comm]
    -- Bound `(2 + log L)^(2^s) * L^(-δ) ≤ Clog * X^(-3δ/4)`
    have hlogL : (2 + Real.log (L : ℝ)) ^ (2 ^ s) * (L : ℝ) ^ (-δ) ≤ Clog * (X : ℝ) ^ (-(3 * δ / 4)) := by
      have hLpos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le zero_lt_one hL_ge1
      have h1 : (2 + Real.log (L : ℝ)) ^ (2 ^ s) ≤ Clog * (L : ℝ) ^ (δ / 4) := by
        have hle := two_add_log_le_rpow hL_ge1 hε_pos
        calc (2 + Real.log (L : ℝ)) ^ (2 ^ s)
            ≤ ((2 + ε⁻¹) * (L : ℝ) ^ ε) ^ (2 ^ s) := pow_le_pow_left₀ (by linarith [Real.log_nonneg hL_ge1]) hle _
          _ = Clog * ((L : ℝ) ^ ε) ^ (2 ^ s) := mul_pow _ _ _
          _ = Clog * (L : ℝ) ^ (δ / 4) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
              congr 2
              dsimp only [ε]
              have h2s_ne : ((2 ^ s : ℕ) : ℝ) ≠ 0 := by positivity
              field_simp [h2s_ne]
      have h2 : (L : ℝ) ^ (δ / 4) * (L : ℝ) ^ (-δ) = (L : ℝ) ^ (-(3 * δ / 4)) := by
        rw [← Real.rpow_add hLpos]; congr 1; ring
      have h3 : (L : ℝ) ^ (-(3 * δ / 4)) ≤ (X : ℝ) ^ (-(3 * δ / 4)) := by
        have hXL : (X : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_of_lt hX_lt_L
        exact Real.rpow_le_rpow_of_nonpos hXpos hXL (by linarith)
      calc (2 + Real.log (L : ℝ)) ^ (2 ^ s) * (L : ℝ) ^ (-δ)
          ≤ (Clog * (L : ℝ) ^ (δ / 4)) * (L : ℝ) ^ (-δ) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = Clog * ((L : ℝ) ^ (δ / 4) * (L : ℝ) ^ (-δ)) := by ring
        _ = Clog * (L : ℝ) ^ (-(3 * δ / 4)) := by rw [h2]
        _ ≤ Clog * (X : ℝ) ^ (-(3 * δ / 4)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    -- Exponent arithmetic: `E * (u₀ + c₁) - 3δ/4 ≤ -c₁ * 2^s`
    have hexp_le : (E : ℝ) * (u₀ + c₁) + (-(3 * δ / 4)) ≤ -(c₁ * ((2 ^ s : ℕ) : ℝ)) := by
      have hEu : (E : ℝ) * u₀ = δ / 4 := by
        dsimp only [u₀]
        have hEne : (E : ℝ) ≠ 0 := by exact_mod_cast hE_pos.ne'
        field_simp [hEne]
      have hEc : ((E : ℝ) + ((2 ^ s : ℕ) : ℝ)) * c₁ ≤ δ / 4 := by
        have hden : (0 : ℝ) < 4 * ((E : ℝ) + ((2 ^ s : ℕ) : ℝ)) := by positivity
        have h1 := (le_div_iff₀ hden).1 hc₁_le2
        linarith
      nlinarith
    -- Deduce `locCube ^ (2^(s - r)) ≤ (C₁ * X^(-c₁ * 2^r)) ^ (2^(s - r))`
    have hloc_bound_pow :
        locCube r (win (psi1 b P γ k R) a Y) Y Y ^ (2 ^ (s - r)) ≤
        (C₁ * (X : ℝ) ^ (-(c₁ * ((2 ^ r : ℕ) : ℝ)))) ^ (2 ^ (s - r)) := by
      have hK_le : Ktot ≤ C₁ ^ (2 ^ (s - r)) := by
        have h1 : Ktot ≤ C₁ := le_max_right _ _
        have h2 : C₁ ≤ C₁ ^ (2 ^ (s - r)) := le_self_pow₀ hC₁_ge1 (by positivity)
        exact h1.trans h2
      have hX_pow : ((X : ℝ) ^ (-(c₁ * ((2 ^ r : ℕ) : ℝ)))) ^ (2 ^ (s - r)) =
          (X : ℝ) ^ (-(c₁ * ((2 ^ s : ℕ) : ℝ))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
        congr 1
        have h2pow : ((2 ^ r : ℕ) : ℝ) * ((2 ^ (s - r) : ℕ) : ℝ) = ((2 ^ s : ℕ) : ℝ) := by
          have : 2 ^ r * 2 ^ (s - r) = 2 ^ s := by rw [← pow_add, Nat.add_sub_of_le (by omega : r ≤ s)]
          exact_mod_cast this
        rw [← h2pow]; ring
      calc locCube r (win (psi1 b P γ k R) a Y) Y Y ^ (2 ^ (s - r))
          ≤ ((L : ℝ) / (Y : ℝ)) ^ E * ((2 + Real.log (L : ℝ)) ^ (2 ^ s) * (L : ℝ) ^ (-δ)) * Ccyc := by
            linarith [hloc_pow]
        _ ≤ (CP ^ E * (X : ℝ) ^ ((E : ℝ) * (u₀ + c₁))) * (Clog * (X : ℝ) ^ (-(3 * δ / 4))) * Ccyc := by
            refine mul_le_mul_of_nonneg_right ?_ hCcyc_pos.le
            exact mul_le_mul hLY_pow hlogL (by positivity) (by positivity)
        _ = Ktot * ((X : ℝ) ^ ((E : ℝ) * (u₀ + c₁)) * (X : ℝ) ^ (-(3 * δ / 4))) := by
            dsimp only [Ktot]; ring
        _ = Ktot * (X : ℝ) ^ ((E : ℝ) * (u₀ + c₁) + (-(3 * δ / 4))) := by
            rw [← Real.rpow_add hXpos]
        _ ≤ Ktot * (X : ℝ) ^ (-(c₁ * ((2 ^ s : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hXge1 hexp_le) hKtot_pos.le
        _ ≤ C₁ ^ (2 ^ (s - r)) * (X : ℝ) ^ (-(c₁ * ((2 ^ s : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right hK_le (by positivity)
        _ = (C₁ * (X : ℝ) ^ (-(c₁ * ((2 ^ r : ℕ) : ℝ)))) ^ (2 ^ (s - r)) := by
            rw [mul_pow, hX_pow]
    have hloc_bound : locCube r (win (psi1 b P γ k R) a Y) Y Y ≤ C₁ * (X : ℝ) ^ (-(c₁ * ((2 ^ r : ℕ) : ℝ))) := by
      by_contra hlt
      push Not at hlt
      have hstrict : (C₁ * (X : ℝ) ^ (-(c₁ * ((2 ^ r : ℕ) : ℝ)))) ^ (2 ^ (s - r)) <
          locCube r (win (psi1 b P γ k R) a Y) Y Y ^ (2 ^ (s - r)) :=
        pow_lt_pow_left₀ hlt (by positivity) (by positivity)
      linarith
    -- Multiply by `Y^(2^r) ≤ X^(2^r)`
    have hY_le_X : (Y : ℝ) ^ (2 ^ r) ≤ (X : ℝ) ^ (2 ^ r) :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hYX) (2 ^ r)
    calc (Y : ℝ) ^ (2 ^ r) * locCube r (win (psi1 b P γ k R) a Y) Y Y
        ≤ (X : ℝ) ^ (2 ^ r) * (C₁ * (X : ℝ) ^ (-(c₁ * ((2 ^ r : ℕ) : ℝ)))) :=
          mul_le_mul hY_le_X hloc_bound hloc_nn (by positivity)
      _ = C₁ * ((X : ℝ) ^ (2 ^ r) * (X : ℝ) ^ (-(c₁ * ((2 ^ r : ℕ) : ℝ)))) := by ring
      _ = C₁ * ((X : ℝ) ^ (1 - c₁)) ^ (2 ^ r) := by
          congr 1
          rw [← Real.rpow_natCast (X : ℝ) (2 ^ r), ← Real.rpow_add hXpos,
            ← Real.rpow_natCast ((X : ℝ) ^ (1 - c₁)) (2 ^ r), ← Real.rpow_mul hXpos.le]
          congr 1; ring

end IntMCLow1Q11915

#print axioms IntMCLow1Q11915.cubeSingle_linear
