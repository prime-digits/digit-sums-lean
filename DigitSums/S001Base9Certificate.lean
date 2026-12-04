import DigitSums.CollatzWielandt

/-!
# S001 Base-9 Missing-Digit Prime Certificate (L057 Stage 2)

Fully kernel-checked Lean 4 Collatz–Wielandt certificates for Maynard's Lemma 10.3 (`p = 1`)
and Lemma 10.4 (`p = 235 / 154`) applied to the smoothed base-9 digit weight
`w_1 = [84, 95, 99, 100, 100, 99, 95, 84, 0] / 756` (missing digit `8`; and identically
missing digit `0` via phase shift `‖F_{1,miss0}(θ)‖ = ‖F_1(θ)‖`).

## Main Certified Theorems

1. **Exact algebraic & Lipschitz properties of `F_1`**:
   * `norm_F1_eq_abs_polyP`: `‖F1 θ‖ = |polyP (cos (π * θ))| / 378`.
   * `norm_F1Miss0_eq`: `‖F1Miss0 θ‖ = ‖F1 θ‖`.
   * `norm_F1_lip`: `|‖F1 x‖ - ‖F1 y‖| ≤ (121342 / 10000) * |x - y|`.
2. **Maynard Lemma 10.3 (`p = 1`, `J = 2`, `81` states)**:
   * `s001_base9_lem10_3_cw`: `(M1 *ᵥ v1) j ≤ (208 / 100) * v1 j` for all `j : Fin 81`,
     where `M1` is the exact Maynard Lemma 10.2 Markov matrix dominating `‖F1 θ‖` on every
     extended interval `[k/729 - 1/6561, (k+1)/729 + 1/6561]`.
   * `s001_base9_lem10_3_eigenvalue` / `s001_base9_lem10_3_gelfand` / `s001_base9_lem10_3_power_growth`:
     `ρ(M1) ≤ 208 / 100 < 9 ^ (27 / 77)` (so `σ_1 < 27 / 77`).
3. **Maynard Lemma 10.4 (`p = 235 / 154`, `J = 4`, `6561` states)**:
   * `s001_base9_lem10_4_cw`: `(M4 *ᵥ v4) j ≤ (13485 / 10000) * v4 j` for all `j : Fin 6561`,
     where `M4` is the exact Maynard Lemma 10.2 Markov matrix dominating `‖F1 θ‖ ^ (235 / 154)`
     on every extended interval `[k/59049 - 1/531441, (k+1)/59049 + 1/531441]`.
   * `s001_base9_lem10_4_eigenvalue` / `s001_base9_lem10_4_gelfand` / `s001_base9_lem10_4_power_growth`:
     `ρ(M4) ≤ 13485 / 10000 < 9 ^ (59 / 433)` (so `σ_{235/154} < 59 / 433`).

Zero `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, or `unsafe`.
All numerical inequalities are verified directly in Lean's kernel by `decide` and `norm_num`.
-/

set_option autoImplicit false

namespace DigitSums.S001Base9Certificate

open DigitSums.CollatzWielandt Finset Matrix Real

/-! ## Section 1: The Smoothed Base-9 Exponential Sum and Exact Identities -/

/-- Raw smoothed base-9 digit weights missing digit `8`: `[84, 95, 99, 100, 100, 99, 95, 84, 0]`. -/
def wRaw (d : Fin 9) : ℕ :=
  match d.val with
  | 0 => 84
  | 1 => 95
  | 2 => 99
  | 3 => 100
  | 4 => 100
  | 5 => 99
  | 6 => 95
  | 7 => 84
  | _ => 0

/-- Raw smoothed base-9 digit weights missing digit `0`: `[0, 84, 95, 99, 100, 100, 99, 95, 84]`. -/
def wRawMiss0 (d : Fin 9) : ℕ :=
  match d.val with
  | 0 => 0
  | 1 => 84
  | 2 => 95
  | 3 => 99
  | 4 => 100
  | 5 => 100
  | 6 => 99
  | 7 => 95
  | _ => 84

/-- The normalized base-9 smoothed exponential sum `F_1(θ)` (missing digit `8`). -/
noncomputable def F1 (θ : ℝ) : ℂ :=
  (1 / 756 : ℂ) * ∑ d : Fin 9,
    ((wRaw d : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * ((d : ℕ) : ℝ) * θ : ℝ) * Complex.I)

/-- The normalized base-9 smoothed exponential sum missing digit `0`. -/
noncomputable def F1Miss0 (θ : ℝ) : ℂ :=
  (1 / 756 : ℂ) * ∑ d : Fin 9,
    ((wRawMiss0 d : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * ((d : ℕ) : ℝ) * θ : ℝ) * Complex.I)

private lemma sum_fin9 {α : Type*} [AddCommMonoid α] (f : Fin 9 → α) :
    ∑ d : Fin 9, f d = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]
  rfl

/-- Missing digit `0` has the exact same Fourier modulus as missing digit `8`. -/
theorem norm_F1Miss0_eq (θ : ℝ) : ‖F1Miss0 θ‖ = ‖F1 θ‖ := by
  have hrel : F1Miss0 θ = Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I) * F1 θ := by
    unfold F1Miss0 F1
    conv_lhs => rw [Fin.sum_univ_succ]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    have h0 : wRawMiss0 0 = 0 := rfl
    have h8 : wRaw (Fin.last 8) = 0 := rfl
    simp only [h0, h8, Nat.cast_zero, Complex.ofReal_zero, zero_mul, add_zero, zero_add]
    have hexp : ∀ k : ℕ,
        Complex.exp ((2 * Real.pi * ((k : ℝ) + 1) * θ : ℝ) * Complex.I) =
        Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I) *
          Complex.exp ((2 * Real.pi * (k : ℝ) * θ : ℝ) * Complex.I) := by
      intro k
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have he : ∀ d : Fin 8,
        ((wRawMiss0 d.succ : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * ((d.succ : ℕ) : ℝ) * θ : ℝ) * Complex.I) =
        Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I) *
          (((wRaw d.castSucc : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * ((d.castSucc : ℕ) : ℝ) * θ : ℝ) * Complex.I)) := by
      intro d
      have hw : wRawMiss0 d.succ = wRaw d.castSucc := by fin_cases d <;> rfl
      rw [hw, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, hexp d.val]
      ring
    rw [Finset.sum_congr rfl fun d _ => he d, ← Finset.mul_sum]
    ring
  rw [hrel, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The real cosine form of `e^{-7πiθ} F_1(θ)`. -/
noncomputable def F1Real (θ : ℝ) : ℝ :=
  (1 / 378 : ℝ) *
    (100 * Real.cos (Real.pi * θ) + 99 * Real.cos (3 * Real.pi * θ) +
     95 * Real.cos (5 * Real.pi * θ) + 84 * Real.cos (7 * Real.pi * θ))

/-- The exact degree-7 Chebyshev polynomial `P(c) = 5376 c^7 - 7888 c^5 + 3200 c^3 - 310 c`. -/
def polyP (c : ℝ) : ℝ :=
  5376 * c ^ 7 - 7888 * c ^ 5 + 3200 * c ^ 3 - 310 * c

private lemma cos_add_cos_sub (A B : ℝ) :
    Real.cos (A + B) + Real.cos (A - B) = 2 * Real.cos A * Real.cos B := by
  rw [Real.cos_add, Real.cos_sub]; ring

private lemma cos_cheb3 (α : ℝ) : Real.cos (3 * α) = 4 * Real.cos α ^ 3 - 3 * Real.cos α := by
  have h2 : Real.cos (2 * α) = 2 * Real.cos α ^ 2 - 1 := Real.cos_two_mul α
  have h3 := cos_add_cos_sub (2 * α) α
  have h3a : 2 * α + α = 3 * α := by ring
  have h3b : 2 * α - α = α := by ring
  rw [h3a, h3b, h2] at h3
  linarith

private lemma cos_cheb4 (α : ℝ) :
    Real.cos (4 * α) = 8 * Real.cos α ^ 4 - 8 * Real.cos α ^ 2 + 1 := by
  have h2 : Real.cos (2 * α) = 2 * Real.cos α ^ 2 - 1 := Real.cos_two_mul α
  have h3 := cos_cheb3 α
  have h4 := cos_add_cos_sub (3 * α) α
  have h4a : 3 * α + α = 4 * α := by ring
  have h4b : 3 * α - α = 2 * α := by ring
  rw [h4a, h4b, h2, h3] at h4
  linarith

private lemma cos_cheb5 (α : ℝ) :
    Real.cos (5 * α) = 16 * Real.cos α ^ 5 - 20 * Real.cos α ^ 3 + 5 * Real.cos α := by
  have h3 := cos_cheb3 α
  have h4 := cos_cheb4 α
  have h5 := cos_add_cos_sub (4 * α) α
  have h5a : 4 * α + α = 5 * α := by ring
  have h5b : 4 * α - α = 3 * α := by ring
  rw [h5a, h5b, h3, h4] at h5
  linarith

private lemma cos_cheb6 (α : ℝ) :
    Real.cos (6 * α) = 32 * Real.cos α ^ 6 - 48 * Real.cos α ^ 4 + 18 * Real.cos α ^ 2 - 1 := by
  have h4 := cos_cheb4 α
  have h5 := cos_cheb5 α
  have h6 := cos_add_cos_sub (5 * α) α
  have h6a : 5 * α + α = 6 * α := by ring
  have h6b : 5 * α - α = 4 * α := by ring
  rw [h6a, h6b, h4, h5] at h6
  linarith

private lemma cos_cheb7 (α : ℝ) :
    Real.cos (7 * α) =
      64 * Real.cos α ^ 7 - 112 * Real.cos α ^ 5 + 56 * Real.cos α ^ 3 - 7 * Real.cos α := by
  have h5 := cos_cheb5 α
  have h6 := cos_cheb6 α
  have h7 := cos_add_cos_sub (6 * α) α
  have h7a : 6 * α + α = 7 * α := by ring
  have h7b : 6 * α - α = 5 * α := by ring
  rw [h7a, h7b, h5, h6] at h7
  linarith

/-- `F1Real θ = polyP (cos (π * θ)) / 378`. -/
theorem F1Real_eq_polyP (θ : ℝ) : F1Real θ = polyP (Real.cos (Real.pi * θ)) / 378 := by
  unfold F1Real polyP
  set α := Real.pi * θ
  rw [show 3 * Real.pi * θ = 3 * α by ring,
      show 5 * Real.pi * θ = 5 * α by ring,
      show 7 * Real.pi * θ = 7 * α by ring,
      cos_cheb3 α, cos_cheb5 α, cos_cheb7 α]
  ring

private lemma exp_add_exp_neg_mul_I (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) + Complex.exp (((-x : ℝ) : ℂ) * Complex.I) =
      ((2 * Real.cos x : ℝ) : ℂ) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

/-- Exact real-cosine modulus identity: `‖F1 θ‖ = |F1Real θ|`. -/
theorem norm_F1_eq_abs_F1Real (θ : ℝ) : ‖F1 θ‖ = |F1Real θ| := by
  have hphase : Complex.exp (((-7 * Real.pi * θ : ℝ) : ℂ) * Complex.I) * F1 θ =
      (F1Real θ : ℂ) := by
    unfold F1 F1Real
    rw [sum_fin9]
    have h0w : wRaw 0 = 84 := rfl; have h1w : wRaw 1 = 95 := rfl
    have h2w : wRaw 2 = 99 := rfl; have h3w : wRaw 3 = 100 := rfl
    have h4w : wRaw 4 = 100 := rfl; have h5w : wRaw 5 = 99 := rfl
    have h6w : wRaw 6 = 95 := rfl; have h7w : wRaw 7 = 84 := rfl
    have h8w : wRaw 8 = 0 := rfl
    rw [h0w, h1w, h2w, h3w, h4w, h5w, h6w, h7w, h8w]
    have hv0 : ((0 : Fin 9) : ℕ) = 0 := rfl; have hv1 : ((1 : Fin 9) : ℕ) = 1 := rfl
    have hv2 : ((2 : Fin 9) : ℕ) = 2 := rfl; have hv3 : ((3 : Fin 9) : ℕ) = 3 := rfl
    have hv4 : ((4 : Fin 9) : ℕ) = 4 := rfl; have hv5 : ((5 : Fin 9) : ℕ) = 5 := rfl
    have hv6 : ((6 : Fin 9) : ℕ) = 6 := rfl; have hv7 : ((7 : Fin 9) : ℕ) = 7 := rfl
    rw [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Complex.ofReal_zero, zero_mul, add_zero]
    have hmul : ∀ (k : ℝ) (c : ℝ), 2 * k - 7 = c →
        Complex.exp (((-7 * Real.pi * θ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((2 * Real.pi * k * θ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((c * Real.pi * θ : ℝ) : ℂ) * Complex.I) := by
      intro k c hkc
      rw [← Complex.exp_add]
      congr 1; subst hkc; push_cast; ring
    have h0 := hmul 0 (-7) (by norm_num)
    have h1 := hmul 1 (-5) (by norm_num)
    have h2 := hmul 2 (-3) (by norm_num)
    have h3 := hmul 3 (-1) (by norm_num)
    have h4 := hmul 4 1 (by norm_num)
    have h5 := hmul 5 3 (by norm_num)
    have h6 := hmul 6 5 (by norm_num)
    have h7 := hmul 7 7 (by norm_num)
    have hdist :
        Complex.exp (((-7 * Real.pi * θ : ℝ) : ℂ) * Complex.I) *
          ((1 / 756 : ℂ) *
            ((84 : ℂ) * Complex.exp ((2 * Real.pi * 0 * θ : ℝ) * Complex.I) +
             (95 : ℂ) * Complex.exp ((2 * Real.pi * 1 * θ : ℝ) * Complex.I) +
             (99 : ℂ) * Complex.exp ((2 * Real.pi * 2 * θ : ℝ) * Complex.I) +
             (100 : ℂ) * Complex.exp ((2 * Real.pi * 3 * θ : ℝ) * Complex.I) +
             (100 : ℂ) * Complex.exp ((2 * Real.pi * 4 * θ : ℝ) * Complex.I) +
             (99 : ℂ) * Complex.exp ((2 * Real.pi * 5 * θ : ℝ) * Complex.I) +
             (95 : ℂ) * Complex.exp ((2 * Real.pi * 6 * θ : ℝ) * Complex.I) +
             (84 : ℂ) * Complex.exp ((2 * Real.pi * 7 * θ : ℝ) * Complex.I))) =
        (1 / 756 : ℂ) *
          (84 * (Complex.exp (((-7 * Real.pi * θ : ℝ) : ℂ) * Complex.I) *
                 Complex.exp ((2 * Real.pi * 0 * θ : ℝ) * Complex.I)) +
           95 * (Complex.exp (((-7 * Real.pi * θ : ℝ) : ℂ) * Complex.I) *
                 Complex.exp ((2 * Real.pi * 1 * θ : ℝ) * Complex.I)) +
           99 * (Complex.exp (((-7 * Real.pi * θ : ℝ) : ℂ) * Complex.I) *
                 Complex.exp ((2 * Real.pi * 2 * θ : ℝ) * Complex.I)) +
           100 * (Complex.exp (((-7 * Real.pi * θ : ℝ) : ℂ) * Complex.I) *
                  Complex.exp ((2 * Real.pi * 3 * θ : ℝ) * Complex.I)) +
           100 * (Complex.exp (((-7 * Real.pi * θ : ℝ) : ℂ) * Complex.I) *
                  Complex.exp ((2 * Real.pi * 4 * θ : ℝ) * Complex.I)) +
           99 * (Complex.exp (((-7 * Real.pi * θ : ℝ) : ℂ) * Complex.I) *
                 Complex.exp ((2 * Real.pi * 5 * θ : ℝ) * Complex.I)) +
           95 * (Complex.exp (((-7 * Real.pi * θ : ℝ) : ℂ) * Complex.I) *
                 Complex.exp ((2 * Real.pi * 6 * θ : ℝ) * Complex.I)) +
           84 * (Complex.exp (((-7 * Real.pi * θ : ℝ) : ℂ) * Complex.I) *
                 Complex.exp ((2 * Real.pi * 7 * θ : ℝ) * Complex.I))) := by ring
    simp only [Complex.ofReal_ofNat]
    rw [hdist, h0, h1, h2, h3, h4, h5, h6, h7]
    have hpair :
        (1 / 756 : ℂ) *
          (84 * Complex.exp (((-7 * Real.pi * θ : ℝ) : ℂ) * Complex.I) +
           95 * Complex.exp (((-5 * Real.pi * θ : ℝ) : ℂ) * Complex.I) +
           99 * Complex.exp (((-3 * Real.pi * θ : ℝ) : ℂ) * Complex.I) +
           100 * Complex.exp (((-1 * Real.pi * θ : ℝ) : ℂ) * Complex.I) +
           100 * Complex.exp (((1 * Real.pi * θ : ℝ) : ℂ) * Complex.I) +
           99 * Complex.exp (((3 * Real.pi * θ : ℝ) : ℂ) * Complex.I) +
           95 * Complex.exp (((5 * Real.pi * θ : ℝ) : ℂ) * Complex.I) +
           84 * Complex.exp (((7 * Real.pi * θ : ℝ) : ℂ) * Complex.I)) =
        (1 / 756 : ℂ) *
          (100 * (Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I) +
                    Complex.exp (((-(Real.pi * θ) : ℝ) : ℂ) * Complex.I)) +
           99 * (Complex.exp (((3 * Real.pi * θ : ℝ) : ℂ) * Complex.I) +
                    Complex.exp (((-(3 * Real.pi * θ) : ℝ) : ℂ) * Complex.I)) +
           95 * (Complex.exp (((5 * Real.pi * θ : ℝ) : ℂ) * Complex.I) +
                    Complex.exp (((-(5 * Real.pi * θ) : ℝ) : ℂ) * Complex.I)) +
           84 * (Complex.exp (((7 * Real.pi * θ : ℝ) : ℂ) * Complex.I) +
                    Complex.exp (((-(7 * Real.pi * θ) : ℝ) : ℂ) * Complex.I))) := by
      have ha1 : (-1 : ℝ) * Real.pi * θ = -(Real.pi * θ) := by ring
      have ha1p : (1 : ℝ) * Real.pi * θ = Real.pi * θ := by ring
      have ha3 : (-3 : ℝ) * Real.pi * θ = -(3 * Real.pi * θ) := by ring
      have ha5 : (-5 : ℝ) * Real.pi * θ = -(5 * Real.pi * θ) := by ring
      have ha7 : (-7 : ℝ) * Real.pi * θ = -(7 * Real.pi * θ) := by ring
      rw [ha1, ha1p, ha3, ha5, ha7]; ring
    rw [hpair, exp_add_exp_neg_mul_I, exp_add_exp_neg_mul_I, exp_add_exp_neg_mul_I,
        exp_add_exp_neg_mul_I]
    push_cast
    ring
  have hnorm := congr_arg (fun z : ℂ => ‖z‖) hphase
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at hnorm
  exact hnorm

/-- Exact Chebyshev-polynomial modulus formula: `‖F1 θ‖ = |polyP (cos (π * θ))| / 378`. -/
theorem norm_F1_eq_abs_polyP (θ : ℝ) :
    ‖F1 θ‖ = |polyP (Real.cos (Real.pi * θ))| / 378 := by
  rw [norm_F1_eq_abs_F1Real, F1Real_eq_polyP, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 378)]

/-- Palindromic symmetry: `‖F1 (1 - θ)‖ = ‖F1 θ‖`. -/
theorem norm_F1_one_sub (θ : ℝ) : ‖F1 (1 - θ)‖ = ‖F1 θ‖ := by
  rw [norm_F1_eq_abs_polyP, norm_F1_eq_abs_polyP]
  have hcos : Real.cos (Real.pi * (1 - θ)) = -Real.cos (Real.pi * θ) := by
    rw [show Real.pi * (1 - θ) = Real.pi - Real.pi * θ by ring, Real.cos_pi_sub]
  rw [hcos]
  have hodd : polyP (-Real.cos (Real.pi * θ)) = -polyP (Real.cos (Real.pi * θ)) := by
    unfold polyP; ring
  rw [hodd, abs_neg]

/-- Trivial upper bound `‖F1 θ‖ ≤ 1`. -/
theorem norm_F1_le_one (θ : ℝ) : ‖F1 θ‖ ≤ 1 := by
  rw [norm_F1_eq_abs_F1Real]
  unfold F1Real
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 378)]
  have h1 := Real.abs_cos_le_one (Real.pi * θ)
  have h3 := Real.abs_cos_le_one (3 * Real.pi * θ)
  have h5 := Real.abs_cos_le_one (5 * Real.pi * θ)
  have h7 := Real.abs_cos_le_one (7 * Real.pi * θ)
  have htri :
      |100 * Real.cos (Real.pi * θ) + 99 * Real.cos (3 * Real.pi * θ) +
       95 * Real.cos (5 * Real.pi * θ) + 84 * Real.cos (7 * Real.pi * θ)| ≤ 378 := by
    calc |100 * Real.cos (Real.pi * θ) + 99 * Real.cos (3 * Real.pi * θ) +
           95 * Real.cos (5 * Real.pi * θ) + 84 * Real.cos (7 * Real.pi * θ)|
        ≤ |100 * Real.cos (Real.pi * θ) + 99 * Real.cos (3 * Real.pi * θ) +
            95 * Real.cos (5 * Real.pi * θ)| + |84 * Real.cos (7 * Real.pi * θ)| := abs_add_le _ _
      _ ≤ |100 * Real.cos (Real.pi * θ) + 99 * Real.cos (3 * Real.pi * θ)| +
            |95 * Real.cos (5 * Real.pi * θ)| + |84 * Real.cos (7 * Real.pi * θ)| := by
          linarith [abs_add_le (100 * Real.cos (Real.pi * θ) + 99 * Real.cos (3 * Real.pi * θ))
            (95 * Real.cos (5 * Real.pi * θ))]
      _ ≤ |100 * Real.cos (Real.pi * θ)| + |99 * Real.cos (3 * Real.pi * θ)| +
            |95 * Real.cos (5 * Real.pi * θ)| + |84 * Real.cos (7 * Real.pi * θ)| := by
          linarith [abs_add_le (100 * Real.cos (Real.pi * θ)) (99 * Real.cos (3 * Real.pi * θ))]
      _ = 100 * |Real.cos (Real.pi * θ)| + 99 * |Real.cos (3 * Real.pi * θ)| +
            95 * |Real.cos (5 * Real.pi * θ)| + 84 * |Real.cos (7 * Real.pi * θ)| := by
          simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100),
            abs_of_pos (by norm_num : (0 : ℝ) < 99),
            abs_of_pos (by norm_num : (0 : ℝ) < 95),
            abs_of_pos (by norm_num : (0 : ℝ) < 84)]
      _ ≤ 378 := by linarith
  linarith

/-- Global rational Lipschitz bound for `‖F1‖`: `|‖F1 x‖ - ‖F1 y‖| ≤ (121342 / 10000) * |x - y|`. -/
theorem norm_F1_lip (x y : ℝ) :
    |‖F1 x‖ - ‖F1 y‖| ≤ (121342 / 10000 : ℝ) * |x - y| := by
  rw [norm_F1_eq_abs_F1Real, norm_F1_eq_abs_F1Real]
  have hrev : |(|F1Real x| - |F1Real y|)| ≤ |F1Real x - F1Real y| := abs_abs_sub_abs_le _ _
  refine le_trans hrev ?_
  have hdiff :
      F1Real x - F1Real y =
        (1 / 378 : ℝ) *
          (100 * (Real.cos (Real.pi * x) - Real.cos (Real.pi * y)) +
           99 * (Real.cos (3 * Real.pi * x) - Real.cos (3 * Real.pi * y)) +
           95 * (Real.cos (5 * Real.pi * x) - Real.cos (5 * Real.pi * y)) +
           84 * (Real.cos (7 * Real.pi * x) - Real.cos (7 * Real.pi * y))) := by
    unfold F1Real; ring
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 378)]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hc1 : |Real.cos (Real.pi * x) - Real.cos (Real.pi * y)| ≤ Real.pi * |x - y| := by
    refine le_trans (Real.abs_cos_sub_cos_le _ _) ?_
    rw [← mul_sub, abs_mul, abs_of_pos hpi_pos]
  have hc3 : |Real.cos (3 * Real.pi * x) - Real.cos (3 * Real.pi * y)| ≤ 3 * Real.pi * |x - y| := by
    refine le_trans (Real.abs_cos_sub_cos_le _ _) ?_
    rw [show 3 * Real.pi * x - 3 * Real.pi * y = (3 * Real.pi) * (x - y) by ring,
      abs_mul, abs_of_pos (by positivity)]
  have hc5 : |Real.cos (5 * Real.pi * x) - Real.cos (5 * Real.pi * y)| ≤ 5 * Real.pi * |x - y| := by
    refine le_trans (Real.abs_cos_sub_cos_le _ _) ?_
    rw [show 5 * Real.pi * x - 5 * Real.pi * y = (5 * Real.pi) * (x - y) by ring,
      abs_mul, abs_of_pos (by positivity)]
  have hc7 : |Real.cos (7 * Real.pi * x) - Real.cos (7 * Real.pi * y)| ≤ 7 * Real.pi * |x - y| := by
    refine le_trans (Real.abs_cos_sub_cos_le _ _) ?_
    rw [show 7 * Real.pi * x - 7 * Real.pi * y = (7 * Real.pi) * (x - y) by ring,
      abs_mul, abs_of_pos (by positivity)]
  have hsum :
      |100 * (Real.cos (Real.pi * x) - Real.cos (Real.pi * y)) +
       99 * (Real.cos (3 * Real.pi * x) - Real.cos (3 * Real.pi * y)) +
       95 * (Real.cos (5 * Real.pi * x) - Real.cos (5 * Real.pi * y)) +
       84 * (Real.cos (7 * Real.pi * x) - Real.cos (7 * Real.pi * y))| ≤
      1460 * Real.pi * |x - y| := by
    calc |100 * (Real.cos (Real.pi * x) - Real.cos (Real.pi * y)) +
           99 * (Real.cos (3 * Real.pi * x) - Real.cos (3 * Real.pi * y)) +
           95 * (Real.cos (5 * Real.pi * x) - Real.cos (5 * Real.pi * y)) +
           84 * (Real.cos (7 * Real.pi * x) - Real.cos (7 * Real.pi * y))|
        ≤ |100 * (Real.cos (Real.pi * x) - Real.cos (Real.pi * y))| +
          |99 * (Real.cos (3 * Real.pi * x) - Real.cos (3 * Real.pi * y))| +
          |95 * (Real.cos (5 * Real.pi * x) - Real.cos (5 * Real.pi * y))| +
          |84 * (Real.cos (7 * Real.pi * x) - Real.cos (7 * Real.pi * y))| := by
          have hA := abs_add_le
            (100 * (Real.cos (Real.pi * x) - Real.cos (Real.pi * y)) +
             99 * (Real.cos (3 * Real.pi * x) - Real.cos (3 * Real.pi * y)) +
             95 * (Real.cos (5 * Real.pi * x) - Real.cos (5 * Real.pi * y)))
            (84 * (Real.cos (7 * Real.pi * x) - Real.cos (7 * Real.pi * y)))
          have hB := abs_add_le
            (100 * (Real.cos (Real.pi * x) - Real.cos (Real.pi * y)) +
             99 * (Real.cos (3 * Real.pi * x) - Real.cos (3 * Real.pi * y)))
            (95 * (Real.cos (5 * Real.pi * x) - Real.cos (5 * Real.pi * y)))
          have hC := abs_add_le
            (100 * (Real.cos (Real.pi * x) - Real.cos (Real.pi * y)))
            (99 * (Real.cos (3 * Real.pi * x) - Real.cos (3 * Real.pi * y)))
          linarith
      _ = 100 * |Real.cos (Real.pi * x) - Real.cos (Real.pi * y)| +
          99 * |Real.cos (3 * Real.pi * x) - Real.cos (3 * Real.pi * y)| +
          95 * |Real.cos (5 * Real.pi * x) - Real.cos (5 * Real.pi * y)| +
          84 * |Real.cos (7 * Real.pi * x) - Real.cos (7 * Real.pi * y)| := by
          simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100),
            abs_of_pos (by norm_num : (0 : ℝ) < 99),
            abs_of_pos (by norm_num : (0 : ℝ) < 95),
            abs_of_pos (by norm_num : (0 : ℝ) < 84)]
      _ ≤ 1460 * Real.pi * |x - y| := by linarith
  have hpi_ub : Real.pi ≤ 3141593 / 1000000 := pi_mem_Icc_rat.2
  have hconst : (1 / 378 : ℝ) * (1460 * Real.pi) ≤ 121342 / 10000 := by linarith
  have habs_nn : 0 ≤ |x - y| := abs_nonneg _
  calc (1 / 378 : ℝ) *
        |100 * (Real.cos (Real.pi * x) - Real.cos (Real.pi * y)) +
         99 * (Real.cos (3 * Real.pi * x) - Real.cos (3 * Real.pi * y)) +
         95 * (Real.cos (5 * Real.pi * x) - Real.cos (5 * Real.pi * y)) +
         84 * (Real.cos (7 * Real.pi * x) - Real.cos (7 * Real.pi * y))|
      ≤ (1 / 378 : ℝ) * (1460 * Real.pi * |x - y|) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = ((1 / 378 : ℝ) * (1460 * Real.pi)) * |x - y| := by ring
    _ ≤ (121342 / 10000 : ℝ) * |x - y| := mul_le_mul_of_nonneg_right hconst habs_nn

/-! ## Section 2: Verified Pure-`Nat` Outward-Rounded Interval Arithmetic -/

/-- Fixed-point scale `S = 10^8`. -/
def S : ℕ := 100000000

/-- Downward-rounded fixed-point multiplication `(a * b) / S`. -/
def mulLo (a b : ℕ) : ℕ := (a * b) / S

/-- Upward-rounded fixed-point multiplication `⌈(a * b) / S⌉`. -/
def mulHi (a b : ℕ) : ℕ := (a * b + S - 1) / S

private lemma nat_div_le_real_div (a d : ℕ) (hd : 0 < d) :
    ((a / d : ℕ) : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [le_div_iff₀ hd_pos]
  have h := Nat.div_mul_le_self a d
  exact_mod_cast h

private lemma real_div_le_nat_ceil_div (a d : ℕ) (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ (((a + d - 1) / d : ℕ) : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_le_iff₀ hd_pos]
  have h1 : a ≤ ((a + d - 1) / d) * d := by
    have hmod := Nat.mod_lt (a + d - 1) hd
    have hdm := Nat.div_add_mod (a + d - 1) d
    rw [Nat.mul_comm] at hdm
    omega
  exact_mod_cast h1

private lemma mulLo_le (a b : ℕ) :
    ((mulLo a b : ℕ) : ℝ) / (S : ℝ) ≤ ((a : ℝ) / (S : ℝ)) * ((b : ℝ) / (S : ℝ)) := by
  unfold mulLo
  have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  have h := nat_div_le_real_div (a * b) S (by norm_num [S])
  push_cast at h
  rw [div_mul_div_comm, ← div_div]
  exact div_le_div_of_nonneg_right h hS.le

private lemma le_mulHi (a b : ℕ) :
    ((a : ℝ) / (S : ℝ)) * ((b : ℝ) / (S : ℝ)) ≤ ((mulHi a b : ℕ) : ℝ) / (S : ℝ) := by
  unfold mulHi
  have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  have h := real_div_le_nat_ceil_div (a * b) S (by norm_num [S])
  push_cast at h
  rw [div_mul_div_comm, ← div_div]
  exact div_le_div_of_nonneg_right h hS.le

private lemma nat_sub_div_le (a b : ℕ) (x : ℝ) (hx : 0 ≤ x)
    (h : ((a : ℝ) - (b : ℝ)) / (S : ℝ) ≤ x) :
    (((a - b : ℕ) : ℝ)) / (S : ℝ) ≤ x := by
  by_cases hab : b ≤ a
  · rw [Nat.cast_sub hab]; exact h
  · have h0 : a - b = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hab)
    rw [h0, Nat.cast_zero, zero_div]; exact hx

private lemma le_nat_sub_div (a b : ℕ) (x : ℝ)
    (h : x ≤ ((a : ℝ) - (b : ℝ)) / (S : ℝ)) (hab : b ≤ a) :
    x ≤ (((a - b : ℕ) : ℝ)) / (S : ℝ) := by
  rw [Nat.cast_sub hab]; exact h

/-- Outward-rounded pure-`Nat` lower bound for `cos (u / S)` (valid when `cos (u / S) ≥ 0`). -/
def cosLoNat (u : ℕ) : ℕ :=
  let u2_lo := mulLo u u
  let u2_hi := mulHi u u
  let u4_lo := mulLo u2_lo u2_lo
  let u4_hi := mulHi u2_hi u2_hi
  let u6_hi := mulHi u4_hi u2_hi
  let u8_lo := mulLo u4_lo u4_lo
  let u8_hi := mulHi u4_hi u4_hi
  let u10_hi := mulHi u8_hi u2_hi
  let pos := S + u4_lo / 24 + u8_lo / 40320
  let neg := (u2_hi + 1) / 2 + (u6_hi + 719) / 720 + (u10_hi + 3628799) / 3628800
  pos - neg

/-- Outward-rounded pure-`Nat` upper bound for `cos (u / S)`. -/
def cosHiNat (u : ℕ) : ℕ :=
  let u2_lo := mulLo u u
  let u2_hi := mulHi u u
  let u4_lo := mulLo u2_lo u2_lo
  let u4_hi := mulHi u2_hi u2_hi
  let u6_lo := mulLo u4_lo u2_lo
  let u8_lo := mulLo u4_lo u4_lo
  let u8_hi := mulHi u4_hi u4_hi
  let u10_lo := mulLo u8_lo u2_lo
  let u12_hi := mulHi u8_hi u4_hi
  let pos := S + (u4_hi + 23) / 24 + (u8_hi + 40319) / 40320 + (u12_hi + 479001599) / 479001600
  let neg := u2_lo / 2 + u6_lo / 720 + u10_lo / 3628800
  min S (pos - neg)

private lemma mulLo_pow_bounds (u : ℕ) :
    let x : ℝ := (u : ℝ) / (S : ℝ)
    let u2_lo := mulLo u u
    let u2_hi := mulHi u u
    let u4_lo := mulLo u2_lo u2_lo
    let u4_hi := mulHi u2_hi u2_hi
    let u6_lo := mulLo u4_lo u2_lo
    let u6_hi := mulHi u4_hi u2_hi
    let u8_lo := mulLo u4_lo u4_lo
    let u8_hi := mulHi u4_hi u4_hi
    let u10_lo := mulLo u8_lo u2_lo
    let u10_hi := mulHi u8_hi u2_hi
    let u12_hi := mulHi u8_hi u4_hi
    ((u2_lo : ℝ) / S ≤ x ^ 2 ∧ x ^ 2 ≤ (u2_hi : ℝ) / S) ∧
    ((u4_lo : ℝ) / S ≤ x ^ 4 ∧ x ^ 4 ≤ (u4_hi : ℝ) / S) ∧
    ((u6_lo : ℝ) / S ≤ x ^ 6 ∧ x ^ 6 ≤ (u6_hi : ℝ) / S) ∧
    ((u8_lo : ℝ) / S ≤ x ^ 8 ∧ x ^ 8 ≤ (u8_hi : ℝ) / S) ∧
    ((u10_lo : ℝ) / S ≤ x ^ 10 ∧ x ^ 10 ≤ (u10_hi : ℝ) / S) ∧
    (x ^ 12 ≤ (u12_hi : ℝ) / S) := by
  intro x u2_lo u2_hi u4_lo u4_hi u6_lo u6_hi u8_lo u8_hi u10_lo u10_hi u12_hi
  have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  have hx : 0 ≤ x := by positivity
  have h2l : (u2_lo : ℝ) / S ≤ x ^ 2 := by rw [sq]; exact mulLo_le u u
  have h2h : x ^ 2 ≤ (u2_hi : ℝ) / S := by rw [sq]; exact le_mulHi u u
  have h4l : (u4_lo : ℝ) / S ≤ x ^ 4 := by
    calc (u4_lo : ℝ) / S ≤ ((u2_lo : ℝ) / S) * ((u2_lo : ℝ) / S) := mulLo_le u2_lo u2_lo
      _ ≤ x ^ 2 * x ^ 2 := mul_le_mul h2l h2l (by positivity) (by positivity)
      _ = x ^ 4 := by ring
  have h4h : x ^ 4 ≤ (u4_hi : ℝ) / S := by
    calc x ^ 4 = x ^ 2 * x ^ 2 := by ring
      _ ≤ ((u2_hi : ℝ) / S) * ((u2_hi : ℝ) / S) := mul_le_mul h2h h2h (by positivity) (by positivity)
      _ ≤ (u4_hi : ℝ) / S := le_mulHi u2_hi u2_hi
  have h6l : (u6_lo : ℝ) / S ≤ x ^ 6 := by
    calc (u6_lo : ℝ) / S ≤ ((u4_lo : ℝ) / S) * ((u2_lo : ℝ) / S) := mulLo_le u4_lo u2_lo
      _ ≤ x ^ 4 * x ^ 2 := mul_le_mul h4l h2l (by positivity) (by positivity)
      _ = x ^ 6 := by ring
  have h6h : x ^ 6 ≤ (u6_hi : ℝ) / S := by
    calc x ^ 6 = x ^ 4 * x ^ 2 := by ring
      _ ≤ ((u4_hi : ℝ) / S) * ((u2_hi : ℝ) / S) := mul_le_mul h4h h2h (by positivity) (by positivity)
      _ ≤ (u6_hi : ℝ) / S := le_mulHi u4_hi u2_hi
  have h8l : (u8_lo : ℝ) / S ≤ x ^ 8 := by
    calc (u8_lo : ℝ) / S ≤ ((u4_lo : ℝ) / S) * ((u4_lo : ℝ) / S) := mulLo_le u4_lo u4_lo
      _ ≤ x ^ 4 * x ^ 4 := mul_le_mul h4l h4l (by positivity) (by positivity)
      _ = x ^ 8 := by ring
  have h8h : x ^ 8 ≤ (u8_hi : ℝ) / S := by
    calc x ^ 8 = x ^ 4 * x ^ 4 := by ring
      _ ≤ ((u4_hi : ℝ) / S) * ((u4_hi : ℝ) / S) := mul_le_mul h4h h4h (by positivity) (by positivity)
      _ ≤ (u8_hi : ℝ) / S := le_mulHi u4_hi u4_hi
  have h10l : (u10_lo : ℝ) / S ≤ x ^ 10 := by
    calc (u10_lo : ℝ) / S ≤ ((u8_lo : ℝ) / S) * ((u2_lo : ℝ) / S) := mulLo_le u8_lo u2_lo
      _ ≤ x ^ 8 * x ^ 2 := mul_le_mul h8l h2l (by positivity) (by positivity)
      _ = x ^ 10 := by ring
  have h10h : x ^ 10 ≤ (u10_hi : ℝ) / S := by
    calc x ^ 10 = x ^ 8 * x ^ 2 := by ring
      _ ≤ ((u8_hi : ℝ) / S) * ((u2_hi : ℝ) / S) := mul_le_mul h8h h2h (by positivity) (by positivity)
      _ ≤ (u10_hi : ℝ) / S := le_mulHi u8_hi u2_hi
  have h12h : x ^ 12 ≤ (u12_hi : ℝ) / S := by
    calc x ^ 12 = x ^ 8 * x ^ 4 := by ring
      _ ≤ ((u8_hi : ℝ) / S) * ((u4_hi : ℝ) / S) := mul_le_mul h8h h4h (by positivity) (by positivity)
      _ ≤ (u12_hi : ℝ) / S := le_mulHi u8_hi u4_hi
  exact ⟨⟨h2l, h2h⟩, ⟨h4l, h4h⟩, ⟨h6l, h6h⟩, ⟨h8l, h8h⟩, ⟨h10l, h10h⟩, h12h⟩

private lemma div_sub_split6 (a b c d e f : ℝ) :
    ((S : ℝ) + a + b - (c + d + e)) / (S : ℝ) =
      1 + a / S + b / S - c / S - d / S - e / S + 0 * f := by
  have hS : (S : ℝ) ≠ 0 := by norm_num [S]
  field_simp [hS]; ring

private lemma div_sub_split7 (a b c d e f : ℝ) :
    ((S : ℝ) + a + b + c - (d + e + f)) / (S : ℝ) =
      1 + a / S + b / S + c / S - d / S - e / S - f / S := by
  have hS : (S : ℝ) ≠ 0 := by norm_num [S]
  field_simp [hS]; ring

private lemma nat_floor_div_S_le (a d : ℕ) (hd : 0 < d) {y : ℝ} (ha : (a : ℝ) / S ≤ y) :
    ((a / d : ℕ) : ℝ) / (S : ℝ) ≤ y / (d : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  calc ((a / d : ℕ) : ℝ) / (S : ℝ)
      ≤ ((a : ℝ) / (d : ℝ)) / (S : ℝ) := div_le_div_of_nonneg_right (nat_div_le_real_div a d hd) hS.le
    _ = ((a : ℝ) / (S : ℝ)) / (d : ℝ) := by ring
    _ ≤ y / (d : ℝ) := div_le_div_of_nonneg_right ha hd_pos.le

private lemma le_nat_ceil_div_S (a d : ℕ) (hd : 0 < d) {y : ℝ} (ha : y ≤ (a : ℝ) / S) :
    y / (d : ℝ) ≤ (((a + d - 1) / d : ℕ) : ℝ) / (S : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  calc y / (d : ℝ)
      ≤ ((a : ℝ) / (S : ℝ)) / (d : ℝ) := div_le_div_of_nonneg_right ha hd_pos.le
    _ = ((a : ℝ) / (d : ℝ)) / (S : ℝ) := by ring
    _ ≤ (((a + d - 1) / d : ℕ) : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right (real_div_le_nat_ceil_div a d hd) hS.le

private lemma cosLoNat_eq_zero_of_cos_neg (u : ℕ) (hcos : Real.cos ((u : ℝ) / (S : ℝ)) < 0) :
    cosLoNat u = 0 := by
  unfold cosLoNat
  have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  set x : ℝ := (u : ℝ) / (S : ℝ)
  obtain ⟨⟨_, h2h⟩, ⟨h4l, _⟩, ⟨_, h6h⟩, ⟨h8l, _⟩, ⟨_, h10h⟩, _⟩ := mulLo_pow_bounds u
  have htay := cos_ge_taylor10 x
  have d4' := nat_floor_div_S_le _ 24 (by norm_num) h4l
  have d8' := nat_floor_div_S_le _ 40320 (by norm_num) h8l
  have d2' := le_nat_ceil_div_S _ 2 (by norm_num) h2h
  have d6' := le_nat_ceil_div_S _ 720 (by norm_num) h6h
  have d10' := le_nat_ceil_div_S _ 3628800 (by norm_num) h10h
  push_cast at d4' d8' d2' d6' d10'
  set posN := S + mulLo (mulLo u u) (mulLo u u) / 24 +
    mulLo (mulLo (mulLo u u) (mulLo u u)) (mulLo (mulLo u u) (mulLo u u)) / 40320
  set negN := (mulHi u u + 1) / 2 +
    (mulHi (mulHi (mulHi u u) (mulHi u u)) (mulHi u u) + 719) / 720 +
    (mulHi (mulHi (mulHi (mulHi u u) (mulHi u u)) (mulHi (mulHi u u) (mulHi u u))) (mulHi u u) + 3628799) / 3628800
  have hlt : ((posN : ℝ) - (negN : ℝ)) / S < 0 := by
    have hsplit : ((posN : ℝ) - (negN : ℝ)) / S =
        1 + ((mulLo (mulLo u u) (mulLo u u) / 24 : ℕ) : ℝ) / S +
            ((mulLo (mulLo (mulLo u u) (mulLo u u)) (mulLo (mulLo u u) (mulLo u u)) / 40320 : ℕ) : ℝ) / S -
          (((mulHi u u + 1) / 2 : ℕ) : ℝ) / S -
          (((mulHi (mulHi (mulHi u u) (mulHi u u)) (mulHi u u) + 719) / 720 : ℕ) : ℝ) / S -
          (((mulHi (mulHi (mulHi (mulHi u u) (mulHi u u)) (mulHi (mulHi u u) (mulHi u u))) (mulHi u u) + 3628799) / 3628800 : ℕ) : ℝ) / S + 0 * (0 : ℝ) := by
      dsimp only [posN, negN]; push_cast; exact div_sub_split6 _ _ _ _ _ (0 : ℝ)
    rw [hsplit]
    linarith
  have hle : posN ≤ negN := by
    have h1 : (posN : ℝ) < (negN : ℝ) := by
      rcases div_neg_iff.mp hlt with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
    exact_mod_cast h1.le
  exact Nat.sub_eq_zero_of_le hle

/-- Soundness of `cosLoNat`: whenever `0 ≤ cos (u / S)`, `cosLoNat u / S ≤ cos (u / S)`. -/
theorem cosLoNat_le_cos (u : ℕ) (hcos : 0 ≤ Real.cos ((u : ℝ) / (S : ℝ))) :
    ((cosLoNat u : ℕ) : ℝ) / (S : ℝ) ≤ Real.cos ((u : ℝ) / (S : ℝ)) := by
  unfold cosLoNat
  set x : ℝ := (u : ℝ) / (S : ℝ)
  obtain ⟨⟨_, h2h⟩, ⟨h4l, _⟩, ⟨_, h6h⟩, ⟨h8l, _⟩, ⟨_, h10h⟩, _⟩ := mulLo_pow_bounds u
  apply nat_sub_div_le _ _ _ hcos
  have htay := cos_ge_taylor10 x
  have d4' := nat_floor_div_S_le _ 24 (by norm_num) h4l
  have d8' := nat_floor_div_S_le _ 40320 (by norm_num) h8l
  have d2' := le_nat_ceil_div_S _ 2 (by norm_num) h2h
  have d6' := le_nat_ceil_div_S _ 720 (by norm_num) h6h
  have d10' := le_nat_ceil_div_S _ 3628800 (by norm_num) h10h
  push_cast at d4' d8' d2' d6' d10' ⊢
  rw [div_sub_split6 _ _ _ _ _ (0 : ℝ)]
  linarith

/-- Soundness of `cosHiNat`: whenever `0 ≤ cos (u / S)`, `cos (u / S) ≤ cosHiNat u / S`. -/
theorem cos_le_cosHiNat (u : ℕ) (hcos : 0 ≤ Real.cos ((u : ℝ) / (S : ℝ))) :
    Real.cos ((u : ℝ) / (S : ℝ)) ≤ ((cosHiNat u : ℕ) : ℝ) / (S : ℝ) := by
  unfold cosHiNat
  have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  set x : ℝ := (u : ℝ) / (S : ℝ)
  obtain ⟨⟨h2l, _⟩, ⟨_, h4h⟩, ⟨h6l, _⟩, ⟨_, h8h⟩, ⟨h10l, _⟩, h12h⟩ := mulLo_pow_bounds u
  rw [le_div_iff₀ hS, Nat.cast_min, le_min_iff]
  constructor
  · nlinarith [Real.cos_le_one x]
  · rw [← le_div_iff₀ hS]
    have htay := cos_le_taylor12 x
    have d2' := nat_floor_div_S_le _ 2 (by norm_num) h2l
    have d6' := nat_floor_div_S_le _ 720 (by norm_num) h6l
    have d10' := nat_floor_div_S_le _ 3628800 (by norm_num) h10l
    have d4' := le_nat_ceil_div_S _ 24 (by norm_num) h4h
    have d8' := le_nat_ceil_div_S _ 40320 (by norm_num) h8h
    have d12' := le_nat_ceil_div_S _ 479001600 (by norm_num) h12h
    push_cast at d2' d6' d10' d4' d8' d12'
    set posN : ℕ := S + (mulHi (mulHi u u) (mulHi u u) + 23) / 24 +
      (mulHi (mulHi (mulHi u u) (mulHi u u)) (mulHi (mulHi u u) (mulHi u u)) + 40319) / 40320 +
      (mulHi (mulHi (mulHi (mulHi u u) (mulHi u u)) (mulHi (mulHi u u) (mulHi u u))) (mulHi (mulHi u u) (mulHi u u)) + 479001599) / 479001600
    set negN : ℕ := mulLo u u / 2 +
      mulLo (mulLo (mulLo u u) (mulLo u u)) (mulLo u u) / 720 +
      mulLo (mulLo (mulLo (mulLo u u) (mulLo u u)) (mulLo (mulLo u u) (mulLo u u))) (mulLo u u) / 3628800
    have hineq : Real.cos x ≤ ((posN : ℝ) - (negN : ℝ)) / (S : ℝ) := by
      have hsplit : ((posN : ℝ) - (negN : ℝ)) / (S : ℝ) =
          1 + (((mulHi (mulHi u u) (mulHi u u) + 23) / 24 : ℕ) : ℝ) / S +
              (((mulHi (mulHi (mulHi u u) (mulHi u u)) (mulHi (mulHi u u) (mulHi u u)) + 40319) / 40320 : ℕ) : ℝ) / S +
              (((mulHi (mulHi (mulHi (mulHi u u) (mulHi u u)) (mulHi (mulHi u u) (mulHi u u))) (mulHi (mulHi u u) (mulHi u u)) + 479001599) / 479001600 : ℕ) : ℝ) / S -
            ((mulLo u u / 2 : ℕ) : ℝ) / S -
            ((mulLo (mulLo (mulLo u u) (mulLo u u)) (mulLo u u) / 720 : ℕ) : ℝ) / S -
            ((mulLo (mulLo (mulLo (mulLo u u) (mulLo u u)) (mulLo (mulLo u u) (mulLo u u))) (mulLo u u) / 3628800 : ℕ) : ℝ) / S := by
        dsimp only [posN, negN]; push_cast; exact div_sub_split7 _ _ _ _ _ _
      rw [hsplit]
      linarith
    have hge : negN ≤ posN := by
      have hpos : 0 ≤ ((posN : ℝ) - (negN : ℝ)) / (S : ℝ) := le_trans hcos hineq
      have h1 : (0 : ℝ) ≤ (posN : ℝ) - (negN : ℝ) := by
        rcases div_nonneg_iff.mp hpos with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
      exact_mod_cast (sub_nonneg.mp h1)
    exact le_nat_sub_div posN negN _ hineq hge

/-- Pure-`Nat` outward-rounded upper bound for `|polyP c| / 378` given `c_lo / S ≤ c ≤ c_hi / S`. -/
def polyPBoundNat (c_lo c_hi : ℕ) : ℕ :=
  let c2_lo := mulLo c_lo c_lo
  let c3_lo := mulLo c2_lo c_lo
  let c5_lo := mulLo c3_lo c2_lo
  let c7_lo := mulLo c5_lo c2_lo
  let c2_hi := mulHi c_hi c_hi
  let c3_hi := mulHi c2_hi c_hi
  let c5_hi := mulHi c3_hi c2_hi
  let c7_hi := mulHi c5_hi c2_hi
  let pos_hi := 5376 * c7_hi + 3200 * c3_hi
  let neg_lo := 7888 * c5_lo + 310 * c_lo
  let p_hi := pos_hi - neg_lo
  let neg_hi := 7888 * c5_hi + 310 * c_hi
  let pos_lo := 5376 * c7_lo + 3200 * c3_lo
  let np_hi := neg_hi - pos_lo
  (max p_hi np_hi + 377) / 378

/-- Pure-`Nat` outward-rounded upper bound for `‖F1 ((2*k + 1) / (2*M))‖` (for `2*k + 1 ≤ M`). -/
def F1MidHiNat (M k : ℕ) : ℕ :=
  let denom := 2 * M
  let num := 2 * k + 1
  let x_lo := (num * 3141592 * 100) / denom
  let x_hi := (num * 3141593 * 100 + denom - 1) / denom
  polyPBoundNat (cosLoNat x_hi) (cosHiNat x_lo)

private lemma polyPBoundNat_sound (c : ℝ) (c_lo c_hi : ℕ) (hc_nonneg : 0 ≤ c)
    (hc_ge_lo : ((c_lo : ℕ) : ℝ) / S ≤ c) (hc_le_hi : c ≤ ((c_hi : ℕ) : ℝ) / S) :
    |polyP c| / 378 ≤ ((polyPBoundNat c_lo c_hi : ℕ) : ℝ) / (S : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  unfold polyPBoundNat
  dsimp only
  set c2_lo := mulLo c_lo c_lo
  set c3_lo := mulLo c2_lo c_lo
  set c5_lo := mulLo c3_lo c2_lo
  set c7_lo := mulLo c5_lo c2_lo
  set c2_hi := mulHi c_hi c_hi
  set c3_hi := mulHi c2_hi c_hi
  set c5_hi := mulHi c3_hi c2_hi
  set c7_hi := mulHi c5_hi c2_hi
  have hc2l : (c2_lo : ℝ) / S ≤ c ^ 2 := by
    calc (c2_lo : ℝ) / S ≤ ((c_lo : ℝ) / S) * ((c_lo : ℝ) / S) := mulLo_le c_lo c_lo
      _ ≤ c * c := mul_le_mul hc_ge_lo hc_ge_lo (by positivity) hc_nonneg
      _ = c ^ 2 := by ring
  have hc3l : (c3_lo : ℝ) / S ≤ c ^ 3 := by
    calc (c3_lo : ℝ) / S ≤ ((c2_lo : ℝ) / S) * ((c_lo : ℝ) / S) := mulLo_le c2_lo c_lo
      _ ≤ c ^ 2 * c := mul_le_mul hc2l hc_ge_lo (by positivity) (by positivity)
      _ = c ^ 3 := by ring
  have hc5l : (c5_lo : ℝ) / S ≤ c ^ 5 := by
    calc (c5_lo : ℝ) / S ≤ ((c3_lo : ℝ) / S) * ((c2_lo : ℝ) / S) := mulLo_le c3_lo c2_lo
      _ ≤ c ^ 3 * c ^ 2 := mul_le_mul hc3l hc2l (by positivity) (by positivity)
      _ = c ^ 5 := by ring
  have hc7l : (c7_lo : ℝ) / S ≤ c ^ 7 := by
    calc (c7_lo : ℝ) / S ≤ ((c5_lo : ℝ) / S) * ((c2_lo : ℝ) / S) := mulLo_le c5_lo c2_lo
      _ ≤ c ^ 5 * c ^ 2 := mul_le_mul hc5l hc2l (by positivity) (by positivity)
      _ = c ^ 7 := by ring
  have hc2h : c ^ 2 ≤ (c2_hi : ℝ) / S := by
    calc c ^ 2 = c * c := by ring
      _ ≤ ((c_hi : ℝ) / S) * ((c_hi : ℝ) / S) := mul_le_mul hc_le_hi hc_le_hi hc_nonneg (by positivity)
      _ ≤ (c2_hi : ℝ) / S := le_mulHi c_hi c_hi
  have hc3h : c ^ 3 ≤ (c3_hi : ℝ) / S := by
    calc c ^ 3 = c ^ 2 * c := by ring
      _ ≤ ((c2_hi : ℝ) / S) * ((c_hi : ℝ) / S) := mul_le_mul hc2h hc_le_hi hc_nonneg (by positivity)
      _ ≤ (c3_hi : ℝ) / S := le_mulHi c2_hi c_hi
  have hc5h : c ^ 5 ≤ (c5_hi : ℝ) / S := by
    calc c ^ 5 = c ^ 3 * c ^ 2 := by ring
      _ ≤ ((c3_hi : ℝ) / S) * ((c2_hi : ℝ) / S) := mul_le_mul hc3h hc2h (by positivity) (by positivity)
      _ ≤ (c5_hi : ℝ) / S := le_mulHi c3_hi c2_hi
  have hc7h : c ^ 7 ≤ (c7_hi : ℝ) / S := by
    calc c ^ 7 = c ^ 5 * c ^ 2 := by ring
      _ ≤ ((c5_hi : ℝ) / S) * ((c2_hi : ℝ) / S) := mul_le_mul hc5h hc2h (by positivity) (by positivity)
      _ ≤ (c7_hi : ℝ) / S := le_mulHi c5_hi c2_hi
  set pos_hi := 5376 * c7_hi + 3200 * c3_hi
  set neg_lo := 7888 * c5_lo + 310 * c_lo
  set neg_hi := 7888 * c5_hi + 310 * c_hi
  set pos_lo := 5376 * c7_lo + 3200 * c3_lo
  have habs_P : |polyP c| ≤ ((max (pos_hi - neg_lo) (neg_hi - pos_lo) : ℕ) : ℝ) / S := by
    rw [abs_le]
    constructor
    · have h1 : -polyP c ≤ ((neg_hi : ℝ) - (pos_lo : ℝ)) / S := by
        unfold polyP; dsimp only [neg_hi, pos_lo]; push_cast
        have : ((7888 * (c5_hi : ℝ) + 310 * (c_hi : ℝ)) - (5376 * (c7_lo : ℝ) + 3200 * (c3_lo : ℝ))) / S =
            7888 * ((c5_hi : ℝ) / S) + 310 * ((c_hi : ℝ) / S) - 5376 * ((c7_lo : ℝ) / S) - 3200 * ((c3_lo : ℝ) / S) := by ring
        rw [this]; linarith
      have h2 : -polyP c ≤ ((neg_hi - pos_lo : ℕ) : ℝ) / S := by
        by_cases hle : pos_lo ≤ neg_hi
        · rw [Nat.cast_sub hle]; exact h1
        · have hneg : ((neg_hi : ℝ) - (pos_lo : ℝ)) / S ≤ 0 := by
            have : (neg_hi : ℝ) ≤ (pos_lo : ℝ) := by exact_mod_cast (le_of_not_ge hle)
            exact div_nonpos_of_nonpos_of_nonneg (by linarith) hS.le
          exact le_trans (le_trans h1 hneg) (by positivity)
      have h3 : ((neg_hi - pos_lo : ℕ) : ℝ) / S ≤ ((max (pos_hi - neg_lo) (neg_hi - pos_lo) : ℕ) : ℝ) / S :=
        div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) hS.le
      linarith
    · have h1 : polyP c ≤ ((pos_hi : ℝ) - (neg_lo : ℝ)) / S := by
        unfold polyP; dsimp only [pos_hi, neg_lo]; push_cast
        have : ((5376 * (c7_hi : ℝ) + 3200 * (c3_hi : ℝ)) - (7888 * (c5_lo : ℝ) + 310 * (c_lo : ℝ))) / S =
            5376 * ((c7_hi : ℝ) / S) + 3200 * ((c3_hi : ℝ) / S) - 7888 * ((c5_lo : ℝ) / S) - 310 * ((c_lo : ℝ) / S) := by ring
        rw [this]; linarith
      have h2 : polyP c ≤ ((pos_hi - neg_lo : ℕ) : ℝ) / S := by
        by_cases hle : neg_lo ≤ pos_hi
        · rw [Nat.cast_sub hle]; exact h1
        · have hneg : ((pos_hi : ℝ) - (neg_lo : ℝ)) / S ≤ 0 := by
            have : (pos_hi : ℝ) ≤ (neg_lo : ℝ) := by exact_mod_cast (le_of_not_ge hle)
            exact div_nonpos_of_nonpos_of_nonneg (by linarith) hS.le
          exact le_trans (le_trans h1 hneg) (by positivity)
      have h3 : ((pos_hi - neg_lo : ℕ) : ℝ) / S ≤ ((max (pos_hi - neg_lo) (neg_hi - pos_lo) : ℕ) : ℝ) / S :=
        div_le_div_of_nonneg_right (by exact_mod_cast le_max_left _ _) hS.le
      linarith
  set M := max (pos_hi - neg_lo) (neg_hi - pos_lo)
  have hd378 := real_div_le_nat_ceil_div M 378 (by norm_num)
  have h377 : M + 378 - 1 = M + 377 := by omega
  rw [h377] at hd378
  calc |polyP c| / 378
      ≤ ((M : ℝ) / S) / 378 := div_le_div_of_nonneg_right habs_P (by norm_num)
    _ = ((M : ℝ) / 378) / S := by ring
    _ ≤ (((M + 377) / 378 : ℕ) : ℝ) / S := div_le_div_of_nonneg_right hd378 hS.le

/-- Soundness of `F1MidHiNat`: for `0 < M` and `2*k + 1 ≤ M`,
`‖F1 ((2*k + 1) / (2*M))‖ ≤ F1MidHiNat M k / S`. -/
theorem norm_F1_mid_le (M k : ℕ) (hM : 0 < M) (hk : 2 * k + 1 ≤ M) :
    ‖F1 (((2 * k + 1 : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ))‖ ≤ ((F1MidHiNat M k : ℕ) : ℝ) / (S : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  set t : ℝ := ((2 * k + 1 : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ)
  have ht_nonneg : 0 ≤ t := by positivity
  have ht_le_half : t ≤ 1 / 2 := by
    dsimp only [t]; push_cast
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hk' : (2 * (k : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast hk
    linarith
  set denom := 2 * M
  set num := 2 * k + 1
  set x_lo := (num * 3141592 * 100) / denom
  set x_hi := (num * 3141593 * 100 + denom - 1) / denom
  have hdenom_pos : 0 < denom := by omega
  have hx_lo_le : (x_lo : ℝ) / S ≤ Real.pi * t := by
    have h1 := nat_div_le_real_div (num * 3141592 * 100) denom hdenom_pos
    have hpi : (3141592 / 1000000 : ℝ) ≤ Real.pi := pi_mem_Icc_rat.1
    calc (x_lo : ℝ) / S
        ≤ (((num * 3141592 * 100 : ℕ) : ℝ) / (denom : ℝ)) / S := div_le_div_of_nonneg_right h1 hS.le
      _ = (3141592 / 1000000 : ℝ) * t := by
          dsimp only [t, num, denom, S]; push_cast; ring
      _ ≤ Real.pi * t := mul_le_mul_of_nonneg_right hpi ht_nonneg
  have hx_hi_ge : Real.pi * t ≤ (x_hi : ℝ) / S := by
    have h1 := real_div_le_nat_ceil_div (num * 3141593 * 100) denom hdenom_pos
    have hpi : Real.pi ≤ (3141593 / 1000000 : ℝ) := pi_mem_Icc_rat.2
    calc Real.pi * t
        ≤ (3141593 / 1000000 : ℝ) * t := mul_le_mul_of_nonneg_right hpi ht_nonneg
      _ = (((num * 3141593 * 100 : ℕ) : ℝ) / (denom : ℝ)) / S := by
          dsimp only [t, num, denom, S]; push_cast; ring
      _ ≤ (x_hi : ℝ) / S := div_le_div_of_nonneg_right h1 hS.le
  have hx_hi_le_pi : (x_hi : ℝ) / S ≤ Real.pi := by
    have hx_hi_nat : x_hi ≤ 157079651 := by
      dsimp only [x_hi]
      rw [Nat.div_le_iff_le_mul_add_pred hdenom_pos]
      dsimp only [num, denom]
      omega
    have h1 : (x_hi : ℝ) / S ≤ 157079651 / 100000000 := by
      dsimp only [S]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hx_hi_nat) (by norm_num)
    linarith [pi_mem_Icc_rat.1]
  have hx_lo_le_half_pi : (x_lo : ℝ) / S ≤ Real.pi / 2 := by
    linarith [mul_le_mul_of_nonneg_left ht_le_half Real.pi_pos.le]
  set c : ℝ := Real.cos (Real.pi * t)
  have hc_nonneg : 0 ≤ c := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · linarith [Real.pi_pos, mul_nonneg Real.pi_pos.le ht_nonneg]
    · linarith [mul_le_mul_of_nonneg_left ht_le_half Real.pi_pos.le]
  have hcos_xlo_nn : 0 ≤ Real.cos ((x_lo : ℝ) / S) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, div_nonneg (Nat.cast_nonneg x_lo) hS.le], hx_lo_le_half_pi⟩
  have hc_le_hi : c ≤ ((cosHiNat x_lo : ℕ) : ℝ) / S := by
    have hanti : Real.cos (Real.pi * t) ≤ Real.cos ((x_lo : ℝ) / S) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) hx_lo_le
    exact le_trans hanti (cos_le_cosHiNat x_lo hcos_xlo_nn)
  have hc_ge_lo : ((cosLoNat x_hi : ℕ) : ℝ) / S ≤ c := by
    have hanti : Real.cos ((x_hi : ℝ) / S) ≤ Real.cos (Real.pi * t) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hx_hi_le_pi hx_hi_ge
    by_cases hcx : 0 ≤ Real.cos ((x_hi : ℝ) / S)
    · exact le_trans (cosLoNat_le_cos x_hi hcx) hanti
    · push Not at hcx
      rw [cosLoNat_eq_zero_of_cos_neg x_hi hcx, Nat.cast_zero, zero_div]
      exact hc_nonneg
  rw [norm_F1_eq_abs_polyP]
  exact polyPBoundNat_sound c (cosLoNat x_hi) (cosHiNat x_lo) hc_nonneg hc_ge_lo hc_le_hi

/-- Symmetric interval upper bound for `‖F1 θ‖` at `J = 2` (`M = 729`). -/
def G1Nat (k : ℕ) : ℕ :=
  let k' := if k ≤ 364 then k else 728 - k
  min S (F1MidHiNat 729 k' + 1017196)

/-- Symmetric interval upper bound for `‖F1 θ‖` at `J = 4` (`M = 59049`). -/
def G4Nat (k : ℕ) : ℕ :=
  let k' := if k ≤ 29524 then k else 59048 - k
  min S (F1MidHiNat 59049 k' + 12558)

private lemma mid_symm_eq (M k : ℕ) (hM : 0 < M) (hlt : k < M) :
    1 - ((2 * (M - 1 - k) + 1 : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ) =
      ((2 * k + 1 : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ) := by
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hsum : (2 * (M - 1 - k) + 1) + (2 * k + 1) = 2 * M := by omega
  have hcast : ((2 * (M - 1 - k) + 1 : ℕ) : ℝ) + ((2 * k + 1 : ℕ) : ℝ) = ((2 * M : ℕ) : ℝ) := by
    exact_mod_cast hsum
  have h2M_ne : ((2 * M : ℕ) : ℝ) ≠ 0 := by push_cast; positivity
  rw [sub_eq_iff_eq_add, ← add_div, add_comm, hcast, div_self h2M_ne]

private lemma G_interval_sound (M lipNat : ℕ) (hM : 0 < M) (hOdd : M % 2 = 1)
    (hlip : (121342 / 10000 : ℝ) * (11 / (18 * (M : ℝ))) ≤ (lipNat : ℝ) / (S : ℝ))
    (k : Fin M) {θ : ℝ}
    (hθ : |θ - ((2 * (k : ℕ) + 1 : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ)| ≤ 11 / (18 * (M : ℝ))) :
    let k' := if (k : ℕ) ≤ M / 2 then (k : ℕ) else M - 1 - (k : ℕ)
    ‖F1 θ‖ ≤ ((min S (F1MidHiNat M k' + lipNat) : ℕ) : ℝ) / (S : ℝ) := by
  intro k'
  have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  have hlt : (k : ℕ) < M := k.isLt
  have hk' : 2 * k' + 1 ≤ M := by dsimp only [k']; split_ifs <;> omega
  have hmid_eq :
      ‖F1 (((2 * (k : ℕ) + 1 : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ))‖ =
      ‖F1 (((2 * k' + 1 : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ))‖ := by
    dsimp only [k']
    split_ifs with hle
    · rfl
    · rw [← mid_symm_eq M (k : ℕ) hM hlt, norm_F1_one_sub]
  have hmid_le : ‖F1 (((2 * (k : ℕ) + 1 : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ))‖ ≤
      ((F1MidHiNat M k' : ℕ) : ℝ) / (S : ℝ) := by
    rw [hmid_eq]
    exact norm_F1_mid_le M k' hM hk'
  have hlip_step := norm_F1_lip θ (((2 * (k : ℕ) + 1 : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ))
  have hdiff : ‖F1 θ‖ - ‖F1 (((2 * (k : ℕ) + 1 : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ))‖ ≤
      (121342 / 10000 : ℝ) * (11 / (18 * (M : ℝ))) :=
    le_trans (le_trans (le_abs_self _) hlip_step)
      (mul_le_mul_of_nonneg_left hθ (by norm_num))
  have hsum_le : ‖F1 θ‖ ≤ ((F1MidHiNat M k' + lipNat : ℕ) : ℝ) / (S : ℝ) := by
    push_cast; rw [add_div]; linarith
  rw [le_div_iff₀ hS, Nat.cast_min, le_min_iff]
  exact ⟨by nlinarith [norm_F1_le_one θ], (le_div_iff₀ hS).1 hsum_le⟩

/-- Soundness of `G1Nat` on every extended Maynard interval at `J = 2` (`M = 729`). -/
theorem norm_F1_le_G1Nat (k : Fin 729) {θ : ℝ}
    (hθ : |θ - ((2 * (k : ℕ) + 1 : ℕ) : ℝ) / ((2 * 729 : ℕ) : ℝ)| ≤ 11 / (18 * (729 : ℝ))) :
    ‖F1 θ‖ ≤ ((G1Nat k : ℕ) : ℝ) / (S : ℝ) :=
  G_interval_sound 729 1017196 (by norm_num) (by norm_num) (by norm_num [S]) k hθ

/-- Soundness of `G4Nat` on every extended Maynard interval at `J = 4` (`M = 59049`). -/
theorem norm_F1_le_G4Nat (k : Fin 59049) {θ : ℝ}
    (hθ : |θ - ((2 * (k : ℕ) + 1 : ℕ) : ℝ) / ((2 * 59049 : ℕ) : ℝ)| ≤ 11 / (18 * (59049 : ℝ))) :
    ‖F1 θ‖ ≤ ((G4Nat k : ℕ) : ℝ) / (S : ℝ) :=
  G_interval_sound 59049 12558 (by norm_num) (by norm_num) (by norm_num [S]) k hθ

/-! ## Section 3: Kernel-Verified Convex Chord Upper Bound for `x ^ (235 / 154)` -/

/-- Structural binary tree checker over `[lo, lo + 2 ^ d)`. -/
def allTree : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, f => f lo
  | d + 1, lo, f => allTree d lo f && allTree d (lo + 2 ^ d) f

theorem allTree_sound :
    ∀ (d lo : ℕ) (f : ℕ → Bool), allTree d lo f = true →
      ∀ i, lo ≤ i → i < lo + 2 ^ d → f i = true
  | 0, lo, f, h, i, hlo, hhi => by
    have : i = lo := by omega
    subst this; exact h
  | d + 1, lo, f, h, i, hlo, hhi => by
    simp only [allTree, Bool.and_eq_true] at h
    by_cases hmid : i < lo + 2 ^ d
    · exact allTree_sound d lo f h.1 i hlo hmid
    · exact allTree_sound d (lo + 2 ^ d) f h.2 i (by omega) (by rw [pow_succ] at hhi; omega)

/-- Balanced binary tree of `ℕ` for `O(log n)` kernel lookup. -/
inductive BinTree where
  | leaf : ℕ → BinTree
  | node : BinTree → BinTree → BinTree

/-- Lookup in a `BinTree` of depth `d` at index `i < 2 ^ d`. -/
def BinTree.get : ℕ → BinTree → ℕ → ℕ
  | 0, BinTree.leaf v, _ => v
  | d + 1, BinTree.node l r, i =>
    if i < 2 ^ d then l.get d i else r.get d (i - 2 ^ d)
  | _, BinTree.leaf v, _ => v
  | 0, BinTree.node l _, _ => l.get 0 0

private def powSub0 : BinTree :=
  BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf 0) (BinTree.leaf 21919)) (BinTree.node (BinTree.leaf 63121) (BinTree.leaf 117188))) (BinTree.node (BinTree.node (BinTree.leaf 181775) (BinTree.leaf 255515)) (BinTree.node (BinTree.leaf 337478) (BinTree.leaf 426977)))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf 523478) (BinTree.leaf 626550)) (BinTree.node (BinTree.leaf 735835) (BinTree.leaf 851029))) (BinTree.node (BinTree.node (BinTree.leaf 971871) (BinTree.leaf 1098132)) (BinTree.node (BinTree.leaf 1229611) (BinTree.leaf 1366126))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf 1507516) (BinTree.leaf 1653633)) (BinTree.node (BinTree.leaf 1804343) (BinTree.leaf 1959525))) (BinTree.node (BinTree.node (BinTree.leaf 2119063) (BinTree.leaf 2282854)) (BinTree.node (BinTree.leaf 2450801) (BinTree.leaf 2622812)))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf 2798804) (BinTree.leaf 2978695)) (BinTree.node (BinTree.leaf 3162412) (BinTree.leaf 3349884))) (BinTree.node (BinTree.node (BinTree.leaf 3541045) (BinTree.leaf 3735831)) (BinTree.node (BinTree.leaf 3934183) (BinTree.leaf 4136043)))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf 4341359) (BinTree.leaf 4550077)) (BinTree.node (BinTree.leaf 4762148) (BinTree.leaf 4977527))) (BinTree.node (BinTree.node (BinTree.leaf 5196167) (BinTree.leaf 5418025)) (BinTree.node (BinTree.leaf 5643059) (BinTree.leaf 5871231)))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf 6102500) (BinTree.leaf 6336831)) (BinTree.node (BinTree.leaf 6574188) (BinTree.leaf 6814536))) (BinTree.node (BinTree.node (BinTree.leaf 7057842) (BinTree.leaf 7304075)) (BinTree.node (BinTree.leaf 7553202) (BinTree.leaf 7805195))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf 8060024) (BinTree.leaf 8317660)) (BinTree.node (BinTree.leaf 8578077) (BinTree.leaf 8841248))) (BinTree.node (BinTree.node (BinTree.leaf 9107148) (BinTree.leaf 9375751)) (BinTree.node (BinTree.leaf 9647032) (BinTree.leaf 9920969)))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf 10197539) (BinTree.leaf 10476718)) (BinTree.node (BinTree.leaf 10758486) (BinTree.leaf 11042821))) (BinTree.node (BinTree.node (BinTree.leaf 11329702) (BinTree.leaf 11619108)) (BinTree.node (BinTree.leaf 11911022) (BinTree.leaf 12205422))))))

private def powSub1 : BinTree :=
  BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf 12502290) (BinTree.leaf 12801609)) (BinTree.node (BinTree.leaf 13103359) (BinTree.leaf 13407523))) (BinTree.node (BinTree.node (BinTree.leaf 13714085) (BinTree.leaf 14023028)) (BinTree.node (BinTree.leaf 14334334) (BinTree.leaf 14647989)))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf 14963976) (BinTree.leaf 15282279)) (BinTree.node (BinTree.leaf 15602885) (BinTree.leaf 15925777))) (BinTree.node (BinTree.node (BinTree.leaf 16250942) (BinTree.leaf 16578365)) (BinTree.node (BinTree.leaf 16908032) (BinTree.leaf 17239930))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf 17574045) (BinTree.leaf 17910364)) (BinTree.node (BinTree.leaf 18248874) (BinTree.leaf 18589562))) (BinTree.node (BinTree.node (BinTree.leaf 18932417) (BinTree.leaf 19277424)) (BinTree.node (BinTree.leaf 19624574) (BinTree.leaf 19973853)))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf 20325250) (BinTree.leaf 20678754)) (BinTree.node (BinTree.leaf 21034353) (BinTree.leaf 21392036))) (BinTree.node (BinTree.node (BinTree.leaf 21751793) (BinTree.leaf 22113612)) (BinTree.node (BinTree.leaf 22477484) (BinTree.leaf 22843397)))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf 23211342) (BinTree.leaf 23581309)) (BinTree.node (BinTree.leaf 23953287) (BinTree.leaf 24327266))) (BinTree.node (BinTree.node (BinTree.leaf 24703239) (BinTree.leaf 25081193)) (BinTree.node (BinTree.leaf 25461122) (BinTree.leaf 25843014)))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf 26226862) (BinTree.leaf 26612655)) (BinTree.node (BinTree.leaf 27000387) (BinTree.leaf 27390047))) (BinTree.node (BinTree.node (BinTree.leaf 27781627) (BinTree.leaf 28175119)) (BinTree.node (BinTree.leaf 28570514) (BinTree.leaf 28967804))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf 29366982) (BinTree.leaf 29768038)) (BinTree.node (BinTree.leaf 30170966) (BinTree.leaf 30575757))) (BinTree.node (BinTree.node (BinTree.leaf 30982404) (BinTree.leaf 31390898)) (BinTree.node (BinTree.leaf 31801234) (BinTree.leaf 32213402)))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf 32627396) (BinTree.leaf 33043209)) (BinTree.node (BinTree.leaf 33460833) (BinTree.leaf 33880262))) (BinTree.node (BinTree.node (BinTree.leaf 34301488) (BinTree.leaf 34724504)) (BinTree.node (BinTree.leaf 35149304) (BinTree.leaf 35575882))))))

private def powSub2 : BinTree :=
  BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf 36004229) (BinTree.leaf 36434341)) (BinTree.node (BinTree.leaf 36866209) (BinTree.leaf 37299829))) (BinTree.node (BinTree.node (BinTree.leaf 37735193) (BinTree.leaf 38172295)) (BinTree.node (BinTree.leaf 38611130) (BinTree.leaf 39051690)))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf 39493970) (BinTree.leaf 39937964)) (BinTree.node (BinTree.leaf 40383666) (BinTree.leaf 40831070))) (BinTree.node (BinTree.node (BinTree.leaf 41280170) (BinTree.leaf 41730960)) (BinTree.node (BinTree.leaf 42183435) (BinTree.leaf 42637590))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf 43093418) (BinTree.leaf 43550913)) (BinTree.node (BinTree.leaf 44010072) (BinTree.leaf 44470887))) (BinTree.node (BinTree.node (BinTree.leaf 44933355) (BinTree.leaf 45397468)) (BinTree.node (BinTree.leaf 45863223) (BinTree.leaf 46330614)))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf 46799636) (BinTree.leaf 47270284)) (BinTree.node (BinTree.leaf 47742553) (BinTree.leaf 48216437))) (BinTree.node (BinTree.node (BinTree.leaf 48691932) (BinTree.leaf 49169033)) (BinTree.node (BinTree.leaf 49647735) (BinTree.leaf 50128034)))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf 50609923) (BinTree.leaf 51093400)) (BinTree.node (BinTree.leaf 51578458) (BinTree.leaf 52065094))) (BinTree.node (BinTree.node (BinTree.leaf 52553303) (BinTree.leaf 53043080)) (BinTree.node (BinTree.leaf 53534421) (BinTree.leaf 54027321)))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf 54521777) (BinTree.leaf 55017782)) (BinTree.node (BinTree.leaf 55515334) (BinTree.leaf 56014427))) (BinTree.node (BinTree.node (BinTree.leaf 56515058) (BinTree.leaf 57017222)) (BinTree.node (BinTree.leaf 57520916) (BinTree.leaf 58026134))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf 58532873) (BinTree.leaf 59041129)) (BinTree.node (BinTree.leaf 59550897) (BinTree.leaf 60062173))) (BinTree.node (BinTree.node (BinTree.leaf 60574955) (BinTree.leaf 61089237)) (BinTree.node (BinTree.leaf 61605015) (BinTree.leaf 62122287)))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf 62641047) (BinTree.leaf 63161292)) (BinTree.node (BinTree.leaf 63683018) (BinTree.leaf 64206222))) (BinTree.node (BinTree.node (BinTree.leaf 64730900) (BinTree.leaf 65257047)) (BinTree.node (BinTree.leaf 65784661) (BinTree.leaf 66313737))))))

private def powSub3 : BinTree :=
  BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf 66844273) (BinTree.leaf 67376264)) (BinTree.node (BinTree.leaf 67909706) (BinTree.leaf 68444597))) (BinTree.node (BinTree.node (BinTree.leaf 68980932) (BinTree.leaf 69518709)) (BinTree.node (BinTree.leaf 70057923) (BinTree.leaf 70598572)))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf 71140652) (BinTree.leaf 71684159)) (BinTree.node (BinTree.leaf 72229090) (BinTree.leaf 72775442))) (BinTree.node (BinTree.node (BinTree.leaf 73323212) (BinTree.leaf 73872395)) (BinTree.node (BinTree.leaf 74422990) (BinTree.leaf 74974992))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf 75528398) (BinTree.leaf 76083206)) (BinTree.node (BinTree.leaf 76639411) (BinTree.leaf 77197012))) (BinTree.node (BinTree.node (BinTree.leaf 77756004) (BinTree.leaf 78316385)) (BinTree.node (BinTree.leaf 78878151) (BinTree.leaf 79441300)))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf 80005828) (BinTree.leaf 80571732)) (BinTree.node (BinTree.leaf 81139010) (BinTree.leaf 81707658))) (BinTree.node (BinTree.node (BinTree.leaf 82277673) (BinTree.leaf 82849053)) (BinTree.node (BinTree.leaf 83421795) (BinTree.leaf 83995895)))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf 84571350) (BinTree.leaf 85148159)) (BinTree.node (BinTree.leaf 85726317) (BinTree.leaf 86305823))) (BinTree.node (BinTree.node (BinTree.leaf 86886672) (BinTree.leaf 87468864)) (BinTree.node (BinTree.leaf 88052394) (BinTree.leaf 88637260)))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf 89223459) (BinTree.leaf 89810989)) (BinTree.node (BinTree.leaf 90399847) (BinTree.leaf 90990029))) (BinTree.node (BinTree.node (BinTree.leaf 91581534) (BinTree.leaf 92174359)) (BinTree.node (BinTree.leaf 92768501) (BinTree.leaf 93363958))))) (BinTree.node (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf 93960726) (BinTree.leaf 94558804)) (BinTree.node (BinTree.leaf 95158188) (BinTree.leaf 95758877))) (BinTree.node (BinTree.node (BinTree.leaf 96360867) (BinTree.leaf 96964156)) (BinTree.node (BinTree.leaf 97568742) (BinTree.leaf 98174622)))) (BinTree.node (BinTree.node (BinTree.node (BinTree.leaf 98781793) (BinTree.leaf 99390253)) (BinTree.node (BinTree.leaf 100000000) (BinTree.leaf 100000000))) (BinTree.node (BinTree.node (BinTree.leaf 100000000) (BinTree.leaf 100000000)) (BinTree.node (BinTree.leaf 100000000) (BinTree.leaf 100000000))))))

private def powTree : BinTree :=
  BinTree.node (BinTree.node powSub0 powSub1) (BinTree.node powSub2 powSub3)

private def powTableEntry (i : ℕ) : ℕ := powTree.get 8 i

private def checkPowEntry (i : ℕ) : Bool :=
  if i ≤ 250 then
    decide (i ^ 235 * S ^ 154 ≤ (powTableEntry i) ^ 154 * 250 ^ 235)
  else true

private theorem powTable_verified : allTree 8 0 checkPowEntry = true := by decide

private lemma powTable_sound (i : ℕ) (hi : i ≤ 250) :
    ((i : ℝ) / 250) ^ (235 / 154 : ℝ) ≤ ((powTableEntry i : ℕ) : ℝ) / (S : ℝ) := by
  have hchk := allTree_sound 8 0 checkPowEntry powTable_verified i (Nat.zero_le _) (by omega)
  simp only [checkPowEntry, hi, ↓reduceIte, decide_eq_true_eq] at hchk
  have hreal : (i : ℝ) ^ 235 * (S : ℝ) ^ 154 ≤ ((powTableEntry i : ℕ) : ℝ) ^ 154 * (250 : ℝ) ^ 235 := by
    exact_mod_cast hchk
  have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  have hdiv : ((i : ℝ) / 250) ^ 235 ≤ (((powTableEntry i : ℕ) : ℝ) / (S : ℝ)) ^ 154 := by
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact hreal
  have hrhs_nn : 0 ≤ ((powTableEntry i : ℕ) : ℝ) / (S : ℝ) := by positivity
  have hlhs_nn : 0 ≤ (i : ℝ) / 250 := by positivity
  have h1 := Real.rpow_le_rpow (by positivity) hdiv (by norm_num : (0 : ℝ) ≤ 1 / 154)
  rw [← Real.rpow_natCast ((i : ℝ) / 250) 235, ← Real.rpow_mul hlhs_nn,
      ← Real.rpow_natCast (((powTableEntry i : ℕ) : ℝ) / (S : ℝ)) 154,
      ← Real.rpow_mul hrhs_nn] at h1
  norm_num at h1
  exact h1

/-- Piecewise-linear convex chord upper bound for `(g / S) ^ (235 / 154)` in pure `Nat`. -/
def pow235Ub (g : ℕ) : ℕ :=
  if g ≥ S then S
  else
    let i := g / 400000
    let r := g % 400000
    ((400000 - r) * powTableEntry i + r * powTableEntry (i + 1) + 399999) / 400000

/-- Soundness of `pow235Ub`: for `g ≤ S`, `(g / S) ^ (235 / 154) ≤ pow235Ub g / S`. -/
theorem rpow_235_154_le_pow235Ub (g : ℕ) (hg : g ≤ S) :
    ((g : ℝ) / (S : ℝ)) ^ (235 / 154 : ℝ) ≤ ((pow235Ub g : ℕ) : ℝ) / (S : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  unfold pow235Ub
  split_ifs with hge
  · have hEq : g = S := by omega
    subst hEq
    rw [div_self hS.ne', Real.one_rpow]
  · have hlt : g < S := by omega
    set i := g / 400000
    set r := g % 400000
    have hr_lt : r < 400000 := Nat.mod_lt g (by norm_num)
    have hi_lt : i < 250 := by
      dsimp only [i]
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      dsimp only [S] at hlt; omega
    have hg_eq : g = 400000 * i + r := (Nat.div_add_mod g 400000).symm
    set a : ℝ := (400000 - (r : ℝ)) / 400000
    set b : ℝ := (r : ℝ) / 400000
    have ha_nn : 0 ≤ a := by
      dsimp only [a]; have : (r : ℝ) ≤ 400000 := by exact_mod_cast hr_lt.le
      linarith
    have hb_nn : 0 ≤ b := by positivity
    have hab : a + b = 1 := by dsimp only [a, b]; ring
    have hx_comb : (g : ℝ) / (S : ℝ) = a * ((i : ℝ) / 250) + b * (((i + 1 : ℕ) : ℝ) / 250) := by
      have hg_r : (g : ℝ) = 400000 * (i : ℝ) + (r : ℝ) := by exact_mod_cast hg_eq
      rw [hg_r]; dsimp only [a, b, S]; push_cast; ring
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ (235 / 154 : ℝ)) :=
      convexOn_rpow (by norm_num : (1 : ℝ) ≤ 235 / 154)
    have hcv := hconv.2 (Set.mem_Ici.2 (by positivity : (0 : ℝ) ≤ (i : ℝ) / 250))
      (Set.mem_Ici.2 (by positivity : (0 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) / 250)) ha_nn hb_nn hab
    simp only [smul_eq_mul] at hcv
    rw [← hx_comb] at hcv
    have hy0 := powTable_sound i (by omega)
    have hy1 := powTable_sound (i + 1) (by omega)
    have hlin : ((g : ℝ) / (S : ℝ)) ^ (235 / 154 : ℝ) ≤
        a * (((powTableEntry i : ℕ) : ℝ) / (S : ℝ)) +
        b * (((powTableEntry (i + 1) : ℕ) : ℝ) / (S : ℝ)) :=
      le_trans hcv (add_le_add (mul_le_mul_of_nonneg_left hy0 ha_nn)
        (mul_le_mul_of_nonneg_left hy1 hb_nn))
    have hceil := real_div_le_nat_ceil_div ((400000 - r) * powTableEntry i + r * powTableEntry (i + 1)) 400000 (by norm_num)
    have hr_le : r ≤ 400000 := hr_lt.le
    calc ((g : ℝ) / (S : ℝ)) ^ (235 / 154 : ℝ)
        ≤ a * (((powTableEntry i : ℕ) : ℝ) / (S : ℝ)) +
          b * (((powTableEntry (i + 1) : ℕ) : ℝ) / (S : ℝ)) := hlin
      _ = ((((400000 - r) * powTableEntry i + r * powTableEntry (i + 1) : ℕ) : ℝ) / 400000) / (S : ℝ) := by
          push_cast [Nat.cast_sub hr_le]; dsimp only [a, b]; ring
      _ ≤ ((((400000 - r) * powTableEntry i + r * powTableEntry (i + 1) + 400000 - 1) / 400000 : ℕ) : ℝ) / (S : ℝ) :=
          div_le_div_of_nonneg_right hceil hS.le
      _ = _ := by rfl

/-- Pure-`Nat` upper bound for `‖F1 θ‖ ^ (235 / 154)` on interval `k` at `J = 4`. -/
def G4pNat (k : ℕ) : ℕ := pow235Ub (G4Nat k)

/-- Soundness of `G4pNat` on every extended Maynard interval at `J = 4` (`M = 59049`). -/
theorem norm_F1_rpow_le_G4pNat (k : Fin 59049) {θ : ℝ}
    (hθ : |θ - ((2 * (k : ℕ) + 1 : ℕ) : ℝ) / ((2 * 59049 : ℕ) : ℝ)| ≤ 11 / (18 * (59049 : ℝ))) :
    ‖F1 θ‖ ^ (235 / 154 : ℝ) ≤ ((G4pNat k : ℕ) : ℝ) / (S : ℝ) := by
  have h1 := norm_F1_le_G4Nat k hθ
  have h2 := Real.rpow_le_rpow (norm_nonneg _) h1 (by norm_num : (0 : ℝ) ≤ 235 / 154)
  have hle : G4Nat k ≤ S := Nat.min_le_left _ _
  exact le_trans h2 (rpow_235_154_le_pow235Ub (G4Nat k) hle)

/-! ## Section 4: Maynard Lemma 10.2 Markov Matrix and Collatz–Wielandt Certificates -/

/-- Next state `(j % 9^(J - 1)) * 9 + a` in Maynard's Lemma 10.2 Markov chain on `9 ^ J` states. -/
def nextState (J : ℕ) (hJ : 1 ≤ J) (j : Fin (9 ^ J)) (a : Fin 9) : Fin (9 ^ J) :=
  ⟨((j : ℕ) % 9 ^ (J - 1)) * 9 + (a : ℕ), by
    have hmod : (j : ℕ) % 9 ^ (J - 1) < 9 ^ (J - 1) := Nat.mod_lt _ (by positivity)
    have ha : (a : ℕ) < 9 := a.isLt
    have hpow : 9 ^ (J - 1) * 9 = 9 ^ J := by
      rw [← pow_succ, Nat.sub_add_cancel hJ]
    nlinarith⟩

/-- Interval index `j * 9 + a` in `Fin (9 ^ (J + 1))`. -/
def edgeIdx (J : ℕ) (j : Fin (9 ^ J)) (a : Fin 9) : Fin (9 ^ (J + 1)) :=
  ⟨(j : ℕ) * 9 + (a : ℕ), by
    have hj : (j : ℕ) < 9 ^ J := j.isLt
    have ha : (a : ℕ) < 9 := a.isLt
    rw [pow_succ]; nlinarith⟩

/-- Maynard's Lemma 10.2 Markov matrix on `9 ^ J` states with edge weights `G : Fin (9^(J+1)) → ℝ`. -/
noncomputable def maynardMatrix (J : ℕ) (hJ : 1 ≤ J) (G : Fin (9 ^ (J + 1)) → ℝ) :
    Matrix (Fin (9 ^ J)) (Fin (9 ^ J)) ℝ :=
  fun j k => ∑ a : Fin 9, if nextState J hJ j a = k then G (edgeIdx J j a) else 0

lemma maynardMatrix_nonneg (J : ℕ) (hJ : 1 ≤ J) {G : Fin (9 ^ (J + 1)) → ℝ}
    (hG : ∀ k, 0 ≤ G k) : MatrixNonneg (maynardMatrix J hJ G) := by
  intro j k
  unfold maynardMatrix
  refine Finset.sum_nonneg fun a _ => ?_
  split_ifs
  · exact hG _
  · exact le_rfl

lemma maynardMatrix_mulVec (J : ℕ) (hJ : 1 ≤ J) (G : Fin (9 ^ (J + 1)) → ℝ)
    (v : Fin (9 ^ J) → ℝ) (j : Fin (9 ^ J)) :
    (maynardMatrix J hJ G *ᵥ v) j =
      ∑ a : Fin 9, G (edgeIdx J j a) * v (nextState J hJ j a) := by
  change ∑ k : Fin (9 ^ J),
    (∑ a : Fin 9, if nextState J hJ j a = k then G (edgeIdx J j a) else 0) * v k = _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [ite_mul]

/-- Fast 9-entry row for `O(1)` kernel lookup. -/
structure Row9 where
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  c6 : ℕ
  c7 : ℕ
  c8 : ℕ

def Row9.get (r : Row9) : ℕ → ℕ
  | 0 => r.c0
  | 1 => r.c1
  | 2 => r.c2
  | 3 => r.c3
  | 4 => r.c4
  | 5 => r.c5
  | 6 => r.c6
  | 7 => r.c7
  | _ => r.c8

/-- Fast 81-entry block (`9 × 9`) for `O(1)` kernel lookup. -/
structure Block81 where
  r0 : Row9
  r1 : Row9
  r2 : Row9
  r3 : Row9
  r4 : Row9
  r5 : Row9
  r6 : Row9
  r7 : Row9
  r8 : Row9

def Block81.get (b : Block81) (idx : ℕ) : ℕ :=
  let q := idx / 9
  let r := idx % 9
  match q with
  | 0 => b.r0.get r
  | 1 => b.r1.get r
  | 2 => b.r2.get r
  | 3 => b.r3.get r
  | 4 => b.r4.get r
  | 5 => b.r5.get r
  | 6 => b.r6.get r
  | 7 => b.r7.get r
  | _ => b.r8.get r

/-! ### Certificate 1: Maynard Lemma 10.3 (`p = 1`, `J = 2`, `81` states) -/

private def v1Block : Block81 :=
Block81.mk
  (  Row9.mk 1000000000000 221904332615 155301030694 124057873784 105311261666 92023558341 83809024459 83660714685 211922953607)
  (  Row9.mk 142160260062 9522664035 14872649806 22211940605 27175990698 30982345242 35222030478 43276399055 148206241026)
  (  Row9.mk 122572420370 14484169766 4668717350 7233368864 12266008656 16765510691 21860628567 30344255184 122079872569)
  (  Row9.mk 110834051083 17774079295 7781154954 3500542877 5956217719 10475040242 15796208200 24512889063 112254920997)
  (  Row9.mk 108932235578 20801748696 11644946307 6052960725 3249585236 6052960725 11644946307 20801748696 108932235578)
  (  Row9.mk 112254920997 24512889063 15796208200 10475040242 5956217719 3500542877 7781154954 17774079295 110834051083)
  (  Row9.mk 122079872569 30344255184 21860628567 16765510691 12266008656 7233368864 4668717350 14484169766 122572420370)
  (  Row9.mk 148206241026 43276399055 35222030478 30982345242 27175990698 22211940605 14872649806 9522664035 142160260062)
  (  Row9.mk 211922953607 83660714685 83809024459 92023558341 105311261666 124057873784 155301030694 221904332615 1000000000000)

/-- Certified positive eigenvector `v_1` for `J = 2`, `p = 1` (`81` states). -/
def v1Nat (j : ℕ) : ℕ :=
  let j' := if j ≤ 40 then j else 80 - j
  v1Block.get j'

/-- Real positive test vector `v_1 : Fin 81 → ℝ`. -/
noncomputable def v1Real (j : Fin 81) : ℝ := (v1Nat j : ℝ)

/-- Maynard Lemma 10.3 upper-bound Markov matrix `M_1` (`81 × 81`). -/
noncomputable def M1 : Matrix (Fin 81) (Fin 81) ℝ :=
  maynardMatrix 2 (by norm_num) (fun k => ((G1Nat k : ℕ) : ℝ) / (S : ℝ))

private def checkV1Pos (j : ℕ) : Bool :=
  if j ≤ 40 then decide (0 < v1Nat j) else true

private def checkRow1 (j : ℕ) : Bool :=
  if j ≤ 40 then
    let base := (j % 9) * 9
    let jg := j * 9
    let lhs :=
      G1Nat (jg + 0) * v1Nat (base + 0) + G1Nat (jg + 1) * v1Nat (base + 1) +
      G1Nat (jg + 2) * v1Nat (base + 2) + G1Nat (jg + 3) * v1Nat (base + 3) +
      G1Nat (jg + 4) * v1Nat (base + 4) + G1Nat (jg + 5) * v1Nat (base + 5) +
      G1Nat (jg + 6) * v1Nat (base + 6) + G1Nat (jg + 7) * v1Nat (base + 7) +
      G1Nat (jg + 8) * v1Nat (base + 8)
    decide (lhs ≤ 208000000 * v1Nat j)
  else true

private theorem v1Pos_verified : allTree 6 0 checkV1Pos = true := by decide
private theorem cw1_verified : allTree 6 0 checkRow1 = true := by decide

lemma v1Real_pos : VecPos v1Real := by
  intro j
  unfold v1Real v1Nat
  have hjlt : (j : ℕ) < 81 := j.isLt
  have hj : (if (j : ℕ) ≤ 40 then (j : ℕ) else 80 - (j : ℕ)) ≤ 40 := by split_ifs <;> omega
  set j' := if (j : ℕ) ≤ 40 then (j : ℕ) else 80 - (j : ℕ)
  have h := allTree_sound 6 0 checkV1Pos v1Pos_verified j' (Nat.zero_le _) (by omega)
  simp only [checkV1Pos, hj, ↓reduceIte, decide_eq_true_eq, v1Nat] at h
  exact_mod_cast h

lemma M1_nonneg : MatrixNonneg M1 :=
  maynardMatrix_nonneg 2 (by norm_num) (fun _ => by positivity)

private lemma G1Nat_symm (k : ℕ) (hk : k < 729) : G1Nat (728 - k) = G1Nat k := by
  unfold G1Nat
  have : (if 728 - k ≤ 364 then 728 - k else 728 - (728 - k)) = (if k ≤ 364 then k else 728 - k) := by
    split_ifs <;> omega
  rw [this]

private lemma v1Nat_symm (j : ℕ) (hj : j < 81) : v1Nat (80 - j) = v1Nat j := by
  unfold v1Nat
  have : (if 80 - j ≤ 40 then 80 - j else 80 - (80 - j)) = (if j ≤ 40 then j else 80 - j) := by
    split_ifs <;> omega
  rw [this]

/-- **Maynard Lemma 10.3 Collatz–Wielandt inequality**: `(M1 *ᵥ v1Real) j ≤ (208/100) * v1Real j`. -/
theorem s001_base9_lem10_3_cw (j : Fin 81) :
    (M1 *ᵥ v1Real) j ≤ (208 / 100 : ℝ) * v1Real j := by
  unfold M1
  rw [maynardMatrix_mulVec]
  have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  have hnat :
      ∑ a : Fin 9, G1Nat ((j : ℕ) * 9 + (a : ℕ)) * v1Nat (((j : ℕ) % 9) * 9 + (a : ℕ)) ≤
      208000000 * v1Nat (j : ℕ) := by
    have hsum9 : ∀ m : ℕ,
        ∑ a : Fin 9, G1Nat (m * 9 + (a : ℕ)) * v1Nat ((m % 9) * 9 + (a : ℕ)) =
        G1Nat (m * 9 + 0) * v1Nat ((m % 9) * 9 + 0) + G1Nat (m * 9 + 1) * v1Nat ((m % 9) * 9 + 1) +
        G1Nat (m * 9 + 2) * v1Nat ((m % 9) * 9 + 2) + G1Nat (m * 9 + 3) * v1Nat ((m % 9) * 9 + 3) +
        G1Nat (m * 9 + 4) * v1Nat ((m % 9) * 9 + 4) + G1Nat (m * 9 + 5) * v1Nat ((m % 9) * 9 + 5) +
        G1Nat (m * 9 + 6) * v1Nat ((m % 9) * 9 + 6) + G1Nat (m * 9 + 7) * v1Nat ((m % 9) * 9 + 7) +
        G1Nat (m * 9 + 8) * v1Nat ((m % 9) * 9 + 8) := by
      intro m
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero]
      ring
    by_cases hj : (j : ℕ) ≤ 40
    · rw [hsum9]
      have h := allTree_sound 6 0 checkRow1 cw1_verified (j : ℕ) (Nat.zero_le _) (by omega)
      simp only [checkRow1, hj, ↓reduceIte, decide_eq_true_eq] at h
      exact h
    · set j' := 80 - (j : ℕ)
      have hj' : j' ≤ 40 := by omega
      have h := allTree_sound 6 0 checkRow1 cw1_verified j' (Nat.zero_le _) (by omega)
      simp only [checkRow1, hj', ↓reduceIte, decide_eq_true_eq] at h
      rw [← hsum9 j'] at h
      have hv_eq : v1Nat (j : ℕ) = v1Nat j' := by
        have := v1Nat_symm (j : ℕ) j.isLt; exact this.symm
      rw [hv_eq]
      have hterm : ∀ a : ℕ, a < 9 →
          G1Nat ((j : ℕ) * 9 + a) * v1Nat (((j : ℕ) % 9) * 9 + a) =
          G1Nat (j' * 9 + (8 - a)) * v1Nat ((j' % 9) * 9 + (8 - a)) := by
        intro a ha
        have hj_lt : (j : ℕ) < 81 := j.isLt
        have h1 : (j : ℕ) * 9 + a = 728 - (j' * 9 + (8 - a)) := by omega
        have hmod : ((j : ℕ) % 9) + (j' % 9) = 8 := by omega
        have h2 : ((j : ℕ) % 9) * 9 + a = 80 - ((j' % 9) * 9 + (8 - a)) := by omega
        rw [h1, G1Nat_symm _ (by omega), h2, v1Nat_symm _ (by omega)]
      have hbij :
          ∑ a : Fin 9, G1Nat ((j : ℕ) * 9 + (a : ℕ)) * v1Nat (((j : ℕ) % 9) * 9 + (a : ℕ)) =
          ∑ a : Fin 9, G1Nat (j' * 9 + (a : ℕ)) * v1Nat ((j' % 9) * 9 + (a : ℕ)) := by
        rw [hsum9, hsum9]
        rw [hterm 0 (by omega), hterm 1 (by omega), hterm 2 (by omega), hterm 3 (by omega),
            hterm 4 (by omega), hterm 5 (by omega), hterm 6 (by omega), hterm 7 (by omega),
            hterm 8 (by omega)]
        ring
      rw [hbij]
      exact h
  have hreal :
      (∑ a : Fin 9, ((G1Nat ((j : ℕ) * 9 + (a : ℕ)) : ℝ) / (S : ℝ)) * (v1Nat (((j : ℕ) % 9) * 9 + (a : ℕ)) : ℝ)) ≤
      ((208000000 : ℝ) / (S : ℝ)) * (v1Nat (j : ℕ) : ℝ) := by
    have hcast : ((∑ a : Fin 9, G1Nat ((j : ℕ) * 9 + (a : ℕ)) * v1Nat (((j : ℕ) % 9) * 9 + (a : ℕ)) : ℕ) : ℝ) ≤
        ((208000000 * v1Nat (j : ℕ) : ℕ) : ℝ) := by exact_mod_cast hnat
    have hdiv := div_le_div_of_nonneg_right hcast hS.le
    push_cast at hdiv
    rw [Finset.sum_div] at hdiv
    convert hdiv using 1
    · refine Finset.sum_congr rfl fun a _ => by ring
    · ring
  have hR : (208000000 : ℝ) / (S : ℝ) = 208 / 100 := by norm_num [S]
  rw [hR] at hreal
  exact hreal

private lemma rat_lt_rpow_of_pow_lt {a b : ℝ} {p q : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 < q)
    (h : a ^ q < b ^ p) : a < b ^ ((p : ℝ) / (q : ℝ)) := by
  have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have h1 := Real.rpow_lt_rpow (pow_nonneg ha q) h (inv_pos.mpr hq')
  rw [← Real.rpow_natCast a q, ← Real.rpow_mul ha, mul_inv_cancel₀ hq'.ne', Real.rpow_one,
      ← Real.rpow_natCast b p, ← Real.rpow_mul hb, ← div_eq_mul_inv] at h1
  exact h1

private lemma div_lt_rpow_of_nat_pow_lt (a b c p q : ℕ) (hb : 0 < b) (hq : 0 < q)
    (h : a ^ q < c ^ p * b ^ q) :
    ((a : ℝ) / (b : ℝ)) < (c : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hpow : ((a : ℝ) / (b : ℝ)) ^ q < (c : ℝ) ^ p := by
    rw [div_pow, div_lt_iff₀ (pow_pos hb' q)]
    have hcast : ((a ^ q : ℕ) : ℝ) < ((c ^ p * b ^ q : ℕ) : ℝ) := Nat.cast_lt.mpr h
    simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
  exact rat_lt_rpow_of_pow_lt (by positivity) (by positivity) hq hpow

/-- Strict Maynard Lemma 10.3 threshold inequality: `208 / 100 < 9 ^ (27 / 77)`. -/
theorem s001_base9_lem10_3_threshold : (208 / 100 : ℝ) < (9 : ℝ) ^ (27 / 77 : ℝ) := by
  have h := div_lt_rpow_of_nat_pow_lt 52 25 9 27 77 (by norm_num) (by norm_num) (by norm_num)
  rw [show (208 / 100 : ℝ) = ((52 : ℕ) : ℝ) / ((25 : ℕ) : ℝ) by norm_num]
  simpa only [Nat.cast_ofNat] using h

/-- **Certified Lemma 10.3 eigenvalue bound**: every eigenvalue `μ` of `M1` satisfies `‖μ‖ < 9^(27/77)`. -/
theorem s001_base9_lem10_3_eigenvalue {μ : ℂ} {w : Fin 81 → ℂ} (hw : ∃ i, w i ≠ 0)
    (heig : (M1.map Complex.ofReal) *ᵥ w = μ • w) :
    ‖μ‖ < (9 : ℝ) ^ (27 / 77 : ℝ) :=
  lt_of_le_of_lt (collatz_wielandt_eigenvalue M1_nonneg v1Real_pos s001_base9_lem10_3_cw hw heig)
    s001_base9_lem10_3_threshold

/-- **Certified Lemma 10.3 Gelfand spectral radius bound**: `ρ(M1) < 9^(27/77)`. -/
theorem s001_base9_lem10_3_gelfand :
    (⨅ m : ℕ, (matrixInfNorm (M1 ^ (m + 1))) ^ (((m + 1 : ℕ) : ℝ)⁻¹)) < (9 : ℝ) ^ (27 / 77 : ℝ) :=
  lt_of_le_of_lt
    (collatz_wielandt_gelfand (by norm_num) M1_nonneg v1Real_pos (by norm_num) s001_base9_lem10_3_cw)
    s001_base9_lem10_3_threshold

/-- **Certified Lemma 10.3 power-growth bound**: `‖M1^m‖_∞ ≤ (208/100)^m * (max v1 / min v1)`. -/
theorem s001_base9_lem10_3_power_growth (m : ℕ) :
    matrixInfNorm (M1 ^ m) ≤
      (208 / 100 : ℝ) ^ m * (vecMax (by norm_num) v1Real / vecMin (by norm_num) v1Real) :=
  matrix_pow_infNorm_le (by norm_num) M1_nonneg v1Real_pos (by norm_num) s001_base9_lem10_3_cw m

/-! ### Certificate 2: Maynard Lemma 10.4 (`p = 235 / 154`, `J = 4`, `6561` states) -/

private def v4Blk0 : Block81 :=
Block81.mk
  (  Row9.mk 100000000000000000000 8866017898135942144 5390017419128660992 3851680512147965952 2994271087110138880 2401008978176068096 2020727737741766912 1870845246985734144 7438481519809382400)
  (  Row9.mk 5491489414705814528 72726245240082704 122859719781248528 243300560070430784 338462061418857088 411311941277079872 488345558661907648 621747461836456448 4164079418007010816)
  (  Row9.mk 3583906414486147584 111361834419852544 17285872305144838 33679896175136384 83217748171616256 137354120994902320 203867271793248224 314824962832172864 2782026782083105792)
  (  Row9.mk 2566895210546539520 128829528831382512 34476152020146792 7461552591925909 20308348654420596 53386550722408976 101984449568007792 189175340490967680 2090821192736204544)
  (  Row9.mk 2028720847245779200 136421943743175632 55183629254028904 17717524967103954 4947422006653955 16551586689923916 49285328742903056 115975082098797792 1612463679224588544)
  (  Row9.mk 1637151007207012608 138236642461697552 70797515513464624 35237298125406920 12817008867264100 4362732681536281 18889124927267084 67314043912120960 1252548271938540288)
  (  Row9.mk 1336104589248525312 140283851537937312 85915976826417776 54722495818355640 31400573434748104 12106120432316718 5650308192992335 34169591017033016 1024255342552364544)
  (  Row9.mk 1168538820826246144 159918228809711616 117709322713623376 92756692596670992 71420729260593800 48054044339608648 22825217994254624 12103107209415352 829203844660352000)
  (  Row9.mk 1096623989615831040 246467994844904192 244655015092922752 266017485141382016 302750906585175040 353889040416428800 447217863745939776 661231730150078080 6411297772361465856)

private def v4Blk1 : Block81 :=
Block81.mk
  (  Row9.mk 6193037456820299776 464827421939149120 246646756596778080 152029413569871200 100872419614028400 67998926521947872 47094957126827064 35077932601930548 97375162098548208)
  (  Row9.mk 65576501031345648 563790541547115 453996775974700 472508179375055 197219824324846 163268876745986 754863819555934 2114842922229404 27778342877912384)
  (  Row9.mk 26705899013167736 1204108357257303 244924620944791 667461103844846 1911256767622223 3665771590206625 6268556127253737 11012852785319362 114020314162189632)
  (  Row9.mk 108574038580752352 6200176609771610 1804080042263340 434862033990565 1331644067128480 3735331889132708 7653387472899325 15195641870235528 183234402870410752)
  (  Row9.mk 181042093612869216 13174556526810022 5632818910273413 1898938030954624 569146229581277 2037314149053834 6331986056442759 15595929342455376 230273190690440992)
  (  Row9.mk 236843374931501856 21202567980385380 11324249308887784 5866964295288007 2209441840314777 796381162105532 3614395828472258 13316927435457410 259701527850489984)
  (  Row9.mk 279980239405135360 30879730178185660 19598604318163776 12929441744331050 7670301496072842 3044930149822594 1502443143347036 9420260198934984 293838305737135552)
  (  Row9.mk 338599531445954880 48585077337815240 37021929119735648 30213200810523892 24079877496463504 16760563085026908 8212436115090064 4601333897467630 330863778466739328)
  (  Row9.mk 442702500820763072 105138525465096144 108759457502963488 123484063128087104 146947473233861280 179998373172311296 239167326086925376 372810122469908544 3900558942841075200)

private def v4Blk2 : Block81 :=
Block81.mk
  (  Row9.mk 3834312492084066816 313384858174144320 178578231849089664 119165704839398544 86280329920574800 64184194710276336 49854598301639264 42426447122744224 148620837114201824)
  (  Row9.mk 106519404237280592 1241259762760373 1770465706613468 3152475544331590 3858230636475574 4055018010818097 4081207544134422 4312725247750968 21324039762826760)
  (  Row9.mk 17051655340990766 381722456986672 40539050289959 33163995672326 38440733151244 18912237034617 60460424267119 267610262453285 5443005896674308)
  (  Row9.mk 5745075309633234 466611186959207 162665757781251 47818806876493 175905617482891 540112509990239 1210117281891029 2603652930600248 34525180958731752)
  (  Row9.mk 34760322186435668 2737757776413670 1233399186285135 434572617401475 138531001331341 524457060032478 1687182985558216 4306641242537332 66558388289523744)
  (  Row9.mk 69121815097721632 6461382189187356 3556692991742976 1895725780295774 731440585688481 274227181196174 1284772056758142 4839989092989811 97351141722475216)
  (  Row9.mk 105685134334180496 12035449528962516 7816224564453454 5273315135103251 3194749456722193 1291704289080246 659902429712858 4230701457677646 135210399352142416)
  (  Row9.mk 156758229861781280 23147607390328208 18009468442267262 15006884582205372 12206292101521332 8666407875123779 4323667258440610 2500457878297286 184739339444220320)
  (  Row9.mk 248803484612119328 60912021930984576 64434025369399800 74855723960199600 91173741551043200 114382001092158416 155806155698865856 249136389513165088 2700168953001643008)

private def v4Blk3 : Block81 :=
Block81.mk
  (  Row9.mk 2675383359759246848 227002928395105472 133251347690209440 91743332192830288 68619862059918496 52831575505527904 42578845997094056 37677816443323680 140068947058370752)
  (  Row9.mk 101808382831030656 1261380368025126 1956085778066336 3674688713438581 4805402124957413 5457862026217477 6017894871324097 7079014501337432 42093133798495368)
  (  Row9.mk 35258445118279616 978953152877112 135800108468471 217488914029242 479036064150859 684256572536217 856104041433702 1085594987129159 6917832076715598)
  (  Row9.mk 5888169251190433 195477999835007 35504493771654 3535624406009 1147552320985 7692418424100 47198338365207 178417769441000 3733694551755412)
  (  Row9.mk 4045138109285217 418139346650783 218749249320363 86234699834290 31634590226322 134093589628799 459998625606122 1250099795710536 20828629117069464)
  (  Row9.mk 21962478341969320 2192203384261624 1260253520097368 698503526027304 278288523942463 109783360980282 534725940193502 2068832536370086 43128769599287688)
  (  Row9.mk 47192091504224120 5569986359073809 3708542247535063 2562374886334222 1586858714306752 653761669503668 345808406298507 2266042453718604 74132927914990336)
  (  Row9.mk 86451221734851552 13116333520961658 10402533139547052 8834722130027776 7318388713696978 5287569424207066 2679563502851795 1592562308800816 120391630549000048)
  (  Row9.mk 163034131943962528 40929861185504648 44085233435500912 52167720606868112 64713854494782216 82700790126675088 114816431541697440 187136557273789504 2081515419328339968)

private def v4Blk4 : Block81 :=
Block81.mk
  (  Row9.mk 2074129892724729088 180724796793763648 108296093367456688 76171833794522560 58212423094090256 45821630295957496 37795572765945544 34250083443800344 131835992742196048)
  (  Row9.mk 96590904136636976 1237730307011042 2003961281930302 3864711502460494 5212613906594185 6123670253931974 7006671538219183 8576959148008953 54181297268109216)
  (  Row9.mk 46017390725753104 1354807637674111 199445570545883 355533239915296 835307455308566 1296912411839156 1796745082873796 2574942891171352 20339686762862392)
  (  Row9.mk 18287509303663520 814204526596831 198476309729108 37245646527605 83239765256791 191410035112834 307689323713316 464662585865264 3627427234062737)
  (  Row9.mk 3222702785000908 134020518126908 32831057209757 5356681708025 493001451489 5314291638577 32407733877677 131598528777074 3142678712959339)
  (  Row9.mk 3530446992727471 448831499267620 295565439370104 182874257590233 79148065186556 35132358837370 185967395285674 759049888027464 16930732060113968)
  (  Row9.mk 18793879964435956 2361216651792262 1638375401442994 1175998831075182 753380251844434 319140895120972 177456142820838 1198370976399376 40441307091103328)
  (  Row9.mk 47522011874373440 7465111231390492 6063972365966351 5269768554569671 4460922589097178 3289554818918338 1697361701865518 1039708974872842 80564451307713312)
  (  Row9.mk 109735906636050720 28287123499455916 31037991134180540 37413058997408992 47259658156169648 61487323723344456 86913262925254304 144207112665131712 1642543997116927744)

private def v4Blk5 : Block81 :=
Block81.mk
  (  Row9.mk 1645122999321586176 146786259406046560 89540699122706528 64121431194973144 49888527222212584 39986953293989648 33596886341023036 31014191820506720 122572550806273872)
  (  Row9.mk 90327131282282016 1186345099796218 1979491429201378 3886753392805150 5350258466815837 6422690374224268 7519169934018489 9426651253719456 61651063185286736)
  (  Row9.mk 52761069281011232 1602189455895372 243047719578522 455390180771851 1100011107700105 1766574554935183 2542244670377212 3796488596256761 31918537640198692)
  (  Row9.mk 29112518398170780 1386566881121753 356546334723253 72700362166679 182788811326615 456534446306153 819107818499647 1416739084101771 14084948181985672)
  (  Row9.mk 13331221935722198 794235194945548 290632440119630 84285292534851 19736583561499 53392993613352 134757634178873 256163621536276 2459227916068329)
  (  Row9.mk 2265383561613073 107476933026857 28279615802856 4585726794201 677757417069 2074450426241 20699174181755 113368345747228 3391049515918459)
  (  Row9.mk 3975862221293238 618961646780731 485274874913108 385616791601909 268463614110005 121288803152306 75036374427891 537618033299117 19232965168173888)
  (  Row9.mk 22913461114264596 3822461508983500 3230253556056302 2912258941290078 2549221449948948 1938353033400836 1026506026623546 656188221563845 52569647647832288)
  (  Row9.mk 72168479490921056 19253697129608084 21627658620643612 26672796215139676 34435520645837780 45762090480657240 66059301514557336 111851462342113824 1307729458319671040)

private def v4Blk6 : Block81 :=
Block81.mk
  (  Row9.mk 1317065626865325056 120545716283167200 74925801515556224 54666165476678360 43309311184053640 35341772398974020 30234452618795948 28407876516084896 115069654431161104)
  (  Row9.mk 85253474894905408 1145095431234752 1962448745524625 3912625411661574 5478602680548638 6695188936353471 7985416037352845 10200767886214850 68505977455749648)
  (  Row9.mk 58962850542408240 1831899280247362 283906333733224 550382201299805 1354115851657160 2221978609176258 3273240823428562 5009011281433151 43619154624538408)
  (  Row9.mk 40093095407198848 1977897126241230 522115986110208 110611171768884 292427955295468 753816983464652 1405702548009940 2537897974177418 26923773048690036)
  (  Row9.mk 25868935609961012 1660321009026240 646498085603232 199832111513607 52351457694155 162865049203263 459652865455540 1014038045138677 12768068044628508)
  (  Row9.mk 12653854253263826 946326127194510 437062506224779 193863378229589 62783349775858 16915066247513 57091527884870 162847458596241 1988462025555848)
  (  Row9.mk 1879815607310096 91689949415459 20599071754568 6378777450506 12886255918154 11067321749689 13391551428175 125253556588147 5553840862075306)
  (  Row9.mk 6928947535699878 1388660556667103 1305415829838472 1288427248536002 1217928687103322 988829282345305 552146713042113 383312634181912 32621619585124880)
  (  Row9.mk 45402318408584552 12840674424231138 14986539912482836 19161770966249184 25583270972029928 35092977167902248 52224093285742776 91014291995718832 1103500130049039616)

private def v4Blk7 : Block81 :=
Block81.mk
  (  Row9.mk 1119876089972242048 106055899079729504 67562624217194960 50490330381396608 40932980414173712 34158057983608852 29873659017645520 28677674946805480 119600892753848672)
  (  Row9.mk 89162776229211792 1229073340100626 2171246077839036 4404044018631818 6284726047536716 7830876100643770 9527539485572744 12414717821599610 85688854692049072)
  (  Row9.mk 74177134884439360 2358562407430424 373362624431468 748234059780777 1873311402185860 3136096795750015 4719640858424527 7382695438380490 66288409277315904)
  (  Row9.mk 61332413322369312 3116481481870750 840351877297220 183534044896213 503918627177665 1329577755091080 2547983148953889 4735743074529661 52382763687474960)
  (  Row9.mk 50799022664257768 3407462713681292 1373473755949807 438970828217086 121434060862655 401177795036852 1182039096193514 2744463125549826 37342042967316168)
  (  Row9.mk 37694774494268152 3094723018664438 1546875327078026 749346356015035 265352043700136 85713049997058 352267790423971 1202288286737471 20847340375007936)
  (  Row9.mk 21834117866358284 2086952556857730 1178608048196458 683831610687953 353846806157730 122726333327320 44480895794307 216848965937367 4764142023571661)
  (  Row9.mk 4942194486960033 372395265081666 131943268260157 28335033222886 33747332895546 80353613274348 76720363079244 94132863671385 10840893961338156)
  (  Row9.mk 16045956607060318 5713614694339499 7606539941820238 10889288573441788 16017113494153714 23934621491143288 38494330156711576 71920374907765120 947419463728642176)

private def v4Blk8 : Block81 :=
Block81.mk
  (  Row9.mk 977859849065821952 99685509286845648 66828095257712088 52413626594813992 44445979830741192 38709946435007400 35284843452196828 35231843036869740 154864608039970688)
  (  Row9.mk 116730294725428480 1684577596873027 3135611394362254 6549331877150857 9650037038529018 12421410993424686 15618973695567720 21026247815539920 151737336843878880)
  (  Row9.mk 132578112701059504 4375823169195076 716581276736590 1513097805483274 3893232382928016 6724040881887612 10458156052922484 16914759027539058 159059487733351040)
  (  Row9.mk 148620111714140672 7891324602093197 2195451406618183 501177036914810 1452254512434178 3958748028512340 7878028985547612 15232675433156470 178051508289408160)
  (  Row9.mk 174763495197144064 12407619350574088 5221702638472767 1737932820252799 512630030835583 1811474694186620 5590740776748519 13683775491214226 200777290424109568)
  (  Row9.mk 206181738872084128 18397853146139524 9815445949855684 5085674794802245 1916835365704852 693690475382602 3163940505154432 11709006363739230 230152552553514976)
  (  Row9.mk 248497699446157984 27708579076147072 17745774693759122 11824304634089702 7087915924516692 2841355031425930 1432661502953944 9120535205419332 289656036652207936)
  (  Row9.mk 335194385820503424 49267886665547840 38245906670856400 31835076104142292 25894282509028828 18403011220490232 9196678889780734 5348740465926586 397769770913216000)
  (  Row9.mk 536431204565682432 132657433777682368 141521795707531120 166051649358455424 204488821887962432 259731129149992320 358788451209818240 582546094378718976 6458821115439073280)

private def v4Blk9 : Block81 :=
Block81.mk
  (  Row9.mk 6429578692947440640 560213111114667136 336064534590897280 236913897043823360 181713123601923872 143755840041005968 119330773988322784 108973611129824400 425173671002909504)
  (  Row9.mk 312319359386359104 4064688837156326 6727073378048692 13158287902567212 18057437509029548 21636359160013732 25317424893976684 31767161875954816 208534370247536256)
  (  Row9.mk 178555051196839008 5454190138834225 833417731701882 1585720705046210 3867436113452150 6289802025740581 9192219450794862 13974541015850280 120878942817350976)
  (  Row9.mk 110919218417907776 5456560489693850 1439145464441494 305401215055157 811918738761249 2103570977727244 3953191573105140 7210026844097732 77883501116518208)
  (  Row9.mk 75119237262912480 4938356090421033 1963568766582328 620490806914904 169222646235838 552699086193167 1618956059222716 3741041867097982 50748480806343472)
  (  Row9.mk 51187436965439312 4213388058339035 2116378838517061 1033382639612396 369392705950041 122183252590838 516078146224597 1805114168490651 32710960295618456)
  (  Row9.mk 34638645889043440 3533378058317381 2117091865938151 1319135495457794 740854345040132 280092910546693 126114823477429 744029392965933 21694128781338776)
  (  Row9.mk 24545092880976904 3249606542753353 2332819350817121 1792348969348154 1345662240775963 882973279202803 409812281847185 208931251033669 13820221325404574)
  (  Row9.mk 18098553013485748 3913033939993993 3772435376408776 3981468382787280 4396765580655286 4982588446428391 6099692284263001 8733089122283302 81013089122589232)

private def v4Blk10 : Block81 :=
Block81.mk
  (  Row9.mk 77358391743125872 5556673718098295 2846760580083328 1692516479997297 1083411711074930 703751857738312 469037585305556 336155283973183 883092611584356)
  (  Row9.mk 585350303266865 4790632589000 3625123856511 3646279818297 1470799066960 1124093876468 4977686141425 13330737316161 164024911461980)
  (  Row9.mk 154923794164365 6548041625707 1256243931950 3123390515799 8472322287156 15294955178529 24482140211923 40066111474394 376393316434749)
  (  Row9.mk 349260386874444 18031777172573 4859736342788 1053509132696 2814226607904 7194097683344 13265337592338 23456758610472 236653920685952)
  (  Row9.mk 222397831487220 13415761477735 4866824961469 1376537785275 312706989726 797073758632 1794234758912 3068746107181 26155855558318)
  (  Row9.mk 21652443624899 718777261428 825551015634 793436097789 423366009151 258371193063 1695283285119 7674569529889 193196217384872)
  (  Row9.mk 223306914345684 31143526629380 22841319274268 17265447008575 11612900543897 5095709362019 2963720517018 20646889389659 716347484867977)
  (  Row9.mk 850550084915126 136475456616853 112684523797266 99142207779998 84612188174650 62826518839593 32634086478883 20015744791930 1547959232449300)
  (  Row9.mk 2114880739036837 542248818449524 591164740002931 706463951451555 883782597331989 1136010827735371 1581541271958830 2578990182280080 28605298148255588)

private def v4Blk11 : Block81 :=
Block81.mk
  (  Row9.mk 28538041585875284 2461974335412782 1460410383442538 1014308780778701 762842424132511 588634932475304 474055323287833 418039963804289 1534762253166666)
  (  Row9.mk 1113432644186595 13506295149922 20192633689308 36923071255320 46501038304083 50315074588645 52153897557865 56710884092862 291260964491716)
  (  Row9.mk 235178007571200 5428689641511 592389518969 504279112997 594791687798 299614480239 994802875158 4494471361522 94086222383899)
  (  Row9.mk 100093556380119 8372696919245 2976600886054 898755222958 3408027388418 10662666108587 24380910629512 53533689255576 729155458188590)
  (  Row9.mk 739269758603487 59763459212462 27436231040958 9832888171318 3214500667116 12470390995666 40781388470972 105941442020212 1675913638054095)
  (  Row9.mk 1751250740579080 167582436230819 93838731582423 50854246569145 19914072634399 7645904573007 36534797876844 139648178849850 2866097654650876)
  (  Row9.mk 3128735580865024 363959077213326 240063660163601 164462358108766 101107180466148 41410617645296 21655211420787 140972460069370 4582056133041849)
  (  Row9.mk 5339136762431423 803947412295048 634407984736633 536104048199011 442063757277305 318043586879394 160574167204488 94706126427824 7114940897710859)
  (  Row9.mk 9628114327187752 2400184600194422 2572226255172751 3027376085914972 3734638317559350 4745335304580615 6547289738631765 10601733717928066 116795131894316960)

private def v4Blk12 : Block81 :=
Block81.mk
  (  Row9.mk 116213156581040048 10020042597376570 5953901644172955 4149221820020114 3140286090507276 2446097138109492 1994622590518940 1785571244436868 6742624082764918)
  (  Row9.mk 4920971571838093 61822633316015 97435737241635 184795370662839 244185976549371 280292016748865 312385468879573 371381535437539 2240345178970983)
  (  Row9.mk 1883519726273609 52922037643317 7420279073062 12074874804042 26821157910574 38679239865671 48874990293126 62590372089237 404205017388283)
  (  Row9.mk 345220726593449 11594224022140 2124186913708 213757142712 70127334002 477193559033 2951607335448 11253485983273 238207283551506)
  (  Row9.mk 258888324612124 27084651407426 14292131133665 5678305191631 2107594740888 9036266670487 31242788320497 85623426986897 1442487213794672)
  (  Row9.mk 1525522067794837 154016021240651 89290322900350 49898346572495 20024513659827 7993802555416 39323113274265 153260265790000 3227726979824930)
  (  Row9.mk 3541842113560259 422639631720456 283672438167014 197567465890463 123280937204698 51131488566782 27382032498273 180904176947514 5971492850883664)
  (  Row9.mk 6982553190846495 1070545258561097 855570272833976 732188643416895 611056077140420 444700329676878 226839495362295 136299219402064 10399906974668858)
  (  Row9.mk 14120912239684554 3580959159500801 3885385211561388 4631817355434768 5787702437765365 7450193922571268 10419217051588222 17105013787916252 192056940163516928)

private def v4Blk13 : Block81 :=
Block81.mk
  (  Row9.mk 191847576275518592 16872744341287794 10182727041962916 7213245388462694 5551047757325991 4399769877013652 3654310718207545 3334170331558056 12953700279337338)
  (  Row9.mk 9513837714583772 122940061927431 201004078509658 389883366273733 529188963731415 625700403419120 720631209095460 887887454246831 5658383371703649)
  (  Row9.mk 4816595989299146 142856439384937 21171176671835 38117587516681 90032812799033 140624952697848 196036737757442 282693557493307 2251754200917991)
  (  Row9.mk 2028898506784724 91021597834654 22310400126187 4217255061552 9506879110694 21973553646278 35527758384153 53969548327215 424703857480653)
  (  Row9.mk 378097584645599 15838264281359 3901398983022 639911919585 59383636475 645409024456 3956316743090 16152378563187 388461317025236)
  (  Row9.mk 437263570989621 56017461826330 37095154854282 23077200359273 10035896230885 4490615295989 23928969416279 98159296007781 2204503882934600)
  (  Row9.mk 2451824673114891 310344668892435 216521024125038 156263288866464 100627068463228 42822480909610 24013794900039 163082027067089 5537594026062414)
  (  Row9.mk 6519367698697236 1031614143418588 842476185254139 736055805785983 626327441983076 464200042080697 240617163391495 148523255443532 11583975655803468)
  (  Row9.mk 15808256654940688 4104116248453950 4526655953149295 5485020231120851 6964488646654343 9108130140999550 12941899787903086 21584549542801116 247520605775451392)

private def v4Blk14 : Block81 :=
Block81.mk
  (  Row9.mk 248345988874276736 22308438512809096 13677966846464584 9845227221603234 7698516181321504 6201530503068158 5236763277101862 4858293962119466 19331157691808224)
  (  Row9.mk 14270886007145996 188587514811085 316923963218858 624921214288881 864233151042478 1042414274352944 1226309939766574 1544839024534696 10169450083587258)
  (  Row9.mk 8717612150936776 266183441722176 40580184108925 76599380753451 185769834845494 299678797109967 433282036894457 650077686864490 5499910435477828)
  (  Row9.mk 5024464852619818 240690140730032 62148530461667 12742417404234 32247861803676 80860413377224 145723774721644 253186701244290 2532433676909444)
  (  Row9.mk 2400686839202930 143856484718588 52870846862050 15394830663359 3625889034282 9867204526849 25001235811799 47729206388656 460921902293387)
  (  Row9.mk 425236849917334 20285846563249 5359548119263 872445051581 129856687246 399440536994 4004817351930 22020437065924 662124550929522)
  (  Row9.mk 777501844129298 121761535971264 95876358615426 76514702990564 53488160870335 24252671344319 15105955712789 108715056960057 3908312190455918)
  (  Row9.mk 4663267740083950 782494903184296 664098265282727 601291544059605 528537689899917 403518941388756 214482157626861 137959111326469 11110800000803904)
  (  Row9.mk 15276599985893890 4099356324648602 4624281611045039 5727339420384465 7425430140142404 9909438832493620 14365818770475726 24427252439696576 287179474734719936)

private def v4Blk15 : Block81 :=
Block81.mk
  (  Row9.mk 289649180336504896 26657733717725572 16639162917773606 12191432548392560 9698855173903466 7947441827536022 6827369963727669 6441434104032751 26239357098063688)
  (  Row9.mk 19468928852424176 262846990946718 453162850363946 906703854519003 1274547827901358 1563807989701253 1872771860795978 2402047217190313 16220428600917674)
  (  Row9.mk 13980468139042920 436376218634455 67913865086354 132487661988741 327074869448988 538751517489860 796806205656516 1224224139329220 10717976845606376)
  (  Row9.mk 9865139700758642 489092762228847 129567255455084 27580177696098 73326093833941 189668060197721 355052644863361 643536460309617 6863047259168066)
  (  Row9.mk 6603143218151062 425958822183873 166493594639306 51643940454944 13598861622944 42524550772706 120434010220219 266695131297104 3375278538625816)
  (  Row9.mk 3349598436551101 251785090758954 116736230938220 51976294272016 16890346267103 4575348984868 15515865355988 44407783711305 544958444899634)
  (  Row9.mk 515854028436224 25281418750267 5698839760371 1775356338702 3599609377500 3099813063792 3773522414811 35434533910006 1578082665482040)
  (  Row9.mk 1971550616903022 397245818063265 374888883045658 371453258254478 352468187412610 287229606089098 160921749517773 112354485179148 9607934682858610)
  (  Row9.mk 13391292277571762 3807695771379138 4461361357100020 5726819117460984 7675806184044326 10570258028668356 15793001490642058 27632338062742912 336763177359013120)

private def v4Blk16 : Block81 :=
Block81.mk
  (  Row9.mk 342226167197865408 32579167904818884 20836700119133804 15633548805913332 12724045365610334 10659662236790908 9359447934465314 9019950000138672 37818997900410016)
  (  Row9.mk 28233630744691964 391102474034545 694841959257239 1414185754950604 2025629699603240 2533685068250247 3094764621987902 4048394102313379 28091493000230288)
  (  Row9.mk 24350598662589068 777754905411458 123623592347341 249263560675662 626147819780680 1052138812544040 1589581286111093 2496228738676597 22531153226394700)
  (  Row9.mk 20875106967876816 1065955660030588 288445189785768 63296059870789 174758915947021 462677830620109 890064009869183 1660780674774614 18466407687316472)
  (  Row9.mk 17932392861706354 1209027034910551 489193653806702 156901977307400 43630174128550 144894540070509 428436744354025 998594523271991 13658125520160200)
  (  Row9.mk 13806238068968176 1139463624390554 571821050308405 278086501861520 98818212494114 32101184763214 132576291533448 454122680414807 7914769336417733)
  (  Row9.mk 8301014383399309 797740667835567 452356312285757 263527327984036 136894073982344 47647415670377 17379245140386 85090364857381 1878546303982799)
  (  Row9.mk 1951437779553016 147823163988625 52573929822119 11331606144495 13593809646451 32469441127184 31100753553648 38393525635163 4443873478157588)
  (  Row9.mk 6588268716699504 2359818841559644 3155131540462248 4536445760572121 6701408976597016 10057445950810022 16246702952010648 30486806227186032 403905436602474112)

private def v4Blk17 : Block81 :=
Block81.mk
  (  Row9.mk 417511152139002624 42811322673615392 28828693142966236 22711969131143496 19345247168802360 16923612161804110 15495444492075026 15541224121918024 68729125732716144)
  (  Row9.mk 51886583264114792 753045648357460 1410905581930228 2958706849353394 4378416365847745 5661070439609716 7151084259489057 9670796995306962 70224977860202576)
  (  Row9.mk 61455506134125968 2039141597920226 335548820284937 713713075360310 1843790032026132 3198759903237868 4998461562117393 8122677575535456 76866616620493792)
  (  Row9.mk 71939674489382888 3842699148280358 1073646069968208 246529677472296 719279043472750 1969042794071295 3937146009579586 7649763338891186 89999550145427632)
  (  Row9.mk 88488535409555760 6322850936039498 2673920967874094 893964453110323 265439445734342 944231744315461 2927422986280896 7200762059254745 106360104533579344)
  (  Row9.mk 109416199232249904 9831244392978848 5272481568558442 2745880156715095 1039731396758211 379120544700954 1740387375729798 6471869013467143 128072023186244912)
  (  Row9.mk 138544044236059792 15563452389143566 10022917787644034 6715722095578165 4047199520729333 1630185115739519 829294247485649 5310879958643238 169802050244187520)
  (  Row9.mk 196898658138359040 29171098459445072 22779635342127356 19074289704370632 15605773450179456 11154851996440272 5603794228802540 3288490149839486 246460497692735456)
  (  Row9.mk 333120541152589184 83092182301957712 89205892065204448 105340595624881312 130560407891046992 166908095816016160 232106893182502944 379396826889732992 4243696476527709696)

private def v4Blk18 : Block81 :=
Block81.mk
  (  Row9.mk 4234352782272371200 372257683439111232 224841986244460608 159614961304344672 123278968773729456 98213104241121888 82112739196455984 75521796096176880 297562899883185664)
  (  Row9.mk 219150004705778208 2878119858041643 4814767221177670 9479350132729398 13102412728036792 15816874064216950 18650661002512092 23582321689240924 156455614824445472)
  (  Row9.mk 134330102102167392 4140752507070306 638077544435096 1229621557653291 3019956472751001 4950610984894909 7295393203866422 11184681657213996 97880748762792192)
  (  Row9.mk 90085355367623792 4480310211404300 1191113626823192 255498123353567 688039457346461 1796907051130190 3407630763570488 6273816924614369 68642717399157296)
  (  Row9.mk 66427138606972712 4422437747836364 1775449389390228 566045300625083 156446613624501 518011061661222 1531606565052967 3576194771084354 49200337218545584)
  (  Row9.mk 49812512125933880 4160558153314387 2113531116657195 1043563316808708 376848565873627 126762098394810 543235083956522 1921134669863308 35361783866500308)
  (  Row9.mk 37609221796288576 3903485792418510 2369915307947460 1496287269334908 851321711551382 325706438551006 149880568690440 897864065476423 26631887235215284)
  (  Row9.mk 30286762605378228 4093204225158030 2984664946049164 2329669733802270 1777064175286706 1184833150788320 558095645258652 291786403829077 19743401938560756)
  (  Row9.mk 26019306684549788 5768294683434679 5668572542315601 6101319261805416 6873679420833786 7952439358501579 9944084016614454 14547221530844610 139050998284661296)

private def v4Blk19 : Block81 :=
Block81.mk
  (  Row9.mk 133824059827852464 9906071933537330 5199864884809548 3169995445108642 2080325167098880 1386867358286437 949713047126536 699516506397176 1911969182465204)
  (  Row9.mk 1282005926287692 10872868315857 8608796888403 8879519104368 3673235427472 2979974872372 13634747640099 37783716104872 488608117536872)
  (  Row9.mk 467812258833864 20785861649364 4172996228092 11154494756613 31592683892169 59855491317064 101037416364879 175183612567152 1781883456734633)
  (  Row9.mk 1689087960856692 94853034674912 27269818426211 6465046937733 19410704057212 53776142106396 108673042373100 212766989454333 2517393007430044)
  (  Row9.mk 2474807831740247 176662291014367 74441172427540 24757570251702 7273773576903 25522521048019 78230635068790 189757586603824 2743816539969968)
  (  Row9.mk 2806172762903078 245784952022776 129161058591822 65848573668900 24438390838783 8596595859308 38196694114206 138488211457218 2641463856851848)
  (  Row9.mk 2830238052920326 304647768457481 189802358454566 122874150101755 71563333445674 27937667776954 13371827978841 82125838164152 2502553369702245)
  (  Row9.mk 2863231406759614 399305962695959 297771333452898 237793930563191 185577672243388 126492696110531 60781090830564 32929786620186 2297879733121592)
  (  Row9.mk 3048089667522688 700525240282288 707330954277468 783188791559618 908502682139534 1083952488239085 1401234578651345 2124837127621499 21445129082219496)

private def v4Blk20 : Block81 :=
Block81.mk
  (  Row9.mk 20880064484964084 1644276498516920 909735992845404 588751328536511 413180779852222 297961415828723 224358964963042 184952940316765 619085087989251)
  (  Row9.mk 438190975327111 4889863556429 6613164218303 11420900807065 13502671304842 13677545537085 13236048513459 13427094720815 62577198562574)
  (  Row9.mk 49251526038731 1051382979413 106815358525 81359273074 91197657025 42784155035 125755625082 531954387054 10130960568080)
  (  Row9.mk 10493855690097 790447774517 260831878299 70650623386 234878996773 679002593485 1418931523028 2828792778889 33562821868539)
  (  Row9.mk 32742784608238 2265053739225 919261980779 295373797393 81976559498 264575427353 749750346385 1633298080656 19449354790690)
  (  Row9.mk 18700926777494 1387349573855 636950313182 273149495162 82568125144 16890409776 23193499909 152527143053 7493720612813)
  (  Row9.mk 9470783907639 1670665790584 1371294314624 1118065776767 797239905557 380115078647 265684076359 2009899096589 75066640025492)
  (  Row9.mk 90835953749516 15608702873854 13451025216925 12490430808954 11261270680766 8759327959594 4717882964631 3066674427702 248144078747282)
  (  Row9.mk 342616350529841 92568071449129 105112381277217 130569832321795 169254019280820 225221090941307 324636103971837 547639777483110 6380999996844926)

private def v4Blk21 : Block81 :=
Block81.mk
  (  Row9.mk 6442183733951573 585358227174232 361025395483579 260662206348139 203900402124985 163871843766096 137899265770939 127477829234856 501773530331810)
  (  Row9.mk 370088621243885 4813193496078 7880544865022 15268380247007 20656177829117 24302923662798 27758997824651 33785619709187 210099393762471)
  (  Row9.mk 177974281847317 5120935818528 733142772666 1231873842804 2782757014949 4087667811075 5262050907283 6861250823010 45371489695168)
  (  Row9.mk 38982638120605 1335712355669 248521892205 25471904356 8511702273 59375873456 372091731726 1437798244436 30972433433805)
  (  Row9.mk 33831126802000 3608286749688 1929977260055 776025499953 293126217259 1277628176753 4466720082385 12388183879930 212100474512482)
  (  Row9.mk 225281599917505 23116854908051 13559059351508 7662114443393 3104755206489 1258774107042 6273663141479 24695692822690 527124636237448)
  (  Row9.mk 580542967569077 70249554923322 47629417638762 33499722339830 21097658695981 8821494393910 4796982730995 32010682291926 1068076719811009)
  (  Row9.mk 1252943272890618 194480151346078 156811607812902 135371721248999 113932183068982 83607427115075 42971662640874 26143064049303 2015551202024982)
  (  Row9.mk 2744792874187927 703778651375958 769634870981643 924680538279135 1164579388462044 1510986557323779 2129809447838606 3523450491908153 39954720617959776)

private def v4Blk22 : Block81 :=
Block81.mk
  (  Row9.mk 40012884344958168 3552937145854979 2159507012200882 1540738009072706 1194224993210090 953288669111462 797376093316002 732533794499197 2872375367752278)
  (  Row9.mk 2114660204197788 27549000545435 45462524653645 88679186482563 121113833016428 144103344064686 167020104543924 207070126921836 1330644224595872)
  (  Row9.mk 1135070201979656 33894893178328 5053722072070 9183056626401 21798694830514 34237981189712 48003403607488 69617308583716 558739769355722)
  (  Row9.mk 504409370434517 22781882496945 5611046874158 1067403334243 2424903673048 5630570659139 9150495876830 13972675332696 110726115380663)
  (  Row9.mk 98751184445682 4162563162803 1030155971072 169717329798 15860492672 173605055948 1068914187633 4384049713911 106064061052982)
  (  Row9.mk 119587226849812 15418560114761 10257533307348 6409862332383 2798458397895 1260440558535 6753668992464 27818264120906 628269218267356)
  (  Row9.mk 699843954419764 89120116608706 62452317772095 45268013035361 29271085445805 12501796726550 7058169315586 48150323963561 1643055430144728)
  (  Row9.mk 1937247138101672 308316026727191 252844955858072 221827291607486 189520908966376 141009494934216 73349616182782 45541457929979 3570079050133592)
  (  Row9.mk 4879168096608281 1273788097436694 1410582356706662 1716107169684182 2187586881525366 2872103165709858 4097083274243584 6859631052154788 79059250075492672)

private def v4Blk23 : Block81 :=
Block81.mk
  (  Row9.mk 79427529000134224 7170550354436637 4413476921832190 3189085150792606 2503172615775702 2023994583686178 1715564634880739 1597449952994343 6388116806649012)
  (  Row9.mk 4722098988782619 62683392528778 105889614713893 209438530714353 290621300398770 351764362243537 415296961017973 525016167982046 3472573546493396)
  (  Row9.mk 2980416043055414 91365756691432 13978666033214 26526967627892 64517029431900 104410246788335 151458246988338 227992138996905 1937531690631426)
  (  Row9.mk 1772103544530081 85242502905090 22075977827321 4544116904774 11553520894762 29051221695203 52518911930156 91538542156646 919490757757937)
  (  Row9.mk 872602204055389 52501118498606 19353839388501 5651156940478 1336343065684 3651704893606 9277849657728 17765152330674 172260942652279)
  (  Row9.mk 159093251322357 7618445315686 2018481072208 329447420228 49273020144 152081123556 1529757248970 8433778341316 254491195741651)
  (  Row9.mk 299148817451227 47036525676553 37146529972402 29732392788138 20842985905007 9474006274992 5928166918842 42793474345173 1543542025802776)
  (  Row9.mk 1843577385531220 310571876894362 264340462911935 240029103512273 211576066170180 161969331556490 86302263807864 55740919747017 4504904292054719)
  (  Row9.mk 6200214477493216 1670217711135324 1889444841856578 2346830655575700 3051214004978832 4083389109803786 5936582503258055 10122812357520866 119446033468045200)

private def v4Blk24 : Block81 :=
Block81.mk
  (  Row9.mk 120589508691063936 11139126663964636 6972084402643956 5122630159810925 4086462750509758 3357637709442002 2892334878419474 2736197440530243 11186986576427272)
  (  Row9.mk 8308453374855660 112547421950554 194789386088701 390644584765012 550528746079058 677236749757300 813213399301510 1045810695427313 7087483572782890)
  (  Row9.mk 6114338085350770 191426351946272 29873418422009 58516170633150 144779649536940 239068565083256 354491229728152 546049013178648 4797188500168223)
  (  Row9.mk 4419399749558216 219805052808356 58362574837895 12461244634194 33249568730801 86192415605022 161744594912793 293895535934066 3144734607529055)
  (  Row9.mk 3028270511837954 195979749441713 76787005128290 23871470961989 6306318883216 19785395202569 56157958303057 124660368182074 1582834606103955)
  (  Row9.mk 1572140231280418 118561269397549 55103710241655 24593809274225 8009479899901 2177116476462 7405147518642 21239903370306 261471291401351)
  (  Row9.mk 247711796653705 12176730575248 2750650857399 860164615551 1748013944115 1507831592248 1842457206234 17344263887869 774532786417201)
  (  Row9.mk 968492532471603 195792184152750 185221699254145 183970003694926 174981189197268 142922502144352 80240116194607 56222098095551 4822182985531171)
  (  Row9.mk 6727043819710287 1919154693708446 2254084909392777 2900536263180748 3897105104417662 5379655018767763 8057398263519243 14131903272713478 172775454458361312)

private def v4Blk25 : Block81 :=
Block81.mk
  (  Row9.mk 175725445635532512 16782172965971684 10759491376448498 8092455388836001 6602225680614361 5544371912867575 4879892847864383 4714172529561590 19830522420422840)
  (  Row9.mk 14816967324030056 205869430453388 367030551983906 748559641428820 1074649562185479 1347314806327943 1649588341984659 2163018677671534 15057268375239912)
  (  Row9.mk 13062893314390718 418369630433062 66664449827778 134915563198785 339591996912429 571922888368288 866111155202423 1363341317407922 12344928342838036)
  (  Row9.mk 11446829396914626 586233437397749 158967293453323 34982514482393 96909566421841 257095038121159 495718126913850 927133367758366 10341297819201826)
  (  Row9.mk 10050548559588898 679701886078217 275652778211734 88599075534787 24712985346128 82324683255961 243935886844124 569861362305881 7818221132408187)
  (  Row9.mk 7909477604742441 654834428440453 329391600309370 160560581460835 57174168943869 18635761908313 77186643815175 264948788973893 4631549436605933)
  (  Row9.mk 4861537876795195 468681738020002 266396765796853 155562202043115 80994754331531 28249653427671 10342357712620 50765360451288 1123910577664521)
  (  Row9.mk 1168446927005942 88781550614079 31644324529086 6834884883734 8233459558878 19701999152356 18906508877668 23422616430657 2718951379124198)
  (  Row9.mk 4034787460368558 1450055528062223 1943470866569412 2801198838541854 4148150253309173 6240790965836174 10106491028249814 19011962594321324 252698004286044288)

private def v4Blk26 : Block81 :=
Block81.mk
  (  Row9.mk 261436357638505408 26896626747143512 18156934522324760 14340265886815868 12244700951265626 10738430291627526 9856811164521136 9910564282996520 43977404853820688)
  (  Row9.mk 33229929997240980 483813932302521 909789050958728 1912024493480155 2836272611479096 3676225639460194 4655588487817176 6311963512935558 45992347318938232)
  (  Row9.mk 40284228660843520 1340623547615837 221194038684762 472333232249780 1222859127959539 2126666082086790 3331627196265857 5427854946932021 51542065821592440)
  (  Row9.mk 48281297556309288 2587355836245544 724567310674943 166885873158866 488678714005200 1340767508684332 2687649467802076 5235471594916229 61808233730761712)
  (  Row9.mk 60825653198061880 4361069273040682 1848968234724812 619607446210076 184613640621998 659002220239311 2048000245714375 5050693684828089 74863186687690256)
  (  Row9.mk 77086965667402912 6951101777202557 3737764679647372 1951696431866422 740744353976704 271142562557403 1248800486496737 4655278666187212 92441985655315776)
  (  Row9.mk 100095090238742432 11285439699794010 7287772549597889 4896468020034519 2958640149325393 1194550312892728 610399084167449 3920790986638163 125766655130676688)
  (  Row9.mk 145979900913945536 21711073854993708 17002964195164818 14278590787527142 11715512498515588 8397584412499692 4229450005143550 2492537423603345 187486997722938624)
  (  Row9.mk 253678189986433344 63532214885492080 68409570652526072 81027351465441584 100730213138525488 129161144413400128 180164040498555648 295398452776829824 3317611359789707264)

private def v4Blk27 : Block81 :=
Block81.mk
  (  Row9.mk 3313860609418960896 292535491618119808 177250789948224032 126233366216948112 97802073191705904 78157825481207024 65551116179263168 60479491048548936 239330253087917376)
  (  Row9.mk 176466862768067040 2326863153252781 3910744093237472 7720671937228932 10704120337045828 12963108599542048 15336325815689646 19456213949320584 129671075303182528)
  (  Row9.mk 111464000689157760 3449028119699282 533323204113542 1033136005521604 2544633748210275 4185012970746236 6188241796436643 9520003210918578 83692668714033664)
  (  Row9.mk 77117615446975872 3851739699699040 1027209617170939 221285627437867 598959286629630 1569188963022434 2986115636642942 5517225677207171 60653636672219600)
  (  Row9.mk 58769677558621960 3931226329771003 1583903131274535 506662244991324 140711432680568 468155964761746 1388778736899249 3254704649705166 45004363622860824)
  (  Row9.mk 45626526927447928 3830886070645897 1953610469049825 968246525854161 350843968220230 118678977952189 511077640839758 1813994077065410 33562036678322592)
  (  Row9.mk 35744538424896768 3729916912350300 2273877266730436 1441717774771427 823644652108987 316287348645358 146543421874767 881814720600397 26286883792957860)
  (  Row9.mk 29939968482550260 4070542531205710 2981488226833066 2337812261794406 1791266987084319 1199438527614399 567225842780113 298593054412577 20326736262805168)
  (  Row9.mk 26833697309599596 5988806473226456 5914005506381696 6396452743201614 7241331652052442 8419377622770056 10581703628107762 15559847308623832 149764470678852544)

private def v4Blk28 : Block81 :=
Block81.mk
  (  Row9.mk 144393402685229568 10761029378830152 5678658944091167 3480690860944192 2296636955646854 1539523015808654 1060177412233293 785156379833706 2162277757561737)
  (  Row9.mk 1452914207994066 12404766116113 9904033512070 10262066753620 4264476452691 3494692647862 16073363810924 44786460659434 583726452087867)
  (  Row9.mk 560050532944056 25069439173432 5066205576177 13672476435022 38936179907139 74232504979704 126149303784739 220227984184019 2260725836214806)
  (  Row9.mk 2147966477196680 121657230500279 35192169149017 8414910341043 25524772284142 71174254639358 144859012589428 285684388671002 3414151784691983)
  (  Row9.mk 3365325511036210 242704015902341 103069315469117 34529601506835 10252710783867 36355421516280 112257909977806 274525207468852 4014584632874049)
  (  Row9.mk 4118695520412210 365131903929957 193581448240529 99560604825921 37247108652210 13279802187067 59706475069645 218433719789144 4217388124523903)
  (  Row9.mk 4534013990404146 494688578365919 311475629962123 203841431814239 119990816075982 47300331670936 23036091711885 143159419295831 4421338200043486)
  (  Row9.mk 5079530781530206 720230201923554 544005960089640 440092297842666 347744542377831 239996599672051 116676292507955 64508526936064 4584694333058282)
  (  Row9.mk 6113926796369215 1433271897330434 1468397940851570 1651021353038296 1946043563931052 2360853355771596 3105934752112540 4793331018594578 49484016832140576)

private def v4Blk29 : Block81 :=
Block81.mk
  (  Row9.mk 48472173217224592 3908404074380012 2203828422134186 1454897186799521 1042270579565580 767278589166263 589663651828906 496469343007962 1713359502300362)
  (  Row9.mk 1223055527377496 14057910826870 19721809994692 34770813572391 42086012680556 43734514595441 43516180589919 45455398720804 221140085512737)
  (  Row9.mk 176078091129908 3888726602274 407846262160 327247499504 376006776082 182775253694 572944632864 2508260158889 50214445548507)
  (  Row9.mk 52768565469395 4213634078805 1451701676101 419693952757 1514003005668 4590591315378 10144033864500 21524674565587 280148044287750)
  (  Row9.mk 280652111526216 21684072015855 9628502519583 3347020103010 1045351390694 3876223523014 12290584737945 30895385589291 467785368450072)
  (  Row9.mk 483094215807584 44182529130071 23917998015736 12537403418360 4764694952719 1741466444039 7980051115368 29576863712402 581663870389942)
  (  Row9.mk 627473752955524 69686005587438 44398594295021 29375326276127 17459376556149 6937312085309 3428938343111 21498009561400 670773733861607)
  (  Row9.mk 771993940425174 110713431814193 84246395840088 68614287404217 54543811895842 37846821033416 18480763472267 10297895859271 737636416125902)
  (  Row9.mk 984663835816547 232840553270769 239913555730631 271190345920808 321196281204925 391458772173369 517284656204492 801707849462837 8343454676848112)

private def v4Blk30 : Block81 :=
Block81.mk
  (  Row9.mk 8181991966547397 666845664594065 379110473875883 252438388773674 182468732905849 135590492198340 105280938534921 89646842354569 315862882514142)
  (  Row9.mk 226480201672021 2677743858539 3917458470965 7097336359975 8902174825810 9667195661389 10156962297534 11356167355595 62798748236405)
  (  Row9.mk 51685237076840 1356711105043 178289574169 261443805803 547476419685 735879628368 860180340169 1013376105697 5780034035827)
  (  Row9.mk 4783534014586 146001631129 24770351151 2253772564 659623740 3737568473 20636136894 68770794162 1178849439374)
  (  Row9.mk 1206843545137 106178723785 49262670446 17159351791 5037074244 16114522418 42738062146 79313461644 503699097541)
  (  Row9.mk 389305685928 101934036976 97342059118 75066268216 37401795276 19653940565 115948142951 507292828031 12282721949573)
  (  Row9.mk 14046302548836 2068354175725 1599325577691 1258517130390 870776358168 392350070153 240548125982 1721198413092 61557725531731)
  (  Row9.mk 73674681407023 12474067774864 10738608119117 9843018765207 8741134104114 6730731855201 3603201875916 2334532801734 189057090086946)
  (  Row9.mk 260937883742008 70500913863145 80319618395932 100355460871140 131041661969204 175884499982754 256098648406936 436781409009657 5142615924143708)

private def v4Blk31 : Block81 :=
Block81.mk
  (  Row9.mk 5198899399046080 477977855846391 298776629778148 219319951426071 174551165344228 142868739409036 122420699579911 115060678414276 464737002563917)
  (  Row9.mk 344725362359875 4604973860718 7824043052708 15539422534018 21633926131182 26232648800313 30975975228253 39095906227666 257138068158849)
  (  Row9.mk 220617334435666 6710635510126 1016809664002 1893343054624 4555530365254 7261531411043 10334153250957 15205929245864 124365918106375)
  (  Row9.mk 112805355651845 5178989448782 1290324124817 249098865763 576157172761 1352527083088 2224757707987 3438076732162 27679349763077)
  (  Row9.mk 24784555997064 1059240194362 264824450684 44047552473 4176262166 46394711793 288385137850 1194288576722 29253511568375)
  (  Row9.mk 33096599296847 4323033301017 2902722532154 1829994922660 805075780074 367094982694 1987639722163 8253348744771 188435097974049)
  (  Row9.mk 210533416490250 27118737035768 19161197763977 14000749085895 9121556258644 3921456420247 2240147582330 15400976972597 530213139904219)
  (  Row9.mk 626830628318324 100790398176817 83268283344528 73584454549535 63305599108707 47415168420735 24810760145225 15555882847109 1229266473518098)
  (  Row9.mk 1684015776894324 443748650887533 494684016143937 605811960178224 777224260112966 1026884747953046 1474094567096737 2483261117816689 28847066629895328)

private def v4Blk32 : Block81 :=
Block81.mk
  (  Row9.mk 29040726821491096 2641886889004535 1635719513677331 1189113798100389 938844322260290 763505553203544 650869621685662 609438648991448 2455424829587604)
  (  Row9.mk 1818553632929125 24301429636428 41364693206172 82178884970243 114604753220405 139435424512584 165476926284681 210265759562657 1400243214321512)
  (  Row9.mk 1203864753693553 37112957334529 5706763323809 10909996327402 26639186462439 43300135083073 63100829780238 95438787630153 816209655902959)
  (  Row9.mk 747710916553879 36169918713658 9404764249106 1946142425288 4978662868325 12565013337036 22808422215217 39918866431268 403185784345954)
  (  Row9.mk 383174930125904 23181158762561 8580680794995 2514968796112 597901564887 1642527944106 4187646295200 8048725049920 78446749211065)
  (  Row9.mk 72545499336096 3490422877176 928001658075 151957049810 22868195862 70892108701 716074280857 3961237523154 120067923749385)
  (  Row9.mk 141321142865165 22332059375772 17699652115664 14216641010802 9999272432574 4558284196489 2867640217744 20776073087511 752438535809211)
  (  Row9.mk 899811904736952 152312166424227 130090412088366 118533611575890 104832483437008 80512018277954 43023873452923 27923540328263 2265960724759268)
  (  Row9.mk 3122404327312504 844837671029726 958785350359910 1194822764876146 1558534413840617 2092564422227831 3052218597217816 5221319226803333 61868162207937096)

private def v4Blk33 : Block81 :=
Block81.mk
  (  Row9.mk 62528454959857272 5799881388972838 3641552571555005 2683917906005581 2147563342790792 1769873574222664 1529214658672261 1450979688661239 5957109908914954)
  (  Row9.mk 4429142142163973 60227093451777 104695920466650 210508573140076 297497745359686 367011194730326 441973702774691 570014610924968 3877867162846503)
  (  Row9.mk 3348690353335054 105178338475956 16461459237148 32383788913371 80309844057646 132967138871094 197716573467186 305410385839579 2693132539660038)
  (  Row9.mk 2483412359808514 123939625704017 32988746739716 7066519491560 18926963354140 49177434151662 92522171662903 168555013996534 1809850070311566)
  (  Row9.mk 1744395475303628 113269528738120 44490757045133 13863035019395 3674832504386 11568805789145 32911832135856 73239833069765 933054881671936)
  (  Row9.mk 927565380808866 70183509449122 32700515150424 14630379205951 4775135075054 1302457476778 4443402271993 12772229980374 157723541894958)
  (  Row9.mk 149546100126180 7373083807195 1669013293950 523890866007 1067108735075 922046882020 1130958954978 10672968609937 477916107595530)
  (  Row9.mk 598116856125616 121317885897261 115043423100037 114540064924788 109197711185098 89393129246636 50289610824640 35358470240626 3041506038960994)
  (  Row9.mk 4246603444735568 1215404262893221 1430845547815704 1845511355879820 2485324383186136 3438756176173858 5162671973627016 9076342409528304 111309808875339680)

private def v4Blk34 : Block81 :=
Block81.mk
  (  Row9.mk 113301795926354064 10854186451568124 6975217771496849 5258536687906745 4300073725869250 3619361076889060 3192945823693909 3091533287676268 13045103968458440)
  (  Row9.mk 9754877895479226 135920000351457 243114036655080 496797795841842 714729383311473 898022851616717 1101939866923770 1448095430279586 10110542653744734)
  (  Row9.mk 8778026885174041 281844238192029 45012170115046 91407877814330 230513026964212 389034238815780 590434755027886 931438863648104 8458843324808932)
  (  Row9.mk 7849400818599740 403089102946494 109516491808144 24163201945178 67142130926044 178456497997792 344809264653016 646261069151580 7228880465014946)
  (  Row9.mk 7030776321943697 476791161380362 193760016209739 62395354075611 17452089273545 58297854256866 173066099250297 405124566861833 5573335318901409)
  (  Row9.mk 5642447781801039 468437122634934 236119744141480 115329422298116 41142488151552 13449747819154 55847207696810 192054151250651 3366081759700206)
  (  Row9.mk 3535765787844584 341822651500374 194697710591188 113931133144608 59437687078253 20768421629204 7628091737443 37524442114649 832807208197001)
  (  Row9.mk 866409256558778 66007404172028 23571564281865 5100526215254 6166304949375 14778680549545 14204556764707 17650913782717 2054050293177407)
  (  Row9.mk 3050546115269902 1099498452205640 1476705284342577 2132921449911082 3165126078547780 4771819287149215 7743994947535877 14598426291930396 194567385171035744)

private def v4Blk35 : Block81 :=
Block81.mk
  (  Row9.mk 201442018808960160 20782490129493508 14059170097902354 11127531145243842 9521359499146542 8367577184145437 7696825141761024 7754956097135690 34510386448718100)
  (  Row9.mk 26095794872147672 380941472685782 718494955054222 1512724948554352 2248395740547519 2920153243730230 3705754715764524 5034578167303340 36787199980916328)
  (  Row9.mk 32244656934843408 1075636441822742 177856843411496 381020519154343 988199177368471 1721973928676475 2703200036209510 4413174728751506 42023318434176672)
  (  Row9.mk 39392984478114424 2116554842181942 593823606523653 137117084027427 402694009486772 1106866771335393 2223307375160215 4339935551794278 51378148595547208)
  (  Row9.mk 50598093536570792 3637697208532440 1545387174405935 518827694936347 155007273161378 554824124145810 1727451786049435 4268776926203604 63444904563300696)
  (  Row9.mk 65376894683590040 5911619840961771 3185443454012128 1666710932897598 633742524401897 232672871336396 1074362597079083 4012642868017297 79893657955200096)
  (  Row9.mk 86571830863323392 9788915166688734 6334973808990470 4265457596927956 2582686055462406 1044679000088216 535600557532628 3448010623594049 110874071070991024)
  (  Row9.mk 128790042850503600 19210499252385868 15077214712503982 12688996672404556 10433441759957378 7494208788418092 3781649090989519 2235784708880030 168639881089441792)
  (  Row9.mk 228358817202324000 57365303522349096 61907352334608104 73491802929788384 91567414305265104 117677822764905696 164517950073598368 270347638886034688 3045197270559311360)

private def v4Blk36 : Block81 :=
Block81.mk
  (  Row9.mk 3044119541449043968 269518667408412736 163674195780385216 116830835729872688 90721913792213328 72664049246060288 61083458396310408 56485975135849064 224228536820075552)
  (  Row9.mk 165468196187317248 2188121132355646 3689992684877577 7299553181301538 10142582035759210 12310471582763142 14597426974212788 18561067138128212 124091201086807920)
  (  Row9.mk 106753836743930752 3312154398183497 513413070103299 998235817365048 2463627680446358 4060976013671240 6019127770378109 9282038259760430 81865364459384400)
  (  Row9.mk 75497190116567088 3782215321186273 1010827840596902 218376651282079 593085703153340 1557029797997464 2969909584944539 5500442278344931 60664459339384872)
  (  Row9.mk 58829777781574120 3947746546912711 1594357854931087 511137036292312 142416457304269 475393123403931 1413399615064258 3320324378970438 46058708968393760)
  (  Row9.mk 46735205928229432 3936853433710036 2012622461732772 999932487353550 363123783054708 123274983474480 532534458845614 1894592068101273 35169967383824776)
  (  Row9.mk 37491307904836520 3926240395887594 2399915754691075 1525580664830232 873737195127359 336279997143418 156454037621575 944093769518488 28231578469834120)
  (  Row9.mk 32185031338401492 4391988532872862 3225816390190934 2536455128714274 1948817475525933 1308444306454864 620284643914253 327824053972425 22394645183845216)
  (  Row9.mk 29592690930779104 6629834087337122 6565517917504041 7121600836424706 8085780849773864 9429113391779952 11886805918279352 17532206908241172 169435768584198368)

private def v4Blk37 : Block81 :=
Block81.mk
  (  Row9.mk 163527327700783328 12233882553565858 6475111939464919 3980901889609512 2634584397823576 1771411670673704 1223626141194196 908997792750878 2514089234934830)
  (  Row9.mk 1691352000992902 14494616958552 11625697909855 12074234901156 5029128188264 4143282216556 19108879387916 53399972702760 698896090892412)
  (  Row9.mk 671280967373563 30165384143925 6117431344785 16596078693941 47401502321336 90658480209626 154567417308328 270733063079602 2791628722073920)
  (  Row9.mk 2655466078143349 151049751010332 43828895934559 10524349225860 32082642300146 89739462532829 183285708154669 362740289894723 4355462509030252)
  (  Row9.mk 4298506203653339 311473120565039 132745083123219 44618262291675 13313824350240 47445820310171 147008243942003 360868139357696 5303960541016330)
  (  Row9.mk 5448611573160704 485456190337182 258352659555364 133374354956098 50067218374991 17951385223537 81111767269055 297864904808439 5781802405577023)
  (  Row9.mk 6225164596152874 683103182456149 431890631335482 283826864988221 167751089759081 66369803071825 32544560582651 203192497530591 6308140973315171)
  (  Row9.mk 7258685030734576 1035677758192589 785868090599308 638628163367608 506901363158417 351411017481554 171551642785611 95519546899791 6831004182801576)
  (  Row9.mk 9125722552009190 2154209668357967 2218436649910187 2507289444383584 2970071976046204 3621276341588220 4788844993478439 7429196502128797 77235360944647104)

private def v4Blk38 : Block81 :=
Block81.mk
  (  Row9.mk 75797896700237600 6156880230432971 3491654438322202 2318663624652884 1670665474875646 1236746137985628 955843599115882 809370914038793 2815605059535025)
  (  Row9.mk 2014225053571668 23323022010015 33013977351539 58518540745739 71258386916689 74508957480145 74599087029093 78416425724412 384890157850087)
  (  Row9.mk 307181284268319 6834884370257 721811371665 585430397171 675951437243 330794632540 1048133573956 4615936536481 93209028026214)
  (  Row9.mk 98187368754511 7915950413609 2745552693783 801346525113 2923377477778 8928505370766 19885693765465 42524579216995 559278956521609)
  (  Row9.mk 561859931734389 43884490314423 19647195596314 6882460126464 2175310663471 8166548759448 26118857786576 66245206912247 1014997446903346)
  (  Row9.mk 1051627945395990 97415007073281 53255332849159 28192384932611 10811095624237 4012037618095 18632104966075 69739003257071 1390199137864635)
  (  Row9.mk 1505426440627320 169755595671748 109427748737516 73274822076556 44070049334456 17701888507613 8933038421559 56794556533524 1798238604299362)
  (  Row9.mk 2078882235024956 303593631162964 234311332874620 193656704756095 156246852787826 110051401987816 54501191979667 31125245439829 2274419686625446)
  (  Row9.mk 3053391386099974 738373766094134 773937436826215 890754498339583 1075102548963452 1336530704917384 1803567939723636 2856769346426380 30572447513151796)

private def v4Blk39 : Block81 :=
Block81.mk
  (  Row9.mk 30190488031910604 2528761332683441 1469573615766026 1001473923303347 741407500290342 564906993102290 450533657667155 394642872362519 1446451510392632)
  (  Row9.mk 1047356682865487 12806880487133 19548808596432 36376313889882 47065743866999 52865440072222 57620241545347 66990075539268 392049542503520)
  (  Row9.mk 327074979021607 8962485709046 1228196477499 1930321943830 4208409077374 5940833440118 7340284290542 9189343500645 57518006046607)
  (  Row9.mk 48727211445907 1591915190869 285782736070 28053111035 8967854069 58805112278 356403907239 1329544910146 27322210021142)
  (  Row9.mk 29450683670384 2983953962903 1538035673377 598212288361 215162169933 894147324072 3024385288939 8092952383582 132033249825721)
  (  Row9.mk 138418327970974 13505962532588 7630969731257 4156762944418 1630343817122 627144899503 2990319590318 11382191063455 231835565259500)
  (  Row9.mk 252006766243300 28974293049854 18908846778977 12800242195600 7769256140498 3142751296807 1607286428587 10303703619234 328806965201693)
  (  Row9.mk 380504654993627 55982499459126 43372258662655 35955737315773 29068298392522 20495195444262 10151224824042 5801590631126 424620369243673)
  (  Row9.mk 569639226067471 137839685066160 144371281481561 165919135998098 199743169690619 247434250984172 332437179193026 523774566133226 5561077270422502)

private def v4Blk40 : Block81 :=
Block81.mk
  (  Row9.mk 5478056987894188 457180463923406 264695501860213 179586754183893 132252673031760 100159084048108 79312718108150 68893768358557 249382425843407)
  (  Row9.mk 179645579675218 2170304264346 3295612561560 6107763914194 7868296746531 8795280886690 9535987521011 11025451699999 64051460066313)
  (  Row9.mk 53173603483767 1446637331166 197456718551 317500776583 704533980478 1020976294627 1308431122652 1721646179791 11948862187175)
  (  Row9.mk 10359981912365 400314272248 86741168190 13685957671 25838608308 54103185787 77247965433 101579738077 631109353715)
  (  Row9.mk 523357522674 16249729945 2947398353 318376553 13188732 1 1 1 1)
  (  Row9.mk 1 1 1 1 1 1 1 1 1)
  (  Row9.mk 1 1 1 1 1 1 1 1 1)
  (  Row9.mk 1 1 1 1 1 1 1 1 1)
  (  Row9.mk 1 1 1 1 1 1 1 1 1)

/-- Certified positive eigenvector `v_4` for `J = 4`, `p = 235/154` (`6561` states, palindromic). -/
def v4Nat (j : ℕ) : ℕ :=
  let j' := if j ≤ 3280 then j else 6560 - j
  let blk := j' / 81
  let rem := j' % 81
  match blk with
  | 0 => v4Blk0.get rem
  | 1 => v4Blk1.get rem
  | 2 => v4Blk2.get rem
  | 3 => v4Blk3.get rem
  | 4 => v4Blk4.get rem
  | 5 => v4Blk5.get rem
  | 6 => v4Blk6.get rem
  | 7 => v4Blk7.get rem
  | 8 => v4Blk8.get rem
  | 9 => v4Blk9.get rem
  | 10 => v4Blk10.get rem
  | 11 => v4Blk11.get rem
  | 12 => v4Blk12.get rem
  | 13 => v4Blk13.get rem
  | 14 => v4Blk14.get rem
  | 15 => v4Blk15.get rem
  | 16 => v4Blk16.get rem
  | 17 => v4Blk17.get rem
  | 18 => v4Blk18.get rem
  | 19 => v4Blk19.get rem
  | 20 => v4Blk20.get rem
  | 21 => v4Blk21.get rem
  | 22 => v4Blk22.get rem
  | 23 => v4Blk23.get rem
  | 24 => v4Blk24.get rem
  | 25 => v4Blk25.get rem
  | 26 => v4Blk26.get rem
  | 27 => v4Blk27.get rem
  | 28 => v4Blk28.get rem
  | 29 => v4Blk29.get rem
  | 30 => v4Blk30.get rem
  | 31 => v4Blk31.get rem
  | 32 => v4Blk32.get rem
  | 33 => v4Blk33.get rem
  | 34 => v4Blk34.get rem
  | 35 => v4Blk35.get rem
  | 36 => v4Blk36.get rem
  | 37 => v4Blk37.get rem
  | 38 => v4Blk38.get rem
  | 39 => v4Blk39.get rem
  | 40 => v4Blk40.get rem
  | _ => 1

/-- Real positive test vector `v_4 : Fin 6561 → ℝ`. -/
noncomputable def v4Real (j : Fin 6561) : ℝ := (v4Nat j : ℝ)

/-- Maynard Lemma 10.4 upper-bound Markov matrix `M_4` (`6561 × 6561`). -/
noncomputable def M4 : Matrix (Fin 6561) (Fin 6561) ℝ :=
  maynardMatrix 4 (by norm_num) (fun k => ((G4pNat k : ℕ) : ℝ) / (S : ℝ))

private def checkV4Pos (j : ℕ) : Bool :=
  if j ≤ 3280 then decide (0 < v4Nat j) else true

private def checkRow4 (j : ℕ) : Bool :=
  if j ≤ 3280 then
    let base := (j % 729) * 9
    let jg := j * 9
    let lhs :=
      G4pNat (jg + 0) * v4Nat (base + 0) + G4pNat (jg + 1) * v4Nat (base + 1) +
      G4pNat (jg + 2) * v4Nat (base + 2) + G4pNat (jg + 3) * v4Nat (base + 3) +
      G4pNat (jg + 4) * v4Nat (base + 4) + G4pNat (jg + 5) * v4Nat (base + 5) +
      G4pNat (jg + 6) * v4Nat (base + 6) + G4pNat (jg + 7) * v4Nat (base + 7) +
      G4pNat (jg + 8) * v4Nat (base + 8)
    decide (lhs ≤ 134850000 * v4Nat j)
  else true

private theorem v4Pos_verified : allTree 12 0 checkV4Pos = true := by decide

-- Split the 3281 Collatz–Wielandt row checks into 26 clean chunks of 128 rows (depth 7 each).
private theorem cw4_chunk0 : allTree 7 0 checkRow4 = true := by decide
private theorem cw4_chunk1 : allTree 7 128 checkRow4 = true := by decide
private theorem cw4_chunk2 : allTree 7 256 checkRow4 = true := by decide
private theorem cw4_chunk3 : allTree 7 384 checkRow4 = true := by decide
private theorem cw4_chunk4 : allTree 7 512 checkRow4 = true := by decide
private theorem cw4_chunk5 : allTree 7 640 checkRow4 = true := by decide
private theorem cw4_chunk6 : allTree 7 768 checkRow4 = true := by decide
private theorem cw4_chunk7 : allTree 7 896 checkRow4 = true := by decide
private theorem cw4_chunk8 : allTree 7 1024 checkRow4 = true := by decide
private theorem cw4_chunk9 : allTree 7 1152 checkRow4 = true := by decide
private theorem cw4_chunk10 : allTree 7 1280 checkRow4 = true := by decide
private theorem cw4_chunk11 : allTree 7 1408 checkRow4 = true := by decide
private theorem cw4_chunk12 : allTree 7 1536 checkRow4 = true := by decide
private theorem cw4_chunk13 : allTree 7 1664 checkRow4 = true := by decide
private theorem cw4_chunk14 : allTree 7 1792 checkRow4 = true := by decide
private theorem cw4_chunk15 : allTree 7 1920 checkRow4 = true := by decide
private theorem cw4_chunk16 : allTree 7 2048 checkRow4 = true := by decide
private theorem cw4_chunk17 : allTree 7 2176 checkRow4 = true := by decide
private theorem cw4_chunk18 : allTree 7 2304 checkRow4 = true := by decide
private theorem cw4_chunk19 : allTree 7 2432 checkRow4 = true := by decide
private theorem cw4_chunk20 : allTree 7 2560 checkRow4 = true := by decide
private theorem cw4_chunk21 : allTree 7 2688 checkRow4 = true := by decide
private theorem cw4_chunk22 : allTree 7 2816 checkRow4 = true := by decide
private theorem cw4_chunk23 : allTree 7 2944 checkRow4 = true := by decide
private theorem cw4_chunk24 : allTree 7 3072 checkRow4 = true := by decide
private theorem cw4_chunk25 : allTree 7 3200 checkRow4 = true := by decide

private lemma cw4_all_half (j : ℕ) (hj : j ≤ 3280) : checkRow4 j = true := by
  match h : j / 128 with
  | 0 => exact allTree_sound 7 0 checkRow4 cw4_chunk0 j (by omega) (by omega)
  | 1 => exact allTree_sound 7 128 checkRow4 cw4_chunk1 j (by omega) (by omega)
  | 2 => exact allTree_sound 7 256 checkRow4 cw4_chunk2 j (by omega) (by omega)
  | 3 => exact allTree_sound 7 384 checkRow4 cw4_chunk3 j (by omega) (by omega)
  | 4 => exact allTree_sound 7 512 checkRow4 cw4_chunk4 j (by omega) (by omega)
  | 5 => exact allTree_sound 7 640 checkRow4 cw4_chunk5 j (by omega) (by omega)
  | 6 => exact allTree_sound 7 768 checkRow4 cw4_chunk6 j (by omega) (by omega)
  | 7 => exact allTree_sound 7 896 checkRow4 cw4_chunk7 j (by omega) (by omega)
  | 8 => exact allTree_sound 7 1024 checkRow4 cw4_chunk8 j (by omega) (by omega)
  | 9 => exact allTree_sound 7 1152 checkRow4 cw4_chunk9 j (by omega) (by omega)
  | 10 => exact allTree_sound 7 1280 checkRow4 cw4_chunk10 j (by omega) (by omega)
  | 11 => exact allTree_sound 7 1408 checkRow4 cw4_chunk11 j (by omega) (by omega)
  | 12 => exact allTree_sound 7 1536 checkRow4 cw4_chunk12 j (by omega) (by omega)
  | 13 => exact allTree_sound 7 1664 checkRow4 cw4_chunk13 j (by omega) (by omega)
  | 14 => exact allTree_sound 7 1792 checkRow4 cw4_chunk14 j (by omega) (by omega)
  | 15 => exact allTree_sound 7 1920 checkRow4 cw4_chunk15 j (by omega) (by omega)
  | 16 => exact allTree_sound 7 2048 checkRow4 cw4_chunk16 j (by omega) (by omega)
  | 17 => exact allTree_sound 7 2176 checkRow4 cw4_chunk17 j (by omega) (by omega)
  | 18 => exact allTree_sound 7 2304 checkRow4 cw4_chunk18 j (by omega) (by omega)
  | 19 => exact allTree_sound 7 2432 checkRow4 cw4_chunk19 j (by omega) (by omega)
  | 20 => exact allTree_sound 7 2560 checkRow4 cw4_chunk20 j (by omega) (by omega)
  | 21 => exact allTree_sound 7 2688 checkRow4 cw4_chunk21 j (by omega) (by omega)
  | 22 => exact allTree_sound 7 2816 checkRow4 cw4_chunk22 j (by omega) (by omega)
  | 23 => exact allTree_sound 7 2944 checkRow4 cw4_chunk23 j (by omega) (by omega)
  | 24 => exact allTree_sound 7 3072 checkRow4 cw4_chunk24 j (by omega) (by omega)
  | 25 => exact allTree_sound 7 3200 checkRow4 cw4_chunk25 j (by omega) (by omega)
  | n + 26 => omega

lemma v4Real_pos : VecPos v4Real := by
  intro j
  unfold v4Real v4Nat
  have hjlt : (j : ℕ) < 6561 := j.isLt
  have hj : (if (j : ℕ) ≤ 3280 then (j : ℕ) else 6560 - (j : ℕ)) ≤ 3280 := by split_ifs <;> omega
  set j' := if (j : ℕ) ≤ 3280 then (j : ℕ) else 6560 - (j : ℕ)
  have h := allTree_sound 12 0 checkV4Pos v4Pos_verified j' (Nat.zero_le _) (by omega)
  simp only [checkV4Pos, hj, ↓reduceIte, decide_eq_true_eq, v4Nat] at h
  exact_mod_cast h

lemma M4_nonneg : MatrixNonneg M4 :=
  maynardMatrix_nonneg 4 (by norm_num) (fun _ => by positivity)

private lemma G4Nat_symm (k : ℕ) (hk : k < 59049) : G4Nat (59048 - k) = G4Nat k := by
  unfold G4Nat
  have : (if 59048 - k ≤ 29524 then 59048 - k else 59048 - (59048 - k)) =
      (if k ≤ 29524 then k else 59048 - k) := by
    split_ifs <;> omega
  rw [this]

private lemma G4pNat_symm (k : ℕ) (hk : k < 59049) : G4pNat (59048 - k) = G4pNat k := by
  unfold G4pNat; rw [G4Nat_symm k hk]

private lemma v4Nat_symm (j : ℕ) (hj : j < 6561) : v4Nat (6560 - j) = v4Nat j := by
  unfold v4Nat
  have : (if 6560 - j ≤ 3280 then 6560 - j else 6560 - (6560 - j)) =
      (if j ≤ 3280 then j else 6560 - j) := by
    split_ifs <;> omega
  rw [this]

/-- **Maynard Lemma 10.4 Collatz–Wielandt inequality**: `(M4 *ᵥ v4Real) j ≤ (13485/10000) * v4Real j`. -/
theorem s001_base9_lem10_4_cw (j : Fin 6561) :
    (M4 *ᵥ v4Real) j ≤ (13485 / 10000 : ℝ) * v4Real j := by
  unfold M4
  rw [maynardMatrix_mulVec]
  have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  have hnat :
      ∑ a : Fin 9, G4pNat ((j : ℕ) * 9 + (a : ℕ)) * v4Nat (((j : ℕ) % 729) * 9 + (a : ℕ)) ≤
      134850000 * v4Nat (j : ℕ) := by
    have hsum9 : ∀ m : ℕ,
        ∑ a : Fin 9, G4pNat (m * 9 + (a : ℕ)) * v4Nat ((m % 729) * 9 + (a : ℕ)) =
        G4pNat (m * 9 + 0) * v4Nat ((m % 729) * 9 + 0) + G4pNat (m * 9 + 1) * v4Nat ((m % 729) * 9 + 1) +
        G4pNat (m * 9 + 2) * v4Nat ((m % 729) * 9 + 2) + G4pNat (m * 9 + 3) * v4Nat ((m % 729) * 9 + 3) +
        G4pNat (m * 9 + 4) * v4Nat ((m % 729) * 9 + 4) + G4pNat (m * 9 + 5) * v4Nat ((m % 729) * 9 + 5) +
        G4pNat (m * 9 + 6) * v4Nat ((m % 729) * 9 + 6) + G4pNat (m * 9 + 7) * v4Nat ((m % 729) * 9 + 7) +
        G4pNat (m * 9 + 8) * v4Nat ((m % 729) * 9 + 8) := by
      intro m
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero]
      ring
    by_cases hj : (j : ℕ) ≤ 3280
    · rw [hsum9]
      have h := cw4_all_half (j : ℕ) hj
      simp only [checkRow4, hj, ↓reduceIte, decide_eq_true_eq] at h
      exact h
    · set j' := 6560 - (j : ℕ)
      have hj' : j' ≤ 3280 := by omega
      have h := cw4_all_half j' hj'
      simp only [checkRow4, hj', ↓reduceIte, decide_eq_true_eq] at h
      rw [← hsum9 j'] at h
      have hv_eq : v4Nat (j : ℕ) = v4Nat j' := by
        have := v4Nat_symm (j : ℕ) j.isLt; exact this.symm
      rw [hv_eq]
      have hterm : ∀ a : ℕ, a < 9 →
          G4pNat ((j : ℕ) * 9 + a) * v4Nat (((j : ℕ) % 729) * 9 + a) =
          G4pNat (j' * 9 + (8 - a)) * v4Nat ((j' % 729) * 9 + (8 - a)) := by
        intro a ha
        have hj_lt : (j : ℕ) < 6561 := j.isLt
        have h1 : (j : ℕ) * 9 + a = 59048 - (j' * 9 + (8 - a)) := by omega
        have hmod : ((j : ℕ) % 729) + (j' % 729) = 728 := by omega
        have h2 : ((j : ℕ) % 729) * 9 + a = 6560 - ((j' % 729) * 9 + (8 - a)) := by omega
        rw [h1, G4pNat_symm _ (by omega), h2, v4Nat_symm _ (by omega)]
      have hbij :
          ∑ a : Fin 9, G4pNat ((j : ℕ) * 9 + (a : ℕ)) * v4Nat (((j : ℕ) % 729) * 9 + (a : ℕ)) =
          ∑ a : Fin 9, G4pNat (j' * 9 + (a : ℕ)) * v4Nat ((j' % 729) * 9 + (a : ℕ)) := by
        rw [hsum9, hsum9]
        rw [hterm 0 (by omega), hterm 1 (by omega), hterm 2 (by omega), hterm 3 (by omega),
            hterm 4 (by omega), hterm 5 (by omega), hterm 6 (by omega), hterm 7 (by omega),
            hterm 8 (by omega)]
        ring
      rw [hbij]
      exact h
  have hreal :
      (∑ a : Fin 9, ((G4pNat ((j : ℕ) * 9 + (a : ℕ)) : ℝ) / (S : ℝ)) * (v4Nat (((j : ℕ) % 729) * 9 + (a : ℕ)) : ℝ)) ≤
      ((134850000 : ℝ) / (S : ℝ)) * (v4Nat (j : ℕ) : ℝ) := by
    have hcast : ((∑ a : Fin 9, G4pNat ((j : ℕ) * 9 + (a : ℕ)) * v4Nat (((j : ℕ) % 729) * 9 + (a : ℕ)) : ℕ) : ℝ) ≤
        ((134850000 * v4Nat (j : ℕ) : ℕ) : ℝ) := by exact_mod_cast hnat
    have hdiv := div_le_div_of_nonneg_right hcast hS.le
    push_cast at hdiv
    rw [Finset.sum_div] at hdiv
    convert hdiv using 1
    · refine Finset.sum_congr rfl fun a _ => by ring
    · ring
  have hR : (134850000 : ℝ) / (S : ℝ) = 13485 / 10000 := by norm_num [S]
  rw [hR] at hreal
  exact hreal

/-- Strict Maynard Lemma 10.4 threshold inequality: `13485 / 10000 < 9 ^ (59 / 433)`. -/
theorem s001_base9_lem10_4_threshold : (13485 / 10000 : ℝ) < (9 : ℝ) ^ (59 / 433 : ℝ) := by
  have hnat : (2697 : ℕ) ^ 433 < 9 ^ 59 * 2000 ^ 433 := by
    rw [show (433 : ℕ) = 216 + 217 by norm_num, pow_add, pow_add]
    norm_num
  have h := div_lt_rpow_of_nat_pow_lt 2697 2000 9 59 433 (by norm_num) (by norm_num) hnat
  rw [show (13485 / 10000 : ℝ) = ((2697 : ℕ) : ℝ) / ((2000 : ℕ) : ℝ) by norm_num]
  simpa only [Nat.cast_ofNat] using h

/-- **Certified Lemma 10.4 eigenvalue bound**: every eigenvalue `μ` of `M4` satisfies `‖μ‖ < 9^(59/433)`. -/
theorem s001_base9_lem10_4_eigenvalue {μ : ℂ} {w : Fin 6561 → ℂ} (hw : ∃ i, w i ≠ 0)
    (heig : (M4.map Complex.ofReal) *ᵥ w = μ • w) :
    ‖μ‖ < (9 : ℝ) ^ (59 / 433 : ℝ) :=
  lt_of_le_of_lt (collatz_wielandt_eigenvalue M4_nonneg v4Real_pos s001_base9_lem10_4_cw hw heig)
    s001_base9_lem10_4_threshold

/-- **Certified Lemma 10.4 Gelfand spectral radius bound**: `ρ(M4) < 9^(59/433)`. -/
theorem s001_base9_lem10_4_gelfand :
    (⨅ m : ℕ, (matrixInfNorm (M4 ^ (m + 1))) ^ (((m + 1 : ℕ) : ℝ)⁻¹)) < (9 : ℝ) ^ (59 / 433 : ℝ) :=
  lt_of_le_of_lt
    (collatz_wielandt_gelfand (by norm_num) M4_nonneg v4Real_pos (by norm_num) s001_base9_lem10_4_cw)
    s001_base9_lem10_4_threshold

/-- **Certified Lemma 10.4 power-growth bound**: `‖M4^m‖_∞ ≤ (13485/10000)^m * (max v4 / min v4)`. -/
theorem s001_base9_lem10_4_power_growth (m : ℕ) :
    matrixInfNorm (M4 ^ m) ≤
      (13485 / 10000 : ℝ) ^ m * (vecMax (by norm_num) v4Real / vecMin (by norm_num) v4Real) :=
  matrix_pow_infNorm_le (by norm_num) M4_nonneg v4Real_pos (by norm_num) s001_base9_lem10_4_cw m

/-! ## Axiom Audit -/

#print axioms norm_F1Miss0_eq
#print axioms norm_F1_eq_abs_polyP
#print axioms norm_F1_lip
#print axioms norm_F1_le_G1Nat
#print axioms norm_F1_rpow_le_G4pNat
#print axioms s001_base9_lem10_3_cw
#print axioms s001_base9_lem10_3_threshold
#print axioms s001_base9_lem10_3_eigenvalue
#print axioms s001_base9_lem10_3_gelfand
#print axioms s001_base9_lem10_3_power_growth
#print axioms s001_base9_lem10_4_cw
#print axioms s001_base9_lem10_4_threshold
#print axioms s001_base9_lem10_4_eigenvalue
#print axioms s001_base9_lem10_4_gelfand
#print axioms s001_base9_lem10_4_power_growth

end DigitSums.S001Base9Certificate
