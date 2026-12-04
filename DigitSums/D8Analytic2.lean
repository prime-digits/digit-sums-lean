import Mathlib
import DigitSums.ClassicalIneq
import DigitSums.D8Analytic

/-!
# D8 analytic lemmas, continued (work package S3, part B)

Paper: `papers/D8-central-without-note/central_without_the_note.tex`.

* §5.2 (`sec:wg15-F13`), Lemma `lem:wg15-add` (additive bound) and Appendix Lemma
  `pvmb-lem:add_contract` (its case `δ = 0`): the borrow transfer matrices `Mb`, the block bound
  `‖P(0)‖ ≤ 3/4` (`block_bound`), the perturbation `‖P(δ)‖ ≤ 4/5` (`block_bound_delta`), the
  greedy block count (`prod_bound`), the matrix forms `wg15_add_matrix`, `add_contract_matrix`,
  and the lemmas themselves (`lem_wg15_add`, `add_contract`) conditional on the hypothesis
  `BorrowFactorization` (the identification of the exponential average with the matrix entry,
  not formalized; checked numerically).

Not covered: `lem:wgG`, `pvmb-lem:char_contract`, `pvmb-lem:collar_peel`, the identification of
the integer `Γ` with a block chain, and the Wiener bounds of the appendix.
-/

set_option autoImplicit false

namespace DigitSums.D8Analytic2

open Finset ComplexConjugate DigitSums.ClassicalIneq

/-! ## 2 × 2 complex matrices with the maximal-row-sum norm -/

/-- A `2 × 2` complex matrix `[[a, b], [c, d]]` (rows: incoming borrow, columns: outgoing). -/
@[ext] structure M2 where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ

namespace M2

instance : Mul M2 := ⟨fun P Q => ⟨P.a * Q.a + P.b * Q.c, P.a * Q.b + P.b * Q.d,
  P.c * Q.a + P.d * Q.c, P.c * Q.b + P.d * Q.d⟩⟩
instance : Sub M2 := ⟨fun P Q => ⟨P.a - Q.a, P.b - Q.b, P.c - Q.c, P.d - Q.d⟩⟩
instance : Add M2 := ⟨fun P Q => ⟨P.a + Q.a, P.b + Q.b, P.c + Q.c, P.d + Q.d⟩⟩
instance : One M2 := ⟨⟨1, 0, 0, 1⟩⟩

@[simp] theorem mul_a (P Q : M2) : (P * Q).a = P.a * Q.a + P.b * Q.c := rfl
@[simp] theorem mul_b (P Q : M2) : (P * Q).b = P.a * Q.b + P.b * Q.d := rfl
@[simp] theorem mul_c (P Q : M2) : (P * Q).c = P.c * Q.a + P.d * Q.c := rfl
@[simp] theorem mul_d (P Q : M2) : (P * Q).d = P.c * Q.b + P.d * Q.d := rfl
@[simp] theorem sub_a (P Q : M2) : (P - Q).a = P.a - Q.a := rfl
@[simp] theorem sub_b (P Q : M2) : (P - Q).b = P.b - Q.b := rfl
@[simp] theorem sub_c (P Q : M2) : (P - Q).c = P.c - Q.c := rfl
@[simp] theorem sub_d (P Q : M2) : (P - Q).d = P.d - Q.d := rfl
@[simp] theorem add_a (P Q : M2) : (P + Q).a = P.a + Q.a := rfl
@[simp] theorem add_b (P Q : M2) : (P + Q).b = P.b + Q.b := rfl
@[simp] theorem add_c (P Q : M2) : (P + Q).c = P.c + Q.c := rfl
@[simp] theorem add_d (P Q : M2) : (P + Q).d = P.d + Q.d := rfl
@[simp] theorem one_a : (1 : M2).a = 1 := rfl
@[simp] theorem one_b : (1 : M2).b = 0 := rfl
@[simp] theorem one_c : (1 : M2).c = 0 := rfl
@[simp] theorem one_d : (1 : M2).d = 1 := rfl

theorem mul_assoc' (P Q R : M2) : P * Q * R = P * (Q * R) := by
  ext <;> simp <;> ring

/-- The maximal row sum of absolute values. -/
noncomputable def rn (P : M2) : ℝ := max (‖P.a‖ + ‖P.b‖) (‖P.c‖ + ‖P.d‖)

theorem rn_nonneg (P : M2) : 0 ≤ rn P :=
  le_max_of_le_left (add_nonneg (norm_nonneg _) (norm_nonneg _))

theorem row0_le (P : M2) : ‖P.a‖ + ‖P.b‖ ≤ rn P := le_max_left _ _
theorem row1_le (P : M2) : ‖P.c‖ + ‖P.d‖ ≤ rn P := le_max_right _ _

theorem rn_le {P : M2} {r : ℝ} (h0 : ‖P.a‖ + ‖P.b‖ ≤ r) (h1 : ‖P.c‖ + ‖P.d‖ ≤ r) : rn P ≤ r :=
  max_le h0 h1

theorem rn_one : rn 1 = 1 := by simp [rn]

theorem row_mul (x y : ℂ) (Q : M2) :
    ‖x * Q.a + y * Q.c‖ + ‖x * Q.b + y * Q.d‖ ≤ (‖x‖ + ‖y‖) * rn Q := by
  have h1 := norm_add_le (x * Q.a) (y * Q.c)
  have h2 := norm_add_le (x * Q.b) (y * Q.d)
  simp only [norm_mul] at h1 h2
  have := row0_le Q; have := row1_le Q
  nlinarith [norm_nonneg x, norm_nonneg y]

/-- The maximal row sum is submultiplicative. -/
theorem rn_mul (P Q : M2) : rn (P * Q) ≤ rn P * rn Q := by
  have hQ := rn_nonneg Q
  apply rn_le
  · exact (row_mul P.a P.b Q).trans (mul_le_mul_of_nonneg_right (row0_le P) hQ)
  · exact (row_mul P.c P.d Q).trans (mul_le_mul_of_nonneg_right (row1_le P) hQ)

theorem rn_add (P Q : M2) : rn (P + Q) ≤ rn P + rn Q := by
  apply rn_le
  · simp only [add_a, add_b]
    have := norm_add_le P.a Q.a; have := norm_add_le P.b Q.b
    have := row0_le P; have := row0_le Q; linarith
  · simp only [add_c, add_d]
    have := norm_add_le P.c Q.c; have := norm_add_le P.d Q.d
    have := row1_le P; have := row1_le Q; linarith

end M2

open M2

/-! ## Polynomial inequalities behind the block bound -/

theorem ineqB (s : ℝ) (hs : 0 ≤ s) (hs2 : s ≤ 2) : s * (1 + |s ^ 4 - 4 * s ^ 2 + 1|) ≤ 6 := by
  rcases le_or_gt 0 (s ^ 4 - 4 * s ^ 2 + 1) with h | h
  · rw [abs_of_nonneg h]
    nlinarith [mul_nonneg hs (sq_nonneg (s ^ 2 - 2)), mul_nonneg hs (sub_nonneg.mpr hs2),
      mul_nonneg (mul_nonneg hs hs) (sub_nonneg.mpr hs2)]
  · rw [abs_of_neg h]
    nlinarith [sq_nonneg (s ^ 2 - 12 / 5), mul_nonneg hs (sq_nonneg (s ^ 2 - 12 / 5)),
      sq_nonneg (s - 31 / 20), mul_nonneg hs (sq_nonneg (s - 31 / 20))]

theorem ineqC (y : ℝ) (h1 : -1 ≤ y) (h2 : y ≤ 1) : |8 * y ^ 3 - 4 * y ^ 2 - 4 * y + 3| ≤ 5 := by
  rw [abs_le]; constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg (y - 3 / 4))]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sq_nonneg (y + 1 / 2)),
      mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

theorem ineqA (y : ℝ) (h1 : -1 ≤ y) (h2 : y ≤ 1) : |2 * y - 1| + |4 * y ^ 2 + 2 * y - 3| ≤ 5 := by
  rcases le_or_gt 0 (2 * y - 1) with ha | ha <;>
  rcases le_or_gt 0 (4 * y ^ 2 + 2 * y - 3) with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]; nlinarith
  · rw [abs_of_nonneg ha, abs_of_neg hb]; nlinarith
  · rw [abs_of_neg ha, abs_of_nonneg hb]; nlinarith
  · rw [abs_of_neg ha, abs_of_neg hb]; nlinarith [sq_nonneg (2 * y + 1)]

/-! ## Points of the unit circle -/

theorem unit_facts {z : ℂ} (hz : ‖z‖ = 1) :
    ((2 * z.re : ℝ) : ℂ) * z = z ^ 2 + 1 ∧ ‖1 + z‖ ^ 2 = 2 + 2 * z.re ∧ -1 ≤ z.re ∧ z.re ≤ 1 := by
  have hn : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz]; norm_num
  have hmc : z * conj z = 1 := by rw [Complex.mul_conj, hn]; simp
  have hac : z + conj z = ((2 * z.re : ℝ) : ℂ) := Complex.add_conj z
  have hre := Complex.abs_re_le_norm z
  rw [hz] at hre
  refine ⟨?_, ?_, by linarith [neg_abs_le z.re], by linarith [le_abs_self z.re]⟩
  · rw [← hac]; linear_combination hmc
  · rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at *
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
    nlinarith [hn]

theorem nA {z : ℂ} (hz : ‖z‖ = 1) :
    ‖1 - z + z ^ 2‖ + ‖1 + z - z ^ 2 + z ^ 3 + z ^ 4‖ ≤ 5 := by
  obtain ⟨hw, -, h1, h2⟩ := unit_facts hz
  set w : ℂ := ((2 * z.re : ℝ) : ℂ)
  have e1 : 1 - z + z ^ 2 = z * ((2 * z.re - 1 : ℝ) : ℂ) := by
    have : ((2 * z.re - 1 : ℝ) : ℂ) = w - 1 := by simp [w]
    rw [this]; linear_combination (-1 : ℂ) * hw
  have e2 : 1 + z - z ^ 2 + z ^ 3 + z ^ 4 = z ^ 2 * ((4 * z.re ^ 2 + 2 * z.re - 3 : ℝ) : ℂ) := by
    have : ((4 * z.re ^ 2 + 2 * z.re - 3 : ℝ) : ℂ) = w ^ 2 + w - 3 := by simp [w]; ring
    rw [this]; linear_combination (-(w * z + z ^ 2 + 1) - z) * hw
  rw [e1, e2, norm_mul, norm_mul, norm_pow, hz, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  simpa using ineqA z.re h1 h2

theorem nB {z : ℂ} (hz : ‖z‖ = 1) : ‖1 + z‖ * (1 + ‖1 - z ^ 2 + z ^ 4‖) ≤ 6 := by
  obtain ⟨hw, hs, h1, h2⟩ := unit_facts hz
  set w : ℂ := ((2 * z.re : ℝ) : ℂ)
  have e1 : 1 - z ^ 2 + z ^ 4 = z ^ 2 * ((4 * z.re ^ 2 - 3 : ℝ) : ℂ) := by
    have : ((4 * z.re ^ 2 - 3 : ℝ) : ℂ) = w ^ 2 - 3 := by simp [w]; ring
    rw [this]; linear_combination (-(w * z + z ^ 2 + 1)) * hw
  rw [e1, norm_mul, norm_pow, hz, Complex.norm_real, Real.norm_eq_abs, one_pow, one_mul]
  set s := ‖1 + z‖
  have hs0 : 0 ≤ s := norm_nonneg _
  have hs2 : s ≤ 2 := by nlinarith
  have : 4 * z.re ^ 2 - 3 = s ^ 4 - 4 * s ^ 2 + 1 := by
    have : z.re = s ^ 2 / 2 - 1 := by linarith
    rw [this]; ring
  rw [this]
  exact ineqB s hs0 hs2

theorem nC {z : ℂ} (hz : ‖z‖ = 1) :
    ‖1 - z + z ^ 2 + z ^ 3 + z ^ 4 - z ^ 5 + z ^ 6‖ ≤ 5 := by
  obtain ⟨hw, -, h1, h2⟩ := unit_facts hz
  set w : ℂ := ((2 * z.re : ℝ) : ℂ)
  have e1 : 1 - z + z ^ 2 + z ^ 3 + z ^ 4 - z ^ 5 + z ^ 6 =
      z ^ 3 * ((8 * z.re ^ 3 - 4 * z.re ^ 2 - 4 * z.re + 3 : ℝ) : ℂ) := by
    have : ((8 * z.re ^ 3 - 4 * z.re ^ 2 - 4 * z.re + 3 : ℝ) : ℂ) = w ^ 3 - w ^ 2 - 2 * w + 3 := by
      simp [w]; ring
    rw [this]
    linear_combination (-((w * z) ^ 2 + (w * z) * (z ^ 2 + 1) + (z ^ 2 + 1) ^ 2) +
      z * (w * z + (z ^ 2 + 1)) + 2 * z ^ 2) * hw
  rw [e1, norm_mul, norm_pow, hz, Complex.norm_real, Real.norm_eq_abs, one_pow, one_mul]
  exact ineqC z.re h1 h2

/-! ## The borrow transfer matrices of `lem:wg15-add` -/

/-- `σ(z; δ) = -½ (e(-δ) + z e(δ))`. -/
noncomputable def sig (z : ℂ) (δ : ℝ) : ℂ := -(1 / 2) * (eC (-δ) + z * eC δ)

/-- The paper's `M(d, z; δ)` (rows: incoming borrow, columns: outgoing borrow); `d = false` is
the digit `0`, `[[½, z/2], [0, σ]]`, and `d = true` the digit `1`, `[[σ, 0], [½, z/2]]`. -/
noncomputable def Mb (d : Bool) (z : ℂ) (δ : ℝ) : M2 :=
  if d then ⟨sig z δ, 0, 1 / 2, z / 2⟩ else ⟨1 / 2, z / 2, 0, sig z δ⟩

theorem sig_zero (z : ℂ) : sig z 0 = -(1 + z) / 2 := by simp [sig, eC_zero]; ring

theorem norm_sig_le {z : ℂ} (hz : ‖z‖ = 1) (δ : ℝ) : ‖sig z δ‖ ≤ 1 := by
  unfold sig
  rw [norm_mul]
  have := norm_add_le (eC (-δ)) (z * eC δ)
  rw [norm_mul, hz, norm_eC, norm_eC] at this
  simp only [norm_neg, norm_div, norm_one, Complex.norm_ofNat]
  linarith

theorem rn_Mb_le {z : ℂ} (hz : ‖z‖ = 1) (d : Bool) (δ : ℝ) : rn (Mb d z δ) ≤ 1 := by
  have := norm_sig_le hz δ
  cases d <;> apply rn_le <;> simp [Mb, hz] <;> norm_num <;> linarith

theorem norm_sig_sub {z : ℂ} (hz : ‖z‖ = 1) (δ : ℝ) :
    ‖sig z δ - sig z 0‖ ≤ 2 * Real.pi * |δ| := by
  have key : ∀ x : ℝ, ‖eC x - 1‖ ≤ 2 * Real.pi * |x| := by
    intro x
    rw [DigitSums.D8Analytic.norm_eC_sub_one]
    have := Real.abs_sin_le_abs (x := Real.pi * x)
    rw [abs_mul, abs_of_pos Real.pi_pos] at this
    linarith
  have e : sig z δ - sig z 0 = -(1 / 2) * ((eC (-δ) - 1) + z * (eC δ - 1)) := by
    simp only [sig, neg_zero, eC_zero]; ring
  rw [e, norm_mul]
  have h1 := norm_add_le (eC (-δ) - 1) (z * (eC δ - 1))
  rw [norm_mul, hz, one_mul] at h1
  have h2 := key (-δ); rw [abs_neg] at h2
  have h3 := key δ
  simp only [norm_neg, norm_div, norm_one, Complex.norm_ofNat]
  linarith

/-! ## The block bound `‖P(0)‖ ≤ 3/4` -/

/-- The block `P(δ) = M(d₀, z; δ) M(d₁, z²; δ) M(d₂, z⁴; δ)`. -/
noncomputable def blk (d0 d1 d2 : Bool) (z : ℂ) (δ : ℝ) : M2 :=
  Mb d0 z δ * Mb d1 (z ^ 2) δ * Mb d2 (z ^ 4) δ

theorem blk_010 (z : ℂ) : blk false true false z 0 =
    ⟨(1 - z + z ^ 2) / (-8), -z ^ 3 * (1 + z - z ^ 2 + z ^ 3 + z ^ 4) / 8, -(1 + z) / 8,
      z ^ 2 * ((1 + z) * (1 - z ^ 2 + z ^ 4)) / 8⟩ := by
  ext <;> simp [blk, Mb, sig_zero] <;> ring

theorem blk_011 (z : ℂ) : blk false true true z 0 =
    ⟨(1 - z + z ^ 2 + z ^ 3 + z ^ 4 - z ^ 5 + z ^ 6) / 8, z ^ 7 / 8,
      (1 + z) * (1 - z ^ 2 + z ^ 4) / 8, -z ^ 6 * (1 + z) / 8⟩ := by
  ext <;> simp [blk, Mb, sig_zero] <;> ring

theorem blk_100 (z : ℂ) : blk true false false z 0 =
    ⟨-(1 + z) / 8, z ^ 2 * ((1 + z) * (1 - z ^ 2 + z ^ 4)) / 8, 1 / 8,
      z * (1 - z + z ^ 2 + z ^ 3 + z ^ 4 - z ^ 5 + z ^ 6) / 8⟩ := by
  ext <;> simp [blk, Mb, sig_zero] <;> ring

theorem blk_101 (z : ℂ) : blk true false true z 0 =
    ⟨(1 + z) * (1 - z ^ 2 + z ^ 4) / 8, -z ^ 6 * (1 + z) / 8,
      (1 + z - z ^ 2 + z ^ 3 + z ^ 4) / (-8), -z ^ 5 * (1 - z + z ^ 2) / 8⟩ := by
  ext <;> simp [blk, Mb, sig_zero] <;> ring

/-- **The block bound** in the proof of `lem:wg15-add` (and of `pvmb-lem:add_contract`): for
`|z| = 1` and `d₀ ≠ d₁`, `‖M(d₀, z; 0) M(d₁, z²; 0) M(d₂, z⁴; 0)‖ ≤ 3/4` (maximal row sum).
Proved directly for all four blocks (the paper reduces two of them to the other two by
complementing the digits). -/
theorem block_bound {z : ℂ} (hz : ‖z‖ = 1) (d0 d1 d2 : Bool) (h : d0 ≠ d1) :
    rn (blk d0 d1 d2 z 0) ≤ 3 / 4 := by
  have hA := nA hz
  have hB := nB hz
  have hC := nC hz
  have hs := norm_nonneg (1 + z)
  have hq := norm_nonneg (1 - z ^ 2 + z ^ 4)
  cases d0 <;> cases d1 <;> simp at h <;> cases d2
  · rw [blk_010]; apply rn_le <;>
      simp only [norm_div, norm_mul, norm_neg, norm_pow, hz, one_pow, one_mul, Complex.norm_ofNat] <;>
      nlinarith
  · rw [blk_011]; apply rn_le <;>
      simp only [norm_div, norm_mul, norm_neg, norm_pow, hz, one_pow, one_mul, Complex.norm_ofNat] <;>
      nlinarith
  · rw [blk_100]; apply rn_le <;>
      simp only [norm_div, norm_mul, norm_neg, norm_pow, hz, one_pow, one_mul, Complex.norm_ofNat,
        norm_one] <;>
      nlinarith
  · rw [blk_101]; apply rn_le <;>
      simp only [norm_div, norm_mul, norm_neg, norm_pow, hz, one_pow, one_mul, Complex.norm_ofNat] <;>
      nlinarith

/-! ## The perturbation `‖P(δ)‖ ≤ 3/4 + 6π|δ| ≤ 4/5` -/

theorem rn_Mb_sub {z : ℂ} (hz : ‖z‖ = 1) (d : Bool) (δ : ℝ) :
    rn (Mb d z δ - Mb d z 0) ≤ 2 * Real.pi * |δ| := by
  have := norm_sig_sub hz δ
  have hp : 0 ≤ 2 * Real.pi * |δ| := by positivity
  cases d <;> apply rn_le <;> simp [Mb] <;> linarith

theorem telescope3 (A B C A' B' C' : M2) :
    A * B * C - A' * B' * C' = (A - A') * B * C + (A' * (B - B') * C + A' * B' * (C - C')) := by
  ext <;> simp <;> ring

/-- `‖P(δ)‖ ≤ ‖P(0)‖ + 6π|δ|`, by telescoping over the three factors (proof of `lem:wg15-add`). -/
theorem block_delta_le {z : ℂ} (hz : ‖z‖ = 1) (d0 d1 d2 : Bool) (δ : ℝ) :
    rn (blk d0 d1 d2 z δ) ≤ rn (blk d0 d1 d2 z 0) + 6 * Real.pi * |δ| := by
  have hz2 : ‖z ^ 2‖ = 1 := by rw [norm_pow, hz, one_pow]
  have hz4 : ‖z ^ 4‖ = 1 := by rw [norm_pow, hz, one_pow]
  set A := Mb d0 z δ; set B := Mb d1 (z ^ 2) δ; set C := Mb d2 (z ^ 4) δ
  set A' := Mb d0 z 0; set B' := Mb d1 (z ^ 2) 0; set C' := Mb d2 (z ^ 4) 0
  have hP : blk d0 d1 d2 z δ = blk d0 d1 d2 z 0 + (A * B * C - A' * B' * C') := by
    ext <;> simp [blk, A, B, C, A', B', C']
  rw [hP, telescope3]
  have hA := rn_Mb_sub hz d0 δ; have hB := rn_Mb_sub hz2 d1 δ; have hC := rn_Mb_sub hz4 d2 δ
  have nB := rn_Mb_le hz2 d1 δ; have nC := rn_Mb_le hz4 d2 δ
  have nA' := rn_Mb_le hz d0 0; have nB' := rn_Mb_le hz2 d1 0
  have p1 : rn ((A - A') * B * C) ≤ 2 * Real.pi * |δ| := by
    calc rn ((A - A') * B * C) ≤ rn (A - A') * rn B * rn C :=
          (rn_mul _ _).trans (mul_le_mul_of_nonneg_right (rn_mul _ _) (rn_nonneg _))
      _ ≤ 2 * Real.pi * |δ| * 1 * 1 := by
          gcongr <;> exact rn_nonneg _
      _ = _ := by ring
  have p2 : rn (A' * (B - B') * C) ≤ 2 * Real.pi * |δ| := by
    calc rn (A' * (B - B') * C) ≤ rn A' * rn (B - B') * rn C :=
          (rn_mul _ _).trans (mul_le_mul_of_nonneg_right (rn_mul _ _) (rn_nonneg _))
      _ ≤ 1 * (2 * Real.pi * |δ|) * 1 := by
          gcongr <;> exact rn_nonneg _
      _ = _ := by ring
  have p3 : rn (A' * B' * (C - C')) ≤ 2 * Real.pi * |δ| := by
    calc rn (A' * B' * (C - C')) ≤ rn A' * rn B' * rn (C - C') :=
          (rn_mul _ _).trans (mul_le_mul_of_nonneg_right (rn_mul _ _) (rn_nonneg _))
      _ ≤ 1 * 1 * (2 * Real.pi * |δ|) := by
          gcongr <;> exact rn_nonneg _
      _ = _ := by ring
  have := rn_add (blk d0 d1 d2 z 0) ((A - A') * B * C + (A' * (B - B') * C + A' * B' * (C - C')))
  have := rn_add ((A - A') * B * C) (A' * (B - B') * C + A' * B' * (C - C'))
  have := rn_add (A' * (B - B') * C) (A' * B' * (C - C'))
  linarith

/-- The block bound with `δ`: for `|δ| ≤ 1/(120π)`, `‖P(δ)‖ ≤ 3/4 + 6π|δ| ≤ 4/5`. -/
theorem block_bound_delta {z : ℂ} (hz : ‖z‖ = 1) (d0 d1 d2 : Bool) (h : d0 ≠ d1) {δ : ℝ}
    (hδ : |δ| ≤ 1 / (120 * Real.pi)) : rn (blk d0 d1 d2 z δ) ≤ 4 / 5 := by
  have h1 := block_delta_le hz d0 d1 d2 δ
  have h2 := block_bound hz d0 d1 d2 h
  have hpi := Real.pi_pos
  have : 6 * Real.pi * |δ| ≤ 1 / 20 := by
    rw [le_div_iff₀ (by positivity)] at hδ
    nlinarith
  linarith

/-! ## Products of transfer matrices and the greedy block count -/

/-- `A_j A_{j+1} ⋯ A_{j+m-1}`. -/
noncomputable def prodFrom (A : ℕ → M2) (j : ℕ) : ℕ → M2
  | 0 => 1
  | m + 1 => A j * prodFrom A (j + 1) m

/-- The number of `p ∈ [j, j+m-1)` with `tr p` (for `tr p = (d_p ≠ d_{p+1})`: the transitions
of the digits on `[j, j+m)`). -/
noncomputable def Tcnt (tr : ℕ → Prop) [DecidablePred tr] (j m : ℕ) : ℕ :=
  ∑ i ∈ range (m - 1), if tr (j + i) then 1 else 0

theorem Tcnt_succ_succ (tr : ℕ → Prop) [DecidablePred tr] (j m : ℕ) :
    Tcnt tr j (m + 2) = (if tr j then 1 else 0) + Tcnt tr (j + 1) (m + 1) := by
  unfold Tcnt
  rw [show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega, sum_range_succ', add_comm]
  simp only [add_zero]
  congr 1
  apply sum_congr rfl; intro i _; rw [show j + (i + 1) = j + 1 + i by ring]

theorem Tcnt_succ_le (tr : ℕ → Prop) [DecidablePred tr] (j m : ℕ) :
    Tcnt tr j (m + 1) ≤ 1 + Tcnt tr (j + 1) m := by
  rcases m with _ | m
  · simp [Tcnt]
  · rw [Tcnt_succ_succ]; split_ifs <;> omega

/-- **Greedy block count** (proof of `lem:wg15-add`): if every factor has norm `≤ 1` and every
block of three consecutive factors starting at a transition has norm `≤ c ≤ 1`, then the product
over `[j, j+m)` has norm `≤ c^{⌊T/3⌋}`, `T` the number of transitions in `[j, j+m-1)`. -/
theorem prod_bound (A : ℕ → M2) (tr : ℕ → Prop) [DecidablePred tr] {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hA : ∀ j, rn (A j) ≤ 1) (hblk : ∀ j, tr j → rn (A j * A (j + 1) * A (j + 2)) ≤ c) :
    ∀ m j, rn (prodFrom A j m) ≤ c ^ (Tcnt tr j m / 3) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro j
    match m with
    | 0 => simp [prodFrom, Tcnt, rn_one]
    | 1 =>
      simp only [prodFrom, Tcnt, Nat.sub_self, range_zero, sum_empty, Nat.zero_div, pow_zero]
      exact (rn_mul _ _).trans (by rw [rn_one, mul_one]; exact hA j)
    | k + 2 =>
      by_cases htr : tr j
      · rcases k with _ | k
        · have : Tcnt tr j 2 / 3 = 0 := by
            have h1 : Tcnt tr j 2 ≤ 1 + Tcnt tr (j + 1) 1 := Tcnt_succ_le tr j 1
            have : Tcnt tr (j + 1) 1 = 0 := by simp [Tcnt]
            omega
          rw [this, pow_zero]
          simp only [prodFrom]
          have h1 : rn (A j * (A (j + 1) * 1)) ≤ rn (A j) * (rn (A (j + 1)) * rn 1) :=
            (rn_mul _ _).trans (mul_le_mul_of_nonneg_left (rn_mul _ _) (rn_nonneg _))
          rw [rn_one, mul_one] at h1
          have := hA j; have := hA (j + 1); have := rn_nonneg (A j); have := rn_nonneg (A (j + 1))
          nlinarith
        · have e : prodFrom A j (k + 3) = A j * A (j + 1) * A (j + 2) * prodFrom A (j + 3) k := by
            simp only [prodFrom, mul_assoc']
          rw [e]
          have h1 : Tcnt tr j (k + 3) ≤ 1 + Tcnt tr (j + 1) (k + 2) := Tcnt_succ_le tr j (k + 2)
          have h2 : Tcnt tr (j + 1) (k + 2) ≤ 1 + Tcnt tr (j + 2) (k + 1) :=
            Tcnt_succ_le tr (j + 1) (k + 1)
          have h3 : Tcnt tr (j + 2) (k + 1) ≤ 1 + Tcnt tr (j + 3) k := Tcnt_succ_le tr (j + 2) k
          have hT : Tcnt tr j (k + 3) / 3 ≤ 1 + Tcnt tr (j + 3) k / 3 := by omega
          calc rn (A j * A (j + 1) * A (j + 2) * prodFrom A (j + 3) k)
              ≤ rn (A j * A (j + 1) * A (j + 2)) * rn (prodFrom A (j + 3) k) := rn_mul _ _
            _ ≤ c * c ^ (Tcnt tr (j + 3) k / 3) := by
                gcongr
                · exact rn_nonneg _
                · exact hblk j htr
                · exact ih k (by omega) (j + 3)
            _ = c ^ (1 + Tcnt tr (j + 3) k / 3) := by ring
            _ ≤ c ^ (Tcnt tr j (k + 3) / 3) := pow_le_pow_of_le_one hc0 hc1 hT
      · have hT : Tcnt tr j (k + 2) = Tcnt tr (j + 1) (k + 1) := by
          rw [Tcnt_succ_succ]; simp [htr]
        rw [hT]
        simp only [prodFrom]
        calc rn (A j * prodFrom A (j + 1) (k + 1)) ≤ rn (A j) * rn (prodFrom A (j + 1) (k + 1)) :=
              rn_mul _ _
          _ ≤ 1 * c ^ (Tcnt tr (j + 1) (k + 1) / 3) := by
              gcongr
              · exact rn_nonneg _
              · exact hA j
              · exact ih (k + 1) (by omega) (j + 1)
          _ = _ := one_mul _

/-! ## Lemma `lem:wg15-add` and Lemma `pvmb-lem:add_contract`, matrix form -/

theorem eC_two_pow_succ (j : ℕ) (θ : ℝ) : eC (2 ^ (j + 1) * θ) = eC (2 ^ j * θ) ^ 2 := by
  rw [← eC_natMul]; congr 1; push_cast; ring

/-- The transfer matrix at position `j`: `M(d_j, e(2^j θ); δ)`. -/
noncomputable def Mj (dig : ℕ → Bool) (θ δ : ℝ) (j : ℕ) : M2 := Mb (dig j) (eC (2 ^ j * θ)) δ

/-- The transitions of the digit sequence: `p` with `d_p ≠ d_{p+1}`. -/
abbrev trans (dig : ℕ → Bool) (p : ℕ) : Prop := dig p ≠ dig (p + 1)

theorem Mj_block (dig : ℕ → Bool) (θ δ : ℝ) (j : ℕ) :
    Mj dig θ δ j * Mj dig θ δ (j + 1) * Mj dig θ δ (j + 2) =
      blk (dig j) (dig (j + 1)) (dig (j + 2)) (eC (2 ^ j * θ)) δ := by
  unfold Mj blk
  rw [eC_two_pow_succ, show j + 2 = (j + 1) + 1 by ring, eC_two_pow_succ, eC_two_pow_succ, ← pow_mul]

/-- **Lemma `lem:wg15-add`, matrix form.**

Paper: D8 §5.2, Lemma \ref{lem:wg15-add} (additive bound), the bound on the transfer-matrix
product in its proof: for every digit sequence `d`, every `t`, every real `θ` and every
`|δ| ≤ 1/(120π)`, `‖∏_{j<t} M(d_j, e(2^j θ); δ)‖ ≤ (4/5)^{⌊T₀/3⌋}`, `T₀` the number of
`p ∈ [0, t-1)` with `d_p ≠ d_{p+1}`.  Full.  The identification of
`E_u H_b(u) e(θu)` with the `(0, b)` entry is `BorrowFactorization` (see `lem_wg15_add`). -/
theorem wg15_add_matrix (dig : ℕ → Bool) (t : ℕ) (θ : ℝ) {δ : ℝ}
    (hδ : |δ| ≤ 1 / (120 * Real.pi)) :
    rn (prodFrom (Mj dig θ δ) 0 t) ≤ (4 / 5) ^ (Tcnt (trans dig) 0 t / 3) :=
  prod_bound (Mj dig θ δ) (trans dig) (by norm_num) (by norm_num)
    (fun j => rn_Mb_le (norm_eC _) _ _)
    (fun j h => by rw [Mj_block]; exact block_bound_delta (norm_eC _) _ _ _ h hδ) t 0

/-- **Lemma `pvmb-lem:add_contract`, matrix form** (the case `δ = 0`):
`‖∏_{j<a} M(N_j, e(2^j ϑ); 0)‖ ≤ (3/4)^{⌊T(N)/3⌋}`.  Full. -/
theorem add_contract_matrix (dig : ℕ → Bool) (a : ℕ) (θ : ℝ) :
    rn (prodFrom (Mj dig θ 0) 0 a) ≤ (3 / 4) ^ (Tcnt (trans dig) 0 a / 3) :=
  prod_bound (Mj dig θ 0) (trans dig) (by norm_num) (by norm_num)
    (fun j => rn_Mb_le (norm_eC _) _ _)
    (fun j h => by rw [Mj_block]; exact block_bound (norm_eC _) _ _ _ h) a 0

/-! ### The exponential sums and their factorization (hypothesis) -/

/-- The binary digit sum `s(n)`. -/
def bs (n : ℕ) : ℕ := (Nat.digits 2 n).sum

/-- `E_{u ∈ ℤ/2^t} H_b(u) e(θu)` with `H_b(u) = 1[1[u > N] = b] e(α[s(u) - s((N - u) mod 2^t)])`,
the average of `lem:wg15-add` (`N = n_bot`). -/
noncomputable def expAvg (t N : ℕ) (α : ℝ) (b : Bool) (θ : ℝ) : ℂ :=
  (1 / 2 ^ t : ℂ) * ∑ u ∈ range (2 ^ t),
    if decide (N < u) = b then
      eC (α * ((bs u : ℝ) - bs ((N + 2 ^ t - u) % 2 ^ t))) * eC (θ * u) else 0

/-- The `(0, b)` entry of a matrix. -/
def entry0 (P : M2) (b : Bool) : ℂ := if b then P.b else P.a

/-- The factorization in the proof of `lem:wg15-add`:
`E_u H_b(u) e(θu) = e₀ᵀ (∏_{j<t} M(d_j, e(2^j θ); δ)) e_b` for `α = ½ + δ`, `N < 2^t` with
digits `d_j`.  Not formalized (time): taken as a hypothesis.  Checked numerically
(300 random cases, `t ≤ 7`, error `< 10⁻¹⁴`). -/
def BorrowFactorization : Prop :=
  ∀ (t N : ℕ), N < 2 ^ t → ∀ (δ θ : ℝ) (b : Bool),
    expAvg t N (1 / 2 + δ) b θ = entry0 (prodFrom (Mj (fun j => N.testBit j) θ δ) 0 t) b

/-- The transitions of `N` in `[0, t-1)`, `T(N; [0, t))`. -/
noncomputable def Tbits (N t : ℕ) : ℕ := Tcnt (trans (fun j => N.testBit j)) 0 t

/-- **Lemma `lem:wg15-add`** (additive bound), conditional on `BorrowFactorization`.

Paper: D8 §5.2, Lemma \ref{lem:wg15-add}: for `|δ| ≤ 1/(120π)` and `b ∈ {0, 1}`,
`sup_θ |E_{u ∈ ℤ/2^t} H_b(u) e(θu)| ≤ (4/5)^{⌊T₀/3⌋}`, `T₀` the transitions of `n_bot` (that is,
of `n`) in `[0, t-1)`.  The matrix bound is proved (`wg15_add_matrix`); the identification of the
average with the matrix entry is the hypothesis. -/
theorem lem_wg15_add (hF : BorrowFactorization) (t N : ℕ) (hN : N < 2 ^ t) {δ : ℝ}
    (hδ : |δ| ≤ 1 / (120 * Real.pi)) (b : Bool) (θ : ℝ) :
    ‖expAvg t N (1 / 2 + δ) b θ‖ ≤ (4 / 5) ^ (Tbits N t / 3) := by
  rw [hF t N hN δ θ b]
  refine le_trans ?_ (wg15_add_matrix (fun j => N.testBit j) t θ hδ)
  unfold entry0
  have h0 := row0_le (prodFrom (Mj (fun j => N.testBit j) θ δ) 0 t)
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    linarith [norm_nonneg (prodFrom (Mj (fun j => N.testBit j) θ δ) 0 t).a,
      norm_nonneg (prodFrom (Mj (fun j => N.testBit j) θ δ) 0 t).b]

/-- **Lemma `pvmb-lem:add_contract`**, conditional on `BorrowFactorization`.

Paper: D8 Appendix, Lemma \ref{pvmb-lem:add_contract}: for `N ∈ [0, 2^a)` and every `ϑ`,
`|2^{-a} ∑_x (-1)^{s_a(x) + s_a((N - x) mod 2^a)} e(ϑx)| ≤ (3/4)^{⌊T(N)/3⌋}`.  Stated in the
paper's proof form: the average is `∑_b E_x H_b(x) e(ϑx)` at `δ = 0` (`α = ½`, where
`e(½(s(x) - s(y))) = (-1)^{s(x)+s(y)}`), bounded by `|e₀ᵀ P (e₀ + e₁)| ≤ ‖P‖`.  The paper's
hypothesis `a ≥ 3` is not needed. -/
theorem add_contract (hF : BorrowFactorization) (a N : ℕ) (hN : N < 2 ^ a) (θ : ℝ) :
    ‖expAvg a N (1 / 2) false θ + expAvg a N (1 / 2) true θ‖ ≤ (3 / 4) ^ (Tbits N a / 3) := by
  have h1 := hF a N hN 0 θ false
  have h2 := hF a N hN 0 θ true
  rw [add_zero] at h1 h2
  rw [h1, h2]
  refine le_trans ?_ (add_contract_matrix (fun j => N.testBit j) a θ)
  unfold entry0
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact (norm_add_le _ _).trans (row0_le _)

end DigitSums.D8Analytic2

#print axioms DigitSums.D8Analytic2.M2.rn_mul
#print axioms DigitSums.D8Analytic2.nA
#print axioms DigitSums.D8Analytic2.nB
#print axioms DigitSums.D8Analytic2.nC
#print axioms DigitSums.D8Analytic2.block_bound
#print axioms DigitSums.D8Analytic2.block_delta_le
#print axioms DigitSums.D8Analytic2.block_bound_delta
#print axioms DigitSums.D8Analytic2.prod_bound
#print axioms DigitSums.D8Analytic2.wg15_add_matrix
#print axioms DigitSums.D8Analytic2.add_contract_matrix
#print axioms DigitSums.D8Analytic2.lem_wg15_add
#print axioms DigitSums.D8Analytic2.add_contract
