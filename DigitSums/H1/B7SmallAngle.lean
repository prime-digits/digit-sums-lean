import Mathlib
import DigitSums.H1.B7LowHeight
import DigitSums.H1.IntervalFourier

/-!
# Small-angle clause of `cor:large-base-full`(a) and `thm:main-unified`(b6), bullet 3

For every base `b ≥ 2` and `α` with `0 < ‖(b-1)α‖` small, the `L^{2-η}` norm of the DFT of
`e(α s_b(n))` grows like `λ^L` with `log λ / η ≪ ‖(b-1)α‖^{3/2}` (Paper 1 v4.3, proof of
`cor:large-base-full`(a), small-angle regime: transfer operator with the supereigenfunction
`v(y) = 1 + sin²(π y)`). With the low-height lemma (`B7LowHeight`) and the Weil–Kloosterman
input this gives the uncentered power saving over all moduli `q ≤ N^θ`.

Zero `sorry`, zero `axiom`, zero `native_decide`.
-/

namespace B7SmallAngle

open Real Complex Finset
open SpecB7LargeBase B7WireCore B7FourierSplit B7LargeBaseWire B7LowHeight
open DigitSums.H1.Spec (heightAtLeast dnint)
open scoped Classical

set_option linter.unusedVariables false

/-! ### 1. Closed form of `φ_b` and elementary trigonometric bounds -/

lemma norm_spec_e_sub_one (x : ℝ) : ‖SpecB7LargeBase.e x - 1‖ = 2 * |Real.sin (π * x)| := by
  unfold SpecB7LargeBase.e
  have h : Complex.exp (2 * ↑π * Complex.I * ↑x) - 1 =
      Complex.exp (↑(π * x) * Complex.I) *
        (Complex.exp (↑(π * x) * Complex.I) - Complex.exp (↑(-(π * x)) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · congr 1; push_cast; ring
    · have : (↑(π * x) * Complex.I + ↑(-(π * x)) * Complex.I : ℂ) = 0 := by
        push_cast; ring
      rw [this, Complex.exp_zero]
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsin : Complex.exp (↑(π * x) * Complex.I) - Complex.exp (↑(-(π * x)) * Complex.I) =
      2 * Complex.I * ↑(Real.sin (π * x)) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hsin, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  simp

/-- Closed form: `b · φ_b(t) · |sin(π t)| = |sin(π b t)|`. -/
lemma phi_closed {b : ℕ} (hb : 1 ≤ b) (t : ℝ) :
    (b : ℝ) * phi b t * |Real.sin (π * t)| = |Real.sin (π * ((b : ℝ) * t))| := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have htel : (∑ z ∈ Finset.range b, SpecB7LargeBase.e ((z : ℝ) * t)) * (SpecB7LargeBase.e t - 1) =
      SpecB7LargeBase.e ((b : ℝ) * t) - 1 := by
    rw [Finset.sum_mul]
    have : ∀ z ∈ Finset.range b, SpecB7LargeBase.e ((z : ℝ) * t) * (SpecB7LargeBase.e t - 1) =
        SpecB7LargeBase.e (((z + 1 : ℕ) : ℝ) * t) - SpecB7LargeBase.e ((z : ℝ) * t) := by
      intro z _
      rw [mul_sub, mul_one, ← spec_e_add]; push_cast; ring_nf
    rw [Finset.sum_congr rfl this, Finset.sum_range_sub (fun z => SpecB7LargeBase.e ((z : ℝ) * t))]
    simp [SpecB7LargeBase.e]
  have hn := congrArg norm htel
  rw [norm_mul, norm_spec_e_sub_one, norm_spec_e_sub_one] at hn
  unfold phi Phi
  rw [norm_mul, norm_inv, Complex.norm_natCast, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hbpos),
    one_mul]
  linarith

lemma abs_sin_le_pi_dnint (x : ℝ) : |Real.sin (π * x)| ≤ π * dnint x := by
  unfold dnint
  have h : Real.sin (π * x) = Real.sin (π * (x - round x)) * Real.cos (π * (round x : ℝ)) := by
    have : π * x = π * (x - round x) + (round x : ℝ) * π := by ring
    rw [this, Real.sin_add, Real.sin_int_mul_pi, mul_zero, add_zero, mul_comm (round x : ℝ) π]
  rw [h, abs_mul]
  have hc : |Real.cos (π * (round x : ℝ))| ≤ 1 := Real.abs_cos_le_one _
  have hs : |Real.sin (π * (x - round x))| ≤ π * |x - round x| := by
    refine (Real.abs_sin_le_abs).trans ?_
    rw [abs_mul, abs_of_pos Real.pi_pos]
  calc |Real.sin (π * (x - round x))| * |Real.cos (π * (round x : ℝ))|
      ≤ |Real.sin (π * (x - round x))| * 1 := mul_le_mul_of_nonneg_left hc (abs_nonneg _)
    _ ≤ π * |x - round x| := by rw [mul_one]; exact hs

lemma dnint_ge_min {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : min x (1 - x) ≤ dnint x := by
  unfold dnint
  rcases le_or_gt (round x) 0 with h | h
  · have : (round x : ℝ) ≤ 0 := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    exact (min_le_left _ _).trans (by linarith)
  · have : (1 : ℝ) ≤ (round x : ℝ) := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]
    exact (min_le_right _ _).trans (by linarith)

/-! ### 2. Step A: the `L²` transfer operator against `v(y) = 1 + sin²(π y)` -/

/-- `u_d(y) = φ_b((y + d)/b)²`. -/
noncomputable def u (b : ℕ) (y : ℝ) (d : ℕ) : ℝ := phi b ((y + (d : ℝ)) / (b : ℝ)) ^ 2

/-- The supereigenfunction `v(y) = 1 + sin²(π y)`. -/
noncomputable def v (y : ℝ) : ℝ := 1 + Real.sin (π * y) ^ 2

lemma u_nonneg (b : ℕ) (y : ℝ) (d : ℕ) : 0 ≤ u b y d := sq_nonneg _

lemma u_le_one {b : ℕ} (hb : 1 ≤ b) (y : ℝ) (d : ℕ) : u b y d ≤ 1 := by
  unfold u
  have h1 := norm_Phi_le_one b hb ((y + (d : ℝ)) / (b : ℝ))
  have h0 := phi_nonneg b ((y + (d : ℝ)) / (b : ℝ))
  unfold phi at h0 ⊢
  nlinarith

lemma sum_u {b : ℕ} (hb : 1 ≤ b) (y : ℝ) : ∑ d ∈ Finset.range b, u b y d = 1 :=
  parseval_phi_unit hb y

lemma v_ge_one (y : ℝ) : 1 ≤ v y := by unfold v; nlinarith [sq_nonneg (Real.sin (π * y))]

lemma v_le_two (y : ℝ) : v y ≤ 2 := by
  unfold v; nlinarith [Real.sin_sq_le_one (π * y)]

/-- Twisted Parseval: `∑_{d<b} u_d(y) e((y+d)/b) = (b - 1 + e(y)) / b`. -/
theorem sum_u_e {b : ℕ} (hb : 1 ≤ b) (y : ℝ) :
    ∑ d ∈ Finset.range b, ((u b y d : ℝ) : ℂ) * SpecB7LargeBase.e ((y + (d : ℝ)) / (b : ℝ)) =
      (((b : ℂ) - 1) + SpecB7LargeBase.e y) / (b : ℂ) := by
  have hbC : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
    intro z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  -- expand each term as a double sum
  have hterm : ∀ d : ℕ, ((u b y d : ℝ) : ℂ) * SpecB7LargeBase.e ((y + (d : ℝ)) / (b : ℝ)) =
      ((b : ℂ)⁻¹) ^ 2 * ∑ z₁ ∈ Finset.range b, ∑ z₂ ∈ Finset.range b,
        DigitSums.H1.Spec.e ((((z₁ : ℤ) - (z₂ : ℤ) + 1 : ℤ) : ℝ) * y / (b : ℝ)) *
          DigitSums.H1.Spec.e ((d : ℝ) * (((z₁ : ℤ) - (z₂ : ℤ) + 1 : ℤ) : ℝ) / (b : ℝ)) := by
    intro d
    unfold u phi Phi
    rw [hnsq, map_mul, map_inv₀, map_natCast, map_sum]
    set A : ℕ → ℂ := fun z => SpecB7LargeBase.e ((z : ℝ) * ((y + (d : ℝ)) / (b : ℝ)))
    set E : ℂ := SpecB7LargeBase.e ((y + (d : ℝ)) / (b : ℝ))
    have hprod : (∑ z ∈ Finset.range b, A z) * (∑ z ∈ Finset.range b, starRingEnd ℂ (A z)) * E =
        ∑ z₁ ∈ Finset.range b, ∑ z₂ ∈ Finset.range b, A z₁ * starRingEnd ℂ (A z₂) * E := by
      rw [Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_mul]
    have h1 : (((b : ℂ)⁻¹) * ∑ z ∈ Finset.range b, A z) *
        (((b : ℂ)⁻¹) * ∑ z ∈ Finset.range b, starRingEnd ℂ (A z)) * E =
        ((b : ℂ)⁻¹) ^ 2 * ((∑ z ∈ Finset.range b, A z) *
          (∑ z ∈ Finset.range b, starRingEnd ℂ (A z)) * E) := by ring
    rw [h1, hprod]
    apply congrArg (((b : ℂ)⁻¹) ^ 2 * ·)
    refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => ?_
    simp only [A, E]
    simp_rw [spec_e_eq_H1_e]
    rw [DigitSums.H1.MiddleBlock.conj_e, ← DigitSums.H1.MiddleBlock.e_add',
      ← DigitSums.H1.MiddleBlock.e_add', ← DigitSums.H1.MiddleBlock.e_add']
    congr 1
    push_cast
    field_simp
    ring
  rw [Finset.sum_congr rfl fun d _ => hterm d, ← Finset.mul_sum]
  -- exchange sums and evaluate the inner geometric sum
  have hswap : (∑ d ∈ Finset.range b, ∑ z₁ ∈ Finset.range b, ∑ z₂ ∈ Finset.range b,
        DigitSums.H1.Spec.e ((((z₁ : ℤ) - (z₂ : ℤ) + 1 : ℤ) : ℝ) * y / (b : ℝ)) *
          DigitSums.H1.Spec.e ((d : ℝ) * (((z₁ : ℤ) - (z₂ : ℤ) + 1 : ℤ) : ℝ) / (b : ℝ))) =
      ∑ z₁ ∈ Finset.range b, ∑ z₂ ∈ Finset.range b,
        DigitSums.H1.Spec.e ((((z₁ : ℤ) - (z₂ : ℤ) + 1 : ℤ) : ℝ) * y / (b : ℝ)) *
          ∑ d ∈ Finset.range b,
            DigitSums.H1.Spec.e ((d : ℝ) * (((z₁ : ℤ) - (z₂ : ℤ) + 1 : ℤ) : ℝ) / (b : ℝ)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₂ _ => by rw [← Finset.mul_sum]
  rw [hswap]
  have hinner : ∀ z₁ ∈ Finset.range b,
      (∑ z₂ ∈ Finset.range b,
        DigitSums.H1.Spec.e ((((z₁ : ℤ) - (z₂ : ℤ) + 1 : ℤ) : ℝ) * y / (b : ℝ)) *
          ∑ d ∈ Finset.range b,
            DigitSums.H1.Spec.e ((d : ℝ) * (((z₁ : ℤ) - (z₂ : ℤ) + 1 : ℤ) : ℝ) / (b : ℝ))) =
      if z₁ + 1 < b then (b : ℂ) else (b : ℂ) * SpecB7LargeBase.e y := by
    intro z₁ hz₁
    rw [Finset.mem_range] at hz₁
    simp_rw [DigitSums.H1.MiddleBlock.orth b hb]
    split_ifs with hlt
    · rw [Finset.sum_eq_single (z₁ + 1)]
      · rw [if_pos (by push_cast; ring_nf; exact dvd_zero _)]
        have : ((((z₁ : ℤ) - ((z₁ + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ)) = 0 := by push_cast; ring
        rw [this]; simp [DigitSums.H1.Spec.e]
      · intro z₂ hz₂ hne
        rw [if_neg, mul_zero]
        intro hdvd
        rw [Finset.mem_range] at hz₂
        obtain ⟨k, hk⟩ := hdvd
        have hk0 : k = 0 ∨ k = 1 := by
          have h1 : (b : ℤ) * k ≤ (b : ℤ) := by
            have : ((z₁ : ℤ) - (z₂ : ℤ) + 1) ≤ b := by omega
            linarith
          have h2 : -(b : ℤ) < (b : ℤ) * k := by
            have : -(b : ℤ) < ((z₁ : ℤ) - (z₂ : ℤ) + 1) := by omega
            linarith
          have hbpos : (0 : ℤ) < b := by exact_mod_cast (by omega : 0 < b)
          rcases lt_trichotomy k 0 with hk' | hk' | hk'
          · nlinarith
          · omega
          · rcases lt_or_eq_of_le (show 1 ≤ k by omega) with hk'' | hk''
            · nlinarith
            · omega
        rcases hk0 with hk0 | hk0
        · subst hk0; apply hne; omega
        · subst hk0; omega
      · intro h; exfalso; apply h; rw [Finset.mem_range]; omega
    · have hz₁eq : z₁ = b - 1 := by omega
      rw [Finset.sum_eq_single 0]
      · rw [if_pos ⟨1, by push_cast; omega⟩]
        have : ((((z₁ : ℤ) - ((0 : ℕ) : ℤ) + 1 : ℤ) : ℝ)) * y / (b : ℝ) = y := by
          rw [hz₁eq]; push_cast
          rw [Nat.cast_sub hb]; push_cast; field_simp; ring
        rw [this, spec_e_eq_H1_e]; ring
      · intro z₂ hz₂ hne
        rw [if_neg, mul_zero]
        intro hdvd
        rw [Finset.mem_range] at hz₂
        obtain ⟨k, hk⟩ := hdvd
        have hbpos : (0 : ℤ) < b := by exact_mod_cast (by omega : 0 < b)
        have hz2pos : 1 ≤ z₂ := Nat.pos_of_ne_zero hne
        have h1 : (b : ℤ) * k < (b : ℤ) := by
          have : ((z₁ : ℤ) - (z₂ : ℤ) + 1) < b := by omega
          linarith
        have h2 : 0 < (b : ℤ) * k := by
          have : 0 < ((z₁ : ℤ) - (z₂ : ℤ) + 1) := by omega
          linarith
        rcases lt_trichotomy k 0 with hk' | hk' | hk'
        · nlinarith
        · subst hk'; omega
        · nlinarith
      · intro h; exfalso; apply h; rw [Finset.mem_range]; omega
  rw [Finset.sum_congr rfl hinner]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hc1 : ((Finset.range b).filter (fun z₁ => z₁ + 1 < b)).card = b - 1 := by
    have : (Finset.range b).filter (fun z₁ => z₁ + 1 < b) = Finset.range (b - 1) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this, Finset.card_range]
  have hc2 : ((Finset.range b).filter (fun z₁ => ¬ (z₁ + 1 < b))).card = 1 := by
    have : (Finset.range b).filter (fun z₁ => ¬ (z₁ + 1 < b)) = {b - 1} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
    rw [this, Finset.card_singleton]
  rw [hc1, hc2, Nat.cast_sub hb]
  field_simp
  push_cast
  ring

/-- **Step A** (`η = 0`): `∑_d u_d(y) v((y+d)/b - δ) ≤ 1 + (3/4) sin²(π y) + 2 sin²(π δ)`. -/
theorem stepA {b : ℕ} (hb : 2 ≤ b) (y δ : ℝ) :
    ∑ d ∈ Finset.range b, u b y d * v ((y + (d : ℝ)) / (b : ℝ) - δ) ≤
      1 + (3 / 4) * Real.sin (π * y) ^ 2 + 2 * Real.sin (π * δ) ^ 2 := by
  have hb1 : 1 ≤ b := by omega
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < (b : ℝ) := by linarith
  -- v = 3/2 - cos(2π z)/2
  have hv : ∀ z : ℝ, v z = 3 / 2 - Real.cos (2 * (π * z)) / 2 := by
    intro z; unfold v; rw [Real.cos_two_mul, Real.cos_sq']; ring
  have hcos_re : ∀ z : ℝ, Real.cos (2 * (π * z)) = (SpecB7LargeBase.e z).re := by
    intro z; rw [B7LowHeight.spec_e_re]; ring_nf
  -- the cosine sum equals the real part of the twisted Parseval sum
  have hsumcos : ∑ d ∈ Finset.range b, u b y d * Real.cos (2 * (π * ((y + (d : ℝ)) / (b : ℝ) - δ))) =
      (((b : ℝ) - 1) * Real.cos (2 * (π * δ)) + Real.cos (2 * (π * (y - δ)))) / (b : ℝ) := by
    have hc : ∑ d ∈ Finset.range b, ((u b y d : ℝ) : ℂ) *
          SpecB7LargeBase.e ((y + (d : ℝ)) / (b : ℝ) - δ) =
        SpecB7LargeBase.e (-δ) * ((((b : ℂ) - 1) + SpecB7LargeBase.e y) / (b : ℂ)) := by
      rw [← sum_u_e hb1 y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [sub_eq_add_neg, spec_e_add]; ring
    have hre := congrArg Complex.re hc
    rw [Complex.re_sum] at hre
    have hl : ∀ d ∈ Finset.range b, (((u b y d : ℝ) : ℂ) *
        SpecB7LargeBase.e ((y + (d : ℝ)) / (b : ℝ) - δ)).re =
        u b y d * Real.cos (2 * (π * ((y + (d : ℝ)) / (b : ℝ) - δ))) := by
      intro d _
      rw [Complex.re_ofReal_mul, hcos_re]
    rw [Finset.sum_congr rfl hl] at hre
    rw [hre]
    have hR : SpecB7LargeBase.e (-δ) * ((((b : ℂ) - 1) + SpecB7LargeBase.e y) / (b : ℂ)) =
        ((((b : ℝ) - 1 : ℝ) : ℂ) * SpecB7LargeBase.e (-δ) + SpecB7LargeBase.e (y - δ)) *
          ((((b : ℝ))⁻¹ : ℝ) : ℂ) := by
      rw [show y - δ = y + -δ by ring, spec_e_add]
      push_cast
      field_simp
    rw [hR, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.add_re, Complex.re_ofReal_mul, ← hcos_re, ← hcos_re]
    rw [show 2 * (π * -δ) = -(2 * (π * δ)) by ring, Real.cos_neg, div_eq_mul_inv]
  -- rewrite the left side
  have hL : ∑ d ∈ Finset.range b, u b y d * v ((y + (d : ℝ)) / (b : ℝ) - δ) =
      3 / 2 - (((b : ℝ) - 1) * Real.cos (2 * (π * δ)) + Real.cos (2 * (π * (y - δ)))) / (2 * (b : ℝ)) := by
    have : ∀ d ∈ Finset.range b, u b y d * v ((y + (d : ℝ)) / (b : ℝ) - δ) =
        (3 / 2) * u b y d - (1 / 2) * (u b y d * Real.cos (2 * (π * ((y + (d : ℝ)) / (b : ℝ) - δ)))) := by
      intro d _; rw [hv]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_u hb1, hsumcos]
    field_simp
  rw [hL]
  -- trigonometric inequality
  set sδ := Real.sin (π * δ)
  set cδ := Real.cos (π * δ)
  set sy := Real.sin (π * y)
  set cy := Real.cos (π * y)
  have h2δ : Real.cos (2 * (π * δ)) = 1 - 2 * sδ ^ 2 := by rw [Real.cos_two_mul, Real.cos_sq']; ring
  have hyδ : Real.cos (2 * (π * (y - δ))) =
      (1 - 2 * sy ^ 2) * (1 - 2 * sδ ^ 2) + (2 * sy * cy) * (2 * sδ * cδ) := by
    rw [show 2 * (π * (y - δ)) = 2 * (π * y) - 2 * (π * δ) by ring, Real.cos_sub,
      Real.cos_two_mul, Real.cos_two_mul, Real.sin_two_mul, Real.sin_two_mul, Real.cos_sq',
      Real.cos_sq']
    ring
  rw [h2δ, hyδ]
  have hcc : |cy * cδ| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
  have hcross : -(sy * sδ * (cy * cδ)) ≤ |sy| * |sδ| := by
    have : |sy * sδ * (cy * cδ)| ≤ |sy| * |sδ| := by
      rw [abs_mul, abs_mul]
      calc |sy| * |sδ| * |cy * cδ| ≤ |sy| * |sδ| * 1 :=
            mul_le_mul_of_nonneg_left hcc (by positivity)
        _ = |sy| * |sδ| := mul_one _
    linarith [neg_abs_le (sy * sδ * (cy * cδ))]
  have hamgm : 4 * (|sy| * |sδ|) ≤ sy ^ 2 + 4 * sδ ^ 2 := by
    nlinarith [sq_nonneg (|sy| - 2 * |sδ|), sq_abs sy, sq_abs sδ]
  have hkey : 3 / 2 - (((b : ℝ) - 1) * (1 - 2 * sδ ^ 2) +
      ((1 - 2 * sy ^ 2) * (1 - 2 * sδ ^ 2) + 2 * sy * cy * (2 * sδ * cδ))) / (2 * (b : ℝ)) =
      1 + sδ ^ 2 + (2 * sy ^ 2 - 4 * sy ^ 2 * sδ ^ 2 - 4 * (sy * sδ * (cy * cδ))) / (2 * (b : ℝ)) := by
    field_simp; ring
  rw [hkey]
  have hfrac : (2 * sy ^ 2 - 4 * sy ^ 2 * sδ ^ 2 - 4 * (sy * sδ * (cy * cδ))) / (2 * (b : ℝ)) ≤
      (3 / 4) * sy ^ 2 + sδ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 2 * sy ^ 2 - 4 * sy ^ 2 * sδ ^ 2 - 4 * (sy * sδ * (cy * cδ)) ≤ 3 * sy ^ 2 + 4 * sδ ^ 2 := by
      nlinarith [sq_nonneg (sy * sδ)]
    have h2 : 3 * sy ^ 2 + 4 * sδ ^ 2 ≤ ((3 / 4) * sy ^ 2 + sδ ^ 2) * (2 * (b : ℝ)) := by
      nlinarith [sq_nonneg sy, sq_nonneg sδ]
    linarith
  linarith

/-! ### 3. Step B: the `η`-perturbation -/

lemma y_mul_exp_neg_le {y : ℝ} (hy : 0 ≤ y) : y * Real.exp (-y) ≤ 1 := B7LowHeight.mul_exp_neg_le hy

/-- `x^{1-a} - x ≤ 8 a x^{3/4}` on `[0, 1]` for `0 ≤ a ≤ 1/8`. -/
lemma rpow_sub_self_le_34 {x a : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 8) :
    x ^ (1 - a) - x ≤ 8 * a * x ^ (3 / 4 : ℝ) := by
  rcases eq_or_lt_of_le hx0 with hx | hx
  · subst hx
    rw [Real.zero_rpow (by linarith), Real.zero_rpow (by norm_num)]; simp
  set ℓ := Real.log x with hℓ
  have hℓ0 : ℓ ≤ 0 := Real.log_nonpos hx0 hx1
  have hA : x ^ (1 - a) = Real.exp (ℓ * (1 - a)) := by rw [Real.rpow_def_of_pos hx]
  have hB : x ^ (3 / 4 : ℝ) = Real.exp (ℓ * (3 / 4)) := by rw [Real.rpow_def_of_pos hx]
  have hC : Real.exp ℓ = x := Real.exp_log hx
  have h1 : Real.exp (ℓ * (1 - a)) - Real.exp ℓ =
      Real.exp (ℓ * (3 / 4)) * (Real.exp (ℓ * (1 / 4 - a)) * (1 - Real.exp (a * ℓ))) := by
    have e1 : Real.exp (ℓ * (3 / 4)) * (Real.exp (ℓ * (1 / 4 - a)) * (1 - Real.exp (a * ℓ))) =
        Real.exp (ℓ * (3 / 4) + ℓ * (1 / 4 - a)) -
          Real.exp (ℓ * (3 / 4) + ℓ * (1 / 4 - a) + a * ℓ) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
    rw [e1]
    congr 1 <;> congr 1 <;> ring
  have h2 : 1 - Real.exp (a * ℓ) ≤ -(a * ℓ) := by linarith [Real.add_one_le_exp (a * ℓ)]
  have h3 : Real.exp (ℓ * (1 / 4 - a)) ≤ Real.exp (ℓ / 8) := by
    apply Real.exp_le_exp.mpr; nlinarith
  have h4 : Real.exp (ℓ / 8) * (-ℓ) ≤ 8 := by
    have := y_mul_exp_neg_le (show 0 ≤ -ℓ / 8 by linarith)
    have he : Real.exp (-(-ℓ / 8)) = Real.exp (ℓ / 8) := by ring_nf
    rw [he] at this; nlinarith
  have hE := Real.exp_pos (ℓ * (3 / 4))
  have hE2 := Real.exp_pos (ℓ * (1 / 4 - a))
  have h5 : Real.exp (ℓ * (1 / 4 - a)) * (1 - Real.exp (a * ℓ)) ≤ 8 * a := by
    calc Real.exp (ℓ * (1 / 4 - a)) * (1 - Real.exp (a * ℓ))
        ≤ Real.exp (ℓ * (1 / 4 - a)) * (-(a * ℓ)) := mul_le_mul_of_nonneg_left h2 hE2.le
      _ ≤ Real.exp (ℓ / 8) * (-(a * ℓ)) :=
          mul_le_mul_of_nonneg_right h3 (by nlinarith)
      _ = a * (Real.exp (ℓ / 8) * (-ℓ)) := by ring
      _ ≤ a * 8 := mul_le_mul_of_nonneg_left h4 ha0
      _ = 8 * a := by ring
  have key : Real.exp (ℓ * (1 - a)) - Real.exp ℓ ≤ 8 * a * Real.exp (ℓ * (3 / 4)) := by
    rw [h1]
    calc Real.exp (ℓ * (3 / 4)) * (Real.exp (ℓ * (1 / 4 - a)) * (1 - Real.exp (a * ℓ)))
        ≤ Real.exp (ℓ * (3 / 4)) * (8 * a) := mul_le_mul_of_nonneg_left h5 hE.le
      _ = 8 * a * Real.exp (ℓ * (3 / 4)) := by ring
  rw [hA, hB]
  linarith

/-- Near `1`: `x^{1-a} - x ≤ (5/2) a (1 - x)` for `2/5 ≤ x ≤ 1`, `0 ≤ a ≤ 1`. -/
lemma rpow_sub_self_le_near_one {x a : ℝ} (hx : 2 / 5 ≤ x) (hx1 : x ≤ 1) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) : x ^ (1 - a) - x ≤ (5 / 2) * a * (1 - x) := by
  have hxpos : 0 < x := by linarith
  set ℓ := Real.log x with hℓ
  have hℓ0 : ℓ ≤ 0 := Real.log_nonpos hxpos.le hx1
  have hsplit : x ^ (1 - a) = x * Real.exp (-(a * ℓ)) := by
    rw [Real.rpow_def_of_pos hxpos, show ℓ * (1 - a) = ℓ + -(a * ℓ) by ring, Real.exp_add,
      Real.exp_log hxpos]
  rw [hsplit]
  set z := -(a * ℓ) with hz
  have hz0 : 0 ≤ z := by nlinarith
  have hez : Real.exp z - 1 ≤ z * Real.exp z := by
    have := Real.add_one_le_exp (-z)
    have hpos := Real.exp_pos z
    have hmul : Real.exp (-z) * Real.exp z = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  have hexpz : Real.exp z ≤ 1 / x := by
    have : Real.exp z = x ^ (-a) := by
      rw [Real.rpow_def_of_pos hxpos]; congr 1; rw [hz]; ring
    rw [this, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hxpos hx1 (by linarith)
  have hlog : -ℓ ≤ 1 / x - 1 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 / x by positivity)
    rw [one_div, Real.log_inv] at this
    rw [one_div]; linarith
  have hzle : z ≤ a * (1 / x - 1) := by rw [hz]; nlinarith
  calc x * Real.exp z - x = x * (Real.exp z - 1) := by ring
    _ ≤ x * (z * Real.exp z) := mul_le_mul_of_nonneg_left hez hxpos.le
    _ ≤ x * (z * (1 / x)) := by
        apply mul_le_mul_of_nonneg_left _ hxpos.le
        exact mul_le_mul_of_nonneg_left hexpz hz0
    _ = z := by field_simp
    _ ≤ a * (1 / x - 1) := hzle
    _ = a * ((1 - x) / x) := by field_simp
    _ ≤ a * ((1 - x) / (2 / 5)) := by
        apply mul_le_mul_of_nonneg_left _ ha0
        exact div_le_div_of_nonneg_left (by linarith) (by norm_num) hx
    _ = (5 / 2) * a * (1 - x) := by ring

/-- `∑_{k ≤ n} 1/(k √k) + 2/√n ≤ 3` for `n ≥ 1`. -/
lemma sum_inv_k_sqrt_aux (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n, 1 / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) +
      2 / Real.sqrt (n : ℝ) ≤ 3 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp
      norm_num
    · have ih' := ih hpos
      rw [Finset.sum_range_succ]
      set p := Real.sqrt (n : ℝ)
      set q := Real.sqrt ((n + 1 : ℕ) : ℝ)
      have hp : 0 < p := Real.sqrt_pos.mpr (by exact_mod_cast hpos)
      have hq : 0 < q := Real.sqrt_pos.mpr (by positivity)
      have hp2 : p ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
      have hq2 : q ^ 2 = ((n + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
      have hq2' : q ^ 2 = p ^ 2 + 1 := by rw [hq2, hp2]; push_cast; ring
      have hpq : p < q := by nlinarith
      have hkey : 1 / (((n + 1 : ℕ) : ℝ) * q) + 2 / q ≤ 2 / p := by
        rw [← hq2]
        have hd : (q - p) * (q + p) = 1 := by nlinarith
        have hqp : 0 < q - p := by linarith
        have hm1 : p * (q + p) ≤ 2 * q ^ 2 := by nlinarith
        have hm2 : p ≤ 2 * q ^ 2 * (q - p) := by
          have := mul_le_mul_of_nonneg_right hm1 hqp.le
          nlinarith
        have hmain : p * (1 + 2 * q ^ 2) ≤ 2 * q ^ 3 := by nlinarith
        rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) hp]
        nlinarith [mul_le_mul_of_nonneg_left hmain hq.le]
      linarith

lemma sum_inv_k_sqrt_le (n : ℕ) :
    ∑ k ∈ Finset.range n, 1 / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤ 3 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · have := sum_inv_k_sqrt_aux n h
    have : 0 ≤ 2 / Real.sqrt (n : ℝ) := by positivity
    linarith

lemma phi_zero_eq_one {b : ℕ} (hb : 1 ≤ b) : phi b 0 = 1 := by
  have hb0 : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold phi Phi
  simp [SpecB7LargeBase.e, hb0]

/-- `u₀(y) ≥ 2/5` for `|y| ≤ 1/2`. -/
lemma u_zero_ge {b : ℕ} (hb : 1 ≤ b) {y : ℝ} (hy : |y| ≤ 1 / 2) : 2 / 5 ≤ u b y 0 := by
  unfold u
  simp only [Nat.cast_zero, add_zero]
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  rcases eq_or_ne y 0 with h0 | h0
  · subst h0; rw [zero_div, phi_zero_eq_one hb]; norm_num
  have hcl := phi_closed hb (y / (b : ℝ))
  rw [show (b : ℝ) * (y / (b : ℝ)) = y by field_simp] at hcl
  have hsin_le : |Real.sin (π * (y / (b : ℝ)))| ≤ π * |y| / (b : ℝ) := by
    refine (Real.abs_sin_le_abs).trans (le_of_eq ?_)
    rw [abs_mul, abs_div, abs_of_pos Real.pi_pos, abs_of_pos hbpos]; ring
  have hjordan : 2 * |y| ≤ |Real.sin (π * y)| := by
    have := DigitSums.H1.IntervalFourierAux.abs_sin_ge y
    have hdn : |y| ≤ dnint y := by
      unfold dnint
      have hy' := abs_le.mp hy
      rcases lt_trichotomy (round y) 0 with hn | hn | hn
      · have : (round y : ℝ) ≤ -1 := by exact_mod_cast (show round y ≤ -1 by omega)
        rw [abs_of_nonneg (show (0 : ℝ) ≤ y - (round y : ℝ) by linarith)]; linarith
      · rw [hn]; simp
      · have : (1 : ℝ) ≤ (round y : ℝ) := by exact_mod_cast hn
        rw [abs_of_nonpos (show y - (round y : ℝ) ≤ 0 by linarith)]; linarith
    linarith
  have hφ0 := phi_nonneg b (y / (b : ℝ))
  have hy0 : 0 < |y| := abs_pos.mpr h0
  have hφ : 2 / π ≤ phi b (y / (b : ℝ)) := by
    have h1 : 2 * |y| ≤ (b : ℝ) * phi b (y / (b : ℝ)) * (π * |y| / (b : ℝ)) := by
      calc 2 * |y| ≤ |Real.sin (π * y)| := hjordan
        _ = (b : ℝ) * phi b (y / (b : ℝ)) * |Real.sin (π * (y / (b : ℝ)))| := hcl.symm
        _ ≤ (b : ℝ) * phi b (y / (b : ℝ)) * (π * |y| / (b : ℝ)) :=
            mul_le_mul_of_nonneg_left hsin_le (by positivity)
    have h2 : (b : ℝ) * phi b (y / (b : ℝ)) * (π * |y| / (b : ℝ)) = phi b (y / (b : ℝ)) * π * |y| := by
      field_simp
    rw [h2] at h1
    rw [div_le_iff₀ Real.pi_pos]
    nlinarith
  have hpi : π < 3.15 := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have h4 : (2 / π) ^ 2 ≤ phi b (y / (b : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hφ 2
  have h5 : 2 / 5 ≤ (2 / π) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]; nlinarith
  linarith

/-- For `|y| ≤ 1/2` and `1 ≤ d < b`: `φ_b((y+d)/b) · min(d, b-d) ≤ |sin(π y)|`. -/
lemma phi_mul_min_le {b : ℕ} (hb : 2 ≤ b) {y : ℝ} (hy : |y| ≤ 1 / 2) {d : ℕ} (hd1 : 1 ≤ d)
    (hdb : d < b) :
    phi b ((y + (d : ℝ)) / (b : ℝ)) * min (d : ℝ) ((b : ℝ) - d) ≤ |Real.sin (π * y)| := by
  have hb1 : 1 ≤ b := by omega
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  set t := (y + (d : ℝ)) / (b : ℝ)
  have hcl := phi_closed hb1 t
  have hbt : (b : ℝ) * t = y + (d : ℝ) := by simp only [t]; field_simp
  rw [hbt] at hcl
  have hsd : |Real.sin (π * (y + (d : ℝ)))| = |Real.sin (π * y)| := by
    rw [mul_add, show π * (d : ℝ) = (d : ℝ) * π by ring, Real.sin_add_nat_mul_pi, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [hsd] at hcl
  have hyl : -(1 / 2) ≤ y := by linarith [neg_abs_le y]
  have hyu : y ≤ 1 / 2 := by linarith [le_abs_self y]
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hdbR : (d : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hdb
  have ht0 : 0 ≤ t := by simp only [t]; apply div_nonneg <;> linarith
  have ht1 : t ≤ 1 := by simp only [t]; rw [div_le_one hbpos]; linarith
  have hdn := dnint_ge_min ht0 ht1
  have hsin := DigitSums.H1.IntervalFourierAux.abs_sin_ge t
  have hφ0 := phi_nonneg b t
  -- b * min(t, 1 - t) ≥ min(d, b - d) / 2
  have hmin : min (d : ℝ) ((b : ℝ) - d) ≤ 2 * ((b : ℝ) * min t (1 - t)) := by
    have hbt' : (b : ℝ) * (1 - t) = (b : ℝ) - y - d := by simp only [t]; field_simp; ring
    rw [mul_min_of_nonneg _ _ hbpos.le, hbt, hbt', mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    have hm1 := min_le_left (d : ℝ) ((b : ℝ) - d)
    have hm2 := min_le_right (d : ℝ) ((b : ℝ) - d)
    exact le_min (by linarith) (by linarith)
  calc phi b t * min (d : ℝ) ((b : ℝ) - d) ≤ phi b t * (2 * ((b : ℝ) * min t (1 - t))) :=
        mul_le_mul_of_nonneg_left hmin hφ0
    _ = (b : ℝ) * phi b t * (2 * min t (1 - t)) := by ring
    _ ≤ (b : ℝ) * phi b t * |Real.sin (π * t)| := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ = |Real.sin (π * y)| := hcl

/-- `(φ²)^{3/4} = φ √φ` for `φ ≥ 0`. -/
lemma sq_rpow_34 {φ : ℝ} (hφ : 0 ≤ φ) : (φ ^ 2) ^ (3 / 4 : ℝ) = φ * Real.sqrt φ := by
  rcases eq_or_lt_of_le hφ with h | h
  · subst h; simp
  rw [← Real.rpow_natCast φ 2, ← Real.rpow_mul hφ, Real.sqrt_eq_rpow]
  rw [show ((2 : ℕ) : ℝ) * (3 / 4 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h, Real.rpow_one]

/-- Young-type split: `96 a τ³ ≤ τ⁴/8 + C a⁴`. -/
lemma young_split {a τ : ℝ} (ha : 0 ≤ a) (hτ : 0 ≤ τ) :
    96 * a * τ ^ 3 ≤ τ ^ 4 / 8 + 96 * 768 ^ 3 * a ^ 4 := by
  rcases le_or_gt (768 * a) τ with h | h
  · have : 96 * a ≤ τ / 8 := by linarith
    have hτ3 : 0 ≤ τ ^ 3 := pow_nonneg hτ 3
    have : 96 * a * τ ^ 3 ≤ τ / 8 * τ ^ 3 := mul_le_mul_of_nonneg_right this hτ3
    have h4 : 0 ≤ 96 * 768 ^ 3 * a ^ 4 := by positivity
    nlinarith
  · have hτ3 : τ ^ 3 ≤ (768 * a) ^ 3 := pow_le_pow_left₀ hτ h.le 3
    have : 96 * a * τ ^ 3 ≤ 96 * a * (768 * a) ^ 3 := mul_le_mul_of_nonneg_left hτ3 (by positivity)
    have h4 : 0 ≤ τ ^ 4 / 8 := by positivity
    nlinarith

/-- Constant of Step B. -/
noncomputable def C₁ : ℝ := 96 * 768 ^ 3

/-- **Step B on `|y| ≤ 1/2`**: `2 ∑_d (u_d^{1-a} - u_d) ≤ (1/4) sin²(π y) + C₁ a⁴`. -/
theorem stepB_local {b : ℕ} (hb : 2 ≤ b) {y : ℝ} (hy : |y| ≤ 1 / 2) {a : ℝ} (ha0 : 0 ≤ a)
    (ha : a ≤ 1 / 240) :
    2 * ∑ d ∈ Finset.range b, ((u b y d) ^ (1 - a) - u b y d) ≤
      (1 / 4) * Real.sin (π * y) ^ 2 + C₁ * a ^ 4 := by
  have hb1 : 1 ≤ b := by omega
  set σ := |Real.sin (π * y)| with hσ
  have hσ0 : 0 ≤ σ := abs_nonneg _
  have hσ2 : σ ^ 2 = Real.sin (π * y) ^ 2 := sq_abs _
  obtain ⟨n, hn⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
  -- weights m_d
  set f : ℕ → ℝ := fun k => 1 / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ))
  have hf0 : ∀ k, 0 ≤ f k := fun k => by simp only [f]; positivity
  -- per-digit bounds for d = x + 1, x < n
  have hdigit : ∀ x ∈ Finset.range n,
      u b y (x + 1) ≤ σ ^ 2 * (f x + f (n - 1 - x)) ∧
      (u b y (x + 1)) ^ (1 - a) - u b y (x + 1) ≤ 8 * a * (σ * Real.sqrt σ) * (f x + f (n - 1 - x)) := by
    intro x hx
    rw [Finset.mem_range] at hx
    have hd1 : 1 ≤ x + 1 := by omega
    have hdb : x + 1 < b := by omega
    have hφm := phi_mul_min_le hb hy hd1 hdb
    set φ := phi b ((y + ((x + 1 : ℕ) : ℝ)) / (b : ℝ))
    have hφ0 : 0 ≤ φ := phi_nonneg _ _
    set m := min ((x + 1 : ℕ) : ℝ) ((b : ℝ) - ((x + 1 : ℕ) : ℝ))
    have hm1 : 1 ≤ m := by
      apply le_min
      · exact_mod_cast hd1
      · have : ((x + 1 : ℕ) : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hdb
        linarith
    have hmpos : 0 < m := by linarith
    have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmpos
    have hsm1 : Real.sqrt m ≤ m := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    -- 1/(m √m) ≤ f x + f (n-1-x)
    have hinvm : 1 / (m * Real.sqrt m) ≤ f x + f (n - 1 - x) := by
      have hbx : (b : ℝ) - ((x + 1 : ℕ) : ℝ) = (((n - 1 - x) + 1 : ℕ) : ℝ) := by
        rw [hn]; push_cast; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rcases min_choice ((x + 1 : ℕ) : ℝ) ((b : ℝ) - ((x + 1 : ℕ) : ℝ)) with hmc | hmc
      · have : 1 / (m * Real.sqrt m) = f x := by
          simp only [f]; rw [show m = ((x + 1 : ℕ) : ℝ) from hmc]
        rw [this]; linarith [hf0 (n - 1 - x)]
      · have : 1 / (m * Real.sqrt m) = f (n - 1 - x) := by
          simp only [f]; rw [show m = (((n - 1 - x) + 1 : ℕ) : ℝ) from hmc.trans hbx]
        rw [this]; linarith [hf0 x]
    have hφle : φ ≤ σ / m := by rw [le_div_iff₀ hmpos]; linarith
    have hφσ : φ * m ≤ σ := hφm
    constructor
    · -- u ≤ σ² / (m √m)
      have h1 : φ ^ 2 ≤ (σ / m) ^ 2 := pow_le_pow_left₀ hφ0 hφle 2
      have h2 : (σ / m) ^ 2 ≤ σ ^ 2 * (1 / (m * Real.sqrt m)) := by
        rw [div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : m * Real.sqrt m ≤ m ^ 2 := by nlinarith
        nlinarith [sq_nonneg σ]
      calc u b y (x + 1) = φ ^ 2 := rfl
        _ ≤ σ ^ 2 * (1 / (m * Real.sqrt m)) := h1.trans h2
        _ ≤ σ ^ 2 * (f x + f (n - 1 - x)) := mul_le_mul_of_nonneg_left hinvm (sq_nonneg σ)
    · have hu0 : 0 ≤ u b y (x + 1) := u_nonneg _ _ _
      have hu1 : u b y (x + 1) ≤ 1 := u_le_one hb1 _ _
      have h1 := rpow_sub_self_le_34 hu0 hu1 ha0 (by linarith)
      have h2 : (u b y (x + 1)) ^ (3 / 4 : ℝ) ≤ σ * Real.sqrt σ * (1 / (m * Real.sqrt m)) := by
        rw [show u b y (x + 1) = φ ^ 2 from rfl, sq_rpow_34 hφ0]
        have hs : Real.sqrt φ ≤ Real.sqrt (σ / m) := Real.sqrt_le_sqrt hφle
        rw [Real.sqrt_div hσ0] at hs
        calc φ * Real.sqrt φ ≤ (σ / m) * (Real.sqrt σ / Real.sqrt m) :=
              mul_le_mul hφle hs (Real.sqrt_nonneg _) (by positivity)
          _ = σ * Real.sqrt σ * (1 / (m * Real.sqrt m)) := by field_simp
      calc (u b y (x + 1)) ^ (1 - a) - u b y (x + 1) ≤ 8 * a * (u b y (x + 1)) ^ (3 / 4 : ℝ) := h1
        _ ≤ 8 * a * (σ * Real.sqrt σ * (1 / (m * Real.sqrt m))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ 8 * a * (σ * Real.sqrt σ * (f x + f (n - 1 - x))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left hinvm (by positivity)
        _ = 8 * a * (σ * Real.sqrt σ) * (f x + f (n - 1 - x)) := by ring
  -- the weight sum is ≤ 6
  have hwsum : ∑ x ∈ Finset.range n, (f x + f (n - 1 - x)) ≤ 6 := by
    rw [Finset.sum_add_distrib, Finset.sum_range_reflect f n]
    have := sum_inv_k_sqrt_le n
    linarith
  have hw0 : 0 ≤ ∑ x ∈ Finset.range n, (f x + f (n - 1 - x)) :=
    Finset.sum_nonneg fun x _ => add_nonneg (hf0 x) (hf0 _)
  -- split off d = 0
  rw [hn, Finset.sum_range_succ']
  rw [← hn]
  have hsumu := sum_u hb1 y
  rw [hn, Finset.sum_range_succ'] at hsumu
  rw [← hn] at hsumu
  have hu0ge := u_zero_ge hb1 hy
  have hu0le := u_le_one hb1 y 0
  have hd0 := rpow_sub_self_le_near_one hu0ge hu0le ha0 (by linarith)
  have hrest_u : 1 - u b y 0 ≤ σ ^ 2 * 6 := by
    have : 1 - u b y 0 = ∑ x ∈ Finset.range n, u b y (x + 1) := by linarith
    rw [this]
    calc ∑ x ∈ Finset.range n, u b y (x + 1) ≤ ∑ x ∈ Finset.range n, σ ^ 2 * (f x + f (n - 1 - x)) :=
          Finset.sum_le_sum fun x hx => (hdigit x hx).1
      _ = σ ^ 2 * ∑ x ∈ Finset.range n, (f x + f (n - 1 - x)) := by rw [Finset.mul_sum]
      _ ≤ σ ^ 2 * 6 := mul_le_mul_of_nonneg_left hwsum (sq_nonneg σ)
  have hrest : ∑ x ∈ Finset.range n, ((u b y (x + 1)) ^ (1 - a) - u b y (x + 1)) ≤
      8 * a * (σ * Real.sqrt σ) * 6 := by
    calc _ ≤ ∑ x ∈ Finset.range n, 8 * a * (σ * Real.sqrt σ) * (f x + f (n - 1 - x)) :=
          Finset.sum_le_sum fun x hx => (hdigit x hx).2
      _ = 8 * a * (σ * Real.sqrt σ) * ∑ x ∈ Finset.range n, (f x + f (n - 1 - x)) := by
          rw [Finset.mul_sum]
      _ ≤ 8 * a * (σ * Real.sqrt σ) * 6 := mul_le_mul_of_nonneg_left hwsum (by positivity)
  -- Young on the d ≥ 1 part
  set τ := Real.sqrt σ
  have hτ0 : 0 ≤ τ := Real.sqrt_nonneg _
  have hτ2 : τ ^ 2 = σ := Real.sq_sqrt hσ0
  have hy3 : 96 * a * τ ^ 3 ≤ τ ^ 4 / 8 + 96 * 768 ^ 3 * a ^ 4 := young_split ha0 hτ0
  have hστ : σ * τ = τ ^ 3 := by rw [← hτ2]; ring
  have hσ4 : σ ^ 2 = τ ^ 4 := by rw [← hτ2]; ring
  simp only [C₁]
  rw [← hσ2]
  have hd0' : (u b y 0) ^ (1 - a) - u b y 0 ≤ (5 / 2) * a * (σ ^ 2 * 6) :=
    hd0.trans (mul_le_mul_of_nonneg_left hrest_u (by positivity))
  have h30 : 2 * ((5 / 2) * a * (σ ^ 2 * 6)) ≤ σ ^ 2 / 8 := by
    nlinarith [sq_nonneg σ]
  rw [hστ] at hrest
  nlinarith

/-! ### 4. Periodic extension of Step B, and Step C -/

/-- Step-B sum `SB(y) = ∑_d (u_d(y)^{1-a} - u_d(y))`. -/
noncomputable def SB (b : ℕ) (a y : ℝ) : ℝ := ∑ d ∈ Finset.range b, ((u b y d) ^ (1 - a) - u b y d)

lemma u_shift_one {b : ℕ} (y : ℝ) (d : ℕ) : u b (y + 1) d = u b y (d + 1) := by
  unfold u; congr 2; push_cast; ring

lemma u_top {b : ℕ} (hb : 1 ≤ b) (y : ℝ) : u b y b = u b y 0 := by
  unfold u
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have : (y + (b : ℝ)) / (b : ℝ) = (y + ((0 : ℕ) : ℝ)) / (b : ℝ) + ((1 : ℤ) : ℝ) := by
    push_cast; field_simp; ring
  rw [this, B7FourierSplit.phi_add_int]

lemma SB_add_one {b : ℕ} (hb : 1 ≤ b) (a y : ℝ) : SB b a (y + 1) = SB b a y := by
  unfold SB
  simp_rw [u_shift_one]
  set g : ℕ → ℝ := fun d => (u b y d) ^ (1 - a) - u b y d
  have h1 := Finset.sum_range_succ' g b
  have h2 := Finset.sum_range_succ g b
  have hgb : g b = g 0 := by simp only [g]; rw [u_top hb]
  show ∑ d ∈ Finset.range b, g (d + 1) = ∑ d ∈ Finset.range b, g d
  linarith

lemma SB_add_nat {b : ℕ} (hb : 1 ≤ b) (a : ℝ) : ∀ n : ℕ, ∀ y : ℝ, SB b a (y + n) = SB b a y := by
  intro n
  induction n with
  | zero => intro y; simp
  | succ n ih =>
    intro y
    rw [show y + ((n + 1 : ℕ) : ℝ) = (y + n) + 1 by push_cast; ring, SB_add_one hb, ih]

lemma sin_sq_add_nat (y : ℝ) (n : ℕ) : Real.sin (π * (y + n)) ^ 2 = Real.sin (π * y) ^ 2 := by
  rw [mul_add, show π * (n : ℝ) = (n : ℝ) * π by ring, Real.sin_add_nat_mul_pi, mul_pow,
    ← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow, one_mul]

/-- **Step B, all `y`**. -/
theorem stepB {b : ℕ} (hb : 2 ≤ b) (y : ℝ) {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 240) :
    2 * SB b a y ≤ (1 / 4) * Real.sin (π * y) ^ 2 + C₁ * a ^ 4 := by
  have hb1 : 1 ≤ b := by omega
  set y' := y - round y
  have hy' : |y'| ≤ 1 / 2 := abs_sub_round y
  have hloc := stepB_local hb hy' ha0 ha
  rcases le_or_gt 0 (round y) with hr | hr
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, (round y : ℤ) = n := ⟨(round y).toNat, (Int.toNat_of_nonneg hr).symm⟩
    have hy : y = y' + n := by simp only [y']; rw [hn]; push_cast; ring
    rw [hy, SB_add_nat hb1 a n y', sin_sq_add_nat]
    exact hloc
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, (-round y : ℤ) = n := ⟨(-round y).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    have hy : y' = y + n := by
      simp only [y']
      have : (round y : ℝ) = -(n : ℝ) := by
        have : ((-round y : ℤ) : ℝ) = (n : ℝ) := by exact_mod_cast hn
        push_cast at this; linarith
      rw [this]; ring
    have h1 := SB_add_nat hb1 a n y
    have h2 := sin_sq_add_nat y n
    rw [← hy] at h1 h2
    unfold SB at h1 ⊢
    rw [← h1, ← h2]
    exact hloc

lemma rpow_one_sub_ge_self {x a : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    x ≤ x ^ (1 - a) := by
  rcases eq_or_lt_of_le hx0 with h | h
  · subst h; rw [Real.zero_rpow (by linarith)]
  · calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ (1 - a) := Real.rpow_le_rpow_of_exponent_ge h hx1 (by linarith)

/-- **Step C**: `∑_d u_d(y)^{1-a} v((y+d)/b - δ) ≤ (1 + 2 sin²(π δ) + C₁ a⁴) v(y)`. -/
theorem stepC {b : ℕ} (hb : 2 ≤ b) (y δ : ℝ) {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 240) :
    ∑ d ∈ Finset.range b, (u b y d) ^ (1 - a) * v ((y + (d : ℝ)) / (b : ℝ) - δ) ≤
      (1 + 2 * Real.sin (π * δ) ^ 2 + C₁ * a ^ 4) * v y := by
  have hb1 : 1 ≤ b := by omega
  have hA := stepA hb y δ
  have hB := stepB hb y ha0 ha
  have hsplit : ∑ d ∈ Finset.range b, (u b y d) ^ (1 - a) * v ((y + (d : ℝ)) / (b : ℝ) - δ) =
      ∑ d ∈ Finset.range b, u b y d * v ((y + (d : ℝ)) / (b : ℝ) - δ) +
      ∑ d ∈ Finset.range b, ((u b y d) ^ (1 - a) - u b y d) * v ((y + (d : ℝ)) / (b : ℝ) - δ) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun d _ => by ring
  have hpert : ∑ d ∈ Finset.range b, ((u b y d) ^ (1 - a) - u b y d) * v ((y + (d : ℝ)) / (b : ℝ) - δ) ≤
      2 * SB b a y := by
    unfold SB
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    have h0 : 0 ≤ (u b y d) ^ (1 - a) - u b y d := by
      have := rpow_one_sub_ge_self (u_nonneg b y d) (u_le_one hb1 y d) ha0 (by linarith)
      linarith
    have := v_le_two ((y + (d : ℝ)) / (b : ℝ) - δ)
    nlinarith
  have hv1 := v_ge_one y
  have hC : 0 ≤ C₁ * a ^ 4 := by simp only [C₁]; positivity
  have hs : 0 ≤ Real.sin (π * δ) ^ 2 := sq_nonneg _
  rw [hsplit]
  have hvdef : v y = 1 + Real.sin (π * y) ^ 2 := rfl
  nlinarith

/-! ### 5. Step D: the `L^{2-2a}` norm of the digit-sum DFT -/

/-- Weighted kernel `Gp(s) = (φ_b(α - s)²)^{1-a}`. -/
noncomputable def Gp (b : ℕ) (α a s : ℝ) : ℝ := (phi b (α - s) ^ 2) ^ (1 - a)

/-- Conjugated supereigenfunction `w(s) = v(s - b α)`. -/
noncomputable def w (b : ℕ) (α s : ℝ) : ℝ := v (s - (b : ℝ) * α)

lemma Gp_nonneg (b : ℕ) (α a s : ℝ) : 0 ≤ Gp b α a s := Real.rpow_nonneg (sq_nonneg _) _

lemma Gp_add_int (b : ℕ) (α a s : ℝ) (k : ℤ) : Gp b α a (s + k) = Gp b α a s := by
  unfold Gp
  have : α - (s + k) = (α - s) + ((-k : ℤ) : ℝ) := by push_cast; ring
  rw [this, B7FourierSplit.phi_add_int]

lemma Gp_add_nat (b : ℕ) (α a s : ℝ) (k : ℕ) : Gp b α a (s + k) = Gp b α a s := by
  simpa using Gp_add_int b α a s (k : ℤ)

/-- Pointwise transfer inequality: `∑_d Gp((t+d)/b) w((t+d)/b) ≤ λ w(t)`. -/
theorem transfer_point {b : ℕ} (hb : 2 ≤ b) (α t : ℝ) {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 240) :
    ∑ d ∈ Finset.range b, Gp b α a ((t + (d : ℝ)) / (b : ℝ)) * w b α ((t + (d : ℝ)) / (b : ℝ)) ≤
      (1 + 2 * Real.sin (π * (((b : ℝ) - 1) * α)) ^ 2 + C₁ * a ^ 4) * w b α t := by
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set y := t - (b : ℝ) * α
  have hC := stepC hb y (((b : ℝ) - 1) * α) ha0 ha
  have heq : ∀ d ∈ Finset.range b,
      Gp b α a ((t + (d : ℝ)) / (b : ℝ)) * w b α ((t + (d : ℝ)) / (b : ℝ)) =
        (u b y d) ^ (1 - a) * v ((y + (d : ℝ)) / (b : ℝ) - ((b : ℝ) - 1) * α) := by
    intro d _
    unfold Gp w u
    have h1 : α - (t + (d : ℝ)) / (b : ℝ) = -((y + (d : ℝ)) / (b : ℝ)) := by
      simp only [y]; field_simp; ring
    have h2 : (t + (d : ℝ)) / (b : ℝ) - (b : ℝ) * α = (y + (d : ℝ)) / (b : ℝ) - ((b : ℝ) - 1) * α := by
      simp only [y]; field_simp; ring
    rw [h1, B7LargeBaseWire.phi_neg, h2]
  rw [Finset.sum_congr rfl heq]
  exact hC

/-- Transfer iterate `Φ_K(t) = ∑_{U < b^K} ∏_{x<K} Gp((U+t)/b^{K-x}) · w((U+t)/b^K)`. -/
noncomputable def PhiK (b : ℕ) (α a : ℝ) (K : ℕ) (t : ℝ) : ℝ :=
  ∑ U ∈ Finset.range (b ^ K),
    (∏ x ∈ Finset.range K, Gp b α a (((U : ℝ) + t) / (b : ℝ) ^ (K - x))) *
      w b α (((U : ℝ) + t) / (b : ℝ) ^ K)

theorem PhiK_le {b : ℕ} (hb : 2 ≤ b) (α : ℝ) {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 240) :
    ∀ K : ℕ, ∀ t : ℝ, PhiK b α a K t ≤
      (1 + 2 * Real.sin (π * (((b : ℝ) - 1) * α)) ^ 2 + C₁ * a ^ 4) ^ K * w b α t := by
  set lam := 1 + 2 * Real.sin (π * (((b : ℝ) - 1) * α)) ^ 2 + C₁ * a ^ 4
  have hlam0 : 0 ≤ lam := by
    have : 0 ≤ C₁ * a ^ 4 := by simp only [C₁]; positivity
    have := sq_nonneg (Real.sin (π * (((b : ℝ) - 1) * α)))
    linarith
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  intro K
  induction K with
  | zero => intro t; simp [PhiK]
  | succ K ih =>
    intro t
    unfold PhiK
    rw [pow_succ', sum_range_mul_decomp_real b (b ^ K)]
    have hterm : ∀ V ∈ Finset.range (b ^ K), ∀ d ∈ Finset.range b,
        (∏ x ∈ Finset.range (K + 1),
            Gp b α a ((((d + b * V : ℕ) : ℝ) + t) / (b : ℝ) ^ (K + 1 - x))) *
          w b α ((((d + b * V : ℕ) : ℝ) + t) / (b : ℝ) ^ (K + 1)) =
        Gp b α a ((t + (d : ℝ)) / (b : ℝ)) *
          ((∏ x ∈ Finset.range K,
              Gp b α a (((V : ℝ) + (t + (d : ℝ)) / (b : ℝ)) / (b : ℝ) ^ (K - x))) *
            w b α (((V : ℝ) + (t + (d : ℝ)) / (b : ℝ)) / (b : ℝ) ^ K)) := by
      intro V _ d _
      rw [Finset.prod_range_succ]
      have hA : ∀ x ∈ Finset.range K,
          Gp b α a ((((d + b * V : ℕ) : ℝ) + t) / (b : ℝ) ^ (K + 1 - x)) =
            Gp b α a (((V : ℝ) + (t + (d : ℝ)) / (b : ℝ)) / (b : ℝ) ^ (K - x)) := by
        intro x hx
        rw [Finset.mem_range] at hx
        congr 1
        rw [show K + 1 - x = (K - x) + 1 by omega, pow_succ]
        have : (b : ℝ) ^ (K - x) ≠ 0 := by positivity
        push_cast; field_simp; ring
      have hB : Gp b α a ((((d + b * V : ℕ) : ℝ) + t) / (b : ℝ) ^ (K + 1 - K)) =
          Gp b α a ((t + (d : ℝ)) / (b : ℝ)) := by
        rw [show K + 1 - K = 1 by omega, pow_one]
        have : (((d + b * V : ℕ) : ℝ) + t) / (b : ℝ) = (t + (d : ℝ)) / (b : ℝ) + (V : ℕ) := by
          push_cast; field_simp; ring
        rw [this, Gp_add_nat]
      have hC : w b α ((((d + b * V : ℕ) : ℝ) + t) / (b : ℝ) ^ (K + 1)) =
          w b α (((V : ℝ) + (t + (d : ℝ)) / (b : ℝ)) / (b : ℝ) ^ K) := by
        congr 1
        rw [pow_succ]
        have : (b : ℝ) ^ K ≠ 0 := by positivity
        push_cast; field_simp; ring
      rw [Finset.prod_congr rfl hA, hB, hC]; ring
    rw [Finset.sum_congr rfl fun V hV => Finset.sum_congr rfl (hterm V hV), Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    calc ∑ d ∈ Finset.range b, Gp b α a ((t + (d : ℝ)) / (b : ℝ)) *
          ∑ V ∈ Finset.range (b ^ K),
            (∏ x ∈ Finset.range K, Gp b α a (((V : ℝ) + (t + (d : ℝ)) / (b : ℝ)) / (b : ℝ) ^ (K - x))) *
              w b α (((V : ℝ) + (t + (d : ℝ)) / (b : ℝ)) / (b : ℝ) ^ K)
        = ∑ d ∈ Finset.range b, Gp b α a ((t + (d : ℝ)) / (b : ℝ)) *
            PhiK b α a K ((t + (d : ℝ)) / (b : ℝ)) := rfl
      _ ≤ ∑ d ∈ Finset.range b, Gp b α a ((t + (d : ℝ)) / (b : ℝ)) *
            (lam ^ K * w b α ((t + (d : ℝ)) / (b : ℝ))) :=
          Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (ih _) (Gp_nonneg _ _ _ _)
      _ = lam ^ K * ∑ d ∈ Finset.range b, Gp b α a ((t + (d : ℝ)) / (b : ℝ)) *
            w b α ((t + (d : ℝ)) / (b : ℝ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by ring
      _ ≤ lam ^ K * (lam * w b α t) :=
          mul_le_mul_of_nonneg_left (transfer_point hb α t ha0 ha) (pow_nonneg hlam0 _)
      _ = lam ^ (K + 1) * w b α t := by ring

/-- **`L^{2-2a}` bound for the digit-sum DFT, every base `b ≥ 2`**:
`∑_{h < b^L} |F̂(h)|^{2-2a} ≤ 2 (1 + 2 sin²(π (b-1) α) + C₁ a⁴)^L` for `0 ≤ a ≤ 1/240`. -/
theorem digitSum_dft_lp_smallAngle {b : ℕ} (hb : 2 ≤ b) (α : ℝ) {a : ℝ} (ha0 : 0 ≤ a)
    (ha : a ≤ 1 / 240) (L : ℕ) :
    ∑ h ∈ Finset.range (b ^ L),
        ‖dft (b ^ L) (fun m => SpecB7LargeBase.e (α * (digitSum b m : ℝ))) h‖ ^ (2 - 2 * a) ≤
      2 * (1 + 2 * Real.sin (π * (((b : ℝ) - 1) * α)) ^ 2 + C₁ * a ^ 4) ^ L := by
  have hpt : ∀ h : ℕ,
      ‖dft (b ^ L) (fun m => SpecB7LargeBase.e (α * (digitSum b m : ℝ))) h‖ ^ (2 - 2 * a) =
        ∏ x ∈ Finset.range L, Gp b α a (((h : ℝ) + 0) / (b : ℝ) ^ (L - x)) := by
    intro h
    rw [digitSum_dft_prod b hb L α h, norm_prod,
      ← Real.finsetProd_rpow _ _ (fun j _ => norm_nonneg _)]
    refine Finset.prod_congr rfl fun x _ => ?_
    unfold Gp phi
    rw [add_zero]
    have hz := norm_nonneg (Phi b (α - (h : ℝ) / (b : ℝ) ^ (L - x)))
    set z := ‖Phi b (α - (h : ℝ) / (b : ℝ) ^ (L - x))‖
    rw [← Real.rpow_natCast z 2, ← Real.rpow_mul hz]
    congr 1; push_cast; ring
  rw [Finset.sum_congr rfl fun h _ => hpt h]
  have hw1 : ∀ s, 1 ≤ w b α s := fun s => v_ge_one _
  have hle : ∑ h ∈ Finset.range (b ^ L), ∏ x ∈ Finset.range L, Gp b α a (((h : ℝ) + 0) / (b : ℝ) ^ (L - x)) ≤
      PhiK b α a L 0 := by
    unfold PhiK
    refine Finset.sum_le_sum fun h _ => ?_
    have h0 : 0 ≤ ∏ x ∈ Finset.range L, Gp b α a (((h : ℝ) + 0) / (b : ℝ) ^ (L - x)) :=
      Finset.prod_nonneg fun _ _ => Gp_nonneg _ _ _ _
    have := hw1 (((h : ℝ) + 0) / (b : ℝ) ^ L)
    nlinarith
  refine hle.trans ((PhiK_le hb α ha0 ha L 0).trans ?_)
  have hw2 : w b α 0 ≤ 2 := v_le_two _
  have hlam0 : 0 ≤ (1 + 2 * Real.sin (π * (((b : ℝ) - 1) * α)) ^ 2 + C₁ * a ^ 4) ^ L := by
    apply pow_nonneg
    have : 0 ≤ C₁ * a ^ 4 := by simp only [C₁]; positivity
    nlinarith [sq_nonneg (Real.sin (π * (((b : ℝ) - 1) * α)))]
  nlinarith

/-! ### 6. Small-angle clause: assembly against Weil–Kloosterman and the low-height lemma -/

lemma not_int_of_dnint_pos {x : ℝ} (h : 0 < dnint x) : ∀ n : ℤ, x ≠ n := by
  intro n hn
  have : dnint (n : ℝ) = 0 := by unfold dnint; simp [round_intCast]
  rw [hn] at h
  linarith

/-- **High-height part, small-angle regime, every base**: from `RedM.WeilKloosterman` alone. -/
theorem smallAngle_high_freq_of_weil
    (hW : DigitSums.H1.RedM.WeilKloosterman)
    (θ σ₀ : ℝ) (hθ : 1 / 3 < θ ∧ θ < 4 / 9) (hσ₀ : 0 < σ₀ ∧ σ₀ < 1 / 2) :
    ∃ (δ₀ : ℝ), 0 < δ₀ ∧
      ∀ (f : ArithWeight) (b : ℕ) (hb : 2 ≤ b) (α : ℝ),
        0 < dnint (((b : ℝ) - 1) * α) →
        dnint (((b : ℝ) - 1) * α) ^ (3 / 2 : ℝ) ≤ δ₀ * Real.log (b : ℝ) / 201 →
          ∃ (c : ℝ), 0 < c ∧ ∃ (C : ℝ), 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
            let L := Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ))
            let P := b ^ L
            let H_high : Finset ℕ := (Finset.range P).filter
              (fun (h : ℕ) => heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) ((P : ℝ) ^ σ₀))
            let F_high : ℕ → ℂ := fun n =>
              ∑ h ∈ H_high, dft P (fun m => SpecB7LargeBase.e (α * (digitSum b m : ℝ))) h *
                SpecB7LargeBase.e ((h : ℝ) * (n : ℝ) / (P : ℝ))
            ∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)),
              maxAPMod N q (sumAP (stdWeightVal f) F_high) ≤ C * (N : ℝ) ^ (1 - c) := by
  rcases dft_high_freq_ap_bound hW θ σ₀ (by linarith) hθ.2 hσ₀.1 hσ₀.2 with
    ⟨δ_int, hδ_int_pos, hSplitAll⟩
  set c0 : ℝ := 1 / 240
  set K : ℝ := 2 + C₁ * c0 ^ 4
  have hC1 : 0 ≤ C₁ := by simp only [C₁]; positivity
  have hKpos : 0 < K := by simp only [K]; positivity
  refine ⟨c0 * δ_int * 201 / (32 * K), by positivity, ?_⟩
  intro f b hb α hd hband
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt1
  set D := dnint (((b : ℝ) - 1) * α) with hD
  set s := |Real.sin (π * (((b : ℝ) - 1) * α))| with hs
  have hs_pos : 0 < s := by
    have := DigitSums.H1.IntervalFourierAux.abs_sin_ge (((b : ℝ) - 1) * α)
    have : 2 * D ≤ s := this
    linarith
  have hs1 : s ≤ 1 := Real.abs_sin_le_one _
  have hsD : s ≤ π * D := abs_sin_le_pi_dnint _
  have hD0 : 0 < D := hd
  -- the exponent `a`
  set a : ℝ := c0 * Real.sqrt s
  have hsq_s : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  have hsq_s1 : Real.sqrt s ≤ 1 := by rw [Real.sqrt_le_one]; exact hs1
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 / 240 := by
    simp only [a, c0]; nlinarith
  set lam : ℝ := 2 * a
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 / 4 := by simp only [lam]; linarith
  -- growth factor
  have hgrow : 1 + 2 * Real.sin (π * (((b : ℝ) - 1) * α)) ^ 2 + C₁ * a ^ 4 = 1 + K * s ^ 2 := by
    have h1 : Real.sin (π * (((b : ℝ) - 1) * α)) ^ 2 = s ^ 2 := (sq_abs _).symm
    have h2 : a ^ 4 = c0 ^ 4 * s ^ 2 := by
      have hsq := Real.sq_sqrt hs_pos.le
      calc a ^ 4 = c0 ^ 4 * (Real.sqrt s ^ 2) ^ 2 := by simp only [a]; ring
        _ = c0 ^ 4 * s ^ 2 := by rw [hsq]
    rw [h1, h2]; simp only [K]; ring
  -- the band gives `K s² < lam (δ_int/4) log b`
  have hpi_sqrt : π * Real.sqrt π < 8 := by
    have hpi4 : π < 4 := by linarith [Real.pi_lt_d2]
    have hsq : Real.sqrt π < 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt Real.pi_pos.le hpi4
    nlinarith [Real.pi_pos, Real.sqrt_nonneg π]
  have hD32 : D ^ (3 / 2 : ℝ) = D * Real.sqrt D := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hD0, Real.rpow_one]
  have hss : s * Real.sqrt s ≤ π * Real.sqrt π * (D * Real.sqrt D) := by
    have h1 : Real.sqrt s ≤ Real.sqrt (π * D) := Real.sqrt_le_sqrt hsD
    rw [Real.sqrt_mul Real.pi_pos.le] at h1
    calc s * Real.sqrt s ≤ (π * D) * (Real.sqrt π * Real.sqrt D) :=
          mul_le_mul hsD h1 (Real.sqrt_nonneg _) (by positivity)
      _ = π * Real.sqrt π * (D * Real.sqrt D) := by ring
  have hkey : K * s ^ 2 < lam * (δ_int / 4) * Real.log (b : ℝ) := by
    have hband' : D * Real.sqrt D ≤ c0 * δ_int * 201 / (32 * K) * Real.log (b : ℝ) / 201 := by
      rw [← hD32]; exact hband
    have h1 : s * Real.sqrt s < 8 * (c0 * δ_int * Real.log (b : ℝ) / (32 * K)) := by
      have hDD : 0 < D * Real.sqrt D := by positivity
      calc s * Real.sqrt s ≤ π * Real.sqrt π * (D * Real.sqrt D) := hss
        _ < 8 * (D * Real.sqrt D) := mul_lt_mul_of_pos_right hpi_sqrt hDD
        _ ≤ 8 * (c0 * δ_int * 201 / (32 * K) * Real.log (b : ℝ) / 201) :=
            mul_le_mul_of_nonneg_left hband' (by norm_num)
        _ = 8 * (c0 * δ_int * Real.log (b : ℝ) / (32 * K)) := by field_simp
    have h2 : K * (s * Real.sqrt s) < c0 * δ_int * Real.log (b : ℝ) / 4 := by
      have := mul_lt_mul_of_pos_left h1 hKpos
      have he : K * (8 * (c0 * δ_int * Real.log (b : ℝ) / (32 * K))) =
          c0 * δ_int * Real.log (b : ℝ) / 4 := by field_simp; ring
      linarith
    have h3 : K * s ^ 2 = (K * (s * Real.sqrt s)) * Real.sqrt s := by
      have hm := Real.mul_self_sqrt hs_pos.le
      calc K * s ^ 2 = K * (s * (Real.sqrt s * Real.sqrt s)) := by rw [hm]; ring
        _ = (K * (s * Real.sqrt s)) * Real.sqrt s := by ring
    have h4 : lam * (δ_int / 4) * Real.log (b : ℝ) = (c0 * δ_int * Real.log (b : ℝ) / 2) * Real.sqrt s := by
      simp only [lam, a]; ring
    rw [h3, h4]
    have h5 : 0 < c0 * δ_int * Real.log (b : ℝ) / 4 := by positivity
    calc K * (s * Real.sqrt s) * Real.sqrt s < (c0 * δ_int * Real.log (b : ℝ) / 4) * Real.sqrt s :=
          mul_lt_mul_of_pos_right h2 hsq_s
      _ ≤ (c0 * δ_int * Real.log (b : ℝ) / 2) * Real.sqrt s := by nlinarith
  set η : ℝ := lam * (δ_int / 4) - K * s ^ 2 / Real.log (b : ℝ)
  have hη : 0 < η := by
    simp only [η]
    rw [sub_pos, div_lt_iff₀ hlogb_pos]; exact hkey
  rcases hSplitAll (b : ℝ) (by exact_mod_cast (by omega : 1 ≤ b)) with ⟨K_int, hK_int_pos, hSplit⟩
  let P : ℕ → ℕ := fun N => b ^ (Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ)))
  let c : ℕ → ℕ → ℂ := fun N h => dft (P N) (fun m => SpecB7LargeBase.e (α * (digitSum b m : ℝ))) h
  have hP_ge : ∀ N, 2 ≤ N → N ≤ P N := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hL : Real.log (N : ℝ) / Real.log (b : ℝ) ≤ (Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ)) : ℝ) :=
      Nat.le_ceil _
    have h1 : Real.log (N : ℝ) ≤ (Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ)) : ℝ) * Real.log (b : ℝ) :=
      (div_le_iff₀ hlogb_pos).mp hL
    have h2 : (N : ℝ) ≤ (P N : ℝ) := by
      dsimp only [P]
      rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos hb_pos]
      calc (N : ℝ) = Real.exp (Real.log (N : ℝ)) := (Real.exp_log hNpos).symm
        _ ≤ Real.exp (Real.log (b : ℝ) * (Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ)) : ℝ)) :=
            Real.exp_le_exp.mpr (by linarith)
    exact_mod_cast h2
  have hP_le : ∀ N, 2 ≤ N → (P N : ℝ) ≤ (b : ℝ) * (N : ℝ) := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hL_lt : (Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ)) : ℝ) <
        Real.log (N : ℝ) / Real.log (b : ℝ) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hN1) hlogb_pos.le)
    have h1 : (Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ)) : ℝ) * Real.log (b : ℝ) ≤
        Real.log (N : ℝ) + Real.log (b : ℝ) := by
      have := mul_lt_mul_of_pos_right hL_lt hlogb_pos
      have hdiv : (Real.log (N : ℝ) / Real.log (b : ℝ) + 1) * Real.log (b : ℝ) =
          Real.log (N : ℝ) + Real.log (b : ℝ) := by field_simp
      linarith
    dsimp only [P]
    rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos hb_pos]
    calc Real.exp (Real.log (b : ℝ) * (Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ)) : ℝ))
        ≤ Real.exp (Real.log (N : ℝ) + Real.log (b : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (Real.log (N : ℝ)) * Real.exp (Real.log (b : ℝ)) := Real.exp_add _ _
      _ = (b : ℝ) * (N : ℝ) := by rw [Real.exp_log hNpos, Real.exp_log hb_pos]; ring
  have hLp : ∀ N, 2 ≤ N →
      ∑ h ∈ Finset.range (P N), ‖c N h‖ ^ (2 - lam) ≤
        2 * (P N : ℝ) ^ (lam * (δ_int / 4) - η) := by
    intro N _
    set L := Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ))
    have h1 := digitSum_dft_lp_smallAngle hb α ha0.le ha1 L
    rw [hgrow] at h1
    have hexp : lam * (δ_int / 4) - η = K * s ^ 2 / Real.log (b : ℝ) := by simp only [η]; ring
    have hpow : (1 + K * s ^ 2) ^ L ≤ (P N : ℝ) ^ (K * s ^ 2 / Real.log (b : ℝ)) := by
      have hle : 1 + K * s ^ 2 ≤ Real.exp (K * s ^ 2) := by
        have := Real.add_one_le_exp (K * s ^ 2); linarith
      calc (1 + K * s ^ 2) ^ L ≤ (Real.exp (K * s ^ 2)) ^ L :=
            pow_le_pow_left₀ (by positivity) hle L
        _ = Real.exp ((L : ℝ) * (K * s ^ 2)) := by rw [← Real.exp_natCast_mul]
        _ = (P N : ℝ) ^ (K * s ^ 2 / Real.log (b : ℝ)) := by
            dsimp only [P]
            rw [Real.rpow_def_of_pos (by positivity), Nat.cast_pow, Real.log_pow]
            congr 1; simp only [L]; field_simp
    rw [hexp]
    have hsum : ∑ h ∈ Finset.range (P N), ‖c N h‖ ^ (2 - lam) =
        ∑ h ∈ Finset.range (b ^ L),
          ‖dft (b ^ L) (fun m => SpecB7LargeBase.e (α * (digitSum b m : ℝ))) h‖ ^ (2 - 2 * a) := rfl
    rw [hsum]
    calc _ ≤ 2 * (1 + K * s ^ 2) ^ L := h1
      _ ≤ 2 * (P N : ℝ) ^ (K * s ^ 2 / Real.log (b : ℝ)) := by linarith
  exact high_freq_power_saving_from_lp hδ_int_pos hK_int_pos (by exact_mod_cast (by omega : 1 ≤ b))
    two_pos hlam0 hlam1 hη hSplit f P c hP_ge hP_le hLp

/-- Paper 1 v4.3, `cor:large-base-full`(a), small-angle clause (the uncentered bound for
`e(α s_b(n))` over all moduli `q ≤ N^θ`), as a `Prop`. -/
def Spec_smallAngle_body (f : ArithWeight) (θ : ℝ) (b : ℕ) (α : ℝ) : Prop :=
  ∃ (c : ℝ), 0 < c ∧ ∃ (C : ℝ), 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    ∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)),
      maxAPMod N q (sumAP (stdWeightVal f) (fun n => SpecB7LargeBase.e (α * (digitSum b n : ℝ)))) ≤
        C * (N : ℝ) ^ (1 - c)

/-- **Small-angle clause from `RedM.WeilKloosterman` alone** (every base `b ≥ 2`). -/
theorem smallAngle_of_weil
    (hW : DigitSums.H1.RedM.WeilKloosterman)
    (θ ε : ℝ) (hθ : 1 / 3 < θ ∧ θ < 4 / 9) (hε : 0 < ε ∧ ε < min (4 / 9 - θ) (1 / 10)) :
    ∃ (δ₀ : ℝ), 0 < δ₀ ∧ ∀ (f : ArithWeight) (b : ℕ), 2 ≤ b → ∀ (α : ℝ),
      0 < dnint (((b : ℝ) - 1) * α) →
      dnint (((b : ℝ) - 1) * α) ≤ min (1 / 5) ((δ₀ * Real.log (b : ℝ) / 201) ^ (2 / 3 : ℝ)) →
      Spec_smallAngle_body f θ b α := by
  set σ₀ : ℝ := 1 / 4
  have hσ₀ : 0 < σ₀ ∧ σ₀ < 1 / 2 := ⟨by norm_num, by norm_num⟩
  obtain ⟨δ₀, hδ₀, hHighAll⟩ := smallAngle_high_freq_of_weil hW θ σ₀ hθ hσ₀
  have hLowAll := hyp_lowHeight_sumOfDigits (θ := θ) (σ₀ := σ₀) (by linarith [hθ.1])
    (by linarith [hθ.2]) (by norm_num) (by norm_num)
  refine ⟨δ₀, hδ₀, fun f b hb α hd hband => ?_⟩
  have hα : ∀ n : ℤ, ((b : ℝ) - 1) * α ≠ n := not_int_of_dnint_pos hd
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hX0 : 0 ≤ δ₀ * Real.log (b : ℝ) / 201 := by
    have := Real.log_pos hb_gt1; positivity
  have hband32 : dnint (((b : ℝ) - 1) * α) ^ (3 / 2 : ℝ) ≤ δ₀ * Real.log (b : ℝ) / 201 := by
    have h1 : dnint (((b : ℝ) - 1) * α) ≤ (δ₀ * Real.log (b : ℝ) / 201) ^ (2 / 3 : ℝ) :=
      hband.trans (min_le_right _ _)
    calc dnint (((b : ℝ) - 1) * α) ^ (3 / 2 : ℝ)
        ≤ ((δ₀ * Real.log (b : ℝ) / 201) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow hd.le h1 (by norm_num)
      _ = δ₀ * Real.log (b : ℝ) / 201 := by
          rw [← Real.rpow_mul hX0]; norm_num
  rcases hHighAll f b hb α hd hband32 with ⟨c₁, hc₁, C₁', hC₁', hB₁⟩
  rcases hLowAll f b hb α hα with ⟨c₂, hc₂, C₂, hC₂, hB₂⟩
  unfold Spec_smallAngle_body
  set c₁₂ := min c₁ c₂
  refine ⟨min c₁₂ (1 / 4), lt_min (lt_min hc₁ hc₂) (by norm_num), (C₁' + C₂) + 10, by positivity, ?_⟩
  intro N hN
  set L := Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ))
  set P := b ^ L
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt1
  have hNP : N ≤ P := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have h1 : Real.log (N : ℝ) ≤ (L : ℝ) * Real.log (b : ℝ) :=
      (div_le_iff₀ hlogb_pos).mp (Nat.le_ceil _)
    have h2 : (N : ℝ) ≤ (P : ℝ) := by
      dsimp only [P]
      rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (b : ℝ))]
      calc (N : ℝ) = Real.exp (Real.log (N : ℝ)) := (Real.exp_log hNpos).symm
        _ ≤ Real.exp (Real.log (b : ℝ) * (L : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    exact_mod_cast h2
  set H_high : Finset ℕ := (Finset.range P).filter
    (fun (h : ℕ) => heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) ((P : ℝ) ^ σ₀))
  set H_low : Finset ℕ := (Finset.range P).filter
    (fun (h : ℕ) => ¬ heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) ((P : ℝ) ^ σ₀))
  let F : ℕ → ℂ := fun n => SpecB7LargeBase.e (α * (digitSum b n : ℝ))
  let F_high : ℕ → ℂ := fun n => ∑ h ∈ H_high, dft P F h * SpecB7LargeBase.e ((h : ℝ) * (n : ℝ) / (P : ℝ))
  let F_low : ℕ → ℂ := fun n => ∑ h ∈ H_low, dft P F h * SpecB7LargeBase.e ((h : ℝ) * (n : ℝ) / (P : ℝ))
  have hsplit : ∀ n < P, F n = F_high n + F_low n := by
    intro n hn
    rw [dft_inversion (Nat.one_le_pow _ _ (by omega) : 1 ≤ P) F hn]
    dsimp only [F_high, F_low, H_high, H_low]
    rw [← Finset.sum_union]
    · congr 1; ext h; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro h h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  let z_bd : ℂ := F P - (F_high P + F_low P)
  let F_bd : ℕ → ℂ := fun n => if n = P then z_bd else 0
  have hsplit_all : ∀ n ∈ Finset.Icc 1 N, F n = F_high n + F_low n + F_bd n := by
    intro n hn
    have hnle : n ≤ P := le_trans (Finset.mem_Icc.mp hn).2 hNP
    by_cases hlt : n < P
    · dsimp only [F_bd]; rw [if_neg (ne_of_lt hlt), add_zero]; exact hsplit n hlt
    · have heq : n = P := by omega
      subst heq; dsimp only [F_bd, z_bd]; rw [if_pos rfl]; ring
  have hbd_norm : ‖z_bd‖ ≤ 2 := by
    dsimp only [z_bd]
    have h0 : F_high P + F_low P = F 0 := by
      have hper : ∀ h : ℕ, SpecB7LargeBase.e ((h : ℝ) * (P : ℝ) / (P : ℝ)) =
          SpecB7LargeBase.e ((h : ℝ) * ((0 : ℕ) : ℝ) / (P : ℝ)) := by
        intro h
        have hP0 : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
        have h1 : (h : ℝ) * (P : ℝ) / (P : ℝ) = ((h : ℤ) : ℝ) := by field_simp; simp
        rw [h1, spec_e_int]; simp [SpecB7LargeBase.e]
      have h1 : F_high P = F_high 0 := Finset.sum_congr rfl fun h _ => by rw [hper h]
      have h2 : F_low P = F_low 0 := Finset.sum_congr rfl fun h _ => by rw [hper h]
      rw [h1, h2, ← hsplit 0 (by positivity)]
    rw [h0]
    refine (norm_sub_le _ _).trans ?_
    dsimp only [F]; rw [norm_spec_e, norm_spec_e]; norm_num
  have htri : ∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)), maxAPMod N q (sumAP (stdWeightVal f) F) ≤
      (∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)), maxAPMod N q (sumAP (stdWeightVal f) F_high)) +
      (∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)), maxAPMod N q (sumAP (stdWeightVal f) F_low)) +
      (∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)), maxAPMod N q (sumAP (stdWeightVal f) F_bd)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun q _ => maxAPMod_sumAP_tri3 _ F F_high F_low F_bd N q hsplit_all
  have h1 := hB₁ N hN
  have h2 := hB₂ N hN
  have h3 := sum_maxAPMod_boundary_point (P := P) f hN hθ.2 hbd_norm _ (Finset.Subset.refl _)
  have hc12 := combine_power_savings hC₁'.le hC₂.le hN (c₁ := c₁) (c₂ := c₂)
  have hc123 := combine_power_savings (by positivity : (0 : ℝ) ≤ C₁' + C₂) (by norm_num : (0 : ℝ) ≤ 10)
    hN (c₁ := c₁₂) (c₂ := 1 / 4)
  linarith



end B7SmallAngle

namespace B7SmallAngle

open SpecB7LargeBase B7WireCore B7LargeBaseWire B7LowHeight
open DigitSums.H1.Spec (dnint)

lemma Cstar_nonneg {b : ℕ} (hb : 1 ≤ b) : 0 ≤ Cstar b := by
  unfold Cstar
  apply Real.sSup_nonneg
  rintro x ⟨t, _, rfl⟩
  unfold CstarSum
  refine Finset.sum_nonneg fun d _ => ?_
  dsimp only
  have h0 := phi_nonneg b ((t + (d : ℝ)) / (b : ℝ))
  have h1 := norm_Phi_le_one b hb ((t + (d : ℝ)) / (b : ℝ))
  have hl : Real.log (phi b ((t + (d : ℝ)) / (b : ℝ))) ≤ 0 := Real.log_nonpos h0 h1
  have : 0 ≤ -Real.log (phi b ((t + (d : ℝ)) / (b : ℝ))) := by linarith
  positivity

/-- **Paper 1 v4.3 `cor:large-base-full`(a), both clauses, from `RedM.WeilKloosterman` alone.**
One `δ₀ > 0` serves the large-base clause `b > exp(C*(b)/δ₀)` and the small-angle clause
`0 < ‖(b-1)α‖ ≤ min(1/5, (δ₀ log b / 201)^{2/3})` (every base `b ≥ 2`). -/
theorem cor_large_base_full_a_of_weil
    (hW : DigitSums.H1.RedM.WeilKloosterman)
    (θ ε : ℝ) (hθ : 1 / 3 < θ ∧ θ < 4 / 9)
    (hε : 0 < ε ∧ ε < min (4 / 9 - θ) (1 / 10)) :
    ∃ (δ₀ : ℝ) (hδ₀ : 0 < δ₀),
      (∀ (f : ArithWeight) (b : ℕ) (hb : 2 ≤ b)
        (hbig : Real.exp (Cstar b / δ₀) < (b : ℝ))
        (α : ℝ) (hα : ∀ n : ℤ, ((b : ℝ) - 1) * α ≠ n),
        Spec_cor_large_base_full_a stdWeightVal f θ ε δ₀ α hθ hε hδ₀ b hb hbig hα) ∧
      (∀ (f : ArithWeight) (b : ℕ), 2 ≤ b → ∀ (α : ℝ),
        0 < dnint (((b : ℝ) - 1) * α) →
        dnint (((b : ℝ) - 1) * α) ≤ min (1 / 5) ((δ₀ * Real.log (b : ℝ) / 201) ^ (2 / 3 : ℝ)) →
        Spec_smallAngle_body f θ b α) := by
  obtain ⟨δ₁, hδ₁, H1⟩ := spec6_of_weil hW θ ε hθ hε
  obtain ⟨δ₂, hδ₂, H2⟩ := smallAngle_of_weil hW θ ε hθ hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_, ?_⟩
  · intro f b hb hbig α hα
    have hC := Cstar_nonneg (b := b) (by omega)
    have hbig' : Real.exp (Cstar b / δ₁) < (b : ℝ) := by
      refine lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) hbig
      exact div_le_div_of_nonneg_left hC (lt_min hδ₁ hδ₂) (min_le_left _ _)
    have := H1 f b hb hbig' α hα
    unfold Spec_cor_large_base_full_a at this ⊢
    exact this
  · intro f b hb α hd hband
    have hlog : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))
    refine H2 f b hb α hd (hband.trans (min_le_min_left _ ?_))
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    have : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
    have h201 : (0 : ℝ) < 201 := by norm_num
    rw [div_le_div_iff_of_pos_right h201]
    exact mul_le_mul_of_nonneg_right this hlog

end B7SmallAngle

#print axioms B7SmallAngle.digitSum_dft_lp_smallAngle
#print axioms B7SmallAngle.smallAngle_of_weil
#print axioms B7SmallAngle.cor_large_base_full_a_of_weil
