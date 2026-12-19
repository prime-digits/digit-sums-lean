import Mathlib

/-!
# End-block cylinders (Paper 1 v4.3, §`sec:endblock`) — analytic tools

Verbatim copies (namespace changed, nothing else) of two already-proved, unconditional tools from
this repository, so that the end-block files do not pull in their large import chains:

* `bernstein_L1` (the `L¹` Bernstein inequality, via M. Riesz interpolation) — copied from
  `DigitSums/D2Gem3aBernstein.lean`, Section 1;
* `sobolev_gallagher_well_spaced` (Gallagher's `L¹`-Sobolev inequality at `δ`-separated points)
  — copied from `DigitSums/D14CantorL1Level.lean`, Section 5.

No `sorry`, no axioms beyond Lean's standard three.
-/

namespace DigitSums.H1.EndBlock

open scoped BigOperators
open Complex Real Finset MeasureTheory

/-- Additive character `e(t) = exp(2π i t)`. -/
noncomputable def ee (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

lemma ee_add (u v : ℝ) : ee (u + v) = ee u * ee v := by
  unfold ee; rw [Complex.ofReal_add, mul_add, Complex.exp_add]

lemma ee_zero : ee 0 = 1 := by unfold ee; simp

lemma ee_int (k : ℤ) : ee (k : ℝ) = 1 := by
  unfold ee
  have heq : 2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) = (k : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [heq, Complex.exp_int_mul_two_pi_mul_I]

/-! ## Section 1: `lem:gem3a-bernstein` — M. Riesz interpolation and `L¹` Bernstein inequality -/

/-- Trigonometric polynomial `P(φ) = ∑_{|m| ≤ N} c m * e(m φ)`. -/
noncomputable def trigPoly (N : ℕ) (c : ℤ → ℂ) (φ : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c m * ee ((m : ℝ) * φ)

/-- Derivative `P'(φ) = ∑_{|m| ≤ N} (2 π i m) * c m * e(m φ)`. -/
noncomputable def trigPolyDeriv (N : ℕ) (c : ℤ → ℂ) (φ : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    (2 * Real.pi * Complex.I * (m : ℂ)) * c m * ee ((m : ℝ) * φ)

lemma hasDerivAt_ee_mul (a : ℝ) (φ : ℝ) :
    HasDerivAt (fun t : ℝ => ee (a * t)) ((2 * Real.pi * Complex.I * (a : ℂ)) * ee (a * φ)) φ := by
  unfold ee
  have h1 : HasDerivAt (fun t : ℝ => (2 * Real.pi * Complex.I * (a : ℂ)) * (t : ℂ))
      (2 * Real.pi * Complex.I * (a : ℂ)) φ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := φ)).const_mul (2 * Real.pi * Complex.I * (a : ℂ))
  have h2 := h1.cexp
  convert h2 using 1
  · ext t; congr 1; push_cast; ring
  · rw [mul_comm]; congr 2; push_cast; ring

lemma hasDerivAt_trigPoly (N : ℕ) (c : ℤ → ℂ) (φ : ℝ) :
    HasDerivAt (trigPoly N c) (trigPolyDeriv N c φ) φ := by
  unfold trigPoly trigPolyDeriv
  have hterm : ∀ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      HasDerivAt (fun t : ℝ => c m * ee ((m : ℝ) * t))
        ((2 * Real.pi * Complex.I * (m : ℂ)) * c m * ee ((m : ℝ) * φ)) φ := by
    intro m _
    have h := (hasDerivAt_ee_mul (m : ℝ) φ).const_mul (c m)
    convert h using 1
    push_cast; ring
  exact HasDerivAt.fun_sum hterm

private lemma ee_int_real (m : ℤ) : ee (m : ℝ) = 1 := by
  unfold ee
  have h : 2 * Real.pi * Complex.I * ((m : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma trigPoly_add_one (N : ℕ) (c : ℤ → ℂ) (φ : ℝ) :
    trigPoly N c (φ + 1) = trigPoly N c φ := by
  unfold trigPoly
  apply Finset.sum_congr rfl; intro m _
  rw [mul_add, mul_one, ee_add, ee_int_real m, mul_one]

/-- Interpolation node `φ_k = (2k + 1) / (4N)` for `0 ≤ k < 2N`. -/
noncomputable def rieszNode (N k : ℕ) : ℝ :=
  (2 * (k : ℝ) + 1) / (4 * (N : ℝ))

lemma sin_rieszNode_pos {N k : ℕ} (hN : 1 ≤ N) (hk : k < 2 * N) :
    0 < Real.sin (Real.pi * rieszNode N k) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · unfold rieszNode
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  · unfold rieszNode
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hkR : (2 * (k : ℝ) + 1) < 4 * (N : ℝ) := by
      have : 2 * k + 1 < 4 * N := by omega
      exact_mod_cast this
    have hlt1 : (2 * (k : ℝ) + 1) / (4 * (N : ℝ)) < 1 := (div_lt_one (by positivity)).mpr hkR
    nlinarith [Real.pi_pos]

lemma sin_two_pi_N_rieszNode {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    Real.sin (2 * Real.pi * (N : ℝ) * rieszNode N k) = (-1 : ℝ) ^ k := by
  unfold rieszNode
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have harg : 2 * Real.pi * (N : ℝ) * ((2 * (k : ℝ) + 1) / (4 * (N : ℝ))) =
      Real.pi / 2 + (k : ℝ) * Real.pi := by
    field_simp [hNne]; ring
  rw [harg, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]

lemma ee_sub_ee_neg (x : ℝ) :
    ee x - ee (-x) = 2 * Complex.I * (Real.sin (2 * Real.pi * x) : ℂ) := by
  unfold ee
  have h1 : 2 * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : 2 * Real.pi * Complex.I * ((-x : ℝ) : ℂ) =
      ((-(2 * Real.pi * x) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast; ring

/-- Dirichlet-kernel ratio: for `M ≥ 1` and `sin(π φ) ≠ 0`,
`(sin(2 π M φ) / sin(π φ) : ℂ) = ∑_{a < 2M} e((a - M + 1/2) φ)`. -/
lemma sin_div_sin_eq_sum_ee (M : ℕ) {φ : ℝ} (hsin : Real.sin (Real.pi * φ) ≠ 0) :
    ((Real.sin (2 * Real.pi * (M : ℝ) * φ) / Real.sin (Real.pi * φ) : ℝ) : ℂ) =
      ∑ a ∈ Finset.range (2 * M), ee (((a : ℝ) - (M : ℝ) + 1 / 2) * φ) := by
  have hfac_ne : ee (φ / 2) - ee (-(φ / 2)) ≠ 0 := by
    rw [ee_sub_ee_neg (φ / 2), show 2 * Real.pi * (φ / 2) = Real.pi * φ by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hsin)
  apply mul_right_cancel₀ hfac_ne
  have hLHS :
      ((Real.sin (2 * Real.pi * (M : ℝ) * φ) / Real.sin (Real.pi * φ) : ℝ) : ℂ) *
        (ee (φ / 2) - ee (-(φ / 2))) =
      2 * Complex.I * (Real.sin (2 * Real.pi * (M : ℝ) * φ) : ℂ) := by
    rw [ee_sub_ee_neg (φ / 2), show 2 * Real.pi * (φ / 2) = Real.pi * φ by ring]
    have hsinC : (Real.sin (Real.pi * φ) : ℂ) ≠ 0 := by exact_mod_cast hsin
    rw [Complex.ofReal_div]
    field_simp [hsinC]
  have hRHS :
      (∑ a ∈ Finset.range (2 * M), ee (((a : ℝ) - (M : ℝ) + 1 / 2) * φ)) *
        (ee (φ / 2) - ee (-(φ / 2))) =
      ee ((M : ℝ) * φ) - ee (-((M : ℝ) * φ)) := by
    rw [Finset.sum_mul]
    have hstep : ∀ a : ℕ,
        ee (((a : ℝ) - (M : ℝ) + 1 / 2) * φ) * (ee (φ / 2) - ee (-(φ / 2))) =
        ee ((((a + 1 : ℕ) : ℝ) - (M : ℝ)) * φ) - ee (((a : ℝ) - (M : ℝ)) * φ) := by
      intro a
      rw [mul_sub, ← ee_add, ← ee_add]
      have ha1 : ((a : ℝ) - (M : ℝ) + 1 / 2) * φ + φ / 2 = (((a + 1 : ℕ) : ℝ) - (M : ℝ)) * φ := by
        push_cast; ring
      have ha2 : ((a : ℝ) - (M : ℝ) + 1 / 2) * φ + -(φ / 2) = ((a : ℝ) - (M : ℝ)) * φ := by ring
      rw [ha1, ha2]
    simp_rw [hstep]
    rw [Finset.sum_range_sub (fun a : ℕ => ee (((a : ℝ) - (M : ℝ)) * φ)) (2 * M)]
    have htop : (((2 * M : ℕ) : ℝ) - (M : ℝ)) * φ = (M : ℝ) * φ := by push_cast; ring
    have hbot : (((0 : ℕ) : ℝ) - (M : ℝ)) * φ = -((M : ℝ) * φ) := by simp
    rw [htop, hbot]
  rw [hLHS, hRHS, ee_sub_ee_neg ((M : ℝ) * φ),
    show 2 * Real.pi * ((M : ℝ) * φ) = 2 * Real.pi * (M : ℝ) * φ by ring]

/-- Orthogonality of `e(ℓ φ_k)` over `k ∈ range (2N)` for `|ℓ| ≤ 2N - 1`. -/
lemma sum_ee_rieszNode {N : ℕ} (hN : 1 ≤ N) {ℓ : ℤ} (hℓ : |ℓ| < 2 * (N : ℤ)) :
    (∑ k ∈ Finset.range (2 * N), ee ((ℓ : ℝ) * rieszNode N k)) =
      if ℓ = 0 then (2 * N : ℂ) else 0 := by
  by_cases h0 : ℓ = 0
  · subst h0; simp [ee_zero]
  · rw [if_neg h0]
    set ζ : ℂ := ee ((ℓ : ℝ) / (2 * (N : ℝ)))
    have hfactor : ∀ k : ℕ,
        ee ((ℓ : ℝ) * rieszNode N k) = ee ((ℓ : ℝ) / (4 * (N : ℝ))) * ζ ^ k := by
      intro k
      unfold rieszNode ζ ee
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; push_cast
      have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      field_simp [hNne]; ring
    simp_rw [hfactor]
    rw [← Finset.mul_sum]
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      unfold ζ ee at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨c, hc⟩ := h1
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hcast : (((ℓ : ℝ) / (2 * (N : ℝ)) : ℝ) : ℂ) = (c : ℂ) := by
        apply mul_left_cancel₀ hpi
        calc 2 * Real.pi * Complex.I * (((ℓ : ℝ) / (2 * (N : ℝ)) : ℝ) : ℂ)
            = (c : ℂ) * (2 * Real.pi * Complex.I) := hc
          _ = 2 * Real.pi * Complex.I * (c : ℂ) := mul_comm _ _
      have hR : (ℓ : ℝ) / (2 * (N : ℝ)) = (c : ℝ) := by exact_mod_cast hcast
      have hNne : (2 * (N : ℝ)) ≠ 0 := by positivity
      have hmul : (ℓ : ℝ) = (c : ℝ) * (2 * (N : ℝ)) := (div_eq_iff hNne).mp hR
      have hmulZ : ℓ = c * (2 * (N : ℤ)) := by exact_mod_cast hmul
      have hlt : |c * (2 * (N : ℤ))| < 2 * (N : ℤ) := by rwa [← hmulZ]
      rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < 2 * (N : ℤ))] at hlt
      have hcabs : |c| < 1 := by nlinarith
      have hc0 : c = 0 := abs_eq_zero.mp (by linarith [abs_nonneg c, Int.le_sub_one_of_lt hcabs])
      subst hc0; simp at hmulZ; exact h0 hmulZ
    have hζ_pow : ζ ^ (2 * N) = 1 := by
      unfold ζ ee
      rw [← Complex.exp_natCast_mul]
      have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      have heq : ((2 * N : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (((ℓ : ℝ) / (2 * (N : ℝ)) : ℝ) : ℂ)) =
          (ℓ : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hNne]
      rw [heq, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hζ_ne1, hζ_pow, sub_self, zero_div, mul_zero]

/-- Core trigonometric sum identity for M. Riesz interpolation:
for `1 ≤ m ≤ N`, `∑_{k < 2N} ((-1)^k / sin²(π φ_k)) * sin(2 π m φ_k) = 4 N m`. -/
lemma riesz_sin_sum {N m : ℕ} (hN : 1 ≤ N) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (∑ k ∈ Finset.range (2 * N),
      ((-1 : ℝ) ^ k / Real.sin (Real.pi * rieszNode N k) ^ 2) *
        Real.sin (2 * Real.pi * (m : ℝ) * rieszNode N k)) =
    4 * (N : ℝ) * (m : ℝ) := by
  suffices hC :
      (∑ k ∈ Finset.range (2 * N),
        (((-1 : ℝ) ^ k / Real.sin (Real.pi * rieszNode N k) ^ 2 *
          Real.sin (2 * Real.pi * (m : ℝ) * rieszNode N k) : ℝ) : ℂ)) =
      ((4 * (N : ℝ) * (m : ℝ) : ℝ) : ℂ) by
    rw [← Complex.ofReal_sum] at hC
    exact Complex.ofReal_injective hC
  have hterm : ∀ k ∈ Finset.range (2 * N),
      (((-1 : ℝ) ^ k / Real.sin (Real.pi * rieszNode N k) ^ 2 *
        Real.sin (2 * Real.pi * (m : ℝ) * rieszNode N k) : ℝ) : ℂ) =
      ∑ a ∈ Finset.range (2 * N), ∑ b ∈ Finset.range (2 * m),
        ee ((((a : ℤ) + (b : ℤ) - (N : ℤ) - (m : ℤ) + 1 : ℤ) : ℝ) * rieszNode N k) := by
    intro k hk
    have hklt : k < 2 * N := Finset.mem_range.mp hk
    have hsin_ne : Real.sin (Real.pi * rieszNode N k) ≠ 0 := (sin_rieszNode_pos hN hklt).ne'
    have hsplit : ((-1 : ℝ) ^ k / Real.sin (Real.pi * rieszNode N k) ^ 2 *
        Real.sin (2 * Real.pi * (m : ℝ) * rieszNode N k)) =
        (Real.sin (2 * Real.pi * (N : ℝ) * rieszNode N k) / Real.sin (Real.pi * rieszNode N k)) *
        (Real.sin (2 * Real.pi * (m : ℝ) * rieszNode N k) / Real.sin (Real.pi * rieszNode N k)) := by
      rw [sin_two_pi_N_rieszNode hN k]; ring
    rw [hsplit, Complex.ofReal_mul, sin_div_sin_eq_sum_ee N hsin_ne, sin_div_sin_eq_sum_ee m hsin_ne]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    rw [← ee_add]
    congr 1; push_cast; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hswap :
      (∑ a ∈ Finset.range (2 * N), ∑ k ∈ Finset.range (2 * N), ∑ b ∈ Finset.range (2 * m),
        ee ((((a : ℤ) + (b : ℤ) - (N : ℤ) - (m : ℤ) + 1 : ℤ) : ℝ) * rieszNode N k)) =
      ∑ a ∈ Finset.range (2 * N), ∑ b ∈ Finset.range (2 * m),
        ∑ k ∈ Finset.range (2 * N),
          ee ((((a : ℤ) + (b : ℤ) - (N : ℤ) - (m : ℤ) + 1 : ℤ) : ℝ) * rieszNode N k) := by
    apply Finset.sum_congr rfl; intro a _
    exact Finset.sum_comm
  rw [hswap]
  have heval :
      (∑ a ∈ Finset.range (2 * N), ∑ b ∈ Finset.range (2 * m),
        ∑ k ∈ Finset.range (2 * N),
          ee ((((a : ℤ) + (b : ℤ) - (N : ℤ) - (m : ℤ) + 1 : ℤ) : ℝ) * rieszNode N k)) =
      ∑ a ∈ Finset.range (2 * N), ∑ b ∈ Finset.range (2 * m),
        if (a : ℤ) + (b : ℤ) - (N : ℤ) - (m : ℤ) + 1 = 0 then (2 * N : ℂ) else 0 := by
    apply Finset.sum_congr rfl; intro a ha
    apply Finset.sum_congr rfl; intro b hb
    have halt : a < 2 * N := Finset.mem_range.mp ha
    have hblt : b < 2 * m := Finset.mem_range.mp hb
    apply sum_ee_rieszNode hN
    rw [abs_lt]; constructor <;> omega
  rw [heval, Finset.sum_comm]
  have hinner : ∀ b ∈ Finset.range (2 * m),
      (∑ a ∈ Finset.range (2 * N),
        if (a : ℤ) + (b : ℤ) - (N : ℤ) - (m : ℤ) + 1 = 0 then (2 * N : ℂ) else 0) = (2 * N : ℂ) := by
    intro b hb
    have hblt : b < 2 * m := Finset.mem_range.mp hb
    have hiff : ∀ a : ℕ, (a : ℤ) + (b : ℤ) - (N : ℤ) - (m : ℤ) + 1 = 0 ↔ a = N + m - 1 - b := by
      intro a; omega
    simp_rw [hiff]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

/-- Weight sum identity: `∑_{k < 2N} sin(π φ_k)^{-2} = 4 N²`. -/
lemma riesz_weight_sum {N : ℕ} (hN : 1 ≤ N) :
    (∑ k ∈ Finset.range (2 * N), (Real.sin (Real.pi * rieszNode N k) ^ 2)⁻¹) = 4 * (N : ℝ) ^ 2 := by
  have h := riesz_sin_sum hN hN le_rfl
  have hterm : ∀ k ∈ Finset.range (2 * N),
      ((-1 : ℝ) ^ k / Real.sin (Real.pi * rieszNode N k) ^ 2) *
        Real.sin (2 * Real.pi * (N : ℝ) * rieszNode N k) =
      (Real.sin (Real.pi * rieszNode N k) ^ 2)⁻¹ := by
    intro k _
    rw [sin_two_pi_N_rieszNode hN k]
    have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    calc (-1 : ℝ) ^ k / Real.sin (Real.pi * rieszNode N k) ^ 2 * (-1 : ℝ) ^ k
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) / Real.sin (Real.pi * rieszNode N k) ^ 2 := by ring
      _ = (Real.sin (Real.pi * rieszNode N k) ^ 2)⁻¹ := by rw [hsq, one_div]
  rw [Finset.sum_congr rfl hterm] at h
  linarith

set_option maxHeartbeats 400000 in
private lemma riesz_freq_sum {N : ℕ} (hN : 1 ≤ N) :
    ∀ m : ℤ, -(N : ℤ) ≤ m → m ≤ (N : ℤ) →
      (∑ k ∈ Finset.range (2 * N),
        (((-1 : ℝ) ^ k / Real.sin (Real.pi * rieszNode N k) ^ 2 : ℝ) : ℂ) *
          ee ((m : ℝ) * rieszNode N k)) =
      4 * Complex.I * (N : ℂ) * (m : ℂ) := by
    intro m hm1 hm2
    have hpair :
        (∑ k ∈ Finset.range (2 * N),
          (((-1 : ℝ) ^ k / Real.sin (Real.pi * rieszNode N k) ^ 2 : ℝ) : ℂ) *
            ee ((m : ℝ) * rieszNode N k)) =
        Complex.I * ∑ k ∈ Finset.range (2 * N),
          (((-1 : ℝ) ^ k / Real.sin (Real.pi * rieszNode N k) ^ 2 *
            Real.sin (2 * Real.pi * (m : ℝ) * rieszNode N k) : ℝ) : ℂ) := by
      have hrefl :
          (∑ k ∈ Finset.range (2 * N),
            (((-1 : ℝ) ^ k / Real.sin (Real.pi * rieszNode N k) ^ 2 : ℝ) : ℂ) *
              ee ((m : ℝ) * rieszNode N k)) =
          ∑ k ∈ Finset.range (2 * N),
            (-(((-1 : ℝ) ^ k / Real.sin (Real.pi * rieszNode N k) ^ 2 : ℝ) : ℂ)) *
              ee (-((m : ℝ) * rieszNode N k)) := by
        refine Finset.sum_bij (fun k _ => 2 * N - 1 - k) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_range] at hk₁ hk₂; omega
        · intro k hk; rw [Finset.mem_range] at hk; exact ⟨2 * N - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k hk
          have hklt : k < 2 * N := Finset.mem_range.mp hk
          have hnode : rieszNode N (2 * N - 1 - k) = 1 - rieszNode N k := by
            unfold rieszNode
            have hsub : ((2 * N - 1 - k : ℕ) : ℝ) = 2 * (N : ℝ) - 1 - (k : ℝ) := by
              rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
            rw [hsub]
            have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
            field_simp [hNne]; ring
          have hsin : Real.sin (Real.pi * rieszNode N (2 * N - 1 - k)) =
              Real.sin (Real.pi * rieszNode N k) := by
            rw [hnode, mul_sub, mul_one, Real.sin_pi_sub]
          have hsign : (-1 : ℝ) ^ (2 * N - 1 - k) = -((-1 : ℝ) ^ k) := by
            have hsum : (2 * N - 1 - k) + k = 2 * N - 1 := by omega
            have hmul : (-1 : ℝ) ^ (2 * N - 1 - k) * (-1 : ℝ) ^ k = -1 := by
              rw [← pow_add, hsum]
              exact Odd.neg_one_pow ⟨N - 1, by omega⟩
            have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
            calc (-1 : ℝ) ^ (2 * N - 1 - k)
                = (-1 : ℝ) ^ (2 * N - 1 - k) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by rw [hsq, mul_one]
              _ = ((-1 : ℝ) ^ (2 * N - 1 - k) * (-1 : ℝ) ^ k) * (-1 : ℝ) ^ k := by ring
              _ = -((-1 : ℝ) ^ k) := by rw [hmul]; ring
          have hee : ee (-((m : ℝ) * rieszNode N (2 * N - 1 - k))) = ee ((m : ℝ) * rieszNode N k) := by
            rw [hnode, mul_sub, mul_one, show -((m : ℝ) - (m : ℝ) * rieszNode N k) =
              (m : ℝ) * rieszNode N k + ((-m : ℤ) : ℝ) by push_cast; ring, ee_add, ee_int_real (-m), mul_one]
          rw [hsin, hsign, hee]; push_cast; ring
      have h2 :
          2 * (∑ k ∈ Finset.range (2 * N),
            (((-1 : ℝ) ^ k / Real.sin (Real.pi * rieszNode N k) ^ 2 : ℝ) : ℂ) *
              ee ((m : ℝ) * rieszNode N k)) =
          2 * (Complex.I * ∑ k ∈ Finset.range (2 * N),
            (((-1 : ℝ) ^ k / Real.sin (Real.pi * rieszNode N k) ^ 2 *
              Real.sin (2 * Real.pi * (m : ℝ) * rieszNode N k) : ℝ) : ℂ)) := by
        calc 2 * (∑ k ∈ Finset.range (2 * N),
                (((-1 : ℝ) ^ k / Real.sin (Real.pi * rieszNode N k) ^ 2 : ℝ) : ℂ) *
                  ee ((m : ℝ) * rieszNode N k))
            = (∑ k ∈ Finset.range (2 * N),
                (((-1 : ℝ) ^ k / Real.sin (Real.pi * rieszNode N k) ^ 2 : ℝ) : ℂ) *
                  ee ((m : ℝ) * rieszNode N k)) +
              (∑ k ∈ Finset.range (2 * N),
                (-(((-1 : ℝ) ^ k / Real.sin (Real.pi * rieszNode N k) ^ 2 : ℝ) : ℂ)) *
                  ee (-((m : ℝ) * rieszNode N k))) := by
              conv_lhs => rw [two_mul]
              congr 1
          _ = ∑ k ∈ Finset.range (2 * N),
                (((-1 : ℝ) ^ k / Real.sin (Real.pi * rieszNode N k) ^ 2 : ℝ) : ℂ) *
                  (ee ((m : ℝ) * rieszNode N k) - ee (-((m : ℝ) * rieszNode N k))) := by
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro k _; ring
          _ = 2 * (Complex.I * ∑ k ∈ Finset.range (2 * N),
                (((-1 : ℝ) ^ k / Real.sin (Real.pi * rieszNode N k) ^ 2 *
                  Real.sin (2 * Real.pi * (m : ℝ) * rieszNode N k) : ℝ) : ℂ)) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro k _
              have hdiff : ee ((m : ℝ) * rieszNode N k) - ee (-((m : ℝ) * rieszNode N k)) =
                  2 * Complex.I * (Real.sin (2 * Real.pi * (m : ℝ) * rieszNode N k) : ℂ) := by
                unfold ee
                have h1 : 2 * Real.pi * Complex.I * (((m : ℝ) * rieszNode N k : ℝ) : ℂ) =
                    ((2 * Real.pi * (m : ℝ) * rieszNode N k : ℝ) : ℂ) * Complex.I := by
                  push_cast; ring
                have h2 : 2 * Real.pi * Complex.I * ((-((m : ℝ) * rieszNode N k) : ℝ) : ℂ) =
                    ((-(2 * Real.pi * (m : ℝ) * rieszNode N k) : ℝ) : ℂ) * Complex.I := by
                  push_cast; ring
                rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
                push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
              rw [hdiff]; push_cast; ring
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2
    rw [hpair]
    rcases lt_trichotomy m 0 with hneg | rfl | hpos
    · set m' : ℕ := Int.toNat (-m)
      have hm'_eq : (m : ℝ) = -(m' : ℝ) := by
        have : (m' : ℤ) = -m := Int.toNat_of_nonneg (by omega)
        have h := congrArg (Int.cast (R := ℝ)) this
        push_cast at h; linarith
      have hm'1 : 1 ≤ m' := by omega
      have hm'N : m' ≤ N := by omega
      have hsumR := riesz_sin_sum hN hm'1 hm'N
      have hsum_neg :
          (∑ k ∈ Finset.range (2 * N),
            ((-1 : ℝ) ^ k / Real.sin (Real.pi * rieszNode N k) ^ 2 *
              Real.sin (2 * Real.pi * (m : ℝ) * rieszNode N k))) =
          -(4 * (N : ℝ) * (m' : ℝ)) := by
        rw [← hsumR, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro k _
        rw [hm'_eq, show 2 * Real.pi * -(m' : ℝ) * rieszNode N k =
          -(2 * Real.pi * (m' : ℝ) * rieszNode N k) by ring, Real.sin_neg]; ring
      have hcast :=
        (Complex.ofReal_sum (Finset.range (2 * N)) (fun k =>
          (-1 : ℝ) ^ k / Real.sin (Real.pi * rieszNode N k) ^ 2 *
            Real.sin (2 * Real.pi * (m : ℝ) * rieszNode N k))).symm.trans (congrArg Complex.ofReal hsum_neg)
      rw [hcast]
      have hmC : (m : ℂ) = -(m' : ℂ) := by exact_mod_cast hm'_eq
      rw [hmC]; push_cast; ring
    · simp
    · set m' : ℕ := Int.toNat m
      have hm'_eq : (m : ℝ) = (m' : ℝ) := by
        have : (m' : ℤ) = m := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this.symm
      have hm'1 : 1 ≤ m' := by omega
      have hm'N : m' ≤ N := by omega
      have hsumR := riesz_sin_sum hN hm'1 hm'N
      have hsum_pos :
          (∑ k ∈ Finset.range (2 * N),
            ((-1 : ℝ) ^ k / Real.sin (Real.pi * rieszNode N k) ^ 2 *
              Real.sin (2 * Real.pi * (m : ℝ) * rieszNode N k))) =
          4 * (N : ℝ) * (m' : ℝ) := by
        simp_rw [hm'_eq]; exact hsumR
      have hcast :=
        (Complex.ofReal_sum (Finset.range (2 * N)) (fun k =>
          (-1 : ℝ) ^ k / Real.sin (Real.pi * rieszNode N k) ^ 2 *
            Real.sin (2 * Real.pi * (m : ℝ) * rieszNode N k))).symm.trans (congrArg Complex.ofReal hsum_pos)
      rw [hcast]
      have hmC : (m : ℂ) = (m' : ℂ) := by exact_mod_cast hm'_eq
      rw [hmC]; push_cast; ring

/-- **M. Riesz interpolation formula** for trigonometric polynomials of degree `≤ N`. -/
theorem riesz_interpolation {N : ℕ} (hN : 1 ≤ N) (c : ℤ → ℂ) (φ : ℝ) :
    trigPolyDeriv N c φ =
      ((Real.pi / (2 * (N : ℝ)) : ℝ) : ℂ) *
        ∑ k ∈ Finset.range (2 * N),
          (((-1 : ℝ) ^ k / Real.sin (Real.pi * rieszNode N k) ^ 2 : ℝ) : ℂ) *
            trigPoly N c (φ + rieszNode N k) := by
  unfold trigPolyDeriv trigPoly
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro m hm
  have hmI := Finset.mem_Icc.mp hm
  have hinner :
      (∑ k ∈ Finset.range (2 * N),
        ((Real.pi / (2 * (N : ℝ)) : ℝ) : ℂ) *
          ((((-1 : ℝ) ^ k / Real.sin (Real.pi * rieszNode N k) ^ 2 : ℝ) : ℂ) *
            (c m * ee ((m : ℝ) * (φ + rieszNode N k))))) =
      ((Real.pi / (2 * (N : ℝ)) : ℝ) : ℂ) * c m * ee ((m : ℝ) * φ) *
        ∑ k ∈ Finset.range (2 * N),
          (((-1 : ℝ) ^ k / Real.sin (Real.pi * rieszNode N k) ^ 2 : ℝ) : ℂ) *
            ee ((m : ℝ) * rieszNode N k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [mul_add, ee_add]; ring
  rw [hinner, riesz_freq_sum hN m hmI.1 hmI.2]
  have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  push_cast; field_simp [hNne]; ring

/-- **D2 Lemma `lem:gem3a-bernstein` (`L¹` Bernstein inequality)**:
For `N ≥ 1` and `P(φ) = ∑_{|m| ≤ N} c m * e(m φ)`,
`∫_0^1 ‖P'(φ)‖ dφ ≤ 2 π N ∫_0^1 ‖P(φ)‖ dφ`. -/
theorem bernstein_L1 {N : ℕ} (hN : 1 ≤ N) (c : ℤ → ℂ) :
    (∫ φ in (0 : ℝ)..1, ‖trigPolyDeriv N c φ‖) ≤
      2 * Real.pi * (N : ℝ) * ∫ φ in (0 : ℝ)..1, ‖trigPoly N c φ‖ := by
  have hcont_P : Continuous (fun φ : ℝ => trigPoly N c φ) := by
    unfold trigPoly ee; fun_prop
  have hcont_P' : Continuous (fun φ : ℝ => trigPolyDeriv N c φ) := by
    unfold trigPolyDeriv ee; fun_prop
  have hpt : ∀ φ : ℝ, ‖trigPolyDeriv N c φ‖ ≤
      (Real.pi / (2 * (N : ℝ))) *
        ∑ k ∈ Finset.range (2 * N),
          (Real.sin (Real.pi * rieszNode N k) ^ 2)⁻¹ * ‖trigPoly N c (φ + rieszNode N k)‖ := by
    intro φ
    rw [riesz_interpolation hN c φ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc ‖∑ k ∈ Finset.range (2 * N),
            (((-1 : ℝ) ^ k / Real.sin (Real.pi * rieszNode N k) ^ 2 : ℝ) : ℂ) *
              trigPoly N c (φ + rieszNode N k)‖
        ≤ ∑ k ∈ Finset.range (2 * N),
            ‖(((-1 : ℝ) ^ k / Real.sin (Real.pi * rieszNode N k) ^ 2 : ℝ) : ℂ) *
              trigPoly N c (φ + rieszNode N k)‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range (2 * N),
            (Real.sin (Real.pi * rieszNode N k) ^ 2)⁻¹ * ‖trigPoly N c (φ + rieszNode N k)‖ := by
          apply Finset.sum_congr rfl; intro k _
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, abs_neg,
            abs_one, one_pow, abs_of_nonneg (sq_nonneg _), one_div]
  have hshift_int : ∀ a : ℝ,
      (∫ φ in (0 : ℝ)..1, ‖trigPoly N c (φ + a)‖) = ∫ φ in (0 : ℝ)..1, ‖trigPoly N c φ‖ := by
    intro a
    have hper : Function.Periodic (fun φ : ℝ => ‖trigPoly N c φ‖) 1 := by
      intro φ; simp [trigPoly_add_one]
    have h1 := intervalIntegral.integral_comp_add_right (f := fun φ : ℝ => ‖trigPoly N c φ‖)
      (a := (0 : ℝ)) (b := 1) a
    rw [zero_add, add_comm 1 a] at h1
    rw [h1, hper.intervalIntegral_add_eq a 0, zero_add]
  have hint_rhs : IntervalIntegrable
      (fun φ : ℝ => (Real.pi / (2 * (N : ℝ))) *
        ∑ k ∈ Finset.range (2 * N),
          (Real.sin (Real.pi * rieszNode N k) ^ 2)⁻¹ * ‖trigPoly N c (φ + rieszNode N k)‖)
      volume 0 1 := by
    have hc : Continuous (fun φ : ℝ => (Real.pi / (2 * (N : ℝ))) *
        ∑ k ∈ Finset.range (2 * N),
          (Real.sin (Real.pi * rieszNode N k) ^ 2)⁻¹ * ‖trigPoly N c (φ + rieszNode N k)‖) := by
      unfold trigPoly ee; fun_prop
    exact hc.intervalIntegrable 0 1
  calc (∫ φ in (0 : ℝ)..1, ‖trigPolyDeriv N c φ‖)
      ≤ ∫ φ in (0 : ℝ)..1, (Real.pi / (2 * (N : ℝ))) *
          ∑ k ∈ Finset.range (2 * N),
            (Real.sin (Real.pi * rieszNode N k) ^ 2)⁻¹ * ‖trigPoly N c (φ + rieszNode N k)‖ :=
        intervalIntegral.integral_mono_on (by norm_num) (hcont_P'.norm.intervalIntegrable 0 1)
          hint_rhs (fun φ _ => hpt φ)
    _ = (Real.pi / (2 * (N : ℝ))) *
          ∑ k ∈ Finset.range (2 * N),
            (Real.sin (Real.pi * rieszNode N k) ^ 2)⁻¹ *
              ∫ φ in (0 : ℝ)..1, ‖trigPoly N c (φ + rieszNode N k)‖ := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        have hsum_int : ∀ (S : Finset ℕ) (f : ℕ → ℝ → ℝ),
            (∀ k ∈ S, IntervalIntegrable (f k) volume 0 1) →
            (∫ φ in (0 : ℝ)..1, ∑ k ∈ S, f k φ) = ∑ k ∈ S, ∫ φ in (0 : ℝ)..1, f k φ := by
          intro S f
          classical
          induction S using Finset.induction_on with
          | empty => intro _; simp
          | @insert k s hk ih =>
            intro hf
            simp_rw [Finset.sum_insert hk]
            have h1 := hf k (Finset.mem_insert_self k s)
            have h2 : IntervalIntegrable (fun φ => ∑ j ∈ s, f j φ) volume 0 1 := by
              have h2' := IntervalIntegrable.sum s (fun j hj => hf j (Finset.mem_insert_of_mem hj))
              convert h2' using 1; ext φ; simp [Finset.sum_apply]
            rw [intervalIntegral.integral_add h1 h2,
              ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]
        rw [hsum_int]
        · apply Finset.sum_congr rfl; intro k _
          exact intervalIntegral.integral_const_mul _ _
        · intro k _
          have hc : Continuous (fun φ : ℝ =>
              (Real.sin (Real.pi * rieszNode N k) ^ 2)⁻¹ * ‖trigPoly N c (φ + rieszNode N k)‖) :=
            continuous_const.mul (hcont_P.norm.comp (continuous_id.add continuous_const))
          exact hc.intervalIntegrable 0 1
    _ = (Real.pi / (2 * (N : ℝ))) *
          (∑ k ∈ Finset.range (2 * N), (Real.sin (Real.pi * rieszNode N k) ^ 2)⁻¹) *
            ∫ φ in (0 : ℝ)..1, ‖trigPoly N c φ‖ := by
        simp_rw [hshift_int]
        rw [← Finset.sum_mul, mul_assoc]
    _ = 2 * Real.pi * (N : ℝ) * ∫ φ in (0 : ℝ)..1, ‖trigPoly N c φ‖ := by
        rw [riesz_weight_sum hN]
        have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
        field_simp [hNne]; ring


/-- **General 1D Sobolev–Gallagher Inequality on Arbitrary `δ`-Well-Spaced Points**:
For any `C¹` function `f : ℝ → ℂ`, `δ > 0`, and any finite set `S : Finset ℝ` inside
`[δ/2, 1 - δ/2]` with pairwise spacing `≥ δ`:
`∑ x ∈ S, ‖f x‖ ≤ (1 / δ) * (∫ θ in 0..1, ‖f θ‖) + (∫ θ in 0..1, ‖deriv f θ‖)`. -/
theorem sobolev_gallagher_well_spaced {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) {δ : ℝ} (hδ : 0 < δ)
    (S : Finset ℝ)
    (hmem : ∀ x ∈ S, δ / 2 ≤ x ∧ x ≤ 1 - δ / 2)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|) :
    ∑ x ∈ S, ‖f x‖ ≤
      (1 / δ) * (∫ θ in (0 : ℝ)..1, ‖f θ‖) + (∫ θ in (0 : ℝ)..1, ‖deriv f θ‖) := by
  have hcont_f : Continuous (fun θ => ‖f θ‖) := hf.continuous.norm
  have hcont_df : Continuous (fun θ => ‖deriv f θ‖) := (hf.continuous_deriv (by simp)).norm
  have hcell : ∀ a b θ : ℝ, a < b → a ≤ θ → θ ≤ b →
      ‖f θ‖ ≤ (1 / (b - a)) * (∫ t in a..b, ‖f t‖) + (∫ t in a..b, ‖deriv f t‖) := by
    intro a b θ hab haθ hθb
    have hpt : ∀ t ∈ Set.Icc a b, ‖f θ‖ ≤ ‖f t‖ + ∫ u in a..b, ‖deriv f u‖ := by
      intro t ht
      have hftc : f θ - f t = ∫ u in t..θ, deriv f u :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u _ => (hf.differentiable (by simp) u).hasDerivAt)
          ((hf.continuous_deriv (by simp)).intervalIntegrable t θ)).symm
      have hdiff : ‖f θ - f t‖ ≤ ∫ u in a..b, ‖deriv f u‖ := by
        rw [hftc]
        rcases le_total t θ with htθ | hθt
        · calc ‖∫ u in t..θ, deriv f u‖
              ≤ ∫ u in t..θ, ‖deriv f u‖ := intervalIntegral.norm_integral_le_integral_norm htθ
            _ ≤ ∫ u in a..b, ‖deriv f u‖ := by
                have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
                  (a := a) (b := t) (c := θ) (hcont_df.intervalIntegrable _ _) (hcont_df.intervalIntegrable _ _)
                have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
                  (a := a) (b := θ) (c := b) (hcont_df.intervalIntegrable _ _) (hcont_df.intervalIntegrable _ _)
                have hn1 : 0 ≤ ∫ u in a..t, ‖deriv f u‖ :=
                  intervalIntegral.integral_nonneg ht.1 (fun _ _ => norm_nonneg _)
                have hn2 : 0 ≤ ∫ u in θ..b, ‖deriv f u‖ :=
                  intervalIntegral.integral_nonneg hθb (fun _ _ => norm_nonneg _)
                linarith
        · rw [intervalIntegral.integral_symm, norm_neg]
          calc ‖∫ u in θ..t, deriv f u‖
              ≤ ∫ u in θ..t, ‖deriv f u‖ := intervalIntegral.norm_integral_le_integral_norm hθt
            _ ≤ ∫ u in a..b, ‖deriv f u‖ := by
                have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
                  (a := a) (b := θ) (c := t) (hcont_df.intervalIntegrable _ _) (hcont_df.intervalIntegrable _ _)
                have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
                  (a := a) (b := t) (c := b) (hcont_df.intervalIntegrable _ _) (hcont_df.intervalIntegrable _ _)
                have hn1 : 0 ≤ ∫ u in a..θ, ‖deriv f u‖ :=
                  intervalIntegral.integral_nonneg haθ (fun _ _ => norm_nonneg _)
                have hn2 : 0 ≤ ∫ u in t..b, ‖deriv f u‖ :=
                  intervalIntegral.integral_nonneg ht.2 (fun _ _ => norm_nonneg _)
                linarith
      have htri : ‖f θ‖ ≤ ‖f t‖ + ‖f θ - f t‖ := by
        have : f θ = f t + (f θ - f t) := by ring
        conv_lhs => rw [this]
        exact norm_add_le _ _
      linarith
    have hint_le := intervalIntegral.integral_mono_on (μ := volume) hab.le
      (continuous_const.intervalIntegrable a b)
      ((hcont_f.intervalIntegrable a b).add (continuous_const.intervalIntegrable a b)) hpt
    rw [intervalIntegral.integral_const, intervalIntegral.integral_add
      (hcont_f.intervalIntegrable a b) (continuous_const.intervalIntegrable a b),
      intervalIntegral.integral_const] at hint_le
    simp only [smul_eq_mul] at hint_le
    have hba : 0 < b - a := sub_pos.2 hab
    have hdiv := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.2 hba.le)
    rw [← mul_assoc, inv_mul_cancel₀ hba.ne', one_mul] at hdiv
    have hrhs : (b - a)⁻¹ * ((∫ t in a..b, ‖f t‖) + (b - a) * ∫ u in a..b, ‖deriv f u‖) =
        (1 / (b - a)) * (∫ t in a..b, ‖f t‖) + ∫ u in a..b, ‖deriv f u‖ := by
      field_simp [hba.ne']
    linarith
  have hsum_list : ∀ (g : ℝ → ℝ), Continuous g → (∀ t, 0 ≤ g t) →
      ∀ (L : List ℝ) (lo : ℝ), lo ≤ 1 →
        (∀ x ∈ L, lo + δ / 2 ≤ x ∧ x ≤ 1 - δ / 2) →
        L.Pairwise (fun x y => x + δ ≤ y) →
        (L.map (fun x => ∫ t in (x - δ / 2)..(x + δ / 2), g t)).sum ≤ ∫ t in lo..1, g t := by
    intro g hg_cont hg_nn L
    induction L with
    | nil =>
      intro lo hlo _ _
      simpa using intervalIntegral.integral_nonneg hlo (fun t _ => hg_nn t)
    | cons x xs ih =>
      intro lo hlo hmemL hpw
      rw [List.pairwise_cons] at hpw
      have hx_mem := hmemL x (List.mem_cons_self ..)
      have hx_lo : lo ≤ x - δ / 2 := by linarith [hx_mem.1]
      have hx_hi : x + δ / 2 ≤ 1 := by linarith [hx_mem.2]
      have htail := ih (x + δ / 2) hx_hi (fun y hy => by
        have hxy := hpw.1 y hy
        have hym := hmemL y (List.mem_cons_of_mem x hy)
        exact ⟨by linarith, hym.2⟩) hpw.2
      simp only [List.map_cons, List.sum_cons]
      have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := lo) (b := x - δ / 2) (c := x + δ / 2)
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
      have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := lo) (b := x + δ / 2) (c := 1)
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
      have hn1 : 0 ≤ ∫ t in lo..(x - δ / 2), g t :=
        intervalIntegral.integral_nonneg hx_lo (fun t _ => hg_nn t)
      linarith
  set L : List ℝ := S.sort (· ≤ ·)
  have hL_mem : ∀ x ∈ L, x ∈ S := fun x hx => (Finset.mem_sort (r := (· ≤ ·))).1 hx
  have hL_pw : L.Pairwise (fun x y => x + δ ≤ y) := by
    have hnd : L.Nodup := Finset.sort_nodup (r := (· ≤ ·)) S
    have hsorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
    have hpair := List.Pairwise.and hnd hsorted
    refine hpair.imp_of_mem fun {x y} hx hy ⟨hne, hle⟩ => ?_
    have hs := hsep x (hL_mem x hx) y (hL_mem y hy) hne
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)] at hs
    linarith
  have hsum_cells : ∀ g : ℝ → ℝ, Continuous g → (∀ t, 0 ≤ g t) →
      ∑ x ∈ S, (∫ t in (x - δ / 2)..(x + δ / 2), g t) ≤ ∫ t in (0 : ℝ)..1, g t := by
    intro g hg_cont hg_nn
    have hlist_eq : ∑ x ∈ S, (∫ t in (x - δ / 2)..(x + δ / 2), g t) =
        (L.map (fun x => ∫ t in (x - δ / 2)..(x + δ / 2), g t)).sum := by
      have h1 : ∑ x ∈ S, (∫ t in (x - δ / 2)..(x + δ / 2), g t) =
          (S.toList.map (fun x => ∫ t in (x - δ / 2)..(x + δ / 2), g t)).sum := by
        rw [Finset.sum, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rw [h1]
      exact ((Finset.sort_perm_toList S (· ≤ ·)).map _).sum_eq.symm
    rw [hlist_eq]
    exact hsum_list g hg_cont hg_nn L 0 zero_le_one (fun x hx => by
      have hm := hmem x (hL_mem x hx); exact ⟨by linarith, hm.2⟩) hL_pw
  have hstep : ∑ x ∈ S, ‖f x‖ ≤
      (1 / δ) * ∑ x ∈ S, (∫ t in (x - δ / 2)..(x + δ / 2), ‖f t‖) +
      ∑ x ∈ S, (∫ t in (x - δ / 2)..(x + δ / 2), ‖deriv f t‖) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have hlen : (x + δ / 2) - (x - δ / 2) = δ := by ring
    have hc := hcell (x - δ / 2) (x + δ / 2) x (by linarith) (by linarith) (by linarith)
    rwa [hlen] at hc
  have hs1 := hsum_cells (fun t => ‖f t‖) hcont_f (fun _ => norm_nonneg _)
  have hs2 := hsum_cells (fun t => ‖deriv f t‖) hcont_df (fun _ => norm_nonneg _)
  have h1 : (1 / δ) * ∑ x ∈ S, (∫ t in (x - δ / 2)..(x + δ / 2), ‖f t‖) ≤
      (1 / δ) * ∫ t in (0 : ℝ)..1, ‖f t‖ :=
    mul_le_mul_of_nonneg_left hs1 (by positivity)
  linarith

end DigitSums.H1.EndBlock
