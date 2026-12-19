import Mathlib

/-!
# Structural & Algebraic Theorems for Paper 1, Theorem 1.1(b1)–(b5)

Unconditional, completely self-contained Lean 4 proofs of the algebraic and
combinatorial pillars of Sections 6–7 of `Paper1-v3.6.tex`:

1. `cell_char_expansion` & `cell_char_l1_mass` — Exact finite Fourier expansion
   of `t` polynomial digit congruences mod `r` into additive characters with `L¹` mass `1`.
2. `well_factorable_split_bounds` & `unfactored_split_bounds` — Exponent accounting
   for well-factorable (`1/2 - ε`) and unfactored (`1/3 - ε`) bilinear decompositions.
3. `dirichlet_vaughan_identity`, `mu_vaughan_identity`, `liouville_eq_mu_conv_sq` —
   Exact Dirichlet convolution identities (`eq:mu-identity`) for `μ` and `λ`.
4. `primitive_char_mobius_inversion` — Finite Möbius inversion removing coprimality
   `(a, q) = 1` in Prop. 7.4 Step 1.
5. `binary_additive_phase_to_multilinear_poly` — Theorem 1.1(b5) reduction of any
   degree-`≤ d` binary additive phase `(ZMod 2)^n → ℝ/ℤ` to a multilinear integer
   polynomial divided by `2^d`.
6. `maynard_tuple_admissible` — Explicit admissible strictly increasing `k`-tuple
   `h_i = (i + 1) · k!` for Theorem 1.1(b4).

All proofs are complete and rely only on standard Lean/Mathlib foundations.
-/

namespace B1B5Algebra

open scoped BigOperators Classical
open Complex Finset

/-! ## 1. Finite Fourier Expansion of Polynomial Digit Cells -/

/-- Additive character `e(t) = exp(2π i t)`. -/
noncomputable def ePhase (t : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

lemma ePhase_add (x y : ℝ) : ePhase (x + y) = ePhase x * ePhase y := by
  simp only [ePhase]
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma ePhase_int (k : ℤ) : ePhase (k : ℝ) = 1 := by
  simp only [ePhase]
  have h : ((2 * Real.pi * (k : ℝ) : ℝ) * Complex.I) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma norm_ePhase (x : ℝ) : ‖ePhase x‖ = 1 := by
  simp only [ePhase]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

/-- Orthogonality of additive characters mod `r`:
`(1/r) ∑_{c ∈ Fin r} e(c * z / r) = 1` if `(r : ℤ) ∣ z`, else `0`. -/
lemma char_orthogonality_mod (r : ℕ) (hr : 1 ≤ r) (z : ℤ) :
    ((r : ℂ)⁻¹ * ∑ c : Fin r, ePhase (((c.val : ℤ) * z : ℤ) / (r : ℝ))) =
      if (r : ℤ) ∣ z then 1 else 0 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  by_cases hdvd : (r : ℤ) ∣ z
  · simp only [hdvd, ↓reduceIte]
    rcases hdvd with ⟨k, rfl⟩
    have hterm : ∀ c : Fin r, ePhase (((c.val : ℤ) * ((r : ℤ) * k) : ℤ) / (r : ℝ)) = 1 := by
      intro c
      have harg : (((c.val : ℤ) * ((r : ℤ) * k) : ℤ) : ℝ) / (r : ℝ) = (((c.val : ℤ) * k : ℤ) : ℝ) := by
        push_cast; field_simp [ne_of_gt hr_pos]
      rw [harg, ePhase_int]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hr_ne
  · simp only [hdvd, ↓reduceIte]
    set ζ : ℂ := ePhase ((z : ℝ) / (r : ℝ))
    have hζ_pow : ∀ c : Fin r, ePhase (((c.val : ℤ) * z : ℤ) / (r : ℝ)) = ζ ^ c.val := by
      intro c
      simp only [ζ, ePhase]
      rw [← Complex.exp_natCast_mul]
      congr 1; push_cast; ring
    have hζ_r : ζ ^ r = 1 := by
      simp only [ζ, ePhase]
      rw [← Complex.exp_natCast_mul]
      have h : (r : ℂ) * (((2 * Real.pi * ((z : ℝ) / (r : ℝ)) : ℝ) * Complex.I)) =
          (z : ℂ) * (2 * Real.pi * Complex.I) := by
        have hrC : (r : ℂ) ≠ 0 := hr_ne
        push_cast; field_simp [hrC]
      rw [h, Complex.exp_int_mul_two_pi_mul_I]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      simp only [ζ, ePhase] at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        apply mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have hreal : ((z : ℝ) / (r : ℝ) : ℂ) = (k : ℂ) := by
        apply mul_right_cancel₀ hpi
        calc ((z : ℝ) / (r : ℝ) : ℂ) * (2 * Real.pi * Complex.I)
            = ((2 * Real.pi * ((z : ℝ) / (r : ℝ)) : ℝ) * Complex.I) := by push_cast; ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      have hreal' : (z : ℝ) / (r : ℝ) = (k : ℝ) := by exact_mod_cast hreal
      have hmul : (z : ℝ) = (r : ℝ) * (k : ℝ) := by
        have := (div_eq_iff (ne_of_gt hr_pos)).mp hreal'
        linarith
      have hint : z = (r : ℤ) * k := by exact_mod_cast hmul
      exact hdvd ⟨k, hint⟩
    have hsum_zero : (∑ c : Fin r, ζ ^ c.val) = 0 := by
      have hgeom : (∑ c ∈ Finset.range r, ζ ^ c) * (ζ - 1) = ζ ^ r - 1 := geom_sum_mul ζ r
      rw [hζ_r, sub_self] at hgeom
      have hfin : (∑ c : Fin r, ζ ^ c.val) = ∑ c ∈ Finset.range r, ζ ^ c := Fin.sum_univ_eq_sum_range _ r
      rw [hfin]
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)
    simp only [hζ_pow, hsum_zero, mul_zero]

/-- **Theorem 1 (Section 6 `cell_char_expansion`)**:
Expanding `t` congruences `vals j ≡ vs j [ZMOD r]` with an additive phase `e(qVal / r)`
as a linear combination of `r^t` pure additive characters with total `L¹` coefficient mass `1`. -/
theorem cell_char_expansion (r t : ℕ) (hr : 1 ≤ r)
    (qVal : ℤ) (vals vs : Fin t → ℤ) :
    (if (∀ j : Fin t, vals j ≡ vs j [ZMOD (r : ℤ)]) then ePhase ((qVal : ℝ) / (r : ℝ)) else 0) =
      ∑ c : Fin t → Fin r,
        (((r : ℂ) ^ t)⁻¹ * ePhase (-(∑ j : Fin t, ((c j).val : ℝ) * (vs j : ℝ)) / (r : ℝ))) *
          ePhase (((qVal : ℝ) + ∑ j : Fin t, ((c j).val : ℝ) * (vals j : ℝ)) / (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hprod :
      (∏ j : Fin t,
        ((r : ℂ)⁻¹ * ∑ c : Fin r, ePhase ((((c.val : ℤ) * (vals j - vs j) : ℤ) : ℝ) / (r : ℝ)))) =
      (if (∀ j : Fin t, vals j ≡ vs j [ZMOD (r : ℤ)]) then (1 : ℂ) else 0) := by
    have h1 : ∀ j : Fin t,
        ((r : ℂ)⁻¹ * ∑ c : Fin r, ePhase ((((c.val : ℤ) * (vals j - vs j) : ℤ) : ℝ) / (r : ℝ))) =
          if vals j ≡ vs j [ZMOD (r : ℤ)] then 1 else 0 := by
      intro j
      rw [char_orthogonality_mod r hr (vals j - vs j)]
      have hiff : ((r : ℤ) ∣ vals j - vs j) ↔ (vals j ≡ vs j [ZMOD (r : ℤ)]) := by
        rw [Int.modEq_iff_dvd, dvd_sub_comm]
      by_cases h : (r : ℤ) ∣ vals j - vs j
      · simp only [h, hiff.mp h, ↓reduceIte]
      · simp only [h, mt hiff.mpr h, ↓reduceIte]
    simp only [h1]
    by_cases hall : ∀ j : Fin t, vals j ≡ vs j [ZMOD (r : ℤ)]
    · simp [hall]
    · simp only [hall, ↓reduceIte]
      push Not at hall
      rcases hall with ⟨j0, hj0⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j0) (by simp only [hj0, ↓reduceIte])
  have hmul :
      (if (∀ j : Fin t, vals j ≡ vs j [ZMOD (r : ℤ)]) then ePhase ((qVal : ℝ) / (r : ℝ)) else 0) =
        ePhase ((qVal : ℝ) / (r : ℝ)) *
          (if (∀ j : Fin t, vals j ≡ vs j [ZMOD (r : ℤ)]) then (1 : ℂ) else 0) := by
    split_ifs <;> simp
  rw [hmul, ← hprod]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  rw [Fintype.prod_sum]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  have hprod_e : (∏ j : Fin t, ePhase ((((c j).val : ℤ) * (vals j - vs j) : ℤ) / (r : ℝ))) =
      ePhase ((∑ j : Fin t, ((c j).val : ℝ) * ((vals j : ℝ) - (vs j : ℝ))) / (r : ℝ)) := by
    have hsum_div : (∑ j : Fin t, ((c j).val : ℝ) * ((vals j : ℝ) - (vs j : ℝ))) / (r : ℝ) =
        ∑ j : Fin t, ((((c j).val : ℤ) * (vals j - vs j) : ℤ) : ℝ) / (r : ℝ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro j _; push_cast; ring
    rw [hsum_div]
    simp only [ePhase]
    rw [← Complex.exp_sum]
    congr 1
    rw [← Finset.sum_mul]
    congr 1
    push_cast
    rw [← Finset.mul_sum]
  rw [hprod_e]
  have hcomb :
      ePhase ((qVal : ℝ) / (r : ℝ)) *
        ePhase ((∑ j : Fin t, ((c j).val : ℝ) * ((vals j : ℝ) - (vs j : ℝ))) / (r : ℝ)) =
      ePhase (-(∑ j : Fin t, ((c j).val : ℝ) * (vs j : ℝ)) / (r : ℝ)) *
        ePhase (((qVal : ℝ) + ∑ j : Fin t, ((c j).val : ℝ) * (vals j : ℝ)) / (r : ℝ)) := by
    rw [← ePhase_add, ← ePhase_add]
    congr 1
    have hsub : (∑ j : Fin t, ((c j).val : ℝ) * ((vals j : ℝ) - (vs j : ℝ))) =
        (∑ j : Fin t, ((c j).val : ℝ) * (vals j : ℝ)) -
        (∑ j : Fin t, ((c j).val : ℝ) * (vs j : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hsub]
    field_simp [ne_of_gt hr_pos]; ring
  calc ePhase ((qVal : ℝ) / (r : ℝ)) *
        (((r : ℂ) ^ t)⁻¹ * ePhase ((∑ j : Fin t, ((c j).val : ℝ) * ((vals j : ℝ) - (vs j : ℝ))) / (r : ℝ)))
      = ((r : ℂ) ^ t)⁻¹ * (ePhase ((qVal : ℝ) / (r : ℝ)) *
          ePhase ((∑ j : Fin t, ((c j).val : ℝ) * ((vals j : ℝ) - (vs j : ℝ))) / (r : ℝ))) := by ring
    _ = ((r : ℂ) ^ t)⁻¹ * (ePhase (-(∑ j : Fin t, ((c j).val : ℝ) * (vs j : ℝ)) / (r : ℝ)) *
          ePhase (((qVal : ℝ) + ∑ j : Fin t, ((c j).val : ℝ) * (vals j : ℝ)) / (r : ℝ))) := by rw [hcomb]
    _ = (((r : ℂ) ^ t)⁻¹ * ePhase (-(∑ j : Fin t, ((c j).val : ℝ) * (vs j : ℝ)) / (r : ℝ))) *
          ePhase (((qVal : ℝ) + ∑ j : Fin t, ((c j).val : ℝ) * (vals j : ℝ)) / (r : ℝ)) := by ring

/-- The `L¹` mass of the Fourier coefficients in `cell_char_expansion` is identically `1`. -/
theorem cell_char_l1_mass (r t : ℕ) (hr : 1 ≤ r) (vs : Fin t → ℤ) :
    (∑ c : Fin t → Fin r,
      ‖((r : ℂ) ^ t)⁻¹ * ePhase (-(∑ j : Fin t, ((c j).val : ℝ) * (vs j : ℝ)) / (r : ℝ))‖) = 1 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hterm : ∀ c : Fin t → Fin r,
      ‖((r : ℂ) ^ t)⁻¹ * ePhase (-(∑ j : Fin t, ((c j).val : ℝ) * (vs j : ℝ)) / (r : ℝ))‖ =
        ((r : ℝ) ^ t)⁻¹ := by
    intro c
    rw [norm_mul, norm_ePhase, mul_one, norm_inv, norm_pow, Complex.norm_natCast]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const, nsmul_eq_mul]
  push_cast
  have hne : ((r : ℝ) ^ t) ≠ 0 := pow_ne_zero t (ne_of_gt hr_pos)
  exact mul_inv_cancel₀ hne

/-! ## 2. Bilinear Factorization Split Bounds (Levels `1/2 - ε` and `1/3 - ε`) -/

/-- **Theorem 2a (Paper 1 Section 7, Well-Factorable Split Bounds, Level `1/2 - ε`)**:
With `A * B = N`, `N^ε ≤ A`, `N^{1/2} ≤ B`, and `1 ≤ Q₀ ≤ N^{1/2 - ε}`,
setting `D₁ = min Q₀ (A * N^{-ε})` and `D₂ = Q₀ / D₁` gives `1 ≤ D₁, D₂`,
`D₁ * D₂ = Q₀`, `D₁ / A ≤ N^{-ε}`, and `B / (D₁ * D₂^2) ≥ N^ε`. -/
theorem well_factorable_split_bounds (N A B Q0 ε : ℝ)
    (hN : 1 < N) (hε : 0 < ε) (hε_ub : ε < 1 / 4)
    (hA : N ^ ε ≤ A) (hB : N ^ ((1 : ℝ) / 2) ≤ B) (hAB : A * B = N)
    (hQ1 : 1 ≤ Q0) (hQ_ub : Q0 ≤ N ^ ((1 : ℝ) / 2 - ε)) :
    ∃ D1 D2 : ℝ, 1 ≤ D1 ∧ 1 ≤ D2 ∧ D1 * D2 = Q0 ∧
      D1 / A ≤ N ^ (-ε) ∧
      N ^ ε ≤ B / (D1 * D2 ^ 2) := by
  have hN_pos : 0 < N := by linarith
  have hNe_pos : 0 < N ^ ε := Real.rpow_pos_of_pos hN_pos ε
  have hA_pos : 0 < A := lt_of_lt_of_le hNe_pos hA
  have hQ_pos : 0 < Q0 := by linarith
  have hAN_ge_1 : 1 ≤ A * N ^ (-ε) := by
    rw [Real.rpow_neg (le_of_lt hN_pos), ← div_eq_mul_inv, one_le_div hNe_pos]
    exact hA
  let D1 : ℝ := min Q0 (A * N ^ (-ε))
  let D2 : ℝ := Q0 / D1
  have hD1_ge_1 : 1 ≤ D1 := le_min hQ1 hAN_ge_1
  have hD1_pos : 0 < D1 := by linarith
  have hD1_le_Q0 : D1 ≤ Q0 := min_le_left _ _
  have hD2_ge_1 : 1 ≤ D2 := (one_le_div hD1_pos).mpr hD1_le_Q0
  have hD12 : D1 * D2 = Q0 := mul_div_cancel₀ Q0 (ne_of_gt hD1_pos)
  refine ⟨D1, D2, hD1_ge_1, hD2_ge_1, hD12, ?_, ?_⟩
  · rw [div_le_iff₀ hA_pos]
    calc D1 ≤ A * N ^ (-ε) := min_le_right _ _
      _ = N ^ (-ε) * A := by ring
  · have hD2_pos : 0 < D2 := by linarith
    have hdenom_pos : 0 < D1 * D2 ^ 2 := by positivity
    rw [le_div_iff₀ hdenom_pos]
    have hmul : D1 * D2 ^ 2 = Q0 * D2 := by
      calc D1 * D2 ^ 2 = (D1 * D2) * D2 := by ring
        _ = Q0 * D2 := by rw [hD12]
    rw [hmul]
    by_cases hcase : Q0 ≤ A * N ^ (-ε)
    · have hD1_eq : D1 = Q0 := min_eq_left hcase
      have hD2_eq : D2 = 1 := by simp [D2, hD1_eq, div_self (ne_of_gt hQ_pos)]
      rw [hD2_eq, mul_one]
      calc N ^ ε * Q0 ≤ N ^ ε * N ^ ((1 : ℝ) / 2 - ε) :=
            mul_le_mul_of_nonneg_left hQ_ub (le_of_lt hNe_pos)
        _ = N ^ (ε + ((1 : ℝ) / 2 - ε)) := (Real.rpow_add hN_pos _ _).symm
        _ = N ^ ((1 : ℝ) / 2) := by ring_nf
        _ ≤ B := hB
    · push Not at hcase
      have hD1_eq : D1 = A * N ^ (-ε) := min_eq_right (le_of_lt hcase)
      have hD2_eq : D2 = Q0 * N ^ ε / A := by
        simp only [D2, hD1_eq, Real.rpow_neg (le_of_lt hN_pos)]
        field_simp [ne_of_gt hA_pos, ne_of_gt hNe_pos]
      rw [hD2_eq]
      have hQ2 : Q0 ^ 2 ≤ N ^ (1 - 2 * ε) := by
        calc Q0 ^ 2 ≤ (N ^ ((1 : ℝ) / 2 - ε)) ^ 2 := pow_le_pow_left₀ (le_of_lt hQ_pos) hQ_ub 2
          _ = (N ^ ((1 : ℝ) / 2 - ε)) ^ (2 : ℝ) := by norm_cast
          _ = N ^ (((1 : ℝ) / 2 - ε) * 2) := (Real.rpow_mul (le_of_lt hN_pos) _ _).symm
          _ = N ^ (1 - 2 * ε) := by ring_nf
      have hstep : N ^ ε * (Q0 * (Q0 * N ^ ε / A)) = (N ^ (2 * ε) * Q0 ^ 2) / A := by
        have h2e : N ^ ε * N ^ ε = N ^ (2 * ε) := by
          rw [← Real.rpow_add hN_pos]; ring_nf
        field_simp [ne_of_gt hA_pos]
        rw [sq, h2e]
      rw [hstep, div_le_iff₀ hA_pos]
      calc N ^ (2 * ε) * Q0 ^ 2
          ≤ N ^ (2 * ε) * N ^ (1 - 2 * ε) :=
            mul_le_mul_of_nonneg_left hQ2 (le_of_lt (Real.rpow_pos_of_pos hN_pos _))
        _ = N ^ (2 * ε + (1 - 2 * ε)) := (Real.rpow_add hN_pos _ _).symm
        _ = N ^ (1 : ℝ) := by ring_nf
        _ = N := Real.rpow_one N
        _ = B * A := by linarith

/-- **Theorem 2b (Paper 1 Section 7, Unfactored Split Bounds, Level `1/3 - ε`)**:
With `A * B = N`, `N^ε ≤ A`, `N^{1/2} ≤ B`, and `1 ≤ Q ≤ N^{1/3 - ε}`,
taking `(D₁, D₂) = (Q, 1)` when `A ≥ Q * N^ε` and `(1, Q)` otherwise gives
`D₁ / A ≤ N^{-ε}` and `B / (D₁ * D₂^2) ≥ N^ε`. -/
theorem unfactored_split_bounds (N A B Q ε : ℝ)
    (hN : 1 < N) (hε : 0 < ε) (hε_ub : ε < 1 / 6)
    (hA : N ^ ε ≤ A) (hB : N ^ ((1 : ℝ) / 2) ≤ B) (hAB : A * B = N)
    (hQ1 : 1 ≤ Q) (hQ_ub : Q ≤ N ^ ((1 : ℝ) / 3 - ε)) :
    ∃ D1 D2 : ℝ, (D1 = Q ∧ D2 = 1 ∨ D1 = 1 ∧ D2 = Q) ∧
      D1 / A ≤ N ^ (-ε) ∧
      N ^ ε ≤ B / (D1 * D2 ^ 2) := by
  have hN_pos : 0 < N := by linarith
  have hNe_pos : 0 < N ^ ε := Real.rpow_pos_of_pos hN_pos ε
  have hA_pos : 0 < A := lt_of_lt_of_le hNe_pos hA
  have hQ_pos : 0 < Q := by linarith
  by_cases hcase : Q * N ^ ε ≤ A
  · refine ⟨Q, 1, Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩
    · rw [div_le_iff₀ hA_pos, Real.rpow_neg (le_of_lt hN_pos)]
      have h1 : Q ≤ A / N ^ ε := (le_div_iff₀ hNe_pos).mpr hcase
      rw [div_eq_mul_inv] at h1
      linarith
    · simp only [one_pow, mul_one]
      rw [le_div_iff₀ hQ_pos]
      calc N ^ ε * Q ≤ N ^ ε * N ^ ((1 : ℝ) / 3 - ε) :=
            mul_le_mul_of_nonneg_left hQ_ub (le_of_lt hNe_pos)
        _ = N ^ (ε + ((1 : ℝ) / 3 - ε)) := (Real.rpow_add hN_pos _ _).symm
        _ = N ^ ((1 : ℝ) / 3) := by ring_nf
        _ ≤ N ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (le_of_lt hN) (by norm_num)
        _ ≤ B := hB
  · push Not at hcase
    refine ⟨1, Q, Or.inr ⟨rfl, rfl⟩, ?_, ?_⟩
    · rw [Real.rpow_neg (le_of_lt hN_pos), one_div]
      exact inv_anti₀ hNe_pos hA
    · simp only [one_mul]
      rw [le_div_iff₀ (by positivity : 0 < Q ^ 2)]
      have hQ3 : Q ^ 3 ≤ N ^ (1 - 3 * ε) := by
        calc Q ^ 3 ≤ (N ^ ((1 : ℝ) / 3 - ε)) ^ 3 := pow_le_pow_left₀ (le_of_lt hQ_pos) hQ_ub 3
          _ = (N ^ ((1 : ℝ) / 3 - ε)) ^ (3 : ℝ) := by norm_cast
          _ = N ^ (((1 : ℝ) / 3 - ε) * 3) := (Real.rpow_mul (le_of_lt hN_pos) _ _).symm
          _ = N ^ (1 - 3 * ε) := by ring_nf
      have hmul : A * (N ^ ε * Q ^ 2) ≤ N ^ (2 * ε) * Q ^ 3 := by
        have h1 : A * (N ^ ε * Q ^ 2) ≤ (Q * N ^ ε) * (N ^ ε * Q ^ 2) :=
          mul_le_mul_of_nonneg_right (le_of_lt hcase) (by positivity)
        have h2 : (Q * N ^ ε) * (N ^ ε * Q ^ 2) = (N ^ ε * N ^ ε) * Q ^ 3 := by ring
        have h3 : N ^ ε * N ^ ε = N ^ (2 * ε) := by rw [← Real.rpow_add hN_pos]; ring_nf
        rw [h2, h3] at h1; exact h1
      have hNle : N ^ (2 * ε) * Q ^ 3 ≤ N := by
        calc N ^ (2 * ε) * Q ^ 3
            ≤ N ^ (2 * ε) * N ^ (1 - 3 * ε) :=
              mul_le_mul_of_nonneg_left hQ3 (le_of_lt (Real.rpow_pos_of_pos hN_pos _))
          _ = N ^ (2 * ε + (1 - 3 * ε)) := (Real.rpow_add hN_pos _ _).symm
          _ = N ^ (1 - ε) := by ring_nf
          _ ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_of_lt hN) (by linarith)
          _ = N := Real.rpow_one N
      have hABle : A * (N ^ ε * Q ^ 2) ≤ A * B := by linarith
      exact le_of_mul_le_mul_left hABle hA_pos

/-! ## 3. Vaughan / Dirichlet Identities for `μ` and `λ` (`eq:mu-identity`) -/

/-- Dirichlet convolution of two arithmetic functions `ℕ → ℝ`. -/
def dConv (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, f d * g (n / d)

/-- Cutoff `f_≤U(d) = f(d)` if `d ≤ U`, else `0`. -/
def truncLe (U : ℕ) (f : ℕ → ℝ) (d : ℕ) : ℝ :=
  if d ≤ U then f d else 0

/-- Tail `f_>U(d) = f(d)` if `d > U`, else `0`. -/
def truncGt (U : ℕ) (f : ℕ → ℝ) (d : ℕ) : ℝ :=
  if U < d then f d else 0

lemma trunc_add (U : ℕ) (f : ℕ → ℝ) (d : ℕ) :
    truncLe U f d + truncGt U f d = f d := by
  simp only [truncLe, truncGt]
  by_cases h : d ≤ U
  · have h2 : ¬ U < d := by omega
    simp only [h, h2, ↓reduceIte, add_zero]
  · have h2 : U < d := by omega
    simp only [h, h2, ↓reduceIte, zero_add]

lemma dConv_comm (f g : ℕ → ℝ) (n : ℕ) : dConv f g n = dConv g f n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [dConv]
  · simp only [dConv]
    apply Finset.sum_bij (fun d _ => n / d)
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn⟩
    · intro d1 hd1 d2 hd2 heq
      have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd1)
      have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd2)
      have hd1_pos : 0 < n / d1 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mem_divisors hd1)) (Nat.pos_of_mem_divisors hd1)
      rw [heq] at h1
      exact Nat.eq_of_mul_eq_mul_right (by rwa [← heq]) (h1.trans h2.symm)
    · intro e he
      refine ⟨n / e, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors he), hn⟩, ?_⟩
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors he) hn
    · intro d hd
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn, mul_comm]

lemma dConv_assoc (f g h : ℕ → ℝ) (n : ℕ) :
    dConv (dConv f g) h n = dConv f (dConv g h) n := by
  let af : ArithmeticFunction ℝ := ⟨fun k => if k = 0 then 0 else f k, by simp⟩
  let ag : ArithmeticFunction ℝ := ⟨fun k => if k = 0 then 0 else g k, by simp⟩
  let ah : ArithmeticFunction ℝ := ⟨fun k => if k = 0 then 0 else h k, by simp⟩
  have hconv : ∀ (u v : ℕ → ℝ) (au av : ArithmeticFunction ℝ),
      (∀ k, k ≠ 0 → au k = u k) → (∀ k, k ≠ 0 → av k = v k) →
      ∀ m, (au * av) m = dConv u v m := by
    intro u v au av hu hv m
    rcases eq_or_ne m 0 with rfl | hm
    · simp [dConv]
    · rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun d e => au d * av e)]
      simp only [dConv]
      apply Finset.sum_congr rfl
      intro d hd
      have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
      have hmd0 : m / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.dvd_of_mem_divisors hd))
        (Nat.pos_of_mem_divisors hd)).ne'
      rw [hu d hd0, hv (m / d) hmd0]
  have h1 : ((af * ag) * ah) n = dConv (dConv f g) h n := by
    apply hconv (dConv f g) h (af * ag) ah
    · intro k _; exact hconv f g af ag (fun m hm => by simp [af, hm]) (fun m hm => by simp [ag, hm]) k
    · intro k hk; simp [ah, hk]
  have h2 : (af * (ag * ah)) n = dConv f (dConv g h) n := by
    apply hconv f (dConv g h) af (ag * ah)
    · intro k hk; simp [af, hk]
    · intro k _; exact hconv g h ag ah (fun m hm => by simp [ag, hm]) (fun m hm => by simp [ah, hm]) k
  rw [← h1, ← h2, mul_assoc]

lemma dConv_add_left (f1 f2 g : ℕ → ℝ) (n : ℕ) :
    dConv (fun k => f1 k + f2 k) g n = dConv f1 g n + dConv f2 g n := by
  simp only [dConv, add_mul, Finset.sum_add_distrib]

lemma dConv_add_right (f g1 g2 : ℕ → ℝ) (n : ℕ) :
    dConv f (fun k => g1 k + g2 k) n = dConv f g1 n + dConv f g2 n := by
  simp only [dConv, mul_add, Finset.sum_add_distrib]

lemma dConv_sub_left (f1 f2 g : ℕ → ℝ) (n : ℕ) :
    dConv (fun k => f1 k - f2 k) g n = dConv f1 g n - dConv f2 g n := by
  simp only [dConv, sub_mul, Finset.sum_sub_distrib]

lemma dConv_sub_right (f g1 g2 : ℕ → ℝ) (n : ℕ) :
    dConv f (fun k => g1 k - g2 k) n = dConv f g1 n - dConv f g2 n := by
  simp only [dConv, mul_sub, Finset.sum_sub_distrib]

lemma dConv_delta_right (f : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    dConv f (fun k => if k = 1 then 1 else 0) n = f n := by
  simp only [dConv]
  have hn_mem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  rw [Finset.sum_eq_single n]
  · simp [Nat.div_self (by omega : 0 < n)]
  · intro d hd hne
    have hdiv : n / d ≠ 1 := by
      intro h1
      have hdvd := Nat.dvd_of_mem_divisors hd
      have hmul := Nat.div_mul_cancel hdvd
      rw [h1, one_mul] at hmul
      exact hne hmul
    simp [hdiv]
  · intro hnot; exact absurd hn_mem hnot

/-- Helper: `∑_{d | m} μ(d) = 1` if `m = 1`, else `0` (for `m ≥ 1`). -/
lemma sum_moebius_divisors_eq (m : ℕ) (hm : 1 ≤ m) :
    (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ)) = if m = 1 then 1 else 0 := by
  have h := ArithmeticFunction.moebius_mul_coe_zeta
  have hm' := congrArg (fun f : ArithmeticFunction ℤ => f m) h
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun d e => ArithmeticFunction.moebius d * (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) e)] at hm'
  simp only [ArithmeticFunction.one_apply] at hm'
  have heq : (∑ d ∈ m.divisors, ArithmeticFunction.moebius d * (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) (m / d)) =
      ∑ d ∈ m.divisors, ArithmeticFunction.moebius d := by
    apply Finset.sum_congr rfl
    intro d hd
    have hpos : m / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd))
      (Nat.pos_of_mem_divisors hd)).ne'
    simp [ArithmeticFunction.zeta_apply, hpos]
  rw [heq] at hm'
  exact hm'

/-- **Theorem 3a (General Vaughan Identity for any Dirichlet-invertible pair `(f, g)`)**:
If `f * g = δ₁` on `ℕ ≥ 1`, then for every cutoff `U` and every `n ≥ 1`,
`f(n) = 2 f_≤U(n) - ((f_≤U * f_≤U) * g)(n) + ((f_>U * f_>U) * g)(n)`. -/
theorem dirichlet_vaughan_identity (f g : ℕ → ℝ) (U n : ℕ) (hn : 1 ≤ n)
    (hinv : ∀ m, 1 ≤ m → dConv f g m = if m = 1 then 1 else 0) :
    f n = 2 * truncLe U f n - dConv (dConv (truncLe U f) (truncLe U f)) g n +
      dConv (dConv (truncGt U f) (truncGt U f)) g n := by
  set F := truncLe U f
  set F' := truncGt U f
  have hF' : ∀ k, F' k = f k - F k := by
    intro k; linarith [trunc_add U f k]
  have hconv_id : ∀ h : ℕ → ℝ, dConv h (dConv f g) n = h n := by
    intro h
    have heq : dConv h (dConv f g) n = dConv h (fun k => if k = 1 then 1 else 0) n := by
      change (∑ d ∈ n.divisors, h d * dConv f g (n / d)) =
        ∑ d ∈ n.divisors, h d * (if n / d = 1 then 1 else 0)
      apply Finset.sum_congr rfl
      intro d hd
      have hpos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd))
        (Nat.pos_of_mem_divisors hd)
      rw [hinv (n / d) hpos]
    rw [heq, dConv_delta_right h n hn]
  have hexp : dConv (dConv F' F') g n =
      f n - 2 * F n + dConv (dConv F F) g n := by
    have h1 : dConv F' F' = fun m => dConv f f m - dConv f F m - dConv F f m + dConv F F m := by
      funext m
      have ha : dConv F' F' m = dConv (fun k => f k - F k) F' m := by simp only [dConv, hF']
      rw [ha, dConv_sub_left]
      have hb : dConv f F' m = dConv f (fun k => f k - F k) m := by simp only [dConv, hF']
      have hc : dConv F F' m = dConv F (fun k => f k - F k) m := by simp only [dConv, hF']
      rw [hb, hc, dConv_sub_right, dConv_sub_right]
      ring
    rw [h1]
    have hlin : dConv (fun m => dConv f f m - dConv f F m - dConv F f m + dConv F F m) g n =
        dConv (dConv f f) g n - dConv (dConv f F) g n - dConv (dConv F f) g n +
          dConv (dConv F F) g n := by
      rw [dConv_add_left, dConv_sub_left, dConv_sub_left]
    rw [hlin]
    have hff : dConv (dConv f f) g n = f n := by rw [dConv_assoc, hconv_id]
    have hFf : dConv (dConv F f) g n = F n := by rw [dConv_assoc, hconv_id]
    have hfF : dConv (dConv f F) g n = F n := by
      have : dConv f F = dConv F f := funext (dConv_comm f F)
      rw [this, hFf]
    rw [hff, hFf, hfF]; ring
  linarith

/-- **Theorem 3b (Vaughan Identity for Möbius `μ`, Paper 1 `eq:mu-identity`)**:
For every cutoff `U` and every `n ≥ 1`,
`μ(n) = 2 μ_≤U(n) - ((μ_≤U * μ_≤U) * 1)(n) + ((μ_>U * μ_>U) * 1)(n)`. -/
theorem mu_vaughan_identity (U n : ℕ) (hn : 1 ≤ n) :
    (ArithmeticFunction.moebius n : ℝ) =
      2 * truncLe U (fun k => (ArithmeticFunction.moebius k : ℝ)) n -
      dConv (dConv (truncLe U (fun k => (ArithmeticFunction.moebius k : ℝ)))
        (truncLe U (fun k => (ArithmeticFunction.moebius k : ℝ)))) (fun _ => 1) n +
      dConv (dConv (truncGt U (fun k => (ArithmeticFunction.moebius k : ℝ)))
        (truncGt U (fun k => (ArithmeticFunction.moebius k : ℝ)))) (fun _ => 1) n := by
  apply dirichlet_vaughan_identity (fun k => (ArithmeticFunction.moebius k : ℝ)) (fun _ => 1) U n hn
  intro m hm
  simp only [dConv, mul_one]
  exact_mod_cast sum_moebius_divisors_eq m hm

/-- Liouville function `λ(m) = (-1)^{Ω(m)}` for `m ≥ 1`, and `0` for `m = 0`. -/
def liouvilleReal (m : ℕ) : ℝ :=
  if m = 0 then 0 else (-1 : ℝ) ^ m.primeFactorsList.length

/-- **Theorem 3c (Liouville-Möbius Convolution Identity `λ = μ * 1_□`)**:
For every `n ≥ 1`, `λ(n) = ∑_{d | n, IsSquare (n / d)} μ(d)`. -/
theorem liouville_eq_mu_conv_sq (n : ℕ) (hn : 1 ≤ n) :
    liouvilleReal n =
      dConv (fun k => (ArithmeticFunction.moebius k : ℝ)) (fun k => if IsSquare k then 1 else 0) n := by
  let L : ArithmeticFunction ℝ := ⟨liouvilleReal, by simp [liouvilleReal]⟩
  let M : ArithmeticFunction ℝ := ⟨fun k => (ArithmeticFunction.moebius k : ℝ), by simp⟩
  let Sq : ArithmeticFunction ℝ := ⟨fun k => if k = 0 then 0 else if IsSquare k then 1 else 0, by simp⟩
  have hL_mult : L.IsMultiplicative := by
    refine ⟨by simp [L, liouvilleReal], ?_⟩
    intro a b hab
    rcases eq_or_ne a 0 with rfl | ha
    · simp [L, liouvilleReal]
    rcases eq_or_ne b 0 with rfl | hb
    · simp [L, liouvilleReal]
    have hab0 : a * b ≠ 0 := Nat.mul_ne_zero ha hb
    simp only [L, ArithmeticFunction.coe_mk, liouvilleReal, ha, hb, hab0, ↓reduceIte]
    rw [← pow_add]
    congr 1
    have hperm := Nat.perm_primeFactorsList_mul ha hb
    rw [hperm.length_eq, List.length_append]
  have hM_mult : M.IsMultiplicative := by
    have hZ := ArithmeticFunction.isMultiplicative_moebius
    refine ⟨by simp [M], ?_⟩
    intro a b hab
    simp only [M, ArithmeticFunction.coe_mk]
    exact_mod_cast hZ.2 hab
  have hSq_mult : Sq.IsMultiplicative := by
    refine ⟨by simp [Sq, IsSquare.one], ?_⟩
    intro a b hab
    rcases eq_or_ne a 0 with rfl | ha
    · simp [Sq]
    rcases eq_or_ne b 0 with rfl | hb
    · simp [Sq]
    have hab0 : a * b ≠ 0 := Nat.mul_ne_zero ha hb
    simp only [Sq, ArithmeticFunction.coe_mk, ha, hb, hab0, ↓reduceIte]
    have hiff : IsSquare (a * b) ↔ IsSquare a ∧ IsSquare b := by
      constructor
      · intro hsq
        rcases hsq with ⟨r, hr⟩
        have heven_of_cop : ∀ u v : ℕ, u ≠ 0 → v ≠ 0 → Nat.Coprime u v → u * v = r * r → IsSquare u := by
          intro u v hu hv huv hmul
          have hpad : ∀ p : ℕ, Nat.Prime p → Even (u.factorization p) := by
            intro p hp
            have hf : (u * v).factorization p = u.factorization p + v.factorization p := by
              rw [Nat.factorization_mul hu hv]; simp
            have hr0 : r ≠ 0 := by
              intro h0; rw [h0, mul_zero] at hmul; exact Nat.mul_ne_zero hu hv hmul
            have hrr : (r * r).factorization p = 2 * r.factorization p := by
              rw [Nat.factorization_mul hr0 hr0]; simp; ring
            rw [hmul, hrr] at hf
            by_cases hpu : p ∣ u
            · have hpv : ¬ p ∣ v := fun h => hp.not_dvd_one (huv ▸ Nat.dvd_gcd hpu h)
              have hfv : v.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpv
              rw [hfv, add_zero] at hf
              exact ⟨r.factorization p, by omega⟩
            · rw [Nat.factorization_eq_zero_of_not_dvd hpu]; exact ⟨0, rfl⟩
          refine ⟨∏ p ∈ u.primeFactors, p ^ (u.factorization p / 2), ?_⟩
          have hprod : ∏ p ∈ u.primeFactors, p ^ (u.factorization p) = u := by
            have h0 := Nat.prod_factorization_pow_eq_self hu
            rw [Finsupp.prod, Nat.support_factorization] at h0
            exact h0
          have hsq' : (∏ p ∈ u.primeFactors, p ^ (u.factorization p / 2)) ^ 2 = u := by
            rw [← Finset.prod_pow]
            calc ∏ p ∈ u.primeFactors, (p ^ (u.factorization p / 2)) ^ 2
                = ∏ p ∈ u.primeFactors, p ^ (u.factorization p) := by
                  apply Finset.prod_congr rfl
                  intro p hp
                  obtain ⟨k, hk⟩ := hpad p (Nat.prime_of_mem_primeFactors hp)
                  rw [← pow_mul]; congr 1; omega
              _ = u := hprod
          rw [sq] at hsq'; exact hsq'.symm
        exact ⟨heven_of_cop a b ha hb hab hr,
          heven_of_cop b a hb ha hab.symm (by rw [mul_comm]; exact hr)⟩
      · rintro ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
        exact ⟨x * y, by ring⟩
    by_cases h : IsSquare (a * b)
    · simp only [h, (hiff.mp h).1, (hiff.mp h).2, ↓reduceIte, mul_one]
    · simp only [h, ↓reduceIte]
      by_cases ha_sq : IsSquare a
      · have hb_nsq : ¬ IsSquare b := fun hb_sq => h (hiff.mpr ⟨ha_sq, hb_sq⟩)
        simp only [ha_sq, hb_nsq, ↓reduceIte, mul_zero]
      · simp only [ha_sq, ↓reduceIte, zero_mul]
  have hMSq_mult : (M * Sq).IsMultiplicative := hM_mult.mul hSq_mult
  have heq_fn : L = M * Sq := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers L hL_mult (M * Sq) hMSq_mult]
    intro p k hp
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun d e => M d * Sq e)]
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have hpk0 : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
    have hlen : (p ^ k).primeFactorsList.length = k := by
      induction k with
      | zero => simp
      | succ j ih =>
        rw [pow_succ]
        have hperm := Nat.perm_primeFactorsList_mul (pow_ne_zero j hp.ne_zero) hp.ne_zero
        rw [hperm.length_eq, List.length_append, ih (pow_ne_zero j hp.ne_zero), Nat.primeFactorsList_prime hp, List.length_singleton]
    have hLval : L (p ^ k) = (-1 : ℝ) ^ k := by
      simp only [L, ArithmeticFunction.coe_mk, liouvilleReal, hpk0, ↓reduceIte, hlen]
    rw [hLval]
    cases k with
    | zero =>
      simp [M, Sq, IsSquare.one]
    | succ m =>
      have hterm : ∀ i ∈ Finset.range (m + 2),
          M (p ^ i) * Sq (p ^ (m + 1) / p ^ i) =
            if i = 0 then (if Even (m + 1) then (1 : ℝ) else 0)
            else if i = 1 then (if Even m then (-1 : ℝ) else 0)
            else 0 := by
        intro i hi
        have hi_le : i ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hdiv : p ^ (m + 1) / p ^ i = p ^ (m + 1 - i) := Nat.pow_div hi_le hp.pos
        rw [hdiv]
        have hsq_iff : ∀ r : ℕ, IsSquare (p ^ r) ↔ Even r := by
          intro r
          constructor
          · rintro ⟨x, hx⟩
            have hx0 : x ≠ 0 := by
              intro h0; rw [h0, mul_zero] at hx; exact pow_ne_zero r hp.ne_zero hx
            have hf := congrArg (fun t => t.factorization p) hx
            rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self hp,
              smul_eq_mul, mul_one, Nat.factorization_mul hx0 hx0, Finsupp.add_apply] at hf
            exact ⟨x.factorization p, by omega⟩
          · rintro ⟨t, ht⟩
            refine ⟨p ^ t, ?_⟩
            rw [ht, ← pow_add]
        match i with
        | 0 =>
          have hne : p ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hp.ne_zero
          simp only [pow_zero, Nat.sub_zero, ↓reduceIte, M, Sq, ArithmeticFunction.coe_mk,
            ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul, hne, hsq_iff]
        | 1 =>
          have hne : p ^ m ≠ 0 := pow_ne_zero m hp.ne_zero
          simp only [pow_one, Nat.add_sub_cancel, one_ne_zero, ↓reduceIte, M, Sq,
            ArithmeticFunction.coe_mk, ArithmeticFunction.moebius_apply_prime hp, Int.cast_neg,
            Int.cast_one, hne, hsq_iff]
          split_ifs <;> ring
        | j + 2 =>
          have hmu0 : ArithmeticFunction.moebius (p ^ (j + 2)) = 0 :=
            ArithmeticFunction.moebius_apply_prime_pow hp (by omega)
          simp [M, hmu0]
      rw [Finset.sum_congr rfl hterm]
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
      by_cases hm_even : Even m
      · have hm1_odd : ¬ Even (m + 1) := by
          rcases hm_even with ⟨t, rfl⟩
          intro ⟨s, hs⟩; omega
        simp only [hm_even, hm1_odd, ↓reduceIte, add_zero]
        rcases hm_even with ⟨t, rfl⟩
        rw [pow_succ, ← two_mul, pow_mul]; norm_num
      · have hm1_even : Even (m + 1) := by
          rw [Nat.not_even_iff_odd] at hm_even
          rcases hm_even with ⟨t, rfl⟩
          exact ⟨t + 1, by omega⟩
        simp only [hm_even, hm1_even, ↓reduceIte]
        rcases hm1_even with ⟨t, ht⟩
        rw [ht, ← two_mul, pow_mul]; norm_num
  have hval := congrArg (fun f : ArithmeticFunction ℝ => f n) heq_fn
  simp only [L, ArithmeticFunction.coe_mk] at hval
  rw [hval, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun d e => M d * Sq e)]
  simp only [dConv]
  apply Finset.sum_congr rfl
  intro d hd
  have hpos : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd))
    (Nat.pos_of_mem_divisors hd)).ne'
  simp [M, Sq, hpos]

/-! ## 4. Finite Möbius Inversion for Primitive Residues (Prop. 7.4 Step 1) -/

/-- **Theorem 4 (Paper 1, Prop. 7.4 Step 1 — Coprime Residue Möbius Inversion)**:
For any `q ≥ 1` and any function `f : ℕ → ℂ`,
`∑_{a < q, (a, q) = 1} f(a) = ∑_{d | q} μ(d) ∑_{b < q / d} f(d * b)`. -/
theorem primitive_char_mobius_inversion (q : ℕ) (hq : 1 ≤ q) (f : ℕ → ℂ) :
    (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), f a) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
        ∑ b ∈ Finset.range (q / d), f (d * b) := by
  have hcop : ∀ a : ℕ,
      (if Nat.Coprime a q then (1 : ℂ) else 0) =
        ∑ d ∈ q.divisors, if d ∣ a then (ArithmeticFunction.moebius d : ℂ) else 0 := by
    intro a
    have hg_pos : 1 ≤ Nat.gcd a q := Nat.gcd_pos_of_pos_right a (by omega)
    have hsum_gcd := sum_moebius_divisors_eq (Nat.gcd a q) hg_pos
    have hfilt : (Nat.gcd a q).divisors = q.divisors.filter (fun d => d ∣ a) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
      have hg0 : Nat.gcd a q ≠ 0 := by omega
      have hq0 : q ≠ 0 := by omega
      tauto
    rw [hfilt, Finset.sum_filter] at hsum_gcd
    have hC : (∑ d ∈ q.divisors, if d ∣ a then (ArithmeticFunction.moebius d : ℂ) else 0) =
        if Nat.gcd a q = 1 then (1 : ℂ) else 0 := by
      have := congrArg (Int.cast (R := ℂ)) hsum_gcd
      push_cast at this
      simpa [apply_ite (Int.cast (R := ℂ))] using this
    exact hC.symm
  calc (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), f a)
      = ∑ a ∈ Finset.range q, (if Nat.Coprime a q then (1 : ℂ) else 0) * f a := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro a _; split_ifs <;> simp
    _ = ∑ a ∈ Finset.range q,
          (∑ d ∈ q.divisors, if d ∣ a then (ArithmeticFunction.moebius d : ℂ) else 0) * f a := by
          apply Finset.sum_congr rfl; intro a _; rw [hcop a]
    _ = ∑ a ∈ Finset.range q,
          ∑ d ∈ q.divisors, (if d ∣ a then (ArithmeticFunction.moebius d : ℂ) * f a else 0) := by
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro d _; split_ifs <;> simp
    _ = ∑ d ∈ q.divisors,
          ∑ a ∈ Finset.range q, (if d ∣ a then (ArithmeticFunction.moebius d : ℂ) * f a else 0) :=
          Finset.sum_comm
    _ = ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
          ∑ b ∈ Finset.range (q / d), f (d * b) := by
          apply Finset.sum_congr rfl
          intro d hd
          have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
          have hdvd : d ∣ q := Nat.dvd_of_mem_divisors hd
          rw [← Finset.sum_filter, ← Finset.mul_sum]
          congr 1
          apply Finset.sum_bij (fun a _ => a / d)
          · intro a ha
            rw [Finset.mem_filter, Finset.mem_range] at ha
            rw [Finset.mem_range]
            have hlt : a < d * (q / d) := by rw [Nat.mul_div_cancel' hdvd]; exact ha.1
            exact Nat.div_lt_of_lt_mul hlt
          · intro a1 ha1 a2 ha2 heq
            have h1 := (Finset.mem_filter.mp ha1).2
            have h2 := (Finset.mem_filter.mp ha2).2
            rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
          · intro b hb
            rw [Finset.mem_range] at hb
            refine ⟨d * b, ?_, Nat.mul_div_cancel_left b hd_pos⟩
            rw [Finset.mem_filter, Finset.mem_range]
            refine ⟨?_, dvd_mul_right d b⟩
            calc d * b < d * (q / d) := Nat.mul_lt_mul_of_pos_left hb hd_pos
              _ = q := Nat.mul_div_cancel' hdvd
          · intro a ha
            have h1 := (Finset.mem_filter.mp ha).2
            rw [Nat.mul_div_cancel' h1]

/-! ## 5. Binary Additive Phases to Multilinear Polynomials (Theorem 1.1(b5)) -/

/-- Discrete derivative `Δ_h P(x) = P(x + h) - P(x)` on `(ZMod 2)^n → ℝ/ℤ`. -/
def binDiff {n : ℕ} (h : Fin n → ZMod 2)
    (P : (Fin n → ZMod 2) → AddCircle (1 : ℝ)) :
    (Fin n → ZMod 2) → AddCircle (1 : ℝ) :=
  fun x => P (x + h) - P x

/-- Iterated discrete derivative `Δ_{h_0} ⋯ Δ_{h_{k-1}} P`. -/
def iterBinDiff {n : ℕ} :
    ∀ k : ℕ, (Fin k → Fin n → ZMod 2) →
      ((Fin n → ZMod 2) → AddCircle (1 : ℝ)) →
      ((Fin n → ZMod 2) → AddCircle (1 : ℝ))
  | 0, _, P => P
  | k + 1, hs, P => binDiff (hs 0) (iterBinDiff k (fun i => hs i.succ) P)

/-- Binary additive degree at most `d`: all `(d+1)`-fold differences vanish identically. -/
def BinaryAdditiveDegLe (n d : ℕ) (P : (Fin n → ZMod 2) → AddCircle (1 : ℝ)) : Prop :=
  ∀ hs : Fin (d + 1) → Fin n → ZMod 2, ∀ x : Fin n → ZMod 2,
    iterBinDiff (d + 1) hs P x = 0

/-- Standard basis vector `e_i ∈ (ZMod 2)^n`. -/
def basisVec {n : ℕ} (i : Fin n) : Fin n → ZMod 2 := Pi.single i 1

/-- Indicator vector `1_T ∈ (ZMod 2)^n` for a subset `T ⊆ Fin n`. -/
def indVec {n : ℕ} (T : Finset (Fin n)) : Fin n → ZMod 2 :=
  fun i => if i ∈ T then 1 else 0

lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

lemma binVec_add_self {n : ℕ} (h : Fin n → ZMod 2) : h + h = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  have : (2 : ZMod 2) = 0 := rfl
  calc h i + h i = 2 * h i := by ring
    _ = 0 := by rw [this, zero_mul]

lemma indVec_insert {n : ℕ} {i : Fin n} {T : Finset (Fin n)} (hi : i ∉ T) :
    indVec (insert i T) = indVec T + basisVec i := by
  funext j
  simp only [indVec, basisVec, Pi.add_apply, Pi.single_apply, Finset.mem_insert]
  by_cases hji : j = i
  · subst hji; simp [hi]
  · simp [hji]

lemma binDiff_self {n : ℕ} (h : Fin n → ZMod 2)
    (P : (Fin n → ZMod 2) → AddCircle (1 : ℝ)) (x : Fin n → ZMod 2) :
    binDiff h (binDiff h P) x = -((2 : ℤ) • binDiff h P x) := by
  simp only [binDiff]
  have hxx : x + h + h = x := by rw [add_assoc, binVec_add_self, add_zero]
  rw [hxx, two_zsmul]
  abel

lemma binDiff_zsmul {n : ℕ} (h : Fin n → ZMod 2) (c : ℤ)
    (P : (Fin n → ZMod 2) → AddCircle (1 : ℝ)) (x : Fin n → ZMod 2) :
    binDiff h (fun y => c • P y) x = c • binDiff h P x := by
  simp only [binDiff, smul_sub]

/-- Explicit inclusion-exclusion coordinate difference `Δ_S P(x) = ∑_{T ⊆ S} (-1)^{|S|-|T|} P(x + 1_T)`. -/
def coordDiff {n : ℕ} (S : Finset (Fin n))
    (P : (Fin n → ZMod 2) → AddCircle (1 : ℝ)) (x : Fin n → ZMod 2) : AddCircle (1 : ℝ) :=
  ∑ T ∈ S.powerset, ((-1 : ℤ) ^ (S.card - T.card)) • P (x + indVec T)

lemma coordDiff_empty {n : ℕ} (P : (Fin n → ZMod 2) → AddCircle (1 : ℝ)) (x : Fin n → ZMod 2) :
    coordDiff ∅ P x = P x := by
  have hind0 : indVec (∅ : Finset (Fin n)) = 0 := by funext i; simp [indVec]
  simp [coordDiff, hind0]

lemma coordDiff_insert {n : ℕ} {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S)
    (P : (Fin n → ZMod 2) → AddCircle (1 : ℝ)) :
    coordDiff (insert i S) P = binDiff (basisVec i) (coordDiff S P) := by
  funext x
  simp only [coordDiff, binDiff, Finset.powerset_insert]
  have hdisj : Disjoint S.powerset (S.powerset.image (insert i)) := by
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    rcases Finset.mem_image.mp hT2 with ⟨U, _, rfl⟩
    exact hi (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self i U))
  rw [Finset.sum_union hdisj]
  have hinj : Set.InjOn (insert i) (S.powerset : Set (Finset (Fin n))) := by
    intro U1 hU1 U2 hU2 heq
    have hi1 : i ∉ U1 := fun h => hi (Finset.mem_powerset.mp hU1 h)
    have hi2 : i ∉ U2 := fun h => hi (Finset.mem_powerset.mp hU2 h)
    have h1 := congrArg (fun A => A.erase i) heq
    simpa [Finset.erase_insert hi1, Finset.erase_insert hi2] using h1
  rw [Finset.sum_image hinj]
  have h1 : (∑ T ∈ S.powerset, ((-1 : ℤ) ^ ((insert i S).card - T.card)) • P (x + indVec T)) =
      -(∑ T ∈ S.powerset, ((-1 : ℤ) ^ (S.card - T.card)) • P (x + indVec T)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro T hT
    have hle : T.card ≤ S.card := Finset.card_le_card (Finset.mem_powerset.mp hT)
    rw [Finset.card_insert_of_notMem hi]
    have hsub : S.card + 1 - T.card = (S.card - T.card) + 1 := by omega
    rw [hsub, pow_succ, mul_neg_one, neg_zsmul]
  have h2 : (∑ T ∈ S.powerset, ((-1 : ℤ) ^ ((insert i S).card - (insert i T).card)) • P (x + indVec (insert i T))) =
      ∑ T ∈ S.powerset, ((-1 : ℤ) ^ (S.card - T.card)) • P (x + basisVec i + indVec T) := by
    apply Finset.sum_congr rfl
    intro T hT
    have hiT : i ∉ T := fun h => hi (Finset.mem_powerset.mp hT h)
    rw [Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hiT, Nat.add_sub_add_right]
    rw [indVec_insert hiT]
    have hadd : x + (indVec T + basisVec i) = x + basisVec i + indVec T := by abel
    rw [hadd]
  rw [h1, h2, sub_eq_add_neg, add_comm]

lemma coordDiff_eq_iterBinDiff {n : ℕ} (S : Finset (Fin n))
    (P : (Fin n → ZMod 2) → AddCircle (1 : ℝ)) :
    ∃ hs : Fin S.card → Fin n → ZMod 2, coordDiff S P = iterBinDiff S.card hs P := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨Fin.elim0, ?_⟩
    funext x; exact coordDiff_empty P x
  | @insert i S hi ih =>
    rcases ih with ⟨hs, hhs⟩
    have hcard : (insert i S).card = S.card + 1 := Finset.card_insert_of_notMem hi
    rw [hcard]
    refine ⟨Fin.cons (basisVec i) hs, ?_⟩
    rw [coordDiff_insert hi, hhs]
    rfl

/-- Iterated application of `binDiff h` `m` times. -/
def repeatBinDiff {n : ℕ} (h : Fin n → ZMod 2) :
    ℕ → ((Fin n → ZMod 2) → AddCircle (1 : ℝ)) → ((Fin n → ZMod 2) → AddCircle (1 : ℝ))
  | 0, P => P
  | m + 1, P => binDiff h (repeatBinDiff h m P)

lemma repeatBinDiff_of_binDiff {n : ℕ} (h : Fin n → ZMod 2) (m : ℕ)
    (P : (Fin n → ZMod 2) → AddCircle (1 : ℝ)) (x : Fin n → ZMod 2) :
    repeatBinDiff h m (binDiff h P) x = ((-2 : ℤ) ^ m) • binDiff h P x := by
  induction m generalizing x with
  | zero => simp [repeatBinDiff]
  | succ m ih =>
    simp only [repeatBinDiff]
    have hfun : repeatBinDiff h m (binDiff h P) = fun y => ((-2 : ℤ) ^ m) • binDiff h P y :=
      funext ih
    rw [hfun, binDiff_zsmul, binDiff_self]
    rw [pow_succ, mul_comm, mul_zsmul]
    simp only [neg_zsmul, smul_neg]
    rw [smul_comm]

lemma repeatBinDiff_iterBinDiff {n : ℕ} (h : Fin n → ZMod 2) (m k : ℕ)
    (hs : Fin k → Fin n → ZMod 2) (P : (Fin n → ZMod 2) → AddCircle (1 : ℝ)) :
    ∃ hs' : Fin (k + m) → Fin n → ZMod 2,
      repeatBinDiff h m (iterBinDiff k hs P) = iterBinDiff (k + m) hs' P := by
  induction m with
  | zero => exact ⟨hs, rfl⟩
  | succ m ih =>
    rcases ih with ⟨hs', hhs'⟩
    refine ⟨Fin.cons h hs', ?_⟩
    simp only [repeatBinDiff, hhs']
    rfl

lemma iterBinDiff_zero_of_ge {n d k : ℕ} (hk : d + 1 ≤ k)
    (P : (Fin n → ZMod 2) → AddCircle (1 : ℝ)) (hP : BinaryAdditiveDegLe n d P)
    (hs : Fin k → Fin n → ZMod 2) (x : Fin n → ZMod 2) :
    iterBinDiff k hs P x = 0 := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    by_cases heq : k = d
    · subst heq; exact hP hs x
    · have hk' : d + 1 ≤ k := by omega
      simp only [iterBinDiff, binDiff]
      rw [ih hk' (fun i => hs i.succ) (x + hs 0), ih hk' (fun i => hs i.succ) x, sub_self]

/-- Boolean Möbius inversion on `(ZMod 2)^n`:
`P(x) = ∑_{S ⊆ supp(x)} Δ_S P(0)`. -/
lemma boolean_mobius_inversion {n : ℕ}
    (P : (Fin n → ZMod 2) → AddCircle (1 : ℝ)) (x : Fin n → ZMod 2) :
    P x = ∑ S ∈ (Finset.univ.filter (fun i : Fin n => x i = 1)).powerset, coordDiff S P 0 := by
  set U : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => x i = 1)
  have hindU : indVec U = x := by
    funext i
    simp only [indVec, U, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod2_eq_zero_or_one (x i) with h | h <;> simp [h]
  simp only [coordDiff, zero_add]
  have hswap :
      (∑ S ∈ U.powerset, ∑ T ∈ S.powerset, ((-1 : ℤ) ^ (S.card - T.card)) • P (indVec T)) =
      ∑ T ∈ U.powerset,
        (∑ S ∈ U.powerset.filter (fun S => T ⊆ S), ((-1 : ℤ) ^ (S.card - T.card))) • P (indVec T) := by
    trans (∑ S ∈ U.powerset, ∑ T ∈ U.powerset,
      if T ⊆ S then ((-1 : ℤ) ^ (S.card - T.card)) • P (indVec T) else 0)
    · apply Finset.sum_congr rfl
      intro S hS
      rw [← Finset.sum_filter]
      have hfilt : U.powerset.filter (fun T => T ⊆ S) = S.powerset := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun h => h.2, fun h => ⟨h.trans (Finset.mem_powerset.mp hS), h⟩⟩
      rw [hfilt]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro T _
      rw [← Finset.sum_filter, ← Finset.sum_smul]
  rw [hswap]
  have hinner : ∀ T ∈ U.powerset,
      (∑ S ∈ U.powerset.filter (fun S => T ⊆ S), (-1 : ℤ) ^ (S.card - T.card)) =
        if T = U then 1 else 0 := by
    intro T hT
    have hTU : T ⊆ U := Finset.mem_powerset.mp hT
    have hbij : (∑ S ∈ U.powerset.filter (fun S => T ⊆ S), (-1 : ℤ) ^ (S.card - T.card)) =
        ∑ R ∈ (U \ T).powerset, (-1 : ℤ) ^ R.card := by
      apply Finset.sum_bij (fun S _ => S \ T)
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powerset] at hS
        rw [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff hS.1 subset_rfl
      · intro S1 hS1 S2 hS2 heq
        have h1 : T ⊆ S1 := (Finset.mem_filter.mp hS1).2
        have h2 : T ⊆ S2 := (Finset.mem_filter.mp hS2).2
        rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
      · intro R hR
        rw [Finset.mem_powerset] at hR
        refine ⟨R ∪ T, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.union_subset (hR.trans Finset.sdiff_subset) hTU, Finset.subset_union_right⟩
        · have hdisj : Disjoint R T := Disjoint.mono_left hR Finset.sdiff_disjoint
          exact Finset.union_sdiff_cancel_right hdisj
      · intro S hS
        have hTS : T ⊆ S := (Finset.mem_filter.mp hS).2
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTS]
    rw [hbij]
    have hbinom : (∑ R ∈ (U \ T).powerset, (-1 : ℤ) ^ R.card) = ((-1 : ℤ) + 1) ^ (U \ T).card := by
      rw [Finset.sum_powerset_apply_card (fun k => (-1 : ℤ) ^ k)]
      rw [add_pow (-1 : ℤ) (1 : ℤ) (U \ T).card]
      apply Finset.sum_congr rfl
      intro k _
      simp [mul_comm]
    rw [hbinom]
    by_cases hEq : T = U
    · subst hEq; simp
    · simp only [hEq, ↓reduceIte]
      have hne : (U \ T).card ≠ 0 := by
        intro hc
        have hempty : U \ T = ∅ := Finset.card_eq_zero.mp hc
        exact hEq (Finset.Subset.antisymm hTU (Finset.sdiff_eq_empty_iff_subset.mp hempty))
      have h0 : ((-1 : ℤ) + 1) = 0 := by ring
      rw [h0, zero_pow hne]
  rw [Finset.sum_eq_single U]
  · simp only [hinner U (Finset.mem_powerset.mpr subset_rfl), ↓reduceIte, one_zsmul, hindU]
  · intro T hT hne
    simp only [hinner T hT, hne, ↓reduceIte, zero_zsmul]
  · intro hnot; exact absurd (Finset.mem_powerset.mpr subset_rfl) hnot

/-- Torsion characterization in `AddCircle 1`:
if `(2^d : ℤ) • θ = 0` in `AddCircle 1`, then `θ = ((c : ℝ) / (2^d : ℝ) : AddCircle 1)` for some `c : ℤ`. -/
lemma addCircle_pow_two_torsion (d : ℕ) (θ : AddCircle (1 : ℝ))
    (h : ((2 : ℤ) ^ d) • θ = 0) :
    ∃ c : ℤ, θ = (((c : ℝ) / ((2 ^ d : ℕ) : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
  induction θ using QuotientAddGroup.induction_on with
  | H r =>
    have h0 : ((((2 : ℤ) ^ d : ℤ) * r : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      simpa [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul] using h
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h0
    rcases h0 with ⟨c, hc⟩
    simp only [zsmul_eq_mul, mul_one] at hc
    refine ⟨c, ?_⟩
    congr 1
    have h2ne : ((2 ^ d : ℕ) : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff h2ne]
    push_cast at hc ⊢
    linarith

lemma mvPolynomial_totalDegree_sum_le {σ R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (d : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))

/-- **Theorem 5 (Paper 1, Theorem 1.1(b5) Reduction — Binary Additive Phase to Multilinear Polynomial)**:
If `P : (Fin n → ZMod 2) → AddCircle 1` has binary additive degree `≤ d`, then there exists
an `n`-variable integer polynomial `Q : MvPolynomial (Fin n) ℤ` with `Q.totalDegree ≤ d`
such that for all `x : Fin n → ZMod 2`,
`P x - P 0 = (((MvPolynomial.eval (fun i => ((x i).val : ℤ)) Q : ℤ) : ℝ) / ((2 ^ d : ℕ) : ℝ) : AddCircle 1)`. -/
theorem binary_additive_phase_to_multilinear_poly (n d : ℕ)
    (P : (Fin n → ZMod 2) → AddCircle (1 : ℝ))
    (hP : BinaryAdditiveDegLe n d P) :
    ∃ Q : MvPolynomial (Fin n) ℤ,
      Q.totalDegree ≤ d ∧
      ∀ x : Fin n → ZMod 2,
        P x - P 0 =
          ((((MvPolynomial.eval (fun i => ((x i).val : ℤ)) Q : ℤ) : ℝ) /
            ((2 ^ d : ℕ) : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
  -- Step 1: For every S with 1 ≤ |S| ≤ d, (2^d : ℤ) • coordDiff S P 0 = 0
  have htors : ∀ S : Finset (Fin n), 1 ≤ S.card → S.card ≤ d →
      ∃ c : ℤ, coordDiff S P 0 = (((c : ℝ) / ((2 ^ d : ℕ) : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
    intro S hS1 hSd
    apply addCircle_pow_two_torsion d (coordDiff S P 0)
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    rcases hSne with ⟨i0, hi0⟩
    have hS_eq : insert i0 (S.erase i0) = S := Finset.insert_erase hi0
    have hi0_not : i0 ∉ S.erase i0 := Finset.notMem_erase i0 S
    have hcd : coordDiff S P = binDiff (basisVec i0) (coordDiff (S.erase i0) P) := by
      have htmp := coordDiff_insert hi0_not P
      rwa [hS_eq] at htmp
    set m := d + 1 - S.card
    have hrep_val : repeatBinDiff (basisVec i0) m (coordDiff S P) 0 =
        ((-2 : ℤ) ^ m) • coordDiff S P 0 := by
      rw [hcd]; exact repeatBinDiff_of_binDiff (basisVec i0) m (coordDiff (S.erase i0) P) 0
    have hrep_zero : repeatBinDiff (basisVec i0) m (coordDiff S P) 0 = 0 := by
      obtain ⟨hs, hhs⟩ := coordDiff_eq_iterBinDiff S P
      rw [hhs]
      obtain ⟨hs', hhs'⟩ := repeatBinDiff_iterBinDiff (basisVec i0) m S.card hs P
      rw [hhs']
      exact iterBinDiff_zero_of_ge (by omega : d + 1 ≤ S.card + m) P hP hs' 0
    have hneg2 : ((-2 : ℤ) ^ m) • coordDiff S P 0 = 0 := by rw [← hrep_val, hrep_zero]
    have hpos2 : ((2 : ℤ) ^ m) • coordDiff S P 0 = 0 := by
      have hsign : (-2 : ℤ) ^ m = (-1 : ℤ) ^ m * (2 : ℤ) ^ m := by
        rw [← mul_pow]; norm_num
      rw [hsign, mul_zsmul] at hneg2
      have hinv := congrArg (fun z => ((-1 : ℤ) ^ m) • z) hneg2
      rw [smul_zero, ← mul_zsmul, ← pow_add, ← two_mul, pow_mul] at hinv
      simpa using hinv
    have hm_le_d : m ≤ d := by omega
    have hpow_split : (2 : ℤ) ^ d = (2 : ℤ) ^ (d - m) * (2 : ℤ) ^ m := by
      rw [← pow_add]; congr 1; omega
    rw [hpow_split, mul_zsmul, hpos2, smul_zero]
  -- Step 2: For |S| > d, coordDiff S P 0 = 0
  have hvanish : ∀ S : Finset (Fin n), d < S.card → coordDiff S P 0 = 0 := by
    intro S hSd
    obtain ⟨hs, hhs⟩ := coordDiff_eq_iterBinDiff S P
    rw [hhs]
    exact iterBinDiff_zero_of_ge (by omega : d + 1 ≤ S.card) P hP hs 0
  -- Step 3: Build Q = ∑_{1 ≤ |S| ≤ d} C(c_S) * ∏_{i ∈ S} X i
  let validS : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card ≤ d)
  let cOf : Finset (Fin n) → ℤ := fun S =>
    if h : 1 ≤ S.card ∧ S.card ≤ d then (htors S h.1 h.2).choose else 0
  let Q : MvPolynomial (Fin n) ℤ :=
    ∑ S ∈ validS, MvPolynomial.C (cOf S) * ∏ i ∈ S, MvPolynomial.X i
  refine ⟨Q, ?_, ?_⟩
  · -- Degree bound: Q.totalDegree ≤ d
    apply mvPolynomial_totalDegree_sum_le
    intro S hS
    have hSd : S.card ≤ d := (Finset.mem_filter.mp hS).2.2
    have hprod_deg : ∀ A : Finset (Fin n), (∏ i ∈ A, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ)).totalDegree ≤ A.card := by
      intro A
      induction A using Finset.induction_on with
      | empty => simp
      | @insert a A ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
        calc (MvPolynomial.X a * ∏ i ∈ A, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ)).totalDegree
            ≤ (MvPolynomial.X a : MvPolynomial (Fin n) ℤ).totalDegree +
                (∏ i ∈ A, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ)).totalDegree :=
              MvPolynomial.totalDegree_mul _ _
          _ ≤ 1 + A.card := by rw [MvPolynomial.totalDegree_X]; omega
          _ = A.card + 1 := by omega
    calc (MvPolynomial.C (cOf S) * ∏ i ∈ S, MvPolynomial.X i).totalDegree
        ≤ (MvPolynomial.C (cOf S)).totalDegree + (∏ i ∈ S, MvPolynomial.X i).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + S.card := by
          rw [MvPolynomial.totalDegree_C]
          exact add_le_add le_rfl (hprod_deg S)
      _ ≤ d := by omega
  · -- Evaluation identity on every x : Fin n → ZMod 2
    intro x
    set U : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => x i = 1)
    have hmob : P x = ∑ S ∈ U.powerset, coordDiff S P 0 := boolean_mobius_inversion P x
    have hsplit : P x - P 0 =
        ∑ S ∈ U.powerset.filter (fun S => 1 ≤ S.card ∧ S.card ≤ d), coordDiff S P 0 := by
      have h0mem : (∅ : Finset (Fin n)) ∈ U.powerset := Finset.mem_powerset.mpr (Finset.empty_subset U)
      have h1 : P x = coordDiff ∅ P 0 + ∑ S ∈ U.powerset.erase ∅, coordDiff S P 0 := by
        rw [hmob, ← Finset.add_sum_erase _ _ h0mem]
      rw [coordDiff_empty] at h1
      have h2 : P x - P 0 = ∑ S ∈ U.powerset.erase ∅, coordDiff S P 0 := by
        rw [h1, add_sub_cancel_left]
      rw [h2]
      rw [← Finset.sum_filter_add_sum_filter_not (U.powerset.erase ∅) (fun S => S.card ≤ d)]
      have htail : (∑ S ∈ (U.powerset.erase ∅).filter (fun S => ¬ S.card ≤ d), coordDiff S P 0) = 0 := by
        apply Finset.sum_eq_zero
        intro S hS
        exact hvanish S (by have := (Finset.mem_filter.mp hS).2; omega)
      rw [htail, add_zero]
      congr 1
      ext S
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hne, hmem⟩, hle⟩
        have hpos : 1 ≤ S.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hne)
        exact ⟨hmem, hpos, hle⟩
      · rintro ⟨hmem, hpos, hle⟩
        have hne : S ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr (Finset.card_pos.mp (by omega))
        exact ⟨⟨hne, hmem⟩, hle⟩
    rw [hsplit]
    have hQeval : MvPolynomial.eval (fun i => ((x i).val : ℤ)) Q =
        ∑ S ∈ U.powerset.filter (fun S => 1 ≤ S.card ∧ S.card ≤ d), cOf S := by
      simp only [Q, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
      have hprod_val : ∀ S : Finset (Fin n),
          (∏ i ∈ S, ((x i).val : ℤ)) = if S ⊆ U then 1 else 0 := by
        intro S
        by_cases hSU : S ⊆ U
        · simp only [hSU, ↓reduceIte]
          apply Finset.prod_eq_one
          intro i hi
          have hxi : x i = 1 := (Finset.mem_filter.mp (hSU hi)).2
          rw [hxi]; rfl
        · simp only [hSU, ↓reduceIte]
          rw [Finset.not_subset] at hSU
          rcases hSU with ⟨i0, hi0S, hi0U⟩
          apply Finset.prod_eq_zero hi0S
          have hne1 : x i0 ≠ 1 := by simpa [U] using hi0U
          rcases zmod2_eq_zero_or_one (x i0) with h0 | h1
          · rw [h0]; rfl
          · exact absurd h1 hne1
      simp only [hprod_val, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      congr 1
      ext S
      simp only [validS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
      tauto
    rw [hQeval]
    push_cast
    rw [Finset.sum_div]
    rw [QuotientAddGroup.mk_sum]
    apply Finset.sum_congr rfl
    intro S hS
    have hcond : 1 ≤ S.card ∧ S.card ≤ d := (Finset.mem_filter.mp hS).2
    have hspec := (htors S hcond.1 hcond.2).choose_spec
    simp only [cOf, hcond, and_self, ↓reduceDIte]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hspec

/-! ## 6. Explicit Admissible Tuple for Maynard's Theorem (Theorem 1.1(b4)) -/

/-- Admissibility of an integer shift tuple `h : Fin k → ℕ`. -/
def IsAdmissibleTuple (k : ℕ) (h : Fin k → ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → ∃ r : ZMod p, ∀ i : Fin k, (h i : ZMod p) ≠ r

/-- **Theorem 6 (Paper 1, Theorem 1.1(b4) — Explicit Admissible `k`-Tuple)**:
For every `k ≥ 1`, the tuple `h_i = (i + 1) · k!` (`0 ≤ i < k`) is strictly increasing
and admissible (for `p ≤ k`, every shift is `0 mod p` so `r = 1` is avoided; for `p > k`,
`k` shifts cannot cover all `p` residue classes mod `p`). -/
theorem maynard_tuple_admissible (k : ℕ) (_hk : 1 ≤ k) :
    let h : Fin k → ℕ := fun i => (i.val + 1) * k.factorial
    IsAdmissibleTuple k h ∧ StrictMono h := by
  dsimp only
  constructor
  · intro p hp
    have : Fact p.Prime := ⟨hp⟩
    by_cases hpk : p ≤ k
    · refine ⟨(1 : ZMod p), ?_⟩
      intro i
      have hdvd : p ∣ k.factorial := Nat.dvd_factorial hp.pos hpk
      have h0 : (((i.val + 1) * k.factorial : ℕ) : ZMod p) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact dvd_mul_of_dvd_right hdvd (i.val + 1)
      rw [h0]
      exact zero_ne_one
    · push Not at hpk
      let img : Finset (ZMod p) := Finset.univ.image (fun i : Fin k => (((i.val + 1) * k.factorial : ℕ) : ZMod p))
      have hcard_lt : img.card < (Finset.univ : Finset (ZMod p)).card := by
        calc img.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
          _ = k := by simp
          _ < p := hpk
          _ = (Finset.univ : Finset (ZMod p)).card := by simp [ZMod.card p]
      have hne : (Finset.univ \ img).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hemp
        have hsub : (Finset.univ : Finset (ZMod p)) ⊆ img := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle := Finset.card_le_card hsub
        omega
      rcases hne with ⟨r, hr⟩
      rw [Finset.mem_sdiff] at hr
      refine ⟨r, ?_⟩
      intro i heq
      exact hr.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩)
  · intro i j hij
    have hfac : 0 < k.factorial := Nat.factorial_pos k
    exact Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right hij 1) hfac

end B1B5Algebra
