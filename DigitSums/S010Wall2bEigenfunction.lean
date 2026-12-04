import Mathlib

/-!
# S010 Wall #2b — Exact Full-Interval $L^a$ Eigenfunction $h_a$ (`Lemma M1`)

Formalizes the exact algebraic core of `Lemma M1` from
`wall2b_minor_arcs_transference_v2.md`:
1. `dirichlet_kernel_cancellation`: exact cancellation of `|sin (π t)|^a`
   and `b^a` in the full-interval transfer operator weight
   `|sin (π b t) / (b sin (π t))|^a * |sin (π t)|^a / |t + m|^a`.
2. `int_div_mod_equiv`: the exact bijection `Fin b × ℤ ≃ ℤ` given by
   `(j, m) ↦ (j : ℤ) + b * m`, which turns the $b$-preimage sum over
   `j : Fin b` and `m : ℤ` into a single sum over `n : ℤ`.
3. `lp_ge_l2_finset`: for `0 < a ≤ 2` and nonnegative `x : ι → ℝ`,
   `(∑ i ∈ s, (x i)^2)^(1/2) ≤ (∑ i ∈ s, (x i)^a)^(1/a)` (the finite
   $\ell^a \ge \ell^2$ norm monotonicity step behind the 1-line proof
   of `h_a(θ) ≥ π^a` from Euler's cotangent identity `h_2(θ) = π^2`).
-/

namespace S010Wall2b

open Real Finset

/-- Exact algebraic cancellation of `|sin (π t)|^a` and `b^a` at `t = (θ + j) / b`
in the full-interval $L^a$ transfer operator (`Lemma M1`). -/
lemma dirichlet_kernel_cancellation
    {b : ℕ} (hb : 0 < b) (a θ : ℝ) (j : ℕ) (m : ℤ)
    (hs : Real.sin (Real.pi * ((θ + (j : ℝ)) / (b : ℝ))) ≠ 0) :
    |Real.sin (Real.pi * (b : ℝ) * ((θ + (j : ℝ)) / (b : ℝ))) /
        ((b : ℝ) * Real.sin (Real.pi * ((θ + (j : ℝ)) / (b : ℝ))))| ^ a *
      (|Real.sin (Real.pi * ((θ + (j : ℝ)) / (b : ℝ)))| ^ a *
        |(θ + (j : ℝ)) / (b : ℝ) + (m : ℝ)| ^ (-a)) =
    |Real.sin (Real.pi * θ)| ^ a * |θ + ((j : ℤ) + (b : ℤ) * m : ℤ)| ^ (-a) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hb_ne : (b : ℝ) ≠ 0 := ne_of_gt hb_pos
  have hs_pos : 0 < |Real.sin (Real.pi * ((θ + (j : ℝ)) / (b : ℝ)))| := abs_pos.mpr hs
  have harg : Real.pi * (b : ℝ) * ((θ + (j : ℝ)) / (b : ℝ)) = Real.pi * θ + (j : ℝ) * Real.pi := by
    field_simp [hb_ne]
  have hsin_shift : |Real.sin (Real.pi * θ + (j : ℝ) * Real.pi)| = |Real.sin (Real.pi * θ)| := by
    rw [Real.sin_add_nat_mul_pi]
    simp [abs_mul, abs_pow]
  rw [harg]
  have hden : (θ + (j : ℝ)) / (b : ℝ) + (m : ℝ) =
      (θ + ((j : ℤ) + (b : ℤ) * m : ℤ)) / (b : ℝ) := by
    push_cast
    field_simp [hb_ne]
    ring
  rw [hden]
  rw [abs_div, abs_mul, abs_of_pos hb_pos, hsin_shift]
  rw [Real.div_rpow (abs_nonneg _) (mul_nonneg (le_of_lt hb_pos) (le_of_lt hs_pos))]
  rw [Real.mul_rpow (le_of_lt hb_pos) (le_of_lt hs_pos)]
  rw [abs_div, abs_of_pos hb_pos]
  rw [Real.div_rpow (abs_nonneg _) (le_of_lt hb_pos)]
  have hb_rpow_ne : ((b : ℝ) ^ a) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hb_pos a)
  have hs_rpow_ne : (|Real.sin (Real.pi * ((θ + (j : ℝ)) / (b : ℝ)))| ^ a) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hs_pos a)
  rw [Real.rpow_neg (le_of_lt hb_pos)]
  set S := |Real.sin (Real.pi * ((θ + (j : ℝ)) / (b : ℝ)))| ^ a
  set B := (b : ℝ) ^ a
  set A := |Real.sin (Real.pi * θ)| ^ a
  set D := |θ + ((j : ℤ) + (b : ℤ) * m : ℤ)| ^ (-a)
  have hB : B ≠ 0 := hb_rpow_ne
  have hS : S ≠ 0 := hs_rpow_ne
  rw [div_inv_eq_mul]
  field_simp [hB, hS]

/-- Exact bijection `Fin b × ℤ ≃ ℤ` given by `(j, m) ↦ (j : ℤ) + b * m`,
partitioning `ℤ` into residue classes modulo `b` (`Lemma M1`). -/
def int_div_mod_equiv {b : ℕ} (hb : 0 < b) : Fin b × ℤ ≃ ℤ where
  toFun p := (p.1 : ℤ) + (b : ℤ) * p.2
  invFun n :=
    (⟨(n % (b : ℤ)).toNat, by
        have hbZ : (0 : ℤ) < (b : ℤ) := Int.natCast_pos.mpr hb
        have hlt : n % (b : ℤ) < (b : ℤ) := Int.emod_lt_of_pos n hbZ
        omega⟩,
     n / (b : ℤ))
  left_inv p := by
    rcases p with ⟨⟨j, hj⟩, m⟩
    have hbZ : (0 : ℤ) < (b : ℤ) := Int.natCast_pos.mpr hb
    ext
    · simp only
      have hmod : ((j : ℤ) + (b : ℤ) * m) % (b : ℤ) = (j : ℤ) := by
        rw [add_comm, Int.mul_add_emod_self_left,
            Int.emod_eq_of_lt (Int.natCast_nonneg j) (by exact_mod_cast hj)]
      rw [hmod]
      exact Int.toNat_natCast j
    · simp only
      have hdiv : ((j : ℤ) + (b : ℤ) * m) / (b : ℤ) = m := by
        rw [add_comm, Int.mul_add_ediv_left _ _ (ne_of_gt hbZ),
            Int.ediv_eq_zero_of_lt (Int.natCast_nonneg j) (by exact_mod_cast hj), add_zero]
      exact hdiv
  right_inv n := by
    have hbZ : (0 : ℤ) < (b : ℤ) := Int.natCast_pos.mpr hb
    have hnn : 0 ≤ n % (b : ℤ) := Int.emod_nonneg n (ne_of_gt hbZ)
    simp only
    rw [Int.toNat_of_nonneg hnn]
    linarith [Int.emod_add_mul_ediv n (b : ℤ)]

/-- Finite $\ell^a \ge \ell^2$ norm monotonicity for `0 < a ≤ 2`:
`(∑ i ∈ s, (x i)^2)^(1/2) ≤ (∑ i ∈ s, (x i)^a)^(1/a)` for nonnegative `x`.
Applied to `x_m = |sin(π θ) / (θ + m)|` together with Euler's identity
`h_2(θ) = π^2`, this yields `h_a(θ) ≥ π^a` for all `1 < a ≤ 2`. -/
lemma lp_ge_l2_finset {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) {a : ℝ} (ha0 : 0 < a) (ha2 : a ≤ 2) :
    (∑ i ∈ s, (x i) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≤
      (∑ i ∈ s, (x i) ^ a) ^ ((1 : ℝ) / a) := by
  by_cases hzero : ∑ i ∈ s, (x i) ^ a = 0
  · have hxi : ∀ i ∈ s, x i = 0 := by
      intro i hi
      have hnonneg : ∀ j ∈ s, 0 ≤ (x j) ^ a := fun j hj => Real.rpow_nonneg (hx j hj) a
      have hpow0 : (x i) ^ a = 0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero i hi
      by_contra hne
      have hpos : 0 < x i := lt_of_le_of_ne (hx i hi) (Ne.symm hne)
      exact ne_of_gt (Real.rpow_pos_of_pos hpos a) hpow0
    have hsum2 : ∑ i ∈ s, (x i) ^ (2 : ℝ) = 0 :=
      Finset.sum_eq_zero (fun i hi => by rw [hxi i hi, Real.zero_rpow (by norm_num)])
    rw [hzero, hsum2, Real.zero_rpow (by norm_num), Real.zero_rpow (one_div_ne_zero (ne_of_gt ha0))]
  · have hS_pos : 0 < ∑ i ∈ s, (x i) ^ a :=
      lt_of_le_of_ne (Finset.sum_nonneg (fun i hi => Real.rpow_nonneg (hx i hi) a)) (Ne.symm hzero)
    set M := (∑ i ∈ s, (x i) ^ a) ^ ((1 : ℝ) / a) with hM_def
    have hM_pos : 0 < M := Real.rpow_pos_of_pos hS_pos (1 / a)
    have hMa : M ^ a = ∑ i ∈ s, (x i) ^ a := by
      rw [hM_def, ← Real.rpow_mul (le_of_lt hS_pos), one_div_mul_cancel (ne_of_gt ha0), Real.rpow_one]
    have hterm : ∀ i ∈ s, (x i / M) ^ (2 : ℝ) ≤ (x i / M) ^ a := by
      intro i hi
      have hy0 : 0 ≤ x i / M := div_nonneg (hx i hi) (le_of_lt hM_pos)
      have hxa_le : (x i) ^ a ≤ M ^ a := by
        rw [hMa]
        exact Finset.single_le_sum (fun j hj => Real.rpow_nonneg (hx j hj) a) hi
      have hy1 : x i / M ≤ 1 := by
        rw [div_le_one hM_pos]
        by_contra hgt
        push Not at hgt
        have : M ^ a < (x i) ^ a := Real.rpow_lt_rpow (le_of_lt hM_pos) hgt ha0
        linarith
      exact Real.rpow_le_rpow_of_exponent_ge' hy0 hy1 (le_of_lt ha0) ha2
    have hsum_le : ∑ i ∈ s, (x i / M) ^ (2 : ℝ) ≤ 1 := by
      calc ∑ i ∈ s, (x i / M) ^ (2 : ℝ)
          ≤ ∑ i ∈ s, (x i / M) ^ a := Finset.sum_le_sum hterm
        _ = (∑ i ∈ s, (x i) ^ a) / M ^ a := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl (fun i hi => ?_)
            rw [Real.div_rpow (hx i hi) (le_of_lt hM_pos)]
        _ = 1 := by rw [hMa, div_self (ne_of_gt hS_pos)]
    have hsum2_le : ∑ i ∈ s, (x i) ^ (2 : ℝ) ≤ M ^ (2 : ℝ) := by
      have hM2_pos : 0 < M ^ (2 : ℝ) := Real.rpow_pos_of_pos hM_pos 2
      rw [← div_le_one hM2_pos, Finset.sum_div]
      convert hsum_le using 1
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [Real.div_rpow (hx i hi) (le_of_lt hM_pos)]
    calc (∑ i ∈ s, (x i) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)
        ≤ (M ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow (Finset.sum_nonneg (fun i hi => Real.rpow_nonneg (hx i hi) 2)) hsum2_le (by norm_num)
      _ = M := by
          rw [← Real.rpow_mul (le_of_lt hM_pos)]
          norm_num

end S010Wall2b
