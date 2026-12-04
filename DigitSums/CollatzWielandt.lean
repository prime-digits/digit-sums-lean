import Mathlib

/-!
# Collatz–Wielandt Transfer-Operator Certification Machinery (L057 Stage 1)

General, unconditional Lean 4 machinery for certifying spectral-radius and power-growth
upper bounds for non-negative matrices and Lipschitz transfer operators on `[0, 1)`,
together with rational interval bounds for `cos`, `sin`, `|cos|`, `|sin|`, and `π`
usable directly by `norm_num` / `decide`.

## Contents

1. **Section 1 — Finite-dimensional Collatz–Wielandt upper bound**:
   * `mulVec_pow_le`: if `0 ≤ M`, `0 < v`, and `(M *ᵥ v) i ≤ R * v i` for all `i`, then
     `((M ^ m) *ᵥ v) i ≤ R ^ m * v i` for every `m : ℕ`.
   * `matrix_pow_infNorm_le`: the `ℓ^∞` operator norm `max_i ∑_j |(M^m)_{ij}|` satisfies
     `matrixInfNorm (M ^ m) ≤ R ^ m * (vecMax v / vecMin v)`.
   * `collatz_wielandt_eigenvalue`: for every complex eigenvalue `μ : ℂ` of `M` (with nonzero
     eigenvector `w : Fin n → ℂ`), `‖μ‖ ≤ R` (in particular `‖μ‖ ≤ cwUpper M v`).
   * `collatz_wielandt_gelfand`: the Gelfand spectral radius `⨅ m : ℕ, (matrixInfNorm (M ^ (m + 1))) ^ ((m + 1 : ℝ)⁻¹)`
     is at most `R` (in particular `≤ cwUpper M v`).

2. **Section 2 — Transfer-operator discretization lemma on `[0, 1)`**:
   * `transferOp g φ f t := (1 / g) * ∑ r : Fin g, φ ((t + r) / g) * f ((t + r) / g)`.
   * `preimage_bin_and_dist`: for `t ∈ [j/N, (j+1)/N)` and `r : Fin g`, the preimage point
     `s = (t + r) / g` lies in the **single** bin `k = (j + r * N) / g`, with distance at most
     `1 / (2 * g * N)` from the bin midpoint `(j + 1/2 + r * N) / (g * N)`.
   * `upperMatrix g N φ_ub`: the `N × N` non-negative matrix with entries
     `(1 / g) * ∑_{r : (j + r * N) / g = k} φ_ub j r`.
   * `transferOp_iter_le`: if `φ` is non-negative and `L_φ`-Lipschitz on `[0, 1]`, and
     `φ_ub j r ≥ φ ((j + 1/2 + r * N) / (g * N)) + L_φ / (2 * g * N)`, and
     `(upperMatrix g N φ_ub *ᵥ v) j ≤ R * v j` for strictly positive `v`, then for every `m : ℕ`
     and `t ∈ [0, 1)`, `(transferOp g φ)^[m] (fun _ => 1) t ≤ R ^ m * (vecMax v / vecMin v)`.
   * `transferOp_iter_midpoint_err`: explicit error-term form using the exact midpoint matrix
     `midpointMatrix g N φ` plus the additive Lipschitz error `L_φ / (2 * g * N) * (vecMax v / vecMin v)`.

3. **Section 3 — Rational interval bounds for `cos`, `sin`, `|cos|`, `|sin|`, and `π`**:
   * `pi_mem_Icc_rat`: `3141592 / 1000000 ≤ π ≤ 3141593 / 1000000`.
   * Degree-12 / degree-13 alternating Taylor bounds `cos_ge_taylor10`, `cos_le_taylor12`,
     `sin_ge_taylor11`, `sin_le_taylor13` (valid for all `x ≥ 0`, with even extension to all `x : ℝ` for `cos`).
   * `cos_mem_Icc_of_mem_Icc`, `sin_mem_Icc_of_mem_Icc_nonneg`, `abs_cos_le_of_mem_Icc`,
     `abs_sin_le_of_mem_Icc_nonneg`: 1-Lipschitz interval propagation for `x ∈ [a, b]` with rational endpoints.
   * `norm_complex_le_of_re_im`: bounds `‖z‖ ≤ B` from rational bounds on `|z.re|` and `|z.im|`
     via `R^2 + I^2 ≤ B^2`, directly checkable by `norm_num`.

Zero `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, or `unsafe`.
-/

set_option autoImplicit false

namespace DigitSums.CollatzWielandt

open Finset Matrix Real

/-! ## Section 1: Finite-Dimensional Collatz–Wielandt Upper Bound -/

section MatrixCW

variable {n : ℕ}

/-- Entrywise non-negativity of a real `n × n` matrix. -/
def MatrixNonneg (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, 0 ≤ M i j

/-- Strict positivity of a real vector `v : Fin n → ℝ`. -/
def VecPos (v : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, 0 < v i

/-- The `ℓ^∞` operator norm `max_i ∑_j |M i j|` of a real `n × n` matrix (defined as `0` when `n = 0`). -/
noncomputable def matrixInfNorm (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' h (fun i => ∑ j : Fin n, |M i j|)
  else 0

/-- Minimum entry of a vector `v : Fin n → ℝ` (for `n > 0`). -/
noncomputable def vecMin (hn : 0 < n) (v : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ v

/-- Maximum entry of a vector `v : Fin n → ℝ` (for `n > 0`). -/
noncomputable def vecMax (hn : 0 < n) (v : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ v

/-- The Collatz–Wielandt upper bound `max_i (M *ᵥ v) i / v i` (for `n > 0`). -/
noncomputable def cwUpper (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => (M *ᵥ v) i / v i)

lemma vecMin_le (hn : 0 < n) (v : Fin n → ℝ) (i : Fin n) : vecMin hn v ≤ v i :=
  Finset.inf'_le v (Finset.mem_univ i)

lemma le_vecMax (hn : 0 < n) (v : Fin n → ℝ) (i : Fin n) : v i ≤ vecMax hn v :=
  Finset.le_sup' v (Finset.mem_univ i)

lemma vecMin_pos (hn : 0 < n) {v : Fin n → ℝ} (hv : VecPos v) : 0 < vecMin hn v :=
  (Finset.lt_inf'_iff _).2 (fun i _ => hv i)

lemma vecMax_pos (hn : 0 < n) {v : Fin n → ℝ} (hv : VecPos v) : 0 < vecMax hn v :=
  lt_of_lt_of_le (hv ⟨0, hn⟩) (le_vecMax hn v ⟨0, hn⟩)

lemma mulVec_le_cwUpper (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) {v : Fin n → ℝ}
    (hv : VecPos v) (i : Fin n) :
    (M *ᵥ v) i ≤ cwUpper hn M v * v i := by
  have h1 : (M *ᵥ v) i / v i ≤ cwUpper hn M v :=
    Finset.le_sup' (fun j => (M *ᵥ v) j / v j) (Finset.mem_univ i)
  exact (div_le_iff₀ (hv i)).1 h1

lemma cwUpper_nonneg (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℝ} (hM : MatrixNonneg M)
    {v : Fin n → ℝ} (hv : VecPos v) : 0 ≤ cwUpper hn M v := by
  have h0 : 0 ≤ (M *ᵥ v) ⟨0, hn⟩ / v ⟨0, hn⟩ := by
    apply div_nonneg _ (hv _).le
    change 0 ≤ ∑ j : Fin n, M ⟨0, hn⟩ j * v j
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hM ⟨0, hn⟩ j) (hv j).le
  exact le_trans h0 (Finset.le_sup' (fun j => (M *ᵥ v) j / v j) (Finset.mem_univ ⟨0, hn⟩))

lemma matrixNonneg_mul {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : MatrixNonneg A) (hB : MatrixNonneg B) : MatrixNonneg (A * B) := by
  intro i j
  change 0 ≤ ∑ k : Fin n, A i k * B k j
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hA i k) (hB k j)

lemma matrixNonneg_pow {M : Matrix (Fin n) (Fin n) ℝ} (hM : MatrixNonneg M) :
    ∀ m : ℕ, MatrixNonneg (M ^ m)
  | 0 => by
    intro i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  | m + 1 => by
    rw [pow_succ]
    exact matrixNonneg_mul (matrixNonneg_pow hM m) hM

lemma mulVec_mono {M : Matrix (Fin n) (Fin n) ℝ} (hM : MatrixNonneg M)
    {u w : Fin n → ℝ} (huw : ∀ i, u i ≤ w i) (i : Fin n) :
    (M *ᵥ u) i ≤ (M *ᵥ w) i := by
  change ∑ j : Fin n, M i j * u j ≤ ∑ j : Fin n, M i j * w j
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (huw j) (hM i j)

/-- **Iterated Collatz–Wielandt inequality**: if `M ≥ 0`, `R ≥ 0`, and `(M *ᵥ v) i ≤ R * v i`
for all `i`, then `((M ^ m) *ᵥ v) i ≤ R ^ m * v i` for every `m : ℕ`. -/
theorem mulVec_pow_le {M : Matrix (Fin n) (Fin n) ℝ} (hM : MatrixNonneg M)
    {v : Fin n → ℝ} {R : ℝ} (hR : 0 ≤ R) (hMv : ∀ i, (M *ᵥ v) i ≤ R * v i) :
    ∀ (m : ℕ) (i : Fin n), ((M ^ m) *ᵥ v) i ≤ R ^ m * v i
  | 0, i => by simp
  | m + 1, i => by
    rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ']
    have h1 := mulVec_mono hM (mulVec_pow_le hM hR hMv m) i
    have h2 : (M *ᵥ (fun j => R ^ m * v j)) i = R ^ m * (M *ᵥ v) i := by
      change ∑ j : Fin n, M i j * (R ^ m * v j) = R ^ m * ∑ j : Fin n, M i j * v j
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h2] at h1
    have h3 : R ^ m * (M *ᵥ v) i ≤ R ^ m * (R * v i) :=
      mul_le_mul_of_nonneg_left (hMv i) (pow_nonneg hR m)
    linarith

lemma matrixInfNorm_nonneg (M : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ matrixInfNorm M := by
  unfold matrixInfNorm
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact le_trans (Finset.sum_nonneg fun j _ => abs_nonneg _)
      (Finset.le_sup' (fun k => ∑ j : Fin n, |M k j|) hi)
  · exact le_rfl

/-- **Power `ℓ^∞` operator norm bound**: for `M ≥ 0`, `v > 0`, and `(M *ᵥ v) i ≤ R * v i`,
`‖M ^ m‖_∞ ≤ R ^ m * (vecMax v / vecMin v)` for every `m : ℕ`. -/
theorem matrix_pow_infNorm_le (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℝ} (hM : MatrixNonneg M)
    {v : Fin n → ℝ} (hv : VecPos v) {R : ℝ} (hR : 0 ≤ R) (hMv : ∀ i, (M *ᵥ v) i ≤ R * v i)
    (m : ℕ) :
    matrixInfNorm (M ^ m) ≤ R ^ m * (vecMax hn v / vecMin hn v) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  unfold matrixInfNorm
  rw [dite_eq_left hne, Finset.sup'_le_iff]
  intro i _
  have hMm : MatrixNonneg (M ^ m) := matrixNonneg_pow hM m
  have hvmin_pos : 0 < vecMin hn v := vecMin_pos hn hv
  have hsum_abs : ∑ j : Fin n, |(M ^ m) i j| = ∑ j : Fin n, (M ^ m) i j :=
    Finset.sum_congr rfl fun j _ => abs_of_nonneg (hMm i j)
  rw [hsum_abs]
  have h1 : vecMin hn v * ∑ j : Fin n, (M ^ m) i j ≤ ((M ^ m) *ᵥ v) i := by
    rw [Finset.mul_sum]
    change ∑ j : Fin n, vecMin hn v * (M ^ m) i j ≤ ∑ j : Fin n, (M ^ m) i j * v j
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_comm (vecMin hn v)]
    exact mul_le_mul_of_nonneg_left (vecMin_le hn v j) (hMm i j)
  have h2 : ((M ^ m) *ᵥ v) i ≤ R ^ m * vecMax hn v :=
    le_trans (mulVec_pow_le hM hR hMv m i)
      (mul_le_mul_of_nonneg_left (le_vecMax hn v i) (pow_nonneg hR m))
  have h3 : vecMin hn v * ∑ j : Fin n, (M ^ m) i j ≤ R ^ m * vecMax hn v := le_trans h1 h2
  rw [mul_div_assoc', le_div_iff₀ hvmin_pos]
  linarith

/-- **Power `ℓ^∞` bound instantiated at `R = cwUpper M v`**. -/
theorem matrix_pow_infNorm_le_cwUpper (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : MatrixNonneg M) {v : Fin n → ℝ} (hv : VecPos v) (m : ℕ) :
    matrixInfNorm (M ^ m) ≤ (cwUpper hn M v) ^ m * (vecMax hn v / vecMin hn v) :=
  matrix_pow_infNorm_le hn hM hv (cwUpper_nonneg hn hM hv) (mulVec_le_cwUpper hn M hv) m

/-- **Collatz–Wielandt eigenvalue upper bound**: for any non-negative real matrix `M`, strictly
positive vector `v`, and `R` with `(M *ᵥ v) i ≤ R * v i`, every complex eigenvalue `μ : ℂ` of `M`
satisfies `‖μ‖ ≤ R`. -/
theorem collatz_wielandt_eigenvalue {M : Matrix (Fin n) (Fin n) ℝ} (hM : MatrixNonneg M)
    {v : Fin n → ℝ} (hv : VecPos v) {R : ℝ} (hMv : ∀ i, (M *ᵥ v) i ≤ R * v i)
    {μ : ℂ} {w : Fin n → ℂ} (hw : ∃ i, w i ≠ 0)
    (heig : (M.map Complex.ofReal) *ᵥ w = μ • w) :
    ‖μ‖ ≤ R := by
  obtain ⟨i₁, hi₁⟩ := hw
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₁, Finset.mem_univ i₁⟩
  obtain ⟨i₀, -, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i => ‖w i‖ / v i) hne
  have hratio_pos : 0 < ‖w i₀‖ / v i₀ := by
    have h1 : 0 < ‖w i₁‖ / v i₁ := div_pos (norm_pos_iff.mpr hi₁) (hv i₁)
    exact lt_of_lt_of_le h1 (hi₀_max i₁ (Finset.mem_univ i₁))
  have hw0_pos : 0 < ‖w i₀‖ := by
    by_contra h
    push Not at h
    have hzero : ‖w i₀‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [hzero, zero_div] at hratio_pos
    exact lt_irrefl 0 hratio_pos
  have heq_i0 : ((M.map Complex.ofReal) *ᵥ w) i₀ = μ * w i₀ := congr_fun heig i₀
  have hnorm_eq : ‖μ‖ * ‖w i₀‖ = ‖∑ j : Fin n, (M i₀ j : ℂ) * w j‖ := by
    rw [← norm_mul, ← heq_i0]
    rfl
  have hbound : ‖μ‖ * ‖w i₀‖ ≤ R * ‖w i₀‖ := by
    calc ‖μ‖ * ‖w i₀‖
        = ‖∑ j : Fin n, (M i₀ j : ℂ) * w j‖ := hnorm_eq
      _ ≤ ∑ j : Fin n, ‖(M i₀ j : ℂ) * w j‖ := norm_sum_le _ _
      _ = ∑ j : Fin n, M i₀ j * ‖w j‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hM i₀ j)]
      _ ≤ ∑ j : Fin n, M i₀ j * ((‖w i₀‖ / v i₀) * v j) := by
          refine Finset.sum_le_sum fun j _ => ?_
          apply mul_le_mul_of_nonneg_left _ (hM i₀ j)
          have hj := hi₀_max j (Finset.mem_univ j)
          exact (div_le_iff₀ (hv j)).1 hj
      _ = (‖w i₀‖ / v i₀) * (M *ᵥ v) i₀ := by
          change ∑ j : Fin n, M i₀ j * ((‖w i₀‖ / v i₀) * v j) =
            (‖w i₀‖ / v i₀) * ∑ j : Fin n, M i₀ j * v j
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (‖w i₀‖ / v i₀) * (R * v i₀) :=
          mul_le_mul_of_nonneg_left (hMv i₀) hratio_pos.le
      _ = R * ‖w i₀‖ := by
          have hv0 : v i₀ ≠ 0 := (hv i₀).ne'
          field_simp [hv0]
  exact le_of_mul_le_mul_right hbound hw0_pos

/-- **Collatz–Wielandt eigenvalue bound at `R = cwUpper M v`**. -/
theorem collatz_wielandt_eigenvalue_cwUpper (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : MatrixNonneg M) {v : Fin n → ℝ} (hv : VecPos v)
    {μ : ℂ} {w : Fin n → ℂ} (hw : ∃ i, w i ≠ 0)
    (heig : (M.map Complex.ofReal) *ᵥ w = μ • w) :
    ‖μ‖ ≤ cwUpper hn M v :=
  collatz_wielandt_eigenvalue hM hv (mulVec_le_cwUpper hn M hv) hw heig

/-- **Gelfand spectral radius upper bound**: the infimum `⨅ m : ℕ, ‖M^(m+1)‖_∞^{1/(m+1)}` is at most `R`. -/
theorem collatz_wielandt_gelfand (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℝ} (hM : MatrixNonneg M)
    {v : Fin n → ℝ} (hv : VecPos v) {R : ℝ} (hR : 0 ≤ R) (hMv : ∀ i, (M *ᵥ v) i ≤ R * v i) :
    (⨅ m : ℕ, (matrixInfNorm (M ^ (m + 1))) ^ (((m + 1 : ℕ) : ℝ)⁻¹)) ≤ R := by
  set C : ℝ := vecMax hn v / vecMin hn v
  have hC_pos : 0 < C := div_pos (vecMax_pos hn hv) (vecMin_pos hn hv)
  have hbdd : BddBelow (Set.range fun m : ℕ => (matrixInfNorm (M ^ (m + 1))) ^ (((m + 1 : ℕ) : ℝ)⁻¹)) :=
    ⟨0, by
      rintro _ ⟨m, rfl⟩
      exact Real.rpow_nonneg (matrixInfNorm_nonneg _) _⟩
  have hterm : ∀ m : ℕ,
      (matrixInfNorm (M ^ (m + 1))) ^ (((m + 1 : ℕ) : ℝ)⁻¹) ≤ R * C ^ (((m + 1 : ℕ) : ℝ)⁻¹) := by
    intro m
    have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hpow := matrix_pow_infNorm_le hn hM hv hR hMv (m + 1)
    calc (matrixInfNorm (M ^ (m + 1))) ^ (((m + 1 : ℕ) : ℝ)⁻¹)
        ≤ (R ^ (m + 1) * C) ^ (((m + 1 : ℕ) : ℝ)⁻¹) :=
          Real.rpow_le_rpow (matrixInfNorm_nonneg _) hpow (by positivity)
      _ = (R ^ (m + 1)) ^ (((m + 1 : ℕ) : ℝ)⁻¹) * C ^ (((m + 1 : ℕ) : ℝ)⁻¹) :=
          Real.mul_rpow (pow_nonneg hR _) hC_pos.le
      _ = R * C ^ (((m + 1 : ℕ) : ℝ)⁻¹) := by
          rw [← Real.rpow_natCast R (m + 1), ← Real.rpow_mul hR,
            mul_inv_cancel₀ hm_pos.ne', Real.rpow_one]
  by_contra hgt
  push Not at hgt
  set I := ⨅ m : ℕ, (matrixInfNorm (M ^ (m + 1))) ^ (((m + 1 : ℕ) : ℝ)⁻¹)
  by_cases hR0 : R = 0
  · subst hR0
    have h0 : I ≤ 0 := by
      have h1 := le_trans (ciInf_le hbdd 0) (hterm 0)
      rw [zero_mul] at h1
      exact h1
    linarith
  · have hR_pos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
    have hIR : 1 < I / R := (one_lt_div hR_pos).2 hgt
    have hlog_pos : 0 < Real.log (I / R) := Real.log_pos hIR
    obtain ⟨m, hm⟩ := exists_nat_gt (Real.log C / Real.log (I / R))
    have hm1 : Real.log C / Real.log (I / R) < ((m + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have hlogC : Real.log C * (((m + 1 : ℕ) : ℝ)⁻¹) < Real.log (I / R) := by
      have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      rw [mul_inv_lt_iff₀ hm_pos]
      have h1 := (div_lt_iff₀ hlog_pos).1 hm1
      linarith
    have hCpow : C ^ (((m + 1 : ℕ) : ℝ)⁻¹) < I / R := by
      rw [Real.rpow_def_of_pos hC_pos, ← Real.exp_log (lt_trans zero_lt_one hIR)]
      exact Real.exp_lt_exp.2 hlogC
    have hcontra : I ≤ R * C ^ (((m + 1 : ℕ) : ℝ)⁻¹) := le_trans (ciInf_le hbdd m) (hterm m)
    have hlt : R * C ^ (((m + 1 : ℕ) : ℝ)⁻¹) < I := by
      have := mul_lt_mul_of_pos_left hCpow hR_pos
      rwa [mul_div_cancel₀ _ hR_pos.ne'] at this
    linarith

end MatrixCW

/-! ## Section 2: Transfer-Operator Discretization Lemma on `[0, 1)` -/

section Discretization

/-- The normalized transfer operator `(T f)(t) = (1/g) ∑_{r < g} φ((t + r)/g) f((t + r)/g)`. -/
noncomputable def transferOp (g : ℕ) (φ f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / (g : ℝ)) * ∑ r : Fin g, φ ((t + (r : ℕ)) / (g : ℝ)) * f ((t + (r : ℕ)) / (g : ℝ))

/-- Bin midpoint `s_{j, r} = (j + 1/2 + r * N) / (g * N)` of the preimage interval `J_{j, r}`. -/
noncomputable def preimageMid (g N : ℕ) (j : Fin N) (r : Fin g) : ℝ :=
  (((j : ℕ) : ℝ) + 1 / 2 + ((r : ℕ) : ℝ) * (N : ℝ)) / ((g : ℝ) * (N : ℝ))

/-- Bin index `⌊(j + r * N) / g⌋` of the preimage interval `J_{j, r}` inside `[0, 1)`. -/
def preimageBin (g N : ℕ) (hg : 0 < g) (j : Fin N) (r : Fin g) : Fin N :=
  ⟨((j : ℕ) + (r : ℕ) * N) / g, by
    rw [Nat.div_lt_iff_lt_mul hg]
    have hj : (j : ℕ) < N := j.isLt
    have hr : (r : ℕ) + 1 ≤ g := r.isLt
    calc (j : ℕ) + (r : ℕ) * N < N + (r : ℕ) * N := by omega
      _ = ((r : ℕ) + 1) * N := by ring
      _ ≤ g * N := Nat.mul_le_mul_right N hr
      _ = N * g := Nat.mul_comm g N⟩

/-- The `N × N` non-negative upper-discretization matrix built from binwise upper bounds `φ_ub j r`. -/
noncomputable def upperMatrix (g N : ℕ) (hg : 0 < g) (φ_ub : Fin N → Fin g → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun j k => (1 / (g : ℝ)) * ∑ r : Fin g, if preimageBin g N hg j r = k then φ_ub j r else 0

/-- The exact midpoint discretization matrix using `φ (preimageMid g N j r)`. -/
noncomputable def midpointMatrix (g N : ℕ) (hg : 0 < g) (φ : ℝ → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  upperMatrix g N hg (fun j r => φ (preimageMid g N j r))

/-- The bin index `⌊N * t⌋₊` in `Fin N` for `t ∈ [0, 1)` (with `0 < N`). -/
noncomputable def binOf (N : ℕ) (hN : 0 < N) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) : Fin N :=
  ⟨⌊(N : ℝ) * t⌋₊, by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    exact (Nat.floor_lt (mul_nonneg hNpos.le ht0)).2 (by nlinarith)⟩

lemma binOf_mem {N : ℕ} (hN : 0 < N) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ((binOf N hN t ht0 ht1 : ℕ) : ℝ) / (N : ℝ) ≤ t ∧
    t < (((binOf N hN t ht0 ht1 : ℕ) : ℝ) + 1) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  change (⌊(N : ℝ) * t⌋₊ : ℝ) / (N : ℝ) ≤ t ∧ t < ((⌊(N : ℝ) * t⌋₊ : ℝ) + 1) / (N : ℝ)
  constructor
  · rw [div_le_iff₀ hNpos]
    have h1 := Nat.floor_le (mul_nonneg hNpos.le ht0)
    linarith
  · rw [lt_div_iff₀ hNpos]
    have h2 := Nat.lt_floor_add_one ((N : ℝ) * t)
    linarith

lemma preimage_mem_Ico {g : ℕ} (hg : 0 < g) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (r : Fin g) :
    0 ≤ (t + (r : ℕ)) / (g : ℝ) ∧ (t + (r : ℕ)) / (g : ℝ) < 1 := by
  have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hr : ((r : ℕ) : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast r.isLt
  constructor
  · positivity
  · rw [div_lt_one hgpos]; linarith

/-- **Exact single-bin containment**: if `t ∈ [j/N, (j+1)/N)`, then for every `r : Fin g`,
the preimage `s = (t + r) / g` lands in the single bin `preimageBin g N hg j r` and lies within
`1 / (2 * g * N)` of `preimageMid g N j r`. -/
lemma preimage_bin_and_dist {g N : ℕ} (hg : 0 < g) (hN : 0 < N) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) (r : Fin g) :
    let j := binOf N hN t ht0 ht1
    let s := (t + (r : ℕ)) / (g : ℝ)
    let hs := preimage_mem_Ico hg ht0 ht1 r
    binOf N hN s hs.1 hs.2 = preimageBin g N hg j r ∧
    |s - preimageMid g N j r| ≤ 1 / (2 * (g : ℝ) * (N : ℝ)) := by
  intro j s hs
  have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  obtain ⟨hj_lo, hj_hi⟩ := binOf_mem hN ht0 ht1
  have hNt_lo : ((j : ℕ) : ℝ) ≤ (N : ℝ) * t := by
    rwa [div_le_iff₀ hNpos, mul_comm] at hj_lo
  have hNt_hi : (N : ℝ) * t < ((j : ℕ) : ℝ) + 1 := by
    rwa [lt_div_iff₀ hNpos, mul_comm] at hj_hi
  have hNs_eq : (N : ℝ) * s = ((N : ℝ) * t + ((r : ℕ) : ℝ) * (N : ℝ)) / (g : ℝ) := by
    dsimp [s]; ring
  set a : ℕ := (j : ℕ) + (r : ℕ) * N
  have hNs_lo : (a : ℝ) / (g : ℝ) ≤ (N : ℝ) * s := by
    rw [hNs_eq, div_le_div_iff_of_pos_right hgpos]
    dsimp [a]; push_cast; linarith
  have hNs_hi : (N : ℝ) * s < ((a : ℝ) + 1) / (g : ℝ) := by
    rw [hNs_eq, div_lt_div_iff_of_pos_right hgpos]
    dsimp [a]; push_cast; linarith
  have hbin : binOf N hN s hs.1 hs.2 = preimageBin g N hg j r := by
    apply Fin.ext
    change ⌊(N : ℝ) * s⌋₊ = a / g
    rw [Nat.floor_eq_iff (mul_nonneg hNpos.le hs.1)]
    have hdiv_mod : a = g * (a / g) + a % g := (Nat.div_add_mod a g).symm
    have hmod_lt : a % g < g := Nat.mod_lt a hg
    have hmod_le : ((a % g : ℕ) : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast hmod_lt
    have ha_cast : (a : ℝ) = (g : ℝ) * ((a / g : ℕ) : ℝ) + ((a % g : ℕ) : ℝ) := by
      exact_mod_cast hdiv_mod
    constructor
    · have h1 : ((a / g : ℕ) : ℝ) ≤ (a : ℝ) / (g : ℝ) := by
        rw [le_div_iff₀ hgpos, ha_cast]; linarith [Nat.cast_nonneg (α := ℝ) (a % g)]
      linarith
    · have h2 : ((a : ℝ) + 1) / (g : ℝ) ≤ ((a / g : ℕ) : ℝ) + 1 := by
        rw [div_le_iff₀ hgpos, ha_cast]; nlinarith
      linarith
  have hdist : |s - preimageMid g N j r| ≤ 1 / (2 * (g : ℝ) * (N : ℝ)) := by
    have hs_lo' : (a : ℝ) / ((g : ℝ) * (N : ℝ)) ≤ s := by
      rw [div_le_iff₀ (mul_pos hgpos hNpos)]
      have := (div_le_iff₀ hgpos).1 hNs_lo
      nlinarith
    have hs_hi' : s < ((a : ℝ) + 1) / ((g : ℝ) * (N : ℝ)) := by
      rw [lt_div_iff₀ (mul_pos hgpos hNpos)]
      have := (lt_div_iff₀ hgpos).1 hNs_hi
      nlinarith
    have hmid_eq : preimageMid g N j r = ((a : ℝ) + 1 / 2) / ((g : ℝ) * (N : ℝ)) := by
      unfold preimageMid; dsimp [a]; push_cast; ring
    rw [hmid_eq, abs_le]
    have hgn : 0 < (g : ℝ) * (N : ℝ) := mul_pos hgpos hNpos
    constructor
    · rw [show -(1 / (2 * (g : ℝ) * (N : ℝ))) = -(1 / 2) / ((g : ℝ) * (N : ℝ)) by ring]
      have h1 : (a : ℝ) / ((g : ℝ) * (N : ℝ)) - ((a : ℝ) + 1 / 2) / ((g : ℝ) * (N : ℝ)) =
          -(1 / 2) / ((g : ℝ) * (N : ℝ)) := by ring
      linarith
    · rw [show 1 / (2 * (g : ℝ) * (N : ℝ)) = (1 / 2) / ((g : ℝ) * (N : ℝ)) by ring]
      have h2 : ((a : ℝ) + 1) / ((g : ℝ) * (N : ℝ)) - ((a : ℝ) + 1 / 2) / ((g : ℝ) * (N : ℝ)) =
          (1 / 2) / ((g : ℝ) * (N : ℝ)) := by ring
      linarith
  exact ⟨hbin, hdist⟩

lemma upperMatrix_nonneg {g N : ℕ} (hg : 0 < g) {φ_ub : Fin N → Fin g → ℝ}
    (hφ : ∀ j r, 0 ≤ φ_ub j r) : MatrixNonneg (upperMatrix g N hg φ_ub) := by
  intro j k
  unfold upperMatrix
  apply mul_nonneg (by positivity)
  refine Finset.sum_nonneg fun r _ => ?_
  split_ifs
  · exact hφ j r
  · exact le_rfl

lemma upperMatrix_mulVec {g N : ℕ} (hg : 0 < g) (φ_ub : Fin N → Fin g → ℝ)
    (v : Fin N → ℝ) (j : Fin N) :
    (upperMatrix g N hg φ_ub *ᵥ v) j =
      (1 / (g : ℝ)) * ∑ r : Fin g, φ_ub j r * v (preimageBin g N hg j r) := by
  change ∑ k : Fin N, ((1 / (g : ℝ)) * ∑ r : Fin g, if preimageBin g N hg j r = k then φ_ub j r else 0) * v k = _
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [ite_mul]

/-- **Single-step discretization domination**: if `φ` is non-negative and `L_φ`-Lipschitz on `[0, 1]`,
`φ_ub j r ≥ φ (preimageMid g N j r) + L_φ / (2 * g * N)`, and `0 ≤ f s ≤ v (binOf s)` on `[0, 1)`,
then for every `t ∈ [0, 1)`:
`0 ≤ transferOp g φ f t ≤ (upperMatrix g N hg φ_ub *ᵥ v) (binOf N hN t)`. -/
theorem transferOp_step_le {g N : ℕ} (hg : 0 < g) (hN : 0 < N)
    {φ : ℝ → ℝ} {L_φ : ℝ}
    (hφ_nn : ∀ s, 0 ≤ s → s ≤ 1 → 0 ≤ φ s)
    (hφ_lip : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → |φ x - φ y| ≤ L_φ * |x - y|)
    {φ_ub : Fin N → Fin g → ℝ}
    (hφ_ub : ∀ j r, φ (preimageMid g N j r) + L_φ / (2 * (g : ℝ) * (N : ℝ)) ≤ φ_ub j r)
    {v : Fin N → ℝ}
    {f : ℝ → ℝ} (hf_nn : ∀ s, 0 ≤ s → s < 1 → 0 ≤ f s)
    (hf_le : ∀ s (hs0 : 0 ≤ s) (hs1 : s < 1), f s ≤ v (binOf N hN s hs0 hs1))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 ≤ transferOp g φ f t ∧
    transferOp g φ f t ≤ (upperMatrix g N hg φ_ub *ᵥ v) (binOf N hN t ht0 ht1) := by
  have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hL_nn : 0 ≤ L_φ := by
    have h := hφ_lip 0 1 le_rfl (by norm_num) (by norm_num) le_rfl
    have habs : |(0 : ℝ) - 1| = 1 := by norm_num
    rw [habs, mul_one] at h
    exact le_trans (abs_nonneg _) h
  constructor
  · unfold transferOp
    apply mul_nonneg (by positivity)
    refine Finset.sum_nonneg fun r _ => ?_
    have hs := preimage_mem_Ico hg ht0 ht1 r
    exact mul_nonneg (hφ_nn _ hs.1 hs.2.le) (hf_nn _ hs.1 hs.2)
  · rw [upperMatrix_mulVec]
    unfold transferOp
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine Finset.sum_le_sum fun r _ => ?_
    set j := binOf N hN t ht0 ht1
    set s := (t + (r : ℕ)) / (g : ℝ)
    have hs := preimage_mem_Ico hg ht0 ht1 r
    obtain ⟨hbin, hdist⟩ := preimage_bin_and_dist hg hN ht0 ht1 r
    have hmid_mem : 0 ≤ preimageMid g N j r ∧ preimageMid g N j r ≤ 1 := by
      unfold preimageMid
      constructor
      · positivity
      · rw [div_le_one (mul_pos hgpos hNpos)]
        have hj : ((j : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast j.isLt
        have hr : ((r : ℕ) : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast r.isLt
        nlinarith
    have hφ_le : φ s ≤ φ_ub j r := by
      have hlip := hφ_lip s (preimageMid g N j r) hs.1 hs.2.le hmid_mem.1 hmid_mem.2
      have h1 : φ s - φ (preimageMid g N j r) ≤ L_φ * |s - preimageMid g N j r| :=
        le_trans (le_abs_self _) hlip
      have h2 : L_φ * |s - preimageMid g N j r| ≤ L_φ / (2 * (g : ℝ) * (N : ℝ)) := by
        calc L_φ * |s - preimageMid g N j r|
            ≤ L_φ * (1 / (2 * (g : ℝ) * (N : ℝ))) := mul_le_mul_of_nonneg_left hdist hL_nn
          _ = L_φ / (2 * (g : ℝ) * (N : ℝ)) := by ring
      linarith [hφ_ub j r]
    have hf_le' : f s ≤ v (preimageBin g N hg j r) := by
      rw [← hbin]
      exact hf_le s hs.1 hs.2
    exact mul_le_mul hφ_le hf_le' (hf_nn s hs.1 hs.2) (le_trans (hφ_nn s hs.1 hs.2.le) hφ_le)

/-- **Iterated discretization theorem (general `φ_ub`)**: if `φ` is non-negative and
`L_φ`-Lipschitz on `[0, 1]`, `φ_ub j r ≥ φ (preimageMid g N j r) + L_φ / (2 * g * N)`,
`v > 0`, and `(upperMatrix g N hg φ_ub *ᵥ v) j ≤ R * v j` for all `j`, then for every `m : ℕ`
and every `t ∈ [0, 1)`:
`0 ≤ (transferOp g φ)^[m] (fun _ => 1) t ≤ R ^ m * (vecMax hN v / vecMin hN v)`. -/
theorem transferOp_iter_le {g N : ℕ} (hg : 0 < g) (hN : 0 < N)
    {φ : ℝ → ℝ} {L_φ : ℝ}
    (hφ_nn : ∀ s, 0 ≤ s → s ≤ 1 → 0 ≤ φ s)
    (hφ_lip : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → |φ x - φ y| ≤ L_φ * |x - y|)
    {φ_ub : Fin N → Fin g → ℝ}
    (hφ_ub : ∀ j r, φ (preimageMid g N j r) + L_φ / (2 * (g : ℝ) * (N : ℝ)) ≤ φ_ub j r)
    {v : Fin N → ℝ} (hv : VecPos v) {R : ℝ} (hR : 0 ≤ R)
    (hUv : ∀ j, (upperMatrix g N hg φ_ub *ᵥ v) j ≤ R * v j) :
    ∀ (m : ℕ) {t : ℝ} (_ht0 : 0 ≤ t) (_ht1 : t < 1),
      0 ≤ (transferOp g φ)^[m] (fun _ => 1) t ∧
      (transferOp g φ)^[m] (fun _ => 1) t ≤ R ^ m * (vecMax hN v / vecMin hN v) := by
  have hvmin_pos : 0 < vecMin hN v := vecMin_pos hN hv
  have hstrong : ∀ (m : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1),
      0 ≤ (transferOp g φ)^[m] (fun _ => 1) t ∧
      (transferOp g φ)^[m] (fun _ => 1) t ≤ R ^ m * (v (binOf N hN t ht0 ht1) / vecMin hN v) := by
    intro m
    induction m with
    | zero =>
      intro t ht0 ht1
      simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
      exact ⟨by norm_num, (one_le_div hvmin_pos).2 (vecMin_le hN v _)⟩
    | succ m ih =>
      intro t ht0 ht1
      rw [Function.iterate_succ_apply']
      set w : Fin N → ℝ := fun k => R ^ m * (v k / vecMin hN v)
      have hstep := transferOp_step_le hg hN hφ_nn hφ_lip hφ_ub (v := w)
        (fun s hs0 hs1 => (ih hs0 hs1).1) (fun s hs0 hs1 => (ih hs0 hs1).2) ht0 ht1
      refine ⟨hstep.1, le_trans hstep.2 ?_⟩
      have hscale : (upperMatrix g N hg φ_ub *ᵥ w) (binOf N hN t ht0 ht1) =
          (R ^ m / vecMin hN v) * (upperMatrix g N hg φ_ub *ᵥ v) (binOf N hN t ht0 ht1) := by
        rw [upperMatrix_mulVec, upperMatrix_mulVec]
        dsimp [w]
        have hcomm : (R ^ m / vecMin hN v) * ((1 / (g : ℝ)) * ∑ r : Fin g,
            φ_ub (binOf N hN t ht0 ht1) r * v (preimageBin g N hg (binOf N hN t ht0 ht1) r)) =
          (1 / (g : ℝ)) * ((R ^ m / vecMin hN v) * ∑ r : Fin g,
            φ_ub (binOf N hN t ht0 ht1) r * v (preimageBin g N hg (binOf N hN t ht0 ht1) r)) := by ring
        rw [hcomm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hscale]
      have hmul := mul_le_mul_of_nonneg_left (hUv (binOf N hN t ht0 ht1))
        (div_nonneg (pow_nonneg hR m) hvmin_pos.le)
      calc (R ^ m / vecMin hN v) * (upperMatrix g N hg φ_ub *ᵥ v) (binOf N hN t ht0 ht1)
          ≤ (R ^ m / vecMin hN v) * (R * v (binOf N hN t ht0 ht1)) := hmul
        _ = R ^ (m + 1) * (v (binOf N hN t ht0 ht1) / vecMin hN v) := by rw [pow_succ]; ring
  intro m t ht0 ht1
  obtain ⟨hnn, hle⟩ := hstrong m ht0 ht1
  refine ⟨hnn, le_trans hle ?_⟩
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (le_vecMax hN v _) hvmin_pos.le) (pow_nonneg hR m)

/-- **Explicit midpoint + Lipschitz error discretization theorem**:
if `φ` is non-negative and `L_φ`-Lipschitz on `[0, 1]`, `v > 0`, and the exact midpoint matrix
satisfies `(midpointMatrix g N hg φ *ᵥ v) j ≤ R₀ * v j`, then for every `m : ℕ` and `t ∈ [0, 1)`:
`(transferOp g φ)^[m] (fun _ => 1) t ≤ (R₀ + L_φ / (2 * g * N) * (vecMax v / vecMin v)) ^ m * (vecMax v / vecMin v)`. -/
theorem transferOp_iter_midpoint_err {g N : ℕ} (hg : 0 < g) (hN : 0 < N)
    {φ : ℝ → ℝ} {L_φ : ℝ}
    (hφ_nn : ∀ s, 0 ≤ s → s ≤ 1 → 0 ≤ φ s)
    (hφ_lip : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → |φ x - φ y| ≤ L_φ * |x - y|)
    {v : Fin N → ℝ} (hv : VecPos v) {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hMv : ∀ j, (midpointMatrix g N hg φ *ᵥ v) j ≤ R₀ * v j) :
    let R := R₀ + L_φ / (2 * (g : ℝ) * (N : ℝ)) * (vecMax hN v / vecMin hN v)
    ∀ (m : ℕ) {t : ℝ} (_ht0 : 0 ≤ t) (_ht1 : t < 1),
      0 ≤ (transferOp g φ)^[m] (fun _ => 1) t ∧
      (transferOp g φ)^[m] (fun _ => 1) t ≤ R ^ m * (vecMax hN v / vecMin hN v) := by
  intro R
  have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hvmin_pos : 0 < vecMin hN v := vecMin_pos hN hv
  have hvmax_pos : 0 < vecMax hN v := vecMax_pos hN hv
  have hL_nn : 0 ≤ L_φ := by
    have h := hφ_lip 0 1 le_rfl (by norm_num) (by norm_num) le_rfl
    have habs : |(0 : ℝ) - 1| = 1 := by norm_num
    rw [habs, mul_one] at h
    exact le_trans (abs_nonneg _) h
  have hR_nn : 0 ≤ R := by dsimp [R]; positivity
  set φ_ub : Fin N → Fin g → ℝ := fun j r => φ (preimageMid g N j r) + L_φ / (2 * (g : ℝ) * (N : ℝ))
  refine transferOp_iter_le hg hN hφ_nn hφ_lip (fun _ _ => le_rfl) hv hR_nn ?_
  intro j
  rw [upperMatrix_mulVec]
  have hsplit : (1 / (g : ℝ)) * ∑ r : Fin g, φ_ub j r * v (preimageBin g N hg j r) =
      (midpointMatrix g N hg φ *ᵥ v) j +
      (L_φ / (2 * (g : ℝ) * (N : ℝ))) * ((1 / (g : ℝ)) * ∑ r : Fin g, v (preimageBin g N hg j r)) := by
    unfold midpointMatrix
    rw [upperMatrix_mulVec]
    dsimp [φ_ub]
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hsplit]
  have havg : (1 / (g : ℝ)) * ∑ r : Fin g, v (preimageBin g N hg j r) ≤ vecMax hN v := by
    calc (1 / (g : ℝ)) * ∑ r : Fin g, v (preimageBin g N hg j r)
        ≤ (1 / (g : ℝ)) * ∑ _r : Fin g, vecMax hN v := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum fun r _ => le_vecMax hN v _
      _ = vecMax hN v := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hgpos.ne']
  have hvmax_le : vecMax hN v ≤ (vecMax hN v / vecMin hN v) * v j := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hvmin_pos]
    exact mul_le_mul_of_nonneg_left (vecMin_le hN v j) hvmax_pos.le
  have herr : (L_φ / (2 * (g : ℝ) * (N : ℝ))) *
      ((1 / (g : ℝ)) * ∑ r : Fin g, v (preimageBin g N hg j r)) ≤
      (L_φ / (2 * (g : ℝ) * (N : ℝ))) * ((vecMax hN v / vecMin hN v) * v j) :=
    mul_le_mul_of_nonneg_left (le_trans havg hvmax_le) (by positivity)
  have hM := hMv j
  dsimp [R]
  linarith

end Discretization

/-! ## Section 3: Rational Interval Bounds for `cos`, `sin`, `|cos|`, `|sin|`, and `π` -/

section RationalTrigBounds

/-- Rational interval for `π`: `3.141592 ≤ π ≤ 3.141593` (from Mathlib's `pi_gt_d6`/`pi_lt_d6`). -/
theorem pi_mem_Icc_rat :
    (3141592 / 1000000 : ℝ) ≤ Real.pi ∧ Real.pi ≤ (3141593 / 1000000 : ℝ) := by
  constructor
  · linarith [Real.pi_gt_d6]
  · linarith [Real.pi_lt_d6]

/-- Helper: if `f 0 = 0` and `0 ≤ f' t` for all `t ∈ [0, x]`, then `0 ≤ f x`. -/
private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hf0 : f 0 = 0) (hderiv : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t)
    (hf'_nn : ∀ t, 0 ≤ t → 0 ≤ f' t) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht0 : 0 ≤ t := interior_subset ht
        rw [(hderiv t ht0).deriv]
        exact hf'_nn t ht0)
  have := hmono (Set.mem_Ici.2 le_rfl) hx hx
  rwa [hf0] at this

private lemma hasDerivAt_pow_div (k : ℕ) (c : ℝ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ (k + 1) / c) (((k + 1 : ℕ) : ℝ) * t ^ k / c) t := by
  simpa using (hasDerivAt_pow (k + 1) t).div_const c

lemma sin_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have h := nonneg_of_deriv_nonneg (f := fun t => t - Real.sin t) (f' := fun t => 1 - Real.cos t) hx
    (by simp) (fun t _ => (hasDerivAt_id' t).sub (Real.hasDerivAt_sin t))
    (fun t _ => by linarith [Real.cos_le_one t])
  linarith

lemma cos_ge_taylor2 {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h := nonneg_of_deriv_nonneg (f := fun t => Real.cos t - (1 - t ^ 2 / 2))
    (f' := fun t => t - Real.sin t) hx (by simp)
    (fun t _ => by
      have h1 := (Real.hasDerivAt_cos t).sub ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow_div 1 2 t))
      convert h1 using 1; norm_num; ring)
    (fun t ht => by linarith [sin_le_self_of_nonneg ht])
  linarith

lemma sin_ge_taylor3 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := nonneg_of_deriv_nonneg (f := fun t => Real.sin t - (t - t ^ 3 / 6))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2)) hx (by simp)
    (fun t _ => by
      have h1 := (Real.hasDerivAt_sin t).sub ((hasDerivAt_id' t).sub (hasDerivAt_pow_div 2 6 t))
      convert h1 using 1; norm_num; ring)
    (fun t ht => by linarith [cos_ge_taylor2 ht])
  linarith

lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_deriv_nonneg (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6)) hx (by simp)
    (fun t _ => by
      have h1 := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow_div 1 2 t)).add
        (hasDerivAt_pow_div 3 24 t)).sub (Real.hasDerivAt_cos t)
      convert h1 using 1; norm_num; ring)
    (fun t ht => by linarith [sin_ge_taylor3 ht])
  linarith

lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_deriv_nonneg (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) hx (by simp)
    (fun t _ => by
      have h1 := (((hasDerivAt_id' t).sub (hasDerivAt_pow_div 2 6 t)).add
        (hasDerivAt_pow_div 4 120 t)).sub (Real.hasDerivAt_sin t)
      convert h1 using 1; norm_num; ring)
    (fun t ht => by linarith [cos_le_taylor4 ht])
  linarith

lemma cos_ge_taylor6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) hx (by simp)
    (fun t _ => by
      have h1 := (Real.hasDerivAt_cos t).sub
        ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow_div 1 2 t)).add
          (hasDerivAt_pow_div 3 24 t)).sub (hasDerivAt_pow_div 5 720 t))
      convert h1 using 1; norm_num; ring)
    (fun t ht => by linarith [sin_le_taylor5 ht])
  linarith

lemma sin_ge_taylor7 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) hx (by simp)
    (fun t _ => by
      have h1 := (Real.hasDerivAt_sin t).sub
        ((((hasDerivAt_id' t).sub (hasDerivAt_pow_div 2 6 t)).add
          (hasDerivAt_pow_div 4 120 t)).sub (hasDerivAt_pow_div 6 5040 t))
      convert h1 using 1; norm_num; ring)
    (fun t ht => by linarith [cos_ge_taylor6 ht])
  linarith

lemma cos_le_taylor8 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)) hx (by simp)
    (fun t _ => by
      have h1 := (((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow_div 1 2 t)).add
        (hasDerivAt_pow_div 3 24 t)).sub (hasDerivAt_pow_div 5 720 t)).add
        (hasDerivAt_pow_div 7 40320 t)).sub (Real.hasDerivAt_cos t)
      convert h1 using 1; norm_num; ring)
    (fun t ht => by linarith [sin_ge_taylor7 ht])
  linarith

lemma sin_le_taylor9 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t)
    (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t) hx (by simp)
    (fun t _ => by
      have h1 := (((((hasDerivAt_id' t).sub (hasDerivAt_pow_div 2 6 t)).add
        (hasDerivAt_pow_div 4 120 t)).sub (hasDerivAt_pow_div 6 5040 t)).add
        (hasDerivAt_pow_div 8 362880 t)).sub (Real.hasDerivAt_sin t)
      convert h1 using 1; norm_num; ring)
    (fun t ht => by linarith [cos_le_taylor8 ht])
  linarith

/-- Degree-10 Taylor lower bound for `cos x`, valid for **all** `x : ℝ` (by evenness). -/
theorem cos_ge_taylor10 (x : ℝ) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 ≤ Real.cos x := by
  have hnn : ∀ y : ℝ, 0 ≤ y →
      1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320 - y ^ 10 / 3628800 ≤ Real.cos y := by
    intro y hy
    have h := nonneg_of_deriv_nonneg
      (f := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800))
      (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t) hy (by simp)
      (fun t _ => by
        have h1 := (Real.hasDerivAt_cos t).sub
          ((((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow_div 1 2 t)).add
            (hasDerivAt_pow_div 3 24 t)).sub (hasDerivAt_pow_div 5 720 t)).add
            (hasDerivAt_pow_div 7 40320 t)).sub (hasDerivAt_pow_div 9 3628800 t))
        convert h1 using 1; norm_num; ring)
      (fun t ht => by linarith [sin_le_taylor9 ht])
    linarith
  have h := hnn |x| (abs_nonneg x)
  rw [Real.cos_abs] at h
  have h2 : |x| ^ 2 = x ^ 2 := sq_abs x
  have h4 : |x| ^ 4 = x ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, h2, ← pow_mul]
  have h6 : |x| ^ 6 = x ^ 6 := by rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, h2, ← pow_mul]
  have h8 : |x| ^ 8 = x ^ 8 := by rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, h2, ← pow_mul]
  have h10 : |x| ^ 10 = x ^ 10 := by rw [show (10 : ℕ) = 2 * 5 by norm_num, pow_mul, h2, ← pow_mul]
  rwa [h2, h4, h6, h8, h10] at h

/-- Degree-11 Taylor lower bound for `sin x`, valid for all `x ≥ 0`. -/
theorem sin_ge_taylor11 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 ≤
      Real.sin x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800)) hx (by simp)
    (fun t _ => by
      have h1 := (Real.hasDerivAt_sin t).sub
        ((((((hasDerivAt_id' t).sub (hasDerivAt_pow_div 2 6 t)).add
          (hasDerivAt_pow_div 4 120 t)).sub (hasDerivAt_pow_div 6 5040 t)).add
          (hasDerivAt_pow_div 8 362880 t)).sub (hasDerivAt_pow_div 10 39916800 t))
      convert h1 using 1; norm_num; ring)
    (fun t _ => by linarith [cos_ge_taylor10 t])
  linarith

/-- Degree-12 Taylor upper bound for `cos x`, valid for **all** `x : ℝ` (by evenness). -/
theorem cos_le_taylor12 (x : ℝ) :
    Real.cos x ≤
      1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 +
        x ^ 12 / 479001600 := by
  have hnn : ∀ y : ℝ, 0 ≤ y →
      Real.cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320 - y ^ 10 / 3628800 +
        y ^ 12 / 479001600 := by
    intro y hy
    have h := nonneg_of_deriv_nonneg
      (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800 + t ^ 12 / 479001600) - Real.cos t)
      (f' := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800)) hy (by simp)
      (fun t _ => by
        have h1 := (((((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow_div 1 2 t)).add
          (hasDerivAt_pow_div 3 24 t)).sub (hasDerivAt_pow_div 5 720 t)).add
          (hasDerivAt_pow_div 7 40320 t)).sub (hasDerivAt_pow_div 9 3628800 t)).add
          (hasDerivAt_pow_div 11 479001600 t)).sub (Real.hasDerivAt_cos t)
        convert h1 using 1; norm_num; ring)
      (fun t ht => by linarith [sin_ge_taylor11 ht])
    linarith
  have h := hnn |x| (abs_nonneg x)
  rw [Real.cos_abs] at h
  have h2 : |x| ^ 2 = x ^ 2 := sq_abs x
  have h4 : |x| ^ 4 = x ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, h2, ← pow_mul]
  have h6 : |x| ^ 6 = x ^ 6 := by rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, h2, ← pow_mul]
  have h8 : |x| ^ 8 = x ^ 8 := by rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, h2, ← pow_mul]
  have h10 : |x| ^ 10 = x ^ 10 := by rw [show (10 : ℕ) = 2 * 5 by norm_num, pow_mul, h2, ← pow_mul]
  have h12 : |x| ^ 12 = x ^ 12 := by rw [show (12 : ℕ) = 2 * 6 by norm_num, pow_mul, h2, ← pow_mul]
  rwa [h2, h4, h6, h8, h10, h12] at h

/-- Degree-13 Taylor upper bound for `sin x`, valid for all `x ≥ 0`. -/
theorem sin_le_taylor13 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤
      x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 +
        x ^ 13 / 6227020800 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800 + t ^ 13 / 6227020800) - Real.sin t)
    (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800 + t ^ 12 / 479001600) - Real.cos t) hx (by simp)
    (fun t _ => by
      have h1 := (((((((hasDerivAt_id' t).sub (hasDerivAt_pow_div 2 6 t)).add
        (hasDerivAt_pow_div 4 120 t)).sub (hasDerivAt_pow_div 6 5040 t)).add
        (hasDerivAt_pow_div 8 362880 t)).sub (hasDerivAt_pow_div 10 39916800 t)).add
        (hasDerivAt_pow_div 12 6227020800 t)).sub (Real.hasDerivAt_sin t)
      convert h1 using 1; norm_num; ring)
    (fun t _ => by linarith [cos_le_taylor12 t])
  linarith

/-- Rational Taylor polynomials for `cos` (degrees 10 and 12) and `sin` (degrees 11 and 13). -/
noncomputable def cosLo (x : ℝ) : ℝ :=
  1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800

noncomputable def cosHi (x : ℝ) : ℝ :=
  cosLo x + x ^ 12 / 479001600

noncomputable def sinLo (x : ℝ) : ℝ :=
  x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800

noncomputable def sinHi (x : ℝ) : ℝ :=
  sinLo x + x ^ 13 / 6227020800

/-- **Rational interval bound for `cos x`** given `x ∈ [a, b]` (usable directly by `norm_num`):
evaluates `cosLo`/`cosHi` at the midpoint `m = (a + b) / 2` and adds the 1-Lipschitz radius `(b - a) / 2`. -/
theorem cos_mem_Icc_of_mem_Icc {x a b : ℝ} (hxa : a ≤ x) (hxb : x ≤ b) :
    let m := (a + b) / 2
    let r := (b - a) / 2
    cosLo m - r ≤ Real.cos x ∧ Real.cos x ≤ cosHi m + r := by
  intro m r
  have hlip : |Real.cos x - Real.cos m| ≤ r := by
    have h1 := Real.abs_cos_sub_cos_le x m
    have h2 : |x - m| ≤ r := by
      rw [abs_le]; dsimp [m, r]; constructor <;> linarith
    exact le_trans h1 h2
  have hlo : cosLo m ≤ Real.cos m := cos_ge_taylor10 m
  have hhi : Real.cos m ≤ cosHi m := cos_le_taylor12 m
  have hsub := abs_le.1 hlip
  constructor <;> linarith

/-- **Rational interval bound for `sin x`** given `0 ≤ a ≤ x ≤ b` (usable directly by `norm_num`). -/
theorem sin_mem_Icc_of_mem_Icc_nonneg {x a b : ℝ} (ha : 0 ≤ a) (hxa : a ≤ x) (hxb : x ≤ b) :
    let m := (a + b) / 2
    let r := (b - a) / 2
    sinLo m - r ≤ Real.sin x ∧ Real.sin x ≤ sinHi m + r := by
  intro m r
  have hm : 0 ≤ m := by dsimp [m]; linarith
  have hlip : |Real.sin x - Real.sin m| ≤ r := by
    have h1 := Real.abs_sin_sub_sin_le x m
    have h2 : |x - m| ≤ r := by
      rw [abs_le]; dsimp [m, r]; constructor <;> linarith
    exact le_trans h1 h2
  have hlo : sinLo m ≤ Real.sin m := sin_ge_taylor11 hm
  have hhi : Real.sin m ≤ sinHi m := sin_le_taylor13 hm
  have hsub := abs_le.1 hlip
  constructor <;> linarith

/-- **Rational interval bound for `|cos x|`** given `x ∈ [a, b]` (usable by `norm_num`). -/
theorem abs_cos_le_of_mem_Icc {x a b B : ℝ} (hxa : a ≤ x) (hxb : x ≤ b)
    (h1 : cosHi ((a + b) / 2) + (b - a) / 2 ≤ B)
    (h2 : -(cosLo ((a + b) / 2) - (b - a) / 2) ≤ B) :
    |Real.cos x| ≤ B := by
  obtain ⟨hlo, hhi⟩ := cos_mem_Icc_of_mem_Icc hxa hxb
  rw [abs_le]
  constructor <;> linarith

/-- **Rational interval bound for `|sin x|`** given `0 ≤ a ≤ x ≤ b` (usable by `norm_num`). -/
theorem abs_sin_le_of_mem_Icc_nonneg {x a b B : ℝ} (ha : 0 ≤ a) (hxa : a ≤ x) (hxb : x ≤ b)
    (h1 : sinHi ((a + b) / 2) + (b - a) / 2 ≤ B)
    (h2 : -(sinLo ((a + b) / 2) - (b - a) / 2) ≤ B) :
    |Real.sin x| ≤ B := by
  obtain ⟨hlo, hhi⟩ := sin_mem_Icc_of_mem_Icc_nonneg ha hxa hxb
  rw [abs_le]
  constructor <;> linarith

/-- **Range reduction for `cos` and `sin`**: shifting by integer multiples of `2π` preserves
`cos` and `sin`. -/
lemma cos_sub_two_pi_mul_int (x : ℝ) (k : ℤ) :
    Real.cos (x - (k : ℝ) * (2 * Real.pi)) = Real.cos x := by
  rw [sub_eq_add_neg, show -((k : ℝ) * (2 * Real.pi)) = ((-k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
  exact Real.cos_add_int_mul_two_pi x (-k)

lemma sin_sub_two_pi_mul_int (x : ℝ) (k : ℤ) :
    Real.sin (x - (k : ℝ) * (2 * Real.pi)) = Real.sin x := by
  rw [sub_eq_add_neg, show -((k : ℝ) * (2 * Real.pi)) = ((-k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
  exact Real.sin_add_int_mul_two_pi x (-k)

/-- **Rational modulus bound for a weighted trigonometric sum**:
if `|z.re| ≤ R` and `|z.im| ≤ I` with `0 ≤ B` and `R ^ 2 + I ^ 2 ≤ B ^ 2`, then `‖z‖ ≤ B`.
Directly bridges rational interval bounds on `cos`/`sin` to upper bounds on `φ_D(t)` via `norm_num`. -/
theorem norm_complex_le_of_re_im {z : ℂ} {R I B : ℝ} (hB : 0 ≤ B)
    (hre : |z.re| ≤ R) (him : |z.im| ≤ I) (hsq : R ^ 2 + I ^ 2 ≤ B ^ 2) :
    ‖z‖ ≤ B := by
  have hre2 : z.re ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs z.re]; exact pow_le_pow_left₀ (abs_nonneg _) hre 2
  have him2 : z.im ^ 2 ≤ I ^ 2 := by
    rw [← sq_abs z.im]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
  rw [Complex.norm_def, Real.sqrt_le_iff]
  refine ⟨hB, ?_⟩
  rw [Complex.normSq_apply]
  nlinarith

end RationalTrigBounds

/-! ## Axiom Audit -/

#print axioms mulVec_pow_le
#print axioms matrix_pow_infNorm_le
#print axioms matrix_pow_infNorm_le_cwUpper
#print axioms collatz_wielandt_eigenvalue
#print axioms collatz_wielandt_eigenvalue_cwUpper
#print axioms collatz_wielandt_gelfand
#print axioms transferOp_step_le
#print axioms transferOp_iter_le
#print axioms transferOp_iter_midpoint_err
#print axioms pi_mem_Icc_rat
#print axioms cos_ge_taylor10
#print axioms cos_le_taylor12
#print axioms sin_ge_taylor11
#print axioms sin_le_taylor13
#print axioms cos_mem_Icc_of_mem_Icc
#print axioms sin_mem_Icc_of_mem_Icc_nonneg
#print axioms abs_cos_le_of_mem_Icc
#print axioms abs_sin_le_of_mem_Icc_nonneg
#print axioms norm_complex_le_of_re_im

end DigitSums.CollatzWielandt
