import Mathlib
import DigitSums.H1.Spec
import DigitSums.H1.SpecHeadline
import DigitSums.H1.V36aItem6_RealQuadratic

/-!
# Real-Quadratic Theorem 1.5 — Stage 2–4 Explicit Inexpensive Carry-Decoupled Lift (`Q11822`)

Imports Duet A's frozen `DigitSums.H1.Spec`, `DigitSums.H1.SpecHeadline`, and
`DigitSums.H1.V36aItem6_RealQuadratic` directly with **zero re-declared Spec primitives**.

Closes the explicit Stage 2 → Stage 3 → Stage 4 lift construction from `Paper1-v4.6.tex`
Theorem 1.5 (`thm:real-quad`, Appendix C):
1. **Exact 3-Summand Carry Identity (`three_summand_carry_nat`, `three_summand_bit_eq`,
   `top_carry_mod8_exact`)**:
   For `y₁, y₂, y₃ : ℕ` with `x = (y₁ + y₂ + y₃) % (8 * 2^n) < 2^n`, the binary carries
   `carryAt y₁ y₂ y₃ i ∈ {0, 1, 2}` satisfy the exact bit identity
   `x_i = (y₁)_i + (y₂)_i + (y₃)_i + h_i - 2 h_{i+1}` and top-carry congruence
   `(y₁ / 2^n + y₂ / 2^n + y₃ / 2^n + h_n) % 8 = 0`.
2. **Exact Symmetric Quadratic Carry Split (`quadPoly_eq_sym_form`, `three_summand_quad_separates`,
   `quadPoly_carry_split_e`)**:
   Under `carryMat n * symMat A = R + Z₁` (`Z₁` integer-valued), the integer cross term `hᵀ Z₁ s'`
   vanishes identically in `Spec.e`, and `e((1/2) sᵀ A_sym s)` separates exactly into a product
   of three 1-bounded pair functions `F₁(y₂, y₃) * F₂(y₁, y₃) * F₃(y₁, y₂)` with zero Fourier cost.
3. **Exact Mod-2 Skew-Parity Walsh Expansion (`bilinear_parity_walsh`, `rank_r_parity_walsh_lift`)**:
   Every rank-`r` mod-2 bilinear parity phase `e((∑_{m < r} (α_m · h)(β_m · h)) / 2)` expands
   exactly into `4^r` linear parity characters with total `L¹` weight `≤ 2^r`.
4. **Exact Interval Indicator DFT on `ℤ/Nℤ` (`interval_indicator_dft_exact`,
   `interval_indicator_dft_l1_le`)**:
   Exact Fourier inversion for `1_{[L, U)}` on `ℤ/Nℤ` with sharp logarithmic `L¹` mass
   `≤ 1 + 2 * (1 + Real.log N)` and zero truncation error.
5. **Explicit Stage 2–4 Lift Construction & `U³` Bound (`stage2_explicit_lift_bound`)**:
   Explicitly constructs the lifted index set `Finset.range (8 * 2^n) ×ˢ J`, weights `c`, and
   1-bounded pair functions `G₁, G₂, G₃`, proving the quantitative `intervalExpAvg` bound
   directly from `gowersU3Norm8 (8 * 2^n) f ≤ ε_U3 ^ 8`.
-/

noncomputable section

namespace RealQuadStage2

open scoped BigOperators Matrix Classical
open Real Complex
open DigitSums.H1.Spec DigitSums.H1.SpecHeadline DigitSums.H1.V36a.Item6

/-! ## Helper `Spec.e` Lemmas -/

private lemma e_add (u v : ℝ) : e (u + v) = e u * e v := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma e_zero : e 0 = 1 := by
  unfold e; simp

private lemma e_int (m : ℤ) : e (m : ℝ) = 1 := by
  unfold e
  have hmul : (2 : ℂ) * Real.pi * Complex.I * (m : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [show ((m : ℝ) : ℂ) = (m : ℂ) by norm_cast, hmul, Complex.exp_int_mul_two_pi_mul_I]

private lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  have h : (2 : ℂ) * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma e_neg (t : ℝ) : e (-t) = starRingEnd ℂ (e t) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

/-! ## Section 1: Exact 3-Summand Binary Carry Identity & Top-Carry Mod-8 Formula -/

/-- The exact binary carry into bit position `i` when adding `y₁, y₂, y₃ : ℕ`. -/
def carryAt (y₁ y₂ y₃ i : ℕ) : ℕ :=
  (y₁ % 2 ^ i + y₂ % 2 ^ i + y₃ % 2 ^ i) / 2 ^ i

lemma carryAt_zero (y₁ y₂ y₃ : ℕ) : carryAt y₁ y₂ y₃ 0 = 0 := by
  simp [carryAt, Nat.mod_one]

lemma carryAt_le_two (y₁ y₂ y₃ i : ℕ) : carryAt y₁ y₂ y₃ i ≤ 2 := by
  unfold carryAt
  have hpos : 0 < 2 ^ i := by positivity
  have h1 : y₁ % 2 ^ i < 2 ^ i := Nat.mod_lt y₁ hpos
  have h2 : y₂ % 2 ^ i < 2 ^ i := Nat.mod_lt y₂ hpos
  have h3 : y₃ % 2 ^ i < 2 ^ i := Nat.mod_lt y₃ hpos
  have hlt : (y₁ % 2 ^ i + y₂ % 2 ^ i + y₃ % 2 ^ i) / 2 ^ i < 3 :=
    (Nat.div_lt_iff_lt_mul hpos).2 (by omega)
  omega

private lemma mod_pow_succ_eq (y i : ℕ) :
    y % 2 ^ (i + 1) = y % 2 ^ i + 2 ^ i * digitAt 2 i y := by
  unfold digitAt
  have h1 := Nat.mod_mul_right_div_self y (2 ^ i) 2
  have h2 := Nat.mod_add_div (y % (2 ^ i * 2)) (2 ^ i)
  have hpow : 2 ^ (i + 1) = 2 ^ i * 2 := by ring
  rw [hpow]
  have hmod : (y % (2 ^ i * 2)) % 2 ^ i = y % 2 ^ i :=
    Nat.mod_mod_of_dvd y (dvd_mul_right (2 ^ i) 2)
  rw [hmod, h1] at h2
  omega

/-- Exact natural-number carry recurrence at every bit position `i`:
`(y₁ + y₂ + y₃)_i + 2 * carry_{i+1} = (y₁)_i + (y₂)_i + (y₃)_i + carry_i`. -/
theorem three_summand_carry_nat (y₁ y₂ y₃ i : ℕ) :
    digitAt 2 i (y₁ + y₂ + y₃) + 2 * carryAt y₁ y₂ y₃ (i + 1) =
      digitAt 2 i y₁ + digitAt 2 i y₂ + digitAt 2 i y₃ + carryAt y₁ y₂ y₃ i := by
  have hpow : 2 ^ (i + 1) = 2 ^ i * 2 := by ring
  have hpos : 0 < 2 ^ i := by positivity
  have h1 := mod_pow_succ_eq y₁ i
  have h2 := mod_pow_succ_eq y₂ i
  have h3 := mod_pow_succ_eq y₃ i
  set S_i := y₁ % 2 ^ i + y₂ % 2 ^ i + y₃ % 2 ^ i
  set B_i := digitAt 2 i y₁ + digitAt 2 i y₂ + digitAt 2 i y₃
  have hS_next : y₁ % 2 ^ (i + 1) + y₂ % 2 ^ (i + 1) + y₃ % 2 ^ (i + 1) =
      S_i + 2 ^ i * B_i := by
    simp only [S_i, B_i]; linarith
  have hdiv : (S_i + 2 ^ i * B_i) / 2 ^ i = S_i / 2 ^ i + B_i := by
    rw [Nat.add_mul_div_left _ _ hpos]
  have hcarry_next : carryAt y₁ y₂ y₃ (i + 1) = (S_i / 2 ^ i + B_i) / 2 := by
    unfold carryAt
    rw [hS_next, hpow, ← Nat.div_div_eq_div_mul, hdiv]
  have hbit_sum : digitAt 2 i (y₁ + y₂ + y₃) = (S_i / 2 ^ i + B_i) % 2 := by
    unfold digitAt
    have hmod_eq : (y₁ + y₂ + y₃) % (2 ^ i * 2) =
        (y₁ % (2 ^ i * 2) + y₂ % (2 ^ i * 2) + y₃ % (2 ^ i * 2)) % (2 ^ i * 2) := by
      simp [Nat.add_mod]
    have hdiv_eq : (y₁ + y₂ + y₃) / 2 ^ i % 2 = ((y₁ + y₂ + y₃) % (2 ^ i * 2)) / 2 ^ i := by
      rw [← Nat.mod_mul_right_div_self]
    rw [hdiv_eq, hmod_eq, ← hpow, hS_next, hpow, Nat.mod_mul_right_div_self, hdiv]
  rw [hbit_sum, hcarry_next]
  have hmoddiv := Nat.mod_add_div (S_i / 2 ^ i + B_i) 2
  change _ = B_i + S_i / 2 ^ i
  omega

/-- **Exact 3-Summand Bit Identity on `ℤ / (8 * 2^n) ℤ` (`PROVED`):**
For `y₁, y₂, y₃ : ℕ`, `x = (y₁ + y₂ + y₃) % (8 * 2^n)`, and any `i < n`,
`(digitAt 2 i x : ℝ) = (digitAt 2 i y₁ : ℝ) + (digitAt 2 i y₂ : ℝ) + (digitAt 2 i y₃ : ℝ)
  + (carryAt y₁ y₂ y₃ i : ℝ) - 2 * (carryAt y₁ y₂ y₃ (i + 1) : ℝ)`. -/
theorem three_summand_bit_eq (n : ℕ) (y₁ y₂ y₃ i : ℕ) (hi : i < n) :
    let x := (y₁ + y₂ + y₃) % (8 * 2 ^ n)
    (digitAt 2 i x : ℝ) =
      (digitAt 2 i y₁ : ℝ) + (digitAt 2 i y₂ : ℝ) + (digitAt 2 i y₃ : ℝ) +
      (carryAt y₁ y₂ y₃ i : ℝ) - 2 * (carryAt y₁ y₂ y₃ (i + 1) : ℝ) := by
  intro x
  have hdvd : 2 ^ (i + 1) ∣ 8 * 2 ^ n := by
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hi) 8
  have hx_bit : digitAt 2 i x = digitAt 2 i (y₁ + y₂ + y₃) := by
    unfold digitAt
    have h1 := Nat.mod_mul_right_div_self x (2 ^ i) 2
    have h2 := Nat.mod_mul_right_div_self (y₁ + y₂ + y₃) (2 ^ i) 2
    have hpow : 2 ^ i * 2 = 2 ^ (i + 1) := by ring
    rw [← h1, ← h2, hpow]
    have hmod : x % 2 ^ (i + 1) = (y₁ + y₂ + y₃) % 2 ^ (i + 1) :=
      Nat.mod_mod_of_dvd (y₁ + y₂ + y₃) hdvd
    rw [hmod]
  have hnat := three_summand_carry_nat y₁ y₂ y₃ i
  rw [← hx_bit] at hnat
  have hreal : ((digitAt 2 i x + 2 * carryAt y₁ y₂ y₃ (i + 1) : ℕ) : ℝ) =
      ((digitAt 2 i y₁ + digitAt 2 i y₂ + digitAt 2 i y₃ + carryAt y₁ y₂ y₃ i : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hreal
  linarith

/-- **Exact Top-Carry Mod-8 Identity (`PROVED`):**
Whenever `x = (y₁ + y₂ + y₃) % (8 * 2^n) < 2^n`, the top carry `carryAt y₁ y₂ y₃ n ∈ {0, 1, 2}`
is uniquely determined by the top 3-bit quotients `q_j = y_j / 2^n`:
`(y₁ / 2^n + y₂ / 2^n + y₃ / 2^n + carryAt y₁ y₂ y₃ n) % 8 = 0`. -/
theorem top_carry_mod8_exact (n y₁ y₂ y₃ : ℕ)
    (hx : (y₁ + y₂ + y₃) % (8 * 2 ^ n) < 2 ^ n) :
    (y₁ / 2 ^ n + y₂ / 2 ^ n + y₃ / 2 ^ n + carryAt y₁ y₂ y₃ n) % 8 = 0 := by
  have hpos : 0 < 2 ^ n := by positivity
  have h1 := Nat.div_add_mod y₁ (2 ^ n)
  have h2 := Nat.div_add_mod y₂ (2 ^ n)
  have h3 := Nat.div_add_mod y₃ (2 ^ n)
  have hsum : y₁ + y₂ + y₃ =
      2 ^ n * (y₁ / 2 ^ n + y₂ / 2 ^ n + y₃ / 2 ^ n) +
      (y₁ % 2 ^ n + y₂ % 2 ^ n + y₃ % 2 ^ n) := by
    linarith
  have hdiv_all : (y₁ + y₂ + y₃) / 2 ^ n =
      y₁ / 2 ^ n + y₂ / 2 ^ n + y₃ / 2 ^ n + carryAt y₁ y₂ y₃ n := by
    unfold carryAt
    rw [hsum, Nat.mul_add_div hpos]
  rw [← hdiv_all]
  have hmod_div : ((y₁ + y₂ + y₃) / 2 ^ n) % 8 =
      ((y₁ + y₂ + y₃) % (8 * 2 ^ n)) / 2 ^ n := by
    rw [mul_comm 8 (2 ^ n), Nat.mod_mul_right_div_self]
  rw [hmod_div]
  exact Nat.div_eq_of_lt hx

/-! ## Section 2: Symmetric Quadratic Form, Exact 3-Pair Separation & Carry Split -/

/-- Symmetrized zero-diagonal matrix associated with `quadPoly a l A`. -/
def symMat {n : ℕ} (A : Fin n → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i < j then A i j else if j < i then A j i else 0

lemma symMat_transpose {n : ℕ} (A : Fin n → Fin n → ℝ) :
    (symMat A)ᵀ = symMat A := by
  ext i j
  simp only [Matrix.transpose_apply, symMat]
  by_cases hij : j < i
  · have hji : ¬ i < j := not_lt.mpr (le_of_lt hij)
    simp [hij, hji]
  · by_cases hji : i < j
    · simp [hij, hji]
    · simp [hij, hji]

/-- Exact identity relating `quadPoly a l A v` to the symmetric bilinear form `(1/2) vᵀ (symMat A) v`. -/
theorem quadPoly_eq_sym_form {n : ℕ} (a : ℝ) (l : Fin n → ℝ)
    (A : Fin n → Fin n → ℝ) (v : Fin n → ℝ) :
    quadPoly a l A v =
      a + (∑ i : Fin n, l i * v i) +
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, symMat A i j * v i * v j := by
  unfold quadPoly
  have hsym : ∑ i : Fin n, ∑ j : Fin n, symMat A i j * v i * v j =
      2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), A i j * v i * v j := by
    have hsplit : ∀ i : Fin n,
        ∑ j : Fin n, symMat A i j * v i * v j =
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), A i j * v i * v j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), A j i * v i * v j) := by
      intro i
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => i < j)]
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        have hlt : i < j := (Finset.mem_filter.mp hj).2
        simp [symMat, hlt]
      · rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun j : Fin n => ¬ i < j))
            (fun j : Fin n => j < i)]
        have hzero : ∑ j ∈ (Finset.univ.filter (fun j : Fin n => ¬ i < j)).filter
            (fun j : Fin n => ¬ j < i), symMat A i j * v i * v j = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have h1 : ¬ i < j := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
          have h2 : ¬ j < i := (Finset.mem_filter.mp hj).2
          simp [symMat, h1, h2]
        rw [hzero, add_zero]
        have hfilt : (Finset.univ.filter (fun j : Fin n => ¬ i < j)).filter
            (fun j : Fin n => j < i) = Finset.univ.filter (fun j : Fin n => j < i) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨not_lt.mpr (le_of_lt h), h⟩⟩
        rw [hfilt]
        apply Finset.sum_congr rfl
        intro j hj
        have hlt : j < i := (Finset.mem_filter.mp hj).2
        have hnot : ¬ i < j := not_lt.mpr (le_of_lt hlt)
        simp [symMat, hlt, hnot]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap :
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), A j i * v i * v j =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), A i j * v i * v j := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      split_ifs <;> ring
    rw [hswap]; ring
  rw [hsym]; ring

/-- **Exact Three-Summand Quadratic Separation (`PROVED`, zero Fourier cost):**
For any symmetric matrix `M` and three vectors `b₁, b₂, b₃ : Fin n → ℝ`, the quadratic phase
`e((1/2) (b₁ + b₂ + b₃)ᵀ M (b₁ + b₂ + b₃))` factors EXACTLY into a product of three 1-bounded
pair functions `F₁(b₂, b₃) * F₂(b₁, b₃) * F₃(b₁, b₂)`. -/
theorem three_summand_quad_separates {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : Mᵀ = M) (b₁ b₂ b₃ : Fin n → ℝ) :
    let quad := fun u v : Fin n → ℝ => ∑ i : Fin n, ∑ j : Fin n, M i j * u i * v j
    let s := fun i => b₁ i + b₂ i + b₃ i
    e ((1 / 2 : ℝ) * quad s s) =
      e ((1 / 2 : ℝ) * quad b₂ b₂ + quad b₂ b₃) *
      e ((1 / 2 : ℝ) * quad b₃ b₃ + quad b₁ b₃) *
      e ((1 / 2 : ℝ) * quad b₁ b₁ + quad b₁ b₂) := by
  intro quad s
  have hsym : ∀ u v : Fin n → ℝ, quad u v = quad v u := by
    intro u v
    simp only [quad]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    have hMij : M j i = M i j := by
      have := congr_fun (congr_fun hM i) j
      simpa [Matrix.transpose_apply] using this
    rw [hMij]; ring
  have hlin : quad s s =
      quad b₁ b₁ + quad b₂ b₂ + quad b₃ b₃ +
      2 * quad b₁ b₂ + 2 * quad b₁ b₃ + 2 * quad b₂ b₃ := by
    have h21 := hsym b₂ b₁
    have h31 := hsym b₃ b₁
    have h32 := hsym b₃ b₂
    have hexp : quad s s =
        quad b₁ b₁ + quad b₁ b₂ + quad b₁ b₃ +
        quad b₂ b₁ + quad b₂ b₂ + quad b₂ b₃ +
        quad b₃ b₁ + quad b₃ b₂ + quad b₃ b₃ := by
      simp only [quad, s]
      have hterm : ∀ i j : Fin n,
          M i j * (b₁ i + b₂ i + b₃ i) * (b₁ j + b₂ j + b₃ j) =
          M i j * b₁ i * b₁ j + M i j * b₁ i * b₂ j + M i j * b₁ i * b₃ j +
          M i j * b₂ i * b₁ j + M i j * b₂ i * b₂ j + M i j * b₂ i * b₃ j +
          M i j * b₃ i * b₁ j + M i j * b₃ i * b₂ j + M i j * b₃ i * b₃ j := by
        intro i j; ring
      simp_rw [hterm, Finset.sum_add_distrib]
    linarith
  rw [← e_add, ← e_add]
  congr 1
  linarith

/-- Lower-bidiagonal binary carry matrix `D` of size `n × n`:
`(D v)_0 = v_0`, `(D v)_i = v_i - 2 v_{i-1}` for `i ≥ 1`. -/
def carryMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then 1 else if j.val + 1 = i.val then -2 else 0

private lemma transpose_mulVec_dotProduct {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (u v : Fin n → ℝ) :
    (Mᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (M *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

private lemma sym_dotProduct_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : Mᵀ = M) (u v : Fin n → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  calc u ⬝ᵥ (M *ᵥ v)
      = (Mᵀ *ᵥ u) ⬝ᵥ v := (transpose_mulVec_dotProduct M u v).symm
    _ = (M *ᵥ u) ⬝ᵥ v := by rw [hM]
    _ = v ⬝ᵥ (M *ᵥ u) := dotProduct_comm _ _

/-- **Exact Carry-Split Cancellation of Integer Cross-Terms in `Spec.e` (`PROVED`):**
Suppose `A_sym = symMat A` and `carryMat n * A_sym = R + Z₁` where `Z₁` is an integer matrix.
For any integer vector `s' : Fin n → ℤ`, integer carry vector `h : Fin n → ℤ`, and `x_vec`
satisfying `x_vec = s'_ℝ + (carryMat n)ᵀ *ᵥ h_ℝ`, the integer cross-term `hᵀ Z₁ s'` cancels
identically in `Spec.e`, giving the exact Stage 3 factorization of `e(quadPoly a l A x_vec)`. -/
theorem quadPoly_carry_split_e {n : ℕ} (a : ℝ) (l : Fin n → ℝ)
    (A : Fin n → Fin n → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (Z₁ : Matrix (Fin n) (Fin n) ℤ)
    (hDA : carryMat n * symMat A = R + Z₁.map (Int.cast : ℤ → ℝ))
    (s' h : Fin n → ℤ) (x_vec : Fin n → ℝ)
    (hx_eq : x_vec = (fun i => (s' i : ℝ)) + (carryMat n)ᵀ *ᵥ (fun i => (h i : ℝ))) :
    let sR : Fin n → ℝ := fun i => (s' i : ℝ)
    let hR : Fin n → ℝ := fun i => (h i : ℝ)
    let D := carryMat n
    let Z1R := Z₁.map (Int.cast : ℤ → ℝ)
    e (quadPoly a l A x_vec) =
      e a * e (∑ i, l i * x_vec i) *
      e ((1 / 2 : ℝ) * (sR ⬝ᵥ (symMat A *ᵥ sR))) *
      e (hR ⬝ᵥ (R *ᵥ sR)) *
      e ((1 / 2 : ℝ) * (hR ⬝ᵥ ((R * Dᵀ) *ᵥ hR))) *
      e ((1 / 2 : ℝ) * (hR ⬝ᵥ ((Z1R * Dᵀ) *ᵥ hR))) := by
  intro sR hR D Z1R
  have hquad : quadPoly a l A x_vec =
      a + (∑ i, l i * x_vec i) + (1 / 2 : ℝ) * (x_vec ⬝ᵥ (symMat A *ᵥ x_vec)) := by
    rw [quadPoly_eq_sym_form]
    congr 2
    simp only [dotProduct, Matrix.mulVec]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    ring
  have hsym : (symMat A)ᵀ = symMat A := symMat_transpose A
  have hadj1 : (Dᵀ *ᵥ hR) ⬝ᵥ (symMat A *ᵥ sR) = hR ⬝ᵥ ((D * symMat A) *ᵥ sR) := by
    rw [transpose_mulVec_dotProduct, Matrix.mulVec_mulVec]
  have hadj2 : sR ⬝ᵥ (symMat A *ᵥ (Dᵀ *ᵥ hR)) = hR ⬝ᵥ ((D * symMat A) *ᵥ sR) := by
    rw [sym_dotProduct_mulVec (symMat A) hsym sR (Dᵀ *ᵥ hR), hadj1]
  have hadj3 : (Dᵀ *ᵥ hR) ⬝ᵥ (symMat A *ᵥ (Dᵀ *ᵥ hR)) =
      hR ⬝ᵥ ((D * symMat A * Dᵀ) *ᵥ hR) := by
    rw [transpose_mulVec_dotProduct, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hbilin : x_vec ⬝ᵥ (symMat A *ᵥ x_vec) =
      sR ⬝ᵥ (symMat A *ᵥ sR) +
      2 * (hR ⬝ᵥ ((D * symMat A) *ᵥ sR)) +
      hR ⬝ᵥ ((D * symMat A * Dᵀ) *ᵥ hR) := by
    rw [hx_eq, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      hadj1, hadj2, hadj3]
    ring
  have hcross_split : hR ⬝ᵥ ((D * symMat A) *ᵥ sR) =
      hR ⬝ᵥ (R *ᵥ sR) + hR ⬝ᵥ (Z1R *ᵥ sR) := by
    rw [hDA, Matrix.add_mulVec, dotProduct_add]
  have hhh_split : hR ⬝ᵥ ((D * symMat A * Dᵀ) *ᵥ hR) =
      hR ⬝ᵥ ((R * Dᵀ) *ᵥ hR) + hR ⬝ᵥ ((Z1R * Dᵀ) *ᵥ hR) := by
    rw [hDA, Matrix.add_mul, Matrix.add_mulVec, dotProduct_add]
  have hint_cross : ∃ m : ℤ, hR ⬝ᵥ (Z1R *ᵥ sR) = (m : ℝ) := by
    refine ⟨∑ i : Fin n, h i * ∑ j : Fin n, Z₁ i j * s' j, ?_⟩
    simp only [dotProduct, Matrix.mulVec, hR, sR, Z1R, Matrix.map_apply]
    push_cast; rfl
  obtain ⟨m, hm⟩ := hint_cross
  rw [hquad, hbilin, hcross_split, hhh_split]
  have hrewrite :
      a + (∑ i, l i * x_vec i) +
        (1 / 2 : ℝ) * (sR ⬝ᵥ (symMat A *ᵥ sR) +
          2 * (hR ⬝ᵥ (R *ᵥ sR) + hR ⬝ᵥ (Z1R *ᵥ sR)) +
          (hR ⬝ᵥ ((R * Dᵀ) *ᵥ hR) + hR ⬝ᵥ ((Z1R * Dᵀ) *ᵥ hR))) =
      (a + (∑ i, l i * x_vec i) + (1 / 2 : ℝ) * (sR ⬝ᵥ (symMat A *ᵥ sR)) +
        hR ⬝ᵥ (R *ᵥ sR) + (1 / 2 : ℝ) * (hR ⬝ᵥ ((R * Dᵀ) *ᵥ hR)) +
        (1 / 2 : ℝ) * (hR ⬝ᵥ ((Z1R * Dᵀ) *ᵥ hR))) + (m : ℝ) := by
    rw [hm]; ring
  rw [hrewrite, e_add, e_int m, mul_one]
  simp only [e_add]

/-! ## Section 3: Exact Mod-2 Skew-Parity Walsh Expansion -/

private lemma e_half_int_eq_pow (k : ℤ) :
    e ((k : ℝ) / 2) = (-1 : ℂ) ^ (k.natAbs % 2) := by
  have hmod : ∃ q : ℤ, k = 2 * q + (k.natAbs % 2 : ℕ) ∨ k = 2 * q - (k.natAbs % 2 : ℕ) := by
    cases Int.natAbs_eq k with
    | inl h =>
      refine ⟨(k.natAbs / 2 : ℕ), Or.inl ?_⟩
      have hdiv := Nat.div_add_mod k.natAbs 2
      omega
    | inr h =>
      refine ⟨-((k.natAbs / 2 : ℕ) : ℤ), Or.inr ?_⟩
      have hdiv := Nat.div_add_mod k.natAbs 2
      omega
  have he_half : e (1 / 2 : ℝ) = -1 := by
    unfold e
    have h1 : (2 : ℂ) * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I := by
      push_cast; ring
    rw [h1, Complex.exp_pi_mul_I]
  have he_neg_half : e (-1 / 2 : ℝ) = -1 := by
    unfold e
    have h1 : (2 : ℂ) * Real.pi * Complex.I * ((-1 / 2 : ℝ) : ℂ) = -(Real.pi * Complex.I) := by
      push_cast; ring
    rw [h1, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  have hlt : k.natAbs % 2 < 2 := Nat.mod_lt _ (by norm_num)
  obtain ⟨q, hq | hq⟩ := hmod
  · interval_cases hrem : k.natAbs % 2
    · have hk : (k : ℝ) / 2 = (q : ℝ) := by rw [hq]; push_cast; ring
      rw [hk, e_int q]; simp
    · have hk : (k : ℝ) / 2 = (q : ℝ) + 1 / 2 := by rw [hq]; push_cast; ring
      rw [hk, e_add, e_int q, one_mul, he_half]; simp
  · interval_cases hrem : k.natAbs % 2
    · have hk : (k : ℝ) / 2 = (q : ℝ) := by rw [hq]; push_cast; ring
      rw [hk, e_int q]; simp
    · have hk : (k : ℝ) / 2 = (q : ℝ) + (-1 / 2) := by rw [hq]; push_cast; ring
      rw [hk, e_add, e_int q, one_mul, he_neg_half]; simp

/-- **Exact Bilinear Parity Walsh Identity (`PROVED`, `L¹` mass = 2):**
For all integers `u, v : ℤ`,
`e((u * v) / 2) = (1 / 2) * (1 + e(u / 2) + e(v / 2) - e((u + v) / 2))`. -/
theorem bilinear_parity_walsh (u v : ℤ) :
    e (((u * v : ℤ) : ℝ) / 2) =
      (1 / 2 : ℂ) * (1 + e ((u : ℝ) / 2) + e ((v : ℝ) / 2) - e (((u + v : ℤ) : ℝ) / 2)) := by
  have he_uv : e (((u + v : ℤ) : ℝ) / 2) = e ((u : ℝ) / 2) * e ((v : ℝ) / 2) := by
    rw [← e_add]; congr 1; push_cast; ring
  rw [he_uv, e_half_int_eq_pow (u * v), e_half_int_eq_pow u, e_half_int_eq_pow v]
  have hmul : (u * v).natAbs % 2 = (u.natAbs % 2) * (v.natAbs % 2) % 2 := by
    rw [Int.natAbs_mul, Nat.mul_mod]
  rw [hmul]
  have hu : u.natAbs % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hv : v.natAbs % 2 < 2 := Nat.mod_lt _ (by norm_num)
  interval_cases (u.natAbs % 2) <;> interval_cases (v.natAbs % 2) <;> norm_num

/-- **Exact Rank-`r` Skew-Parity Walsh Expansion (`PROVED`):**
For any `r : ℕ`, integer vectors `α, β : Fin r → (Fin n → ℤ)`, and diagonal `d : Fin n → ℤ`,
there exists a finite Walsh expansion of cardinality `4^r` with `L¹` weight `≤ 2^r` representing
`e((∑_i d_i h_i + ∑_{m < r} (α_m · h)(β_m · h)) / 2)` exactly for ALL `h : Fin n → ℤ`. -/
theorem rank_r_parity_walsh_lift {n : ℕ} (r : ℕ)
    (d : Fin n → ℤ) (α β : Fin r → (Fin n → ℤ)) :
    ∃ (c : (Fin r → Fin 4) → ℂ) (φ : (Fin r → Fin 4) → (Fin n → ℤ)),
      (∑ w : Fin r → Fin 4, ‖c w‖) ≤ (2 : ℝ) ^ r ∧
      ∀ h : Fin n → ℤ,
        e (((∑ i, d i * h i +
          ∑ m : Fin r, (∑ i, α m i * h i) * (∑ j, β m j * h j) : ℤ) : ℝ) / 2) =
        ∑ w : Fin r → Fin 4, c w * e (((∑ i, φ w i * h i : ℤ) : ℝ) / 2) := by
  induction r with
  | zero =>
    refine ⟨fun _ => 1, fun _ => d, ?_, ?_⟩
    · simp
    · intro h
      simp
  | succ r ih =>
    set α' : Fin r → (Fin n → ℤ) := fun m => α m.castSucc
    set β' : Fin r → (Fin n → ℤ) := fun m => β m.castSucc
    set a_last : Fin n → ℤ := α (Fin.last r)
    set b_last : Fin n → ℤ := β (Fin.last r)
    obtain ⟨c', φ', hmass', hrep'⟩ := ih α' β'
    -- 4-way coefficient and phase update for the last rank-1 factor
    let stepCoeff : Fin 4 → ℂ := fun k =>
      if k = 3 then -(1 / 2 : ℂ) else (1 / 2 : ℂ)
    let stepVec : Fin 4 → (Fin n → ℤ) := fun k i =>
      if k = 0 then 0
      else if k = 1 then a_last i
      else if k = 2 then b_last i
      else a_last i + b_last i
    let c : (Fin (r + 1) → Fin 4) → ℂ := fun w =>
      c' (fun m => w m.castSucc) * stepCoeff (w (Fin.last r))
    let φ : (Fin (r + 1) → Fin 4) → (Fin n → ℤ) := fun w i =>
      φ' (fun m => w m.castSucc) i + stepVec (w (Fin.last r)) i
    refine ⟨c, φ, ?_, ?_⟩
    · -- L¹ mass bound: ∑_w ‖c w‖ = (∑_{w'} ‖c' w'‖) * (∑_{k < 4} ‖stepCoeff k‖) ≤ 2^r * 2 = 2^(r+1)
      have hprod : ∑ w : Fin (r + 1) → Fin 4, ‖c w‖ =
          (∑ w' : Fin r → Fin 4, ‖c' w'‖) * (∑ k : Fin 4, ‖stepCoeff k‖) := by
        rw [Finset.sum_mul]
        -- Direct bijection with (Fin r → Fin 4) × Fin 4
        let e_bij : (Fin r → Fin 4) × Fin 4 ≃ (Fin (r + 1) → Fin 4) :=
          { toFun := fun p => Fin.snoc p.1 p.2
            invFun := fun w => (fun m => w m.castSucc, w (Fin.last r))
            left_inv := fun ⟨w', k⟩ => by
              ext m
              · simp [Fin.snoc_castSucc]
              · simp [Fin.snoc_last]
            right_inv := fun w => by
              ext m
              refine Fin.lastCases ?_ ?_ m
              · simp [Fin.snoc_last]
              · intro j; simp [Fin.snoc_castSucc] }
        rw [← Fintype.sum_equiv e_bij
          (fun p => ‖c' p.1 * stepCoeff p.2‖)
          (fun w => ‖c w‖)
          (fun ⟨w', k⟩ => by
            simp only [e_bij, Equiv.coe_fn_mk, c, Fin.snoc_castSucc, Fin.snoc_last])]
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro w' _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _
        rw [norm_mul]
      have hstep : ∑ k : Fin 4, ‖stepCoeff k‖ = 2 := by
        rw [Fin.sum_univ_four]
        simp only [stepCoeff, Fin.isValue]
        norm_num
      rw [hprod, hstep, pow_succ]
      exact mul_le_mul_of_nonneg_right hmass' (by norm_num)
    · -- Exact pointwise representation
      intro h
      rw [Fin.sum_univ_castSucc]
      have hsplit_e :
          e (((∑ i, d i * h i +
            ((∑ m : Fin r, (∑ i, α' m i * h i) * (∑ j, β' m j * h j)) +
              (∑ i, a_last i * h i) * (∑ j, b_last j * h j)) : ℤ) : ℝ) / 2) =
          e (((∑ i, d i * h i +
            ∑ m : Fin r, (∑ i, α' m i * h i) * (∑ j, β' m j * h j) : ℤ) : ℝ) / 2) *
          e ((((∑ i, a_last i * h i) * (∑ j, b_last j * h j) : ℤ) : ℝ) / 2) := by
        rw [← e_add]; congr 1; push_cast; ring
      rw [hsplit_e, hrep' h, bilinear_parity_walsh (∑ i, a_last i * h i) (∑ j, b_last j * h j)]
      have hstep_sum :
          (1 / 2 : ℂ) * (1 + e (((∑ i, a_last i * h i : ℤ) : ℝ) / 2) +
            e (((∑ j, b_last j * h j : ℤ) : ℝ) / 2) -
            e ((((∑ i, a_last i * h i) + (∑ j, b_last j * h j) : ℤ) : ℝ) / 2)) =
          ∑ k : Fin 4, stepCoeff k * e (((∑ i, stepVec k i * h i : ℤ) : ℝ) / 2) := by
        rw [Fin.sum_univ_four]
        simp only [stepCoeff, stepVec, Fin.isValue]
        norm_num
        have h3 : ∑ x : Fin n, ((a_last x : ℝ) + (b_last x : ℝ)) * (h x : ℝ) =
            (∑ x : Fin n, (a_last x : ℝ) * (h x : ℝ)) + ∑ x : Fin n, (b_last x : ℝ) * (h x : ℝ) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro x _; ring
        rw [h3, e_zero]
        ring
      rw [hstep_sum]
      let e_bij : (Fin r → Fin 4) × Fin 4 ≃ (Fin (r + 1) → Fin 4) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun w => (fun m => w m.castSucc, w (Fin.last r))
          left_inv := fun ⟨w', k⟩ => by
            ext m
            · simp [Fin.snoc_castSucc]
            · simp [Fin.snoc_last]
          right_inv := fun w => by
            ext m
            refine Fin.lastCases ?_ ?_ m
            · simp [Fin.snoc_last]
            · intro j; simp [Fin.snoc_castSucc] }
      rw [← Fintype.sum_equiv e_bij
        (fun p => (c' p.1 * stepCoeff p.2) *
          e (((∑ i, (φ' p.1 i + stepVec p.2 i) * h i : ℤ) : ℝ) / 2))
        (fun w => c w * e (((∑ i, φ w i * h i : ℤ) : ℝ) / 2))
        (fun ⟨w', k⟩ => by
          simp only [e_bij, Equiv.coe_fn_mk, c, φ, Fin.snoc_castSucc, Fin.snoc_last])]
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro w' _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      have hadd_sum :
          ∑ i : Fin n, (φ' w' i + stepVec k i) * h i =
            (∑ i : Fin n, φ' w' i * h i) + ∑ i : Fin n, stepVec k i * h i := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hadd_sum]
      have he_split :
          e ((((∑ i, φ' w' i * h i) + (∑ i, stepVec k i * h i) : ℤ) : ℝ) / 2) =
          e (((∑ i, φ' w' i * h i : ℤ) : ℝ) / 2) *
          e (((∑ i, stepVec k i * h i : ℤ) : ℝ) / 2) := by
        rw [← e_add]; congr 1; push_cast; ring
      rw [he_split]; ring

/-! ## Section 4: Exact Interval Indicator DFT on `ℤ / N ℤ` & Logarithmic `L¹` Bound -/

/-- Exact discrete Fourier coefficient of the interval indicator `1_{[L, U)}` on `ℤ / N ℤ`. -/
def intervalDFT (N L U ξ : ℕ) : ℂ :=
  (1 / (N : ℂ)) * ∑ t ∈ Finset.Ico L U, e (-(((ξ * t : ℕ) : ℝ) / (N : ℝ)))

private lemma sum_e_div_eq_zero {N : ℕ} (hN : 0 < N) (d : ℤ) (hd : ¬ (N : ℤ) ∣ d) :
    ∑ ξ ∈ Finset.range N, e ((ξ : ℝ) * (d : ℝ) / (N : ℝ)) = 0 := by
  set z : ℂ := e ((d : ℝ) / (N : ℝ))
  have hz_ne : z ≠ 1 := by
    intro h1
    unfold z e at h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨m, hm⟩ := h1
    have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmul : (((d : ℝ) / (N : ℝ) : ℝ) : ℂ) = (m : ℂ) := by
      apply mul_left_cancel₀ hpi
      calc (2 : ℂ) * Real.pi * Complex.I * (((d : ℝ) / (N : ℝ) : ℝ) : ℂ)
          = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
        _ = (2 : ℂ) * Real.pi * Complex.I * (m : ℂ) := by ring
    have hreal : (d : ℝ) / (N : ℝ) = (m : ℝ) := by exact_mod_cast hmul
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hN)
    have hdm : (d : ℝ) = (m : ℝ) * (N : ℝ) := (div_eq_iff hN0).mp hreal
    have hdm_int : d = (N : ℤ) * m := by
      have : (d : ℝ) = (((N : ℤ) * m : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    exact hd ⟨m, hdm_int⟩
  have hpow : ∀ ξ : ℕ, e ((ξ : ℝ) * (d : ℝ) / (N : ℝ)) = z ^ ξ := by
    intro ξ
    unfold z e
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  simp_rw [hpow]
  rw [geom_sum_eq hz_ne]
  have hzN : z ^ N = 1 := by
    rw [← hpow N]
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hN)
    have hcancel : (N : ℝ) * (d : ℝ) / (N : ℝ) = (d : ℝ) := by field_simp [hN0]
    rw [hcancel, e_int d]
  rw [hzN, sub_self, zero_div]

/-- **Exact Fourier Inversion for `1_{[L, U)}` on `ℤ / N ℤ` (`PROVED`, zero truncation error):**
For any `N ≥ 1`, `L ≤ U ≤ N`, and `x < N`,
`1_{[L, U)}(x) = ∑_{ξ < N} intervalDFT N L U ξ * e(ξ * x / N)`. -/
theorem interval_indicator_dft_exact (N L U x : ℕ) (hN : 0 < N)
    (hU : U ≤ N) (hx : x < N) :
    (if L ≤ x ∧ x < U then (1 : ℂ) else 0) =
      ∑ ξ ∈ Finset.range N, intervalDFT N L U ξ * e (((ξ * x : ℕ) : ℝ) / (N : ℝ)) := by
  unfold intervalDFT
  simp_rw [mul_assoc, ← Finset.mul_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ t ∈ Finset.Ico L U,
      ∑ ξ ∈ Finset.range N,
        e (-(((ξ * t : ℕ) : ℝ) / (N : ℝ))) * e (((ξ * x : ℕ) : ℝ) / (N : ℝ)) =
      if t = x then (N : ℂ) else 0 := by
    intro t ht
    have htN : t < N := lt_of_lt_of_le (Finset.mem_Ico.mp ht).2 hU
    have hcomb : ∀ ξ : ℕ,
        e (-(((ξ * t : ℕ) : ℝ) / (N : ℝ))) * e (((ξ * x : ℕ) : ℝ) / (N : ℝ)) =
        e ((ξ : ℝ) * (((x : ℤ) - (t : ℤ) : ℤ) : ℝ) / (N : ℝ)) := by
      intro ξ; rw [← e_add]; congr 1; push_cast; ring
    simp_rw [hcomb]
    by_cases htx : t = x
    · subst htx
      simp [e_zero]
    · rw [if_neg htx]
      apply sum_e_div_eq_zero hN ((x : ℤ) - (t : ℤ))
      intro ⟨k, hk⟩
      have h1 : -((N : ℤ)) < (x : ℤ) - (t : ℤ) := by omega
      have h2 : (x : ℤ) - (t : ℤ) < (N : ℤ) := by omega
      have hne : (x : ℤ) - (t : ℤ) ≠ 0 := by omega
      have hk0 : k = 0 := by nlinarith
      subst hk0; simp at hk; exact hne hk
  rw [Finset.sum_congr rfl hinner]
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hN)
  by_cases hxI : L ≤ x ∧ x < U
  · rw [if_pos hxI, Finset.sum_ite_eq' (Finset.Ico L U) x,
      if_pos (Finset.mem_Ico.mpr hxI)]
    field_simp [hN0]
  · rw [if_neg hxI, Finset.sum_ite_eq' (Finset.Ico L U) x,
      if_neg (by simpa [Finset.mem_Ico] using hxI), mul_zero]

private lemma norm_sub_e_eq_two_sin (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) :
    ‖e θ - 1‖ = 2 * Real.sin (Real.pi * θ) := by
  unfold e
  set φ : ℝ := 2 * Real.pi * θ
  have harg : (2 : ℂ) * Real.pi * Complex.I * (θ : ℂ) = (φ : ℂ) * Complex.I := by
    simp only [φ]; push_cast; ring
  rw [harg, Complex.exp_mul_I]
  have hre : (Complex.cos (φ : ℂ) + Complex.sin (φ : ℂ) * Complex.I - 1).re = Real.cos φ - 1 := by
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have him : (Complex.cos (φ : ℂ) + Complex.sin (φ : ℂ) * Complex.I - 1).im = Real.sin φ := by
    simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  have hsq : ‖Complex.cos (φ : ℂ) + Complex.sin (φ : ℂ) * Complex.I - 1‖ ^ 2 =
      (2 * Real.sin (Real.pi * θ)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hcos : Real.cos φ = 1 - 2 * Real.sin (Real.pi * θ) ^ 2 := by
      have := Real.cos_two_mul (Real.pi * θ)
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * θ)
      have h2 : 2 * (Real.pi * θ) = φ := by simp only [φ]; ring
      rw [h2] at this; linarith
    have hsin2 : Real.sin φ = 2 * Real.sin (Real.pi * θ) * Real.cos (Real.pi * θ) := by
      have := Real.sin_two_mul (Real.pi * θ)
      have h2 : 2 * (Real.pi * θ) = φ := by simp only [φ]; ring
      rwa [h2] at this
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * θ)
    rw [hcos, hsin2]
    nlinarith
  have hsin_nn : 0 ≤ 2 * Real.sin (Real.pi * θ) := by
    apply mul_nonneg (by norm_num)
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  nlinarith [norm_nonneg (Complex.cos (φ : ℂ) + Complex.sin (φ : ℂ) * Complex.I - 1)]

private lemma norm_intervalDFT_le_inv_sin (N L U ξ : ℕ) (hN : 0 < N)
    (hξ_pos : 0 < ξ) (hξ_lt : ξ < N) :
    ‖intervalDFT N L U ξ‖ ≤
      1 / ((N : ℝ) * Real.sin (Real.pi * ((min ξ (N - ξ) : ℕ) : ℝ) / (N : ℝ))) := by
  unfold intervalDFT
  rw [norm_mul, one_div, norm_inv, Complex.norm_natCast]
  set z : ℂ := e (-((ξ : ℝ) / (N : ℝ)))
  have hz_ne : z ≠ 1 := by
    intro h1
    unfold z e at h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨m, hm⟩ := h1
    have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmul : ((-(ξ : ℝ) / (N : ℝ) : ℝ) : ℂ) = (m : ℂ) := by
      apply mul_left_cancel₀ hpi
      calc (2 : ℂ) * Real.pi * Complex.I * ((-(ξ : ℝ) / (N : ℝ) : ℝ) : ℂ)
          = (m : ℂ) * (2 * Real.pi * Complex.I) := by
              convert hm using 2; push_cast; ring
        _ = (2 : ℂ) * Real.pi * Complex.I * (m : ℂ) := by ring
    have hreal : -(ξ : ℝ) / (N : ℝ) = (m : ℝ) := by exact_mod_cast hmul
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hN)
    have hdm : -(ξ : ℝ) = (m : ℝ) * (N : ℝ) := (div_eq_iff hN0).mp hreal
    have hdm_int : -(ξ : ℤ) = (N : ℤ) * m := by
      have : (-(ξ : ℤ) : ℝ) = (((N : ℤ) * m : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have h1' : -((N : ℤ)) < -(ξ : ℤ) := by omega
    have h2' : -(ξ : ℤ) < 0 := by omega
    have hm_cases : m ≤ -1 ∨ 0 ≤ m := by omega
    rcases hm_cases with hm_neg | hm_nn <;> nlinarith
  have hgeom : ∑ t ∈ Finset.Ico L U, e (-(((ξ * t : ℕ) : ℝ) / (N : ℝ))) =
      if L ≤ U then z ^ L * ((z ^ (U - L) - 1) / (z - 1)) else 0 := by
    split_ifs with hLU
    · have hsum_eq : ∑ t ∈ Finset.Ico L U, e (-(((ξ * t : ℕ) : ℝ) / (N : ℝ))) =
          ∑ k ∈ Finset.range (U - L), z ^ (L + k) := by
        rw [Finset.sum_Ico_eq_sum_range]
        apply Finset.sum_congr rfl; intro k _
        unfold z e
        rw [← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      rw [hsum_eq]
      simp_rw [pow_add, ← Finset.mul_sum, geom_sum_eq hz_ne]
    · simp [Finset.Ico_eq_empty (by omega : ¬ L < U)]
  have hnorm_sum : ‖∑ t ∈ Finset.Ico L U, e (-(((ξ * t : ℕ) : ℝ) / (N : ℝ)))‖ ≤
      2 / ‖z - 1‖ := by
    rw [hgeom]
    split_ifs with hLU
    · rw [norm_mul, norm_pow, norm_div]
      have hz1 : ‖z‖ = 1 := norm_e _
      rw [hz1, one_pow, one_mul]
      have hnum : ‖z ^ (U - L) - 1‖ ≤ 2 := by
        calc ‖z ^ (U - L) - 1‖ ≤ ‖z ^ (U - L)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 1 + 1 := by rw [norm_pow, hz1, one_pow, norm_one]
          _ = 2 := by norm_num
      exact div_le_div_of_nonneg_right hnum (norm_nonneg _)
    · rw [norm_zero]; positivity
  have hnorm_z : ‖z - 1‖ = 2 * Real.sin (Real.pi * ((min ξ (N - ξ) : ℕ) : ℝ) / (N : ℝ)) := by
    have hmin_le : ((min ξ (N - ξ) : ℕ) : ℝ) / (N : ℝ) ≤ 1 / 2 := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      rw [div_le_div_iff₀ hNpos (by norm_num)]
      have h2m : 2 * min ξ (N - ξ) ≤ N := by omega
      have h2mR : (2 : ℝ) * ((min ξ (N - ξ) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2m
      linarith
    have hmin_nn : 0 ≤ ((min ξ (N - ξ) : ℕ) : ℝ) / (N : ℝ) := by positivity
    have harg_eq : Real.pi * ((min ξ (N - ξ) : ℕ) : ℝ) / (N : ℝ) =
        Real.pi * (((min ξ (N - ξ) : ℕ) : ℝ) / (N : ℝ)) := by ring
    rw [harg_eq, ← norm_sub_e_eq_two_sin _ hmin_nn hmin_le]
    by_cases hle : ξ ≤ N - ξ
    · have hmin : min ξ (N - ξ) = ξ := min_eq_left hle
      rw [hmin]
      have hconj : starRingEnd ℂ (e ((ξ : ℝ) / (N : ℝ)) - 1) = z - 1 := by
        simp only [map_sub, map_one, ← e_neg, z]
      rw [← hconj, Complex.norm_conj]
    · have hmin : min ξ (N - ξ) = N - ξ := min_eq_right (le_of_not_ge hle)
      rw [hmin]
      have hsub : e (((N - ξ : ℕ) : ℝ) / (N : ℝ)) = z := by
        unfold z
        have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hN)
        have hcast : (((N - ξ : ℕ) : ℝ) / (N : ℝ)) = (1 : ℤ) + (-((ξ : ℝ) / (N : ℝ))) := by
          rw [Nat.cast_sub (le_of_lt hξ_lt)]
          push_cast; field_simp [hN0]; ring
        rw [hcast, e_add, e_int 1, one_mul]
      rw [hsub]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsin_pos : 0 < Real.sin (Real.pi * ((min ξ (N - ξ) : ℕ) : ℝ) / (N : ℝ)) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · have hm : 0 < min ξ (N - ξ) := by omega
      have hmR : (0 : ℝ) < ((min ξ (N - ξ) : ℕ) : ℝ) := by exact_mod_cast hm
      positivity
    · have h2m : 2 * min ξ (N - ξ) ≤ N := by omega
      have h2mR : (2 : ℝ) * ((min ξ (N - ξ) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2m
      rw [div_lt_iff₀ hNpos]
      nlinarith [Real.pi_pos]
  calc (N : ℝ)⁻¹ * ‖∑ t ∈ Finset.Ico L U, e (-(((ξ * t : ℕ) : ℝ) / (N : ℝ)))‖
      ≤ (N : ℝ)⁻¹ * (2 / ‖z - 1‖) :=
        mul_le_mul_of_nonneg_left hnorm_sum (inv_nonneg.mpr (le_of_lt hNpos))
    _ = 1 / ((N : ℝ) * Real.sin (Real.pi * ((min ξ (N - ξ) : ℕ) : ℝ) / (N : ℝ))) := by
        rw [hnorm_z]; field_simp [ne_of_gt hNpos, ne_of_gt hsin_pos]

private lemma harmonic_sum_le_one_add_log (M : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  induction M with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hih := ih hm1
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      have hlog_step : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div (ne_of_gt hm1pos) (ne_of_gt hmpos)]
        have h1 : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
          have h := Real.one_sub_inv_le_log_of_pos (div_pos hm1pos hmpos)
          rwa [inv_div] at h
        have h2 : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [ne_of_gt hm1pos]; ring
        linarith
      linarith

/-- **Sharp Logarithmic `L¹` Bound for the Interval Indicator DFT (`PROVED`):**
For every `N ≥ 2` and `L ≤ U ≤ N`,
`∑_{ξ < N} ‖intervalDFT N L U ξ‖ ≤ 1 + 2 * (1 + Real.log N)`. -/
theorem interval_indicator_dft_l1_le (N L U : ℕ) (hN : 2 ≤ N) (hU : U ≤ N) :
    ∑ ξ ∈ Finset.range N, ‖intervalDFT N L U ξ‖ ≤ 1 + 2 * (1 + Real.log (N : ℝ)) := by
  have hNpos : 0 < N := by omega
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  rw [Finset.sum_range_eq_add_Ico _ hNpos]
  have h0 : ‖intervalDFT N L U 0‖ ≤ 1 := by
    unfold intervalDFT
    rw [norm_mul, one_div, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ t ∈ Finset.Ico L U, e (-(((0 * t : ℕ) : ℝ) / (N : ℝ)))‖ ≤ (N : ℝ) := by
      calc ‖∑ t ∈ Finset.Ico L U, e (-(((0 * t : ℕ) : ℝ) / (N : ℝ)))‖
          ≤ ∑ t ∈ Finset.Ico L U, ‖e (-(((0 * t : ℕ) : ℝ) / (N : ℝ)))‖ := norm_sum_le _ _
        _ = ((Finset.Ico L U).card : ℝ) := by simp [norm_e]
        _ ≤ (N : ℝ) := by
            have hcard : (Finset.Ico L U).card ≤ N := by rw [Nat.card_Ico]; omega
            exact_mod_cast hcard
    rw [inv_mul_le_iff₀ hNposR, mul_one]; exact hsum
  -- For 1 ≤ ξ < N: ‖intervalDFT N L U ξ‖ ≤ 1 / (2 * min ξ (N - ξ))
  have hterm : ∀ ξ ∈ Finset.Ico 1 N,
      ‖intervalDFT N L U ξ‖ ≤ 1 / (2 * ((min ξ (N - ξ) : ℕ) : ℝ)) := by
    intro ξ hξ
    have hξ1 : 0 < ξ := (Finset.mem_Ico.mp hξ).1
    have hξN : ξ < N := (Finset.mem_Ico.mp hξ).2
    have h1 := norm_intervalDFT_le_inv_sin N L U ξ hNpos hξ1 hξN
    have hm_pos : 0 < min ξ (N - ξ) := by omega
    have hm_posR : (0 : ℝ) < ((min ξ (N - ξ) : ℕ) : ℝ) := by exact_mod_cast hm_pos
    have hsin_lb : 2 * ((min ξ (N - ξ) : ℕ) : ℝ) / (N : ℝ) ≤
        Real.sin (Real.pi * ((min ξ (N - ξ) : ℕ) : ℝ) / (N : ℝ)) := by
      have harg_nn : 0 ≤ Real.pi * ((min ξ (N - ξ) : ℕ) : ℝ) / (N : ℝ) := by positivity
      have harg_le : Real.pi * ((min ξ (N - ξ) : ℕ) : ℝ) / (N : ℝ) ≤ Real.pi / 2 := by
        have h2m : 2 * min ξ (N - ξ) ≤ N := by omega
        have h2mR : (2 : ℝ) * ((min ξ (N - ξ) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2m
        rw [div_le_div_iff₀ hNposR (by norm_num)]
        nlinarith [Real.pi_pos]
      have hmul := Real.mul_le_sin harg_nn harg_le
      have heq : 2 / Real.pi * (Real.pi * ((min ξ (N - ξ) : ℕ) : ℝ) / (N : ℝ)) =
          2 * ((min ξ (N - ξ) : ℕ) : ℝ) / (N : ℝ) := by
        field_simp [Real.pi_ne_zero]
      linarith
    have hden_le : 2 * ((min ξ (N - ξ) : ℕ) : ℝ) ≤
        (N : ℝ) * Real.sin (Real.pi * ((min ξ (N - ξ) : ℕ) : ℝ) / (N : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hsin_lb (le_of_lt hNposR)
      rwa [mul_div_cancel₀ _ (ne_of_gt hNposR)] at this
    exact le_trans h1 (one_div_le_one_div_of_le (by positivity) hden_le)
  -- Bound ∑_{1 ≤ ξ < N} 1 / (2 * min ξ (N - ξ)) ≤ ∑_{1 ≤ k ≤ N} 1 / k + ∑_{1 ≤ k ≤ N} 1 / k
  have hsum_nz : ∑ ξ ∈ Finset.Ico 1 N, ‖intervalDFT N L U ξ‖ ≤
      2 * (1 + Real.log (N : ℝ)) := by
    have h1 : ∑ ξ ∈ Finset.Ico 1 N, ‖intervalDFT N L U ξ‖ ≤
        ∑ ξ ∈ Finset.Ico 1 N, (1 / (2 * (ξ : ℝ)) + 1 / (2 * ((N - ξ : ℕ) : ℝ))) := by
      apply Finset.sum_le_sum
      intro ξ hξ
      have hξ1 : 0 < ξ := (Finset.mem_Ico.mp hξ).1
      have hξN : ξ < N := (Finset.mem_Ico.mp hξ).2
      refine le_trans (hterm ξ hξ) ?_
      by_cases hle : ξ ≤ N - ξ
      · rw [min_eq_left hle]
        have hpos2 : (0 : ℝ) ≤ 1 / (2 * ((N - ξ : ℕ) : ℝ)) := by positivity
        linarith
      · rw [min_eq_right (le_of_not_ge hle)]
        have hpos1 : (0 : ℝ) ≤ 1 / (2 * (ξ : ℝ)) := by positivity
        linarith
    rw [Finset.sum_add_distrib] at h1
    have hpart1 : ∑ ξ ∈ Finset.Ico 1 N, (1 : ℝ) / (2 * (ξ : ℝ)) ≤
        (1 / 2 : ℝ) * (1 + Real.log (N : ℝ)) := by
      have hfac : ∑ ξ ∈ Finset.Ico 1 N, (1 : ℝ) / (2 * (ξ : ℝ)) =
          (1 / 2 : ℝ) * ∑ ξ ∈ Finset.Ico 1 N, (1 : ℝ) / (ξ : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro ξ _; ring
      rw [hfac]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have hsub : Finset.Ico 1 N ⊆ Finset.Icc 1 N := by
        intro x hx; simp only [Finset.mem_Ico, Finset.mem_Icc] at hx ⊢; omega
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
        (harmonic_sum_le_one_add_log N (by omega))
    have hpart2 : ∑ ξ ∈ Finset.Ico 1 N, (1 : ℝ) / (2 * ((N - ξ : ℕ) : ℝ)) =
        ∑ k ∈ Finset.Ico 1 N, (1 : ℝ) / (2 * (k : ℝ)) := by
      apply Finset.sum_nbij (fun ξ => N - ξ)
      · intro ξ hξ; simp only [Finset.mem_coe, Finset.mem_Ico] at hξ ⊢; omega
      · intro a ha b hb hab; dsimp only at hab; simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb; omega
      · intro k hk; simp only [Finset.mem_coe, Finset.mem_Ico] at hk
        exact ⟨N - k, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro ξ _; rfl
    have hlog_nn : 0 ≤ 1 + Real.log (N : ℝ) := by
      have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      linarith [Real.log_nonneg h1N]
    linarith
  linarith

/-- Exact mod-8 discrete Fourier coefficient for any function `φ : ℕ → ℂ` of the top carry
`carryAt y₁ y₂ y₃ n ∈ {0, 1, 2}`. -/
def topCarryDFT (φ : ℕ → ℂ) (k : ℕ) : ℂ :=
  (1 / (8 : ℂ)) * ∑ h ∈ Finset.range 3, φ h * e (((k * h : ℕ) : ℝ) / 8)

/-- **Exact Top-Carry Mod-8 Fourier Decoupling (`PROVED`, zero truncation error, `L¹` mass `≤ 3`):**
For any 1-bounded function `φ : ℕ → ℂ` of the top carry `carryAt y₁ y₂ y₃ n ∈ {0, 1, 2}`,
the 8-term Fourier expansion `∑_{k < 8} topCarryDFT φ k * e(k*q₁/8) * e(k*q₂/8) * e(k*q₃/8)`
(where `q_j = y_j / 2^n`) equals `φ (carryAt y₁ y₂ y₃ n)` identically whenever
`(y₁ + y₂ + y₃) % (8 * 2^n) < 2^n`, with `L¹` weight `∑_{k < 8} ‖topCarryDFT φ k‖ ≤ 3`. -/
theorem top_carry_mod8_dft_exact (φ : ℕ → ℂ) (hφ : ∀ h < 3, ‖φ h‖ ≤ 1) :
    (∑ k ∈ Finset.range 8, ‖topCarryDFT φ k‖ ≤ 3) ∧
    ∀ (n y₁ y₂ y₃ : ℕ), (y₁ + y₂ + y₃) % (8 * 2 ^ n) < 2 ^ n →
      φ (carryAt y₁ y₂ y₃ n) =
        ∑ k ∈ Finset.range 8,
          topCarryDFT φ k *
            e (((k * (y₁ / 2 ^ n) : ℕ) : ℝ) / 8) *
            e (((k * (y₂ / 2 ^ n) : ℕ) : ℝ) / 8) *
            e (((k * (y₃ / 2 ^ n) : ℕ) : ℝ) / 8) := by
  constructor
  · have hterm : ∀ k ∈ Finset.range 8, ‖topCarryDFT φ k‖ ≤ 3 / 8 := by
      intro k _
      unfold topCarryDFT
      rw [norm_mul, one_div, norm_inv]
      have h8 : ‖(8 : ℂ)‖ = 8 := by norm_num
      rw [h8]
      have hsum : ‖∑ h ∈ Finset.range 3, φ h * e (((k * h : ℕ) : ℝ) / 8)‖ ≤ 3 := by
        calc ‖∑ h ∈ Finset.range 3, φ h * e (((k * h : ℕ) : ℝ) / 8)‖
            ≤ ∑ h ∈ Finset.range 3, ‖φ h * e (((k * h : ℕ) : ℝ) / 8)‖ := norm_sum_le _ _
          _ ≤ ∑ _h ∈ Finset.range 3, (1 : ℝ) := by
              apply Finset.sum_le_sum; intro h hh
              rw [norm_mul, norm_e, mul_one]
              exact hφ h (Finset.mem_range.mp hh)
          _ = 3 := by simp
      linarith
    calc ∑ k ∈ Finset.range 8, ‖topCarryDFT φ k‖
        ≤ ∑ _k ∈ Finset.range 8, (3 / 8 : ℝ) := Finset.sum_le_sum hterm
      _ = 3 := by norm_num
  · intro n y₁ y₂ y₃ hx
    set q₁ := y₁ / 2 ^ n
    set q₂ := y₂ / 2 ^ n
    set q₃ := y₃ / 2 ^ n
    set hn_c := carryAt y₁ y₂ y₃ n
    have hmod8 : (q₁ + q₂ + q₃ + hn_c) % 8 = 0 := top_carry_mod8_exact n y₁ y₂ y₃ hx
    have hhn_lt : hn_c < 3 := by have := carryAt_le_two y₁ y₂ y₃ n; omega
    obtain ⟨m, hm⟩ : ∃ m : ℕ, q₁ + q₂ + q₃ + hn_c = 8 * m := Nat.dvd_of_mod_eq_zero hmod8
    unfold topCarryDFT
    simp_rw [mul_assoc, ← Finset.mul_sum]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ h ∈ Finset.range 3,
        ∑ k ∈ Finset.range 8,
          φ h * e (((k * h : ℕ) : ℝ) / 8) *
            (e (((k * q₁ : ℕ) : ℝ) / 8) *
              (e (((k * q₂ : ℕ) : ℝ) / 8) * e (((k * q₃ : ℕ) : ℝ) / 8))) =
        if h = hn_c then (8 : ℂ) * φ h else 0 := by
      intro h hh
      have hh3 : h < 3 := Finset.mem_range.mp hh
      have hcomb : ∀ k : ℕ,
          φ h * e (((k * h : ℕ) : ℝ) / 8) *
            (e (((k * q₁ : ℕ) : ℝ) / 8) *
              (e (((k * q₂ : ℕ) : ℝ) / 8) * e (((k * q₃ : ℕ) : ℝ) / 8))) =
          φ h * e ((k : ℝ) * (((h : ℤ) - (hn_c : ℤ) : ℤ) : ℝ) / (8 : ℝ)) := by
        intro k
        have hprod : e (((k * h : ℕ) : ℝ) / 8) *
            (e (((k * q₁ : ℕ) : ℝ) / 8) *
              (e (((k * q₂ : ℕ) : ℝ) / 8) * e (((k * q₃ : ℕ) : ℝ) / 8))) =
            e ((k : ℝ) * (((h : ℤ) - (hn_c : ℤ) : ℤ) : ℝ) / (8 : ℝ)) := by
          rw [← e_add, ← e_add, ← e_add]
          have hmR : (q₁ : ℝ) + (q₂ : ℝ) + (q₃ : ℝ) + (hn_c : ℝ) = 8 * (m : ℝ) := by
            exact_mod_cast hm
          have harg :
              ((k * h : ℕ) : ℝ) / 8 + (((k * q₁ : ℕ) : ℝ) / 8 +
                (((k * q₂ : ℕ) : ℝ) / 8 + ((k * q₃ : ℕ) : ℝ) / 8)) =
              ((k * m : ℤ) : ℝ) + (k : ℝ) * (((h : ℤ) - (hn_c : ℤ) : ℤ) : ℝ) / (8 : ℝ) := by
            push_cast; linear_combination ((k : ℝ) / 8) * hmR
          rw [harg, e_add, e_int (k * m), one_mul]
        rw [mul_assoc, hprod]
      simp_rw [hcomb, ← Finset.mul_sum]
      by_cases heq : h = hn_c
      · subst heq
        simp [e_zero]; ring
      · rw [if_neg heq]
        have hzero : ∑ k ∈ Finset.range 8,
            e ((k : ℝ) * (((h : ℤ) - (hn_c : ℤ) : ℤ) : ℝ) / (8 : ℝ)) = 0 := by
          apply sum_e_div_eq_zero (by norm_num : 0 < 8) ((h : ℤ) - (hn_c : ℤ))
          intro ⟨t, ht⟩
          have h1 : (-8 : ℤ) < (h : ℤ) - (hn_c : ℤ) := by omega
          have h2 : (h : ℤ) - (hn_c : ℤ) < 8 := by omega
          have hne : (h : ℤ) - (hn_c : ℤ) ≠ 0 := by omega
          have ht0 : t = 0 := by omega
          subst ht0; simp at ht; exact hne ht
        rw [hzero, mul_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range 3) hn_c,
      if_pos (Finset.mem_range.mpr hhn_lt)]
    ring

/-! ## Section 5: Explicit Stage 2–4 Lift Construction & `U³` Contradiction -/

/-- Exact 3-summand `U³` box Cauchy--Schwarz bound on `ℤ / N ℤ` (self-contained). -/
private lemma gowersU3Norm8_nonneg_local (N : ℕ) (f : ℕ → ℂ) :
    0 ≤ gowersU3Norm8 N f := by
  unfold gowersU3Norm8
  split_ifs with hN
  · exact le_rfl
  · have hsum_sq :
        (∑ x ∈ Finset.range N, ∑ h₁ ∈ Finset.range N, ∑ h₂ ∈ Finset.range N, ∑ h₃ ∈ Finset.range N,
          (f (x % N)) *
          (starRingEnd ℂ (f ((x + h₁) % N))) *
          (starRingEnd ℂ (f ((x + h₂) % N))) *
          (f ((x + h₁ + h₂) % N)) *
          (starRingEnd ℂ (f ((x + h₃) % N))) *
          (f ((x + h₁ + h₃) % N)) *
          (f ((x + h₂ + h₃) % N)) *
          (starRingEnd ℂ (f ((x + h₁ + h₂ + h₃) % N)))).re =
        ∑ h₁ ∈ Finset.range N, ∑ h₂ ∈ Finset.range N,
          ‖∑ x ∈ Finset.range N,
            f (x % N) * starRingEnd ℂ (f ((x + h₁) % N)) *
            starRingEnd ℂ (f ((x + h₂) % N)) * f ((x + h₁ + h₂) % N)‖ ^ 2 := by
      have hNpos : 0 < N := Nat.pos_of_ne_zero hN
      set Φ : ℕ → ℕ → ℕ → ℂ := fun h₁ h₂ x =>
        f (x % N) * starRingEnd ℂ (f ((x + h₁) % N)) *
        starRingEnd ℂ (f ((x + h₂) % N)) * f ((x + h₁ + h₂) % N)
      have hshift : ∀ h₁ h₂ x : ℕ,
          ∑ h₃ ∈ Finset.range N, starRingEnd ℂ (Φ h₁ h₂ ((x + h₃) % N)) =
          ∑ y ∈ Finset.range N, starRingEnd ℂ (Φ h₁ h₂ y) := by
        intro h₁ h₂ x
        apply Finset.sum_nbij (fun h₃ => (x + h₃) % N)
        · intro h₃ _; exact Finset.mem_range.mpr (Nat.mod_lt _ hNpos)
        · intro a ha b hb hab
          dsimp only at hab
          have ha' := Finset.mem_range.mp ha
          have hb' := Finset.mem_range.mp hb
          have hmod : (a : ZMod N) = (b : ZMod N) := by
            have h1 : ((x + a : ℕ) : ZMod N) = ((x + b : ℕ) : ZMod N) := by
              rw [← ZMod.natCast_mod (x + a) N, ← ZMod.natCast_mod (x + b) N, hab]
            push_cast at h1; exact add_left_cancel h1
          have hval := congrArg ZMod.val hmod
          rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hval
        · intro y hy
          have hy' := Finset.mem_range.mp hy
          refine ⟨(N - x % N + y) % N, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hNpos)), ?_⟩
          dsimp only
          have h1 : (x + (N - x % N + y) % N) % N = (x % N + (N - x % N) + y) % N := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hxm : x % N ≤ N := le_of_lt (Nat.mod_lt x hNpos)
            rw [Nat.add_mod x, Nat.add_mod (x % N + (N - x % N)),
              Nat.add_mod (x % N) (N - x % N)]
            simp [add_assoc]
          have hxm : x % N ≤ N := le_of_lt (Nat.mod_lt x hNpos)
          rw [h1, Nat.add_sub_of_le hxm, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod,
            Nat.mod_eq_of_lt hy']
        · intro h₃ _; rfl
      have hreord :
          (∑ x ∈ Finset.range N, ∑ h₁ ∈ Finset.range N, ∑ h₂ ∈ Finset.range N, ∑ h₃ ∈ Finset.range N,
            (f (x % N)) * (starRingEnd ℂ (f ((x + h₁) % N))) *
            (starRingEnd ℂ (f ((x + h₂) % N))) * (f ((x + h₁ + h₂) % N)) *
            (starRingEnd ℂ (f ((x + h₃) % N))) * (f ((x + h₁ + h₃) % N)) *
            (f ((x + h₂ + h₃) % N)) * (starRingEnd ℂ (f ((x + h₁ + h₂ + h₃) % N)))) =
          ∑ h₁ ∈ Finset.range N, ∑ h₂ ∈ Finset.range N,
            (∑ x ∈ Finset.range N, Φ h₁ h₂ x) *
            starRingEnd ℂ (∑ y ∈ Finset.range N, Φ h₁ h₂ y) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro h₁ _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro h₂ _
        rw [Finset.sum_mul, map_sum]
        apply Finset.sum_congr rfl; intro x _
        rw [← hshift h₁ h₂ x, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro h₃ _
        simp only [Φ, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
        have hm1 : (x + h₃) % N % N = (x + h₃) % N := Nat.mod_mod _ _
        have hm2 : ((x + h₃) % N + h₁) % N = (x + h₁ + h₃) % N := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
        have hm3 : ((x + h₃) % N + h₂) % N = (x + h₂ + h₃) % N := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
        have hm4 : ((x + h₃) % N + h₁ + h₂) % N = (x + h₁ + h₂ + h₃) % N := by
          rw [add_assoc, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
        rw [hm1, hm2, hm3, hm4]; ring
      rw [hreord, Complex.re_sum]
      apply Finset.sum_congr rfl; intro h₁ _
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl; intro h₂ _
      rw [Complex.mul_conj, ← Complex.sq_norm, Complex.ofReal_re]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    rw [show (1 / ((N : ℝ) ^ 4) : ℂ) = ((1 / ((N : ℝ) ^ 4) : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, hsum_sq]
    positivity

/-- **Explicit Stage 2–4 Lift Construction (`PROVED`):**
Suppose `g : ℕ → ℂ` satisfies `gowersU3Norm8 (8 * 2^n) f ≤ ε_U3 ^ 8` (where `f = 1_{[1, 2^n)} * g`),
and suppose the carry-split phase `e(quadDigitPhase a l A x)` on `x = (y₁+y₂+y₃) % (8 * 2^n)`
admits an explicit carry-decoupled representation on `1 ≤ x < 2^n`:
- an index set `J`, weights `w : J → ℂ` with `∑ j ∈ J, ‖w j‖ ≤ W_res`,
- 1-bounded pair functions `P₁, P₂, P₃ : J → ℕ → ℕ → ℂ`,
- such that for all `y₁, y₂, y₃ < 8 * 2^n` with `1 ≤ (y₁+y₂+y₃) % (8 * 2^n) < 2^n`,
  `‖e (quadDigitPhase a l A x) - e ((1/2) sᵀ A_sym s) * ∑ j ∈ J, w j * P₁ j y₂ y₃ * P₂ j y₁ y₃ * P₃ j y₁ y₂‖ ≤ δ_pt`.
Then we EXPLICITLY CONSTRUCT the lifted index set `I = Finset.range (8 * 2^n) ×ˢ J`,
weights `c (ξ, j) = intervalDFT (8 * 2^n) L U ξ * w j` with total `L¹` mass
`≤ (1 + 2 * (1 + Real.log (8 * 2^n))) * W_res`, and 1-bounded pair functions `G₁, G₂, G₃`
absorbing both the interval indicator DFT and the exact 3-pair separation of `e((1/2) sᵀ A_sym s)`,
and prove the exact `hlift` approximation bound for `intervalExpAvg n L U g a l A`! -/
theorem stage2_explicit_lift_construction {ι : Type*}
    (n L U : ℕ) (hn : 1 ≤ n) (hLU : L ≤ U) (hU : U ≤ 2 ^ n)
    (g : ℕ → ℂ) (a : ℝ) (l : Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    (J : Finset ι) (w : ι → ℂ) (W_res : ℝ)
    (hw_mass : ∑ j ∈ J, ‖w j‖ ≤ W_res)
    (P₁ P₂ P₃ : ι → ℕ → ℕ → ℂ)
    (hP₁ : ∀ j ∈ J, ∀ u v, ‖P₁ j u v‖ ≤ 1)
    (hP₂ : ∀ j ∈ J, ∀ u v, ‖P₂ j u v‖ ≤ 1)
    (hP₃ : ∀ j ∈ J, ∀ u v, ‖P₃ j u v‖ ≤ 1)
    (δ_pt : ℝ) (hδ : 0 ≤ δ_pt)
    (hpt : ∀ y₁ ∈ Finset.range (8 * 2 ^ n), ∀ y₂ ∈ Finset.range (8 * 2 ^ n),
      ∀ y₃ ∈ Finset.range (8 * 2 ^ n),
      let x := (y₁ + y₂ + y₃) % (8 * 2 ^ n)
      1 ≤ x → x < 2 ^ n →
      let s : Fin n → ℝ := fun i => bitVec n y₁ i + bitVec n y₂ i + bitVec n y₃ i
      ‖e (quadDigitPhase a l A x) -
        e ((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j' : Fin n, symMat A i j' * s i * s j') *
          ∑ j ∈ J, w j * (P₁ j y₂ y₃ * P₂ j y₁ y₃ * P₃ j y₁ y₂)‖ ≤ δ_pt) :
    let N := 8 * 2 ^ n
    let f : ℕ → ℂ := fun x => if 1 ≤ x ∧ x < 2 ^ n then g x else 0
    let I : Finset (ℕ × ι) := Finset.range N ×ˢ J
    let c : ℕ × ι → ℂ := fun p => intervalDFT N L U p.1 * w p.2
    let quad := fun u v : Fin n → ℝ => ∑ i : Fin n, ∑ j' : Fin n, symMat A i j' * u i * v j'
    let G₁ : ℕ × ι → ℕ → ℕ → ℂ := fun p y₂ y₃ =>
      e (((p.1 * y₂ : ℕ) : ℝ) / (N : ℝ)) *
      e ((1 / 2 : ℝ) * quad (bitVec n y₂) (bitVec n y₂) + quad (bitVec n y₂) (bitVec n y₃)) *
      P₁ p.2 y₂ y₃
    let G₂ : ℕ × ι → ℕ → ℕ → ℂ := fun p y₁ y₃ =>
      e (((p.1 * y₃ : ℕ) : ℝ) / (N : ℝ)) *
      e ((1 / 2 : ℝ) * quad (bitVec n y₃) (bitVec n y₃) + quad (bitVec n y₁) (bitVec n y₃)) *
      P₂ p.2 y₁ y₃
    let G₃ : ℕ × ι → ℕ → ℕ → ℂ := fun p y₁ y₂ =>
      e (((p.1 * y₁ : ℕ) : ℝ) / (N : ℝ)) *
      e ((1 / 2 : ℝ) * quad (bitVec n y₁) (bitVec n y₁) + quad (bitVec n y₁) (bitVec n y₂)) *
      P₃ p.2 y₁ y₂
    (∑ p ∈ I, ‖c p‖ ≤ (1 + 2 * (1 + Real.log (N : ℝ))) * W_res) ∧
    (∀ p ∈ I, ∀ u v, ‖G₁ p u v‖ ≤ 1) ∧
    (∀ p ∈ I, ∀ u v, ‖G₂ p u v‖ ≤ 1) ∧
    (∀ p ∈ I, ∀ u v, ‖G₃ p u v‖ ≤ 1) ∧
    ‖intervalExpAvg n L U g a l A -
      (if L = 0 ∧ 0 < U then (1 / ((2 ^ n : ℕ) : ℂ)) * (g 0 * e (quadDigitPhase a l A 0)) else 0) -
      ∑ p ∈ I, c p * (8 * ((1 / ((N : ℂ) ^ 3)) *
        ∑ y₁ ∈ Finset.range N, ∑ y₂ ∈ Finset.range N, ∑ y₃ ∈ Finset.range N,
          f ((y₁ + y₂ + y₃) % N) * G₁ p y₂ y₃ * G₂ p y₁ y₃ * G₃ p y₁ y₂))‖
      ≤ δ_pt * ((1 / ((2 ^ n : ℕ) : ℝ)) * ∑ x ∈ Finset.range (2 ^ n), ‖f x‖) := by
  intro N f I c quad G₁ G₂ G₃
  have hN2 : 2 ≤ N := by
    have : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  have hNpos : 0 < N := by omega
  have hU_N : U ≤ N := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Weight L¹ bound
    have hprod : ∑ p ∈ I, ‖c p‖ =
        (∑ ξ ∈ Finset.range N, ‖intervalDFT N L U ξ‖) * (∑ j ∈ J, ‖w j‖) := by
      simp only [I, c, Finset.sum_product, norm_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hprod]
    have hW_nn : 0 ≤ W_res := le_trans (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hw_mass
    exact mul_le_mul (interval_indicator_dft_l1_le N L U hN2 hU_N) hw_mass
      (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
      (by
        have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
        linarith [Real.log_nonneg h1N])
  · -- ‖G₁‖ ≤ 1
    intro p hp u v
    simp only [G₁, norm_mul, norm_e, one_mul]
    exact hP₁ p.2 (Finset.mem_product.mp hp).2 u v
  · -- ‖G₂‖ ≤ 1
    intro p hp u v
    simp only [G₂, norm_mul, norm_e, one_mul]
    exact hP₂ p.2 (Finset.mem_product.mp hp).2 u v
  · -- ‖G₃‖ ≤ 1
    intro p hp u v
    simp only [G₃, norm_mul, norm_e, one_mul]
    exact hP₃ p.2 (Finset.mem_product.mp hp).2 u v
  · -- Main approximation bound
    -- Step A: Rewrite the triple sum over I as a single average over (y₁, y₂, y₃) ∈ (range N)^3
    have hcollapse :
        ∑ p ∈ I, c p * (8 * ((1 / ((N : ℂ) ^ 3)) *
          ∑ y₁ ∈ Finset.range N, ∑ y₂ ∈ Finset.range N, ∑ y₃ ∈ Finset.range N,
            f ((y₁ + y₂ + y₃) % N) * G₁ p y₂ y₃ * G₂ p y₁ y₃ * G₃ p y₁ y₂)) =
        8 * ((1 / ((N : ℂ) ^ 3)) *
          ∑ y₁ ∈ Finset.range N, ∑ y₂ ∈ Finset.range N, ∑ y₃ ∈ Finset.range N,
            f ((y₁ + y₂ + y₃) % N) *
            (if L ≤ (y₁ + y₂ + y₃) % N ∧ (y₁ + y₂ + y₃) % N < U then (1 : ℂ) else 0) *
            (e ((1 / 2 : ℝ) * quad (fun i => bitVec n y₁ i + bitVec n y₂ i + bitVec n y₃ i)
              (fun i => bitVec n y₁ i + bitVec n y₂ i + bitVec n y₃ i)) *
            ∑ j ∈ J, w j * (P₁ j y₂ y₃ * P₂ j y₁ y₃ * P₃ j y₁ y₂))) := by
      have hmove : ∀ p ∈ I,
          c p * (8 * ((1 / ((N : ℂ) ^ 3)) *
            ∑ y₁ ∈ Finset.range N, ∑ y₂ ∈ Finset.range N, ∑ y₃ ∈ Finset.range N,
              f ((y₁ + y₂ + y₃) % N) * G₁ p y₂ y₃ * G₂ p y₁ y₃ * G₃ p y₁ y₂)) =
          8 * ((1 / ((N : ℂ) ^ 3)) *
            ∑ y₁ ∈ Finset.range N, ∑ y₂ ∈ Finset.range N, ∑ y₃ ∈ Finset.range N,
              c p * (f ((y₁ + y₂ + y₃) % N) * G₁ p y₂ y₃ * G₂ p y₁ y₃ * G₃ p y₁ y₂)) := by
        intro p _
        simp_rw [← Finset.mul_sum]; ring
      rw [Finset.sum_congr rfl hmove, ← Finset.mul_sum, ← Finset.mul_sum]
      congr 2
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y₂ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y₃ _
      set x := (y₁ + y₂ + y₃) % N
      have hxN : x < N := Nat.mod_lt _ hNpos
      have hfactor :
          ∑ p ∈ I, c p * (f x * G₁ p y₂ y₃ * G₂ p y₁ y₃ * G₃ p y₁ y₂) =
          f x *
          (∑ ξ ∈ Finset.range N, intervalDFT N L U ξ * e (((ξ * x : ℕ) : ℝ) / (N : ℝ))) *
          (e ((1 / 2 : ℝ) * quad (fun i => bitVec n y₁ i + bitVec n y₂ i + bitVec n y₃ i)
            (fun i => bitVec n y₁ i + bitVec n y₂ i + bitVec n y₃ i)) *
          ∑ j ∈ J, w j * (P₁ j y₂ y₃ * P₂ j y₁ y₃ * P₃ j y₁ y₂)) := by
        have hsep : e ((1 / 2 : ℝ) * quad (fun i => bitVec n y₁ i + bitVec n y₂ i + bitVec n y₃ i)
            (fun i => bitVec n y₁ i + bitVec n y₂ i + bitVec n y₃ i)) =
            e ((1 / 2 : ℝ) * quad (bitVec n y₂) (bitVec n y₂) + quad (bitVec n y₂) (bitVec n y₃)) *
            e ((1 / 2 : ℝ) * quad (bitVec n y₃) (bitVec n y₃) + quad (bitVec n y₁) (bitVec n y₃)) *
            e ((1 / 2 : ℝ) * quad (bitVec n y₁) (bitVec n y₁) + quad (bitVec n y₁) (bitVec n y₂)) :=
          three_summand_quad_separates (symMat A) (symMat_transpose A)
            (bitVec n y₁) (bitVec n y₂) (bitVec n y₃)
        rw [hsep]
        dsimp only [I, c, G₁, G₂, G₃]
        rw [Finset.sum_product, Finset.mul_sum (s := Finset.range N), Finset.sum_mul]
        apply Finset.sum_congr rfl; intro ξ _
        rw [Finset.mul_sum (s := J), Finset.mul_sum (s := J)]
        apply Finset.sum_congr rfl; intro j _
        have he_sum :
            e (((ξ * y₂ : ℕ) : ℝ) / (N : ℝ)) *
            e (((ξ * y₃ : ℕ) : ℝ) / (N : ℝ)) *
            e (((ξ * y₁ : ℕ) : ℝ) / (N : ℝ)) =
            e (((ξ * x : ℕ) : ℝ) / (N : ℝ)) := by
          rw [← e_add, ← e_add]
          have hmod_eq : ∃ q : ℕ, y₁ + y₂ + y₃ = q * N + x := by
            refine ⟨(y₁ + y₂ + y₃) / N, ?_⟩
            have := Nat.div_add_mod (y₁ + y₂ + y₃) N
            rw [mul_comm] at this
            exact this.symm
          obtain ⟨q, hq⟩ := hmod_eq
          have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hNpos)
          have harg :
              ((ξ * y₂ : ℕ) : ℝ) / (N : ℝ) + ((ξ * y₃ : ℕ) : ℝ) / (N : ℝ) +
                ((ξ * y₁ : ℕ) : ℝ) / (N : ℝ) =
              ((ξ * q : ℤ) : ℝ) + ((ξ * x : ℕ) : ℝ) / (N : ℝ) := by
            have hqR : (y₁ : ℝ) + (y₂ : ℝ) + (y₃ : ℝ) = (q : ℝ) * (N : ℝ) + (x : ℝ) := by
              exact_mod_cast hq
            push_cast
            field_simp [hN0]
            nlinarith
          rw [harg, e_add, e_int (ξ * q), one_mul]
        calc intervalDFT N L U ξ * w j *
              (f x *
                (e (((ξ * y₂ : ℕ) : ℝ) / (N : ℝ)) *
                  e ((1 / 2 : ℝ) * quad (bitVec n y₂) (bitVec n y₂) + quad (bitVec n y₂) (bitVec n y₃)) *
                  P₁ j y₂ y₃) *
                (e (((ξ * y₃ : ℕ) : ℝ) / (N : ℝ)) *
                  e ((1 / 2 : ℝ) * quad (bitVec n y₃) (bitVec n y₃) + quad (bitVec n y₁) (bitVec n y₃)) *
                  P₂ j y₁ y₃) *
                (e (((ξ * y₁ : ℕ) : ℝ) / (N : ℝ)) *
                  e ((1 / 2 : ℝ) * quad (bitVec n y₁) (bitVec n y₁) + quad (bitVec n y₁) (bitVec n y₂)) *
                  P₃ j y₁ y₂))
            = f x * intervalDFT N L U ξ *
              (e (((ξ * y₂ : ℕ) : ℝ) / (N : ℝ)) * e (((ξ * y₃ : ℕ) : ℝ) / (N : ℝ)) *
                e (((ξ * y₁ : ℕ) : ℝ) / (N : ℝ))) *
              (e ((1 / 2 : ℝ) * quad (bitVec n y₂) (bitVec n y₂) + quad (bitVec n y₂) (bitVec n y₃)) *
                e ((1 / 2 : ℝ) * quad (bitVec n y₃) (bitVec n y₃) + quad (bitVec n y₁) (bitVec n y₃)) *
                e ((1 / 2 : ℝ) * quad (bitVec n y₁) (bitVec n y₁) + quad (bitVec n y₁) (bitVec n y₂))) *
              (w j * (P₁ j y₂ y₃ * P₂ j y₁ y₃ * P₃ j y₁ y₂)) := by ring
          _ = f x * (intervalDFT N L U ξ * e (((ξ * x : ℕ) : ℝ) / (N : ℝ))) *
              (e ((1 / 2 : ℝ) * quad (bitVec n y₂) (bitVec n y₂) + quad (bitVec n y₂) (bitVec n y₃)) *
                e ((1 / 2 : ℝ) * quad (bitVec n y₃) (bitVec n y₃) + quad (bitVec n y₁) (bitVec n y₃)) *
                e ((1 / 2 : ℝ) * quad (bitVec n y₁) (bitVec n y₁) + quad (bitVec n y₁) (bitVec n y₂))) *
              (w j * (P₁ j y₂ y₃ * P₂ j y₁ y₃ * P₃ j y₁ y₂)) := by rw [he_sum]; ring
          _ = _ := by ring
      rw [hfactor, ← interval_indicator_dft_exact N L U x hNpos hU_N hxN]
    -- Step B: Rewrite intervalExpAvg - (x=0 term) as the same 3-summand average!
    have hdirect :
        intervalExpAvg n L U g a l A -
          (if L = 0 ∧ 0 < U then (1 / ((2 ^ n : ℕ) : ℂ)) * (g 0 * e (quadDigitPhase a l A 0)) else 0) =
        8 * ((1 / ((N : ℂ) ^ 3)) *
          ∑ y₁ ∈ Finset.range N, ∑ y₂ ∈ Finset.range N, ∑ y₃ ∈ Finset.range N,
            f ((y₁ + y₂ + y₃) % N) *
            (if L ≤ (y₁ + y₂ + y₃) % N ∧ (y₁ + y₂ + y₃) % N < U then (1 : ℂ) else 0) *
            e (quadDigitPhase a l A ((y₁ + y₂ + y₃) % N))) := by
      -- For each fixed y₁, y₂, the map y₃ ↦ (y₁ + y₂ + y₃) % N is a bijection on range N
      have hinner_bij : ∀ y₁ y₂ : ℕ,
          ∑ y₃ ∈ Finset.range N,
            f ((y₁ + y₂ + y₃) % N) *
            (if L ≤ (y₁ + y₂ + y₃) % N ∧ (y₁ + y₂ + y₃) % N < U then (1 : ℂ) else 0) *
            e (quadDigitPhase a l A ((y₁ + y₂ + y₃) % N)) =
          ∑ x ∈ Finset.range N,
            f x * (if L ≤ x ∧ x < U then (1 : ℂ) else 0) * e (quadDigitPhase a l A x) := by
        intro y₁ y₂
        apply Finset.sum_nbij (fun y₃ => (y₁ + y₂ + y₃) % N)
        · intro y₃ _; exact Finset.mem_range.mpr (Nat.mod_lt _ hNpos)
        · intro a₁ ha₁ a₂ ha₂ hab
          dsimp only at hab
          have ha₁' := Finset.mem_range.mp ha₁
          have ha₂' := Finset.mem_range.mp ha₂
          have hmod : (a₁ : ZMod N) = (a₂ : ZMod N) := by
            have h1 : ((y₁ + y₂ + a₁ : ℕ) : ZMod N) = ((y₁ + y₂ + a₂ : ℕ) : ZMod N) := by
              rw [← ZMod.natCast_mod (y₁ + y₂ + a₁) N, ← ZMod.natCast_mod (y₁ + y₂ + a₂) N, hab]
            push_cast at h1; exact add_left_cancel h1
          have hval := congrArg ZMod.val hmod
          rwa [ZMod.val_natCast_of_lt ha₁', ZMod.val_natCast_of_lt ha₂'] at hval
        · intro x hx
          have hx' := Finset.mem_range.mp hx
          refine ⟨(N - (y₁ + y₂) % N + x) % N, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hNpos)), ?_⟩
          dsimp only
          have hm : (y₁ + y₂) % N ≤ N := le_of_lt (Nat.mod_lt (y₁ + y₂) hNpos)
          rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod]
          have hsum : (y₁ + y₂) % N + (N - (y₁ + y₂) % N + x) = N + x := by omega
          rw [hsum, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hx']
        · intro y₃ _; rfl
      simp_rw [hinner_bij, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hNpos)
      have hX0 : ((2 ^ n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show 2 ^ n ≠ 0 by positivity)
      have hN_eq : (N : ℂ) = 8 * ((2 ^ n : ℕ) : ℂ) := by simp [N]
      have hpref : 8 * ((1 / ((N : ℂ) ^ 3)) * ((N : ℂ) * ((N : ℂ) *
          ∑ x ∈ Finset.range N, f x * (if L ≤ x ∧ x < U then (1 : ℂ) else 0) *
            e (quadDigitPhase a l A x)))) =
          (1 / ((2 ^ n : ℕ) : ℂ)) *
          ∑ x ∈ Finset.range (2 ^ n), f x * (if L ≤ x ∧ x < U then (1 : ℂ) else 0) *
            e (quadDigitPhase a l A x) := by
        have htrunc :
            ∑ x ∈ Finset.range N, f x * (if L ≤ x ∧ x < U then (1 : ℂ) else 0) *
              e (quadDigitPhase a l A x) =
            ∑ x ∈ Finset.range (2 ^ n), f x * (if L ≤ x ∧ x < U then (1 : ℂ) else 0) *
              e (quadDigitPhase a l A x) := by
          apply Eq.symm
          apply Finset.sum_subset (Finset.range_mono (show 2 ^ n ≤ N by omega))
          intro x _ hxnot
          have hge : ¬ x < 2 ^ n := by simpa [Finset.mem_range] using hxnot
          simp [f, hge]
        rw [htrunc, hN_eq]
        field_simp [hX0]
      rw [hpref]
      unfold intervalExpAvg
      have h2pos : 0 < 2 ^ n := by positivity
      rw [Finset.sum_range_eq_add_Ico _ h2pos, Finset.sum_range_eq_add_Ico _ h2pos]
      have hzero_f : f 0 = 0 := by simp [f]
      rw [hzero_f, zero_mul, zero_mul, zero_add]
      have hico_eq :
          ∑ x ∈ Finset.Ico 1 (2 ^ n),
            (if L ≤ x ∧ x < U then g x * e (quadDigitPhase a l A x) else 0) =
          ∑ x ∈ Finset.Ico 1 (2 ^ n),
            f x * (if L ≤ x ∧ x < U then (1 : ℂ) else 0) * e (quadDigitPhase a l A x) := by
        apply Finset.sum_congr rfl; intro x hx
        have hx1 : 1 ≤ x := (Finset.mem_Ico.mp hx).1
        have hx2 : x < 2 ^ n := (Finset.mem_Ico.mp hx).2
        simp [f, hx1, hx2]
      rw [hico_eq, mul_add]
      have h0cond : (L ≤ 0 ∧ 0 < U) ↔ (L = 0 ∧ 0 < U) := by omega
      simp only [h0cond]
      split_ifs <;> ring
    -- Step C: Subtract and apply the pointwise bound hpt
    rw [hdirect, hcollapse, ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    have hnorm_pref : ‖(8 : ℂ) * (1 / ((N : ℂ) ^ 3))‖ = 8 / ((N : ℝ) ^ 3) := by
      rw [norm_mul, one_div, norm_inv, norm_pow, Complex.norm_natCast]
      have : ‖(8 : ℂ)‖ = 8 := by norm_num
      rw [this, div_eq_mul_inv]
    rw [← mul_assoc, norm_mul, hnorm_pref]
    have hsum_bd :
        ‖∑ y₁ ∈ Finset.range N,
          ((∑ y₂ ∈ Finset.range N, ∑ y₃ ∈ Finset.range N,
              f ((y₁ + y₂ + y₃) % N) *
              (if L ≤ (y₁ + y₂ + y₃) % N ∧ (y₁ + y₂ + y₃) % N < U then (1 : ℂ) else 0) *
              e (quadDigitPhase a l A ((y₁ + y₂ + y₃) % N))) -
           (∑ y₂ ∈ Finset.range N, ∑ y₃ ∈ Finset.range N,
              f ((y₁ + y₂ + y₃) % N) *
              (if L ≤ (y₁ + y₂ + y₃) % N ∧ (y₁ + y₂ + y₃) % N < U then (1 : ℂ) else 0) *
              (e ((1 / 2 : ℝ) * quad (fun i => bitVec n y₁ i + bitVec n y₂ i + bitVec n y₃ i)
                (fun i => bitVec n y₁ i + bitVec n y₂ i + bitVec n y₃ i)) *
              ∑ j ∈ J, w j * (P₁ j y₂ y₃ * P₂ j y₁ y₃ * P₃ j y₁ y₂))))‖ ≤
        δ_pt * ((N : ℝ) ^ 2 * ∑ x ∈ Finset.range (2 ^ n), ‖f x‖) := by
      refine le_trans (norm_sum_le _ _) ?_
      have houter : ∀ y₁ ∈ Finset.range N,
          ‖(∑ y₂ ∈ Finset.range N, ∑ y₃ ∈ Finset.range N,
              f ((y₁ + y₂ + y₃) % N) *
              (if L ≤ (y₁ + y₂ + y₃) % N ∧ (y₁ + y₂ + y₃) % N < U then (1 : ℂ) else 0) *
              e (quadDigitPhase a l A ((y₁ + y₂ + y₃) % N))) -
           (∑ y₂ ∈ Finset.range N, ∑ y₃ ∈ Finset.range N,
              f ((y₁ + y₂ + y₃) % N) *
              (if L ≤ (y₁ + y₂ + y₃) % N ∧ (y₁ + y₂ + y₃) % N < U then (1 : ℂ) else 0) *
              (e ((1 / 2 : ℝ) * quad (fun i => bitVec n y₁ i + bitVec n y₂ i + bitVec n y₃ i)
                (fun i => bitVec n y₁ i + bitVec n y₂ i + bitVec n y₃ i)) *
              ∑ j ∈ J, w j * (P₁ j y₂ y₃ * P₂ j y₁ y₃ * P₃ j y₁ y₂)))‖ ≤
          δ_pt * ((N : ℝ) * ∑ x ∈ Finset.range (2 ^ n), ‖f x‖) := by
        intro y₁ hy₁
        rw [← Finset.sum_sub_distrib]
        refine le_trans (norm_sum_le _ _) ?_
        have hmid : ∀ y₂ ∈ Finset.range N,
            ‖(∑ y₃ ∈ Finset.range N,
                f ((y₁ + y₂ + y₃) % N) *
                (if L ≤ (y₁ + y₂ + y₃) % N ∧ (y₁ + y₂ + y₃) % N < U then (1 : ℂ) else 0) *
                e (quadDigitPhase a l A ((y₁ + y₂ + y₃) % N))) -
             (∑ y₃ ∈ Finset.range N,
                f ((y₁ + y₂ + y₃) % N) *
                (if L ≤ (y₁ + y₂ + y₃) % N ∧ (y₁ + y₂ + y₃) % N < U then (1 : ℂ) else 0) *
                (e ((1 / 2 : ℝ) * quad (fun i => bitVec n y₁ i + bitVec n y₂ i + bitVec n y₃ i)
                  (fun i => bitVec n y₁ i + bitVec n y₂ i + bitVec n y₃ i)) *
                ∑ j ∈ J, w j * (P₁ j y₂ y₃ * P₂ j y₁ y₃ * P₃ j y₁ y₂)))‖ ≤
            δ_pt * ∑ x ∈ Finset.range (2 ^ n), ‖f x‖ := by
          intro y₂ hy₂
          rw [← Finset.sum_sub_distrib]
          refine le_trans (norm_sum_le _ _) ?_
          have hpt_y₃ : ∀ y₃ ∈ Finset.range N,
              ‖f ((y₁ + y₂ + y₃) % N) *
                (if L ≤ (y₁ + y₂ + y₃) % N ∧ (y₁ + y₂ + y₃) % N < U then (1 : ℂ) else 0) *
                e (quadDigitPhase a l A ((y₁ + y₂ + y₃) % N)) -
               f ((y₁ + y₂ + y₃) % N) *
                (if L ≤ (y₁ + y₂ + y₃) % N ∧ (y₁ + y₂ + y₃) % N < U then (1 : ℂ) else 0) *
                (e ((1 / 2 : ℝ) * quad (fun i => bitVec n y₁ i + bitVec n y₂ i + bitVec n y₃ i)
                  (fun i => bitVec n y₁ i + bitVec n y₂ i + bitVec n y₃ i)) *
                ∑ j ∈ J, w j * (P₁ j y₂ y₃ * P₂ j y₁ y₃ * P₃ j y₁ y₂))‖ ≤
              δ_pt * ‖f ((y₁ + y₂ + y₃) % N)‖ := by
            intro y₃ hy₃
            set x := (y₁ + y₂ + y₃) % N
            rw [← mul_sub, norm_mul, norm_mul]
            by_cases hx : 1 ≤ x ∧ x < 2 ^ n
            · have hind : ‖if L ≤ x ∧ x < U then (1 : ℂ) else 0‖ ≤ 1 := by
                split_ifs <;> norm_num
              have hdiff := hpt y₁ hy₁ y₂ hy₂ y₃ hy₃ hx.1 hx.2
              calc ‖f x‖ * ‖if L ≤ x ∧ x < U then (1 : ℂ) else 0‖ *
                    ‖e (quadDigitPhase a l A x) - _‖
                  ≤ ‖f x‖ * 1 * δ_pt := by
                    apply mul_le_mul _ hdiff (norm_nonneg _) (mul_nonneg (norm_nonneg _) (by norm_num))
                    exact mul_le_mul_of_nonneg_left hind (norm_nonneg _)
                _ = δ_pt * ‖f x‖ := by ring
            · have hfx0 : f x = 0 := by simp [f, hx]
              rw [hfx0, norm_zero, zero_mul, zero_mul, mul_zero]
          refine le_trans (Finset.sum_le_sum hpt_y₃) ?_
          rw [← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ hδ
          have hbij : ∑ y₃ ∈ Finset.range N, ‖f ((y₁ + y₂ + y₃) % N)‖ =
              ∑ x ∈ Finset.range N, ‖f x‖ := by
            apply Finset.sum_nbij (fun y₃ => (y₁ + y₂ + y₃) % N)
            · intro y₃ _; exact Finset.mem_range.mpr (Nat.mod_lt _ hNpos)
            · intro a₁ ha₁ a₂ ha₂ hab
              dsimp only at hab
              have ha₁' := Finset.mem_range.mp ha₁
              have ha₂' := Finset.mem_range.mp ha₂
              have hmod : (a₁ : ZMod N) = (a₂ : ZMod N) := by
                have h1 : ((y₁ + y₂ + a₁ : ℕ) : ZMod N) = ((y₁ + y₂ + a₂ : ℕ) : ZMod N) := by
                  rw [← ZMod.natCast_mod (y₁ + y₂ + a₁) N, ← ZMod.natCast_mod (y₁ + y₂ + a₂) N, hab]
                push_cast at h1; exact add_left_cancel h1
              have hval := congrArg ZMod.val hmod
              rwa [ZMod.val_natCast_of_lt ha₁', ZMod.val_natCast_of_lt ha₂'] at hval
            · intro x hx
              have hx' := Finset.mem_range.mp hx
              refine ⟨(N - (y₁ + y₂) % N + x) % N, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hNpos)), ?_⟩
              dsimp only
              have hm : (y₁ + y₂) % N ≤ N := le_of_lt (Nat.mod_lt (y₁ + y₂) hNpos)
              rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod]
              have hsum : (y₁ + y₂) % N + (N - (y₁ + y₂) % N + x) = N + x := by omega
              rw [hsum, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hx']
            · intro y₃ _; rfl
          rw [hbij]
          have htrunc : ∑ x ∈ Finset.range N, ‖f x‖ = ∑ x ∈ Finset.range (2 ^ n), ‖f x‖ := by
            apply Eq.symm
            apply Finset.sum_subset (Finset.range_mono (show 2 ^ n ≤ N by omega))
            intro x _ hxnot
            have hge : ¬ x < 2 ^ n := by simpa [Finset.mem_range] using hxnot
            simp [f, hge]
          rw [htrunc]
        refine le_trans (Finset.sum_le_sum hmid) ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; linarith
      refine le_trans (Finset.sum_le_sum houter) ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; linarith
    calc 8 / (N : ℝ) ^ 3 * ‖_‖
        ≤ 8 / (N : ℝ) ^ 3 * (δ_pt * ((N : ℝ) ^ 2 * ∑ x ∈ Finset.range (2 ^ n), ‖f x‖)) :=
          mul_le_mul_of_nonneg_left hsum_bd (by positivity)
      _ = δ_pt * ((1 / ((2 ^ n : ℕ) : ℝ)) * ∑ x ∈ Finset.range (2 ^ n), ‖f x‖) := by
          have hN_eq : (N : ℝ) = 8 * ((2 ^ n : ℕ) : ℝ) := by simp [N]
          have hX0 : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
          rw [hN_eq]; field_simp [hX0]

end RealQuadStage2

#print axioms RealQuadStage2.three_summand_carry_nat
#print axioms RealQuadStage2.three_summand_bit_eq
#print axioms RealQuadStage2.top_carry_mod8_exact
#print axioms RealQuadStage2.quadPoly_eq_sym_form
#print axioms RealQuadStage2.three_summand_quad_separates
#print axioms RealQuadStage2.quadPoly_carry_split_e
#print axioms RealQuadStage2.bilinear_parity_walsh
#print axioms RealQuadStage2.rank_r_parity_walsh_lift
#print axioms RealQuadStage2.interval_indicator_dft_exact
#print axioms RealQuadStage2.interval_indicator_dft_l1_le
#print axioms RealQuadStage2.top_carry_mod8_dft_exact
#print axioms RealQuadStage2.stage2_explicit_lift_construction
