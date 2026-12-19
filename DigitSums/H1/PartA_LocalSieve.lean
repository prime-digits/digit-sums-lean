import Mathlib

/-!
# Unconditional Proof of `LocalSieveComparison` (Paper 1, Section 5)

Namespace: `DigitSums.H1.PartA`

This standalone module proves `LocalSieveComparison b r d a` for ALL `b ≥ 2`, `r ≥ 2`, `d ≥ 1`,
and `0 < a < 1/2` **100% unconditionally** (ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`,
ZERO external analytic hypotheses).

Main theorems:
1. `modq_vs_poly_bound` (Claim `(5.3)` / `eq:modq-vs-poly` of `Paper1-v3.6.tex`):
   For coprime `q ≥ 2, r ≥ 1` and `d ≥ 1`, there exist `C ≥ 1` and `0 ≤ ρ < 1` such that
   for all `k ≥ 0`, `u : ℤ` with `gcd(u, q) = 1`, and `P : MvPolynomial (Fin k) ℤ` of
   `totalDegree ≤ d`,
   `‖2^{-k} ∑_{x ∈ {0,1}^k} e(u (∑ x_i)/q + P(x)/r)‖ ≤ C ρ^k`.
2. `lambdaW_diff_harmonic_expansion`:
   Exact finite harmonic expansion of `LambdaW W m - LambdaW (W * D) m` over squarefree `D`
   with `(W, D) = 1`, with all frequencies `U / q` having `q ∣ D`, `q ≥ 2`, `(U, q) = 1`,
   and the `1_{(m, W_r) = 1}` factor absorbed into degree-1 digit polynomials mod `r`.
3. `localSieveComparison_proved`:
   Full unconditional proof of `LocalSieveComparison b r d a` (Clause 4 of Theorem 1.1(a))
   via fixed-scale base-`b` block decomposition, `ord_q(b)` residue-class subsampling, and
   `{0, 1}`-vs-`{2, ..., b-1}` binomial conditioning.
-/

noncomputable section

open scoped BigOperators
open Complex Real Finset

namespace DigitSums.H1.PartA

/-! ### 0. Frozen Specification Definitions (verbatim from `PartA_Spec.lean`) -/

def digit (b i m : ℕ) : ℕ := (m / b ^ i) % b

def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

def rad (k : ℕ) : ℕ := ∏ p ∈ k.primeFactors, p

def LambdaW (W m : ℕ) : ℝ :=
  if Nat.Coprime m W then (W : ℝ) / (Nat.totient W : ℝ) else 0

def evalDigitPoly (b n : ℕ) (Q : MvPolynomial (Fin n) ℤ) (m : ℕ) : ℤ :=
  MvPolynomial.eval (fun i : Fin n => (digit b i.1 m : ℤ)) Q

abbrev CellIdx (b l : ℕ) := (Fin l → Fin b) × (Fin l → Fin b)

def inCell (b n l : ℕ) (z : CellIdx b l) (m : ℕ) : Prop :=
  1 ≤ m ∧ m < b ^ n ∧
    (∀ i : Fin l, digit b i.1 m = (z.1 i).1) ∧
    (∀ i : Fin l, digit b (n - l + i.1) m = (z.2 i).1)

instance instDecidableInCell (b n l : ℕ) (z : CellIdx b l) (m : ℕ) :
    Decidable (inCell b n l z m) := by
  unfold inCell
  infer_instance

def cellInterval (b n l : ℕ) (z : CellIdx b l) (A B : ℕ) : Finset ℕ :=
  (Finset.Ico 1 (b ^ n)).filter (fun m => inCell b n l z m ∧ A ≤ m ∧ m ≤ B)

def primorial (H : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 H).filter Nat.Prime, p

def LocalSieveComparison (b r d : ℕ) (a : ℝ) : Prop :=
  ∀ (H : ℕ), rad (b * r) ∣ primorial H →
    ∃ cH CH : ℝ, 0 < cH ∧ 0 < CH ∧
      ∀ (n : ℕ), 1 ≤ n →
        let N : ℝ := (b ^ n : ℝ)
        let l : ℕ := Nat.floor (a * (n : ℝ))
        let W : ℕ := rad (b * r)
        let WH : ℕ := primorial H
        ∀ (A B : CellIdx b l → ℕ)
          (Q : CellIdx b l → MvPolynomial (Fin n) ℤ),
          (∀ z, (Q z).totalDegree ≤ d) →
          N⁻¹ * ∑ z : CellIdx b l,
            ‖∑ m ∈ cellInterval b n l z (A z) (B z),
              ((LambdaW W m - LambdaW WH m : ℝ) : ℂ) *
                e ((evalDigitPoly b n (Q z) m : ℝ) / (r : ℝ))‖
            ≤ CH * Real.exp (-cH * (n : ℝ))

/-! ### 1. Basic Character Identities -/

private lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private lemma e_neg (x : ℝ) : e (-x) = starRingEnd ℂ (e x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]

private lemma e_sub (x y : ℝ) : e (x - y) = e x * starRingEnd ℂ (e y) := by
  rw [sub_eq_add_neg, e_add, e_neg]

private lemma e_zero : e 0 = 1 := by
  unfold e
  simp

private lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  have h : 2 * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  have h : 2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma e_add_int (x : ℝ) (k : ℤ) : e (x + (k : ℝ)) = e x := by
  rw [e_add, e_int, mul_one]

private lemma e_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    e (∑ i ∈ s, f i) = ∏ i ∈ s, e (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [e_zero]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.prod_cons, e_add, ih]

private lemma e_div_eq_one_of_dvd {a m : ℤ} (hm : m ≠ 0) (h : m ∣ a) :
    e ((a : ℝ) / (m : ℝ)) = 1 := by
  rcases h with ⟨k, rfl⟩
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have : ((m * k : ℤ) : ℝ) / (m : ℝ) = (k : ℝ) := by
    push_cast
    field_simp [hmR]
  rw [this, e_int]

/-! ### 2. Self-Contained Cube Monotonicity & Difference-Operator Annihilation -/

private def conjParity (b : Bool) (z : ℂ) : ℂ :=
  if b then starRingEnd ℂ z else z

private lemma conjParity_xor (a b : Bool) (z : ℂ) :
    conjParity (xor a b) z = conjParity a (conjParity b z) := by
  cases a <;> cases b <;> simp [conjParity]

private lemma conjParity_mul (b : Bool) (z w : ℂ) :
    conjParity b (z * w) = conjParity b z * conjParity b w := by
  cases b <;> simp [conjParity]

private lemma conjParity_e (b : Bool) (t : ℝ) :
    conjParity b (e t) = e ((if b then (-1 : ℝ) else 1) * t) := by
  cases b
  · simp [conjParity]
  · simp [conjParity, e_neg]

private def boolParity {J : ℕ} (ω : Fin J → Bool) : Bool :=
  (((Finset.univ : Finset (Fin J)).filter (fun j => ω j = true)).card % 2 == 1)

private def cubeVertex {G : Type*} [AddCommGroup G] {J : ℕ} (y : G) (h : Fin J → G) (ω : Fin J → Bool) : G :=
  y + ∑ j : Fin J, if ω j then h j else 0

private def cubeProd {G : Type*} [AddCommGroup G] {J : ℕ} (g : G → ℂ) (y : G) (h : Fin J → G) : ℂ :=
  ∏ ω : Fin J → Bool, conjParity (boolParity ω) (g (cubeVertex y h ω))

private def cubeAvg {G : Type*} [AddCommGroup G] [Fintype G] (J : ℕ) (g : G → ℂ) : ℂ :=
  ((Fintype.card G : ℂ) ^ (J + 1))⁻¹ * ∑ h : Fin J → G, ∑ y : G, cubeProd g y h

private lemma sq_sum_le_card_mul_sum_sq' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa using h

private lemma cubeAvg_one {G : Type*} [AddCommGroup G] [Fintype G] (g : G → ℂ) :
    cubeAvg 1 g = (‖((Fintype.card G : ℂ)⁻¹) * ∑ y : G, g y‖ ^ 2 : ℝ) := by
  unfold cubeAvg cubeProd
  have hprod : ∀ (h : Fin 1 → G) (y : G),
      ∏ ω : Fin 1 → Bool, conjParity (boolParity ω) (g (cubeVertex y h ω)) =
        g y * starRingEnd ℂ (g (y + h 0)) := by
    intro h y
    have heq : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ => false, fun _ => true} := by
      ext ω
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases h0 : ω 0
      · left; ext i; fin_cases i; exact h0
      · right; ext i; fin_cases i; exact h0
    rw [heq, Finset.prod_pair (by intro hEq; have := congr_fun hEq 0; simp at this)]
    have hp0 : boolParity (fun _ : Fin 1 => false) = false := by decide
    have hp1 : boolParity (fun _ : Fin 1 => true) = true := by decide
    rw [hp0, hp1]
    simp [conjParity, cubeVertex]
  simp_rw [hprod]
  have hsum : ∑ h : Fin 1 → G, ∑ y : G, g y * starRingEnd ℂ (g (y + h 0)) =
      (∑ y : G, g y) * starRingEnd ℂ (∑ y : G, g y) := by
    rw [Finset.sum_comm]
    have hinner : ∀ y : G, ∑ h : Fin 1 → G, g y * starRingEnd ℂ (g (y + h 0)) =
        g y * starRingEnd ℂ (∑ z : G, g z) := by
      intro y
      rw [← Finset.mul_sum, map_sum]
      congr 1
      let e1 : (Fin 1 → G) ≃ G := Equiv.funUnique (Fin 1) G
      rw [← e1.symm.sum_comp]
      have hstep : ∀ z : G, starRingEnd ℂ (g (y + (e1.symm z) 0)) =
          starRingEnd ℂ (g (y + z)) := fun z => rfl
      simp_rw [hstep]
      exact Equiv.sum_comp (Equiv.addLeft y) (fun z => starRingEnd ℂ (g z))
    simp_rw [hinner, ← Finset.sum_mul]
  rw [hsum]
  have hnorm : ((Fintype.card G : ℂ) ^ 2)⁻¹ * ((∑ y : G, g y) * starRingEnd ℂ (∑ y : G, g y)) =
      (((Fintype.card G : ℂ)⁻¹) * ∑ y : G, g y) *
      starRingEnd ℂ (((Fintype.card G : ℂ)⁻¹) * ∑ y : G, g y) := by
    rw [map_mul, map_inv₀, map_natCast]
    ring
  rw [show (1 + 1 : ℕ) = 2 from rfl, hnorm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma cubeAvg_succ {G : Type*} [AddCommGroup G] [Fintype G] (J : ℕ) (g : G → ℂ) :
    cubeAvg (J + 1) g =
      ((Fintype.card G : ℂ) ^ J)⁻¹ *
        ∑ h : Fin J → G, (‖((Fintype.card G : ℂ)⁻¹) * ∑ y : G, cubeProd g y h‖ ^ 2 : ℝ) := by
  have hinner : ∀ (h : Fin J → G),
      (‖((Fintype.card G : ℂ)⁻¹) * ∑ y : G, cubeProd g y h‖ ^ 2 : ℝ) =
        ((Fintype.card G : ℂ) ^ 2)⁻¹ *
          ∑ h_last : G, ∑ y : G, cubeProd g y h * starRingEnd ℂ (cubeProd g (y + h_last) h) := by
    intro h
    have h1 := cubeAvg_one (fun y => cubeProd g y h)
    rw [← h1]
    unfold cubeAvg cubeProd
    congr 1
    let e1 : (Fin 1 → G) ≃ G := Equiv.funUnique (Fin 1) G
    rw [← e1.symm.sum_comp]
    apply Finset.sum_congr rfl
    intro h_last _
    apply Finset.sum_congr rfl
    intro y _
    have heq : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ => false, fun _ => true} := by
      ext ω
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases h0 : ω 0
      · left; ext i; fin_cases i; exact h0
      · right; ext i; fin_cases i; exact h0
    rw [heq, Finset.prod_pair (by intro hEq; have := congr_fun hEq 0; simp at this)]
    have hp0 : boolParity (fun _ : Fin 1 => false) = false := by decide
    have hp1 : boolParity (fun _ : Fin 1 => true) = true := by decide
    rw [hp0, hp1]
    have hv0 : cubeVertex y (e1.symm h_last) (fun _ => false) = y := by simp [cubeVertex]
    have hv1 : cubeVertex y (e1.symm h_last) (fun _ => true) = y + h_last := by simp [cubeVertex]; rfl
    rw [hv0, hv1]
    simp [conjParity]
  have hsum_inner :
      ∑ h : Fin J → G, ((‖((Fintype.card G : ℂ)⁻¹) * ∑ y : G, cubeProd g y h‖ ^ 2 : ℝ) : ℂ) =
      ∑ h : Fin J → G, ((Fintype.card G : ℂ) ^ 2)⁻¹ *
        ∑ h_last : G, ∑ y : G, cubeProd g y h * starRingEnd ℂ (cubeProd g (y + h_last) h) :=
    Finset.sum_congr rfl (fun h _ => hinner h)
  rw [Complex.ofReal_sum, hsum_inner, ← Finset.mul_sum]
  have hpow : ((Fintype.card G : ℂ) ^ J)⁻¹ * ((Fintype.card G : ℂ) ^ 2)⁻¹ =
      ((Fintype.card G : ℂ) ^ (J + 1 + 1))⁻¹ := by
    rw [← mul_inv, ← pow_add]
  rw [← mul_assoc, hpow]
  unfold cubeAvg
  congr 1
  let eqH : G × (Fin J → G) ≃ (Fin (J + 1) → G) := Fin.consEquiv (fun _ => G)
  rw [← eqH.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro h0 _
  apply Finset.sum_congr rfl
  intro y _
  unfold cubeProd
  let eqW : Bool × (Fin J → Bool) ≃ (Fin (J + 1) → Bool) := Fin.consEquiv (fun _ => Bool)
  rw [← eqW.prod_comp, Fintype.prod_prod_type]
  rw [Fintype.prod_bool, mul_comm]
  congr 1
  · apply Finset.prod_congr rfl
    intro ω _
    have hpar : boolParity (eqW (false, ω)) = boolParity ω := by
      unfold boolParity
      congr 2
      rw [Fin.card_filter_univ_succ]
      simp [eqW]
    have hvtx : cubeVertex y (eqH (h0, h)) (eqW (false, ω)) = cubeVertex y h ω := by
      unfold cubeVertex
      rw [Fin.sum_univ_succ]
      simp [eqW, eqH]
    rw [hpar, hvtx]
  · rw [map_prod]
    apply Finset.prod_congr rfl
    intro ω _
    have hpar : boolParity (eqW (true, ω)) = xor true (boolParity ω) := by
      unfold boolParity
      have hcard :
          ((Finset.univ : Finset (Fin (J + 1))).filter (fun j => eqW (true, ω) j = true)).card =
          ((Finset.univ : Finset (Fin J)).filter (fun j => ω j = true)).card + 1 := by
        rw [Fin.card_filter_univ_succ]
        simp [eqW, add_comm]
      rw [hcard]
      set m := ((Finset.univ : Finset (Fin J)).filter (fun j => ω j = true)).card
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [Nat.add_mod, hm]
    have hvtx : cubeVertex y (eqH (h0, h)) (eqW (true, ω)) =
        cubeVertex (y + h0) h ω := by
      unfold cubeVertex
      rw [Fin.sum_univ_succ]
      simp [eqW, eqH, add_assoc]
    rw [hpar, hvtx, conjParity_xor]
    simp [conjParity]

private theorem gowers_cube_monotonicity {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    (J : ℕ) (hJ : 1 ≤ J) (g : G → ℂ) :
    (cubeAvg J g).im = 0 ∧
    0 ≤ (cubeAvg J g).re ∧
    ‖((Fintype.card G : ℂ)⁻¹) * ∑ y : G, g y‖ ^ (2 ^ J) ≤ (cubeAvg J g).re := by
  induction J, hJ using Nat.le_induction with
  | base =>
    rw [cubeAvg_one]
    simp only [Complex.ofReal_im, Complex.ofReal_re, pow_one, true_and]
    exact ⟨sq_nonneg _, le_rfl⟩
  | succ k hk ih =>
    have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hstep := cubeAvg_succ k g
    have hre_form : cubeAvg (k + 1) g =
        (((Fintype.card G : ℝ) ^ k)⁻¹ *
          ∑ h : Fin k → G, ‖((Fintype.card G : ℂ)⁻¹) * ∑ y : G, cubeProd g y h‖ ^ 2 : ℝ) := by
      rw [hstep]
      push_cast
      rfl
    rw [hre_form]
    refine ⟨Complex.ofReal_im _, ?_, ?_⟩
    · rw [Complex.ofReal_re]
      exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hcard_pos.le _))
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    · rw [Complex.ofReal_re, pow_succ, pow_mul]
      have hcube_k : (cubeAvg k g).re =
          ((Fintype.card G : ℝ) ^ k)⁻¹ *
            ∑ h : Fin k → G, (((Fintype.card G : ℂ)⁻¹) * ∑ y : G, cubeProd g y h).re := by
        unfold cubeAvg
        rw [show k + 1 = k + 1 from rfl, pow_succ, mul_inv, mul_assoc, Finset.mul_sum]
        have hcast : (((Fintype.card G : ℂ) ^ k)⁻¹) = (((Fintype.card G : ℝ) ^ k)⁻¹ : ℝ) := by
          push_cast; rfl
        rw [hcast, Complex.re_ofReal_mul, Complex.re_sum]
      have hbound1 : ‖((Fintype.card G : ℂ)⁻¹) * ∑ y : G, g y‖ ^ (2 ^ k) ≤
          ((Fintype.card G : ℝ) ^ k)⁻¹ *
            ∑ h : Fin k → G, ‖((Fintype.card G : ℂ)⁻¹) * ∑ y : G, cubeProd g y h‖ := by
        calc ‖((Fintype.card G : ℂ)⁻¹) * ∑ y : G, g y‖ ^ (2 ^ k)
            ≤ (cubeAvg k g).re := ih.2.2
          _ = ((Fintype.card G : ℝ) ^ k)⁻¹ *
                ∑ h : Fin k → G, (((Fintype.card G : ℂ)⁻¹) * ∑ y : G, cubeProd g y h).re := hcube_k
          _ ≤ ((Fintype.card G : ℝ) ^ k)⁻¹ *
                ∑ h : Fin k → G, ‖((Fintype.card G : ℂ)⁻¹) * ∑ y : G, cubeProd g y h‖ := by
              apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (pow_nonneg hcard_pos.le _))
              exact Finset.sum_le_sum (fun h _ => Complex.re_le_norm _)
      have hcs :
          (∑ h : Fin k → G, ‖((Fintype.card G : ℂ)⁻¹) * ∑ y : G, cubeProd g y h‖) ^ 2 ≤
            ((Fintype.card G : ℝ) ^ k) *
              ∑ h : Fin k → G, ‖((Fintype.card G : ℂ)⁻¹) * ∑ y : G, cubeProd g y h‖ ^ 2 := by
        have h := sq_sum_le_card_mul_sum_sq'
          (Finset.univ : Finset (Fin k → G))
          (fun h => ‖((Fintype.card G : ℂ)⁻¹) * ∑ y : G, cubeProd g y h‖)
        simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using h
      calc (‖((Fintype.card G : ℂ)⁻¹) * ∑ y : G, g y‖ ^ (2 ^ k)) ^ 2
          ≤ (((Fintype.card G : ℝ) ^ k)⁻¹ *
              ∑ h : Fin k → G, ‖((Fintype.card G : ℂ)⁻¹) * ∑ y : G, cubeProd g y h‖) ^ 2 :=
            pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) hbound1 2
        _ = (((Fintype.card G : ℝ) ^ k)⁻¹) ^ 2 *
              (∑ h : Fin k → G, ‖((Fintype.card G : ℂ)⁻¹) * ∑ y : G, cubeProd g y h‖) ^ 2 := by
            rw [mul_pow]
        _ ≤ (((Fintype.card G : ℝ) ^ k)⁻¹) ^ 2 *
              (((Fintype.card G : ℝ) ^ k) *
                ∑ h : Fin k → G, ‖((Fintype.card G : ℂ)⁻¹) * ∑ y : G, cubeProd g y h‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = ((Fintype.card G : ℝ) ^ k)⁻¹ *
              ∑ h : Fin k → G, ‖((Fintype.card G : ℂ)⁻¹) * ∑ y : G, cubeProd g y h‖ ^ 2 := by
            have hne : (Fintype.card G : ℝ) ^ k ≠ 0 := pow_ne_zero k (ne_of_gt hcard_pos)
            field_simp [hne]

private theorem modq_base_case_product (k : ℕ) (t : ℝ) :
    ((2 ^ k : ℂ)⁻¹) *
      ∑ x : Fin k → Bool,
        e ((∑ i : Fin k, if x i then (1 : ℝ) else 0) * t)
      = ((1 + e t) / 2) ^ k := by
  have hprod :
      ∑ x : Fin k → Bool,
        e ((∑ i : Fin k, if x i then (1 : ℝ) else 0) * t)
      = ∏ _i : Fin k, (1 + e t) := by
    have h1 : ∀ x : Fin k → Bool,
        e ((∑ i : Fin k, if x i then (1 : ℝ) else 0) * t)
        = ∏ i : Fin k, if x i then e t else 1 := by
      intro x
      rw [Finset.sum_mul, e_sum]
      apply Finset.prod_congr rfl
      intro i _
      cases x i <;> simp [e_zero]
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun (_ : Fin k) (b : Bool) => if b then e t else 1)]
    apply Finset.prod_congr rfl
    intro _ _
    simp [add_comm]
  rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [div_pow, inv_eq_one_div, one_div_mul_eq_div]

private theorem norm_one_add_e_div_two (t : ℝ) :
    ‖(1 + e t) / 2‖ = |Real.cos (Real.pi * t)| := by
  unfold e
  have halg : ∀ z w : ℂ, z * w = 1 → (1 + z * z) / 2 = z * ((z + w) / 2) := by
    intro z w hzw; linear_combination -hzw / 2
  have harg : ((Real.pi * t : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I * (t : ℂ) := by
    push_cast; ring
  have hexp : Complex.exp (Real.pi * Complex.I * (t : ℂ)) *
      Complex.exp (Real.pi * Complex.I * (t : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hinv : Complex.exp (Real.pi * Complex.I * (t : ℂ)) *
      Complex.exp (-(Real.pi * Complex.I * (t : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hcos : (Real.cos (Real.pi * t) : ℂ) =
      (Complex.exp (Real.pi * Complex.I * (t : ℂ)) +
       Complex.exp (-(Real.pi * Complex.I * (t : ℂ)))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos, neg_mul, harg]
  have h1 : (1 + Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) / 2 =
      Complex.exp (Real.pi * Complex.I * (t : ℂ)) * (Real.cos (Real.pi * t) : ℂ) := by
    rw [← hexp, hcos]
    exact halg _ _ hinv
  rw [h1, norm_mul, ← harg, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

private theorem cJ_mod_ell_congruence {ℓ p m : ℕ} (hℓ : Nat.Prime ℓ) (hp : Nat.Prime p)
    (hne : ℓ ≠ p) :
    let J := ℓ ^ m
    ((∑ j ∈ (Finset.range (J + 1)).filter (fun j => j % p = J % p),
        ((-1 : ℤ) ^ j * (Nat.choose J j : ℤ)) : ℤ) : ZMod ℓ)
      = ((-1 : ℤ) ^ J : ZMod ℓ) := by
  intro J
  have hpnJ : ¬ (p ∣ J) := by
    intro hd
    have hd' : p ∣ ℓ := hp.dvd_of_dvd_pow hd
    exact hne (((Nat.prime_dvd_prime_iff_eq hp hℓ).mp hd').symm)
  have hJ_mem : J ∈ (Finset.range (J + 1)).filter (fun j => j % p = J % p) := by
    simp
  rw [← Finset.add_sum_erase _ _ hJ_mem]
  have hrest :
      ((∑ j ∈ ((Finset.range (J + 1)).filter (fun j => j % p = J % p)).erase J,
          ((-1 : ℤ) ^ j * (Nat.choose J j : ℤ)) : ℤ) : ZMod ℓ) = 0 := by
    push_cast
    apply Finset.sum_eq_zero
    intro j hj
    rcases Finset.mem_erase.mp hj with ⟨hj_ne, hj_flt⟩
    rcases Finset.mem_filter.mp hj_flt with ⟨hj_rng, hj_mod⟩
    have hj_lt : j < J := by
      rw [Finset.mem_range] at hj_rng
      omega
    have hj_pos : 0 < j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [Nat.zero_mod] at hj_mod
      exact hpnJ (Nat.dvd_of_mod_eq_zero hj_mod.symm)
    have hdvd : ℓ ∣ Nat.choose J j := by
      have : Fact (Nat.Prime ℓ) := ⟨hℓ⟩
      have hchar : (Nat.choose (ℓ ^ m) j : ZMod ℓ) = 0 := by
        have hpoly : (Polynomial.X + 1 : Polynomial (ZMod ℓ)) ^ (ℓ ^ m) =
            Polynomial.X ^ (ℓ ^ m) + 1 := by
          rw [add_pow_char_pow]
          simp
        have h1 : ((Polynomial.X + 1 : Polynomial (ZMod ℓ)) ^ (ℓ ^ m)).coeff j =
            (Nat.choose (ℓ ^ m) j : ZMod ℓ) := by
          rw [show (1 : Polynomial (ZMod ℓ)) = Polynomial.C 1 from rfl,
              Polynomial.coeff_X_add_C_pow]
          simp
        have h2 : (Polynomial.X ^ (ℓ ^ m) + 1 : Polynomial (ZMod ℓ)).coeff j = 0 := by
          rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
          have h1' : j ≠ ℓ ^ m := ne_of_lt hj_lt
          have h2' : j ≠ 0 := ne_of_gt hj_pos
          simp [h1', h2']
        rw [← h1, hpoly, h2]
      exact (ZMod.natCast_eq_zero_iff _ _).mp hchar
    have hz : (Nat.choose J j : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [hz, mul_zero]
  rw [Int.cast_add, hrest, add_zero, Nat.choose_self]
  simp

/-! ### 3. Annihilation of Degree-`≤ d` Polynomials mod `p^a` under `J`-Cube Differences -/

/-- Forward shift operator `T_h f y = f (y + h)`. -/
private def shiftOp {G A : Type*} [AddCommGroup G] (h : G) (f : G → A) : G → A :=
  fun y => f (y + h)

/-- Forward difference operator `Δ_h f y = f (y + h) - f y`. -/
private def dOp {G A : Type*} [AddCommGroup G] [AddCommGroup A] (h : G) (f : G → A) : G → A :=
  fun y => f (y + h) - f y

/-- Alternating `J`-cube sum `∑_{ω ∈ {0,1}^J} (-1)^{|ω|} f(y + ω · h)`. -/
private def cubeSum {G A : Type*} [AddCommGroup G] [AddCommGroup A] {J : ℕ}
    (f : G → A) (y : G) (h : Fin J → G) : A :=
  ∑ ω : Fin J → Bool, (if boolParity ω then (-1 : ℤ) else 1) • f (cubeVertex y h ω)

private lemma cubeSum_zero {G A : Type*} [AddCommGroup G] [AddCommGroup A]
    (f : G → A) (y : G) (h : Fin 0 → G) : cubeSum f y h = f y := by
  unfold cubeSum
  have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
    ext ω; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim ω Fin.elim0
  rw [huniv, Finset.sum_singleton]
  have hp : boolParity (Fin.elim0 : Fin 0 → Bool) = false := by decide
  rw [hp]
  simp [cubeVertex]

private lemma cubeSum_succ {G A : Type*} [AddCommGroup G] [AddCommGroup A] {J : ℕ}
    (f : G → A) (y : G) (h : Fin (J + 1) → G) :
    cubeSum f y h = - cubeSum (dOp (h 0) f) y (fun j => h j.succ) := by
  unfold cubeSum
  let eqW : Bool × (Fin J → Bool) ≃ (Fin (J + 1) → Bool) := Fin.consEquiv (fun _ => Bool)
  rw [← eqW.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  rw [← Finset.sum_neg_distrib]
  -- Split into `true` and `false` terms
  have htrue : ∀ ω : Fin J → Bool,
      (if boolParity (eqW (true, ω)) then (-1 : ℤ) else 1) • f (cubeVertex y h (eqW (true, ω))) =
      -((if boolParity ω then (-1 : ℤ) else 1) • f (cubeVertex y (fun j => h j.succ) ω + h 0)) := by
    intro ω
    have hpar : boolParity (eqW (true, ω)) = xor true (boolParity ω) := by
      unfold boolParity
      have hcard :
          ((Finset.univ : Finset (Fin (J + 1))).filter (fun j => eqW (true, ω) j = true)).card =
          ((Finset.univ : Finset (Fin J)).filter (fun j => ω j = true)).card + 1 := by
        rw [Fin.card_filter_univ_succ]; simp [eqW, add_comm]
      rw [hcard]
      set m := ((Finset.univ : Finset (Fin J)).filter (fun j => ω j = true)).card
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [Nat.add_mod, hm]
    have hvtx : cubeVertex y h (eqW (true, ω)) =
        cubeVertex y (fun j => h j.succ) ω + h 0 := by
      unfold cubeVertex
      rw [Fin.sum_univ_succ]
      simp only [eqW, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, ↓reduceIte]
      abel
    rw [hpar, hvtx]
    cases boolParity ω <;> simp
  have hfalse : ∀ ω : Fin J → Bool,
      (if boolParity (eqW (false, ω)) then (-1 : ℤ) else 1) • f (cubeVertex y h (eqW (false, ω))) =
      (if boolParity ω then (-1 : ℤ) else 1) • f (cubeVertex y (fun j => h j.succ) ω) := by
    intro ω
    have hpar : boolParity (eqW (false, ω)) = boolParity ω := by
      unfold boolParity; congr 2; rw [Fin.card_filter_univ_succ]; simp [eqW]
    have hvtx : cubeVertex y h (eqW (false, ω)) = cubeVertex y (fun j => h j.succ) ω := by
      unfold cubeVertex; rw [Fin.sum_univ_succ]; simp [eqW]
    rw [hpar, hvtx]
  simp_rw [htrue, hfalse]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  simp only [dOp, smul_sub]
  abel

private lemma cubeProd_e {G : Type*} [AddCommGroup G] {J : ℕ}
    (f : G → ℝ) (y : G) (h : Fin J → G) :
    cubeProd (fun z => e (f z)) y h =
      e (∑ ω : Fin J → Bool, (if boolParity ω then (-1 : ℝ) else 1) * f (cubeVertex y h ω)) := by
  unfold cubeProd
  rw [e_sum]
  apply Finset.prod_congr rfl
  intro ω _
  rw [conjParity_e]

/-- Iterated `D_e` operator `(Δ_e)^m f`. -/
private def dOpPow {G A : Type*} [AddCommGroup G] [AddCommGroup A] (e0 : G) :
    ℕ → (G → A) → (G → A)
  | 0, f => f
  | m + 1, f => dOp e0 (dOpPow e0 m f)

private lemma dOpPow_add {G A : Type*} [AddCommGroup G] [AddCommGroup A]
    (e0 : G) (m : ℕ) (f g : G → A) :
    dOpPow e0 m (fun y => f y + g y) = fun y => dOpPow e0 m f y + dOpPow e0 m g y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext y; simp only [dOpPow, ih, dOp]; abel

private lemma dOpPow_neg {G A : Type*} [AddCommGroup G] [AddCommGroup A]
    (e0 : G) (m : ℕ) (f : G → A) :
    dOpPow e0 m (fun y => -f y) = fun y => -dOpPow e0 m f y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext y; simp only [dOpPow, ih, dOp]; abel

private lemma dOpPow_zsmul {G A : Type*} [AddCommGroup G] [AddCommGroup A]
    (e0 : G) (m : ℕ) (c : ℤ) (f : G → A) :
    dOpPow e0 m (fun y => c • f y) = fun y => c • dOpPow e0 m f y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext y; simp only [dOpPow, ih, dOp, smul_sub]

private lemma dOpPow_comm_shift {G A : Type*} [AddCommGroup G] [AddCommGroup A]
    (e0 h : G) (m : ℕ) (f : G → A) :
    dOpPow e0 m (shiftOp h f) = shiftOp h (dOpPow e0 m f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext y; simp only [dOpPow, ih, dOp, shiftOp, add_right_comm]

private lemma dOpPow_comm_dOp {G A : Type*} [AddCommGroup G] [AddCommGroup A]
    (e0 e1 : G) (m : ℕ) (f : G → A) :
    dOpPow e0 m (dOp e1 f) = dOp e1 (dOpPow e0 m f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext y; simp only [dOpPow, ih, dOp, add_right_comm]; abel

private lemma dOpPow_add_exp {G A : Type*} [AddCommGroup G] [AddCommGroup A]
    (e0 : G) (m n : ℕ) (f : G → A) :
    dOpPow e0 (m + n) f = dOpPow e0 m (dOpPow e0 n f) := by
  induction m with
  | zero => simp [dOpPow]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [dOpPow, ih]

private lemma dOpPow_zero_fun {G A : Type*} [AddCommGroup G] [AddCommGroup A]
    (e0 : G) (m : ℕ) : dOpPow e0 m (fun _ : G => (0 : A)) = fun _ => 0 := by
  induction m with
  | zero => rfl
  | succ m ih => ext y; simp [dOpPow, ih, dOp]

/-- Binomial formula for `(Δ_{e0})^p f`: when `p • e0 = 0`, `f(y + p•e0) = f(y)`, so
`(Δ_{e0})^p f = - ∑_{j=1}^{p-1} C(p, j) (Δ_{e0})^j f` (which is divisible by `p`!). -/
private lemma shiftOp_eq_sum_dOpPow {G A : Type*} [AddCommGroup G] [AddCommGroup A]
    (e0 : G) (n : ℕ) (f : G → A) (y : G) :
    f (y + n • e0) = ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℤ) • dOpPow e0 j f y := by
  induction n generalizing y with
  | zero => simp [dOpPow]
  | succ n ih =>
    have hstep : f (y + (n + 1) • e0) = f ((y + e0) + n • e0) := by
      congr 1; rw [add_nsmul, one_nsmul]; abel
    rw [hstep, ih (y + e0)]
    have hshift_d : ∀ j, dOpPow e0 j f (y + e0) = dOpPow e0 j f y + dOpPow e0 (j + 1) f y := by
      intro j
      change dOpPow e0 j f (y + e0) = dOpPow e0 j f y + (dOpPow e0 j f (y + e0) - dOpPow e0 j f y)
      abel
    simp_rw [hshift_d, smul_add, Finset.sum_add_distrib]
    have hrhs : ∑ j ∈ Finset.range (n + 1 + 1), (Nat.choose (n + 1) j : ℤ) • dOpPow e0 j f y =
        (Nat.choose (n + 1) 0 : ℤ) • dOpPow e0 0 f y +
        (∑ k ∈ Finset.range n, (Nat.choose (n + 1) (k + 1) : ℤ) • dOpPow e0 (k + 1) f y) +
        (Nat.choose (n + 1) (n + 1) : ℤ) • dOpPow e0 (n + 1) f y := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      abel
    rw [hrhs]
    rw [Finset.sum_range_succ' (fun j => (Nat.choose n j : ℤ) • dOpPow e0 j f y) n]
    rw [Finset.sum_range_succ (fun j => (Nat.choose n j : ℤ) • dOpPow e0 (j + 1) f y) n]
    have h0 : (Nat.choose (n + 1) 0 : ℤ) • dOpPow e0 0 f y =
        (Nat.choose n 0 : ℤ) • dOpPow e0 0 f y := by simp
    have htop : (Nat.choose (n + 1) (n + 1) : ℤ) • dOpPow e0 (n + 1) f y =
        (Nat.choose n n : ℤ) • dOpPow e0 (n + 1) f y := by simp
    have hmid : ∑ k ∈ Finset.range n, (Nat.choose (n + 1) (k + 1) : ℤ) • dOpPow e0 (k + 1) f y =
        ∑ k ∈ Finset.range n, (Nat.choose n (k + 1) : ℤ) • dOpPow e0 (k + 1) f y +
        ∑ k ∈ Finset.range n, (Nat.choose n k : ℤ) • dOpPow e0 (k + 1) f y := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [Nat.choose_succ_succ, Nat.cast_add, add_smul, add_comm]
    rw [h0, htop, hmid]
    abel

/-- If `p` is prime and `p • e0 = 0` in `G`, then for any `f : G → ZMod (p^a)`,
`dOpPow e0 p f = (p : ℤ) • g` for some `g`, and hence `dOpPow e0 (a * p) f = 0`. -/
private lemma dOpPow_prime_mul {G : Type*} [AddCommGroup G] {p a : ℕ}
    (hp : Nat.Prime p) (e0 : G) (he0 : p • e0 = 0) (f : G → ZMod (p ^ a)) :
    ∃ g : G → ZMod (p ^ a), dOpPow e0 p f = fun y => (p : ℤ) • g y := by
  have h1 : ∀ y : G, dOpPow e0 p f y =
      - ∑ j ∈ Finset.Ioo 0 p, (Nat.choose p j : ℤ) • dOpPow e0 j f y := by
    intro y
    have hbin := shiftOp_eq_sum_dOpPow e0 p f y
    rw [he0, add_zero] at hbin
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_zsmul] at hbin
    have hsplit : ∑ j ∈ Finset.range p, (Nat.choose p j : ℤ) • dOpPow e0 j f y =
        f y + ∑ j ∈ Finset.Ioo 0 p, (Nat.choose p j : ℤ) • dOpPow e0 j f y := by
      have h0mem : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr hp.pos
      rw [← Finset.add_sum_erase _ _ h0mem]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_zsmul, dOpPow]
      congr 1
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext j
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ioo]
      omega
    rw [hsplit] at hbin
    have hzero : ∑ j ∈ Finset.Ioo 0 p, (Nat.choose p j : ℤ) • dOpPow e0 j f y + dOpPow e0 p f y = 0 := by
      have := congr_arg (fun z => z - f y) hbin
      simpa [add_assoc] using this.symm
    exact eq_neg_of_add_eq_zero_right hzero
  have hdvd : ∀ j ∈ Finset.Ioo 0 p, ∃ c : ℕ, Nat.choose p j = p * c := by
    intro j hj
    rw [Finset.mem_Ioo] at hj
    exact hp.dvd_choose_self (by omega) hj.2
  choose c hc using hdvd
  refine ⟨fun y => - ∑ j ∈ (Finset.Ioo 0 p).attach, (c j.1 j.2 : ℤ) • dOpPow e0 j.1 f y, ?_⟩
  ext y
  rw [h1 y, smul_neg, Finset.smul_sum]
  congr 1
  rw [← Finset.sum_attach (Finset.Ioo 0 p)]
  apply Finset.sum_congr rfl
  intro j _
  rw [hc j.1 j.2, Nat.cast_mul, mul_zsmul]

private lemma dOpPow_ap_eq_zero {G : Type*} [AddCommGroup G] {p a : ℕ}
    (hp : Nat.Prime p) (e0 : G) (he0 : p • e0 = 0) (f : G → ZMod (p ^ a)) :
    dOpPow e0 (a * p) f = 0 := by
  have hstep : ∀ m : ℕ, ∃ g : G → ZMod (p ^ a),
      dOpPow e0 (m * p) f = fun y => ((p : ℤ) ^ m) • g y := by
    intro m
    induction m with
    | zero => exact ⟨f, by ext y; simp [dOpPow]⟩
    | succ m ih =>
      rcases ih with ⟨g, hg⟩
      rw [Nat.succ_mul, add_comm, dOpPow_add_exp, hg, dOpPow_zsmul]
      rcases dOpPow_prime_mul hp e0 he0 g with ⟨g', hg'⟩
      refine ⟨g', ?_⟩
      ext y
      rw [hg', ← mul_zsmul, pow_succ]
  rcases hstep a with ⟨g, hg⟩
  ext y
  rw [hg]
  change ((p : ℤ) ^ a) • g y = 0
  rw [zsmul_eq_mul]
  have hchar : (((p : ℤ) ^ a : ℤ) : ZMod (p ^ a)) = 0 := by
    norm_cast
    exact ZMod.natCast_self (p ^ a)
  rw [hchar, zero_mul]

/-- A function `f : (Fin k → ZMod p) → A` depends only on coordinates in `S`. -/
private def dependsOn {k p : ℕ} {A : Type*} (S : Finset (Fin k))
    (f : (Fin k → ZMod p) → A) : Prop :=
  ∀ y y' : Fin k → ZMod p, (∀ i ∈ S, y i = y' i) → f y = f y'

/-- Basis vector `e_i : Fin k → ZMod p`. -/
private def basisVec {k p : ℕ} (i : Fin k) : Fin k → ZMod p :=
  Pi.single i 1

private lemma dOp_dependsOn {k p : ℕ} {A : Type*} [AddCommGroup A]
    (S : Finset (Fin k)) (h : Fin k → ZMod p) (f : (Fin k → ZMod p) → A)
    (hf : dependsOn S f) : dependsOn S (dOp h f) := by
  intro y y' hy
  simp only [dOp]
  rw [hf y y' hy, hf (y + h) (y' + h) (fun i hi => by simp [hy i hi])]

private lemma shiftOp_dependsOn {k p : ℕ} {A : Type*}
    (S : Finset (Fin k)) (h : Fin k → ZMod p) (f : (Fin k → ZMod p) → A)
    (hf : dependsOn S f) : dependsOn S (shiftOp h f) := by
  intro y y' hy
  exact hf (y + h) (y' + h) (fun i hi => by simp [hy i hi])

/-- Telescoping: for `f` depending only on `S`, `dOp h f` is a finite sum of `dOp (basisVec i) (shiftOp v f)` with `i ∈ S`. -/
private lemma dOp_decomp_on_supp {k p : ℕ} [NeZero p] {A : Type*} [AddCommGroup A]
    (S : Finset (Fin k)) (h : Fin k → ZMod p) (f : (Fin k → ZMod p) → A)
    (hf : dependsOn S f) :
    ∃ (L : List (Fin k × (Fin k → ZMod p))),
      (∀ iv ∈ L, iv.1 ∈ S) ∧
      ∀ y, dOp h f y = (L.map (fun iv => dOp (basisVec iv.1) (shiftOp iv.2 f) y)).sum := by
  have h_step_one : ∀ (i : Fin k) (m : ℕ) (g : (Fin k → ZMod p) → A),
      ∃ L : List (Fin k × (Fin k → ZMod p)),
        (∀ iv ∈ L, iv.1 = i) ∧
        ∀ y, g (y + m • basisVec i) - g y =
          (L.map (fun iv => dOp (basisVec iv.1) (shiftOp iv.2 g) y)).sum := by
    intro i m g
    induction m with
    | zero => exact ⟨[], by simp, fun y => by simp⟩
    | succ m ihm =>
      rcases ihm with ⟨Lm, hLm, hsum_m⟩
      refine ⟨(i, m • basisVec i) :: Lm, ?_, ?_⟩
      · intro iv hiv
        rcases List.mem_cons.mp hiv with rfl | hmem
        · rfl
        · exact hLm iv hmem
      · intro y
        rw [List.map_cons, List.sum_cons, ← hsum_m y]
        simp only [dOp, shiftOp]
        have : y + (m + 1) • basisVec i = y + basisVec i + m • basisVec i := by
          rw [add_nsmul, one_nsmul]; abel
        rw [this]; abel
  have h_tele : ∀ (T : Finset (Fin k)) (g : (Fin k → ZMod p) → A),
      ∃ L : List (Fin k × (Fin k → ZMod p)),
        (∀ iv ∈ L, iv.1 ∈ T) ∧
        ∀ y, g (y + ∑ i ∈ T, (h i).val • basisVec i) - g y =
          (L.map (fun iv => dOp (basisVec iv.1) (shiftOp iv.2 g) y)).sum := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro g
      exact ⟨[], by simp, fun y => by simp⟩
    | insert a T' ha ihT =>
      intro g
      let v_tail : Fin k → ZMod p := ∑ i ∈ T', (h i).val • basisVec i
      rcases h_step_one a (h a).val (shiftOp v_tail g) with ⟨L1, hL1, hsum1⟩
      rcases ihT g with ⟨L2, hL2, hsum2⟩
      refine ⟨L1.map (fun iv => (iv.1, iv.2 + v_tail)) ++ L2, ?_, ?_⟩
      · intro iv hiv
        rw [List.mem_append] at hiv
        rcases hiv with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨iv', hiv', rfl⟩
          simp [hL1 iv' hiv']
        · exact Finset.mem_insert_of_mem (hL2 iv h2)
      · intro y
        rw [Finset.sum_insert ha, List.map_append, List.sum_append, List.map_map]
        have hmap1 : (List.map ((fun iv : Fin k × (Fin k → ZMod p) =>
            dOp (basisVec iv.1) (shiftOp iv.2 g) y) ∘
            fun iv : Fin k × (Fin k → ZMod p) => (iv.1, iv.2 + v_tail)) L1).sum =
            (L1.map (fun iv => dOp (basisVec iv.1) (shiftOp iv.2 (shiftOp v_tail g)) y)).sum := by
          congr 1
          apply List.map_congr_left
          intro iv _
          simp only [Function.comp_apply, dOp, shiftOp, add_assoc]
        rw [hmap1, ← hsum1 y, ← hsum2 y]
        simp only [shiftOp]
        have : y + ((h a).val • basisVec a + v_tail) = y + (h a).val • basisVec a + v_tail := by
          abel
        rw [this]; abel
  rcases h_tele S f with ⟨L, hL, hsum⟩
  refine ⟨L, hL, fun y => ?_⟩
  have hmatch : f (y + h) = f (y + ∑ i ∈ S, (h i).val • basisVec i) := by
    apply hf
    intro j hj
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, basisVec]
    rw [Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    · intro b _ hbj; simp [Pi.single_eq_of_ne (Ne.symm hbj)]
    · intro hj'; exact absurd hj hj'
  simp only [dOp, hmatch]
  exact hsum y

/-- Apply a list of coordinate difference operators `Δ_{e_{i_1}} ⋯ Δ_{e_{i_m}}`. -/
private def applyDList {k p : ℕ} {A : Type*} [AddCommGroup A] :
    List (Fin k) → ((Fin k → ZMod p) → A) → ((Fin k → ZMod p) → A)
  | [], f => f
  | i :: is, f => dOp (basisVec i) (applyDList is f)

private lemma applyDList_extract_pow {k p : ℕ} {A : Type*} [AddCommGroup A]
    (i : Fin k) :
    ∀ (L : List (Fin k)) (m : ℕ) (f : (Fin k → ZMod p) → A),
      m ≤ L.count i →
      ∃ g : (Fin k → ZMod p) → A, applyDList L f = dOpPow (basisVec i) m g := by
  intro L
  induction L with
  | nil =>
    intro m f hm
    have hm0 : m = 0 := by simpa using hm
    subst hm0
    exact ⟨f, rfl⟩
  | cons j L' ih =>
    intro m f hm
    by_cases hji : j = i
    · subst hji
      cases m with
      | zero => exact ⟨applyDList (j :: L') f, rfl⟩
      | succ m' =>
        have hm' : m' ≤ L'.count j := by
          rw [List.count_cons_self] at hm
          omega
        rcases ih m' f hm' with ⟨g, hg⟩
        exact ⟨g, by simp only [applyDList, hg, dOpPow]⟩
    · have hm' : m ≤ L'.count i := by
        rw [List.count_cons_of_ne hji] at hm
        exact hm
      rcases ih m f hm' with ⟨g, hg⟩
      exact ⟨dOp (basisVec j) g, by simp only [applyDList, hg, dOpPow_comm_dOp]⟩

private lemma applyDList_eq_zero_of_count {k p a : ℕ} (hp : Nat.Prime p)
    (L : List (Fin k)) (i : Fin k) (hm : a * p ≤ L.count i)
    (f : (Fin k → ZMod p) → ZMod (p ^ a)) :
    applyDList L f = 0 := by
  rcases applyDList_extract_pow i L (a * p) f hm with ⟨g, hg⟩
  rw [hg]
  have hpe : p • (basisVec i : Fin k → ZMod p) = 0 := by
    ext j
    simp only [Pi.smul_apply, basisVec, Pi.zero_apply, nsmul_eq_mul]
    by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]
  exact dOpPow_ap_eq_zero hp (basisVec i) hpe g

private lemma cubeSum_add {G A : Type*} [AddCommGroup G] [AddCommGroup A] {J : ℕ}
    (f g : G → A) (y : G) (h : Fin J → G) :
    cubeSum (fun z => f z + g z) y h = cubeSum f y h + cubeSum g y h := by
  unfold cubeSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  rw [smul_add]

private lemma cubeSum_zero_fun {G A : Type*} [AddCommGroup G] [AddCommGroup A] {J : ℕ}
    (y : G) (h : Fin J → G) :
    cubeSum (fun _ : G => (0 : A)) y h = 0 := by
  unfold cubeSum
  simp

private lemma cubeSum_list_sum {G A : Type*} [AddCommGroup G] [AddCommGroup A] {J : ℕ}
    (fs : List (G → A)) (y : G) (h : Fin J → G) :
    cubeSum (fun z => (fs.map (fun f => f z)).sum) y h =
      (fs.map (fun f => cubeSum f y h)).sum := by
  induction fs with
  | nil => simp [cubeSum_zero_fun]
  | cons f fs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [cubeSum_add, ih]

private lemma cubeSum_applyDList_eq_zero {k p a : ℕ} (hp : Nat.Prime p)
    (S : Finset (Fin k)) :
    ∀ (J : ℕ) (L : List (Fin k)) (f : (Fin k → ZMod p) → ZMod (p ^ a)),
      dependsOn S f →
      (∀ i ∈ L, i ∈ S) →
      S.card * (a * p) + 1 ≤ J + L.length →
      ∀ (y : Fin k → ZMod p) (h : Fin J → (Fin k → ZMod p)),
        cubeSum (applyDList L f) y h = 0 := by
  intro J
  induction J with
  | zero =>
    intro L f _ hL hlen y h
    rw [cubeSum_zero]
    have hsum_count : ∑ i ∈ S, L.count i = L.length := by
      clear hlen
      induction L with
      | nil => simp
      | cons j L' ihL =>
        have hj : j ∈ S := hL j (List.mem_cons_self ..)
        have hL' : ∀ i ∈ L', i ∈ S := fun i hi => hL i (List.mem_cons_of_mem _ hi)
        rw [List.length_cons, ← ihL hL']
        rw [← Finset.add_sum_erase _ _ hj, ← Finset.add_sum_erase _ _ hj]
        rw [List.count_cons_self]
        have hcongr : ∑ x ∈ S.erase j, (j :: L').count x = ∑ x ∈ S.erase j, L'.count x := by
          apply Finset.sum_congr rfl
          intro x hx
          exact List.count_cons_of_ne (Ne.symm (Finset.ne_of_mem_erase hx))
        rw [hcongr]
        omega
    have hex : ∃ i ∈ S, a * p ≤ L.count i := by
      by_contra hno
      push Not at hno
      have hle : ∑ i ∈ S, L.count i ≤ ∑ _i ∈ S, (a * p) :=
        Finset.sum_le_sum (fun i hi => le_of_lt (hno i hi))
      simp only [Finset.sum_const, smul_eq_mul] at hle
      omega
    rcases hex with ⟨i, _, hi⟩
    have h0 := applyDList_eq_zero_of_count hp L i hi f
    rw [h0]; rfl
  | succ J ih =>
    intro L f hf hL hlen y h
    have : NeZero p := ⟨hp.ne_zero⟩
    rw [cubeSum_succ]
    have hcomm : dOp (h 0) (applyDList L f) = applyDList L (dOp (h 0) f) := by
      clear hlen hL hf
      induction L with
      | nil => rfl
      | cons i L' ihL =>
        rw [applyDList, applyDList, ← ihL]
        ext z
        simp only [dOp, add_right_comm]
        abel
    rw [hcomm]
    rcases dOp_decomp_on_supp S (h 0) f hf with ⟨steps, hsteps, hdecomp⟩
    have hf_eq : applyDList L (dOp (h 0) f) =
        fun z => (steps.map (fun iv => applyDList (iv.1 :: L) (shiftOp iv.2 f) z)).sum := by
      have hdecomp_fun : dOp (h 0) f =
          fun z => (steps.map (fun iv => dOp (basisVec iv.1) (shiftOp iv.2 f) z)).sum := by
        ext z; exact hdecomp z
      rw [hdecomp_fun]
      clear hcomm hdecomp hdecomp_fun hlen hL hf hsteps
      induction L with
      | nil => ext z; simp [applyDList]
      | cons i L' ihL =>
        rw [applyDList, ihL]
        ext z
        simp only [dOp, applyDList]
        clear ihL
        induction steps with
        | nil => simp
        | cons iv rest ihr =>
          simp only [List.map_cons, List.sum_cons] at ihr ⊢
          have hswap : ∀ g : (Fin k → ZMod p) → ZMod (p ^ a),
              dOp (basisVec i) (dOp (basisVec iv.1) g) z =
              dOp (basisVec iv.1) (dOp (basisVec i) g) z := by
            intro g; simp only [dOp, add_right_comm]; abel
          have hswap' := hswap (applyDList L' (shiftOp iv.2 f))
          simp only [dOp] at hswap'
          rw [← ihr, ← hswap']
          abel
    rw [hf_eq]
    have hsum0 : cubeSum (fun z => (steps.map (fun iv => applyDList (iv.1 :: L) (shiftOp iv.2 f) z)).sum)
        y (fun j => h j.succ) = 0 := by
      have hmap_eq : (fun z => (steps.map (fun iv => applyDList (iv.1 :: L) (shiftOp iv.2 f) z)).sum) =
          (fun z => ((steps.map (fun iv => applyDList (iv.1 :: L) (shiftOp iv.2 f))).map (fun g => g z)).sum) := by
        ext z; rw [List.map_map]; rfl
      rw [hmap_eq, cubeSum_list_sum]
      apply List.sum_eq_zero
      intro x hx
      rcases List.mem_map.mp hx with ⟨g, hg, rfl⟩
      rcases List.mem_map.mp hg with ⟨iv, hiv, rfl⟩
      apply ih (iv.1 :: L) (shiftOp iv.2 f) (shiftOp_dependsOn S iv.2 f hf)
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi'
        · exact hsteps iv hiv
        · exact hL i hi'
      · simp only [List.length_cons]
        omega
    rw [hsum0, neg_zero]

/-- **Polynomial Annihilation under `J`-Cube Sums mod `p^a` (`sec:signed`, Claim `(5.3)`):**
For any prime `p`, `a ≥ 1`, `P : MvPolynomial (Fin k) ℤ` with `P.totalDegree ≤ d`,
any `φ : Fin k → ZMod p → Bool`, and any `J ≥ d * (a * p) + 1`,
`((cubeSum (fun y => eval (φ_i(y_i)) P) y h : ℤ) : ZMod (p^a)) = 0`. -/
private theorem cubeSum_mvPoly_mod_pa_eq_zero {k p a d J : ℕ} (hp : Nat.Prime p)
    (P : MvPolynomial (Fin k) ℤ) (hdeg : P.totalDegree ≤ d)
    (φ : Fin k → ZMod p → Bool) (hJ : d * (a * p) + 1 ≤ J)
    (y : Fin k → ZMod p) (h : Fin J → (Fin k → ZMod p)) :
    ((cubeSum (fun z : Fin k → ZMod p =>
      MvPolynomial.eval (fun i : Fin k => if φ i (z i) then (1 : ℤ) else 0) P) y h : ℤ) :
      ZMod (p ^ a)) = 0 := by
  have hcast :
      ((cubeSum (fun z : Fin k → ZMod p =>
        MvPolynomial.eval (fun i : Fin k => if φ i (z i) then (1 : ℤ) else 0) P) y h : ℤ) :
        ZMod (p ^ a)) =
      cubeSum (fun z : Fin k → ZMod p =>
        ((MvPolynomial.eval (fun i : Fin k => if φ i (z i) then (1 : ℤ) else 0) P : ℤ) :
          ZMod (p ^ a))) y h := by
    unfold cubeSum
    push_cast
    apply Finset.sum_congr rfl
    intro ω _
    cases boolParity ω <;> simp
  rw [hcast]
  have hP_eval : ∀ z : Fin k → ZMod p,
      ((MvPolynomial.eval (fun i : Fin k => if φ i (z i) then (1 : ℤ) else 0) P : ℤ) :
        ZMod (p ^ a)) =
      ∑ s ∈ P.support, ((P.coeff s : ℤ) : ZMod (p ^ a)) *
        ∏ i ∈ s.support, ((if φ i (z i) then (1 : ℤ) else 0 : ℤ) : ZMod (p ^ a)) ^ (s i) := by
    intro z
    rw [MvPolynomial.eval_eq']
    push_cast
    apply Finset.sum_congr rfl
    intro s _
    congr 1
    try unfold Finsupp.prod
    rw [← Finset.prod_subset (Finset.subset_univ s.support)
      (fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi])]
    try push_cast
    try (apply Finset.prod_congr rfl; intro i _; cases φ i (z i) <;> simp)
  simp_rw [hP_eval]
  have hsum_out :
      cubeSum (fun z : Fin k → ZMod p =>
        ∑ s ∈ P.support, ((P.coeff s : ℤ) : ZMod (p ^ a)) *
          ∏ i ∈ s.support, ((if φ i (z i) then (1 : ℤ) else 0 : ℤ) : ZMod (p ^ a)) ^ (s i)) y h =
      ∑ s ∈ P.support,
        cubeSum (fun z : Fin k → ZMod p =>
          ((P.coeff s : ℤ) : ZMod (p ^ a)) *
            ∏ i ∈ s.support, ((if φ i (z i) then (1 : ℤ) else 0 : ℤ) : ZMod (p ^ a)) ^ (s i)) y h := by
    unfold cubeSum
    simp_rw [Finset.smul_sum]
    exact Finset.sum_comm
  rw [hsum_out]
  apply Finset.sum_eq_zero
  intro s hs
  have hcard_le : s.support.card ≤ d := by
    have h1 : s.support.card ≤ s.sum (fun _ e => e) := by
      rw [Finsupp.sum]
      calc s.support.card = ∑ _i ∈ s.support, 1 := by simp
        _ ≤ ∑ i ∈ s.support, s i := by
          apply Finset.sum_le_sum
          intro i hi
          exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    have h2 : s.sum (fun _ e => e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hs
    omega
  have hdep : dependsOn s.support (fun z : Fin k → ZMod p =>
      ((P.coeff s : ℤ) : ZMod (p ^ a)) *
        ∏ i ∈ s.support, ((if φ i (z i) then (1 : ℤ) else 0 : ℤ) : ZMod (p ^ a)) ^ (s i)) := by
    intro z z' hz
    dsimp only
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [hz i hi]
  have h0 := cubeSum_applyDList_eq_zero hp s.support J [] _ hdep (by simp)
    (by
      simp only [List.length_nil, add_zero]
      have : s.support.card * (a * p) ≤ d * (a * p) := Nat.mul_le_mul_right _ hcard_le
      omega) y h
  simpa [applyDList] using h0

/-! ### 4. Claim `(5.3)` (`eq:modq-vs-poly`): Full Unconditional Proof -/

/-- Jensen's inequality for `t ↦ t^(2^J)` on finite averages via iterated Cauchy–Schwarz. -/
private lemma pow_two_pow_avg_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (J : ℕ) :
    (((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i) ^ (2 ^ J)) ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (f i) ^ (2 ^ J) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  induction J with
  | zero => simp
  | succ J ih =>
    rw [pow_succ, pow_mul]
    have h1 : (((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i) ^ (2 ^ J)) ^ 2 ≤
        ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (f i) ^ (2 ^ J)) ^ 2 := by
      apply pow_le_pow_left₀ _ ih 2
      exact pow_nonneg (mul_nonneg (inv_nonneg.mpr hcard_pos.le) (Finset.sum_nonneg (fun i _ => hf i))) _
    have hcs : (∑ i : ι, (f i) ^ (2 ^ J)) ^ 2 ≤
        (Fintype.card ι : ℝ) * ∑ i : ι, ((f i) ^ (2 ^ J)) ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq' (Finset.univ : Finset ι) (fun i => (f i) ^ (2 ^ J))
      simpa [Finset.card_univ] using h
    calc (((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i) ^ (2 ^ J)) ^ 2
        ≤ ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (f i) ^ (2 ^ J)) ^ 2 := h1
      _ = ((Fintype.card ι : ℝ)⁻¹) ^ 2 * (∑ i : ι, (f i) ^ (2 ^ J)) ^ 2 := by rw [mul_pow]
      _ ≤ ((Fintype.card ι : ℝ)⁻¹) ^ 2 *
            ((Fintype.card ι : ℝ) * ∑ i : ι, ((f i) ^ (2 ^ J)) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (f i) ^ (2 ^ J * 2) := by
          have hne : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt hcard_pos
          simp_rw [← pow_mul]
          field_simp [hne]

/-- `eval` of a `bind₁` (current Mathlib phrasing via `eval₂Hom_bind₁`). -/
private lemma eval_bind₁' {σ τ : Type*} (f : τ → ℤ) (g : σ → MvPolynomial τ ℤ)
    (P : MvPolynomial σ ℤ) :
    MvPolynomial.eval f (MvPolynomial.bind₁ g P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval f (g i)) P :=
  MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℤ) f g P

/-- Substituting degree-`≤ 1` polynomials preserves `totalDegree`. -/
private lemma totalDegree_bind₁_le_of_deg_le_one {σ τ : Type*}
    (P : MvPolynomial σ ℤ) (g : σ → MvPolynomial τ ℤ)
    (hg : ∀ i, (g i).totalDegree ≤ 1) :
    (MvPolynomial.bind₁ g P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro s hs
  rw [MvPolynomial.bind₁_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ s.support, ((g i) ^ (s i)).totalDegree
      ≤ ∑ i ∈ s.support, s i * (g i).totalDegree :=
        Finset.sum_le_sum (fun i _ => MvPolynomial.totalDegree_pow _ _)
    _ ≤ ∑ i ∈ s.support, s i * 1 :=
        Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (hg i))
    _ = s.sum (fun _ e => e) := by simp [Finsupp.sum]
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hs

/-- Cosine upper bound for the `r = 1` base case of Claim `(5.3)`:
for `q ≥ 2` and `Int.gcd u q = 1`, `|cos(π u / q)| ≤ cos(π / q)` and `0 ≤ cos(π / q) < 1`. -/
private lemma abs_cos_pi_mul_div_le (q : ℕ) (hq : 2 ≤ q) (u : ℤ) (hcop : Int.gcd u q = 1) :
    0 ≤ Real.cos (Real.pi / (q : ℝ)) ∧
    Real.cos (Real.pi / (q : ℝ)) < 1 ∧
    |Real.cos (Real.pi * (u : ℝ) / (q : ℝ))| ≤ Real.cos (Real.pi / (q : ℝ)) := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hlow : 0 < Real.pi / (q : ℝ) := div_pos hpi_pos hq_pos
  have hhigh : Real.pi / (q : ℝ) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hq_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  refine ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith, hhigh⟩, ?_, ?_⟩
  · have hcos0 : Real.cos 0 = 1 := Real.cos_zero
    rw [← hcos0]
    exact Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hlow.le, by linarith⟩ hlow
  · -- Reduce `u` modulo `q`: `u = k * q + v` with `0 < v < q`
    set v : ℤ := u % (q : ℤ)
    set k : ℤ := u / (q : ℤ)
    have hqZ : (0 : ℤ) < (q : ℤ) := by omega
    have hv_nonneg : 0 ≤ v := Int.emod_nonneg u (ne_of_gt hqZ)
    have hv_lt : v < (q : ℤ) := Int.emod_lt_of_pos u hqZ
    have hv_ne0 : v ≠ 0 := by
      intro hv0
      have hdvd : (q : ℤ) ∣ u := Int.dvd_of_emod_eq_zero hv0
      have hgcd_dvd : q ∣ Int.gcd u q := Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd hdvd (dvd_refl _))
      rw [hcop] at hgcd_dvd
      have := Nat.le_of_dvd (by omega) hgcd_dvd
      omega
    have hv_ge1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ v by omega)
    have hv_le : (v : ℝ) ≤ (q : ℝ) - 1 := by exact_mod_cast (show v ≤ (q : ℤ) - 1 by omega)
    have hu_eq : (u : ℝ) = (q : ℝ) * (k : ℝ) + (v : ℝ) := by
      have := Int.mul_ediv_add_emod u (q : ℤ)
      have h' : (q : ℤ) * k + v = u := this
      exact_mod_cast h'.symm
    have hcos_eq : |Real.cos (Real.pi * (u : ℝ) / (q : ℝ))| =
        |Real.cos (Real.pi * (v : ℝ) / (q : ℝ))| := by
      have harg : Real.pi * (u : ℝ) / (q : ℝ) = Real.pi * (v : ℝ) / (q : ℝ) + (k : ℝ) * Real.pi := by
        rw [hu_eq]
        field_simp [ne_of_gt hq_pos]
        ring
      rw [harg, Real.cos_add_int_mul_pi, abs_mul]
      simp
    rw [hcos_eq]
    have hlo : Real.pi / (q : ℝ) ≤ Real.pi * (v : ℝ) / (q : ℝ) := by
      apply div_le_div_of_nonneg_right _ hq_pos.le
      nlinarith
    have hhi : Real.pi * (v : ℝ) / (q : ℝ) ≤ Real.pi - Real.pi / (q : ℝ) := by
      have : Real.pi - Real.pi / (q : ℝ) = Real.pi * ((q : ℝ) - 1) / (q : ℝ) := by
        field_simp [ne_of_gt hq_pos]
      rw [this]
      apply div_le_div_of_nonneg_right _ hq_pos.le
      nlinarith
    have hupper : Real.cos (Real.pi * (v : ℝ) / (q : ℝ)) ≤ Real.cos (Real.pi / (q : ℝ)) :=
      Real.antitoneOn_cos ⟨hlow.le, by linarith⟩ ⟨by linarith, by linarith⟩ hlo
    have hlower : -Real.cos (Real.pi / (q : ℝ)) ≤ Real.cos (Real.pi * (v : ℝ) / (q : ℝ)) := by
      rw [← Real.cos_pi_sub]
      exact Real.antitoneOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hhi
    exact abs_le.mpr ⟨hlower, hupper⟩

/-- Averaging over `x : Fin k → Bool` equals averaging over `φ : Fin k → ZMod p → Bool`
and `y : Fin k → ZMod p` of `F (fun i => φ i (y i))`. -/
private lemma avg_bool_eq_avg_phi_y (k p : ℕ) [NeZero p] (F : (Fin k → Bool) → ℂ) :
    ((2 ^ k : ℂ)⁻¹) * ∑ x : Fin k → Bool, F x =
      ((Fintype.card (Fin k → ZMod p → Bool) : ℂ)⁻¹) *
        ∑ φ : Fin k → ZMod p → Bool,
          ((Fintype.card (Fin k → ZMod p) : ℂ)⁻¹) *
            ∑ y : Fin k → ZMod p, F (fun i => φ i (y i)) := by
  have hcardG_ne : (Fintype.card (Fin k → ZMod p) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  have hcardPhi_ne : (Fintype.card (Fin k → ZMod p → Bool) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  have hinner : ∀ y : Fin k → ZMod p,
      ((Fintype.card (Fin k → ZMod p → Bool) : ℂ)⁻¹) *
        ∑ φ : Fin k → ZMod p → Bool, F (fun i => φ i (y i)) =
      ((2 ^ k : ℂ)⁻¹) * ∑ x : Fin k → Bool, F x := by
    intro y
    -- Split `φ` at each coordinate `i` into `(φ i (y i), φ i restricted to {t ≠ y i})`
    let Rest := ∀ i : Fin k, {t : ZMod p // t ≠ y i} → Bool
    let ePhi : (Fin k → ZMod p → Bool) ≃ (Fin k → Bool) × Rest :=
      { toFun := fun φ => (fun i => φ i (y i), fun i t => φ i t.1)
        invFun := fun p i t => if ht : t = y i then p.1 i else p.2 i ⟨t, ht⟩
        left_inv := fun φ => by ext i t; by_cases ht : t = y i <;> simp [ht]
        right_inv := fun ⟨x, r⟩ => by
          ext i
          · simp
          · rename_i t
            simp [t.2] }
    have hsum : ∑ φ : Fin k → ZMod p → Bool, F (fun i => φ i (y i)) =
        (Fintype.card Rest : ℂ) * ∑ x : Fin k → Bool, F x := by
      rw [← ePhi.symm.sum_comp, Fintype.sum_prod_type]
      have hterm : ∀ x : Fin k → Bool,
          ∑ r : Rest, F (fun i => ePhi.symm (x, r) i (y i)) = (Fintype.card Rest : ℂ) * F x := by
        intro x
        have : ∀ r : Rest, (fun i => ePhi.symm (x, r) i (y i)) = x := by
          intro r; ext i; simp [ePhi]
        simp_rw [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp_rw [hterm, ← Finset.mul_sum]
    have hcard : Fintype.card (Fin k → ZMod p → Bool) = 2 ^ k * Fintype.card Rest := by
      rw [Fintype.card_congr ePhi, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
    have hrest_ne : (Fintype.card Rest : ℂ) ≠ 0 := by
      have : Fintype.card Rest ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hcard
        exact (ne_of_gt Fintype.card_pos) hcard
      exact Nat.cast_ne_zero.mpr this
    rw [hsum, hcard]
    push_cast
    field_simp [hrest_ne]
  symm
  calc ((Fintype.card (Fin k → ZMod p → Bool) : ℂ)⁻¹) * ∑ φ : Fin k → ZMod p → Bool,
          ((Fintype.card (Fin k → ZMod p) : ℂ)⁻¹) * ∑ y : Fin k → ZMod p, F (fun i => φ i (y i))
      = ((Fintype.card (Fin k → ZMod p) : ℂ)⁻¹) * ∑ y : Fin k → ZMod p,
          (((Fintype.card (Fin k → ZMod p → Bool) : ℂ)⁻¹) *
            ∑ φ : Fin k → ZMod p → Bool, F (fun i => φ i (y i))) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro y _
        apply Finset.sum_congr rfl; intro φ _
        ring
    _ = ((Fintype.card (Fin k → ZMod p) : ℂ)⁻¹) *
          ∑ _y : Fin k → ZMod p, ((2 ^ k : ℂ)⁻¹ * ∑ x : Fin k → Bool, F x) := by
        simp_rw [hinner]
    _ = ((2 ^ k : ℂ)⁻¹) * ∑ x : Fin k → Bool, F x := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hcardG_ne, one_mul]

/-- Background coordinate data `(y_i, h_{·, i}, φ_i|_{t ≠ J})` for Claim `(5.3)` conditioning. -/
private abbrev Bg (p J : ℕ) :=
  ZMod p × (Fin J → ZMod p) × ({t : ZMod p // t ≠ (J : ZMod p)} → Bool)

/-- The unique "good" background configuration: `y_i = 0`, `h_{j, i} = 1`, `φ_i(t) = false` (`t ≠ J`). -/
private def goodBg (p J : ℕ) : Bg p J :=
  (0, fun _ => 1, fun _ => false)

set_option maxHeartbeats 800000 in
/-- **Claim `(5.3)` (`eq:modq-vs-poly`) of `Paper1-v3.6.tex` (100% Unconditional):**
For any coprime `q ≥ 2`, `r ≥ 1` and any `d : ℕ`, there exist `C ≥ 1` and `0 ≤ ρ < 1`
such that for all `k : ℕ`, `u : ℤ` with `Int.gcd u q = 1`, and
`P : MvPolynomial (Fin k) ℤ` with `P.totalDegree ≤ d`,
`‖2^{-k} ∑_{x : Fin k → Bool} e(u (∑ x_i) / q + P(x) / r)‖ ≤ C * ρ ^ k`. -/
theorem modq_vs_poly_bound (q r d : ℕ) (hq : 2 ≤ q) (hr : 1 ≤ r) (hcop : Nat.Coprime q r) :
    ∃ C ρ : ℝ, 1 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (k : ℕ) (u : ℤ), Int.gcd u q = 1 →
      ∀ (P : MvPolynomial (Fin k) ℤ), P.totalDegree ≤ d →
        ‖((2 ^ k : ℂ)⁻¹) * ∑ x : Fin k → Bool,
          e ((u : ℝ) * (∑ i : Fin k, if x i then (1 : ℝ) else 0) / (q : ℝ) +
             (MvPolynomial.eval (fun i => if x i then (1 : ℤ) else 0) P : ℝ) / (r : ℝ))‖
          ≤ C * ρ ^ k := by
  -- Strong induction on `ω(r) = r.primeFactors.card`
  suffices hmain : ∀ (m : ℕ) (q r : ℕ), 2 ≤ q → 1 ≤ r → Nat.Coprime q r →
      r.primeFactors.card ≤ m →
      ∃ C ρ : ℝ, 1 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧
        ∀ (k : ℕ) (u : ℤ), Int.gcd u q = 1 →
        ∀ (P : MvPolynomial (Fin k) ℤ), P.totalDegree ≤ d →
          ‖((2 ^ k : ℂ)⁻¹) * ∑ x : Fin k → Bool,
            e ((u : ℝ) * (∑ i : Fin k, if x i then (1 : ℝ) else 0) / (q : ℝ) +
               (MvPolynomial.eval (fun i => if x i then (1 : ℤ) else 0) P : ℝ) / (r : ℝ))‖
            ≤ C * ρ ^ k by
    exact hmain r.primeFactors.card q r hq hr hcop le_rfl
  intro m
  induction m with
  | zero =>
    intro q r hq hr _ hm0
    have hr1 : r = 1 := by
      by_contra hne
      have hex : ∃ p, Nat.Prime p ∧ p ∣ r := Nat.exists_prime_and_dvd hne
      rcases hex with ⟨p, hp, hdvd⟩
      have hmem : p ∈ r.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩
      have hpos : 0 < r.primeFactors.card := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    subst hr1
    refine ⟨1, Real.cos (Real.pi / (q : ℝ)), le_rfl, ?_, ?_, ?_⟩
    · exact (abs_cos_pi_mul_div_le q hq 1 (by simp)).1
    · exact (abs_cos_pi_mul_div_le q hq 1 (by simp)).2.1
    · intro k u hucop P _
      have hsimp : ∑ x : Fin k → Bool,
          e ((u : ℝ) * (∑ i : Fin k, if x i then (1 : ℝ) else 0) / (q : ℝ) +
             (MvPolynomial.eval (fun i => if x i then (1 : ℤ) else 0) P : ℝ) / (1 : ℝ)) =
          ∑ x : Fin k → Bool,
            e ((∑ i : Fin k, if x i then (1 : ℝ) else 0) * ((u : ℝ) / (q : ℝ))) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [div_one, e_add_int]
        congr 1; ring
      rw [one_mul]
      simp only [Nat.cast_one] at *
      rw [hsimp, modq_base_case_product, norm_pow, norm_one_add_e_div_two]
      have harg : Real.pi * ((u : ℝ) / (q : ℝ)) = Real.pi * (u : ℝ) / (q : ℝ) := by ring
      rw [harg]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_cos_pi_mul_div_le q hq u hucop).2.2 k
  | succ m ih =>
    intro q r hq hr hcop hm
    by_cases hle : r.primeFactors.card ≤ m
    · exact ih q r hq hr hcop hle
    -- Otherwise `r.primeFactors.card = m + 1`, so `r` has a prime factor `p`
    have hpos_pf : 0 < r.primeFactors.card := by omega
    rcases Finset.card_pos.mp hpos_pf with ⟨p, hp_mem⟩
    have hp : Nat.Prime p := (Nat.mem_primeFactors.mp hp_mem).1
    have hp_dvd : p ∣ r := (Nat.mem_primeFactors.mp hp_mem).2.1
    have hr_ne0 : r ≠ 0 := by omega
    haveI : Fact (Nat.Prime p) := ⟨hp⟩
    haveI : NeZero p := ⟨hp.ne_zero⟩
    set a : ℕ := multiplicity p r
    have ha_pos : 1 ≤ a := one_le_multiplicity_of_dvd hr_ne0 hp_dvd
    have hpa_dvd : p ^ a ∣ r := pow_multiplicity_dvd p r
    set r' : ℕ := r / p ^ a
    have hr_eq : p ^ a * r' = r := Nat.mul_div_cancel' hpa_dvd
    have hr'_pos : 1 ≤ r' := by
      by_contra h0
      have hr'0 : r' = 0 := Nat.lt_one_iff.mp (not_le.mp h0)
      rw [hr'0, mul_zero] at hr_eq
      exact hr_ne0 hr_eq.symm
    have hpa_cop_r' : Nat.Coprime (p ^ a) r' := by
      apply Nat.Coprime.pow_left
      rw [hp.coprime_iff_not_dvd]
      intro hdvd
      have hpa1 : p ^ (a + 1) ∣ r := by
        rw [pow_succ, ← hr_eq]
        exact Nat.mul_dvd_mul_left (p ^ a) hdvd
      have hle_a := multiplicity_dvd_iff_le hr_ne0 |>.mp hpa1
      omega
    have hcop_r' : Nat.Coprime q r' := by
      rw [← hr_eq] at hcop
      exact hcop.coprime_mul_left_right
    have hr'_card : r'.primeFactors.card ≤ m := by
      have hsub : r'.primeFactors ⊆ r.primeFactors.erase p := by
        intro x hx
        rcases Nat.mem_primeFactors.mp hx with ⟨hx_pr, hx_dvd, _⟩
        rw [Finset.mem_erase]
        refine ⟨?_, Nat.mem_primeFactors.mpr ⟨hx_pr, dvd_trans hx_dvd ⟨p ^ a, by linarith⟩, hr_ne0⟩⟩
        intro hxp
        rw [hxp] at hx_dvd
        have : p ∣ p ^ a := dvd_pow_self p (by omega)
        have h1 : p ∣ Nat.gcd (p ^ a) r' := Nat.dvd_gcd this hx_dvd
        rw [hpa_cop_r'.gcd_eq_one] at h1
        exact hp.not_dvd_one h1
      have hle_er := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hp_mem] at hle_er
      omega
    -- Uniform `(C', ρ')` over all divisors `q' ∣ q` with `2 ≤ q'`
    let Qdivs : Finset ℕ := q.divisors.filter (fun q' => 2 ≤ q')
    have hq_in_Qdivs : q ∈ Qdivs := by
      simp [Qdivs, Nat.mem_divisors, hq, (show q ≠ 0 by omega)]
    have hQdivs_ne : Qdivs.Nonempty := ⟨q, hq_in_Qdivs⟩
    have hih_all : ∀ q' ∈ Qdivs, ∃ C' ρ' : ℝ, 1 ≤ C' ∧ 0 ≤ ρ' ∧ ρ' < 1 ∧
        ∀ (k : ℕ) (u : ℤ), Int.gcd u q' = 1 →
        ∀ (P : MvPolynomial (Fin k) ℤ), P.totalDegree ≤ d →
          ‖((2 ^ k : ℂ)⁻¹) * ∑ x : Fin k → Bool,
            e ((u : ℝ) * (∑ i : Fin k, if x i then (1 : ℝ) else 0) / (q' : ℝ) +
               (MvPolynomial.eval (fun i => if x i then (1 : ℤ) else 0) P : ℝ) / (r' : ℝ))‖
            ≤ C' * ρ' ^ k := by
      intro q' hq'
      rcases Finset.mem_filter.mp hq' with ⟨hdvd_mem, hq'2⟩
      have hq'_dvd : q' ∣ q := (Nat.mem_divisors.mp hdvd_mem).1
      exact ih q' r' hq'2 hr'_pos (hcop_r'.coprime_dvd_left hq'_dvd) hr'_card
    choose Cfn ρfn hCfn_ge1 hρfn_nonneg hρfn_lt1 hfn_bound using hih_all
    let C' : ℝ := Qdivs.attach.sup' (Finset.attach_nonempty_iff.mpr hQdivs_ne) (fun q' => Cfn q'.1 q'.2)
    let ρ' : ℝ := Qdivs.attach.sup' (Finset.attach_nonempty_iff.mpr hQdivs_ne) (fun q' => ρfn q'.1 q'.2)
    have hC'_ge1 : 1 ≤ C' :=
      le_trans (hCfn_ge1 q hq_in_Qdivs)
        (Finset.le_sup' (f := fun q' : {x // x ∈ Qdivs} => Cfn q'.1 q'.2)
          (Finset.mem_attach Qdivs ⟨q, hq_in_Qdivs⟩))
    have hρ'_nonneg : 0 ≤ ρ' :=
      le_trans (hρfn_nonneg q hq_in_Qdivs)
        (Finset.le_sup' (f := fun q' : {x // x ∈ Qdivs} => ρfn q'.1 q'.2)
          (Finset.mem_attach Qdivs ⟨q, hq_in_Qdivs⟩))
    have hρ'_lt1 : ρ' < 1 := by
      rw [Finset.sup'_lt_iff]
      intro q' _
      exact hρfn_lt1 q'.1 q'.2
    have hunif : ∀ q' ∈ Qdivs, ∀ (k : ℕ) (u : ℤ), Int.gcd u q' = 1 →
        ∀ (P : MvPolynomial (Fin k) ℤ), P.totalDegree ≤ d →
          ‖((2 ^ k : ℂ)⁻¹) * ∑ x : Fin k → Bool,
            e ((u : ℝ) * (∑ i : Fin k, if x i then (1 : ℝ) else 0) / (q' : ℝ) +
               (MvPolynomial.eval (fun i => if x i then (1 : ℤ) else 0) P : ℝ) / (r' : ℝ))‖
            ≤ C' * ρ' ^ k := by
      intro q' hq' k u hucop P hP
      have h1 := hfn_bound q' hq' k u hucop P hP
      have hC_le : Cfn q' hq' ≤ C' :=
        Finset.le_sup' (f := fun x : {x // x ∈ Qdivs} => Cfn x.1 x.2)
          (Finset.mem_attach Qdivs ⟨q', hq'⟩)
      have hρ_le : ρfn q' hq' ≤ ρ' :=
        Finset.le_sup' (f := fun x : {x // x ∈ Qdivs} => ρfn x.1 x.2)
          (Finset.mem_attach Qdivs ⟨q', hq'⟩)
      exact h1.trans (mul_le_mul hC_le (pow_le_pow_left₀ (hρfn_nonneg q' hq') hρ_le k)
        (pow_nonneg (hρfn_nonneg q' hq') k) (by linarith))
    -- Pick a prime `ℓ ∣ q` (automatically `ℓ ≠ p` since `gcd(q, r) = 1`)
    have hq_ne1 : q ≠ 1 := by omega
    rcases Nat.exists_prime_and_dvd hq_ne1 with ⟨ℓ, hℓ, hℓ_dvd⟩
    have hℓ_ne_p : ℓ ≠ p := by
      intro heq
      subst heq
      have h1 : ℓ ∣ Nat.gcd q r := Nat.dvd_gcd hℓ_dvd hp_dvd
      rw [hcop.gcd_eq_one] at h1
      exact hℓ.not_dvd_one h1
    -- Choose `J = ℓ ^ m_exp ≥ d * (a * p) + 1`
    set m_exp : ℕ := d * (a * p) + 1
    set J : ℕ := ℓ ^ m_exp
    have hJ_ge : d * (a * p) + 1 ≤ J := by
      have : m_exp < ℓ ^ m_exp := Nat.lt_pow_self hℓ.one_lt
      omega
    have hJ_pos : 1 ≤ J := by omega
    -- Bézout coefficients `c1 * r' + c2 * p^a = 1`
    have hbez : ∃ c1 c2 : ℤ, c1 * (r' : ℤ) + c2 * ((p ^ a : ℕ) : ℤ) = 1 := by
      refine ⟨Nat.gcdB (p ^ a) r', Nat.gcdA (p ^ a) r', ?_⟩
      have h := Nat.gcd_eq_gcd_ab (p ^ a) r'
      rw [hpa_cop_r'.gcd_eq_one] at h
      push_cast at h ⊢
      linarith
    rcases hbez with ⟨c1, c2, hbez_eq⟩
    -- Define the new decay constant `ρ = (1 - (1 - ρ') / M) ^ (1 / 2^J)`
    set M_bg : ℕ := Fintype.card (Bg p J)
    have hM_pos : (0 : ℝ) < (M_bg : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hM_ge1 : (1 : ℝ) ≤ (M_bg : ℝ) := by exact_mod_cast Fintype.card_pos (α := Bg p J)
    set η : ℝ := 1 - (1 - ρ') / (M_bg : ℝ)
    have hη_nonneg : 0 ≤ η := by
      have h1 : (1 - ρ') / (M_bg : ℝ) ≤ 1 := by
        rw [div_le_one hM_pos]
        linarith
      linarith
    have hη_lt1 : η < 1 := by
      have : 0 < (1 - ρ') / (M_bg : ℝ) := div_pos (by linarith) hM_pos
      linarith
    set ρ : ℝ := η ^ (((2 ^ J : ℕ) : ℝ)⁻¹)
    have h2J_pos : (0 : ℝ) < ((2 ^ J : ℕ) : ℝ) := by positivity
    have hρ_nonneg : 0 ≤ ρ := Real.rpow_nonneg hη_nonneg _
    have hρ_lt1 : ρ < 1 := by
      by_cases hη0 : η = 0
      · simp [ρ, hη0, Real.zero_rpow (inv_ne_zero (ne_of_gt h2J_pos))]
      · have hη_pos : 0 < η := lt_of_le_of_ne hη_nonneg (Ne.symm hη0)
        exact Real.rpow_lt_one hη_nonneg hη_lt1 (inv_pos.mpr h2J_pos)
    refine ⟨C', ρ, hC'_ge1, hρ_nonneg, hρ_lt1, ?_⟩
    intro k u hucop P hP
    -- Let `F x` be the summand
    let F : (Fin k → Bool) → ℂ := fun x =>
      e ((u : ℝ) * (∑ i : Fin k, if x i then (1 : ℝ) else 0) / (q : ℝ) +
         (MvPolynomial.eval (fun i => if x i then (1 : ℤ) else 0) P : ℝ) / (r : ℝ))
    set A : ℂ := ((2 ^ k : ℂ)⁻¹) * ∑ x : Fin k → Bool, F x
    -- Suffices to show `‖A‖ ^ (2 ^ J) ≤ C' * η ^ k` (since `C' ≤ C' ^ (2^J)` as `C' ≥ 1`!)
    suffices hpow_bound : ‖A‖ ^ (2 ^ J) ≤ C' * η ^ k by
      have hC_pow : C' ≤ C' ^ (2 ^ J) := by
        have h1 : 1 ≤ 2 ^ J := Nat.one_le_pow _ _ (by omega)
        calc C' = C' ^ 1 := (pow_one C').symm
          _ ≤ C' ^ (2 ^ J) := pow_le_pow_right₀ hC'_ge1 h1
      have hle_rhs : ‖A‖ ^ (2 ^ J) ≤ (C' * ρ ^ k) ^ (2 ^ J) := by
        rw [mul_pow, ← pow_mul, mul_comm k (2 ^ J), pow_mul]
        have hρ_pow : ρ ^ (2 ^ J) = η := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hη_nonneg,
            inv_mul_cancel₀ (ne_of_gt h2J_pos), Real.rpow_one]
        rw [hρ_pow]
        exact hpow_bound.trans (mul_le_mul_of_nonneg_right hC_pow (pow_nonneg hη_nonneg k))
      exact le_of_pow_le_pow_left₀ (by positivity) (mul_nonneg (by linarith) (pow_nonneg hρ_nonneg k)) hle_rhs
    -- Step 1: Rewrite `A` via `avg_bool_eq_avg_phi_y` and apply Jensen + `gowers_cube_monotonicity`
    have hA_eq := avg_bool_eq_avg_phi_y k p F
    have hA_le_cube : ‖A‖ ^ (2 ^ J) ≤
        ((Fintype.card (Fin k → ZMod p → Bool) : ℝ)⁻¹) *
          ∑ φ : Fin k → ZMod p → Bool, (cubeAvg J (fun y : Fin k → ZMod p => F (fun i => φ i (y i)))).re := by
      have hcardPhi_pos : (0 : ℝ) < (Fintype.card (Fin k → ZMod p → Bool) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have htri : ‖A‖ ≤ ((Fintype.card (Fin k → ZMod p → Bool) : ℝ)⁻¹) *
          ∑ φ : Fin k → ZMod p → Bool,
            ‖((Fintype.card (Fin k → ZMod p) : ℂ)⁻¹) *
              ∑ y : Fin k → ZMod p, F (fun i => φ i (y i))‖ := by
        rw [show A = ((Fintype.card (Fin k → ZMod p → Bool) : ℂ)⁻¹) *
            ∑ φ : Fin k → ZMod p → Bool,
              ((Fintype.card (Fin k → ZMod p) : ℂ)⁻¹) *
                ∑ y : Fin k → ZMod p, F (fun i => φ i (y i)) from hA_eq]
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hcardPhi_pos.le)
      calc ‖A‖ ^ (2 ^ J)
          ≤ (((Fintype.card (Fin k → ZMod p → Bool) : ℝ)⁻¹) *
              ∑ φ : Fin k → ZMod p → Bool,
                ‖((Fintype.card (Fin k → ZMod p) : ℂ)⁻¹) *
                  ∑ y : Fin k → ZMod p, F (fun i => φ i (y i))‖) ^ (2 ^ J) :=
            pow_le_pow_left₀ (norm_nonneg _) htri (2 ^ J)
        _ ≤ ((Fintype.card (Fin k → ZMod p → Bool) : ℝ)⁻¹) *
              ∑ φ : Fin k → ZMod p → Bool,
                ‖((Fintype.card (Fin k → ZMod p) : ℂ)⁻¹) *
                  ∑ y : Fin k → ZMod p, F (fun i => φ i (y i))‖ ^ (2 ^ J) :=
            pow_two_pow_avg_le (ι := Fin k → ZMod p → Bool)
              (fun φ => ‖((Fintype.card (Fin k → ZMod p) : ℂ)⁻¹) *
                  ∑ y : Fin k → ZMod p, F (fun i => φ i (y i))‖) (fun _ => norm_nonneg _) J
        _ ≤ ((Fintype.card (Fin k → ZMod p → Bool) : ℝ)⁻¹) *
              ∑ φ : Fin k → ZMod p → Bool,
                (cubeAvg J (fun y : Fin k → ZMod p => F (fun i => φ i (y i)))).re := by
            apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hcardPhi_pos.le)
            apply Finset.sum_le_sum
            intro φ _
            have hg := (gowers_cube_monotonicity (G := Fin k → ZMod p) J hJ_pos
              (fun y => F (fun i => φ i (y i)))).2.2
            convert hg using 4
    -- Step 2: Reindex `(φ, h, y)` via `(bg : Fin k → Bg p J) × (x' : Fin k → Bool)`
    let Total := (Fin k → ZMod p → Bool) × (Fin J → Fin k → ZMod p) × (Fin k → ZMod p)
    let eTot : Total ≃ (Fin k → Bg p J) × (Fin k → Bool) :=
      { toFun := fun ⟨φ, h, y⟩ =>
          (fun i => (y i, fun j => h j i, fun t => φ i t.1), fun i => φ i (J : ZMod p))
        invFun := fun ⟨bg, x'⟩ =>
          (fun i t => if ht : t = (J : ZMod p) then x' i else (bg i).2.2 ⟨t, ht⟩,
           fun j i => (bg i).2.1 j,
           fun i => (bg i).1)
        left_inv := fun ⟨φ, h, y⟩ => by
          ext i t
          · by_cases ht : t = (J : ZMod p) <;> simp [ht]
          · rfl
          · rfl
        right_inv := fun ⟨bg, x'⟩ => by
          ext i
          · rfl
          · rfl
          · rename_i t; simp [t.2]
          · simp }
    have hcard_tot :
        Fintype.card (Fin k → ZMod p → Bool) * (Fintype.card (Fin k → ZMod p)) ^ (J + 1) =
        M_bg ^ k * 2 ^ k := by
      have h1 : Fintype.card Total =
          Fintype.card (Fin k → ZMod p → Bool) * (Fintype.card (Fin k → ZMod p)) ^ (J + 1) := by
        simp only [Total, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
        ring
      have h2 : Fintype.card ((Fin k → Bg p J) × (Fin k → Bool)) = M_bg ^ k * 2 ^ k := by
        simp only [M_bg, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [← h1, Fintype.card_congr eTot, h2]
    have hrhs_eq :
        ((Fintype.card (Fin k → ZMod p → Bool) : ℝ)⁻¹) *
          ∑ φ : Fin k → ZMod p → Bool, (cubeAvg J (fun y : Fin k → ZMod p => F (fun i => φ i (y i)))).re =
        ((M_bg : ℝ) ^ k)⁻¹ * ∑ bg : Fin k → Bg p J,
          (((2 ^ k : ℂ)⁻¹) * ∑ x' : Fin k → Bool,
            let t := eTot.symm (bg, x')
            cubeProd (fun y => F (fun i => t.1 i (y i))) t.2.2 t.2.1).re := by
      have hsum : ∑ φ : Fin k → ZMod p → Bool, ∑ h : Fin J → Fin k → ZMod p, ∑ y : Fin k → ZMod p,
            cubeProd (fun y' => F (fun i => φ i (y' i))) y h =
          ∑ bg : Fin k → Bg p J, ∑ x' : Fin k → Bool,
            (let t := eTot.symm (bg, x')
             cubeProd (fun y => F (fun i => t.1 i (y i))) t.2.2 t.2.1) := by
        let G : Total → ℂ := fun t => cubeProd (fun y => F (fun i => t.1 i (y i))) t.2.2 t.2.1
        have h1 : ∑ bg : Fin k → Bg p J, ∑ x' : Fin k → Bool, G (eTot.symm (bg, x')) =
            ∑ t : Total, G t := by
          rw [← eTot.symm.sum_comp G, ← Fintype.sum_prod_type']
        have h2 : ∑ t : Total, G t = ∑ φ : Fin k → ZMod p → Bool,
            ∑ h : Fin J → Fin k → ZMod p, ∑ y : Fin k → ZMod p,
              cubeProd (fun y' => F (fun i => φ i (y' i))) y h := by
          simp only [G, Total, Fintype.sum_prod_type]
        exact (h1.trans h2).symm
      have hc : ((Fintype.card (Fin k → ZMod p → Bool) : ℂ) *
          (Fintype.card (Fin k → ZMod p) : ℂ) ^ (J + 1)) = (M_bg : ℂ) ^ k * 2 ^ k := by
        exact_mod_cast hcard_tot
      have key : ((Fintype.card (Fin k → ZMod p → Bool) : ℂ)⁻¹) *
          ∑ φ : Fin k → ZMod p → Bool,
            cubeAvg J (fun y : Fin k → ZMod p => F (fun i => φ i (y i))) =
          ((M_bg : ℂ) ^ k)⁻¹ * ∑ bg : Fin k → Bg p J, (((2 ^ k : ℂ)⁻¹) * ∑ x' : Fin k → Bool,
            let t := eTot.symm (bg, x')
            cubeProd (fun y => F (fun i => t.1 i (y i))) t.2.2 t.2.1) := by
        unfold cubeAvg
        conv_lhs => rw [← Finset.mul_sum, ← mul_assoc, ← mul_inv, hc, hsum, mul_inv]
        simp only [Finset.mul_sum, mul_assoc]
      have hre := congrArg Complex.re key
      have e1 : ((Fintype.card (Fin k → ZMod p → Bool) : ℂ)⁻¹) =
          (((Fintype.card (Fin k → ZMod p → Bool) : ℝ)⁻¹ : ℝ) : ℂ) := by
        rw [Complex.ofReal_inv, Complex.ofReal_natCast]
      have e2 : ((M_bg : ℂ) ^ k)⁻¹ = ((((M_bg : ℝ) ^ k)⁻¹ : ℝ) : ℂ) := by
        rw [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast]
      rw [e1, e2, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum, Complex.re_sum] at hre
      exact hre
    -- Step 3: For each fixed `bg : Fin k → Bg p J`, bound the inner average over `x'` by `C' * ρ' ^ S.card`
    have hbg_bound : ∀ bg : Fin k → Bg p J,
        let S : Finset (Fin k) := Finset.univ.filter (fun i => bg i = goodBg p J)
        ‖((2 ^ k : ℂ)⁻¹) * ∑ x' : Fin k → Bool,
          let t := eTot.symm (bg, x')
          cubeProd (fun y => F (fun i => t.1 i (y i))) t.2.2 t.2.1‖ ≤ C' * ρ' ^ S.card := by
      intro bg S
      -- Compute `c_J`
      set cJ : ℤ := ∑ ω : Fin J → Bool,
        if (((Finset.univ : Finset (Fin J)).filter (fun j => ω j = true)).card : ZMod p) = (J : ZMod p)
        then (if boolParity ω then (-1 : ℤ) else 1) else 0
      -- Show `cJ = ∑_{0 ≤ j ≤ J, j % p = J % p} (-1)^j C(J, j)`
      have hcJ_eq : cJ = ∑ j ∈ (Finset.range (J + 1)).filter (fun j => j % p = J % p),
          ((-1 : ℤ) ^ j * (Nat.choose J j : ℤ)) := by
        -- Group `ω : Fin J → Bool` by Hamming weight `j = #{t | ω t = true}`
        let wt : (Fin J → Bool) → ℕ := fun ω =>
          ((Finset.univ : Finset (Fin J)).filter (fun t => ω t = true)).card
        have hwt_mem : ∀ ω, wt ω ∈ Finset.range (J + 1) := by
          intro ω
          rw [Finset.mem_range]
          have := Finset.card_filter_le (Finset.univ : Finset (Fin J)) (fun t => ω t = true)
          simp only [Finset.card_univ, Fintype.card_fin] at this
          exact Nat.lt_succ_of_le this
        have hgroup : cJ = ∑ j ∈ Finset.range (J + 1),
            ∑ ω ∈ (Finset.univ : Finset (Fin J → Bool)).filter (fun ω => wt ω = j),
              if (wt ω : ZMod p) = (J : ZMod p)
              then (if boolParity ω then (-1 : ℤ) else 1) else 0 := by
          unfold cJ
          rw [← Finset.sum_fiberwise_of_maps_to (fun ω _ => hwt_mem ω)]
        rw [hgroup, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hmod : j % p = J % p
        · have hzmod : (j : ZMod p) = (J : ZMod p) := (ZMod.natCast_eq_natCast_iff' j J p).mpr hmod
          rw [if_pos hmod]
          have hterm : ∀ ω ∈ (Finset.univ : Finset (Fin J → Bool)).filter (fun ω => wt ω = j),
              (if (wt ω : ZMod p) = (J : ZMod p)
               then (if boolParity ω then (-1 : ℤ) else 1) else 0) = (-1 : ℤ) ^ j := by
            intro ω hω
            have hw : wt ω = j := (Finset.mem_filter.mp hω).2
            rw [hw, if_pos hzmod]
            unfold boolParity
            change (if wt ω % 2 == 1 then (-1 : ℤ) else 1) = (-1 : ℤ) ^ j
            rw [hw]
            rcases Nat.mod_two_eq_zero_or_one j with h2 | h2
            · have hev : Even j := Nat.even_iff.mpr h2
              simp [h2, hev.neg_one_pow]
            · have hodd : Odd j := Nat.odd_iff.mpr h2
              simp [h2, hodd.neg_one_pow]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
          congr 1
          -- Count of `ω : Fin J → Bool` with `wt ω = j` is `Nat.choose J j`
          have hcard_wt : ((Finset.univ : Finset (Fin J → Bool)).filter (fun ω => wt ω = j)).card =
              Nat.choose J j := by
            let eSub : (Fin J → Bool) ≃ Finset (Fin J) :=
              { toFun := fun ω => Finset.univ.filter (fun t => ω t = true)
                invFun := fun s t => decide (t ∈ s)
                left_inv := fun ω => by ext t; simp
                right_inv := fun s => by ext t; simp }
            have hbij : ((Finset.univ : Finset (Fin J → Bool)).filter (fun ω => wt ω = j)).card =
                ((Finset.univ : Finset (Fin J)).powersetCard j).card := by
              refine Finset.card_bij (fun ω _ => eSub ω) ?_ ?_ ?_
              · intro ω hω
                rw [Finset.mem_powersetCard]
                exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hω).2⟩
              · intro ω₁ _ ω₂ _ heq
                exact eSub.injective heq
              · intro s hs
                rw [Finset.mem_powersetCard] at hs
                refine ⟨eSub.symm s, ?_, eSub.apply_symm_apply s⟩
                rw [Finset.mem_filter]
                refine ⟨Finset.mem_univ _, ?_⟩
                change (eSub (eSub.symm s)).card = j
                rw [eSub.apply_symm_apply]
                exact hs.2
            rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          exact_mod_cast hcard_wt
        · have hzmod : (j : ZMod p) ≠ (J : ZMod p) := fun h =>
            hmod ((ZMod.natCast_eq_natCast_iff' j J p).mp h)
          rw [if_neg hmod]
          apply Finset.sum_eq_zero
          intro ω hω
          have hw : wt ω = j := (Finset.mem_filter.mp hω).2
          rw [hw, if_neg hzmod]
      -- `ℓ ∤ cJ` from `cJ_mod_ell_congruence`
      have hℓ_ndvd_cJ : ¬ ((ℓ : ℤ) ∣ cJ) := by
        intro hdvd
        have hz : (cJ : ZMod ℓ) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd cJ ℓ).mpr hdvd
        rw [hcJ_eq, cJ_mod_ell_congruence hℓ hp hℓ_ne_p] at hz
        have h1 : (((-1 : ℤ) ^ J : ℤ) : ZMod ℓ) ≠ 0 := by
          have : (((-1 : ℤ) ^ J : ℤ) : ZMod ℓ) * (((-1 : ℤ) ^ J : ℤ) : ZMod ℓ) = 1 := by
            push_cast
            rw [← mul_pow]
            simp
          intro h0
          rw [h0, zero_mul] at this
          haveI hfact : Fact (Nat.Prime ℓ) := ⟨hℓ⟩
          exact zero_ne_one this
        exact h1 (by push_cast at hz ⊢; exact hz)
      have hℓ_ndvd_u : ¬ ((ℓ : ℤ) ∣ u) := by
        intro hdvd
        have h1 : ℓ ∣ Int.gcd u q := Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd hdvd (Int.natCast_dvd_natCast.mpr hℓ_dvd))
        rw [hucop] at h1
        exact hℓ.not_dvd_one h1
      have hℓ_ndvd_ucJ : ¬ ((ℓ : ℤ) ∣ u * cJ) := by
        intro hdvd
        have hpr : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
        rcases hpr.dvd_or_dvd hdvd with h1 | h2
        · exact hℓ_ndvd_u h1
        · exact hℓ_ndvd_cJ h2
      -- Reduce `(u * cJ) / q = u' / q'`
      set g : ℕ := Int.gcd (u * cJ) q
      have hg_pos : 0 < g := Nat.pos_of_ne_zero (fun h0 => by
        have := Int.gcd_eq_zero_iff.mp h0; omega)
      have hg_dvd_q : g ∣ q := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)
      have hg_dvd_ucJ : (g : ℤ) ∣ u * cJ := Int.gcd_dvd_left _ _
      set q' : ℕ := q / g
      set u' : ℤ := (u * cJ) / (g : ℤ)
      have hq'_dvd_q : q' ∣ q := Nat.div_dvd_of_dvd hg_dvd_q
      have hq_eq_g : g * q' = q := Nat.mul_div_cancel' hg_dvd_q
      have hucJ_eq_g : (g : ℤ) * u' = u * cJ := Int.mul_ediv_cancel' hg_dvd_ucJ
      have hℓ_dvd_q' : ℓ ∣ q' := by
        have hℓ_ndvd_g : ¬ (ℓ ∣ g) := fun hd =>
          hℓ_ndvd_ucJ (dvd_trans (Int.natCast_dvd_natCast.mpr hd) hg_dvd_ucJ)
        rw [← hq_eq_g] at hℓ_dvd
        exact (hℓ.dvd_mul.mp hℓ_dvd).resolve_left hℓ_ndvd_g
      have hq'_ge2 : 2 ≤ q' := by
        have hq'_pos : 0 < q' := by
          by_contra h0; have : q' = 0 := Nat.eq_zero_of_not_pos h0
          rw [this, mul_zero] at hq_eq_g; omega
        exact le_trans hℓ.two_le (Nat.le_of_dvd hq'_pos hℓ_dvd_q')
      have hq'_in_Qdivs : q' ∈ Qdivs :=
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hq'_dvd_q, by omega⟩, hq'_ge2⟩
      have hu'_cop : Int.gcd u' q' = 1 := by
        have hmul : g * Int.gcd u' q' = Int.gcd (u * cJ) q := by
          rw [← hq_eq_g, ← hucJ_eq_g]
          have : Int.gcd ((g : ℤ) * u') (g * q') = g * Int.gcd u' q' := by
            rw [Int.gcd_mul_left, Int.natAbs_natCast]
          exact this.symm
        change g * Int.gcd u' q' = g at hmul
        exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hmul)
      have hfrac_eq : ((u * cJ : ℤ) : ℝ) / (q : ℝ) = (u' : ℝ) / (q' : ℝ) := by
        have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hg_pos)
        have hq'R : (q' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hqR_eq : (q : ℝ) = (g : ℝ) * (q' : ℝ) := by exact_mod_cast hq_eq_g.symm
        have hucJ_R : ((u * cJ : ℤ) : ℝ) = (g : ℝ) * (u' : ℝ) := by exact_mod_cast hucJ_eq_g.symm
        rw [hqR_eq, hucJ_R]
        field_simp [hgR, hq'R]
      -- Split `x' : Fin k → Bool` into `xS : {i // i ∈ S} → Bool` and `xR : {i // i ∉ S} → Bool`
      let eSplit : (Fin k → Bool) ≃ ({i // i ∈ S} → Bool) × ({i // i ∉ S} → Bool) :=
        Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => Bool)
      have hcard_split : (2 ^ k : ℂ) = (2 ^ (Fintype.card {i // i ∉ S}) : ℂ) * (2 ^ S.card : ℂ) := by
        have h1 : Fintype.card (Fin k → Bool) =
            Fintype.card ({i // i ∈ S} → Bool) * Fintype.card ({i // i ∉ S} → Bool) := by
          rw [Fintype.card_congr eSplit, Fintype.card_prod]
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe] at h1
        have h2 : 2 ^ k = 2 ^ Fintype.card {i // i ∉ S} * 2 ^ S.card := by linarith
        exact_mod_cast h2
      rw [← eSplit.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm, hcard_split, mul_inv,
        mul_assoc, Finset.mul_sum]
      -- Triangle inequality over `xR`
      have htri_R :
          ‖((2 ^ Fintype.card {i // i ∉ S} : ℂ)⁻¹) *
            ∑ xR : {i // i ∉ S} → Bool,
              ((2 ^ S.card : ℂ)⁻¹) *
                ∑ xS : {i // i ∈ S} → Bool,
                  let t := eTot.symm (bg, eSplit.symm (xS, xR))
                  cubeProd (fun y => F (fun i => t.1 i (y i))) t.2.2 t.2.1‖ ≤
          ((2 ^ Fintype.card {i // i ∉ S} : ℝ)⁻¹) *
            ∑ xR : {i // i ∉ S} → Bool,
              ‖((2 ^ S.card : ℂ)⁻¹) *
                ∑ xS : {i // i ∈ S} → Bool,
                  let t := eTot.symm (bg, eSplit.symm (xS, xR))
                  cubeProd (fun y => F (fun i => t.1 i (y i))) t.2.2 t.2.1‖ := by
        rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      refine htri_R.trans ?_
      -- Bound each fixed `xR` by `C' * ρ' ^ S.card`
      have hxR_bound : ∀ xR : {i // i ∉ S} → Bool,
          ‖((2 ^ S.card : ℂ)⁻¹) *
            ∑ xS : {i // i ∈ S} → Bool,
              let t := eTot.symm (bg, eSplit.symm (xS, xR))
              cubeProd (fun y => F (fun i => t.1 i (y i))) t.2.2 t.2.1‖ ≤ C' * ρ' ^ S.card := by
        intro xR
        -- Identify `{i // i ∈ S} ≃ Fin S.card`
        let eS : {i // i ∈ S} ≃ Fin S.card := (Fintype.equivFinOfCardEq (Fintype.card_coe S))
        -- For each `ω : Fin J → Bool`, define the linear/constant polynomial substitution `g_ω : Fin k → MvPolynomial (Fin S.card) ℤ`
        let y0 : Fin k → ZMod p := fun i => (bg i).1
        let h0 : Fin J → Fin k → ZMod p := fun j i => (bg i).2.1 j
        let subPoly (ω : Fin J → Bool) (i : Fin k) : MvPolynomial (Fin S.card) ℤ :=
          if hi : i ∈ S then
            if cubeVertex y0 h0 ω i = (J : ZMod p) then MvPolynomial.X (eS ⟨i, hi⟩) else 0
          else
            MvPolynomial.C (if (if ht : cubeVertex y0 h0 ω i = (J : ZMod p) then xR ⟨i, hi⟩
                                else (bg i).2.2 ⟨cubeVertex y0 h0 ω i, ht⟩) then (1 : ℤ) else 0)
        have hsub_deg : ∀ ω i, (subPoly ω i).totalDegree ≤ 1 := by
          intro ω i
          unfold subPoly
          split_ifs <;> simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
        let Pstar : MvPolynomial (Fin S.card) ℤ :=
          ∑ ω : Fin J → Bool,
            MvPolynomial.C ((if boolParity ω then (-1 : ℤ) else 1) * c2) *
              MvPolynomial.bind₁ (subPoly ω) P
        have hPstar_deg : Pstar.totalDegree ≤ d := by
          refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
          rw [Finset.sup_le_iff]
          intro ω _
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
          exact (totalDegree_bind₁_le_of_deg_le_one P (subPoly ω) (hsub_deg ω)).trans hP
        let constPhase' : ℝ :=
          ∑ ω : Fin J → Bool, (if boolParity ω then (-1 : ℝ) else 1) *
            ((u : ℝ) * (∑ i : {i // i ∉ S},
              if (if ht : cubeVertex y0 h0 ω i.1 = (J : ZMod p) then xR i
                  else (bg i.1).2.2 ⟨cubeVertex y0 h0 ω i.1, ht⟩) then (1 : ℝ) else 0) / (q : ℝ))
        -- Prove exact equality for every `xS`!
        have hcube_eval : ∀ xS : {i // i ∈ S} → Bool,
            (let t := eTot.symm (bg, eSplit.symm (xS, xR))
             cubeProd (fun y => F (fun i => t.1 i (y i))) t.2.2 t.2.1) =
            e constPhase' *
              e ((u' : ℝ) * (∑ j : Fin S.card, if xS (eS.symm j) then (1 : ℝ) else 0) / (q' : ℝ) +
                 (MvPolynomial.eval (fun j : Fin S.card => if xS (eS.symm j) then (1 : ℤ) else 0) Pstar : ℝ) / (r' : ℝ)) := by
          intro xS
          dsimp only
          let φ0 : Fin k → ZMod p → Bool := (eTot.symm (bg, eSplit.symm (xS, xR))).1
          have hy0 : (eTot.symm (bg, eSplit.symm (xS, xR))).2.2 = y0 := rfl
          have hh0 : (eTot.symm (bg, eSplit.symm (xS, xR))).2.1 = h0 := rfl
          rw [hy0, hh0]
          change cubeProd (fun y => F (fun i => φ0 i (y i))) y0 h0 = _
          -- Use `cubeProd_e`
          rw [cubeProd_e, ← e_add]
          -- Split `1 / r = c1 / p^a + c2 / r'`
          have hinv_r : ∀ z : ℤ,
              (z : ℝ) / (r : ℝ) =
              ((c1 * z : ℤ) : ℝ) / ((p ^ a : ℕ) : ℝ) + ((c2 * z : ℤ) : ℝ) / (r' : ℝ) := by
            intro z
            have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
            have hr'0 : (r' : ℝ) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mp hr'_pos
            have hr_R : (r : ℝ) = (p : ℝ) ^ a * (r' : ℝ) := by exact_mod_cast hr_eq.symm
            have hbez_R : (c1 : ℝ) * (r' : ℝ) + (c2 : ℝ) * (p : ℝ) ^ a = 1 := by
              exact_mod_cast hbez_eq
            rw [hr_R]
            push_cast
            field_simp
            linear_combination (-(z : ℝ)) * hbez_R
          -- Annihilate the `c1 / p^a` cube sum via `cubeSum_mvPoly_mod_pa_eq_zero`!
          have hpa_zero :
              e (∑ ω : Fin J → Bool, (if boolParity ω then (-1 : ℝ) else 1) *
                  (((c1 * MvPolynomial.eval (fun i => if φ0 i (cubeVertex y0 h0 ω i) then (1 : ℤ) else 0) P : ℤ) : ℝ) /
                    ((p ^ a : ℕ) : ℝ))) = 1 := by
            have hsum_eq :
                ∑ ω : Fin J → Bool, (if boolParity ω then (-1 : ℝ) else 1) *
                  (((c1 * MvPolynomial.eval (fun i => if φ0 i (cubeVertex y0 h0 ω i) then (1 : ℤ) else 0) P : ℤ) : ℝ) /
                    ((p ^ a : ℕ) : ℝ)) =
                ((c1 * cubeSum (fun z => MvPolynomial.eval (fun i => if φ0 i (z i) then (1 : ℤ) else 0) P) y0 h0 : ℤ) : ℝ) /
                  (((p ^ a : ℕ) : ℤ) : ℝ) := by
              unfold cubeSum
              push_cast
              rw [Finset.mul_sum, Finset.sum_div]
              apply Finset.sum_congr rfl
              intro ω _
              by_cases hb : boolParity ω <;> simp [hb] <;> ring
            rw [hsum_eq]
            apply e_div_eq_one_of_dvd (Int.natCast_ne_zero.mpr (pow_ne_zero a hp.ne_zero))
            have hmod0 := cubeSum_mvPoly_mod_pa_eq_zero hp P hP φ0 hJ_ge y0 h0
            have hdvd0 : ((p ^ a : ℕ) : ℤ) ∣
                cubeSum (fun z => MvPolynomial.eval (fun i => if φ0 i (z i) then (1 : ℤ) else 0) P) y0 h0 :=
              (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ a)).mp hmod0
            exact dvd_mul_of_dvd_right hdvd0 c1
          -- Match `Pstar` evaluation
          have hPstar_eval :
              (MvPolynomial.eval (fun j : Fin S.card => if xS (eS.symm j) then (1 : ℤ) else 0) Pstar : ℝ) / (r' : ℝ) =
              ∑ ω : Fin J → Bool, (if boolParity ω then (-1 : ℝ) else 1) *
                (((c2 * MvPolynomial.eval (fun i => if φ0 i (cubeVertex y0 h0 ω i) then (1 : ℤ) else 0) P : ℤ) : ℝ) /
                  (r' : ℝ)) := by
            have hval : MvPolynomial.eval (fun j : Fin S.card => if xS (eS.symm j) then (1 : ℤ) else 0) Pstar =
                ∑ ω : Fin J → Bool, ((if boolParity ω then (-1 : ℤ) else 1) * c2) *
                  MvPolynomial.eval (fun i => if φ0 i (cubeVertex y0 h0 ω i) then (1 : ℤ) else 0) P := by
              simp only [Pstar, map_sum, map_mul, MvPolynomial.eval_C, eval_bind₁']
              apply Finset.sum_congr rfl
              intro ω _
              congr 1
              congr 2
              funext i
              unfold subPoly
              by_cases hi : i ∈ S
              · rw [dif_pos hi]
                have hbg_i : bg i = goodBg p J := (Finset.mem_filter.mp hi).2
                by_cases ht : cubeVertex y0 h0 ω i = (J : ZMod p)
                · rw [if_pos ht, MvPolynomial.eval_X, eS.symm_apply_apply]
                  simp [φ0, eTot, eSplit, ht, hi]
                · rw [if_neg ht, map_zero]
                  have hfalse : φ0 i (cubeVertex y0 h0 ω i) = false := by
                    simp [φ0, eTot, ht, hbg_i, goodBg]
                  simp [hfalse]
              · rw [dif_neg hi, MvPolynomial.eval_C]
                simp [φ0, eTot, eSplit, hi]
            rw [hval]
            push_cast
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl
            intro ω _
            cases boolParity ω <;> push_cast <;> ring
          -- Match the linear `u / q` sum
          have hlin_eq :
              ∑ ω : Fin J → Bool, (if boolParity ω then (-1 : ℝ) else 1) *
                ((u : ℝ) * (∑ i : Fin k, if φ0 i (cubeVertex y0 h0 ω i) then (1 : ℝ) else 0) / (q : ℝ)) =
              constPhase' + (u' : ℝ) * (∑ j : Fin S.card, if xS (eS.symm j) then (1 : ℝ) else 0) / (q' : ℝ) := by
            -- Split `∑ i : Fin k` into `i ∈ S` and `i ∉ S`
            have hsplit_i : ∀ ω : Fin J → Bool,
                (∑ i : Fin k, if φ0 i (cubeVertex y0 h0 ω i) then (1 : ℝ) else 0) =
                (∑ i : {i // i ∉ S}, if (if ht : cubeVertex y0 h0 ω i.1 = (J : ZMod p) then xR i
                    else (bg i.1).2.2 ⟨cubeVertex y0 h0 ω i.1, ht⟩) then (1 : ℝ) else 0) +
                (∑ j : Fin S.card, if (cubeVertex y0 h0 ω (eS.symm j).1 = (J : ZMod p))
                    then (if xS (eS.symm j) then (1 : ℝ) else 0) else 0) := by
              intro ω
              rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k)) (fun i => i ∈ S)]
              rw [add_comm]
              congr 1
              · rw [← Finset.sum_coe_sort (Finset.univ.filter (fun i => i ∉ S))]
                let eNotS : {x // x ∈ Finset.univ.filter (fun i => i ∉ S)} ≃ {i // i ∉ S} :=
                  Equiv.subtypeEquivRight (by simp)
                rw [← eNotS.sum_comp]
                apply Finset.sum_congr rfl
                intro i _
                have hi' : (i : Fin k) ∉ S := (Finset.mem_filter.mp i.2).2
                simp [eNotS, φ0, eTot, eSplit, hi']
                try rfl
              · rw [Equiv.sum_comp eS.symm (fun x : {i // i ∈ S} =>
                  if cubeVertex y0 h0 ω x.1 = (J : ZMod p) then (if xS x then (1 : ℝ) else 0) else 0)]
                rw [← Finset.sum_coe_sort (Finset.univ.filter (fun i => i ∈ S))]
                let eInS : {x // x ∈ Finset.univ.filter (fun i => i ∈ S)} ≃ {i // i ∈ S} :=
                  Equiv.subtypeEquivRight (by simp)
                rw [← eInS.sum_comp]
                apply Finset.sum_congr rfl
                intro i _
                have hi : i.1 ∈ S := by simpa using i.2
                have hbg_i : bg i.1 = goodBg p J := (Finset.mem_filter.mp hi).2
                by_cases ht : cubeVertex y0 h0 ω i.1 = (J : ZMod p)
                · simp [eInS, φ0, eTot, eSplit, ht, hi]
                  try rfl
                · have hfalse : φ0 i.1 (cubeVertex y0 h0 ω i.1) = false := by
                    simp [φ0, eTot, ht, hbg_i, goodBg]
                  simp [eInS, ht, hfalse]
            simp_rw [hsplit_i, mul_add, add_div, mul_add, Finset.sum_add_distrib]
            congr 1
            -- Now evaluate the `S` part: for `i ∈ S`, `cubeVertex y0 h0 ω i = wt ω (mod p)`!
            have hgood_vtx : ∀ (ω : Fin J → Bool) (j : Fin S.card),
                cubeVertex y0 h0 ω (eS.symm j).1 =
                (((Finset.univ : Finset (Fin J)).filter (fun t => ω t = true)).card : ZMod p) := by
              intro ω j
              have hbg_j : bg (eS.symm j).1 = goodBg p J := (Finset.mem_filter.mp (eS.symm j).2).2
              unfold cubeVertex
              simp only [Pi.add_apply, Finset.sum_apply, y0, h0, hbg_j, goodBg, zero_add]
              rw [show (∑ c : Fin J, (if ω c = true then (fun i => (bg i).2.1 c) else 0) (eS.symm j).1)
                    = ∑ c : Fin J, (if ω c = true then (1 : ZMod p) else 0) from
                  Finset.sum_congr rfl (fun c _ => by split_ifs <;> simp [hbg_j, goodBg])]
              rw [Finset.sum_boole]
            simp_rw [hgood_vtx]
            have hfactor : ∀ ω : Fin J → Bool,
                (∑ j : Fin S.card,
                  if (((Finset.univ : Finset (Fin J)).filter (fun t => ω t = true)).card : ZMod p) = (J : ZMod p)
                  then (if xS (eS.symm j) then (1 : ℝ) else 0) else 0) =
                (if (((Finset.univ : Finset (Fin J)).filter (fun t => ω t = true)).card : ZMod p) = (J : ZMod p)
                 then (1 : ℝ) else 0) * (∑ j : Fin S.card, if xS (eS.symm j) then (1 : ℝ) else 0) := by
              intro ω
              split_ifs <;> simp
            simp_rw [hfactor]
            have hpull :
                ∑ ω : Fin J → Bool, (if boolParity ω then (-1 : ℝ) else 1) *
                  ((u : ℝ) * ((if (((Finset.univ : Finset (Fin J)).filter (fun t => ω t = true)).card : ZMod p) = (J : ZMod p)
                    then (1 : ℝ) else 0) * (∑ j : Fin S.card, if xS (eS.symm j) then (1 : ℝ) else 0)) / (q : ℝ)) =
                (((u * cJ : ℤ) : ℝ) / (q : ℝ)) * (∑ j : Fin S.card, if xS (eS.symm j) then (1 : ℝ) else 0) := by
              have hcJ_R : (cJ : ℝ) = ∑ ω : Fin J → Bool, (if boolParity ω then (-1 : ℝ) else 1) *
                  (if (((Finset.univ : Finset (Fin J)).filter (fun t => ω t = true)).card : ZMod p) =
                    (J : ZMod p) then (1 : ℝ) else 0) := by
                unfold cJ
                push_cast
                apply Finset.sum_congr rfl
                intro ω _
                split_ifs <;> simp
              rw [show (((u * cJ : ℤ) : ℝ) / (q : ℝ)) = (u : ℝ) * (cJ : ℝ) / (q : ℝ) by push_cast; ring,
                hcJ_R, Finset.mul_sum Finset.univ _ (u : ℝ), Finset.sum_div,
                Finset.sum_mul Finset.univ _ (∑ j : Fin S.card, if xS (eS.symm j) then (1 : ℝ) else 0)]
              apply Finset.sum_congr rfl
              intro ω _
              ring
            rw [hpull, hfrac_eq]
            ring
          -- Combine everything!
          have hsum_split :
              ∑ ω : Fin J → Bool, (if boolParity ω then (-1 : ℝ) else 1) *
                ((u : ℝ) * (∑ i : Fin k, if φ0 i (cubeVertex y0 h0 ω i) then (1 : ℝ) else 0) / (q : ℝ) +
                 (MvPolynomial.eval (fun i => if φ0 i (cubeVertex y0 h0 ω i) then (1 : ℤ) else 0) P : ℝ) / (r : ℝ)) =
              (constPhase' +
                ((u' : ℝ) * (∑ j : Fin S.card, if xS (eS.symm j) then (1 : ℝ) else 0) / (q' : ℝ) +
                 (MvPolynomial.eval (fun j : Fin S.card => if xS (eS.symm j) then (1 : ℤ) else 0) Pstar : ℝ) / (r' : ℝ))) +
              ∑ ω : Fin J → Bool, (if boolParity ω then (-1 : ℝ) else 1) *
                (((c1 * MvPolynomial.eval (fun i => if φ0 i (cubeVertex y0 h0 ω i) then (1 : ℤ) else 0) P : ℤ) : ℝ) /
                  ((p ^ a : ℕ) : ℝ)) := by
            simp_rw [hinv_r, mul_add, Finset.sum_add_distrib]
            rw [hlin_eq, ← hPstar_eval]
            ring
          rw [hsum_split, e_add, hpa_zero, mul_one]
        -- Apply `hunif` via `eS`!
        simp_rw [hcube_eval, ← Finset.mul_sum, mul_left_comm ((2 ^ S.card : ℂ)⁻¹) (e constPhase'),
          norm_mul, norm_e, one_mul]
        let eFun : ({i // i ∈ S} → Bool) ≃ (Fin S.card → Bool) :=
          Equiv.arrowCongr eS (Equiv.refl Bool)
        rw [← eFun.symm.sum_comp]
        have hfun_eq : ∀ x : Fin S.card → Bool,
            e ((u' : ℝ) * (∑ j : Fin S.card, if eFun.symm x (eS.symm j) then (1 : ℝ) else 0) / (q' : ℝ) +
               (MvPolynomial.eval (fun j : Fin S.card => if eFun.symm x (eS.symm j) then (1 : ℤ) else 0) Pstar : ℝ) / (r' : ℝ)) =
            e ((u' : ℝ) * (∑ j : Fin S.card, if x j then (1 : ℝ) else 0) / (q' : ℝ) +
               (MvPolynomial.eval (fun j : Fin S.card => if x j then (1 : ℤ) else 0) Pstar : ℝ) / (r' : ℝ)) := by
          intro x
          have : ∀ j : Fin S.card, eFun.symm x (eS.symm j) = x j := by
            intro j; simp [eFun]
          simp_rw [this]
        simp_rw [hfun_eq]
        have hU := hunif q' hq'_in_Qdivs S.card u' hu'_cop Pstar hPstar_deg
        rw [norm_mul] at hU
        exact hU
      -- Average `C' * ρ' ^ S.card` over `xR`
      calc ((2 ^ Fintype.card {i // i ∉ S} : ℝ)⁻¹) *
            ∑ xR : {i // i ∉ S} → Bool,
              ‖((2 ^ S.card : ℂ)⁻¹) *
                ∑ xS : {i // i ∈ S} → Bool,
                  let t := eTot.symm (bg, eSplit.symm (xS, xR))
                  cubeProd (fun y => F (fun i => t.1 i (y i))) t.2.2 t.2.1‖
          ≤ ((2 ^ Fintype.card {i // i ∉ S} : ℝ)⁻¹) *
              ∑ _xR : {i // i ∉ S} → Bool, (C' * ρ' ^ S.card) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun xR _ => hxR_bound xR)) (by positivity)
        _ = C' * ρ' ^ S.card := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              nsmul_eq_mul]
            push_cast
            rw [← mul_assoc]
            have hne : (2 : ℝ) ^ Fintype.card {i // i ∉ S} ≠ 0 := by positivity
            rw [inv_mul_cancel₀ hne, one_mul]
    -- Step 4: Average `C' * ρ' ^ S.card` over `bg : Fin k → Bg p J`
    have hbg_avg :
        ((M_bg : ℝ) ^ k)⁻¹ * ∑ bg : Fin k → Bg p J,
          C' * ρ' ^ (Finset.univ.filter (fun i : Fin k => bg i = goodBg p J)).card =
        C' * η ^ k := by
      rw [← Finset.mul_sum, mul_left_comm]
      congr 1
      have hprod_sum :
          ∑ bg : Fin k → Bg p J,
            ρ' ^ (Finset.univ.filter (fun i : Fin k => bg i = goodBg p J)).card =
          ∏ _i : Fin k, ∑ b : Bg p J, if b = goodBg p J then ρ' else 1 := by
        rw [Fintype.prod_sum]
        apply Finset.sum_congr rfl
        intro bg _
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      rw [hprod_sum]
      have hone_coord : ∑ b : Bg p J, (if b = goodBg p J then ρ' else 1) = (M_bg : ℝ) * η := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (goodBg p J))]
        rw [if_pos rfl]
        have hrest : ∑ b ∈ Finset.univ.erase (goodBg p J), (if b = goodBg p J then ρ' else 1) =
            ((M_bg : ℝ) - 1) := by
          have hcongr : ∑ b ∈ Finset.univ.erase (goodBg p J), (if b = goodBg p J then ρ' else 1) =
              ∑ _b ∈ Finset.univ.erase (goodBg p J), (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro b hb
            rw [if_neg (Finset.ne_of_mem_erase hb)]
          rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, nsmul_eq_mul, mul_one]
          have h1 : 1 ≤ M_bg := Fintype.card_pos
          rw [Nat.cast_sub h1, Nat.cast_one]
        rw [hrest]
        simp only [η]
        field_simp [ne_of_gt hM_pos]
        ring
      simp_rw [hone_coord, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
      have hne : (M_bg : ℝ) ^ k ≠ 0 := pow_ne_zero k (ne_of_gt hM_pos)
      field_simp [hne]
    -- Combine Steps 1–4!
    calc ‖A‖ ^ (2 ^ J)
        ≤ ((Fintype.card (Fin k → ZMod p → Bool) : ℝ)⁻¹) *
            ∑ φ : Fin k → ZMod p → Bool, (cubeAvg J (fun y : Fin k → ZMod p => F (fun i => φ i (y i)))).re :=
          hA_le_cube
      _ = ((M_bg : ℝ) ^ k)⁻¹ * ∑ bg : Fin k → Bg p J,
            (((2 ^ k : ℂ)⁻¹) * ∑ x' : Fin k → Bool,
              let t := eTot.symm (bg, x')
              cubeProd (fun y => F (fun i => t.1 i (y i))) t.2.2 t.2.1).re := hrhs_eq
      _ ≤ ((M_bg : ℝ) ^ k)⁻¹ * ∑ bg : Fin k → Bg p J,
            C' * ρ' ^ (Finset.univ.filter (fun i : Fin k => bg i = goodBg p J)).card := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum
          intro bg _
          exact (Complex.re_le_norm _).trans (hbg_bound bg)
      _ = C' * η ^ k := hbg_avg

end DigitSums.H1.PartA
