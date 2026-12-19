import Mathlib

/-!
# CubeBox — Unconditional Structural Reductions & Gelfond Engine for `CubeBoxInput`

Task Q11762 (`P4-LEAN-CUBEBOX`), Paper 4 v7.6 (`thm:ur-uniform`, `cor:prime-tuples`, `lem:dual-insert`).

This standalone Lean 4 module matches Duet A's exact definitions from
`DigitSums.H4P.HL.UR.DCFinal` / `DCLocal` / `H4P_UrDualElim` (commit `b5509900`) and proves
**unconditionally** (zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

1. **Exact interior sub-interval characterization (`cubeProdZ_win_eq_zero_of_outside`,
   `cubeProdZ_win_eq_of_inside`)**: for any `F : ℕ → ℂ` and `s : Fin r → ℤ`, `cubeProdZ (win F a Y) y s`
   vanishes outside `[∑ max(0, -s_j), Y - ∑ max(0, s_j))` and equals the unwindowed cube product inside.
2. **Unconditional polynomial twist annihilation (`locCube_twist_eq_of_deg_le`, `locCube_vdC_iter`,
   `locCube_poly_twist_elim`)**:
   - When `R.natDegree ≤ r`, the polynomial twist `e(R(x))` cancels **identically** with zero loss:
     `locCube r (win (G · e(R)) a Y) Y J = locCube r (win G a Y) Y J`.
   - For arbitrary `R.natDegree ≤ D₀`, `K' = D₀ - r` van der Corput steps eliminate `R` completely:
     `(locCube r (win (G · e(R)) a Y) Y J) ^ (2 ^ (max r D₀ - r)) ≤ 2 ^ (2 ^ (max r D₀ - r) - 1) *
       locCube (max r D₀) (win G a Y) Y J`.
3. **Unconditional short-interval cutoff (`short_interval_cube_bound`)**: intervals with
   `Y = a' - a ≤ X^{1 - c}` close immediately at `J = 1`.
4. **Unconditional diagonal excision, necessity falsifier, and off-diagonal non-alignment**:
   - `diag_pair_bound`: diagonal `k₁ = k₂` in `CubePair` contributes at most
     `K^2 * (X^{1 - u / 2^r})^{2^r}` for `K ≥ X^u`.
   - `diag_locCube_eq_one_at_J1`: Rule 25 falsifier showing `locCube r (win 1 X X) X 1 = 1`, hence
     `c₂(u) ≤ u / 2^r` is sharp/necessary.
   - `no_base_power_alignment`: for `b ≥ 2, d ≥ 1, K ≥ 1`, distinct `k₁, k₂ ∈ [K, 2K)` satisfy
     `k₂ ^ d ≠ b ^ m * k₁ ^ d` for all `m : ℕ`.
5. **Unconditional Gelfond (1968) base-`b` Fourier decay (`gelfond_product_formula`,
   `gelfond_two_step_contraction`, `gelfond_fourier_decay`)** plus the `(b - 1)γ ∈ ℤ` falsifier
   (`gelfond_no_decay_of_int`).
6. **Unconditional carry-free `q`-cube truncation (`sb_add_mul_pow`,
   `cubeProdZ_sb_trunc_eq_of_no_carry`)**: exact cancellation of all digits above `b ^ λ` in
   `cubeProdZ` whenever no carry crosses `b ^ λ`.
7. **Assembly (`cubeBox_of_pureDigitCube`)**: reduces `CubeBoxInput` unconditionally to the
   strictly smaller twist-free (`R = 0`), long-interval (`Y > X^{1 - c}`), diagonal-excised
   (`k₁ ≠ k₂`) pure digit cube input `PureDigitCubeInput` (Paper 4 Appendix G).
-/

open Finset BigOperators Polynomial

namespace H4P.HL.UR.DC.CubeBox

/-! ### Verbatim Duet A Spec & DC Definitions -/

/-- Additive character `e(t) = exp(2πi t)`. -/
noncomputable def e (t : ℝ) : ℂ :=
  Complex.exp (2 * ↑Real.pi * Complex.I * (t : ℂ))

/-- Sum of base-`b` digits of `|n|`. -/
def sb (b : ℕ) (n : ℤ) : ℕ :=
  (Nat.digits b n.natAbs).sum

/-- `conjPow k z` conjugates `z` iff `k` is odd. -/
noncomputable def conjPow (k : ℕ) (z : ℂ) : ℂ :=
  if Even k then z else starRingEnd ℂ z

/-- Hamming weight of `ω : Fin r → Bool`. -/
def cubeWeight {r : ℕ} (ω : Fin r → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin r => ω i = true)).card

/-- Discrete Fejér weight `w_J(s) = J⁻² (J - |s|)_+`. -/
noncomputable def fejerWeight (J : ℕ) (s : ℤ) : ℝ :=
  if |s| < (J : ℤ) then ((J : ℝ) - (|s| : ℝ)) / (J : ℝ) ^ 2 else 0

/-- `r`-dimensional cube product of `A : ℤ → ℂ` at base `y` and steps `s : Fin r → ℤ`. -/
noncomputable def cubeProdZ {r : ℕ} (A : ℤ → ℂ) (y : ℤ) (s : Fin r → ℤ) : ℂ :=
  ∏ ω : Fin r → Bool, conjPow (cubeWeight ω) (A (y + ∑ j : Fin r, if ω j then s j else 0))

/-- Window of `F : ℕ → ℂ` on `[a, a + Y)`, moved to `[0, Y) ⊆ ℤ`, zero elsewhere. -/
noncomputable def win (F : ℕ → ℂ) (a Y : ℕ) (y : ℤ) : ℂ :=
  if 0 ≤ y ∧ y < (Y : ℤ) then F (a + y.toNat) else 0

/-- Fejér-weighted local `r`-cube average of absolute inner means of `A` on `[0, Y)`. -/
noncomputable def locCube (r : ℕ) (A : ℤ → ℂ) (Y J : ℕ) : ℝ :=
  ∑ s ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J),
    (∏ j : Fin r, fejerWeight J (s j)) *
      ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖

/-- Single-dilate digit phase `x ↦ e(γ s_b(P(kx)) + R(x))`. -/
noncomputable def psi1 (b : ℕ) (P : ℤ[X]) (γ : ℝ) (k : ℕ) (R : ℝ[X]) (x : ℕ) : ℂ :=
  e (γ * (sb b (P.eval ((k * x : ℕ) : ℤ)) : ℝ) + R.eval (x : ℝ))

/-- Pair-dilate digit phase `x ↦ e(γ s_b(P(k₁x)) - γ s_b(P(k₂x)) + R(x))`. -/
noncomputable def psi2 (b : ℕ) (P : ℤ[X]) (γ : ℝ) (k₁ k₂ : ℕ) (R : ℝ[X]) (x : ℕ) : ℂ :=
  e (γ * (sb b (P.eval ((k₁ * x : ℕ) : ℤ)) : ℝ) - γ * (sb b (P.eval ((k₂ * x : ℕ) : ℤ)) : ℝ)
    + R.eval (x : ℝ))

/-- Verbatim `H4P.HL.UR.DC.CubeSingle`. -/
def CubeSingle (b : ℕ) (P : ℤ[X]) (γ : ℝ) (r : ℕ) (u₀ c₁ : ℝ) (D : ℕ) : Prop :=
  ∃ C₁ : ℝ, ∃ X₁ : ℕ, ∀ X : ℕ, X₁ ≤ X → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (X : ℝ) ^ u₀ →
    ∀ a a' : ℕ, X ≤ a → a < a' → a' ≤ 2 * X → ∀ R : ℝ[X], R.natDegree ≤ D →
      ∃ J : ℕ, 1 ≤ J ∧ J ≤ a' - a ∧
        ((a' - a : ℕ) : ℝ) ^ (2 ^ r) * locCube r (win (psi1 b P γ k R) a (a' - a)) (a' - a) J
          ≤ C₁ * ((X : ℝ) ^ (1 - c₁)) ^ (2 ^ r)

/-- Verbatim `H4P.HL.UR.DC.CubePair`. -/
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

/-- Verbatim `H4P.HL.UR.DC.CubeBoxInput`. -/
def CubeBoxInput : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ d : ℕ, 1 ≤ d → ∀ γ : ℝ, (∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) →
  ∀ D₀ r : ℕ, 2 ≤ r →
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ → ℝ, (∀ u, 0 < u → 0 < c₂ u) ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
        CubeSingle b P γ r u₀ c₁ D₀ ∧ ∀ u : ℝ, 0 < u → CubePair b P γ r u (c₂ u) D₀

/-! ### Basic Character, Conjugation, and Fejér Helpers -/

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  have harg : 2 * ↑Real.pi * Complex.I * (t : ℂ) = (((2 * Real.pi * t) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma e_sub (x y : ℝ) : e (x - y) = e x * starRingEnd ℂ (e y) := by
  unfold e
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

lemma e_zero : e 0 = 1 := by
  unfold e; simp

lemma e_int (z : ℤ) : e (z : ℝ) = 1 := by
  unfold e
  have harg : 2 * ↑Real.pi * Complex.I * ((z : ℝ) : ℂ) = (z : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]

lemma e_eq_one_iff (t : ℝ) : e t = 1 ↔ ∃ z : ℤ, t = z := by
  unfold e
  have harg : 2 * ↑Real.pi * Complex.I * (t : ℂ) = (t : ℂ) * (2 * ↑Real.pi * Complex.I) := by ring
  rw [harg, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨z, hz⟩
    have h2pi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have ht : (t : ℂ) = (z : ℂ) := mul_right_cancel₀ h2pi hz
    exact ⟨z, by exact_mod_cast ht⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, by push_cast; rfl⟩

lemma conjPow_mul (k : ℕ) (z w : ℂ) : conjPow k (z * w) = conjPow k z * conjPow k w := by
  unfold conjPow; split_ifs
  · rfl
  · exact map_mul (starRingEnd ℂ) z w

lemma conjPow_conj (k : ℕ) (z : ℂ) : conjPow k (starRingEnd ℂ z) = starRingEnd ℂ (conjPow k z) := by
  unfold conjPow; split_ifs <;> rfl

lemma conjPow_add (k l : ℕ) (z : ℂ) : conjPow (k + l) z = conjPow k (conjPow l z) := by
  unfold conjPow
  by_cases hk : Even k <;> by_cases hl : Even l
  · simp [hk, hl, hk.add hl]
  · have : ¬ Even (k + l) := by rw [Nat.even_add]; exact fun h => hl (h.mp hk)
    simp [hk, hl, this]
  · have : ¬ Even (k + l) := by rw [Nat.even_add]; exact fun h => hk (h.mpr hl)
    simp [hk, hl, this]
  · have : Even (k + l) := by rw [Nat.even_add]; exact ⟨fun h => (hk h).elim, fun h => (hl h).elim⟩
    simp [hk, hl, this]

lemma norm_conjPow (k : ℕ) (z : ℂ) : ‖conjPow k z‖ = ‖z‖ := by
  unfold conjPow; split_ifs
  · rfl
  · exact Complex.norm_conj z

lemma conjPow_e (k : ℕ) (t : ℝ) : conjPow k (e t) = e (((-1 : ℝ) ^ k) * t) := by
  unfold conjPow
  split_ifs with hk
  · rw [hk.neg_one_pow, one_mul]
  · rw [Nat.not_even_iff_odd.1 hk |>.neg_one_pow, neg_one_mul]
    have := e_sub 0 t
    rw [zero_sub, e_zero, one_mul] at this
    exact this.symm

lemma prod_norm_le_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∏ i ∈ s, f i‖ ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, norm_mul]
    calc ‖f a‖ * ‖∏ i ∈ s, f i‖ ≤ 1 * 1 :=
          mul_le_mul (hf a (mem_insert_self a s))
            (ih fun i hi => hf i (mem_insert_of_mem hi)) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

lemma fejerWeight_nonneg (J : ℕ) (s : ℤ) : 0 ≤ fejerWeight J s := by
  unfold fejerWeight
  split_ifs with h
  · have hle : (|s| : ℝ) ≤ (J : ℝ) := by exact_mod_cast le_of_lt h
    exact div_nonneg (sub_nonneg.2 hle) (sq_nonneg _)
  · exact le_rfl

theorem avg_diff_eq_fejer_sum (J : ℕ) (hJ : 1 ≤ J) (F : ℤ → ℂ) :
    ((J : ℂ) ^ 2)⁻¹ * ∑ t ∈ Ico (0 : ℤ) J, ∑ t' ∈ Ico (0 : ℤ) J, F (t' - t) =
      ∑ s ∈ Ioo (-(J : ℤ)) J, (fejerWeight J s : ℂ) * F s := by
  have hJ0C : (J : ℂ) ≠ 0 := by exact_mod_cast (by omega : J ≠ 0)
  have hgroup : (∑ t ∈ Ico (0 : ℤ) J, ∑ t' ∈ Ico (0 : ℤ) J, F (t' - t)) =
      ∑ s ∈ Ioo (-(J : ℤ)) J,
        (((Ico (0 : ℤ) J).filter (fun t => t + s ∈ Ico (0 : ℤ) J)).card : ℂ) * F s := by
    rw [← Finset.sum_product']
    have hmaps : ∀ p ∈ Ico (0 : ℤ) J ×ˢ Ico (0 : ℤ) J, p.2 - p.1 ∈ Ioo (-(J : ℤ)) J := by
      intro p hp; simp only [mem_product, mem_Ico] at hp; simp only [mem_Ioo]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hcard : ((Ico (0 : ℤ) J ×ˢ Ico (0 : ℤ) J).filter (fun p => p.2 - p.1 = s)).card =
        ((Ico (0 : ℤ) J).filter (fun t => t + s ∈ Ico (0 : ℤ) J)).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp; simp only [mem_filter, mem_product, mem_Ico] at hp ⊢; omega
      · intro p1 hp1 p2 hp2 h1; simp only [mem_filter, mem_product, mem_Ico] at hp1 hp2
        ext; exact h1; omega
      · intro t ht; simp only [mem_filter, mem_Ico] at ht
        refine ⟨(t, t + s), ?_, rfl⟩; simp only [mem_filter, mem_product, mem_Ico]; omega
    have hconst : ∑ p ∈ (Ico (0 : ℤ) J ×ˢ Ico (0 : ℤ) J).filter (fun p => p.2 - p.1 = s),
        F (p.2 - p.1) =
        (((Ico (0 : ℤ) J ×ˢ Ico (0 : ℤ) J).filter (fun p => p.2 - p.1 = s)).card : ℂ) * F s := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun p hp => by simp only [mem_filter] at hp; rw [hp.2]
    rw [hconst, hcard]
  rw [hgroup, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [mem_Ioo] at hs
  have habs : |s| < (J : ℤ) := abs_lt.2 hs
  have hcard_eq : (((Ico (0 : ℤ) J).filter (fun t => t + s ∈ Ico (0 : ℤ) J)).card : ℝ) =
      (J : ℝ) - (|s| : ℝ) := by
    have hset : (Ico (0 : ℤ) J).filter (fun t => t + s ∈ Ico (0 : ℤ) J) =
        Ico (max (0 : ℤ) (-s)) (min (J : ℤ) ((J : ℤ) - s)) := by
      ext t; simp only [mem_filter, mem_Ico, max_le_iff, lt_min_iff]; omega
    rw [hset, Int.card_Ico]
    have h1 : (min (J : ℤ) ((J : ℤ) - s) - max (0 : ℤ) (-s)).toNat = ((J : ℤ) - |s|).toNat := by
      congr 1
      rcases le_or_gt 0 s with hs0 | hs0
      · rw [abs_of_nonneg hs0, min_eq_right (by omega), max_eq_left (by omega)]; ring
      · rw [abs_of_neg hs0, min_eq_left (by omega), max_eq_right (by omega)]
    rw [h1]
    have hcast : (((J : ℤ) - |s|).toNat : ℤ) = (J : ℤ) - |s| := Int.toNat_of_nonneg (by omega)
    exact_mod_cast hcast
  unfold fejerWeight
  simp only [habs, ↓reduceIte]
  have hcardC : (((Ico (0 : ℤ) J).filter (fun t => t + s ∈ Ico (0 : ℤ) J)).card : ℂ) =
      ((J : ℂ) - ((|s| : ℝ) : ℂ)) := by exact_mod_cast hcard_eq
  rw [hcardC]; push_cast; field_simp [hJ0C]

theorem avg_diff_eq_fejer_sum_real (J : ℕ) (hJ : 1 ≤ J) (F : ℤ → ℝ) :
    ((J : ℝ) ^ 2)⁻¹ * ∑ t ∈ Ico (0 : ℤ) J, ∑ t' ∈ Ico (0 : ℤ) J, F (t' - t) =
      ∑ s ∈ Ioo (-(J : ℤ)) J, fejerWeight J s * F s := by
  have h := avg_diff_eq_fejer_sum J hJ (fun s => (F s : ℂ))
  have hre := congr_arg Complex.re h
  have hlhs : ((((J : ℂ) ^ 2)⁻¹ * ∑ t ∈ Ico (0 : ℤ) J, ∑ t' ∈ Ico (0 : ℤ) J, (F (t' - t) : ℂ))).re =
      ((J : ℝ) ^ 2)⁻¹ * ∑ t ∈ Ico (0 : ℤ) J, ∑ t' ∈ Ico (0 : ℤ) J, F (t' - t) := by
    have : (((((J : ℝ) ^ 2)⁻¹ * ∑ t ∈ Ico (0 : ℤ) J, ∑ t' ∈ Ico (0 : ℤ) J, F (t' - t)) : ℝ) : ℂ) =
        ((J : ℂ) ^ 2)⁻¹ * ∑ t ∈ Ico (0 : ℤ) J, ∑ t' ∈ Ico (0 : ℤ) J, (F (t' - t) : ℂ) := by
      push_cast; rfl
    rw [← this, Complex.ofReal_re]
  have hrhs : (∑ s ∈ Ioo (-(J : ℤ)) J, (fejerWeight J s : ℂ) * (F s : ℂ)).re =
      ∑ s ∈ Ioo (-(J : ℤ)) J, fejerWeight J s * F s := by
    have : ((∑ s ∈ Ioo (-(J : ℤ)) J, fejerWeight J s * F s : ℝ) : ℂ) =
        ∑ s ∈ Ioo (-(J : ℤ)) J, (fejerWeight J s : ℂ) * (F s : ℂ) := by
      push_cast; rfl
    rw [← this, Complex.ofReal_re]
  linarith

lemma fejerWeight_sum_eq_one (J : ℕ) (hJ : 1 ≤ J) :
    ∑ s ∈ Ioo (-(J : ℤ)) J, fejerWeight J s = 1 := by
  have h := avg_diff_eq_fejer_sum J hJ (fun _ => (1 : ℂ))
  have hJ0 : (J : ℂ) ≠ 0 := by exact_mod_cast (by omega : J ≠ 0)
  have hcard : (Ico (0 : ℤ) J).card = J := by simp
  simp only [Finset.sum_const, hcard, nsmul_eq_mul, mul_one] at h
  have hlhs : ((J : ℂ) ^ 2)⁻¹ * ((J : ℂ) * (J : ℂ)) = 1 := by field_simp [hJ0]
  rw [hlhs] at h
  simpa using (congr_arg Complex.re h).symm

lemma locCube_nonneg (r : ℕ) (A : ℤ → ℂ) (Y J : ℕ) : 0 ≤ locCube r A Y J := by
  unfold locCube
  exact Finset.sum_nonneg fun s _ =>
    mul_nonneg (Finset.prod_nonneg fun j _ => fejerWeight_nonneg J (s j)) (norm_nonneg _)

lemma locCube_le_one (r : ℕ) (A : ℤ → ℂ) (hA : ∀ y, ‖A y‖ ≤ 1) (Y J : ℕ) (hJ : 1 ≤ J) :
    locCube r A Y J ≤ 1 := by
  unfold locCube
  have hin : ∀ s : Fin r → ℤ, ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖ ≤ 1 := by
    intro s
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos Y with h0 | hYp
    · subst h0; simp
    have hY0 : (0 : ℝ) < Y := by exact_mod_cast hYp
    have hsum : ‖∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖ ≤ Y := by
      refine (norm_sum_le _ _).trans ?_
      have : ∀ y ∈ Ico (0 : ℤ) Y, ‖cubeProdZ A y s‖ ≤ 1 := by
        intro y _; unfold cubeProdZ
        exact prod_norm_le_one _ _ fun ω _ => by rw [norm_conjPow]; exact hA _
      refine (Finset.sum_le_sum this).trans ?_; simp
    calc (Y : ℝ)⁻¹ * ‖∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖ ≤ (Y : ℝ)⁻¹ * Y :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := inv_mul_cancel₀ hY0.ne'
  calc ∑ s ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J),
        (∏ j : Fin r, fejerWeight J (s j)) * ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖
      ≤ ∑ s ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J), (∏ j : Fin r, fejerWeight J (s j)) := by
        refine Finset.sum_le_sum fun s _ => ?_
        have h0 : 0 ≤ ∏ j : Fin r, fejerWeight J (s j) :=
          Finset.prod_nonneg fun j _ => fejerWeight_nonneg J (s j)
        calc (∏ j : Fin r, fejerWeight J (s j)) * ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖
            ≤ (∏ j : Fin r, fejerWeight J (s j)) * 1 := mul_le_mul_of_nonneg_left (hin s) h0
          _ = _ := mul_one _
    _ = ∏ _j : Fin r, ∑ t ∈ Ioo (-(J : ℤ)) J, fejerWeight J t := by rw [Finset.prod_univ_sum]
    _ = 1 := by rw [fejerWeight_sum_eq_one J hJ]; simp

lemma win_norm_le_one (F : ℕ → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1) (a Y : ℕ) (y : ℤ) :
    ‖win F a Y y‖ ≤ 1 := by
  unfold win; split_ifs
  · exact hF _
  · simp

lemma win_supp (F : ℕ → ℂ) (a Y : ℕ) : ∀ y : ℤ, y ∉ Ico (0 : ℤ) Y → win F a Y y = 0 := by
  intro y hy; unfold win; rw [if_neg]; intro h; exact hy (Finset.mem_Ico.2 h)

/-! ### Theorem 1: Exact Interior Sub-interval Identity for `cubeProdZ (win F a Y)` -/

/-- Lower shift overhang `L(s) = ∑_j max(0, -s_j)`. -/
def shiftLow {r : ℕ} (s : Fin r → ℤ) : ℤ :=
  ∑ j : Fin r, max 0 (-s j)

/-- Upper shift overhang `U(s) = ∑_j max(0, s_j)`. -/
def shiftHigh {r : ℕ} (s : Fin r → ℤ) : ℤ :=
  ∑ j : Fin r, max 0 (s j)

lemma shift_bounds {r : ℕ} (s : Fin r → ℤ) (ω : Fin r → Bool) :
    -shiftLow s ≤ (∑ j : Fin r, if ω j then s j else 0) ∧
    (∑ j : Fin r, if ω j then s j else 0) ≤ shiftHigh s := by
  constructor
  · unfold shiftLow
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    cases ω j <;> simp [max_le_iff] <;> omega
  · unfold shiftHigh
    refine Finset.sum_le_sum fun j _ => ?_
    cases ω j <;> simp

/-- **Theorem 1a**: `cubeProdZ (win F a Y) y s = 0` outside `[shiftLow s, Y - shiftHigh s)`. -/
theorem cubeProdZ_win_eq_zero_of_outside {r : ℕ} (F : ℕ → ℂ) (a Y : ℕ) (s : Fin r → ℤ) (y : ℤ)
    (hout : y < shiftLow s ∨ (Y : ℤ) - shiftHigh s ≤ y) :
    cubeProdZ (win F a Y) y s = 0 := by
  unfold cubeProdZ
  rcases hout with hlow | hhigh
  · let ω₀ : Fin r → Bool := fun j => decide (s j < 0)
    refine Finset.prod_eq_zero (i := ω₀) (Finset.mem_univ _) ?_
    have hsum : (∑ j : Fin r, if ω₀ j then s j else 0) = -shiftLow s := by
      unfold shiftLow
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [ω₀]
      by_cases hj : s j < 0
      · simp [hj, max_eq_right (by omega : (0 : ℤ) ≤ -s j)]
      · simp [hj, max_eq_left (by omega : -s j ≤ 0)]
    have hneg : y + ∑ j : Fin r, (if ω₀ j then s j else 0) < 0 := by linarith
    have hw : win F a Y (y + ∑ j : Fin r, if ω₀ j then s j else 0) = 0 := by
      unfold win; rw [if_neg]; omega
    rw [hw]; unfold conjPow; split_ifs <;> simp
  · let ω₁ : Fin r → Bool := fun j => decide (0 < s j)
    refine Finset.prod_eq_zero (i := ω₁) (Finset.mem_univ _) ?_
    have hsum : (∑ j : Fin r, if ω₁ j then s j else 0) = shiftHigh s := by
      unfold shiftHigh
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [ω₁]
      by_cases hj : 0 < s j
      · simp [hj, max_eq_right (by omega : (0 : ℤ) ≤ s j)]
      · simp [hj, max_eq_left (by omega : s j ≤ 0)]
    have hge : (Y : ℤ) ≤ y + ∑ j : Fin r, if ω₁ j then s j else 0 := by linarith
    have hw : win F a Y (y + ∑ j : Fin r, if ω₁ j then s j else 0) = 0 := by
      unfold win; rw [if_neg]; omega
    rw [hw]; unfold conjPow; split_ifs <;> simp

/-- **Theorem 1b**: Inside `[shiftLow s, Y - shiftHigh s)`, `cubeProdZ (win F a Y) y s` equals
the exact unwindowed cube product of `F` shifted by `a`. -/
theorem cubeProdZ_win_eq_of_inside {r : ℕ} (F : ℕ → ℂ) (a Y : ℕ) (s : Fin r → ℤ) (y : ℤ)
    (hlo : shiftLow s ≤ y) (hhi : y < (Y : ℤ) - shiftHigh s) :
    cubeProdZ (win F a Y) y s =
      ∏ ω : Fin r → Bool, conjPow (cubeWeight ω)
        (F (a + (y + ∑ j : Fin r, if ω j then s j else 0).toNat)) := by
  unfold cubeProdZ
  refine Finset.prod_congr rfl fun ω _ => ?_
  have hb := shift_bounds s ω
  unfold win
  rw [if_pos ⟨by linarith, by linarith⟩]

/-! ### Theorem 2: Unconditional Polynomial Twist Annihilation (`Weyl` + `vdC`) -/

/-- Discrete forward difference `(Δ_h R)(X) = R(X) - R(X + h)` on `ℝ[X]`. -/
noncomputable def polyDiff (h : ℝ) (R : ℝ[X]) : ℝ[X] :=
  R - R.comp (Polynomial.X + Polynomial.C h)

lemma polyDiff_eval (h : ℝ) (R : ℝ[X]) (x : ℝ) :
    (polyDiff h R).eval x = R.eval x - R.eval (x + h) := by
  unfold polyDiff
  simp [Polynomial.eval_comp]

lemma natDegree_polyDiff_le (h : ℝ) (R : ℝ[X]) :
    (polyDiff h R).natDegree ≤ R.natDegree - 1 := by
  by_cases hR : R = 0
  · subst hR; simp [polyDiff]
  by_cases hd : R.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hd]
    simp [polyDiff]
  have hpos : 1 ≤ R.natDegree := by omega
  -- Compare top coefficient of `R` and `R.comp (X + C h)`
  set d := R.natDegree with hd_def
  have hdeg_comp : (R.comp (Polynomial.X + Polynomial.C h)).natDegree = d := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
  have hcoeff_comp : (R.comp (Polynomial.X + Polynomial.C h)).coeff d = R.coeff d := by
    have hlc := Polynomial.leadingCoeff_comp (p := R) (q := Polynomial.X + Polynomial.C h)
      (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero)
    rw [Polynomial.leadingCoeff, hdeg_comp] at hlc
    rw [Polynomial.leadingCoeff_X_add_C, one_pow, mul_one] at hlc
    exact hlc
  have hdeg_le : (polyDiff h R).natDegree ≤ d := by
    unfold polyDiff
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le le_rfl hdeg_comp.le)
  have hcoeff_zero : (polyDiff h R).coeff d = 0 := by
    unfold polyDiff
    rw [Polynomial.coeff_sub, hcoeff_comp, sub_self]
  by_cases hlt : (polyDiff h R).natDegree < d
  · omega
  · exfalso
    have heq : (polyDiff h R).natDegree = d := by omega
    have hne : (polyDiff h R).coeff (polyDiff h R).natDegree ≠ 0 := by
      apply Polynomial.leadingCoeff_ne_zero.2
      intro hz
      rw [hz, Polynomial.natDegree_zero] at heq
      omega
    rw [heq] at hne
    exact hne hcoeff_zero

/-- Iterated `r`-fold polynomial difference along `s : Fin r → ℤ`. -/
noncomputable def iterDiff : ∀ {r : ℕ}, (Fin r → ℤ) → ℝ[X] → ℝ[X]
  | 0, _, R => R
  | _ + 1, s, R => iterDiff (Fin.tail s) (polyDiff (s 0 : ℝ) R)

lemma natDegree_iterDiff_le : ∀ {r : ℕ} (s : Fin r → ℤ) (R : ℝ[X]),
    (iterDiff s R).natDegree ≤ R.natDegree - r
  | 0, _, R => by simp [iterDiff]
  | r + 1, s, R => by
    simp only [iterDiff]
    have h1 := natDegree_iterDiff_le (Fin.tail s) (polyDiff (s 0 : ℝ) R)
    have h2 := natDegree_polyDiff_le (s 0 : ℝ) R
    omega

lemma iterDiff_eval_const_of_deg_le {r : ℕ} (s : Fin r → ℤ) (R : ℝ[X]) (hdeg : R.natDegree ≤ r) :
    ∃ c : ℝ, ∀ x : ℝ, (iterDiff s R).eval x = c := by
  have hd0 : (iterDiff s R).natDegree = 0 := by
    have := natDegree_iterDiff_le s R; omega
  refine ⟨(iterDiff s R).coeff 0, fun x => ?_⟩
  nth_rw 1 [Polynomial.eq_C_of_natDegree_eq_zero hd0]
  simp

/-- Helper `consBool` for induction on `r`. -/
def consBool {r : ℕ} (b : Bool) : (Fin r → Bool) ↪ (Fin (r + 1) → Bool) where
  toFun ω' := @Fin.cons r (fun _ => Bool) b ω'
  inj' ω₁ ω₂ h := by funext i; simpa using congr_fun h i.succ

@[simp] lemma consBool_zero {r : ℕ} (b : Bool) (ω' : Fin r → Bool) :
    consBool b ω' 0 = b := rfl

@[simp] lemma consBool_succ {r : ℕ} (b : Bool) (ω' : Fin r → Bool) (j : Fin r) :
    consBool b ω' j.succ = ω' j := rfl

lemma cubeWeight_cons_false {r : ℕ} (ω' : Fin r → Bool) :
    cubeWeight (consBool false ω') = cubeWeight ω' := by
  unfold cubeWeight
  have h : (Finset.univ.filter (fun i : Fin (r + 1) => consBool false ω' i = true)) =
      (Finset.univ.filter (fun j : Fin r => ω' j = true)).map (Fin.succEmb r) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [Fin.succEmb]
  rw [h, Finset.card_map]

lemma cubeWeight_cons_true {r : ℕ} (ω' : Fin r → Bool) :
    cubeWeight (consBool true ω') = cubeWeight ω' + 1 := by
  unfold cubeWeight
  have h : (Finset.univ.filter (fun i : Fin (r + 1) => consBool true ω' i = true)) =
      insert (0 : Fin (r + 1))
        ((Finset.univ.filter (fun j : Fin r => ω' j = true)).map (Fin.succEmb r)) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [Fin.succEmb]
  rw [h, Finset.card_insert_of_notMem (by simp [Fin.succEmb]), Finset.card_map, add_comm]

lemma bool_univ_split (r : ℕ) :
    (Finset.univ : Finset (Fin (r + 1) → Bool)) =
      (Finset.univ.map (consBool (r := r) false)) ∪ (Finset.univ.map (consBool (r := r) true)) := by
  ext ω
  simp only [mem_univ, mem_union, mem_map, true_and, true_iff]
  cases h0 : ω 0
  · left; refine ⟨Fin.tail ω, ?_⟩
    funext i; refine Fin.cases h0.symm (fun _ => rfl) i
  · right; refine ⟨Fin.tail ω, ?_⟩
    funext i; refine Fin.cases h0.symm (fun _ => rfl) i

lemma bool_cons_disjoint (r : ℕ) (s₁ s₂ : Finset (Fin r → Bool)) :
    Disjoint (s₁.map (consBool false)) (s₂.map (consBool true)) := by
  rw [Finset.disjoint_left]
  intro ω h1 h2
  simp only [mem_map] at h1 h2
  rcases h1 with ⟨_, _, rfl⟩
  rcases h2 with ⟨_, _, h2⟩
  have := congr_fun h2 0
  simp at this

lemma cubeProdZ_succ {r : ℕ} (A : ℤ → ℂ) (y s₀ : ℤ) (s' : Fin r → ℤ) :
    cubeProdZ (fun u => A u * starRingEnd ℂ (A (u + s₀))) y s' =
      cubeProdZ A y (@Fin.cons r (fun _ => ℤ) s₀ s') := by
  unfold cubeProdZ
  rw [bool_univ_split r, Finset.prod_union (bool_cons_disjoint r _ _),
    Finset.prod_map, Finset.prod_map, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ω' _ => ?_
  simp only [cubeWeight_cons_false, cubeWeight_cons_true,
    Fin.sum_univ_succ, consBool_zero, consBool_succ, Fin.cons_zero, Fin.cons_succ,
    Bool.false_eq_true, ↓reduceIte, zero_add]
  rw [conjPow_mul, conjPow_add]
  have h1 : conjPow 1 (A (y + (s₀ + ∑ j : Fin r, if ω' j = true then s' j else 0))) =
      starRingEnd ℂ (A (y + (∑ j : Fin r, if ω' j = true then s' j else 0) + s₀)) := by
    unfold conjPow; simp only [Nat.not_even_one, ↓reduceIte]; congr 2; ring
  rw [h1]

lemma cubeProdZ_mul {r : ℕ} (A B : ℤ → ℂ) (y : ℤ) (s : Fin r → ℤ) :
    cubeProdZ (fun u => A u * B u) y s = cubeProdZ A y s * cubeProdZ B y s := by
  unfold cubeProdZ
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ω _ => conjPow_mul _ _ _

lemma cubeProdZ_e_poly : ∀ {r : ℕ} (R : ℝ[X]) (a : ℕ) (y : ℤ) (s : Fin r → ℤ),
    cubeProdZ (fun u : ℤ => e (R.eval ((a : ℝ) + (u : ℝ)))) y s =
      e ((iterDiff s R).eval ((a : ℝ) + (y : ℝ)))
  | 0, R, a, y, s => by
    unfold cubeProdZ iterDiff
    have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {fun _ => false} := by
      ext ω; simp only [mem_univ, mem_singleton, true_iff]; funext i; exact Fin.elim0 i
    rw [huniv, Finset.prod_singleton]
    have hcw : cubeWeight (fun _ : Fin 0 => false) = 0 := by unfold cubeWeight; simp
    rw [hcw]; unfold conjPow; simp
  | r + 1, R, a, y, s => by
    have hcons : s = @Fin.cons r (fun _ => ℤ) (s 0) (Fin.tail s) := by
      funext i; refine Fin.cases rfl (fun _ => rfl) i
    rw [hcons, ← cubeProdZ_succ]
    have hstep : (fun u : ℤ => e (R.eval ((a : ℝ) + (u : ℝ))) *
        starRingEnd ℂ (e (R.eval ((a : ℝ) + ((u + s 0 : ℤ) : ℝ))))) =
        fun u : ℤ => e ((polyDiff (s 0 : ℝ) R).eval ((a : ℝ) + (u : ℝ))) := by
      funext u
      rw [← e_sub, polyDiff_eval]
      congr 2; push_cast; ring
    rw [hstep, cubeProdZ_e_poly (polyDiff (s 0 : ℝ) R) a y (Fin.tail s)]
    rfl

lemma win_mul_e_poly (G : ℕ → ℂ) (R : ℝ[X]) (a Y : ℕ) (y : ℤ) :
    win (fun x => G x * e (R.eval (x : ℝ))) a Y y =
      win G a Y y * e (R.eval ((a : ℝ) + (y : ℝ))) := by
  unfold win
  split_ifs with h
  · dsimp only
    have hy : ((a + y.toNat : ℕ) : ℝ) = (a : ℝ) + (y : ℝ) := by
      have hZ : ((a + y.toNat : ℕ) : ℤ) = (a : ℤ) + y := by omega
      exact_mod_cast hZ
    rw [hy]
  · simp

/-- **Theorem 2a (Free polynomial twist annihilation for `deg R ≤ r`)**:
Whenever `R.natDegree ≤ r`, the polynomial twist `e(R(x))` cancels **identically** inside
`locCube r` with zero loss. -/
theorem locCube_twist_eq_of_deg_le (r : ℕ) (G : ℕ → ℂ) (R : ℝ[X]) (hdeg : R.natDegree ≤ r)
    (a Y J : ℕ) :
    locCube r (win (fun x => G x * e (R.eval (x : ℝ))) a Y) Y J =
      locCube r (win G a Y) Y J := by
  unfold locCube
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  obtain ⟨c, hc⟩ := iterDiff_eval_const_of_deg_le s R hdeg
  have hsum : (∑ y ∈ Ico (0 : ℤ) Y,
      cubeProdZ (win (fun x => G x * e (R.eval (x : ℝ))) a Y) y s) =
      e c * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ (win G a Y) y s := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hfun : win (fun x => G x * e (R.eval (x : ℝ))) a Y =
        fun u => win G a Y u * e (R.eval ((a : ℝ) + (u : ℝ))) :=
      funext (win_mul_e_poly G R a Y)
    rw [hfun, cubeProdZ_mul, cubeProdZ_e_poly, hc, mul_comm]
  rw [hsum, ← mul_assoc, mul_comm ((Y : ℂ)⁻¹), mul_assoc, norm_mul, norm_e, one_mul]

/-- **Single-step Fejér van der Corput inequality** for `A` supported on `[0, Y)`:
`‖Y⁻¹ ∑_{y∈[0,Y)} A(y)‖^2 ≤ (1 + (J-1)/Y) ∑_{s∈(-J,J)} w_J(s) ‖Y⁻¹ ∑_{y∈[0,Y)} A(y) conj(A(y+s))‖`. -/
theorem vdC_step_single (Y J : ℕ) (hY : 1 ≤ Y) (hJ : 1 ≤ J) (A : ℤ → ℂ)
    (hAsupp : ∀ y : ℤ, y ∉ Ico (0 : ℤ) Y → A y = 0) :
    ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, A y‖ ^ 2 ≤
      (1 + ((J : ℝ) - 1) / (Y : ℝ)) *
        ∑ s ∈ Ioo (-(J : ℤ)) J, fejerWeight J s *
          ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, A y * starRingEnd ℂ (A (y + s))‖ := by
  have hY0 : (Y : ℝ) ≠ 0 := by exact_mod_cast (by omega : Y ≠ 0)
  have hJ0C : (J : ℂ) ≠ 0 := by exact_mod_cast (by omega : J ≠ 0)
  set W : Finset ℤ := Ico (1 - (J : ℤ)) Y with hWdef
  have hWcard : (W.card : ℝ) = (Y : ℝ) + (J : ℝ) - 1 := by
    rw [hWdef, Int.card_Ico]
    have hcast : (((Y : ℤ) - (1 - (J : ℤ))).toNat : ℤ) = (Y : ℤ) - (1 - (J : ℤ)) :=
      Int.toNat_of_nonneg (by omega)
    have hR : (((Y : ℤ) - (1 - (J : ℤ))).toNat : ℝ) = (Y : ℝ) - (1 - (J : ℝ)) := by
      exact_mod_cast hcast
    linarith
  have hshift : ∀ t ∈ Ico (0 : ℤ) J, (∑ y ∈ Ico (0 : ℤ) Y, A y) = ∑ y ∈ W, A (y + t) := by
    intro t ht; simp only [mem_Ico] at ht
    have h1 : (∑ y ∈ Ico (0 : ℤ) Y, A y) = ∑ y ∈ Ico (-t) ((Y : ℤ) - t), A (y + t) := by
      refine Finset.sum_nbij' (fun y => y - t) (fun y => y + t) ?_ ?_ ?_ ?_ ?_
      · intro y hy; simp only [mem_Ico] at hy ⊢; omega
      · intro y hy; simp only [mem_Ico] at hy ⊢; omega
      · intro y _; ring
      · intro y _; ring
      · intro y _; simp
    rw [h1]
    refine Finset.sum_subset ?_ ?_
    · intro y hy; simp only [hWdef, mem_Ico] at hy ⊢; omega
    · intro y _ hnot
      exact hAsupp (y + t) (by simp only [mem_Ico] at hnot ⊢; omega)
  set S : ℂ := ∑ y ∈ Ico (0 : ℤ) Y, A y with hSdef
  set C : ℤ → ℂ := fun y => ((J : ℂ)⁻¹) * ∑ t ∈ Ico (0 : ℤ) J, A (y + t) with hCdef
  have hS_rew : S = ∑ y ∈ W, C y := by
    have h1 : ∑ t ∈ Ico (0 : ℤ) J, ∑ y ∈ W, A (y + t) = (J : ℂ) * S := by
      calc ∑ t ∈ Ico (0 : ℤ) J, ∑ y ∈ W, A (y + t)
          = ∑ _t ∈ Ico (0 : ℤ) J, S := Finset.sum_congr rfl fun t ht => (hshift t ht).symm
        _ = (J : ℂ) * S := by simp [nsmul_eq_mul]
    calc S = ((J : ℂ)⁻¹) * ((J : ℂ) * S) := (inv_mul_cancel_left₀ hJ0C S).symm
      _ = ((J : ℂ)⁻¹) * ∑ t ∈ Ico (0 : ℤ) J, ∑ y ∈ W, A (y + t) := by rw [h1]
      _ = ((J : ℂ)⁻¹) * ∑ y ∈ W, ∑ t ∈ Ico (0 : ℤ) J, A (y + t) := by rw [Finset.sum_comm]
      _ = ∑ y ∈ W, C y := by rw [Finset.mul_sum]
  have hCS : ‖S‖ ^ 2 ≤ (W.card : ℝ) * ∑ y ∈ W, ‖C y‖ ^ 2 := by
    calc ‖S‖ ^ 2 ≤ (∑ y ∈ W, ‖C y‖) ^ 2 := by
          rw [hS_rew]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (W.card : ℝ) * ∑ y ∈ W, ‖C y‖ ^ 2 := sq_sum_le_card_mul_sum_sq
  have hexpand : (∑ y ∈ W, ‖C y‖ ^ 2) =
      ((((J : ℂ) ^ 2)⁻¹ * ∑ t ∈ Ico (0 : ℤ) J, ∑ t' ∈ Ico (0 : ℤ) J,
        ∑ y ∈ Ico (0 : ℤ) Y, A y * starRingEnd ℂ (A (y + (t' - t))))).re := by
    have hlhs_re : (∑ y ∈ W, ‖C y‖ ^ 2) = (∑ y ∈ W, C y * starRingEnd ℂ (C y)).re := by
      have hcast : ((∑ y ∈ W, ‖C y‖ ^ 2 : ℝ) : ℂ) = ∑ y ∈ W, C y * starRingEnd ℂ (C y) := by
        push_cast
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      rw [← hcast, Complex.ofReal_re]
    rw [hlhs_re]; congr 1
    have hCsq : ∀ y, C y * starRingEnd ℂ (C y) =
        ((J : ℂ) ^ 2)⁻¹ * ∑ t ∈ Ico (0 : ℤ) J, ∑ t' ∈ Ico (0 : ℤ) J,
          A (y + t) * starRingEnd ℂ (A (y + t')) := by
      intro y
      rw [hCdef, map_mul, map_inv₀, map_natCast, map_sum]
      rw [show ((J : ℂ)⁻¹ * ∑ t ∈ Ico (0 : ℤ) J, A (y + t)) *
            ((J : ℂ)⁻¹ * ∑ t' ∈ Ico (0 : ℤ) J, starRingEnd ℂ (A (y + t'))) =
          ((J : ℂ) ^ 2)⁻¹ * ((∑ t ∈ Ico (0 : ℤ) J, A (y + t)) *
            (∑ t' ∈ Ico (0 : ℤ) J, starRingEnd ℂ (A (y + t')))) by ring]
      congr 1; rw [Finset.sum_mul_sum]
    simp_rw [hCsq]
    rw [← Finset.mul_sum]
    congr 1
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht => ?_
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t' _ => ?_
    simp only [mem_Ico] at ht
    have hback : (∑ y ∈ Ico (0 : ℤ) Y, A y * starRingEnd ℂ (A (y + (t' - t)))) =
        ∑ y ∈ Ico (-t) ((Y : ℤ) - t), A (y + t) * starRingEnd ℂ (A (y + t')) := by
      refine Finset.sum_nbij' (fun y => y - t) (fun y => y + t) ?_ ?_ ?_ ?_ ?_
      · intro y hy; simp only [mem_Ico] at hy ⊢; omega
      · intro y hy; simp only [mem_Ico] at hy ⊢; omega
      · intro y _; ring
      · intro y _; ring
      · intro y _; congr 1
        · congr 1; ring
        · congr 2; ring
    rw [hback]
    refine (Finset.sum_subset ?_ ?_).symm
    · intro y hy; simp only [hWdef, mem_Ico] at hy ⊢; omega
    · intro y _ hnot
      rw [hAsupp (y + t) (by simp only [mem_Ico] at hnot ⊢; omega), zero_mul]
  have hre_le : ((((J : ℂ) ^ 2)⁻¹ * ∑ t ∈ Ico (0 : ℤ) J, ∑ t' ∈ Ico (0 : ℤ) J,
      ∑ y ∈ Ico (0 : ℤ) Y, A y * starRingEnd ℂ (A (y + (t' - t)))).re) ≤
      ((J : ℝ) ^ 2)⁻¹ * ∑ t ∈ Ico (0 : ℤ) J, ∑ t' ∈ Ico (0 : ℤ) J,
        ‖∑ y ∈ Ico (0 : ℤ) Y, A y * starRingEnd ℂ (A (y + (t' - t)))‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
  rw [← avg_diff_eq_fejer_sum_real J hJ
    (fun s => ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, A y * starRingEnd ℂ (A (y + s))‖)]
  have hrhs_eq : ∀ t t',
      ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, A y * starRingEnd ℂ (A (y + (t' - t)))‖ =
      (Y : ℝ)⁻¹ * ‖∑ y ∈ Ico (0 : ℤ) Y, A y * starRingEnd ℂ (A (y + (t' - t)))‖ :=
    fun _ _ => by rw [norm_mul, norm_inv, Complex.norm_natCast]
  simp_rw [hrhs_eq, ← Finset.mul_sum]
  rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
  have hWY : (W.card : ℝ) / (Y : ℝ) = 1 + ((J : ℝ) - 1) / (Y : ℝ) := by
    rw [hWcard]; field_simp [hY0]; ring
  rw [← hWY]
  have h1 := mul_le_mul_of_nonneg_left
    (hCS.trans (mul_le_mul_of_nonneg_left (hexpand.le.trans hre_le) (Nat.cast_nonneg _)))
    (by positivity : 0 ≤ ((Y : ℝ)⁻¹) ^ 2)
  calc ((Y : ℝ)⁻¹) ^ 2 * ‖S‖ ^ 2
      ≤ ((Y : ℝ)⁻¹) ^ 2 * ((W.card : ℝ) * (((J : ℝ) ^ 2)⁻¹ *
          ∑ t ∈ Ico (0 : ℤ) J, ∑ t' ∈ Ico (0 : ℤ) J,
            ‖∑ y ∈ Ico (0 : ℤ) Y, A y * starRingEnd ℂ (A (y + (t' - t)))‖)) := h1
    _ = ((W.card : ℝ) / (Y : ℝ)) * (((J : ℝ) ^ 2)⁻¹ * ((Y : ℝ)⁻¹ *
          ∑ t ∈ Ico (0 : ℤ) J, ∑ t' ∈ Ico (0 : ℤ) J,
            ‖∑ y ∈ Ico (0 : ℤ) Y, A y * starRingEnd ℂ (A (y + (t' - t)))‖)) := by ring

lemma cubeProdZ_supp {r : ℕ} (A : ℤ → ℂ) (Y : ℕ) (hAsupp : ∀ y : ℤ, y ∉ Ico (0 : ℤ) Y → A y = 0)
    (s : Fin r → ℤ) : ∀ y : ℤ, y ∉ Ico (0 : ℤ) Y → cubeProdZ A y s = 0 := by
  intro y hy
  unfold cubeProdZ
  refine Finset.prod_eq_zero (i := fun _ => false) (Finset.mem_univ _) ?_
  have h0 : (∑ j : Fin r, if (fun _ : Fin r => false) j then s j else 0) = 0 := by simp
  rw [h0, add_zero, hAsupp y hy]
  unfold conjPow; split_ifs <;> simp

lemma cubeProdZ_mul_conj_shift {r : ℕ} (A : ℤ → ℂ) (y s₀ : ℤ) (s' : Fin r → ℤ) :
    cubeProdZ A y s' * starRingEnd ℂ (cubeProdZ A (y + s₀) s') =
      cubeProdZ A y (@Fin.cons r (fun _ => ℤ) s₀ s') := by
  rw [← cubeProdZ_succ]
  unfold cubeProdZ
  rw [map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ω _ => ?_
  rw [conjPow_mul, conjPow_conj]
  congr 3; ring

/-- **Theorem 2b (One van der Corput step on `locCube`)**:
For any `A` supported on `[0, Y)` and `1 ≤ J ≤ Y`,
`(locCube r A Y J) ^ 2 ≤ 2 * locCube (r + 1) A Y J`. -/
theorem locCube_vdC_step (r Y J : ℕ) (hY : 1 ≤ Y) (hJ : 1 ≤ J) (hJY : J ≤ Y)
    (A : ℤ → ℂ) (hAsupp : ∀ y : ℤ, y ∉ Ico (0 : ℤ) Y → A y = 0) :
    (locCube r A Y J) ^ 2 ≤ 2 * locCube (r + 1) A Y J := by
  set Sset := Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J) with hSset
  have hw_nn : ∀ s ∈ Sset, 0 ≤ ∏ j : Fin r, fejerWeight J (s j) :=
    fun s _ => Finset.prod_nonneg fun j _ => fejerWeight_nonneg J (s j)
  have hw_sum : ∑ s ∈ Sset, (∏ j : Fin r, fejerWeight J (s j)) = 1 := by
    rw [hSset, ← Finset.prod_univ_sum, fejerWeight_sum_eq_one J hJ]; simp
  have hjensen : (locCube r A Y J) ^ 2 ≤
      ∑ s ∈ Sset, (∏ j : Fin r, fejerWeight J (s j)) *
        ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖ ^ 2 := by
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ 2) := convexOn_pow 2
    have h := hconv.map_sum_le (t := Sset) (w := fun s => ∏ j : Fin r, fejerWeight J (s j))
      (p := fun s => ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖)
      hw_nn hw_sum (fun s _ => norm_nonneg _)
    simpa only [locCube, hSset, smul_eq_mul] using h
  have hfac : 1 + ((J : ℝ) - 1) / (Y : ℝ) ≤ 2 := by
    have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY
    have h1 : ((J : ℝ) - 1) / (Y : ℝ) ≤ 1 := by
      rw [div_le_one hY0]
      have : (J : ℝ) ≤ Y := by exact_mod_cast hJY
      linarith
    linarith
  have hstep_sum : ∑ s ∈ Sset, (∏ j : Fin r, fejerWeight J (s j)) *
        ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖ ^ 2 ≤
      2 * ∑ s' ∈ Sset, (∏ j : Fin r, fejerWeight J (s' j)) *
        ∑ s₀ ∈ Ioo (-(J : ℤ)) J, fejerWeight J s₀ *
          ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y,
            cubeProdZ A y (@Fin.cons r (fun _ => ℤ) s₀ s')‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s' hs' => ?_
    have hvd := vdC_step_single Y J hY hJ (fun y => cubeProdZ A y s')
      (cubeProdZ_supp A Y hAsupp s')
    simp_rw [cubeProdZ_mul_conj_shift] at hvd
    have hinner_nn : 0 ≤ ∑ s₀ ∈ Ioo (-(J : ℤ)) J, fejerWeight J s₀ *
        ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y (@Fin.cons r (fun _ => ℤ) s₀ s')‖ :=
      Finset.sum_nonneg fun s₀ _ => mul_nonneg (fejerWeight_nonneg J s₀) (norm_nonneg _)
    have h2 : ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s'‖ ^ 2 ≤
        2 * ∑ s₀ ∈ Ioo (-(J : ℤ)) J, fejerWeight J s₀ *
          ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y (@Fin.cons r (fun _ => ℤ) s₀ s')‖ :=
      hvd.trans (mul_le_mul_of_nonneg_right hfac hinner_nn)
    have hmul := mul_le_mul_of_nonneg_left h2 (hw_nn s' hs')
    linarith
  have hreindex : (∑ s' ∈ Sset, (∏ j : Fin r, fejerWeight J (s' j)) *
      ∑ s₀ ∈ Ioo (-(J : ℤ)) J, fejerWeight J s₀ *
        ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y,
          cubeProdZ A y (@Fin.cons r (fun _ => ℤ) s₀ s')‖) =
      locCube (r + 1) A Y J := by
    unfold locCube
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun p => @Fin.cons r (fun _ => ℤ) p.2 p.1)
      (fun s => (Fin.tail s, s 0)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_product, hSset, Fintype.mem_piFinset] at hp ⊢
      intro i; refine Fin.cases hp.2 (fun j => hp.1 j) i
    · intro s hs
      simp only [mem_product, hSset, Fintype.mem_piFinset] at hs ⊢
      exact ⟨fun j => hs j.succ, hs 0⟩
    · intro p _; ext <;> simp
    · intro s _; funext i; refine Fin.cases rfl (fun _ => rfl) i
    · intro p _
      rw [Fin.prod_univ_succ]; simp; ring
  exact hjensen.trans (by rw [← hreindex]; exact hstep_sum)

/-- **Theorem 2c (Iterated van der Corput lift on `locCube`)**:
For any `K' ≥ 0`, `(locCube r A Y J) ^ (2 ^ K') ≤ 2 ^ (2 ^ K' - 1) * locCube (r + K') A Y J`. -/
theorem locCube_vdC_iter : ∀ (K' r Y J : ℕ) (_hY : 1 ≤ Y) (_hJ : 1 ≤ J) (_hJY : J ≤ Y)
    (A : ℤ → ℂ) (_hAsupp : ∀ y : ℤ, y ∉ Ico (0 : ℤ) Y → A y = 0),
    (locCube r A Y J) ^ (2 ^ K') ≤ (2 : ℝ) ^ (2 ^ K' - 1) * locCube (r + K') A Y J
  | 0, r, Y, J, _, _, _, A, _ => by simp
  | K' + 1, r, Y, J, hY, hJ, hJY, A, hAsupp => by
    have h1 := locCube_vdC_step r Y J hY hJ hJY A hAsupp
    have h2 := locCube_vdC_iter K' (r + 1) Y J hY hJ hJY A hAsupp
    have hexp : 2 ^ (K' + 1) = 2 * 2 ^ K' := by ring
    have hexp2 : 2 ^ K' + (2 ^ K' - 1) = 2 ^ (K' + 1) - 1 := by
      have : 1 ≤ 2 ^ K' := Nat.one_le_two_pow; omega
    have hadd : r + 1 + K' = r + (K' + 1) := by omega
    rw [hadd] at h2
    calc (locCube r A Y J) ^ (2 ^ (K' + 1))
        = ((locCube r A Y J) ^ 2) ^ (2 ^ K') := by rw [hexp, pow_mul]
      _ ≤ (2 * locCube (r + 1) A Y J) ^ (2 ^ K') :=
          pow_le_pow_left₀ (sq_nonneg _) h1 (2 ^ K')
      _ = (2 : ℝ) ^ (2 ^ K') * (locCube (r + 1) A Y J) ^ (2 ^ K') := by rw [mul_pow]
      _ ≤ (2 : ℝ) ^ (2 ^ K') * ((2 : ℝ) ^ (2 ^ K' - 1) * locCube (r + (K' + 1)) A Y J) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (2 : ℝ) ^ (2 ^ (K' + 1) - 1) * locCube (r + (K' + 1)) A Y J := by
          rw [← mul_assoc, ← pow_add, hexp2]

/-- **Theorem 2d (Full unconditional polynomial twist elimination for arbitrary degree `D₀`)**:
For any `G : ℕ → ℂ` and any `R : ℝ[X]` with `R.natDegree ≤ D₀`, setting `q = max r D₀` gives
`(locCube r (win (G · e(R)) a Y) Y J) ^ (2 ^ (q - r)) ≤ 2 ^ (2 ^ (q - r) - 1) * locCube q (win G a Y) Y J`. -/
theorem locCube_poly_twist_elim (r D₀ Y J : ℕ) (hY : 1 ≤ Y) (hJ : 1 ≤ J) (hJY : J ≤ Y)
    (G : ℕ → ℂ) (R : ℝ[X]) (hdeg : R.natDegree ≤ D₀) (a : ℕ) :
    (locCube r (win (fun x => G x * e (R.eval (x : ℝ))) a Y) Y J) ^ (2 ^ (max r D₀ - r)) ≤
      (2 : ℝ) ^ (2 ^ (max r D₀ - r) - 1) * locCube (max r D₀) (win G a Y) Y J := by
  have h1 := locCube_vdC_iter (max r D₀ - r) r Y J hY hJ hJY
    (win (fun x => G x * e (R.eval (x : ℝ))) a Y) (win_supp _ a Y)
  have hadd : r + (max r D₀ - r) = max r D₀ := Nat.add_sub_of_le (le_max_left r D₀)
  rw [hadd] at h1
  have hdeg_q : R.natDegree ≤ max r D₀ := hdeg.trans (le_max_right r D₀)
  rwa [locCube_twist_eq_of_deg_le (max r D₀) G R hdeg_q a Y J] at h1

/-! ### Theorem 3: Unconditional Short-Interval Cutoff -/

/-- **Theorem 3 (Short-interval cutoff)**: For any `1`-bounded `F`, if `a < a'` and
`a' - a ≤ X^{1 - c}`, choosing `J = 1` closes the cube box bound immediately. -/
theorem short_interval_cube_bound (r : ℕ) (F : ℕ → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1)
    (X a a' : ℕ) (c : ℝ) (hlt : a < a') (hshort : ((a' - a : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 - c)) :
    1 ≤ 1 ∧ 1 ≤ a' - a ∧
      ((a' - a : ℕ) : ℝ) ^ (2 ^ r) * locCube r (win F a (a' - a)) (a' - a) 1 ≤
        ((X : ℝ) ^ (1 - c)) ^ (2 ^ r) := by
  refine ⟨le_rfl, by omega, ?_⟩
  have hlc : locCube r (win F a (a' - a)) (a' - a) 1 ≤ 1 :=
    locCube_le_one r (win F a (a' - a)) (win_norm_le_one F hF a (a' - a)) (a' - a) 1 le_rfl
  calc ((a' - a : ℕ) : ℝ) ^ (2 ^ r) * locCube r (win F a (a' - a)) (a' - a) 1
      ≤ ((a' - a : ℕ) : ℝ) ^ (2 ^ r) * 1 :=
        mul_le_mul_of_nonneg_left hlc (by positivity)
    _ = ((a' - a : ℕ) : ℝ) ^ (2 ^ r) := mul_one _
    _ ≤ ((X : ℝ) ^ (1 - c)) ^ (2 ^ r) :=
        pow_le_pow_left₀ (by positivity) hshort (2 ^ r)

/-! ### Theorem 4: Diagonal Excision, Sharpness Falsifier & Off-Diagonal Non-Alignment -/

/-- **Theorem 4a (Diagonal bound in `CubePair`)**: The `K` diagonal terms `k₁ = k₂` contribute at
most `K^2 * (X^{1 - u / 2^r})^{2^r}` for `K ≥ X^u`, `X ≥ 1`. -/
theorem diag_pair_bound (r X K : ℕ) (u : ℝ) (hX : 1 ≤ X) (hKu : (X : ℝ) ^ u ≤ (K : ℝ))
    (F : ℕ → ℕ → ℂ) (hF : ∀ k x, ‖F k x‖ ≤ 1)
    (a a' : ℕ → ℕ) (haa : ∀ k, X ≤ a k ∧ a' k ≤ 2 * X) :
    ∑ k ∈ Ico K (2 * K),
      ((a' k - a k : ℕ) : ℝ) ^ (2 ^ r) * locCube r (win (F k) (a k) (a' k - a k)) (a' k - a k) 1 ≤
        (K : ℝ) ^ 2 * ((X : ℝ) ^ (1 - u / (2 ^ r : ℝ))) ^ (2 ^ r) := by
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX
  have hKpos : (0 : ℝ) < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hXpos u) hKu
  have hterm : ∀ k ∈ Ico K (2 * K),
      ((a' k - a k : ℕ) : ℝ) ^ (2 ^ r) * locCube r (win (F k) (a k) (a' k - a k)) (a' k - a k) 1 ≤
        (X : ℝ) ^ (2 ^ r) := by
    intro k _
    have hYle : ((a' k - a k : ℕ) : ℝ) ≤ (X : ℝ) := by
      have := haa k; exact_mod_cast (by omega : a' k - a k ≤ X)
    have hlc := locCube_le_one r (win (F k) (a k) (a' k - a k)) (win_norm_le_one (F k) (hF k) _ _)
      (a' k - a k) 1 le_rfl
    calc ((a' k - a k : ℕ) : ℝ) ^ (2 ^ r) * locCube r (win (F k) (a k) (a' k - a k)) (a' k - a k) 1
        ≤ ((a' k - a k : ℕ) : ℝ) ^ (2 ^ r) * 1 := mul_le_mul_of_nonneg_left hlc (by positivity)
      _ = ((a' k - a k : ℕ) : ℝ) ^ (2 ^ r) := mul_one _
      _ ≤ (X : ℝ) ^ (2 ^ r) := pow_le_pow_left₀ (by positivity) hYle (2 ^ r)
  have hsum : ∑ k ∈ Ico K (2 * K),
      ((a' k - a k : ℕ) : ℝ) ^ (2 ^ r) * locCube r (win (F k) (a k) (a' k - a k)) (a' k - a k) 1 ≤
      (K : ℝ) * (X : ℝ) ^ (2 ^ r) := by
    refine (Finset.sum_le_sum hterm).trans ?_
    simp [Nat.card_Ico, show 2 * K - K = K by omega]
  have hrpow : ((X : ℝ) ^ (1 - u / (2 ^ r : ℝ))) ^ (2 ^ r) = (X : ℝ) ^ (2 ^ r) * ((X : ℝ) ^ u)⁻¹ := by
    rw [← Real.rpow_natCast ((X : ℝ) ^ _), ← Real.rpow_mul hXpos.le]
    have h2r : ((2 ^ r : ℕ) : ℝ) ≠ 0 := by positivity
    have hexp : (1 - u / (2 ^ r : ℝ)) * ((2 ^ r : ℕ) : ℝ) = ((2 ^ r : ℕ) : ℝ) + (-u) := by
      push_cast; field_simp [h2r]; ring
    rw [hexp, Real.rpow_add hXpos, Real.rpow_natCast, Real.rpow_neg hXpos.le]
  rw [hrpow]
  have hKX : (K : ℝ) ≤ (K : ℝ) ^ 2 * ((X : ℝ) ^ u)⁻¹ := by
    rw [le_mul_inv_iff₀ (Real.rpow_pos_of_pos hXpos u)]
    nlinarith
  calc ∑ k ∈ Ico K (2 * K),
        ((a' k - a k : ℕ) : ℝ) ^ (2 ^ r) * locCube r (win (F k) (a k) (a' k - a k)) (a' k - a k) 1
      ≤ (K : ℝ) * (X : ℝ) ^ (2 ^ r) := hsum
    _ ≤ ((K : ℝ) ^ 2 * ((X : ℝ) ^ u)⁻¹) * (X : ℝ) ^ (2 ^ r) :=
        mul_le_mul_of_nonneg_right hKX (by positivity)
    _ = (K : ℝ) ^ 2 * ((X : ℝ) ^ (2 ^ r) * ((X : ℝ) ^ u)⁻¹) := by ring

/-- **Theorem 4b (Rule 25 Sharpness Falsifier in Lean)**:
On the diagonal `k₁ = k₂` with `R = 0`, `psi2 = 1`, and at `J = 1`, `locCube r (win 1 X X) X 1 = 1`
for every `X ≥ 1` and `r : ℕ`. Thus `c₂(u) ≤ u / 2^r` is mathematically necessary. -/
theorem diag_locCube_eq_one_at_J1 (r X : ℕ) (hX : 1 ≤ X) :
    locCube r (win (fun _ => (1 : ℂ)) X X) X 1 = 1 := by
  unfold locCube
  simp only [Nat.cast_one]
  have hpi : Fintype.piFinset (fun _ : Fin r => Ioo (-(1 : ℤ)) 1) = {fun _ => (0 : ℤ)} := by
    ext s
    simp only [Fintype.mem_piFinset, mem_Ioo, mem_singleton]
    constructor
    · intro hs; funext j; have := hs j; omega
    · rintro rfl j; norm_num
  rw [hpi, Finset.sum_singleton]
  have hw1 : (∏ _j : Fin r, fejerWeight 1 0) = 1 := by
    refine Finset.prod_eq_one fun _ _ => ?_
    unfold fejerWeight; norm_num
  rw [hw1, one_mul]
  have hcube : ∀ y ∈ Ico (0 : ℤ) X, cubeProdZ (win (fun _ => (1 : ℂ)) X X) y (fun _ : Fin r => 0) = 1 := by
    intro y hy
    simp only [mem_Ico] at hy
    unfold cubeProdZ
    refine Finset.prod_eq_one fun ω _ => ?_
    have h0 : (∑ j : Fin r, if ω j then (0 : ℤ) else 0) = 0 := by simp
    rw [h0, add_zero]
    unfold win
    rw [if_pos hy]
    unfold conjPow; split_ifs <;> simp
  rw [Finset.sum_congr rfl hcube, Finset.sum_const, Int.card_Ico, sub_zero, Int.toNat_natCast,
    nsmul_eq_mul, mul_one]
  have hX0 : (X : ℂ) ≠ 0 := by exact_mod_cast (by omega : X ≠ 0)
  rw [inv_mul_cancel₀ hX0, norm_one]

/-- **Theorem 4c (Off-diagonal non-alignment)**:
For every `b ≥ 2`, `d ≥ 1`, `K ≥ 1`, and distinct `k₁, k₂ ∈ [K, 2K)`, there is NO `m : ℕ` with
`k₂ ^ d = b ^ m * k₁ ^ d`. -/
theorem no_base_power_alignment (b d K k₁ k₂ m : ℕ) (_hb : 2 ≤ b) (hd : 1 ≤ d)
    (hk₁ : K ≤ k₁) (hk₁' : k₁ < 2 * K) (hk₂ : K ≤ k₂) (hk₂' : k₂ < 2 * K) (hne : k₁ ≠ k₂) :
    k₂ ^ d ≠ b ^ m * k₁ ^ d := by
  intro heq
  have hdvd_pow : k₁ ^ d ∣ k₂ ^ d := ⟨b ^ m, by rw [mul_comm, heq]⟩
  have hdvd : k₁ ∣ k₂ := (Nat.pow_dvd_pow_iff (by omega : d ≠ 0)).1 hdvd_pow
  rcases hdvd with ⟨t, ht⟩
  have ht0 : t ≠ 0 := by
    intro h0; subst h0; simp at ht; omega
  have ht1 : t ≠ 1 := by
    intro h1; subst h1; simp at ht; exact hne ht.symm
  have ht2 : 2 ≤ t := by omega
  have : 2 * K ≤ k₂ := by nlinarith
  omega

/-! ### Theorem 5: Unconditional Gelfond (1968) Base-`b` Fourier Decay -/

/-- Single-digit Fourier factor `Φ_{b,γ}(θ) = b⁻¹ ∑_{j<b} e((γ + θ) j)`. -/
noncomputable def gelfondPhi (b : ℕ) (γ θ : ℝ) : ℂ :=
  ((b : ℂ)⁻¹) * ∑ j ∈ range b, e ((γ + θ) * (j : ℝ))

lemma sb_div_mod (b n : ℕ) (hb : 2 ≤ b) :
    sb b ((n : ℕ) : ℤ) = n % b + sb b ((n / b : ℕ) : ℤ) := by
  unfold sb
  simp only [Int.natAbs_natCast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.digits_def' (by omega : 1 < b) hn, List.sum_cons]

/-- **Theorem 5a (Exact base-`b` product formula)**:
`b⁻ᴸ ∑_{n < b^L} e(γ s_b(n) + θ n) = ∏_{ℓ < L} Φ_{b,γ}(b^ℓ θ)`. -/
theorem gelfond_product_formula (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (L : ℕ) :
    ∀ (θ : ℝ),
      ((b : ℂ) ^ L)⁻¹ * ∑ n ∈ range (b ^ L), e (γ * (sb b (n : ℤ) : ℝ) + θ * (n : ℝ)) =
        ∏ ℓ ∈ range L, gelfondPhi b γ ((b : ℝ) ^ ℓ * θ) := by
  induction L with
  | zero => intro θ; simp [sb, e_zero]
  | succ L ih =>
    intro θ
    have hb0 : 0 < b := by omega
    have hsplit : ∑ n ∈ range (b ^ (L + 1)), e (γ * (sb b (n : ℤ) : ℝ) + θ * (n : ℝ)) =
        ∑ q ∈ range (b ^ L), ∑ j ∈ range b,
          e (γ * (sb b ((b * q + j : ℕ) : ℤ) : ℝ) + θ * ((b * q + j : ℕ) : ℝ)) := by
      rw [← Finset.sum_product']
      refine Finset.sum_nbij' (fun n => (n / b, n % b)) (fun p => b * p.1 + p.2) ?_ ?_ ?_ ?_ ?_
      · intro n hn
        simp only [mem_range, mem_product] at hn ⊢
        refine ⟨?_, Nat.mod_lt n hb0⟩
        rw [Nat.div_lt_iff_lt_mul hb0]
        simpa [pow_succ, mul_comm] using hn
      · intro p hp
        simp only [mem_range, mem_product] at hp ⊢
        have h1 : b * p.1 + p.2 < b * (p.1 + 1) := by nlinarith
        have h2 : p.1 + 1 ≤ b ^ L := hp.1
        calc b * p.1 + p.2 < b * (p.1 + 1) := h1
          _ ≤ b * b ^ L := Nat.mul_le_mul_left b h2
          _ = b ^ (L + 1) := by rw [pow_succ, mul_comm]
      · intro n _; exact Nat.div_add_mod n b
      · intro p hp
        simp only [mem_product, mem_range] at hp
        ext
        · rw [Nat.mul_add_div hb0, Nat.div_eq_of_lt hp.2, add_zero]
        · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp.2]
      · intro n _; simp only [Nat.div_add_mod]
    have hterm : ∀ q j, j < b →
        e (γ * (sb b ((b * q + j : ℕ) : ℤ) : ℝ) + θ * ((b * q + j : ℕ) : ℝ)) =
          e (γ * (sb b (q : ℤ) : ℝ) + ((b : ℝ) * θ) * (q : ℝ)) * e ((γ + θ) * (j : ℝ)) := by
      intro q j hj
      have hsb := sb_div_mod b (b * q + j) hb
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj, Nat.mul_add_div hb0, Nat.div_eq_of_lt hj, add_zero] at hsb
      rw [hsb, ← e_add]
      congr 1; push_cast; ring
    rw [hsplit]
    have hinner : ∑ q ∈ range (b ^ L), ∑ j ∈ range b,
          e (γ * (sb b ((b * q + j : ℕ) : ℤ) : ℝ) + θ * ((b * q + j : ℕ) : ℝ)) =
        (∑ q ∈ range (b ^ L), e (γ * (sb b (q : ℤ) : ℝ) + ((b : ℝ) * θ) * (q : ℝ))) *
          (∑ j ∈ range b, e ((γ + θ) * (j : ℝ))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => hterm q j (mem_range.1 hj)
    rw [hinner, pow_succ, mul_inv]
    have hre : ((b : ℂ) ^ L)⁻¹ * (b : ℂ)⁻¹ *
        ((∑ q ∈ range (b ^ L), e (γ * (sb b (q : ℤ) : ℝ) + ((b : ℝ) * θ) * (q : ℝ))) *
          (∑ j ∈ range b, e ((γ + θ) * (j : ℝ)))) =
        gelfondPhi b γ θ * (((b : ℂ) ^ L)⁻¹ *
          ∑ q ∈ range (b ^ L), e (γ * (sb b (q : ℤ) : ℝ) + ((b : ℝ) * θ) * (q : ℝ))) := by
      unfold gelfondPhi; ring
    rw [hre, ih ((b : ℝ) * θ), Finset.prod_range_succ']
    simp only [pow_zero, one_mul]
    rw [mul_comm (gelfondPhi b γ θ)]
    refine congrArg (· * gelfondPhi b γ θ) ?_
    refine Finset.prod_congr rfl fun ℓ _ => ?_
    have hexp : (b : ℝ) ^ ℓ * ((b : ℝ) * θ) = (b : ℝ) ^ (ℓ + 1) * θ := by rw [pow_succ]; ring
    rw [hexp]

lemma norm_gelfondPhi_le_one (b : ℕ) (hb : 2 ≤ b) (γ θ : ℝ) :
    ‖gelfondPhi b γ θ‖ ≤ 1 := by
  unfold gelfondPhi
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (b : ℝ)⁻¹ * ‖∑ j ∈ range b, e ((γ + θ) * (j : ℝ))‖
      ≤ (b : ℝ)⁻¹ * ∑ j ∈ range b, ‖e ((γ + θ) * (j : ℝ))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = (b : ℝ)⁻¹ * (b : ℝ) := by simp [norm_e]
    _ = 1 := inv_mul_cancel₀ hb0.ne'

lemma norm_gelfondPhi_lt_one_of_not_int (b : ℕ) (hb : 2 ≤ b) (γ θ : ℝ)
    (hni : ∀ z : ℤ, γ + θ ≠ z) : ‖gelfondPhi b γ θ‖ < 1 := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  unfold gelfondPhi
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_lt_iff₀ hb0, mul_one]
  -- Split `range b` into `{0, 1}` and the rest `Ico 2 b`; `‖1 + e(α)‖ < 2` since `e(α) ≠ 1`.
  have hsplit : ∑ j ∈ range b, e ((γ + θ) * (j : ℝ)) =
      (1 + e (γ + θ)) + ∑ j ∈ Ico 2 b, e ((γ + θ) * (j : ℝ)) := by
    have hr : range b = insert 0 (insert 1 (Ico 2 b)) := by
      ext j; simp only [mem_range, mem_insert, mem_Ico]; omega
    rw [hr, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp [e_zero, add_assoc]
  rw [hsplit]
  have h12 : ‖(1 : ℂ) + e (γ + θ)‖ < 2 := by
    have hne : e (γ + θ) ≠ 1 := fun h => by
      obtain ⟨z, hz⟩ := (e_eq_one_iff _).1 h; exact hni z hz
    have hre_lt : (e (γ + θ)).re < 1 := by
      have hre_le : (e (γ + θ)).re ≤ 1 := by
        calc (e (γ + θ)).re ≤ ‖e (γ + θ)‖ := Complex.re_le_norm _
          _ = 1 := norm_e _
      rcases lt_or_eq_of_le hre_le with hlt | heq
      · exact hlt
      · exfalso
        have him0 : (e (γ + θ)).im = 0 := by
          have hsq : (e (γ + θ)).re ^ 2 + (e (γ + θ)).im ^ 2 = 1 := by
            have := Complex.normSq_eq_norm_sq (e (γ + θ))
            rw [norm_e, one_pow, Complex.normSq_apply] at this
            nlinarith
          nlinarith
        apply hne
        exact Complex.ext heq him0
    have hsq : ‖(1 : ℂ) + e (γ + θ)‖ ^ 2 < 2 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hns : (e (γ + θ)).re ^ 2 + (e (γ + θ)).im ^ 2 = 1 := by
        have := Complex.normSq_eq_norm_sq (e (γ + θ))
        rw [norm_e, one_pow, Complex.normSq_apply] at this
        nlinarith
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
      nlinarith
    nlinarith [norm_nonneg ((1 : ℂ) + e (γ + θ))]
  have hrest : ‖∑ j ∈ Ico 2 b, e ((γ + θ) * (j : ℝ))‖ ≤ ((b - 2 : ℕ) : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_e, Nat.card_Ico]
  have hb2 : (2 : ℝ) + ((b - 2 : ℕ) : ℝ) = (b : ℝ) := by
    have : 2 + (b - 2) = b := by omega
    exact_mod_cast this
  calc ‖(1 + e (γ + θ)) + ∑ j ∈ Ico 2 b, e ((γ + θ) * (j : ℝ))‖
      ≤ ‖(1 : ℂ) + e (γ + θ)‖ + ‖∑ j ∈ Ico 2 b, e ((γ + θ) * (j : ℝ))‖ := norm_add_le _ _
    _ < 2 + ((b - 2 : ℕ) : ℝ) := by linarith
    _ = (b : ℝ) := hb2

/-- **Theorem 5b (Gelfond two-step spectral contraction)**:
For `b ≥ 2` and `(b - 1)γ ∉ ℤ`, there exists `ρ < 1` (`0 < ρ`) such that
`‖gelfondPhi b γ θ * gelfondPhi b γ (b * θ)‖ ≤ ρ` for ALL `θ : ℝ`. -/
theorem gelfond_two_step_contraction (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ θ : ℝ, ‖gelfondPhi b γ θ * gelfondPhi b γ ((b : ℝ) * θ)‖ ≤ ρ := by
  let f : ℝ → ℝ := fun θ => ‖gelfondPhi b γ θ * gelfondPhi b γ ((b : ℝ) * θ)‖
  have hcont : Continuous f := by
    have hphi : Continuous (fun θ : ℝ => gelfondPhi b γ θ) := by
      unfold gelfondPhi e; fun_prop
    exact (hphi.mul (hphi.comp (continuous_const.mul continuous_id))).norm
  obtain ⟨θ₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 (by norm_num : (0 : ℝ) ≤ 1))
    hcont.continuousOn
  have hlt1 : f θ₀ < 1 := by
    dsimp only [f]
    rw [norm_mul]
    by_cases h1 : ∃ z₁ : ℤ, γ + θ₀ = z₁
    · rcases h1 with ⟨z₁, hz₁⟩
      have h2 : ∀ z₂ : ℤ, γ + (b : ℝ) * θ₀ ≠ z₂ := by
        intro z₂ hz₂
        apply hγ ((b : ℤ) * z₁ - z₂)
        have hcast : (((b : ℤ) * z₁ - z₂ : ℤ) : ℝ) = (b : ℝ) * (z₁ : ℝ) - (z₂ : ℝ) := by
          push_cast; rfl
        rw [hcast]; nlinarith
      calc ‖gelfondPhi b γ θ₀‖ * ‖gelfondPhi b γ ((b : ℝ) * θ₀)‖
          ≤ 1 * ‖gelfondPhi b γ ((b : ℝ) * θ₀)‖ :=
            mul_le_mul_of_nonneg_right (norm_gelfondPhi_le_one b hb γ θ₀) (norm_nonneg _)
        _ = ‖gelfondPhi b γ ((b : ℝ) * θ₀)‖ := one_mul _
        _ < 1 := norm_gelfondPhi_lt_one_of_not_int b hb γ _ h2
    · push_neg at h1
      calc ‖gelfondPhi b γ θ₀‖ * ‖gelfondPhi b γ ((b : ℝ) * θ₀)‖
          ≤ ‖gelfondPhi b γ θ₀‖ * 1 :=
            mul_le_mul_of_nonneg_left (norm_gelfondPhi_le_one b hb γ _) (norm_nonneg _)
        _ = ‖gelfondPhi b γ θ₀‖ := mul_one _
        _ < 1 := norm_gelfondPhi_lt_one_of_not_int b hb γ θ₀ h1
  -- Periodicity: `f(θ + z) = f(θ)` for all `z : ℤ`
  have hper : ∀ (θ : ℝ) (z : ℤ), f (θ + z) = f θ := by
    intro θ z
    have hphi_per : ∀ (t : ℝ) (m : ℤ), gelfondPhi b γ (t + m) = gelfondPhi b γ t := by
      intro t m
      unfold gelfondPhi
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have : (γ + (t + (m : ℝ))) * (j : ℝ) = (γ + t) * (j : ℝ) + ((m * (j : ℤ) : ℤ) : ℝ) := by
        push_cast; ring
      rw [this, e_add, e_int, mul_one]
    dsimp only [f]
    have hmul : (b : ℝ) * (θ + (z : ℝ)) = (b : ℝ) * θ + (((b : ℤ) * z : ℤ) : ℝ) := by
      push_cast; ring
    rw [hphi_per θ z, hmul, hphi_per ((b : ℝ) * θ) ((b : ℤ) * z)]
  refine ⟨max (f θ₀) (1 / 2), lt_of_lt_of_le (by norm_num) (le_max_right _ _),
    max_lt hlt1 (by norm_num), fun θ => ?_⟩
  let t := Int.fract θ
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg θ, (Int.fract_lt_one θ).le⟩
  have hft : f θ = f t := by
    have hθ : θ = t + (⌊θ⌋ : ℤ) := by dsimp only [t]; linarith [Int.fract_add_floor θ]
    rw [hθ, hper]
  change f θ ≤ _
  rw [hft]
  exact (hmax ht_mem).trans (le_max_left _ _)

/-- **Theorem 5c (Gelfond 1968 uniform base-`b` Fourier decay)**:
For every `b ≥ 2` and `γ` with `(b - 1)γ ∉ ℤ`, there exist `η₀ > 0` and `C > 0` such that
for ALL `L : ℕ` and ALL `θ : ℝ`,
`‖b⁻ᴸ ∑_{n < b^L} e(γ s_b(n) + θ n)‖ ≤ C * ((b ^ L : ℕ) : ℝ) ^ (-η₀)`. -/
theorem gelfond_fourier_decay (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (θ : ℝ),
      ‖((b : ℂ) ^ L)⁻¹ * ∑ n ∈ range (b ^ L), e (γ * (sb b (n : ℤ) : ℝ) + θ * (n : ℝ))‖ ≤
        C * ((b ^ L : ℕ) : ℝ) ^ (-η₀) := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := gelfond_two_step_contraction b hb γ hγ
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hlogρ : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  let η₀ : ℝ := -Real.log ρ / (2 * Real.log (b : ℝ))
  have hη₀ : 0 < η₀ := div_pos (neg_pos.2 hlogρ) (by positivity)
  refine ⟨η₀, hη₀, ρ⁻¹, inv_pos.2 hρ0, fun L θ => ?_⟩
  rw [gelfond_product_formula b hb γ L θ]
  -- Bound `‖∏_{ℓ < L} Φ(b^ℓ θ)‖ ≤ ρ ^ (L / 2)` by induction on `L` in steps of 2
  have hprod_le : ∀ (m : ℕ) (α : ℝ),
      ‖∏ ℓ ∈ range m, gelfondPhi b γ ((b : ℝ) ^ ℓ * α)‖ ≤ ρ ^ (m / 2) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro α
      match m with
      | 0 => simp
      | 1 =>
        simp only [Finset.prod_range_one, pow_zero, one_mul, Nat.reduceDiv]
        exact norm_gelfondPhi_le_one b hb γ α
      | m + 2 =>
        have hsplit : (∏ ℓ ∈ range (m + 2), gelfondPhi b γ ((b : ℝ) ^ ℓ * α)) =
            (gelfondPhi b γ α * gelfondPhi b γ ((b : ℝ) * α)) *
              ∏ ℓ ∈ range m, gelfondPhi b γ ((b : ℝ) ^ ℓ * ((b : ℝ) ^ 2 * α)) := by
          rw [Finset.prod_range_succ', Finset.prod_range_succ']
          simp only [pow_zero, one_mul, zero_add, pow_one]
          have htail : (∏ ℓ ∈ range m, gelfondPhi b γ ((b : ℝ) ^ (ℓ + 1 + 1) * α)) =
              ∏ ℓ ∈ range m, gelfondPhi b γ ((b : ℝ) ^ ℓ * ((b : ℝ) ^ 2 * α)) := by
            refine Finset.prod_congr rfl fun ℓ _ => ?_
            congr 1; ring
          rw [htail]; ring
        rw [hsplit, norm_mul]
        have hih := ih m (by omega) ((b : ℝ) ^ 2 * α)
        have hdiv : (m + 2) / 2 = m / 2 + 1 := by omega
        rw [hdiv, pow_succ ρ, mul_comm (ρ ^ (m / 2))]
        exact mul_le_mul (hρ α) hih (norm_nonneg _) hρ0.le
  have hstep := hprod_le L θ
  -- Show `ρ ^ (L / 2) ≤ ρ⁻¹ * (b ^ L) ^ (-η₀)`
  have hbL_pos : (0 : ℝ) < ((b ^ L : ℕ) : ℝ) := by positivity
  have hrpow_eq : ((b ^ L : ℕ) : ℝ) ^ (-η₀) = Real.exp ((L : ℝ) * (Real.log ρ / 2)) := by
    rw [Real.rpow_def_of_pos hbL_pos]
    congr 1
    push_cast
    rw [Real.log_pow]
    dsimp only [η₀]
    field_simp [hlogb.ne']
  have hrho_pow : ρ ^ (L / 2) = Real.exp (((L / 2 : ℕ) : ℝ) * Real.log ρ) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hρ0, mul_comm]
  have hrho_inv : ρ⁻¹ = Real.exp (-Real.log ρ) := by
    rw [Real.exp_neg, Real.exp_log hρ0]
  have hineq : ρ ^ (L / 2) ≤ ρ⁻¹ * ((b ^ L : ℕ) : ℝ) ^ (-η₀) := by
    rw [hrho_pow, hrho_inv, hrpow_eq, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have hL2 : (L : ℝ) / 2 - 1 ≤ ((L / 2 : ℕ) : ℝ) := by
      have h1 : L ≤ 2 * (L / 2) + 1 := by omega
      have h2 : (L : ℝ) ≤ 2 * ((L / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
      linarith
    nlinarith
  exact hstep.trans hineq

/-- **Theorem 5d (Rule 25 Falsifier for `(b - 1)γ ∈ ℤ`)**:
When `(b - 1)γ = z ∈ ℤ`, at `θ = -γ` the two-step factor has norm `1` (no decay). -/
theorem gelfond_no_decay_of_int (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (z : ℤ)
    (hz : ((b : ℝ) - 1) * γ = z) :
    ‖gelfondPhi b γ (-γ) * gelfondPhi b γ ((b : ℝ) * (-γ))‖ = 1 := by
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have h1 : gelfondPhi b γ (-γ) = 1 := by
    unfold gelfondPhi
    simp [add_neg_cancel, e_zero, inv_mul_cancel₀ hb0]
  have h2 : gelfondPhi b γ ((b : ℝ) * (-γ)) = 1 := by
    unfold gelfondPhi
    have harg : ∀ j : ℕ, e ((γ + (b : ℝ) * -γ) * (j : ℝ)) = 1 := by
      intro j
      have : (γ + (b : ℝ) * -γ) * (j : ℝ) = (((-z) * (j : ℤ) : ℤ) : ℝ) := by
        have h1 : γ + (b : ℝ) * -γ = -(((b : ℝ) - 1) * γ) := by ring
        rw [h1, hz]; push_cast; ring
      rw [this, e_int]
    rw [Finset.sum_congr rfl fun j _ => harg j]
    simp [inv_mul_cancel₀ hb0]
  rw [h1, h2, mul_one, norm_one]

/-! ### Theorem 6 (ONE MORE STEP): Unconditional Carry-Free `q`-Cube Truncation -/

/-- Exact base-`b` digit-sum splitting at `b ^ λ`:
`s_b(n) = s_b(n % b^λ) + s_b(n / b^λ)` for all `b ≥ 2`, `λ`, `n : ℕ`. -/
theorem sb_split_pow (b : ℕ) (hb : 2 ≤ b) :
    ∀ (lam n : ℕ), sb b (n : ℤ) = sb b ((n % b ^ lam : ℕ) : ℤ) + sb b ((n / b ^ lam : ℕ) : ℤ)
  | 0, n => by simp [sb]
  | lam + 1, n => by
    have hb0 : 0 < b := by omega
    have h1 := sb_div_mod b n hb
    have h2 := sb_split_pow b hb lam (n / b)
    have h3 := sb_div_mod b (n % b ^ (lam + 1)) hb
    have hmod_mod : (n % b ^ (lam + 1)) % b = n % b := by
      rw [pow_succ, mul_comm, Nat.mod_mul_right_mod]
    have hmod_div : (n % b ^ (lam + 1)) / b = (n / b) % b ^ lam := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    have hdiv_div : (n / b) / b ^ lam = n / b ^ (lam + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    rw [h1, h2, h3, hmod_mod, hmod_div, hdiv_div]
    omega

/-- **Theorem 6 (Unconditional carry-free `q`-cube truncation)**:
For `q ≥ 1`, `b ≥ 2`, `λ : ℕ`, `s : Fin q → ℤ`, and any `n : ℕ` with
`shiftLow s ≤ (n % b^λ : ℤ)` and `(n % b^λ : ℤ) + shiftHigh s < (b^λ : ℤ)` (no carry across `b^λ`),
the high digits `s_b(n / b^λ)` cancel identically in `cubeProdZ`:
`cubeProdZ (fun u => e(γ s_b(u))) n s = cubeProdZ (fun u => e(γ s_b(u.toNat % b^λ))) n s`. -/
theorem cubeProdZ_sb_trunc_eq_of_no_carry (q b lam : ℕ) (hq : 1 ≤ q) (hb : 2 ≤ b) (γ : ℝ)
    (s : Fin q → ℤ) (n : ℕ)
    (hlo : shiftLow s ≤ (n % b ^ lam : ℤ))
    (hhi : (n % b ^ lam : ℤ) + shiftHigh s < (b ^ lam : ℤ)) :
    cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) (n : ℤ) s =
      cubeProdZ (fun u : ℤ => e (γ * (sb b ((u.toNat % b ^ lam : ℕ) : ℤ) : ℝ))) (n : ℤ) s := by
  have hMpos : 0 < b ^ lam := pow_pos (by omega) lam
  set q₀ : ℕ := n / b ^ lam with hq₀
  have hvertex : ∀ ω : Fin q → Bool,
      let v : ℤ := (n : ℤ) + ∑ j : Fin q, if ω j then s j else 0
      0 ≤ v ∧ v.toNat / b ^ lam = q₀ := by
    intro ω
    have hb_s := shift_bounds s ω
    have hv_nn : 0 ≤ (n : ℤ) + ∑ j : Fin q, if ω j then s j else 0 := by
      have hmod_le : (n % b ^ lam : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.mod_le n (b ^ lam)
      linarith
    refine ⟨hv_nn, ?_⟩
    set r₀ : ℤ := (n % b ^ lam : ℤ) + ∑ j : Fin q, if ω j then s j else 0
    have hr₀_nn : 0 ≤ r₀ := by linarith
    have hr₀_lt : r₀ < (b ^ lam : ℤ) := by linarith
    have hdecomp : ((n : ℤ) + ∑ j : Fin q, if ω j then s j else 0).toNat =
        b ^ lam * q₀ + r₀.toNat := by
      have hZ : ((n : ℤ) + ∑ j : Fin q, if ω j then s j else 0) =
          (b ^ lam : ℤ) * (q₀ : ℤ) + r₀ := by
        have hdm : (b ^ lam : ℤ) * (q₀ : ℤ) + (n % b ^ lam : ℤ) = (n : ℤ) := by
          dsimp only [q₀]; exact_mod_cast Nat.div_add_mod n (b ^ lam)
        dsimp only [r₀]; linarith
      have hZ' : (((n : ℤ) + ∑ j : Fin q, if ω j then s j else 0).toNat : ℤ) =
          ((b ^ lam * q₀ + r₀.toNat : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg hv_nn, hZ]
        push_cast; rw [Int.toNat_of_nonneg hr₀_nn]
      exact_mod_cast hZ'
    have hr₀_nat_lt : r₀.toNat < b ^ lam := by
      have hcast : (r₀.toNat : ℤ) = r₀ := Int.toNat_of_nonneg hr₀_nn
      exact_mod_cast (by linarith : (r₀.toNat : ℤ) < (b ^ lam : ℤ))
    rw [hdecomp, Nat.mul_add_div hMpos, Nat.div_eq_of_lt hr₀_nat_lt, add_zero]
  -- Factor out `e(γ * sb b q₀)` from every vertex; product of `(-1)^|ω|` is `0` since `q ≥ 1`.
  have hfactor : cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) (n : ℤ) s =
      (∏ ω : Fin q → Bool, conjPow (cubeWeight ω) (e (γ * (sb b (q₀ : ℤ) : ℝ)))) *
        cubeProdZ (fun u : ℤ => e (γ * (sb b ((u.toNat % b ^ lam : ℕ) : ℤ) : ℝ))) (n : ℤ) s := by
    unfold cubeProdZ
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ω _ => ?_
    obtain ⟨hv_nn, hv_div⟩ := hvertex ω
    set v : ℤ := (n : ℤ) + ∑ j : Fin q, if ω j then s j else 0
    have hv_eq : v = (v.toNat : ℤ) := (Int.toNat_of_nonneg hv_nn).symm
    have hsb := sb_split_pow b hb lam v.toNat
    rw [hv_div] at hsb
    rw [← conjPow_mul]
    congr 1
    rw [hv_eq]
    dsimp only
    rw [Int.toNat_natCast, hsb, ← e_add]
    congr 1; push_cast; ring
  -- Show `∏ ω, conjPow (cubeWeight ω) z = 1` for any unit-modulus `z = e(t)` when `q ≥ 1`.
  have hcancel : (∏ ω : Fin q → Bool, conjPow (cubeWeight ω) (e (γ * (sb b (q₀ : ℤ) : ℝ)))) = 1 := by
    match q, hq with
    | q' + 1, _ =>
      rw [bool_univ_split q', Finset.prod_union (bool_cons_disjoint q' _ _),
        Finset.prod_map, Finset.prod_map, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun ω' _ => ?_
      rw [cubeWeight_cons_false, cubeWeight_cons_true, conjPow_e, conjPow_e, ← e_add, pow_succ]
      have : (-1 : ℝ) ^ cubeWeight ω' * (γ * (sb b (q₀ : ℤ) : ℝ)) +
          (-1 : ℝ) ^ cubeWeight ω' * -1 * (γ * (sb b (q₀ : ℤ) : ℝ)) = 0 := by ring
      rw [this, e_zero]
  rw [hfactor, hcancel, one_mul]

/-! ### Theorem 7: Reduction of `CubeBoxInput` to Twist-Free, Long-Interval, Off-Diagonal `PureDigitCubeInput` -/

/-- Twist-free (`R = 0`), long-interval (`Y > X^{1 - c}`), single-dilate pure digit cube bound
(Paper 4 Appendix G, single dilate). -/
def PureSingleCube (b : ℕ) (P : ℤ[X]) (γ : ℝ) (q : ℕ) (u₀ c₁ : ℝ) : Prop :=
  ∃ C₁ : ℝ, ∃ X₁ : ℕ, ∀ X : ℕ, X₁ ≤ X → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (X : ℝ) ^ u₀ →
    ∀ a a' : ℕ, X ≤ a → a < a' → a' ≤ 2 * X → (X : ℝ) ^ (1 - c₁) < ((a' - a : ℕ) : ℝ) →
      ∃ J : ℕ, 1 ≤ J ∧ J ≤ a' - a ∧
        locCube q (win (fun x => e (γ * (sb b (P.eval ((k * x : ℕ) : ℤ)) : ℝ))) a (a' - a))
          (a' - a) J ≤ C₁ * (X : ℝ) ^ (-c₁)

/-- Twist-free (`R = 0`), long-interval, off-diagonal (`k₁ ≠ k₂`, so `k₂^d ≠ b^m k₁^d` by
`no_base_power_alignment`) pair pure digit cube bound (Paper 4 Appendix G, pair dilates). -/
def PurePairCube (b : ℕ) (P : ℤ[X]) (γ : ℝ) (q : ℕ) (u c₂ : ℝ) : Prop :=
  ∃ C₂ : ℝ, ∃ X₂ : ℕ, ∀ X : ℕ, X₂ ≤ X → ∀ K : ℕ, (X : ℝ) ^ u ≤ K → K ≤ X →
    ∀ a a' : ℕ → ℕ → ℕ, (∀ k₁ k₂, X ≤ a k₁ k₂ ∧ a' k₁ k₂ ≤ 2 * X) →
      ∃ J : ℕ → ℕ → ℕ, (∀ k₁ k₂, a k₁ k₂ < a' k₁ k₂ → 1 ≤ J k₁ k₂ ∧ J k₁ k₂ ≤ a' k₁ k₂ - a k₁ k₂) ∧
        ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ (Ico K (2 * K)).filter (fun k₂ => k₂ ≠ k₁),
          (if (X : ℝ) ^ (1 - c₂) < ((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℝ) then
            locCube q (win (fun x => e (γ * (sb b (P.eval ((k₁ * x : ℕ) : ℤ)) : ℝ) -
                γ * (sb b (P.eval ((k₂ * x : ℕ) : ℤ)) : ℝ)))
              (a k₁ k₂) (a' k₁ k₂ - a k₁ k₂)) (a' k₁ k₂ - a k₁ k₂) (J k₁ k₂)
          else 0)
          ≤ C₂ * (K : ℝ) ^ 2 * (X : ℝ) ^ (-c₂)

/-- **Exact irreducible Paper 4 Appendix G input (`PureDigitCubeInput`)**:
twist-free (`R = 0`), long-interval, off-diagonal (`k₁ ≠ k₂`), uniform-in-`P` power-saving bound
for `q`-dimensional Fejér cubes of the pure digit phases `e(γ s_b(P(kx)))` and
`e(γ s_b(P(k₁x)) - γ s_b(P(k₂x)))`. -/
def PureDigitCubeInput : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ d : ℕ, 1 ≤ d → ∀ γ : ℝ, (∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) →
  ∀ q : ℕ, 2 ≤ q →
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ → ℝ, (∀ u, 0 < u → 0 < c₂ u) ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
        PureSingleCube b P γ q u₀ c₁ ∧ ∀ u : ℝ, 0 < u → PurePairCube b P γ q u (c₂ u)

/-- Helper: `0 ≤ x` and `x ^ m ≤ C * y` with `m ≥ 1` gives `x ≤ max 1 C * y ^ (1 / m)`. -/
lemma le_of_pow_le_rpow (m : ℕ) (hm : 1 ≤ m) (x C y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ^ m ≤ C * y) : x ≤ max 1 C * y ^ ((m : ℝ)⁻¹) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (1 : ℝ) ≤ max 1 C := le_max_left _ _
  have hCm : C ≤ (max 1 C) ^ m := by
    calc C ≤ max 1 C := le_max_right _ _
      _ = (max 1 C) ^ 1 := (pow_one _).symm
      _ ≤ (max 1 C) ^ m := pow_le_pow_right₀ h1 hm
  have hrhs_nn : 0 ≤ max 1 C * y ^ ((m : ℝ)⁻¹) := mul_nonneg (by linarith) (Real.rpow_nonneg hy _)
  refine (pow_le_pow_iff_left₀ hx hrhs_nn (by omega : m ≠ 0)).1 ?_
  rw [mul_pow, ← Real.rpow_natCast (y ^ _), ← Real.rpow_mul hy, inv_mul_cancel₀ hm0.ne', Real.rpow_one]
  exact h.trans (mul_le_mul_of_nonneg_right hCm hy)

/-- **Theorem 7 (`cubeBox_of_pureDigitCube`)**:
Unconditionally proves `CubeBoxInput` from `PureDigitCubeInput`, eliminating:
- all polynomial twists `R` of arbitrary degree `≤ D₀` (via Theorem 2),
- all short intervals `Y ≤ X^{1 - c}` (via Theorem 3), and
- all diagonal pairs `k₁ = k₂` (via Theorem 4). -/
theorem cubeBox_of_pureDigitCube (hPure : PureDigitCubeInput) : CubeBoxInput := by
  intro b hb d hd γ hγ D₀ r hr
  set q := max r D₀ with hq_def
  have hq2 : 2 ≤ q := le_trans hr (le_max_left r D₀)
  obtain ⟨u₀, hu₀, c₁', hc₁', c₂', hc₂', hP⟩ := hPure b hb d hd γ hγ q hq2
  set m : ℕ := 2 ^ (q - r) with hm_def
  have hm1 : 1 ≤ m := Nat.one_le_two_pow
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have h2rpos : (0 : ℝ) < (2 ^ r : ℕ) := by positivity
  -- Effective exponents after vdC lift (factor `1/m`), `2^r`-th root (`1/2^r`), and diagonal cap (`u/2^r`)
  let c₁ : ℝ := min c₁' (c₁' / ((m : ℝ) * (2 ^ r : ℝ)))
  have hc₁_pos : 0 < c₁ := lt_min hc₁' (div_pos hc₁' (by positivity))
  let c₂ : ℝ → ℝ := fun u => min (u / (2 ^ r : ℝ)) (min (c₂' u) (c₂' u / ((m : ℝ) * (2 ^ r : ℝ))))
  have hc₂_pos : ∀ u, 0 < u → 0 < c₂ u := fun u hu =>
    lt_min (div_pos hu (by positivity))
      (lt_min (hc₂' u hu) (div_pos (hc₂' u hu) (by positivity)))
  refine ⟨u₀, hu₀, c₁, hc₁_pos, c₂, hc₂_pos, fun P hPd hPl => ?_⟩
  obtain ⟨hPS, hPP⟩ := hP P hPd hPl
  constructor
  · -- Part 1: `CubeSingle`
    obtain ⟨C₁, X₁, hC₁⟩ := hPS
    set C_eff : ℝ := max 1 (max 1 ((2 : ℝ) ^ (m - 1) * C₁))
    refine ⟨C_eff, max X₁ 1, fun X hX k hk hku a a' ha hlt ha' R hR => ?_⟩
    have hX1 : 1 ≤ X := le_trans (le_max_right X₁ 1) hX
    have hXpos : (0 : ℝ) < X := by exact_mod_cast hX1
    have hXge1 : (1 : ℝ) ≤ X := by exact_mod_cast hX1
    by_cases hshort : ((a' - a : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 - c₁')
    · -- Short interval: choose `J = 1`
      have hsh := short_interval_cube_bound r (psi1 b P γ k R)
        (fun x => by unfold psi1; exact (norm_e _).le) X a a' c₁' hlt hshort
      refine ⟨1, hsh.1, hsh.2.1, hsh.2.2.trans ?_⟩
      have hexp : 1 - c₁' ≤ 1 - c₁ := by linarith [min_le_left c₁' (c₁' / ((m : ℝ) * (2 ^ r : ℝ)))]
      have hpow : ((X : ℝ) ^ (1 - c₁')) ^ (2 ^ r) ≤ ((X : ℝ) ^ (1 - c₁)) ^ (2 ^ r) :=
        pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hXge1 hexp) (2 ^ r)
      calc ((X : ℝ) ^ (1 - c₁')) ^ (2 ^ r) = 1 * ((X : ℝ) ^ (1 - c₁')) ^ (2 ^ r) := (one_mul _).symm
        _ ≤ C_eff * ((X : ℝ) ^ (1 - c₁)) ^ (2 ^ r) :=
            mul_le_mul (le_max_left _ _) hpow (by positivity) (le_trans zero_le_one (le_max_left _ _))
    · -- Long interval: eliminate `R` via Theorem 2d and apply `PureSingleCube`
      push_neg at hshort
      obtain ⟨J, hJ1, hJY, hbd⟩ := hC₁ X (le_trans (le_max_left X₁ 1) hX) k hk hku a a' ha hlt ha' hshort
      refine ⟨J, hJ1, hJY, ?_⟩
      have hpsi1_eq : psi1 b P γ k R =
          fun x => e (γ * (sb b (P.eval ((k * x : ℕ) : ℤ)) : ℝ)) * e (R.eval (x : ℝ)) := by
        funext x; unfold psi1; exact e_add _ _
      rw [hpsi1_eq]
      have helim := locCube_poly_twist_elim r D₀ (a' - a) J (by omega) hJ1 hJY
        (fun x => e (γ * (sb b (P.eval ((k * x : ℕ) : ℤ)) : ℝ))) R hR a
      have hcomb : (locCube r (win (fun x => e (γ * (sb b (P.eval ((k * x : ℕ) : ℤ)) : ℝ)) *
            e (R.eval (x : ℝ))) a (a' - a)) (a' - a) J) ^ m ≤
          ((2 : ℝ) ^ (m - 1) * C₁) * (X : ℝ) ^ (-c₁') := by
        calc _ ≤ (2 : ℝ) ^ (m - 1) * locCube q
              (win (fun x => e (γ * (sb b (P.eval ((k * x : ℕ) : ℤ)) : ℝ))) a (a' - a)) (a' - a) J := helim
          _ ≤ (2 : ℝ) ^ (m - 1) * (C₁ * (X : ℝ) ^ (-c₁')) :=
              mul_le_mul_of_nonneg_left hbd (by positivity)
          _ = ((2 : ℝ) ^ (m - 1) * C₁) * (X : ℝ) ^ (-c₁') := by ring
      have hlc_bd := le_of_pow_le_rpow m hm1 _ ((2 : ℝ) ^ (m - 1) * C₁) ((X : ℝ) ^ (-c₁'))
        (locCube_nonneg _ _ _ _) (Real.rpow_nonneg hXpos.le _) hcomb
      have hYleX : ((a' - a : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : a' - a ≤ X)
      have hpow_comb : (X : ℝ) ^ (2 ^ r) * ((X : ℝ) ^ (-c₁')) ^ ((m : ℝ)⁻¹) ≤
          ((X : ℝ) ^ (1 - c₁)) ^ (2 ^ r) := by
        rw [← Real.rpow_mul hXpos.le, ← Real.rpow_natCast (X : ℝ), ← Real.rpow_add hXpos,
          ← Real.rpow_natCast ((X : ℝ) ^ (1 - c₁)), ← Real.rpow_mul hXpos.le]
        apply Real.rpow_le_rpow_of_exponent_le hXge1
        have hc1_le : c₁ ≤ c₁' / ((m : ℝ) * (2 ^ r : ℝ)) := min_le_right _ _
        have hmul_le : c₁ * ((2 ^ r : ℕ) : ℝ) ≤ c₁' * (m : ℝ)⁻¹ := by
          have h1 := mul_le_mul_of_nonneg_right hc1_le h2rpos.le
          have h2 : c₁' / ((m : ℝ) * (2 ^ r : ℝ)) * ((2 ^ r : ℕ) : ℝ) = c₁' * (m : ℝ)⁻¹ := by
            push_cast; field_simp [hmpos.ne', h2rpos.ne']
          linarith
        linarith
      calc ((a' - a : ℕ) : ℝ) ^ (2 ^ r) *
            locCube r (win (fun x => e (γ * (sb b (P.eval ((k * x : ℕ) : ℤ)) : ℝ)) *
              e (R.eval (x : ℝ))) a (a' - a)) (a' - a) J
          ≤ (X : ℝ) ^ (2 ^ r) * (max 1 ((2 : ℝ) ^ (m - 1) * C₁) * ((X : ℝ) ^ (-c₁')) ^ ((m : ℝ)⁻¹)) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hYleX (2 ^ r)) hlc_bd
              (locCube_nonneg _ _ _ _) (by positivity)
        _ = max 1 ((2 : ℝ) ^ (m - 1) * C₁) * ((X : ℝ) ^ (2 ^ r) * ((X : ℝ) ^ (-c₁')) ^ ((m : ℝ)⁻¹)) := by ring
        _ ≤ C_eff * ((X : ℝ) ^ (1 - c₁)) ^ (2 ^ r) :=
            mul_le_mul (le_max_right _ _) hpow_comb (by positivity)
              (le_trans zero_le_one (le_max_left _ _))
  · -- Part 2: `CubePair`
    intro u hu
    obtain ⟨C₂, X₂, hC₂⟩ := hPP u hu
    set C_off : ℝ := max 1 ((2 : ℝ) ^ (m - 1) * max C₂ 0)
    set C_tot : ℝ := 2 + C_off
    refine ⟨C_tot, max X₂ 1, fun X hX K hKu hKX a a' haa R hR => ?_⟩
    have hX1 : 1 ≤ X := le_trans (le_max_right X₂ 1) hX
    have hXpos : (0 : ℝ) < X := by exact_mod_cast hX1
    have hXge1 : (1 : ℝ) ≤ X := by exact_mod_cast hX1
    have hKpos : (0 : ℝ) < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hXpos u) hKu
    obtain ⟨J_pure, hJp_valid, hJp_bd⟩ := hC₂ X (le_trans (le_max_left X₂ 1) hX) K hKu hKX a a' haa
    -- Choose `J k₁ k₂ = 1` on diagonal or short intervals, and `J_pure k₁ k₂` on long off-diagonal
    let J : ℕ → ℕ → ℕ := fun k₁ k₂ =>
      if k₁ = k₂ ∨ ((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 - c₂' u) then 1 else J_pure k₁ k₂
    refine ⟨J, ?_, ?_⟩
    · intro k₁ k₂ hlt
      dsimp only [J]; split_ifs
      · exact ⟨le_rfl, by omega⟩
      · exact hJp_valid k₁ k₂ hlt
    · -- Split the double sum into (i) diagonal `k₁ = k₂`, (ii) short off-diagonal, (iii) long off-diagonal
      set term : ℕ → ℕ → ℝ := fun k₁ k₂ =>
        ((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℝ) ^ (2 ^ r) *
          locCube r (win (psi2 b P γ k₁ k₂ (R k₁ k₂)) (a k₁ k₂) (a' k₁ k₂ - a k₁ k₂))
            (a' k₁ k₂ - a k₁ k₂) (J k₁ k₂) with hterm_def
      have hsplit_diag : ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ Ico K (2 * K), term k₁ k₂ =
          (∑ k ∈ Ico K (2 * K), term k k) +
          ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ (Ico K (2 * K)).filter (fun k₂ => k₂ ≠ k₁), term k₁ k₂ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
        have hpart := (Finset.sum_filter_add_sum_filter_not (Ico K (2 * K))
          (fun k₂ => k₂ = k₁) (fun k₂ => term k₁ k₂)).symm
        rw [hpart]
        have hsing : (Ico K (2 * K)).filter (fun k₂ => k₂ = k₁) = {k₁} := by
          ext k₂; simp only [mem_filter, mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hk₁, h⟩⟩
        rw [hsing, Finset.sum_singleton]
      rw [hsplit_diag]
      -- (i) Diagonal bound `≤ K^2 * (X^{1 - c₂ u})^{2^r}`
      have hdiag_le : ∑ k ∈ Ico K (2 * K), term k k ≤
          (K : ℝ) ^ 2 * ((X : ℝ) ^ (1 - c₂ u)) ^ (2 ^ r) := by
        have hJdiag : ∀ k, J k k = 1 := fun k => by dsimp only [J]; rw [if_pos (Or.inl rfl)]
        have heq : ∑ k ∈ Ico K (2 * K), term k k =
            ∑ k ∈ Ico K (2 * K), ((a' k k - a k k : ℕ) : ℝ) ^ (2 ^ r) *
              locCube r (win (psi2 b P γ k k (R k k)) (a k k) (a' k k - a k k))
                (a' k k - a k k) 1 := by
          refine Finset.sum_congr rfl fun k _ => by simp only [hterm_def, hJdiag]
        rw [heq]
        have hd1 := diag_pair_bound r X K u hX1 hKu
          (fun k => psi2 b P γ k k (R k k)) (fun k x => by unfold psi2; exact (norm_e _).le)
          (fun k => a k k) (fun k => a' k k) (fun k => haa k k)
        refine hd1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have hexp : 1 - u / (2 ^ r : ℝ) ≤ 1 - c₂ u := by linarith [min_le_left (u / (2 ^ r : ℝ)) (min (c₂' u) (c₂' u / ((m : ℝ) * (2 ^ r : ℝ))))]
        exact pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hXge1 hexp) (2 ^ r)
      -- (ii) + (iii) Off-diagonal split into short + long
      set L_ind : ℕ → ℕ → Prop := fun k₁ k₂ => (X : ℝ) ^ (1 - c₂' u) < ((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℝ)
      have hlong_short : ∀ k₁ ∈ Ico K (2 * K), ∀ k₂ ∈ (Ico K (2 * K)).filter (fun k₂ => k₂ ≠ k₁),
          term k₁ k₂ ≤
            ((X : ℝ) ^ (1 - c₂ u)) ^ (2 ^ r) +
            (if L_ind k₁ k₂ then
              (X : ℝ) ^ (2 ^ r) *
                locCube r (win (psi2 b P γ k₁ k₂ (R k₁ k₂)) (a k₁ k₂) (a' k₁ k₂ - a k₁ k₂))
                  (a' k₁ k₂ - a k₁ k₂) (J_pure k₁ k₂)
            else 0) := by
        intro k₁ _ k₂ hk₂
        simp only [mem_filter] at hk₂
        by_cases hL : L_ind k₁ k₂
        · rw [if_pos hL]
          have hJeq : J k₁ k₂ = J_pure k₁ k₂ := by
            dsimp only [J]; rw [if_neg]; push_neg; exact ⟨hk₂.2.symm, hL⟩
          have hYleX : ((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℝ) ≤ (X : ℝ) := by
            have := haa k₁ k₂; exact_mod_cast (by omega : a' k₁ k₂ - a k₁ k₂ ≤ X)
          have h1 : term k₁ k₂ ≤ (X : ℝ) ^ (2 ^ r) *
              locCube r (win (psi2 b P γ k₁ k₂ (R k₁ k₂)) (a k₁ k₂) (a' k₁ k₂ - a k₁ k₂))
                (a' k₁ k₂ - a k₁ k₂) (J_pure k₁ k₂) := by
            rw [hterm_def]; dsimp only; rw [hJeq]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hYleX (2 ^ r))
              (locCube_nonneg _ _ _ _)
          linarith [pow_nonneg (Real.rpow_nonneg hXpos.le (1 - c₂ u)) (2 ^ r)]
        · rw [if_neg hL, add_zero]
          have hsh : ((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 - c₂' u) := not_lt.1 hL
          have hJeq : J k₁ k₂ = 1 := by dsimp only [J]; rw [if_pos (Or.inr hsh)]
          rw [hterm_def]; dsimp only; rw [hJeq]
          have hlc := locCube_le_one r _
            (win_norm_le_one (psi2 b P γ k₁ k₂ (R k₁ k₂)) (fun x => by unfold psi2; exact (norm_e _).le)
              (a k₁ k₂) (a' k₁ k₂ - a k₁ k₂))
            (a' k₁ k₂ - a k₁ k₂) 1 le_rfl
          have hexp : 1 - c₂' u ≤ 1 - c₂ u := by
            have h1 := min_le_right (u / (2 ^ r : ℝ)) (min (c₂' u) (c₂' u / ((m : ℝ) * (2 ^ r : ℝ))))
            have h2 := min_le_left (c₂' u) (c₂' u / ((m : ℝ) * (2 ^ r : ℝ)))
            linarith
          calc ((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℝ) ^ (2 ^ r) * locCube r _ _ 1
              ≤ ((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℝ) ^ (2 ^ r) * 1 :=
                mul_le_mul_of_nonneg_left hlc (by positivity)
            _ = ((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℝ) ^ (2 ^ r) := mul_one _
            _ ≤ ((X : ℝ) ^ (1 - c₂' u)) ^ (2 ^ r) := pow_le_pow_left₀ (by positivity) hsh (2 ^ r)
            _ ≤ ((X : ℝ) ^ (1 - c₂ u)) ^ (2 ^ r) :=
                pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hXge1 hexp) (2 ^ r)
      -- Sum short bound: at most `K^2 * (X^{1 - c₂ u})^{2^r}`
      -- Sum long bound: use Jensen on `x ↦ x^m` + Theorem 2d (`locCube_poly_twist_elim`) + `hJp_bd`
      set S_off : Finset (ℕ × ℕ) :=
        ((Ico K (2 * K)) ×ˢ (Ico K (2 * K))).filter (fun p => p.2 ≠ p.1) with hS_off
      have hS_off_card : (S_off.card : ℝ) ≤ (K : ℝ) ^ 2 := by
        have h1 : S_off.card ≤ ((Ico K (2 * K)) ×ˢ (Ico K (2 * K))).card := Finset.card_filter_le _ _
        have h2 : (((Ico K (2 * K)) ×ˢ (Ico K (2 * K))).card : ℝ) = (K : ℝ) ^ 2 := by
          rw [Finset.card_product, Nat.card_Ico, show 2 * K - K = K by omega]; push_cast; ring
        exact (Nat.cast_le.2 h1).trans h2.le
      set Lval : ℕ → ℕ → ℝ := fun k₁ k₂ =>
        if L_ind k₁ k₂ then
          locCube r (win (psi2 b P γ k₁ k₂ (R k₁ k₂)) (a k₁ k₂) (a' k₁ k₂ - a k₁ k₂))
            (a' k₁ k₂ - a k₁ k₂) (J_pure k₁ k₂)
        else 0 with hLval
      have hLval_nn : ∀ p ∈ S_off, 0 ≤ Lval p.1 p.2 := fun p _ => by
        dsimp only [Lval]; split_ifs; exact locCube_nonneg _ _ _ _; exact le_rfl
      have hLval_pow : ∑ p ∈ S_off, (Lval p.1 p.2) ^ m ≤
          ((2 : ℝ) ^ (m - 1) * max C₂ 0) * (K : ℝ) ^ 2 * (X : ℝ) ^ (-c₂' u) := by
        have hpw : ∀ p ∈ S_off, (Lval p.1 p.2) ^ m ≤
            (2 : ℝ) ^ (m - 1) * (if L_ind p.1 p.2 then
              locCube q (win (fun x => e (γ * (sb b (P.eval ((p.1 * x : ℕ) : ℤ)) : ℝ) -
                  γ * (sb b (P.eval ((p.2 * x : ℕ) : ℤ)) : ℝ)))
                (a p.1 p.2) (a' p.1 p.2 - a p.1 p.2)) (a' p.1 p.2 - a p.1 p.2) (J_pure p.1 p.2)
            else 0) := by
          intro p _
          dsimp only [Lval]
          split_ifs with hL
          · have hlt : a p.1 p.2 < a' p.1 p.2 := by
              have hpos : (0 : ℝ) < ((a' p.1 p.2 - a p.1 p.2 : ℕ) : ℝ) :=
                lt_of_le_of_lt (Real.rpow_nonneg hXpos.le _) hL
              have : 0 < a' p.1 p.2 - a p.1 p.2 := by exact_mod_cast hpos
              omega
            obtain ⟨hJ1, hJY⟩ := hJp_valid p.1 p.2 hlt
            have hpsi2_eq : psi2 b P γ p.1 p.2 (R p.1 p.2) =
                fun x => e (γ * (sb b (P.eval ((p.1 * x : ℕ) : ℤ)) : ℝ) -
                  γ * (sb b (P.eval ((p.2 * x : ℕ) : ℤ)) : ℝ)) * e ((R p.1 p.2).eval (x : ℝ)) := by
              funext x; unfold psi2; exact e_add _ _
            rw [hpsi2_eq]
            exact locCube_poly_twist_elim r D₀ (a' p.1 p.2 - a p.1 p.2) (J_pure p.1 p.2)
              (by omega) hJ1 hJY _ (R p.1 p.2) (hR p.1 p.2) (a p.1 p.2)
          · simp [zero_pow (by omega : m ≠ 0)]
        have hsum_eq : ∑ p ∈ S_off, (if L_ind p.1 p.2 then
              locCube q (win (fun x => e (γ * (sb b (P.eval ((p.1 * x : ℕ) : ℤ)) : ℝ) -
                  γ * (sb b (P.eval ((p.2 * x : ℕ) : ℤ)) : ℝ)))
                (a p.1 p.2) (a' p.1 p.2 - a p.1 p.2)) (a' p.1 p.2 - a p.1 p.2) (J_pure p.1 p.2)
            else 0) =
            ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ (Ico K (2 * K)).filter (fun k₂ => k₂ ≠ k₁),
              (if L_ind k₁ k₂ then
                locCube q (win (fun x => e (γ * (sb b (P.eval ((k₁ * x : ℕ) : ℤ)) : ℝ) -
                    γ * (sb b (P.eval ((k₂ * x : ℕ) : ℤ)) : ℝ)))
                  (a k₁ k₂) (a' k₁ k₂ - a k₁ k₂)) (a' k₁ k₂ - a k₁ k₂) (J_pure k₁ k₂)
              else 0) := by
          rw [hS_off, Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun k₁ _ => by rw [Finset.sum_filter]
        calc ∑ p ∈ S_off, (Lval p.1 p.2) ^ m
            ≤ ∑ p ∈ S_off, (2 : ℝ) ^ (m - 1) * (if L_ind p.1 p.2 then _ else 0) :=
              Finset.sum_le_sum hpw
          _ = (2 : ℝ) ^ (m - 1) * ∑ p ∈ S_off, (if L_ind p.1 p.2 then _ else 0) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (2 : ℝ) ^ (m - 1) * (C₂ * (K : ℝ) ^ 2 * (X : ℝ) ^ (-c₂' u)) := by
              rw [hsum_eq]; exact mul_le_mul_of_nonneg_left hJp_bd (by positivity)
          _ ≤ ((2 : ℝ) ^ (m - 1) * max C₂ 0) * (K : ℝ) ^ 2 * (X : ℝ) ^ (-c₂' u) := by
              have : C₂ ≤ max C₂ 0 := le_max_left _ _
              have hnn : 0 ≤ (2 : ℝ) ^ (m - 1) * (K : ℝ) ^ 2 * (X : ℝ) ^ (-c₂' u) := by positivity
              nlinarith
      -- Power mean: `(∑_{S_off} Lval)^m ≤ S_off.card^(m-1) * ∑ Lval^m ≤ (K^2)^(m-1) * ...`
      have hLsum_le : ∑ p ∈ S_off, Lval p.1 p.2 ≤ C_off * (K : ℝ) ^ 2 * ((X : ℝ) ^ (-c₂' u)) ^ ((m : ℝ)⁻¹) := by
        have hpm := pow_sum_le_card_mul_sum_pow (s := S_off) (f := fun p => Lval p.1 p.2) hLval_nn (m - 1)
        rw [Nat.sub_add_cancel hm1] at hpm
        have hcard_pow : (S_off.card : ℝ) ^ (m - 1) ≤ ((K : ℝ) ^ 2) ^ (m - 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hS_off_card (m - 1)
        have hpow_tot : (∑ p ∈ S_off, Lval p.1 p.2) ^ m ≤
            ((2 : ℝ) ^ (m - 1) * max C₂ 0) * (((K : ℝ) ^ 2) ^ m * (X : ℝ) ^ (-c₂' u)) := by
          have hKm : ((K : ℝ) ^ 2) ^ (m - 1) * (K : ℝ) ^ 2 = ((K : ℝ) ^ 2) ^ m := by
            rw [← pow_succ, Nat.sub_add_cancel hm1]
          calc (∑ p ∈ S_off, Lval p.1 p.2) ^ m
              ≤ (S_off.card : ℝ) ^ (m - 1) * ∑ p ∈ S_off, (Lval p.1 p.2) ^ m := hpm
            _ ≤ ((K : ℝ) ^ 2) ^ (m - 1) * (((2 : ℝ) ^ (m - 1) * max C₂ 0) * (K : ℝ) ^ 2 * (X : ℝ) ^ (-c₂' u)) :=
                mul_le_mul hcard_pow hLval_pow (Finset.sum_nonneg fun p hp => pow_nonneg (hLval_nn p hp) m) (by positivity)
            _ = ((2 : ℝ) ^ (m - 1) * max C₂ 0) * ((((K : ℝ) ^ 2) ^ (m - 1) * (K : ℝ) ^ 2) * (X : ℝ) ^ (-c₂' u)) := by ring
            _ = ((2 : ℝ) ^ (m - 1) * max C₂ 0) * (((K : ℝ) ^ 2) ^ m * (X : ℝ) ^ (-c₂' u)) := by rw [hKm]
        have hroot := le_of_pow_le_rpow m hm1 _ ((2 : ℝ) ^ (m - 1) * max C₂ 0)
          (((K : ℝ) ^ 2) ^ m * (X : ℝ) ^ (-c₂' u))
          (Finset.sum_nonneg hLval_nn) (by positivity) hpow_tot
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ((K : ℝ) ^ 2),
          ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hmpos.ne', Real.rpow_one] at hroot
        linarith
      -- Assemble all three pieces
      have hoff_sum : ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ (Ico K (2 * K)).filter (fun k₂ => k₂ ≠ k₁), term k₁ k₂ ≤
          (1 + C_off) * (K : ℝ) ^ 2 * ((X : ℝ) ^ (1 - c₂ u)) ^ (2 ^ r) := by
        have h1 : ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ (Ico K (2 * K)).filter (fun k₂ => k₂ ≠ k₁), term k₁ k₂ ≤
            (∑ p ∈ S_off, ((X : ℝ) ^ (1 - c₂ u)) ^ (2 ^ r)) +
            (X : ℝ) ^ (2 ^ r) * ∑ p ∈ S_off, Lval p.1 p.2 := by
          have hrew : ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ (Ico K (2 * K)).filter (fun k₂ => k₂ ≠ k₁), term k₁ k₂ =
              ∑ p ∈ S_off, term p.1 p.2 := by
            rw [hS_off, Finset.sum_filter, Finset.sum_product]
            refine Finset.sum_congr rfl fun k₁ _ => by rw [Finset.sum_filter]
          rw [hrew, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun p hp => ?_
          rw [hS_off, mem_filter, mem_product] at hp
          have hls := hlong_short p.1 hp.1.1 p.2 (mem_filter.2 ⟨hp.1.2, hp.2⟩)
          have hlveq : (X : ℝ) ^ (2 ^ r) * Lval p.1 p.2 =
              if L_ind p.1 p.2 then (X : ℝ) ^ (2 ^ r) *
                locCube r (win (psi2 b P γ p.1 p.2 (R p.1 p.2)) (a p.1 p.2) (a' p.1 p.2 - a p.1 p.2))
                  (a' p.1 p.2 - a p.1 p.2) (J_pure p.1 p.2)
              else 0 := by dsimp only [Lval]; split_ifs <;> ring
          linarith
        have hshort_tot : ∑ _p ∈ S_off, ((X : ℝ) ^ (1 - c₂ u)) ^ (2 ^ r) ≤
            (K : ℝ) ^ 2 * ((X : ℝ) ^ (1 - c₂ u)) ^ (2 ^ r) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hS_off_card (by positivity)
        have hpow_comb : (X : ℝ) ^ (2 ^ r) * ((X : ℝ) ^ (-c₂' u)) ^ ((m : ℝ)⁻¹) ≤
            ((X : ℝ) ^ (1 - c₂ u)) ^ (2 ^ r) := by
          rw [← Real.rpow_mul hXpos.le, ← Real.rpow_natCast (X : ℝ), ← Real.rpow_add hXpos,
            ← Real.rpow_natCast ((X : ℝ) ^ (1 - c₂ u)), ← Real.rpow_mul hXpos.le]
          apply Real.rpow_le_rpow_of_exponent_le hXge1
          have hc2_le : c₂ u ≤ c₂' u / ((m : ℝ) * (2 ^ r : ℝ)) :=
            (min_le_right _ _).trans (min_le_right _ _)
          have hmul_le : c₂ u * ((2 ^ r : ℕ) : ℝ) ≤ c₂' u * (m : ℝ)⁻¹ := by
            have ha := mul_le_mul_of_nonneg_right hc2_le h2rpos.le
            have hb : c₂' u / ((m : ℝ) * (2 ^ r : ℝ)) * ((2 ^ r : ℕ) : ℝ) = c₂' u * (m : ℝ)⁻¹ := by
              push_cast; field_simp [hmpos.ne', h2rpos.ne']
            linarith
          linarith
        have hlong_tot : (X : ℝ) ^ (2 ^ r) * ∑ p ∈ S_off, Lval p.1 p.2 ≤
            C_off * (K : ℝ) ^ 2 * ((X : ℝ) ^ (1 - c₂ u)) ^ (2 ^ r) := by
          calc (X : ℝ) ^ (2 ^ r) * ∑ p ∈ S_off, Lval p.1 p.2
              ≤ (X : ℝ) ^ (2 ^ r) * (C_off * (K : ℝ) ^ 2 * ((X : ℝ) ^ (-c₂' u)) ^ ((m : ℝ)⁻¹)) :=
                mul_le_mul_of_nonneg_left hLsum_le (by positivity)
            _ = C_off * (K : ℝ) ^ 2 * ((X : ℝ) ^ (2 ^ r) * ((X : ℝ) ^ (-c₂' u)) ^ ((m : ℝ)⁻¹)) := by ring
            _ ≤ C_off * (K : ℝ) ^ 2 * ((X : ℝ) ^ (1 - c₂ u)) ^ (2 ^ r) :=
                mul_le_mul_of_nonneg_left hpow_comb (by positivity)
        linarith
      calc (∑ k ∈ Ico K (2 * K), term k k) +
            ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ (Ico K (2 * K)).filter (fun k₂ => k₂ ≠ k₁), term k₁ k₂
          ≤ (K : ℝ) ^ 2 * ((X : ℝ) ^ (1 - c₂ u)) ^ (2 ^ r) +
            (1 + C_off) * (K : ℝ) ^ 2 * ((X : ℝ) ^ (1 - c₂ u)) ^ (2 ^ r) := add_le_add hdiag_le hoff_sum
        _ = C_tot * (K : ℝ) ^ 2 * ((X : ℝ) ^ (1 - c₂ u)) ^ (2 ^ r) := by dsimp only [C_tot]; ring

end H4P.HL.UR.DC.CubeBox

#print axioms H4P.HL.UR.DC.CubeBox.cubeProdZ_win_eq_zero_of_outside
#print axioms H4P.HL.UR.DC.CubeBox.cubeProdZ_win_eq_of_inside
#print axioms H4P.HL.UR.DC.CubeBox.locCube_twist_eq_of_deg_le
#print axioms H4P.HL.UR.DC.CubeBox.locCube_vdC_step
#print axioms H4P.HL.UR.DC.CubeBox.locCube_vdC_iter
#print axioms H4P.HL.UR.DC.CubeBox.locCube_poly_twist_elim
#print axioms H4P.HL.UR.DC.CubeBox.short_interval_cube_bound
#print axioms H4P.HL.UR.DC.CubeBox.diag_pair_bound
#print axioms H4P.HL.UR.DC.CubeBox.diag_locCube_eq_one_at_J1
#print axioms H4P.HL.UR.DC.CubeBox.no_base_power_alignment
#print axioms H4P.HL.UR.DC.CubeBox.gelfond_product_formula
#print axioms H4P.HL.UR.DC.CubeBox.gelfond_two_step_contraction
#print axioms H4P.HL.UR.DC.CubeBox.gelfond_fourier_decay
#print axioms H4P.HL.UR.DC.CubeBox.gelfond_no_decay_of_int
#print axioms H4P.HL.UR.DC.CubeBox.sb_split_pow
#print axioms H4P.HL.UR.DC.CubeBox.cubeProdZ_sb_trunc_eq_of_no_carry
#print axioms H4P.HL.UR.DC.CubeBox.cubeBox_of_pureDigitCube
