import DigitSums.H4P.HL.E.T12_UrOfDual

/-!
# H4P_UrU2 — Unconditional `U^2` Fourier–Parseval bound and `r = 2` Gowers uniformity

Paper: `H4-final-v7.5.tex`, Section 4 (`thm:ur-uniform` at `r = 2`, and the `U^2` Fourier
characterization).

This module proves **unconditionally** (standard Lean 4 axioms only, zero `sorry`):
1. **Discrete Fourier transform on `ℤ/Mℤ`** (`dft`), additive character laws (`e_add`,
   `e_neg`, `e_int`, `e_zmod_add`), and exact orthogonality (`sum_e_zmod_eq_ite`).
2. **Exact Plancherel identity (`sum_dft_sq_eq_card_mul_sum_sq`)**:
   `∑ ξ : ZMod M, ‖dft M F ξ‖ ^ 2 = M * ∑ x : ZMod M, ‖F x‖ ^ 2`.
3. **Exact `U^2` Parseval identity (`gowersPow_two_eq_dft_fourth`)**:
   `gowersPow 2 M F = (M : ℝ)⁻¹ ^ 4 * ∑ ξ : ZMod M, ‖dft M F ξ‖ ^ 4`.
4. **`L^∞`–`L^2` Gowers `U^2` bound (`gowersPow_two_le_of_dft_bound`)**:
   if `‖dft M F ξ‖ ≤ B` for all `ξ : ZMod M`, then
   `gowersPow 2 M F ≤ (M : ℝ)⁻¹ ^ 3 * B ^ 2 * ∑ x : ZMod M, ‖F x‖ ^ 2`.
5. **Complete `r = 2` Gowers `U^2` uniformity from linear-phase exponential sum bounds
   (`gowersPow_two_Fur_of_expSum_bound`)**: combining (4) at `M₀ = 4N`, the exact rescaling
   identity `HL2a.gowersPow_rescale_Fur`, and `T12.log_pow_mul_rpow_le` yields
   `gowersPow 2 M (fun x => Fur f₀ b P γ R a a' x.val) ≤ C * (N / M)^3 * N^(-c₀)` for all
   `M ≥ 4N`, `I = [a, a') ⊆ [N, 2N)`, `f₀ ∈ {1, Λ, 1_P, μ, λ}`, and `deg R ≤ D₀`.
-/

open Finset BigOperators Polynomial

namespace H4P.HL.UR

open H4P.SpecHL H4P.HL2a H4P.HL.E.T12

/-! ### Additive character `e(t) = exp(2πit)` on `ℝ` and `ZMod M` -/

lemma e_zero : e 0 = 1 := by
  unfold e; simp

lemma e_add (t u : ℝ) : e (t + u) = e t * e u := by
  unfold e
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma e_sub (t u : ℝ) : e (t - u) = e t * e (-u) := by
  rw [sub_eq_add_neg, e_add]

lemma e_neg (t : ℝ) : e (-t) = starRingEnd ℂ (e t) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  have h : 2 * ↑Real.pi * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma e_nat (k : ℕ) : e (k : ℝ) = 1 := by
  simpa using e_int (k : ℤ)

lemma e_add_int (t : ℝ) (k : ℤ) : e (t + (k : ℝ)) = e t := by
  rw [e_add, e_int, mul_one]

lemma e_zmod_val_eq_add_mul (M : ℕ) [NeZero M] (a b : ZMod M) :
    ∃ k : ℤ, ((a + b).val : ℝ) = (a.val : ℝ) + (b.val : ℝ) - (k : ℝ) * (M : ℝ) := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hdiv : (a.val + b.val) % M + M * ((a.val + b.val) / M) = a.val + b.val :=
    Nat.mod_add_div (a.val + b.val) M
  refine ⟨((a.val + b.val) / M : ℕ), ?_⟩
  rw [ZMod.val_add]
  have hR : (((a.val + b.val) % M : ℕ) : ℝ) + (M : ℝ) * (((a.val + b.val) / M : ℕ) : ℝ) =
      (a.val : ℝ) + (b.val : ℝ) := by exact_mod_cast hdiv
  simp only [Int.cast_natCast]
  linarith

/-- Additive character `χ_M(x, ξ) = e(x.val · ξ.val / M)` on `ZMod M`. -/
noncomputable def eZ (M : ℕ) (x ξ : ZMod M) : ℂ :=
  e (((x.val : ℝ) * (ξ.val : ℝ)) / (M : ℝ))

lemma eZ_zero_left (M : ℕ) (ξ : ZMod M) : eZ M 0 ξ = 1 := by
  unfold eZ; simp [e_zero]

lemma eZ_zero_right (M : ℕ) (x : ZMod M) : eZ M x 0 = 1 := by
  unfold eZ; simp [e_zero]

lemma eZ_add_left (M : ℕ) [NeZero M] (a b ξ : ZMod M) :
    eZ M (a + b) ξ = eZ M a ξ * eZ M b ξ := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  obtain ⟨k, hk⟩ := e_zmod_val_eq_add_mul M a b
  unfold eZ
  rw [hk]
  have hsplit : (((a.val : ℝ) + (b.val : ℝ) - (k : ℝ) * (M : ℝ)) * (ξ.val : ℝ)) / (M : ℝ) =
      ((a.val : ℝ) * (ξ.val : ℝ)) / (M : ℝ) + ((b.val : ℝ) * (ξ.val : ℝ)) / (M : ℝ) +
      ((-(k * (ξ.val : ℤ)) : ℤ) : ℝ) := by
    push_cast; field_simp [hM]; ring
  rw [hsplit, e_add_int, e_add]

lemma eZ_add_right (M : ℕ) [NeZero M] (x ξ₁ ξ₂ : ZMod M) :
    eZ M x (ξ₁ + ξ₂) = eZ M x ξ₁ * eZ M x ξ₂ := by
  have hcomm : ∀ a b : ZMod M, eZ M a b = eZ M b a := fun a b => by
    unfold eZ; rw [mul_comm]
  rw [hcomm x, eZ_add_left, hcomm ξ₁, hcomm ξ₂]

lemma eZ_neg_left (M : ℕ) [NeZero M] (a ξ : ZMod M) :
    eZ M (-a) ξ = starRingEnd ℂ (eZ M a ξ) := by
  have h1 : eZ M (-a) ξ * eZ M a ξ = 1 := by
    rw [← eZ_add_left, neg_add_cancel, eZ_zero_left]
  have h2 : starRingEnd ℂ (eZ M a ξ) * eZ M a ξ = 1 := by
    unfold eZ
    rw [← e_neg, ← e_add, neg_add_cancel, e_zero]
  have hne : eZ M a ξ ≠ 0 := by unfold eZ e; exact Complex.exp_ne_zero _
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

lemma eZ_sub_left (M : ℕ) [NeZero M] (a b ξ : ZMod M) :
    eZ M (a - b) ξ = eZ M a ξ * starRingEnd ℂ (eZ M b ξ) := by
  rw [sub_eq_add_neg, eZ_add_left, eZ_neg_left]

lemma eZ_eq_pow (M : ℕ) [NeZero M] (x ξ : ZMod M) :
    eZ M x ξ = (e ((x.val : ℝ) / (M : ℝ))) ^ ξ.val := by
  unfold eZ e
  rw [← Complex.exp_natCast_mul]
  congr 1; push_cast; ring

/-- Exact orthogonality of additive characters on `ZMod M`. -/
theorem sum_eZ_eq_ite (M : ℕ) [NeZero M] (x : ZMod M) :
    ∑ ξ : ZMod M, eZ M x ξ = if x = 0 then (M : ℂ) else 0 := by
  have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hMR : (0 : ℝ) < M := by exact_mod_cast hMpos
  by_cases hx : x = 0
  · subst hx
    simp only [eZ_zero_left, ↓reduceIte, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one]
  · simp only [hx, ↓reduceIte]
    set z : ℂ := e ((x.val : ℝ) / (M : ℝ)) with hzdef
    have hz_ne_one : z ≠ 1 := by
      intro h1
      rw [hzdef, e, Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have h2piI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : ((x.val : ℝ) / (M : ℝ) : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ h2piI
        calc 2 * ↑Real.pi * Complex.I * ((x.val : ℝ) / (M : ℝ) : ℂ)
            = 2 * ↑Real.pi * Complex.I * ↑((x.val : ℝ) / (M : ℝ)) := by push_cast; rfl
          _ = ↑n * (2 * ↑Real.pi * Complex.I) := hn
          _ = 2 * ↑Real.pi * Complex.I * ↑n := by ring
      have hR : (x.val : ℝ) / (M : ℝ) = (n : ℝ) := by exact_mod_cast hdiv
      have hxpos : 0 < x.val := by
        by_contra h0
        have : x.val = 0 := by omega
        apply hx
        exact (ZMod.val_eq_zero x).1 this
      have hxlt : x.val < M := ZMod.val_lt x
      have hlt1 : (x.val : ℝ) / (M : ℝ) < 1 := (div_lt_one hMR).2 (by exact_mod_cast hxlt)
      have hgt0 : 0 < (x.val : ℝ) / (M : ℝ) := div_pos (by exact_mod_cast hxpos) hMR
      have hn0 : (0 : ℤ) < n := by exact_mod_cast (hR ▸ hgt0)
      have hn1 : n < (1 : ℤ) := by exact_mod_cast (hR ▸ hlt1)
      omega
    have hzM : z ^ M = 1 := by
      rw [hzdef, e, ← Complex.exp_natCast_mul]
      have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
      have h : (M : ℂ) * (2 * ↑Real.pi * Complex.I * (((x.val : ℝ) / (M : ℝ) : ℝ) : ℂ)) =
          (x.val : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        push_cast; field_simp [hMC]
      rw [h]
      exact Complex.exp_nat_mul_two_pi_mul_I x.val
    have hreindex : ∑ ξ : ZMod M, eZ M x ξ = ∑ k ∈ range M, z ^ k := by
      simp_rw [eZ_eq_pow]
      refine Finset.sum_nbij' (fun ξ => ξ.val) (fun k => (k : ZMod M)) ?_ ?_ ?_ ?_ ?_
      · intro ξ _; exact Finset.mem_range.2 (ZMod.val_lt ξ)
      · intro k _; exact Finset.mem_univ _
      · intro ξ _; exact ZMod.natCast_zmod_val ξ
      · intro k hk; exact ZMod.val_natCast_of_lt (Finset.mem_range.1 hk)
      · intro ξ _; rfl
    rw [hreindex, geom_sum_eq hz_ne_one, hzM, sub_self, zero_div]

/-! ### Discrete Fourier transform, Plancherel, and `U^2` Parseval -/

/-- Discrete Fourier transform on `ℤ/Mℤ`: `F̂(ξ) = ∑_{x ∈ ℤ/Mℤ} F(x) e(-xξ/M)`. -/
noncomputable def dft (M : ℕ) [NeZero M] (F : ZMod M → ℂ) (ξ : ZMod M) : ℂ :=
  ∑ x : ZMod M, F x * starRingEnd ℂ (eZ M x ξ)

lemma conj_dft (M : ℕ) [NeZero M] (F : ZMod M → ℂ) (ξ : ZMod M) :
    starRingEnd ℂ (dft M F ξ) = ∑ x : ZMod M, starRingEnd ℂ (F x) * eZ M x ξ := by
  unfold dft
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => by simp [map_mul]

/-- **Exact Plancherel identity on `ℤ/Mℤ`**:
`∑ ξ, ‖F̂(ξ)‖^2 = M · ∑ x, ‖F(x)‖^2`. -/
theorem sum_dft_sq_eq_card_mul_sum_sq (M : ℕ) [NeZero M] (F : ZMod M → ℂ) :
    ∑ ξ : ZMod M, ‖dft M F ξ‖ ^ 2 = (M : ℝ) * ∑ x : ZMod M, ‖F x‖ ^ 2 := by
  have hC : (∑ ξ : ZMod M, dft M F ξ * starRingEnd ℂ (dft M F ξ)) =
      (M : ℂ) * ∑ x : ZMod M, F x * starRingEnd ℂ (F x) := by
    have hexp : ∀ ξ : ZMod M, dft M F ξ * starRingEnd ℂ (dft M F ξ) =
        ∑ x : ZMod M, ∑ y : ZMod M, F x * starRingEnd ℂ (F y) * eZ M (y - x) ξ := by
      intro ξ
      rw [conj_dft, dft, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [eZ_sub_left]; ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    trans (∑ x : ZMod M, ∑ y : ZMod M,
        F x * starRingEnd ℂ (F y) * ∑ ξ : ZMod M, eZ M (y - x) ξ)
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    · simp_rw [sum_eZ_eq_ite]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hinner : (∑ y : ZMod M, F x * starRingEnd ℂ (F y) * if y - x = 0 then (M : ℂ) else 0) =
          F x * starRingEnd ℂ (F x) * (M : ℂ) := by
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hy
          have hne : y - x ≠ 0 := sub_ne_zero.2 hy
          simp [hne]
        · intro hx; exact (hx (Finset.mem_univ x)).elim
      rw [hinner]; ring
  have hlhs : ((∑ ξ : ZMod M, ‖dft M F ξ‖ ^ 2 : ℝ) : ℂ) =
      ∑ ξ : ZMod M, dft M F ξ * starRingEnd ℂ (dft M F ξ) := by
    push_cast
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have hrhs : (((M : ℝ) * ∑ x : ZMod M, ‖F x‖ ^ 2 : ℝ) : ℂ) =
      (M : ℂ) * ∑ x : ZMod M, F x * starRingEnd ℂ (F x) := by
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have heq : ((∑ ξ : ZMod M, ‖dft M F ξ‖ ^ 2 : ℝ) : ℂ) =
      (((M : ℝ) * ∑ x : ZMod M, ‖F x‖ ^ 2 : ℝ) : ℂ) := hlhs.trans (hC.trans hrhs.symm)
  exact_mod_cast heq

/-- Expanding the `2`-dimensional cube product explicitly in terms of `x, h 0, h 1`. -/
lemma cubeProd_two (M : ℕ) (F : ZMod M → ℂ) (x : ZMod M) (h : Fin 2 → ZMod M) :
    (∏ ω : Fin 2 → Bool, conjPow (cubeWeight ω) (F (x + dotZ ω h))) =
      F x * starRingEnd ℂ (F (x + h 0)) * starRingEnd ℂ (F (x + h 1)) * F (x + h 0 + h 1) := by
  let ω00 : Fin 2 → Bool := fun _ => false
  let ω10 : Fin 2 → Bool := ![true, false]
  let ω01 : Fin 2 → Bool := ![false, true]
  let ω11 : Fin 2 → Bool := fun _ => true
  have huniv : (Finset.univ : Finset (Fin 2 → Bool)) = {ω00, ω10, ω01, ω11} := by
    ext ω
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    cases h0 : ω 0 <;> cases h1 : ω 1
    · left; funext i; fin_cases i <;> simp [ω00, h0, h1]
    · right; right; left; funext i; fin_cases i <;> simp [ω01, h0, h1]
    · right; left; funext i; fin_cases i <;> simp [ω10, h0, h1]
    · right; right; right; funext i; fin_cases i <;> simp [ω11, h0, h1]
  have hne01 : ω00 ≠ ω10 := fun hc => by have := congr_fun hc 0; simp [ω00, ω10] at this
  have hne02 : ω00 ≠ ω01 := fun hc => by have := congr_fun hc 1; simp [ω00, ω01] at this
  have hne03 : ω00 ≠ ω11 := fun hc => by have := congr_fun hc 0; simp [ω00, ω11] at this
  have hne12 : ω10 ≠ ω01 := fun hc => by have := congr_fun hc 0; simp [ω10, ω01] at this
  have hne13 : ω10 ≠ ω11 := fun hc => by have := congr_fun hc 1; simp [ω10, ω11] at this
  have hne23 : ω01 ≠ ω11 := fun hc => by have := congr_fun hc 0; simp [ω01, ω11] at this
  rw [huniv, Finset.prod_insert (by simp [hne01, hne02, hne03]),
    Finset.prod_insert (by simp [hne12, hne13]),
    Finset.prod_insert (by simp [hne23]), Finset.prod_singleton]
  have hw00 : cubeWeight ω00 = 0 := by decide
  have hw10 : cubeWeight ω10 = 1 := by decide
  have hw01 : cubeWeight ω01 = 1 := by decide
  have hw11 : cubeWeight ω11 = 2 := by decide
  have hd00 : dotZ ω00 h = 0 := by simp [dotZ, ω00]
  have hd10 : dotZ ω10 h = h 0 := by simp [dotZ, ω10, Fin.sum_univ_two]
  have hd01 : dotZ ω01 h = h 1 := by simp [dotZ, ω01, Fin.sum_univ_two]
  have hd11 : dotZ ω11 h = h 0 + h 1 := by simp [dotZ, ω11, Fin.sum_univ_two]
  rw [hw00, hw10, hw01, hw11, hd00, hd10, hd01, hd11]
  unfold conjPow
  simp only [Even.zero, Nat.not_even_one, even_two, ↓reduceIte, add_zero, add_assoc]
  ring

/-- **Exact `U^2` Parseval identity on `ℤ/Mℤ`**:
`gowersPow 2 M F = (M : ℝ)^(-4) · ∑ ξ : ZMod M, ‖dft M F ξ‖ ^ 4`. -/
theorem gowersPow_two_eq_dft_fourth (M : ℕ) [NeZero M] (F : ZMod M → ℂ) :
    gowersPow 2 M F = ((M : ℝ) ^ 4)⁻¹ * ∑ ξ : ZMod M, ‖dft M F ξ‖ ^ 4 := by
  have hM0C : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have h4C : (∑ ξ : ZMod M, (dft M F ξ * starRingEnd ℂ (dft M F ξ)) ^ 2) =
      (M : ℂ) * ∑ x : ZMod M, ∑ h : Fin 2 → ZMod M,
        ∏ ω : Fin 2 → Bool, conjPow (cubeWeight ω) (F (x + dotZ ω h)) := by
    have hexp : ∀ ξ : ZMod M, (dft M F ξ * starRingEnd ℂ (dft M F ξ)) ^ 2 =
        ∑ x₁ : ZMod M, ∑ x₂ : ZMod M, ∑ x₃ : ZMod M, ∑ x₄ : ZMod M,
          (F x₁ * starRingEnd ℂ (F x₂) * starRingEnd ℂ (F x₃) * F x₄) *
            eZ M (x₂ + x₃ - x₁ - x₄) ξ := by
      intro ξ
      rw [sq, conj_dft, dft]
      simp_rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₃ _ => Finset.sum_congr rfl fun x₄ _ => ?_
      have hchar : eZ M (x₂ + x₃ - x₁ - x₄) ξ =
          eZ M x₂ ξ * eZ M x₃ ξ * starRingEnd ℂ (eZ M x₁ ξ) * starRingEnd ℂ (eZ M x₄ ξ) := by
        rw [eZ_sub_left, eZ_sub_left, eZ_add_left]
      rw [hchar]; ring
    simp_rw [hexp]
    have hswap : (∑ ξ : ZMod M, ∑ x₁ : ZMod M, ∑ x₂ : ZMod M, ∑ x₃ : ZMod M, ∑ x₄ : ZMod M,
          (F x₁ * starRingEnd ℂ (F x₂) * starRingEnd ℂ (F x₃) * F x₄) *
            eZ M (x₂ + x₃ - x₁ - x₄) ξ) =
        ∑ x₁ : ZMod M, ∑ x₂ : ZMod M, ∑ x₃ : ZMod M, ∑ x₄ : ZMod M,
          (F x₁ * starRingEnd ℂ (F x₂) * starRingEnd ℂ (F x₃) * F x₄) *
            ∑ ξ : ZMod M, eZ M (x₂ + x₃ - x₁ - x₄) ξ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₃ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₄ _ => (Finset.mul_sum _ _ _).symm
    rw [hswap]
    simp_rw [sum_eZ_eq_ite]
    have hcollapse : ∀ x₁ x₂ x₃ : ZMod M,
        (∑ x₄ : ZMod M,
          (F x₁ * starRingEnd ℂ (F x₂) * starRingEnd ℂ (F x₃) * F x₄) *
            if x₂ + x₃ - x₁ - x₄ = 0 then (M : ℂ) else 0) =
        (M : ℂ) * (F x₁ * starRingEnd ℂ (F x₂) * starRingEnd ℂ (F x₃) * F (x₂ + x₃ - x₁)) := by
      intro x₁ x₂ x₃
      rw [Finset.sum_eq_single (x₂ + x₃ - x₁)]
      · simp; ring
      · intro x₄ _ hx₄
        have hne : x₂ + x₃ - x₁ - x₄ ≠ 0 := by
          intro h0; exact hx₄ (sub_eq_zero.1 h0).symm
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hcollapse, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have hre2 : (∑ x₂ : ZMod M, ∑ x₃ : ZMod M,
          F x * starRingEnd ℂ (F x₂) * starRingEnd ℂ (F x₃) * F (x₂ + x₃ - x)) =
        ∑ h₀ : ZMod M, ∑ h₁ : ZMod M,
          F x * starRingEnd ℂ (F (x + h₀)) * starRingEnd ℂ (F (x + h₁)) * F (x + h₀ + h₁) := by
      rw [← Equiv.sum_comp (Equiv.addLeft x)]
      refine Finset.sum_congr rfl fun h₀ _ => ?_
      rw [← Equiv.sum_comp (Equiv.addLeft x)]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      have harg : (x + h₀) + (x + h₁) - x = x + h₀ + h₁ := by ring
      change F x * starRingEnd ℂ (F (x + h₀)) * starRingEnd ℂ (F (x + h₁)) *
        F ((x + h₀) + (x + h₁) - x) = _
      rw [harg]
    rw [hre2]
    have hfin2 : (∑ h : Fin 2 → ZMod M,
          ∏ ω : Fin 2 → Bool, conjPow (cubeWeight ω) (F (x + dotZ ω h))) =
        ∑ h₀ : ZMod M, ∑ h₁ : ZMod M,
          F x * starRingEnd ℂ (F (x + h₀)) * starRingEnd ℂ (F (x + h₁)) * F (x + h₀ + h₁) := by
      simp_rw [cubeProd_two]
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin 2 => ZMod M))]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h₀ _ => ?_
      rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (ZMod M)).symm]
      refine Finset.sum_congr rfl fun h₁ _ => by simp
    exact hfin2.symm
  have hreal4 : ((∑ ξ : ZMod M, ‖dft M F ξ‖ ^ 4 : ℝ) : ℂ) =
      ∑ ξ : ZMod M, (dft M F ξ * starRingEnd ℂ (dft M F ξ)) ^ 2 := by
    push_cast
    refine Finset.sum_congr rfl fun ξ _ => ?_
    have h2 : ((‖dft M F ξ‖ : ℂ) ^ 2) = dft M F ξ * starRingEnd ℂ (dft M F ξ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    rw [← h2]; ring
  have hdivC : (((((M : ℝ) ^ 4)⁻¹ * ∑ ξ : ZMod M, ‖dft M F ξ‖ ^ 4 : ℝ) : ℂ)) =
      ((M : ℂ) ^ 3)⁻¹ * ∑ x : ZMod M, ∑ h : Fin 2 → ZMod M,
        ∏ ω : Fin 2 → Bool, conjPow (cubeWeight ω) (F (x + dotZ ω h)) := by
    rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast,
      hreal4, h4C]
    field_simp [hM0C]
  unfold gowersPow
  have hre := congr_arg Complex.re hdivC
  rw [Complex.ofReal_re] at hre
  exact hre.symm

/-- **`L^∞`–`L^2` Gowers `U^2` bound**: if `‖F̂(ξ)‖ ≤ B` for all `ξ ∈ ℤ/Mℤ`, then
`‖F‖_{U^2(ℤ/Mℤ)}^4 ≤ M^{-3} B^2 ∑_x ‖F(x)‖^2`. -/
theorem gowersPow_two_le_of_dft_bound (M : ℕ) [NeZero M] (F : ZMod M → ℂ) (B : ℝ) (_hB : 0 ≤ B)
    (hbound : ∀ ξ : ZMod M, ‖dft M F ξ‖ ≤ B) :
    gowersPow 2 M F ≤ ((M : ℝ) ^ 3)⁻¹ * B ^ 2 * ∑ x : ZMod M, ‖F x‖ ^ 2 := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  rw [gowersPow_two_eq_dft_fourth]
  have h4le : ∑ ξ : ZMod M, ‖dft M F ξ‖ ^ 4 ≤ B ^ 2 * ∑ ξ : ZMod M, ‖dft M F ξ‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ξ _ => ?_
    have hsq : ‖dft M F ξ‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hbound ξ) 2
    calc ‖dft M F ξ‖ ^ 4 = ‖dft M F ξ‖ ^ 2 * ‖dft M F ξ‖ ^ 2 := by ring
      _ ≤ B ^ 2 * ‖dft M F ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  calc ((M : ℝ) ^ 4)⁻¹ * ∑ ξ : ZMod M, ‖dft M F ξ‖ ^ 4
      ≤ ((M : ℝ) ^ 4)⁻¹ * (B ^ 2 * ∑ ξ : ZMod M, ‖dft M F ξ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h4le (by positivity)
    _ = ((M : ℝ) ^ 4)⁻¹ * (B ^ 2 * ((M : ℝ) * ∑ x : ZMod M, ‖F x‖ ^ 2)) := by
        rw [sum_dft_sq_eq_card_mul_sum_sq]
    _ = ((M : ℝ) ^ 3)⁻¹ * B ^ 2 * ∑ x : ZMod M, ‖F x‖ ^ 2 := by
        field_simp [hM0.ne']

/-- Explicit constant for the `r = 2` Gowers `U^2` bound from a linear-phase exponential sum
bound with constant `B` and saving `c₀`. -/
noncomputable def Ku2 (c₀ B : ℝ) : ℝ :=
  B ^ 2 * ((2 * (2 : ℝ) / (2 * c₀) + 1) ^ 2 * (2 : ℝ) ^ (2 * c₀ / 2))

/-- **Complete unconditional `r = 2` Gowers `U^2` uniformity from linear-phase exponential sum
bounds (`thm:gelfond-main`).**
Given any admissible `f₀ ∈ {1, Λ, 1_P, μ, λ}`, interval `I = [a, a') ⊆ [N, 2N)`, `M ≥ 4N`, and a
linear-phase exponential sum bound `‖∑_{n∈I} Fur(n) e(n α)‖ ≤ B N^{1 - c₀}` (uniform in `α ∈ ℝ`),
we prove `gowersPow 2 M Fur ≤ Ku2 c₀ B * (N / M)^3 * N^(-c₀)` with zero `sorry` and standard
axioms. -/
theorem gowersPow_two_Fur_of_expSum_bound (b : ℕ) (P : ℤ[X]) (γ : ℝ) (R : ℝ[X])
    (f₀ : ℕ → ℝ) (hf : IsWeight f₀) (c₀ : ℝ) (hc₀ : 0 < c₀) (B : ℝ) (hB : 0 ≤ B)
    (N : ℕ) (hN : 1 ≤ N) (a a' : ℕ) (ha : N ≤ a) (ha' : a' ≤ 2 * N)
    (hexp : ∀ α : ℝ, ‖∑ n ∈ Ico a a', Fur f₀ b P γ R a a' n * e (n * α)‖ ≤
      B * (N : ℝ) ^ (1 - c₀))
    (M : ℕ) [NeZero M] (hM : 4 * N ≤ M) :
    gowersPow 2 M (fun x => Fur f₀ b P γ R a a' x.val) ≤
      Ku2 c₀ B * ((N : ℝ) / M) ^ 3 * (N : ℝ) ^ (-c₀) := by
  have h4N : NeZero (4 * N) := ⟨by omega⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hM0 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  -- (1) Rescale from M to M₀ = 4N via HL2a.gowersPow_rescale_Fur
  have hres := gowersPow_rescale_Fur 2 N M hN (by omega) f₀ b P γ R a a' ha ha'
  -- (2) Relate `dft (4N) Fur ξ` to the linear-phase exponential sum at α = -ξ.val / (4N)
  have hdft_bound : ∀ ξ : ZMod (4 * N),
      ‖dft (4 * N) (fun x => Fur f₀ b P γ R a a' x.val) ξ‖ ≤ B * (N : ℝ) ^ (1 - c₀) := by
    intro ξ
    have hsum_eq : dft (4 * N) (fun x => Fur f₀ b P γ R a a' x.val) ξ =
        ∑ n ∈ Ico a a', Fur f₀ b P γ R a a' n * e ((n : ℝ) * (-(ξ.val : ℝ) / ((4 * N : ℕ) : ℝ))) := by
      unfold dft
      have hsplit : (∑ x : ZMod (4 * N),
          Fur f₀ b P γ R a a' x.val * starRingEnd ℂ (eZ (4 * N) x ξ)) =
          ∑ n ∈ range (4 * N),
            Fur f₀ b P γ R a a' n * e ((n : ℝ) * (-(ξ.val : ℝ) / ((4 * N : ℕ) : ℝ))) := by
        refine Finset.sum_nbij' (fun x => x.val) (fun n => (n : ZMod (4 * N))) ?_ ?_ ?_ ?_ ?_
        · intro x _; exact Finset.mem_range.2 (ZMod.val_lt x)
        · intro n _; exact Finset.mem_univ _
        · intro x _; exact ZMod.natCast_zmod_val x
        · intro n hn; exact ZMod.val_natCast_of_lt (Finset.mem_range.1 hn)
        · intro x _
          congr 1
          unfold eZ
          rw [← e_neg]
          congr 1; ring
      rw [hsplit]
      refine (Finset.sum_subset ?_ ?_).symm
      · intro n hn
        simp only [mem_Ico, mem_range] at hn ⊢; omega
      · intro n _ hnot
        unfold Fur
        simp only [hnot, ↓reduceIte, zero_mul]
    rw [hsum_eq]
    exact hexp (-(ξ.val : ℝ) / ((4 * N : ℕ) : ℝ))
  -- (3) L² bound on `Fur` on `ZMod (4N)`: `∑ x, ‖Fur(x.val)‖² ≤ N * (log(2N) + 1)²`
  have hl2 : ∑ x : ZMod (4 * N), ‖Fur f₀ b P γ R a a' x.val‖ ^ 2 ≤
      (N : ℝ) * (Real.log (2 * N) + 1) ^ 2 := by
    have hsum_eq : ∑ x : ZMod (4 * N), ‖Fur f₀ b P γ R a a' x.val‖ ^ 2 =
        ∑ n ∈ Ico a a', ‖Fur f₀ b P γ R a a' n‖ ^ 2 := by
      have h1 : ∑ x : ZMod (4 * N), ‖Fur f₀ b P γ R a a' x.val‖ ^ 2 =
          ∑ n ∈ range (4 * N), ‖Fur f₀ b P γ R a a' n‖ ^ 2 := by
        refine Finset.sum_nbij' (fun x => x.val) (fun n => (n : ZMod (4 * N))) ?_ ?_ ?_ ?_ ?_
        · intro x _; exact Finset.mem_range.2 (ZMod.val_lt x)
        · intro n _; exact Finset.mem_univ _
        · intro x _; exact ZMod.natCast_zmod_val x
        · intro n hn; exact ZMod.val_natCast_of_lt (Finset.mem_range.1 hn)
        · intro x _; rfl
      rw [h1]
      refine (Finset.sum_subset ?_ ?_).symm
      · intro n hn; simp only [mem_Ico, mem_range] at hn ⊢; omega
      · intro n _ hnot; unfold Fur; simp [hnot]
    rw [hsum_eq]
    have hterm : ∀ n ∈ Ico a a', ‖Fur f₀ b P γ R a a' n‖ ^ 2 ≤ (Real.log (2 * N) + 1) ^ 2 := by
      intro n hn
      have hle : ‖Fur f₀ b P γ R a a' n‖ ≤ Real.log (2 * N) + 1 := by
        refine (norm_Fur_le f₀ b P γ R a a' n).trans ?_
        simp only [hn, ↓reduceIte]
        have hn' := mem_Ico.1 hn
        exact abs_weight_le_log_add_one f₀ hf N n hN (by omega) (by omega)
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    calc ∑ n ∈ Ico a a', ‖Fur f₀ b P γ R a a' n‖ ^ 2
        ≤ ∑ _n ∈ Ico a a', (Real.log (2 * N) + 1) ^ 2 := Finset.sum_le_sum hterm
      _ = ((Ico a a').card : ℝ) * (Real.log (2 * N) + 1) ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ (N : ℝ) * (Real.log (2 * N) + 1) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hcard : (Ico a a').card ≤ N := by rw [Nat.card_Ico]; omega
        exact_mod_cast hcard
  -- (4) Apply L^∞–L² bound at M₀ = 4N and absorb `(log(2N) + 1)²` via `log_pow_mul_rpow_le`
  have hU2_4N := gowersPow_two_le_of_dft_bound (4 * N) (fun x => Fur f₀ b P γ R a a' x.val)
    (B * (N : ℝ) ^ (1 - c₀)) (mul_nonneg hB (Real.rpow_nonneg hN0.le _)) hdft_bound
  have hlog := log_pow_mul_rpow_le N hN 2 (by norm_num) (2 * c₀) (by positivity)
  have hpow2 : ((N : ℝ) ^ (1 - c₀)) ^ 2 = (N : ℝ) ^ 2 * (N : ℝ) ^ (-(2 * c₀)) := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ (1 - c₀)) 2, ← Real.rpow_mul hN0.le,
      ← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hN0]
    congr 1; push_cast; ring
  have hlog_simp : -(2 * c₀ / 2) = -c₀ := by ring
  rw [hlog_simp] at hlog
  rw [hres]
  calc ((4 * N : ℝ) / M) ^ (2 + 1) * gowersPow 2 (4 * N) (fun x => Fur f₀ b P γ R a a' x.val)
      ≤ ((4 * N : ℝ) / M) ^ 3 *
          ((((4 * N : ℕ) : ℝ) ^ 3)⁻¹ * (B * (N : ℝ) ^ (1 - c₀)) ^ 2 *
            ((N : ℝ) * (Real.log (2 * N) + 1) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hU2_4N.trans (mul_le_mul_of_nonneg_left hl2 (by positivity))
    _ = B ^ 2 * ((N : ℝ) / M) ^ 3 *
          ((Real.log (2 * N) + 1) ^ 2 * (N : ℝ) ^ (-(2 * c₀))) := by
        rw [mul_pow, hpow2]
        push_cast
        field_simp [hN0.ne', hM0.ne']
    _ ≤ B ^ 2 * ((N : ℝ) / M) ^ 3 *
          (((2 * (2 : ℝ) / (2 * c₀) + 1) ^ 2 * (2 : ℝ) ^ (2 * c₀ / 2)) * (N : ℝ) ^ (-c₀)) := by
        refine mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = Ku2 c₀ B * ((N : ℝ) / M) ^ 3 * (N : ℝ) ^ (-c₀) := by
        unfold Ku2; ring

end H4P.HL.UR

#print axioms H4P.HL.UR.sum_eZ_eq_ite
#print axioms H4P.HL.UR.sum_dft_sq_eq_card_mul_sum_sq
#print axioms H4P.HL.UR.gowersPow_two_eq_dft_fourth
#print axioms H4P.HL.UR.gowersPow_two_le_of_dft_bound
#print axioms H4P.HL.UR.gowersPow_two_Fur_of_expSum_bound
