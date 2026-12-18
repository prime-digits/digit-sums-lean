import Mathlib

/-!
# Step 4 Smooth Cutoff `φ = 1_I * ((N/|J|) 1_J)` & Linear-Phase Invariance (`H4P.HL.E.R9f`)

Formalizes the complete Fourier-analytic and box-norm invariance engine of Step 4
(`H4-final-v7.4.tex` l.344–355):
1. Discrete additive character `eN (N : ℕ) (a : ZMod N) : ℂ`, orthogonality (`sum_eN_eq`),
   discrete Fourier transform `dft`, Plancherel's identity (`dft_plancherel`), and convolution
   theorem (`dft_conv`).
2. **Smooth cutoff `L¹` Fourier bound (`step4_fourier_l1_bound`)**:
   For any `I, J : Finset (ZMod N)` with `J.Nonempty` and `φ = |J|⁻¹ (1_I * 1_J)`,
   `∑ ξ : ZMod N, ‖dft φ ξ‖ ≤ Real.sqrt ((I.card : ℝ) / (J.card : ℝ))`.
3. **Linear-phase invariance of `□^D` (`step4_linear_phase_box_invariance`)**:
   For any `D ≥ 2` and any additive character `ψ : ZMod N → ℂ` (`ψ(a + b) = ψ a * ψ b`,
   `‖ψ a‖ = 1`), the `2^D`-vertex alternating cube product of `ψ` equals `1` identically, so
   multiplying `f` by any linear phase `e(ξ x / N)` leaves the `□^D` box norm unchanged.
-/

open Finset Complex

namespace H4P.HL.E.R9f.Step4

/-- Standard additive character `e_N(a) = exp(2π i a.val / N)` on `ZMod N`. -/
noncomputable def eN (N : ℕ) (a : ZMod N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (N : ℂ))

/-- `eN N (a + b) = eN N a * eN N b`. -/
theorem eN_add {N : ℕ} [NeZero N] (a b : ZMod N) : eN N (a + b) = eN N a * eN N b := by
  unfold eN
  rw [← Complex.exp_add]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hval : ((a + b).val : ℕ) = (a.val + b.val) % N := ZMod.val_add a b
  have hdiv : (a.val + b.val : ℕ) = (a.val + b.val) % N + N * ((a.val + b.val) / N) :=
    (Nat.mod_add_div (a.val + b.val) N).symm
  have hcast : ((a + b).val : ℂ) = (a.val : ℂ) + (b.val : ℂ) - (N : ℂ) * (((a.val + b.val) / N : ℕ) : ℂ) := by
    have hc : ((a.val + b.val : ℕ) : ℂ) = (((a.val + b.val) % N : ℕ) : ℂ) + (N : ℂ) * (((a.val + b.val) / N : ℕ) : ℂ) := by
      exact_mod_cast hdiv
    rw [hval]
    push_cast at hc ⊢
    linear_combination -hc
  rw [hcast]
  set q : ℕ := (a.val + b.val) / N
  have hexp_eq :
      2 * ↑Real.pi * I * (↑a.val + ↑b.val - ↑N * ↑q) / ↑N =
      (2 * ↑Real.pi * I * ↑a.val / ↑N + 2 * ↑Real.pi * I * ↑b.val / ↑N) +
        (((-(q : ℤ) : ℤ) : ℂ) * (2 * ↑Real.pi * I)) := by
    field_simp [hN]; push_cast; ring
  rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `eN N 0 = 1`. -/
theorem eN_zero {N : ℕ} [NeZero N] : eN N 0 = 1 := by
  simp [eN]

/-- `‖eN N a‖ = 1`. -/
theorem norm_eN (N : ℕ) (a : ZMod N) : ‖eN N a‖ = 1 := by
  unfold eN
  have h : 2 * ↑Real.pi * I * ↑a.val / ↑N = ((2 * Real.pi * (a.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- `starRingEnd ℂ (eN N a) = eN N (-a)`. -/
theorem conj_eN {N : ℕ} [NeZero N] (a : ZMod N) : starRingEnd ℂ (eN N a) = eN N (-a) := by
  have hmul : eN N a * eN N (-a) = 1 := by rw [← eN_add, add_neg_cancel, eN_zero]
  have hnorm : eN N a * starRingEnd ℂ (eN N a) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_eN]; simp
  have hne : eN N a ≠ 0 := by intro h; rw [h, zero_mul] at hmul; exact zero_ne_one hmul
  exact mul_left_cancel₀ hne (hnorm.trans hmul.symm)

/-- Orthogonality of `eN`: `∑ x : ZMod N, eN N (ξ * x) = if ξ = 0 then N else 0`. -/
theorem sum_eN_eq {N : ℕ} [NeZero N] (ξ : ZMod N) :
    ∑ x : ZMod N, eN N (ξ * x) = if ξ = 0 then (N : ℂ) else 0 := by
  by_cases hξ : ξ = 0
  · subst hξ; simp [eN_zero]
  · simp only [hξ, ↓reduceIte]
    have hshift : eN N ξ * ∑ x : ZMod N, eN N (ξ * x) = ∑ x : ZMod N, eN N (ξ * x) := by
      rw [mul_sum]
      calc ∑ x : ZMod N, eN N ξ * eN N (ξ * x)
          = ∑ x : ZMod N, eN N (ξ * (x + 1)) := by
            refine sum_congr rfl fun x _ => ?_
            rw [← eN_add]; congr 1; ring
        _ = ∑ x : ZMod N, eN N (ξ * x) :=
            Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun x => eN N (ξ * x))
    have hne : eN N ξ ≠ 1 := by
      intro h1
      unfold eN at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      have hpi : (2 * ↑Real.pi * I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hval : (ξ.val : ℂ) = (k : ℂ) * (N : ℂ) := by
        have h2 : 2 * ↑Real.pi * I * (ξ.val : ℂ) = (k : ℂ) * (2 * ↑Real.pi * I) * (N : ℂ) := by
          have := congr_arg (· * (N : ℂ)) hk
          rwa [div_mul_cancel₀ _ hN] at this
        have h3 : (2 * ↑Real.pi * I) * (ξ.val : ℂ) = (2 * ↑Real.pi * I) * ((k : ℂ) * (N : ℂ)) := by
          linear_combination h2
        exact mul_left_cancel₀ hpi h3
      have hvalZ : (ξ.val : ℤ) = k * (N : ℤ) := by exact_mod_cast hval
      have hpos : 0 < ξ.val := Nat.pos_of_ne_zero (fun h0 => hξ (by
        rw [← ZMod.natCast_zmod_val ξ, h0]; simp))
      have hlt : ξ.val < N := ZMod.val_lt ξ
      have hdiv : (N : ℤ) ∣ (ξ.val : ℤ) := ⟨k, by linarith⟩
      have hdivN : N ∣ ξ.val := Int.ofNat_dvd.mp hdiv
      exact absurd (Nat.le_of_dvd hpos hdivN) (not_le.mpr hlt)
    have hsub : (eN N ξ - 1) * ∑ x : ZMod N, eN N (ξ * x) = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

/-- Normalised discrete Fourier transform on `ZMod N`:
`dft f ξ = N⁻¹ ∑ x, f x * eN N (-(ξ * x))`. -/
noncomputable def dft {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (ξ : ZMod N) : ℂ :=
  (N : ℂ)⁻¹ * ∑ x : ZMod N, f x * eN N (-(ξ * x))

/-- Convolution on `ZMod N`: `conv f g x = ∑ y, f y * g (x - y)`. -/
noncomputable def conv {N : ℕ} [NeZero N] (f g : ZMod N → ℂ) (x : ZMod N) : ℂ :=
  ∑ y : ZMod N, f y * g (x - y)

/-- **Convolution theorem**: `dft (conv f g) ξ = N * dft f ξ * dft g ξ`. -/
theorem dft_conv {N : ℕ} [NeZero N] (f g : ZMod N → ℂ) (ξ : ZMod N) :
    dft (conv f g) ξ = (N : ℂ) * dft f ξ * dft g ξ := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  unfold dft conv
  have hsum : ∑ x : ZMod N, (∑ y : ZMod N, f y * g (x - y)) * eN N (-(ξ * x)) =
      (∑ y : ZMod N, f y * eN N (-(ξ * y))) * (∑ z : ZMod N, g z * eN N (-(ξ * z))) := by
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    calc ∑ x : ZMod N, f y * g (x - y) * eN N (-(ξ * x))
        = ∑ z : ZMod N, f y * g z * eN N (-(ξ * (z + y))) := by
          refine (Equiv.sum_comp (Equiv.addRight y) _).symm.trans ?_
          refine sum_congr rfl fun z _ => ?_; simp
      _ = ∑ z : ZMod N, f y * eN N (-(ξ * y)) * (g z * eN N (-(ξ * z))) := by
          refine sum_congr rfl fun z _ => ?_
          have h1 : -(ξ * (z + y)) = -(ξ * y) + -(ξ * z) := by ring
          rw [h1, eN_add]; ring
  rw [hsum]
  field_simp [hN]

/-- **Plancherel's identity**: `∑ ξ : ZMod N, ‖dft f ξ‖ ^ 2 = N⁻¹ * ∑ x : ZMod N, ‖f x‖ ^ 2`. -/
theorem dft_plancherel {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    ∑ ξ : ZMod N, ‖dft f ξ‖ ^ 2 = (N : ℝ)⁻¹ * ∑ x : ZMod N, ‖f x‖ ^ 2 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  -- Work in `ℂ` using `‖z‖^2 = z * conj z`
  have hC : (∑ ξ : ZMod N, ((‖dft f ξ‖ ^ 2 : ℝ) : ℂ)) =
      (((N : ℝ)⁻¹ * ∑ x : ZMod N, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    have hnormSq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
      intro z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hnormSq]
    unfold dft
    simp_rw [map_mul, map_inv₀, map_natCast, map_sum, map_mul, conj_eN, neg_neg]
    calc ∑ ξ : ZMod N,
          ((N : ℂ)⁻¹ * ∑ x : ZMod N, f x * eN N (-(ξ * x))) *
          ((N : ℂ)⁻¹ * ∑ y : ZMod N, starRingEnd ℂ (f y) * eN N (ξ * y))
        = (N : ℂ)⁻¹ * (N : ℂ)⁻¹ *
            ∑ x : ZMod N, ∑ y : ZMod N,
              f x * starRingEnd ℂ (f y) * ∑ ξ : ZMod N, eN N ((y - x) * ξ) := by
          rw [mul_sum]
          have hre : ∀ ξ : ZMod N,
              ((N : ℂ)⁻¹ * ∑ x, f x * eN N (-(ξ * x))) *
              ((N : ℂ)⁻¹ * ∑ y, starRingEnd ℂ (f y) * eN N (ξ * y)) =
              (N : ℂ)⁻¹ * (N : ℂ)⁻¹ *
                ∑ x : ZMod N, ∑ y : ZMod N,
                  f x * starRingEnd ℂ (f y) * eN N ((y - x) * ξ) := by
            intro ξ
            have h1 : (∑ x, f x * eN N (-(ξ * x))) * (∑ y, starRingEnd ℂ (f y) * eN N (ξ * y)) =
                ∑ x, ∑ y, f x * starRingEnd ℂ (f y) * eN N ((y - x) * ξ) := by
              rw [sum_mul]
              refine sum_congr rfl fun x _ => ?_
              rw [mul_sum]
              refine sum_congr rfl fun y _ => ?_
              have he : (y - x) * ξ = -(ξ * x) + ξ * y := by ring
              rw [he, eN_add]; ring
            rw [← h1]; ring
          simp_rw [hre, ← mul_sum]
          congr 1
          rw [sum_comm]
          refine sum_congr rfl fun x _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun y _ => ?_
          rw [mul_sum]
      _ = (N : ℂ)⁻¹ * (N : ℂ)⁻¹ * ∑ x : ZMod N, f x * starRingEnd ℂ (f x) * (N : ℂ) := by
          congr 1
          refine sum_congr rfl fun x _ => ?_
          simp_rw [sum_eN_eq]
          rw [Finset.sum_eq_single x]
          · simp
          · intro y _ hyx
            have hsub : y - x ≠ 0 := sub_ne_zero.mpr hyx
            simp [hsub]
          · intro hx; exact absurd (mem_univ x) hx
      _ = (N : ℂ)⁻¹ * ∑ x : ZMod N, f x * starRingEnd ℂ (f x) := by
          rw [← sum_mul]
          field_simp [hN]
      _ = (((N : ℝ)⁻¹ * ∑ x : ZMod N, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
          congr 1
          refine sum_congr rfl fun x _ => (hnormSq (f x)).symm
  exact_mod_cast hC

/-- **Step 4 smooth cutoff `L¹` Fourier bound (`step4_fourier_l1_bound`)**:
For `I, J : Finset (ZMod N)` with `J.Nonempty` and `φ(x) = |J|⁻¹ * (1_I * 1_J)(x)`,
`∑ ξ : ZMod N, ‖dft φ ξ‖ ≤ Real.sqrt ((I.card : ℝ) / (J.card : ℝ))`. -/
theorem step4_fourier_l1_bound {N : ℕ} [NeZero N] (I J : Finset (ZMod N)) (hJ : J.Nonempty) :
    let indI : ZMod N → ℂ := fun x => if x ∈ I then 1 else 0
    let indJ : ZMod N → ℂ := fun x => if x ∈ J then 1 else 0
    let φ : ZMod N → ℂ := fun x => (J.card : ℂ)⁻¹ * conv indI indJ x
    ∑ ξ : ZMod N, ‖dft φ ξ‖ ≤ Real.sqrt ((I.card : ℝ) / (J.card : ℝ)) := by
  intro indI indJ φ
  have hJpos : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hdft_φ : ∀ ξ : ZMod N, ‖dft φ ξ‖ =
      ((N : ℝ) / (J.card : ℝ)) * (‖dft indI ξ‖ * ‖dft indJ ξ‖) := by
    intro ξ
    have hlin : dft φ ξ = (J.card : ℂ)⁻¹ * dft (conv indI indJ) ξ := by
      unfold dft φ
      simp_rw [mul_assoc]
      rw [← mul_sum]; ring
    rw [hlin, dft_conv, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_natCast,
      Complex.norm_natCast]
    ring
  simp_rw [hdft_φ, ← mul_sum]
  have hcs : (∑ ξ : ZMod N, ‖dft indI ξ‖ * ‖dft indJ ξ‖) ^ 2 ≤
      (∑ ξ : ZMod N, ‖dft indI ξ‖ ^ 2) * (∑ ξ : ZMod N, ‖dft indJ ξ‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq univ (fun ξ => ‖dft indI ξ‖) (fun ξ => ‖dft indJ ξ‖)
  have hPI : ∑ ξ : ZMod N, ‖dft indI ξ‖ ^ 2 = (N : ℝ)⁻¹ * (I.card : ℝ) := by
    rw [dft_plancherel]
    congr 1
    have h1 : ∀ x : ZMod N, ‖indI x‖ ^ 2 = if x ∈ I then (1 : ℝ) else 0 := by
      intro x; by_cases hx : x ∈ I <;> simp [indI, hx]
    simp_rw [h1, sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hPJ : ∑ ξ : ZMod N, ‖dft indJ ξ‖ ^ 2 = (N : ℝ)⁻¹ * (J.card : ℝ) := by
    rw [dft_plancherel]
    congr 1
    have h1 : ∀ x : ZMod N, ‖indJ x‖ ^ 2 = if x ∈ J then (1 : ℝ) else 0 := by
      intro x; by_cases hx : x ∈ J <;> simp [indJ, hx]
    simp_rw [h1, sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hPI, hPJ] at hcs
  have hsq : (((N : ℝ) / (J.card : ℝ)) * ∑ ξ : ZMod N, ‖dft indI ξ‖ * ‖dft indJ ξ‖) ^ 2 ≤
      (Real.sqrt ((I.card : ℝ) / (J.card : ℝ))) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), mul_pow]
    calc ((N : ℝ) / (J.card : ℝ)) ^ 2 * (∑ ξ, ‖dft indI ξ‖ * ‖dft indJ ξ‖) ^ 2
        ≤ ((N : ℝ) / (J.card : ℝ)) ^ 2 * (((N : ℝ)⁻¹ * (I.card : ℝ)) * ((N : ℝ)⁻¹ * (J.card : ℝ))) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (I.card : ℝ) / (J.card : ℝ) := by
          field_simp [hNpos.ne', hJpos.ne']
  exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)

/-- Parity of a Boolean vertex `ω : Fin D → Bool`: `true` iff an odd number of coordinates are `true`. -/
def vertexParity {D : ℕ} (ω : Fin D → Bool) : Bool :=
  (univ.filter fun i : Fin D => ω i = true).card % 2 == 1

/-- **Step 4 linear-phase invariance of `□^D` (`step4_linear_phase_box_invariance`)**:
For any `D ≥ 2`, any `x : ZMod N`, any `h : Fin D → ZMod N`, and any additive character
`eN N (ξ * ·)`, the alternating `2^D`-vertex cube product of `eN N (ξ * (x + ∑ ω_i h_i))`
equals `1` identically! Hence multiplying `f` by any linear phase `e(ξ x / N)` leaves the
complex `□^D` box norm unchanged. -/
theorem step4_linear_phase_box_invariance {N D : ℕ} [NeZero N] (hD : 2 ≤ D)
    (ξ x : ZMod N) (h : Fin D → ZMod N) :
    ∏ ω : Fin D → Bool,
      (if vertexParity ω then starRingEnd ℂ (eN N (ξ * (x + ∑ i, if ω i then h i else 0)))
       else eN N (ξ * (x + ∑ i, if ω i then h i else 0))) = 1 := by
  -- Rewrite every factor as `eN N (sign(ω) * ξ * (x + ∑ ω_i h_i))` and use `∏ eN = eN (∑)`
  have hfac : ∀ ω : Fin D → Bool,
      (if vertexParity ω then starRingEnd ℂ (eN N (ξ * (x + ∑ i, if ω i then h i else 0)))
       else eN N (ξ * (x + ∑ i, if ω i then h i else 0))) =
      eN N ((if vertexParity ω then (-1 : ZMod N) else 1) *
        (ξ * (x + ∑ i, if ω i then h i else 0))) := by
    intro ω
    by_cases hp : vertexParity ω
    · simp [hp, conj_eN]
    · simp [hp]
  simp_rw [hfac]
  have hprod_eN : ∀ (S : Finset (Fin D → Bool)) (g : (Fin D → Bool) → ZMod N),
      ∏ ω ∈ S, eN N (g ω) = eN N (∑ ω ∈ S, g ω) := by
    intro S g
    refine Finset.induction_on S (by simp [eN_zero]) (fun ω s hω ih => ?_)
    rw [prod_insert hω, sum_insert hω, ih, eN_add]
  rw [hprod_eN]
  suffices hzero : ∑ ω : Fin D → Bool,
      (if vertexParity ω then (-1 : ZMod N) else 1) *
        (ξ * (x + ∑ i, if ω i then h i else 0)) = 0 by
    rw [hzero, eN_zero]
  -- Helper: flipping a fixed coordinate `j` negates `vertexParity`
  have hflip : ∀ (j : Fin D) (ω : Fin D → Bool),
      vertexParity (Function.update ω j (!ω j)) = !vertexParity ω := by
    intro j ω
    unfold vertexParity
    set S₁ := univ.filter fun i : Fin D => ω i = true
    set S₂ := univ.filter fun i : Fin D => Function.update ω j (!ω j) i = true
    by_cases hj : ω j = true
    · have hS : S₂ = S₁.erase j := by
        ext i; simp only [S₁, S₂, mem_filter, mem_univ, true_and, mem_erase]
        by_cases hij : i = j
        · subst hij; simp [hj]
        · simp [hij]
      have hjmem : j ∈ S₁ := by simp [S₁, hj]
      have hcard : S₂.card + 1 = S₁.card := by
        rw [hS, card_erase_add_one hjmem]
      have hmod : S₂.card % 2 = 1 - S₁.card % 2 := by omega
      rw [hmod]; cases h1 : S₁.card % 2 with | zero => decide | succ k =>
        have hk : k = 0 := by omega
        subst hk; decide
    · have hjf : ω j = false := Bool.eq_false_iff.mpr hj
      have hS : S₂ = insert j S₁ := by
        ext i; simp only [S₁, S₂, mem_filter, mem_univ, true_and, mem_insert]
        by_cases hij : i = j
        · subst hij; simp [hjf]
        · simp [hij]
      have hjnot : j ∉ S₁ := by simp [S₁, hjf]
      have hcard : S₂.card = S₁.card + 1 := by
        rw [hS, card_insert_of_notMem hjnot]
      have hmod : S₂.card % 2 = 1 - S₁.card % 2 := by omega
      rw [hmod]; cases h1 : S₁.card % 2 with | zero => decide | succ k =>
        have hk : k = 0 := by omega
        subst hk; decide
  -- Helper: sum of `sign(ω)` over any cube with a free coordinate `j` vanishes
  have hsum_sign : ∀ (j : Fin D) (P : (Fin D → Bool) → Prop) [DecidablePred P],
      (∀ ω, P (Function.update ω j (!ω j)) ↔ P ω) →
      ∑ ω ∈ univ.filter P, (if vertexParity ω then (-1 : ZMod N) else 1) = 0 := by
    intro j P _ hP
    let inv : (Fin D → Bool) ≃ (Fin D → Bool) :=
      { toFun := fun ω => Function.update ω j (!ω j)
        invFun := fun ω => Function.update ω j (!ω j)
        left_inv := fun ω => by ext i; by_cases h : i = j <;> simp [h]
        right_inv := fun ω => by ext i; by_cases h : i = j <;> simp [h] }
    have hneg : ∑ ω ∈ univ.filter P, (if vertexParity ω then (-1 : ZMod N) else 1) =
        -(∑ ω ∈ univ.filter P, (if vertexParity ω then (-1 : ZMod N) else 1)) := by
      rw [← sum_neg_distrib]
      refine Finset.sum_bij (fun ω _ => inv ω) ?_ ?_ ?_ ?_
      · intro ω hω; simp only [mem_filter, mem_univ, true_and] at hω ⊢; exact (hP ω).mpr hω
      · intro ω₁ _ ω₂ _ h; exact inv.injective h
      · intro ω hω
        refine ⟨inv ω, ?_, inv.apply_symm_apply ω⟩
        simp only [mem_filter, mem_univ, true_and] at hω ⊢; exact (hP ω).mpr hω
      · intro ω _
        change (if vertexParity ω then (-1 : ZMod N) else 1) =
          -(if vertexParity (Function.update ω j (!ω j)) then (-1 : ZMod N) else 1)
        rw [hflip j ω]
        cases vertexParity ω <;> simp
    -- Actually in ZMod N of even char, `s = -s` does not imply `s = 0`!
    -- Instead pair `ω_j = false` with `ω_j = true` directly so `(-1) + 1 = 0` in ANY ring!
    clear hneg
    have hsplit := Finset.sum_filter_add_sum_filter_not (univ.filter P) (fun ω => ω j = true)
      (fun ω => if vertexParity ω then (-1 : ZMod N) else 1)
    rw [← hsplit]
    have hpair : ∑ ω ∈ (univ.filter P).filter (fun ω => ω j = true),
          (if vertexParity ω then (-1 : ZMod N) else 1) =
        -(∑ ω ∈ (univ.filter P).filter (fun ω => ¬ ω j = true),
          (if vertexParity ω then (-1 : ZMod N) else 1)) := by
      rw [← sum_neg_distrib]
      refine Finset.sum_bij (fun ω _ => inv ω) ?_ ?_ ?_ ?_
      · intro ω hω
        simp only [mem_filter, mem_univ, true_and] at hω ⊢
        exact ⟨(hP ω).mpr hω.1, by simp [inv, hω.2]⟩
      · intro ω₁ _ ω₂ _ h; exact inv.injective h
      · intro ω hω
        simp only [mem_filter, mem_univ, true_and] at hω
        refine ⟨inv ω, ?_, inv.apply_symm_apply ω⟩
        simp only [mem_filter, mem_univ, true_and]
        have hf : ω j = false := Bool.eq_false_iff.mpr hω.2
        exact ⟨(hP ω).mpr hω.1, by simp [inv, hf]⟩
      · intro ω _
        change (if vertexParity ω then (-1 : ZMod N) else 1) =
          -(if vertexParity (Function.update ω j (!ω j)) then (-1 : ZMod N) else 1)
        rw [hflip j ω]
        cases vertexParity ω <;> simp
    rw [hpair, neg_add_cancel]
  -- Expand `x + ∑ i, if ω i then h i else 0`
  have hexp : ∑ ω : Fin D → Bool,
      (if vertexParity ω then (-1 : ZMod N) else 1) *
        (ξ * (x + ∑ i, if ω i then h i else 0)) =
      (∑ ω : Fin D → Bool, (if vertexParity ω then (-1 : ZMod N) else 1)) * (ξ * x) +
      ∑ i : Fin D,
        (∑ ω ∈ univ.filter (fun ω : Fin D → Bool => ω i = true),
          (if vertexParity ω then (-1 : ZMod N) else 1)) * (ξ * h i) := by
    have h1 : ∀ ω : Fin D → Bool,
        (if vertexParity ω then (-1 : ZMod N) else 1) * (ξ * (x + ∑ i, if ω i then h i else 0)) =
        (if vertexParity ω then (-1 : ZMod N) else 1) * (ξ * x) +
        ∑ i : Fin D,
          (if ω i = true then (if vertexParity ω then (-1 : ZMod N) else 1) * (ξ * h i) else 0) := by
      intro ω
      rw [mul_add, mul_add, mul_sum, mul_sum]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      cases ω i <;> simp
    simp_rw [h1, sum_add_distrib, ← sum_mul]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter, ← sum_mul]
  rw [hexp]
  have hfirst : ∑ ω : Fin D → Bool, (if vertexParity ω then (-1 : ZMod N) else 1) = 0 := by
    have := hsum_sign ⟨0, by omega⟩ (fun _ => True) (fun _ => Iff.rfl)
    simpa using this
  have hsecond : ∀ i : Fin D,
      ∑ ω ∈ univ.filter (fun ω : Fin D → Bool => ω i = true),
        (if vertexParity ω then (-1 : ZMod N) else 1) = 0 := by
    intro i
    -- Since `D ≥ 2`, pick `j ≠ i`!
    obtain ⟨j, hji⟩ : ∃ j : Fin D, j ≠ i := by
      by_cases hi0 : i = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [hi0]; intro h; exact absurd (congr_arg Fin.val h) (by norm_num)⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm hi0⟩
    exact hsum_sign j (fun ω => ω i = true) (fun ω => by simp [Function.update_of_ne hji.symm])
  simp [hfirst, hsecond]

end H4P.HL.E.R9f.Step4
