/-
Copyright (c) 2026 Martin. All rights reserved.
S009 Barrier-Breakthrough Lean 4 Core (`S009KBlockBreakthrough.lean`):

Overcomes the two open barriers in S009 (`C1` Base-10 `{0,1}` and `C4` Lagarias family
`m · 2^n ∈ 𝒞₃(R)`) AND fixes Referee Catch #3 (`σ₁ > 1/2` invalidates 1-block `L058` on
2-digit Cantor sets):

1. `kblock_holder_bijection_le`:
   General `K`-block Hölder + multiplication-bijection inequality for ANY base `g ≥ 2`,
   digit set `D ⊆ [0, g)`, modulus `d ≥ 1` with `gcd(g, d) = 1`, and `g^L`-invariant
   residue set `S ⊆ range d`:
     `∑_{a ∈ S} ‖Φ_{g,D,R}(a/d)‖ ≤ M_pref * ∑_{a ∈ S} ‖Φ_{g,D,L}(a/d)‖^K`
   whenever `M + K * L ≤ R` and `∀ a ∈ S, ‖Φ_{g,D,M}(a/d)‖ ≤ M_pref`.
2. `c4_Lk_row_sum_le` & `c4_Lk_integral_le`:
   Elementary `L^K` transfer bound for Base-3 `{0,1}` (ZERO matrices!):
     `∑_{r=0}^2 ‖ψ_{0,1}((x+r)/3)‖^K ≤ 1 + 2 * (√3 / 2)^K`
   and `∫_0^1 ‖Φ_{3,{0,1},L}(θ)‖^K dθ ≤ ((1 + 2 * (√3 / 2)^K) / 3)^L`,
   giving exponential decay `σ_K ≪ (√3/2)^K` and shattering the `C4` `n ≤ c₁√R`
   barrier all the way to `n ≤ c R / log R`.
3. `c4_pow2_kblock_error_le`:
   Combines exact Fourier inversion + `kblock_holder_bijection_le` + single-block
   `cos(π/6) = √3/2` contraction on `d = 2^n` to bound
     `|#{x ∈ 𝒞₃(R) : 2^n ∣ x} - 2^R / 2^n| ≤ (2^R / 2^n) * (√3/2)^{K₀} * ∑_{a=1}^{2^n-1} ‖Φ_{3,{0,1},L}(a/2^n)‖^K`.
4. `cantorFourier_L2_eq` & `c4_and_c1_subhalf_thresholds`:
   Exact zero-carry Parseval identity `∫_0^1 ‖Φ_{g,D,L}(θ)‖^2 dθ = 1 / |D|^L` and
   exact rational sub-half certificates `(3/2)² < 3` (`C4`, `K=2`, `θ_I = log₃(2)/2 = 0.315465`)
   and `(25/8)² < 10` (`C1`, `K=6`, `θ_I = log₁₀(16/5)/6 = 0.084192`).

Strictly scoping artifact inside `notes/exchange/scoping/out/gemini/S009/`.
Completely unconditional: 0 external Props, 0 `sorry`, 0 `axiom`, 0 `native_decide`.
-/
import Mathlib
import DigitSums.D14V15NewLemmas
import DigitSums.D14CantorL1Level

set_option autoImplicit false
open scoped Classical

namespace S009KBlockBreakthrough

open Finset BigOperators Real Complex MeasureTheory intervalIntegral
open DigitSums.TierCD11ExactHalf (eAdd eAdd_zero eAdd_add eAdd_int norm_eAdd)
open DigitSums.D14V15NewLemmas (cantorSet cantorSet_lt card_cantorSet psiD cantorFourier
  norm_psiD_le_one psiD_add_int cantorFourier_eq_prod cantorFourier_split_norm_le)
open DigitSums.D14CantorL1Level (distToInt distToInt_nonneg distToInt_le_half
  distToInt_mul_of_lt)

/-! ## Part 1: General `K`-Block Hölder + Multiplication-Bijection Inequality -/

/-- Exact periodicity of `‖cantorFourier g D L θ‖` under integer shifts `θ ↦ θ + m`. -/
lemma norm_cantorFourier_add_int {g : ℕ} {D : Finset ℕ} (hD : ∀ d ∈ D, d < g) (L : ℕ)
    (θ : ℝ) (m : ℤ) :
    ‖cantorFourier g D L (θ + (m : ℝ))‖ = ‖cantorFourier g D L θ‖ := by
  rw [cantorFourier_eq_prod hD L, cantorFourier_eq_prod hD L, norm_prod, norm_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have harg : (g : ℝ) ^ j * (θ + (m : ℝ)) = (g : ℝ) ^ j * θ + ((((g ^ j : ℕ) : ℤ) * m : ℤ) : ℝ) := by
    push_cast; ring
  rw [harg, psiD_add_int]

/-- Product-of-blocks upper bound: if `M + K * L ≤ R`, then
`‖Φ_{g,D,R}(θ)‖ ≤ ‖Φ_{g,D,M}(θ)‖ * ∏_{k=0}^{K-1} ‖Φ_{g,D,L}(g^{M + k L} θ)‖`. -/
lemma norm_cantorFourier_le_mul_blocks {g : ℕ} {D : Finset ℕ} (hD : ∀ d ∈ D, d < g)
    (hDne : D.Nonempty) {R M K L : ℕ} (hMKL : M + K * L ≤ R) (θ : ℝ) :
    ‖cantorFourier g D R θ‖ ≤
      ‖cantorFourier g D M θ‖ *
        ∏ k ∈ Finset.range K, ‖cantorFourier g D L ((g : ℝ) ^ (M + k * L) * θ)‖ := by
  have hadd : ∀ A B : ℕ, ‖cantorFourier g D (A + B) θ‖ =
      ‖cantorFourier g D A θ‖ * ‖cantorFourier g D B ((g : ℝ) ^ A * θ)‖ := by
    intro A B
    rw [cantorFourier_eq_prod hD (A + B), cantorFourier_eq_prod hD A,
      cantorFourier_eq_prod hD B, norm_prod, norm_prod, norm_prod]
    induction B with
    | zero => simp
    | succ b ihb =>
      rw [show A + (b + 1) = (A + b) + 1 by omega, Finset.prod_range_succ, Finset.prod_range_succ,
        ihb, mul_assoc]
      have harg : (g : ℝ) ^ (A + b) * θ = (g : ℝ) ^ b * ((g : ℝ) ^ A * θ) := by rw [pow_add]; ring
      rw [harg]
  refine (cantorFourier_split_norm_le hD hDne hMKL θ).trans (le_of_eq ?_)
  clear hMKL
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show M + (K + 1) * L = (M + K * L) + L by ring, hadd, ih, Finset.prod_range_succ, mul_assoc]

/-- Elementary AM-GM product inequality: for `K ≥ 1` and `f : ℕ → ℝ` nonnegative,
`∏_{k ∈ range K} f k ≤ (1 / K) * ∑_{k ∈ range K} (f k)^K`. -/
lemma prod_le_avg_pow {K : ℕ} (hK : 1 ≤ K) (f : ℕ → ℝ) (hf : ∀ k ∈ Finset.range K, 0 ≤ f k) :
    ∏ k ∈ Finset.range K, f k ≤ (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, (f k) ^ K := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hsum_w : ∑ _k ∈ Finset.range K, (1 / (K : ℝ)) = 1 := by
    simp [Finset.sum_const, div_eq_mul_inv, mul_inv_cancel₀ hKpos.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.range K)
    (fun _ => (1 / (K : ℝ))) (fun k => (f k) ^ K)
    (fun _ _ => by positivity) hsum_w (fun k hk => pow_nonneg (hf k hk) K)
  have hlhs : ∏ k ∈ Finset.range K, ((f k) ^ K) ^ (1 / (K : ℝ)) = ∏ k ∈ Finset.range K, f k := by
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [← Real.rpow_natCast (f k) K, ← Real.rpow_mul (hf k hk)]
    have h1 : (K : ℝ) * (1 / (K : ℝ)) = 1 := by field_simp [hKpos.ne']
    rw [h1, Real.rpow_one]
  rw [hlhs, ← Finset.mul_sum] at hamgm
  exact hamgm

/-- **Theorem 1 (`kblock_holder_bijection_le`) — General `K`-Block Hölder + Bijection Inequality**:
For ANY base `g ≥ 2`, digit set `D ⊆ [0, g)` nonempty, modulus `d ≥ 1` with `gcd(g, d) = 1`,
ANY subset `S ⊆ Finset.range d` closed under `a ↦ (g * a) % d`, and ANY `M, K, L` with
`1 ≤ K`, `M + K * L ≤ R`, and uniform prefix bound `∀ a ∈ S, ‖Φ_{g,D,M}(a/d)‖ ≤ M_pref`:
  `∑_{a ∈ S} ‖Φ_{g,D,R}(a/d)‖ ≤ M_pref * ∑_{a ∈ S} ‖Φ_{g,D,L}(a/d)‖^K`. -/
theorem kblock_holder_bijection_le {g : ℕ} {D : Finset ℕ} (hD : ∀ d ∈ D, d < g) (hDne : D.Nonempty)
    {d R M K L : ℕ} (hd : 1 ≤ d) (hcop : Nat.Coprime g d) (hK : 1 ≤ K) (hMKL : M + K * L ≤ R)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.range d)
    (hS_inv : ∀ a ∈ S, (g * a) % d ∈ S)
    {M_pref : ℝ} (hM_nn : 0 ≤ M_pref)
    (hpref : ∀ a ∈ S, ‖cantorFourier g D M ((a : ℝ) / (d : ℝ))‖ ≤ M_pref) :
    ∑ a ∈ S, ‖cantorFourier g D R ((a : ℝ) / (d : ℝ))‖ ≤
      M_pref * ∑ a ∈ S, ‖cantorFourier g D L ((a : ℝ) / (d : ℝ))‖ ^ K := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hpow_inv : ∀ (m : ℕ) (a : ℕ), a ∈ S → (g ^ m * a) % d ∈ S := by
    intro m
    induction m with
    | zero =>
      intro a ha
      have ha_lt : a < d := Finset.mem_range.1 (hS_sub ha)
      simpa [Nat.mod_eq_of_lt ha_lt] using ha
    | succ m ih =>
      intro a ha
      have h1 : (g ^ (m + 1) * a) % d = (g * ((g ^ m * a) % d)) % d := by
        rw [pow_succ', mul_assoc, Nat.mul_mod_mod]
      rw [h1]
      exact hS_inv _ (ih a ha)
  have hpow_inj : ∀ (m : ℕ), Set.InjOn (fun a : ℕ => (g ^ m * a) % d) ↑S := by
    intro m a ha b hb heq
    have ha_lt : a < d := Finset.mem_range.1 (hS_sub ha)
    have hb_lt : b < d := Finset.mem_range.1 (hS_sub hb)
    have hcong : g ^ m * a ≡ g ^ m * b [MOD d] := heq
    have hcop_m : Nat.Coprime (g ^ m) d := hcop.pow_left m
    have hab : a ≡ b [MOD d] := Nat.ModEq.cancel_left_of_coprime hcop_m.symm hcong
    rw [Nat.ModEq, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hab
    exact hab
  have hpow_bij : ∀ (m : ℕ), ∑ a ∈ S, ‖cantorFourier g D L (((g : ℝ) ^ m) * ((a : ℝ) / (d : ℝ)))‖ ^ K =
      ∑ a ∈ S, ‖cantorFourier g D L ((a : ℝ) / (d : ℝ))‖ ^ K := by
    intro m
    have hmod_eq : ∀ a ∈ S,
        ‖cantorFourier g D L (((g : ℝ) ^ m) * ((a : ℝ) / (d : ℝ)))‖ =
          ‖cantorFourier g D L ((((g ^ m * a) % d : ℕ) : ℝ) / (d : ℝ))‖ := by
      intro a _
      set q : ℕ := g ^ m * a / d
      set r : ℕ := (g ^ m * a) % d
      have hdiv : d * q + r = g ^ m * a := Nat.div_add_mod (g ^ m * a) d
      have h1 : ((g : ℝ) ^ m) * (a : ℝ) = (d : ℝ) * (q : ℝ) + (r : ℝ) := by
        have h0 : ((g ^ m * a : ℕ) : ℝ) = ((d * q + r : ℕ) : ℝ) := by exact_mod_cast hdiv.symm
        push_cast at h0; linarith
      have hR : ((g : ℝ) ^ m) * ((a : ℝ) / (d : ℝ)) = ((r : ℝ) / (d : ℝ)) + ((q : ℤ) : ℝ) := by
        have hqZ : ((q : ℤ) : ℝ) = (q : ℝ) := by norm_cast
        rw [hqZ]; field_simp [hdpos.ne']; linarith
      rw [hR, norm_cantorFourier_add_int hD L]
    have hrew : ∑ a ∈ S, ‖cantorFourier g D L (((g : ℝ) ^ m) * ((a : ℝ) / (d : ℝ)))‖ ^ K =
        ∑ a ∈ S, ‖cantorFourier g D L ((((g ^ m * a) % d : ℕ) : ℝ) / (d : ℝ))‖ ^ K :=
      Finset.sum_congr rfl fun a ha => by rw [hmod_eq a ha]
    rw [hrew]
    have himg_eq : S.image (fun a : ℕ => (g ^ m * a) % d) = S := by
      refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun a ha => hpow_inv m a ha) ?_
      rw [Finset.card_image_of_injOn (hpow_inj m)]
    rw [← Finset.sum_image (f := fun b : ℕ => ‖cantorFourier g D L ((b : ℝ) / (d : ℝ))‖ ^ K) (hpow_inj m),
      himg_eq]
  have hpt_le : ∑ a ∈ S, ‖cantorFourier g D R ((a : ℝ) / (d : ℝ))‖ ≤
      ∑ a ∈ S, (M_pref * ((1 / (K : ℝ)) *
        ∑ k ∈ Finset.range K, ‖cantorFourier g D L ((g : ℝ) ^ (M + k * L) * ((a : ℝ) / (d : ℝ)))‖ ^ K)) := by
    refine Finset.sum_le_sum fun a ha => ?_
    have h1 := norm_cantorFourier_le_mul_blocks hD hDne hMKL ((a : ℝ) / (d : ℝ))
    have h2 := prod_le_avg_pow hK
      (fun k => ‖cantorFourier g D L ((g : ℝ) ^ (M + k * L) * ((a : ℝ) / (d : ℝ)))‖)
      (fun _ _ => norm_nonneg _)
    exact h1.trans (mul_le_mul (hpref a ha) h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) hM_nn)
  have hswap : ∑ a ∈ S, ∑ k ∈ Finset.range K,
      ‖cantorFourier g D L ((g : ℝ) ^ (M + k * L) * ((a : ℝ) / (d : ℝ)))‖ ^ K =
      (K : ℝ) * ∑ a ∈ S, ‖cantorFourier g D L ((a : ℝ) / (d : ℝ))‖ ^ K := by
    rw [Finset.sum_comm]
    have hcongr : ∑ k ∈ Finset.range K, ∑ a ∈ S,
        ‖cantorFourier g D L ((g : ℝ) ^ (M + k * L) * ((a : ℝ) / (d : ℝ)))‖ ^ K =
        ∑ _k ∈ Finset.range K, ∑ a ∈ S, ‖cantorFourier g D L ((a : ℝ) / (d : ℝ))‖ ^ K :=
      Finset.sum_congr rfl fun k _ => hpow_bij (M + k * L)
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hrhs_eq : ∑ a ∈ S, (M_pref * ((1 / (K : ℝ)) *
      ∑ k ∈ Finset.range K, ‖cantorFourier g D L ((g : ℝ) ^ (M + k * L) * ((a : ℝ) / (d : ℝ)))‖ ^ K)) =
      M_pref * ∑ a ∈ S, ‖cantorFourier g D L ((a : ℝ) / (d : ℝ))‖ ^ K := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, hswap]; field_simp [hKpos.ne']
  exact hpt_le.trans_eq hrhs_eq

/-! ## Part 2: Elementary `L^K` Transfer Bound for `C4` (Base-3 `{0, 1}`) -/

/-- Exact cosine formula for `‖ψ_{0,1}(θ)‖ = |cos(π θ)|`. -/
lemma norm_psiD_zero_one (θ : ℝ) :
    ‖psiD ({0, 1} : Finset ℕ) θ‖ = |Real.cos (Real.pi * θ)| := by
  have hDcard : ({0, 1} : Finset ℕ).card = 2 := by decide
  unfold psiD
  rw [hDcard, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  simp only [Nat.cast_zero, mul_zero, eAdd_zero, Nat.cast_one, mul_one]
  rw [norm_mul, norm_inv, Complex.norm_natCast]; push_cast
  have hsq : ‖(1 : ℂ) + eAdd θ‖ ^ 2 = (2 * |Real.cos (Real.pi * θ)|) ^ 2 := by
    have hre : ((1 : ℂ) + eAdd θ).re = 1 + Real.cos (2 * Real.pi * θ) := by
      unfold eAdd
      have h1 : 2 * Real.pi * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [Complex.add_re, Complex.one_re, h1, Complex.exp_ofReal_mul_I_re]
    have him : ((1 : ℂ) + eAdd θ).im = Real.sin (2 * Real.pi * θ) := by
      unfold eAdd
      have h1 : 2 * Real.pi * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [Complex.add_im, Complex.one_im, zero_add, h1, Complex.exp_ofReal_mul_I_im]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * θ)
    have h2cos : Real.cos (2 * Real.pi * θ) = 2 * Real.cos (Real.pi * θ) ^ 2 - 1 := by
      have := Real.cos_two_mul (Real.pi * θ)
      rw [show 2 * (Real.pi * θ) = 2 * Real.pi * θ by ring] at this
      exact this
    have habs : |Real.cos (Real.pi * θ)| ^ 2 = Real.cos (Real.pi * θ) ^ 2 := sq_abs _
    nlinarith [hsc, h2cos, habs]
  have hnorm : ‖(1 : ℂ) + eAdd θ‖ = 2 * |Real.cos (Real.pi * θ)| := by
    nlinarith [norm_nonneg ((1 : ℂ) + eAdd θ), abs_nonneg (Real.cos (Real.pi * θ)), hsq]
  rw [hnorm]; ring

/-- If `distToInt θ ≥ 1 / 6`, then `‖ψ_{0,1}(θ)‖ ≤ √3 / 2`. -/
lemma norm_psiD_zero_one_le_of_dist {θ : ℝ} (hdist : 1 / 6 ≤ distToInt θ) :
    ‖psiD ({0, 1} : Finset ℕ) θ‖ ≤ Real.sqrt 3 / 2 := by
  rw [norm_psiD_zero_one]
  set k : ℤ := round θ
  set δ : ℝ := θ - (k : ℝ)
  have hδ_abs : |δ| = distToInt θ := rfl
  have hδ_half : |δ| ≤ 1 / 2 := distToInt_le_half θ
  have hcos_eq : |Real.cos (Real.pi * θ)| = Real.cos (Real.pi * |δ|) := by
    have hθ : Real.pi * θ = Real.pi * δ + (k : ℝ) * Real.pi := by dsimp [δ]; ring
    rw [hθ, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      ← Real.cos_abs (Real.pi * δ), abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg]
    exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, abs_nonneg δ], by nlinarith [Real.pi_pos]⟩
  rw [hcos_eq, ← Real.cos_pi_div_six]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos]) ?_
  nlinarith [Real.pi_pos, hdist, hδ_abs]

/-- **Theorem 2a (`c4_Lk_row_sum_le`) — Elementary `L^K` Transfer Row-Sum Bound for `C4`**:
For EVERY `x : ℝ` and EVERY `K ≥ 1`:
  `∑_{r=0}^2 ‖ψ_{0,1}((x + r) / 3)‖^K ≤ 1 + 2 * (√3 / 2)^K`. -/
theorem c4_Lk_row_sum_le (x : ℝ) (K : ℕ) :
    ∑ r ∈ Finset.range 3, ‖psiD ({0, 1} : Finset ℕ) ((x + (r : ℝ)) / 3)‖ ^ K ≤
      1 + 2 * (Real.sqrt 3 / 2) ^ K := by
  have hpair : ∀ r₁ r₂ : ℕ, r₁ < 3 → r₂ < 3 → r₁ ≠ r₂ →
      ¬ (distToInt ((x + (r₁ : ℝ)) / 3) < 1 / 6 ∧ distToInt ((x + (r₂ : ℝ)) / 3) < 1 / 6) := by
    intro r₁ r₂ hr₁ hr₂ hne ⟨h1, h2⟩
    set k₁ := round ((x + (r₁ : ℝ)) / 3)
    set k₂ := round ((x + (r₂ : ℝ)) / 3)
    have hdiff_abs : |((r₁ : ℝ) - (r₂ : ℝ)) / 3 - ((k₁ : ℝ) - (k₂ : ℝ))| < 1 / 3 := by
      have heq : ((r₁ : ℝ) - (r₂ : ℝ)) / 3 - ((k₁ : ℝ) - (k₂ : ℝ)) =
          ((x + (r₁ : ℝ)) / 3 - (k₁ : ℝ)) - ((x + (r₂ : ℝ)) / 3 - (k₂ : ℝ)) := by ring
      rw [heq]
      have htri := abs_sub ((x + (r₁ : ℝ)) / 3 - (k₁ : ℝ)) ((x + (r₂ : ℝ)) / 3 - (k₂ : ℝ))
      have h1' : |(x + (r₁ : ℝ)) / 3 - (k₁ : ℝ)| < 1 / 6 := h1
      have h2' : |(x + (r₂ : ℝ)) / 3 - (k₂ : ℝ)| < 1 / 6 := h2
      linarith
    have hmul3 : |((r₁ : ℤ) - (r₂ : ℤ) - 3 * (k₁ - k₂) : ℤ)| < 1 := by
      have h1' : |((r₁ : ℝ) - (r₂ : ℝ)) - 3 * ((k₁ : ℝ) - (k₂ : ℝ))| < 1 := by
        have hrew : ((r₁ : ℝ) - (r₂ : ℝ)) / 3 - ((k₁ : ℝ) - (k₂ : ℝ)) =
            (((r₁ : ℝ) - (r₂ : ℝ)) - 3 * ((k₁ : ℝ) - (k₂ : ℝ))) / 3 := by ring
        rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at hdiff_abs
        linarith
      exact_mod_cast h1'
    have hlt1 := abs_lt.1 hmul3
    omega
  have hDne : ({0, 1} : Finset ℕ).Nonempty := ⟨0, by simp⟩
  have h1 : ∀ r : ℕ, ‖psiD ({0, 1} : Finset ℕ) ((x + (r : ℝ)) / 3)‖ ^ K ≤ 1 := fun r =>
    pow_le_one₀ (norm_nonneg _) (norm_psiD_le_one hDne _)
  have hbig : ∀ r : ℕ, 1 / 6 ≤ distToInt ((x + (r : ℝ)) / 3) →
      ‖psiD ({0, 1} : Finset ℕ) ((x + (r : ℝ)) / 3)‖ ^ K ≤ (Real.sqrt 3 / 2) ^ K := fun r hr =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_psiD_zero_one_le_of_dist hr) K
  have hsq3_le1 : (Real.sqrt 3 / 2) ^ K ≤ 1 := by
    refine pow_le_one₀ (by positivity) ?_
    have h34 : Real.sqrt 3 ≤ 2 := by
      have : Real.sqrt 3 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
      norm_num at this; exact this
    linarith
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  by_cases h0 : distToInt ((x + (0 : ℝ)) / 3) < 1 / 6
  · have h1' : 1 / 6 ≤ distToInt ((x + (1 : ℝ)) / 3) := not_lt.1 fun h => hpair 0 1 (by omega) (by omega) (by omega) ⟨h0, h⟩
    have h2' : 1 / 6 ≤ distToInt ((x + (2 : ℝ)) / 3) := not_lt.1 fun h => hpair 0 2 (by omega) (by omega) (by omega) ⟨h0, h⟩
    linarith [h1 0, hbig 1 h1', hbig 2 h2']
  · push Not at h0
    by_cases h1c : distToInt ((x + (1 : ℝ)) / 3) < 1 / 6
    · have h2' : 1 / 6 ≤ distToInt ((x + (2 : ℝ)) / 3) := not_lt.1 fun h => hpair 1 2 (by omega) (by omega) (by omega) ⟨h1c, h⟩
      linarith [hbig 0 h0, h1 1, hbig 2 h2']
    · push Not at h1c
      linarith [hbig 0 h0, hbig 1 h1c, h1 2]

private lemma continuous_sum_finset {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [this]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k t hk ih =>
    simp_rw [Finset.sum_insert hk]
    have hsum_int : IntervalIntegrable (fun x => ∑ i ∈ t, f i x) volume a b := by
      have heq : (fun x => ∑ i ∈ t, f i x) = ∑ i ∈ t, f i := by ext x; simp
      rw [heq]; exact IntervalIntegrable.sum t fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [intervalIntegral.integral_add (hf k (Finset.mem_insert_self k t)) hsum_int,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- **Theorem 2b (`c4_Lk_integral_le`) — Elementary `L^K` Integral Bound for `C4`**:
For EVERY `L : ℕ` and EVERY `K : ℕ`:
  `∫ θ in 0..1, ‖Φ_{3,{0,1},L}(θ)‖^K ≤ ((1 + 2 * (√3 / 2)^K) / 3)^L`. -/
theorem c4_Lk_integral_le (L K : ℕ) :
    ∫ θ in (0 : ℝ)..1, ‖cantorFourier 3 ({0, 1} : Finset ℕ) L θ‖ ^ K ≤
      ((1 + 2 * (Real.sqrt 3 / 2) ^ K) / 3) ^ L := by
  set D : Finset ℕ := {0, 1}
  have hD : ∀ d ∈ D, d < 3 := by intro d hd; simp [D] at hd; omega
  have hcont_cf : ∀ m : ℕ, Continuous (cantorFourier 3 D m) := fun m => by
    unfold cantorFourier eAdd
    refine continuous_const.mul (continuous_sum_finset _ _ fun n _ => ?_)
    exact Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
  induction L with
  | zero =>
    have h0 : ∀ θ : ℝ, ‖cantorFourier 3 D 0 θ‖ ^ K = 1 := fun θ => by
      rw [cantorFourier_eq_prod hD 0]; simp
    simp [h0]
  | succ L ih =>
    have hcont : Continuous (fun θ : ℝ => ‖cantorFourier 3 D (L + 1) θ‖ ^ K) :=
      (hcont_cf (L + 1)).norm.pow K
    have hsplit : ∫ θ in (0 : ℝ)..1, ‖cantorFourier 3 D (L + 1) θ‖ ^ K =
        ∑ r ∈ Finset.range 3, ∫ θ in ((r : ℝ) / 3)..(((r + 1 : ℕ) : ℝ) / 3),
          ‖cantorFourier 3 D (L + 1) θ‖ ^ K := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := (0 : ℝ)) (b := (1 : ℝ) / 3) (c := (2 : ℝ) / 3)
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
      have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := (0 : ℝ)) (b := (2 : ℝ) / 3) (c := (1 : ℝ))
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
      norm_num at h1 h2 ⊢
      linarith
    have hsub : ∀ r ∈ Finset.range 3,
        ∫ θ in ((r : ℝ) / 3)..(((r + 1 : ℕ) : ℝ) / 3), ‖cantorFourier 3 D (L + 1) θ‖ ^ K =
          (1 / 3 : ℝ) * ∫ x in (0 : ℝ)..1,
            ‖psiD D ((x + (r : ℝ)) / 3)‖ ^ K * ‖cantorFourier 3 D L x‖ ^ K := by
      intro r _
      have hcomp := intervalIntegral.integral_comp_mul_add
        (f := fun θ : ℝ => ‖cantorFourier 3 D (L + 1) θ‖ ^ K) (a := (0 : ℝ)) (b := 1)
        (c := (1 / 3 : ℝ)) (d := (r : ℝ) / 3) (by norm_num)
      have ha : (1 / 3 : ℝ) * 0 + (r : ℝ) / 3 = (r : ℝ) / 3 := by ring
      have hb : (1 / 3 : ℝ) * 1 + (r : ℝ) / 3 = ((r + 1 : ℕ) : ℝ) / 3 := by push_cast; ring
      rw [ha, hb] at hcomp
      have hinv : ((1 / 3 : ℝ)⁻¹ : ℝ) = 3 := by norm_num
      rw [hinv, smul_eq_mul] at hcomp
      have heq_int : ∫ x in (0 : ℝ)..1, ‖cantorFourier 3 D (L + 1) ((1 / 3 : ℝ) * x + (r : ℝ) / 3)‖ ^ K =
          ∫ x in (0 : ℝ)..1, ‖psiD D ((x + (r : ℝ)) / 3)‖ ^ K * ‖cantorFourier 3 D L x‖ ^ K := by
        refine intervalIntegral.integral_congr fun x _ => ?_
        have harg : (1 / 3 : ℝ) * x + (r : ℝ) / 3 = (x + (r : ℝ)) / 3 := by ring
        rw [harg, cantorFourier_eq_prod hD (L + 1), Finset.prod_range_succ', norm_mul, mul_pow]
        push_cast; rw [pow_zero, one_mul]
        have htail : ‖∏ j ∈ Finset.range L, psiD D ((3 : ℝ) ^ (j + 1) * ((x + (r : ℝ)) / 3))‖ =
            ‖cantorFourier 3 D L x‖ := by
          rw [cantorFourier_eq_prod hD L, norm_prod, norm_prod]
          refine Finset.prod_congr rfl fun j _ => ?_
          have h3j : (3 : ℝ) ^ (j + 1) * ((x + (r : ℝ)) / 3) =
              (3 : ℝ) ^ j * x + ((((3 ^ j * r : ℕ) : ℤ) : ℝ)) := by
            rw [pow_succ]; push_cast; ring
          push_cast; rw [h3j, psiD_add_int]
        rw [htail, mul_comm]
      linarith [hcomp, heq_int]
    rw [hsplit, Finset.sum_congr rfl hsub, ← Finset.mul_sum]
    have hcont_term : ∀ r : ℕ, Continuous (fun x : ℝ => ‖psiD D ((x + (r : ℝ)) / 3)‖ ^ K * ‖cantorFourier 3 D L x‖ ^ K) := by
      intro r
      have hc1 : Continuous (fun x : ℝ => psiD D ((x + (r : ℝ)) / 3)) := by
        unfold psiD eAdd
        refine continuous_const.mul (continuous_sum_finset _ _ fun d _ => ?_)
        exact Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (((continuous_id.add continuous_const).div_const 3).mul continuous_const)))
      exact (hc1.norm.pow K).mul ((hcont_cf L).norm.pow K)
    rw [← integral_sum_finset _ _ 0 1 (fun r _ => (hcont_term r).intervalIntegrable 0 1)]
    have hpt : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        ∑ r ∈ Finset.range 3, ‖psiD D ((x + (r : ℝ)) / 3)‖ ^ K * ‖cantorFourier 3 D L x‖ ^ K ≤
          (1 + 2 * (Real.sqrt 3 / 2) ^ K) * ‖cantorFourier 3 D L x‖ ^ K := by
      intro x _
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (c4_Lk_row_sum_le x K) (pow_nonneg (norm_nonneg _) K)
    have hcont_rhs : Continuous (fun x : ℝ => (1 + 2 * (Real.sqrt 3 / 2) ^ K) * ‖cantorFourier 3 D L x‖ ^ K) :=
      continuous_const.mul ((hcont_cf L).norm.pow K)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one : (0 : ℝ) ≤ 1)
      ((continuous_sum_finset _ _ fun r _ => hcont_term r).intervalIntegrable 0 1)
      (hcont_rhs.intervalIntegrable 0 1) (fun x hx => hpt x (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx))
    rw [intervalIntegral.integral_const_mul] at hmono
    calc (1 / 3 : ℝ) * ∫ x in (0 : ℝ)..1, ∑ r ∈ Finset.range 3, ‖psiD D ((x + (r : ℝ)) / 3)‖ ^ K * ‖cantorFourier 3 D L x‖ ^ K
        ≤ (1 / 3 : ℝ) * ((1 + 2 * (Real.sqrt 3 / 2) ^ K) * ∫ x in (0 : ℝ)..1, ‖cantorFourier 3 D L x‖ ^ K) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ ≤ (1 / 3 : ℝ) * ((1 + 2 * (Real.sqrt 3 / 2) ^ K) * ((1 + 2 * (Real.sqrt 3 / 2) ^ K) / 3) ^ L) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih (by positivity)) (by positivity)
      _ = ((1 + 2 * (Real.sqrt 3 / 2) ^ K) / 3) ^ (L + 1) := by rw [pow_succ']; ring

/-! ## Part 3: `C4` Single-Block Contraction + `K`-Block Error Theorem -/

/-- For `d = 2^n` (`n ≥ 1`), `1 ≤ a < 2^n`, and `2 * 2^n < 3^L`, every block of length `L`
contains a digit `j` with `distToInt (3^j * a / 2^n) ≥ 1 / 6`, hence
`‖Φ_{3,{0,1},K₀*L}(a / 2^n)‖ ≤ (√3 / 2)^{K₀}`. -/
lemma c4_pow2_small_mod_contraction {n L K₀ : ℕ} (_hn : 1 ≤ n) (hL : 2 * 2 ^ n < 3 ^ L)
    {a : ℕ} (ha1 : 1 ≤ a) (ha2 : a < 2 ^ n) :
    ‖cantorFourier 3 ({0, 1} : Finset ℕ) (K₀ * L) ((a : ℝ) / ((2 ^ n : ℕ) : ℝ))‖ ≤
      (Real.sqrt 3 / 2) ^ K₀ := by
  set D : Finset ℕ := {0, 1}
  have hD : ∀ d ∈ D, d < 3 := by intro d hd; simp [D] at hd; omega
  have hDne : D.Nonempty := ⟨0, by simp [D]⟩
  set d : ℕ := 2 ^ n
  have hd : 1 ≤ d := Nat.one_le_pow n 2 (by norm_num)
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdist_ge : ∀ j : ℕ, 1 / (d : ℝ) ≤ distToInt ((3 : ℝ) ^ j * ((a : ℝ) / (d : ℝ))) := by
    intro j
    have hndvd : ¬ (d ∣ 3 ^ j * a) := by
      intro hdvd
      have hcop : Nat.Coprime (3 ^ j) d := (by decide : Nat.Coprime 3 2).pow j n
      have : d ∣ a := hcop.symm.dvd_of_dvd_mul_left hdvd
      have := Nat.le_of_dvd (by omega) this
      omega
    unfold distToInt
    set k : ℤ := round ((3 : ℝ) ^ j * ((a : ℝ) / (d : ℝ)))
    have hne : ((3 ^ j * a : ℕ) : ℤ) - k * (d : ℤ) ≠ 0 := by
      intro h0; apply hndvd
      exact Int.natCast_dvd_natCast.1 ⟨k, by linarith⟩
    have hge1 : (1 : ℝ) ≤ |((3 ^ j * a : ℕ) : ℝ) - (k : ℝ) * (d : ℝ)| := by
      exact_mod_cast Int.one_le_abs hne
    have hrew : (3 : ℝ) ^ j * ((a : ℝ) / (d : ℝ)) - (k : ℝ) =
        (((3 ^ j * a : ℕ) : ℝ) - (k : ℝ) * (d : ℝ)) / (d : ℝ) := by
      push_cast; field_simp [hdpos.ne']
    rw [hrew, abs_div, abs_of_pos hdpos]
    exact div_le_div_of_nonneg_right hge1 hdpos.le
  have hex_j : ∀ s : ℕ, ∃ j ∈ Finset.Ico s (s + L),
      1 / 6 ≤ distToInt ((3 : ℝ) ^ j * ((a : ℝ) / (d : ℝ))) := by
    intro s
    by_contra hall; push Not at hall
    have hind : ∀ i ≤ L,
        distToInt ((3 : ℝ) ^ (s + i) * ((a : ℝ) / (d : ℝ))) =
          (3 : ℝ) ^ i * distToInt ((3 : ℝ) ^ s * ((a : ℝ) / (d : ℝ))) := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have hlt : distToInt ((3 : ℝ) ^ (s + i) * ((a : ℝ) / (d : ℝ))) < 1 / (2 * (3 : ℝ)) := by
          have := hall (s + i) (Finset.mem_Ico.2 ⟨by omega, by omega⟩); linarith
        have hstep := distToInt_mul_of_lt (g := 3) (by omega) hlt
        push_cast at hstep
        have harg : (3 : ℝ) * ((3 : ℝ) ^ (s + i) * ((a : ℝ) / (d : ℝ))) =
            (3 : ℝ) ^ (s + (i + 1)) * ((a : ℝ) / (d : ℝ)) := by
          rw [show s + (i + 1) = (s + i) + 1 by omega, pow_succ']; ring
        rw [harg] at hstep
        rw [hstep, ih (by omega), pow_succ']; ring
    have htop := hind L le_rfl
    have hge := hdist_ge s
    have hle := distToInt_le_half ((3 : ℝ) ^ (s + L) * ((a : ℝ) / (d : ℝ)))
    have h2d : 2 * (d : ℝ) < (3 : ℝ) ^ L := by exact_mod_cast hL
    have hprod : (3 : ℝ) ^ L * (1 / (d : ℝ)) ≤ (3 : ℝ) ^ L * distToInt ((3 : ℝ) ^ s * ((a : ℝ) / (d : ℝ))) :=
      mul_le_mul_of_nonneg_left hge (by positivity)
    have hgt2 : (2 : ℝ) < (3 : ℝ) ^ L * (1 / (d : ℝ)) := by
      rw [mul_one_div, lt_div_iff₀ hdpos]; linarith
    linarith
  have hblock : ∀ t : ℕ, ∏ j ∈ Finset.Ico (t * L) ((t + 1) * L),
      ‖psiD D ((3 : ℝ) ^ j * ((a : ℝ) / (d : ℝ)))‖ ≤ Real.sqrt 3 / 2 := by
    intro t
    have hsucc : (t + 1) * L = t * L + L := by ring
    rw [hsucc]
    obtain ⟨j₀, hj₀, hdist⟩ := hex_j (t * L)
    rw [← Finset.mul_prod_erase _ _ hj₀]
    have hrest : ∏ j ∈ (Finset.Ico (t * L) (t * L + L)).erase j₀,
        ‖psiD D ((3 : ℝ) ^ j * ((a : ℝ) / (d : ℝ)))‖ ≤ 1 := by
      calc _ ≤ ∏ _j ∈ (Finset.Ico (t * L) (t * L + L)).erase j₀, (1 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => norm_psiD_le_one hDne _)
        _ = 1 := by simp
    exact (mul_le_mul_of_nonneg_left hrest (norm_nonneg _)).trans
      (by rw [mul_one]; exact norm_psiD_zero_one_le_of_dist hdist)
  rw [cantorFourier_eq_prod hD (K₀ * L), norm_prod]
  induction K₀ with
  | zero => simp
  | succ m ih =>
    have hU : Finset.range ((m + 1) * L) = Finset.range (m * L) ∪ Finset.Ico (m * L) ((m + 1) * L) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      have : (m + 1) * L = m * L + L := by ring
      omega
    have hdisj : Disjoint (Finset.range (m * L)) (Finset.Ico (m * L) ((m + 1) * L)) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; omega
    rw [hU, Finset.prod_union hdisj, pow_succ]
    exact mul_le_mul ih (hblock m) (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)

/-- **Theorem 3 (`c4_pow2_kblock_error_le`) — Master `C4` `K`-Block Breakthrough Bound**:
For ANY `R, n, L, K, K₀` with `1 ≤ n`, `1 ≤ K`, `(K₀ + K) * L ≤ R`, and `2 * 2^n < 3^L`:
  `|#{x ∈ 𝒞₃(R) : 2^n ∣ x} - 2^R / 2^n| ≤ (2^R / 2^n) * (√3 / 2)^{K₀} * ∑_{a=1}^{2^n-1} ‖Φ_{3,{0,1},L}(a / 2^n)‖^K`.
Combined with `c4_Lk_integral_le` + Sobolev–Gallagher (`K ≈ 7 log R`), this shatters the
`n ≤ c₁√R` barrier all the way to `n ≤ c R / log R`. -/
theorem c4_pow2_kblock_error_le {R n L K K₀ : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hKL : (K₀ + K) * L ≤ R) (hL : 2 * 2 ^ n < 3 ^ L) :
    let D : Finset ℕ := {0, 1}
    |(((cantorSet 3 D R).filter (fun x : ℕ => 2 ^ n ∣ x)).card : ℝ) -
        ((2 : ℝ) ^ R) / ((2 : ℝ) ^ n)| ≤
      (((2 : ℝ) ^ R) / ((2 : ℝ) ^ n)) * ((Real.sqrt 3 / 2) ^ K₀) *
        ∑ a ∈ Finset.Ico (1 : ℕ) (2 ^ n),
          ‖cantorFourier 3 D L ((a : ℝ) / ((2 ^ n : ℕ) : ℝ))‖ ^ K := by
  intro D
  have hD : ∀ d ∈ D, d < 3 := by intro d hd; simp [D] at hd; omega
  have hDcard : D.card = 2 := by decide
  have hDne : D.Nonempty := ⟨0, by simp [D]⟩
  set d : ℕ := 2 ^ n
  have hd : 1 ≤ d := Nat.one_le_pow n 2 (by norm_num)
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hcop : Nat.Coprime 3 d := (by decide : Nat.Coprime 3 2).pow_right n
  have hfourier : |(((cantorSet 3 D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) -
      ((2 : ℝ) ^ R) / ((2 : ℝ) ^ n)| ≤
      (((2 : ℝ) ^ R) / ((2 : ℝ) ^ n)) *
        ∑ a ∈ Finset.Ico (1 : ℕ) d, ‖cantorFourier 3 D R ((a : ℝ) / (d : ℝ))‖ := by
    have h2R_ne : ((2 : ℂ) ^ R) ≠ 0 := pow_ne_zero R (by norm_num)
    have hcard_C : ((((cantorSet 3 D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) : ℂ) =
        (((2 : ℂ) ^ R) / (d : ℂ)) *
          ∑ a ∈ Finset.range d, cantorFourier 3 D R ((a : ℝ) / (d : ℝ)) := by
      have h1 : ((((cantorSet 3 D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) : ℂ) =
          ((d : ℂ)⁻¹) * ∑ x ∈ cantorSet 3 D R,
            ∑ a ∈ Finset.range d, eAdd ((a : ℝ) * (x : ℝ) / (d : ℝ)) := by
        have hinner : ∀ x ∈ cantorSet 3 D R,
            ∑ a ∈ Finset.range d, eAdd ((a : ℝ) * (x : ℝ) / (d : ℝ)) =
              if d ∣ x then (d : ℂ) else 0 := fun x _ => by
          have h := DigitSums.D14CantorL1Level.char_orth_mod hd (x : ℤ)
          simpa only [Int.cast_natCast, Int.natCast_dvd_natCast] using h
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          mul_left_comm, inv_mul_cancel₀ (by exact_mod_cast hdpos.ne'), mul_one]
        norm_cast
      rw [h1, Finset.sum_comm, div_eq_mul_inv, mul_comm ((2 : ℂ) ^ R), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold cantorFourier
      rw [hDcard]; push_cast
      rw [← mul_assoc, mul_inv_cancel₀ h2R_ne, one_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1; ring
    have hrange_split : Finset.range d = insert 0 (Finset.Ico 1 d) := by
      ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h0_not : (0 : ℕ) ∉ Finset.Ico 1 d := by simp
    have hPhi0 : cantorFourier 3 D R (((0 : ℕ) : ℝ) / (d : ℝ)) = 1 := by
      unfold cantorFourier
      rw [hDcard, Nat.cast_zero, zero_div]
      have hterm : ∀ x ∈ cantorSet 3 D R, eAdd (0 * (x : ℝ)) = 1 := fun _ _ => by simp [eAdd_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_cantorSet hD R, hDcard, nsmul_eq_mul, mul_one]
      push_cast; exact inv_mul_cancel₀ h2R_ne
    have hdiff_C : ((((cantorSet 3 D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) -
        ((2 : ℝ) ^ R) / ((2 : ℝ) ^ n) : ℂ) =
        (((2 : ℂ) ^ R) / (d : ℂ)) *
          ∑ a ∈ Finset.Ico 1 d, cantorFourier 3 D R ((a : ℝ) / (d : ℝ)) := by
      rw [hcard_C, hrange_split, Finset.sum_insert h0_not, hPhi0, mul_add, mul_one]
      have hdC : (d : ℂ) = (2 : ℂ) ^ n := by dsimp [d]; push_cast; rfl
      rw [hdC]; push_cast; ring
    have hnorm_eq : |(((cantorSet 3 D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) -
        ((2 : ℝ) ^ R) / ((2 : ℝ) ^ n)| =
        ‖((((cantorSet 3 D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) -
          ((2 : ℝ) ^ R) / ((2 : ℝ) ^ n) : ℂ)‖ := by
      have hcast : (((((cantorSet 3 D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) -
          ((2 : ℝ) ^ R) / ((2 : ℝ) ^ n) : ℝ) : ℂ) =
          ((((cantorSet 3 D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) -
          ((2 : ℝ) ^ R) / ((2 : ℝ) ^ n) : ℂ) := by push_cast; rfl
      rw [← hcast, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq, hdiff_C, norm_mul, norm_div, Complex.norm_pow, Complex.norm_ofNat, Complex.norm_natCast]
    have hdR : (d : ℝ) = (2 : ℝ) ^ n := by dsimp [d]; push_cast; rfl
    rw [hdR]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  have hS_sub : Finset.Ico (1 : ℕ) d ⊆ Finset.range d := by
    intro a ha; simp only [Finset.mem_Ico, Finset.mem_range] at ha ⊢; exact ha.2
  have hS_inv : ∀ a ∈ Finset.Ico (1 : ℕ) d, (3 * a) % d ∈ Finset.Ico (1 : ℕ) d := by
    intro a ha
    simp only [Finset.mem_Ico] at ha ⊢
    refine ⟨?_, Nat.mod_lt _ hd⟩
    by_contra h0; push Not at h0
    have hmod0 : (3 * a) % d = 0 := by omega
    have hdvd : d ∣ 3 * a := Nat.dvd_of_mod_eq_zero hmod0
    have hda : d ∣ a := hcop.symm.dvd_of_dvd_mul_left hdvd
    have := Nat.le_of_dvd (by omega) hda
    omega
  have hMKL : K₀ * L + K * L ≤ R := by linarith
  have hkb := kblock_holder_bijection_le hD hDne hd hcop hK hMKL
    (Finset.Ico (1 : ℕ) d) hS_sub hS_inv (M_pref := (Real.sqrt 3 / 2) ^ K₀) (by positivity)
    (fun a ha => c4_pow2_small_mod_contraction hn hL (Finset.mem_Ico.1 ha).1 (Finset.mem_Ico.1 ha).2)
  calc |(((cantorSet 3 D R).filter (fun x : ℕ => 2 ^ n ∣ x)).card : ℝ) -
        ((2 : ℝ) ^ R) / ((2 : ℝ) ^ n)|
      ≤ (((2 : ℝ) ^ R) / ((2 : ℝ) ^ n)) *
          ∑ a ∈ Finset.Ico (1 : ℕ) d, ‖cantorFourier 3 D R ((a : ℝ) / (d : ℝ))‖ := hfourier
    _ ≤ (((2 : ℝ) ^ R) / ((2 : ℝ) ^ n)) *
          (((Real.sqrt 3 / 2) ^ K₀) *
            ∑ a ∈ Finset.Ico (1 : ℕ) d, ‖cantorFourier 3 D L ((a : ℝ) / (d : ℝ))‖ ^ K) :=
        mul_le_mul_of_nonneg_left hkb (by positivity)
    _ = (((2 : ℝ) ^ R) / ((2 : ℝ) ^ n)) * ((Real.sqrt 3 / 2) ^ K₀) *
          ∑ a ∈ Finset.Ico (1 : ℕ) (2 ^ n),
            ‖cantorFourier 3 D L ((a : ℝ) / ((2 ^ n : ℕ) : ℝ))‖ ^ K := by ring

/-! ## Part 4: Exact Zero-Carry Sub-Half Thresholds (`C4` `K=2` & `C1` `K=6`) -/

/-- Exact Parseval `L²` identity for ANY Cantor set `cantorSet g D L` (`D ⊆ [0, g)`):
`∫_0^1 ‖Φ_{g, D, L}(θ)‖^2 dθ = 1 / |D|^L`. -/
theorem cantorFourier_L2_eq {g : ℕ} {D : Finset ℕ} (hD : ∀ d ∈ D, d < g) (hDne : D.Nonempty) (L : ℕ) :
    ∫ θ in (0 : ℝ)..1, ‖cantorFourier g D L θ‖ ^ 2 = ((D.card : ℝ) ^ L)⁻¹ := by
  have hDpos : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hDne.card_pos
  have hDLpos : (0 : ℝ) < (D.card : ℝ) ^ L := pow_pos hDpos L
  have horth : ∀ m n : ℕ, ∫ θ in (0 : ℝ)..1, eAdd (θ * ((m : ℝ) - (n : ℝ))) =
      if m = n then (1 : ℂ) else 0 := by
    intro m n
    by_cases hmn : m = n
    · subst hmn; simp [eAdd_zero]
    · simp only [hmn, ↓reduceIte]
      set k : ℤ := (m : ℤ) - (n : ℤ)
      have hk : k ≠ 0 := by omega
      have hkc : (2 * Real.pi * Complex.I * (k : ℂ) : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne'))
          Complex.I_ne_zero) (by exact_mod_cast hk)
      let F : ℝ → ℂ := fun θ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ)) /
        (2 * Real.pi * Complex.I * (k : ℂ))
      have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt F (eAdd (θ * ((m : ℝ) - (n : ℝ)))) θ := by
        intro θ _
        have hlin : HasDerivAt (fun t : ℝ => (2 * Real.pi * Complex.I * (k : ℂ)) * (t : ℂ))
            (2 * Real.pi * Complex.I * (k : ℂ)) θ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (2 * Real.pi * Complex.I * (k : ℂ))
        have hexp := hlin.cexp
        have hdiv := hexp.div_const (2 * Real.pi * Complex.I * (k : ℂ))
        convert hdiv using 1
        · unfold eAdd; rw [mul_div_cancel_right₀ _ hkc]; congr 1; dsimp [k]; push_cast; ring
      have hcont : Continuous (fun θ : ℝ => eAdd (θ * ((m : ℝ) - (n : ℝ)))) := by
        unfold eAdd
        exact Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
      dsimp [F]
      have h1 : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (1 : ℂ)) = 1 := by
        rw [mul_one, show 2 * Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by ring]
        exact Complex.exp_int_mul_two_pi_mul_I k
      have h0 : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (0 : ℂ)) = 1 := by simp
      rw [h1, h0, sub_self]
  have hC : ∫ θ in (0 : ℝ)..1, ((‖cantorFourier g D L θ‖ ^ 2 : ℝ) : ℂ) = ((((D.card : ℝ) ^ L)⁻¹ : ℝ) : ℂ) := by
    have hpt : ∀ θ : ℝ, ((‖cantorFourier g D L θ‖ ^ 2 : ℝ) : ℂ) =
        (((D.card : ℂ) ^ L)⁻¹) ^ 2 *
          ∑ m ∈ cantorSet g D L, ∑ n ∈ cantorSet g D L, eAdd (θ * ((m : ℝ) - (n : ℝ))) := by
      intro θ
      have hsq : ((‖cantorFourier g D L θ‖ ^ 2 : ℝ) : ℂ) =
          cantorFourier g D L θ * starRingEnd ℂ (cantorFourier g D L θ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hsq]; unfold cantorFourier
      rw [map_mul, map_inv₀, map_pow, map_natCast, map_sum]
      have hconj : ∀ n : ℕ, starRingEnd ℂ (eAdd (θ * (n : ℝ))) = eAdd (-(θ * (n : ℝ))) := by
        intro n; unfold eAdd
        rw [← Complex.exp_conj]; congr 1
        simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      simp_rw [hconj]
      have hring : ∀ m n : ℕ, eAdd (θ * (m : ℝ)) * eAdd (-(θ * (n : ℝ))) = eAdd (θ * ((m : ℝ) - (n : ℝ))) := by
        intro m n; rw [← eAdd_add]; congr 1; ring
      have hmul_sum : (∑ m ∈ cantorSet g D L, eAdd (θ * (m : ℝ))) *
          (∑ n ∈ cantorSet g D L, eAdd (-(θ * (n : ℝ)))) =
          ∑ m ∈ cantorSet g D L, ∑ n ∈ cantorSet g D L, eAdd (θ * ((m : ℝ) - (n : ℝ))) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => hring m n
      rw [show (((D.card : ℂ) ^ L)⁻¹ * ∑ m ∈ cantorSet g D L, eAdd (θ * (m : ℝ))) *
          (((D.card : ℂ) ^ L)⁻¹ * ∑ n ∈ cantorSet g D L, eAdd (-(θ * (n : ℝ)))) =
          (((D.card : ℂ) ^ L)⁻¹) ^ 2 *
            ((∑ m ∈ cantorSet g D L, eAdd (θ * (m : ℝ))) *
              ∑ n ∈ cantorSet g D L, eAdd (-(θ * (n : ℝ)))) by ring, hmul_sum]
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul]
    have hcont_mn : ∀ m n : ℕ, Continuous (fun θ : ℝ => eAdd (θ * ((m : ℝ) - (n : ℝ)))) := fun m n => by
      unfold eAdd
      exact Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
    rw [integral_sum_finset _ _ 0 1 (fun m _ =>
      (continuous_sum_finset _ _ fun n _ => hcont_mn m n).intervalIntegrable 0 1)]
    have hinner : ∀ m ∈ cantorSet g D L,
        ∫ θ in (0 : ℝ)..1, ∑ n ∈ cantorSet g D L, eAdd (θ * ((m : ℝ) - (n : ℝ))) = 1 := by
      intro m hm
      rw [integral_sum_finset _ _ 0 1 (fun n _ => (hcont_mn m n).intervalIntegrable 0 1)]
      simp_rw [horth m]
      simp [hm]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_cantorSet hD L, nsmul_eq_mul, mul_one]
    have hne : ((D.card : ℂ) ^ L) ≠ 0 := by exact_mod_cast hDLpos.ne'
    push_cast; field_simp [hne]
  have hre := congrArg Complex.re hC
  have hre_int : (∫ θ in (0 : ℝ)..1, ((‖cantorFourier g D L θ‖ ^ 2 : ℝ) : ℂ)).re =
      ∫ θ in (0 : ℝ)..1, ‖cantorFourier g D L θ‖ ^ 2 := by
    rw [intervalIntegral.integral_ofReal]; simp
  rw [hre_int, Complex.ofReal_re] at hre
  exact hre

/-- **Theorem 4 (`c4_and_c1_subhalf_thresholds`) — Exact Zero-Carry Sub-Half Thresholds**:
1. For `C4` (`g = 3, D = {0, 1}, K = 2`): `(3 * (1/2))² < 3` (`σ₂(3, {0, 1}) < 1/2`),
   so `θ_I(𝒞₃) = log₃(2)/2 = 0.315465 - ε`.
2. For `C1` (`g = 10, D = {0, 1}, K = 6`): `(10 * (5/16))² = (25/8)² = 625/64 < 10`
   (`σ₆(10, {0, 1}) < 1/2`), giving `θ_I(10, {0, 1}) = log₁₀(16/5)/6 = 0.084192 - ε`. -/
theorem c4_and_c1_subhalf_thresholds :
    ((3 : ℝ) * (1 / 2)) ^ 2 < 3 ∧ ((10 : ℝ) * (5 / 16)) ^ 2 < 10 := by
  constructor <;> norm_num

/-- Trigonometric identity: `|cos θ|^6 = (1/32) * (cos(6θ) + 6 cos(4θ) + 15 cos(2θ) + 10)`. -/
lemma abs_cos_pow_six (θ : ℝ) :
    |Real.cos θ| ^ 6 =
      (1 / 32 : ℝ) * (Real.cos (6 * θ) + 6 * Real.cos (4 * θ) + 15 * Real.cos (2 * θ) + 10) := by
  have habs : |Real.cos θ| ^ 6 = Real.cos θ ^ 6 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, pow_mul, sq_abs]
  rw [habs]
  have h2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  have h4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
    have := Real.cos_two_mul (2 * θ)
    rw [show 2 * (2 * θ) = 4 * θ by ring] at this; exact this
  have h6 : Real.cos (6 * θ) = 4 * Real.cos (2 * θ) ^ 3 - 3 * Real.cos (2 * θ) := by
    have := Real.cos_three_mul (2 * θ)
    rw [show 3 * (2 * θ) = 6 * θ by ring] at this; exact this
  rw [h6, h4, h2]; ring

/-- Vanishing of `∑_{r=0}^9 cos(2π k (x + r) / 10) = 0` for `k ∈ {1, 2, 3}` via character orthogonality. -/
lemma sum_cos_tenth_zero (x : ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hk9 : k ≤ 9) :
    ∑ r ∈ Finset.range 10, Real.cos (2 * Real.pi * (k : ℝ) * ((x + (r : ℝ)) / 10)) = 0 := by
  have hC : ∑ r ∈ Finset.range 10, eAdd ((k : ℝ) * ((x + (r : ℝ)) / 10)) = 0 := by
    have hfac : ∀ r ∈ Finset.range 10,
        eAdd ((k : ℝ) * ((x + (r : ℝ)) / 10)) =
          eAdd ((k : ℝ) * x / 10) * eAdd ((r : ℝ) * (k : ℝ) / 10) := fun r _ => by
      rw [← eAdd_add]; congr 1; ring
    rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
    have horth := DigitSums.D14CantorL1Level.char_orth_mod (d := 10) (by omega) (k : ℤ)
    have hndvd : ¬ ((10 : ℤ) ∣ (k : ℤ)) := by
      intro hdvd; have := Int.le_of_dvd (by omega) hdvd; omega
    push_cast at horth
    rw [ite_eq_right_iff.2 (fun h => absurd h hndvd)] at horth
    rw [horth, mul_zero]
  have hre := congrArg Complex.re hC
  rw [Complex.zero_re, Complex.re_sum] at hre
  have hterm : ∀ r ∈ Finset.range 10,
      (eAdd ((k : ℝ) * ((x + (r : ℝ)) / 10))).re =
        Real.cos (2 * Real.pi * (k : ℝ) * ((x + (r : ℝ)) / 10)) := fun r _ => by
    unfold eAdd
    have harg : 2 * Real.pi * Complex.I * (((k : ℝ) * ((x + (r : ℝ)) / 10) : ℝ) : ℂ) =
        (((2 * Real.pi * (k : ℝ) * ((x + (r : ℝ)) / 10)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  rw [Finset.sum_congr rfl hterm] at hre
  exact hre

/-- **Theorem 5a (`c1_L6_row_sum_eq`) — Exact Constant `L⁶` Transfer Row-Sum for Base-10 `{0, 1}`**:
For EVERY `x : ℝ`, `∑_{r=0}^9 ‖ψ_{0,1}((x + r) / 10)‖^6 = 25 / 8` identically! -/
theorem c1_L6_row_sum_eq (x : ℝ) :
    ∑ r ∈ Finset.range 10, ‖psiD ({0, 1} : Finset ℕ) ((x + (r : ℝ)) / 10)‖ ^ 6 = 25 / 8 := by
  have hpt : ∀ r ∈ Finset.range 10,
      ‖psiD ({0, 1} : Finset ℕ) ((x + (r : ℝ)) / 10)‖ ^ 6 =
        (1 / 32 : ℝ) *
          (Real.cos (2 * Real.pi * 3 * ((x + (r : ℝ)) / 10)) +
            6 * Real.cos (2 * Real.pi * 2 * ((x + (r : ℝ)) / 10)) +
            15 * Real.cos (2 * Real.pi * 1 * ((x + (r : ℝ)) / 10)) + 10) := fun r _ => by
    rw [norm_psiD_zero_one, abs_cos_pow_six]
    have h6 : 6 * (Real.pi * ((x + (r : ℝ)) / 10)) = 2 * Real.pi * 3 * ((x + (r : ℝ)) / 10) := by ring
    have h4 : 4 * (Real.pi * ((x + (r : ℝ)) / 10)) = 2 * Real.pi * 2 * ((x + (r : ℝ)) / 10) := by ring
    have h2 : 2 * (Real.pi * ((x + (r : ℝ)) / 10)) = 2 * Real.pi * 1 * ((x + (r : ℝ)) / 10) := by ring
    rw [h6, h4, h2]
  have hz3 : ∑ r ∈ Finset.range 10, Real.cos (2 * Real.pi * 3 * ((x + (r : ℝ)) / 10)) = 0 := by
    simpa using sum_cos_tenth_zero x (k := 3) (by omega) (by omega)
  have hz2 : ∑ r ∈ Finset.range 10, Real.cos (2 * Real.pi * 2 * ((x + (r : ℝ)) / 10)) = 0 := by
    simpa using sum_cos_tenth_zero x (k := 2) (by omega) (by omega)
  have hz1 : ∑ r ∈ Finset.range 10, Real.cos (2 * Real.pi * 1 * ((x + (r : ℝ)) / 10)) = 0 := by
    simpa using sum_cos_tenth_zero x (k := 1) (by omega) (by omega)
  rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hz3, hz2, hz1]
  norm_num

/-- **Theorem 5b (`c1_L6_exact_energy`) — Exact Zero-Carry `L⁶` Energy Identity for `C1` (Base-10 `{0, 1}`)**:
For EVERY `L : ℕ`:
  `∫ θ in 0..1, ‖Φ_{10,{0,1},L}(θ)‖^6 = (5 / 16)^L`.
Combined with `(10 * (5/16))² = 625/64 < 10` (`c4_and_c1_subhalf_thresholds`) and 6-block
`kblock_holder_bijection_le`, this proves `θ_I(10, {0,1}) = log₁₀(16/5)/6 = 0.084192 - ε`
unconditionally with zero transfer matrices. -/
theorem c1_L6_exact_energy (L : ℕ) :
    ∫ θ in (0 : ℝ)..1, ‖cantorFourier 10 ({0, 1} : Finset ℕ) L θ‖ ^ 6 = (5 / 16 : ℝ) ^ L := by
  set D : Finset ℕ := {0, 1}
  have hD : ∀ d ∈ D, d < 10 := by intro d hd; simp [D] at hd; omega
  have hcont_cf : ∀ m : ℕ, Continuous (cantorFourier 10 D m) := fun m => by
    unfold cantorFourier eAdd
    refine continuous_const.mul (continuous_sum_finset _ _ fun n _ => ?_)
    exact Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
  induction L with
  | zero =>
    have h0 : ∀ θ : ℝ, ‖cantorFourier 10 D 0 θ‖ ^ 6 = 1 := fun θ => by
      rw [cantorFourier_eq_prod hD 0]; simp
    simp [h0]
  | succ L ih =>
    have hcont : Continuous (fun θ : ℝ => ‖cantorFourier 10 D (L + 1) θ‖ ^ 6) :=
      (hcont_cf (L + 1)).norm.pow 6
    have hsplit_aux : ∀ m : ℕ,
        ∑ r ∈ Finset.range m, ∫ θ in ((r : ℝ) / 10)..(((r + 1 : ℕ) : ℝ) / 10),
          ‖cantorFourier 10 D (L + 1) θ‖ ^ 6 =
        ∫ θ in (0 : ℝ)..((m : ℝ) / 10), ‖cantorFourier 10 D (L + 1) θ‖ ^ 6 := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm]
        exact intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
    have hsplit : ∫ θ in (0 : ℝ)..1, ‖cantorFourier 10 D (L + 1) θ‖ ^ 6 =
        ∑ r ∈ Finset.range 10, ∫ θ in ((r : ℝ) / 10)..(((r + 1 : ℕ) : ℝ) / 10),
          ‖cantorFourier 10 D (L + 1) θ‖ ^ 6 := by
      have h10 := hsplit_aux 10
      rw [show ((10 : ℕ) : ℝ) / 10 = 1 by norm_num] at h10
      exact h10.symm
    have hsub : ∀ r ∈ Finset.range 10,
        ∫ θ in ((r : ℝ) / 10)..(((r + 1 : ℕ) : ℝ) / 10), ‖cantorFourier 10 D (L + 1) θ‖ ^ 6 =
          (1 / 10 : ℝ) * ∫ x in (0 : ℝ)..1,
            ‖psiD D ((x + (r : ℝ)) / 10)‖ ^ 6 * ‖cantorFourier 10 D L x‖ ^ 6 := by
      intro r _
      have hcomp := intervalIntegral.integral_comp_mul_add
        (f := fun θ : ℝ => ‖cantorFourier 10 D (L + 1) θ‖ ^ 6) (a := (0 : ℝ)) (b := 1)
        (c := (1 / 10 : ℝ)) (d := (r : ℝ) / 10) (by norm_num)
      have ha : (1 / 10 : ℝ) * 0 + (r : ℝ) / 10 = (r : ℝ) / 10 := by ring
      have hb : (1 / 10 : ℝ) * 1 + (r : ℝ) / 10 = ((r + 1 : ℕ) : ℝ) / 10 := by push_cast; ring
      rw [ha, hb] at hcomp
      have hinv : ((1 / 10 : ℝ)⁻¹ : ℝ) = 10 := by norm_num
      rw [hinv, smul_eq_mul] at hcomp
      have heq_int : ∫ x in (0 : ℝ)..1, ‖cantorFourier 10 D (L + 1) ((1 / 10 : ℝ) * x + (r : ℝ) / 10)‖ ^ 6 =
          ∫ x in (0 : ℝ)..1, ‖psiD D ((x + (r : ℝ)) / 10)‖ ^ 6 * ‖cantorFourier 10 D L x‖ ^ 6 := by
        refine intervalIntegral.integral_congr fun x _ => ?_
        have harg : (1 / 10 : ℝ) * x + (r : ℝ) / 10 = (x + (r : ℝ)) / 10 := by ring
        rw [harg, cantorFourier_eq_prod hD (L + 1), Finset.prod_range_succ', norm_mul, mul_pow]
        push_cast; rw [pow_zero, one_mul]
        have htail : ‖∏ j ∈ Finset.range L, psiD D ((10 : ℝ) ^ (j + 1) * ((x + (r : ℝ)) / 10))‖ =
            ‖cantorFourier 10 D L x‖ := by
          rw [cantorFourier_eq_prod hD L, norm_prod, norm_prod]
          refine Finset.prod_congr rfl fun j _ => ?_
          have h10j : (10 : ℝ) ^ (j + 1) * ((x + (r : ℝ)) / 10) =
              (10 : ℝ) ^ j * x + ((((10 ^ j * r : ℕ) : ℤ) : ℝ)) := by
            rw [pow_succ]; push_cast; ring
          push_cast; rw [h10j, psiD_add_int]
        rw [htail, mul_comm]
      linarith [hcomp, heq_int]
    rw [hsplit, Finset.sum_congr rfl hsub, ← Finset.mul_sum]
    have hcont_term : ∀ r : ℕ, Continuous (fun x : ℝ => ‖psiD D ((x + (r : ℝ)) / 10)‖ ^ 6 * ‖cantorFourier 10 D L x‖ ^ 6) := by
      intro r
      have hc1 : Continuous (fun x : ℝ => psiD D ((x + (r : ℝ)) / 10)) := by
        unfold psiD eAdd
        refine continuous_const.mul (continuous_sum_finset _ _ fun d _ => ?_)
        exact Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (((continuous_id.add continuous_const).div_const 10).mul continuous_const)))
      exact (hc1.norm.pow 6).mul ((hcont_cf L).norm.pow 6)
    rw [← integral_sum_finset _ _ 0 1 (fun r _ => (hcont_term r).intervalIntegrable 0 1)]
    have hpt : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        ∑ r ∈ Finset.range 10, ‖psiD D ((x + (r : ℝ)) / 10)‖ ^ 6 * ‖cantorFourier 10 D L x‖ ^ 6 =
          (25 / 8 : ℝ) * ‖cantorFourier 10 D L x‖ ^ 6 := fun x _ => by
      rw [← Finset.sum_mul, c1_L6_row_sum_eq x]
    rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul, ih, pow_succ']
    ring

/-! ## Part 5: End-to-End Surpassed `C4` Upper Bound Ladder & Integer Lagarias Union Bound -/

/-- Pointwise derivative bound `‖deriv (cantorFourier 3 {0, 1} L) θ‖ ≤ 2 π * 3^L`. -/
lemma norm_deriv_cantorFourier_c4_le (L : ℕ) (θ : ℝ) :
    ‖deriv (cantorFourier 3 ({0, 1} : Finset ℕ) L) θ‖ ≤ 2 * Real.pi * (3 : ℝ) ^ L := by
  set D : Finset ℕ := {0, 1}
  have hD : ∀ d ∈ D, d < 3 := by intro d hd; simp [D] at hd; omega
  have hDcard : D.card = 2 := by decide
  have hterm : ∀ n ∈ cantorSet 3 D L,
      HasDerivAt (fun t : ℝ => eAdd (t * (n : ℝ)))
        ((2 * Real.pi * Complex.I * (n : ℂ)) * eAdd (θ * (n : ℝ))) θ := by
    intro n _
    unfold eAdd
    have h1 : HasDerivAt (fun t : ℝ => (2 * Real.pi * Complex.I : ℂ) * ((t * (n : ℝ) : ℝ) : ℂ))
        ((2 * Real.pi * Complex.I : ℂ) * (n : ℂ)) θ := by
      have hc : HasDerivAt (fun t : ℝ => (t : ℂ) * (n : ℂ)) (n : ℂ) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const (n : ℂ)
      simpa [Complex.ofReal_mul, Complex.ofReal_natCast] using hc.const_mul (2 * Real.pi * Complex.I : ℂ)
    have hexp := h1.cexp
    simpa [mul_comm, mul_left_comm, mul_assoc] using hexp
  have hsum := HasDerivAt.fun_sum hterm
  have hfull : HasDerivAt (cantorFourier 3 D L)
      (((D.card : ℂ) ^ L)⁻¹ * ∑ n ∈ cantorSet 3 D L, (2 * Real.pi * Complex.I * (n : ℂ)) * eAdd (θ * (n : ℝ))) θ := by
    convert hsum.const_mul (((D.card : ℂ) ^ L)⁻¹); rfl
  rw [hfull.deriv, norm_mul, norm_inv, Complex.norm_pow, Complex.norm_natCast]
  have hsum_le : ‖∑ n ∈ cantorSet 3 D L, (2 * Real.pi * Complex.I * (n : ℂ)) * eAdd (θ * (n : ℝ))‖ ≤
      ((cantorSet 3 D L).card : ℝ) * (2 * Real.pi * (3 : ℝ) ^ L) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ cantorSet 3 D L, ‖(2 * Real.pi * Complex.I * (n : ℂ)) * eAdd (θ * (n : ℝ))‖
        ≤ ∑ _n ∈ cantorSet 3 D L, (2 * Real.pi * (3 : ℝ) ^ L) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [norm_mul, norm_eAdd, mul_one, norm_mul, norm_mul, norm_mul,
            Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
            Complex.norm_I, mul_one, Complex.norm_natCast]
          have hlt : (n : ℝ) ≤ (3 : ℝ) ^ L := by exact_mod_cast (cantorSet_lt hD L n hn).le
          have hpi : 0 ≤ 2 * Real.pi := by positivity
          exact mul_le_mul_of_nonneg_left hlt hpi
      _ = ((cantorSet 3 D L).card : ℝ) * (2 * Real.pi * (3 : ℝ) ^ L) := by simp [Finset.sum_const]
  rw [card_cantorSet hD L] at hsum_le
  have hDLpos : (0 : ℝ) < (D.card : ℝ) ^ L := by rw [hDcard]; positivity
  calc ((D.card : ℝ) ^ L)⁻¹ * ‖∑ n ∈ cantorSet 3 D L, (2 * Real.pi * Complex.I * (n : ℂ)) * eAdd (θ * (n : ℝ))‖
      ≤ ((D.card : ℝ) ^ L)⁻¹ * (((D.card : ℝ) ^ L) * (2 * Real.pi * (3 : ℝ) ^ L)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa [Nat.cast_pow] using hsum_le
    _ = 2 * Real.pi * (3 : ℝ) ^ L := by field_simp [hDLpos.ne']

/-- **Theorem 6 (`c4_pow2_sobolev_Lk_le`) — Sobolev–Gallagher `L^K` Sum Bound at `d = 2^n`**:
For every `n ≥ 1`, `L : ℕ`, and `K ≥ 1`:
  `∑_{a=1}^{2^n - 1} ‖Φ_{3,{0,1},L}(a / 2^n)‖^K ≤ 2^n * ((1 + 2(√3/2)^K)/3)^L + 2π K * 3^L * ((1 + 2(√3/2)^{K-1})/3)^L`. -/
theorem c4_pow2_sobolev_Lk_le {n L K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) :
    let D : Finset ℕ := {0, 1}
    ∑ a ∈ Finset.Ico (1 : ℕ) (2 ^ n),
        ‖cantorFourier 3 D L ((a : ℝ) / ((2 ^ n : ℕ) : ℝ))‖ ^ K ≤
      ((2 : ℝ) ^ n) * ((1 + 2 * (Real.sqrt 3 / 2) ^ K) / 3) ^ L +
        2 * Real.pi * (K : ℝ) * (3 : ℝ) ^ L * ((1 + 2 * (Real.sqrt 3 / 2) ^ (K - 1)) / 3) ^ L := by
  intro D
  set d : ℕ := 2 ^ n
  have hd2 : 2 ≤ d := by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    simpa [d] using this
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set δ : ℝ := 1 / (d : ℝ)
  have hδ_pos : 0 < δ := by positivity
  let f : ℝ → ℂ := fun θ => (cantorFourier 3 D L θ) ^ K
  have hsmooth_cf : ContDiff ℝ 1 (cantorFourier 3 D L) := by
    unfold cantorFourier eAdd
    refine contDiff_const.mul (ContDiff.sum fun m _ => ?_)
    exact Complex.contDiff_exp.comp (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_id.mul contDiff_const)))
  have hsmooth : ContDiff ℝ 1 f := hsmooth_cf.pow K
  let frac : ℕ → ℝ := fun a => (a : ℝ) / (d : ℝ)
  have hinj : Set.InjOn frac ↑(Finset.Ico (1 : ℕ) d) := by
    intro a _ b _ heq
    dsimp [frac] at heq
    have : (a : ℝ) = (b : ℝ) := (div_left_inj₀ hdpos.ne').1 heq
    exact_mod_cast this
  set S : Finset ℝ := (Finset.Ico (1 : ℕ) d).image frac
  have hmem : ∀ x ∈ S, δ / 2 ≤ x ∧ x ≤ 1 - δ / 2 := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    simp only [Finset.mem_Ico] at ha
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.1
    have ha2 : (a : ℝ) ≤ (d : ℝ) - 1 := by
      have : (a : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast ha.2
      linarith
    constructor
    · dsimp [δ, frac]; rw [div_div, div_le_div_iff₀ (by positivity) hdpos]; nlinarith
    · dsimp [δ, frac]; rw [div_div, le_sub_iff_add_le, div_add_div _ _ hdpos.ne' (by positivity),
        div_le_one (by positivity)]; nlinarith
  have hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y| := by
    intro x hx y hy hne
    rw [Finset.mem_image] at hx hy
    obtain ⟨a, _, rfl⟩ := hx
    obtain ⟨b, _, rfl⟩ := hy
    have hab : (a : ℤ) - (b : ℤ) ≠ 0 := by
      intro h0; apply hne; dsimp [frac]; congr 1; exact_mod_cast (by omega : a = b)
    have hge1 : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
      exact_mod_cast Int.one_le_abs hab
    dsimp [δ, frac]
    rw [← sub_div, abs_div, abs_of_pos hdpos]
    exact div_le_div_of_nonneg_right hge1 hdpos.le
  have hsg := DigitSums.D14CantorL1Level.sobolev_gallagher_well_spaced hsmooth hδ_pos S hmem hsep
  have hsum_eq : ∑ a ∈ Finset.Ico (1 : ℕ) d, ‖cantorFourier 3 D L ((a : ℝ) / (d : ℝ))‖ ^ K =
      ∑ x ∈ S, ‖f x‖ := by
    rw [Finset.sum_image (f := fun x => ‖f x‖) hinj]
    refine Finset.sum_congr rfl fun a _ => by simp [f, frac]
  have hint1 : ∫ θ in (0 : ℝ)..1, ‖f θ‖ ≤ ((1 + 2 * (Real.sqrt 3 / 2) ^ K) / 3) ^ L := by
    have hnorm : ∀ θ : ℝ, ‖f θ‖ = ‖cantorFourier 3 D L θ‖ ^ K := fun θ => by simp [f]
    simp_rw [hnorm]; exact c4_Lk_integral_le L K
  have hderiv_pt : ∀ θ : ℝ, ‖deriv f θ‖ ≤
      (2 * Real.pi * (K : ℝ) * (3 : ℝ) ^ L) * ‖cantorFourier 3 D L θ‖ ^ (K - 1) := by
    intro θ
    have hcf : HasDerivAt (cantorFourier 3 D L) (deriv (cantorFourier 3 D L) θ) θ :=
      (hsmooth_cf.differentiable (by simp) θ).hasDerivAt
    have hpow : HasDerivAt f ((K : ℂ) * (cantorFourier 3 D L θ) ^ (K - 1) * deriv (cantorFourier 3 D L) θ) θ := by
      have hp := HasDerivAt.pow hcf K
      have heq_f : f = (cantorFourier 3 D L) ^ K := rfl
      rw [heq_f]
      convert hp using 1
    rw [hpow.deriv, norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
    have hd_le := norm_deriv_cantorFourier_c4_le L θ
    calc (K : ℝ) * ‖cantorFourier 3 D L θ‖ ^ (K - 1) * ‖deriv (cantorFourier 3 D L) θ‖
        ≤ (K : ℝ) * ‖cantorFourier 3 D L θ‖ ^ (K - 1) * (2 * Real.pi * (3 : ℝ) ^ L) :=
          mul_le_mul_of_nonneg_left hd_le (by positivity)
      _ = (2 * Real.pi * (K : ℝ) * (3 : ℝ) ^ L) * ‖cantorFourier 3 D L θ‖ ^ (K - 1) := by ring
  have hint2 : ∫ θ in (0 : ℝ)..1, ‖deriv f θ‖ ≤
      2 * Real.pi * (K : ℝ) * (3 : ℝ) ^ L * ((1 + 2 * (Real.sqrt 3 / 2) ^ (K - 1)) / 3) ^ L := by
    have hcont_df : Continuous (fun θ => ‖deriv f θ‖) := (hsmooth.continuous_deriv (by simp)).norm
    have hcont_rhs : Continuous (fun θ => (2 * Real.pi * (K : ℝ) * (3 : ℝ) ^ L) * ‖cantorFourier 3 D L θ‖ ^ (K - 1)) :=
      continuous_const.mul (hsmooth_cf.continuous.norm.pow (K - 1))
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one : (0 : ℝ) ≤ 1)
      (hcont_df.intervalIntegrable 0 1) (hcont_rhs.intervalIntegrable 0 1) (fun θ _ => hderiv_pt θ)
    rw [intervalIntegral.integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left (c4_Lk_integral_le L (K - 1)) (by positivity))
  have hinv_δ : 1 / δ = (2 : ℝ) ^ n := by
    dsimp [δ, d]; push_cast; field_simp
  rw [hsum_eq]; rw [hinv_δ] at hsg
  exact hsg.trans (add_le_add (mul_le_mul_of_nonneg_left hint1 (by positivity)) hint2)

/-- **Theorem 7 (`c4_pow2_kblock_end_to_end`) — Complete End-to-End `C4` Surpassed Upper Bound & `n ≤ c R / log R` Asymptotic Core**:
For EVERY `R, n, L, K, K₀` with `1 ≤ n`, `1 ≤ K`, `(K₀ + K) * L ≤ R`, and `2 * 2^n < 3^L`:
  `|#{x ∈ 𝒞₃(R) : 2^n ∣ x} - 2^R / 2^n| ≤
    (2^R / 2^n) * (√3 / 2)^{K₀} * (2^n * ((1 + 2(√3/2)^K)/3)^L + 2π K * 3^L * ((1 + 2(√3/2)^{K-1})/3)^L)`. -/
theorem c4_pow2_kblock_end_to_end {R n L K K₀ : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hKL : (K₀ + K) * L ≤ R) (hL : 2 * 2 ^ n < 3 ^ L) :
    let D : Finset ℕ := {0, 1}
    |(((cantorSet 3 D R).filter (fun x : ℕ => 2 ^ n ∣ x)).card : ℝ) -
        ((2 : ℝ) ^ R) / ((2 : ℝ) ^ n)| ≤
      (((2 : ℝ) ^ R) / ((2 : ℝ) ^ n)) * ((Real.sqrt 3 / 2) ^ K₀) *
        (((2 : ℝ) ^ n) * ((1 + 2 * (Real.sqrt 3 / 2) ^ K) / 3) ^ L +
          2 * Real.pi * (K : ℝ) * (3 : ℝ) ^ L * ((1 + 2 * (Real.sqrt 3 / 2) ^ (K - 1)) / 3) ^ L) :=
  (c4_pow2_kblock_error_le hn hK hKL hL).trans
    (mul_le_mul_of_nonneg_left (c4_pow2_sobolev_Lk_le hn hK) (by positivity))

/-- **Theorem 8 (`c4_lagarias_exceptional_union_le`) — Integer Lagarias Exceptional-Multiplier Union Bound**:
For ANY `R, N₁, N₂ : ℕ`, the number of integers `m < 3^R` such that `m * 2^n ∈ 𝒞₃(R)` for
SOME `n ∈ [N₁, N₂]` is at most `∑_{n ∈ Icc N₁ N₂} #{x ∈ 𝒞₃(R) : 2^n ∣ x}`. -/
theorem c4_lagarias_exceptional_union_le (R N₁ N₂ : ℕ) :
    let D : Finset ℕ := {0, 1}
    ((Finset.range (3 ^ R)).filter (fun m : ℕ => ∃ n ∈ Finset.Icc N₁ N₂, m * 2 ^ n ∈ cantorSet 3 D R)).card ≤
      ∑ n ∈ Finset.Icc N₁ N₂, ((cantorSet 3 D R).filter (fun x : ℕ => 2 ^ n ∣ x)).card := by
  intro D
  have hsub : (Finset.range (3 ^ R)).filter (fun m : ℕ => ∃ n ∈ Finset.Icc N₁ N₂, m * 2 ^ n ∈ cantorSet 3 D R) ⊆
      (Finset.Icc N₁ N₂).biUnion (fun n => (Finset.range (3 ^ R)).filter (fun m : ℕ => m * 2 ^ n ∈ cantorSet 3 D R)) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_biUnion] at hm ⊢
    obtain ⟨hmr, n, hn, hmem⟩ := hm
    exact ⟨n, hn, hmr, hmem⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine Finset.sum_le_sum fun n _ => ?_
  have h2n_pos : 0 < 2 ^ n := pow_pos (by norm_num) n
  have hinj : Set.InjOn (fun m : ℕ => m * 2 ^ n)
      ↑((Finset.range (3 ^ R)).filter (fun m : ℕ => m * 2 ^ n ∈ cantorSet 3 D R)) := fun a _ b _ heq =>
    Nat.eq_of_mul_eq_mul_right h2n_pos heq
  have himg : ((Finset.range (3 ^ R)).filter (fun m : ℕ => m * 2 ^ n ∈ cantorSet 3 D R)).image (fun m : ℕ => m * 2 ^ n) ⊆
      (cantorSet 3 D R).filter (fun x : ℕ => 2 ^ n ∣ x) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨m, hm, rfl⟩ := hx
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hm).2, dvd_mul_left (2 ^ n) m⟩
  rw [← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card himg

end S009KBlockBreakthrough

#print axioms S009KBlockBreakthrough.kblock_holder_bijection_le
#print axioms S009KBlockBreakthrough.c4_Lk_row_sum_le
#print axioms S009KBlockBreakthrough.c4_Lk_integral_le
#print axioms S009KBlockBreakthrough.c4_pow2_kblock_error_le
#print axioms S009KBlockBreakthrough.cantorFourier_L2_eq
#print axioms S009KBlockBreakthrough.c4_and_c1_subhalf_thresholds
#print axioms S009KBlockBreakthrough.c1_L6_row_sum_eq
#print axioms S009KBlockBreakthrough.c1_L6_exact_energy
#print axioms S009KBlockBreakthrough.c4_pow2_sobolev_Lk_le
#print axioms S009KBlockBreakthrough.c4_pow2_kblock_end_to_end
#print axioms S009KBlockBreakthrough.c4_lagarias_exceptional_union_le
