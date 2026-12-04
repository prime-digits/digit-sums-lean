/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L041 (Paper D14 / P17 v1.5 `sarnak_numeration_and_cantor_divisors.tex`):
1. **Value-Set Conditioning Lemma for `thm:mbase_arbitrary_nonlinear`** (§3):
   - `digitSumBase_carry_free_split`: exact carry-free base-`g` digit-sum splitting
     `s_g(p (u₀ + Q' w + h)) = s_g(p (u₀ + Q' w) / g^k) + s_g((p (u₀ + h)) % g^k)` when `g^k ∣ Q'`.
   - `value_set_conditioning_cs`: Cauchy–Schwarz over `(u₀, w)` with upper-digit-sum value-set
     conditioning `a ∈ 𝒜`, decoupling arbitrary `1`-bounded nonlinear functions `f_2, …, f_B`
     from the outer variable `w`.
   - `plancherel_ap_shift_bound`: exact `w mod L` completion (`gcd(Q', L) = 1`) and Plancherel
     bound on `ℤ/Lℤ`, yielding `(L / H₀) * max_{r < L} ‖F̂(r)‖²` (wiring directly into
     `D14TwoMultU2.lem_twomult_u2_a`).
2. **Fejér–Sobolev Base-`g₂` Carry Isolation on `𝒜_D(R)` (`lem:fejer_sobolev_carry`, §6)**:
   - `cantorSet`, `card_cantorSet`, `cantorFourier`, `cantorFourier_eq_prod`,
     `cantorFourier_split_norm_le`: exact missing-digit Cantor set and its Fourier factorization
     and scale-truncation bound `‖Φ_{D, R}(θ)‖ ≤ ‖Φ_{D, L}(θ)‖` (`L ≤ R`).
   - `integral_prod_dilated_le`, `cantorFourier_L1_le`, `cantorFourier_deriv_L1_le`: exact
     `g₁`-adic `L¹` induction giving `‖Φ_{D, L}‖_{L¹} ≤ (M_D / g₁)^L` and
     `‖Φ'_{D, L}‖_{L¹} ≤ 2 π g₁ · g₁^L · (M_D / g₁)^{L - 1}`.
   - `fejerKernel_eq_fourier`, `fejer_majorant_ge_one`: explicit nonnegative Fejér majorant of
     `1_{[-1/(4 Λ), 0]}` on `ℝ/ℤ` with constant term `2 / Λ` and Fourier coefficients `≤ 2 / Λ`.
   - `sobolev_gallagher_1d`: exact 1D Sobolev–Gallagher inequality on `δ`-well-spaced points.
   - `lem_fejer_sobolev_carry`: complete unconditional proof of `lem:fejer_sobolev_carry`
     (`eq:fejer_sobolev_bad`) with explicit constants.

Zero `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `implemented_by`, or `unsafe`.
-/
import Mathlib
import DigitSums.TierCD11ExactHalf

set_option autoImplicit false
open scoped Classical

namespace DigitSums.D14V15NewLemmas

open Finset BigOperators Real Complex MeasureTheory intervalIntegral
open DigitSums.TierCD11ExactHalf (eAdd eAdd_zero eAdd_add eAdd_int norm_eAdd)

/-! ## Private Continuity / Integrability / Product-Rule Helpers -/

private lemma continuous_sum_aux {α ι : Type*} [TopologicalSpace α] [AddCommMonoid α]
    [ContinuousAdd α] (s : Finset ι) {f : ι → ℝ → α} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]; exact hfa.add hfs

private lemma continuous_prod_aux {α ι : Type*} [TopologicalSpace α] [CommMonoid α]
    [ContinuousMul α] (s : Finset ι) {f : ι → ℝ → α} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [heq]; exact hfa.mul hfs

private lemma intervalIntegrable_sum_r {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k t hk ih =>
    have hfk := hf k (Finset.mem_insert_self k t)
    have hft := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert k t, f i x) = fun x => f k x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert hk
    rw [heq]; exact hfk.add hft

private lemma integral_finset_sum_r {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hfj := hf j (Finset.mem_insert_self j s)
    have hfs := intervalIntegrable_sum_r s a b fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert j s, f i x) = fun x => f j x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert hj
    rw [heq, intervalIntegral.integral_add hfj hfs, Finset.sum_insert hj,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma hasDerivAt_finset_prod_c {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → ℝ → ℂ} {f' : ι → ℂ} {x : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t => ∏ i ∈ s, f i t) (∑ i ∈ s, (∏ j ∈ s.erase i, f j x) * f' i) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℂ)
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun t => ∏ i ∈ insert a s, f i t) = fun t => f a t * ∏ i ∈ s, f i t := by
      ext t; exact Finset.prod_insert ha
    rw [heq]
    have hmul := hfa.mul hfs
    have hder : f' a * (∏ i ∈ s, f i x) + f a x * (∑ i ∈ s, (∏ j ∈ s.erase i, f j x) * f' i) =
        ∑ i ∈ insert a s, (∏ j ∈ (insert a s).erase i, f j x) * f' i := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hne : a ≠ i := fun h => ha (h ▸ hi)
        rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]; ring
    rwa [hder] at hmul

/-! ## Part 1: Value-Set Conditioning Lemma (`thm:mbase_arbitrary_nonlinear`) -/

/-- Base-`g` digit sum `s_g(n) = (Nat.digits g n).sum`. -/
def digitSumBase (g n : ℕ) : ℕ := (Nat.digits g n).sum

lemma digitSumBase_zero (g : ℕ) : digitSumBase g 0 = 0 := by simp [digitSumBase]

lemma digitSumBase_div_add_mod {g : ℕ} (hg : 2 ≤ g) (n : ℕ) :
    ∀ k : ℕ, digitSumBase g n = digitSumBase g (n / g ^ k) + digitSumBase g (n % g ^ k) := by
  intro k
  induction k generalizing n with
  | zero => simp [Nat.mod_one, digitSumBase_zero]
  | succ k ih =>
    have hg0 : 0 < g := by omega
    have hgk0 : 0 < g ^ k := pow_pos hg0 k
    have hstep : ∀ m : ℕ, digitSumBase g m = m % g + digitSumBase g (m / g) := by
      intro m
      by_cases hm : m = 0
      · subst hm; simp [digitSumBase_zero]
      · unfold digitSumBase
        rw [Nat.digits_def' (by omega) (Nat.pos_of_ne_zero hm), List.sum_cons]
    have h1 := ih (n / g)
    have hdiv : n / g / g ^ k = n / g ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    have hmod_decomp : n % g ^ (k + 1) = n % g + g * ((n / g) % g ^ k) := by
      have hpow : g ^ (k + 1) = g * g ^ k := pow_succ' g k
      have hlt : n % g + g * ((n / g) % g ^ k) < g * g ^ k := by
        have ha : n % g < g := Nat.mod_lt n hg0
        have hb : (n / g) % g ^ k + 1 ≤ g ^ k := Nat.mod_lt (n / g) hgk0
        nlinarith
      have hdecomp : n = (n % g + g * ((n / g) % g ^ k)) + (g * g ^ k) * (n / g / g ^ k) := by
        have h1' := Nat.div_add_mod n g
        have h2' := Nat.div_add_mod (n / g) (g ^ k)
        nlinarith
      rw [hpow]
      conv_lhs => rw [hdecomp]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hmod_div : (n % g ^ (k + 1)) / g = (n / g) % g ^ k := by
      rw [hmod_decomp, Nat.add_mul_div_left _ _ hg0, Nat.div_eq_of_lt (Nat.mod_lt n hg0), zero_add]
    have hmod_mod : (n % g ^ (k + 1)) % g = n % g := by
      rw [hmod_decomp, Nat.add_mul_mod_self_left, Nat.mod_mod]
    rw [hstep n, h1, hdiv, hstep (n % g ^ (k + 1)), hmod_div, hmod_mod]
    omega

/-- **Carry-Free Multi-Base Digit-Sum Split (`thm:mbase_arbitrary_nonlinear`)**:
If `g ≥ 2`, `g^k ∣ Q'`, and `(p * (u₀ + Q' * w)) % g^k + p * h < g^k` (carry-free), then
`s_g(p * (u₀ + Q' * w + h)) = s_g(p * (u₀ + Q' * w) / g^k) + s_g((p * (u₀ + h)) % g^k)`,
where the upper part is independent of `h` and the lower part is independent of `w`. -/
theorem digitSumBase_carry_free_split {g k Q' p u₀ w h : ℕ} (hg : 2 ≤ g)
    (hdvd : g ^ k ∣ Q')
    (hcf : (p * (u₀ + Q' * w)) % g ^ k + p * h < g ^ k) :
    digitSumBase g (p * (u₀ + Q' * w + h)) =
      digitSumBase g ((p * (u₀ + Q' * w)) / g ^ k) +
      digitSumBase g ((p * (u₀ + h)) % g ^ k) := by
  have hgk_pos : 0 < g ^ k := pow_pos (by omega) k
  set A := p * (u₀ + Q' * w)
  have hrew : p * (u₀ + Q' * w + h) = A + p * h := by dsimp [A]; ring
  rw [hrew, digitSumBase_div_add_mod hg (A + p * h) k]
  have hdiv_eq : (A + p * h) / g ^ k = A / g ^ k := by
    have hdecomp : A + p * h = g ^ k * (A / g ^ k) + (A % g ^ k + p * h) := by
      have := Nat.div_add_mod A (g ^ k); omega
    rw [hdecomp, Nat.mul_add_div hgk_pos, Nat.div_eq_of_lt hcf, add_zero]
  have hmod_eq : (A + p * h) % g ^ k = (p * (u₀ + h)) % g ^ k := by
    obtain ⟨q, rfl⟩ := hdvd
    have heq : A + p * h = p * (u₀ + h) + g ^ k * (p * q * w) := by dsimp [A]; ring
    rw [heq, Nat.add_mul_mod_self_left]
  rw [hdiv_eq, hmod_eq]

/-- **Value-Set Conditioning Cauchy–Schwarz Lemma (`thm:mbase_arbitrary_nonlinear`)**:
Pulls the `h`-independent `1`-bounded phase `c(u₀, w)` outside the `h`-sum, applies
Cauchy–Schwarz over `(u₀, w) ∈ U₀ × Wset`, and replaces the single nonnegative term at
`a = U(u₀, w)` by the sum over all `a ∈ 𝒜`, completely decoupling `Ψ(u₀, a, h)` from `w`. -/
theorem value_set_conditioning_cs {ι₁ ι₂ ι₃ α : Type*}
    (U₀ : Finset ι₁) (Wset : Finset ι₂) (Hset : Finset ι₃) (𝒜 : Finset α)
    (hU₀ : U₀.Nonempty) (hW : Wset.Nonempty) (_hH : Hset.Nonempty)
    (U : ι₁ → ι₂ → α) (hU_mem : ∀ u₀ ∈ U₀, ∀ w ∈ Wset, U u₀ w ∈ 𝒜)
    (c : ι₁ → ι₂ → ℂ) (hc : ∀ u₀ ∈ U₀, ∀ w ∈ Wset, ‖c u₀ w‖ ≤ 1)
    (Ψ : ι₁ → α → ι₃ → ℂ) (F : ι₁ → ι₂ → ι₃ → ℂ) :
    ‖((U₀.card : ℂ)⁻¹ * (Wset.card : ℂ)⁻¹ * (Hset.card : ℂ)⁻¹) *
      ∑ u₀ ∈ U₀, ∑ w ∈ Wset, c u₀ w * ∑ h ∈ Hset, Ψ u₀ (U u₀ w) h * F u₀ w h‖ ^ 2 ≤
      ((U₀.card : ℝ)⁻¹) * ∑ u₀ ∈ U₀, ∑ a ∈ 𝒜,
        ((Wset.card : ℝ)⁻¹) * ∑ w ∈ Wset,
          ‖((Hset.card : ℂ)⁻¹) * ∑ h ∈ Hset, Ψ u₀ a h * F u₀ w h‖ ^ 2 := by
  have hU0_pos : (0 : ℝ) < (U₀.card : ℝ) := by exact_mod_cast hU₀.card_pos
  have hW_pos : (0 : ℝ) < (Wset.card : ℝ) := by exact_mod_cast hW.card_pos
  set g : ι₁ × ι₂ → ℝ := fun p =>
    ‖((Hset.card : ℂ)⁻¹) * ∑ h ∈ Hset, Ψ p.1 (U p.1 p.2) h * F p.1 p.2 h‖
  have hnorm_le : ‖((U₀.card : ℂ)⁻¹ * (Wset.card : ℂ)⁻¹ * (Hset.card : ℂ)⁻¹) *
      ∑ u₀ ∈ U₀, ∑ w ∈ Wset, c u₀ w * ∑ h ∈ Hset, Ψ u₀ (U u₀ w) h * F u₀ w h‖ ≤
      ((U₀.card : ℝ) * (Wset.card : ℝ))⁻¹ * ∑ p ∈ U₀ ×ˢ Wset, g p := by
    have hrew : ((U₀.card : ℂ)⁻¹ * (Wset.card : ℂ)⁻¹ * (Hset.card : ℂ)⁻¹) *
        ∑ u₀ ∈ U₀, ∑ w ∈ Wset, c u₀ w * ∑ h ∈ Hset, Ψ u₀ (U u₀ w) h * F u₀ w h =
        (((U₀.card : ℂ) * (Wset.card : ℂ))⁻¹) *
          ∑ p ∈ U₀ ×ˢ Wset, c p.1 p.2 * (((Hset.card : ℂ)⁻¹) *
            ∑ h ∈ Hset, Ψ p.1 (U p.1 p.2) h * F p.1 p.2 h) := by
      rw [Finset.sum_product, mul_inv]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u₀ _ => Finset.sum_congr rfl fun w _ => by ring
    rw [hrew, norm_mul, norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    rw [Finset.mem_product] at hp
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hc p.1 hp.1 p.2 hp.2) (norm_nonneg _)).trans (by simp [g])
  have hcs : (∑ p ∈ U₀ ×ˢ Wset, g p) ^ 2 ≤
      ((U₀ ×ˢ Wset).card : ℝ) * ∑ p ∈ U₀ ×ˢ Wset, (g p) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (U₀ ×ˢ Wset) (fun _ => (1 : ℝ)) g
    simpa [Finset.sum_const, nsmul_eq_mul] using h
  have hsq_le : ‖((U₀.card : ℂ)⁻¹ * (Wset.card : ℂ)⁻¹ * (Hset.card : ℂ)⁻¹) *
      ∑ u₀ ∈ U₀, ∑ w ∈ Wset, c u₀ w * ∑ h ∈ Hset, Ψ u₀ (U u₀ w) h * F u₀ w h‖ ^ 2 ≤
      ((U₀.card : ℝ) * (Wset.card : ℝ))⁻¹ * ∑ p ∈ U₀ ×ˢ Wset, (g p) ^ 2 := by
    calc _ ≤ (((U₀.card : ℝ) * (Wset.card : ℝ))⁻¹ * ∑ p ∈ U₀ ×ˢ Wset, g p) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ = (((U₀.card : ℝ) * (Wset.card : ℝ))⁻¹) ^ 2 * (∑ p ∈ U₀ ×ˢ Wset, g p) ^ 2 := by ring
      _ ≤ (((U₀.card : ℝ) * (Wset.card : ℝ))⁻¹) ^ 2 *
            (((U₀ ×ˢ Wset).card : ℝ) * ∑ p ∈ U₀ ×ˢ Wset, (g p) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = ((U₀.card : ℝ) * (Wset.card : ℝ))⁻¹ * ∑ p ∈ U₀ ×ˢ Wset, (g p) ^ 2 := by
          rw [Finset.card_product, Nat.cast_mul]
          field_simp [hU0_pos.ne', hW_pos.ne']
  refine hsq_le.trans ?_
  rw [Finset.sum_product, mul_inv_rev, mul_comm ((Wset.card : ℝ)⁻¹), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u₀ hu₀ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun w hw => ?_
  exact Finset.single_le_sum
    (f := fun a => ‖((Hset.card : ℂ)⁻¹) * ∑ h ∈ Hset, Ψ u₀ a h * F u₀ w h‖ ^ 2)
    (fun a _ => sq_nonneg (‖((Hset.card : ℂ)⁻¹) * ∑ h ∈ Hset, Ψ u₀ a h * F u₀ w h‖))
    (hU_mem u₀ hu₀ w hw)

/-- Helper: character orthogonality on `Finset.range L` for `r, s ∈ range L`. -/
private lemma char_orth_range {L : ℕ} (hL : 0 < L) {r s : ℕ} (hr : r < L) (hs : s < L) :
    ∑ z ∈ Finset.range L, eAdd (((r : ℝ) - (s : ℝ)) * (z : ℝ) / (L : ℝ)) =
      if r = s then (L : ℂ) else 0 := by
  by_cases hrs : r = s
  · subst hrs; simp [eAdd_zero]
  · simp only [hrs, ↓reduceIte]
    set ω : ℂ := eAdd (((r : ℝ) - (s : ℝ)) / (L : ℝ))
    have hgeom : ∀ z : ℕ, eAdd (((r : ℝ) - (s : ℝ)) * (z : ℝ) / (L : ℝ)) = ω ^ z := by
      intro z
      induction z with
      | zero => simp [eAdd_zero]
      | succ k ih =>
        rw [pow_succ, ← ih, ← eAdd_add]
        congr 1; push_cast; ring
    simp_rw [hgeom]
    have hω_ne : ω ≠ 1 := by
      intro h1
      have harg : ∃ m : ℤ, ((r : ℝ) - (s : ℝ)) / (L : ℝ) = (m : ℝ) := by
        unfold ω eAdd at h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨m, hm⟩ := h1
        refine ⟨m, ?_⟩
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne')) Complex.I_ne_zero
        have hm' : ((((r : ℝ) - (s : ℝ)) / (L : ℝ) : ℝ) : ℂ) = (m : ℂ) := by
          apply mul_left_cancel₀ hpi
          calc (2 * Real.pi * Complex.I) * ((((r : ℝ) - (s : ℝ)) / (L : ℝ) : ℝ) : ℂ)
              = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
            _ = (2 * Real.pi * Complex.I) * (m : ℂ) := by ring
        exact_mod_cast hm'
      obtain ⟨m, hm⟩ := harg
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
      have hdiff : (r : ℝ) - (s : ℝ) = (m : ℝ) * (L : ℝ) := by
        rw [div_eq_iff hLpos.ne'] at hm; exact hm
      have hdiffZ : (r : ℤ) - (s : ℤ) = m * (L : ℤ) := by exact_mod_cast hdiff
      have hlt : |(r : ℤ) - (s : ℤ)| < (L : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
      have hne0 : (r : ℤ) - (s : ℤ) ≠ 0 := by omega
      have hm0 : m ≠ 0 := by intro h0; subst h0; simp at hdiffZ; exact hne0 hdiffZ
      have hm1 : 1 ≤ |m| := Int.one_le_abs hm0
      have : (L : ℤ) ≤ |m * (L : ℤ)| := by
        rw [abs_mul, abs_of_pos (by exact_mod_cast hL : (0 : ℤ) < L)]
        nlinarith
      rw [← hdiffZ] at this; omega
    have hωL : ω ^ L = 1 := by
      rw [← hgeom L]
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
      have harg : ((r : ℝ) - (s : ℝ)) * (L : ℝ) / (L : ℝ) = (((r : ℤ) - (s : ℤ) : ℤ) : ℝ) := by
        rw [mul_div_cancel_right₀ _ hLpos.ne']; push_cast; ring
      rw [harg, eAdd_int]
    have hsum := geom_sum_mul ω L
    rw [hωL, sub_self] at hsum
    exact (mul_eq_zero.1 hsum).resolve_right (sub_ne_zero.2 hω_ne)

/-- **Plancherel / Parseval Shift Bound on `ℤ/Lℤ` (`thm:mbase_arbitrary_nonlinear`)**:
For `L ≥ 1`, `1 ≤ H₀ ≤ L`, `gcd(Q', L) = 1`, `L`-periodic `F : ℕ → ℂ`, `1`-bounded `Ψ : ℕ → ℂ`,
and Fourier transform `F̂(r) = (1 / L) ∑_{z < L} F(z) e(-r z / L)`:
if `‖F̂(r)‖ ≤ M_hat` for all `r < L`, then
`(1 / L) ∑_{w < L} ‖(1 / H₀) ∑_{h < H₀} Ψ(h) F(u₀ + Q' w + h)‖² ≤ (L / H₀) * M_hat²`. -/
theorem plancherel_ap_shift_bound {L H₀ Q' u₀ : ℕ} (hL : 0 < L) (hH₀ : 0 < H₀) (hHL : H₀ ≤ L)
    (hcop : Nat.Coprime Q' L) (F Ψ : ℕ → ℂ)
    (hF_per : ∀ n, F (n % L) = F n)
    (hΨ : ∀ h < H₀, ‖Ψ h‖ ≤ 1)
    {M_hat : ℝ} (_hM0 : 0 ≤ M_hat)
    (hHat : ∀ r < L, ‖((L : ℂ)⁻¹) * ∑ z ∈ Finset.range L, F z * eAdd (-((r : ℝ) * (z : ℝ)) / (L : ℝ))‖ ≤ M_hat) :
    ((L : ℝ)⁻¹) * ∑ w ∈ Finset.range L,
        ‖((H₀ : ℂ)⁻¹) * ∑ h ∈ Finset.range H₀, Ψ h * F (u₀ + Q' * w + h)‖ ^ 2 ≤
      ((L : ℝ) / (H₀ : ℝ)) * M_hat ^ 2 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hHpos : (0 : ℝ) < (H₀ : ℝ) := by exact_mod_cast hH₀
  have hLC : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  -- Step 1: reindex w ↦ z = (u₀ + Q' * w) % L using gcd(Q', L) = 1
  have hreindex : ∑ w ∈ Finset.range L,
      ‖((H₀ : ℂ)⁻¹) * ∑ h ∈ Finset.range H₀, Ψ h * F (u₀ + Q' * w + h)‖ ^ 2 =
      ∑ z ∈ Finset.range L,
      ‖((H₀ : ℂ)⁻¹) * ∑ h ∈ Finset.range H₀, Ψ h * F (z + h)‖ ^ 2 := by
    have : NeZero L := ⟨hL.ne'⟩
    let qU : (ZMod L)ˣ := ZMod.unitOfCoprime Q' hcop
    have hq_mul_inv : (qU : ZMod L) * ((qU⁻¹ : (ZMod L)ˣ) : ZMod L) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hq_inv_mul : ((qU⁻¹ : (ZMod L)ˣ) : ZMod L) * (qU : ZMod L) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    refine Finset.sum_nbij'
      (fun w => (u₀ + Q' * w) % L)
      (fun z => ((((z : ZMod L) - (u₀ : ZMod L)) * ((qU⁻¹ : (ZMod L)ˣ) : ZMod L)).val)) ?_ ?_ ?_ ?_ ?_
    · intro w _; exact Finset.mem_range.2 (Nat.mod_lt _ hL)
    · intro z _; exact Finset.mem_range.2 (ZMod.val_lt _)
    · intro w hw
      have hwL : w < L := Finset.mem_range.1 hw
      have hcast : (((u₀ + Q' * w) % L : ℕ) : ZMod L) = (u₀ : ZMod L) + (qU : ZMod L) * (w : ZMod L) := by
        rw [ZMod.natCast_mod]; push_cast; simp [qU]
      rw [hcast]
      have hsimp : ((u₀ : ZMod L) + (qU : ZMod L) * (w : ZMod L) - (u₀ : ZMod L)) * ((qU⁻¹ : (ZMod L)ˣ) : ZMod L) =
          (w : ZMod L) := by
        rw [add_sub_cancel_left, mul_comm (qU : ZMod L), mul_assoc, hq_mul_inv, mul_one]
      rw [hsimp, ZMod.val_cast_of_lt hwL]
    · intro z hz
      have hzL : z < L := Finset.mem_range.1 hz
      have hmod : (((u₀ + Q' * ((((z : ZMod L) - (u₀ : ZMod L)) * ((qU⁻¹ : (ZMod L)ˣ) : ZMod L)).val)) : ℕ) : ZMod L) =
          (z : ZMod L) := by
        push_cast
        rw [ZMod.natCast_zmod_val]
        have hq : (Q' : ZMod L) = (qU : ZMod L) := by simp [qU]
        rw [hq, mul_comm (qU : ZMod L), mul_assoc, hq_inv_mul, mul_one, add_sub_cancel]
      have hval := congrArg ZMod.val hmod
      rwa [ZMod.val_natCast, ZMod.val_cast_of_lt hzL] at hval
    · intro w _
      congr 3
      refine Finset.sum_congr rfl fun h _ => ?_
      congr 1
      rw [← hF_per (u₀ + Q' * w + h), ← hF_per ((u₀ + Q' * w) % L + h), Nat.mod_add_mod]
  rw [hreindex]
  -- Step 2: Fourier inversion for F(z + h)
  let Fhat : ℕ → ℂ := fun r =>
    ((L : ℂ)⁻¹) * ∑ y ∈ Finset.range L, F y * eAdd (-((r : ℝ) * (y : ℝ)) / (L : ℝ))
  let Phat : ℕ → ℂ := fun r =>
    ∑ h ∈ Finset.range H₀, Ψ h * eAdd (((r : ℝ) * (h : ℝ)) / (L : ℝ))
  have hF_inv : ∀ n : ℕ, F n = ∑ r ∈ Finset.range L, Fhat r * eAdd (((r : ℝ) * (n : ℝ)) / (L : ℝ)) := by
    intro n
    rw [← hF_per n]
    set m := n % L
    set q := n / L
    have hm : m < L := Nat.mod_lt n hL
    have heq : ∑ r ∈ Finset.range L, Fhat r * eAdd (((r : ℝ) * (n : ℝ)) / (L : ℝ)) =
        ∑ r ∈ Finset.range L, Fhat r * eAdd (((r : ℝ) * (m : ℝ)) / (L : ℝ)) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      have hn : (n : ℝ) = (m : ℝ) + (L : ℝ) * (q : ℝ) := by
        have := Nat.div_add_mod n L
        dsimp [m, q]; exact_mod_cast (by linarith : n = n % L + L * (n / L))
      rw [hn]
      have harg : (r : ℝ) * ((m : ℝ) + (L : ℝ) * (q : ℝ)) / (L : ℝ) =
          (r : ℝ) * (m : ℝ) / (L : ℝ) + (((r * q : ℕ) : ℤ) : ℝ) := by
        push_cast; field_simp [hLpos.ne']
      rw [harg, eAdd_add, eAdd_int, mul_one]
    rw [heq]
    simp only [Fhat, mul_assoc, ← Finset.mul_sum]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ y ∈ Finset.range L,
        ∑ r ∈ Finset.range L, F y * eAdd (-((r : ℝ) * (y : ℝ)) / (L : ℝ)) * eAdd ((r : ℝ) * (m : ℝ) / (L : ℝ)) =
        F y * (if m = y then (L : ℂ) else 0) := by
      intro y hy
      rw [← char_orth_range hL hm (Finset.mem_range.1 hy), Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_assoc, ← eAdd_add]
      congr 2; ring
    rw [Finset.sum_congr rfl hinner]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_range.2 hm, ↓reduceIte]
    rw [mul_left_comm ((L : ℂ)⁻¹), inv_mul_cancel₀ hLC, mul_one]
  -- Step 3: Plancherel identity
  have hG_eq : ∀ z : ℕ, ∑ h ∈ Finset.range H₀, Ψ h * F (z + h) =
      ∑ r ∈ Finset.range L, (Fhat r * Phat r) * eAdd (((r : ℝ) * (z : ℝ)) / (L : ℝ)) := by
    intro z
    have h1 : ∀ h ∈ Finset.range H₀,
        Ψ h * F (z + h) = ∑ r ∈ Finset.range L,
          Fhat r * (Ψ h * eAdd (((r : ℝ) * (h : ℝ)) / (L : ℝ))) * eAdd (((r : ℝ) * (z : ℝ)) / (L : ℝ)) := by
      intro h _
      rw [hF_inv (z + h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have harg : (r : ℝ) * ((z + h : ℕ) : ℝ) / (L : ℝ) =
          (r : ℝ) * (h : ℝ) / (L : ℝ) + (r : ℝ) * (z : ℝ) / (L : ℝ) := by push_cast; ring
      rw [harg, eAdd_add]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Phat, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have hplanch : ∀ c : ℕ → ℂ,
      ∑ z ∈ Finset.range L, ‖∑ r ∈ Finset.range L, c r * eAdd (((r : ℝ) * (z : ℝ)) / (L : ℝ))‖ ^ 2 =
      (L : ℝ) * ∑ r ∈ Finset.range L, ‖c r‖ ^ 2 := by
    intro c
    have hC : ((∑ z ∈ Finset.range L,
        ‖∑ r ∈ Finset.range L, c r * eAdd (((r : ℝ) * (z : ℝ)) / (L : ℝ))‖ ^ 2 : ℝ) : ℂ) =
        ((L : ℝ) * ∑ r ∈ Finset.range L, ‖c r‖ ^ 2 : ℝ) := by
      push_cast
      have hterm : ∀ z ∈ Finset.range L,
          ((‖∑ r ∈ Finset.range L, c r * eAdd (((r : ℝ) * (z : ℝ)) / (L : ℝ))‖ : ℂ) ^ 2) =
          ∑ r ∈ Finset.range L, ∑ s ∈ Finset.range L,
            c r * starRingEnd ℂ (c s) * eAdd (((r : ℝ) - (s : ℝ)) * (z : ℝ) / (L : ℝ)) := by
        intro z _
        rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [map_mul]
        have hconj : starRingEnd ℂ (eAdd (((s : ℝ) * (z : ℝ)) / (L : ℝ))) =
            eAdd (-((s : ℝ) * (z : ℝ)) / (L : ℝ)) := by
          unfold eAdd
          rw [← Complex.exp_conj]
          congr 1; simp [Complex.conj_ofReal, map_ofNat]; ring
        rw [hconj]
        have harg : (r : ℝ) * (z : ℝ) / (L : ℝ) + -((s : ℝ) * (z : ℝ)) / (L : ℝ) =
            ((r : ℝ) - (s : ℝ)) * (z : ℝ) / (L : ℝ) := by ring
        calc c r * eAdd ((r : ℝ) * (z : ℝ) / (L : ℝ)) *
              (starRingEnd ℂ (c s) * eAdd (-((s : ℝ) * (z : ℝ)) / (L : ℝ)))
            = c r * starRingEnd ℂ (c s) *
              (eAdd ((r : ℝ) * (z : ℝ) / (L : ℝ)) * eAdd (-((s : ℝ) * (z : ℝ)) / (L : ℝ))) := by ring
          _ = c r * starRingEnd ℂ (c s) * eAdd (((r : ℝ) - (s : ℝ)) * (z : ℝ) / (L : ℝ)) := by
              rw [← eAdd_add, harg]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      have hswap2 : ∀ r ∈ Finset.range L,
          ∑ z ∈ Finset.range L, ∑ s ∈ Finset.range L,
            c r * starRingEnd ℂ (c s) * eAdd (((r : ℝ) - (s : ℝ)) * (z : ℝ) / (L : ℝ)) =
          (L : ℂ) * (‖c r‖ : ℂ) ^ 2 := by
        intro r hr
        rw [Finset.sum_comm]
        have hinner : ∀ s ∈ Finset.range L,
            ∑ z ∈ Finset.range L,
              c r * starRingEnd ℂ (c s) * eAdd (((r : ℝ) - (s : ℝ)) * (z : ℝ) / (L : ℝ)) =
            c r * starRingEnd ℂ (c s) * (if r = s then (L : ℂ) else 0) := by
          intro s hs
          rw [← Finset.mul_sum, char_orth_range hL (Finset.mem_range.1 hr) (Finset.mem_range.1 hs)]
        rw [Finset.sum_congr rfl hinner]
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq, hr, ↓reduceIte]
        rw [← Complex.mul_conj']; ring
      rw [Finset.sum_congr rfl hswap2, ← Finset.mul_sum]
    exact_mod_cast hC
  -- Step 4: Bound ∑_{r < L} ‖Phat r‖² ≤ L * H₀
  have hPhat_sum : ∑ r ∈ Finset.range L, ‖Phat r‖ ^ 2 ≤ (L : ℝ) * (H₀ : ℝ) := by
    let ψExt : ℕ → ℂ := fun h => if h < H₀ then Ψ h else 0
    have hP_eq : ∀ r : ℕ, Phat r = ∑ h ∈ Finset.range L, ψExt h * eAdd (((h : ℝ) * (r : ℝ)) / (L : ℝ)) := by
      intro r
      dsimp [Phat, ψExt]
      have hsub : Finset.range H₀ ⊆ Finset.range L := Finset.range_mono hHL
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun h hh => ?_
        simp only [Finset.mem_range.1 hh, ↓reduceIte]
        congr 2; ring
      · intro h _ hnot; simp [Finset.mem_range] at hnot; simp [hnot]
    simp_rw [hP_eq]
    rw [hplanch ψExt]
    refine mul_le_mul_of_nonneg_left ?_ hLpos.le
    have hsub : Finset.range H₀ ⊆ Finset.range L := Finset.range_mono hHL
    rw [← Finset.sum_subset hsub]
    · calc ∑ h ∈ Finset.range H₀, ‖ψExt h‖ ^ 2
          ≤ ∑ _h ∈ Finset.range H₀, (1 : ℝ) := by
            refine Finset.sum_le_sum fun h hh => ?_
            have hlt := Finset.mem_range.1 hh
            simp only [ψExt, hlt, ↓reduceIte]
            have := hΨ h hlt
            nlinarith [norm_nonneg (Ψ h)]
        _ = (H₀ : ℝ) := by simp
    · intro h _ hnot; simp [Finset.mem_range] at hnot; simp [ψExt, hnot]
  -- Step 5: Assemble
  have hLHS : ∑ z ∈ Finset.range L, ‖((H₀ : ℂ)⁻¹) * ∑ h ∈ Finset.range H₀, Ψ h * F (z + h)‖ ^ 2 =
      ((H₀ : ℝ) ^ 2)⁻¹ * ((L : ℝ) * ∑ r ∈ Finset.range L, ‖Fhat r‖ ^ 2 * ‖Phat r‖ ^ 2) := by
    have hnorm : ∀ z : ℕ,
        ‖((H₀ : ℂ)⁻¹) * ∑ h ∈ Finset.range H₀, Ψ h * F (z + h)‖ ^ 2 =
        ((H₀ : ℝ) ^ 2)⁻¹ * ‖∑ r ∈ Finset.range L, (Fhat r * Phat r) * eAdd (((r : ℝ) * (z : ℝ)) / (L : ℝ))‖ ^ 2 := by
      intro z
      rw [hG_eq z, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
    simp_rw [hnorm, ← Finset.mul_sum, hplanch (fun r => Fhat r * Phat r)]
    congr 2
    refine Finset.sum_congr rfl fun r _ => by rw [norm_mul, mul_pow]
  rw [hLHS]
  have hsum_le : ∑ r ∈ Finset.range L, ‖Fhat r‖ ^ 2 * ‖Phat r‖ ^ 2 ≤ M_hat ^ 2 * ((L : ℝ) * (H₀ : ℝ)) := by
    calc ∑ r ∈ Finset.range L, ‖Fhat r‖ ^ 2 * ‖Phat r‖ ^ 2
        ≤ ∑ r ∈ Finset.range L, M_hat ^ 2 * ‖Phat r‖ ^ 2 := by
          refine Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact pow_le_pow_left₀ (norm_nonneg _) (hHat r (Finset.mem_range.1 hr)) 2
      _ = M_hat ^ 2 * ∑ r ∈ Finset.range L, ‖Phat r‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ M_hat ^ 2 * ((L : ℝ) * (H₀ : ℝ)) := mul_le_mul_of_nonneg_left hPhat_sum (sq_nonneg _)
  calc ((L : ℝ)⁻¹) * (((H₀ : ℝ) ^ 2)⁻¹ * ((L : ℝ) * ∑ r ∈ Finset.range L, ‖Fhat r‖ ^ 2 * ‖Phat r‖ ^ 2))
      ≤ ((L : ℝ)⁻¹) * (((H₀ : ℝ) ^ 2)⁻¹ * ((L : ℝ) * (M_hat ^ 2 * ((L : ℝ) * (H₀ : ℝ))))) := by
        gcongr
    _ = ((L : ℝ) / (H₀ : ℝ)) * M_hat ^ 2 := by field_simp [hLpos.ne', hHpos.ne']

/-! ## Part 2: `lem:fejer_sobolev_carry` — Fejér–Sobolev Base-`g₂` Carry Isolation on `𝒜_D(R)` -/

/-- Missing-digit Cantor set `𝒜_D(R) ⊆ [0, g^R)` defined recursively by base-`g` digits in `D`. -/
def cantorSet (g : ℕ) (D : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | R + 1 => (D ×ˢ cantorSet g D R).image (fun p => p.1 + g * p.2)

lemma cantorSet_lt {g : ℕ} {D : Finset ℕ} (hD : ∀ d ∈ D, d < g) :
    ∀ R n, n ∈ cantorSet g D R → n < g ^ R := by
  intro R
  induction R with
  | zero => intro n hn; simp [cantorSet] at hn; subst hn; simp
  | succ R ih =>
    intro n hn
    simp only [cantorSet, Finset.mem_image, Finset.mem_product] at hn
    obtain ⟨⟨d, m⟩, ⟨hd, hm⟩, rfl⟩ := hn
    have h1 := hD d hd
    have h2 := ih m hm
    rw [pow_succ']
    nlinarith

/-- Exact cardinality `|𝒜_D(R)| = |D|^R`. -/
theorem card_cantorSet {g : ℕ} {D : Finset ℕ} (hD : ∀ d ∈ D, d < g) (R : ℕ) :
    (cantorSet g D R).card = D.card ^ R := by
  induction R with
  | zero => simp [cantorSet]
  | succ R ih =>
    unfold cantorSet
    rw [Finset.card_image_of_injOn, Finset.card_product, ih, pow_succ']
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
    have h1 : p₁.1 < g := hD p₁.1 hp₁.1
    have h2 : p₂.1 < g := hD p₂.1 hp₂.1
    have hg0 : 0 < g := by omega
    have hmod := congrArg (· % g) heq
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
    have hdiv := congrArg (· / g) heq
    rw [Nat.add_mul_div_left _ _ hg0, Nat.add_mul_div_left _ _ hg0,
      Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, zero_add, zero_add] at hdiv
    exact Prod.ext hmod hdiv

/-- Single-digit Fourier factor `ψ_D(θ) = (1 / |D|) ∑_{d ∈ D} e(θ d)`. -/
noncomputable def psiD (D : Finset ℕ) (θ : ℝ) : ℂ :=
  ((D.card : ℂ)⁻¹) * ∑ d ∈ D, eAdd (θ * (d : ℝ))

/-- Normalized Cantor Fourier transform `Φ_{D, R}(θ) = |D|^{-R} ∑_{n ∈ 𝒜_D(R)} e(θ n)`. -/
noncomputable def cantorFourier (g : ℕ) (D : Finset ℕ) (R : ℕ) (θ : ℝ) : ℂ :=
  (((D.card : ℂ) ^ R)⁻¹) * ∑ n ∈ cantorSet g D R, eAdd (θ * (n : ℝ))

lemma norm_psiD_le_one {D : Finset ℕ} (hD : D.Nonempty) (θ : ℝ) : ‖psiD D θ‖ ≤ 1 := by
  unfold psiD
  have hpos : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hD.card_pos
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (D.card : ℝ)⁻¹ * ‖∑ d ∈ D, eAdd (θ * (d : ℝ))‖
      ≤ (D.card : ℝ)⁻¹ * ∑ d ∈ D, ‖eAdd (θ * (d : ℝ))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = (D.card : ℝ)⁻¹ * (D.card : ℝ) := by simp [norm_eAdd]
    _ = 1 := inv_mul_cancel₀ hpos.ne'

lemma psiD_add_int (D : Finset ℕ) (θ : ℝ) (k : ℤ) : psiD D (θ + (k : ℝ)) = psiD D θ := by
  unfold psiD; congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [add_mul, eAdd_add]
  have : eAdd ((k : ℝ) * (d : ℝ)) = 1 := by
    have : (k : ℝ) * (d : ℝ) = ((k * (d : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [this, eAdd_int]
  rw [this, mul_one]

/-- Exact product factorization `Φ_{D, R}(θ) = ∏_{j < R} ψ_D(g^j θ)`. -/
theorem cantorFourier_eq_prod {g : ℕ} {D : Finset ℕ} (hD : ∀ d ∈ D, d < g) (R : ℕ) (θ : ℝ) :
    cantorFourier g D R θ = ∏ j ∈ Finset.range R, psiD D ((g : ℝ) ^ j * θ) := by
  induction R generalizing θ with
  | zero => simp [cantorFourier, cantorSet, mul_zero, eAdd_zero]
  | succ R ih =>
    unfold cantorFourier cantorSet
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 + g * p.2) ↑(D ×ˢ cantorSet g D R) := by
      intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
      have h1 : p₁.1 < g := hD p₁.1 hp₁.1
      have h2 : p₂.1 < g := hD p₂.1 hp₂.1
      have hg0 : 0 < g := by omega
      have hmod := congrArg (· % g) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
      have hdiv := congrArg (· / g) heq
      rw [Nat.add_mul_div_left _ _ hg0, Nat.add_mul_div_left _ _ hg0,
        Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, zero_add, zero_add] at hdiv
      exact Prod.ext hmod hdiv
    rw [Finset.sum_image hinj, Finset.sum_product]
    have hsplit : ∑ d ∈ D, ∑ m ∈ cantorSet g D R, eAdd (θ * ((d + g * m : ℕ) : ℝ)) =
        (∑ d ∈ D, eAdd (θ * (d : ℝ))) * ∑ m ∈ cantorSet g D R, eAdd (((g : ℝ) * θ) * (m : ℝ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← eAdd_add]; congr 1; push_cast; ring
    rw [hsplit, pow_succ', mul_inv]
    have hfac : (((D.card : ℂ)⁻¹) * ((D.card : ℂ) ^ R)⁻¹) *
        ((∑ d ∈ D, eAdd (θ * (d : ℝ))) * ∑ m ∈ cantorSet g D R, eAdd (((g : ℝ) * θ) * (m : ℝ))) =
        psiD D θ * cantorFourier g D R ((g : ℝ) * θ) := by
      unfold psiD cantorFourier; ring
    rw [hfac, ih ((g : ℝ) * θ), Finset.prod_range_succ', mul_comm (psiD D θ)]
    have h0 : psiD D ((g : ℝ) ^ 0 * θ) = psiD D θ := by rw [pow_zero, one_mul]
    rw [h0]
    refine congrArg (· * psiD D θ) (Finset.prod_congr rfl fun j _ => ?_)
    have hpow : (g : ℝ) ^ j * ((g : ℝ) * θ) = (g : ℝ) ^ (j + 1) * θ := by rw [pow_succ]; ring
    rw [hpow]

/-- Scale truncation bound `‖Φ_{D, R}(θ)‖ ≤ ‖Φ_{D, L}(θ)‖` for `L ≤ R`. -/
theorem cantorFourier_split_norm_le {g : ℕ} {D : Finset ℕ} (hD : ∀ d ∈ D, d < g) (hDne : D.Nonempty)
    {L R : ℕ} (hLR : L ≤ R) (θ : ℝ) :
    ‖cantorFourier g D R θ‖ ≤ ‖cantorFourier g D L θ‖ := by
  rw [cantorFourier_eq_prod hD R θ, cantorFourier_eq_prod hD L θ, norm_prod, norm_prod]
  have hsplit : Finset.range R = Finset.range L ∪ Finset.Ico L R := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range L) (Finset.Ico L R) := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; omega
  rw [hsplit, Finset.prod_union hdisj]
  have htail : ∏ j ∈ Finset.Ico L R, ‖psiD D ((g : ℝ) ^ j * θ)‖ ≤ 1 := by
    calc ∏ j ∈ Finset.Ico L R, ‖psiD D ((g : ℝ) ^ j * θ)‖
        ≤ ∏ _j ∈ Finset.Ico L R, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => norm_psiD_le_one hDne _)
      _ = 1 := by simp
  exact (mul_le_mul_of_nonneg_left htail (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans
    (by rw [mul_one])

/-- Helper: `1`-D interval subdivision of `∫ x in 0..1, f x` into `g` pieces for real-valued continuous `f`. -/
private lemma integral_zero_one_subdivide_real {g : ℕ} (hg : 0 < g) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x in (0 : ℝ)..1, f x) =
      ((g : ℝ)⁻¹) * ∑ a ∈ Finset.range g, ∫ u in (0 : ℝ)..1, f (((a : ℝ) + u) / (g : ℝ)) := by
  have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hsplit : ∀ k : ℕ, (∫ x in (0 : ℝ)..((k : ℝ) / (g : ℝ)), f x) =
      ((g : ℝ)⁻¹) * ∑ a ∈ Finset.range k, ∫ u in (0 : ℝ)..1, f (((a : ℝ) + u) / (g : ℝ)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ← ih]
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := (0 : ℝ)) (b := (k : ℝ) / (g : ℝ)) (c := ((k + 1 : ℕ) : ℝ) / (g : ℝ))
        (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
      rw [← hadj]
      congr 1
      have hsub := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := (1 : ℝ))
        (c := (g : ℝ)⁻¹) (d := (k : ℝ) / (g : ℝ)) (f := f) (inv_ne_zero hgpos.ne')
      have heq_fn : ∀ u : ℝ, f ((g : ℝ)⁻¹ * u + (k : ℝ) / (g : ℝ)) = f (((k : ℝ) + u) / (g : ℝ)) := by
        intro u; congr 1; ring
      simp_rw [heq_fn] at hsub
      have htop : (g : ℝ)⁻¹ + (k : ℝ) / (g : ℝ) = ((k + 1 : ℕ) : ℝ) / (g : ℝ) := by push_cast; ring
      rw [mul_zero, zero_add, mul_one, htop, inv_inv] at hsub
      have hsub2 := congrArg (fun z => (g : ℝ)⁻¹ * z) hsub
      simp only [smul_eq_mul] at hsub2
      rw [← mul_assoc, inv_mul_cancel₀ hgpos.ne', one_mul] at hsub2
      exact hsub2.symm
  have h := hsplit g
  rwa [div_self hgpos.ne'] at h

/-- **Exact `g`-Adic `L¹` Product Induction**:
For `g ≥ 1` and `1`-periodic continuous nonnegative functions `w 0, …, w (L - 1)` with
`∀ j β, ∑_{a < g} w j ((a + β) / g) ≤ C j`:
`∫ θ in 0..1, ∏ j ∈ range L, w j (g^j θ) ≤ ∏ j ∈ range L, (C j / g)`. -/
theorem integral_prod_dilated_le {g : ℕ} (hg : 0 < g) :
    ∀ (L : ℕ) (w : ℕ → ℝ → ℝ) (C : ℕ → ℝ),
      (∀ j < L, Continuous (w j)) →
      (∀ j < L, ∀ x, 0 ≤ w j x) →
      (∀ j < L, ∀ x (k : ℤ), w j (x + (k : ℝ)) = w j x) →
      (∀ j < L, ∀ β, ∑ a ∈ Finset.range g, w j (((a : ℝ) + β) / (g : ℝ)) ≤ C j) →
      (∫ θ in (0 : ℝ)..1, ∏ j ∈ Finset.range L, w j ((g : ℝ) ^ j * θ)) ≤
        ∏ j ∈ Finset.range L, (C j / (g : ℝ)) := by
  intro L
  induction L with
  | zero => intro _ _ _ _ _ _; simp
  | succ L ih =>
    intro w C hcont hnn hper hC
    have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
    have hcont_prod : Continuous (fun θ : ℝ => ∏ j ∈ Finset.range (L + 1), w j ((g : ℝ) ^ j * θ)) :=
      continuous_prod_aux _ fun j hj => (hcont j (Finset.mem_range.1 hj)).comp (continuous_const.mul continuous_id)
    rw [integral_zero_one_subdivide_real hg _ hcont_prod]
    have hshift : ∀ a ∈ Finset.range g,
        (∫ u in (0 : ℝ)..1, ∏ j ∈ Finset.range (L + 1), w j ((g : ℝ) ^ j * (((a : ℝ) + u) / (g : ℝ)))) =
        ∫ u in (0 : ℝ)..1, w 0 (((a : ℝ) + u) / (g : ℝ)) *
          ∏ j ∈ Finset.range L, w (j + 1) ((g : ℝ) ^ j * u) := by
      intro a _
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [Finset.prod_range_succ', pow_zero, one_mul, mul_comm (w 0 _)]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have harg : (g : ℝ) ^ (j + 1) * (((a : ℝ) + u) / (g : ℝ)) =
          (g : ℝ) ^ j * u + (((g ^ j * a : ℕ) : ℤ) : ℝ) := by
        rw [pow_succ]; push_cast; field_simp [hgpos.ne']; ring
      rw [harg, hper (j + 1) (by have := Finset.mem_range.1 hj; omega)]
    rw [Finset.sum_congr rfl hshift]
    have hint_a : ∀ a ∈ Finset.range g, IntervalIntegrable
        (fun u : ℝ => w 0 (((a : ℝ) + u) / (g : ℝ)) * ∏ j ∈ Finset.range L, w (j + 1) ((g : ℝ) ^ j * u))
        volume 0 1 := by
      intro a _
      have hc1 : Continuous (fun u : ℝ => w 0 (((a : ℝ) + u) / (g : ℝ))) :=
        (hcont 0 (Nat.zero_lt_succ L)).comp ((continuous_const.add continuous_id).div_const _)
      have hc2 : Continuous (fun u : ℝ => ∏ j ∈ Finset.range L, w (j + 1) ((g : ℝ) ^ j * u)) :=
        continuous_prod_aux _ fun j hj =>
          (hcont (j + 1) (by have := Finset.mem_range.1 hj; omega)).comp (continuous_const.mul continuous_id)
      exact (hc1.mul hc2).intervalIntegrable 0 1
    rw [← integral_finset_sum_r (Finset.range g) 0 1 hint_a]
    have hpt : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        (∑ a ∈ Finset.range g, w 0 (((a : ℝ) + u) / (g : ℝ)) *
          ∏ j ∈ Finset.range L, w (j + 1) ((g : ℝ) ^ j * u)) ≤
        C 0 * ∏ j ∈ Finset.range L, w (j + 1) ((g : ℝ) ^ j * u) := by
      intro u _
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hC 0 (Nat.zero_lt_succ L) u)
        (Finset.prod_nonneg fun j hj => hnn (j + 1) (by have := Finset.mem_range.1 hj; omega) _)
    have hcont_tail : Continuous (fun u : ℝ => ∏ j ∈ Finset.range L, w (j + 1) ((g : ℝ) ^ j * u)) :=
      continuous_prod_aux _ fun j hj =>
        (hcont (j + 1) (by have := Finset.mem_range.1 hj; omega)).comp (continuous_const.mul continuous_id)
    have hmono : (∫ u in (0 : ℝ)..1, ∑ a ∈ Finset.range g, w 0 (((a : ℝ) + u) / (g : ℝ)) *
          ∏ j ∈ Finset.range L, w (j + 1) ((g : ℝ) ^ j * u)) ≤
        ∫ u in (0 : ℝ)..1, C 0 * ∏ j ∈ Finset.range L, w (j + 1) ((g : ℝ) ^ j * u) := by
      refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ hpt
      · exact intervalIntegrable_sum_r _ 0 1 hint_a
      · exact (continuous_const.mul hcont_tail).intervalIntegrable 0 1
    rw [intervalIntegral.integral_const_mul] at hmono
    have hC0_nn : 0 ≤ C 0 :=
      (Finset.sum_nonneg fun a _ => hnn 0 (Nat.zero_lt_succ L) _).trans (hC 0 (Nat.zero_lt_succ L) 0)
    have hIH := ih (fun j => w (j + 1)) (fun j => C (j + 1))
      (fun j hj => hcont (j + 1) (by omega))
      (fun j hj => hnn (j + 1) (by omega))
      (fun j hj => hper (j + 1) (by omega))
      (fun j hj => hC (j + 1) (by omega))
    rw [Finset.prod_range_succ']
    calc (g : ℝ)⁻¹ * (∫ u in (0 : ℝ)..1, ∑ a ∈ Finset.range g, w 0 (((a : ℝ) + u) / (g : ℝ)) *
            ∏ j ∈ Finset.range L, w (j + 1) ((g : ℝ) ^ j * u))
        ≤ (g : ℝ)⁻¹ * (C 0 * ∫ u in (0 : ℝ)..1, ∏ j ∈ Finset.range L, w (j + 1) ((g : ℝ) ^ j * u)) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ ≤ (g : ℝ)⁻¹ * (C 0 * ∏ j ∈ Finset.range L, (C (j + 1) / (g : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hIH hC0_nn) (by positivity)
      _ = (∏ j ∈ Finset.range L, (C (j + 1) / (g : ℝ))) * (C 0 / (g : ℝ)) := by ring

/-- **`L¹` Norm Bound for `Φ_{D, L}`**:
If `∀ β, ∑_{a < g} ‖ψ_D((a + β)/g)‖ ≤ M_D`, then `∫_0^1 ‖Φ_{D, L}(θ)‖ dθ ≤ (M_D / g)^L`. -/
theorem cantorFourier_L1_le {g : ℕ} (hg : 0 < g) {D : Finset ℕ} (hD : ∀ d ∈ D, d < g)
    {M_D : ℝ} (hMD : ∀ β, ∑ a ∈ Finset.range g, ‖psiD D (((a : ℝ) + β) / (g : ℝ))‖ ≤ M_D)
    (L : ℕ) :
    (∫ θ in (0 : ℝ)..1, ‖cantorFourier g D L θ‖) ≤ (M_D / (g : ℝ)) ^ L := by
  have heq : ∀ θ : ℝ, ‖cantorFourier g D L θ‖ = ∏ j ∈ Finset.range L, ‖psiD D ((g : ℝ) ^ j * θ)‖ := by
    intro θ; rw [cantorFourier_eq_prod hD L θ, norm_prod]
  simp_rw [heq]
  have hcont : Continuous (fun θ : ℝ => ‖psiD D θ‖) := by
    refine Continuous.norm ?_
    unfold psiD eAdd
    exact continuous_const.mul (continuous_sum_aux _ fun d _ =>
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const))))
  have h := integral_prod_dilated_le hg L (fun _ θ => ‖psiD D θ‖) (fun _ => M_D)
    (fun _ _ => hcont) (fun _ _ _ => norm_nonneg _)
    (fun _ _ x k => by rw [psiD_add_int]) (fun _ _ β => hMD β)
  rw [Finset.prod_const, Finset.card_range] at h
  exact h

/-- Explicit derivative of `x ↦ eAdd (x * c)` for `c : ℝ`. -/
private lemma hasDerivAt_eAdd_mul (c θ : ℝ) :
    HasDerivAt (fun x : ℝ => eAdd (x * c)) ((2 * Real.pi * Complex.I * (c : ℂ)) * eAdd (θ * c)) θ := by
  unfold eAdd
  have h1 : HasDerivAt (fun x : ℝ => ((x * c : ℝ) : ℂ)) (c : ℂ) θ := by
    simpa using ((hasDerivAt_id θ).mul_const c).ofReal_comp
  have h2 : HasDerivAt (fun x : ℝ => 2 * Real.pi * Complex.I * ((x * c : ℝ) : ℂ))
      (2 * Real.pi * Complex.I * (c : ℂ)) θ := h1.const_mul (2 * Real.pi * Complex.I)
  simpa [mul_comm] using h2.cexp

/-- Explicit derivative of `psiD D`. -/
private lemma hasDerivAt_psiD (D : Finset ℕ) (θ : ℝ) :
    HasDerivAt (psiD D)
      (((D.card : ℂ)⁻¹) * ∑ d ∈ D, (2 * Real.pi * Complex.I * (d : ℂ)) * eAdd (θ * (d : ℝ))) θ := by
  have hsum := HasDerivAt.sum (u := D) (fun d _ => hasDerivAt_eAdd_mul (d : ℝ) θ)
  have hfun : psiD D = fun x => ((D.card : ℂ)⁻¹) * (∑ d ∈ D, fun t => eAdd (t * (d : ℝ))) x := by
    ext x; simp [psiD]
  rw [hfun]
  exact hsum.const_mul ((D.card : ℂ)⁻¹)

/-- **`L¹` Derivative Bound for `Φ_{D, L}` (`lem:fejer_sobolev_carry` without Bernstein black-box)**:
Using the product rule on `Φ_{D, L}(θ) = ∏_{j < L} ψ_D(g^j θ)` and `integral_prod_dilated_le`,
for `L ≥ 1`, `g ≥ 2`, `D.Nonempty`, `∀ d ∈ D, d < g`:
`∫_0^1 ‖deriv (Φ_{D, L}) θ‖ dθ ≤ 2 π g · g^L · (M_D / g)^{L - 1}`. -/
theorem cantorFourier_deriv_L1_le {g : ℕ} (hg : 2 ≤ g) {D : Finset ℕ}
    (hD : ∀ d ∈ D, d < g) (hDne : D.Nonempty)
    {M_D : ℝ} (hMD : ∀ β, ∑ a ∈ Finset.range g, ‖psiD D (((a : ℝ) + β) / (g : ℝ))‖ ≤ M_D)
    {L : ℕ} (_hL : 1 ≤ L) :
    (∫ θ in (0 : ℝ)..1, ‖deriv (cantorFourier g D L) θ‖) ≤
      2 * Real.pi * (g : ℝ) * (g : ℝ) ^ L * (M_D / (g : ℝ)) ^ (L - 1) := by
  have hgpos : (0 : ℝ) < (g : ℝ) := by positivity
  have hDpos : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hDne.card_pos
  have hMD0 : 0 ≤ M_D := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hMD 0)
  have hderiv_pt : ∀ θ : ℝ, ‖deriv (cantorFourier g D L) θ‖ ≤
      ∑ k ∈ Finset.range L, (2 * Real.pi * (g : ℝ)) * (g : ℝ) ^ k *
        ∏ j ∈ Finset.range L, if j = k then (1 : ℝ) else ‖psiD D ((g : ℝ) ^ j * θ)‖ := by
    intro θ
    have hfun : cantorFourier g D L = fun x => ∏ j ∈ Finset.range L, psiD D ((g : ℝ) ^ j * x) :=
      funext (cantorFourier_eq_prod hD L)
    rw [hfun]
    have hhd : ∀ j ∈ Finset.range L, HasDerivAt (fun x : ℝ => psiD D ((g : ℝ) ^ j * x))
        ((((D.card : ℂ)⁻¹) * ∑ d ∈ D, (2 * Real.pi * Complex.I * (d : ℂ)) *
          eAdd (((g : ℝ) ^ j * θ) * (d : ℝ))) * ((g : ℝ) ^ j : ℂ)) θ := by
      intro j _
      have h1 := hasDerivAt_psiD D ((g : ℝ) ^ j * θ)
      have h2 : HasDerivAt (fun x : ℝ => (g : ℝ) ^ j * x) ((g : ℝ) ^ j) θ := by
        simpa using (hasDerivAt_id θ).const_mul ((g : ℝ) ^ j)
      have h3 := h1.scomp θ h2
      exact h3.congr_deriv (by rw [Complex.real_smul]; push_cast; ring)
    have hprod_deriv := hasDerivAt_finset_prod_c (Finset.range L) hhd
    rw [hprod_deriv.deriv]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    rw [norm_mul, norm_prod, norm_mul, norm_mul, norm_inv, Complex.norm_natCast,
      Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg hgpos.le]
    have hpsi'_le : (D.card : ℝ)⁻¹ * ‖∑ d ∈ D, (2 * Real.pi * Complex.I * (d : ℂ)) *
        eAdd (((g : ℝ) ^ k * θ) * (d : ℝ))‖ ≤ 2 * Real.pi * (g : ℝ) := by
      calc (D.card : ℝ)⁻¹ * ‖∑ d ∈ D, (2 * Real.pi * Complex.I * (d : ℂ)) *
              eAdd (((g : ℝ) ^ k * θ) * (d : ℝ))‖
          ≤ (D.card : ℝ)⁻¹ * ∑ d ∈ D, ‖(2 * Real.pi * Complex.I * (d : ℂ)) *
              eAdd (((g : ℝ) ^ k * θ) * (d : ℝ))‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (D.card : ℝ)⁻¹ * ∑ _d ∈ D, (2 * Real.pi * (g : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d hd => ?_) (by positivity)
            rw [norm_mul, norm_eAdd, mul_one, norm_mul, norm_mul, norm_mul,
              Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
              Complex.norm_I, mul_one, Complex.norm_natCast]
            have hdg : (d : ℝ) ≤ (g : ℝ) := by exact_mod_cast (hD d hd).le
            nlinarith [Real.pi_pos]
        _ = 2 * Real.pi * (g : ℝ) := by simp; field_simp [hDpos.ne']
    have hprod_eq : ∏ j ∈ (Finset.range L).erase k, ‖psiD D ((g : ℝ) ^ j * θ)‖ =
        ∏ j ∈ Finset.range L, if j = k then (1 : ℝ) else ‖psiD D ((g : ℝ) ^ j * θ)‖ := by
      rw [← Finset.prod_erase_mul _ _ hk]
      simp only [↓reduceIte, mul_one]
      refine Finset.prod_congr rfl fun j hj => ?_
      simp [(Finset.mem_erase.1 hj).1]
    rw [hprod_eq]
    have hprod_nn : 0 ≤ ∏ j ∈ Finset.range L, if j = k then (1 : ℝ) else ‖psiD D ((g : ℝ) ^ j * θ)‖ :=
      Finset.prod_nonneg fun j _ => by split_ifs <;> [exact zero_le_one; exact norm_nonneg _]
    calc (∏ j ∈ Finset.range L, if j = k then (1 : ℝ) else ‖psiD D ((g : ℝ) ^ j * θ)‖) *
          ((D.card : ℝ)⁻¹ * ‖∑ d ∈ D, 2 * Real.pi * Complex.I * (d : ℂ) *
            eAdd (((g : ℝ) ^ k * θ) * (d : ℝ))‖ * (g : ℝ) ^ k)
        ≤ (∏ j ∈ Finset.range L, if j = k then (1 : ℝ) else ‖psiD D ((g : ℝ) ^ j * θ)‖) *
          (2 * Real.pi * (g : ℝ) * (g : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpsi'_le (by positivity)) hprod_nn
      _ = 2 * Real.pi * (g : ℝ) * (g : ℝ) ^ k *
          ∏ j ∈ Finset.range L, if j = k then (1 : ℝ) else ‖psiD D ((g : ℝ) ^ j * θ)‖ := by ring
  have hcont_deriv : Continuous (fun θ : ℝ => ‖deriv (cantorFourier g D L) θ‖) := by
    have hd_eq : ∀ θ : ℝ, deriv (cantorFourier g D L) θ =
        (((D.card : ℂ) ^ L)⁻¹) * ∑ n ∈ cantorSet g D L,
          (2 * Real.pi * Complex.I * (n : ℂ)) * eAdd (θ * (n : ℝ)) := by
      intro θ
      have hsum := HasDerivAt.sum (u := cantorSet g D L) (fun n _ => hasDerivAt_eAdd_mul (n : ℝ) θ)
      have hfun : cantorFourier g D L = fun x =>
          (((D.card : ℂ) ^ L)⁻¹) * (∑ n ∈ cantorSet g D L, fun t => eAdd (t * (n : ℝ))) x := by
        ext x; simp [cantorFourier]
      rw [hfun]
      exact (hsum.const_mul (((D.card : ℂ) ^ L)⁻¹)).deriv
    simp_rw [hd_eq]
    refine Continuous.norm (continuous_const.mul (continuous_sum_aux _ fun n _ => ?_))
    unfold eAdd
    exact continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const))))
  have hcont_psi : Continuous (fun θ : ℝ => ‖psiD D θ‖) := by
    refine Continuous.norm ?_
    unfold psiD eAdd
    exact continuous_const.mul (continuous_sum_aux _ fun d _ =>
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const))))
  have hint_rhs : ∀ k ∈ Finset.range L, IntervalIntegrable
      (fun θ : ℝ => (2 * Real.pi * (g : ℝ)) * (g : ℝ) ^ k *
        ∏ j ∈ Finset.range L, if j = k then (1 : ℝ) else ‖psiD D ((g : ℝ) ^ j * θ)‖) volume 0 1 := by
    intro k _
    refine (continuous_const.mul (continuous_prod_aux (Finset.range L)
      (f := fun j θ => if j = k then (1 : ℝ) else ‖psiD D ((g : ℝ) ^ j * θ)‖) fun j _ => ?_)).intervalIntegrable 0 1
    by_cases hjk : j = k
    · simp only [hjk, ↓reduceIte]; exact continuous_const
    · simp only [hjk, ↓reduceIte]; exact hcont_psi.comp (continuous_const.mul continuous_id)
  have hint_le : (∫ θ in (0 : ℝ)..1, ‖deriv (cantorFourier g D L) θ‖) ≤
      ∑ k ∈ Finset.range L, (2 * Real.pi * (g : ℝ)) * (g : ℝ) ^ k *
        (∫ θ in (0 : ℝ)..1, ∏ j ∈ Finset.range L, if j = k then (1 : ℝ) else ‖psiD D ((g : ℝ) ^ j * θ)‖) := by
    calc (∫ θ in (0 : ℝ)..1, ‖deriv (cantorFourier g D L) θ‖)
        ≤ ∫ θ in (0 : ℝ)..1, ∑ k ∈ Finset.range L, (2 * Real.pi * (g : ℝ)) * (g : ℝ) ^ k *
            ∏ j ∈ Finset.range L, if j = k then (1 : ℝ) else ‖psiD D ((g : ℝ) ^ j * θ)‖ :=
          intervalIntegral.integral_mono_on zero_le_one (hcont_deriv.intervalIntegrable 0 1)
            (intervalIntegrable_sum_r _ 0 1 hint_rhs) (fun θ _ => hderiv_pt θ)
      _ = ∑ k ∈ Finset.range L, ∫ θ in (0 : ℝ)..1, (2 * Real.pi * (g : ℝ)) * (g : ℝ) ^ k *
            ∏ j ∈ Finset.range L, if j = k then (1 : ℝ) else ‖psiD D ((g : ℝ) ^ j * θ)‖ :=
          integral_finset_sum_r _ 0 1 hint_rhs
      _ = _ := by
          refine Finset.sum_congr rfl fun k _ => intervalIntegral.integral_const_mul _ _
  have hk_bound : ∀ k ∈ Finset.range L,
      (∫ θ in (0 : ℝ)..1, ∏ j ∈ Finset.range L, if j = k then (1 : ℝ) else ‖psiD D ((g : ℝ) ^ j * θ)‖) ≤
        (M_D / (g : ℝ)) ^ (L - 1) := by
    intro k hk
    have h := integral_prod_dilated_le (by omega : 0 < g) L
      (fun j x => if j = k then (1 : ℝ) else ‖psiD D x‖)
      (fun j => if j = k then (g : ℝ) else M_D)
      (fun j _ => by split_ifs; exact continuous_const; exact hcont_psi)
      (fun j _ _ => by split_ifs; exact zero_le_one; exact norm_nonneg _)
      (fun j _ x m => by split_ifs; rfl; rw [psiD_add_int])
      (fun j _ β => by split_ifs; simp; exact hMD β)
    have hprod_val : ∏ j ∈ Finset.range L, ((if j = k then (g : ℝ) else M_D) / (g : ℝ)) =
        (M_D / (g : ℝ)) ^ (L - 1) := by
      rw [← Finset.prod_erase_mul _ _ hk]
      simp only [↓reduceIte, div_self hgpos.ne', mul_one]
      have hcongr : ∏ j ∈ (Finset.range L).erase k, ((if j = k then (g : ℝ) else M_D) / (g : ℝ)) =
          ∏ _j ∈ (Finset.range L).erase k, (M_D / (g : ℝ)) :=
        Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.1 hj).1]
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem hk, Finset.card_range]
    exact h.trans_eq hprod_val
  have hgeom : ∑ k ∈ Finset.range L, (g : ℝ) ^ k ≤ (g : ℝ) ^ L := by
    have hg1 : (1 : ℝ) ≤ (g : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
      linarith
    have hs := geom_sum_mul (g : ℝ) L
    have hnonneg : (0 : ℝ) ≤ ∑ k ∈ Finset.range L, (g : ℝ) ^ k :=
      Finset.sum_nonneg fun _ _ => by positivity
    nlinarith
  calc (∫ θ in (0 : ℝ)..1, ‖deriv (cantorFourier g D L) θ‖)
      ≤ ∑ k ∈ Finset.range L, (2 * Real.pi * (g : ℝ)) * (g : ℝ) ^ k * (M_D / (g : ℝ)) ^ (L - 1) :=
        hint_le.trans (Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_left (hk_bound k hk) (by positivity))
    _ = 2 * Real.pi * (g : ℝ) * (∑ k ∈ Finset.range L, (g : ℝ) ^ k) * (M_D / (g : ℝ)) ^ (L - 1) := by
        rw [← Finset.sum_mul, Finset.mul_sum]
    _ ≤ 2 * Real.pi * (g : ℝ) * (g : ℝ) ^ L * (M_D / (g : ℝ)) ^ (L - 1) := by
        have h1 : 0 ≤ (M_D / (g : ℝ)) ^ (L - 1) := by positivity
        have h2 : 0 ≤ 2 * Real.pi * (g : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgeom h2) h1

/-- **Explicit Fejér Kernel Fourier Expansion**:
`((N : ℝ)⁻¹) * ‖∑_{k < N} e(k t)‖² = 1 + Re(∑_{1 ≤ h < N} (1 - h/N) (e(h t) + e(-h t)))`. -/
theorem fejerKernel_eq_fourier {N : ℕ} (hN : 0 < N) (t : ℝ) :
    ((N : ℝ)⁻¹) * ‖∑ k ∈ Finset.range N, eAdd ((k : ℝ) * t)‖ ^ 2 =
      (1 : ℝ) + (∑ h ∈ Finset.Ico 1 N,
        ((1 - (h : ℝ) / (N : ℝ) : ℝ) : ℂ) * (eAdd ((h : ℝ) * t) + eAdd (-((h : ℝ) * t)))).re := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hC : ((‖∑ k ∈ Finset.range N, eAdd ((k : ℝ) * t)‖ ^ 2 : ℝ) : ℂ) =
      (N : ℂ) + ∑ h ∈ Finset.Ico 1 N,
        (((N - h : ℕ) : ℂ)) * (eAdd ((h : ℝ) * t) + eAdd (-((h : ℝ) * t))) := by
    push_cast
    rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
    have hprod : ∑ k ∈ Finset.range N, eAdd ((k : ℝ) * t) *
        ∑ j ∈ Finset.range N, starRingEnd ℂ (eAdd ((j : ℝ) * t)) =
        ∑ p ∈ Finset.range N ×ˢ Finset.range N, eAdd ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * t) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hconj : starRingEnd ℂ (eAdd ((j : ℝ) * t)) = eAdd (-((j : ℝ) * t)) := by
        unfold eAdd; rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal, map_ofNat]
      rw [hconj, ← eAdd_add]; congr 1; push_cast; ring
    rw [hprod]
    let S := Finset.range N ×ˢ Finset.range N
    let Sdiag := S.filter (fun p => p.1 = p.2)
    let Sgt := S.filter (fun p => p.2 < p.1)
    let Slt := S.filter (fun p => p.1 < p.2)
    have hpart : S = Sdiag ∪ (Sgt ∪ Slt) := by
      ext p; simp only [S, Sdiag, Sgt, Slt, Finset.mem_union, Finset.mem_filter]; constructor
      · intro hp; rcases lt_trichotomy p.1 p.2 with h | h | h
        · exact Or.inr (Or.inr ⟨hp, h⟩)
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr (Or.inl ⟨hp, h⟩)
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hd1 : Disjoint Sdiag (Sgt ∪ Slt) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Sdiag, Sgt, Slt, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint Sgt Slt := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Sgt, Slt, Finset.mem_filter] at h1 h2; omega
    rw [show Finset.range N ×ˢ Finset.range N = S from rfl, hpart,
      Finset.sum_union hd1, Finset.sum_union hd2]
    have hdiag : ∑ p ∈ Sdiag, eAdd ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * t) = (N : ℂ) := by
      have h1 : ∀ p ∈ Sdiag, eAdd ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * t) = 1 := by
        intro p hp; have h := (Finset.mem_filter.1 hp).2; rw [h]; simp [eAdd_zero]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : Sdiag.card = N := by
        have heq : Sdiag = (Finset.range N).image (fun k => (k, k)) := by
          ext ⟨a, b⟩; simp only [Sdiag, S, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
            Finset.mem_range, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
          · rintro ⟨k, hk, rfl, rfl⟩; exact ⟨⟨hk, hk⟩, rfl⟩
        rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_range]
      rw [hcard]
    have hgt : ∑ p ∈ Sgt, eAdd ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * t) =
        ∑ h ∈ Finset.Ico 1 N, (((N - h : ℕ) : ℂ)) * eAdd ((h : ℝ) * t) := by
      have hbij : ∑ p ∈ Sgt, eAdd ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * t) =
          ∑ h ∈ Finset.Ico 1 N, ∑ _j ∈ Finset.range (N - h), eAdd ((h : ℝ) * t) := by
        rw [Finset.sum_sigma']
        refine Finset.sum_nbij'
          (fun p => (⟨p.1 - p.2, p.2⟩ : Σ _ : ℕ, ℕ))
          (fun q => (q.2 + q.1, q.2)) ?_ ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Sgt, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
          simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range]; omega
        · intro q hq
          simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hq
          simp only [Sgt, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
        · intro p hp
          simp only [Sgt, Finset.mem_filter] at hp
          exact Prod.ext (by dsimp; omega) rfl
        · intro q _; exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
        · intro p hp
          simp only [Sgt, Finset.mem_filter] at hp
          congr 2
          have hlt : p.2 ≤ p.1 := hp.2.le
          have : ((p.1 - p.2 : ℕ) : ℤ) = (p.1 : ℤ) - (p.2 : ℤ) := Nat.cast_sub hlt
          exact_mod_cast this.symm
      rw [hbij]
      refine Finset.sum_congr rfl fun h _ => by simp [Finset.sum_const, nsmul_eq_mul]
    have hlt : ∑ p ∈ Slt, eAdd ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * t) =
        ∑ h ∈ Finset.Ico 1 N, (((N - h : ℕ) : ℂ)) * eAdd (-((h : ℝ) * t)) := by
      have hbij : ∑ p ∈ Slt, eAdd ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * t) =
          ∑ h ∈ Finset.Ico 1 N, ∑ _j ∈ Finset.range (N - h), eAdd (-((h : ℝ) * t)) := by
        rw [Finset.sum_sigma']
        refine Finset.sum_nbij'
          (fun p => (⟨p.2 - p.1, p.1⟩ : Σ _ : ℕ, ℕ))
          (fun q => (q.2, q.2 + q.1)) ?_ ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Slt, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
          simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range]; omega
        · intro q hq
          simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hq
          simp only [Slt, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
        · intro p hp
          simp only [Slt, Finset.mem_filter] at hp
          exact Prod.ext rfl (by dsimp; omega)
        · intro q _; exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
        · intro p hp
          simp only [Slt, Finset.mem_filter] at hp
          have hle : p.1 ≤ p.2 := hp.2.le
          have hZ : (p.1 : ℤ) - (p.2 : ℤ) = -((p.2 - p.1 : ℕ) : ℤ) := by
            rw [Nat.cast_sub hle]; ring
          have : (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) = -((p.2 - p.1 : ℕ) : ℝ) := by
            exact_mod_cast hZ
          rw [this]; congr 1; ring
      rw [hbij]
      refine Finset.sum_congr rfl fun h _ => by simp [Finset.sum_const, nsmul_eq_mul]
    rw [hdiag, hgt, hlt, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun h _ => by ring
  have hre := congrArg Complex.re hC
  rw [Complex.ofReal_re, Complex.add_re, Complex.natCast_re] at hre
  rw [hre, mul_add, inv_mul_cancel₀ hNpos.ne']
  congr 1
  rw [← Complex.re_ofReal_mul]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hle : h ≤ N := (Finset.mem_Ico.1 hh).2.le
  rw [← mul_assoc]
  congr 1
  have hcast : ((N - h : ℕ) : ℝ) = (N : ℝ) - (h : ℝ) := Nat.cast_sub hle
  have hreal : (N : ℝ)⁻¹ * ((N - h : ℕ) : ℝ) = 1 - (h : ℝ) / (N : ℝ) := by
    rw [hcast]; field_simp [hNpos.ne']
  exact_mod_cast hreal

/-- **Fejér Majorant Lower Bound on `[-1/(4 Λ), 0]`**:
For `Λ ≥ 1` and any `u : ℝ` with `|u - m| ≤ 1 / (8 Λ)` for some `m : ℤ`,
`(2 / Λ) * ((Λ : ℝ)⁻¹ * ‖∑_{k < Λ} e(k u)‖²) ≥ 1`. -/
theorem fejer_majorant_ge_one {Λ : ℕ} (hΛ : 1 ≤ Λ) {u : ℝ} {m : ℤ}
    (hu : |u - (m : ℝ)| ≤ 1 / (8 * (Λ : ℝ))) :
    1 ≤ (2 / (Λ : ℝ)) * (((Λ : ℝ)⁻¹) * ‖∑ k ∈ Finset.range Λ, eAdd ((k : ℝ) * u)‖ ^ 2) := by
  have hΛpos : (0 : ℝ) < (Λ : ℝ) := by exact_mod_cast hΛ
  set δ := u - (m : ℝ)
  have hshift : ∑ k ∈ Finset.range Λ, eAdd ((k : ℝ) * u) = ∑ k ∈ Finset.range Λ, eAdd ((k : ℝ) * δ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have harg : (k : ℝ) * u = (k : ℝ) * δ + (((k : ℤ) * m : ℤ) : ℝ) := by dsimp [δ]; push_cast; ring
    rw [harg, eAdd_add, eAdd_int, mul_one]
  rw [hshift]
  have hre_ge : (Λ : ℝ) * (Real.sqrt 2 / 2) ≤ (∑ k ∈ Finset.range Λ, eAdd ((k : ℝ) * δ)).re := by
    rw [Complex.re_sum]
    calc (Λ : ℝ) * (Real.sqrt 2 / 2)
        = ∑ _k ∈ Finset.range Λ, (Real.sqrt 2 / 2) := by simp
      _ ≤ ∑ k ∈ Finset.range Λ, (eAdd ((k : ℝ) * δ)).re := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hcos : (eAdd ((k : ℝ) * δ)).re = Real.cos (2 * Real.pi * ((k : ℝ) * δ)) := by
            unfold eAdd
            have : 2 * Real.pi * Complex.I * (((k : ℝ) * δ : ℝ) : ℂ) =
                ((2 * Real.pi * ((k : ℝ) * δ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [this, Complex.exp_ofReal_mul_I_re]
          rw [hcos]
          have hk_le : (k : ℝ) ≤ (Λ : ℝ) := by exact_mod_cast (Finset.mem_range.1 hk).le
          have hang : |2 * Real.pi * ((k : ℝ) * δ)| ≤ Real.pi / 4 := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos,
              abs_of_nonneg (Nat.cast_nonneg k)]
            have h1 : (k : ℝ) * |δ| ≤ (Λ : ℝ) * (1 / (8 * (Λ : ℝ))) :=
              mul_le_mul hk_le hu (abs_nonneg _) hΛpos.le
            have h2 : (Λ : ℝ) * (1 / (8 * (Λ : ℝ))) = 1 / 8 := by field_simp [hΛpos.ne']
            nlinarith [Real.pi_pos]
          rw [← Real.cos_abs]
          have hpi4 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
          rw [← hpi4]
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨abs_nonneg _, hang.trans (by linarith [Real.pi_pos])⟩
            ⟨by positivity, by linarith [Real.pi_pos]⟩ hang
  have hnorm_ge : (Λ : ℝ) * (Real.sqrt 2 / 2) ≤ ‖∑ k ∈ Finset.range Λ, eAdd ((k : ℝ) * δ)‖ :=
    hre_ge.trans (Complex.re_le_norm _)
  have hsq : ((Λ : ℝ) ^ 2) / 2 ≤ ‖∑ k ∈ Finset.range Λ, eAdd ((k : ℝ) * δ)‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hnorm_ge 2
    have h2 : ((Λ : ℝ) * (Real.sqrt 2 / 2)) ^ 2 = (Λ : ℝ) ^ 2 / 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    linarith
  calc (1 : ℝ) = (2 / (Λ : ℝ)) * (((Λ : ℝ)⁻¹) * ((Λ : ℝ) ^ 2 / 2)) := by field_simp [hΛpos.ne']
    _ ≤ (2 / (Λ : ℝ)) * (((Λ : ℝ)⁻¹) * ‖∑ k ∈ Finset.range Λ, eAdd ((k : ℝ) * δ)‖ ^ 2) := by
        gcongr

/-- **1D Sobolev–Gallagher Inequality on `δ`-Well-Spaced Points (`lem:fejer_sobolev_carry`)**:
For any `C¹` function `f : ℝ → ℂ`, `δ > 0`, and `Λ ≥ 1` with `Λ * δ ≤ 1`:
`∑_{h ∈ Ico 1 Λ} ‖f (h * δ)‖ ≤ (1 / δ) * (∫ θ in 0..1, ‖f θ‖) + (∫ θ in 0..1, ‖deriv f θ‖)`. -/
theorem sobolev_gallagher_1d {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) {δ : ℝ} (hδ : 0 < δ)
    {Λ : ℕ} (hΛδ : (Λ : ℝ) * δ ≤ 1) :
    ∑ h ∈ Finset.Ico 1 Λ, ‖f ((h : ℝ) * δ)‖ ≤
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
              ≤ ∫ u in t..θ, ‖deriv f u‖ :=
                intervalIntegral.norm_integral_le_integral_norm htθ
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
              ≤ ∫ u in θ..t, ‖deriv f u‖ :=
                intervalIntegral.norm_integral_le_integral_norm hθt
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
  have hsum_cells : ∀ g : ℝ → ℝ, Continuous g → (∀ t, 0 ≤ g t) →
      ∑ h ∈ Finset.Ico 1 Λ, (∫ t in (((h : ℝ) - 1 / 2) * δ)..(((h : ℝ) + 1 / 2) * δ), g t) ≤
        ∫ t in (0 : ℝ)..1, g t := by
    intro g hg_cont hg_nn
    rcases Nat.eq_zero_or_pos Λ with rfl | hΛpos
    · simp; exact intervalIntegral.integral_nonneg zero_le_one (fun t _ => hg_nn t)
    · have htele : ∀ m : ℕ, 1 ≤ m →
          ∑ h ∈ Finset.Ico 1 m, (∫ t in (((h : ℝ) - 1 / 2) * δ)..(((h : ℝ) + 1 / 2) * δ), g t) =
            ∫ t in ((1 / 2 : ℝ) * δ)..(((m : ℝ) - 1 / 2) * δ), g t := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => simp; norm_num
        | succ k hk ih =>
          have hIco : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
            ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hnm : k ∉ Finset.Ico 1 k := by simp
          rw [hIco, Finset.sum_insert hnm, ih, add_comm]
          have heq2 : ((k : ℝ) + 1 / 2) * δ = (((k + 1 : ℕ) : ℝ) - 1 / 2) * δ := by push_cast; ring
          rw [heq2]
          exact intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
      rw [htele Λ hΛpos]
      have hlo : (0 : ℝ) ≤ (1 / 2 : ℝ) * δ := by positivity
      have hmid : (1 / 2 : ℝ) * δ ≤ ((Λ : ℝ) - 1 / 2) * δ := by
        have hΛ1 : (1 : ℝ) ≤ (Λ : ℝ) := by exact_mod_cast hΛpos
        nlinarith
      have hhi : ((Λ : ℝ) - 1 / 2) * δ ≤ 1 := by nlinarith
      have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := (0 : ℝ)) (b := (1 / 2 : ℝ) * δ) (c := ((Λ : ℝ) - 1 / 2) * δ)
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
      have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := (0 : ℝ)) (b := ((Λ : ℝ) - 1 / 2) * δ) (c := 1)
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
      have hn1 : 0 ≤ ∫ t in (0 : ℝ)..((1 / 2 : ℝ) * δ), g t :=
        intervalIntegral.integral_nonneg hlo (fun t _ => hg_nn t)
      have hn2 : 0 ≤ ∫ t in (((Λ : ℝ) - 1 / 2) * δ)..1, g t :=
        intervalIntegral.integral_nonneg hhi (fun t _ => hg_nn t)
      linarith
  have hstep : ∑ h ∈ Finset.Ico 1 Λ, ‖f ((h : ℝ) * δ)‖ ≤
      (1 / δ) * ∑ h ∈ Finset.Ico 1 Λ, (∫ t in (((h : ℝ) - 1 / 2) * δ)..(((h : ℝ) + 1 / 2) * δ), ‖f t‖) +
      ∑ h ∈ Finset.Ico 1 Λ, (∫ t in (((h : ℝ) - 1 / 2) * δ)..(((h : ℝ) + 1 / 2) * δ), ‖deriv f t‖) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun h _ => ?_
    have hlen : ((h : ℝ) + 1 / 2) * δ - ((h : ℝ) - 1 / 2) * δ = δ := by ring
    have hc := hcell (((h : ℝ) - 1 / 2) * δ) (((h : ℝ) + 1 / 2) * δ) ((h : ℝ) * δ)
      (by linarith) (by linarith) (by linarith)
    rwa [hlen] at hc
  have hs1 := hsum_cells (fun t => ‖f t‖) hcont_f (fun _ => norm_nonneg _)
  have hs2 := hsum_cells (fun t => ‖deriv f t‖) hcont_df (fun _ => norm_nonneg _)
  have h1 : (1 / δ) * ∑ h ∈ Finset.Ico 1 Λ,
      (∫ t in (((h : ℝ) - 1 / 2) * δ)..(((h : ℝ) + 1 / 2) * δ), ‖f t‖) ≤
      (1 / δ) * ∫ t in (0 : ℝ)..1, ‖f t‖ :=
    mul_le_mul_of_nonneg_left hs1 (by positivity)
  linarith

set_option maxHeartbeats 600000 in
/-- **`lem:fejer_sobolev_carry` (Complete Unconditional Finite-Form Statement, `D14` §6)**:
For bases `g₁ ≥ 2`, `g₂ ≥ 2`, digit set `D ⊆ [0, g₁)` (`m = |D| ≥ 1`) with `L¹` row bound
`∀ β, ∑_{a < g₁} ‖ψ_D((a + β)/g₁)‖ ≤ M_D`, `1 ≤ L_Λ ≤ R`, `Y' ≥ 1`, `Λ ≥ 1`,
`4 * Y' * Λ ≤ g₂^{K₁} ≤ 4 * g₂ * Y' * Λ`, and any shift `n₀ : ℤ`:
the fraction of `u ∈ 𝒜_D(R)` with `(n₀ + Y' * u) mod g₂^{K₁} ∈ [g₂^{K₁} - Y', g₂^{K₁})` is at most
`2 / Λ + (4 / Λ) * ((4 * g₂ * Λ) * (M_D / g₁)^{L_Λ} + 2 π g₁ · g₁^{L_Λ} · (M_D / g₁)^{L_Λ - 1})`. -/
theorem lem_fejer_sobolev_carry {g₁ g₂ : ℕ} (hg₁ : 2 ≤ g₁) (hg₂ : 2 ≤ g₂)
    {D : Finset ℕ} (hD : ∀ d ∈ D, d < g₁) (hDne : D.Nonempty)
    {M_D : ℝ} (hMD : ∀ β, ∑ a ∈ Finset.range g₁, ‖psiD D (((a : ℝ) + β) / (g₁ : ℝ))‖ ≤ M_D)
    {R L_Λ Y' Λ K₁ : ℕ} (hL1 : 1 ≤ L_Λ) (hLR : L_Λ ≤ R) (hY' : 1 ≤ Y') (hΛ : 1 ≤ Λ)
    (hK1_lo : 4 * Y' * Λ ≤ g₂ ^ K₁) (hK1_hi : g₂ ^ K₁ ≤ 4 * g₂ * Y' * Λ)
    (n₀ : ℤ) :
    (((cantorSet g₁ D R).filter (fun u : ℕ =>
      ((g₂ ^ K₁ : ℤ) - (Y' : ℤ)) ≤ (n₀ + (Y' : ℤ) * (u : ℤ)) % (g₂ ^ K₁ : ℤ))).card : ℝ) /
      ((D.card : ℝ) ^ R) ≤
      2 / (Λ : ℝ) + (4 / (Λ : ℝ)) *
        ((4 * (g₂ : ℝ) * (Λ : ℝ)) * (M_D / (g₁ : ℝ)) ^ L_Λ +
          2 * Real.pi * (g₁ : ℝ) * (g₁ : ℝ) ^ L_Λ * (M_D / (g₁ : ℝ)) ^ (L_Λ - 1)) := by
  have hg₁pos : (0 : ℝ) < (g₁ : ℝ) := by positivity
  have hg₂pos : (0 : ℝ) < (g₂ : ℝ) := by positivity
  have hG_pos_N : 0 < g₂ ^ K₁ := pow_pos (by omega) K₁
  have hG_pos : (0 : ℝ) < ((g₂ ^ K₁ : ℕ) : ℝ) := by exact_mod_cast hG_pos_N
  have hΛpos : (0 : ℝ) < (Λ : ℝ) := by exact_mod_cast hΛ
  have hY'pos : (0 : ℝ) < (Y' : ℝ) := by exact_mod_cast hY'
  have hmR_pos : (0 : ℝ) < (D.card : ℝ) ^ R := by
    have : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hDne.card_pos
    positivity
  set G : ℕ := g₂ ^ K₁
  set δ : ℝ := (Y' : ℝ) / (G : ℝ)
  have hδ_pos : 0 < δ := div_pos hY'pos hG_pos
  have hδ_hi : δ ≤ 1 / (4 * (Λ : ℝ)) := by
    dsimp [δ]
    rw [div_le_div_iff₀ hG_pos (by positivity)]
    have : 4 * (Y' : ℝ) * (Λ : ℝ) ≤ (G : ℝ) := by exact_mod_cast hK1_lo
    linarith
  have hδ_lo : 1 / (4 * (g₂ : ℝ) * (Λ : ℝ)) ≤ δ := by
    dsimp [δ]
    rw [div_le_div_iff₀ (by positivity) hG_pos]
    have : (G : ℝ) ≤ 4 * (g₂ : ℝ) * (Y' : ℝ) * (Λ : ℝ) := by exact_mod_cast hK1_hi
    linarith
  let P : ℝ → ℝ := fun t =>
    (2 / (Λ : ℝ)) * (((Λ : ℝ)⁻¹) * ‖∑ k ∈ Finset.range Λ, eAdd ((k : ℝ) * (t + 1 / (8 * (Λ : ℝ))))‖ ^ 2)
  have hP_nn : ∀ t, 0 ≤ P t := fun t => by dsimp [P]; positivity
  have hP_ge_one : ∀ u : ℕ, ((G : ℤ) - (Y' : ℤ)) ≤ (n₀ + (Y' : ℤ) * (u : ℤ)) % (G : ℤ) →
      1 ≤ P (((n₀ + (Y' : ℤ) * (u : ℤ) : ℤ) : ℝ) / (G : ℝ)) := by
    intro u hbad
    set x : ℤ := n₀ + (Y' : ℤ) * (u : ℤ)
    set q : ℤ := x / (G : ℤ)
    set r : ℤ := x % (G : ℤ)
    have hx_eq : x = (G : ℤ) * q + r := (Int.mul_ediv_add_emod x (G : ℤ)).symm
    have hr_lt : r < (G : ℤ) := Int.emod_lt_of_pos x (by exact_mod_cast hG_pos_N)
    have hdist : |((x : ℝ) / (G : ℝ) + 1 / (8 * (Λ : ℝ))) - ((q + 1 : ℤ) : ℝ)| ≤ 1 / (8 * (Λ : ℝ)) := by
      have hdiff : (x : ℝ) / (G : ℝ) + 1 / (8 * (Λ : ℝ)) - ((q + 1 : ℤ) : ℝ) =
          (((r : ℝ) - (G : ℝ)) / (G : ℝ)) + 1 / (8 * (Λ : ℝ)) := by
        have hxR : (x : ℝ) = (G : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hx_eq
        rw [hxR]; push_cast; field_simp [hG_pos.ne']; ring
      rw [hdiff, abs_le]
      have hbadR : (G : ℝ) - (Y' : ℝ) ≤ (r : ℝ) := by exact_mod_cast hbad
      have hrR : (r : ℝ) ≤ (G : ℝ) := by exact_mod_cast hr_lt.le
      have h1 : -δ ≤ ((r : ℝ) - (G : ℝ)) / (G : ℝ) := by
        dsimp [δ]; rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) hG_pos.le
      have h2 : ((r : ℝ) - (G : ℝ)) / (G : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hG_pos.le
      have h8 : 1 / (4 * (Λ : ℝ)) = 2 * (1 / (8 * (Λ : ℝ))) := by ring
      constructor <;> linarith
    exact fejer_majorant_ge_one hΛ hdist
  have hcount_le : (((cantorSet g₁ D R).filter (fun u : ℕ =>
      ((G : ℤ) - (Y' : ℤ)) ≤ (n₀ + (Y' : ℤ) * (u : ℤ)) % (G : ℤ))).card : ℝ) /
      ((D.card : ℝ) ^ R) ≤
      ((D.card : ℝ) ^ R)⁻¹ * ∑ u ∈ cantorSet g₁ D R, P (((n₀ + (Y' : ℤ) * (u : ℤ) : ℤ) : ℝ) / (G : ℝ)) := by
    rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hcard_r : (((cantorSet g₁ D R).filter (fun u : ℕ =>
        ((G : ℤ) - (Y' : ℤ)) ≤ (n₀ + (Y' : ℤ) * (u : ℤ)) % (G : ℤ))).card : ℝ) =
        ∑ u ∈ cantorSet g₁ D R, if ((G : ℤ) - (Y' : ℤ)) ≤ (n₀ + (Y' : ℤ) * (u : ℤ)) % (G : ℤ) then (1 : ℝ) else 0 := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]; simp
    rw [hcard_r]
    refine Finset.sum_le_sum fun u _ => ?_
    split_ifs with h
    · exact hP_ge_one u h
    · exact hP_nn _
  have havg_bound : ((D.card : ℝ) ^ R)⁻¹ * ∑ u ∈ cantorSet g₁ D R,
      P (((n₀ + (Y' : ℤ) * (u : ℤ) : ℤ) : ℝ) / (G : ℝ)) ≤
      2 / (Λ : ℝ) + (4 / (Λ : ℝ)) * ∑ h ∈ Finset.Ico 1 Λ, ‖cantorFourier g₁ D R ((h : ℝ) * δ)‖ := by
    have hP_exp : ∀ u : ℕ, P (((n₀ + (Y' : ℤ) * (u : ℤ) : ℤ) : ℝ) / (G : ℝ)) =
        2 / (Λ : ℝ) + (2 / (Λ : ℝ)) *
          (∑ h ∈ Finset.Ico 1 Λ, ((1 - (h : ℝ) / (Λ : ℝ) : ℝ) : ℂ) *
            (eAdd ((h : ℝ) * (((n₀ + (Y' : ℤ) * (u : ℤ) : ℤ) : ℝ) / (G : ℝ) + 1 / (8 * (Λ : ℝ)))) +
             eAdd (-((h : ℝ) * (((n₀ + (Y' : ℤ) * (u : ℤ) : ℤ) : ℝ) / (G : ℝ) + 1 / (8 * (Λ : ℝ))))))).re := by
      intro u
      dsimp [P]
      rw [fejerKernel_eq_fourier hΛ]; ring
    simp_rw [hP_exp]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      card_cantorSet hD R, Nat.cast_pow, ← Finset.mul_sum, ← Complex.re_sum,
      mul_add, ← mul_assoc, inv_mul_cancel₀ hmR_pos.ne', one_mul]
    have hswap : ∑ u ∈ cantorSet g₁ D R, ∑ h ∈ Finset.Ico 1 Λ,
        ((1 - (h : ℝ) / (Λ : ℝ) : ℝ) : ℂ) *
          (eAdd ((h : ℝ) * (((n₀ + (Y' : ℤ) * (u : ℤ) : ℤ) : ℝ) / (G : ℝ) + 1 / (8 * (Λ : ℝ)))) +
           eAdd (-((h : ℝ) * (((n₀ + (Y' : ℤ) * (u : ℤ) : ℤ) : ℝ) / (G : ℝ) + 1 / (8 * (Λ : ℝ)))))) =
        ∑ h ∈ Finset.Ico 1 Λ, ((1 - (h : ℝ) / (Λ : ℝ) : ℝ) : ℂ) * (((D.card : ℂ) ^ R) *
          (eAdd ((h : ℝ) * ((n₀ : ℝ) / (G : ℝ) + 1 / (8 * (Λ : ℝ)))) * cantorFourier g₁ D R ((h : ℝ) * δ) +
           eAdd (-((h : ℝ) * ((n₀ : ℝ) / (G : ℝ) + 1 / (8 * (Λ : ℝ))))) * cantorFourier g₁ D R (-((h : ℝ) * δ)))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      have hmC : ((D.card : ℂ) ^ R) ≠ 0 := by exact_mod_cast hmR_pos.ne'
      unfold cantorFourier
      have hcancel : ∀ a b c d : ℂ, ((D.card : ℂ) ^ R) * (a * (((D.card : ℂ) ^ R)⁻¹ * b) +
          c * (((D.card : ℂ) ^ R)⁻¹ * d)) = a * b + c * d := by
        intro a b c d
        rw [mul_add]
        congr 1
        · rw [mul_left_comm a, ← mul_assoc, mul_inv_cancel₀ hmC, one_mul]
        · rw [mul_left_comm c, ← mul_assoc, mul_inv_cancel₀ hmC, one_mul]
      rw [hcancel, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      congr 1
      · rw [← eAdd_add]; congr 1; dsimp [δ]; push_cast; ring
      · rw [← eAdd_add]; congr 1; dsimp [δ]; push_cast; ring
    rw [hswap]
    have hnorm : (∑ h ∈ Finset.Ico 1 Λ, ((1 - (h : ℝ) / (Λ : ℝ) : ℝ) : ℂ) * (((D.card : ℂ) ^ R) *
        (eAdd ((h : ℝ) * ((n₀ : ℝ) / (G : ℝ) + 1 / (8 * (Λ : ℝ)))) * cantorFourier g₁ D R ((h : ℝ) * δ) +
         eAdd (-((h : ℝ) * ((n₀ : ℝ) / (G : ℝ) + 1 / (8 * (Λ : ℝ))))) * cantorFourier g₁ D R (-((h : ℝ) * δ))))).re ≤
        ((D.card : ℝ) ^ R) * (2 * ∑ h ∈ Finset.Ico 1 Λ, ‖cantorFourier g₁ D R ((h : ℝ) * δ)‖) := by
      refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun h hh => ?_
      have hlt : h < Λ := (Finset.mem_Ico.1 hh).2
      have hcoeff_nn : 0 ≤ 1 - (h : ℝ) / (Λ : ℝ) := by
        have : (h : ℝ) / (Λ : ℝ) ≤ 1 := (div_le_one hΛpos).2 (by exact_mod_cast hlt.le)
        linarith
      have hcoeff_le : 1 - (h : ℝ) / (Λ : ℝ) ≤ 1 := by
        have : 0 ≤ (h : ℝ) / (Λ : ℝ) := by positivity
        linarith
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcoeff_nn,
        Complex.norm_pow, Complex.norm_natCast]
      have hneg_norm : ‖cantorFourier g₁ D R (-((h : ℝ) * δ))‖ = ‖cantorFourier g₁ D R ((h : ℝ) * δ)‖ := by
        have hconj : cantorFourier g₁ D R (-((h : ℝ) * δ)) = starRingEnd ℂ (cantorFourier g₁ D R ((h : ℝ) * δ)) := by
          unfold cantorFourier
          rw [map_mul, map_inv₀, map_pow, map_natCast, map_sum]
          congr 1
          refine Finset.sum_congr rfl fun n _ => ?_
          unfold eAdd; rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal, map_ofNat]
        rw [hconj, Complex.norm_conj]
      have hpair : ‖eAdd ((h : ℝ) * ((n₀ : ℝ) / (G : ℝ) + 1 / (8 * (Λ : ℝ)))) * cantorFourier g₁ D R ((h : ℝ) * δ) +
          eAdd (-((h : ℝ) * ((n₀ : ℝ) / (G : ℝ) + 1 / (8 * (Λ : ℝ))))) * cantorFourier g₁ D R (-((h : ℝ) * δ))‖ ≤
          2 * ‖cantorFourier g₁ D R ((h : ℝ) * δ)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_eAdd, norm_eAdd, one_mul, one_mul, hneg_norm]
        linarith
      have h1 : (1 - (h : ℝ) / (Λ : ℝ)) * ((D.card : ℝ) ^ R *
          ‖eAdd ((h : ℝ) * ((n₀ : ℝ) / (G : ℝ) + 1 / (8 * (Λ : ℝ)))) * cantorFourier g₁ D R ((h : ℝ) * δ) +
           eAdd (-((h : ℝ) * ((n₀ : ℝ) / (G : ℝ) + 1 / (8 * (Λ : ℝ))))) * cantorFourier g₁ D R (-((h : ℝ) * δ))‖) ≤
          1 * ((D.card : ℝ) ^ R * (2 * ‖cantorFourier g₁ D R ((h : ℝ) * δ)‖)) := by
        gcongr
      linarith
    have hre_le : ((D.card : ℝ) ^ R)⁻¹ * (2 / (Λ : ℝ) *
        (∑ h ∈ Finset.Ico 1 Λ, ((1 - (h : ℝ) / (Λ : ℝ) : ℝ) : ℂ) * (((D.card : ℂ) ^ R) *
          (eAdd ((h : ℝ) * ((n₀ : ℝ) / (G : ℝ) + 1 / (8 * (Λ : ℝ)))) * cantorFourier g₁ D R ((h : ℝ) * δ) +
           eAdd (-((h : ℝ) * ((n₀ : ℝ) / (G : ℝ) + 1 / (8 * (Λ : ℝ))))) * cantorFourier g₁ D R (-((h : ℝ) * δ))))).re) ≤
        (4 / (Λ : ℝ)) * ∑ h ∈ Finset.Ico 1 Λ, ‖cantorFourier g₁ D R ((h : ℝ) * δ)‖ := by
      set S_sum := ∑ h ∈ Finset.Ico 1 Λ, ‖cantorFourier g₁ D R ((h : ℝ) * δ)‖
      calc ((D.card : ℝ) ^ R)⁻¹ * (2 / (Λ : ℝ) * _)
          ≤ ((D.card : ℝ) ^ R)⁻¹ * (2 / (Λ : ℝ) * ((D.card : ℝ) ^ R * (2 * S_sum))) := by gcongr
        _ = (4 / (Λ : ℝ)) * S_sum := by field_simp [hmR_pos.ne', hΛpos.ne']; ring
    linarith
  have htrunc : ∑ h ∈ Finset.Ico 1 Λ, ‖cantorFourier g₁ D R ((h : ℝ) * δ)‖ ≤
      ∑ h ∈ Finset.Ico 1 Λ, ‖cantorFourier g₁ D L_Λ ((h : ℝ) * δ)‖ :=
    Finset.sum_le_sum fun h _ => cantorFourier_split_norm_le hD hDne hLR ((h : ℝ) * δ)
  have hsmooth : ContDiff ℝ 1 (cantorFourier g₁ D L_Λ) := by
    unfold cantorFourier eAdd
    refine contDiff_const.mul (ContDiff.sum fun n _ => ?_)
    have hlin : ContDiff ℝ 1 (fun x : ℝ => (2 * Real.pi * Complex.I : ℂ) * ((x * (n : ℝ) : ℝ) : ℂ)) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_id.mul contDiff_const))
    exact Complex.contDiff_exp.comp hlin
  have hΛδ : (Λ : ℝ) * δ ≤ 1 := by
    have h1 : (Λ : ℝ) * δ ≤ (Λ : ℝ) * (1 / (4 * (Λ : ℝ))) := mul_le_mul_of_nonneg_left hδ_hi hΛpos.le
    have h2 : (Λ : ℝ) * (1 / (4 * (Λ : ℝ))) = 1 / 4 := by field_simp [hΛpos.ne']
    linarith
  have hsg := sobolev_gallagher_1d hsmooth hδ_pos hΛδ
  have hL1_bound := cantorFourier_L1_le (by omega : 0 < g₁) hD hMD L_Λ
  have hL1'_bound := cantorFourier_deriv_L1_le hg₁ hD hDne hMD hL1
  have hinv_δ : 1 / δ ≤ 4 * (g₂ : ℝ) * (Λ : ℝ) := by
    rw [div_le_iff₀ hδ_pos]
    have h := mul_le_mul_of_nonneg_left hδ_lo (by positivity : (0 : ℝ) ≤ 4 * (g₂ : ℝ) * (Λ : ℝ))
    have hsimp : 4 * (g₂ : ℝ) * (Λ : ℝ) * (1 / (4 * (g₂ : ℝ) * (Λ : ℝ))) = 1 := by
      field_simp [hg₂pos.ne', hΛpos.ne']
    linarith
  have hint_nn : 0 ≤ ∫ θ in (0 : ℝ)..1, ‖cantorFourier g₁ D L_Λ θ‖ :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => norm_nonneg _)
  have hsum_final : ∑ h ∈ Finset.Ico 1 Λ, ‖cantorFourier g₁ D R ((h : ℝ) * δ)‖ ≤
      (4 * (g₂ : ℝ) * (Λ : ℝ)) * (M_D / (g₁ : ℝ)) ^ L_Λ +
        2 * Real.pi * (g₁ : ℝ) * (g₁ : ℝ) ^ L_Λ * (M_D / (g₁ : ℝ)) ^ (L_Λ - 1) := by
    calc ∑ h ∈ Finset.Ico 1 Λ, ‖cantorFourier g₁ D R ((h : ℝ) * δ)‖
        ≤ (1 / δ) * (∫ θ in (0 : ℝ)..1, ‖cantorFourier g₁ D L_Λ θ‖) +
            (∫ θ in (0 : ℝ)..1, ‖deriv (cantorFourier g₁ D L_Λ) θ‖) := htrunc.trans hsg
      _ ≤ (4 * (g₂ : ℝ) * (Λ : ℝ)) * (M_D / (g₁ : ℝ)) ^ L_Λ +
            2 * Real.pi * (g₁ : ℝ) * (g₁ : ℝ) ^ L_Λ * (M_D / (g₁ : ℝ)) ^ (L_Λ - 1) := by
          gcongr
  exact hcount_le.trans (havg_bound.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hsum_final (by positivity : (0 : ℝ) ≤ 4 / (Λ : ℝ)))))

end DigitSums.D14V15NewLemmas

#print axioms DigitSums.D14V15NewLemmas.digitSumBase_carry_free_split
#print axioms DigitSums.D14V15NewLemmas.value_set_conditioning_cs
#print axioms DigitSums.D14V15NewLemmas.plancherel_ap_shift_bound
#print axioms DigitSums.D14V15NewLemmas.card_cantorSet
#print axioms DigitSums.D14V15NewLemmas.cantorFourier_eq_prod
#print axioms DigitSums.D14V15NewLemmas.cantorFourier_split_norm_le
#print axioms DigitSums.D14V15NewLemmas.integral_prod_dilated_le
#print axioms DigitSums.D14V15NewLemmas.cantorFourier_L1_le
#print axioms DigitSums.D14V15NewLemmas.cantorFourier_deriv_L1_le
#print axioms DigitSums.D14V15NewLemmas.fejerKernel_eq_fourier
#print axioms DigitSums.D14V15NewLemmas.fejer_majorant_ge_one
#print axioms DigitSums.D14V15NewLemmas.sobolev_gallagher_1d
#print axioms DigitSums.D14V15NewLemmas.lem_fejer_sobolev_carry
