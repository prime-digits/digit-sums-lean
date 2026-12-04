import Mathlib
import DigitSums.D11Quadrants3

/-!
# D11 (level 1/2 paper), §3/§5: the 2-D Fejér smoothing, Lemma `lem:torus_2d` unconditional

Paper: `papers/D11-level-half/level_half.tex`, Lemma `lem:torus_2d` (§5.2) and the union bound
`eq:E_all` of Proposition `prop:k2_universal` (§3). Work package S1b. Builds on
`DigitSums.D11Quadrants3` (and through it `D11Quadrants2`, `D11Quadrants`), none edited.

Contents:
* Part 1. Integrals of characters on `[0, 1]` and the Fejér kernel `ErdosTuran.K` as an integral
  kernel: `integral_e_int`, `integral_K`.
* Part 2. The 1-D Fejér mean of a periodic step function `F` (`StepFn F cs`): `fejer1d` (a
  trigonometric polynomial of degree `H` with constant term `∫F`, coefficients bounded by `|F̂(h)|`,
  sup norm `≤ 1`, and error `≤ 1/((H+1)η)` at points `η`-far from the jumps).
* Part 3. Bessel's inequality `bessel` and `sum_norm_Fhat_le` (`Σ_{|h| ≤ H} |F̂(h)| ≤ √(2H+1)`).
* Part 4. `fejerSmoothing2D_holds`: the hypothesis `D11Quadrants3.FejerSmoothing2D` of S1 is
  proved for `G(x, y) = F₁(x) \overline{F₂(y)}` with `S = 2H+1`, `η = 2/((H+1)η_sm)`.
* Part 5. Lemma `lem:torus_2d` unconditional: `torus_2d_good` (one good tuple), `torus_2d_rpow`
  (the paper's exponents), the bad-tuple counts `torus_bad_case_sum`, `torus_bad_case_zero`
  (instances of `D11.card_nearInt_le`), `torus_bad_union`, and `torus_2d_full`.
* Part 6. Proposition `prop:k2_universal`, eq:E_all: the regime coverings `quadA_cover`,
  `quadB_cover`, `quadC_cover`; the regime dispatchers `quadA_assembled`, `quadB_assembled`,
  `quadC_assembled` (R1 proved, R2–R4 as hypotheses) and `E_all_quadA`; Quadrant B fully wired to
  the Lean-checked regime bounds: `quadB_density`, `E_all_quadB`, `E_all_quadB_smooth`.

No published theorem is taken as a hypothesis. Analytic inputs used: Mathlib's interval integral
(`integral_exp_mul_complex`, `integral_zpow`, periodicity), the Fejér kernel of
`DigitSums.ErdosTuran`.
-/

namespace DigitSums
namespace D11Quadrants4

open Finset MeasureTheory
open DigitSums.ErdosTuran DigitSums.D11 DigitSums.D11Quadrants DigitSums.D11Quadrants2
  DigitSums.D11Quadrants3

/-! ## Part 1. Characters and the Fejér kernel on `[0, 1]` -/

lemma continuous_e : Continuous e := by unfold e; fun_prop

lemma e_mul_eq_exp (n : ℤ) (t : ℝ) :
    e (n * t) = Complex.exp ((2 * Real.pi * n * Complex.I) * (t : ℂ)) := by
  unfold e; congr 1; push_cast; ring

/-- Orthogonality of characters: `∫_0^1 e(nt) dt = [n = 0]`. -/
lemma integral_e_int (n : ℤ) : ∫ t in (0 : ℝ)..1, e (n * t) = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn; simp [e_zero]
  · simp_rw [e_mul_eq_exp]
    have hc : (2 * Real.pi * n * Complex.I : ℂ) ≠ 0 := by
      have : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      simp [Real.pi_ne_zero, this, Complex.I_ne_zero]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * Real.pi * n * Complex.I * ((1 : ℝ) : ℂ)) = 1 := by
      rw [show (2 * Real.pi * n * Complex.I * ((1 : ℝ) : ℂ)) = n * (2 * Real.pi * Complex.I) by
        push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I n
    rw [Complex.ofReal_one, mul_one] at h1
    rw [Complex.ofReal_one, mul_one, h1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self,
      zero_div]

lemma continuous_K (H : ℕ) : Continuous (K H) := by
  unfold K
  have := continuous_e
  fun_prop

/-- The Fejér kernel has mass one: `∫_0^1 K_H = 1`. -/
lemma integral_K_complex (H : ℕ) : ∫ t in (0 : ℝ)..1, (K H t : ℂ) = 1 := by
  have hK : ∀ t, (K H t : ℂ) = (1 / (H + 1 : ℂ)) * ∑ j ∈ range (H + 1), ∑ j' ∈ range (H + 1), e (((j : ℝ) - j') * t) := fun t => K_expand H t
  simp_rw [hK]
  rw [intervalIntegral.integral_const_mul]
  have hc : ∀ j j' : ℕ, Continuous (fun t : ℝ => e (((j : ℝ) - j') * t)) :=
    fun j j' => continuous_e.comp (continuous_const.mul continuous_id)
  have hii2 : ∀ j ∈ range (H+1), IntervalIntegrable (fun t : ℝ => ∑ j' ∈ range (H + 1), e (((j : ℝ) - j') * t)) volume 0 1 :=
    fun j _ => (continuous_finsetSum _ fun j' _ => hc j j').intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hii2]
  have hterm : ∀ j j' : ℕ, ∫ t in (0 : ℝ)..1, e (((j : ℝ) - j') * t) = if j = j' then 1 else 0 := by
    intro j j'
    have := integral_e_int ((j : ℤ) - j')
    push_cast at this
    rw [this]
    by_cases h : j = j'
    · subst h; simp
    · rw [if_neg (show ¬((j : ℤ) - j' = 0) by omega), if_neg h]
  have hin : ∀ j ∈ range (H + 1), ∫ t in (0 : ℝ)..1,
      ∑ j' ∈ range (H + 1), e (((j : ℝ) - j') * t) = 1 := by
    intro j hj
    rw [intervalIntegral.integral_finsetSum fun j' _ => (hc j j').intervalIntegrable _ _]
    simp_rw [hterm]
    rw [sum_ite_eq]; simp [hj]
  rw [sum_congr rfl hin, sum_const, card_range, nsmul_eq_mul, mul_one]
  have : ((H : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero H
  push_cast
  field_simp

lemma integral_K (H : ℕ) : ∫ t in (0 : ℝ)..1, K H t = 1 := by
  have h := integral_K_complex H
  rw [intervalIntegral.integral_ofReal] at h
  exact_mod_cast h

/-! ## Part 2. The 1-D Fejér mean of a periodic step function -/

/-- **A periodic step function with jumps in `cs + ℤ`, values in the unit disc.** This is the
shape of `F_r^{(1)}`, `F_r^{(2)}` in `lem:torus_2d`: a product of `2^{s+1}` shifted copies of
`f_{M₀}(z) = e(α s_g(⌊g^{ρ+ρ₁}z⌋))`, each piecewise constant with jumps at the points `k/g^{ρ+ρ₁}`
(shifted). `step` says that `F` takes the same value at `u ≤ v` whenever no jump point `c + k`
(`c ∈ cs`, `k ∈ ℤ`) lies in `[u, v]`. Measurability is assumed (it holds for any step function
with finitely many jumps per period). -/
structure StepFn (F : ℝ → ℂ) (cs : Finset ℝ) : Prop where
  periodic : ∀ x, F (x + 1) = F x
  meas : Measurable F
  bound : ∀ x, ‖F x‖ ≤ 1
  step : ∀ u v : ℝ, u ≤ v → (∀ w ∈ Set.Icc u v, ∀ c ∈ cs, ∀ k : ℤ, w ≠ c + k) → F u = F v

/-- Fourier coefficient on `[0, 1]`: `F̂(n) = ∫_0^1 e(-nu) F(u) du`. -/
noncomputable def Fhat (F : ℝ → ℂ) (n : ℤ) : ℂ := ∫ u in (0 : ℝ)..1, e (-(n * u)) * F u

/-- Number of pairs `(j, j') ∈ [0, H]²` with `j - j' = h` (the Fejér weight is `cnt/(H+1)`). -/
def cnt (H : ℕ) (h : ℤ) : ℕ :=
  ((range (H + 1) ×ˢ range (H + 1)).filter (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2 = h)).card

lemma cnt_le (H : ℕ) (h : ℤ) : cnt H h ≤ H + 1 := by
  unfold cnt
  have := Finset.card_le_card_of_injOn (s := (range (H + 1) ×ˢ range (H + 1)).filter
    (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2 = h)) (t := range (H + 1)) Prod.fst ?_ ?_
  · simpa using this
  · intro p hp
    simp only [coe_filter, mem_product, mem_range, Set.mem_setOf_eq] at hp
    simpa using hp.1.1
  · intro p hp q hq hpq
    simp only [coe_filter, mem_product, mem_range, Set.mem_setOf_eq] at hp hq
    have h1 : p.1 = q.1 := hpq
    have h2 : p.2 = q.2 := by omega
    exact Prod.ext h1 h2

lemma cnt_zero (H : ℕ) : cnt H 0 = H + 1 := by
  refine le_antisymm (cnt_le H 0) ?_
  unfold cnt
  have := Finset.card_le_card_of_injOn (s := range (H + 1)) (t := (range (H + 1) ×ˢ
    range (H + 1)).filter (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2 = 0)) (fun j => (j, j)) ?_ ?_
  · simpa using this
  · intro j hj
    simp only [coe_range, Set.mem_Iio] at hj
    simp only [coe_filter, mem_product, mem_range, Set.mem_setOf_eq, sub_self, and_true]
    exact ⟨hj, hj⟩
  · intro a _ b _ hab
    simpa using hab

/-- Regrouping a double sum over `[0, H]²` by the difference `j - j' ∈ [-H, H]`. -/
lemma regroup (H : ℕ) (f : ℤ → ℂ) :
    ∑ j ∈ range (H + 1), ∑ j' ∈ range (H + 1), f ((j : ℤ) - j') =
      ∑ h ∈ Icc (-(H : ℤ)) H, (cnt H h : ℂ) * f h := by
  rw [← sum_product' (f := fun j j' : ℕ => f ((j : ℤ) - j'))]
  rw [← sum_fiberwise_of_maps_to (t := Icc (-(H : ℤ)) H)
    (g := fun p : ℕ × ℕ => (p.1 : ℤ) - p.2)]
  · refine sum_congr rfl fun h _ => ?_
    rw [sum_congr rfl (g := fun _ => f h)]
    · rw [sum_const, nsmul_eq_mul]; rfl
    · intro p hp
      rw [mem_filter] at hp
      simp only [hp.2]
  · intro p hp
    simp only [mem_product, mem_range] at hp
    simp only [mem_Icc]
    omega

variable {F : ℝ → ℂ} {cs : Finset ℝ}

lemma StepFn.ii_comp (hF : StepFn F cs) (x a b : ℝ) :
    IntervalIntegrable (fun t => F (x - t)) volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℂ))).mono_fun ?_ ?_
  · exact (hF.meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t => by simpa using hF.bound (x - t)

lemma StepFn.ii (hF : StepFn F cs) (a b : ℝ) : IntervalIntegrable F volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℂ))).mono_fun ?_ ?_
  · exact hF.meas.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t => by simpa using hF.bound t

lemma norm_Fhat_le (hF : StepFn F cs) (n : ℤ) : ‖Fhat F n‖ ≤ 1 := by
  unfold Fhat
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := 1)
    (f := fun u => e (-(n * u)) * F u) (fun u _ => by rw [norm_mul, norm_e, one_mul]; exact hF.bound u)
  simpa using this

lemma Fhat_zero (F : ℝ → ℂ) : Fhat F 0 = ∫ u in (0 : ℝ)..1, F u := by
  simp [Fhat, e_zero]

/-- Convolution of a character with `F`: `∫_0^1 e(nt) F(x - t) dt = e(nx) F̂(n)`. -/
lemma conv_e (hF : StepFn F cs) (n : ℤ) (x : ℝ) :
    ∫ t in (0 : ℝ)..1, e (n * t) * F (x - t) = e (n * x) * Fhat F n := by
  set φ : ℝ → ℂ := fun u => e (n * (x - u)) * F u
  have h1 : ∀ t, e (n * t) * F (x - t) = φ (x - t) := by intro t; simp [φ]
  simp_rw [h1]
  rw [intervalIntegral.integral_comp_sub_left φ x]
  have hper : Function.Periodic φ 1 := by
    intro u; simp only [φ]
    rw [show (n : ℝ) * (x - (u + 1)) = n * (x - u) + ((-n : ℤ) : ℝ) by push_cast; ring,
      e_add_int, hF.periodic]
  have := hper.intervalIntegral_add_eq (x - 1) 0
  rw [show x - 0 = x - 1 + 1 by ring, this, zero_add]
  unfold Fhat
  rw [← intervalIntegral.integral_const_mul]
  congr 1; ext u; simp only [φ]; rw [← mul_assoc, ← e_add]; congr 2; ring

/-- The Fejér coefficients `c_h = (cnt(h)/(H+1)) F̂(h)`. -/
noncomputable def fejC (F : ℝ → ℂ) (H : ℕ) (h : ℤ) : ℂ := (cnt H h / (H + 1 : ℂ)) * Fhat F h

/-- The Fejér trigonometric polynomial `Σ_{|h| ≤ H} c_h e(hx)`. -/
noncomputable def fejP (F : ℝ → ℂ) (H : ℕ) (x : ℝ) : ℂ :=
  ∑ h ∈ Icc (-(H : ℤ)) H, fejC F H h * e (h * x)

/-- The Fejér polynomial is the convolution with the Fejér kernel. -/
lemma fejP_eq_conv (hF : StepFn F cs) (H : ℕ) (x : ℝ) :
    fejP F H x = ∫ t in (0 : ℝ)..1, (K H t : ℂ) * F (x - t) := by
  have hc : ∀ j j' : ℕ, Continuous (fun t : ℝ => e ((((j : ℤ) - j' : ℤ) : ℝ) * t)) :=
    fun j j' => continuous_e.comp (continuous_const.mul continuous_id)
  have hK : ∀ t, (K H t : ℂ) * F (x - t) = (1 / (H + 1 : ℂ)) * ∑ j ∈ range (H + 1),
      ∑ j' ∈ range (H + 1), e ((((j : ℤ) - j' : ℤ) : ℝ) * t) * F (x - t) := by
    intro t; rw [K_expand, mul_assoc, sum_mul]; congr 1
    refine sum_congr rfl fun j _ => ?_; rw [sum_mul]
    refine sum_congr rfl fun j' _ => ?_; push_cast; rfl
  simp_rw [hK]
  rw [intervalIntegral.integral_const_mul]
  have hii : ∀ j j' : ℕ, IntervalIntegrable
      (fun t : ℝ => e ((((j : ℤ) - j' : ℤ) : ℝ) * t) * F (x - t)) volume 0 1 :=
    fun j j' => (hF.ii_comp x 0 1).continuousOn_mul (hc j j').continuousOn
  rw [intervalIntegral.integral_finsetSum fun j _ =>
    (by
      have : IntervalIntegrable (fun t : ℝ => ∑ j' ∈ range (H + 1),
          e ((((j : ℤ) - j' : ℤ) : ℝ) * t) * F (x - t)) volume 0 1 := by
        have h := IntervalIntegrable.sum (range (H + 1)) fun j' _ => hii j j'
        convert h using 1; ext t; simp [Finset.sum_apply]
      exact this)]
  simp_rw [intervalIntegral.integral_finsetSum fun j' _ => hii _ j', conv_e hF]
  rw [regroup H (fun h => e (h * x) * Fhat F h), mul_sum]
  unfold fejP fejC
  refine sum_congr rfl fun h _ => ?_
  ring

/-- `|fejP| ≤ 1` (positivity of the Fejér kernel). -/
lemma norm_fejP_le (hF : StepFn F cs) (H : ℕ) (x : ℝ) : ‖fejP F H x‖ ≤ 1 := by
  rw [fejP_eq_conv hF]
  have := intervalIntegral.norm_integral_le_of_norm_le (a := 0) (b := 1) (μ := volume)
    (f := fun t => (K H t : ℂ) * F (x - t)) (g := K H) zero_le_one
    (Filter.Eventually.of_forall fun t _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (K_nonneg H t)]
      exact mul_le_of_le_one_right (K_nonneg H t) (hF.bound _))
    ((continuous_K H).intervalIntegrable _ _)
  rwa [integral_K] at this

/-- Off the jumps, `F` is constant on the `η`-neighbourhood. -/
lemma StepFn.const_near (hF : StepFn F cs) {η x t : ℝ} (hfar : ∀ c ∈ cs, ¬ nearInt η (x - c))
    (ht : |t| ≤ η) : F (x - t) = F x := by
  rcases le_total (x - t) x with h | h
  · refine hF.step (x - t) x h fun w hw c hc k hwk => hfar c hc ⟨k, ?_⟩
    rw [Set.mem_Icc] at hw
    rw [abs_le] at ht ⊢
    constructor <;> linarith
  · refine (hF.step x (x - t) h fun w hw c hc k hwk => hfar c hc ⟨k, ?_⟩).symm
    rw [Set.mem_Icc] at hw
    rw [abs_le] at ht ⊢
    constructor <;> linarith

lemma integral_inv_sq_right {η : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2) :
    ∫ t in η..(1 / 2 : ℝ), t ^ (-2 : ℤ) = 1 / η - 2 := by
  rw [integral_zpow (Or.inr ⟨by norm_num, ?_⟩)]
  · norm_num; field_simp; ring
  · rw [Set.mem_uIcc]; intro h; rcases h with h | h <;> linarith [h.1, h.2]

lemma integral_inv_sq_left {η : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2) :
    ∫ t in (-(1 / 2) : ℝ)..(-η), t ^ (-2 : ℤ) = 1 / η - 2 := by
  rw [integral_zpow (Or.inr ⟨by norm_num, ?_⟩)]
  · norm_num; field_simp; ring
  · rw [Set.mem_uIcc]; intro h; rcases h with h | h <;> linarith [h.1, h.2]

/-- **The Fejér tail away from the jumps**: if `x` is `η`-far from every jump point
(`0 < η ≤ 1/2`), then `|F(x) - fejP(x)| ≤ 1/((H+1)η)`. -/
lemma fejP_error (hF : StepFn F cs) (H : ℕ) {η x : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2)
    (hfar : ∀ c ∈ cs, ¬ nearInt η (x - c)) :
    ‖F x - fejP F H x‖ ≤ 1 / ((H + 1) * η) := by
  set ψ : ℝ → ℂ := fun t => (K H t : ℂ) * (F x - F (x - t))
  have hKc : Continuous (fun t => (K H t : ℂ)) := Complex.continuous_ofReal.comp (continuous_K H)
  have hψi : ∀ a b, IntervalIntegrable ψ volume a b := fun a b =>
    ((intervalIntegrable_const (c := F x)).sub (hF.ii_comp x a b)).continuousOn_mul hKc.continuousOn
  have hdiff : F x - fejP F H x = ∫ t in (0 : ℝ)..1, ψ t := by
    rw [fejP_eq_conv hF]
    have h1 : F x = ∫ t in (0 : ℝ)..1, (K H t : ℂ) * F x := by
      rw [intervalIntegral.integral_mul_const, integral_K_complex, one_mul]
    rw [h1, ← intervalIntegral.integral_sub (hKc.intervalIntegrable _ _ |>.mul_const _)
      ((hF.ii_comp x 0 1).continuousOn_mul hKc.continuousOn)]
    · congr 1; ext t; simp only [ψ]; ring
  have hper : Function.Periodic ψ 1 := by
    intro t; simp only [ψ]
    rw [show K H (t + 1) = K H t by exact_mod_cast K_add_int H t 1,
      show x - (t + 1) = (x - t) + (-1 : ℝ) by ring]
    rw [show F (x - t + -1) = F (x - t) by
      have := hF.periodic (x - t + -1); rw [show x - t + -1 + 1 = x - t by ring] at this
      exact this.symm]
  have hshift : ∫ t in (0 : ℝ)..1, ψ t = ∫ t in (-(1 / 2) : ℝ)..(1 / 2), ψ t := by
    have := hper.intervalIntegral_add_eq 0 (-(1 / 2))
    rw [zero_add] at this
    rw [this]; norm_num
  have hsplit : ∫ t in (-(1 / 2) : ℝ)..(1 / 2), ψ t =
      (∫ t in (-(1 / 2) : ℝ)..(-η), ψ t) + (∫ t in (-η)..η, ψ t) + ∫ t in η..(1 / 2 : ℝ), ψ t := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hψi _ _) (hψi _ _),
      intervalIntegral.integral_add_adjacent_intervals (hψi _ _) (hψi _ _)]
  have hmid : ∫ t in (-η)..η, ψ t = 0 := by
    have : Set.EqOn ψ (fun _ => 0) (Set.uIcc (-η) η) := by
      intro t ht
      rw [Set.uIcc_of_le (by linarith), Set.mem_Icc] at ht
      simp only [ψ]
      rw [hF.const_near hfar (abs_le.mpr ht), sub_self, mul_zero]
    rw [intervalIntegral.integral_congr this, intervalIntegral.integral_zero]
  have hbnd : ∀ t : ℝ, η ≤ |t| → |t| ≤ 1 / 2 → ‖ψ t‖ ≤ 1 / (2 * (H + 1)) * t ^ (-2 : ℤ) := by
    intro t h1 h2
    have ht0 : t ≠ 0 := by intro h; rw [h, abs_zero] at h1; linarith
    simp only [ψ]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (K_nonneg H t)]
    have hF2 : ‖F x - F (x - t)‖ ≤ 2 := by
      calc ‖F x - F (x - t)‖ ≤ ‖F x‖ + ‖F (x - t)‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (hF.bound _) (hF.bound _)
        _ = 2 := by norm_num
    have hK := K_le (H := H) h2 ht0
    have hsq : (0 : ℝ) < t ^ 2 := by positivity
    calc K H t * ‖F x - F (x - t)‖ ≤ (1 / (4 * (H + 1) * t ^ 2)) * 2 :=
          mul_le_mul hK hF2 (norm_nonneg _) (by positivity)
      _ = 1 / (2 * (H + 1)) * t ^ (-2 : ℤ) := by
          rw [zpow_neg, zpow_ofNat]; field_simp; ring
  have hgi : ∀ a b : ℝ, (0 : ℝ) ∉ Set.uIcc a b →
      IntervalIntegrable (fun t : ℝ => 1 / (2 * (H + 1)) * t ^ (-2 : ℤ)) volume a b :=
    fun a b h => (intervalIntegral.intervalIntegrable_zpow (Or.inr h)).const_mul _
  have hR : ‖∫ t in η..(1 / 2 : ℝ), ψ t‖ ≤ 1 / (2 * (H + 1)) * (1 / η - 2) := by
    have := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hη2
      (Filter.Eventually.of_forall fun t (ht : t ∈ Set.Ioc η (1 / 2)) =>
        hbnd t (by rw [abs_of_pos (by linarith [ht.1])]; exact ht.1.le)
          (by rw [abs_of_pos (by linarith [ht.1])]; exact ht.2))
      (hgi η (1 / 2) (by rw [Set.mem_uIcc]; intro h; rcases h with h | h <;> linarith [h.1, h.2]))
    rwa [intervalIntegral.integral_const_mul, integral_inv_sq_right hη hη2] at this
  have hL : ‖∫ t in (-(1 / 2) : ℝ)..(-η), ψ t‖ ≤ 1 / (2 * (H + 1)) * (1 / η - 2) := by
    have := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (by linarith : -(1 / 2 : ℝ) ≤ -η)
      (Filter.Eventually.of_forall fun t (ht : t ∈ Set.Ioc (-(1 / 2)) (-η)) =>
        hbnd t (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2])
          (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.1]))
      (hgi (-(1 / 2)) (-η) (by rw [Set.mem_uIcc]; intro h; rcases h with h | h <;> linarith [h.1, h.2]))
    rwa [intervalIntegral.integral_const_mul, integral_inv_sq_left hη hη2] at this
  rw [hdiff, hshift, hsplit, hmid, add_zero]
  have hH : (0 : ℝ) < H + 1 := by positivity
  calc ‖(∫ t in (-(1 / 2) : ℝ)..(-η), ψ t) + ∫ t in η..(1 / 2 : ℝ), ψ t‖
      ≤ ‖∫ t in (-(1 / 2) : ℝ)..(-η), ψ t‖ + ‖∫ t in η..(1 / 2 : ℝ), ψ t‖ := norm_add_le _ _
    _ ≤ 1 / (2 * (H + 1)) * (1 / η - 2) + 1 / (2 * (H + 1)) * (1 / η - 2) := add_le_add hL hR
    _ ≤ 1 / ((H + 1) * η) := by
        have : 1 / (2 * ((H : ℝ) + 1)) * (1 / η - 2) + 1 / (2 * (H + 1)) * (1 / η - 2) =
            1 / ((H + 1) * η) - 2 / (H + 1) := by field_simp; ring
        rw [this]; have : (0 : ℝ) ≤ 2 / (H + 1) := by positivity
        linarith

/-- **The 1-D Fejér smoothing of a periodic step function.** For `0 < η ≤ 1/2` there is a
trigonometric polynomial `Σ_{|h| ≤ H} c_h e(hx)` with `c_0 = ∫_0^1 F`, `|c_h| ≤ |F̂(h)|`,
sup norm `≤ 1`, and `|F(x) - Σ c_h e(hx)| ≤ 1/((H+1)η)` at every `x` that is `η`-far from all
jump points. -/
theorem fejer1d (hF : StepFn F cs) (H : ℕ) {η : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2) :
    ∃ c : ℤ → ℂ, c 0 = (∫ u in (0 : ℝ)..1, F u) ∧ (∀ h, ‖c h‖ ≤ ‖Fhat F h‖) ∧
      ∀ x : ℝ, ‖∑ h ∈ Icc (-(H : ℤ)) H, c h * e (h * x)‖ ≤ 1 ∧
        ((∀ c ∈ cs, ¬ nearInt η (x - c)) →
          ‖F x - ∑ h ∈ Icc (-(H : ℤ)) H, c h * e (h * x)‖ ≤ 1 / ((H + 1) * η)) := by
  refine ⟨fejC F H, ?_, ?_, fun x => ⟨norm_fejP_le hF H x, fejP_error hF H hη hη2⟩⟩
  · unfold fejC; rw [cnt_zero, Fhat_zero]; push_cast
    have : ((H : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero H
    field_simp
  · intro h
    unfold fejC
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [norm_div, Complex.norm_natCast]
    have h1 : ‖(H + 1 : ℂ)‖ = H + 1 := by
      have : (H + 1 : ℂ) = ((H + 1 : ℕ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_natCast]; push_cast; rfl
    rw [h1, div_le_one (by positivity)]
    exact_mod_cast cnt_le H h

/-! ## Part 3. Bessel's inequality and `Σ_{|h| ≤ H} |F̂(h)| ≤ √(2H+1)` -/

open ComplexConjugate

lemma ii_of_bdd {f : ℝ → ℂ} (hf : Measurable f) (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  refine (intervalIntegrable_const (c := (B : ℂ))).mono_fun hf.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun t => ?_
  simp only [Complex.norm_real, Real.norm_eq_abs]
  exact le_trans (hB t) (le_abs_self B)

/-- The Fourier partial sum `Q(u) = Σ_{|h| ≤ H} F̂(h) e(hu)`. -/
noncomputable def fourierPoly (F : ℝ → ℂ) (H : ℕ) (u : ℝ) : ℂ :=
  ∑ h ∈ Icc (-(H : ℤ)) H, Fhat F h * e (h * u)

lemma continuous_e_mul (k : ℤ) : Continuous (fun u : ℝ => e (k * u)) :=
  continuous_e.comp (continuous_const.mul continuous_id)

lemma continuous_fourierPoly (F : ℝ → ℂ) (H : ℕ) : Continuous (fourierPoly F H) := by
  unfold fourierPoly
  exact continuous_finsetSum _ fun h _ => continuous_const.mul (continuous_e_mul h)

lemma integral_F_conj_Q (hF : StepFn F cs) (H : ℕ) :
    ∫ u in (0 : ℝ)..1, F u * conj (fourierPoly F H u) =
      ∑ h ∈ Icc (-(H : ℤ)) H, ((‖Fhat F h‖ ^ 2 : ℝ) : ℂ) := by
  unfold fourierPoly
  simp_rw [map_sum, mul_sum]
  have hint : ∀ h ∈ Icc (-(H : ℤ)) H,
      IntervalIntegrable (fun u => F u * conj (Fhat F h * e (h * u))) volume 0 1 := fun h _ =>
    (hF.ii 0 1).mul_continuousOn
      (Complex.continuous_conj.comp (continuous_const.mul (continuous_e_mul h))).continuousOn
  rw [intervalIntegral.integral_finsetSum hint]
  refine sum_congr rfl fun h _ => ?_
  have : ∀ u, F u * conj (Fhat F h * e (h * u)) = conj (Fhat F h) * (e (-(h * u)) * F u) := by
    intro u; rw [map_mul, ← e_neg]; ring
  simp_rw [this]
  rw [intervalIntegral.integral_const_mul]
  change conj (Fhat F h) * Fhat F h = _
  rw [mul_comm, Complex.mul_conj']; push_cast; rfl

lemma integral_Q_conj_Q (F : ℝ → ℂ) (H : ℕ) :
    ∫ u in (0 : ℝ)..1, fourierPoly F H u * conj (fourierPoly F H u) =
      ∑ h ∈ Icc (-(H : ℤ)) H, ((‖Fhat F h‖ ^ 2 : ℝ) : ℂ) := by
  have hexp : ∀ u, fourierPoly F H u * conj (fourierPoly F H u) =
      ∑ h ∈ Icc (-(H : ℤ)) H, ∑ h' ∈ Icc (-(H : ℤ)) H,
        (Fhat F h * conj (Fhat F h')) * e (((h - h' : ℤ) : ℝ) * u) := by
    intro u; unfold fourierPoly; rw [map_sum, sum_mul_sum]
    refine sum_congr rfl fun h _ => sum_congr rfl fun h' _ => ?_
    rw [map_mul, ← e_neg]
    have : e (((h - h' : ℤ) : ℝ) * u) = e (h * u) * e (-(h' * u)) := by
      rw [← e_add]; push_cast; ring_nf
    rw [this]; ring
  simp_rw [hexp]
  have hint1 : ∀ h ∈ Icc (-(H : ℤ)) H, ∀ h' ∈ Icc (-(H : ℤ)) H, IntervalIntegrable
      (fun u : ℝ => (Fhat F h * conj (Fhat F h')) * e (((h - h' : ℤ) : ℝ) * u)) volume 0 1 :=
    fun h _ h' _ => (continuous_const.mul (continuous_e_mul _)).intervalIntegrable _ _
  have hint2 : ∀ h ∈ Icc (-(H : ℤ)) H, IntervalIntegrable (fun u : ℝ => ∑ h' ∈ Icc (-(H : ℤ)) H,
      (Fhat F h * conj (Fhat F h')) * e (((h - h' : ℤ) : ℝ) * u)) volume 0 1 :=
    fun h _ => (continuous_finsetSum _ fun h' _ =>
      continuous_const.mul (continuous_e_mul _)).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hint2]
  refine sum_congr rfl fun h hh => ?_
  rw [intervalIntegral.integral_finsetSum (hint1 h hh)]
  simp_rw [intervalIntegral.integral_const_mul, integral_e_int]
  rw [sum_congr rfl (g := fun h' => if h = h' then Fhat F h * conj (Fhat F h') else 0)]
  · rw [sum_ite_eq, if_pos hh, Complex.mul_conj']; push_cast; rfl
  · intro h' _
    by_cases hh' : h = h'
    · subst hh'; simp
    · rw [if_neg (show ¬(h - h' = 0) by omega), if_neg hh', mul_zero]

/-- **Bessel's inequality** for a step function with `|F| ≤ 1`:
`Σ_{|h| ≤ H} |F̂(h)|² ≤ 1` (the paper's "Parseval"). -/
theorem bessel (hF : StepFn F cs) (H : ℕ) : ∑ h ∈ Icc (-(H : ℤ)) H, ‖Fhat F h‖ ^ 2 ≤ 1 := by
  set Q := fourierPoly F H
  set s : ℝ := ∑ h ∈ Icc (-(H : ℤ)) H, ‖Fhat F h‖ ^ 2 with hs
  have hQc := continuous_fourierPoly F H
  have hcF : Measurable (fun u => conj (F u)) := Complex.continuous_conj.measurable.comp hF.meas
  have i1 : IntervalIntegrable (fun u => F u * conj (F u)) volume 0 1 :=
    ii_of_bdd (hF.meas.mul hcF) 1 (fun u => by
      simp only [Pi.mul_apply]
      rw [norm_mul, Complex.norm_conj]
      nlinarith [hF.bound u, norm_nonneg (F u)]) 0 1
  have i2 : IntervalIntegrable (fun u => F u * conj (Q u)) volume 0 1 :=
    (hF.ii 0 1).mul_continuousOn (Complex.continuous_conj.comp hQc).continuousOn
  have i3 : IntervalIntegrable (fun u => Q u * conj (F u)) volume 0 1 :=
    (ii_of_bdd hcF 1 (fun u => by rw [Complex.norm_conj]; exact hF.bound u) 0 1).continuousOn_mul
      hQc.continuousOn
  have i4 : IntervalIntegrable (fun u => Q u * conj (Q u)) volume 0 1 :=
    (hQc.mul (Complex.continuous_conj.comp hQc)).intervalIntegrable _ _
  have hI2 : ∫ u in (0 : ℝ)..1, F u * conj (Q u) = (s : ℂ) := by
    rw [integral_F_conj_Q hF H, hs]; push_cast; rfl
  have hI3 : ∫ u in (0 : ℝ)..1, Q u * conj (F u) = (s : ℂ) := by
    have : ∀ u, Q u * conj (F u) = conj (F u * conj (Q u)) := by intro u; simp [mul_comm]
    simp_rw [this]
    rw [intervalIntegral.intervalIntegral_conj, hI2, Complex.conj_ofReal]
  have hI4 : ∫ u in (0 : ℝ)..1, Q u * conj (Q u) = (s : ℂ) := by
    rw [integral_Q_conj_Q F H, hs]; push_cast; rfl
  have hnorm : ∀ z : ℂ, z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z; rw [Complex.mul_conj']; push_cast; rfl
  have hD : ∫ u in (0 : ℝ)..1, (F u - Q u) * conj (F u - Q u) =
      (∫ u in (0 : ℝ)..1, F u * conj (F u)) - s := by
    have hG : ∀ u, (F u - Q u) * conj (F u - Q u) =
        F u * conj (F u) - F u * conj (Q u) - Q u * conj (F u) + Q u * conj (Q u) := by
      intro u; rw [map_sub]; ring
    simp_rw [hG]
    rw [intervalIntegral.integral_add ((i1.sub i2).sub i3) i4,
      intervalIntegral.integral_sub (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2,
      hI2, hI3, hI4]
    ring
  simp_rw [hnorm] at hD
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal] at hD
  have hDr : ∫ u in (0 : ℝ)..1, ‖F u - Q u‖ ^ 2 = (∫ u in (0 : ℝ)..1, ‖F u‖ ^ 2) - s := by
    exact_mod_cast hD
  have hpos : 0 ≤ ∫ u in (0 : ℝ)..1, ‖F u - Q u‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun u _ => by positivity
  have hle : ∫ u in (0 : ℝ)..1, ‖F u‖ ^ 2 ≤ 1 := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := 1)
      (f := fun u => ‖F u‖ ^ 2) (fun u _ => by
        rw [Real.norm_of_nonneg (by positivity)]
        nlinarith [hF.bound u, norm_nonneg (F u)])
    simp only [sub_zero, abs_one, mul_one] at this
    exact le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using this)
  linarith

lemma card_Icc_int (H : ℕ) : ((Icc (-(H : ℤ)) H).card : ℝ) = 2 * H + 1 := by
  rw [Int.card_Icc]
  have : (H : ℤ) + 1 - -(H : ℤ) = ((2 * H + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.toNat_natCast]; push_cast; ring

/-- `Σ_{|h| ≤ H} |F̂(h)| ≤ √(2H+1)` (Cauchy–Schwarz and Bessel). -/
theorem sum_norm_Fhat_le (hF : StepFn F cs) (H : ℕ) :
    ∑ h ∈ Icc (-(H : ℤ)) H, ‖Fhat F h‖ ≤ Real.sqrt (2 * H + 1) := by
  apply Real.le_sqrt_of_sq_le
  have := Finset.sum_mul_sq_le_sq_mul_sq (Icc (-(H : ℤ)) H) (fun _ => (1 : ℝ)) (fun h => ‖Fhat F h‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at this
  rw [card_Icc_int] at this
  have hb := bessel hF H
  have h0 : (0 : ℝ) ≤ 2 * H + 1 := by positivity
  nlinarith

/-! ## Part 4. The 2-D Fejér smoothing: `FejerSmoothing2D` holds -/

lemma StepFn.conj (hF : StepFn F cs) : StepFn (fun u => conj (F u)) cs where
  periodic x := by simp only [hF.periodic]
  meas := Complex.continuous_conj.measurable.comp hF.meas
  bound x := by rw [Complex.norm_conj]; exact hF.bound x
  step u v huv h := by simp only [hF.step u v huv h]

/-- `Σ_{|h| ≤ H} |c_h| ≤ √(2H+1)` for the Fejér coefficients. -/
lemma sum_norm_le_of_le_Fhat (hF : StepFn F cs) (H : ℕ) (c : ℤ → ℂ)
    (hc : ∀ h, ‖c h‖ ≤ ‖Fhat F h‖) : ∑ h ∈ Icc (-(H : ℤ)) H, ‖c h‖ ≤ Real.sqrt (2 * H + 1) :=
  le_trans (sum_le_sum fun h _ => hc h) (sum_norm_Fhat_le hF H)

/-- **The 2-D smoothing for a product of step functions.** For step functions `F₁`, `F₂` (jumps in
`cs₁`, `cs₂`), `0 < η_sm ≤ 1/2`, the hypothesis `FejerSmoothing2D` of S1 holds for
`G(x, y) = F₁(x)F₂(y)` with `I = (∫F₁)(∫F₂)`, `S = 2H+1`, error `2/((H+1)η_sm)` off the jump lines.
The polynomial is `P₁(x)P₂(y)` with `P_i` the 1-D Fejér means (= convolution of `G` with the 2-D
Fejér kernel `K_H(s)K_H(t)`). -/
theorem fejerSmoothing2D_prod {F₁ F₂ : ℝ → ℂ} {cs₁ cs₂ : Finset ℝ} (hF₁ : StepFn F₁ cs₁)
    (hF₂ : StepFn F₂ cs₂) (H : ℕ) {ηsm : ℝ} (hη : 0 < ηsm) (hη2 : ηsm ≤ 1 / 2) :
    FejerSmoothing2D (fun x y => F₁ x * F₂ y)
      ((∫ u in (0 : ℝ)..1, F₁ u) * ∫ u in (0 : ℝ)..1, F₂ u) H (2 * H + 1)
      (2 / ((H + 1) * ηsm)) ηsm cs₁ cs₂ := by
  obtain ⟨c₁, hc₁0, hc₁F, hc₁x⟩ := fejer1d hF₁ H hη hη2
  obtain ⟨c₂, hc₂0, hc₂F, hc₂x⟩ := fejer1d hF₂ H hη hη2
  set B := Icc (-(H : ℤ)) H
  set P₁ : ℝ → ℂ := fun x => ∑ h ∈ B, c₁ h * e (h * x)
  set P₂ : ℝ → ℂ := fun y => ∑ h ∈ B, c₂ h * e (h * y)
  have hfac : ∀ x y : ℝ, ∑ h ∈ fbox H, (c₁ h.1 * c₂ h.2) * e (h.1 * x + h.2 * y) = P₁ x * P₂ y := by
    intro x y
    simp only [fbox, P₁, P₂]
    rw [sum_product, sum_mul_sum]
    refine sum_congr rfl fun h₁ _ => sum_congr rfl fun h₂ _ => ?_
    rw [e_add]; ring
  refine ⟨fun h => c₁ h.1 * c₂ h.2, by simp [hc₁0, hc₂0], ?_, fun x y => ?_⟩
  · -- the coefficient sum
    have hsub : ∑ h ∈ (fbox H).erase (0, 0), ‖c₁ h.1 * c₂ h.2‖ ≤ ∑ h ∈ fbox H, ‖c₁ h.1 * c₂ h.2‖ :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => norm_nonneg _
    refine le_trans hsub ?_
    simp only [fbox, norm_mul]
    rw [sum_product]
    simp only
    rw [← sum_mul_sum]
    have h1 := sum_norm_le_of_le_Fhat hF₁ H c₁ hc₁F
    have h2 := sum_norm_le_of_le_Fhat hF₂ H c₂ hc₂F
    have h0 : (0 : ℝ) ≤ 2 * H + 1 := by positivity
    calc (∑ h ∈ B, ‖c₁ h‖) * ∑ h ∈ B, ‖c₂ h‖ ≤ Real.sqrt (2 * H + 1) * Real.sqrt (2 * H + 1) :=
          mul_le_mul h1 h2 (sum_nonneg fun _ _ => norm_nonneg _) (Real.sqrt_nonneg _)
      _ = 2 * H + 1 := Real.mul_self_sqrt h0
  · rw [hfac x y]
    obtain ⟨hP₁, hE₁⟩ := hc₁x x
    obtain ⟨hP₂, hE₂⟩ := hc₂x y
    have hb₁ := hF₁.bound x
    have hb₂ := hF₂.bound y
    refine ⟨?_, fun hx hy => ?_⟩
    · calc ‖F₁ x * F₂ y - P₁ x * P₂ y‖ ≤ ‖F₁ x * F₂ y‖ + ‖P₁ x * P₂ y‖ := norm_sub_le _ _
        _ = ‖F₁ x‖ * ‖F₂ y‖ + ‖P₁ x‖ * ‖P₂ y‖ := by rw [norm_mul, norm_mul]
        _ ≤ 1 * 1 + 1 * 1 := by
            gcongr
        _ = 2 := by norm_num
    · have e₁ := hE₁ hx
      have e₂ := hE₂ hy
      have hid : F₁ x * F₂ y - P₁ x * P₂ y = (F₁ x - P₁ x) * F₂ y + P₁ x * (F₂ y - P₂ y) := by ring
      rw [hid]
      calc ‖(F₁ x - P₁ x) * F₂ y + P₁ x * (F₂ y - P₂ y)‖
          ≤ ‖F₁ x - P₁ x‖ * ‖F₂ y‖ + ‖P₁ x‖ * ‖F₂ y - P₂ y‖ := by
            refine le_trans (norm_add_le _ _) ?_; rw [norm_mul, norm_mul]
        _ ≤ 1 / ((H + 1) * ηsm) * 1 + 1 * (1 / ((H + 1) * ηsm)) := by
            gcongr
        _ = 2 / ((H + 1) * ηsm) := by ring

/-- **`FejerSmoothing2D` holds for the paper's `G_r(x, y) = F_r^{(1)}(x)\overline{F_r^{(2)}(y)}`**
(Lemma `lem:torus_2d`, first paragraph of the proof, l.~419–420), with the paper's
`p̂(0,0) = (∫F^{(1)})(∫\overline{F^{(2)}})`, `Σ_{h ≠ 0}|p̂(h)| ≤ 2H_cut + 1` (the paper:
`≤ 3g^{2ρ}`), error `≤ 2` everywhere and `≤ 2/((H_cut+1)η_sm)` off the `η_sm`-neighbourhoods of
the jump lines (the paper: `O(g^{-0.5ρ})` with `H_cut = g^{2ρ}`, `η_sm = g^{-1.5ρ}`). -/
theorem fejerSmoothing2D_holds {F₁ F₂ : ℝ → ℂ} {cs₁ cs₂ : Finset ℝ} (hF₁ : StepFn F₁ cs₁)
    (hF₂ : StepFn F₂ cs₂) (H : ℕ) {ηsm : ℝ} (hη : 0 < ηsm) (hη2 : ηsm ≤ 1 / 2) :
    FejerSmoothing2D (fun x y => F₁ x * conj (F₂ y))
      ((∫ u in (0 : ℝ)..1, F₁ u) * ∫ u in (0 : ℝ)..1, conj (F₂ u)) H (2 * H + 1)
      (2 / ((H + 1) * ηsm)) ηsm cs₁ cs₂ :=
  fejerSmoothing2D_prod hF₁ hF₂.conj H hη hη2

/-! ## Part 5. Lemma `lem:torus_2d`, unconditional -/

open scoped Classical in
/-- **Lemma `lem:torus_2d`, eq:torus_2d for one good tuple, unconditional.** Paper: D11 §5.2,
Lemma `lem:torus_2d` (label `lem:torus_2d`), eq:torus_2d. Let `F₁`, `F₂` be periodic step functions
with values in the unit disc and jumps in `cs₁`, `cs₂` (the paper's `F_r^{(1)}`, `F_r^{(2)}`),
`x_t = (A₁ + ξ₁t)/B`, `y_t = (A₂ + ξ₂t)/B`, `0 ≤ t < T`, and suppose the tuple is good:
`‖(h₁ξ₁ + h₂ξ₂)/B‖ ≥ Δ` for every `(h₁, h₂) ≠ 0` with `|h_i| ≤ H_cut`. Then
`|T⁻¹ Σ_t F₁(x_t)\overline{F₂(y_t)} - (∫F₁)(∫\overline{F₂})| ≤ 2/((H_cut+1)η_sm)
  + 2(|cs₁| + |cs₂|)(2η_sm + 8/(H_cut+1) + (1 + log H_cut)/(TΔ)) + (2H_cut+1)/(2TΔ)`.
This removes the hypothesis `FejerSmoothing2D` from `D11Quadrants3.torus_2d_conditional`. -/
theorem torus_2d_good {F₁ F₂ : ℝ → ℂ} {cs₁ cs₂ : Finset ℝ} (hF₁ : StepFn F₁ cs₁)
    (hF₂ : StepFn F₂ cs₂) (T : ℕ) (hT : 1 ≤ T) (A₁ A₂ ξ₁ ξ₂ B : ℝ) (Hc : ℕ) (hHc : 1 ≤ Hc)
    (ηsm Δ : ℝ) (hη : 0 < ηsm) (hη2 : ηsm ≤ 1 / 2) (hΔ : 0 < Δ)
    (hgood : ∀ h ∈ (fbox Hc).erase (0, 0), Δ ≤ dist0 ((h.1 * ξ₁ + h.2 * ξ₂) / B)) :
    ‖(1 / (T : ℂ)) * ∑ t ∈ Ico (0 : ℤ) T,
        F₁ ((A₁ + ξ₁ * t) / B) * conj (F₂ ((A₂ + ξ₂ * t) / B)) -
        (∫ u in (0 : ℝ)..1, F₁ u) * ∫ u in (0 : ℝ)..1, conj (F₂ u)‖ ≤
      2 / ((Hc + 1) * ηsm) +
        2 * ((cs₁.card + cs₂.card) * (2 * ηsm + 8 / (Hc + 1) + (1 + Real.log Hc) / (T * Δ))) +
        (2 * Hc + 1) / (2 * T * Δ) := by
  have h := torus_2d_conditional T hT A₁ A₂ ξ₁ ξ₂ B (fun x y => F₁ x * conj (F₂ y))
    ((∫ u in (0 : ℝ)..1, F₁ u) * ∫ u in (0 : ℝ)..1, conj (F₂ u)) Hc hHc (2 * Hc + 1)
    (2 / ((Hc + 1) * ηsm)) ηsm Δ (by positivity) hη.le hΔ cs₁ cs₂
    (fejerSmoothing2D_holds hF₁ hF₂ Hc hη hη2) hgood
  simpa using h

open scoped Classical in
/-- **Lemma `lem:torus_2d`, eq:torus_2d in the paper's exponents.** Paper: D11 §5.2, eq:torus_2d.
Parameters: `Y = g^ρ` (`1 ≤ Y ≤ X^{0.02δ}`), `H_cut` with `Y² ≤ H_cut + 1` and `H_cut ≤ Y²` (the
paper: `H_cut = g^{2ρ}`), `η_sm = Y^{-1.5}` (the paper: `g^{-1.5ρ}`), jump counts
`|cs₁| + |cs₂| ≤ C·Y^{1.025}` (the paper: `≤ 2·2^{s+1}g^{ρ+ρ₁}` with `ρ₁ ≤ 0.025ρ + 0.025`, so
`C = 2^{s+2}g^{0.025}` works), `1 + log H_cut ≤ X^{0.0001δ}` (from `log X ≤ X^{10^{-4}δ}`), and
`TΔ ≥ X^{0.5δ}` (the paper: `T ≥ X^{10δ}`, l.159, and `Δ_eq = X^{-9.5δ}`). Then for a good tuple
`|avg - (∫F₁)(∫\overline{F₂})| ≤ 2Y^{-0.5} + 4C·Y^{-0.475} + 16C·Y^{-0.975} + 2C·X^{-0.4794δ}
  + 1.5·X^{-0.46δ}`,
which is the paper's `O_s(g^{-0.475ρ} + X^{-0.45δ})` (with `C = O_{g,s}(1)`). -/
theorem torus_2d_rpow {F₁ F₂ : ℝ → ℂ} {cs₁ cs₂ : Finset ℝ} (hF₁ : StepFn F₁ cs₁)
    (hF₂ : StepFn F₂ cs₂) (T : ℕ) (hT : 1 ≤ T) (A₁ A₂ ξ₁ ξ₂ B : ℝ) (Hc : ℕ) (hHc : 1 ≤ Hc)
    (ηsm Δ X δ Y C : ℝ) (hX : 1 ≤ X) (_hδ : 0 < δ) (hY : 1 ≤ Y) (hYX : Y ≤ X ^ (0.02 * δ))
    (hH1 : Y ^ (2 : ℝ) ≤ Hc + 1) (hH2 : (Hc : ℝ) ≤ Y ^ (2 : ℝ)) (hηdef : ηsm = Y ^ (-1.5 : ℝ))
    (hη2 : ηsm ≤ 1 / 2) (hC : 0 ≤ C) (hcs : ((cs₁.card : ℝ) + cs₂.card) ≤ C * Y ^ (1.025 : ℝ))
    (hlog : 1 + Real.log Hc ≤ X ^ (0.0001 * δ)) (hΔ : 0 < Δ) (hTΔ : X ^ (0.5 * δ) ≤ T * Δ)
    (hgood : ∀ h ∈ (fbox Hc).erase (0, 0), Δ ≤ dist0 ((h.1 * ξ₁ + h.2 * ξ₂) / B)) :
    ‖(1 / (T : ℂ)) * ∑ t ∈ Ico (0 : ℤ) T,
        F₁ ((A₁ + ξ₁ * t) / B) * conj (F₂ ((A₂ + ξ₂ * t) / B)) -
        (∫ u in (0 : ℝ)..1, F₁ u) * ∫ u in (0 : ℝ)..1, conj (F₂ u)‖ ≤
      2 * Y ^ (-0.5 : ℝ) + 4 * C * Y ^ (-0.475 : ℝ) + 16 * C * Y ^ (-0.975 : ℝ) +
        2 * C * X ^ (-0.4794 * δ) + 1.5 * X ^ (-0.46 * δ) := by
  have hYp : 0 < Y := by linarith
  have hXp : 0 < X := by linarith
  have hη : 0 < ηsm := by rw [hηdef]; exact Real.rpow_pos_of_pos hYp _
  have base := torus_2d_good hF₁ hF₂ T hT A₁ A₂ ξ₁ ξ₂ B Hc hHc ηsm Δ hη hη2 hΔ hgood
  refine le_trans base ?_
  set n : ℝ := (cs₁.card : ℝ) + cs₂.card
  have hn0 : 0 ≤ n := by positivity
  have hZ : 0 < (T : ℝ) * Δ := by have : (0 : ℝ) < T := by exact_mod_cast hT
                                  positivity
  have hXa : 0 < X ^ (0.5 * δ) := Real.rpow_pos_of_pos hXp _
  have hH0 : (0 : ℝ) < Hc + 1 := by positivity
  have rp : ∀ a b : ℝ, Y ^ a * Y ^ b = Y ^ (a + b) := fun a b => (Real.rpow_add hYp a b).symm
  have xp : ∀ a b : ℝ, X ^ a * X ^ b = X ^ (a + b) := fun a b => (Real.rpow_add hXp a b).symm
  -- term 1
  have t1 : 2 / ((Hc + 1) * ηsm) ≤ 2 * Y ^ (-0.5 : ℝ) := by
    have hlow : Y ^ (0.5 : ℝ) ≤ (Hc + 1) * ηsm := by
      rw [hηdef]
      calc Y ^ (0.5 : ℝ) = Y ^ (2 : ℝ) * Y ^ (-1.5 : ℝ) := by rw [rp]; norm_num
        _ ≤ (Hc + 1) * Y ^ (-1.5 : ℝ) := by gcongr
    rw [Real.rpow_neg hYp.le, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hYp _) hlow
  -- term 2a
  have t2a : 2 * (n * (2 * ηsm)) ≤ 4 * C * Y ^ (-0.475 : ℝ) := by
    calc 2 * (n * (2 * ηsm)) = 4 * n * ηsm := by ring
      _ ≤ 4 * (C * Y ^ (1.025 : ℝ)) * Y ^ (-1.5 : ℝ) := by rw [hηdef]; gcongr
      _ = 4 * C * (Y ^ (1.025 : ℝ) * Y ^ (-1.5 : ℝ)) := by ring
      _ = 4 * C * Y ^ (-0.475 : ℝ) := by rw [rp]; norm_num
  -- term 2b
  have t2b : 2 * (n * (8 / (Hc + 1))) ≤ 16 * C * Y ^ (-0.975 : ℝ) := by
    have hY2 : 0 < Y ^ (2 : ℝ) := Real.rpow_pos_of_pos hYp _
    calc 2 * (n * (8 / (Hc + 1))) = 16 * n / (Hc + 1) := by ring
      _ ≤ 16 * (C * Y ^ (1.025 : ℝ)) / Y ^ (2 : ℝ) := by
          apply div_le_div₀ (by positivity) (by gcongr) hY2 hH1
      _ = 16 * C * Y ^ (-0.975 : ℝ) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hYp.le, mul_assoc 16 C, mul_assoc, mul_assoc, rp]
          norm_num
  -- term 2c
  have t2c : 2 * (n * ((1 + Real.log Hc) / (T * Δ))) ≤ 2 * C * X ^ (-0.4794 * δ) := by
    have hY1 : Y ^ (1.025 : ℝ) ≤ X ^ (0.0205 * δ) := by
      calc Y ^ (1.025 : ℝ) ≤ (X ^ (0.02 * δ)) ^ (1.025 : ℝ) := by gcongr
        _ = X ^ (0.0205 * δ) := by rw [← Real.rpow_mul hXp.le]; ring_nf
    have hl0 : 0 ≤ 1 + Real.log Hc := by
      have : (0 : ℝ) ≤ Real.log Hc := Real.log_nonneg (by exact_mod_cast hHc)
      linarith
    calc 2 * (n * ((1 + Real.log Hc) / (T * Δ))) = 2 * (n * (1 + Real.log Hc)) / (T * Δ) := by ring
      _ ≤ 2 * (C * X ^ (0.0205 * δ) * X ^ (0.0001 * δ)) / X ^ (0.5 * δ) := by
          apply div_le_div₀ (by positivity) _ hXa hTΔ
          gcongr
          exact le_trans hcs (by gcongr)
      _ = 2 * C * X ^ (-0.4794 * δ) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hXp.le, mul_assoc C, xp, mul_assoc, mul_assoc,
            mul_assoc, xp]
          ring_nf
  -- term 3
  have t3 : (2 * Hc + 1) / (2 * T * Δ) ≤ 1.5 * X ^ (-0.46 * δ) := by
    have hY2 : Y ^ (2 : ℝ) ≤ X ^ (0.04 * δ) := by
      calc Y ^ (2 : ℝ) ≤ (X ^ (0.02 * δ)) ^ (2 : ℝ) := by gcongr
        _ = X ^ (0.04 * δ) := by rw [← Real.rpow_mul hXp.le]; ring_nf
    have hY21 : 1 ≤ Y ^ (2 : ℝ) := Real.one_le_rpow hY (by norm_num)
    calc (2 * Hc + 1) / (2 * T * Δ) = (2 * Hc + 1) / 2 / (T * Δ) := by ring
      _ ≤ (3 * X ^ (0.04 * δ)) / 2 / X ^ (0.5 * δ) := by
          apply div_le_div₀ (by positivity) _ hXa hTΔ
          linarith
      _ = 1.5 * X ^ (-0.46 * δ) := by
          rw [div_div, div_eq_mul_inv, mul_inv, ← Real.rpow_neg hXp.le]
          rw [show 3 * X ^ (0.04 * δ) * (2⁻¹ * X ^ (-(0.5 * δ))) =
            1.5 * (X ^ (0.04 * δ) * X ^ (-(0.5 * δ))) by ring, xp]
          ring_nf
  have expand : 2 * (n * (2 * ηsm + 8 / (Hc + 1) + (1 + Real.log Hc) / (T * Δ))) =
      2 * (n * (2 * ηsm)) + 2 * (n * (8 / (Hc + 1))) +
        2 * (n * ((1 + Real.log Hc) / (T * Δ))) := by ring
  rw [expand]
  linarith

/-! ### The bad tuples of `lem:torus_2d` -/

open scoped Classical in
/-- The monotone step count `D11.card_nearInt_le` for a step `θ` of either sign. -/
lemma card_nearInt_signed (S : Finset ℤ) (ℓ θ w x₀ : ℝ) (hθ : θ ≠ 0) (hw : 0 ≤ w) (hℓ : 0 ≤ ℓ)
    (hS : ∀ x ∈ S, ∀ y ∈ S, ((x - y : ℤ) : ℝ) ≤ ℓ) :
    ((S.filter (fun t : ℤ => nearInt w (x₀ + t * θ))).card : ℝ) ≤
      (ℓ * |θ| + 2 * w + 1) * (2 * w / |θ| + 1) := by
  rcases lt_or_gt_of_ne hθ with h | h
  · have hneg : S.filter (fun t : ℤ => nearInt w (x₀ + t * θ)) =
        S.filter (fun t : ℤ => nearInt w (-x₀ + t * (-θ))) := by
      apply filter_congr; intro t _
      constructor
      · rintro ⟨n, hn⟩
        exact ⟨-n, by
          rw [show -x₀ + t * -θ - ((-n : ℤ) : ℝ) = -(x₀ + t * θ - n) by push_cast; ring, abs_neg]
          exact hn⟩
      · rintro ⟨n, hn⟩
        exact ⟨-n, by
          rw [show x₀ + t * θ - ((-n : ℤ) : ℝ) = -(-x₀ + t * (-θ) - n) by push_cast; ring, abs_neg]
          exact hn⟩
    rw [hneg, abs_of_neg h]
    exact card_nearInt_le S ℓ (-θ) w (-x₀) (by linarith) hw hℓ hS
  · rw [abs_of_pos h]; exact card_nearInt_le S ℓ θ w x₀ h hw hℓ hS

lemma nearInt_of_dist0_lt {y Δ : ℝ} (h : dist0 y < Δ) : nearInt Δ y :=
  ⟨round y, by unfold dist0 at h; linarith⟩

open scoped Classical in
/-- **`lem:torus_2d`, bad tuples, case `h₁ + h₂ ≠ 0`** (l.~426). With `ξ₁ = qk₁`, `ξ₂ = q(k₁ + r)`
and `(q, r, h₁, h₂)` fixed, the `k₁` in a set `S` of diameter `≤ ℓ` with
`‖(h₁ξ₁ + h₂ξ₂)/B‖ < Δ` number at most `(ℓ|θ₁| + 2Δ + 1)(2Δ/|θ₁| + 1)`, `θ₁ = q(h₁ + h₂)/B`
(the paper's monotone step count: `≤ ℓ|θ₁| + 1` integer crossings, each capturing
`≤ 2Δ/|θ₁| + 1` values). -/
theorem torus_bad_case_sum (S : Finset ℤ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (hS : ∀ x ∈ S, ∀ y ∈ S, ((x - y : ℤ) : ℝ) ≤ ℓ) (q r B Δ : ℝ) (hB : B ≠ 0) (hq : q ≠ 0)
    (hΔ : 0 ≤ Δ) (h₁ h₂ : ℤ) (hh : h₁ + h₂ ≠ 0) :
    ((S.filter fun k₁ : ℤ => dist0 ((h₁ * (q * k₁) + h₂ * (q * (k₁ + r))) / B) < Δ).card : ℝ) ≤
      (ℓ * |q * (h₁ + h₂) / B| + 2 * Δ + 1) * (2 * Δ / |q * (h₁ + h₂) / B| + 1) := by
  have hθ : q * (h₁ + h₂) / B ≠ 0 := by
    have : ((h₁ : ℝ) + h₂) ≠ 0 := by exact_mod_cast hh
    exact div_ne_zero (mul_ne_zero hq this) hB
  refine le_trans ?_ (card_nearInt_signed S ℓ _ Δ (q * h₂ * r / B) hθ hΔ hℓ hS)
  refine Nat.cast_le.mpr (card_le_card fun k₁ hk₁ => ?_)
  rw [mem_filter] at hk₁ ⊢
  refine ⟨hk₁.1, ?_⟩
  have := nearInt_of_dist0_lt hk₁.2
  rwa [show (h₁ * (q * k₁) + h₂ * (q * (k₁ + r))) / B = q * h₂ * r / B + k₁ * (q * (h₁ + h₂) / B) by
    field_simp; ring] at this

open scoped Classical in
/-- **`lem:torus_2d`, bad tuples, case `h₁ + h₂ = 0`** (l.~427). With `k₁ = k₂ + d₁g₀ℓ'`
and `(q, k₂, h₁)` fixed, `(h₁ξ₁ - h₁ξ₂)/B = θ_step ℓ'` with `θ_step = h₁q d₁g₀/B`, and the `ℓ'` in a
set `L` of diameter `≤ ℓ` with `‖θ_step ℓ'‖ < Δ` number at most
`(ℓ|θ_step| + 2Δ + 1)(2Δ/|θ_step| + 1)`. -/
theorem torus_bad_case_zero (L : Finset ℤ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (hL : ∀ x ∈ L, ∀ y ∈ L, ((x - y : ℤ) : ℝ) ≤ ℓ) (q k₂ dg B Δ : ℝ) (hB : B ≠ 0) (hq : q ≠ 0)
    (hdg : dg ≠ 0) (hΔ : 0 ≤ Δ) (h₁ : ℤ) (hh : h₁ ≠ 0) :
    ((L.filter fun l : ℤ =>
        dist0 ((h₁ * (q * (k₂ + dg * l)) + (-h₁) * (q * k₂)) / B) < Δ).card : ℝ) ≤
      (ℓ * |h₁ * q * dg / B| + 2 * Δ + 1) * (2 * Δ / |h₁ * q * dg / B| + 1) := by
  have hθ : (h₁ : ℝ) * q * dg / B ≠ 0 := by
    have : (h₁ : ℝ) ≠ 0 := by exact_mod_cast hh
    exact div_ne_zero (mul_ne_zero (mul_ne_zero this hq) hdg) hB
  refine le_trans ?_ (card_nearInt_signed L ℓ _ Δ 0 hθ hΔ hℓ hL)
  refine Nat.cast_le.mpr (card_le_card fun l hl => ?_)
  rw [mem_filter] at hl ⊢
  refine ⟨hl.1, ?_⟩
  have := nearInt_of_dist0_lt hl.2
  rwa [show (h₁ * (q * (k₂ + dg * l)) + -(h₁ : ℝ) * (q * k₂)) / B = 0 + l * (h₁ * q * dg / B) by
    field_simp; ring] at this

lemma card_fbox (H : ℕ) : ((fbox H).card : ℝ) = (2 * H + 1) ^ 2 := by
  unfold fbox; rw [card_product]; push_cast; rw [card_Icc_int]; ring

open scoped Classical in
/-- **`lem:torus_2d`, the union over frequencies** ("summing over `≤ 9g^{4ρ}` pairs"): if for each
`(h₁, h₂) ≠ 0` in the box at most `ε|𝒯|` tuples are bad for `(h₁, h₂)`, then the tuples that are
not good (in the sense of `torus_2d_good`) number at most `((2H_cut+1)² - 1) ε |𝒯|`. -/
theorem torus_bad_union {α : Type*} (𝒯 : Finset α) (Hc : ℕ) (ξ₁ ξ₂ : α → ℝ) (B Δ ε : ℝ)
    (hE : ∀ h ∈ (fbox Hc).erase (0, 0),
      ((𝒯.filter fun τ => dist0 ((h.1 * ξ₁ τ + h.2 * ξ₂ τ) / B) < Δ).card : ℝ) ≤ ε * 𝒯.card) :
    ((𝒯.filter fun τ => ¬ ∀ h ∈ (fbox Hc).erase (0, 0),
        Δ ≤ dist0 ((h.1 * ξ₁ τ + h.2 * ξ₂ τ) / B)).card : ℝ) ≤
      ((2 * Hc + 1) ^ 2 - 1) * ε * 𝒯.card := by
  have hsub : (𝒯.filter fun τ => ¬ ∀ h ∈ (fbox Hc).erase (0, 0),
      Δ ≤ dist0 ((h.1 * ξ₁ τ + h.2 * ξ₂ τ) / B)) ⊆
      ((fbox Hc).erase (0, 0)).biUnion
        (fun h => 𝒯.filter fun τ => dist0 ((h.1 * ξ₁ τ + h.2 * ξ₂ τ) / B) < Δ) := by
    intro τ hτ
    rw [mem_filter] at hτ
    push Not at hτ
    obtain ⟨h, hh, hlt⟩ := hτ.2
    exact mem_biUnion.mpr ⟨h, hh, mem_filter.mpr ⟨hτ.1, hlt⟩⟩
  refine le_trans (by exact_mod_cast card_le_card hsub) (le_trans (E_all_union _ 𝒯 _ ε hE) ?_)
  have hc : (((fbox Hc).erase (0, 0)).card : ℝ) = (2 * Hc + 1) ^ 2 - 1 := by
    rw [card_erase_of_mem (by simp [fbox]), Nat.cast_sub (card_pos.mpr ⟨(0, 0), by simp [fbox]⟩),
      card_fbox]; push_cast; ring
  rw [hc]

open scoped Classical in
/-- **Lemma `lem:torus_2d` in full** (Paper: D11 §5.2, Lemma `lem:torus_2d`): a set of tuples
`𝒯` with offsets `A_i(τ)` and frequencies `ξ_i(τ)`; if for each frequency `(h₁, h₂) ≠ 0` in the box
at most `ε|𝒯|` tuples are bad (the two monotone step counts `torus_bad_case_sum`,
`torus_bad_case_zero`), then outside a set of at most `((2H_cut+1)² - 1)ε|𝒯|` tuples, eq:torus_2d
(in the form of `torus_2d_good`) holds for every pair of step functions `F₁`, `F₂` — so uniformly in
`(r₀, …, r_s)`, since the bad set does not depend on `F₁`, `F₂`. -/
theorem torus_2d_full {α : Type*} (𝒯 : Finset α) (T : ℕ) (hT : 1 ≤ T) (A₁ A₂ ξ₁ ξ₂ : α → ℝ)
    (B : ℝ) (Hc : ℕ) (hHc : 1 ≤ Hc) (ηsm Δ ε : ℝ) (hη : 0 < ηsm) (hη2 : ηsm ≤ 1 / 2)
    (hΔ : 0 < Δ)
    (hE : ∀ h ∈ (fbox Hc).erase (0, 0),
      ((𝒯.filter fun τ => dist0 ((h.1 * ξ₁ τ + h.2 * ξ₂ τ) / B) < Δ).card : ℝ) ≤ ε * 𝒯.card) :
    ∃ Bad ⊆ 𝒯, (Bad.card : ℝ) ≤ ((2 * Hc + 1) ^ 2 - 1) * ε * 𝒯.card ∧
      ∀ τ ∈ 𝒯, τ ∉ Bad → ∀ (F₁ F₂ : ℝ → ℂ) (cs₁ cs₂ : Finset ℝ), StepFn F₁ cs₁ → StepFn F₂ cs₂ →
        ‖(1 / (T : ℂ)) * ∑ t ∈ Ico (0 : ℤ) T,
            F₁ ((A₁ τ + ξ₁ τ * t) / B) * conj (F₂ ((A₂ τ + ξ₂ τ * t) / B)) -
            (∫ u in (0 : ℝ)..1, F₁ u) * ∫ u in (0 : ℝ)..1, conj (F₂ u)‖ ≤
          2 / ((Hc + 1) * ηsm) +
            2 * ((cs₁.card + cs₂.card) * (2 * ηsm + 8 / (Hc + 1) + (1 + Real.log Hc) / (T * Δ))) +
            (2 * Hc + 1) / (2 * T * Δ) := by
  refine ⟨𝒯.filter fun τ => ¬ ∀ h ∈ (fbox Hc).erase (0, 0),
      Δ ≤ dist0 ((h.1 * ξ₁ τ + h.2 * ξ₂ τ) / B), filter_subset _ _,
    torus_bad_union 𝒯 Hc ξ₁ ξ₂ B Δ ε hE, fun τ hτ hnot F₁ F₂ cs₁ cs₂ hF₁ hF₂ => ?_⟩
  have hgood : ∀ h ∈ (fbox Hc).erase (0, 0), Δ ≤ dist0 ((h.1 * ξ₁ τ + h.2 * ξ₂ τ) / B) := by
    by_contra hc; exact hnot (mem_filter.mpr ⟨hτ, hc⟩)
  exact torus_2d_good hF₁ hF₂ T hT (A₁ τ) (A₂ τ) (ξ₁ τ) (ξ₂ τ) B Hc hHc ηsm Δ hη hη2 hΔ hgood

/-! ## Part 6. Proposition `prop:k2_universal`, eq:E_all: the regimes assembled -/

/-- The exceptional set `ℰ_A^{AC}(M₁') = {(d₁, d̃₂, d̃₂') ∈ 𝒟 : ‖A d₁² d̃₂ d̃₂'/M₁'‖ ≤ Δ}` of
Quadrants A and C (the shape of `D11Quadrants.R1_empty`). -/
noncomputable def EAC (𝒟 : Finset (ℤ × ℤ × ℤ)) (A M : ℤ) (Δ : ℝ) : Finset (ℤ × ℤ × ℤ) :=
  by classical exact 𝒟.filter (fun x => nearInt Δ (((A * x.1 ^ 2 * x.2.1 * x.2.2 : ℤ) : ℝ) / M))

/-- The exceptional set `ℰ_A^B(M₁') = {d ∈ 𝒟_B : ‖A d²/M₁'‖ ≤ Δ}` of Quadrant B. -/
noncomputable def EB (𝒟 : Finset ℤ) (A M : ℤ) (Δ : ℝ) : Finset ℤ :=
  by classical exact 𝒟.filter (fun d => nearInt Δ (((A * d ^ 2 : ℤ) : ℝ) / M))

lemma delta_lt_inv {X a : ℝ} (hX : 1 ≤ X) {M : ℤ} (hM : 2 ≤ M) (hMa : (M : ℝ) ≤ 1 / 2 * X ^ a) :
    X ^ (-a) < 1 / (M : ℝ) := by
  have hX0 : 0 < X := by linarith
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (show (0 : ℤ) < M by omega)
  have hxa : 0 < X ^ a := Real.rpow_pos_of_pos hX0 a
  rw [Real.rpow_neg hX0.le, lt_div_iff₀ hM0]
  calc (X ^ a)⁻¹ * M ≤ (X ^ a)⁻¹ * (1 / 2 * X ^ a) := by gcongr
    _ = 1 / 2 := by field_simp
    _ < 1 := by norm_num

/-- **Lemma `lem:quadA`: the four regimes cover `[2, ∞)`** (the paper's "Overlaps" paragraph).
With `D̃₂ ≥ X^{23.9995δ}` (Quadrant A) and `2 ≤ X^{40.999δ}`, every `M ≥ 2` lies in (R1)
`M ≤ X^{59δ}/2`, (R2) `[X^{18.001δ}, D₁'D̃₂²X^{-10δ}]`, (R3) `[D₁'D̃₂X^{13.001δ}, D₁'²D̃₂²X^{-5δ}]`
or (R4) `M ≥ D₁'²D̃₂²X^{-5δ}`. -/
theorem quadA_cover {X δ D₁ D₂ M : ℝ} (hX : 1 ≤ X) (hD₁ : 0 < D₁) (hD₂ : X ^ (23.9995 * δ) ≤ D₂)
    (h2 : 2 ≤ X ^ (40.999 * δ)) :
    M ≤ 1 / 2 * X ^ (59 * δ) ∨
      (X ^ (18.001 * δ) ≤ M ∧ M ≤ D₁ * D₂ ^ 2 * X ^ (-10 * δ)) ∨
      (D₁ * D₂ * X ^ (13.001 * δ) ≤ M ∧ M ≤ D₁ ^ 2 * D₂ ^ 2 * X ^ (-5 * δ)) ∨
      D₁ ^ 2 * D₂ ^ 2 * X ^ (-5 * δ) ≤ M := by
  have hX0 : 0 < X := by linarith
  have xp : ∀ a b : ℝ, X ^ a * X ^ b = X ^ (a + b) := fun a b => (Real.rpow_add hX0 a b).symm
  by_cases h1 : M ≤ 1 / 2 * X ^ (59 * δ)
  · exact Or.inl h1
  push Not at h1
  have hlo : X ^ (18.001 * δ) ≤ M := by
    have : X ^ (18.001 * δ) * 2 ≤ X ^ (59 * δ) := by
      calc X ^ (18.001 * δ) * 2 ≤ X ^ (18.001 * δ) * X ^ (40.999 * δ) := by gcongr
        _ = X ^ (59 * δ) := by rw [xp]; ring_nf
    linarith
  by_cases h2' : M ≤ D₁ * D₂ ^ 2 * X ^ (-10 * δ)
  · exact Or.inr (Or.inl ⟨hlo, h2'⟩)
  push Not at h2'
  have hD₂0 : 0 < D₂ := lt_of_lt_of_le (Real.rpow_pos_of_pos hX0 _) hD₂
  have h3lo : D₁ * D₂ * X ^ (13.001 * δ) ≤ M := by
    have hδ0 : 0 ≤ δ := by
      by_contra hneg; push Not at hneg
      have : X ^ (40.999 * δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX (by linarith)
      linarith
    have hk : X ^ (13.001 * δ) ≤ D₂ * X ^ (-10 * δ) := by
      calc X ^ (13.001 * δ) = X ^ (23.001 * δ) * X ^ (-10 * δ) := by rw [xp]; ring_nf
        _ ≤ X ^ (23.9995 * δ) * X ^ (-10 * δ) := by
            gcongr X ^ ?_ * _
            nlinarith
        _ ≤ D₂ * X ^ (-10 * δ) := by gcongr
    calc D₁ * D₂ * X ^ (13.001 * δ) ≤ D₁ * D₂ * (D₂ * X ^ (-10 * δ)) := by gcongr
      _ = D₁ * D₂ ^ 2 * X ^ (-10 * δ) := by ring
      _ ≤ M := h2'.le
  by_cases h3 : M ≤ D₁ ^ 2 * D₂ ^ 2 * X ^ (-5 * δ)
  · exact Or.inr (Or.inr (Or.inl ⟨h3lo, h3⟩))
  · push Not at h3; exact Or.inr (Or.inr (Or.inr h3.le))

/-- **Lemma `lem:quadB`: the three regimes cover `[2, ∞)`.** With `2 ≤ X^{17.999δ}`, every `M`
lies in (R1) `M ≤ X^{36δ}/2`, (R2) `[X^{18.001δ}, D²X^{-10δ}]` or (R3) `M ≥ D²X^{-10δ}`. -/
theorem quadB_cover {X δ D M : ℝ} (hX : 1 ≤ X) (h2 : 2 ≤ X ^ (17.999 * δ)) :
    M ≤ 1 / 2 * X ^ (36 * δ) ∨ (X ^ (18.001 * δ) ≤ M ∧ M ≤ D ^ 2 * X ^ (-10 * δ)) ∨
      D ^ 2 * X ^ (-10 * δ) ≤ M := by
  have hX0 : 0 < X := by linarith
  by_cases h1 : M ≤ 1 / 2 * X ^ (36 * δ)
  · exact Or.inl h1
  push Not at h1
  have hlo : X ^ (18.001 * δ) ≤ M := by
    have : X ^ (18.001 * δ) * 2 ≤ X ^ (36 * δ) := by
      calc X ^ (18.001 * δ) * 2 ≤ X ^ (18.001 * δ) * X ^ (17.999 * δ) := by gcongr
        _ = X ^ (36 * δ) := by rw [← Real.rpow_add hX0]; ring_nf
    linarith
  by_cases h2' : M ≤ D ^ 2 * X ^ (-10 * δ)
  · exact Or.inr (Or.inl ⟨hlo, h2'⟩)
  · push Not at h2'; exact Or.inr (Or.inr h2'.le)

/-- **Lemma `lem:quadC`: the three regimes cover `[2, ∞)`.** With `2g ≤ X^{49δ}`, every `M` lies in
(R1) `M ≤ X^{59δ}/2`, (R2) `[gX^{10δ}, D̃₂²X^{-5δ}]` or (R3) `M ≥ D̃₂²X^{-5δ}`. -/
theorem quadC_cover {X δ g D₂ M : ℝ} (hX : 1 ≤ X) (h2 : 2 * g ≤ X ^ (49 * δ)) :
    M ≤ 1 / 2 * X ^ (59 * δ) ∨ (g * X ^ (10 * δ) ≤ M ∧ M ≤ D₂ ^ 2 * X ^ (-5 * δ)) ∨
      D₂ ^ 2 * X ^ (-5 * δ) ≤ M := by
  have hX0 : 0 < X := by linarith
  by_cases h1 : M ≤ 1 / 2 * X ^ (59 * δ)
  · exact Or.inl h1
  push Not at h1
  have hlo : g * X ^ (10 * δ) ≤ M := by
    have : g * X ^ (10 * δ) * 2 ≤ X ^ (59 * δ) := by
      calc g * X ^ (10 * δ) * 2 = 2 * g * X ^ (10 * δ) := by ring
        _ ≤ X ^ (49 * δ) * X ^ (10 * δ) := by gcongr
        _ = X ^ (59 * δ) := by rw [← Real.rpow_add hX0]; ring_nf
    linarith
  by_cases h2' : M ≤ D₂ ^ 2 * X ^ (-5 * δ)
  · exact Or.inr (Or.inl ⟨hlo, h2'⟩)
  · push Not at h2'; exact Or.inr (Or.inr h2'.le)

/-- Admissibility of a modulus `M₁'` for Quadrants A and C: `M ≥ 2`, `gcd(A, M) = 1`, and every
coordinate of every tuple of `𝒟` coprime to `M` (true for `g`-smooth `M` and `gcd(d, g) = 1`). -/
def AdmAC (𝒟 : Finset (ℤ × ℤ × ℤ)) (A M : ℤ) : Prop :=
  2 ≤ M ∧ IsCoprime A M ∧ ∀ x ∈ 𝒟, IsCoprime x.1 M ∧ IsCoprime x.2.1 M ∧ IsCoprime x.2.2 M

/-- **Lemma `lem:quadA`, all regimes assembled.** Paper: D11 §3, Lemma `lem:quadA`. For an admissible
`M` (`AdmAC`) the exceptional set has `|ℰ_A^{AC}(M)| ≤ ε|𝒟|`, given the (R2), (R3), (R4) density
bounds on their ranges (hypotheses `hR2`–`hR4`; Lean-checked sources: `D11Quadrants3.quadA_R2_rpow`,
`D11Quadrants3.quadA_R3_count`, `D11Quadrants.quadA_R4_count`, see the report). (R1) is proved here
(`D11Quadrants.R1_empty`, `Δ_A = X^{-59δ} < 1/M` for `M ≤ X^{59δ}/2`), and the covering is
`quadA_cover`. -/
theorem quadA_assembled (𝒟 : Finset (ℤ × ℤ × ℤ)) (A M : ℤ) (hadm : AdmAC 𝒟 A M)
    {X δ D₁ D₂ ε : ℝ} (hX : 1 ≤ X) (hε : 0 ≤ ε) (hD₁ : 0 < D₁) (hD₂ : X ^ (23.9995 * δ) ≤ D₂)
    (h2 : 2 ≤ X ^ (40.999 * δ))
    (hR2 : X ^ (18.001 * δ) ≤ M → (M : ℝ) ≤ D₁ * D₂ ^ 2 * X ^ (-10 * δ) →
      ((EAC 𝒟 A M (X ^ (-59 * δ))).card : ℝ) ≤ ε * 𝒟.card)
    (hR3 : D₁ * D₂ * X ^ (13.001 * δ) ≤ M → (M : ℝ) ≤ D₁ ^ 2 * D₂ ^ 2 * X ^ (-5 * δ) →
      ((EAC 𝒟 A M (X ^ (-59 * δ))).card : ℝ) ≤ ε * 𝒟.card)
    (hR4 : D₁ ^ 2 * D₂ ^ 2 * X ^ (-5 * δ) ≤ M →
      ((EAC 𝒟 A M (X ^ (-59 * δ))).card : ℝ) ≤ ε * 𝒟.card) :
    ((EAC 𝒟 A M (X ^ (-59 * δ))).card : ℝ) ≤ ε * 𝒟.card := by
  obtain ⟨hM2, hA, h𝒟⟩ := hadm
  rcases quadA_cover (M := (M : ℝ)) hX hD₁ hD₂ h2 with h | h | h | h
  · have hlt := delta_lt_inv (a := 59 * δ) hX hM2 h
    rw [show -(59 * δ) = -59 * δ by ring] at hlt
    have he : EAC 𝒟 A M (X ^ (-59 * δ)) = ∅ := by
      unfold EAC; exact R1_empty 𝒟 A M hM2 hA h𝒟 _ hlt
    rw [he, card_empty, Nat.cast_zero]; positivity
  · exact hR2 h.1 h.2
  · exact hR3 h.1 h.2
  · exact hR4 h

/-- **Lemma `lem:quadC`, all regimes assembled.** Paper: D11 §3, Lemma `lem:quadC`. As
`quadA_assembled`, with ranges (R2) `[gX^{10δ}, D̃₂²X^{-5δ}]` (Lean-checked source:
`D11Quadrants3.quadC_R2_single_rpow` per `d₁`, or `D11Quadrants2.quadC_R2_rpow`) and (R3)
`M ≥ D̃₂²X^{-5δ}` (source: `D11Quadrants.quadA_R4_count`). -/
theorem quadC_assembled (𝒟 : Finset (ℤ × ℤ × ℤ)) (A M : ℤ) (hadm : AdmAC 𝒟 A M)
    {X δ g D₂ ε : ℝ} (hX : 1 ≤ X) (hε : 0 ≤ ε) (h2 : 2 * g ≤ X ^ (49 * δ))
    (hR2 : g * X ^ (10 * δ) ≤ M → (M : ℝ) ≤ D₂ ^ 2 * X ^ (-5 * δ) →
      ((EAC 𝒟 A M (X ^ (-59 * δ))).card : ℝ) ≤ ε * 𝒟.card)
    (hR3 : D₂ ^ 2 * X ^ (-5 * δ) ≤ M → ((EAC 𝒟 A M (X ^ (-59 * δ))).card : ℝ) ≤ ε * 𝒟.card) :
    ((EAC 𝒟 A M (X ^ (-59 * δ))).card : ℝ) ≤ ε * 𝒟.card := by
  obtain ⟨hM2, hA, h𝒟⟩ := hadm
  rcases quadC_cover (M := (M : ℝ)) (D₂ := D₂) hX h2 with h | h | h
  · have hlt := delta_lt_inv (a := 59 * δ) hX hM2 h
    rw [show -(59 * δ) = -59 * δ by ring] at hlt
    have he : EAC 𝒟 A M (X ^ (-59 * δ)) = ∅ := by
      unfold EAC; exact R1_empty 𝒟 A M hM2 hA h𝒟 _ hlt
    rw [he, card_empty, Nat.cast_zero]; positivity
  · exact hR2 h.1 h.2
  · exact hR3 h

open scoped Classical in
/-- **Lemma `lem:quadB`, all regimes assembled.** Paper: D11 §3, Lemma `lem:quadB`. (R1) is
`D11Quadrants.R1_empty_B`; (R2) source `D11Quadrants2.quadB_R2_rpow`, (R3) source
`D11Quadrants.quadB_R3_count`; covering `quadB_cover`. -/
theorem quadB_assembled (𝒟 : Finset ℤ) (A M : ℤ) (hM2 : 2 ≤ M) (hA : IsCoprime A M)
    (h𝒟 : ∀ d ∈ 𝒟, IsCoprime d M) {X δ D ε : ℝ} (hX : 1 ≤ X) (hε : 0 ≤ ε)
    (h2 : 2 ≤ X ^ (17.999 * δ))
    (hR2 : X ^ (18.001 * δ) ≤ M → (M : ℝ) ≤ D ^ 2 * X ^ (-10 * δ) →
      ((EB 𝒟 A M (X ^ (-36 * δ))).card : ℝ) ≤ ε * 𝒟.card)
    (hR3 : D ^ 2 * X ^ (-10 * δ) ≤ M → ((EB 𝒟 A M (X ^ (-36 * δ))).card : ℝ) ≤ ε * 𝒟.card) :
    ((EB 𝒟 A M (X ^ (-36 * δ))).card : ℝ) ≤ ε * 𝒟.card := by
  rcases quadB_cover (M := (M : ℝ)) (D := D) hX h2 with h | h | h
  · have hlt := delta_lt_inv (a := 36 * δ) hX hM2 h
    rw [show -(36 * δ) = -36 * δ by ring] at hlt
    have he : EB 𝒟 A M (X ^ (-36 * δ)) = ∅ := by
      unfold EB; rw [filter_eq_empty_iff]; exact R1_empty_B 𝒟 A M hM2 hA h𝒟 _ hlt
    rw [he, card_empty, Nat.cast_zero]; positivity
  · exact hR2 h.1 h.2
  · exact hR3 h

/-- **eq:E_all for Quadrant A** (Paper: D11 §3, Proposition `prop:k2_universal`, eq:E_all). Over an
index set `I` of choices `(j, S, m', h')`, each giving a multiplier `A_i` and an admissible modulus
`M_i`, with `|I| ≤ X^{3δ + c₁}` (the paper: `L^{ω(g)}X^{3.00δ}`) and the regime densities
`X^{-5δ + c₂}` (the paper: `X^{-5δ}(log X)³`), `c₁ + c₂ ≤ 0.009δ`:
`|ℰ_all| ≤ X^{-1.99δ}|𝒟|`. -/
theorem E_all_quadA {ι : Type*} (I : Finset ι) (𝒟 : Finset (ℤ × ℤ × ℤ)) (Aof Mof : ι → ℤ)
    (hadm : ∀ i ∈ I, AdmAC 𝒟 (Aof i) (Mof i)) {X δ D₁ D₂ c₁ c₂ : ℝ} (hX : 1 ≤ X) (hδ : 0 < δ)
    (hc : c₁ + c₂ ≤ 0.009 * δ) (hI : (I.card : ℝ) ≤ X ^ (3 * δ + c₁)) (hD₁ : 0 < D₁)
    (hD₂ : X ^ (23.9995 * δ) ≤ D₂) (h2 : 2 ≤ X ^ (40.999 * δ))
    (hR2 : ∀ i ∈ I, X ^ (18.001 * δ) ≤ Mof i → (Mof i : ℝ) ≤ D₁ * D₂ ^ 2 * X ^ (-10 * δ) →
      ((EAC 𝒟 (Aof i) (Mof i) (X ^ (-59 * δ))).card : ℝ) ≤ X ^ (-5 * δ + c₂) * 𝒟.card)
    (hR3 : ∀ i ∈ I, D₁ * D₂ * X ^ (13.001 * δ) ≤ Mof i →
      (Mof i : ℝ) ≤ D₁ ^ 2 * D₂ ^ 2 * X ^ (-5 * δ) →
      ((EAC 𝒟 (Aof i) (Mof i) (X ^ (-59 * δ))).card : ℝ) ≤ X ^ (-5 * δ + c₂) * 𝒟.card)
    (hR4 : ∀ i ∈ I, D₁ ^ 2 * D₂ ^ 2 * X ^ (-5 * δ) ≤ Mof i →
      ((EAC 𝒟 (Aof i) (Mof i) (X ^ (-59 * δ))).card : ℝ) ≤ X ^ (-5 * δ + c₂) * 𝒟.card) :
    ((I.biUnion fun i => EAC 𝒟 (Aof i) (Mof i) (X ^ (-59 * δ))).card : ℝ) ≤
      X ^ (-1.99 * δ) * 𝒟.card := by
  classical
  have hX0 : 0 < X := by linarith
  exact E_all_union_rpow I 𝒟 _ hX hδ hc hI fun i hi =>
    quadA_assembled 𝒟 (Aof i) (Mof i) (hadm i hi) hX (Real.rpow_nonneg hX0.le _) hD₁ hD₂ h2
      (hR2 i hi) (hR3 i hi) (hR4 i hi)

/-! ### Quadrant B wired to the Lean-checked regime bounds -/

/-- The set `𝒟_B = {d ∈ [D, 2D) : gcd(d, g) = 1}` of Quadrant B. -/
def DB (g D : ℕ) : Finset ℤ := (Ico (D : ℤ) (D + D)).filter fun d => Int.gcd d g = 1

open scoped Classical in
/-- **Lemma `lem:quadB`, every regime, wired** (Paper: D11 §3, Lemma `lem:quadB`, (R1)–(R3)). For
`𝒟_B = {d ∈ [D, 2D) : gcd(d, g) = 1}` with `D ≥ X^{24δ}` (Quadrant B), `1 ≤ A ≤ X^{3.001δ}`,
`gcd(A, M) = 1`, `2 ≤ M ≤ X^{3δ}D²` (the paper: `M₁' ≤ g^{3W}(D₁^{new})²`, `g^{3W} ≤ X^{3δ}`),
`H = H_ℰ` with `H ≤ X^{5δ} ≤ H + 1`, the bad set has density `≤ X^{-5δ + c₂}`. The three regimes
are discharged by `D11Quadrants.R1_empty_B`, `D11Quadrants2.quadB_R2_coprime` and
`D11Quadrants.quadB_R3_count`, the covering by `quadB_cover`. Hypotheses that are not in the
lemma's statement: `hDcop` (each `d ∈ 𝒟_B` coprime to `M`; true for `g`-smooth `M`), `hκ`
(`D ≤ κ|𝒟_B|`, the density of integers coprime to `g`), and the large-`X` conditions `hXg`, `h2`,
`hlog` (`(log X)^{O(1)} ≤ X^{c₂}`), `hbig`. -/
theorem quadB_density (g : ℕ) (hg : 1 ≤ g) (A : ℤ) (hA1 : 1 ≤ A) (D M H : ℕ) (hD : 1 ≤ D)
    (hM2 : 2 ≤ M) (hH : 1 ≤ H) (hcop : IsCoprime A (M : ℤ))
    (hDcop : ∀ d ∈ DB g D, IsCoprime d (M : ℤ)) {X δ κ c₂ : ℝ} (hX : 1 ≤ X) (hδ : 0 < δ)
    (hAX : (A : ℝ) ≤ X ^ (3.001 * δ)) (hDX : X ^ (24 * δ) ≤ D)
    (hMtop : (M : ℝ) ≤ X ^ (3 * δ) * D ^ 2) (hHQ : (H : ℝ) ≤ X ^ (5 * δ))
    (hQH : X ^ (5 * δ) ≤ H + 1) (hXg : 4 * (g : ℝ) ^ 2 ≤ X ^ (3.001 * δ))
    (h2 : 2 ≤ X ^ (17.999 * δ)) (hκ : (D : ℝ) ≤ κ * (DB g D).card) (hc₂ : 0 ≤ c₂)
    (hlog : 10 + 4 * κ * g.divisors.card * Real.sqrt (2 + Real.log (X ^ (3 * δ) * D ^ 2)) *
      (1 + Real.log H) ≤ X ^ c₂)
    (hbig : 10 * κ ≤ X ^ (5.999 * δ)) :
    ((EB (DB g D) A M (X ^ (-36 * δ))).card : ℝ) ≤ X ^ (-5 * δ + c₂) * (DB g D).card := by
  have hX0 : 0 < X := by linarith
  have xp : ∀ a b : ℝ, X ^ a * X ^ b = X ^ (a + b) := fun a b => (Real.rpow_add hX0 a b).symm
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM2
  have hAr : (1 : ℝ) ≤ A := by exact_mod_cast hA1
  have hM2' : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM2
  set 𝒟 := DB g D with h𝒟
  set n : ℝ := (𝒟.card : ℝ)
  have hn0 : 0 ≤ n := by positivity
  have hκ0 : 0 ≤ κ := by
    by_contra hneg; push Not at hneg
    have : κ * n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg.le hn0
    linarith
  have hXc : 1 ≤ X ^ c₂ := Real.one_le_rpow hX hc₂
  have hsplit : X ^ (-5 * δ + c₂) = X ^ (-5 * δ) * X ^ c₂ := (xp _ _).symm
  have hEB : EB 𝒟 A M (X ^ (-36 * δ)) = 𝒟.filter fun d =>
      nearInt (X ^ (-36 * δ)) (((A * d ^ 2 : ℤ) : ℝ) / (M : ℝ)) := by
    unfold EB; simp only [Int.cast_natCast]
  rcases quadB_cover (M := (M : ℝ)) (D := (D : ℝ)) hX h2 with h | h | h
  · -- (R1)
    have hlt := delta_lt_inv (a := 36 * δ) hX hM2' (by exact_mod_cast h)
    rw [show -(36 * δ) = -36 * δ by ring] at hlt
    have he : EB 𝒟 A M (X ^ (-36 * δ)) = ∅ := by
      unfold EB; rw [filter_eq_empty_iff]; exact R1_empty_B 𝒟 A M hM2' hcop hDcop _ hlt
    rw [he, card_empty, Nat.cast_zero]; positivity
  · -- (R2)
    obtain ⟨hlo, hhi⟩ := h
    set Q := X ^ (5 * δ) with hQ
    have hQ1 : 1 ≤ Q := Real.one_le_rpow hX (by linarith)
    have hQ0 : 0 < Q := by linarith
    have hQ3 : 4 * (g : ℝ) ^ 2 * Q ^ 3 ≤ X ^ (18.001 * δ) := by
      rw [hQ, rpow_pow_nat hX0]
      calc 4 * (g : ℝ) ^ 2 * X ^ (5 * δ * ((3 : ℕ) : ℝ)) ≤
            X ^ (3.001 * δ) * X ^ (5 * δ * ((3 : ℕ) : ℝ)) := by gcongr
        _ = X ^ (18.001 * δ) := by rw [xp]; push_cast; ring_nf
    have hQM : 4 * (g : ℝ) ^ 2 * Q ^ 3 ≤ M := le_trans hQ3 hlo
    have hQN : 4 * (g : ℝ) ^ 2 * Q ^ 3 ≤ D := by
      refine le_trans hQ3 (le_trans ?_ hDX)
      exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
    have hMN : (M : ℝ) * Q ^ 2 ≤ (D : ℝ) ^ 2 := by
      calc (M : ℝ) * Q ^ 2 ≤ D ^ 2 * X ^ (-10 * δ) * Q ^ 2 := by gcongr
        _ = D ^ 2 * (X ^ (-10 * δ) * X ^ (10 * δ)) := by
            rw [hQ, rpow_pow_nat hX0]; push_cast; ring_nf
        _ = D ^ 2 := by rw [xp]; norm_num
    have key := quadB_R2_coprime g hg A D M D H (by omega) hD hH hcop (X ^ (-36 * δ)) Q
      (by positivity) hQ1 hHQ hQM hQN hMN
    have hΔ : X ^ (-36 * δ) ≤ 1 / Q := by
      rw [hQ, one_div, ← Real.rpow_neg hX0.le]
      exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
    have hft := first_terms_le H hQ0 hΔ hQH
    have hlogM : Real.sqrt (2 + Real.log M) ≤ Real.sqrt (2 + Real.log (X ^ (3 * δ) * D ^ 2)) := by
      gcongr
    have hlH : 0 ≤ 1 + Real.log H := by
      have : (0 : ℝ) ≤ Real.log H := Real.log_nonneg (by exact_mod_cast hH)
      linarith
    rw [hEB]
    have hcast : (((D : ℤ) : ℝ)) = (D : ℝ) := Int.cast_natCast D
    change ((((Ico (D : ℤ) (D + D)).filter fun d => Int.gcd d g = 1).filter fun d =>
        nearInt (X ^ (-36 * δ)) (((A * d ^ 2 : ℤ) : ℝ) / (M : ℝ))).card : ℝ) ≤ _
    refine le_trans key ?_
    change n * (2 * X ^ (-36 * δ) + 8 / (H + 1)) +
      D * (4 * g.divisors.card * Real.sqrt (2 + Real.log M) * (1 + Real.log H) / Q) ≤ _
    set L := Real.sqrt (2 + Real.log (X ^ (3 * δ) * D ^ 2))
    have hτ : (0 : ℝ) ≤ g.divisors.card := by positivity
    calc n * (2 * X ^ (-36 * δ) + 8 / (H + 1)) +
          D * (4 * g.divisors.card * Real.sqrt (2 + Real.log M) * (1 + Real.log H) / Q)
        ≤ n * (10 / Q) + κ * n * (4 * g.divisors.card * L * (1 + Real.log H) / Q) := by
          gcongr
      _ = n * (1 / Q) * (10 + 4 * κ * g.divisors.card * L * (1 + Real.log H)) := by ring
      _ ≤ n * (1 / Q) * X ^ c₂ := by gcongr
      _ = X ^ (-5 * δ + c₂) * n := by
          rw [hsplit, hQ, one_div, ← Real.rpow_neg hX0.le]; ring_nf
  · -- (R3)
    have hX1 : 1 < X := by
      by_contra hneg; push Not at hneg
      have hX1 : X = 1 := le_antisymm hneg hX
      rw [hX1, Real.one_rpow] at h2; linarith
    have hDp : (0 : ℝ) < D := by linarith
    have hS : ∀ d ∈ 𝒟, (D : ℝ) ≤ d ∧ (d : ℝ) ≤ 2 * D := by
      intro d hd
      simp only [h𝒟, DB, mem_filter, mem_Ico] at hd
      constructor
      · exact_mod_cast hd.1.1
      · have : (d : ℝ) < (D : ℝ) + D := by exact_mod_cast hd.1.2
        linarith
    have h33 : X ^ (-36 * δ) * M ≤ X ^ (-33 * δ) * D ^ 2 := by
      calc X ^ (-36 * δ) * M ≤ X ^ (-36 * δ) * (X ^ (3 * δ) * D ^ 2) := by gcongr
        _ = X ^ (-33 * δ) * D ^ 2 := by rw [← mul_assoc, xp]; ring_nf
    have hlt1 : X ^ (-33 * δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hX1 (by linarith)
    have hn0' : X ^ (-36 * δ) * M < A * D ^ 2 := by
      calc X ^ (-36 * δ) * M ≤ X ^ (-33 * δ) * D ^ 2 := h33
        _ < 1 * D ^ 2 := by gcongr
        _ ≤ A * D ^ 2 := by gcongr
    have key := quadB_R3_count 𝒟 D A M (X ^ (-36 * δ)) hDp (by linarith) (by linarith)
      (by positivity) hS hn0'
    have hEB' : EB 𝒟 A M (X ^ (-36 * δ)) = 𝒟.filter fun d : ℤ =>
        nearInt (X ^ (-36 * δ)) (A * (d : ℝ) ^ 2 / M) := by
      unfold EB; congr 1; ext d; push_cast; rfl
    rw [hEB']
    refine le_trans key ?_
    -- the algebra
    have hu : 4 * A * (D : ℝ) ^ 2 / M + X ^ (-36 * δ) ≤ 5 * X ^ (13.001 * δ) := by
      have h1 : 4 * A * (D : ℝ) ^ 2 / M ≤ 4 * X ^ (13.001 * δ) := by
        rw [div_le_iff₀ (by linarith)]
        calc 4 * A * (D : ℝ) ^ 2 = 4 * A * (D ^ 2 * (X ^ (-10 * δ) * X ^ (10 * δ))) := by
              rw [xp]; norm_num
          _ = 4 * A * (D ^ 2 * X ^ (-10 * δ)) * X ^ (10 * δ) := by ring
          _ ≤ 4 * X ^ (3.001 * δ) * M * X ^ (10 * δ) := by gcongr
          _ = 4 * (X ^ (3.001 * δ) * X ^ (10 * δ)) * M := by ring
          _ = 4 * X ^ (13.001 * δ) * M := by rw [xp]; ring_nf
      have h2' : X ^ (-36 * δ) ≤ X ^ (13.001 * δ) :=
        Real.rpow_le_rpow_of_exponent_le hX (by linarith)
      linarith
    have hv : X ^ (-36 * δ) * M / (A * D) + 1 ≤ X ^ (-33 * δ) * D + 1 := by
      gcongr
      rw [div_le_iff₀ (by positivity)]
      calc X ^ (-36 * δ) * M ≤ X ^ (-33 * δ) * D ^ 2 := h33
        _ = X ^ (-33 * δ) * D * (1 * D) := by ring
        _ ≤ X ^ (-33 * δ) * D * (A * D) := by gcongr
    have hfin : 5 * X ^ (13.001 * δ) * (X ^ (-33 * δ) * D + 1) ≤ 10 * X ^ (-10.999 * δ) * D := by
      have e1 : X ^ (13.001 * δ) * X ^ (-33 * δ) = X ^ (-19.999 * δ) := by rw [xp]; ring_nf
      have e2 : X ^ (-19.999 * δ) ≤ X ^ (-10.999 * δ) :=
        Real.rpow_le_rpow_of_exponent_le hX (by linarith)
      have e3 : X ^ (13.001 * δ) ≤ X ^ (-10.999 * δ) * D := by
        calc X ^ (13.001 * δ) = X ^ (-10.999 * δ) * X ^ (24 * δ) := by rw [xp]; ring_nf
          _ ≤ X ^ (-10.999 * δ) * D := by gcongr
      calc 5 * X ^ (13.001 * δ) * (X ^ (-33 * δ) * D + 1) =
            5 * (X ^ (13.001 * δ) * X ^ (-33 * δ)) * D + 5 * X ^ (13.001 * δ) := by ring
        _ ≤ 5 * X ^ (-10.999 * δ) * D + 5 * (X ^ (-10.999 * δ) * D) := by
            rw [e1]; gcongr
        _ = 10 * X ^ (-10.999 * δ) * D := by ring
    have hpos1 : 0 ≤ X ^ (-36 * δ) * M / (A * D) + 1 := by positivity
    calc (4 * A * D ^ 2 / M + X ^ (-36 * δ)) * (X ^ (-36 * δ) * M / (A * D) + 1)
        ≤ 5 * X ^ (13.001 * δ) * (X ^ (-33 * δ) * D + 1) := by
          gcongr
      _ ≤ 10 * X ^ (-10.999 * δ) * D := hfin
      _ ≤ 10 * X ^ (-10.999 * δ) * (κ * n) := by gcongr
      _ = (10 * κ) * X ^ (-10.999 * δ) * n := by ring
      _ ≤ X ^ (5.999 * δ) * X ^ (-10.999 * δ) * n := by gcongr
      _ = X ^ (-5 * δ) * n := by rw [xp]; ring_nf
      _ ≤ X ^ (-5 * δ) * X ^ c₂ * n := by
          gcongr; exact le_mul_of_one_le_right (by positivity) hXc
      _ = X ^ (-5 * δ + c₂) * n := by rw [hsplit]

open scoped Classical in
/-- **eq:E_all for Quadrant B, wired** (Paper: D11 §3, Proposition `prop:k2_universal`, eq:E_all,
Quadrant B). Over an index set `I` of choices `(j, S, m', h')` with multipliers `A_i` and moduli
`M_i` satisfying the hypotheses of `quadB_density`, and `|I| ≤ X^{3δ + c₁}`, `c₁ + c₂ ≤ 0.009δ`:
`|ℰ_all| ≤ X^{-1.99δ}|𝒟_B|`. All three regimes are the Lean-checked bounds of the earlier files. -/
theorem E_all_quadB {ι : Type*} (I : Finset ι) (g : ℕ) (hg : 1 ≤ g) (D H : ℕ) (hD : 1 ≤ D)
    (hH : 1 ≤ H) (Aof : ι → ℤ) (Mof : ι → ℕ) {X δ κ c₁ c₂ : ℝ} (hX : 1 ≤ X) (hδ : 0 < δ)
    (hc : c₁ + c₂ ≤ 0.009 * δ) (hI : (I.card : ℝ) ≤ X ^ (3 * δ + c₁))
    (hA1 : ∀ i ∈ I, 1 ≤ Aof i) (hAX : ∀ i ∈ I, (Aof i : ℝ) ≤ X ^ (3.001 * δ))
    (hM2 : ∀ i ∈ I, 2 ≤ Mof i) (hcop : ∀ i ∈ I, IsCoprime (Aof i) (Mof i : ℤ))
    (hDcop : ∀ i ∈ I, ∀ d ∈ DB g D, IsCoprime d (Mof i : ℤ))
    (hMtop : ∀ i ∈ I, (Mof i : ℝ) ≤ X ^ (3 * δ) * D ^ 2)
    (hDX : X ^ (24 * δ) ≤ D) (hHQ : (H : ℝ) ≤ X ^ (5 * δ)) (hQH : X ^ (5 * δ) ≤ H + 1)
    (hXg : 4 * (g : ℝ) ^ 2 ≤ X ^ (3.001 * δ)) (h2 : 2 ≤ X ^ (17.999 * δ))
    (hκ : (D : ℝ) ≤ κ * (DB g D).card) (hc₂ : 0 ≤ c₂)
    (hlog : 10 + 4 * κ * g.divisors.card * Real.sqrt (2 + Real.log (X ^ (3 * δ) * D ^ 2)) *
      (1 + Real.log H) ≤ X ^ c₂)
    (hbig : 10 * κ ≤ X ^ (5.999 * δ)) :
    ((I.biUnion fun i => EB (DB g D) (Aof i) (Mof i) (X ^ (-36 * δ))).card : ℝ) ≤
      X ^ (-1.99 * δ) * (DB g D).card :=
  E_all_union_rpow I (DB g D) _ hX hδ hc hI fun i hi =>
    quadB_density g hg (Aof i) (hA1 i hi) D (Mof i) H hD (hM2 i hi) hH (hcop i hi) (hDcop i hi)
      hX hδ (hAX i hi) hDX (hMtop i hi) hHQ hQH hXg h2 hκ hc₂ hlog hbig

/-- A `g`-smooth modulus (`M ∣ g^k`) is coprime to every `d` with `gcd(d, g) = 1`. -/
lemma coprime_of_smooth {g : ℕ} {M : ℤ} {k : ℕ} (hM : M ∣ (g : ℤ) ^ k) {d : ℤ}
    (hd : Int.gcd d g = 1) : IsCoprime d M := by
  have h1 : IsCoprime d (g : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hd
  exact (h1.pow_right (n := k)).of_isCoprime_of_dvd_right hM

/-- `|𝒟_B| ≥ D/(3g)` once `D ≥ 4g`: the integers `g m + 1` in `[D, 2D)` are coprime to `g`. -/
lemma card_DB_ge (g D : ℕ) (hg : 1 ≤ g) (hD : 4 * g ≤ D) :
    (D : ℝ) ≤ (3 * g) * (DB g D).card := by
  set k₀ := D / g
  have hk₀ : 4 ≤ k₀ := by
    rw [Nat.le_div_iff_mul_le (by omega)]; linarith
  have hgk : g * k₀ ≤ D := Nat.mul_div_le D g
  have hlt : D < g * (k₀ + 1) := by
    have h1 : g * k₀ + D % g = D := Nat.div_add_mod D g
    have h2 : D % g < g := Nat.mod_lt D (by omega)
    rw [mul_add, mul_one]; omega
  have hinj : (range (k₀ - 2)).card ≤ (DB g D).card := by
    refine card_le_card_of_injOn (fun k => (g : ℤ) * (k₀ + 1 + k) + 1) ?_ ?_
    · intro k hk
      simp only [coe_range, Set.mem_Iio] at hk
      simp only [DB, coe_filter, mem_Ico, Set.mem_setOf_eq]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have : (D : ℤ) < g * (k₀ + 1) := by exact_mod_cast hlt
        have : (0 : ℤ) ≤ g * k := by positivity
        nlinarith
      · have hk' : (k : ℤ) + 3 ≤ k₀ := by omega
        have hg' : (1 : ℤ) ≤ g := by exact_mod_cast hg
        have h3 : (g : ℤ) * k₀ ≤ D := by exact_mod_cast hgk
        have h4 : (g : ℤ) * (k + 3) ≤ g * k₀ := mul_le_mul_of_nonneg_left hk' (by positivity)
        have e : (g : ℤ) * (k₀ + 1 + k) + 1 = g * k₀ + g * (k + 3) - 2 * g + 1 := by ring
        rw [e]; linarith
      · rw [show (g : ℤ) * (k₀ + 1 + k) + 1 = 1 + g * (k₀ + 1 + k) by ring, Int.gcd_comm]
        simp
    · intro a _ b _ hab
      have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
      simp only at hab
      have : ((a : ℕ) : ℤ) = b := by
        have := mul_left_cancel₀ hg0 (add_right_cancel hab); linarith
      exact_mod_cast this
  rw [card_range] at hinj
  have hc : ((k₀ - 2 : ℕ) : ℝ) ≤ (DB g D).card := by exact_mod_cast hinj
  have hk1 : ((k₀ - 2 : ℕ) : ℝ) = (k₀ : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hk1] at hc
  have hgr : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hlt' : (D : ℝ) < g * (k₀ + 1) := by exact_mod_cast hlt
  have hk4 : (4 : ℝ) ≤ k₀ := by exact_mod_cast hk₀
  nlinarith

open scoped Classical in
/-- **eq:E_all for Quadrant B, with `g`-smooth moduli** (Paper: D11 §3, Proposition
`prop:k2_universal`, eq:E_all, Quadrant B): `E_all_quadB` with the coprimality of `d` and `M_i`
derived from `M_i ∣ g^k` (`coprime_of_smooth`) and the density proved
(`card_DB_ge`, `|𝒟_B| ≥ D/(3g)`, needs `D ≥ 4g`). What remains assumed: the large-`X` conditions. -/
theorem E_all_quadB_smooth {ι : Type*} (I : Finset ι) (g : ℕ) (hg : 1 ≤ g) (D H k : ℕ)
    (hDg : 4 * g ≤ D) (hH : 1 ≤ H) (Aof : ι → ℤ) (Mof : ι → ℕ) {X δ c₁ c₂ : ℝ} (hX : 1 ≤ X)
    (hδ : 0 < δ) (hc : c₁ + c₂ ≤ 0.009 * δ) (hI : (I.card : ℝ) ≤ X ^ (3 * δ + c₁))
    (hA1 : ∀ i ∈ I, 1 ≤ Aof i) (hAX : ∀ i ∈ I, (Aof i : ℝ) ≤ X ^ (3.001 * δ))
    (hM2 : ∀ i ∈ I, 2 ≤ Mof i) (hcop : ∀ i ∈ I, IsCoprime (Aof i) (Mof i : ℤ))
    (hsmooth : ∀ i ∈ I, (Mof i : ℤ) ∣ (g : ℤ) ^ k)
    (hMtop : ∀ i ∈ I, (Mof i : ℝ) ≤ X ^ (3 * δ) * D ^ 2)
    (hDX : X ^ (24 * δ) ≤ D) (hHQ : (H : ℝ) ≤ X ^ (5 * δ)) (hQH : X ^ (5 * δ) ≤ H + 1)
    (hXg : 4 * (g : ℝ) ^ 2 ≤ X ^ (3.001 * δ)) (h2 : 2 ≤ X ^ (17.999 * δ)) (hc₂ : 0 ≤ c₂)
    (hlog : 10 + 4 * (3 * g) * g.divisors.card *
      Real.sqrt (2 + Real.log (X ^ (3 * δ) * D ^ 2)) * (1 + Real.log H) ≤ X ^ c₂)
    (hbig : 10 * (3 * g) ≤ X ^ (5.999 * δ)) :
    ((I.biUnion fun i => EB (DB g D) (Aof i) (Mof i) (X ^ (-36 * δ))).card : ℝ) ≤
      X ^ (-1.99 * δ) * (DB g D).card :=
  E_all_quadB I g hg D H (by omega) hH Aof Mof hX hδ hc hI hA1 hAX hM2 hcop
    (fun i hi d hd => coprime_of_smooth (hsmooth i hi) (by
      simp only [DB, mem_filter] at hd; exact hd.2))
    hMtop hDX hHQ hQH hXg h2 (card_DB_ge g D hg hDg) hc₂ hlog hbig

end D11Quadrants4
end DigitSums
#print axioms DigitSums.D11Quadrants4.integral_e_int
#print axioms DigitSums.D11Quadrants4.integral_K
#print axioms DigitSums.D11Quadrants4.fejer1d
#print axioms DigitSums.D11Quadrants4.bessel
#print axioms DigitSums.D11Quadrants4.sum_norm_Fhat_le
#print axioms DigitSums.D11Quadrants4.fejerSmoothing2D_prod
#print axioms DigitSums.D11Quadrants4.fejerSmoothing2D_holds
#print axioms DigitSums.D11Quadrants4.torus_2d_good
#print axioms DigitSums.D11Quadrants4.torus_2d_rpow
#print axioms DigitSums.D11Quadrants4.card_nearInt_signed
#print axioms DigitSums.D11Quadrants4.torus_bad_case_sum
#print axioms DigitSums.D11Quadrants4.torus_bad_case_zero
#print axioms DigitSums.D11Quadrants4.torus_bad_union
#print axioms DigitSums.D11Quadrants4.torus_2d_full
#print axioms DigitSums.D11Quadrants4.quadA_cover
#print axioms DigitSums.D11Quadrants4.quadB_cover
#print axioms DigitSums.D11Quadrants4.quadC_cover
#print axioms DigitSums.D11Quadrants4.quadA_assembled
#print axioms DigitSums.D11Quadrants4.quadB_assembled
#print axioms DigitSums.D11Quadrants4.quadC_assembled
#print axioms DigitSums.D11Quadrants4.E_all_quadA
#print axioms DigitSums.D11Quadrants4.coprime_of_smooth
#print axioms DigitSums.D11Quadrants4.card_DB_ge
#print axioms DigitSums.D11Quadrants4.quadB_density
#print axioms DigitSums.D11Quadrants4.E_all_quadB
#print axioms DigitSums.D11Quadrants4.E_all_quadB_smooth
