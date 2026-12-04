import Mathlib
import DigitSums.D5JtopRebalance
import DigitSums.D5E34C

/-!
# D5, Subsection `sec:e34-bot57`: Long runs at the bottom down to `0.57 L`

Paper: `papers/D5-prime-plus-integer/prime_plus_integer_every_n.tex`, Section `sec:e34-short` /
Subsection `sec:e34-bot57`: Proposition `prop:bot57-rerun`, Lemma `lem:bot57-avg`, and Theorem
`thm:bot57-run`.

* **Part 1 (`prop:bot57-rerun`)**: Re-runs `thm:e34-A` (`thm_e34_A_57`) and `thm:e34-L`
  (`thm_e34_L_57`) for `0.57 L ≤ ℓ ≤ L - 7` (unconditional, zero `Prop` hypotheses), using the
  rebalanced Vaughan parameters of `D5JtopRebalance` (`lemma1_r`, `HypT2r_of_L3r`, `PairOKr`,
  `typeII_num_r`) and `D5E34L.walsh_correl` with `w = ⌊600000 (log₂ L)²⌋ ≤ L/40`.
* **Part 2 (`lem:bot57-avg`)**: From the named published mean-square short-interval prime bound
  `SaffariVaughan1977_Huxley1972` (Saffari–Vaughan 1977 + Huxley 1972), proves the average
  short-interval prime bound `∑_{0 ≤ t ≤ m'} |θ(I_t) - 2^ℓ| ≤ C₁ n / L` and the weighted form
  `|∑_{t ∈ T} (θ(I_t) - 2^ℓ) b_ℓ(k_t)| ≤ C₂ n / L^{3/2}` using the central binomial upper bound
  `b_ell_upper` (`b_ℓ(k) ≤ 2 / √ℓ`).
* **Part 3 (`thm:bot57-run`)**: Combines `thm_e34_L_57`, `lem_bot57_avg`, and the `0.57 L`
  variant of `D5E34C.two_mul_Nodd_lower` (`two_mul_Nodd_lower_57`) to prove `thm_bot57_run_asymp`
  and `thm_bot57_run`.

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

set_option autoImplicit false

namespace DigitSums.D5Bot57

open Finset Real BigOperators DigitSums
open DigitSums.UstarDefs DigitSums.UstarTools DigitSums.UstarBlock DigitSums.UstarTypeII
open DigitSums.D5JtopRebalance DigitSums.D5FromUstarProof
open DigitSums.D5E34 DigitSums.D5E34B DigitSums.D5E34L DigitSums.D5E34L2 DigitSums.D5E34C
open scoped Nat

/-! ## Part 1: Proposition `prop:bot57-rerun` (`thm:e34-A` and `thm:e34-L` for `0.57 L ≤ ℓ`) -/

/-- Rebalanced Type II input `HypL3r` for `fc c β ℓ` when `(17/30) log₂ x + 3 ≤ ℓ`. -/
theorem typeII_L3r_fc {c : ℕ → ℂ} (hc : ∀ t, ‖c t‖ = 1) (β : ℝ) {ℓ : ℕ} (ϑ : ℝ) {x : ℝ}
    (hx1 : 1 ≤ x) (hℓ : 17 / 30 * Real.logb 2 x + 3 ≤ (ℓ : ℝ)) :
    HypL3r (fun k => fc c β ℓ k * ee (ϑ * k)) x
      (32 * KII * Real.sqrt 1 * (Real.logb 2 x + 5) ^ (3 / 4 : ℝ) * x *
        UstarPrimes.decay0 (gammaBeta β) x) := by
  intro μ ν hpair b hb
  obtain ⟨hμ1, hν1, hr1, hr2, hs1, hs2⟩ := hpair
  have hx0 : 0 < x := by linarith
  have hL2 : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hx1
  have hKII : 0 ≤ KII := le_trans (by norm_num) one_le_KII
  have hℓp : ∀ p : ℕ, 2 * (p : ℝ) ≤ (μ : ℝ) + ν → p + 1 + 2 * ((p + 1) / 15) ≤ ℓ := by
    intro p hp
    have hq : (((p + 1) / 15 : ℕ) : ℝ) ≤ ((p + 1 : ℕ) : ℝ) / 15 := Nat.cast_div_le
    have : ((p + 1 + 2 * ((p + 1) / 15) : ℕ) : ℝ) ≤ (ℓ : ℝ) := by
      push_cast at hq ⊢; linarith
    exact_mod_cast this
  obtain ⟨a, ha, he⟩ := phase (Ioc (2 ^ (μ - 1)) (2 ^ μ)) (fun _ => 1) (fun _ => zero_le_one)
    (fun _ => le_rfl) (fun m => ∑ n ∈ Ioc (2 ^ (ν - 1)) (2 ^ ν),
      b n * (fc c β ℓ (m * n) * ee (ϑ * ((m * n : ℕ) : ℝ))))
  simp only [one_mul] at he
  rw [he]
  rcases le_total μ ν with hle | hle
  · have hleR : (μ : ℝ) ≤ ν := by exact_mod_cast hle
    have h := prop2_fc hc β (ℓ := ℓ) (M := (2 : ℝ) ^ μ) (N := (2 : ℝ) ^ ν)
      (one_le_pow₀ (by norm_num)) (pow_le_pow_right₀ (by norm_num) hle)
      (by rw [Mexp_two_pow, Mexp_two_pow]; omega)
      (by rw [Mexp_two_pow]; exact hℓp μ (by linarith)) ha hb ϑ
    rw [Mexp_two_pow, Mexp_two_pow, SII_two_pow_eq _ μ ν hμ1 hν1] at h
    refine le_trans (le_of_eq ?_) (h.trans (typeII_num_r hKII (by norm_num) (gammaBeta_mono β) hx0
      hL2 (p := μ) (by linarith) hs1 hs2))
    congr 1
  · have hleR : (ν : ℝ) ≤ μ := by exact_mod_cast hle
    have h := prop2_fc hc β (ℓ := ℓ) (M := (2 : ℝ) ^ ν) (N := (2 : ℝ) ^ μ)
      (one_le_pow₀ (by norm_num)) (pow_le_pow_right₀ (by norm_num) hle)
      (by rw [Mexp_two_pow, Mexp_two_pow]; omega)
      (by rw [Mexp_two_pow]; exact hℓp ν (by linarith)) hb ha ϑ
    rw [Mexp_two_pow, Mexp_two_pow, SII_two_pow_eq _ ν μ hν1 hμ1] at h
    have hnum := typeII_num_r (C := 1) (μ := ν) (ν := μ) (p := ν) hKII (by norm_num)
      (gammaBeta_mono β) hx0 hL2 (by linarith) (by linarith) (by linarith)
    refine le_trans (le_of_eq ?_) (h.trans hnum)
    simp only [mul_sum]
    rw [sum_comm]
    refine congrArg _ (sum_congr rfl (fun m _ => sum_congr rfl (fun n _ => ?_)))
    rw [mul_comm n m]; ring

/-- Rebalanced `e34A_unit` for `L ≥ 900`, `0.57 * L ≤ ℓ ≤ L`. -/
theorem e34A_unit_57 {c : ℕ → ℂ} (hc : ∀ t, ‖c t‖ = 1) (β ϑ : ℝ) {L ℓ : ℕ} (hL : 900 ≤ L)
    (hℓ1 : (57 : ℝ) / 100 * (L : ℝ) ≤ (ℓ : ℝ)) (hℓ2 : ℓ ≤ L) :
    ‖∑ n ∈ dyad ((2 : ℝ) ^ L), (ArithmeticFunction.vonMangoldt n : ℂ) *
        (fc c β ℓ n * ee (ϑ * n))‖ ≤
      1000 * (L : ℝ) ^ 4 *
        (2 : ℝ) ^ ((L : ℝ) - gammaBeta β (2 * ((L / 60 : ℕ) : ℝ)) / 20) := by
  set x : ℝ := (2 : ℝ) ^ L with hx
  set g : ℕ → ℂ := fun k => fc c β ℓ k * ee (ϑ * k) with hg
  set G0 := gammaBeta β (2 * ((L / 60 : ℕ) : ℝ)) with hG0
  have hLr : (900 : ℝ) ≤ L := by exact_mod_cast hL
  have hℓr : (ℓ : ℝ) ≤ L := by exact_mod_cast hℓ2
  have hG0nn : 0 ≤ G0 := by
    rw [hG0]; unfold gammaBeta
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); positivity
  have hlogb : Real.logb 2 x = L := by
    rw [hx, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hlogx : Real.log x = L * Real.log 2 := by rw [hx, Real.log_pow]
  have hlog2x : Real.log (2 * x) = (L + 1) * Real.log 2 := by
    rw [hx, show (2 : ℝ) * 2 ^ L = 2 ^ (L + 1) by ring, Real.log_pow]; push_cast; ring
  have hx1 : (1 : ℝ) ≤ x := one_le_pow₀ (by norm_num)
  have hx10 : (2 : ℝ) ^ (10 : ℕ) ≤ x := pow_le_pow_right₀ (by norm_num) (by omega)
  have hx300 : (2 : ℝ) ^ (300 : ℕ) ≤ x := pow_le_pow_right₀ (by norm_num) (by omega)
  -- Type I (`HypT1r`, `M ≤ x^{0.265}`)
  set UI : ℝ := 5 * (L : ℝ) ^ 2 * (2 : ℝ) ^ ((L : ℝ) - G0) with hUI
  have hUI0 : 0 ≤ UI := by positivity
  have hT1 : HypT1r g x UI := by
    intro M hM1 hM2 t _
    have hM2_03 : M ≤ x ^ (0.3 : ℝ) :=
      hM2.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
    have hlM : Real.logb 2 M ≤ 0.265 * L := by
      have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) hM2
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        Real.logb_rpow (by norm_num) (by norm_num)] at h
      linarith
    have hl0 : 0 ≤ Real.logb 2 M := Real.logb_nonneg (by norm_num) hM1
    have hceil := Nat.ceil_lt_add_one hl0
    have hlam : 2 * ⌈Real.logb 2 M⌉₊ ≤ ℓ := by
      have : ((2 * ⌈Real.logb 2 M⌉₊ : ℕ) : ℝ) ≤ (ℓ : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have h := lem_e34_typeI (fun t => (hc t).le) β ϑ (by omega) hℓ2 hM1 hM2_03 hlam t
    refine h.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hmono : G0 ≤ gammaBeta β (ℓ - 2 * ⌈Real.logb 2 M⌉₊ : ℕ) := by
      apply gammaBeta_mono
      have hq : ((L / 60 : ℕ) : ℝ) ≤ (L : ℝ) / 60 := Nat.cast_div_le
      rw [Nat.cast_sub hlam]; push_cast; linarith
    linarith
  -- Type II (`HypT2r` via `typeII_L3r_fc` + `HypT2r_of_L3r`)
  set V : ℝ := 32 * KII * Real.sqrt 1 * (Real.logb 2 x + 5) ^ (3 / 4 : ℝ) * x *
    UstarPrimes.decay0 (gammaBeta β) x with hV
  have hV0 : 0 ≤ V := by
    have := one_le_KII
    have : 0 ≤ Real.logb 2 x + 5 := by rw [hlogb]; positivity
    rw [hV]; unfold UstarPrimes.decay0; positivity
  have hL3 : HypL3r g x V := typeII_L3r_fc hc β ϑ hx1 (by rw [hlogb]; linarith)
  set U : ℝ := max UI (12 / π * (1 + Real.log (2 * x)) * V) with hU
  have hU0 : 0 ≤ U := le_max_of_le_left hUI0
  have hT1' : HypT1r g x U := fun M h1 h2 t ht => (hT1 M h1 h2 t ht).trans (le_max_left _ _)
  have hT2' : HypT2r g x U := HypT2r_mono (HypT2r_of_L3r g hx300 hV0 hL3) (le_max_right _ _)
  have hframe := lemma1_r g hx10 hU0 hT1' hT2'
  clear hx10 hx300
  -- Numerics (identical to `D5E34.e34A_unit`)
  have hdec : UstarPrimes.decay0 (gammaBeta β) x = (2 : ℝ) ^ (-(G0 / 20)) := by
    unfold UstarPrimes.decay0
    rw [hlogb]
    have hfl : ⌊(L : ℝ) / 60⌋₊ = L / 60 := by
      have := Nat.floor_div_eq_div (K := ℝ) L 60; simpa using this
    rw [hfl]
  set D : ℝ := (2 : ℝ) ^ (-(G0 / 20)) with hD
  have hD0 : 0 < D := by positivity
  have hxD : (2 : ℝ) ^ ((L : ℝ) - G0 / 20) = x * D := by
    rw [hD, hx, sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_natCast]
  have hUIle : UI ≤ 1000 * (L : ℝ) ^ 2 * (x * D) := by
    rw [hUI, ← hxD]
    have : (2 : ℝ) ^ ((L : ℝ) - G0) ≤ (2 : ℝ) ^ ((L : ℝ) - G0 / 20) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h0 : 0 ≤ (2 : ℝ) ^ ((L : ℝ) - G0) := by positivity
    have hL2 : (0 : ℝ) ≤ (L : ℝ) ^ 2 := by positivity
    calc 5 * (L : ℝ) ^ 2 * (2 : ℝ) ^ ((L : ℝ) - G0) ≤ 1000 * (L : ℝ) ^ 2 * (2 : ℝ) ^ ((L : ℝ) - G0) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hL2) h0
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  have hpi := Real.pi_gt_d2
  have hl2 := log_two_lt'
  have hl2' := log_two_gt'
  have hK := KII_lt
  have hK1 := one_le_KII
  have hII : 12 / π * (1 + Real.log (2 * x)) * V ≤ 1000 * (L : ℝ) ^ 2 * (x * D) := by
    rw [hlog2x, hV, hdec, hlogb, Real.sqrt_one, mul_one]
    have e1 : 12 / π * (1 + ((L : ℝ) + 1) * Real.log 2) ≤ 2.72 * L := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    have e2 := rpow_three_quarters_le (L := (L : ℝ)) (by linarith)
    have hp0 : 0 ≤ ((L : ℝ) + 5) ^ (3 / 4 : ℝ) := by positivity
    have hxD0 : 0 ≤ x * D := by positivity
    calc 12 / π * (1 + ((L : ℝ) + 1) * Real.log 2) *
          (32 * KII * ((L : ℝ) + 5) ^ (3 / 4 : ℝ) * x * D)
        = (12 / π * (1 + ((L : ℝ) + 1) * Real.log 2)) * (32 * KII) *
            ((L : ℝ) + 5) ^ (3 / 4 : ℝ) * (x * D) := by ring
      _ ≤ (2.72 * L) * (32 * 14.938) * (2 * ((L : ℝ) / 3)) * (x * D) := by gcongr
      _ ≤ 1000 * (L : ℝ) ^ 2 * (x * D) := by
          apply mul_le_mul_of_nonneg_right _ hxD0; nlinarith
  have hmax : U ≤ 1000 * (L : ℝ) ^ 2 * (x * D) := max_le hUIle hII
  have hfac : (1.29 * Real.logb 2 x + 5.8) * Real.log x ≤ (L : ℝ) ^ 2 := by
    rw [hlogb, hlogx]; nlinarith
  have hfac0 : 0 ≤ (1.29 * Real.logb 2 x + 5.8) * Real.log x := by
    rw [hlogb, hlogx]; have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); positivity
  rw [hxD]
  calc ‖∑ n ∈ dyad x, (ArithmeticFunction.vonMangoldt n : ℂ) * g n‖
      ≤ (1.29 * Real.logb 2 x + 5.8) * Real.log x * U := hframe
    _ ≤ (L : ℝ) ^ 2 * (1000 * (L : ℝ) ^ 2 * (x * D)) := mul_le_mul hfac hmax hU0 (by positivity)
    _ = 1000 * (L : ℝ) ^ 4 * (x * D) := by ring

/-- **Proposition `prop:bot57-rerun`, part 1 (`thm:e34-A` for `0.57 L ≤ ℓ ≤ L`)**:
unconditionally, for `L ≥ 900`, `0.57 L ≤ ℓ ≤ L`, `‖c t‖ ≤ 1`, and all real `β, ϑ`. -/
theorem thm_e34_A_57 {c : ℕ → ℂ} (hc : ∀ t, ‖c t‖ ≤ 1) (β ϑ : ℝ) {L ℓ : ℕ} (hL : 900 ≤ L)
    (hℓ1 : (57 : ℝ) / 100 * (L : ℝ) ≤ (ℓ : ℝ)) (hℓ2 : ℓ ≤ L) :
    ‖∑ n ∈ Ioc (2 ^ (L - 1)) (2 ^ L), (ArithmeticFunction.vonMangoldt n : ℂ) *
        c (n / 2 ^ ℓ) * ee (β * (s (n % 2 ^ ℓ) : ℝ) + ϑ * n)‖ ≤
      1000 * (L : ℝ) ^ 4 *
        (2 : ℝ) ^ ((L : ℝ) - gammaBeta β (2 * ((L / 60 : ℕ) : ℝ)) / 20) := by
  choose u w hu hw huw using fun t => unit_avg (hc t)
  set S : (ℕ → ℂ) → ℂ := fun d => ∑ n ∈ dyad ((2 : ℝ) ^ L),
    (ArithmeticFunction.vonMangoldt n : ℂ) * (fc d β ℓ n * ee (ϑ * n)) with hS
  have hterm : ∀ (d : ℕ → ℂ) (n : ℕ), (ArithmeticFunction.vonMangoldt n : ℂ) *
      d (n / 2 ^ ℓ) * ee (β * (s (n % 2 ^ ℓ) : ℝ) + ϑ * n) =
      (ArithmeticFunction.vonMangoldt n : ℂ) * (fc d β ℓ n * ee (ϑ * n)) := by
    intro d n; unfold fc f0; rw [ee_add]; ring
  rw [← dyad_two_pow (by omega : 1 ≤ L)]
  simp_rw [hterm]
  have hsplit : S c = (S u + S w) / 2 := by
    simp only [hS]
    rw [← sum_add_distrib, sum_div]
    refine sum_congr rfl (fun n _ => ?_)
    unfold fc; rw [huw (n / 2 ^ ℓ)]; ring
  change ‖S c‖ ≤ _
  rw [hsplit, norm_div, Complex.norm_ofNat]
  have h1 := e34A_unit_57 hu β ϑ hL hℓ1 hℓ2
  have h2 := e34A_unit_57 hw β ϑ hL hℓ1 hℓ2
  have := norm_add_le (S u) (S w)
  linarith

-- Local copies of the small numeric helpers from `D5E34L2` (private there), sharpened to `L / 40`.

private theorem dnorm_eq_abs_57 {β : ℝ} (hβ : |β| ≤ 1 / 2) : dnorm β = |β| := by
  unfold dnorm
  rcases eq_or_lt_of_le (abs_le.1 hβ).2 with rfl | hlt
  · have hr : round (1 / 2 : ℝ) = 1 := by rw [round_eq]; norm_num
    rw [hr]; norm_num
  · have hge : -(1 / 2 : ℝ) ≤ β := (abs_le.1 hβ).1
    have hr : round β = 0 := by
      rw [round_eq]
      exact Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hr]; simp

private theorem logb2_ge_36_57 {L : ℕ} (hL : 10 ^ 11 ≤ L) : 36 ≤ Real.logb 2 (L : ℝ) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
  rw [show (2 : ℝ) ^ (36 : ℝ) = (2 : ℝ) ^ (36 : ℕ) by norm_cast]
  have h2 : (2 : ℕ) ^ 36 ≤ 10 ^ 11 := by norm_num
  exact_mod_cast h2.trans hL

private theorem logb2_le_37_quartic_57 {L : ℕ} (hL : 10 ^ 11 ≤ L) :
    Real.logb 2 (L : ℝ) ≤ 37 * Real.sqrt (Real.sqrt ((L : ℝ) / (10 : ℝ) ^ 11)) := by
  set y : ℝ := (L : ℝ) / (10 : ℝ) ^ 11
  have hy1 : 1 ≤ y := by rw [one_le_div (by positivity)]; exact_mod_cast hL
  set u : ℝ := Real.sqrt (Real.sqrt y)
  have hu1 : 1 ≤ u := Real.one_le_sqrt.2 (Real.one_le_sqrt.2 hy1)
  have hu4 : u ^ 4 = y := by
    have hsq : u ^ 2 = Real.sqrt y := Real.sq_sqrt (Real.sqrt_nonneg y)
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt y) ^ 2 := by rw [hsq]
      _ = y := Real.sq_sqrt (by linarith)
  have hL_eq : (L : ℝ) = (10 : ℝ) ^ 11 * u ^ 4 := by rw [hu4]; simp only [y]; field_simp
  have hlogL : Real.log (L : ℝ) = Real.log ((10 : ℝ) ^ 11) + 4 * Real.log u := by
    rw [hL_eq, Real.log_mul (by positivity) (by positivity), Real.log_pow u 4]; ring
  have hlogu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h10 : Real.log ((10 : ℝ) ^ 11) ≤ 37 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    apply Real.log_le_log (by positivity)
    rw [show (2 : ℝ) ^ (37 : ℝ) = (2 : ℝ) ^ (37 : ℕ) by norm_cast]; norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  rw [Real.logb, div_le_iff₀ hlog2_pos, hlogL]
  nlinarith

private theorem logb2_sq_le_L_div40 {L : ℕ} (hL : 10 ^ 11 ≤ L) :
    600000 * (Real.logb 2 (L : ℝ)) ^ 2 ≤ (L : ℝ) / 40 := by
  have h1 := logb2_le_37_quartic_57 hL
  set y : ℝ := (L : ℝ) / (10 : ℝ) ^ 11
  have hy1 : 1 ≤ y := by rw [one_le_div (by positivity)]; exact_mod_cast hL
  have hlog_nonneg : 0 ≤ Real.logb 2 (L : ℝ) := by linarith [logb2_ge_36_57 hL]
  have hsq : (Real.logb 2 (L : ℝ)) ^ 2 ≤ 37 ^ 2 * Real.sqrt y := by
    calc (Real.logb 2 (L : ℝ)) ^ 2
        ≤ (37 * Real.sqrt (Real.sqrt y)) ^ 2 := by nlinarith
      _ = 37 ^ 2 * (Real.sqrt (Real.sqrt y)) ^ 2 := by ring
      _ = 37 ^ 2 * Real.sqrt y := by rw [Real.sq_sqrt (Real.sqrt_nonneg y)]
  have hsy : Real.sqrt y ≤ y := by
    have : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt (by linarith)
    nlinarith [Real.one_le_sqrt.2 hy1]
  have hL_eq : (L : ℝ) = (10 : ℝ) ^ 11 * y := by simp only [y]; field_simp
  nlinarith

private theorem beta0_pos_57 {L : ℕ} (hL : 10 ^ 11 ≤ L) : 0 < beta0 L := by
  unfold beta0
  have hge := logb2_ge_36_57 hL
  have hLpos : (0 : ℝ) < L := by positivity
  have : 0 < Real.logb 2 (L : ℝ) / (L : ℝ) := div_pos (by linarith) hLpos
  positivity

private theorem beta0_lt_1_div_20_57 {L : ℕ} (hL : 10 ^ 11 ≤ L) : beta0 L < 1 / 20 := by
  unfold beta0
  have hsq := logb2_sq_le_L_div40 hL
  have hge := logb2_ge_36_57 hL
  have hLpos : (0 : ℝ) < L := by positivity
  have hrat : Real.logb 2 (L : ℝ) / (L : ℝ) < 1 / 2000000 := by
    rw [div_lt_iff₀ hLpos]; nlinarith
  have hrt : Real.sqrt (Real.logb 2 (L : ℝ) / (L : ℝ)) < 1 / 1400 := by
    rw [show (1 / 1400 : ℝ) = Real.sqrt (1 / 1960000) by
      rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  linarith

private theorem two_L_sq_le_two_pow_half_57 {L : ℕ} (hL : 10 ^ 11 ≤ L) :
    2 * (L : ℝ) ^ 2 ≤ (2 : ℝ) ^ ((L : ℝ) / 2) := by
  have h1 := logb2_sq_le_L_div40 hL
  have hge := logb2_ge_36_57 hL
  have hlog : 1 + 2 * Real.logb 2 (L : ℝ) ≤ (L : ℝ) / 2 := by nlinarith
  have h2 : (2 : ℝ) ^ (1 + 2 * Real.logb 2 (L : ℝ)) ≤ (2 : ℝ) ^ ((L : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
  refine le_trans (le_of_eq ?_) h2
  rw [show 1 + 2 * Real.logb 2 (L : ℝ) = 1 + Real.logb 2 (L : ℝ) * 2 by ring,
    Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_mul (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  norm_cast

private theorem lamL_le_logb2_57 {L : ℕ} (hL : 2 ≤ L) :
    (lamL L : ℝ) ≤ Real.logb 2 (L : ℝ) + 2 := by
  unfold lamL
  by_cases h0 : Nat.clog 2 (L + 1) ≤ 2
  · have hnn : 0 ≤ Real.logb 2 (L : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ L))
    have : (Nat.clog 2 (L + 1) : ℝ) ≤ 2 := by exact_mod_cast h0
    linarith
  · push Not at h0
    have hlt : 2 ^ (Nat.clog 2 (L + 1) - 1) < L + 1 := by
      by_contra h; push Not at h
      have hle' := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).2 h
      omega
    have hle : 2 ^ (Nat.clog 2 (L + 1) - 1) ≤ L := by omega
    have hleR : (2 : ℝ) ^ ((Nat.clog 2 (L + 1) - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hle
    have hlb : ((Nat.clog 2 (L + 1) - 1 : ℕ) : ℝ) ≤ Real.logb 2 (L : ℝ) :=
      (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).2 hleR
    rw [Nat.cast_sub (by omega)] at hlb; push_cast at hlb; linarith

private theorem one_sub_pow_le_57 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ m : ℕ, 1 - x ^ m ≤ (m : ℝ) * (1 - x)
  | 0 => by simp
  | m + 1 => by
    have ih := one_sub_pow_le_57 hx0 hx1 m
    have hpow : x ^ m ≤ 1 := pow_le_one₀ hx0 hx1
    rw [pow_succ]; push_cast; nlinarith

private theorem s_mod_eq_Zs_57 {ℓ p : ℕ} (hℓ : 1 ≤ ℓ) (hodd : Odd p) {D : Finset ℕ} (hD : D ⊆ Ico 1 ℓ) :
    (s (p % 2 ^ ℓ) : ℝ) = ((ℓ : ℝ) + 1) / 2 + Zs D p + Zs (Ico 1 ℓ \ D) p := by
  have hs : s (p % 2 ^ ℓ) = ∑ j ∈ range ℓ, bit p j := by
    have h1 := s_eq_sum_bit (Nat.mod_lt p (by positivity : 0 < 2 ^ ℓ))
    rw [h1]; exact sum_congr rfl fun j hj => bit_mod_two_pow (mem_range.1 hj)
  have hsplit_r : range ℓ = insert 0 (Ico 1 ℓ) := by
    ext j; simp only [mem_range, mem_insert, mem_Ico]; omega
  have h0_not : (0 : ℕ) ∉ Ico 1 ℓ := by simp
  have hbit0 : bit p 0 = 1 := by
    unfold bit; rw [pow_zero, Nat.div_one]; exact Nat.odd_iff.1 hodd
  have hsum_all : (s (p % 2 ^ ℓ) : ℝ) = 1 + ∑ j ∈ Ico 1 ℓ, (bit p j : ℝ) := by
    rw [hs, hsplit_r, sum_insert h0_not, hbit0]; push_cast; rfl
  have hpart : ∑ j ∈ Ico 1 ℓ, (bit p j : ℝ) =
      ∑ j ∈ D, (bit p j : ℝ) + ∑ j ∈ Ico 1 ℓ \ D, (bit p j : ℝ) :=
    (Finset.sum_sdiff hD).symm.trans (add_comm _ _)
  have hZs_id : ∀ S : Finset ℕ, ∑ j ∈ S, (bit p j : ℝ) = Zs S p + (S.card : ℝ) / 2 := by
    intro S; unfold Zs; rw [sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
  have hcard : (D.card : ℝ) + ((Ico 1 ℓ \ D).card : ℝ) = (ℓ : ℝ) - 1 := by
    have h1 : D.card + (Ico 1 ℓ \ D).card = (Ico 1 ℓ).card := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card hD]
    rw [Nat.card_Ico] at h1
    have h2 : ((D.card + (Ico 1 ℓ \ D).card : ℕ) : ℝ) = ((ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_add, Nat.cast_sub hℓ, Nat.cast_one] at h2; exact h2
  rw [hsum_all, hpart, hZs_id D, hZs_id (Ico 1 ℓ \ D)]; linarith

/-- Part (a) of `thm:e34-L` down to `0.57 L`. -/
theorem delta_large_beta_57 {L ℓ : ℕ} (hL : 10 ^ 11 ≤ L)
    (hℓ1 : (57 : ℝ) / 100 * (L : ℝ) ≤ (ℓ : ℝ)) (hℓ2 : ℓ + 7 ≤ L)
    {c : ℕ → ℂ} (hc : ∀ t, ‖c t‖ ≤ 1) {β : ℝ} (hβ_lo : beta0 L ≤ |β|) (hβ_hi : |β| ≤ 1 / 2) :
    DeltaC L ℓ c β ≤ 1003 * (2 : ℝ) ^ L / (L : ℝ) := by
  unfold DeltaC
  have hLpos : (0 : ℝ) < L := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : 36 ≤ Real.logb 2 (L : ℝ) := logb2_ge_36_57 hL
  have hβsq : 4900 * Real.logb 2 (L : ℝ) / (L : ℝ) ≤ β ^ 2 := by
    have h0 : 0 ≤ beta0 L := (beta0_pos_57 hL).le
    have hsq := mul_self_le_mul_self h0 hβ_lo
    have habs : |β| * |β| = β ^ 2 := by rw [← sq, sq_abs]
    rw [habs] at hsq
    unfold beta0 at hsq
    have hr : (70 * Real.sqrt (Real.logb 2 (L : ℝ) / (L : ℝ))) *
        (70 * Real.sqrt (Real.logb 2 (L : ℝ) / (L : ℝ))) = 4900 * (Real.logb 2 (L : ℝ) / (L : ℝ)) := by
      have : Real.sqrt (Real.logb 2 (L : ℝ) / (L : ℝ)) * Real.sqrt (Real.logb 2 (L : ℝ) / (L : ℝ)) =
          Real.logb 2 (L : ℝ) / (L : ℝ) := Real.mul_self_sqrt (by positivity)
      linarith
    linarith [show 4900 * (Real.logb 2 (L : ℝ) / (L : ℝ)) = 4900 * Real.logb 2 (L : ℝ) / (L : ℝ) by ring]
  have hPsi : ‖Psi L ℓ c β‖ ≤ 1001 * (2 : ℝ) ^ L / (L : ℝ) := by
    have hA := thm_e34_A_57 hc β 0 (L := L) (ℓ := ℓ) (by omega) hℓ1 (by omega)
    have herr := prime_power_err_le (L := L) (by omega)
      (fun n => c (n / 2 ^ ℓ) * ee (β * (s (n % 2 ^ ℓ) : ℝ)))
      (fun n => by rw [norm_mul, norm_ee, mul_one]; exact hc _)
    have htri : ‖Psi L ℓ c β‖ ≤
        ‖∑ n ∈ Ioc (2 ^ (L - 1)) (2 ^ L),
          (ArithmeticFunction.vonMangoldt n : ℂ) * c (n / 2 ^ ℓ) * ee (β * (s (n % 2 ^ ℓ) : ℝ) + 0 * n)‖ +
        2 * (L : ℝ) * (2 : ℝ) ^ ((L : ℝ) / 2) := by
      have heq1 : ∑ n ∈ Ioc (2 ^ (L - 1)) (2 ^ L),
            (ArithmeticFunction.vonMangoldt n : ℂ) * (c (n / 2 ^ ℓ) * ee (β * (s (n % 2 ^ ℓ) : ℝ))) =
          ∑ n ∈ Ioc (2 ^ (L - 1)) (2 ^ L),
            (ArithmeticFunction.vonMangoldt n : ℂ) * c (n / 2 ^ ℓ) * ee (β * (s (n % 2 ^ ℓ) : ℝ) + 0 * n) :=
        sum_congr rfl fun n _ => by simp only [zero_mul, add_zero]; ring
      have heq2 : ∑ p ∈ (Ioc (2 ^ (L - 1)) (2 ^ L)).filter Nat.Prime,
            (Real.log (p : ℝ) : ℂ) * (c (p / 2 ^ ℓ) * ee (β * (s (p % 2 ^ ℓ) : ℝ))) =
          Psi L ℓ c β := by unfold Psi; exact sum_congr rfl fun p _ => by ring
      rw [heq1, heq2] at herr
      have := norm_sub_le (∑ n ∈ Ioc (2 ^ (L - 1)) (2 ^ L),
          (ArithmeticFunction.vonMangoldt n : ℂ) * c (n / 2 ^ ℓ) * ee (β * (s (n % 2 ^ ℓ) : ℝ) + 0 * n))
        (∑ n ∈ Ioc (2 ^ (L - 1)) (2 ^ L),
          (ArithmeticFunction.vonMangoldt n : ℂ) * c (n / 2 ^ ℓ) * ee (β * (s (n % 2 ^ ℓ) : ℝ) + 0 * n) -
          Psi L ℓ c β)
      simp only [sub_sub_cancel] at this; linarith
    have hgam : 5 * Real.logb 2 (L : ℝ) ≤ gammaBeta β (2 * ((L / 60 : ℕ) : ℝ)) / 20 := by
      unfold gammaBeta
      rw [dnorm_eq_abs_57 hβ_hi, sq_abs]
      have hfl : (⌊(2 * ((L / 60 : ℕ) : ℝ)) / 2⌋₊ : ℝ) = ((L / 60 : ℕ) : ℝ) := by
        rw [show (2 * ((L / 60 : ℕ) : ℝ)) / 2 = ((L / 60 : ℕ) : ℝ) by ring, Nat.floor_natCast]
      rw [hfl]
      have hdiv : (L : ℝ) / 61 ≤ ((L / 60 : ℕ) : ℝ) := by
        have h1 : L ≤ 60 * (L / 60) + 59 := by omega
        have h2 : (L : ℝ) ≤ 60 * ((L / 60 : ℕ) : ℝ) + 59 := by exact_mod_cast h1
        have h3 : (10 : ℝ) ^ 11 ≤ (L : ℝ) := by exact_mod_cast hL
        linarith
      have hpi : 3.14 < Real.pi := Real.pi_gt_d2
      have hlog2 : Real.log 2 < 0.7 := by have := Real.log_two_lt_d9; linarith
      have hc1 : (0.07 : ℝ) ≤ Real.pi ^ 2 / (200 * Real.log 2) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have hprod : 4900 * Real.logb 2 (L : ℝ) / 61 ≤ β ^ 2 * ((L / 60 : ℕ) : ℝ) := by
        have h1 := mul_le_mul hβsq hdiv (by positivity) (sq_nonneg β)
        have h2 : (4900 * Real.logb 2 (L : ℝ) / (L : ℝ)) * ((L : ℝ) / 61) = 4900 * Real.logb 2 (L : ℝ) / 61 := by
          field_simp
        linarith
      have hrew : Real.pi ^ 2 / (10 * Real.log 2) * β ^ 2 * ((L / 60 : ℕ) : ℝ) / 20 =
          (Real.pi ^ 2 / (200 * Real.log 2)) * (β ^ 2 * ((L / 60 : ℕ) : ℝ)) := by ring
      rw [hrew]
      have h3 : 0.07 * (4900 * Real.logb 2 (L : ℝ) / 61) ≤
          (Real.pi ^ 2 / (200 * Real.log 2)) * (β ^ 2 * ((L / 60 : ℕ) : ℝ)) :=
        mul_le_mul hc1 hprod (by positivity) (by positivity)
      linarith
    have h2pow : (2 : ℝ) ^ ((L : ℝ) - gammaBeta β (2 * ((L / 60 : ℕ) : ℝ)) / 20) ≤ (2 : ℝ) ^ L / (L : ℝ) ^ 5 := by
      have h1 : (2 : ℝ) ^ ((L : ℝ) - gammaBeta β (2 * ((L / 60 : ℕ) : ℝ)) / 20) ≤
          (2 : ℝ) ^ ((L : ℝ) - 5 * Real.logb 2 (L : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      refine h1.trans (le_of_eq ?_)
      rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, mul_comm (5 : ℝ), Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hLpos]
      norm_cast
    have hterm1 : 1000 * (L : ℝ) ^ 4 * (2 : ℝ) ^ ((L : ℝ) - gammaBeta β (2 * ((L / 60 : ℕ) : ℝ)) / 20) ≤
        1000 * (2 : ℝ) ^ L / (L : ℝ) := by
      calc _ ≤ 1000 * (L : ℝ) ^ 4 * ((2 : ℝ) ^ L / (L : ℝ) ^ 5) :=
            mul_le_mul_of_nonneg_left h2pow (by positivity)
        _ = 1000 * (2 : ℝ) ^ L / (L : ℝ) := by field_simp
    have hterm2 : 2 * (L : ℝ) * (2 : ℝ) ^ ((L : ℝ) / 2) ≤ (2 : ℝ) ^ L / (L : ℝ) := by
      rw [le_div_iff₀ hLpos]
      have h2eq : (2 : ℝ) ^ L = (2 : ℝ) ^ ((L : ℝ) / 2) * (2 : ℝ) ^ ((L : ℝ) / 2) := by
        rw [← Real.rpow_add (by norm_num), add_halves, Real.rpow_natCast]
      rw [h2eq]
      have hle := two_L_sq_le_two_pow_half_57 hL
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ ((L : ℝ) / 2) by positivity]
    linarith [show 1000 * (2 : ℝ) ^ L / (L : ℝ) + (2 : ℝ) ^ L / (L : ℝ) = 1001 * (2 : ℝ) ^ L / (L : ℝ) by ring]
  have hCos : ‖ee (β * (((ℓ : ℝ) + 1) / 2)) * (Real.cos (Real.pi * β) : ℂ) ^ (ℓ - 1) * Theta L ℓ c‖ ≤
      2 * (2 : ℝ) ^ L / (L : ℝ) := by
    rw [norm_mul, norm_mul, norm_ee, one_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hTh : ‖Theta L ℓ c‖ ≤ 1.04 * (2 : ℝ) ^ L := by
      unfold Theta Psi
      refine (norm_sum_le _ _).trans ((sum_le_sum fun p _ => ?_).trans (theta_BL_le (by omega)))
      rw [norm_mul, norm_mul, zero_mul, norm_ee, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.log_natCast_nonneg p)]
      exact mul_le_of_le_one_right (Real.log_natCast_nonneg p) (hc _)
    have hcos_le : |Real.cos (Real.pi * β)| ^ (ℓ - 1) ≤ 1 / (L : ℝ) := by
      have h1 := D5FromUstarProof.abs_cos_pi_le β
      rw [dnorm_eq_abs_57 hβ_hi, sq_abs] at h1
      have hpow : |Real.cos (Real.pi * β)| ^ (ℓ - 1) ≤
          Real.exp (-((ℓ - 1 : ℕ) : ℝ) * (Real.pi ^ 2 * β ^ 2 / 2)) := by
        calc |Real.cos (Real.pi * β)| ^ (ℓ - 1)
            ≤ (Real.exp (-(Real.pi ^ 2 * β ^ 2 / 2))) ^ (ℓ - 1) := pow_le_pow_left₀ (abs_nonneg _) h1 _
          _ = Real.exp (((ℓ - 1 : ℕ) : ℝ) * -(Real.pi ^ 2 * β ^ 2 / 2)) := by rw [← Real.exp_natCast_mul]
          _ = _ := by ring_nf
      refine hpow.trans ?_
      rw [show (1 : ℝ) / (L : ℝ) = Real.exp (-Real.log (L : ℝ)) by
        rw [Real.exp_neg, Real.exp_log hLpos, one_div]]
      apply Real.exp_le_exp.2
      have hℓ1_nat : 1 ≤ ℓ := by
        have hLr : (10 ^ 11 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        have : (1 : ℝ) ≤ (ℓ : ℝ) := by linarith
        exact_mod_cast this
      have hℓ_sub : (0.56 : ℝ) * (L : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) := by
        have hLr : (10 ^ 11 : ℝ) ≤ L := by exact_mod_cast hL
        rw [Nat.cast_sub hℓ1_nat]; push_cast; linarith
      have hpi : 3 < Real.pi := Real.pi_gt_three
      have hlog_eq : Real.log (L : ℝ) ≤ Real.logb 2 (L : ℝ) := by
        rw [Real.logb, le_div_iff₀ hlog2_pos]
        have : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
        nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ L by exact_mod_cast (by omega : 1 ≤ L))]
      have hprod : (0.56 * (L : ℝ)) * (9 * (4900 * Real.logb 2 (L : ℝ) / (L : ℝ)) / 2) ≤
          ((ℓ - 1 : ℕ) : ℝ) * (Real.pi ^ 2 * β ^ 2 / 2) := by
        apply mul_le_mul hℓ_sub _ (by positivity) (by positivity)
        have : 9 * (4900 * Real.logb 2 (L : ℝ) / (L : ℝ)) ≤ Real.pi ^ 2 * β ^ 2 :=
          mul_le_mul (by nlinarith) hβsq (by positivity) (by positivity)
        linarith
      have hsimp : (0.56 * (L : ℝ)) * (9 * (4900 * Real.logb 2 (L : ℝ) / (L : ℝ)) / 2) =
          12348 * Real.logb 2 (L : ℝ) := by field_simp; ring
      linarith
    calc |Real.cos (Real.pi * β)| ^ (ℓ - 1) * ‖Theta L ℓ c‖
        ≤ (1 / (L : ℝ)) * (1.04 * (2 : ℝ) ^ L) := mul_le_mul hcos_le hTh (norm_nonneg _) (by positivity)
      _ ≤ 2 * (2 : ℝ) ^ L / (L : ℝ) := by
          have : 0 ≤ (2 : ℝ) ^ L / (L : ℝ) := by positivity
          linarith [show (1 / (L : ℝ)) * (1.04 * (2 : ℝ) ^ L) = 1.04 * ((2 : ℝ) ^ L / (L : ℝ)) by ring,
            show 2 * (2 : ℝ) ^ L / (L : ℝ) = 2 * ((2 : ℝ) ^ L / (L : ℝ)) by ring]
  have hsub := norm_sub_le (Psi L ℓ c β)
    (ee (β * (((ℓ : ℝ) + 1) / 2)) * (Real.cos (Real.pi * β) : ℂ) ^ (ℓ - 1) * Theta L ℓ c)
  linarith [show 1001 * (2 : ℝ) ^ L / (L : ℝ) + 2 * (2 : ℝ) ^ L / (L : ℝ) = 1003 * (2 : ℝ) ^ L / (L : ℝ) by ring]

set_option maxHeartbeats 1600000 in
/-- Part (c) of `thm:e34-L` down to `0.57 L` (using `w ≤ L / 40`, so `L/2 + 2 + 2w ≤ 0.57 L`). -/
theorem delta_small_beta_57 {L ℓ : ℕ} (hL : 10 ^ 11 ≤ L)
    (hℓ1 : (57 : ℝ) / 100 * (L : ℝ) ≤ (ℓ : ℝ)) (hℓ2 : ℓ + 7 ≤ L)
    {c : ℕ → ℂ} (hc : ∀ t, ‖c t‖ ≤ 1) {β : ℝ} (hβ : |β| ≤ beta0 L) :
    DeltaC L ℓ c β ≤
      (Real.pi * (1801000 * (Real.logb 2 (L : ℝ)) ^ 2) * |β| +
        (1801000 * (Real.logb 2 (L : ℝ)) ^ 2) * (Real.pi * β) ^ 2 / 2) * (1.04 * (2 : ℝ) ^ L) +
      6 * (2 : ℝ) ^ L / (L : ℝ) := by
  have hLpos : (0 : ℝ) < L := by positivity
  have hLr : (10 ^ 11 : ℝ) ≤ L := by exact_mod_cast hL
  have hlog_ge : 36 ≤ Real.logb 2 (L : ℝ) := logb2_ge_36_57 hL
  have hsqL40 : 600000 * (Real.logb 2 (L : ℝ)) ^ 2 ≤ (L : ℝ) / 40 := logb2_sq_le_L_div40 hL
  have hβ0_pos : 0 < beta0 L := beta0_pos_57 hL
  have hβ0_lt : beta0 L < 1 / 20 := beta0_lt_1_div_20_57 hL
  set w : ℕ := ⌊600000 * (Real.logb 2 (L : ℝ)) ^ 2⌋₊ with hw_def
  have hw_le : (w : ℝ) ≤ 600000 * (Real.logb 2 (L : ℝ)) ^ 2 := Nat.floor_le (by positivity)
  have hw_ge : 600000 * (Real.logb 2 (L : ℝ)) ^ 2 - 1 ≤ (w : ℝ) := by
    have := Nat.lt_floor_add_one (600000 * (Real.logb 2 (L : ℝ)) ^ 2); linarith
  have hw2 : 2 ≤ w := by
    have : (2 : ℝ) ≤ (w : ℝ) := by nlinarith
    exact_mod_cast this
  have hwL40 : (w : ℝ) ≤ (L : ℝ) / 40 := hw_le.trans hsqL40
  have hwL : (w : ℝ) ≤ (L : ℝ) / 20 := by linarith
  have hlam : (lamL L : ℝ) ≤ Real.logb 2 (L : ℝ) + 2 := lamL_le_logb2_57 (by omega)
  have hℓ_ge_half : (L : ℝ) / 2 + 2 + 2 * (w : ℝ) ≤ (ℓ : ℝ) := by linarith
  set D : Finset ℕ := Icc (w - 1) (ℓ - 3 - 2 * w - lamL L) with hD_def
  set R : Finset ℕ := Ico 1 ℓ \ D with hR_def
  have hD_sub : D ⊆ Ico 1 ℓ := by
    intro j hj; simp only [D, mem_Icc, mem_Ico] at hj ⊢; omega
  have hD_nonempty_bounds : w - 1 ≤ ℓ - 3 - 2 * w - lamL L := by
    have h1 : 3 * (w : ℝ) + (lamL L : ℝ) + 5 ≤ (ℓ : ℝ) := by nlinarith
    have h2 : 3 * w + lamL L + 5 ≤ ℓ := by exact_mod_cast h1
    omega
  have hR_card : (R.card : ℝ) ≤ 1801000 * (Real.logb 2 (L : ℝ)) ^ 2 := by
    have h1 : R.card + D.card = (Ico 1 ℓ).card := Finset.card_sdiff_add_card_eq_card hD_sub
    have hD_card : D.card = (ℓ - 3 - 2 * w - lamL L) + 1 - (w - 1) := by simp [D]
    have hR_eq : R.card = 3 * w + lamL L := by
      rw [Nat.card_Ico] at h1; omega
    rw [hR_eq]; push_cast; nlinarith
  set P : Finset ℕ := (Ioc (2 ^ (L - 1)) (2 ^ L)).filter Nat.Prime with hP_def
  set wp : ℕ → ℂ := fun p => (Real.log (p : ℝ) : ℂ) * c (p / 2 ^ ℓ) with hwp_def
  set u : ℕ → ℝ := fun p => Real.log (p : ℝ) with hu_def
  have hP_odd : ∀ p ∈ P, Odd p := by
    intro p hp
    have hp' := mem_filter.1 hp
    have h2lt : 2 < p := by
      have : 2 ≤ 2 ^ (L - 1) := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ L - 1))
      exact lt_of_le_of_lt this (mem_Ioc.1 hp'.1).1
    exact hp'.2.odd_of_ne_two (by omega)
  have hwu : ∀ p ∈ P, ‖wp p‖ ≤ u p := fun p _ => by
    simp only [wp, u, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg p)]
    exact mul_le_of_le_one_right (Real.log_natCast_nonneg p) (hc _)
  have hu_sum : ∑ p ∈ P, u p ≤ 1.04 * (2 : ℝ) ^ L := theta_BL_le (by omega)
  have hwp_sum : ‖∑ p ∈ P, wp p‖ ≤ 1.04 * (2 : ℝ) ^ L :=
    (norm_sum_le _ _).trans ((sum_le_sum hwu).trans hu_sum)
  have hfactor : DeltaC L ℓ c β =
      ‖∑ p ∈ P, wp p * ee (β * (Zs D p + Zs R p)) -
        (Real.cos (Real.pi * β) : ℂ) ^ (ℓ - 1) * ∑ p ∈ P, wp p‖ := by
    unfold DeltaC
    have h1 : Psi L ℓ c β - ee (β * (((ℓ : ℝ) + 1) / 2)) * (Real.cos (Real.pi * β) : ℂ) ^ (ℓ - 1) * Theta L ℓ c =
        ee (β * (((ℓ : ℝ) + 1) / 2)) *
          (∑ p ∈ P, wp p * ee (β * (Zs D p + Zs R p)) -
            (Real.cos (Real.pi * β) : ℂ) ^ (ℓ - 1) * ∑ p ∈ P, wp p) := by
      rw [mul_sub, mul_sum]
      congr 1
      · unfold Psi; apply sum_congr rfl; intro p hp
        have hs := s_mod_eq_Zs_57 (by omega : 1 ≤ ℓ) (hP_odd p hp) hD_sub
        rw [hs, mul_add, mul_add, ee_add, ee_add, mul_add, ee_add]
        simp only [wp]; ring
      · unfold Theta; unfold Psi
        have hth : ∑ p ∈ P, (Real.log (p : ℝ) : ℂ) * c (p / 2 ^ ℓ) * ee (0 * (s (p % 2 ^ ℓ) : ℝ)) =
            ∑ p ∈ P, wp p := sum_congr rfl fun p _ => by simp [wp, ee_zero]
        rw [hth]; ring
    rw [h1, norm_mul, norm_ee, one_mul]
  rw [hfactor]
  have hsplit3 : ∑ p ∈ P, wp p * ee (β * (Zs D p + Zs R p)) -
        (Real.cos (Real.pi * β) : ℂ) ^ (ℓ - 1) * ∑ p ∈ P, wp p =
      (∑ p ∈ P, wp p * (ee (β * (Zs D p + Zs R p)) - ee (β * Zs D p))) +
      (∑ p ∈ P, wp p * ee (β * Zs D p) - (Real.cos (Real.pi * β) : ℂ) ^ D.card * ∑ p ∈ P, wp p) +
      (((Real.cos (Real.pi * β) : ℂ) ^ D.card - (Real.cos (Real.pi * β) : ℂ) ^ (ℓ - 1)) * ∑ p ∈ P, wp p) := by
    have hsum_add : ∑ p ∈ P, wp p * (ee (β * (Zs D p + Zs R p)) - ee (β * Zs D p)) +
        ∑ p ∈ P, wp p * ee (β * Zs D p) = ∑ p ∈ P, wp p * ee (β * (Zs D p + Zs R p)) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun p _ => by ring
    linear_combination -hsum_add
  have hP1 : ‖∑ p ∈ P, wp p * (ee (β * (Zs D p + Zs R p)) - ee (β * Zs D p))‖ ≤
      Real.pi * (1801000 * (Real.logb 2 (L : ℝ)) ^ 2) * |β| * (1.04 * (2 : ℝ) ^ L) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ p ∈ P, ‖wp p * (ee (β * (Zs D p + Zs R p)) - ee (β * Zs D p))‖
        ≤ ∑ p ∈ P, u p * (Real.pi * (R.card : ℝ) * |β|) := by
          apply sum_le_sum; intro p hp
          have he : ee (β * (Zs D p + Zs R p)) - ee (β * Zs D p) =
              ee (β * Zs D p) * (ee (β * Zs R p) - 1) := by
            rw [mul_add, ee_add]; ring
          rw [he, ← mul_assoc, norm_mul, norm_mul, norm_ee, mul_one, norm_ee_sub_one]
          have hsin : 2 * |Real.sin (Real.pi * (β * Zs R p))| ≤ Real.pi * (R.card : ℝ) * |β| := by
            have h1 := Real.abs_sin_le_abs (x := Real.pi * (β * Zs R p))
            have hZR : |Zs R p| ≤ (R.card : ℝ) / 2 := by
              unfold Zs
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              calc ∑ j ∈ R, |(bit p j : ℝ) - 1 / 2|
                  ≤ ∑ _j ∈ R, (1 / 2 : ℝ) := sum_le_sum fun j _ => by
                    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (D5E34L.bit_le_one p j) with h | h <;> rw [h] <;> norm_num
                _ = (R.card : ℝ) / 2 := by rw [sum_const, nsmul_eq_mul]; ring
            have habs : |Real.pi * (β * Zs R p)| = Real.pi * |β| * |Zs R p| := by
              rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]; ring
            calc 2 * |Real.sin (Real.pi * (β * Zs R p))|
                ≤ 2 * |Real.pi * (β * Zs R p)| := by linarith
              _ = 2 * (Real.pi * |β| * |Zs R p|) := by rw [habs]
              _ ≤ 2 * (Real.pi * |β| * ((R.card : ℝ) / 2)) := by gcongr
              _ = Real.pi * (R.card : ℝ) * |β| := by ring
          exact mul_le_mul (hwu p hp) hsin (by positivity) (by linarith [norm_nonneg (wp p), hwu p hp])
      _ = Real.pi * (R.card : ℝ) * |β| * ∑ p ∈ P, u p := by rw [← sum_mul]; ring
      _ ≤ Real.pi * (1801000 * (Real.logb 2 (L : ℝ)) ^ 2) * |β| * (1.04 * (2 : ℝ) ^ L) := by
          have h1 : Real.pi * (R.card : ℝ) * |β| ≤ Real.pi * (1801000 * (Real.logb 2 (L : ℝ)) ^ 2) * |β| := by
            gcongr
          exact mul_le_mul h1 hu_sum (sum_nonneg fun p hp => by linarith [norm_nonneg (wp p), hwu p hp]) (by positivity)
  have hP3 : ‖((Real.cos (Real.pi * β) : ℂ) ^ D.card - (Real.cos (Real.pi * β) : ℂ) ^ (ℓ - 1)) * ∑ p ∈ P, wp p‖ ≤
      (1801000 * (Real.logb 2 (L : ℝ)) ^ 2) * (Real.pi * β) ^ 2 / 2 * (1.04 * (2 : ℝ) ^ L) := by
    rw [norm_mul]
    have hcos0 : 0 ≤ Real.cos (Real.pi * β) := Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith [(abs_le.1 (hβ.trans hβ0_lt.le)).1, Real.pi_pos],
       by nlinarith [(abs_le.1 (hβ.trans hβ0_lt.le)).2, Real.pi_pos]⟩
    have hcos1 : Real.cos (Real.pi * β) ≤ 1 := Real.cos_le_one _
    have hsub_eq : ℓ - 1 = D.card + R.card := by
      have h1 : R.card + D.card = (Ico 1 ℓ).card := Finset.card_sdiff_add_card_eq_card hD_sub
      rw [Nat.card_Ico] at h1; omega
    have hdiff : ‖(Real.cos (Real.pi * β) : ℂ) ^ D.card - (Real.cos (Real.pi * β) : ℂ) ^ (ℓ - 1)‖ ≤
        (R.card : ℝ) * (Real.pi * β) ^ 2 / 2 := by
      rw [show (Real.cos (Real.pi * β) : ℂ) ^ D.card - (Real.cos (Real.pi * β) : ℂ) ^ (ℓ - 1) =
        ((Real.cos (Real.pi * β) ^ D.card - Real.cos (Real.pi * β) ^ (ℓ - 1) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, hsub_eq, pow_add]
      have hnn : 0 ≤ Real.cos (Real.pi * β) ^ D.card - Real.cos (Real.pi * β) ^ D.card * Real.cos (Real.pi * β) ^ R.card := by
        have : Real.cos (Real.pi * β) ^ R.card ≤ 1 := pow_le_one₀ hcos0 hcos1
        nlinarith [pow_nonneg hcos0 D.card]
      rw [abs_of_nonneg hnn]
      have h1 : Real.cos (Real.pi * β) ^ D.card - Real.cos (Real.pi * β) ^ D.card * Real.cos (Real.pi * β) ^ R.card =
          Real.cos (Real.pi * β) ^ D.card * (1 - Real.cos (Real.pi * β) ^ R.card) := by ring
      rw [h1]
      have h2 := one_sub_pow_le_57 hcos0 hcos1 R.card
      have h3 : 1 - Real.cos (Real.pi * β) ≤ (Real.pi * β) ^ 2 / 2 := by
        linarith [Real.one_sub_sq_div_two_le_cos (x := Real.pi * β)]
      have h4 : 1 - Real.cos (Real.pi * β) ^ R.card ≤ (R.card : ℝ) * ((Real.pi * β) ^ 2 / 2) :=
        h2.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
      have h5 : Real.cos (Real.pi * β) ^ D.card ≤ 1 := pow_le_one₀ hcos0 hcos1
      calc _ ≤ 1 * ((R.card : ℝ) * ((Real.pi * β) ^ 2 / 2)) :=
            mul_le_mul h5 h4 (by linarith [pow_le_one₀ hcos0 hcos1 (n := R.card)]) zero_le_one
        _ = (R.card : ℝ) * (Real.pi * β) ^ 2 / 2 := by ring
    exact mul_le_mul (hdiff.trans (by gcongr)) hwp_sum (norm_nonneg _) (by positivity)
  have hP2 : ‖∑ p ∈ P, wp p * ee (β * Zs D p) - (Real.cos (Real.pi * β) : ℂ) ^ D.card * ∑ p ∈ P, wp p‖ ≤
      6 * (2 : ℝ) ^ L / (L : ℝ) := by
    set η : ℕ → ℝ := fun k => (ℓ : ℝ) ^ k * (60 * (L : ℝ) ^ 3 * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2)) with hη_def
    have hη_nn : ∀ k, 0 ≤ η k := fun k => by positivity
    have hη_mono : Monotone η := fun a b hab => by
      dsimp only [η]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ ℓ)) hab) (by positivity)
    have hwalsh : ∀ (c' : ℕ → ℂ), (∀ t, ‖c' t‖ ≤ 1) → ∀ J ⊆ D, J.Nonempty →
        ‖∑ p ∈ P, ((Real.log (p : ℝ) : ℂ) * c' (p / 2 ^ ℓ)) * (rJ J p : ℂ)‖ ≤ η J.card := by
      intro c' hc' J hJ hne
      have hW := D5E34L.walsh_correl hc' (L := L) (w := w) (ℓ := ℓ) (by omega) hw2 hwL hℓ_ge_half hℓ2 J hJ hne
      have herr := prime_power_err_le (L := L) (by omega)
        (fun n => c' (n / 2 ^ ℓ) * (rJ J n : ℂ))
        (fun n => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_rJ, mul_one]; exact hc' _)
      have heq1 : ∑ n ∈ Ioc (2 ^ (L - 1)) (2 ^ L),
            (ArithmeticFunction.vonMangoldt n : ℂ) * (c' (n / 2 ^ ℓ) * (rJ J n : ℂ)) =
          ∑ n ∈ Ioc (2 ^ (L - 1)) (2 ^ L),
            ((ArithmeticFunction.vonMangoldt n : ℂ) * c' (n / 2 ^ ℓ)) * (rJ J n : ℂ) :=
        sum_congr rfl fun n _ => by ring
      have heq2 : ∑ p ∈ P, (Real.log (p : ℝ) : ℂ) * (c' (p / 2 ^ ℓ) * (rJ J p : ℂ)) =
          ∑ p ∈ P, ((Real.log (p : ℝ) : ℂ) * c' (p / 2 ^ ℓ)) * (rJ J p : ℂ) :=
        sum_congr rfl fun p _ => by ring
      rw [heq1, heq2] at herr
      have htri : ‖∑ p ∈ P, ((Real.log (p : ℝ) : ℂ) * c' (p / 2 ^ ℓ)) * (rJ J p : ℂ)‖ ≤
          (ℓ : ℝ) ^ J.card * (30 * (L : ℝ) ^ 3 * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2)) +
          2 * (L : ℝ) * (2 : ℝ) ^ ((L : ℝ) / 2) := by
        have := norm_sub_le (∑ n ∈ Ioc (2 ^ (L - 1)) (2 ^ L),
            ((ArithmeticFunction.vonMangoldt n : ℂ) * c' (n / 2 ^ ℓ)) * (rJ J n : ℂ))
          (∑ n ∈ Ioc (2 ^ (L - 1)) (2 ^ L),
            ((ArithmeticFunction.vonMangoldt n : ℂ) * c' (n / 2 ^ ℓ)) * (rJ J n : ℂ) -
            ∑ p ∈ P, ((Real.log (p : ℝ) : ℂ) * c' (p / 2 ^ ℓ)) * (rJ J p : ℂ))
        simp only [sub_sub_cancel] at this; linarith
      refine htri.trans ?_
      have hpp : 2 * (L : ℝ) * (2 : ℝ) ^ ((L : ℝ) / 2) ≤
          (ℓ : ℝ) ^ J.card * (30 * (L : ℝ) ^ 3 * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2)) := by
        have h1 : (2 : ℝ) ^ ((L : ℝ) / 2) ≤ (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hwL])
        have h2 : (1 : ℝ) ≤ (ℓ : ℝ) ^ J.card := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ ℓ))
        have h3 : 2 * (L : ℝ) ≤ 30 * (L : ℝ) ^ 3 := by
          have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
          have hLsq : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
          nlinarith
        calc 2 * (L : ℝ) * (2 : ℝ) ^ ((L : ℝ) / 2)
            ≤ 1 * (30 * (L : ℝ) ^ 3 * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2)) := by
              rw [one_mul]; exact mul_le_mul h3 h1 (by positivity) (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)
      dsimp only [η]; linarith
    set K' : ℕ := ⌊71000 * Real.logb 2 (L : ℝ)⌋₊ with hK'_def
    set K : ℕ := 2 * K' with hK_def
    set t : ℝ := 4 * Real.pi * beta0 L with ht_def
    have ht_pos : 0 < t := by positivity
    have hwu_all : ∀ n : ℕ, ‖wp n‖ ≤ u n := fun n => by
      simp only [wp, u, norm_mul, Complex.norm_real]
      have hln : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
      rw [Real.norm_of_nonneg hln]
      exact mul_le_of_le_one_right hln (hc _)
    have hmm := D5E34L.moment_method (lam0 := ℓ) (by omega) hD_sub P wp u hwu_all η hη_nn hη_mono K'
      (fun J hJ hne _ => hwalsh c hc J hJ hne)
      (fun J hJ hne _ => by
        have h1 := hwalsh (fun _ => 1) (fun _ => by simp) J hJ hne
        simpa only [mul_one] using h1)
      β ht_pos
    rw [← hK_def] at hmm
    refine hmm.trans ?_
    have h2piβ_le : 2 * Real.pi * |β| ≤ 1 := by
      have : Real.pi < 3.15 := Real.pi_lt_d2
      nlinarith [hβ, hβ0_lt]
    have hD_le_L : (D.card : ℝ) / 2 ≤ (L : ℝ) := by
      have h1 : D.card ≤ ℓ := (Finset.card_le_card hD_sub).trans (by rw [Nat.card_Ico]; omega)
      have : (D.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast h1.trans (by omega)
      linarith
    have hK_le : (K : ℝ) ≤ 142000 * Real.logb 2 (L : ℝ) := by
      have h1 : (K' : ℝ) ≤ 71000 * Real.logb 2 (L : ℝ) := Nat.floor_le (by positivity)
      rw [hK_def]; push_cast; linarith
    have hK_ge : 142000 * Real.logb 2 (L : ℝ) - 2 ≤ (K : ℝ) := by
      have h1 : 71000 * Real.logb 2 (L : ℝ) - 1 < (K' : ℝ) := by
        have := Nat.lt_floor_add_one (71000 * Real.logb 2 (L : ℝ)); linarith
      rw [hK_def]; push_cast; linarith
    have hwalsh_term : ∀ k ≤ K,
        (2 * Real.pi * |β|) ^ k / (k ! : ℝ) * (((D.card : ℝ) / 2) ^ k * η k) ≤
        (L : ℝ) ^ (2 * K) * (60 * (L : ℝ) ^ 3 * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2)) := by
      intro k hk
      have h1 : (2 * Real.pi * |β|) ^ k / (k ! : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact (pow_le_one₀ (by positivity) h2piβ_le).trans (by exact_mod_cast Nat.factorial_pos k)
      have h2 : ((D.card : ℝ) / 2) ^ k * (ℓ : ℝ) ^ k ≤ (L : ℝ) ^ (2 * K) := by
        calc ((D.card : ℝ) / 2) ^ k * (ℓ : ℝ) ^ k
            ≤ (L : ℝ) ^ k * (L : ℝ) ^ k :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) hD_le_L k)
                (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : ℓ ≤ L)) k)
                (by positivity) (by positivity)
          _ = (L : ℝ) ^ (2 * k) := by rw [← pow_add, two_mul]
          _ ≤ (L : ℝ) ^ (2 * K) := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ L)) (by omega)
      have hB_nn : 0 ≤ 60 * (L : ℝ) ^ 3 * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2) := by positivity
      dsimp only [η]
      calc (2 * Real.pi * |β|) ^ k / (k ! : ℝ) * (((D.card : ℝ) / 2) ^ k * ((ℓ : ℝ) ^ k * (60 * (L : ℝ) ^ 3 * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2))))
          ≤ 1 * (((D.card : ℝ) / 2) ^ k * ((ℓ : ℝ) ^ k * (60 * (L : ℝ) ^ 3 * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2)))) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (((D.card : ℝ) / 2) ^ k * (ℓ : ℝ) ^ k) * (60 * (L : ℝ) ^ 3 * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2)) := by ring
        _ ≤ (L : ℝ) ^ (2 * K) * (60 * (L : ℝ) ^ 3 * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right h2 hB_nn
    have hWalsh_tot :
        ∑ k ∈ range K, (2 * Real.pi * |β|) ^ k / (k ! : ℝ) * (((D.card : ℝ) / 2) ^ k * η k) +
        (2 * Real.pi * |β|) ^ K / (K ! : ℝ) * (((D.card : ℝ) / 2) ^ K * η K) ≤
        (2 : ℝ) ^ L / (L : ℝ) := by
      have hsum := sum_le_sum fun k hk => hwalsh_term k (mem_range.1 hk).le
      rw [sum_const, card_range, nsmul_eq_mul] at hsum
      have hlast := hwalsh_term K le_rfl
      have htot : ((K : ℝ) + 1) * ((L : ℝ) ^ (2 * K) * (60 * (L : ℝ) ^ 3 * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2))) ≤
          (2 : ℝ) ^ L / (L : ℝ) := by
        have hK1 : ((K : ℝ) + 1) * (60 * (L : ℝ) ^ 3) * (L : ℝ) ≤ (L : ℝ) ^ 6 := by
          have hK_lt : (K : ℝ) + 1 ≤ (L : ℝ) / 60 := by nlinarith
          have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
          calc ((K : ℝ) + 1) * (60 * (L : ℝ) ^ 3) * (L : ℝ)
              ≤ ((L : ℝ) / 60) * (60 * (L : ℝ) ^ 3) * (L : ℝ) := by
                have : 0 ≤ (60 * (L : ℝ) ^ 3) * (L : ℝ) := by positivity
                nlinarith
            _ = (L : ℝ) ^ 5 := by ring
            _ ≤ (L : ℝ) ^ 6 := by
                have : 0 ≤ (L : ℝ) ^ 5 := by positivity
                rw [show (L : ℝ) ^ 6 = (L : ℝ) ^ 5 * (L : ℝ) by ring]; nlinarith
        rw [le_div_iff₀ hLpos]
        have hLpow : (L : ℝ) ^ (2 * K) * (L : ℝ) ^ 6 = (2 : ℝ) ^ (((2 * (K : ℝ) + 6) * Real.logb 2 (L : ℝ))) := by
          rw [← pow_add, ← Real.rpow_natCast, mul_comm (2 * (K : ℝ) + 6), Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) hLpos]; push_cast; rfl
        have hexp : (2 * (K : ℝ) + 6) * Real.logb 2 (L : ℝ) ≤ (w : ℝ) / 2 := by nlinarith
        have hrpow : (2 : ℝ) ^ ((2 * (K : ℝ) + 6) * Real.logb 2 (L : ℝ)) * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2) ≤
            (2 : ℝ) ^ L := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast (2 : ℝ) L]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        calc ((K : ℝ) + 1) * ((L : ℝ) ^ (2 * K) * (60 * (L : ℝ) ^ 3 * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2))) * (L : ℝ)
            = (((K : ℝ) + 1) * (60 * (L : ℝ) ^ 3) * (L : ℝ)) * ((L : ℝ) ^ (2 * K) * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2)) := by ring
          _ ≤ (L : ℝ) ^ 6 * ((L : ℝ) ^ (2 * K) * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_right hK1 (by positivity)
          _ = ((L : ℝ) ^ (2 * K) * (L : ℝ) ^ 6) * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2) := by ring
          _ ≤ (2 : ℝ) ^ L := by rw [hLpow]; exact hrpow
      linarith
    have hTail :
        (2 * Real.pi * |β|) ^ K / (K ! : ℝ) *
          ((∑ n ∈ P, u n + ‖∑ n ∈ P, wp n‖) * (2 * ((K ! : ℝ) / t ^ K) * Real.cosh (t / 2) ^ D.card)) ≤
        5 * (2 : ℝ) ^ L / (L : ℝ) := by
      have hKfac : (K ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero K)
      have htK : t ^ K ≠ 0 := pow_ne_zero K ht_pos.ne'
      set S_u := ∑ n ∈ P, u n + ‖∑ n ∈ P, wp n‖
      set C_ch := Real.cosh (t / 2) ^ D.card
      have hsimp : (2 * Real.pi * |β|) ^ K / (K ! : ℝ) * (S_u * (2 * ((K ! : ℝ) / t ^ K) * C_ch)) =
          2 * S_u * ((2 * Real.pi * |β| / t) ^ K * C_ch) := by
        rw [div_pow]; field_simp [hKfac, htK]
      rw [hsimp]
      have hrat : 2 * Real.pi * |β| / t ≤ 1 / 2 := by
        rw [ht_def, div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left hβ (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        linarith
      have hcosh : C_ch ≤ Real.exp ((L : ℝ) * t ^ 2 / 8) := by
        have hc1 := Real.cosh_le_exp_half_sq (t / 2)
        calc C_ch
            ≤ (Real.exp ((t / 2) ^ 2 / 2)) ^ D.card := pow_le_pow_left₀ (Real.cosh_pos _).le hc1 _
          _ = Real.exp ((D.card : ℝ) * ((t / 2) ^ 2 / 2)) := by rw [← Real.exp_natCast_mul]
          _ ≤ Real.exp ((L : ℝ) * t ^ 2 / 8) := by
              apply Real.exp_le_exp.2
              have h1 : (D.card : ℝ) ≤ (L : ℝ) := by
                have := (Finset.card_le_card hD_sub).trans (by rw [Nat.card_Ico]; omega : (Ico 1 ℓ).card ≤ L)
                exact_mod_cast this
              have h2 : (t / 2) ^ 2 / 2 = t ^ 2 / 8 := by ring
              rw [h2]; nlinarith [sq_nonneg t]
      have htsq : (L : ℝ) * t ^ 2 / 8 ≤ 97000 * Real.logb 2 (L : ℝ) := by
        have hβ0sq : beta0 L ^ 2 = 4900 * Real.logb 2 (L : ℝ) / (L : ℝ) := by
          unfold beta0
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
        have h1 : (L : ℝ) * t ^ 2 / 8 = 2 * Real.pi ^ 2 * (L : ℝ) * beta0 L ^ 2 := by rw [ht_def]; ring
        rw [h1, hβ0sq]
        have h2 : 2 * Real.pi ^ 2 * (L : ℝ) * (4900 * Real.logb 2 (L : ℝ) / (L : ℝ)) =
            9800 * Real.pi ^ 2 * Real.logb 2 (L : ℝ) := by
          have : (L : ℝ) ≠ 0 := hLpos.ne'
          field_simp; ring
        rw [h2]
        have hpi2 : Real.pi ^ 2 < 9.87 := by nlinarith [Real.pi_pos]
        nlinarith
      have hprod_le : (2 * Real.pi * |β| / t) ^ K * C_ch ≤ 1 / (L : ℝ) := by
        calc (2 * Real.pi * |β| / t) ^ K * C_ch
            ≤ (1 / 2 : ℝ) ^ K * Real.exp (97000 * Real.logb 2 (L : ℝ)) :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) hrat K) (hcosh.trans (Real.exp_le_exp.2 htsq))
                (by positivity) (by positivity)
          _ = Real.exp (97000 * Real.logb 2 (L : ℝ) - (K : ℝ) * Real.log 2) := by
              rw [one_div, inv_pow, ← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ K),
                Real.log_pow, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-Real.log (L : ℝ)) := by
              apply Real.exp_le_exp.2
              have hlog2_gt : 0.693 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
              have hlog_le : Real.log (L : ℝ) ≤ Real.logb 2 (L : ℝ) := by
                rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
                have : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
                nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ L by exact_mod_cast (by omega : 1 ≤ L))]
              nlinarith
          _ = 1 / (L : ℝ) := by rw [Real.exp_neg, Real.exp_log hLpos, one_div]
      calc 2 * S_u * ((2 * Real.pi * |β| / t) ^ K * C_ch)
          ≤ 2 * (1.04 * (2 : ℝ) ^ L + 1.04 * (2 : ℝ) ^ L) * (1 / (L : ℝ)) :=
            mul_le_mul (by linarith) hprod_le (by positivity) (by positivity)
        _ ≤ 5 * (2 : ℝ) ^ L / (L : ℝ) := by
            have : 0 ≤ (2 : ℝ) ^ L / (L : ℝ) := by positivity
            linarith [show 2 * (1.04 * (2 : ℝ) ^ L + 1.04 * (2 : ℝ) ^ L) * (1 / (L : ℝ)) =
              4.16 * ((2 : ℝ) ^ L / (L : ℝ)) by ring,
              show 5 * (2 : ℝ) ^ L / (L : ℝ) = 5 * ((2 : ℝ) ^ L / (L : ℝ)) by ring]
    rw [mul_add]
    linarith [show (2 : ℝ) ^ L / (L : ℝ) + 5 * (2 : ℝ) ^ L / (L : ℝ) = 6 * (2 : ℝ) ^ L / (L : ℝ) by ring]
  rw [hsplit3]
  have h1 := norm_add_le
    ((∑ p ∈ P, wp p * (ee (β * (Zs D p + Zs R p)) - ee (β * Zs D p))) +
      (∑ p ∈ P, wp p * ee (β * Zs D p) - (Real.cos (Real.pi * β) : ℂ) ^ D.card * ∑ p ∈ P, wp p))
    (((Real.cos (Real.pi * β) : ℂ) ^ D.card - (Real.cos (Real.pi * β) : ℂ) ^ (ℓ - 1)) * ∑ p ∈ P, wp p)
  have h2 := norm_add_le
    (∑ p ∈ P, wp p * (ee (β * (Zs D p + Zs R p)) - ee (β * Zs D p)))
    (∑ p ∈ P, wp p * ee (β * Zs D p) - (Real.cos (Real.pi * β) : ℂ) ^ D.card * ∑ p ∈ P, wp p)
  linarith

/-- **Proposition `prop:bot57-rerun`, part 2 (`thm:e34-L` for `0.57 L ≤ ℓ ≤ L - 7`)**:
unconditionally, for all `L ≥ 10^11`, `0.57 L ≤ ℓ ≤ L - 7`, `‖c t‖ ≤ 1`, and any `k : ℕ → ℤ`. -/
theorem thm_e34_L_57 {L ℓ : ℕ} (hL : 10 ^ 11 ≤ L)
    (hℓ1 : (57 : ℝ) / 100 * (L : ℝ) ≤ (ℓ : ℝ)) (hℓ2 : ℓ + 7 ≤ L)
    {c : ℕ → ℂ} (hc : ∀ t, ‖c t‖ ≤ 1) (k : ℕ → ℤ) :
    let A := L - ℓ
    ‖∑ t ∈ Ico (2 ^ (A - 1)) (2 ^ A),
      c t * ((Ht ℓ t (k t) : ℂ) - (b_ell ℓ (k t) : ℂ) * (thetaI ℓ t : ℂ))‖ ≤
      EL L * (2 : ℝ) ^ L := by
  intro A
  set cβ : ℝ → ℕ → ℂ := fun β t => c t * ee (-(β * (k t : ℝ)))
  have hcβ : ∀ β t, ‖cβ β t‖ ≤ 1 := fun β t => by
    simp only [cβ, norm_mul, norm_ee, mul_one]; exact hc t
  have hℓ1_nat : 1 ≤ ℓ := by
    have hLr : (10 ^ 11 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have : (1 : ℝ) ≤ (ℓ : ℝ) := by linarith
    exact_mod_cast this
  rw [target_eq_integral (by omega) hℓ1_nat (by omega) c k]
  set F : ℝ → ℂ := fun β =>
    Psi L ℓ (cβ β) β - ee (β * (((ℓ : ℝ) + 1) / 2)) * (Real.cos (Real.pi * β) : ℂ) ^ (ℓ - 1) * Theta L ℓ (cβ β)
  have hF_cont : Continuous F := by
    dsimp only [F, Theta, Psi, cβ]
    refine (continuous_finsetSum _ fun p _ => ?_).sub ?_
    · exact (continuous_const.mul (continuous_const.mul (UstarBlock.cont_ee.comp (continuous_id.mul continuous_const).neg))).mul
        (UstarBlock.cont_ee.comp (continuous_id.mul continuous_const))
    · refine ((UstarBlock.cont_ee.comp (continuous_id.mul continuous_const)).mul
        ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))).pow _)).mul ?_
      exact continuous_finsetSum _ fun p _ =>
        (continuous_const.mul (continuous_const.mul (UstarBlock.cont_ee.comp (continuous_id.mul continuous_const).neg))).mul continuous_const
  set b0 := beta0 L
  have hb0_pos : 0 < b0 := beta0_pos_57 hL
  have hb0_lt : b0 < 1 / 20 := beta0_lt_1_div_20_57 hL
  have hsplit : ∫ β in (-1 / 2 : ℝ)..(1 / 2), F β =
      (∫ β in (-1 / 2 : ℝ)..(-b0), F β) +
      (∫ β in (-b0)..b0, F β) +
      (∫ β in b0..(1 / 2 : ℝ), F β) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hF_cont.intervalIntegrable (-1 / 2) (-b0)) (hF_cont.intervalIntegrable (-b0) b0)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hF_cont.intervalIntegrable (-1 / 2) b0) (hF_cont.intervalIntegrable b0 (1 / 2))
    rw [← h1] at h2; exact h2.symm
  rw [hsplit]
  have hLpos : (0 : ℝ) < L := by positivity
  have hlog_ge : 36 ≤ Real.logb 2 (L : ℝ) := logb2_ge_36_57 hL
  have hleft : ‖∫ β in (-1 / 2 : ℝ)..(-b0), F β‖ ≤ 1003 * (2 : ℝ) ^ L / (L : ℝ) * (1 / 2 - b0) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1 / 2) (b := -b0)
      (C := 1003 * (2 : ℝ) ^ L / (L : ℝ)) (f := F) fun β hβ => by
        rw [Set.uIoc_of_le (by linarith)] at hβ
        exact delta_large_beta_57 hL hℓ1 hℓ2 (hcβ β) (by rw [abs_of_neg (by linarith [hβ.2])]; linarith [hβ.2])
          (abs_le.2 ⟨by linarith [hβ.1], by linarith [hβ.2]⟩)
    rw [show |-b0 - -1 / 2| = 1 / 2 - b0 by rw [abs_of_nonneg (by linarith)]; ring] at h
    exact h
  have hright : ‖∫ β in b0..(1 / 2 : ℝ), F β‖ ≤ 1003 * (2 : ℝ) ^ L / (L : ℝ) * (1 / 2 - b0) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := b0) (b := 1 / 2)
      (C := 1003 * (2 : ℝ) ^ L / (L : ℝ)) (f := F) fun β hβ => by
        rw [Set.uIoc_of_le (by linarith)] at hβ
        exact delta_large_beta_57 hL hℓ1 hℓ2 (hcβ β) (by rw [abs_of_pos (by linarith [hβ.1])]; linarith [hβ.1])
          (abs_le.2 ⟨by linarith [hβ.1], by linarith [hβ.2]⟩)
    rw [show |1 / 2 - b0| = 1 / 2 - b0 by rw [abs_of_nonneg (by linarith)]] at h
    exact h
  set M1 : ℝ := Real.pi * (1801000 * (Real.logb 2 (L : ℝ)) ^ 2) * (1.04 * (2 : ℝ) ^ L)
  set M2 : ℝ := (1801000 * (Real.logb 2 (L : ℝ)) ^ 2) * Real.pi ^ 2 / 2 * (1.04 * (2 : ℝ) ^ L)
  set M0 : ℝ := 6 * (2 : ℝ) ^ L / (L : ℝ)
  have hmid : ‖∫ β in (-b0)..b0, F β‖ ≤ M1 * b0 ^ 2 + M2 * (2 / 3 * b0 ^ 3) + M0 * (2 * b0) := by
    have hbound : ∀ β ∈ Set.Ioc (-b0) b0, ‖F β‖ ≤ M1 * |β| + M2 * β ^ 2 + M0 := by
      intro β hβ
      have h := delta_small_beta_57 hL hℓ1 hℓ2 (hcβ β) (abs_le.2 ⟨by linarith [hβ.1], hβ.2⟩)
      unfold DeltaC at h
      calc ‖F β‖ ≤ _ := h
        _ = M1 * |β| + M2 * β ^ 2 + M0 := by simp only [M1, M2, M0]; ring
    have hg_cont : Continuous (fun β : ℝ => M1 * |β| + M2 * β ^ 2 + M0) :=
      ((continuous_const.mul continuous_abs).add (continuous_const.mul (continuous_pow 2))).add continuous_const
    have hle := intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Filter.Eventually.of_forall hbound) (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-b0) b0)
    refine hle.trans (le_of_eq ?_)
    have hint_abs : ∫ β in (-b0)..b0, |β| = b0 ^ 2 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (continuous_abs.intervalIntegrable (μ := MeasureTheory.volume) (-b0) 0)
        (continuous_abs.intervalIntegrable (μ := MeasureTheory.volume) 0 b0)]
      have h1 : ∫ β in (-b0)..0, |β| = ∫ β in (-b0)..0, (-β) := by
        apply intervalIntegral.integral_congr; intro β hβ
        rw [Set.uIcc_of_le (by linarith)] at hβ; exact abs_of_nonpos hβ.2
      have h2 : ∫ β in (0 : ℝ)..b0, |β| = ∫ β in (0 : ℝ)..b0, β := by
        apply intervalIntegral.integral_congr; intro β hβ
        rw [Set.uIcc_of_le (by linarith)] at hβ; exact abs_of_nonneg hβ.1
      rw [h1, h2, intervalIntegral.integral_neg, integral_id, integral_id]; ring
    have hint_sq : ∫ β in (-b0)..b0, β ^ 2 = 2 / 3 * b0 ^ 3 := by
      rw [integral_pow]; ring
    have hint_c : ∫ _β in (-b0)..b0, M0 = M0 * (2 * b0) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hi1 : IntervalIntegrable (fun β : ℝ => M1 * |β|) MeasureTheory.volume (-b0) b0 :=
      (continuous_const.mul continuous_abs).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun β : ℝ => M2 * β ^ 2) MeasureTheory.volume (-b0) b0 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    have hi0 : IntervalIntegrable (fun _β : ℝ => M0) MeasureTheory.volume (-b0) b0 :=
      continuous_const.intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hi1.add hi2) hi0,
        intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hint_abs, hint_sq, hint_c]
  have htri1 := norm_add_le
    ((∫ β in (-1 / 2 : ℝ)..(-b0), F β) + ∫ β in (-b0)..b0, F β)
    (∫ β in b0..(1 / 2 : ℝ), F β)
  have htri2 := norm_add_le
    (∫ β in (-1 / 2 : ℝ)..(-b0), F β)
    (∫ β in (-b0)..b0, F β)
  have hb0sq : b0 ^ 2 = 4900 * Real.logb 2 (L : ℝ) / (L : ℝ) := by
    simp only [b0, beta0]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have h2L : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  set U : ℝ := Real.logb 2 (L : ℝ) ^ 3 / (L : ℝ) * (2 : ℝ) ^ L
  have hU_nn : 0 ≤ U := by positivity
  have hM1 : M1 * b0 ^ 2 ≤ 3e10 * U := by
    rw [hb0sq]; simp only [M1, U]
    have hrew : Real.pi * (1801000 * Real.logb 2 (L : ℝ) ^ 2) * (1.04 * (2 : ℝ) ^ L) *
        (4900 * Real.logb 2 (L : ℝ) / (L : ℝ)) =
        (Real.pi * 1801000 * 1.04 * 4900) * (Real.logb 2 (L : ℝ) ^ 3 / (L : ℝ) * (2 : ℝ) ^ L) := by ring
    rw [hrew]
    have hcoeff : Real.pi * 1801000 * 1.04 * 4900 ≤ 3e10 := by nlinarith
    exact mul_le_mul_of_nonneg_right hcoeff hU_nn
  have hM2 : M2 * (2 / 3 * b0 ^ 3) ≤ 3e9 * U := by
    have hb03 : b0 ^ 3 = b0 * b0 ^ 2 := by ring
    rw [hb03, hb0sq]; simp only [M2, U]
    have hrew : 1801000 * Real.logb 2 (L : ℝ) ^ 2 * Real.pi ^ 2 / 2 * (1.04 * (2 : ℝ) ^ L) *
        (2 / 3 * (b0 * (4900 * Real.logb 2 (L : ℝ) / (L : ℝ)))) =
        (1801000 * Real.pi ^ 2 / 3 * 1.04 * 4900 * b0) *
          (Real.logb 2 (L : ℝ) ^ 3 / (L : ℝ) * (2 : ℝ) ^ L) := by ring
    rw [hrew]
    have hpi2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos]
    have hcoeff : 1801000 * Real.pi ^ 2 / 3 * 1.04 * 4900 * b0 ≤ 3e9 := by nlinarith
    exact mul_le_mul_of_nonneg_right hcoeff hU_nn
  have hrest : 1003 * (2 : ℝ) ^ L / (L : ℝ) * (1 / 2 - b0) +
      1003 * (2 : ℝ) ^ L / (L : ℝ) * (1 / 2 - b0) + M0 * (2 * b0) ≤
      2000 * U := by
    simp only [M0, U]
    have hlog3 : 1 ≤ Real.logb 2 (L : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    have hnn : 0 ≤ (2 : ℝ) ^ L / (L : ℝ) := by positivity
    have h1 : 1003 * (2 : ℝ) ^ L / (L : ℝ) * (1 / 2 - b0) +
        1003 * (2 : ℝ) ^ L / (L : ℝ) * (1 / 2 - b0) + 6 * (2 : ℝ) ^ L / (L : ℝ) * (2 * b0) =
        (1003 - 1994 * b0) * ((2 : ℝ) ^ L / (L : ℝ)) := by ring
    have h2 : 2000 * (Real.logb 2 (L : ℝ) ^ 3 / (L : ℝ) * (2 : ℝ) ^ L) =
        (2000 * Real.logb 2 (L : ℝ) ^ 3) * ((2 : ℝ) ^ L / (L : ℝ)) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right (by linarith) hnn
  have hEL_eq : EL L * (2 : ℝ) ^ L = 3e11 * U := by unfold EL; simp only [U]; ring
  rw [hEL_eq]; linarith

/-! ## Part 2: Lemma `lem:bot57-avg` (mean-square short-interval prime bound) -/

/-- **Named published input (`[SV77, Hux72]`)**: Mean-square short-interval prime bound of
Saffari–Vaughan (1977, *On the fractional parts of x/n and related sequences. II*, Ann. Inst.
Fourier 27, 1–30) combined with Huxley's zero-density estimate (1972, Invent. Math. 15,
164–170), in discrete block form on `t ∈ [M, 2M)` for interval length `H ≥ (MH)^{1/6 + ε}`:
`∑_{M ≤ t < 2M} (ψ((t+1)H) - ψ(tH) - H)² ≤ C · H · (M H) / (log(M H))²`. -/
def SaffariVaughan1977_Huxley1972 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (X₀ C : ℝ), 0 < X₀ ∧ 0 < C ∧
    ∀ (H M : ℕ), 1 ≤ M → X₀ ≤ ((M * H : ℕ) : ℝ) →
      (((M * H : ℕ) : ℝ) ^ ((1 : ℝ) / 6 + ε)) ≤ (H : ℝ) → (H : ℝ) ≤ ((M * H : ℕ) : ℝ) →
      ∑ t ∈ Ico M (2 * M),
        (Chebyshev.psi (((t + 1) * H : ℕ) : ℝ) - Chebyshev.psi ((t * H : ℕ) : ℝ) - (H : ℝ)) ^ 2 ≤
        C * (H : ℝ) * ((M * H : ℕ) : ℝ) / (Real.log ((M * H : ℕ) : ℝ)) ^ 2

/-- Elementary central binomial upper bound: `(2n + 1) * C(2n, n)² ≤ 16^n`. -/
lemma choose_central_sq_le (n : ℕ) :
    (2 * n + 1) * ((2 * n).choose n) ^ 2 ≤ 16 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hrec : (n + 1) * (2 * (n + 1)).choose (n + 1) =
        2 * (2 * n + 1) * (2 * n).choose n := by
      have h2n : 2 * (n + 1) = 2 * n + 2 := by ring
      rw [h2n]
      have hsym : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := by
        have := Nat.choose_symm (by omega : n ≤ 2 * n + 1)
        have hsub : 2 * n + 1 - n = n + 1 := by omega
        rwa [hsub] at this
      have htop : (2 * n + 2).choose (n + 1) = 2 * (2 * n + 1).choose n := by
        rw [Nat.choose_succ_succ, hsym]; ring
      rw [htop]
      cases n with
      | zero => norm_num
      | succ k =>
        have h1 : (2 * (k + 1) + 1).choose (k + 1) =
            (2 * (k + 1)).choose k + (2 * (k + 1)).choose (k + 1) :=
          Nat.choose_succ_succ (2 * (k + 1)) k
        have h2 : (2 * (k + 1)).choose (k + 1) * (k + 1) =
            (2 * (k + 1)).choose k * (k + 2) := by
          have := Nat.choose_succ_right_eq (2 * (k + 1)) k
          have hsub : 2 * (k + 1) - k = k + 2 := by omega
          rwa [hsub] at this
        rw [h1]; nlinarith
    have hsq : (n + 1) ^ 2 * ((2 * (n + 1)).choose (n + 1)) ^ 2 =
        4 * (2 * n + 1) ^ 2 * ((2 * n).choose n) ^ 2 := by
      calc (n + 1) ^ 2 * ((2 * (n + 1)).choose (n + 1)) ^ 2
          = ((n + 1) * (2 * (n + 1)).choose (n + 1)) ^ 2 := by ring
        _ = (2 * (2 * n + 1) * (2 * n).choose n) ^ 2 := by rw [hrec]
        _ = 4 * (2 * n + 1) ^ 2 * ((2 * n).choose n) ^ 2 := by ring
    have hpoly : (2 * (n + 1) + 1) * (2 * n + 1) ≤ 4 * (n + 1) ^ 2 := by nlinarith
    have hstep : (n + 1) ^ 2 * ((2 * (n + 1) + 1) * ((2 * (n + 1)).choose (n + 1)) ^ 2) ≤
        (n + 1) ^ 2 * 16 ^ (n + 1) := by
      calc (n + 1) ^ 2 * ((2 * (n + 1) + 1) * ((2 * (n + 1)).choose (n + 1)) ^ 2)
          = (2 * (n + 1) + 1) * ((n + 1) ^ 2 * ((2 * (n + 1)).choose (n + 1)) ^ 2) := by ring
        _ = 4 * ((2 * (n + 1) + 1) * (2 * n + 1)) * ((2 * n + 1) * ((2 * n).choose n) ^ 2) := by
            rw [hsq]; ring
        _ ≤ 4 * (4 * (n + 1) ^ 2) * 16 ^ n :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 hpoly) ih
        _ = (n + 1) ^ 2 * 16 ^ (n + 1) := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hstep (by positivity)

/-- `b_ell ℓ k ≤ 2 / √ℓ` for every `ℓ ≥ 1` and `k : ℤ`. -/
lemma b_ell_upper {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (k : ℤ) :
    b_ell ℓ k ≤ 2 / Real.sqrt (ℓ : ℝ) := by
  unfold b_ell
  split_ifs with hk
  · set m := ℓ - 1
    have hle_mid : m.choose (k - 1).toNat ≤ m.choose (m / 2) := Nat.choose_le_middle _ m
    have hmid_le : (m.choose (m / 2) : ℝ) / (2 : ℝ) ^ m ≤ 2 / Real.sqrt ((m : ℝ) + 1) := by
      rcases Nat.even_or_odd m with ⟨n, hn⟩ | ⟨n, hn⟩
      · have hm : m = 2 * n := by omega
        rw [hm]
        have hdiv : 2 * n / 2 = n := by omega
        rw [hdiv]
        have hnat : (2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) ^ 2 ≤ (16 : ℝ) ^ n := by
          exact_mod_cast choose_central_sq_le n
        have h16 : (16 : ℝ) ^ n = ((2 : ℝ) ^ (2 * n)) ^ 2 := by
          rw [← pow_mul, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul]; congr 1; ring
        rw [h16] at hnat
        have hsq : (Real.sqrt (2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ (2 * n)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hnat
        have hle := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hle
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast; nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * n) by positivity]
      · rw [hn]
        have hdiv : (2 * n + 1) / 2 = n := by omega
        rw [hdiv]
        have hchoose_le : (2 * n + 1).choose n ≤ 2 * (2 * n).choose n := by
          cases n with
          | zero => norm_num
          | succ r =>
            have h1 := Nat.choose_succ_succ (2 * (r + 1)) r
            have h2 : (2 * (r + 1)).choose r ≤ (2 * (r + 1)).choose (r + 1) := by
              have := Nat.choose_le_middle r (2 * (r + 1))
              rwa [show 2 * (r + 1) / 2 = r + 1 by omega] at this
            simp only [Nat.succ_eq_add_one] at h1; omega
        have hnat : (2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) ^ 2 ≤ (16 : ℝ) ^ n := by
          exact_mod_cast choose_central_sq_le n
        have h16 : (16 : ℝ) ^ n = ((2 : ℝ) ^ (2 * n)) ^ 2 := by
          rw [← pow_mul, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul]; congr 1; ring
        rw [h16] at hnat
        have hsq : (Real.sqrt (2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ (2 * n)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hnat
        have hle := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hle
        have hrt2 : Real.sqrt (2 * (n : ℝ) + 2) ≤ 2 * Real.sqrt (2 * (n : ℝ) + 1) := by
          have h1 : 2 * (n : ℝ) + 2 ≤ 4 * (2 * (n : ℝ) + 1) := by linarith
          have h2 := Real.sqrt_le_sqrt h1
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h2
          exact h2
        have hch_r : ((2 * n + 1).choose n : ℝ) ≤ 2 * ((2 * n).choose n : ℝ) := by
          exact_mod_cast hchoose_le
        rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
        push_cast
        have : Real.sqrt (2 * (n : ℝ) + 1 + 1) = Real.sqrt (2 * (n : ℝ) + 2) := by congr 1; ring
        rw [this]
        nlinarith [Real.sqrt_nonneg (2 * (n : ℝ) + 1)]
    have hm1 : (m : ℝ) + 1 = (ℓ : ℝ) := by rw [Nat.cast_sub hℓ]; norm_num
    rw [hm1] at hmid_le
    exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hle_mid) (by positivity)) hmid_le
  · positivity

/-- **Lemma `lem:bot57-avg` (weighted form)** from `SaffariVaughan1977_Huxley1972`:
for `L ≥ L₀`, `0.57 L ≤ ℓ ≤ L - 2 log₂ L - 9`, `2^{L-1} ≤ n < 2^L`,
`|∑_{t ∈ goodT, t ≥ 2^{A₁}} b_ℓ(k_t) (θ(I_t) - 2^ℓ)| ≤ C_avg * n / L^{3/2}`. -/
theorem lem_bot57_avg (hSV : SaffariVaughan1977_Huxley1972) :
    ∃ (L₀ : ℕ) (C_avg : ℝ), 0 < C_avg ∧
      ∀ L ℓ m b : ℕ, L₀ ≤ L →
        (57 : ℝ) / 100 * (L : ℝ) ≤ (ℓ : ℝ) →
        (ℓ : ℝ) ≤ (L : ℝ) - 2 * Real.logb 2 (L : ℝ) - 9 →
        b ≤ 1 → 1 ≤ m →
        2 ^ (L - 1) ≤ m * 2 ^ ℓ + b * (2 ^ ℓ - 1) →
        m * 2 ^ ℓ + b * (2 ^ ℓ - 1) < 2 ^ L →
        let n := m * 2 ^ ℓ + b * (2 ^ ℓ - 1)
        let m' := m - 1 + b
        let A := L - ℓ
        let A₁ := A - Nat.ceil (2 * Real.logb 2 (L : ℝ))
        |∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
          b_ell ℓ (kt m' ℓ b t) * (thetaI ℓ t - (2 : ℝ) ^ ℓ)| ≤
          C_avg * (n : ℝ) / ((L : ℝ) * Real.sqrt (L : ℝ)) := by
  obtain ⟨X₀, C, hX₀, hC, hSV_app⟩ := hSV (1 / 100) (by norm_num)
  have h1 : Filter.Tendsto (fun L : ℕ => (2 : ℝ) ^ ((57 : ℝ) / 100 * (L : ℝ)))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 57 / 100) tendsto_natCast_atTop_atTop)
  have h2 : Filter.Tendsto (fun L : ℕ => (2 * (L : ℝ) + 4) * (L : ℝ) / (2 : ℝ) ^ ((7 : ℝ) / 100 * (L : ℝ)))
      Filter.atTop (nhds 0) := by
    have hbase : (1 : ℝ) < (2 : ℝ) ^ ((7 : ℝ) / 100) :=
      Real.one_lt_rpow (by norm_num) (by norm_num)
    have hpow2 := tendsto_pow_const_div_const_pow_of_one_lt 2 hbase
    have hpow1 := tendsto_pow_const_div_const_pow_of_one_lt 1 hbase
    have hsum : Filter.Tendsto (fun L : ℕ =>
        2 * ((L : ℝ) ^ 2 / ((2 : ℝ) ^ ((7 : ℝ) / 100)) ^ L) +
        4 * ((L : ℝ) ^ 1 / ((2 : ℝ) ^ ((7 : ℝ) / 100)) ^ L))
        Filter.atTop (nhds 0) := by
      simpa using (hpow2.const_mul 2).add (hpow1.const_mul 4)
    refine hsum.congr fun L => ?_
    rw [pow_one, ← Real.rpow_natCast ((2 : ℝ) ^ ((7 : ℝ) / 100)),
      ← Real.rpow_mul (by norm_num)]
    ring
  obtain ⟨L₁, hL₁⟩ := Filter.eventually_atTop.mp (h1.eventually_ge_atTop X₀)
  obtain ⟨L₂, hL₂⟩ := Filter.eventually_atTop.mp
    (h2.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1)))
  set C_avg : ℝ := 40 * (Real.sqrt C + 1)
  refine ⟨max (max L₁ L₂) 1000, C_avg, by positivity,
    fun L ℓ m b hL hℓ_lo hℓ_hi hb hm hn_lo hn_hi => ?_⟩
  intro n m' A A₁
  have hL1000 : 1000 ≤ L := le_trans (le_max_right _ _) hL
  have hLr : (1000 : ℝ) ≤ L := by exact_mod_cast hL1000
  have hlog_nn : 0 ≤ Real.logb 2 (L : ℝ) := Real.logb_nonneg (by norm_num) (by linarith)
  have hℓ_lt_L : ℓ < L := by
    have : (ℓ : ℝ) < (L : ℝ) := by linarith
    exact_mod_cast this
  have hℓ2 : 2 ≤ ℓ := by
    have : (2 : ℝ) ≤ (ℓ : ℝ) := by linarith
    exact_mod_cast this
  have hA1_ge : 8 ≤ A₁ := by
    have hA_r : (A : ℝ) = (L : ℝ) - (ℓ : ℝ) := by rw [Nat.cast_sub (by omega)]
    have hceil : (Nat.ceil (2 * Real.logb 2 (L : ℝ)) : ℝ) < 2 * Real.logb 2 (L : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have hle : Nat.ceil (2 * Real.logb 2 (L : ℝ)) + 8 ≤ A := by
      have : ((Nat.ceil (2 * Real.logb 2 (L : ℝ)) + 8 : ℕ) : ℝ) < (A : ℝ) := by
        push_cast; linarith
      exact le_of_lt (by exact_mod_cast this)
    omega
  have hm'_lt : m' < 2 ^ A := by
    have h1 : m' * 2 ^ ℓ < 2 ^ L := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
      · have : m' ≤ m - 1 := by dsimp [m']; omega
        have : m' * 2 ^ ℓ ≤ m * 2 ^ ℓ := Nat.mul_le_mul_right _ (by omega)
        omega
      · have : m' = m := by dsimp [m']; omega
        rw [this]; omega
    have h2 : 2 ^ L = 2 ^ A * 2 ^ ℓ := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [h2] at h1
    exact (Nat.mul_lt_mul_right (by positivity : 0 < 2 ^ ℓ)).mp h1
  -- Step 1: Pull out `b_ell ℓ k ≤ 2 / √ℓ ≤ 3 / √L`
  have hbell_le : ∀ k : ℤ, |b_ell ℓ k| ≤ 3 / Real.sqrt (L : ℝ) := by
    intro k
    have hnn : 0 ≤ b_ell ℓ k := by unfold b_ell; split_ifs <;> positivity
    rw [abs_of_nonneg hnn]
    refine (b_ell_upper (by omega) k).trans ?_
    have hrt : 2 / 3 * Real.sqrt (L : ℝ) ≤ Real.sqrt (ℓ : ℝ) := by
      have hsq : (2 / 3 * Real.sqrt (L : ℝ)) ^ 2 ≤ (Real.sqrt (ℓ : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        linarith
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at this
    rw [div_le_div_iff₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (by positivity))]
    linarith
  have hpull : |∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
      b_ell ℓ (kt m' ℓ b t) * (thetaI ℓ t - (2 : ℝ) ^ ℓ)| ≤
      (3 / Real.sqrt (L : ℝ)) *
      ∑ A' ∈ Ioc A₁ A, ∑ t ∈ Ico (2 ^ (A' - 1)) (2 ^ A'), |thetaI ℓ t - (2 : ℝ) ^ ℓ| := by
    have h1 : |∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
        b_ell ℓ (kt m' ℓ b t) * (thetaI ℓ t - (2 : ℝ) ^ ℓ)| ≤
        (3 / Real.sqrt (L : ℝ)) *
        ∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t), |thetaI ℓ t - (2 : ℝ) ^ ℓ| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hbell_le _) (abs_nonneg _)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hdisj : ∀ A₁' ∈ Ioc A₁ A, ∀ A₂' ∈ Ioc A₁ A, A₁' ≠ A₂' →
        Disjoint (Ico (2 ^ (A₁' - 1)) (2 ^ A₁')) (Ico (2 ^ (A₂' - 1)) (2 ^ A₂')) := by
      intro x _ y _ hne
      rw [disjoint_left]; intro t ht1 ht2
      simp only [mem_Ico] at ht1 ht2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 ^ x ≤ 2 ^ (y - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have : 2 ^ y ≤ 2 ^ (x - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    rw [← Finset.sum_biUnion hdisj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
    intro t ht
    simp only [mem_filter, mem_biUnion, mem_Ioc, mem_Ico] at ht ⊢
    have ht_le : t ≤ m' := by simp only [goodT, mem_filter, mem_range] at ht; omega
    have ht0 : t ≠ 0 := by
      have : 1 ≤ 2 ^ A₁ := Nat.one_le_pow A₁ 2 (by norm_num); omega
    refine ⟨Nat.log 2 t + 1, ⟨?_, ?_⟩, ?_, ?_⟩
    · have : A₁ ≤ Nat.log 2 t := (Nat.le_log_iff_pow_le (by norm_num) ht0).mpr ht.2
      omega
    · have : Nat.log 2 t < A := (Nat.log_lt_iff_lt_pow (by norm_num) ht0).mpr (by omega)
      omega
    · simp only [Nat.add_sub_cancel]; exact Nat.pow_log_le_self 2 ht0
    · exact Nat.lt_pow_succ_log_self (by norm_num) t
  -- Step 2: Bound each dyadic block `∑_{t ∈ [2^{A'-1}, 2^{A'})} |thetaI ℓ t - 2^ℓ|`
  have hblock : ∀ A' ∈ Ioc A₁ A,
      ∑ t ∈ Ico (2 ^ (A' - 1)) (2 ^ A'), |thetaI ℓ t - (2 : ℝ) ^ ℓ| ≤
      3 * (Real.sqrt C + 1) * (2 : ℝ) ^ (ℓ + A') / (L : ℝ) := by
    intro A' hA'
    simp only [mem_Ioc] at hA'
    set M := 2 ^ (A' - 1) with hMdef
    set H := 2 ^ ℓ with hHdef
    have h2M : 2 * M = 2 ^ A' := by
      rw [hMdef, ← pow_succ', Nat.sub_add_cancel (by omega)]
    have hMH : M * H = 2 ^ (ℓ + A' - 1) := by
      rw [hMdef, hHdef, ← pow_add]; congr 1; omega
    have h2MH : 2 * (M * H) = 2 ^ (ℓ + A') := by
      rw [hMH, ← pow_succ', Nat.sub_add_cancel (by omega)]
    have hM1 : 1 ≤ M := Nat.one_le_pow _ 2 (by norm_num)
    have hMH_ge_X0 : X₀ ≤ ((M * H : ℕ) : ℝ) := by
      have hX1 := hL₁ L (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL)
      refine hX1.trans ?_
      rw [hMH, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have : ℓ ≤ ℓ + A' - 1 := by omega
      have : (ℓ : ℝ) ≤ ((ℓ + A' - 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hMH_le_2L : ((M * H : ℕ) : ℝ) ≤ (2 : ℝ) ^ L := by
      rw [hMH, Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hH_ge_rpow : (((M * H : ℕ) : ℝ) ^ ((1 : ℝ) / 6 + 1 / 100)) ≤ (H : ℝ) := by
      have h1 : (((M * H : ℕ) : ℝ) ^ ((1 : ℝ) / 6 + 1 / 100)) ≤
          ((2 : ℝ) ^ L) ^ ((1 : ℝ) / 6 + 1 / 100) :=
        Real.rpow_le_rpow (by positivity) hMH_le_2L (by norm_num)
      rw [← Real.rpow_natCast (2 : ℝ) L, ← Real.rpow_mul (by norm_num)] at h1
      refine h1.trans ?_
      rw [hHdef, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hH_le_MH : (H : ℝ) ≤ ((M * H : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left H (by omega)
    have hSV_blk := hSV_app H M hM1 hMH_ge_X0 hH_ge_rpow hH_le_MH
    rw [h2M] at hSV_blk
    -- Cauchy–Schwarz on `∑ |ψ((t+1)H) - ψ(tH) - H|`
    have hCS : ∑ t ∈ Ico M (2 ^ A'),
        |Chebyshev.psi (((t + 1) * H : ℕ) : ℝ) - Chebyshev.psi ((t * H : ℕ) : ℝ) - (H : ℝ)| ≤
        Real.sqrt (M : ℝ) *
          Real.sqrt (C * (H : ℝ) * ((M * H : ℕ) : ℝ) / (Real.log ((M * H : ℕ) : ℝ)) ^ 2) := by
      have h1 := Real.sum_mul_le_sqrt_mul_sqrt (Ico M (2 ^ A')) (fun _ => (1 : ℝ))
        (fun t => |Chebyshev.psi (((t + 1) * H : ℕ) : ℝ) - Chebyshev.psi ((t * H : ℕ) : ℝ) - (H : ℝ)|)
      simp only [one_mul, one_pow, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, sq_abs] at h1
      have hcard : 2 ^ A' - M = M := by omega
      rw [hcard] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hSV_blk) (Real.sqrt_nonneg _))
    have hlogMH_ge : 0.39 * (L : ℝ) ≤ Real.log ((M * H : ℕ) : ℝ) := by
      rw [hMH, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      have h1 : ℓ ≤ ℓ + A' - 1 := by omega
      have h2 : (ℓ : ℝ) ≤ ((ℓ + A' - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      have hlog2 := Real.log_two_gt_d9
      nlinarith
    have hlogMH_pos : 0 < Real.log ((M * H : ℕ) : ℝ) := by linarith
    have hCS_simp : Real.sqrt (M : ℝ) *
        Real.sqrt (C * (H : ℝ) * ((M * H : ℕ) : ℝ) / (Real.log ((M * H : ℕ) : ℝ)) ^ 2) ≤
        3 * Real.sqrt C * (2 : ℝ) ^ (ℓ + A') / (L : ℝ) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg M)]
      have hrew : (M : ℝ) * (C * (H : ℝ) * ((M * H : ℕ) : ℝ) / (Real.log ((M * H : ℕ) : ℝ)) ^ 2) =
          C * (((M * H : ℕ) : ℝ) / Real.log ((M * H : ℕ) : ℝ)) ^ 2 := by
        push_cast; field_simp
      rw [hrew, Real.sqrt_mul hC.le, Real.sqrt_sq (div_nonneg (Nat.cast_nonneg _) hlogMH_pos.le)]
      have hMH_eq : ((M * H : ℕ) : ℝ) = (2 : ℝ) ^ (ℓ + A') / 2 := by
        have : (2 : ℝ) * ((M * H : ℕ) : ℝ) = (2 : ℝ) ^ (ℓ + A') := by exact_mod_cast h2MH
        linarith
      have hdiv : ((M * H : ℕ) : ℝ) / Real.log ((M * H : ℕ) : ℝ) ≤
          3 * (2 : ℝ) ^ (ℓ + A') / (L : ℝ) := by
        rw [div_le_div_iff₀ hlogMH_pos (by positivity)]
        have h2pow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (ℓ + A') := by positivity
        nlinarith [hMH_eq, hlogMH_ge]
      calc Real.sqrt C * (((M * H : ℕ) : ℝ) / Real.log ((M * H : ℕ) : ℝ))
          ≤ Real.sqrt C * (3 * (2 : ℝ) ^ (ℓ + A') / (L : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiv (Real.sqrt_nonneg C)
        _ = 3 * Real.sqrt C * (2 : ℝ) ^ (ℓ + A') / (L : ℝ) := by ring
    -- Remove prime powers by telescoping: `∑_{t ∈ [M, 2^A')} |(ψ((t+1)H) - ψ(tH)) - θ(I_t)| ≤ ψ(2^{ℓ+A'}) - θ(2^{ℓ+A'})`
    have hpp_tot : ∑ t ∈ Ico M (2 ^ A'),
        |(Chebyshev.psi (((t + 1) * H : ℕ) : ℝ) - Chebyshev.psi ((t * H : ℕ) : ℝ)) - thetaI ℓ t| ≤
        3 * (2 : ℝ) ^ (ℓ + A') / (L : ℝ) := by
      have hnonneg_t : ∀ t ∈ Ico M (2 ^ A'),
          0 ≤ (Chebyshev.psi (((t + 1) * H : ℕ) : ℝ) - Chebyshev.psi ((t * H : ℕ) : ℝ)) - thetaI ℓ t := by
        intro t ht
        have ht1 : 1 ≤ t := le_trans hM1 (mem_Ico.1 ht).1
        rw [thetaI_eq_theta_sub hℓ2 ht1]
        have hfl : t * H ≤ (t + 1) * H := Nat.mul_le_mul_right H (Nat.le_succ t)
        have hps : Chebyshev.psi (((t + 1) * H : ℕ) : ℝ) - Chebyshev.psi ((t * H : ℕ) : ℝ) =
            ∑ k ∈ Ioc (t * H) ((t + 1) * H), ArithmeticFunction.vonMangoldt k := by
          unfold Chebyshev.psi; simp only [Nat.floor_natCast]
          have hset : Ioc 0 ((t + 1) * H) = Ioc 0 (t * H) ∪ Ioc (t * H) ((t + 1) * H) := by
            ext k; simp only [mem_Ioc, mem_union]; omega
          rw [hset, Finset.sum_union]
          · ring
          · rw [disjoint_left]; intro k h1 h2; simp only [mem_Ioc] at h1 h2; omega
        have hth : Chebyshev.theta (((t + 1) * H : ℕ) : ℝ) - Chebyshev.theta ((t * H : ℕ) : ℝ) =
            ∑ p ∈ (Ioc (t * H) ((t + 1) * H)).filter Nat.Prime, Real.log (p : ℝ) := by
          unfold Chebyshev.theta; simp only [Nat.floor_natCast]
          have hset : (Ioc 0 ((t + 1) * H)).filter Nat.Prime =
              (Ioc 0 (t * H)).filter Nat.Prime ∪ (Ioc (t * H) ((t + 1) * H)).filter Nat.Prime := by
            ext p; simp only [mem_filter, mem_Ioc, mem_union]
            constructor
            · rintro ⟨⟨h1, h2⟩, h3⟩
              by_cases hp : p ≤ t * H
              · exact Or.inl ⟨⟨h1, hp⟩, h3⟩
              · exact Or.inr ⟨⟨by omega, h2⟩, h3⟩
            · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
              · exact ⟨⟨h1, le_trans h2 hfl⟩, h3⟩
              · exact ⟨⟨by omega, h2⟩, h3⟩
          rw [hset, Finset.sum_union]
          · ring
          · rw [disjoint_left]; intro p h1 h2; simp only [mem_filter, mem_Ioc] at h1 h2; omega
        rw [hps, hth]
        have hle : ∑ p ∈ (Ioc (t * H) ((t + 1) * H)).filter Nat.Prime, Real.log (p : ℝ) ≤
            ∑ k ∈ Ioc (t * H) ((t + 1) * H), ArithmeticFunction.vonMangoldt k := by
          calc ∑ p ∈ (Ioc (t * H) ((t + 1) * H)).filter Nat.Prime, Real.log (p : ℝ)
              = ∑ p ∈ (Ioc (t * H) ((t + 1) * H)).filter Nat.Prime, ArithmeticFunction.vonMangoldt p :=
                Finset.sum_congr rfl fun p hp =>
                  (ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2).symm
            _ ≤ ∑ k ∈ Ioc (t * H) ((t + 1) * H), ArithmeticFunction.vonMangoldt k :=
                Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                  (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        linarith
      have htele : ∑ t ∈ Ico M (2 ^ A'),
          |(Chebyshev.psi (((t + 1) * H : ℕ) : ℝ) - Chebyshev.psi ((t * H : ℕ) : ℝ)) - thetaI ℓ t| =
          (Chebyshev.psi ((2 ^ (ℓ + A') : ℕ) : ℝ) - Chebyshev.theta ((2 ^ (ℓ + A') : ℕ) : ℝ)) -
          (Chebyshev.psi ((M * H : ℕ) : ℝ) - Chebyshev.theta ((M * H : ℕ) : ℝ)) := by
        have hsum_eq : ∑ t ∈ Ico M (2 ^ A'),
            |(Chebyshev.psi (((t + 1) * H : ℕ) : ℝ) - Chebyshev.psi ((t * H : ℕ) : ℝ)) - thetaI ℓ t| =
            ∑ t ∈ Ico M (2 ^ A'),
              ((Chebyshev.psi (((t + 1) * H : ℕ) : ℝ) - Chebyshev.theta (((t + 1) * H : ℕ) : ℝ)) -
               (Chebyshev.psi ((t * H : ℕ) : ℝ) - Chebyshev.theta ((t * H : ℕ) : ℝ))) := by
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [abs_of_nonneg (hnonneg_t t ht), thetaI_eq_theta_sub hℓ2 (le_trans hM1 (mem_Ico.1 ht).1)]
          ring
        rw [hsum_eq, Finset.sum_Ico_eq_sum_range]
        have hcard : 2 ^ A' - M = M := by omega
        rw [hcard]
        have hshift : ∀ k : ℕ,
            ((Chebyshev.psi ((((M + k) + 1) * H : ℕ) : ℝ) - Chebyshev.theta ((((M + k) + 1) * H : ℕ) : ℝ)) -
             (Chebyshev.psi (((M + k) * H : ℕ) : ℝ) - Chebyshev.theta (((M + k) * H : ℕ) : ℝ))) =
            ((fun j => Chebyshev.psi (((M + j) * H : ℕ) : ℝ) - Chebyshev.theta (((M + j) * H : ℕ) : ℝ)) (k + 1) -
             (fun j => Chebyshev.psi (((M + j) * H : ℕ) : ℝ) - Chebyshev.theta (((M + j) * H : ℕ) : ℝ)) k) := by
          intro k; congr 1
        rw [Finset.sum_congr rfl (fun k _ => hshift k),
          Finset.sum_range_sub (fun j => Chebyshev.psi (((M + j) * H : ℕ) : ℝ) - Chebyshev.theta (((M + j) * H : ℕ) : ℝ)) M]
        have htop : (M + M) * H = 2 ^ (ℓ + A') := by rw [← two_mul, mul_assoc, h2MH]
        have hbot : (M + 0) * H = M * H := by ring
        rw [htop, hbot]
      rw [htele]
      have hge0 : 0 ≤ Chebyshev.psi ((M * H : ℕ) : ℝ) - Chebyshev.theta ((M * H : ℕ) : ℝ) :=
        sub_nonneg.2 (Chebyshev.theta_le_psi _)
      have hbound := Chebyshev.psi_sub_theta_le (x := ((2 ^ (ℓ + A') : ℕ) : ℝ))
        (by exact_mod_cast Nat.one_le_pow (ℓ + A') 2 (by norm_num))
      have hlog_le : Real.log ((2 ^ (ℓ + A') : ℕ) : ℝ) ≤ (L : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        have : ((ℓ + A' : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : ℓ + A' ≤ L)
        have := Real.log_two_lt_d9
        nlinarith
      have hsqrt_le : Real.sqrt ((2 ^ (ℓ + A') : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((50 : ℝ) / 100 * (L : ℝ)) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        calc Real.sqrt ((2 : ℝ) ^ (ℓ + A'))
            ≤ Real.sqrt ((2 : ℝ) ^ L) := Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) (by omega))
          _ = (2 : ℝ) ^ ((50 : ℝ) / 100 * (L : ℝ)) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) L, ← Real.rpow_mul (by norm_num)]
              congr 1; ring
      have hball := hL₂ L (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hball
      have hsmall : (2 * (L : ℝ) + 4) * (L : ℝ) ≤ (2 : ℝ) ^ ((7 : ℝ) / 100 * (L : ℝ)) := by
        rw [div_lt_iff₀ (by positivity)] at hball; linarith
      have hprod : (2 : ℝ) ^ ((7 : ℝ) / 100 * (L : ℝ)) * (2 : ℝ) ^ ((50 : ℝ) / 100 * (L : ℝ)) ≤
          (2 : ℝ) ^ (ℓ + A') := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have : (ℓ : ℝ) ≤ ((ℓ + A' : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right ℓ A'
        linarith
      have hfinal : 2 * Real.sqrt ((2 ^ (ℓ + A') : ℕ) : ℝ) * Real.log ((2 ^ (ℓ + A') : ℕ) : ℝ) ≤
          3 * (2 : ℝ) ^ (ℓ + A') / (L : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : 2 * Real.sqrt ((2 ^ (ℓ + A') : ℕ) : ℝ) * Real.log ((2 ^ (ℓ + A') : ℕ) : ℝ) * (L : ℝ) ≤
            ((2 * (L : ℝ) + 4) * (L : ℝ)) * (2 : ℝ) ^ ((50 : ℝ) / 100 * (L : ℝ)) := by
          have hlog_nn' : 0 ≤ Real.log ((2 ^ (ℓ + A') : ℕ) : ℝ) :=
            Real.log_nonneg (by exact_mod_cast Nat.one_le_pow (ℓ + A') 2 (by norm_num))
          calc 2 * Real.sqrt ((2 ^ (ℓ + A') : ℕ) : ℝ) * Real.log ((2 ^ (ℓ + A') : ℕ) : ℝ) * (L : ℝ)
              = (2 * Real.log ((2 ^ (ℓ + A') : ℕ) : ℝ) * (L : ℝ)) * Real.sqrt ((2 ^ (ℓ + A') : ℕ) : ℝ) := by ring
            _ ≤ ((2 * (L : ℝ) + 4) * (L : ℝ)) * (2 : ℝ) ^ ((50 : ℝ) / 100 * (L : ℝ)) :=
                mul_le_mul (by nlinarith) hsqrt_le (Real.sqrt_nonneg _) (by positivity)
        have h2 : ((2 * (L : ℝ) + 4) * (L : ℝ)) * (2 : ℝ) ^ ((50 : ℝ) / 100 * (L : ℝ)) ≤
            (2 : ℝ) ^ (ℓ + A') :=
          le_trans (mul_le_mul_of_nonneg_right hsmall (by positivity)) hprod
        have : 0 ≤ (2 : ℝ) ^ (ℓ + A') := by positivity
        linarith
      linarith
    -- Triangle inequality per term
    have htri : ∑ t ∈ Ico M (2 ^ A'), |thetaI ℓ t - (2 : ℝ) ^ ℓ| ≤
        (∑ t ∈ Ico M (2 ^ A'),
          |(Chebyshev.psi (((t + 1) * H : ℕ) : ℝ) - Chebyshev.psi ((t * H : ℕ) : ℝ)) - thetaI ℓ t|) +
        (∑ t ∈ Ico M (2 ^ A'),
          |Chebyshev.psi (((t + 1) * H : ℕ) : ℝ) - Chebyshev.psi ((t * H : ℕ) : ℝ) - (H : ℝ)|) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t _ => ?_
      have heq : thetaI ℓ t - (2 : ℝ) ^ ℓ =
          -((Chebyshev.psi (((t + 1) * H : ℕ) : ℝ) - Chebyshev.psi ((t * H : ℕ) : ℝ)) - thetaI ℓ t) +
          (Chebyshev.psi (((t + 1) * H : ℕ) : ℝ) - Chebyshev.psi ((t * H : ℕ) : ℝ) - (H : ℝ)) := by
        simp only [hHdef]; push_cast; ring
      rw [heq]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
    have hsum_CS := hCS.trans hCS_simp
    have h3eq : 3 * (Real.sqrt C + 1) * (2 : ℝ) ^ (ℓ + A') / (L : ℝ) =
        3 * (2 : ℝ) ^ (ℓ + A') / (L : ℝ) + 3 * Real.sqrt C * (2 : ℝ) ^ (ℓ + A') / (L : ℝ) := by ring
    linarith
  -- Step 3: Geometric sum over `A' ∈ Ioc A₁ A`
  have hgeom : ∑ A' ∈ Ioc A₁ A, (2 : ℝ) ^ (ℓ + A') ≤ 4 * (n : ℝ) := by
    have hsub : ∑ A' ∈ Ioc A₁ A, (2 : ℝ) ^ (ℓ + A') ≤ ∑ k ∈ range (L + 1), (2 : ℝ) ^ k := by
      have hinj : ∑ A' ∈ Ioc A₁ A, (2 : ℝ) ^ (ℓ + A') =
          ∑ k ∈ (Ioc A₁ A).image (fun A' => ℓ + A'), (2 : ℝ) ^ k := by
        rw [Finset.sum_image (fun a _ b _ h => by omega)]
      rw [hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro k hk
      simp only [mem_image, mem_Ioc, mem_range] at hk ⊢
      rcases hk with ⟨A', ⟨_, h2⟩, rfl⟩; omega
    have hsum_pow : ∑ k ∈ range (L + 1), (2 : ℝ) ^ k = (2 : ℝ) ^ (L + 1) - 1 := by
      have := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (L + 1)
      linarith
    have h2L_le : (2 : ℝ) ^ L ≤ 2 * (n : ℝ) := by
      have h1 : 2 ^ L = 2 * 2 ^ (L - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have : 2 ^ L ≤ 2 * n := by omega
      exact_mod_cast this
    rw [hsum_pow, pow_succ] at hsub; linarith
  refine hpull.trans ?_
  calc (3 / Real.sqrt (L : ℝ)) *
        ∑ A' ∈ Ioc A₁ A, ∑ t ∈ Ico (2 ^ (A' - 1)) (2 ^ A'), |thetaI ℓ t - (2 : ℝ) ^ ℓ|
      ≤ (3 / Real.sqrt (L : ℝ)) *
        ∑ A' ∈ Ioc A₁ A, (3 * (Real.sqrt C + 1) * (2 : ℝ) ^ (ℓ + A') / (L : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hblock) (by positivity)
    _ = (9 * (Real.sqrt C + 1) / ((L : ℝ) * Real.sqrt (L : ℝ))) *
        ∑ A' ∈ Ioc A₁ A, (2 : ℝ) ^ (ℓ + A') := by
        rw [← Finset.sum_div, ← Finset.mul_sum]; ring
    _ ≤ (9 * (Real.sqrt C + 1) / ((L : ℝ) * Real.sqrt (L : ℝ))) * (4 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ C_avg * (n : ℝ) / ((L : ℝ) * Real.sqrt (L : ℝ)) := by
        simp only [C_avg]
        have hnn : 0 ≤ (n : ℝ) / ((L : ℝ) * Real.sqrt (L : ℝ)) := by positivity
        have h1 : (9 * (Real.sqrt C + 1) / ((L : ℝ) * Real.sqrt (L : ℝ))) * (4 * (n : ℝ)) =
            (36 * (Real.sqrt C + 1)) * ((n : ℝ) / ((L : ℝ) * Real.sqrt (L : ℝ))) := by ring
        have h2 : 40 * (Real.sqrt C + 1) * (n : ℝ) / ((L : ℝ) * Real.sqrt (L : ℝ)) =
            (40 * (Real.sqrt C + 1)) * ((n : ℝ) / ((L : ℝ) * Real.sqrt (L : ℝ))) := by ring
        rw [h1, h2]
        exact mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg C]) hnn

/-! ## Part 3: Theorem `thm:bot57-run` (long runs at the bottom down to `0.57 L`) -/

/-- Binomial lower bound with `3.5 * √ℓ` window (needed since `0.43 / 0.57 < 0.76`). -/
lemma b_ell_lower_57 {ℓ : ℕ} {k : ℤ} (hℓ : 1000 ≤ ℓ)
    (hk : |(k : ℝ) - ((ℓ : ℝ) + 1) / 2| ≤ 3.5 * Real.sqrt (ℓ : ℝ)) :
    Real.exp (-60) / (4 * Real.sqrt (ℓ : ℝ)) ≤ b_ell ℓ k := by
  set m := ℓ - 1
  have hm : 999 ≤ m := by omega
  have hm_r : (m : ℝ) = (ℓ : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hsqrt_le : Real.sqrt (ℓ : ℝ) ≤ (ℓ : ℝ) / 30 := by
    have : (ℓ : ℝ) ≤ ((ℓ : ℝ) / 30) ^ 2 := by
      have hℓr : (1000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      nlinarith
    have := Real.sqrt_le_sqrt this
    rwa [Real.sqrt_sq (by positivity)] at this
  have hk_bounds : 1 ≤ k ∧ k ≤ (ℓ : ℤ) := by
    have hℓr : (1000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have h1 : -3.5 * Real.sqrt (ℓ : ℝ) ≤ (k : ℝ) - ((ℓ : ℝ) + 1) / 2 := by
      linarith [(abs_le.mp hk).1]
    have h2 : (k : ℝ) - ((ℓ : ℝ) + 1) / 2 ≤ 3.5 * Real.sqrt (ℓ : ℝ) := (abs_le.mp hk).2
    constructor
    · have : (1 : ℝ) ≤ (k : ℝ) := by linarith
      exact_mod_cast this
    · have : (k : ℝ) ≤ (ℓ : ℝ) := by linarith
      exact_mod_cast this
  unfold b_ell
  rw [ite_eq_left_iff.mpr (fun h => absurd hk_bounds h)]
  set j := (k - 1).toNat
  have hj_le : j ≤ m := by omega
  have hj_r : (j : ℝ) = (k : ℝ) - 1 := by
    have : k = (j : ℤ) + 1 := by omega
    have : (k : ℝ) = ((j : ℤ) : ℝ) + 1 := by exact_mod_cast this
    push_cast at this; linarith
  set j' := if j ≤ m / 2 then j else m - j
  have hch_eq : m.choose j = m.choose j' := by
    dsimp [j']; split_ifs with h
    · rfl
    · exact (Nat.choose_symm hj_le).symm
  rw [hch_eq]
  have hj'_le : j' ≤ m / 2 := by dsimp [j']; split_ifs <;> omega
  set d := m / 2 - j'
  have hj'_eq : j' = m / 2 - d := by omega
  rw [hj'_eq]
  have hd_r : (d : ℝ) ≤ 3.5 * Real.sqrt (ℓ : ℝ) + 1 := by
    have hhm : ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) / 2 := by
      have : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
      have : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
      linarith
    have hhm2 : (m : ℝ) / 2 - 1 ≤ ((m / 2 : ℕ) : ℝ) := by
      have : m ≤ 2 * (m / 2) + 1 := by omega
      have : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    have habs : |(j : ℝ) - (m : ℝ) / 2| ≤ 3.5 * Real.sqrt (ℓ : ℝ) := by
      have : (j : ℝ) - (m : ℝ) / 2 = (k : ℝ) - ((ℓ : ℝ) + 1) / 2 := by linarith
      rwa [this]
    have hd_eq : (d : ℝ) = ((m / 2 : ℕ) : ℝ) - (j' : ℝ) := by rw [Nat.cast_sub hj'_le]
    dsimp [j'] at hd_eq
    split_ifs at hd_eq with h
    · linarith [(abs_le.mp habs).1]
    · rw [Nat.cast_sub hj_le] at hd_eq
      linarith [(abs_le.mp habs).2]
  have hd_cond : 4 * d + 4 ≤ m / 2 := by
    have hℓr : (1000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have hhm2 : (m : ℝ) / 2 - 1 ≤ ((m / 2 : ℕ) : ℝ) := by
      have : m ≤ 2 * (m / 2) + 1 := by omega
      have : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    have : (4 * (d : ℝ) + 4) ≤ ((m / 2 : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have hrat := choose_ratio_lower hd_cond
  have hmid := choose_middle_lower m
  have hexp_le : -60 ≤ -2 * ((d : ℝ) * (d + 1)) / ((m / 2 : ℕ) : ℝ) := by
    have hℓr : (1000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have hh_pos : 0 < ((m / 2 : ℕ) : ℝ) := by
      have : 4 ≤ m / 2 := by omega
      exact_mod_cast (by omega : 0 < m / 2)
    have hhm2 : (ℓ : ℝ) / 2 - 2 ≤ ((m / 2 : ℕ) : ℝ) := by
      have : ℓ - 1 ≤ 2 * (m / 2) + 1 := by omega
      have : ((ℓ - 1 : ℕ) : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      rw [Nat.cast_sub (by omega)] at this; norm_num at this; linarith
    have hsq_ell : (Real.sqrt (ℓ : ℝ)) ^ 2 = (ℓ : ℝ) := Real.sq_sqrt (by positivity)
    have h1 : 1 ≤ Real.sqrt (ℓ : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
    have hd_sq : (d : ℝ) * ((d : ℝ) + 1) ≤ 14.5 * (ℓ : ℝ) := by
      have : (d : ℝ) ≤ 3.6 * Real.sqrt (ℓ : ℝ) := by
        have h10 : 10 ≤ Real.sqrt (ℓ : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
        linarith
      have : (d : ℝ) + 1 ≤ 3.7 * Real.sqrt (ℓ : ℝ) := by
        have h10 : 10 ≤ Real.sqrt (ℓ : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
        linarith
      nlinarith [Real.sqrt_nonneg (ℓ : ℝ)]
    rw [le_div_iff₀ hh_pos]
    nlinarith
  have hexp60 : Real.exp (-60) ≤ Real.exp (-2 * ((d : ℝ) * (d + 1)) / ((m / 2 : ℕ) : ℝ)) :=
    Real.exp_le_exp.mpr hexp_le
  have hsqrt_cmp : 2 * Real.sqrt (2 * (m : ℝ) + 1) ≤ 4 * Real.sqrt (ℓ : ℝ) := by
    have : 2 * (m : ℝ) + 1 ≤ 4 * (ℓ : ℝ) := by linarith
    have h1 : Real.sqrt (2 * (m : ℝ) + 1) ≤ Real.sqrt (4 * (ℓ : ℝ)) := Real.sqrt_le_sqrt this
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
    linarith
  have hmid2 : (1 : ℝ) / (4 * Real.sqrt (ℓ : ℝ)) ≤ (m.choose (m / 2) : ℝ) / (2 : ℝ) ^ m := by
    refine le_trans ?_ hmid
    exact one_div_le_one_div_of_le (by positivity) hsqrt_cmp
  calc Real.exp (-60) / (4 * Real.sqrt (ℓ : ℝ))
      = Real.exp (-60) * (1 / (4 * Real.sqrt (ℓ : ℝ))) := by ring
    _ ≤ Real.exp (-2 * ((d : ℝ) * (d + 1)) / ((m / 2 : ℕ) : ℝ)) *
          ((m.choose (m / 2) : ℝ) / (2 : ℝ) ^ m) :=
        mul_le_mul hexp60 hmid2 (by positivity) (Real.exp_nonneg _)
    _ = (Real.exp (-2 * ((d : ℝ) * (d + 1)) / ((m / 2 : ℕ) : ℝ)) * (m.choose (m / 2) : ℝ)) /
          (2 : ℝ) ^ m := by ring
    _ ≤ (m.choose (m / 2 - d) : ℝ) / (2 : ℝ) ^ m :=
        div_le_div_of_nonneg_right hrat (by positivity)

/-- Lower bound on `2 Nodd n` down to `0.57 L`. -/
lemma two_mul_Nodd_lower_57 {L ℓ m b : ℕ} (hL : 2000 ≤ L)
    (hℓ_lo : (57 : ℝ) / 100 * (L : ℝ) ≤ (ℓ : ℝ)) (hℓ_hi : ℓ < L)
    (hb : b ≤ 1) (hm : 1 ≤ m)
    (hn_hi : m * 2 ^ ℓ + b * (2 ^ ℓ - 1) < 2 ^ L)
    (hnotM : ¬ IsOddMersenne (m * 2 ^ ℓ + b * (2 ^ ℓ - 1)))
    (hnot4 : ¬ IsPow4 (m * 2 ^ ℓ + b * (2 ^ ℓ - 1))) :
    let n := m * 2 ^ ℓ + b * (2 ^ ℓ - 1)
    (3 / 80 * Real.exp (-60)) * (n : ℝ) / Real.sqrt (L : ℝ) ≤ 2 * (Nodd n : ℝ) := by
  intro n
  set m' := m - 1 + b
  set A := L - ℓ
  have hℓ_1000 : 1000 ≤ ℓ := by
    have hLr : (2000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have : (1000 : ℝ) ≤ (ℓ : ℝ) := by linarith
    exact_mod_cast this
  have hℓ1 : 1 ≤ ℓ := by omega
  have hA_pos : 1 ≤ A := by omega
  have hm'_lt : m' < 2 ^ A := by
    have h1 : m' * 2 ^ ℓ < 2 ^ L := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
      · have : m' ≤ m - 1 := by dsimp [m']; omega
        have : m' * 2 ^ ℓ ≤ m * 2 ^ ℓ := Nat.mul_le_mul_right _ (by omega)
        omega
      · have : m' = m := by dsimp [m']; omega
        rw [this]; omega
    have h2 : 2 ^ L = 2 ^ A * 2 ^ ℓ := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [h2] at h1
    exact (Nat.mul_lt_mul_right (by positivity : 0 < 2 ^ ℓ)).mp h1
  have hn_le : n ≤ (m' + 1) * 2 ^ ℓ := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
    · have : m' + 1 = m := by dsimp [m']; omega
      dsimp [n]; rw [this]; simp
    · have hm'_eq : m' = m := by dsimp [m']; omega
      dsimp only [n]; rw [hm'_eq, add_mul, one_mul, one_mul]; exact Nat.add_le_add_left (Nat.sub_le _ _) _
  have hT_card := goodT_card_lower (L := L) hℓ1 hb hm hnotM hnot4
  let Bad := (range (m' + 1)).filter (fun t =>
    40 * (A : ℝ) < ((s t : ℝ) - (s (m' - t) : ℝ)) ^ 2)
  have hBad_card : (Bad.card : ℝ) ≤ ((m' : ℝ) + 1) / 20 := by
    have hsum := sum_D_sq_le hm'_lt
    have hlo : (Bad.card : ℝ) * (40 * (A : ℝ)) ≤
        ∑ t ∈ Bad, ((s t : ℝ) - (s (m' - t) : ℝ)) ^ 2 := by
      calc (Bad.card : ℝ) * (40 * (A : ℝ))
          = ∑ _t ∈ Bad, (40 * (A : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ t ∈ Bad, ((s t : ℝ) - (s (m' - t) : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun t ht => le_of_lt (mem_filter.mp ht).2
    have hsub : ∑ t ∈ Bad, ((s t : ℝ) - (s (m' - t) : ℝ)) ^ 2 ≤
        ∑ t ∈ range (m' + 1), ((s t : ℝ) - (s (m' - t) : ℝ)) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    have hA_r : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA_pos
    nlinarith
  let Good := (goodT m' ℓ b) \ Bad
  have hGood_card : 3 / 20 * ((m' : ℝ) + 1) ≤ (Good.card : ℝ) := by
    have hcard_sdiff : (goodT m' ℓ b).card ≤ Good.card + Bad.card := by
      have : goodT m' ℓ b ⊆ Good ∪ Bad := fun t ht => by
        by_cases h : t ∈ Bad
        · exact mem_union_right _ h
        · exact mem_union_left _ (mem_sdiff.mpr ⟨ht, h⟩)
      exact le_trans (card_le_card this) (card_union_le _ _)
    have h1 : ((goodT m' ℓ b).card : ℝ) ≤ (Good.card : ℝ) + (Bad.card : ℝ) := by
      exact_mod_cast hcard_sdiff
    have h2 : ((m' : ℝ) + 1) ≤ 5 * ((goodT m' ℓ b).card : ℝ) := by exact_mod_cast hT_card
    linarith
  have hGood_bell : ∀ t ∈ Good,
      Real.exp (-60) / (4 * Real.sqrt (ℓ : ℝ)) ≤ b_ell ℓ (kt m' ℓ b t) := by
    intro t ht
    have hnotBad : t ∉ Bad := (mem_sdiff.mp ht).2
    have htT : t ∈ goodT m' ℓ b := (mem_sdiff.mp ht).1
    have ht_lt : t ∈ range (m' + 1) := (mem_filter.mp htT).1
    have hsq_le : ((s t : ℝ) - (s (m' - t) : ℝ)) ^ 2 ≤ 40 * (A : ℝ) := by
      by_contra hgt; push Not at hgt
      exact hnotBad (mem_filter.mpr ⟨ht_lt, hgt⟩)
    have hA_le_ell : (A : ℝ) ≤ 43 / 57 * (ℓ : ℝ) := by
      have hAr : (A : ℝ) = (L : ℝ) - (ℓ : ℝ) := by rw [Nat.cast_sub (by omega)]
      linarith
    have hD_le : |(s t : ℝ) - (s (m' - t) : ℝ)| ≤ 5.6 * Real.sqrt (ℓ : ℝ) := by
      have h1 : ((s t : ℝ) - (s (m' - t) : ℝ)) ^ 2 ≤ (5.6 * Real.sqrt (ℓ : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
      have := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at this
    have h2kt : 2 * (kt m' ℓ b t : ℝ) =
        ((ℓ : ℝ) + 1 - (b : ℝ)) - ((s t : ℝ) - (s (m' - t) : ℝ)) := by
      have hev := (mem_filter.mp htT).2
      rcases hev with ⟨r, hr⟩
      have hkt_int : 2 * kt m' ℓ b t =
          ((ℓ + 1 - b : ℕ) : ℤ) - ((s t : ℤ) - (s (m' - t) : ℤ)) := by
        unfold kt; omega
      have hkt_r : 2 * (kt m' ℓ b t : ℝ) =
          ((ℓ + 1 - b : ℕ) : ℝ) - ((s t : ℝ) - (s (m' - t) : ℝ)) := by
        exact_mod_cast hkt_int
      rw [hkt_r, Nat.cast_sub (by omega), Nat.cast_add]; norm_num
    have hk_abs : |(kt m' ℓ b t : ℝ) - ((ℓ : ℝ) + 1) / 2| ≤ 3.5 * Real.sqrt (ℓ : ℝ) := by
      have hdiff : (kt m' ℓ b t : ℝ) - ((ℓ : ℝ) + 1) / 2 =
          (-(b : ℝ) - ((s t : ℝ) - (s (m' - t) : ℝ))) / 2 := by linarith
      rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hb_r : (b : ℝ) ≤ 1 := by exact_mod_cast hb
      have hsqrt1 : 1 ≤ Real.sqrt (ℓ : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        have : (1000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_1000
        linarith
      have htri : |-(b : ℝ) - ((s t : ℝ) - (s (m' - t) : ℝ))| ≤
          (b : ℝ) + |(s t : ℝ) - (s (m' - t) : ℝ)| := by
        rw [sub_eq_add_neg]
        refine le_trans (abs_add_le _ _) ?_
        rw [abs_neg, abs_neg, abs_of_nonneg (Nat.cast_nonneg b)]
      linarith
    exact b_ell_lower_57 hℓ_1000 hk_abs
  rw [two_mul_Nodd_eq hℓ1 hb hm]
  have hsub_sum : ∑ t ∈ Good, (2 : ℝ) ^ ℓ * b_ell ℓ (kt m' ℓ b t) ≤
      ∑ t ∈ goodT m' ℓ b, (2 : ℝ) ^ ℓ * b_ell ℓ (kt m' ℓ b t) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg sdiff_subset fun t _ _ => ?_
    refine mul_nonneg (by positivity) ?_
    unfold b_ell; split_ifs <;> positivity
  have hgood_sum : (Good.card : ℝ) * ((2 : ℝ) ^ ℓ * (Real.exp (-60) / (4 * Real.sqrt (ℓ : ℝ)))) ≤
      ∑ t ∈ Good, (2 : ℝ) ^ ℓ * b_ell ℓ (kt m' ℓ b t) := by
    calc (Good.card : ℝ) * ((2 : ℝ) ^ ℓ * (Real.exp (-60) / (4 * Real.sqrt (ℓ : ℝ))))
        = ∑ _t ∈ Good, (2 : ℝ) ^ ℓ * (Real.exp (-60) / (4 * Real.sqrt (ℓ : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Good, (2 : ℝ) ^ ℓ * b_ell ℓ (kt m' ℓ b t) :=
          Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hGood_bell t ht) (by positivity)
  have hsqrt_le : Real.sqrt (ℓ : ℝ) ≤ Real.sqrt (L : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast le_of_lt hℓ_hi)
  have hn_le_r : (n : ℝ) ≤ ((m' : ℝ) + 1) * (2 : ℝ) ^ ℓ := by exact_mod_cast hn_le
  have hstep : (3 / 80 * Real.exp (-60)) * (n : ℝ) / Real.sqrt (L : ℝ) ≤
      (Good.card : ℝ) * ((2 : ℝ) ^ ℓ * (Real.exp (-60) / (4 * Real.sqrt (ℓ : ℝ)))) := by
    have h1 : (3 / 80 * Real.exp (-60)) * (n : ℝ) / Real.sqrt (L : ℝ) ≤
        (3 / 80 * Real.exp (-60)) * (((m' : ℝ) + 1) * (2 : ℝ) ^ ℓ) / Real.sqrt (ℓ : ℝ) := by
      have hnum : (3 / 80 * Real.exp (-60)) * (n : ℝ) ≤
          (3 / 80 * Real.exp (-60)) * (((m' : ℝ) + 1) * (2 : ℝ) ^ ℓ) :=
        mul_le_mul_of_nonneg_left hn_le_r (by positivity)
      calc (3 / 80 * Real.exp (-60)) * (n : ℝ) / Real.sqrt (L : ℝ)
          ≤ (3 / 80 * Real.exp (-60)) * (((m' : ℝ) + 1) * (2 : ℝ) ^ ℓ) / Real.sqrt (L : ℝ) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (3 / 80 * Real.exp (-60)) * (((m' : ℝ) + 1) * (2 : ℝ) ^ ℓ) / Real.sqrt (ℓ : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity)) hsqrt_le
    refine le_trans h1 ?_
    have h2 : (3 / 80 * Real.exp (-60)) * (((m' : ℝ) + 1) * (2 : ℝ) ^ ℓ) / Real.sqrt (ℓ : ℝ) =
        (3 / 20 * ((m' : ℝ) + 1)) * ((2 : ℝ) ^ ℓ * (Real.exp (-60) / (4 * Real.sqrt (ℓ : ℝ)))) := by
      ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right hGood_card (by positivity)
  exact le_trans hstep (le_trans hgood_sum hsub_sum)

/-- Dyadic sum of `thm_e34_L_57` down to `0.57 L`. -/
lemma sum_Ht_sub_bell_thetaI_57 {L ℓ m b : ℕ} (hL : 10 ^ 12 ≤ L)
    (hℓ_lo : (57 : ℝ) / 100 * (L : ℝ) ≤ (ℓ : ℝ))
    (hℓ_hi : (ℓ : ℝ) ≤ (L : ℝ) - 2 * Real.logb 2 (L : ℝ) - 9)
    (hb : b ≤ 1) (hm : 1 ≤ m)
    (hn_lo : 2 ^ (L - 1) ≤ m * 2 ^ ℓ + b * (2 ^ ℓ - 1))
    (hn_hi : m * 2 ^ ℓ + b * (2 ^ ℓ - 1) < 2 ^ L) :
    let n := m * 2 ^ ℓ + b * (2 ^ ℓ - 1)
    let m' := m - 1 + b
    let A := L - ℓ
    let A₁ := A - Nat.ceil (2 * Real.logb 2 (L : ℝ))
    |D5E34C.primeSum n - ∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
        b_ell ℓ (kt m' ℓ b t) * thetaI ℓ t| ≤ 7.5 * EL L * (n : ℝ) := by
  intro n m' A A₁
  have hLr : (10 ^ 12 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hlog_nn : 0 ≤ Real.logb 2 (L : ℝ) := Real.logb_nonneg (by norm_num) (by linarith)
  have hℓ_lt_L : ℓ < L := by
    have : (ℓ : ℝ) < (L : ℝ) := by linarith
    exact_mod_cast this
  have hℓ2 : 2 ≤ ℓ := by
    have : (2 : ℝ) ≤ (ℓ : ℝ) := by linarith
    exact_mod_cast this
  have hA1_ge : 8 ≤ A₁ := by
    have hA_r : (A : ℝ) = (L : ℝ) - (ℓ : ℝ) := by rw [Nat.cast_sub (by omega)]
    have hceil : (Nat.ceil (2 * Real.logb 2 (L : ℝ)) : ℝ) < 2 * Real.logb 2 (L : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have hle : Nat.ceil (2 * Real.logb 2 (L : ℝ)) + 8 ≤ A := by
      have : ((Nat.ceil (2 * Real.logb 2 (L : ℝ)) + 8 : ℕ) : ℝ) < (A : ℝ) := by
        push_cast; linarith
      exact le_of_lt (by exact_mod_cast this)
    omega
  have hm'_lt : m' < 2 ^ A := by
    have h1 : m' * 2 ^ ℓ < 2 ^ L := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
      · have : m' ≤ m - 1 := by dsimp [m']; omega
        have : m' * 2 ^ ℓ ≤ m * 2 ^ ℓ := Nat.mul_le_mul_right _ (by omega)
        omega
      · have : m' = m := by dsimp [m']; omega
        rw [this]; omega
    have h2 : 2 ^ L = 2 ^ A * 2 ^ ℓ := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [h2] at h1
    exact (Nat.mul_lt_mul_right (by positivity : 0 < 2 ^ ℓ)).mp h1
  have hsplit : ∑ t ∈ goodT m' ℓ b, Ht ℓ t (kt m' ℓ b t) =
      (∑ t ∈ (goodT m' ℓ b).filter (fun t => t < 2 ^ A₁), Ht ℓ t (kt m' ℓ b t)) +
      (∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t), Ht ℓ t (kt m' ℓ b t)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (goodT m' ℓ b) (fun t => t < 2 ^ A₁)]
    congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext t; simp [not_lt]
  have htail_le : |∑ t ∈ (goodT m' ℓ b).filter (fun t => t < 2 ^ A₁), Ht ℓ t (kt m' ℓ b t)| ≤
      Real.log 4 * (2 : ℝ) ^ (ℓ + A₁) := by
    have hnn : 0 ≤ ∑ t ∈ (goodT m' ℓ b).filter (fun t => t < 2 ^ A₁), Ht ℓ t (kt m' ℓ b t) := by
      refine Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun p hp => ?_
      exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.1.one_le)
    rw [abs_of_nonneg hnn]
    calc ∑ t ∈ (goodT m' ℓ b).filter (fun t => t < 2 ^ A₁), Ht ℓ t (kt m' ℓ b t)
        ≤ ∑ t ∈ range (2 ^ A₁), thetaI ℓ t := by
          calc ∑ t ∈ (goodT m' ℓ b).filter (fun t => t < 2 ^ A₁), Ht ℓ t (kt m' ℓ b t)
              ≤ ∑ t ∈ (goodT m' ℓ b).filter (fun t => t < 2 ^ A₁), thetaI ℓ t := by
                refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
                · intro p hp; simp only [mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
                · intro p hp _; exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
            _ ≤ ∑ t ∈ range (2 ^ A₁), thetaI ℓ t := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ =>
                  Finset.sum_nonneg fun p hp => Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le))
                intro t ht; simp only [mem_filter, mem_range] at ht ⊢; exact ht.2
      _ ≤ Chebyshev.theta ((2 ^ (ℓ + A₁) : ℕ) : ℝ) := by
          unfold thetaI Chebyshev.theta
          rw [← Finset.sum_biUnion]
          · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ =>
              Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le))
            intro p hp
            simp only [mem_biUnion, mem_range, mem_filter, mem_Ico, mem_Ioc, Nat.floor_natCast] at hp ⊢
            rcases hp with ⟨t, ht, ⟨_, hhi⟩, hpr⟩
            have hpow : 2 ^ (ℓ + A₁) = 2 ^ A₁ * 2 ^ ℓ := by rw [pow_add, mul_comm]
            exact ⟨⟨hpr.pos, by rw [hpow]; nlinarith⟩, hpr⟩
          · intro t₁ _ t₂ _ hne
            change Disjoint _ _
            rw [disjoint_left]; intro p hp1 hp2
            simp only [mem_filter, mem_Ico] at hp1 hp2
            have h1 : p / 2 ^ ℓ = t₁ := Nat.div_eq_of_lt_le hp1.1.1 hp1.1.2
            have h2 : p / 2 ^ ℓ = t₂ := Nat.div_eq_of_lt_le hp2.1.1 hp2.1.2
            omega
      _ ≤ Real.log 4 * ((2 ^ (ℓ + A₁) : ℕ) : ℝ) :=
          Chebyshev.theta_le_log4_mul_x (by positivity)
      _ = Real.log 4 * (2 : ℝ) ^ (ℓ + A₁) := by push_cast; rfl
  have hdyad_eq : ∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
        (Ht ℓ t (kt m' ℓ b t) - b_ell ℓ (kt m' ℓ b t) * thetaI ℓ t) =
      ∑ A' ∈ Ioc A₁ A,
        ∑ t ∈ Ico (2 ^ (A' - 1)) (2 ^ A'),
          (if t ∈ goodT m' ℓ b then (1 : ℝ) else 0) *
          (Ht ℓ t (kt m' ℓ b t) - b_ell ℓ (kt m' ℓ b t) * thetaI ℓ t) := by
    have hdisj : ∀ A₁' ∈ Ioc A₁ A, ∀ A₂' ∈ Ioc A₁ A, A₁' ≠ A₂' →
        Disjoint (Ico (2 ^ (A₁' - 1)) (2 ^ A₁')) (Ico (2 ^ (A₂' - 1)) (2 ^ A₂')) := by
      intro x _ y _ hne
      rw [disjoint_left]; intro t ht1 ht2
      simp only [mem_Ico] at ht1 ht2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 ^ x ≤ 2 ^ (y - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have : 2 ^ y ≤ 2 ^ (x - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    rw [← Finset.sum_biUnion hdisj]
    have hcov : (Ioc A₁ A).biUnion (fun A' => Ico (2 ^ (A' - 1)) (2 ^ A')) =
        Ico (2 ^ A₁) (2 ^ A) := by
      ext t
      simp only [mem_biUnion, mem_Ioc, mem_Ico]
      constructor
      · rintro ⟨A', ⟨h1, h2⟩, hlo, hhi⟩
        exact ⟨le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hlo,
               lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by norm_num) h2)⟩
      · rintro ⟨hlo, hhi⟩
        have ht0 : t ≠ 0 := by
          have : 1 ≤ 2 ^ A₁ := Nat.one_le_pow A₁ 2 (by norm_num); omega
        refine ⟨Nat.log 2 t + 1, ⟨?_, ?_⟩, ?_, ?_⟩
        · have : A₁ ≤ Nat.log 2 t := (Nat.le_log_iff_pow_le (by norm_num) ht0).mpr hlo
          omega
        · have : Nat.log 2 t < A := (Nat.log_lt_iff_lt_pow (by norm_num) ht0).mpr hhi
          omega
        · simp only [Nat.add_sub_cancel]; exact Nat.pow_log_le_self 2 ht0
        · exact Nat.lt_pow_succ_log_self (by norm_num) t
    rw [hcov]
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext t
    simp only [mem_filter, mem_Ico]
    constructor
    · rintro ⟨htT, htge⟩
      have ht_lt : t < 2 ^ A := by
        have : t ≤ m' := by simp only [goodT, mem_filter, mem_range] at htT; omega
        omega
      exact ⟨⟨htge, ht_lt⟩, htT⟩
    · rintro ⟨⟨htge, _⟩, htT⟩
      exact ⟨htT, htge⟩
  have hdyad_le : |∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
        (Ht ℓ t (kt m' ℓ b t) - b_ell ℓ (kt m' ℓ b t) * thetaI ℓ t)| ≤
      ∑ A' ∈ Ioc A₁ A, EL (ℓ + A') * (2 : ℝ) ^ (ℓ + A') := by
    rw [hdyad_eq]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun A' hA' => ?_)
    simp only [mem_Ioc] at hA'
    set L' := ℓ + A'
    have hL'_le_L : L' ≤ L := by omega
    have hL'_ge : 10 ^ 11 ≤ L' := by
      have : (10 ^ 11 : ℝ) ≤ (L' : ℝ) := by
        have : (ℓ : ℝ) ≤ (L' : ℝ) := by exact_mod_cast Nat.le_add_right ℓ A'
        linarith
      exact_mod_cast this
    have hℓ_lo' : (57 : ℝ) / 100 * (L' : ℝ) ≤ (ℓ : ℝ) := by
      have hL'r : (L' : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL'_le_L
      linarith
    have hℓ_hi' : ℓ + 7 ≤ L' := by omega
    let c : ℕ → ℂ := fun t => if t ∈ goodT m' ℓ b then 1 else 0
    have hc : ∀ t, ‖c t‖ ≤ 1 := by intro t; dsimp [c]; split_ifs <;> simp
    have hmain := thm_e34_L_57 hL'_ge hℓ_lo' hℓ_hi' hc (kt m' ℓ b)
    dsimp only at hmain
    have hA'_eq : L' - ℓ = A' := by omega
    rw [hA'_eq] at hmain
    have heq_cast : (∑ t ∈ Ico (2 ^ (A' - 1)) (2 ^ A'),
        c t * (((Ht ℓ t (kt m' ℓ b t) : ℝ) : ℂ) - ((b_ell ℓ (kt m' ℓ b t) : ℝ) : ℂ) * ((thetaI ℓ t : ℝ) : ℂ))) =
        (((∑ t ∈ Ico (2 ^ (A' - 1)) (2 ^ A'),
          (if t ∈ goodT m' ℓ b then (1 : ℝ) else 0) *
          (Ht ℓ t (kt m' ℓ b t) - b_ell ℓ (kt m' ℓ b t) * thetaI ℓ t)) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp [c]; split_ifs <;> simp
    rw [heq_cast, Complex.norm_real, Real.norm_eq_abs] at hmain
    exact hmain
  have h2L_le : (2 : ℝ) ^ L ≤ 2 * (n : ℝ) := by
    have h1 : 2 ^ L = 2 * 2 ^ (L - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have : 2 ^ L ≤ 2 * n := by omega
    exact_mod_cast this
  have hEL_sum : ∑ A' ∈ Ioc A₁ A, EL (ℓ + A') * (2 : ℝ) ^ (ℓ + A') ≤
      7.25 * EL L * (n : ℝ) := by
    have hEL_rat : ∀ A' ∈ Ioc A₁ A, EL (ℓ + A') ≤ EL L / (57 / 100) := by
      intro A' hA'
      simp only [mem_Ioc] at hA'
      unfold EL
      have hL'_pos : (0 : ℝ) < ((ℓ + A' : ℕ) : ℝ) := by positivity
      have hL'_lo : (57 : ℝ) / 100 * (L : ℝ) ≤ ((ℓ + A' : ℕ) : ℝ) := by
        have : (ℓ : ℝ) ≤ ((ℓ + A' : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right ℓ A'
        linarith
      have hlog_le : Real.logb 2 ((ℓ + A' : ℕ) : ℝ) ≤ Real.logb 2 (L : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) hL'_pos (by exact_mod_cast (by omega : ℓ + A' ≤ L))
      have hlog_nn' : 0 ≤ Real.logb 2 ((ℓ + A' : ℕ) : ℝ) :=
        Real.logb_nonneg (by norm_num) (by linarith)
      have hcube : (Real.logb 2 ((ℓ + A' : ℕ) : ℝ)) ^ 3 ≤ (Real.logb 2 (L : ℝ)) ^ 3 :=
        pow_le_pow_left₀ hlog_nn' hlog_le 3
      calc 3e11 * (Real.logb 2 ((ℓ + A' : ℕ) : ℝ)) ^ 3 / ((ℓ + A' : ℕ) : ℝ)
          ≤ 3e11 * (Real.logb 2 (L : ℝ)) ^ 3 / ((ℓ + A' : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcube (by norm_num)) hL'_pos.le
        _ ≤ 3e11 * (Real.logb 2 (L : ℝ)) ^ 3 / ((57 : ℝ) / 100 * (L : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hL'_lo
        _ = (3e11 * (Real.logb 2 (L : ℝ)) ^ 3 / (L : ℝ)) / (57 / 100) := by ring
    have h1 : ∑ A' ∈ Ioc A₁ A, EL (ℓ + A') * (2 : ℝ) ^ (ℓ + A') ≤
        ∑ A' ∈ Ioc A₁ A, (EL L / (57 / 100)) * (2 : ℝ) ^ (ℓ + A') :=
      Finset.sum_le_sum fun A' hA' => mul_le_mul_of_nonneg_right (hEL_rat A' hA') (by positivity)
    rw [← Finset.mul_sum] at h1
    have hgeom : ∑ A' ∈ Ioc A₁ A, (2 : ℝ) ^ (ℓ + A') ≤ 2 * (2 : ℝ) ^ L := by
      have hsub : ∑ A' ∈ Ioc A₁ A, (2 : ℝ) ^ (ℓ + A') ≤ ∑ k ∈ range (L + 1), (2 : ℝ) ^ k := by
        have hinj : ∑ A' ∈ Ioc A₁ A, (2 : ℝ) ^ (ℓ + A') =
            ∑ k ∈ (Ioc A₁ A).image (fun A' => ℓ + A'), (2 : ℝ) ^ k := by
          rw [Finset.sum_image (fun a _ b _ h => by omega)]
        rw [hinj]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro k hk
        simp only [mem_image, mem_Ioc, mem_range] at hk ⊢
        rcases hk with ⟨A', ⟨_, h2⟩, rfl⟩; omega
      have hsum_pow : ∑ k ∈ range (L + 1), (2 : ℝ) ^ k = (2 : ℝ) ^ (L + 1) - 1 := by
        have := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (L + 1)
        linarith
      rw [hsum_pow, pow_succ] at hsub; linarith
    have hEL_nn : 0 ≤ EL L := by unfold EL; positivity
    calc ∑ A' ∈ Ioc A₁ A, EL (ℓ + A') * (2 : ℝ) ^ (ℓ + A')
        ≤ (EL L / (57 / 100)) * (2 * (2 : ℝ) ^ L) :=
          le_trans h1 (mul_le_mul_of_nonneg_left hgeom (by positivity))
      _ ≤ (EL L / (57 / 100)) * (2 * (2 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ 7.25 * EL L * (n : ℝ) := by
          have : 0 ≤ EL L * (n : ℝ) := mul_nonneg hEL_nn (Nat.cast_nonneg n)
          have heq : (EL L / (57 / 100)) * (2 * (2 * (n : ℝ))) = (400 / 57) * (EL L * (n : ℝ)) := by ring
          rw [heq]; linarith [show (400 : ℝ) / 57 ≤ 7.25 by norm_num]
  have hsmall : Real.log 2 + Real.log 4 * (2 : ℝ) ^ (ℓ + A₁) ≤ 0.25 * EL L * (n : ℝ) := by
    have h2A1 : (2 : ℝ) ^ (ℓ + A₁) ≤ 2 * (n : ℝ) / (L : ℝ) ^ 2 := by
      have hLsq : (L : ℝ) ^ 2 ≤ (2 : ℝ) ^ (Nat.ceil (2 * Real.logb 2 (L : ℝ))) := by
        have h1 : (L : ℝ) ^ 2 = (2 : ℝ) ^ (2 * Real.logb 2 (L : ℝ)) := by
          rw [mul_comm, Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) (by linarith : (0 : ℝ) < (L : ℝ)),
            Real.rpow_two]
        rw [h1, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      have hadd : (ℓ + A₁) + Nat.ceil (2 * Real.logb 2 (L : ℝ)) = L := by omega
      have hmul : (2 : ℝ) ^ (ℓ + A₁) * (2 : ℝ) ^ (Nat.ceil (2 * Real.logb 2 (L : ℝ))) = (2 : ℝ) ^ L := by
        rw [← pow_add, hadd]
      rw [le_div_iff₀ (by positivity)]
      calc (2 : ℝ) ^ (ℓ + A₁) * (L : ℝ) ^ 2
          ≤ (2 : ℝ) ^ (ℓ + A₁) * (2 : ℝ) ^ (Nat.ceil (2 * Real.logb 2 (L : ℝ))) :=
            mul_le_mul_of_nonneg_left hLsq (by positivity)
        _ = (2 : ℝ) ^ L := hmul
        _ ≤ 2 * (n : ℝ) := h2L_le
    have hlog4 : Real.log 4 ≤ 2 := by
      have := Real.log_two_lt_d9
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hEL_big : 10 / (L : ℝ) ≤ 0.25 * EL L := by
      unfold EL
      have hlog1 : 1 ≤ Real.logb 2 (L : ℝ) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]; linarith
      have hcube : 1 ≤ (Real.logb 2 (L : ℝ)) ^ 3 := one_le_pow₀ hlog1
      have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
      rw [div_le_iff₀ hLpos]
      have : 0.25 * (3e11 * (Real.logb 2 (L : ℝ)) ^ 3 / (L : ℝ)) * (L : ℝ) =
          0.25 * 3e11 * (Real.logb 2 (L : ℝ)) ^ 3 := by
        field_simp [ne_of_gt hLpos]
      linarith
    have hn_ge_L : (L : ℝ) ≤ (n : ℝ) := by
      have : L ≤ 2 ^ (L - 1) := by
        have h1 : L - 1 < 2 ^ (L - 1) := Nat.lt_two_pow_self
        omega
      have : L ≤ n := le_trans this hn_lo
      exact_mod_cast this
    have h1 : Real.log 2 ≤ (n : ℝ) / (L : ℝ) := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < (L : ℝ))]; nlinarith
    have h2 : Real.log 4 * (2 : ℝ) ^ (ℓ + A₁) ≤ 4 * (n : ℝ) / (L : ℝ) ^ 2 := by
      have hmul := mul_le_mul hlog4 h2A1 (by positivity) (by norm_num)
      have heq : 2 * (2 * (n : ℝ) / (L : ℝ) ^ 2) = 4 * (n : ℝ) / (L : ℝ) ^ 2 := by ring
      linarith
    have h3 : 4 * (n : ℝ) / (L : ℝ) ^ 2 ≤ 4 * (n : ℝ) / (L : ℝ) := by
      refine div_le_div_of_nonneg_left (by positivity) (by linarith) ?_
      nlinarith
    have h4 : 10 * (n : ℝ) / (L : ℝ) ≤ 0.25 * EL L * (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hEL_big (Nat.cast_nonneg n)
      have heq : 10 / (L : ℝ) * (n : ℝ) = 10 * (n : ℝ) / (L : ℝ) := by ring
      linarith
    have hnn_nL : 0 ≤ (n : ℝ) / (L : ℝ) := by positivity
    have h5 : (n : ℝ) / (L : ℝ) + 4 * (n : ℝ) / (L : ℝ) ≤ 10 * (n : ℝ) / (L : ℝ) := by
      have : (n : ℝ) / (L : ℝ) + 4 * (n : ℝ) / (L : ℝ) = 5 * ((n : ℝ) / (L : ℝ)) := by ring
      have : 10 * (n : ℝ) / (L : ℝ) = 10 * ((n : ℝ) / (L : ℝ)) := by ring
      linarith
    linarith
  have h1 := D5E34C.primeSum_sub_sum_Ht hℓ2 hb hm
  have heq : D5E34C.primeSum n - ∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
        b_ell ℓ (kt m' ℓ b t) * thetaI ℓ t =
      (D5E34C.primeSum n - ∑ t ∈ goodT m' ℓ b, Ht ℓ t (kt m' ℓ b t)) +
      (∑ t ∈ (goodT m' ℓ b).filter (fun t => t < 2 ^ A₁), Ht ℓ t (kt m' ℓ b t)) +
      (∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
        (Ht ℓ t (kt m' ℓ b t) - b_ell ℓ (kt m' ℓ b t) * thetaI ℓ t)) := by
    rw [hsplit, Finset.sum_sub_distrib]; ring
  rw [heq]
  have htri1 := abs_add_le
    ((D5E34C.primeSum n - ∑ t ∈ goodT m' ℓ b, Ht ℓ t (kt m' ℓ b t)) +
     (∑ t ∈ (goodT m' ℓ b).filter (fun t => t < 2 ^ A₁), Ht ℓ t (kt m' ℓ b t)))
    (∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
      (Ht ℓ t (kt m' ℓ b t) - b_ell ℓ (kt m' ℓ b t) * thetaI ℓ t))
  have htri2 := abs_add_le
    (D5E34C.primeSum n - ∑ t ∈ goodT m' ℓ b, Ht ℓ t (kt m' ℓ b t))
    (∑ t ∈ (goodT m' ℓ b).filter (fun t => t < 2 ^ A₁), Ht ℓ t (kt m' ℓ b t))
  linarith

/-- **Paper D5, Theorem `thm:bot57-run` (asymptotic form)**.
Assuming `SaffariVaughan1977_Huxley1972`, there exist `L₀` and `C_avg > 0` such that for all
`L ≥ L₀` and every `L`-bit integer `n = m * 2^ℓ + b * (2^ℓ - 1)` with `b ∈ {0, 1}`, `m ≥ 1`,
and `0.57 L ≤ ℓ ≤ L - 2 log₂ L - 9`,
`|D5E34C.primeSum n - 2 * Nodd n| ≤ C_avg * n / (L √L) + 8 * EL L * n`. -/
theorem thm_bot57_run_asymp (hSV : SaffariVaughan1977_Huxley1972) :
    ∃ (L₀ : ℕ) (C_avg : ℝ), 0 < C_avg ∧
      ∀ L ℓ m b : ℕ, L₀ ≤ L →
        (57 : ℝ) / 100 * (L : ℝ) ≤ (ℓ : ℝ) →
        (ℓ : ℝ) ≤ (L : ℝ) - 2 * Real.logb 2 (L : ℝ) - 9 →
        b ≤ 1 → 1 ≤ m →
        2 ^ (L - 1) ≤ m * 2 ^ ℓ + b * (2 ^ ℓ - 1) →
        m * 2 ^ ℓ + b * (2 ^ ℓ - 1) < 2 ^ L →
        let n := m * 2 ^ ℓ + b * (2 ^ ℓ - 1)
        |D5E34C.primeSum n - 2 * (Nodd n : ℝ)| ≤
          C_avg * (n : ℝ) / ((L : ℝ) * Real.sqrt (L : ℝ)) + 8 * EL L * (n : ℝ) := by
  obtain ⟨L_sv, C_avg, hC_avg, havg⟩ := lem_bot57_avg hSV
  refine ⟨max L_sv (10 ^ 12), C_avg, hC_avg,
    fun L ℓ m b hL hℓ_lo hℓ_hi hb hm hn_lo hn_hi => ?_⟩
  intro n
  set m' := m - 1 + b
  set A := L - ℓ
  set A₁ := A - Nat.ceil (2 * Real.logb 2 (L : ℝ))
  have hL12 : 10 ^ 12 ≤ L := le_trans (le_max_right _ _) hL
  have hL_sv : L_sv ≤ L := le_trans (le_max_left _ _) hL
  have hLr : (10 ^ 12 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL12
  have hlog_nn : 0 ≤ Real.logb 2 (L : ℝ) := Real.logb_nonneg (by norm_num) (by linarith)
  have hℓ_lt_L : ℓ < L := by
    have : (ℓ : ℝ) < (L : ℝ) := by linarith
    exact_mod_cast this
  have hℓ1 : 1 ≤ ℓ := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) := by linarith
    exact_mod_cast this
  have hA1_ge : 8 ≤ A₁ := by
    have hA_r : (A : ℝ) = (L : ℝ) - (ℓ : ℝ) := by rw [Nat.cast_sub (by omega)]
    have hceil : (Nat.ceil (2 * Real.logb 2 (L : ℝ)) : ℝ) < 2 * Real.logb 2 (L : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have hle : Nat.ceil (2 * Real.logb 2 (L : ℝ)) + 8 ≤ A := by
      have : ((Nat.ceil (2 * Real.logb 2 (L : ℝ)) + 8 : ℕ) : ℝ) < (A : ℝ) := by
        push_cast; linarith
      exact le_of_lt (by exact_mod_cast this)
    omega
  have hstep1 := sum_Ht_sub_bell_thetaI_57 hL12 hℓ_lo hℓ_hi hb hm hn_lo hn_hi
  have hstep2 := havg L ℓ m b hL_sv hℓ_lo hℓ_hi hb hm hn_lo hn_hi
  have hstep3 : |∑ t ∈ (goodT m' ℓ b).filter (fun t => t < 2 ^ A₁),
        (2 : ℝ) ^ ℓ * b_ell ℓ (kt m' ℓ b t)| ≤ 0.5 * EL L * (n : ℝ) := by
    have hnn : 0 ≤ ∑ t ∈ (goodT m' ℓ b).filter (fun t => t < 2 ^ A₁),
        (2 : ℝ) ^ ℓ * b_ell ℓ (kt m' ℓ b t) := by
      refine Finset.sum_nonneg fun t _ => mul_nonneg (by positivity) ?_
      unfold b_ell; split_ifs <;> positivity
    rw [abs_of_nonneg hnn]
    have hb_le1 : ∀ t, b_ell ℓ (kt m' ℓ b t) ≤ 1 := by
      intro t; unfold b_ell; split_ifs with hk
      · rw [div_le_one (by positivity)]
        have : (ℓ - 1).choose ((kt m' ℓ b t - 1).toNat) ≤ 2 ^ (ℓ - 1) := by
          calc (ℓ - 1).choose ((kt m' ℓ b t - 1).toNat)
              ≤ ∑ i ∈ range (ℓ - 1 + 1), (ℓ - 1).choose i := by
                refine Finset.single_le_sum (fun _ _ => Nat.zero_le _) ?_
                simp only [mem_range]; omega
            _ = 2 ^ (ℓ - 1) := Nat.sum_range_choose (ℓ - 1)
        exact_mod_cast this
      · norm_num
    have hle_2 : ∑ t ∈ (goodT m' ℓ b).filter (fun t => t < 2 ^ A₁),
        (2 : ℝ) ^ ℓ * b_ell ℓ (kt m' ℓ b t) ≤ (2 : ℝ) ^ (ℓ + A₁) := by
      calc ∑ t ∈ (goodT m' ℓ b).filter (fun t => t < 2 ^ A₁),
              (2 : ℝ) ^ ℓ * b_ell ℓ (kt m' ℓ b t)
          ≤ ∑ _t ∈ range (2 ^ A₁), (2 : ℝ) ^ ℓ := by
            calc ∑ t ∈ (goodT m' ℓ b).filter (fun t => t < 2 ^ A₁),
                    (2 : ℝ) ^ ℓ * b_ell ℓ (kt m' ℓ b t)
                ≤ ∑ _t ∈ (goodT m' ℓ b).filter (fun t => t < 2 ^ A₁), (2 : ℝ) ^ ℓ :=
                  Finset.sum_le_sum fun t _ => by
                    nlinarith [hb_le1 t, pow_pos (by norm_num : (0 : ℝ) < 2) ℓ]
              _ ≤ ∑ _t ∈ range (2 ^ A₁), (2 : ℝ) ^ ℓ := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
                  intro t ht; simp only [mem_filter, mem_range] at ht ⊢; exact ht.2
        _ = (2 : ℝ) ^ (ℓ + A₁) := by
            rw [Finset.sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
              pow_add]; ring
    have h2A1 : (2 : ℝ) ^ (ℓ + A₁) ≤ 2 * (n : ℝ) / (L : ℝ) ^ 2 := by
      have h2L_le : (2 : ℝ) ^ L ≤ 2 * (n : ℝ) := by
        have h1 : 2 ^ L = 2 * 2 ^ (L - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        have : 2 ^ L ≤ 2 * n := by omega
        exact_mod_cast this
      have hLsq : (L : ℝ) ^ 2 ≤ (2 : ℝ) ^ (Nat.ceil (2 * Real.logb 2 (L : ℝ))) := by
        have h1 : (L : ℝ) ^ 2 = (2 : ℝ) ^ (2 * Real.logb 2 (L : ℝ)) := by
          rw [mul_comm, Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) (by linarith : (0 : ℝ) < (L : ℝ)),
            Real.rpow_two]
        rw [h1, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      have hadd : (ℓ + A₁) + Nat.ceil (2 * Real.logb 2 (L : ℝ)) = L := by omega
      have hmul : (2 : ℝ) ^ (ℓ + A₁) * (2 : ℝ) ^ (Nat.ceil (2 * Real.logb 2 (L : ℝ))) = (2 : ℝ) ^ L := by
        rw [← pow_add, hadd]
      rw [le_div_iff₀ (by positivity)]
      calc (2 : ℝ) ^ (ℓ + A₁) * (L : ℝ) ^ 2
          ≤ (2 : ℝ) ^ (ℓ + A₁) * (2 : ℝ) ^ (Nat.ceil (2 * Real.logb 2 (L : ℝ))) :=
            mul_le_mul_of_nonneg_left hLsq (by positivity)
        _ = (2 : ℝ) ^ L := hmul
        _ ≤ 2 * (n : ℝ) := h2L_le
    have hEL_big : 2 / (L : ℝ) ^ 2 ≤ 0.5 * EL L := by
      unfold EL
      have hlog1 : 1 ≤ Real.logb 2 (L : ℝ) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]; linarith
      have hcube : 1 ≤ (Real.logb 2 (L : ℝ)) ^ 3 := one_le_pow₀ hlog1
      have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
      rw [div_le_iff₀ (by positivity)]
      have : 0.5 * (3e11 * (Real.logb 2 (L : ℝ)) ^ 3 / (L : ℝ)) * (L : ℝ) ^ 2 =
          0.5 * 3e11 * (Real.logb 2 (L : ℝ)) ^ 3 * (L : ℝ) := by
        field_simp [ne_of_gt hLpos]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hEL_big (Nat.cast_nonneg n)
    have heq : 2 / (L : ℝ) ^ 2 * (n : ℝ) = 2 * (n : ℝ) / (L : ℝ) ^ 2 := by ring
    linarith
  have hNodd_split : 2 * (Nodd n : ℝ) =
      (∑ t ∈ (goodT m' ℓ b).filter (fun t => t < 2 ^ A₁), (2 : ℝ) ^ ℓ * b_ell ℓ (kt m' ℓ b t)) +
      (∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t), (2 : ℝ) ^ ℓ * b_ell ℓ (kt m' ℓ b t)) := by
    rw [two_mul_Nodd_eq hℓ1 hb hm, ← Finset.sum_filter_add_sum_filter_not (goodT m' ℓ b) (fun t => t < 2 ^ A₁)]
    congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext t; simp [not_lt]
  have hdiff_eq : D5E34C.primeSum n - 2 * (Nodd n : ℝ) =
      (D5E34C.primeSum n - ∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
        b_ell ℓ (kt m' ℓ b t) * thetaI ℓ t) +
      (∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
        b_ell ℓ (kt m' ℓ b t) * (thetaI ℓ t - (2 : ℝ) ^ ℓ)) -
      (∑ t ∈ (goodT m' ℓ b).filter (fun t => t < 2 ^ A₁),
        (2 : ℝ) ^ ℓ * b_ell ℓ (kt m' ℓ b t)) := by
    rw [hNodd_split]
    have hmul_sub : ∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
        b_ell ℓ (kt m' ℓ b t) * (thetaI ℓ t - (2 : ℝ) ^ ℓ) =
      (∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
        b_ell ℓ (kt m' ℓ b t) * thetaI ℓ t) -
      (∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
        (2 : ℝ) ^ ℓ * b_ell ℓ (kt m' ℓ b t)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun t _ => by ring
    rw [hmul_sub]; ring
  rw [hdiff_eq]
  have htri1 := abs_sub
    ((D5E34C.primeSum n - ∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
      b_ell ℓ (kt m' ℓ b t) * thetaI ℓ t) +
     (∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
      b_ell ℓ (kt m' ℓ b t) * (thetaI ℓ t - (2 : ℝ) ^ ℓ)))
    (∑ t ∈ (goodT m' ℓ b).filter (fun t => t < 2 ^ A₁),
      (2 : ℝ) ^ ℓ * b_ell ℓ (kt m' ℓ b t))
  have htri2 := abs_add_le
    (D5E34C.primeSum n - ∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
      b_ell ℓ (kt m' ℓ b t) * thetaI ℓ t)
    (∑ t ∈ (goodT m' ℓ b).filter (fun t => 2 ^ A₁ ≤ t),
      b_ell ℓ (kt m' ℓ b t) * (thetaI ℓ t - (2 : ℝ) ^ ℓ))
  linarith

/-- **Paper D5, Theorem `thm:bot57-run` (lower bound and representation)**.
Assuming `SaffariVaughan1977_Huxley1972`, there exist absolute constants `L₆'` and `c₆' > 0`
such that for every `L ≥ L₆'` and every `L`-bit integer `n = m * 2^ℓ + b * (2^ℓ - 1)` with
`b ∈ {0, 1}`, `m ≥ 1`, `0.57 L ≤ ℓ ≤ L - 2 log₂ L - 9`, not in `{2^k - 1 : k odd}` and not a
power of `4`, `c₆' * n / √L ≤ D5E34C.primeSum n`, and in particular `n = p + (n - p)` for a prime
`p < n` with `s(p) = s(n - p)`. -/
theorem thm_bot57_run (hSV : SaffariVaughan1977_Huxley1972) :
    ∃ (L₆' : ℕ) (c₆' : ℝ), 0 < c₆' ∧
      ∀ L ℓ m b : ℕ, L₆' ≤ L →
        (57 : ℝ) / 100 * (L : ℝ) ≤ (ℓ : ℝ) →
        (ℓ : ℝ) ≤ (L : ℝ) - 2 * Real.logb 2 (L : ℝ) - 9 →
        b ≤ 1 → 1 ≤ m →
        2 ^ (L - 1) ≤ m * 2 ^ ℓ + b * (2 ^ ℓ - 1) →
        m * 2 ^ ℓ + b * (2 ^ ℓ - 1) < 2 ^ L →
        let n := m * 2 ^ ℓ + b * (2 ^ ℓ - 1)
        ¬ IsOddMersenne n → ¬ IsPow4 n →
        c₆' * (n : ℝ) / Real.sqrt (L : ℝ) ≤ D5E34C.primeSum n ∧
        ∃ p : ℕ, p.Prime ∧ p < n ∧ 0 < n - p ∧ s p = s (n - p) := by
  set c_low : ℝ := 3 / 80 * Real.exp (-60)
  have hc_low : 0 < c_low := by positivity
  obtain ⟨L₁, C_avg, hC_avg, hL₁⟩ := thm_bot57_run_asymp hSV
  have hEL_tend : Filter.Tendsto (fun L : ℕ => 8 * EL L * Real.sqrt (L : ℝ))
      Filter.atTop (nhds 0) := by
    have hlog : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ 3 / x ^ ((1 : ℝ) / 2))
        Filter.atTop (nhds 0) := by
      have h2 := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)
      have h3 : Filter.Tendsto (fun x : ℝ => (Real.log x / x ^ ((1 : ℝ) / 6)) ^ 3)
          Filter.atTop (nhds 0) := by
        simpa using h2.tendsto_div_nhds_zero.pow 3
      refine h3.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      rw [div_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 6)) 3, ← Real.rpow_mul (le_of_lt hx)]
      congr 2; norm_num
    have hnat := hlog.comp tendsto_natCast_atTop_atTop
    have hscaled : Filter.Tendsto
        (fun L : ℕ => (8 * 3e11 / (Real.log 2) ^ 3) *
          ((Real.log (L : ℝ)) ^ 3 / (L : ℝ) ^ ((1 : ℝ) / 2)))
        Filter.atTop (nhds 0) := by
      simpa using hnat.const_mul (8 * 3e11 / (Real.log 2) ^ 3)
    refine hscaled.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with L hL
    have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
    unfold EL Real.logb
    rw [Real.sqrt_eq_rpow]
    have hdiv : (L : ℝ) ^ ((1 : ℝ) / 2) / (L : ℝ) = 1 / (L : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [div_eq_div_iff (ne_of_gt hLpos) (by positivity), one_mul,
        ← Real.rpow_add hLpos]; norm_num
    have : 8 * (3e11 * (Real.log (L : ℝ) / Real.log 2) ^ 3 / (L : ℝ)) * (L : ℝ) ^ ((1 : ℝ) / 2) =
        (8 * 3e11 / (Real.log 2) ^ 3) * ((Real.log (L : ℝ)) ^ 3 * ((L : ℝ) ^ ((1 : ℝ) / 2) / (L : ℝ))) := by
      ring
    rw [this, hdiv]; ring
  obtain ⟨L₂, hL₂⟩ := Filter.eventually_atTop.mp
    (hEL_tend.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < c_low / 4)))
  set L₃ := Nat.ceil (4 * C_avg / c_low) + 1
  refine ⟨max (max L₁ L₂) (max L₃ 2000), c_low / 2, by positivity,
    fun L ℓ m b hL hℓ_lo hℓ_hi hb hm hn_lo hn_hi hnotM hnot4 => ?_⟩
  set n := m * 2 ^ ℓ + b * (2 ^ ℓ - 1)
  have hL2000 : 2000 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hL_L3 : L₃ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL_L1 : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL_L2 : L₂ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hℓ_lt_L : ℓ < L := by
    have hLr : (2000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2000
    have hlog_nn := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith : (1 : ℝ) ≤ (L : ℝ))
    have : (ℓ : ℝ) < (L : ℝ) := by linarith
    exact_mod_cast this
  have hasymp := hL₁ L ℓ m b hL_L1 hℓ_lo hℓ_hi hb hm hn_lo hn_hi
  have hNodd_lo := two_mul_Nodd_lower_57 hL2000 hℓ_lo hℓ_lt_L hb hm hn_hi hnotM hnot4
  have hEL_small : 8 * EL L * Real.sqrt (L : ℝ) ≤ c_low / 4 := by
    have hball := hL₂ L hL_L2
    rw [Real.dist_eq, sub_zero] at hball
    have hEL_nn : 0 ≤ 8 * EL L * Real.sqrt (L : ℝ) := by
      unfold EL
      have hLr : (2000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2000
      have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith : (1 : ℝ) ≤ (L : ℝ))
      positivity
    rw [abs_of_nonneg hEL_nn] at hball
    exact le_of_lt hball
  have h8EL : 8 * EL L * (n : ℝ) ≤ (c_low / 4) * (n : ℝ) / Real.sqrt (L : ℝ) := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have := mul_le_mul_of_nonneg_right hEL_small (Nat.cast_nonneg n)
    linarith
  have hCavg_small : C_avg * (n : ℝ) / ((L : ℝ) * Real.sqrt (L : ℝ)) ≤
      (c_low / 4) * (n : ℝ) / Real.sqrt (L : ℝ) := by
    have hL_ge : 4 * C_avg / c_low ≤ (L : ℝ) := by
      have h1 : 4 * C_avg / c_low ≤ (Nat.ceil (4 * C_avg / c_low) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (4 * C_avg / c_low) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : Nat.ceil (4 * C_avg / c_low) ≤ L)
      linarith
    have hC_L : C_avg / (L : ℝ) ≤ c_low / 4 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < L)]
      rw [div_le_iff₀ hc_low] at hL_ge
      linarith
    have h1 : C_avg * (n : ℝ) / ((L : ℝ) * Real.sqrt (L : ℝ)) =
        (C_avg / (L : ℝ)) * ((n : ℝ) / Real.sqrt (L : ℝ)) := by ring
    have h2 : (c_low / 4) * (n : ℝ) / Real.sqrt (L : ℝ) =
        (c_low / 4) * ((n : ℝ) / Real.sqrt (L : ℝ)) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right hC_L (by positivity)
  have hprime_lo : (c_low / 2) * (n : ℝ) / Real.sqrt (L : ℝ) ≤ D5E34C.primeSum n := by
    have h1 : 2 * (Nodd n : ℝ) - C_avg * (n : ℝ) / ((L : ℝ) * Real.sqrt (L : ℝ)) - 8 * EL L * (n : ℝ) ≤ D5E34C.primeSum n := by
      linarith [(abs_le.mp hasymp).1]
    have hsub : c_low * (n : ℝ) / Real.sqrt (L : ℝ) -
        (c_low / 4) * (n : ℝ) / Real.sqrt (L : ℝ) -
        (c_low / 4) * (n : ℝ) / Real.sqrt (L : ℝ) =
        (c_low / 2) * (n : ℝ) / Real.sqrt (L : ℝ) := by ring
    linarith
  refine ⟨hprime_lo, ?_⟩
  have hn_pos : 0 < n := by
    have : 1 ≤ 2 ^ (L - 1) := Nat.one_le_pow (L - 1) 2 (by norm_num)
    omega
  have hpos : 0 < D5E34C.primeSum n := lt_of_lt_of_le (by positivity) hprime_lo
  have hne : ((range n).filter (fun p => p.Prime ∧ s p = s (n - p))).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    unfold D5E34C.primeSum at hpos
    rw [hemp, Finset.sum_empty] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨p, hp⟩ := hne
  simp only [mem_filter, mem_range] at hp
  exact ⟨p, hp.2.1, hp.1, by omega, hp.2.2⟩

end DigitSums.D5Bot57

#print axioms DigitSums.D5Bot57.thm_e34_A_57
#print axioms DigitSums.D5Bot57.thm_e34_L_57
#print axioms DigitSums.D5Bot57.b_ell_upper
#print axioms DigitSums.D5Bot57.lem_bot57_avg
#print axioms DigitSums.D5Bot57.two_mul_Nodd_lower_57
#print axioms DigitSums.D5Bot57.thm_bot57_run_asymp
#print axioms DigitSums.D5Bot57.thm_bot57_run
