import DigitSums.D5FromUstarProof
import DigitSums.D5Within
import DigitSums.D5Rplus
import DigitSums.D5TheoremJ
import DigitSums.D5TheoremG

/-!
# D5 completion (work package B15)

Closes four fidelity gaps found by REF26 between Lean and the printed D5 paper.
-/

namespace DigitSums.D5Complete

open Finset Real ArithmeticFunction DigitSums
open scoped Nat

/-! ## Item 4: `lem:e34-facts`, the inequality `γ_β(λ) ≤ λ/2` -/

/-- **Paper: D5 §`sec:e34-short`, Lemma `lem:e34-facts`(b), label `lem:e34-facts`.**
`γ_β(λ) ≤ λ/2` for every real `λ ≥ 0` (the paper uses integer `λ ≥ 0`). Elementary. -/
theorem gammaBeta_le_half (β l : ℝ) (hl : 0 ≤ l) :
    DigitSums.D5FromUstarProof.gammaBeta β l ≤ l / 2 := by
  unfold DigitSums.D5FromUstarProof.gammaBeta
  have hd0 := dnorm_nonneg β
  have hd : dnorm β ≤ 1 / 2 := by
    unfold dnorm
    have := abs_sub_round β
    exact this
  have hl2 : Real.log 2 > 0.6931471803 := Real.log_two_gt_d9
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hfl : ((⌊l / 2⌋₊ : ℕ) : ℝ) ≤ l / 2 := Nat.floor_le (by linarith)
  have hfl0 : (0 : ℝ) ≤ ((⌊l / 2⌋₊ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hdsq : dnorm β ^ 2 ≤ 1 / 4 := by nlinarith
  have hc : Real.pi ^ 2 / (10 * Real.log 2) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]
  have hc0 : 0 ≤ Real.pi ^ 2 / (10 * Real.log 2) := by positivity
  calc Real.pi ^ 2 / (10 * Real.log 2) * dnorm β ^ 2 * (⌊l / 2⌋₊ : ℝ)
      ≤ 2 * (1 / 4) * (l / 2) := by gcongr
    _ ≤ l / 2 := by linarith


/-! ## Item 2: `lem:e19-arc`, second inequality, two-sided -/

open DigitSums.D5Within in
/-- `∫_ℝ x² e^{-b x²} dx = (1/(2b)) √(π/b)` for `b > 0` (integration by parts). -/
theorem gauss_sq {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = (1 / (2 * b)) * Real.sqrt (π / b) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => -(Real.exp (-b * x ^ 2)) / (2 * b))
      (x * Real.exp (-b * x ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => -b * x ^ 2) (-b * (2 * x)) x := by
      have := (hasDerivAt_pow 2 x).const_mul (-b)
      simpa using this
    have h2 := (Real.hasDerivAt_exp (-b * x ^ 2)).comp x h1
    have h3 := (h2.neg).div_const (2 * b)
    convert h3 using 1
    · funext y; simp [Function.comp]
    · field_simp
  have hI1 : MeasureTheory.Integrable (fun x : ℝ => x * Real.exp (-b * x ^ 2)) := by
    have := integrable_mul_exp_neg_mul_sq hb
    exact this
  have hI0 : MeasureTheory.Integrable (fun x : ℝ => Real.exp (-b * x ^ 2)) :=
    integrable_exp_neg_mul_sq hb
  have key := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x : ℝ => x) (u' := fun _ => (1 : ℝ))
    (v := fun x : ℝ => -(Real.exp (-b * x ^ 2)) / (2 * b))
    (v' := fun x : ℝ => x * Real.exp (-b * x ^ 2))
    (fun x _ => hasDerivAt_id x) (fun x _ => hd x) ?_ ?_ ?_
  · have e1 : (fun x : ℝ => x * (x * Real.exp (-b * x ^ 2))) =
        fun x => x ^ 2 * Real.exp (-b * x ^ 2) := by funext x; ring
    simp only [e1] at key
    rw [key]
    have e2 : (fun x : ℝ => (1 : ℝ) * (-(Real.exp (-b * x ^ 2)) / (2 * b))) =
        fun x => (-(1 / (2 * b))) * Real.exp (-b * x ^ 2) := by funext x; ring
    rw [e2, MeasureTheory.integral_const_mul, integral_gaussian]; ring
  · have e1 : (fun x : ℝ => x * (x * Real.exp (-b * x ^ 2))) =
        fun x => x ^ 2 * Real.exp (-b * x ^ 2) := by funext x; ring
    show MeasureTheory.Integrable (fun x : ℝ => x * (x * Real.exp (-b * x ^ 2)))
    rw [e1]
    have := integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
    simpa using this
  · show MeasureTheory.Integrable (fun x : ℝ => (1 : ℝ) * (-(Real.exp (-b * x ^ 2)) / (2 * b)))
    exact (hI0.div_const (2 * b)).neg.congr (by filter_upwards with x; simp; ring)
  · show MeasureTheory.Integrable (fun x : ℝ => x * (-(Real.exp (-b * x ^ 2)) / (2 * b)))
    exact (hI1.div_const (2 * b)).neg.congr (by filter_upwards with x; simp; ring)


open DigitSums.D5Within in
/-- `|J(N,Δ) - J(N+1,Δ)| ≤ N^{-3/2}/(2√(2π)) ≤ 0.2 N^{-3/2}`, the last display of the proof of
`lem:e19-arc`, for `N ≥ 1`, `0 < η ≤ 1/4`. -/
theorem abs_J_sub_J_succ_gauss {η : ℝ} (N : ℕ) (Δ : ℤ) (hN : 1 ≤ N) (hη0 : 0 < η)
    (hη : η ≤ 1 / 4) :
    |Jx η N Δ - Jx η (N + 1) Δ| ≤ 0.2 * (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set b : ℝ := 2 * π ^ 2 * N with hb
  have hb0 : 0 < b := by positivity
  set g : ℝ → ℝ := fun α => 2 * π ^ 2 * (α ^ 2 * Real.exp (-b * α ^ 2)) with hg
  have hgint : MeasureTheory.Integrable g := by
    have := integrable_rpow_mul_exp_neg_mul_sq hb0 (s := 2) (by norm_num)
    have h2 : MeasureTheory.Integrable (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2)) := by
      simpa using this
    exact h2.const_mul _
  have hgc : Continuous g := by simp only [hg]; fun_prop
  have hc : ∀ N : ℕ, Continuous fun α : ℝ => Real.cos (2 * π * α * Δ) * Real.cos (2 * π * α) ^ N :=
    fun N => by fun_prop
  have hdiff : Jx η N Δ - Jx η (N + 1) Δ = ∫ α in (-η)..η,
      (Real.cos (2 * π * α * Δ) * Real.cos (2 * π * α) ^ N -
        Real.cos (2 * π * α * Δ) * Real.cos (2 * π * α) ^ (N + 1)) := by
    unfold Jx
    rw [intervalIntegral.integral_sub ((hc N).intervalIntegrable _ _)
      ((hc (N + 1)).intervalIntegrable _ _)]
  have hle : |Jx η N Δ - Jx η (N + 1) Δ| ≤ ∫ α in (-η)..η, g α := by
    rw [hdiff]
    have := intervalIntegral.norm_integral_le_of_norm_le (a := -η) (b := η)
      (f := fun α => Real.cos (2 * π * α * Δ) * Real.cos (2 * π * α) ^ N -
        Real.cos (2 * π * α * Δ) * Real.cos (2 * π * α) ^ (N + 1)) (g := g)
      (by linarith) (Filter.Eventually.of_forall fun α hα => ?_)
      (hgc.intervalIntegrable (μ := MeasureTheory.volume) _ _)
    · simpa [Real.norm_eq_abs] using this
    · have hα' : |α| ≤ η := abs_le.mpr ⟨hα.1.le, hα.2⟩
      have hα4 : |α| ≤ 1 / 4 := hα'.trans hη
      have he : Real.cos (2 * π * α * Δ) * Real.cos (2 * π * α) ^ N -
          Real.cos (2 * π * α * Δ) * Real.cos (2 * π * α) ^ (N + 1) =
          Real.cos (2 * π * α * Δ) * Real.cos (2 * π * α) ^ N * (1 - Real.cos (2 * π * α)) := by
        ring
      rw [Real.norm_eq_abs, he, abs_mul, abs_mul, abs_pow]
      have a1 := Real.abs_cos_le_one (2 * π * α * Δ)
      have hc0 : 0 ≤ Real.cos (2 * π * α) :=
        Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [abs_le.mp hα4, Real.pi_pos],
          by nlinarith [abs_le.mp hα4, Real.pi_pos]⟩
      have hex : Real.cos (2 * π * α) ≤ Real.exp (-(2 * π ^ 2 * α ^ 2)) := by
        have := cos_le_exp_neg_sq (x := 2 * π * |α|) (by positivity)
          (by nlinarith [Real.pi_pos])
        have habs : 2 * π * |α| = |2 * π * α| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
        rw [habs, Real.cos_abs, ← habs] at this
        refine this.trans (le_of_eq ?_)
        congr 1; rw [mul_pow, sq_abs]; ring
      have a2 : |Real.cos (2 * π * α)| ^ N ≤ Real.exp (-b * α ^ 2) := by
        rw [abs_of_nonneg hc0]
        calc Real.cos (2 * π * α) ^ N ≤ Real.exp (-(2 * π ^ 2 * α ^ 2)) ^ N :=
              pow_le_pow_left₀ hc0 hex N
          _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; rw [hb]; ring
      have a3 : |1 - Real.cos (2 * π * α)| ≤ 2 * π ^ 2 * α ^ 2 := by
        have hc1 := Real.cos_le_one (2 * π * α)
        have hc2 := Real.one_sub_sq_div_two_le_cos (x := 2 * π * α)
        rw [abs_of_nonneg (by linarith)]
        nlinarith [Real.pi_pos]
      simp only [hg]
      calc |Real.cos (2 * π * α * Δ)| * |Real.cos (2 * π * α)| ^ N * |1 - Real.cos (2 * π * α)|
          ≤ 1 * Real.exp (-b * α ^ 2) * (2 * π ^ 2 * α ^ 2) := by gcongr
        _ = _ := by ring
  have hfull : ∫ α in (-η)..η, g α ≤ ∫ α : ℝ, g α := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine MeasureTheory.setIntegral_le_integral hgint (Filter.Eventually.of_forall fun α => ?_)
    simp only [hg, Pi.zero_apply]; positivity
  have hval : ∫ α : ℝ, g α = (N : ℝ) ^ (-(3 / 2 : ℝ)) / (2 * Real.sqrt (2 * π)) := by
    simp only [hg]
    rw [MeasureTheory.integral_const_mul, gauss_sq hb0]
    have hs : Real.sqrt (π / b) = 1 / (Real.sqrt (2 * π) * Real.sqrt N) := by
      have : π / b = 1 / ((2 * π) * N) := by
        rw [hb]; field_simp
      rw [this, Real.sqrt_div' _ (by positivity), Real.sqrt_one,
        Real.sqrt_mul (by positivity)]
    have hr : (N : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / ((N : ℝ) * Real.sqrt N) := by
      have h32 : (N : ℝ) * Real.sqrt N = (N : ℝ) ^ ((3 : ℝ) / 2) := by
        have h := Real.rpow_add hNpos 1 (1 / 2)
        rw [Real.rpow_one] at h
        rw [Real.sqrt_eq_rpow, ← h]; norm_num
      rw [h32, one_div, ← Real.rpow_neg hNpos.le]
    rw [hs, hr, hb]
    have h2π : 0 < Real.sqrt (2 * π) := by positivity
    have hsN : 0 < Real.sqrt N := by positivity
    field_simp
  have hsq : (2.5 : ℝ) ≤ Real.sqrt (2 * π) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [Real.pi_gt_d2]
  have hNp : 0 < (N : ℝ) ^ (-(3 / 2 : ℝ)) := by positivity
  have hfin : (N : ℝ) ^ (-(3 / 2 : ℝ)) / (2 * Real.sqrt (2 * π)) ≤ 0.2 * (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

open DigitSums.D5Within in
/-- **Paper: D5 §`sec:e19`, Lemma `lem:e19-arc`, second inequality, as printed (label
`lem:e19-arc`).** For `N ≥ 1`, `Δ ∈ ℤ`, `0 < η ≤ 1/4`, `N' ∈ {N, N+1}` with `N' ≡ Δ (mod 2)`:
`|J(N,Δ) - ½ Pr(S_{N'} = Δ)| ≤ 0.2 N^{-3/2} + ½ e^{-2π²η²N}`. Two-sided, with the printed
constant `0.2 N^{-3/2}`. -/
theorem lemma_e19_arc_J {η : ℝ} (N N' : ℕ) (Δ : ℤ) (hN : 1 ≤ N) (hη0 : 0 < η)
    (hη : η ≤ 1 / 4) (hN' : N' = N ∨ N' = N + 1) (hpar : Even ((N' : ℤ) - Δ)) :
    |Jx η N Δ - PS N' Δ / 2| ≤
      0.2 * (N : ℝ) ^ (-(3 / 2 : ℝ)) + Real.exp (-(2 * π ^ 2 * η ^ 2 * N)) / 2 := by
  have hA := abs_two_J_sub_PS hpar hη0 hη (N := N')
  have hE0 := (Real.exp_pos (-(2 * π ^ 2 * η ^ 2 * N))).le
  have hmono : Real.exp (-(2 * π ^ 2 * η ^ 2 * N')) ≤ Real.exp (-(2 * π ^ 2 * η ^ 2 * N)) := by
    apply Real.exp_le_exp.2
    have : (N : ℝ) ≤ N' := by rcases hN' with h | h <;> rw [h] <;> push_cast <;> linarith
    have : 0 ≤ 2 * π ^ 2 * η ^ 2 := by positivity
    nlinarith
  have hNp : 0 ≤ (N : ℝ) ^ (-(3 / 2 : ℝ)) := by positivity
  rw [abs_le] at hA
  rcases hN' with h | h
  · subst h
    rw [abs_le]; constructor <;> nlinarith
  · have hB := abs_J_sub_J_succ_gauss N Δ hN hη0 hη
    rw [abs_le] at hB ⊢
    subst h
    constructor <;> nlinarith


/-! ## Item 1: `cor:M` in its printed form (sums over primes, main term `θ(n-1)/m`) -/

/-- `Σ_{p<n prime, D(p) ≡ r (mod m)} log p`, `D(p) = s(p) - s(n-p)`. -/
noncomputable def primeClassSum (n m : ℕ) (r : ℤ) : ℝ :=
  ∑ u ∈ range n with u.Prime ∧ (m : ℤ) ∣ (D5Rplus.Dn n u - r), Real.log u

/-- Prime powers: `0 ≤ classSum - primeClassSum ≤ ψ(n-1) - θ(n-1)`. -/
theorem classSum_sub_prime (n m : ℕ) (r : ℤ) :
    0 ≤ D5Rplus.classSum n m r - primeClassSum n m r ∧
      D5Rplus.classSum n m r - primeClassSum n m r ≤
        Chebyshev.psi ((n : ℝ) - 1) - Chebyshev.theta ((n : ℝ) - 1) := by
  have := DigitSums.D5TheoremJ.lam_sub_log n (fun u => (m : ℤ) ∣ (D5Rplus.Dn n u - r))
  simpa [D5Rplus.classSum, primeClassSum] using this

/-- `ψ(n-1) - θ(n-1) ≤ C n^{1-δ} (log n)^{8/3}` for `0 < δ ≤ 1/2` and `n ≥ 2`, with no
Rosser–Schoenfeld input: Mathlib's `ψ x - θ x ≤ C √x` is enough for the `O_m` of the paper. -/
theorem psi_sub_theta_absorb {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
      Chebyshev.psi ((n : ℝ) - 1) - Chebyshev.theta ((n : ℝ) - 1) ≤
        C * (n : ℝ) ^ (1 - δ) * Real.log n ^ (8 / 3 : ℝ) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl8 : 0 < Real.log 2 ^ (8 / 3 : ℝ) := Real.rpow_pos_of_pos hl2 _
  refine ⟨|C| / Real.log 2 ^ (8 / 3 : ℝ), by positivity, fun n hn => ?_⟩
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := hC ((n : ℝ) - 1)
  have hs : Real.sqrt ((n : ℝ) - 1) ≤ (n : ℝ) ^ (1 - δ) := by
    calc Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt n := Real.sqrt_le_sqrt (by linarith)
      _ = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      _ ≤ (n : ℝ) ^ (1 - δ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hlog : Real.log 2 ^ (8 / 3 : ℝ) ≤ Real.log n ^ (8 / 3 : ℝ) :=
    Real.rpow_le_rpow hl2.le (Real.log_le_log (by norm_num) hnr) (by norm_num)
  have hnp : 0 < (n : ℝ) ^ (1 - δ) := Real.rpow_pos_of_pos (by linarith) _
  have hCa : C * Real.sqrt ((n : ℝ) - 1) ≤ |C| * (n : ℝ) ^ (1 - δ) :=
    (mul_le_mul (le_abs_self C) hs (Real.sqrt_nonneg _) (abs_nonneg _))
  calc _ ≤ |C| * (n : ℝ) ^ (1 - δ) := h1.trans hCa
    _ = |C| / Real.log 2 ^ (8 / 3 : ℝ) * (n : ℝ) ^ (1 - δ) * Real.log 2 ^ (8 / 3 : ℝ) := by
        field_simp
    _ ≤ _ := by gcongr

/-- **Paper: D5 Appendix `sec:fixed`, Proposition `cor:M` (a), odd `m`, as printed (label
`cor:M`).** For odd `m ≥ 3` and `r ∈ ℤ` there is `C` with, for every `n ≥ 2`,
`|Σ_{p<n prime, D(p) ≡ r (m)} log p - θ(n-1)/m| ≤ C n^{1-1/(25600m²)} (log n)^{8/3}`.
The passage from `Λ` to primes uses Mathlib's `ψ - θ ≤ C√x`, not Rosser--Schoenfeld. -/
theorem corM_a_odd_printed {m : ℕ} (hm3 : 3 ≤ m) (hodd : Odd m) (r : ℤ) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      |primeClassSum n m r - Chebyshev.theta ((n : ℝ) - 1) / m| ≤
        C * (n : ℝ) ^ (1 - 1 / (25600 * (m : ℝ) ^ 2)) * Real.log n ^ (8 / 3 : ℝ) := by
  obtain ⟨C1, hC1⟩ := D5Rplus.corM_a_odd hm3 hodd r
  have hmr : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hδ0 : 0 < 1 / (25600 * (m : ℝ) ^ 2) := by positivity
  have hδ : 1 / (25600 * (m : ℝ) ^ 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  obtain ⟨C2, hC20, hC2⟩ := psi_sub_theta_absorb hδ0 hδ
  refine ⟨C1 + 2 * C2, fun n hn => ?_⟩
  have h1 := hC1 n hn
  have h2 := hC2 n hn
  obtain ⟨hp0, hp1⟩ := classSum_sub_prime n m r
  have hpsi : D5Rplus.psiBelow n = Chebyshev.psi ((n : ℝ) - 1) := by
    rw [D5Rplus.psiBelow, DigitSums.D5TheoremG.psi_eq_range]
  rw [hpsi] at h1
  set X := (n : ℝ) ^ (1 - 1 / (25600 * (m : ℝ) ^ 2)) * Real.log n ^ (8 / 3 : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  have hΔ0 : 0 ≤ Chebyshev.psi ((n : ℝ) - 1) - Chebyshev.theta ((n : ℝ) - 1) := by
    have := hp0.trans hp1; exact this
  have hm1 : (1 : ℝ) / m ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hdiv : (Chebyshev.psi ((n : ℝ) - 1) - Chebyshev.theta ((n : ℝ) - 1)) / m ≤
      Chebyshev.psi ((n : ℝ) - 1) - Chebyshev.theta ((n : ℝ) - 1) := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have e1 : C1 * (n : ℝ) ^ (1 - 1 / (25600 * (m : ℝ) ^ 2)) * Real.log n ^ (8 / 3 : ℝ) = C1 * X := by
    rw [hX]; ring
  have e2 : C2 * (n : ℝ) ^ (1 - 1 / (25600 * (m : ℝ) ^ 2)) * Real.log n ^ (8 / 3 : ℝ) = C2 * X := by
    rw [hX]; ring
  rw [e1] at h1; rw [e2] at h2
  have e3 : (C1 + 2 * C2) * (n : ℝ) ^ (1 - 1 / (25600 * (m : ℝ) ^ 2)) *
      Real.log n ^ (8 / 3 : ℝ) = C1 * X + 2 * (C2 * X) := by rw [hX]; ring
  rw [e3]
  rw [abs_le] at h1 ⊢
  have hdd : Chebyshev.psi ((n : ℝ) - 1) / m - Chebyshev.theta ((n : ℝ) - 1) / m =
      (Chebyshev.psi ((n : ℝ) - 1) - Chebyshev.theta ((n : ℝ) - 1)) / m := by ring
  have hΔm : 0 ≤ (Chebyshev.psi ((n : ℝ) - 1) - Chebyshev.theta ((n : ℝ) - 1)) / m :=
    div_nonneg hΔ0 (by linarith)
  have hC2X : 0 ≤ C2 * X := mul_nonneg hC20 hX0
  constructor <;> linarith [h1.1, h1.2]


/-- **Paper: D5 Appendix `sec:fixed`, Proposition `cor:M` (a), even `m`, as printed (label
`cor:M`).** For even `m ≥ 4` and `r ∈ ℤ`, the sums over primes for the classes `r` and `r+2`
differ by at most `C n^{1-1/(25600m²)} (log n)^{8/3}`, for every `n ≥ 2`. -/
theorem corM_a_even_printed {m : ℕ} (hm4 : 4 ≤ m) (heven : Even m) (r : ℤ) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      |primeClassSum n m r - primeClassSum n m (r + 2)| ≤
        C * (n : ℝ) ^ (1 - 1 / (25600 * (m : ℝ) ^ 2)) * Real.log n ^ (8 / 3 : ℝ) := by
  obtain ⟨C1, hC1⟩ := D5Rplus.corM_a_even hm4 heven r
  have hmr : (4 : ℝ) ≤ m := by exact_mod_cast hm4
  have hδ0 : 0 < 1 / (25600 * (m : ℝ) ^ 2) := by positivity
  have hδ : 1 / (25600 * (m : ℝ) ^ 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  obtain ⟨C2, hC20, hC2⟩ := psi_sub_theta_absorb hδ0 hδ
  refine ⟨C1 + C2, fun n hn => ?_⟩
  have h1 := hC1 n hn
  have h2 := hC2 n hn
  obtain ⟨hp0, hp1⟩ := classSum_sub_prime n m r
  obtain ⟨hq0, hq1⟩ := classSum_sub_prime n m (r + 2)
  set X := (n : ℝ) ^ (1 - 1 / (25600 * (m : ℝ) ^ 2)) * Real.log n ^ (8 / 3 : ℝ) with hX
  have e1 : C1 * (n : ℝ) ^ (1 - 1 / (25600 * (m : ℝ) ^ 2)) * Real.log n ^ (8 / 3 : ℝ) = C1 * X := by
    rw [hX]; ring
  have e2 : C2 * (n : ℝ) ^ (1 - 1 / (25600 * (m : ℝ) ^ 2)) * Real.log n ^ (8 / 3 : ℝ) = C2 * X := by
    rw [hX]; ring
  rw [e1] at h1; rw [e2] at h2
  have e3 : (C1 + C2) * (n : ℝ) ^ (1 - 1 / (25600 * (m : ℝ) ^ 2)) *
      Real.log n ^ (8 / 3 : ℝ) = C1 * X + C2 * X := by rw [hX]; ring
  rw [e3]
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

/-- **Paper: D5 Appendix `sec:fixed`, Proposition `cor:M` (b), first statement, as printed (label
`cor:M`).** For `R ≥ 2` there is `C` with, for every `n ≥ 2` without runs longer than `R`,
`|Σ_{p<n prime, D(p) even} log p - θ(n-1)/2| ≤ C n^{1-1/(133200(R+5))} (log n)^{8/3}`.
Not covered here: the last sentence of (b) (the function `R₀(L)`). -/
theorem corM_b_printed (R : ℕ) (hR : 2 ≤ R) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → NoRun n n.size R →
      |primeClassSum n 2 0 - Chebyshev.theta ((n : ℝ) - 1) / 2| ≤
        C * (n : ℝ) ^ (1 - 1 / (133200 * ((R : ℝ) + 5))) * Real.log n ^ (8 / 3 : ℝ) := by
  obtain ⟨C1, hC1⟩ := D5Rplus.corM_b R hR
  have hRr : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hδ0 : 0 < 1 / (133200 * ((R : ℝ) + 5)) := by positivity
  have hδ : 1 / (133200 * ((R : ℝ) + 5)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  obtain ⟨C2, hC20, hC2⟩ := psi_sub_theta_absorb hδ0 hδ
  refine ⟨C1 + 2 * C2, fun n hn hrun => ?_⟩
  have h1 := hC1 n hn hrun
  have h2 := hC2 n hn
  obtain ⟨hp0, hp1⟩ := classSum_sub_prime n 2 0
  have hpsi : D5Rplus.psiBelow n = Chebyshev.psi ((n : ℝ) - 1) := by
    rw [D5Rplus.psiBelow, DigitSums.D5TheoremG.psi_eq_range]
  rw [hpsi] at h1
  set X := (n : ℝ) ^ (1 - 1 / (133200 * ((R : ℝ) + 5))) * Real.log n ^ (8 / 3 : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  have hΔ0 : 0 ≤ Chebyshev.psi ((n : ℝ) - 1) - Chebyshev.theta ((n : ℝ) - 1) := hp0.trans hp1
  have e1 : C1 * (n : ℝ) ^ (1 - 1 / (133200 * ((R : ℝ) + 5))) * Real.log n ^ (8 / 3 : ℝ) = C1 * X := by
    rw [hX]; ring
  have e2 : C2 * (n : ℝ) ^ (1 - 1 / (133200 * ((R : ℝ) + 5))) * Real.log n ^ (8 / 3 : ℝ) = C2 * X := by
    rw [hX]; ring
  rw [e1] at h1; rw [e2] at h2
  have e3 : (C1 + 2 * C2) * (n : ℝ) ^ (1 - 1 / (133200 * ((R : ℝ) + 5))) *
      Real.log n ^ (8 / 3 : ℝ) = C1 * X + 2 * (C2 * X) := by rw [hX]; ring
  rw [e3]
  rw [abs_le] at h1 ⊢
  have hC2X : 0 ≤ C2 * X := mul_nonneg hC20 hX0
  constructor <;> linarith [h1.1, h1.2]


/-! ## Item 3: `lem:e2c-moments` with the parameters inserted -/

open DigitSums.D5Rplus in
/-- The parameter step of Step 3 of the proof of `lem:moments2`/`lem:e2c-moments`: with
`t² = 8K/ℓ'`, `K ≥ e²π²η₁²ℓ'` and `K ≥ 3 ln L`, `(2π|θ|/t)^{2K} cosh(t/2)^{ℓ'} ≤ L^{-3}`. -/
theorem remainder_param {ℓ K : ℕ} {η1 θ L : ℝ} (hℓ : 1 ≤ ℓ) (hK1 : 1 ≤ K) (hL : 0 < L)
    (hθ : |θ| ≤ η1)
    (hK : Real.exp 1 ^ 2 * π ^ 2 * η1 ^ 2 * ℓ ≤ K) (hK3 : 3 * Real.log L ≤ K) :
    (2 * π * |θ| / Real.sqrt (8 * K / ℓ)) ^ (2 * K) * Real.cosh (Real.sqrt (8 * K / ℓ) / 2) ^ ℓ
      ≤ L ^ (-3 : ℝ) := by
  have hℓr : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hpos : 0 < 8 * (K : ℝ) / ℓ := by positivity
  set t := Real.sqrt (8 * (K : ℝ) / ℓ) with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 hpos
  have ht2 : t ^ 2 = 8 * K / ℓ := Real.sq_sqrt hpos.le
  have hcosh : Real.cosh (t / 2) ^ ℓ ≤ Real.exp K := by
    calc Real.cosh (t / 2) ^ ℓ ≤ Real.exp ((t / 2) ^ 2 / 2) ^ ℓ :=
          pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) ℓ
      _ = Real.exp (ℓ * ((t / 2) ^ 2 / 2)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp K := by
          congr 1; rw [div_pow, ht2]; field_simp; ring
  have hbase : (2 * π * |θ| / t) ^ 2 ≤ Real.exp (-2) / 2 := by
    rw [div_pow, ht2, mul_pow, mul_pow, sq_abs]
    have hη : θ ^ 2 ≤ η1 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hθ 2
    have hK' : π ^ 2 * η1 ^ 2 * ℓ ≤ K * Real.exp (-2) := by
      have he : Real.exp 1 ^ 2 * Real.exp (-2) = 1 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
      have := mul_le_mul_of_nonneg_right hK (Real.exp_pos (-2)).le
      calc π ^ 2 * η1 ^ 2 * ℓ = (Real.exp 1 ^ 2 * π ^ 2 * η1 ^ 2 * ℓ) * Real.exp (-2) := by
            calc _ = (Real.exp 1 ^ 2 * Real.exp (-2)) * (π ^ 2 * η1 ^ 2 * ℓ) := by rw [he]; ring
              _ = _ := by ring
        _ ≤ _ := this
    rw [div_le_iff₀ hpos]
    have e1 : Real.exp (-2) / 2 * (8 * (K : ℝ) / ℓ) = 4 * (K * Real.exp (-2)) / ℓ := by
      field_simp; ring
    rw [e1, le_div_iff₀ (by positivity)]
    have hπ : 0 ≤ π ^ 2 := by positivity
    calc 2 ^ 2 * π ^ 2 * θ ^ 2 * ℓ ≤ 2 ^ 2 * π ^ 2 * η1 ^ 2 * ℓ := by gcongr
      _ = 4 * (π ^ 2 * η1 ^ 2 * ℓ) := by ring
      _ ≤ 4 * (K * Real.exp (-2)) := by gcongr
  have hpow : (2 * π * |θ| / t) ^ (2 * K) ≤ (Real.exp (-2) / 2) ^ K := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hbase K
  have hexpK : (Real.exp (-2) / 2) ^ K * Real.exp K ≤ L ^ (-3 : ℝ) := by
    have h0 : Real.exp K = Real.exp 1 ^ K := by rw [← Real.exp_natCast_mul]; simp
    have h1 : (Real.exp (-2) / 2) ^ K * Real.exp K = (Real.exp (-1) / 2) ^ K := by
      rw [h0, ← mul_pow]; congr 1
      have : Real.exp (-1) = Real.exp (-2) * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [this]; ring
    have h2 : (Real.exp (-1) / 2) ^ K ≤ Real.exp (-1) ^ K := by
      gcongr; have := Real.exp_pos (-1); linarith
    have h3 : Real.exp (-1) ^ K = Real.exp (-(K : ℝ)) := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    have h4 : Real.exp (-(K : ℝ)) ≤ L ^ (-3 : ℝ) := by
      rw [Real.rpow_def_of_pos hL]
      apply Real.exp_le_exp.2; nlinarith
    linarith
  calc _ ≤ (Real.exp (-2) / 2) ^ K * Real.exp K := mul_le_mul hpow hcosh (by positivity) (by positivity)
    _ ≤ _ := hexpK


open DigitSums.D5Rplus in
/-- **Paper: D5 §11.8, Lemma `lem:e2c-moments` (label `lem:e2c-moments`), with the parameters
inserted** (the conclusion in the printed shape).

`T` is the transfer property of `lem:transfer2` for the interval `J = (y, x]` with the bound
`B = B₃`; `I = I'` has `ℓ' = |I|` positions in `[1, λ₀)`; `P = Π_{j ∈ S_P} p_j(ε_j)` with
`0 ≤ p_j ≤ 1` on positions `S_P ⊆ [1, λ₀)` disjoint from `I`, and `M_P ≥ 1` bounds its Fourier norm
(`HasExp`). For every real `θ` with `|θ| ≤ η₁`, `K ≥ 1`, `K ≥ e²π²η₁²ℓ'`, `K ≥ 3 ln L`, and
`Z = 2πℓ'η₁(λ₀+2) ≥ 1`:
`|Σ_J Λ P e(θY') - ψ(J) E P(V) cos(πθ)^{ℓ'}| ≤ 4 L^{-3} ψ(J) E P(V) + 3 K Z^{2K} M_P B₃`.

What differs from the printed lemma: (1) `P` is a product of one-digit factors, not an arbitrary
`[0,1]`-valued function of the digits outside `I'`; (2) the Fourier norm of a digit function is
bounded by `λ₀ + 2` (`FewRunsMoments.hasExp_Y`), not by the paper's `a* = λ₀`, so `Z` here is
`2πℓ'η₁(λ₀+2)`: the conclusion is the printed one with `a*` replaced by `λ₀ + 2`, which is weaker;
(3) the hypotheses (C) are replaced by what the proof uses (the transfer property, `Z ≥ 1`, the
choices of `K`). -/
theorem moments_params {lam0 : ℕ} (hlam : 1 ≤ lam0) {y x : ℕ} {B : ℝ}
    (hT : ∀ (F : ℕ → ℂ) (M : ℝ), HasExp (2 ^ lam0) F M →
      ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * F u - (psiJ y x : ℂ) * EV lam0 F‖ ≤ M * B)
    (hB : 0 ≤ B) {I SP : Finset ℕ} (hI : I ⊆ Ico 1 lam0) (hSP : SP ⊆ Ico 1 lam0)
    (hdisj : Disjoint SP I) (p : ℕ → ℕ → ℝ) (hp0 : ∀ j b, 0 ≤ p j b) (hp1 : ∀ j b, p j b ≤ 1)
    {MP : ℝ} (hMP1 : 1 ≤ MP)
    (hMP : HasExp (2 ^ lam0) (fun u => ((∏ j ∈ SP, p j (bit u j) : ℝ) : ℂ)) MP)
    {L η1 θ : ℝ} (hL : 0 < L) (hθ : |θ| ≤ η1) {K : ℕ} (hK1 : 1 ≤ K) (hℓ : 1 ≤ I.card)
    (hZ : 1 ≤ 2 * π * I.card * η1 * (lam0 + 2))
    (hK : Real.exp 1 ^ 2 * π ^ 2 * η1 ^ 2 * I.card ≤ K) (hK3 : 3 * Real.log L ≤ K) :
    ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * (((∏ j ∈ SP, p j (bit u j) : ℝ) : ℂ) *
        ee (θ * ∑ j ∈ I, ((bit u j : ℝ) - 1 / 2))) -
      (psiJ y x : ℂ) * ((EVr lam0 (fun u => ∏ j ∈ SP, p j (bit u j)) : ℂ) *
        (Real.cos (Real.pi * θ) : ℂ) ^ I.card)‖ ≤
      4 * L ^ (-3 : ℝ) * psiJ y x * EVr lam0 (fun u => ∏ j ∈ SP, p j (bit u j)) +
        3 * K * (2 * π * I.card * η1 * (lam0 + 2)) ^ (2 * K) * MP * B := by
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hℓr : (1 : ℝ) ≤ I.card := by exact_mod_cast hℓ
  set Z : ℝ := 2 * π * I.card * η1 * (lam0 + 2) with hZdef
  set t := Real.sqrt (8 * (K : ℝ) / I.card) with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 (by positivity)
  have key := moments_density hlam hT hB hI hSP hdisj p hp0 hp1 hMP θ ht0 K
  have hP0 : ∀ u, 0 ≤ ∏ j ∈ SP, p j (bit u j) := fun u => prod_nonneg fun j _ => hp0 j _
  have hEP : 0 ≤ EVr lam0 (fun u => ∏ j ∈ SP, p j (bit u j)) := by
    unfold EVr; exact mul_nonneg (by positivity) (sum_nonneg fun w _ => hP0 _)
  have hψ := psiJ_nonneg y x
  have hη0 : 0 ≤ η1 := (abs_nonneg θ).trans hθ
  have hz : 2 * π * |θ| * (I.card * (lam0 + 2)) ≤ Z := by
    rw [hZdef]
    have : 2 * π * |θ| * (I.card * ((lam0 : ℝ) + 2)) ≤ 2 * π * η1 * (I.card * ((lam0 : ℝ) + 2)) := by
      gcongr
    linarith
  have hz0 : 0 ≤ 2 * π * |θ| * (I.card * ((lam0 : ℝ) + 2)) := by positivity
  have hZ1 : (1 : ℝ) ≤ Z := hZ
  -- the Taylor-polynomial terms
  have hterm : ∀ k ∈ range (2 * K),
      (2 * π * |θ| * (I.card * ((lam0 : ℝ) + 2))) ^ k / k ! ≤ Z ^ (2 * K) := by
    intro k hk
    rw [mem_range] at hk
    have hf : (1 : ℝ) ≤ k ! := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero k)
    calc _ ≤ (2 * π * |θ| * (I.card * ((lam0 : ℝ) + 2))) ^ k := div_le_self (by positivity) hf
      _ ≤ Z ^ k := pow_le_pow_left₀ hz0 hz k
      _ ≤ Z ^ (2 * K) := pow_le_pow_right₀ hZ1 hk.le
  have hsum : ∑ k ∈ range (2 * K),
      (2 * π * |θ| * (I.card * ((lam0 : ℝ) + 2))) ^ k / k ! ≤ 2 * K * Z ^ (2 * K) := by
    calc _ ≤ ∑ k ∈ range (2 * K), Z ^ (2 * K) := sum_le_sum hterm
      _ = 2 * K * Z ^ (2 * K) := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have hlast : (2 * π * |θ| * (I.card * ((lam0 : ℝ) + 2))) ^ (2 * K) / (2 * K)! ≤ Z ^ (2 * K) := by
    have hf : (1 : ℝ) ≤ (2 * K)! := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
    calc _ ≤ (2 * π * |θ| * (I.card * ((lam0 : ℝ) + 2))) ^ (2 * K) := div_le_self (by positivity) hf
      _ ≤ Z ^ (2 * K) := pow_le_pow_left₀ hz0 hz _
  have hrem := remainder_param hℓ hK1 hL hθ hK hK3
  have hZK : 0 ≤ Z ^ (2 * K) := by positivity
  have hMP0 : 0 ≤ MP := by linarith
  refine key.trans ?_
  have h1 : MP * (∑ k ∈ range (2 * K), (2 * π * |θ| * (I.card * ((lam0 : ℝ) + 2))) ^ k / k !) * B ≤
      MP * (2 * K * Z ^ (2 * K)) * B := by gcongr
  have h2 : MP * ((2 * π * |θ| * (I.card * ((lam0 : ℝ) + 2))) ^ (2 * K) / (2 * K)!) * B ≤
      MP * Z ^ (2 * K) * B := by gcongr
  have h3 : 4 * psiJ y x * EVr lam0 (fun u => ∏ j ∈ SP, p j (bit u j)) *
      ((2 * π * |θ| / t) ^ (2 * K) * Real.cosh (t / 2) ^ I.card) ≤
      4 * L ^ (-3 : ℝ) * psiJ y x * EVr lam0 (fun u => ∏ j ∈ SP, p j (bit u j)) := by
    have := mul_le_mul_of_nonneg_left hrem
      (by positivity : 0 ≤ 4 * psiJ y x * EVr lam0 (fun u => ∏ j ∈ SP, p j (bit u j)))
    calc _ ≤ _ := this
      _ = _ := by ring
  have h4 : MP * (2 * K * Z ^ (2 * K)) * B + MP * Z ^ (2 * K) * B ≤
      3 * K * Z ^ (2 * K) * MP * B := by
    have : 0 ≤ Z ^ (2 * K) * MP * B := by positivity
    nlinarith
  linarith

end DigitSums.D5Complete

#print axioms DigitSums.D5Complete.gammaBeta_le_half
#print axioms DigitSums.D5Complete.gauss_sq
#print axioms DigitSums.D5Complete.abs_J_sub_J_succ_gauss
#print axioms DigitSums.D5Complete.lemma_e19_arc_J
#print axioms DigitSums.D5Complete.classSum_sub_prime
#print axioms DigitSums.D5Complete.psi_sub_theta_absorb
#print axioms DigitSums.D5Complete.corM_a_odd_printed
#print axioms DigitSums.D5Complete.corM_a_even_printed
#print axioms DigitSums.D5Complete.corM_b_printed
#print axioms DigitSums.D5Complete.remainder_param
#print axioms DigitSums.D5Complete.moments_params
