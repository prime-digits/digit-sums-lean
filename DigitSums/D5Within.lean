import DigitSums.D5SmallFreq
import DigitSums.D5TheoremJ
import DigitSums.D5FewRunsExt

/-!
# D5, Theorems G_Δ and J_Δ (a prescribed offset), and Lemma `lem:e19-arc` (package B5)

Paper: `papers/D5-prime-plus-integer/prime_plus_integer_every_n.tex`, Section `sec:e19-offset`:
Theorem `thm:e19-within` (G_Δ), Theorem `thm:e19-exact` (J_Δ), Lemma `lem:e19-arc` (the arcs
near `0`), and the proof in `sec:e19-proofs`.

* `TheoremGDelta`, `TheoremJDelta`: the printed statements of `thm:e19-within` and
  `thm:e19-exact` (L = `Nat.size n`).
* `theoremGDelta_of_PropFAt`, `theoremJDelta_of_PropFAt` (from Proposition F at `K₂ = 210`, as
  stated in `D5TheoremG`), `theoremGDelta`, `theoremJDelta` (from `PropF C₂`), and
  `theoremGDelta_of_Vinogradov`, `theoremJDelta_of_Vinogradov` (end to end, from
  `PublishedInputs.VinogradovDavenport` alone). Propositions B and B′ are `UstarFinal.propB`,
  `UstarFinal.propBp` (Theorem U*, proved).
* `lemma_e19_arc_w`: Lemma `lem:e19-arc`, first inequality, as printed.
  `lemma_e19_arc_J_lower`: the lower half of its second inequality, with `4π²η³` in place of the
  printed `0.2 N^{-3/2}` (the form the proof uses); the printed two-sided bound is not formalized.
* `coreD`, `coreJD`: the assembly for one `n`; `large_facts`, `eventually_large`: the "large `L`"
  conditions, including the bound `K² Z^{2K} 2^{-μ/8} ≤ L^{-6}` (`Q_le`) that makes the error of the
  small frequencies `O(n (ln L)^4 / L)`, as the proof requires: the coarse bound of (F4),
  `≤ ψ/(100√L)`, is too weak once the main term carries `exp(-4.1Δ²/L) ≈ L^{-1/4}`.

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

namespace DigitSums.D5Within

open Finset Real ArithmeticFunction DigitSums Chebyshev DigitSums.D5TheoremG

/-! ### `cos x ≤ exp(-x²/2)` on `[0, π/2]` -/

theorem cos_mul_exp_antitone :
    AntitoneOn (fun x : ℝ => Real.cos x * Real.exp (x ^ 2 / 2)) (Set.Icc 0 (π / 2)) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Real.cos x * Real.exp (x ^ 2 / 2))
      (-Real.sin x * Real.exp (x ^ 2 / 2) + Real.cos x * (Real.exp (x ^ 2 / 2) * x)) x := by
    intro x
    have h1 := Real.hasDerivAt_cos x
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
      have := (hasDerivAt_pow 2 x).div_const 2
      convert this using 1; push_cast; ring
    have h3 := (Real.hasDerivAt_exp (x ^ 2 / 2)).comp x h2
    exact h1.mul h3
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (π / 2))
  · exact (Continuous.continuousOn (by fun_prop))
  · intro x _; exact (hd x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    obtain ⟨hx0, hx1⟩ := hx
    rw [(hd x).deriv]
    have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hx1⟩
    have ht := Real.le_tan hx0.le hx1
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at ht
    have he := Real.exp_pos (x ^ 2 / 2)
    nlinarith

theorem cos_le_exp_neg_sq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 2) :
    Real.cos x ≤ Real.exp (-(x ^ 2 / 2)) := by
  have h := cos_mul_exp_antitone ⟨le_rfl, by positivity⟩ ⟨h0, h1⟩ h0
  simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, Real.exp_zero, mul_one] at h
  calc Real.cos x = Real.cos x * Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2)) := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ 1 * Real.exp (-(x ^ 2 / 2)) := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := one_mul _

/-- `|cos 2πα| ≤ exp(-2π²η²)` for `η ≤ |α| ≤ 1/2 - η`, `0 ≤ η ≤ 1/4`. -/
theorem abs_cos_le_of_mid {η α : ℝ} (hη : 0 ≤ η) (hη4 : η ≤ 1 / 4) (h1 : η ≤ |α|)
    (h2 : |α| ≤ 1 / 2 - η) :
    |Real.cos (2 * π * α)| ≤ Real.exp (-(2 * π ^ 2 * η ^ 2)) := by
  have hpi := Real.pi_pos
  have hmain : |Real.cos (2 * π * α)| ≤ Real.cos (2 * π * η) := by
    rw [← Real.cos_abs (2 * π * α), abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
    set a := |α|
    rcases le_or_gt a (1 / 4) with ha | ha
    · have hc0 : 0 ≤ Real.cos (2 * π * a) :=
        Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
      rw [abs_of_nonneg hc0]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
    · have heq : Real.cos (2 * π * a) = -Real.cos (2 * π * (1 / 2 - a)) := by
        rw [show 2 * π * (1 / 2 - a) = π - 2 * π * a by ring, Real.cos_pi_sub]; ring
      have hc0 : 0 ≤ Real.cos (2 * π * (1 / 2 - a)) :=
        Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
      rw [heq, abs_neg, abs_of_nonneg hc0]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
  refine hmain.trans ((cos_le_exp_neg_sq (by positivity) (by nlinarith)).trans (le_of_eq ?_))
  congr 1; ring

/-! ### The binomial expansion of `cos(2παΔ) cos(2πα)^N` -/

theorem ee_natmul (n : ℕ) (x : ℝ) : ee (n * x) = ee x ^ n := by
  induction n with
  | zero => simp [ee]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, ee_add, ih, pow_succ]

theorem cos_eq_ee (x : ℝ) : ((Real.cos (2 * π * x) : ℝ) : ℂ) = (ee x + ee (-x)) / 2 := by
  rw [Complex.ofReal_cos, Complex.cos]; unfold ee; push_cast; ring_nf

theorem cos_pow_eq (α : ℝ) (N : ℕ) :
    ((Real.cos (2 * π * α) ^ N : ℝ) : ℂ) =
      ∑ j ∈ range (N + 1), (((N.choose j : ℝ) / 2 ^ N : ℝ) : ℂ) *
        ee (α * (((2 * j : ℤ) - N : ℤ) : ℝ)) := by
  rw [Complex.ofReal_pow, cos_eq_ee, div_pow, add_pow, Finset.sum_div]
  refine sum_congr rfl fun j hj => ?_
  have hjN : j ≤ N := by simp at hj; omega
  have h : ee α ^ j * ee (-α) ^ (N - j) = ee (α * (((2 * j : ℤ) - N : ℤ) : ℝ)) := by
    rw [← ee_natmul, ← ee_natmul, ← ee_add]; congr 1; push_cast [Nat.cast_sub hjN]; ring
  rw [h]; push_cast; ring

/-- `cos(2παΔ) cos(2πα)^N = Σ_j 2^{-N} C(N,j) cos(2πα(2j - N - Δ))`. -/
theorem cos_mul_cos_pow (α : ℝ) (Δ : ℤ) (N : ℕ) :
    Real.cos (2 * π * α * Δ) * Real.cos (2 * π * α) ^ N =
      ∑ j ∈ range (N + 1), (N.choose j : ℝ) / 2 ^ N *
        Real.cos (2 * π * α * (((2 * j : ℤ) - N - Δ : ℤ) : ℝ)) := by
  have h1 : Real.cos (2 * π * α * Δ) * Real.cos (2 * π * α) ^ N =
      (ee (-(α * Δ)) * ((Real.cos (2 * π * α) ^ N : ℝ) : ℂ)).re := by
    rw [Complex.re_mul_ofReal, re_ee]
    rw [show 2 * π * -(α * Δ) = -(2 * π * α * Δ) by ring, Real.cos_neg]
  rw [h1, cos_pow_eq, Finset.mul_sum, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_left_comm, ← ee_add, Complex.re_ofReal_mul, re_ee]
  congr 2; push_cast; ring

/-! ### The model probabilities and the integrals over a full period -/

/-- `Pr(S_N = d) = 2^{-N} C(N, (N+d)/2)` (zero unless `d ≡ N (mod 2)`, `|d| ≤ N`), for a sum
`S_N` of `N` independent signs. -/
noncomputable def PS (N : ℕ) (d : ℤ) : ℝ :=
  ∑ j ∈ range (N + 1), (N.choose j : ℝ) / 2 ^ N * (if (2 * j : ℤ) - N = d then 1 else 0)

/-- `E w(S_N - Δ)`, with the weight `w` of Section `sec:G` (`w(0) = 1`, `w(±1) = 1/2`). -/
noncomputable def Ew (N : ℕ) (Δ : ℤ) : ℝ :=
  ∑ j ∈ range (N + 1), (N.choose j : ℝ) / 2 ^ N * w ((2 * j : ℤ) - N - Δ)

theorem integral_full_J (N : ℕ) (Δ : ℤ) :
    ∫ α in (-1 / 2 : ℝ)..(1 / 2), Real.cos (2 * π * α * Δ) * Real.cos (2 * π * α) ^ N =
      PS N Δ := by
  simp_rw [cos_mul_cos_pow]
  rw [intervalIntegral.integral_finsetSum (fun j _ =>
    (by fun_prop : Continuous _).intervalIntegrable _ _)]
  refine sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul]
  have hf : (fun α : ℝ => Real.cos (2 * π * α * (((2 * j : ℤ) - N - Δ : ℤ) : ℝ))) =
      fun α => Real.cos (2 * π * (((2 * j : ℤ) - N - Δ : ℤ) : ℝ) * α) := by funext α; ring_nf
  rw [hf, integral_cos_int]
  congr 1
  split_ifs <;> first | rfl | (exfalso; omega)

theorem integral_full_Jw (N : ℕ) (Δ : ℤ) :
    ∫ α in (-1 / 2 : ℝ)..(1 / 2), (1 + Real.cos (2 * π * α)) *
      (Real.cos (2 * π * α * Δ) * Real.cos (2 * π * α) ^ N) = Ew N Δ := by
  have hfun : (fun α : ℝ => (1 + Real.cos (2 * π * α)) *
      (Real.cos (2 * π * α * Δ) * Real.cos (2 * π * α) ^ N)) =
      fun α => ∑ j ∈ range (N + 1), (N.choose j : ℝ) / 2 ^ N *
        ((1 + Real.cos (2 * π * α)) * Real.cos (2 * π * α * (((2 * j : ℤ) - N - Δ : ℤ) : ℝ))) := by
    funext α; rw [cos_mul_cos_pow, Finset.mul_sum]
    refine sum_congr rfl fun j _ => by ring
  rw [hfun, intervalIntegral.integral_finsetSum (fun j _ =>
    (by fun_prop : Continuous _).intervalIntegrable _ _)]
  refine sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_weight]

/-! ### Lemma `lem:e19-arc` -/

/-- `J_w(N, Δ) = ∫_{-η}^{η} (1 + cos 2πα) cos(2παΔ) cos(2πα)^N dα`. -/
noncomputable def Jw (η : ℝ) (N : ℕ) (Δ : ℤ) : ℝ :=
  ∫ α in (-η)..η, (1 + Real.cos (2 * π * α)) * Real.cos (2 * π * α * Δ) * Real.cos (2 * π * α) ^ N

/-- `J(N, Δ) = ∫_{-η}^{η} cos(2παΔ) cos(2πα)^N dα`. -/
noncomputable def Jx (η : ℝ) (N : ℕ) (Δ : ℤ) : ℝ :=
  ∫ α in (-η)..η, Real.cos (2 * π * α * Δ) * Real.cos (2 * π * α) ^ N

theorem integral_le_of_abs_le {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Set.Icc a b, |f x| ≤ C) : ∫ x in a..b, f x ≤ C * (b - a) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := a) (b := b) (C := C)
    (fun x hx => by
      rw [Set.uIoc_of_le hab] at hx
      exact h x (Set.Ioc_subset_Icc_self hx))
  rw [abs_of_nonneg (by linarith : 0 ≤ b - a), Real.norm_eq_abs] at this
  linarith [le_abs_self (∫ x in a..b, f x)]

theorem abs_cos_pow_mid {η α : ℝ} (N : ℕ) (hη : 0 ≤ η) (hη4 : η ≤ 1 / 4) (h1 : η ≤ |α|)
    (h2 : |α| ≤ 1 / 2 - η) :
    |Real.cos (2 * π * α)| ^ N ≤ Real.exp (-(2 * π ^ 2 * η ^ 2 * N)) := by
  calc |Real.cos (2 * π * α)| ^ N ≤ Real.exp (-(2 * π ^ 2 * η ^ 2)) ^ N :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_cos_le_of_mid hη hη4 h1 h2) N
    _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring

/-- The five pieces `[-1/2, -1/2+η]`, `[-1/2+η, -η]`, `[-η, η]`, `[η, 1/2-η]`, `[1/2-η, 1/2]`:
an integral over `[-η, η]` is at least the full integral minus `2E` minus `2Cη`, when `|f| ≤ 2E`
on the middle ranges and `|f| ≤ C` near `±1/2`. -/
theorem split_five {f : ℝ → ℝ} (hfc : Continuous f) {η E C : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 4)
    (hE0 : 0 ≤ E)
    (hmid : ∀ α, η ≤ |α| → |α| ≤ 1 / 2 - η → |f α| ≤ 2 * E)
    (hedge : ∀ α, 0 ≤ 1 / 2 - |α| → 1 / 2 - |α| ≤ η → |f α| ≤ C) :
    (∫ α in (-1 / 2 : ℝ)..(1 / 2), f α) - 2 * E - 2 * C * η ≤ ∫ α in (-η)..η, f α := by
  have i := fun a b => hfc.intervalIntegrable (μ := MeasureTheory.volume) a b
  have s1 := intervalIntegral.integral_add_adjacent_intervals (i (-1 / 2) (-1 / 2 + η))
    (i (-1 / 2 + η) (-η))
  have s2 := intervalIntegral.integral_add_adjacent_intervals (i (-1 / 2) (-η)) (i (-η) η)
  have s3 := intervalIntegral.integral_add_adjacent_intervals (i (-1 / 2) η) (i η (1 / 2 - η))
  have s4 := intervalIntegral.integral_add_adjacent_intervals (i (-1 / 2) (1 / 2 - η))
    (i (1 / 2 - η) (1 / 2))
  have e1 := integral_le_of_abs_le (f := f) (C := C)
    (by linarith : (-1 / 2 : ℝ) ≤ -1 / 2 + η) (fun α hα => by
      obtain ⟨ha, hb⟩ := hα
      exact hedge α (by rw [abs_of_neg (by linarith : α < 0)]; linarith)
        (by rw [abs_of_neg (by linarith : α < 0)]; linarith))
  have e2 := integral_le_of_abs_le (f := f) (C := C)
    (by linarith : (1 / 2 - η : ℝ) ≤ 1 / 2) (fun α hα => by
      obtain ⟨ha, hb⟩ := hα
      exact hedge α (by rw [abs_of_pos (by linarith : 0 < α)]; linarith)
        (by rw [abs_of_pos (by linarith : 0 < α)]; linarith))
  have m1 := integral_le_of_abs_le (f := f) (C := 2 * E)
    (by linarith : (-1 / 2 + η : ℝ) ≤ -η) (fun α hα => by
      obtain ⟨ha, hb⟩ := hα
      exact hmid α (by rw [abs_of_nonpos (by linarith : α ≤ 0)]; linarith)
        (by rw [abs_of_nonpos (by linarith : α ≤ 0)]; linarith))
  have m2 := integral_le_of_abs_le (f := f) (C := 2 * E)
    (by linarith : (η : ℝ) ≤ 1 / 2 - η) (fun α hα => by
      obtain ⟨ha, hb⟩ := hα
      exact hmid α (by rw [abs_of_nonneg (by linarith : 0 ≤ α)]; linarith)
        (by rw [abs_of_nonneg (by linarith : 0 ≤ α)]; linarith))
  have k1 : C * (-1 / 2 + η - -1 / 2) + C * (1 / 2 - (1 / 2 - η)) = 2 * C * η := by ring
  have k2 : 2 * E * (-η - (-1 / 2 + η)) + 2 * E * (1 / 2 - η - η) ≤ 2 * E := by nlinarith
  linarith

/-- **Lemma `lem:e19-arc`, first inequality** (D5 §12.1, label `lem:e19-arc`): for `N ≥ 0`,
`Δ ∈ ℤ`, `0 < η ≤ 1/4`, `J_w(N, Δ) ≥ E w(S_N - Δ) - 2 e^{-2π²η²N} - 4π²η³`. (The paper assumes
`N ≥ 1`; it is not needed.) -/
theorem lemma_e19_arc_w {η : ℝ} (N : ℕ) (Δ : ℤ) (hη0 : 0 < η) (hη : η ≤ 1 / 4) :
    Ew N Δ - 2 * Real.exp (-(2 * π ^ 2 * η ^ 2 * N)) - 4 * π ^ 2 * η ^ 3 ≤ Jw η N Δ := by
  set f : ℝ → ℝ := fun α => (1 + Real.cos (2 * π * α)) * Real.cos (2 * π * α * Δ) *
    Real.cos (2 * π * α) ^ N with hf
  have hfc : Continuous f := by fun_prop
  have hfull : ∫ α in (-1 / 2 : ℝ)..(1 / 2), f α = Ew N Δ := by
    rw [← integral_full_Jw]; congr 1; funext α; simp only [hf]; ring
  set E := Real.exp (-(2 * π ^ 2 * η ^ 2 * N))
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hmid : ∀ α, η ≤ |α| → |α| ≤ 1 / 2 - η → |f α| ≤ 2 * E := by
    intro α h1 h2
    simp only [hf, abs_mul, abs_pow]
    have a1 : |1 + Real.cos (2 * π * α)| ≤ 2 := by
      rw [abs_of_nonneg (one_add_cos_nonneg α)]; exact one_add_cos_le_two α
    have a2 := Real.abs_cos_le_one (2 * π * α * Δ)
    have a3 := abs_cos_pow_mid N hη0.le hη h1 h2
    calc |1 + Real.cos (2 * π * α)| * |Real.cos (2 * π * α * Δ)| * |Real.cos (2 * π * α)| ^ N
        ≤ 2 * 1 * E := by gcongr
      _ = 2 * E := by ring
  have hedge : ∀ α, 0 ≤ 1 / 2 - |α| → 1 / 2 - |α| ≤ η → |f α| ≤ 2 * π ^ 2 * η ^ 2 := by
    intro α h0 h1
    simp only [hf, abs_mul, abs_pow]
    have a1 : |1 + Real.cos (2 * π * α)| ≤ 2 * π ^ 2 * η ^ 2 := by
      rw [abs_of_nonneg (one_add_cos_nonneg α)]
      refine one_add_cos_near_half.trans ?_
      have : (1 / 2 - |α|) ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ h0 h1 2
      nlinarith [Real.pi_pos]
    have a2 := Real.abs_cos_le_one (2 * π * α * Δ)
    have a3 : |Real.cos (2 * π * α)| ^ N ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
    calc _ ≤ 2 * π ^ 2 * η ^ 2 * 1 * 1 := by gcongr
      _ = _ := by ring
  have h5 := split_five hfc hη0 hη hE0 hmid hedge
  rw [hfull] at h5
  have : Jw η N Δ = ∫ α in (-η)..η, f α := rfl
  rw [this]
  have : 2 * (2 * π ^ 2 * η ^ 2) * η = 4 * π ^ 2 * η ^ 3 := by ring
  linarith

theorem abs_integral_le_of_abs_le {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Set.Icc a b, |f x| ≤ C) : |∫ x in a..b, f x| ≤ C * (b - a) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := a) (b := b) (C := C)
    (fun x hx => by
      rw [Set.uIoc_of_le hab] at hx
      exact h x (Set.Ioc_subset_Icc_self hx))
  rwa [abs_of_nonneg (by linarith : 0 ≤ b - a), Real.norm_eq_abs] at this

/-- For `N ≡ Δ (mod 2)` the integrand of `J` has period `1/2`. -/
theorem periodic_half {N : ℕ} {Δ : ℤ} (hpar : Even ((N : ℤ) - Δ)) :
    Function.Periodic (fun α : ℝ => Real.cos (2 * π * α * Δ) * Real.cos (2 * π * α) ^ N)
      (1 / 2) := by
  intro α
  show Real.cos (2 * π * (α + 1 / 2) * Δ) * Real.cos (2 * π * (α + 1 / 2)) ^ N =
    Real.cos (2 * π * α * Δ) * Real.cos (2 * π * α) ^ N
  rw [cos_mul_cos_pow, cos_mul_cos_pow]
  refine sum_congr rfl fun j _ => ?_
  obtain ⟨k, hk⟩ := hpar
  have hm : ((2 * j : ℤ) - N - Δ) = 2 * ((j : ℤ) - N + k) := by omega
  have hx : 2 * π * (α + 1 / 2) * (((2 * j : ℤ) - N - Δ : ℤ) : ℝ) =
      2 * π * α * (((2 * j : ℤ) - N - Δ : ℤ) : ℝ) + (((j : ℤ) - N + k : ℤ) : ℝ) * (2 * π) := by
    rw [hm]; push_cast; ring
  rw [hx, Real.cos_add_int_mul_two_pi]

/-- For `N ≡ Δ (mod 2)`: `|2 J(N, Δ) - Pr(S_N = Δ)| ≤ e^{-2π²η²N}`. -/
theorem abs_two_J_sub_PS {η : ℝ} {N : ℕ} {Δ : ℤ} (hpar : Even ((N : ℤ) - Δ)) (hη0 : 0 < η)
    (hη : η ≤ 1 / 4) :
    |2 * Jx η N Δ - PS N Δ| ≤ Real.exp (-(2 * π ^ 2 * η ^ 2 * N)) := by
  set f := fun α : ℝ => Real.cos (2 * π * α * Δ) * Real.cos (2 * π * α) ^ N with hf
  have hfc : Continuous f := by fun_prop
  have hper := periodic_half hpar
  have i := fun a b => hfc.intervalIntegrable (μ := MeasureTheory.volume) a b
  have h1 : ∫ x in (-1 / 2 : ℝ)..0, f x = ∫ x in (-1 / 4 : ℝ)..(1 / 4), f x := by
    have := hper.intervalIntegral_add_eq (-1 / 2) (-1 / 4)
    rwa [show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num,
      show (-1 / 4 : ℝ) + 1 / 2 = 1 / 4 by norm_num] at this
  have h2 : ∫ x in (0 : ℝ)..(1 / 2), f x = ∫ x in (-1 / 4 : ℝ)..(1 / 4), f x := by
    have := hper.intervalIntegral_add_eq 0 (-1 / 4)
    rwa [show (0 : ℝ) + 1 / 2 = 1 / 2 by norm_num,
      show (-1 / 4 : ℝ) + 1 / 2 = 1 / 4 by norm_num] at this
  have hP : PS N Δ = 2 * ∫ α in (-1 / 4 : ℝ)..(1 / 4), f α := by
    rw [← integral_full_J, ← intervalIntegral.integral_add_adjacent_intervals (i (-1 / 2) 0)
      (i 0 (1 / 2))]
    simp only [hf] at h1 h2 ⊢
    rw [h1, h2]; ring
  set E := Real.exp (-(2 * π ^ 2 * η ^ 2 * N))
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hout : ∀ α, η ≤ |α| → |α| ≤ 1 / 4 → |f α| ≤ E := by
    intro α h1 h2
    simp only [hf, abs_mul, abs_pow]
    have a2 := Real.abs_cos_le_one (2 * π * α * Δ)
    have a3 := abs_cos_pow_mid N hη0.le hη h1 (by linarith)
    calc _ ≤ 1 * E := by gcongr
      _ = E := one_mul _
  have sA := intervalIntegral.integral_add_adjacent_intervals (i (-1 / 4) (-η)) (i (-η) η)
  have sB := intervalIntegral.integral_add_adjacent_intervals (i (-1 / 4) η) (i η (1 / 4))
  have bA := abs_integral_le_of_abs_le (f := f) (C := E) (by linarith : (-1 / 4 : ℝ) ≤ -η)
    (fun α hα => by
      obtain ⟨ha, hb⟩ := hα
      exact hout α (by rw [abs_of_neg (by linarith : α < 0)]; linarith)
        (by rw [abs_of_neg (by linarith : α < 0)]; linarith))
  have bB := abs_integral_le_of_abs_le (f := f) (C := E) (by linarith : (η : ℝ) ≤ 1 / 4)
    (fun α hα => by
      obtain ⟨ha, hb⟩ := hα
      exact hout α (by rw [abs_of_pos (by linarith : 0 < α)]; linarith)
        (by rw [abs_of_pos (by linarith : 0 < α)]; linarith))
  have hJ : Jx η N Δ = ∫ α in (-η)..η, f α := rfl
  rw [hP, hJ]
  have k : E * (-η - -1 / 4) + E * (1 / 4 - η) ≤ E / 2 := by nlinarith
  rw [abs_le] at bA bB ⊢
  constructor <;> nlinarith

/-- `|J(N, Δ) - J(N+1, Δ)| ≤ 4π²η³` (the crude form of the last display of the proof of
`lem:e19-arc`; it uses `1 - cos 2πα ≤ 2π²η²` on `[-η, η]`). -/
theorem abs_J_sub_J_succ {η : ℝ} (N : ℕ) (Δ : ℤ) (hη0 : 0 < η) :
    |Jx η N Δ - Jx η (N + 1) Δ| ≤ 4 * π ^ 2 * η ^ 3 := by
  have hc : ∀ N : ℕ, Continuous fun α : ℝ => Real.cos (2 * π * α * Δ) * Real.cos (2 * π * α) ^ N :=
    fun N => by fun_prop
  unfold Jx
  rw [← intervalIntegral.integral_sub ((hc N).intervalIntegrable _ _)
    ((hc (N + 1)).intervalIntegrable _ _)]
  have := abs_integral_le_of_abs_le (a := -η) (b := η) (C := 2 * π ^ 2 * η ^ 2)
    (f := fun α => Real.cos (2 * π * α * Δ) * Real.cos (2 * π * α) ^ N -
      Real.cos (2 * π * α * Δ) * Real.cos (2 * π * α) ^ (N + 1)) (by linarith) (fun α hα => by
      have hα' : |α| ≤ η := abs_le.mpr hα
      have he : Real.cos (2 * π * α * Δ) * Real.cos (2 * π * α) ^ N -
          Real.cos (2 * π * α * Δ) * Real.cos (2 * π * α) ^ (N + 1) =
          Real.cos (2 * π * α * Δ) * Real.cos (2 * π * α) ^ N * (1 - Real.cos (2 * π * α)) := by
        ring
      rw [he, abs_mul, abs_mul, abs_pow]
      have a1 := Real.abs_cos_le_one (2 * π * α * Δ)
      have a2 : |Real.cos (2 * π * α)| ^ N ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
      have a3 : |1 - Real.cos (2 * π * α)| ≤ 2 * π ^ 2 * η ^ 2 := by
        have hc1 := Real.cos_le_one (2 * π * α)
        have hc2 := Real.one_sub_sq_div_two_le_cos (x := 2 * π * α)
        rw [abs_of_nonneg (by linarith)]
        have : α ^ 2 ≤ η ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hα' 2
        nlinarith [Real.pi_pos]
      calc _ ≤ 1 * 1 * (2 * π ^ 2 * η ^ 2) := by gcongr
        _ = _ := by ring)
  calc _ ≤ 2 * π ^ 2 * η ^ 2 * (η - -η) := this
    _ = _ := by ring

/-- **Lemma `lem:e19-arc`, second inequality, lower half** (the form the proof of Theorem
`thm:e19-exact` uses): with `N' ∈ {N, N+1}`, `N' ≡ Δ (mod 2)`,
`J(N, Δ) ≥ ½ Pr(S_{N'} = Δ) - ½ e^{-2π²η²N} - 4π²η³`. The printed two-sided bound
`|J - ½ Pr| ≤ 0.2 N^{-3/2} + ½ e^{-2π²η²N}` is `lemma_e19_arc_J` below. -/
theorem lemma_e19_arc_J_lower {η : ℝ} (N N' : ℕ) (Δ : ℤ) (hη0 : 0 < η) (hη : η ≤ 1 / 4)
    (hN' : N' = N ∨ N' = N + 1) (hpar : Even ((N' : ℤ) - Δ)) :
    PS N' Δ / 2 - Real.exp (-(2 * π ^ 2 * η ^ 2 * N)) / 2 - 4 * π ^ 2 * η ^ 3 ≤ Jx η N Δ := by
  have h3 : 0 ≤ 4 * π ^ 2 * η ^ 3 := by positivity
  have hmono : Real.exp (-(2 * π ^ 2 * η ^ 2 * N')) ≤ Real.exp (-(2 * π ^ 2 * η ^ 2 * N)) := by
    apply Real.exp_le_exp.2
    have : (N : ℝ) ≤ N' := by rcases hN' with h | h <;> rw [h] <;> push_cast <;> linarith
    have : 0 ≤ 2 * π ^ 2 * η ^ 2 := by positivity
    nlinarith
  have hA := abs_two_J_sub_PS hpar hη0 hη (N := N')
  rw [abs_le] at hA
  rcases hN' with h | h
  · subst h; linarith
  · have hB := abs_J_sub_J_succ N Δ hη0
    rw [abs_le] at hB
    subst h
    linarith

/-! ### Lower bounds for the model (Lemma `lem:e19-binom` applied) -/

theorem exp_mono_aux {d B N : ℝ} (hd : |d| ≤ B) (hBN : B < N) :
    Real.exp (-B ^ 2 / (N - B)) ≤ Real.exp (-d ^ 2 / (N - |d|)) := by
  apply Real.exp_le_exp.2
  rw [neg_div, neg_div, neg_le_neg_iff]
  have h0 : 0 ≤ |d| := abs_nonneg d
  have hd2 : d ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ h0 hd 2
  exact div_le_div₀ (by positivity) hd2 (by linarith) (by linarith)

theorem choose_term_ge {N : ℕ} {d : ℤ} {B : ℝ} (hN : 1 ≤ N) (hdB : |(d : ℝ)| ≤ B) (hBN : B < N)
    (hpar : Even ((N : ℤ) + d)) :
    ∃ j ∈ range (N + 1), (2 * j : ℤ) - N = d ∧
      1 / Real.sqrt (2 * N + 2) * Real.exp (-B ^ 2 / (N - B)) ≤ (N.choose j : ℝ) / 2 ^ N := by
  obtain ⟨k, hk⟩ := hpar
  have hdN : |d| < (N : ℤ) := by
    have : |(d : ℝ)| < N := lt_of_le_of_lt hdB hBN
    rw [← Int.cast_abs] at this; exact_mod_cast this
  have hk0 : 0 ≤ k := by rw [abs_lt] at hdN; omega
  refine ⟨k.toNat, ?_, ?_, ?_⟩
  · rw [mem_range]; rw [abs_lt] at hdN; omega
  · rw [abs_lt] at hdN; omega
  · have hj : (2 * (k.toNat : ℕ) : ℤ) = N + d := by omega
    refine le_trans ?_ (lemma_e19_binom hN hdN hj)
    exact mul_le_mul_of_nonneg_left (exp_mono_aux hdB hBN) (by positivity)

/-- `E w(S_N - Δ) ≥ (2N+2)^{-1/2} exp(-(|Δ|+1)²/(N - |Δ| - 1))` when `|Δ| + 1 < N`. -/
theorem Ew_ge {N : ℕ} {Δ : ℤ} (hN : 1 ≤ N) (hb : |(Δ : ℝ)| + 1 < N) :
    1 / Real.sqrt (2 * N + 2) * Real.exp (-(|(Δ : ℝ)| + 1) ^ 2 / (N - (|(Δ : ℝ)| + 1))) ≤
      Ew N Δ := by
  set B := |(Δ : ℝ)| + 1
  set c := 1 / Real.sqrt (2 * N + 2) * Real.exp (-B ^ 2 / (N - B))
  have hterm : ∀ j ∈ range (N + 1), 0 ≤ (N.choose j : ℝ) / 2 ^ N * w ((2 * j : ℤ) - N - Δ) :=
    fun j _ => mul_nonneg (by positivity) (w_nonneg _)
  rcases Int.even_or_odd ((N : ℤ) + Δ) with he | ho
  · obtain ⟨j, hj, hjd, hjc⟩ := choose_term_ge hN (d := Δ) (B := B) (by simp [B]) hb he
    have hw : w ((2 * j : ℤ) - N - Δ) = 1 := by rw [show (2 * j : ℤ) - N - Δ = 0 by omega]; simp [w]
    calc c ≤ (N.choose j : ℝ) / 2 ^ N * w ((2 * j : ℤ) - N - Δ) := by rw [hw, mul_one]; exact hjc
      _ ≤ Ew N Δ := single_le_sum hterm hj
  · have he1 : Even ((N : ℤ) + (Δ + 1)) := by rw [← add_assoc]; exact ho.add_one
    have he2 : Even ((N : ℤ) + (Δ - 1)) := by
      rw [show (N : ℤ) + (Δ - 1) = (N + Δ) + 1 - 2 by ring]
      exact (ho.add_one).sub (by decide)
    have hB1 : |((Δ + 1 : ℤ) : ℝ)| ≤ B := by push_cast; exact (abs_add_le _ _).trans (by simp [B])
    have hB2 : |((Δ - 1 : ℤ) : ℝ)| ≤ B := by push_cast; exact (abs_sub _ _).trans (by simp [B])
    obtain ⟨j₁, hj₁, hd₁, hc₁⟩ := choose_term_ge hN hB1 hb he1
    obtain ⟨j₂, hj₂, hd₂, hc₂⟩ := choose_term_ge hN hB2 hb he2
    have hne : j₁ ≠ j₂ := by intro h; subst h; omega
    have hw1 : w ((2 * j₁ : ℤ) - N - Δ) = 1 / 2 := by
      rw [show (2 * j₁ : ℤ) - N - Δ = 1 by omega]; norm_num [w]
    have hw2 : w ((2 * j₂ : ℤ) - N - Δ) = 1 / 2 := by
      rw [show (2 * j₂ : ℤ) - N - Δ = -1 by omega]; norm_num [w]
    have hsub : ({j₁, j₂} : Finset ℕ) ⊆ range (N + 1) := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    calc c = c / 2 + c / 2 := by ring
      _ ≤ (N.choose j₁ : ℝ) / 2 ^ N * w ((2 * j₁ : ℤ) - N - Δ) +
          (N.choose j₂ : ℝ) / 2 ^ N * w ((2 * j₂ : ℤ) - N - Δ) := by
          rw [hw1, hw2]; linarith
      _ = ∑ j ∈ {j₁, j₂}, (N.choose j : ℝ) / 2 ^ N * w ((2 * j : ℤ) - N - Δ) := by
          rw [sum_pair hne]
      _ ≤ Ew N Δ := sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hterm j hj)

theorem PS_nonneg (N : ℕ) (d : ℤ) : 0 ≤ PS N d :=
  sum_nonneg fun j _ => mul_nonneg (by positivity) (by split_ifs <;> norm_num)

theorem Ew_nonneg (N : ℕ) (d : ℤ) : 0 ≤ Ew N d :=
  sum_nonneg fun j _ => mul_nonneg (by positivity) (w_nonneg _)

/-- `Pr(S_N = Δ) ≥ (2N+2)^{-1/2} exp(-Δ²/(N - |Δ|))` when `N ≡ Δ (mod 2)`, `|Δ| < N`. -/
theorem PS_ge {N : ℕ} {Δ : ℤ} {B : ℝ} (hN : 1 ≤ N) (hdB : |(Δ : ℝ)| ≤ B) (hb : B < N)
    (hpar : Even ((N : ℤ) - Δ)) :
    1 / Real.sqrt (2 * N + 2) * Real.exp (-B ^ 2 / (N - B)) ≤ PS N Δ := by
  have he : Even ((N : ℤ) + Δ) := by
    rw [show (N : ℤ) + Δ = (N - Δ) + 2 * Δ by ring]; exact hpar.add (even_two_mul Δ)
  obtain ⟨j, hj, hjd, hjc⟩ := choose_term_ge hN hdB hb he
  have hterm : ∀ j ∈ range (N + 1), 0 ≤ (N.choose j : ℝ) / 2 ^ N *
      (if (2 * j : ℤ) - N = Δ then 1 else 0) :=
    fun j _ => mul_nonneg (by positivity) (by split_ifs <;> norm_num)
  calc _ ≤ (N.choose j : ℝ) / 2 ^ N * (if (2 * j : ℤ) - N = Δ then 1 else 0) := by
        simp only [hjd, ↓reduceIte, mul_one]; exact hjc
    _ ≤ PS N Δ := single_le_sum hterm hj

/-- Averages: a function that is `≥ a` at good points and `≥ -k` everywhere, with at most a
fraction `β` of bad points, averages to at least `a - (a + k) β`. -/
theorem avg_ge {lam M : ℕ} (g : ℕ → ℕ) (F : ℕ → ℝ) {a k β : ℝ} (hak : 0 ≤ a + k)
    (hgood : ∀ N, M ≤ N → a ≤ F N) (hbad : ∀ N, -k ≤ F N)
    (hcount : (((range (2 ^ lam)).filter (fun V => g V < M)).card : ℝ) ≤ 2 ^ lam * β) :
    a - (a + k) * β ≤ ((2 : ℝ) ^ lam)⁻¹ * ∑ V ∈ range (2 ^ lam), F (g V) := by
  have h2 : (0 : ℝ) < 2 ^ lam := by positivity
  have hpt : ∀ V ∈ range (2 ^ lam), a - (a + k) * (if g V < M then 1 else 0) ≤ F (g V) := by
    intro V _
    split_ifs with h
    · linarith [hbad (g V)]
    · linarith [hgood (g V) (by omega)]
  have hs := sum_le_sum hpt
  rw [sum_sub_distrib, sum_const, card_range, ← mul_sum, sum_boole, nsmul_eq_mul] at hs
  push_cast at hs
  rw [le_inv_mul_iff₀ h2]
  nlinarith

/-! ### The offset sums as integrals -/

theorem re_ee_mul_Sn (n : ℕ) (Δ : ℤ) (α : ℝ) :
    (ee (-(α * Δ)) * Sn n α).re =
      ∑ u ∈ range n, Λ u * Real.cos (2 * π * α * ((Dz n u - Δ : ℤ) : ℝ)) := by
  unfold Sn
  rw [Finset.mul_sum, Complex.re_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_left_comm, ← ee_add, Complex.re_ofReal_mul, re_ee]
  unfold Dz; push_cast; ring_nf

theorem re_ee_mul_le (x : ℝ) (z : ℂ) : |(ee x * z).re| ≤ ‖z‖ :=
  (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_ee, one_mul])

theorem continuous_reD (n : ℕ) (Δ : ℤ) : Continuous fun α : ℝ => (ee (-(α * Δ)) * Sn n α).re := by
  apply Complex.continuous_re.comp
  exact (by unfold ee; fun_prop : Continuous fun α : ℝ => ee (-(α * Δ))).mul (continuous_Sn n)

/-- `W_Δ = Σ_{u ≤ n-1} Λ(u) w(D(u) - Δ)`. -/
noncomputable def WsumD (n : ℕ) (Δ : ℤ) : ℝ := ∑ u ∈ range n, Λ u * w (Dz n u - Δ)

/-- `J_Δ-sum = Σ_{u ≤ n-1} Λ(u) 1[D(u) = Δ]`. -/
noncomputable def JsumD (n : ℕ) (Δ : ℤ) : ℝ :=
  ∑ u ∈ range n, Λ u * (if Dz n u = Δ then 1 else 0)

/-- The integrand `(1 + cos 2πα) Re(e(-αΔ) S_n(α))`. -/
noncomputable def gIntD (n : ℕ) (Δ : ℤ) (α : ℝ) : ℝ :=
  (1 + Real.cos (2 * π * α)) * (ee (-(α * Δ)) * Sn n α).re

theorem continuous_gIntD (n : ℕ) (Δ : ℤ) : Continuous (gIntD n Δ) := by
  unfold gIntD
  exact (continuous_const.add (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
    (continuous_reD n Δ)

theorem WsumD_eq_integral (n : ℕ) (Δ : ℤ) :
    ∫ α in (-1 / 2 : ℝ)..(1 / 2), gIntD n Δ α = WsumD n Δ := by
  unfold gIntD
  simp_rw [re_ee_mul_Sn, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun u _ =>
    (by fun_prop : Continuous _).intervalIntegrable _ _)]
  refine sum_congr rfl fun u _ => ?_
  simp_rw [show ∀ α : ℝ, (1 + Real.cos (2 * π * α)) *
      (Λ u * Real.cos (2 * π * α * ((Dz n u - Δ : ℤ) : ℝ))) =
      Λ u * ((1 + Real.cos (2 * π * α)) * Real.cos (2 * π * α * ((Dz n u - Δ : ℤ) : ℝ))) by
        intro; ring]
  rw [intervalIntegral.integral_const_mul, integral_weight]

theorem JsumD_eq_integral (n : ℕ) (Δ : ℤ) :
    ∫ α in (-1 / 2 : ℝ)..(1 / 2), (ee (-(α * Δ)) * Sn n α).re = JsumD n Δ := by
  simp_rw [re_ee_mul_Sn]
  rw [intervalIntegral.integral_finsetSum (fun u _ =>
    (by fun_prop : Continuous _).intervalIntegrable _ _)]
  refine sum_congr rfl fun u _ => ?_
  rw [intervalIntegral.integral_const_mul]
  have hf : (fun α : ℝ => Real.cos (2 * π * α * ((Dz n u - Δ : ℤ) : ℝ))) =
      fun α => Real.cos (2 * π * ((Dz n u - Δ : ℤ) : ℝ) * α) := by funext α; ring_nf
  rw [hf, integral_cos_int]
  congr 1
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The prime powers: `W_Δ ≤ Σ_{p < n prime, |D(p) - Δ| ≤ 1} log p + (ψ(n-1) - θ(n-1))`. -/
theorem WsumD_le (n : ℕ) (Δ : ℤ) :
    WsumD n Δ ≤ ∑ u ∈ range n with u.Prime ∧ |Dz n u - Δ| ≤ 1, Real.log u +
      (ψ ((n : ℝ) - 1) - θ ((n : ℝ) - 1)) := by
  have hpt : ∀ u ∈ range n, Λ u * w (Dz n u - Δ) ≤
      (if u.Prime ∧ |Dz n u - Δ| ≤ 1 then Real.log u else 0) +
        (Λ u - if u.Prime then Real.log u else 0) := by
    intro u _
    have hw0 := w_nonneg (Dz n u - Δ)
    have hw1 := w_le_one (Dz n u - Δ)
    have hΛ : 0 ≤ Λ u := vonMangoldt_nonneg
    by_cases hp : u.Prime
    · rw [vonMangoldt_apply_prime hp] at hΛ ⊢
      by_cases hd : |Dz n u - Δ| ≤ 1
      · simp only [hp, hd, and_self, ite_true, sub_self, add_zero]
        nlinarith
      · simp only [hp, hd, and_false, ite_false, ite_true, sub_self, add_zero,
          w_eq_zero hd, mul_zero, le_refl]
    · simp only [hp, false_and, ite_false, sub_zero, zero_add]
      nlinarith
  calc WsumD n Δ ≤ ∑ u ∈ range n, ((if u.Prime ∧ |Dz n u - Δ| ≤ 1 then Real.log u else 0) +
        (Λ u - if u.Prime then Real.log u else 0)) := sum_le_sum hpt
    _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← sum_filter, ← sum_filter, psi_eq_range,
          theta_eq_range]

theorem JsumD_le (n : ℕ) (Δ : ℤ) :
    JsumD n Δ ≤ ∑ u ∈ range n with u.Prime ∧ Dz n u = Δ, Real.log u +
      (ψ ((n : ℝ) - 1) - θ ((n : ℝ) - 1)) := by
  have hpt : ∀ u ∈ range n, Λ u * (if Dz n u = Δ then 1 else 0) ≤
      (if u.Prime ∧ Dz n u = Δ then Real.log u else 0) +
        (Λ u - if u.Prime then Real.log u else 0) := by
    intro u _
    have hΛ : 0 ≤ Λ u := vonMangoldt_nonneg
    by_cases hp : u.Prime
    · rw [vonMangoldt_apply_prime hp] at hΛ ⊢
      by_cases hd : Dz n u = Δ <;> simp [hp, hd]
    · by_cases hd : Dz n u = Δ <;> simp [hp, hd, hΛ]
  calc JsumD n Δ ≤ ∑ u ∈ range n, ((if u.Prime ∧ Dz n u = Δ then Real.log u else 0) +
        (Λ u - if u.Prime then Real.log u else 0)) := sum_le_sum hpt
    _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← sum_filter, ← sum_filter, psi_eq_range,
          theta_eq_range]

/-! ### Near `0`: Proposition F with the offset -/

/-- The real form of the model, `Φ_n(γ) = 2^{-λ₀} Σ_V cos(2πγ)^{N₁(V)}` ((F1)). -/
noncomputable def phiR (L n : ℕ) (γ : ℝ) : ℝ :=
  ((2 : ℝ) ^ lam0 L)⁻¹ * ∑ V ∈ range (2 ^ lam0 L), Real.cos (2 * π * γ) ^ N1 L n V

theorem reD_near {L n : ℕ} {Δ : ℤ} {α e ψ₀ : ℝ} (hΦ : Phi L n α = (phiR L n α : ℂ))
    (hE : ‖Sn n α - (ψ₀ : ℂ) * Phi L n α‖ ≤ e) :
    ψ₀ * (Real.cos (2 * π * α * Δ) * phiR L n α) - e ≤ (ee (-(α * Δ)) * Sn n α).re := by
  have h1 : ee (-(α * Δ)) * Sn n α = ee (-(α * Δ)) * ((ψ₀ * phiR L n α : ℝ) : ℂ) +
      ee (-(α * Δ)) * (Sn n α - (ψ₀ : ℂ) * Phi L n α) := by rw [hΦ]; push_cast; ring
  rw [h1, Complex.add_re, Complex.re_mul_ofReal, re_ee,
    show 2 * π * -(α * Δ) = -(2 * π * α * Δ) by ring, Real.cos_neg]
  have := (re_ee_mul_le (-(α * Δ)) (Sn n α - (ψ₀ : ℂ) * Phi L n α)).trans hE
  rw [abs_le] at this
  have : ψ₀ * (Real.cos (2 * π * α * Δ) * phiR L n α) =
      Real.cos (2 * π * α * Δ) * (ψ₀ * phiR L n α) := by ring
  linarith

theorem continuous_phiR (L n : ℕ) : Continuous (phiR L n) := by
  unfold phiR; fun_prop

/-- The error of the model near `0`, from (F2) and (F3). -/
theorem err_near {C₂ : ℝ} {L n : ℕ} (hF2 : F2 210 L) (hF3 : F3 C₂ 210 L) (hn : n ≤ 2 ^ L)
    {α : ℝ} (hα : |α| ≤ eta 210 L) :
    ‖Sn n α - (ψ ((n : ℝ) - 1) : ℂ) * Phi L n α‖ ≤
      8 * π * eta 210 L * mu L * ψ ((n : ℝ) - 1) +
        ((4 * ((L : ℝ) ^ 3)⁻¹ + 12 * (Kpar 210 L : ℝ) ^ 2 * Zpar 210 L ^ (2 * Kpar 210 L) *
          (2 : ℝ) ^ (-(mu L : ℝ) / 4)) * ψ ((n : ℝ) - 1) +
        12 * (Kpar 210 L : ℝ) ^ 2 * Zpar 210 L ^ (2 * Kpar 210 L) * B1 C₂ L) := by
  have h2 := hF2 α hα n hn
  rw [NN_eq_Sn] at h2
  have h3 := hF3 α hα n hn
  calc ‖Sn n α - (ψ ((n : ℝ) - 1) : ℂ) * Phi L n α‖
      = ‖(Sn n α - NI L n α) + (NI L n α - (ψ ((n : ℝ) - 1) : ℂ) * Phi L n α)‖ := by ring_nf
    _ ≤ ‖Sn n α - NI L n α‖ + ‖NI L n α - (ψ ((n : ℝ) - 1) : ℂ) * Phi L n α‖ := norm_add_le _ _
    _ ≤ _ := add_le_add h2 h3

/-- **Near `0`, with the weight** (proof of `thm:e19-within`):
`∫_{-η}^{η} (1 + cos 2πα) Re(e(-αΔ) S_n(α)) dα ≥ ψ(n-1) E_n[J_w(N₁, Δ)] - 4η e`, where `e` is the
error of (F2) + (F3). -/
theorem near_zero_D {C₂ : ℝ} {L n : ℕ} (Δ : ℤ) (hF1 : F1 210 L) (hF2 : F2 210 L)
    (hF3 : F3 C₂ 210 L) (hn : n ≤ 2 ^ L) (hη0 : 0 < eta 210 L) :
    ψ ((n : ℝ) - 1) * (((2 : ℝ) ^ lam0 L)⁻¹ *
        ∑ V ∈ range (2 ^ lam0 L), Jw (eta 210 L) (N1 L n V) Δ) -
      4 * eta 210 L * (8 * π * eta 210 L * mu L * ψ ((n : ℝ) - 1) +
        ((4 * ((L : ℝ) ^ 3)⁻¹ + 12 * (Kpar 210 L : ℝ) ^ 2 * Zpar 210 L ^ (2 * Kpar 210 L) *
          (2 : ℝ) ^ (-(mu L : ℝ) / 4)) * ψ ((n : ℝ) - 1) +
        12 * (Kpar 210 L : ℝ) ^ 2 * Zpar 210 L ^ (2 * Kpar 210 L) * B1 C₂ L)) ≤
      ∫ α in (-eta 210 L)..(eta 210 L), gIntD n Δ α := by
  set η := eta 210 L with hηdef
  set ψ₀ := ψ ((n : ℝ) - 1) with hψ₀
  set e := 8 * π * η * mu L * ψ₀ +
    ((4 * ((L : ℝ) ^ 3)⁻¹ + 12 * (Kpar 210 L : ℝ) ^ 2 * Zpar 210 L ^ (2 * Kpar 210 L) *
      (2 : ℝ) ^ (-(mu L : ℝ) / 4)) * ψ₀ +
    12 * (Kpar 210 L : ℝ) ^ 2 * Zpar 210 L ^ (2 * Kpar 210 L) * B1 C₂ L) with he
  set f : ℝ → ℝ := fun α => ψ₀ * ((1 + Real.cos (2 * π * α)) * Real.cos (2 * π * α * Δ) *
    phiR L n α) with hf
  have hfc : Continuous f := by
    simp only [hf]; have := continuous_phiR L n; fun_prop
  have hpt : ∀ α ∈ Set.Icc (-η) η, f α - 2 * e ≤ gIntD n Δ α := by
    intro α hα
    have hαη : |α| ≤ η := abs_le.mpr hα
    have hΦ : Phi L n α = (phiR L n α : ℂ) := (hF1 n).1 α
    have hE := err_near hF2 hF3 hn hαη
    have hre := reD_near (Δ := Δ) hΦ hE
    have he0 : 0 ≤ e := (norm_nonneg _).trans hE
    have hc0 := one_add_cos_nonneg α
    have hc2 := one_add_cos_le_two α
    simp only [hf, gIntD]
    set c := 1 + Real.cos (2 * π * α)
    have : ψ₀ * (c * Real.cos (2 * π * α * Δ) * phiR L n α) =
        c * (ψ₀ * (Real.cos (2 * π * α * Δ) * phiR L n α)) := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left hre hc0, mul_le_mul_of_nonneg_right hc2 he0]
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (by linarith : -η ≤ η)
    ((show Continuous fun α => f α - 2 * e from hfc.sub continuous_const).intervalIntegrable (-η) η)
    ((continuous_gIntD n Δ).intervalIntegrable (-η) η) hpt
  rw [intervalIntegral.integral_sub (hfc.intervalIntegrable (-η) η) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hint : ∫ α in (-η)..η, f α = ψ₀ * (((2 : ℝ) ^ lam0 L)⁻¹ *
      ∑ V ∈ range (2 ^ lam0 L), Jw η (N1 L n V) Δ) := by
    simp only [hf, phiR]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have : (fun α : ℝ => (1 + Real.cos (2 * π * α)) * Real.cos (2 * π * α * Δ) *
        (((2 : ℝ) ^ lam0 L)⁻¹ * ∑ V ∈ range (2 ^ lam0 L), Real.cos (2 * π * α) ^ N1 L n V)) =
        fun α => ((2 : ℝ) ^ lam0 L)⁻¹ * ∑ V ∈ range (2 ^ lam0 L),
          (1 + Real.cos (2 * π * α)) * Real.cos (2 * π * α * Δ) *
            Real.cos (2 * π * α) ^ N1 L n V := by
      funext α; simp only [Finset.mul_sum]; exact sum_congr rfl fun V _ => by ring
    rw [this, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
      (fun V _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
    rfl
  rw [hint] at hmono
  have : (η - -η) * (2 * e) = 4 * η * e := by ring
  linarith

/-- **Near `0`, without the weight** (proof of `thm:e19-exact`):
`∫_{-η}^{η} Re(e(-αΔ) S_n(α)) dα ≥ ψ(n-1) E_n[J(N₁, Δ)] - 2η e`. -/
theorem near_zero_JD {C₂ : ℝ} {L n : ℕ} (Δ : ℤ) (hF1 : F1 210 L) (hF2 : F2 210 L)
    (hF3 : F3 C₂ 210 L) (hn : n ≤ 2 ^ L) (hη0 : 0 < eta 210 L) :
    ψ ((n : ℝ) - 1) * (((2 : ℝ) ^ lam0 L)⁻¹ *
        ∑ V ∈ range (2 ^ lam0 L), Jx (eta 210 L) (N1 L n V) Δ) -
      2 * eta 210 L * (8 * π * eta 210 L * mu L * ψ ((n : ℝ) - 1) +
        ((4 * ((L : ℝ) ^ 3)⁻¹ + 12 * (Kpar 210 L : ℝ) ^ 2 * Zpar 210 L ^ (2 * Kpar 210 L) *
          (2 : ℝ) ^ (-(mu L : ℝ) / 4)) * ψ ((n : ℝ) - 1) +
        12 * (Kpar 210 L : ℝ) ^ 2 * Zpar 210 L ^ (2 * Kpar 210 L) * B1 C₂ L)) ≤
      ∫ α in (-eta 210 L)..(eta 210 L), (ee (-(α * Δ)) * Sn n α).re := by
  set η := eta 210 L with hηdef
  set ψ₀ := ψ ((n : ℝ) - 1) with hψ₀
  set e := 8 * π * η * mu L * ψ₀ +
    ((4 * ((L : ℝ) ^ 3)⁻¹ + 12 * (Kpar 210 L : ℝ) ^ 2 * Zpar 210 L ^ (2 * Kpar 210 L) *
      (2 : ℝ) ^ (-(mu L : ℝ) / 4)) * ψ₀ +
    12 * (Kpar 210 L : ℝ) ^ 2 * Zpar 210 L ^ (2 * Kpar 210 L) * B1 C₂ L) with he
  set f : ℝ → ℝ := fun α => ψ₀ * (Real.cos (2 * π * α * Δ) * phiR L n α) with hf
  have hfc : Continuous f := by
    simp only [hf]; have := continuous_phiR L n; fun_prop
  have hpt : ∀ α ∈ Set.Icc (-η) η, f α - e ≤ (ee (-(α * Δ)) * Sn n α).re := by
    intro α hα
    have hαη : |α| ≤ η := abs_le.mpr hα
    exact reD_near (Δ := Δ) ((hF1 n).1 α) (err_near hF2 hF3 hn hαη)
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (by linarith : -η ≤ η)
    ((show Continuous fun α => f α - e from hfc.sub continuous_const).intervalIntegrable (-η) η)
    ((continuous_reD n Δ).intervalIntegrable (-η) η) hpt
  rw [intervalIntegral.integral_sub (hfc.intervalIntegrable (-η) η) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hint : ∫ α in (-η)..η, f α = ψ₀ * (((2 : ℝ) ^ lam0 L)⁻¹ *
      ∑ V ∈ range (2 ^ lam0 L), Jx η (N1 L n V) Δ) := by
    simp only [hf, phiR]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have : (fun α : ℝ => Real.cos (2 * π * α * Δ) *
        (((2 : ℝ) ^ lam0 L)⁻¹ * ∑ V ∈ range (2 ^ lam0 L), Real.cos (2 * π * α) ^ N1 L n V)) =
        fun α => ((2 : ℝ) ^ lam0 L)⁻¹ * ∑ V ∈ range (2 ^ lam0 L),
          Real.cos (2 * π * α * Δ) * Real.cos (2 * π * α) ^ N1 L n V := by
      funext α; simp only [Finset.mul_sum]; exact sum_congr rfl fun V _ => by ring
    rw [this, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
      (fun V _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
    rfl
  rw [hint] at hmono
  have : (η - -η) * e = 2 * η * e := by ring
  linarith

/-! ### Averages over `V` (Lemma `lem:e19-stuck` applied) -/

theorem N1_le_ell (L n V : ℕ) (h2μ : 2 * mu L ≤ L) : N1 L n V ≤ ell L := by
  unfold N1
  refine (card_filter_le _ _).trans ?_
  unfold D5TheoremG.Iset lam0 ell; simp; omega

/-- The number of `V < 2^{λ₀}` with fewer than `⌈ℓ/4⌉` stuck positions in `I` is at most
`2^{λ₀} e^{-(⌈ℓ/4⌉ - 1)/6}` (Lemma `lem:e19-stuck`). -/
theorem card_bad_le (L n : ℕ) (h2μ : 2 * mu L ≤ L) (hℓ : 1 ≤ ell L) :
    (((range (2 ^ lam0 L)).filter (fun V => N1 L n V < (ell L + 3) / 4)).card : ℝ) ≤
      2 ^ lam0 L * Real.exp (-((((ell L + 3) / 4 : ℕ) : ℝ) - 1) / 6) := by
  have hI : D5TheoremG.Iset L = Ico (mu L) (mu L + ell L) := by
    unfold D5TheoremG.Iset lam0 ell; congr 1; omega
  have h := lemma_e19_stuck (lam := lam0 L) (m := n % 2 ^ lam0 L) (w := mu L) (ℓ := ell L) hℓ
    (by unfold lam0 ell; omega)
  convert h using 4
  unfold N1; rw [hI]

theorem exp_neg_nonpos_le_one {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 := by
  rw [Real.exp_le_one_iff]; linarith

/-- **The average of `J_w`** (proof of `thm:e19-within`): if `E w(S_N - Δ) ≥ m₀` for
`⌈ℓ/4⌉ ≤ N ≤ ℓ`, then `E_n[J_w(N₁, Δ)] ≥ m₀ - 2X - 4π²η³ - (m₀ + 2)β`, with
`X = e^{-2π²η²⌈ℓ/4⌉}` and `β = e^{-(⌈ℓ/4⌉-1)/6}`. -/
theorem avg_Jw_ge {L n : ℕ} {Δ : ℤ} {η m₀ : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 4)
    (h2μ : 2 * mu L ≤ L) (hℓ : 1 ≤ ell L) (hm0 : 0 ≤ m₀)
    (hm : ∀ N, (ell L + 3) / 4 ≤ N → N ≤ ell L → m₀ ≤ Ew N Δ) :
    m₀ - 2 * Real.exp (-(2 * π ^ 2 * η ^ 2 * (((ell L + 3) / 4 : ℕ) : ℝ))) - 4 * π ^ 2 * η ^ 3 -
        (m₀ + 2) * Real.exp (-((((ell L + 3) / 4 : ℕ) : ℝ) - 1) / 6) ≤
      ((2 : ℝ) ^ lam0 L)⁻¹ * ∑ V ∈ range (2 ^ lam0 L), Jw η (N1 L n V) Δ := by
  set M := (ell L + 3) / 4 with hM
  set X := Real.exp (-(2 * π ^ 2 * η ^ 2 * (M : ℝ)))
  set β := Real.exp (-(((M : ℕ) : ℝ) - 1) / 6)
  set c := 4 * π ^ 2 * η ^ 3
  have hc : 0 ≤ c := by positivity
  have hX1 : X ≤ 1 := exp_neg_nonpos_le_one (by positivity)
  have hX0 : 0 ≤ X := (Real.exp_pos _).le
  have hβ0 : 0 ≤ β := (Real.exp_pos _).le
  set F : ℕ → ℝ := fun N => Jw η (min N (ell L)) Δ with hF
  have hsum : ∑ V ∈ range (2 ^ lam0 L), Jw η (N1 L n V) Δ =
      ∑ V ∈ range (2 ^ lam0 L), F (N1 L n V) := by
    refine sum_congr rfl fun V _ => ?_
    simp only [hF, min_eq_left (N1_le_ell L n V h2μ)]
  have hgood : ∀ N, M ≤ N → m₀ - 2 * X - c ≤ F N := by
    intro N hN
    have hmin1 : M ≤ min N (ell L) := le_min hN (by omega)
    have h1 := lemma_e19_arc_w (min N (ell L)) Δ hη0 hη
    have h2 := hm _ hmin1 (min_le_right _ _)
    have h3 : Real.exp (-(2 * π ^ 2 * η ^ 2 * (min N (ell L) : ℕ))) ≤ X := by
      apply Real.exp_le_exp.2
      have : (M : ℝ) ≤ (min N (ell L) : ℕ) := by exact_mod_cast hmin1
      have : 0 ≤ 2 * π ^ 2 * η ^ 2 := by positivity
      nlinarith
    simp only [hF]; linarith
  have hbad : ∀ N, -(2 + c) ≤ F N := by
    intro N
    have h1 := lemma_e19_arc_w (min N (ell L)) Δ hη0 hη
    have h2 := Ew_nonneg (min N (ell L)) Δ
    have h3 := exp_neg_nonpos_le_one (x := 2 * π ^ 2 * η ^ 2 * ((min N (ell L) : ℕ) : ℝ))
      (by positivity)
    simp only [hF]; linarith
  have h := avg_ge (lam := lam0 L) (M := M) (N1 L n) F (a := m₀ - 2 * X - c) (k := 2 + c)
    (β := β) (by linarith) hgood hbad (card_bad_le L n h2μ hℓ)
  rw [hsum]
  have : (m₀ - 2 * X - c + (2 + c)) * β ≤ (m₀ + 2) * β := by nlinarith
  linarith

/-- **The average of `J`** (proof of `thm:e19-exact`): if `Pr(S_{N'} = Δ) ≥ 2m₁` for
`⌈ℓ/4⌉ ≤ N' ≤ ℓ + 1` with `N' ≡ Δ (mod 2)`, then
`E_n[J(N₁, Δ)] ≥ m₁ - X/2 - 4π²η³ - (m₁ + 1/2)β`. -/
theorem avg_Jx_ge {L n : ℕ} {Δ : ℤ} {η m₁ : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 4)
    (h2μ : 2 * mu L ≤ L) (hℓ : 1 ≤ ell L) (hm0 : 0 ≤ m₁)
    (hm : ∀ N, (ell L + 3) / 4 ≤ N → N ≤ ell L + 1 → Even ((N : ℤ) - Δ) → 2 * m₁ ≤ PS N Δ) :
    m₁ - Real.exp (-(2 * π ^ 2 * η ^ 2 * (((ell L + 3) / 4 : ℕ) : ℝ))) / 2 - 4 * π ^ 2 * η ^ 3 -
        (m₁ + 1 / 2) * Real.exp (-((((ell L + 3) / 4 : ℕ) : ℝ) - 1) / 6) ≤
      ((2 : ℝ) ^ lam0 L)⁻¹ * ∑ V ∈ range (2 ^ lam0 L), Jx η (N1 L n V) Δ := by
  set M := (ell L + 3) / 4 with hM
  set X := Real.exp (-(2 * π ^ 2 * η ^ 2 * (M : ℝ)))
  set β := Real.exp (-(((M : ℕ) : ℝ) - 1) / 6)
  set c := 4 * π ^ 2 * η ^ 3
  have hc : 0 ≤ c := by positivity
  have hX1 : X ≤ 1 := exp_neg_nonpos_le_one (by positivity)
  have hX0 : 0 ≤ X := (Real.exp_pos _).le
  have hβ0 : 0 ≤ β := (Real.exp_pos _).le
  set F : ℕ → ℝ := fun N => Jx η (min N (ell L)) Δ with hF
  have hsum : ∑ V ∈ range (2 ^ lam0 L), Jx η (N1 L n V) Δ =
      ∑ V ∈ range (2 ^ lam0 L), F (N1 L n V) := by
    refine sum_congr rfl fun V _ => ?_
    simp only [hF, min_eq_left (N1_le_ell L n V h2μ)]
  have hJ : ∀ N : ℕ, ∃ N', (N' = N ∨ N' = N + 1) ∧ Even ((N' : ℤ) - Δ) := by
    intro N
    rcases Int.even_or_odd ((N : ℤ) - Δ) with he | ho
    · exact ⟨N, Or.inl rfl, he⟩
    · refine ⟨N + 1, Or.inr rfl, ?_⟩
      push_cast; rw [show (N : ℤ) + 1 - Δ = (N - Δ) + 1 by ring]; exact ho.add_one
  have hgood : ∀ N, M ≤ N → m₁ - X / 2 - c ≤ F N := by
    intro N hN
    have hmin1 : M ≤ min N (ell L) := le_min hN (by omega)
    obtain ⟨N', hN', hpar⟩ := hJ (min N (ell L))
    have h1 := lemma_e19_arc_J_lower (min N (ell L)) N' Δ hη0 hη hN' hpar
    have h2 := hm N' (by rcases hN' with h | h <;> omega)
      (by rcases hN' with h | h <;> rw [h] <;> omega) hpar
    have h3 : Real.exp (-(2 * π ^ 2 * η ^ 2 * (min N (ell L) : ℕ))) ≤ X := by
      apply Real.exp_le_exp.2
      have : (M : ℝ) ≤ (min N (ell L) : ℕ) := by exact_mod_cast hmin1
      have : 0 ≤ 2 * π ^ 2 * η ^ 2 := by positivity
      nlinarith
    simp only [hF]; linarith
  have hbad : ∀ N, -(1 / 2 + c) ≤ F N := by
    intro N
    obtain ⟨N', hN', hpar⟩ := hJ (min N (ell L))
    have h1 := lemma_e19_arc_J_lower (min N (ell L)) N' Δ hη0 hη hN' hpar
    have h2 := PS_nonneg N' Δ
    have h3 := exp_neg_nonpos_le_one (x := 2 * π ^ 2 * η ^ 2 * ((min N (ell L) : ℕ) : ℝ))
      (by positivity)
    simp only [hF]; linarith
  have h := avg_ge (lam := lam0 L) (M := M) (N1 L n) F (a := m₁ - X / 2 - c) (k := 1 / 2 + c)
    (β := β) (by linarith) hgood hbad (card_bad_le L n h2μ hℓ)
  rw [hsum]
  have : (m₁ - X / 2 - c + (1 / 2 + c)) * β ≤ (m₁ + 1 / 2) * β := by nlinarith
  linarith

/-! ### The assembly for one `n`: Theorem G_Δ -/

/-- The reverse of `split_five`: the full integral is at least the integral over `[-η, η]` minus
`2E` minus `2Cη`. -/
theorem split_five_rev {f : ℝ → ℝ} (hfc : Continuous f) {η E C : ℝ} (hη0 : 0 < η)
    (hη : η ≤ 1 / 4) (hE0 : 0 ≤ E)
    (hmid : ∀ α, η ≤ |α| → |α| ≤ 1 / 2 - η → |f α| ≤ 2 * E)
    (hedge : ∀ α, 0 ≤ 1 / 2 - |α| → 1 / 2 - |α| ≤ η → |f α| ≤ C) :
    (∫ α in (-η)..η, f α) - 2 * E - 2 * C * η ≤ ∫ α in (-1 / 2 : ℝ)..(1 / 2), f α := by
  have i := fun a b => hfc.intervalIntegrable (μ := MeasureTheory.volume) a b
  have s1 := intervalIntegral.integral_add_adjacent_intervals (i (-1 / 2) (-1 / 2 + η))
    (i (-1 / 2 + η) (-η))
  have s2 := intervalIntegral.integral_add_adjacent_intervals (i (-1 / 2) (-η)) (i (-η) η)
  have s3 := intervalIntegral.integral_add_adjacent_intervals (i (-1 / 2) η) (i η (1 / 2 - η))
  have s4 := intervalIntegral.integral_add_adjacent_intervals (i (-1 / 2) (1 / 2 - η))
    (i (1 / 2 - η) (1 / 2))
  have e1 := neg_le_integral (f := f) (C := C)
    (by linarith : (-1 / 2 : ℝ) ≤ -1 / 2 + η) (fun α hα => by
      obtain ⟨ha, hb⟩ := hα
      exact hedge α (by rw [abs_of_neg (by linarith : α < 0)]; linarith)
        (by rw [abs_of_neg (by linarith : α < 0)]; linarith))
  have e2 := neg_le_integral (f := f) (C := C)
    (by linarith : (1 / 2 - η : ℝ) ≤ 1 / 2) (fun α hα => by
      obtain ⟨ha, hb⟩ := hα
      exact hedge α (by rw [abs_of_pos (by linarith : 0 < α)]; linarith)
        (by rw [abs_of_pos (by linarith : 0 < α)]; linarith))
  have m1 := neg_le_integral (f := f) (C := 2 * E)
    (by linarith : (-1 / 2 + η : ℝ) ≤ -η) (fun α hα => by
      obtain ⟨ha, hb⟩ := hα
      exact hmid α (by rw [abs_of_nonpos (by linarith : α ≤ 0)]; linarith)
        (by rw [abs_of_nonpos (by linarith : α ≤ 0)]; linarith))
  have m2 := neg_le_integral (f := f) (C := 2 * E)
    (by linarith : (η : ℝ) ≤ 1 / 2 - η) (fun α hα => by
      obtain ⟨ha, hb⟩ := hα
      exact hmid α (by rw [abs_of_nonneg (by linarith : 0 ≤ α)]; linarith)
        (by rw [abs_of_nonneg (by linarith : 0 ≤ α)]; linarith))
  have k1 : C * (-1 / 2 + η - -1 / 2) + C * (1 / 2 - (1 / 2 - η)) = 2 * C * η := by ring
  have k2 : 2 * E * (-η - (-1 / 2 + η)) + 2 * E * (1 / 2 - η - η) ≤ 2 * E := by nlinarith
  linarith

theorem abs_gIntD_le (n : ℕ) (Δ : ℤ) (α : ℝ) :
    |gIntD n Δ α| ≤ (1 + Real.cos (2 * π * α)) * ‖Sn n α‖ := by
  unfold gIntD
  rw [abs_mul, abs_of_nonneg (one_add_cos_nonneg α)]
  exact mul_le_mul_of_nonneg_left (re_ee_mul_le _ _) (one_add_cos_nonneg α)

/-- The quantities `A'`, `B'` of (F3). -/
noncomputable def Apr (L : ℕ) : ℝ :=
  4 * ((L : ℝ) ^ 3)⁻¹ + 12 * (Kpar 210 L : ℝ) ^ 2 * Zpar 210 L ^ (2 * Kpar 210 L) *
    (2 : ℝ) ^ (-(mu L : ℝ) / 4)

noncomputable def Bpr (C₂ : ℝ) (L : ℕ) : ℝ :=
  12 * (Kpar 210 L : ℝ) ^ 2 * Zpar 210 L ^ (2 * Kpar 210 L) * B1 C₂ L

/-- **The assembly for one `n`** (proof of `thm:e19-within`): under (F1)–(F4) at `L = L(n)`, a
lower bound `m₀` for the model `E w(S_N - Δ)` on `⌈ℓ/4⌉ ≤ N ≤ ℓ`, and the explicit smallness
conditions of the proof, `Σ_{p < n prime, |s(p) - s(n-p) - Δ| ≤ 1} log p ≥ 0.75 n m₀`. -/
theorem coreD {C₂ : ℝ} {n : ℕ} (Δ : ℤ)
    (hF1 : F1 210 n.size) (hF2 : F2 210 n.size) (hF3 : F3 C₂ 210 n.size) (hF4 : F4 C₂ 210 n.size)
    (hL200 : 200 ≤ n.size) (hη0 : 0 < eta 210 n.size) (hη : eta 210 n.size ≤ 1 / 4)
    (h2μ : 2 * mu n.size ≤ n.size) (hℓ : 1 ≤ ell n.size) {m₀ : ℝ} (hm0 : 0 ≤ m₀)
    (hm : ∀ N, (ell n.size + 3) / 4 ≤ N → N ≤ ell n.size → m₀ ≤ Ew N Δ)
    (hEψ : 2 * Real.exp (-(2 * π ^ 2 * eta 210 n.size ^ 2 * (((ell n.size + 3) / 4 : ℕ) : ℝ))) +
        8 * π ^ 2 * eta 210 n.size ^ 3 +
        (m₀ + 2) * Real.exp (-((((ell n.size + 3) / 4 : ℕ) : ℝ) - 1) / 6) +
        4 * eta 210 n.size * (8 * π * eta 210 n.size * mu n.size + Apr n.size) ≤ 0.05 * m₀)
    (hEB : 4 * eta 210 n.size * |Bpr C₂ n.size| ≤ 0.02 * m₀ * 2 ^ (n.size - 1))
    (hEM : 2 * KB / (n.size : ℝ) ^ 2 ≤ 0.02 * m₀)
    (hpp : 2 * Real.sqrt ((n : ℝ) - 1) * Real.log ((n : ℝ) - 1) ≤ 0.02 * m₀ * n) :
    0.75 * n * m₀ ≤ ∑ u ∈ range n with u.Prime ∧ |Dz n u - Δ| ≤ 1, Real.log u := by
  set L := n.size with hLdef
  set η := eta 210 L with hηdef
  set ψ₀ := ψ ((n : ℝ) - 1) with hψ₀
  have hψ0 : 0 ≤ ψ₀ := Chebyshev.psi_nonneg _
  have hpow : 2 ^ (L - 1) ≤ n := two_pow_pred_le_size (by omega)
  have hnlt : n < 2 ^ L := Nat.lt_size_self n
  have hpowr : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast hpow
  have h2L : (2 : ℝ) ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
  have hn900 : (900 : ℝ) ≤ n := by
    have : (900 : ℝ) ≤ 2 ^ (L - 1) :=
      calc (900 : ℝ) ≤ 2 ^ 10 := by norm_num
        _ ≤ 2 ^ (L - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hψlow : 0.899 * (n : ℝ) ≤ ψ₀ := by
    have := hF4.2.2 ((n : ℝ) - 1) (by linarith)
    linarith
  -- the five pieces
  set E := KB * n / (L : ℝ) ^ 2 with hE
  have hE0 : 0 ≤ E := by have := KB_pos; positivity
  have hmid : ∀ α, η ≤ |α| → |α| ≤ 1 / 2 - η → |gIntD n Δ α| ≤ 2 * E := by
    intro α h1 h2
    refine (abs_gIntD_le n Δ α).trans ?_
    exact mul_le_mul (one_add_cos_le_two α) (norm_Sn_middle hL200 h1 h2) (norm_nonneg _)
      (by norm_num)
  have hedge : ∀ α, 0 ≤ 1 / 2 - |α| → 1 / 2 - |α| ≤ η →
      |gIntD n Δ α| ≤ 2 * π ^ 2 * η ^ 2 * ψ₀ := by
    intro α h0 h1
    refine (abs_gIntD_le n Δ α).trans ?_
    have hc : 1 + Real.cos (2 * π * α) ≤ 2 * π ^ 2 * η ^ 2 := by
      refine one_add_cos_near_half.trans ?_
      have : (1 / 2 - |α|) ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ h0 h1 2
      nlinarith [Real.pi_pos]
    exact mul_le_mul hc (norm_Sn_le n α) (norm_nonneg _) (by positivity)
  have h5 := split_five_rev (continuous_gIntD n Δ) hη0 hη hE0 hmid hedge
  rw [WsumD_eq_integral] at h5
  -- near 0
  have hz := near_zero_D Δ hF1 hF2 hF3 hnlt.le hη0
  have havg := avg_Jw_ge (n := n) (Δ := Δ) hη0 hη h2μ hℓ hm0 hm
  -- prime powers
  have hWle := WsumD_le n Δ
  have hpt := Chebyshev.psi_sub_theta_le (x := (n : ℝ) - 1) (by linarith)
  -- arithmetic
  rw [← hψ₀] at hz hWle hpt
  set X := Real.exp (-(2 * π ^ 2 * η ^ 2 * (((ell L + 3) / 4 : ℕ) : ℝ)))
  set β := Real.exp (-((((ell L + 3) / 4 : ℕ) : ℝ) - 1) / 6)
  set avg := ((2 : ℝ) ^ lam0 L)⁻¹ * ∑ V ∈ range (2 ^ lam0 L), Jw η (N1 L n V) Δ
  have hA : Apr L = 4 * ((L : ℝ) ^ 3)⁻¹ + 12 * (Kpar 210 L : ℝ) ^ 2 *
      Zpar 210 L ^ (2 * Kpar 210 L) * (2 : ℝ) ^ (-(mu L : ℝ) / 4) := rfl
  have hB : Bpr C₂ L = 12 * (Kpar 210 L : ℝ) ^ 2 * Zpar 210 L ^ (2 * Kpar 210 L) * B1 C₂ L := rfl
  rw [← hA, ← hB] at hz
  -- `ψ₀ avg ≥ ψ₀ (m₀ - 2X - c - (m₀+2)β)`
  have k1 : ψ₀ * (m₀ - 2 * X - 4 * π ^ 2 * η ^ 3 - (m₀ + 2) * β) ≤ ψ₀ * avg :=
    mul_le_mul_of_nonneg_left havg hψ0
  have k2 : 4 * η * (8 * π * η * mu L * ψ₀ + (Apr L * ψ₀ + Bpr C₂ L)) ≤
      4 * η * (8 * π * η * mu L + Apr L) * ψ₀ + 4 * η * |Bpr C₂ L| := by
    have : Bpr C₂ L ≤ |Bpr C₂ L| := le_abs_self _
    have : 0 ≤ 4 * η := by positivity
    nlinarith
  have k3 : 2 * (2 * π ^ 2 * η ^ 2 * ψ₀) * η = 4 * π ^ 2 * η ^ 3 * ψ₀ := by ring
  have k4 : 2 * E ≤ 0.02 * m₀ * n := by
    have : 2 * E = 2 * KB / (L : ℝ) ^ 2 * n := by rw [hE]; ring
    rw [this]; exact mul_le_mul_of_nonneg_right hEM (Nat.cast_nonneg n)
  have k5 : 0.02 * m₀ * 2 ^ (L - 1) ≤ 0.02 * m₀ * n :=
    mul_le_mul_of_nonneg_left hpowr (by positivity)
  -- the coefficient of `ψ₀`
  set cψ := 2 * X + 8 * π ^ 2 * η ^ 3 + (m₀ + 2) * β + 4 * η * (8 * π * η * mu L + Apr L)
  have k6 : ψ₀ * (m₀ - 2 * X - 4 * π ^ 2 * η ^ 3 - (m₀ + 2) * β) -
      4 * η * (8 * π * η * mu L + Apr L) * ψ₀ - 4 * π ^ 2 * η ^ 3 * ψ₀ = ψ₀ * (m₀ - cψ) := by
    simp only [cψ]; ring
  have k7 : 0.95 * m₀ ≤ m₀ - cψ := by linarith
  have k8 : 0.899 * n * (0.95 * m₀) ≤ ψ₀ * (m₀ - cψ) :=
    mul_le_mul hψlow k7 (by positivity) hψ0
  nlinarith

/-! ### The assembly for one `n`: Theorem J_Δ -/

theorem norm_Sn_outer {n R : ℕ} (hL : 1200 ≤ n.size) (hR : 1 ≤ R) (hrun : NoRun n n.size R)
    (hRL : ((R : ℝ) + 5) * (770000 * Real.log n.size) ≤ n.size) (hη : eta 210 n.size ≤ 0.04)
    {α : ℝ} (h1 : eta 210 n.size ≤ |α|) (h2 : |α| ≤ 1 / 2) :
    ‖Sn n α‖ ≤ KB * n / (n.size : ℝ) ^ 2 := by
  rcases le_total |α| 0.46 with h | h
  · exact norm_Sn_middle (by omega) h1 (by linarith)
  · exact D5TheoremJ.norm_Sn_half hL hR hrun hRL h h2

/-- **The assembly for one `n`** (proof of `thm:e19-exact`): under (F1)–(F4) at `L = L(n)`, the
run hypothesis, a lower bound `2m₁` for `Pr(S_{N'} = Δ)` on `⌈ℓ/4⌉ ≤ N' ≤ ℓ + 1`,
`N' ≡ Δ (mod 2)`, and the explicit smallness conditions of the proof,
`Σ_{p < n prime, s(p) - s(n-p) = Δ} log p ≥ 0.75 n m₁`. -/
theorem coreJD {C₂ : ℝ} {n R : ℕ} (Δ : ℤ)
    (hF1 : F1 210 n.size) (hF2 : F2 210 n.size) (hF3 : F3 C₂ 210 n.size) (hF4 : F4 C₂ 210 n.size)
    (hL : 1200 ≤ n.size) (hR : 1 ≤ R) (hrun : NoRun n n.size R)
    (hRL : ((R : ℝ) + 5) * (770000 * Real.log n.size) ≤ n.size)
    (hη0 : 0 < eta 210 n.size) (hη : eta 210 n.size ≤ 0.04)
    (h2μ : 2 * mu n.size ≤ n.size) (hℓ : 1 ≤ ell n.size) {m₁ : ℝ} (hm0 : 0 ≤ m₁)
    (hm : ∀ N, (ell n.size + 3) / 4 ≤ N → N ≤ ell n.size + 1 → Even ((N : ℤ) - Δ) →
      2 * m₁ ≤ PS N Δ)
    (hEψ : Real.exp (-(2 * π ^ 2 * eta 210 n.size ^ 2 * (((ell n.size + 3) / 4 : ℕ) : ℝ))) / 2 +
        4 * π ^ 2 * eta 210 n.size ^ 3 +
        (m₁ + 1 / 2) * Real.exp (-((((ell n.size + 3) / 4 : ℕ) : ℝ) - 1) / 6) +
        2 * eta 210 n.size * (8 * π * eta 210 n.size * mu n.size + Apr n.size) ≤ 0.05 * m₁)
    (hEB : 2 * eta 210 n.size * |Bpr C₂ n.size| ≤ 0.02 * m₁ * 2 ^ (n.size - 1))
    (hEM : 2 * KB / (n.size : ℝ) ^ 2 ≤ 0.02 * m₁)
    (hpp : 2 * Real.sqrt ((n : ℝ) - 1) * Real.log ((n : ℝ) - 1) ≤ 0.02 * m₁ * n) :
    0.75 * n * m₁ ≤ ∑ u ∈ range n with u.Prime ∧ Dz n u = Δ, Real.log u := by
  set L := n.size with hLdef
  set η := eta 210 L with hηdef
  set ψ₀ := ψ ((n : ℝ) - 1) with hψ₀
  have hψ0 : 0 ≤ ψ₀ := Chebyshev.psi_nonneg _
  have hpow : 2 ^ (L - 1) ≤ n := two_pow_pred_le_size (by omega)
  have hnlt : n < 2 ^ L := Nat.lt_size_self n
  have hpowr : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast hpow
  have h2L : (2 : ℝ) ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
  have hn900 : (900 : ℝ) ≤ n := by
    have : (900 : ℝ) ≤ 2 ^ (L - 1) :=
      calc (900 : ℝ) ≤ 2 ^ 10 := by norm_num
        _ ≤ 2 ^ (L - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hψlow : 0.899 * (n : ℝ) ≤ ψ₀ := by
    have := hF4.2.2 ((n : ℝ) - 1) (by linarith)
    linarith
  -- the three pieces
  set E := KB * n / (L : ℝ) ^ 2 with hE
  have hE0 : 0 ≤ E := by have := KB_pos; positivity
  have hout : ∀ α, η ≤ |α| → |α| ≤ 1 / 2 → |(ee (-(α * Δ)) * Sn n α).re| ≤ E :=
    fun α h1 h2 => (re_ee_mul_le _ _).trans (norm_Sn_outer hL hR hrun hRL hη h1 h2)
  have i := fun a b => (continuous_reD n Δ).intervalIntegrable (μ := MeasureTheory.volume) a b
  have s1 := intervalIntegral.integral_add_adjacent_intervals (i (-1 / 2) (-η)) (i (-η) η)
  have s2 := intervalIntegral.integral_add_adjacent_intervals (i (-1 / 2) η) (i η (1 / 2))
  have o1 := neg_le_integral (f := fun α => (ee (-(α * Δ)) * Sn n α).re) (C := E)
    (by linarith : (-1 / 2 : ℝ) ≤ -η) (fun α hα => by
      obtain ⟨ha, hb⟩ := hα
      exact hout α (by rw [abs_of_neg (by linarith : α < 0)]; linarith)
        (by rw [abs_of_neg (by linarith : α < 0)]; linarith))
  have o2 := neg_le_integral (f := fun α => (ee (-(α * Δ)) * Sn n α).re) (C := E)
    (by linarith : (η : ℝ) ≤ 1 / 2) (fun α hα => by
      obtain ⟨ha, hb⟩ := hα
      exact hout α (by rw [abs_of_pos (by linarith : 0 < α)]; linarith)
        (by rw [abs_of_pos (by linarith : 0 < α)]; linarith))
  have hfull := JsumD_eq_integral n Δ
  -- near 0
  have hz := near_zero_JD Δ hF1 hF2 hF3 hnlt.le hη0
  have havg := avg_Jx_ge (n := n) (Δ := Δ) hη0 (by linarith) h2μ hℓ hm0 hm
  -- prime powers
  have hJle := JsumD_le n Δ
  have hpt := Chebyshev.psi_sub_theta_le (x := (n : ℝ) - 1) (by linarith)
  rw [← hψ₀] at hz hJle hpt
  set X := Real.exp (-(2 * π ^ 2 * η ^ 2 * (((ell L + 3) / 4 : ℕ) : ℝ)))
  set β := Real.exp (-((((ell L + 3) / 4 : ℕ) : ℝ) - 1) / 6)
  set avg := ((2 : ℝ) ^ lam0 L)⁻¹ * ∑ V ∈ range (2 ^ lam0 L), Jx η (N1 L n V) Δ
  have hA : Apr L = 4 * ((L : ℝ) ^ 3)⁻¹ + 12 * (Kpar 210 L : ℝ) ^ 2 *
      Zpar 210 L ^ (2 * Kpar 210 L) * (2 : ℝ) ^ (-(mu L : ℝ) / 4) := rfl
  have hB : Bpr C₂ L = 12 * (Kpar 210 L : ℝ) ^ 2 * Zpar 210 L ^ (2 * Kpar 210 L) * B1 C₂ L := rfl
  rw [← hA, ← hB] at hz
  have k1 : ψ₀ * (m₁ - X / 2 - 4 * π ^ 2 * η ^ 3 - (m₁ + 1 / 2) * β) ≤ ψ₀ * avg :=
    mul_le_mul_of_nonneg_left havg hψ0
  have k2 : 2 * η * (8 * π * η * mu L * ψ₀ + (Apr L * ψ₀ + Bpr C₂ L)) ≤
      2 * η * (8 * π * η * mu L + Apr L) * ψ₀ + 2 * η * |Bpr C₂ L| := by
    have : Bpr C₂ L ≤ |Bpr C₂ L| := le_abs_self _
    have : 0 ≤ 2 * η := by positivity
    nlinarith
  have k3 : E * (-η - -1 / 2) + E * (1 / 2 - η) ≤ 0.02 * m₁ * n := by
    have : E * (-η - -1 / 2) + E * (1 / 2 - η) ≤ 2 * E := by nlinarith
    have h2E : 2 * E = 2 * KB / (L : ℝ) ^ 2 * n := by rw [hE]; ring
    rw [h2E] at this
    exact this.trans (mul_le_mul_of_nonneg_right hEM (Nat.cast_nonneg n))
  have k5 : 0.02 * m₁ * 2 ^ (L - 1) ≤ 0.02 * m₁ * n :=
    mul_le_mul_of_nonneg_left hpowr (by positivity)
  set cψ := X / 2 + 4 * π ^ 2 * η ^ 3 + (m₁ + 1 / 2) * β + 2 * η * (8 * π * η * mu L + Apr L)
  have k6 : ψ₀ * (m₁ - X / 2 - 4 * π ^ 2 * η ^ 3 - (m₁ + 1 / 2) * β) -
      2 * η * (8 * π * η * mu L + Apr L) * ψ₀ = ψ₀ * (m₁ - cψ) := by
    simp only [cψ]; ring
  have k7 : 0.95 * m₁ ≤ m₁ - cψ := by linarith
  have k8 : 0.899 * n * (0.95 * m₁) ≤ ψ₀ * (m₁ - cψ) :=
    mul_le_mul hψlow k7 (by positivity) hψ0
  have hS : ∫ α in (-1 / 2 : ℝ)..(1 / 2), (ee (-(α * Δ)) * Sn n α).re =
      (∫ α in (-1 / 2 : ℝ)..(-η), (ee (-(α * Δ)) * Sn n α).re) +
      (∫ α in (-η)..η, (ee (-(α * Δ)) * Sn n α).re) +
      ∫ α in η..(1 / 2), (ee (-(α * Δ)) * Sn n α).re := by linarith
  rw [hfull] at hS
  have hnm : 0 ≤ (n : ℝ) * m₁ := by positivity
  linarith

/-! ### The size of the small-frequency error terms (from the proof of `D5SmallFreq.propF_at_L`) -/

set_option maxHeartbeats 4000000 in
open D5SmallFreq in
/-- `K² Z^{2K} L⁵ 2^{-μ/8} ≤ 1/L` for large `L` (copied from the proof of
`D5SmallFreq.propF_at_L`, where it is an internal step). -/
theorem Q_le {K₂ : ℝ} {L : ℕ} (hK2 : 0 < K₂)
    (ht2 : 2 ≤ Real.log L)
    (htA : 1 / (2 * π ^ 2 * K₂ ^ 2) ≤ Real.log L)
    (htC : (Cq K₂ + 1) / 0.08 ≤ Real.log L)
    (hL1 : 20 * Real.log L ^ 3 ≤ L)
    (hL2 : 16 * K₂ ^ 2 * Real.log L ≤ L)
    (hL3 : 6 * π * Real.log L ^ 3 ≤ L)
    (hLr : (1800 : ℝ) ≤ L) :
    (Kpar K₂ L : ℝ) ^ 2 * Zpar K₂ L ^ (2 * Kpar K₂ L) * (L : ℝ) ^ 5 *
      (2 : ℝ) ^ (-(mu L : ℝ) / 8) ≤ 1 / L := by
  set t := Real.log L with htdef
  set μ := D5TheoremG.mu L with hμdef
  set η := D5TheoremG.eta K₂ L with hηdef
  set K := D5TheoremG.Kpar K₂ L with hKdef
  set Z := D5TheoremG.Zpar K₂ L with hZdef
  set ℓ := D5TheoremG.ell L with hℓdef
  obtain ⟨hl2a, hl2b⟩ := log_two_bounds
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hL0 : (0 : ℝ) < L := by linarith
  have ht3 : (8 : ℝ) ≤ t ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) ht2 3; norm_num at this; linarith
  obtain ⟨hμ1, hμ2⟩ := mu_bounds ht1
  have hμ8 : (8 : ℝ) ≤ μ := by linarith
  have h4μ : 4 * μ ≤ L := by
    have : (4 * μ : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have hμ1' : 1 ≤ μ := by
    have : (1 : ℝ) ≤ μ := by linarith
    exact_mod_cast this
  have h2μ : 2 * μ < L := by omega
  -- `ℓ`
  have hℓR : (ℓ : ℝ) = L - 2 * μ := by
    rw [hℓdef, D5TheoremG.ell, Nat.cast_sub (by omega)]; push_cast; ring
  have hℓ1 : (L : ℝ) / 2 ≤ ℓ := by rw [hℓR]; linarith
  have hℓ2 : (ℓ : ℝ) ≤ L := by rw [hℓR]; have : (0 : ℝ) ≤ μ := Nat.cast_nonneg _; linarith
  have hℓpos : (0 : ℝ) < ℓ := by linarith
  have hℓnat : 1 ≤ ℓ := by
    have : (1 : ℝ) ≤ ℓ := by linarith
    exact_mod_cast this
  -- `η`
  have hη0 : 0 ≤ η := by rw [hηdef, D5TheoremG.eta]; positivity
  have hη2 : η ^ 2 = K₂ ^ 2 * (t / L) := by
    rw [hηdef, D5TheoremG.eta, mul_pow, Real.sq_sqrt (by positivity)]
  have hηq : η ≤ 1 / 4 := by
    have : η ^ 2 ≤ (1 / 4) ^ 2 := by
      rw [hη2, mul_div_assoc', div_le_iff₀ hL0]; nlinarith
    nlinarith
  have hηlow : 1 / (2 * π * Real.sqrt ℓ) ≤ η := by
    have ha0 : 0 ≤ 1 / (2 * π * Real.sqrt ℓ) := by positivity
    rw [← pow_le_pow_iff_left₀ ha0 hη0 (two_ne_zero), hη2, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt hℓpos.le, one_pow, div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ 2 * π ^ 2 * K₂ ^ 2 * t := by
      rw [div_le_iff₀ (by positivity)] at htA; linarith
    have : K₂ ^ 2 * (t / L) * (2 ^ 2 * π ^ 2 * ℓ) =
        2 * π ^ 2 * K₂ ^ 2 * t * (2 * (ℓ : ℝ) / L) := by
      field_simp
    rw [this]
    have h2 : (1 : ℝ) ≤ 2 * (ℓ : ℝ) / L := by rw [le_div_iff₀ hL0]; linarith
    nlinarith
  -- `K`
  obtain ⟨hK1, hK2'⟩ := Kpar_bounds (K₂ := K₂) ht0
  rw [← hKdef] at hK1 hK2'
  have hcK := cK_pos K₂
  have hKlow : cK K₂ * t ≤ K := by unfold cK; exact hK1
  have hKc : (K : ℝ) ≤ (cK K₂ + 1) * t := by
    have e : (cK K₂ + 1) * t = (4 * π ^ 2 * Real.exp 1 ^ 2 * K₂ ^ 2 + 3) * t + t := by
      unfold cK; ring
    linarith
  have h3t : 3 * t ≤ cK K₂ * t := mul_le_mul_of_nonneg_right hcK ht0
  have hK1R : (1 : ℝ) ≤ K := by linarith
  have hKnat : 1 ≤ K := by exact_mod_cast hK1R
  -- (M1)
  have hM1 : 4 * π ^ 2 * Real.exp 1 ^ 2 * (ℓ : ℕ) * η ^ 2 ≤ K ∧ 3 * t ≤ K := by
    constructor
    · have : (ℓ : ℝ) * η ^ 2 ≤ K₂ ^ 2 * t := by
        rw [hη2]
        calc (ℓ : ℝ) * (K₂ ^ 2 * (t / L)) ≤ L * (K₂ ^ 2 * (t / L)) := by gcongr
          _ = K₂ ^ 2 * t := by field_simp
      have he : 0 < Real.exp 1 := Real.exp_pos 1
      calc 4 * π ^ 2 * Real.exp 1 ^ 2 * (ℓ : ℝ) * η ^ 2 =
          4 * π ^ 2 * Real.exp 1 ^ 2 * ((ℓ : ℝ) * η ^ 2) := by ring
        _ ≤ 4 * π ^ 2 * Real.exp 1 ^ 2 * (K₂ ^ 2 * t) := by gcongr
        _ ≤ cK K₂ * t := by
            unfold cK
            have e : (4 * π ^ 2 * Real.exp 1 ^ 2 * K₂ ^ 2 + 3) * t =
                4 * π ^ 2 * Real.exp 1 ^ 2 * (K₂ ^ 2 * t) + 3 * t := by ring
            linarith
        _ ≤ K := hKlow
    · linarith
  -- `H`, `a*`
  obtain ⟨hH1, hH2, hH3⟩ := Hpar_bounds L
  rw [← hμdef] at hH1 hH2 hH3
  have hlogH : 1.38 ≤ Real.log (D5TheoremG.Hpar L) := by nlinarith
  have hast : 3 / 2 ≤ D5TheoremG.astar L := by
    unfold D5TheoremG.astar
    rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]; nlinarith
  have hastU : D5TheoremG.astar L ≤ 6 * t ^ 3 := by
    unfold D5TheoremG.astar
    have h1 : 2 / π ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith
    have h2 : 0 ≤ 1 + Real.log (D5TheoremG.Hpar L) := by linarith
    calc 2 / π * (1 + Real.log (D5TheoremG.Hpar L)) ≤ 1 * (1 + Real.log (D5TheoremG.Hpar L)) := by
          gcongr
      _ ≤ 6 * t ^ 3 := by nlinarith
  -- `Z`
  have hZdef' : Z = 4 * π * ℓ * η * D5TheoremG.astar L := rfl
  have hZ1 : 1 ≤ Z := by
    have hlη : 1 ≤ (6 * π * ℓ * η) ^ 2 := by
      have : (6 * π * ℓ * η) ^ 2 = 36 * π ^ 2 * ((ℓ : ℝ) ^ 2 * η ^ 2) := by ring
      rw [this, hη2]
      have h1 : 1 ≤ 2 * π ^ 2 * K₂ ^ 2 * t := by
        rw [div_le_iff₀ (by positivity)] at htA; linarith
      have h3 : (ℓ : ℝ) ^ 2 * (K₂ ^ 2 * (t / L)) ≥ L / 4 * (K₂ ^ 2 * t) := by
        have : (ℓ : ℝ) ^ 2 ≥ (L / 2) ^ 2 := by nlinarith
        calc (ℓ : ℝ) ^ 2 * (K₂ ^ 2 * (t / L)) ≥ (L / 2) ^ 2 * (K₂ ^ 2 * (t / L)) := by gcongr
          _ = L / 4 * (K₂ ^ 2 * t) := by field_simp; ring
      nlinarith
    have hpos : 0 ≤ 6 * π * ℓ * η := by positivity
    have h6 : 1 ≤ 6 * π * ℓ * η := by nlinarith
    rw [hZdef']
    calc (1 : ℝ) ≤ 6 * π * ℓ * η := h6
      _ = 4 * π * ℓ * η * (3 / 2) := by ring
      _ ≤ 4 * π * ℓ * η * D5TheoremG.astar L := by gcongr
  have hZU : Z ≤ (L : ℝ) ^ 2 := by
    rw [hZdef']
    calc 4 * π * ℓ * η * D5TheoremG.astar L ≤ 4 * π * L * (1 / 4) * (6 * t ^ 3) := by gcongr
      _ = 6 * π * t ^ 3 * L := by ring
      _ ≤ L * L := by gcongr
      _ = (L : ℝ) ^ 2 := by ring
  have hZ0 : 0 < Z := by linarith
  have hlogZ : Real.log Z ≤ 2 * t := by
    have := Real.log_le_log hZ0 hZU
    rwa [Real.log_pow] at this
  have hlogZ0 : 0 ≤ Real.log Z := Real.log_nonneg hZ1
  -- the key quantity `Q = K² Z^{2K} L⁵ 2^{-μ/8} ≤ 1/L`
  have hK0 : (0 : ℝ) < K := by linarith
  have hQ : (K : ℝ) ^ 2 * Z ^ (2 * K) * (L : ℝ) ^ 5 * (2 : ℝ) ^ (-(μ : ℝ) / 8) ≤ 1 / L := by
    have hKe : (K : ℝ) ^ 2 = Real.exp (2 * Real.log K) := by
      rw [show 2 * Real.log K = Real.log ((K : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring,
        Real.exp_log (by positivity)]
    have hZe : Z ^ (2 * K) = Real.exp (2 * K * Real.log Z) := by
      rw [show 2 * (K : ℝ) * Real.log Z = Real.log (Z ^ (2 * K)) by rw [Real.log_pow]; push_cast; ring,
        Real.exp_log (by positivity)]
    have hLe : (L : ℝ) ^ 5 = Real.exp (5 * t) := by
      rw [show 5 * t = Real.log ((L : ℝ) ^ 5) by rw [Real.log_pow]; push_cast; ring,
        Real.exp_log (by positivity)]
    have h2e : (2 : ℝ) ^ (-(μ : ℝ) / 8) = Real.exp (-((μ : ℝ) / 8 * Real.log 2)) := by
      rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
    rw [hKe, hZe, hLe, h2e, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    have hlogK : Real.log K ≤ K := by linarith [Real.log_le_sub_one_of_pos hK0]
    have hKZ : (K : ℝ) * Real.log Z ≤ (cK K₂ + 1) * t * (2 * t) :=
      mul_le_mul hKc hlogZ hlogZ0 (by positivity)
    have hμl : t ^ 3 / 8 * 0.69 ≤ (μ : ℝ) / 8 * Real.log 2 := by
      have := mul_le_mul hμ1 hl2a.le (by norm_num) (Nat.cast_nonneg _)
      linarith
    have htt : t ≤ t ^ 2 := by nlinarith
    have hC1 : (Cq K₂ + 1) ≤ 0.08 * t := by
      rw [div_le_iff₀ (by norm_num)] at htC; linarith
    have hS : 2 * Real.log K + 2 * K * Real.log Z + 5 * t + -((μ : ℝ) / 8 * Real.log 2) ≤ -t := by
      have h1 : (Cq K₂ + 1) * t ^ 2 ≤ 0.08 * t * t ^ 2 := by
        have : (0 : ℝ) ≤ t ^ 2 := by positivity
        nlinarith
      unfold Cq at h1
      nlinarith
    calc Real.exp (2 * Real.log K + 2 * K * Real.log Z + 5 * t + -((μ : ℝ) / 8 * Real.log 2))
        ≤ Real.exp (-t) := Real.exp_le_exp.2 hS
      _ = 1 / L := by rw [Real.exp_neg, htdef, Real.exp_log hL0, one_div]
  exact hQ

/-! ### The conditions "for large `L`" -/

theorem sqrt_eq_exp {x : ℝ} (hx : 0 < x) : Real.sqrt x = Real.exp (Real.log x / 2) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]; ring_nf

set_option maxHeartbeats 4000000 in
/-- The facts "for large `L`" used in both theorems, from five explicit conditions. Here
`t = ln L` and `ε = e^{-0.77 t} = L^{-0.77}`. -/
theorem large_facts {C₂ : ℝ} {L : ℕ}
    (ht1 : 1000 ≤ Real.log L) (htC : (D5SmallFreq.Cq 210 + 1) / 0.08 ≤ Real.log L)
    (h2 : 1e12 * Real.log L ^ 4 * Real.exp (-(0.23 * Real.log L)) ≤ 1)
    (h3 : 300 * (L : ℝ) * Real.exp (-(((L : ℝ) / 8 - 1) / 6)) ≤ 1)
    (h5 : 3600 * |C₂| + 706800 ≤ (L : ℝ)) :
    0 < eta 210 L ∧ eta 210 L ≤ 0.04 ∧ 4 * mu L ≤ L ∧ 1200 ≤ L ∧ 1 ≤ ell L ∧
    2 * Real.exp (-(2 * π ^ 2 * eta 210 L ^ 2 * (((ell L + 3) / 4 : ℕ) : ℝ))) +
        8 * π ^ 2 * eta 210 L ^ 3 +
        3 * Real.exp (-((((ell L + 3) / 4 : ℕ) : ℝ) - 1) / 6) +
        4 * eta 210 L * (8 * π * eta 210 L * mu L + Apr L) ≤
      0.05 * Real.exp (-(0.77 * Real.log L)) ∧
    4 * eta 210 L * |Bpr C₂ L| ≤ 0.02 * Real.exp (-(0.77 * Real.log L)) * 2 ^ (L - 1) ∧
    2 * KB / (L : ℝ) ^ 2 ≤ 0.02 * Real.exp (-(0.77 * Real.log L)) ∧
    (∀ N : ℕ, (ell L + 3) / 4 ≤ N →
       (L : ℝ) / 4.1 ≤ N - (Real.sqrt (L * Real.log L) / 4 + 1)) ∧
    (∀ N : ℕ, N ≤ ell L + 1 → 2 * (N : ℝ) + 2 ≤ 2 * L) ∧
    (∀ B : ℝ, 0 ≤ B → B ≤ Real.sqrt (L * Real.log L) / 4 + 1 →
       Real.exp (-(0.77 * Real.log L)) ≤ Real.exp (-(4.1 * B ^ 2 / L)) / (2 * Real.sqrt (2 * L))) ∧
    (L : ℝ)⁻¹ ≤ Real.exp (-(0.77 * Real.log L)) := by
  set t := Real.log L with htdef
  set ε := Real.exp (-(0.77 * t)) with hεdef
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  obtain ⟨hl2a, hl2b⟩ := D5SmallFreq.log_two_bounds
  have hC0 : 0 ≤ |C₂| := abs_nonneg _
  have hLr : (706800 : ℝ) ≤ L := by linarith
  have hL0 : (0 : ℝ) < L := by linarith
  have hLexp : (L : ℝ) = Real.exp t := (Real.exp_log hL0).symm
  have ht0 : 0 ≤ t := by linarith
  have ht1' : 1 ≤ t := by linarith
  -- `exp(-t) = 1/L`, `exp(-t) = exp(-0.23t) ε`
  have hexpt : Real.exp (-t) = (L : ℝ)⁻¹ := by rw [Real.exp_neg, ← hLexp]
  have hsplit : Real.exp (-t) = Real.exp (-(0.23 * t)) * ε := by
    rw [hεdef, ← Real.exp_add]; congr 1; ring
  have hδ : Real.exp (-(0.23 * t)) ≤ 1e-12 := by
    have : 1 ≤ t ^ 4 := one_le_pow₀ ht1'
    have h0 := Real.exp_pos (-(0.23 * t))
    nlinarith
  have hδ0 := Real.exp_pos (-(0.23 * t))
  have hε0 : 0 < ε := Real.exp_pos _
  have hLε : (L : ℝ)⁻¹ ≤ ε := by
    rw [← hexpt, hsplit]
    have : Real.exp (-(0.23 * t)) ≤ 1 := by linarith
    nlinarith
  -- `t^k ≤ 10⁻¹² L` for `k ≤ 4`... via `t⁴ e^{-t} ≤ 10⁻¹²`
  have ht4 : t ^ 4 * (L : ℝ)⁻¹ ≤ 1e-12 * ε := by
    rw [← hexpt, hsplit]
    have : t ^ 4 * Real.exp (-(0.23 * t)) ≤ 1e-12 := by nlinarith
    nlinarith [pow_nonneg ht0 4]
  have ht3L : t ^ 3 ≤ 1e-12 * L := by
    have h1 : t ^ 3 ≤ t ^ 4 := pow_le_pow_right₀ ht1' (by norm_num)
    have h2' : t ^ 4 * (L : ℝ)⁻¹ ≤ 1e-12 := by
      have : ε ≤ 1 := by rw [hεdef, Real.exp_le_one_iff]; linarith
      nlinarith
    rw [mul_inv_le_iff₀ hL0] at h2'
    linarith
  have htt3 : t ≤ t ^ 3 := by
    have := pow_le_pow_right₀ ht1' (by norm_num : 1 ≤ 3); simpa using this
  have htL : t ≤ 1e-12 * L := by linarith
  -- `μ`
  obtain ⟨hμ1, hμ2⟩ := D5SmallFreq.mu_bounds ht1'
  rw [← htdef] at hμ1 hμ2
  have h4μ : 4 * mu L ≤ L := by
    have : (4 * mu L : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have hμ1' : 1 ≤ mu L := by
    have : (1 : ℝ) ≤ mu L := by nlinarith
    exact_mod_cast this
  have hLnat : 1200 ≤ L := by exact_mod_cast (by linarith : (1200 : ℝ) ≤ L)
  -- `ℓ` and `M`
  have hℓR : (ell L : ℝ) = L - 2 * mu L := by
    unfold ell; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hℓ1 : 1 ≤ ell L := by unfold ell; omega
  set M := (ell L + 3) / 4 with hM
  have hMR : (ell L : ℝ) / 4 ≤ M := by
    have : ell L ≤ 4 * M := by omega
    have : (ell L : ℝ) ≤ 4 * M := by exact_mod_cast this
    linarith
  have hML : (L : ℝ) / 8 ≤ M := by
    have : (mu L : ℝ) ≤ L / 4 := by linarith
    linarith
  -- `η`
  have hη2 : eta 210 L ^ 2 = 210 ^ 2 * (t / L) := eta_sq L
  have hη0 : 0 < eta 210 L := by
    unfold eta; apply mul_pos (by norm_num); apply Real.sqrt_pos.2; positivity
  have htLq : t / L ≤ 1e-12 := by rw [div_le_iff₀ hL0]; linarith
  have hη04 : eta 210 L ≤ 0.04 := by
    have : eta 210 L ^ 2 ≤ 0.04 ^ 2 := by rw [hη2]; nlinarith
    nlinarith
  set η := eta 210 L with hηdef
  -- `Q`
  have hQ := Q_le (K₂ := 210) (L := L) (by norm_num) (by linarith)
    (by rw [div_le_iff₀ (by positivity)]; nlinarith) htC (by linarith) (by nlinarith)
    (by nlinarith) (by linarith)
  set K := Kpar 210 L
  set Z := Zpar 210 L
  have hKZ0 : 0 ≤ (K : ℝ) ^ 2 * Z ^ (2 * K) := by
    have : 0 ≤ Z ^ (2 * K) := by rw [pow_mul]; positivity
    positivity
  have hQ6 : (K : ℝ) ^ 2 * Z ^ (2 * K) * (2 : ℝ) ^ (-(mu L : ℝ) / 8) ≤ ((L : ℝ) ^ 6)⁻¹ := by
    have hL5 : (0 : ℝ) < (L : ℝ) ^ 5 := by positivity
    have : (K : ℝ) ^ 2 * Z ^ (2 * K) * (2 : ℝ) ^ (-(mu L : ℝ) / 8) =
        ((K : ℝ) ^ 2 * Z ^ (2 * K) * (L : ℝ) ^ 5 * (2 : ℝ) ^ (-(mu L : ℝ) / 8)) / (L : ℝ) ^ 5 := by
      field_simp
    rw [this, div_le_iff₀ hL5]
    calc _ ≤ 1 / (L : ℝ) := hQ
      _ = ((L : ℝ) ^ 6)⁻¹ * (L : ℝ) ^ 5 := by field_simp
  have h48 : (2 : ℝ) ^ (-(mu L : ℝ) / 4) ≤ (2 : ℝ) ^ (-(mu L : ℝ) / 8) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have : (0 : ℝ) ≤ mu L := Nat.cast_nonneg _; linarith)
  have hL3 : ((L : ℝ) ^ 3)⁻¹ ≤ 1e-6 * (L : ℝ)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have : (1e6 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
    calc (1 : ℝ) = 1e-6 * (L : ℝ)⁻¹ * (1e6 * L) := by
          rw [show (1e-6 : ℝ) * (L : ℝ)⁻¹ * (1e6 * L) = (1e-6 * 1e6) * ((L : ℝ)⁻¹ * L) by ring,
            inv_mul_cancel₀ hL0.ne']; norm_num
      _ ≤ 1e-6 * (L : ℝ)⁻¹ * ((L : ℝ) ^ 2 * L) := by gcongr
      _ = _ := by ring
  have hL6 : ((L : ℝ) ^ 6)⁻¹ ≤ ((L : ℝ) ^ 3)⁻¹ := by
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have hA : Apr L ≤ 16 * 1e-6 * (L : ℝ)⁻¹ := by
    unfold Apr
    have : (K : ℝ) ^ 2 * Z ^ (2 * K) * (2 : ℝ) ^ (-(mu L : ℝ) / 4) ≤ ((L : ℝ) ^ 6)⁻¹ :=
      le_trans (mul_le_mul_of_nonneg_left h48 hKZ0) hQ6
    nlinarith
  have hA0 : 0 ≤ Apr L := by
    unfold Apr
    have : 0 ≤ (2 : ℝ) ^ (-(mu L : ℝ) / 4) := by positivity
    have : 0 ≤ ((L : ℝ) ^ 3)⁻¹ := by positivity
    nlinarith
  refine ⟨hη0, hη04, h4μ, hLnat, hℓ1, ?_, ?_, ?_, ?_, ?_, ?_, hLε⟩
  · -- the `ψ`-coefficient errors
    have e1 : 2 * Real.exp (-(2 * π ^ 2 * η ^ 2 * (M : ℝ))) ≤ 0.01 * ε := by
      have : Real.exp (-(2 * π ^ 2 * η ^ 2 * (M : ℝ))) ≤ Real.exp (-t) := by
        apply Real.exp_le_exp.2
        rw [neg_le_neg_iff, hη2]
        have : t ≤ 2 * π ^ 2 * (210 ^ 2 * (t / L)) * (L / 8) := by
          have : 2 * π ^ 2 * (210 ^ 2 * (t / L)) * (L / 8) = (π ^ 2 * 11025) * t := by
            field_simp; ring
          rw [this]
          have hp : 1 ≤ π ^ 2 * 11025 := by nlinarith
          calc t = 1 * t := (one_mul t).symm
            _ ≤ _ := mul_le_mul_of_nonneg_right hp ht0
        calc t ≤ _ := this
          _ ≤ 2 * π ^ 2 * (210 ^ 2 * (t / L)) * M := by gcongr
      rw [hsplit] at this
      nlinarith
    have e2 : 8 * π ^ 2 * η ^ 3 ≤ 0.01 * ε := by
      have : η ^ 3 ≤ 0.04 * (210 ^ 2 * (t * (L : ℝ)⁻¹)) := by
        rw [show η ^ 3 = η * η ^ 2 by ring, hη2, ← div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hη04 (by positivity)
      have ht' : t * (L : ℝ)⁻¹ ≤ 1e-12 * ε := by
        have : t ≤ t ^ 4 := by nlinarith
        nlinarith [inv_pos.2 hL0]
      have : π ^ 2 ≤ 10 := by nlinarith
      nlinarith [pow_nonneg hη0.le 3]
    have e3 : 3 * Real.exp (-(((M : ℕ) : ℝ) - 1) / 6) ≤ 0.01 * ε := by
      have : Real.exp (-(((M : ℕ) : ℝ) - 1) / 6) ≤ Real.exp (-(((L : ℝ) / 8 - 1) / 6)) := by
        apply Real.exp_le_exp.2; rw [neg_div]; apply neg_le_neg; linarith
      have h3' : Real.exp (-(((L : ℝ) / 8 - 1) / 6)) ≤ (L : ℝ)⁻¹ / 300 := by
        have hpos : 0 ≤ (L : ℝ)⁻¹ / 300 := by positivity
        have : Real.exp (-(((L : ℝ) / 8 - 1) / 6)) =
            (300 * L * Real.exp (-(((L : ℝ) / 8 - 1) / 6))) * ((L : ℝ)⁻¹ / 300) := by
          field_simp
        rw [this]
        calc _ ≤ 1 * ((L : ℝ)⁻¹ / 300) := mul_le_mul_of_nonneg_right h3 hpos
          _ = _ := one_mul _
      linarith
    have e4 : 4 * η * (8 * π * η * mu L) ≤ 0.005 * ε := by
      have : 4 * η * (8 * π * η * mu L) = 32 * π * (210 ^ 2 * (t / L)) * mu L := by
        rw [← hη2]; ring
      rw [this]
      have h' : (t / L) * mu L ≤ 5 * (t ^ 4 * (L : ℝ)⁻¹) := by
        rw [div_eq_mul_inv]
        have : (0 : ℝ) ≤ t * (L : ℝ)⁻¹ := by positivity
        calc t * (L : ℝ)⁻¹ * mu L ≤ t * (L : ℝ)⁻¹ * (5 * t ^ 3) := by gcongr
          _ = _ := by ring
      have hpi' : 32 * π * 210 ^ 2 ≤ 32 * 3.15 * 44100 := by nlinarith
      calc 32 * π * (210 ^ 2 * (t / L)) * mu L = (32 * π * 210 ^ 2) * ((t / L) * mu L) := by ring
        _ ≤ (32 * 3.15 * 44100) * (5 * (t ^ 4 * (L : ℝ)⁻¹)) :=
            mul_le_mul hpi' h' (by positivity) (by norm_num)
        _ ≤ (32 * 3.15 * 44100) * (5 * (1e-12 * ε)) := by gcongr
        _ ≤ 0.005 * ε := by linarith
    have e5 : 4 * η * Apr L ≤ 0.005 * ε := by
      have : 4 * η * Apr L ≤ 0.16 * (16 * 1e-6 * (L : ℝ)⁻¹) := by
        apply mul_le_mul (by linarith) hA hA0 (by norm_num)
      linarith
    have : 4 * η * (8 * π * η * mu L + Apr L) = 4 * η * (8 * π * η * mu L) + 4 * η * Apr L := by
      ring
    linarith
  · -- `B'`
    have hB : |Bpr C₂ L| ≤ 72 * |C₂| * ((L : ℝ) ^ 2)⁻¹ * 2 ^ (L - 1) := by
      have h2L : (2 : ℝ) ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
      have : Bpr C₂ L = 36 * C₂ * ((K : ℝ) ^ 2 * Z ^ (2 * K) * (L : ℝ) ^ 4 *
          (2 : ℝ) ^ (-(mu L : ℝ) / 8)) * 2 ^ L := by
        unfold Bpr B1; ring
      set X := (K : ℝ) ^ 2 * Z ^ (2 * K) * (L : ℝ) ^ 4 * (2 : ℝ) ^ (-(mu L : ℝ) / 8) with hXdef
      have hX0 : 0 ≤ X := by
        rw [hXdef]
        have : 0 ≤ (2 : ℝ) ^ (-(mu L : ℝ) / 8) := by positivity
        have : 0 ≤ (L : ℝ) ^ 4 := by positivity
        have := mul_nonneg (mul_nonneg hKZ0 this) (by positivity : (0:ℝ) ≤ (2 : ℝ) ^ (-(mu L : ℝ) / 8))
        exact this
      have hq : X ≤ ((L : ℝ) ^ 2)⁻¹ := by
        have : X = ((K : ℝ) ^ 2 * Z ^ (2 * K) * (2 : ℝ) ^ (-(mu L : ℝ) / 8)) * (L : ℝ) ^ 4 := by
          rw [hXdef]; ring
        rw [this]
        calc _ ≤ ((L : ℝ) ^ 6)⁻¹ * (L : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hQ6 (by positivity)
          _ = ((L : ℝ) ^ 2)⁻¹ := by field_simp
      rw [this, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ L),
        abs_of_nonneg hX0, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 36), h2L]
      calc 36 * |C₂| * X * (2 * 2 ^ (L - 1)) = 72 * |C₂| * X * 2 ^ (L - 1) := by ring
        _ ≤ 72 * |C₂| * ((L : ℝ) ^ 2)⁻¹ * 2 ^ (L - 1) := by gcongr
    have hLL : 72 * |C₂| * ((L : ℝ) ^ 2)⁻¹ ≤ 0.02 * (L : ℝ)⁻¹ := by
      rw [show 72 * |C₂| * ((L : ℝ) ^ 2)⁻¹ = (72 * |C₂| * (L : ℝ)⁻¹) * (L : ℝ)⁻¹ by
        rw [sq, mul_inv]; ring]
      have hi0 : 0 < (L : ℝ)⁻¹ := inv_pos.2 hL0
      have : 72 * |C₂| * (L : ℝ)⁻¹ ≤ 0.02 := by rw [mul_inv_le_iff₀ hL0]; linarith
      exact mul_le_mul_of_nonneg_right this hi0.le
    have h2p : (0 : ℝ) ≤ 2 ^ (L - 1) := by positivity
    have : 4 * η * |Bpr C₂ L| ≤ 0.16 * (72 * |C₂| * ((L : ℝ) ^ 2)⁻¹ * 2 ^ (L - 1)) :=
      mul_le_mul (by linarith) hB (abs_nonneg _) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right hLL h2p, mul_le_mul_of_nonneg_right hLε h2p]
  · -- the middle range
    have hK := KB_lt
    have hK0 := KB_pos
    have : 2 * KB / (L : ℝ) ^ 2 ≤ 0.02 * (L : ℝ)⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      have : 0.02 * (L : ℝ)⁻¹ * (L : ℝ) ^ 2 = 0.02 * L := by field_simp
      rw [this]
      have : (KB : ℝ) < 7068 := hK
      linarith
    nlinarith
  · -- the binomial range
    intro N hN
    have hNR : (M : ℝ) ≤ N := by exact_mod_cast hN
    have hs : Real.sqrt (L * t) ≤ 0.004 * L := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have : (L : ℝ) / 4.1 ≤ (L - 2 * mu L) / 4 - (0.004 * L / 4 + 1) := by
      have h41 : (L : ℝ) / 4.1 = L * (10 / 41) := by norm_num; ring
      rw [h41]
      linarith [hμ2, ht3L, hLr]
    have : (L - 2 * mu L) / 4 ≤ (N : ℝ) := by rw [← hℓR]; linarith
    linarith
  · intro N hN
    have : (N : ℝ) ≤ ell L + 1 := by exact_mod_cast hN
    have : (1 : ℝ) ≤ mu L := by exact_mod_cast hμ1'
    linarith
  · -- the lower bound for the main term
    intro B hB0 hB
    have hs : Real.sqrt (L * t) / 4 ≤ L := by
      have : Real.sqrt (L * t) ≤ 0.004 * L := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith
      linarith
    have hsq : Real.sqrt (L * t) ^ 2 = L * t := Real.sq_sqrt (by positivity)
    have hB2 : 4.1 * B ^ 2 / L ≤ 0.25625 * t + 12.3 := by
      rw [div_le_iff₀ hL0]
      set s := Real.sqrt (L * t) / 4
      have hs2 : s ^ 2 = L * t / 16 := by simp only [s]; rw [div_pow, hsq]; ring
      have hs0 : 0 ≤ s := by positivity
      have : B ^ 2 ≤ (s + 1) ^ 2 := pow_le_pow_left₀ hB0 hB 2
      nlinarith
    have h2L : 0 < 2 * (L : ℝ) := by positivity
    rw [sqrt_eq_exp h2L, Real.log_mul (by norm_num) hL0.ne', ← htdef]
    rw [le_div_iff₀ (by positivity), hεdef]
    have h2e : (2 : ℝ) * Real.exp ((Real.log 2 + t) / 2) =
        Real.exp (Real.log 2 + (Real.log 2 + t) / 2) := by
      rw [Real.exp_add, Real.exp_log (by norm_num)]
    rw [h2e, ← Real.exp_add, Real.exp_le_exp]
    linarith

theorem tendsto_pow_mul_exp_neg_const (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun t : ℝ => t ^ k * Real.exp (-(a * t))) Filter.atTop (nhds 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (Filter.tendsto_id.const_mul_atTop ha)
  have h' := h.div_const (a ^ k)
  rw [zero_div] at h'
  refine h'.congr fun t => ?_
  simp only [Function.comp, id]
  rw [mul_pow]; field_simp

/-- The conditions "for large `L`" hold eventually. -/
theorem eventually_large (C₂ : ℝ) (L₁ : ℕ) : ∀ᶠ L : ℕ in Filter.atTop,
    L₁ ≤ L ∧ 1000 ≤ Real.log L ∧ (D5SmallFreq.Cq 210 + 1) / 0.08 ≤ Real.log L ∧
    1e12 * Real.log L ^ 4 * Real.exp (-(0.23 * Real.log L)) ≤ 1 ∧
    300 * (L : ℝ) * Real.exp (-(((L : ℝ) / 8 - 1) / 6)) ≤ 1 ∧
    3600 * |C₂| + 706800 ≤ (L : ℝ) ∧
    20000 * (L : ℝ) ^ 4 ≤ 2 ^ L := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have e2 : ∀ᶠ L : ℕ in Filter.atTop,
      1e12 * Real.log L ^ 4 * Real.exp (-(0.23 * Real.log L)) ≤ 1 := by
    have h := (tendsto_order.1 (tendsto_pow_mul_exp_neg_const 4 (by norm_num : (0 : ℝ) < 0.23))).2
      1e-12 (by norm_num)
    filter_upwards [hlog.eventually h] with L hL
    simp only [Function.comp] at hL
    linarith
  have e3 : ∀ᶠ L : ℕ in Filter.atTop, 300 * (L : ℝ) * Real.exp (-(((L : ℝ) / 8 - 1) / 6)) ≤ 1 := by
    have h := (tendsto_order.1 (tendsto_pow_mul_exp_neg_const 1 (by norm_num : (0 : ℝ) < 1 / 48))).2
      (1 / (300 * Real.exp (1 / 6))) (by positivity)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with L hL
    simp only [pow_one] at hL
    have he : Real.exp (-(((L : ℝ) / 8 - 1) / 6)) = Real.exp (1 / 6) * Real.exp (-(1 / 48 * L)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he]
    have hE := Real.exp_pos (1 / 6)
    rw [lt_div_iff₀ (by positivity)] at hL
    nlinarith
  have e4 : ∀ᶠ L : ℕ in Filter.atTop, 20000 * (L : ℝ) ^ 4 ≤ 2 ^ L := by
    have h := (tendsto_order.1 (tendsto_pow_const_div_const_pow_of_one_lt 4
      (by norm_num : (1 : ℝ) < 2))).2 (1 / 20000) (by norm_num)
    filter_upwards [h] with L hL
    rw [div_lt_iff₀ (by positivity)] at hL
    linarith
  have e5 : ∀ᶠ L : ℕ in Filter.atTop, 3600 * |C₂| + 706800 ≤ (L : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop ⌈3600 * |C₂| + 706800⌉₊] with L hL
    exact (Nat.le_ceil _).trans (by exact_mod_cast hL)
  filter_upwards [Filter.eventually_ge_atTop L₁, D5SmallFreq.ev_log_ge 1000,
    D5SmallFreq.ev_log_ge ((D5SmallFreq.Cq 210 + 1) / 0.08), e2, e3, e5, e4] with L a b c d e f g
  exact ⟨a, b, c, d, e, f, g⟩

/-- The prime powers are negligible once `10⁴ L⁴ ≤ n`. -/
theorem pp_bound2 {n : ℕ} (h900 : 900 ≤ n) (h4 : 10000 * (n.size : ℝ) ^ 4 ≤ n) :
    2 * Real.sqrt ((n : ℝ) - 1) * Real.log ((n : ℝ) - 1) ≤ 0.02 * ((n.size : ℝ))⁻¹ * n := by
  set L := n.size
  have hnr : (900 : ℝ) ≤ n := by exact_mod_cast h900
  have hnlt : (n : ℝ) < 2 ^ L := by exact_mod_cast Nat.lt_size_self n
  have hL1 : 1 ≤ L := Nat.size_pos.mpr (by omega)
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hlogx : Real.log ((n : ℝ) - 1) ≤ L := by
    have := Real.log_le_log (by linarith) (by linarith : (n : ℝ) - 1 ≤ 2 ^ L)
    rw [Real.log_pow] at this
    have := Real.log_two_lt_d9
    nlinarith
  have hlog0 : 0 ≤ Real.log ((n : ℝ) - 1) := Real.log_nonneg (by linarith)
  have hsx : Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt n := Real.sqrt_le_sqrt (by linarith)
  set a := Real.sqrt n with ha
  have ha2 : a ^ 2 = n := Real.sq_sqrt (by linarith)
  have ha0 : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hab : 100 * (L : ℝ) ^ 2 ≤ a := by
    have : (100 * (L : ℝ) ^ 2) ^ 2 ≤ a ^ 2 := by rw [ha2]; nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) ha0.le (by norm_num)).mp this
  have hL0 : (0 : ℝ) < L := by linarith
  calc 2 * Real.sqrt ((n : ℝ) - 1) * Real.log ((n : ℝ) - 1) ≤ 2 * a * L :=
        mul_le_mul (by linarith) hlogx hlog0 (by positivity)
    _ ≤ 0.02 * (L : ℝ)⁻¹ * n := by
        rw [← ha2]
        have : 0.02 * (L : ℝ)⁻¹ * a ^ 2 = (0.02 * a / L) * a := by field_simp
        rw [this]
        have h1 : 2 * (L : ℝ) ≤ 0.02 * a / L := by
          rw [le_div_iff₀ hL0]; nlinarith
        nlinarith
/-! ### Theorems G_Δ and J_Δ -/

/-- **Theorem G_Δ** (`thm:e19-within`), as printed, with `L = L(n) = Nat.size n`: there is `L₀`
such that for every `n` with `L ≥ L₀` and every integer `Δ` with `|Δ| ≤ ¼√(L ln L)`,
`Σ_{p < n prime, |s(p) - s(n-p) - Δ| ≤ 1} log p ≥ n/(2√L) · exp(-4.1(|Δ|+1)²/L)`; in particular
`n = p + m` with `p` prime, `m ≥ 1` and `s(p) - s(m) ∈ {Δ-1, Δ, Δ+1}`. -/
def TheoremGDelta : Prop :=
  ∃ L₀ : ℕ, ∀ n : ℕ, L₀ ≤ n.size → ∀ Δ : ℤ,
    |(Δ : ℝ)| ≤ Real.sqrt (n.size * Real.log n.size) / 4 →
    (n : ℝ) / (2 * Real.sqrt n.size) * Real.exp (-(4.1 * (|(Δ : ℝ)| + 1) ^ 2 / n.size)) ≤
        ∑ p ∈ (range n).filter (fun p => p.Prime ∧ |(s p : ℤ) - s (n - p) - Δ| ≤ 1),
          Real.log p ∧
      ∃ p m : ℕ, p.Prime ∧ 1 ≤ m ∧ p + m = n ∧
        ((s p : ℤ) - s m = Δ - 1 ∨ (s p : ℤ) - s m = Δ ∨ (s p : ℤ) - s m = Δ + 1)

/-- **Theorem J_Δ** (`thm:e19-exact`), as printed, with `L = Nat.size n`: there is `L₀` such
that for every `n` with `L ≥ L₀` whose runs all have length at most `L/(770000 ln L) - 5`, and
every integer `Δ` with `|Δ| ≤ ¼√(L ln L)`,
`Σ_{p < n prime, s(p) - s(n-p) = Δ} log p ≥ n/(4√L) · exp(-4.1Δ²/L)`. -/
def TheoremJDelta : Prop :=
  ∃ L₀ : ℕ, ∀ n : ℕ, L₀ ≤ n.size →
    D5TheoremJ.RunsAtMost n ((n.size : ℝ) / (770000 * Real.log n.size) - 5) → ∀ Δ : ℤ,
    |(Δ : ℝ)| ≤ Real.sqrt (n.size * Real.log n.size) / 4 →
    (n : ℝ) / (4 * Real.sqrt n.size) * Real.exp (-(4.1 * (Δ : ℝ) ^ 2 / n.size)) ≤
      ∑ p ∈ (range n).filter (fun p => p.Prime ∧ (s p : ℤ) - s (n - p) = Δ), Real.log p

theorem sqrt_two_mul (L : ℝ) (hL : 0 ≤ L) : Real.sqrt (2 * L) = Real.sqrt 2 * Real.sqrt L :=
  Real.sqrt_mul (by norm_num) L

theorem div41 (x : ℝ) : x / 4.1 = x * (10 / 41) := by norm_num; ring

set_option maxHeartbeats 1000000 in
/-- **Theorem G_Δ from Proposition F at `K₂ = 210`.** Paper: D5 §12, Theorem `thm:e19-within`
(label `thm:e19-within`), proof in `sec:e19-proofs`. Hypothesis: `PropFAt C₂ 210` (Proposition F,
any `C₂`); Proposition B enters through `UstarFinal.propB` (Theorem U*, proved). Covered: the
full printed statement, with the printed constant `1/2` and exponent `4.1(|Δ|+1)²/L`; `L₀` is not
explicit. -/
theorem theoremGDelta_of_PropFAt {C₂ : ℝ} (hF : PropFAt C₂ 210) : TheoremGDelta := by
  obtain ⟨L₁, hL₁⟩ := hF
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 (eventually_large C₂ L₁)
  refine ⟨L₀, fun n hn Δ hΔ => ?_⟩
  obtain ⟨h1, ht1, htC, h2, h3, h5, h4⟩ := hL₀ _ hn
  set L := n.size with hLdef
  obtain ⟨hF1, hF2, hF3, hF4⟩ := hL₁ L h1
  obtain ⟨hη0, hη04, h4μ, hL1200, hℓ, hEψ, hEB, hEM, hbin, h2N, hlow, hLε⟩ :=
    large_facts (C₂ := C₂) ht1 htC h2 h3 h5
  set ε := Real.exp (-(0.77 * Real.log L)) with hεdef
  have hLr : (706800 : ℝ) ≤ L := by linarith [abs_nonneg C₂]
  have hL0 : (0 : ℝ) < L := by linarith
  set B := |(Δ : ℝ)| + 1 with hBdef
  have hB1 : 1 ≤ B := by simp only [B]; linarith [abs_nonneg (Δ : ℝ)]
  set E := Real.exp (-(4.1 * B ^ 2 / L)) with hEdef
  have hE0 : 0 < E := Real.exp_pos _
  have hsq2L : 0 < Real.sqrt (2 * L) := Real.sqrt_pos.2 (by positivity)
  set m₀ := E / Real.sqrt (2 * L) with hm0def
  have hm0 : 0 ≤ m₀ := by positivity
  have hm1 : m₀ ≤ 1 := by
    rw [div_le_one hsq2L]
    have : E ≤ 1 := by
      rw [hEdef, Real.exp_le_one_iff]
      have : 0 ≤ 4.1 * B ^ 2 / L := by positivity
      linarith
    have : 1 ≤ Real.sqrt (2 * L) := by rw [Real.one_le_sqrt]; linarith
    linarith
  have hεm : ε ≤ m₀ := by
    have h := hlow B (by linarith) (by simp only [B]; linarith)
    have h' : E / (2 * Real.sqrt (2 * L)) ≤ m₀ := by
      rw [hm0def]; apply div_le_div_of_nonneg_left hE0.le hsq2L (by linarith)
    exact h.trans h'
  -- the model lower bound
  have hm : ∀ N, (ell L + 3) / 4 ≤ N → N ≤ ell L → m₀ ≤ Ew N Δ := by
    intro N hN hNℓ
    have hb := hbin N hN
    have hBs : B ≤ Real.sqrt (L * Real.log L) / 4 + 1 := by simp only [B]; linarith
    have hNB : (L : ℝ) / 4.1 ≤ N - B := by linarith
    have hL41 : 0 < (L : ℝ) / 4.1 := by positivity
    have hBN : B < N := by linarith
    have hN1 : 1 ≤ N := by
      have : (1 : ℝ) < N := by linarith
      exact_mod_cast this.le
    have hEw := Ew_ge (Δ := Δ) hN1 hBN
    have hs : 1 / Real.sqrt (2 * L) ≤ 1 / Real.sqrt (2 * N + 2) := by
      apply one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity))
      exact Real.sqrt_le_sqrt (h2N N (by omega))
    have he : E ≤ Real.exp (-B ^ 2 / (N - B)) := by
      rw [hEdef]; apply Real.exp_le_exp.2
      have hNB' : (L : ℝ) * (10 / 41) ≤ N - B := by rw [← div41]; exact hNB
      have hNBpos : 0 < (N : ℝ) - B := by linarith
      rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ hNBpos hL0,
        show (4.1 : ℝ) = 41 / 10 by norm_num]
      nlinarith [mul_le_mul_of_nonneg_left hNB' (sq_nonneg B)]
    calc m₀ = 1 / Real.sqrt (2 * L) * E := by rw [hm0def]; ring
      _ ≤ 1 / Real.sqrt (2 * N + 2) * Real.exp (-B ^ 2 / (N - B)) :=
          mul_le_mul hs he hE0.le (by positivity)
      _ ≤ Ew N Δ := hEw
  -- the smallness conditions
  set X := Real.exp (-(2 * π ^ 2 * eta 210 L ^ 2 * (((ell L + 3) / 4 : ℕ) : ℝ)))
  set β := Real.exp (-((((ell L + 3) / 4 : ℕ) : ℝ) - 1) / 6)
  have hβ0 : 0 ≤ β := (Real.exp_pos _).le
  have hEψ' : 2 * X + 8 * π ^ 2 * eta 210 L ^ 3 + (m₀ + 2) * β +
      4 * eta 210 L * (8 * π * eta 210 L * mu L + Apr L) ≤ 0.05 * m₀ := by
    have : (m₀ + 2) * β ≤ 3 * β := by nlinarith
    linarith
  have hEB' : 4 * eta 210 L * |Bpr C₂ L| ≤ 0.02 * m₀ * 2 ^ (L - 1) := by
    have : 0.02 * ε * 2 ^ (L - 1) ≤ 0.02 * m₀ * 2 ^ (L - 1) := by gcongr
    linarith
  have hEM' : 2 * KB / (L : ℝ) ^ 2 ≤ 0.02 * m₀ := by linarith
  have hpow : 2 ^ (L - 1) ≤ n := two_pow_pred_le_size (by omega)
  have hpowr : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast hpow
  have h2L : (2 : ℝ) ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
  have h900 : 900 ≤ n := by
    have : 2 ^ 10 ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hpp : 2 * Real.sqrt ((n : ℝ) - 1) * Real.log ((n : ℝ) - 1) ≤ 0.02 * m₀ * n := by
    have := pp_bound2 h900 (by linarith)
    have : 0.02 * (L : ℝ)⁻¹ * n ≤ 0.02 * m₀ * n := by gcongr; linarith
    linarith
  have h2μ : 2 * mu L ≤ L := by omega
  have hcore := coreD Δ hF1 hF2 hF3 hF4 (by omega) hη0 (by linarith) h2μ hℓ hm0 hm hEψ'
    hEB' hEM' hpp
  have hnpos : (0 : ℝ) < n := by have : (900 : ℝ) ≤ n := by exact_mod_cast h900
                                 linarith
  have hsum : (∑ u ∈ range n with u.Prime ∧ |Dz n u - Δ| ≤ 1, Real.log u) =
      ∑ p ∈ (range n).filter (fun p => p.Prime ∧ |(s p : ℤ) - s (n - p) - Δ| ≤ 1), Real.log p :=
    rfl
  refine ⟨?_, ?_⟩
  · rw [← hsum]
    refine le_trans ?_ hcore
    · -- `n/(2√L) E ≤ 0.75 n m₀`
      have hsL : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
      have hs2 : Real.sqrt 2 ≤ 1.5 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hs20 : 0 < Real.sqrt 2 := by positivity
      rw [hm0def, sqrt_two_mul L hL0.le]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : 0.75 * n * (E / (Real.sqrt 2 * Real.sqrt L)) * (2 * Real.sqrt L) =
          1.5 * n * E / Real.sqrt 2 := by field_simp; ring
      rw [this, le_div_iff₀ hs20]
      nlinarith [mul_pos hnpos hE0]
  · have hpos : 0 < ∑ u ∈ range n with u.Prime ∧ |Dz n u - Δ| ≤ 1, Real.log u := by
      refine lt_of_lt_of_le ?_ hcore
      have : 0 < m₀ := by positivity
      positivity
    obtain ⟨p, hp⟩ := Finset.nonempty_of_sum_ne_zero hpos.ne'
    simp only [mem_filter, mem_range] at hp
    refine ⟨p, n - p, hp.2.1, by omega, by omega, ?_⟩
    have := hp.2.2
    unfold Dz at this
    rw [abs_le] at this
    omega

set_option maxHeartbeats 1000000 in
/-- **Theorem J_Δ from Proposition F at `K₂ = 210`.** Paper: D5 §12, Theorem `thm:e19-exact`
(label `thm:e19-exact`), proof in `sec:e19-proofs`. Hypothesis: `PropFAt C₂ 210`; Propositions
B and B′ enter through `UstarFinal.propB`, `UstarFinal.propBp` (Theorem U*, proved). Covered:
the full printed statement, constant `1/4` and exponent `4.1Δ²/L`; `L₀` is not explicit. -/
theorem theoremJDelta_of_PropFAt {C₂ : ℝ} (hF : PropFAt C₂ 210) : TheoremJDelta := by
  obtain ⟨L₁, hL₁⟩ := hF
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 (eventually_large C₂ L₁)
  refine ⟨L₀, fun n hn hruns Δ hΔ => ?_⟩
  obtain ⟨h1, ht1, htC, h2, h3, h5, h4⟩ := hL₀ _ hn
  set L := n.size with hLdef
  obtain ⟨hF1, hF2, hF3, hF4⟩ := hL₁ L h1
  obtain ⟨hη0, hη04, h4μ, hL1200, hℓ, hEψ, hEB, hEM, hbin, h2N, hlow, hLε⟩ :=
    large_facts (C₂ := C₂) ht1 htC h2 h3 h5
  set ε := Real.exp (-(0.77 * Real.log L)) with hεdef
  have hLr : (706800 : ℝ) ≤ L := by linarith [abs_nonneg C₂]
  have hL0 : (0 : ℝ) < L := by linarith
  -- the run hypothesis
  set T : ℝ := (L : ℝ) / (770000 * Real.log L) - 5 with hT
  set R := ⌊T⌋₊ with hRdef
  have hrun : NoRun n L R := D5TheoremJ.noRun_of_runsAtMost hruns
  have hT1 : 1 ≤ T := D5TheoremJ.one_le_of_runsAtMost hruns (by omega)
  have hR : 1 ≤ R := Nat.one_le_floor_iff _ |>.mpr hT1
  have hlogL : 0 < Real.log L := by linarith
  have hRL : ((R : ℝ) + 5) * (770000 * Real.log L) ≤ L := by
    have hRT : (R : ℝ) ≤ T := Nat.floor_le (by linarith)
    have : (R : ℝ) + 5 ≤ (L : ℝ) / (770000 * Real.log L) := by linarith
    rwa [le_div_iff₀ (by positivity)] at this
  set B := |(Δ : ℝ)| with hBdef
  have hB0 : 0 ≤ B := abs_nonneg _
  have hBsq : B ^ 2 = (Δ : ℝ) ^ 2 := sq_abs _
  set E := Real.exp (-(4.1 * (Δ : ℝ) ^ 2 / L)) with hEdef
  have hE0 : 0 < E := Real.exp_pos _
  have hsq2L : 0 < Real.sqrt (2 * L) := Real.sqrt_pos.2 (by positivity)
  set m₁ := E / (2 * Real.sqrt (2 * L)) with hm1def
  have hm0 : 0 ≤ m₁ := by positivity
  have hm1 : m₁ ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : E ≤ 1 := by
      rw [hEdef, Real.exp_le_one_iff]; have : 0 ≤ 4.1 * (Δ : ℝ) ^ 2 / L := by positivity
      linarith
    have : 1 ≤ Real.sqrt (2 * L) := by rw [Real.one_le_sqrt]; linarith
    linarith
  have hεm : ε ≤ m₁ := by
    have := hlow B hB0 (by linarith)
    rwa [hBsq] at this
  have hm : ∀ N, (ell L + 3) / 4 ≤ N → N ≤ ell L + 1 → Even ((N : ℤ) - Δ) →
      2 * m₁ ≤ PS N Δ := by
    intro N hN hNℓ hpar
    have hb := hbin N hN
    have hNB : (L : ℝ) / 4.1 ≤ N - B := by linarith
    have hL41 : 0 < (L : ℝ) / 4.1 := by positivity
    have hBN : B < N := by linarith
    have hN1 : 1 ≤ N := by
      have : (0 : ℝ) < N := by linarith
      exact_mod_cast this
    have hPS := PS_ge (Δ := Δ) (B := B) hN1 le_rfl hBN hpar
    have hs : 1 / Real.sqrt (2 * L) ≤ 1 / Real.sqrt (2 * N + 2) := by
      apply one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity))
      exact Real.sqrt_le_sqrt (h2N N hNℓ)
    have he : E ≤ Real.exp (-B ^ 2 / (N - B)) := by
      rw [hEdef, ← hBsq]; apply Real.exp_le_exp.2
      have hNB' : (L : ℝ) * (10 / 41) ≤ N - B := by rw [← div41]; exact hNB
      have hNBpos : 0 < (N : ℝ) - B := by linarith
      rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ hNBpos hL0,
        show (4.1 : ℝ) = 41 / 10 by norm_num]
      nlinarith [mul_le_mul_of_nonneg_left hNB' (sq_nonneg B)]
    calc 2 * m₁ = 1 / Real.sqrt (2 * L) * E := by rw [hm1def]; field_simp
      _ ≤ 1 / Real.sqrt (2 * N + 2) * Real.exp (-B ^ 2 / (N - B)) :=
          mul_le_mul hs he hE0.le (by positivity)
      _ ≤ PS N Δ := hPS
  set X := Real.exp (-(2 * π ^ 2 * eta 210 L ^ 2 * (((ell L + 3) / 4 : ℕ) : ℝ)))
  set β := Real.exp (-((((ell L + 3) / 4 : ℕ) : ℝ) - 1) / 6)
  have hβ0 : 0 ≤ β := (Real.exp_pos _).le
  have hX0 : 0 ≤ X := (Real.exp_pos _).le
  have hη3 : 0 ≤ 4 * π ^ 2 * eta 210 L ^ 3 := by positivity
  have hAμ : 0 ≤ 2 * eta 210 L * (8 * π * eta 210 L * mu L + Apr L) := by
    have : 0 ≤ Apr L := by
      unfold Apr
      have : 0 ≤ Zpar 210 L ^ (2 * Kpar 210 L) := by rw [pow_mul]; positivity
      have : 0 ≤ (2 : ℝ) ^ (-(mu L : ℝ) / 4) := by positivity
      have : 0 ≤ ((L : ℝ) ^ 3)⁻¹ := by positivity
      positivity
    positivity
  have hEψ' : X / 2 + 4 * π ^ 2 * eta 210 L ^ 3 + (m₁ + 1 / 2) * β +
      2 * eta 210 L * (8 * π * eta 210 L * mu L + Apr L) ≤ 0.05 * m₁ := by
    have : (m₁ + 1 / 2) * β ≤ 3 * β := by nlinarith
    linarith
  have hEB' : 2 * eta 210 L * |Bpr C₂ L| ≤ 0.02 * m₁ * 2 ^ (L - 1) := by
    have : 0.02 * ε * 2 ^ (L - 1) ≤ 0.02 * m₁ * 2 ^ (L - 1) := by gcongr
    have : 0 ≤ 2 * eta 210 L * |Bpr C₂ L| := by positivity
    linarith
  have hEM' : 2 * KB / (L : ℝ) ^ 2 ≤ 0.02 * m₁ := by linarith
  have hpow : 2 ^ (L - 1) ≤ n := two_pow_pred_le_size (by omega)
  have hpowr : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast hpow
  have h2L : (2 : ℝ) ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
  have h900 : 900 ≤ n := by
    have : 2 ^ 10 ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hpp : 2 * Real.sqrt ((n : ℝ) - 1) * Real.log ((n : ℝ) - 1) ≤ 0.02 * m₁ * n := by
    have := pp_bound2 h900 (by linarith)
    have : 0.02 * (L : ℝ)⁻¹ * n ≤ 0.02 * m₁ * n := by gcongr; linarith
    linarith
  have h2μ : 2 * mu L ≤ L := by omega
  have hcore := coreJD Δ hF1 hF2 hF3 hF4 hL1200 hR hrun hRL hη0 hη04 h2μ hℓ hm0 hm hEψ'
    hEB' hEM' hpp
  have hnpos : (0 : ℝ) < n := by have : (900 : ℝ) ≤ n := by exact_mod_cast h900
                                 linarith
  have hsum : (∑ u ∈ range n with u.Prime ∧ Dz n u = Δ, Real.log u) =
      ∑ p ∈ (range n).filter (fun p => p.Prime ∧ (s p : ℤ) - s (n - p) = Δ), Real.log p := rfl
  rw [← hsum]
  refine le_trans ?_ hcore
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
  have hs2 : Real.sqrt 2 ≤ 1.5 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs20 : 0 < Real.sqrt 2 := by positivity
  rw [hm1def, sqrt_two_mul L hL0.le]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have : 0.75 * n * (E / (2 * (Real.sqrt 2 * Real.sqrt L))) * (4 * Real.sqrt L) =
      1.5 * n * E / Real.sqrt 2 := by field_simp; ring
  rw [this, le_div_iff₀ hs20]
  nlinarith [mul_pos hnpos hE0]
/-- **Theorem G_Δ** (D5 §12), from Proposition F as printed (`PropF C₂`); only `K₂ = 210` is
used. -/
theorem theoremGDelta {C₂ : ℝ} (hF : PropF C₂) : TheoremGDelta :=
  theoremGDelta_of_PropFAt (hF 210 (by norm_num))

/-- **Theorem J_Δ** (D5 §12), from Proposition F as printed (`PropF C₂`); only `K₂ = 210` is
used. -/
theorem theoremJDelta {C₂ : ℝ} (hF : PropF C₂) : TheoremJDelta :=
  theoremJDelta_of_PropFAt (hF 210 (by norm_num))

/-- **Theorem G_Δ end to end**: from Vinogradov's estimate as stated in `PublishedInputs`
(`VinogradovDavenport`, input P2) alone. Proposition F is `D5SmallFreq.propF_of_Vinogradov`
(the prime number theorem from Mathlib); Proposition B is `UstarFinal.propB` (Theorem U*,
proved). -/
theorem theoremGDelta_of_Vinogradov (h : PublishedInputs.VinogradovDavenport) : TheoremGDelta := by
  obtain ⟨C₂, -, -, hF⟩ := D5SmallFreq.propF_of_Vinogradov h
  exact theoremGDelta hF

/-- **Theorem J_Δ end to end**: from `VinogradovDavenport` alone (Propositions B, B′ from
Theorem U*, proved). -/
theorem theoremJDelta_of_Vinogradov (h : PublishedInputs.VinogradovDavenport) : TheoremJDelta := by
  obtain ⟨C₂, -, -, hF⟩ := D5SmallFreq.propF_of_Vinogradov h
  exact theoremJDelta hF

end DigitSums.D5Within

#print axioms DigitSums.D5Within.theoremGDelta_of_Vinogradov
#print axioms DigitSums.D5Within.theoremJDelta_of_Vinogradov
#print axioms DigitSums.D5Within.theoremGDelta
#print axioms DigitSums.D5Within.theoremJDelta
#print axioms DigitSums.D5Within.theoremGDelta_of_PropFAt
#print axioms DigitSums.D5Within.theoremJDelta_of_PropFAt
#print axioms DigitSums.D5Within.lemma_e19_arc_w
#print axioms DigitSums.D5Within.lemma_e19_arc_J_lower
#print axioms DigitSums.D5Within.coreD
#print axioms DigitSums.D5Within.coreJD
