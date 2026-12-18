import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.TernaryLarge
import DigitSums.H1.Q2Cutoff

/-!
# (Q2), step 5: the Fourier expansion in `u` and the summation by parts in `q` ((Q3))

Source: `/tmp/final/P1.tex` (final text of Paper 1), proof of (Q2) in `thm:quarter`,
ll. 2303–2312: "On writing `s = q/Q`, the two smooth inner sums with their cutoffs depend on `u`
and `s` … their product, including `Φ(s)/s`, is a smooth function `B(s,u)` supported on
`|u| ≪ X/K` and extended periodically in `u`. Its derivatives of orders `j` in `s` and `k` in `u`
are `≪_{j,k} (X²)^j K^k` … The Fourier coefficients in `u` therefore have `s` derivatives bounded
by `O_{j,k}((X/K) X^{2j}(1+|i|/K)^{-k})`. Truncate to `|i| ≤ K X²`. Summing `q` by parts in the
resulting phase `q(iT + hΔ)` leaves only (Q3)."

This file proves the two analytic ingredients and assembles them.

* `pCoeff F i = ∫_0^1 F(u) e(-iu) du`, the Fourier coefficient in `u` of a `1`-periodic `F`.
* `pCoeff_deriv`: `pCoeff F i = (2π i i)⁻¹ pCoeff F' i` (integration by parts; the boundary term
  vanishes by periodicity).
* `pCoeff_decay`: `‖pCoeff F i‖ ≤ B/(2π|i|)^k` when `‖F^{(k)}‖ ≤ B`. With `B = C K^k` this is the
  paper's `(1+|i|/K)^{-k}` decay.
* `pCoeff_expansion`: `F u = Σ_i pCoeff F i · e(iu)` for smooth `1`-periodic `F` (Mathlib's
  Fourier inversion, applicable because the coefficients are summable by `pCoeff_decay`).
* `pCoeff_tail`: `Σ_{|i| > I} ‖pCoeff F i‖ ≤ B/(2π² I)` when `‖F''‖ ≤ B`, the truncation
  `|i| ≤ K X²`.
* `q2_poisson`: the step itself. For a family of smooth weights `b i : ℝ → ℂ` supported in
  `[1/2, 3]` (the Fourier coefficients in `u` of `B(s, ·)`, as functions of `s = q/Q`) with
  `‖b i‖ ≤ β i` and `‖(b i)^{(k)}‖ ≤ γ i`, and a phase `q ↦ q θ_i` for each `i`:
  `‖Σ_q B(q/Q, u_q) e(q θ)‖ ≤ Σ_{|i| ≤ I} (main term, nonzero only when `‖iT + θ‖` is small)
    + (#q) Σ_{|i| > I} β i`,
  where the main term for `i` is `min (3Q β i) (γ i (3Q + k + 1) / (Q ‖θ_i‖ 4)^k)`: by
  `cutoff_sum_bound` (node 2) the `i`-th sum is negligible unless `Q ‖iT + hΔ‖ ≪ 1`, which with
  the paper's `X^4/Q` margin is the second condition of (Q3).

Rigor: proved in Lean (standard axioms).
-/

open Finset MeasureTheory
open scoped BigOperators Real ContDiff
noncomputable section
namespace DigitSums.H1

/-- The `i`-th Fourier coefficient in `u` of a `1`-periodic function: `∫_0^1 F(u) e(-iu) du`. -/
def pCoeff (F : ℝ → ℂ) (i : ℤ) : ℂ := ∫ u in (0 : ℝ)..1, F u * Spec.e (-((i : ℝ) * u))

namespace Q2PoissonAux

lemma e_eq_exp (α y : ℝ) :
    Spec.e (α * y) = Complex.exp ((2 * Real.pi * Complex.I * α) * y) := by
  unfold Spec.e
  congr 1
  push_cast
  ring

lemma hasDerivAt_eexp (c : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.exp (c * y)) (c * Complex.exp (c * x)) x := by
  have h1 : HasDerivAt (fun y : ℝ => c * (y : ℂ)) c x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
  simpa [mul_comm] using h1.cexp

lemma continuous_eexp (c : ℂ) : Continuous (fun y : ℝ => Complex.exp (c * y)) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

/-- The derivative of a `1`-periodic function is `1`-periodic. -/
lemma periodic_deriv (G : ℝ → ℂ) (h : Function.Periodic G 1) :
    Function.Periodic (deriv G) 1 := by
  intro x
  have he : (fun y : ℝ => G (y + 1)) = G := funext h
  calc deriv G (x + 1) = deriv (fun y : ℝ => G (y + 1)) x := (deriv_comp_add_const G 1 x).symm
    _ = deriv G x := by rw [he]

lemma periodic_iteratedDeriv (F : ℝ → ℂ) (h : Function.Periodic F 1) (j : ℕ) :
    Function.Periodic (iteratedDeriv j F) 1 := by
  induction j with
  | zero => simpa [iteratedDeriv_zero] using h
  | succ j ih => rw [iteratedDeriv_succ]; exact periodic_deriv _ ih

lemma contDiff_deriv (F : ℝ → ℂ) (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (deriv F) :=
  (contDiff_infty_iff_deriv.1 hF).2

/-- The trivial bound for a Fourier coefficient. -/
lemma pCoeff_norm_le (G : ℝ → ℂ) (B : ℝ) (hB : ∀ x, ‖G x‖ ≤ B) (i : ℤ) :
    ‖pCoeff G i‖ ≤ B := by
  have h : ‖pCoeff G i‖ ≤ B * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => ?_)
    rw [norm_mul, TernaryLargeAux.norm_e, mul_one]
    exact hB x
  simpa using h

end Q2PoissonAux

open Q2PoissonAux in
/-- **Integration by parts for the Fourier coefficients in `u`** (`/tmp/final/P1.tex` l. 2309).
For smooth `1`-periodic `F` and `i ≠ 0`, `pCoeff F i = (2π i i)⁻¹ · pCoeff (F') i`.

Rigor: proved in Lean (standard axioms). -/
theorem pCoeff_deriv (F : ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hper : Function.Periodic F 1)
    (i : ℤ) (hi : i ≠ 0) :
    pCoeff F i = 1 / (2 * Real.pi * Complex.I * i) * pCoeff (deriv F) i := by
  set c : ℂ := -(2 * Real.pi * Complex.I * (i : ℂ)) with hc
  have hπ : (Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast Real.pi_ne_zero
  have hic : (i : ℂ) ≠ 0 := Int.cast_ne_zero.2 hi
  have hc0 : c ≠ 0 := by
    rw [hc]
    simp only [neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hπ) Complex.I_ne_zero) hic
  -- the phase as a complex exponential
  have hphase : ∀ u : ℝ, Spec.e (-((i : ℝ) * u)) = Complex.exp (c * u) := by
    intro u
    have : (-((i : ℝ))) * u = -((i : ℝ) * u) := by ring
    rw [← this, e_eq_exp (-(i : ℝ)) u]
    congr 1
    rw [hc]
    push_cast
    ring
  -- derivative data
  have hdF : Differentiable ℝ F := hF.differentiable (by simp)
  have hu : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (deriv F x) x :=
    fun x _ => (hdF x).hasDerivAt
  have hv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ => Complex.exp (c * y) / c) (Complex.exp (c * x)) x := by
    intro x _
    have h := (hasDerivAt_eexp c x).div_const c
    have he : c * Complex.exp (c * x) / c = Complex.exp (c * x) := by field_simp
    rw [he] at h
    exact h
  have hcont : Continuous (deriv F) := (contDiff_deriv F hF).continuous
  have hu' : IntervalIntegrable (deriv F) volume 0 1 := hcont.intervalIntegrable _ _
  have hv' : IntervalIntegrable (fun y : ℝ => Complex.exp (c * y)) volume 0 1 :=
    (continuous_eexp c).intervalIntegrable _ _
  have key := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  -- the boundary term vanishes
  have hexpc : Complex.exp c = 1 := by
    have : c = (-i : ℤ) * (2 * Real.pi * Complex.I) := by rw [hc]; push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  have hF1 : F 1 = F 0 := by simpa using hper 0
  have hbd : F 1 * (Complex.exp (c * (1 : ℝ)) / c) - F 0 * (Complex.exp (c * (0 : ℝ)) / c) = 0 := by
    rw [hF1]
    norm_num [hexpc]
  -- rewrite both integrals
  have h1 : pCoeff F i = ∫ x in (0 : ℝ)..1, F x * Complex.exp (c * x) := by
    unfold pCoeff
    exact intervalIntegral.integral_congr (fun x _ => by rw [hphase x])
  have h2 : (∫ x in (0 : ℝ)..1, deriv F x * (Complex.exp (c * x) / c))
      = pCoeff (deriv F) i / c := by
    unfold pCoeff
    rw [← intervalIntegral.integral_div]
    exact intervalIntegral.integral_congr (fun x _ => by rw [hphase x, mul_div_assoc])
  rw [h1, key, hbd, h2, zero_sub]
  rw [hc]
  field_simp

open Q2PoissonAux in
/-- **Decay of the Fourier coefficients in `u`** (`/tmp/final/P1.tex` l. 2309: the coefficients
inherit `(1+|i|/K)^{-k}` from the `u`-derivative bound `K^k`).
For smooth `1`-periodic `F` with `‖F^{(k)}‖ ≤ B` and `i ≠ 0`:
`‖pCoeff F i‖ ≤ B/(2π|i|)^k`.

Rigor: proved in Lean (standard axioms). -/
theorem pCoeff_decay (k : ℕ) : ∀ (F : ℝ → ℂ), ContDiff ℝ ∞ F → Function.Periodic F 1 →
    ∀ B : ℝ, (∀ x, ‖iteratedDeriv k F x‖ ≤ B) → ∀ i : ℤ, i ≠ 0 →
    ‖pCoeff F i‖ ≤ B / (2 * Real.pi * |(i : ℝ)|) ^ k := by
  induction k with
  | zero =>
    intro F _ _ B hB i _
    simpa [iteratedDeriv_zero] using pCoeff_norm_le F B (fun x => by simpa using hB x) i
  | succ k ih =>
    intro F hF hper B hB i hi
    have hB' : ∀ x, ‖iteratedDeriv k (deriv F) x‖ ≤ B := by
      intro x; rw [← iteratedDeriv_succ']; exact hB x
    have hrec := ih (deriv F) (contDiff_deriv F hF) (periodic_deriv F hper) B hB' i hi
    rw [pCoeff_deriv F hF hper i hi, norm_mul]
    have hi0 : (0 : ℝ) < |(i : ℝ)| := by
      simp only [abs_pos, ne_eq, Int.cast_eq_zero]
      exact hi
    have hnorm : ‖1 / (2 * (Real.pi : ℂ) * Complex.I * (i : ℂ))‖
        = 1 / (2 * Real.pi * |(i : ℝ)|) := by
      simp [Complex.norm_I, abs_of_pos Real.pi_pos]
    rw [hnorm]
    have hpos : (0 : ℝ) < 2 * Real.pi * |(i : ℝ)| := by
      have := Real.pi_pos; positivity
    calc 1 / (2 * Real.pi * |(i : ℝ)|) * ‖pCoeff (deriv F) i‖
        ≤ 1 / (2 * Real.pi * |(i : ℝ)|) * (B / (2 * Real.pi * |(i : ℝ)|) ^ k) := by
          exact mul_le_mul_of_nonneg_left hrec (by positivity)
      _ = B / (2 * Real.pi * |(i : ℝ)|) ^ (k + 1) := by
          rw [pow_succ]; field_simp

namespace Q2PoissonAux

/-- An `ℝ`-linear map commutes with iterated derivatives of a smooth `ℂ`-valued function. -/
lemma iteratedDeriv_clm (L : ℂ →L[ℝ] ℝ) (k : ℕ) :
    ∀ (F : ℝ → ℂ), ContDiff ℝ ∞ F → ∀ x : ℝ,
      iteratedDeriv k (fun y => L (F y)) x = L (iteratedDeriv k F x) := by
  induction k with
  | zero => intro F _ x; simp [iteratedDeriv_zero]
  | succ k ih =>
    intro F hF x
    have hd : Differentiable ℝ F := hF.differentiable (by simp)
    have hderiv : (fun y => L (F y)) = (fun y => L (F y)) := rfl
    have hstep : deriv (fun y => L (F y)) = fun y => L (deriv F y) := by
      funext y
      exact (L.hasFDerivAt.comp_hasDerivAt y (hd y).hasDerivAt).deriv
    rw [iteratedDeriv_succ', hstep, ih (deriv F) (contDiff_deriv F hF) x,
      ← iteratedDeriv_succ']

lemma contDiff_clm (L : ℂ →L[ℝ] ℝ) (F : ℝ → ℂ) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun y => L (F y)) := L.contDiff.comp hF

end Q2PoissonAux

open Q2PoissonAux in
/-- **Decay of smooth complex sums by finite differencing**, the complex form of
`cutoff_sum_bound` (node 2, `/tmp/final/P1.tex` l. 2290). For `F : ℝ → ℂ` smooth, supported in
`[a, b]`, with `‖F^{(k)}‖ ≤ B`, `W > 0`, every `α` and every finset `S` containing the integers
`w` with `F(w/W) ≠ 0`:
`(4‖α‖)^k ‖Σ_{w∈S} F(w/W) e(αw)‖ ≤ 2 ((b-a) W + k + 1) B / W^k`.

Rigor: proved in Lean (standard axioms). -/
theorem cutoff_sum_bound_complex (F : ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (a b : ℝ) (hab : a ≤ b)
    (hsupp : ∀ y, F y ≠ 0 → a ≤ y ∧ y ≤ b) (k : ℕ) (B : ℝ)
    (hB : ∀ y, ‖iteratedDeriv k F y‖ ≤ B) (W : ℝ) (hW : 0 < W) (α : ℝ) (S : Finset ℤ)
    (hS : ∀ w : ℤ, F (w / W) ≠ 0 → w ∈ S) :
    (4 * Spec.dnint α) ^ k * ‖∑ w ∈ S, F ((w : ℝ) / W) * Spec.e (α * w)‖
      ≤ 2 * (((b - a) * W + k + 1) * (B / W ^ k)) := by
  -- the two real components
  have hre := cutoff_sum_bound (fun y => (F y).re) (contDiff_clm Complex.reCLM F hF) a b hab
    (fun y hy => hsupp y (fun h => hy (by simp [h]))) k B
    (fun y => by
      have h := iteratedDeriv_clm Complex.reCLM k F hF y
      simp only [Complex.reCLM_apply] at h
      rw [h]
      exact (Complex.abs_re_le_norm _).trans (hB y)) W hW α S
    (fun w hw => hS w (fun h => hw (by simp [h])))
  have him := cutoff_sum_bound (fun y => (F y).im) (contDiff_clm Complex.imCLM F hF) a b hab
    (fun y hy => hsupp y (fun h => hy (by simp [h]))) k B
    (fun y => by
      have h := iteratedDeriv_clm Complex.imCLM k F hF y
      simp only [Complex.imCLM_apply] at h
      rw [h]
      exact (Complex.abs_im_le_norm _).trans (hB y)) W hW α S
    (fun w hw => hS w (fun h => hw (by simp [h])))
  -- split the sum
  have hsplit : ∑ w ∈ S, F ((w : ℝ) / W) * Spec.e (α * w)
      = (∑ w ∈ S, (((F ((w : ℝ) / W)).re : ℝ) : ℂ) * Spec.e (α * w))
        + Complex.I * ∑ w ∈ S, (((F ((w : ℝ) / W)).im : ℝ) : ℂ) * Spec.e (α * w) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    have hri : (((F ((w : ℝ) / W)).re : ℝ) : ℂ)
        + Complex.I * (((F ((w : ℝ) / W)).im : ℝ) : ℂ) = F ((w : ℝ) / W) := by
      simpa [mul_comm] using Complex.re_add_im (F ((w : ℝ) / W))
    have hfin : (((F ((w : ℝ) / W)).re : ℝ) : ℂ) * Spec.e (α * w)
        + Complex.I * ((((F ((w : ℝ) / W)).im : ℝ) : ℂ) * Spec.e (α * w))
        = F ((w : ℝ) / W) * Spec.e (α * w) := by
      rw [← mul_assoc, ← add_mul, hri]
    exact hfin.symm
  have hfac : (0 : ℝ) ≤ (4 * Spec.dnint α) ^ k := by
    have : 0 ≤ 4 * Spec.dnint α := by
      have := abs_nonneg (α - round α); unfold Spec.dnint; positivity
    positivity
  calc (4 * Spec.dnint α) ^ k * ‖∑ w ∈ S, F ((w : ℝ) / W) * Spec.e (α * w)‖
      ≤ (4 * Spec.dnint α) ^ k *
          (‖∑ w ∈ S, (((F ((w : ℝ) / W)).re : ℝ) : ℂ) * Spec.e (α * w)‖
            + ‖∑ w ∈ S, (((F ((w : ℝ) / W)).im : ℝ) : ℂ) * Spec.e (α * w)‖) := by
        refine mul_le_mul_of_nonneg_left ?_ hfac
        rw [hsplit]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, one_mul]
    _ = (4 * Spec.dnint α) ^ k * ‖∑ w ∈ S, (((F ((w : ℝ) / W)).re : ℝ) : ℂ) * Spec.e (α * w)‖
          + (4 * Spec.dnint α) ^ k *
            ‖∑ w ∈ S, (((F ((w : ℝ) / W)).im : ℝ) : ℂ) * Spec.e (α * w)‖ := by ring
    _ ≤ ((b - a) * W + k + 1) * (B / W ^ k) + ((b - a) * W + k + 1) * (B / W ^ k) :=
        add_le_add hre him
    _ = 2 * (((b - a) * W + k + 1) * (B / W ^ k)) := by ring


open Q2PoissonAux in
/-- **(Q2), the Poisson step** (`/tmp/final/P1.tex` ll. 2303–2312).
Let `b i` be the Fourier coefficients in `u` of `B(s, u)`, as functions of `s = q/Q`: smooth,
supported in `[1/2, 3]` (the support of `Φ`), with `‖b i‖ ≤ β i` and `‖(b i)^{(k)}‖ ≤ γ i`,
`Σ_i β i < ∞`, and `B(q/Q, qT) = Σ_i b i (q/Q) e(i q T)` for every modulus `q` (hypothesis
`hexp`, discharged by `pCoeff_expansion`). Then for every phase `θ` (in the paper `θ = hΔ`),
every truncation level `I` (in the paper `K X²`) and every margin `ε₀ > 0` (in the paper
`X⁴/Q`):
`‖Σ_q B(q/Q, qT) e(qθ)‖ ≤ Σ_{|i| ≤ I} (if ‖iT + θ‖ ≤ ε₀ then #q · β i
    else 2(5Q/2 + k + 1) γ i/(4Qε₀)^k) + #q · Σ_{|i| > I} β i`.
So only the `i` with `|i| ≤ I` and `‖iT + θ‖ ≤ ε₀` — the pairs retained by (Q3) — carry a
non-negligible term: the others are cut by summation by parts in `q` (`cutoff_sum_bound`, node 2)
and by the truncation of the `u`-expansion.

Rigor: proved in Lean (standard axioms). -/
theorem q2_poisson (k : ℕ) (Q ε₀ : ℝ) (hQ : 1 ≤ Q) (hε : 0 < ε₀) (I : ℕ) (S : Finset ℤ)
    (b : ℤ → ℝ → ℂ) (β γ : ℤ → ℝ) (T θ : ℝ) (Bq : ℤ → ℂ)
    (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hsupp : ∀ i y, b i y ≠ 0 → 1 / 2 ≤ y ∧ y ≤ 3)
    (hβ : ∀ i y, ‖b i y‖ ≤ β i)
    (hγ : ∀ i y, ‖iteratedDeriv k (b i) y‖ ≤ γ i)
    (hSsupp : ∀ i q : ℤ, b i ((q : ℝ) / Q) ≠ 0 → q ∈ S)
    (hsummable : Summable β)
    (hexp : ∀ q : ℤ, HasSum
      (fun i : ℤ => b i ((q : ℝ) / Q) * Spec.e ((i : ℝ) * ((q : ℝ) * T))) (Bq q)) :
    ‖∑ q ∈ S, Bq q * Spec.e ((q : ℝ) * θ)‖
      ≤ (∑ i ∈ Finset.Icc (-(I : ℤ)) (I : ℤ),
            (if Spec.dnint ((i : ℝ) * T + θ) ≤ ε₀ then (S.card : ℝ) * β i
              else 2 * (5 / 2 * Q + k + 1) * γ i / (4 * Q * ε₀) ^ k))
        + (S.card : ℝ) * ∑' i : ℤ,
            (if i ∈ Finset.Icc (-(I : ℤ)) (I : ℤ) then 0 else β i) := by
  classical
  set Ic : Finset ℤ := Finset.Icc (-(I : ℤ)) (I : ℤ) with hIcdef
  have hQ0 : 0 < Q := by linarith
  have hβ0 : ∀ i, 0 ≤ β i := fun i => (norm_nonneg _).trans (hβ i 0)
  have hγ0 : ∀ i, 0 ≤ γ i := fun i => (norm_nonneg _).trans (hγ i 0)
  set g : ℤ → ℂ := fun i => ∑ q ∈ S, b i ((q : ℝ) / Q) * Spec.e (((i : ℝ) * T + θ) * q) with hgdef
  -- the expansion, with the two phases combined
  have hq : ∀ q : ℤ, HasSum (fun i : ℤ => b i ((q : ℝ) / Q) * Spec.e (((i : ℝ) * T + θ) * q))
      (Bq q * Spec.e ((q : ℝ) * θ)) := by
    intro q
    have e : ∀ i : ℤ, b i ((q : ℝ) / Q) * Spec.e ((i : ℝ) * ((q : ℝ) * T)) * Spec.e ((q : ℝ) * θ)
        = b i ((q : ℝ) / Q) * Spec.e (((i : ℝ) * T + θ) * q) := by
      intro i
      rw [mul_assoc, ← DivisorFourierAux.e_add]
      congr 2
      ring
    simpa only [e] using (hexp q).mul_right (Spec.e ((q : ℝ) * θ))
  have hsum_eq : ∑ q ∈ S, Bq q * Spec.e ((q : ℝ) * θ) = ∑' i : ℤ, g i := by
    rw [Finset.sum_congr rfl (fun q _ => ((hq q).tsum_eq).symm)]
    exact (Summable.tsum_finsetSum (fun q _ => (hq q).summable)).symm
  -- the trivial bound for each `i`
  have hgtriv : ∀ i, ‖g i‖ ≤ (S.card : ℝ) * β i := by
    intro i
    refine (norm_sum_le _ _).trans ?_
    calc ∑ q ∈ S, ‖b i ((q : ℝ) / Q) * Spec.e (((i : ℝ) * T + θ) * q)‖
        ≤ ∑ _q ∈ S, β i := by
          refine Finset.sum_le_sum (fun q _ => ?_)
          rw [norm_mul, TernaryLargeAux.norm_e, mul_one]
          exact hβ i _
      _ = (S.card : ℝ) * β i := by rw [Finset.sum_const, nsmul_eq_mul]
  -- the summation by parts in `q` for each `i` with `‖iT + θ‖ > ε₀`
  have hgdecay : ∀ i : ℤ, ε₀ < Spec.dnint ((i : ℝ) * T + θ) →
      ‖g i‖ ≤ 2 * (5 / 2 * Q + k + 1) * γ i / (4 * Q * ε₀) ^ k := by
    intro i hi
    have hc := cutoff_sum_bound_complex (b i) (hb i) (1 / 2) 3 (by norm_num)
      (hsupp i) k (γ i) (hγ i) Q hQ0 ((i : ℝ) * T + θ) S (fun w hw => hSsupp i w hw)
    have hpow : (4 * ε₀) ^ k ≤ (4 * Spec.dnint ((i : ℝ) * T + θ)) ^ k :=
      pow_le_pow_left₀ (by linarith) (by linarith) k
    have h1 : (4 * ε₀) ^ k * ‖g i‖ ≤ 2 * (5 / 2 * Q + k + 1) * (γ i / Q ^ k) := by
      calc (4 * ε₀) ^ k * ‖g i‖
          ≤ (4 * Spec.dnint ((i : ℝ) * T + θ)) ^ k * ‖g i‖ :=
            mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
        _ ≤ 2 * ((3 - 1 / 2) * Q + k + 1) * (γ i / Q ^ k) := by
            rw [hgdef]
            calc (4 * Spec.dnint ((i : ℝ) * T + θ)) ^ k *
                  ‖∑ q ∈ S, b i ((q : ℝ) / Q) * Spec.e (((i : ℝ) * T + θ) * q)‖
                ≤ 2 * (((3 - 1 / 2) * Q + k + 1) * (γ i / Q ^ k)) := hc
              _ = 2 * ((3 - 1 / 2) * Q + k + 1) * (γ i / Q ^ k) := by ring
        _ = 2 * (5 / 2 * Q + k + 1) * (γ i / Q ^ k) := by norm_num
    have hQk : (0 : ℝ) < Q ^ k := by positivity
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (4 * Q * ε₀) ^ k)]
    have he : (4 * Q * ε₀) ^ k = Q ^ k * (4 * ε₀) ^ k := by
      rw [← mul_pow]; congr 1; ring
    rw [he]
    calc ‖g i‖ * (Q ^ k * (4 * ε₀) ^ k) = Q ^ k * ((4 * ε₀) ^ k * ‖g i‖) := by ring
      _ ≤ Q ^ k * (2 * (5 / 2 * Q + k + 1) * (γ i / Q ^ k)) :=
          mul_le_mul_of_nonneg_left h1 hQk.le
      _ = 2 * (5 / 2 * Q + k + 1) * γ i := by field_simp
  -- the two majorants
  set tb : ℤ → ℝ := fun i => if i ∈ Ic then 0 else β i with htbdef
  set Gfin : ℤ → ℝ := fun i => if i ∈ Ic then
      (if Spec.dnint ((i : ℝ) * T + θ) ≤ ε₀ then (S.card : ℝ) * β i
        else 2 * (5 / 2 * Q + k + 1) * γ i / (4 * Q * ε₀) ^ k) else 0 with hGfindef
  set Gtail : ℤ → ℝ := fun i => (S.card : ℝ) * tb i with hGtaildef
  have hbound : ∀ i, ‖g i‖ ≤ Gfin i + Gtail i := by
    intro i
    by_cases hi : i ∈ Ic
    · have h0 : Gtail i = 0 := by simp [hGtaildef, htbdef, hi]
      rw [h0, add_zero]
      by_cases hs : Spec.dnint ((i : ℝ) * T + θ) ≤ ε₀
      · have : Gfin i = (S.card : ℝ) * β i := by simp [hGfindef, hi, hs]
        rw [this]; exact hgtriv i
      · have : Gfin i = 2 * (5 / 2 * Q + k + 1) * γ i / (4 * Q * ε₀) ^ k := by
          simp [hGfindef, hi, hs]
        rw [this]; exact hgdecay i (lt_of_not_ge hs)
    · have h0 : Gfin i = 0 := by simp [hGfindef, hi]
      have h1 : Gtail i = (S.card : ℝ) * β i := by simp [hGtaildef, htbdef, hi]
      rw [h0, h1, zero_add]; exact hgtriv i
  have hsumGfin : Summable Gfin :=
    summable_of_ne_finset_zero (s := Ic) (fun i hi => by simp [hGfindef, hi])
  have htbsum : Summable tb := by
    refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hsummable
    · simp only [htbdef]; split_ifs; exacts [le_rfl, hβ0 i]
    · simp only [htbdef]; split_ifs; exacts [hβ0 i, le_rfl]
  have hsumGtail : Summable Gtail := htbsum.mul_left _
  have hsumG : Summable (fun i => Gfin i + Gtail i) := hsumGfin.add hsumGtail
  have hsumnorm : Summable (fun i => ‖g i‖) :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) hbound hsumG
  rw [hsum_eq]
  calc ‖∑' i : ℤ, g i‖ ≤ ∑' i : ℤ, ‖g i‖ := norm_tsum_le_tsum_norm hsumnorm
    _ ≤ ∑' i : ℤ, (Gfin i + Gtail i) := hsumnorm.tsum_le_tsum hbound hsumG
    _ = (∑' i : ℤ, Gfin i) + ∑' i : ℤ, Gtail i := hsumGfin.tsum_add hsumGtail
    _ = (∑ i ∈ Ic, (if Spec.dnint ((i : ℝ) * T + θ) ≤ ε₀ then (S.card : ℝ) * β i
            else 2 * (5 / 2 * Q + k + 1) * γ i / (4 * Q * ε₀) ^ k))
          + (S.card : ℝ) * ∑' i : ℤ, tb i := by
        rw [tsum_eq_sum (s := Ic) (fun i hi => by simp [hGfindef, hi]), hGtaildef, tsum_mul_left]
        congr 1
        exact Finset.sum_congr rfl (fun i hi => by simp [hGfindef, hi])


section Expansion

local instance factZeroLtOne : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

namespace Q2PoissonAux

/-- A continuous `1`-periodic function is bounded. -/
lemma periodic_bounded (G : ℝ → ℂ) (hc : Continuous G) (h : Function.Periodic G 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖G x‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := h.exists_mem_Ico₀ one_pos x
  rw [hxy]
  exact le_trans (hB y (Set.mem_Icc.2 ⟨hy.1, hy.2.le⟩)) (le_max_left _ _)

/-- The Fourier coefficients of a smooth `1`-periodic function are absolutely summable
(by the `k = 2` case of `pCoeff_decay`). -/
lemma pCoeff_summable (F : ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hper : Function.Periodic F 1) :
    Summable (fun i : ℤ => ‖pCoeff F i‖) := by
  classical
  obtain ⟨B, hB0, hB⟩ := periodic_bounded (iteratedDeriv 2 F)
    (hF.continuous_iteratedDeriv 2 (by simp)) (periodic_iteratedDeriv F hper 2)
  set h : ℤ → ℝ := fun i => B / (2 * Real.pi * |(i : ℝ)|) ^ 2 with hhdef
  have hsum_h : Summable h := by
    have hs := (Real.summable_one_div_int_pow (p := 2)).2 (by norm_num)
    have he : h = fun i : ℤ => (B / (2 * Real.pi) ^ 2) * (1 / (i : ℝ) ^ 2) := by
      funext i
      rw [hhdef]
      simp only [mul_pow, sq_abs]
      field_simp
    rw [he]
    exact hs.mul_left _
  have hfin : Summable (fun i : ℤ => if i = 0 then ‖pCoeff F 0‖ else 0) :=
    summable_of_ne_finset_zero (s := {0}) (fun i hi => by
      have : i ≠ 0 := by simpa using hi
      simp [this])
  refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_) (hsum_h.add hfin)
  by_cases hi : i = 0
  · subst hi
    have : h 0 = 0 := by simp [hhdef]
    rw [this]
    simp
  · have hd := pCoeff_decay 2 F hF hper B hB i hi
    have h0 : (if i = 0 then ‖pCoeff F 0‖ else 0) = 0 := by simp [hi]
    rw [h0, add_zero]
    exact hd

set_option maxHeartbeats 1000000 in
/-- The Fourier coefficients of the lift to `AddCircle 1` are the coefficients `pCoeff`. -/
lemma fourierCoeff_lift (F : ℝ → ℂ) (hper : Function.Periodic F 1) (i : ℤ) :
    fourierCoeff (hper.lift) i = pCoeff F i := by
  rw [fourierCoeff_eq_intervalIntegral _ i 0]
  simp only [zero_add, one_div, inv_one, one_smul]
  unfold pCoeff
  refine intervalIntegral.integral_congr (fun x _ => ?_)
  rw [Function.Periodic.lift_coe, fourier_coe_apply, smul_eq_mul, mul_comm]
  congr 1
  unfold Spec.e
  push_cast
  ring

end Q2PoissonAux

open Q2PoissonAux in
/-- **The Fourier expansion in `u`** (`/tmp/final/P1.tex` l. 2309).
A smooth `1`-periodic function is the sum of its Fourier series:
`F x = Σ_{i ∈ ℤ} pCoeff F i · e(i x)`.

Rigor: proved in Lean (standard axioms). -/
theorem pCoeff_expansion (F : ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hper : Function.Periodic F 1)
    (x : ℝ) : HasSum (fun i : ℤ => pCoeff F i * Spec.e ((i : ℝ) * x)) (F x) := by
  have hcont : Continuous (hper.lift : AddCircle (1 : ℝ) → ℂ) :=
    continuous_coinduced_dom.mpr hF.continuous
  set f : C(AddCircle (1 : ℝ), ℂ) := ⟨hper.lift, hcont⟩ with hfdef
  have hcoeff : ∀ i : ℤ, fourierCoeff (f : AddCircle (1 : ℝ) → ℂ) i = pCoeff F i := by
    intro i
    simpa [hfdef] using fourierCoeff_lift F hper i
  have hsum : Summable (fourierCoeff (f : AddCircle (1 : ℝ) → ℂ)) := by
    refine Summable.of_norm ?_
    have := pCoeff_summable F hF hper
    simpa only [hcoeff] using this
  have hpt := has_pointwise_sum_fourier_series_of_summable (f := f) hsum (x : AddCircle (1 : ℝ))
  have hfx : f (x : AddCircle (1 : ℝ)) = F x := by simp [hfdef]
  rw [hfx] at hpt
  refine hpt.congr_fun (fun i => ?_)
  rw [hcoeff i, smul_eq_mul, fourier_coe_apply]
  congr 1
  unfold Spec.e
  push_cast
  ring

end Expansion


namespace Q2PoissonAux

lemma continuous_e : Continuous Spec.e := by
  unfold Spec.e
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

/-- One differentiation under the integral sign: if `∂_s B` exists everywhere and is uniformly
bounded, the Fourier coefficient in `u` is differentiable in `s` with the expected derivative. -/
lemma hasDerivAt_pCoeff (B B' : ℝ → ℝ → ℂ) (G : ℝ)
    (hB : Continuous (fun p : ℝ × ℝ => B p.1 p.2))
    (hB' : Continuous (fun p : ℝ × ℝ => B' p.1 p.2))
    (hder : ∀ s u, HasDerivAt (fun σ => B σ u) (B' s u) s)
    (hbd : ∀ s u, ‖B' s u‖ ≤ G) (i : ℤ) (s : ℝ) :
    HasDerivAt (fun σ => pCoeff (B σ) i) (pCoeff (B' s) i) s := by
  have hcont : ∀ (C : ℝ → ℝ → ℂ), Continuous (fun p : ℝ × ℝ => C p.1 p.2) → ∀ x : ℝ,
      Continuous (fun u : ℝ => C x u * Spec.e (-((i : ℝ) * u))) := by
    intro C hC x
    exact ((hC.comp (continuous_const.prodMk continuous_id)).mul
      (continuous_e.comp (continuous_const.mul continuous_id).neg))
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun σ u => B σ u * Spec.e (-((i : ℝ) * u)))
    (F' := fun σ u => B' σ u * Spec.e (-((i : ℝ) * u)))
    (x₀ := s) (s := Set.univ) (a := 0) (b := 1) (bound := fun _ => G) (μ := MeasureTheory.volume)
    Filter.univ_mem
    (Filter.Eventually.of_forall (fun x => ((hcont B hB x).aestronglyMeasurable)))
    (((hcont B hB s).intervalIntegrable 0 1))
    ((hcont B' hB' s).aestronglyMeasurable)
    (MeasureTheory.ae_of_all _ (fun u _ x _ => by
      rw [norm_mul, TernaryLargeAux.norm_e, mul_one]; exact hbd x u))
    (intervalIntegrable_const)
    (MeasureTheory.ae_of_all _ (fun u _ x _ => (hder x u).mul_const _))
  exact key.2

/-- Commuting `k` derivatives in `s` with the Fourier coefficient in `u`. -/
lemma iteratedDeriv_pCoeff (i : ℤ) (k : ℕ) :
    ∀ (Bs : ℕ → ℝ → ℝ → ℂ) (G : ℕ → ℝ), (∀ j, Continuous (fun p : ℝ × ℝ => Bs j p.1 p.2)) →
      (∀ j s u, HasDerivAt (fun σ => Bs j σ u) (Bs (j + 1) s u) s) →
      (∀ j s u, ‖Bs j s u‖ ≤ G j) →
      iteratedDeriv k (fun σ => pCoeff (Bs 0 σ) i) = fun s => pCoeff (Bs k s) i := by
  induction k with
  | zero => intro Bs _ _ _ _; funext s; simp [iteratedDeriv_zero]
  | succ k ih =>
    intro Bs G hc hd hbd
    have hderiv : deriv (fun σ => pCoeff (Bs 0 σ) i) = fun s => pCoeff (Bs 1 s) i := by
      funext s
      exact (hasDerivAt_pCoeff (Bs 0) (Bs 1) (G 1) (hc 0) (hc 1) (hd 0) (hbd 1) i s).deriv
    have hshift := ih (fun j => Bs (j + 1)) (fun j => G (j + 1)) (fun j => hc (j + 1))
      (fun j => hd (j + 1)) (fun j => hbd (j + 1))
    rw [iteratedDeriv_succ', hderiv]
    simpa using hshift

end Q2PoissonAux

open Q2PoissonAux in
/-- **The `s`-derivatives of the Fourier coefficients in `u`** (`/tmp/final/P1.tex` l. 2309:
"The Fourier coefficients in `u` therefore have `s` derivatives bounded by
`O_{j,k}((X/K) X^{2j} (1+|i|/K)^{-k})`").
Let `Bs j` be the partial derivatives `∂_s^j B` (given by the recursion `hd`), all continuous and
uniformly bounded, and suppose the `k`-th one, `Bs k s`, is smooth and `1`-periodic in `u` with
`‖∂_u^m (Bs k s)‖ ≤ Gu`. Then for `i ≠ 0`
`‖(d/ds)^k pCoeff (B s) i‖ ≤ Gu/(2π|i|)^m`.
With `Gu = C K^m` and the `s`-bound `(X²)^k` this is the paper's bound.

Rigor: proved in Lean (standard axioms). -/
theorem pCoeff_s_deriv_bound (i : ℤ) (hi : i ≠ 0) (G : ℕ → ℝ) (k m : ℕ) (Gu : ℝ)
    (Bs : ℕ → ℝ → ℝ → ℂ) (hc : ∀ j, Continuous (fun p : ℝ × ℝ => Bs j p.1 p.2))
    (hd : ∀ j s u, HasDerivAt (fun σ => Bs j σ u) (Bs (j + 1) s u) s)
    (hbd : ∀ j s u, ‖Bs j s u‖ ≤ G j) (s : ℝ)
    (hsmooth : ContDiff ℝ ∞ (Bs k s)) (hper : Function.Periodic (Bs k s) 1)
    (hGu : ∀ u, ‖iteratedDeriv m (Bs k s) u‖ ≤ Gu) :
    ‖iteratedDeriv k (fun σ => pCoeff (Bs 0 σ) i) s‖ ≤ Gu / (2 * Real.pi * |(i : ℝ)|) ^ m := by
  rw [iteratedDeriv_pCoeff i k Bs G hc hd hbd]
  exact pCoeff_decay m (Bs k s) hsmooth hper Gu hGu i hi


end DigitSums.H1
