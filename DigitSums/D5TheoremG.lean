import DigitSums.UstarFinal

/-!
# D5, Theorem G (within one), from Proposition F and Proposition B (package B2)

Paper: `papers/D5-prime-plus-integer/prime_plus_integer_every_n.tex`, Theorem G (statement in
Section `sec:res-main`), Section `sec:param` (parameters), Proposition F (Section `sec:quoted`),
Lemma `lem:small`, and Section `sec:G` ("Proof of Theorem G").

* Parameters of Section `sec:param`: `mu`, `lam0`, `Iset`, `ell`, `Hpar`, `eta`, `Kpar`, `astar`,
  `Zpar`, `B1`; the truncated digit sum `sI`, the sums `NN` (`= S_n`) and `NI`, the model `Phi`,
  and `N1` (stuck positions in `I` of the chain of carries).
* `PropFAt C₂ K₂` / `PropF C₂`: Proposition F, (F1)–(F4), exactly as printed, for one `K₂` / for
  every `K₂ > 0`. It is a hypothesis here (it is quoted from [IIb] in the paper and is being
  formalized separately).
* `theoremG_of_PropFAt`, `theoremG`: Theorem G, from `PropFAt C₂ 210` (resp. `PropF C₂`) and
  Proposition B (`UstarFinal.propB`, which rests on Theorem U*, now a theorem).

Everything else is proved here: the identity `W = ∫_{-1/2}^{1/2} (1 + cos 2πα) S_n(α) dα`, the
three ranges of the integral, the prime powers (Mathlib's `ψ - θ ≤ 2√x log x`), and the
"in particular" statements. The upper bound `ψ(n - 1) ≤ 1.04 n` of [RS] that the paper uses is not
needed: only lower bounds for `ψ` enter.

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

namespace DigitSums.D5TheoremG

open Finset Real ArithmeticFunction DigitSums Chebyshev

/-! ### Parameters (Section `sec:param`) -/

/-- `μ = ⌈(log₂ L)³⌉`. -/
noncomputable def mu (L : ℕ) : ℕ := ⌈(Real.logb 2 L) ^ 3⌉₊

/-- `λ₀ = L - μ`. -/
noncomputable def lam0 (L : ℕ) : ℕ := L - mu L

/-- `I = {μ, …, λ₀ - 1}`. -/
noncomputable def Iset (L : ℕ) : Finset ℕ := Ico (mu L) (lam0 L)

/-- `ℓ = L - 2μ`. -/
noncomputable def ell (L : ℕ) : ℕ := L - 2 * mu L

/-- `H = 2^{⌈μ/4⌉}`. -/
noncomputable def Hpar (L : ℕ) : ℝ := 2 ^ ⌈(mu L : ℝ) / 4⌉₊

/-- `η = K₂ (ln L / L)^{1/2}`. -/
noncomputable def eta (K₂ : ℝ) (L : ℕ) : ℝ := K₂ * Real.sqrt (Real.log L / L)

/-- `K = ⌈(4π²e²K₂² + 3) ln L⌉`. -/
noncomputable def Kpar (K₂ : ℝ) (L : ℕ) : ℕ :=
  ⌈(4 * π ^ 2 * Real.exp 1 ^ 2 * K₂ ^ 2 + 3) * Real.log L⌉₊

/-- `a* = (2/π)(1 + ln H)`. -/
noncomputable def astar (L : ℕ) : ℝ := 2 / π * (1 + Real.log (Hpar L))

/-- `Z = 4π ℓ η a*`. -/
noncomputable def Zpar (K₂ : ℝ) (L : ℕ) : ℝ := 4 * π * ell L * eta K₂ L * astar L

/-- `B₁ = 3 C₂ L⁴ X 2^{-μ/8}`, `X = 2^L`. -/
noncomputable def B1 (C₂ : ℝ) (L : ℕ) : ℝ :=
  3 * C₂ * (L : ℝ) ^ 4 * 2 ^ L * (2 : ℝ) ^ (-(mu L : ℝ) / 8)

/-- `s_I(u) = Σ_{j ∈ I} ε_j(u)`. -/
noncomputable def sI (L u : ℕ) : ℕ := ∑ j ∈ Iset L, bit u j

/-- `𝒩(γ; n) = Σ_{u + v = n, u, v ≥ 1} Λ(u) e(γ (s(u) - s(v)))` (`= S_n(γ)`, `NN_eq_Sn`). -/
noncomputable def NN (n : ℕ) (γ : ℝ) : ℂ :=
  ∑ u ∈ Ioo 0 n, (Λ u : ℂ) * ee (γ * ((s u : ℝ) - s (n - u)))

/-- `𝒩_I(γ; n)`: the same with `s_I` for `s`. -/
noncomputable def NI (L n : ℕ) (γ : ℝ) : ℂ :=
  ∑ u ∈ Ioo 0 n, (Λ u : ℂ) * ee (γ * ((sI L u : ℝ) - sI L (n - u)))

/-- The model: `Φ_n(γ) = E_n e(γ (s_I(V) - s_I(V')))`, `V` uniform on `{0, …, 2^{λ₀} - 1}`,
`V' = (n - V) mod 2^{λ₀}`. -/
noncomputable def Phi (L n : ℕ) (γ : ℝ) : ℂ :=
  ((2 : ℂ) ^ lam0 L)⁻¹ *
    ∑ V ∈ range (2 ^ lam0 L), ee (γ * ((sI L V : ℝ) - sI L (RQ (lam0 L) n V)))

/-- `N₁`: the number of stuck positions in `I` of the chain of carries (Section `sec:chain`) for
`m = n mod 2^{λ₀}` and `u = V`. -/
noncomputable def N1 (L n V : ℕ) : ℕ :=
  ((Iset L).filter (fun j => carry (n % 2 ^ lam0 L) V j ≠ bit (n % 2 ^ lam0 L) j)).card

/-! ### Proposition F (Section `sec:quoted`), as a hypothesis -/

/-- (F1): for every `n`, `Φ_n(γ) = E_n[cos(2πγ)^{N₁}]`; it is real and non-negative for
`|γ| ≤ 1/4`; and `∫_{-η}^{η} Φ_n ≥ 1/(2π√ℓ)`. -/
def F1 (K₂ : ℝ) (L : ℕ) : Prop :=
  ∀ n : ℕ,
    (∀ γ : ℝ, Phi L n γ =
      (((2 : ℝ) ^ lam0 L)⁻¹ * ∑ V ∈ range (2 ^ lam0 L), Real.cos (2 * π * γ) ^ N1 L n V : ℝ)) ∧
    (∀ γ : ℝ, |γ| ≤ 1 / 4 → (Phi L n γ).im = 0 ∧ 0 ≤ (Phi L n γ).re) ∧
    1 / (2 * π * Real.sqrt (ell L)) ≤ ∫ γ in (-eta K₂ L)..(eta K₂ L), (Phi L n γ).re

/-- (F2): for `|γ| ≤ η` and every `n ≤ X`, `|𝒩(γ;n) - 𝒩_I(γ;n)| ≤ 8πημ ψ(n - 1)`. -/
def F2 (K₂ : ℝ) (L : ℕ) : Prop :=
  ∀ γ : ℝ, |γ| ≤ eta K₂ L → ∀ n : ℕ, n ≤ 2 ^ L →
    ‖NN n γ - NI L n γ‖ ≤ 8 * π * eta K₂ L * mu L * ψ ((n : ℝ) - 1)

/-- (F3): for `|γ| ≤ η` and every `n ≤ X`,
`|𝒩_I(γ;n) - ψ(n-1) Φ_n(γ)| ≤ (4L⁻³ + 12K²Z^{2K}2^{-μ/4}) ψ(n-1) + 12K²Z^{2K}B₁`. -/
def F3 (C₂ K₂ : ℝ) (L : ℕ) : Prop :=
  ∀ γ : ℝ, |γ| ≤ eta K₂ L → ∀ n : ℕ, n ≤ 2 ^ L →
    ‖NI L n γ - (ψ ((n : ℝ) - 1) : ℂ) * Phi L n γ‖ ≤
      (4 * ((L : ℝ) ^ 3)⁻¹ + 12 * (Kpar K₂ L : ℝ) ^ 2 * Zpar K₂ L ^ (2 * Kpar K₂ L) *
          (2 : ℝ) ^ (-(mu L : ℝ) / 4)) * ψ ((n : ℝ) - 1) +
        12 * (Kpar K₂ L : ℝ) ^ 2 * Zpar K₂ L ^ (2 * Kpar K₂ L) * B1 C₂ L

/-- (F4): conditions (E1), (E4) of [IIb], and `ψ(x) ≥ 0.9 x` for `x ≥ X/2 - 1`. -/
def F4 (C₂ K₂ : ℝ) (L : ℕ) : Prop :=
  16 * π * eta K₂ L ^ 2 * mu L + 2 * eta K₂ L * (4 * ((L : ℝ) ^ 3)⁻¹ +
      12 * (Kpar K₂ L : ℝ) ^ 2 * Zpar K₂ L ^ (2 * Kpar K₂ L) * (2 : ℝ) ^ (-(mu L : ℝ) / 4)) ≤
      1 / (100 * Real.sqrt L) ∧
    72 * C₂ * eta K₂ L * (Kpar K₂ L : ℝ) ^ 2 * Zpar K₂ L ^ (2 * Kpar K₂ L) * (L : ℝ) ^ 4 *
      (2 : ℝ) ^ (-(mu L : ℝ) / 8) ≤ 1 / (200 * Real.sqrt L) ∧
    ∀ x : ℝ, (2 : ℝ) ^ L / 2 - 1 ≤ x → 0.9 * x ≤ ψ x

/-- **Proposition F** for one value of `K₂` (and the constant `C₂` of input P2): there is `L₁`
such that (F1)–(F4) hold for every `L ≥ L₁`. -/
def PropFAt (C₂ K₂ : ℝ) : Prop :=
  ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L → F1 K₂ L ∧ F2 K₂ L ∧ F3 C₂ K₂ L ∧ F4 C₂ K₂ L

/-- **Proposition F** (D5 §5.2, quoted from [IIb]): for every fixed `K₂ > 0` there is `L₁(K₂)`
such that (F1)–(F4) hold for `L ≥ L₁(K₂)`. Here `C₂` is the constant of input P2. -/
def PropF (C₂ : ℝ) : Prop := ∀ K₂ : ℝ, 0 < K₂ → PropFAt C₂ K₂


/-! ### Fourier identities -/

theorem integral_cos_int (k : ℤ) :
    ∫ α in (-1 / 2 : ℝ)..(1 / 2), Real.cos (2 * π * k * α) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; norm_num
  · have hc : (2 * π * k : ℝ) ≠ 0 := by
      have : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      positivity
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hc, integral_cos]
    have h1 : 2 * π * k * (1 / 2 : ℝ) = (k : ℝ) * π := by ring
    have h2 : 2 * π * k * (-1 / 2 : ℝ) = -((k : ℝ) * π) := by ring
    rw [h1, h2, Real.sin_neg, Real.sin_int_mul_pi]
    simp

/-- The weight `w(0) = 1`, `w(±1) = 1/2`, `w(d) = 0` for `|d| ≥ 2`. -/
noncomputable def w (d : ℤ) : ℝ :=
  (if d = 0 then 1 else 0) + (if d + 1 = 0 then 1 / 2 else 0) + (if d - 1 = 0 then 1 / 2 else 0)

theorem w_nonneg (d : ℤ) : 0 ≤ w d := by unfold w; split_ifs <;> norm_num

theorem w_le_one (d : ℤ) : w d ≤ 1 := by
  unfold w; split_ifs <;> first | (exfalso; omega) | norm_num

theorem w_eq_zero {d : ℤ} (hd : ¬ |d| ≤ 1) : w d = 0 := by
  unfold w; rw [abs_le] at hd; split_ifs <;> first | (exfalso; omega) | norm_num

theorem integral_weight (d : ℤ) :
    ∫ α in (-1 / 2 : ℝ)..(1 / 2), (1 + Real.cos (2 * π * α)) * Real.cos (2 * π * α * d) = w d := by
  have hfun : (fun α : ℝ => (1 + Real.cos (2 * π * α)) * Real.cos (2 * π * α * d)) =
      fun α => Real.cos (2 * π * (d : ℤ) * α) + (1 / 2) * Real.cos (2 * π * ((d + 1 : ℤ)) * α) +
        (1 / 2) * Real.cos (2 * π * ((d - 1 : ℤ)) * α) := by
    funext α
    push_cast
    have e1 : 2 * π * ((d : ℝ) + 1) * α = 2 * π * α * d + 2 * π * α := by ring
    have e2 : 2 * π * ((d : ℝ) - 1) * α = 2 * π * α * d - 2 * π * α := by ring
    rw [e1, e2, Real.cos_add, Real.cos_sub, show 2 * π * (d : ℝ) * α = 2 * π * α * d by ring]
    ring
  have hi : ∀ k : ℤ, IntervalIntegrable (fun α : ℝ => Real.cos (2 * π * k * α)) MeasureTheory.volume
      (-1 / 2) (1 / 2) := fun k => (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [hfun, intervalIntegral.integral_add ((hi _).add ((hi _).const_mul _)) ((hi _).const_mul _),
    intervalIntegral.integral_add (hi _) ((hi _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_int, integral_cos_int, integral_cos_int]
  unfold w
  split_ifs <;> first | (exfalso; omega) | norm_num


theorem re_ee (x : ℝ) : (ee x).re = Real.cos (2 * π * x) := by
  unfold ee
  rw [show 2 * (π : ℂ) * Complex.I * x = ((2 * π * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.exp_ofReal_mul_I_re _

theorem continuous_ee_mul (c : ℝ) : Continuous fun α : ℝ => ee (α * c) := by
  unfold ee; fun_prop

theorem continuous_Sn (n : ℕ) : Continuous fun α => Sn n α := by
  unfold Sn
  exact continuous_finsetSum _ fun u _ => continuous_const.mul (continuous_ee_mul _)

theorem continuous_Phi (L n : ℕ) : Continuous fun γ => Phi L n γ := by
  unfold Phi
  exact continuous_const.mul (continuous_finsetSum _ fun u _ => continuous_ee_mul _)

/-- `D(u) = s(u) - s(n - u)`. -/
def Dz (n u : ℕ) : ℤ := (s u : ℤ) - s (n - u)

theorem Sn_re (n : ℕ) (α : ℝ) :
    (Sn n α).re = ∑ u ∈ range n, Λ u * Real.cos (2 * π * α * (Dz n u : ℝ)) := by
  unfold Sn
  rw [Complex.re_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [Complex.re_ofReal_mul, re_ee]
  unfold Dz; push_cast; ring_nf

/-- `W = Σ_{u ≤ n-1} Λ(u) w(D(u))`. -/
noncomputable def Wsum (n : ℕ) : ℝ := ∑ u ∈ range n, Λ u * w (Dz n u)

theorem Wsum_eq_integral (n : ℕ) :
    ∫ α in (-1 / 2 : ℝ)..(1 / 2), (1 + Real.cos (2 * π * α)) * (Sn n α).re = Wsum n := by
  simp_rw [Sn_re, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun u _ =>
    (by fun_prop : Continuous _).intervalIntegrable _ _)]
  refine sum_congr rfl fun u _ => ?_
  simp_rw [show ∀ α : ℝ, (1 + Real.cos (2 * π * α)) * (Λ u * Real.cos (2 * π * α * (Dz n u : ℝ)))
      = Λ u * ((1 + Real.cos (2 * π * α)) * Real.cos (2 * π * α * (Dz n u : ℝ))) by intro; ring]
  rw [intervalIntegral.integral_const_mul, integral_weight]


/-! ### Elementary facts used in the three ranges -/

theorem floor_sub_one (n : ℕ) : ⌊(n : ℝ) - 1⌋₊ = n - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hn, Nat.cast_one],
      Nat.floor_natCast]

theorem Ioc_eq_range_erase (n : ℕ) : Ioc 0 (n - 1) = (range n).erase 0 := by
  ext u; simp only [mem_Ioc, mem_erase, mem_range]; omega

theorem psi_eq_range (n : ℕ) : ψ ((n : ℝ) - 1) = ∑ u ∈ range n, Λ u := by
  rw [Chebyshev.psi, floor_sub_one, Ioc_eq_range_erase]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact sum_erase _ (by simp)

theorem theta_eq_range (n : ℕ) :
    θ ((n : ℝ) - 1) = ∑ u ∈ range n with u.Prime, Real.log u := by
  rw [Chebyshev.theta, floor_sub_one, Ioc_eq_range_erase, filter_erase]
  exact sum_erase _ (by simp)

theorem NN_eq_Sn (n : ℕ) (γ : ℝ) : NN n γ = Sn n γ := by
  unfold NN Sn
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [show range n = insert 0 (Ioo 0 n) by ext u; simp only [mem_range, mem_insert, mem_Ioo]; omega,
    sum_insert (by simp)]
  simp

theorem norm_Sn_le (n : ℕ) (α : ℝ) : ‖Sn n α‖ ≤ ψ ((n : ℝ) - 1) := by
  rw [psi_eq_range]
  unfold Sn
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun u _ => ?_))
  rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg vonMangoldt_nonneg]

theorem one_add_cos_nonneg (α : ℝ) : 0 ≤ 1 + Real.cos (2 * π * α) := by
  linarith [Real.neg_one_le_cos (2 * π * α)]

theorem one_add_cos_le_two (α : ℝ) : 1 + Real.cos (2 * π * α) ≤ 2 := by
  linarith [Real.cos_le_one (2 * π * α)]

/-- Near `±1/2`: `1 + cos 2πα ≤ 2π² (1/2 - |α|)²`. -/
theorem one_add_cos_near_half {α : ℝ} :
    1 + Real.cos (2 * π * α) ≤ 2 * π ^ 2 * (1 / 2 - |α|) ^ 2 := by
  have h1 : Real.cos (2 * π * α) = - Real.cos (2 * π * (1 / 2 - |α|)) := by
    rw [← Real.cos_abs (2 * π * α), abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
      ← Real.cos_pi_sub]
    congr 1; ring
  rw [h1]
  have := Real.one_sub_sq_div_two_le_cos (x := 2 * π * (1 / 2 - |α|))
  nlinarith

theorem one_le_one_add_cos {α : ℝ} (h : |α| ≤ 1 / 4) : 1 ≤ 1 + Real.cos (2 * π * α) := by
  have : 0 ≤ Real.cos (2 * π * α) := by
    apply Real.cos_nonneg_of_mem_Icc
    rw [abs_le] at h
    constructor <;> nlinarith [Real.pi_pos]
  linarith

/-- In the middle range `η ≤ |α| ≤ 1/2 - η`: `‖2α‖ ≥ 2η`. -/
theorem two_eta_le_dnorm {α η : ℝ} (h1 : η ≤ |α|) (h2 : |α| ≤ 1 / 2 - η) :
    2 * η ≤ dnorm (2 * α) := by
  unfold dnorm
  have hα1 := le_abs_self α
  have hα2 := neg_abs_le α
  rcases lt_trichotomy (round (2 * α)) 0 with hz | hz | hz
  · have : (round (2 * α) : ℝ) ≤ -1 := by exact_mod_cast (show round (2 * α) ≤ -1 by omega)
    rw [le_abs]; left; linarith
  · rw [hz, Int.cast_zero, sub_zero, abs_mul]; norm_num; linarith
  · have : (1 : ℝ) ≤ round (2 * α) := by exact_mod_cast (show 1 ≤ round (2 * α) by omega)
    rw [le_abs]; right; linarith

/-- A lower bound for an interval integral from a bound on the absolute value. -/
theorem neg_le_integral {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Set.Icc a b, |f x| ≤ C) : -(C * (b - a)) ≤ ∫ x in a..b, f x := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := a) (b := b) (C := C)
    (fun x hx => by
      rw [Set.uIoc_of_le hab] at hx
      exact h x (Set.Ioc_subset_Icc_self hx))
  rw [abs_of_nonneg (by linarith : 0 ≤ b - a), Real.norm_eq_abs] at this
  linarith [neg_abs_le (∫ x in a..b, f x)]


/-! ### The middle range: Proposition B -/

/-- `K_B = max(1.02 · 4000√3, 5) < 7068`, the constant of `UstarFinal.propB`. -/
noncomputable def KB : ℝ := max (1.02 * (4000 * Real.sqrt 3)) 5

theorem KB_pos : 0 < KB := lt_max_of_lt_right (by norm_num)

theorem two_pow_pred_le_size {n : ℕ} (hn : 1 ≤ n.size) : 2 ^ (n.size - 1) ≤ n :=
  Nat.lt_size.mp (by omega)

theorem eta_sq (L : ℕ) : eta 210 L ^ 2 = 210 ^ 2 * (Real.log L / L) := by
  unfold eta
  rw [mul_pow, Real.sq_sqrt (div_nonneg (Real.log_natCast_nonneg L) (Nat.cast_nonneg L))]

theorem eta_nonneg (L : ℕ) : 0 ≤ eta 210 L := by unfold eta; positivity

/-- **Middle range** (Section `sec:G`, "Middle"): for `η ≤ |α| ≤ 1/2 - η`, Proposition B with
`x = n - 1`, `Q = L`, `ϑ = 0` gives `|S_n(α)| ≤ K_B n L^{-2}` (the paper's `0.25 K_B n L^{-2}`;
we use `log(n-1) ≤ L` in place of `log(n-1) < 0.7 L`). -/
theorem norm_Sn_middle {n : ℕ} (hL : 200 ≤ n.size) {α : ℝ}
    (h1 : eta 210 n.size ≤ |α|) (h2 : |α| ≤ 1 / 2 - eta 210 n.size) :
    ‖Sn n α‖ ≤ KB * n / (n.size : ℝ) ^ 2 := by
  set L := n.size with hLdef
  have hpow : 2 ^ (L - 1) ≤ n := two_pow_pred_le_size (by omega)
  have hnlt : n < 2 ^ L := Nat.lt_size_self n
  have hLr : (200 : ℝ) ≤ L := by exact_mod_cast hL
  have hpowr : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast hpow
  have hnltr : (n : ℝ) < 2 ^ L := by exact_mod_cast hnlt
  have h22 : (2 : ℝ) ^ (L - 1) = 2 * 2 ^ (L - 2) := by
    rw [← pow_succ']; congr 1; omega
  have h2ge : (1 : ℝ) ≤ 2 ^ (L - 2) := one_le_pow₀ (by norm_num)
  have h2ge' : (4 : ℝ) ≤ 2 ^ (L - 2) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (L - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  set x : ℝ := (n : ℝ) - 1 with hxdef
  have hxlow : (2 : ℝ) ^ (L - 2) ≤ x := by rw [hxdef]; linarith
  have hx2 : 2 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hxn : x ≤ n := by rw [hxdef]; linarith
  -- Proposition B
  have hB := UstarFinal.propB hx2 α 0 hnlt
  rw [← Sn_eq_sum (le_trans Nat.one_le_two_pow hpow) α] at hB
  -- logarithms
  have hlog2 := Real.log_two_gt_d9
  have hlog2' := Real.log_two_lt_d9
  have hlogx_up : Real.log x ≤ L := by
    have : Real.log x ≤ Real.log ((2 : ℝ) ^ L) := Real.log_le_log hxpos (by linarith)
    rw [Real.log_pow] at this
    nlinarith
  have hlogx_low : ((L : ℝ) - 2) * Real.log 2 ≤ Real.log x := by
    have := Real.log_le_log (by positivity) hxlow
    rw [Real.log_pow] at this
    have hc : ((L - 2 : ℕ) : ℝ) = (L : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hc] at this; exact this
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  -- the exponent
  set η := eta 210 L
  have hd := two_eta_le_dnorm h1 h2
  have hη0 : 0 ≤ η := eta_nonneg L
  have hd2 : 4 * η ^ 2 ≤ dnorm (2 * α) ^ 2 := by nlinarith
  have hexp : 1 - dnorm (2 * α) ^ 2 / 20000 ≤ 1 + (-(η ^ 2 / 5000)) := by linarith
  have hrp : x ^ (1 - dnorm (2 * α) ^ 2 / 20000) ≤ x * x ^ (-(η ^ 2 / 5000)) := by
    calc x ^ (1 - dnorm (2 * α) ^ 2 / 20000) ≤ x ^ (1 + (-(η ^ 2 / 5000))) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
      _ = x * x ^ (-(η ^ 2 / 5000)) := by rw [Real.rpow_add hxpos, Real.rpow_one]
  have hkey : 6 * Real.log L ≤ η ^ 2 / 5000 * Real.log x := by
    have hq : 6 * (L : ℝ) ≤ 8.82 * ((L : ℝ) - 2) * Real.log 2 := by nlinarith
    rw [eta_sq]
    have hLpos : (0 : ℝ) < L := by linarith
    have : 210 ^ 2 * (Real.log L / L) / 5000 * Real.log x =
        Real.log L * (8.82 * Real.log x) / L := by field_simp; ring
    rw [this, le_div_iff₀ hLpos]
    nlinarith [mul_le_mul_of_nonneg_left hlogx_low hlogL0, mul_le_mul_of_nonneg_left hq hlogL0]
  have hsave : x ^ (-(η ^ 2 / 5000)) ≤ ((L : ℝ) ^ 6)⁻¹ := by
    rw [Real.rpow_def_of_pos hxpos]
    have hL6 : ((L : ℝ) ^ 6)⁻¹ = Real.exp (-(6 * Real.log L)) := by
      rw [Real.exp_neg, show 6 * Real.log L = Real.log ((L : ℝ) ^ 6) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
    rw [hL6, Real.exp_le_exp]
    linarith
  have hL6pos : (0 : ℝ) < (L : ℝ) ^ 6 := by positivity
  calc ‖Sn n α‖ ≤ KB * Real.log x ^ 4 * x ^ (1 - dnorm (2 * α) ^ 2 / 20000) := hB
    _ ≤ KB * (L : ℝ) ^ 4 * (n * ((L : ℝ) ^ 6)⁻¹) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hlogx0 hlogx_up 4) KB_pos.le) _ (Real.rpow_nonneg hxpos.le _)
          (by have := KB_pos; positivity)
        calc x ^ (1 - dnorm (2 * α) ^ 2 / 20000) ≤ x * x ^ (-(η ^ 2 / 5000)) := hrp
          _ ≤ n * ((L : ℝ) ^ 6)⁻¹ :=
            mul_le_mul hxn hsave (Real.rpow_nonneg hxpos.le _) (Nat.cast_nonneg n)
    _ = KB * n / (L : ℝ) ^ 2 := by field_simp


/-! ### Near `0`: Proposition F (Lemma `lem:small` and (F1)) -/

/-- The integrand `(1 + cos 2πα) Re S_n(α)`; its integral over `[-1/2, 1/2]` is `W`. -/
noncomputable def gInt (n : ℕ) (α : ℝ) : ℝ := (1 + Real.cos (2 * π * α)) * (Sn n α).re

theorem continuous_gInt (n : ℕ) : Continuous (gInt n) := by
  unfold gInt
  exact (continuous_const.add (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
    (Complex.continuous_re.comp (continuous_Sn n))

theorem continuous_Phi_re (L n : ℕ) : Continuous fun γ => (Phi L n γ).re :=
  Complex.continuous_re.comp (continuous_Phi L n)

/-- **Near `0`** (Section `sec:G`, "Near 0", with Lemma `lem:small` and (F1)):
`∫_{-η}^{η} (1 + cos 2πα) Re S_n(α) dα ≥ ψ(n-1)/(2π√L) - ψ(n-1)/(50√L) - X/(100√L)`. -/
theorem near_zero {C₂ : ℝ} {L n : ℕ} (hF1 : F1 210 L) (hF2 : F2 210 L) (hF3 : F3 C₂ 210 L)
    (hF4 : F4 C₂ 210 L) (hn : n ≤ 2 ^ L) (hη : eta 210 L ≤ 1 / 4) (hell : 1 ≤ ell L) :
    ψ ((n : ℝ) - 1) / (2 * π * Real.sqrt L) - ψ ((n : ℝ) - 1) / (50 * Real.sqrt L) -
        (2 : ℝ) ^ L / (100 * Real.sqrt L) ≤
      ∫ α in (-eta 210 L)..(eta 210 L), gInt n α := by
  set η := eta 210 L with hηdef
  set ψ₀ := ψ ((n : ℝ) - 1) with hψ₀
  set A' := 4 * ((L : ℝ) ^ 3)⁻¹ + 12 * (Kpar 210 L : ℝ) ^ 2 * Zpar 210 L ^ (2 * Kpar 210 L) *
    (2 : ℝ) ^ (-(mu L : ℝ) / 4) with hA'
  set B' := 12 * (Kpar 210 L : ℝ) ^ 2 * Zpar 210 L ^ (2 * Kpar 210 L) * B1 C₂ L with hB'
  set e := 8 * π * η * mu L * ψ₀ + (A' * ψ₀ + B') with he
  have hη0 : 0 ≤ η := eta_nonneg L
  have hψ0 : 0 ≤ ψ₀ := Chebyshev.psi_nonneg _
  have hpt : ∀ α ∈ Set.Icc (-η) η, ψ₀ * (Phi L n α).re - 2 * e ≤ gInt n α := by
    intro α hα
    have hαη : |α| ≤ η := abs_le.mpr hα
    obtain ⟨_, hre0⟩ := (hF1 n).2.1 α (hαη.trans hη)
    have h2 := hF2 α hαη n hn
    rw [NN_eq_Sn] at h2
    have h3 := hF3 α hαη n hn
    have hE : ‖Sn n α - (ψ₀ : ℂ) * Phi L n α‖ ≤ e := by
      calc ‖Sn n α - (ψ₀ : ℂ) * Phi L n α‖
          = ‖(Sn n α - NI L n α) + (NI L n α - (ψ₀ : ℂ) * Phi L n α)‖ := by ring_nf
        _ ≤ ‖Sn n α - NI L n α‖ + ‖NI L n α - (ψ₀ : ℂ) * Phi L n α‖ := norm_add_le _ _
        _ ≤ e := add_le_add h2 h3
    have hre : (Sn n α).re = ψ₀ * (Phi L n α).re + (Sn n α - (ψ₀ : ℂ) * Phi L n α).re := by
      rw [Complex.sub_re, Complex.re_ofReal_mul]; ring
    have hEre : -e ≤ (Sn n α - (ψ₀ : ℂ) * Phi L n α).re := by
      linarith [neg_abs_le (Sn n α - (ψ₀ : ℂ) * Phi L n α).re,
        Complex.abs_re_le_norm (Sn n α - (ψ₀ : ℂ) * Phi L n α)]
    have hc1 := one_le_one_add_cos (hαη.trans hη)
    have hc2 := one_add_cos_le_two α
    have he0 : 0 ≤ e := (norm_nonneg _).trans hE
    have hP : 0 ≤ ψ₀ * (Phi L n α).re := mul_nonneg hψ0 hre0
    unfold gInt
    rw [hre]
    set c := 1 + Real.cos (2 * π * α)
    nlinarith [mul_le_mul_of_nonneg_right hc1 hP, mul_le_mul_of_nonneg_right hc2 he0,
      mul_le_mul_of_nonneg_left hEre (by linarith : (0 : ℝ) ≤ c)]
  have hc1 : Continuous fun α => ψ₀ * (Phi L n α).re := (continuous_Phi_re L n).const_mul ψ₀
  have hc2 : Continuous fun α => ψ₀ * (Phi L n α).re - 2 * e := hc1.sub continuous_const
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (by linarith : -η ≤ η) (hc2.intervalIntegrable (-η) η)
    ((continuous_gInt n).intervalIntegrable (-η) η) hpt
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable (-η) η) intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul] at hmono
  -- the model integral, (F1)
  have hF1i := (hF1 n).2.2
  have hLpos : (1 : ℝ) ≤ L := by
    have : 1 ≤ L := le_trans hell (Nat.sub_le _ _); exact_mod_cast this
  have hsqL : 0 < Real.sqrt L := Real.sqrt_pos.mpr (by linarith)
  have hellr : (1 : ℝ) ≤ ell L := by exact_mod_cast hell
  have hellL : Real.sqrt (ell L) ≤ Real.sqrt L :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le L (2 * mu L))
  have hsqell : 0 < Real.sqrt (ell L) := Real.sqrt_pos.mpr (by linarith)
  have hmain : ψ₀ / (2 * π * Real.sqrt L) ≤ ψ₀ * ∫ γ in (-η)..η, (Phi L n γ).re := by
    have : 1 / (2 * π * Real.sqrt L) ≤ 1 / (2 * π * Real.sqrt (ell L)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith [Real.pi_pos])
    calc ψ₀ / (2 * π * Real.sqrt L) = ψ₀ * (1 / (2 * π * Real.sqrt L)) := by ring
      _ ≤ ψ₀ * ∫ γ in (-η)..η, (Phi L n γ).re :=
        mul_le_mul_of_nonneg_left (this.trans hF1i) hψ0
  -- the error, Lemma `lem:small` and (F4)
  obtain ⟨hE1, hE4, -⟩ := hF4
  have herr : (η - -η) * (2 * e) ≤ ψ₀ / (50 * Real.sqrt L) + (2 : ℝ) ^ L / (100 * Real.sqrt L) := by
    have k1 : (16 * π * η ^ 2 * mu L + 2 * η * A') * ψ₀ ≤ ψ₀ / (100 * Real.sqrt L) := by
      calc (16 * π * η ^ 2 * mu L + 2 * η * A') * ψ₀ ≤ 1 / (100 * Real.sqrt L) * ψ₀ :=
            mul_le_mul_of_nonneg_right hE1 hψ0
        _ = ψ₀ / (100 * Real.sqrt L) := by ring
    have k2 : 2 * η * B' ≤ (2 : ℝ) ^ L / (200 * Real.sqrt L) := by
      have : 2 * η * B' = (72 * C₂ * η * (Kpar 210 L : ℝ) ^ 2 * Zpar 210 L ^ (2 * Kpar 210 L) *
          (L : ℝ) ^ 4 * (2 : ℝ) ^ (-(mu L : ℝ) / 8)) * 2 ^ L := by
        rw [hB']; unfold B1; ring
      rw [this]
      calc _ ≤ 1 / (200 * Real.sqrt L) * 2 ^ L := mul_le_mul_of_nonneg_right hE4 (by positivity)
        _ = (2 : ℝ) ^ L / (200 * Real.sqrt L) := by ring
    have : (η - -η) * (2 * e) = 2 * ((16 * π * η ^ 2 * mu L + 2 * η * A') * ψ₀ + 2 * η * B') := by
      rw [he]; ring
    rw [this]
    have : ψ₀ / (50 * Real.sqrt L) + (2 : ℝ) ^ L / (100 * Real.sqrt L) =
        2 * (ψ₀ / (100 * Real.sqrt L) + (2 : ℝ) ^ L / (200 * Real.sqrt L)) := by
      field_simp; ring
    rw [this]
    linarith
  linarith


/-! ### Near `±1/2`, the middle range, and the prime powers -/

/-- Near `±1/2` (Section `sec:G`): `|(1 + cos 2πα) Re S_n(α)| ≤ 2π²η² ψ(n-1)`. -/
theorem abs_gInt_edge {n : ℕ} {η α : ℝ} (h0 : 0 ≤ 1 / 2 - |α|) (h1 : 1 / 2 - |α| ≤ η) :
    |gInt n α| ≤ 2 * π ^ 2 * η ^ 2 * ψ ((n : ℝ) - 1) := by
  unfold gInt
  rw [abs_mul, abs_of_nonneg (one_add_cos_nonneg α)]
  have hS : |(Sn n α).re| ≤ ψ ((n : ℝ) - 1) := (Complex.abs_re_le_norm _).trans (norm_Sn_le n α)
  have hc : 1 + Real.cos (2 * π * α) ≤ 2 * π ^ 2 * η ^ 2 := by
    refine one_add_cos_near_half.trans ?_
    have : (1 / 2 - |α|) ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ h0 h1 2
    nlinarith [Real.pi_pos]
  exact mul_le_mul hc hS (abs_nonneg _) (by nlinarith [Real.pi_pos])

/-- Middle range: `|(1 + cos 2πα) Re S_n(α)| ≤ 2 K_B n L^{-2}`. -/
theorem abs_gInt_middle {n : ℕ} (hL : 200 ≤ n.size) {α : ℝ}
    (h1 : eta 210 n.size ≤ |α|) (h2 : |α| ≤ 1 / 2 - eta 210 n.size) :
    |gInt n α| ≤ 2 * (KB * n / (n.size : ℝ) ^ 2) := by
  unfold gInt
  rw [abs_mul, abs_of_nonneg (one_add_cos_nonneg α)]
  have hS : |(Sn n α).re| ≤ KB * n / (n.size : ℝ) ^ 2 :=
    (Complex.abs_re_le_norm _).trans (norm_Sn_middle hL h1 h2)
  exact mul_le_mul (one_add_cos_le_two α) hS (abs_nonneg _) (by norm_num)

/-- The prime powers: `W ≤ Σ_{p < n prime, |D(p)| ≤ 1} log p + (ψ(n-1) - θ(n-1))`. -/
theorem Wsum_le (n : ℕ) :
    Wsum n ≤ ∑ u ∈ range n with u.Prime ∧ |Dz n u| ≤ 1, Real.log u +
      (ψ ((n : ℝ) - 1) - θ ((n : ℝ) - 1)) := by
  have hpt : ∀ u ∈ range n, Λ u * w (Dz n u) ≤
      (if u.Prime ∧ |Dz n u| ≤ 1 then Real.log u else 0) + (Λ u - if u.Prime then Real.log u else 0)
      := by
    intro u _
    have hw0 := w_nonneg (Dz n u)
    have hw1 := w_le_one (Dz n u)
    have hΛ : 0 ≤ Λ u := vonMangoldt_nonneg
    by_cases hp : u.Prime
    · rw [vonMangoldt_apply_prime hp] at hΛ ⊢
      by_cases hd : |Dz n u| ≤ 1
      · simp only [hp, hd, and_self, ite_true, sub_self, add_zero]
        nlinarith
      · simp only [hp, hd, and_false, ite_false, ite_true, sub_self, add_zero,
          w_eq_zero hd, mul_zero, le_refl]
    · simp only [hp, false_and, ite_false, sub_zero, zero_add]
      nlinarith
  calc Wsum n ≤ ∑ u ∈ range n, ((if u.Prime ∧ |Dz n u| ≤ 1 then Real.log u else 0) +
        (Λ u - if u.Prime then Real.log u else 0)) := sum_le_sum hpt
    _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← sum_filter, ← sum_filter, psi_eq_range,
          theta_eq_range]


/-! ### The sum (Section `sec:G`, "Sum") -/

/-- **The assembly for one `n`** (Section `sec:G`): under (F1)–(F4) at `L = L(n)` and the
finitely many "large `L`" conditions of the proof, stated explicitly,
`Σ_{p < n prime, |s(p) - s(n-p)| ≤ 1} log p ≥ n/(10√L)`. -/
theorem core {C₂ : ℝ} {n : ℕ}
    (hF1 : F1 210 n.size) (hF2 : F2 210 n.size) (hF3 : F3 C₂ 210 n.size) (hF4 : F4 C₂ 210 n.size)
    (hL200 : 200 ≤ n.size) (hη : eta 210 n.size ≤ 1 / 4) (hell : 1 ≤ ell n.size)
    (hη3 : 4 * π ^ 2 * eta 210 n.size ^ 3 ≤ 0.001 / Real.sqrt n.size)
    (hM : 2 * KB / (n.size : ℝ) ^ 2 ≤ 0.001 / Real.sqrt n.size)
    (hpp : 2 * Real.sqrt ((n : ℝ) - 1) * Real.log ((n : ℝ) - 1) ≤ 0.001 * n / Real.sqrt n.size) :
    (n : ℝ) / (10 * Real.sqrt n.size) ≤
      ∑ u ∈ range n with u.Prime ∧ |Dz n u| ≤ 1, Real.log u := by
  set L := n.size with hLdef
  set η := eta 210 L with hηdef
  set ψ₀ := ψ ((n : ℝ) - 1) with hψ₀
  have hη0 : 0 ≤ η := eta_nonneg L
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
  -- `ψ(n - 1) ≥ 0.899 n`, from (F4)
  have hψlow : 0.899 * (n : ℝ) ≤ ψ₀ := by
    have := hF4.2.2 ((n : ℝ) - 1) (by linarith)
    linarith
  -- `W` and its five pieces
  have hW : ∫ α in (-1 / 2 : ℝ)..(1 / 2), gInt n α = Wsum n := Wsum_eq_integral n
  have i := fun a b => (continuous_gInt n).intervalIntegrable (μ := MeasureTheory.volume) a b
  have s1 := intervalIntegral.integral_add_adjacent_intervals (i (-1 / 2) (-1 / 2 + η))
    (i (-1 / 2 + η) (-η))
  have s2 := intervalIntegral.integral_add_adjacent_intervals (i (-1 / 2) (-η)) (i (-η) η)
  have s3 := intervalIntegral.integral_add_adjacent_intervals (i (-1 / 2) η) (i η (1 / 2 - η))
  have s4 := intervalIntegral.integral_add_adjacent_intervals (i (-1 / 2) (1 / 2 - η))
    (i (1 / 2 - η) (1 / 2))
  -- edges
  have e1 := neg_le_integral (f := gInt n) (C := 2 * π ^ 2 * η ^ 2 * ψ₀)
    (by linarith : (-1 / 2 : ℝ) ≤ -1 / 2 + η) (fun α hα => by
      obtain ⟨ha, hb⟩ := hα
      exact abs_gInt_edge (by rw [abs_of_neg (by linarith : α < 0)]; linarith)
        (by rw [abs_of_neg (by linarith : α < 0)]; linarith))
  have e2 := neg_le_integral (f := gInt n) (C := 2 * π ^ 2 * η ^ 2 * ψ₀)
    (by linarith : (1 / 2 - η : ℝ) ≤ 1 / 2) (fun α hα => by
      obtain ⟨ha, hb⟩ := hα
      exact abs_gInt_edge (by rw [abs_of_pos (by linarith : 0 < α)]; linarith)
        (by rw [abs_of_pos (by linarith : 0 < α)]; linarith))
  -- middle
  have m1 := neg_le_integral (f := gInt n) (C := 2 * (KB * n / (L : ℝ) ^ 2))
    (by linarith : (-1 / 2 + η : ℝ) ≤ -η) (fun α hα => by
      obtain ⟨ha, hb⟩ := hα
      exact abs_gInt_middle hL200 (by rw [abs_of_nonpos (by linarith : α ≤ 0)]; linarith)
        (by rw [abs_of_nonpos (by linarith : α ≤ 0)]; linarith))
  have m2 := neg_le_integral (f := gInt n) (C := 2 * (KB * n / (L : ℝ) ^ 2))
    (by linarith : (η : ℝ) ≤ 1 / 2 - η) (fun α hα => by
      obtain ⟨ha, hb⟩ := hα
      exact abs_gInt_middle hL200 (by rw [abs_of_nonneg (by linarith : 0 ≤ α)]; linarith)
        (by rw [abs_of_nonneg (by linarith : 0 ≤ α)]; linarith))
  -- near 0
  have z := near_zero hF1 hF2 hF3 hF4 hnlt.le hη hell
  -- prime powers
  have hWle := Wsum_le n
  have hpt := Chebyshev.psi_sub_theta_le (x := (n : ℝ) - 1) (by linarith)
  -- arithmetic
  have hLr : (200 : ℝ) ≤ L := by exact_mod_cast hL200
  set r := Real.sqrt L with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by linarith)
  set q := 1 / r with hq
  have hq0 : 0 < q := by positivity
  have t1 : ψ₀ / (2 * π * r) ≥ ψ₀ * q / (63 / 10) := by
    rw [hq, ge_iff_le, div_le_div_iff₀ (by norm_num) (by positivity)]
    have := Real.pi_lt_d2
    have : ψ₀ * (1 / r) * (2 * π * r) = ψ₀ * (2 * π) := by field_simp
    rw [this]; nlinarith
  have t2 : ψ₀ / (50 * r) = ψ₀ * q / 50 := by rw [hq]; field_simp
  have t3 : (2 : ℝ) ^ L / (100 * r) = 2 ^ L * q / 100 := by rw [hq]; field_simp
  have t4 : 2 * π ^ 2 * η ^ 2 * ψ₀ * (-1 / 2 + η - -1 / 2) +
      2 * π ^ 2 * η ^ 2 * ψ₀ * (1 / 2 - (1 / 2 - η)) ≤ 0.001 * q * ψ₀ := by
    have : 2 * π ^ 2 * η ^ 2 * ψ₀ * (-1 / 2 + η - -1 / 2) +
        2 * π ^ 2 * η ^ 2 * ψ₀ * (1 / 2 - (1 / 2 - η)) = (4 * π ^ 2 * η ^ 3) * ψ₀ := by ring
    rw [this]
    have h' : 4 * π ^ 2 * η ^ 3 ≤ 0.001 * q := by rw [hq]; convert hη3 using 1; ring
    exact mul_le_mul_of_nonneg_right h' hψ0
  have t5 : 2 * (KB * n / (L : ℝ) ^ 2) * (-η - (-1 / 2 + η)) +
      2 * (KB * n / (L : ℝ) ^ 2) * (1 / 2 - η - η) ≤ 0.001 * q * n := by
    have hK : 0 ≤ 2 * (KB * n / (L : ℝ) ^ 2) := by have := KB_pos; positivity
    have : 2 * (KB * n / (L : ℝ) ^ 2) * (-η - (-1 / 2 + η)) +
        2 * (KB * n / (L : ℝ) ^ 2) * (1 / 2 - η - η) = 2 * (KB * n / (L : ℝ) ^ 2) * (1 - 4 * η) :=
      by ring
    rw [this]
    have h' : 2 * (KB * n / (L : ℝ) ^ 2) ≤ 0.001 * q * n := by
      have : 2 * (KB * n / (L : ℝ) ^ 2) = 2 * KB / (L : ℝ) ^ 2 * n := by ring
      rw [this]
      have h'' : 2 * KB / (L : ℝ) ^ 2 ≤ 0.001 * q := by rw [hq]; convert hM using 1; ring
      exact mul_le_mul_of_nonneg_right h'' (Nat.cast_nonneg n)
    calc 2 * (KB * n / (L : ℝ) ^ 2) * (1 - 4 * η) ≤ 2 * (KB * n / (L : ℝ) ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) hK
      _ ≤ _ := by rw [mul_one]; exact h'
  have t6 : 2 * Real.sqrt ((n : ℝ) - 1) * Real.log ((n : ℝ) - 1) ≤ 0.001 * q * n := by
    rw [hq]; convert hpp using 1; ring
  have t7 : (n : ℝ) / (10 * r) = n * q / 10 := by rw [hq]; field_simp
  rw [t7]
  have hψq : 0.899 * (n : ℝ) * q ≤ ψ₀ * q := mul_le_mul_of_nonneg_right hψlow hq0.le
  have h2q : (2 : ℝ) ^ L * q ≤ 2 * n * q := by
    apply mul_le_mul_of_nonneg_right _ hq0.le; rw [h2L]; linarith
  rw [t2, t3] at z
  rw [← hψ₀] at z hpt hWle
  rw [← hηdef] at z
  have u4 : 0.001 * q * ψ₀ = 0.001 * (ψ₀ * q) := by ring
  have u5 : 0.001 * q * (n : ℝ) = 0.001 * ((n : ℝ) * q) := by ring
  have u6 : 0.899 * (n : ℝ) * q = 0.899 * ((n : ℝ) * q) := by ring
  have u7 : 2 * (n : ℝ) * q = 2 * ((n : ℝ) * q) := by ring
  rw [u4] at t4; rw [u5] at t5 t6; rw [u6] at hψq; rw [u7] at h2q
  have hA : ∫ α in (-1 / 2 : ℝ)..(1 / 2), gInt n α ≥ (ψ₀ / (2 * π * r) - ψ₀ * q / 50 - 2 ^ L * q / 100)
      - 0.001 * (ψ₀ * q) - 0.001 * ((n : ℝ) * q) := by linarith
  have hB : Wsum n ≥ ψ₀ * q / (63 / 10) - ψ₀ * q / 50 - 2 ^ L * q / 100
      - 0.001 * (ψ₀ * q) - 0.001 * ((n : ℝ) * q) := by linarith
  have hC : ∑ u ∈ range n with u.Prime ∧ |Dz n u| ≤ 1, Real.log u ≥ Wsum n - 0.001 * ((n : ℝ) * q)
    := by linarith
  have hnq : 0 ≤ (n : ℝ) * q := by positivity
  linarith


/-! ### The conditions "for large `L`" -/

theorem eventually_log_pow_div (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℕ in Filter.atTop, Real.log L ^ k / L < c := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero
  have h' := h.comp tendsto_natCast_atTop_atTop
  have := (tendsto_order.1 h').2 c hc
  filter_upwards [this] with L hL
  simpa using hL

theorem eventually_pow_div_two_pow {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℕ in Filter.atTop, (L : ℝ) ^ 3 / 2 ^ L < c :=
  (tendsto_order.1 (tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1 : ℝ) < 2))).2 c hc

/-- The deterministic consequences of the "large `L`" conditions. -/
theorem large_L {L : ℕ} (h3 : 3 ≤ L) (hA : Real.log L ^ 2 / L < 1e-13)
    (hB : Real.log L ^ 3 / L < 1 / 16) (hC : 14136000 ≤ L) :
    eta 210 L ≤ 1 / 4 ∧ 1 ≤ ell L ∧
      4 * π ^ 2 * eta 210 L ^ 3 ≤ 0.001 / Real.sqrt L ∧ 2 * KB / (L : ℝ) ^ 2 ≤ 0.001 / Real.sqrt L
      := by
  have hLr : (3 : ℝ) ≤ L := by exact_mod_cast h3
  have hLpos : (0 : ℝ) < L := by linarith
  have hlog1 : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hLpos]
    have := Real.exp_one_lt_d9; linarith
  have hsqL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
  have hη0 := eta_nonneg L
  have ht : Real.log L / L ≤ Real.log L ^ 2 / L :=
    div_le_div_of_nonneg_right (by nlinarith) hLpos.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h2 := eta_sq L
    nlinarith
  · -- `2μ + 1 ≤ L`
    have hlog2 := Real.log_two_gt_d9
    have hmu : (mu L : ℝ) < Real.logb 2 L ^ 3 + 1 :=
      Nat.ceil_lt_add_one (pow_nonneg (Real.logb_nonneg one_lt_two (by linarith)) 3)
    have hlb : Real.logb 2 L ^ 3 ≤ (L : ℝ) / 4 := by
      rw [Real.logb, div_pow]
      have hl3 : (1 : ℝ) / 4 ≤ Real.log 2 ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num) hlog2.le 3
        norm_num at this ⊢; linarith
      have hB' : Real.log L ^ 3 ≤ L / 16 := by
        rw [div_lt_iff₀ hLpos] at hB; linarith
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hL6 : (6 : ℝ) ≤ L := by have : (6 : ℝ) ≤ 14136000 := by norm_num
                                 linarith [show (14136000 : ℝ) ≤ L by exact_mod_cast hC]
    have : 2 * mu L + 1 ≤ L := by
      have : (2 * mu L + 1 : ℝ) ≤ L := by linarith
      exact_mod_cast this
    unfold ell; omega
  · -- `4π²η³ ≤ 0.001/√L`
    have hsq : Real.sqrt (Real.log L / L) = Real.sqrt (Real.log L) / Real.sqrt L :=
      Real.sqrt_div' _ hLpos.le
    have hsl : Real.sqrt (Real.log L) ≤ Real.log L := by
      have h1 : 1 ≤ Real.sqrt (Real.log L) := Real.one_le_sqrt.mpr hlog1
      have h2 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ Real.log L)
      nlinarith
    have hη3 : eta 210 L ^ 3 ≤ 210 ^ 3 * (Real.log L ^ 2 / L) / Real.sqrt L := by
      have : eta 210 L ^ 3 = 210 ^ 3 * (Real.log L / L) * Real.sqrt (Real.log L) / Real.sqrt L := by
        rw [show eta 210 L ^ 3 = eta 210 L ^ 2 * eta 210 L by ring, eta_sq]
        unfold eta; rw [hsq]; ring
      rw [this, div_le_div_iff_of_pos_right hsqL]
      have : Real.log L ^ 2 / L = Real.log L / L * Real.log L := by ring
      rw [this]
      have : 0 ≤ Real.log L / L := by positivity
      nlinarith
    have hpi := Real.pi_lt_d2
    have hpi0 := Real.pi_pos
    calc 4 * π ^ 2 * eta 210 L ^ 3 ≤ 4 * π ^ 2 * (210 ^ 3 * (Real.log L ^ 2 / L) / Real.sqrt L) :=
          mul_le_mul_of_nonneg_left hη3 (by positivity)
      _ = (4 * π ^ 2 * 210 ^ 3 * (Real.log L ^ 2 / L)) / Real.sqrt L := by ring
      _ ≤ 0.001 / Real.sqrt L := by
          apply div_le_div_of_nonneg_right _ hsqL.le
          have : π ^ 2 ≤ 3.15 ^ 2 := pow_le_pow_left₀ hpi0.le hpi.le 2
          have h0 : 0 ≤ Real.log L ^ 2 / L := by positivity
          nlinarith
  · -- `2K_B/L² ≤ 0.001/√L`
    have hK := KB_lt
    have hCr : (14136000 : ℝ) ≤ L := by exact_mod_cast hC
    have hsqle : Real.sqrt L ≤ L := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    rw [div_le_div_iff₀ (by positivity) hsqL]
    have : (KB : ℝ) < 7068 := hK
    have hKB0 := KB_pos
    nlinarith [mul_le_mul_of_nonneg_left hsqle hKB0.le]


/-- The prime powers are negligible once `4·10⁶ L³ ≤ n`. -/
theorem pp_bound {n : ℕ} (h900 : 900 ≤ n) (hcube : 4000000 * (n.size : ℝ) ^ 3 ≤ n) :
    2 * Real.sqrt ((n : ℝ) - 1) * Real.log ((n : ℝ) - 1) ≤ 0.001 * n / Real.sqrt n.size := by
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
  set b := Real.sqrt L with hb
  have ha2 : a ^ 2 = n := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = L := Real.sq_sqrt (by linarith)
  have ha0 : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb0 : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hab : 2000 * b ^ 3 ≤ a := by
    have : (2000 * b ^ 3) ^ 2 ≤ a ^ 2 := by
      rw [ha2]; calc (2000 * b ^ 3) ^ 2 = 4000000 * (b ^ 2) ^ 3 := by ring
        _ = 4000000 * (L : ℝ) ^ 3 := by rw [hb2]
        _ ≤ n := hcube
    exact (pow_le_pow_iff_left₀ (by positivity) ha0.le (by norm_num)).mp this
  calc 2 * Real.sqrt ((n : ℝ) - 1) * Real.log ((n : ℝ) - 1) ≤ 2 * a * L :=
        mul_le_mul (by linarith) hlogx hlog0 (by positivity)
    _ ≤ 0.001 * n / b := by
        rw [le_div_iff₀ hb0, ← ha2, ← hb2]
        nlinarith [mul_le_mul_of_nonneg_left hab (by positivity : (0 : ℝ) ≤ a)]

/-! ### Theorem G -/

/-- **Theorem G** (D5, Section `sec:res-main`), with `L = L(n) = Nat.size n` (the number of binary
digits of `n ≥ 1`): there is `L₀` such that for every `n` with `L ≥ L₀`,
`Σ_{p ≤ n prime, |s(p) - s(n-p)| ≤ 1} log p ≥ n/(10√L)`; in particular `n = p + m` with `p` prime,
`m ≥ 1` and `|s(p) - s(m)| ≤ 1`, and there are at least `n/(7 L^{3/2})` such primes. -/
def TheoremG : Prop :=
  ∃ L₀ : ℕ, ∀ n : ℕ, L₀ ≤ n.size →
    (n : ℝ) / (10 * Real.sqrt n.size) ≤
        ∑ p ∈ (range (n + 1)).filter (fun p => p.Prime ∧ |(s p : ℤ) - s (n - p)| ≤ 1),
          Real.log p ∧
      (∃ p m : ℕ, p.Prime ∧ 1 ≤ m ∧ p + m = n ∧ |(s p : ℤ) - s m| ≤ 1) ∧
      (n : ℝ) / (7 * (n.size : ℝ) ^ ((3 : ℝ) / 2)) ≤
        (((range (n + 1)).filter (fun p => p.Prime ∧ |(s p : ℤ) - s (n - p)| ≤ 1)).card : ℝ)

/-- `Nat.size n = ⌊log₂ n⌋ + 1` for `n ≥ 1`: `L(n)` of the paper. -/
theorem size_eq_log {n : ℕ} (hn : 1 ≤ n) : n.size = Nat.log 2 n + 1 := by
  apply le_antisymm
  · rw [Nat.size_le]; exact Nat.lt_pow_succ_log_self (by norm_num) n
  · exact Nat.lt_size.mpr (Nat.pow_log_le_self 2 (by omega))

/-- **Theorem G from Proposition F at `K₂ = 210`.** Paper: D5 §6 (`sec:G`), Theorem G.
Hypothesis: `PropFAt C₂ 210` (Proposition F, (F1)–(F4), for `K₂ = 210`, with any constant `C₂`).
Proposition B enters through `UstarFinal.propB` (Theorem U*, proved). Covered: the full statement of
Theorem G including both "in particular" clauses; `L₀` is not explicit, as in the paper. -/
theorem theoremG_of_PropFAt {C₂ : ℝ} (hF : PropFAt C₂ 210) : TheoremG := by
  obtain ⟨L₁, hL₁⟩ := hF
  have ev : ∀ᶠ L : ℕ in Filter.atTop, L₁ ≤ L ∧ 14136000 ≤ L ∧
      Real.log L ^ 2 / L < 1e-13 ∧ Real.log L ^ 3 / L < 1 / 16 ∧
      (L : ℝ) ^ 3 / 2 ^ L < 1 / 8000000 :=
    (Filter.eventually_ge_atTop L₁).and ((Filter.eventually_ge_atTop 14136000).and
      ((eventually_log_pow_div 2 (by norm_num)).and ((eventually_log_pow_div 3 (by norm_num)).and
        (eventually_pow_div_two_pow (by norm_num)))))
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 ev
  refine ⟨L₀, fun n hn => ?_⟩
  obtain ⟨h1, hbig, hA, hB, hC⟩ := hL₀ _ hn
  set L := n.size with hLdef
  obtain ⟨hF1, hF2, hF3, hF4⟩ := hL₁ L h1
  obtain ⟨hη, hell, hη3, hM⟩ := large_L (by omega) hA hB hbig
  have hpow : 2 ^ (L - 1) ≤ n := two_pow_pred_le_size (by omega)
  have hpowr : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast hpow
  have h2L : (2 : ℝ) ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
  have hcube : 4000000 * (L : ℝ) ^ 3 ≤ n := by
    rw [div_lt_iff₀ (by positivity)] at hC
    linarith
  have h900 : 900 ≤ n := by
    have : 2 ^ 10 ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hmain := core hF1 hF2 hF3 hF4 (by omega) hη hell hη3 hM (pp_bound h900 hcube)
  have hLr : (1 : ℝ) ≤ L := by have : 1 ≤ L := by omega
                               exact_mod_cast this
  have hsqL : 0 < Real.sqrt L := Real.sqrt_pos.mpr (by linarith)
  have hnpos : (0 : ℝ) < n := by have : (900 : ℝ) ≤ n := by exact_mod_cast h900
                                 linarith
  have hsub : (range n).filter (fun u => u.Prime ∧ |Dz n u| ≤ 1) ⊆
      (range (n + 1)).filter (fun p => p.Prime ∧ |(s p : ℤ) - s (n - p)| ≤ 1) := by
    intro u hu
    simp only [mem_filter, mem_range] at hu ⊢
    exact ⟨by omega, hu.2.1, hu.2.2⟩
  have hsum := hmain.trans (sum_le_sum_of_subset_of_nonneg hsub
    (fun u _ _ => Real.log_natCast_nonneg u))
  refine ⟨hsum, ?_, ?_⟩
  · -- a prime `p < n`
    have hpos : 0 < ∑ u ∈ range n with u.Prime ∧ |Dz n u| ≤ 1, Real.log u :=
      lt_of_lt_of_le (by positivity) hmain
    obtain ⟨p, hp⟩ := Finset.nonempty_of_sum_ne_zero hpos.ne'
    simp only [mem_filter, mem_range] at hp
    exact ⟨p, n - p, hp.2.1, by omega, by omega, hp.2.2⟩
  · -- the number of primes
    set S := (range (n + 1)).filter (fun p => p.Prime ∧ |(s p : ℤ) - s (n - p)| ≤ 1)
    have hle : ∑ p ∈ S, Real.log p ≤ S.card • Real.log n := by
      apply sum_le_card_nsmul
      intro p hp
      simp only [S, mem_filter, mem_range] at hp
      exact Real.log_le_log (by exact_mod_cast hp.2.1.pos) (by exact_mod_cast (by omega : p ≤ n))
    rw [nsmul_eq_mul] at hle
    have hlogn : Real.log n ≤ 0.7 * L := by
      have hnlt : (n : ℝ) < 2 ^ L := by exact_mod_cast Nat.lt_size_self n
      have := Real.log_le_log hnpos hnlt.le
      rw [Real.log_pow] at this
      have := Real.log_two_lt_d9
      nlinarith
    have h32 : (L : ℝ) ^ ((3 : ℝ) / 2) = L * Real.sqrt L := by
      rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
        Real.rpow_add (by linarith), Real.rpow_one]
    rw [h32, div_le_iff₀ (by positivity)]
    have hc0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have key : (n : ℝ) / (10 * Real.sqrt L) ≤ S.card * (0.7 * L) :=
      hsum.trans (hle.trans (mul_le_mul_of_nonneg_left hlogn hc0))
    rw [div_le_iff₀ (by positivity)] at key
    nlinarith

/-- **Theorem G** (D5, §6), from Proposition F as printed (`PropF C₂`: every `K₂ > 0`); only
`K₂ = 210` is used. -/
theorem theoremG {C₂ : ℝ} (hF : PropF C₂) : TheoremG :=
  theoremG_of_PropFAt (hF 210 (by norm_num))

end DigitSums.D5TheoremG

#print axioms DigitSums.D5TheoremG.theoremG
#print axioms DigitSums.D5TheoremG.theoremG_of_PropFAt
#print axioms DigitSums.D5TheoremG.core
#print axioms DigitSums.D5TheoremG.Wsum_eq_integral
