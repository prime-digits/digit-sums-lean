import DigitSums.H4P.HL.D.G9_MainL2
import DigitSums.H4P.HL.D.Case2_CharExpand2
import DigitSums.H4P.HL.D.G11_MeanSquare
import DigitSums.H4P.HL.C2.harvest.GRHForms


/-!
# Node G11 (Case 2 of `lem:grh-L2`, v7.1 l.265–268): components of the proof of
`Case2.G11_ShortMeanSquare` under GRH

STATUS: the components of G11. The node is assembled in `D/G11_Assembly.lean`
(`G11A.g11`) from GRH, `Inputs.RvM_LocalCount` and MV07 Thm 12.12 (`D/Inputs_MV1212.lean`).
The provisional `Inputs.ExplicitFormulaKept` defined below is superseded and used by no theorem
in the final chain.

Route (differs from the paper's l.267 in avoiding the `u`-derivative of `b_γ`):
for `u ∈ [k, k+1)`, `Δ_k = ψ(u+h,χ) − ψ(u,χ) − 1_{r=1}h` (exact: `ψ` is a step function and `h`
is an integer, `psi_diff`), and the explicit formula at `u`, `u+h` with `T = ⌊X⌋` gives
(`window_decomp`) `Δ_k = −∫_u^{u+h} F − A(u+h) + A(u) + E(u)`, where, with `Y = X/h`,
* `F(t) = ∑_{|γ| ≤ Y} m_ρ t^{ρ−1}` (low zeros, `((u+h)^ρ − u^ρ)/ρ = ∫_u^{u+h} t^{ρ−1}`, `b_eq_int`),
* `A(t) = ∑_{Y < |γ| < T} m_ρ t^ρ/ρ` (high zeros),
* `E(u)` the explicit-formula remainders and `κ log((u+h)/u)`; `b(χ)` cancels.
Then `|∫_u^{u+h} F|² ≤ h ∫_u^{u+h} |F|²` (`cs_int`), summed over `k` by `window_sum`; and on
`Re ρ = 1/2`, `|F(t)|² = t⁻¹|S_m(log t)|²`, `|A(t)|² = t|S_{m/ρ}(log t)|²` (`normF`, `normA`), so
after `t = e^v` (`log_subst`) both reduce to `∫ |∑ c_ρ e^{iγv}|² dv` over a `v`-interval of length
`≤ 2`, bounded by `expand_sq` + `osc_kernel` (amplitude `1`, no Lipschitz term) and the shell count
(`S_ms2`, `pair_bound`, `shellZ`, `intS`, `intF`):
`∫ |∑ m_ρ a_ρ e^{iγv}|² ≪ ℓ² ∑ m_ρ |a_ρ|²`, `ℓ ≍ L`.
Totals: low `≪ h² · (X/h) L · L²`, high `≪ X² · (h/X) L² · L²` (using `|ρ|⁻² ≤ (Y max(⌊|γ|⌋,1))⁻¹`
and `shellZ` at `γ = 0`), error `≪ X L⁴`: `∑_k |Δ_k|² ≪ X h L⁴`.

On the paper's remainder claim (l.266): the error enters as `X · (sup |E|)²`. With the remainder
`x T⁻¹ log²(qxT) + log x` (the form with the lower-order terms `−(1−a) log x − b(χ) + …` kept
explicit; they cancel or are `O(1)` in the difference `ψ(u+h,χ) − ψ(u,χ)`), at `T ≍ X` this is
`X L⁴ ≤ X h L⁴`: fine for every `h ≥ 1`. With the simplified remainder
`x T⁻¹ log²(qxT) + x^{1/4} log x` (absorbing `b(χ)` and the zeros with `|γ| < 1`), the error is
`X · X^{1/2} L²`, which is `≪ X h L⁴` only for `h ≫ X^{1/2} L^{-2}`; no choice of `T` helps (the
`x^{1/4}` term does not depend on `T`), and `LiftMeanSquare` needs `h` down to `X^δ L^{-K}`. So the
paper's citation is adequate only if it points to the un-simplified display; the input
`Inputs.ExplicitFormulaKept` is stated in that form.
-/

open MeasureTheory Set Complex
open H4P.SpecHL
open scoped Real

namespace H4P.HL.D.G11P

open H4P.HL.D.Case1

/-- `S_c(v) = ∑_{ρ ∈ Z} c_ρ e^{i γ_ρ v}`. -/
noncomputable def S (Z : Finset ℂ) (c : ℂ → ℂ) (v : ℝ) : ℂ :=
  ∑ ρ ∈ Z, c ρ * Complex.exp (((ρ.im * v : ℝ) : ℂ) * I)

lemma S_cont (Z : Finset ℂ) (c : ℂ → ℂ) : Continuous (S Z c) := by unfold S; fun_prop

/-- **Mean square of a zero exponential sum on a unit `v`-interval** (`expand_sq` + `osc_kernel`
with amplitude `1`). -/
theorem S_ms (Z : Finset ℂ) (c : ℂ → ℂ) {α β : ℝ} (hαβ : α ≤ β) (hℓ : β - α ≤ 1) :
    ∫ v in α..β, ‖S Z c v‖ ^ 2 ≤
      ∑ ρ ∈ Z, ∑ ρ' ∈ Z, ‖c ρ‖ * ‖c ρ'‖ * (π / max (⌊|ρ.im - ρ'.im|⌋₊ : ℝ) 1) := by
  have hf : ∀ ρ : ℂ, Continuous (fun v : ℝ => c ρ * Complex.exp (((ρ.im * v : ℝ) : ℂ) * I)) :=
    fun ρ => by fun_prop
  refine (expand_sq Z (fun ρ v => c ρ * Complex.exp (((ρ.im * v : ℝ) : ℂ) * I)) hf hαβ).trans ?_
  apply Finset.sum_le_sum; intro ρ _; apply Finset.sum_le_sum; intro ρ' _
  have key : ∀ v : ℝ, c ρ * Complex.exp (((ρ.im * v : ℝ) : ℂ) * I) *
      (starRingEnd ℂ) (c ρ' * Complex.exp (((ρ'.im * v : ℝ) : ℂ) * I)) =
      (c ρ * (starRingEnd ℂ) (c ρ')) * (ph (ρ'.im - ρ.im) v * (fun _ => (1 : ℂ)) v) := by
    intro v
    rw [map_mul, ← Complex.exp_conj]
    unfold ph
    have : (starRingEnd ℂ) (((ρ'.im * v : ℝ) : ℂ) * I) = -(((ρ'.im * v : ℝ) : ℂ) * I) := by
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [this]
    have e2 : -(((ρ'.im - ρ.im : ℝ) : ℂ) * (v : ℂ)) * I =
        ((ρ.im * v : ℝ) : ℂ) * I + -(((ρ'.im * v : ℝ) : ℂ) * I) := by push_cast; ring
    rw [e2, Complex.exp_add]; ring
  simp_rw [key]
  rw [intervalIntegral.integral_const_mul, norm_mul, norm_mul (c ρ), Complex.norm_conj]
  have hk := osc_kernel (fun _ => (1 : ℂ)) continuous_const (fun _ => by simp) hαβ hℓ le_rfl
    (fun u v _ _ => by simp) (ρ'.im - ρ.im)
  rw [abs_sub_comm] at hk
  have e3 : π * (1 + (β - α) * 0) / max (⌊|ρ.im - ρ'.im|⌋₊ : ℝ) 1 =
      π / max (⌊|ρ.im - ρ'.im|⌋₊ : ℝ) 1 := by ring
  rw [e3] at hk
  exact mul_le_mul_of_nonneg_left hk (by positivity)

/-- The same on an interval of length `≤ 2`. -/
theorem S_ms2 (Z : Finset ℂ) (c : ℂ → ℂ) {α β : ℝ} (hαβ : α ≤ β) (hℓ : β - α ≤ 2) :
    ∫ v in α..β, ‖S Z c v‖ ^ 2 ≤
      2 * ∑ ρ ∈ Z, ∑ ρ' ∈ Z, ‖c ρ‖ * ‖c ρ'‖ * (π / max (⌊|ρ.im - ρ'.im|⌋₊ : ℝ) 1) := by
  have hi : ∀ a b, IntervalIntegrable (fun v => ‖S Z c v‖ ^ 2) volume a b := fun a b =>
    ((S_cont Z c).norm.pow 2).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi α ((α + β) / 2)) (hi _ β)]
  have h1 := S_ms Z c (show α ≤ (α + β) / 2 by linarith) (by linarith)
  have h2 := S_ms Z c (show (α + β) / 2 ≤ β by linarith) (by linarith)
  linarith

/-- **Diagonalisation of the pair sum** (`|a||a'| ≤ (|a|² + |a'|²)/2`, symmetric kernel). -/
theorem pair_bound (Z : Finset ℂ) (m : ℂ → ℝ) (hm : ∀ ρ, 0 ≤ m ρ) (a : ℂ → ℂ)
    (K : ℂ → ℂ → ℝ) (hK0 : ∀ ρ ρ', 0 ≤ K ρ ρ') (hKs : ∀ ρ ρ', K ρ ρ' = K ρ' ρ) (M : ℝ)
    (hM : ∀ ρ ∈ Z, ∑ ρ' ∈ Z, m ρ' * K ρ ρ' ≤ M) :
    ∑ ρ ∈ Z, ∑ ρ' ∈ Z, ‖(m ρ : ℂ) * a ρ‖ * ‖(m ρ' : ℂ) * a ρ'‖ * K ρ ρ' ≤
      M * ∑ ρ ∈ Z, m ρ * ‖a ρ‖ ^ 2 := by
  set g : ℂ → ℂ → ℝ := fun x y => m x * ‖a x‖ ^ 2 * (m y * K x y) / 2 with hg
  have hterm : ∀ ρ ρ', ‖(m ρ : ℂ) * a ρ‖ * ‖(m ρ' : ℂ) * a ρ'‖ * K ρ ρ' ≤ g ρ ρ' + g ρ' ρ := by
    intro ρ ρ'
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hm ρ),
      Real.norm_of_nonneg (hm ρ'), hg]
    simp only
    rw [hKs ρ' ρ]
    have h2 : ‖a ρ‖ * ‖a ρ'‖ ≤ (‖a ρ‖ ^ 2 + ‖a ρ'‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖a ρ‖ - ‖a ρ'‖)]
    have hmK : 0 ≤ m ρ * m ρ' * K ρ ρ' := mul_nonneg (mul_nonneg (hm ρ) (hm ρ')) (hK0 ρ ρ')
    nlinarith [mul_le_mul_of_nonneg_left h2 hmK]
  have hfirst : ∑ ρ ∈ Z, ∑ ρ' ∈ Z, g ρ ρ' ≤ M / 2 * ∑ ρ ∈ Z, m ρ * ‖a ρ‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro ρ hρ
    have : ∑ ρ' ∈ Z, g ρ ρ' = m ρ * ‖a ρ‖ ^ 2 / 2 * ∑ ρ' ∈ Z, m ρ' * K ρ ρ' := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ρ' _; rw [hg]; ring
    rw [this]
    have h0 : 0 ≤ m ρ * ‖a ρ‖ ^ 2 / 2 := by have := hm ρ; positivity
    nlinarith [mul_le_mul_of_nonneg_left (hM ρ hρ) h0]
  have hsecond : ∑ ρ ∈ Z, ∑ ρ' ∈ Z, g ρ' ρ = ∑ ρ ∈ Z, ∑ ρ' ∈ Z, g ρ ρ' := Finset.sum_comm
  calc ∑ ρ ∈ Z, ∑ ρ' ∈ Z, ‖(m ρ : ℂ) * a ρ‖ * ‖(m ρ' : ℂ) * a ρ'‖ * K ρ ρ'
      ≤ ∑ ρ ∈ Z, ∑ ρ' ∈ Z, (g ρ ρ' + g ρ' ρ) :=
        Finset.sum_le_sum fun ρ _ => Finset.sum_le_sum fun ρ' _ => hterm ρ ρ'
    _ = ∑ ρ ∈ Z, ∑ ρ' ∈ Z, g ρ ρ' + ∑ ρ ∈ Z, ∑ ρ' ∈ Z, g ρ' ρ := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro ρ _
        rw [Finset.sum_add_distrib]
    _ ≤ M * ∑ ρ ∈ Z, m ρ * ‖a ρ‖ ^ 2 := by rw [hsecond]; linarith

/-! ### Zero sets and the shell count -/

/-- The nontrivial zeros with `|Im ρ| < T`. -/
def Zt {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (T : ℝ) : Set ℂ :=
  {ρ | ρ ∈ NTZ χ ∧ |ρ.im| < T}

lemma Zt_finite (hR : Inputs.RvM_LocalCount) {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (T : ℝ) : (Zt χ T).Finite := by
  obtain ⟨C, _, hC⟩ := rvm_window hR
  by_cases hT : 0 ≤ T
  · exact (hC r χ hχ 0 T hT).1.subset (fun ρ hρ => ⟨hρ.1, by rw [sub_zero]; exact hρ.2.le⟩)
  · exact Set.finite_empty.subset (fun ρ hρ => by
      have := abs_nonneg ρ.im; have := hρ.2; exact absurd (by linarith : (0:ℝ) ≤ T) hT)

/-- `shell_sum` specialised to zeros of height `< T` and a centre `|γ| ≤ T`. -/
theorem shellZ (hR : Inputs.RvM_LocalCount) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ.IsPrimitive → ∀ T : ℝ, 0 ≤ T →
      ∀ Z : Finset ℂ, (∀ ρ ∈ Z, ρ ∈ NTZ χ ∧ |ρ.im| < T) → ∀ γ : ℝ, |γ| ≤ T →
        ∑ ρ ∈ Z, (mult χ ρ : ℝ) / max (⌊|γ - ρ.im|⌋₊ : ℝ) 1 ≤
          C * Real.log (r * (3 * T + 2)) * (2 + Real.log (⌊2 * T⌋₊ : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := shell_sum hR
  refine ⟨C, hC0, fun r _ χ hχ T hT Z hZ γ hγ => ?_⟩
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
  apply hC r χ hχ Z (fun ρ hρ => (hZ ρ hρ).1) γ _ ⌊2 * T⌋₊
  · intro ρ hρ
    apply Nat.floor_le_floor
    have := (hZ ρ hρ).2
    calc |γ - ρ.im| ≤ |γ| + |ρ.im| := abs_sub _ _
      _ ≤ 2 * T := by linarith
  · intro k hk
    have hk' : (k : ℝ) ≤ 2 * T :=
      (Nat.cast_le (α := ℝ) |>.mpr hk).trans (Nat.floor_le (by linarith))
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    constructor
    · apply Real.log_le_log (by have := abs_nonneg (γ + k); positivity)
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have := abs_add_le γ (k : ℝ); rw [abs_of_nonneg hk0] at this; linarith
    · apply Real.log_le_log (by have := abs_nonneg (γ - k); positivity)
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have := abs_sub γ (k : ℝ); rw [abs_of_nonneg hk0] at this; linarith

/-! ### Pointwise identities on `Re ρ = 1/2` -/

lemma cpow_eq_exp {t : ℝ} (ht : 0 < t) (s : ℂ) :
    (t : ℂ) ^ s = Complex.exp (s * (Real.log t : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast ht.ne'), ← Complex.ofReal_log ht.le, mul_comm]

lemma sum_exp_eq (Z : Finset ℂ) (hZ : ∀ ρ ∈ Z, ρ.re = 1 / 2) (c : ℂ → ℂ) (σ L : ℝ) :
    ∑ ρ ∈ Z, c ρ * Complex.exp ((ρ + σ) * (L : ℂ)) =
      (Real.exp ((1 / 2 + σ) * L) : ℂ) * S Z c L := by
  unfold S; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ρ hρ
  have : (ρ + σ) * (L : ℂ) = (((1 / 2 + σ) * L : ℝ) : ℂ) + ((ρ.im * L : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [hZ ρ hρ]
  rw [this, Complex.exp_add, Complex.ofReal_exp]; ring

lemma norm_sq_exp_mul (a : ℝ) (z : ℂ) :
    ‖(Real.exp a : ℂ) * z‖ ^ 2 = Real.exp (2 * a) * ‖z‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos a).le, mul_pow,
    show 2 * a = a + a by ring, Real.exp_add]; ring

/-- `F(t) = ∑ m_ρ t^{ρ−1}`: `|F(t)|² = t⁻¹ |S_m(log t)|²`. -/
lemma normF {t : ℝ} (ht : 0 < t) (Z : Finset ℂ) (hZ : ∀ ρ ∈ Z, ρ.re = 1 / 2) (c : ℂ → ℂ) :
    ‖∑ ρ ∈ Z, c ρ * (t : ℂ) ^ (ρ - 1)‖ ^ 2 = ‖S Z c (Real.log t)‖ ^ 2 * t⁻¹ := by
  have : ∑ ρ ∈ Z, c ρ * (t : ℂ) ^ (ρ - 1) =
      ∑ ρ ∈ Z, c ρ * Complex.exp ((ρ + ((-1 : ℝ) : ℂ)) * (Real.log t : ℂ)) := by
    apply Finset.sum_congr rfl; intro ρ _; rw [cpow_eq_exp ht]; push_cast; ring_nf
  rw [this, sum_exp_eq Z hZ, norm_sq_exp_mul,
    show 2 * ((1 / 2 + -1) * Real.log t) = -Real.log t by ring, Real.exp_neg, Real.exp_log ht]
  ring

/-- `A(t) = ∑ c_ρ t^ρ`: `|A(t)|² = t |S_c(log t)|²`. -/
lemma normA {t : ℝ} (ht : 0 < t) (Z : Finset ℂ) (hZ : ∀ ρ ∈ Z, ρ.re = 1 / 2) (c : ℂ → ℂ) :
    ‖∑ ρ ∈ Z, c ρ * (t : ℂ) ^ ρ‖ ^ 2 = t * ‖S Z c (Real.log t)‖ ^ 2 := by
  have : ∑ ρ ∈ Z, c ρ * (t : ℂ) ^ ρ =
      ∑ ρ ∈ Z, c ρ * Complex.exp ((ρ + ((0 : ℝ) : ℂ)) * (Real.log t : ℂ)) := by
    apply Finset.sum_congr rfl; intro ρ _; rw [cpow_eq_exp ht]; push_cast; ring_nf
  rw [this, sum_exp_eq Z hZ, norm_sq_exp_mul,
    show 2 * ((1 / 2 + 0) * Real.log t) = Real.log t by ring, Real.exp_log ht]

/-! ### Real-variable tools -/

/-- Substitution `t = e^v`. -/
lemma log_subst (g : ℝ → ℝ) (hg : Continuous g) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, g (Real.log t) * t⁻¹ = ∫ v in Real.log a..Real.log b, g v := by
  have := intervalIntegral.integral_comp_mul_deriv (a := a) (b := b) (f := Real.log)
    (f' := fun t => t⁻¹) (g := g) ?_ ?_ hg
  · simpa using this
  · intro x hx; rw [uIcc_of_le hab] at hx; exact Real.hasDerivAt_log (by linarith [hx.1])
  · exact continuousOn_inv₀.mono (fun x hx => by
      rw [uIcc_of_le hab] at hx; exact ne_of_gt (by linarith [hx.1]))

/-- Cauchy–Schwarz on an interval. -/
lemma cs_int (f : ℝ → ℂ) {u w : ℝ} (huw : u < w) (hf : ContinuousOn f (Icc u w)) :
    ‖∫ t in u..w, f t‖ ^ 2 ≤ (w - u) * ∫ t in u..w, ‖f t‖ ^ 2 := by
  have hd : 0 < w - u := by linarith
  have hU : uIcc u w = Icc u w := uIcc_of_le huw.le
  have hi1 : IntervalIntegrable (fun t => ‖f t‖) volume u w :=
    (hf.norm).intervalIntegrable_of_Icc huw.le
  have hi2 : IntervalIntegrable (fun t => ‖f t‖ ^ 2) volume u w :=
    (hf.norm.pow 2).intervalIntegrable_of_Icc huw.le
  set I1 := ∫ t in u..w, ‖f t‖ with hI1d
  set I2 := ∫ t in u..w, ‖f t‖ ^ 2 with hI2d
  set c := I1 / (w - u) with hc
  have h0 : 0 ≤ ∫ t in u..w, (‖f t‖ - c) ^ 2 :=
    intervalIntegral.integral_nonneg huw.le (fun _ _ => sq_nonneg _)
  have hexp : ∫ t in u..w, (‖f t‖ - c) ^ 2 = I2 - 2 * c * I1 + c ^ 2 * (w - u) := by
    have e : ∀ t, (‖f t‖ - c) ^ 2 = (‖f t‖ ^ 2 - (2 * c) * ‖f t‖) + c ^ 2 := fun t => by ring
    simp_rw [e]
    rw [intervalIntegral.integral_add (hi2.sub (hi1.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hi2 (hi1.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp only [smul_eq_mul]; ring
  have hnorm : ‖∫ t in u..w, f t‖ ≤ I1 := intervalIntegral.norm_integral_le_integral_norm huw.le
  have e2 : 2 * c * I1 - c ^ 2 * (w - u) = I1 ^ 2 / (w - u) := by
    rw [hc]; field_simp; ring
  have h3 : I1 ^ 2 / (w - u) ≤ I2 := by linarith
  have h4 : I1 ^ 2 ≤ (w - u) * I2 := by
    rw [div_le_iff₀ hd] at h3; linarith
  calc ‖∫ t in u..w, f t‖ ^ 2 ≤ I1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ _ := h4

/-- `((u+h)^ρ − u^ρ)/ρ = ∫_u^{u+h} t^{ρ−1} dt`. -/
lemma b_eq_int (ρ : ℂ) (hρ : 0 < ρ.re) (u w : ℝ) :
    (((w : ℝ) : ℂ) ^ ρ - (u : ℂ) ^ ρ) / ρ = ∫ t in u..w, (t : ℂ) ^ (ρ - 1) := by
  rw [integral_cpow (Or.inl (by simp; linarith))]; simp

/-- **Window sum.** `∑_{a ≤ k < b} ∫_k^{k+h+1} φ ≤ (h+1) ∫_a^{b+h} φ` for `φ ≥ 0`. -/
lemma window_sum (φ : ℝ → ℝ) (a b h : ℕ) (hab : a ≤ b) (hφ : ContinuousOn φ (Icc (a : ℝ) (b + h)))
    (hφ0 : ∀ t ∈ Icc (a : ℝ) (b + h), 0 ≤ φ t) :
    ∑ k ∈ Finset.Ico a b, ∫ t in (k : ℝ)..(k + h + 1 : ℝ), φ t ≤
      (h + 1) * ∫ t in (a : ℝ)..(b + h : ℝ), φ t := by
  have hii : ∀ x y : ℝ, (a : ℝ) ≤ x → x ≤ y → y ≤ b + h → IntervalIntegrable φ volume x y :=
    fun x y hx hxy hy => (hφ.mono (Icc_subset_Icc hx hy)).intervalIntegrable_of_Icc hxy
  -- split each window into unit intervals
  have hsplit : ∀ k ∈ Finset.Ico a b, ∫ t in (k : ℝ)..(k + h + 1 : ℝ), φ t =
      ∑ j ∈ Finset.range (h + 1), ∫ t in ((k + j : ℕ) : ℝ)..((k + (j + 1) : ℕ) : ℝ), φ t := by
    intro k hk
    have hk := Finset.mem_Ico.mp hk
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun j => ((k + j : ℕ) : ℝ))]
    · push_cast; ring_nf
    · intro j hj
      apply hii
      · push_cast; have : (a : ℝ) ≤ k := by exact_mod_cast hk.1
        linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
      · push_cast; linarith
      · push_cast
        have : (k : ℝ) + 1 ≤ b := by exact_mod_cast hk.2
        have : (j : ℝ) + 1 ≤ h + 1 := by exact_mod_cast hj
        linarith
  rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
  have hj : ∀ j ∈ Finset.range (h + 1),
      ∑ k ∈ Finset.Ico a b, ∫ t in ((k + j : ℕ) : ℝ)..((k + (j + 1) : ℕ) : ℝ), φ t ≤
        ∫ t in (a : ℝ)..(b + h : ℝ), φ t := by
    intro j hj
    have hj' : (j : ℝ) ≤ h := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have e : ∀ k : ℕ, ((k + (j + 1) : ℕ) : ℝ) = (((k + 1) + j : ℕ) : ℝ) := fun k => by
      push_cast; ring
    simp_rw [e]
    rw [intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun k => ((k + j : ℕ) : ℝ)) hab]
    · push_cast
      apply intervalIntegral.integral_mono_interval (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
        (by have : (a : ℝ) ≤ b := by exact_mod_cast hab
            linarith) (by linarith)
      · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
        exact Filter.Eventually.of_forall (fun t ht => hφ0 t ⟨ht.1.le, ht.2⟩)
      · exact hii _ _ le_rfl (by have : (a : ℝ) ≤ b := by exact_mod_cast hab
                                 linarith) le_rfl
    · intro k hk
      have hk := Set.mem_Ico.mp hk
      apply hii
      · push_cast; have : (a : ℝ) ≤ k := by exact_mod_cast hk.1
        linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
      · push_cast; linarith
      · push_cast
        have : (k : ℝ) + 1 ≤ b := by exact_mod_cast hk.2
        linarith
  calc ∑ j ∈ Finset.range (h + 1), ∑ k ∈ Finset.Ico a b,
        ∫ t in ((k + j : ℕ) : ℝ)..((k + (j + 1) : ℕ) : ℝ), φ t
      ≤ ∑ j ∈ Finset.range (h + 1), ∫ t in (a : ℝ)..(b + h : ℝ), φ t := Finset.sum_le_sum hj
    _ = (h + 1) * ∫ t in (a : ℝ)..(b + h : ℝ), φ t := by simp

/-! ### The pair-sum bound for zero sums of height `< T` -/

/-- `K(ρ, ρ') = π / max(⌊|γ − γ'|⌋, 1)`. -/
noncomputable def Kp (ρ ρ' : ℂ) : ℝ := π / max (⌊|ρ.im - ρ'.im|⌋₊ : ℝ) 1

/-- **Mean square of a weighted zero sum** on a `v`-interval of length `≤ 2`:
`∫ |∑_ρ m_ρ a_ρ e^{iγv}|² dv ≤ 2π C ℓ₁ ℓ₂ ∑_ρ m_ρ |a_ρ|²`. -/
theorem intS (hR : Inputs.RvM_LocalCount) : ∃ Cs : ℝ, 0 ≤ Cs ∧
    ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ.IsPrimitive → ∀ T : ℝ, 0 ≤ T →
      ∀ Z : Finset ℂ, (∀ ρ ∈ Z, ρ ∈ NTZ χ ∧ |ρ.im| < T) → ∀ (a : ℂ → ℂ) (α β : ℝ), α ≤ β →
        β - α ≤ 2 →
        ∫ v in α..β, ‖S Z (fun ρ => ((mult χ ρ : ℝ) : ℂ) * a ρ) v‖ ^ 2 ≤
          2 * (π * (Cs * Real.log (r * (3 * T + 2)) * (2 + Real.log (⌊2 * T⌋₊ : ℝ)))) *
            ∑ ρ ∈ Z, (mult χ ρ : ℝ) * ‖a ρ‖ ^ 2 := by
  obtain ⟨Cs, hCs0, hCs⟩ := shellZ hR
  refine ⟨Cs, hCs0, fun r _ χ hχ T hT Z hZ a α β hαβ hℓ => ?_⟩
  refine (S_ms2 Z _ hαβ hℓ).trans ?_
  have hpb := pair_bound Z (fun ρ => (mult χ ρ : ℝ)) (fun ρ => Nat.cast_nonneg _) a Kp
    (fun ρ ρ' => by unfold Kp; positivity) (fun ρ ρ' => by unfold Kp; rw [abs_sub_comm])
    (π * (Cs * Real.log (r * (3 * T + 2)) * (2 + Real.log (⌊2 * T⌋₊ : ℝ)))) (by
      intro ρ hρ
      have := hCs r χ hχ T hT Z hZ ρ.im (hZ ρ hρ).2.le
      have e : ∑ ρ' ∈ Z, (mult χ ρ' : ℝ) * Kp ρ ρ' =
          π * ∑ ρ' ∈ Z, (mult χ ρ' : ℝ) / max (⌊|ρ.im - ρ'.im|⌋₊ : ℝ) 1 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ρ' _; unfold Kp; ring
      rw [e]; exact mul_le_mul_of_nonneg_left this Real.pi_pos.le)
  unfold Kp at hpb
  linarith

/-! ### The explicit formula (named input) -/

/-- **Named input (not proved): truncated explicit formula for `ψ(x, χ)`, `χ` primitive, in the
form with the lower-order terms kept explicit (NOT Davenport's final simplified display).**

There is an absolute `C` such that for every primitive `χ mod r` there are constants `b = b(χ) ∈ ℂ`
and `κ = κ(χ) ∈ [0, 1]` with, for `2 ≤ T ≤ x`,
`‖ψ(x, χ) − 1_{r=1} x + ∑_{|γ|<T} m_ρ x^ρ/ρ + κ log x + b‖ ≤ C (x T⁻¹ log²(r x T) + log(r x))`.

Sources (the exact displays must be CHECKED BY THE MODERATOR against the books):
* `r ≥ 2` (`χ` non-principal primitive): H. Davenport, *Multiplicative Number Theory*, 3rd ed.
  (rev. H. L. Montgomery), GTM 74, Springer 2000, Chapter 19, the explicit formula
  `ψ(x,χ) = −∑_{|γ|<T} x^ρ/ρ − (1−a) log x − b(χ) + ∑_{m≥1} x^{a−2m}/(2m−a) + R(x,T)` with
  `R(x,T) ≪ x T⁻¹ log²(qxT) + log x · min(1, x/(T⟨x⟩))` (the form *before* `b(χ)` and the zeros
  with `|γ| < 1` are absorbed into the final `x^{1/4} log x` remainder), for `2 ≤ T ≤ x`; equivalently
  Montgomery–Vaughan, *Multiplicative Number Theory I*, CUP 2007, §12.1 (the theorem giving
  `ψ₀(x, χ)` for primitive `χ`, `q > 1`). Here `κ = 1 − a`.
* `r = 1` (`ζ`): Davenport, Chapter 17, `ψ₀(x) = x − ∑_{|γ|<T} x^ρ/ρ − log 2π − ½ log(1 − x⁻²)
  + R(x,T)`, `R ≪ x T⁻¹ log²(xT) + log x · min(1, x/(T⟨x⟩))`; Montgomery–Vaughan Theorem 12.5.
  Here `κ = 0`, `b = log 2π`.
This statement is a weakening of both: `ψ − ψ₀ ≤ log x`, `min(1, ·) ≤ 1`, the trivial-zero sum
`∑_m x^{a−2m}/(2m−a)` and `½ log(1 − x⁻²)` are `O(1)` for `x ≥ 2`, all absorbed into
`C log(rx)` (`log(rx) ≥ log 2`). It is NOT implied by the simplified Chapter 19 display with
remainder `x T⁻¹ log²(qxT) + x^{1/4} log x` (see the module note). -/
def Inputs.ExplicitFormulaKept : Prop :=
  ∃ C : ℝ, ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ.IsPrimitive →
    ∃ b : ℂ, ∃ κ : ℝ, 0 ≤ κ ∧ κ ≤ 1 ∧ ∀ x T : ℝ, 2 ≤ T → T ≤ x →
      ‖G11.psiChi χ x - (if r = 1 then (x : ℂ) else 0) + G11.zeroSum χ x T +
          ((κ * Real.log x : ℝ) : ℂ) + b‖ ≤
        C * (x / T * Real.log (r * x * T) ^ 2 + Real.log (r * x))

/-! ### Small lemmas for the assembly -/

lemma psi_diff {r : ℕ} (χ : DirichletCharacter ℂ r) {u : ℝ} (hu : 0 ≤ u) (h : ℕ) :
    G11.psiChi χ (u + h) - G11.psiChi χ u =
      ∑ n ∈ Finset.Ioc ⌊u⌋₊ (⌊u⌋₊ + h), (vM n : ℂ) * χ n := by
  unfold G11.psiChi
  rw [Nat.floor_add_natCast hu, show (1 : ℕ) = 0 + 1 from rfl, Finset.Icc_add_one_left_eq_Ioc,
    Finset.Icc_add_one_left_eq_Ioc, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le ⌊u⌋₊)
      (Nat.le_add_right ⌊u⌋₊ h)]
  ring

lemma norm4 (w x y z : ℂ) : ‖w + x + y + z‖ ^ 2 ≤ 4 * (‖w‖ ^ 2 + ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have h1 := norm_add_le (w + x + y) z
  have h2 := norm_add_le (w + x) y
  have h3 := norm_add_le w x
  have h : ‖w + x + y + z‖ ≤ ‖w‖ + ‖x‖ + ‖y‖ + ‖z‖ := by linarith
  have h0 : 0 ≤ ‖w + x + y + z‖ := norm_nonneg _
  have := pow_le_pow_left₀ h0 h 2
  nlinarith [sq_nonneg (‖w‖ - ‖x‖), sq_nonneg (‖w‖ - ‖y‖), sq_nonneg (‖w‖ - ‖z‖),
    sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖x‖ - ‖z‖), sq_nonneg (‖y‖ - ‖z‖)]

lemma cpow_contOn (Z : Finset ℂ) (c : ℂ → ℂ) (σ : ℂ) {p q : ℝ} (hp : 0 < p) :
    ContinuousOn (fun t : ℝ => ∑ ρ ∈ Z, c ρ * (t : ℂ) ^ (ρ + σ)) (Icc p q) := by
  apply continuousOn_finsetSum
  intro ρ _ t ht
  exact (continuousAt_const.mul
    (continuousAt_ofReal_cpow_const t _ (Or.inr (by linarith [ht.1])))).continuousWithinAt

lemma log_ell {B L X z : ℝ} (hB : 0 < B) (hX : 2 ≤ X) (hL : L = Real.log X) (hL1 : 1 ≤ L)
    (hz : 0 < z) (hzle : z ≤ L ^ B * (3 * X ^ 2)) : Real.log z ≤ (B + 4) * L := by
  have hXpos : 0 < X := by linarith
  have hLpos : 0 < L := by linarith
  have hLB : 0 < L ^ B := Real.rpow_pos_of_pos hLpos _
  have hlogL : Real.log L ≤ L := by have := Real.log_le_sub_one_of_pos hLpos; linarith
  have hl3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num); linarith
  calc Real.log z ≤ Real.log (L ^ B * (3 * X ^ 2)) := Real.log_le_log hz hzle
    _ = B * Real.log L + Real.log 3 + 2 * L := by
        rw [Real.log_mul hLB.ne' (by positivity), Real.log_rpow hLpos, Real.log_mul (by norm_num)
          (by positivity), Real.log_pow, hL]; push_cast; ring
    _ ≤ (B + 4) * L := by nlinarith

lemma log_ratio {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q ≤ 7 * p) :
    Real.log p ≤ Real.log q ∧ Real.log q - Real.log p ≤ 2 := by
  refine ⟨Real.log_le_log hp hpq, ?_⟩
  have h7 : (7 : ℝ) ≤ Real.exp 2 := by
    have := Real.exp_one_gt_d9
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  have hl7 : Real.log 7 ≤ 2 := (Real.log_le_iff_le_exp (by norm_num)).mpr h7
  have := Real.log_le_log (by linarith) hq
  rw [Real.log_mul (by norm_num) hp.ne'] at this
  linarith

/-- **The low-zero integral.** `∫_p^q |∑ m_ρ a_ρ t^{ρ−1}|² dt ≪ ℓ² ∑ m_ρ |a_ρ|²` for `q ≤ 7p`. -/
theorem intF (hR : Inputs.RvM_LocalCount) : ∃ Cs : ℝ, 0 ≤ Cs ∧
    ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ.IsPrimitive → ∀ T : ℝ, 0 ≤ T →
      ∀ Z : Finset ℂ, (∀ ρ ∈ Z, ρ ∈ NTZ χ ∧ |ρ.im| < T ∧ ρ.re = 1 / 2) → ∀ (a : ℂ → ℂ) (p q : ℝ),
        0 < p → p ≤ q → q ≤ 7 * p →
        (∫ t in p..q, ‖∑ ρ ∈ Z, ((mult χ ρ : ℝ) : ℂ) * a ρ * (t : ℂ) ^ (ρ - 1)‖ ^ 2 ≤
          2 * (π * (Cs * Real.log (r * (3 * T + 2)) * (2 + Real.log (⌊2 * T⌋₊ : ℝ)))) *
            ∑ ρ ∈ Z, (mult χ ρ : ℝ) * ‖a ρ‖ ^ 2) ∧
        (∫ t in p..q, ‖∑ ρ ∈ Z, ((mult χ ρ : ℝ) : ℂ) * a ρ * (t : ℂ) ^ ρ‖ ^ 2 ≤
          q ^ 2 * (2 * (π * (Cs * Real.log (r * (3 * T + 2)) * (2 + Real.log (⌊2 * T⌋₊ : ℝ)))) *
            ∑ ρ ∈ Z, (mult χ ρ : ℝ) * ‖a ρ‖ ^ 2)) := by
  obtain ⟨Cs, hCs0, hCs⟩ := intS hR
  refine ⟨Cs, hCs0, fun r _ χ hχ T hT Z hZ a p q hp hpq hq => ?_⟩
  have hZ' : ∀ ρ ∈ Z, ρ.re = 1 / 2 := fun ρ hρ => (hZ ρ hρ).2.2
  have hZ'' : ∀ ρ ∈ Z, ρ ∈ NTZ χ ∧ |ρ.im| < T := fun ρ hρ => ⟨(hZ ρ hρ).1, (hZ ρ hρ).2.1⟩
  obtain ⟨hlog1, hlog2⟩ := log_ratio hp hpq hq
  set c : ℂ → ℂ := fun ρ => ((mult χ ρ : ℝ) : ℂ) * a ρ with hc
  have hSi := hCs r χ hχ T hT Z hZ'' a _ _ hlog1 hlog2
  have hg : Continuous (fun v => ‖S Z c v‖ ^ 2) := (S_cont Z c).norm.pow 2
  have hsub := log_subst (fun v => ‖S Z c v‖ ^ 2) hg hp hpq
  have hU : ∀ t ∈ uIcc p q, 0 < t := fun t ht => by rw [uIcc_of_le hpq] at ht; linarith [ht.1]
  constructor
  · rw [intervalIntegral.integral_congr (g := fun t => ‖S Z c (Real.log t)‖ ^ 2 * t⁻¹)
      (fun t ht => normF (hU t ht) Z hZ' c), hsub]
    exact hSi
  · have hcongr : ∫ t in p..q, ‖∑ ρ ∈ Z, c ρ * (t : ℂ) ^ ρ‖ ^ 2 =
        ∫ t in p..q, t * ‖S Z c (Real.log t)‖ ^ 2 :=
      intervalIntegral.integral_congr (fun t ht => normA (hU t ht) Z hZ' c)
    rw [hcongr]
    have hcont : ContinuousOn (fun t => ‖S Z c (Real.log t)‖ ^ 2 * t⁻¹) (uIcc p q) := by
      apply ContinuousOn.mul
      · exact (hg.comp_continuousOn (Real.continuousOn_log.mono (fun t ht =>
          ne_of_gt (hU t ht))))
      · exact continuousOn_inv₀.mono (fun t ht => ne_of_gt (hU t ht))
    have hmono : ∫ t in p..q, t * ‖S Z c (Real.log t)‖ ^ 2 ≤
        ∫ t in p..q, q ^ 2 * (‖S Z c (Real.log t)‖ ^ 2 * t⁻¹) := by
      apply intervalIntegral.integral_mono_on hpq
      · apply ContinuousOn.intervalIntegrable
        exact continuousOn_id.mul (hg.comp_continuousOn (Real.continuousOn_log.mono
          (fun t ht => ne_of_gt (hU t ht))))
      · exact (hcont.const_smul (q ^ 2)).intervalIntegrable
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have h0 : 0 ≤ ‖S Z c (Real.log t)‖ ^ 2 := sq_nonneg _
        rw [show q ^ 2 * (‖S Z c (Real.log t)‖ ^ 2 * t⁻¹) =
          (q ^ 2 / t) * ‖S Z c (Real.log t)‖ ^ 2 by field_simp]
        apply mul_le_mul_of_nonneg_right _ h0
        rw [le_div_iff₀ ht0]; nlinarith [ht.2]
    refine hmono.trans ?_
    rw [intervalIntegral.integral_const_mul, hsub]
    exact mul_le_mul_of_nonneg_left hSi (sq_nonneg q)

/-! ### Assembly -/

lemma zeroSum_eq (hR : Inputs.RvM_LocalCount) {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (x T : ℝ) :
    G11.zeroSum χ x T = ∑ ρ ∈ (Zt_finite hR χ hχ T).toFinset,
      ((mult χ ρ : ℝ) : ℂ) * (x : ℂ) ^ ρ / ρ := by
  unfold G11.zeroSum
  rw [show {ρ | ρ ∈ NTZ χ ∧ |ρ.im| < T} = Zt χ T from rfl,
    finsum_mem_eq_finite_toFinset_sum _ (Zt_finite hR χ hχ T)]
  push_cast; rfl

/-- **The per-window decomposition** (explicit formula at `u` and `u + h`):
`Δ = −∫_u^{u+h} F − A(u+h) + A(u) + E(u)`. -/
lemma window_decomp {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (Zlo Zhi : Finset ℂ)
    (hlo : ∀ ρ ∈ Zlo, 0 < ρ.re ∧ ρ.re < 1) (u : ℝ) (hu : 0 < u) (h : ℕ) (ε : ℂ)
    (hε : (if r = 1 then (((u + h : ℝ)) : ℂ) else 0) - (if r = 1 then (u : ℂ) else 0) = h * ε)
    (κ : ℝ) (b ZSa ZSb : ℂ)
    (hZa : ZSa = ∑ ρ ∈ Zlo, ((mult χ ρ : ℝ) : ℂ) * (u : ℂ) ^ ρ / ρ +
        ∑ ρ ∈ Zhi, ((mult χ ρ : ℝ) : ℂ) * ρ⁻¹ * (u : ℂ) ^ ρ)
    (hZb : ZSb = ∑ ρ ∈ Zlo, ((mult χ ρ : ℝ) : ℂ) * (((u + h : ℝ)) : ℂ) ^ ρ / ρ +
        ∑ ρ ∈ Zhi, ((mult χ ρ : ℝ) : ℂ) * ρ⁻¹ * (((u + h : ℝ)) : ℂ) ^ ρ) :
    Case2.Dchi χ ε (Finset.Ioc ⌊u⌋₊ (⌊u⌋₊ + h)) =
      -(∫ t in u..(u + h), ∑ ρ ∈ Zlo, ((mult χ ρ : ℝ) : ℂ) * 1 * (t : ℂ) ^ (ρ - 1)) +
        -(∑ ρ ∈ Zhi, ((mult χ ρ : ℝ) : ℂ) * ρ⁻¹ * (((u + h : ℝ)) : ℂ) ^ ρ) +
        (∑ ρ ∈ Zhi, ((mult χ ρ : ℝ) : ℂ) * ρ⁻¹ * (u : ℂ) ^ ρ) +
        ((G11.psiChi χ (u + h) - (if r = 1 then (((u + h : ℝ)) : ℂ) else 0) + ZSb +
            ((κ * Real.log (u + h) : ℝ) : ℂ) + b) -
          (G11.psiChi χ u - (if r = 1 then (u : ℂ) else 0) + ZSa +
            ((κ * Real.log u : ℝ) : ℂ) + b) -
          ((κ * (Real.log (u + h) - Real.log u) : ℝ) : ℂ)) := by
  have hint : (∫ t in u..(u + h), ∑ ρ ∈ Zlo, ((mult χ ρ : ℝ) : ℂ) * 1 * (t : ℂ) ^ (ρ - 1)) =
      ∑ ρ ∈ Zlo, ((mult χ ρ : ℝ) : ℂ) * ((((u + h : ℝ)) : ℂ) ^ ρ - (u : ℂ) ^ ρ) / ρ := by
    rw [intervalIntegral.integral_finsetSum (fun ρ hρ =>
      (intervalIntegral.intervalIntegrable_cpow' (by simp; linarith [(hlo ρ hρ).1])).const_mul _)]
    apply Finset.sum_congr rfl; intro ρ hρ
    rw [intervalIntegral.integral_const_mul, ← b_eq_int ρ (hlo ρ hρ).1 u (u + h)]; ring
  have hD : Case2.Dchi χ ε (Finset.Ioc ⌊u⌋₊ (⌊u⌋₊ + h)) =
      (G11.psiChi χ (u + h) - G11.psiChi χ u) - h * ε := by
    unfold Case2.Dchi
    rw [Finset.sum_sub_distrib, psi_diff χ hu.le h, Finset.sum_const, Nat.card_Ioc]
    simp
  rw [hD, hint, hZa, hZb]
  have e1 : ∑ ρ ∈ Zlo, ((mult χ ρ : ℝ) : ℂ) * ((((u + h : ℝ)) : ℂ) ^ ρ - (u : ℂ) ^ ρ) / ρ =
      ∑ ρ ∈ Zlo, ((mult χ ρ : ℝ) : ℂ) * (((u + h : ℝ)) : ℂ) ^ ρ / ρ -
        ∑ ρ ∈ Zlo, ((mult χ ρ : ℝ) : ℂ) * (u : ℂ) ^ ρ / ρ := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro ρ _; ring
  rw [e1]
  push_cast at hε ⊢
  linear_combination hε

end H4P.HL.D.G11P

#print axioms H4P.HL.D.G11P.intF
#print axioms H4P.HL.D.G11P.window_decomp
#print axioms H4P.HL.D.G11P.window_sum
#print axioms H4P.HL.D.G11P.cs_int
#print axioms H4P.HL.D.G11P.log_ell
