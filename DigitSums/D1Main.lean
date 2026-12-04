import DigitSums.PaperIProp63
import DigitSums.PaperIPairing
import DigitSums.PaperILemma51

/-!
# D1 (three primes): the inputs P1, P2, P5, Lemma 6.1 (`lem:rot`), and the assembly of Theorem 1

Paper: `papers/D1-three-primes/digit_sums_three_primes.tex`, Sections 2, 4, 6, 7.

* Section 2: `P1` (Martin–Mauduit–Rivat, base `g`), `P2` (Vinogradov), `P5` (Chebyshev) as named
  `Prop`s; `P5_sq` (`Σ_{u ≤ X} Λ(u)² ≤ 0.73 X L`, proved from `P5`). FewRunsTransfer's `P1`/`P2`
  are the base-2 / exact-rational forms of Paper III and do not match D1's statements, so D1's
  forms are stated here.
* Section 4: `eq_middle` (display `eq:middle`, from `eq:trunc`).
* Section 6: `lemma61_i`, `lemma61_ii` (from `P2` and `P5`, via `claim1`, `DigitSums.pairing`,
  `Js_eq_integral`, `integral_normSq_SA`, `norm_integral_triple_le`), `lemma61_iii`.
* Section 7: `section7_explicit`, `thm_main_explicit` (display `eq:explicit`, using
  `DigitSums.prop63` for every `β ∈ 𝒞` through `Prop63Data`), `explicit_le_shape`, `thm_main`.
Taken as hypotheses of `thm_main`: `eq:reduced` (its proof uses P1, P5 and the detection
integral), the objects and conclusions of Lemmas 5.1 and 6.2 (in `Prop63Data`), the tail identity
of Section 7, and the parameter conditions (C3), (C4).
-/

namespace DigitSums.D1Main

open Finset Real ArithmeticFunction DigitSums
open scoped Interval

/-- The digit sum `s_g(u)` in base `g`. -/
def sg (g u : ℕ) : ℕ := (Nat.digits g u).sum


/-! ## Section 2: the inputs P1, P2, P5

The paper states P1, P2 for real `x ≥ 2` and sums over `u ≤ x`; we state them for natural `x ≥ 2`
(the sum over `u ≤ x` only depends on `⌊x⌋`, and the paper notes that the right side of P1 is
non-decreasing in `x`; the right side of P2 is also non-decreasing in `x`, so the two forms are
equivalent). -/

/-- **P1** with the constants `K`, `c` for the base `g`. -/
def P1K (g : ℕ) (K c : ℝ) : Prop :=
  ∀ γ θ : ℝ, ∀ x : ℕ, 2 ≤ x →
    ‖∑ u ∈ Icc 1 x, (Λ u : ℂ) * ee (γ * sg g u + θ * u)‖ ≤
      K * Real.log x ^ 4 * (x : ℝ) ^ (1 - c * dnorm (((g : ℝ) - 1) * γ) ^ 2)

/-- **P1** (Martin, Mauduit, Rivat [MMR14, Théorème 1] for `f = γ s_g`; also [MMR19, Théorème A,
formula (14)]). Paper, Section 2: "For each base `g` there are `K(g) ≥ 1` and `c(g) ∈ (0,1]` such
that for all `x ≥ 2` and all real `γ, θ`,
`|Σ_{u ≤ x} Λ(u) e(γ s_g(u) + θ u)| ≤ K(g) (log x)^4 x^{1 - c(g) ‖(g-1)γ‖²}`." -/
def P1 (g : ℕ) : Prop := ∃ K c : ℝ, 1 ≤ K ∧ 0 < c ∧ c ≤ 1 ∧ P1K g K c

/-- **P2** with the constant `C₂`. -/
def P2K (C₂ : ℝ) : Prop :=
  ∀ θ : ℝ, ∀ a : ℤ, ∀ q : ℕ, 1 ≤ q → IsCoprime a (q : ℤ) → |θ - a / q| ≤ 1 / (q : ℝ) ^ 2 →
    ∀ x : ℕ, 2 ≤ x →
      ‖∑ u ∈ Icc 1 x, (Λ u : ℂ) * ee (θ * u)‖ ≤
        C₂ * Real.log x ^ 4 * (x / Real.sqrt q + (x : ℝ) ^ (4 / 5 : ℝ) + Real.sqrt x * Real.sqrt q)

/-- **P2** (Vinogradov; [D, Ch. 25]). Paper, Section 2: "If `(a,q) = 1`, `|θ - a/q| ≤ q^{-2}` and
`x ≥ 2`, then `|S_x(θ)| ≤ C₂ (log x)^4 (x q^{-1/2} + x^{4/5} + x^{1/2} q^{1/2})`", with
`S_x(θ) = Σ_{u ≤ x} Λ(u) e(θ u)`. -/
def P2 : Prop := ∃ C₂ : ℝ, 0 ≤ C₂ ∧ P2K C₂

/-- **P5** (Chebyshev; Rosser–Schoenfeld [RS]). Paper, Section 2: "`Σ_{u ≤ x} Λ(u) ≤ 1.04 x`". -/
def P5 : Prop := ∀ x : ℕ, ∑ u ∈ Icc 1 x, Λ u ≤ 1.04 * x

/-- `L = ⌊log₂ X⌋ + 1` for a natural `X ≥ 1`. -/
def Lof (X : ℕ) : ℕ := Nat.log 2 X + 1

theorem log_lt_L_mul_log_two {X : ℕ} (hX : 1 ≤ X) : Real.log X < Lof X * Real.log 2 := by
  have h1 : X < 2 ^ Lof X := Nat.lt_pow_succ_log_self (by norm_num) X
  have h2 : (X : ℝ) < 2 ^ Lof X := by exact_mod_cast h1
  rw [← Real.log_pow]
  exact Real.log_lt_log (by exact_mod_cast hX) h2

/-- `log X < 0.7 L` (and so `log X ≤ L`). -/
theorem log_le_L {X : ℕ} (hX : 1 ≤ X) : Real.log X ≤ 0.6932 * Lof X := by
  have h := log_lt_L_mul_log_two hX
  have h2 := Real.log_two_lt_d9
  have hL : (0 : ℝ) ≤ Lof X := Nat.cast_nonneg _
  nlinarith

/-- **P5, second half**: `Σ_{u ≤ X} Λ(u)² ≤ 0.73 X L` (paper, Section 2, P5: "hence"). -/
theorem P5_sq (h5 : P5) {X : ℕ} (hX : 1 ≤ X) :
    ∑ u ∈ Icc 1 X, Λ u ^ 2 ≤ 0.73 * X * Lof X := by
  have hlog : ∀ u ∈ Icc 1 X, Λ u ≤ Real.log X := by
    intro u hu
    rw [mem_Icc] at hu
    exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hu.1) (by exact_mod_cast hu.2))
  have h1 : ∑ u ∈ Icc 1 X, Λ u ^ 2 ≤ ∑ u ∈ Icc 1 X, Real.log X * Λ u :=
    sum_le_sum fun u hu => by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hlog u hu) vonMangoldt_nonneg
  rw [← mul_sum] at h1
  have hlX : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX)
  have h2 := mul_le_mul_of_nonneg_left (h5 X) hlX
  have h3 := log_le_L hX
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  nlinarith

/-! ## Section 6: the prime sums `Σ*` and `𝒥*` -/

/-- The solutions counted by `Σ*`: `a₁u₁ + a₂u₂ + a₃u₃ = n`, `u_i ∈ J_i`, `u_i ≡ k_i (mod D_i)`. -/
def Sol (a : Fin 3 → ℤ) (n : ℤ) (J : Fin 3 → Finset ℕ) (D : Fin 3 → ℕ) (k : Fin 3 → ℤ) :
    Finset (ℕ × ℕ × ℕ) :=
  (J 0 ×ˢ J 1 ×ˢ J 2).filter fun u =>
    a 0 * u.1 + a 1 * u.2.1 + a 2 * u.2.2 = n ∧
      (u.1 : ℤ) ≡ k 0 [ZMOD D 0] ∧ (u.2.1 : ℤ) ≡ k 1 [ZMOD D 1] ∧ (u.2.2 : ℤ) ≡ k 2 [ZMOD D 2]

/-- The weight `Λ(u₁)Λ(u₂)Λ(u₃)`. -/
noncomputable def wt3 (u : ℕ × ℕ × ℕ) : ℝ := Λ u.1 * Λ u.2.1 * Λ u.2.2

theorem wt3_nonneg (u : ℕ × ℕ × ℕ) : 0 ≤ wt3 u :=
  mul_nonneg (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg) vonMangoldt_nonneg

/-- `R₀* = Σ* 1`. -/
noncomputable def R0s (S : Finset (ℕ × ℕ × ℕ)) : ℝ := ∑ u ∈ S, wt3 u

/-- `𝒥*(ϑ) = Σ* e(ϑ₁u₁ + ϑ₂u₂ + ϑ₃u₃)`. -/
noncomputable def Js (S : Finset (ℕ × ℕ × ℕ)) (ϑ : ℝ × ℝ × ℝ) : ℂ :=
  ∑ u ∈ S, (wt3 u : ℂ) * ee (ϑ.1 * u.1 + ϑ.2.1 * u.2.1 + ϑ.2.2 * u.2.2)

/-- **Lemma 6.1 (i)** (`lem:rot`): `𝒥*(0,0,0) = R₀*` and `|𝒥*(ϑ)| ≤ R₀*` for every `ϑ`.
Fully covered (for any finite solution set with the weights `Λ(u₁)Λ(u₂)Λ(u₃)`). -/
theorem lemma61_i (S : Finset (ℕ × ℕ × ℕ)) :
    Js S (0, 0, 0) = R0s S ∧ ∀ ϑ, ‖Js S ϑ‖ ≤ R0s S := by
  refine ⟨?_, fun ϑ => ?_⟩
  · simp [Js, R0s]
  · refine (norm_sum_le _ _).trans (le_of_eq ?_)
    unfold R0s
    refine sum_congr rfl fun u _ => ?_
    rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (wt3_nonneg u)]

/-- **Lemma 6.1 (iii)** (`lem:rot`), the step for one pair: if `ϑ_i = 0 ≠ ϑ_j` with
`ϑ_j ∈ g_j^{-λ_j} ℤ`, `g_j^{λ_j} ≤ X 2^{-μ}` (`eq:grid`) and `2^μ > 4AP` (C1), then
`|a_j ϑ_i - a_i ϑ_j| > 2AP/X` (the hypothesis of (ii)). -/
theorem lemma61_iii_pair {ai aj m : ℤ} {gl X A P μ' : ℝ} (hai : ai ≠ 0) (hgl : 0 < gl)
    (hX : 0 < X) (hm : m ≠ 0) (hgrid : gl ≤ X / μ') (hμ' : 0 < μ') (hC1 : 4 * A * P < μ')
    :
    2 * A * P / X < |(aj : ℝ) * 0 - ai * (m / gl)| := by
  have h1 : (1 : ℝ) ≤ |(ai : ℝ)| := by exact_mod_cast Int.one_le_abs hai
  have h2 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  rw [mul_zero, zero_sub, abs_neg, abs_mul, abs_div, abs_of_pos hgl]
  have h3 : 1 / gl ≤ |(ai : ℝ)| * (|(m : ℝ)| / gl) := by
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hgl.le
    nlinarith
  have h4 : μ' / X ≤ 1 / gl := by
    rw [div_le_div_iff₀ hX hgl]
    rw [le_div_iff₀ hμ'] at hgrid
    linarith
  have h5 : 2 * A * P / X < μ' / X := by
    apply div_lt_div_of_pos_right _ hX; linarith
  linarith

/-- **Lemma 6.1 (iii)** (`lem:rot`): if exactly one or exactly two of the `ϑ_i` are zero (so some
`ϑ_i = 0 ≠ ϑ_j`), then the hypothesis of (ii) holds for some pair `i ≠ j`. Here
`ϑ_i = m_i / g_i^{λ_i}`, and the hypotheses are (`eq:grid`) `g_i^{λ_i} ≤ X 2^{-μ}` and (C1)
`2^μ > 4AP`. -/
theorem lemma61_iii (a : Fin 3 → ℤ) (ha : ∀ i, a i ≠ 0) (m : Fin 3 → ℤ) (gl : Fin 3 → ℝ)
    {X A P μ' : ℝ} (hgl : ∀ i, 0 < gl i) (hX : 0 < X) (hgrid : ∀ i, gl i ≤ X / μ') (hμ' : 0 < μ')
    (hC1 : 4 * A * P < μ')
    (hmix : ∃ i j, m i = 0 ∧ m j ≠ 0) :
    ∃ i j, i ≠ j ∧ 2 * A * P / X < |(a j : ℝ) * (m i / gl i) - a i * (m j / gl j)| := by
  obtain ⟨i, j, hi, hj⟩ := hmix
  have hij : i ≠ j := by rintro rfl; exact hj hi
  refine ⟨i, j, hij, ?_⟩
  have := lemma61_iii_pair (aj := a j) (ha i) (hgl j) hX hj (hgrid j) hμ' hC1
  rw [hi]; simpa using this


/-! ## Section 7: integrals over the box `𝒞 = [-η, η]³` -/

/-- `∫_𝒞 f(β) dβ`, as an iterated integral over `[-η, η]³`. -/
noncomputable def box3 (η : ℝ) (f : ℝ → ℝ → ℝ → ℂ) : ℂ :=
  ∫ b1 in -η..η, ∫ b2 in -η..η, ∫ b3 in -η..η, f b1 b2 b3

theorem mem_Icc_of_uIoc {η x : ℝ} (hη : 0 ≤ η) (hx : x ∈ Ι (-η) η) : |x| ≤ η := by
  rw [Set.uIoc_of_le (by linarith)] at hx
  exact abs_le.2 ⟨hx.1.le, hx.2⟩

/-- `|∫_𝒞 f| ≤ (2η)³ sup_𝒞 |f|`. -/
theorem norm_box3_le {η E : ℝ} (hη : 0 ≤ η) (f : ℝ → ℝ → ℝ → ℂ)
    (hf : ∀ b1 b2 b3, |b1| ≤ η → |b2| ≤ η → |b3| ≤ η → ‖f b1 b2 b3‖ ≤ E) :
    ‖box3 η f‖ ≤ E * (2 * η) ^ 3 := by
  have h2 : |η - -η| = 2 * η := by rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]; ring
  unfold box3
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := E * (2 * η) ^ 2)
    fun b1 hb1 => ?_).trans (le_of_eq (by rw [h2]; ring))
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := E * (2 * η))
    fun b2 hb2 => ?_).trans (le_of_eq (by rw [h2]; ring))
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := E)
    fun b3 hb3 => ?_).trans (le_of_eq (by rw [h2]))
  exact hf b1 b2 b3 (mem_Icc_of_uIoc hη hb1) (mem_Icc_of_uIoc hη hb2) (mem_Icc_of_uIoc hη hb3)

/-- Linearity of `∫_𝒞` for jointly continuous integrands. -/
theorem box3_sub (η : ℝ) (f g : ℝ → ℝ → ℝ → ℂ)
    (hf : Continuous fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
    (hg : Continuous fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2) :
    box3 η (fun b1 b2 b3 => f b1 b2 b3 - g b1 b2 b3) = box3 η f - box3 η g := by
  -- continuity of the partial integrals
  have c3 : ∀ h : ℝ → ℝ → ℝ → ℂ, (Continuous fun p : ℝ × ℝ × ℝ => h p.1 p.2.1 p.2.2) →
      Continuous fun q : ℝ × ℝ => ∫ b3 in -η..η, h q.1 q.2 b3 := by
    intro h hh
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : ℝ × ℝ) (t : ℝ) => h q.1 q.2 t)
      (hh.comp (by fun_prop : Continuous fun (x : (ℝ × ℝ) × ℝ) => (x.1.1, x.1.2, x.2))) _ _
  have c2 : ∀ h : ℝ → ℝ → ℝ → ℂ, (Continuous fun p : ℝ × ℝ × ℝ => h p.1 p.2.1 p.2.2) →
      Continuous fun b1 : ℝ => ∫ b2 in -η..η, ∫ b3 in -η..η, h b1 b2 b3 := by
    intro h hh
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (b1 : ℝ) (t : ℝ) => ∫ b3 in -η..η, h b1 t b3)
      ((c3 h hh).comp (by fun_prop : Continuous fun (x : ℝ × ℝ) => (x.1, x.2))) _ _
  unfold box3
  rw [← intervalIntegral.integral_sub ((c2 f hf).intervalIntegrable _ _)
    ((c2 g hg).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun b1 _ => ?_
  have i1 : Continuous fun b2 => ∫ b3 in -η..η, f b1 b2 b3 :=
    (c3 f hf).comp (by fun_prop : Continuous fun t : ℝ => (b1, t))
  have i2 : Continuous fun b2 => ∫ b3 in -η..η, g b1 b2 b3 :=
    (c3 g hg).comp (by fun_prop : Continuous fun t : ℝ => (b1, t))
  rw [← intervalIntegral.integral_sub (i1.intervalIntegrable _ _) (i2.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun b2 _ => ?_
  have j1 : Continuous fun b3 => f b1 b2 b3 :=
    hf.comp (by fun_prop : Continuous fun t : ℝ => (b1, b2, t))
  have j2 : Continuous fun b3 => g b1 b2 b3 :=
    hg.comp (by fun_prop : Continuous fun t : ℝ => (b1, b2, t))
  rw [← intervalIntegral.integral_sub (j1.intervalIntegrable _ _) (j2.intervalIntegrable _ _)]

/-- `∫_𝒞 c h₁(β₁) h₂(β₂) h₃(β₃) = c ∏ ∫_{-η}^{η} h_i`. -/
theorem box3_prod (η : ℝ) (c : ℂ) (h : Fin 3 → ℝ → ℂ) :
    box3 η (fun b1 b2 b3 => c * (h 0 b1 * h 1 b2 * h 2 b3)) =
      c * ((∫ b in -η..η, h 0 b) * (∫ b in -η..η, h 1 b) * (∫ b in -η..η, h 2 b)) := by
  unfold box3
  have e3 : ∀ b1 b2 : ℝ, (∫ b3 in -η..η, c * (h 0 b1 * h 1 b2 * h 2 b3)) =
      c * h 0 b1 * h 1 b2 * ∫ b in -η..η, h 2 b := by
    intro b1 b2
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext b3; ring
  simp_rw [e3]
  have e2 : ∀ b1 : ℝ, (∫ b2 in -η..η, c * h 0 b1 * h 1 b2 * ∫ b in -η..η, h 2 b) =
      c * h 0 b1 * (∫ b in -η..η, h 1 b) * ∫ b in -η..η, h 2 b := by
    intro b1
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  simp_rw [e2]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul]
  ring


theorem continuous_ee : Continuous ee := by
  unfold ee; fun_prop

/-- The product step of Section 7: `|∏(p_i - t_i) - ∏ p_i| ≤ 4x` for `0 ≤ p_i ≤ 1`, `|t_i| ≤ x`,
`x ≤ 1/16`. -/
theorem prod3_sub_le {p : Fin 3 → ℝ} {t : Fin 3 → ℂ} {x : ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (ht : ∀ i, ‖t i‖ ≤ x) (hx : x ≤ 1 / 16) :
    ‖((p 0 : ℂ) - t 0) * ((p 1 : ℂ) - t 1) * ((p 2 : ℂ) - t 2) - (p 0 : ℂ) * p 1 * p 2‖ ≤ 4 * x := by
  have hp1 : ∀ i, ‖(p i : ℂ)‖ ≤ 1 := fun i => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp i).1]; exact (hp i).2
  have hx0 : 0 ≤ x := (norm_nonneg _).trans (ht 0)
  have ha : ∀ i, ‖(p i : ℂ) - t i‖ ≤ 1 + x := fun i => (norm_sub_le _ _).trans (add_le_add (hp1 i) (ht i))
  have hid : ((p 0 : ℂ) - t 0) * ((p 1 : ℂ) - t 1) * ((p 2 : ℂ) - t 2) - (p 0 : ℂ) * p 1 * p 2 =
      (-t 0) * (((p 1 : ℂ) - t 1) * ((p 2 : ℂ) - t 2)) + (p 0 : ℂ) * ((-t 1) * ((p 2 : ℂ) - t 2)) +
        (p 0 : ℂ) * p 1 * (-t 2) := by ring
  rw [hid]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_mul, norm_neg]
  have n0 := norm_nonneg (t 0); have n1 := norm_nonneg (t 1); have n2 := norm_nonneg (t 2)
  have m0 := norm_nonneg ((p 0 : ℂ)); have m1 := norm_nonneg ((p 1 : ℂ))
  have a1 := norm_nonneg ((p 1 : ℂ) - t 1); have a2 := norm_nonneg ((p 2 : ℂ) - t 2)
  have e1 : ‖t 0‖ * (‖(p 1 : ℂ) - t 1‖ * ‖(p 2 : ℂ) - t 2‖) ≤ x * ((1 + x) * (1 + x)) :=
    mul_le_mul (ht 0) (mul_le_mul (ha 1) (ha 2) a2 (by linarith)) (by positivity) hx0
  have e2 : ‖(p 0 : ℂ)‖ * (‖t 1‖ * ‖(p 2 : ℂ) - t 2‖) ≤ 1 * (x * (1 + x)) :=
    mul_le_mul (hp1 0) (mul_le_mul (ht 1) (ha 2) a2 hx0) (by positivity) zero_le_one
  have e3 : ‖(p 0 : ℂ)‖ * ‖(p 1 : ℂ)‖ * ‖t 2‖ ≤ 1 * 1 * x :=
    mul_le_mul (mul_le_mul (hp1 0) (hp1 1) m1 zero_le_one) (ht 2) n2 (by norm_num)
  have hq : x * ((1 + x) * (1 + x)) + 1 * (x * (1 + x)) + 1 * 1 * x ≤ 4 * x := by
    have : 0 ≤ x * (1 - 3 * x - x ^ 2) := mul_nonneg hx0 (by nlinarith)
    nlinarith
  linarith

/-- **Section 7, display (`eq:explicit`)**, from the conclusions of Section 4 and Proposition 6.3.
Paper: D1 §7 (`sec:proofmain`), the displays before and including (`eq:explicit`).

Hypotheses, in the paper's notation (`β = (β₁, β₂, β₃)`, `𝒞 = [-η, η]³`, `κ_i = k_i - m_i`):
* `hred` (`eq:reduced`): `R_k = D ∫_𝒞 F(β) dβ + ξ · 0.4 K₁ X² L⁻²` with `|ξ| ≤ 1`, where
  `F(β) = Σ* e(Σ_i β_i (s^{(i)}(u_i) - k_i))` (continuous in `β`);
* `hmid` (`eq:middle`): `|F(β) - e(-Σ_i β_i κ_i) W(β)| ≤ 6πGη(2μ+3) R₀*` on `𝒞`, where
  `W(β) = Σ* ∏ w_i(u_i)`;
* `hprop` (Proposition 6.3): `|W(β) - R₀* ∏ Φ_i(β_i)| ≤ (16Gη + 18L⁻⁴) R₀* + X² L⁻⁴` on `𝒞`;
* `htail`: `∫_{-η}^{η} Φ_i(β) e(-β κ_i) dβ = p_i(k_i) - t_i` with `|t_i| ≤ L⁻⁴` (from `eq:tail`;
  taken as a hypothesis here, see `D1Main` report), and `0 ≤ p_i ≤ 1`;
* (C4) `144 η³ ≤ 1`, and `L ≥ 2`.
Conclusion: `|R_k - D R₀* ∏ p_i(k_i)| ≤ D(96πGη⁴(μ+2) + 5L⁻⁴) R₀* + (0.4K₁ + D) X² L⁻²`.
Covered: the whole computation of Section 7. Not covered here: the proofs of `eq:reduced` (P1,
detection; Section 4) and of the tail identity. -/
theorem section7_explicit {Rk R0 Dd η μ G K₁ X L : ℝ} (F W : ℝ → ℝ → ℝ → ℂ) (Φ : Fin 3 → ℝ → ℂ)
    (κ p : Fin 3 → ℝ) (t : Fin 3 → ℂ)
    (hR0 : 0 ≤ R0) (hD : 0 ≤ Dd) (hη : 0 ≤ η) (hC4 : 144 * η ^ 3 ≤ 1) (hG : 0 ≤ G)
    (hL : 2 ≤ L) (hK₁ : 0 ≤ K₁)
    (hFc : Continuous fun β : ℝ × ℝ × ℝ => F β.1 β.2.1 β.2.2) (hΦc : ∀ i, Continuous (Φ i))
    (hred : ∃ ξ : ℝ, |ξ| ≤ 1 ∧ (Rk : ℂ) = Dd * box3 η F + ((ξ * (0.4 * K₁ * X ^ 2 / L ^ 2) : ℝ) : ℂ))
    (hmid : ∀ b1 b2 b3, |b1| ≤ η → |b2| ≤ η → |b3| ≤ η →
      ‖F b1 b2 b3 - ee (-(b1 * κ 0 + b2 * κ 1 + b3 * κ 2)) * W b1 b2 b3‖ ≤
        6 * π * G * η * (2 * μ + 3) * R0)
    (hprop : ∀ b1 b2 b3, |b1| ≤ η → |b2| ≤ η → |b3| ≤ η →
      ‖W b1 b2 b3 - R0 * (Φ 0 b1 * Φ 1 b2 * Φ 2 b3)‖ ≤ (16 * G * η + 18 / L ^ 4) * R0 + X ^ 2 / L ^ 4)
    (htail : ∀ i, ∫ b in -η..η, Φ i b * ee (-(b * κ i)) = p i - t i)
    (ht : ∀ i, ‖t i‖ ≤ 1 / L ^ 4) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    |Rk - Dd * R0 * (p 0 * p 1 * p 2)| ≤
      Dd * (96 * π * G * η ^ 4 * (μ + 2) + 5 / L ^ 4) * R0 + (0.4 * K₁ + Dd) * X ^ 2 / L ^ 2 := by
  obtain ⟨ξ, hξ, hRk⟩ := hred
  set h : Fin 3 → ℝ → ℂ := fun i b => Φ i b * ee (-(b * κ i)) with hh
  set M : ℝ → ℝ → ℝ → ℂ := fun b1 b2 b3 => (R0 : ℂ) * (h 0 b1 * h 1 b2 * h 2 b3) with hM
  have hhc : ∀ i, Continuous (h i) := fun i =>
    (hΦc i).mul (continuous_ee.comp (by fun_prop))
  have hMc : Continuous fun β : ℝ × ℝ × ℝ => M β.1 β.2.1 β.2.2 := by
    simp only [hM]
    exact continuous_const.mul ((((hhc 0).comp continuous_fst).mul
      ((hhc 1).comp (continuous_fst.comp continuous_snd))).mul
      ((hhc 2).comp (continuous_snd.comp continuous_snd)))
  set E := 6 * π * G * η * (2 * μ + 3) * R0 + ((16 * G * η + 18 / L ^ 4) * R0 + X ^ 2 / L ^ 4)
    with hE
  have hpt : ∀ b1 b2 b3, |b1| ≤ η → |b2| ≤ η → |b3| ≤ η → ‖F b1 b2 b3 - M b1 b2 b3‖ ≤ E := by
    intro b1 b2 b3 h1 h2 h3
    have hMe : M b1 b2 b3 = ee (-(b1 * κ 0 + b2 * κ 1 + b3 * κ 2)) * (R0 * (Φ 0 b1 * Φ 1 b2 * Φ 2 b3)) := by
      simp only [hM, hh]
      rw [show -(b1 * κ 0 + b2 * κ 1 + b3 * κ 2) = -(b1 * κ 0) + -(b2 * κ 1) + -(b3 * κ 2) by ring,
        ee_add, ee_add]
      ring
    rw [hMe, show F b1 b2 b3 - ee (-(b1 * κ 0 + b2 * κ 1 + b3 * κ 2)) * (R0 * (Φ 0 b1 * Φ 1 b2 * Φ 2 b3)) =
      (F b1 b2 b3 - ee (-(b1 * κ 0 + b2 * κ 1 + b3 * κ 2)) * W b1 b2 b3) +
        ee (-(b1 * κ 0 + b2 * κ 1 + b3 * κ 2)) * (W b1 b2 b3 - R0 * (Φ 0 b1 * Φ 1 b2 * Φ 2 b3)) by ring]
    refine (norm_add_le _ _).trans (add_le_add (hmid b1 b2 b3 h1 h2 h3) ?_)
    rw [norm_mul, norm_ee, one_mul]
    exact hprop b1 b2 b3 h1 h2 h3
  have hbox : ‖box3 η F - box3 η M‖ ≤ E * (2 * η) ^ 3 := by
    rw [← box3_sub η F M hFc hMc]
    exact norm_box3_le hη _ hpt
  have hboxM : box3 η M = (R0 : ℂ) * (((p 0 : ℂ) - t 0) * ((p 1 : ℂ) - t 1) * ((p 2 : ℂ) - t 2)) := by
    simp only [hM]
    rw [box3_prod η (R0 : ℂ) h]
    simp only [hh, htail]
  have hL4 : (16 : ℝ) ≤ L ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL 4]
  have hx : 1 / L ^ 4 ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hL4
  have hprod := prod3_sub_le hp ht hx
  -- the complex identity
  have hid : ((Rk - Dd * R0 * (p 0 * p 1 * p 2) : ℝ) : ℂ) =
      (Dd : ℂ) * (box3 η F - box3 η M) +
        (Dd : ℂ) * R0 * (((p 0 : ℂ) - t 0) * ((p 1 : ℂ) - t 1) * ((p 2 : ℂ) - t 2) -
          (p 0 : ℂ) * p 1 * p 2) + ((ξ * (0.4 * K₁ * X ^ 2 / L ^ 2) : ℝ) : ℂ) := by
    push_cast
    rw [hRk, hboxM]; push_cast; ring
  have habs : |Rk - Dd * R0 * (p 0 * p 1 * p 2)| ≤
      Dd * (E * (2 * η) ^ 3) + Dd * R0 * (4 * (1 / L ^ 4)) + 0.4 * K₁ * X ^ 2 / L ^ 2 := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hid]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hD]
      exact mul_le_mul_of_nonneg_left hbox hD
    · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg hD, abs_of_nonneg hR0]
      exact mul_le_mul_of_nonneg_left hprod (mul_nonneg hD hR0)
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have : 0 ≤ 0.4 * K₁ * X ^ 2 / L ^ 2 := by positivity
      rw [abs_of_nonneg this]
      nlinarith [abs_nonneg ξ]
  refine habs.trans ?_
  -- the arithmetic
  have hpi : 3 < π := Real.pi_gt_three
  have hη3 : 0 ≤ η ^ 3 := by positivity
  have hLpos : 0 < L := by linarith
  have hL2 : 0 < L ^ 2 := by positivity
  have hL4p : 0 < L ^ 4 := by positivity
  have hX2 : 0 ≤ X ^ 2 := sq_nonneg X
  have k1 : (2 * η) ^ 3 * (6 * π * G * η * (2 * μ + 3) * R0 + 16 * G * η * R0) ≤
      96 * π * G * η ^ 4 * (μ + 2) * R0 := by
    have : (2 * η) ^ 3 * (6 * π * G * η * (2 * μ + 3) * R0 + 16 * G * η * R0) =
        8 * G * η ^ 4 * R0 * (6 * π * (2 * μ + 3) + 16) := by ring
    rw [this]
    have hc : 6 * π * (2 * μ + 3) + 16 ≤ 12 * π * (μ + 2) := by nlinarith
    have h0 : 0 ≤ 8 * G * η ^ 4 * R0 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hc h0]
  have k2 : (2 * η) ^ 3 * (18 / L ^ 4 * R0) ≤ 1 / L ^ 4 * R0 := by
    have : (2 * η) ^ 3 * (18 / L ^ 4 * R0) = (144 * η ^ 3) * (1 / L ^ 4 * R0) := by ring
    rw [this]
    exact mul_le_of_le_one_left (by positivity) hC4
  have k3 : (2 * η) ^ 3 * (X ^ 2 / L ^ 4) ≤ X ^ 2 / L ^ 2 := by
    have h1 : X ^ 2 / L ^ 4 ≤ X ^ 2 / L ^ 2 := by
      apply div_le_div_of_nonneg_left hX2 hL2
      nlinarith
    have h2 : (2 * η) ^ 3 ≤ 1 := by nlinarith
    calc (2 * η) ^ 3 * (X ^ 2 / L ^ 4) ≤ 1 * (X ^ 2 / L ^ 2) :=
          mul_le_mul h2 h1 (by positivity) zero_le_one
      _ = X ^ 2 / L ^ 2 := one_mul _
  have hEexp : E * (2 * η) ^ 3 = (2 * η) ^ 3 * (6 * π * G * η * (2 * μ + 3) * R0 + 16 * G * η * R0) +
      (2 * η) ^ 3 * (18 / L ^ 4 * R0) + (2 * η) ^ 3 * (X ^ 2 / L ^ 4) := by rw [hE]; ring
  have hsum : E * (2 * η) ^ 3 ≤ 96 * π * G * η ^ 4 * (μ + 2) * R0 + 1 / L ^ 4 * R0 + X ^ 2 / L ^ 2 := by
    rw [hEexp]; linarith
  have hfin := mul_le_mul_of_nonneg_left hsum hD
  have e1 : Dd * (96 * π * G * η ^ 4 * (μ + 2) + 5 / L ^ 4) * R0 + (0.4 * K₁ + Dd) * X ^ 2 / L ^ 2 =
      Dd * (96 * π * G * η ^ 4 * (μ + 2) * R0 + 1 / L ^ 4 * R0 + X ^ 2 / L ^ 2) +
        Dd * R0 * (4 * (1 / L ^ 4)) + 0.4 * K₁ * X ^ 2 / L ^ 2 := by ring
  rw [e1]
  linarith


/-! ## Section 4, display (`eq:middle`): passing to the middle digits -/

/-- **Display (`eq:middle`)** of Section 4. Paper: D1 §4 (`sec:reduce`), (`eq:middle`).
For a finite weighted set of solutions (weights `λ ≥ 0`), functions `s_i` (the digit sums
`s^{(i)}(u_i)`) and `s_{I,i}` (the middle digit sums) with `0 ≤ s_i - s_{I,i} ≤ (G-1)(2μ+3)`
(`eq:trunc`), and `|β_i| ≤ η`:
`|Σ* e(Σ β_i(s_i - k_i)) - e(-Σ β_i(k_i - m_i)) Σ* ∏ e(β_i(s_{I,i} - m_i))| ≤ 6πGη(2μ+3) R₀*`.
Fully covered (`eq:trunc` is the hypothesis `htr`). -/
theorem eq_middle {ι : Type*} (S : Finset ι) (lam : ι → ℝ) (hlam : ∀ u ∈ S, 0 ≤ lam u)
    (sd sI : Fin 3 → ι → ℝ) (k m : Fin 3 → ℝ) {G μ η : ℝ} (hη : 0 ≤ η) (hμ : 0 ≤ 2 * μ + 3)
    (htr : ∀ i, ∀ u ∈ S, 0 ≤ sd i u - sI i u ∧ sd i u - sI i u ≤ (G - 1) * (2 * μ + 3))
    (b1 b2 b3 : ℝ) (h1 : |b1| ≤ η) (h2 : |b2| ≤ η) (h3 : |b3| ≤ η) :
    ‖∑ u ∈ S, (lam u : ℂ) * ee (b1 * (sd 0 u - k 0) + b2 * (sd 1 u - k 1) + b3 * (sd 2 u - k 2)) -
      ee (-(b1 * (k 0 - m 0) + b2 * (k 1 - m 1) + b3 * (k 2 - m 2))) *
        ∑ u ∈ S, (lam u : ℂ) * (ee (b1 * (sI 0 u - m 0)) * ee (b2 * (sI 1 u - m 1)) *
          ee (b3 * (sI 2 u - m 2)))‖ ≤ 6 * π * G * η * (2 * μ + 3) * ∑ u ∈ S, lam u := by
  rw [mul_sum, ← sum_sub_distrib, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun u hu => ?_)
  set T := (G - 1) * (2 * μ + 3)
  have hpt : ee (b1 * (sd 0 u - k 0) + b2 * (sd 1 u - k 1) + b3 * (sd 2 u - k 2)) -
      ee (-(b1 * (k 0 - m 0) + b2 * (k 1 - m 1) + b3 * (k 2 - m 2))) *
        (ee (b1 * (sI 0 u - m 0)) * ee (b2 * (sI 1 u - m 1)) * ee (b3 * (sI 2 u - m 2))) =
      ee (b1 * (sI 0 u - k 0) + b2 * (sI 1 u - k 1) + b3 * (sI 2 u - k 2)) *
        (ee (b1 * (sd 0 u - sI 0 u) + b2 * (sd 1 u - sI 1 u) + b3 * (sd 2 u - sI 2 u)) - 1) := by
    have e1 : ∀ K a b c : ℝ, ee (-K) * (ee a * ee b * ee c) = ee (-K + a + b + c) := by
      intro K a b c; rw [ee_add, ee_add, ee_add]; ring
    rw [e1, mul_sub_one, ← ee_add]
    exact congrArg₂ (· - ·) (congrArg ee (by ring)) (congrArg ee (by ring))
  rw [show ∀ (l A e B : ℂ), l * A - e * (l * B) = l * (A - e * B) by intros; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hlam u hu), hpt,
    norm_mul, norm_ee, one_mul, mul_comm (6 * π * G * η * (2 * μ + 3))]
  refine mul_le_mul_of_nonneg_left ((norm_ee_sub_one_le _).trans ?_) (hlam u hu)
  have hb : ∀ (b : ℝ) (i : Fin 3), |b| ≤ η → |b * (sd i u - sI i u)| ≤ η * T := by
    intro b i hbi
    rw [abs_mul, abs_of_nonneg (htr i u hu).1]
    exact mul_le_mul hbi (htr i u hu).2 (htr i u hu).1 hη
  have hsum := (abs_add_three (b1 * (sd 0 u - sI 0 u)) (b2 * (sd 1 u - sI 1 u))
    (b3 * (sd 2 u - sI 2 u))).trans (add_le_add (add_le_add (hb b1 0 h1) (hb b2 1 h2)) (hb b3 2 h3))
  have hT : T ≤ G * (2 * μ + 3) := by simp only [T]; nlinarith
  have := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 2 * π)
  have h2 : 2 * π * (η * T + η * T + η * T) ≤ 6 * π * G * η * (2 * μ + 3) := by
    have : 2 * π * (η * T + η * T + η * T) = 6 * π * η * T := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hT (by positivity : (0 : ℝ) ≤ 6 * π * η)
    linarith
  linarith


/-! ## Proposition 6.3 for one `β`, from the objects of Lemma 5.1 -/

/-- The objects that Lemma 5.1 provides for one `β ∈ 𝒞` (the approximants `w̃_i` with
coefficients `c_i` on the grids `T_i`, the errors `ρ_i`, `V_i`), together with the conclusions of
Lemmas 5.1, 6.1 and 6.2 and of the expansion of `Σ* ∏ w̃_i` that the proof of Proposition 6.3 uses.
The fields are exactly the hypotheses of `DigitSums.prop63` that depend on `β`. -/
structure Prop63Data {ι : Type*} (U : Finset ι) (lam : ι → ℝ) (w : Fin 3 → ι → ℂ) (Φ : Fin 3 → ℂ)
    (a : Fin 3 → ℤ) (L Z H B X G η : ℝ) (K : ℕ) where
  wt : Fin 3 → ι → ℂ
  ρ : Fin 3 → ι → ℝ
  V : Fin 3 → ι → ℝ
  T : Fin 3 → Finset ℝ
  s : ℝ
  ε : ℝ
  δ : ℝ
  ε₀ : ℝ
  c : Fin 3 → ℝ → ℂ
  J : ℝ × ℝ × ℝ → ℂ
  hρ0 : ∀ i u, 0 ≤ ρ i u
  hV0 : ∀ i u, 0 ≤ V i u
  ha5 : ∀ i, ∀ u ∈ U, ‖w i u - wt i u‖ ≤ ρ i u + V i u
  h0T : ∀ i, (0 : ℝ) ∈ T i
  hsε : 2 * ε < s
  hsep : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, x ≠ y → s ≤ |x - y|
  hsep0 : ∀ i, ∀ x ∈ T i, x ≠ 0 → s ≤ |x|
  hδ0 : 0 ≤ δ
  hδG : δ ≤ 4 * G * η
  hε₀ : 0 ≤ ε₀
  hε₀4 : ε₀ ≤ 1 / 4
  hε₀def : ε₀ ≤ 2 / L ^ 4 + 4 * (K : ℝ) ^ 2 * Z ^ (2 * K) / (H + 1)
  hexp : ∑ u ∈ U, lam u * (wt 0 u * wt 1 u * wt 2 u) =
    ∑ p ∈ T 0 ×ˢ T 1 ×ˢ T 2, c 0 p.1 * c 1 p.2.1 * c 2 p.2.2 * J p
  hJ0 : J (0, 0, 0) = ∑ u ∈ U, lam u
  hJR : ∀ p, ‖J p‖ ≤ ∑ u ∈ U, lam u
  hJB : ∀ p ∈ T 0 ×ˢ T 1 ×ˢ T 2, p ≠ (0, 0, 0) → ¬ (|(a 1 : ℝ) * p.1 - a 0 * p.2.1| ≤ ε ∧
    |(a 2 : ℝ) * p.1 - a 0 * p.2.2| ≤ ε ∧ |(a 2 : ℝ) * p.2.1 - a 1 * p.2.2| ≤ ε) → ‖J p‖ ≤ B
  hb : ∀ i, ∑ x ∈ T i, ‖c i x‖ ≤ 2 * K * Z ^ (2 * K)
  he : ∀ i, ‖c i 0 - Φ i‖ ≤ ε₀
  hΦ : ∀ i, ‖Φ i‖ ≤ 1
  hf : ∀ i, ∑ x ∈ T i, ‖c i x‖ ^ 2 ≤ 4
  hg : ∀ x ∈ T 0, x ≠ 0 → ‖c 0 x‖ ≤ δ
  hρ : ∀ i, ∀ N : ℕ, 1 ≤ N → N ≤ 3 → ∑ u ∈ U, lam u * ρ i u ^ N ≤
    2 / L ^ (4 * N) * (∑ u ∈ U, lam u) + 12 * K * Z ^ (6 * K) * ((∑ u ∈ U, lam u) / (H + 1) + B)
  hV : ∀ i, ∀ N : ℕ, 1 ≤ N → N ≤ 3 → ∑ u ∈ U, lam u * V i u ^ N ≤
    64 * (K : ℝ) ^ 6 * Z ^ (6 * K) * ((∑ u ∈ U, lam u) / (H + 1) + B)

/-- Proposition 6.3 for one `β`, by `DigitSums.prop63`. -/
theorem prop63_of_data {ι : Type*} (U : Finset ι) (lam : ι → ℝ) (hlam : ∀ u ∈ U, 0 ≤ lam u)
    (w : Fin 3 → ι → ℂ) (hw : ∀ i, ∀ u ∈ U, ‖w i u‖ = 1) (Φ : Fin 3 → ℂ) (a : Fin 3 → ℤ)
    (ha : ∀ i, a i ≠ 0) {L Z H B X G η : ℝ} {K : ℕ}
    (hL : 2 ≤ L) (hK : 1 ≤ K) (hZ : 1 ≤ Z) (hH : 0 < H + 1) (hB : 0 ≤ B) (hX : 0 < X)
    (hC3 : 2200 * (K : ℝ) ^ 6 * Z ^ (6 * K) * (1 / (H + 1) + B / X ^ 2) ≤ 1 / L ^ 4)
    (d : Prop63Data U lam w Φ a L Z H B X G η K) :
    ‖∑ u ∈ U, lam u * (w 0 u * w 1 u * w 2 u) - (∑ u ∈ U, lam u) * (Φ 0 * Φ 1 * Φ 2)‖ ≤
      (16 * G * η + 18 / L ^ 4) * (∑ u ∈ U, lam u) + X ^ 2 / L ^ 4 :=
  prop63 U lam hlam w d.wt d.ρ d.V d.hρ0 d.hV0 hw d.ha5 a ha d.T d.h0T d.hsε d.hsep d.hsep0 d.c d.J
    Φ hL hK hZ hH hB hX d.hδ0 d.hδG d.hε₀ d.hε₀4 d.hε₀def d.hexp d.hJ0 d.hJR d.hJB d.hb d.he d.hΦ
    d.hf d.hg d.hρ d.hV hC3

/-! ## Theorem 1, explicit form (`eq:explicit`) -/

/-- **Theorem 1 (`thm:main`), explicit form (`eq:explicit`)**, assembled from Section 4
(`eq:middle`, proved here as `eq_middle`), Proposition 6.3 (`DigitSums.prop63`, for each `β ∈ 𝒞`)
and Section 7 (`section7_explicit`). Paper: D1 §§4, 6, 7, display (`eq:explicit`).

In the paper's notation: `S` is the set of solutions counted by `Σ*` (e.g. `Sol a n J D k`) with
weights `Λ(u₁)Λ(u₂)Λ(u₃)`, `R₀* = R0s S`; `sd i u = s^{(i)}(u_i)`, `sI i u = s^{(i)}_I(u_i)`;
`w_i(u) = e(β_i(s_I^{(i)} - m_i)) = e(β_i Y_i)`.
Hypotheses taken (not proved here):
* `hred` = (`eq:reduced`), whose proof uses P1, P5 and the detection integral (Section 4);
* `h63`: for every `β ∈ 𝒞`, the objects of Lemma 5.1 with the conclusions of Lemmas 5.1, 6.1(ii)
  and 6.2 (`Prop63Data`); Lemma 6.1(ii) and 6.2 use P2 and P5, Lemma 5.1 uses P4 (Vaaler);
* `htail`, `ht`, `hp`: `∫_{-η}^{η} Φ_i(β)e(-β(k_i - m_i))dβ = p_i(k_i) - t_i` with
  `|t_i| ≤ L⁻⁴` and `0 ≤ p_i ≤ 1` (Fourier inversion on the digit sum and `eq:tail`);
* `htr` = (`eq:trunc`); the parameter conditions (C3), (C4) and `L ≥ 2`, `K ≥ 1`, `Z ≥ 1`.
Conclusion: `|R_k - D R₀* ∏ p_i(k_i)| ≤ D(96πGη⁴(μ+2) + 5L⁻⁴) R₀* + (0.4K₁ + D) X² L⁻²`. -/
theorem thm_main_explicit (a : Fin 3 → ℤ) (ha : ∀ i, a i ≠ 0) (S : Finset (ℕ × ℕ × ℕ))
    (sd sI : Fin 3 → ℕ × ℕ × ℕ → ℝ) (k m : Fin 3 → ℝ) (Φ : Fin 3 → ℝ → ℂ) (p : Fin 3 → ℝ)
    (t : Fin 3 → ℂ) {Rk Dd η μ G K₁ X L Z H B : ℝ} {K : ℕ}
    (hD : 0 ≤ Dd) (hη : 0 ≤ η) (hC4 : 144 * η ^ 3 ≤ 1) (hG : 0 ≤ G) (hμ : 0 ≤ 2 * μ + 3)
    (hL : 2 ≤ L) (hK₁ : 0 ≤ K₁) (hK : 1 ≤ K) (hZ : 1 ≤ Z) (hH : 0 < H + 1) (hB : 0 ≤ B)
    (hX : 0 < X) (hC3 : 2200 * (K : ℝ) ^ 6 * Z ^ (6 * K) * (1 / (H + 1) + B / X ^ 2) ≤ 1 / L ^ 4)
    (hΦc : ∀ i, Continuous (Φ i))
    (htr : ∀ i, ∀ u ∈ S, 0 ≤ sd i u - sI i u ∧ sd i u - sI i u ≤ (G - 1) * (2 * μ + 3))
    (hred : ∃ ξ : ℝ, |ξ| ≤ 1 ∧ (Rk : ℂ) = Dd * box3 η (fun b1 b2 b3 => ∑ u ∈ S, (wt3 u : ℂ) *
      ee (b1 * (sd 0 u - k 0) + b2 * (sd 1 u - k 1) + b3 * (sd 2 u - k 2))) +
        ((ξ * (0.4 * K₁ * X ^ 2 / L ^ 2) : ℝ) : ℂ))
    (h63 : ∀ b1 b2 b3 : ℝ, |b1| ≤ η → |b2| ≤ η → |b3| ≤ η →
      Nonempty (Prop63Data S wt3 (fun i u => ee (![b1, b2, b3] i * (sI i u - m i)))
        ![Φ 0 b1, Φ 1 b2, Φ 2 b3] a L Z H B X G η K))
    (htail : ∀ i, ∫ b in -η..η, Φ i b * ee (-(b * (k i - m i))) = p i - t i)
    (ht : ∀ i, ‖t i‖ ≤ 1 / L ^ 4) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    |Rk - Dd * R0s S * (p 0 * p 1 * p 2)| ≤
      Dd * (96 * π * G * η ^ 4 * (μ + 2) + 5 / L ^ 4) * R0s S + (0.4 * K₁ + Dd) * X ^ 2 / L ^ 2 := by
  have hR0 : 0 ≤ R0s S := sum_nonneg fun u _ => wt3_nonneg u
  refine section7_explicit (κ := fun i => k i - m i)
    (fun b1 b2 b3 => ∑ u ∈ S, (wt3 u : ℂ) *
      ee (b1 * (sd 0 u - k 0) + b2 * (sd 1 u - k 1) + b3 * (sd 2 u - k 2)))
    (fun b1 b2 b3 => ∑ u ∈ S, (wt3 u : ℂ) * (ee (b1 * (sI 0 u - m 0)) * ee (b2 * (sI 1 u - m 1)) *
      ee (b3 * (sI 2 u - m 2)))) Φ p t hR0 hD hη hC4 hG hL hK₁ ?_ hΦc hred ?_ ?_ htail ht hp
  · exact continuous_finsetSum _ fun u _ => continuous_const.mul (continuous_ee.comp (by fun_prop))
  · intro b1 b2 b3 h1 h2 h3
    exact eq_middle S wt3 (fun u _ => wt3_nonneg u) sd sI k m hη hμ htr b1 b2 b3 h1 h2 h3
  · intro b1 b2 b3 h1 h2 h3
    obtain ⟨d⟩ := h63 b1 b2 b3 h1 h2 h3
    have hw : ∀ i, ∀ u ∈ S, ‖(fun i u => ee (![b1, b2, b3] i * (sI i u - m i))) i u‖ = 1 :=
      fun i u _ => norm_ee _
    have := prop63_of_data S wt3 (fun u _ => wt3_nonneg u) _ hw _ a ha hL hK hZ hH hB hX hC3 d
    simpa [R0s] using this


/-! ## From (`eq:explicit`) to the form of Theorem 1 -/

/-- The last sentence of Section 7: with `η = K₂ √(ln L / L)` and `μ = ⌈(log₂ L)³⌉`, the right side
of (`eq:explicit`) is at most `C (ln L)⁵ L⁻² R₀* + C X² L⁻²`, with the explicit constant
`C = D(96πG K₂⁴ ((ln 2)⁻³ + 3) + 5) + 0.4K₁ + D`. (Here `L ≥ 3`; only `μ ≤ (log₂ L)³ + 1` is
used.) -/
theorem explicit_le_shape {R0 Dd G K₁ K₂ X L η μ : ℝ} (hR0 : 0 ≤ R0) (hD : 0 ≤ Dd) (hG : 0 ≤ G)
    (hK₁ : 0 ≤ K₁) (hL : 3 ≤ L) (hηdef : η = K₂ * Real.sqrt (Real.log L / L))
    (hμ : μ ≤ Real.logb 2 L ^ 3 + 1) :
    Dd * (96 * π * G * η ^ 4 * (μ + 2) + 5 / L ^ 4) * R0 + (0.4 * K₁ + Dd) * X ^ 2 / L ^ 2 ≤
      (Dd * (96 * π * G * K₂ ^ 4 * (1 / Real.log 2 ^ 3 + 3) + 5) + 0.4 * K₁ + Dd) *
        (Real.log L ^ 5 / L ^ 2) * R0 +
      (Dd * (96 * π * G * K₂ ^ 4 * (1 / Real.log 2 ^ 3 + 3) + 5) + 0.4 * K₁ + Dd) * X ^ 2 / L ^ 2 := by
  set l := Real.log L with hl
  have hLpos : 0 < L := by linarith
  have hl1 : 1 ≤ l := by
    rw [hl, ← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9; linarith
  have hl0 : 0 ≤ l := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hη4 : η ^ 4 = K₂ ^ 4 * (l ^ 2 / L ^ 2) := by
    have hs := Real.sq_sqrt (div_nonneg hl0 hLpos.le)
    rw [hηdef, mul_pow, show √(l / L) ^ 4 = (√(l / L) ^ 2) ^ 2 by ring, hs, div_pow]
  have hlogb : Real.logb 2 L ^ 3 = l ^ 3 / Real.log 2 ^ 3 := by
    rw [Real.logb, div_pow]
  have hμ2 : μ + 2 ≤ l ^ 3 / Real.log 2 ^ 3 + 3 := by rw [← hlogb]; linarith
  have hL2 : 0 < L ^ 2 := by positivity
  have hl5 : l ^ 2 ≤ l ^ 5 := pow_le_pow_right₀ hl1 (by norm_num)
  have hl5' : 1 ≤ l ^ 5 := one_le_pow₀ hl1
  set c2 := 1 / Real.log 2 ^ 3 with hc2
  have hc20 : 0 ≤ c2 := by positivity
  -- `η⁴(μ + 2) ≤ K₂⁴ (1/(ln 2)³ + 3) l⁵/L²`
  have hK4 : 0 ≤ K₂ ^ 4 := by positivity
  have k1 : η ^ 4 * (μ + 2) ≤ K₂ ^ 4 * (c2 + 3) * (l ^ 5 / L ^ 2) := by
    rw [hη4]
    have hb : l ^ 2 * (l ^ 3 / Real.log 2 ^ 3 + 3) ≤ (c2 + 3) * l ^ 5 := by
      have : l ^ 2 * (l ^ 3 / Real.log 2 ^ 3 + 3) = c2 * l ^ 5 + 3 * l ^ 2 := by
        rw [hc2]; field_simp
      rw [this]; nlinarith
    have hpos : 0 ≤ K₂ ^ 4 * (l ^ 2 / L ^ 2) := by positivity
    calc K₂ ^ 4 * (l ^ 2 / L ^ 2) * (μ + 2) ≤ K₂ ^ 4 * (l ^ 2 / L ^ 2) * (l ^ 3 / Real.log 2 ^ 3 + 3) :=
          mul_le_mul_of_nonneg_left hμ2 hpos
      _ = K₂ ^ 4 / L ^ 2 * (l ^ 2 * (l ^ 3 / Real.log 2 ^ 3 + 3)) := by ring
      _ ≤ K₂ ^ 4 / L ^ 2 * ((c2 + 3) * l ^ 5) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = K₂ ^ 4 * (c2 + 3) * (l ^ 5 / L ^ 2) := by ring
  have k2 : 5 / L ^ 4 ≤ 5 * (l ^ 5 / L ^ 2) := by
    have hL4 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc 5 / L ^ 4 ≤ 5 / L ^ 2 := div_le_div_of_nonneg_left (by norm_num) hL2 hL4
      _ = 5 * (1 / L ^ 2) := by ring
      _ ≤ 5 * (l ^ 5 / L ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact div_le_div_of_nonneg_right hl5' hL2.le
  have hq : 0 ≤ l ^ 5 / L ^ 2 := by positivity
  have k3 : 96 * π * G * η ^ 4 * (μ + 2) + 5 / L ^ 4 ≤
      (96 * π * G * K₂ ^ 4 * (c2 + 3) + 5) * (l ^ 5 / L ^ 2) := by
    have := mul_le_mul_of_nonneg_left k1 (by positivity : (0 : ℝ) ≤ 96 * π * G)
    nlinarith
  have hA : 0 ≤ 96 * π * G * K₂ ^ 4 * (c2 + 3) + 5 := by positivity
  have k4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k3 hD) hR0
  have hX2 : 0 ≤ X ^ 2 / L ^ 2 := by positivity
  have hDA : 0 ≤ Dd * (96 * π * G * K₂ ^ 4 * (c2 + 3) + 5) := mul_nonneg hD hA
  have k5 : (0.4 * K₁ + Dd) * (l ^ 5 / L ^ 2) * R0 ≥ 0 := by positivity
  have e1 : (0.4 * K₁ + Dd) * X ^ 2 / L ^ 2 = (0.4 * K₁ + Dd) * (X ^ 2 / L ^ 2) := by ring
  have e2 : (Dd * (96 * π * G * K₂ ^ 4 * (c2 + 3) + 5) + 0.4 * K₁ + Dd) * X ^ 2 / L ^ 2 =
      (Dd * (96 * π * G * K₂ ^ 4 * (c2 + 3) + 5) + 0.4 * K₁ + Dd) * (X ^ 2 / L ^ 2) := by ring
  rw [e1, e2]
  nlinarith [mul_nonneg hDA hX2]


/-- **Theorem 1 (`thm:main`)** in the paper's form
`|R_k - D R₀* p₁(k₁)p₂(k₂)p₃(k₃)| ≤ C (log L)⁵ L⁻² R₀* + C X² L⁻²`, with
`C = D(96πG K₂⁴((ln 2)⁻³ + 3) + 5) + 0.4K₁ + D` (depending only on the bases through `D`, `G`,
`K₁ = max K(g_i)` of P1 and `K₂`). Paper: D1 §1.1, Theorem `thm:main`, proof in §7.
This is `thm_main_explicit` followed by `explicit_le_shape`, with `η = K₂ √(ln L/L)` and
`μ ≤ (log₂ L)³ + 1`; it has the same hypotheses as `thm_main_explicit` (the analytic inputs enter
through `hred` and `h63`; see the docstring there). Not covered: that the parameter conditions
(C0)–(C4) hold for `L ≥ L₀` (taken in the form used: (C3), (C4)), and the proofs of `hred`,
`h63`, `htail`. -/
theorem thm_main (a : Fin 3 → ℤ) (ha : ∀ i, a i ≠ 0) (S : Finset (ℕ × ℕ × ℕ))
    (sd sI : Fin 3 → ℕ × ℕ × ℕ → ℝ) (k m : Fin 3 → ℝ) (Φ : Fin 3 → ℝ → ℂ) (p : Fin 3 → ℝ)
    (t : Fin 3 → ℂ) {Rk Dd η μ G K₁ K₂ X L Z H B : ℝ} {K : ℕ}
    (hD : 0 ≤ Dd) (hη : 0 ≤ η) (hC4 : 144 * η ^ 3 ≤ 1) (hG : 0 ≤ G) (hμ : 0 ≤ 2 * μ + 3)
    (hL : 3 ≤ L) (hK₁ : 0 ≤ K₁) (hK : 1 ≤ K) (hZ : 1 ≤ Z) (hH : 0 < H + 1) (hB : 0 ≤ B)
    (hX : 0 < X) (hC3 : 2200 * (K : ℝ) ^ 6 * Z ^ (6 * K) * (1 / (H + 1) + B / X ^ 2) ≤ 1 / L ^ 4)
    (hηdef : η = K₂ * Real.sqrt (Real.log L / L)) (hμdef : μ ≤ Real.logb 2 L ^ 3 + 1)
    (hΦc : ∀ i, Continuous (Φ i))
    (htr : ∀ i, ∀ u ∈ S, 0 ≤ sd i u - sI i u ∧ sd i u - sI i u ≤ (G - 1) * (2 * μ + 3))
    (hred : ∃ ξ : ℝ, |ξ| ≤ 1 ∧ (Rk : ℂ) = Dd * box3 η (fun b1 b2 b3 => ∑ u ∈ S, (wt3 u : ℂ) *
      ee (b1 * (sd 0 u - k 0) + b2 * (sd 1 u - k 1) + b3 * (sd 2 u - k 2))) +
        ((ξ * (0.4 * K₁ * X ^ 2 / L ^ 2) : ℝ) : ℂ))
    (h63 : ∀ b1 b2 b3 : ℝ, |b1| ≤ η → |b2| ≤ η → |b3| ≤ η →
      Nonempty (Prop63Data S wt3 (fun i u => ee (![b1, b2, b3] i * (sI i u - m i)))
        ![Φ 0 b1, Φ 1 b2, Φ 2 b3] a L Z H B X G η K))
    (htail : ∀ i, ∫ b in -η..η, Φ i b * ee (-(b * (k i - m i))) = p i - t i)
    (ht : ∀ i, ‖t i‖ ≤ 1 / L ^ 4) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    |Rk - Dd * R0s S * (p 0 * p 1 * p 2)| ≤
      (Dd * (96 * π * G * K₂ ^ 4 * (1 / Real.log 2 ^ 3 + 3) + 5) + 0.4 * K₁ + Dd) *
        (Real.log L ^ 5 / L ^ 2) * R0s S +
      (Dd * (96 * π * G * K₂ ^ 4 * (1 / Real.log 2 ^ 3 + 3) + 5) + 0.4 * K₁ + Dd) * X ^ 2 / L ^ 2 :=
  (thm_main_explicit a ha S sd sI k m Φ p t hD hη hC4 hG hμ (by linarith) hK₁ hK hZ hH hB hX hC3
    hΦc htr hred h63 htail ht hp).trans
    (explicit_le_shape (sum_nonneg fun u _ => wt3_nonneg u) hD hG hK₁ hL hηdef hμdef)


/-! ## Lemma 6.1 (ii): the integral over `θ` -/

/-- Orthogonality on `[0, 1]`: `∫₀¹ e(mθ) dθ = [m = 0]` for `m ∈ ℤ`. -/
theorem integral_ee_int (m : ℤ) :
    ∫ θ in (0 : ℝ)..1, ee (m * θ) = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · simp [hm]
  · have hc : (2 * π * Complex.I * m : ℂ) ≠ 0 := by
      have : (m : ℂ) ≠ 0 := by exact_mod_cast hm
      have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, Complex.I_ne_zero, this]
    have e : ∀ θ : ℝ, ee (m * θ) = Complex.exp ((2 * π * Complex.I * m) * θ) := by
      intro θ; unfold ee; congr 1; push_cast; ring
    simp_rw [e]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * π * Complex.I * m * ((1 : ℝ) : ℂ)) = 1 := by
      rw [show 2 * π * Complex.I * m * ((1 : ℝ) : ℂ) = m * (2 * π * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [h1]; simp

/-- `S(φ) = Σ_{u ∈ A} Λ(u) e(φ u)` for a finite set `A` (the paper's `S_i`, with
`A = {u ∈ J_i : u ≡ k_i (mod D_i)}`). -/
noncomputable def SA (A : Finset ℕ) (φ : ℝ) : ℂ := ∑ u ∈ A, (Λ u : ℂ) * ee (φ * u)

theorem continuous_SA (A : Finset ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun θ => SA A (f θ) := by
  unfold SA
  exact continuous_finsetSum _ fun u _ => continuous_const.mul (continuous_ee.comp (by fun_prop))

/-- The solutions `a₁u₁ + a₂u₂ + a₃u₃ = n` with `u_i ∈ A_i`. -/
def SolA (a : Fin 3 → ℤ) (n : ℤ) (A : Fin 3 → Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (A 0 ×ˢ A 1 ×ˢ A 2).filter fun u => a 0 * u.1 + a 1 * u.2.1 + a 2 * u.2.2 = n

/-- `Sol` is `SolA` for the sets `A_i = {u ∈ J_i : u ≡ k_i (mod D_i)}`. -/
theorem Sol_eq_SolA (a : Fin 3 → ℤ) (n : ℤ) (J : Fin 3 → Finset ℕ) (D : Fin 3 → ℕ)
    (k : Fin 3 → ℤ) :
    Sol a n J D k = SolA a n (fun i => (J i).filter fun u => (u : ℤ) ≡ k i [ZMOD D i]) := by
  ext u
  simp only [Sol, SolA, mem_filter, mem_product]
  tauto

theorem prod3_sum (A B C : Finset ℕ) (f g h : ℕ → ℂ) (e : ℂ) :
    (∑ x ∈ A, f x) * (∑ y ∈ B, g y) * (∑ z ∈ C, h z) * e =
      ∑ u ∈ A ×ˢ B ×ˢ C, f u.1 * g u.2.1 * h u.2.2 * e := by
  rw [sum_product, sum_mul_sum, sum_mul, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_product, sum_mul, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum, sum_mul]

/-- The integral representation of `𝒥*` (Section 6, definition of `𝒥*`):
`𝒥*(ϑ) = ∫₀¹ S₁(a₁θ + ϑ₁) S₂(a₂θ + ϑ₂) S₃(a₃θ + ϑ₃) e(-nθ) dθ`. -/
theorem Js_eq_integral (a : Fin 3 → ℤ) (n : ℤ) (A : Fin 3 → Finset ℕ) (ϑ : ℝ × ℝ × ℝ) :
    Js (SolA a n A) ϑ = ∫ θ in (0 : ℝ)..1, SA (A 0) (a 0 * θ + ϑ.1) * SA (A 1) (a 1 * θ + ϑ.2.1) *
      SA (A 2) (a 2 * θ + ϑ.2.2) * ee (-(n * θ)) := by
  have hpt : ∀ θ : ℝ, SA (A 0) (a 0 * θ + ϑ.1) * SA (A 1) (a 1 * θ + ϑ.2.1) *
      SA (A 2) (a 2 * θ + ϑ.2.2) * ee (-(n * θ)) =
      ∑ u ∈ A 0 ×ˢ A 1 ×ˢ A 2, (wt3 u : ℂ) * ee (ϑ.1 * u.1 + ϑ.2.1 * u.2.1 + ϑ.2.2 * u.2.2) *
        ee (((a 0 * u.1 + a 1 * u.2.1 + a 2 * u.2.2 - n : ℤ) : ℝ) * θ) := by
    intro θ
    unfold SA
    rw [prod3_sum]
    refine sum_congr rfl fun u _ => ?_
    simp only [wt3]
    have : ee ((a 0 * θ + ϑ.1) * u.1) * ee ((a 1 * θ + ϑ.2.1) * u.2.1) *
        ee ((a 2 * θ + ϑ.2.2) * u.2.2) * ee (-(n * θ)) =
        ee (ϑ.1 * u.1 + ϑ.2.1 * u.2.1 + ϑ.2.2 * u.2.2) *
          ee (((a 0 * u.1 + a 1 * u.2.1 + a 2 * u.2.2 - n : ℤ) : ℝ) * θ) := by
      rw [← ee_add, ← ee_add, ← ee_add, ← ee_add]; congr 1; push_cast; ring
    rw [mul_assoc (((Λ u.1 * Λ u.2.1 * Λ u.2.2 : ℝ)) : ℂ), ← this]
    push_cast
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro u _
    exact (continuous_const.mul (continuous_ee.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  simp_rw [intervalIntegral.integral_const_mul, integral_ee_int]
  unfold Js SolA
  rw [sum_filter]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : a 0 * u.1 + a 1 * u.2.1 + a 2 * u.2.2 = n
  · rw [if_pos h, if_pos (by rw [h]; ring), mul_one]
  · rw [if_neg h, if_neg (by intro h'; apply h; linarith), mul_zero]

/-- Parseval for `S(aθ + ϑ)` with `a ≠ 0` (display (`eq:parseval`)):
`∫₀¹ |S(aθ + ϑ)|² dθ = Σ_{u ∈ A} Λ(u)²`. -/
theorem integral_normSq_SA (A : Finset ℕ) {a : ℤ} (ha : a ≠ 0) (ϑ : ℝ) :
    ∫ θ in (0 : ℝ)..1, ‖SA A (a * θ + ϑ)‖ ^ 2 = ∑ u ∈ A, Λ u ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hpt : ∀ θ : ℝ, ((‖SA A (a * θ + ϑ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ u ∈ A, ∑ v ∈ A, (Λ u * Λ v : ℝ) * ee (ϑ * ((v : ℝ) - u)) *
        ee (((a * ((v : ℤ) - u) : ℤ) : ℝ) * θ) := by
    intro θ
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [SA, map_sum, map_mul, Complex.conj_ofReal, conj_ee, sum_mul, mul_sum]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    have : ee ((a * θ + ϑ) * v) * ee (-((a * θ + ϑ) * u)) =
        ee (ϑ * ((v : ℝ) - u)) * ee (((a * ((v : ℤ) - u) : ℤ) : ℝ) * θ) := by
      rw [← ee_add, ← ee_add]; congr 1; push_cast; ring
    rw [show ((Λ u * Λ v : ℝ) : ℂ) * ee (ϑ * ((v : ℝ) - u)) * ee (((a * ((v : ℤ) - u) : ℤ) : ℝ) * θ) =
      ((Λ u * Λ v : ℝ) : ℂ) * (ee (ϑ * ((v : ℝ) - u)) * ee (((a * ((v : ℤ) - u) : ℤ) : ℝ) * θ)) from
      mul_assoc _ _ _, ← this]
    push_cast
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro u _
    exact (continuous_finsetSum _ fun v _ => continuous_const.mul
      (continuous_ee.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hii : ∀ u : ℕ, ∫ θ in (0 : ℝ)..1, ∑ v ∈ A, ((Λ u * Λ v : ℝ) : ℂ) * ee (ϑ * ((v : ℝ) - u)) *
      ee (((a * ((v : ℤ) - u) : ℤ) : ℝ) * θ) = ∑ v ∈ A, ∫ θ in (0 : ℝ)..1,
        ((Λ u * Λ v : ℝ) : ℂ) * ee (ϑ * ((v : ℝ) - u)) * ee (((a * ((v : ℤ) - u) : ℤ) : ℝ) * θ) := by
    intro u
    rw [intervalIntegral.integral_finsetSum]
    intro v _
    exact (continuous_const.mul (continuous_ee.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  simp_rw [hii]
  simp_rw [intervalIntegral.integral_const_mul, integral_ee_int]
  push_cast
  refine sum_congr rfl fun u hu => ?_
  have : ∀ v : ℕ, (a * ((v : ℤ) - u) = 0 ↔ v = u) := by
    intro v
    constructor
    · intro h
      rcases mul_eq_zero.1 h with h | h
      · exact absurd h ha
      · omega
    · rintro rfl; ring
  simp_rw [this]
  simp [hu, sq]

/-- The last step of Lemma 6.1 (ii): if at every `θ` one of the three factors has `|f_r(θ)| ≤ M`,
and `∫₀¹ |f_r|² ≤ Q` for each `r`, then `|∫₀¹ f₁f₂f₃ e| ≤ (3/2) M Q` for `|e| ≤ 1`.
(The paper bounds the same integral by `2MQ` with Cauchy–Schwarz; `3/2` is from
`xy ≤ (x² + y²)/2`.) -/
theorem norm_integral_triple_le (f : Fin 3 → ℝ → ℂ) (e : ℝ → ℂ) (hf : ∀ r, Continuous (f r))
    (hec : Continuous e) (he : ∀ θ, ‖e θ‖ ≤ 1) {M Q : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ θ, ∃ r, ‖f r θ‖ ≤ M) (hQ : ∀ r, ∫ θ in (0 : ℝ)..1, ‖f r θ‖ ^ 2 ≤ Q) :
    ‖∫ θ in (0 : ℝ)..1, f 0 θ * f 1 θ * f 2 θ * e θ‖ ≤ 3 / 2 * M * Q := by
  have hpt : ∀ θ, ‖f 0 θ * f 1 θ * f 2 θ * e θ‖ ≤
      M / 2 * (‖f 0 θ‖ ^ 2 + ‖f 1 θ‖ ^ 2 + ‖f 2 θ‖ ^ 2) := by
    intro θ
    obtain ⟨r, hr⟩ := hM θ
    simp only [norm_mul]
    have n0 := norm_nonneg (f 0 θ); have n1 := norm_nonneg (f 1 θ)
    have n2 := norm_nonneg (f 2 θ); have ne := norm_nonneg (e θ)
    have h3 : ‖f 0 θ‖ * ‖f 1 θ‖ * ‖f 2 θ‖ * ‖e θ‖ ≤ ‖f 0 θ‖ * ‖f 1 θ‖ * ‖f 2 θ‖ :=
      mul_le_of_le_one_right (by positivity) (he θ)
    refine h3.trans ?_
    fin_cases r <;> simp at hr
    · nlinarith [mul_le_mul_of_nonneg_right hr (mul_nonneg n1 n2), sq_nonneg (‖f 1 θ‖ - ‖f 2 θ‖)]
    · nlinarith [mul_le_mul_of_nonneg_right hr (mul_nonneg n0 n2), sq_nonneg (‖f 0 θ‖ - ‖f 2 θ‖)]
    · nlinarith [mul_le_mul_of_nonneg_right hr (mul_nonneg n0 n1), sq_nonneg (‖f 0 θ‖ - ‖f 1 θ‖)]
  have hc2 : ∀ r, Continuous fun θ => ‖f r θ‖ ^ 2 := fun r => (hf r).norm.pow 2
  refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans ?_
  have i1 : Continuous fun θ => ‖f 0 θ * f 1 θ * f 2 θ * e θ‖ :=
    ((((hf 0).mul (hf 1)).mul (hf 2)).mul hec).norm
  have i2 : Continuous fun θ => M / 2 * (‖f 0 θ‖ ^ 2 + ‖f 1 θ‖ ^ 2 + ‖f 2 θ‖ ^ 2) :=
    continuous_const.mul (((hc2 0).add (hc2 1)).add (hc2 2))
  refine (intervalIntegral.integral_mono_on (by norm_num) (i1.intervalIntegrable _ _)
    (i2.intervalIntegrable _ _) (fun θ _ => hpt θ)).trans ?_
  have j0 : IntervalIntegrable (fun θ => ‖f 0 θ‖ ^ 2) MeasureTheory.volume 0 1 :=
    (hc2 0).intervalIntegrable _ _
  have j1 : IntervalIntegrable (fun θ => ‖f 1 θ‖ ^ 2) MeasureTheory.volume 0 1 :=
    (hc2 1).intervalIntegrable _ _
  have j2 : IntervalIntegrable (fun θ => ‖f 2 θ‖ ^ 2) MeasureTheory.volume 0 1 :=
    (hc2 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (j0.add j1) j2,
    intervalIntegral.integral_add j0 j1]
  have := hQ 0; have := hQ 1; have := hQ 2
  nlinarith


/-! ## Lemma 6.1 (ii), Claim 1: minor arcs from P2 -/

/-- Dirichlet's theorem with a reduced fraction. -/
theorem dirichlet_coprime (ξ : ℝ) {n : ℕ} (hn : 0 < n) :
    ∃ (b : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ n ∧ IsCoprime b (q : ℤ) ∧
      |ξ - b / q| ≤ 1 / (q * ((n : ℝ) + 1)) := by
  obtain ⟨j, k, hk0, hkn, hjk⟩ := Real.exists_int_int_abs_mul_sub_le ξ hn
  set g : ℕ := Int.gcd j k with hg
  have hg0 : 0 < g := Int.gcd_pos_of_ne_zero_right j hk0.ne'
  have hgj : (g : ℤ) ∣ j := Int.gcd_dvd_left j k
  have hgk : (g : ℤ) ∣ k := Int.gcd_dvd_right j k
  obtain ⟨j', hj'⟩ := hgj
  obtain ⟨k', hk'⟩ := hgk
  have hk'0 : 0 < k' := by
    rcases lt_trichotomy k' 0 with h | h | h
    · nlinarith [show (0:ℤ) < g by exact_mod_cast hg0]
    · rw [h, mul_zero] at hk'; omega
    · exact h
  have hcop : IsCoprime j' k' := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have := Int.gcd_div_gcd_div_gcd (i := j) (j := k) (by rw [← hg]; exact hg0)
    rw [← hg] at this
    rw [hj', hk', Int.mul_ediv_cancel_left _ (by exact_mod_cast hg0.ne'),
      Int.mul_ediv_cancel_left _ (by exact_mod_cast hg0.ne')] at this
    exact this
  refine ⟨j', k'.toNat, by omega, ?_, ?_, ?_⟩
  · have : k' ≤ k := by rw [hk']; nlinarith [show (1:ℤ) ≤ g by exact_mod_cast hg0]
    omega
  · rwa [Int.toNat_of_nonneg hk'0.le]
  · have hq : ((k'.toNat : ℕ) : ℝ) = (k' : ℝ) := by
      rw [show ((k'.toNat : ℕ) : ℝ) = ((k'.toNat : ℤ) : ℝ) by norm_cast, Int.toNat_of_nonneg hk'0.le]
    rw [hq]
    have hk'R : (0 : ℝ) < k' := by exact_mod_cast hk'0
    have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg0
    rw [hj', hk'] at hjk
    push_cast at hjk
    have h1 : |(k' : ℝ) * ξ - j'| ≤ 1 / ((n : ℝ) + 1) := by
      have : (g : ℝ) * |(k' : ℝ) * ξ - j'| ≤ 1 / ((n : ℝ) + 1) := by
        rw [← abs_of_pos (by linarith : (0:ℝ) < g), ← abs_mul]
        calc |(g : ℝ) * ((k' : ℝ) * ξ - j')| = |(g : ℝ) * k' * ξ - g * j'| := by ring_nf
          _ ≤ _ := hjk
      nlinarith [abs_nonneg ((k' : ℝ) * ξ - j')]
    have : ξ - j' / k' = ((k' : ℝ) * ξ - j') / k' := by field_simp
    rw [this, abs_div, abs_of_pos hk'R, div_le_iff₀ hk'R]
    calc |(k' : ℝ) * ξ - j'| ≤ 1 / ((n : ℝ) + 1) := h1
      _ = 1 / (k' * ((n : ℝ) + 1)) * k' := by field_simp

/-- `S_x(θ) = Σ_{u ≤ x} Λ(u) e(θu)`. -/
noncomputable def Sx (x : ℕ) (θ : ℝ) : ℂ := ∑ u ∈ Icc 1 x, (Λ u : ℂ) * ee (θ * u)

/-- The P2 step of Claim 1: if `φ'` is not within `P/X` of a fraction with denominator at most
`P`, then `|S_x(φ')| ≤ 3 C₂ L⁴ X P^{-1/2}` for every `x ≤ X` (using `P ≤ X^{2/5}`, `X/P ≥ 1`,
`log X ≤ L`). -/
theorem P2_minor {C₂ : ℝ} (h2 : P2K C₂) (hC₂ : 0 ≤ C₂) {X : ℕ} {L P : ℝ} (hP : 1 ≤ P)
    (hPX : P ≤ X) (hP25 : P ≤ (X : ℝ) ^ (2 / 5 : ℝ)) (hL : Real.log X ≤ L) (φ' : ℝ)
    (hφ' : ∀ (b : ℤ) (q : ℕ), 1 ≤ q → (q : ℝ) ≤ P → P / X < |φ' - b / q|) (x : ℕ) (hx : x ≤ X) :
    ‖Sx x φ'‖ ≤ 3 * C₂ * L ^ 4 * X / Real.sqrt P := by
  have hX1 : (1 : ℝ) ≤ X := hP.trans hPX
  have hXpos : (0 : ℝ) < X := by linarith
  have hL0 : 0 ≤ L := (Real.log_nonneg hX1).trans hL
  have hsP : 0 < Real.sqrt P := Real.sqrt_pos.2 (by linarith)
  have hRHS : 0 ≤ 3 * C₂ * L ^ 4 * X / Real.sqrt P := by positivity
  rcases Nat.lt_or_ge x 2 with hx2 | hx2
  · have : Sx x φ' = 0 := by
      unfold Sx
      refine sum_eq_zero fun u hu => ?_
      rw [mem_Icc] at hu
      have : u = 1 := by omega
      subst this; simp
    rw [this, norm_zero]; exact hRHS
  -- Dirichlet with `n = ⌊X/P⌋`
  set n := ⌊(X : ℝ) / P⌋₊ with hn
  have hXP : (1 : ℝ) ≤ X / P := by rw [le_div_iff₀ (by linarith)]; linarith
  have hn1 : 1 ≤ n := by rw [hn]; exact Nat.le_floor (by simpa using hXP)
  have hn_lt : (X : ℝ) / P < n + 1 := Nat.lt_floor_add_one _
  have hn_le : (n : ℝ) ≤ X / P := Nat.floor_le (by positivity)
  obtain ⟨b, q, hq1, hqn, hcop, hbq⟩ := dirichlet_coprime φ' (n := n) (by omega)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqn' : (q : ℝ) ≤ n := by exact_mod_cast hqn
  -- `|φ' - b/q| < P/(qX) ≤ P/X`
  have hb1 : |φ' - b / q| ≤ P / X := by
    refine hbq.trans ?_
    rw [div_le_div_iff₀ (by positivity) hXpos, one_mul]
    have : (X : ℝ) < (n + 1) * P := by rwa [div_lt_iff₀ (by linarith)] at hn_lt
    nlinarith
  have hqP : P < q := by
    by_contra h
    rw [not_lt] at h
    exact absurd hb1 (not_le.2 (hφ' b q hq1 h))
  have hb2 : |φ' - b / q| ≤ 1 / (q : ℝ) ^ 2 := by
    refine hbq.trans ?_
    apply one_div_le_one_div_of_le (by positivity)
    rw [sq]; nlinarith
  have hP2 := h2 φ' b q hq1 hcop hb2 x hx2
  refine hP2.trans ?_
  -- the three terms
  have hxX : (x : ℝ) ≤ X := by exact_mod_cast hx
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  have hlog : Real.log x ^ 4 ≤ L ^ 4 := by
    have h0 : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
    exact pow_le_pow_left₀ h0 ((Real.log_le_log (by exact_mod_cast (by omega : 0 < x)) hxX).trans hL) 4
  have hsq : Real.sqrt P ≤ Real.sqrt q := Real.sqrt_le_sqrt hqP.le
  have t1 : (x : ℝ) / Real.sqrt q ≤ X / Real.sqrt P :=
    div_le_div₀ (by positivity) hxX hsP hsq
  have t2 : (x : ℝ) ^ (4 / 5 : ℝ) ≤ X / Real.sqrt P := by
    have h1 : (x : ℝ) ^ (4 / 5 : ℝ) ≤ (X : ℝ) ^ (4 / 5 : ℝ) :=
      Real.rpow_le_rpow hx0 hxX (by norm_num)
    have h2' : Real.sqrt P ≤ (X : ℝ) ^ (1 / 5 : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num; exact hP25
    have h3 : (X : ℝ) ^ (4 / 5 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ) = X := by
      rw [← Real.rpow_add hXpos]; norm_num
    rw [le_div_iff₀ hsP]
    calc (x : ℝ) ^ (4 / 5 : ℝ) * Real.sqrt P ≤ (X : ℝ) ^ (4 / 5 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ) :=
          mul_le_mul h1 h2' hsP.le (by positivity)
      _ = X := h3
  have t3 : Real.sqrt x * Real.sqrt q ≤ X / Real.sqrt P := by
    have hqXP : (q : ℝ) ≤ X / P := hqn'.trans hn_le
    have h1 : Real.sqrt q ≤ Real.sqrt X / Real.sqrt P := by
      rw [← Real.sqrt_div' _ (by linarith : (0 : ℝ) ≤ P)]
      exact Real.sqrt_le_sqrt hqXP
    have h2' : Real.sqrt x ≤ Real.sqrt X := Real.sqrt_le_sqrt hxX
    calc Real.sqrt x * Real.sqrt q ≤ Real.sqrt X * (Real.sqrt X / Real.sqrt P) :=
          mul_le_mul h2' h1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = X / Real.sqrt P := by rw [← mul_div_assoc, Real.mul_self_sqrt hXpos.le]
  have hsum : (x : ℝ) / Real.sqrt q + (x : ℝ) ^ (4 / 5 : ℝ) + Real.sqrt x * Real.sqrt q ≤
      3 * (X / Real.sqrt P) := by linarith
  have hs0 : 0 ≤ (x : ℝ) / Real.sqrt q + (x : ℝ) ^ (4 / 5 : ℝ) + Real.sqrt x * Real.sqrt q := by
    positivity
  calc C₂ * Real.log x ^ 4 * ((x : ℝ) / Real.sqrt q + (x : ℝ) ^ (4 / 5 : ℝ) +
        Real.sqrt x * Real.sqrt q) ≤ C₂ * L ^ 4 * (3 * (X / Real.sqrt P)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hlog hC₂) hsum hs0 (by positivity)
    _ = 3 * C₂ * L ^ 4 * X / Real.sqrt P := by ring

/-- If `φ ∉ 𝔐'` (denominators at most `⌊GP⌋`, radius `P/X`) then `φ + c/D` is not within `P/X`
of a fraction with denominator at most `P`, for `1 ≤ D ≤ G` (Claim 1, first sentence). -/
theorem shift_not_major {G P X φ : ℝ} {Dd : ℕ} (hD : 1 ≤ Dd) (hDG : (Dd : ℝ) ≤ G) (hP : 0 ≤ P)
    (hφ : ¬ InMprime ⌊G * P⌋₊ (P / X) φ) (c : ℕ) :
    ∀ (b : ℤ) (q : ℕ), 1 ≤ q → (q : ℝ) ≤ P → P / X < |(φ + c / Dd) - b / q| := by
  intro b q hq hqP
  by_contra h
  rw [not_lt] at h
  apply hφ
  refine ⟨b * Dd - c * q, q * Dd, Nat.one_le_iff_ne_zero.2 (by positivity), ?_, ?_⟩
  · apply Nat.le_floor
    push_cast
    have : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    nlinarith
  · have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have hDR : (0 : ℝ) < Dd := by exact_mod_cast hD
    have : φ - ((b * Dd - c * q : ℤ) : ℝ) / ((q * Dd : ℕ) : ℝ) = (φ + c / Dd) - b / q := by
      push_cast; field_simp; ring
    rw [this]; exact h

/-- The residue-class decomposition of Section 6:
`S_i(φ) = D⁻¹ Σ_{c mod D} e(-c k/D) (S_y - S_x)(φ + c/D)` for `J = (x, y]`. -/
theorem SA_filter_eq {x y Dd : ℕ} (hxy : x ≤ y) (hD : 0 < Dd) (kk : ℤ) (φ : ℝ) :
    SA ((Ioc x y).filter fun u => (u : ℤ) ≡ kk [ZMOD Dd]) φ =
      (1 / Dd : ℂ) * ∑ c ∈ range Dd, ee (-((c : ℝ) * kk / Dd)) *
        (Sx y (φ + c / Dd) - Sx x (φ + c / Dd)) := by
  have hdiff : ∀ θ, Sx y θ - Sx x θ = ∑ u ∈ Ioc x y, (Λ u : ℂ) * ee (θ * u) := by
    intro θ
    unfold Sx
    rw [show Icc 1 y = Ioc 0 y from rfl, show Icc 1 x = Ioc 0 x from rfl,
      ← sum_Ioc_consecutive _ (Nat.zero_le x) hxy]
    ring
  simp_rw [hdiff, mul_sum]
  rw [sum_comm]
  unfold SA
  rw [sum_filter]
  refine sum_congr rfl fun u _ => ?_
  have horth := sum_ee_div hD ((u : ℤ) - kk)
  have hpt : ∀ c : ℕ, (1 / Dd : ℂ) * (ee (-((c : ℝ) * kk / Dd)) * ((Λ u : ℂ) * ee ((φ + c / Dd) * u))) =
      (1 / Dd : ℂ) * ((Λ u : ℂ) * ee (φ * u)) * ee ((c : ℝ) * (((u : ℤ) - kk : ℤ) : ℝ) / Dd) := by
    intro c
    have : ee (-((c : ℝ) * kk / Dd)) * ee ((φ + c / Dd) * u) =
        ee (φ * u) * ee ((c : ℝ) * (((u : ℤ) - kk : ℤ) : ℝ) / Dd) := by
      rw [← ee_add, ← ee_add]; congr 1; push_cast; ring
    linear_combination (1 / Dd : ℂ) * (Λ u : ℂ) * this
  simp_rw [hpt]
  rw [← mul_sum, horth]
  have hiff : (u : ℤ) ≡ kk [ZMOD Dd] ↔ (Dd : ℤ) ∣ (u : ℤ) - kk := by
    rw [Int.modEq_iff_dvd, dvd_sub_comm]
  by_cases h : (u : ℤ) ≡ kk [ZMOD Dd]
  · rw [if_pos h, if_pos (hiff.1 h)]
    have : (Dd : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
    field_simp
  · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]; simp

/-- **Lemma 6.1 (ii), Claim 1**: if `φ ∉ 𝔐'` then `|S_i(φ)| ≤ 6 C₂ L⁴ X P^{-1/2}`, for
`J_i = (x, y]` with `y ≤ X`, `1 ≤ D_i ≤ G`, from P2, `P ≤ X^{2/5}`, `X/P ≥ 1` ((C0)) and
`log X ≤ L`. -/
theorem claim1 {C₂ : ℝ} (h2 : P2K C₂) (hC₂ : 0 ≤ C₂) {X x y Dd : ℕ} {L P G : ℝ} (hP : 1 ≤ P)
    (hPX : P ≤ X) (hP25 : P ≤ (X : ℝ) ^ (2 / 5 : ℝ)) (hL : Real.log X ≤ L) (hxy : x ≤ y)
    (hyX : y ≤ X) (hD : 1 ≤ Dd) (hDG : (Dd : ℝ) ≤ G) (kk : ℤ) (φ : ℝ)
    (hφ : ¬ InMprime ⌊G * P⌋₊ (P / X) φ) :
    ‖SA ((Ioc x y).filter fun u => (u : ℤ) ≡ kk [ZMOD Dd]) φ‖ ≤ 6 * C₂ * L ^ 4 * X / Real.sqrt P := by
  rw [SA_filter_eq hxy (by omega) kk φ]
  set M := 3 * C₂ * L ^ 4 * X / Real.sqrt P
  have hc : ∀ c ∈ range Dd, ‖ee (-((c : ℝ) * kk / Dd)) * (Sx y (φ + c / Dd) - Sx x (φ + c / Dd))‖ ≤
      2 * M := by
    intro c _
    have hs := shift_not_major hD hDG (by linarith) hφ c
    rw [norm_mul, norm_ee, one_mul]
    refine (norm_sub_le _ _).trans ?_
    have := P2_minor h2 hC₂ hP hPX hP25 hL _ hs y hyX
    have := P2_minor h2 hC₂ hP hPX hP25 hL _ hs x (hxy.trans hyX)
    linarith
  have hDR : (0 : ℝ) < Dd := by exact_mod_cast hD
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum hc)) (norm_nonneg _)).trans
    (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul, norm_div, norm_one, Complex.norm_natCast]
  simp only [M]
  field_simp
  ring


/-- The sets `A_i = {u ∈ (x_i, y_i] : u ≡ k_i (mod D_i)}`. -/
def Aset (x y Dd : Fin 3 → ℕ) (kk : Fin 3 → ℤ) (i : Fin 3) : Finset ℕ :=
  (Ioc (x i) (y i)).filter fun u => (u : ℤ) ≡ kk i [ZMOD Dd i]

/-- **Lemma 6.1 (ii)** (`lem:rot`). Paper: D1 §6, Lemma `lem:rot` (ii), with its proof (Claims 1
and 2, then Cauchy–Schwarz and Parseval).
For `J_i = (x_i, y_i] ⊆ [1, X]`, `1 ≤ D_i ≤ G`, `|a_i| ≤ A`, `|ϑ_i| ≤ F`, the condition (C1) in
the form `2AF + 2AP/X < ⌊GP⌋⁻²` (the paper's (C1) with `F = 3KH2^{-μ}` and
`(GP)⁻² ≤ ⌊GP⌋⁻²` implies it), (C0) `P ≤ X^{2/5}`, `1 ≤ P ≤ X`, and the inputs P2 and P5:
if `|a_j ϑ_i - a_i ϑ_j| > 2AP/X` for some `i ≠ j`, then
`|𝒥*(ϑ)| ≤ 9 C₂ X² L⁵ P^{-1/2}`, with `L = ⌊log₂ X⌋ + 1`.
With the paper's `P = 2^{μ/8}` the right side is `B = 9 C₂ X² L⁵ 2^{-μ/16}`.
(The proof here gives the constant `6.57` in place of `8.76 ≤ 9`.) -/
theorem lemma61_ii {C₂ : ℝ} (h2 : P2K C₂) (hC₂ : 0 ≤ C₂) (h5 : P5) (a : Fin 3 → ℤ)
    (ha : ∀ i, a i ≠ 0) (n : ℤ) (x y Dd : Fin 3 → ℕ) (kk : Fin 3 → ℤ) {X : ℕ} {P G A F : ℝ}
    (hP : 1 ≤ P) (hPX : P ≤ X) (hP25 : P ≤ (X : ℝ) ^ (2 / 5 : ℝ)) (hxy : ∀ i, x i ≤ y i)
    (hyX : ∀ i, y i ≤ X) (hD : ∀ i, 1 ≤ Dd i) (hDG : ∀ i, (Dd i : ℝ) ≤ G)
    (hA : ∀ i, |(a i : ℝ)| ≤ A) (ϑ : Fin 3 → ℝ) (hϑ : ∀ i, |ϑ i| ≤ F)
    (hC1 : 2 * A * F + 2 * A * (P / X) < 1 / ((⌊G * P⌋₊ : ℕ) : ℝ) ^ 2)
    (hfar : ∃ i j, i ≠ j ∧ 2 * A * (P / X) < |(a j : ℝ) * ϑ i - a i * ϑ j|) :
    ‖Js (SolA a n (Aset x y Dd kk)) (ϑ 0, ϑ 1, ϑ 2)‖ ≤
      9 * C₂ * X ^ 2 * (Lof X : ℝ) ^ 5 / Real.sqrt P := by
  have hX1 : 1 ≤ X := by exact_mod_cast hP.trans hPX
  set L : ℝ := (Lof X : ℝ) with hLdef
  have hL0 : 0 ≤ L := Nat.cast_nonneg _
  have hlogL : Real.log X ≤ L := (log_le_L hX1).trans (by linarith)
  rw [Js_eq_integral]
  set f : Fin 3 → ℝ → ℂ := fun r θ => SA (Aset x y Dd kk r) (a r * θ + ϑ r) with hf
  have hfc : ∀ r, Continuous (f r) := fun r => continuous_SA _ (by fun_prop)
  set M := 6 * C₂ * L ^ 4 * X / Real.sqrt P with hM
  have hsP : 0 < Real.sqrt P := Real.sqrt_pos.2 (by linarith)
  have hM0 : 0 ≤ M := by positivity
  have hMpt : ∀ θ, ∃ r, ‖f r θ‖ ≤ M := by
    intro θ
    obtain ⟨i, j, hij, hfar'⟩ := hfar
    have hpair := pairing (D := ⌊G * P⌋₊) (θ := θ) (hA i) (hA j) (hϑ i) (hϑ j) hC1 hfar'
    by_cases hi : InMprime ⌊G * P⌋₊ (P / X) (a i * θ + ϑ i)
    · refine ⟨j, ?_⟩
      have hj : ¬ InMprime ⌊G * P⌋₊ (P / X) (a j * θ + ϑ j) := fun hj => hpair ⟨hi, hj⟩
      exact claim1 h2 hC₂ hP hPX hP25 hlogL (hxy j) (hyX j) (hD j) (hDG j) (kk j) _ hj
    · exact ⟨i, claim1 h2 hC₂ hP hPX hP25 hlogL (hxy i) (hyX i) (hD i) (hDG i) (kk i) _ hi⟩
  have hQ : ∀ r, ∫ θ in (0 : ℝ)..1, ‖f r θ‖ ^ 2 ≤ 0.73 * X * L := by
    intro r
    simp only [hf]
    rw [integral_normSq_SA _ (ha r)]
    refine le_trans ?_ (P5_sq h5 hX1)
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro u hu
    simp only [Aset, mem_filter, mem_Ioc] at hu
    rw [mem_Icc]
    exact ⟨by omega, hu.1.2.trans (hyX r)⟩
  have hmain := norm_integral_triple_le f (fun θ => ee (-(n * θ))) hfc
    (continuous_ee.comp (by fun_prop)) (fun θ => le_of_eq (norm_ee _)) hM0 hMpt hQ
  refine hmain.trans ?_
  simp only [hM]
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have e1 : 3 / 2 * (6 * C₂ * L ^ 4 * X / Real.sqrt P) * (0.73 * X * L) =
      6.57 * (C₂ * X ^ 2 * L ^ 5 / Real.sqrt P) := by ring
  have e2 : 9 * C₂ * X ^ 2 * L ^ 5 / Real.sqrt P = 9 * (C₂ * X ^ 2 * L ^ 5 / Real.sqrt P) := by ring
  rw [e1, e2]
  have : 0 ≤ C₂ * X ^ 2 * L ^ 5 / Real.sqrt P := by positivity
  linarith

end DigitSums.D1Main


#print axioms DigitSums.D1Main.P5_sq
#print axioms DigitSums.D1Main.lemma61_i
#print axioms DigitSums.D1Main.lemma61_ii
#print axioms DigitSums.D1Main.lemma61_iii
#print axioms DigitSums.D1Main.claim1
#print axioms DigitSums.D1Main.Js_eq_integral
#print axioms DigitSums.D1Main.integral_normSq_SA
#print axioms DigitSums.D1Main.eq_middle
#print axioms DigitSums.D1Main.section7_explicit
#print axioms DigitSums.D1Main.prop63_of_data
#print axioms DigitSums.D1Main.thm_main_explicit
#print axioms DigitSums.D1Main.explicit_le_shape
#print axioms DigitSums.D1Main.thm_main
