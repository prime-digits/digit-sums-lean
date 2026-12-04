import Mathlib
import DigitSums.D8RowB2b
import DigitSums.Classification
import DigitSums.PadicBorrows

/-!
# D8 Row 3, continued (work package D8-B4): Proposition `pv-prop:wg115-RB` (route B)

Paper: `papers-staging/D8-central-without-note/central_without_the_note.tex` (md5 9f926721…),
Subsection `pv-sec-wg115`, Lemma `pv-lem:wg115-M` and Proposition `pv-prop:wg115-RB`.

* Part A. The Taylor remainder of `e^{iz}` for real `z`: `‖e^{iz} - Σ_{j<t} (iz)^j/j!‖ ≤ |z|^t/t!`.
* Part B. The moment bound (Lemma `pv-lem:wg115-M`, in exponential form):
  `Σ_{m ≤ n} e^{λ D(m)} ≤ (n+1) cosh(λ)^L` for `n < 2^L`, and from it
  `Σ_{m ≤ n} D(m)^{2t} ≤ 2 (n+1) (2t)! λ^{-2t} e^{λ² L/2}`.
* Part C. The Wiener norm of `Y = 2s - s(n) - C` (`≤ 4L²`), the expansion, and
  `rbwith_one : RBwith 1 1`, hence `rbwith : RBwith 1 (11/4)` (the input of `thmBsup_of`).
-/

set_option autoImplicit false

namespace DigitSums.D8RowB2c

open Finset

/-! ## Part A: the Taylor remainder of `e^{iz}` -/

/-- The partial exponential sum `T_n(z) = Σ_{j<n} z^j / j!`. -/
noncomputable def Tn (n : ℕ) (z : ℂ) : ℂ := ∑ j ∈ range n, z ^ j / (j.factorial : ℂ)

theorem Tn_zero_arg (n : ℕ) : Tn (n + 1) 0 = 1 := by
  unfold Tn
  rw [sum_range_succ']
  simp

theorem hasDerivAt_Tn (n : ℕ) (z : ℂ) : HasDerivAt (Tn (n + 1)) (Tn n z) z := by
  induction n with
  | zero =>
    have : Tn 1 = fun _ => 1 := by funext w; simp [Tn]
    rw [this]; simpa [Tn] using hasDerivAt_const z (1 : ℂ)
  | succ n ih =>
    have hT : Tn (n + 1 + 1) = fun w => Tn (n + 1) w + w ^ (n + 1) / ((n + 1).factorial : ℂ) := by
      funext w; simp [Tn, sum_range_succ]
    rw [hT]
    have h2 : HasDerivAt (fun w : ℂ => w ^ (n + 1) / ((n + 1).factorial : ℂ))
        (((n + 1 : ℕ) : ℂ) * z ^ n / ((n + 1).factorial : ℂ)) z := by
      have := (hasDerivAt_pow (n + 1) z).div_const ((n + 1).factorial : ℂ)
      simpa using this
    have h3 : ((n + 1 : ℕ) : ℂ) * z ^ n / ((n + 1).factorial : ℂ) = z ^ n / (n.factorial : ℂ) := by
      rw [Nat.factorial_succ]; push_cast
      have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      field_simp
    have := ih.add h2
    rw [h3] at this
    convert this using 1
    simp [Tn, sum_range_succ]

/-- The Taylor remainder bound along a ray: for `|c| ≤ 1` and `x ≥ 0`,
`‖e^{icx} - T_n(icx)‖ ≤ x^n / n!`. -/
theorem taylor_ray (c : ℝ) (hc : |c| ≤ 1) (n : ℕ) : ∀ x : ℝ, 0 ≤ x →
    ‖Complex.exp (Complex.I * c * x) - Tn n (Complex.I * c * x)‖ ≤ x ^ n / n.factorial := by
  induction n with
  | zero =>
    intro x _
    simp only [Tn, range_zero, sum_empty, sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one]
    rw [show Complex.I * c * x = ((c * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.norm_exp_ofReal_mul_I]
  | succ n ih =>
    intro x hx
    set w : ℂ := Complex.I * c with hw
    have hwn : ‖w‖ ≤ 1 := by
      rw [hw, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact hc
    let f : ℝ → ℂ := fun y => Complex.exp (w * y) - Tn (n + 1) (w * y)
    let f' : ℝ → ℂ := fun y => w * (Complex.exp (w * y) - Tn n (w * y))
    have hderiv : ∀ y : ℝ, HasDerivAt f (f' y) y := by
      intro y
      have hg : HasDerivAt (fun z : ℂ => Complex.exp (w * z) - Tn (n + 1) (w * z))
          (w * (Complex.exp (w * y) - Tn n (w * y))) (y : ℂ) := by
        have h1 : HasDerivAt (fun z : ℂ => w * z) w (y : ℂ) := by
          simpa using (hasDerivAt_id (y : ℂ)).const_mul w
        have he := (Complex.hasDerivAt_exp (w * y)).comp (y : ℂ) h1
        have ht := (hasDerivAt_Tn n (w * y)).comp (y : ℂ) h1
        have := he.sub ht
        rw [show Complex.exp (w * ↑y) * w - Tn n (w * ↑y) * w =
          w * (Complex.exp (w * ↑y) - Tn n (w * ↑y)) by ring] at this
        exact this
      exact hg.comp_ofReal
    have hB : ∀ y : ℝ, HasDerivAt (fun y : ℝ => y ^ (n + 1) / ((n + 1).factorial : ℝ))
        (y ^ n / (n.factorial : ℝ)) y := by
      intro y
      have := (hasDerivAt_pow (n + 1) y).div_const ((n + 1).factorial : ℝ)
      convert this using 1
      rw [Nat.factorial_succ]; push_cast
      have : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      have : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := f) (f' := f')
      (a := 0) (b := x)
      (fun y _ => (hderiv y).continuousAt.continuousWithinAt)
      (fun y _ => (hderiv y).hasDerivWithinAt)
      (B := fun y : ℝ => y ^ (n + 1) / ((n + 1).factorial : ℝ)) (B' := fun y => y ^ n / n.factorial)
      (by simp [f, Tn_zero_arg]) hB
      (by
        intro y hy
        have hy0 : 0 ≤ y := hy.1
        have := ih y hy0
        simp only [f']
        rw [norm_mul]
        calc ‖w‖ * ‖Complex.exp (w * ↑y) - Tn n (w * ↑y)‖
            ≤ 1 * (y ^ n / n.factorial) :=
              mul_le_mul hwn (by simpa [hw] using this) (norm_nonneg _) zero_le_one
          _ = _ := one_mul _)
      (x := x) ⟨hx, le_rfl⟩
    simpa [f, hw] using key

/-- **Taylor remainder of `e^{iz}`**: for real `z`, `‖e^{iz} - Σ_{j<t}(iz)^j/j!‖ ≤ |z|^t / t!`. -/
theorem taylor_expI (z : ℝ) (t : ℕ) :
    ‖Complex.exp (Complex.I * z) - Tn t (Complex.I * z)‖ ≤ |z| ^ t / t.factorial := by
  rcases le_total 0 z with hz | hz
  · have := taylor_ray 1 (by simp) t z hz
    simpa [abs_of_nonneg hz] using this
  · have := taylor_ray (-1) (by simp) t (-z) (by linarith)
    have e : Complex.I * ((-1 : ℝ) : ℂ) * ((-z : ℝ) : ℂ) = Complex.I * z := by push_cast; ring
    rw [e] at this
    simpa [abs_of_nonpos hz] using this

/-! ## Part B: the moment bound (Lemma `pv-lem:wg115-M`, exponential form) -/

/-- `g_λ(n) = Σ_{0 ≤ m ≤ n} e^{λ (s(m) - s(n - m))}`. -/
noncomputable def gl (lam : ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ range (n + 1), Real.exp (lam * ((s m : ℝ) - s (n - m)))

theorem sum_range_two_mul (f : ℕ → ℝ) : ∀ N : ℕ,
    ∑ m ∈ range (2 * N), f m = ∑ j ∈ range N, (f (2 * j) + f (2 * j + 1))
  | 0 => by simp
  | N + 1 => by
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_two_mul f N, sum_range_succ]
    ring

/-- Odd `n`: `g_λ(2k+1) = (e^λ + e^{-λ}) g_λ(k)`. -/
theorem gl_odd (lam : ℝ) (k : ℕ) :
    gl lam (2 * k + 1) = (Real.exp lam + Real.exp (-lam)) * gl lam k := by
  unfold gl
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, sum_range_two_mul, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hjk : j ≤ k := by simp at hj; omega
  rw [show 2 * k + 1 - 2 * j = 2 * (k - j) + 1 by omega, show 2 * k + 1 - (2 * j + 1) = 2 * (k - j) by omega,
    s_two_mul, s_two_mul_add_one, s_two_mul, s_two_mul_add_one]
  push_cast
  rw [add_mul, ← Real.exp_add, ← Real.exp_add]
  rw [add_comm]
  congr 1 <;> congr 1 <;> ring

/-- Even `n ≥ 2`: `g_λ(2k+2) = g_λ(k+1) + g_λ(k)`. -/
theorem gl_even (lam : ℝ) (k : ℕ) : gl lam (2 * (k + 1)) = gl lam (k + 1) + gl lam k := by
  set f : ℕ → ℝ := fun m => Real.exp (lam * ((s m : ℝ) - s (2 * (k + 1) - m))) with hf
  have e0 : gl lam (2 * (k + 1)) = ∑ m ∈ range (2 * (k + 1)), f m + f (2 * (k + 1)) := by
    unfold gl; rw [sum_range_succ]
  have e1 := sum_range_two_mul f (k + 1)
  have e2 : ∑ j ∈ range (k + 1), f (2 * j) + f (2 * (k + 1)) = gl lam (k + 1) := by
    have ea : ∑ j ∈ range (k + 1), f (2 * j) =
        ∑ j ∈ range (k + 1), Real.exp (lam * ((s j : ℝ) - s (k + 1 - j))) := by
      apply sum_congr rfl
      intro j hj
      have hjk : j ≤ k := by simp at hj; omega
      simp only [hf]
      rw [show 2 * (k + 1) - 2 * j = 2 * (k + 1 - j) by omega, s_two_mul, s_two_mul]
    have eb : f (2 * (k + 1)) = Real.exp (lam * ((s (k + 1) : ℝ) - s (k + 1 - (k + 1)))) := by
      simp only [hf]
      rw [Nat.sub_self, Nat.sub_self, s_two_mul]
    have ec : gl lam (k + 1) = ∑ j ∈ range (k + 1), Real.exp (lam * ((s j : ℝ) - s (k + 1 - j))) +
        Real.exp (lam * ((s (k + 1) : ℝ) - s (k + 1 - (k + 1)))) := by
      unfold gl; exact sum_range_succ _ _
    rw [ea, eb, ec]
  have e3 : ∑ j ∈ range (k + 1), f (2 * j + 1) = gl lam k := by
    unfold gl
    apply sum_congr rfl
    intro j hj
    have hjk : j ≤ k := by simp at hj; omega
    simp only [hf]
    rw [show 2 * (k + 1) - (2 * j + 1) = 2 * (k - j) + 1 by omega, s_two_mul_add_one,
      s_two_mul_add_one]
    push_cast
    congr 1; ring
  rw [e0, e1, sum_add_distrib]; linarith [e2, e3]

/-- **Exponential moment** of `D(m) = s(m) - s(n-m)`: for `n < 2^L` and real `λ`,
`Σ_{m ≤ n} e^{λ D(m)} ≤ (n+1) cosh(λ)^L`. (This is the carry-chain count of Lemma
`pv-lem:wg115-M` in generating-function form: odd `n` multiplies by `2cosh λ`, even `n`
splits as `g(k+1) + g(k)`.) -/
theorem gl_le (lam : ℝ) : ∀ L n : ℕ, n < 2 ^ L → gl lam n ≤ (n + 1) * Real.cosh lam ^ L := by
  have hc : 1 ≤ Real.cosh lam := Real.one_le_cosh lam
  intro L
  induction L with
  | zero =>
    intro n hn
    have : n = 0 := by simpa using hn
    subst this
    simp [gl]
  | succ L ih =>
    intro n hn
    have hcL : 1 ≤ Real.cosh lam ^ L := one_le_pow₀ hc
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rcases k with _ | k
      · simp only [mul_zero]
        have : gl lam 0 = 1 := by simp [gl]
        rw [this]; simp only [CharP.cast_eq_zero, zero_add, one_mul]; exact one_le_pow₀ hc
      · rw [gl_even]
        have h1 := ih (k + 1) (by rw [pow_succ] at hn; omega)
        have h2 := ih k (by rw [pow_succ] at hn; omega)
        rw [pow_succ]
        push_cast at h1 h2 ⊢
        have : 0 ≤ Real.cosh lam ^ L := by positivity
        have h3 : Real.cosh lam ^ L ≤ Real.cosh lam ^ L * Real.cosh lam := le_mul_of_one_le_right this hc
        have h4 : (0 : ℝ) ≤ 2 * ((k : ℝ) + 1) + 1 := by positivity
        calc gl lam (k + 1) + gl lam k ≤ (2 * ((k : ℝ) + 1) + 1) * Real.cosh lam ^ L := by linarith
          _ ≤ _ := mul_le_mul_of_nonneg_left h3 h4
    · rw [gl_odd]
      have h1 := ih k (by rw [pow_succ] at hn; omega)
      have hce : Real.exp lam + Real.exp (-lam) = 2 * Real.cosh lam := by
        rw [Real.cosh_eq]; ring
      rw [hce, pow_succ]
      push_cast
      have : 0 ≤ Real.cosh lam := by linarith
      calc 2 * Real.cosh lam * gl lam k ≤ 2 * Real.cosh lam * ((k + 1) * Real.cosh lam ^ L) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = _ := by ring

/-- `D(m) = s(m) - s(n-m)` (as a real number). -/
noncomputable def Dm (n m : ℕ) : ℝ := (s m : ℝ) - s (n - m)

/-- **Moment bound** (Lemma `pv-lem:wg115-M`, exponential form): for `n < 2^L`, `λ > 0`,
`Σ_{m ≤ n} D(m)^{2t} ≤ 2 (n+1) (2t)! λ^{-2t} cosh(λ)^L`. -/
theorem moment_le (n L t : ℕ) (hn : n < 2 ^ L) (lam : ℝ) (hlam : 0 < lam) :
    ∑ m ∈ range (n + 1), Dm n m ^ (2 * t) ≤
      2 * (n + 1) * (2 * t).factorial / lam ^ (2 * t) * Real.cosh lam ^ L := by
  have hpt : ∀ m, Dm n m ^ (2 * t) ≤ (2 * t).factorial / lam ^ (2 * t) *
      (Real.exp (lam * Dm n m) + Real.exp (-lam * Dm n m)) := by
    intro m
    set D := Dm n m
    have hl : 0 < lam ^ (2 * t) := by positivity
    have hf : (0 : ℝ) < (2 * t).factorial := by exact_mod_cast Nat.factorial_pos _
    have h1 := Real.pow_div_factorial_le_exp _ (abs_nonneg (lam * D)) (2 * t)
    have h2 : Real.exp |lam * D| ≤ Real.exp (lam * D) + Real.exp (-lam * D) := by
      rcases le_total 0 (lam * D) with h | h
      · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-lam * D)]
      · rw [abs_of_nonpos h, show -(lam * D) = -lam * D by ring]; linarith [Real.exp_pos (lam * D)]
    have h3 : |lam * D| ^ (2 * t) = lam ^ (2 * t) * D ^ (2 * t) := by
      rw [pow_mul, sq_abs, ← pow_mul, mul_pow]
    rw [h3, div_le_iff₀ hf] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hl]
    nlinarith
  calc ∑ m ∈ range (n + 1), Dm n m ^ (2 * t)
      ≤ ∑ m ∈ range (n + 1), (2 * t).factorial / lam ^ (2 * t) *
          (Real.exp (lam * Dm n m) + Real.exp (-lam * Dm n m)) := sum_le_sum (fun m _ => hpt m)
    _ = (2 * t).factorial / lam ^ (2 * t) * (gl lam n + gl (-lam) n) := by
        rw [← mul_sum, sum_add_distrib]; rfl
    _ ≤ (2 * t).factorial / lam ^ (2 * t) * ((n + 1) * Real.cosh lam ^ L + (n + 1) * Real.cosh lam ^ L) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := gl_le (-lam) L n hn
        rw [Real.cosh_neg] at this
        exact add_le_add (gl_le lam L n hn) this
    _ = _ := by ring

/-! ## Part C: Proposition `pv-prop:wg115-RB` -/

open DigitSums.D8Coverage DigitSums.D8RowB2 DigitSums.D8RowB2b

/-- `C(u) = Σ_{j=1}^{L-1} c_j(u)` is the number of borrows in `n - u` (`0 ≤ u ≤ n < 2^L`):
`s(u) + s(n-u) = s(n) + C(u)` (the identity behind `eq:wg14-D`). -/
theorem s_add_s_sub (n L u : ℕ) (hnL : n < 2 ^ L) (hu : u ≤ n) :
    s u + s (n - u) = s n + Cb n L u := by
  have h := (lemma_padic_a (N := fun j => n.testBit j) hnL (fun j _ => rfl) hu).2
  have hb := betaN_eq_of_low (N := fun j => n.testBit j) hnL (fun j _ => rfl) hu
  rw [h, hb]
  congr 1
  rw [card_filter]
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL; simp [Cb]
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  unfold Cb bor
  rw [sum_range_succ, sum_Ico_eq_sum_range, show L' + 1 - 1 = L' by omega]
  have hlast : ¬ (n % 2 ^ (L' + 1) < u % 2 ^ (L' + 1)) := by
    rw [Nat.mod_eq_of_lt hnL, Nat.mod_eq_of_lt (by omega)]; omega
  rw [if_neg hlast, add_zero]
  apply sum_congr rfl
  intro j _
  rw [add_comm 1 j]

/-- `Y(m) = 2 Σ_{j<L} m_j - s(n) - C(m)` on `ℤ/2^L` (read on `[0, 2^L)`). -/
noncomputable def Yr (n L m : ℕ) : ℝ := 2 * (∑ j ∈ range L, (bit m j : ℝ)) - s n - Cb n L m

/-- `D(m) = Y(m)` for `0 ≤ m ≤ n < 2^L` (`eq:wg14-D`). -/
theorem Dm_eq_Yr (n L m : ℕ) (hnL : n < 2 ^ L) (hm : m ≤ n) : Dm n m = Yr n L m := by
  have h := s_add_s_sub n L m hnL hm
  have hs : (s m : ℝ) = ∑ j ∈ range L, (bit m j : ℝ) := by
    rw [s_eq_sum_bit (lt_of_le_of_lt hm hnL)]; push_cast; rfl
  have h' : ((s m + s (n - m) : ℕ) : ℝ) = ((s n + Cb n L m : ℕ) : ℝ) := by rw [h]
  push_cast at h'
  unfold Dm Yr
  rw [← hs]; linarith

/-- `(-1)^{D(m)}` at `α = 1/2`: `e((1/2+δ) D(m)) = (-1)^{s(n)} (-1)^{C(m)} e^{i 2π δ D(m)}`. -/
theorem e_half_D (n L m : ℕ) (hnL : n < 2 ^ L) (hm : m ≤ n) (α δ : ℝ) (hα : α = 1 / 2 + δ) :
    Complex.exp (2 * Real.pi * Complex.I * (α * ((s m : ℝ) - s (n - m)))) =
      (-1) ^ (s n) * (-1) ^ (Cb n L m) * Complex.exp (Complex.I * ((2 * Real.pi * δ * Dm n m : ℝ))) := by
  have h := s_add_s_sub n L m hnL hm
  have hD : ((s m : ℝ) - s (n - m)) = 2 * (s m : ℝ) - s n - Cb n L m := by
    have h' : ((s m + s (n - m) : ℕ) : ℝ) = ((s n + Cb n L m : ℕ) : ℝ) := by rw [h]
    push_cast at h'; linarith
  have e1 : ∀ k : ℕ, Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
    intro k; rw [Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow]
  have e2 : ∀ k : ℕ, Complex.exp (-((k : ℂ) * (Real.pi * Complex.I))) = (-1) ^ k := by
    intro k
    rw [Complex.exp_neg, Complex.exp_natCast_mul, Complex.exp_pi_mul_I]
    rcases neg_one_pow_eq_or ℂ k with h | h <;> rw [h] <;> norm_num
  subst hα
  have split : 2 * Real.pi * Complex.I * ((1 / 2 + δ) * ((s m : ℝ) - s (n - m)) : ℝ) =
      (s m : ℂ) * (2 * Real.pi * Complex.I) + -((s n : ℂ) * (Real.pi * Complex.I)) +
        -((Cb n L m : ℂ) * (Real.pi * Complex.I)) + Complex.I * ((2 * Real.pi * δ * Dm n m : ℝ)) := by
    unfold Dm; rw [hD]; push_cast; ring
  push_cast at split ⊢
  rw [split, Complex.exp_add, Complex.exp_add, Complex.exp_add, e1, e2, e2]
  ring

/-- `‖Y‖_{A(ℤ/2^L)} ≤ 4L²` for `L ≥ 4` (the Wiener norm of `Y` in the proof of
Proposition `pv-prop:wg115-RB`; the paper gets `3/2 L² + 15/2 L - 2`). -/
theorem W_Yr (n L : ℕ) (hnL : n < 2 ^ L) (hL : 4 ≤ L) :
    D8Analytic5.W (2 ^ L) (fun m => (Yr n L m : ℂ)) ≤ 4 * (L : ℝ) ^ 2 := by
  have hbit : ∀ j ∈ range L, D8Analytic5.W (2 ^ L) (fun m => (bit m j : ℂ)) ≤ L + 1 := by
    intro j hj
    have hj' : j + 1 ≤ L := by simp at hj; omega
    have := D8Analytic5.W_block L j 1 1 (by norm_num) hj'
    rw [D8Analytic5.W_congr _ (g := fun x => if (x / 2 ^ j) % 2 ^ 1 = 1 then 1 else 0) (fun x _ => ?_)]
    · refine this.trans ?_; push_cast; have : (j : ℝ) + 1 ≤ L := by exact_mod_cast hj'
      linarith
    · unfold bit; rw [pow_one]
      rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ j) with h | h <;> simp [h]
  have hbor : ∀ j ∈ Ico 1 L, D8Analytic5.W (2 ^ L) (fun m => (bor n j m : ℂ)) ≤ L + 1 := by
    intro j hj
    have hjL : j ≤ L := by simp at hj; omega
    have hlt : n % 2 ^ j < 2 ^ j := Nat.mod_lt _ (by positivity)
    have := D8Analytic5.W_interval L j (n % 2 ^ j + 1) (2 ^ j - (n % 2 ^ j + 1)) hjL (by omega)
    rw [D8Analytic5.W_congr _ (g := fun x => if n % 2 ^ j + 1 ≤ x % 2 ^ j ∧
        x % 2 ^ j < n % 2 ^ j + 1 + (2 ^ j - (n % 2 ^ j + 1)) then 1 else 0) (fun x _ => ?_)]
    · refine this.trans ?_; have : (j : ℝ) ≤ L := by exact_mod_cast hjL
      linarith
    · have hx : x % 2 ^ j < 2 ^ j := Nat.mod_lt _ (by positivity)
      unfold bor
      by_cases hc : n % 2 ^ j < x % 2 ^ j
      · rw [if_pos hc, if_pos ⟨by omega, by omega⟩]; simp
      · rw [if_neg hc, if_neg (by omega)]; simp
  have hsn : (s n : ℝ) ≤ L := by
    rw [s_eq_sum_bit hnL]; push_cast
    calc ∑ j ∈ range L, (bit n j : ℝ) ≤ ∑ j ∈ range L, (1 : ℝ) :=
          sum_le_sum (fun j _ => by exact_mod_cast bit_le_one n j)
      _ = L := by simp
  have hsplit : (fun m => (Yr n L m : ℂ)) = fun m =>
      (∑ j ∈ range L, (2 : ℂ) * (bit m j : ℂ)) + ((-(s n : ℂ)) * 1 +
        ∑ j ∈ Ico 1 L, (-1 : ℂ) * (bor n j m : ℂ)) := by
    funext m; unfold Yr Cb; push_cast
    simp only [neg_one_mul, sum_neg_distrib, ← mul_sum]; ring
  rw [hsplit]
  refine (D8Analytic5.W_add _ _ _).trans ?_
  refine (add_le_add (D8Analytic5.W_sum _ _ _) (D8Analytic5.W_add _ _ _)).trans ?_
  have h1 : ∑ j ∈ range L, D8Analytic5.W (2 ^ L) (fun m => (2 : ℂ) * (bit m j : ℂ)) ≤
      ∑ j ∈ range L, (2 * ((L : ℝ) + 1)) := by
    apply sum_le_sum; intro j hj
    rw [D8Analytic5.W_smul]; simp only [Complex.norm_ofNat]
    linarith [hbit j hj]
  have h2 : D8Analytic5.W (2 ^ L) (fun m => (-(s n : ℂ)) * 1) ≤ L := by
    rw [D8Analytic5.W_smul, norm_neg, Complex.norm_natCast]
    calc (s n : ℝ) * D8Analytic5.W (2 ^ L) (fun _ => 1) ≤ (s n : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (D8Analytic5.W_one L) (by positivity)
      _ ≤ L := by linarith
  have h3 : D8Analytic5.W (2 ^ L) (fun m => ∑ j ∈ Ico 1 L, (-1 : ℂ) * (bor n j m : ℂ)) ≤
      ∑ j ∈ Ico 1 L, ((L : ℝ) + 1) := by
    refine (D8Analytic5.W_sum _ _ _).trans (sum_le_sum ?_)
    intro j hj
    rw [D8Analytic5.W_smul, norm_neg, norm_one, one_mul]; exact hbor j hj
  simp only [sum_const, card_range, Nat.card_Ico, nsmul_eq_mul] at h1 h3
  have hL' : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hc : ((L - 1 : ℕ) : ℝ) ≤ L := by
    rw [Nat.cast_sub (by omega)]; linarith
  have : ((L - 1 : ℕ) : ℝ) * ((L : ℝ) + 1) ≤ (L : ℝ) * (L + 1) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  nlinarith

/-- Submultiplicativity iterated: `‖f^j‖_{A(ℤ/2^L)} ≤ ‖f‖_A^j`. -/
theorem W_pow_le (L : ℕ) (f : ℕ → ℂ) :
    ∀ j : ℕ, D8Analytic5.W (2 ^ L) (fun x => f x ^ j) ≤ D8Analytic5.W (2 ^ L) f ^ j
  | 0 => by simpa using D8Analytic5.W_one L
  | j + 1 => by
    have := D8Analytic5.W_mul_le (2 ^ L) Nat.one_le_two_pow (fun x => f x ^ j) f
    simp only [pow_succ]
    exact this.trans (mul_le_mul_of_nonneg_right (W_pow_le L f j) (D8Analytic5.W_nonneg _ _))

/-! ### The constants -/

theorem Kc_ge : 1 ≤ Kc 1 := by
  unfold Kc
  have : (1 : ℝ) ≤ Real.sqrt (1 + 10) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  nlinarith

theorem Kc_le : Kc 1 ≤ 2 ^ 19 := by
  unfold Kc
  have : Real.sqrt (1 + 10) ≤ 4 := by
    rw [show (4 : ℝ) = Real.sqrt 16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  nlinarith

theorem CT_eq : CT 1 = 8 * Real.pi ^ 2 * Real.exp 1 ^ 2 * Kc 1 ^ 2 := rfl

theorem CT_ge : 10 ≤ CT 1 := by
  rw [CT_eq]
  have hp : 3 ≤ Real.pi := Real.pi_gt_three.le
  have he : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hK := Kc_ge
  have h1 : 9 ≤ Real.pi ^ 2 := by nlinarith
  have h2 : 4 ≤ Real.exp 1 ^ 2 := by nlinarith
  have h3 : 1 ≤ Kc 1 ^ 2 := by nlinarith
  have h4 : 36 ≤ Real.pi ^ 2 * Real.exp 1 ^ 2 := by nlinarith
  nlinarith

theorem log_ge (L : ℕ) (hL : 2 ^ 48 ≤ L) : 33 ≤ Real.log L := by
  have hL' : (2 : ℝ) ^ 48 ≤ L := by exact_mod_cast hL
  have h := Real.log_le_log (by positivity) hL'
  rw [Real.log_pow] at h
  have := Real.log_two_gt_d9
  push_cast at h; linarith

theorem eta_le (L : ℕ) (hL : 1 ≤ L) : etaB 1 L ≤ Kc 1 := by
  unfold etaB
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hl0 : 0 ≤ Real.log L := Real.log_nonneg hL'
  have hl : Real.log L / L ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < L by linarith)]
  have : Real.sqrt (Real.log L / L) ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hl
  have := Kc_ge
  nlinarith [Real.sqrt_nonneg (Real.log L / L)]

theorem eta_sq (L : ℕ) (hL : 1 ≤ L) : etaB 1 L ^ 2 * L = Kc 1 ^ 2 * Real.log L := by
  unfold etaB
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hl0 : 0 ≤ Real.log L / L := div_nonneg (Real.log_nonneg (by exact_mod_cast hL)) hL'.le
  rw [mul_pow, Real.sq_sqrt hl0]; field_simp

/-- The coefficient bound of route B: `t (1 + 8πηL²)^t ≤ e^{3 C_T (ln L)²}` for `t ≤ C_T ln L + 2`
and `L ≥ 2^48`. -/
theorem pbound_num (L : ℕ) (hL : 2 ^ 48 ≤ L) (t : ℕ) (ht : (t : ℝ) ≤ CT 1 * Real.log L + 2) :
    (t : ℝ) * (1 + 2 * Real.pi * etaB 1 L * (4 * (L : ℝ) ^ 2)) ^ t ≤
      Real.exp (3 * CT 1 * Real.log L ^ 2) := by
  set ℓ := Real.log L with hℓ
  have hℓ33 := log_ge L hL
  have hL1 : 1 ≤ L := le_trans (Nat.one_le_two_pow) hL
  have hLr : (2 : ℝ) ^ 48 ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith [show (0 : ℝ) < 2 ^ 48 by positivity]
  have hη := eta_le L hL1
  have hη0 : 0 ≤ etaB 1 L := by unfold etaB; have := Kc_ge; positivity
  have hK1 := Kc_ge
  have hK2 := Kc_le
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  set a := 2 * Real.pi * etaB 1 L * (4 * (L : ℝ) ^ 2) with ha
  have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  have hKL : 1 ≤ Kc 1 * (L : ℝ) ^ 2 := by nlinarith
  have ha1 : 1 + a ≤ 32 * Kc 1 * (L : ℝ) ^ 2 := by
    have : a ≤ 8 * Real.pi * (Kc 1 * (L : ℝ) ^ 2) := by
      rw [ha]; have := mul_le_mul_of_nonneg_left hη (show (0 : ℝ) ≤ 8 * Real.pi * (L : ℝ) ^ 2 by positivity)
      nlinarith
    nlinarith [Real.pi_pos]
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hsq : (1 + a) ^ 2 ≤ Real.exp (5 / 2 * ℓ) ^ 2 := by
    rw [← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * (5 / 2 * ℓ) = 5 * ℓ by push_cast; ring,
      show 5 * ℓ = (5 : ℕ) * ℓ by norm_num, Real.exp_natCast_mul, hℓ, Real.exp_log hL0]
    calc (1 + a) ^ 2 ≤ (32 * Kc 1 * (L : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) ha1 2
      _ = (32 * Kc 1) ^ 2 * (L : ℝ) ^ 4 := by ring
      _ ≤ (2 : ℝ) ^ 48 * (L : ℝ) ^ 4 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : 32 * Kc 1 ≤ 2 ^ 24 := by nlinarith
          nlinarith
      _ ≤ (L : ℝ) * (L : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hLr (by positivity)
      _ = (L : ℝ) ^ 5 := by ring
  have hab : 1 + a ≤ Real.exp (5 / 2 * ℓ) :=
    (pow_le_pow_iff_left₀ (by linarith) (Real.exp_pos _).le (by norm_num)).1 hsq
  have hpow : (1 + a) ^ t ≤ Real.exp (t * (5 / 2 * ℓ)) := by
    rw [Real.exp_natCast_mul]; exact pow_le_pow_left₀ (by linarith) hab t
  have ht0 : (t : ℝ) ≤ Real.exp t := by linarith [Real.add_one_le_exp (t : ℝ)]
  have hC := CT_ge
  calc (t : ℝ) * (1 + a) ^ t ≤ Real.exp t * Real.exp (t * (5 / 2 * ℓ)) :=
        mul_le_mul ht0 hpow (by positivity) (Real.exp_pos _).le
    _ = Real.exp (t * (1 + 5 / 2 * ℓ)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (3 * CT 1 * ℓ ^ 2) := by
        apply Real.exp_le_exp.2
        have h1 : (t : ℝ) * (1 + 5 / 2 * ℓ) ≤ (CT 1 * ℓ + 2) * (1 + 5 / 2 * ℓ) :=
          mul_le_mul_of_nonneg_right ht (by linarith)
        nlinarith

/-- The base of the error estimate: `2 (2πη)² e L / t ≤ e^{-1}` when `C_T ln L ≤ t`. -/
theorem base_le (L : ℕ) (hL : 1 ≤ L) (t : ℕ) (ht0 : 0 < t) (ht : CT 1 * Real.log L ≤ t) :
    2 * (2 * Real.pi * etaB 1 L) ^ 2 * Real.exp 1 * L / t ≤ Real.exp (-1) := by
  have he := eta_sq L hL
  have htr : (0 : ℝ) < t := by exact_mod_cast ht0
  have hE : 0 < Real.exp 1 := Real.exp_pos 1
  rw [Real.exp_neg, div_le_iff₀ htr]
  have : 2 * (2 * Real.pi * etaB 1 L) ^ 2 * Real.exp 1 * L = CT 1 * Real.log L / Real.exp 1 := by
    calc 2 * (2 * Real.pi * etaB 1 L) ^ 2 * Real.exp 1 * L
        = 8 * Real.pi ^ 2 * Real.exp 1 * (etaB 1 L ^ 2 * L) := by ring
      _ = 8 * Real.pi ^ 2 * Real.exp 1 * (Kc 1 ^ 2 * Real.log L) := by rw [he]
      _ = _ := by rw [CT_eq]; field_simp
  rw [this, div_eq_mul_inv, mul_comm (Real.exp 1)⁻¹]
  exact mul_le_mul_of_nonneg_right ht (by positivity)

theorem fact_two_mul_le (t : ℕ) : ((2 * t).factorial : ℝ) ≤ 4 ^ t * (t.factorial : ℝ) ^ 2 := by
  have h := Nat.choose_mul_factorial_mul_factorial (show t ≤ 2 * t by omega)
  rw [show 2 * t - t = t by omega] at h
  have hc : ((2 * t).choose t : ℝ) ≤ 4 ^ t := by
    rw [← Nat.centralBinom_eq_two_mul_choose]; exact_mod_cast Nat.centralBinom_le_four_pow t
  have : ((2 * t).factorial : ℝ) = ((2 * t).choose t : ℝ) * (t.factorial : ℝ) ^ 2 := by
    rw [← h]; push_cast; ring
  rw [this]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

/-- **The `L²` size of the Taylor error** (proof of Proposition `pv-prop:wg115-RB`, "The error"):
with `c = 2πη`, `Σ_{m ≤ n} (c^t |D(m)|^t / t!)² ≤ 2 (n+1) e^{-t}` whenever
`2 c² e L / t ≤ e^{-1}`. (The paper's bound is `(n+1) e^{-t}`, via Lemma `pv-lem:wg115-M`; the
exponential-moment route used here costs the factor `2`.) -/
theorem err_sum (n L t : ℕ) (hn : n < 2 ^ L) (hL : 0 < L) (ht : 0 < t) (c : ℝ) (hc : 0 ≤ c)
    (hbase : 2 * c ^ 2 * Real.exp 1 * L / t ≤ Real.exp (-1)) :
    ∑ m ∈ range (n + 1), (c ^ t * |Dm n m| ^ t / t.factorial) ^ 2 ≤ 2 * (n + 1) * Real.exp (-t) := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have htr : (0 : ℝ) < t := by exact_mod_cast ht
  set lam := Real.sqrt (2 * t / L) with hlam
  have hq : (0 : ℝ) < 2 * t / L := by positivity
  have hlam0 : 0 < lam := Real.sqrt_pos.2 hq
  have hlam2 : lam ^ 2 = 2 * t / L := Real.sq_sqrt hq.le
  have hmom := moment_le n L t hn lam hlam0
  have hcosh : Real.cosh lam ^ L ≤ Real.exp t := by
    calc Real.cosh lam ^ L ≤ Real.exp (lam ^ 2 / 2) ^ L :=
          pow_le_pow_left₀ (by linarith [Real.one_le_cosh lam]) (Real.cosh_le_exp_half_sq lam) L
      _ = Real.exp t := by
          rw [← Real.exp_natCast_mul, hlam2]; congr 1; field_simp
  have hlamt : lam ^ (2 * t) = (2 * t / L) ^ t := by rw [pow_mul, hlam2]
  have hf := fact_two_mul_le t
  have hft : (0 : ℝ) < t.factorial := by exact_mod_cast Nat.factorial_pos t
  have hterm : ∀ m, (c ^ t * |Dm n m| ^ t / t.factorial) ^ 2 =
      c ^ (2 * t) / (t.factorial : ℝ) ^ 2 * Dm n m ^ (2 * t) := by
    intro m
    rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, show t * 2 = 2 * t by ring, pow_mul |Dm n m|, sq_abs,
      ← pow_mul]; ring
  simp_rw [hterm]
  rw [← mul_sum]
  have hA : 0 ≤ c ^ (2 * t) / (t.factorial : ℝ) ^ 2 := by positivity
  calc c ^ (2 * t) / (t.factorial : ℝ) ^ 2 * ∑ m ∈ range (n + 1), Dm n m ^ (2 * t)
      ≤ c ^ (2 * t) / (t.factorial : ℝ) ^ 2 *
          (2 * (n + 1) * (2 * t).factorial / lam ^ (2 * t) * Real.cosh lam ^ L) :=
        mul_le_mul_of_nonneg_left hmom hA
    _ ≤ c ^ (2 * t) / (t.factorial : ℝ) ^ 2 *
          (2 * (n + 1) * (4 ^ t * (t.factorial : ℝ) ^ 2) / (2 * t / L) ^ t * Real.exp t) := by
        rw [hlamt]
        apply mul_le_mul_of_nonneg_left _ hA
        apply mul_le_mul _ hcosh (by positivity) (by positivity)
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hf (by positivity)
    _ = 2 * (n + 1) * (2 * c ^ 2 * Real.exp 1 * L / t) ^ t := by
        rw [← Real.exp_one_pow]
        have : (2 * c ^ 2 * Real.exp 1 * L / t) = c ^ 2 * 4 * Real.exp 1 / (2 * t / L) := by
          field_simp; ring
        have h2 : (c ^ 2 * 4 * Real.exp 1 / (2 * t / L)) ^ t =
            c ^ (2 * t) * 4 ^ t * Real.exp 1 ^ t / (2 * t / L) ^ t := by
          rw [div_pow, mul_pow, mul_pow, ← pow_mul]
        have hq' : (0 : ℝ) < (2 * t / L) ^ t := by positivity
        rw [this, h2]
        field_simp
    _ ≤ 2 * (n + 1) * Real.exp (-1) ^ t := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_left₀ (by positivity) hbase t
    _ = 2 * (n + 1) * Real.exp (-t) := by
        rw [← Real.exp_natCast_mul]; ring_nf

theorem Sk_eq (n L k : ℕ) : D8RowB2b.Sk n L k = ∑ m ∈ Ico 1 n, (ArithmeticFunction.vonMangoldt m : ℂ) *
    (-1) ^ (Cb n L m) * DigitSums.ClassicalIneq.eC ((k : ℝ) * m / ((2 ^ L : ℕ) : ℝ)) := by
  unfold D8RowB2b.Sk DigitSums.ClassicalIneq.eC
  push_cast
  rfl

/-- The expansion polynomial `P(δ Y(m)) = Σ_{j<t} (2πiδ)^j Y(m)^j / j!`. -/
noncomputable def Pf (n L t : ℕ) (δ : ℝ) (m : ℕ) : ℂ :=
  ∑ j ∈ range t, ((Complex.I * ((2 * Real.pi * δ : ℝ) : ℂ)) ^ j / (j.factorial : ℂ)) *
    (Yr n L m : ℂ) ^ j

theorem Pf_eq (n L t : ℕ) (δ : ℝ) (m : ℕ) :
    Pf n L t δ m = Tn t (Complex.I * ((2 * Real.pi * δ * Yr n L m : ℝ) : ℂ)) := by
  unfold Pf Tn
  apply sum_congr rfl
  intro j _
  push_cast
  rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
  ring

/-- `Σ_k |p_k| = ‖P(δY)‖_A ≤ Σ_{j<t} (2π|δ| ‖Y‖_A)^j / j!`. -/
theorem W_Pf (n L t : ℕ) (hnL : n < 2 ^ L) (hL : 4 ≤ L) (δ : ℝ) :
    D8Analytic5.W (2 ^ L) (Pf n L t δ) ≤
      ∑ j ∈ range t, (2 * Real.pi * |δ| * (4 * (L : ℝ) ^ 2)) ^ j / j.factorial := by
  unfold Pf
  refine (D8Analytic5.W_sum _ _ _).trans (sum_le_sum ?_)
  intro j _
  rw [D8Analytic5.W_smul]
  have hY := W_Yr n L hnL hL
  have hp := W_pow_le L (fun m => (Yr n L m : ℂ)) j
  have hn : ‖(Complex.I * ((2 * Real.pi * δ : ℝ) : ℂ)) ^ j / (j.factorial : ℂ)‖ =
      (2 * Real.pi * |δ|) ^ j / j.factorial := by
    rw [norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  rw [hn]
  calc (2 * Real.pi * |δ|) ^ j / j.factorial * D8Analytic5.W (2 ^ L) (fun m => (Yr n L m : ℂ) ^ j)
      ≤ (2 * Real.pi * |δ|) ^ j / j.factorial * (4 * (L : ℝ) ^ 2) ^ j :=
        mul_le_mul_of_nonneg_left (hp.trans (pow_le_pow_left₀ (D8Analytic5.W_nonneg _ _) hY j))
          (by positivity)
    _ = _ := by rw [mul_pow (2 * Real.pi * |δ|), mul_div_right_comm]

/-- The Taylor error `E(m) = e^{i2πδD(m)} - P(δD(m))`. -/
noncomputable def Er (n t : ℕ) (δ : ℝ) (m : ℕ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * δ * Dm n m : ℝ) : ℂ)) -
    Tn t (Complex.I * ((2 * Real.pi * δ * Dm n m : ℝ) : ℂ))

/-- The exact identity of the proof of Proposition `pv-prop:wg115-RB`:
`S_n(1/2+δ) - (-1)^{s(n)} Σ_k p_k S_k = (-1)^{s(n)} Σ_{1≤m<n} Λ(m)(-1)^{C(m)} E(m)`. -/
theorem rb_identity (n L t : ℕ) (hnL : n < 2 ^ L) (δ : ℝ) :
    D8Coverage.Sn n (1 / 2 + δ) - (-1) ^ (s n) *
        ∑ k ∈ range (2 ^ L), D8Analytic5.coef (2 ^ L) (Pf n L t δ) k * D8RowB2b.Sk n L k =
      (-1) ^ (s n) * ∑ m ∈ Ico 1 n, (ArithmeticFunction.vonMangoldt m : ℂ) *
        (-1) ^ (Cb n L m) * Er n t δ m := by
  have hN : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hswap : ∑ k ∈ range (2 ^ L), D8Analytic5.coef (2 ^ L) (Pf n L t δ) k * D8RowB2b.Sk n L k =
      ∑ m ∈ Ico 1 n, (ArithmeticFunction.vonMangoldt m : ℂ) * (-1) ^ (Cb n L m) *
        Tn t (Complex.I * ((2 * Real.pi * δ * Dm n m : ℝ) : ℂ)) := by
    simp_rw [Sk_eq, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro m hm
    have hm' : m < 2 ^ L := by simp at hm; omega
    have hinv := D8Analytic5.inversion (2 ^ L) hN (Pf n L t δ) m hm'
    rw [Dm_eq_Yr n L m hnL (by simp at hm; omega), ← Pf_eq, ← hinv, mul_sum]
    apply sum_congr rfl
    intro k _
    ring
  rw [hswap]
  unfold D8Coverage.Sn
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro m hm
  have hm' : m ≤ n := by simp at hm; omega
  rw [e_half_D n L m hnL hm' (1 / 2 + δ) δ rfl]
  unfold Er
  ring

/-- **Proposition `pv-prop:wg115-RB` (route B) at `A = 1`, with `O`-constant `1`.**
Paper: D8 Subsection `pv-sec-wg115`, Proposition `\ref{pv-prop:wg115-RB}` (label
`pv-prop:wg115-RB`), with Lemma `pv-lem:wg115-M`. For `L ≥ 2^48`, `n ∈ [2^{L-1}, 2^L)`,
`|δ| ≤ η`: `S_n(1/2+δ) = (-1)^{s(n)} Σ_k p_k S_k + E` with `Σ_k |p_k| ≤ e^{3C_T(ln L)²}` and
`|E| ≤ n L^{-2}`. The proof is the paper's (Taylor truncation at degree `⌈C_T ln L⌉`, coefficients
by submultiplicativity of the Wiener norm with `‖Y‖_A ≤ 4L²`, error by Cauchy–Schwarz-type
averaging and the moment bound); the moment bound is proved in exponential form (`gl_le`,
`moment_le`) instead of the printed `(2k-1)!! L^k`, at the cost of a factor `2` that the slack
absorbs. -/
theorem rbwith_one : RBwith 1 1 := by
  refine ⟨2 ^ 48, fun L hL n hn δ hδ => ?_⟩
  have hnL : n < 2 ^ L := hn.2
  have hL4 : 4 ≤ L := le_trans (by norm_num) hL
  have hL1 : 1 ≤ L := by omega
  have hLr : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow hn.1
  set ℓ := Real.log L with hℓ
  have hℓ33 : 33 ≤ ℓ := log_ge L hL
  have hC := CT_ge
  have hCℓ : 0 ≤ CT 1 * ℓ := by positivity
  set t : ℕ := ⌈CT 1 * ℓ⌉₊ + 1 with ht_def
  have ht1 : CT 1 * ℓ ≤ t := by
    rw [ht_def]; push_cast; linarith [Nat.le_ceil (CT 1 * ℓ)]
  have ht2 : (t : ℝ) ≤ CT 1 * ℓ + 2 := by
    rw [ht_def]; push_cast; linarith [Nat.ceil_lt_add_one hCℓ]
  have ht0 : 0 < t := by omega
  have htr : (0 : ℝ) < t := by exact_mod_cast ht0
  have hη0 : 0 ≤ etaB 1 L := by unfold etaB; have := Kc_ge; positivity
  refine ⟨D8Analytic5.coef (2 ^ L) (Pf n L t δ), ?_, ?_⟩
  · -- the coefficients
    change D8Analytic5.W (2 ^ L) (Pf n L t δ) ≤ _
    refine (W_Pf n L t hnL hL4 δ).trans ?_
    set a := 2 * Real.pi * etaB 1 L * (4 * (L : ℝ) ^ 2) with ha
    have ha0 : 0 ≤ a := by rw [ha]; positivity
    have hterm : ∀ j ∈ range t, (2 * Real.pi * |δ| * (4 * (L : ℝ) ^ 2)) ^ j / j.factorial ≤
        (1 + a) ^ t := by
      intro j hj
      have hj : j ≤ t := by simp at hj; omega
      have h1 : 2 * Real.pi * |δ| * (4 * (L : ℝ) ^ 2) ≤ a := by
        rw [ha]; gcongr
      have hf : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero j)
      calc (2 * Real.pi * |δ| * (4 * (L : ℝ) ^ 2)) ^ j / j.factorial
          ≤ (2 * Real.pi * |δ| * (4 * (L : ℝ) ^ 2)) ^ j := div_le_self (by positivity) hf
        _ ≤ (1 + a) ^ j := pow_le_pow_left₀ (by positivity) (by linarith) j
        _ ≤ (1 + a) ^ t := pow_le_pow_right₀ (by linarith) hj
    calc ∑ j ∈ range t, (2 * Real.pi * |δ| * (4 * (L : ℝ) ^ 2)) ^ j / j.factorial
        ≤ ∑ j ∈ range t, (1 + a) ^ t := sum_le_sum hterm
      _ = (t : ℝ) * (1 + a) ^ t := by simp
      _ ≤ _ := pbound_num L hL t ht2
  · -- the error
    rw [rb_identity n L t hnL δ]
    set c := 2 * Real.pi * etaB 1 L with hc
    have hc0 : 0 ≤ c := by rw [hc]; positivity
    set B : ℕ → ℝ := fun m => c ^ t * |Dm n m| ^ t / t.factorial with hB
    have hE : ∀ m, ‖Er n t δ m‖ ≤ B m := by
      intro m
      unfold Er
      refine (taylor_expI _ t).trans ?_
      simp only [hB]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [abs_mul, mul_pow]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply pow_le_pow_left₀ (abs_nonneg _)
      rw [hc, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      exact mul_le_mul_of_nonneg_left hδ (by positivity)
    have hB0 : ∀ m, 0 ≤ B m := fun m => by simp only [hB]; positivity
    have hsq := err_sum n L t hnL (by omega) ht0 c hc0 (by rw [hc]; exact base_le L hL1 t ht0 ht1)
    -- AM-GM with `ε = e^{-t/2}`
    set ε := Real.exp (-(t : ℝ) / 2) with hε
    have hε0 : 0 < ε := Real.exp_pos _
    have hεε : Real.exp (-(t : ℝ)) = ε * ε := by rw [hε, ← Real.exp_add]; ring_nf
    have hamgm : ∀ m, B m ≤ ε / 2 + B m ^ 2 / (2 * ε) := by
      intro m
      rw [div_add_div _ _ (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (B m - ε)]
    have hsumB : ∑ m ∈ range (n + 1), B m ≤ 3 / 2 * (n + 1) * ε := by
      calc ∑ m ∈ range (n + 1), B m ≤ ∑ m ∈ range (n + 1), (ε / 2 + B m ^ 2 / (2 * ε)) :=
            sum_le_sum (fun m _ => hamgm m)
        _ = (n + 1) * (ε / 2) + (∑ m ∈ range (n + 1), B m ^ 2) / (2 * ε) := by
            rw [sum_add_distrib, sum_div]; simp
        _ ≤ (n + 1) * (ε / 2) + (2 * (n + 1) * (ε * ε)) / (2 * ε) := by
            rw [← hεε]; gcongr
        _ = 3 / 2 * (n + 1) * ε := by field_simp; ring
    have hΛ : ∀ m ∈ Ico 1 n, ArithmeticFunction.vonMangoldt m ≤ L := by
      intro m hm
      have hm1 : 1 ≤ m := (mem_Ico.1 hm).1
      have hmn : m < 2 ^ L := lt_trans (mem_Ico.1 hm).2 hnL
      refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
      have : Real.log m ≤ Real.log ((2 : ℝ) ^ L) :=
        Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hmn.le)
      rw [Real.log_pow] at this
      have := Real.log_two_lt_d9
      have : (L : ℝ) * Real.log 2 ≤ L := by nlinarith
      linarith
    have hnorm : ‖(-1 : ℂ) ^ s n * ∑ m ∈ Ico 1 n, (ArithmeticFunction.vonMangoldt m : ℂ) *
        (-1) ^ (Cb n L m) * Er n t δ m‖ ≤ L * (3 / 2 * (n + 1) * ε) := by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ m ∈ Ico 1 n, ‖(ArithmeticFunction.vonMangoldt m : ℂ) * (-1) ^ (Cb n L m) * Er n t δ m‖
          ≤ ∑ m ∈ Ico 1 n, (L : ℝ) * B m := by
            apply sum_le_sum; intro m hm
            rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one,
              Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact mul_le_mul (hΛ m hm) (hE m) (norm_nonneg _) (by positivity)
        _ ≤ ∑ m ∈ range (n + 1), (L : ℝ) * B m := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro m hm; simp at hm ⊢; omega
            · intro m _ _; exact mul_nonneg (by positivity) (hB0 m)
        _ = L * ∑ m ∈ range (n + 1), B m := by rw [mul_sum]
        _ ≤ L * (3 / 2 * (n + 1) * ε) := mul_le_mul_of_nonneg_left hsumB (by positivity)
    refine hnorm.trans ?_
    -- `L · (3/2)(n+1) e^{-t/2} ≤ n L^{-2}`
    have hrpow : (L : ℝ) ^ ((-1 : ℝ) - 1) = Real.exp (-2 * ℓ) := by
      rw [Real.rpow_def_of_pos hLr]; congr 1; rw [hℓ]; ring
    rw [hrpow]
    have hεle : ε ≤ Real.exp (-5 * ℓ) := by
      rw [hε]; apply Real.exp_le_exp.2
      have : 10 * ℓ ≤ t := by nlinarith
      linarith
    have hLe : (L : ℝ) = Real.exp ℓ := by rw [hℓ, Real.exp_log hLr]
    have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hn2 : (n : ℝ) + 1 ≤ 2 * n := by linarith
    have key : (L : ℝ) * Real.exp (-5 * ℓ) * 3 ≤ Real.exp (-2 * ℓ) := by
      rw [hLe, ← Real.exp_add]
      have h3 : (3 : ℝ) ≤ Real.exp (2 * ℓ) := by
        have := Real.add_one_le_exp (2 * ℓ); linarith
      calc Real.exp (ℓ + -5 * ℓ) * 3 ≤ Real.exp (ℓ + -5 * ℓ) * Real.exp (2 * ℓ) :=
            mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
        _ = Real.exp (-2 * ℓ) := by rw [← Real.exp_add]; ring_nf
    have hn0 : (0 : ℝ) ≤ n := by positivity
    calc (L : ℝ) * (3 / 2 * (n + 1) * ε) ≤ (L : ℝ) * (3 / 2 * (2 * n) * Real.exp (-5 * ℓ)) := by
          gcongr
      _ = n * ((L : ℝ) * Real.exp (-5 * ℓ) * 3) := by ring
      _ ≤ n * Real.exp (-2 * ℓ) := mul_le_mul_of_nonneg_left key hn0
      _ = 1 * n * Real.exp (-2 * ℓ) := by ring

/-- `RBwith A C` is monotone in `C`. -/
theorem rbwith_mono {A C C' : ℝ} (h : C ≤ C') (hRB : RBwith A C) : RBwith A C' := by
  obtain ⟨L0, hL0⟩ := hRB
  refine ⟨L0, fun L hL n hn δ hδ => ?_⟩
  obtain ⟨p, hp1, hp2⟩ := hL0 L hL n hn δ hδ
  refine ⟨p, hp1, hp2.trans ?_⟩
  have : 0 ≤ (n : ℝ) * (L : ℝ) ^ (-A - 1) := by positivity
  nlinarith

/-- **The input `RBwith 1 (11/4)` of `D8RowB2b.thmBsup_of` holds.** Proposition
`pv-prop:wg115-RB`'s error constant at `A = 1` is at most `1 ≤ 11/4`, so Theorem
`pv-thm:wg115-B`'s constant `4` follows. -/
theorem rbwith : RBwith 1 (11 / 4) := rbwith_mono (by norm_num) rbwith_one

/-! ## Part D: Row 3 with route B discharged -/

/-- **Theorem `pv-thm:wg115-B`, first conclusion, at `A = 1`**, from Input V and Remark
`pviv-rem:compat` only (route B is now Lean-proved: `rbwith`). -/
theorem thmBsup_of_VC (hV : InputV) (hC : RemCompat) : ThmBsup 1 :=
  thmBsup_of hV rbwith hC

/-- Row 3 (`D8Coverage.CorB2` at `T₂ = T2B2`) from Input V and Remark `pviv-rem:compat`. -/
theorem corB2_of_VC (hV : InputV) (hC : RemCompat) : CorB2 T2B2 :=
  corB2_of_inputs hV rbwith hC

/-- **Theorem `pvcc-thm:conjC-all-n` (b)** with Row 3 reduced to Input V and Remark
`pviv-rem:compat` (Proposition `pv-prop:wg115-RB` is no longer a hypothesis). -/
theorem conjC_every_large_n_VC (κ C₄ : ℝ)
    (h1 : D8Coverage.ThmRpoly κ) (hW : D8Assembly.WSNearHalf 1)
    (hV : InputV) (hC : RemCompat)
    (h4 : MidBand (3 * 2 ^ 90 + 1) C₄) (h5 : Residual κ (3 * 2 ^ 90 + 1) C₄)
    (hZ : D8Interfaces.CorZ) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L → NonExc n → ConjCBound n L :=
  conjC_every_large_n_inputs κ C₄ h1 hW hV rbwith hC h4 h5 hZ

end DigitSums.D8RowB2c

#print axioms DigitSums.D8RowB2c.taylor_expI
#print axioms DigitSums.D8RowB2c.gl_le
#print axioms DigitSums.D8RowB2c.moment_le
#print axioms DigitSums.D8RowB2c.W_Yr
#print axioms DigitSums.D8RowB2c.rb_identity
#print axioms DigitSums.D8RowB2c.rbwith_one
#print axioms DigitSums.D8RowB2c.rbwith
#print axioms DigitSums.D8RowB2c.thmBsup_of_VC
#print axioms DigitSums.D8RowB2c.conjC_every_large_n_VC
