import Mathlib
import DigitSums.D8RowResidual2
import DigitSums.D8TheoremZ
import DigitSums.D8TheoremRpoly3

/-!
# D8-RES2, continued: the tail half of the Taylor split (Step 1 of the proof of Theorem `thm:wgZ`)

Paper: D8 (`central_without_the_note.tex`, md5 `9f926721…`), proof of Theorem `pvcc-thm:residual`,
second paragraph: "With `k := D₀ + 1`, Taylor's theorem, Lemma `pv-lem:wg115-M`,
`(2k-1)!! ≤ 2^k k!`, `k! ≥ (k/e)^k` and `β²L ≤ K² ln L` give
`Σ_{x<n}|E_tail(x)|² ≤ (n+1)(8π²eK² ln L/k)^k ≤ (n+1)2^{-k} ≤ 2nL^{-40}`."

* `Gs_le`: the sub-Gaussian bound `Σ_{u ≤ n} exp(λ(s(u) - s(n-u))) ≤ (n+1) exp(Bλ²/2)` for
  `n < 2^B`, by the binary recursion of `D8TheoremZ.Hs` (`Gs_odd`, `Gs_even`) and
  `cosh λ ≤ exp(λ²/2)`. This replaces the moment bound of Lemma `pv-lem:wg115-M`
  (`Σ D^{2k} ≤ (n+1)(2k-1)!! L^k`) by the equivalent exponential-moment form.
* `moment_le`: `Σ_{u ≤ n} (μD(u))^{2k} ≤ (2k)! (n+1) exp(Bμ²/2)` (one term of the cosh series).
* `tail_bound`: `Σ_{x<n} |e(βD(x)) - P_{k-1}(βD(x))|² ≤ (n+1)(8π²eβ²L/k)^k`, the paper's bound
  (with `β²L` in place of `K² ln L`), with `μ² = 2k/L`.
* `taylorTail`: the tail half of `D8RowResidual2.TaylorSplit K A` (any `K`, `A`), PROVED.
* `TaylorWiener K` (named Prop): the Wiener half, `‖P_{D₀}(βY)‖_{A(ℤ/2^L)} ≤ exp(C'(ln L)²)`
  (paper: Lemma `pv-lem:wg115-E`, `‖Y‖_A ≤ 2L²`, and `(D₀+1)(4πL²)^{D₀}`); not formalized.
* `taylorSplit_of_wiener : TaylorWiener K A → TaylorSplit K A`, and the final
  `residual_of_vinogradov''` with the Taylor tail discharged.
-/

set_option autoImplicit false

namespace DigitSums.D8RowResidual3

open Finset Real DigitSums DigitSums.D8Coverage DigitSums.D8RowResidual2
open Filter Topology

/-! ## The sub-Gaussian bound for `D(u) = s(u) - s(n - u)` -/

/-- `G_n(λ) = Σ_{u ≤ n} exp(λ(s(u) - s(n - u)))`. -/
noncomputable def Gs (n : ℕ) (t : ℝ) : ℝ :=
  ∑ u ∈ range (n + 1), Real.exp (t * ((s u : ℝ) - s (n - u)))

theorem Gs_zero (t : ℝ) : Gs 0 t = 1 := by simp [Gs]

theorem Gs_odd (k : ℕ) (t : ℝ) : Gs (2 * k + 1) t = (Real.exp t + Real.exp (-t)) * Gs k t := by
  rw [show Real.exp t + Real.exp (-t) = Real.exp (-t) + Real.exp t from add_comm _ _]
  unfold Gs
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, D8TheoremZ.sum_range_two_mul, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi : i ≤ k := by simp at hi; omega
  rw [show 2 * k + 1 - 2 * i = 2 * (k - i) + 1 by omega,
    show 2 * k + 1 - (2 * i + 1) = 2 * (k - i) by omega,
    s_two_mul, s_two_mul_add_one, s_two_mul, s_two_mul_add_one, add_mul, ← Real.exp_add,
    ← Real.exp_add]
  congr 2 <;> push_cast <;> ring

theorem Gs_even (k : ℕ) (t : ℝ) : Gs (2 * k + 2) t = Gs (k + 1) t + Gs k t := by
  unfold Gs
  rw [show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by ring, sum_range_succ, D8TheoremZ.sum_range_two_mul,
    sum_add_distrib, sum_range_succ (n := k + 1)]
  have h1 : ∑ i ∈ range (k + 1), Real.exp (t * ((s (2 * i) : ℝ) - s (2 * k + 2 - 2 * i))) =
      ∑ i ∈ range (k + 1), Real.exp (t * ((s i : ℝ) - s (k + 1 - i))) := by
    refine sum_congr rfl fun i hi => ?_
    have hi : i ≤ k := by simp at hi; omega
    rw [show 2 * k + 2 - 2 * i = 2 * (k + 1 - i) by omega, s_two_mul, s_two_mul]
  have h2 : ∑ i ∈ range (k + 1),
      Real.exp (t * ((s (2 * i + 1) : ℝ) - s (2 * k + 2 - (2 * i + 1)))) =
      ∑ i ∈ range (k + 1), Real.exp (t * ((s i : ℝ) - s (k - i))) := by
    refine sum_congr rfl fun i hi => ?_
    have hi : i ≤ k := by simp at hi; omega
    rw [show 2 * k + 2 - (2 * i + 1) = 2 * (k - i) + 1 by omega, s_two_mul_add_one,
      s_two_mul_add_one]
    congr 2; push_cast; ring
  rw [h1, h2, show 2 * (k + 1) = 2 * k + 2 by ring, show 2 * k + 2 - (2 * k + 2) = 0 by omega,
    show k + 1 - (k + 1) = 0 by omega, show 2 * k + 2 = 2 * (k + 1) by ring, s_two_mul]
  ring

/-- **Sub-Gaussian bound.** For `n < 2^B`: `Σ_{u ≤ n} exp(λ(s(u) - s(n-u))) ≤ (n+1) exp(Bλ²/2)`. -/
theorem Gs_le (t : ℝ) : ∀ n B : ℕ, n < 2 ^ B → Gs n t ≤ (n + 1) * Real.exp (B * t ^ 2 / 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B hB
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rcases k with _ | k
      · rw [Gs_zero]; push_cast
        have : (0 : ℝ) ≤ B * t ^ 2 / 2 := by positivity
        linarith [Real.add_one_le_exp (B * t ^ 2 / 2)]
      · rw [show 2 * (k + 1) = 2 * k + 2 by ring, Gs_even]
        have h1 := ih (k + 1) (by omega) B (by omega)
        have h2 := ih k (by omega) B (by omega)
        push_cast at h1 h2 ⊢
        nlinarith [Real.exp_pos (B * t ^ 2 / 2)]
    · have hB1 : 1 ≤ B := by
        rcases B with _ | B
        · simp at hB
        · omega
      have hk : k < 2 ^ (B - 1) := by
        have : 2 ^ B = 2 * 2 ^ (B - 1) := by
          rw [← pow_succ']; congr 1; omega
        omega
      have h := ih k (by omega) (B - 1) hk
      rw [Gs_odd]
      have hc : Real.exp t + Real.exp (-t) ≤ 2 * Real.exp (t ^ 2 / 2) := by
        have := Real.cosh_le_exp_half_sq t
        rw [Real.cosh_eq] at this; linarith
      have hcast : ((B - 1 : ℕ) : ℝ) = (B : ℝ) - 1 := by
        rw [Nat.cast_sub hB1]; simp
      rw [hcast] at h
      have hG0 : 0 ≤ Gs k t := sum_nonneg (fun _ _ => (Real.exp_pos _).le)
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      calc (Real.exp t + Real.exp (-t)) * Gs k t
          ≤ 2 * Real.exp (t ^ 2 / 2) * ((k + 1) * Real.exp ((B - 1) * t ^ 2 / 2)) :=
            mul_le_mul hc h hG0 (by positivity)
        _ = ((2 * k + 1 : ℕ) + 1 : ℝ) * Real.exp (B * t ^ 2 / 2) := by
            push_cast
            rw [show (B : ℝ) * t ^ 2 / 2 = t ^ 2 / 2 + (B - 1) * t ^ 2 / 2 by ring, Real.exp_add]
            ring

/-- One term of the series of `cosh`: `y^{2k}/(2k)! ≤ cosh y`. -/
theorem pow_even_div_le_cosh (y : ℝ) (k : ℕ) : y ^ (2 * k) / ((2 * k).factorial : ℝ) ≤ Real.cosh y :=
  le_hasSum (Real.hasSum_cosh y) k (fun j _ => by
    have : 0 ≤ y ^ (2 * j) := by rw [pow_mul]; positivity
    positivity)

/-- **The `2k`-th moment** (the role of Lemma `pv-lem:wg115-M`):
`Σ_{u ≤ n} (μ(s(u) - s(n-u)))^{2k} ≤ (2k)! (n+1) exp(Bμ²/2)` for `n < 2^B`. -/
theorem moment_le {n B : ℕ} (hn : n < 2 ^ B) (μ : ℝ) (k : ℕ) :
    ∑ u ∈ range (n + 1), (μ * ((s u : ℝ) - s (n - u))) ^ (2 * k) ≤
      ((2 * k).factorial : ℝ) * ((n + 1) * Real.exp (B * μ ^ 2 / 2)) := by
  have hf : (0 : ℝ) < ((2 * k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h1 : ∀ u ∈ range (n + 1), (μ * ((s u : ℝ) - s (n - u))) ^ (2 * k) ≤
      ((2 * k).factorial : ℝ) * ((Real.exp (μ * ((s u : ℝ) - s (n - u))) +
        Real.exp ((-μ) * ((s u : ℝ) - s (n - u)))) / 2) := by
    intro u _
    have := pow_even_div_le_cosh (μ * ((s u : ℝ) - s (n - u))) k
    rw [div_le_iff₀ hf, Real.cosh_eq, neg_mul_eq_neg_mul] at this
    linarith
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum, ← sum_div, sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ?_ hf.le
  have hA := Gs_le μ n B hn
  have hB := Gs_le (-μ) n B hn
  unfold Gs at hA hB
  rw [neg_sq] at hB
  linarith

/-! ## The tail of the Taylor split -/

/-- `(2k)! ≤ 4^k (k!)²`. -/
theorem factorial_two_mul_le (k : ℕ) :
    ((2 * k).factorial : ℝ) ≤ 4 ^ k * ((k.factorial : ℝ)) ^ 2 := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * k) (k := k) (by omega)
  rw [show 2 * k - k = k by omega, ← Nat.centralBinom_eq_two_mul_choose] at h
  have hc := Nat.centralBinom_le_four_pow k
  have : (2 * k).factorial ≤ 4 ^ k * k.factorial ^ 2 := by
    rw [← h, sq, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
  exact_mod_cast this

/-- **The tail of the Taylor split**: for `n < 2^L`, `k ≥ 1`,
`Σ_{x<n} |e(βD(x)) - Σ_{j<k}(2πiβD(x))^j/j!|² ≤ (n+1)(8π²eβ²L/k)^k`. -/
theorem tail_bound {n L k : ℕ} (hn : n < 2 ^ L) (hk : 1 ≤ k) (hL : 1 ≤ L) (β : ℝ) :
    ∑ x ∈ range n, ‖Complex.exp (2 * Real.pi * Complex.I * (β * Dx n x)) -
        ∑ j ∈ range k, (2 * Real.pi * Complex.I * (β * Dx n x)) ^ j / (j.factorial : ℂ)‖ ^ 2 ≤
      (n + 1) * (8 * Real.pi ^ 2 * Real.exp 1 * β ^ 2 * L / k) ^ k := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hkr : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  set μ := Real.sqrt (2 * k / L) with hμ
  have hμ2 : μ ^ 2 = 2 * k / L := Real.sq_sqrt (by positivity)
  have hμ0 : 0 < μ := Real.sqrt_pos.2 (by positivity)
  have hkf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  -- pointwise Taylor
  have h1 : ∀ x ∈ range n, ‖Complex.exp (2 * Real.pi * Complex.I * (β * Dx n x)) -
        ∑ j ∈ range k, (2 * Real.pi * Complex.I * (β * Dx n x)) ^ j / (j.factorial : ℂ)‖ ^ 2 ≤
      ((2 * Real.pi * |β|) ^ k / k.factorial / μ ^ k) ^ 2 * (μ * Dx n x) ^ (2 * k) := by
    intro x _
    have ht := D8TheoremRpoly3.norm_ee_sub_taylor k (β * Dx n x)
    have ht' : ‖Complex.exp (2 * Real.pi * Complex.I * (β * Dx n x)) -
        ∑ j ∈ range k, (2 * Real.pi * Complex.I * (β * Dx n x)) ^ j / (j.factorial : ℂ)‖ ≤
        (2 * Real.pi * |β * Dx n x|) ^ k / k.factorial := by
      unfold DigitSums.ee at ht
      push_cast at ht ⊢
      exact ht
    refine (pow_le_pow_left₀ (norm_nonneg _) ht' 2).trans (le_of_eq ?_)
    have hev : (μ * Dx n x) ^ (2 * k) = ((μ * |Dx n x|) ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm k 2, ← (even_two_mul k).pow_abs, abs_mul, abs_of_pos hμ0]
    rw [hev, abs_mul]
    field_simp
    ring
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  -- extend to `u ≤ n` and apply the moment bound
  have hext : ∑ x ∈ range n, (μ * Dx n x) ^ (2 * k) ≤
      ∑ u ∈ range (n + 1), (μ * ((s u : ℝ) - s (n - u))) ^ (2 * k) := by
    unfold Dx
    refine sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) (fun _ _ _ => ?_)
    rw [pow_mul]; positivity
  have hm := moment_le hn μ k
  have hstep := hext.trans hm
  have hcoef : 0 ≤ ((2 * Real.pi * |β|) ^ k / k.factorial / μ ^ k) ^ 2 := by positivity
  have hexp : Real.exp (L * μ ^ 2 / 2) = Real.exp 1 ^ k := by
    rw [← Real.exp_natCast_mul, hμ2]; congr 1; field_simp
  have hf := factorial_two_mul_le k
  calc ((2 * Real.pi * |β|) ^ k / k.factorial / μ ^ k) ^ 2 * ∑ x ∈ range n, (μ * Dx n x) ^ (2 * k)
      ≤ ((2 * Real.pi * |β|) ^ k / k.factorial / μ ^ k) ^ 2 *
          (((2 * k).factorial : ℝ) * ((n + 1) * Real.exp 1 ^ k)) := by
        rw [← hexp]; exact mul_le_mul_of_nonneg_left hstep hcoef
    _ ≤ ((2 * Real.pi * |β|) ^ k / k.factorial / μ ^ k) ^ 2 *
          ((4 ^ k * ((k.factorial : ℝ)) ^ 2) * ((n + 1) * Real.exp 1 ^ k)) := by gcongr
    _ = (n + 1) * (4 * (2 * Real.pi * |β|) ^ 2 * Real.exp 1 / μ ^ 2) ^ k := by
        have hμne : μ ≠ 0 := hμ0.ne'
        generalize 2 * Real.pi * |β| = X
        rw [div_pow (4 * X ^ 2 * Real.exp 1), mul_pow (4 * X ^ 2), mul_pow (4 : ℝ) (X ^ 2),
          ← pow_mul X 2 k, ← pow_mul μ 2 k]
        field_simp
        ring
    _ = (n + 1) * (8 * Real.pi ^ 2 * Real.exp 1 * β ^ 2 * L / k) ^ k := by
        rw [hμ2, mul_pow, sq_abs]
        congr 2
        field_simp
        ring

/-- **The tail half of the Taylor split, PROVED** (the second conjunct of
`D8RowResidual2.TaylorSplit K A`, for every `K`, `A` and `L ≥ 2`). Paper: proof of Theorem
`pvcc-thm:residual`, second paragraph, "`Σ_{x<n}|E_tail(x)|² ≤ (n+1)(8π²eK² ln L/k)^k ≤
(n+1)2^{-k} ≤ 2nL^{-40}`, as `8π²eK²/C ≤ ½` and `C ln 2 ≥ 40`" (here `2A + 10` for `40`). -/
theorem taylorTail (K A : ℝ) {L n : ℕ} (hL : 2 ≤ L) (hn : InRange n L) {β : ℝ}
    (hβ : |β| < K * Real.sqrt (Real.log L / L)) :
    let C := max (16 * Real.pi ^ 2 * Real.exp 1 * K ^ 2) ((2 * A + 10) / Real.log 2)
    let D₀ := ⌈C * Real.log L⌉₊ - 1
    let P : ℕ → ℂ := fun u => ∑ k ∈ range (D₀ + 1),
      (2 * Real.pi * Complex.I * (β * D8RowMidband2.Yfun n L u)) ^ k / (k.factorial : ℂ)
    ∑ x ∈ range n, ‖Complex.exp (2 * Real.pi * Complex.I * (β * D8RowMidband2.Yfun n L x)) -
        P x‖ ^ 2 ≤ 2 * n * (L : ℝ) ^ (-(2 * A + 10)) := by
  intro C D₀ P
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hlog : 0 < Real.log L := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsq0 : 0 ≤ Real.sqrt (Real.log L / L) := Real.sqrt_nonneg _
  have hK : 0 < K := by
    by_contra h; push Not at h
    have : K * Real.sqrt (Real.log L / L) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hsq0
    linarith [abs_nonneg β]
  have hC1 : 16 * Real.pi ^ 2 * Real.exp 1 * K ^ 2 ≤ C := le_max_left _ _
  have hC2 : (2 * A + 10) / Real.log 2 ≤ C := le_max_right _ _
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity) hC1
  set k := ⌈C * Real.log L⌉₊ with hkdef
  have hk1 : 1 ≤ k := Nat.ceil_pos.2 (by positivity)
  have hkD : D₀ + 1 = k := Nat.sub_add_cancel hk1
  have hkC : C * Real.log L ≤ k := Nat.le_ceil _
  have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow hn.1
  -- convert to `D`
  have hconv : ∑ x ∈ range n, ‖Complex.exp (2 * Real.pi * Complex.I *
      (β * D8RowMidband2.Yfun n L x)) - P x‖ ^ 2 =
      ∑ x ∈ range n, ‖Complex.exp (2 * Real.pi * Complex.I * (β * Dx n x)) -
        ∑ j ∈ range k, (2 * Real.pi * Complex.I * (β * Dx n x)) ^ j / (j.factorial : ℂ)‖ ^ 2 := by
    refine sum_congr rfl (fun x hx => ?_)
    simp only [P]
    rw [hkD, Yfun_eq_Dx hn.2 (mem_range.1 hx)]
  rw [hconv]
  refine (tail_bound hn.2 hk1 (by omega) β).trans ?_
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk1
  -- the base is at most `1/2`
  have hβ2 : β ^ 2 * L ≤ K ^ 2 * Real.log L := by
    have h1 : β ^ 2 ≤ (K * Real.sqrt (Real.log L / L)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hβ.le 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
    have hL0 : (0 : ℝ) < L := by linarith
    calc β ^ 2 * L ≤ K ^ 2 * (Real.log L / L) * L := mul_le_mul_of_nonneg_right h1 hL0.le
      _ = K ^ 2 * Real.log L := by field_simp
  have hbase : 8 * Real.pi ^ 2 * Real.exp 1 * β ^ 2 * L / k ≤ 1 / 2 := by
    rw [div_le_iff₀ hkr]
    have hπe : 0 ≤ 8 * Real.pi ^ 2 * Real.exp 1 := by positivity
    have h1 : 8 * Real.pi ^ 2 * Real.exp 1 * (β ^ 2 * L) ≤
        8 * Real.pi ^ 2 * Real.exp 1 * (K ^ 2 * Real.log L) := mul_le_mul_of_nonneg_left hβ2 hπe
    have h2 : 16 * Real.pi ^ 2 * Real.exp 1 * K ^ 2 * Real.log L ≤ k :=
      (mul_le_mul_of_nonneg_right hC1 hlog.le).trans hkC
    nlinarith
  have hb0 : 0 ≤ 8 * Real.pi ^ 2 * Real.exp 1 * β ^ 2 * L / k := by positivity
  have hpow : (8 * Real.pi ^ 2 * Real.exp 1 * β ^ 2 * L / k) ^ k ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_left₀ hb0 hbase k
  -- `2^{-k} ≤ L^{-(2A+10)}`
  have hhalf : (1 / 2 : ℝ) ^ k ≤ (L : ℝ) ^ (-(2 * A + 10)) := by
    rw [Real.rpow_def_of_pos (by linarith), one_div, inv_pow, ← Real.exp_log (by positivity :
      (0 : ℝ) < 2 ^ k), ← Real.exp_neg, Real.exp_le_exp, Real.log_pow]
    have : (2 * A + 10) * Real.log L ≤ k * Real.log 2 := by
      have h3 : (2 * A + 10) / Real.log 2 * Real.log L ≤ C * Real.log L :=
        mul_le_mul_of_nonneg_right hC2 hlog.le
      have h4 := (h3.trans hkC)
      have h5 := mul_le_mul_of_nonneg_right h4 hl2.le
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hl2.ne'] at h5
      linarith
    nlinarith
  have hn0 : (0 : ℝ) ≤ n + 1 := by positivity
  have hnn : ((n : ℝ) + 1) ≤ 2 * n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  calc ((n : ℝ) + 1) * (8 * Real.pi ^ 2 * Real.exp 1 * β ^ 2 * L / k) ^ k
      ≤ ((n : ℝ) + 1) * (L : ℝ) ^ (-(2 * A + 10)) :=
        mul_le_mul_of_nonneg_left (hpow.trans hhalf) hn0
    _ ≤ 2 * n * (L : ℝ) ^ (-(2 * A + 10)) :=
        mul_le_mul_of_nonneg_right hnn (Real.rpow_nonneg (by linarith) _)

/-- **Not proved here (named gap): the Wiener half of the Taylor split.** Paper: proof of
Theorem `pvcc-thm:residual`, second paragraph: "By Lemma `pv-lem:wg115-E`,
`‖Y‖_{A(ℤ/2^Lℤ)} ≤ 2Σ_{j<L}(j+3) ≤ 2L²`, so `‖P_{D₀}(βY)‖_{A(ℤ/2^Lℤ)} ≤ (D₀+1)(4πL²)^{D₀} ≤
exp(O((ln L)²))`." (the first conjunct of `D8RowResidual2.TaylorSplit K A`). Continuation note:
`W` is submultiplicative (`D8Analytic5.W_mul_le`) and `W(1) ≤ 1` (`W_one`); `s(u) = Σ_j bit_j(u)`
with `bit_j` a periodic interval indicator (`D8Analytic5.W_interval`); the reflection
`u ↦ (n - u) mod 2^L` preserves `W`; and `|β| ≤ 1` for large `L`. -/
def TaylorWiener (K A : ℝ) : Prop :=
  ∃ C' : ℝ, ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, D8Coverage.InRange n L →
    ∀ β : ℝ, |β| < K * Real.sqrt (Real.log L / L) →
      let C := max (16 * Real.pi ^ 2 * Real.exp 1 * K ^ 2) ((2 * A + 10) / Real.log 2)
      let D₀ := ⌈C * Real.log L⌉₊ - 1
      let P : ℕ → ℂ := fun u => ∑ k ∈ range (D₀ + 1),
        (2 * Real.pi * Complex.I * (β * D8RowMidband2.Yfun n L u)) ^ k / (k.factorial : ℂ)
      D8Analytic5.W (2 ^ L) P ≤ Real.exp (C' * Real.log L ^ 2)

/-- The Taylor split from its Wiener half (the tail half is `taylorTail`). -/
theorem taylorSplit_of_wiener {K A : ℝ} (h : TaylorWiener K A) : TaylorSplit K A := by
  obtain ⟨C', L₀, hL₀⟩ := h
  exact ⟨C', max L₀ 2, fun L hL n hn β hβ =>
    ⟨hL₀ L (le_of_max_le_left hL) n hn β hβ,
      taylorTail K A (le_of_max_le_right hL) hn hβ⟩⟩

/-- `TaylorSplitStep1` (the mid-band writer's Prop, `A = 11`) from its Wiener half. -/
theorem taylorSplitStep1_of_wiener {K : ℝ} (h : TaylorWiener K 11) :
    D8RowMidband2.TaylorSplitStep1 K :=
  (taylorSplitStep1_iff K).2 (taylorSplit_of_wiener h)

/-- **Theorem `pvcc-thm:residual`** (form of Theorem 6.31), with the Taylor tail discharged:
from `VinogradovDavenport`, the Wiener half of the Taylor split (`TaylorWiener (5·10^5+1) 15`)
and Proposition `pvcc-prop:hbot` for `κ ∈ (0, 1/4]`. -/
theorem residual_of_vinogradov'' (hV : PublishedInputs.VinogradovDavenport)
    (hW : TaylorWiener (5 * 10 ^ 5 + 1) 15)
    (hH : ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 4 → D8RowResidual.PropHbot κ) :
    ∀ κ : ℝ, 0 < κ → ∀ C₄ : ℝ, 0 < C₄ → ∀ C_IV : ℝ, 0 ≤ C_IV → Residual κ (C_IV + 1) C₄ :=
  residual_of_vinogradov' hV (taylorSplit_of_wiener hW) hH

end DigitSums.D8RowResidual3

#print axioms DigitSums.D8RowResidual3.Gs_le
#print axioms DigitSums.D8RowResidual3.moment_le
#print axioms DigitSums.D8RowResidual3.tail_bound
#print axioms DigitSums.D8RowResidual3.taylorTail
#print axioms DigitSums.D8RowResidual3.taylorSplit_of_wiener
#print axioms DigitSums.D8RowResidual3.taylorSplitStep1_of_wiener
#print axioms DigitSums.D8RowResidual3.residual_of_vinogradov''

