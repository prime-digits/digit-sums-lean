import Mathlib
import DigitSums.D8Assembly
import DigitSums.D5SmallFreq

/-!
# D8 Row 4 of Theorem 6.31: the mid-band Prop `D8Coverage.MidBand` (work package D8-MB)

Paper: `notes/round4-2026-11-25/papers-staging/D8-central-without-note/central_without_the_note.tex`,
Subsection `pv-sec-midband` ("The mid-band [0.26L, L/2) by collar peeling"), Theorem
`pvmb-thm:midband`, display `pvmb-eq:half_goal`, Remark `pvmb-rem:half-goal-bound`.

* Part 1. The sum of display `pvmb-eq:half_goal`,
  `Σ_{1 ≤ x < n} Λ(x) (-1)^{s(x)+s(n-x)} e(β(s(x) - s(n-x)))`, equals `S_n(1/2 + β)`
  (`halfSum_eq_Sn`).
* Part 2. `HalfGoalBound C₀ C₄`: Remark `pvmb-rem:half-goal-bound` exactly as printed
  (`sup_{|β| < η} |S_n(1/2+β)| ≪_{C₀,C₄} n L^{-10}`, open band, `K = 5·10^5`), and the deduction
  `midBand_of_halfGoal : HalfGoalBound C₀ C₄ → MidBand C₀ C₄` (closed band by continuity,
  `L^{-10} ≤ L^{-2}`).
* Part 3. Sanity of the target: `MidBand C₀ C₄` is FALSE when `C₀ > 0` and `C₄ ≤ 0`
  (`not_midBand_of_nonpos`, witness `n = 2^{L-1}`), so the hypothesis `C₄ > 0` of Theorem
  `pvmb-thm:midband` is necessary. (For `C₄ > 0` the hypotheses are satisfiable for large `L`,
  e.g. by `n` alternating on `[0.26L, L/2)` and `0` on `[L/2, L-1)`; this is not Lean-checked.)
* Part 4. `ParityCancelExhaustive k`: the exhaustive computation of the remark after Lemma
  `pvmb-lem:parity_cancel`, stated (not proved).
* `conjC_every_large_n_halfGoal`: Theorem `pvcc-thm:conjC-all-n` (b) with Row 4 as
  `HalfGoalBound`.

Where Theorems N, Z and Corollary Z enter: the Prop `MidBand` (display `pvmb-eq:half_goal`) does
not use Theorem N or Corollary Z; those enter only in the circle-method reduction of the remark at
the start of Subsection 6.3, which `D8Assembly` performs (Theorem N Lean-proved, Corollary Z from
Vinogradov–Davenport). The proof of Theorem `pvmb-thm:midband` does not use Theorem Z itself,
only Step 1 of its proof (the Taylor split `e(βY) = P_{D₀}(βY) + E_tail` with `‖P_{D₀}‖_A =
exp(O((ln L)^2))` and `Σ|E_tail|² ≤ 2nL^{-32}`, from Lemma `lem:chain` of Paper III), in Stage 1;
that step is elementary/probabilistic and is inside the hypothesis `HalfGoalBound`.

Not covered: the proof of Theorem `pvmb-thm:midband` itself (Stages 1–3), which is the content of
the hypothesis `HalfGoalBound`.
-/

set_option autoImplicit false

namespace DigitSums.D8RowMidband

open Finset ArithmeticFunction Chebyshev

/-! ## Part 1: the sum of display `pvmb-eq:half_goal` -/

/-- The sum of display `pvmb-eq:half_goal`:
`Σ_{1 ≤ x < n} Λ(x) (-1)^{s(x)+s(n-x)} e(β(s(x) - s(n-x)))`. -/
noncomputable def halfSum (n : ℕ) (β : ℝ) : ℂ :=
  ∑ x ∈ Ico 1 n, (Λ x : ℂ) * (-1 : ℂ) ^ (s x + s (n - x)) *
    Complex.exp (2 * Real.pi * Complex.I * (β * ((s x : ℝ) - s (n - x))))

theorem exp_pi_I_nat (k : ℕ) : Complex.exp (Real.pi * Complex.I * k) = (-1 : ℂ) ^ k := by
  rw [show (Real.pi : ℂ) * Complex.I * k = k * (Real.pi * Complex.I) by ring, Complex.exp_natCast_mul,
    Complex.exp_pi_mul_I]

theorem halfSum_eq_Sn (n : ℕ) (β : ℝ) : halfSum n β = D8Coverage.Sn n (1 / 2 + β) := by
  unfold halfSum D8Coverage.Sn
  apply sum_congr rfl
  intro x _
  have key : Complex.exp (2 * Real.pi * Complex.I * (((1 / 2 + β : ℝ) : ℂ) *
      (((s x : ℝ) : ℂ) - ((s (n - x) : ℝ) : ℂ)))) =
      (-1 : ℂ) ^ (s x + s (n - x)) *
        Complex.exp (2 * Real.pi * Complex.I * ((β : ℂ) * (((s x : ℝ) : ℂ) - ((s (n - x) : ℝ) : ℂ)))) := by
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * (((1 / 2 + β : ℝ) : ℂ) *
        (((s x : ℝ) : ℂ) - ((s (n - x) : ℝ) : ℂ))) =
        Real.pi * Complex.I * (s x : ℕ) + (Real.pi * Complex.I * (s (n - x) : ℕ) +
          (2 * Real.pi * Complex.I * ((β : ℂ) * (((s x : ℝ) : ℂ) - ((s (n - x) : ℝ) : ℂ)))) -
            2 * (Real.pi * Complex.I * (s (n - x) : ℕ))) := by
      push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_sub, Complex.exp_add, exp_pi_I_nat, exp_pi_I_nat,
      show 2 * ((Real.pi : ℂ) * Complex.I * (s (n - x) : ℕ)) =
        Real.pi * Complex.I * ((2 * s (n - x) : ℕ) : ℂ) by push_cast; ring, exp_pi_I_nat,
      pow_mul, pow_add]
    norm_num; ring
  push_cast at key ⊢
  rw [key]; ring

/-! ## Part 2: Remark `pvmb-rem:half-goal-bound` and the deduction of `MidBand` -/

/-- **Remark `pvmb-rem:half-goal-bound`** (D8 Subsection 6.3; the bound behind Theorem
`pvmb-thm:midband`), as printed: "Let `K = 5·10^5` and `η = K √(ln L/L)` … The proof of
Theorem `pvmb-thm:midband` establishes `pvmb-eq:half_goal` uniformly for `|β| < η`, for every
`n ∈ [2^{L-1}, 2^L)` that satisfies the hypotheses of the theorem with `L ≥ L₀(C₀, C₄)`; that is,
`sup_{|β|<η} |S_n(1/2+β)| ≪_{C₀,C₄} n L^{-10}`." The hypotheses of the theorem:
`T(n; [L/2, L - (ln L)^6)) < C₀ (ln L)^4` and `T(n; [0.26L, L/2)) ≥ C₄ (ln L)^13`, with `T(n; I)`
the number of `j` with `j, j+1 ∈ I` and `n_j ≠ n_{j+1}` (`D8Coverage.Tj`). The sum is that of
display `pvmb-eq:half_goal` (`halfSum`, equal to `S_n(1/2+β)` by `halfSum_eq_Sn`).

This is the paper's own (provisional) result, the open gap of Row 4: its proof (Stages 1–3 of the
proof of Theorem `pvmb-thm:midband`) is not formalized. It is stated for the `C₀, C₄` given; the
theorem assumes `C₀, C₄ > 0` (and for `C₄ ≤ 0` the statement is false, `not_midBand_of_nonpos`). -/
def HalfGoalBound (C₀ C₄ : ℝ) : Prop :=
  ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, D8Coverage.InRange n L →
    (D8Coverage.Tj n L ((L : ℝ) / 2) ((L : ℝ) - Real.log L ^ 6) : ℝ) < C₀ * Real.log L ^ 4 →
    C₄ * Real.log L ^ 13 ≤ (D8Coverage.Tj n L (0.26 * L) ((L : ℝ) / 2) : ℝ) →
    ∀ β : ℝ, |β| < 5 * 10 ^ 5 * Real.sqrt (Real.log L / L) →
      ‖halfSum n β‖ ≤ C * n / (L : ℝ) ^ 10

/-- An open-band bound extends to the closed band, by continuity of `β ↦ S_n(1/2+β)`. -/
theorem closed_of_open {n : ℕ} {η B : ℝ} (hη : 0 < η)
    (h : ∀ β : ℝ, |β| < η → ‖D8Coverage.Sn n (1 / 2 + β)‖ ≤ B) :
    ∀ β : ℝ, |β| ≤ η → ‖D8Coverage.Sn n (1 / 2 + β)‖ ≤ B := by
  have hcl : IsClosed {β : ℝ | ‖D8Coverage.Sn n (1 / 2 + β)‖ ≤ B} := by
    apply isClosed_le _ continuous_const
    exact continuous_norm.comp ((D8Assembly.continuous_Sn n).comp (continuous_const.add continuous_id))
  have hsub : Set.Ioo (-η) η ⊆ {β : ℝ | ‖D8Coverage.Sn n (1 / 2 + β)‖ ≤ B} := by
    intro β hβ
    exact h β (abs_lt.2 hβ)
  have hcl' := (hcl.closure_subset_iff.2 hsub)
  rw [closure_Ioo (by linarith)] at hcl'
  intro β hβ
  exact hcl' (Set.mem_Icc.2 (abs_le.1 hβ))

/-- **Row 4 of Theorem `pvcc-thm:conjC-all-n` from Remark `pvmb-rem:half-goal-bound`.**
Paper: D8 Subsection 6.3, Theorem `pvmb-thm:midband` through display `pvmb-eq:half_goal` and
Remark `pvmb-rem:half-goal-bound`; Table `pvcc-tab:cases`, Row 4. For all real `C₀, C₄`,
`HalfGoalBound C₀ C₄ → D8Coverage.MidBand C₀ C₄`: the open band `|β| < η` passes to the closed band
`|β| ≤ η` by continuity, and `C n L^{-10} ≤ max C 0 · n L^{-2}`. In particular with
`C₀ = C_IV + 1`, the form used by `D8Assembly.conjC_every_large_n'`. Covered: this deduction.
Not covered: `HalfGoalBound` itself (hypothesis). -/
theorem midBand_of_halfGoal (C₀ C₄ : ℝ) (h : HalfGoalBound C₀ C₄) : D8Coverage.MidBand C₀ C₄ := by
  obtain ⟨C, L₀, hC⟩ := h
  refine ⟨max C 0, le_max_right _ _, max L₀ 3, ?_⟩
  intro L hL n hn h1 h2
  have hL0 : L₀ ≤ L := le_trans (le_max_left _ _) hL
  have hL3 : 3 ≤ L := le_trans (le_max_right _ _) hL
  have hLr : (3 : ℝ) ≤ L := by exact_mod_cast hL3
  have hlog : 0 < Real.log L := Real.log_pos (by linarith)
  have hη : 0 < 5 * 10 ^ 5 * Real.sqrt (Real.log L / L) := by
    have : 0 < Real.log L / L := div_pos hlog (by linarith)
    positivity
  have hopen : ∀ β : ℝ, |β| < 5 * 10 ^ 5 * Real.sqrt (Real.log L / L) →
      ‖D8Coverage.Sn n (1 / 2 + β)‖ ≤ max C 0 * n / (L : ℝ) ^ 2 := by
    intro β hβ
    rw [← halfSum_eq_Sn]
    refine le_trans (hC L hL0 n hn h1 h2 β hβ) ?_
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hp : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hp2 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
    calc C * n / (L : ℝ) ^ 10 ≤ max C 0 * n / (L : ℝ) ^ 10 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) hn0
      _ ≤ max C 0 * n / (L : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) hp2 hp
  exact closed_of_open hη hopen


/-- **Theorem `pvcc-thm:conjC-all-n` (b) with Row 4 reduced to Remark
`pvmb-rem:half-goal-bound`**: `D8Assembly.conjC_every_large_n'` with `HalfGoalBound (C_IV + 1) C₄`
in place of `MidBand (C_IV + 1) C₄`. Paper: D8 Section 6.4, Theorem `pvcc-thm:conjC-all-n` (b),
Table `pvcc-tab:cases` (Row 4 with `C₀ = C_IV + 1`, `C₄ = 1`). -/
theorem conjC_every_large_n_halfGoal (κ C_IV C₄ : ℝ) (T₂ : ℕ → ℝ)
    (hT₂ : ∃ L₁ : ℕ, ∀ L ≥ L₁, T₂ L ≤ C_IV * Real.log L ^ 4)
    (h1 : D8Coverage.ThmRpoly κ) (hW : D8Assembly.WSNearHalf 1) (h3 : D8Coverage.CorB2 T₂)
    (h4 : HalfGoalBound (C_IV + 1) C₄) (h5 : D8Coverage.Residual κ (C_IV + 1) C₄)
    (hZ : D8Interfaces.CorZ) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, D8Coverage.InRange n L → D8Coverage.NonExc n →
      D8Coverage.ConjCBound n L :=
  D8Assembly.conjC_every_large_n' κ C_IV C₄ T₂ hT₂ h1 hW h3 (midBand_of_halfGoal _ _ h4) h5 hZ

/-! ## Part 3: sanity of the target: `MidBand` needs `C₄ > 0` -/

theorem bit_two_pow_of_lt {m j : ℕ} (h : j < m) : bit (2 ^ m) j = 0 := by
  unfold bit
  rw [Nat.pow_div h.le (by norm_num)]
  obtain ⟨k, hk⟩ : ∃ k, m - j = k + 1 := ⟨m - j - 1, by omega⟩
  rw [hk, pow_succ]; simp

/-- For `n = 2^{L-1}`, `L ≥ 3`: no transition in `[L/2, L - (ln L)^6)`. -/
theorem Tj_pow_eq_zero {L : ℕ} (hL : 3 ≤ L) :
    D8Coverage.Tj (2 ^ (L - 1)) L ((L : ℝ) / 2) ((L : ℝ) - Real.log L ^ 6) = 0 := by
  have hl : (1 : ℝ) ≤ Real.log L := by
    have h3 : (3 : ℝ) ≤ L := by exact_mod_cast hL
    have : Real.exp 1 ≤ L := le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) h3
    rw [← Real.exp_le_exp, Real.exp_log (by linarith)]; exact this
  have hl6 : (1 : ℝ) ≤ Real.log L ^ 6 := one_le_pow₀ hl
  unfold D8Coverage.Tj
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro j - ⟨-, h2, h3⟩
  have hj : (j : ℝ) + 2 < L := by linarith
  have hj' : j + 2 < L := by exact_mod_cast hj
  apply h3
  rw [bit_two_pow_of_lt (by omega), bit_two_pow_of_lt (by omega)]

/-- For `n = 2^k` and odd `x < 2^k`: `s(x) + s(2^k - x) = k + 1`. -/
theorem s_add_s_pow_sub_odd {k x : ℕ} (hx : Odd x) (hxk : x < 2 ^ k) :
    s x + s (2 ^ k - x) = k + 1 := by
  have h1 := s_pred_of_odd hx
  have hx1 : 1 ≤ x := hx.pos
  have h2 := s_complement (m := k) (c := x - 1) (by omega)
  rw [show 2 ^ k - 1 - (x - 1) = 2 ^ k - x by omega] at h2
  omega

/-- `|S_{2^k}(1/2)| ≥ ψ(n-1) - 2(ψ(n-1) - θ(n-1)) - 2 log 2` for `n = 2^k`. -/
theorem norm_Sn_pow_ge (k : ℕ) :
    ψ (((2 ^ k : ℕ) : ℝ) - 1) - 2 * (ψ (((2 ^ k : ℕ) : ℝ) - 1) - θ (((2 ^ k : ℕ) : ℝ) - 1)) -
      2 * Real.log 2 ≤ ‖D8Coverage.Sn (2 ^ k) (1 / 2 + 0)‖ := by
  set n := 2 ^ k with hn
  rw [← halfSum_eq_Sn]
  unfold halfSum
  simp only [zero_mul, mul_zero, Complex.exp_zero, mul_one, Complex.ofReal_zero]
  set ε : ℝ := (-1) ^ (k + 1)
  have hε : |ε| = 1 := by simp [ε]
  have hR : (∑ x ∈ Ico 1 n, (Λ x : ℂ) * (-1 : ℂ) ^ (s x + s (n - x))) =
      ((∑ x ∈ Ico 1 n, Λ x * (-1 : ℝ) ^ (s x + s (n - x)) : ℝ) : ℂ) := by push_cast; rfl
  rw [hR, Complex.norm_real, Real.norm_eq_abs]
  have hpt : ∀ x ∈ Ico 1 n, Λ x - 2 * (Λ x - if x.Prime then Real.log x else 0) -
      2 * (if x = 2 then Real.log 2 else 0) ≤ ε * (Λ x * (-1 : ℝ) ^ (s x + s (n - x))) := by
    intro x hx
    have hxn : x < n := (mem_Ico.1 hx).2
    have hΛ : 0 ≤ Λ x := vonMangoldt_nonneg
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hpp : (if x.Prime then Real.log x else 0) ≤ Λ x := by
      split_ifs with hp
      · rw [vonMangoldt_apply_prime hp]
      · exact hΛ
    have hpp0 : 0 ≤ (if x.Prime then Real.log x else 0) := by
      split_ifs <;> [exact Real.log_nonneg (by exact_mod_cast (mem_Ico.1 hx).1); exact le_refl _]
    have h2 : 0 ≤ (if x = 2 then Real.log 2 else 0) := by split_ifs <;> simp [hl2]
    rcases Nat.even_or_odd x with he | ho
    · -- even `x`: the term is at least `-Λ(x)`
      have hlow : -Λ x ≤ ε * (Λ x * (-1 : ℝ) ^ (s x + s (n - x))) := by
        have : |ε * (Λ x * (-1 : ℝ) ^ (s x + s (n - x)))| = Λ x := by
          rw [abs_mul, abs_mul, hε, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg hΛ]; ring
        have := neg_abs_le (ε * (Λ x * (-1 : ℝ) ^ (s x + s (n - x))))
        linarith
      by_cases hx2 : x = 2
      · subst hx2
        have hp : Nat.Prime 2 := Nat.prime_two
        rw [vonMangoldt_apply_prime hp] at hlow ⊢
        simp only [hp, ite_true]
        push_cast at hlow ⊢
        linarith
      · have hnp : ¬ x.Prime := by
          intro hp
          exact hx2 ((Nat.Prime.even_iff hp).1 he)
        simp only [hnp, hx2, ite_false]
        linarith
    · have hs := s_add_s_pow_sub_odd (k := k) ho hxn
      rw [hs]
      have : ε * (Λ x * (-1 : ℝ) ^ (k + 1)) = Λ x := by
        simp only [ε]; rw [show ((-1 : ℝ) ^ (k + 1)) * (Λ x * (-1) ^ (k + 1)) =
          Λ x * ((-1) ^ (k + 1)) ^ 2 by ring, ← pow_mul, show (k + 1) * 2 = 2 * (k + 1) by ring,
          pow_mul]; norm_num
      rw [this]; linarith
  have hsum := sum_le_sum hpt
  rw [← mul_sum] at hsum
  have habs : ε * (∑ x ∈ Ico 1 n, Λ x * (-1 : ℝ) ^ (s x + s (n - x))) ≤
      |∑ x ∈ Ico 1 n, Λ x * (-1 : ℝ) ^ (s x + s (n - x))| := by
    calc _ ≤ |ε * (∑ x ∈ Ico 1 n, Λ x * (-1 : ℝ) ^ (s x + s (n - x)))| := le_abs_self _
      _ = _ := by rw [abs_mul, hε, one_mul]
  have h2s : (∑ x ∈ Ico 1 n, (if x = 2 then Real.log 2 else 0)) ≤ Real.log 2 := by
    rw [sum_ite_eq']
    split_ifs <;> simp [Real.log_nonneg]
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, ← sum_filter,
    ← D8Assembly.psi_eq_Ico, ← D8Assembly.theta_eq_Ico] at hsum
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  linarith

/-- **`MidBand` is false without `C₄ > 0`.** For `C₀ > 0` and `C₄ ≤ 0`, `D8Coverage.MidBand C₀ C₄`
fails: `n = 2^{L-1}` satisfies both hypotheses (`T(n; [L/2, L-(ln L)^6)) = 0`, and
`C₄ (ln L)^13 ≤ 0`), while `|S_n(1/2)| ≥ 0.9 (n - 1) - 4 √n L - 2 > C n L^{-2}` for large `L`
(every odd `x < 2^k` has `s(x) + s(2^k - x) = k + 1`; prime number theorem from Mathlib).
This shows the hypothesis `C₄ > 0` of Theorem `pvmb-thm:midband` is needed; the paper states
it. Paper: D8 Subsection 6.3, Theorem `pvmb-thm:midband` ("Let `C₀, C₄ > 0` be fixed"). -/
theorem not_midBand_of_nonpos {C₀ C₄ : ℝ} (hC₀ : 0 < C₀) (hC₄ : C₄ ≤ 0) :
    ¬ D8Coverage.MidBand C₀ C₄ := by
  rintro ⟨C, _, L₀, h⟩
  obtain ⟨X₀, hX⟩ := D5SmallFreq.psi_ge_09
  have e1 : ∀ᶠ L : ℕ in Filter.atTop, C ≤ 0.1 * (L : ℝ) ^ 2 := by
    have : Filter.Tendsto (fun L : ℕ => 0.1 * (L : ℝ) ^ 2) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num)
        ((Filter.tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
    exact this.eventually_ge_atTop C
  have e3 : ∀ᶠ L : ℕ in Filter.atTop, X₀ + 1 ≤ (2 : ℝ) ^ (L - 1) := by
    have : Filter.Tendsto (fun L : ℕ => (2 : ℝ) ^ (L - 1)) Filter.atTop Filter.atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp (Filter.tendsto_sub_atTop_nat 1)
    exact this.eventually_ge_atTop _
  obtain ⟨L, hL⟩ := (e1.and (e3.and (D8Assembly.eventually_pow_le.and
    (Filter.eventually_ge_atTop (max L₀ 10))))).exists
  obtain ⟨hC1, hX1, hpow, hLL⟩ := hL
  have hL0 : L₀ ≤ L := le_trans (le_max_left _ _) hLL
  have hL10 : 10 ≤ L := le_trans (le_max_right _ _) hLL
  have hLr : (10 : ℝ) ≤ L := by exact_mod_cast hL10
  set n := 2 ^ (L - 1) with hn
  have hin : D8Coverage.InRange n L := ⟨le_rfl, Nat.pow_lt_pow_right (by norm_num) (by omega)⟩
  have hb := h L hL0 n hin (by rw [Tj_pow_eq_zero (by omega)]; push_cast; exact mul_pos hC₀ (pow_pos (Real.log_pos (by linarith)) 4))
    (le_trans (mul_nonpos_of_nonpos_of_nonneg hC₄ (by positivity)) (Nat.cast_nonneg _))
    0 (by simp; positivity)
  have hlow := norm_Sn_pow_ge (L - 1)
  rw [← hn] at hlow
  have hnr : (n : ℝ) = (2 : ℝ) ^ (L - 1) := by rw [hn]; push_cast; rfl
  -- the prime powers: `ψ - θ ≤ 2 √n L ≤ 0.05 n`
  have hpt := D8Assembly.psi_sub_theta_le_L (n := n) (L := L)
    (by rw [hn]; exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ L - 1)))
    hin.2
  have hpowL : (2 : ℝ) ^ L = 2 * n := by
    rw [hnr, ← pow_succ']; congr 1; omega
  have hsq : 40 * (L : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    nlinarith
  have hsqn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hps : ψ ((n : ℝ) - 1) - θ ((n : ℝ) - 1) ≤ 0.05 * n := by
    have : 2 * Real.sqrt n * L ≤ 0.05 * n := by
      have h0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
      nlinarith
    linarith
  have hpsi := hX ((n : ℝ) - 1) (by rw [hnr]; linarith)
  have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hn100 : (100 : ℝ) ≤ n := by
    have : (2 * 10 ^ 6 : ℝ) * 1000 ≤ 2 * 10 ^ 6 * (L : ℝ) ^ 3 := by
      have : (1000 : ℝ) ≤ (L : ℝ) ^ 3 := by nlinarith
      linarith
    linarith
  have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  have hup : C * n / (L : ℝ) ^ 2 ≤ 0.1 * n := by
    rw [div_le_iff₀ hL2]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hb' : ‖D8Coverage.Sn n (1 / 2 + 0)‖ ≤ C * n / (L : ℝ) ^ 2 := hb
  linarith

/-! ## Part 4: the other granted input, stated: the exhaustive computation of the remark after
Lemma `pvmb-lem:parity_cancel` -/

/-- `|ε|`, the number of ones of `ε ∈ {0,1}^k`. -/
def wt {k : ℕ} (ε : Fin k → Bool) : ℕ := (Finset.univ.filter (fun i => ε i = true)).card

/-- `s_{12}(z) = s(z mod 2^12)` for an integer `z`. -/
def s12 (z : ℤ) : ℕ := s (Int.toNat (z % 4096))

/-- `Ψ(Y) = Σ_ε σ_ε (s_{12}(Y + |ε| h* + c_ε) - s_{12}((N_I - Y - |ε| h* - d_ε) mod 2^12))`,
`h* = 16`, `σ_ε = (-1)^{|ε|+k}`. -/
def Psi (k : ℕ) (NI : ℤ) (c d : (Fin k → Bool) → ℤ) (Y : ℤ) : ℤ :=
  ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (wt ε + k) *
    ((s12 (Y + 16 * wt ε + c ε) : ℤ) - s12 (NI - Y - 16 * wt ε - d ε))

/-- **The exhaustive computation of the remark after Lemma `pvmb-lem:parity_cancel`** (D8
Subsection 6.3, "Extended borrow range"), granted by Theorem `pvmb-thm:midband`: for every
`12`-bit block `N_I` with `⌊N_I/64⌋ mod 8 ∈ {2,3,4,5}` (equivalently, its bits `7, 8` differ:
`transition_iff`), all incoming carries `c_ε ∈ {0,…,3}` and borrows
`d_ε ∈ {0,…,4}` (`ε ∈ {0,1}^k`), there are `Y₁ ≠ Y₂ ∈ [0, 2^12)` with the same outgoing carry
`⌊(Y + |ε|h* + c_ε)/2^12⌋` and the same outgoing borrow `-⌊(N_I - Y - |ε|h* - d_ε)/2^12⌋` at bit
`12` for every `ε`, and `Ψ(Y₂) - Ψ(Y₁)` odd. The paper reports `819,200` cases at `k = 1` and
`327,680,000` at `k = 2`, "programs available from the author". Not used by any theorem of this
file; stated so that the continuation proves it (by a checker proved sound, or by the case
analysis of the lemma's proof) rather than restating it. -/
def ParityCancelExhaustive (k : ℕ) : Prop :=
  ∀ NI : ℕ, NI < 4096 → NI / 64 % 8 ∈ ({2, 3, 4, 5} : Finset ℕ) →
    ∀ c d : (Fin k → Bool) → ℤ, (∀ ε, 0 ≤ c ε ∧ c ε ≤ 3) → (∀ ε, 0 ≤ d ε ∧ d ε ≤ 4) →
      ∃ Y₁ Y₂ : ℤ, 0 ≤ Y₁ ∧ Y₁ < 4096 ∧ 0 ≤ Y₂ ∧ Y₂ < 4096 ∧ Y₁ ≠ Y₂ ∧
        (∀ ε, (Y₁ + 16 * wt ε + c ε) / 4096 = (Y₂ + 16 * wt ε + c ε) / 4096 ∧
          ((NI : ℤ) - Y₁ - 16 * wt ε - d ε) / 4096 = ((NI : ℤ) - Y₂ - 16 * wt ε - d ε) / 4096) ∧
        Odd (Psi k NI c d Y₂ - Psi k NI c d Y₁)

/-- The two readings of the transition hypothesis of Lemma `pvmb-lem:parity_cancel` agree:
bits `7, 8` of `N_I` differ iff `⌊N_I/64⌋ mod 8 ∈ {2,3,4,5}`. -/
theorem transition_iff (NI : ℕ) :
    NI / 128 % 2 ≠ NI / 256 % 2 ↔ NI / 64 % 8 ∈ ({2, 3, 4, 5} : Finset ℕ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

end DigitSums.D8RowMidband

#print axioms DigitSums.D8RowMidband.halfSum_eq_Sn
#print axioms DigitSums.D8RowMidband.midBand_of_halfGoal
#print axioms DigitSums.D8RowMidband.not_midBand_of_nonpos
#print axioms DigitSums.D8RowMidband.conjC_every_large_n_halfGoal
#print axioms DigitSums.D8RowMidband.transition_iff
