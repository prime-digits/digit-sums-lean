import Mathlib
import DigitSums.D8RowMidband2

/-!
# D8 Row 4, continuation (work package D8-MB3): the Stage 1 reduction of Theorem `pvmb-thm:midband`

Paper: `notes/round4-2026-11-25/papers-staging/D8-central-without-note/central_without_the_note.tex`
(md5 `9f926721…`), Subsection `pv-sec-midband`, proof of Theorem `pvmb-thm:midband` (Theorem 6.25),
Stage 1 ("Collar peeling and Taylor reduction").

Main result: `halfGoal_of_taylor_flo : TaylorSplitStep1 (5·10^5) → FloGoal C₄ → HalfGoalBound C₀ C₄`
(for every real `C₀`, `C₄`): Remark `pvmb-rem:half-goal-bound` from Step 1 of the proof of Theorem
`thm:wgZ` (the Taylor split) and display `pvmb-eq:Flo_goal` (the output of Stages 2–3).

* Part A: small identities (`F_lo` = `H_bot` on `x ≤ n`, `Y(x) = s(x) - s(n-x)`, `|f(x)| ≤ ‖f‖_A`,
  the Wiener expansion bound `fourier_bound`).
* Part B: `stage1_core`, the non-asymptotic Stage 1 inequality: Taylor split, Cauchy–Schwarz for
  the tail, collar peeling outside `E_{a'}`, Wiener expansion of `ε F_hi P`.
* Part C: the asymptotic bookkeeping (`T_top ≤ (ln L)^6 + C₀ (ln L)^4 + 2`, `b - a ≥ 3ρ`,
  `ρ ≥ 5`, the three error terms `≤ n L^{-10}`) and the assembly.
-/

set_option autoImplicit false

namespace DigitSums.D8RowMidband4

open Finset ArithmeticFunction DigitSums.ClassicalIneq DigitSums.D8Analytic5

/-! ## Part A: identities -/

theorem sub_mod_eq (n x P : ℕ) (hP : 0 < P) (hx : x ≤ n) :
    (n - x) % P = (n % P + P - x % P) % P := by
  have h1 : x % P < P := Nat.mod_lt _ hP
  have h2 : x % P ≤ n % P + P := by omega
  zify [hx, h2]
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  have : ((n : ℤ) - x) - ((n : ℤ) % P + P - (x : ℤ) % P) = P * ((n : ℤ) / P - (x : ℤ) / P - 1) := by
    rw [Int.emod_def (n : ℤ), Int.emod_def (x : ℤ)]; ring
  rw [this, Int.mul_emod_right]

/-- `F_lo(x) = H_bot(x)` (as functions of `x ≤ n`, `t = a'`). -/
theorem Flo_eq_Hbot {n a' x : ℕ} (hx : x ≤ n) :
    D8RowMidband2.Flo n a' x = ((D8Coverage.Hbot n a' x : ℤ) : ℂ) := by
  unfold D8RowMidband2.Flo D8Coverage.Hbot
  rw [sub_mod_eq n x (2 ^ a') (by positivity) hx]
  push_cast; rfl

/-- `Y(x) = s(x) - s(n - x)` for `x ≤ n < 2^L`. -/
theorem Yfun_eq {n L x : ℕ} (hn : n < 2 ^ L) (hx : x ≤ n) :
    D8RowMidband2.Yfun n L x = (s x : ℝ) - s (n - x) := by
  unfold D8RowMidband2.Yfun
  congr 3
  rw [show n + 2 ^ L - x = (n - x) + 2 ^ L by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

/-- `|f(x)| ≤ ‖f‖_{A(ℤ/N)}` for `x < N`. -/
theorem norm_le_W (N : ℕ) (hN : 1 ≤ N) (f : ℕ → ℂ) {x : ℕ} (hx : x < N) : ‖f x‖ ≤ D8Analytic5.W N f := by
  rw [← inversion N hN f x hx]
  refine (norm_sum_le _ _).trans ?_
  unfold D8Analytic5.W
  apply sum_le_sum
  intro k _
  rw [norm_mul, norm_eC, mul_one]

/-- **Wiener expansion.** If every additive twist of the coefficients `c` on `[1, n)` is at most
`B`, then `|Σ_{1≤x<n} c(x) G(x)| ≤ ‖G‖_{A(ℤ/N)} B`, for `n ≤ N`. -/
theorem fourier_bound (N n : ℕ) (hN : 1 ≤ N) (hn : n ≤ N) (c G : ℕ → ℂ) (B : ℝ)
    (h : ∀ ϑ : ℝ, ‖∑ x ∈ Ico 1 n, c x * Complex.exp (2 * Real.pi * Complex.I * (ϑ * x))‖ ≤ B) :
    ‖∑ x ∈ Ico 1 n, c x * G x‖ ≤ D8Analytic5.W N G * B := by
  have e1 : ∑ x ∈ Ico 1 n, c x * G x = ∑ k ∈ range N, coef N G k *
      ∑ x ∈ Ico 1 n, c x * Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / N : ℝ) * x)) := by
    have : ∀ x ∈ Ico 1 n, c x * G x = ∑ k ∈ range N, coef N G k *
        (c x * Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / N : ℝ) * x))) := by
      intro x hx
      have hxN : x < N := lt_of_lt_of_le (mem_Ico.1 hx).2 hn
      conv_lhs => rw [← inversion N hN G x hxN]
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      unfold eC
      push_cast
      ring_nf
    rw [sum_congr rfl this, sum_comm]
    apply sum_congr rfl
    intro k _
    rw [mul_sum]
  rw [e1]
  refine (norm_sum_le _ _).trans ?_
  unfold D8Analytic5.W
  rw [sum_mul]
  apply sum_le_sum
  intro k _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)

/-- `Λ(x) ≤ L` for `x < n < 2^L`. -/
theorem vonMangoldt_le_L {n L x : ℕ} (hn : n < 2 ^ L) (hx : x < n) : Λ x ≤ (L : ℝ) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · simp only [ArithmeticFunction.map_zero]; exact Nat.cast_nonneg L
  have hpos : 0 < n := by omega
  refine vonMangoldt_le_log.trans ((Real.log_le_log (by exact_mod_cast hx0)
    (by exact_mod_cast hx.le : (x : ℝ) ≤ n)).trans ?_)
  have h1 : Real.log n ≤ Real.log ((2 : ℝ) ^ L) :=
    Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hn.le)
  rw [Real.log_pow] at h1
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have : (L : ℝ) * Real.log 2 ≤ L := by
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  linarith

/-! ## Part B: the non-asymptotic Stage 1 inequality -/

/-- **Stage 1 of the proof of Theorem `pvmb-thm:midband`, non-asymptotic form.** Paper: D8
Subsection 6.3, proof of Theorem `pvmb-thm:midband`, Stage 1 (from "For `|β| < η` …" to display
`pvmb-eq:Flo_goal`). Let `n ∈ [2^{L-1}, 2^L)` have a constant run `[a, b)` of digit `d`, with
`a' = a + 3ρ ≤ b < L`, `ρ ≥ 1`. Let `P` be any function with
`Σ_{x<n} |e(βY(x)) - P(x)|² ≤ τ` (the Taylor tail), and suppose
`|Σ_{1≤x<n} Λ(x) F_lo(x) e(ϑx)| ≤ B` for every real `ϑ` (display `pvmb-eq:Flo_goal`). Then
`|S_n(1/2+β)| ≤ √(n L² τ) + ‖F_hi‖_A ‖P‖_A B + 2n 2^{-3ρ} L (‖P‖_A + ‖F_hi‖_A ‖P‖_A)`:
the tail by Cauchy–Schwarz (with the crude `Σ Λ² ≤ n L²` in place of the paper's `≤ nL`), the
exceptional set `E_{a'}` by Lemma `pvmb-lem:collar_peel` (`|E_{a'}| ≤ 2n 2^{-3ρ}`, summand
`≤ L(|P| + |ε F_hi P|)`), and the rest by collar peeling and the Wiener expansion of `ε F_hi P`. -/
theorem stage1_core {n L a b d ρ : ℕ} (β : ℝ) (P : ℕ → ℂ) (τ B : ℝ)
    (hn : D8Coverage.InRange n L) (hd : d ≤ 1) (hab : a + 3 * ρ ≤ b) (hbL : b < L)
    (hrun : ∀ i, a ≤ i → i < b → bit n i = d)
    (htail : ∑ x ∈ range n,
      ‖Complex.exp (2 * Real.pi * Complex.I * (β * D8RowMidband2.Yfun n L x)) - P x‖ ^ 2 ≤ τ)
    (hflo : ∀ ϑ : ℝ, ‖∑ x ∈ Ico 1 n, (Λ x : ℂ) * D8RowMidband2.Flo n (a + 3 * ρ) x *
        Complex.exp (2 * Real.pi * Complex.I * (ϑ * x))‖ ≤ B) :
    ‖D8RowMidband.halfSum n β‖ ≤ Real.sqrt (n * (L : ℝ) ^ 2 * τ) +
      D8Analytic5.W (2 ^ L) (fun x => ((D8Coverage.Fhi n L b d x : ℤ) : ℂ)) * D8Analytic5.W (2 ^ L) P * B +
      2 * n * ((2 : ℝ) ^ (3 * ρ))⁻¹ * L *
        (D8Analytic5.W (2 ^ L) P + D8Analytic5.W (2 ^ L) (fun x => ((D8Coverage.Fhi n L b d x : ℤ) : ℂ)) * D8Analytic5.W (2 ^ L) P) := by
  set a' := a + 3 * ρ with ha'
  set N := 2 ^ L with hN
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hnN : n < N := hn.2
  set WF := D8Analytic5.W N (fun x => ((D8Coverage.Fhi n L b d x : ℤ) : ℂ)) with hWF
  set WP := D8Analytic5.W N P with hWP
  set ε : ℂ := ((D8Analytic4.epsCP n a' b d : ℤ) : ℂ) with hε
  set G : ℕ → ℂ := fun x => ε * (((D8Coverage.Fhi n L b d x : ℤ) : ℂ) * P x) with hG
  set Et : ℕ → ℂ := fun x =>
    Complex.exp (2 * Real.pi * Complex.I * (β * D8RowMidband2.Yfun n L x)) - P x with hEt
  set σ : ℕ → ℂ := fun x => (-1 : ℂ) ^ (s x + s (n - x)) with hσ
  have hεn : ‖ε‖ = 1 := by
    rw [hε]; unfold D8Analytic4.epsCP; push_cast; simp
  have hσn : ∀ x, ‖σ x‖ = 1 := fun x => by simp [hσ]
  have hWG : D8Analytic5.W N G ≤ WF * WP := by
    rw [hG, W_smul, hεn, one_mul]
    exact W_mul_le N hN1 _ _
  have hWP0 : 0 ≤ WP := W_nonneg _ _
  have hWF0 : 0 ≤ WF := W_nonneg _ _
  have hΛ : ∀ x ∈ Ico 1 n, Λ x ≤ (L : ℝ) := fun x hx => vonMangoldt_le_L hn.2 (mem_Ico.1 hx).2
  -- the Taylor split
  have hsplit : D8RowMidband.halfSum n β =
      ∑ x ∈ Ico 1 n, (Λ x : ℂ) * σ x * P x + ∑ x ∈ Ico 1 n, (Λ x : ℂ) * σ x * Et x := by
    unfold D8RowMidband.halfSum
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    have hxn : x ≤ n := (mem_Ico.1 hx).2.le
    simp only [hEt, hσ, Yfun_eq hn.2 hxn]
    push_cast
    ring
  -- the tail
  have htail' : ‖∑ x ∈ Ico 1 n, (Λ x : ℂ) * σ x * Et x‖ ≤ Real.sqrt (n * (L : ℝ) ^ 2 * τ) := by
    refine (norm_sum_le _ _).trans ?_
    have e : ∀ x ∈ Ico 1 n, ‖(Λ x : ℂ) * σ x * Et x‖ = Λ x * ‖Et x‖ := by
      intro x _
      rw [norm_mul, norm_mul, hσn, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg vonMangoldt_nonneg]
    rw [sum_congr rfl e]
    have hcs := sum_mul_sq_le_sq_mul_sq (Ico 1 n) (fun x => Λ x) (fun x => ‖Et x‖)
    have h1 : ∑ x ∈ Ico 1 n, (Λ x) ^ 2 ≤ n * (L : ℝ) ^ 2 := by
      calc ∑ x ∈ Ico 1 n, (Λ x) ^ 2 ≤ ∑ _x ∈ Ico 1 n, (L : ℝ) ^ 2 := by
            apply sum_le_sum; intro x hx
            exact pow_le_pow_left₀ vonMangoldt_nonneg (hΛ x hx) 2
        _ = ((n - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ n * (L : ℝ) ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast Nat.sub_le n 1
    have h2 : ∑ x ∈ Ico 1 n, ‖Et x‖ ^ 2 ≤ τ := by
      refine le_trans ?_ htail
      apply sum_le_sum_of_subset_of_nonneg
      · intro x hx; exact mem_range.2 (mem_Ico.1 hx).2
      · intro x _ _; positivity
    apply Real.le_sqrt_of_sq_le
    refine hcs.trans ?_
    have h3 : 0 ≤ ∑ x ∈ Ico 1 n, ‖Et x‖ ^ 2 := sum_nonneg (fun x _ => by positivity)
    calc (∑ x ∈ Ico 1 n, (Λ x) ^ 2) * ∑ x ∈ Ico 1 n, ‖Et x‖ ^ 2
        ≤ (n * (L : ℝ) ^ 2) * ∑ x ∈ Ico 1 n, ‖Et x‖ ^ 2 := mul_le_mul_of_nonneg_right h1 h3
      _ ≤ (n * (L : ℝ) ^ 2) * τ := mul_le_mul_of_nonneg_left h2 (by positivity)
  -- collar peeling
  set Eset : ℕ → Prop := fun x => ∀ i, a ≤ i → i < a' → bit x i = d with hEset
  have hpeel : ∀ x ∈ Ico 1 n, ¬ Eset x → σ x * P x = D8RowMidband2.Flo n a' x * G x := by
    intro x hx hx'
    have hxn : x ≤ n := (mem_Ico.1 hx).2.le
    have hE : ∃ i, a ≤ i ∧ i < a' ∧ bit x i ≠ d := by
      simp only [hEset, not_forall] at hx'
      obtain ⟨i, h1, h2, h3⟩ := hx'
      exact ⟨i, h1, h2, h3⟩
    have hid := D8Analytic4.collar_peel_identity (L := L) hn.2 hxn hd (by omega) hab hbL hrun hE
    have hid' : σ x = ε * ((D8Coverage.Fhi n L b d x : ℤ) : ℂ) * ((D8Coverage.Hbot n a' x : ℤ) : ℂ) := by
      simp only [hσ, hε]
      have := congrArg (fun z : ℤ => (z : ℂ)) hid
      push_cast at this ⊢
      rw [this]
    rw [hid', Flo_eq_Hbot hxn, hG]
    ring
  have hdec : ∑ x ∈ Ico 1 n, (Λ x : ℂ) * σ x * P x =
      ∑ x ∈ Ico 1 n, (Λ x : ℂ) * D8RowMidband2.Flo n a' x * G x +
      ∑ x ∈ (Ico 1 n).filter Eset,
        (Λ x : ℂ) * (σ x * P x - D8RowMidband2.Flo n a' x * G x) := by
    rw [sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    split_ifs with hE
    · ring
    · rw [add_zero, mul_assoc, hpeel x hx hE]; ring
  -- the main term
  have hmain : ‖∑ x ∈ Ico 1 n, (Λ x : ℂ) * D8RowMidband2.Flo n a' x * G x‖ ≤ WF * WP * B := by
    have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hflo 0)
    have := fourier_bound N n hN1 hnN.le (fun x => (Λ x : ℂ) * D8RowMidband2.Flo n a' x) G B hflo
    exact this.trans (mul_le_mul_of_nonneg_right hWG hB0)
  -- the exceptional set
  have hexc : ‖∑ x ∈ (Ico 1 n).filter Eset,
        (Λ x : ℂ) * (σ x * P x - D8RowMidband2.Flo n a' x * G x)‖ ≤
      2 * n * ((2 : ℝ) ^ (3 * ρ))⁻¹ * L * (WP + WF * WP) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ x ∈ (Ico 1 n).filter Eset,
        ‖(Λ x : ℂ) * (σ x * P x - D8RowMidband2.Flo n a' x * G x)‖ ≤ L * (WP + WF * WP) := by
      intro x hx
      have hx1 := (mem_filter.1 hx).1
      have hxN : x < N := lt_trans (mem_Ico.1 hx1).2 hnN
      have hxn : x ≤ n := (mem_Ico.1 hx1).2.le
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
      apply mul_le_mul (hΛ x hx1) _ (norm_nonneg _) (Nat.cast_nonneg L)
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, hσn, one_mul]; exact norm_le_W N hN1 P hxN
      · rw [norm_mul, Flo_eq_Hbot hxn]
        have : ‖((D8Coverage.Hbot n a' x : ℤ) : ℂ)‖ = 1 := by
          unfold D8Coverage.Hbot; push_cast; simp
        rw [this, one_mul]
        exact (norm_le_W N hN1 G hxN).trans hWG
    refine (sum_le_sum hterm).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hcard : (((Ico 1 n).filter Eset).card : ℝ) ≤ 2 * n * ((2 : ℝ) ^ (3 * ρ))⁻¹ := by
      refine le_trans ?_ (D8Analytic4.collar_peel_card_E (a := a) (ρ := ρ) (d := d) hn (by omega) (by omega))
      exact_mod_cast card_le_card (by
        intro x hx
        simp only [mem_filter, mem_Ico, mem_range] at hx ⊢
        exact ⟨hx.1.2, hx.2⟩)
    have : 0 ≤ (L : ℝ) * (WP + WF * WP) := by positivity
    calc (((Ico 1 n).filter Eset).card : ℝ) * (L * (WP + WF * WP))
        ≤ (2 * n * ((2 : ℝ) ^ (3 * ρ))⁻¹) * (L * (WP + WF * WP)) :=
          mul_le_mul_of_nonneg_right hcard this
      _ = 2 * n * ((2 : ℝ) ^ (3 * ρ))⁻¹ * L * (WP + WF * WP) := by ring
  rw [hsplit, hdec]
  calc ‖∑ x ∈ Ico 1 n, (Λ x : ℂ) * D8RowMidband2.Flo n a' x * G x +
        ∑ x ∈ (Ico 1 n).filter Eset, (Λ x : ℂ) * (σ x * P x - D8RowMidband2.Flo n a' x * G x) +
        ∑ x ∈ Ico 1 n, (Λ x : ℂ) * σ x * Et x‖
      ≤ ‖∑ x ∈ Ico 1 n, (Λ x : ℂ) * D8RowMidband2.Flo n a' x * G x‖ +
        ‖∑ x ∈ (Ico 1 n).filter Eset, (Λ x : ℂ) * (σ x * P x - D8RowMidband2.Flo n a' x * G x)‖ +
        ‖∑ x ∈ Ico 1 n, (Λ x : ℂ) * σ x * Et x‖ := norm_add₃_le
    _ ≤ WF * WP * B + 2 * n * ((2 : ℝ) ^ (3 * ρ))⁻¹ * L * (WP + WF * WP) +
        Real.sqrt (n * (L : ℝ) ^ 2 * τ) := by gcongr
    _ = _ := by ring

/-! ## Part C: the asymptotic bookkeeping -/

/-- `T_top = T(n; [b, L)) ≤ T(n; [L/2, L - (ln L)^6)) + (ln L)^6 + 1` for `b ≥ L/2`
(the second display of Stage 1, with `+1` for the rounding at `L - (ln L)^6`). -/
theorem Ttop_le {n L b : ℕ} (hb : (L : ℝ) / 2 ≤ b) :
    (D8Coverage.Tj n L b L : ℝ) ≤
      D8Coverage.Tj n L ((L : ℝ) / 2) ((L : ℝ) - Real.log L ^ 6) + (Real.log L ^ 6 + 1) := by
  set l6 := Real.log L ^ 6 with hl6
  have hl60 : 0 ≤ l6 := by rw [hl6]; positivity
  unfold D8Coverage.Tj
  set A := (range L).filter (fun j : ℕ =>
    (L : ℝ) / 2 ≤ (j : ℝ) ∧ (j : ℝ) + 1 < (L : ℝ) - l6 ∧ bit n j ≠ bit n (j + 1)) with hA
  set Bs := (range L).filter (fun j : ℕ => (L : ℝ) - l6 ≤ (j : ℝ) + 1) with hBs
  have hsub : (range L).filter (fun j : ℕ => (b : ℝ) ≤ (j : ℝ) ∧ (j : ℝ) + 1 < (L : ℝ) ∧
      bit n j ≠ bit n (j + 1)) ⊆ A ∪ Bs := by
    intro j hj
    rw [mem_filter] at hj
    rw [mem_union, hA, hBs, mem_filter, mem_filter]
    by_cases h : (L : ℝ) - l6 ≤ (j : ℝ) + 1
    · exact Or.inr ⟨hj.1, h⟩
    · push Not at h
      exact Or.inl ⟨hj.1, by linarith [hj.2.1], h, hj.2.2.2⟩
  have hB : (Bs.card : ℝ) ≤ l6 + 1 := by
    have hc : Bs.card ≤ ⌊l6⌋₊ + 1 := by
      have := card_le_card_of_injOn (fun j => L - 1 - j) (s := Bs) (t := range (⌊l6⌋₊ + 1))
        (by
          intro j hj
          rw [mem_coe, hBs, mem_filter, mem_range] at hj
          rw [mem_coe, mem_range]
          show L - 1 - j < ⌊l6⌋₊ + 1
          have e : ((L - 1 - j : ℕ) : ℝ) + j + 1 = L := by
            have : L - 1 - j + j + 1 = L := by omega
            exact_mod_cast this
          have : ((L - 1 - j : ℕ) : ℝ) ≤ l6 := by linarith [hj.2]
          have := Nat.le_floor this
          omega)
        (by
          intro j hj j' hj' h
          rw [mem_coe, hBs, mem_filter, mem_range] at hj hj'
          simp only at h
          omega)
      simpa using this
    calc (Bs.card : ℝ) ≤ ((⌊l6⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hc
      _ ≤ l6 + 1 := by push_cast; linarith [Nat.floor_le hl60]
  refine le_trans (Nat.cast_le.2 (card_le_card hsub)) ?_
  refine le_trans (Nat.cast_le.2 (card_union_le A Bs)) ?_
  push_cast
  linarith

/-- Eventually `M ≤ ln L` and `(ln L)^14 ≤ L`. -/
theorem eventually_big (M : ℝ) : ∃ L₀ : ℕ, ∀ L ≥ L₀, M ≤ Real.log L ∧ Real.log L ^ 14 ≤ L := by
  have h1 : ∀ᶠ L : ℕ in Filter.atTop, M ≤ Real.log L :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop M
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, ‖Real.log x ^ 14‖ ≤ 1 * ‖x‖ :=
    (Real.isLittleO_pow_log_id_atTop (n := 14)).bound one_pos
  have h2' := tendsto_natCast_atTop_atTop.eventually h2
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 (h1.and h2')
  refine ⟨L₀, fun L hL => ⟨(hL₀ L hL).1, ?_⟩⟩
  have := (hL₀ L hL).2
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L)] at this
  exact (le_abs_self _).trans this

/-- The polynomial inequality behind the error terms: for `l ≥ 2`, `A ≥ 1`, `c ≥ 0` and
`l ≥ 2A + c + 16`, `2A l^5 + c l^2 + 16 l ≤ l^7`. -/
theorem poly_le {l A c : ℝ} (hl : 2 ≤ l) (hA : 1 ≤ A) (hc : 0 ≤ c) (hlA : 2 * A + c + 16 ≤ l) :
    2 * A * l ^ 5 + c * l ^ 2 + 16 * l ≤ l ^ 7 := by
  have h1 : l ≤ l ^ 5 := by
    calc l = l ^ 1 := (pow_one l).symm
      _ ≤ l ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h2 : l ^ 2 ≤ l ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5 : 0 ≤ l ^ 5 := by positivity
  have h3 : (2 * A + c + 16) * l ^ 5 ≤ l * l ^ 5 := mul_le_mul_of_nonneg_right hlA h5
  have h4 : l * l ^ 5 ≤ l ^ 7 := by
    have : l * l ^ 5 = l ^ 6 := by ring
    rw [this]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  nlinarith

/-- `((L)^2)^{T+1} ≤ exp(2l(A l^4 + l^6 + 2))` when `T ≤ A l^4 + l^6 + 1`, `L = e^l`, `l ≥ 0`. -/
theorem WF_exp_le {L : ℝ} {l A : ℝ} {T : ℕ} (hL : Real.exp l = L) (hl : 0 ≤ l)
    (hT : (T : ℝ) ≤ A * l ^ 4 + l ^ 6 + 1) :
    (L ^ 2) ^ (T + 1) ≤ Real.exp (2 * l * (A * l ^ 4 + l ^ 6 + 2)) := by
  rw [← hL, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
  apply Real.exp_le_exp.2
  push_cast
  nlinarith

/-- The tail term: `√(n L² · 2n L^{-32}) ≤ n L^{-10}` for `L^{10} ≥ 2`. -/
theorem tail_le {n L : ℝ} (hn : 0 ≤ n) (hL : 0 < L) (hL10 : 2 ≤ L ^ 10) :
    Real.sqrt (n * L ^ 2 * (2 * n * L ^ (-(32 : ℝ)))) ≤ n / L ^ 10 := by
  have e1 : L ^ (-(32 : ℝ)) = (L ^ 32)⁻¹ := by
    rw [Real.rpow_neg hL.le]; norm_cast
  have e : n * L ^ 2 * (2 * n * L ^ (-(32 : ℝ))) = (n / L ^ 10) ^ 2 * (2 / L ^ 10) := by
    rw [e1]; field_simp
  rw [e]
  have h0 : 0 ≤ n / L ^ 10 := by positivity
  have h1 : 2 / L ^ 10 ≤ 1 := by rw [div_le_one (by positivity)]; exact hL10
  calc Real.sqrt ((n / L ^ 10) ^ 2 * (2 / L ^ 10)) ≤ Real.sqrt ((n / L ^ 10) ^ 2) :=
        Real.sqrt_le_sqrt (by
          calc (n / L ^ 10) ^ 2 * (2 / L ^ 10) ≤ (n / L ^ 10) ^ 2 * 1 :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = _ := mul_one _)
    _ = n / L ^ 10 := Real.sqrt_sq h0

/-- The main term: `‖F_hi‖_A ‖P‖_A · C n e^{-4l^7} ≤ n L^{-10}`. -/
theorem main_le {n L l A c CF WF WP : ℝ} (hn : 0 ≤ n) (hL : Real.exp l = L) (hl : 2 ≤ l)
    (hA : 1 ≤ A) (hc : 0 ≤ c) (hlA : 2 * A + c + 16 ≤ l) (hCF : CF ≤ Real.exp l) (hCF0 : 0 ≤ CF)
    (hWF : WF ≤ Real.exp (2 * l * (A * l ^ 4 + l ^ 6 + 2))) (_hWF0 : 0 ≤ WF)
    (hWP : WP ≤ Real.exp (c * l ^ 2)) (hWP0 : 0 ≤ WP) :
    WF * WP * (CF * n * Real.exp (-4 * l ^ 7)) ≤ n / L ^ 10 := by
  have hp := poly_le hl hA hc hlA
  have key : 2 * l * (A * l ^ 4 + l ^ 6 + 2) + c * l ^ 2 + l + -4 * l ^ 7 ≤ -10 * l := by
    have e : 2 * l * (A * l ^ 4 + l ^ 6 + 2) = 2 * A * l ^ 5 + 2 * l ^ 7 + 4 * l := by ring
    have : 0 ≤ l ^ 7 := by positivity
    linarith
  have hL10 : L ^ 10 = Real.exp (10 * l) := by
    rw [← hL, ← Real.exp_natCast_mul]; norm_num
  calc WF * WP * (CF * n * Real.exp (-4 * l ^ 7))
      ≤ Real.exp (2 * l * (A * l ^ 4 + l ^ 6 + 2)) * Real.exp (c * l ^ 2) *
          (Real.exp l * n * Real.exp (-4 * l ^ 7)) := by
        gcongr
    _ = n * Real.exp (2 * l * (A * l ^ 4 + l ^ 6 + 2) + c * l ^ 2 + l + -4 * l ^ 7) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
    _ ≤ n * Real.exp (-10 * l) := by gcongr
    _ = n / L ^ 10 := by
        rw [hL10, div_eq_mul_inv, ← Real.exp_neg]; ring_nf

/-- The exceptional-set term: `2n 2^{-3ρ} L (‖P‖_A + ‖F_hi‖_A ‖P‖_A) ≤ n L^{-10}` when
`(ρ + 1) l^5 ≥ L ≥ l^{14}`. -/
theorem exc_le {n L l A c WF WP : ℝ} {ρ : ℕ} (hn : 0 ≤ n) (hL : Real.exp l = L) (hl : 3 ≤ l)
    (hA : 1 ≤ A) (hc : 0 ≤ c) (hlA : 2 * A + c + 16 ≤ l)
    (hWF : WF ≤ Real.exp (2 * l * (A * l ^ 4 + l ^ 6 + 2))) (hWF0 : 0 ≤ WF)
    (hWP : WP ≤ Real.exp (c * l ^ 2)) (hWP0 : 0 ≤ WP)
    (hρ : L ≤ ((ρ : ℝ) + 1) * l ^ 5) (h14 : l ^ 14 ≤ L) :
    2 * n * ((2 : ℝ) ^ (3 * ρ))⁻¹ * L * (WP + WF * WP) ≤ n / L ^ 10 := by
  have hp := poly_le (by linarith) hA hc hlA
  set X := 2 * l * (A * l ^ 4 + l ^ 6 + 2) with hX
  have hX0 : 0 ≤ X := by
    have h0 : (0 : ℝ) ≤ l := by linarith
    rw [hX]; positivity
  -- `ρ ≥ l^9 - 1`
  have hl5 : 0 < l ^ 5 := by positivity
  have hρ9 : l ^ 9 - 1 ≤ (ρ : ℝ) := by
    have : (l ^ 9 - 1 + 1) * l ^ 5 ≤ ((ρ : ℝ) + 1) * l ^ 5 := by
      have : (l ^ 9 - 1 + 1) * l ^ 5 = l ^ 14 := by ring
      linarith
    have := le_of_mul_le_mul_right this hl5
    linarith
  have hl7 : 0 ≤ l ^ 7 := by positivity
  have h29 : 3 * l ^ 7 + 2 ≤ 2 * l ^ 9 := by
    have : 9 * l ^ 7 ≤ l ^ 2 * l ^ 7 := mul_le_mul_of_nonneg_right (by nlinarith) hl7
    have e : l ^ 2 * l ^ 7 = l ^ 9 := by ring
    have : 1 ≤ l ^ 7 := one_le_pow₀ (by linarith)
    nlinarith
  have key : 2 * l + c * l ^ 2 + X + -2 * (ρ : ℝ) ≤ -10 * l := by
    have e : X = 2 * A * l ^ 5 + 2 * l ^ 7 + 4 * l := by rw [hX]; ring
    rw [e]; linarith
  -- `2^{-3ρ} ≤ e^{-2ρ}`
  have h8 : ((2 : ℝ) ^ (3 * ρ))⁻¹ ≤ Real.exp (-2 * ρ) := by
    have he2 : Real.exp 2 ≤ 8 := by
      have := Real.exp_one_lt_d9
      have e : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [e]; nlinarith [Real.exp_pos 1]
    have : Real.exp (2 * ρ) ≤ (2 : ℝ) ^ (3 * ρ) := by
      rw [show (2 * (ρ : ℝ)) = ρ * 2 by ring, Real.exp_natCast_mul, pow_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 2).le (by norm_num; linarith) ρ
    rw [show (-2 * (ρ : ℝ)) = -(2 * ρ) by ring, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) this
  have h4 : 4 ≤ Real.exp l := by linarith [Real.add_one_le_exp l]
  have hL10 : L ^ 10 = Real.exp (10 * l) := by
    rw [← hL, ← Real.exp_natCast_mul]; norm_num
  have hsum : WP + WF * WP ≤ 2 * Real.exp (c * l ^ 2) * Real.exp X := by
    have h1X : 1 ≤ Real.exp X := Real.one_le_exp hX0
    have : WP + WF * WP = WP * (1 + WF) := by ring
    rw [this]
    calc WP * (1 + WF) ≤ Real.exp (c * l ^ 2) * (Real.exp X + Real.exp X) := by gcongr
      _ = 2 * Real.exp (c * l ^ 2) * Real.exp X := by ring
  have hLpos : 0 < L := by rw [← hL]; exact Real.exp_pos l
  calc 2 * n * ((2 : ℝ) ^ (3 * ρ))⁻¹ * L * (WP + WF * WP)
      ≤ 2 * n * Real.exp (-2 * ρ) * L * (2 * Real.exp (c * l ^ 2) * Real.exp X) := by
        gcongr
    _ = n * (4 * Real.exp l) * Real.exp (c * l ^ 2) * Real.exp X * Real.exp (-2 * ρ) := by
        rw [← hL]; ring
    _ ≤ n * (Real.exp l * Real.exp l) * Real.exp (c * l ^ 2) * Real.exp X * Real.exp (-2 * ρ) := by
        gcongr
    _ = n * Real.exp (2 * l + c * l ^ 2 + X + -2 * (ρ : ℝ)) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add, ← Real.exp_add l l]; ring_nf
    _ ≤ n * Real.exp (-10 * l) := by gcongr
    _ = n / L ^ 10 := by
        rw [hL10, div_eq_mul_inv, ← Real.exp_neg]; ring_nf

/-- **The Taylor split in the form Stage 1 uses** (weaker than `TaylorSplitStep1`): for each
admissible `L, n, β` there is SOME `P : ℕ → ℂ` with `‖P‖_{A(ℤ/2^L)} ≤ exp(C' (ln L)^2)` and
`Σ_{x<n} |e(βY(x)) - P(x)|² ≤ 2nL^{-32}`. Stage 1 never uses the shape of `P`, so any expansion
polynomial will do; e.g. one built from another representative of `Y` on `ℤ/2^L` that agrees with
`s(x) - s(n-x)` on `x ≤ n` (such as `D8RowB2c.Yr`, which does NOT agree with `Yfun` on
`(n, 2^L)`; witness `L = 4, n = 5, u = 7`: `Yfun = 0`, `Yr = 2`). -/
def TaylorSplitAny (K : ℝ) : Prop :=
  ∃ C' : ℝ, ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, D8Coverage.InRange n L →
    ∀ β : ℝ, |β| < K * Real.sqrt (Real.log L / L) →
      ∃ P : ℕ → ℂ, D8Analytic5.W (2 ^ L) P ≤ Real.exp (C' * Real.log L ^ 2) ∧
        ∑ x ∈ range n, ‖Complex.exp (2 * Real.pi * Complex.I * (β * D8RowMidband2.Yfun n L x)) -
          P x‖ ^ 2 ≤ 2 * n * (L : ℝ) ^ (-(32 : ℝ))

theorem taylorSplitAny_of_step1 (K : ℝ) (h : D8RowMidband2.TaylorSplitStep1 K) :
    TaylorSplitAny K := by
  obtain ⟨C', L₀, h⟩ := h
  refine ⟨C', L₀, fun L hL n hn β hβ => ?_⟩
  have h' := h L hL n hn β hβ
  dsimp only at h'
  exact ⟨_, h'⟩

/-- **Remark `pvmb-rem:half-goal-bound` from the Taylor split and display `pvmb-eq:Flo_goal`.**
Paper: D8 Subsection 6.3, proof of Theorem `pvmb-thm:midband` (Theorem 6.25), Stage 1, and Remark
`pvmb-rem:half-goal-bound`. For every real `C₀, C₄`:
`TaylorSplitStep1 (5·10^5)` (Step 1 of the proof of Theorem `thm:wgZ`, `A = 11`) and
`FloGoal C₄` (display `pvmb-eq:Flo_goal`, the conclusion of Stages 2–3) give
`HalfGoalBound C₀ C₄` with constant `3`: `sup_{|β|<η} |S_n(1/2+β)| ≤ 3 n L^{-10}` for every
`n ∈ [2^{L-1}, 2^L)` with `T(n; [L/2, L-(ln L)^6)) < C₀ (ln L)^4` and
`T(n; [0.26L, L/2)) ≥ C₄ (ln L)^13`, `L ≥ L₀`.
Covered: all of Stage 1 (pigeonhole run, `T_top` bound, `ρ`, `a' = a + 3ρ`, `b - a ≥ 3ρ`,
Taylor split, Cauchy–Schwarz for the tail, collar peeling with `|E_{a'}| ≤ 2n 2^{-3ρ}`, the
Wiener-norm bound of `F_hi` (`D8Analytic5.W_Fhi_le`, stronger than printed), submultiplicativity,
Wiener expansion). Not covered: the two hypotheses. -/
theorem halfGoal_of_taylorAny_flo (C₀ C₄ : ℝ) (hT : TaylorSplitAny (5 * 10 ^ 5))
    (hF : D8RowMidband2.FloGoal C₄) : D8RowMidband.HalfGoalBound C₀ C₄ := by
  obtain ⟨C', LT, hT⟩ := hT
  obtain ⟨CF, LF, hF⟩ := hF
  set A := |C₀| + 1 with hA
  set CF' := max CF 1 with hCF'
  set M := 14 * A + |C'| + 18 + |Real.log CF'| with hM
  obtain ⟨L₁, hL₁⟩ := eventually_big M
  refine ⟨3, max (max LT LF) L₁, ?_⟩
  intro L hL n hn h1 h2 β hβ
  have hLT : LT ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLF : LF ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  obtain ⟨hlM, hl14⟩ := hL₁ L (le_trans (le_max_right _ _) hL)
  set l := Real.log L with hl
  have hA1 : 1 ≤ A := by rw [hA]; linarith [abs_nonneg C₀]
  have hC₀A : C₀ ≤ A := by rw [hA]; linarith [le_abs_self C₀]
  have hc0 : 0 ≤ |C'| := abs_nonneg _
  have hlog0 : 0 ≤ |Real.log CF'| := abs_nonneg _
  have hl3 : 3 ≤ l := by rw [hM] at hlM; linarith
  have hl12A : 12 * A ≤ l := by rw [hM] at hlM; linarith
  have hlC : 2 * A + |C'| + 16 ≤ l := by rw [hM] at hlM; linarith
  have hlCF : Real.log CF' ≤ l := by rw [hM] at hlM; linarith [le_abs_self (Real.log CF')]
  have hLpos : (0 : ℝ) < L := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · rw [hl, h0] at hl3; simp at hl3; linarith
    · exact_mod_cast h0
  have hLexp : Real.exp l = L := Real.exp_log hLpos
  have hl0 : 0 ≤ l := by linarith
  have hl6 : 1 ≤ l ^ 6 := one_le_pow₀ (by linarith)
  have hl14' : 8 * (l ^ 6 + 1) ≤ L := by
    have : 16 * l ^ 6 ≤ l ^ 8 * l ^ 6 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc (16 : ℝ) ≤ 3 ^ 8 := by norm_num
        _ ≤ l ^ 8 := pow_le_pow_left₀ (by norm_num) hl3 8
    have e : l ^ 8 * l ^ 6 = l ^ 14 := by ring
    linarith
  -- Stage 1: the run
  have hle : ⌈(L : ℝ) / 2⌉₊ ≤ ⌈(L : ℝ) - l ^ 6⌉₊ := Nat.ceil_mono (by linarith)
  obtain ⟨a, b, ha, hab, hb, hc, hlen⟩ := D8RowMidband2.stage1_run h1 hle
  have haR : (L : ℝ) / 2 ≤ a := (Nat.le_ceil _).trans (by exact_mod_cast ha)
  have hceil1 : ((⌈(L : ℝ) / 2⌉₊ : ℕ) : ℝ) < (L : ℝ) / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hceil2 : (L : ℝ) - l ^ 6 ≤ ((⌈(L : ℝ) - l ^ 6⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hbR : (b : ℝ) < L := by
    have : ((⌈(L : ℝ) - l ^ 6⌉₊ : ℕ) : ℝ) < (L : ℝ) - l ^ 6 + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have : (b : ℝ) ≤ ((⌈(L : ℝ) - l ^ 6⌉₊ : ℕ) : ℝ) := by exact_mod_cast hb
    linarith
  have hbL : b < L := by exact_mod_cast hbR
  -- `ρ`
  set ρ := ⌊(L : ℝ) / l ^ 5⌋₊ with hρ
  have hl5 : 0 < l ^ 5 := by positivity
  have hρle : (ρ : ℝ) * l ^ 5 ≤ L := by
    have := Nat.floor_le (div_nonneg hLpos.le hl5.le : (0 : ℝ) ≤ (L : ℝ) / l ^ 5)
    rw [← hρ] at this
    exact (le_div_iff₀ hl5).1 this
  have hρge : (L : ℝ) ≤ ((ρ : ℝ) + 1) * l ^ 5 := by
    have := Nat.lt_floor_add_one ((L : ℝ) / l ^ 5)
    rw [← hρ] at this
    exact ((div_le_iff₀ hl5).1 this.le)
  have hρ5 : 5 ≤ ρ := by
    rw [hρ]
    apply Nat.le_floor
    rw [le_div_iff₀ hl5]
    have : 5 * l ^ 5 ≤ l ^ 9 * l ^ 5 := by
      apply mul_le_mul_of_nonneg_right _ hl5.le
      calc (5 : ℝ) ≤ 3 ^ 9 := by norm_num
        _ ≤ l ^ 9 := pow_le_pow_left₀ (by norm_num) hl3 9
    have e : l ^ 9 * l ^ 5 = l ^ 14 := by ring
    push_cast; linarith
  -- `b - a ≥ 3ρ`
  have hab3 : a + 3 * ρ ≤ b := by
    have hC0l : 0 < C₀ * l ^ 4 + 1 := by
      have : (0 : ℝ) ≤ (D8Coverage.Tj n L ((L : ℝ) / 2) ((L : ℝ) - Real.log L ^ 6) : ℝ) :=
        Nat.cast_nonneg _
      linarith
    have hstep : (C₀ * l ^ 4 + 1) * (3 * ρ) ≤ (C₀ * l ^ 4 + 1) * ((b : ℝ) - a) := by
      refine le_trans ?_ hlen
      -- `3ρ (C₀ l^4 + 1) ≤ L/2 - l^6 - 1`
      have hl4 : 0 ≤ l ^ 4 := by positivity
      have h1' : 3 * (ρ : ℝ) * (C₀ * l ^ 4) ≤ L / 4 := by
        have : (ρ : ℝ) * l ^ 4 * (12 * A) ≤ (ρ : ℝ) * l ^ 4 * l :=
          mul_le_mul_of_nonneg_left hl12A (by positivity)
        have e : (ρ : ℝ) * l ^ 4 * l = ρ * l ^ 5 := by ring
        have : 3 * (ρ : ℝ) * (C₀ * l ^ 4) ≤ 3 * (ρ : ℝ) * (A * l ^ 4) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hC₀A hl4
        nlinarith
      have h2' : 3 * (ρ : ℝ) ≤ L / 8 := by
        have : (ρ : ℝ) * 32 ≤ ρ * l ^ 5 := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          calc (32 : ℝ) ≤ 3 ^ 5 := by norm_num
            _ ≤ l ^ 5 := pow_le_pow_left₀ (by norm_num) hl3 5
        linarith
      have : (C₀ * l ^ 4 + 1) * (3 * ρ) ≤ L / 2 - l ^ 6 - 1 := by nlinarith
      rw [hl] at this ⊢
      linarith
    have := le_of_mul_le_mul_left hstep hC0l
    have : ((a + 3 * ρ : ℕ) : ℝ) ≤ b := by push_cast; linarith
    exact_mod_cast this
  -- the run digit
  set d := bit n a with hd
  have hd1 : d ≤ 1 := by
    rw [hd]; unfold bit; have := Nat.mod_lt (n / 2 ^ a) (show 0 < 2 by norm_num); omega
  have hrun : ∀ i, a ≤ i → i < b → bit n i = d := fun i h1 h2 => hc i h1 h2
  -- the Taylor split
  obtain ⟨P, hWP, htail⟩ := hT L hLT n hn β hβ
  -- display `pvmb-eq:Flo_goal`
  have ha'1 : (L : ℝ) / 2 + 2 * ⌊(L : ℝ) / Real.log L ^ 5⌋₊ + 4 < ((a + 3 * ρ : ℕ) : ℝ) := by
    rw [← hl, ← hρ]; push_cast
    have : (5 : ℝ) ≤ ρ := by exact_mod_cast hρ5
    linarith
  have hflo := hF L hLF n hn h2 (a + 3 * ρ) ha'1 (by omega)
  have hflo' : ∀ ϑ : ℝ, ‖∑ x ∈ Ico 1 n, (Λ x : ℂ) * D8RowMidband2.Flo n (a + 3 * ρ) x *
      Complex.exp (2 * Real.pi * Complex.I * (ϑ * x))‖ ≤ CF' * n * Real.exp (-4 * l ^ 7) := by
    intro ϑ
    refine (hflo ϑ).trans ?_
    rw [← hl]
    gcongr
    exact le_max_left _ _
  have core := stage1_core β _ _ _ hn hd1 hab3 hbL hrun htail hflo'
  -- the three terms
  have hT1 : (D8Coverage.Tj n L b L : ℝ) ≤ A * l ^ 4 + l ^ 6 + 1 := by
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    have := Ttop_le (n := n) (b := b) (by linarith : (L : ℝ) / 2 ≤ b)
    have hl4 : 0 ≤ l ^ 4 := by positivity
    have : C₀ * l ^ 4 ≤ A * l ^ 4 := mul_le_mul_of_nonneg_right hC₀A hl4
    rw [← hl] at *
    linarith
  have hWF := (W_Fhi_le n L b d hbL).trans (WF_exp_le hLexp hl0 hT1)
  have hWP' : D8Analytic5.W (2 ^ L) _ ≤ Real.exp (|C'| * l ^ 2) :=
    hWP.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hCF'0 : 0 ≤ CF' := le_trans zero_le_one (le_max_right _ _)
  have hCFl : CF' ≤ Real.exp l := by
    have hCFpos : 0 < CF' := lt_of_lt_of_le one_pos (le_max_right _ _)
    rw [← Real.exp_log hCFpos]; exact Real.exp_le_exp.2 hlCF
  have hL10 : (2 : ℝ) ≤ (L : ℝ) ^ 10 := by
    have : (L : ℝ) ≥ 8 := by linarith
    calc (2 : ℝ) ≤ 8 ^ 10 := by norm_num
      _ ≤ (L : ℝ) ^ 10 := pow_le_pow_left₀ (by norm_num) this 10
  have e1 := tail_le hn0 hLpos hL10
  have e2 := main_le (CF := CF') (n := n) hn0 hLexp (by linarith) hA1 hc0 hlC hCFl hCF'0 hWF
    (W_nonneg _ _) hWP' (W_nonneg _ _)
  have e3 := exc_le (ρ := ρ) hn0 hLexp hl3 hA1 hc0 hlC hWF (W_nonneg _ _) hWP' (W_nonneg _ _)
    hρge hl14
  refine core.trans ?_
  have : 3 * (n : ℝ) / (L : ℝ) ^ 10 = n / L ^ 10 + n / L ^ 10 + n / L ^ 10 := by ring
  rw [this]
  linarith

/-- **Remark `pvmb-rem:half-goal-bound` from `TaylorSplitStep1` and display `pvmb-eq:Flo_goal`**
(the order-(1) target of D8-MB3). Paper: D8 Subsection 6.3, proof of Theorem `pvmb-thm:midband`,
Stage 1. See `halfGoal_of_taylorAny_flo`. -/
theorem halfGoal_of_taylor_flo (C₀ C₄ : ℝ) (hT : D8RowMidband2.TaylorSplitStep1 (5 * 10 ^ 5))
    (hF : D8RowMidband2.FloGoal C₄) : D8RowMidband.HalfGoalBound C₀ C₄ :=
  halfGoal_of_taylorAny_flo C₀ C₄ (taylorSplitAny_of_step1 _ hT) hF

/-- **Row 4 of Theorem `pvcc-thm:conjC-all-n` from the Taylor split and display
`pvmb-eq:Flo_goal`**: `D8Coverage.MidBand C₀ C₄` (any real `C₀, C₄`). -/
theorem midBand_of_taylor_flo (C₀ C₄ : ℝ) (hT : TaylorSplitAny (5 * 10 ^ 5))
    (hF : D8RowMidband2.FloGoal C₄) : D8Coverage.MidBand C₀ C₄ :=
  D8RowMidband.midBand_of_halfGoal C₀ C₄ (halfGoal_of_taylorAny_flo C₀ C₄ hT hF)

end DigitSums.D8RowMidband4

#print axioms DigitSums.D8RowMidband4.stage1_core
#print axioms DigitSums.D8RowMidband4.Ttop_le
#print axioms DigitSums.D8RowMidband4.halfGoal_of_taylorAny_flo
#print axioms DigitSums.D8RowMidband4.halfGoal_of_taylor_flo
#print axioms DigitSums.D8RowMidband4.midBand_of_taylor_flo
