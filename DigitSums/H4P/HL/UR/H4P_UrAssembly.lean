import DigitSums.H4P.HL.E.T12_UrOfDual
import DigitSums.H4P.HL.UR.H4P_UrDualElim
import DigitSums.H4P.HL.UR.H4P_UrU2

/-!
# H4P_UrAssembly — Assembly of Paper 4 Theorem `thm:ur-uniform` (`H4P.SpecHL.ur_uniform`)

Paper: `H4-final-v7.5.tex`, Section 4 (`thm:ur-uniform`, lines 102–111 and 454–459).

This module proves:
1. **Unconditional Abel summation for monotone weights (`norm_sum_mul_antitone_le`)**:
   for any nonneg antitone real weight `w` on `[a, a')` and any `u : ℕ → ℂ` whose partial sums
   `∑_{n ∈ [a, b)} u n` are bounded by `B`, we have `‖∑_{n ∈ [a, a')} w n * u n‖ ≤ w a * B`.
2. **Unconditional prime-power count (`card_nonprime_vonMangoldt_le`)**:
   the number of non-prime integers `n ∈ [N, 2N)` with `Λ(n) ≠ 0` is at most
   `(Nat.sqrt (2N) + 1) * (Nat.log 2 (2N) + 1)`.
3. **Unconditional `1_P` from `Λ` reduction (`dualCorr_prime_of_vonMangoldt`)**:
   a power-saving dual-function correlation bound `≤ C N^{1 - c'}` for `f₀ = Λ` implies the same
   bound (with saving `min c' (1/4)`) for the prime indicator `f₀ = 1_P`, with zero `sorry`.
4. **Full `H4P.SpecHL.ur_uniform` (`ur_uniform_of_coreDualCorr`)**:
   CONDITIONAL on the single named analytic input structure `CoreDualCorrInput` (the dual-function
   correlation bound for the four core weights `{1, Λ, μ, λ}` from Section 4 of Paper 4), proves
   the exact frozen specification `type_of% @H4P.SpecHL.ur_uniform`.
-/

open Finset BigOperators Polynomial

namespace H4P.HL.UR

open H4P.SpecHL H4P.HL2a H4P.HL.E.T12

/-! ### Unconditional Abel summation for nonneg antitone weights -/

/-- Partial-sum bound for a nonneg antitone weight `w` on `Ico a b` (`a < b`):
if `‖∑_{n ∈ Ico a k} u n‖ ≤ B` for all `k ∈ Icc a b`, then
`‖∑_{n ∈ Ico a b} (w n : ℂ) * u n‖ ≤ w a * B`. -/
theorem norm_sum_mul_antitone_le (a b : ℕ) (hlt : a < b) (w : ℕ → ℝ)
    (hw_nn : ∀ n, a ≤ n → n < b → 0 ≤ w n)
    (hw_anti : ∀ n, a ≤ n → n + 1 < b → w (n + 1) ≤ w n)
    (u : ℕ → ℂ) (B : ℝ) (_hB : 0 ≤ B)
    (hpart : ∀ k, a ≤ k → k ≤ b → ‖∑ n ∈ Ico a k, u n‖ ≤ B) :
    ‖∑ n ∈ Ico a b, (w n : ℂ) * u n‖ ≤ w a * B := by
  have hab : a ≤ b := le_of_lt hlt
  have hab_sub : a ≤ b - 1 := by omega
  let S : ℕ → ℂ := fun k => ∑ n ∈ Ico a k, u n
  have hdiff : ∀ n, a ≤ n → u n = S (n + 1) - S n := by
    intro n hn
    show u n = (∑ k ∈ Ico a (n + 1), u k) - ∑ k ∈ Ico a n, u k
    rw [Finset.sum_Ico_succ_top hn]
    ring
  have hparts_aux : ∀ m : ℕ, a ≤ m →
      ∑ n ∈ Ico a (m + 1), (w n : ℂ) * u n =
        (w m : ℂ) * S (m + 1) +
          ∑ n ∈ Ico a m, ((w n - w (n + 1) : ℝ) : ℂ) * S (n + 1) := by
    intro m
    induction m with
    | zero =>
      intro ha0
      have : a = 0 := by omega
      subst this; simp [S]
    | succ k ih =>
      intro hak1
      rcases eq_or_lt_of_le hak1 with rfl | hlt'
      · simp [S]
      · have hak : a ≤ k := by omega
        rw [Finset.sum_Ico_succ_top (by omega : a ≤ k + 1), ih hak,
          Finset.sum_Ico_succ_top hak, hdiff (k + 1) (by omega)]
        push_cast
        ring
  have hparts : ∑ n ∈ Ico a b, (w n : ℂ) * u n =
      (w (b - 1) : ℂ) * S b +
        ∑ n ∈ Ico a (b - 1), ((w n - w (n + 1) : ℝ) : ℂ) * S (n + 1) := by
    have h := hparts_aux (b - 1) hab_sub
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ b)] at h
  rw [hparts]
  have hnorm : ‖(w (b - 1) : ℂ) * S b +
      ∑ n ∈ Ico a (b - 1), ((w n - w (n + 1) : ℝ) : ℂ) * S (n + 1)‖ ≤
      w (b - 1) * B + ∑ n ∈ Ico a (b - 1), (w n - w (n + 1)) * B := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn (b - 1) hab_sub (by omega))]
      exact mul_le_mul_of_nonneg_left (hpart b hab le_rfl) (hw_nn (b - 1) hab_sub (by omega))
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
      simp only [mem_Ico] at hn
      have hd_nn : 0 ≤ w n - w (n + 1) := sub_nonneg.2 (hw_anti n hn.1 (by omega))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd_nn]
      exact mul_le_mul_of_nonneg_left (hpart (n + 1) (by omega) (by omega)) hd_nn
  have htele_aux : ∀ m : ℕ, a ≤ m →
      w m + ∑ n ∈ Ico a m, (w n - w (n + 1)) = w a := by
    intro m
    induction m with
    | zero =>
      intro ha0
      have ha0' : a = 0 := by omega
      rw [ha0']
      simp
    | succ k ih =>
      intro hak1
      rcases eq_or_lt_of_le hak1 with rfl | hlt'
      · simp
      · have hak : a ≤ k := by omega
        rw [Finset.sum_Ico_succ_top hak]
        linarith [ih hak]
  have htele : w (b - 1) + ∑ n ∈ Ico a (b - 1), (w n - w (n + 1)) = w a :=
    htele_aux (b - 1) hab_sub
  calc ‖(w (b - 1) : ℂ) * S b +
        ∑ n ∈ Ico a (b - 1), ((w n - w (n + 1) : ℝ) : ℂ) * S (n + 1)‖
      ≤ w (b - 1) * B + ∑ n ∈ Ico a (b - 1), (w n - w (n + 1)) * B := hnorm
    _ = (w (b - 1) + ∑ n ∈ Ico a (b - 1), (w n - w (n + 1))) * B := by
        rw [← Finset.sum_mul, add_mul]
    _ = w a * B := by rw [htele]

/-! ### Unconditional prime-power count in `[N, 2N)` -/

/-- Every non-prime integer `n < 2N` with `Λ(n) ≠ 0` is `p^k` with `p ≤ √(2N)` and
`k ≤ log₂(2N)`. Hence the number of such `n` in `Ico a a' ⊆ [N, 2N)` is at most
`(Nat.sqrt (2N) + 1) * (Nat.log 2 (2N) + 1)`. -/
theorem card_nonprime_vonMangoldt_le (N a a' : ℕ) (ha' : a' ≤ 2 * N) :
    ((Ico a a').filter (fun n => ¬ n.Prime ∧ vM n ≠ 0)).card ≤
      (Nat.sqrt (2 * N) + 1) * (Nat.log 2 (2 * N) + 1) := by
  let S : Finset ℕ := (range (Nat.sqrt (2 * N) + 1) ×ˢ range (Nat.log 2 (2 * N) + 1)).image
    (fun pk => pk.1 ^ pk.2)
  have hsub : (Ico a a').filter (fun n => ¬ n.Prime ∧ vM n ≠ 0) ⊆ S := by
    intro n hn
    simp only [mem_filter, mem_Ico] at hn
    rcases hn with ⟨⟨_, hna'⟩, hnotp, hvM⟩
    have hpp : IsPrimePow n := by
      by_contra h
      apply hvM
      unfold vM
      exact ArithmeticFunction.vonMangoldt_eq_zero_iff.2 h
    rcases hpp with ⟨p, k, hp, hkpos, hpk⟩
    have hp_nat : Nat.Prime p := Nat.prime_iff.2 hp
    have hk2 : 2 ≤ k := by
      by_contra hklt
      have hk1 : k = 1 := by omega
      subst hk1
      rw [pow_one] at hpk
      exact hnotp (hpk ▸ hp_nat)
    have hp2 : p * p ≤ 2 * N := by
      have h1 : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp_nat.pos hk2
      have h2 : p ^ k < 2 * N := by omega
      nlinarith [sq p]
    have hp_le : p ≤ Nat.sqrt (2 * N) := Nat.le_sqrt.2 hp2
    have hk_le : k ≤ Nat.log 2 (2 * N) := by
      have h2k : 2 ^ k ≤ 2 * N := by
        have h1 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp_nat.two_le k
        omega
      exact Nat.le_log_of_pow_le (by norm_num) h2k
    simp only [S, mem_image, mem_product, mem_range]
    exact ⟨(p, k), ⟨by omega, by omega⟩, hpk⟩
  calc ((Ico a a').filter (fun n => ¬ n.Prime ∧ vM n ≠ 0)).card
      ≤ S.card := Finset.card_le_card hsub
    _ ≤ (range (Nat.sqrt (2 * N) + 1) ×ˢ range (Nat.log 2 (2 * N) + 1)).card :=
        Finset.card_image_le
    _ = (Nat.sqrt (2 * N) + 1) * (Nat.log 2 (2 * N) + 1) := by
        rw [Finset.card_product, Finset.card_range, Finset.card_range]

/-! ### Unconditional reduction of `f₀ = 1_P` from `f₀ = Λ` -/

/-- **Unconditional `1_P` from `Λ` reduction (`dualCorr_prime_of_vonMangoldt`).**
If `f₀ = Λ` satisfies the dual-function correlation bound `≤ C N^{1 - c'}` (for all `N ≥ 1`,
`[a, a') ⊆ [N, 2N)`, `deg R ≤ D₀`, `M ≥ 4N`, `1`-bounded `g`), then `f₀ = 1_P` satisfies the
same bound with saving `min c' (1 / 4)` and explicit constant. -/
theorem dualCorr_prime_of_vonMangoldt (b : ℕ) (P : ℤ[X]) (γ : ℝ) (D₀ r : ℕ) (c' : ℝ)
    (hc' : 0 < c') (C : ℝ)
    (hΛ : ∀ N : ℕ, 1 ≤ N → ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
      ∀ R : ℝ[X], R.natDegree ≤ D₀ →
      ∀ (M : ℕ) [NeZero M], 4 * N ≤ M →
        ∀ g : ZMod M → ℂ, (∀ x, ‖g x‖ ≤ 1) →
          ‖∑ n ∈ Ico a a', Fur (fun n => ArithmeticFunction.vonMangoldt n) b P γ R a a' n *
            dualFn r M g (n : ZMod M)‖ ≤ C * (N : ℝ) ^ (1 - c')) :
    ∃ C_P : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
      ∀ R : ℝ[X], R.natDegree ≤ D₀ →
      ∀ (M : ℕ) [NeZero M], 4 * N ≤ M →
        ∀ g : ZMod M → ℂ, (∀ x, ‖g x‖ ≤ 1) →
          ‖∑ n ∈ Ico a a', Fur (fun n => if n.Prime then 1 else 0) b P γ R a a' n *
            dualFn r M g (n : ZMod M)‖ ≤ C_P * (N : ℝ) ^ (1 - min c' (1 / 4)) := by
  let δ : ℝ := min c' (1 / 4)
  have hδ_pos : 0 < δ := lt_min hc' (by norm_num)
  have hδ_le_c' : δ ≤ c' := min_le_left _ _
  have hδ_le_q : δ ≤ 1 / 4 := min_le_right _ _
  -- Explicit constant absorbing `N = 1`, Abel summation (`1 / log 2 ≤ 2`), and prime powers (`≤ 54 N^(3/4)`)
  let C_P : ℝ := max (2 * max C 0 + 54) 4
  refine ⟨C_P, ?_⟩
  intro N hN a a' ha ha' R hR M _ hM g hg
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  -- Helper: `‖e(t) * dualFn r M g (n : ZMod M)‖ ≤ 1`
  let ψ : ℕ → ℂ := fun n =>
    e (γ * (sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ)) * dualFn r M g (n : ZMod M)
  have hψ_le : ∀ n, ‖ψ n‖ ≤ 1 := by
    intro n
    rw [norm_mul]
    have he1 : ‖e (γ * (sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖ = 1 := by
      unfold e
      have harg : 2 * ↑Real.pi * Complex.I *
          ((γ * (sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ) : ℝ) : ℂ) =
          (((2 * Real.pi * (γ * (sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))) : ℝ) : ℂ) *
            Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hd1 : ‖dualFn r M g (n : ZMod M)‖ ≤ 1 := by
      unfold dualFn
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
      have hcard : (Fintype.card (Fin r → ZMod M) : ℝ) = (M : ℝ) ^ r := by simp [ZMod.card]
      calc ((M : ℝ) ^ r)⁻¹ *
            ‖∑ h : Fin r → ZMod M,
              ∏ ω ∈ Finset.univ.filter (fun ω : Fin r → Bool => ω ≠ fun _ => false),
                conjPow (cubeWeight ω) (g ((n : ZMod M) + dotZ ω h))‖
          ≤ ((M : ℝ) ^ r)⁻¹ * ∑ h : Fin r → ZMod M,
              ‖∏ ω ∈ Finset.univ.filter (fun ω : Fin r → Bool => ω ≠ fun _ => false),
                conjPow (cubeWeight ω) (g ((n : ZMod M) + dotZ ω h))‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ ((M : ℝ) ^ r)⁻¹ * ∑ _h : Fin r → ZMod M, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ =>
              prod_norm_le_one _ _ fun ω _ => by rw [norm_conjPow]; exact hg _) (by positivity)
        _ = ((M : ℝ) ^ r)⁻¹ * (M : ℝ) ^ r := by simp
        _ = 1 := inv_mul_cancel₀ (pow_ne_zero r hM0)
    rw [he1, one_mul]; exact hd1
  -- Case split: `N = 1` (at most 1 term) vs `2 ≤ N` (Abel summation + prime powers)
  by_cases hN2 : N = 1
  · subst hN2
    have hcard : (Ico a a').card ≤ 1 := by rw [Nat.card_Ico]; omega
    have hnorm : ‖∑ n ∈ Ico a a', Fur (fun n => if n.Prime then 1 else 0) b P γ R a a' n *
        dualFn r M g (n : ZMod M)‖ ≤ 1 := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ n ∈ Ico a a',
          ‖Fur (fun n => if n.Prime then 1 else 0) b P γ R a a' n * dualFn r M g (n : ZMod M)‖ ≤ 1 := by
        intro n hn
        unfold Fur
        simp only [hn, ↓reduceIte]
        rw [mul_assoc]
        by_cases hp : n.Prime
        · simp only [hp, ↓reduceIte, Complex.ofReal_one, one_mul]
          exact hψ_le n
        · simp [hp]
      calc ∑ n ∈ Ico a a',
            ‖Fur (fun n => if n.Prime then 1 else 0) b P γ R a a' n * dualFn r M g (n : ZMod M)‖
          ≤ ∑ _n ∈ Ico a a', (1 : ℝ) := Finset.sum_le_sum hterm
        _ = ((Ico a a').card : ℝ) := by simp
        _ ≤ 1 := by exact_mod_cast hcard
    have hCP1 : (1 : ℝ) ≤ C_P := by
      have : (4 : ℝ) ≤ C_P := le_max_right _ _
      linarith
    simpa using hnorm.trans hCP1
  · have hNge2 : 2 ≤ N := by omega
    by_cases hab : a' ≤ a
    · have hemp : Ico a a' = ∅ := Finset.Ico_eq_empty_of_le hab
      rw [hemp, Finset.sum_empty, norm_zero]
      have hCP0 : 0 ≤ C_P := le_trans (by norm_num) (le_max_right _ _)
      exact mul_nonneg hCP0 (Real.rpow_nonneg hN0.le _)
    · have hlt : a < a' := by omega
      -- Rewrite the prime sum as `∑_{Ico a a'} (log n)⁻¹ Λ(n) ψ(n) - ∑_{nonprime prime powers}`
      have hsplit_eq : (∑ n ∈ Ico a a',
          Fur (fun n => if n.Prime then 1 else 0) b P γ R a a' n * dualFn r M g (n : ZMod M)) =
          (∑ n ∈ Ico a a', (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) * ((vM n : ℂ) * ψ n)) -
          ∑ n ∈ (Ico a a').filter (fun n => ¬ n.Prime ∧ vM n ≠ 0),
            ((((Real.log (n : ℝ))⁻¹ * vM n) : ℝ) : ℂ) * ψ n := by
        have h1 : ∀ n ∈ Ico a a',
            Fur (fun n => if n.Prime then 1 else 0) b P γ R a a' n * dualFn r M g (n : ZMod M) =
            (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) * ((vM n : ℂ) * ψ n) -
            (if ¬ n.Prime ∧ vM n ≠ 0 then ((((Real.log (n : ℝ))⁻¹ * vM n) : ℝ) : ℂ) * ψ n else 0) := by
          intro n hn
          have hn2 : 2 ≤ n := by simp only [mem_Ico] at hn; omega
          have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
          unfold Fur
          simp only [hn, ↓reduceIte]
          by_cases hp : n.Prime
          · have hv : vM n = Real.log (n : ℝ) := by
              unfold vM; exact ArithmeticFunction.vonMangoldt_apply_prime hp
            simp only [hp, not_true_eq_false, false_and, ↓reduceIte, sub_zero]
            rw [hv]
            have hinv : (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ) = 1 := by
              rw [← Complex.ofReal_mul, inv_mul_cancel₀ hlog_pos.ne', Complex.ofReal_one]
            calc ((1 : ℝ) : ℂ) * e (γ * (sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ)) *
                  dualFn r M g (n : ZMod M)
                = 1 * ψ n := by simp [ψ]
              _ = ((((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ)) * ψ n := by rw [hinv]
              _ = (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) * ((Real.log (n : ℝ) : ℂ) * ψ n) := by ring
          · by_cases hv0 : vM n = 0
            · simp only [hp, hv0, not_false_eq_true, ne_eq, not_true_eq_false, and_false,
                ↓reduceIte, Complex.ofReal_zero, zero_mul, mul_zero, sub_self]
            · simp only [hp, hv0, not_false_eq_true, ne_eq, and_self, ↓reduceIte,
                Complex.ofReal_zero, zero_mul, Complex.ofReal_mul]
              ring
        rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_filter]
      rw [hsplit_eq]
      -- Bound (A): Abel summation on `∑ (log n)⁻¹ (vM n * ψ n)`
      have hAbel : ‖∑ n ∈ Ico a a', (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) * ((vM n : ℂ) * ψ n)‖ ≤
          (Real.log (a : ℝ))⁻¹ * (max C 0 * (N : ℝ) ^ (1 - c')) := by
        refine norm_sum_mul_antitone_le a a' hlt (fun n => (Real.log (n : ℝ))⁻¹) ?_ ?_
          (fun n => (vM n : ℂ) * ψ n) (max C 0 * (N : ℝ) ^ (1 - c'))
          (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hN0.le _)) ?_
        · intro n hn _
          exact inv_nonneg.2 (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
        · intro n hn _
          have hpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
          have hle_log : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast (by omega : n ≤ n + 1))
          exact inv_anti₀ hpos hle_log
        · intro k hak hka'
          have hpart_eq : (∑ n ∈ Ico a k, (vM n : ℂ) * ψ n) =
              ∑ n ∈ Ico a k, Fur (fun n => ArithmeticFunction.vonMangoldt n) b P γ R a k n *
                dualFn r M g (n : ZMod M) := by
            refine Finset.sum_congr rfl fun n hn => ?_
            unfold Fur vM
            simp only [hn, ↓reduceIte, ψ, mul_assoc]
          rw [hpart_eq]
          exact (hΛ N hN a k ha (by omega) R hR M hM g hg).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hN0.le _))
      have hlog_a_inv : (Real.log (a : ℝ))⁻¹ ≤ 2 := by
        have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast (by omega : 2 ≤ a)
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have := Real.log_two_gt_d9; linarith
        have hloga : (1 / 2 : ℝ) ≤ Real.log (a : ℝ) :=
          hlog2.trans (Real.log_le_log (by norm_num) ha2)
        have hpos : (0 : ℝ) < 1 / 2 := by norm_num
        calc (Real.log (a : ℝ))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ hpos hloga
          _ = 2 := by norm_num
      have hA_bound : ‖∑ n ∈ Ico a a', (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) * ((vM n : ℂ) * ψ n)‖ ≤
          2 * max C 0 * (N : ℝ) ^ (1 - δ) := by
        have hpow_le : (N : ℝ) ^ (1 - c') ≤ (N : ℝ) ^ (1 - δ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        calc ‖∑ n ∈ Ico a a', (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) * ((vM n : ℂ) * ψ n)‖
            ≤ (Real.log (a : ℝ))⁻¹ * (max C 0 * (N : ℝ) ^ (1 - c')) := hAbel
          _ ≤ 2 * (max C 0 * (N : ℝ) ^ (1 - c')) :=
              mul_le_mul_of_nonneg_right hlog_a_inv
                (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hN0.le _))
          _ ≤ 2 * (max C 0 * (N : ℝ) ^ (1 - δ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hpow_le (le_max_right _ _)) (by norm_num)
          _ = 2 * max C 0 * (N : ℝ) ^ (1 - δ) := by ring
      -- Bound (B): prime-power sum `≤ (√(2N) + 1)(log₂(2N) + 1) ≤ 54 * N^(3/4)`
      have hB_bound : ‖∑ n ∈ (Ico a a').filter (fun n => ¬ n.Prime ∧ vM n ≠ 0),
          ((((Real.log (n : ℝ))⁻¹ * vM n) : ℝ) : ℂ) * ψ n‖ ≤ 54 * (N : ℝ) ^ (1 - δ) := by
        have hterm1 : ∀ n ∈ (Ico a a').filter (fun n => ¬ n.Prime ∧ vM n ≠ 0),
            ‖((((Real.log (n : ℝ))⁻¹ * vM n) : ℝ) : ℂ) * ψ n‖ ≤ 1 := by
          intro n hn
          simp only [mem_filter, mem_Ico] at hn
          have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
          have hv_nn : 0 ≤ vM n := ArithmeticFunction.vonMangoldt_nonneg
          have hv_le : vM n ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log
          have hfac : 0 ≤ (Real.log (n : ℝ))⁻¹ * vM n := mul_nonneg (inv_nonneg.2 hlog_pos.le) hv_nn
          have hfac1 : (Real.log (n : ℝ))⁻¹ * vM n ≤ 1 := by
            rw [inv_mul_le_iff₀ hlog_pos, mul_one]; exact hv_le
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hfac]
          calc ((Real.log (n : ℝ))⁻¹ * vM n) * ‖ψ n‖
              ≤ 1 * 1 := mul_le_mul hfac1 (hψ_le n) (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        have hcard_le : (((Ico a a').filter (fun n => ¬ n.Prime ∧ vM n ≠ 0)).card : ℝ) ≤
            ((Nat.sqrt (2 * N) + 1 : ℕ) : ℝ) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) := by
          exact_mod_cast card_nonprime_vonMangoldt_le N a a' ha'
        have hsqrt_le : ((Nat.sqrt (2 * N) + 1 : ℕ) : ℝ) ≤ 3 * (N : ℝ) ^ (1 / 2 : ℝ) := by
          push_cast
          have h1 : (Nat.sqrt (2 * N) : ℝ) ^ 2 ≤ 2 * (N : ℝ) := by
            have := Nat.sqrt_le (2 * N)
            rw [sq]
            exact_mod_cast this
          have h2 : (Nat.sqrt (2 * N) : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) :=
            Real.le_sqrt_of_sq_le h1
          have h3 : Real.sqrt (2 * (N : ℝ)) = Real.sqrt 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (N : ℝ)]
          have h4 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
          have h5 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
          have h6 : Real.sqrt 2 * (N : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg hN0.le _)
          linarith
        have hlog2_le : ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ≤ 18 * (N : ℝ) ^ (1 / 4 : ℝ) := by
          push_cast
          have hpow : (2 : ℝ) ^ (Nat.log 2 (2 * N)) ≤ (2 * N : ℝ) := by
            have := Nat.pow_log_le_self 2 (show 2 * N ≠ 0 by omega)
            exact_mod_cast this
          have hlog_pow : (Nat.log 2 (2 * N) : ℝ) * Real.log 2 ≤ Real.log (2 * (N : ℝ)) := by
            have h := Real.log_le_log (by positivity) hpow
            rwa [Real.log_pow] at h
          have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
            have := Real.log_two_gt_d9; linarith
          have hnatlog_le : (Nat.log 2 (2 * N) : ℝ) ≤ 2 * Real.log (2 * (N : ℝ)) := by
            have : (Nat.log 2 (2 * N) : ℝ) * (1 / 2 : ℝ) ≤ (Nat.log 2 (2 * N) : ℝ) * Real.log 2 :=
              mul_le_mul_of_nonneg_left hlog2_ge (Nat.cast_nonneg _)
            linarith
          have hlog_rpow : Real.log (2 * (N : ℝ)) ≤ (2 * (N : ℝ)) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) :=
            Real.log_le_rpow_div (by positivity) (by norm_num)
          have h2q : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
            calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
          have h2Nq : (2 * (N : ℝ)) ^ (1 / 4 : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 4 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) hN0.le]
            exact mul_le_mul_of_nonneg_right h2q (Real.rpow_nonneg hN0.le _)
          have h1q : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
          linarith
        have h34 : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add hN0]; norm_num
        have h34_le : (N : ℝ) ^ (3 / 4 : ℝ) ≤ (N : ℝ) ^ (1 - δ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        calc ‖∑ n ∈ (Ico a a').filter (fun n => ¬ n.Prime ∧ vM n ≠ 0),
              ((((Real.log (n : ℝ))⁻¹ * vM n) : ℝ) : ℂ) * ψ n‖
            ≤ ∑ n ∈ (Ico a a').filter (fun n => ¬ n.Prime ∧ vM n ≠ 0),
                ‖((((Real.log (n : ℝ))⁻¹ * vM n) : ℝ) : ℂ) * ψ n‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ (Ico a a').filter (fun n => ¬ n.Prime ∧ vM n ≠ 0), (1 : ℝ) :=
                Finset.sum_le_sum hterm1
          _ = (((Ico a a').filter (fun n => ¬ n.Prime ∧ vM n ≠ 0)).card : ℝ) := by simp
          _ ≤ ((Nat.sqrt (2 * N) + 1 : ℕ) : ℝ) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) := hcard_le
          _ ≤ (3 * (N : ℝ) ^ (1 / 2 : ℝ)) * (18 * (N : ℝ) ^ (1 / 4 : ℝ)) :=
                mul_le_mul hsqrt_le hlog2_le (Nat.cast_nonneg _) (by positivity)
          _ = 54 * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := by ring
          _ = 54 * (N : ℝ) ^ (3 / 4 : ℝ) := by rw [h34]
          _ ≤ 54 * (N : ℝ) ^ (1 - δ) := mul_le_mul_of_nonneg_left h34_le (by norm_num)
      calc ‖(∑ n ∈ Ico a a', (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) * ((vM n : ℂ) * ψ n)) -
            ∑ n ∈ (Ico a a').filter (fun n => ¬ n.Prime ∧ vM n ≠ 0),
              ((((Real.log (n : ℝ))⁻¹ * vM n) : ℝ) : ℂ) * ψ n‖
          ≤ ‖∑ n ∈ Ico a a', (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) * ((vM n : ℂ) * ψ n)‖ +
            ‖∑ n ∈ (Ico a a').filter (fun n => ¬ n.Prime ∧ vM n ≠ 0),
              ((((Real.log (n : ℝ))⁻¹ * vM n) : ℝ) : ℂ) * ψ n‖ := norm_sub_le _ _
        _ ≤ 2 * max C 0 * (N : ℝ) ^ (1 - δ) + 54 * (N : ℝ) ^ (1 - δ) :=
            add_le_add hA_bound hB_bound
        _ = (2 * max C 0 + 54) * (N : ℝ) ^ (1 - δ) := by ring
        _ ≤ C_P * (N : ℝ) ^ (1 - δ) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hN0.le _)

/-! ### Isolated analytic core and full assembly of `H4P.SpecHL.ur_uniform` -/

/-- **Isolated analytic input (`CoreDualCorrInput`)** for Paper 4 Theorem `thm:ur-uniform`
(`H4-final-v7.5.tex`, Section 4, lines 425–459):
the dual-function correlation bound `‖∑_{n∈I} F(n) D_r(g)(n)‖ ≤ C N^{1 - c'}` for the four
core weights `{1, Λ, μ, λ}` (obtained in Paper 4 via `lem:dual-insert`—proved unconditionally in
`H4P_UrDualElim.lean`—combined with `prop:box` and the Vaughan/Heath-Brown Type I/II decomposition).
The fifth weight `f₀ = 1_P` is NOT assumed here; it is deduced unconditionally from `f₀ = Λ` by
`dualCorr_prime_of_vonMangoldt`. -/
structure CoreDualCorrInput : Prop where
  core_dual_corr :
    ∀ b : ℕ, 2 ≤ b → ∀ d : ℕ, 1 ≤ d → ∀ γ : ℝ, (∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) →
    ∀ D₀ r : ℕ, 2 ≤ r → ∃ c' : ℝ, 0 < c' ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
      ∀ f₀ : ℕ → ℝ,
        (f₀ = (fun _ => 1) ∨
         f₀ = (fun n => ArithmeticFunction.vonMangoldt n) ∨
         f₀ = (fun n => (ArithmeticFunction.moebius n : ℝ)) ∨
         f₀ = (fun n => (ArithmeticFunction.liouville n : ℝ))) →
        ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
          ∀ R : ℝ[X], R.natDegree ≤ D₀ →
          ∀ (M : ℕ) [NeZero M], 4 * N ≤ M →
            ∀ g : ZMod M → ℂ, (∀ x, ‖g x‖ ≤ 1) →
              ‖∑ n ∈ Ico a a', Fur f₀ b P γ R a a' n * dualFn r M g (n : ZMod M)‖
                ≤ C * (N : ℝ) ^ (1 - c')

/-- **Theorem `thm:ur-uniform` (`H4P.SpecHL.ur_uniform`, exact frozen type).**
CONDITIONAL on `CoreDualCorrInput` (4 core weights `{1, Λ, μ, λ}`); deduces `f₀ = 1_P`
unconditionally via `dualCorr_prime_of_vonMangoldt` and derives the Gowers `U^r` bound from
clause (ii) via `T12.ur_uniform_of_dualCorr`. -/
theorem ur_uniform_of_coreDualCorr (hCore : CoreDualCorrInput) :
    type_of% @H4P.SpecHL.ur_uniform := by
  refine ur_uniform_of_dualCorr ?_
  intro b hb d hd γ hγ D₀ r hr
  obtain ⟨c', hc', hC⟩ := hCore.core_dual_corr b hb d hd γ hγ D₀ r hr
  refine ⟨min c' (1 / 4), lt_min hc' (by norm_num), ?_⟩
  intro P hPd hPl f₀ hf₀
  rcases hf₀ with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨C, h⟩ := hC P hPd hPl _ (Or.inl rfl)
    refine ⟨max C 0, fun N hN a a' ha ha' R hR M _ hM g hg => ?_⟩
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    exact (h N hN a a' ha ha' R hR M hM g hg).trans
      (mul_le_mul (le_max_left _ _)
        (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [min_le_left c' (1 / 4 : ℝ)]))
        (Real.rpow_nonneg (by positivity) _) (le_max_right _ _))
  · obtain ⟨C, h⟩ := hC P hPd hPl _ (Or.inr (Or.inl rfl))
    refine ⟨max C 0, fun N hN a a' ha ha' R hR M _ hM g hg => ?_⟩
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    exact (h N hN a a' ha ha' R hR M hM g hg).trans
      (mul_le_mul (le_max_left _ _)
        (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [min_le_left c' (1 / 4 : ℝ)]))
        (Real.rpow_nonneg (by positivity) _) (le_max_right _ _))
  · obtain ⟨C, hΛ⟩ := hC P hPd hPl _ (Or.inr (Or.inl rfl))
    exact dualCorr_prime_of_vonMangoldt b P γ D₀ r c' hc' C hΛ
  · obtain ⟨C, h⟩ := hC P hPd hPl _ (Or.inr (Or.inr (Or.inl rfl)))
    refine ⟨max C 0, fun N hN a a' ha ha' R hR M _ hM g hg => ?_⟩
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    exact (h N hN a a' ha ha' R hR M hM g hg).trans
      (mul_le_mul (le_max_left _ _)
        (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [min_le_left c' (1 / 4 : ℝ)]))
        (Real.rpow_nonneg (by positivity) _) (le_max_right _ _))
  · obtain ⟨C, h⟩ := hC P hPd hPl _ (Or.inr (Or.inr (Or.inr rfl)))
    refine ⟨max C 0, fun N hN a a' ha ha' R hR M _ hM g hg => ?_⟩
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    exact (h N hN a a' ha ha' R hR M hM g hg).trans
      (mul_le_mul (le_max_left _ _)
        (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [min_le_left c' (1 / 4 : ℝ)]))
        (Real.rpow_nonneg (by positivity) _) (le_max_right _ _))

end H4P.HL.UR

#print axioms H4P.HL.UR.norm_sum_mul_antitone_le
#print axioms H4P.HL.UR.card_nonprime_vonMangoldt_le
#print axioms H4P.HL.UR.dualCorr_prime_of_vonMangoldt
#print axioms H4P.HL.UR.ur_uniform_of_coreDualCorr
