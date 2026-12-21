import DigitSums.H4P.SpecD5.N36_Statement

/-!
# N3.6 part 13: one boundary window from `Lit_Dav00_Ch20_psi_GRH`

For naturals `⌊X⌋ ≤ A ≤ B ≤ ⌊4X⌋`: `‖Σ_{A<n≤B} (Λ(n)ψ(n) - δ_ψ)‖² ≤ C₃ X log⁴(2X)`.
-/

open ArithmeticFunction

namespace N36

theorem boundary_window_bound (h20 : Lit_Dav00_Ch20_psi_GRH) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ (X : ℝ), 2 ≤ X → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ X →
      ∀ (ψ : DirichletCharacter ℂ q) (A B : ℕ), ⌊X⌋₊ ≤ A → A ≤ B → B ≤ ⌊4 * X⌋₊ →
        ‖∑ n ∈ Finset.Ioc A B, ((vonMangoldt n : ℂ) * ψ n - (deltaPsi ψ : ℂ))‖ ^ 2 ≤
          C₃ * X * Real.log (2 * X) ^ 4 := by
  obtain ⟨C, hC, hpsi⟩ := h20
  refine ⟨1296 * C ^ 2, by positivity, ?_⟩
  intro X hX q _ hq ψ A B hA hAB hB
  have hL1 : 1 ≤ Real.log (2 * X) := by
    have h4 : (4 : ℝ) ≤ 2 * X := by linarith
    have : Real.log 4 ≤ Real.log (2 * X) := Real.log_le_log (by norm_num) h4
    have h3 : (1 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_two_gt_d9
      push_cast; linarith
    linarith
  set L := Real.log (2 * X) with hL
  have hX0 : 0 < X := by linarith
  -- F N = psiC N - δ N
  have hF : ∀ N : ℕ, ⌊X⌋₊ ≤ N → N ≤ ⌊4 * X⌋₊ →
      ‖psiC ψ (N : ℝ) - (deltaPsi ψ : ℂ) * N‖ ≤ 18 * C * Real.sqrt X * L ^ 2 := by
    intro N hN1 hN2
    have h2 : (2 : ℝ) ≤ N := by
      have : 2 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX)
      exact_mod_cast this.trans hN1
    have hN4 : (N : ℝ) ≤ 4 * X := (Nat.le_floor_iff (by linarith) |>.mp hN2)
    have := hpsi q ψ (N : ℝ) h2
    refine this.trans ?_
    have hs : Real.sqrt (N : ℝ) ≤ 2 * Real.sqrt X := by
      rw [show (2 : ℝ) * Real.sqrt X = Real.sqrt (4 * X) by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hN4
    have hlog : Real.log (2 * q * N) ≤ 3 * L := by
      have h8 : 2 * (q : ℝ) * N ≤ (2 * X) ^ 3 := by
        have h1 : (q : ℝ) * N ≤ X * (4 * X) := mul_le_mul hq hN4 (Nat.cast_nonneg N) hX0.le
        have h2 : X ^ 2 ≤ X ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have h3 : (2 * X) ^ 3 = 8 * X ^ 3 := by ring
        nlinarith [h1, h2, h3]
      have := Real.log_le_log (by
        have : (0 : ℝ) < q := by
          have := NeZero.pos q; exact_mod_cast this
        positivity) h8
      rw [Real.log_pow] at this
      push_cast at this; linarith
    have hlog0 : 0 ≤ Real.log (2 * q * N) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
      nlinarith)
    have hsq : Real.log (2 * q * N) ^ 2 ≤ (3 * L) ^ 2 := pow_le_pow_left₀ hlog0 hlog 2
    calc C * Real.sqrt N * Real.log (2 * q * N) ^ 2 ≤ C * (2 * Real.sqrt X) * (3 * L) ^ 2 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hs hC.le) hsq (by positivity) (by positivity)
      _ = 18 * C * Real.sqrt X * L ^ 2 := by ring
  have hsum : ∑ n ∈ Finset.Ioc A B, ((vonMangoldt n : ℂ) * ψ n - (deltaPsi ψ : ℂ)) =
      (psiC ψ (B : ℝ) - (deltaPsi ψ : ℂ) * B) - (psiC ψ (A : ℝ) - (deltaPsi ψ : ℂ) * A) := by
    rw [Finset.sum_sub_distrib]
    unfold psiC
    rw [Nat.floor_natCast, Nat.floor_natCast]
    have hI : ∀ n : ℕ, Finset.Icc 1 n = Finset.Ioc 0 n := fun n => by ext k; simp; omega
    simp only [hI]
    have := Finset.sum_Ioc_consecutive (fun n => (vonMangoldt n : ℂ) * ψ n) (Nat.zero_le A) hAB
    rw [← this]
    simp [Nat.card_Ioc, Nat.cast_sub hAB]
    ring
  rw [hsum]
  have h1 := hF B (hA.trans hAB) hB
  have h2 := hF A hA (hAB.trans hB)
  have hsq0 : 0 ≤ Real.sqrt X := Real.sqrt_nonneg _
  have hn : ‖(psiC ψ (B : ℝ) - (deltaPsi ψ : ℂ) * B) - (psiC ψ (A : ℝ) - (deltaPsi ψ : ℂ) * A)‖ ≤
      36 * C * Real.sqrt X * L ^ 2 := by
    refine (norm_sub_le _ _).trans ?_
    linarith
  calc _ ≤ (36 * C * Real.sqrt X * L ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ = 1296 * C ^ 2 * (Real.sqrt X) ^ 2 * L ^ 4 := by ring
    _ = 1296 * C ^ 2 * X * L ^ 4 := by rw [Real.sq_sqrt hX0.le]

end N36
