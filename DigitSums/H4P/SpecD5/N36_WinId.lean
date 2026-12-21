import DigitSums.H4P.SpecD5.N36_Statement

/-!
# N3.6 part 11: the window sum equals the differenced partial sum (interior windows)
-/

open ArithmeticFunction

namespace N36

theorem window_identity {q : ℕ} (ψ : DirichletCharacter ℂ q) (X : ℝ) (hX : 0 < X) (U m : ℕ)
    (hm : ⌈X⌉₊ ≤ m) (hmU : m + U + 1 ≤ ⌊4 * X⌋₊) (y : ℝ)
    (hy : y ∈ Set.Icc ((m : ℝ) + 1 / 4) ((m : ℝ) + 3 / 4)) :
    Wwin ψ X U (m : ℤ) = psiC ψ (y + U) - psiC ψ y - (deltaPsi ψ : ℂ) * U := by
  classical
  have hXm : X ≤ (m : ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast hm)
  have hfl1 : ⌊y⌋₊ = m := by
    rw [Nat.floor_eq_iff (by linarith [hy.1, (Nat.cast_nonneg m : (0:ℝ) ≤ m)])]
    constructor <;> linarith [hy.1, hy.2]
  have hfl2 : ⌊y + U⌋₊ = m + U := by
    rw [Nat.floor_eq_iff (by linarith [hy.1, (Nat.cast_nonneg m : (0:ℝ) ≤ m), (Nat.cast_nonneg U : (0:ℝ) ≤ U)])]
    push_cast
    constructor <;> linarith [hy.1, hy.2]
  have hfilt : (Finset.range (⌊4 * X⌋₊ + 1)).filter
      (fun n : ℕ => (m : ℤ) < (n : ℤ) ∧ (n : ℤ) ≤ (m : ℤ) + U) = Finset.Ioc m (m + U) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    omega
  have hz : ∀ n ∈ Finset.Ioc m (m + U), zseq ψ X n = (vonMangoldt n : ℂ) * ψ n - (deltaPsi ψ : ℂ) := by
    intro n hn
    have hn' := Finset.mem_Ioc.mp hn
    have h1 : X < (n : ℝ) := lt_of_le_of_lt hXm (by exact_mod_cast hn'.1)
    have h2 : (n : ℝ) ≤ 4 * X := by
      have : n ≤ ⌊4 * X⌋₊ := by omega
      exact (Nat.le_floor_iff (by linarith) |>.mp this)
    unfold zseq
    rw [if_pos ⟨h1, h2⟩]
  unfold Wwin
  rw [hfilt, Finset.sum_congr rfl hz, Finset.sum_sub_distrib]
  unfold psiC
  rw [hfl1, hfl2]
  have hI : ∀ n : ℕ, Finset.Icc 1 n = Finset.Ioc 0 n := fun n => by ext k; simp; omega
  simp only [hI]
  have hsplit := Finset.sum_Ioc_consecutive (fun n => (vonMangoldt n : ℂ) * ψ n) (Nat.zero_le m)
    (Nat.le_add_right m U)
  rw [← hsplit]
  simp [Nat.card_Ioc]
  ring

end N36
