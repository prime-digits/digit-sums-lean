import DigitSums.H4P.SpecD5.LMS_KernelWindow
import DigitSums.H4P.SpecD5.N36_Final

/-!
# N3.6 part 17: the interface statement `SelbergNode` (Q13045, `N38_Arc.lean:290`)

`zSeqQ` and `SelbergNodeQ` below restate `zSeq` (`N38_Arc.lean:90`) and `SelbergNode`
(`N38_Arc.lean:290`) verbatim (the branches `lean/Q13044` and `lean/Q13045` are separate, so the two
definitions cannot be imported together). `node_of_window`: `SelbergWindow → ∃ C₁ > 0, SelbergNodeQ C₁`.
-/

open ArithmeticFunction Finset H4P.SpecD5.LMS

namespace N36

open scoped Classical in
/-- verbatim `N38_Arc.zSeq` -/
noncomputable def zSeqQ {q : ℕ} (ψ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ) * ψ (n : ZMod q) - (if ψ = 1 then 1 else 0)

/-- verbatim `N38_Arc.SelbergNode` -/
def SelbergNodeQ (C1 : ℝ) : Prop :=
  ∀ (X q : ℕ), 2 ≤ X → 1 ≤ q → q ≤ X → ∀ ψ : DirichletCharacter ℂ q, ∀ U1 : ℕ, 1 ≤ U1 → U1 ≤ X →
    Wsq (Ioc X (4 * X)) (zSeqQ ψ) (4 * X + 1) U1 ≤ C1 * U1 * X * (Real.log (2 * X)) ^ 4

theorem node_of_window (h : SelbergWindow) : ∃ C1 : ℝ, 0 < C1 ∧ SelbergNodeQ C1 := by
  classical
  obtain ⟨C1, hC1, hw⟩ := h
  refine ⟨C1, hC1, ?_⟩
  intro X q hX hq hqX ψ U hU hUX
  haveI : NeZero q := ⟨by omega⟩
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have h1 := hw (X : ℝ) hX' q (by exact_mod_cast hqX) ψ U hU (by exact_mod_cast hUX)
  have hN : ⌊4 * (X : ℝ)⌋₊ = 4 * X := by
    rw [show (4 : ℝ) * X = ((4 * X : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  rw [hN] at h1
  have key : ∀ m : ℕ, H4P.HL.D.G10.Gw (Ioc X (4 * X)) (zSeqQ ψ) U m =
      Wwin ψ (X : ℝ) U ((m : ℤ) - U) := by
    intro m
    unfold H4P.HL.D.G10.Gw Wwin
    rw [hN]
    have hsub : (Ioc X (4 * X)).filter (fun n => n ≤ m ∧ m < n + U) ⊆
        (Finset.range (4 * X + 1)).filter
          (fun n : ℕ => (m : ℤ) - U < (n : ℤ) ∧ (n : ℤ) ≤ ((m : ℤ) - U) + U) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at hn ⊢
      omega
    have h0 : ∀ n ∈ (Finset.range (4 * X + 1)).filter
          (fun n : ℕ => (m : ℤ) - U < (n : ℤ) ∧ (n : ℤ) ≤ ((m : ℤ) - U) + U),
        n ∉ (Ioc X (4 * X)).filter (fun n => n ≤ m ∧ m < n + U) → zseq ψ (X : ℝ) n = 0 := by
      intro n hn hn'
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at hn hn'
      unfold zseq
      rw [if_neg]
      rintro ⟨h1, h2⟩
      have h1' : X < n := by exact_mod_cast h1
      exact hn' ⟨⟨h1', by omega⟩, by omega, by omega⟩ 
    rw [← Finset.sum_subset hsub h0]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
    have h1 : (X : ℝ) < n := by exact_mod_cast hn.1.1
    have h2 : (n : ℝ) ≤ 4 * X := by exact_mod_cast hn.1.2
    unfold zseq zSeqQ deltaPsi
    rw [if_pos (show (X : ℝ) < n ∧ (n : ℝ) ≤ 4 * X from ⟨h1, h2⟩)]
    by_cases hψ : ψ = 1 <;> simp [hψ]
  have heq : Wsq (Ioc X (4 * X)) (zSeqQ ψ) (4 * X + 1) U =
      ∑ m ∈ Finset.Ico (-(U : ℤ)) (((4 * X : ℕ) : ℤ) + 1), ‖Wwin ψ (X : ℝ) U m‖ ^ 2 := by
    unfold Wsq
    apply Finset.sum_nbij' (fun m : ℕ => (m : ℤ) - U) (fun m : ℤ => (m + U).toNat)
    · intro m hm; simp only [Finset.mem_range, Finset.mem_Ico] at hm ⊢; push_cast; omega
    · intro m hm; simp only [Finset.mem_range, Finset.mem_Ico] at hm ⊢; push_cast at hm; omega
    · intro m hm; simp only [Finset.mem_range] at hm; omega
    · intro m hm; simp only [Finset.mem_Ico] at hm; omega
    · intro m hm
      rw [key m]
  rw [heq]
  have : (4 * X : ℕ) = 4 * X := rfl
  simpa [mul_assoc] using h1

end N36
