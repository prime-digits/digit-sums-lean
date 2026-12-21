import DigitSums.H4P.SpecD5.N36_Bridge
import DigitSums.H4P.SpecD5.N36_Boundary

/-!
# N3.6 part 14 (R4 + R6 for primitive `ψ`): every window, boundary windows, covering

* `window_bound_all`: every integer window `m` obeys `‖Wwin ψ X U m‖² ≤ C₃ X log⁴(2X)`
  (from `boundary_window_bound`; `Wwin = F(B) - F(A)` with `A = max(m,⌊X⌋)`, `B = min(m+U,⌊4X⌋)`).
* `Wwin_ne_zero_range`: a nonzero window has `⌊X⌋ + 1 - U ≤ m < ⌊4X⌋`.
* `total_le_interior`: the sum over `Ico (-U) (⌊4X⌋+1)` is at most the interior sum plus `2U` windows.
* `primitive_total`: for primitive `ψ`, the full `SelbergWindow` sum (from `interior_primitive`).
-/

open ArithmeticFunction

namespace N36

theorem window_bound_all (C₃ : ℝ)
    (hb : ∀ (X : ℝ), 2 ≤ X → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ X →
      ∀ (ψ : DirichletCharacter ℂ q) (A B : ℕ), ⌊X⌋₊ ≤ A → A ≤ B → B ≤ ⌊4 * X⌋₊ →
        ‖∑ n ∈ Finset.Ioc A B, ((vonMangoldt n : ℂ) * ψ n - (deltaPsi ψ : ℂ))‖ ^ 2 ≤
          C₃ * X * Real.log (2 * X) ^ 4)
    (hC₃ : 0 ≤ C₃) (X : ℝ) (hX : 2 ≤ X) (q : ℕ) [NeZero q] (hq : (q : ℝ) ≤ X)
    (ψ : DirichletCharacter ℂ q) (U : ℕ) (m : ℤ) :
    ‖Wwin ψ X U m‖ ^ 2 ≤ C₃ * X * Real.log (2 * X) ^ 4 := by
  classical
  have hX0 : 0 ≤ X := by linarith
  set A : ℕ := (max m (⌊X⌋₊ : ℤ)).toNat with hA
  set B : ℕ := (min (m + U) (⌊4 * X⌋₊ : ℤ)).toNat with hB
  have hfl : ∀ n : ℕ, ⌊X⌋₊ < n ↔ X < n := fun n => Nat.floor_lt hX0
  have hfl4 : ∀ n : ℕ, n ≤ ⌊4 * X⌋₊ ↔ (n : ℝ) ≤ 4 * X := fun n => Nat.le_floor_iff (by linarith)
  have hW : Wwin ψ X U m = ∑ n ∈ Finset.Ioc A B, ((vonMangoldt n : ℂ) * ψ n - (deltaPsi ψ : ℂ)) := by
    unfold Wwin
    set S := (Finset.range (⌊4 * X⌋₊ + 1)).filter
      (fun n : ℕ => m < (n : ℤ) ∧ (n : ℤ) ≤ m + U) with hS
    have hsub : Finset.Ioc A B ⊆ S := by
      intro n hn
      simp only [hS, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc, hA, hB] at hn ⊢
      omega
    have h0 : ∀ n ∈ S, n ∉ Finset.Ioc A B → zseq ψ X n = 0 := by
      intro n hn hn'
      simp only [hS, Finset.mem_filter, Finset.mem_range] at hn
      simp only [Finset.mem_Ioc, hA, hB, not_and] at hn'
      unfold zseq
      rw [if_neg]
      rintro ⟨h1, h2⟩
      have h1' := (hfl n).2 h1
      have h2' := (hfl4 n).2 h2
      have := hn' (by omega)
      omega
    rw [← Finset.sum_subset hsub h0]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' := Finset.mem_Ioc.mp hn
    have h1 : ⌊X⌋₊ < n := by omega
    have h2 : n ≤ ⌊4 * X⌋₊ := by omega
    unfold zseq
    rw [if_pos ⟨(hfl n).1 h1, (hfl4 n).1 h2⟩]
  rw [hW]
  by_cases hAB : A ≤ B
  · exact hb X hX q hq ψ A B (by omega) hAB (by omega)
  · rw [Finset.Ioc_eq_empty (by omega)]
    simp only [Finset.sum_empty, norm_zero]
    have : 0 ≤ C₃ * X * Real.log (2 * X) ^ 4 := by positivity
    simpa using this

theorem Wwin_ne_zero_range {q : ℕ} (ψ : DirichletCharacter ℂ q) (X : ℝ) (hX : 0 ≤ X) (U : ℕ) (m : ℤ)
    (h : Wwin ψ X U m ≠ 0) : (⌊X⌋₊ : ℤ) + 1 - U ≤ m ∧ m < (⌊4 * X⌋₊ : ℤ) := by
  classical
  unfold Wwin at h
  obtain ⟨n, hn, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  simp only [Finset.mem_filter, Finset.mem_range] at hn
  have hz' : X < n ∧ (n : ℝ) ≤ 4 * X := by
    by_contra hc
    exact hz (by unfold zseq; rw [if_neg hc])
  have h1 : ⌊X⌋₊ < n := (Nat.floor_lt hX).2 hz'.1
  omega

theorem sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (s t : Finset α) (g : α → ℝ)
    (hg : ∀ a, 0 ≤ g a) : ∑ a ∈ s ∪ t, g a ≤ ∑ a ∈ s, g a + ∑ a ∈ t, g a := by
  have := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := g)
  have h0 : 0 ≤ ∑ a ∈ s ∩ t, g a := Finset.sum_nonneg fun a _ => hg a
  linarith

theorem total_le_interior {q : ℕ} (ψ : DirichletCharacter ℂ q) (X : ℝ) (hX : 0 ≤ X) (U : ℕ)
    (B : ℝ) (hbound : ∀ m : ℤ, ‖Wwin ψ X U m‖ ^ 2 ≤ B) :
    ∑ m ∈ Finset.Ico (-(U : ℤ)) ((⌊4 * X⌋₊ : ℤ) + 1), ‖Wwin ψ X U m‖ ^ 2 ≤
      (∑ m ∈ Finset.Ico ⌈X⌉₊ (⌊4 * X⌋₊ - U), ‖Wwin ψ X U (m : ℤ)‖ ^ 2) + 2 * U * B := by
  classical
  set g : ℤ → ℝ := fun m => ‖Wwin ψ X U m‖ ^ 2 with hg
  have hg0 : ∀ m, 0 ≤ g m := fun m => by positivity
  set N := ⌊4 * X⌋₊ with hN
  set f := ⌊X⌋₊ with hf
  set I := Finset.Ico (-(U : ℤ)) ((N : ℤ) + 1) with hI
  set Iint : Finset ℤ := (Finset.Ico ⌈X⌉₊ (N - U)).map ⟨Nat.cast, Nat.cast_injective⟩ with hIint
  set s1 : Finset ℤ := Finset.Ico ((f : ℤ) + 1 - U) (⌈X⌉₊ : ℤ) with hs1
  set s2 : Finset ℤ := Finset.Ico ((N : ℤ) - U) (N : ℤ) with hs2
  set J := Iint ∪ (s1 ∪ s2) with hJ
  have hceil : ⌈X⌉₊ ≤ f + 1 := Nat.ceil_le_floor_add_one X
  -- step A
  have hA : ∑ m ∈ I, g m ≤ ∑ m ∈ J, g m := by
    have e : ∑ m ∈ I ∩ J, g m = ∑ m ∈ I, g m := by
      refine Finset.sum_subset Finset.inter_subset_left ?_
      intro m hmI hmn
      by_contra hne
      have hW : Wwin ψ X U m ≠ 0 := fun h0 => hne (by simp [hg, h0])
      obtain ⟨h1, h2⟩ := Wwin_ne_zero_range ψ X hX U m hW
      apply hmn
      rw [Finset.mem_inter]
      refine ⟨hmI, ?_⟩
      simp only [hJ, hIint, hs1, hs2, Finset.mem_union, Finset.mem_map, Finset.mem_Ico,
        Function.Embedding.coeFn_mk]
      by_cases hc : m < (⌈X⌉₊ : ℤ)
      · right; left; omega
      · by_cases hd : m < (N : ℤ) - U
        · left
          refine ⟨m.toNat, ?_, ?_⟩ <;> omega
        · right; right; omega
    rw [← e]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun a _ _ => hg0 a)
  -- step B
  have hB : ∑ m ∈ J, g m ≤ ∑ m ∈ Iint, g m + (∑ m ∈ s1, g m + ∑ m ∈ s2, g m) := by
    refine (sum_union_le_of_nonneg _ _ g hg0).trans ?_
    have := sum_union_le_of_nonneg s1 s2 g hg0
    linarith
  have hI1 : ∑ m ∈ Iint, g m = ∑ m ∈ Finset.Ico ⌈X⌉₊ (N - U), ‖Wwin ψ X U (m : ℤ)‖ ^ 2 := by
    rw [hIint, Finset.sum_map]
    rfl
  have hc1 : ∑ m ∈ s1, g m ≤ U * B := by
    refine (Finset.sum_le_card_nsmul s1 g B fun m _ => hbound m).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ ?_
    · have : s1.card ≤ U := by
        rw [hs1, Int.card_Ico]; omega
      exact_mod_cast this
    · exact (sq_nonneg _).trans (hbound 0)
  have hc2 : ∑ m ∈ s2, g m ≤ U * B := by
    refine (Finset.sum_le_card_nsmul s2 g B fun m _ => hbound m).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ ?_
    · have : s2.card ≤ U := by
        rw [hs2, Int.card_Ico]; omega
      exact_mod_cast this
    · exact (sq_nonneg _).trans (hbound 0)
  have := hA.trans hB
  rw [hI1] at this
  show ∑ m ∈ I, g m ≤ _
  linarith

theorem primitive_total (hGRH : DigitSums.Inputs.GRH) (h20 : Lit_Dav00_Ch20_psi_GRH)
    (hLit : Lit_Dav00_Ch16_17_19_explicit) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ), 2 ≤ X → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ X →
      ∀ (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive → ∀ (U : ℕ), 1 ≤ U → (U : ℝ) ≤ X →
        ∑ m ∈ Finset.Ico (-(U : ℤ)) ((⌊4 * X⌋₊ : ℤ) + 1), ‖Wwin ψ X U m‖ ^ 2 ≤
          C * U * X * Real.log (2 * X) ^ 4 := by
  obtain ⟨C₃, hC₃, hb⟩ := boundary_window_bound h20
  obtain ⟨C₂, hC₂, hint⟩ := interior_primitive hGRH hLit
  refine ⟨C₂ + 2 * C₃, by positivity, ?_⟩
  intro X hX q _ hq ψ hψ U hU1 hUX
  have h1 := total_le_interior ψ X (by linarith) U _
    (window_bound_all C₃ hb hC₃.le X hX q hq ψ U)
  have h2 := hint X hX q hq ψ hψ U hU1 hUX
  refine h1.trans ?_
  have hL : 0 ≤ Real.log (2 * X) ^ 4 := by positivity
  nlinarith [h2]

end N36
