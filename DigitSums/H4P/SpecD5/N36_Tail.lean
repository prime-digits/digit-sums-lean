import DigitSums.H4P.SpecD5.N36_Count

/-!
# N3.6 part 5: tail sum `Σ_{|γ_j|>H} γ_j^{-2} ≤ 48 M / H`
-/

open Finset

namespace N36

theorem inv_sq_le_block (H g : ℝ) (hH : 1 ≤ H) (hg : H < |g|) :
    1 / g ^ 2 ≤ 16 / (H + |((⌊g⌋ : ℤ) : ℝ)|) ^ 2 := by
  have h1 : (⌊g⌋ : ℝ) ≤ g := Int.floor_le g
  have h2 : g < ⌊g⌋ + 1 := Int.lt_floor_add_one g
  have key : H + |((⌊g⌋ : ℤ) : ℝ)| ≤ 4 * |g| := by
    rcases le_or_gt 0 g with h0 | h0
    · have : |g| = g := abs_of_nonneg h0
      have hk : 0 ≤ (⌊g⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr h0
      rw [abs_of_nonneg hk]; linarith
    · have : |g| = -g := abs_of_neg h0
      have hk : (⌊g⌋ : ℝ) < 0 := by
        have : ⌊g⌋ < 0 := Int.floor_lt.mpr (by simpa using h0)
        exact_mod_cast this
      rw [abs_of_neg hk]; linarith
  have hpos : 0 < H + |((⌊g⌋ : ℤ) : ℝ)| := by
    have := abs_nonneg ((⌊g⌋ : ℤ) : ℝ); linarith
  have hg0 : 0 < |g| := lt_trans (by linarith) hg
  have hgne : g ≠ 0 := abs_pos.mp hg0
  have hg2 : 0 < g ^ 2 := by positivity
  rw [div_le_div_iff₀ hg2 (by positivity), ← sq_abs g]
  nlinarith [mul_pos hpos hg0]

theorem tail_le {ι : Type*} [Fintype ι] (γ : ι → ℝ) (M : ℝ)
    (hZ : ∀ k : ℤ, ((Finset.univ.filter fun j => ⌊γ j⌋ = k).card : ℝ) ≤ M) (H : ℝ) (hH : 1 ≤ H) :
    ∑ j ∈ Finset.univ.filter (fun j => H < |γ j|), 1 / γ j ^ 2 ≤ 48 * M / H := by
  classical
  have hM : 0 ≤ M := le_trans (Nat.cast_nonneg _) (hZ 0)
  set s : Finset ι := Finset.univ.filter (fun j => H < |γ j|) with hs
  set f : ℤ → ℝ := fun k => 16 / (H + |(k : ℝ)|) ^ 2 with hf
  have hf0 : ∀ k, 0 ≤ f k := fun k => by positivity
  have h1 : ∑ j ∈ s, 1 / γ j ^ 2 ≤ ∑ j ∈ s, f ⌊γ j⌋ :=
    Finset.sum_le_sum fun j hj => inv_sq_le_block H (γ j) hH (Finset.mem_filter.mp hj).2
  have h2 : ∑ j ∈ s, f ⌊γ j⌋ =
      ∑ k ∈ s.image (fun j => ⌊γ j⌋), ((s.filter fun j => ⌊γ j⌋ = k).card : ℝ) * f k := by
    rw [Finset.sum_comp]; simp [nsmul_eq_mul]
  have h3 : ∑ k ∈ s.image (fun j => ⌊γ j⌋), ((s.filter fun j => ⌊γ j⌋ = k).card : ℝ) * f k ≤
      ∑ k ∈ s.image (fun j => ⌊γ j⌋), M * f k := by
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (hf0 k)
    refine le_trans ?_ (hZ k)
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ s))
  set N : ℕ := (s.image (fun j => ⌊γ j⌋)).sup Int.natAbs with hN
  have h4 : s.image (fun j => ⌊γ j⌋) ⊆ Finset.Icc (-(N : ℤ)) N := by
    intro k hk
    have : k.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hk
    rw [Finset.mem_Icc]; omega
  have h5 : ∑ k ∈ s.image (fun j => ⌊γ j⌋), f k ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, f k :=
    Finset.sum_le_sum_of_subset_of_nonneg h4 fun k _ _ => hf0 k
  have h6 := sum_Icc_inv_sq H hH N
  have h7 : ∑ k ∈ Finset.Icc (-(N : ℤ)) N, f k ≤ 16 * (1 / H ^ 2 + 2 / H) := by
    have : ∑ k ∈ Finset.Icc (-(N : ℤ)) N, f k =
        16 * ∑ k ∈ Finset.Icc (-(N : ℤ)) N, 1 / (H + |(k : ℝ)|) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [hf]; ring
    rw [this]
    have : 0 ≤ 2 / (H + N) := by positivity
    nlinarith
  have hHp : 0 < H := by linarith
  have h8 : 16 * (1 / H ^ 2 + 2 / H) ≤ 48 / H := by
    rw [show 16 * (1 / H ^ 2 + 2 / H) = (16 / H) * (1 / H + 2) by field_simp]
    have : 1 / H ≤ 1 := by rw [div_le_one hHp]; exact hH
    have : 16 / H * (1 / H + 2) ≤ 16 / H * 3 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e3 : 16 / H * 3 = 48 / H := by ring
    linarith
  calc ∑ j ∈ s, 1 / γ j ^ 2 ≤ ∑ j ∈ s, f ⌊γ j⌋ := h1
    _ = _ := h2
    _ ≤ _ := h3
    _ = M * ∑ k ∈ s.image (fun j => ⌊γ j⌋), f k := by rw [Finset.mul_sum]
    _ ≤ M * (48 / H) := by
        refine mul_le_mul_of_nonneg_left ?_ hM
        exact h5.trans (h7.trans h8)
    _ = 48 * M / H := by ring

end N36
