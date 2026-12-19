import Mathlib
/-!
# Block-by-block contour deformation (`SignedOneContour`)

v4.3 ll. 1073–1077: "Split `[-T,T]` into blocks of length in `[1,2]`. For each block ... deform to
`Re s = 1 - d/2` with horizontal joints."

We use blocks `[t_k, t_k + 1]`, `t_k = -N + k`, `k < 2N`, and Cauchy's theorem for rectangles
(`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`).  The horizontal pieces of adjacent
rectangles telescope to the joints `[σ_{j-1}, σ_j] + i t_j`.

`contour_sum_bound`: if `‖Φ s‖ ≤ B(c - Re s)` on every rectangle `[σ_k, c] × [t_k, t_k+1]`, with `B`
antitone on `[0, ∞)`, then
`‖∫_{-N}^{N} Φ(c+iy) dy‖ ≤ Σ_k B(c - σ_k) + Σ_{1 ≤ j < 2N} |σ_{j-1} - σ_j| B(c - max(σ_{j-1},σ_j))
  + (c - σ_0) E₀ + (c - σ_{2N-1}) E₁`.
-/

namespace SignedOne

open Complex Set

noncomputable section

/-- Block abscissae `t_k = -N + k`. -/
def tb (N : ℕ) (k : ℕ) : ℝ := -(N : ℝ) + k

lemma tb_succ (N k : ℕ) : tb N (k + 1) = tb N k + 1 := by unfold tb; push_cast; ring

/-- Telescoping of the horizontal pieces. -/
lemma telescope_H (H : ℕ → ℝ → ℂ) (σ : ℕ → ℝ) (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Finset.range K, (H (k + 1) (σ k) - H k (σ k)) =
      H K (σ (K - 1)) - H 0 (σ 0) + ∑ j ∈ Finset.Ico 1 K, (H j (σ (j - 1)) - H j (σ j)) := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ K hK ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Ico_succ_top hK]
    simp only [Nat.add_sub_cancel]
    ring

/-- One rectangle. -/
lemma rect_block (Φ : ℂ → ℂ) (σ c t₀ t₁ : ℝ)
    (hd : DifferentiableOn ℂ Φ (uIcc σ c ×ℂ uIcc t₀ t₁)) :
    I * ∫ y in t₀..t₁, Φ (c + y * I) = I * (∫ y in t₀..t₁, Φ (σ + y * I)) -
      (∫ u in σ..c, Φ (u + t₀ * I)) + ∫ u in σ..c, Φ (u + t₁ * I) := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn Φ
    ((σ : ℂ) + t₀ * I) ((c : ℂ) + t₁ * I) (by simpa using hd)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add, smul_eq_mul] at h
  linear_combination h

lemma integrable_of_rect {Φ : ℂ → ℂ} {σ c t₀ t₁ : ℝ}
    (hd : DifferentiableOn ℂ Φ (uIcc σ c ×ℂ uIcc t₀ t₁)) :
    IntervalIntegrable (fun y : ℝ => Φ (c + y * I)) MeasureTheory.volume t₀ t₁ ∧
    IntervalIntegrable (fun y : ℝ => Φ (σ + y * I)) MeasureTheory.volume t₀ t₁ ∧
    IntervalIntegrable (fun u : ℝ => Φ (u + t₀ * I)) MeasureTheory.volume σ c ∧
    IntervalIntegrable (fun u : ℝ => Φ (u + t₁ * I)) MeasureTheory.volume σ c := by
  have hc := hd.continuousOn
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply ContinuousOn.intervalIntegrable
    refine hc.comp (by fun_prop) fun y hy => ?_
    simp [mem_reProdIm, hy]
  · apply ContinuousOn.intervalIntegrable
    refine hc.comp (by fun_prop) fun y hy => ?_
    simp [mem_reProdIm, hy]
  · apply ContinuousOn.intervalIntegrable
    refine hc.comp (by fun_prop) fun u hu => ?_
    simp [mem_reProdIm, hu]
  · apply ContinuousOn.intervalIntegrable
    refine hc.comp (by fun_prop) fun u hu => ?_
    simp [mem_reProdIm, hu]

/-- **Contour bound** (block deformation with joints). -/
theorem contour_sum_bound (Φ : ℂ → ℂ) (c : ℝ) (N : ℕ) (hN : 1 ≤ N) (σ : ℕ → ℝ) (B : ℝ → ℝ)
    (E₀ E₁ : ℝ) (hσc : ∀ k, σ k ≤ c)
    (hd : ∀ k < 2 * N, DifferentiableOn ℂ Φ (uIcc (σ k) c ×ℂ uIcc (tb N k) (tb N (k + 1))))
    (hB : ∀ k < 2 * N, ∀ s ∈ uIcc (σ k) c ×ℂ uIcc (tb N k) (tb N (k + 1)), ‖Φ s‖ ≤ B (c - s.re))
    (hanti : AntitoneOn B (Ici 0))
    (hE₀ : ∀ u ∈ uIcc (σ 0) c, ‖Φ (u + tb N 0 * I)‖ ≤ E₀)
    (hE₁ : ∀ u ∈ uIcc (σ (2 * N - 1)) c, ‖Φ (u + tb N (2 * N) * I)‖ ≤ E₁) :
    ‖∫ y in (-(N : ℝ))..(N : ℝ), Φ (c + y * I)‖ ≤
      ∑ k ∈ Finset.range (2 * N), B (c - σ k) +
      ∑ j ∈ Finset.Ico 1 (2 * N), |σ (j - 1) - σ j| * B (c - max (σ (j - 1)) (σ j)) +
      |c - σ 0| * E₀ + |c - σ (2 * N - 1)| * E₁ := by
  set K := 2 * N with hK
  have hK1 : 1 ≤ K := by omega
  set H : ℕ → ℝ → ℂ := fun j s => ∫ u in s..c, Φ (u + tb N j * I) with hH
  -- split into blocks
  have hsplit : ∫ y in (-(N : ℝ))..(N : ℝ), Φ (c + y * I) =
      ∑ k ∈ Finset.range K, ∫ y in tb N k..tb N (k + 1), Φ (c + y * I) := by
    rw [intervalIntegral.sum_integral_adjacent_intervals]
    · congr 1
      · simp [tb]
      · simp [tb, hK]; push_cast; ring
    · intro k hk
      exact (integrable_of_rect (hd k hk)).1
  -- per block identity
  have hblock : ∀ k ∈ Finset.range K, I * ∫ y in tb N k..tb N (k + 1), Φ (c + y * I) =
      I * (∫ y in tb N k..tb N (k + 1), Φ (σ k + y * I)) + (H (k + 1) (σ k) - H k (σ k)) := by
    intro k hk
    rw [rect_block Φ (σ k) c _ _ (hd k (Finset.mem_range.mp hk))]
    simp only [hH]; ring
  have hmain : I * ∫ y in (-(N : ℝ))..(N : ℝ), Φ (c + y * I) =
      ∑ k ∈ Finset.range K, I * (∫ y in tb N k..tb N (k + 1), Φ (σ k + y * I)) +
      (H K (σ (K - 1)) - H 0 (σ 0) + ∑ j ∈ Finset.Ico 1 K, (H j (σ (j - 1)) - H j (σ j))) := by
    rw [hsplit, Finset.mul_sum, Finset.sum_congr rfl hblock, Finset.sum_add_distrib,
      telescope_H H σ K hK1]
  have hnorm : ‖∫ y in (-(N : ℝ))..(N : ℝ), Φ (c + y * I)‖ =
      ‖I * ∫ y in (-(N : ℝ))..(N : ℝ), Φ (c + y * I)‖ := by
    rw [norm_mul, Complex.norm_I, one_mul]
  rw [hnorm, hmain]
  -- vertical pieces
  have hV : ∀ k ∈ Finset.range K,
      ‖I * ∫ y in tb N k..tb N (k + 1), Φ (σ k + y * I)‖ ≤ B (c - σ k) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [norm_mul, Complex.norm_I, one_mul]
    have hb : ∀ y ∈ Set.uIoc (tb N k) (tb N (k + 1)), ‖Φ (σ k + y * I)‖ ≤ B (c - σ k) := by
      intro y hy
      have hy' : y ∈ uIcc (tb N k) (tb N (k + 1)) := uIoc_subset_uIcc hy
      have := hB k hk' (σ k + y * I) (by simp [mem_reProdIm, hy'])
      simpa using this
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [tb_succ] at this ⊢
    simpa using this
  -- joints
  have hJ : ∀ j ∈ Finset.Ico 1 K, ‖H j (σ (j - 1)) - H j (σ j)‖ ≤
      |σ (j - 1) - σ j| * B (c - max (σ (j - 1)) (σ j)) := by
    intro j hj
    have hj1 := (Finset.mem_Ico.mp hj).1
    have hjK := (Finset.mem_Ico.mp hj).2
    have hjm : j - 1 + 1 = j := Nat.sub_add_cancel hj1
    -- integrability
    have hi1 : IntervalIntegrable (fun u : ℝ => Φ (u + tb N j * I)) MeasureTheory.volume
        (σ (j - 1)) c := by
      have := (integrable_of_rect (hd (j - 1) (by omega))).2.2.2
      rwa [hjm] at this
    have hi2 : IntervalIntegrable (fun u : ℝ => Φ (u + tb N j * I)) MeasureTheory.volume (σ j) c :=
      (integrable_of_rect (hd j hjK)).2.2.1
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2.symm) hi2
    have e : H j (σ (j - 1)) - H j (σ j) = ∫ u in σ (j - 1)..σ j, Φ (u + tb N j * I) := by
      simp only [hH]; rw [← hadd]; ring
    rw [e]
    have hb : ∀ u ∈ Set.uIoc (σ (j - 1)) (σ j), ‖Φ (u + tb N j * I)‖ ≤ B (c - max (σ (j - 1)) (σ j)) := by
      intro u hu
      have hu' : u ∈ uIcc (σ (j - 1)) (σ j) := uIoc_subset_uIcc hu
      have hmax : max (σ (j - 1)) (σ j) ≤ c := max_le (hσc _) (hσc _)
      have hule : u ≤ max (σ (j - 1)) (σ j) := by
        rcases le_total (σ (j - 1)) (σ j) with h | h
        · rw [uIcc_of_le h] at hu'; exact le_trans hu'.2 (le_max_right _ _)
        · rw [uIcc_of_ge h] at hu'; exact le_trans hu'.2 (le_max_left _ _)
      have hbound : ‖Φ (u + tb N j * I)‖ ≤ B (c - u) := by
        rcases le_total (σ j) (σ (j - 1)) with h | h
        · -- in block `j`
          have hmem : (u : ℂ) + tb N j * I ∈ uIcc (σ j) c ×ℂ uIcc (tb N j) (tb N (j + 1)) := by
            rw [mem_reProdIm]
            simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
              sub_self, add_zero, add_im, mul_im, zero_add]
            refine ⟨?_, left_mem_uIcc⟩
            rw [uIcc_of_ge h] at hu'
            rw [uIcc_of_le (hσc j)]; exact ⟨hu'.1, le_trans hu'.2 (hσc _)⟩
          have := hB j hjK _ hmem
          simpa using this
        · -- in block `j-1`
          have hmem : (u : ℂ) + tb N j * I ∈
              uIcc (σ (j - 1)) c ×ℂ uIcc (tb N (j - 1)) (tb N (j - 1 + 1)) := by
            rw [mem_reProdIm, hjm]
            simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
              sub_self, add_zero, add_im, mul_im, zero_add]
            refine ⟨?_, right_mem_uIcc⟩
            rw [uIcc_of_le h] at hu'
            rw [uIcc_of_le (hσc (j - 1))]; exact ⟨hu'.1, le_trans hu'.2 (hσc _)⟩
          have := hB (j - 1) (by omega) _ hmem
          simpa using this
      refine hbound.trans (hanti ?_ ?_ (by linarith))
      · show 0 ≤ c - max (σ (j - 1)) (σ j); linarith
      · show 0 ≤ c - u; linarith
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [abs_sub_comm] at this
    linarith [this]
  -- ends
  have hE0' : ‖H 0 (σ 0)‖ ≤ |c - σ 0| * E₀ := by
    have hb : ∀ u ∈ Set.uIoc (σ 0) c, ‖Φ (u + tb N 0 * I)‖ ≤ E₀ := fun u hu => hE₀ u (uIoc_subset_uIcc hu)
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [mul_comm]; exact this
  have hE1' : ‖H K (σ (K - 1))‖ ≤ |c - σ (K - 1)| * E₁ := by
    have hb : ∀ u ∈ Set.uIoc (σ (K - 1)) c, ‖Φ (u + tb N K * I)‖ ≤ E₁ := fun u hu => hE₁ u (uIoc_subset_uIcc hu)
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [mul_comm]; exact this
  have hsumV := norm_sum_le_of_le (Finset.range K) hV
  have hsumJ := norm_sum_le_of_le (Finset.Ico 1 K) hJ
  calc _ ≤ ‖∑ k ∈ Finset.range K, I * (∫ y in tb N k..tb N (k + 1), Φ (σ k + y * I))‖ +
        (‖H K (σ (K - 1))‖ + ‖H 0 (σ 0)‖ + ‖∑ j ∈ Finset.Ico 1 K, (H j (σ (j - 1)) - H j (σ j))‖) := by
        refine le_trans (norm_add_le _ _) (add_le_add le_rfl ?_)
        refine le_trans (norm_add_le _ _) (add_le_add ?_ le_rfl)
        exact norm_sub_le _ _
    _ ≤ _ := by linarith

end

end SignedOne

#print axioms SignedOne.contour_sum_bound
