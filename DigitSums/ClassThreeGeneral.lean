import DigitSums.FiniteClass3

/-!
# Class (3) in the finite model for any unimodular weights

ROADMAP D2 / U1, the step shared by stretch goals (b) and (d); used in `PaperILemma51.lean`
(`class3_positions`: digit sums over a set of positions, base `g`).

* `cg N g h = N^{-1} Σ_{u<N} g(u) e(-h u/N)`; for `|g| = 1`, `Σ_h |c_g(h)|² = 1` (`sum_norm_cg_sq`).
* `Eg_eq`: the average `E` of `g₁(u₁) g₂(u₂) g₃(u₃)` over `u₁ + u₂ + u₃ ≡ n (mod N)` is
  `Σ_{h<N} e(h n/N) c₁(h) c₂(h) c₃(h)`.
* `class3_general`: for unimodular `g₁, g₂, g₃` and `|c_i(h)| ≤ A_i` for `1 ≤ h < N` (`A_i ≥ 0`),
  `|E - c₁(0) c₂(0) c₃(0)| ≤ min_i A_i`.
-/

namespace DigitSums

open Finset

/-- `c_g(h) = N^{-1} Σ_{u<N} g(u) e(-h u/N)`. -/
noncomputable def cg (N : ℕ) (g : ℕ → ℂ) (h : ℕ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ u ∈ range N, g u * ee (-((h : ℝ) * u / N))

/-- **Parseval**: `Σ_{h<N} |c_g(h)|² = 1` for unimodular `g`. -/
theorem sum_norm_cg_sq {N : ℕ} (hN : 0 < N) (g : ℕ → ℂ) (hg : ∀ u, ‖g u‖ = 1) :
    ∑ h ∈ range N, ‖cg N g h‖ ^ 2 = 1 := by
  have hpar := parseval hN (range N) subset_rfl (fun m => (starRingEnd ℂ) (g m))
  have hid : ∀ h : ℕ, ∑ u ∈ range N, g u * ee (-((h : ℝ) * u / N)) = (starRingEnd ℂ)
      (∑ m ∈ range N, (starRingEnd ℂ) (g m) * ee ((h : ℝ) / N * m)) := by
    intro h
    rw [map_sum]; apply sum_congr rfl; intro m _
    rw [map_mul, Complex.conj_conj, conj_ee]
    exact congrArg (g m * ·) (congrArg ee (by ring))
  have hc : ∀ h : ℕ, ‖cg N g h‖ = (N : ℝ)⁻¹ *
      ‖∑ m ∈ range N, (starRingEnd ℂ) (g m) * ee ((h : ℝ) / N * m)‖ := by
    intro h
    unfold cg
    rw [hid, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_conj]
  have hsq : ∀ h : ℕ, ‖cg N g h‖ ^ 2 = (N : ℝ)⁻¹ ^ 2 *
      ‖∑ m ∈ range N, (starRingEnd ℂ) (g m) * ee ((h : ℝ) / N * m)‖ ^ 2 := by
    intro h; rw [hc, mul_pow]
  rw [sum_congr rfl (fun h _ => hsq h), ← mul_sum, hpar]
  have h1 : ∀ m ∈ range N, ‖(starRingEnd ℂ) (g m)‖ ^ 2 = 1 := by
    intro m _; rw [Complex.norm_conj, hg, one_pow]
  rw [sum_congr rfl h1, sum_const, card_range, nsmul_eq_mul, mul_one]
  have hNR : (N : ℝ) ≠ 0 := by positivity
  field_simp

/-- The average over the solutions of `u₁ + u₂ + u₃ ≡ n (mod N)`. -/
noncomputable def Eg (N n : ℕ) (g₁ g₂ g₃ : ℕ → ℂ) : ℂ :=
  (∑ u ∈ sol3 N n, g₁ u.1 * g₂ u.2.1 * g₃ u.2.2) / (sol3 N n).card

theorem Eg_eq {N : ℕ} (hN : 0 < N) (n : ℕ) (g₁ g₂ g₃ : ℕ → ℂ) :
    Eg N n g₁ g₂ g₃ = ∑ h ∈ range N, ee ((h : ℝ) * n / N) * (cg N g₁ h * cg N g₂ h * cg N g₃ h) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold Eg
  rw [card_sol3 hN, sum_sol3 hN n g₁ g₂ g₃, mul_sum, sum_div]
  apply sum_congr rfl; intro h _
  unfold cg
  field_simp

/-- **Class (3) for unimodular weights.** -/
theorem class3_general {N : ℕ} (hN : 0 < N) (n : ℕ) (g₁ g₂ g₃ : ℕ → ℂ)
    (hg₁ : ∀ u, ‖g₁ u‖ = 1) (hg₂ : ∀ u, ‖g₂ u‖ = 1) (hg₃ : ∀ u, ‖g₃ u‖ = 1)
    {A₁ A₂ A₃ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hA₃ : 0 ≤ A₃)
    (h₁ : ∀ h, 1 ≤ h → h < N → ‖cg N g₁ h‖ ≤ A₁) (h₂ : ∀ h, 1 ≤ h → h < N → ‖cg N g₂ h‖ ≤ A₂)
    (h₃ : ∀ h, 1 ≤ h → h < N → ‖cg N g₃ h‖ ≤ A₃) :
    ‖Eg N n g₁ g₂ g₃ - cg N g₁ 0 * cg N g₂ 0 * cg N g₃ 0‖ ≤ min (min A₁ A₂) A₃ := by
  rw [Eg_eq hN, ← add_sum_erase _ _ (mem_range.2 hN)]
  simp only [CharP.cast_eq_zero, zero_mul, zero_div, ee_zero, one_mul, add_sub_cancel_left]
  have hmain : ‖∑ h ∈ (range N).erase 0, ee ((h : ℝ) * n / N) * (cg N g₁ h * cg N g₂ h * cg N g₃ h)‖ ≤
      ∑ h ∈ (range N).erase 0, ‖cg N g₁ h‖ * ‖cg N g₂ h‖ * ‖cg N g₃ h‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun h _ => ?_))
    rw [norm_mul, norm_ee, one_mul, norm_mul, norm_mul]
  have hTR : (range N).erase 0 ⊆ range N := erase_subset _ _
  have hle : ∀ (g : ℕ → ℂ) (A : ℝ), (∀ h, 1 ≤ h → h < N → ‖cg N g h‖ ≤ A) →
      ∀ h ∈ (range N).erase 0, ‖cg N g h‖ ≤ A := by
    intro g A hA h hh
    rw [mem_erase, mem_range] at hh
    exact hA h (by omega) hh.2
  have p₁ := sum_norm_cg_sq hN g₁ hg₁
  have p₂ := sum_norm_cg_sq hN g₂ hg₂
  have p₃ := sum_norm_cg_sq hN g₃ hg₃
  have b1 := tri_bound hTR (fun h => ‖cg N g₁ h‖) (fun h => ‖cg N g₂ h‖) (fun h => ‖cg N g₃ h‖)
    hA₁ (hle g₁ A₁ h₁) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) p₂ p₃
  have b2 := tri_bound hTR (fun h => ‖cg N g₂ h‖) (fun h => ‖cg N g₁ h‖) (fun h => ‖cg N g₃ h‖)
    hA₂ (hle g₂ A₂ h₂) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) p₁ p₃
  have b3 := tri_bound hTR (fun h => ‖cg N g₃ h‖) (fun h => ‖cg N g₁ h‖) (fun h => ‖cg N g₂ h‖)
    hA₃ (hle g₃ A₃ h₃) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) p₁ p₂
  have e2 : ∑ h ∈ (range N).erase 0, ‖cg N g₁ h‖ * ‖cg N g₂ h‖ * ‖cg N g₃ h‖ =
      ∑ h ∈ (range N).erase 0, ‖cg N g₂ h‖ * ‖cg N g₁ h‖ * ‖cg N g₃ h‖ :=
    sum_congr rfl (fun _ _ => by ring)
  have e3 : ∑ h ∈ (range N).erase 0, ‖cg N g₁ h‖ * ‖cg N g₂ h‖ * ‖cg N g₃ h‖ =
      ∑ h ∈ (range N).erase 0, ‖cg N g₃ h‖ * ‖cg N g₁ h‖ * ‖cg N g₂ h‖ :=
    sum_congr rfl (fun _ _ => by ring)
  exact le_min (le_min (hmain.trans b1) (hmain.trans (e2 ▸ b2))) (hmain.trans (e3 ▸ b3))

end DigitSums

#print axioms DigitSums.class3_general
