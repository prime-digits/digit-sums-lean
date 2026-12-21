import DigitSums.H4P.SpecD5.WinAC_Asymp
import DigitSums.H4P.SpecD5.ShortTypeIRed

/-!
# H4P.SpecD5.WinAC_Main — `thm:window-autocorr` and `thm:short-typeI` (Paper 4 v8, App. L)

* `window_autocorr_holds : Spec_thm_window_autocorr` — both regimes of `thm:window-autocorr`,
  from `WinAC.regime` with `(η, δ₀, δ₁, c) = (0, σ^*/11, σ^*/40, σ^*/25)` (dyadic) and
  `(σ^*/24, σ^*/12, σ^*/48, σ^*/35)` (sub-dyadic), exactly as in the paper (l.1548).
* `short_typeI_holds : Spec_thm_short_typeI` — via `ShortTypeIRed.short_typeI_of_window_autocorr`.
No `sorry`, no new axioms; no literature input.
-/

namespace H4P.SpecD5.WinAC

open H4P.SpecHL H4P.SpecD5

/-- `AutoCorrBound` is monotone: larger `X₀`, larger `C`, larger length threshold. -/
lemma AutoCorrBound_mono (b : ℕ) (γ δ₁ c : ℝ) (ℓ ℓ' : ℝ → ℝ) (X₀ X₀' C C' : ℝ)
    (h : AutoCorrBound b γ δ₁ c ℓ X₀ C) (hX : X₀ ≤ X₀') (hC : C ≤ C')
    (hℓ : ∀ X, X₀' ≤ X → ℓ X ≤ ℓ' X) (hX0 : 0 < X₀') :
    AutoCorrBound b γ δ₁ c ℓ' X₀' C' := by
  intro X hXX lo hi hI hlen A B C'' hQ r hr1 hr2
  have hXpos : 0 < X := lt_of_lt_of_le hX0 hXX
  refine le_trans (h X (le_trans hX hXX) lo hi hI (le_trans (hℓ X hXX) hlen) A B C'' hQ r hr1 hr2) ?_
  exact mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hXpos.le _)

/-- **`thm:window-autocorr` (Paper 4 v8, l.195–201)**, both regimes. -/
theorem window_autocorr_holds : Spec_thm_window_autocorr := by
  intro b γ hb hγ
  have hσ := sigma_pos b hb γ hγ
  have hσl := sigma_log_le b hb γ
  have hlb : Real.log 2 ≤ Real.log b :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hb)
  have hl2 := Real.log_two_gt_d9
  have hσ1 : sigmaStar b γ ≤ 1 / 5 := by
    by_contra hc; push_neg at hc
    have : 1 / 5 * Real.log b < sigmaStar b γ * Real.log b :=
      mul_lt_mul_of_pos_right hc (by linarith)
    linarith
  -- dyadic regime
  obtain ⟨X₁, hX₁, K₁, h₁⟩ := regime b hb γ 0 (sigmaStar b γ / 11) (sigmaStar b γ / 40)
    (sigmaStar b γ / 25) le_rfl (by positivity) (by positivity) (by linarith) (by linarith)
    (by linarith) (by linarith) (by nlinarith)
  -- sub-dyadic regime
  obtain ⟨X₂, hX₂, K₂, h₂⟩ := regime b hb γ (sigmaStar b γ / 24) (sigmaStar b γ / 12)
    (sigmaStar b γ / 48) (sigmaStar b γ / 35) (by positivity) (by positivity) (by positivity)
    (by linarith) (by linarith) (by linarith) (by linarith) (by nlinarith)
  refine ⟨max X₁ X₂, le_trans hX₁ (le_max_left _ _), max K₁ K₂, ?_, ?_⟩
  · have := AutoCorrBound_mono b γ _ _ _ (fun X => X / 2) X₁ (max X₁ X₂) K₁ (max K₁ K₂) h₁
      (le_max_left _ _) (le_max_left _ _) (fun X _ => by simp) (by linarith [le_max_left X₁ X₂])
    simpa [delta1Star, cStar] using this
  · refine AutoCorrBound_mono b γ _ _ _ _ X₂ (max X₁ X₂) K₂ (max K₁ K₂) h₂
      (le_max_right _ _) (le_max_right _ _) (fun X hX => ?_) (by linarith [le_max_right X₁ X₂])
    have hX0 : 0 ≤ X ^ (1 - sigmaStar b γ / 24) := Real.rpow_nonneg (by
      linarith [le_max_left X₁ X₂]) _
    linarith

/-- **`thm:short-typeI` (Paper 4 v8, l.203–210)**, via the proved reduction. -/
theorem short_typeI_holds : Spec_thm_short_typeI :=
  ShortTypeIRed.short_typeI_of_window_autocorr window_autocorr_holds

end H4P.SpecD5.WinAC

#print axioms H4P.SpecD5.WinAC.window_autocorr_holds
#print axioms H4P.SpecD5.WinAC.short_typeI_holds
