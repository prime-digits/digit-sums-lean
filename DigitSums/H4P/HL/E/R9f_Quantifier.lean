import Mathlib

/-!
# Rule 25 Falsification of `R9d_Wire.ModelResidual` Quantifier Order & `ModelResidualD` Fix (`H4P.HL.E.R9f`)

Standalone kernel-verified proof of the two quantifier-order results:
1. **`r9d_fixed_K_Lmax_obstruction`**: In `R9d_Wire.r15ChildrenST_of` (l.128), `ModelResidual` is
   instantiated with `K := ⟨Dstar = 2, Dbox = 0, Lpet = 0, ...⟩`, whose `Lmax` threshold
   `max(2^(Dstar + 2*Dbox), 2^(2*Dstar), 4*(2^Dbox - 1), Lpet, 3)` is `16`, completely
   independent of `d`. For any `d ≥ 20`, `2 ^ d > 16` and `d + 1 > 16`, violating the
   Paper 4 v7.4 l.368 majorant-degree requirement `Lmax(d) ≥ max(2^(Dstar + 2*Dbox), 2^(2*Dstar),
   4*(2^Dbox - 1), Lpet, 3)` whenever `Dbox ≥ 2` or `Lpet ≥ 17`.
2. **`quantifier_swap_preserves_R15`**: Abstract proof that replacing
   `∀ K κ, Admissible K κ → ∀ d ≥ 2, P K κ d` (the buggy `ModelResidual` order) by
   `∀ d ≥ 2, ∃ Dstar Dbox Lpet, 2 ≤ Dstar ∧ ∀ K κ, Dstar ≤ K.Dstar → Dbox ≤ K.Dbox → Lpet ≤ K.Lpet → Admissible K κ → P K κ d`
   (`ModelResidualD`) STILL implies `∀ d ≥ 2, ∀ e Bb, ∃ K κ, e ≤ K.Cpel ∧ Bb ≤ K.Bpel ∧ Admissible K κ ∧ P K κ d`
   (the exact shape of `H4P.HL.E.H0d5.R15ChildrenST`).
-/

namespace H4P.HL.E.R9f.Quantifier

/-- Minimal mirror of `H4P.HL.D.R15.KappaData` fields relevant to `Lmax` and `Admissible`. -/
structure KappaFields where
  Dstar : ℕ
  Dbox : ℕ
  Lpet : ℕ
  Bpel : ℝ
  Cpel : ℝ
  kappaTZ : ℝ
  hDstar : 2 ≤ Dstar
  hBpel : 0 ≤ Bpel
  hCpel : 0 ≤ Cpel
  hkappaTZ : 0 < kappaTZ

/-- Exact 5-way maximum from Paper 4 v7.4 l.368 (`K.Lmax`). -/
def Lmax (K : KappaFields) : ℕ :=
  max (2 ^ (K.Dstar + 2 * K.Dbox))
    (max (2 ^ (2 * K.Dstar))
      (max (4 * (2 ^ K.Dbox - 1))
        (max K.Lpet 3)))

/-- `K.kappa := (32 * (Lmax K : ℝ))⁻¹`, admissible whenever `κ ≤ (32 * Lmax K)⁻¹`. -/
def Admissible (K : KappaFields) (κ : ℝ) : Prop :=
  0 < κ ∧ κ ≤ (32 * (Lmax K : ℝ))⁻¹

theorem Lmax_pos (K : KappaFields) : 0 < Lmax K := by
  unfold Lmax
  have h3 : 3 ≤ Lmax K := le_trans (le_max_right K.Lpet 3)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  omega

theorem default_admissible (K : KappaFields) : Admissible K (32 * (Lmax K : ℝ))⁻¹ := by
  have hpos : (0 : ℝ) < (Lmax K : ℝ) := Nat.cast_pos.mpr (Lmax_pos K)
  exact ⟨by positivity, le_rfl⟩

/-- **Rule 25 Falsifier**: The fixed `K₀` used in `R9d_Wire.r15ChildrenST_of` l.128
(`Dstar = 2, Dbox = 0, Lpet = 0`) has `Lmax K₀ = 16`, so for every `d ≥ 16` both `d + 1 > Lmax K₀`
and `2 ^ d > Lmax K₀`. -/
theorem r9d_fixed_K_Lmax_obstruction (Bb : ℕ) (e : ℝ) :
    let K₀ : KappaFields := ⟨2, 0, 0, (Bb : ℝ), max e 0, 1, le_rfl, Nat.cast_nonneg _,
      le_max_right _ _, one_pos⟩
    Lmax K₀ = 16 ∧ ∀ d : ℕ, 16 ≤ d → Lmax K₀ < d + 1 ∧ Lmax K₀ < 2 ^ d := by
  intro K₀
  have h16 : Lmax K₀ = 16 := by unfold Lmax; norm_num
  refine ⟨h16, fun d hd => ⟨by omega, ?_⟩⟩
  rw [h16]
  have hpow : 2 ^ 16 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  omega

/-- **Headline-preserving quantifier correction (`quantifier_swap_preserves_R15`)**:
Choosing `(Dstar, Dbox, Lpet)` AFTER `d` (`ModelResidualD`) still constructs `K` and `κ`
satisfying `R15ChildrenST` for every `d ≥ 2`, `e`, `Bb`. -/
theorem quantifier_swap_preserves_R15 (P : KappaFields → ℝ → ℕ → Prop)
    (hD : ∀ d : ℕ, 2 ≤ d →
      ∃ Dstar Dbox Lpet : ℕ, 2 ≤ Dstar ∧
        ∀ (K : KappaFields) (κ : ℝ),
          Dstar ≤ K.Dstar → Dbox ≤ K.Dbox → Lpet ≤ K.Lpet → Admissible K κ → P K κ d) :
    ∀ d : ℕ, 2 ≤ d → ∀ (e : ℝ) (Bb : ℕ),
      ∃ (K : KappaFields), e ≤ K.Cpel ∧ (Bb : ℝ) ≤ K.Bpel ∧
        ∃ κ : ℝ, Admissible K κ ∧ P K κ d := by
  intro d hd e Bb
  obtain ⟨Dstar, Dbox, Lpet, hDs, hK⟩ := hD d hd
  let K : KappaFields := ⟨Dstar, Dbox, Lpet, (Bb : ℝ), max e 0, 1, hDs, Nat.cast_nonneg _,
    le_max_right _ _, one_pos⟩
  exact ⟨K, le_max_left _ _, le_rfl, (32 * (Lmax K : ℝ))⁻¹, default_admissible K,
    hK K _ le_rfl le_rfl le_rfl (default_admissible K)⟩

end H4P.HL.E.R9f.Quantifier
