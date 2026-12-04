import Mathlib
import DigitSums.D8RowResidual4

/-!
# D8-RES3, part 3: Proposition `pvcc-prop:hbot` (Proposition 6.29), the regime split

Paper: D8 (`central_without_the_note.tex`, md5 `9f926721…`), Proposition `pvcc-prop:hbot`
(line ~2184) and its proof: "Set `R := ⌊exp(L^{κ/2})⌋`, `P' := ⌊X^{0.55}⌋`, and `ϑ' := ϑ2^t`. By
Dirichlet's approximation theorem applied to `ϑ'`, there exist integers `b', r'` with
`1 ≤ r' ≤ P'`, `(b', r') = 1`, and `β' := ϑ' - b'/r'` satisfying `|β'| ≤ 1/(r'P')` … We
distinguish two regimes. Regime 1 (minor arcs of `ϑ'`: either `r' > R`, or `r' ≤ R` and
`|β'| > R/(r'(X/2^t))`) … Regime 2 (major arcs of `ϑ'`: `r' ≤ R` and `|β'| ≤ R/(r'(X/2^t))`)."

* `HbotRegime1 κ`, `HbotRegime2 κ` (named Props): the conclusion of the proposition on each
  regime, for the Dirichlet data `(b', r')`. The paper proves `≪ X L³R^{-1} + X exp(-⅓L^{κ/2})`
  on Regime 1 and `≪ X exp(-0.005 L^κ)` on Regime 2; both are stated here in the weaker common
  form `≤ C n exp(-¼L^{κ/2})`.
* `dirichlet_data`: Dirichlet's approximation theorem in the form used (Mathlib
  `Real.exists_rat_abs_sub_le_and_den_le`, reduced fraction).
* `propHbot_of_regimes : HbotRegime1 κ → HbotRegime2 κ → PropHbot κ` — Lean-checked.
* `WeylLemma` (named Prop): Lemma `pvcc-lem:weyl`, as printed (used in Regime 1).
-/

set_option autoImplicit false

namespace DigitSums.D8RowResidual5

open Finset Real DigitSums DigitSums.D8Coverage DigitSums.D8RowResidual

/-- The hypotheses of Proposition `pvcc-prop:hbot` on `(L, n, t)`. -/
def HbotHyp (κ : ℝ) (L n t : ℕ) : Prop :=
  InRange n L ∧ 0.26 * (L : ℝ) ≤ t ∧ (t : ℝ) ≤ 0.35 * L ∧
    (1 / 2 : ℝ) * (L : ℝ) ^ κ ≤ (Tj n L 0 ((t : ℝ) - 1) : ℝ)

/-- `R = ⌊exp(L^{κ/2})⌋`. -/
noncomputable def Rk (κ : ℝ) (L : ℕ) : ℕ := ⌊Real.exp ((L : ℝ) ^ (κ / 2))⌋₊

/-- `P' = ⌊X^{0.55}⌋`, `X = 2^L`. -/
noncomputable def Pp (L : ℕ) : ℕ := ⌊((2 : ℝ) ^ L) ^ (0.55 : ℝ)⌋₊

/-- The Dirichlet data of the proof: `1 ≤ r' ≤ P'`, `(b', r') = 1`, `|ϑ2^t - b'/r'| ≤ 1/(r'P')`. -/
def DirData (L t : ℕ) (ϑ : ℝ) (b : ℤ) (r : ℕ) : Prop :=
  1 ≤ r ∧ r ≤ Pp L ∧ b.natAbs.Coprime r ∧
    |ϑ * 2 ^ t - (b : ℝ) / r| ≤ 1 / ((r : ℝ) * Pp L)

/-- The major arcs of `ϑ' = ϑ2^t`: `r' ≤ R` and `|β'| ≤ R/(r'(X/2^t))`. -/
def Major (κ : ℝ) (L t : ℕ) (ϑ : ℝ) (b : ℤ) (r : ℕ) : Prop :=
  r ≤ Rk κ L ∧ |ϑ * 2 ^ t - (b : ℝ) / r| ≤ (Rk κ L : ℝ) / ((r : ℝ) * ((2 : ℝ) ^ L / 2 ^ t))

/-- **Not proved here (named gap): Regime 1 of the proof of Proposition `pvcc-prop:hbot`** (minor
arcs of `ϑ'`; Vaughan's identity at `U = V = ⌊X^{1/3}⌋`, type I with Lemma `pvcc-lem:weyl`, type II
with the truncated Perron formula and Cauchy–Schwarz). Stated in the weaker form
`≤ C n exp(-¼L^{κ/2})` (the paper: `≪ X exp(-⅓L^{κ/2})`). -/
def HbotRegime1 (κ : ℝ) : Prop :=
  ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n t : ℕ, HbotHyp κ L n t →
    ∀ (ϑ : ℝ) (b : ℤ) (r : ℕ), DirData L t ϑ b r → ¬ Major κ L t ϑ b r →
      ‖HbotSum n t ϑ‖ ≤ C * n * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2))

/-- **Not proved here (named gap): Regime 2 of the proof of Proposition `pvcc-prop:hbot`** (major
arcs of `ϑ'`; partial summation, the Chinese remainder split, Vaughan's identity at
`U = V = ⌊u^{1/3}⌋`, type I via Lemma `pvmb-lem:add_contract`, type II via the characters modulo
`2^k` and Lemma `lem:wg15-Q`). Stated in the weaker form `≤ C n exp(-¼L^{κ/2})` (the paper:
`≪ X exp(-0.005 L^κ)`). -/
def HbotRegime2 (κ : ℝ) : Prop :=
  ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n t : ℕ, HbotHyp κ L n t →
    ∀ (ϑ : ℝ) (b : ℤ) (r : ℕ), DirData L t ϑ b r → Major κ L t ϑ b r →
      ‖HbotSum n t ϑ‖ ≤ C * n * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2))

/-- **Not proved here (named gap): Lemma `pvcc-lem:weyl`** (D8 §6.4, "A sum of reciprocals of
distances"), as printed: "Let `ϑ ∈ ℝ`, let `b, r` be integers with `r ≥ 1`, `(b, r) = 1` and
`|ϑ - b/r| ≤ 2/r²`, and let `K ≥ 1` and `Y ≥ 1`. Then
`Σ_{k=1}^K min(Y, ‖ϑk‖^{-1}) ≪ KY/r + (K + r) log(r + 2)`, with an absolute implied constant."
(`‖·‖` the distance to the nearest integer. In Lean `0⁻¹ = 0`, so a term with `‖ϑk‖ = 0` is `0`
rather than `Y`; the printed lemma implies this form. Used in Regime 1; not used by the
assembly below.) -/
def WeylLemma : Prop :=
  ∃ C : ℝ, ∀ (ϑ : ℝ) (b : ℤ) (r K : ℕ) (Y : ℝ), 1 ≤ r → b.natAbs.Coprime r →
    |ϑ - (b : ℝ) / r| ≤ 2 / (r : ℝ) ^ 2 → 1 ≤ K → 1 ≤ Y →
    ∑ k ∈ Icc 1 K, min Y (|ϑ * k - round (ϑ * k)|)⁻¹ ≤
      C * (K * Y / r + (K + r) * Real.log (r + 2))

theorem Pp_pos (L : ℕ) : 1 ≤ Pp L := by
  unfold Pp
  rw [Nat.one_le_floor_iff]
  exact Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by norm_num)

/-- **Dirichlet's approximation theorem, in the form used in the proof of Proposition
`pvcc-prop:hbot`**: for every `ϑ` and `t` there are `b' ∈ ℤ`, `r' ∈ ℕ` with `1 ≤ r' ≤ P'`,
`(b', r') = 1` and `|ϑ2^t - b'/r'| ≤ 1/(r'P')`. -/
theorem dirichlet_data (L t : ℕ) (ϑ : ℝ) : ∃ (b : ℤ) (r : ℕ), DirData L t ϑ b r := by
  have hP := Pp_pos L
  obtain ⟨q, hq, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le (ϑ * 2 ^ t) (n := Pp L) (by omega)
  refine ⟨q.num, q.den, q.den_pos, hden, q.reduced, ?_⟩
  have hqd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hPr : (1 : ℝ) ≤ Pp L := by exact_mod_cast hP
  rw [show ((q.num : ℝ) / q.den) = (q : ℝ) by rw [Rat.cast_def]]
  refine hq.trans ?_
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

/-- **Proposition `pvcc-prop:hbot` from its two regimes** (`D8RowResidual.PropHbot κ`), via
Dirichlet's approximation theorem (`dirichlet_data`). -/
theorem propHbot_of_regimes {κ : ℝ} (h1 : HbotRegime1 κ) (h2 : HbotRegime2 κ) : PropHbot κ := by
  obtain ⟨C₁, L₁, h1⟩ := h1
  obtain ⟨C₂, L₂, h2⟩ := h2
  refine ⟨max C₁ C₂, max L₁ L₂, fun L hL n hn t ht1 ht2 hT ϑ => ?_⟩
  have hyp : HbotHyp κ L n t := ⟨hn, ht1, ht2, hT⟩
  obtain ⟨b, r, hd⟩ := dirichlet_data L t ϑ
  have hX : (0 : ℝ) ≤ n * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2)) := by positivity
  by_cases hM : Major κ L t ϑ b r
  · have := h2 L (le_of_max_le_right hL) n t hyp ϑ b r hd hM
    rw [mul_assoc] at this ⊢
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hX)
  · have := h1 L (le_of_max_le_left hL) n t hyp ϑ b r hd hM
    rw [mul_assoc] at this ⊢
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX)

/-- **Theorem 6.31's Row 5** from the two regimes of Proposition 6.29 (on `κ ∈ (0, 1/4]`). -/
theorem residual_of_regimes (hV : PublishedInputs.VinogradovDavenport)
    (h1 : ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 4 → HbotRegime1 κ)
    (h2 : ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 4 → HbotRegime2 κ) :
    ∀ κ : ℝ, 0 < κ → ∀ C₄ : ℝ, 0 < C₄ → ∀ C_IV : ℝ, 0 ≤ C_IV → Residual κ (C_IV + 1) C₄ :=
  D8RowResidual4.residual_of_hbot hV (fun κ hκ hκ' => propHbot_of_regimes (h1 κ hκ hκ') (h2 κ hκ hκ'))

end DigitSums.D8RowResidual5

#print axioms DigitSums.D8RowResidual5.dirichlet_data
#print axioms DigitSums.D8RowResidual5.propHbot_of_regimes
#print axioms DigitSums.D8RowResidual5.residual_of_regimes
