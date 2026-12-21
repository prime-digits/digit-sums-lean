import DigitSums.H4P.SpecD5.AppM

/-!
# `cor:quad-type2-short` (Paper 4 App. M): the exponent bookkeeping of its proof

Pure real arithmetic of the parameter choices in the proof of `Spec_cor_quad_type2_short`
(v8.1.1 l.2053–2150). No analytic input. Hypotheses on `κ_auto` (`≤ 1`) and `α_comp` (`≤ 1`)
are explicit; numerically `κ_auto ≤ 0.18` for `b ∈ {2,3,6,10}` (check_params.py).
-/

namespace H4P.SpecD5.ShortArith

/-- (a) first bullet: `Δ_* > 0`, `δ_Q > 0`. -/
theorem a1_pos (νN β : ℝ) (hν : 0 < νN) (hβ : (5 + νN) / 6 < β) :
    0 < 6 * β - 5 - νN ∧ 0 < min ((6 * β - 5 - νN) / 20) (νN / 10) := by
  refine ⟨by linarith, lt_min (by linarith) (by linarith)⟩

/-- (a) first bullet, `Q₂^{true}` margin: `(5β-4-ν_N) - (δ_S+δ_Q+δ_R) ≥ Δ_*/4` (with `δ_R = 4δ_Q`). -/
theorem a1_Q2_margin (νN β : ℝ) :
    let Δs := 6 * β - 5 - νN
    let δS := (1 - β) + Δs / 2
    let δQ := min (Δs / 20) (νN / 10)
    Δs / 4 ≤ (5 * β - 4 - νN) - (δS + δQ + 4 * δQ) := by
  intro Δs δS δQ
  have : δQ ≤ Δs / 20 := min_le_left _ _
  simp only [Δs, δS] at *
  linarith

/-- (a) first bullet: `ν/L = β - ν_N - δ_S = (3-2β-ν_N)/2`. -/
theorem a1_nu_over_L (νN β : ℝ) :
    let Δs := 6 * β - 5 - νN
    let δS := (1 - β) + Δs / 2
    β - νN - δS = (3 - 2 * β - νN) / 2 := by
  intro Δs δS; simp only [Δs, δS]; ring

/-- (a) first bullet: `S ≍ X^{δ_S}` exceeds `d_s ≪ X^{1-β+5δ_Q}` by `X^{Δ_*/4}`. -/
theorem a1_S_margin (νN β : ℝ) :
    let Δs := 6 * β - 5 - νN
    let δS := (1 - β) + Δs / 2
    let δQ := min (Δs / 20) (νN / 10)
    Δs / 4 ≤ δS - (1 - β + 5 * δQ) := by
  intro Δs δS δQ
  have : δQ ≤ Δs / 20 := min_le_left _ _
  simp only [Δs, δS] at *
  linarith

/-- (a) first bullet: `5δ_Q ≤ ν_N/2`, hence `1-β+5δ_Q < (3/2)ν_N < 2ν_N` when `β > 1-ν_N`. -/
theorem a1_W1 (νN β : ℝ) (hν : 0 < νN) (hβ : 1 - νN < β) :
    let Δs := 6 * β - 5 - νN
    let δQ := min (Δs / 20) (νN / 10)
    5 * δQ ≤ νN / 2 ∧ 1 - β + 5 * δQ < 3 / 2 * νN ∧ 3 / 2 * νN < 2 * νN := by
  intro Δs δQ
  have : δQ ≤ νN / 10 := min_le_right _ _
  refine ⟨by linarith, by linarith, by linarith⟩

/-- (a) second bullet. `δ_Q = δ_S > 0`; `6δ_Q ≤ (5β-4-ν_N)/2` (Zone 2); the `b^W ∣ a b^ν y_i`
condition `α_comp(β-ν_N-δ_S) > 1-β+5δ_Q` (needs `α_comp ≤ 1`); and `2ν_N > 1-β+5δ_Q`. -/
theorem a2_params (νN β ac : ℝ) (hβ : 1 - νN < β) (hβ4 : (4 + νN) / 5 < β)
    (hβ1 : β ≤ 1) (hac1 : ac ≤ 1) (hac : (1 - β) / (β - νN) < ac) (hνβ : νN < β) :
    let δQ := min (min ((5 * β - 4 - νN) / 12) ((2 * νN - (1 - β)) / 12))
                  ((ac * (β - νN) - (1 - β)) / 12)
    0 < δQ ∧ 6 * δQ ≤ (5 * β - 4 - νN) / 2 ∧
      1 - β + 5 * δQ < ac * (β - νN - δQ) ∧ 1 - β + 5 * δQ < 2 * νN := by
  intro δQ
  have hpos : 0 < β - νN := by linarith
  have h1 : 1 - β < ac * (β - νN) := by
    have := (div_lt_iff₀ hpos).1 hac; linarith
  have e1 : δQ ≤ (5 * β - 4 - νN) / 12 := le_trans (min_le_left _ _) (min_le_left _ _)
  have e2 : δQ ≤ (2 * νN - (1 - β)) / 12 := le_trans (min_le_left _ _) (min_le_right _ _)
  have e3 : δQ ≤ (ac * (β - νN) - (1 - β)) / 12 := min_le_right _ _
  have hd : 0 < δQ := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  refine ⟨hd, by linarith, ?_, by linarith⟩
  have hac0 : 0 < ac := by
    by_contra h
    have h' : ac ≤ 0 := not_lt.1 h
    have : ac * (β - νN) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h' hpos.le
    linarith
  have : ac * δQ ≤ δQ := by nlinarith
  nlinarith

/-- (b): `δ_S > 0`; `Q₂` margin `(2β-1-ν_N) - (δ_S+δ_Q+δ_R) > 0`, `5δ_Q < δ_S` and the Zone-1 saving
`½κ(δ_S-5δ_Q) - 10δ_Q ≥ κδ_S/52`, for `0 < κ ≤ 1` (`κ = κ_auto`). -/
theorem b_params (νN β κ : ℝ) (hβ : (1 + νN) / 2 < β) (hνβ : νN < β)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    let δS := min ((2 * β - 1 - νN) / 2) ((β - νN) / 2)
    let δQ := κ / 26 * δS
    0 < δS ∧ 0 < (2 * β - 1 - νN) - (δS + δQ + 4 * δQ) ∧ 5 * δQ < δS ∧
      κ * δS / 52 ≤ 1 / 2 * κ * (δS - 5 * δQ) - 10 * δQ := by
  intro δS δQ
  have hS1 : δS ≤ (2 * β - 1 - νN) / 2 := min_le_left _ _
  have hS : 0 < δS := lt_min (by linarith) (by linarith)
  refine ⟨hS, ?_, ?_, ?_⟩
  · have : δQ ≤ δS / 26 := by simp only [δQ]; nlinarith
    linarith
  · have : δQ ≤ δS / 26 := by simp only [δQ]; nlinarith
    linarith
  · simp only [δQ]
    have : 0 ≤ κ * δS := by positivity
    nlinarith

end H4P.SpecD5.ShortArith
