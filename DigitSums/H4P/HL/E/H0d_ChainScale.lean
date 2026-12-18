import DigitSums.H4P.HL.D.R16_Assembly

/-!
# Node H0d.3 (Duet E seat): the bottom-up chain at one scale `H = H(X)`

Paper: v7.3 (`notes/duet/out/D/h4-v7.2/H4-final-v7.3.tex`), Section 3 (`sec:bottom-up`): the
reduction to `L²(h)` (Hölder + Selberg's upper sieve), the bottom-up telescoping, the base term
(Siegel–Walfisz), the singular-series tail and the `W`-trick step. These are D's/C3's
`R1_ReduceToL2.hlUniform_of_two`, `R4_Telescope.bottomUp_reduction_ptwise`,
`D/R2_BaseTerm.baseTerm`, `D/R16_Assembly.hsing_of_tendsto`, `R5_WTrickBU.stepBU_of_Vbu_goal`,
all stated uniformly in `X^η ≤ H ≤ X^{1/d}`. Their proofs are pointwise in `H`; this file restates
them at a single scale `H = H(X)` (any `H` admissible for some `η > 0`, in particular
`H = ⌊X^{1/d}⌋`), so that a step `k` known only at that scale can be used.

Main results:
* `step_ptwise` / `stepScale` — the `W`-trick step at one scale (copy of `stepBU_of_Vbu_goal`).
* `l2_at_scale` — `momentHL d 2 X (H X) → 0` from Siegel–Walfisz and, for every `k ∈ [1, d]`,
  `max_{(b,r) adm} Ṽ^bu_k(X; b, r, w(X)) → 0` at the scale `H(X)`.
* `hls_at_scale` — `L² → L^s` at one scale (copy of `hlUniform_of_two`), Selberg's upper sieve.
-/

open Finset Filter Topology Real
open H4P.SpecHL H4P.HL2a H4P.HL.C3

namespace H4P.HL.E.H0d

/-- A nonnegative `m` with `m ≤ ε` eventually for every `ε > 0` tends to `0`. -/
theorem tendsto_zero_of_eventually_le {m : ℝ → ℝ} (h0 : ∀ X, 0 ≤ m X)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, m X ≤ ε) : Tendsto m atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε)] with X hX
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 X)]
  linarith

theorem eventually_le_of_tendsto_zero {m : ℝ → ℝ} (h : Tendsto m atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, m X ≤ ε :=
  fun ε hε => h.eventually (ge_mem_nhds hε)

/-- **The `W`-trick step at one `(X, H)`** (the body of `R5BU.stepBU_of_Vbu_goal`):
`H⁻¹ ∑_h |S_{d,k} - S_{d,k+1}|² ≤ C_d · max_{(b,r) adm} Ṽ^bu_k + errBound`. -/
theorem step_ptwise (d k w : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) {η : ℝ} (hη : 0 < η) (X : ℝ) (H : ℕ)
    (hX1 : 1 ≤ X) (hWX : (primorial w : ℝ) ≤ Real.log (4 * X)) (hlX : Real.log (4 * X) ≤ X)
    (hlη : Real.log (4 * X) ≤ X ^ η) (hH1 : X ^ η ≤ (H : ℝ))
    (hH2 : (H : ℝ) ≤ X ^ (1 / (d : ℝ))) :
    avgPow H 2 (fun h => C3.R5BU.SdkBU d k w X h - C3.R5BU.SdkBU d (k + 1) w X h) ≤
      CS d * C3.R5BU.VmaxAllBU d k w X H + errBound d d η X := by
  have hd : d ≠ 0 := by omega
  have hHd : (H : ℝ) ^ d ≤ X := by
    have h0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
    calc (H : ℝ) ^ d ≤ (X ^ (1 / (d : ℝ))) ^ d := pow_le_pow_left₀ h0 hH2 d
      _ = X := by rw [one_div]; exact Real.rpow_inv_natCast_pow (by linarith) hd
  have hHnat : 1 ≤ H := by exact_mod_cast (Real.one_le_rpow hX1 hη.le).trans hH1
  have hWH : primorial w ≤ H := by exact_mod_cast hWX.trans (hlη.trans hH1)
  rw [avgPow_two_eq]
  refine (C3.R5BU.wtrickBU_to_goal d k w hk hkd X H (hWX.trans hlX) hHnat hHd hWH).trans ?_
  have h0 := errW_le_errBound d d w hη hX1 H hWX hH1
  linarith

/-- **The `W`-trick step at one scale `H(X)`** (`stepBU_of_Vbu_goal` with the range replaced by
the single scale `H(X)`, admissible for `η > 0`). -/
theorem stepScale (d k : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) {η : ℝ} (hη : 0 < η)
    (Hs : ℝ → ℕ) (hadm : AdmissibleScale d η Hs)
    (w : ℝ → ℕ) (hW : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log (4 * X))
    (hgoal : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, C3.R5BU.VmaxAllBU d k (w X) X (Hs X) ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      avgPow (Hs X) 2
        (fun h => C3.R5BU.SdkBU d k (w X) X h - C3.R5BU.SdkBU d (k + 1) (w X) X h) ≤ ε := by
  intro ε hε
  have hC := CS_nonneg d
  have hε' : 0 < ε / (2 * (CS d + 1)) := by positivity
  have herr := (errBound_tendsto d d hη).eventually (gt_mem_nhds (half_pos hε))
  have hlogX : ∀ᶠ X : ℝ in atTop, Real.log (4 * X) ≤ X := by
    filter_upwards [log4X_le_rpow (η := 1) one_pos] with X hX
    rwa [Real.rpow_one] at hX
  filter_upwards [hgoal _ hε', herr, hW, hlogX, log4X_le_rpow hη, eventually_ge_atTop (1 : ℝ),
    hadm] with X hV he hWX hlX hlη hX1 hHX
  have hp := step_ptwise d k (w X) hk hkd hη X (Hs X) hX1 hWX hlX hlη hHX.1 hHX.2
  have h1 : CS d * C3.R5BU.VmaxAllBU d k (w X) X (Hs X) ≤ CS d * (ε / (2 * (CS d + 1))) :=
    mul_le_mul_of_nonneg_left hV hC
  have h2 : CS d * (ε / (2 * (CS d + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

/-- **`L²` at one scale** (R4 + R2 + R3 + R5 at the scale `H(X)`): with Siegel–Walfisz, a slowly
growing `w(X)` (`w → ∞`, `W(X) ≤ log X`) and, for every `k ∈ [1, d]`,
`max_{(b,r) adm} Ṽ^bu_k(X; b, r, w(X)) → 0` at `H = H(X)`, the second moment
`H^{-1} ∑_{h ≤ H} |T_d(X;h)/X − 𝔖_d(h)|² → 0` at `H = H(X)`. -/
theorem l2_at_scale (hSW : H4P.HL.D.Inputs.SiegelWalfisz) (d : ℕ) (hd : 2 ≤ d) {η : ℝ}
    (hη : 0 < η) (Hs : ℝ → ℕ) (hadm : AdmissibleScale d η Hs) (w : ℝ → ℕ)
    (hw : Tendsto w atTop atTop) (hW : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X)
    (hV : ∀ k ∈ Icc 1 d, ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      C3.R5BU.VmaxAllBU d k (w X) X (Hs X) ≤ ε) :
    Tendsto (fun X => momentHL d 2 X (Hs X)) atTop (𝓝 0) := by
  refine tendsto_zero_of_eventually_le (fun X => H4P.HL.C2.momentHL_nonneg d 2 X (Hs X)) ?_
  intro ε hε
  show ∀ᶠ X : ℝ in atTop, momentHL d 2 X (Hs X) ≤ ε
  set n : ℝ := ((Icc 1 d).card : ℝ) + 2 with hn
  have hnpos : 0 < n := by positivity
  set δ : ℝ := ε / n ^ 2 with hδ
  have hδpos : 0 < δ := by positivity
  have hW4 : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log (4 * X) := by
    filter_upwards [hW, eventually_gt_atTop (0 : ℝ)] with X hX hX0
    exact hX.trans (Real.log_le_log hX0 (by linarith))
  -- (i) the base term (R2, Siegel–Walfisz), pointwise in `h`
  have hbase := H4P.HL.D.baseTerm hSW d w hW (Real.sqrt δ) (Real.sqrt_pos.2 hδpos)
  -- (ii) the singular-series tail (R3), uniform in `X^η ≤ H ≤ X^{1/d}`
  have hsing := H4P.HL.D.hsing_of_tendsto d (by omega) η hη w hw δ hδpos
  -- (iii) the steps `k = 1, …, d` (R5) at the scale `H(X)`
  have hstep : ∀ᶠ X : ℝ in atTop, ∀ k ∈ Icc 1 d,
      avgPow (Hs X) 2 (fun h => Sdk d k (w X) X h - Sdk d (k + 1) (w X) X h) ≤ δ := by
    refine (Finset.eventually_all _).2 fun k hk => ?_
    have hk' := mem_Icc.1 hk
    exact stepScale d k hk'.1 hk'.2 hη Hs hadm w hW4 (hV k hk) δ hδpos
  filter_upwards [hbase, hsing, hstep, hadm] with X hbX hsX hstX hHX
  have hdec : (fun h => T d X h / X - Sd d h) =
      (fun h => Sdk d (d + 1) (w X) X h - SdTrunc d (w X) h) +
        (fun h => SdTrunc d (w X) h - Sd d h) +
          ∑ k ∈ Icc 1 d, (fun h => Sdk d k (w X) X h - Sdk d (k + 1) (w X) X h) := by
    funext h
    simp only [Pi.add_apply, Finset.sum_apply]
    exact bottomUp_decomp d (w X) X h
  have ha : avgPow (Hs X) 2 (fun h => Sdk d (d + 1) (w X) X h - SdTrunc d (w X) h) ≤ δ := by
    calc avgPow (Hs X) 2 (fun h => Sdk d (d + 1) (w X) X h - SdTrunc d (w X) h)
        ≤ Real.sqrt δ ^ 2 := avgPow_two_le_of_abs_le (Hs X) _ _ fun h _ => hbX h
      _ = δ := Real.sq_sqrt hδpos.le
  have hb : avgPow (Hs X) 2 (fun h => SdTrunc d (w X) h - Sd d h) ≤ δ :=
    hsX (Hs X) hHX.1 hHX.2
  have hall := avgPow_le_of_decomp (Hs X) (fun h => T d X h / X - Sd d h)
    (fun h => Sdk d (d + 1) (w X) X h - SdTrunc d (w X) h)
    (fun h => SdTrunc d (w X) h - Sd d h) (Icc 1 d)
    (fun k h => Sdk d k (w X) X h - Sdk d (k + 1) (w X) X h) hdec δ hδpos.le ha hb hstX
  calc momentHL d 2 X (Hs X) = avgPow (Hs X) 2 (fun h => T d X h / X - Sd d h) := rfl
    _ ≤ n ^ 2 * δ := hall
    _ = ε := by rw [hδ]; field_simp

/-- **`L² → L^s` at one scale** (R1 at the scale `H(X)`; the proof of `hlUniform_of_two`):
with Selberg's upper sieve, `momentHL d 2 X (H X) → 0` gives `momentHL d s X (H X) → 0` for every
`s ≥ 1`. -/
theorem hls_at_scale (d : ℕ) {η : ℝ} (hη : 0 < η) (hsieve : C3.Inputs.SelbergUpperSieve d)
    (Hs : ℝ → ℕ) (hadm : AdmissibleScale d η Hs)
    (h2 : Tendsto (fun X => momentHL d 2 X (Hs X)) atTop (𝓝 0)) (s : ℝ) (hs : 1 ≤ s) :
    Tendsto (fun X => momentHL d s X (Hs X)) atTop (𝓝 0) := by
  refine tendsto_zero_of_eventually_le (fun X => H4P.HL.C2.momentHL_nonneg d s X (Hs X)) ?_
  intro ε hε
  show ∀ᶠ X : ℝ in atTop, momentHL d s X (Hs X) ≤ ε
  have h2' := eventually_le_of_tendsto_zero h2
  rcases le_or_gt s 2 with hs2 | hs2
  · have hε' : 0 < ε ^ (2 / s) := rpow_pos_of_pos hε _
    filter_upwards [h2' _ hε'] with X hA
    have hA' : avgPow (Hs X) 2 (fun h => T d X h / X - Sd d h) ≤ ε ^ (2 / s) := hA
    show avgPow (Hs X) s (fun h => T d X h / X - Sd d h) ≤ ε
    calc avgPow (Hs X) s (fun h => T d X h / X - Sd d h)
        ≤ avgPow (Hs X) 2 (fun h => T d X h / X - Sd d h) ^ (s / 2) :=
          H4P.HL2b.avgPow_le_two (Hs X) s (by linarith) hs2 _
      _ ≤ (ε ^ (2 / s)) ^ (s / 2) :=
          rpow_le_rpow (H4P.HL2b.avgPow_nonneg _ _ _) hA' (by positivity)
      _ = ε := by
          rw [← rpow_mul hε.le, show 2 / s * (s / 2) = 1 by field_simp, rpow_one]
  · obtain ⟨B, hB⟩ := moment_bound d η hη hsieve (2 * s - 2) (by linarith)
    set B' := max B 1 with hB'def
    have hB'pos : 0 < B' := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hε' : 0 < ε ^ 2 / B' := by positivity
    filter_upwards [h2' _ hε', hB, hadm] with X hA hXB hHX
    have hA' : avgPow (Hs X) 2 (fun h => T d X h / X - Sd d h) ≤ ε ^ 2 / B' := hA
    have hBB : avgPow (Hs X) (2 * s - 2) (fun h => T d X h / X - Sd d h) ≤ B :=
      hXB (Hs X) hHX.1 hHX.2
    show avgPow (Hs X) s (fun h => T d X h / X - Sd d h) ≤ ε
    calc avgPow (Hs X) s (fun h => T d X h / X - Sd d h)
        ≤ √(avgPow (Hs X) 2 (fun h => T d X h / X - Sd d h))
            * √(avgPow (Hs X) (2 * s - 2) (fun h => T d X h / X - Sd d h)) :=
          H4P.HL2b.holder_step_sqrt (Hs X) s (by linarith) _
      _ ≤ √(ε ^ 2 / B') * √B' :=
          mul_le_mul (sqrt_le_sqrt hA') (sqrt_le_sqrt (hBB.trans (le_max_left _ _)))
            (sqrt_nonneg _) (sqrt_nonneg _)
      _ = ε := by
          rw [← sqrt_mul hε'.le, div_mul_cancel₀ _ hB'pos.ne', sqrt_sq hε.le]

end H4P.HL.E.H0d
