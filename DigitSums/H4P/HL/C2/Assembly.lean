import Mathlib
import DigitSums.H4P.SpecHL
import DigitSums.H4P.HL.C_N1
import DigitSums.H4P.HL.C2.Inputs
import DigitSums.H4P.HL.C2.Headline
import DigitSums.H4P.HL.C2.L2.L2_MRT

/-!
# `H4P.HL.C2.Assembly` — the top of the headline tree (proved, no `sorry`)

Implications between the frozen statements of `C2/Headline.lean`. None of them uses a `sorry`
theorem of `Headline.lean`: each takes the needed node statements as hypotheses. With them,
`thm:main-grh` (all parts except item (2)) is reduced to exactly two open nodes:
`Stmt.Reduction` (`thm:reduction`) and `Stmt.GrhL2` (`lem:grh-L2`).

Tree nodes (TREE.md): H0 = `mainGRH_of`, H0a = `smallDegree_of`, H0b = `ae_of_natural`
(+ `mainGRH_ae_of`), H0c = `natural_of_uniform` (+ `mainGRH_natural_of`,
`smallDegree_natural_of`), H0e = `hlMoment_of_uniform` (bridge to `SpecHL.HLMoment`).
-/

open Filter Finset Topology
open H4P.SpecHL

namespace H4P.HL.C2

/-- `momentHL ≥ 0`. -/
lemma momentHL_nonneg (d : ℕ) (s X : ℝ) (H : ℕ) : 0 ≤ momentHL d s X H := by
  unfold momentHL avgPow
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg (fun h _ => Real.rpow_nonneg (abs_nonneg _) _)

/-- **H0e.** The uniform reading implies the convergence along every admissible scale
function (SpecHL's reading R1). -/
theorem hlMoment_of_uniform {d : ℕ} {η s : ℝ} (h : HLUniform d η s) : HLMoment d η s := by
  intro H hH
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε / 2) (by linarith), hH] with X hX hHX
  have h1 := hX (H X) hHX.1 hHX.2
  have h0 := momentHL_nonneg d s X (H X)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  linarith

/-- **H0c.** If `eq:HL-moment` holds uniformly for some `η < 1/d`, it holds at the natural
scale `H = ⌊X^{1/d}⌋` (via Duet C's N1). -/
theorem natural_of_uniform {d : ℕ} (hd : 1 ≤ d) {η s : ℝ} (hη : η < 1 / (d : ℝ))
    (h : HLUniform d η s) : NaturalScaleHL d d s :=
  hlMoment_of_uniform h _ (DigitSums.H4P.HL.C.natural_scale_admissible d hd η hη)

/-- Markov's inequality for the exceptional set: `ε · #exc ≤ H · momentHL d 1 X H`. -/
lemma card_filter_le (d : ℕ) (ε X : ℝ) (H : ℕ) :
    ε * ((Icc 1 H).filter (fun h => ε < |T d X h / X - Sd d h|)).card
      ≤ (H : ℝ) * momentHL d 1 X H := by
  set g : ℕ → ℝ := fun h => T d X h / X - Sd d h
  have hsum : (H : ℝ) * momentHL d 1 X H = ∑ h ∈ Icc 1 H, |g h| := by
    unfold momentHL avgPow
    simp only [Real.rpow_one]
    rcases eq_or_ne H 0 with rfl | hH
    · simp
    · have : (H : ℝ) ≠ 0 := by exact_mod_cast hH
      field_simp
      rfl
  rw [hsum]
  calc ε * (((Icc 1 H).filter (fun h => ε < |g h|)).card : ℝ)
      = ∑ _h ∈ (Icc 1 H).filter (fun h => ε < |g h|), ε := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ h ∈ (Icc 1 H).filter (fun h => ε < |g h|), |g h| :=
        Finset.sum_le_sum (fun h hh => le_of_lt (Finset.mem_filter.1 hh).2)
    _ ≤ ∑ h ∈ Icc 1 H, |g h| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => abs_nonneg _)

/-- **H0b.** The natural-scale first moment gives the density form ("all `h ≤ X^{1/d}`
outside `o(X^{1/d})` exceptions"). -/
theorem ae_of_natural {d : ℕ} (h : NaturalScaleHL d d 1) : AlmostAllSteps d := by
  intro ε hε
  have hup : Tendsto (fun X : ℝ => momentHL d 1 X ⌊X ^ (1 / (d : ℝ))⌋₊ / ε) atTop (𝓝 0) := by
    simpa using h.div_const ε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    unfold excCount
    exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hX.le _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    set Y : ℝ := X ^ (1 / (d : ℝ))
    have hY : 0 < Y := Real.rpow_pos_of_pos hX _
    set H : ℕ := ⌊Y⌋₊
    have hHY : (H : ℝ) ≤ Y := Nat.floor_le hY.le
    have hm := momentHL_nonneg d 1 X H
    have hc := card_filter_le d ε X H
    unfold excCount
    rw [div_le_div_iff₀ hY hε]
    calc ((((Icc 1 H).filter (fun h => ε < |T d X h / X - Sd d h|)).card : ℕ) : ℝ) * ε
        = ε * (((Icc 1 H).filter (fun h => ε < |T d X h / X - Sd d h|)).card : ℝ) := by ring
      _ ≤ (H : ℝ) * momentHL d 1 X H := hc
      _ ≤ Y * momentHL d 1 X H := mul_le_mul_of_nonneg_right hHY hm
      _ = momentHL d 1 X H * Y := by ring

/-- **H0.** `thm:main-grh` from `thm:reduction` and `lem:grh-L2` (`θ = 0`). -/
theorem mainGRH_of (hR : Stmt.Reduction) (hL : Stmt.GrhL2) : Stmt.MainGRH := by
  intro hGRH d hd η hη0 hη s hs
  exact hR 0 le_rfl (by norm_num) (hL hGRH) d hd η hη0 hη s hs

/-- **H0a.** Item (1) from `thm:reduction` and Duet B's `MRT19 Prop 3.4 ⇒ AllCenterL2 (8/33)`. -/
theorem smallDegree_of (hR : Stmt.Reduction) : Stmt.SmallDegree := by
  intro hMRT d hd _ η hη0 hη s hs
  exact hR (8 / 33) (by norm_num) (by norm_num) (L2.allCenterL2_of_MRT hMRT) d hd η hη0 hη s hs

/-- **H0c (GRH).** The natural scale under GRH. -/
theorem mainGRH_natural_of (hM : Stmt.MainGRH) : Stmt.MainGRH_natural := by
  intro hGRH d hd s hs
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hlt : 1 / (2 * (d : ℝ)) < 1 / (d : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hd0]; linarith
  exact natural_of_uniform (by omega) hlt
    (hM hGRH d hd _ (by positivity) hlt.le s hs)

/-- **H0c (item (1)).** The natural scale for `2 ≤ d ≤ 4` with no GRH input. -/
theorem smallDegree_natural_of (hS : Stmt.SmallDegree) : Stmt.SmallDegree_natural := by
  intro hMRT d hd hd4 s hs
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h4 : (1 : ℝ) / 4 ≤ 1 / (d : ℝ) :=
    one_div_le_one_div_of_le hd0 (by exact_mod_cast hd4)
  set η : ℝ := (8 / 33 + 1 / (d : ℝ)) / 2
  have hlt : η < 1 / (d : ℝ) := by simp only [η]; linarith
  exact natural_of_uniform (by omega) hlt
    (hS hMRT d hd hd4 η (by simp only [η]; linarith) hlt.le s hs)

/-- **H0b (GRH).** The density form under GRH. -/
theorem mainGRH_ae_of (hN : Stmt.MainGRH_natural) : Stmt.MainGRH_ae := by
  intro hGRH d hd
  exact ae_of_natural (hN hGRH d hd 1 le_rfl)

/-- **Headline assembly.** `thm:reduction` + `lem:grh-L2` give every proved-reducible part of
`thm:main-grh`: the main display, the natural scale, the density form and item (1). -/
theorem headline_of (hR : Stmt.Reduction) (hL : Stmt.GrhL2) :
    Stmt.MainGRH ∧ Stmt.MainGRH_natural ∧ Stmt.MainGRH_ae ∧ Stmt.SmallDegree ∧
      Stmt.SmallDegree_natural := by
  have hM := mainGRH_of hR hL
  have hN := mainGRH_natural_of hM
  have hS := smallDegree_of hR
  exact ⟨hM, hN, mainGRH_ae_of hN, hS, smallDegree_natural_of hS⟩

end H4P.HL.C2
