import DigitSums.H4P.HL.E.H0d_Children
import DigitSums.H4P.HL.E.R13_ParsevalSharp

/-!
# Node H0d.5a (Duet E seat): R13's two arc children over a general range of `H`

Status: **DRAFT** (written, not compiled: `/home/claude/gate/READY` was absent).

Paper: v7.3 (`notes/duet/out/D/h4-v7.2/H4-final-v7.3.tex`), `lem:parseval-sharp`, statement
l.260–267, proof l.269–292.

E's R13 file (`R13_ParsevalSharp.lean`) splits D's all-`y` R13 (`D.R13.PairCorrMS`) into two
open analytic children, `MinorArcBound` (R13.5, l.279–286) and `MajorArcBound` (R13.6,
l.287–292), both "for large `X`, uniformly in `X^η ≤ H ≤ X^{1/d}`" (`D.R15.EvU`). Node H0d needs
R13 at the natural scale `H = ⌊X^{1/d}⌋` only (`H0d_Children.PairCorrMSG … (NatRg d)`). This file
restates the two arc children over a general range predicate `Rg` (bodies copied verbatim,
`EvU ↦ EvUG`), with:

* `UniRg d η` — the uniform range `X^η ≤ H ≤ X^{1/d}`; `evU_of_evUG_uni` (`EvUG … (UniRg d η) = EvU`
  up to reassociating `∧`), so the uniform children are the case `Rg = UniRg d η`;
* `minorArcBoundG_of`, `majorArcBoundG_of`, `minorArcBound_of_G` — the bridges;
* `pairCorrMSG_of_arcsG` — E's R13.7 assembly (`R13.pairCorrMS_of_arcs`) over any range (the
  same proof: it is pointwise in `(X, H, b, r)`; this is assembly only, no analytic step);
* `pairCorrMS_of_arcs'` — E's uniform `pairCorrMS_of_arcs` recovered as the case `UniRg`, so the
  assembly has a single source from now on.

No new Inputs; everything here is elementary.
-/

open Finset MeasureTheory Filter Topology Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3
open H4P.HL.E.R13 (Fsq Kq majP psiT_eq_integral split_le continuous_Fsq Fsq_nonneg Fsq_le
  continuous_Kq Kq_nonneg Kq_le_one Kq_neg measurableSet_majP integral_Fsq sum_fZ_sq_le tail_le
  shift_bound)

namespace H4P.HL.E.H0d5

open H4P.HL.E.H0d (ValidG EvUG evUG_of_evU PairCorrMSG)

/-! ## The uniform range as a range predicate -/

/-- The uniform range `X^η ≤ H ≤ X^{1/d}` of `thm:reduction` (D's `R15.Valid`, first two parts). -/
def UniRg (d : ℕ) (η : ℝ) : ℝ → ℕ → Prop :=
  fun X H => X ^ η ≤ (H : ℝ) ∧ (H : ℝ) ≤ X ^ (1 / (d : ℝ))

theorem uniRg_in_range (d : ℕ) (η : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ H : ℕ, UniRg d η X H → X ^ η ≤ (H : ℝ) ∧ (H : ℝ) ≤ X ^ (1 / (d : ℝ)) := by
  filter_upwards with X H hH
  exact hH

/-- The range form at `Rg = UniRg d η` is D's uniform form. -/
theorem evU_of_evUG_uni {d : ℕ} {η : ℝ} {w : ℝ → ℕ} {P : ℝ → ℕ → ℕ → ℕ → Prop}
    (h : EvUG d (UniRg d η) w P) : H4P.HL.D.R15.EvU d η w P := by
  filter_upwards [h] with X hX
  rintro H b r ⟨h1, h2, hp⟩
  exact hX H b r ⟨⟨h1, h2⟩, hp⟩

/-! ## The two arc children over a range (bodies copied from `E/R13_ParsevalSharp.lean`) -/

/-- E's `R13.MinorArcBound` (R13.5, l.279–286) over the range `Rg`: for every `Q, B, A` there
are `b_arc, D_arc > 0` such that eventually, uniformly in `H` with `Rg X H`, admissible `(b, r)`,
`q' ≤ Q`, `b' ≤ B` and the shift `γ`,
`∫₀¹ 1_{𝔪'}(x) |f̂(x)|² K_{q'W^{b'},L₀}(x - γ) dx ≤ X' / (log X)^A`. -/
def MinorArcBoundG (K : KappaData) (κ : ℝ) (d k : ℕ) (Rg : ℝ → ℕ → Prop) (w : ℝ → ℕ) : Prop :=
  ∀ Q B A : ℕ, ∃ ba Da : ℝ, 0 < ba ∧ 0 < Da ∧ EvUG d Rg w fun X H b r =>
    ∀ q' ∈ Icc 1 Q, ∀ b' ∈ Icc 1 B, ∀ γ : ℝ,
      ∫ x in (0 : ℝ)..1,
        (majP X (H4P.HL.D.R15.Xp (w X) X) ba Da)ᶜ.indicator
            (Fsq (H4P.HL.D.R13.Sf d (w X) X) (H4P.HL.D.R15.fZ d k (w X) b r X)) x *
          Kq (q' * primorial (w X) ^ b') (H4P.HL.D.R15.L0 K κ k (w X) H) (x - γ) ≤
        H4P.HL.D.R15.Xp (w X) X / Real.log X ^ A

/-- E's `R13.MajorArcBound` (R13.6, l.287–292) over the range `Rg`. -/
def MajorArcBoundG (K : KappaData) (κ : ℝ) (d k : ℕ) (Rg : ℝ → ℕ → Prop) (w : ℝ → ℕ) : Prop :=
  ∀ ba Da : ℝ, 0 < ba → 0 < Da → ∀ Q B : ℕ, ∀ ε : ℝ, 0 < ε → EvUG d Rg w fun X H b r =>
    ∀ q' ∈ Icc 1 Q, ∀ b' ∈ Icc 1 B,
      (∫ α in (0 : ℝ)..1, ∫ β in (0 : ℝ)..1,
        (majP X (H4P.HL.D.R15.Xp (w X) X) ba Da).indicator
            (Fsq (H4P.HL.D.R13.Sf d (w X) X) (H4P.HL.D.R15.fZ d k (w X) b r X)) α *
          (majP X (H4P.HL.D.R15.Xp (w X) X) ba Da).indicator
            (Fsq (H4P.HL.D.R13.Sf d (w X) X) (H4P.HL.D.R15.fZ d k (w X) b r X)) β *
          Kq (q' * primorial (w X) ^ b') (H4P.HL.D.R15.L0 K κ k (w X) H) (β - α)) ≤
        ε * H4P.HL.D.R15.Xp (w X) X ^ 2

/-! ## Bridges -/

section Bridges

variable {d k : ℕ} {η : ℝ} {Rg : ℝ → ℕ → Prop} {w : ℝ → ℕ}

/-- D/E's uniform minor-arc child gives the range form when `Rg ⊆ [X^η, X^{1/d}]` eventually. -/
theorem minorArcBoundG_of
    (hRg : ∀ᶠ X : ℝ in atTop, ∀ H : ℕ, Rg X H → X ^ η ≤ (H : ℝ) ∧ (H : ℝ) ≤ X ^ (1 / (d : ℝ)))
    (K : KappaData) (κ : ℝ) (h : H4P.HL.E.R13.MinorArcBound K κ d k η w) :
    MinorArcBoundG K κ d k Rg w := by
  intro Q B A
  obtain ⟨ba, Da, hba, hDa, hev⟩ := h Q B A
  exact ⟨ba, Da, hba, hDa, evUG_of_evU hRg hev⟩

/-- E's uniform major-arc child gives the range form when `Rg ⊆ [X^η, X^{1/d}]` eventually. -/
theorem majorArcBoundG_of
    (hRg : ∀ᶠ X : ℝ in atTop, ∀ H : ℕ, Rg X H → X ^ η ≤ (H : ℝ) ∧ (H : ℝ) ≤ X ^ (1 / (d : ℝ)))
    (K : KappaData) (κ : ℝ) (h : H4P.HL.E.R13.MajorArcBound K κ d k η w) :
    MajorArcBoundG K κ d k Rg w :=
  fun ba Da hba hDa Q B ε hε => evUG_of_evU hRg (h ba Da hba hDa Q B ε hε)

/-- The range form at `UniRg d η` is E's uniform minor-arc child. -/
theorem minorArcBound_of_G (K : KappaData) (κ : ℝ)
    (h : MinorArcBoundG K κ d k (UniRg d η) w) : H4P.HL.E.R13.MinorArcBound K κ d k η w := by
  intro Q B A
  obtain ⟨ba, Da, hba, hDa, hev⟩ := h Q B A
  exact ⟨ba, Da, hba, hDa, evU_of_evUG_uni hev⟩

/-- The range form at `UniRg d η` is E's uniform major-arc child. -/
theorem majorArcBound_of_G (K : KappaData) (κ : ℝ)
    (h : MajorArcBoundG K κ d k (UniRg d η) w) : H4P.HL.E.R13.MajorArcBound K κ d k η w :=
  fun ba Da hba hDa Q B ε hε => evU_of_evUG_uni (h ba Da hba hDa Q B ε hε)

end Bridges

/-! ## R13.7 over a range (E's `pairCorrMS_of_arcs`, same proof with `ValidG`) -/

/-- **R13.7 over a range `Rg`** (l.284–286, l.292): `PairCorrMSG` from the two arc bounds over
`Rg`. Copy of E's `R13.pairCorrMS_of_arcs` (pointwise in the data); the only change is that the
admissibility of `(r, b)` is `hval.2` (in `ValidG`) instead of `hval.2.2` (in `Valid`). -/
theorem pairCorrMSG_of_arcsG (K : KappaData) (κ : ℝ) (d k : ℕ) (Rg : ℝ → ℕ → Prop)
    (w : ℝ → ℕ) (hW : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X)
    (hmin : MinorArcBoundG K κ d k Rg w) (hmaj : MajorArcBoundG K κ d k Rg w) :
    PairCorrMSG K κ d k Rg w := by
  intro Q B ε hε
  obtain ⟨ba, Da, hba, hDa, hminE⟩ := hmin Q B 4
  have hmajE := hmaj ba Da hba hDa Q B (ε / 2) (half_pos hε)
  have hlogk : ∀ᶠ X : ℝ in atTop, Real.log X ^ k ≤ X := by
    filter_upwards [(Real.isLittleO_pow_log_id_atTop (n := k)).bound one_pos,
      eventually_ge_atTop (1 : ℝ)] with X hX hX1
    simp only [id, one_mul, Real.norm_eq_abs] at hX
    have := (le_abs_self (Real.log X ^ k)).trans hX
    rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ X)] at this
  have hbig : ∀ᶠ X : ℝ in atTop,
      ((d : ℝ) + 2) * Real.log 2 + 1 + 2 ^ (d + 5) / ε ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  filter_upwards [hminE, hmajE, hW, eventually_ge_atTop (1 : ℝ), hlogk, hbig]
    with X h1 h2 h3 hX1 hlk hlb
  intro H b r hval q' hq' b' hb'
  -- constants
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hε' : 0 < 2 ^ (d + 5) / ε := div_pos (by positivity) hε
  have hd0 : (0 : ℝ) ≤ ((d : ℝ) + 2) * Real.log 2 := mul_nonneg (by positivity) hlog2.le
  have hLg1 : 1 ≤ Real.log X := by linarith
  have hLgε : 2 ^ (d + 5) / ε ≤ Real.log X := by linarith
  have hWp : (0 : ℝ) < primorial (w X) := by exact_mod_cast HL2a.primorial_pos (w X)
  have hP : 0 ≤ H4P.HL.D.R15.Xp (w X) X := by
    unfold H4P.HL.D.R15.Xp; exact div_nonneg (by linarith) hWp.le
  -- the admissible pair: `1 ≤ r ≤ W`, `b < W`
  have hrb := (Finset.mem_filter.1 hval.2).1
  rw [Finset.mem_product] at hrb
  have hr := Finset.mem_Icc.1 hrb.1
  have hbW := Finset.mem_range.1 hrb.2
  have hbk : (b : ℝ) + (shift r k : ℕ) ≤ 2 ^ (d + 1) * X :=
    shift_bound d k b r (primorial (w X)) X hX1 hbW hr.2 h3 hlk
  -- `ℓ = log(2^{d+2} X) = (d+2) log 2 + log X`
  have hℓeq : Real.log (2 ^ (d + 2) * X) = ((d : ℝ) + 2) * Real.log 2 + Real.log X := by
    rw [Real.log_mul (by positivity) (ne_of_gt (by linarith : (0 : ℝ) < X)), Real.log_pow]
    push_cast; ring
  have hℓ0 : 0 ≤ Real.log (2 ^ (d + 2) * X) + 1 := by rw [hℓeq]; linarith
  have hℓ : Real.log (2 ^ (d + 2) * X) + 1 ≤ 2 * Real.log X := by rw [hℓeq]; linarith
  -- R13.1
  have hfs := H4P.HL.D.R13.fZ_support d k (w X) b r X (by linarith)
  have hcorr : H4P.HL.D.R13.corrZ (H4P.HL.D.R15.fZ d k (w X) b r X) =
      H4P.HL.D.R13.corr (H4P.HL.D.R13.Sf d (w X) X) (H4P.HL.D.R15.fZ d k (w X) b r X) :=
    funext (H4P.HL.D.R13.corrZ_eq _ _ hfs)
  have hq1 : 1 ≤ q' * primorial (w X) ^ b' :=
    Nat.succ_le_of_lt (Nat.mul_pos (by have := (Finset.mem_Icc.1 hq').1; omega)
      (pow_pos (HL2a.primorial_pos _) _))
  rw [hcorr, psiT_eq_integral _ _ hfs _ _ hq1]
  -- R13.4 with the minor-arc child
  have hsplit := split_le (Fsq (H4P.HL.D.R13.Sf d (w X) X) (H4P.HL.D.R15.fZ d k (w X) b r X))
    (Kq (q' * primorial (w X) ^ b') (H4P.HL.D.R15.L0 K κ k (w X) H))
    (continuous_Fsq _ _) (Fsq_nonneg _ _) _ (Fsq_le _ _)
    (continuous_Kq _ _) (Kq_nonneg _ _) (Kq_le_one _ _) (Kq_neg _ _)
    (majP X (H4P.HL.D.R15.Xp (w X) X) ba Da) (measurableSet_majP _ _ _ _) _
    (h1 H b r hval q' hq' b' hb')
  -- the major arcs
  have hM := h2 H b r hval q' hq' b' hb'
  -- R13.3
  have hI : (∫ α in (0 : ℝ)..1,
      Fsq (H4P.HL.D.R13.Sf d (w X) X) (H4P.HL.D.R15.fZ d k (w X) b r X) α) ≤
      2 ^ (d + 1) * H4P.HL.D.R15.Xp (w X) X * (Real.log (2 ^ (d + 2) * X) + 1) ^ 2 := by
    rw [integral_Fsq]
    exact sum_fZ_sq_le d k (w X) b r X hX1 hbk
  have htail := tail_le d ε (H4P.HL.D.R15.Xp (w X) X) (Real.log X)
    (Real.log (2 ^ (d + 2) * X)) _ hε hP hLg1 hLgε hℓ0 hℓ hI
  linarith

/-- E's uniform R13.7 (`R13.pairCorrMS_of_arcs`) as the case `Rg = UniRg d η` of
`pairCorrMSG_of_arcsG`: the R13.7 assembly now has a single source. -/
theorem pairCorrMS_of_arcs' (K : KappaData) (κ : ℝ) (d k : ℕ) (η : ℝ) (w : ℝ → ℕ)
    (hW : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X)
    (hmin : H4P.HL.E.R13.MinorArcBound K κ d k η w)
    (hmaj : H4P.HL.E.R13.MajorArcBound K κ d k η w) :
    H4P.HL.D.R13.PairCorrMS K κ d k η w := by
  have h := pairCorrMSG_of_arcsG K κ d k (UniRg d η) w hW
    (minorArcBoundG_of (uniRg_in_range d η) K κ hmin)
    (majorArcBoundG_of (uniRg_in_range d η) K κ hmaj)
  exact fun Q B ε hε => evU_of_evUG_uni (h Q B ε hε)

end H4P.HL.E.H0d5
