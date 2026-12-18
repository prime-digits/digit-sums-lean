-- Duet C2 copy of Duet B's `HL/L2_MRT.lean` (origin/duetB/lean-h4-2026-12-17, 139b68a0) with the
-- four Mathlib-API fixes of `out/lean-h4c/compile-check/fixed/fix.patch`; namespace renamed
-- `H4P.HL.L2` → `H4P.HL.C2.L2`; the input definitions moved to `C2/Inputs.lean`. No other change.
import Mathlib
import DigitSums.H4P.SpecHL
import DigitSums.H4P.HL.C2.Inputs
import DigitSums.H4P.HL.C2.L2.L2a_Dirichlet
import DigitSums.H4P.HL.C2.L2.L2b_ArcCount

/-!
# `H4P.HL.L2`: node L2 of `BLUEPRINT.md`, `AllCenterL2 (8/33)` from MRT Proposition 3.4

**UNCOMPILED (no toolchain).** This file has NEVER been compiled: no Lean toolchain is reachable
here. It contains full proofs (no `sorry`, no `axiom`), written against Mathlib names seen in A's
compiled H4P files where possible; every other name carries `-- CHECK NAME`, and every place where
a compile may fail is listed in `HL/CHECKLIST.md`. Duet B, round 5, 17 Dec 2026.

## The admitted input (moderator rulings: PR 10, 05:46; PR 5, 08:36)

PR 10, 05:46: "2 (MRT): ADMIT as `Inputs.MRT_MinorArc`, transcribed from *Correlations of the von
Mangoldt and higher divisor functions I*, Prop. 3.4 (i)+(ii) exactly. The step from (i)+(ii) to
`AllCenterL2 (8/33)` is OURS: prove it in Lean or report where it fails."
PR 5, 08:36: inputs are named hypotheses `Inputs.<Name> : Prop`, never `axiom`, transcribed
verbatim; the MRT constants are quantified exactly as in the source; if the proof needs only the
constant-1 form, derive it in Lean from the verbatim hypothesis (here: `mrt_one`).

Source: `notes/duet/inputs-h4-paper/cited-sources/MRT-CorrelationsI-1707.01315.tex`,
`\begin{proposition}[Minor arc estimate]\label{minor}` (source lines 1054-1068; number 3.4 per
`cited-sources/NUMBERING.md` line 144). `\record` = `\sigma` (source line 67). Source text, LaTeX
stripped, otherwise verbatim (re-read word for word in r5):

  Let ε > 0 be a sufficiently small absolute constant, and let A, B, B' > 0. Let k ≥ 2 be fixed,
  let X ≥ 2, and set Q := log^B X. Assume that B is sufficiently large depending on A, k, and that
  B' is sufficiently large depending on A, B, k.
  Let 1 ≤ q ≤ Q, let a be coprime to q. Let f : ℕ → ℂ be either the function
  f(n) := Λ(n) 1_{(X,2X]} or f(n) := d_k(n) 1_{(X,2X]}.
  (i) One has
      ∫_{X^{-1} log^{B'} X ≪ |θ| ≪ X^{-1/6-ε}} |S_f(a/q+θ)|² dθ ≪_{k,ε,A,B,B'} X log^{-A} X.
  (ii) One has, for σ ≥ 8/33, the bound
      ∫_{|θ-β| ≪ X^{-σ-ε}} |S_f(a/q+θ)|² dθ ≪_{k,ε,A,B} X log^{-A} X
      for any real number β with X^{-1/6-ε} ≪ |β| ≤ 1/(qQ).

Definitions in the source: S_f(α) := ∑_n f(n) e(αn) (line 928); e(x) := e^{2πix}, 𝕋 = ℝ/ℤ
(line 404); "A ≪ B" means |A| ≤ C B for some constant C, with subscripts naming what C may depend
on (line 401).

## Transcription (r5; supersedes r3, which fixed k = 2, dropped `d_k`, and let C depend on σ)

* "ε sufficiently small absolute constant": `∃ ε₀ > 0, ∀ ε ∈ (0, ε₀)`.
* "A, B, B' > 0", "k ≥ 2 fixed": `∀ A > 0`, `∀ k ≥ 2`, and `0 < B`, `0 < B'` as hypotheses.
* "B sufficiently large depending on A, k": `∃ B₀, ∀ B ≥ B₀` after `A, k`; "B' sufficiently
  large depending on A, B, k": `∃ B'₀, ∀ B' ≥ B'₀` after `B`. `B'` occurs only in (i), so the
  `∃ B'₀` is placed in the (i) conjunct.
* The `≪` in the integration ranges and in the range of `β`: "for any fixed positive constants
  `c₁, c₂` (in (i)) and `c₃, c₄` (in (ii)) in those places", with `C` chosen after them (the
  implied constant may depend on fixed constants; source line 401). `B'₀` does not depend on them
  (the source makes `B'` depend on `A, B, k` only).
* "≪_{k,ε,A,B,B'} X log^{-A} X": `∃ C`, chosen before `X, q, a, f`; in (ii) also before `σ`
  (the subscript does not list `σ`) and with no `B'`.
* `f` ranges over the two functions; `d_k` is `ArithmeticFunction.zeta ^ k` (Dirichlet power), i.e.
  `d_k(n) = #{(n₁,…,n_k) : n₁⋯n_k = n}` for `n ≥ 1` (READING: the source does not define `d_k`
  beyond "k-th divisor function"). `1_{(X,2X]}` is `win X = Ioc ⌊X⌋₊ ⌊2X⌋₊` (SpecHL R3; equal to
  `{n : X < n ≤ 2X}` for real `X > 0`).
* `θ` ranges over ℝ with Lebesgue measure (the source's `θ` is a real shift of `a/q`; for `X`
  large all the windows have length `< 1`, so this equals the `𝕋` reading; for bounded `X` both
  sides are bounded, so the `∃ C` statements are equivalent).
* `|·|` of the left side is dropped: the integrand is `≥ 0`.

## The proof of L2 (CLAIMED, UNCOMPILED)
Given `A, δ`: `ε := min(δ, ε₀/2)`; `B := max(B₀, 1)`; `B' := max(B'₀, 1)`; `b := B`, `D := B'`.
For `X ≥ X₀` (`(log X)^{2B} < X^{8/33+δ}/4`, `X ≥ 3`): every `α ∈ J ∩ 𝔪_{b,D}` lies on a Dirichlet
arc `|α - a/q| ≤ 1/(qQ)` (L2a, `dirichlet_arc`); at most 6 arcs meet `J` (L2b,
`arcsMeeting_finite_card_le`); on each arc (`per_arc`) `|α - a/q| > X^{-1} log^{B'} X` (minor arc),
the part with `|α - a/q| ≤ X^{-1/6-ε}` is in the range of (i), and the rest lies in ONE window of
(ii) centred at `β := α₀ - a/q` for any point `α₀` of that rest, because `|J| = 1/V ≤ X^{-8/33-ε}`.
Total `≤ 6 (C₁⁺ + C₂⁺) X log^{-A} X`. For `2 ≤ X < X₀` the trivial bound `|S| ≤ 2X log 4X`
(`integral_le_trivial`) is absorbed into `C`.
-/

open MeasureTheory Set Filter
open H4P.SpecHL

namespace H4P.HL.C2.L2

/-! The verbatim input `Inputs.MRT_MinorArc` and its helper definitions (`dk`, `Sf`, `Sf_vM`,
`shiftedL2`) were moved verbatim to `DigitSums/H4P/HL/C2/Inputs.lean` (namespace `H4P.HL.C2`). -/

/-! ### The constant-1 form, derived from the verbatim input -/

/-- The range of (i) at `c₁ = c₂ = 1`. -/
def rangeI (X B' ε : ℝ) : Set ℝ :=
  {θ | X⁻¹ * Real.log X ^ B' ≤ |θ|} ∩ {θ | |θ| ≤ X ^ (-(1 / 6 : ℝ) - ε)}

/-- The window of (ii) at `c₃ = 1`, `σ = 8/33`. -/
def windowII (X β ε : ℝ) : Set ℝ := {θ | |θ - β| ≤ X ^ (-(8 / 33 : ℝ) - ε)}

theorem mem_rangeI {X B' ε θ : ℝ} :
    θ ∈ rangeI X B' ε ↔ X⁻¹ * Real.log X ^ B' ≤ |θ| ∧ |θ| ≤ X ^ (-(1 / 6 : ℝ) - ε) := Iff.rfl

theorem mem_windowII {X β ε θ : ℝ} :
    θ ∈ windowII X β ε ↔ |θ - β| ≤ X ^ (-(8 / 33 : ℝ) - ε) := Iff.rfl

/-- Prop. 3.4 at `k = 2`, `f = Λ 1_{(X,2X]}`, `c₁ = c₂ = c₃ = c₄ = 1`, `σ = 8/33`. -/
theorem mrt_one (h : Inputs.MRT_MinorArc) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ A : ℝ, 0 < A →
    ∃ B₀ : ℝ, ∀ B : ℝ, 0 < B → B₀ ≤ B →
      (∃ B'₀ : ℝ, ∀ B' : ℝ, 0 < B' → B'₀ ≤ B' → ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → ∀ a : ℤ, Int.gcd a q = 1 →
          shiftedL2 vM X a q (rangeI X B' ε) ≤ C * (X * Real.log X ^ (-A))) ∧
      (∃ C : ℝ, ∀ X : ℝ, 2 ≤ X →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → ∀ a : ℤ, Int.gcd a q = 1 →
        ∀ β : ℝ, X ^ (-(1 / 6 : ℝ) - ε) ≤ |β| → |β| ≤ 1 / ((q : ℝ) * Real.log X ^ B) →
          shiftedL2 vM X a q (windowII X β ε) ≤ C * (X * Real.log X ^ (-A))) := by
  obtain ⟨ε₀, hε₀, hmain⟩ := h
  refine ⟨ε₀, hε₀, fun ε hε hεε₀ A hA => ?_⟩
  obtain ⟨B₀, hB₀⟩ := hmain ε hε hεε₀ A hA 2 le_rfl
  refine ⟨B₀, fun B hB hBB => ?_⟩
  obtain ⟨⟨B'₀, hi⟩, hii⟩ := hB₀ B hB hBB
  refine ⟨⟨B'₀, fun B' hB' hBB' => ?_⟩, ?_⟩
  · obtain ⟨C, hC⟩ := hi B' hB' hBB' 1 1 one_pos one_pos
    refine ⟨C, fun X hX q hq hqQ a ha => ?_⟩
    have h1 := hC X hX q hq hqQ a ha vM (Or.inl rfl)
    simp only [one_mul] at h1
    exact h1
  · obtain ⟨C, hC⟩ := hii 1 1 one_pos one_pos
    refine ⟨C, fun X hX q hq hqQ a ha β hβ1 hβ2 => ?_⟩
    have h1 := hC (8 / 33) le_rfl X hX q hq hqQ a ha vM (Or.inl rfl) β
      (by rw [one_mul]; exact hβ1) hβ2
    simp only [one_mul] at h1
    exact h1

/-! ### Analytic helpers -/

theorem norm_e' (u : ℝ) : ‖e u‖ = 1 := by
  unfold e
  rw [Complex.norm_exp]
  simp

theorem continuous_S (X : ℝ) : Continuous (fun α => S X α) := by
  unfold S e
  first
  | fun_prop
  | exact continuous_finset_sum _ fun n _ => continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))

theorem continuous_normSq_S (X : ℝ) : Continuous (fun α => ‖S X α‖ ^ 2) :=
  (continuous_S X).norm.pow 2

/-- Trivial bound `|S(α)| ≤ 2X log 4X` (`X ≥ 1`). -/
theorem norm_S_le (X α : ℝ) (hX : 1 ≤ X) : ‖S X α‖ ≤ 2 * X * Real.log (4 * X) := by
  have hcard : ((win X).card : ℝ) ≤ 2 * X := by
    rw [win, Nat.card_Ioc]
    have h1 : ⌊X⌋₊ ≤ ⌊2 * X⌋₊ := Nat.floor_mono (by linarith)
    rw [Nat.cast_sub h1]
    have := Nat.floor_le (show 0 ≤ 2 * X by linarith)
    have := Nat.lt_floor_add_one X
    linarith
  unfold S
  calc ‖∑ n ∈ win X, (vM n : ℂ) * e (n * α)‖ ≤ ∑ n ∈ win X, ‖(vM n : ℂ) * e (n * α)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ win X, Real.log (4 * X) := by
        apply Finset.sum_le_sum
        intro n hn
        have h0 : 0 ≤ vM n := ArithmeticFunction.vonMangoldt_nonneg
        rw [norm_mul, norm_e', mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
        refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
        rcases Nat.eq_zero_or_pos n with rfl | hn0
        · simp only [Nat.cast_zero, Real.log_zero]; exact Real.log_nonneg (by linarith)
        · have h := (Finset.mem_Ioc.mp hn).2
          have h' : (n : ℝ) ≤ (⌊2 * X⌋₊ : ℝ) := by exact_mod_cast h
          have h'' := Nat.floor_le (show 0 ≤ 2 * X by linarith)
          exact Real.log_le_log (by exact_mod_cast hn0) (by linarith)
    _ = ((win X).card : ℝ) * Real.log (4 * X) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * X * Real.log (4 * X) :=
        mul_le_mul_of_nonneg_right hcard (Real.log_nonneg (by linarith))

/-- `‖θ‖ ≤ |θ|`. -/
theorem distZ_le_abs (θ : ℝ) : distZ θ ≤ |θ| := by
  unfold distZ
  have h := round_le θ 0   -- CHECK NAME: `round_le (x : α) (z : ℤ) : |x - round x| ≤ |x - z|`
  simpa using h

/-- Translation of a set by `c`. -/
def tr (c : ℝ) (U : Set ℝ) : Set ℝ := (fun α => α - c) ⁻¹' U

theorem mem_tr {c α : ℝ} {U : Set ℝ} : α ∈ tr c U ↔ α - c ∈ U := Iff.rfl

theorem measurableSet_tr (c : ℝ) {U : Set ℝ} (hU : MeasurableSet U) : MeasurableSet (tr c U) :=
  hU.preimage (measurable_id.sub_const c)

theorem setIntegral_tr (g : ℝ → ℝ) (c : ℝ) (U : Set ℝ) :
    ∫ α in tr c U, g α = ∫ θ in U, g (c + θ) := by
  have hmp : MeasurePreserving (fun α : ℝ => α - c) volume volume := by
    first
    | exact measurePreserving_sub_right volume c   -- CHECK NAME
    | exact measurePreserving_sub_right c
  have hme : MeasurableEmbedding (fun α : ℝ => α - c) := by
    first
    | exact (MeasurableEquiv.subRight c).measurableEmbedding   -- CHECK NAME
    | exact (Homeomorph.subRight c).isClosedEmbedding.measurableEmbedding
    | exact (Homeomorph.subRight c).closedEmbedding.measurableEmbedding
  have h : ∫ x in (fun α : ℝ => α - c) ⁻¹' U, g (c + (x - c)) = ∫ y in U, g (c + y) := by
    first
    | exact hmp.setIntegral_preimage_emb hme (fun θ => g (c + θ)) U   -- CHECK NAME
    | exact hmp.set_integral_preimage_emb hme (fun θ => g (c + θ)) U
  have e : ∀ x : ℝ, c + (x - c) = x := fun x => by ring
  simp only [e] at h
  exact h

theorem shiftedL2_eq (X : ℝ) (a : ℤ) (q : ℕ) (U : Set ℝ) :
    shiftedL2 vM X a q U = ∫ α in tr ((a : ℝ) / (q : ℝ)) U, ‖S X α‖ ^ 2 :=
  (setIntegral_tr (fun α => ‖S X α‖ ^ 2) ((a : ℝ) / (q : ℝ)) U).symm

theorem measurableSet_rangeI (X B' ε : ℝ) : MeasurableSet (rangeI X B' ε) := by
  unfold rangeI
  exact (measurableSet_le (f := fun _ : ℝ => X⁻¹ * Real.log X ^ B') (g := fun θ : ℝ => |θ|)
      measurable_const continuous_abs.measurable).inter
    (measurableSet_le (f := fun θ : ℝ => |θ|) (g := fun _ : ℝ => X ^ (-(1 / 6 : ℝ) - ε))
      continuous_abs.measurable measurable_const)

theorem measurableSet_windowII (X β ε : ℝ) : MeasurableSet (windowII X β ε) := by
  unfold windowII
  exact measurableSet_le (f := fun θ : ℝ => |θ - β|) (g := fun _ : ℝ => X ^ (-(8 / 33 : ℝ) - ε))
    (continuous_abs.comp (continuous_sub_right β)).measurable measurable_const

/-- `∫_{s ∪ t} g ≤ ∫_s g + ∫_t g` for `g ≥ 0`. -/
theorem setIntegral_union_le_of_nonneg {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x) {s t : Set ℝ}
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hgs : IntegrableOn g s) (hgt : IntegrableOn g t) :
    ∫ x in s ∪ t, g x ≤ (∫ x in s, g x) + ∫ x in t, g x := by
  have hsub : t \ s ⊆ t := fun x hx => hx.1
  rw [← Set.union_diff_self,
    setIntegral_union Set.disjoint_sdiff_right (ht.diff hs) hgs (hgt.mono_set hsub)]
  have : ∫ x in t \ s, g x ≤ ∫ x in t, g x :=
    setIntegral_mono_set hgt (Filter.Eventually.of_forall fun x => hg x) (Filter.Eventually.of_forall hsub)
  linarith

/-- Finite union bound for `g ≥ 0`. -/
theorem setIntegral_biUnion_le_of_nonneg {ι : Type*} {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x)
    (F : Finset ι) (H : ι → Set ℝ) (hm : ∀ i ∈ F, MeasurableSet (H i))
    (hi : ∀ i ∈ F, IntegrableOn g (H i)) :
    ∫ x in ⋃ i ∈ F, H i, g x ≤ ∑ i ∈ F, ∫ x in H i, g x := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert j F hj ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hj]
    have hmj : MeasurableSet (H j) := hm j (Finset.mem_insert_self j F)
    have hij : IntegrableOn g (H j) := hi j (Finset.mem_insert_self j F)
    have hmF : ∀ i ∈ F, MeasurableSet (H i) := fun i h => hm i (Finset.mem_insert_of_mem h)
    have hiF : ∀ i ∈ F, IntegrableOn g (H i) := fun i h => hi i (Finset.mem_insert_of_mem h)
    calc ∫ x in H j ∪ ⋃ i ∈ F, H i, g x
        ≤ (∫ x in H j, g x) + ∫ x in ⋃ i ∈ F, H i, g x :=
          setIntegral_union_le_of_nonneg hg hmj (Finset.measurableSet_biUnion F hmF) hij
            (integrableOn_finset_iUnion.mpr hiF)
      _ ≤ (∫ x in H j, g x) + ∑ i ∈ F, ∫ x in H i, g x := add_le_add le_rfl (ih hmF hiF)

/-- Trivial bound on an arc of length `1/V ≤ 1`, any subset. -/
theorem integral_le_trivial {X V : ℝ} (hX : 1 ≤ X) (hV : 1 ≤ V) (t : ℝ) (s : Set ℝ) :
    ∫ α in Icc t (t + 1 / V) ∩ s, ‖S X α‖ ^ 2 ≤ (2 * X * Real.log (4 * X)) ^ 2 := by
  have hgc := continuous_normSq_S X
  have hV0 : 0 < V := by linarith
  have hV1 : 0 ≤ 1 / V := (one_div_pos.mpr hV0).le
  have hvol : (volume (Icc t (t + 1 / V))).toReal = 1 / V := by
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hsub : Icc t (t + 1 / V) ∩ s ⊆ Icc t (t + 1 / V) := fun x hx => hx.1
  calc ∫ α in Icc t (t + 1 / V) ∩ s, ‖S X α‖ ^ 2
      ≤ ∫ α in Icc t (t + 1 / V), ‖S X α‖ ^ 2 :=
        setIntegral_mono_set hgc.integrableOn_Icc
          (Filter.Eventually.of_forall fun α => sq_nonneg _) (Filter.Eventually.of_forall hsub)
    _ ≤ ∫ α in Icc t (t + 1 / V), (2 * X * Real.log (4 * X)) ^ 2 :=
        setIntegral_mono hgc.integrableOn_Icc continuous_const.integrableOn_Icc
          (fun α => pow_le_pow_left₀ (norm_nonneg _) (norm_S_le X α hX) 2)
    _ = (1 / V) * (2 * X * Real.log (4 * X)) ^ 2 := by
        first
        | rw [setIntegral_const, smul_eq_mul, hvol]
        | rw [setIntegral_const, smul_eq_mul, Measure.real, hvol]   -- newer Mathlib: `μ.real s`
    _ ≤ 1 * (2 * X * Real.log (4 * X)) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        rw [div_le_one hV0]
        exact hV
    _ = (2 * X * Real.log (4 * X)) ^ 2 := one_mul _

/-- For `X` large, `(log X)^{2B} < X^{8/33+δ}/4`. -/
theorem large_threshold (B δ : ℝ) (hδ : 0 < δ) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      Real.log X ^ (B * 2) / X ^ ((8 / 33 : ℝ) + δ) < 1 / 4 := by
  have hs : (0 : ℝ) < 8 / 33 + δ := by linarith
  have ht := (isLittleO_log_rpow_rpow_atTop (B * 2) hs).tendsto_div_nhds_zero
  have hev : ∀ᶠ X in atTop, Real.log X ^ (B * 2) / X ^ ((8 / 33 : ℝ) + δ) < 1 / 4 := by
    first
    | exact ht.eventually (gt_mem_nhds (by norm_num))   -- CHECK NAME
    | exact ht.eventually (eventually_lt_nhds (by norm_num))
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp hev
  exact ⟨max X₁ 3, le_max_right _ _, fun X hX => hX₁ X (le_trans (le_max_left _ _) hX)⟩

/-! ### One Dirichlet arc -/

/-- On one Dirichlet arc `|α - a/q| ≤ 1/(qQ)`, the part of `J ∩ 𝔪` is covered by the range of (i)
and at most one window of (ii). -/
theorem per_arc {X t V B B' ε A C₁ C₂ : ℝ} (hX1 : 1 ≤ X)
    (hXL : 0 ≤ X * Real.log X ^ (-A))
    (hℓσ : 1 / V ≤ X ^ (-(8 / 33 : ℝ) - ε))
    (h16 : X ^ (-(1 / 6 : ℝ) - ε) ≤ 1) (h833 : X ^ (-(8 / 33 : ℝ) - ε) ≤ 1)
    (hC₁ : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → ∀ a : ℤ, Int.gcd a q = 1 →
        shiftedL2 vM X a q (rangeI X B' ε) ≤ C₁ * (X * Real.log X ^ (-A)))
    (hC₂ : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → ∀ a : ℤ, Int.gcd a q = 1 →
        ∀ β : ℝ, X ^ (-(1 / 6 : ℝ) - ε) ≤ |β| → |β| ≤ 1 / ((q : ℝ) * Real.log X ^ B) →
          shiftedL2 vM X a q (windowII X β ε) ≤ C₂ * (X * Real.log X ^ (-A)))
    {a : ℤ} {q : ℕ} (hq : 1 ≤ q) (hqQ : (q : ℝ) ≤ Real.log X ^ B) (hg : Int.gcd a q = 1) :
    ∃ H : Set ℝ, MeasurableSet H ∧ IntegrableOn (fun α => ‖S X α‖ ^ 2) H ∧
      (∀ α ∈ Icc t (t + 1 / V), α ∈ minorArcs X B B' →
          |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * Real.log X ^ B) → α ∈ H) ∧
      ∫ α in H, ‖S X α‖ ^ 2 ≤ (max C₁ 0 + max C₂ 0) * (X * Real.log X ^ (-A)) := by
  have hgc := continuous_normSq_S X
  have hg0 : ∀ α, 0 ≤ ‖S X α‖ ^ 2 := fun α => sq_nonneg _
  have hint : ∀ u v : ℝ, ∀ H : Set ℝ, H ⊆ Icc u v → IntegrableOn (fun α => ‖S X α‖ ^ 2) H :=
    fun u v H hH => hgc.integrableOn_Icc.mono_set hH
  have hR1m : MeasurableSet (tr ((a : ℝ) / q) (rangeI X B' ε)) :=
    measurableSet_tr _ (measurableSet_rangeI X B' ε)
  have hR1b : tr ((a : ℝ) / q) (rangeI X B' ε) ⊆ Icc ((a : ℝ) / q - 1) ((a : ℝ) / q + 1) := by
    intro α hα
    have h' := abs_le.mp (((mem_rangeI.mp (mem_tr.mp hα)).2).trans h16)
    exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
  -- off the major arcs, `|α - a/q| ≥ X^{-1} log^{B'} X`
  have hlow : ∀ α : ℝ, α ∈ minorArcs X B B' →
      X⁻¹ * Real.log X ^ B' ≤ |α - (a : ℝ) / q| := by
    intro α hα
    by_contra hlt
    push_neg at hlt
    have hα' : α ∉ majorArcs X B B' := hα
    apply hα'
    simp only [majorArcs, Set.mem_setOf_eq]
    refine ⟨q, hq, hqQ, a, hg, ?_⟩
    rw [div_eq_inv_mul (Real.log X ^ B') X]
    exact (distZ_le_abs _).trans hlt.le
  have hmax : C₁ * (X * Real.log X ^ (-A)) ≤ max C₁ 0 * (X * Real.log X ^ (-A)) :=
    mul_le_mul_of_nonneg_right (le_max_left C₁ 0) hXL
  by_cases hex : ∃ α₀ ∈ Icc t (t + 1 / V), X ^ (-(1 / 6 : ℝ) - ε) ≤ |α₀ - (a : ℝ) / q| ∧
      |α₀ - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Real.log X ^ B)
  · -- the large-`|θ|` part is non-empty: one window of (ii), centred at `β = α₀ - a/q`
    obtain ⟨α₀, hα₀, hβ1, hβ2⟩ := hex
    have hWm : MeasurableSet (tr ((a : ℝ) / q) (windowII X (α₀ - (a : ℝ) / q) ε)) :=
      measurableSet_tr _ (measurableSet_windowII _ _ _)
    have hWb : tr ((a : ℝ) / q) (windowII X (α₀ - (a : ℝ) / q) ε) ⊆ Icc (α₀ - 1) (α₀ + 1) := by
      intro α hα
      have h := mem_windowII.mp (mem_tr.mp hα)
      have e : α - (a : ℝ) / q - (α₀ - (a : ℝ) / q) = α - α₀ := by ring
      rw [e] at h
      have h' := abs_le.mp (h.trans h833)
      exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
    refine ⟨tr ((a : ℝ) / q) (rangeI X B' ε) ∪ tr ((a : ℝ) / q) (windowII X (α₀ - (a : ℝ) / q) ε),
      hR1m.union hWm, (hint _ _ _ hR1b).union (hint _ _ _ hWb), ?_, ?_⟩
    · intro α hαJ hαm _
      by_cases hs : |α - (a : ℝ) / q| ≤ X ^ (-(1 / 6 : ℝ) - ε)
      · exact Set.mem_union_left _ (mem_tr.mpr (mem_rangeI.mpr ⟨hlow α hαm, hs⟩))
      · refine Set.mem_union_right _ (mem_tr.mpr (mem_windowII.mpr ?_))
        have e : α - (a : ℝ) / q - (α₀ - (a : ℝ) / q) = α - α₀ := by ring
        rw [e]
        have h1 : |α - α₀| ≤ 1 / V := by
          rw [abs_le]; constructor <;> linarith [hαJ.1, hαJ.2, hα₀.1, hα₀.2]
        exact h1.trans hℓσ
    · have hmax2 : C₂ * (X * Real.log X ^ (-A)) ≤ max C₂ 0 * (X * Real.log X ^ (-A)) :=
        mul_le_mul_of_nonneg_right (le_max_left C₂ 0) hXL
      calc ∫ α in tr ((a : ℝ) / q) (rangeI X B' ε) ∪
              tr ((a : ℝ) / q) (windowII X (α₀ - (a : ℝ) / q) ε), ‖S X α‖ ^ 2
          ≤ (∫ α in tr ((a : ℝ) / q) (rangeI X B' ε), ‖S X α‖ ^ 2) +
              ∫ α in tr ((a : ℝ) / q) (windowII X (α₀ - (a : ℝ) / q) ε), ‖S X α‖ ^ 2 :=
            setIntegral_union_le_of_nonneg hg0 hR1m hWm (hint _ _ _ hR1b) (hint _ _ _ hWb)
        _ = shiftedL2 vM X a q (rangeI X B' ε) +
              shiftedL2 vM X a q (windowII X (α₀ - (a : ℝ) / q) ε) := by
            rw [shiftedL2_eq, shiftedL2_eq]
        _ ≤ C₁ * (X * Real.log X ^ (-A)) + C₂ * (X * Real.log X ^ (-A)) :=
            add_le_add (hC₁ q hq hqQ a hg) (hC₂ q hq hqQ a hg _ hβ1 hβ2)
        _ ≤ (max C₁ 0 + max C₂ 0) * (X * Real.log X ^ (-A)) := by
            rw [add_mul]; linarith
  · -- every point of the arc in `J` has `|θ| < X^{-1/6-ε}`: the range of (i) suffices
    push_neg at hex
    refine ⟨tr ((a : ℝ) / q) (rangeI X B' ε), hR1m, hint _ _ _ hR1b, ?_, ?_⟩
    · intro α hαJ hαm hαarc
      refine mem_tr.mpr (mem_rangeI.mpr ⟨hlow α hαm, ?_⟩)
      by_contra hs
      push_neg at hs
      have := hex α hαJ hs.le
      linarith
    · have hC2 : 0 ≤ max C₂ 0 * (X * Real.log X ^ (-A)) := mul_nonneg (le_max_right C₂ 0) hXL
      calc ∫ α in tr ((a : ℝ) / q) (rangeI X B' ε), ‖S X α‖ ^ 2
          = shiftedL2 vM X a q (rangeI X B' ε) := (shiftedL2_eq _ _ _ _).symm
        _ ≤ C₁ * (X * Real.log X ^ (-A)) := hC₁ q hq hqQ a hg
        _ ≤ (max C₁ 0 + max C₂ 0) * (X * Real.log X ^ (-A)) := by
            rw [add_mul]; linarith

/-! ### Node L2 -/

/-- **Node L2** (BLUEPRINT §1b; v3 line 246): MRT Proposition 3.4 (i)+(ii) imply
`eq:all-center-L2` at `θ = 8/33`. UNCOMPILED (CLAIMED). -/
theorem allCenterL2_of_MRT (hMRT : Inputs.MRT_MinorArc) : AllCenterL2 (8 / 33) := by
  obtain ⟨ε₀, hε₀, hmain⟩ := mrt_one hMRT
  intro A hA δ hδ
  obtain ⟨ε, hε0, hεδ, hεε₀⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ ε < ε₀ :=
    ⟨min δ (ε₀ / 2), lt_min hδ (by linarith), min_le_left _ _,
      lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
  obtain ⟨B₀, hB₀⟩ := hmain ε hε0 hεε₀ A hA
  obtain ⟨B, hB0, hBB₀⟩ : ∃ B : ℝ, 0 < B ∧ B₀ ≤ B :=
    ⟨max B₀ 1, lt_of_lt_of_le one_pos (le_max_right _ _), le_max_left _ _⟩
  obtain ⟨⟨B'₀, hi⟩, ⟨C₂, hC₂⟩⟩ := hB₀ B hB0 hBB₀
  obtain ⟨B', hB'0, hBB'₀⟩ : ∃ B' : ℝ, 0 < B' ∧ B'₀ ≤ B' :=
    ⟨max B'₀ 1, lt_of_lt_of_le one_pos (le_max_right _ _), le_max_left _ _⟩
  obtain ⟨C₁, hC₁⟩ := hi B' hB'0 hBB'₀
  obtain ⟨X₀, hX₀3, hX₀⟩ := large_threshold B δ hδ
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = (2 * X₀ * Real.log (4 * X₀)) ^ 2 * Real.log X₀ ^ A :=
    ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hKdef]
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  have hCs0 : 0 ≤ max C₁ 0 + max C₂ 0 := add_nonneg (le_max_right _ _) (le_max_right _ _)
  refine ⟨B, B', hB0, hB'0, 6 * (max C₁ 0 + max C₂ 0) + K, ?_⟩
  intro X hX V hV1 hV2 t
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hL0 : 0 < Real.log X := Real.log_pos (by linarith)
  have hLA : 0 ≤ Real.log X ^ (-A) := Real.rpow_nonneg hL0.le _
  have hXL : 0 ≤ X * Real.log X ^ (-A) := mul_nonneg hX0.le hLA
  have hXs : 0 < X ^ ((8 / 33 : ℝ) + δ) := Real.rpow_pos_of_pos hX0 _
  have hV0 : 0 < V := lt_of_lt_of_le hXs hV1
  by_cases hXl : X₀ ≤ X
  · ---------------- large `X` ----------------
    have hX3 : 3 ≤ X := le_trans hX₀3 hXl
    have hL1 : 1 ≤ Real.log X := by
      have he : Real.exp 1 ≤ X :=
        le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) hX3
      have h := Real.log_le_log (Real.exp_pos 1) he
      rwa [Real.log_exp] at h
    have hQ1 : 1 ≤ Real.log X ^ B := Real.one_le_rpow hL1 hB0.le
    have hℓ0 : 0 ≤ 1 / V := (one_div_pos.mpr hV0).le
    have h1V : 1 / V ≤ 1 / X ^ ((8 / 33 : ℝ) + δ) := one_div_le_one_div_of_le hXs hV1
    have hsmall : 1 / V * (Real.log X ^ B) ^ 2 ≤ 1 / 4 := by
      have hQ2 : (Real.log X ^ B) ^ 2 = Real.log X ^ (B * 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
        norm_num
      rw [hQ2]
      calc 1 / V * Real.log X ^ (B * 2)
          ≤ 1 / X ^ ((8 / 33 : ℝ) + δ) * Real.log X ^ (B * 2) :=
            mul_le_mul_of_nonneg_right h1V (Real.rpow_nonneg hL0.le _)
        _ = Real.log X ^ (B * 2) / X ^ ((8 / 33 : ℝ) + δ) := by
            first
            | rw [one_div_mul_eq_div]
            | ring
        _ ≤ 1 / 4 := (hX₀ X hXl).le
    have hℓσ : 1 / V ≤ X ^ (-(8 / 33 : ℝ) - ε) :=
      calc 1 / V ≤ 1 / X ^ ((8 / 33 : ℝ) + δ) := h1V
        _ = X ^ (-((8 / 33 : ℝ) + δ)) := by rw [Real.rpow_neg hX0.le, one_div]
        _ ≤ X ^ (-(8 / 33 : ℝ) - ε) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have h16 : X ^ (-(1 / 6 : ℝ) - ε) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have h833 : X ^ (-(8 / 33 : ℝ) - ε) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    -- L2b: at most 6 arcs
    obtain ⟨hfin, hcard⟩ := arcsMeeting_finite_card_le (Real.log X ^ B) t (1 / V) hQ1 hℓ0 hsmall
    -- one covering set per arc
    have hper : ∀ p : ℤ × ℕ, p ∈ arcsMeeting (Real.log X ^ B) t (1 / V) →
        ∃ H : Set ℝ, MeasurableSet H ∧ IntegrableOn (fun α => ‖S X α‖ ^ 2) H ∧
          (∀ α ∈ Icc t (t + 1 / V), α ∈ minorArcs X B B' →
            |α - (p.1 : ℝ) / (p.2 : ℝ)| ≤ 1 / ((p.2 : ℝ) * Real.log X ^ B) → α ∈ H) ∧
          ∫ α in H, ‖S X α‖ ^ 2 ≤ (max C₁ 0 + max C₂ 0) * (X * Real.log X ^ (-A)) :=
      fun p hp => per_arc hX1 hXL hℓσ h16 h833 (hC₁ X hX) (hC₂ X hX) hp.1 hp.2.1 hp.2.2.1
    choose! H hHm hHi hHsub hHint using hper
    -- L2a: the arcs cover `J ∩ 𝔪`
    have hcover : Icc t (t + 1 / V) ∩ minorArcs X B B' ⊆ ⋃ p ∈ hfin.toFinset, H p := by
      rintro α ⟨hαJ, hαm⟩
      obtain ⟨q, hq, hqQ, a, hg, happ⟩ := dirichlet_arc α (Real.log X ^ B) hQ1
      have hpS : (a, q) ∈ arcsMeeting (Real.log X ^ B) t (1 / V) := by
        simp only [arcsMeeting, Set.mem_setOf_eq]
        exact ⟨hq, hqQ, hg, α, hαJ, happ⟩
      exact Set.mem_iUnion₂.mpr
        ⟨(a, q), hfin.mem_toFinset.mpr hpS, hHsub (a, q) hpS α hαJ hαm happ⟩
    have hmF : ∀ p ∈ hfin.toFinset, MeasurableSet (H p) :=
      fun p hp => hHm p (hfin.mem_toFinset.mp hp)
    have hiF : ∀ p ∈ hfin.toFinset, IntegrableOn (fun α => ‖S X α‖ ^ 2) (H p) :=
      fun p hp => hHi p (hfin.mem_toFinset.mp hp)
    have hUi : IntegrableOn (fun α => ‖S X α‖ ^ 2) (⋃ p ∈ hfin.toFinset, H p) :=
      integrableOn_finset_iUnion.mpr hiF
    have hFcard : (hfin.toFinset.card : ℝ) ≤ 6 := by
      rw [Set.ncard_eq_toFinset_card _ hfin] at hcard
      exact_mod_cast hcard
    have hKX : 0 ≤ K * X * Real.log X ^ (-A) := mul_nonneg (mul_nonneg hK0 hX0.le) hLA
    calc ∫ α in Icc t (t + 1 / V) ∩ minorArcs X B B', ‖S X α‖ ^ 2
        ≤ ∫ α in ⋃ p ∈ hfin.toFinset, H p, ‖S X α‖ ^ 2 :=
          setIntegral_mono_set hUi (Filter.Eventually.of_forall fun α => sq_nonneg _)
            (Filter.Eventually.of_forall hcover)
      _ ≤ ∑ p ∈ hfin.toFinset, ∫ α in H p, ‖S X α‖ ^ 2 :=
          setIntegral_biUnion_le_of_nonneg (fun α => sq_nonneg _) _ _ hmF hiF
      _ ≤ ∑ p ∈ hfin.toFinset, (max C₁ 0 + max C₂ 0) * (X * Real.log X ^ (-A)) :=
          Finset.sum_le_sum fun p hp => hHint p (hfin.mem_toFinset.mp hp)
      _ = (hfin.toFinset.card : ℝ) * ((max C₁ 0 + max C₂ 0) * (X * Real.log X ^ (-A))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 6 * ((max C₁ 0 + max C₂ 0) * (X * Real.log X ^ (-A))) :=
          mul_le_mul_of_nonneg_right hFcard (mul_nonneg hCs0 hXL)
      _ ≤ (6 * (max C₁ 0 + max C₂ 0) + K) * X * Real.log X ^ (-A) := by
          have e : (6 * (max C₁ 0 + max C₂ 0) + K) * X * Real.log X ^ (-A) =
              6 * ((max C₁ 0 + max C₂ 0) * (X * Real.log X ^ (-A))) +
                K * X * Real.log X ^ (-A) := by ring
          rw [e]
          linarith
  · ---------------- small `X`: `2 ≤ X < X₀`, trivial bound ----------------
    have hXX₀ : X ≤ X₀ := (not_le.mp hXl).le
    have hV1' : 1 ≤ V := le_trans (Real.one_le_rpow hX1 (by linarith)) hV1
    have htriv := integral_le_trivial hX1 hV1' t (minorArcs X B B')
    have hM : (2 * X * Real.log (4 * X)) ^ 2 ≤ (2 * X₀ * Real.log (4 * X₀)) ^ 2 := by
      have hlog : Real.log (4 * X) ≤ Real.log (4 * X₀) := Real.log_le_log (by linarith) (by linarith)
      have hlog0 : 0 ≤ Real.log (4 * X) := Real.log_nonneg (by linarith)
      have h : 2 * X * Real.log (4 * X) ≤ 2 * X₀ * Real.log (4 * X₀) :=
        mul_le_mul (by linarith) hlog hlog0 (by linarith)
      exact pow_le_pow_left₀ (mul_nonneg (by linarith) hlog0) h 2
    have hLle : Real.log X ≤ Real.log X₀ := Real.log_le_log hX0 hXX₀
    have hLApos : 0 < Real.log X ^ A := Real.rpow_pos_of_pos hL0 A
    have hLAle : Real.log X ^ A ≤ Real.log X₀ ^ A := Real.rpow_le_rpow hL0.le hLle hA.le
    have hneg : Real.log X ^ (-A) = 1 / Real.log X ^ A := by
      rw [Real.rpow_neg hL0.le, one_div]
    have hr : 1 ≤ Real.log X₀ ^ A * (1 / Real.log X ^ A) := by
      rw [mul_one_div, one_le_div hLApos]
      exact hLAle
    have hKX : (2 * X₀ * Real.log (4 * X₀)) ^ 2 ≤ K * X * Real.log X ^ (-A) := by
      rw [hKdef, hneg]
      have h1 : (1 : ℝ) * 1 ≤ (Real.log X₀ ^ A * (1 / Real.log X ^ A)) * X :=
        mul_le_mul hr hX1 zero_le_one (by linarith)
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (2 * X₀ * Real.log (4 * X₀)))
      calc (2 * X₀ * Real.log (4 * X₀)) ^ 2
          = (2 * X₀ * Real.log (4 * X₀)) ^ 2 * (1 * 1) := by ring
        _ ≤ (2 * X₀ * Real.log (4 * X₀)) ^ 2 *
              ((Real.log X₀ ^ A * (1 / Real.log X ^ A)) * X) := h2
        _ = (2 * X₀ * Real.log (4 * X₀)) ^ 2 * Real.log X₀ ^ A * X *
              (1 / Real.log X ^ A) := by ring
    have hpos : 0 ≤ 6 * (max C₁ 0 + max C₂ 0) * X * Real.log X ^ (-A) :=
      mul_nonneg (mul_nonneg (by linarith) hX0.le) hLA
    calc ∫ α in Icc t (t + 1 / V) ∩ minorArcs X B B', ‖S X α‖ ^ 2
        ≤ (2 * X * Real.log (4 * X)) ^ 2 := htriv
      _ ≤ (2 * X₀ * Real.log (4 * X₀)) ^ 2 := hM
      _ ≤ K * X * Real.log X ^ (-A) := hKX
      _ ≤ (6 * (max C₁ 0 + max C₂ 0) + K) * X * Real.log X ^ (-A) := by
          have e : (6 * (max C₁ 0 + max C₂ 0) + K) * X * Real.log X ^ (-A) =
              6 * (max C₁ 0 + max C₂ 0) * X * Real.log X ^ (-A) + K * X * Real.log X ^ (-A) := by
            ring
          rw [e]
          linarith

end H4P.HL.C2.L2
