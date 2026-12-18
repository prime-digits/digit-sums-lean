import DigitSums.H4P.HL.E.H0d_R15Scale

/-!
# Node H0d (Duet E seat `h0d`): the boundary strip restricted to `b' ≤ ⌊B_Pel⌋₊`

Paper: v7.3 (`notes/duet/out/D/h4-v7.2/H4-final-v7.3.tex`), proof of Theorems 1.1/1.2, the
boundary strip and the change of variables `z = u + n` (v7.1 l.552–558, same text in v7.3).

## The problem with D's `R15.BoundaryStrip`

D's `BoundaryStrip K κ d k η w` (`D/R15_Contradiction.lean` l.732) quantifies over **all** `B`
(`∀ Q B : ℕ, …, ∀ b' ∈ Icc 1 B`). For `b'` large, `q = q' W^{b'}` makes `q L₀ > N_*`, and then
the "boundary strip" `strip N_* q L₀` is the whole window `U1win N_* q L₀`: the statement then
asks for the full `U¹`-mass to be `o(X'²)`, a case the paper's argument for the strip
(`lem:majorant-m4` at scale `L₀`, l.553) does not cover; the paper only uses `b' ≤ B_Pel`.
The node R15 only ever applies it with `B = ⌊K.Bpel⌋₊` (the `b'` produced by Peluse's
step lie in `[1, ⌊B_Pel⌋₊]`).

## The fix (stated here; D's file is not edited)

* `BoundaryStripB` — D's statement with `b' ∈ Icc 1 ⌊K.Bpel⌋₊` (no `B`).
* `ParsevalSumB` — D's `ParsevalSum` with the same restriction.
* `parsevalSumB_of` — D's `parsevalSum_of` (R13 + the strip ⇒ the Parseval sum), same proof.
* `parsevalSumB_of_full` — D's `ParsevalSum` implies `ParsevalSumB`.
* `NodeHypsB`, `vbuSmall_k_of_nodesB` — D's node R15 (`vbuSmall_k_of_nodes`, uniform in
  `X^η ≤ H ≤ X^{1/d}`) with `BoundaryStrip` replaced by `BoundaryStripB`: proved from
  `H0d_R15Scale.vbuSmallG_k_of_nodes` at the range `X^η ≤ H ≤ X^{1/d}`. So R15 needs only the
  restricted strip bound.
-/

open Finset Filter Topology Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3
open H4P.HL.D.R15

namespace H4P.HL.E.H0d

/-- D's `R15.BoundaryStrip` with `b' ≤ ⌊B_Pel⌋₊` (the corrected child; l.553). -/
def BoundaryStripB (K : KappaData) (κ : ℝ) (d k : ℕ) (η : ℝ) (w : ℝ → ℕ) : Prop :=
  ∀ Q : ℕ, ∀ ε : ℝ, 0 < ε → EvU d η w fun X H b r =>
    ∀ q' ∈ Icc 1 Q, ∀ b' ∈ Icc 1 ⌊K.Bpel⌋₊,
      ∑ y ∈ yWin (Xp (w X) X) \ H4P.HL.D.R15.Ew (w X) X, ∑ u ∈ uWin (Xp (w X) X) (Ns d (w X) H),
        (1 / (Ns d (w X) H : ℝ)) * ∑ x ∈ strip (Ns d (w X) H) (q' * primorial (w X) ^ b')
            (L0 K κ k (w X) H),
          avgL (q' * primorial (w X) ^ b') (L0 K κ k (w X) H) (FkU d k (w X) X H b r y u) x ^ 2
        ≤ ε * Xp (w X) X ^ 2

/-- D's `R15.ParsevalSum` with `b' ≤ ⌊B_Pel⌋₊`. -/
def ParsevalSumB (K : KappaData) (κ : ℝ) (d k : ℕ) (η : ℝ) (w : ℝ → ℕ) : Prop :=
  ∀ Q : ℕ, ∀ ε : ℝ, 0 < ε → EvU d η w fun X H b r =>
    ∀ q' ∈ Icc 1 Q, ∀ b' ∈ Icc 1 ⌊K.Bpel⌋₊,
      ∑ y ∈ yWin (Xp (w X) X) \ H4P.HL.D.R15.Ew (w X) X, ∑ u ∈ uWin (Xp (w X) X) (Ns d (w X) H),
        U1sq (Ns d (w X) H) (q' * primorial (w X) ^ b') (L0 K κ k (w X) H)
          (FkU d k (w X) X H b r y u) ≤ ε * Xp (w X) X ^ 2

theorem parsevalSumB_of_full {K : KappaData} {κ : ℝ} {d k : ℕ} {η : ℝ} {w : ℝ → ℕ}
    (h : ParsevalSum K κ d k η w) : ParsevalSumB K κ d k η w :=
  fun Q ε hε => h Q ⌊K.Bpel⌋₊ ε hε

/-- **R13 + the restricted boundary strip give the restricted Parseval sum** (l.552–556; D's
`parsevalSum_of`, same proof). -/
theorem parsevalSumB_of (K : KappaData) (κ : ℝ) (d k : ℕ) (η : ℝ) (w : ℝ → ℕ)
    (h13 : ParsevalSharp K κ d k η w) (hbd : BoundaryStripB K κ d k η w) :
    ParsevalSumB K κ d k η w := by
  classical
  intro Q ε hε
  filter_upwards [h13 Q ⌊K.Bpel⌋₊ (ε / 2) (by positivity), hbd Q (ε / 2) (by positivity)]
    with X h13X hbdX
  intro H b r hval q' hq' b' hb'
  set q := q' * primorial (w X) ^ b'
  set L := L0 K κ k (w X) H
  set N := Ns d (w X) H
  set Y := yWin (Xp (w X) X)
  set E := H4P.HL.D.R15.Ew (w X) X
  set U := uWin (Xp (w X) X) N
  set Z := (U ×ˢ Icc (1 : ℤ) N).image (fun p => p.1 + p.2)
  have hsplit : ∀ y u, U1sq N q L (FkU d k (w X) X H b r y u) =
      (1 / (N : ℝ)) * ∑ x ∈ (U1win N q L).filter
          (fun x => 1 ≤ x ∧ x + ((q * L : ℕ) : ℤ) ≤ N),
          avgL q L (FkU d k (w X) X H b r y u) x ^ 2 +
        (1 / (N : ℝ)) * ∑ x ∈ strip N q L, avgL q L (FkU d k (w X) X H b r y u) x ^ 2 := by
    intro y u
    unfold U1sq strip
    rw [← mul_add, sum_filter_add_sum_filter_not]
  have hint : ∑ y ∈ Y \ E, ∑ u ∈ U, (1 / (N : ℝ)) * ∑ x ∈ (U1win N q L).filter
      (fun x => 1 ≤ x ∧ x + ((q * L : ℕ) : ℤ) ≤ N),
        avgL q L (FkU d k (w X) X H b r y u) x ^ 2 ≤ ε / 2 * Xp (w X) X ^ 2 := by
    refine le_trans ?_ (h13X H b r hval q' hq' b' hb' Z)
    refine (sum_le_sum fun y _ => interior_le d k (w X) X H b r q L y U).trans ?_
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ =>
      sum_nonneg fun _ _ => sq_nonneg _
  have hbd' := hbdX H b r hval q' hq' b' hb'
  calc ∑ y ∈ Y \ E, ∑ u ∈ U, U1sq N q L (FkU d k (w X) X H b r y u)
      = ∑ y ∈ Y \ E, ∑ u ∈ U, (1 / (N : ℝ)) * ∑ x ∈ (U1win N q L).filter
          (fun x => 1 ≤ x ∧ x + ((q * L : ℕ) : ℤ) ≤ N),
            avgL q L (FkU d k (w X) X H b r y u) x ^ 2 +
        ∑ y ∈ Y \ E, ∑ u ∈ U, (1 / (N : ℝ)) * ∑ x ∈ strip N q L,
            avgL q L (FkU d k (w X) X H b r y u) x ^ 2 := by
        simp only [hsplit, sum_add_distrib]
    _ ≤ ε / 2 * Xp (w X) X ^ 2 + ε / 2 * Xp (w X) X ^ 2 := add_le_add hint hbd'
    _ = ε * Xp (w X) X ^ 2 := by ring

/-! ## The uniform node R15 with the restricted strip -/

/-- The uniform range `X^η ≤ H ≤ X^{1/d}` as a range predicate. -/
def UniR (d : ℕ) (η : ℝ) : ℝ → ℕ → Prop :=
  fun X H => X ^ η ≤ (H : ℝ) ∧ (H : ℝ) ≤ X ^ (1 / (d : ℝ))

theorem evUG_uniR_of_evU {d : ℕ} {η : ℝ} {w : ℝ → ℕ} {P : ℝ → ℕ → ℕ → ℕ → Prop}
    (h : EvU d η w P) : EvUG d (UniR d η) w P := by
  filter_upwards [h] with X hX
  rintro H b r ⟨⟨h1, h2⟩, hp⟩
  exact hX H b r ⟨h1, h2, hp⟩

/-- D's `NodeHyps` with `BoundaryStrip` replaced by `BoundaryStripB`. -/
structure NodeHypsB (K : KappaData) (κ : ℝ) (d k : ℕ) (η : ℝ) (w : ℝ → ℕ) : Prop where
  second : SecondMoment d k η w
  transfer : TransferT1 K κ d k η w
  peluse : PeluseStep K d k η w
  sharp : ParsevalSharp K κ d k η w
  boundary : BoundaryStripB K κ d k η w

/-- **Node R15 with the restricted boundary strip** (D's `vbuSmall_k_of_nodes` with
`BoundaryStripB` in place of `BoundaryStrip`): `max_{(b,r) adm} Ṽ^bu_k → 0` uniformly in
`X^η ≤ H ≤ X^{1/d}`. -/
theorem vbuSmall_k_of_nodesB (K : KappaData) (κ : ℝ) (hκ : K.Admissible κ) (d k : ℕ)
    (hd : 2 ≤ d) (hk : 1 ≤ k) (hkd : k ≤ d) (η : ℝ) (hη : 0 < η) (w : ℝ → ℕ)
    (hw : Tendsto w atTop atTop)
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X)
    (hN : NodeHypsB K κ d k η w) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ H : ℕ,
      X ^ η ≤ (H : ℝ) → (H : ℝ) ≤ X ^ (1 / (d : ℝ)) →
        C3.R5BU.VmaxAllBU d k (w X) X H ≤ ε := by
  intro ε hε
  have hRg : ∀ᶠ X : ℝ in atTop, ∀ H : ℕ, UniR d η X H →
      X ^ η ≤ (H : ℝ) ∧ (H : ℝ) ≤ X ^ (1 / (d : ℝ)) :=
    Filter.Eventually.of_forall fun X H hH => hH
  have hPB := parsevalSumB_of K κ d k η w hN.sharp hN.boundary
  have hNG : NodeHypsG K κ d k (UniR d η) w :=
    ⟨secondMomentG_of hRg hN.second, transferT1G_of hRg K κ hN.transfer,
      peluseStepG_of hRg K hN.peluse,
      fun Q ε' hε' => evUG_uniR_of_evU (hPB Q ε' hε')⟩
  filter_upwards [vbuSmallG_k_of_nodes K κ hκ d k hd hk hkd η hη (UniR d η) hRg w hw hWlog hNG
    ε hε] with X hX H h1 h2
  exact hX H ⟨h1, h2⟩

end H4P.HL.E.H0d
