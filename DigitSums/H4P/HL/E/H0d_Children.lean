import DigitSums.H4P.HL.D.R13_PairCorr

/-!
# Node H0d.1 (Duet E seat): R15's child statements over a general range of `H`

Paper: `notes/duet/out/D/h4-v7.2/H4-final-v7.3.tex` (v7.3), `thm:main-grh` item (2), second
sentence (l.78), `rem:uncond-obstruction` (l.244), the remark in the proof of Theorems 1.1/1.2
(l.353: "step `k ∈ {2,…,d}` uses `eq:all-center-L2` solely at scale `V = H^k ≥ H^2`") and
`lem:parseval-sharp` (l.260–262: hypothesis "`eq:all-center-L2` holds at scale `V = H^k`").

D's child statements of R15 (`D/R15_Contradiction.lean`: `SecondMoment`, `TransferT1`,
`PeluseStep`, `ParsevalSum`; `D/R13_PairCorr.lean`: `PairCorrMS`) are all "for large `X`,
uniformly in the data of l.531", with the range `X^η ≤ H ≤ X^{1/d}` built into `R15.Valid`.
Item (2) of `thm:main-grh` only concerns the single scale `H = ⌊X^{1/d}⌋`, and step `k = 1` has
the all-center bound only at that scale. So this file restates the same child statements over a
general range predicate `Rg : ℝ → ℕ → Prop` (`ValidG`, `EvUG`), with the **same bodies**, and
proves:

* `evUG_of_evU` — D's uniform form implies the `Rg` form whenever `Rg ⊆ [X^η, X^{1/d}]`
  eventually; hence `secondMomentG_of`, `transferT1G_of`, `peluseStepG_of`, `pairCorrMSG_of`.
* `parsevalSumG_of_pairCorrG` — D's `R13.parsevalSum_of_pairCorr` over a general range
  (same proof; it is pointwise in `(X, H, b, r)`).
* `NatRg d` (the natural scale `H = ⌊X^{1/d}⌋`) and `natRg_in_range`.

Everything here is elementary; there are no new Inputs.
-/

open Finset Filter Topology Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3
open H4P.HL.D.R15 H4P.HL.D.R13

namespace H4P.HL.E.H0d

/-! ## Ranges of `H` -/

/-- The data of l.531 with the range of `H` given by `Rg`: `Rg X H` and `(b, r)` admissible. -/
def ValidG (d : ℕ) (Rg : ℝ → ℕ → Prop) (w : ℝ → ℕ) (X : ℝ) (H b r : ℕ) : Prop :=
  Rg X H ∧ (r, b) ∈ C3.R5BU.admPairsBU d (w X)

/-- "For all large `X`, uniformly in the data of l.531 with `H` in the range `Rg`". -/
def EvUG (d : ℕ) (Rg : ℝ → ℕ → Prop) (w : ℝ → ℕ) (P : ℝ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ H b r : ℕ, ValidG d Rg w X H b r → P X H b r

/-- The natural scale `H = ⌊X^{1/d}⌋` (`thm:main-grh`, l.75–78). -/
def NatRg (d : ℕ) : ℝ → ℕ → Prop := fun X H => H = ⌊X ^ (1 / (d : ℝ))⌋₊

/-- D's uniform form gives the `Rg` form when `Rg X H` forces `X^η ≤ H ≤ X^{1/d}` for large `X`. -/
theorem evUG_of_evU {d : ℕ} {η : ℝ} {Rg : ℝ → ℕ → Prop} {w : ℝ → ℕ}
    (hRg : ∀ᶠ X : ℝ in atTop, ∀ H : ℕ, Rg X H → X ^ η ≤ (H : ℝ) ∧ (H : ℝ) ≤ X ^ (1 / (d : ℝ)))
    {P : ℝ → ℕ → ℕ → ℕ → Prop} (h : EvU d η w P) : EvUG d Rg w P := by
  filter_upwards [h, hRg] with X hX hR
  rintro H b r ⟨hH, hp⟩
  obtain ⟨h1, h2⟩ := hR H hH
  exact hX H b r ⟨h1, h2, hp⟩

/-- The natural scale lies in `[X^η, X^{1/d}]` for large `X` when it is admissible for `η`
(e.g. `η = 1/(2d)`, Duet C's `natural_scale_admissible_half`). -/
theorem natRg_in_range (d : ℕ) {η : ℝ}
    (hadm : AdmissibleScale d η (fun X => ⌊X ^ (1 / (d : ℝ))⌋₊)) :
    ∀ᶠ X : ℝ in atTop, ∀ H : ℕ, NatRg d X H → X ^ η ≤ (H : ℝ) ∧ (H : ℝ) ≤ X ^ (1 / (d : ℝ)) := by
  filter_upwards [hadm] with X hX H hH
  have hH' : H = ⌊X ^ (1 / (d : ℝ))⌋₊ := hH
  subst hH'
  exact hX

/-! ## The child statements over a range (bodies copied from D's R15/R13, `EvU ↦ EvUG`) -/

/-- D's `R15.SecondMoment` (Selberg's upper sieve, l.534) over the range `Rg`. -/
def SecondMomentG (d k : ℕ) (Rg : ℝ → ℕ → Prop) (w : ℝ → ℕ) : Prop :=
  ∃ C : ℝ, EvUG d Rg w fun X H b r =>
    ∑ y ∈ yWin (Xp (w X) X), ∑ u ∈ uWin (Xp (w X) X) (Ns d (w X) H),
      Phi d k (w X) X H b r y u ^ 2 ≤ C * Xp (w X) X ^ 2

/-- D's `R15.TransferT1` (R9 applied with R8, l.538–543) over the range `Rg`. -/
def TransferT1G (K : KappaData) (κ : ℝ) (d k : ℕ) (Rg : ℝ → ℕ → Prop) (w : ℝ → ℕ) : Prop :=
  ∃ Cs : ℝ, 0 < Cs ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → EvUG d Rg w fun X H b r =>
    ∀ y ∈ yWin (Xp (w X) X) \ H4P.HL.D.R15.Ew (w X) X, ∀ u ∈ uWin (Xp (w X) X) (Ns d (w X) H),
      δ ≤ |Phi d k (w X) X H b r y u| →
        ∃ G : ℕ → ℤ → ℝ, Bounded1 (Ns d (w X) H) G ∧
          (Cs ^ (d + 1))⁻¹ * δ / 2 ≤ |pelG d k (w X) H r G| ∧
          ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ qMax K κ (w X) →
            U1sq (Ns d (w X) H) q (L0 K κ k (w X) H)
              (fun n => FkU d k (w X) X H b r y u n - Cs * G k n) ≤ ε

/-- D's `R15.PeluseStep` (R10, Peluse [Pel20, Thm 3.3] applied, l.545) over the range `Rg`. -/
def PeluseStepG (K : KappaData) (d k : ℕ) (Rg : ℝ → ℕ → Prop) (w : ℝ → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ Q : ℕ, ∃ c c₀ : ℝ, 0 < c ∧ 0 < c₀ ∧ EvUG d Rg w fun X H _b r =>
    ∀ G : ℕ → ℤ → ℝ, Bounded1 (Ns d (w X) H) G → δ ≤ |pelG d k (w X) H r G| →
      ∃ q' ∈ Icc 1 Q, ∃ b' ∈ Icc 1 ⌊K.Bpel⌋₊, ∃ N' : ℕ, 1 ≤ N' ∧
        c * (2 * (Hp (w X) H : ℝ)) ^ k * (δ / primorial (w X)) ^ K.Cpel ≤ N' ∧
        c₀ ≤ (1 / (Ns d (w X) H : ℝ)) *
          ∑ n ∈ Icc (1 - ((q' * primorial (w X) ^ b' * N' : ℕ) : ℤ)) (Ns d (w X) H),
            |(1 / (N' : ℝ)) * ∑ z ∈ Icc 1 N',
              G k (n + ((q' * primorial (w X) ^ b' : ℕ) : ℤ) * z)|

/-- D's `R15.ParsevalSum` (R13 with the strip and `z = u + n`, l.552–558) over the range `Rg`. -/
def ParsevalSumG (K : KappaData) (κ : ℝ) (d k : ℕ) (Rg : ℝ → ℕ → Prop) (w : ℝ → ℕ) : Prop :=
  ∀ Q B : ℕ, ∀ ε : ℝ, 0 < ε → EvUG d Rg w fun X H b r =>
    ∀ q' ∈ Icc 1 Q, ∀ b' ∈ Icc 1 B,
      ∑ y ∈ yWin (Xp (w X) X) \ H4P.HL.D.R15.Ew (w X) X, ∑ u ∈ uWin (Xp (w X) X) (Ns d (w X) H),
        U1sq (Ns d (w X) H) (q' * primorial (w X) ^ b') (L0 K κ k (w X) H)
          (FkU d k (w X) X H b r y u) ≤ ε * Xp (w X) X ^ 2

/-- `ParsevalSumG` restricted to the exponents `b' ≤ ⌊B_Pel⌋₊` that R15 actually uses
(`Bn = ⌊K.Bpel⌋₊` in `vbuSmallG_k_of_nodes`; Peluse's step only produces `b' ∈ [1, ⌊B_Pel⌋₊]`).
This is the form of the child consumed by `H0d_R15Scale`; it is implied by `ParsevalSumG`
(`parsevalSumBG_of_G`). The restriction matters for D's `BoundaryStrip`, which quantifies over
all `B` (see `H0d_Boundary.lean`). -/
def ParsevalSumBG (K : KappaData) (κ : ℝ) (d k : ℕ) (Rg : ℝ → ℕ → Prop) (w : ℝ → ℕ) : Prop :=
  ∀ Q : ℕ, ∀ ε : ℝ, 0 < ε → EvUG d Rg w fun X H b r =>
    ∀ q' ∈ Icc 1 Q, ∀ b' ∈ Icc 1 ⌊K.Bpel⌋₊,
      ∑ y ∈ yWin (Xp (w X) X) \ H4P.HL.D.R15.Ew (w X) X, ∑ u ∈ uWin (Xp (w X) X) (Ns d (w X) H),
        U1sq (Ns d (w X) H) (q' * primorial (w X) ^ b') (L0 K κ k (w X) H)
          (FkU d k (w X) X H b r y u) ≤ ε * Xp (w X) X ^ 2

theorem parsevalSumBG_of_G {K : KappaData} {κ : ℝ} {d k : ℕ} {Rg : ℝ → ℕ → Prop} {w : ℝ → ℕ}
    (h : ParsevalSumG K κ d k Rg w) : ParsevalSumBG K κ d k Rg w :=
  fun Q ε hε => h Q ⌊K.Bpel⌋₊ ε hε

/-- D's `R13.PairCorrMS` (R13, `lem:parseval-sharp` in its all-`y` form) over the range `Rg`. -/
def PairCorrMSG (K : KappaData) (κ : ℝ) (d k : ℕ) (Rg : ℝ → ℕ → Prop) (w : ℝ → ℕ) : Prop :=
  ∀ Q B : ℕ, ∀ ε : ℝ, 0 < ε → EvUG d Rg w fun X H b r =>
    ∀ q' ∈ Icc 1 Q, ∀ b' ∈ Icc 1 B,
      PsiT (q' * primorial (w X) ^ b') (L0 K κ k (w X) H) (Icc 1 (L0 K κ k (w X) H))
        (corrZ (fZ d k (w X) b r X)) ≤ ε * Xp (w X) X ^ 2

/-! ## D's uniform children give the range forms -/

section Bridges

variable {d k : ℕ} {η : ℝ} {Rg : ℝ → ℕ → Prop} {w : ℝ → ℕ}
  (hRg : ∀ᶠ X : ℝ in atTop, ∀ H : ℕ, Rg X H → X ^ η ≤ (H : ℝ) ∧ (H : ℝ) ≤ X ^ (1 / (d : ℝ)))
include hRg

theorem secondMomentG_of (h : SecondMoment d k η w) : SecondMomentG d k Rg w := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, evUG_of_evU hRg hC⟩

theorem transferT1G_of (K : KappaData) (κ : ℝ) (h : TransferT1 K κ d k η w) :
    TransferT1G K κ d k Rg w := by
  obtain ⟨Cs, hCs, hT⟩ := h
  exact ⟨Cs, hCs, fun δ hδ hδ1 ε hε hε1 => evUG_of_evU hRg (hT δ hδ hδ1 ε hε hε1)⟩

theorem peluseStepG_of (K : KappaData) (h : PeluseStep K d k η w) : PeluseStepG K d k Rg w := by
  intro δ hδ hδ1
  obtain ⟨Q, c, c₀, hc, hc₀, hev⟩ := h δ hδ hδ1
  exact ⟨Q, c, c₀, hc, hc₀, evUG_of_evU hRg hev⟩

theorem pairCorrMSG_of (K : KappaData) (κ : ℝ) (h : PairCorrMS K κ d k η w) :
    PairCorrMSG K κ d k Rg w :=
  fun Q B ε hε => evUG_of_evU hRg (h Q B ε hε)

end Bridges

/-! ## R13 (all-`y` form) ⇒ `ParsevalSum`, over any range -/

/-- D's `R13.parsevalSum_of_pairCorr` over the range `Rg` (same proof: pointwise in the data). -/
theorem parsevalSumG_of_pairCorrG (K : KappaData) (κ : ℝ) (d k : ℕ) (Rg : ℝ → ℕ → Prop)
    (w : ℝ → ℕ) (h : PairCorrMSG K κ d k Rg w) : ParsevalSumG K κ d k Rg w := by
  intro Q B ε hε
  filter_upwards [h Q B ε hε, eventually_gt_atTop (0 : ℝ)] with X hX hX0
  intro H b r hval q' hq' b' hb'
  have hfs := fZ_support d k (w X) b r X hX0
  have hcorr : corrZ (fZ d k (w X) b r X) =
      corr (H4P.HL.D.R13.Sf d (w X) X) (fZ d k (w X) b r X) :=
    funext (corrZ_eq _ _ hfs)
  simp only [U1sq, FkU_eq]
  refine le_trans (sum_U1_le (H4P.HL.D.R13.Sf d (w X) X) (fZ d k (w X) b r X) hfs
    (Ns d (w X) H) (q' * primorial (w X) ^ b') (L0 K κ k (w X) H) _ _ _) ?_
  rw [← hcorr]
  exact hX H b r hval q' hq' b' hb'

end H4P.HL.E.H0d
