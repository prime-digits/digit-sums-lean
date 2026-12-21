import Mathlib
import DigitSums.H1.Spec
import DigitSums.H1.SpecB7LargeBase
import DigitSums.H1.B7LargeBaseWire
import DigitSums.H1.CoveringP1
import DigitSums.H1.Q13119.Spec
import DigitSums.H1.Q13119.SepElem
import DigitSums.H1.Q13119.SepSupport

/-!
# Q13119: named residual nodes for `thm:separated-blocks`, `thm:twofifths` (and the proved glue)

Everything here that is a `def ... : Prop` is an OPEN NODE: an exact Lean statement of a step of the printed
proof, NOT assumed anywhere and NOT proved.  The theorems are proved (0 sorry).

Paper1-v7.1.tex line anchors: `eq:blocks-lowmass` l. 405-407, `eq:blocks-harmonic` l. 459-466, `lem:entropy-half`
l. 641, proof of `thm:twofifths` l. 785.
-/

open Finset
open scoped BigOperators Classical

noncomputable section

namespace DigitSums.H1.Q13119NS.Nodes

open DigitSums.H1.Q13119NS.Spec
open DigitSums.H1.Spec (e Delta dnint heightAtLeast vonMangoldtC moebiusC liouville)
open B7LargeBaseWire (dft)

/-- `L = ⌈log_b(2N)⌉`, the number of digits and `P = b^L`. -/
def Lof (b N : ℕ) : ℕ := ⌈Real.logb (b : ℝ) (2 * N)⌉₊

/-- `D_X(ξ) = min_{j ≥ 1} (j + X ‖jξ‖)` (as an infimum; bounded below by 1). -/
def Dht (X ξ : ℝ) : ℝ := ⨅ j : {j : ℕ // 1 ≤ j}, (((j : ℕ) : ℝ) + X * dnint ((j : ℕ) * ξ))

/-- Hypotheses on `(b, α, r, θ, γ, C0)` of the first assertion of `thm:separated-blocks`. -/
def SepHyp (b : ℕ) (α : ℝ) (r : ℕ) (θ γ C0 : ℝ) : Prop :=
  2 ≤ b ∧ (∀ k : ℤ, ((b : ℝ) - 1) * α ≠ k) ∧ 1 ≤ r ∧ 1 / 3 < θ ∧ θ < 2 / 5 ∧ 0 < γ ∧ 0 ≤ C0 ∧
    γ * etaB b α < (2 - 5 * θ) / 8

/-- The admissible position sets at scale `N`. -/
def AdmJ (b : ℕ) (r : ℕ) (γ C0 : ℝ) (N : ℕ) (J : Finset ℕ) : Prop :=
  J ⊆ range (Lof b N) ∧ UnionOfIntervals J r ∧ |(J.card : ℝ) - γ * Real.logb (b : ℝ) N| ≤ C0

/-- NODE SB-1 (Fourier mass of a block phase): `‖F̂‖_1 ≤ N^{γ η_b(α) + o(1)}`
(proof l. 391-396: convolution of block transforms; harmonic summation over lifts). -/
def blocksMass : Prop :=
  ∀ (b : ℕ) (α : ℝ) (r : ℕ) (θ γ C0 : ℝ), SepHyp b α r θ γ C0 →
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ J : Finset ℕ, AdmJ b r γ C0 N J →
    ∑ h ∈ range (b ^ Lof b N), ‖dft (b ^ Lof b N) (blockPhase b α J) h‖
      ≤ K * (N : ℝ) ^ (γ * etaB b α + ε)

/-- NODE SB-2 (`eq:blocks-lowmass`): `‖F̂‖_∞ ≪ N^{-δ}` and
`Σ_{D_N(h/P) ≤ D} |F̂(h)| ≪ D^{1/2-δ}` for `2 ≤ D ≤ N^{.095}`. -/
def blocksLowMass : Prop :=
  ∀ (b : ℕ) (α : ℝ) (r : ℕ) (θ γ C0 : ℝ), SepHyp b α r θ γ C0 →
  ∃ δ K : ℝ, 0 < δ ∧ ∀ N : ℕ, 2 ≤ N → ∀ J : Finset ℕ, AdmJ b r γ C0 N J →
    (∀ h : ℕ, ‖dft (b ^ Lof b N) (blockPhase b α J) h‖ ≤ K * (N : ℝ) ^ (-δ)) ∧
    ∀ D : ℝ, 2 ≤ D → D ≤ (N : ℝ) ^ (0.095 : ℝ) →
      ∑ h ∈ (range (b ^ Lof b N)).filter
          (fun h : ℕ => Dht (N : ℝ) ((h : ℝ) / (b : ℝ) ^ Lof b N) ≤ D),
        ‖dft (b ^ Lof b N) (blockPhase b α J) h‖ ≤ K * D ^ (1 / 2 - δ)

/-- NODE SB-2b (remaining half of `eq:blocks-lowmass`; the sup-norm half is PROVED as
`DigitSums.H1.Q13119NS.SupNorm.blocksSupNorm`): `Σ_{D_N(h/P) ≤ D} |F̂(h)| ≪ D^{1/2-δ}` for `2 ≤ D ≤ N^{.095}`
(sampling / tree argument, l. 410-450). -/
def blocksLowMassSum : Prop :=
  ∀ (b : ℕ) (α : ℝ) (r : ℕ) (θ γ C0 : ℝ), SepHyp b α r θ γ C0 →
  ∃ δ K : ℝ, 0 < δ ∧ ∀ N : ℕ, 2 ≤ N → ∀ J : Finset ℕ, AdmJ b r γ C0 N J →
    ∀ D : ℝ, 2 ≤ D → D ≤ (N : ℝ) ^ (0.095 : ℝ) →
      ∑ h ∈ (range (b ^ Lof b N)).filter
          (fun h : ℕ => Dht (N : ℝ) ((h : ℝ) / (b : ℝ) ^ Lof b N) ≤ D),
        ‖dft (b ^ Lof b N) (blockPhase b α J) h‖ ≤ K * D ^ (1 / 2 - δ)

/-- NODE SB-3 (`eq:blocks-harmonic`): centred prime-modulus bound for one harmonic `n ↦ f(n) e(nξ)` on a dyadic
prime range `q ∈ (Q,2Q]`, `Q ≤ X^ϑ`, shell `[X,2X]`, `X ≥ N^{1-ρ}`; arbitrary units and subintervals per prime. -/
def blocksHarmonic : Prop :=
  ∀ ϑ w ε : ℝ, 1 / 3 ≤ ϑ → ϑ < 2 / 5 → 0 < w → w < (2 - 5 * ϑ) / 8 → 0 < ε →
  ∃ ρ K : ℝ, 0 < ρ ∧ ∀ f : ℕ → ℂ, IsArithWeight f →
    ∀ N : ℕ, 2 ≤ N → ∀ X Q ξ : ℝ, (N : ℝ) ^ (1 - ρ) ≤ X → X ≤ N → 1 ≤ Q → Q ≤ X ^ ϑ →
    ∀ (a Lq Uq : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) → (∀ q, X ≤ (Lq q : ℝ)) →
      (∀ q, (Uq q : ℝ) ≤ 2 * X) →
      ∑ q ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun q : ℕ => q.Prime ∧ Q < (q : ℝ)),
          ‖Delta (fun n => f n * e ((n : ℝ) * ξ)) (Lq q) (Uq q) q (a q)‖
        ≤ K * X ^ (1 + ε) *
          (if Dht X ξ ≤ X ^ (1 / 12 : ℝ) then Dht X ξ ^ (-(1 / 2 : ℝ)) + X ^ (-w) else X ^ (-w))

/-- NODE SB-4 (assembly of `thm:separated-blocks`, first assertion): Fourier expansion modulo `P = b^L`,
shell decomposition, clipping of the shell vectors at `X^{1-w}`, Hölder interpolation (proved below as
`holder_step`) and Parseval (`Covering.parseval_dft_sq`). -/
def sepBlocksMainAssembly : Prop := blocksMass → blocksLowMass → blocksHarmonic → sepBlocksMain

/-- NODE SB-5 (assembly of the second assertion; the very small heights are absent by
`DigitSums.H1.Q13119NS.SepSupport.blockPhase_height`, proved). -/
def sepBlocksEvenAssembly : Prop := blocksMass → blocksHarmonic → sepBlocksEven

/-- NODE TF-1 (`lem:entropy-half`): `η_b(α) ≤ 1/18`, `(b-1)α ∉ ℤ` give `1 < p < 2`, `γ < η/2`,
`Σ_h |F̂_L(h)|^p ≪ b^{(2-p)γL}`. -/
def entropyHalf : Prop :=
  ∀ (b : ℕ) (α : ℝ), 2 ≤ b → (∀ k : ℤ, ((b : ℝ) - 1) * α ≠ k) → etaB b α ≤ 1 / 18 →
  ∃ p γ K : ℝ, 1 < p ∧ p < 2 ∧ γ < etaB b α / 2 ∧ ∀ L : ℕ,
    ∑ h ∈ range (b ^ L), ‖FhatL b α L h‖ ^ p ≤ K * (b : ℝ) ^ ((2 - p) * γ * L)

/-- NODE TF-2 (assembly of `thm:twofifths`, proof l. 785-815): the full word, `blocksHarmonic`,
`blocksLowMass`, `entropyHalf` and the Hölder/Parseval step. -/
def twofifthsAssembly : Prop := blocksHarmonic → blocksLowMass → entropyHalf → twofifthsStatement

/-! ## Proved glue -/

/-- **Very small heights are absent** (2-adic alternative of `thm:separated-blocks`): for even `b`, `α = 1/2`,
nonempty `J ⊆ [0,L)` with `k = 1 + max J`, `D < min(2^k, N/b^k)`: no frequency with `D_N(h/b^L) ≤ D` carries
a nonzero coefficient. -/
theorem lowHeightsAbsent (b L : ℕ) (hb : 2 ≤ b) (hbe : Even b) (J : Finset ℕ) (hJ : J ⊆ range L)
    (hne : J.Nonempty) (N D : ℝ) (hN : 0 ≤ N)
    (hD : D < min ((2 : ℝ) ^ (J.max' hne + 1)) (N / (b : ℝ) ^ (J.max' hne + 1))) (h : ℕ)
    (hle : ∃ j : ℕ, 1 ≤ j ∧ (j : ℝ) + N * dnint ((j : ℝ) * ((h : ℝ) / (b : ℝ) ^ L)) ≤ D) :
    dft (b ^ L) (blockPhase b (1 / 2) J) h = 0 := by
  by_contra hnz
  have := DigitSums.H1.Q13119NS.SepSupport.blockPhase_height b L hb hbe J hJ hne h hnz N hN
  obtain ⟨j, hj, hjle⟩ := hle
  have := this j hj
  linarith

/-- **Hölder step of the proof of `thm:twofifths`** (l. 810-812):
`Σ_h |F̂(h) S(h)| ≤ ‖F̂‖_p ‖S‖_∞^{(2-p)/p} ‖S‖_2^{2(p-1)/p}` for `1 ≤ p < 2`, `|S(h)| ≤ M`. -/
theorem holder_step (P : ℕ) (F S : ℕ → ℂ) (p M : ℝ) (hp1 : 1 ≤ p) (hp2 : p < 2) (hM0 : 0 ≤ M)
    (hSM : ∀ h ∈ range P, ‖S h‖ ≤ M) :
    ‖∑ h ∈ range P, F h * S h‖ ≤
      (∑ h ∈ range P, ‖F h‖ ^ p) ^ (1 / p) * M ^ ((2 - p) / p) *
        (∑ h ∈ range P, ‖S h‖ ^ 2) ^ ((p - 1) / p) := by
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_mul]
  exact DigitSums.H1.Covering.holder_Lp_interp_bound (range P) (fun h => ‖F h‖) (fun h => ‖S h‖) p M
    hp1 hp2 (fun h _ => norm_nonneg _) (fun h _ => norm_nonneg _) hM0 hSM

end DigitSums.H1.Q13119NS.Nodes
