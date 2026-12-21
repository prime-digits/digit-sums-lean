import DigitSums.H4P.SpecD5.LMS_Carry
import DigitSums.H4P.SpecD5.LMS_Product
import DigitSums.H4P.SpecD5.LMS_KernelWindow
import DigitSums.H4P.SpecD5.LMS_OneStep

/-!
# Q13046: the hypothesis nodes of N3.9 Step 3 and the Step 3 claims (statements only)

* `SamplingNode` (N3.5, `lem:sampling`): `L^p` sampling, the case of frequencies in `[-n, 0]`
  of [Zyg02, Chapter X] Bernstein's inequality in `L^p(𝕋)`.  Literature node: exact source
  [Zyg02, Ch. X] (A. Zygmund, Trigonometric Series, Vol. II, Ch. X), no Mathlib counterpart.
* `ArcNode` (N3.8, `lem:arc`, under GRH): from `lem:selberg` (N3.6) [Dav00 Ch. 16, 17, 19, 20]
  and `lem:kernel` (N3.7, proved: `window_kernel_domination`) and Gauss sums.
* `Step3Node`: the three claims `eq:arc-i`, `eq:arc-ii`, `eq:arc-iii` of Step 3 (paper, app:lms).
  This is an INTERNAL paper result, so it is NOT a hypothesis of the final theorem: it is the open
  residual of this run (to be proved from `SamplingNode`, `ArcNode`, Dirichlet approximation,
  `supdecay`, `onestep`).  Only the reduction `TruncWindowNode ⇐ Step3Node` is proved here.
-/

open Finset
open H4P.SpecHL H4P.SpecD5 H4P.SpecD5.LMS

namespace H4P.SpecD5.LMS.S3

/-- The window vector `(W_U[a](m))_{m<N}` in Euclidean space. -/
noncomputable def wv (s : Finset ℕ) (a : ℕ → ℂ) (U N : ℕ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (fun i => H4P.HL.D.G10.Gw s a U i)

/-- `t^{(η)}_n = e(nη)` (the paper's `t^{(η)}`). -/
noncomputable def tseq (η : ℝ) (n : ℕ) : ℂ := e ((n : ℝ) * η)

/-- **N3.5 `lem:sampling`** (hypothesis node). `T(x) = ∑_{r≤n} c_r e(-r x)` has frequencies in
`[-n, 0] ⊆ [-n, n]`; points `y_i` are `δ`-separated in `ℝ/ℤ`, `x_i` within `δ/2` of `y_i`
(this is the paper's `sup_{‖x-y_i‖≤δ/2}` stated through arbitrary points `x_i` of the balls). -/
def SamplingNode : Prop :=
  ∀ (n : ℕ) (c : ℕ → ℂ) (p δ : ℝ) (R : ℕ) (y x : Fin R → ℝ), 1 ≤ p → 0 < δ → δ ≤ 1 →
    (∀ i j, i ≠ j → δ ≤ nd (y i - y j)) → (∀ i, nd (x i - y i) ≤ δ / 2) →
    ∑ i, ‖∑ r ∈ range (n + 1), c r * e (-(r : ℝ) * x i)‖ ^ p ≤
      (δ⁻¹ + 2 * Real.pi * p * n) *
        ∫ t in (0 : ℝ)..1, ‖∑ r ∈ range (n + 1), c r * e (-(r : ℝ) * t)‖ ^ p

/-- **N3.8 `lem:arc`** (hypothesis node, under GRH). `‖F‖² = ∑_m |F(m)|²` over `m < ⌊4X⌋+1+U`
(all other windows vanish). -/
def ArcNode : Prop :=
  Lit_Alp26_GRH → ∃ C2 : ℝ, 0 < C2 ∧ ∀ (X : ℝ) (U q : ℕ) (a : ℤ) (η : ℝ), 2 ≤ U → (U : ℝ) ≤ X →
    1 ≤ q → (q : ℝ) ≤ X → IsCoprime a (q : ℤ) → |η| ≤ 1 / 2 →
    ∑ m ∈ range (⌊4 * X⌋₊ + 1 + U),
        ‖H4P.HL.D.G10.Gw (lmsSet X) (coefA ((a : ℝ) / q + η)) U m -
          ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) *
            H4P.HL.D.G10.Gw (lmsSet X) (tseq η) U m‖ ^ 2 ≤
      C2 * q * X * (U : ℝ) ^ 2 * (1 / (U : ℝ) + |η|) * Real.log (2 * X) ^ 4

/-- **Step 3 claims** `eq:arc-i`, `eq:arc-ii`, `eq:arc-iii` (INTERNAL; open residual). For `(b,γ)`
with `H(p,ω)`, `1<p<2`, `ω<(2-p)/4`, and the sup-decay `(κ, C_κ)`; `W_h = W_U[a^{(θ+h/Q)}]`,
`Q = b^L` (with `Q ≤ 2bUX`, so `log Q ≪ log X`), `M_h` the `μ(q)/φ(q) W_U[t^{(η_h)}]` terms (zero off the major arcs `Maj`). -/
def Step3Node : Prop :=
  ∀ (b : ℕ) (γ p ω CH κ Cκ : ℝ), 2 ≤ b → 1 < p → p < 2 → 0 ≤ ω → ω < (2 - p) / 4 →
    (∀ k : ℕ, 1 ≤ k → ∀ y : ℝ, Fk b γ p k y ≤ CH * (b : ℝ) ^ (ω * k)) → 0 < κ → 0 < Cκ →
    (∀ (i₀ k : ℕ) (x : ℝ), ‖∏ i ∈ Finset.Ico i₀ (i₀ + k), phiB b (γ - (b : ℝ) ^ i * x)‖ ≤
        Cκ * (b : ℝ) ^ (-(κ * k))) →
    ∃ C3 C4 C5 : ℝ, 0 < C3 ∧ 0 < C4 ∧ 0 < C5 ∧
      ∀ (X : ℝ) (U L : ℕ) (θ : ℝ), 2 ≤ X → 16 * b ^ 2 ≤ U → (U : ℝ) ≤ X → U ≤ b ^ L →
        (b : ℝ) ^ L ≤ 2 * (b : ℝ) * U * X → 1 ≤ L →
        ∃ M : ℕ → EuclideanSpace ℂ (Fin (⌊4 * X⌋₊ + 1 + U)),
          (∀ h ∈ range (b ^ L),
            ‖wv (lmsSet X) (coefA (θ + (h : ℝ) / (b : ℝ) ^ L)) U (⌊4 * X⌋₊ + 1 + U) - M h‖ ^ 2 ≤
              C3 * X * (U : ℝ) ^ (3 / 2 : ℝ) * Real.log (2 * X) ^ 4) ∧
          (∑ h ∈ range (b ^ L),
            ‖wv (lmsSet X) (coefA (θ + (h : ℝ) / (b : ℝ) ^ L)) U (⌊4 * X⌋₊ + 1 + U) - M h‖ ^ 2 ≤
              C4 * X * ((b : ℝ) ^ L) * U * Real.log (4 * X)) ∧
          (∑ h ∈ range (b ^ L), ‖chat b γ L ((h : ℝ) / (b : ℝ) ^ L)‖ * ‖M h‖ ≤
              C5 * X ^ (1 / 2 : ℝ) * ((b : ℝ) ^ L) ^ (1 - κ / 2) * Real.log (2 * X) ^ 3)

/-- **Steps 1–2 in vector form.** `Ĩ_L(θ) = ‖∑_h ĉ_L(h/Q) W_h‖²` with `W_h = W_U[a^{(θ+h/Q)}]`
(from `Gw_expand`). -/
theorem windowSqT_eq_norm (b : ℕ) (hb : 2 ≤ b) (γ X : ℝ) (U L : ℕ) (θ : ℝ) :
    windowSqT b γ X U L θ =
      ‖∑ h ∈ range (b ^ L), chat b γ L ((h : ℝ) / (b : ℝ) ^ L) •
          wv (lmsSet X) (coefA (θ + (h : ℝ) / (b : ℝ) ^ L)) U (⌊4 * X⌋₊ + 1 + U)‖ ^ 2 := by
  unfold windowSqT
  rw [EuclideanSpace.norm_sq_eq]
  rw [← Fin.sum_univ_eq_sum_range (fun m => ‖H4P.HL.D.G10.Gw (lmsSet X) (coefT b γ L θ) U m‖ ^ 2)]
  refine sum_congr rfl (fun m _ => ?_)
  rw [Gw_expand b hb γ L θ]
  simp [wv]

end H4P.SpecD5.LMS.S3

#print axioms H4P.SpecD5.LMS.S3.windowSqT_eq_norm
