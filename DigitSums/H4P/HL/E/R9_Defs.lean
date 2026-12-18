import DigitSums.H4P.HL.D.R8_Majorant

/-!
# Node R9 (Duet E seat): `lem:transfer-T1` — statements

Paper: `notes/duet/out/D/h4-v7.2/H4-final-v7.3.tex` (copy `duetE-work/T2/h4v73.tex`),
`lem:transfer-T1`, statement l.332–334, proof l.336–350 (v7.1 l.482).
Consumer: `D/R15_Contradiction.lean`, `TransferT1` (l.677).

This file only makes definitions (no theorems). Everything is in the concrete objects of R15/R8:
functions are on `ℤ`, supported on `[N_*] = {1,…,N_*}`, and the local `U¹` seminorm is
normalised by `N_*` (R15's `U1sq`) instead of `N_TZ ∈ [8N_*,16N_*]`; with no wraparound the two
differ by the factor `N_TZ/N_* ∈ [8,16]` (R15 docstring before `avgL`), which is absorbed in `ε`.

## Objects
* `Jk d k = {0, k, …, d}` (l.333).
* `mu … j y u n = μ^{(y)}_{u,j}(n)` (l.297), via R8's `muP` at `z = u + n`, `R = (H_*')^κ`.
* `Adm` — `G_j` supported on `[N_*]` with `|G_j| ≤ C μ^{(y)}_{u,j}` for `j ∈ J_k` (l.333).
* `TransferLemma` — **`lem:transfer-T1` as printed** (l.333), in these objects.
* `cutI`, `LtC`, `Fcut` — the weights `F^{(y)}_{j,u}` of l.380 *with* the cut of `Λ̃_j` to
  `(X', C_d X']` (`C_d = 2^{d+1}`) for `k < j ≤ d`. R15's consumer uses the uncut `Λ̃_j`
  (`LtZ`), for which the domination `|F| ≤ C μ` is false (Duet D's finding on l.298); R9_Top
  proves that the cut does not change `Φ(y,u)` (`phi_eq_cut`), which is the paper's claim at l.380.
* `R8Dom` — the admissibility of the cut weights (R8's content, `lem:majorant-m4`, corrected form).
* `SizeOK` — deterministic size facts (from `R15.inst_facts`).
* Sub-node statements: `ModelStep` (Steps 1–5 of the proof, open), `StripBound` (the strip
  average of Step 6, an instance of R8's forms condition, open), `IntU1` (the interior part of the
  `U¹` sum), `L3`, `EndBlock`, `RemBound`, `ModelStepL3` (statements for the planned Step 5 split, node R9.5; not yet used).
-/

open Finset Filter Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8

namespace H4P.HL.E.R9

/-- `J_k = {0, k, k+1, …, d}` (l.333). -/
def Jk (d k : ℕ) : Finset ℕ := insert 0 (Icc k d)

/-- `μ^{(y)}_{u,j}(n) = ¼(ν_{u,j}(n)+1)(ν_{u,j}(n+y)+1)` (l.297) with `R = (H_*')^κ`,
`b_j = b + r^j`; R8's `muP` evaluated at `z = u + n`. -/
noncomputable def mu (χ : ℝ → ℝ) (κ : ℝ) (w H b r j : ℕ) (y u n : ℤ) : ℝ :=
  muP χ w (Rpar κ w H) (bJ b r j) y (u + n)

/-- The hypothesis on `G` in `lem:transfer-T1` (l.333): for `j ∈ J_k`, `G_j` is supported on
`[N_*]` and `|G_j| ≤ C μ^{(y)}_{u,j}`. -/
def Adm (χ : ℝ → ℝ) (κ : ℝ) (d k : ℕ) (C : ℝ) (w H b r : ℕ) (y u : ℤ) (G : ℕ → ℤ → ℝ) :
    Prop :=
  (∀ j ∈ Jk d k, ∀ n : ℤ, |G j n| ≤ C * mu χ κ w H b r j y u n) ∧
  (∀ j ∈ Jk d k, ∀ n : ℤ, n ∉ Icc (1 : ℤ) (Ns d w H) → G j n = 0)

/-- **`lem:transfer-T1` as printed (l.333)**, in R15's objects. There is `C_* ≥ 1` such that for
all `δ, ε ∈ (0,1]`, for all large `X`, uniformly in `X^η ≤ H ≤ X^{1/d}`, admissible `(b,r)`,
`y ∉ E_w^cont`, `u ∈ (X'-N_*, 2X']` and admissible `G` with `|Λ(G)| ≥ δ`, there are `1`-bounded
`G̃_j` on `[N_*]` with `|Λ(G̃)| ≥ ½ C_*^{-(d+1)} δ` and `‖G_k - C_* G̃_k‖²_{U¹_{q[L_0]}} ≤ ε`
for all `1 ≤ q ≤ A^{D_*}` (squared and `N_*`-normalised; see the module docstring). -/
def TransferLemma (K : KappaData) (κ : ℝ) (χ : ℝ → ℝ) (d k : ℕ) (η C : ℝ) (w : ℝ → ℕ) :
    Prop :=
  ∃ Cs : ℝ, 1 ≤ Cs ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    EvU d η w fun X H b r =>
      ∀ y ∈ yWin (Xp (w X) X) \ H4P.HL.D.R15.Ew (w X) X, ∀ u ∈ uWin (Xp (w X) X) (Ns d (w X) H),
      ∀ G : ℕ → ℤ → ℝ, Adm χ κ d k C (w X) H b r y u G → δ ≤ |pelG d k (w X) H r G| →
        ∃ Gt : ℕ → ℤ → ℝ, Bounded1 (Ns d (w X) H) Gt ∧
          (Cs ^ (d + 1))⁻¹ * δ / 2 ≤ |pelG d k (w X) H r Gt| ∧
          ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ qMax K κ (w X) →
            U1sq (Ns d (w X) H) q (L0 K κ k (w X) H) (fun n => G k n - Cs * Gt k n) ≤ ε

/-! ## The cut weights of l.380 -/

/-- `1_{(X', C_d X']}(z)`, `C_d = 2^{d+1}`. -/
noncomputable def cutI (d : ℕ) (X' : ℝ) (z : ℤ) : ℝ :=
  if X' < (z : ℝ) ∧ (z : ℝ) ≤ 2 ^ (d + 1) * X' then 1 else 0

/-- `Λ̃_j 1_{(X', C_d X']}` for `j ≠ 0` (l.380); `Λ̃_0 1_{(X',2X']}` (R15's `LtZ`) for `j = 0`. -/
noncomputable def LtC (d w b r : ℕ) (X : ℝ) (j : ℕ) (z : ℤ) : ℝ :=
  if j = 0 then LtZ w b r X 0 z else LtZ w b r X j z * cutI d (Xp w X) z

/-- The weights `F^{(y)}_{j,u}` of l.380 with the cut (`j = 0`: R15's `F_{0,u}^{(y)}`;
`j ≠ 0`: `locU` of `Fy` built from the cut `Λ̃_j`; slot `k` uses `f`, which is already cut). -/
noncomputable def Fcut (d k w : ℕ) (X : ℝ) (H b r : ℕ) (y u : ℤ) (j : ℕ) (n : ℤ) : ℝ :=
  if j = 0 then locU (Ns d w H) (fun z => LtZ w b r X 0 z * LtZ w b r X 0 (z + y)) u n
  else locU (Ns d w H) (Fy k (fZ d k w b r X) (LtC d w b r X) y j) u n

/-- **R8's domination for the cut weights** (`lem:majorant-m4`, l.298, in the corrected form of
Duet D's R8 finding): for large `X`, uniformly, `|F^{(y)}_{j,u}| ≤ C μ^{(y)}_{u,j}` for `j ∈ J_k`.
This is a node of R8, not of R9 (it follows from `R8.Fy_le_muP` and the range bounds
`X' < z ≤ C_d X'`, `log(Wz+b_j) ≤ B log R`). -/
def R8Dom (χ : ℝ → ℝ) (κ : ℝ) (d k : ℕ) (η C : ℝ) (w : ℝ → ℕ) : Prop :=
  EvU d η w fun X H b r =>
    ∀ y ∈ yWin (Xp (w X) X) \ H4P.HL.D.R15.Ew (w X) X, ∀ u ∈ uWin (Xp (w X) X) (Ns d (w X) H),
    ∀ j ∈ Jk d k, ∀ n : ℤ, |Fcut d k (w X) X H b r y u j n| ≤ C * mu χ κ (w X) H b r j y u n

/-- Deterministic size facts for large `X` (all from `R15.inst_facts` under R14's growth
conditions on `w`): `X' > 0`, `N_* ≤ 2^d X'`, `R ≥ 1`, `N_* ≥ 1`. -/
def SizeOK (κ : ℝ) (d : ℕ) (η : ℝ) (w : ℝ → ℕ) : Prop :=
  EvU d η w fun X H _b _r =>
    0 < Xp (w X) X ∧ (Ns d (w X) H : ℝ) ≤ 2 ^ d * Xp (w X) X ∧ 1 ≤ Rpar κ (w X) H ∧
      1 ≤ Ns d (w X) H

/-! ## Sub-node statements -/

/-- The interior part `N⁻¹ ∑_{1 ≤ x, x + qL ≤ N} |E_{t∈[L]} g(x+qt)|²` of the `U¹_{q[L]}` sum
(no cutoff needed there). -/
noncomputable def IntU1 (N q L : ℕ) (g : ℤ → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ x ∈ (U1win N q L).filter (fun x => 1 ≤ x ∧ x + ((q * L : ℕ) : ℤ) ≤ N),
    avgL q L g x ^ 2

/-- **Node R9.M (Steps 1–5 of the proof, l.339–347), open.** For every `ε₂ > 0`, for large `X`,
uniformly in the data, every admissible `G` has a model `f'` with `|f'_j| ≤ 3C` such that
(Step 4) `|Λ(G) - Λ(f' 1_{[N_*]})| ≤ ε₂` and (Steps 3, 5) the interior `U¹_{q[L_0]}` sum of
`G_k - f'_k` is `≤ ε₂` for all `1 ≤ q ≤ A^{D_*}`. -/
def ModelStep (K : KappaData) (κ : ℝ) (χ : ℝ → ℝ) (d k : ℕ) (η C : ℝ) (w : ℝ → ℕ) : Prop :=
  ∀ ε₂ : ℝ, 0 < ε₂ → EvU d η w fun X H b r =>
    ∀ y ∈ yWin (Xp (w X) X) \ H4P.HL.D.R15.Ew (w X) X, ∀ u ∈ uWin (Xp (w X) X) (Ns d (w X) H),
    ∀ G : ℕ → ℤ → ℝ, Adm χ κ d k C (w X) H b r y u G →
      ∃ f' : ℕ → ℤ → ℝ, (∀ j n, |f' j n| ≤ 3 * C) ∧
        |pelG d k (w X) H r G -
            pelG d k (w X) H r (fun j n => f' j n * indN (Ns d (w X) H) n)| ≤ ε₂ ∧
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ qMax K κ (w X) →
          IntU1 (Ns d (w X) H) q (L0 K κ k (w X) H) (fun n => G k n - f' k n) ≤ ε₂

/-- **Node R9.6a (Step 6, l.349), open; an instance of R8's forms condition** (forms
`x + qt, x + qt'` with `x` in a strip): the strip average of `μ^{(y)}_{u,k} 1_{[N_*]}` at scale
`L_0` is `o(1)`, uniformly in `1 ≤ q ≤ A^{D_*}`. -/
def StripBound (K : KappaData) (κ : ℝ) (χ : ℝ → ℝ) (d k : ℕ) (η : ℝ) (w : ℝ → ℕ) : Prop :=
  ∀ ε₃ : ℝ, 0 < ε₃ → EvU d η w fun X H b r =>
    ∀ y ∈ yWin (Xp (w X) X) \ H4P.HL.D.R15.Ew (w X) X, ∀ u ∈ uWin (Xp (w X) X) (Ns d (w X) H),
    ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ qMax K κ (w X) →
      (1 / (Ns d (w X) H : ℝ)) * ∑ x ∈ strip (Ns d (w X) H) q (L0 K κ k (w X) H),
        avgL q (L0 K κ k (w X) H)
          (fun n => mu χ κ (w X) H b r k y u n * indN (Ns d (w X) H) n) x ^ 2 ≤ ε₃

/-- `L_3 = ⌊A_3^{-2D_*} M^k⌋ = ⌊A^{-(2 C_box D_* + k)} (H_*')^k⌋` (l.343), `A_3 = A^{C_box}`,
`M = A^{-1} H_*'`. -/
noncomputable def L3 (K : KappaData) (κ : ℝ) (Cbox k w H : ℕ) : ℕ :=
  ⌊(primorial w : ℝ) ^ (-((2 * Cbox * K.Dstar + k) / κ)) * (2 * (Hp w H : ℝ)) ^ k⌋₊

/-- The end block of Step 5 (l.347): `N⁻¹ ∑_{x interior at L_0} |L_0⁻¹ ∑_{mL_3 < t ≤ L_0} g(x+qt)|²`
with `m = ⌊L_0/L_3⌋`. -/
noncomputable def EndBlock (N q L0 L3 : ℕ) (g : ℤ → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ x ∈ (U1win N q L0).filter (fun x => 1 ≤ x ∧ x + ((q * L0 : ℕ) : ℤ) ≤ N),
    ((1 / (L0 : ℝ)) * ∑ t ∈ Ioc (L0 / L3 * L3) L0, g (x + (q : ℤ) * t)) ^ 2

/-- **Node R9.M3 (Steps 1–4 and the `U^{D_*} → U¹` monotonicity of Step 5, open)**: as
`ModelStep`, with the `U¹` closeness at scale `L_3` instead of `L_0`. -/
def ModelStepL3 (K : KappaData) (κ : ℝ) (Cbox : ℕ) (χ : ℝ → ℝ) (d k : ℕ) (η C : ℝ)
    (w : ℝ → ℕ) : Prop :=
  ∀ ε₂ : ℝ, 0 < ε₂ → EvU d η w fun X H b r =>
    ∀ y ∈ yWin (Xp (w X) X) \ H4P.HL.D.R15.Ew (w X) X, ∀ u ∈ uWin (Xp (w X) X) (Ns d (w X) H),
    ∀ G : ℕ → ℤ → ℝ, Adm χ κ d k C (w X) H b r y u G →
      ∃ f' : ℕ → ℤ → ℝ, (∀ j n, |f' j n| ≤ 3 * C) ∧
        |pelG d k (w X) H r G -
            pelG d k (w X) H r (fun j n => f' j n * indN (Ns d (w X) H) n)| ≤ ε₂ ∧
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ qMax K κ (w X) →
          IntU1 (Ns d (w X) H) q (L3 K κ Cbox k (w X) H) (fun n => G k n - f' k n) ≤ ε₂

/-- **Node R9.5b (the end-block bound of Step 5, l.347), open; an instance of R8's forms
condition times `(L_3/L_0)²`** (it needs `L_3/L_0 → 0`, i.e. `C_box > 1`: finding F1). -/
def RemBound (K : KappaData) (κ : ℝ) (Cbox : ℕ) (χ : ℝ → ℝ) (d k : ℕ) (η : ℝ)
    (w : ℝ → ℕ) : Prop :=
  ∀ ε₄ : ℝ, 0 < ε₄ → EvU d η w fun X H b r =>
    ∀ y ∈ yWin (Xp (w X) X) \ H4P.HL.D.R15.Ew (w X) X, ∀ u ∈ uWin (Xp (w X) X) (Ns d (w X) H),
    ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ qMax K κ (w X) →
      1 ≤ L3 K κ Cbox k (w X) H ∧ L3 K κ Cbox k (w X) H ≤ L0 K κ k (w X) H ∧
      EndBlock (Ns d (w X) H) q (L0 K κ k (w X) H) (L3 K κ Cbox k (w X) H)
        (fun n => mu χ κ (w X) H b r k y u n) ≤ ε₄

end H4P.HL.E.R9
