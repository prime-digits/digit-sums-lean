import Mathlib
import DigitSums.H4.IntPairSkeleton
import DigitSums.H4.IntQuadSkeleton

/-!
# PR pair architecture in degree 2 (Q8010b, node IntPairQuadSkeleton)

Target: `H4.PairEst b P γ u` (PrimesAssembly.lean) for `P.natDegree = 2`, every `u > 0`.

Sources: PR = `series/H4/frozen/difference-basis-primes.FROZEN-a46f8c5c.md` ("Grid and joint
weight for d≥2" l.30–44 with `d = 2`: `μ = .05`, `B = ⌊.03ν⌋`, upper edge `⌈2(1+t)ν⌉ + C_P`;
"Draws and terminal tests" l.46–48; "Quadratics" l.50–72, pair case: coefficient of `M k₁²`
with no `x`); INT = `series/H4/frozen/difference-basis.FROZEN-1a58d1cf.md`.

Design (as IntPairSkeleton / IntQuadSkeleton): every open claim is a CLOSED
`def claimPQ_<name> : Prop`; the assembly `pairQ_from_claims` takes the claims it uses as
hypotheses.  This file has NO `sorry`.  Workers prove `theorem claimPQ_<name>_holds` (or
`claimPQ_<name>_of (earlier claims)`) in `IntPQC_<name>.lean`.

Reuse.
* From `H4.IntP` (IntPairSkeleton), unchanged: `Pk, kOf, tv, topP, lmaxP, CPOKP, BandsOKP,
  PPrm, PPrm.at, Kok, PCtx` and its `μ/B`-free fields (`base, lab, d, H, Xn, Xr, t, top, xN, xret,
  kbox, Fp, Flow, zc, tbox, tmean, lexp, L, SchedOKP`), `PSched`, `ForBandsP`, `PairCoreD`;
  proved: `claimP_CP_exists_holds` (any `P`), `tv_bounds`, `Kok_one_le`, `PCtx.tmean_le_one`,
  `pairEst_of_core` (radix shells; degree-free).
* From `H4.IntQ` (IntQuadSkeleton): `muQ = .05`, `BexQ ν = ⌊.03ν⌋`, and `C2.Mset`, `C2.v0`,
  `C2.endpts` applied to `pc.base`.
* The IntP objects that use INT's `mu`/`Bex` (at `d = 2` INT gives `μ = λ`, `B = ⌊.5ν⌋`, wrong
  for PR) are NOT parametric in `μ/B`, so their `d = 2` versions are defined here in namespace
  `Q2` (literally IntP's definitions with `mu d ↦ muQ`, `base.Mset ↦ C2.Mset base`,
  `base.B ↦ BexQ ν`, `base.v0/endpts ↦ C2.v0/endpts base`): `activeP W Wext zeroModeP Z jw model
  lawW term lawMass pass9 failMass`; also `SepOKPQ` (`μ = .05`) and `PRegimeQ`.

Claims (allowed dependency order; source; templates = IntPC_<name> (pair, d ≥ 3) and
IntQC_<name> (single, d = 2)):
 1. `claimPQ_separation_exists`  PR l.32–35 with `μ = .05`; uniform in `t ∈ [0,2]`.
 2. `claimPQ_bands_exist`  PR l.32 (top `⌈2(1+t)ν⌉ + C_P`), uniform in admissible `K`.
 3. `claimPQ_eq4`  PR l.38–42: second moment over `x` and the pair; d = 2: all active slots are
    `(r,j) = (2,0)`, `φ` depends on `(M, k_i)` only (coefficient `c k_i² M²/b^D`).
 4. `claimPQ_eq5quad`  PR l.66–70 (pair case), REPLACES (5): `W/Z`-mean of
    `e(v·2c k₁² q_h/b^B + ∑ n_α f_α)` with `f_α` of the selected word's label `j`.
 5. `claimPQ_mass`  6. `claimPQ_stability`  7. `claimPQ_eq6`  8. `claimPQ_guard`
 9. `claimPQ_cauchy_step`  10. `claimPQ_sampling`  11. `claimPQ_high_bands_deleted`
12. `claimPQ_eq9` (mixed tests of different paths via the `E_G` route from `claimPQ_eq5quad`)
13. `claimPQ_block_deletion`  14. `claimPQ_law_mass`.
`pairQ_from_claims` takes 1, 2, 10, 11, 12, 13, 14; 3–9 are the inputs used to prove 10–14.
`C_P` is IntP's `claimP_CP_exists_holds` (proved for every `P`).

PROVED here: `pregimeQ_and/mono/pick`, `Q2.Z_nonneg/jw_nonneg/lawW_nonneg`,
`claimPQ_L_growth_holds` (copy of IntP's `claim_L_growth_P`), `claimPQ_low_word_of` (copy of
IntP's `claim_low_word_P`), `pairQ_core_from_claims`, `pairQ_from_claims`.

No claim is an immediate instance of a proved IntP/IntQ lemma: every `IntP.claimP_*` assumes
`3 ≤ P.natDegree` and INT's `mu/Bex` (through `PRegime`/`SepOKP`/`base.Mset`/`base.B`), every
`IntQ.claimQ_*` is the single case (`k = 1`, no `K`, edge `dν + C_P`).

Reading choices (as IntP, plus):
* `claimPQ_eq5quad`: the saving `c1` is chosen after `u` and before the regime (PR l.24 "constants
  for the pair case chosen depending on u"; PR l.70 "Fix this margin before the grid refinement").
  Harmonic × `b'l` folded into `v`, `|v| ≤ X^{.002}`; tent indices `|n_α| ≤ X^{.002}`; earlier
  coordinates `u_i` fixed (one earlier corner, PR l.62); word top `p ∈ [2A, top]`.
* `θ` always carries `k₁²` (distinguished label = label 1, PR l.48, l.54), while the `f_α` are those
  of the selected word's label `j` (PR l.66).

GAP notes (python3 -I checks, 16 Dec 2026):
-- check (PR l.68, pair): coefficient of `M k₁²` (no `x`) is `v·2c·b^{a_h-B}`, the factor `k₁²`
   being the monomial; same range as the single case: `[-.0295, -.0265]ν ⊂ [-.031, -.02]ν`.
   Competing `y` term (label 1 only) `n_y 2c b^{a_h+A-p}`, `p ≥ 2A`: `≤ X^{-.8985}` (PR `.89`).
-- check (d = 2 active slots): threshold `(rμ + dt)ν = (.1 + 2t)ν`; slot size of label `k` is
   `M² c k²/b^D ≍ X^{.1+2t-D/ν}`: active iff `0 < D < (.1+2t)ν`, matching `SepOKPQ`'s second
   target `d - r - j + rμ + dt = .1 + 2t`.
-- check (guards): `2A = 2⌊.9ν⌋ ≥ 1.79ν` for `ν ≥ 200`; top `⌈2(1+t)ν⌉ + C_P ≥ 2ν`. Consistent.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPQ

open H4.Int H4.IntP
open H4.IntQ (muQ BexQ)

noncomputable section

/-! ## d = 2 separation and the order of choices -/

/-- PR l.32–35 at `d = 2`: IntP's `SepOKP` with `μ = .05`. -/
def SepOKPQ (d m : ℕ) (E : Finset ℕ) (a0 c0 : ℝ) (l' : ℕ) (s : ℝ) : Prop :=
  ∀ k, l' ≤ k → ∀ r j : ℕ, 2 ≤ r → r + j ≤ d → ∀ l : ℤ, 0 ≤ l → l ≤ lmaxP d →
    ∀ σ ∈ nfold (digitSet m E k) r,
      c0 ≤ |2 * lam d * l - r * a0 - 0.9 * j - lam d * σ / (m : ℝ) ^ k| ∧
      c0 ≤ |2 * lam d * l - r * a0 - 0.9 * j - lam d * σ / (m : ℝ) ^ k
              - ((d : ℝ) - r - j + r * muQ + d * s)|

/-- IntP's `PRegime` with `SepOKPQ`. -/
def PRegimeQ (b : ℕ) (P : ℤ[X]) (Φ : PPrm → Prop) : Prop :=
  ∀ m E, HaightOK P.natDegree m E → ∀ (a0 : ℝ → ℝ) (c0 : ℝ) (l' : ℕ),
    (∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam P.natDegree ≤ a0 s ∧ a0 s ≤ 2 * lam P.natDegree ∧
      SepOKPQ P.natDegree m E (a0 s) c0 l' s) → 0 < c0 →
    ∀ CP, CPOKP b P CP →
    ∃ k0 : ℕ, ∀ k, k0 ≤ k → l' ≤ k → ∃ η0 : ℝ, 0 < η0 ∧ ∀ η1 : ℝ, 0 < η1 → η1 < η0 →
      ∃ χ0 : ℝ, 0 < χ0 ∧ ∀ χ : ℝ, 0 < χ → χ < χ0 → Φ ⟨m, E, a0, k, CP, η1, χ⟩

theorem pregimeQ_and {b : ℕ} {P : ℤ[X]} {Φ Ψ : PPrm → Prop} (h1 : PRegimeQ b P Φ)
    (h2 : PRegimeQ b P Ψ) : PRegimeQ b P (fun pr => Φ pr ∧ Ψ pr) := by
  intro m E hE a0 c0 l' ha hc0 CP hCP
  obtain ⟨k1, hk1⟩ := h1 m E hE a0 c0 l' ha hc0 CP hCP
  obtain ⟨k2, hk2⟩ := h2 m E hE a0 c0 l' ha hc0 CP hCP
  refine ⟨max k1 k2, fun k hk hl => ?_⟩
  obtain ⟨e1, he1, H1⟩ := hk1 k (le_of_max_le_left hk) hl
  obtain ⟨e2, he2, H2⟩ := hk2 k (le_of_max_le_right hk) hl
  refine ⟨min e1 e2, lt_min he1 he2, fun η1 hη hη' => ?_⟩
  obtain ⟨x1, hx1, G1⟩ := H1 η1 hη (lt_of_lt_of_le hη' (min_le_left _ _))
  obtain ⟨x2, hx2, G2⟩ := H2 η1 hη (lt_of_lt_of_le hη' (min_le_right _ _))
  exact ⟨min x1 x2, lt_min hx1 hx2, fun χ hχ hχ' =>
    ⟨G1 χ hχ (lt_of_lt_of_le hχ' (min_le_left _ _)), G2 χ hχ (lt_of_lt_of_le hχ' (min_le_right _ _))⟩⟩

theorem pregimeQ_mono {b : ℕ} {P : ℤ[X]} {Φ Ψ : PPrm → Prop} (h : PRegimeQ b P Φ)
    (hm : ∀ pr, Φ pr → Ψ pr) : PRegimeQ b P Ψ := by
  intro m E hE a0 c0 l' ha hc0 CP hCP
  obtain ⟨k0, hk⟩ := h m E hE a0 c0 l' ha hc0 CP hCP
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk1 hk2
  refine ⟨η0, hη0, fun η1 h1 h2 => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 h1 h2
  exact ⟨χ0, hχ0, fun χ h3 h4 => hm _ (G χ h3 h4)⟩

theorem pregimeQ_pick {b : ℕ} {P : ℤ[X]} {Φ : PPrm → Prop} (h : PRegimeQ b P Φ) (m : ℕ)
    (E : Finset ℕ) (hE : HaightOK P.natDegree m E) (a0 : ℝ → ℝ) (c0 : ℝ) (l' : ℕ)
    (ha : ∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam P.natDegree ≤ a0 s ∧ a0 s ≤ 2 * lam P.natDegree ∧
      SepOKPQ P.natDegree m E (a0 s) c0 l' s) (hc0 : 0 < c0) (CP : ℕ) (hCP : CPOKP b P CP) :
    ∃ pp : PPrm, Φ pp ∧ HaightOK P.natDegree pp.m pp.E ∧
      (∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam P.natDegree ≤ pp.a0 s ∧ pp.a0 s ≤ 2 * lam P.natDegree) ∧
      CPOKP b P pp.CP ∧ 1 ≤ pp.k ∧ 0 < pp.η1 ∧ 0 < pp.χ := by
  obtain ⟨k0, hk⟩ := h m E hE a0 c0 l' ha hc0 CP hCP
  obtain ⟨η0, hη0, H⟩ := hk (max k0 (max l' 1)) (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))
  obtain ⟨χ0, hχ0, G⟩ := H (η0 / 2) (half_pos hη0) (by linarith)
  exact ⟨_, G (χ0 / 2) (half_pos hχ0) (by linarith), hE,
    fun s h0 h2 => ⟨(ha s h0 h2).1, (ha s h0 h2).2.1⟩, hCP,
    le_trans (le_max_right _ _) (le_max_right _ _), half_pos hη0, half_pos hχ0⟩

/-! ## d = 2 versions of the `μ/B`-dependent pair objects -/

namespace Q2

variable (pc : PCtx)

/-- `B = ⌊.03ν⌋`. -/
def B : ℕ := BexQ pc.ν

/-- `M` uniform on the integers of `[X^μ, 2X^μ]`, `μ = .05`. -/
def Mset : Finset ℕ := H4.IntQ.C2.Mset pc.base

/-- active triples of the pair: `0 < D < (s + rμ + dt)ν`, `μ = .05`. -/
def activeP : Finset (ℕ × ℕ × ℤ) :=
  pc.base.slots.filter fun τ =>
    0 < τ.2.2 ∧ (τ.2.2 : ℝ) < ((pc.d : ℝ) - τ.1 - τ.2.1 + τ.1 * muQ + pc.d * pc.t) * pc.ν

/-- pair weight: tents at both labels' slots. -/
def W (w : ℝ) (x : ℤ) (M k1 k2 : ℕ) : ℝ :=
  ∏ τ ∈ activeP pc, (ptent (w * pc.base.sig τ) ((pc.lab k1).phi τ x M) *
    ptent (w * pc.base.sig τ) ((pc.lab k2).phi τ x M))

def Wext (w : ℝ) (x : ℤ) (M k1 k2 : ℕ) : ℝ :=
  if 0 ≤ x ∧ x < (pc.xN : ℤ) then W pc w x M k1 k2 else 0

def zeroModeP (n : activeP pc → ℤ) : Prop :=
  ∀ r j : ℕ, (∑ τ : activeP pc, if τ.1.1 = r ∧ τ.1.2.1 = j then
      (n τ : ℝ) * (pc.b : ℝ) ^ (-τ.1.2.2) else 0) = 0

def Z (w : ℝ) : ℝ :=
  ∑' n : (activeP pc → ℤ) × (activeP pc → ℤ),
    if zeroModeP pc n.1 ∧ zeroModeP pc n.2 then
      (∏ τ : activeP pc, ptentCoeff (w * pc.base.sig τ.1) (n.1 τ)) *
        ∏ τ : activeP pc, ptentCoeff (w * pc.base.sig τ.1) (n.2 τ)
    else 0

/-- joint law of `(x, M, k₁, k₂)`. -/
def jw (x : ℤ) (M k1 k2 : ℕ) : ℝ :=
  Wext pc 1 x M k1 k2 / Z pc 1 / ((pc.xN : ℝ) * (Mset pc).card * (pc.K : ℝ) ^ 2)

def model (γ : ℝ) (Rf : ℕ → ℕ → ℝ[X]) (a a' : ℕ → ℕ → ℕ) : ℝ :=
  ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ Mset pc,
    jw pc x M k1 k2 *
      (if (a k1 k2 : ℝ) + pc.Xr ^ (0.95 : ℝ) ≤ x ∧ (x : ℝ) + pc.Xr ^ (0.95 : ℝ) ≤ a' k1 k2
        then 1 else 0) *
      ‖((∏ h : Fin pc.H, (pc.base.R h : ℂ)) * pc.base.Y)⁻¹ *
        ∑ u ∈ pc.base.ubox, ∑ y ∈ Finset.range pc.base.Y,
          pc.Fp γ (Rf k1 k2) k1 k2 (pc.base.pos x M u y)‖

def lawW {N : ℕ} (s : PSched pc.H N) (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.H → ℕ)
    (t t' : Fin N → ℕ) : ℝ :=
  jw pc x M k1 k2 * (∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
    ∏ i, ((pc.lab (kOf k1 k2 (s.lab i))).dlaw (s.band i) M (s.hi i)
            (pc.base.cornerPos s.toSched x M u t t' i) (t i) *
          (pc.lab (kOf k1 k2 (s.lab i))).dlaw (s.band i) M (s.hi i)
            (pc.base.cornerPos s.toSched x M u t t' i) (t' i))

def term {N : ℕ} (s : PSched pc.H N) (γ : ℝ) (Rf : ℕ → ℕ → ℝ[X]) : ℝ :=
  ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Mset pc, ∑ u ∈ pc.base.ubox,
    ∑ t ∈ pc.tbox s, ∑ t' ∈ pc.tbox s,
      lawW pc s x M k1 k2 u t t' * pc.tmean s γ (Rf k1 k2) x M k1 k2 u t t'

def lawMass {N : ℕ} (s : PSched pc.H N) : ℝ :=
  ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Mset pc, ∑ u ∈ pc.base.ubox,
    ∑ t ∈ pc.tbox s, ∑ t' ∈ pc.tbox s, lawW pc s x M k1 k2 u t t'

/-- tests (9) for both labels with `B = ⌊.03ν⌋` and the d = 2 endpoints. -/
def pass9 {N : ℕ} (s : PSched pc.H N) (ℓ : ℝ) (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.H → ℕ)
    (t t' : Fin N → ℕ) : Prop :=
  let a : Bool → (Fin N → Bool) → ℝ := fun i ω =>
    (((derivative (Pk pc.P (kOf k1 k2 i))).eval (pc.zc s x M u t t' ω) : ℤ) : ℝ)
  let a00 : ℝ := a false (fun _ => false)
  let U : ℝ := (pc.b : ℝ) ^ B pc
  let V0 : ℝ := (pc.b : ℝ) ^ H4.IntQ.C2.v0 pc.base ℓ
  let Lc : ℤ := (pc.L ℓ : ℤ) ^ 100
  let Yq : ℝ := (pc.base.Y : ℝ) ^ (-(1 / 4 : ℝ))
  ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ Lc → 1 ≤ |n| → |n| ≤ Lc →
    ∀ v ∈ H4.IntQ.C2.endpts pc.base ℓ, ∀ i : Bool, ∀ ω : Fin N → Bool,
      Yq ≤ dist1 (n * a i ω / (pc.b : ℝ) ^ v) ∧
      Yq ≤ dist1 (l * V0 * a00 / U) ∧
      ((i = false ∧ ω = fun _ => false) ∧ (l : ℝ) / U + n / (pc.b : ℝ) ^ v = 0 ∨
        Yq ≤ dist1 (l * a00 / U + n * a i ω / (pc.b : ℝ) ^ v))

def failMass {N : ℕ} (s : PSched pc.H N) (ℓ : ℝ) : ℝ :=
  ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Mset pc, ∑ u ∈ pc.base.ubox,
    ∑ t ∈ pc.tbox s, ∑ t' ∈ pc.tbox s,
      if pass9 pc s ℓ x M k1 k2 u t t' then 0 else lawW pc s x M k1 k2 u t t'

theorem Z_nonneg (w : ℝ) : 0 ≤ Z pc w := by
  unfold Z
  refine tsum_nonneg fun n => ?_
  split_ifs
  · exact mul_nonneg (Finset.prod_nonneg fun τ _ => ptentCoeff_nonneg _ _)
      (Finset.prod_nonneg fun τ _ => ptentCoeff_nonneg _ _)
  · exact le_rfl

theorem jw_nonneg (x : ℤ) (M k1 k2 : ℕ) : 0 ≤ jw pc x M k1 k2 := by
  unfold jw
  refine div_nonneg (div_nonneg ?_ (Z_nonneg pc 1)) (by positivity)
  unfold Wext
  split_ifs
  · unfold W
    refine Finset.prod_nonneg fun τ _ => ?_
    have : 0 ≤ 1 * pc.base.sig τ := by unfold Ctx.sig Ctx.Xr; positivity
    unfold ptent
    exact mul_nonneg (mul_nonneg (inv_nonneg.2 this) (le_max_left _ _))
      (mul_nonneg (inv_nonneg.2 this) (le_max_left _ _))
  · exact le_rfl

theorem lawW_nonneg {N : ℕ} (s : PSched pc.H N) (x : ℤ) (M k1 k2 : ℕ)
    (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) : 0 ≤ lawW pc s x M k1 k2 u t t' := by
  unfold lawW
  refine mul_nonneg (mul_nonneg (jw_nonneg pc x M k1 k2) ?_) ?_
  · exact Finset.prod_nonneg fun _ _ => by positivity
  · exact Finset.prod_nonneg fun i _ =>
      mul_nonneg (Ctx.dlaw_nonneg _ _ _ _ _ _) (Ctx.dlaw_nonneg _ _ _ _ _ _)

end Q2

/-! ## Grid claims -/

/-- 1. PR l.32–35 at `d = 2` (`μ = .05`): a separated offset function `a0(t)`, `c0` uniform in
`t ∈ [0, 2]`. -/
def claimPQ_separation_exists : Prop :=
  ∀ (d : ℕ) (hd : d = 2) (m : ℕ) (E : Finset ℕ) (hE : HaightOK d m E),
    ∃ a0 : ℝ → ℝ, ∃ c0 : ℝ, 0 < c0 ∧ ∃ l' : ℕ, ∀ s : ℝ, 0 ≤ s → s ≤ 2 →
      lam d ≤ a0 s ∧ a0 s ≤ 2 * lam d ∧ SepOKPQ d m E (a0 s) c0 l' s

/-- 2. PR l.32 + INT §2 ¶3 at `d = 2`: bands with the pair upper edge `⌈2(1+t)ν⌉ + C_P` exist for
all large `ν`, uniformly in the admissible `K`. -/
def claimPQ_bands_exist : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (u : ℝ)
    (hu : 0 < u) (pp : PPrm) (hE : HaightOK P.natDegree pp.m pp.E)
    (ha : ∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam P.natDegree ≤ pp.a0 s ∧ pp.a0 s ≤ 2 * lam P.natDegree)
    (hk : 1 ≤ pp.k),
    ∃ ν1 : ℕ, ∃ bands : ℕ → ℕ → Bands, ∀ ν, ν1 ≤ ν → ∀ K, Kok b u ν K →
      BandsOKP P (pp.at b ν K) ν (tv b ν K) (bands ν K)

/-! ## Analytic claims -/

/-- 3. PR l.38–42, INT (4) at `d = 2`: second moment over `x` and the pair, for `W` and `W⁺`;
`Z⁺ ≤ Z`, `Z ≥ 1`. -/
def claimPQ_eq4 : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ) (hu : 0 < u),
    PRegimeQ b P (fun pp => ForBandsP b P u pp (fun pcs => ∃ c1 : ℝ, 0 < c1 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        (∀ w ∈ ({1, 4} : Finset ℝ),
          (((pcs ν K).xN : ℝ) * (K : ℝ) ^ 2)⁻¹ *
            ∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox, ∑ x ∈ Finset.range (pcs ν K).xN,
              ((((Q2.Mset (pcs ν K)).card : ℝ))⁻¹ * ∑ M ∈ Q2.Mset (pcs ν K),
                Q2.W (pcs ν K) w x M k1 k2 - Q2.Z (pcs ν K) w) ^ 2
          ≤ C * ((b : ℝ) ^ ν) ^ (-c1)) ∧
        Q2.Z (pcs ν K) 4 ≤ Q2.Z (pcs ν K) 1 ∧ 1 ≤ Q2.Z (pcs ν K) 1))

/-- 4. PR "Quadratics" l.66–70, pair case: the replacement of INT (5) at `d = 2`.  For every band
`h`, label `j` of the selected word, word top `p ∈ [2A, top]`, earlier coordinates `u_i < R_i`
(corner `c = x + ∑_{i<h} q_i u_i`), nonzero multiplier `v` (= harmonic × `b'l`) and tent indices
`n_α` (`α ∈ monos h` of label `j`), the pair-law mean of
`e(v·2c k₁² q_h/b^B + ∑_α n_α f_α^{(j)}(c))` saves `X^{-c1}`; `c1` is fixed after `u`, before the
regime.  (Distinguished monomial: `M k₁²` with no `x`.) -/
def claimPQ_eq5quad : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ) (hu : 0 < u),
    ∃ c1 : ℝ, 0 < c1 ∧
    PRegimeQ b P (fun pp => ForBandsP b P u pp (fun pcs => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ∀ h : Fin (pcs ν K).H, ∀ j : Bool,
        ∀ p : ℕ, 2 * (pcs ν K).base.A ≤ p → p ≤ (pcs ν K).top →
        ∀ v : ℤ, v ≠ 0 → (|v| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (0.002 : ℝ) →
        ∀ n : (Fin (pcs ν K).H → ℕ) × ℕ → ℤ,
          (∀ α, (|n α| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (0.002 : ℝ)) →
        ∀ uu : Fin (pcs ν K).H → ℕ, (∀ i, uu i < (pcs ν K).base.R i) →
        ‖∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox, ∑ x ∈ Finset.range (pcs ν K).xN,
          ∑ M ∈ Q2.Mset (pcs ν K), (Q2.jw (pcs ν K) x M k1 k2 : ℂ) *
            Spec.e ((v : ℝ) * 2 * (P.leadingCoeff : ℝ) * (k1 : ℝ) ^ 2 *
                ((pcs ν K).base.q h M : ℝ) / (b : ℝ) ^ Q2.B (pcs ν K)
              + ∑ α ∈ ((pcs ν K).lab (kOf k1 k2 j)).monos h,
                  (n α : ℝ) * ((pcs ν K).lab (kOf k1 k2 j)).fco h M p
                    ((x : ℤ) + ∑ i : Fin (pcs ν K).H,
                      (if i < h then (pcs ν K).base.q i M * (uu i : ℤ) else 0)) α)‖
          ≤ C * ((b : ℝ) ^ ν) ^ (-c1)))

/-- 5. INT §5 ¶1 for the d = 2 pair law: mass `1 + O(X^{-c})`; `(x, k₁, k₂)`-marginal within
`O(X^{-c})` of uniform in `L¹`. -/
def claimPQ_mass : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ) (hu : 0 < u),
    PRegimeQ b P (fun pp => ForBandsP b P u pp (fun pcs => ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        |∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox, ∑ x ∈ Finset.range (pcs ν K).xN,
            ∑ M ∈ Q2.Mset (pcs ν K), Q2.jw (pcs ν K) x M k1 k2 - 1|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c) ∧
        ∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox, ∑ x ∈ Finset.range (pcs ν K).xN,
            |∑ M ∈ Q2.Mset (pcs ν K), Q2.jw (pcs ν K) x M k1 k2
              - (((pcs ν K).xN : ℝ) * (K : ℝ) ^ 2)⁻¹|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-- 6. PR l.42 ("Translation changes only x"), INT §5 stability at `d = 2`. -/
def claimPQ_stability : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ) (hu : 0 < u),
    PRegimeQ b P (fun pp => ForBandsP b P u pp (fun pcs => ∃ c2 : ℝ, 0 < c2 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
      ∀ (uu : Fin (pcs ν K).H → ℕ → ℕ → ℕ → ℤ) (y : ℕ → ℕ → ℕ → ℤ),
        (∀ h M k1 k2, (|uu h M k1 k2| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((pcs ν K).base.Δ / 10)) →
        (∀ M k1 k2, (|y M k1 k2| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((pcs ν K).base.Δ / 10)) →
        ∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox,
          ∑ x ∈ Finset.Ico (-((pcs ν K).Xn : ℤ)) ((pcs ν K).xN + (pcs ν K).Xn),
            ∑ M ∈ Q2.Mset (pcs ν K),
              |Q2.Wext (pcs ν K) 1 (x + ∑ h : Fin (pcs ν K).H, (pcs ν K).base.q h M * uu h M k1 k2
                  + ((pcs ν K).base.Q : ℤ) * y M k1 k2) M k1 k2
                - Q2.Wext (pcs ν K) 1 x M k1 k2| / Q2.Z (pcs ν K) 1 /
                  (((pcs ν K).xN : ℝ) * (Q2.Mset (pcs ν K)).card * (K : ℝ) ^ 2)
          ≤ C * ((b : ℝ) ^ ν) ^ (-c2)))

/-- 7. PR l.42, INT (6) for each label at `d = 2` (nonlinear part `c k_i² q_h² u_h²`). -/
def claimPQ_eq6 : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ) (hu : 0 < u),
    PRegimeQ b P (fun pp => ForBandsP b P u pp (fun pcs => ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ K, Kok b u ν K →
      ∀ x : ℤ, 0 ≤ x → x < ((pcs ν K).xN : ℤ) → ∀ M ∈ Q2.Mset (pcs ν K),
      ∀ k1 ∈ (pcs ν K).kbox, ∀ k2 ∈ (pcs ν K).kbox, Q2.W (pcs ν K) 1 x M k1 k2 ≠ 0 →
      ∀ ii : Bool, ∀ h : Fin (pcs ν K).H, ∀ (uu : Fin (pcs ν K).H → ℤ) (y : ℤ),
        (∀ i, (|uu i| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((pcs ν K).base.Δ / 10)) →
        (|y| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((pcs ν K).base.Δ / 10) →
        let z : ℤ := x + ∑ i : Fin (pcs ν K).H,
          (if i = h then 0 else (pcs ν K).base.q i M * uu i) + ((pcs ν K).base.Q : ℤ) * y
        dist1 ((((Pk P (kOf k1 k2 ii)).eval (z + (pcs ν K).base.q h M * uu h)
            - (Pk P (kOf k1 k2 ii)).eval z
            - (pcs ν K).base.q h M * uu h * (derivative (Pk P (kOf k1 k2 ii))).eval z : ℤ) : ℝ) /
              (b : ℝ) ^ ((pcs ν K).bd.p h))
          ≤ ((b : ℝ) ^ ν) ^ (-(15 * (pcs ν K).base.Δ))))

/-- 8. PR l.44 (pair case: averaged guard on `k_i² x²`), INT §6 ¶3 at `d = 2`. -/
def claimPQ_guard : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ) (hu : 0 < u),
    PRegimeQ b P (fun pp => ForBandsP b P u pp (fun pcs => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 →
      c4 < c40 → ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ ii : Bool, ∀ l : ℕ, (1.79 : ℝ) * ν ≤ l →
          (l : ℝ) + (pcs ν K).base.wd ((pcs ν K).H - 1) ≤ (pcs ν K).top →
          ∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox, ∑ x ∈ Finset.range (pcs ν K).xN,
            ∑ M ∈ Q2.Mset (pcs ν K), Q2.jw (pcs ν K) x M k1 k2 *
            ((((pcs ν K).base.ubox ×ˢ Finset.range (pcs ν K).base.Y).filter (fun uy =>
              dist1 ((((Pk P (kOf k1 k2 ii)).eval ((pcs ν K).base.pos x M uy.1 uy.2) : ℤ) : ℝ) /
                (b : ℝ) ^ l) ≤ ((b : ℝ) ^ ν) ^ (-c4))).card : ℝ) /
              ((∏ h : Fin (pcs ν K).H, ((pcs ν K).base.R h : ℝ)) * (pcs ν K).base.Y)
          ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-- 9. PR l.48 + INT §6 ¶5 for each label at `d = 2`: one differencing step. -/
def claimPQ_cauchy_step : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ) (hu : 0 < u),
    PRegimeQ b P (fun pp => ForBandsP b P u pp (fun pcs => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 →
      c4 < c40 → ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
      ∀ x : ℤ, 0 ≤ x → x < ((pcs ν K).xN : ℤ) → ∀ M ∈ Q2.Mset (pcs ν K),
      ∀ k1 ∈ (pcs ν K).kbox, ∀ k2 ∈ (pcs ν K).kbox, Q2.W (pcs ν K) 1 x M k1 k2 ≠ 0 → ∀ ii : Bool,
      ∀ (hh : Fin (pcs ν K).H) (lo hi : ℕ), (pcs ν K).bd.bot hh ≤ lo → hi ≤ (pcs ν K).bd.top hh →
        (pcs ν K).base.wd hh ≤ (hi : ℝ) - lo → (hi : ℝ) - lo ≤ 3 * (pcs ν K).base.wd hh →
      ∀ (v : Fin (pcs ν K).H → ℤ), (∀ i, (|v i| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((pcs ν K).base.Δ / 20)) →
      ∀ (uh : ℤ), (|uh| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((pcs ν K).base.Δ / 20) →
      ∀ (ul : Fin (pcs ν K).H → ℕ), (∀ i, ul i < (pcs ν K).base.R i) → ∀ y < (pcs ν K).base.Y,
      ∀ Δt : ℤ, |Δt| < (pcs ν K).base.G hh →
        let c : ℤ := x + ∑ i : Fin (pcs ν K).H, (if i < hh then (pcs ν K).base.q i M * v i else 0)
        let n : ℤ := c + (pcs ν K).base.q hh M * uh
          + ∑ i : Fin (pcs ν K).H, (if hh < i then (pcs ν K).base.q i M * (ul i : ℤ) else 0)
          + ((pcs ν K).base.Q : ℤ) * y
        (∀ α ∈ ((pcs ν K).lab (kOf k1 k2 ii)).monos hh,
          dist1 (((pcs ν K).lab (kOf k1 k2 ii)).fco hh M hi c α * Δt)
            ≤ 2 * ((pcs ν K).lab (kOf k1 k2 ii)).dco hh α) →
        ((b : ℝ) ^ ν) ^ (-c4) < dist1 ((((Pk P (kOf k1 k2 ii)).eval n : ℤ) : ℝ) / (b : ℝ) ^ lo) →
        H4.word b lo hi ((Pk P (kOf k1 k2 ii)).eval (n + (pcs ν K).base.q hh M * Δt))
          = H4.word b lo hi ((Pk P (kOf k1 k2 ii)).eval n)))

/-- 10. PR l.82 + INT §6 ¶2 for the d = 2 pair: sums ≤ pair model up to a power. USED. -/
def claimPQ_sampling : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ) (hu : 0 < u),
    PRegimeQ b P (fun pp => ForBandsP b P u pp (fun pcs => ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ a a' : ℕ → ℕ → ℕ, (∀ k1 k2, b ^ ν ≤ a k1 k2 ∧ a' k1 k2 ≤ 2 * b ^ (ν + 1)) →
        ∀ Rf : ℕ → ℕ → ℝ[X], (∀ k1 k2, (Rf k1 k2).natDegree ≤ D) →
          ∑ k1 ∈ Ico K (2 * K), ∑ k2 ∈ Ico K (2 * K),
            ‖∑ x ∈ Ico (a k1 k2) (a' k1 k2),
              Spec.e (γ * (Spec.sb b (P.eval ((k1 * x : ℕ) : ℤ)) : ℝ)
                - γ * (Spec.sb b (P.eval ((k2 * x : ℕ) : ℤ)) : ℝ) + (Rf k1 k2).eval (x : ℝ))‖
          ≤ (K : ℝ) ^ 2 * (4 * b * (b : ℝ) ^ ν * Q2.model (pcs ν K) γ Rf a a'
              + C * ((b : ℝ) ^ ν) ^ (1 - c))))

/-- 11. PR l.46–48 + INT §6 end for the d = 2 pair. USED. -/
def claimPQ_high_bands_deleted : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ) (hu : 0 < u),
    PRegimeQ b P (fun pp => ForBandsP b P u pp (fun pcs => ∃ p : ℕ, 1 ≤ p ∧ ∃ Nmax : ℕ,
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ a a' : ℕ → ℕ → ℕ, (∀ k1 k2, b ^ ν ≤ a k1 k2 ∧ a' k1 k2 ≤ 2 * b ^ (ν + 1)) →
        ∀ Rf : ℕ → ℕ → ℝ[X], (∀ k1 k2, (Rf k1 k2).natDegree ≤ D) →
          ∃ N ≤ Nmax, ∃ s : PSched (pcs ν K).H N, (pcs ν K).SchedOKP s ∧
            (Q2.model (pcs ν K) γ Rf a a') ^ p
              ≤ C * Q2.term (pcs ν K) s γ Rf + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- 12. PR l.48 + "Quadratics" + INT (9) for the d = 2 pair (`B = ⌊.03ν⌋`). USED. -/
def claimPQ_eq9 : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ) (hu : 0 < u),
    PRegimeQ b P (fun pp => ForBandsP b P u pp (fun pcs => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ →
      ℓ < ℓ0 → ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ K, Kok b u ν K → ∀ N ≤ Nmax, ∀ s : PSched (pcs ν K).H N, (pcs ν K).SchedOKP s →
          Q2.failMass (pcs ν K) s ℓ ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-- 13. PR l.48 + INT §8 ¶1–3 for the d = 2 pair. USED. -/
def claimPQ_block_deletion : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ) (hu : 0 < u),
    PRegimeQ b P (fun pp => ForBandsP b P u pp (fun pcs => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ →
      ℓ < ℓ0 → ∀ Nmax : ℕ, ∃ Kmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ Rf : ℕ → ℕ → ℝ[X], (∀ k1 k2, (Rf k1 k2).natDegree ≤ D) →
        ∀ N ≤ Nmax, ∀ s : PSched (pcs ν K).H N, (pcs ν K).SchedOKP s →
        ∀ k1 ∈ (pcs ν K).kbox, ∀ k2 ∈ (pcs ν K).kbox, ∀ x ∈ (pcs ν K).xret,
        ∀ M ∈ Q2.Mset (pcs ν K), ∀ uu ∈ (pcs ν K).base.ubox,
        ∀ t ∈ (pcs ν K).tbox s, ∀ t' ∈ (pcs ν K).tbox s, Q2.pass9 (pcs ν K) s ℓ x M k1 k2 uu t t' →
          ∃ K', 1 ≤ K' ∧ K' ≤ Kmax ∧
            ((pcs ν K).tmean s γ (Rf k1 k2) x M k1 k2 uu t t') ^ (2 ^ K')
              ≤ C * ((pcs ν K).L ℓ : ℝ) ^ ((K' : ℝ) * ρ) *
                  ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
                    cubeCarry b hb γ ((pcs ν K).lexp ℓ) K' (fun ω => (κ ω : ℕ))
                + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- 14. the d = 2 pair sampling law on `x ∈ [X, 2bX)` has mass `≤ 2`. USED. -/
def claimPQ_law_mass : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ) (hu : 0 < u),
    PRegimeQ b P (fun pp => ForBandsP b P u pp (fun pcs => ∀ Nmax : ℕ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ K, Kok b u ν K → ∀ N ≤ Nmax, ∀ s : PSched (pcs ν K).H N, (pcs ν K).SchedOKP s →
        Q2.lawMass (pcs ν K) s ≤ 2))

/-! ## Proved parts -/

/-- `L` growth (copy of IntP's `claim_L_growth_P`; degree enters only through `0 < d`). -/
def claimPQ_L_growth : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (u : ℝ) (hu : 0 < u),
    PRegimeQ b P (fun pp => ForBandsP b P u pp (fun pcs => ∀ ℓ : ℝ, 0 < ℓ → ∃ θ : ℝ, 0 < θ ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ((b : ℝ) ^ ν) ^ θ ≤ ((pcs ν K).L ℓ : ℝ)))

theorem claimPQ_L_growth_holds : claimPQ_L_growth := by
  intro b hb P hd u hu
  intro m E hE a0 c0 l' ha hc0 CP hCP
  refine ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 hη1 _ => ⟨1, one_pos, fun χ hχ _ => ?_⟩⟩⟩
  intro ν1 bands hbands ℓ hℓ
  set pp : PPrm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpp
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  have hd0 : (0 : ℝ) < P.natDegree := by exact_mod_cast (by omega : 0 < P.natDegree)
  set Δ0 : ℝ := 2 * lam P.natDegree / (m : ℝ) ^ k with hΔ0
  have hΔ : 0 < Δ0 := by rw [hΔ0]; unfold lam; positivity
  have hDl : ∀ ν K, Dl P.natDegree (pp.at b ν K) = Δ0 := fun ν K => rfl
  set Hmax : ℕ := ⌈4 * (3 * (P.natDegree : ℝ) + 2) / Δ0⌉₊ with hHmax
  have hHb : ∀ ν, ν1 ≤ ν → CP + 1 ≤ ν → ∀ K, Kok b u ν K → (bands ν K).H ≤ Hmax := by
    intro ν hν hCPν K hK
    obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hbands ν hν K hK
    rw [hDl] at hlen
    have tele : ∀ n, n < (bands ν K).H → ∑ h ∈ Finset.range (n + 1),
        (((bands ν K).top h : ℝ) - (bands ν K).bot h) = (bands ν K).top n - (bands ν K).bot 0 := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [Finset.sum_range_succ, ih (by omega), hcont n (by omega)]
        ring
    have hsum := tele ((bands ν K).H - 1) (by omega)
    rw [show (bands ν K).H - 1 + 1 = (bands ν K).H by omega, htop, hbot] at hsum
    have hlow : ∀ h ∈ Finset.range (bands ν K).H,
        Δ0 * ν / 4 ≤ ((bands ν K).top h : ℝ) - (bands ν K).bot h :=
      fun h hh => (hlen h (Finset.mem_range.1 hh)).1
    have hcn := Finset.card_nsmul_le_sum _ _ _ hlow
    rw [Finset.card_range, nsmul_eq_mul, hsum] at hcn
    have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast (by omega : 1 ≤ ν)
    have hCPr : (CP : ℝ) + 1 ≤ ν := by exact_mod_cast hCPν
    obtain ⟨ht0, ht2⟩ := tv_bounds hb (by omega) (Kok_one_le hb hu hK) hK.2
    have hceil : ((⌈(P.natDegree : ℝ) * (1 + tv b ν K) * ν⌉₊ : ℕ) : ℝ)
        ≤ (P.natDegree : ℝ) * (1 + tv b ν K) * ν + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have htv : (P.natDegree : ℝ) * (1 + tv b ν K) * ν ≤ 3 * (P.natDegree : ℝ) * ν := by
      have : (1 + tv b ν K) ≤ 3 := by linarith
      have h0 : (0 : ℝ) ≤ P.natDegree * ν := by positivity
      nlinarith
    have hA : (0 : ℝ) ≤ ((2 * Aex ν : ℕ) : ℝ) := by positivity
    unfold topP at hcn
    push_cast at hcn hA hceil
    have hCPe : (((pp.at b ν K).CP : ℕ) : ℝ) = CP := rfl
    rw [hCPe] at hcn
    have key : ((bands ν K).H : ℝ) * (Δ0 * ν) ≤ 4 * ((3 * (P.natDegree : ℝ) + 2) * ν) := by
      nlinarith
    have hle : ((bands ν K).H : ℝ) ≤ 4 * (3 * (P.natDegree : ℝ) + 2) / Δ0 := by
      rw [le_div_iff₀ hΔ]
      have hν0 : (0 : ℝ) < ν := by linarith
      nlinarith
    exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))
  set χm : ℝ := min 1 χ with hχm
  have hχm0 : 0 < χm := lt_min one_pos hχ
  have hχm1 : χm ≤ 1 := min_le_left _ _
  set ηs : ℝ := χm ^ (2 * Hmax) * η1 with hηs
  have hηs : 0 < ηs := by positivity
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < b := by linarith
  set θ : ℝ := ηs * ℓ / 2 with hθ
  have hθ0 : 0 < θ := by positivity
  have tend : ∀ s : ℝ, 0 < s → ∀ K : ℝ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → K ≤ ((b : ℝ) ^ ν) ^ s := by
    intro s hs K
    have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ s) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hs).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
    exact Filter.eventually_atTop.1 (ht.eventually_ge_atTop K)
  obtain ⟨νa, hνa⟩ := tend ηs hηs 2
  obtain ⟨νc, hνc⟩ := tend θ hθ0 ((2 : ℝ) ^ ℓ * b)
  refine ⟨θ, hθ0, max (max ν1 (CP + 1)) (max νa νc), fun ν hν K hK => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP + 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνa' : νa ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνc' : νc ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  set ηH : ℝ := χ ^ (2 * (bands ν K).H) * η1 with hηHdef
  have hηle : ηs ≤ ηH := by
    have hH := hHb ν hν1 hνCP K hK
    apply mul_le_mul_of_nonneg_right _ hη1.le
    calc χm ^ (2 * Hmax) ≤ χm ^ (2 * (bands ν K).H) := pow_le_of_le_one' hχm0.le hχm1 (by omega)
      _ ≤ χ ^ (2 * (bands ν K).H) := pow_le_pow_left₀ hχm0.le (min_le_right _ _) _
  have hXη : X ^ ηs ≤ X ^ ηH := Real.rpow_le_rpow_of_exponent_le hX1 hηle
  have h2 : 2 ≤ X ^ ηs := hνa ν hνa'
  set Y : ℕ := ⌊X ^ ηH⌋₊ with hYdef
  have hY : X ^ ηs / 2 ≤ (Y : ℝ) := by
    have := Nat.sub_one_lt_floor (X ^ ηH)
    linarith
  have hYpos : (0 : ℝ) < Y := by linarith
  set n : ℕ := ⌊ℓ * Real.logb b Y⌋₊ with hn
  have hn' : ℓ * Real.logb b Y - 1 ≤ (n : ℝ) := (Nat.sub_one_lt_floor _).le
  have hL : ((b : ℝ) ^ (n : ℕ)) ≥ (Y : ℝ) ^ ℓ / b := by
    rw [← Real.rpow_natCast]
    calc (Y : ℝ) ^ ℓ / b = (b : ℝ) ^ (ℓ * Real.logb b Y - 1) := by
          rw [Real.rpow_sub hb0, Real.rpow_one, mul_comm, Real.rpow_mul hb0.le,
            Real.rpow_logb hb0 hb1.ne' hYpos]
      _ ≤ (b : ℝ) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1.le hn'
  have hYl : (X ^ ηs / 2) ^ ℓ ≤ (Y : ℝ) ^ ℓ := Real.rpow_le_rpow (by positivity) hY hℓ.le
  rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hX0.le] at hYl
  have hc := hνc ν hνc'
  have hsplit : X ^ (ηs * ℓ) = X ^ θ * X ^ θ := by
    rw [← Real.rpow_add hX0]; congr 1; rw [hθ]; ring
  have hgoal : X ^ θ ≤ (b : ℝ) ^ (n : ℕ) := by
    have h2l : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
    have hXθ : 0 ≤ X ^ θ := by positivity
    have : X ^ θ * ((2 : ℝ) ^ ℓ * b) ≤ X ^ (ηs * ℓ) := by
      rw [hsplit]; exact mul_le_mul_of_nonneg_left hc hXθ
    have h3 : X ^ θ ≤ X ^ (ηs * ℓ) / 2 ^ ℓ / b := by
      rw [le_div_iff₀ hb0, le_div_iff₀ h2l]; nlinarith
    calc X ^ θ ≤ X ^ (ηs * ℓ) / 2 ^ ℓ / b := h3
      _ ≤ (Y : ℝ) ^ ℓ / b := by gcongr
      _ ≤ _ := hL
  simpa [PCtx.L, Ctx.L, Ctx.lexp, Ctx.Y, Ctx.R, Ctx.η, Ctx.H, Ctx.Xr, PCtx.base, PPrm.at, hpp]
    using hgoal

/-- the d = 2 pair terminal quantity is power-small (copy of IntP's `claim_low_word_P`). -/
def claimPQ_low_word : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ) (hu : 0 < u),
    PRegimeQ b P (fun pp => ForBandsP b P u pp (fun pcs => ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ,
      0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ Rf : ℕ → ℕ → ℝ[X], (∀ k1 k2, (Rf k1 k2).natDegree ≤ D) →
        ∀ N ≤ Nmax, ∀ s : PSched (pcs ν K).H N, (pcs ν K).SchedOKP s →
          Q2.term (pcs ν K) s γ Rf ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

theorem claimPQ_low_word_of (h9c : claimPQ_eq9) (hbdc : claimPQ_block_deletion)
    (hlmc : claimPQ_law_mass) : claimPQ_low_word := by
  intro b hb P hd hlead γ hγ D u hu
  refine pregimeQ_mono (pregimeQ_and (h9c b hb P hd hlead γ hγ D u hu)
    (pregimeQ_and (hbdc b hb P hd hlead γ hγ D u hu)
      (pregimeQ_and (hlmc b hb P hd hlead γ hγ D u hu)
        (claimPQ_L_growth_holds b hb P hd u hu)))) ?_
  rintro pp ⟨h9, hbd, hlm, hLg⟩ ν1 bands hbands Nmax
  obtain ⟨ℓ0, hℓ0, H9⟩ := h9 ν1 bands hbands
  obtain ⟨ℓ1, hℓ1, HB⟩ := hbd ν1 bands hbands
  have hℓpos : 0 < min ℓ0 ℓ1 / 2 := half_pos (lt_min hℓ0 hℓ1)
  have hℓ0' : min ℓ0 ℓ1 / 2 < ℓ0 := by have := min_le_left ℓ0 ℓ1; linarith
  have hℓ1' : min ℓ0 ℓ1 / 2 < ℓ1 := by have := min_le_right ℓ0 ℓ1; linarith
  set ℓ := min ℓ0 ℓ1 / 2 with hℓ
  obtain ⟨c9, hc9, C9, hC9, ν9, H9'⟩ := H9 ℓ hℓpos hℓ0' Nmax
  obtain ⟨Kmax, HB'⟩ := HB ℓ hℓpos hℓ1' Nmax
  obtain ⟨c5, hc5, C5, hC5, HT⟩ := terminal_uniform b hb γ hγ Kmax
  have hρpos : 0 < min (1 / 20) (c5 / (2 * (Kmax + 1))) := lt_min (by norm_num) (by positivity)
  have hρ1 : min (1 / 20) (c5 / (2 * (Kmax + 1))) < 1 / 10 :=
    lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set ρ := min (1 / 20 : ℝ) (c5 / (2 * (Kmax + 1))) with hρ
  obtain ⟨cB, hcB, CB, hCB, νB, HB''⟩ := HB' ρ hρpos hρ1
  obtain ⟨θ, hθ, νL, HL⟩ := hLg ν1 bands hbands ℓ hℓpos
  obtain ⟨νM, HM⟩ := hlm ν1 bands hbands Nmax
  set Nκ : ℝ := (((Kmax + 1) ^ (2 ^ Kmax) : ℕ) : ℝ) with hNκ
  set E : ℝ := CB * Nκ * C5 + CB with hE
  have hE0 : 0 ≤ E := by positivity
  have hc6 : 0 < min (θ * c5 / 2) cB := lt_min (by positivity) hcB
  set c6 := min (θ * c5 / 2) cB with hc6def
  set q : ℝ := (((2 ^ Kmax : ℕ) : ℝ))⁻¹ with hq
  have hq0 : 0 < q := by positivity
  refine ⟨min c9 (c6 * q), lt_min hc9 (mul_pos hc6 hq0), C9 + 2 * E ^ q,
    add_nonneg hC9 (by positivity), max ν9 (max νB (max νL νM)), ?_⟩
  intro ν hν K hK Rf hRf N hN s hs
  have hν9 : ν9 ≤ ν := le_trans (le_max_left _ _) hν
  have hνB : νB ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνL : νL ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνM : νM ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  set pc : PCtx := ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ with hpc
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hb0 : (0 : ℝ) < b := by linarith
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  set ε' : ℝ := (E * X ^ (-c6)) ^ q with hε'
  have hε'0 : 0 ≤ ε' := by positivity
  have hLr : X ^ θ ≤ (pc.L ℓ : ℝ) := HL ν hνL K hK
  have hXθ : 0 < X ^ θ := by positivity
  have hLr1 : 1 ≤ (pc.L ℓ : ℝ) := le_trans (Real.one_le_rpow hX hθ.le) hLr
  have hLpos : 0 < (pc.L ℓ : ℝ) := by linarith
  have hLb : (pc.L ℓ : ℝ) = (b : ℝ) ^ (pc.lexp ℓ) := by
    unfold PCtx.L PCtx.lexp Ctx.L; push_cast; rfl
  have hpass : ∀ k1 ∈ pc.kbox, ∀ k2 ∈ pc.kbox, ∀ x ∈ pc.xret, ∀ M ∈ Q2.Mset pc,
      ∀ uu ∈ pc.base.ubox, ∀ t ∈ pc.tbox s, ∀ t' ∈ pc.tbox s, Q2.pass9 pc s ℓ x M k1 k2 uu t t' →
        pc.tmean s γ (Rf k1 k2) x M k1 k2 uu t t' ≤ ε' := by
    intro k1 hk1 k2 hk2 x hx M hM uu hu' t ht t' ht' hp
    obtain ⟨K', hK1, hK2, hbd'⟩ :=
      HB'' ν hνB K hK Rf hRf N hN s hs k1 hk1 k2 hk2 x hx M hM uu hu' t ht t' ht' hp
    have hsum : ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
        cubeCarry b hb γ (pc.lexp ℓ) K' (fun ω => (κ ω : ℕ))
          ≤ Nκ * (C5 * (pc.L ℓ : ℝ) ^ (-c5)) := by
      have hterm : ∀ κ : (Fin K' → Bool) → Fin (K' + 1),
          cubeCarry b hb γ (pc.lexp ℓ) K' (fun ω => (κ ω : ℕ)) ≤ C5 * (pc.L ℓ : ℝ) ^ (-c5) := by
        intro κ
        refine (HT K' hK1 hK2 (pc.lexp ℓ) _).trans (le_of_eq ?_)
        rw [hLb, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
        congr 2; ring
      refine (Finset.sum_le_card_nsmul _ _ _ fun κ _ => hterm κ).trans ?_
      rw [nsmul_eq_mul, Finset.card_univ]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [hNκ]
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      exact_mod_cast Nat.pow_le_pow_of_le (by omega) (Nat.pow_le_pow_right (by norm_num) hK2)
        |>.trans (Nat.pow_le_pow_left (by omega) _)
    have hK'ρ : (K' : ℝ) * ρ ≤ c5 / 2 := by
      have hK : (K' : ℝ) ≤ Kmax := by exact_mod_cast hK2
      have hρle : ρ ≤ c5 / (2 * (Kmax + 1)) := min_le_right _ _
      have hpos : (0 : ℝ) < 2 * (Kmax + 1) := by positivity
      have : ρ * (2 * (Kmax + 1)) ≤ c5 := by
        have := (le_div_iff₀ hpos).1 hρle; linarith
      nlinarith [hρpos.le]
    have hLρ : (pc.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) * (pc.L ℓ : ℝ) ^ (-c5) ≤ X ^ (-c6) := by
      rw [← Real.rpow_add hLpos]
      calc (pc.L ℓ : ℝ) ^ ((K' : ℝ) * ρ + -c5) ≤ (pc.L ℓ : ℝ) ^ (-(c5 / 2)) :=
            Real.rpow_le_rpow_of_exponent_le hLr1 (by linarith)
        _ ≤ (X ^ θ) ^ (-(c5 / 2)) := Real.rpow_le_rpow_of_nonpos hXθ hLr (by linarith)
        _ = X ^ (-(θ * c5 / 2)) := by rw [← Real.rpow_mul hX0.le]; congr 1; ring
        _ ≤ X ^ (-c6) := Real.rpow_le_rpow_of_exponent_le hX
            (by have := min_le_left (θ * c5 / 2) cB; linarith)
    have hX6b : X ^ (-cB) ≤ X ^ (-c6) :=
      Real.rpow_le_rpow_of_exponent_le hX (by have := min_le_right (θ * c5 / 2) cB; linarith)
    have h1 := mul_le_mul_of_nonneg_left hsum
      (show 0 ≤ CB * (pc.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) by positivity)
    have h3 := mul_le_mul_of_nonneg_left hLρ (show 0 ≤ CB * Nκ * C5 by positivity)
    have h4 := mul_le_mul_of_nonneg_left hX6b hCB
    have hEX : E * X ^ (-c6) = CB * Nκ * C5 * X ^ (-c6) + CB * X ^ (-c6) := by rw [hE]; ring
    have h2 : CB * (pc.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) * (Nκ * (C5 * (pc.L ℓ : ℝ) ^ (-c5)))
        = CB * Nκ * C5 * ((pc.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) * (pc.L ℓ : ℝ) ^ (-c5)) := by ring
    have htm : (pc.tmean s γ (Rf k1 k2) x M k1 k2 uu t t') ^ (2 ^ K') ≤ E * X ^ (-c6) := by
      rw [hEX]; linarith
    have ht0 : 0 ≤ pc.tmean s γ (Rf k1 k2) x M k1 k2 uu t t' := norm_nonneg _
    have ht1 := pc.tmean_le_one s γ (Rf k1 k2) x M k1 k2 uu t t'
    have htm' : (pc.tmean s γ (Rf k1 k2) x M k1 k2 uu t t') ^ (2 ^ Kmax) ≤ E * X ^ (-c6) :=
      (pow_le_of_le_one' ht0 ht1 (Nat.pow_le_pow_right (by norm_num) hK2)).trans htm
    have hroot := Real.pow_rpow_inv_natCast ht0 (by positivity : (2 ^ Kmax : ℕ) ≠ 0)
    rw [← hroot]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast htm') hq0.le
  have hterm : Q2.term pc s γ Rf ≤ Q2.failMass pc s ℓ + ε' * Q2.lawMass pc s := by
    have hle : Q2.term pc s γ Rf ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret,
        ∑ M ∈ Q2.Mset pc, ∑ uu ∈ pc.base.ubox, ∑ t ∈ pc.tbox s, ∑ t' ∈ pc.tbox s,
          ((if Q2.pass9 pc s ℓ x M k1 k2 uu t t' then 0 else Q2.lawW pc s x M k1 k2 uu t t')
            + ε' * Q2.lawW pc s x M k1 k2 uu t t') := by
      unfold Q2.term
      gcongr with k1 hk1 k2 hk2 x hx M hM uu hu' t ht t' ht'
      have hw := Q2.lawW_nonneg pc s x M k1 k2 uu t t'
      have h1 := pc.tmean_le_one s γ (Rf k1 k2) x M k1 k2 uu t t'
      split_ifs with hp
      · have := hpass k1 hk1 k2 hk2 x hx M hM uu hu' t ht t' ht' hp
        nlinarith
      · nlinarith
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hle
    unfold Q2.failMass Q2.lawMass
    exact hle
  have hfail := H9' ν hν9 K hK N hN s hs
  have hmass := HM ν hνM K hK N hN s hs
  have hε'eq : ε' = E ^ q * X ^ (-c6 * q) := by
    rw [hε', Real.mul_rpow hE0 (by positivity), ← Real.rpow_mul hX0.le]
  have hc : min c9 (c6 * q) ≤ c9 := min_le_left _ _
  have hc' : min c9 (c6 * q) ≤ c6 * q := min_le_right _ _
  have e9 : X ^ (-c9) ≤ X ^ (-(min c9 (c6 * q))) :=
    Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have e6 : X ^ (-c6 * q) ≤ X ^ (-(min c9 (c6 * q))) :=
    Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hEq0 : 0 ≤ E ^ q := by positivity
  have k1 := mul_le_mul_of_nonneg_left e9 hC9
  have k2 := mul_le_mul_of_nonneg_left e6 hEq0
  have k3 := mul_le_mul_of_nonneg_left hmass hε'0
  rw [hε'eq] at k3
  nlinarith

/-! ## Assembly -/

/-- radix-scale d = 2 pair estimate from the claims (copy of IntP's `pair_core_from_claims`). -/
theorem pairQ_core_from_claims (hsep : claimPQ_separation_exists)
    (hbandsc : claimPQ_bands_exist) (hsamp : claimPQ_sampling) (hhigh : claimPQ_high_bands_deleted)
    (h9c : claimPQ_eq9) (hbdc : claimPQ_block_deletion) (hlmc : claimPQ_law_mass)
    (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (u : ℝ) (hu : 0 < u) (D : ℕ) :
    PairCoreD b P γ u D := by
  obtain ⟨m, E, hE⟩ := claim_haight_exists P.natDegree (by omega)
  obtain ⟨a0, c0, hc0, l', hs⟩ := hsep P.natDegree hd m E hE
  obtain ⟨CP, hCP⟩ := claimP_CP_exists_holds b hb P
  have hreg := pregimeQ_and (hsamp b hb P hd hlead γ hγ D u hu)
    (pregimeQ_and (hhigh b hb P hd hlead γ hγ D u hu)
      (claimPQ_low_word_of h9c hbdc hlmc b hb P hd hlead γ hγ D u hu))
  obtain ⟨pp, ⟨hS, hH, hL⟩, hE', ha', -, hk, -, -⟩ :=
    pregimeQ_pick hreg m E hE a0 c0 l' hs hc0 CP hCP
  obtain ⟨ν1, bands, hbands⟩ := hbandsc b hb P hd u hu pp hE' ha' hk
  obtain ⟨c1, hc1, C1, hC1, ν01, hS'⟩ := hS ν1 bands hbands
  obtain ⟨p, hp, Nmax, c2, hc2, C2, hC2, ν02, hH'⟩ := hH ν1 bands hbands
  obtain ⟨c3, hc3, C3, hC3, ν03, hL'⟩ := hL ν1 bands hbands Nmax
  have hc' : 0 < min c2 c3 := lt_min hc2 hc3
  set K1 : ℝ := (b : ℝ) ^ p * (C2 * C3 + C2) with hK1
  have hK10 : 0 ≤ K1 := by positivity
  refine ⟨min c1 (min c2 c3 / p), lt_min hc1 (div_pos hc' (by exact_mod_cast hp)),
    4 * K1 ^ ((p : ℝ)⁻¹) + C1, max ν01 (max ν02 ν03), ?_⟩
  intro ν hν K hK a a' haa Rf hRf
  have hν1 : ν01 ≤ ν := le_trans (le_max_left _ _) hν
  have hν2 : ν02 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν3 : ν03 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  have hX : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have h1 := hS' ν hν1 K hK a a' haa Rf hRf
  obtain ⟨N, hN, s, hs, h2⟩ := hH' ν hν2 K hK a a' haa Rf hRf
  have h3 := hL' ν hν3 K hK Rf hRf N hN s hs
  set Mo : ℝ := (b : ℝ) * Q2.model (⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ : PCtx) γ Rf a a'
    with hMo
  have h2' : (Q2.model (⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ : PCtx) γ Rf a a') ^ p
      ≤ (C2 * C3 + C2) * ((b : ℝ) ^ ν) ^ (-(min c2 c3)) := by
    have e3 : ((b : ℝ) ^ ν) ^ (-c3) ≤ ((b : ℝ) ^ ν) ^ (-(min c2 c3)) :=
      Real.rpow_le_rpow_of_exponent_le hX (by have := min_le_right c2 c3; linarith)
    have e2 : ((b : ℝ) ^ ν) ^ (-c2) ≤ ((b : ℝ) ^ ν) ^ (-(min c2 c3)) :=
      Real.rpow_le_rpow_of_exponent_le hX (by have := min_le_left c2 c3; linarith)
    have := mul_le_mul_of_nonneg_left h3 hC2
    have := mul_le_mul_of_nonneg_left e3 (mul_nonneg hC2 hC3)
    have := mul_le_mul_of_nonneg_left e2 hC2
    nlinarith
  have h2'' : Mo ^ p ≤ K1 * ((b : ℝ) ^ ν) ^ (-(min c2 c3)) := by
    rw [hMo, mul_pow, hK1, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2' (by positivity)
  have hfb := final_bound ((b : ℝ) ^ ν) Mo (4 * (b : ℝ) ^ ν * Mo + C1 * ((b : ℝ) ^ ν) ^ (1 - c1))
    C1 c1 K1 (min c2 c3) p hX hp hC1 hK10 le_rfl h2''
  have hK2 : (0 : ℝ) ≤ (K : ℝ) ^ 2 := by positivity
  have hrw : 4 * (b : ℝ) * (b : ℝ) ^ ν *
      Q2.model (⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ : PCtx) γ Rf a a'
      = 4 * (b : ℝ) ^ ν * Mo := by rw [hMo]; ring
  rw [hrw] at h1
  calc _ ≤ _ := h1
    _ ≤ (K : ℝ) ^ 2 * ((4 * K1 ^ ((p : ℝ)⁻¹) + C1) *
          ((b : ℝ) ^ ν) ^ (1 - min c1 (min c2 c3 / p))) := mul_le_mul_of_nonneg_left hfb hK2
    _ = _ := by ring

/-- **`H4.PairEst` for `d = 2` from the named claims** (the claims are hypotheses). -/
theorem pairQ_from_claims (hsep : claimPQ_separation_exists)
    (hbandsc : claimPQ_bands_exist) (hsamp : claimPQ_sampling)
    (hhigh : claimPQ_high_bands_deleted) (h9c : claimPQ_eq9) (hbdc : claimPQ_block_deletion)
    (hlmc : claimPQ_law_mass)
    (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (u : ℝ) (hu : 0 < u) :
    H4.PairEst b P γ u :=
  pairEst_of_core b hb P γ u hu fun D =>
    pairQ_core_from_claims hsep hbandsc hsamp hhigh h9c hbdc hlmc b hb P hd hlead γ hγ u hu D

end

end H4.IntPQ

#print axioms H4.IntPQ.pairQ_from_claims
