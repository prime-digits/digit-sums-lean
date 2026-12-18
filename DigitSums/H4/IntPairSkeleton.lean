import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs
import DigitSums.H4.SbMod
import DigitSums.H4.GuardedWord
import DigitSums.H4.PeriodicTent
import DigitSums.H4.GowersDefs
import DigitSums.H4.Haight
import DigitSums.H4.GowersCS
import DigitSums.H4.CarryAutomaton
import DigitSums.H4.PrimesAssembly
import DigitSums.H4.IntAll

/-!
# PR pair architecture for `d ≥ 3` (Q8010b, node IntPairSkeleton)

Sources: PR = `series/H4/frozen/difference-basis-primes.FROZEN-a46f8c5c.md` (90 lines;
"The required average" l.18–28, "Grid and joint weight for d≥2" l.30–44, "Draws and terminal
tests" l.46–48, assembly remark l.82); INT = `series/H4/frozen/difference-basis.FROZEN-1a58d1cf.md`.
Target: `H4.PairEst b P γ u` (PrimesAssembly.lean) for `d = P.natDegree ≥ 3`, every `u > 0`.

Design (moderator request, 16 Dec): every open claim is a CLOSED `def claimP_<name> : Prop`;
the assembly `pair_from_claims` takes the claims it uses as hypotheses, so this file contains
no `sorry` and `#print axioms pair_from_claims` shows only `propext, Classical.choice,
Quot.sound`. Claim workers prove `theorem claimP_<name>_holds : claimP_<name>` in
`IntPC_<name>.lean` (importing this file); they may take as hypotheses claims listed EARLIER
below (the INT dependency order), e.g. `(h4 : claimP_eq4) : claimP_mass`.

Layout (namespace `H4.IntP`; INT definitions reused from `H4.Int`, imported via `IntAll`).
* data: `Pk P k = P(kx)`, `kOf`, `tv b ν K = log_X K`, `topP` (upper edge `⌈d(1+t)ν⌉ + C_P`),
  `lmaxP`, `SepOKP` (separation from `0` and `d-r-j+rμ+dt`), `CPOKP`, `BandsOKP`, `PPrm`
  (`a0` a function of `t`), `Kok` (`X^u ≤ K ≤ bX`), `PCtx` (one scale `(ν, K)`), `PSched` (INT
  schedule + a label per step).
* `PCtx.base` = INT context of `P` (all label-independent INT data: `X, A, Q, B, Δ, M, q_h,
  R_h, G_h, w_h, Y, L, V0`, slots (2), positions); `PCtx.lab k` = INT context of `P(kx)`: its
  `phi` = `M^r × (Taylor coefficient of P(kx) in x)/b^D` (PR l.36) and its `monos, fco, dco,
  dlaw` = per-label draw data (8). Unchanged INT definitions are reused this way.
* pair weight `W` (doubled active slots `activeP`: `0 < D < (s+rμ+dt)ν`), `Z` (zero modes
  separately per label), joint law `jw` on `(x, M, k₁, k₂)` (x uniform on `[0,4bX)`), `Fp`,
  `Flow` (low digits of both labels), `model`, `lawW` (draws of the step's label), `tmean`,
  `term`, `lawMass`, `pass9` (tests (9) for both labels, distinguished slope = label 1 at
  corner 0), `failMass`.  INT `cubeCarry` reused for the terminal cube.
* `PRegime` (order: Haight, `a0(·)` with uniform `c0`, `C_P`; then `k`; then `η₁`; then `χ`),
  `ForBandsP` (bands indexed by `(ν, K)`).

Claims (order = allowed dependency order; source; INT proof adapted; estimated size):
 1. `claimP_separation_exists`  PR l.32–35, INT l.37–41; adapts IntC_claim_separation_exists
    (230 l.) uniformly in `t ∈ [0,2]` (the `dt` shift is one more translate). ~300 l.
 2. `claimP_CP_exists`  PR l.32 (`C_P` for outputs up to `16b²X^{1+t}`): PROVED here
    (`claimP_CP_exists_holds`).
 3. `claimP_bands_exist`  PR l.32, INT l.23–27; adapts IntC_claim_bands_exist (300 l.) with the
    top `⌈d(1+t)ν⌉+C_P`, uniform in admissible `K`. ~400 l.
 4. `claimP_eq4`  PR l.38–42, INT (4) l.67–71; adapts IntC_claim_eq4 (1850 l.): box of at most
    five variables `(x, M, M', k₁, k₂)`; monomial `M^r k_i^d x^s`. ~2500 l.
 5. `claimP_eq5`  PR l.42 (`M² k_i^d x^{d-3}`), INT (5) l.73–77; adapts IntC_claim_eq5 (1450 l.). ~1800 l.
 6. `claimP_mass`  INT §5 ¶1 l.81 (pair law); adapts IntC_claim_mass (125 l.). ~200 l.
 7. `claimP_stability`  PR l.42 ("Translation changes only x"), INT §5 l.81–89; adapts
    IntC_claim_stability (1550 l.), per fixed `(M,k₁,k₂)`. ~1700 l.
 8. `claimP_eq6`  PR l.42 last sentence, INT (6) l.91–96; adapts IntC_claim_eq6 (940 l.) with
    `P ↦ P(k_i·)`; inactive slots need the `dt` in the threshold. ~1000 l.
 9. `claimP_guard`  PR l.44 (averaged guard on `k_i^d x^d`), INT l.111; adapts IntC_claim_guard
    (550 l.). ~700 l.
10. `claimP_cauchy_step`  PR l.48, INT l.120; adapts IntC_claim_cauchy_step (750 l.) per label. ~800 l.
11. `claimP_sampling`  PR l.82 (radix shells), INT §6 ¶2 l.109; adapts IntC_claim_sampling
    (690 l.) with the pair average. ~900 l.
12. `claimP_high_bands_deleted`  PR l.38–48, INT §6 l.98–122; adapts
    IntC_claim_high_bands_deleted (4370 l.), steps carry a label. ~4500 l.
13. `claimP_eq9`  PR l.48, INT §7 l.124–145; adapts IntC_claim_eq9 (4850 l.); new cases:
    same corner / different labels (coefficient of `k₁^d x^{d-1}`). ~5000 l.
14. `claimP_block_deletion`  PR l.48, INT §8 l.147–157; adapts IntC_claim_block_deletion
    (4760 l.), blocks of both labels deleted, label-1 corner-0 block retained. ~4800 l.
15. `claimP_law_mass`  (normalized laws, `claimP_mass`); adapts IntC_claim_law_mass (260 l.). ~300 l.
`pair_from_claims` takes 1,3,11,12,13,14,15 as hypotheses (2 is proved); 4–10 are the inputs PR/INT use to prove 11–15.

PROVED here (no sorry): `claimP_CP_exists_holds`, `pregime_and/mono/pick`, `tv_bounds` (`0 ≤ t ≤ 2`), `Kok_one_le`,
`PCtx.Z_nonneg/jw_nonneg/lawW_nonneg/tmean_le_one`, `claim_L_growth_P` (band count bounded,
`L ≥ X^θ`), `claim_low_word_P` (from 13, 14, 15, `claim_L_growth_P` and the INT terminal cube
`H4.Int.terminal_uniform` = `H4.gcs` + `H4.carry_automaton`), `pair_core_from_claims`
(radix scales), `pairEst_of_core` (radix-shell reduction from natural `X` to `X' = b^{⌊log_b X⌋}`),
`pair_from_claims`.

Reading choices (recorded, not gaps):
* radix shells (PR l.82 "Cover … by a bounded number of radix shells … including fixed
  comparison factors"): the claims work at `X = b^ν` with windows `[X, 2bX)` and
  `X^u ≤ K ≤ bX`; accordingly `x` is uniform on `[0, 4bX)`, `C_P` covers outputs up to
  `16b²X^{1+t}`, and `t = log_X K ∈ [0, 2]` (`1 + o(1)` in PR). `pairEst_of_core` then gives
  `PairEst` for every natural `X`.
* the offset `a0` is a function of `t` with `c0`, `l'` uniform (PR l.35); `k, η₁, χ` uniform in `K`.
* the joint law is normalized once (global `Z`), the pair being coordinates (PR l.42); `Z` is
  over pairs of per-label zero modes (it equals the square of the one-label `Z`).
* shifts in `claimP_stability` may depend on `(M, k₁, k₂)` (translation "with k held fixed").
* tests (9) are imposed for both labels at all corners, with the label-1/corner-0 exclusion;
  `claimP_eq5` is stated for both labels (symmetric law).
* schedule validity is INT's `SchedOK` (labels free); PR's "one step per label, word and
  inherited corner" is one such schedule.

GAP notes (none blocking; python3 -I checks, 16 Dec 2026):
-- GAP (PR l.32 vs l.20): PR fixes the upper edge `⌈d(1+t)ν⌉ + C_P` with `t = log_X K`; with
   `K ≤ bX` and windows up to `2bX` the outputs reach `≈ 16b²X^{1+t}`, absorbed by `C_P`
   (`CPOKP`), and `t ≤ 1 + 1/ν ≤ 2` (proved: `tv_bounds`).
-- check (PR l.42, d = 3): coefficient of `M²k_i³` in (5): `b^{2a_h-B}` ∈ `[X^{-.0493}, X^{-.038}]`
   (INT numbers, unchanged by labels) vs inverse threshold `X^{-2μ-3t} ≤ X^{-.1}`: consistent;
   d ≥ 4: `[X^{-.4995}, X^{-.4885}]` vs `≤ X^{-1.0005-dt}`: consistent.
-- check (PR l.42): slot size of label `k` is `M^r k^{r+j} P_{r+j}(kx) ≍ X^{rμ+dt+s}`, so the
   active threshold `s + rμ + dt` and the second separation target `d-r-j+rμ+dt` match.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntP

open H4.Int

noncomputable section

/-! ## Data of the pair construction -/

/-- the label polynomial `P_k(x) = P(kx)`. -/
def Pk (P : ℤ[X]) (k : ℕ) : ℤ[X] := P.comp (Polynomial.C (k : ℤ) * Polynomial.X)

/-- the multiplier of label `i` (`false` = label 1 = `k₁`, `true` = label 2 = `k₂`). -/
def kOf (k1 k2 : ℕ) (i : Bool) : ℕ := if i then k2 else k1

/-- `t = log_X K`, `X = b^ν` (PR "Grid and joint weight", l.32). -/
def tv (b ν K : ℕ) : ℝ := Real.logb ((b : ℝ) ^ ν) K

/-- pair upper edge `⌈d(1+t)ν⌉ + C_P` (PR l.32). -/
def topP (d ν : ℕ) (s : ℝ) (CP : ℕ) : ℕ := ⌈(d : ℝ) * (1 + s) * ν⌉₊ + CP

/-- bound for the integer `l` in `p = 2λ(l + e - e')` (pair grid endpoints lie in `(0, 3d+1]`
for `t ≤ 2`). -/
def lmaxP (d : ℕ) : ℤ := ⌈(3 * (d : ℝ) + 1) / (2 * lam d)⌉ + 1

/-- PR l.32–35: INT §2 separation with the extra target: every normalized slot value stays at
distance `≥ c0` from `0` and from `d - r - j + rμ + ds` (`s = t`), for every `k ≥ l'`. -/
def SepOKP (d m : ℕ) (E : Finset ℕ) (a0 c0 : ℝ) (l' : ℕ) (s : ℝ) : Prop :=
  ∀ k, l' ≤ k → ∀ r j : ℕ, 2 ≤ r → r + j ≤ d → ∀ l : ℤ, 0 ≤ l → l ≤ lmaxP d →
    ∀ σ ∈ nfold (digitSet m E k) r,
      c0 ≤ |2 * lam d * l - r * a0 - 0.9 * j - lam d * σ / (m : ℝ) ^ k| ∧
      c0 ≤ |2 * lam d * l - r * a0 - 0.9 * j - lam d * σ / (m : ℝ) ^ k
              - ((d : ℝ) - r - j + r * mu d + d * s)|

/-- `b^{⌈d(1+s)ν⌉ + C_P}` bounds `|P(n)|` for `0 ≤ n ≤ 16 b² X^{1+s}` (all label outputs
`P(k x)`, `k < 2K = 2X^s`, `0 ≤ x < 4bX + o(X)`). -/
def CPOKP (b : ℕ) (P : ℤ[X]) (CP : ℕ) : Prop :=
  ∀ ν : ℕ, ∀ s : ℝ, 0 ≤ s → ∀ n : ℤ, 0 ≤ n →
    (n : ℝ) ≤ 16 * (b : ℝ) ^ 2 * ((b : ℝ) ^ ν) ^ (1 + s) →
    |P.eval n| < (b : ℤ) ^ topP P.natDegree ν s CP

/-- INT `BandsOK` with the pair upper edge and `lmaxP` (PR l.32). -/
def BandsOKP (P : ℤ[X]) (pr : Prm) (ν : ℕ) (s : ℝ) (bd : Bands) : Prop :=
  1 ≤ bd.H ∧ bd.bot 0 = 2 * Aex ν ∧ bd.top (bd.H - 1) = topP P.natDegree ν s pr.CP ∧
  (∀ h, h + 1 < bd.H → bd.top h = bd.bot (h + 1)) ∧
  ∀ h < bd.H,
    Dl P.natDegree pr * ν / 4 ≤ (bd.top h : ℝ) - bd.bot h ∧
    (bd.top h : ℝ) - bd.bot h ≤ 3 * Dl P.natDegree pr * ν ∧
    bd.top h ≤ bd.p h ∧ (bd.p h : ℝ) ≤ bd.bot h + 4 * Dl P.natDegree pr * ν ∧
    ∃ l : ℤ, 0 ≤ l ∧ l ≤ lmaxP P.natDegree ∧
      ∃ e ∈ digitSet pr.m pr.E pr.k, ∃ e' ∈ digitSet pr.m pr.E pr.k,
        bd.p h = ⌈2 * lam P.natDegree * (l + ((e : ℝ) - e') / (pr.m : ℝ) ^ pr.k) * ν⌉₊ ∧
        bd.a h = ⌊(pr.a0 + lam P.natDegree * e / (pr.m : ℝ) ^ pr.k) * ν⌋₊

/-- pair choices: as INT `Prm` but the offset `a0` is a function of `t` (PR l.35 "The offset
can depend on t"). -/
structure PPrm where
  m : ℕ
  E : Finset ℕ
  a0 : ℝ → ℝ
  k : ℕ
  CP : ℕ
  η1 : ℝ
  χ : ℝ

/-- the INT choices at scale `(ν, K)`: offset `a0(t)`. -/
def PPrm.at (pp : PPrm) (b ν K : ℕ) : Prm :=
  ⟨pp.m, pp.E, pp.a0 (tv b ν K), pp.k, pp.CP, pp.η1, pp.χ⟩

/-- the admissible `K` at scale `ν`: `X^u ≤ K ≤ bX` (PR: `X^u ≤ K ≪ X`, comparison factor `b`
from the radix-shell cover of PR "Arithmetic assembly"). -/
def Kok (b : ℕ) (u : ℝ) (ν K : ℕ) : Prop := ((b : ℝ) ^ ν) ^ u ≤ K ∧ K ≤ b ^ (ν + 1)

/-! ## The context of one scale `(ν, K)` -/

/-- everything fixed at one scale: base, polynomial, INT choices (with `a0 = a0(t)`), `ν`, `K`,
bands. -/
structure PCtx where
  b : ℕ
  P : ℤ[X]
  pr : Prm
  ν : ℕ
  K : ℕ
  bd : Bands

/-- differencing schedule of the pair: INT `Sched` plus the label of each step (PR l.48
"one step per label, word and inherited earlier corner"). -/
structure PSched (H N : ℕ) extends Sched H N where
  lab : Fin N → Bool

namespace PCtx

variable (pc : PCtx)

/-- the label-independent INT context (polynomial `P`; used for `X, A, Q, B, Δ, M, q_h, R_h,
G_h, w_h, Y, L, V0`, slots (2) and positions). -/
def base : Ctx := ⟨pc.b, pc.P, pc.pr, pc.ν, pc.bd⟩
/-- the INT context of label `k`: polynomial `P(kx)` (its `phi` are the Taylor coefficients of
`P(kx)` in `x` times `M^r/b^D`; its `fco, dco, monos, dlaw` are the per-label draw data (8)). -/
def lab (k : ℕ) : Ctx := ⟨pc.b, Pk pc.P k, pc.pr, pc.ν, pc.bd⟩

def d : ℕ := pc.P.natDegree
def H : ℕ := pc.bd.H
def Xn : ℕ := pc.b ^ pc.ν
def Xr : ℝ := (pc.b : ℝ) ^ pc.ν
/-- `t = log_X K`. -/
def t : ℝ := tv pc.b pc.ν pc.K
/-- upper edge `⌈d(1+t)ν⌉ + C_P`. -/
def top : ℕ := topP pc.d pc.ν pc.t pc.pr.CP
/-- `x` is uniform on `[0, 4bX)` (intervals lie in `[X, 2bX)`). -/
def xN : ℕ := 4 * pc.b * pc.Xn
/-- retained `x` range `[X, 2bX)`. -/
def xret : Finset ℕ := Finset.Ico pc.Xn (2 * pc.b * pc.Xn)
/-- multipliers `k ∈ [K, 2K)`. -/
def kbox : Finset ℕ := Finset.Ico pc.K (2 * pc.K)

/-! ### Joint weight (PR l.36–42) -/

/-- active triples of the pair: `0 < D < (s + rμ + dt)ν`, `s = d - r - j`. -/
def activeP : Finset (ℕ × ℕ × ℤ) :=
  pc.base.slots.filter fun τ =>
    0 < τ.2.2 ∧ (τ.2.2 : ℝ) < ((pc.d : ℝ) - τ.1 - τ.2.1 + τ.1 * mu pc.d + pc.d * pc.t) * pc.ν

/-- pair weight: tents at both labels' slots (doubled active slots), widths `w σ_{rj}`. -/
def W (w : ℝ) (x : ℤ) (M k1 k2 : ℕ) : ℝ :=
  ∏ τ ∈ pc.activeP, (ptent (w * pc.base.sig τ) ((pc.lab k1).phi τ x M) *
    ptent (w * pc.base.sig τ) ((pc.lab k2).phi τ x M))

/-- `W` extended by zero outside `0 ≤ x < 4bX`. -/
def Wext (w : ℝ) (x : ℤ) (M k1 k2 : ℕ) : ℝ :=
  if 0 ≤ x ∧ x < (pc.xN : ℤ) then pc.W w x M k1 k2 else 0

/-- zero-mode condition for one label: `∑_D n_{rjD} b^{-D} = 0` for every `(r, j)`. -/
def zeroModeP (n : pc.activeP → ℤ) : Prop :=
  ∀ r j : ℕ, (∑ τ : pc.activeP, if τ.1.1 = r ∧ τ.1.2.1 = j then
      (n τ : ℝ) * (pc.b : ℝ) ^ (-τ.1.2.2) else 0) = 0

/-- `Z` (`w = 1`), `Z⁺` (`w = 4`): total coefficient over the modes that are zero modes
separately for each label (PR l.42 "separately for each label and copy"). -/
def Z (w : ℝ) : ℝ :=
  ∑' n : (pc.activeP → ℤ) × (pc.activeP → ℤ),
    if pc.zeroModeP n.1 ∧ pc.zeroModeP n.2 then
      (∏ τ : pc.activeP, ptentCoeff (w * pc.base.sig τ.1) (n.1 τ)) *
        ∏ τ : pc.activeP, ptentCoeff (w * pc.base.sig τ.1) (n.2 τ)
    else 0

/-- joint law of `(x, M, k₁, k₂)`: density `W/Z` against uniform `x ∈ [0,4bX)`, uniform `M`,
uniform pair in `[K,2K)²` ("retaining the pair as coordinates"). -/
def jw (x : ℤ) (M k1 k2 : ℕ) : ℝ :=
  pc.Wext 1 x M k1 k2 / pc.Z 1 / ((pc.xN : ℝ) * pc.base.Mset.card * (pc.K : ℝ) ^ 2)

/-! ### Sampling model (INT §6 with the pair phase) -/

/-- the pair summand `e(γ s_b(P(k₁n)) - γ s_b(P(k₂n)) + R(n))`. -/
def Fp (γ : ℝ) (Rp : ℝ[X]) (k1 k2 : ℕ) (n : ℤ) : ℂ :=
  Spec.e (γ * (Spec.sb pc.b ((Pk pc.P k1).eval n) : ℝ)
    - γ * (Spec.sb pc.b ((Pk pc.P k2).eval n) : ℝ) + Rp.eval (n : ℝ))

/-- low part: digits below `2A` of both labels, and the twist. -/
def Flow (γ : ℝ) (Rp : ℝ[X]) (k1 k2 : ℕ) (n : ℤ) : ℂ :=
  Spec.e (γ * (Spec.sb pc.b ((Pk pc.P k1).eval n % (pc.b : ℤ) ^ (2 * pc.base.A)) : ℝ)
    - γ * (Spec.sb pc.b ((Pk pc.P k2).eval n % (pc.b : ℤ) ^ (2 * pc.base.A)) : ℝ)
    + Rp.eval (n : ℝ))

/-- the pair model: mean over the joint law of the absolute inner rectangular means, `x`
retained at distance `≥ X^{.95}` inside `I_{k₁k₂} = [a k₁ k₂, a' k₁ k₂)`. -/
def model (γ : ℝ) (Rf : ℕ → ℕ → ℝ[X]) (a a' : ℕ → ℕ → ℕ) : ℝ :=
  ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset,
    pc.jw x M k1 k2 *
      (if (a k1 k2 : ℝ) + pc.Xr ^ (0.95 : ℝ) ≤ x ∧ (x : ℝ) + pc.Xr ^ (0.95 : ℝ) ≤ a' k1 k2
        then 1 else 0) *
      ‖((∏ h : Fin pc.H, (pc.base.R h : ℂ)) * pc.base.Y)⁻¹ *
        ∑ u ∈ pc.base.ubox, ∑ y ∈ Finset.range pc.base.Y,
          pc.Fp γ (Rf k1 k2) k1 k2 (pc.base.pos x M u y)‖

/-! ### Schedules, draws (8) per label, terminal corners -/

/-- validity: INT's `SchedOK` (labels are free). -/
def SchedOKP {N : ℕ} (s : PSched pc.H N) : Prop := pc.base.SchedOK s.toSched

/-- weight of a full sample: `(x, M, k₁, k₂)` from the joint law, `u_h` uniform on `[0, R_h)`,
two independent draws per step from (8) of the step's label at its corner. -/
def lawW {N : ℕ} (s : PSched pc.H N) (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.H → ℕ)
    (t t' : Fin N → ℕ) : ℝ :=
  pc.jw x M k1 k2 * (∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
    ∏ i, ((pc.lab (kOf k1 k2 (s.lab i))).dlaw (s.band i) M (s.hi i)
            (pc.base.cornerPos s.toSched x M u t t' i) (t i) *
          (pc.lab (kOf k1 k2 (s.lab i))).dlaw (s.band i) M (s.hi i)
            (pc.base.cornerPos s.toSched x M u t t' i) (t' i))

def tbox {N : ℕ} (s : PSched pc.H N) : Finset (Fin N → ℕ) :=
  Fintype.piFinset fun i => Finset.range (pc.base.G (s.band i))

/-- terminal corner (common to both labels). -/
def zc {N : ℕ} (s : PSched pc.H N) (x : ℤ) (M : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ)
    (ω : Fin N → Bool) : ℤ :=
  pc.base.zc s.toSched x M u t t' ω

/-- absolute `y`-mean of the product over terminal corners of the low part of both labels. -/
def tmean {N : ℕ} (s : PSched pc.H N) (γ : ℝ) (Rp : ℝ[X]) (x : ℤ) (M k1 k2 : ℕ)
    (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) : ℝ :=
  ‖((pc.base.Y : ℂ))⁻¹ * ∑ y ∈ Finset.range pc.base.Y,
      ∏ ω : Fin N → Bool, cpow ω (pc.Flow γ Rp k1 k2 (pc.zc s x M u t t' ω + (pc.base.Q : ℤ) * y))‖

/-- the terminal quantity, `x ∈ [X, 2bX)`, averaged over the pair. -/
def term {N : ℕ} (s : PSched pc.H N) (γ : ℝ) (Rf : ℕ → ℕ → ℝ[X]) : ℝ :=
  ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset, ∑ u ∈ pc.base.ubox,
    ∑ t ∈ pc.tbox s, ∑ t' ∈ pc.tbox s,
      pc.lawW s x M k1 k2 u t t' * pc.tmean s γ (Rf k1 k2) x M k1 k2 u t t'

def lawMass {N : ℕ} (s : PSched pc.H N) : ℝ :=
  ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset, ∑ u ∈ pc.base.ubox,
    ∑ t ∈ pc.tbox s, ∑ t' ∈ pc.tbox s, pc.lawW s x M k1 k2 u t t'

/-! ### Tests (9) per label -/

def lexp (ℓ : ℝ) : ℕ := pc.base.lexp ℓ
def L (ℓ : ℝ) : ℕ := pc.base.L ℓ

/-- tests (9) for both labels: slopes `a_{i,ω} = k_i P'(k_i z_ω)` (derivative of `P(k_i x)`),
distinguished slope = label 1 at corner `0`. -/
def pass9 {N : ℕ} (s : PSched pc.H N) (ℓ : ℝ) (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.H → ℕ)
    (t t' : Fin N → ℕ) : Prop :=
  let a : Bool → (Fin N → Bool) → ℝ := fun i ω =>
    (((derivative (Pk pc.P (kOf k1 k2 i))).eval (pc.zc s x M u t t' ω) : ℤ) : ℝ)
  let a00 : ℝ := a false (fun _ => false)
  let U : ℝ := (pc.b : ℝ) ^ pc.base.B
  let V0 : ℝ := (pc.b : ℝ) ^ pc.base.v0 ℓ
  let Lc : ℤ := (pc.L ℓ : ℤ) ^ 100
  let Yq : ℝ := (pc.base.Y : ℝ) ^ (-(1 / 4 : ℝ))
  ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ Lc → 1 ≤ |n| → |n| ≤ Lc →
    ∀ v ∈ pc.base.endpts ℓ, ∀ i : Bool, ∀ ω : Fin N → Bool,
      Yq ≤ dist1 (n * a i ω / (pc.b : ℝ) ^ v) ∧
      Yq ≤ dist1 (l * V0 * a00 / U) ∧
      ((i = false ∧ ω = fun _ => false) ∧ (l : ℝ) / U + n / (pc.b : ℝ) ^ v = 0 ∨
        Yq ≤ dist1 (l * a00 / U + n * a i ω / (pc.b : ℝ) ^ v))

def failMass {N : ℕ} (s : PSched pc.H N) (ℓ : ℝ) : ℝ :=
  ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset, ∑ u ∈ pc.base.ubox,
    ∑ t ∈ pc.tbox s, ∑ t' ∈ pc.tbox s,
      if pc.pass9 s ℓ x M k1 k2 u t t' then 0 else pc.lawW s x M k1 k2 u t t'

end PCtx

/-! ## The order of choices -/

/-- the pair order of choices: Haight data, a separated offset function `a0(t)` (uniform `c0`,
`t ∈ [0,2]`) and `C_P` first; then `k` large; then `η₁` small; then `χ` small. -/
def PRegime (b : ℕ) (P : ℤ[X]) (Φ : PPrm → Prop) : Prop :=
  ∀ m E, HaightOK P.natDegree m E → ∀ (a0 : ℝ → ℝ) (c0 : ℝ) (l' : ℕ),
    (∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam P.natDegree ≤ a0 s ∧ a0 s ≤ 2 * lam P.natDegree ∧
      SepOKP P.natDegree m E (a0 s) c0 l' s) → 0 < c0 →
    ∀ CP, CPOKP b P CP →
    ∃ k0 : ℕ, ∀ k, k0 ≤ k → l' ≤ k → ∃ η0 : ℝ, 0 < η0 ∧ ∀ η1 : ℝ, 0 < η1 → η1 < η0 →
      ∃ χ0 : ℝ, 0 < χ0 ∧ ∀ χ : ℝ, 0 < χ → χ < χ0 → Φ ⟨m, E, a0, k, CP, η1, χ⟩

theorem pregime_and {b : ℕ} {P : ℤ[X]} {Φ Ψ : PPrm → Prop} (h1 : PRegime b P Φ)
    (h2 : PRegime b P Ψ) : PRegime b P (fun pr => Φ pr ∧ Ψ pr) := by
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

theorem pregime_mono {b : ℕ} {P : ℤ[X]} {Φ Ψ : PPrm → Prop} (h : PRegime b P Φ)
    (hm : ∀ pr, Φ pr → Ψ pr) : PRegime b P Ψ := by
  intro m E hE a0 c0 l' ha hc0 CP hCP
  obtain ⟨k0, hk⟩ := h m E hE a0 c0 l' ha hc0 CP hCP
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk1 hk2
  refine ⟨η0, hη0, fun η1 h1 h2 => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 h1 h2
  exact ⟨χ0, hχ0, fun χ h3 h4 => hm _ (G χ h3 h4)⟩

theorem pregime_pick {b : ℕ} {P : ℤ[X]} {Φ : PPrm → Prop} (h : PRegime b P Φ) (m : ℕ)
    (E : Finset ℕ) (hE : HaightOK P.natDegree m E) (a0 : ℝ → ℝ) (c0 : ℝ) (l' : ℕ)
    (ha : ∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam P.natDegree ≤ a0 s ∧ a0 s ≤ 2 * lam P.natDegree ∧
      SepOKP P.natDegree m E (a0 s) c0 l' s) (hc0 : 0 < c0) (CP : ℕ) (hCP : CPOKP b P CP) :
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

/-- for every band family (indexed by the scale `(ν, K)`) satisfying `BandsOKP` from some `ν` on
and for all admissible `K`, `Ψ` holds for the contexts of that family. -/
def ForBandsP (b : ℕ) (P : ℤ[X]) (u : ℝ) (pp : PPrm) (Ψ : (ℕ → ℕ → PCtx) → Prop) : Prop :=
  ∀ ν1 : ℕ, ∀ bands : ℕ → ℕ → Bands,
    (∀ ν, ν1 ≤ ν → ∀ K, Kok b u ν K → BandsOKP P (pp.at b ν K) ν (tv b ν K) (bands ν K)) →
    Ψ (fun ν K => ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩)

/-! ## Grid claims (PR l.32–35) -/

/-- PR l.32–35 (pair version of INT §2 last ¶): a separated offset function `a0(t)` with a
constant `c0` uniform in `t ∈ [0, 2]`. -/
def claimP_separation_exists : Prop :=
  ∀ (d : ℕ) (hd : 3 ≤ d) (m : ℕ) (E : Finset ℕ) (hE : HaightOK d m E),
    ∃ a0 : ℝ → ℝ, ∃ c0 : ℝ, 0 < c0 ∧ ∃ l' : ℕ, ∀ s : ℝ, 0 ≤ s → s ≤ 2 →
      lam d ≤ a0 s ∧ a0 s ≤ 2 * lam d ∧ SepOKP d m E (a0 s) c0 l' s

/-- `C_P` exists for the pair upper edge. -/
def claimP_CP_exists : Prop := ∀ (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]), ∃ CP : ℕ, CPOKP b P CP

/-- PR l.32 + INT §2 ¶3: bands with the pair upper edge exist for all large `ν`, uniformly in
the admissible `K`. -/
def claimP_bands_exist : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (u : ℝ)
    (hu : 0 < u) (pp : PPrm) (hE : HaightOK P.natDegree pp.m pp.E)
    (ha : ∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam P.natDegree ≤ pp.a0 s ∧ pp.a0 s ≤ 2 * lam P.natDegree)
    (hk : 1 ≤ pp.k),
    ∃ ν1 : ℕ, ∃ bands : ℕ → ℕ → Bands, ∀ ν, ν1 ≤ ν → ∀ K, Kok b u ν K →
      BandsOKP P (pp.at b ν K) ν (tv b ν K) (bands ν K)

/-! ## Analytic claims -/


/-- PR l.38–42, INT eq. (4): second moment averaged over `x` and the pair, for `W` and `W⁺`;
`Z⁺ ≤ Z`, `Z ≥ 1`. -/
def claimP_eq4 : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ) (hu : 0 < u),
    PRegime b P (fun pp => ForBandsP b P u pp (fun pcs => ∃ c1 : ℝ, 0 < c1 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        (∀ w ∈ ({1, 4} : Finset ℝ),
          (((pcs ν K).xN : ℝ) * (K : ℝ) ^ 2)⁻¹ *
            ∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox, ∑ x ∈ Finset.range (pcs ν K).xN,
              ((((pcs ν K).base.Mset.card : ℝ))⁻¹ * ∑ M ∈ (pcs ν K).base.Mset,
                (pcs ν K).W w x M k1 k2 - (pcs ν K).Z w) ^ 2
          ≤ C * ((b : ℝ) ^ ν) ^ (-c1)) ∧
        (pcs ν K).Z 4 ≤ (pcs ν K).Z 1 ∧ 1 ≤ (pcs ν K).Z 1))

/-- PR l.42, INT eq. (5) for `d ≥ 3` with the monomial `M² k_i^d x^{d-3}`: for each label `i`,
band `h`, `0 < |v| ≤ X^{.01}`; `(P_{k_i}')_2 = (d/dx P(k_i x))^{(2)}/2!`. -/
def claimP_eq5 : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ) (hu : 0 < u),
    PRegime b P (fun pp => ForBandsP b P u pp (fun pcs => ∃ c1 : ℝ, 0 < c1 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ∀ h < (pcs ν K).H, ∀ i : Bool,
        ∀ v : ℤ, v ≠ 0 → (|v| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (0.01 : ℝ) →
        ‖∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox, ∑ x ∈ Finset.range (pcs ν K).xN,
          ∑ M ∈ (pcs ν K).base.Mset, ((pcs ν K).jw x M k1 k2 : ℂ) *
            Spec.e (v * ((pcs ν K).base.q h M : ℝ) ^ 2 *
              (((hasseDeriv 2 (derivative (Pk P (kOf k1 k2 i)))).eval (x : ℤ) : ℤ) : ℝ) /
                (b : ℝ) ^ (pcs ν K).base.B)‖
          ≤ C * ((b : ℝ) ^ ν) ^ (-c1)))

/-- INT §5 ¶1 for the pair law: mass `1 + O(X^{-c})`; `(x, k₁, k₂)`-marginal within `O(X^{-c})`
of uniform in `L¹`. -/
def claimP_mass : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ) (hu : 0 < u),
    PRegime b P (fun pp => ForBandsP b P u pp (fun pcs => ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        |∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox, ∑ x ∈ Finset.range (pcs ν K).xN,
            ∑ M ∈ (pcs ν K).base.Mset, (pcs ν K).jw x M k1 k2 - 1|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c) ∧
        ∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox, ∑ x ∈ Finset.range (pcs ν K).xN,
            |∑ M ∈ (pcs ν K).base.Mset, (pcs ν K).jw x M k1 k2
              - (((pcs ν K).xN : ℝ) * (K : ℝ) ^ 2)⁻¹|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-- PR l.42 ("Translation changes only x"), INT §5 stability: translation of `x` by
`S = ∑_h q_h u_h + Q y` (coefficients may depend on `M, k₁, k₂`), `|u_h|, |y| ≤ X^{Δ/10}`, changes
the pair law by `O(X^{-c2})` in total variation. -/
def claimP_stability : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ) (hu : 0 < u),
    PRegime b P (fun pp => ForBandsP b P u pp (fun pcs => ∃ c2 : ℝ, 0 < c2 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
      ∀ (uu : Fin (pcs ν K).H → ℕ → ℕ → ℕ → ℤ) (y : ℕ → ℕ → ℕ → ℤ),
        (∀ h M k1 k2, (|uu h M k1 k2| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((pcs ν K).base.Δ / 10)) →
        (∀ M k1 k2, (|y M k1 k2| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((pcs ν K).base.Δ / 10)) →
        ∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox,
          ∑ x ∈ Finset.Ico (-((pcs ν K).Xn : ℤ)) ((pcs ν K).xN + (pcs ν K).Xn),
            ∑ M ∈ (pcs ν K).base.Mset,
              |(pcs ν K).Wext 1 (x + ∑ h : Fin (pcs ν K).H, (pcs ν K).base.q h M * uu h M k1 k2
                  + ((pcs ν K).base.Q : ℤ) * y M k1 k2) M k1 k2
                - (pcs ν K).Wext 1 x M k1 k2| / (pcs ν K).Z 1 /
                  (((pcs ν K).xN : ℝ) * (pcs ν K).base.Mset.card * (K : ℝ) ^ 2)
          ≤ C * ((b : ℝ) ^ ν) ^ (-c2)))

/-- PR l.42 ("Stability and (6) include every label by the same Taylor expansion"), INT eq. (6)
for each label: on the support of the pair weight, each band is affine in its own coordinate
modulo `b^{p_h}` for `P(k_i ·)`. -/
def claimP_eq6 : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ) (hu : 0 < u),
    PRegime b P (fun pp => ForBandsP b P u pp (fun pcs => ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ K, Kok b u ν K →
      ∀ x : ℤ, 0 ≤ x → x < ((pcs ν K).xN : ℤ) → ∀ M ∈ (pcs ν K).base.Mset,
      ∀ k1 ∈ (pcs ν K).kbox, ∀ k2 ∈ (pcs ν K).kbox, (pcs ν K).W 1 x M k1 k2 ≠ 0 →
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

/-- PR l.44 (pair case: averaged guard), INT §6 ¶3: for each label `i` and every lower edge `l`
with `1.79ν ≤ l ≤ ⌈d(1+t)ν⌉ + C_P - min_h w_h`, the marked fraction `‖P(k_i n)/b^l‖ ≤ X^{-c4}`
has power-small mass in the pair model law. -/
def claimP_guard : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ) (hu : 0 < u),
    PRegime b P (fun pp => ForBandsP b P u pp (fun pcs => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 →
      c4 < c40 → ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ ii : Bool, ∀ l : ℕ, (1.79 : ℝ) * ν ≤ l →
          (l : ℝ) + (pcs ν K).base.wd ((pcs ν K).H - 1) ≤ (pcs ν K).top →
          ∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox, ∑ x ∈ Finset.range (pcs ν K).xN,
            ∑ M ∈ (pcs ν K).base.Mset, (pcs ν K).jw x M k1 k2 *
            ((((pcs ν K).base.ubox ×ˢ Finset.range (pcs ν K).base.Y).filter (fun uy =>
              dist1 ((((Pk P (kOf k1 k2 ii)).eval ((pcs ν K).base.pos x M uy.1 uy.2) : ℤ) : ℝ) /
                (b : ℝ) ^ l) ≤ ((b : ℝ) ^ ν) ^ (-c4))).card : ℝ) /
              ((∏ h : Fin (pcs ν K).H, ((pcs ν K).base.R h : ℝ)) * (pcs ν K).base.Y)
          ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-- PR l.48 + INT §6 ¶5 for each label: a word `[lo, hi)` of band `h` of `P(k_i ·)` at a corner
is unchanged by `u_h ↦ u_h + Δt` when the draw difference meets the doubled tent conditions of
the label's draw law (8) and the copy is unmarked at `lo`. -/
def claimP_cauchy_step : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ) (hu : 0 < u),
    PRegime b P (fun pp => ForBandsP b P u pp (fun pcs => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 →
      c4 < c40 → ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
      ∀ x : ℤ, 0 ≤ x → x < ((pcs ν K).xN : ℤ) → ∀ M ∈ (pcs ν K).base.Mset,
      ∀ k1 ∈ (pcs ν K).kbox, ∀ k2 ∈ (pcs ν K).kbox, (pcs ν K).W 1 x M k1 k2 ≠ 0 → ∀ ii : Bool,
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

/-- PR l.82 ("Cover … by radix shells", windows `[X, 2bX)`) + INT §6 ¶2 for the pair: the
pair-averaged absolute sums equal the pair model up to a power. -/
def claimP_sampling : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ) (hu : 0 < u),
    PRegime b P (fun pp => ForBandsP b P u pp (fun pcs => ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ a a' : ℕ → ℕ → ℕ, (∀ k1 k2, b ^ ν ≤ a k1 k2 ∧ a' k1 k2 ≤ 2 * b ^ (ν + 1)) →
        ∀ Rf : ℕ → ℕ → ℝ[X], (∀ k1 k2, (Rf k1 k2).natDegree ≤ D) →
          ∑ k1 ∈ Ico K (2 * K), ∑ k2 ∈ Ico K (2 * K),
            ‖∑ x ∈ Ico (a k1 k2) (a' k1 k2),
              Spec.e (γ * (Spec.sb b (P.eval ((k1 * x : ℕ) : ℤ)) : ℝ)
                - γ * (Spec.sb b (P.eval ((k2 * x : ℕ) : ℤ)) : ℝ) + (Rf k1 k2).eval (x : ℝ))‖
          ≤ (K : ℝ) ^ 2 * (4 * b * (b : ℝ) ^ ν * (pcs ν K).model γ Rf a a'
              + C * ((b : ℝ) ^ ν) ^ (1 - c))))

/-- PR l.38–48 + INT §6 end for the pair: after finitely many differencing steps (both labels,
a schedule valid in the sense of `SchedOKP`), a fixed power of the pair model is bounded by the
pair terminal quantity up to a power error. -/
def claimP_high_bands_deleted : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ) (hu : 0 < u),
    PRegime b P (fun pp => ForBandsP b P u pp (fun pcs => ∃ p : ℕ, 1 ≤ p ∧ ∃ Nmax : ℕ,
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ a a' : ℕ → ℕ → ℕ, (∀ k1 k2, b ^ ν ≤ a k1 k2 ∧ a' k1 k2 ≤ 2 * b ^ (ν + 1)) →
        ∀ Rf : ℕ → ℕ → ℝ[X], (∀ k1 k2, (Rf k1 k2).natDegree ≤ D) →
          ∃ N ≤ Nmax, ∃ s : PSched (pcs ν K).H N, (pcs ν K).SchedOKP s ∧
            ((pcs ν K).model γ Rf a a') ^ p
              ≤ C * (pcs ν K).term s γ Rf + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- PR l.48 + INT eq. (9) for the pair: samples failing the tests (9) of either label have
power-small mass in the pair sampling law, for every valid schedule with at most `Nmax` steps. -/
def claimP_eq9 : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ) (hu : 0 < u),
    PRegime b P (fun pp => ForBandsP b P u pp (fun pcs => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ →
      ℓ < ℓ0 → ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ K, Kok b u ν K → ∀ N ≤ Nmax, ∀ s : PSched (pcs ν K).H N, (pcs ν K).SchedOKP s →
          (pcs ν K).failMass s ℓ ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-- PR l.48 + INT §8 ¶1–3 for the pair: at a sample passing (9), deleting all blocks of both
labels but the retained block of label 1 at corner 0 bounds a `2^{K'}`-th power of the absolute
`y`-mean by the carry-array sum of uniform terminal cubes, up to a power. -/
def claimP_block_deletion : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ) (hu : 0 < u),
    PRegime b P (fun pp => ForBandsP b P u pp (fun pcs => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ →
      ℓ < ℓ0 → ∀ Nmax : ℕ, ∃ Kmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ Rf : ℕ → ℕ → ℝ[X], (∀ k1 k2, (Rf k1 k2).natDegree ≤ D) →
        ∀ N ≤ Nmax, ∀ s : PSched (pcs ν K).H N, (pcs ν K).SchedOKP s →
        ∀ k1 ∈ (pcs ν K).kbox, ∀ k2 ∈ (pcs ν K).kbox, ∀ x ∈ (pcs ν K).xret,
        ∀ M ∈ (pcs ν K).base.Mset, ∀ uu ∈ (pcs ν K).base.ubox,
        ∀ t ∈ (pcs ν K).tbox s, ∀ t' ∈ (pcs ν K).tbox s, (pcs ν K).pass9 s ℓ x M k1 k2 uu t t' →
          ∃ K', 1 ≤ K' ∧ K' ≤ Kmax ∧
            ((pcs ν K).tmean s γ (Rf k1 k2) x M k1 k2 uu t t') ^ (2 ^ K')
              ≤ C * ((pcs ν K).L ℓ : ℝ) ^ ((K' : ℝ) * ρ) *
                  ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
                    cubeCarry b hb γ ((pcs ν K).lexp ℓ) K' (fun ω => (κ ω : ℕ))
                + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- the pair sampling law restricted to `x ∈ [X, 2bX)` has mass `≤ 2`. -/
def claimP_law_mass : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ) (hu : 0 < u),
    PRegime b P (fun pp => ForBandsP b P u pp (fun pcs => ∀ Nmax : ℕ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ K, Kok b u ν K → ∀ N ≤ Nmax, ∀ s : PSched (pcs ν K).H N, (pcs ν K).SchedOKP s →
        (pcs ν K).lawMass s ≤ 2))



/-! ## Proved parts -/

theorem tv_bounds {b ν K : ℕ} (hb : 2 ≤ b) (hν : 1 ≤ ν) (hK1 : 1 ≤ K) (hK : K ≤ b ^ (ν + 1)) :
    0 ≤ tv b ν K ∧ tv b ν K ≤ 2 := by
  unfold tv
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hlb : 0 < Real.log b := Real.log_pos hb1
  rw [Real.logb, Real.log_pow]
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hlK0 : 0 ≤ Real.log K := Real.log_nonneg hKr
  have hlK : Real.log K ≤ ((ν : ℝ) + 1) * Real.log b := by
    have h1 : (K : ℝ) ≤ (b : ℝ) ^ (ν + 1) := by exact_mod_cast hK
    calc Real.log K ≤ Real.log ((b : ℝ) ^ (ν + 1)) := Real.log_le_log (by linarith) h1
      _ = _ := by rw [Real.log_pow]; push_cast; ring
  have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hν
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem Kok_one_le {b : ℕ} (hb : 2 ≤ b) {u : ℝ} (hu : 0 < u) {ν K : ℕ} (h : Kok b u ν K) :
    1 ≤ K := by
  have hX : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have h1 : (1 : ℝ) ≤ ((b : ℝ) ^ ν) ^ u := Real.one_le_rpow hX hu.le
  have : (1 : ℝ) ≤ K := h1.trans h.1
  exact_mod_cast this

namespace PCtx

theorem Z_nonneg (pc : PCtx) (w : ℝ) : 0 ≤ pc.Z w := by
  unfold PCtx.Z
  refine tsum_nonneg fun n => ?_
  split_ifs
  · exact mul_nonneg (Finset.prod_nonneg fun τ _ => ptentCoeff_nonneg _ _)
      (Finset.prod_nonneg fun τ _ => ptentCoeff_nonneg _ _)
  · exact le_rfl

theorem jw_nonneg (pc : PCtx) (x : ℤ) (M k1 k2 : ℕ) : 0 ≤ pc.jw x M k1 k2 := by
  unfold PCtx.jw
  refine div_nonneg (div_nonneg ?_ (pc.Z_nonneg 1)) (by positivity)
  unfold PCtx.Wext
  split_ifs
  · unfold PCtx.W
    refine Finset.prod_nonneg fun τ _ => ?_
    have : 0 ≤ 1 * pc.base.sig τ := by unfold Ctx.sig Ctx.Xr; positivity
    unfold ptent
    exact mul_nonneg (mul_nonneg (inv_nonneg.2 this) (le_max_left _ _))
      (mul_nonneg (inv_nonneg.2 this) (le_max_left _ _))
  · exact le_rfl

theorem lawW_nonneg (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (x : ℤ) (M k1 k2 : ℕ)
    (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) : 0 ≤ pc.lawW s x M k1 k2 u t t' := by
  unfold PCtx.lawW
  refine mul_nonneg (mul_nonneg (pc.jw_nonneg x M k1 k2) ?_) ?_
  · exact Finset.prod_nonneg fun _ _ => by positivity
  · exact Finset.prod_nonneg fun i _ =>
      mul_nonneg (Ctx.dlaw_nonneg _ _ _ _ _ _) (Ctx.dlaw_nonneg _ _ _ _ _ _)

theorem tmean_le_one (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (γ : ℝ) (Rp : ℝ[X]) (x : ℤ)
    (M k1 k2 : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) :
    pc.tmean s γ Rp x M k1 k2 u t t' ≤ 1 := by
  unfold PCtx.tmean
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have h : ‖∑ y ∈ Finset.range pc.base.Y, ∏ ω : Fin N → Bool,
      cpow ω (pc.Flow γ Rp k1 k2 (pc.zc s x M u t t' ω + (pc.base.Q : ℤ) * y))‖ ≤ pc.base.Y := by
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ y ∈ Finset.range pc.base.Y, ‖∏ ω : Fin N → Bool,
        cpow ω (pc.Flow γ Rp k1 k2 (pc.zc s x M u t t' ω + (pc.base.Q : ℤ) * y))‖ = 1 :=
      fun y _ => by
        rw [norm_prod]
        exact Finset.prod_eq_one fun ω _ => by
          rw [GCSAux.norm_cpow]; unfold PCtx.Flow; exact H4.norm_e _
    rw [Finset.sum_congr rfl h1]
    simp
  rcases Nat.eq_zero_or_pos pc.base.Y with h0 | hpos
  · simp [h0]
  · calc ((pc.base.Y : ℝ))⁻¹ * _ ≤ ((pc.base.Y : ℝ))⁻¹ * pc.base.Y :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)

end PCtx

/-- `L = b^{⌊ℓ log_b Y⌋}` is at least a fixed power of `X`, uniformly in admissible `K`
(the band count is bounded since bands have length `≥ Δν/4` and cover `[2A, ⌈d(1+t)ν⌉ + C_P)`,
`t ≤ 2`). PROVED. -/
theorem claim_L_growth_P (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (u : ℝ)
    (hu : 0 < u) :
    PRegime b P (fun pp => ForBandsP b P u pp (fun pcs => ∀ ℓ : ℝ, 0 < ℓ → ∃ θ : ℝ, 0 < θ ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ((b : ℝ) ^ ν) ^ θ ≤ ((pcs ν K).L ℓ : ℝ))) := by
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


/-- INT §7–§8 for the pair: the pair terminal quantity is power-small for every valid schedule
with at most `Nmax` steps, uniformly in admissible `K`. PROVED from `claimP_eq9`,
`claimP_block_deletion`, `claimP_law_mass`, `claim_L_growth_P` and the INT terminal cube
(`H4.Int.terminal_uniform`, from `H4.gcs` + `H4.carry_automaton`). -/
theorem claim_low_word_P (h9c : claimP_eq9) (hbdc : claimP_block_deletion)
    (hlmc : claimP_law_mass) (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ)
    (hu : 0 < u) :
    PRegime b P (fun pp => ForBandsP b P u pp (fun pcs => ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ,
      0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ Rf : ℕ → ℕ → ℝ[X], (∀ k1 k2, (Rf k1 k2).natDegree ≤ D) →
        ∀ N ≤ Nmax, ∀ s : PSched (pcs ν K).H N, (pcs ν K).SchedOKP s →
          (pcs ν K).term s γ Rf ≤ C * ((b : ℝ) ^ ν) ^ (-c))) := by
  refine pregime_mono (pregime_and (h9c b hb P hd hlead γ hγ D u hu)
    (pregime_and (hbdc b hb P hd hlead γ hγ D u hu)
      (pregime_and (hlmc b hb P hd hlead γ hγ D u hu) (claim_L_growth_P b hb P hd u hu)))) ?_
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
  have hpass : ∀ k1 ∈ pc.kbox, ∀ k2 ∈ pc.kbox, ∀ x ∈ pc.xret, ∀ M ∈ pc.base.Mset,
      ∀ uu ∈ pc.base.ubox, ∀ t ∈ pc.tbox s, ∀ t' ∈ pc.tbox s, pc.pass9 s ℓ x M k1 k2 uu t t' →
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
  have hterm : pc.term s γ Rf ≤ pc.failMass s ℓ + ε' * pc.lawMass s := by
    have hle : pc.term s γ Rf ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret,
        ∑ M ∈ pc.base.Mset, ∑ uu ∈ pc.base.ubox, ∑ t ∈ pc.tbox s, ∑ t' ∈ pc.tbox s,
          ((if pc.pass9 s ℓ x M k1 k2 uu t t' then 0 else pc.lawW s x M k1 k2 uu t t')
            + ε' * pc.lawW s x M k1 k2 uu t t') := by
      unfold PCtx.term
      gcongr with k1 hk1 k2 hk2 x hx M hM uu hu' t ht t' ht'
      have hw := pc.lawW_nonneg s x M k1 k2 uu t t'
      have h1 := pc.tmean_le_one s γ (Rf k1 k2) x M k1 k2 uu t t'
      split_ifs with hp
      · have := hpass k1 hk1 k2 hk2 x hx M hM uu hu' t ht t' ht' hp
        nlinarith
      · nlinarith
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hle
    unfold PCtx.failMass PCtx.lawMass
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

/-- claim 2 PROVED: `C_P` for the pair upper edge. -/
theorem claimP_CP_exists_holds : claimP_CP_exists := by
  intro b hb P
  set d := P.natDegree with hd
  set S : ℤ := ∑ i ∈ Finset.range (d + 1), |P.coeff i| with hSdef
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  set B0 : ℤ := 16 * (b : ℤ) ^ 2 with hB0
  refine ⟨(S * B0 ^ d).toNat, ?_⟩
  intro ν s hs n hn0 hn
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < b := by linarith
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  set T : ℝ := 16 * (b : ℝ) ^ 2 * X ^ (1 + s) with hT
  have hXs : 1 ≤ X ^ (1 + s) := Real.one_le_rpow hX1 (by linarith)
  have hT1 : 1 ≤ T := by
    have : (1 : ℝ) ≤ 16 * (b : ℝ) ^ 2 := by nlinarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ 16 * (b : ℝ) ^ 2 * X ^ (1 + s) := mul_le_mul this hXs (by norm_num) (by positivity)
  have hnr : (0 : ℝ) ≤ n := by exact_mod_cast hn0
  have hpoly : |((P.eval n : ℤ) : ℝ)| ≤ (S : ℝ) * T ^ d := by
    rw [Polynomial.eval_eq_sum_range]
    push_cast
    calc |∑ i ∈ Finset.range (d + 1), (P.coeff i : ℝ) * (n : ℝ) ^ i|
        ≤ ∑ i ∈ Finset.range (d + 1), |(P.coeff i : ℝ)| * T ^ d := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
          rw [abs_mul, abs_pow, abs_of_nonneg hnr]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          calc (n : ℝ) ^ i ≤ T ^ i := pow_le_pow_left₀ hnr hn i
            _ ≤ T ^ d := pow_le_pow_right₀ hT1 (by simp only [Finset.mem_range] at hi; omega)
      _ = (S : ℝ) * T ^ d := by rw [← Finset.sum_mul, hSdef]; push_cast; rfl
  have hTd : T ^ d ≤ (16 * (b : ℝ) ^ 2) ^ d * (b : ℝ) ^ (topP d ν s 0) := by
    rw [hT, mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [hX, ← Real.rpow_natCast ((b : ℝ)) ν, ← Real.rpow_mul hb0.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hb0.le, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hb1.le
    unfold topP
    have := Nat.le_ceil ((d : ℝ) * (1 + s) * ν)
    push_cast
    nlinarith
  have hCP : (S : ℝ) * (16 * (b : ℝ) ^ 2) ^ d < (b : ℝ) ^ ((S * B0 ^ d).toNat) := by
    have h1 : ((S * B0 ^ d : ℤ) : ℝ) = (((S * B0 ^ d).toNat : ℕ) : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg (by positivity)).symm
    have h2 : (((S * B0 ^ d).toNat : ℕ) : ℝ) < (2 : ℝ) ^ ((S * B0 ^ d).toNat) := by
      exact_mod_cast Nat.lt_two_pow_self
    have h3 : (2 : ℝ) ^ ((S * B0 ^ d).toNat) ≤ (b : ℝ) ^ ((S * B0 ^ d).toNat) :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hb) _
    have h4 : (S : ℝ) * (16 * (b : ℝ) ^ 2) ^ d = ((S * B0 ^ d : ℤ) : ℝ) := by
      rw [hB0]; push_cast; ring
    rw [h4, h1]; exact h2.trans_le h3
  have hfin : |((P.eval n : ℤ) : ℝ)| < (b : ℝ) ^ (topP d ν s (S * B0 ^ d).toNat) := by
    have htop : topP d ν s (S * B0 ^ d).toNat = topP d ν s 0 + (S * B0 ^ d).toNat := by
      unfold topP; ring
    rw [htop, pow_add]
    have hp : (0 : ℝ) < (b : ℝ) ^ (topP d ν s 0) := by positivity
    calc |((P.eval n : ℤ) : ℝ)| ≤ (S : ℝ) * T ^ d := hpoly
      _ ≤ (S : ℝ) * ((16 * (b : ℝ) ^ 2) ^ d * (b : ℝ) ^ (topP d ν s 0)) :=
          mul_le_mul_of_nonneg_left hTd (by exact_mod_cast hS)
      _ = ((S : ℝ) * (16 * (b : ℝ) ^ 2) ^ d) * (b : ℝ) ^ (topP d ν s 0) := by ring
      _ < (b : ℝ) ^ ((S * B0 ^ d).toNat) * (b : ℝ) ^ (topP d ν s 0) :=
          mul_lt_mul_of_pos_right hCP hp
      _ = _ := by ring
  have : ((|P.eval n| : ℤ) : ℝ) < (((b : ℤ) ^ topP d ν s (S * B0 ^ d).toNat : ℤ) : ℝ) := by
    push_cast; exact hfin
  exact_mod_cast this

/-! ## Assembly -/

/-- the pair estimate at radix scales `X = b^ν`, windows `[X, 2bX)`, `X^u ≤ K ≤ bX`, one `D`. -/
def PairCoreD (b : ℕ) (P : ℤ[X]) (γ : ℝ) (u : ℝ) (D : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
    ∀ a a' : ℕ → ℕ → ℕ, (∀ k1 k2, b ^ ν ≤ a k1 k2 ∧ a' k1 k2 ≤ 2 * b ^ (ν + 1)) →
    ∀ Rf : ℕ → ℕ → ℝ[X], (∀ k1 k2, (Rf k1 k2).natDegree ≤ D) →
      ∑ k1 ∈ Ico K (2 * K), ∑ k2 ∈ Ico K (2 * K),
        ‖∑ x ∈ Ico (a k1 k2) (a' k1 k2),
          Spec.e (γ * (Spec.sb b (P.eval ((k1 * x : ℕ) : ℤ)) : ℝ)
            - γ * (Spec.sb b (P.eval ((k2 * x : ℕ) : ℤ)) : ℝ) + (Rf k1 k2).eval (x : ℝ))‖
        ≤ C * (K : ℝ) ^ 2 * ((b : ℝ) ^ ν) ^ (1 - c)

/-- radix-scale pair estimate from the claims (PROVED modulo the named claims). -/
theorem pair_core_from_claims (hsep : claimP_separation_exists)
    (hbandsc : claimP_bands_exist) (hsamp : claimP_sampling) (hhigh : claimP_high_bands_deleted)
    (h9c : claimP_eq9) (hbdc : claimP_block_deletion) (hlmc : claimP_law_mass)
    (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (u : ℝ) (hu : 0 < u) (D : ℕ) :
    PairCoreD b P γ u D := by
  obtain ⟨m, E, hE⟩ := claim_haight_exists P.natDegree (by omega)
  obtain ⟨a0, c0, hc0, l', hs⟩ := hsep P.natDegree hd m E hE
  obtain ⟨CP, hCP⟩ := claimP_CP_exists_holds b hb P
  have hreg := pregime_and (hsamp b hb P hd hlead γ hγ D u hu)
    (pregime_and (hhigh b hb P hd hlead γ hγ D u hu)
      (claim_low_word_P h9c hbdc hlmc b hb P hd hlead γ hγ D u hu))
  obtain ⟨pp, ⟨hS, hH, hL⟩, hE', ha', -, hk, -, -⟩ :=
    pregime_pick hreg m E hE a0 c0 l' hs hc0 CP hCP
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
  set Mo : ℝ := (b : ℝ) * (⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ : PCtx).model γ Rf a a' with hMo
  have h2' : ((⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ : PCtx).model γ Rf a a') ^ p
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
      (⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ : PCtx).model γ Rf a a'
      = 4 * (b : ℝ) ^ ν * Mo := by rw [hMo]; ring
  rw [hrw] at h1
  calc _ ≤ _ := h1
    _ ≤ (K : ℝ) ^ 2 * ((4 * K1 ^ ((p : ℝ)⁻¹) + C1) *
          ((b : ℝ) ^ ν) ^ (1 - min c1 (min c2 c3 / p))) := mul_le_mul_of_nonneg_left hfb hK2
    _ = _ := by ring

/-- radix shells: the radix-scale estimate for every `D` gives `PairEst` (PROVED). -/
theorem pairEst_of_core (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (γ : ℝ) (u : ℝ) (hu : 0 < u)
    (h : ∀ D, PairCoreD b P γ u D) : H4.PairEst b P γ u := by
  intro D
  obtain ⟨c, hc, C, ν0, H⟩ := h D
  refine ⟨min c (1 / 2), lt_min hc (by norm_num), max C 0, b ^ ν0, ?_⟩
  intro X hX K hKl hKu a a' haa R hR
  have hb1 : 1 < b := by omega
  have hX0 : X ≠ 0 := by have := Nat.one_le_pow ν0 b (by omega); omega
  have hlo : b ^ Nat.log b X ≤ X := Nat.pow_log_le_self b hX0
  have hhi : X < b ^ (Nat.log b X + 1) := Nat.lt_pow_succ_log_self hb1 X
  have hν : ν0 ≤ Nat.log b X := Nat.le_log_of_pow_le hb1 hX
  set ν := Nat.log b X with hνdef
  have hXr : ((b : ℝ) ^ ν) ≤ (X : ℝ) := by exact_mod_cast hlo
  have hXb1 : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ (by exact_mod_cast hb1.le)
  have hK : Kok b u ν K :=
    ⟨le_trans (Real.rpow_le_rpow (by positivity) hXr hu.le) hKl, by omega⟩
  have haa' : ∀ k1 k2, b ^ ν ≤ a k1 k2 ∧ a' k1 k2 ≤ 2 * b ^ (ν + 1) := fun k1 k2 =>
    ⟨le_trans hlo (haa k1 k2).1, by have := (haa k1 k2).2; omega⟩
  have h1 := H ν hν K hK a a' haa' R hR
  refine h1.trans ?_
  have hm1 : min c (1 / 2) ≤ c := min_le_left _ _
  have hm2 : min c (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hK2 : (0 : ℝ) ≤ (K : ℝ) ^ 2 := by positivity
  calc C * (K : ℝ) ^ 2 * ((b : ℝ) ^ ν) ^ (1 - c)
      ≤ max C 0 * (K : ℝ) ^ 2 * ((b : ℝ) ^ ν) ^ (1 - c) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hK2)
          (by positivity)
    _ ≤ max C 0 * (K : ℝ) ^ 2 * ((b : ℝ) ^ ν) ^ (1 - min c (1 / 2)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hXb1 (by linarith))
          (by positivity)
    _ ≤ max C 0 * (K : ℝ) ^ 2 * (X : ℝ) ^ (1 - min c (1 / 2)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hXr (by linarith))
          (by positivity)

/-- **`H4.PairEst` for `d ≥ 3` from the named claims** (the claims are hypotheses). -/
theorem pair_from_claims (hsep : claimP_separation_exists)
    (hbandsc : claimP_bands_exist) (hsamp : claimP_sampling) (hhigh : claimP_high_bands_deleted)
    (h9c : claimP_eq9) (hbdc : claimP_block_deletion) (hlmc : claimP_law_mass)
    (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (u : ℝ) (hu : 0 < u) :
    H4.PairEst b P γ u :=
  pairEst_of_core b hb P γ u hu fun D =>
    pair_core_from_claims hsep hbandsc hsamp hhigh h9c hbdc hlmc b hb P hd hlead γ hγ u hu D

#print axioms pair_from_claims

end

end H4.IntP
