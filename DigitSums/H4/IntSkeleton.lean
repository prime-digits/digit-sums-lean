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

/-!
# INT proof architecture (Q8010, node IntSkeleton)

Source: INT = `series/H4/frozen/difference-basis.FROZEN-1a58d1cf.md` (163 lines).
Target: `H4.Spec.integers` (INT §1 eq. (1)).

Layout.
* §2 data: `Prm` (the fixed choices `m, E, a0, k, C_P, η₁, χ`), band data `Bands`
  (`p_h, a_h`, actual band edges), `BandsOK` (the properties INT §2 ¶3 asserts for the
  rounded/merged bands), `HaightOK`, `SepOK` (two-stage separation, INT §2 last ¶).
* §4: slots (2), active slots, `W`, `W⁺`, `Z`, `Z⁺`, the joint law of `(x, M)`.
* §6: the sampling model `model` (absolute inner rectangular means), schedules of
  differencing steps (`Sched`), draw laws (8), terminal corners, `term`.
* §7: tests (9).  §8: the terminal cube average.
* `Regime`: the INT order of choices (Haight data, separated `a0`; then `k` large; then
  `η₁` small; then `χ` small).  Claims are stated inside `Regime`; `regime_and` combines them.

Final: `integers_from_claims` derives exactly the conclusion of `H4.Spec.integers` from
`claim_haight_exists` (proved), `claim_separation_exists`, `claim_CP_exists` (proved),
`claim_bands_exist`, `claim_sampling`, `claim_high_bands_deleted`, `claim_low_word` (proved
from `claim_eq9`, `claim_block_deletion`, `claim_terminal_cube` (proved), `claim_law_mass`,
`claim_L_growth` (proved)).  The finer claims `claim_eq4`, `claim_eq5`, `claim_mass`, `claim_stability`,
`claim_eq6`, `claim_guard`, `claim_cauchy_step` are the inputs INT uses to prove
`claim_sampling` and `claim_high_bands_deleted`; their docstrings say which.

Status: PROVED here: `claim_haight_exists` (from `H4.haight_nat`), `claim_CP_exists`,
`claim_terminal_cube` (from `H4.gcs` and `H4.carry_automaton`), `claim_L_growth` (band count
bounded by `BandsOK`), `claim_low_word` (from its sub-claims), `regime_and`, `regime_mono`, `regime_pick`, `final_bound`, `terminal_uniform`,
`integers_from_claims` (sorry-free modulo the named claims; `#print axioms` shows only
`sorryAx` from them besides the standard axioms).
SORRY (named claims): `claim_separation_exists`, `claim_bands_exist`, `claim_eq4`, `claim_eq5`,
`claim_mass`, `claim_stability`, `claim_eq6`, `claim_guard`, `claim_cauchy_step`,
`claim_sampling`, `claim_high_bands_deleted`, `claim_eq9`, `claim_block_deletion`,
`claim_law_mass`.

Reading choices (recorded, not gaps):
* bands are taken as data satisfying `BandsOK` (the properties INT §2 ¶3 asserts) and their
  existence is `claim_bands_exist`; the claims hold for every such band family.
* the differencing schedule is any `Sched` satisfying `SchedOK`; INT's schedule (every word ×
  every formal corner of strictly earlier bands, increasing band order) is one of them.
  `claim_high_bands_deleted` asserts existence, `claim_low_word` treats every valid schedule.
* conjugation pattern of copies: `cpow ω` (conjugate iff `|ω|` odd); the Cauchy steps of INT
  produce the pattern "conjugate iff `N - |ω|` odd", which differs by a global conjugation, so
  the absolute `y`-mean `tmean` is the same.
* `term` restricts `x` to `[X, 2X)` (the retained `x` of §6 ¶2 lie in `I ⊆ [X, 2X)`); dropping
  the indicator of `I°` only increases `term`.

GAP notes (none blocking; numerical checks by python3 -I, 16 Dec 2026):
-- GAP (INT l.23 vs l.57): `C_P` is fixed by `|P| < b^{dν+C_P}` on `[0,3X]`, but `x` is uniform
   on `[0,4X)` and shifts are `O(X^{.9+Δ/10})`; harmless since `C_P` is free: `CPOK` uses `[0,4X]`.
-- GAP (INT l.109 vs l.120): words have widths "between `w_h` and `2w_h`, absorbing a remainder
   into the last word", so the last word can have width up to `< 3w_h`; the cancellation needs
   only `p - l < 4w_h` (then `b^{p-4w_h} ≤ b^{l} X^{-χη_h}`), so `claim_cauchy_step` allows
   widths in `[w_h, 3w_h]` and `c4 < χη_h`.
-- GAP (INT l.71): "`c1` independent of sufficiently large `k`" is used only to fix `c1` before
   `k`; in `Regime` every later constant (`η₁`, `χ`) is chosen after `k`, so `claim_eq4/5` are
   stated with `c1` chosen after `k` (weaker, sufficient for the assembly).
-- check (INT l.77): exponent of the added coefficient of `M²x^{d-3}`: `[2λ-.5, 6λ+.01-.5]`
   = `[-.4995, -.4885]` (d=4), `[-.4998, -.4893]` (d=8) ⊂ `[-.51,-.46]`; d=3: `[-.0493,-.0380]`
   ⊂ `[-.051,-.036]`; weight terms on that monomial have `D/ν ≥ .9 - 6λ ≥ .898`; the inverse
   threshold `-(d-3)-2μ` is `-.1` (d=3), `≤ -1.0005` (d≥4). Consistent with INT.
-/

open Finset Polynomial
open scoped Classical

namespace H4.Int

noncomputable section

/-! ## §2 parameters -/

/-- The fixed choices of INT, in the order they are made (§2, §6). -/
structure Prm where
  m : ℕ
  E : Finset ℕ
  a0 : ℝ
  k : ℕ
  CP : ℕ
  η1 : ℝ
  χ : ℝ

/-- band data at one scale `ν` (indices `0 ≤ h < H`): actual band `[bot h, top h)`,
assigned (rounded) endpoint `p h`, valuation `a h`. -/
structure Bands where
  H : ℕ
  bot : ℕ → ℕ
  top : ℕ → ℕ
  p : ℕ → ℕ
  a : ℕ → ℕ

/-- `λ = 1/(1000 d)`. -/
def lam (d : ℕ) : ℝ := 1 / (1000 * (d : ℝ))
/-- `μ = λ`, except `μ = .05` for `d = 3`. -/
def mu (d : ℕ) : ℝ := if d = 3 then 0.05 else lam d
/-- `A = ⌊.9ν⌋`. -/
def Aex (ν : ℕ) : ℕ := ⌊(0.9 : ℝ) * ν⌋₊
/-- `B = ⌊.5ν⌋`, except `⌊.05ν⌋` for `d = 3`. -/
def Bex (d ν : ℕ) : ℕ := if d = 3 then ⌊(0.05 : ℝ) * ν⌋₊ else ⌊(0.5 : ℝ) * ν⌋₊
/-- `Δ = 2λ m^{-k}`. -/
def Dl (d : ℕ) (pr : Prm) : ℝ := 2 * lam d / (pr.m : ℝ) ^ pr.k
/-- bound for the integer `l` in `p = 2λ(l + e - e')` (grid endpoints lie in `(0, d + 1]`). -/
def lmax (d : ℕ) : ℤ := ⌈((d : ℝ) + 1) / (2 * lam d)⌉ + 1

/-- conclusion of `H4.haight_nat` (INT §2 ¶1). -/
def HaightOK (d m : ℕ) (E : Finset ℕ) : Prop :=
  1 ≤ m ∧ (∀ x ∈ E, x < m) ∧ 0 ∈ E ∧
    (∀ t : ℤ, ∃ x ∈ E, ∃ y ∈ E, (x : ℤ) - y ≡ t [ZMOD m]) ∧
    10 * d * ((nfold E d).image (· % m)).card < m

/-- INT §2 last ¶: every normalized slot value `2λl - r a0 - .9 j - λ m^{-k}σ`,
`σ ∈ r E_k`, stays at distance `≥ c0` from `0` and from `d - r - j + rμ`, for every `k ≥ l'`. -/
def SepOK (d m : ℕ) (E : Finset ℕ) (a0 c0 : ℝ) (l' : ℕ) : Prop :=
  ∀ k, l' ≤ k → ∀ r j : ℕ, 2 ≤ r → r + j ≤ d → ∀ l : ℤ, 0 ≤ l → l ≤ lmax d →
    ∀ σ ∈ nfold (digitSet m E k) r,
      c0 ≤ |2 * lam d * l - r * a0 - 0.9 * j - lam d * σ / (m : ℝ) ^ k| ∧
      c0 ≤ |2 * lam d * l - r * a0 - 0.9 * j - lam d * σ / (m : ℝ) ^ k
              - ((d : ℝ) - r - j + r * mu d)|

/-- `b^{dν + C_P}` bounds `|P|` on `[0, 4X]` for every `ν`. (INT says `[0,3X]`; `x` ranges over
`[0,4X)` and shifts are `o(X)`, so we ask for `[0,4X]`; `C_P` is free.) -/
def CPOK (b : ℕ) (P : ℤ[X]) (CP : ℕ) : Prop :=
  ∀ ν : ℕ, ∀ n : ℤ, 0 ≤ n → n ≤ 4 * (b : ℤ) ^ ν → |P.eval n| < (b : ℤ) ^ (P.natDegree * ν + CP)

/-- the properties INT §2 ¶3 asserts for the rounded, clipped and merged bands at scale `ν`:
contiguous bands from `2A` to `dν + C_P`, lengths in `[Δν/4, 3Δν]`, `top ≤ p ≤ bot + 4Δν`,
and `p_h = ⌈2λ(l + e - e')ν⌉`, `a_h = ⌊(a0 + λe)ν⌋` with `e, e' ∈ m^{-k}E_k`, `0 ≤ l ≤ lmax`. -/
def BandsOK (P : ℤ[X]) (pr : Prm) (ν : ℕ) (bd : Bands) : Prop :=
  1 ≤ bd.H ∧ bd.bot 0 = 2 * Aex ν ∧ bd.top (bd.H - 1) = P.natDegree * ν + pr.CP ∧
  (∀ h, h + 1 < bd.H → bd.top h = bd.bot (h + 1)) ∧
  ∀ h < bd.H,
    Dl P.natDegree pr * ν / 4 ≤ (bd.top h : ℝ) - bd.bot h ∧
    (bd.top h : ℝ) - bd.bot h ≤ 3 * Dl P.natDegree pr * ν ∧
    bd.top h ≤ bd.p h ∧ (bd.p h : ℝ) ≤ bd.bot h + 4 * Dl P.natDegree pr * ν ∧
    ∃ l : ℤ, 0 ≤ l ∧ l ≤ lmax P.natDegree ∧
      ∃ e ∈ digitSet pr.m pr.E pr.k, ∃ e' ∈ digitSet pr.m pr.E pr.k,
        bd.p h = ⌈2 * lam P.natDegree * (l + ((e : ℝ) - e') / (pr.m : ℝ) ^ pr.k) * ν⌉₊ ∧
        bd.a h = ⌊(pr.a0 + lam P.natDegree * e / (pr.m : ℝ) ^ pr.k) * ν⌋₊

/-! ## The context of one scale -/

/-- everything fixed at one scale: base, polynomial, choices, `ν`, bands. -/
structure Ctx where
  b : ℕ
  P : ℤ[X]
  pr : Prm
  ν : ℕ
  bd : Bands

namespace Ctx

variable (ct : Ctx)

def d : ℕ := ct.P.natDegree
/-- `X = b^ν` as a natural number and as a real. -/
def Xn : ℕ := ct.b ^ ct.ν
def Xr : ℝ := (ct.b : ℝ) ^ ct.ν
def A : ℕ := Aex ct.ν
def Q : ℕ := ct.b ^ ct.A
def B : ℕ := Bex ct.d ct.ν
def Δ : ℝ := Dl ct.d ct.pr
def H : ℕ := ct.bd.H

/-- `M` uniform on the integers of `[X^μ, 2X^μ]` (INT §4). -/
def Mset : Finset ℕ := Finset.Icc ⌈ct.Xr ^ mu ct.d⌉₊ ⌊2 * ct.Xr ^ mu ct.d⌋₊

/-- `q_h = b^{a_h} M`. -/
def q (h M : ℕ) : ℤ := (ct.b : ℤ) ^ (ct.bd.a h) * M

/-! ### §4: slots, weight, `Z` -/

/-- all triples `(r, j, D)` of eq. (2): `D = p_h - 2a_h - a_{i_1} - ⋯ - a_{i_{r-2}} - jA`,
`r ≥ 2`, `r + j ≤ d`, bands repeated freely. -/
def slots : Finset (ℕ × ℕ × ℤ) :=
  ((Finset.range (ct.d + 1)) ×ˢ (Finset.range (ct.d + 1))).biUnion fun rj =>
    if 2 ≤ rj.1 ∧ rj.1 + rj.2 ≤ ct.d then
      (Finset.range ct.H).biUnion fun h =>
        (Fintype.piFinset fun _ : Fin (rj.1 - 2) => Finset.range ct.H).image fun is =>
          (rj.1, rj.2, (ct.bd.p h : ℤ) - 2 * (ct.bd.a h : ℤ) - ∑ i, (ct.bd.a (is i) : ℤ)
            - (rj.2 : ℤ) * ct.A)
    else ∅

/-- active triples: `0 < D < (s + rμ)ν`, `s = d - r - j` (INT §4 ¶1). -/
def active : Finset (ℕ × ℕ × ℤ) :=
  ct.slots.filter fun τ =>
    0 < τ.2.2 ∧ (τ.2.2 : ℝ) < ((ct.d : ℝ) - τ.1 - τ.2.1 + τ.1 * mu ct.d) * ct.ν

/-- `φ_{rjD}(x, M) = M^r P_{r+j}(x) / b^D`, `P_i = P^{(i)}/i!`. -/
def phi (τ : ℕ × ℕ × ℤ) (x : ℤ) (M : ℕ) : ℝ :=
  (M : ℝ) ^ τ.1 * (((hasseDeriv (τ.1 + τ.2.1) ct.P).eval x : ℤ) : ℝ) / (ct.b : ℝ) ^ τ.2.2

/-- `σ_{rj} = X^{-10(r+j)Δ}`. -/
def sig (τ : ℕ × ℕ × ℤ) : ℝ := ct.Xr ^ (-(10 * ((τ.1 : ℝ) + τ.2.1) * ct.Δ))

/-- `W` (`w = 1`) and `W⁺` (`w = 4`, all widths multiplied by four), INT §4. -/
def W (w : ℝ) (x : ℤ) (M : ℕ) : ℝ := ∏ τ ∈ ct.active, ptent (w * ct.sig τ) (ct.phi τ x M)

/-- `W` extended by zero outside `0 ≤ x < 4X` (INT §4 ¶1, "extending weights by zero"). -/
def Wext (w : ℝ) (x : ℤ) (M : ℕ) : ℝ := if 0 ≤ x ∧ x < 4 * (ct.Xn : ℤ) then ct.W w x M else 0

/-- the zero-mode condition: `∑_D n_{rjD} b^{-D} = 0` for every pair `(r, j)`. -/
def zeroMode (n : ct.active → ℤ) : Prop :=
  ∀ r j : ℕ, (∑ τ : ct.active, if τ.1.1 = r ∧ τ.1.2.1 = j then
      (n τ : ℝ) * (ct.b : ℝ) ^ (-τ.1.2.2) else 0) = 0

/-- `Z` (`w = 1`) and `Z⁺` (`w = 4`): the total Fourier coefficient over zero modes. -/
def Z (w : ℝ) : ℝ :=
  ∑' n : ct.active → ℤ, if ct.zeroMode n then ∏ τ : ct.active, ptentCoeff (w * ct.sig τ.1) (n τ) else 0

/-- normalized weight of `(x, M)` in the joint law (density `W/Z` against uniform `x ∈ [0,4X)`,
uniform `M`). -/
def jw (x : ℤ) (M : ℕ) : ℝ := ct.Wext 1 x M / ct.Z 1 / (4 * (ct.Xn : ℝ) * ct.Mset.card)

/-! ### §6 sampling model -/

/-- `η_h = χ^{2h} η₁` (0-based), `R_h = X^{η_h}`, `G_h = X^{η_h/2}`, `w_h = χ η_h ν`,
`Y = R_H`, `J = ⌊√Y⌋`. -/
def η (h : ℕ) : ℝ := ct.pr.χ ^ (2 * h) * ct.pr.η1
def R (h : ℕ) : ℕ := ⌊ct.Xr ^ ct.η h⌋₊
def G (h : ℕ) : ℕ := ⌊ct.Xr ^ (ct.η h / 2)⌋₊
def wd (h : ℕ) : ℝ := ct.pr.χ * ct.η h * ct.ν
def Y : ℕ := ct.R ct.H
def J : ℕ := Nat.sqrt ct.Y

/-- the summand of (1): `F(n) = e(γ s_b(P(n)) + R(n))`. -/
def F (γ : ℝ) (Rp : ℝ[X]) (n : ℤ) : ℂ :=
  Spec.e (γ * (Spec.sb ct.b (ct.P.eval n) : ℝ) + Rp.eval (n : ℝ))

/-- low part: only the digits below `2A` of `P(n)`, and the polynomial `R`. -/
def Flow (γ : ℝ) (Rp : ℝ[X]) (n : ℤ) : ℂ :=
  Spec.e (γ * (Spec.sb ct.b (ct.P.eval n % (ct.b : ℤ) ^ (2 * ct.A)) : ℝ) + Rp.eval (n : ℝ))

/-- the uniform box of the coordinates `0 ≤ u_h < R_h`. -/
def ubox : Finset (Fin ct.H → ℕ) := Fintype.piFinset fun h => Finset.range (ct.R h)

/-- `n = x + ∑_h q_h u_h + Q y`. -/
def pos (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (y : ℕ) : ℤ :=
  x + (∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) + (ct.Q : ℤ) * y

/-- the sampling model of INT §6 ¶2 with absolute inner rectangular means, `x` retained at
distance `≥ X^{.95}` inside `I = [a, a')`. -/
def model (γ : ℝ) (Rp : ℝ[X]) (a a' : ℕ) : ℝ :=
  ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
    ct.jw x M * (if (a : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ x ∧ (x : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ a' then 1 else 0) *
      ‖((∏ h : Fin ct.H, (ct.R h : ℂ)) * ct.Y)⁻¹ *
        ∑ u ∈ ct.ubox, ∑ y ∈ Finset.range ct.Y, ct.F γ Rp (ct.pos x M u y)‖

end Ctx

/-! ### Schedules of differencing steps (INT §6 ¶4) -/

/-- `N` differencing steps: step `i` belongs to band `band i`, deletes the word `[lo i, hi i)`
and is taken at the formal corner `corner i` (a set of earlier steps). -/
structure Sched (H N : ℕ) where
  band : Fin N → Fin H
  lo : Fin N → ℕ
  hi : Fin N → ℕ
  corner : Fin N → Fin N → Bool

namespace Ctx

variable (ct : Ctx)

/-- minimal validity: the word lies in its band and has width `≥ w_h`; corners use only steps
of strictly earlier bands.  (INT's schedule — every word × every corner of earlier bands, in
increasing band order — satisfies it.) -/
def SchedOK {N : ℕ} (s : Sched ct.H N) : Prop :=
  ∀ i, ct.bd.bot (s.band i) ≤ s.lo i ∧ s.lo i < s.hi i ∧ s.hi i ≤ ct.bd.top (s.band i) ∧
    ct.wd (s.band i) ≤ (s.hi i : ℝ) - s.lo i ∧
    ∀ j, s.corner i j = true → s.band j < s.band i

/-- position of the formal corner of step `i` (earlier bands only; current and later
coordinates set to zero). -/
def cornerPos {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ)
    (i : Fin N) : ℤ :=
  x + (∑ h : Fin ct.H, (if h < s.band i then ct.q h M * (u h : ℤ) else 0))
    + ∑ j, (if s.corner i j then ct.q (s.band j) M * ((t j : ℤ) - t' j) else 0)

/-- monomials `u^α y^{αy}` in the later coordinates (`h > band`, and `y`), degree `≤ d - 1`. -/
def monos (hb : Fin ct.H) : Finset ((Fin ct.H → ℕ) × ℕ) :=
  ((Fintype.piFinset fun h : Fin ct.H => if hb < h then Finset.range ct.d else {0}) ×ˢ
      Finset.range ct.d).filter fun α => (∑ h : Fin ct.H, α.1 h) + α.2 ≤ ct.d - 1

/-- the coefficient `f_α` of `u^α y^{αy}` in `q_h P'(z)/b^p`, `z = c + ∑_{i>h} q_i u_i + Q y`. -/
def fco (hb : Fin ct.H) (M : ℕ) (p : ℕ) (c : ℤ) (α : (Fin ct.H → ℕ) × ℕ) : ℝ :=
  let n := (∑ h : Fin ct.H, α.1 h) + α.2
  (ct.q hb M : ℝ) * (((hasseDeriv n (derivative ct.P)).eval c : ℤ) : ℝ) *
    ((n.factorial : ℝ) / ((∏ h : Fin ct.H, ((α.1 h).factorial : ℝ)) * (α.2.factorial : ℝ))) *
    (∏ h : Fin ct.H, (ct.q h M : ℝ) ^ (α.1 h)) * (ct.Q : ℝ) ^ α.2 / (ct.b : ℝ) ^ p

/-- `δ_α = b^{-4w_h} ∏_{i>h} R_i^{-α_i} Y^{-αy}` (eq. (8)). -/
def dco (hb : Fin ct.H) (α : (Fin ct.H → ℕ) × ℕ) : ℝ :=
  (ct.b : ℝ) ^ (-(4 * ct.wd hb)) * (∏ h : Fin ct.H, ((ct.R h : ℝ) ^ (α.1 h))⁻¹) * ((ct.Y : ℝ) ^ α.2)⁻¹

/-- unnormalized draw weight (8) of `t` for a step of band `hb`, word top `p`, corner `c`. -/
def dwt (hb : Fin ct.H) (M p : ℕ) (c : ℤ) (t : ℕ) : ℝ :=
  ∏ α ∈ ct.monos hb, max 0 (1 - dist1 (ct.fco hb M p c α * t) / ct.dco hb α)

/-- the draw law (8) on `0 ≤ t < G_h`. -/
def dlaw (hb : Fin ct.H) (M p : ℕ) (c : ℤ) (t : ℕ) : ℝ :=
  ct.dwt hb M p c t / ∑ t'' ∈ Finset.range (ct.G hb), ct.dwt hb M p c t''

/-- weight of a full sample `(x, M, u, t, t')` in the actual sampling law (INT §6): `(x, M)` from
`W/Z`, `u_h` uniform on `[0, R_h)`, two independent draws per step from (8) at its corner. -/
def lawW {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) : ℝ :=
  ct.jw x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) *
    ∏ i, (ct.dlaw (s.band i) M (s.hi i) (ct.cornerPos s x M u t t' i) (t i) *
          ct.dlaw (s.band i) M (s.hi i) (ct.cornerPos s x M u t t' i) (t' i))

/-- draw boxes. -/
def tbox {N : ℕ} (s : Sched ct.H N) : Finset (Fin N → ℕ) :=
  Fintype.piFinset fun i => Finset.range (ct.G (s.band i))

/-- terminal corner `z_ω = x + ∑_h q_h u_h + ∑_i ω_i q_{band i}(t_i - t'_i)`. -/
def zc {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ)
    (ω : Fin N → Bool) : ℤ :=
  x + (∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) + ∑ i, (if ω i then ct.q (s.band i) M * ((t i : ℤ) - t' i) else 0)

/-- absolute `y`-mean of the product over terminal corners of the low part. -/
def tmean {N : ℕ} (s : Sched ct.H N) (γ : ℝ) (Rp : ℝ[X]) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ)
    (t t' : Fin N → ℕ) : ℝ :=
  ‖((ct.Y : ℂ))⁻¹ * ∑ y ∈ Finset.range ct.Y,
      ∏ ω : Fin N → Bool, cpow ω (ct.Flow γ Rp (ct.zc s x M u t t' ω + (ct.Q : ℤ) * y))‖

/-- INT §6 end: the average, in the actual sampling law, of the absolute `y`-mean of the product
over terminal corners (low digits below `2A` and the polynomial twist), `x ∈ [X, 2X)`. -/
def term {N : ℕ} (s : Sched ct.H N) (γ : ℝ) (Rp : ℝ[X]) : ℝ :=
  ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s,
    ∑ t' ∈ ct.tbox s, ct.lawW s x M u t t' * ct.tmean s γ Rp x M u t t'

/-- total mass of the sampling law restricted to `x ∈ [X, 2X)`. -/
def lawMass {N : ℕ} (s : Sched ct.H N) : ℝ :=
  ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s,
    ∑ t' ∈ ct.tbox s, ct.lawW s x M u t t'

/-! ### §7 tests (9) -/

/-- `L = b^{⌊ℓ log_b Y⌋}` (exponent `ℓ''`). -/
def lexp (ℓ : ℝ) : ℕ := ⌊ℓ * Real.logb ct.b ct.Y⌋₊
def L (ℓ : ℝ) : ℕ := ct.b ^ ct.lexp ℓ
/-- `V0 = b^{v0}`, `Y^{.01} ≤ V0`, `v0 ≡ B (mod ℓ'')`, `v0 < ⌈.01 log_b Y⌉ + ℓ''`. -/
def v0 (ℓ : ℝ) : ℕ :=
  ⌈(0.01 : ℝ) * Real.logb ct.b ct.Y⌉₊ +
    (((ct.B : ℤ) - ⌈(0.01 : ℝ) * Real.logb ct.b ct.Y⌉₊) % (ct.lexp ℓ : ℤ)).toNat
/-- block endpoint exponents: `v0 + iℓ''` up to `A`, and `A` itself. -/
def endpts (ℓ : ℝ) : Finset ℕ :=
  insert ct.A ((Finset.range (ct.A + 1)).filter fun v =>
    ct.v0 ℓ ≤ v ∧ (ct.lexp ℓ ∣ v - ct.v0 ℓ))

/-- the tests (9) at a sample: slopes `a_i = P'(z_i)` at the terminal corners (`y = 0`),
distinguished corner `ω = 0`, `U = b^B`, `1 ≤ |l|, |n| ≤ L^{100}`. -/
def pass9 {N : ℕ} (s : Sched ct.H N) (ℓ : ℝ) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ)
    (t t' : Fin N → ℕ) : Prop :=
  let a : (Fin N → Bool) → ℝ := fun ω => (((derivative ct.P).eval (ct.zc s x M u t t' ω) : ℤ) : ℝ)
  let U : ℝ := (ct.b : ℝ) ^ ct.B
  let V0 : ℝ := (ct.b : ℝ) ^ ct.v0 ℓ
  let Lc : ℤ := (ct.L ℓ : ℤ) ^ 100
  let Yq : ℝ := (ct.Y : ℝ) ^ (-(1 / 4 : ℝ))
  ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ Lc → 1 ≤ |n| → |n| ≤ Lc →
    ∀ v ∈ ct.endpts ℓ, ∀ ω : Fin N → Bool,
      Yq ≤ dist1 (n * a ω / (ct.b : ℝ) ^ v) ∧
      Yq ≤ dist1 (l * V0 * a (fun _ => false) / U) ∧
      ((ω = fun _ => false) ∧ (l : ℝ) / U + n / (ct.b : ℝ) ^ v = 0 ∨
        Yq ≤ dist1 (l * a (fun _ => false) / U + n * a ω / (ct.b : ℝ) ^ v))

/-- the mass of the samples failing (9). -/
def failMass {N : ℕ} (s : Sched ct.H N) (ℓ : ℝ) : ℝ :=
  ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s,
    ∑ t' ∈ ct.tbox s, if ct.pass9 s ℓ x M u t t' then 0 else ct.lawW s x M u t t'

end Ctx

/-! ### §8 terminal cube -/

/-- the uniform-direction average of the absolute base mean of the `K'`-cube of
`f(v) = e(γ s_b(v))` on `ℤ/L`, with a fixed array of vertex carries `κ` (INT §8 last ¶). -/
def cubeCarry (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (Lx K' : ℕ) (κ : (Fin K' → Bool) → ℕ) : ℝ :=
  haveI : NeZero (b ^ Lx) := ⟨pow_ne_zero _ (by omega)⟩
  ((b ^ Lx : ℕ) : ℝ)⁻¹ ^ K' * ∑ hh : Fin K' → ZMod (b ^ Lx),
    ‖((b ^ Lx : ℕ) : ℂ)⁻¹ * ∑ x : ZMod (b ^ Lx), ∏ ω : Fin K' → Bool,
      cpow ω (Spec.e (γ * ((Nat.digits b (cvert x hh ω + (κ ω : ZMod (b ^ Lx))).val).sum : ℝ)))‖


/-! ## Auxiliary: the terminal cube from `gcs` and `carry_automaton` -/

theorem gnorm_translate (s L : ℕ) [NeZero L] (f : ZMod L → ℂ) (κ : ZMod L) :
    gnorm s L (fun y => f (y + κ)) = gnorm s L f := by
  unfold gnorm gcube gip
  congr 3
  rw [← Equiv.sum_comp (Equiv.addRight κ)
    (fun x => ∑ h : Fin s → ZMod L, ∏ ω : Fin s → Bool, cpow ω (f (cvert x h ω)))]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h _ => ?_
  refine Finset.prod_congr rfl fun ω _ => ?_
  simp [GCSAux.cvert_add]

theorem cube_carry_sq (L K' : ℕ) [NeZero L] (f : ZMod L → ℂ) (κ : (Fin K' → Bool) → ZMod L) :
    ((L : ℝ)⁻¹ ^ K' * ∑ hh : Fin K' → ZMod L,
      ‖((L : ℂ))⁻¹ * ∑ x : ZMod L, ∏ ω : Fin K' → Bool, cpow ω (f (cvert x hh ω + κ ω))‖) ^ 2
      ≤ ‖gip (K' + 1) L (fun ω' y => f (y + κ (Fin.tail ω')))‖ := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  set Pf' : (Fin K' → ZMod L) → ℂ := fun hh =>
    ∑ x : ZMod L, ∏ ω : Fin K' → Bool, cpow ω (f (cvert x hh ω + κ ω)) with hPf'
  have hsplit := GCSAux.gip_split (s := K') (L := L) 0 (fun ω' y => f (y + κ (Fin.tail ω')))
  have hG : ∀ b : Bool, (fun ω : Fin K' → Bool => fun y : ZMod L =>
      f (y + κ (Fin.tail (Fin.insertNth (0 : Fin (K' + 1)) b ω : Fin (K' + 1) → Bool)))) =
        fun ω y => f (y + κ ω) := by
    intro b; funext ω y; rw [Fin.insertNth_zero', Fin.tail_cons]
  simp only [hG] at hsplit
  have hPf : ∀ hh, GCSAux.Pf K' L (fun ω y => f (y + κ ω)) hh = Pf' hh := fun hh => rfl
  simp only [hPf, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hsplit
  rw [hsplit]
  have hcard : ((Finset.univ : Finset (Fin K' → ZMod L)).card : ℝ) = (L : ℝ) ^ K' := by
    simp [Finset.card_univ, ZMod.card]
  have hCS := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin K' → ZMod L)))
    (f := fun hh => ‖Pf' hh‖)
  rw [hcard] at hCS
  have e1 : (L : ℝ)⁻¹ ^ K' * ∑ hh : Fin K' → ZMod L, ‖((L : ℂ))⁻¹ * Pf' hh‖
      = (L : ℝ)⁻¹ ^ (K' + 1) * ∑ hh : Fin K' → ZMod L, ‖Pf' hh‖ := by
    simp only [norm_mul, norm_inv, Complex.norm_natCast, ← Finset.mul_sum]
    ring
  rw [e1]
  have e2 : ‖((L : ℂ) ^ (K' + 1 + 1))⁻¹ * ∑ hh : Fin K' → ZMod L, ((‖Pf' hh‖ ^ 2 : ℝ) : ℂ)‖
      = (L : ℝ)⁻¹ ^ (K' + 2) * ∑ hh : Fin K' → ZMod L, ‖Pf' hh‖ ^ 2 := by
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, ← Complex.ofReal_sum,
      Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
    ring
  push_cast at e2 ⊢
  rw [e2, mul_pow]
  calc ((L : ℝ)⁻¹ ^ (K' + 1)) ^ 2 * (∑ hh : Fin K' → ZMod L, ‖Pf' hh‖) ^ 2
      ≤ ((L : ℝ)⁻¹ ^ (K' + 1)) ^ 2 * ((L : ℝ) ^ K' * ∑ hh : Fin K' → ZMod L, ‖Pf' hh‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hCS (by positivity)
    _ = (L : ℝ)⁻¹ ^ (K' + 2) * ∑ hh : Fin K' → ZMod L, ‖Pf' hh‖ ^ 2 := by
        have hL0 : (L : ℝ) ≠ 0 := hL.ne'
        simp only [inv_pow]
        field_simp
        ring

/-! ## The order of choices -/

/-- INT's order of choices: Haight data `(m, E)` and a separated offset `a0` (with `c0, l'`)
and `C_P` first; then `k` large; then `η₁` small; then `χ` small (INT §2 last ¶, §4 "choose k",
§6 ¶1). `Φ` is asserted for every such choice. -/
def Regime (b : ℕ) (P : ℤ[X]) (Φ : Prm → Prop) : Prop :=
  ∀ m E, HaightOK P.natDegree m E → ∀ a0 c0 : ℝ, ∀ l' : ℕ,
    lam P.natDegree ≤ a0 → a0 ≤ 2 * lam P.natDegree → 0 < c0 → SepOK P.natDegree m E a0 c0 l' →
    ∀ CP, CPOK b P CP →
    ∃ k0 : ℕ, ∀ k, k0 ≤ k → l' ≤ k → ∃ η0 : ℝ, 0 < η0 ∧ ∀ η1 : ℝ, 0 < η1 → η1 < η0 →
      ∃ χ0 : ℝ, 0 < χ0 ∧ ∀ χ : ℝ, 0 < χ → χ < χ0 → Φ ⟨m, E, a0, k, CP, η1, χ⟩

theorem regime_and {b : ℕ} {P : ℤ[X]} {Φ Ψ : Prm → Prop} (h1 : Regime b P Φ)
    (h2 : Regime b P Ψ) : Regime b P (fun pr => Φ pr ∧ Ψ pr) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  obtain ⟨k1, hk1⟩ := h1 m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  obtain ⟨k2, hk2⟩ := h2 m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  refine ⟨max k1 k2, fun k hk hl => ?_⟩
  obtain ⟨e1, he1, H1⟩ := hk1 k (le_of_max_le_left hk) hl
  obtain ⟨e2, he2, H2⟩ := hk2 k (le_of_max_le_right hk) hl
  refine ⟨min e1 e2, lt_min he1 he2, fun η1 hη hη' => ?_⟩
  obtain ⟨x1, hx1, G1⟩ := H1 η1 hη (lt_of_lt_of_le hη' (min_le_left _ _))
  obtain ⟨x2, hx2, G2⟩ := H2 η1 hη (lt_of_lt_of_le hη' (min_le_right _ _))
  exact ⟨min x1 x2, lt_min hx1 hx2, fun χ hχ hχ' =>
    ⟨G1 χ hχ (lt_of_lt_of_le hχ' (min_le_left _ _)), G2 χ hχ (lt_of_lt_of_le hχ' (min_le_right _ _))⟩⟩

theorem regime_pick {b : ℕ} {P : ℤ[X]} {Φ : Prm → Prop} (h : Regime b P Φ) (m : ℕ)
    (E : Finset ℕ) (hE : HaightOK P.natDegree m E) (a0 c0 : ℝ) (l' : ℕ)
    (ha1 : lam P.natDegree ≤ a0) (ha2 : a0 ≤ 2 * lam P.natDegree) (hc0 : 0 < c0)
    (hs : SepOK P.natDegree m E a0 c0 l') (CP : ℕ) (hCP : CPOK b P CP) :
    ∃ pr : Prm, Φ pr ∧ HaightOK P.natDegree pr.m pr.E ∧ lam P.natDegree ≤ pr.a0 ∧
      pr.a0 ≤ 2 * lam P.natDegree ∧ CPOK b P pr.CP ∧ 1 ≤ pr.k ∧ 0 < pr.η1 ∧ 0 < pr.χ := by
  obtain ⟨k0, hk⟩ := h m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  obtain ⟨η0, hη0, H⟩ := hk (max k0 (max l' 1)) (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))
  obtain ⟨χ0, hχ0, G⟩ := H (η0 / 2) (half_pos hη0) (by linarith)
  exact ⟨_, G (χ0 / 2) (half_pos hχ0) (by linarith), hE, ha1, ha2, hCP,
    le_trans (le_max_right _ _) (le_max_right _ _), half_pos hη0, half_pos hχ0⟩

/-- for every band family satisfying `BandsOK` from some scale on, `Ψ` holds for the
contexts of that family. -/
def ForBands (b : ℕ) (P : ℤ[X]) (pr : Prm) (Ψ : (ℕ → Ctx) → Prop) : Prop :=
  ∀ ν1 : ℕ, ∀ bands : ℕ → Bands, (∀ ν, ν1 ≤ ν → BandsOK P pr ν (bands ν)) →
    Ψ (fun ν => ⟨b, P, pr, ν, bands ν⟩)

/-! ## §2 claims -/

/-- INT §2 ¶1 (Haight), PROVED from `H4.haight_nat`. -/
theorem claim_haight_exists (d : ℕ) (hd : 1 ≤ d) : ∃ m E, HaightOK d m E := by
  obtain ⟨m, hm, E, h1, h2, h3, h4⟩ := H4.haight_nat d hd
  exact ⟨m, E, hm, h1, h2, h3, h4⟩

/-- INT §2 last ¶ (two-stage choice of `a0`, `c0` independent of `k`).
Proof route: truncation `m^{-k} rE_k` within `d m^{-l'}` of `m^{-l'} rE_{l'}` (top digits),
`|rE_{l'}| ≤ (m/10)^{l'}` (`H4.nfold_digitSet_card_le` + `HaightOK`), and
`H4.two_stage_choice` (Separation.lean) with radius `10dλm^{-l'}`; `c0 = 9dλm^{-l'}`. -/
theorem claim_separation_exists (d : ℕ) (hd : 3 ≤ d) (m : ℕ) (E : Finset ℕ)
    (hE : HaightOK d m E) :
    ∃ a0 : ℝ, lam d ≤ a0 ∧ a0 ≤ 2 * lam d ∧ ∃ c0 : ℝ, 0 < c0 ∧ ∃ l' : ℕ, SepOK d m E a0 c0 l' := by
  sorry

/-- `C_P` exists (INT §2 ¶3, "Choose C_P a sufficiently large fixed integer"). -/
theorem claim_CP_exists (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) : ∃ CP : ℕ, CPOK b P CP := by
  set S : ℤ := ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| with hSdef
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  refine ⟨(S * 4 ^ P.natDegree).toNat, ?_⟩
  intro ν n hn0 hn
  have hb1 : (1 : ℤ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hXpos : (1 : ℤ) ≤ 4 * (b : ℤ) ^ ν := by
    have := one_le_pow₀ (n := ν) hb1; linarith
  rw [Polynomial.eval_eq_sum_range]
  calc |∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * n ^ i|
        ≤ ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * (4 * (b : ℤ) ^ ν) ^ P.natDegree := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        rw [abs_mul, abs_pow, abs_of_nonneg hn0]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        calc n ^ i ≤ (4 * (b : ℤ) ^ ν) ^ i := pow_le_pow_left₀ hn0 hn i
          _ ≤ (4 * (b : ℤ) ^ ν) ^ P.natDegree :=
            pow_le_pow_right₀ hXpos (by simp only [Finset.mem_range] at hi; omega)
    _ = S * 4 ^ P.natDegree * (b : ℤ) ^ (P.natDegree * ν) := by
        rw [← Finset.sum_mul]; ring
    _ < (b : ℤ) ^ ((S * 4 ^ P.natDegree).toNat) * (b : ℤ) ^ (P.natDegree * ν) := by
        apply mul_lt_mul_of_pos_right _ (by positivity)
        have h1 : S * 4 ^ P.natDegree = (((S * 4 ^ P.natDegree).toNat : ℕ) : ℤ) :=
          (Int.toNat_of_nonneg (by positivity)).symm
        rw [h1]
        have h2 : (((S * 4 ^ P.natDegree).toNat : ℕ) : ℤ) < (2 : ℤ) ^ ((S * 4 ^ P.natDegree).toNat) := by
          exact_mod_cast Nat.lt_two_pow_self
        calc _ < (2 : ℤ) ^ _ := h2
          _ ≤ (b : ℤ) ^ _ := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hb) _
    _ = (b : ℤ) ^ (P.natDegree * ν + (S * 4 ^ P.natDegree).toNat) := by rw [pow_add]; ring

/-- INT §2 ¶3: the grid, the representation `p = 2λ(l + e - e')` (`H4.digitSet_diff_cover`),
rounding, clipping and merging give bands with the `BandsOK` properties for all large `ν`
(`η₁, χ` play no role). -/
theorem claim_bands_exist (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (pr : Prm)
    (hE : HaightOK P.natDegree pr.m pr.E) (ha1 : lam P.natDegree ≤ pr.a0)
    (ha2 : pr.a0 ≤ 2 * lam P.natDegree) (hk : 1 ≤ pr.k) :
    ∃ ν1 : ℕ, ∃ bands : ℕ → Bands, ∀ ν, ν1 ≤ ν → BandsOK P pr ν (bands ν) := by
  sorry

/-! ## §4–§5 claims (inputs of `claim_sampling`, `claim_high_bands_deleted`, `claim_low_word`) -/

section analytic
variable (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
  (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ)

include hb hd hlead in
/-- INT eq. (4) for `W` and `W⁺`, with `Z⁺ ≤ Z` and `Z ≥ 1` (INT §4 ¶2).
(INT: `c1` independent of `k`; here `c1` may be chosen after `k`, a weaker form.) -/
theorem claim_eq4 :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ c1 : ℝ, 0 < c1 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        (∀ w ∈ ({1, 4} : Finset ℝ),
          ((4 * (cts ν).Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * (cts ν).Xn),
            (((cts ν).Mset.card : ℝ)⁻¹ * ∑ M ∈ (cts ν).Mset, (cts ν).W w x M - (cts ν).Z w) ^ 2
          ≤ C * ((b : ℝ) ^ ν) ^ (-c1)) ∧
        (cts ν).Z 4 ≤ (cts ν).Z 1 ∧ 1 ≤ (cts ν).Z 1)) := by
  sorry

include hb hd hlead in
/-- INT eq. (5): the extra test, uniformly in bands `h` and `0 < |v| ≤ X^{.01}`;
`P'_2 = (P')^{(2)}/2!`. -/
theorem claim_eq5 :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ c1 : ℝ, 0 < c1 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ h < (cts ν).H, ∀ v : ℤ, v ≠ 0 →
        (|v| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (0.01 : ℝ) →
        ‖∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset, ((cts ν).jw x M : ℂ) *
            Spec.e (v * ((cts ν).q h M : ℝ) ^ 2 *
              (((hasseDeriv 2 (derivative P)).eval (x : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ (cts ν).B)‖
          ≤ C * ((b : ℝ) ^ ν) ^ (-c1))) := by
  sorry

include hb hd hlead in
/-- INT §5 ¶1: mass `1 + O(X^{-c})` and `x`-marginal within `O(X^{-c})` of uniform in `L¹`. -/
theorem claim_mass :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        |∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset, (cts ν).jw x M - 1|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c) ∧
        ∑ x ∈ Finset.range (4 * (cts ν).Xn),
            |∑ M ∈ (cts ν).Mset, (cts ν).jw x M - ((4 * (cts ν).Xn : ℕ) : ℝ)⁻¹|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c))) := by
  sorry

include hb hd hlead in
/-- INT §5 (stability): translation of `x` by `S = ∑_h q_h u_h + Q y`, `|u_h|, |y| ≤ X^{Δ/10}`,
coefficients allowed to depend on `M`, changes the joint law by `O(X^{-c2})` in total
variation (weights extended by zero; `x` over `[-X, 5X)` covers both supports). -/
theorem claim_stability :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ c2 : ℝ, 0 < c2 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ (u : Fin (cts ν).H → ℕ → ℤ) (y : ℕ → ℤ),
        (∀ h M, (|u h M| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        (∀ M, (|y M| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        ∑ x ∈ Finset.Ico (-((cts ν).Xn : ℤ)) (5 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset,
          |(cts ν).Wext 1 (x + ∑ h : Fin (cts ν).H, (cts ν).q h M * u h M + ((cts ν).Q : ℤ) * y M) M
            - (cts ν).Wext 1 x M| / (cts ν).Z 1 / (4 * ((cts ν).Xn : ℝ) * (cts ν).Mset.card)
          ≤ C * ((b : ℝ) ^ ν) ^ (-c2))) := by
  sorry

include hb hd hlead in
/-- INT eq. (6): on the support of `W`, each band is affine in its own coordinate modulo
`b^{p_h}` up to `b^{p_h} X^{-15Δ}`, for `z = x + ∑_{i≠h} q_i u_i + Q y` and coordinates
`|u_i|, |y| ≤ X^{Δ/10}`. -/
theorem claim_eq6 :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ x : ℤ, 0 ≤ x → x < 4 * ((cts ν).Xn : ℤ) → ∀ M ∈ (cts ν).Mset, (cts ν).W 1 x M ≠ 0 →
      ∀ h : Fin (cts ν).H, ∀ (u : Fin (cts ν).H → ℤ) (y : ℤ),
        (∀ i, (|u i| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        (|y| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10) →
        let z : ℤ := x + ∑ i : Fin (cts ν).H, (if i = h then 0 else (cts ν).q i M * u i)
          + ((cts ν).Q : ℤ) * y
        dist1 (((P.eval (z + (cts ν).q h M * u h) - P.eval z
            - (cts ν).q h M * u h * (derivative P).eval z : ℤ) : ℝ) / (b : ℝ) ^ ((cts ν).bd.p h))
          ≤ ((b : ℝ) ^ ν) ^ (-(15 * (cts ν).Δ)))) := by
  sorry

/-! ## §6 claims -/

include hb hd hlead in
/-- INT §6 ¶3 (guards): for every word lower edge `l` with `1.79ν ≤ l ≤ dν + C_P - min_h w_h`,
the marked fraction `‖P(n)/b^l‖ ≤ X^{-c4}` has power-small mass in the model law, for every
sufficiently small fixed `c4 > 0`. -/
theorem claim_guard :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 →
      c4 < c40 → ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ l : ℕ, (1.79 : ℝ) * ν ≤ l →
          (l : ℝ) + (cts ν).wd ((cts ν).H - 1) ≤ P.natDegree * ν + pr.CP →
          ∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset, (cts ν).jw x M *
            ((((cts ν).ubox ×ˢ Finset.range (cts ν).Y).filter (fun uy =>
              dist1 (((P.eval ((cts ν).pos x M uy.1 uy.2) : ℤ) : ℝ) / (b : ℝ) ^ l)
                ≤ ((b : ℝ) ^ ν) ^ (-c4))).card : ℝ) /
              ((∏ h : Fin (cts ν).H, ((cts ν).R h : ℝ)) * (cts ν).Y)
          ≤ C * ((b : ℝ) ^ ν) ^ (-c))) := by
  sorry

include hb hd hlead in
/-- INT §6 ¶5 (the cancellation in one differencing step). For a word `[lo, hi)` of band `h`
(width between `w_h` and `3 w_h`) at a corner `c = x + ∑_{i<h} q_i v_i` and any copy
`n = c + q_h u_h + ∑_{i>h} q_i u_i + Q y`: if the draw difference `Δt` (`|Δt| < G_h`) meets
the doubled tent conditions of (8) at that corner and the copy is unmarked at `lo`, the word
of `P` is unchanged by `u_h ↦ u_h + Δt`. (Uses (6), (8), `H4.guarded_word`.)
The Cauchy–translate inequality of the same step is `H4.cauchy_translate`
(CauchyTranslate.lean, proved). -/
theorem claim_cauchy_step :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 →
      c4 < c40 → ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ x : ℤ, 0 ≤ x → x < 4 * ((cts ν).Xn : ℤ) → ∀ M ∈ (cts ν).Mset, (cts ν).W 1 x M ≠ 0 →
      ∀ (hh : Fin (cts ν).H) (lo hi : ℕ), (cts ν).bd.bot hh ≤ lo → hi ≤ (cts ν).bd.top hh →
        (cts ν).wd hh ≤ (hi : ℝ) - lo → (hi : ℝ) - lo ≤ 3 * (cts ν).wd hh →
      ∀ (v : Fin (cts ν).H → ℤ), (∀ i, (|v i| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 20)) →
      ∀ (uh : ℤ), (|uh| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 20) →
      ∀ (ul : Fin (cts ν).H → ℕ), (∀ i, ul i < (cts ν).R i) → ∀ y < (cts ν).Y,
      ∀ Δt : ℤ, |Δt| < (cts ν).G hh →
        let c : ℤ := x + ∑ i : Fin (cts ν).H, (if i < hh then (cts ν).q i M * v i else 0)
        let n : ℤ := c + (cts ν).q hh M * uh
          + ∑ i : Fin (cts ν).H, (if hh < i then (cts ν).q i M * (ul i : ℤ) else 0)
          + ((cts ν).Q : ℤ) * y
        (∀ α ∈ (cts ν).monos hh, dist1 ((cts ν).fco hh M hi c α * Δt) ≤ 2 * (cts ν).dco hh α) →
        ((b : ℝ) ^ ν) ^ (-c4) < dist1 (((P.eval n : ℤ) : ℝ) / (b : ℝ) ^ lo) →
        H4.word b lo hi (P.eval (n + (cts ν).q hh M * Δt)) = H4.word b lo hi (P.eval n))) := by
  sorry

include hb hd hlead hγ in
/-- INT eq. (1) → model (§6 ¶2): the sum normalized by `4X` equals the model average up to a
power, with `x` retained at distance `X^{.95}` inside `I` and absolute inner means.
(Uses `claim_mass`, `claim_stability`.) -/
theorem claim_sampling :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
        ∀ Rp : ℝ[X], Rp.natDegree ≤ D →
          ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + Rp.eval (n : ℝ))‖
            ≤ 4 * (b : ℝ) ^ ν * (cts ν).model γ Rp a a' + C * ((b : ℝ) ^ ν) ^ (1 - c))) := by
  sorry

include hb hd hlead hγ in
/-- INT §6 end: after the finitely many differencing steps (a schedule valid in the sense of
`SchedOK`, at most `Nmax` steps), a fixed power of the model average is bounded by the
terminal-corner quantity `term` up to a power error. (Uses `claim_cauchy_step`,
`H4.cauchy_translate`, `claim_guard`, `claim_eq6`, `claim_stability`, `claim_mass`,
`H4.draw_normalizer`.) -/
theorem claim_high_bands_deleted :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ p : ℕ, 1 ≤ p ∧ ∃ Nmax : ℕ,
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν → ∀ Rp : ℝ[X], Rp.natDegree ≤ D →
          ∃ N ≤ Nmax, ∃ s : Sched (cts ν).H N, (cts ν).SchedOK s ∧
            ((cts ν).model γ Rp a a') ^ p
              ≤ C * (cts ν).term s γ Rp + C * ((b : ℝ) ^ ν) ^ (-c))) := by
  sorry

/-! ## §7–§8 claims -/

include hb hd hlead hγ in
/-- INT eq. (9) (§7): for `ℓ` small enough (fixed after the high-band construction), the
samples failing the tests (9) have power-small mass in the actual sampling law, for every
valid schedule with at most `Nmax` steps. (Uses `claim_eq5`, `claim_stability`,
`H4.moved_draw_shift`, `H4.moved_draw_quadratic`, `H4.poly_arc_count`.) -/
theorem claim_eq9 :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
          (cts ν).failMass s ℓ ≤ C * ((b : ℝ) ^ ν) ^ (-c))) := by
  sorry

include hb hd hlead hγ in
/-- INT §8 ¶1–3: at a sample passing (9), deleting all blocks but the retained one (restricted
draws of relative density `L^{-ρ}`, at least `max(2, deg R + 1)` unrestricted steps) bounds a
`2^{K'}`-th power of the absolute `y`-mean by `L^{K'ρ}` times the sum over the boundedly many
vertex-carry arrays of the uniform terminal cube averages, up to a power error. -/
theorem claim_block_deletion :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∃ Kmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ Rp : ℝ[X], Rp.natDegree ≤ D → ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N,
        (cts ν).SchedOK s →
        ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox,
        ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, (cts ν).pass9 s ℓ x M u t t' →
          ∃ K', 1 ≤ K' ∧ K' ≤ Kmax ∧
            ((cts ν).tmean s γ Rp x M u t t') ^ (2 ^ K')
              ≤ C * ((cts ν).L ℓ : ℝ) ^ ((K' : ℝ) * ρ) *
                  ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
                    cubeCarry b hb γ ((cts ν).lexp ℓ) K' (fun ω => (κ ω : ℕ))
                + C * ((b : ℝ) ^ ν) ^ (-c))) := by
  sorry

include hγ in
/-- INT §8 last ¶: for each fixed carry array the uniform direction average of the absolute
base mean decays like a power of `L = b^{Lx}`. Proof route: Cauchy–Schwarz in the directions
gives a `(K'+1)`-dimensional Gowers inner product of translates of `f(v) = e(γ s_b(v))`;
`H4.gcs` (GowersCS.lean) and translation invariance bound it by `‖f‖_{U^{K'+1}}^{2^{K'}}`,
and `H4.carry_automaton` (CarryAutomaton.lean) gives the decay. -/
theorem claim_terminal_cube (K' : ℕ) (hK' : 1 ≤ K') :
    ∃ c5 : ℝ, 0 < c5 ∧ ∃ C : ℝ, ∀ (Lx : ℕ) (κ : (Fin K' → Bool) → ℕ),
      cubeCarry b hb γ Lx K' κ ≤ C * (b : ℝ) ^ (-(c5 * Lx)) := by
  obtain ⟨c, hc, C, hC⟩ := H4.carry_automaton b hb γ hγ (K' + 1) (by omega)
  refine ⟨c / 2, by positivity, Real.sqrt (max C 0), fun Lx κ => ?_⟩
  have : NeZero (b ^ Lx) := ⟨pow_ne_zero _ (by omega)⟩
  set f : ZMod (b ^ Lx) → ℂ := fun v => Spec.e (γ * ((Nat.digits b v.val).sum : ℝ)) with hf
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hsq := cube_carry_sq (b ^ Lx) K' f (fun ω => (κ ω : ZMod (b ^ Lx)))
  have hgcs := H4.gcs (K' + 1) (b ^ Lx) (by omega) (fun ω' y => f (y + (κ (Fin.tail ω') : ZMod (b ^ Lx))))
  simp only [gnorm_translate] at hgcs
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at hgcs
  have hre := (H4.gcube_real_nonneg (K' + 1) (b ^ Lx) (by omega) f).2
  have hpow : gnorm (K' + 1) (b ^ Lx) f ^ (2 ^ (K' + 1)) = (gcube (K' + 1) (b ^ Lx) f).re := by
    unfold gnorm
    rw [← Real.rpow_natCast, ← Real.rpow_mul hre]
    norm_num
  have hcube : gcube (K' + 1) (b ^ Lx) f = cubeAvg (b ^ Lx) (K' + 1) f := rfl
  have hCA := hC Lx
  have key : (cubeCarry b hb γ Lx K' κ) ^ 2 ≤ max C 0 * (b : ℝ) ^ (-(c * Lx)) := by
    have h1 : (cubeCarry b hb γ Lx K' κ) ^ 2 ≤ ‖cubeAvg (b ^ Lx) (K' + 1) f‖ := by
      refine le_trans ?_ (le_trans hgcs (le_of_eq_of_le hpow ?_))
      · exact hsq
      · rw [hcube]; exact Complex.re_le_norm _
    refine le_trans h1 (le_trans hCA ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hs := Real.abs_le_sqrt key
  rw [Real.sqrt_mul (le_max_right _ _), Real.sqrt_eq_rpow ((b : ℝ) ^ (-(c * Lx))),
    ← Real.rpow_mul hb0.le] at hs
  refine le_trans (le_abs_self _) (le_of_le_of_eq hs ?_)
  congr 2
  ring

omit hb in
theorem pow_le_of_le_one' {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) {m n : ℕ} (h : m ≤ n) :
    a ^ n ≤ a ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact mul_le_of_le_one_right (pow_nonneg h0 _) (pow_le_one₀ h0 h1)

include hb hd hlead in
/-- the sampling law restricted to `x ∈ [X, 2X)` has mass `≤ 2` for every valid schedule
(the `u`-laws and the draw laws (8) are normalized — their normalizers are `≥ 1` since `t = 0`
has weight one — and the `(x, M)`-mass is `1 + O(X^{-c})` by `claim_mass`). -/
theorem claim_law_mass :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∀ Nmax : ℕ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s → (cts ν).lawMass s ≤ 2)) := by
  sorry

include hb hd in
/-- `L = b^{⌊ℓ log_b Y⌋}` is at least a fixed power of `X` (`Y = ⌊X^{η_H}⌋`, and `H` is
bounded since bands have length `≥ Δν/4` and cover `[2A, dν + C_P)`). -/
theorem claim_L_growth :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∀ ℓ : ℝ, 0 < ℓ → ∃ θ : ℝ, 0 < θ ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ((b : ℝ) ^ ν) ^ θ ≤ ((cts ν).L ℓ : ℝ))) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  refine ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 hη1 _ => ⟨1, one_pos, fun χ hχ _ => ?_⟩⟩⟩
  intro ν1 bands hbands ℓ hℓ
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  have hd0 : (0 : ℝ) < P.natDegree := by exact_mod_cast (by omega : 0 < P.natDegree)
  have hΔ : 0 < Dl P.natDegree pr := by
    unfold Dl lam; simp only [hpr]; positivity
  set Hmax : ℕ := ⌈4 * ((P.natDegree : ℝ) + 1) / Dl P.natDegree pr⌉₊ with hHmax
  have hHb : ∀ ν, ν1 ≤ ν → CP ≤ ν → 1 ≤ ν → (bands ν).H ≤ Hmax := by
    intro ν hν hCPν hν1
    obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hbands ν hν
    have tele : ∀ n, n < (bands ν).H → ∑ h ∈ Finset.range (n + 1),
        (((bands ν).top h : ℝ) - (bands ν).bot h) = (bands ν).top n - (bands ν).bot 0 := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [Finset.sum_range_succ, ih (by omega), hcont n (by omega)]
        ring
    have hsum := tele ((bands ν).H - 1) (by omega)
    rw [show (bands ν).H - 1 + 1 = (bands ν).H by omega, htop, hbot] at hsum
    have hlow : ∀ h ∈ Finset.range (bands ν).H,
        Dl P.natDegree pr * ν / 4 ≤ ((bands ν).top h : ℝ) - (bands ν).bot h :=
      fun h hh => (hlen h (Finset.mem_range.1 hh)).1
    have hcn := Finset.card_nsmul_le_sum _ _ _ hlow
    rw [Finset.card_range, nsmul_eq_mul, hsum] at hcn
    have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hν1
    have hCPr : (CP : ℝ) ≤ ν := by exact_mod_cast hCPν
    have hA : (0 : ℝ) ≤ ((2 * Aex ν : ℕ) : ℝ) := by positivity
    push_cast at hcn hA
    have key : ((bands ν).H : ℝ) * (Dl P.natDegree pr * ν) ≤ 4 * (((P.natDegree : ℝ) + 1) * ν) := by
      nlinarith
    have hle : ((bands ν).H : ℝ) ≤ 4 * ((P.natDegree : ℝ) + 1) / Dl P.natDegree pr := by
      rw [le_div_iff₀ hΔ]
      have hν0 : (0 : ℝ) < ν := by linarith
      nlinarith
    exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))
  -- exponent lower bound
  set χm : ℝ := min 1 χ with hχm
  have hχm0 : 0 < χm := lt_min one_pos hχ
  have hχm1 : χm ≤ 1 := min_le_left _ _
  set ηs : ℝ := χm ^ (2 * Hmax) * η1 with hηs
  have hηs : 0 < ηs := by positivity
  have hηH : ∀ ν, ν1 ≤ ν → CP ≤ ν → 1 ≤ ν →
      ηs ≤ χ ^ (2 * (bands ν).H) * η1 := by
    intro ν h1 h2 h3
    have hH := hHb ν h1 h2 h3
    apply mul_le_mul_of_nonneg_right _ hη1.le
    calc χm ^ (2 * Hmax) ≤ χm ^ (2 * (bands ν).H) := pow_le_of_le_one' hχm0.le hχm1 (by omega)
      _ ≤ χ ^ (2 * (bands ν).H) := pow_le_pow_left₀ hχm0.le (min_le_right _ _) _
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
  refine ⟨θ, hθ0, max (max ν1 (max CP 1)) (max νa νc), fun ν hν => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνone : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνa' : νa ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνc' : νc ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  set ηH : ℝ := χ ^ (2 * (bands ν).H) * η1 with hηHdef
  have hηle : ηs ≤ ηH := hηH ν hν1 hνCP hνone
  have hXη : X ^ ηs ≤ X ^ ηH := Real.rpow_le_rpow_of_exponent_le hX1 hηle
  have h2 : 2 ≤ X ^ ηs := hνa ν hνa'
  -- Y ≥ X^{ηs}/2
  set Y : ℕ := ⌊X ^ ηH⌋₊ with hYdef
  have hY : X ^ ηs / 2 ≤ (Y : ℝ) := by
    have := Nat.sub_one_lt_floor (X ^ ηH)
    linarith
  have hYpos : (0 : ℝ) < Y := by linarith
  -- L ≥ Y^ℓ / b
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
  simpa [Ctx.L, Ctx.lexp, Ctx.Y, Ctx.R, Ctx.η, Ctx.H, Ctx.Xr, hpr] using hgoal

omit hb in
theorem regime_mono {Φ Ψ : Prm → Prop} (h : Regime b P Φ) (hm : ∀ pr, Φ pr → Ψ pr) :
    Regime b P Ψ := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  obtain ⟨k0, hk⟩ := h m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk1 hk2
  refine ⟨η0, hη0, fun η1 h1 h2 => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 h1 h2
  exact ⟨χ0, hχ0, fun χ h3 h4 => hm _ (G χ h3 h4)⟩

include hγ in
theorem terminal_uniform (Kmax : ℕ) : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ K', 1 ≤ K' → K' ≤ Kmax → ∀ (Lx : ℕ) (κ : (Fin K' → Bool) → ℕ),
      cubeCarry b hb γ Lx K' κ ≤ C * (b : ℝ) ^ (-(c * Lx)) := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  induction Kmax with
  | zero => exact ⟨1, one_pos, 0, le_rfl, fun K' h1 h2 => by omega⟩
  | succ K ih =>
    obtain ⟨c, hc, C, hC, H⟩ := ih
    obtain ⟨c', hc', C', H'⟩ := claim_terminal_cube b hb γ hγ (K + 1) (by omega)
    refine ⟨min c c', lt_min hc hc', max (max C C') 0, le_max_right _ _, fun K' h1 h2 Lx κ => ?_⟩
    have mono : ∀ e : ℝ, min c c' ≤ e → ∀ C0 : ℝ, C0 ≤ max (max C C') 0 →
        C0 * (b : ℝ) ^ (-(e * Lx)) ≤ max (max C C') 0 * (b : ℝ) ^ (-(min c c' * Lx)) := by
      intro e he C0 hC0
      have hL : (0 : ℝ) ≤ Lx := by positivity
      have e1 : (b : ℝ) ^ (-(e * Lx)) ≤ (b : ℝ) ^ (-(min c c' * Lx)) :=
        Real.rpow_le_rpow_of_exponent_le hb1 (by nlinarith)
      calc C0 * (b : ℝ) ^ (-(e * Lx)) ≤ max (max C C') 0 * (b : ℝ) ^ (-(e * Lx)) :=
            mul_le_mul_of_nonneg_right hC0 (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left e1 (le_max_right _ _)
    rcases Nat.lt_or_ge K' (K + 1) with hlt | hge
    · exact (H K' h1 (by omega) Lx κ).trans
        (mono c (min_le_left _ _) C (le_trans (le_max_left _ _) (le_max_left _ _)))
    · obtain rfl : K' = K + 1 := by omega
      exact (H' Lx κ).trans
        (mono c' (min_le_right _ _) C' (le_trans (le_max_right _ _) (le_max_left _ _)))

theorem Ctx.Z_nonneg (ct : Ctx) (w : ℝ) : 0 ≤ ct.Z w := by
  unfold Ctx.Z
  refine tsum_nonneg fun n => ?_
  split_ifs
  · exact Finset.prod_nonneg fun τ _ => ptentCoeff_nonneg _ _
  · exact le_rfl

theorem Ctx.jw_nonneg (ct : Ctx) (x : ℤ) (M : ℕ) : 0 ≤ ct.jw x M := by
  unfold Ctx.jw
  refine div_nonneg (div_nonneg ?_ (ct.Z_nonneg 1)) (by positivity)
  unfold Ctx.Wext
  split_ifs
  · unfold Ctx.W
    refine Finset.prod_nonneg fun τ _ => ?_
    unfold ptent
    have : 0 ≤ 1 * ct.sig τ := by unfold Ctx.sig Ctx.Xr; positivity
    exact mul_nonneg (inv_nonneg.2 this) (le_max_left _ _)
  · exact le_rfl

theorem Ctx.dlaw_nonneg (ct : Ctx) (hb : Fin ct.H) (M p : ℕ) (c : ℤ) (t : ℕ) :
    0 ≤ ct.dlaw hb M p c t := by
  unfold Ctx.dlaw Ctx.dwt
  exact div_nonneg (Finset.prod_nonneg fun α _ => le_max_left _ _)
    (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun α _ => le_max_left _ _)

theorem Ctx.lawW_nonneg (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) : 0 ≤ ct.lawW s x M u t t' := by
  unfold Ctx.lawW
  refine mul_nonneg (mul_nonneg (ct.jw_nonneg x M) ?_) ?_
  · exact Finset.prod_nonneg fun _ _ => by positivity
  · exact Finset.prod_nonneg fun i _ => mul_nonneg (ct.dlaw_nonneg _ _ _ _ _) (ct.dlaw_nonneg _ _ _ _ _)

theorem Ctx.tmean_le_one (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (γ : ℝ) (Rp : ℝ[X]) (x : ℤ)
    (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) : ct.tmean s γ Rp x M u t t' ≤ 1 := by
  unfold Ctx.tmean
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have h : ‖∑ y ∈ Finset.range ct.Y, ∏ ω : Fin N → Bool,
      cpow ω (ct.Flow γ Rp (ct.zc s x M u t t' ω + (ct.Q : ℤ) * y))‖ ≤ ct.Y := by
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ y ∈ Finset.range ct.Y, ‖∏ ω : Fin N → Bool,
        cpow ω (ct.Flow γ Rp (ct.zc s x M u t t' ω + (ct.Q : ℤ) * y))‖ = 1 := fun y _ => by
      rw [norm_prod]
      exact Finset.prod_eq_one fun ω _ => by rw [GCSAux.norm_cpow]; unfold Ctx.Flow; exact H4.norm_e _
    rw [Finset.sum_congr rfl h1]
    simp
  rcases Nat.eq_zero_or_pos ct.Y with h0 | hpos
  · simp [h0]
  · calc ((ct.Y : ℝ))⁻¹ * _ ≤ ((ct.Y : ℝ))⁻¹ * ct.Y := mul_le_mul_of_nonneg_left h (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)

include hb hd hlead hγ in
/-- INT §7–§8 combined: the terminal quantity is power-small for every valid schedule with at
most `Nmax` steps. PROVED from `claim_eq9` (failing samples), `claim_block_deletion` (passing
samples), `claim_terminal_cube` (via `terminal_uniform`, with `K'ρ ≤ c5/2`), `claim_L_growth`
and `claim_law_mass`. -/
theorem claim_low_word :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ,
      0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Rp : ℝ[X], Rp.natDegree ≤ D →
        ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
          (cts ν).term s γ Rp ≤ C * ((b : ℝ) ^ ν) ^ (-c))) := by
  refine regime_mono b P (regime_and (claim_eq9 b hb P hd hlead γ hγ)
    (regime_and (claim_block_deletion b hb P hd hlead γ hγ D)
      (regime_and (claim_law_mass b hb P hd hlead) (claim_L_growth b hb P hd)))) ?_
  rintro pr ⟨h9, hbd, hlm, hLg⟩ ν1 bands hbands Nmax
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
  intro ν hν Rp hRp N hN s hs
  have hν9 : ν9 ≤ ν := le_trans (le_max_left _ _) hν
  have hνB : νB ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνL : νL ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνM : νM ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hb0 : (0 : ℝ) < b := by linarith
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  set ε' : ℝ := (E * X ^ (-c6)) ^ q with hε'
  have hε'0 : 0 ≤ ε' := by positivity
  -- the bound at passing samples
  have hLr : X ^ θ ≤ (ct.L ℓ : ℝ) := HL ν hνL
  have hXθ : 0 < X ^ θ := by positivity
  have hLr1 : 1 ≤ (ct.L ℓ : ℝ) := le_trans (Real.one_le_rpow hX hθ.le) hLr
  have hLpos : 0 < (ct.L ℓ : ℝ) := by linarith
  have hLb : (ct.L ℓ : ℝ) = (b : ℝ) ^ (ct.lexp ℓ) := by unfold Ctx.L; push_cast; rfl
  have hpass : ∀ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∀ M ∈ ct.Mset, ∀ u ∈ ct.ubox,
      ∀ t ∈ ct.tbox s, ∀ t' ∈ ct.tbox s, ct.pass9 s ℓ x M u t t' →
        ct.tmean s γ Rp x M u t t' ≤ ε' := by
    intro x hx M hM u hu t ht t' ht' hp
    obtain ⟨K', hK1, hK2, hbd'⟩ := HB'' ν hνB Rp hRp N hN s hs x hx M hM u hu t ht t' ht' hp
    -- sum over carry arrays
    have hsum : ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
        cubeCarry b hb γ (ct.lexp ℓ) K' (fun ω => (κ ω : ℕ))
          ≤ Nκ * (C5 * (ct.L ℓ : ℝ) ^ (-c5)) := by
      have hterm : ∀ κ : (Fin K' → Bool) → Fin (K' + 1),
          cubeCarry b hb γ (ct.lexp ℓ) K' (fun ω => (κ ω : ℕ)) ≤ C5 * (ct.L ℓ : ℝ) ^ (-c5) := by
        intro κ
        refine (HT K' hK1 hK2 (ct.lexp ℓ) _).trans (le_of_eq ?_)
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
    have hLρ : (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) * (ct.L ℓ : ℝ) ^ (-c5) ≤ X ^ (-c6) := by
      rw [← Real.rpow_add hLpos]
      calc (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ρ + -c5) ≤ (ct.L ℓ : ℝ) ^ (-(c5 / 2)) :=
            Real.rpow_le_rpow_of_exponent_le hLr1 (by linarith)
        _ ≤ (X ^ θ) ^ (-(c5 / 2)) := Real.rpow_le_rpow_of_nonpos hXθ hLr (by linarith)
        _ = X ^ (-(θ * c5 / 2)) := by rw [← Real.rpow_mul hX0.le]; congr 1; ring
        _ ≤ X ^ (-c6) := Real.rpow_le_rpow_of_exponent_le hX
            (by have := min_le_left (θ * c5 / 2) cB; linarith)
    have hX6b : X ^ (-cB) ≤ X ^ (-c6) :=
      Real.rpow_le_rpow_of_exponent_le hX (by have := min_le_right (θ * c5 / 2) cB; linarith)
    have h1 := mul_le_mul_of_nonneg_left hsum
      (show 0 ≤ CB * (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) by positivity)
    have h3 := mul_le_mul_of_nonneg_left hLρ (show 0 ≤ CB * Nκ * C5 by positivity)
    have h4 := mul_le_mul_of_nonneg_left hX6b hCB
    have hEX : E * X ^ (-c6) = CB * Nκ * C5 * X ^ (-c6) + CB * X ^ (-c6) := by rw [hE]; ring
    have h2 : CB * (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) * (Nκ * (C5 * (ct.L ℓ : ℝ) ^ (-c5)))
        = CB * Nκ * C5 * ((ct.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) * (ct.L ℓ : ℝ) ^ (-c5)) := by ring
    have htm : (ct.tmean s γ Rp x M u t t') ^ (2 ^ K') ≤ E * X ^ (-c6) := by
      rw [hEX]; linarith
    have ht0 : 0 ≤ ct.tmean s γ Rp x M u t t' := norm_nonneg _
    have ht1 := ct.tmean_le_one s γ Rp x M u t t'
    have htm' : (ct.tmean s γ Rp x M u t t') ^ (2 ^ Kmax) ≤ E * X ^ (-c6) :=
      (pow_le_of_le_one' ht0 ht1 (Nat.pow_le_pow_right (by norm_num) hK2)).trans htm
    have hroot := Real.pow_rpow_inv_natCast ht0 (by positivity : (2 ^ Kmax : ℕ) ≠ 0)
    rw [← hroot]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast htm') hq0.le
  have hterm : ct.term s γ Rp ≤ ct.failMass s ℓ + ε' * ct.lawMass s := by
    have hle : ct.term s γ Rp ≤ ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset,
        ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
          ((if ct.pass9 s ℓ x M u t t' then 0 else ct.lawW s x M u t t')
            + ε' * ct.lawW s x M u t t') := by
      unfold Ctx.term
      gcongr with x hx M hM u hu t ht t' ht'
      have hw := ct.lawW_nonneg s x M u t t'
      have h1 := ct.tmean_le_one s γ Rp x M u t t'
      split_ifs with hp
      · have := hpass x hx M hM u hu t ht t' ht' hp
        nlinarith
      · nlinarith
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hle
    unfold Ctx.failMass Ctx.lawMass
    exact hle
  have hfail := H9' ν hν9 N hN s hs
  have hmass := HM ν hνM N hN s hs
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


end analytic

/-! ## Assembly -/

/-- the real-variable step of the assembly. -/
theorem final_bound (X Mo S C1 c1 K1 c' : ℝ) (p : ℕ) (hX : 1 ≤ X) (hp : 1 ≤ p) (hC1 : 0 ≤ C1)
    (hK1 : 0 ≤ K1) (h1 : S ≤ 4 * X * Mo + C1 * X ^ (1 - c1)) (h2 : Mo ^ p ≤ K1 * X ^ (-c')) :
    S ≤ (4 * K1 ^ ((p : ℝ)⁻¹) + C1) * X ^ (1 - min c1 (c' / p)) := by
  have hX0 : 0 < X := by linarith
  set c := min c1 (c' / p) with hc
  have e1 : X ^ (1 - c1) ≤ X ^ (1 - c) :=
    Real.rpow_le_rpow_of_exponent_le hX (by have := min_le_left c1 (c' / p); linarith)
  have key : X * Mo ≤ K1 ^ ((p : ℝ)⁻¹) * X ^ (1 - c) := by
    rcases le_or_gt Mo 0 with h | h
    · have h0 : X * Mo ≤ 0 := by nlinarith
      have : 0 ≤ K1 ^ ((p : ℝ)⁻¹) * X ^ (1 - c) := by positivity
      linarith
    · have hMo : Mo ≤ (K1 * X ^ (-c')) ^ ((p : ℝ)⁻¹) := by
        have := Real.pow_rpow_inv_natCast h.le (by omega : p ≠ 0)
        calc Mo = (Mo ^ p) ^ ((p : ℝ)⁻¹) := this.symm
          _ ≤ _ := Real.rpow_le_rpow (by positivity) h2 (by positivity)
      rw [Real.mul_rpow hK1 (by positivity), ← Real.rpow_mul hX0.le] at hMo
      have h3 : X * X ^ (-c' * (p : ℝ)⁻¹) ≤ X ^ (1 - c) := by
        rw [show X * X ^ (-c' * (p : ℝ)⁻¹) = X ^ (1 + -c' * (p : ℝ)⁻¹) by
          rw [Real.rpow_add hX0, Real.rpow_one]]
        apply Real.rpow_le_rpow_of_exponent_le hX
        have : c ≤ c' / p := min_le_right _ _
        rw [div_eq_mul_inv] at this
        linarith
      calc X * Mo ≤ X * (K1 ^ ((p : ℝ)⁻¹) * X ^ (-c' * (p : ℝ)⁻¹)) :=
            mul_le_mul_of_nonneg_left hMo hX0.le
        _ = K1 ^ ((p : ℝ)⁻¹) * (X * X ^ (-c' * (p : ℝ)⁻¹)) := by ring
        _ ≤ K1 ^ ((p : ℝ)⁻¹) * X ^ (1 - c) := mul_le_mul_of_nonneg_left h3 (by positivity)
  have e2 := mul_le_mul_of_nonneg_left e1 hC1
  nlinarith

/-- **`H4.Spec.integers` from the claims** (same binders and conclusion). -/
theorem integers_from_claims (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν →
      ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * ((b : ℝ) ^ ν) ^ (1 - c) := by
  obtain ⟨m, E, hE⟩ := claim_haight_exists P.natDegree (by omega)
  obtain ⟨a0, ha1, ha2, c0, hc0, l', hs⟩ := claim_separation_exists P.natDegree hd m E hE
  obtain ⟨CP, hCP⟩ := claim_CP_exists b hb P
  have hreg := regime_and (claim_sampling b hb P hd hlead γ hγ D)
    (regime_and (claim_high_bands_deleted b hb P hd hlead γ hγ D)
      (claim_low_word b hb P hd hlead γ hγ D))
  obtain ⟨pr, ⟨hS, hH, hL⟩, hE', ha1', ha2', -, hk, -, -⟩ :=
    regime_pick hreg m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  obtain ⟨ν1, bands, hbands⟩ := claim_bands_exist b hb P hd pr hE' ha1' ha2' hk
  obtain ⟨c1, hc1, C1, hC1, ν01, hS'⟩ := hS ν1 bands hbands
  obtain ⟨p, hp, Nmax, c2, hc2, C2, hC2, ν02, hH'⟩ := hH ν1 bands hbands
  obtain ⟨c3, hc3, C3, hC3, ν03, hL'⟩ := hL ν1 bands hbands Nmax
  have hc' : 0 < min c2 c3 := lt_min hc2 hc3
  refine ⟨min c1 (min c2 c3 / p), lt_min hc1 (div_pos hc' (by exact_mod_cast hp)),
    4 * (C2 * C3 + C2) ^ ((p : ℝ)⁻¹) + C1, max ν01 (max ν02 ν03), ?_⟩
  intro ν hν a a' ha ha' R hR
  have hν1 : ν01 ≤ ν := le_trans (le_max_left _ _) hν
  have hν2 : ν02 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν3 : ν03 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  have hX : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have h1 := hS' ν hν1 a a' ha ha' R hR
  obtain ⟨N, hN, s, hs, h2⟩ := hH' ν hν2 a a' ha ha' R hR
  have h3 := hL' ν hν3 R hR N hN s hs
  have h2' : ((⟨b, P, pr, ν, bands ν⟩ : Ctx).model γ R a a') ^ p
      ≤ (C2 * C3 + C2) * ((b : ℝ) ^ ν) ^ (-(min c2 c3)) := by
    have e3 : ((b : ℝ) ^ ν) ^ (-c3) ≤ ((b : ℝ) ^ ν) ^ (-(min c2 c3)) :=
      Real.rpow_le_rpow_of_exponent_le hX (by have := min_le_right c2 c3; linarith)
    have e2 : ((b : ℝ) ^ ν) ^ (-c2) ≤ ((b : ℝ) ^ ν) ^ (-(min c2 c3)) :=
      Real.rpow_le_rpow_of_exponent_le hX (by have := min_le_left c2 c3; linarith)
    have := mul_le_mul_of_nonneg_left h3 hC2
    have := mul_le_mul_of_nonneg_left e3 (mul_nonneg hC2 hC3)
    have := mul_le_mul_of_nonneg_left e2 hC2
    nlinarith
  exact final_bound _ _ _ C1 c1 _ _ p hX hp hC1 (by positivity) h1 h2'

/-- the assembled statement is literally the frozen one. -/
theorem integers_from_claims_matches :
    (∀ (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
      (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ),
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν →
        ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
        ∀ R : ℝ[X], R.natDegree ≤ D →
          ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
            ≤ C * ((b : ℝ) ^ ν) ^ (1 - c)) := integers_from_claims

/-- and it closes the frozen `H4.Spec.integers` statement shape. -/
example : (∀ (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
      (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ),
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν →
        ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
        ∀ R : ℝ[X], R.natDegree ≤ D →
          ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
            ≤ C * ((b : ℝ) ^ ν) ^ (1 - c)) := @H4.Spec.integers


end

end H4.Int
