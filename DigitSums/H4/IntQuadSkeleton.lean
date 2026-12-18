import Mathlib
import DigitSums.H4.IntAll

/-!
# INT in degree 2 (Q8010b, node IntQuadSkeleton): architecture

Target: the conclusion of `H4.Spec.integers` with `P.natDegree = 2` in place of
`3 ≤ P.natDegree` (this is what `IntervalAll.single_of_bound` and `Residual` need for the
quadratic single estimate `SingleEstD`).

Sources: INT = `series/H4/frozen/difference-basis.FROZEN-1a58d1cf.md`;
PR = `series/H4/frozen/difference-basis-primes.FROZEN-a46f8c5c.md`, read in the SINGLE case with
`k = 1`, `t = 0` ("It also supplies the lower degrees for integer inputs", PR l.12):
* PR l.32: for `d = 2`, `μ = .05`, `B = ⌊.03ν⌋`; Section 2 avoids `0` and `d - r - j + rμ + dt`
  with `t = 0`; with `k = 1` the single upper edge trimmed for guards (PR l.44) is
  `⌈d log_b(kX)⌉ + C_P = dν + C_P`, i.e. INT's edge, so `BandsOK` is unchanged.
* PR l.42: (4), stability, (6) as in INT (the factor `k^d` is `1`).
* PR l.44: guards as in INT (leading coefficient between `X^{-d} b^{min w_h}` and `X^{-1.79}`).
* PR l.50–72 ("Quadratics"): (5) and (7) are REPLACED in the moved-draw (mixed-path) part of
  the proof of (9): absolute conditional draw mean `≤ G_h^{c3/4} ∑_n a_n E_{G_h}(θ + ∑ n_α f_α)`,
  `θ = ±b'l·2c·q_h/b^B`, and the harmonic saving on the coefficient of `M` with no `x`
  (`claimQ_eq5quad`).  Note: INT's (5) is FALSE in degree 2 (`P'_2 = (P')''/2 = 0`, so the
  phase in (5) is `0` and the mean is `≈ 1`); it must not be used.
* Sections 7 (other tests), 8 (block deletion, terminal cube) unchanged (PR l.72 last sentence).

Layout.  All degree-independent INT objects are reused from `H4.Int` (imported via `IntAll`):
`Prm, Bands, lam, Aex, Dl, lmax, HaightOK, CPOK, BandsOK, Ctx` and every `Ctx` field that does not
involve `mu`/`Bex` (`Xn Xr A Q Δ H q slots phi sig η R G wd Y J F Flow ubox pos SchedOK cornerPos
monos fco dco dwt dlaw tbox zc tmean lexp L`), `Sched`, `cubeCarry`, `ForBands`.
INT's `mu`/`Bex` special-case `d = 3` and give `λ`, `⌊.5ν⌋` at `d = 2`, so the d = 2 versions
`muQ = .05`, `BexQ ν = ⌊.03ν⌋` are defined here, together with every definition that depends on
them (namespace `C2`: `B Mset active W Wext zeroMode Z jw model lawW term lawMass v0 endpts
pass9 failMass`; definitions literally INT's with `mu`/`Bex` replaced), `SepOKQ` and `RegimeQ`.

Design (moderator request): every open claim is a closed `def claimQ_<name> : Prop`; the
assembly `integers_quadratic_from_claims` takes the needed claims as hypotheses.  This file has
NO `sorry`.  Workers prove `theorem claimQ_<name>_holds : claimQ_<name>` in `IntQC_<name>.lean`.

Claims (source; adapts; estimated size of a proof file):
* `claimQ_separation_exists` — INT l.37–41 + PR l.32 (avoid `0`, `rμ` with `μ = .05`, `r = 2`,
  `j = 0`); adapts IntC_claim_separation_exists (230 l.; `hd : 3 ≤ d` used for `λ` bounds only);
  ~250 lines.  USED by the assembly.
* `claimQ_bands_exist` — INT l.23–27; statement = INT's with `natDegree = 2`; adapts
  IntC_claim_bands_exist: its only use of `3 ≤ d` is `λ ≤ 1/3000`, `Δ ≤ 1/1500`; at `d = 2`
  `λ = 1/2000`, `Δ ≤ 1/1000`, and `2A ≈ 1.8ν < 2ν` leaves room; ~300 lines.  USED.
* `claimQ_eq4` — INT l.67–71, PR l.38 (single case); d = 2: every active slot has `r = 2`,
  `j = 0`, `s = 0`, so `φ = M² c/b^D` does not depend on `x`, one-variable (3) in `M`;
  adapts IntC_claim_eq4 (1850 l.); ~1500 lines.  Input of sampling/stability/eq9.
* `claimQ_eq5quad` — PR l.66–70 (replacement of (5)); new; the inverse-box engine
  (`H4.InverseBox`) on the coefficient of `M`; adapts IntC_claim_eq5 (1450 l.); ~1500 lines.
  Input of `claimQ_eq9`.
* `claimQ_mass` — INT l.81; adapts IntC_claim_mass (125 l.) verbatim; ~150 lines.
* `claimQ_stability` — INT l.81–89; adapts IntC_claim_stability (1550 l.); ~1500 lines.
* `claimQ_eq6` — INT l.91–96; d = 2: the nonlinear part is exactly `c q_h² u_h²` (slot
  `(2,0,p_h - 2a_h)`); adapts IntC_claim_eq6 (940 l.), much shorter; ~400 lines.
* `claimQ_guard` — INT l.111, PR l.44; adapts IntC_claim_guard (550 l.); ~550 lines.
* `claimQ_cauchy_step` — INT l.120; adapts IntC_claim_cauchy_step (750 l.) nearly verbatim
  (uses `claimQ_eq6`-type input only through the `W ≠ 0` support); ~750 lines.
* `claimQ_sampling` — INT l.109; adapts IntC_claim_sampling (690 l.); ~700 lines.  USED.
* `claimQ_high_bands_deleted` — INT l.113–122, PR l.48 (one step per word × corner, single
  label); adapts IntC_claim_high_bands_deleted (4370 l.); ~4400 lines.  USED.
* `claimQ_eq9` — INT l.124–145 with the PR "Quadratics" replacement for mixed tests of
  different paths; adapts IntC_claim_eq9 (4850 l.); the parts `claim_eq9_easy`,
  `claim_eq9_single_path`, union and Fejér pieces transfer, `claim_eq9_excmass`/`eq5u` are
  replaced by the `E_G` route from `claimQ_eq5quad`; ~5000 lines.  USED.
* `claimQ_block_deletion` — INT l.147–157; unchanged in d (B enters only through `pass9`);
  adapts IntC_claim_block_deletion (4760 l.) nearly verbatim; ~4800 lines.  USED.
* `claimQ_law_mass` — INT §6 normalizations; adapts IntC_claim_law_mass (260 l.); ~270 lines.
  USED.

PROVED here (no sorry anywhere): `regimeQ_and`, `regimeQ_mono`, `regimeQ_pick`,
`claimQ_L_growth_holds` (copy of INT's proof), `claimQ_low_word_of` (copy of INT's
`claim_low_word` proof from `claimQ_eq9`, `claimQ_block_deletion`, `claimQ_law_mass`,
`claimQ_L_growth_holds`, `H4.Int.terminal_uniform`), and
`integers_quadratic_from_claims` (from `claimQ_separation_exists`, `claimQ_bands_exist`,
`claimQ_sampling`, `claimQ_high_bands_deleted`, `claimQ_eq9`, `claimQ_block_deletion`,
`claimQ_law_mass`; `H4.Int.claim_haight_exists`, `H4.Int.claim_CP_exists`,
`H4.Int.final_bound` reused).

Which proved INT claims transfer: `claim_haight_exists` (any `d ≥ 1`), `claim_CP_exists` (any
`P`), `claim_terminal_cube`/`terminal_uniform` (no `d`), `final_bound`, `pow_le_of_le_one'`,
`Ctx.dlaw_nonneg`, `Ctx.tmean_le_one`: used directly.  Every other `H4.Int.claim_*` assumes
`3 ≤ P.natDegree` and is stated with INT's `mu`/`Bex`/`Regime`, so none transfers literally;
their proofs are templates (see the list above).

Reading choices.
* single case `k = 1`, `t = 0`; the upper band edge is `dν + C_P` (PR l.44 trimmed edge).
* `μ = .05` affects `Mset`, `active`, `SepOKQ`; `B = ⌊.03ν⌋` affects `v0`, `pass9`.
* `claimQ_eq5quad` is stated with its saving `c1` chosen BEFORE the regime (PR l.70 "Fix this
  margin before the grid refinement and the coordinate hierarchy"); the harmonic `m ≤ G_h` of the
  arc majorant and `b'l` are folded into one multiplier `v`, `|v| ≤ X^{.002}`, and the tent
  indices into `n`, `|n_α| ≤ X^{.002}` (PR truncates at `X^{.001}`; `G_h ≤ X^{η₁/2}`).
* all other reading choices of IntSkeleton (bands as data, schedules `SchedOK`, `cpow` pattern,
  `term` on `[X, 2X)`) are kept.

GAP notes (python3 -I checks, 16 Dec 2026).
-- GAP (PR l.70, magnitude of the distinguished term): coefficient of `M` (no `x`) is
   `v·2c·b^{a_h-B}`, `a_h/ν ∈ [λ, 3λ] = [.0005,.0015]`, `B/ν = .03`: exponent in
   `[-.0295, -.0285]` before the multiplier; PR states `[-.031, -.02]`; with `|v| ≤ X^{.002}` the
   range is `[-.0295, -.0265] ⊂ [-.031, -.02]`. Consistent.  Competing terms: `n_y 2c b^{a_h+A-p}`
   with `p - a_h - A ≥ 1.8ν - .9ν - .0015ν = .8985ν` (PR: `≥ .89ν`), and `n_0 c' b^{a_h-p}` with
   `p - a_h ≥ 1.798ν`: both `≤ X^{-.89}`. W contributes only `M²` (all active slots have `r = 2`).
-- GAP (INT (5) at d = 2): literally false (phase `≡ 0`), see above; replaced, not used.
-- GAP (active slots at d = 2): only `(r,j) = (2,0)`, `D = p_h - 2a_h`, normalized
   `2λl - 2a0 - λσ/m^k`, active iff in `(0, .1)`; `φ` independent of `x` so (4)'s `x`-average is
   trivial and the saving comes from `M` alone: coefficient of `M²` in `[X^{-.1+c0}, X^{-c0+ζ}]`,
   `M`-length `X^{.05}`, so `X^{.1}` times it is `≥ X^{c0}`. Consistent.
-- check (guards, d = 2): `2A = 2⌊.9ν⌋ ≥ 1.79ν` for `ν ≥ 200`; top `2ν + C_P`. Consistent.
-/

open Finset Polynomial
open scoped Classical

namespace H4.IntQ

open H4.Int (Prm Bands lam Aex Dl lmax HaightOK CPOK BandsOK Ctx Sched cubeCarry ForBands)

noncomputable section

/-! ## d = 2 parameters (PR l.32) -/

/-- `μ = .05` for `d = 2`. -/
def muQ : ℝ := 0.05
/-- `B = ⌊.03ν⌋` for `d = 2`. -/
def BexQ (ν : ℕ) : ℕ := ⌊(0.03 : ℝ) * ν⌋₊

/-- INT §2 last ¶ with PR's `μ`: normalized slot values avoid `0` and `d - r - j + rμ`. -/
def SepOKQ (d m : ℕ) (E : Finset ℕ) (a0 c0 : ℝ) (l' : ℕ) : Prop :=
  ∀ k, l' ≤ k → ∀ r j : ℕ, 2 ≤ r → r + j ≤ d → ∀ l : ℤ, 0 ≤ l → l ≤ lmax d →
    ∀ σ ∈ H4.nfold (H4.digitSet m E k) r,
      c0 ≤ |2 * lam d * l - r * a0 - 0.9 * j - lam d * σ / (m : ℝ) ^ k| ∧
      c0 ≤ |2 * lam d * l - r * a0 - 0.9 * j - lam d * σ / (m : ℝ) ^ k
              - ((d : ℝ) - r - j + r * muQ)|

/-! ## d = 2 versions of the `mu`/`Bex`-dependent context objects -/

namespace C2

variable (ct : Ctx)

def B : ℕ := BexQ ct.ν

/-- `M` uniform on the integers of `[X^μ, 2X^μ]`, `μ = .05`. -/
def Mset : Finset ℕ := Finset.Icc ⌈ct.Xr ^ muQ⌉₊ ⌊2 * ct.Xr ^ muQ⌋₊

/-- active triples: `0 < D < (s + rμ)ν`. -/
def active : Finset (ℕ × ℕ × ℤ) :=
  ct.slots.filter fun τ =>
    0 < τ.2.2 ∧ (τ.2.2 : ℝ) < ((ct.d : ℝ) - τ.1 - τ.2.1 + τ.1 * muQ) * ct.ν

def W (w : ℝ) (x : ℤ) (M : ℕ) : ℝ := ∏ τ ∈ active ct, ptent (w * ct.sig τ) (ct.phi τ x M)

def Wext (w : ℝ) (x : ℤ) (M : ℕ) : ℝ :=
  if 0 ≤ x ∧ x < 4 * (ct.Xn : ℤ) then W ct w x M else 0

def zeroMode (n : active ct → ℤ) : Prop :=
  ∀ r j : ℕ, (∑ τ : active ct, if τ.1.1 = r ∧ τ.1.2.1 = j then
      (n τ : ℝ) * (ct.b : ℝ) ^ (-τ.1.2.2) else 0) = 0

def Z (w : ℝ) : ℝ :=
  ∑' n : active ct → ℤ, if zeroMode ct n then ∏ τ : active ct, ptentCoeff (w * ct.sig τ.1) (n τ) else 0

def jw (x : ℤ) (M : ℕ) : ℝ := Wext ct 1 x M / Z ct 1 / (4 * (ct.Xn : ℝ) * (Mset ct).card)

def model (γ : ℝ) (Rp : ℝ[X]) (a a' : ℕ) : ℝ :=
  ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ Mset ct,
    jw ct x M * (if (a : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ x ∧ (x : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ a' then 1 else 0) *
      ‖((∏ h : Fin ct.H, (ct.R h : ℂ)) * ct.Y)⁻¹ *
        ∑ u ∈ ct.ubox, ∑ y ∈ Finset.range ct.Y, ct.F γ Rp (ct.pos x M u y)‖

def lawW {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) : ℝ :=
  jw ct x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) *
    ∏ i, (ct.dlaw (s.band i) M (s.hi i) (ct.cornerPos s x M u t t' i) (t i) *
          ct.dlaw (s.band i) M (s.hi i) (ct.cornerPos s x M u t t' i) (t' i))

def term {N : ℕ} (s : Sched ct.H N) (γ : ℝ) (Rp : ℝ[X]) : ℝ :=
  ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ Mset ct, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s,
    ∑ t' ∈ ct.tbox s, lawW ct s x M u t t' * ct.tmean s γ Rp x M u t t'

def lawMass {N : ℕ} (s : Sched ct.H N) : ℝ :=
  ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ Mset ct, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s,
    ∑ t' ∈ ct.tbox s, lawW ct s x M u t t'

def v0 (ℓ : ℝ) : ℕ :=
  ⌈(0.01 : ℝ) * Real.logb ct.b ct.Y⌉₊ +
    (((B ct : ℤ) - ⌈(0.01 : ℝ) * Real.logb ct.b ct.Y⌉₊) % (ct.lexp ℓ : ℤ)).toNat

def endpts (ℓ : ℝ) : Finset ℕ :=
  insert ct.A ((Finset.range (ct.A + 1)).filter fun v =>
    v0 ct ℓ ≤ v ∧ (ct.lexp ℓ ∣ v - v0 ct ℓ))

def pass9 {N : ℕ} (s : Sched ct.H N) (ℓ : ℝ) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ)
    (t t' : Fin N → ℕ) : Prop :=
  let a : (Fin N → Bool) → ℝ := fun ω => (((derivative ct.P).eval (ct.zc s x M u t t' ω) : ℤ) : ℝ)
  let U : ℝ := (ct.b : ℝ) ^ B ct
  let V0 : ℝ := (ct.b : ℝ) ^ v0 ct ℓ
  let Lc : ℤ := (ct.L ℓ : ℤ) ^ 100
  let Yq : ℝ := (ct.Y : ℝ) ^ (-(1 / 4 : ℝ))
  ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ Lc → 1 ≤ |n| → |n| ≤ Lc →
    ∀ v ∈ endpts ct ℓ, ∀ ω : Fin N → Bool,
      Yq ≤ H4.dist1 (n * a ω / (ct.b : ℝ) ^ v) ∧
      Yq ≤ H4.dist1 (l * V0 * a (fun _ => false) / U) ∧
      ((ω = fun _ => false) ∧ (l : ℝ) / U + n / (ct.b : ℝ) ^ v = 0 ∨
        Yq ≤ H4.dist1 (l * a (fun _ => false) / U + n * a ω / (ct.b : ℝ) ^ v))

def failMass {N : ℕ} (s : Sched ct.H N) (ℓ : ℝ) : ℝ :=
  ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ Mset ct, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s,
    ∑ t' ∈ ct.tbox s, if pass9 ct s ℓ x M u t t' then 0 else lawW ct s x M u t t'

theorem Z_nonneg (w : ℝ) : 0 ≤ Z ct w := by
  unfold Z
  refine tsum_nonneg fun n => ?_
  split_ifs
  · exact Finset.prod_nonneg fun τ _ => ptentCoeff_nonneg _ _
  · exact le_rfl

theorem jw_nonneg (x : ℤ) (M : ℕ) : 0 ≤ jw ct x M := by
  unfold jw
  refine div_nonneg (div_nonneg ?_ (Z_nonneg ct 1)) (by positivity)
  unfold Wext
  split_ifs
  · unfold W
    refine Finset.prod_nonneg fun τ _ => ?_
    unfold ptent
    have : 0 ≤ 1 * ct.sig τ := by unfold H4.Int.Ctx.sig H4.Int.Ctx.Xr; positivity
    exact mul_nonneg (inv_nonneg.2 this) (le_max_left _ _)
  · exact le_rfl

theorem lawW_nonneg {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) : 0 ≤ lawW ct s x M u t t' := by
  unfold lawW
  refine mul_nonneg (mul_nonneg (jw_nonneg ct x M) ?_) ?_
  · exact Finset.prod_nonneg fun _ _ => by positivity
  · exact Finset.prod_nonneg fun i _ =>
      mul_nonneg (ct.dlaw_nonneg _ _ _ _ _) (ct.dlaw_nonneg _ _ _ _ _)

end C2

/-! ## The order of choices (INT, with `SepOKQ`) -/

def RegimeQ (b : ℕ) (P : ℤ[X]) (Φ : Prm → Prop) : Prop :=
  ∀ m E, HaightOK P.natDegree m E → ∀ a0 c0 : ℝ, ∀ l' : ℕ,
    lam P.natDegree ≤ a0 → a0 ≤ 2 * lam P.natDegree → 0 < c0 → SepOKQ P.natDegree m E a0 c0 l' →
    ∀ CP, CPOK b P CP →
    ∃ k0 : ℕ, ∀ k, k0 ≤ k → l' ≤ k → ∃ η0 : ℝ, 0 < η0 ∧ ∀ η1 : ℝ, 0 < η1 → η1 < η0 →
      ∃ χ0 : ℝ, 0 < χ0 ∧ ∀ χ : ℝ, 0 < χ → χ < χ0 → Φ ⟨m, E, a0, k, CP, η1, χ⟩

theorem regimeQ_and {b : ℕ} {P : ℤ[X]} {Φ Ψ : Prm → Prop} (h1 : RegimeQ b P Φ)
    (h2 : RegimeQ b P Ψ) : RegimeQ b P (fun pr => Φ pr ∧ Ψ pr) := by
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

theorem regimeQ_mono {b : ℕ} {P : ℤ[X]} {Φ Ψ : Prm → Prop} (h : RegimeQ b P Φ)
    (hm : ∀ pr, Φ pr → Ψ pr) : RegimeQ b P Ψ := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  obtain ⟨k0, hk⟩ := h m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk1 hk2
  refine ⟨η0, hη0, fun η1 h1 h2 => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 h1 h2
  exact ⟨χ0, hχ0, fun χ h3 h4 => hm _ (G χ h3 h4)⟩

theorem regimeQ_pick {b : ℕ} {P : ℤ[X]} {Φ : Prm → Prop} (h : RegimeQ b P Φ) (m : ℕ)
    (E : Finset ℕ) (hE : HaightOK P.natDegree m E) (a0 c0 : ℝ) (l' : ℕ)
    (ha1 : lam P.natDegree ≤ a0) (ha2 : a0 ≤ 2 * lam P.natDegree) (hc0 : 0 < c0)
    (hs : SepOKQ P.natDegree m E a0 c0 l') (CP : ℕ) (hCP : CPOK b P CP) :
    ∃ pr : Prm, Φ pr ∧ HaightOK P.natDegree pr.m pr.E ∧ lam P.natDegree ≤ pr.a0 ∧
      pr.a0 ≤ 2 * lam P.natDegree ∧ CPOK b P pr.CP ∧ 1 ≤ pr.k ∧ 0 < pr.η1 ∧ 0 < pr.χ := by
  obtain ⟨k0, hk⟩ := h m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  obtain ⟨η0, hη0, H⟩ := hk (max k0 (max l' 1)) (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))
  obtain ⟨χ0, hχ0, G⟩ := H (η0 / 2) (half_pos hη0) (by linarith)
  exact ⟨_, G (χ0 / 2) (half_pos hχ0) (by linarith), hE, ha1, ha2, hCP,
    le_trans (le_max_right _ _) (le_max_right _ _), half_pos hη0, half_pos hχ0⟩

/-! ## §2 claims -/

/-- INT §2 last ¶ + PR l.32 at `d = 2` (`μ = .05`). -/
def claimQ_separation_exists : Prop :=
  ∀ (d : ℕ), d = 2 → ∀ (m : ℕ) (E : Finset ℕ), HaightOK d m E →
    ∃ a0 : ℝ, lam d ≤ a0 ∧ a0 ≤ 2 * lam d ∧ ∃ c0 : ℝ, 0 < c0 ∧ ∃ l' : ℕ, SepOKQ d m E a0 c0 l'

/-- INT §2 ¶3 at `d = 2` (band edges `2A` to `2ν + C_P`). -/
def claimQ_bands_exist : Prop :=
  ∀ (b : ℕ) (_ : 2 ≤ b) (P : ℤ[X]) (_ : P.natDegree = 2) (pr : Prm),
    HaightOK P.natDegree pr.m pr.E → lam P.natDegree ≤ pr.a0 → pr.a0 ≤ 2 * lam P.natDegree →
    1 ≤ pr.k →
    ∃ ν1 : ℕ, ∃ bands : ℕ → Bands, ∀ ν, ν1 ≤ ν → BandsOK P pr ν (bands ν)

/-! ## §4–§5 claims (inputs of sampling, high bands, eq9) -/

/-- INT eq. (4) at `d = 2`, for `W` and `W⁺`, with `Z⁺ ≤ Z`, `Z ≥ 1`. -/
def claimQ_eq4 : Prop :=
  ∀ (b : ℕ) (_ : 2 ≤ b) (P : ℤ[X]) (_ : P.natDegree = 2) (_ : 0 < P.leadingCoeff),
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => ∃ c1 : ℝ, 0 < c1 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        (∀ w ∈ ({1, 4} : Finset ℝ),
          ((4 * (cts ν).Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * (cts ν).Xn),
            (((C2.Mset (cts ν)).card : ℝ)⁻¹ * ∑ M ∈ C2.Mset (cts ν), C2.W (cts ν) w x M
              - C2.Z (cts ν) w) ^ 2
          ≤ C * ((b : ℝ) ^ ν) ^ (-c1)) ∧
        C2.Z (cts ν) 4 ≤ C2.Z (cts ν) 1 ∧ 1 ≤ C2.Z (cts ν) 1))

/-- PR "Quadratics" l.66–70: the replacement of INT (5) at `d = 2`.  For every band `h`, word
top `p ∈ [2A, 2ν + C_P]`, earlier coordinates `u_i < R_i` (`i < h`, corner
`c = x + ∑_{i<h} q_i u_i`), nonzero multiplier `v` (= harmonic × `b'l`) and tent indices `n_α`
(`α ∈ monos h`), the `W/Z`-mean of `e(v·2c·q_h/b^B + ∑_α n_α f_α)` saves `X^{-c1}`, with `c1`
fixed before the regime.  (Distinguished monomial: `M` with no `x`.) -/
def claimQ_eq5quad : Prop :=
  ∀ (b : ℕ) (_ : 2 ≤ b) (P : ℤ[X]) (_ : P.natDegree = 2) (_ : 0 < P.leadingCoeff),
    ∃ c1 : ℝ, 0 < c1 ∧
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ h : Fin (cts ν).H, ∀ p : ℕ, 2 * (cts ν).A ≤ p →
        p ≤ 2 * ν + pr.CP →
        ∀ v : ℤ, v ≠ 0 → (|v| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (0.002 : ℝ) →
        ∀ n : (Fin (cts ν).H → ℕ) × ℕ → ℤ,
          (∀ α, (|n α| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (0.002 : ℝ)) →
        ∀ u : Fin (cts ν).H → ℕ, (∀ i, u i < (cts ν).R i) →
        ‖∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ C2.Mset (cts ν), (C2.jw (cts ν) x M : ℂ) *
            Spec.e ((v : ℝ) * 2 * (P.leadingCoeff : ℝ) * ((cts ν).q h M : ℝ) / (b : ℝ) ^ C2.B (cts ν)
              + ∑ α ∈ (cts ν).monos h, (n α : ℝ) * (cts ν).fco h M p
                  ((x : ℤ) + ∑ i : Fin (cts ν).H, (if i < h then (cts ν).q i M * (u i : ℤ) else 0)) α)‖
          ≤ C * ((b : ℝ) ^ ν) ^ (-c1)))

/-- INT §5 ¶1 at `d = 2`: mass `1 + O(X^{-c})`, `x`-marginal `O(X^{-c})`-close to uniform. -/
def claimQ_mass : Prop :=
  ∀ (b : ℕ) (_ : 2 ≤ b) (P : ℤ[X]) (_ : P.natDegree = 2) (_ : 0 < P.leadingCoeff),
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        |∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ C2.Mset (cts ν), C2.jw (cts ν) x M - 1|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c) ∧
        ∑ x ∈ Finset.range (4 * (cts ν).Xn),
            |∑ M ∈ C2.Mset (cts ν), C2.jw (cts ν) x M - ((4 * (cts ν).Xn : ℕ) : ℝ)⁻¹|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-- INT §5 stability at `d = 2`. -/
def claimQ_stability : Prop :=
  ∀ (b : ℕ) (_ : 2 ≤ b) (P : ℤ[X]) (_ : P.natDegree = 2) (_ : 0 < P.leadingCoeff),
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => ∃ c2 : ℝ, 0 < c2 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ (u : Fin (cts ν).H → ℕ → ℤ) (y : ℕ → ℤ),
        (∀ h M, (|u h M| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        (∀ M, (|y M| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        ∑ x ∈ Finset.Ico (-((cts ν).Xn : ℤ)) (5 * (cts ν).Xn), ∑ M ∈ C2.Mset (cts ν),
          |C2.Wext (cts ν) 1 (x + ∑ h : Fin (cts ν).H, (cts ν).q h M * u h M + ((cts ν).Q : ℤ) * y M) M
            - C2.Wext (cts ν) 1 x M| / C2.Z (cts ν) 1 / (4 * ((cts ν).Xn : ℝ) * (C2.Mset (cts ν)).card)
          ≤ C * ((b : ℝ) ^ ν) ^ (-c2)))

/-- INT eq. (6) at `d = 2`. -/
def claimQ_eq6 : Prop :=
  ∀ (b : ℕ) (_ : 2 ≤ b) (P : ℤ[X]) (_ : P.natDegree = 2) (_ : 0 < P.leadingCoeff),
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ x : ℤ, 0 ≤ x → x < 4 * ((cts ν).Xn : ℤ) → ∀ M ∈ C2.Mset (cts ν), C2.W (cts ν) 1 x M ≠ 0 →
      ∀ h : Fin (cts ν).H, ∀ (u : Fin (cts ν).H → ℤ) (y : ℤ),
        (∀ i, (|u i| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        (|y| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10) →
        let z : ℤ := x + ∑ i : Fin (cts ν).H, (if i = h then 0 else (cts ν).q i M * u i)
          + ((cts ν).Q : ℤ) * y
        H4.dist1 (((P.eval (z + (cts ν).q h M * u h) - P.eval z
            - (cts ν).q h M * u h * (derivative P).eval z : ℤ) : ℝ) / (b : ℝ) ^ ((cts ν).bd.p h))
          ≤ ((b : ℝ) ^ ν) ^ (-(15 * (cts ν).Δ))))

/-! ## §6 claims -/

/-- INT §6 ¶3 guards at `d = 2` (PR l.44 with `k = 1`). -/
def claimQ_guard : Prop :=
  ∀ (b : ℕ) (_ : 2 ≤ b) (P : ℤ[X]) (_ : P.natDegree = 2) (_ : 0 < P.leadingCoeff),
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 →
      c4 < c40 → ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ l : ℕ, (1.79 : ℝ) * ν ≤ l →
          (l : ℝ) + (cts ν).wd ((cts ν).H - 1) ≤ P.natDegree * ν + pr.CP →
          ∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ C2.Mset (cts ν), C2.jw (cts ν) x M *
            ((((cts ν).ubox ×ˢ Finset.range (cts ν).Y).filter (fun uy =>
              H4.dist1 (((P.eval ((cts ν).pos x M uy.1 uy.2) : ℤ) : ℝ) / (b : ℝ) ^ l)
                ≤ ((b : ℝ) ^ ν) ^ (-c4))).card : ℝ) /
              ((∏ h : Fin (cts ν).H, ((cts ν).R h : ℝ)) * (cts ν).Y)
          ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-- INT §6 ¶5 one differencing step at `d = 2`. -/
def claimQ_cauchy_step : Prop :=
  ∀ (b : ℕ) (_ : 2 ≤ b) (P : ℤ[X]) (_ : P.natDegree = 2) (_ : 0 < P.leadingCoeff),
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 →
      c4 < c40 → ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ x : ℤ, 0 ≤ x → x < 4 * ((cts ν).Xn : ℤ) → ∀ M ∈ C2.Mset (cts ν), C2.W (cts ν) 1 x M ≠ 0 →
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
        (∀ α ∈ (cts ν).monos hh, H4.dist1 ((cts ν).fco hh M hi c α * Δt) ≤ 2 * (cts ν).dco hh α) →
        ((b : ℝ) ^ ν) ^ (-c4) < H4.dist1 (((P.eval n : ℤ) : ℝ) / (b : ℝ) ^ lo) →
        H4.word b lo hi (P.eval (n + (cts ν).q hh M * Δt)) = H4.word b lo hi (P.eval n)))

/-- INT eq. (1) → model (§6 ¶2) at `d = 2`. USED by the assembly. -/
def claimQ_sampling : Prop :=
  ∀ (b : ℕ) (_ : 2 ≤ b) (P : ℤ[X]) (_ : P.natDegree = 2) (_ : 0 < P.leadingCoeff)
    (γ : ℝ) (_ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ),
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
        ∀ Rp : ℝ[X], Rp.natDegree ≤ D →
          ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + Rp.eval (n : ℝ))‖
            ≤ 4 * (b : ℝ) ^ ν * C2.model (cts ν) γ Rp a a' + C * ((b : ℝ) ^ ν) ^ (1 - c)))

/-- INT §6 end at `d = 2`. USED by the assembly. -/
def claimQ_high_bands_deleted : Prop :=
  ∀ (b : ℕ) (_ : 2 ≤ b) (P : ℤ[X]) (_ : P.natDegree = 2) (_ : 0 < P.leadingCoeff)
    (γ : ℝ) (_ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ),
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => ∃ p : ℕ, 1 ≤ p ∧ ∃ Nmax : ℕ,
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν → ∀ Rp : ℝ[X], Rp.natDegree ≤ D →
          ∃ N ≤ Nmax, ∃ s : Sched (cts ν).H N, (cts ν).SchedOK s ∧
            (C2.model (cts ν) γ Rp a a') ^ p
              ≤ C * C2.term (cts ν) s γ Rp + C * ((b : ℝ) ^ ν) ^ (-c)))

/-! ## §7–§8 claims -/

/-- INT eq. (9) at `d = 2` (`B = ⌊.03ν⌋`; mixed tests via PR "Quadratics"). USED. -/
def claimQ_eq9 : Prop :=
  ∀ (b : ℕ) (_ : 2 ≤ b) (P : ℤ[X]) (_ : P.natDegree = 2) (_ : 0 < P.leadingCoeff)
    (γ : ℝ) (_ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z),
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
          C2.failMass (cts ν) s ℓ ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-- INT §8 ¶1–3 at `d = 2` (unchanged in substance). USED. -/
def claimQ_block_deletion : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (_ : P.natDegree = 2) (_ : 0 < P.leadingCoeff)
    (γ : ℝ) (_ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ),
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∃ Kmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ Rp : ℝ[X], Rp.natDegree ≤ D → ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N,
        (cts ν).SchedOK s →
        ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ C2.Mset (cts ν), ∀ u ∈ (cts ν).ubox,
        ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, C2.pass9 (cts ν) s ℓ x M u t t' →
          ∃ K', 1 ≤ K' ∧ K' ≤ Kmax ∧
            ((cts ν).tmean s γ Rp x M u t t') ^ (2 ^ K')
              ≤ C * ((cts ν).L ℓ : ℝ) ^ ((K' : ℝ) * ρ) *
                  ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
                    cubeCarry b hb γ ((cts ν).lexp ℓ) K' (fun ω => (κ ω : ℕ))
                + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- the sampling law on `x ∈ [X, 2X)` has mass `≤ 2` (d = 2). USED. -/
def claimQ_law_mass : Prop :=
  ∀ (b : ℕ) (_ : 2 ≤ b) (P : ℤ[X]) (_ : P.natDegree = 2) (_ : 0 < P.leadingCoeff),
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => ∀ Nmax : ℕ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s → C2.lawMass (cts ν) s ≤ 2))

/-! ## Proved: `L` growth (copy of INT's proof) -/

/-- `L = b^{⌊ℓ log_b Y⌋}` is at least a fixed power of `X` (degree-free statement). -/
def claimQ_L_growth : Prop :=
  ∀ (b : ℕ) (_ : 2 ≤ b) (P : ℤ[X]) (_ : P.natDegree = 2),
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => ∀ ℓ : ℝ, 0 < ℓ → ∃ θ : ℝ, 0 < θ ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ((b : ℝ) ^ ν) ^ θ ≤ ((cts ν).L ℓ : ℝ)))

theorem claimQ_L_growth_holds : claimQ_L_growth := by
  intro b hb P hd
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
    calc χm ^ (2 * Hmax) ≤ χm ^ (2 * (bands ν).H) :=
          H4.Int.pow_le_of_le_one' hχm0.le hχm1 (by omega)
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
  simpa [H4.Int.Ctx.L, H4.Int.Ctx.lexp, H4.Int.Ctx.Y, H4.Int.Ctx.R, H4.Int.Ctx.η,
    H4.Int.Ctx.H, H4.Int.Ctx.Xr, hpr] using hgoal

/-! ## Proved: the low word (copy of INT's `claim_low_word` proof) -/

def claimQ_low_word : Prop :=
  ∀ (b : ℕ) (_ : 2 ≤ b) (P : ℤ[X]) (_ : P.natDegree = 2) (_ : 0 < P.leadingCoeff)
    (γ : ℝ) (_ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ),
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ,
      0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Rp : ℝ[X], Rp.natDegree ≤ D →
        ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
          C2.term (cts ν) s γ Rp ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

theorem claimQ_low_word_of (h9c : claimQ_eq9) (hbdc : claimQ_block_deletion)
    (hlmc : claimQ_law_mass) : claimQ_low_word := by
  intro b hb P hd hlead γ hγ D
  refine regimeQ_mono (regimeQ_and (h9c b hb P hd hlead γ hγ)
    (regimeQ_and (hbdc b hb P hd hlead γ hγ D)
      (regimeQ_and (hlmc b hb P hd hlead) (claimQ_L_growth_holds b hb P hd)))) ?_
  rintro pr ⟨h9, hbd, hlm, hLg⟩ ν1 bands hbands Nmax
  obtain ⟨ℓ0, hℓ0, H9⟩ := h9 ν1 bands hbands
  obtain ⟨ℓ1, hℓ1, HB⟩ := hbd ν1 bands hbands
  have hℓpos : 0 < min ℓ0 ℓ1 / 2 := half_pos (lt_min hℓ0 hℓ1)
  have hℓ0' : min ℓ0 ℓ1 / 2 < ℓ0 := by have := min_le_left ℓ0 ℓ1; linarith
  have hℓ1' : min ℓ0 ℓ1 / 2 < ℓ1 := by have := min_le_right ℓ0 ℓ1; linarith
  set ℓ := min ℓ0 ℓ1 / 2 with hℓ
  obtain ⟨c9, hc9, C9, hC9, ν9, H9'⟩ := H9 ℓ hℓpos hℓ0' Nmax
  obtain ⟨Kmax, HB'⟩ := HB ℓ hℓpos hℓ1' Nmax
  obtain ⟨c5, hc5, C5, hC5, HT⟩ := H4.Int.terminal_uniform b hb γ hγ Kmax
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
  have hLr : X ^ θ ≤ (ct.L ℓ : ℝ) := HL ν hνL
  have hXθ : 0 < X ^ θ := by positivity
  have hLr1 : 1 ≤ (ct.L ℓ : ℝ) := le_trans (Real.one_le_rpow hX hθ.le) hLr
  have hLpos : 0 < (ct.L ℓ : ℝ) := by linarith
  have hLb : (ct.L ℓ : ℝ) = (b : ℝ) ^ (ct.lexp ℓ) := by unfold H4.Int.Ctx.L; push_cast; rfl
  have hpass : ∀ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∀ M ∈ C2.Mset ct, ∀ u ∈ ct.ubox,
      ∀ t ∈ ct.tbox s, ∀ t' ∈ ct.tbox s, C2.pass9 ct s ℓ x M u t t' →
        ct.tmean s γ Rp x M u t t' ≤ ε' := by
    intro x hx M hM u hu t ht t' ht' hp
    obtain ⟨K', hK1, hK2, hbd'⟩ := HB'' ν hνB Rp hRp N hN s hs x hx M hM u hu t ht t' ht' hp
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
      (H4.Int.pow_le_of_le_one' ht0 ht1 (Nat.pow_le_pow_right (by norm_num) hK2)).trans htm
    have hroot := Real.pow_rpow_inv_natCast ht0 (by positivity : (2 ^ Kmax : ℕ) ≠ 0)
    rw [← hroot]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast htm') hq0.le
  have hterm : C2.term ct s γ Rp ≤ C2.failMass ct s ℓ + ε' * C2.lawMass ct s := by
    have hle : C2.term ct s γ Rp ≤ ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ C2.Mset ct,
        ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
          ((if C2.pass9 ct s ℓ x M u t t' then 0 else C2.lawW ct s x M u t t')
            + ε' * C2.lawW ct s x M u t t') := by
      unfold C2.term
      gcongr with x hx M hM u hu t ht t' ht'
      have hw := C2.lawW_nonneg ct s x M u t t'
      have h1 := ct.tmean_le_one s γ Rp x M u t t'
      split_ifs with hp
      · have := hpass x hx M hM u hu t ht t' ht' hp
        nlinarith
      · nlinarith
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hle
    unfold C2.failMass C2.lawMass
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

/-! ## Assembly -/

/-- **The integer theorem in degree 2 from the claims** (conclusion = that of
`H4.Spec.integers`). -/
theorem integers_quadratic_from_claims
    (hSep : claimQ_separation_exists) (hBands : claimQ_bands_exist)
    (hSamp : claimQ_sampling) (hHigh : claimQ_high_bands_deleted)
    (h9 : claimQ_eq9) (hBlock : claimQ_block_deletion) (hLaw : claimQ_law_mass)
    (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν →
      ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * ((b : ℝ) ^ ν) ^ (1 - c) := by
  obtain ⟨m, E, hE⟩ := H4.Int.claim_haight_exists P.natDegree (by omega)
  obtain ⟨a0, ha1, ha2, c0, hc0, l', hs⟩ := hSep P.natDegree hd m E hE
  obtain ⟨CP, hCP⟩ := H4.Int.claim_CP_exists b hb P
  have hreg := regimeQ_and (hSamp b hb P hd hlead γ hγ D)
    (regimeQ_and (hHigh b hb P hd hlead γ hγ D)
      (claimQ_low_word_of h9 hBlock hLaw b hb P hd hlead γ hγ D))
  obtain ⟨pr, ⟨hS, hH, hL⟩, hE', ha1', ha2', -, hk, -, -⟩ :=
    regimeQ_pick hreg m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  obtain ⟨ν1, bands, hbands⟩ := hBands b hb P hd pr hE' ha1' ha2' hk
  obtain ⟨c1, hc1, C1, hC1, ν01, hS'⟩ := hS ν1 bands hbands
  obtain ⟨p, hp, Nmax, c2, hc2, C2', hC2, ν02, hH'⟩ := hH ν1 bands hbands
  obtain ⟨c3, hc3, C3, hC3, ν03, hL'⟩ := hL ν1 bands hbands Nmax
  have hc' : 0 < min c2 c3 := lt_min hc2 hc3
  refine ⟨min c1 (min c2 c3 / p), lt_min hc1 (div_pos hc' (by exact_mod_cast hp)),
    4 * (C2' * C3 + C2') ^ ((p : ℝ)⁻¹) + C1, max ν01 (max ν02 ν03), ?_⟩
  intro ν hν a a' ha ha' R hR
  have hν1 : ν01 ≤ ν := le_trans (le_max_left _ _) hν
  have hν2 : ν02 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν3 : ν03 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  have hX : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have h1 := hS' ν hν1 a a' ha ha' R hR
  obtain ⟨N, hN, s, hs, h2⟩ := hH' ν hν2 a a' ha ha' R hR
  have h3 := hL' ν hν3 R hR N hN s hs
  have h2' : (C2.model (⟨b, P, pr, ν, bands ν⟩ : Ctx) γ R a a') ^ p
      ≤ (C2' * C3 + C2') * ((b : ℝ) ^ ν) ^ (-(min c2 c3)) := by
    have e3 : ((b : ℝ) ^ ν) ^ (-c3) ≤ ((b : ℝ) ^ ν) ^ (-(min c2 c3)) :=
      Real.rpow_le_rpow_of_exponent_le hX (by have := min_le_right c2 c3; linarith)
    have e2 : ((b : ℝ) ^ ν) ^ (-c2) ≤ ((b : ℝ) ^ ν) ^ (-(min c2 c3)) :=
      Real.rpow_le_rpow_of_exponent_le hX (by have := min_le_left c2 c3; linarith)
    have := mul_le_mul_of_nonneg_left h3 hC2
    have := mul_le_mul_of_nonneg_left e3 (mul_nonneg hC2 hC3)
    have := mul_le_mul_of_nonneg_left e2 hC2
    nlinarith
  exact H4.Int.final_bound _ _ _ C1 c1 _ _ p hX hp hC1 (by positivity) h1 h2'

end

end H4.IntQ

#print axioms H4.IntQ.integers_quadratic_from_claims
