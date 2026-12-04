import DigitSums.D5EveryGRH2
import DigitSums.D8Coverage
import DigitSums.FewRunsTransfer

/-!
# D8 §4: Theorem R^poly (`thm:wg14-poly`), the statement, the published inputs, and the reductions

Paper: `notes/round4-2026-11-25/papers-staging/D8-central-without-note/central_without_the_note.tex`,
Section `sec:few` ("Few transitions"), Subsection `sec:wg14-poly`, Theorem `thm:wg14-poly`.

Notation (as in the paper): `n` has `L` binary digits (`D8Coverage.InRange n L`),
`D(m) = s(m) - s(n-m)` (`D5TheoremG.Dz`), `T(n)` the number of transitions in `[0, L-1)`
(`D8Coverage.Ttot n L`), `Z(n)` the number of odd `m ≤ n-1` with `D(m) = 0`
(`D5EveryGRH.Nodd n`), `Σ_{m ≤ n-1} Λ(m) 1[D(m)=0]` (`D5TheoremJ.Jsum n`),
`S(α) = Σ_{m ≤ n-1} Λ(m) e(α D(m))` (`DigitSums.Sn`), `M(α) = 2 Σ_{m ≤ n-1 odd} e(α D(m))`
(`D5EveryGRH.Sodd`).

Part A. The published inputs of the section that are not already in the repository, as named
`Prop`s quoting the source: `P6` ([MTW, Prop. 4.6] with `k = 2`, with the Gowers `U²[N]` norm,
the Siegel zero of level `w` of [MTW, Def. 4.3] and `Λ̃_W`), `FL` ([IK, Lemma 6.3], the
fundamental lemma of the sieve in dimension 1), `P7` (Mertens' third theorem in the form used:
`W/φ(W) ≤ 2 log w` for `w ≥ w₀`; Mathlib has no Mertens theorem, so it is an input). P1 is
`DigitSums.P1` (`FewRunsTransfer.lean`); P5 (`ψ(x) ≤ 1.04 x`) is `D1Main.P5` (`Inputs.lean`) — the
reductions proved here use neither P5 nor RS: the prime powers are removed with Mathlib's
`Chebyshev.psi_sub_theta_le` (`ψ(x) - θ(x) ≤ 2 √x log x`), in place of the paper's
"prime powers contribute at most `2^{L/2} L^2`".

Part B. The statement of Theorem R^poly as printed (`TheoremRpoly κ`: the asymptotic formula
`RpolyAsymp κ` and the second part `RpolySecond κ` with its "in particular" clause), and the
reductions, all Lean-checked:
* `Z_lower` — `Z(n) ≥ 2^L/(36√L)` for `L ≥ 2` and `n` outside the two families, with no condition
  on `T(n)` (from `D5EveryGRH2.oddCount`, the carry-class count, which gives `2^L/(32√L)`;
  this is the route of Remark `rem:wg14-Zprime`, not Lemma `lem:wg14-Z`).
* `second_of_asymp` — the second part of the theorem (`2^L/(19√L)` and `n/(14 L^{3/2})`)
  from the asymptotic formula with `A = 1`.
* `asymp_of_pointwise` — the asymptotic formula from the pointwise bound
  `|S(α) - M(α)| ≤ C 2^L L^{-A-1}` for every `α` (the last sentence of the proof: "it suffices to
  show …"), through `∫_{-1/2}^{1/2} (S - M) = Σ Λ 1[D=0] - 2 Z(n)`.
* `pointwise_of_bands` — the pointwise bound from the two frequency ranges `‖2α‖ ≥ η` and
  `‖2α‖ < η` of the proof, with the paper's `η`.
* `thmRpoly_of_bands`, `thmRpoly_of_inputs` — `D8Coverage.ThmRpoly κ` (the Row 1 input) and
  `TheoremRpoly κ` from the two band bounds, with `κ = min(c₂/20, 1/4)`.

What is NOT formalized: the two band bounds themselves (`LargeFreqBound`, `SmallFreqBound`), i.e.
Lemmas `lem:wg14-W`, `lem:wg14-F`, `lem:wg14-dec`, `lem:wg14-dec0`, `lem:wg14-sup` and the two analytic
paragraphs of the proof. The identity `eq:wg14-D` is proved (`eqD`, Part C). The unformalized steps are named hypotheses here, stated
with the constants of P1 (`c₁`, `K₁`) and P6 (`c₂`), so that the final theorem
`thmRpoly_of_inputs` reads: P1 → P6 → FL → P7 → (the two band bounds for these constants) →
`∃ κ > 0, ThmRpoly κ`.
-/

set_option autoImplicit false

namespace DigitSums.D8TheoremRpoly

open Finset Real ArithmeticFunction DigitSums Chebyshev
open DigitSums.D5TheoremG DigitSums.D5TheoremJ DigitSums.D5EveryGRH
open DigitSums.D8Coverage (InRange NonExc Ttot ThmRpoly)

/-! ## Part A: the published inputs P6, FL, P7 -/

/-- The fourth power of the Gowers norm `‖f‖_{Ũ²(ℤ)}` of `f 1_{[1,N]}`:
`Σ_{x, h₁, h₂ ∈ ℤ} g(x) ḡ(x+h₁) ḡ(x+h₂) g(x+h₁+h₂)` with `g = f 1_{[1,N]}`. Every non-zero term
has `x, x+h₁, x+h₂ ∈ [1, N]`, so the sum is over `x ∈ [1, N]`, `h₁, h₂ ∈ [1-N, N-1]`. -/
noncomputable def U2pow4 (N : ℕ) (f : ℤ → ℂ) : ℂ :=
  let g : ℤ → ℂ := fun x => if 1 ≤ x ∧ x ≤ N then f x else 0
  ∑ x ∈ Icc (1 : ℤ) N, ∑ h₁ ∈ Icc (1 - (N : ℤ)) (N - 1), ∑ h₂ ∈ Icc (1 - (N : ℤ)) (N - 1),
    g x * (starRingEnd ℂ) (g (x + h₁)) * (starRingEnd ℂ) (g (x + h₂)) * g (x + h₁ + h₂)

/-- `‖f‖_{U²[N]} = ‖f 1_{[1,N]}‖_{Ũ²(ℤ)} / ‖1_{[1,N]}‖_{Ũ²(ℤ)}` ([MTW], as quoted in D8 §4, P6).
The fourth power `U2pow4` is a non-negative real (it is `∫ |ĝ|⁴`); its real part is used. -/
noncomputable def U2norm (N : ℕ) (f : ℤ → ℂ) : ℝ :=
  (U2pow4 N f).re ^ ((1 : ℝ) / 4) / (U2pow4 N (fun _ => 1)).re ^ ((1 : ℝ) / 4)

/-- `W = ∏_{p ≤ w} p` (`primorial ⌊w⌋`). -/
noncomputable def Wof (w : ℝ) : ℕ := primorial ⌊w⌋₊

/-- **Siegel zero of level `w`** ([MTW, Def. 4.3], as quoted in D8 §4): `χ̃` is a primitive
Dirichlet character of conductor `q ≤ w` and `L(β̃, χ̃) = 0` with `β̃ ≥ 1 - 1/(1000 log w)`
(and `β̃ < 1`). -/
def IsSiegelZero (w : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (β : ℝ) : Prop :=
  1 ≤ q ∧ (q : ℝ) ≤ w ∧ χ.IsPrimitive ∧ 1 - 1 / (1000 * Real.log w) ≤ β ∧ β < 1 ∧
    DirichletCharacter.LFunction χ (β : ℂ) = 0

/-- `Λ̃_W(m) = (W/φ(W)) 1_{(m,W)=1} (1 - χ̃(m) m^{β̃-1})` (with a Siegel zero `(β̃, χ̃)` of
level `w`), on the integers `m ≥ 1` (`0` for `m ≤ 0`). -/
noncomputable def LamTildeSiegel (w : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) (β : ℝ) (m : ℤ) : ℂ :=
  if 1 ≤ m then
    ((Wof w : ℝ) / (Nat.totient (Wof w) : ℝ) : ℂ) *
      (if Nat.Coprime m.toNat (Wof w) then 1 - χ (m.toNat : ZMod q) * ((m.toNat : ℝ) ^ (β - 1) : ℝ)
        else 0)
  else 0

/-- `Λ̃_W(m) = (W/φ(W)) 1_{(m,W)=1}` when there is no Siegel zero of level `w` ("the term with
`χ̃` is absent"). -/
noncomputable def LamTilde0 (w : ℝ) (m : ℤ) : ℂ :=
  if 1 ≤ m then
    ((Wof w : ℝ) / (Nat.totient (Wof w) : ℝ) : ℂ) * (if Nat.Coprime m.toNat (Wof w) then 1 else 0)
  else 0

/-- `Λ` on `ℤ` (`0` for `m ≤ 0`). -/
noncomputable def LamZ (m : ℤ) : ℂ := if 1 ≤ m then (Λ m.toNat : ℂ) else 0

/-- **P6 with the constants `c₂`, `C₆`** ([MTW, Prop. 4.6] with `k = 2`, as quoted in D8 §4):
for `N ≥ 3` and `exp((log log N)^{1/c₂}) ≤ w ≤ exp((log N)^{1/10})`,
`‖Λ - Λ̃_W‖_{U²[N]} ≤ C₆ exp(-(log w)^{c₂})`. Stated for every Siegel zero of level `w` (unique
by Landau–Page, as [MTW] note), and for `Λ̃_W` without the Siegel term when there is none. -/
def P6K (c₂ C₆ : ℝ) : Prop :=
  ∀ N : ℕ, 3 ≤ N → ∀ w : ℝ,
    Real.exp (Real.log (Real.log N) ^ (1 / c₂)) ≤ w → w ≤ Real.exp (Real.log N ^ ((1 : ℝ) / 10)) →
    ((∀ q : ℕ, [NeZero q] → ∀ χ : DirichletCharacter ℂ q, ∀ β : ℝ, IsSiegelZero w q χ β →
        U2norm N (fun m => LamZ m - LamTildeSiegel w q χ β m) ≤
          C₆ * Real.exp (-(Real.log w ^ c₂))) ∧
      ((¬ ∃ q : ℕ, ∃ _ : NeZero q, ∃ χ : DirichletCharacter ℂ q, ∃ β : ℝ, IsSiegelZero w q χ β) →
        U2norm N (fun m => LamZ m - LamTilde0 w m) ≤ C₆ * Real.exp (-(Real.log w ^ c₂))))

/-- **P6** ([MTW, Prop. 4.6], `k = 2`): absolute constants `c₂ > 0`, `C₆ ≥ 1`. -/
def P6 : Prop := ∃ c₂ C₆ : ℝ, 0 < c₂ ∧ 1 ≤ C₆ ∧ P6K c₂ C₆

/-- The product of the odd primes `p ≤ w`. -/
noncomputable def Podd (w : ℝ) : ℕ := ∏ p ∈ (Finset.range (⌊w⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ 2), p

/-- `∏_{3 ≤ p ≤ w} (1 - 1/p)`. -/
noncomputable def Vodd (w : ℝ) : ℝ :=
  ∏ p ∈ (Finset.range (⌊w⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ 2), (1 - 1 / (p : ℝ))

/-- `(λ * 1)(k) = Σ_{d ∣ k} λ_d`. -/
def convOne (lam : ℕ → ℝ) (k : ℕ) : ℝ := ∑ d ∈ k.divisors, lam d

/-- **FL with the constant `C₇`** ([IK, Lemma 6.3], the fundamental lemma of the sieve in dimension
1, as quoted in D8 §4): if `P` is the product of the odd primes `p ≤ w`, `s ≥ 10` and `D₁ = w^s`,
there are real `λ^±_d` supported on `d ∣ P` with `d ≤ D₁`, `|λ^±_d| ≤ 1`,
`(λ⁻ * 1)(k) ≤ 1_{k=1} ≤ (λ⁺ * 1)(k)` for `k ∣ P`, and
`Σ_d λ^±_d/d = (1 + θ^± C₇ e^{-s}) ∏_{3 ≤ p ≤ w} (1 - 1/p)` with `|θ^±| ≤ 1`. -/
def FLK (C₇ : ℝ) : Prop :=
  ∀ w : ℝ, 2 ≤ w → ∀ s : ℝ, 10 ≤ s →
    ∃ lp lm : ℕ → ℝ,
      (∀ d, lp d ≠ 0 → d ∣ Podd w ∧ (d : ℝ) ≤ w ^ s) ∧
      (∀ d, lm d ≠ 0 → d ∣ Podd w ∧ (d : ℝ) ≤ w ^ s) ∧
      (∀ d, |lp d| ≤ 1) ∧ (∀ d, |lm d| ≤ 1) ∧
      (∀ k, k ∣ Podd w → convOne lm k ≤ (if k = 1 then 1 else 0) ∧
        (if k = 1 then 1 else 0) ≤ convOne lp k) ∧
      (∃ θp : ℝ, |θp| ≤ 1 ∧
        ∑ d ∈ (Podd w).divisors, lp d / d = (1 + θp * C₇ * Real.exp (-s)) * Vodd w) ∧
      (∃ θm : ℝ, |θm| ≤ 1 ∧
        ∑ d ∈ (Podd w).divisors, lm d / d = (1 + θm * C₇ * Real.exp (-s)) * Vodd w)

/-- **FL**: an absolute constant `C₇`. -/
def FL : Prop := ∃ C₇ : ℝ, 0 ≤ C₇ ∧ FLK C₇

/-- **P7** (Mertens' third theorem, in the form used in D8 §4): there is an absolute `w₀` with
`W/φ(W) ≤ 2 log w` for `w ≥ w₀`, `W = ∏_{p ≤ w} p`. -/
def P7 : Prop :=
  ∃ w₀ : ℝ, ∀ w : ℝ, w₀ ≤ w → (Wof w : ℝ) / (Nat.totient (Wof w) : ℝ) ≤ 2 * Real.log w

/-! ## Part B: the statement and the reductions -/

/-- **Theorem R^poly, first part** (D8 §4, `thm:wg14-poly`): with an absolute constant `C`, for
every `A ≥ 1` there is `L₀(A)` such that for every `n` with `L = L(n) ≥ L₀(A)` and `T(n) ≤ L^κ`,
`|Σ_{m ≤ n-1} Λ(m) 1[D(m)=0] - 2 Z(n)| ≤ C 2^L L^{-A}`. -/
def RpolyAsymp (κ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ A : ℝ, 1 ≤ A → ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L →
    (Ttot n L : ℝ) ≤ (L : ℝ) ^ κ →
    |Jsum n - 2 * (Nodd n : ℝ)| ≤ C * 2 ^ L * (L : ℝ) ^ (-A)

/-- **Theorem R^poly, second part** (D8 §4, `thm:wg14-poly`): for `n` neither `2^k - 1` with
`k` odd nor a power of `4`, `L ≥ L₀(1)` and `T(n) ≤ L^κ`: `Z(n) ≥ 2^L/(36√L)`,
`Σ_{p<n prime, s(p)=s(n-p)} log p ≥ 2^L/(19√L)`, and (in particular) there are at least
`n/(14 L^{3/2})` primes `p < n` with `s(p) = s(n-p)`. -/
def RpolySecond (κ : ℝ) : Prop :=
  ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L → NonExc n → (Ttot n L : ℝ) ≤ (L : ℝ) ^ κ →
    (2 : ℝ) ^ L / (36 * Real.sqrt L) ≤ (Nodd n : ℝ) ∧
    (2 : ℝ) ^ L / (19 * Real.sqrt L) ≤ D8Coverage.primeSum n ∧
    (n : ℝ) / (14 * (L : ℝ) ^ ((3 : ℝ) / 2)) ≤
      (((range n).filter (fun p => p.Prime ∧ s p = s (n - p))).card : ℝ)

/-- **Theorem R^poly** (D8 §4, label `thm:wg14-poly`), as printed, for a given `κ`. -/
def TheoremRpoly (κ : ℝ) : Prop := RpolyAsymp κ ∧ RpolySecond κ

theorem size_eq_of_inRange {n L : ℕ} (h : InRange n L) (hL : 1 ≤ L) : n.size = L := by
  apply le_antisymm
  · exact Nat.size_le.2 h.2
  · have : L - 1 < n.size := Nat.lt_size.2 h.1
    omega

theorem not_pow4_of_nonExc {n L : ℕ} (h : InRange n L) (hL : 2 ≤ L) (hne : NonExc n) :
    ¬ ∃ j, n = 4 ^ j := by
  rintro ⟨j, rfl⟩
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    have : 2 ^ 1 ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := h.1; simp at this; omega
  · exact hne.1 ⟨j, hj, rfl⟩

/-- **`Z(n) ≥ 2^L/(36√L)`** (D8 §4, `thm:wg14-poly`, second part, first claim), for every `n` with
`L ≥ 2` digits outside the two families, with no condition on `T(n)`. Proof: the carry-class count
`D5EveryGRH2.oddCount` (Remark `rem:wg14-Zprime`'s route) gives `2^L/(32√L)`. -/
theorem Z_lower {n L : ℕ} (hL : 2 ≤ L) (h : InRange n L) (hne : NonExc n) :
    (2 : ℝ) ^ L / (32 * Real.sqrt L) ≤ (Nodd n : ℝ) ∧
      (2 : ℝ) ^ L / (36 * Real.sqrt L) ≤ (Nodd n : ℝ) := by
  have hs := size_eq_of_inRange h (by omega)
  have h32 := D5EveryGRH2.oddCount n (by omega) hne.2 (not_pow4_of_nonExc h hL hne)
  rw [hs] at h32
  refine ⟨h32, le_trans ?_ h32⟩
  have hsq : 0 < Real.sqrt L := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < L))
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  linarith

/-- The prime-sum set: `Dz n u = 0` is `s(u) = s(n - u)`. -/
theorem filter_Dz_eq (n : ℕ) : (range n).filter (fun u => u.Prime ∧ Dz n u = 0) =
    (range n).filter (fun p => p.Prime ∧ s p = s (n - p)) := by
  apply filter_congr
  intro u _
  unfold Dz
  constructor
  · rintro ⟨hp, h⟩; exact ⟨hp, by omega⟩
  · rintro ⟨hp, h⟩; exact ⟨hp, by omega⟩

-- the proof is a long chain of real inequalities; it needs more than the default budget
set_option maxHeartbeats 1600000 in
/-- **Theorem R^poly, second part, from the first** (D8 §4, `thm:wg14-poly`, last paragraph of the
proof): the asymptotic formula with `A = 1`, `Z(n) ≥ 2^L/(32√L)` (`Z_lower`) and the removal of
the prime powers (Mathlib's `ψ(x) - θ(x) ≤ 2√x log x`) give `Σ log p ≥ 2^L/(19√L)`; dividing by
`log p < 0.7 L` gives at least `n/(14 L^{3/2})` primes. -/
theorem second_of_asymp {κ : ℝ} (h : RpolyAsymp κ) : RpolySecond κ := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨L₁, hL₁⟩ := hC 1 le_rfl
  have ev : ∀ᶠ L : ℕ in Filter.atTop, L₁ ≤ L ∧ 100 ≤ L ∧
      (L : ℝ) ^ 3 / 2 ^ L < 1 / 250000 ∧ (250 * |C| + 1) ^ 2 ≤ (L : ℝ) :=
    (Filter.eventually_ge_atTop L₁).and ((Filter.eventually_ge_atTop 100).and
      ((eventually_pow_div_two_pow (by norm_num)).and
        (tendsto_natCast_atTop_atTop.eventually_ge_atTop _)))
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 ev
  refine ⟨L₀, fun L hL n hn hne hT => ?_⟩
  obtain ⟨h1, h100, hcube, hbig⟩ := hL₀ L hL
  have hZ := Z_lower (by omega) hn hne
  refine ⟨hZ.2, ?_⟩
  have hA := hL₁ L h1 n hn hT
  have hLr : (100 : ℝ) ≤ L := by exact_mod_cast h100
  set q : ℝ := (2 : ℝ) ^ L with hq
  have hqpos : 0 < q := by positivity
  set sL := Real.sqrt L with hsLdef
  have hsL : 0 < sL := Real.sqrt_pos.2 (by linarith)
  have hsL2 : sL * sL = L := Real.mul_self_sqrt (by linarith)
  have hrp : (L : ℝ) ^ (-(1 : ℝ)) = 1 / L := by rw [Real.rpow_neg_one]; ring
  rw [hrp] at hA
  -- |C| ≤ 0.004 √L
  have hC1 : 250 * |C| + 1 ≤ sL := by
    rw [hsLdef]; apply Real.le_sqrt_of_sq_le hbig
  have hCq : C * q * (1 / L) ≤ 0.004 * q / sL := by
    have : C * q * (1 / L) ≤ |C| * q * (1 / L) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (le_abs_self C) hqpos.le
    refine this.trans ?_
    rw [← hsL2]
    field_simp
    nlinarith [abs_nonneg C]
  -- the prime powers
  have hn2 : (2 : ℝ) ≤ n := by
    have : 2 ^ 1 ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast le_trans this hn.1
  have hnq : (n : ℝ) < q := by rw [hq]; exact_mod_cast hn.2
  have hpp := Chebyshev.psi_sub_theta_le (x := (n : ℝ) - 1) (by linarith)
  set r := Real.sqrt q with hrdef
  have hr : 0 < r := Real.sqrt_pos.2 hqpos
  have hr2 : r * r = q := Real.mul_self_sqrt hqpos.le
  have hsq1 : Real.sqrt ((n : ℝ) - 1) ≤ r := Real.sqrt_le_sqrt (by linarith)
  have hlog1 : Real.log ((n : ℝ) - 1) ≤ L := by
    have h1 : Real.log ((n : ℝ) - 1) ≤ Real.log q := Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log q = L * Real.log 2 := by rw [hq, Real.log_pow]
    have h3 : L * Real.log 2 ≤ L * 1 :=
      mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (by linarith)
    linarith
  have hlog0 : 0 ≤ Real.log ((n : ℝ) - 1) := Real.log_nonneg (by linarith)
  have hpp2 : ψ ((n : ℝ) - 1) - θ ((n : ℝ) - 1) ≤ 2 * r * L := by
    refine hpp.trans ?_
    have := mul_le_mul hsq1 hlog1 hlog0 hr.le
    nlinarith [Real.sqrt_nonneg ((n : ℝ) - 1)]
  have hcube' : 250000 * (L : ℝ) ^ 3 ≤ q := by
    rw [div_lt_iff₀ hqpos] at hcube; linarith
  have hrL : 400 * L * sL ≤ r := by
    by_contra hcon
    push Not at hcon
    have h0 : 0 ≤ r := hr.le
    have : r * r < (400 * L * sL) * (400 * L * sL) := mul_self_lt_mul_self h0 hcon
    have e : (400 * L * sL) * (400 * L * sL) = 160000 * (L : ℝ) ^ 3 := by
      have : (400 * (L : ℝ) * sL) * (400 * L * sL) = 160000 * L * L * (sL * sL) := by ring
      rw [this, hsL2]; ring
    rw [e, hr2] at this
    nlinarith
  have hppq : 2 * r * L ≤ 0.005 * q / sL := by
    rw [le_div_iff₀ hsL, ← hr2]
    nlinarith
  -- assemble
  have hJ := Jsum_le n
  rw [filter_Dz_eq] at hJ
  have hlow : 2 * (Nodd n : ℝ) - C * q * (1 / L) ≤ Jsum n := by
    have := (abs_le.1 hA).1; linarith
  have h16 : q / (16 * sL) ≤ 2 * (Nodd n : ℝ) := by
    have := hZ.1
    have e : q / (16 * sL) = 2 * (q / (32 * sL)) := by field_simp; ring
    rw [e]; linarith
  have hfin : q / (19 * sL) ≤ q / (16 * sL) - 0.004 * q / sL - 0.005 * q / sL := by
    have e : q / (16 * sL) - 0.004 * q / sL - 0.005 * q / sL = (1 / 16 - 0.009) * q / sL := by
      field_simp; ring
    rw [e, div_le_div_iff₀ (by positivity) hsL]
    nlinarith
  have hmain : q / (19 * sL) ≤ D8Coverage.primeSum n := by
    unfold D8Coverage.primeSum
    linarith
  refine ⟨hmain, ?_⟩
  -- the number of primes
  set S := (range n).filter (fun p => p.Prime ∧ s p = s (n - p))
  have hle : ∑ p ∈ S, Real.log p ≤ S.card • Real.log n := by
    apply sum_le_card_nsmul
    intro p hp
    simp only [S, mem_filter, mem_range] at hp
    exact Real.log_le_log (by exact_mod_cast hp.2.1.pos) (by exact_mod_cast hp.1.le)
  rw [nsmul_eq_mul] at hle
  have hnpos : (0 : ℝ) < n := by linarith
  have hlogn : Real.log n ≤ 0.7 * L := by
    have h1 : Real.log n ≤ Real.log q := Real.log_le_log hnpos hnq.le
    have h2 : Real.log q = L * Real.log 2 := by rw [hq, Real.log_pow]
    have h3 : L * Real.log 2 ≤ L * 0.7 :=
      mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (by linarith)
    linarith
  have h32 : (L : ℝ) ^ ((3 : ℝ) / 2) = L * sL := by
    rw [hsLdef, Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
      Real.rpow_add (by linarith), Real.rpow_one]
  rw [h32, div_le_iff₀ (by positivity)]
  have hc0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have key : q / (19 * sL) ≤ S.card * (0.7 * L) :=
    hmain.trans (hle.trans (mul_le_mul_of_nonneg_left hlogn hc0))
  rw [div_le_iff₀ (by positivity)] at key
  nlinarith

/-! ## Part C: the digit side (proved pieces) -/
/-- `C(m) = Σ_{j=1}^{L-1} c_j(m)` with `c_j(m) = 1[(m mod 2^j) > (n mod 2^j)]` (D8 §4, the digit
side). -/
noncomputable def carryC (n L m : ℕ) : ℕ := ((Ico 1 L).filter (fun j => n % 2 ^ j < m % 2 ^ j)).card

theorem cond_iff {n m i : ℕ} (hm : m ≤ n) :
    2 ^ i ≤ m % 2 ^ i + (n - m) % 2 ^ i ↔ n % 2 ^ i < m % 2 ^ i := by
  have hp : 0 < 2 ^ i := by positivity
  have ha := Nat.mod_lt m hp
  have hb := Nat.mod_lt (n - m) hp
  have hn : n % 2 ^ i = (m % 2 ^ i + (n - m) % 2 ^ i) % 2 ^ i := by
    rw [← Nat.add_mod, Nat.add_sub_cancel' hm]
  constructor
  · intro h
    rw [hn, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro h
    by_contra hc
    push Not at hc
    rw [hn, Nat.mod_eq_of_lt hc] at h
    omega

/-- **Identity `eq:wg14-D`** (D8 §4, the digit side): `D(m) = 2 s(m) - s(n) - C(m)`, for every
`m ≤ n < 2^L` (the paper states it for `1 ≤ m ≤ n - 1`). Proof: Kummer's theorem (Mathlib's
`multiplicity_choose`) with `s(m) + s(n-m) = s(n) + v₂(C(n, m))` (`DigitSums.s_add`). -/
theorem eqD {n L m : ℕ} (hL : 1 ≤ L) (hn : n < 2 ^ L) (hm : m ≤ n) :
    (s m : ℤ) - s (n - m) = 2 * s m - s n - carryC n L m := by
  have h1 := s_add m (n - m)
  rw [Nat.add_sub_cancel' hm] at h1
  have hlog : Nat.log 2 n < L := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp; omega
    · exact Nat.log_lt_of_lt_pow (by omega) hn
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.padicValNat_def, multiplicity_choose hm hlog] at h1
  have hc : ((Ico 1 L).filter (fun i => 2 ^ i ≤ m % 2 ^ i + (n - m) % 2 ^ i)).card = carryC n L m := by
    unfold carryC; congr 1; apply filter_congr; intro i _; exact cond_iff hm
  rw [hc] at h1
  omega

/-! ### From the pointwise bound to the asymptotic formula -/

/-- The pointwise bound that the proof of `thm:wg14-poly` establishes ("it suffices to show
`|S(α) - M(α)| ≤ (K₁+6) 2^L L^{-A-1}` for every `α`"), with an absolute constant `C`. -/
def RpolyPointwise (κ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ A : ℝ, 1 ≤ A → ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L →
    (Ttot n L : ℝ) ≤ (L : ℝ) ^ κ →
    ∀ α : ℝ, ‖Sn n α - Sodd n α‖ ≤ C * 2 ^ L * (L : ℝ) ^ (-A - 1)

/-- **Proof of `thm:wg14-poly`, the reduction to every `α`**: `Σ Λ 1[D=0] - 2Z(n) =
∫_{-1/2}^{1/2} (S - M)`, so the pointwise bound gives the asymptotic formula. -/
theorem asymp_of_pointwise {κ : ℝ} (h : RpolyPointwise κ) : RpolyAsymp κ := by
  obtain ⟨C, hC0, hC⟩ := h
  refine ⟨C, fun A hA => ?_⟩
  obtain ⟨L₀, hL₀⟩ := hC A hA
  refine ⟨max L₀ 1, fun L hL n hn hT => ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (le_of_max_le_right hL)
  have hb := hL₀ L (le_of_max_le_left hL) n hn hT
  have hcS : Continuous fun α => (Sodd n α).re := Complex.continuous_re.comp
    (continuous_const.mul (continuous_finsetSum _ fun u _ => continuous_ee_mul _))
  have hcR : Continuous fun α => (Sn n α).re := Complex.continuous_re.comp (continuous_Sn n)
  have hint : ∫ α in (-1 / 2 : ℝ)..(1 / 2), ((Sn n α).re - (Sodd n α).re) =
      Jsum n - 2 * (Nodd n : ℝ) := by
    rw [intervalIntegral.integral_sub (hcR.intervalIntegrable _ _) (hcS.intervalIntegrable _ _),
      Jsum_eq_integral, Sodd_integral]
  have hpt : ∀ α ∈ Set.uIoc (-1 / 2 : ℝ) (1 / 2),
      ‖(Sn n α).re - (Sodd n α).re‖ ≤ C * 2 ^ L * (L : ℝ) ^ (-A - 1) := by
    intro α _
    rw [Real.norm_eq_abs, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hb α)
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [hint, Real.norm_eq_abs] at hI
  refine hI.trans ?_
  have hpow : (L : ℝ) ^ (-A - 1) ≤ (L : ℝ) ^ (-A) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have : |(1 / 2 : ℝ) - (-1 / 2)| = 1 := by norm_num
  rw [this, mul_one]
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

/-! ### The two frequency ranges of the proof -/

/-- `η = ((3r + A + 6) ln L / (c₁ L ln 2))^{1/2}` (proof of `thm:wg14-poly`). -/
noncomputable def etaR (c₁ A : ℝ) (L r : ℕ) : ℝ :=
  Real.sqrt ((3 * r + A + 6) * Real.log L / (c₁ * L * Real.log 2))

/-- **Large frequencies** (proof of `thm:wg14-poly`, paragraph "Large frequencies, `‖2α‖ ≥ η`"):
`|S(α) - M(α)| ≤ C 2^L L^{-A-1}` when `‖2α‖ ≥ η`, `r = T(n) + 1`. In the paper this comes from
P1, Lemma `lem:wg14-W`, the identity `eq:wg14-D` and Lemma `lem:wg14-dec0`
(`|S| ≤ K₁ 2^L L^{-A-2}`, `|M| ≤ 2 + 2^L L^{-A-6}`). NOT formalized: a named hypothesis. -/
def LargeFreqBound (κ c₁ C : ℝ) : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L → (Ttot n L : ℝ) ≤ (L : ℝ) ^ κ →
    ∀ α : ℝ, etaR c₁ A L (Ttot n L + 1) ≤ dnorm (2 * α) →
      ‖Sn n α - Sodd n α‖ ≤ C * 2 ^ L * (L : ℝ) ^ (-A - 1)

/-- **Small frequencies** (proof of `thm:wg14-poly`, paragraphs "from `Λ` to `Λ̃_W`" and "from
`Λ̃_W` to `M`"): `|S(α) - M(α)| ≤ C 2^L L^{-A-1}` when `‖2α‖ < η`. In the paper this comes from
P5, P6, FL, P7, Lemmas `lem:wg14-W`, `lem:wg14-F`, `lem:wg14-dec`, `lem:wg14-sup`, the moment
bound for `D*`, and the absence of real zeros for the characters of conductor `1, 4, 8`.
NOT formalized: a named hypothesis. -/
def SmallFreqBound (κ c₁ C : ℝ) : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L → (Ttot n L : ℝ) ≤ (L : ℝ) ^ κ →
    ∀ α : ℝ, dnorm (2 * α) < etaR c₁ A L (Ttot n L + 1) →
      ‖Sn n α - Sodd n α‖ ≤ C * 2 ^ L * (L : ℝ) ^ (-A - 1)

/-- The two ranges cover every `α`. -/
theorem pointwise_of_bands {κ c₁ C : ℝ} (hC : 0 ≤ C) (hl : LargeFreqBound κ c₁ C)
    (hs : SmallFreqBound κ c₁ C) : RpolyPointwise κ := by
  refine ⟨C, hC, fun A hA => ?_⟩
  obtain ⟨L₁, h1⟩ := hl A hA
  obtain ⟨L₂, h2⟩ := hs A hA
  refine ⟨max L₁ L₂, fun L hL n hn hT α => ?_⟩
  rcases le_or_gt (etaR c₁ A L (Ttot n L + 1)) (dnorm (2 * α)) with h | h
  · exact h1 L (le_of_max_le_left hL) n hn hT α h
  · exact h2 L (le_of_max_le_right hL) n hn hT α h

/-- **Theorem R^poly from the two frequency ranges** (D8 §4, `thm:wg14-poly`): the full
statement `TheoremRpoly κ` and the Row 1 input `D8Coverage.ThmRpoly κ`. -/
theorem thmRpoly_of_bands {κ c₁ C : ℝ} (hC : 0 ≤ C) (hl : LargeFreqBound κ c₁ C)
    (hs : SmallFreqBound κ c₁ C) : TheoremRpoly κ ∧ ThmRpoly κ := by
  have hA := asymp_of_pointwise (pointwise_of_bands hC hl hs)
  have h2 := second_of_asymp hA
  refine ⟨⟨hA, h2⟩, ?_⟩
  obtain ⟨L₀, hL₀⟩ := h2
  exact ⟨L₀, fun L hL n hn hne hT => (hL₀ L hL n hn hne hT).2.1⟩

/-! ### From the published inputs -/

/-- The large-frequency step of the proof, for the constants of P1: from `P1K c₁ K₁` (with
`0 < c₁`), for every `κ ≤ 1/4`, `LargeFreqBound κ c₁ (K₁ + 6)`. Rests on P1 only (with the
elementary Lemmas `lem:wg14-W`, `lem:wg14-dec0` and `eq:wg14-D`). NOT formalized. -/
def LargeFreqStep : Prop :=
  ∀ c₁ K₁ : ℝ, 0 < c₁ → 1 ≤ K₁ → P1K c₁ K₁ → ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 4 →
    LargeFreqBound κ c₁ (K₁ + 6)

/-- The small-frequency step of the proof, for the constants of P1, P6, FL, P7: with
`κ = min(c₂/20, 1/4)`, `SmallFreqBound κ c₁ (K₁ + 6)`. Rests on P5, P6, FL, P7 (with the
elementary Lemmas `lem:wg14-W`, `lem:wg14-F`, `lem:wg14-dec`, `lem:wg14-sup`). NOT formalized. -/
def SmallFreqStep : Prop :=
  ∀ c₁ K₁ c₂ C₆ C₇ : ℝ, 0 < c₁ → 1 ≤ K₁ → P1K c₁ K₁ → 0 < c₂ → 1 ≤ C₆ → P6K c₂ C₆ →
    0 ≤ C₇ → FLK C₇ → P7 → D1Main.P5 →
    SmallFreqBound (min (c₂ / 20) (1 / 4)) c₁ (K₁ + 6)

/-- **Theorem R^poly from the published inputs and the two unformalized steps** (D8 §4,
`thm:wg14-poly`): P1, P5, P6, FL, P7, `LargeFreqStep`, `SmallFreqStep` give
`κ = min(c₂/20, 1/4) > 0` with `TheoremRpoly κ` (the theorem as printed) and
`D8Coverage.ThmRpoly κ` (the Row 1 input of Theorem `pvcc-thm:conjC-all-n`). -/
theorem thmRpoly_of_inputs (h1 : P1) (h5 : D1Main.P5) (h6 : P6) (hFL : FL) (h7 : P7)
    (hL : LargeFreqStep) (hS : SmallFreqStep) :
    ∃ κ : ℝ, 0 < κ ∧ TheoremRpoly κ ∧ ThmRpoly κ := by
  obtain ⟨c₁, K₁, hc₁, -, hK₁, hP1⟩ := h1
  obtain ⟨c₂, C₆, hc₂, hC₆, hP6⟩ := h6
  obtain ⟨C₇, hC₇, hFLK⟩ := hFL
  have hκ : 0 < min (c₂ / 20) (1 / 4 : ℝ) := lt_min (by positivity) (by norm_num)
  refine ⟨min (c₂ / 20) (1 / 4), hκ, ?_⟩
  exact thmRpoly_of_bands (by linarith)
    (hL c₁ K₁ hc₁ hK₁ hP1 _ hκ (min_le_right _ _))
    (hS c₁ K₁ c₂ C₆ C₇ hc₁ hK₁ hP1 hc₂ hC₆ hP6 hC₇ hFLK h7 h5)

end DigitSums.D8TheoremRpoly

#print axioms DigitSums.D8TheoremRpoly.eqD
#print axioms DigitSums.D8TheoremRpoly.Z_lower
#print axioms DigitSums.D8TheoremRpoly.second_of_asymp
#print axioms DigitSums.D8TheoremRpoly.asymp_of_pointwise
#print axioms DigitSums.D8TheoremRpoly.pointwise_of_bands
#print axioms DigitSums.D8TheoremRpoly.thmRpoly_of_bands
#print axioms DigitSums.D8TheoremRpoly.thmRpoly_of_inputs
