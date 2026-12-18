import DigitSums.H4P.HL.E.R8b_LocalExc

/-!
# Node R8 (Duet E, seat r8): `MajorantM4` and `MajorantExc` from the paper's own open steps

Paper: `H4-final-v7.3.tex`, `lem:majorant-m4`, proof l.316–330, and its use at l.384
("the same proof therefore bounds this average by `≪ e^{c_d S(y)}` for every `y ≠ 0`").

The earlier Duet E seat requested the Goldston–Yıldırım main term as a NEW INPUT
(`GYMainTerm`, `E/R8_Requested.lean`). That request is WITHDRAWN (moderator's direction: the
in-house contour computation of l.325–329). `GYMainTerm` is kept, unchanged, as the statement of
the paper's own OPEN step R8.6, and nothing here treats it as an Input.

## The decomposition of R8 used here (each OPEN leaf is the paper's own)

* R8.4, `SieveReductionAll` (OPEN, l.317–323): the wraparound freezing, the enveloping-sieve
  expansion, CRT and the remainder `R^{8L}(log R)^{2L}(H_*')^{-3/8}`, stated for every
  `|y| < X'` (the argument does not use `y ∉ E_w^cont`) as a two-sided comparison: the
  `ν`-average is at most `hi + ε` if every wrap pattern's GY sum is `≤ hi`, and at least
  `(1-ε) lo - ε` if every one is `≥ lo ≥ 0`.
* R8.5, local factors: PROVED (`R8b_Local`, `R8b_LocalExc`), for every `y ≠ 0`.
* R8.6, `GYMainTerm` (OPEN, l.325–329): the GY sum is `1 + o(1)` when the exceptional primes
  have `∑ 1/p → 0`.
* R8.6u, `GYUpperLocal` (OPEN, l.384 with l.325–329): the GY sum is `≤ C e^{c ∑_{p∈E} 1/p}` for
  an arbitrary exceptional set `E` (at `p ∈ E` only `ω_p(V) ≤ ω_p({a}) = 1/p` is used, so
  `G_p = 1 + O(1/p)`; this is the precise content of "the same proof" at l.384).
* R8.6', `ParamFacts`: PROVED in `R8b_Params` (`paramFacts_of`).

Results (all PROVED, i.e. compiled, as implications from the OPEN leaves):
* `sieveReduction_of_all` : `SieveReductionAll → SieveReduction`.
* `majorantM4_of_inhouse` : `SieveReductionAll ∧ GYMainTerm → MajorantM4`.
* `majorantExc_of_inhouse` : `SieveReductionAll ∧ GYUpperLocal → MajorantExc`.
-/

open Finset Filter Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8 H4P.HL.E.R8

namespace H4P.HL.E.R8b

/-! ## The OPEN leaves -/

/-- **R8.4 for all shifts (OPEN; the paper's own, l.317–323).** For every `ε > 0`, for large
`X` uniformly in the data, every `|y| < X'`, every system with `SysOK` and every sub-system `S`:
(upper) if `GYSum(ω_c) ≤ hi` for every wrap pattern `c` (with `hi ≥ 0`), then the `ν`-average is
`≤ hi + ε`; (lower) if `GYSum(ω_c) ≥ lo ≥ 0` for every `c`, it is `≥ (1-ε) lo - ε`. -/
def SieveReductionAll (d : ℕ) (η Lmax Cc κ : ℝ) (χ : ℝ → ℝ) (w : ℝ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → EvU d η w fun X H b r =>
    ∀ y ∈ yWin (Xp (w X) X),
    ∀ (u : ℤ) (Ntz L m : ℕ) (jj : Fin L → ℕ) (t : Fin m → ℤ) (M : Fin m → ℕ) (I : Finset ℤ)
      (P : Fin L → MvPolynomial (Fin m) ℤ),
      SysOK d Lmax Cc κ (w X) X H u Ntz jj t M I P →
      ∀ S : Finset (Fin L × Bool),
        (∀ hi : ℝ, 0 ≤ hi →
          (∀ c : Fin L → ℤ,
            GYSum χ (Rpar κ (w X) H) (w X) (omegaSys (w X) b r y u Ntz P jj c S) ≤ hi) →
          nuAvg χ (w X) (Rpar κ (w X) H) b r y u Ntz I t M P jj S ≤ hi + ε) ∧
        (∀ lo : ℝ, 0 ≤ lo →
          (∀ c : Fin L → ℤ,
            lo ≤ GYSum χ (Rpar κ (w X) H) (w X) (omegaSys (w X) b r y u Ntz P jj c S)) →
          (1 - ε) * lo - ε ≤ nuAvg χ (w X) (Rpar κ (w X) H) b r y u Ntz I t M P jj S)

/-- The GY local hypotheses with a given exceptional set `E` (no smallness of `E`). -/
structure GYLocalE {ι : Type*} [Fintype ι] (w : ℕ) (K : ℝ) (E : Finset ℕ)
    (ω : ℕ → Finset ι → ℝ) : Prop where
  nonneg : ∀ p V, 0 ≤ ω p V
  le_one : ∀ p V, ω p V ≤ 1
  anti : ∀ p V V', V ⊆ V' → ω p V' ≤ ω p V
  single : ∀ p : ℕ, p.Prime → w < p → ∀ a : ι, ω p {a} = 1 / p
  primes : ∀ p ∈ E, p.Prime ∧ w < p
  off : ∀ p : ℕ, p.Prime → w < p → p ∉ E → ∀ V : Finset ι, 2 ≤ V.card →
      |ω p V - (1 / (p : ℝ)) ^ V.card| ≤ K / (p : ℝ) ^ 2

/-- **R8.6u (OPEN; the paper's own, l.384 + l.325–329).** The GY upper bound with an arbitrary
exceptional set: for fixed `ρ`, admissible `χ` and `K` there are `C, c` such that for large
`w`, `R` with `w ≤ log log R`, `|GYSum| ≤ C exp(c ∑_{p∈E} 1/p)`. -/
def GYUpperLocal : Prop :=
  ∀ (ρ : ℕ) (χ : ℝ → ℝ), ChiAdm χ → ∀ K : ℝ,
    ∃ C c : ℝ, ∃ w₀ : ℕ, ∃ R₀ : ℝ, ∀ w : ℕ, w₀ ≤ w → ∀ R : ℝ, R₀ ≤ R →
      (w : ℝ) ≤ Real.log (Real.log R) →
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι ≤ ρ →
        ∀ (ω : ℕ → Finset ι → ℝ) (E : Finset ℕ), GYLocalE w K E ω →
          GYSum χ R w ω ≤ C * Real.exp (c * ∑ p ∈ E, (1 : ℝ) / p)

/-! ## `SieveReduction` from `SieveReductionAll` -/

/-- **`SieveReduction` (the earlier seat's R8.4) from `SieveReductionAll`.** PROVED. -/
theorem sieveReduction_of_all {d : ℕ} {η Lmax Cc κ : ℝ} {χ : ℝ → ℝ} {w : ℝ → ℕ}
    (h : SieveReductionAll d η Lmax Cc κ χ w) : SieveReduction d η Lmax Cc κ χ w := by
  intro ε hε
  filter_upwards [h (ε / 2) (by linarith)] with X hX
  intro H b r hv y hy u Ntz L m jj t M I P hsys S δ hδ0 hδ1 hG
  have hyY : y ∈ yWin (Xp (w X) X) := (mem_sdiff.mp hy).1
  obtain ⟨hup, hlo⟩ := hX H b r hv y hyY u Ntz L m jj t M I P hsys S
  set G := fun c : Fin L → ℤ =>
    GYSum χ (Rpar κ (w X) H) (w X) (omegaSys (w X) b r y u Ntz P jj c S)
  have h1 := hup (1 + δ) (by linarith) fun c => by
    have := (abs_le.mp (hG c)).2; linarith
  have h2 := hlo (1 - δ) (by linarith) fun c => by
    have := (abs_le.mp (hG c)).1; linarith
  rw [abs_le]
  constructor
  · nlinarith
  · linarith

/-! ## `MajorantM4` -/

/-- **`lem:majorant-m4`, case (b) (`MajorantM4`), from the paper's own open steps.** PROVED as
an implication: CONDITIONAL on `SieveReductionAll` (R8.4) and `GYMainTerm` (R8.6, the paper's
own; the Input request is withdrawn). The local factors (R8.5) and parameter facts (R8.6') are
proved. Hypotheses: `d ≥ 1`, `η, κ > 0`, `C ≥ 0`, `w → ∞`, `W ≤ log X`,
`w ≤ (log log X)/2`. -/
theorem majorantM4_of_inhouse {d : ℕ} (hd : 1 ≤ d) {η Lmax Cc κ : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    (hCc : 0 ≤ Cc) {χ : ℝ → ℝ} (hχ : ChiAdm χ) {w : ℝ → ℕ} (hw : Tendsto w atTop atTop)
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X)
    (hwll : ∀ᶠ X : ℝ in atTop, (w X : ℝ) ≤ Real.log (Real.log X) / 2)
    (hSR : SieveReductionAll d η Lmax Cc κ χ w) (hGY : Requested.GYMainTerm) :
    MajorantM4 d η Lmax Cc κ χ w :=
  Requested.majorantM4_of_steps hGY hχ (sieveReduction_of_all hSR) (localFactors_of' hκ hCc hw)
    (paramFacts_of hd hη hκ hw hWlog hwll)

/-! ## `MajorantExc` -/

/-- `C e^{c s} ≤ max C 0 · e^{max c 0 · s}` for `s ≥ 0`. -/
theorem le_max_exp (C c s : ℝ) (hs : 0 ≤ s) :
    C * Real.exp (c * s) ≤ max C 0 * Real.exp (max c 0 * s) := by
  have h1 : Real.exp (c * s) ≤ Real.exp (max c 0 * s) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hs)
  calc C * Real.exp (c * s) ≤ max C 0 * Real.exp (c * s) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)

/-- `formsAvg ≤ B` when every `ν`-average is `≤ B`. -/
theorem formsAvg_le_of {L m : ℕ} {χ : ℝ → ℝ} {w : ℕ} {R : ℝ} {b r : ℕ} {y u : ℤ}
    {Ntz : ℕ} {I : Finset ℤ} {t : Fin m → ℤ} {M : Fin m → ℕ}
    {P : Fin L → MvPolynomial (Fin m) ℤ} {jj : Fin L → ℕ} (B : ℝ)
    (h : ∀ S : Finset (Fin L × Bool), nuAvg χ w R b r y u Ntz I t M P jj S ≤ B) :
    formsAvg χ w R b r y u Ntz I t M P jj ≤ B := by
  classical
  rw [formsAvg_eq]
  set PS := (univ : Finset (Fin L × Bool)).powerset with hPS
  have hcard := quarter_pow_mul_card L
  rw [← hPS] at hcard
  have h4 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ L := by positivity
  calc (1 / 4 : ℝ) ^ L * ∑ S ∈ PS, nuAvg χ w R b r y u Ntz I t M P jj S
      ≤ (1 / 4 : ℝ) ^ L * ∑ _S ∈ PS, B := mul_le_mul_of_nonneg_left (sum_le_sum fun S _ => h S) h4
    _ = B := by rw [sum_const, nsmul_eq_mul, ← mul_assoc, hcard, one_mul]

/-- **`MajorantExc` (the paper's l.384 claim), from the paper's own open steps.** PROVED as an
implication: CONDITIONAL on `SieveReductionAll` (R8.4) and `GYUpperLocal` (R8.6u). The local
factors for every `y ≠ 0` (exceptional set `{p ∣ y} ∪ {coefficient primes}`,
`∑ 1/p ≤ S_w(y) + o(1)`) and the parameter facts are proved. -/
theorem majorantExc_of_inhouse {d : ℕ} (hd : 1 ≤ d) {η Lmax Cc κ : ℝ} (hη : 0 < η)
    (hκ : 0 < κ) (hCc : 0 ≤ Cc) {χ : ℝ → ℝ} (hχ : ChiAdm χ) {w : ℝ → ℕ}
    (hw : Tendsto w atTop atTop)
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X)
    (hwll : ∀ᶠ X : ℝ in atTop, (w X : ℝ) ≤ Real.log (Real.log X) / 2)
    (hSR : SieveReductionAll d η Lmax Cc κ χ w) (hGU : GYUpperLocal) :
    MajorantExc d η Lmax Cc κ χ w := by
  obtain ⟨C₀, c₀, w₀, R₀, hGUc⟩ := hGU (2 * ⌈Lmax⌉₊) χ hχ ((d : ℝ) + 1)
  set K₁ : ℝ := Real.log 2 + Cc / κ * Real.log 4
  set C' : ℝ := max C₀ 0
  set c' : ℝ := max c₀ 0
  have hC' : 0 ≤ C' := le_max_right _ _
  have hc' : 0 ≤ c' := le_max_right _ _
  refine ⟨C' * Real.exp c' + 1, c', ?_⟩
  have hsmall := hw.eventually (ev_small (max Lmax 0 ^ 2 * K₁) 1 one_pos)
  filter_upwards [hSR 1 one_pos, paramFacts_of hd hη hκ hw hWlog hwll w₀ R₀, hsmall,
    hw.eventually_ge_atTop 1] with X hSRX hPX hsX hw1
  intro H b r hv y hyY hy0 u Ntz L m jj t M I P hsys
  obtain ⟨hw₀, hR₀, hll⟩ := hPX H b r hv
  obtain ⟨E, hEp, hEs, hEd⟩ :=
    exists_excSet hκ hCc hw1 hy0 hsys.hP hsys.hL b r u jj
  have hS0 := SwR_nonneg (w X : ℝ) y.natAbs
  have hEs' : ∑ p ∈ E, (1 : ℝ) / p ≤ SwR (w X : ℝ) y.natAbs + 1 := by
    have : 1 / Real.sqrt (w X) + max Lmax 0 ^ 2 * K₁ / Real.log ((w X : ℝ) + 1) ≤ 1 := hsX
    have h0 : 0 ≤ 1 / Real.sqrt (w X) := by positivity
    linarith
  have hLc : L ≤ ⌈Lmax⌉₊ := by
    have h1 : (L : ℝ) ≤ (⌈Lmax⌉₊ : ℝ) := hsys.hL.trans (Nat.le_ceil Lmax)
    exact_mod_cast h1
  set B : ℝ := C' * Real.exp c' * Real.exp (c' * SwR (w X : ℝ) y.natAbs) with hB
  have hB0 : 0 ≤ B := by positivity
  have hnu : ∀ S : Finset (Fin L × Bool),
      nuAvg χ (w X) (Rpar κ (w X) H) b r y u Ntz I t M P jj S ≤ B + 1 := by
    intro S
    have hcard : Fintype.card S ≤ 2 * ⌈Lmax⌉₊ := by
      rw [Fintype.card_coe]
      calc #S ≤ Fintype.card (Fin L × Bool) := Finset.card_le_univ S
        _ = L * 2 := by simp
        _ ≤ 2 * ⌈Lmax⌉₊ := by omega
    refine (hSRX H b r hv y hyY u Ntz L m jj t M I P hsys S).1 B hB0 fun c => ?_
    have hloc : GYLocalE (w X) ((d : ℝ) + 1) E (omegaSys (w X) b r y u Ntz P jj c S) :=
      { nonneg := fun p V => omegaSys_nonneg p V
        le_one := fun p V => omegaSys_le_one p V
        anti := fun p V V' hVV => omegaSys_anti p hVV
        single := fun p hp hw' a => omegaSys_single hp hw' a
        primes := hEp
        off := fun p hp hw' hpE V hV => hEd c S p hp hw' hpE V hV }
    have hG := hGUc (w X) hw₀ (Rpar κ (w X) H) hR₀ hll S hcard _ E hloc
    have hE0 : 0 ≤ ∑ p ∈ E, (1 : ℝ) / p := sum_nonneg fun p _ => by positivity
    calc GYSum χ (Rpar κ (w X) H) (w X) (omegaSys (w X) b r y u Ntz P jj c S)
        ≤ C₀ * Real.exp (c₀ * ∑ p ∈ E, (1 : ℝ) / p) := hG
      _ ≤ C' * Real.exp (c' * ∑ p ∈ E, (1 : ℝ) / p) := le_max_exp C₀ c₀ _ hE0
      _ ≤ C' * Real.exp (c' * (SwR (w X : ℝ) y.natAbs + 1)) := by
          apply mul_le_mul_of_nonneg_left _ hC'
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hEs' hc')
      _ = B := by
          rw [hB, mul_add, mul_one, Real.exp_add]; ring
  have hF := formsAvg_le_of (B + 1) hnu
  have hexp1 : 1 ≤ Real.exp (c' * SwR (w X : ℝ) y.natAbs) :=
    Real.one_le_exp (mul_nonneg hc' hS0)
  calc formsAvg χ (w X) (Rpar κ (w X) H) b r y u Ntz I t M P jj ≤ B + 1 := hF
    _ ≤ (C' * Real.exp c' + 1) * Real.exp (c' * SwR (w X : ℝ) y.natAbs) := by
        rw [hB]; nlinarith

end H4P.HL.E.R8b
