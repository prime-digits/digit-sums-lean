import Mathlib
import DigitSums.H1.B1B5.SpecB1B5
import DigitSums.H1.D1220.B2Identity

/-!
# D1220.B2 — assembly of Paper 1 v4.3 `thm:level-signed` (Theorem 1.1(b2)) from named nodes

Source: Paper1-v4.3.tex, proof of Theorem `thm:level-signed` (ll.2005–2084).
For `ν ∈ {μ, λ}` the proof writes `m = t m'` with `t = gcd(m, W^∞) = t_b t_♭` and
`G = n^B`, splits off `ν^♯` (`max(t_b, t_♭) > G`) and, on the rest,
`ν^♭(m) = ν(t) (ν χ_W)(m')` and `eq:mu-identity` at `U = N^{δ₀}`, `δ₀ = ε/10`:
`ν^♭ = ν^♭_I + ν^♭_II + ν^♭_sm`.  Each piece is then bounded separately:

* `ν^♯`: "costs `O(N n^{C₀+2} G^{-1/2})` trivially";
* `ν^♭_sm` (isolated terms and the square term `1_□ * m`): trivial bounds;
* `ν^♭_I`: "reduces ... to Theorem `thm:typeI-level-one`" (part (b3));
* `ν^♭_II`: Steps 2–3 of `prop:high-full` on high parts, and on terminal cylinders
  Steps 1, 3, 4 of `prop:term-full` together with `prop:base-endblock-char-signed` (App. A).

This file proves, with no hypotheses,
* the pointwise decomposition `ν = ν^♯ + ν^♭_I + ν^♭_II + ν^♭_sm` on `m ≥ 1`
  (`SW.decomp_real`), from `eq:mu-identity` (`B2Identity`) and multiplicativity;
* additivity of the two level statements of `SpecB1B5` in the weight
  (`levelHalfWFn_add`, `levelThirdUnfn_add`);
* the assembly `specB2_of_nodes`: the frozen `SpecB2_wf` and `SpecB2_unfactored` follow from the
  four piece nodes (for `μ` and for `λ`).

The pieces with `t`, `m'` are evaluated with the *untwisted* identity pieces at `m'`; since
`(m', W) = 1`, every factorisation of `m'` has all variables prime to `W`, so these are the
paper's `χ_W`-twisted pieces (`χ_W(m') = 1`).
-/

namespace D1220.B2

open SpecB1B5 ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-! ## 1. The two level statements with an `n`-dependent weight -/

/-- `eq:full-level-wf` as in `SpecB1B5.LevelHalfWF`, for a weight `f n` that may depend on the
scale `n` (the pieces of the proof depend on `G = n^B`, `U = N^{δ₀}`). -/
def LevelHalfWFn (f : ℕ → ℕ → ℝ) (b r d C0 : ℕ) (ε A : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (t : ℕ) (Q : MvPolynomial (Fin n) ℤ) (Qs : Fin t → MvPolynomial (Fin n) ℤ) (vs : Fin t → ℤ),
      Q.totalDegree ≤ d → (∀ j, (Qs j).totalDegree ≤ d) →
    ∀ (L R : ℕ), 1 ≤ L → L ≤ R → R ≤ b ^ n →
    ∀ (a : ℤ), a ≠ 0 →
    ∀ (Q0 : ℝ) (lam : ℕ → ℂ),
      1 ≤ Q0 → Q0 ≤ ((b ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - ε) →
      IsWellFactorable Q0 C0 lam →
      ‖∑ q ∈ (Finset.Icc 1 ⌊Q0⌋₊).filter
          (fun q => Nat.Coprime q (radNat (b * r)) ∧ Nat.Coprime q a.natAbs),
          lam q * deltaDisc (f n) (polyCellTest b r n t Q Qs vs) (discInterval L R) q (a.natAbs % q)‖
        ≤ C * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A)

/-- `eq:full-level-unfactored` as in `SpecB1B5.LevelThirdUnfactored`, `n`-dependent weight. -/
def LevelThirdUnfn (f : ℕ → ℕ → ℝ) (b r d : ℕ) (ε A : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (t : ℕ) (Q : MvPolynomial (Fin n) ℤ) (Qs : Fin t → MvPolynomial (Fin n) ℤ) (vs : Fin t → ℤ),
      Q.totalDegree ≤ d → (∀ j, (Qs j).totalDegree ≤ d) →
    ∀ (L R : ℕ), 1 ≤ L → L ≤ R → R ≤ b ^ n →
      ∑ q ∈ (Finset.Icc 1 ⌊((b ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 3 - ε)⌋₊).filter
          (fun q => Nat.Coprime q (radNat (b * r))),
        maxUnitNorm q (fun a => deltaDisc (f n) (polyCellTest b r n t Q Qs vs) (discInterval L R) q a)
      ≤ C * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A)

lemma levelHalfWF_iff (f : ℕ → ℝ) (b r d C0 : ℕ) (ε A : ℝ) :
    LevelHalfWF f b r d C0 ε A ↔ LevelHalfWFn (fun _ => f) b r d C0 ε A := Iff.rfl

lemma levelThirdUnfactored_iff (f : ℕ → ℝ) (b r d : ℕ) (ε A : ℝ) :
    LevelThirdUnfactored f b r d ε A ↔ LevelThirdUnfn (fun _ => f) b r d ε A := Iff.rfl

/-! ## 2. Additivity in the weight -/

lemma deltaDisc_add (f g : ℕ → ℝ) (F : ℕ → ℂ) (I : Finset ℕ) (q a : ℕ) :
    deltaDisc (fun m => f m + g m) F I q a = deltaDisc f F I q a + deltaDisc g F I q a := by
  simp only [deltaDisc, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
  ring

lemma deltaDisc_congr (f g : ℕ → ℝ) (F : ℕ → ℂ) (I : Finset ℕ) (q a : ℕ)
    (h : ∀ m ∈ I, f m = g m) : deltaDisc f F I q a = deltaDisc g F I q a := by
  unfold deltaDisc
  congr 1
  · exact Finset.sum_congr rfl fun m hm => by rw [h m (Finset.mem_filter.mp hm).1]
  · congr 1
    exact Finset.sum_congr rfl fun m hm => by rw [h m (Finset.mem_filter.mp hm).1]

lemma maxUnitNorm_add_le (q : ℕ) (g h : ℕ → ℂ) :
    maxUnitNorm q (fun a => g a + h a) ≤ maxUnitNorm q g + maxUnitNorm q h := by
  unfold maxUnitNorm
  rw [← NNReal.coe_add, NNReal.coe_le_coe]
  refine Finset.sup_le fun a ha => (nnnorm_add_le _ _).trans ?_
  exact add_le_add (Finset.le_sup (f := fun a => ‖g a‖₊) ha) (Finset.le_sup (f := fun a => ‖h a‖₊) ha)

lemma mem_discInterval {L R m : ℕ} (hL : 1 ≤ L) (hR : R ≤ b ^ n) (hm : m ∈ discInterval L R) :
    1 ≤ m ∧ m < b ^ n := by
  simp only [discInterval, Finset.mem_Ico] at hm
  omega

/-- `eq:full-level-wf` is additive in the weight (pointwise on `[1, b^n)`). -/
theorem levelHalfWFn_add {f f1 f2 : ℕ → ℕ → ℝ} {b r d C0 : ℕ} {ε A : ℝ}
    (hdec : ∀ n m, 1 ≤ m → m < b ^ n → f n m = f1 n m + f2 n m)
    (h1 : LevelHalfWFn f1 b r d C0 ε A) (h2 : LevelHalfWFn f2 b r d C0 ε A) :
    LevelHalfWFn f b r d C0 ε A := by
  obtain ⟨C1, hC1, H1⟩ := h1
  obtain ⟨C2, hC2, H2⟩ := h2
  refine ⟨C1 + C2, by linarith, ?_⟩
  intro n hn t Q Qs vs hQ hQs L R hL hLR hR a ha Q0 lam hQ01 hQ0 hwf
  have e : ∀ q, deltaDisc (f n) (polyCellTest b r n t Q Qs vs) (discInterval L R) q (a.natAbs % q)
      = deltaDisc (f1 n) (polyCellTest b r n t Q Qs vs) (discInterval L R) q (a.natAbs % q)
        + deltaDisc (f2 n) (polyCellTest b r n t Q Qs vs) (discInterval L R) q (a.natAbs % q) := by
    intro q
    rw [deltaDisc_congr (f n) (fun m => f1 n m + f2 n m) _ _ _ _
      (fun m hm => hdec n m (mem_discInterval hL hR hm).1 (mem_discInterval hL hR hm).2),
      deltaDisc_add]
  simp_rw [e, mul_add, Finset.sum_add_distrib]
  refine (norm_add_le _ _).trans ?_
  have := H1 n hn t Q Qs vs hQ hQs L R hL hLR hR a ha Q0 lam hQ01 hQ0 hwf
  have := H2 n hn t Q Qs vs hQ hQs L R hL hLR hR a ha Q0 lam hQ01 hQ0 hwf
  nlinarith

/-- `eq:full-level-unfactored` is additive in the weight (pointwise on `[1, b^n)`). -/
theorem levelThirdUnfn_add {f f1 f2 : ℕ → ℕ → ℝ} {b r d : ℕ} {ε A : ℝ}
    (hdec : ∀ n m, 1 ≤ m → m < b ^ n → f n m = f1 n m + f2 n m)
    (h1 : LevelThirdUnfn f1 b r d ε A) (h2 : LevelThirdUnfn f2 b r d ε A) :
    LevelThirdUnfn f b r d ε A := by
  obtain ⟨C1, hC1, H1⟩ := h1
  obtain ⟨C2, hC2, H2⟩ := h2
  refine ⟨C1 + C2, by linarith, ?_⟩
  intro n hn t Q Qs vs hQ hQs L R hL hLR hR
  have e : ∀ q, (fun a => deltaDisc (f n) (polyCellTest b r n t Q Qs vs) (discInterval L R) q a)
      = (fun a => deltaDisc (f1 n) (polyCellTest b r n t Q Qs vs) (discInterval L R) q a
        + deltaDisc (f2 n) (polyCellTest b r n t Q Qs vs) (discInterval L R) q a) := by
    intro q; funext a
    rw [deltaDisc_congr (f n) (fun m => f1 n m + f2 n m) _ _ _ _
      (fun m hm => hdec n m (mem_discInterval hL hR hm).1 (mem_discInterval hL hR hm).2),
      deltaDisc_add]
  simp_rw [e]
  refine (Finset.sum_le_sum fun q _ => maxUnitNorm_add_le q _ _).trans ?_
  rw [Finset.sum_add_distrib]
  have := H1 n hn t Q Qs vs hQ hQs L R hL hLR hR
  have := H2 n hn t Q Qs vs hQ hQs L R hL hLR hR
  nlinarith

/-! ## 3. The `W`-part `t = gcd(m, W^∞)` and the cofactor `m'` -/

/-- The part of `m` supported on the primes satisfying `P`. -/
noncomputable def partOn (P : ℕ → Prop) [DecidablePred P] (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter P, p ^ m.factorization p

lemma partOn_mul_compl (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hm : m ≠ 0) :
    partOn P m * partOn (fun p => ¬ P p) m = m := by
  unfold partOn
  rw [Finset.prod_filter_mul_prod_filter_not]
  exact (Nat.prod_primeFactors_pow_factorization hm).symm

lemma partOn_coprime_compl (P : ℕ → Prop) [DecidablePred P] (m : ℕ) :
    Nat.Coprime (partOn P m) (partOn (fun p => ¬ P p) m) := by
  unfold partOn
  refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
  obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
  refine Nat.Coprime.pow _ _ ?_
  rw [Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp1) (Nat.prime_of_mem_primeFactors hq1)]
  rintro rfl
  exact hq2 hp2

/-! ## 4. The signed weights and the pieces of the proof -/

/-- The two signed weights `ν ∈ {μ, λ}`. -/
inductive SW | mu | liou
  deriving DecidableEq

/-- `ν` as an integer arithmetic function. -/
def SW.af : SW → ArithmeticFunction ℤ
  | .mu => μ
  | .liou => liouville

/-- `ν` as the real weight of the frozen spec (`mobiusReal`, `liouvilleReal`). -/
def SW.real : SW → ℕ → ℝ
  | .mu => mobiusReal
  | .liou => liouvilleReal

lemma SW.real_eq (s : SW) (m : ℕ) : s.real m = (s.af m : ℝ) := by
  cases s
  · rfl
  · by_cases hm : m = 0
    · simp [SW.real, SW.af, liouvilleReal, hm]
    · simp [SW.real, SW.af, liouvilleReal, hm, liouville_apply hm, cardFactors_apply]

lemma SW.isMultiplicative (s : SW) : s.af.IsMultiplicative := by
  cases s
  · exact isMultiplicative_moebius
  · exact isMultiplicative_liouville

/-- Type I terms of `eq:mu-identity`: `-m*m*1` (μ), `-1*S*m*m` (λ). -/
def SW.pI (U : ℕ) : SW → ArithmeticFunction ℤ
  | .mu => -(mU U * mU U * zetaZ)
  | .liou => -(zetaZ * SU U * mU U * mU U)

/-- Type II terms of `eq:mu-identity`: `b'*(b'*1)` (μ), `-(λ - S*m)*c` (λ). -/
def SW.pII (U : ℕ) : SW → ArithmeticFunction ℤ
  | .mu => bU U * (bU U * zetaZ)
  | .liou => -((liouville - SU U * mU U) * cU U)

/-- Isolated and square terms of `eq:mu-identity`: `2m` (μ), `S*m + 1_□*m` (λ). -/
def SW.pSm (U : ℕ) : SW → ArithmeticFunction ℤ
  | .mu => 2 * mU U
  | .liou => SU U * mU U + sqInd * mU U

lemma SW.af_decomp (s : SW) (U : ℕ) : s.af = s.pI U + s.pII U + s.pSm U := by
  cases s
  · simp only [SW.af, SW.pI, SW.pII, SW.pSm]
    linear_combination mu_identity U
  · simp only [SW.af, SW.pI, SW.pII, SW.pSm]
    linear_combination liouville_identity U

/-- The four pieces of the proof of `thm:level-signed`. -/
inductive Piece | sharp | typeI | typeII | small
  deriving DecidableEq

/-- `W = rad(br)`. -/
def Wof (b r : ℕ) : ℕ := radNat (b * r)

/-- `t_b`: the part of `m` on the primes of `b`. -/
noncomputable def tB (b m : ℕ) : ℕ := partOn (fun p => p ∣ b) m
/-- `t_♭`: the part of `m` on the primes of `W` not dividing `b`. -/
noncomputable def tFlat (b r m : ℕ) : ℕ := partOn (fun p => p ∣ Wof b r ∧ ¬ p ∣ b) m
/-- `t = gcd(m, W^∞)`. -/
noncomputable def tW (b r m : ℕ) : ℕ := partOn (fun p => p ∣ Wof b r) m
/-- `m' = m / t`, the part of `m` prime to `W`. -/
noncomputable def mCo (b r m : ℕ) : ℕ := partOn (fun p => ¬ p ∣ Wof b r) m

/-- The flat range `max(t_b, t_♭) ≤ G`, `G = n^B`. -/
def isFlat (b r B n m : ℕ) : Prop := tB b m ≤ n ^ B ∧ tFlat b r m ≤ n ^ B

/-- The cutoff `U = ⌊N^{δ₀}⌋`, `N = b^n`. -/
noncomputable def Ucut (b n : ℕ) (δ0 : ℝ) : ℕ := ⌊((b ^ n : ℕ) : ℝ) ^ δ0⌋₊

open Classical in
/-- The pieces as real weights at scale `n`:
`ν^♯ = ν 1_{max(t_b,t_♭) > G}`, and `ν^♭_X(m) = ν(t) X(m')` on the flat range, with `X` the
Type I / Type II / small terms of `eq:mu-identity` at `U = ⌊N^{δ₀}⌋`. -/
noncomputable def pieceFn (s : SW) (X : Piece) (b r B : ℕ) (δ0 : ℝ) (n m : ℕ) : ℝ :=
  match X with
  | .sharp => if isFlat b r B n m then 0 else s.real m
  | .typeI => if isFlat b r B n m then ((s.af (tW b r m) * s.pI (Ucut b n δ0) (mCo b r m) : ℤ) : ℝ) else 0
  | .typeII => if isFlat b r B n m then ((s.af (tW b r m) * s.pII (Ucut b n δ0) (mCo b r m) : ℤ) : ℝ) else 0
  | .small => if isFlat b r B n m then ((s.af (tW b r m) * s.pSm (Ucut b n δ0) (mCo b r m) : ℤ) : ℝ) else 0

/-- **Proved.** The pointwise decomposition `ν = ν^♯ + ν^♭_I + ν^♭_II + ν^♭_sm` on `m ≥ 1`. -/
theorem SW.decomp_real (s : SW) (b r B : ℕ) (δ0 : ℝ) (n m : ℕ) (hm : 1 ≤ m) :
    s.real m = pieceFn s .sharp b r B δ0 n m + pieceFn s .typeI b r B δ0 n m
      + pieceFn s .typeII b r B δ0 n m + pieceFn s .small b r B δ0 n m := by
  classical
  simp only [pieceFn]
  split_ifs with h
  · have hm0 : m ≠ 0 := by omega
    have hmul : tW b r m * mCo b r m = m := partOn_mul_compl _ hm0
    have hcop : Nat.Coprime (tW b r m) (mCo b r m) := partOn_coprime_compl _ m
    have h1 : s.af m = s.af (tW b r m) * s.af (mCo b r m) := by
      conv_lhs => rw [← hmul]
      exact (SW.isMultiplicative s).map_mul_of_coprime hcop
    have h2 : s.af (mCo b r m) = s.pI (Ucut b n δ0) (mCo b r m) + s.pII (Ucut b n δ0) (mCo b r m)
        + s.pSm (Ucut b n δ0) (mCo b r m) := by
      conv_lhs => rw [SW.af_decomp s (Ucut b n δ0)]
      simp only [add_apply]
    rw [SW.real_eq, h1, h2]
    push_cast
    ring
  · simp

/-! ## 5. The named nodes -/

/-- A piece satisfies `eq:full-level-wf` at `δ₀ = ε/10` for every large `B` (`G = n^B`). -/
def PieceWF (s : SW) (X : Piece) : Prop :=
  ∀ (b r d C0 : ℕ) (ε A : ℝ), 2 ≤ b → 2 ≤ r → 1 ≤ d → 1 ≤ C0 → 0 < ε → ε < 1 / 100 → 0 < A →
    ∃ B0 : ℕ, ∀ B : ℕ, B0 ≤ B → LevelHalfWFn (pieceFn s X b r B (ε / 10)) b r d C0 ε A

/-- A piece satisfies `eq:full-level-unfactored` at `δ₀ = ε/10` for every large `B`. -/
def PieceUnf (s : SW) (X : Piece) : Prop :=
  ∀ (b r d : ℕ) (ε A : ℝ), 2 ≤ b → 2 ≤ r → 1 ≤ d → 0 < ε → ε < 1 / 100 → 0 < A →
    ∃ B0 : ℕ, ∀ B : ℕ, B0 ≤ B → LevelThirdUnfn (pieceFn s X b r B (ε / 10)) b r d ε A

/-- **Node N♯** (proof of `thm:level-signed`, l.2014–2016): "the part `ν^♯` with
`max(t_b,t_♭) > G` costs `O(N n^{C₀+2} G^{-1/2})` trivially". -/
def SignedSharpTrivial (s : SW) : Prop := PieceWF s .sharp ∧ PieceUnf s .sharp

/-- **Node N_sm** (l.2019–2021): "the isolated terms vanish on `[N/b,N)`, and the square term
`t k² u` has total mass `O(N^{1/2+δ₀} G² n^{2C₀})`" (plus the shell reduction below `N/b`). -/
def SignedSmallTerms (s : SW) : Prop := PieceWF s .small ∧ PieceUnf s .small

/-- **Node N_I** (l.2021–2031): `ν^♭_I` "reduces in `eq:full-level-wf` and
`eq:full-level-unfactored` to Theorem `thm:typeI-level-one`" (rows `k = teu ≤ N^{4δ₀}`,
`|α_k| ≤ τ₉(k)`, truncation `|λ_q| > n^{B₁}`). -/
def SignedTypeI (s : SW) : Prop := PieceWF s .typeI ∧ PieceUnf s .typeI

/-- **Node N_II** (l.2033–2081): `ν^♭_II`, both variables `> U` (`B2Identity.mu_typeII_shape`,
`liouville_typeII_shape`): high parts by Steps 2–3 of `prop:high-full`, terminal cylinders by
Steps 1, 3, 4 of `prop:term-full` and `prop:base-endblock-char-signed` (App. A). -/
def SignedTypeII (s : SW) : Prop := PieceWF s .typeII ∧ PieceUnf s .typeII

/-! ## 6. Assembly -/

lemma pieceWF_combine (s : SW) (hS : PieceWF s .sharp) (hI : PieceWF s .typeI)
    (hII : PieceWF s .typeII) (hsm : PieceWF s .small)
    (b r d C0 : ℕ) (ε A : ℝ) (hb : 2 ≤ b) (hr : 2 ≤ r) (hd : 1 ≤ d) (hC0 : 1 ≤ C0)
    (hε : 0 < ε) (hε' : ε < 1 / 100) (hA : 0 < A) :
    LevelHalfWF s.real b r d C0 ε A := by
  obtain ⟨B1, h1⟩ := hS b r d C0 ε A hb hr hd hC0 hε hε' hA
  obtain ⟨B2, h2⟩ := hI b r d C0 ε A hb hr hd hC0 hε hε' hA
  obtain ⟨B3, h3⟩ := hII b r d C0 ε A hb hr hd hC0 hε hε' hA
  obtain ⟨B4, h4⟩ := hsm b r d C0 ε A hb hr hd hC0 hε hε' hA
  set B := max (max B1 B2) (max B3 B4)
  have g1 := h1 B (by omega)
  have g2 := h2 B (by omega)
  have g3 := h3 B (by omega)
  have g4 := h4 B (by omega)
  rw [levelHalfWF_iff]
  refine levelHalfWFn_add (f1 := fun n m => pieceFn s .sharp b r B (ε / 10) n m
      + pieceFn s .typeI b r B (ε / 10) n m + pieceFn s .typeII b r B (ε / 10) n m)
    (f2 := pieceFn s .small b r B (ε / 10)) ?_ ?_ g4
  · exact fun n m hm _ => s.decomp_real b r B (ε / 10) n m hm
  refine levelHalfWFn_add (f1 := fun n m => pieceFn s .sharp b r B (ε / 10) n m
      + pieceFn s .typeI b r B (ε / 10) n m)
    (f2 := pieceFn s .typeII b r B (ε / 10)) (fun _ _ _ _ => rfl) ?_ g3
  exact levelHalfWFn_add (f1 := pieceFn s .sharp b r B (ε / 10)) (f2 := pieceFn s .typeI b r B (ε / 10))
    (fun _ _ _ _ => rfl) g1 g2

lemma pieceUnf_combine (s : SW) (hS : PieceUnf s .sharp) (hI : PieceUnf s .typeI)
    (hII : PieceUnf s .typeII) (hsm : PieceUnf s .small)
    (b r d : ℕ) (ε A : ℝ) (hb : 2 ≤ b) (hr : 2 ≤ r) (hd : 1 ≤ d)
    (hε : 0 < ε) (hε' : ε < 1 / 100) (hA : 0 < A) :
    LevelThirdUnfactored s.real b r d ε A := by
  obtain ⟨B1, h1⟩ := hS b r d ε A hb hr hd hε hε' hA
  obtain ⟨B2, h2⟩ := hI b r d ε A hb hr hd hε hε' hA
  obtain ⟨B3, h3⟩ := hII b r d ε A hb hr hd hε hε' hA
  obtain ⟨B4, h4⟩ := hsm b r d ε A hb hr hd hε hε' hA
  set B := max (max B1 B2) (max B3 B4)
  have g1 := h1 B (by omega)
  have g2 := h2 B (by omega)
  have g3 := h3 B (by omega)
  have g4 := h4 B (by omega)
  rw [levelThirdUnfactored_iff]
  refine levelThirdUnfn_add (f1 := fun n m => pieceFn s .sharp b r B (ε / 10) n m
      + pieceFn s .typeI b r B (ε / 10) n m + pieceFn s .typeII b r B (ε / 10) n m)
    (f2 := pieceFn s .small b r B (ε / 10)) ?_ ?_ g4
  · exact fun n m hm _ => s.decomp_real b r B (ε / 10) n m hm
  refine levelThirdUnfn_add (f1 := fun n m => pieceFn s .sharp b r B (ε / 10) n m
      + pieceFn s .typeI b r B (ε / 10) n m)
    (f2 := pieceFn s .typeII b r B (ε / 10)) (fun _ _ _ _ => rfl) ?_ g3
  exact levelThirdUnfn_add (f1 := pieceFn s .sharp b r B (ε / 10)) (f2 := pieceFn s .typeI b r B (ε / 10))
    (fun _ _ _ _ => rfl) g1 g2

/-- The four named nodes for one signed weight. -/
structure SignedNodes (s : SW) : Prop where
  sharp : SignedSharpTrivial s
  small : SignedSmallTerms s
  typeI : SignedTypeI s
  typeII : SignedTypeII s

/-- **Theorem 1.1(b2) (`thm:level-signed`), well-factorable part `SpecB1B5.SpecB2_wf`**, from the
named nodes for `μ` and `λ`. -/
theorem specB2_wf_of_nodes (hμ : SignedNodes .mu) (hlam : SignedNodes .liou)
    (b r d C0 : ℕ) (ε A : ℝ) : SpecB2_wf b r d C0 ε A := by
  intro hb hr hd hC0 hε hε' hA
  exact ⟨pieceWF_combine .mu hμ.sharp.1 hμ.typeI.1 hμ.typeII.1 hμ.small.1 b r d C0 ε A
      hb hr hd hC0 hε hε' hA,
    pieceWF_combine .liou hlam.sharp.1 hlam.typeI.1 hlam.typeII.1 hlam.small.1 b r d C0 ε A
      hb hr hd hC0 hε hε' hA⟩

/-- **Theorem 1.1(b2) (`thm:level-signed`), unfactored part `SpecB1B5.SpecB2_unfactored`**, from
the named nodes for `μ` and `λ`. -/
theorem specB2_unfactored_of_nodes (hμ : SignedNodes .mu) (hlam : SignedNodes .liou)
    (b r d : ℕ) (ε A : ℝ) : SpecB2_unfactored b r d ε A := by
  intro hb hr hd hε hε' hA
  exact ⟨pieceUnf_combine .mu hμ.sharp.2 hμ.typeI.2 hμ.typeII.2 hμ.small.2 b r d ε A
      hb hr hd hε hε' hA,
    pieceUnf_combine .liou hlam.sharp.2 hlam.typeI.2 hlam.typeII.2 hlam.small.2 b r d ε A
      hb hr hd hε hε' hA⟩

end D1220.B2
