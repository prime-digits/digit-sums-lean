import DigitSums.H1.D1220.B2Conv
import DigitSums.H1.D1220.B3Sampler
import DigitSums.H1.D1220.B3Linear

/-!
# D1220.B2 — the Type II node `SignedTypeII` split into the paper's named pieces

Paper 1 v4.3, proof of `thm:level-signed` (Theorem 1.1(b2)), the paragraph on `ν^♭_II`
(l.2033–2081).  `ν^♭_II(m) = Σ_t ν(t) Σ_{tuv=m} α_u β_v` (`(uv,W) = 1`, `u, v ≥ N^{δ₀}`);
its weight is `wII = pieceFn s .typeII` (`B2Assembly`, proved equal to the convolution
`g * (X_II χ_W)` in `B2Conv.typeII_conv`).  The paper's argument has these parts:

* shell reduction (l.2011: "perform the shell reduction of Section `sec:full-level`, keeping
  all `m`"; l.1500–1503): the low tail `m < N^{1-ε/4}` is trivial
  → **`Node_IITail`** (no cancellation; the weight is divisor bounded);
* `F = Σ_i H_i + H_heavy + T` on each top shell, an identity of digit functions (l.2035–2037,
  prop:struct-decomp) → **`D1220.B3.Node_StructDecomp`** (reused verbatim from the (b3) row;
  it is unsigned and mentions no weight);
* high parts `E` (first bullet, l.2040–2049): Steps 2–3 of prop:high-full applied for each `t`
  to `(u,v) ↦ E(tuv)` → **`Node_SignedHighII`**, stated for every function of the sampler class
  with the bound `n^C N (M u^{1/2} + (M + M₀) b^{-cn})` of prop:high-full;
* bad specializations and endpoint cells "cost the same by [Shiu1980]" (l.2037–2039)
  → **`Node_IICellTriv`** (no cancellation);
* terminal cylinders (second bullet, l.2050–2081) → **`Node_IITerminal`**, for every
  well-formed terminal combination (no polynomial cell, no sampler).  The appendix input of this
  bullet, Proposition A.1 (`prop:base-endblock-char-signed`, l.2565–2575), is stated faithfully
  as **`Spec_SignedEndblockChar`** below; the split of `Node_IITerminal` into A.1 and the signed
  steps of prop:term-full is in `B2IITerminal.lean`.

All nodes are stated for both displays (`eq:full-level-wf`, `eq:full-level-unfactored`).
-/

namespace D1220.B2

open SpecB1B5 ArithmeticFunction
open scoped BigOperators Classical
open Finset

/-! ## 1. The Type II weight and the two level functionals -/

/-- The Type II weight `ν^♭_II` at scale `N = b^n`, `δ₀ = ε/10`, `G = n^B`. -/
noncomputable def wII (s : SW) (b r B : ℕ) (ε : ℝ) (n : ℕ) : ℕ → ℝ :=
  pieceFn s .typeII b r B (ε / 10) n

/-- Left side of `eq:full-level-wf` for weight `w`, test `G`, interval `I`. -/
noncomputable def wfL (w : ℕ → ℝ) (W : ℕ) (G : ℕ → ℂ) (I : Finset ℕ) (a : ℤ) (Q0 : ℝ)
    (lam : ℕ → ℂ) : ℝ :=
  ‖∑ q ∈ (Icc 1 ⌊Q0⌋₊).filter (fun q => Nat.Coprime q W ∧ Nat.Coprime q a.natAbs),
    lam q * deltaDisc w G I q (a.natAbs % q)‖

/-- Left side of `eq:full-level-unfactored` for weight `w`, test `G`, interval `I`, moduli
`q ≤ Qt`. -/
noncomputable def unfL (w : ℕ → ℝ) (W : ℕ) (G : ℕ → ℂ) (I : Finset ℕ) (Qt : ℕ) : ℝ :=
  ∑ q ∈ (Icc 1 Qt).filter (fun q => Nat.Coprime q W),
    maxUnitNorm q (fun a => deltaDisc w G I q a)

/-- `⌊N^{1/3-ε}⌋`, the modulus range of `eq:full-level-unfactored`. -/
noncomputable def Qthird (b n : ℕ) (ε : ℝ) : ℕ := ⌊((b ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 3 - ε)⌋₊

/-- Admissible data of `eq:full-level-wf` at scale `n`. -/
def WFData (b C0 n : ℕ) (ε : ℝ) (a : ℤ) (Q0 : ℝ) (lam : ℕ → ℂ) : Prop :=
  a ≠ 0 ∧ 1 ≤ Q0 ∧ Q0 ≤ ((b ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - ε) ∧ IsWellFactorable Q0 C0 lam

/-- **Both displays bounded by `X`**: the `eq:full-level-wf` sum (every admissible `a, Q₀, λ`)
and the `eq:full-level-unfactored` sum of `ν^♭_II · G` over `I` are at most `X`. -/
def BothLE (s : SW) (b r B C0 : ℕ) (ε : ℝ) (n : ℕ) (G : ℕ → ℂ) (I : Finset ℕ) (X : ℝ) : Prop :=
  (∀ (a : ℤ) (Q0 : ℝ) (lam : ℕ → ℂ), WFData b C0 n ε a Q0 lam →
      wfL (wII s b r B ε n) (radNat (b * r)) G I a Q0 lam ≤ X) ∧
    unfL (wII s b r B ε n) (radNat (b * r)) G I (Qthird b n ε) ≤ X

/-! ## 2. The nodes -/

/-- **`Node_IITail`** (shell reduction, l.2011 and l.1500–1503): the integers
`m < b^{n - ⌊εn/4⌋}` contribute `≪ N n^{-A}` to both displays, for every `1`-bounded test
function.  No cancellation: `|ν^♭_II| ≤ τ_K` pointwise, and the trivial count of `m ≡ a (q)`
below `N^{1-ε/4}` saves a power of `N`. -/
def Node_IITail (s : SW) : Prop :=
  ∀ (b r C0 : ℕ) (ε A : ℝ), 2 ≤ b → 2 ≤ r → 1 ≤ C0 → 0 < ε → ε < 1 / 100 → 0 < A →
    ∃ B0 : ℕ, ∀ B : ℕ, B0 ≤ B → ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (G : ℕ → ℂ), (∀ m, ‖G m‖ ≤ 1) →
      ∀ (L R : ℕ), 1 ≤ L → L ≤ R → R ≤ b ^ n →
        BothLE s b r B C0 ε n G ((Ico L R).filter (fun m => m < b ^ (n - ⌊ε * n / 4⌋₊)))
          (C * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A))

/-- A shell `[b^{j-1}, b^j)` of the shell reduction: `n - εn/4 ≤ j ≤ n`, and the interval
`[L, R)` inside it. -/
def ShellIv (b n j : ℕ) (ε : ℝ) (L R : ℕ) : Prop :=
  1 ≤ j ∧ j ≤ n ∧ (n : ℝ) - ε * n / 4 ≤ j ∧ b ^ (j - 1) ≤ L ∧ L ≤ R ∧ R ≤ b ^ j

/-- **`Node_SignedHighII`** (first bullet, l.2040–2049): Steps 2–3 of prop:high-full for
`ν^♭_II`.  For every function `E` of the sampler class (hypotheses of prop:sampler,
`D1220.B3.SamplerClass`) on a shell `[b^{j-1}, b^j)`, both displays for `ν^♭_II · E` are
`≪ n^C N (M_E u^{1/2} + (M_E + M_0) b^{-cn})`, the bound of prop:high-full; the exponents
`C, c` do not depend on `B` (`k, k'` are chosen from them before `B`, l.1747–1750, l.2013), the
multiplicative constant may.  As in the paper
(l.2046–2049): the dispersion and the joint recurrence are run for each `t` (`N/t`, residues
`a_q \bar t`, slopes `t u_i M_mod` with `t_b ≤ G`, rem:nonunit-slopes, lem:joint with
`kt ≤ T_0^{160} G`), they bound direct sums uniformly in the residues, and they replace
Step 0 via `Σ_q c_q φ(q)^{-1} Σ_{(m,q)=1} = E_{(a'_q)} Σ_q c_q Σ_{m ≡ a'_q (q)}`.
Parameter order as in prop:sampler / `Node_SamplerTypeI`: `w` first. -/
def Node_SignedHighII (s : SW) : Prop :=
  ∀ (b r C0 : ℕ) (ε : ℝ), 2 ≤ b → 2 ≤ r → 1 ≤ C0 → 0 < ε → ε < 1 / 100 →
  ∀ (D : ℕ) (κs : ℝ), 2 ≤ D → 0 < κs → κs < 1 / 4 →
  ∃ w0 : ℝ, 0 < w0 ∧ ∀ w : ℝ, 0 < w → w ≤ w0 → ∀ (h S b0 : ℕ), 1 ≤ h →
  ∃ Cx c : ℝ, 0 < c ∧ ∃ B0 : ℕ, ∀ B : ℕ, B0 ≤ B → ∃ C : ℝ, 0 < C ∧
    ∀ (n j : ℕ), 1 ≤ n → ∀ (nB : ℕ) (M M0 u : ℝ) (E : ℕ → ℂ), 0 ≤ M → 0 ≤ M0 → 0 ≤ u →
      D1220.B3.SamplerClass b h j nB b0 D S w κs M M0 u E →
      ∀ (L R : ℕ), ShellIv b n j ε L R →
        BothLE s b r B C0 ε n E (Ico L R)
          (C * (n : ℝ) ^ Cx * ((b ^ n : ℕ) : ℝ) *
            (M * u ^ ((1 : ℝ) / 2) + (M + M0) * (b : ℝ) ^ (-(c * n))))

/-- **`Node_IICellTriv`** (l.2037–2039: bad specializations and endpoint cells "cost the same
by [Shiu1980]"; the parenthesis l.2038–2039 on non-unit classes): a function bounded by `μ_z`
on the cells `z` of depth `l' ≤ ⌈κ j⌉` of the shell contributes `≪ n^{C_5} Σ_z μ_z M_z` to both
displays (the exponent `C_5` is chosen before `B`).  No cancellation (Shiu's bound for the divisor-bounded `ν^♭_II` on `m'` in a unit
class, after fixing `t_b ≤ G`). -/
def Node_IICellTriv (s : SW) : Prop :=
  ∀ (b r C0 : ℕ) (ε : ℝ), 2 ≤ b → 2 ≤ r → 1 ≤ C0 → 0 < ε → ε < 1 / 100 →
    ∃ C5 : ℝ, ∃ B0 : ℕ, ∀ B : ℕ, B0 ≤ B → ∃ C : ℝ, 0 < C ∧
      ∀ (n j : ℕ), 1 ≤ n → ∀ (l' : ℕ), 2 * l' ≤ j → l' ≤ D1220.B3.collar b ε j →
      ∀ (μz : ℕ → ℕ → ℝ) (Eb : ℕ → ℂ), D1220.B3.CellBad b j l' μz Eb →
      ∀ (L R : ℕ), ShellIv b n j ε L R →
        BothLE s b r B C0 ε n Eb (Ico L R) (C * (n : ℝ) ^ C5 * D1220.B3.cellMass b j l' μz)

/-- **`Node_IITerminal`** (second bullet, l.2050–2081): for every well-formed terminal
combination `T` of twisted end-block cylinders on the top cells of a shell (width `κ` of
eq:Q1-kappa, `≤ K_c log n` prescribed digits and runs, per-cell coefficient mass `≤ n^{c_T}`;
`D1220.B3.TermWF`), both displays for `ν^♭_II · T` are `≪ N n^{-A}`; `B` is taken large in terms of `A, K_c, c_T`
(l.2013: "`B` large in terms of `A, C_0, k, k'`").  No polynomial cell and no sampler occur.  Split further in `B2IITerminal.lean` (Prop A.1 and the signed steps of
prop:term-full). -/
def Node_IITerminal (s : SW) : Prop :=
  ∀ (b r C0 : ℕ) (ε A Kc cT : ℝ), 2 ≤ b → 2 ≤ r → 1 ≤ C0 → 0 < ε → ε < 1 / 100 → 0 < A →
    ∃ B0 : ℕ, ∀ B : ℕ, B0 ≤ B → ∃ C : ℝ, 0 < C ∧
      ∀ (n j : ℕ), 1 ≤ n → ∀ (L R : ℕ), ShellIv b n j ε L R →
      ∀ T : List (ℂ × D1220.B3.TwCyl),
        D1220.B3.TermWF b r j (D1220.B3.collar b ε j) (Kc * Real.log j) cT T →
        BothLE s b r B C0 ε n (D1220.B3.termEval b j (D1220.B3.collar b ε j) T) (Ico L R)
          (C * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A))

/-- The named pieces of N_II for one signed weight. -/
structure TypeIIPieces (s : SW) : Prop where
  tail : Node_IITail s
  high : Node_SignedHighII s
  cell : Node_IICellTriv s
  term : Node_IITerminal s

/-- **`Node_IITailF`** — the low tail in the form the paper uses (l.1500–1503, l.2011 "perform
the shell reduction of Section `sec:full-level`"): the shell reduction is done on the whole
weight `ν` (`|ν| ≤ 1`, a trivial count), *before* `ν` is split into `ν^♯, ν^♭_I, ν^♭_II,
ν^♭_sm`; the other three pieces are bounded on the whole interval.  So the tail of `ν^♭_II`
is only needed for the test functions of the theorem (`polyCellTest`, degree `≤ d`).

(`Node_IITail` above asks for *every* 1-bounded test function; for the divisor-bounded
`ν^♭_II` that is not a trivial count — summing `τ_4` over `m ≡ a (q)`, `q ≤ N^{1/2}`, below
`N^{1-ε/4}` needs Shiu's theorem — and the paper does not use it.  `Node_IITailF` is proved
in `B2IITail.lean` from `SignedTypeI s` and the proved `ν^♯`, `ν^♭_sm` nodes.) -/
def Node_IITailF (s : SW) : Prop :=
  ∀ (b r d C0 : ℕ) (ε A : ℝ), 2 ≤ b → 2 ≤ r → 1 ≤ d → 1 ≤ C0 → 0 < ε → ε < 1 / 100 → 0 < A →
    ∃ B0 : ℕ, ∀ B : ℕ, B0 ≤ B → ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n →
      ∀ (t : ℕ) (Q : MvPolynomial (Fin n) ℤ) (Qs : Fin t → MvPolynomial (Fin n) ℤ)
        (vs : Fin t → ℤ), Q.totalDegree ≤ d → (∀ i, (Qs i).totalDegree ≤ d) →
      ∀ (L R : ℕ), 1 ≤ L → L ≤ R → R ≤ b ^ n →
        BothLE s b r B C0 ε n (polyCellTest b r n t Q Qs vs)
          ((Ico L R).filter (fun m => m < b ^ (n - ⌊ε * n / 4⌋₊)))
          (C * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A))

/-- The three Type II pieces that remain open once the tail is proved (`Node_IITailF`,
`B2IITail.lean`). -/
structure TypeIIPiecesHCT (s : SW) : Prop where
  high : Node_SignedHighII s
  cell : Node_IICellTriv s
  term : Node_IITerminal s

theorem TypeIIPieces.toHCT {s : SW} (h : TypeIIPieces s) : TypeIIPiecesHCT s :=
  ⟨h.high, h.cell, h.term⟩

/-! ## 3. Linearity of the two functionals -/

/-- The kernel of `deltaDisc`. -/
noncomputable def dk (w : ℕ → ℝ) (q a m : ℕ) : ℂ :=
  (w m : ℂ) * ((if m % q = a % q then 1 else 0) - (Nat.totient q : ℂ)⁻¹ *
    (if Nat.Coprime m q then 1 else 0))

theorem deltaDisc_eq_dk (w : ℕ → ℝ) (G : ℕ → ℂ) (I : Finset ℕ) (q a : ℕ) :
    deltaDisc w G I q a = ∑ m ∈ I, G m * dk w q a m := by
  unfold deltaDisc dk
  rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs <;> ring

/-- The `eq:full-level-wf` kernel. -/
noncomputable def kwf (w : ℕ → ℝ) (W : ℕ) (a : ℤ) (Q0 : ℝ) (lam : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ q ∈ (Icc 1 ⌊Q0⌋₊).filter (fun q => Nat.Coprime q W ∧ Nat.Coprime q a.natAbs),
    lam q * dk w q (a.natAbs % q) m

theorem wfL_eq (w : ℕ → ℝ) (W : ℕ) (G : ℕ → ℂ) (I : Finset ℕ) (a : ℤ) (Q0 : ℝ)
    (lam : ℕ → ℂ) : wfL w W G I a Q0 lam = ‖∑ m ∈ I, G m * kwf w W a Q0 lam m‖ := by
  unfold wfL kwf
  congr 1
  simp_rw [deltaDisc_eq_dk, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun q _ => by ring

theorem unfL_eq (w : ℕ → ℝ) (W : ℕ) (G : ℕ → ℂ) (I : Finset ℕ) (Qt : ℕ) :
    unfL w W G I Qt = ∑ q ∈ (Icc 1 Qt).filter (fun q => Nat.Coprime q W),
      maxUnitNorm q (fun a => ∑ m ∈ I, G m * dk w q a m) := by
  unfold unfL
  simp_rw [deltaDisc_eq_dk]

theorem wfL_congr (w : ℕ → ℝ) (W : ℕ) {G G' : ℕ → ℂ} (I : Finset ℕ) (a : ℤ) (Q0 : ℝ)
    (lam : ℕ → ℂ) (h : ∀ m ∈ I, G m = G' m) : wfL w W G I a Q0 lam = wfL w W G' I a Q0 lam := by
  rw [wfL_eq, wfL_eq]
  congr 1
  exact Finset.sum_congr rfl fun m hm => by rw [h m hm]

theorem unfL_congr (w : ℕ → ℝ) (W : ℕ) {G G' : ℕ → ℂ} (I : Finset ℕ) (Qt : ℕ)
    (h : ∀ m ∈ I, G m = G' m) : unfL w W G I Qt = unfL w W G' I Qt := by
  rw [unfL_eq, unfL_eq]
  refine Finset.sum_congr rfl fun q _ => D1220.B3.maxUnitNorm_congr fun a => ?_
  exact Finset.sum_congr rfl fun m hm => by rw [h m hm]

theorem wfL_nonneg (w : ℕ → ℝ) (W : ℕ) (G : ℕ → ℂ) (I : Finset ℕ) (a : ℤ) (Q0 : ℝ)
    (lam : ℕ → ℂ) : 0 ≤ wfL w W G I a Q0 lam := norm_nonneg _

theorem unfL_nonneg (w : ℕ → ℝ) (W : ℕ) (G : ℕ → ℂ) (I : Finset ℕ) (Qt : ℕ) :
    0 ≤ unfL w W G I Qt :=
  Finset.sum_nonneg fun _ _ => D1220.B3.maxUnitNorm_nonneg _ _

theorem wfL_add_le (w : ℕ → ℝ) (W : ℕ) (G H : ℕ → ℂ) (I : Finset ℕ) (a : ℤ) (Q0 : ℝ)
    (lam : ℕ → ℂ) :
    wfL w W (fun m => G m + H m) I a Q0 lam ≤ wfL w W G I a Q0 lam + wfL w W H I a Q0 lam := by
  simp only [wfL_eq, add_mul, Finset.sum_add_distrib]
  exact norm_add_le _ _

theorem unfL_add_le (w : ℕ → ℝ) (W : ℕ) (G H : ℕ → ℂ) (I : Finset ℕ) (Qt : ℕ) :
    unfL w W (fun m => G m + H m) I Qt ≤ unfL w W G I Qt + unfL w W H I Qt := by
  simp only [unfL_eq]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q _ => ?_
  simp only [add_mul, Finset.sum_add_distrib]
  exact D1220.B3.maxUnitNorm_add_le _ _ _

theorem wfL_zero (w : ℕ → ℝ) (W : ℕ) (I : Finset ℕ) (a : ℤ) (Q0 : ℝ) (lam : ℕ → ℂ) :
    wfL w W (fun _ => 0) I a Q0 lam = 0 := by
  simp [wfL_eq]

theorem unfL_zero (w : ℕ → ℝ) (W : ℕ) (I : Finset ℕ) (Qt : ℕ) :
    unfL w W (fun _ => 0) I Qt = 0 := by
  rw [unfL_eq]
  refine Finset.sum_eq_zero fun q _ => le_antisymm ?_ (D1220.B3.maxUnitNorm_nonneg _ _)
  exact D1220.B3.maxUnitNorm_le le_rfl fun a _ => by simp

theorem wfL_split (w : ℕ → ℝ) (W : ℕ) (G : ℕ → ℂ) (I : Finset ℕ) (a : ℤ) (Q0 : ℝ)
    (lam : ℕ → ℂ) (P : ℕ → Prop) [DecidablePred P] (key : ℕ → ℕ) (J : Finset ℕ)
    (hkey : ∀ m ∈ I, ¬ P m → key m ∈ J) :
    wfL w W G I a Q0 lam ≤ wfL w W G (I.filter P) a Q0 lam +
      ∑ j ∈ J, wfL w W G ((I.filter (fun m => ¬ P m)).filter (fun m => key m = j)) a Q0 lam := by
  simp only [wfL_eq]
  rw [← Finset.sum_filter_add_sum_filter_not I P]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [← Finset.sum_fiberwise_of_maps_to (g := key) (t := J)]
  · exact norm_sum_le _ _
  · intro m hm
    rw [Finset.mem_filter] at hm
    exact hkey m hm.1 hm.2

theorem unfL_split (w : ℕ → ℝ) (W : ℕ) (G : ℕ → ℂ) (I : Finset ℕ) (Qt : ℕ)
    (P : ℕ → Prop) [DecidablePred P] (key : ℕ → ℕ) (J : Finset ℕ)
    (hkey : ∀ m ∈ I, ¬ P m → key m ∈ J) :
    unfL w W G I Qt ≤ unfL w W G (I.filter P) Qt +
      ∑ j ∈ J, unfL w W G ((I.filter (fun m => ¬ P m)).filter (fun m => key m = j)) Qt := by
  simp only [unfL_eq]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q _ => ?_
  have h : ∀ a, ∑ m ∈ I, G m * dk w q a m = ∑ m ∈ I.filter P, G m * dk w q a m +
      ∑ j ∈ J, ∑ m ∈ (I.filter (fun m => ¬ P m)).filter (fun m => key m = j),
        G m * dk w q a m := by
    intro a
    rw [← Finset.sum_filter_add_sum_filter_not I P]
    congr 1
    rw [Finset.sum_fiberwise_of_maps_to (g := key)]
    intro m hm
    rw [Finset.mem_filter] at hm
    exact hkey m hm.1 hm.2
  rw [D1220.B3.maxUnitNorm_congr h]
  exact (D1220.B3.maxUnitNorm_add_le _ _ _).trans
    (add_le_add le_rfl (D1220.B3.maxUnitNorm_sum_le J q _))

end D1220.B2
