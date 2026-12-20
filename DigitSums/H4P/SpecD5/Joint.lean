import DigitSums.H4P.SpecD5.Window

/-!
# H4P.SpecD5.Joint — frozen statements of the joint-digit results (Paper 4 v8, §1.1, §5)

Statements only, as `def Spec_… : Prop`. Source `d1220-docs/p4v8/Paper-4-source.tex`:
* `thm:lms-all-scales` (l.565–571) ↦ `Spec_thm_lms_all_scales`
* `prop:certified`     (l.574–582) ↦ `Spec_prop_certified`
* `thm:joint`          (l.602–606, setting l.596–600) ↦ `Spec_thm_joint`
* `thm:joint-headline` (l.78–85)   ↦ `Spec_thm_joint_headline`
Definitions: `def:Hpw` (l.548–558), `eq:lms` (l.561–563), certified pairs (l.76, l.558).

Reused from the frozen `H4P/SpecHL.lean`, unchanged (each matches Paper 4 v8 exactly; v8 now
writes position `0` as `x` itself, which is SpecHL's reading R0):
`sb`, `e`, `vM` (`Λ`), `distZ`, `shift` (`x + h^j` with position `0` carrying `x`),
`Sd` (`𝔖_d`), `avgPow` (`‖·‖^s_{L^s(h≤H)}`), `AdmissibleScale` (`X^η ≤ H ≤ X^{1/d}`, reading R1),
`DigitData`, `freqCount` (`X⁻¹ ∑_{X<x≤2X} ∏_{j∈J} 1_{s_{b_j}(P_j(x+h^j)) ≡ a_j (m_j)}
∏_{j=0}^{d} Λ(x+h^j)`), `freqMoment`, `Inputs.DirichletGRH`, `AllCenterL2`.
-/

open Finset Filter MeasureTheory Polynomial

namespace H4P.SpecD5

open H4P.SpecHL

/-! ### Literature inputs -/

/-- **[Alp26]**: "GRH for Dirichlet `L`-functions in the form established in~\cite{Alp26}"
(Paper 4 l.84, l.567, l.605). The paper quotes no statement of [Alp26]; its content as used
(l.239, l.265: every nontrivial zero of every `GL₁` Dirichlet `L(s,χ)`, `ζ` included, has real part
`1/2`) is `H4P.SpecHL.Inputs.DirichletGRH`, reused verbatim. -/
def Lit_Alp26_GRH : Prop := Inputs.DirichletGRH

/-- **[MRT19, Proposition 3.4, parts (i) and (ii)]** as the paper uses it (Remark
`rem:uncond-obstruction`, l.320–322): "Using no GRH input, the local minor-arc `L²` bound of
Matomäki–Radziwiłł–Tao [MRT19, Proposition 3.4, parts (i) and (ii)], with Dirichlet's
approximation theorem at the center of the arc, establishes `eq:all-center-L2` for all
`V ≥ X^{8/33+δ}` (i.e., `θ = 8/33`)". The source text of [MRT19] is not available here, so this
is the paper's own restatement (QUESTION Q-J5), i.e. `AllCenterL2 (8/33)`. -/
def Lit_MRT19_Prop3_4 : Prop := AllCenterL2 (8 / 33)

/-! ### `def:Hpw` (l.548–558) -/

/-- `φ_b(t) = b⁻¹ ∑_{a=0}^{b-1} e(at)`. -/
noncomputable def phiB (b : ℕ) (t : ℝ) : ℂ := (1 / (b : ℂ)) * ∑ a ∈ range b, e ((a : ℝ) * t)

/-- `ĉ_k(x) = ∏_{i=0}^{k-1} φ_b(γ - b^i x)`. -/
noncomputable def chat (b : ℕ) (γ : ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  ∏ i ∈ range k, phiB b (γ - (b : ℝ) ^ i * x)

/-- `F_k(y) = ∑_{r mod b^k} |ĉ_k((y + r)/b^k)|^p`. -/
noncomputable def Fk (b : ℕ) (γ p : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  ∑ r ∈ range (b ^ k), ‖chat b γ k ((y + r) / (b : ℝ) ^ k)‖ ^ p

/-- Hypothesis `H(p, ω)`: `∃ C_H, ∀ k ≥ 1, ∀ y ∈ ℝ, F_k(y) ≤ C_H b^{ωk}`. -/
def HypH (b : ℕ) (γ p ω : ℝ) : Prop :=
  ∃ CH : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ y : ℝ, Fk b γ p k y ≤ CH * (b : ℝ) ^ (ω * k)

/-- `(b, γ)` is certified: `b ≥ 2` (standing assumption of `def:Hpw`), `(b-1)γ ∉ ℤ`, and
`H(p, ω)` for some `1 ≤ p < 2` and `0 ≤ ω < (2-p)/4` (`eq:threshold`). -/
def CertifiedPhase (b : ℕ) (γ : ℝ) : Prop :=
  2 ≤ b ∧ NonRes b γ ∧
    ∃ p ω : ℝ, 1 ≤ p ∧ p < 2 ∧ 0 ≤ ω ∧ ω < (2 - p) / 4 ∧ HypH b γ p ω

/-- The integer pair `(b, m)` is certified: `b ≥ 2`, `m ≥ 2`, `(m, b-1) = 1`, and `(b, t/m)` is
certified for every `1 ≤ t < m`. -/
def CertifiedPair (b m : ℕ) : Prop :=
  2 ≤ b ∧ 2 ≤ m ∧ Nat.Coprime m (b - 1) ∧
    ∀ t : ℕ, 1 ≤ t → t < m → CertifiedPhase b ((t : ℝ) / (m : ℝ))

/-! ### `eq:lms` (l.561–563) -/

/-- `S_χ(α) = ∑_{X<n≤4X} Λ(n) χ(n) e(nα)` (note `4X`, unlike `H4P.SpecHL.Schi`). -/
noncomputable def Schi4 (χ : ℕ → ℂ) (X α : ℝ) : ℂ :=
  ∑ n ∈ Ioc ⌊X⌋₊ ⌊4 * X⌋₊, (vM n : ℂ) * χ n * e (n * α)

/-- `∫_{|α-θ|≤1/V} |S_χ(α)|² dα` (one centre `θ` of `LMS_χ(V) = sup_θ …`; reading J1). -/
noncomputable def lmsAt (χ : ℕ → ℂ) (X V θ : ℝ) : ℝ :=
  ∫ α in Set.Icc (θ - 1 / V) (θ + 1 / V), ‖Schi4 χ X α‖ ^ 2

/-- The digit character `χ(n) = e(γ s_b(n))` on `ℕ`. -/
noncomputable def chiDig (b : ℕ) (γ : ℝ) (n : ℕ) : ℂ := e (γ * (sb b n : ℝ))

/-- **`thm:lms-all-scales` (l.565–571).** Let `b ≥ 2`, `(b,γ)` certified, `χ(n) = e(γ s_b(n))`,
and assume GRH ([Alp26]). For every `β₀ ∈ (0,1]` there are `δ = δ(b,γ,β₀) > 0` and `C` with
`LMS_χ(V) ≤ C X^{1-δ}` for all `X ≥ 2` and `X^{β₀} ≤ V ≤ X` (`sup_θ ≤` written as `∀ θ`). -/
def Spec_thm_lms_all_scales : Prop :=
  ∀ (b : ℕ) (γ : ℝ), 2 ≤ b → CertifiedPhase b γ → Lit_Alp26_GRH →
    ∀ β₀ : ℝ, 0 < β₀ → β₀ ≤ 1 → ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ,
      ∀ X : ℝ, 2 ≤ X → ∀ V : ℝ, X ^ β₀ ≤ V → V ≤ X → ∀ θ : ℝ,
        lmsAt (chiDig b γ) X V θ ≤ C * X ^ (1 - δ)

/-- **`prop:certified` (l.574–582).** Items (1)–(4), with the "Hence" of item (1) as a conjunct. -/
def Spec_prop_certified : Prop :=
  -- (1)
  (∀ b : ℕ, 16 ≤ b → ∀ γ : ℝ, NonRes b γ → CertifiedPhase b γ) ∧
  (∀ b : ℕ, 16 ≤ b → ∀ m : ℕ, 2 ≤ m → Nat.Coprime m (b - 1) → CertifiedPair b m) ∧
  -- (2)
  (∀ γ : ℝ, (∀ z : ℤ, 14 * γ ≠ (z : ℝ)) → 0.055 ≤ distZ (14 * γ - 1 / 2) →
    CertifiedPhase 15 γ) ∧
  -- (3)
  (CertifiedPair 9 3 ∧ CertifiedPair 11 3 ∧ CertifiedPair 12 3 ∧ CertifiedPair 13 5 ∧
    CertifiedPair 14 3 ∧ CertifiedPair 14 5 ∧ CertifiedPair 14 7 ∧ CertifiedPair 15 3 ∧
    CertifiedPair 15 5 ∧ CertifiedPair 15 9) ∧
  -- (4)
  (CertifiedPhase 2 (1 / 8) ∧ CertifiedPhase 2 (1 / 9) ∧ CertifiedPhase 2 (1 / 10) ∧
    CertifiedPhase 2 (1 / 11) ∧ CertifiedPhase 2 (1 / 12) ∧ CertifiedPhase 7 (1 / 5) ∧
    CertifiedPhase 8 (1 / 4) ∧ CertifiedPhase 10 (1 / 4) ∧ CertifiedPhase 10 (1 / 5) ∧
    CertifiedPhase 10 (1 / 7) ∧ CertifiedPhase 10 (1 / 8) ∧ CertifiedPhase 12 (1 / 4))

/-! ### `thm:joint` (setting l.596–600, statement l.602–606) -/

/-- The saving `c_j` of the setting (l.596): `c_j > 0` and
`sup_α |∑_{X<n≤4X} Λ(n) e(t s_{b_j}(P_j(n))/m_j + nα)| ≪ X^{1-c_j}` for all `1 ≤ t < m_j`
(one implied constant for all `X ≥ 2`, `α`, `t`). -/
def GelfondSaving (P : ℤ[X]) (b m : ℕ) (c : ℝ) : Prop :=
  0 < c ∧ ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X → ∀ α : ℝ, ∀ t : ℕ, 1 ≤ t → t < m →
    ‖∑ n ∈ Ioc ⌊X⌋₊ ⌊4 * X⌋₊, (vM n : ℂ) *
        e ((t : ℝ) * (sb b (P.eval (n : ℤ)) : ℝ) / (m : ℝ) + n * α)‖ ≤ C * X ^ (1 - c)

/-- Settledness case (a): `H^j ≥ X^{1 - c_j/2}`. -/
def SettledA (c : ℕ → ℝ) (j H : ℕ) (X : ℝ) : Prop := X ^ (1 - c j / 2) ≤ (H : ℝ) ^ j

/-- `j` is settled at `H` (l.598–600): (a), or (b) `j ≥ 1`, `P_j(t) = t`, `(b_j, m_j)` certified. -/
def Settled (P : ℕ → ℤ[X]) (b m : ℕ → ℕ) (c : ℕ → ℝ) (j H : ℕ) (X : ℝ) : Prop :=
  SettledA c j H X ∨ (1 ≤ j ∧ P j = Polynomial.X ∧ CertifiedPair (b j) (m j))

/-- **`thm:joint` (l.602–606).** Setting: `d ≥ 2`, `η ∈ (0,1/d]`, `1 ≤ s < ∞`, nonempty
`J ⊆ {0,…,d}`, and for `j ∈ J` base `b_j ≥ 2`, nonconstant `P_j` with positive leading
coefficient, `m_j ≥ 2` with `(m_j, b_j-1) = 1`, residue `a_j`; `c_j` any valid saving (reading J3).
Conclusion, for every `H = H(X)` with `X^η ≤ H ≤ X^{1/d}` at which every `j ∈ J \ {min J}` is
settled (for all large `X`; reading R1): `‖count - (∏_{j∈J} m_j⁻¹) 𝔖_d(h)‖_{L^s(h≤H)} = o(1)`.
Inputs (reading J4): under GRH in every case; with [MRT19, Prop. 3.4] instead of GRH when
`2 ≤ d ≤ 4`, `η > 8/33`, and every `j ∈ J \ {min J}` is settled by (a). -/
def Spec_thm_joint : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ η : ℝ, 0 < η → η ≤ 1 / (d : ℝ) → ∀ s : ℝ, 1 ≤ s →
  ∀ (J : Finset ℕ) (hJ : J.Nonempty), J ⊆ range (d + 1) →
  ∀ (P : ℕ → ℤ[X]) (b m a : ℕ → ℕ), DigitData J P b m → (∀ j ∈ J, 2 ≤ m j) →
  ∀ c : ℕ → ℝ, (∀ j ∈ J, GelfondSaving (P j) (b j) (m j) (c j)) →
    (Lit_Alp26_GRH →
      ∀ H : ℝ → ℕ, AdmissibleScale d η H →
        (∀ᶠ X in atTop, ∀ j ∈ J.erase (J.min' hJ), Settled P b m c j (H X) X) →
        Tendsto (fun X => freqMoment d J P b m a s X (H X)) atTop (nhds 0)) ∧
    (Lit_MRT19_Prop3_4 → d ≤ 4 → 8 / 33 < η →
      ∀ H : ℝ → ℕ, AdmissibleScale d η H →
        (∀ᶠ X in atTop, ∀ j ∈ J.erase (J.min' hJ), SettledA c j (H X) X) →
        Tendsto (fun X => freqMoment d J P b m a s X (H X)) atTop (nhds 0))

/-- **`thm:joint-headline` (Theorem A, l.78–85).** `d ≥ 2`, `1 ≤ s < ∞`, `H = ⌊X^{1/d}⌋`; for every
position `0 ≤ j ≤ d`: `b_j ≥ 2`, `m_j ≥ 1`, `(m_j, b_j-1) = 1`, residue `a_j`, nonconstant `P_j` with
positive leading coefficient; at each middle position `1 ≤ j ≤ d-1` with `m_j ≥ 2`, `P_j(t) = t` and
`(b_j, m_j)` certified. Under GRH ([Alp26]):
(i) `‖X⁻¹∑_x ∏_{j=0}^{d} 1_{…} Λ(x+h^j) - (∏_{j=0}^{d} m_j⁻¹) 𝔖_d(h)‖_{L^s(h≤H)} = o(1)`;
(ii) "in particular": there is an exceptional set `E(X) ⊆ ℕ` with `|E(X)| = o(X^{1/d})` such that
the normalised count is `∏_j m_j⁻¹ 𝔖_d(h) + o(1)` uniformly in `1 ≤ h ≤ X^{1/d}`, `h ∉ E(X)`. -/
def Spec_thm_joint_headline : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ s : ℝ, 1 ≤ s →
  ∀ (P : ℕ → ℤ[X]) (b m a : ℕ → ℕ), DigitData (range (d + 1)) P b m →
    (∀ j : ℕ, 1 ≤ j → j ≤ d - 1 → 2 ≤ m j → P j = Polynomial.X ∧ CertifiedPair (b j) (m j)) →
    Lit_Alp26_GRH →
      Tendsto (fun X => freqMoment d (range (d + 1)) P b m a s X ⌊X ^ (1 / (d : ℝ))⌋₊)
        atTop (nhds 0) ∧
      ∃ E : ℝ → Finset ℕ,
        Tendsto (fun X => ((E X).card : ℝ) / X ^ (1 / (d : ℝ))) atTop (nhds 0) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, ∀ h ∈ Icc 1 ⌊X ^ (1 / (d : ℝ))⌋₊, h ∉ E X →
          |freqCount d (range (d + 1)) P b m a X h -
              (∏ j ∈ range (d + 1), (1 / (m j : ℝ))) * Sd d h| ≤ ε

end H4P.SpecD5
