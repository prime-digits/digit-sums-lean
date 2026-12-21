import DigitSums.H4P.SpecHL

/-!
# H4P.SpecD5.SixSpec — frozen statements: Theorem `six-start` and Corollary `six-mark`
(Paper 4 v10.15, `CURRENT/working/Paper-4-source.tex` l. 286–340 and l. 359–372)

Statements only, as `def Spec_… : Prop` (no `theorem`, no `sorry`, no `axiom`).

Reused from the frozen `H4P/SpecHL.lean` (identical to the paper's notation): `win`-free `shift`
(`D_0 = 0`, `D_j(h) = h^j`), `vM` (`Λ`), `nu` (`ν_p(h) = |{0,h,…,h^d} mod p|`), `Sd` (`𝔖_d`,
`𝔖_d(1) = 0` by the obstruction at `2`), `e`, `AllCenterL2` (`eq:all-center-L2`), `avgPow`.

## Reading choices (R-numbers continue those of `SpecHL`)
* **S1 (selectors).** "the selectors of (six-select)": `r ≤ L^C` (`L = log X`), `a mod r`
  (`a < r`), and `I` an integer interval inside `(X,2X]`, i.e. `I = (u,v]` with
  `⌊X⌋ ≤ u ≤ v ≤ ⌊2X⌋` (so `|I| = v - u`, possibly empty or short). The set of selectors is finite;
  the supremum is `⨆` over that finite index type (every value is `≥ 0`).
* **S2 (`Z`, `T`, `W`).** `Z_{r,a}` is the sum of `T_d` (with R0: position `0` carries `Λ(x)`)
  over `x ∈ I`, `x ≡ a (r)`; `T_{r,a}` is the number of `x ∈ I`, `x ≡ a (r)` with all of
  `x + D_j(h)`, `0 ≤ j ≤ d`, prime; `W_I = ∑_{x∈I} ∏_j (log (x + D_j(h)))⁻¹` over all starts.
* **S3 (`σ_{r,a}`).** Exactly the printed definition: `0` unless `𝔖_d(h) > 0` and
  `(a + D_j(h), r) = 1` for all `j`; else `𝔖_d(h)/r · ∏_{p∣r} (1 - ν_p(h)/p)⁻¹`.
* **S4 (uniformity).** "Uniformly for `X^η ≤ H ≤ X^{1/d}` … `≪ L^{-A}`" is the uniform form: one
  constant `K` and one threshold `X₀` (depending on `θ,d,η,s,A,C` and on the hypothesis
  `AllCenterL2 θ`, which is why `AllCenterL2 θ` is a hypothesis of the Spec) such that for every
  real `X ≥ X₀` and every integer `H` with `X^η ≤ H ≤ X^{1/d}` the `L^s(h ≤ H)` norm is `≤ K L^{-A}`.
  (A real `H` is replaced by `⌊H⌋`, as the paper says; `H : ℕ` here.)
* **S5 (`L^s` norm).** `‖g‖_{L^s(h≤H)} = (H⁻¹ ∑_{1≤h≤H} |g h|^s)^{1/s}`, `avgPow` of `SpecHL`.
* **S6 (`six-mark`).** `G = G_X : ℕ → ℂ` may depend on `X` ("fixed before averaging" = independent
  of `h`); the hypotheses are `supp G ⊂ 𝒟 = (X,4X]`, `|G| ≤ L^K`, and for every real `M > 0`
  `sup_α |Ĝ(α)| ≤ c_M X L^{-M}` with `Ĝ(α) = ∑_n G(n) e(nα)`. The constants of the conclusion depend
  on `K` and `(c_M)` only, so the conclusion is uniform in `G`. The marked sum replaces
  `Λ(x + D_u(h))` by `G(x + D_u(h))` and the main term by zero.
* **S7 (second sentence of `six-start`).** "For `|I| ≥ X/(2L^C)` one can replace `1/X` by `r/|I|`"
  is the second conjunct of `Spec_six_start`, for selectors with `2 L^C |I| ≥ X`.
-/

open Finset Filter MeasureTheory

namespace H4P.SpecD5.Six

open H4P.SpecHL

/-- `Z_{r,a}(h)`: the sum in `T_d` over `x ∈ (u,v]`, `x ≡ a (r)`. -/
noncomputable def Zsum (d h r a u v : ℕ) : ℝ :=
  ∑ x ∈ (Ioc u v).filter (fun x => x % r = a % r), ∏ j ∈ range (d + 1), vM (x + shift h j)

/-- `T_{r,a}(h)`: unweighted count of all-prime tuples, `x ∈ (u,v]`, `x ≡ a (r)`. -/
noncomputable def Tcount (d h r a u v : ℕ) : ℝ :=
  (((Ioc u v).filter (fun x => x % r = a % r ∧ ∀ j ∈ range (d + 1), (x + shift h j).Prime)).card : ℝ)

/-- `W_I(h) = ∑_{x∈I} ∏_{j=0}^d (log (x + D_j(h)))⁻¹`. -/
noncomputable def Wint (d h u v : ℕ) : ℝ :=
  ∑ x ∈ Ioc u v, ∏ j ∈ range (d + 1), (Real.log ((x + shift h j : ℕ) : ℝ))⁻¹

/-- `σ_{r,a}(h)` exactly as printed (reading S3). -/
noncomputable def sigmaRA (d h r a : ℕ) : ℝ :=
  if 0 < Sd d h ∧ ∀ j ∈ range (d + 1), Nat.Coprime (a + shift h j) r then
    Sd d h / (r : ℝ) * ∏ p ∈ r.primeFactors, (1 - (nu d h p : ℝ) / (p : ℝ))⁻¹
  else 0

/-- A selector `(r,a,u,v)` of `(six-select)` (reading S1). -/
def Selector (X C : ℝ) (σ : ℕ × ℕ × ℕ × ℕ) : Prop :=
  1 ≤ σ.1 ∧ (σ.1 : ℝ) ≤ Real.log X ^ C ∧ σ.2.1 < σ.1 ∧
    ⌊X⌋₊ ≤ σ.2.2.1 ∧ σ.2.2.1 ≤ σ.2.2.2 ∧ σ.2.2.2 ≤ ⌊2 * X⌋₊

/-- The selector index type. -/
def Sel (X C : ℝ) : Type := {σ : ℕ × ℕ × ℕ × ℕ // Selector X C σ}

/-- The two-term numerator of `Theorem six-start` at one selector:
`|Z - |I|σ| + L^{d+1} |T - W_I σ|`. -/
noncomputable def startNum (d h : ℕ) (X : ℝ) (σ : ℕ × ℕ × ℕ × ℕ) : ℝ :=
  |Zsum d h σ.1 σ.2.1 σ.2.2.1 σ.2.2.2 - ((σ.2.2.2 : ℝ) - σ.2.2.1) * sigmaRA d h σ.1 σ.2.1|
  + Real.log X ^ (d + 1) *
    |Tcount d h σ.1 σ.2.1 σ.2.2.1 σ.2.2.2 -
      Wint d h σ.2.2.1 σ.2.2.2 * sigmaRA d h σ.1 σ.2.1|

/-- `sup_{r,a,I} (…)/X` (the integrand function of `h`), normalisation `1/X`. -/
noncomputable def startSup (d : ℕ) (X C : ℝ) (h : ℕ) : ℝ :=
  ⨆ σ : Sel X C, startNum d h X σ.1 / X

/-- Same with normalisation `r/|I|`, only for selectors with `2 L^C |I| ≥ X` (reading S7);
other selectors contribute `0`. -/
noncomputable def startSupRel (d : ℕ) (X C : ℝ) (h : ℕ) : ℝ :=
  ⨆ σ : Sel X C,
    if X ≤ 2 * Real.log X ^ C * ((σ.1.2.2.2 : ℝ) - σ.1.2.2.1) then
      (σ.1.1 : ℝ) * startNum d h X σ.1 / ((σ.1.2.2.2 : ℝ) - σ.1.2.2.1)
    else 0

/-- `‖g‖_{L^s(h ≤ H)}` (reading S5). -/
noncomputable def lsNorm (H : ℕ) (s : ℝ) (g : ℕ → ℝ) : ℝ := avgPow H s g ^ (1 / s)

/-- **Theorem `six-start` (l. 314–323), Simultaneous starting conditions.**
Assume `eq:all-center-L2` at level `0 ≤ θ < 1/3`. Fix `d ≥ 2`, `θ < η ≤ 1/d`, `1 ≤ s < ∞`.
Uniformly for `X^η ≤ H ≤ X^{1/d}` and fixed `A > 0`, `C ≥ 0`, the `L^s(h ≤ H)` norm of
`sup_{r,a,I} (|Z_{r,a} - |I|σ_{r,a}| + L^{d+1}|T_{r,a} - W_I σ_{r,a}|)/X` is `≪ L^{-A}`;
for `|I| ≥ X/(2L^C)` one may replace `1/X` by `r/|I|`. -/
def Spec_six_start : Prop :=
  ∀ θ : ℝ, 0 ≤ θ → θ < 1 / 3 → AllCenterL2 θ →
  ∀ d : ℕ, 2 ≤ d → ∀ η : ℝ, θ < η → η ≤ 1 / (d : ℝ) → ∀ s : ℝ, 1 ≤ s →
  ∀ A : ℝ, 0 < A → ∀ C : ℝ, 0 ≤ C →
    ∃ K X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ H : ℕ, X ^ η ≤ (H : ℝ) → (H : ℝ) ≤ X ^ (1 / (d : ℝ)) →
      lsNorm H s (startSup d X C) ≤ K * Real.log X ^ (-A) ∧
      lsNorm H s (startSupRel d X C) ≤ K * Real.log X ^ (-A)

/-- The marked sum `∑_{x∈(u,v], x≡a (r)} (∏_{j≠w} Λ(x + D_j(h))) · G(x + D_w(h))`, position `w`
(Corollary `six-mark`: the factor at position `w` is replaced by `G`). -/
noncomputable def Zmark (d w : ℕ) (G : ℕ → ℂ) (h r a u v : ℕ) : ℂ :=
  ∑ x ∈ (Ioc u v).filter (fun x => x % r = a % r),
    (∏ j ∈ (range (d + 1)).erase w, (vM (x + shift h j) : ℂ)) * G (x + shift h w)

/-- `sup_{r,a,I} |Z^G_{r,a}| / X` as a function of `h`. -/
noncomputable def markSup (d w : ℕ) (G : ℕ → ℂ) (X C : ℝ) (h : ℕ) : ℝ :=
  ⨆ σ : Sel X C, ‖Zmark d w G h σ.1.1 σ.1.2.1 σ.1.2.2.1 σ.1.2.2.2‖ / X

/-- `Ĝ(α) = ∑_n G(n) e(nα)` (finite: `G` is supported in `(X,4X]`). -/
noncomputable def Ghat (X : ℝ) (G : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊4 * X⌋₊, G n * e (n * α)

/-- **Corollary `six-mark` (l. 359–363), One marked position.** Under the hypotheses of
`six-start`, replace the factor in any one position `w ≤ d` by `G(x + D_w(h))` and the main term
by zero, where `G` is supported on `𝒟 = (X,4X]`, `|G| ≤ L^K` (`K ≥ 1` fixed) and
`sup_α |Ĝ(α)| ≤ c_M X L^{-M}` for every fixed `M > 0`; the `L^s(h ≤ H)` norm of
`sup_{r,a,I} |Z^G_{r,a}|/X` is `≪ L^{-A}`, the constants depending only on `K` and `(c_M)`. -/
def Spec_six_mark : Prop :=
  ∀ θ : ℝ, 0 ≤ θ → θ < 1 / 3 → AllCenterL2 θ →
  ∀ d : ℕ, 2 ≤ d → ∀ η : ℝ, θ < η → η ≤ 1 / (d : ℝ) → ∀ s : ℝ, 1 ≤ s →
  ∀ A : ℝ, 0 < A → ∀ C : ℝ, 0 ≤ C →
  ∀ K : ℝ, 1 ≤ K → ∀ c : ℝ → ℝ, ∀ w : ℕ, w ≤ d →
    ∃ K₀ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ H : ℕ, X ^ η ≤ (H : ℝ) → (H : ℝ) ≤ X ^ (1 / (d : ℝ)) →
      ∀ G : ℕ → ℂ, (∀ n, G n ≠ 0 → X < n ∧ (n : ℝ) ≤ 4 * X) → (∀ n, ‖G n‖ ≤ Real.log X ^ K) →
        (∀ M : ℝ, 0 < M → ∀ α : ℝ, ‖Ghat X G α‖ ≤ c M * X * Real.log X ^ (-M)) →
        lsNorm H s (markSup d w G X C) ≤ K₀ * Real.log X ^ (-A)

end H4P.SpecD5.Six
