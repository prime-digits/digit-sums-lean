import DigitSums.H4P.SpecD5.SixSpec

/-!
# H4P.SpecD5.DistinctDegSpec — frozen statement of `thm:distinct-deg-uncond`
(Paper 4 staged `series/H4/final-1217/v10.21/H4-final-v10.21.tex`, Subsection 4.2, l. 505–511)

Statement only, as `def Spec_thm_distinct_deg_uncond : Prop` (no `theorem`, no `sorry`, no `axiom`).

Reused unchanged: `H4P.SpecHL.{sb, vMZ, DigitData}` and `H4P.SpecD5.Six.{Selector, Sel}`.

## Reading choices (numbering continues `SixSpec`)
* **DD1 (`D_0`).** `D : ℕ → ℤ[X]`; only `D 1,…,D m` are used. The paper's `D_0 ≡ 0` is `Dv D 0 h = 0`.
* **DD2 (hypotheses on `D`).** `D_j(0) = 0` and `2 ≤ e_1 < e_2 < … < e_m = d` with
  `e_j = natDegree (D j)`, `d = e_m` (`e_j` strictly increasing is the paper's "distinct positive
  degrees"). `η ∈ (0,1/d]` and `e_1 η > 2/15`.
* **DD3 (`c_𝐃`).** "Choose `c_𝐃 > 0` small enough that `|D_j(h)| ≤ X/2` for `1 ≤ j ≤ m`,
  `1 ≤ h ≤ c_𝐃 X^{1/d}` when `X` is large" is the hypothesis on `cD` (eventually in `X`).
* **DD4 (digit data).** `H4P.SpecHL.DigitData (range (m+1)) P b mm`: nonconstant `P_j` with positive
  leading coefficient, `b_j ≥ 2`, `m_j ≥ 1`, `(m_j, b_j-1) = 1`, for `0 ≤ j ≤ m`. The residues of
  the digits are `ad j` (the paper's `a_j`); the class modulo `r` is `a` (the paper's `a`).
* **DD5 (selectors).** As reading S1 of `SixSpec`: `(r,a,u,v) ∈ Six.Sel X C`, `I = (u,v]`,
  `|I| = v - u`, `⌊X⌋ ≤ u ≤ v ≤ ⌊2X⌋`, `1 ≤ r ≤ L^C`, `a < r`; `sup` is `⨆` over that finite type.
* **DD6 (`L^s` norm).** `H⁻¹ ∑_{1 ≤ h ≤ H, Δ_𝐃(h) ≠ 0} |g h|^s` to the power `1/s`
  (paper: "`L^s` is normalized by `H⁻¹` over `{1 ≤ h ≤ H : Δ_𝐃(h) ≠ 0}`").
* **DD7 (`𝔖_𝐃`, `σ`).** Mathlib `tprod` over `Nat.Primes`, as `SpecHL.Sd`. `σ_{r,a}^𝐃(h)` is the
  printed definition: `0` unless `gcd(∏_{j=0}^m (a + D_j(h)), r) = 1`, else
  `r⁻¹ ∏_{p|r}(1-1/p)^{-(m+1)} ∏_{p∤r}(1-ν_p/p)(1-1/p)^{-(m+1)}`.
* **DD8 (entries).** `x + D_j(h)` is formed in `ℤ`; `vMZ`, `sb` read it through `toNat`, which is the
  paper's value whenever `x + D_j(h) ≥ 1`, guaranteed by DD3 (`|D_j(h)| ≤ X/2 < x`).
-/

open Finset Filter Polynomial

namespace H4P.SpecD5.DD

open H4P.SpecHL

/-- `D_j(h)` with `D_0 ≡ 0` (DD1). -/
noncomputable def Dv (D : ℕ → ℤ[X]) (j h : ℕ) : ℤ := if j = 0 then 0 else (D j).eval (h : ℤ)

/-- `Δ_𝐃(h) = ∏_{0≤i<j≤m} (D_j(h) - D_i(h))`. -/
noncomputable def Disc (D : ℕ → ℤ[X]) (m h : ℕ) : ℤ :=
  ∏ i ∈ range (m + 1), ∏ j ∈ (range (m + 1)).filter (fun j => i < j), (Dv D j h - Dv D i h)

/-- `ν_p^𝐃(h) = |{0, D_1(h), …, D_m(h)} mod p|`. -/
noncomputable def nuD (D : ℕ → ℤ[X]) (m h p : ℕ) : ℕ :=
  ((range (m + 1)).image (fun j => ((Dv D j h : ℤ) : ZMod p))).card

/-- `𝔖_𝐃(h) = ∏_p (1 - ν_p^𝐃(h)/p)(1-1/p)^{-(m+1)}`. -/
noncomputable def SD (D : ℕ → ℤ[X]) (m h : ℕ) : ℝ :=
  ∏' p : Nat.Primes, (1 - (nuD D m h p : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ (m + 1)

/-- `σ_{r,a}^𝐃(h)` as printed (DD7). -/
noncomputable def sigD (D : ℕ → ℤ[X]) (m h r a : ℕ) : ℝ :=
  if Int.gcd (∏ j ∈ range (m + 1), ((a : ℤ) + Dv D j h)) (r : ℤ) = 1 then
    (1 / (r : ℝ)) * ∏' p : Nat.Primes,
      (if (p : ℕ) ∣ r then (1 - 1 / (p : ℝ)) ^ (-((m + 1 : ℕ) : ℤ))
       else (1 - (nuD D m h p : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ (m + 1))
  else 0

/-- `Z_{r,a,I}^{𝐃,𝐚}(X;h)` for `I = (u,v]`: the sum over `x ∈ I`, `x ≡ a (r)` of
`∏_{j=0}^m 1_{s_{b_j}(P_j(x+D_j(h))) ≡ ad_j (m_j)} Λ(x + D_j(h))`. -/
noncomputable def ZD (D : ℕ → ℤ[X]) (m : ℕ) (P : ℕ → ℤ[X]) (b mm ad : ℕ → ℕ)
    (h r a u v : ℕ) : ℝ :=
  ∑ x ∈ (Ioc u v).filter (fun x => x % r = a % r),
    (∏ j ∈ range (m + 1),
      if sb (b j) ((P j).eval ((x : ℤ) + Dv D j h)) % mm j = ad j % mm j then (1 : ℝ) else 0) *
    ∏ j ∈ range (m + 1), vMZ ((x : ℤ) + Dv D j h)

/-- `X⁻¹ |Z - |I| σ ∏_j m_j⁻¹|` at the selector `σ = (r,a,u,v)`. -/
noncomputable def ddNum (D : ℕ → ℤ[X]) (m : ℕ) (P : ℕ → ℤ[X]) (b mm ad : ℕ → ℕ) (X : ℝ)
    (σ : ℕ × ℕ × ℕ × ℕ) (h : ℕ) : ℝ :=
  |ZD D m P b mm ad h σ.1 σ.2.1 σ.2.2.1 σ.2.2.2 -
      ((σ.2.2.2 : ℝ) - σ.2.2.1) * sigD D m h σ.1 σ.2.1 * ∏ j ∈ range (m + 1), (1 / (mm j : ℝ))| / X

/-- `sup_{r ≤ L^C, a mod r, I ⊂ (X,2X]}` of the above, as a function of `h`. -/
noncomputable def ddSup (D : ℕ → ℤ[X]) (m : ℕ) (P : ℕ → ℤ[X]) (b mm ad : ℕ → ℕ) (X C : ℝ)
    (h : ℕ) : ℝ :=
  ⨆ σ : Six.Sel X C, ddNum D m P b mm ad X σ.1 h

/-- `‖g‖_{L^s(1 ≤ h ≤ H, Δ_𝐃(h) ≠ 0)}` (DD6). -/
noncomputable def ddNorm (D : ℕ → ℤ[X]) (m H : ℕ) (s : ℝ) (g : ℕ → ℝ) : ℝ :=
  ((1 / (H : ℝ)) * ∑ h ∈ (Icc 1 H).filter (fun h => Disc D m h ≠ 0), |g h| ^ s) ^ (1 / s)

/-- **`thm:distinct-deg-uncond` (Paper 4 v10.21, Subsection 4.2, l. 505–511).**
Fix `m ≥ 1`, `𝐃 = (D_1,…,D_m)` in `ℤ[t]` with `D_j(0) = 0` and distinct positive degrees
`2 ≤ e_1 < … < e_m = d`, `1 ≤ s < ∞`, `η ∈ (0,1/d]` with `e_1 η > 2/15`; `c_𝐃 > 0` small enough that
`|D_j(h)| ≤ X/2` (`1 ≤ j ≤ m`, `1 ≤ h ≤ c_𝐃 X^{1/d}`, `X` large). For `0 ≤ j ≤ m`: digit data
(`b_j ≥ 2`, `m_j ≥ 1`, `(m_j, b_j-1) = 1`, `a_j`, nonconstant `P_j`, positive leading coefficient).
Then with no GRH input, for every fixed `A > 0`, `C ≥ 0`, uniformly for `c_𝐃 X^η ≤ H ≤ c_𝐃 X^{1/d}`,
`‖sup_{r ≤ L^C, a, I} X⁻¹ |Z - |I| σ ∏ m_j⁻¹|‖_{L^s(1 ≤ h ≤ H, Δ_𝐃(h) ≠ 0)} ≪ L^{-A}`
(`L = log X`; one constant `K`, one threshold `X₀`, reading S4 of `SixSpec`). -/
def Spec_thm_distinct_deg_uncond : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (D : ℕ → ℤ[X]) (d : ℕ),
    (∀ j ∈ Icc 1 m, (D j).eval 0 = 0) →
    (∀ j ∈ Icc 1 m, ∀ k ∈ Icc 1 m, j < k → (D j).natDegree < (D k).natDegree) →
    2 ≤ (D 1).natDegree → (D m).natDegree = d →
    ∀ s : ℝ, 1 ≤ s → ∀ η : ℝ, 0 < η → η ≤ 1 / (d : ℝ) → 2 / 15 < ((D 1).natDegree : ℝ) * η →
    ∀ cD : ℝ, 0 < cD →
      (∀ᶠ X : ℝ in atTop, ∀ j ∈ Icc 1 m, ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ cD * X ^ (1 / (d : ℝ)) →
        |(((D j).eval (h : ℤ) : ℤ) : ℝ)| ≤ X / 2) →
    ∀ (P : ℕ → ℤ[X]) (b mm ad : ℕ → ℕ), DigitData (range (m + 1)) P b mm →
    ∀ A : ℝ, 0 < A → ∀ C : ℝ, 0 ≤ C →
      ∃ K X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ H : ℕ,
        cD * X ^ η ≤ (H : ℝ) → (H : ℝ) ≤ cD * X ^ (1 / (d : ℝ)) →
          ddNorm D m H s (ddSup D m P b mm ad X C) ≤ K * Real.log X ^ (-A)

end H4P.SpecD5.DD
