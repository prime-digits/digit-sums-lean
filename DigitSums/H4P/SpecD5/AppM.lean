import DigitSums.H4P.SpecD5.Window

/-!
# H4P.SpecD5.AppM — frozen statements of Paper 4 v8, Appendix M

Statements only, as `def Spec_… : Prop`. Source `d1220-docs/p4v8/Paper-4-source.tex`:
* `thm:carry-contraction` (l.1718–1731) ↦ `Spec_thm_carry_contraction`
* `lem:sublattice-l1`     (l.1824–1843) ↦ `Spec_lem_sublattice_l1`
* `thm:k3-dual-axis`      (l.1894–1910) ↦ `Spec_thm_k3_dual_axis`
* `thm:quad-type2`        (l.1969–2002) ↦ `Spec_thm_quad_type2`
* `cor:quad-type2-short`  (l.2053–2082) ↦ `Spec_cor_quad_type2_short`
Definitions: App. M preamble (l.1620–1643), `eq:carry-mat-def` (l.1647–1651),
`lem:carry-automaton` (l.1655–1681), `E_k, C_k` (l.1886–1892), §M.4 preamble (l.1955).

Reused from `H4P/SpecHL.lean`: `sb`, `e`, `distZ`. From `Window`: `NonRes`, `quadZ`.
`ghat` below is the same formula as `Intake.Q12344.CarryAutocorr.gHat` (not imported: intake
modules are not part of the frozen spec). The intake's `carryMat` and `lambda3` are DIFFERENT
objects (another indexing of the carry transducer, and an explicit upper bound for the
contraction) and are not reused.
-/

open Finset Filter Polynomial

namespace H4P.SpecD5

open H4P.SpecHL

/-! ### Appendix M preamble (l.1620–1643) -/

/-- `ĝ_W(t) = b^{-W} ∑_{r=0}^{b^W-1} g_W(r) e(-rt/b^W)`, `g_W(r) = e(γ s_b(r mod b^W))`;
`t ∈ ℤ` (the formula is `b^W`-periodic in `t`). -/
noncomputable def ghat (b : ℕ) (γ : ℝ) (W : ℕ) (t : ℤ) : ℂ :=
  (1 / ((b : ℂ) ^ W)) * ∑ r ∈ range (b ^ W),
    e (γ * (sb b ((r % b ^ W : ℕ) : ℤ) : ℝ)) * e (-((r : ℝ) * (t : ℝ) / ((b : ℝ) ^ W)))

/-- `‖ĝ_m‖₁ = ∑_{t mod b^m} |ĝ_m(t)|`. -/
noncomputable def ghatL1 (b : ℕ) (γ : ℝ) (m : ℕ) : ℝ := ∑ t ∈ range (b ^ m), ‖ghat b γ m t‖

/-- `η₁(b,γ) = limsup_{m→∞} log ‖ĝ_m‖₁ / (m log b)` (Mathlib `limsup` in `ℝ`; the sequence is
bounded, in `[0, 1/2]`, so this is the true limsup). -/
noncomputable def eta1 (b : ℕ) (γ : ℝ) : ℝ :=
  limsup (fun m : ℕ => Real.log (ghatL1 b γ m) / ((m : ℝ) * Real.log b)) atTop

/-- `α_comp(b) = min_{p^e ∥ b} log(p^e)/log b` (value `1` if `b` has no prime factor). -/
noncomputable def alphaComp (b : ℕ) : ℝ :=
  if h : b.primeFactors.Nonempty then
    b.primeFactors.inf' h (fun p => Real.log ((p : ℝ) ^ (b.factorization p)) / Real.log b)
  else 1

/-- Fejér kernel `K_S(θ) = |S⁻¹ ∑_{s=0}^{S-1} e(sθ)|²`. -/
noncomputable def KS (S : ℕ) (θ : ℝ) : ℝ :=
  ‖(1 / (S : ℂ)) * ∑ s ∈ range S, e ((s : ℝ) * θ)‖ ^ 2

/-- `D_S(θ) = min(1, 1/(S‖θ‖))`, read as `1` when `‖θ‖ = 0` (reading M1). -/
noncomputable def DS (S : ℕ) (θ : ℝ) : ℝ :=
  if distZ θ = 0 then 1 else min 1 (1 / ((S : ℝ) * distZ θ))

/-! ### Carry matrices (`eq:carry-mat-def`, `lem:carry-automaton`) -/

/-- `M(d)_{c',c} = b⁻¹ ∑_{x=0}^{b-1} 1_{⌊(x+d+c)/b⌋ = c'} e(γ(d + c - bc'))`. -/
noncomputable def carryM (b : ℕ) (γ : ℝ) (d : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun c' c => (1 / (b : ℂ)) * ∑ x ∈ range b,
    if (x + d + (c : ℕ)) / b = (c' : ℕ) then
      e (γ * ((d : ℝ) + ((c : ℕ) : ℝ) - (b : ℝ) * ((c' : ℕ) : ℝ))) else 0

/-- `‖M‖₁ = max_c (|M_{0,c}| + |M_{1,c}|)`. -/
noncomputable def norm1 (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  max (‖M 0 0‖ + ‖M 1 0‖) (‖M 0 1‖ + ‖M 1 1‖)

/-- `λ̄₃(b,γ) = b⁻³ ∑_{d₂,d₁,d₀} ‖M(d₂)M(d₁)M(d₀)‖₁`. -/
noncomputable def lambda3bar (b : ℕ) (γ : ℝ) : ℝ :=
  (1 / (b : ℝ) ^ 3) * ∑ d₂ ∈ range b, ∑ d₁ ∈ range b, ∑ d₀ ∈ range b,
    norm1 (carryM b γ d₂ * carryM b γ d₁ * carryM b γ d₀)

/-- `κ_auto(b,γ) = -log λ̄₃ / (3 log b)`. -/
noncomputable def kappaAuto (b : ℕ) (γ : ℝ) : ℝ :=
  -Real.log (lambda3bar b γ) / (3 * Real.log b)

/-- `C_auto(b,γ) = 8π² b² λ̄₃⁻¹ / (1 - 2^{-(1-κ_auto)})`. -/
noncomputable def Cauto (b : ℕ) (γ : ℝ) : ℝ :=
  8 * Real.pi ^ 2 * (b : ℝ) ^ 2 * (lambda3bar b γ)⁻¹ /
    (1 - (2 : ℝ) ^ (-(1 - kappaAuto b γ)))

/-- `∑_{t mod b^W} |ĝ_W(t)|² k(Kt/b^W - φ)` for a kernel `k`. -/
noncomputable def kernSum (k : ℝ → ℝ) (b : ℕ) (γ : ℝ) (W K : ℕ) (φ : ℝ) : ℝ :=
  ∑ t ∈ range (b ^ W), ‖ghat b γ W t‖ ^ 2 * k ((K : ℝ) * (t : ℝ) / (b : ℝ) ^ W - φ)

/-- **`thm:carry-contraction` (l.1718–1731).** For `b ≥ 2`, `(b-1)γ ∉ ℤ`:
(i) `eq:carry-dirichlet` for all integers `W, K, S ≥ 1` and all `φ ∈ ℝ`;
(ii) when `KS ≤ b^W` the `K_S`-sum is `≤ 2b² λ̄₃⁻¹ S^{-κ_auto}` (reading M2: "the left-hand side"
is the leftmost sum of `eq:carry-dirichlet`);
(iii) when `KS ≤ b^W`, both sums are `≪_{b,γ} S^{-κ_auto}` uniformly in `φ`, `K`, `W` (reading M3:
the clause belongs to the case `KS ≤ b^W`). -/
def Spec_thm_carry_contraction : Prop :=
  ∀ (b : ℕ) (γ : ℝ), 2 ≤ b → NonRes b γ →
    (∀ W K S : ℕ, 1 ≤ W → 1 ≤ K → 1 ≤ S → ∀ φ : ℝ,
      kernSum (KS S) b γ W K φ ≤ kernSum (DS S) b γ W K φ ∧
      kernSum (DS S) b γ W K φ ≤
        Cauto b γ * (⌈((K * S : ℕ) : ℝ) / (b : ℝ) ^ W⌉₊ : ℝ) * (S : ℝ) ^ (-kappaAuto b γ)) ∧
    (∀ W K S : ℕ, 1 ≤ W → 1 ≤ K → 1 ≤ S → K * S ≤ b ^ W → ∀ φ : ℝ,
      kernSum (KS S) b γ W K φ ≤
        2 * (b : ℝ) ^ 2 * (lambda3bar b γ)⁻¹ * (S : ℝ) ^ (-kappaAuto b γ)) ∧
    (∃ C : ℝ, ∀ W K S : ℕ, 1 ≤ W → 1 ≤ K → 1 ≤ S → K * S ≤ b ^ W → ∀ φ : ℝ,
      kernSum (KS S) b γ W K φ ≤ C * (S : ℝ) ^ (-kappaAuto b γ) ∧
      kernSum (DS S) b γ W K φ ≤ C * (S : ℝ) ^ (-kappaAuto b γ))

/-! ### `lem:sublattice-l1` (l.1824–1843) -/

/-- `W₁ = ⌈log_b q₁⌉`. -/
noncomputable def W1of (b q₁ : ℕ) : ℕ := ⌈Real.logb b q₁⌉₊

/-- `(t₁ - t₂) mod b^W` for `t₁, t₂ ∈ [0, b^W)`. -/
def yDiff (b W t₁ t₂ : ℕ) : ℕ := (t₁ + b ^ W - t₂) % b ^ W

/-- The left side of `eq:sublattice-l1` with an extra weight `w(t₁, y)`:
`∑_{t₁ ≡ t₂ (mod b^W/q₁)} |ĝ_W(t₁)| |ĝ_W(t₂)| w(t₁, (t₁-t₂) mod b^W)`. -/
noncomputable def sublatSum (b : ℕ) (γ : ℝ) (W q₁ : ℕ) (w : ℕ → ℕ → ℝ) : ℝ :=
  ∑ t₁ ∈ range (b ^ W), ∑ t₂ ∈ range (b ^ W),
    if t₁ ≡ t₂ [MOD b ^ W / q₁] then
      ‖ghat b γ W t₁‖ * ‖ghat b γ W t₂‖ * w t₁ (yDiff b W t₁ t₂) else 0

/-- `4(4 + W₁ log b)² ‖ĝ_{W₁}‖₁²`. -/
noncomputable def sublatMajor (b : ℕ) (γ : ℝ) (q₁ : ℕ) : ℝ :=
  4 * (4 + (W1of b q₁ : ℝ) * Real.log b) ^ 2 * ghatL1 b γ (W1of b q₁) ^ 2

/-- **`lem:sublattice-l1` (l.1824–1843).** `b ≥ 2`, `(b-1)γ ∉ ℤ`, `W ≥ 1`, `q₁ ∣ b^W`,
`W₁ = ⌈log_b q₁⌉`, `W₀ = W - W₁`.
(1) `LHS ≤ 4(4+W₁ log b)²‖ĝ_{W₁}‖₁²`, and for every `ε > 0` the middle term is
`≪_{b,γ,ε} q₁^{2η₁+ε}` uniformly in `W, q₁` (reading M4).
(2) If `W₀ ≥ 1`, `ω` ranges over a finite probability space `(Ω, p)`, `K(ω), S ≥ 1` integers with
`b^{W₁} ≤ K(ω)`, `K(ω)S ≤ b^W`, and `φ(ω; y)` real phases depending on `(t₁, t₂)` only through
`y = (t₁ - t₂) mod b^W`, then `eq:sublattice-coupled` holds. -/
def Spec_lem_sublattice_l1 : Prop :=
  ∀ (b : ℕ) (γ : ℝ), 2 ≤ b → NonRes b γ →
    ((∀ W q₁ : ℕ, 1 ≤ W → q₁ ∣ b ^ W →
        sublatSum b γ W q₁ (fun _ _ => 1) ≤ sublatMajor b γ q₁) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ W q₁ : ℕ, 1 ≤ W → q₁ ∣ b ^ W →
        sublatMajor b γ q₁ ≤ C * (q₁ : ℝ) ^ (2 * eta1 b γ + ε)) ∧
    (∀ W q₁ : ℕ, 1 ≤ W → q₁ ∣ b ^ W → 1 ≤ W - W1of b q₁ →
      ∀ (Ω : Type) [Fintype Ω] (p : Ω → ℝ), (∀ ω, 0 ≤ p ω) → ∑ ω, p ω = 1 →
      ∀ (K : Ω → ℕ) (S : ℕ), 1 ≤ S → (∀ ω, b ^ W1of b q₁ ≤ K ω ∧ K ω * S ≤ b ^ W) →
      ∀ φ : Ω → ℕ → ℝ,
        sublatSum b γ W q₁ (fun t₁ y => Real.sqrt (∑ ω, p ω *
            DS S ((K ω : ℝ) * (t₁ : ℝ) / (b : ℝ) ^ W - φ ω y)))
          ≤ sublatMajor b γ q₁ * Real.sqrt (Cauto b γ *
              (4 + ((W - W1of b q₁ : ℕ) : ℝ) * Real.log b) * (S : ℝ) ^ (-kappaAuto b γ)))

/-! ### `thm:k3-dual-axis` (l.1886–1910) -/

/-- `E_k = min(2^{k-1}, 2(k-1)(k-2))`. -/
def Ek (k : ℕ) : ℕ := min (2 ^ (k - 1)) (2 * (k - 1) * (k - 2))

/-- `C_k = 2(2(k-1)² + (k-2)E_k)`. -/
def Ck (k : ℕ) : ℕ := 2 * (2 * (k - 1) ^ 2 + (k - 2) * Ek k)

/-- `β_k(b,γ) = (k-1)(1 + 2η₁(2(k-1) + E_k)) / (k + 2E_kη₁)`. -/
noncomputable def betaK (k b : ℕ) (γ : ℝ) : ℝ :=
  ((k : ℝ) - 1) * (1 + 2 * eta1 b γ * (2 * ((k : ℝ) - 1) + Ek k)) /
    ((k : ℝ) + 2 * (Ek k : ℝ) * eta1 b γ)

/-- **`thm:k3-dual-axis` (l.1894–1910).** Main part: for `k ≥ 3`, `b ≥ 2`, `(b-1)γ ∉ ℤ` with
`η₁(b,γ) < 1/C_k`: `β_k(b,γ) < 1`, and for every `β ∈ (β_k, 1]` there is `c = c(k,b,γ,β) > 0`
(chosen before `P`, reading M6) such that for every `P ∈ ℤ[x]` of degree `k` with `a_k ≥ 1` there is
`C` with `sup_θ |H⁻¹ ∑_{0≤h<H} e(γ s_b(P(X₀+h)) + θh)| ≤ C X^{-c}` for all `X ≥ 2`, all integers
`X₀ ∈ [X, 2X]` (reading M5), `H = X^β`.
"In particular" part (reading M7): there is an absolute `C₀ > 0` with `η₁(b,γ) < 1/C_k` for all
`k ≥ 3`, all integer `b ≥ exp(C₀ k³ log k)` and all `(b-1)γ ∉ ℤ`. -/
def Spec_thm_k3_dual_axis : Prop :=
  (∀ k : ℕ, 3 ≤ k → ∀ (b : ℕ) (γ : ℝ), 2 ≤ b → NonRes b γ →
    eta1 b γ < 1 / (Ck k : ℝ) →
      betaK k b γ < 1 ∧
      ∀ β : ℝ, betaK k b γ < β → β ≤ 1 → ∃ c : ℝ, 0 < c ∧
        ∀ P : ℤ[X], P.natDegree = k → 1 ≤ P.leadingCoeff → ∃ C : ℝ,
          ∀ X : ℝ, 2 ≤ X → ∀ X₀ : ℤ, X ≤ (X₀ : ℝ) → (X₀ : ℝ) ≤ 2 * X → ∀ θ : ℝ,
            ‖(1 / ((X ^ β : ℝ) : ℂ)) * ∑ h ∈ range ⌈X ^ β⌉₊,
                e (γ * (sb b (P.eval (X₀ + h)) : ℝ) + θ * h)‖ ≤ C * X ^ (-c)) ∧
  (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ k : ℕ, 3 ≤ k → ∀ b : ℕ,
    Real.exp (C₀ * (k : ℝ) ^ 3 * Real.log k) ≤ (b : ℝ) →
      ∀ γ : ℝ, NonRes b γ → eta1 b γ < 1 / (Ck k : ℝ))

/-! ### `thm:quad-type2` (l.1955, l.1969–2002) -/

/-- The integers `n ∼ N`, read as `N ≤ n < 2N` (reading M8). -/
noncomputable def simN (N : ℝ) : Finset ℕ :=
  (range ⌈2 * N⌉₊).filter (fun n => N ≤ (n : ℝ) ∧ (n : ℝ) < 2 * N)

/-- `𝒯_II = (NM)⁻¹ ∑_{n∼N} ∑_{m∼M} α_n β_m e(γ s_b(P(nm)))`, `P = ax² + c₁x + c₀`. -/
noncomputable def TII (b : ℕ) (γ : ℝ) (a c₁ c₀ : ℤ) (N M : ℝ) (α β : ℕ → ℂ) : ℂ :=
  (1 / ((N * M : ℝ) : ℂ)) * ∑ n ∈ simN N, ∑ m ∈ simN M,
    α n * β m * e (γ * (sb b (quadZ a c₁ c₀ ((n * m : ℕ) : ℤ)) : ℝ))

/-- `1`-bounded coefficients. -/
def OneBdd (α : ℕ → ℂ) : Prop := ∀ n, ‖α n‖ ≤ 1

/-- `δ_S = min((1-β)/2, 1/4)` of `thm:quad-type2`. -/
noncomputable def dS2 (β : ℝ) : ℝ := min ((1 - β) / 2) (1 / 4)

/-- `η₁^{II}(b,γ,β,ν_N) = κ_auto δ_S / (208(ν_N + β + δ_S))`. -/
noncomputable def eta1II (b : ℕ) (γ β νN : ℝ) : ℝ :=
  kappaAuto b γ * dS2 β / (208 * (νN + β + dS2 β))

/-- The quadratic phase `F^{(r)}_{n₁,n₂,m₀}(s)` of the proof of `thm:quad-type2` (l.2014),
with `y₁ = t₁ - t₂`, `y₂ = t₃ - t₄` (integers). Needed because item (a) refers to `𝒞_r`. -/
def Fquad (a c₁ : ℤ) (bν r n₁ n₂ m₀ t₁ y₁ t₃ y₂ s : ℤ) : ℤ :=
  a * (n₁ ^ 2 * y₁ - n₂ ^ 2 * y₂) * bν * s ^ 2 +
    (2 * a * m₀ * (n₁ ^ 2 * y₁ - n₂ ^ 2 * y₂) + 2 * a * r * (n₁ ^ 2 * t₁ - n₂ ^ 2 * t₃) +
      c₁ * (n₁ * y₁ - n₂ * y₂)) * s

/-- `𝒞_r(t₁, t₁-y₁, t₃, t₃-y₂) = 𝔼_{n₁,n₂∼N} 𝔼_{m₀<b^ν} |S⁻¹ ∑_{s<S} e(F(s)/b^W)|²` (l.2010). -/
noncomputable def Cr (b : ℕ) (a c₁ : ℤ) (N : ℝ) (ν S W : ℕ) (r t₁ y₁ t₃ y₂ : ℤ) : ℝ :=
  (1 / ((simN N).card : ℝ) ^ 2) * ∑ n₁ ∈ simN N, ∑ n₂ ∈ simN N,
    (1 / (b : ℝ) ^ ν) * ∑ m₀ ∈ range (b ^ ν),
      ‖(1 / (S : ℂ)) * ∑ s ∈ range S,
        e ((Fquad a c₁ ((b : ℤ) ^ ν) r n₁ n₂ m₀ t₁ y₁ t₃ y₂ s : ℝ) / (b : ℝ) ^ W)‖ ^ 2

/-- `𝒴_maj = {(y₁,y₂) : ∃ 1 ≤ q_z ≤ Q₀, 1 ≤ r₀ ≤ R₁, b^W ∣ 2a q_z r₀ y_i (i = 1,2)}` (reading M9). -/
def InYmaj (b : ℕ) (a : ℤ) (W Q₀ R₁ y₁ y₂ : ℕ) : Prop :=
  ∃ qz r₀ : ℕ, 1 ≤ qz ∧ qz ≤ Q₀ ∧ 1 ≤ r₀ ∧ r₀ ≤ R₁ ∧
    ((b : ℤ) ^ W ∣ 2 * a * qz * r₀ * y₁) ∧ ((b : ℤ) ^ W ∣ 2 * a * qz * r₀ * y₂)

/-- The Zone-1 sum of `thm:quad-type2`(a) at shift `r`, with the theorem's parameters
`ν = ⌊(1-ν_N-δ_S)L⌋`, `S = ⌊M/b^ν⌋`, `Λ₁ = ⌈(1+β+ε)L⌉`, `W = Λ₁ - ν`, `Q₀ = ⌊X^{δ_Q}⌋`,
`R₁ = ⌊X^{δ_R}⌋`, `L = log_b X`, `N = X^{ν_N}`, `M = X^{1-ν_N}`. -/
noncomputable def zone1 (b : ℕ) (γ : ℝ) (a c₁ : ℤ) (β νN ε X : ℝ) (r : ℕ) : ℝ := by
  classical
  exact
    let L := Real.logb b X
    let δS := dS2 β
    let δQ := kappaAuto b γ / 26 * δS
    let δR := 4 * δQ
    let N := X ^ νN
    let M := X ^ (1 - νN)
    let ν := ⌊(1 - νN - δS) * L⌋₊
    let S := ⌊M / (b : ℝ) ^ ν⌋₊
    let Λ₁ := ⌈(1 + β + ε) * L⌉₊
    let W := Λ₁ - ν
    let Q₀ := ⌊X ^ δQ⌋₊
    let R₁ := ⌊X ^ δR⌋₊
    ∑ y₁ ∈ range (b ^ W), ∑ y₂ ∈ range (b ^ W),
      if InYmaj b a W Q₀ R₁ y₁ y₂ then
        ∑ t₁ ∈ range (b ^ W), ∑ t₃ ∈ range (b ^ W),
          ‖ghat b γ W t₁‖ * ‖ghat b γ W ((t₁ : ℤ) - y₁)‖ * ‖ghat b γ W t₃‖ *
            ‖ghat b γ W ((t₃ : ℤ) - y₂)‖ * Real.sqrt (Cr b a c₁ N ν S W r t₁ y₁ t₃ y₂)
      else 0

/-- **`thm:quad-type2` (l.1969–2002).** `P = ax² + c₁x + c₀` (`a ≥ 1`), `b ≥ 2`, `(b-1)γ ∉ ℤ`,
`β ∈ (1/2, 1)`, `ν_N ∈ (0, 1/2]`, `N = X^{ν_N}`, `M = X^{1-ν_N}`.
(a) for every fixed `ε > 0` (in `Λ₁`; reading M10) and every `1 ≤ r < R_m = ⌊X^{β-ν_N}⌋`, the
Zone-1 sum is `≪_{P,b,γ} (log X)^{2ω(b)} X^{-κ_auto δ_S/52}`;
(b) if `η₁ < η₁^{II}` then `|𝒯_II| ≪ X^{-c}` for some `c > 0`, uniformly in `1`-bounded `α, β`
(the intermediate "Zone-2 contribution" claim is proof-internal and not frozen; reading M11);
(c) with `δ_S = (1-β)/2`, `δ_Q = (1-β)/20`: if `η₁ < min((1-β)/(160(ν_N+β+(1-β)/2)), κ_auto/8)`
then `|𝒯_II| ≪ X^{-c}`. -/
def Spec_thm_quad_type2 : Prop :=
  ∀ (a c₁ c₀ : ℤ), 1 ≤ a → ∀ (b : ℕ) (γ : ℝ), 2 ≤ b → NonRes b γ →
  ∀ β : ℝ, 1 / 2 < β → β < 1 → ∀ νN : ℝ, 0 < νN → νN ≤ 1 / 2 →
    -- (a)
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X → ∀ r : ℕ, 1 ≤ r →
      r < ⌊X ^ (β - νN)⌋₊ →
        zone1 b γ a c₁ β νN ε X r ≤
          C * Real.log X ^ (2 * b.primeFactors.card) *
            X ^ (-(1 / 52 * kappaAuto b γ * dS2 β))) ∧
    -- (b)
    (eta1 b γ < eta1II b γ β νN → ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X →
      ∀ α β' : ℕ → ℂ, OneBdd α → OneBdd β' →
        ‖TII b γ a c₁ c₀ (X ^ νN) (X ^ (1 - νN)) α β'‖ ≤ C * X ^ (-c)) ∧
    -- (c)
    (eta1 b γ < min ((1 - β) / (160 * (νN + β + (1 - β) / 2))) (kappaAuto b γ / 8) →
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X →
      ∀ α β' : ℕ → ℂ, OneBdd α → OneBdd β' →
        ‖TII b γ a c₁ c₀ (X ^ νN) (X ^ (1 - νN)) α β'‖ ≤ C * X ^ (-c))

/-! ### `cor:quad-type2-short` (l.2053–2082) -/

/-- The pointwise short-interval sum `H⁻¹ ∑_{n∼N, nm∈[X₀,X₀+H]} α_n β_m e(γ s_b(P(nm)))`. -/
noncomputable def shortPt (b : ℕ) (γ : ℝ) (a c₁ c₀ : ℤ) (N X₀ H : ℝ) (α β : ℕ → ℂ) : ℂ :=
  (1 / (H : ℂ)) * ∑ n ∈ simN N,
    ∑ m ∈ (range (⌊X₀ + H⌋₊ + 1)).filter
        (fun m => X₀ ≤ ((n * m : ℕ) : ℝ) ∧ ((n * m : ℕ) : ℝ) ≤ X₀ + H),
      α n * β m * e (γ * (sb b (quadZ a c₁ c₀ ((n * m : ℕ) : ℤ)) : ℝ))

/-- The rectangular-box sum `(N M_loc)⁻¹ ∑_{n∼N} ∑_{m∈[M₀,M₀+M_loc)} α_n β_m e(γ s_b(P(nm)))`. -/
noncomputable def rectBox (b : ℕ) (γ : ℝ) (a c₁ c₀ : ℤ) (N M₀ : ℝ) (Mloc : ℕ) (α β : ℕ → ℂ) : ℂ :=
  (1 / ((N * Mloc : ℝ) : ℂ)) * ∑ n ∈ simN N,
    ∑ m ∈ (range ⌈M₀ + Mloc⌉₊).filter (fun m : ℕ => M₀ ≤ (m : ℝ) ∧ (m : ℝ) < M₀ + Mloc),
      α n * β m * e (γ * (sb b (quadZ a c₁ c₀ ((n * m : ℕ) : ℤ)) : ℝ))

/-- The power-saving conclusion of `cor:quad-type2-short`(a): `∃ c > 0, C` with
`|shortPt| ≤ C X^{-c}` for all `X ≥ 2`, `X₀ ∈ [X, 2X]`, `1`-bounded `α, β`. -/
def ShortPtSaving (b : ℕ) (γ : ℝ) (a c₁ c₀ : ℤ) (β νN : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X → ∀ X₀ : ℝ, X ≤ X₀ → X₀ ≤ 2 * X →
    ∀ α β' : ℕ → ℂ, OneBdd α → OneBdd β' →
      ‖shortPt b γ a c₁ c₀ (X ^ νN) X₀ (X ^ β) α β'‖ ≤ C * X ^ (-c)

/-- **`cor:quad-type2-short` (l.2053–2082).** `P = ax² + c₁x + c₀` (`a ≥ 1`), `b ≥ 2`,
`(b-1)γ ∉ ℤ`, `ν_N ∈ (0,1/2]`, `H = X^β`, `N = X^{ν_N}`, `M_loc = ⌊H/N⌋`, coefficients `1`-bounded
(reading M12).
(a) first bullet: `β ∈ (max((5+ν_N)/6, 1-ν_N), 1]`, `Δ_* = 6β-5-ν_N`, `δ_S = (1-β) + Δ_*/2`,
`δ_Q = min(Δ_*/20, ν_N/10)`; if `η₁ < min(δ_Q/(8(1+2ν_N-β+δ_S)), κ_auto Δ_*/(32(1-β+5δ_Q)))`
then the pointwise sum is `≪ X^{-c}`.
(a) second bullet: `β ∈ (max((4+ν_N)/5, 1-ν_N), (5+ν_N)/6]`, `α_comp(b) > (1-β)/(β-ν_N)`,
`δ_S = δ_Q = min((5β-4-ν_N)/12, (2ν_N-(1-β))/12, (α_comp(b)(β-ν_N)-(1-β))/12)`; if
`η₁ < η₁^{pt} = min(δ_Q/(8(1+2ν_N-β+δ_S)), κ_auto δ_Q/(8(1-β+5δ_Q)))` the same bound holds.
(b) `β ∈ ((1+ν_N)/2, 1]`, `δ_S = min((2β-1-ν_N)/2, (β-ν_N)/2)`, `δ_Q = κ_auto δ_S/26`; if
`η₁ < δ_Q/(8(1+2ν_N-β+δ_S))` then the rectangular-box sum is `≪ X^{-c}`, uniformly for
`κ₁X^{1-ν_N} ≤ M₀ ≤ κ₂X^{1-ν_N}` (reading M13: `M₀ ≍ X^{1-ν_N}` with fixed `0 < κ₁ ≤ κ₂`). -/
def Spec_cor_quad_type2_short : Prop :=
  ∀ (a c₁ c₀ : ℤ), 1 ≤ a → ∀ (b : ℕ) (γ : ℝ), 2 ≤ b → NonRes b γ →
  ∀ νN : ℝ, 0 < νN → νN ≤ 1 / 2 →
    -- (a), first bullet
    (∀ β : ℝ, max ((5 + νN) / 6) (1 - νN) < β → β ≤ 1 →
      let Δs := 6 * β - 5 - νN
      let δS := (1 - β) + Δs / 2
      let δQ := min (Δs / 20) (νN / 10)
      eta1 b γ < min (δQ / (8 * (1 + 2 * νN - β + δS)))
          (kappaAuto b γ * Δs / (32 * (1 - β + 5 * δQ))) →
        ShortPtSaving b γ a c₁ c₀ β νN) ∧
    -- (a), second bullet
    (∀ β : ℝ, max ((4 + νN) / 5) (1 - νN) < β → β ≤ (5 + νN) / 6 →
      (1 - β) / (β - νN) < alphaComp b →
      let δQ := min (min ((5 * β - 4 - νN) / 12) ((2 * νN - (1 - β)) / 12))
                  ((alphaComp b * (β - νN) - (1 - β)) / 12)
      let δS := δQ
      eta1 b γ < min (δQ / (8 * (1 + 2 * νN - β + δS)))
          (kappaAuto b γ * δQ / (8 * (1 - β + 5 * δQ))) →
        ShortPtSaving b γ a c₁ c₀ β νN) ∧
    -- (b)
    (∀ β : ℝ, (1 + νN) / 2 < β → β ≤ 1 →
      let δS := min ((2 * β - 1 - νN) / 2) ((β - νN) / 2)
      let δQ := kappaAuto b γ / 26 * δS
      eta1 b γ < δQ / (8 * (1 + 2 * νN - β + δS)) →
      ∀ κ₁ κ₂ : ℝ, 0 < κ₁ → κ₁ ≤ κ₂ →
        ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X →
          ∀ M₀ : ℝ, κ₁ * X ^ (1 - νN) ≤ M₀ → M₀ ≤ κ₂ * X ^ (1 - νN) →
          ∀ α β' : ℕ → ℂ, OneBdd α → OneBdd β' →
            ‖rectBox b γ a c₁ c₀ (X ^ νN) M₀ ⌊X ^ β / X ^ νN⌋₊ α β'‖ ≤ C * X ^ (-c))

end H4P.SpecD5
