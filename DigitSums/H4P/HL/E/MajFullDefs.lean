import DigitSums.H4P.HL.E.MajFullSieve4
import DigitSums.H4P.HL.E.R8c_Final
import DigitSums.H4P.HL.E.R8b_Route

/-!
# `lem:majorant-m4` (Paper 4 v7.6, l.294–314): the full frozen statement

Paper: `P4v76.tex` (v7.6), Lemma `lem:majorant-m4`, statement l.294–314, proof l.316–330.

Verbatim (l.294–314, the definitions of `ν`, `μ`, `E_w^cont` abbreviated as in the file
`D/R8_Majorant.lean`, whose objects are used):

> Fix `d ≥ 2`, `η ∈ (0, 1/d]`, `L_max ≥ 1`, `C ≥ 1`, and `κ ∈ (0, (32 L_max)^{-1}]`. Let
> `w = w(X) → ∞` slowly with `W ≤ (log log X)^{1/100}`, `X' = X/W`, `H' = ⌊H/W⌋`, `H_*' = 2H'`,
> `N_* = W^{d−1}(H_*')^d`, `A = W^{1/κ}`, `R = (H_*')^κ`. For an admissible pair `(b, r) mod W`,
> `b_0 = b`, `b_j = b + r^j`, `u ∈ (X' − N_*, 2X']`, and a prime `N_TZ ∈ [8N_*, 16N_*]`, define on
> `n ∈ [1, N_TZ]` … `ν_{u,j}(n) := (φ(W)/W) log R (∑_{d_1 ∣ W(u+n)+b_j} μ(d_1) χ(log d_1/log R))²`,
> `μ^{(y)}_{u,j}(n) := ¼(ν_{u,j}(n) + 1)(ν_{u,j}(n+y) + 1)`, where `χ ∈ C_c^∞([−1, 1])` is smooth,
> even, with `χ(0) > 0` and `∫_0^1 |χ'(t)|² dt = 1` … Set
> `E_w^cont := {|y| < X' : y = 0 or ∑_{p ∣ y, p > w(X)} 1/p > w(X)^{−1/2}}`.
> Then `|E_w^cont| ≪ w(X)^{−1/2} X' = o(X')`; `W(u + n) + b_j ≠ 0` for all `u, n ∈ ℤ` (since
> `(b_j, W) = 1`), so `ν_{u,j} ≥ 0` is well-defined and `|F^{(y)}_{j,u}(n)| ≤ C_{d,η,κ} μ^{(y)}_{u,j}(n)`
> on `[N_*]` … with `C_{d,η,κ} ≍ (κη)^{−2}`; and uniformly for all `y ∉ E_w^cont`,
> `u ∈ (X' − N_*, 2X']`, every `1 ≤ L ≤ L_max`, every `1 ≤ m ≤ C`, every translated box
> `t + ∏_{a=1}^m [M_a]` (`t ∈ ℤ^m`, `M_a ∈ [(H_*')^{1/2}, N_TZ]`), every interval
> `I ⊂ [1, N_TZ]` with `|I| ≥ (H_*')^{1/2}` (including `I = [1, N_TZ] ≅ ℤ/N_TZℤ`), and every system
> of `L` forms `ψ_1, …, ψ_L` of degree `≤ d` whose non-constant coefficients are bounded in
> magnitude by `A^C` (with arbitrary integer constant terms) that are either
> (a) pairwise non-parallel affine-linear forms `ψ_i(x, m)` whose non-constant coefficients have
>     `gcd` dividing a power of `W` (in particular, any forms with `x`-coefficient `1`), or
> (b) Tao–Ziegler-shaped forms `ψ_i(x, m) = x + P_i(m)` with `P_i − P_{i'}` non-constant for all
>     `i ≠ i'`,
> satisfying `|ψ_i(x, m) − x| ≤ A^C N_TZ` on `t + ∏_{a=1}^m [M_a]`, we have
> `E_{x∈I} E_{m ∈ t + ∏[M_a]} ∏_{i=1}^L μ^{(y)}_{u,j_i}(ψ_i(x, m) mod N_TZ) = 1 + o_{d,κ,C}(1)`,
> and the same asymptotic holds without wraparound when `ψ_i(x, m) ∈ [1, N_TZ]` (and with
> `μ^{(y)}_{u,j_i}` replaced by any product of `ν_{u,j_i}(·)` and `ν_{u,j_i}(· + y)` factors, one
> pair for each form).

## Reading of the statement (choices made)

* Uniformity: for large `X`, uniformly in `X^η ≤ H ≤ X^{1/d}` and admissible `(b, r)` (D's `EvU`),
  as in D's `MajorantM4`; slots `j_i ∈ {0, …, d}`; `1 + o(1)` as "within `ε` of `1`".
* Case (a): the forms are `ψ_i(x, m) = ∑_{j=0}^{m} α_{ij} z_j + γ_i` (`z_0 = x`, `z_{1..m} = m`);
  non-parallel means some `2 × 2` minor of `(α_i, α_{i'})` is nonzero; the `gcd` condition is
  `gcd_j α_{ij} ∣ W^n` for some `n`; "`|ψ_i − x| ≤ A^C N_TZ` on the box" is required for
  `x ∈ I` and `m` in the box (the weakest reading). Degree `1 ≤ d` is automatic.
* Case (b): seat D's `TZForms` (unchanged).
* "the same asymptotic … without wraparound when `ψ_i ∈ [1, N_TZ]`": the average with `ψ_i` in
  place of `ψ_i mod N_TZ`, under `ψ_i(x, m) ∈ [1, N_TZ]` on `I × box`.
* "with `μ` replaced by any product of `ν(·)` and `ν(· + y)` factors, one pair for each form":
  `∏_i ν_{u,j_i}(ψ_i) ν_{u,j_i}(ψ_i + y)`; stated both with and without wraparound.
* `C_{d,η,κ} ≍ (κη)^{−2}`: the domination holds with a constant `C` satisfying
  `c₁ (κη)^{−2} ≤ C ≤ c₂ (κη)^{−2}`, `c₁, c₂ > 0` depending only on `χ`; the weights are
  `R9.Fcut` (the `F^{(y)}_{j,u}` of l.375–380, with the cut `(X', C_d X']` built in, as in
  v7.6), `j ∈ J_k = {0, k, …, d}`, every step `k ∈ [1, d]`.
* `|E_w^cont| ≪ w^{−1/2} X'`: there is an absolute `C` with `|E_w^cont| ≤ C w^{−1/2} X'` for large
  `X`.
-/

open Finset Filter Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8 H4P.HL.E.R8

namespace H4P.HL.E.MajFull

/-! ## The data common to both cases -/

/-- The data of the forms condition other than the forms: `u ∈ (X' − N_*, 2X']`, `N_TZ` prime in
`[8N_*, 16N_*]`, `1 ≤ L ≤ L_max`, `1 ≤ m ≤ C`, slots `j_i ≤ d`, `M_a ∈ [(H_*')^{1/2}, N_TZ]`,
`I` an interval in `[1, N_TZ]` with `|I| ≥ (H_*')^{1/2}`. -/
structure DataOK (d : ℕ) (Lmax Cc : ℝ) (w : ℕ) (X : ℝ) (H : ℕ) (u : ℤ) (Ntz : ℕ) {L m : ℕ}
    (jj : Fin L → ℕ) (t : Fin m → ℤ) (M : Fin m → ℕ) (I : Finset ℤ) : Prop where
  hu : u ∈ uWin (Xp w X) (Ns d w H)
  hN : Ntz.Prime
  hN8 : 8 * Ns d w H ≤ Ntz
  hN16 : Ntz ≤ 16 * Ns d w H
  hL1 : 1 ≤ L
  hL : (L : ℝ) ≤ Lmax
  hm1 : 1 ≤ m
  hm : (m : ℝ) ≤ Cc
  hjj : ∀ i, jj i ≤ d
  hM : ∀ a, (2 * (Hp w H : ℝ)) ^ (1 / 2 : ℝ) ≤ M a ∧ M a ≤ Ntz
  hI : ∃ a₁ a₂ : ℤ, I = Icc a₁ a₂
  hIsub : I ⊆ Icc 1 (Ntz : ℤ)
  hIcard : (2 * (Hp w H : ℝ)) ^ (1 / 2 : ℝ) ≤ (#I : ℝ)

/-! ## Case (a): affine-linear forms -/

/-- `ψ_i(z) = ∑_j α_{ij} z_j + γ_i` on `z = (x, m) ∈ ℤ^{1+m}`. -/
def affVal {L m : ℕ} (α : Fin L → Fin (m + 1) → ℤ) (γ : Fin L → ℤ) (i : Fin L)
    (z : Fin (m + 1) → ℤ) : ℤ :=
  ∑ j, α i j * z j + γ i

/-- Case (a): pairwise non-parallel affine-linear forms, non-constant coefficients `≤ A^C` with
`gcd` dividing a power of `W`, `|ψ_i(x, m) − x| ≤ A^C N_TZ` for `x ∈ I`, `m` in the box. -/
structure AffForms {L m : ℕ} (w : ℕ) (AC : ℝ) (Ntz : ℕ) (I : Finset ℤ) (t : Fin m → ℤ)
    (M : Fin m → ℕ) (α : Fin L → Fin (m + 1) → ℤ) (γ : Fin L → ℤ) : Prop where
  coeff : ∀ i j, |(α i j : ℝ)| ≤ AC
  gcdW : ∀ i, ∃ n : ℕ, (univ : Finset (Fin (m + 1))).gcd (α i) ∣ (primorial w : ℤ) ^ n
  nonpar : ∀ i i', i ≠ i' → ∃ j j', α i j * α i' j' - α i j' * α i' j ≠ 0
  range : ∀ i, ∀ x ∈ I, ∀ mv ∈ boxM t M,
    |((affVal α γ i (Fin.cons x mv) - x : ℤ) : ℝ)| ≤ AC * Ntz

/-- `E_{x∈I} E_m ∏_i μ^{(y)}_{u,j_i}(ψ_i(x, m) mod N_TZ)`, case (a). -/
noncomputable def formsAvgA {L m : ℕ} (χ : ℝ → ℝ) (w : ℕ) (R : ℝ) (b r : ℕ) (y u : ℤ)
    (Ntz : ℕ) (I : Finset ℤ) (t : Fin m → ℤ) (M : Fin m → ℕ) (α : Fin L → Fin (m + 1) → ℤ)
    (γ : Fin L → ℤ) (jj : Fin L → ℕ) : ℝ :=
  (1 / (#I : ℝ)) * (1 / (#(boxM t M) : ℝ)) * ∑ x ∈ I, ∑ mv ∈ boxM t M,
    ∏ i, muP χ w R (bJ b r (jj i)) y (u + wrapN Ntz (affVal α γ i (Fin.cons x mv)))

/-- The same without wraparound: `μ^{(y)}_{u,j_i}(ψ_i(x, m))`. -/
noncomputable def formsAvgANW {L m : ℕ} (χ : ℝ → ℝ) (w : ℕ) (R : ℝ) (b r : ℕ) (y u : ℤ)
    (I : Finset ℤ) (t : Fin m → ℤ) (M : Fin m → ℕ) (α : Fin L → Fin (m + 1) → ℤ)
    (γ : Fin L → ℤ) (jj : Fin L → ℕ) : ℝ :=
  (1 / (#I : ℝ)) * (1 / (#(boxM t M) : ℝ)) * ∑ x ∈ I, ∑ mv ∈ boxM t M,
    ∏ i, muP χ w R (bJ b r (jj i)) y (u + affVal α γ i (Fin.cons x mv))

/-- `E ∏_i ν_{u,j_i}(ψ_i mod N_TZ) ν_{u,j_i}(ψ_i mod N_TZ + y)`, case (a). -/
noncomputable def nuProdA {L m : ℕ} (χ : ℝ → ℝ) (w : ℕ) (R : ℝ) (b r : ℕ) (y u : ℤ)
    (Ntz : ℕ) (I : Finset ℤ) (t : Fin m → ℤ) (M : Fin m → ℕ) (α : Fin L → Fin (m + 1) → ℤ)
    (γ : Fin L → ℤ) (jj : Fin L → ℕ) : ℝ :=
  (1 / (#I : ℝ)) * (1 / (#(boxM t M) : ℝ)) * ∑ x ∈ I, ∑ mv ∈ boxM t M,
    ∏ i, nuW χ w R (bJ b r (jj i)) (u + wrapN Ntz (affVal α γ i (Fin.cons x mv))) *
      nuW χ w R (bJ b r (jj i)) (u + wrapN Ntz (affVal α γ i (Fin.cons x mv)) + y)

/-- The same without wraparound. -/
noncomputable def nuProdANW {L m : ℕ} (χ : ℝ → ℝ) (w : ℕ) (R : ℝ) (b r : ℕ) (y u : ℤ)
    (I : Finset ℤ) (t : Fin m → ℤ) (M : Fin m → ℕ) (α : Fin L → Fin (m + 1) → ℤ)
    (γ : Fin L → ℤ) (jj : Fin L → ℕ) : ℝ :=
  (1 / (#I : ℝ)) * (1 / (#(boxM t M) : ℝ)) * ∑ x ∈ I, ∑ mv ∈ boxM t M,
    ∏ i, nuW χ w R (bJ b r (jj i)) (u + affVal α γ i (Fin.cons x mv)) *
      nuW χ w R (bJ b r (jj i)) (u + affVal α γ i (Fin.cons x mv) + y)

/-! ## Case (b): the averages without wraparound and the `ν`-products -/

/-- `E ∏_i μ^{(y)}_{u,j_i}(x + P_i(m))` (no wraparound), case (b). -/
noncomputable def formsAvgNW {L m : ℕ} (χ : ℝ → ℝ) (w : ℕ) (R : ℝ) (b r : ℕ) (y u : ℤ)
    (I : Finset ℤ) (t : Fin m → ℤ) (M : Fin m → ℕ) (P : Fin L → MvPolynomial (Fin m) ℤ)
    (jj : Fin L → ℕ) : ℝ :=
  (1 / (#I : ℝ)) * (1 / (#(boxM t M) : ℝ)) * ∑ x ∈ I, ∑ mv ∈ boxM t M,
    ∏ i, muP χ w R (bJ b r (jj i)) y (u + (x + MvPolynomial.eval mv (P i)))

/-- `E ∏_i ν(x + P_i(m) mod N_TZ) ν(x + P_i(m) mod N_TZ + y)`, case (b). -/
noncomputable def nuProdB {L m : ℕ} (χ : ℝ → ℝ) (w : ℕ) (R : ℝ) (b r : ℕ) (y u : ℤ)
    (Ntz : ℕ) (I : Finset ℤ) (t : Fin m → ℤ) (M : Fin m → ℕ) (P : Fin L → MvPolynomial (Fin m) ℤ)
    (jj : Fin L → ℕ) : ℝ :=
  (1 / (#I : ℝ)) * (1 / (#(boxM t M) : ℝ)) * ∑ x ∈ I, ∑ mv ∈ boxM t M,
    ∏ i, nuW χ w R (bJ b r (jj i)) (u + wrapN Ntz (x + MvPolynomial.eval mv (P i))) *
      nuW χ w R (bJ b r (jj i)) (u + wrapN Ntz (x + MvPolynomial.eval mv (P i)) + y)

/-- The same without wraparound. -/
noncomputable def nuProdBNW {L m : ℕ} (χ : ℝ → ℝ) (w : ℕ) (R : ℝ) (b r : ℕ) (y u : ℤ)
    (I : Finset ℤ) (t : Fin m → ℤ) (M : Fin m → ℕ) (P : Fin L → MvPolynomial (Fin m) ℤ)
    (jj : Fin L → ℕ) : ℝ :=
  (1 / (#I : ℝ)) * (1 / (#(boxM t M) : ℝ)) * ∑ x ∈ I, ∑ mv ∈ boxM t M,
    ∏ i, nuW χ w R (bJ b r (jj i)) (u + (x + MvPolynomial.eval mv (P i))) *
      nuW χ w R (bJ b r (jj i)) (u + (x + MvPolynomial.eval mv (P i)) + y)

/-! ## The forms conditions -/

/-- "For every `ε > 0`, for large `X`, uniformly in the data of the forms condition": the
quantifier block shared by all eight forms statements. `Q X H b r y u Ntz L m jj t M I` is the
claim for one choice of data. -/
def Unif (d : ℕ) (η Lmax Cc : ℝ) (w : ℝ → ℕ)
    (Q : ℝ → ℝ → ℕ → ℕ → ℕ → ℤ → ℤ → ℕ → ∀ L m : ℕ, (Fin L → ℕ) → (Fin m → ℤ) → (Fin m → ℕ) →
      Finset ℤ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → EvU d η w fun X H b r =>
    ∀ y ∈ yWin (Xp (w X) X) \ H4P.HL.D.R15.Ew (w X) X, ∀ (u : ℤ) (Ntz L m : ℕ) (jj : Fin L → ℕ)
      (t : Fin m → ℤ) (M : Fin m → ℕ) (I : Finset ℤ),
      DataOK d Lmax Cc (w X) X H u Ntz jj t M I → Q ε X H b r y u Ntz L m jj t M I

/-- `ψ_i(x, m) ∈ [1, N_TZ]` on `I × box` (no wraparound). -/
def InRange {L m : ℕ} (Ntz : ℕ) (I : Finset ℤ) (t : Fin m → ℤ) (M : Fin m → ℕ)
    (ψ : Fin L → (Fin (m + 1) → ℤ) → ℤ) : Prop :=
  ∀ i, ∀ x ∈ I, ∀ mv ∈ boxM t M, 1 ≤ ψ i (Fin.cons x mv) ∧ ψ i (Fin.cons x mv) ≤ Ntz

/-- The value `x + P_i(m)` of a Tao–Ziegler-shaped form at `z = (x, m)`. -/
def tzVal {L m : ℕ} (P : Fin L → MvPolynomial (Fin m) ℤ) (i : Fin L) (z : Fin (m + 1) → ℤ) :
    ℤ :=
  z 0 + MvPolynomial.eval (Fin.tail z) (P i)

/-- **`lem:majorant-m4` (v7.6), full statement**, for fixed `d, η, L_max, C, κ, χ, w`. -/
structure MajorantM4Full (d : ℕ) (η Lmax Cc κ : ℝ) (χ : ℝ → ℝ) (w : ℝ → ℕ) : Prop where
  /-- `|E_w^cont| ≪ w^{−1/2} X'`. -/
  ewCard : ∃ C : ℝ, ∀ᶠ X : ℝ in atTop,
    ((#(H4P.HL.D.R15.Ew (w X) X) : ℕ) : ℝ) ≤ C * (w X : ℝ) ^ (-(1 / 2 : ℝ)) * Xp (w X) X
  /-- `W(u + n) + b_j ≠ 0` and `ν_{u,j} ≥ 0`. -/
  nonzero : EvU d η w fun X H b r => ∀ j ≤ d, ∀ z : ℤ,
    (primorial (w X) : ℤ) * z + (bJ b r j : ℤ) ≠ 0 ∧ 0 ≤ nuW χ (w X) (Rpar κ (w X) H) (bJ b r j) z
  /-- The domination `|F^{(y)}_{j,u}| ≤ C μ^{(y)}_{u,j}` with `C ≍ (κη)^{−2}`. -/
  dom : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ C : ℝ,
    c₁ * (κ * η)⁻¹ ^ 2 ≤ C ∧ C ≤ c₂ * (κ * η)⁻¹ ^ 2 ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ d → H4P.HL.E.R9.R8Dom χ κ d k η C w
  /-- Case (a), mod `N_TZ`. -/
  formsA : Unif d η Lmax Cc w fun ε X H b r y u Ntz L m jj t M I =>
    ∀ (α : Fin L → Fin (m + 1) → ℤ) (γ : Fin L → ℤ),
      AffForms (w X) (Apar κ (w X) ^ Cc) Ntz I t M α γ →
        |formsAvgA χ (w X) (Rpar κ (w X) H) b r y u Ntz I t M α γ jj - 1| ≤ ε
  /-- Case (b), mod `N_TZ`. -/
  formsB : Unif d η Lmax Cc w fun ε X H b r y u Ntz L m jj t M I =>
    ∀ P : Fin L → MvPolynomial (Fin m) ℤ, TZForms d (Apar κ (w X) ^ Cc) Ntz t M P →
      |formsAvg χ (w X) (Rpar κ (w X) H) b r y u Ntz I t M P jj - 1| ≤ ε
  /-- Case (a), without wraparound. -/
  noWrapA : Unif d η Lmax Cc w fun ε X H b r y u Ntz L m jj t M I =>
    ∀ (α : Fin L → Fin (m + 1) → ℤ) (γ : Fin L → ℤ),
      AffForms (w X) (Apar κ (w X) ^ Cc) Ntz I t M α γ → InRange Ntz I t M (affVal α γ) →
        |formsAvgANW χ (w X) (Rpar κ (w X) H) b r y u I t M α γ jj - 1| ≤ ε
  /-- Case (b), without wraparound. -/
  noWrapB : Unif d η Lmax Cc w fun ε X H b r y u Ntz L m jj t M I =>
    ∀ P : Fin L → MvPolynomial (Fin m) ℤ, TZForms d (Apar κ (w X) ^ Cc) Ntz t M P →
      InRange Ntz I t M (tzVal P) →
        |formsAvgNW χ (w X) (Rpar κ (w X) H) b r y u I t M P jj - 1| ≤ ε
  /-- Case (a), `ν`-products, mod `N_TZ` and without wraparound. -/
  nuA : Unif d η Lmax Cc w fun ε X H b r y u Ntz L m jj t M I =>
    ∀ (α : Fin L → Fin (m + 1) → ℤ) (γ : Fin L → ℤ),
      AffForms (w X) (Apar κ (w X) ^ Cc) Ntz I t M α γ →
        |nuProdA χ (w X) (Rpar κ (w X) H) b r y u Ntz I t M α γ jj - 1| ≤ ε ∧
        (InRange Ntz I t M (affVal α γ) →
          |nuProdANW χ (w X) (Rpar κ (w X) H) b r y u I t M α γ jj - 1| ≤ ε)
  /-- Case (b), `ν`-products, mod `N_TZ` and without wraparound. -/
  nuB : Unif d η Lmax Cc w fun ε X H b r y u Ntz L m jj t M I =>
    ∀ P : Fin L → MvPolynomial (Fin m) ℤ, TZForms d (Apar κ (w X) ^ Cc) Ntz t M P →
      |nuProdB χ (w X) (Rpar κ (w X) H) b r y u Ntz I t M P jj - 1| ≤ ε ∧
      (InRange Ntz I t M (tzVal P) →
        |nuProdBNW χ (w X) (Rpar κ (w X) H) b r y u I t M P jj - 1| ≤ ε)

end H4P.HL.E.MajFull
