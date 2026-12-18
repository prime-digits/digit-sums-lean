import DigitSums.H4P.HL.D.R15_Contradiction

/-!
# Node R8 (Duet D): `lem:majorant-m4`, the contour-uniform pseudorandom majorant

Paper: `notes/duet/out/lean-h4c/final-papers/v7.1/H4-final-v7.1.tex`, statement l.448–468,
proof l.470–479. The paper says this lemma is its own (no source).

## What this file does

* The objects of l.449–457, in the concrete objects of R15 (`R15_Contradiction`):
  - `ChiAdm χ` — the cutoff `χ ∈ C_c^∞([-1,1])`, even, `χ(0) > 0`, `∫_0^1 |χ'|² = 1` (l.457);
  - `sieveSum χ R n = ∑_{e ∣ n} μ(e) χ(log e / log R)` and the enveloping-sieve weight
    `nuW χ w R bj z = (φ(W)/W) log R · sieveSum(Wz + b_j)²`, so that the paper's
    `ν_{u,j}(n)` is `nuW χ w R b_j (u + n)` (l.452);
  - `muP χ w R bj y z = ¼(ν(z)+1)(ν(z+y)+1)`, the paper's `μ^{(y)}_{u,j}(n)` at `z = u + n`
    (l.453);
  - `wrapN N n ∈ [1, N]`, the identification `ℤ/N_TZℤ ≅ {1,…,N_TZ}` (l.450);
  - `formsAvg` — `E_{x∈I} E_{m ∈ t + ∏[M_a]} ∏_i μ^{(y)}_{u,j_i}(ψ_i(x,m) mod N_TZ)` for the
    Tao–Ziegler-shaped forms `ψ_i(x, m) = x + P_i(m)` of case (b) (l.462–467);
  - `TZForms` — the hypotheses on such a system (degree `≤ d`, non-constant coefficients
    `≤ A^C`, `P_i - P_{i'}` non-constant, `|ψ_i - x| ≤ A^C N_TZ` on the box).
* `MajorantM4` — the forms condition of l.467 for case (b), uniformly in all the data of
  l.458–466, as a `Prop`. Case (a) (pairwise non-parallel affine-linear forms) is omitted: every
  instance the paper feeds into the lemma (l.488, l.492, l.494, l.553) is of shape
  `x + Q_i(m)`, i.e. case (b). The clause "with `μ` replaced by any product of `ν(·)`, `ν(·+y)`
  factors" (l.467) is also omitted (not used by R15).
* Parts of the lemma that are proved here:
  - `nuW_nonneg`, `muP_ge` (`μ ≥ 1/4`, l.459 "`ν ≥ 0` well-defined", used at l.488);
  - `sieveSum_prime_gt` and `lamTilde_le_nuW` — the **corrected** pointwise domination
    (l.459): if `Wz + b_j` is prime `> R` and `log(Wz + b_j) ≤ B log R`, then
    `Λ̃_j(z) ≤ (B / χ(0)²) ν(z)`; hence `|F_j^{(y)}(z)| ≤ 4 (B/χ(0)²)² μ^{(y)}(z)` at such `z`
    (`Fy_le_muP`). See the finding below: the domination claimed at l.459 "on `[N_*]`" is false
    in general at small arguments, and only this restricted form is true (and needed);
  - `sieve_remainder_exponent` — the exponent count `8κL ≤ 1/4 < 3/8` of l.475.

## Finding (paper, l.458–459, l.471)

"`|F^{(y)}_{j,u}(n)| ≤ C_{d,η,κ} μ^{(y)}_{u,j}(n)` on `[N_*]`" is not true as stated: for
`n ∈ [N_*]` and `u ∈ (X' - N_*, 2X']` the argument `u + n` (and `u + n + y`) ranges over small
and nonpositive integers (indeed `X' - N_* < 0` when `H` is near `X^{1/d}`, since
`N_* ≍ 2^d H^d / W`). If `W(u+n) + b_j = p` is a prime with `p ≤ R` and `log p / log R → 0`,
then `sieveSum = χ(0) - χ(log p / log R) = O((log p / log R)²)` (χ even), so `ν(u+n) → 0` while
`Λ̃_j(u+n) = (φ(W)/W) log p` can tend to infinity; `μ ≥ 1/4` does not rescue the bound.
The repair: dominate only at arguments `z` with `Wz + b_j > R`, which is all that enters
`Λ(F^{(y)}_{·,u})` because `F_{0,u}^{(y)}` is cut to `u+n, u+n+y ∈ (X', 2X']` (so every
argument `u+n+P_j(m)` and `u+n+P_j(m)+y` is `> X'`, and `WX' = X > R`). This is
`lamTilde_le_nuW` below.
-/

open Finset Filter Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15

namespace H4P.HL.D.R8

/-! ## The cutoff `χ` (l.457) -/

/-- `χ ∈ C_c^∞([-1,1])`, even, `χ(0) > 0`, `∫_0^1 |χ'(t)|² dt = 1` (l.457, the normalisation of
[TZ18, §3]). -/
structure ChiAdm (χ : ℝ → ℝ) : Prop where
  smooth : ∀ n : ℕ, ContDiff ℝ n χ
  supp : ∀ t : ℝ, 1 < |t| → χ t = 0
  even : ∀ t : ℝ, χ (-t) = χ t
  pos : 0 < χ 0
  norm : ∫ t in (0 : ℝ)..1, (deriv χ t) ^ 2 = 1

/-! ## The enveloping-sieve weights (l.452–453) -/

/-- `∑_{e ∣ n} μ(e) χ(log e / log R)` (divisors of `|n|`; `n ≠ 0` throughout, l.459). -/
noncomputable def sieveSum (χ : ℝ → ℝ) (R : ℝ) (n : ℤ) : ℝ :=
  ∑ e ∈ n.natAbs.divisors, (ArithmeticFunction.moebius e : ℝ) * χ (Real.log e / Real.log R)

/-- `ν(z) = (φ(W)/W) log R · (∑_{e ∣ Wz + b_j} μ(e) χ(log e / log R))²`; the paper's
`ν_{u,j}(n)` is `nuW χ w R b_j (u + n)` with `b_j = b + r^j` (R0: `b_0 = b`). -/
noncomputable def nuW (χ : ℝ → ℝ) (w : ℕ) (R : ℝ) (bj : ℕ) (z : ℤ) : ℝ :=
  ((Nat.totient (primorial w) : ℝ) / primorial w) * Real.log R *
    sieveSum χ R ((primorial w : ℤ) * z + bj) ^ 2

/-- `μ^{(y)}(z) = ¼ (ν(z) + 1)(ν(z + y) + 1)` (l.453, at `z = u + n`). -/
noncomputable def muP (χ : ℝ → ℝ) (w : ℕ) (R : ℝ) (bj : ℕ) (y z : ℤ) : ℝ :=
  (1 / 4) * (nuW χ w R bj z + 1) * (nuW χ w R bj (z + y) + 1)

theorem nuW_nonneg (χ : ℝ → ℝ) (w : ℕ) (R : ℝ) (hR : 1 ≤ R) (bj : ℕ) (z : ℤ) :
    0 ≤ nuW χ w R bj z := by
  unfold nuW
  have : 0 ≤ Real.log R := Real.log_nonneg hR
  positivity

/-- `μ ≥ 1/4` (used at l.488). -/
theorem muP_ge (χ : ℝ → ℝ) (w : ℕ) (R : ℝ) (hR : 1 ≤ R) (bj : ℕ) (y z : ℤ) :
    1 / 4 ≤ muP χ w R bj y z := by
  unfold muP
  have h1 := nuW_nonneg χ w R hR bj z
  have h2 := nuW_nonneg χ w R hR bj (z + y)
  nlinarith

/-! ## The parameters (l.449–450) -/

/-- `R = (H_*')^κ`. -/
noncomputable def Rpar (κ : ℝ) (w H : ℕ) : ℝ := (2 * (Hp w H : ℝ)) ^ κ

/-- `A = W^{1/κ}`. -/
noncomputable def Apar (κ : ℝ) (w : ℕ) : ℝ := (primorial w : ℝ) ^ (1 / κ)

/-- `b_j = b + r^j` (R0: `b_0 = b`). -/
def bJ (b r j : ℕ) : ℕ := b + shift r j

/-- The identification `ℤ/Nℤ ≅ {1, …, N}` (l.450). -/
def wrapN (N : ℕ) (n : ℤ) : ℤ := (n - 1) % (N : ℤ) + 1

/-! ## The forms condition, case (b) (l.460–467) -/

/-- The box `t + ∏_{a} [M_a]` in `ℤ^m`. -/
def boxM {m : ℕ} (t : Fin m → ℤ) (M : Fin m → ℕ) : Finset (Fin m → ℤ) :=
  Fintype.piFinset fun a => Icc (t a + 1) (t a + M a)

/-- Hypotheses on a Tao–Ziegler-shaped system `ψ_i(x, m) = x + P_i(m)` (l.465–466): degree
`≤ d`, non-constant coefficients of size `≤ A^C`, `P_i - P_{i'}` non-constant for `i ≠ i'`, and
`|ψ_i(x,m) - x| = |P_i(m)| ≤ A^C N_TZ` on the box. -/
structure TZForms {L m : ℕ} (d : ℕ) (AC : ℝ) (Ntz : ℕ) (t : Fin m → ℤ) (M : Fin m → ℕ)
    (P : Fin L → MvPolynomial (Fin m) ℤ) : Prop where
  deg : ∀ i, (P i).totalDegree ≤ d
  coeff : ∀ i, ∀ s : Fin m →₀ ℕ, s ≠ 0 → |((P i).coeff s : ℝ)| ≤ AC
  nonconst : ∀ i i', i ≠ i' → ∃ s : Fin m →₀ ℕ, s ≠ 0 ∧ (P i - P i').coeff s ≠ 0
  range : ∀ i, ∀ mv ∈ boxM t M, |((MvPolynomial.eval mv (P i) : ℤ) : ℝ)| ≤ AC * Ntz

/-- `E_{x∈I} E_{m∈t+∏[M_a]} ∏_i μ^{(y)}_{u,j_i}(ψ_i(x,m) mod N_TZ)` (l.467), with
`μ^{(y)}_{u,j}(n) = muP … b_j y (u + n)`. -/
noncomputable def formsAvg {L m : ℕ} (χ : ℝ → ℝ) (w : ℕ) (R : ℝ) (b r : ℕ) (y u : ℤ)
    (Ntz : ℕ) (I : Finset ℤ) (t : Fin m → ℤ) (M : Fin m → ℕ)
    (P : Fin L → MvPolynomial (Fin m) ℤ) (jj : Fin L → ℕ) : ℝ :=
  (1 / (#I : ℝ)) * (1 / (#(boxM t M) : ℝ)) * ∑ x ∈ I, ∑ mv ∈ boxM t M,
    ∏ i, muP χ w R (bJ b r (jj i)) y (u + wrapN Ntz (x + MvPolynomial.eval mv (P i)))

/-- **`lem:majorant-m4`, the forms condition (l.458–467), case (b).** Fix `d ≥ 2`,
`η ∈ (0, 1/d]`, `L_max ≥ 1`, `C ≥ 1`, `κ ∈ (0, (32 L_max)⁻¹]`, an admissible `χ`, and
`w(X) → ∞`. Then for every `ε > 0`, for all large `X`, uniformly in `X^η ≤ H ≤ X^{1/d}`,
admissible `(b, r) mod W`, `y ∉ E_w^cont`, `u ∈ (X' - N_*, 2X']`, primes
`N_TZ ∈ [8N_*, 16N_*]`, `1 ≤ L ≤ L_max`, `1 ≤ m ≤ C`, slots `j_i ≤ d`, translated boxes
`t + ∏[M_a]` with `M_a ∈ [(H_*')^{1/2}, N_TZ]`, intervals `I ⊆ [1, N_TZ]` with
`|I| ≥ (H_*')^{1/2}`, and systems `x + P_i(m)` as in `TZForms` with `A^C`:
`|E_{x∈I} E_m ∏_i μ^{(y)}_{u,j_i}(x + P_i(m) mod N_TZ) - 1| ≤ ε`.

(The hypotheses `η ≤ 1/d`, `κ ≤ (32 L_max)⁻¹`, `W ≤ (log log X)^{1/100}` of l.448–449 are
hypotheses of the theorem that proves this `Prop`, not part of it.) -/
def MajorantM4 (d : ℕ) (η Lmax Cc κ : ℝ) (χ : ℝ → ℝ) (w : ℝ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → EvU d η w fun X H b r =>
    ∀ y ∈ yWin (Xp (w X) X) \ R15.Ew (w X) X, ∀ u ∈ uWin (Xp (w X) X) (Ns d (w X) H),
    ∀ Ntz : ℕ, Ntz.Prime → 8 * Ns d (w X) H ≤ Ntz → Ntz ≤ 16 * Ns d (w X) H →
    ∀ L m : ℕ, 1 ≤ L → (L : ℝ) ≤ Lmax → 1 ≤ m → (m : ℝ) ≤ Cc →
    ∀ (jj : Fin L → ℕ), (∀ i, jj i ≤ d) →
    ∀ (t : Fin m → ℤ) (M : Fin m → ℕ),
      (∀ a, (2 * (Hp (w X) H : ℝ)) ^ (1 / 2 : ℝ) ≤ M a ∧ M a ≤ Ntz) →
    ∀ (I : Finset ℤ), (∃ a₁ a₂ : ℤ, I = Icc a₁ a₂) → I ⊆ Icc 1 (Ntz : ℤ) →
      (2 * (Hp (w X) H : ℝ)) ^ (1 / 2 : ℝ) ≤ (#I : ℝ) →
    ∀ P : Fin L → MvPolynomial (Fin m) ℤ,
      TZForms d (Apar κ (w X) ^ Cc) Ntz t M P →
        |formsAvg χ (w X) (Rpar κ (w X) H) b r y u Ntz I t M P jj - 1| ≤ ε

/-! ## The pointwise domination, corrected form (l.459, l.471) -/

/-- At a prime `p > R > 1`, only the divisor `1` has `log e / log R ≤ 1`, so the sieve sum is
`χ(0)`. -/
theorem sieveSum_prime_gt (χ : ℝ → ℝ) (hχ : ∀ t : ℝ, 1 < |t| → χ t = 0) (R : ℝ) (hR : 1 < R)
    (n : ℤ) (hp : n.natAbs.Prime) (hpR : R < n.natAbs) :
    sieveSum χ R n = χ 0 := by
  unfold sieveSum
  rw [Nat.Prime.divisors hp, sum_pair (Ne.symm hp.one_lt.ne')]
  have hlogR : 0 < Real.log R := Real.log_pos hR
  have hlt : Real.log R < Real.log (n.natAbs : ℝ) := Real.log_lt_log (by linarith) hpR
  have h1 : 1 < |Real.log (n.natAbs : ℝ) / Real.log R| := by
    rw [abs_of_pos (div_pos (by linarith) hlogR), one_lt_div hlogR]; exact hlt
  rw [hχ _ h1, ArithmeticFunction.moebius_apply_prime hp]
  simp

/-- **Corrected domination (l.459).** If `Wz + b_j = p` is a prime with `p > R > 1` and
`log p ≤ B log R`, then `Λ̃_j(z) ≤ (B / χ(0)²) ν_j(z)`. (`Λ̃_j(z) = 0` unless `Wz + b_j` is
prime, so `lamTilde_le_nuW'` covers every `z` with `Wz + b_j > R`.) -/
theorem lamTilde_le_nuW (χ : ℝ → ℝ) (hχ : ChiAdm χ) (w b r j : ℕ) (R B : ℝ) (hR : 1 < R)
    (z : ℕ) (hp : (primorial w * z + bJ b r j).Prime)
    (hpR : R < (primorial w * z + bJ b r j : ℕ))
    (hB : Real.log (primorial w * z + bJ b r j : ℕ) ≤ B * Real.log R) :
    LamTilde w b r j z ≤ B / χ 0 ^ 2 * nuW χ w R (bJ b r j) z := by
  have hcast : (primorial w : ℤ) * (z : ℤ) + (bJ b r j : ℤ) =
      ((primorial w * z + bJ b r j : ℕ) : ℤ) := by push_cast; ring
  have hS : sieveSum χ R ((primorial w : ℤ) * (z : ℤ) + (bJ b r j : ℤ)) = χ 0 := by
    rw [hcast]
    refine sieveSum_prime_gt χ hχ.supp R hR _ ?_ ?_
    · rw [Int.natAbs_natCast]; exact hp
    · rw [Int.natAbs_natCast]; exact hpR
  unfold LamTilde nuW
  rw [hS]
  have hv : vMp (primorial w * z + (b + shift r j)) =
      Real.log (primorial w * z + bJ b r j : ℕ) := by
    unfold vMp vM bJ
    rw [if_pos (by simpa [bJ] using hp), ArithmeticFunction.vonMangoldt_apply_prime
      (by simpa [bJ] using hp)]
  rw [hv]
  have hχ0 : 0 < χ 0 ^ 2 := by have := hχ.pos; positivity
  have hφ : (0 : ℝ) ≤ (Nat.totient (primorial w) : ℝ) / primorial w := by positivity
  have e : B / χ 0 ^ 2 * ((Nat.totient (primorial w) : ℝ) / primorial w * Real.log R * χ 0 ^ 2)
      = (Nat.totient (primorial w) : ℝ) / primorial w * (B * Real.log R) := by
    have : χ 0 ≠ 0 := hχ.pos.ne'
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left hB hφ

/-- The domination at every `z` with `Wz + b_j > R` (prime or not). -/
theorem lamTilde_le_nuW' (χ : ℝ → ℝ) (hχ : ChiAdm χ) (w b r j : ℕ) (R B : ℝ) (hR : 1 < R)
    (hB0 : 0 ≤ B) (z : ℕ) (hpR : R < (primorial w * z + bJ b r j : ℕ))
    (hB : Real.log (primorial w * z + bJ b r j : ℕ) ≤ B * Real.log R) :
    LamTilde w b r j z ≤ B / χ 0 ^ 2 * nuW χ w R (bJ b r j) z := by
  by_cases hp : (primorial w * z + bJ b r j).Prime
  · exact lamTilde_le_nuW χ hχ w b r j R B hR z hp hpR hB
  · have h0 : LamTilde w b r j z = 0 := by
      unfold LamTilde vMp
      rw [if_neg (by simpa [bJ] using hp), mul_zero]
    rw [h0]
    have := nuW_nonneg χ w R hR.le (bJ b r j) z
    have : 0 ≤ χ 0 ^ 2 := sq_nonneg _
    positivity

/-- **Corrected domination of the pair products** (l.459 restricted to the arguments that enter
`Λ(F^{(y)}_{·,u})`): if `z, z + y ≥ 0` and both `W z + b_j`, `W(z+y) + b_j` exceed `R` with
logarithm `≤ B log R`, then `Λ̃_j(z) Λ̃_j(z+y) ≤ 4 (B/χ(0)²)² μ^{(y)}(z)`. -/
theorem Fy_le_muP (χ : ℝ → ℝ) (hχ : ChiAdm χ) (w b r j : ℕ) (R B : ℝ) (hR : 1 < R)
    (hB0 : 0 ≤ B) (z y : ℕ)
    (h1 : R < (primorial w * z + bJ b r j : ℕ))
    (h1' : Real.log (primorial w * z + bJ b r j : ℕ) ≤ B * Real.log R)
    (h2 : R < (primorial w * (z + y) + bJ b r j : ℕ))
    (h2' : Real.log (primorial w * (z + y) + bJ b r j : ℕ) ≤ B * Real.log R) :
    LamTilde w b r j z * LamTilde w b r j (z + y) ≤
      4 * (B / χ 0 ^ 2) ^ 2 * muP χ w R (bJ b r j) (y : ℤ) (z : ℤ) := by
  have a1 := lamTilde_le_nuW' χ hχ w b r j R B hR hB0 z h1 h1'
  have a2 := lamTilde_le_nuW' χ hχ w b r j R B hR hB0 (z + y) h2 h2'
  have n1 := nuW_nonneg χ w R hR.le (bJ b r j) (z : ℤ)
  have n2 := nuW_nonneg χ w R hR.le (bJ b r j) ((z : ℤ) + y)
  have l1 : 0 ≤ LamTilde w b r j z := by
    unfold LamTilde vMp; split_ifs
    · unfold vM; have := ArithmeticFunction.vonMangoldt_nonneg (n := primorial w * z + (b + shift r j))
      positivity
    · simp
  have l2 : 0 ≤ LamTilde w b r j (z + y) := by
    unfold LamTilde vMp; split_ifs
    · unfold vM
      have := ArithmeticFunction.vonMangoldt_nonneg (n := primorial w * (z + y) + (b + shift r j))
      positivity
    · simp
  have e2 : nuW χ w R (bJ b r j) ((z + y : ℕ) : ℤ) = nuW χ w R (bJ b r j) ((z : ℤ) + y) := by
    push_cast; rfl
  rw [e2] at a2
  set c := B / χ 0 ^ 2
  have hc : 0 ≤ c := by have := hχ.pos; positivity
  unfold muP
  calc LamTilde w b r j z * LamTilde w b r j (z + y)
      ≤ (c * nuW χ w R (bJ b r j) z) * (c * nuW χ w R (bJ b r j) ((z : ℤ) + y)) :=
        mul_le_mul a1 a2 l2 (by positivity)
    _ ≤ (c * (nuW χ w R (bJ b r j) z + 1)) * (c * (nuW χ w R (bJ b r j) ((z : ℤ) + y) + 1)) := by
        gcongr <;> linarith
    _ = 4 * c ^ 2 * (1 / 4 * (nuW χ w R (bJ b r j) ↑z + 1) *
          (nuW χ w R (bJ b r j) (↑z + ↑y) + 1)) := by ring

/-! ## The sieve-remainder exponent (l.475) -/

/-- `κ ≤ (32 L_max)⁻¹` and `L ≤ L_max` give `8κL ≤ 1/4 < 3/8`, so the remainder exponent
`8κL - 3/8` is `≤ -1/8 < 0` (l.475). -/
theorem sieve_remainder_exponent (κ L Lmax : ℝ) (hκ : 0 < κ) (hκL : κ ≤ (32 * Lmax)⁻¹)
    (hL : 0 ≤ L) (hLL : L ≤ Lmax) (hLmax : 0 < Lmax) :
    8 * κ * L ≤ 1 / 4 ∧ 8 * κ * L - 3 / 8 ≤ -(1 / 8) := by
  have h1 : κ * Lmax ≤ 1 / 32 := by
    calc κ * Lmax ≤ (32 * Lmax)⁻¹ * Lmax := mul_le_mul_of_nonneg_right hκL hLmax.le
      _ = 1 / 32 := by field_simp
  have h2 : κ * L ≤ κ * Lmax := mul_le_mul_of_nonneg_left hLL hκ.le
  constructor <;> nlinarith

end H4P.HL.D.R8
