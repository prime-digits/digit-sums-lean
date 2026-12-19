import DigitSums.H4P.HL.D.R13_PairCorr

/-!
# `lem:parseval-sharp` (Paper 4 v7.6, l.260–267): the full frozen statement

Paper: `P4v76.tex` (v7.6), Lemma `lem:parseval-sharp`, l.260–267; the bound `eq:all-center-L2`
is defined at l.86–89.

Verbatim (l.260–267):

> **Lemma (Sharp-box Parseval and `W`-primary collapse for slowly growing `w(X)`).**
> Fix `d ≥ 2`, `k ∈ {1, …, d}`, `θ ∈ [0, 1/3)`, `η ∈ (0, 1/d]` with `kη > θ`, and
> `C_d = 2^{d+1}`. Assume `(eq:all-center-L2)` holds at scale `V = H^k` (for `A = 10` and
> `δ_arc = ½(kη − θ)`). Let `w = w(X) → ∞` slowly with `W = ∏_{p ≤ w(X)} p ≤ (log log X)^{1/100}`,
> `X' = X/W`, and `f(n) = (Λ̃_k(n) − 1) 1_{(X', C_d X']}(n)` for an admissible pair `(b, r) mod W`.
> Let `q = q' W^ς` and `L_0 ∈ ℤ_{≥1}` satisfy `1 ≤ q' ≤ Q_0`, `1 ≤ ς ≤ B_0`, and
> `H^k W^{−C_1} ≤ q L_0 ≤ H^k` for fixed constants `Q_0, B_0, C_1` independent of `X` and `W`.
> Then as `X → ∞`,
> `(X')^{−2} ∑_{|y| < X'} ∑_{z ∈ ℤ} |L_0^{−1} ∑_{t=1}^{L_0} f(z + qt) f(z + qt + y)|²
>   ≪_d Q_0/w(X)² + o_{d,η,Q_0,B_0,C_1}(1) = o(1)`.

## Reading of the statement (choices made, each the one the proof uses)

* `H`: the lemma is used (and its proof runs) uniformly for `X^η ≤ H ≤ X^{1/d}` (the range of
  `thm:reduction`); the conclusion is stated uniformly in that range.
* "`(eq:all-center-L2)` holds at scale `V = H^k` (for `A = 10`)": the proof (l.279) applies it to
  the sum `S` at each dyadic block `X_ℓ = 2^ℓ X`, `0 ≤ ℓ ≤ d`, on arcs of length `1/H^k`. So the
  hypothesis `AllCenterAtHk` is: there are `b, D > 0` and `C` such that, for large `X`, all `H` in
  the range, all `ℓ ≤ d` and all arcs `J = [t, t + 1/H^k]`,
  `∫_{J ∩ 𝔪_{b,D}(X_ℓ)} |S_{X_ℓ}|² ≤ C X_ℓ (log X_ℓ)^{−10}` — only `A = 10`, as printed. The
  level-`θ` hypothesis `AllCenterL2 θ` implies it whenever `kη > θ` (`allCenterAtHk_of_level`,
  below), with `δ = δ_arc`. `θ` and `δ_arc` enter the frozen statement only through this
  implication.
* "`∑_{z ∈ ℤ}`": all but finitely many terms vanish (`f` has finite support), so the sum is
  written as a bound for every finite set `Z` of `z` (equivalent).
* `≪_d Q_0/w² + o(1) = o(1)`: since `Q_0` is fixed and `w → ∞` this is the statement that the
  left side tends to `0` uniformly in the data; it is encoded as "for every `ε > 0`, eventually
  `≤ ε`".
* `q' , ς`: integers in `[1, Q_0]`, `[1, B_0]`; `C_1` any fixed real.

The objects are those of D's R13/R15 (`D/R13_PairCorr.lean`, `D/R15_Contradiction.lean`):
`fZ d k (w X) b r X` is `f` (`Λ̃_k(n) = (φ(W)/W) Λ'(Wn + b + r^k)`, `Λ'` = `Λ` on primes),
`Xp (w X) X = X/W`, `yWin X' = {y : |y| < X'}`, `admPairsBU d W` the admissible pairs
(`(b + r^j, W) = 1`, `0 ≤ j ≤ d`, `1 ≤ r ≤ W`, `0 ≤ b < W`).
-/

open Finset Filter Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3

namespace H4P.HL.E.PSharp

/-- `W(X) = ∏_{p ≤ w(X)} p ≤ (log log X)^{1/100}` for all large `X`. -/
def WSmall (w : ℝ → ℕ) : Prop :=
  ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log (Real.log X) ^ ((1 : ℝ) / 100)

/-- **Hypothesis of `lem:parseval-sharp`**: `eq:all-center-L2` at scale `V = H^k`, `A = 10`, at
each dyadic block `X_ℓ = 2^ℓ X` (`0 ≤ ℓ ≤ d`) used by the proof (l.279). -/
def AllCenterAtHk (d k : ℕ) (η : ℝ) : Prop :=
  ∃ b D C : ℝ, 0 < b ∧ 0 < D ∧ ∀ᶠ X : ℝ in atTop, ∀ H : ℕ, X ^ η ≤ (H : ℝ) →
    (H : ℝ) ≤ X ^ (1 / (d : ℝ)) → ∀ ℓ ≤ d, ∀ t : ℝ,
      ∫ α in Set.Icc t (t + 1 / (H : ℝ) ^ k) ∩ minorArcs (2 ^ ℓ * X) b D,
          ‖S (2 ^ ℓ * X) α‖ ^ 2 ≤
        C * (2 ^ ℓ * X) * Real.log (2 ^ ℓ * X) ^ (-(10 : ℝ))

/-- **`lem:parseval-sharp` (v7.6), conclusion.** For fixed `Q_0, B_0, C_1` and every `ε > 0`, for
all large `X`, uniformly in `X^η ≤ H ≤ X^{1/d}`, admissible `(b, r) mod W`, `1 ≤ q' ≤ Q_0`,
`1 ≤ ς ≤ B_0`, `q = q' W^ς`, and integers `L_0 ≥ 1` with `H^k W^{-C_1} ≤ q L_0 ≤ H^k`:
`(X')^{-2} ∑_{|y|<X'} ∑_{z∈Z} (L_0^{-1} ∑_{t=1}^{L_0} f(z+qt) f(z+qt+y))² ≤ ε` for every finite
`Z ⊆ ℤ`. -/
def ParsevalSharpFull (d k : ℕ) (η : ℝ) (w : ℝ → ℕ) : Prop :=
  ∀ Q₀ B₀ : ℕ, ∀ C₁ : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
    ∀ H : ℕ, X ^ η ≤ (H : ℝ) → (H : ℝ) ≤ X ^ (1 / (d : ℝ)) →
    ∀ b r : ℕ, (r, b) ∈ C3.R5BU.admPairsBU d (w X) →
    ∀ q' ∈ Icc 1 Q₀, ∀ ς ∈ Icc 1 B₀, ∀ L₀ : ℕ, 1 ≤ L₀ →
      (H : ℝ) ^ k * (primorial (w X) : ℝ) ^ (-C₁) ≤ ((q' * primorial (w X) ^ ς : ℕ) : ℝ) * L₀ →
      ((q' * primorial (w X) ^ ς : ℕ) : ℝ) * L₀ ≤ (H : ℝ) ^ k →
      ∀ Z : Finset ℤ,
        (1 / D.R15.Xp (w X) X ^ 2) * ∑ y ∈ yWin (D.R15.Xp (w X) X), ∑ z ∈ Z,
          ((1 / (L₀ : ℝ)) * ∑ t ∈ Icc 1 L₀,
            D.R15.fZ d k (w X) b r X (z + ((q' * primorial (w X) ^ ς : ℕ) : ℤ) * t) *
              D.R15.fZ d k (w X) b r X
                (z + ((q' * primorial (w X) ^ ς : ℕ) : ℤ) * t + y)) ^ 2 ≤ ε

/-! ## The level-`θ` hypothesis implies the single-scale one -/

/-- `AllCenterL2 θ` (`eq:all-center-L2` at level `θ`, l.86) implies `AllCenterAtHk d k η` when
`kη > θ` and `k ≤ d` (`δ = δ_arc = ½(kη − θ)`, `A = 10`): for large `X` and `H` in the range,
`V = H^k ∈ [X_ℓ^{θ+δ}, X_ℓ]` at every block. -/
theorem allCenterAtHk_of_level {θ : ℝ} (hL : AllCenterL2 θ) {d k : ℕ} (hk : 1 ≤ k)
    (hkd : k ≤ d) {η : ℝ} (hη : 0 < η) (hkη : θ < k * η) : AllCenterAtHk d k η := by
  set δ : ℝ := (k * η - θ) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨b, D, hb, hD, C, hC⟩ := hL 10 (by norm_num) δ hδ0
  refine ⟨b, D, C, hb, hD, ?_⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hkdR : (k : ℝ) ≤ d := by exact_mod_cast hkd
  have hθδ : θ + δ < k * η := by rw [hδ]; linarith
  -- `(2^d)^{θ+δ} X^{θ+δ} ≤ X^{kη}` eventually
  have hgap : 0 < k * η - (θ + δ) := by linarith
  have hev : ∀ᶠ X : ℝ in atTop, (2 : ℝ) ^ d * X ^ (θ + δ) ≤ X ^ ((k : ℝ) * η) := by
    have h1 : Tendsto (fun X : ℝ => X ^ (k * η - (θ + δ))) atTop atTop :=
      tendsto_rpow_atTop hgap
    filter_upwards [h1.eventually_ge_atTop ((2 : ℝ) ^ d), eventually_gt_atTop (0 : ℝ)]
      with X hX hX0
    have : X ^ ((k : ℝ) * η) = X ^ (k * η - (θ + δ)) * X ^ (θ + δ) := by
      rw [← Real.rpow_add hX0]; ring_nf
    rw [this]
    exact mul_le_mul_of_nonneg_right hX (Real.rpow_nonneg hX0.le _)
  filter_upwards [hev, eventually_ge_atTop (2 : ℝ)] with X hX hX2 H hH1 hH2 ℓ hℓ t
  have hX0 : 0 < X := by linarith
  have h2ℓ1 : (1 : ℝ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num)
  have h2ℓd : (2 : ℝ) ^ ℓ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hℓ
  have hXℓ : 2 ≤ 2 ^ ℓ * X := le_trans hX2 (le_mul_of_one_le_left hX0.le h2ℓ1)
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have hHk : X ^ ((k : ℝ) * η) ≤ (H : ℝ) ^ k := by
    rw [mul_comm, Real.rpow_mul hX0.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hX0.le _) hH1 k
  have hηd : η ≤ 1 / (d : ℝ) := by
    have h1 : X ^ η ≤ X ^ (1 / (d : ℝ)) := hH1.trans hH2
    have hX1 : 1 < X := by linarith
    exact (Real.rpow_le_rpow_left_iff hX1).1 h1
  have hkη1 : (k : ℝ) * η ≤ 1 := by
    calc (k : ℝ) * η ≤ d * (1 / d) := mul_le_mul hkdR hηd hη.le hd0.le
      _ = 1 := by field_simp
  refine hC _ hXℓ _ ?_ ?_ t
  · -- `X_ℓ^{θ+δ} ≤ (2^d)^{…} X^{θ+δ} ≤ 2^d X^{θ+δ} ≤ X^{kη} ≤ H^k`
    have hs : (2 ^ ℓ * X) ^ (θ + δ) = ((2 : ℝ) ^ ℓ) ^ (θ + δ) * X ^ (θ + δ) :=
      Real.mul_rpow (by positivity) hX0.le
    have ha : ((2 : ℝ) ^ ℓ) ^ (θ + δ) ≤ 2 ^ d := by
      have hθδ1 : θ + δ ≤ 1 := by linarith
      calc ((2 : ℝ) ^ ℓ) ^ (θ + δ) ≤ ((2 : ℝ) ^ ℓ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h2ℓ1 hθδ1
        _ = 2 ^ ℓ := Real.rpow_one _
        _ ≤ 2 ^ d := h2ℓd
    rw [hs]
    calc ((2 : ℝ) ^ ℓ) ^ (θ + δ) * X ^ (θ + δ) ≤ 2 ^ d * X ^ (θ + δ) :=
          mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hX0.le _)
      _ ≤ X ^ ((k : ℝ) * η) := hX
      _ ≤ (H : ℝ) ^ k := hHk
  · -- `H^k ≤ X^{k/d} ≤ X ≤ X_ℓ`
    have hHk' : (H : ℝ) ^ k ≤ X := by
      calc (H : ℝ) ^ k ≤ (X ^ (1 / (d : ℝ))) ^ k := pow_le_pow_left₀ hH0 hH2 k
        _ = X ^ ((k : ℝ) / d) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; ring_nf
        _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith)
            ((div_le_one hd0).2 hkdR)
        _ = X := Real.rpow_one X
    exact hHk'.trans (le_mul_of_one_le_left hX0.le h2ℓ1)

end H4P.HL.E.PSharp
