import DigitSums.H4P.HL.E.R13_Split

/-!
# Node R13 (Duet E): `lem:parseval-sharp`, the circle-method core of Paper 4 Theorem 1.1

Status: **DRAFT** (written, not compiled: `/home/claude/gate/READY` was absent).

Paper: `notes/duet/out/D/h4-v7.2/H4-final-v7.3.tex` (= v7.3), `lem:parseval-sharp`,
statement l.260–267, proof l.269–292, used at l.413 (v7.1: l.414–447, used at l.552–556).

Target: Duet D's all-`y` form `H4P.HL.D.R13.PairCorrMS` (`D/R13_PairCorr.lean`). R15 consumes
`ParsevalSharp` and `BoundaryStrip`, and D proved both from `PairCorrMS`
(`parsevalSharp_of_pairCorr`, `boundaryStrip_of_pairCorr`), so `PairCorrMS` is exactly what is
needed (nothing weaker suffices for the boundary strip either).

## Sub-node plan

Notation (paper l.270–279): `f = fZ d k (w X) b r X` (the `W`-tricked, recentred `Λ̃_k - 1` on
`(X', 2^{d+1} X']`, `X' = X/W`), `S = Sf d (w X) X`, `f̂(α) = ∑_{n∈S} f(n) e(-nα)`,
`F = |f̂|²` (`Fsq`), `q = q' W^{b'}`, `L = L₀`, `K(ξ) = |L⁻¹ ∑_{t≤L} e(qtξ)|²` (`Kq`),
`Ψ = L⁻² ∑_{t,t'≤L} c_f(q(t'-t))²` (`PsiT`), `𝔐' = majP X X' b_arc D_arc`, `𝔪' = 𝕋 ∖ 𝔐'`.

| id | paper | Lean | status |
|---|---|---|---|
| R13.1 | l.270–272 "exact Parseval in `z,y`": `Ψ = ∬ F(α)F(β)K(β-α)` | `psiT_eq_integral` (R13_Fourier) | DRAFT, no inputs |
| R13.2 | l.272–276 kernel facts: `0 ≤ K ≤ 1`, `K` even, continuous; `F ≥ 0`, continuous, `F ≤ (∑|f|)²` | `Kq_nonneg`, `Kq_le_one`, `Kq_neg`, `continuous_Kq`, `Fsq_nonneg`, `continuous_Fsq`, `Fsq_le` (R13_Fourier) | DRAFT, no inputs |
| R13.3 | l.283 `∫|f̂|² ≪ X'L` | `integral_Fsq` (Parseval, R13_Fourier); `abs_fZ_le`, `sum_fZ_sq_le` (here; trivial bound `≪ X' L²`, enough) | DRAFT, no inputs |
| R13.4 | l.277–280 split `𝔐' × 𝔐'` vs. "by symmetry `β ∈ 𝔪'`" | `majP`, `measurableSet_majP`, `split_le` (R13_Split) | DRAFT, no inputs |
| R13.5 | l.280–286 minor arcs: `sup_γ ∫_{𝔪'} F(β)K(β-γ)dβ ≤ X'/L^A` | `MinorArcBound` (open child, below) | OPEN, CONDITIONAL on `AllCenterL2 θ` (theorem hypothesis eq:all-center-L2), `θ < η` |
| R13.5a | covering: `K(ξ) ≤ min(1,(qL‖ξ‖_{1/q})^{-2})`, so `∫_{𝔪'} F K(·-γ) ≤ C q sup_J ∫_{J∩𝔪'} F` over intervals `J` of length `1/V`, `V = min(qL₀, X)` | — | OPEN |
| R13.5b | `W`-trick, pointwise: `|f̂(β)|² ≤ 2(φ(W)/W)² W⁻¹ ∑_{c mod W} |S'((c-β)/W)|² + 2|1̂(β)|²` | — | OPEN |
| R13.5c | dyadic tiling of `(X', 2^{d+1}X']` into `(X_ℓ, 2X_ℓ]`, boundary terms `O(b+P_k)`, prime powers `∫|S - S'|² ≪ X^{1/2} L²` | — | OPEN |
| R13.5d | arc transport: `β ∈ 𝔪'(b,D)` ⇒ `(c-β)/W ∈ 𝔪_{b',D'}(X_ℓ)` (needs `W ≤ log X`) | — | OPEN |
| R13.5e | apply `AllCenterL2 θ` at `V`, `A₀ ≥ A + B + 3`, `δ = η - θ`; enlarge `D` | — | OPEN |
| R13.5f | `∫_{𝔪'} |1̂|² ≪ X'/L^D` (geometric sum) | — | OPEN |
| R13.6 | l.287–292 major arcs: `∬_{𝔐'×𝔐'} F F K ≤ ε X'²` | `MajorArcBound` (open child, below) | OPEN, CONDITIONAL on `SiegelWalfisz` (accepted Input, `D/R2_BaseTerm.lean`) |
| R13.6a | arcs of `𝔐'` disjoint for large `X` | — | OPEN |
| R13.6b | SW + partial summation: `f̂(a/q₀+ξ) = g(a,q₀)·1̂(ξ) + O(X'L^{-B})`, `g = μ(q₀)e(·)/φ(q₀)` if `(q₀,W)=1`, `q₀>1`, else `0` (Ramanujan sums, CRT) | — | OPEN |
| R13.6c | off-diagonal arcs: `K ≤ L^{4b}/L₀²` (`HL_WPrimary.centre_separation`) | — | OPEN |
| R13.6d | `W`-primary collapse: surviving pairs have `q₀ ⊥ W`, `≤ Q` many shifts (`HL_WPrimary.card_surviving_le`) | — | OPEN |
| R13.6e | `ℚ/ℤ` Cauchy–Schwarz + `∑_{q₀>w} μ²/φ³ ≪ 1/w²` (`HL_MuPhiTail`) | — | OPEN |
| R13.6f | assembly of R13.6a–e | — | OPEN |
| R13.7 | l.284–286 + l.292: assembly `Ψ ≤ ε X'²` | `pairCorrMS_of_arcs` (here) | DRAFT, from R13.1–R13.4 + the two open children |
| R13.8 | R15 children with R13 replaced by its two arc children | `R15ChildrenArcs`, `r15ChildrenP_of_arcs` (here) | DRAFT |

## Main results of this file (DRAFT)

* `abs_fZ_le`, `sum_fZ_sq_le` — `|f| ≤ log(2^{d+2}X) + 1`, `∑_S f² ≤ 2^{d+1} X' (log(2^{d+2}X)+1)²`.
* `MinorArcBound`, `MajorArcBound` — the two open analytic children (R13.5, R13.6).
* `tail_le` — the arithmetic of l.284–286.
* `pairCorrMS_of_arcs` — **R13.7**: `MinorArcBound ∧ MajorArcBound ∧ (W ≤ log X eventually)`
  ⇒ `PairCorrMS`.
* `R15ChildrenArcs`, `r15ChildrenP_of_arcs` — D's `R15ChildrenP` with `PairCorrMS` replaced by the
  two arc children.
-/

open Finset MeasureTheory Filter
open scoped ComplexConjugate

namespace H4P.HL.E.R13

open H4P.SpecHL H4P.HL

/-! ### R13.3: the `L²` bound for `f` -/

/-- `shift r k ≤ r^k`. -/
theorem shift_le_pow (r k : ℕ) : shift r k ≤ r ^ k := by
  unfold shift
  split_ifs
  · exact Nat.zero_le _
  · exact le_rfl

/-- **R13.3 (pointwise)**: `|f(n)| ≤ log(2^{d+2} X) + 1`, given `b + P_k(r) ≤ 2^{d+1} X`. -/
theorem abs_fZ_le (d k w b r : ℕ) (X : ℝ) (hX : 1 ≤ X)
    (hb : (b : ℝ) + (shift r k : ℕ) ≤ 2 ^ (d + 1) * X) (z : ℤ) :
    |D.R15.fZ d k w b r X z| ≤ Real.log (2 ^ (d + 2) * X) + 1 := by
  have hW : (0 : ℝ) < primorial w := by exact_mod_cast HL2a.primorial_pos w
  have hW0 : (primorial w : ℝ) ≠ 0 := hW.ne'
  have h1X : (1 : ℝ) ≤ 2 ^ (d + 2) * X :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hX
  have hlog0 : 0 ≤ Real.log (2 ^ (d + 2) * X) := Real.log_nonneg h1X
  unfold D.R15.fZ C3.R5BU.fbu C3.fk C3.LamTilde
  split_ifs with hn
  · rw [mul_one]
    -- the argument `m = W n + (b + P_k(r))` of `Λ` is `≤ 2^{d+2} X`
    have hm : ((primorial w * z.toNat + (b + shift r k) : ℕ) : ℝ) ≤ 2 ^ (d + 2) * X := by
      push_cast
      have h2 : (primorial w : ℝ) * (z.toNat : ℝ) ≤ 2 ^ (d + 1) * X := by
        have := mul_le_mul_of_nonneg_left hn.2 hW.le
        calc (primorial w : ℝ) * (z.toNat : ℝ) ≤ primorial w * (2 ^ (d + 1) * (X / primorial w)) :=
              this
          _ = 2 ^ (d + 1) * X := by field_simp <;> ring
      have h3 : (2 : ℝ) ^ (d + 2) = 2 ^ (d + 1) + 2 ^ (d + 1) := by ring
      rw [h3]
      linarith
    -- `0 ≤ Λ'(m) ≤ log m ≤ log(2^{d+2} X)`
    have hv0 : 0 ≤ HL2a.vMp (primorial w * z.toNat + (b + shift r k)) := by
      unfold HL2a.vMp vM
      split_ifs
      · exact ArithmeticFunction.vonMangoldt_nonneg
      · exact le_rfl
    have hv1 : HL2a.vMp (primorial w * z.toNat + (b + shift r k)) ≤
        Real.log (2 ^ (d + 2) * X) := by
      unfold HL2a.vMp vM
      split_ifs
      · refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
        rcases Nat.eq_zero_or_pos (primorial w * z.toNat + (b + shift r k)) with h0 | h0
        · rw [h0, Nat.cast_zero, Real.log_zero]; exact hlog0
        · exact Real.log_le_log (by exact_mod_cast h0) hm
      · exact hlog0
    have hφ0 : (0 : ℝ) ≤ (Nat.totient (primorial w) : ℝ) / primorial w := by positivity
    have hφ1 : (Nat.totient (primorial w) : ℝ) / primorial w ≤ 1 := by
      rw [div_le_one hW]; exact_mod_cast Nat.totient_le _
    have ha0 : 0 ≤ (Nat.totient (primorial w) : ℝ) / primorial w *
        HL2a.vMp (primorial w * z.toNat + (b + shift r k)) := mul_nonneg hφ0 hv0
    have ha1 : (Nat.totient (primorial w) : ℝ) / primorial w *
        HL2a.vMp (primorial w * z.toNat + (b + shift r k)) ≤ Real.log (2 ^ (d + 2) * X) :=
      (mul_le_of_le_one_left hv0 hφ1).trans hv1
    rw [abs_le]
    constructor <;> linarith
  · rw [mul_zero, abs_zero]; linarith

/-- **R13.3 (`L²`)**: `∑_{n∈S} f(n)² ≤ 2^{d+1} X' (log(2^{d+2} X) + 1)²` (the paper's
`∫|f̂|² ≪ X' L`, l.283, with the trivial `L²` in place of `L`; enough for l.284). -/
theorem sum_fZ_sq_le (d k w b r : ℕ) (X : ℝ) (hX : 1 ≤ X)
    (hb : (b : ℝ) + (shift r k : ℕ) ≤ 2 ^ (d + 1) * X) :
    ∑ n ∈ D.R13.Sf d w X, D.R15.fZ d k w b r X n ^ 2 ≤
      2 ^ (d + 1) * D.R15.Xp w X * (Real.log (2 ^ (d + 2) * X) + 1) ^ 2 := by
  have hW : (0 : ℝ) < primorial w := by exact_mod_cast HL2a.primorial_pos w
  have hXp : 0 ≤ D.R15.Xp w X := by unfold D.R15.Xp; exact div_nonneg (by linarith) hW.le
  have hpt : ∀ n ∈ D.R13.Sf d w X,
      D.R15.fZ d k w b r X n ^ 2 ≤ (Real.log (2 ^ (d + 2) * X) + 1) ^ 2 := fun n _ => by
    have := pow_le_pow_left₀ (abs_nonneg _) (abs_fZ_le d k w b r X hX hb n) 2
    rwa [sq_abs] at this
  refine (sum_le_card_nsmul _ _ _ hpt).trans ?_
  rw [nsmul_eq_mul]
  have hcard : ((D.R13.Sf d w X).card : ℝ) ≤ 2 ^ (d + 1) * D.R15.Xp w X := by
    unfold D.R13.Sf
    rw [Int.card_Icc]
    have h : ((⌊2 ^ (d + 1) * D.R15.Xp w X⌋₊ : ℤ) + 1 - 1).toNat =
        ⌊2 ^ (d + 1) * D.R15.Xp w X⌋₊ := by simp
    rw [h]
    exact Nat.floor_le (mul_nonneg (by positivity) hXp)
  exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)

/-! ### The two open analytic children (R13.5, R13.6) -/

/-- **R13.5 (open; l.280–282)**: the minor-arc bound, uniformly in the shift `γ` of the kernel:
for every `Q, B, A` there are `b_arc, D_arc > 0` such that eventually, uniformly in the data of
l.531 and in `q' ≤ Q`, `b' ≤ B`,
`sup_γ ∫₀¹ 1_{𝔪'}(x) |f̂(x)|² K_{q'W^{b'},L₀}(x - γ) dx ≤ X' / (log X)^A`.
Expected proof: R13.5a–f from `AllCenterL2 θ` (`θ < η`), with `A₀ ≥ A + B + 3`. -/
def MinorArcBound (K : C3.KappaData) (κ : ℝ) (d k : ℕ) (η : ℝ) (w : ℝ → ℕ) : Prop :=
  ∀ Q B A : ℕ, ∃ ba Da : ℝ, 0 < ba ∧ 0 < Da ∧ D.R15.EvU d η w fun X H b r =>
    ∀ q' ∈ Icc 1 Q, ∀ b' ∈ Icc 1 B, ∀ γ : ℝ,
      ∫ x in (0 : ℝ)..1,
        (majP X (D.R15.Xp (w X) X) ba Da)ᶜ.indicator
            (Fsq (D.R13.Sf d (w X) X) (D.R15.fZ d k (w X) b r X)) x *
          Kq (q' * primorial (w X) ^ b') (D.R15.L0 K κ k (w X) H) (x - γ) ≤
        D.R15.Xp (w X) X / Real.log X ^ A

/-- **R13.6 (open; l.287–292)**: the major-arc bound: for all `b_arc, D_arc > 0`, `Q, B`,
`ε > 0`, eventually, uniformly,
`∬_{𝔐' × 𝔐'} |f̂(α)|² |f̂(β)|² K(β - α) ≤ ε X'²`.
Expected proof: R13.6a–f from `SiegelWalfisz` (accepted Input), `w → ∞`, `W ≤ log X`. -/
def MajorArcBound (K : C3.KappaData) (κ : ℝ) (d k : ℕ) (η : ℝ) (w : ℝ → ℕ) : Prop :=
  ∀ ba Da : ℝ, 0 < ba → 0 < Da → ∀ Q B : ℕ, ∀ ε : ℝ, 0 < ε → D.R15.EvU d η w fun X H b r =>
    ∀ q' ∈ Icc 1 Q, ∀ b' ∈ Icc 1 B,
      (∫ α in (0 : ℝ)..1, ∫ β in (0 : ℝ)..1,
        (majP X (D.R15.Xp (w X) X) ba Da).indicator
            (Fsq (D.R13.Sf d (w X) X) (D.R15.fZ d k (w X) b r X)) α *
          (majP X (D.R15.Xp (w X) X) ba Da).indicator
            (Fsq (D.R13.Sf d (w X) X) (D.R15.fZ d k (w X) b r X)) β *
          Kq (q' * primorial (w X) ^ b') (D.R15.L0 K κ k (w X) H) (β - α)) ≤
        ε * D.R15.Xp (w X) X ^ 2

/-! ### R13.7: assembly -/

/-- The arithmetic of l.284–286: `2 · (∫F) · X'/L⁴ ≤ (ε/2) X'²` once `∫F ≤ 2^{d+1} X'(ℓ+1)²`,
`ℓ + 1 ≤ 2L` and `L ≥ 2^{d+5}/ε`. -/
theorem tail_le (d : ℕ) (ε P Lg ℓ I : ℝ) (hε : 0 < ε) (hP : 0 ≤ P) (hLg1 : 1 ≤ Lg)
    (hLgε : 2 ^ (d + 5) / ε ≤ Lg) (hℓ0 : 0 ≤ ℓ + 1) (hℓ : ℓ + 1 ≤ 2 * Lg)
    (hI : I ≤ 2 ^ (d + 1) * P * (ℓ + 1) ^ 2) :
    2 * I * (P / Lg ^ 4) ≤ ε / 2 * P ^ 2 := by
  have hLgpos : 0 < Lg := by linarith
  have hLg0 : Lg ≠ 0 := ne_of_gt hLgpos
  have hsq : (ℓ + 1) ^ 2 ≤ 4 * Lg ^ 2 := by
    have h := mul_le_mul hℓ hℓ hℓ0 (by linarith)
    nlinarith [h]
  have hJ : I ≤ 2 ^ (d + 1) * P * (4 * Lg ^ 2) :=
    hI.trans (mul_le_mul_of_nonneg_left hsq (mul_nonneg (by positivity) hP))
  have hm0 : 0 ≤ P / Lg ^ 4 := div_nonneg hP (by positivity)
  have hcoef : (2 : ℝ) ^ (d + 4) / Lg ^ 2 ≤ ε / 2 := by
    rw [div_le_iff₀ (pow_pos hLgpos 2)]
    have h5 : (2 : ℝ) ^ (d + 5) ≤ Lg * ε := (div_le_iff₀ hε).1 hLgε
    have hpow : (2 : ℝ) ^ (d + 5) = 2 * 2 ^ (d + 4) := by ring
    have hL2 : Lg ≤ Lg ^ 2 := by nlinarith
    have h6 : ε * Lg ≤ ε * Lg ^ 2 := mul_le_mul_of_nonneg_left hL2 hε.le
    nlinarith [h5, hpow, h6]
  calc 2 * I * (P / Lg ^ 4) ≤ 2 * (2 ^ (d + 1) * P * (4 * Lg ^ 2)) * (P / Lg ^ 4) :=
        mul_le_mul_of_nonneg_right (by linarith) hm0
    _ = (2 ^ (d + 4) / Lg ^ 2) * P ^ 2 := by field_simp <;> ring
    _ ≤ ε / 2 * P ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)

/-- `b + P_k(r) ≤ 2^{d+1} X` for admissible `(r, b)` once `W ≤ log X` and `(log X)^k ≤ X`. -/
theorem shift_bound (d k b r W : ℕ) (X : ℝ) (hX : 1 ≤ X) (hbW : b < W) (hrW : r ≤ W)
    (hWlog : (W : ℝ) ≤ Real.log X) (hlogk : Real.log X ^ k ≤ X) :
    (b : ℝ) + (shift r k : ℕ) ≤ 2 ^ (d + 1) * X := by
  have hlogX : Real.log X ≤ X := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < X); linarith
  have hb : (b : ℝ) ≤ X := by
    have : (b : ℝ) ≤ W := by exact_mod_cast hbW.le
    linarith
  have hs : ((shift r k : ℕ) : ℝ) ≤ X := by
    have h1 : ((shift r k : ℕ) : ℝ) ≤ (r : ℝ) ^ k := by exact_mod_cast shift_le_pow r k
    have h2 : (r : ℝ) ^ k ≤ (W : ℝ) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hrW) k
    have h3 : (W : ℝ) ^ k ≤ Real.log X ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hWlog k
    linarith
  have h2 : (2 : ℝ) ≤ 2 ^ (d + 1) := by
    rw [pow_succ]
    have : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    linarith
  have h4 := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ X)
  linarith

/-- **R13.7 (l.284–286, l.292): `PairCorrMS` from the two arc bounds.** Proved from R13.1
(`psiT_eq_integral`), R13.2, R13.3 (`integral_Fsq`, `sum_fZ_sq_le`), R13.4 (`split_le`) and the
two open children, with `A = 4`, `m = X'/(log X)^4`, and the major arcs at `ε/2`. -/
theorem pairCorrMS_of_arcs (K : C3.KappaData) (κ : ℝ) (d k : ℕ) (η : ℝ) (w : ℝ → ℕ)
    (hW : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X)
    (hmin : MinorArcBound K κ d k η w) (hmaj : MajorArcBound K κ d k η w) :
    H4P.HL.D.R13.PairCorrMS K κ d k η w := by
  intro Q B ε hε
  obtain ⟨ba, Da, hba, hDa, hminE⟩ := hmin Q B 4
  have hmajE := hmaj ba Da hba hDa Q B (ε / 2) (half_pos hε)
  have hlogk : ∀ᶠ X : ℝ in atTop, Real.log X ^ k ≤ X := by
    filter_upwards [(Real.isLittleO_pow_log_id_atTop (n := k)).bound one_pos,
      eventually_ge_atTop (1 : ℝ)] with X hX hX1
    simp only [id, one_mul, Real.norm_eq_abs] at hX
    have := (le_abs_self (Real.log X ^ k)).trans hX
    rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ X)] at this
  have hbig : ∀ᶠ X : ℝ in atTop,
      ((d : ℝ) + 2) * Real.log 2 + 1 + 2 ^ (d + 5) / ε ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  filter_upwards [hminE, hmajE, hW, eventually_ge_atTop (1 : ℝ), hlogk, hbig]
    with X h1 h2 h3 hX1 hlk hlb
  intro H b r hval q' hq' b' hb'
  -- constants
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hε' : 0 < 2 ^ (d + 5) / ε := div_pos (by positivity) hε
  have hd0 : (0 : ℝ) ≤ ((d : ℝ) + 2) * Real.log 2 := mul_nonneg (by positivity) hlog2.le
  have hLg1 : 1 ≤ Real.log X := by linarith
  have hLgε : 2 ^ (d + 5) / ε ≤ Real.log X := by linarith
  have hWp : (0 : ℝ) < primorial (w X) := by exact_mod_cast HL2a.primorial_pos (w X)
  have hP : 0 ≤ D.R15.Xp (w X) X := by
    unfold D.R15.Xp; exact div_nonneg (by linarith) hWp.le
  -- the admissible pair: `1 ≤ r ≤ W`, `b < W`
  have hrb := (Finset.mem_filter.1 hval.2.2).1
  rw [Finset.mem_product] at hrb
  have hr := Finset.mem_Icc.1 hrb.1
  have hbW := Finset.mem_range.1 hrb.2
  have hbk : (b : ℝ) + (shift r k : ℕ) ≤ 2 ^ (d + 1) * X :=
    shift_bound d k b r (primorial (w X)) X hX1 hbW hr.2 h3 hlk
  -- `ℓ = log(2^{d+2} X) = (d+2) log 2 + log X`
  have hℓeq : Real.log (2 ^ (d + 2) * X) = ((d : ℝ) + 2) * Real.log 2 + Real.log X := by
    rw [Real.log_mul (by positivity) (ne_of_gt (by linarith : (0 : ℝ) < X)), Real.log_pow]
    push_cast; ring
  have hℓ0 : 0 ≤ Real.log (2 ^ (d + 2) * X) + 1 := by rw [hℓeq]; linarith
  have hℓ : Real.log (2 ^ (d + 2) * X) + 1 ≤ 2 * Real.log X := by rw [hℓeq]; linarith
  -- R13.1
  have hfs := D.R13.fZ_support d k (w X) b r X (by linarith)
  have hcorr : D.R13.corrZ (D.R15.fZ d k (w X) b r X) =
      D.R13.corr (D.R13.Sf d (w X) X) (D.R15.fZ d k (w X) b r X) :=
    funext (D.R13.corrZ_eq _ _ hfs)
  have hq1 : 1 ≤ q' * primorial (w X) ^ b' :=
    Nat.succ_le_of_lt (Nat.mul_pos (by have := (Finset.mem_Icc.1 hq').1; omega)
      (pow_pos (HL2a.primorial_pos _) _))
  rw [hcorr, psiT_eq_integral _ _ hfs _ _ hq1]
  -- R13.4 with the minor-arc child
  have hsplit := split_le (Fsq (D.R13.Sf d (w X) X) (D.R15.fZ d k (w X) b r X))
    (Kq (q' * primorial (w X) ^ b') (D.R15.L0 K κ k (w X) H))
    (continuous_Fsq _ _) (Fsq_nonneg _ _) _ (Fsq_le _ _)
    (continuous_Kq _ _) (Kq_nonneg _ _) (Kq_le_one _ _) (Kq_neg _ _)
    (majP X (D.R15.Xp (w X) X) ba Da) (measurableSet_majP _ _ _ _) _
    (h1 H b r hval q' hq' b' hb')
  -- the major arcs
  have hM := h2 H b r hval q' hq' b' hb'
  -- R13.3
  have hI : (∫ α in (0 : ℝ)..1, Fsq (D.R13.Sf d (w X) X) (D.R15.fZ d k (w X) b r X) α) ≤
      2 ^ (d + 1) * D.R15.Xp (w X) X * (Real.log (2 ^ (d + 2) * X) + 1) ^ 2 := by
    rw [integral_Fsq]
    exact sum_fZ_sq_le d k (w X) b r X hX1 hbk
  have htail := tail_le d ε (D.R15.Xp (w X) X) (Real.log X) (Real.log (2 ^ (d + 2) * X)) _
    hε hP hLg1 hLgε hℓ0 hℓ hI
  linarith

/-! ### R13.8: R15's children with R13 replaced by its two arc children -/

/-- D's `R15ChildrenP` with the all-`y` R13 (`PairCorrMS`) replaced by its two open arc children
`MinorArcBound` (R13.5) and `MajorArcBound` (R13.6). -/
def R15ChildrenArcs : Prop :=
  ∀ θ : ℝ, 0 ≤ θ → θ < 1 / 3 → AllCenterL2 θ →
    ∀ d : ℕ, 2 ≤ d → ∀ η : ℝ, θ < η → η ≤ 1 / (d : ℝ) → ∀ e : ℝ, ∀ Bb : ℕ,
      ∃ K : C3.KappaData, e ≤ K.Cpel ∧ (Bb : ℝ) ≤ K.Bpel ∧ ∃ κ : ℝ, K.Admissible κ ∧
        ∃ w : ℝ → ℕ, Tendsto w atTop atTop ∧
          (∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) ∧
          ∀ k ∈ Icc 1 d, D.R15.SecondMoment d k η w ∧ D.R15.TransferT1 K κ d k η w ∧
            MinorArcBound K κ d k η w ∧ MajorArcBound K κ d k η w

/-- **R13.8**: `R15ChildrenArcs → R15ChildrenP` (hence, by D's `headline_of_childrenP`, the
headline from the published inputs and the open children `SecondMoment`, `TransferT1`,
`MinorArcBound`, `MajorArcBound`). -/
theorem r15ChildrenP_of_arcs (h : R15ChildrenArcs) : H4P.HL.D.R13.R15ChildrenP := by
  intro θ hθ0 hθ hL d hd η hθη hη e Bb
  obtain ⟨K, hKC, hKB, κ, hκ, w, hw, hW, hk⟩ := h θ hθ0 hθ hL d hd η hθη hη e Bb
  refine ⟨K, hKC, hKB, κ, hκ, w, hw, hW, fun k hk' => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hk k hk'
  exact ⟨h1, h2, pairCorrMS_of_arcs K κ d k η w hW h3 h4⟩

end H4P.HL.E.R13
