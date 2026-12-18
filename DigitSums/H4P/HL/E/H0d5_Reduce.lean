import DigitSums.H4P.HL.E.H0d5_ArcsG
import DigitSums.H4P.HL.E.H0d_MidDegree

/-!
# Node H0d.5 (Duet E seat): `R15ChildrenScale` from the uniform children of the main headline

Status: **DRAFT** (written, not compiled: `/home/claude/gate/READY` was absent).

Paper: v7.3 (`notes/duet/out/D/h4-v7.2/H4-final-v7.3.tex`): `thm:main-grh` item (2) (l.78),
`rem:uncond-obstruction` (l.243–245), the parenthesis at l.353, `lem:parseval-sharp`
(statement l.260–267: hypothesis "`eq:all-center-L2` holds at scale `V = H^k`", `kη > θ`;
minor arcs l.279–286).

## The problem

`H0d_MidDegree.midDegree_of_childrenScale` proves the frozen `Stmt.MidDegree` from the
published inputs and the open child `R15ChildrenScale` (H0d.4): at the natural scale
`H = ⌊X^{1/d}⌋`, for every step `k`, `SecondMomentG`, `TransferT1G` and `PairCorrMSG`, with one
choice of `K, κ, w`. The main headline (D's `R13.headline_of_childrenP` with E's
`R13.r15ChildrenP_of_arcs`) uses the open children `R15ChildrenArcs`: under `AllCenterL2 θ`, for
`η ∈ (θ, 1/d]`, `∃ K κ w` with `SecondMoment`, `TransferT1`, `MinorArcBound`, `MajorArcBound`,
uniformly in `X^η ≤ H ≤ X^{1/d}`. That package cannot be fed to H0d as it stands: for
`5 ≤ d ≤ 8` the only unconditional level is `θ = 8/33 > 1/d`, so `(θ, 1/d]` is empty and
`R15ChildrenArcs` says nothing; and at step `k = 1` the all-center bound is only known at the
single scale `V = ⌊X^{1/d}⌋`.

## The design (no analytic step stated twice)

1. **The minor-arc analysis is stated once, per scale** (`MinorArcAnalysis`, OPEN, R13.5): from
   the all-center bound on an arbitrary set `Ok` of pairs `(X, V)` (`AllCenterOn Ok`) to the
   minor-arc bound over an arbitrary range `Rg` of `H`, provided every dyadic block
   `X_ℓ = 2^ℓ X` (`0 ≤ ℓ ≤ d`, the tiling of l.279) has an allowed scale
   `V ≤ (log X)^c H^k` (`ScaleFit`). The two hypotheses of the paper are instances of
   `AllCenterOn`: level `θ` (`allCenterOn_of_level`, `V ∈ [X^{θ+δ}, X]`) and the single scale
   `V(X)` (`allCenterOn_of_at`, the hypothesis of `Stmt.MidDegree`).
2. **The other uniform children carry no `θ`** (`R15ChildrenU`): for every `d ≥ 2`,
   `η ∈ (0, 1/d]` and Peluse data `(e, B_b)`, `∃ K κ w` with `SecondMoment`, `TransferT1`,
   `MajorArcBound` uniformly in `X^η ≤ H ≤ X^{1/d}` (none of the three uses
   `eq:all-center-L2`: they are Selberg's sieve slot, R9 with R8, and R13.6 with
   Siegel–Walfisz).
3. Then
   * `r15ChildrenArcs_of_U` — `MinorArcAnalysis ∧ R15ChildrenU → R15ChildrenArcs` (the main
     headline's open children), hence `headline_of_U`;
   * `r15ChildrenU_of_arcs` — conversely `R15ChildrenArcs ∧ AllCenterL2 0 → R15ChildrenU`, so
     `R15ChildrenU` asks nothing that the GRH case of the main headline does not already ask;
   * `r15ChildrenScale_of_U` — `MinorArcAnalysis ∧ R15ChildrenU → R15ChildrenScale`, hence
     `midDegree_of_U : … → Stmt.MidDegree`. Here `SecondMomentG`, `TransferT1G` and the major
     arcs come from `R15ChildrenU` at `η = 1/(2d)` (the natural scale lies in
     `[X^{1/(2d)}, X^{1/d}]` for large `X`, Duet C's `natural_scale_admissible_half`); the minor
     arcs at step `k ≥ 2` come from `MinorArcAnalysis` with `AllCenterL2 θ`, `θ < 2/d`
     (`scaleFit_nat_high`: `V = X_ℓ^{θ+δ} ≤ 2^d X^{k/d} ≤ log X · H^k`); at step `k = 1` from
     `MinorArcAnalysis` with the single-scale bound (`scaleFit_nat_one`:
     `V(X_ℓ) = ⌊(2^ℓ X)^{1/d}⌋ ≤ 2 X^{1/d} ≤ 4H ≤ log X · H`).

So H0d costs exactly the main headline's open children (with `MinorArcBound` replaced by its
per-scale form `MinorArcAnalysis`, from which `minorArcBound_of_level` recovers it):
`Stmt.MidDegree` follows from Selberg's upper sieve, Siegel–Walfisz, Peluse [Pel20, Thm 3.3]
(the inputs of D's `headline_of_childrenP`), and the two open statements `R15ChildrenU`,
`MinorArcAnalysis`; `MRT_MinorArc` is a hypothesis of the frozen statement itself.

## Paper gap recorded here (l.279, l.260–262)

`lem:parseval-sharp` assumes `eq:all-center-L2` "at scale `V = H^k`" and applies it to `S` at
each block `X_ℓ = 2^ℓ X`. Under the single-scale hypothesis of item (2) (`V = V(X)` with the same
`X` as in `S`), the block `X_ℓ` only gets arcs of length `1/V(X_ℓ)`, `V(X_ℓ) = ⌊(2^ℓX)^{1/d}⌋`,
not `1/H`. The fix is a covering (`V(X_ℓ) ≤ 4H`, so an arc of length `1/H` is covered by at most
5 arcs of length `1/V(X_ℓ)`, a constant loss), which `MinorArcAnalysis` builds in by allowing
any `0 < V ≤ (log X)^c H^k`.
-/

open Finset Filter Topology Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3

namespace H4P.HL.E.H0d5

open H4P.HL.E.H0d (EvUG NatRg natRg_in_range secondMomentG_of transferT1G_of
  SecondMomentG TransferT1G PairCorrMSG R15ChildrenScale midDegree_of_childrenScale)

/-! ## The all-center bound on a set of `(X, V)` -/

/-- `eq:all-center-L2` on the set `Ok` of pairs `(X, V)`: for every `A > 0` there are `b, D > 0`
and `C` such that for all `X ≥ 2`, all `V` with `Ok X V` and all arcs `J = [t, t + 1/V]`,
`∫_{J ∩ 𝔪_{b,D}} |S(α)|² dα ≤ C X (log X)^{-A}`. Both `SpecHL.AllCenterL2 θ` (for each `δ`) and
`C2.AllCenterL2At V` are instances (`allCenterOn_of_level`, `allCenterOn_of_at`). -/
def AllCenterOn (Ok : ℝ → ℝ → Prop) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ b D : ℝ, 0 < b ∧ 0 < D ∧ ∃ C : ℝ,
    ∀ X : ℝ, 2 ≤ X → ∀ V : ℝ, Ok X V → ∀ t : ℝ,
      ∫ α in Set.Icc t (t + 1 / V) ∩ H4P.SpecHL.minorArcs X b D, ‖H4P.SpecHL.S X α‖ ^ 2
        ≤ C * X * Real.log X ^ (-A)

/-- The scales of level `θ` with margin `δ`: `X^{θ+δ} ≤ V ≤ X`. -/
def LevelOk (θ δ : ℝ) : ℝ → ℝ → Prop := fun X V => X ^ (θ + δ) ≤ V ∧ V ≤ X

/-- The single scale `V = V₀(X)`. -/
def AtOk (V₀ : ℝ → ℝ) : ℝ → ℝ → Prop := fun X V => V = V₀ X

theorem allCenterOn_of_level {θ δ : ℝ} (hL : H4P.SpecHL.AllCenterL2 θ) (hδ : 0 < δ) :
    AllCenterOn (LevelOk θ δ) := by
  intro A hA
  obtain ⟨b, D, hb, hD, C, hC⟩ := hL A hA δ hδ
  exact ⟨b, D, hb, hD, C, fun X hX V hV t => hC X hX V hV.1 hV.2 t⟩

theorem allCenterOn_of_at {V₀ : ℝ → ℝ} (h : H4P.HL.C2.AllCenterL2At V₀) :
    AllCenterOn (AtOk V₀) := by
  intro A hA
  obtain ⟨b, D, hb, hD, C, hC⟩ := h A hA
  refine ⟨b, D, hb, hD, C, fun X hX V hV t => ?_⟩
  have hV' : V = V₀ X := hV
  subst hV'
  exact hC X hX t

/-! ## The per-scale minor-arc analysis (OPEN, stated once) -/

/-- Every dyadic block `X_ℓ = 2^ℓ X` (`0 ≤ ℓ ≤ d`; they tile `(X, 2^{d+1}X]`, l.279) has an
allowed scale `V` (`Ok X_ℓ V`) with `0 < V ≤ (log X)^c H^k`, for large `X`, uniformly in
`Rg X H`. (`0 < V` matters: for `V ≤ 0` the "arc" `[t, t + 1/V]` is empty or a point, so
`AllCenterOn` would hold for free.) -/
def ScaleFit (Ok : ℝ → ℝ → Prop) (d k : ℕ) (Rg : ℝ → ℕ → Prop) : Prop :=
  ∃ c : ℝ, ∀ᶠ X : ℝ in atTop, ∀ H : ℕ, Rg X H → ∀ ℓ ∈ Finset.range (d + 1),
    ∃ V : ℝ, 0 < V ∧ Ok (2 ^ ℓ * X) V ∧ V ≤ Real.log X ^ c * (H : ℝ) ^ k

/-- **H0d.5 = R13.5 per scale (OPEN; v7.3 l.279–286).** The minor-arc analysis of
`lem:parseval-sharp`, for an arbitrary set `Ok` of scales and an arbitrary range `Rg` of `H`:
if `eq:all-center-L2` holds on `Ok` and every block `X_ℓ = 2^ℓ X` has an allowed scale
`0 < V ≤ (log X)^c H^k`, then the minor-arc bound `MinorArcBoundG` holds over `Rg`.

Expected proof (E's R13.5a–f, written per scale): `K_{q,L₀}(ξ) ≤ min(1, (2L₀‖qξ‖)^{-2})`, so
`sup_γ ∫_{𝔪'} F K(·-γ) ≪ q · sup_J ∫_{J∩𝔪'} F` over arcs `J` of length `1/(qL₀)`;
`|f̂(β)|² ≤ 2 W^{-1} ∑_{c mod W} |S'_ℓ((c-β)/W)|²`-type bound (expanding `1_{m ≡ b_k (W)}`) plus
`2|1̂(β)|²`, with the dyadic blocks, the `O(W)` boundary terms and the prime powers
(`∫|S - S'_ℓ|² ≪ X^{1/2} L²`); the substitution `γ = (c-β)/W` maps `J` to an arc of length
`1/(WqL₀)`, covered by `⌈V/(WqL₀)⌉ + 1` arcs of length `1/V` with `Ok X_ℓ V` (here
`V/(qL₀) ≤ (log X)^c H^k / L₀ ≤ 2(log X)^c W^{(2D_*+k)/κ + k}` when `L₀ ≥ 1`; if `L₀ = 0` the
kernel vanishes); `β ∈ 𝔪'(b_arc, D_arc) ⇒ (c-β)/W ∈ 𝔪_{b,D}(X_ℓ)` for `b_arc ≥ b + 1`,
`D_arc ≥ D + 1` and `W ≤ log X`; `∫_{𝔪'} |1̂|² ≪ X'/(log X)^{D_arc}`; `A` in `AllCenterOn` taken
large in terms of the target `A`, `c`, `B`, `κ`, `K.Dstar`, `k`. No Input beyond the hypothesis
`AllCenterOn Ok`. -/
def MinorArcAnalysis : Prop :=
  ∀ Ok : ℝ → ℝ → Prop, AllCenterOn Ok →
    ∀ (K : KappaData) (κ : ℝ), K.Admissible κ → ∀ d k : ℕ, 2 ≤ d → 1 ≤ k → k ≤ d →
      ∀ (Rg : ℝ → ℕ → Prop) (w : ℝ → ℕ), Tendsto w atTop atTop →
        (∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) →
        ScaleFit Ok d k Rg → MinorArcBoundG K κ d k Rg w

/-! ## Scale fits (elementary) -/

/-- **Scale fit at level `θ`**: if `θ + δ ≤ min(1, ρ)` and `X^ρ ≤ B H^k` on the range, the scale
`V = X_ℓ^{θ+δ}` fits: `X_ℓ^{θ+δ} ≤ X_ℓ` and `X_ℓ^{θ+δ} ≤ 2^d X^ρ ≤ 2^d B H^k ≤ log X · H^k`. -/
theorem scaleFit_level (θ δ ρ B : ℝ) (hθδ1 : θ + δ ≤ 1) (hρ : θ + δ ≤ ρ) (hB : 0 < B)
    (d k : ℕ) (Rg : ℝ → ℕ → Prop)
    (hRg : ∀ᶠ X : ℝ in atTop, ∀ H : ℕ, Rg X H → X ^ ρ ≤ B * (H : ℝ) ^ k) :
    ScaleFit (LevelOk θ δ) d k Rg := by
  refine ⟨1, ?_⟩
  filter_upwards [hRg, eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop ((2 : ℝ) ^ d * B)] with X hX hX1 hlog
  intro H hH ℓ hℓ
  have hℓd : ℓ ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hℓ)
  have h2ℓ : (1 : ℝ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num)
  have h2ℓd : (2 : ℝ) ^ ℓ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hℓd
  have hY1 : (1 : ℝ) ≤ 2 ^ ℓ * X := one_le_mul_of_one_le_of_one_le h2ℓ hX1
  refine ⟨(2 ^ ℓ * X) ^ (θ + δ), Real.rpow_pos_of_pos (by linarith) _, ⟨le_rfl, ?_⟩, ?_⟩
  · calc (2 ^ ℓ * X) ^ (θ + δ) ≤ (2 ^ ℓ * X) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hY1 hθδ1
      _ = 2 ^ ℓ * X := Real.rpow_one _
  · have hsplit : (2 ^ ℓ * X) ^ (θ + δ) = ((2 : ℝ) ^ ℓ) ^ (θ + δ) * X ^ (θ + δ) :=
      Real.mul_rpow (by positivity) (by linarith)
    have ha : ((2 : ℝ) ^ ℓ) ^ (θ + δ) ≤ 2 ^ d := by
      refine (Real.rpow_le_rpow_of_exponent_le h2ℓ hθδ1).trans ?_
      rw [Real.rpow_one]
      exact h2ℓd
    have hb : X ^ (θ + δ) ≤ B * (H : ℝ) ^ k :=
      (Real.rpow_le_rpow_of_exponent_le hX1 hρ).trans (hX H hH)
    have hHk : (0 : ℝ) ≤ (H : ℝ) ^ k := by positivity
    have hXp : 0 ≤ X ^ (θ + δ) := Real.rpow_nonneg (by linarith) _
    rw [hsplit, Real.rpow_one]
    calc ((2 : ℝ) ^ ℓ) ^ (θ + δ) * X ^ (θ + δ) ≤ 2 ^ d * (B * (H : ℝ) ^ k) :=
          mul_le_mul ha hb hXp (by positivity)
      _ = (2 ^ d * B) * (H : ℝ) ^ k := by ring
      _ ≤ Real.log X * (H : ℝ) ^ k := mul_le_mul_of_nonneg_right hlog hHk

/-- On the uniform range, `X^{ηk} ≤ H^k`. -/
theorem uniRg_pow (d k : ℕ) (η : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ H : ℕ, UniRg d η X H → X ^ (η * k) ≤ 1 * (H : ℝ) ^ k := by
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX0 H hH
  rw [one_mul, Real.rpow_mul hX0, Real.rpow_natCast]
  exact pow_le_pow_left₀ (Real.rpow_nonneg hX0 _) hH.1 k

/-- At the natural scale, `X^{1/d} ≤ 2H` (`y ≤ 2⌊y⌋` for `y = X^{1/d} ≥ 1`). -/
theorem natRg_le_two (d : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ H : ℕ, NatRg d X H → X ^ (1 / (d : ℝ)) ≤ 2 * (H : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX1 H hH
  have hH' : H = ⌊X ^ (1 / (d : ℝ))⌋₊ := hH
  have hy1 : (1 : ℝ) ≤ X ^ (1 / (d : ℝ)) := Real.one_le_rpow hX1 (by positivity)
  have hfl1 : 1 ≤ ⌊X ^ (1 / (d : ℝ))⌋₊ := Nat.le_floor (by exact_mod_cast hy1)
  have hlt := Nat.lt_floor_add_one (X ^ (1 / (d : ℝ)))
  rw [hH']
  have : (1 : ℝ) ≤ (⌊X ^ (1 / (d : ℝ))⌋₊ : ℝ) := by exact_mod_cast hfl1
  linarith

/-- At the natural scale, `X^{k/d} ≤ 2^k H^k`. -/
theorem natRg_pow (d k : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ H : ℕ, NatRg d X H → X ^ (1 / (d : ℝ) * k) ≤ 2 ^ k * (H : ℝ) ^ k := by
  filter_upwards [natRg_le_two d, eventually_ge_atTop (0 : ℝ)] with X hX hX0 H hH
  rw [Real.rpow_mul hX0, Real.rpow_natCast, ← mul_pow]
  exact pow_le_pow_left₀ (Real.rpow_nonneg hX0 _) (hX H hH) k

/-- **Scale fit, natural scale, steps `k ≥ 2`, level `θ < 2/d`**: with `δ = (2/d - θ)/2`,
`θ + δ < 2/d ≤ k/d`. -/
theorem scaleFit_nat_high (θ : ℝ) (hθ : θ < 1 / 3) (d : ℕ) (hd : 2 ≤ d)
    (h2d : θ < 2 / (d : ℝ)) (k : ℕ) (hk : 2 ≤ k) :
    ScaleFit (LevelOk θ ((2 / (d : ℝ) - θ) / 2)) d k (NatRg d) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h2d1 : 2 / (d : ℝ) ≤ 1 := (div_le_one hd0).2 (by exact_mod_cast hd)
  have hkd : 2 / (d : ℝ) ≤ 1 / (d : ℝ) * k := by
    rw [div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right hk2 hd0.le
  exact scaleFit_level θ ((2 / (d : ℝ) - θ) / 2) (1 / (d : ℝ) * k) (2 ^ k)
    (by linarith) (by linarith) (by positivity) d k (NatRg d) (natRg_pow d k)

/-- **Scale fit, natural scale, step `k = 1`, single scale `V(X) = ⌊X^{1/d}⌋`**: the block
`X_ℓ` has the scale `V(X_ℓ) = ⌊(2^ℓ X)^{1/d}⌋ ≤ 2^{ℓ/d} X^{1/d} ≤ 2 X^{1/d} ≤ 4H ≤ log X · H`. -/
theorem scaleFit_nat_one (d : ℕ) (hd : 2 ≤ d) :
    ScaleFit (AtOk (fun X => (⌊X ^ (1 / (d : ℝ))⌋₊ : ℝ))) d 1 (NatRg d) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨1, ?_⟩
  filter_upwards [natRg_le_two d, eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (4 : ℝ)] with X hX hX1 hlog
  intro H hH ℓ hℓ
  have hℓd : ℓ ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hℓ)
  have hX0 : (0 : ℝ) ≤ X := by linarith
  have hY1 : (1 : ℝ) ≤ 2 ^ ℓ * X := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hX1
  have hV1 : 1 ≤ ⌊(2 ^ ℓ * X) ^ (1 / (d : ℝ))⌋₊ :=
    Nat.le_floor (by exact_mod_cast Real.one_le_rpow hY1 (by positivity))
  refine ⟨((⌊(2 ^ ℓ * X) ^ (1 / (d : ℝ))⌋₊ : ℕ) : ℝ),
    lt_of_lt_of_le one_pos (by exact_mod_cast hV1), rfl, ?_⟩
  -- `X^{1/d} ≤ 2H`
  have hXH : X ^ (1 / (d : ℝ)) ≤ 2 * (H : ℝ) := hX H hH
  -- `(2^ℓ)^{1/d} ≤ 2`
  have h2l : ((2 : ℝ) ^ ℓ) ^ (1 / (d : ℝ)) ≤ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    calc (2 : ℝ) ^ ((ℓ : ℝ) * (1 / (d : ℝ))) ≤ 2 ^ (1 : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          rw [mul_one_div, div_le_one hd0]
          exact_mod_cast hℓd
      _ = 2 := Real.rpow_one 2
  have hfl : ((⌊(2 ^ ℓ * X) ^ (1 / (d : ℝ))⌋₊ : ℕ) : ℝ) ≤ (2 ^ ℓ * X) ^ (1 / (d : ℝ)) :=
    Nat.floor_le (Real.rpow_nonneg (by positivity) _)
  have hsplit : (2 ^ ℓ * X) ^ (1 / (d : ℝ)) = ((2 : ℝ) ^ ℓ) ^ (1 / (d : ℝ)) * X ^ (1 / (d : ℝ)) :=
    Real.mul_rpow (by positivity) hX0
  have hXd0 : 0 ≤ X ^ (1 / (d : ℝ)) := Real.rpow_nonneg hX0 _
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  rw [Real.rpow_one, pow_one]
  calc ((⌊(2 ^ ℓ * X) ^ (1 / (d : ℝ))⌋₊ : ℕ) : ℝ) ≤ (2 ^ ℓ * X) ^ (1 / (d : ℝ)) := hfl
    _ = ((2 : ℝ) ^ ℓ) ^ (1 / (d : ℝ)) * X ^ (1 / (d : ℝ)) := hsplit
    _ ≤ 2 * (2 * (H : ℝ)) := mul_le_mul h2l hXH hXd0 (by norm_num)
    _ = 4 * (H : ℝ) := by ring
    _ ≤ Real.log X * (H : ℝ) := mul_le_mul_of_nonneg_right hlog hH0

/-! ## The minor-arc child from the analysis -/

/-- **E's uniform `R13.MinorArcBound` from the per-scale analysis** (the scale-by-scale reading of
`lem:parseval-sharp`: only `kη > θ` is used; here `η > θ` and `k ≥ 1`). -/
theorem minorArcBound_of_level (hA : MinorArcAnalysis) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 3)
    (hL : H4P.SpecHL.AllCenterL2 θ) (K : KappaData) (κ : ℝ) (hκ : K.Admissible κ) (d k : ℕ)
    (hd : 2 ≤ d) (hk : 1 ≤ k) (hkd : k ≤ d) (η : ℝ) (hθη : θ < η) (hη : η ≤ 1 / (d : ℝ))
    (w : ℝ → ℕ) (hw : Tendsto w atTop atTop)
    (hW : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) :
    H4P.HL.E.R13.MinorArcBound K κ d k η w := by
  have hδ : 0 < (η - θ) / 2 := by linarith
  have hη0 : 0 < η := lt_of_le_of_lt hθ0 hθη
  have hη2 : η ≤ 1 / 2 :=
    hη.trans (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd))
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hηk : η ≤ η * k := le_mul_of_one_le_right hη0.le hk1
  have hfit := scaleFit_level θ ((η - θ) / 2) (η * k) 1 (by linarith) (by linarith) one_pos
    d k (UniRg d η) (uniRg_pow d k η)
  exact minorArcBound_of_G K κ
    (hA _ (allCenterOn_of_level hL hδ) K κ hκ d k hd hk hkd (UniRg d η) w hw hW hfit)

/-- **The minor-arc child at the natural scale, every step** (the content of l.353 and
`rem:uncond-obstruction` for the minor arcs): steps `k ≥ 2` from level `θ < 2/d`, step `k = 1`
from the single-scale bound at `V = ⌊X^{1/d}⌋`. -/
theorem minorArcBoundG_nat (hA : MinorArcAnalysis) (θ : ℝ) (hθ : θ < 1 / 3)
    (hL : H4P.SpecHL.AllCenterL2 θ) (d : ℕ) (hd : 2 ≤ d) (h2d : θ < 2 / (d : ℝ))
    (hAt : H4P.HL.C2.AllCenterL2At (fun X => (⌊X ^ (1 / (d : ℝ))⌋₊ : ℝ)))
    (K : KappaData) (κ : ℝ) (hκ : K.Admissible κ) (k : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d)
    (w : ℝ → ℕ) (hw : Tendsto w atTop atTop)
    (hW : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) :
    MinorArcBoundG K κ d k (NatRg d) w := by
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · have hk1 : k = 1 := by omega
    subst hk1
    exact hA _ (allCenterOn_of_at hAt) K κ hκ d 1 hd le_rfl hkd (NatRg d) w hw hW
      (scaleFit_nat_one d hd)
  · have hδ : 0 < (2 / (d : ℝ) - θ) / 2 := by linarith
    exact hA _ (allCenterOn_of_level hL hδ) K κ hκ d k hd hk hkd (NatRg d) w hw hW
      (scaleFit_nat_high θ hθ d hd h2d k hk2)

/-! ## The uniform children without `θ` -/

/-- **The uniform open children of R15 other than the minor arcs, with no `θ` (OPEN).** For every
`d ≥ 2`, `η ∈ (0, 1/d]` and Peluse data `(e, B_b)` there are `KappaData` with `C_Pel ≥ e`,
`B_Pel ≥ B_b`, an admissible `κ` and `w(X) → ∞` with `W(X) ≤ log X`, such that every step
`k ∈ [1, d]` has, uniformly in `X^η ≤ H ≤ X^{1/d}`: `SecondMoment` (Selberg's upper sieve slot,
l.534), `TransferT1` (R9 with R8, l.538–543) and `MajorArcBound` (R13.6, l.287–292, from
Siegel–Walfisz). This is D's `R13.R15ChildrenP` / E's `R13.R15ChildrenArcs` with the minor arcs
removed (they are `MinorArcAnalysis`) and with the hypothesis `AllCenterL2 θ`, `η > θ` removed:
none of these three children uses `eq:all-center-L2`. `r15ChildrenU_of_arcs` shows it is implied
by `R15ChildrenArcs` together with `AllCenterL2 0`. -/
def R15ChildrenU : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ η : ℝ, 0 < η → η ≤ 1 / (d : ℝ) → ∀ e : ℝ, ∀ Bb : ℕ,
    ∃ K : KappaData, e ≤ K.Cpel ∧ (Bb : ℝ) ≤ K.Bpel ∧ ∃ κ : ℝ, K.Admissible κ ∧
      ∃ w : ℝ → ℕ, Tendsto w atTop atTop ∧
        (∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) ∧
        ∀ k ∈ Icc 1 d, H4P.HL.D.R15.SecondMoment d k η w ∧
          H4P.HL.D.R15.TransferT1 K κ d k η w ∧ H4P.HL.E.R13.MajorArcBound K κ d k η w

/-- **The main headline's open children from `R15ChildrenU` and the per-scale analysis.** -/
theorem r15ChildrenArcs_of_U (hA : MinorArcAnalysis) (h : R15ChildrenU) :
    H4P.HL.E.R13.R15ChildrenArcs := by
  intro θ hθ0 hθ hL d hd η hθη hη e Bb
  obtain ⟨K, hKC, hKB, κ, hκ, w, hw, hW, hk⟩ := h d hd η (lt_of_le_of_lt hθ0 hθη) hη e Bb
  refine ⟨K, hKC, hKB, κ, hκ, w, hw, hW, fun k hk' => ?_⟩
  obtain ⟨h1, h2, h4⟩ := hk k hk'
  have hk'' := mem_Icc.1 hk'
  exact ⟨h1, h2, minorArcBound_of_level hA θ hθ0 hθ hL K κ hκ d k hd hk''.1 hk''.2 η hθη hη
    w hw hW, h4⟩

/-- Conversely, `R15ChildrenU` asks nothing beyond the GRH case of the main headline's children. -/
theorem r15ChildrenU_of_arcs (h : H4P.HL.E.R13.R15ChildrenArcs)
    (h0 : H4P.SpecHL.AllCenterL2 0) : R15ChildrenU := by
  intro d hd η hη0 hη e Bb
  obtain ⟨K, hKC, hKB, κ, hκ, w, hw, hW, hk⟩ :=
    h 0 le_rfl (by norm_num) h0 d hd η hη0 hη e Bb
  exact ⟨K, hKC, hKB, κ, hκ, w, hw, hW,
    fun k hk' => ⟨(hk k hk').1, (hk k hk').2.1, (hk k hk').2.2.2⟩⟩

/-- **The main headline** from the PUBLISHED inputs (Selberg upper sieve, Siegel–Walfisz, Peluse
[Pel20, Thm 3.3]), the GRH cases of `lem:grh-L2` and the open children `R15ChildrenU`,
`MinorArcAnalysis` (D's `headline_of_childrenP` ∘ E's `r15ChildrenP_of_arcs`). -/
theorem headline_of_U (hsieve : ∀ d : ℕ, 2 ≤ d → C3.Inputs.SelbergUpperSieve d)
    (hSW : H4P.HL.D.Inputs.SiegelWalfisz) (hP : H4P.HL.D.Inputs.PeluseThm33)
    (hA : MinorArcAnalysis) (h : R15ChildrenU)
    (h1 : H4P.SpecHL.Inputs.DirichletGRH → H4P.HL.C3.Case1)
    (h2 : H4P.SpecHL.Inputs.DirichletGRH → H4P.HL.C3.Case2) :
    H4P.HL.C2.Stmt.MainGRH ∧ H4P.HL.C2.Stmt.MainGRH_natural ∧ H4P.HL.C2.Stmt.MainGRH_ae ∧
      H4P.HL.C2.Stmt.SmallDegree ∧ H4P.HL.C2.Stmt.SmallDegree_natural :=
  H4P.HL.D.R13.headline_of_childrenP hsieve hSW hP
    (H4P.HL.E.R13.r15ChildrenP_of_arcs (r15ChildrenArcs_of_U hA h)) h1 h2

/-! ## H0d from the same children -/

/-- **H0d.5: `R15ChildrenScale` from `R15ChildrenU` and `MinorArcAnalysis`.** `K, κ, w` are those
of `R15ChildrenU` at `η = 1/(2d)`; the natural scale lies in `[X^{1/(2d)}, X^{1/d}]` for large
`X` (`natural_scale_admissible_half`), which gives `SecondMomentG`, `TransferT1G` and the major
arcs; the minor arcs are `minorArcBoundG_nat`; R13.7 over the range is `pairCorrMSG_of_arcsG`. -/
theorem r15ChildrenScale_of_U (hA : MinorArcAnalysis) (h : R15ChildrenU) : R15ChildrenScale := by
  intro θ _hθ0 hθ hL d hd h2d hAt e Bb
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hη : (0 : ℝ) < 1 / (2 * (d : ℝ)) := by positivity
  have hη1 : 1 / (2 * (d : ℝ)) ≤ 1 / (d : ℝ) :=
    one_div_le_one_div_of_le hd0 (by linarith)
  obtain ⟨K, hKC, hKB, κ, hκ, w, hw, hW, hk⟩ := h d hd _ hη hη1 e Bb
  have hadm : AdmissibleScale d (1 / (2 * (d : ℝ))) (fun X => ⌊X ^ (1 / (d : ℝ))⌋₊) :=
    DigitSums.H4P.HL.C.natural_scale_admissible_half d (by omega)
  have hRg := natRg_in_range d hadm
  refine ⟨K, hKC, hKB, κ, hκ, w, hw, hW, fun k hk' => ?_⟩
  obtain ⟨h1, h2, h4⟩ := hk k hk'
  have hk'' := mem_Icc.1 hk'
  refine ⟨secondMomentG_of hRg h1, transferT1G_of hRg K κ h2, ?_⟩
  exact pairCorrMSG_of_arcsG K κ d k (NatRg d) w hW
    (minorArcBoundG_nat hA θ hθ hL d hd h2d hAt K κ hκ k hk''.1 hk''.2 w hw hW)
    (majorArcBoundG_of hRg K κ h4)

/-- **H0d: `thm:main-grh` item (2), second sentence (`Stmt.MidDegree`, frozen)**, from the same
PUBLISHED inputs as the main headline (Selberg upper sieve, Siegel–Walfisz, Peluse) and the same
open children `R15ChildrenU`, `MinorArcAnalysis`; no GRH input (MRT is a hypothesis of the
frozen statement, used through `C2.L2.allCenterL2_of_MRT` inside `midDegree_of_childrenScale`). -/
theorem midDegree_of_U (hsieve : ∀ d : ℕ, 2 ≤ d → C3.Inputs.SelbergUpperSieve d)
    (hSW : H4P.HL.D.Inputs.SiegelWalfisz) (hP : H4P.HL.D.Inputs.PeluseThm33)
    (hA : MinorArcAnalysis) (h : R15ChildrenU) : H4P.HL.C2.Stmt.MidDegree :=
  midDegree_of_childrenScale hsieve hSW hP (r15ChildrenScale_of_U hA h)

end H4P.HL.E.H0d5
