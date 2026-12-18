import DigitSums.H4P.HL.E.R13_ParsevalSharp

/-!
# R13.5 (Duet E, seat `R13_Minor`): the minor arcs of `lem:parseval-sharp` — the pieces

Paper: `notes/duet/out/D/h4-v7.2/H4-final-v7.3.tex` (v7.3), proof of `lem:parseval-sharp`,
minor-arc bullet, l.280–283.

Status: **DRAFT** (written, not compiled: `/home/claude/gate/READY` was absent).

This file holds
* the three open, elementary (input-free) children of R13.5, as named `Prop`s:
  `KernelCover` (R13.5a), `TileTransfer` (R13.5b+c), `OneHatTail` (R13.5f);
* the pieces of R13.5 that are proved here (DRAFT): elementary facts on `distZ`, the monotonicity
  of the arcs in `b, D` (`majP_mono`, `minor_enlarge`, used to "enlarge `D`" as at l.282), and the
  arc transport **R13.5d** (`transport`, l.280–281: a `(b, D)`-approximation of `γ` at scale
  `Y ∈ [X, 2^d X]` gives a `(b+1, D+1)`-approximation of `c - Wγ` at scale `X' = X/W`).

The assembly (R13.5e and the arithmetic) is in `R13_Minor.lean`.
-/

open Finset MeasureTheory Filter

namespace H4P.HL.E.R13.Minor

open H4P.SpecHL H4P.HL H4P.HL.E.R13

/-! ### Objects -/

/-- `Ê_{a,b}(β) = ∑_{a ≤ n ≤ b} e(-nβ)` (the transform of the indicator of an integer interval;
the paper's `\widehat{1_{(X', C_d X']}}`). -/
noncomputable def Ehat (a b : ℤ) (β : ℝ) : ℂ := ∑ n ∈ Icc a b, e (-((n : ℝ) * β))

/-- `⌊X'⌋ + 1`, the first integer of `(X', 2^{d+1} X']`. -/
noncomputable def aX (w : ℕ) (X : ℝ) : ℤ := ((⌊D.R15.Xp w X⌋₊ + 1 : ℕ) : ℤ)

/-- `⌊2^{d+1} X'⌋`, the last integer of `(X', 2^{d+1} X']`. -/
noncomputable def bX (d w : ℕ) (X : ℝ) : ℤ := ((⌊2 ^ (d + 1) * D.R15.Xp w X⌋₊ : ℕ) : ℤ)

/-! ### The open children (elementary; no published input is needed for any of them) -/

/-- **R13.5a (open; l.274 and l.281 "covering each `I_a` by arcs …")**: the kernel covering bound.
For `q, L ≥ 1`, `1 ≤ V ≤ qL`, and every measurable, bounded `G ≥ 0` whose integral over every
interval of length `1/V` is at most `M`,
`∫₀¹ G(x) K_{q,L}(x - γ) dx ≤ C₀ q M` for every `γ`, with an absolute `C₀`.

Proof sketch (`C₀ = 8` works): `|∑_{t≤L} e(tqξ)| ≤ min(L, 1/(2‖qξ‖))`, so
`K_{q,L}(ξ) ≤ min(1, (4L²‖qξ‖²)^{-1})`. Cut `[0, 1]` into the `⌈V⌉` tiles `[j/V, (j+1)/V]`; on each,
`∫ G K(·-γ) ≤ M · sup_tile K(·-γ)`. If `V ≤ q` the sum of the sups is `≤ ⌈V⌉ ≤ 2q`. If `V ≥ q`,
assign each tile to the nearest of the `q + 1` points `γ + a/q`; at most `3` tiles per point have
`sup ≤ 1`, and the tile at distance `≥ m/V` has `sup ≤ V²/(4q²L²m²) ≤ 1/(4m²)` (`V ≤ qL`), two per
`m ≥ 1`; total `≤ (q+1)(3 + π²/12) ≤ 8q`. -/
def KernelCover : Prop :=
  ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ q L : ℕ, 1 ≤ q → 1 ≤ L → ∀ V : ℝ, 1 ≤ V → V ≤ (q : ℝ) * L →
    ∀ G : ℝ → ℝ, Measurable G → (∀ x, 0 ≤ G x) → ∀ CG : ℝ, (∀ x, G x ≤ CG) →
      ∀ M : ℝ, (∀ t : ℝ, ∫ x in Set.Icc t (t + 1 / V), G x ≤ M) →
        ∀ γ : ℝ, ∫ x in (0 : ℝ)..1, G x * Kq q L (x - γ) ≤ C₀ * q * M

/-- **R13.5b + R13.5c (open; l.280–281)**: the `W`-trick and the dyadic tiling, integrated over
one arc. Eventually in `X`, for every `w` with `W = W(w) ≤ log X`, every residue pair `b < W`,
`r ≤ W`, every `V ≥ 1`, every measurable set `Mc` that the map `γ ↦ c - Wγ` (`c ∈ ℤ`) pulls back
into the minor arcs `𝔪_{b₀,D₀}(2^ℓ X)` (`ℓ ≤ d`), and every `M` bounding the `L²`-mass of
`S(2^ℓ X, ·)` on `𝔪_{b₀,D₀}(2^ℓ X)` over all arcs of length `1/(WV)`:
`∫_{[t, t+1/V]} 1_{Mc} |f̂|² ≤ 2(d+2)(d+1) W M + W X^{3/4} + 2 ∫_{[t,t+1/V]} 1_{Mc} |Ê|²`.

Proof sketch. On `S = [1, ⌊2^{d+1}X'⌋]`, `f(n) = (φ(W)/W) Λ'(Wn + b_k) 1_{n > X'} - 1_{n > X'}`, so
`f̂ = (φ(W)/W) G - Ê` with `G(β) = ∑_{X' < n ≤ 2^{d+1}X'} Λ'(Wn+b_k) e(-nβ)`. With `m = Wn + b_k`
and `1_{m ≡ b_k (W)} = W⁻¹ ∑_{c<W} e(c(m-b_k)/W)`:
`G(β) = W⁻¹ ∑_{c<W} ε_c T((c-β)/W)`, `|ε_c| = 1`, `T(γ) = ∑_{X+b_k < m ≤ 2^{d+1}X+b_k} Λ'(m) e(mγ)`;
Cauchy–Schwarz gives `|f̂|² ≤ 2 W⁻¹ ∑_c |T((c-β)/W)|² + 2|Ê|²`. Next
`T = ∑_{ℓ=0}^{d} S(2^ℓ X, ·) + R` (the windows `(⌊2^ℓX⌋, ⌊2^{ℓ+1}X⌋]` tile `(⌊X⌋, ⌊2^{d+1}X⌋]`
exactly), where `R` has coefficients supported on the `≤ 2(b_k+1)` boundary integers and on the
prime powers `p^j`, `j ≥ 2`, each `≤ log(2^{d+2}X)`; so `|T|² ≤ (d+2)(∑_ℓ |S_ℓ|² + |R|²)` and, by
Parseval, `∫_{period} |R|² ≪ (b_k + √X log X) (log X)² ≤ X^{3/4}/(2(d+2))` for large `X`
(`b_k ≤ W + W^k ≤ 2 (log X)^k`). Finally substitute `γ = (c-β)/W` (`dβ = W dγ`): the arc
`[t, t+1/V]` becomes an arc of length `1/(WV)`, and `β ∈ Mc ⇒ γ ∈ 𝔪_{b₀,D₀}(2^ℓX)`. -/
def TileTransfer (d k : ℕ) : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ w b r : ℕ, (primorial w : ℝ) ≤ Real.log X → b < primorial w →
    r ≤ primorial w → ∀ b₀ D₀ V M : ℝ, 1 ≤ V → ∀ Mc : Set ℝ, MeasurableSet Mc →
    (∀ ℓ ≤ d, ∀ c : ℤ, ∀ γ : ℝ, (c : ℝ) - (primorial w : ℝ) * γ ∈ Mc →
        γ ∈ minorArcs (2 ^ ℓ * X) b₀ D₀) →
    (∀ ℓ ≤ d, ∀ t : ℝ, ∫ γ in Set.Icc t (t + 1 / ((primorial w : ℝ) * V)) ∩
        minorArcs (2 ^ ℓ * X) b₀ D₀, ‖S (2 ^ ℓ * X) γ‖ ^ 2 ≤ M) →
    ∀ t : ℝ, ∫ β in Set.Icc t (t + 1 / V),
        Mc.indicator (Fsq (D.R13.Sf d w X) (D.R15.fZ d k w b r X)) β ≤
      2 * ((d : ℝ) + 2) * ((d : ℝ) + 1) * (primorial w : ℝ) * M +
        (primorial w : ℝ) * X ^ (3 / 4 : ℝ) +
        2 * ∫ β in Set.Icc t (t + 1 / V),
          Mc.indicator (fun β => ‖Ehat (aX w X) (bX d w X) β‖ ^ 2) β

/-- **R13.5f (open; l.282 "`∫_{𝔪'} |1̂|² ≪ ∫_{‖β‖ > L^{2D}/X'} ‖β‖^{-2}`")**: for an integer
interval `[a, b]`, `ρ > 0`, `V ≥ 1` and measurable `Mc ⊆ {‖β‖ > ρ}`,
`∫_{[t, t+1/V]} 1_{Mc} |Ê_{a,b}|² ≤ 1/ρ`.

Proof sketch: `|Ê_{a,b}(β)| ≤ 1/|sin πβ| ≤ 1/(2‖β‖)` (geometric sum), and an interval of length
`≤ 1` meets each point of `ℝ/ℤ` at most once (a.e.), so the integral is
`≤ 2 ∫_ρ^{1/2} dx/(4x²) ≤ 1/(2ρ)`. -/
def OneHatTail : Prop :=
  ∀ a b : ℤ, ∀ ρ V : ℝ, 0 < ρ → 1 ≤ V → ∀ Mc : Set ℝ, MeasurableSet Mc →
    Mc ⊆ {β | ρ < distZ β} → ∀ t : ℝ,
      ∫ β in Set.Icc t (t + 1 / V), Mc.indicator (fun β => ‖Ehat a b β‖ ^ 2) β ≤ 1 / ρ

/-! ### `distZ` -/

theorem distZ_neg_le (t : ℝ) : distZ (-t) ≤ distZ t := by
  unfold distZ
  calc |-t - (round (-t) : ℝ)| ≤ |-t - ((-round t : ℤ) : ℝ)| := round_le (-t) (-round t)
    _ = |t - (round t : ℝ)| := by
      rw [Int.cast_neg, show -t - -((round t : ℤ) : ℝ) = -(t - (round t : ℝ)) by ring, abs_neg]

theorem distZ_natMul_le (n : ℕ) (t : ℝ) : distZ ((n : ℝ) * t) ≤ (n : ℝ) * distZ t := by
  unfold distZ
  calc |(n : ℝ) * t - (round ((n : ℝ) * t) : ℝ)|
      ≤ |(n : ℝ) * t - (((n : ℤ) * round t : ℤ) : ℝ)| := round_le _ _
    _ = (n : ℝ) * |t - (round t : ℝ)| := by
      rw [Int.cast_mul, Int.cast_natCast, ← mul_sub, abs_mul, Nat.abs_cast]

/-! ### Monotonicity of the arcs (used to enlarge `D`, l.282) -/

/-- `majorArcs X b D` is `majP X X b D` (the same set-builder). -/
theorem majorArcs_eq_majP (X b D : ℝ) : majorArcs X b D = majP X X b D := rfl

theorem majP_mono {X X' b b' D D' : ℝ} (hL : 1 ≤ Real.log X) (hX' : 0 ≤ X') (hb : b ≤ b')
    (hD : D ≤ D') : majP X X' b D ⊆ majP X X' b' D' := by
  intro α hα
  simp only [majP, Set.mem_setOf_eq] at hα ⊢
  obtain ⟨q, hq1, hqb, a, hg, hd⟩ := hα
  exact ⟨q, hq1, hqb.trans (Real.rpow_le_rpow_of_exponent_le hL hb), a, hg,
    hd.trans (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL hD) hX')⟩

theorem minorArcs_anti {X b b' D D' : ℝ} (hX : 0 ≤ X) (hL : 1 ≤ Real.log X) (hb : b ≤ b')
    (hD : D ≤ D') : minorArcs X b' D' ⊆ minorArcs X b D := by
  unfold minorArcs
  exact Set.compl_subset_compl.2 (majP_mono hL hX hb hD)

theorem continuous_normSq_S (X : ℝ) : Continuous fun α => ‖S X α‖ ^ 2 := by
  show Continuous fun α => ‖∑ n ∈ win X, (vM n : ℂ) * e ((n : ℝ) * α)‖ ^ 2
  exact ((continuous_finsetSum _ fun n _ =>
    continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))).norm).pow 2

/-- Enlarging `(b, D)` shrinks the minor arcs, so the bound `eq:all-center-L2` persists
("enlarging `D_arc` … without loss of generality", l.282). -/
theorem minor_enlarge {X b D b' D' : ℝ} (hX : 0 ≤ X) (hL : 1 ≤ Real.log X) (hb : b ≤ b')
    (hD : D ≤ D') (t V : ℝ) :
    ∫ α in Set.Icc t (t + 1 / V) ∩ minorArcs X b' D', ‖S X α‖ ^ 2 ≤
      ∫ α in Set.Icc t (t + 1 / V) ∩ minorArcs X b D, ‖S X α‖ ^ 2 := by
  have hsub : minorArcs X b' D' ⊆ minorArcs X b D := minorArcs_anti hX hL hb hD
  refine setIntegral_mono_set ?_ ?_ ?_
  · exact ((continuous_normSq_S X).integrableOn_Icc).mono_set Set.inter_subset_left
  · exact ae_of_all _ fun α => (sq_nonneg ‖S X α‖ : (0 : ℝ) ≤ ‖S X α‖ ^ 2)
  · exact Filter.Eventually.of_forall fun x hx => Set.inter_subset_inter_right _ hsub hx

/-! ### R13.5d: arc transport -/

/-- `(2L)^s ≤ L^{s+1}` once `2^s ≤ L`. -/
theorem two_mul_rpow_le {L s : ℝ} (hL : 0 < L) (hs : 0 ≤ s) (h : (2 : ℝ) ^ s ≤ L) :
    (2 * L) ^ s ≤ L ^ (s + 1) := by
  rw [Real.mul_rpow (by norm_num) hL.le, Real.rpow_add_one hL.ne']
  calc (2 : ℝ) ^ s * L ^ s ≤ L * L ^ s :=
        mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hL.le s)
    _ = L ^ s * L := mul_comm _ _

/-- **R13.5d (l.280–281: "multiplying a `b,D`-approximation by `W` yields a `2b,2D`-approximation
at `X' = X/W`")**. If `γ ∈ 𝔐_{b,D}(Y)` with `X ≤ Y`, `log Y ≤ 2 log X` (true for `Y ≤ 2^d X` and
large `X`), `2^b, 2^D ≤ log X`, then for every integer `c`, `c - Wγ ∈ 𝔐'_{b+1, D+1}` (the major
arcs of radius `(log X)^{D+1}/X'` and level `(log X)^{b+1}` at `X' = X/W`). (Since `b + 1 ≤ 2b`
and `D + 1 ≤ 2D` when `b, D ≥ 1`, this is the paper's statement.) No condition on `W` is needed. -/
theorem transport {X Y b D : ℝ} (W : ℕ) (hW : 1 ≤ W) (c : ℤ) (γ : ℝ) (hX0 : 0 < X)
    (hXY : X ≤ Y) (hL1 : 1 ≤ Real.log X) (hLY0 : 0 ≤ Real.log Y)
    (hLY : Real.log Y ≤ 2 * Real.log X) (hb0 : 0 ≤ b) (hD0 : 0 ≤ D)
    (h2b : (2 : ℝ) ^ b ≤ Real.log X) (h2D : (2 : ℝ) ^ D ≤ Real.log X)
    (hγ : γ ∈ majorArcs Y b D) :
    (c : ℝ) - (W : ℝ) * γ ∈ majP X (X / W) (b + 1) (D + 1) := by
  simp only [majorArcs, Set.mem_setOf_eq] at hγ
  obtain ⟨q, hq1, hqb, a, -, hd⟩ := hγ
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hqne : (q : ℝ) ≠ 0 := hq0.ne'
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW
  have hLX0 : 0 < Real.log X := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le hX0 hXY
  -- the fraction `(cq - Wa)/q` in lowest terms
  obtain ⟨num, hnum⟩ : ∃ num : ℤ, num = c * q - W * a := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℚ, r = Rat.divInt num q := ⟨_, rfl⟩
  have hrq : r = (num : ℚ) / ((q : ℤ) : ℚ) := by rw [hr, Rat.intCast_div_eq_divInt]
  have hrR : (r.num : ℝ) / (r.den : ℝ) = (num : ℝ) / (q : ℝ) := by
    have h1 := congrArg (fun x : ℚ => (x : ℝ)) r.num_div_den
    have h2 := congrArg (fun x : ℚ => (x : ℝ)) hrq
    simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] at h1 h2
    rw [h1, h2]
    norm_cast
  have hden : (r.den : ℤ) ∣ (q : ℤ) := by rw [hr]; exact Rat.den_dvd num q
  have hden' : r.den ≤ q := by
    have := Int.le_of_dvd (by omega) hden
    exact_mod_cast this
  have hg : Int.gcd r.num (r.den : ℤ) = 1 := by
    first
      | (show r.num.natAbs.gcd (r.den : ℤ).natAbs = 1; rw [Int.natAbs_natCast]; exact r.reduced)
      | simpa [Int.gcd, Nat.coprime_iff_gcd_eq_one] using r.reduced
  -- the level
  have hLYb : Real.log Y ^ b ≤ (2 * Real.log X) ^ b := Real.rpow_le_rpow hLY0 hLY hb0
  have hq₁ : (r.den : ℝ) ≤ Real.log X ^ (b + 1) := by
    have h1 : (r.den : ℝ) ≤ q := by exact_mod_cast hden'
    have h2 := two_mul_rpow_le hLX0 hb0 h2b
    linarith
  -- the radius
  have hdiff : (c : ℝ) - W * γ - (r.num : ℝ) / (r.den : ℝ) = -((W : ℝ) * (γ - a / q)) := by
    rw [hrR, hnum]
    push_cast
    rw [sub_div, mul_div_cancel_right₀ _ hqne]
    ring
  have hLYD : Real.log Y ^ D ≤ (2 * Real.log X) ^ D := Real.rpow_le_rpow hLY0 hLY hD0
  have h2DL := two_mul_rpow_le hLX0 hD0 h2D
  have hdist : distZ ((c : ℝ) - W * γ - (r.num : ℝ) / (r.den : ℝ)) ≤
      Real.log X ^ (D + 1) / (X / W) := by
    rw [hdiff]
    calc distZ (-((W : ℝ) * (γ - a / q))) ≤ distZ ((W : ℝ) * (γ - a / q)) := distZ_neg_le _
      _ ≤ (W : ℝ) * distZ (γ - a / q) := distZ_natMul_le W _
      _ ≤ (W : ℝ) * (Real.log Y ^ D / Y) := mul_le_mul_of_nonneg_left hd hW0.le
      _ ≤ (W : ℝ) * ((2 * Real.log X) ^ D / X) :=
          mul_le_mul_of_nonneg_left
            (div_le_div₀ (Real.rpow_nonneg (by linarith) _) hLYD hX0 hXY) hW0.le
      _ = (2 * Real.log X) ^ D / (X / W) := by rw [div_div_eq_mul_div]; ring
      _ ≤ Real.log X ^ (D + 1) / (X / W) :=
          div_le_div_of_nonneg_right h2DL (div_nonneg hX0.le hW0.le)
  simp only [majP, Set.mem_setOf_eq]
  exact ⟨r.den, Nat.one_le_iff_ne_zero.2 r.den_nz, hq₁, r.num, hg, hdist⟩

end H4P.HL.E.R13.Minor
