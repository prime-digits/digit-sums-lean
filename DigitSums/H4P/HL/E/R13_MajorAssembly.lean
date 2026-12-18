import DigitSums.H4P.HL.E.R13_MajorCover

/-!
# R13.6f (Duet E): assembly of the major-arc bound (`lem:parseval-sharp`, l.287–292)

Paper: `notes/duet/out/D/h4-v7.2/H4-final-v7.3.tex`, l.287–292.

We prove the earlier seat's `MajorArcBound` (R13_ParsevalSharp.lean) from one open child,
`ArcL2` (the `L²` mass of `F = |f̂|²` on a single major arc), under the hypotheses that hold
where `MajorArcBound` is consumed (`R15ChildrenArcs`: `k ∈ [1, d]`, `η > θ ≥ 0`, `w → ∞`,
`W ≤ log X`).

`ArcL2` is the content of l.288's "by Siegel–Walfisz, `f̂(a/q₀ + ξ) = g·1̂(ξ) + O(X'L^{-B})`"
squared and integrated over one arc: see `R13_MajorSingular.lean` for its reduction to the
per-arc approximation `ArcApprox` and of that to `SiegelWalfisz`.

## Main results (DRAFT: written, not compiled — `/home/claude/gate/READY` was absent)

* `Kq_offdiag` (**R13.6c**): off the diagonal, `K_{q,L₀}(β - α) ≤ (q₁q₂)²/L₀²` once
  `4 q ρ q₁ q₂ ≤ 1`.
* `pair_sum_le` (**R13.6e′**): the arc-pair sum, split into the diagonal (with `K ≤ 1`), the
  error terms, and the off-diagonal (with `K ≤ κ₀`).
* `card_arcs_le`: `#arcs R ≤ R²`.
* `majorArcBound_of_arcL2` (**R13.6f**): `ArcL2 d k w → MajorArcBound K κ d k η w` for
  `1 ≤ k`, `0 < η`, `w → ∞`, `W ≤ log X` eventually.
* `majorArcBound_all_of_arcL2`: the form consumed by `R15ChildrenArcs` (all `k ∈ [1, d]`).

## Scope finding about `MajorArcBound`

`MajorArcBound` (a `def` of the earlier draft, not edited here) quantifies over every `k`, `η`
and `w`; as stated it is false for `k = 0` (then `L₀ ≤ 1`, so `K ≡ 1` and the off-diagonal is
not small), for `η ≤ 0`, and for `k > d` (then `b + shift r k` need not be coprime to `W`,
`f ≈ -1` on `[X', 2^{d+1}X']`, and the left side is `≍ X'²`). It is only *used* for
`k ∈ [1, d]`, `η > θ ≥ 0`, so this is a scope issue, not an error in the chain; our theorem
carries the hypotheses.
-/

open Finset MeasureTheory Filter
open scoped Classical

namespace H4P.HL.E.R13Major

open H4P.SpecHL H4P.HL H4P.HL.E.R13

/-- **Open child R13.6b (the arc `L²` bound).** On every major arc `a/q₀`, `q₀ ≤ L^b`, of radius
`L^D/X'`: `∫₀¹ 1_{arc} |f̂|² ≤ 2 γ(q₀)² · 2^{d+1} X' + X'/L^{B}`, `γ = gB W`.
(From `|f̂(a/q₀ + ξ)| ≤ γ(q₀)|1̂(ξ)| + O(X'L^{-B'})`, `∫_ℝ |1̂|² ≤ 2^{d+1}X'` and
`(x+y)² ≤ 2x² + 2y²`; see `R13_MajorSingular.lean`.) -/
def ArcL2 (d k : ℕ) (w : ℝ → ℕ) : Prop :=
  ∀ ba Da Bx : ℝ, 0 < ba → 0 < Da → ∀ᶠ X : ℝ in atTop, ∀ b r : ℕ,
    (r, b) ∈ C3.R5BU.admPairsBU d (w X) → ∀ p ∈ arcs ⌊Real.log X ^ ba⌋₊,
      (∫ α in (0 : ℝ)..1,
        (arcSet (Real.log X ^ Da / D.R15.Xp (w X) X) (ctr p)).indicator
          (Fsq (D.R13.Sf d (w X) X) (D.R15.fZ d k (w X) b r X)) α) ≤
        2 * gB (primorial (w X)) p.1 ^ 2 * (2 ^ (d + 1) * D.R15.Xp (w X) X) +
          D.R15.Xp (w X) X / Real.log X ^ Bx

/-- **R13.6c**: the kernel off the diagonal. -/
theorem Kq_offdiag (q L₀ : ℕ) (hL : 1 ≤ L₀) (ρ : ℝ) (p₁ p₂ : ℕ × ℕ) (h1 : 1 ≤ p₁.1)
    (h2 : 1 ≤ p₂.1) (hsep : 4 * (q : ℝ) * ρ * ((p₁.1 : ℝ) * p₂.1) ≤ 1)
    (hoff : ¬ diag q p₁ p₂) (α β : ℝ) (hα : α ∈ arcSet ρ (ctr p₁))
    (hβ : β ∈ arcSet ρ (ctr p₂)) :
    Kq q L₀ (β - α) ≤ ((p₁.1 : ℝ) * p₂.1) ^ 2 / (L₀ : ℝ) ^ 2 := by
  have hq1 : (0 : ℝ) < p₁.1 := by exact_mod_cast h1
  have hq2 : (0 : ℝ) < p₂.1 := by exact_mod_cast h2
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (p₁.1 : ℝ) * p₂.1 := ⟨_, rfl⟩
  rw [← hm] at hsep ⊢
  have hm0 : 0 < m := by rw [hm]; exact mul_pos hq1 hq2
  have hsepar : 1 / m ≤ distZ ((q : ℝ) * (ctr p₂ - ctr p₁)) := by
    have h := distZ_offdiag q p₁.1 p₂.1 (p₁.2 : ℤ) (p₂.2 : ℤ) h1 h2 (by
      rintro ⟨j, hj⟩
      exact hoff ⟨j, by simpa only [ctr, Int.cast_natCast] using hj⟩)
    rw [hm]
    simpa only [ctr, Int.cast_natCast] using h
  have hctr := distZ_center_le q α β (ctr p₁) (ctr p₂) ρ hα hβ
  have e : 1 / (2 * m) = (1 / m) / 2 := by rw [div_div, mul_comm]
  have h2m : 0 < 2 * m := by linarith
  have hinv : 0 < 1 / (2 * m) := one_div_pos.2 h2m
  have hρ : 2 * (q : ℝ) * ρ ≤ 1 / (2 * m) := by
    rw [le_div_iff₀ h2m]; linarith
  have hδ : 1 / (2 * m) ≤ distZ ((q : ℝ) * (β - α)) := by
    rw [e] at hρ ⊢; linarith
  have hδpos : 0 < distZ ((q : ℝ) * (β - α)) := lt_of_lt_of_le hinv hδ
  have hK := Kq_le_of_distZ q L₀ hL (β - α) hδpos
  have hL0 : (0 : ℝ) < L₀ := by exact_mod_cast hL
  have hmne : m ≠ 0 := ne_of_gt hm0
  have hLne : (L₀ : ℝ) ≠ 0 := ne_of_gt hL0
  calc Kq q L₀ (β - α) ≤ 1 / (4 * (L₀ : ℝ) ^ 2 * distZ ((q : ℝ) * (β - α)) ^ 2) := hK
    _ ≤ 1 / (4 * (L₀ : ℝ) ^ 2 * (1 / (2 * m)) ^ 2) := by
        apply one_div_le_one_div_of_le
          (mul_pos (mul_pos (by norm_num) (pow_pos hL0 2)) (pow_pos hinv 2))
        have := pow_le_pow_left₀ hinv.le hδ 2
        exact mul_le_mul_of_nonneg_left this (by positivity)
    _ = m ^ 2 / (L₀ : ℝ) ^ 2 := by field_simp <;> ring

/-- **R13.6e′**: the arc-pair sum. With `c = 1` on diagonal pairs and `c = κ₀` off it,
`I_p ≤ 2γ_p² N + E`, `0 ≤ γ ≤ 1`, and the diagonal sum `∑_{diag} γ₁²γ₂² ≤ G`:
`∑ c I₁ I₂ ≤ 4N²G + |P|²(4NE + E² + κ₀(2N+E)²)`. -/
theorem pair_sum_le {ι : Type*} (P : Finset ι) (D : ι → ι → Prop) (I γ : ι → ℝ)
    (N E κ0 G : ℝ) (hN : 0 ≤ N) (hE : 0 ≤ E) (hκ : 0 ≤ κ0)
    (hI0 : ∀ i ∈ P, 0 ≤ I i) (hI : ∀ i ∈ P, I i ≤ 2 * γ i ^ 2 * N + E)
    (hγ0 : ∀ i, 0 ≤ γ i) (hγ1 : ∀ i, γ i ≤ 1)
    (hG : ∑ i ∈ P, ∑ j ∈ P, (if D i j then γ i ^ 2 * γ j ^ 2 else 0) ≤ G) :
    ∑ i ∈ P, ∑ j ∈ P, (if D i j then (1 : ℝ) else κ0) * I i * I j ≤
      4 * N ^ 2 * G + ((P.card : ℕ) : ℝ) ^ 2 * (4 * N * E + E ^ 2 + κ0 * (2 * N + E) ^ 2) := by
  have hsq : ∀ i, γ i ^ 2 ≤ 1 := fun i => by
    have := hγ1 i; have := hγ0 i; nlinarith
  have hu : ∀ i, 2 * γ i ^ 2 * N ≤ 2 * N := fun i => by
    have := mul_le_mul_of_nonneg_right (hsq i) hN; linarith
  have hu0 : ∀ i, 0 ≤ 2 * γ i ^ 2 * N := fun i =>
    mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) hN
  have hT : ∀ i ∈ P, I i ≤ 2 * N + E := fun i hi => by
    have := hI i hi; have := hu i; linarith
  have hpt : ∀ i ∈ P, ∀ j ∈ P, (if D i j then (1 : ℝ) else κ0) * I i * I j ≤
      4 * N ^ 2 * (if D i j then γ i ^ 2 * γ j ^ 2 else 0) +
        (4 * N * E + E ^ 2 + κ0 * (2 * N + E) ^ 2) := by
    intro i hi j hj
    have hi0 := hI0 i hi
    have hj0 := hI0 j hj
    have hTT : I i * I j ≤ (2 * N + E) ^ 2 := by
      have := mul_le_mul (hT i hi) (hT j hj) hj0 (by linarith)
      linarith
    have hκT : 0 ≤ κ0 * (2 * N + E) ^ 2 := mul_nonneg hκ (sq_nonneg _)
    have hNE : 0 ≤ 4 * N * E + E ^ 2 :=
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hN) hE) (sq_nonneg _)
    split_ifs with h
    · have h1 : I i * I j ≤ (2 * γ i ^ 2 * N + E) * (2 * γ j ^ 2 * N + E) :=
        mul_le_mul (hI i hi) (hI j hj) hj0 (add_nonneg (hu0 i) hE)
      have h4 : E * (2 * γ i ^ 2 * N) ≤ E * (2 * N) := mul_le_mul_of_nonneg_left (hu i) hE
      have h5 : E * (2 * γ j ^ 2 * N) ≤ E * (2 * N) := mul_le_mul_of_nonneg_left (hu j) hE
      have h2 : (2 * γ i ^ 2 * N + E) * (2 * γ j ^ 2 * N + E) =
          4 * N ^ 2 * (γ i ^ 2 * γ j ^ 2) + E * (2 * γ i ^ 2 * N) + E * (2 * γ j ^ 2 * N) +
            E ^ 2 := by ring
      linarith
    · have := mul_le_mul_of_nonneg_left hTT hκ
      linarith
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = 4 * N * E + E ^ 2 + κ0 * (2 * N + E) ^ 2 := ⟨_, rfl⟩
  rw [← hZ] at hpt ⊢
  calc ∑ i ∈ P, ∑ j ∈ P, (if D i j then (1 : ℝ) else κ0) * I i * I j
      ≤ ∑ i ∈ P, ∑ j ∈ P, (4 * N ^ 2 * (if D i j then γ i ^ 2 * γ j ^ 2 else 0) + Z) :=
        sum_le_sum fun i hi => sum_le_sum fun j hj => hpt i hi j hj
    _ = 4 * N ^ 2 * ∑ i ∈ P, ∑ j ∈ P, (if D i j then γ i ^ 2 * γ j ^ 2 else 0) +
          ((P.card : ℕ) : ℝ) ^ 2 * Z := by
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
        ring
    _ ≤ 4 * N ^ 2 * G + ((P.card : ℕ) : ℝ) ^ 2 * Z := by
        have := mul_le_mul_of_nonneg_left hG (by positivity : (0 : ℝ) ≤ 4 * N ^ 2)
        linarith

theorem card_arcs_le (R : ℕ) : (arcs R).card ≤ R * R := by
  unfold arcs
  calc _ ≤ (Icc 1 R ×ˢ range R).card := card_filter_le _ _
    _ = R * R := by rw [card_product, Nat.card_Icc, card_range]; simp

/-- `L^{B + D + 2b + 1} = L^B L^D (L^b)² L`. -/
theorem rpow_split (L Da ba : ℝ) (B : ℕ) (hL : 0 < L) :
    L ^ ((B : ℝ) + Da + ba * 2 + 1) = L ^ B * L ^ Da * (L ^ ba) ^ 2 * L := by
  rw [Real.rpow_add hL, Real.rpow_add hL, Real.rpow_add hL, Real.rpow_natCast, Real.rpow_one,
    Real.rpow_mul hL.le, Real.rpow_two]

theorem rpow_four (L ba : ℝ) (hL : 0 < L) : L ^ (ba * 4) = (L ^ ba) ^ 4 := by
  rw [Real.rpow_mul hL.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem rpow_four_add_one (L ba : ℝ) (hL : 0 < L) : L ^ (ba * 4 + 1) = (L ^ ba) ^ 4 * L := by
  rw [Real.rpow_add hL, Real.rpow_one, rpow_four L ba hL]

set_option maxHeartbeats 1600000 in
/-- **R13.6f**: `ArcL2 → MajorArcBound`, for `k ≥ 1`, `η > 0`, `w → ∞`, `W ≤ log X`. -/
theorem majorArcBound_of_arcL2 (K : C3.KappaData) (κ : ℝ) (d k : ℕ) (η : ℝ) (w : ℝ → ℕ)
    (hk : 1 ≤ k) (hη : 0 < η) (hw : Tendsto w atTop atTop)
    (hW : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X)
    (hA : ArcL2 d k w) : MajorArcBound K κ d k η w := by
  intro ba Da hba hDa Q B ε hε
  unfold D.R15.EvU
  -- constants
  obtain ⟨N2, hN2⟩ : ∃ N2 : ℝ, N2 = 2 ^ (d + 1) := ⟨_, rfl⟩
  have hN20 : 0 ≤ N2 := by rw [hN2]; positivity
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = 3 * (2 * N2 + 1) ^ 2 / ε + 1 := ⟨_, rfl⟩
  have hC₁1 : 1 ≤ C₁ := by
    rw [hC₁]
    have : 0 ≤ 3 * (2 * N2 + 1) ^ 2 / ε := div_nonneg (by positivity) hε.le
    linarith
  have hC₁ε : 3 * (2 * N2 + 1) ^ 2 ≤ ε * C₁ := by
    have h : 3 * (2 * N2 + 1) ^ 2 / ε ≤ C₁ := by rw [hC₁]; linarith
    rw [div_le_iff₀ hε] at h; linarith
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : ℕ, w₀ = ⌈24 * N2 ^ 2 * Q * Real.exp 14 / ε⌉₊ + 1 := ⟨_, rfl⟩
  -- eventual conditions
  filter_upwards [hA ba Da (ba * 4 + 1) hba hDa, hW,
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (3 * (4 * N2 + 1) / ε)),
    eventually_logpow_le (4 * Q) ((B : ℝ) + Da + ba * 2 + 1) 1 one_pos,
    L0_large K κ k hk η hη w C₁ (ba * 4) (by linarith) (by linarith) hW,
    hw.eventually_ge_atTop w₀, eventually_gt_atTop (0 : ℝ)]
    with X hAX hWX hLX hsepX hL0X hwX hX0
  intro H b r hV q' hq' b' hb'
  obtain ⟨hH, -, hadm⟩ := hV
  -- names
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log X := ⟨_, rfl⟩
  obtain ⟨W, hWdef⟩ : ∃ W : ℕ, W = primorial (w X) := ⟨_, rfl⟩
  obtain ⟨Xp, hXp⟩ : ∃ Xp : ℝ, Xp = D.R15.Xp (w X) X := ⟨_, rfl⟩
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ℕ, L₀ = D.R15.L0 K κ k (w X) H := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ⌊Real.log X ^ ba⌋₊ := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by rw [hL]; exact le_trans (le_max_left _ _) hLX
  have hLε' : 3 * (4 * N2 + 1) / ε ≤ L := by
    rw [hL]; exact le_trans (le_max_right _ _) hLX
  have hLpos : 0 < L := by linarith
  have hW1 : (1 : ℝ) ≤ W := by rw [hWdef]; exact_mod_cast HL2a.primorial_pos (w X)
  have hWpos : (0 : ℝ) < W := by linarith
  have hWL : (W : ℝ) ≤ L := by rw [hWdef, hL]; exact hWX
  have hXpdef : Xp = X / W := by rw [hXp, hWdef]; rfl
  have hXppos : 0 < Xp := by rw [hXpdef]; exact div_pos hX0 hWpos
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = L ^ ba := ⟨_, rfl⟩
  have hΛ1 : 1 ≤ Λ := by rw [hΛ]; exact Real.one_le_rpow hL1 hba.le
  have hΛ0 : 0 ≤ Λ := by linarith
  have hRΛ : (R : ℝ) ≤ Λ := by
    rw [hR, hΛ, ← hL]; exact Nat.floor_le (Real.rpow_nonneg hLpos.le _)
  -- `L₀ ≥ C₁ Λ⁴ ≥ 1`
  have hL0b : C₁ * Λ ^ 4 ≤ (L₀ : ℝ) := by
    have := hL0X H hH
    rw [← hL, rpow_four L ba hLpos, ← hΛ] at this
    rw [hL₀]; exact this
  have hΛ4 : 1 ≤ Λ ^ 4 := one_le_pow₀ hΛ1
  have hL0r1 : (1 : ℝ) ≤ L₀ := by
    have := one_le_mul_of_one_le_of_one_le hC₁1 hΛ4; linarith
  have hL01 : 1 ≤ L₀ := by exact_mod_cast hL0r1
  have hL0pos : (0 : ℝ) < L₀ := by linarith
  -- `q ≤ Q L^B`
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = q' * W ^ b' := ⟨_, rfl⟩
  have hq'Q : (q' : ℝ) ≤ Q := by exact_mod_cast (mem_Icc.1 hq').2
  have hb'B : b' ≤ B := (mem_Icc.1 hb').2
  have hqL : (q : ℝ) ≤ Q * L ^ B := by
    rw [hq]; push_cast
    have h1 : (W : ℝ) ^ b' ≤ L ^ b' := pow_le_pow_left₀ (by linarith) hWL b'
    have h2 : L ^ b' ≤ L ^ B := pow_le_pow_right₀ hL1 hb'B
    have h3 : (0 : ℝ) ≤ (W : ℝ) ^ b' := by positivity
    exact mul_le_mul hq'Q (h1.trans h2) h3 (by positivity)
  -- separation: `4 q ρ R² ≤ 1`, `ρ = L^D/X'`
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = L ^ Da / Xp := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact div_nonneg (Real.rpow_nonneg hLpos.le _) hXppos.le
  have hsepR : 4 * (q : ℝ) * ρ * (Λ ^ 2) ≤ 1 := by
    have hs := hsepX
    rw [← hL, rpow_split L Da ba B hLpos, ← hΛ, Real.rpow_one] at hs
    -- `4 Q L^B L^D Λ² L ≤ X`, and `X/L ≤ X/W = X'`
    have hXL : X / L ≤ Xp := by
      rw [hXpdef]; exact div_le_div_of_nonneg_left hX0.le hWpos hWL
    have h1 : 4 * (Q : ℝ) * L ^ B * L ^ Da * Λ ^ 2 ≤ Xp := by
      refine le_trans ?_ hXL
      rw [le_div_iff₀ hLpos]; linarith
    have hDa0 : 0 ≤ L ^ Da := Real.rpow_nonneg hLpos.le _
    have h2 : 4 * (q : ℝ) * ρ * Λ ^ 2 ≤ 4 * ((Q : ℝ) * L ^ B) * ρ * Λ ^ 2 := by
      have := mul_le_mul_of_nonneg_right hqL
        (mul_nonneg (mul_nonneg (by norm_num) hρ0) (sq_nonneg Λ) : (0 : ℝ) ≤ 4 * ρ * Λ ^ 2)
      linarith
    have h3 : 4 * ((Q : ℝ) * L ^ B) * ρ * Λ ^ 2 = (4 * (Q : ℝ) * L ^ B * L ^ Da * Λ ^ 2) / Xp := by
      rw [hρ]; ring
    rw [h3] at h2
    have h4 : (4 * (Q : ℝ) * L ^ B * L ^ Da * Λ ^ 2) / Xp ≤ 1 := (div_le_one hXppos).2 h1
    linarith
  -- the cover and the kernel bound
  obtain ⟨κ0, hκ0⟩ : ∃ κ0 : ℝ, κ0 = Λ ^ 4 / (L₀ : ℝ) ^ 2 := ⟨_, rfl⟩
  have hκ00 : 0 ≤ κ0 := by rw [hκ0]; positivity
  set F := Fsq (D.R13.Sf d (w X) X) (D.R15.fZ d k (w X) b r X) with hF
  set c : ℕ × ℕ → ℕ × ℕ → ℝ := fun p₁ p₂ => if diag q p₁ p₂ then (1 : ℝ) else κ0 with hc
  have hc0 : ∀ i j, 0 ≤ c i j := fun i j => by
    simp only [hc]; split_ifs
    · exact zero_le_one
    · exact hκ00
  have hcK : ∀ i ∈ arcs R, ∀ j ∈ arcs R, ∀ α ∈ arcSet ρ (ctr i), ∀ β ∈ arcSet ρ (ctr j),
      Kq q L₀ (β - α) ≤ c i j := by
    intro i hi j hj α hα β hβ
    simp only [hc]
    split_ifs with hd
    · exact Kq_le_one _ _ _
    · have hi' := mem_arcs.1 hi
      have hj' := mem_arcs.1 hj
      have hiR : (i.1 : ℝ) ≤ Λ := le_trans (by exact_mod_cast hi'.1.2) hRΛ
      have hjR : (j.1 : ℝ) ≤ Λ := le_trans (by exact_mod_cast hj'.1.2) hRΛ
      have hi0 : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
      have hj0 : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg _
      have hij : (i.1 : ℝ) * j.1 ≤ Λ ^ 2 := by
        have := mul_le_mul hiR hjR hj0 hΛ0; linarith
      have hsep : 4 * (q : ℝ) * ρ * ((i.1 : ℝ) * j.1) ≤ 1 := by
        have : 4 * (q : ℝ) * ρ * ((i.1 : ℝ) * j.1) ≤ 4 * (q : ℝ) * ρ * Λ ^ 2 :=
          mul_le_mul_of_nonneg_left hij
            (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hρ0)
        linarith
      refine le_trans (Kq_offdiag q L₀ hL01 ρ i j hi'.1.1 hj'.1.1 hsep hd α β hα hβ) ?_
      rw [hκ0]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h0 : (0 : ℝ) ≤ (i.1 : ℝ) * j.1 := mul_nonneg hi0 hj0
      calc ((i.1 : ℝ) * j.1) ^ 2 ≤ (Λ ^ 2) ^ 2 := pow_le_pow_left₀ h0 hij 2
        _ = Λ ^ 4 := by ring
  -- the integrals over single arcs
  set I : ℕ × ℕ → ℝ := fun p => ∫ α in (0 : ℝ)..1, (arcSet ρ (ctr p)).indicator F α with hIdef
  have hI0 : ∀ p ∈ arcs R, 0 ≤ I p := fun p _ =>
    intervalIntegral.integral_nonneg zero_le_one fun u _ =>
      Set.indicator_nonneg (fun y _ => Fsq_nonneg _ _ y) u
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Xp / (Λ ^ 4 * L) := ⟨_, rfl⟩
  have hΛ4pos : 0 < Λ ^ 4 := pow_pos (by linarith) 4
  have hE0 : 0 ≤ E := by rw [hE]; exact div_nonneg hXppos.le (mul_pos hΛ4pos hLpos).le
  have hI : ∀ p ∈ arcs R, I p ≤ 2 * gB W p.1 ^ 2 * (N2 * Xp) + E := by
    intro p hp
    have := hAX b r hadm p (by rw [← hR]; exact hp)
    rw [rpow_four_add_one (Real.log X) ba (by rw [← hL]; exact hLpos)] at this
    rw [← hL, ← hΛ, ← hXp, ← hWdef, ← hN2] at this
    rw [hE]
    simpa only [hIdef, hρ, hF] using this
  -- the diagonal sum
  have hwX1 : 1 ≤ w X := by have := hwX; rw [hw₀] at this; omega
  have hG : ∑ i ∈ arcs R, ∑ j ∈ arcs R,
      (if diag q i j then gB W i.1 ^ 2 * gB W j.1 ^ 2 else 0) ≤
        (Q : ℝ) * (2 * Real.exp 14 / (w X : ℝ) ^ 2) := by
    have hqq : q = W ^ b' * q' := by rw [hq, Nat.mul_comm]
    rw [hqq]
    have hd := diag_sum_le W (W ^ b') q' R (pow_pos (by rw [hWdef]; exact HL2a.primorial_pos _) _)
      (mem_Icc.1 hq').1 (fun p hp h => hp.dvd_of_dvd_pow h) (fun p => gB W p.1)
      (fun p => gB_nonneg _ _) (fun p _ h => (gB_ne_zero_coprime h).1)
    have h4 := sum_gB_pow_four_le (w X) R hwX1
    rw [← hWdef] at h4
    have hs0 : 0 ≤ ∑ p ∈ arcs R, gB W p.1 ^ 4 := sum_nonneg fun p _ => by positivity
    calc _ ≤ (q' : ℝ) * ∑ p ∈ arcs R, gB W p.1 ^ 4 := hd
      _ ≤ (Q : ℝ) * ∑ p ∈ arcs R, gB W p.1 ^ 4 := mul_le_mul_of_nonneg_right hq'Q hs0
      _ ≤ (Q : ℝ) * (2 * Real.exp 14 / (w X : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
  -- assemble
  have hmain := double_le_of_cover (arcs R) (fun p => arcSet ρ (ctr p))
    (fun p => measurableSet_arcSet _ _) (majP X Xp ba Da) F (continuous_Fsq _ _)
    (fun x => Fsq_nonneg _ _ x) (Kq q L₀) (fun x => Kq_nonneg _ _ x)
    (by rw [hR, hρ, hL]; exact majP_subset X Xp ba Da) c hc0 hcK
  have hpair := pair_sum_le (arcs R) (diag q) I (fun p => gB W p.1) (N2 * Xp) E κ0
    ((Q : ℝ) * (2 * Real.exp 14 / (w X : ℝ) ^ 2)) (mul_nonneg hN20 hXppos.le) hE0 hκ00 hI0 hI
    (fun p => gB_nonneg _ _) (fun p => gB_le_one _ _) hG
  -- the three terms
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = (((arcs R).card : ℕ) : ℝ) ^ 2 := ⟨_, rfl⟩
  have hM : M ≤ Λ ^ 4 := by
    rw [hMdef]
    have h1 : (((arcs R).card : ℕ) : ℝ) ≤ (R : ℝ) * R := by exact_mod_cast card_arcs_le R
    have h2 : (R : ℝ) * R ≤ Λ ^ 2 := by
      have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
      have := mul_le_mul hRΛ hRΛ this hΛ0
      linarith
    have h3 : (0 : ℝ) ≤ (((arcs R).card : ℕ) : ℝ) := Nat.cast_nonneg _
    calc (((arcs R).card : ℕ) : ℝ) ^ 2 ≤ (Λ ^ 2) ^ 2 := pow_le_pow_left₀ h3 (h1.trans h2) 2
      _ = Λ ^ 4 := by ring
  have hM0 : 0 ≤ M := by rw [hMdef]; positivity
  -- (T1) the diagonal main term
  have hw2 : 24 * N2 ^ 2 * Q * Real.exp 14 / ε ≤ (w X : ℝ) ^ 2 := by
    have h1 : 24 * N2 ^ 2 * Q * Real.exp 14 / ε ≤ ⌈24 * N2 ^ 2 * Q * Real.exp 14 / ε⌉₊ :=
      Nat.le_ceil _
    have h2 : ((⌈24 * N2 ^ 2 * Q * Real.exp 14 / ε⌉₊ : ℕ) : ℝ) + 1 ≤ (w X : ℝ) := by
      have := hwX; rw [hw₀] at this; exact_mod_cast this
    have h3 : (1 : ℝ) ≤ w X := by exact_mod_cast hwX1
    nlinarith
  have hwpos : (0 : ℝ) < (w X : ℝ) ^ 2 := by
    have h3 : (1 : ℝ) ≤ w X := by exact_mod_cast hwX1
    exact pow_pos (by linarith) 2
  have hT1 : 4 * N2 ^ 2 * ((Q : ℝ) * (2 * Real.exp 14 / (w X : ℝ) ^ 2)) ≤ ε / 3 := by
    have h1 : 24 * N2 ^ 2 * Q * Real.exp 14 ≤ ε * (w X : ℝ) ^ 2 := by
      have := hw2; rw [div_le_iff₀ hε] at this; linarith
    rw [show 4 * N2 ^ 2 * ((Q : ℝ) * (2 * Real.exp 14 / (w X : ℝ) ^ 2)) =
      (8 * N2 ^ 2 * Q * Real.exp 14) / (w X : ℝ) ^ 2 by ring, div_le_iff₀ hwpos]
    linarith
  -- (T2) the error terms: `Λ⁴ E = X'/L`, `3(4N₂+1) ≤ εL`
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = Λ ^ 4 * E := ⟨_, rfl⟩
  have huL : u * L = Xp := by
    have hΛne : Λ ^ 4 ≠ 0 := ne_of_gt hΛ4pos
    have hLne : L ≠ 0 := ne_of_gt hLpos
    rw [hu, hE]; field_simp <;> ring
  have hu0 : 0 ≤ u := by rw [hu]; exact mul_nonneg hΛ4pos.le hE0
  have hEX : E ≤ Xp := by
    rw [hE]; exact div_le_self hXppos.le (one_le_mul_of_one_le_of_one_le hΛ4 hL1)
  have hLε2 : 3 * (4 * N2 + 1) ≤ ε * L := by
    rw [div_le_iff₀ hε] at hLε'; linarith
  have hT2 : M * (4 * (N2 * Xp) * E + E ^ 2) ≤ ε / 3 * Xp ^ 2 := by
    have hA0 : 0 ≤ 4 * (N2 * Xp) * E + E ^ 2 :=
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hN20 hXppos.le)) hE0)
        (sq_nonneg _)
    have s1 : M * (4 * (N2 * Xp) * E + E ^ 2) ≤ Λ ^ 4 * (4 * (N2 * Xp) * E + E ^ 2) :=
      mul_le_mul_of_nonneg_right hM hA0
    have s2 : Λ ^ 4 * (4 * (N2 * Xp) * E + E ^ 2) = 4 * N2 * Xp * u + u * E := by
      rw [hu]; ring
    have s3 : u * E ≤ u * Xp := mul_le_mul_of_nonneg_left hEX hu0
    have s4 : 3 * (4 * N2 + 1) * u ≤ ε * L * u := mul_le_mul_of_nonneg_right hLε2 hu0
    have s5 : ε * L * u = ε * Xp := by rw [← huL]; ring
    have s6 : (4 * N2 + 1) * u * Xp ≤ ε / 3 * Xp * Xp := by
      have := mul_le_mul_of_nonneg_right (show (4 * N2 + 1) * u ≤ ε / 3 * Xp by linarith)
        hXppos.le
      linarith
    linarith
  -- (T3) the off-diagonal: `κ₀ M ≤ Λ⁸/L₀²`, `3(2N₂+1)² Λ⁸/L₀² ≤ ε`
  have hT3 : M * (κ0 * (2 * (N2 * Xp) + E) ^ 2) ≤ ε / 3 * Xp ^ 2 := by
    obtain ⟨V, hV⟩ : ∃ V : ℝ, V = Λ ^ 8 / (L₀ : ℝ) ^ 2 := ⟨_, rfl⟩
    have hV0 : 0 ≤ V := by rw [hV]; positivity
    have hVL : V * (L₀ : ℝ) ^ 2 = Λ ^ 8 := by
      rw [hV]; exact div_mul_cancel₀ _ (pow_pos hL0pos 2).ne'
    have hL0sq : C₁ * Λ ^ 8 ≤ (L₀ : ℝ) ^ 2 := by
      have h0 : 0 ≤ C₁ * Λ ^ 4 := mul_nonneg (by linarith) hΛ4pos.le
      have h1 : (C₁ * Λ ^ 4) ^ 2 ≤ (L₀ : ℝ) ^ 2 := pow_le_pow_left₀ h0 hL0b 2
      have h2 : C₁ * Λ ^ 8 ≤ (C₁ * Λ ^ 4) ^ 2 := by
        have : (C₁ * Λ ^ 4) ^ 2 = C₁ * (C₁ * Λ ^ 8) := by ring
        rw [this]
        have h8 : 0 ≤ C₁ * Λ ^ 8 := mul_nonneg (by linarith) (by positivity)
        have := mul_le_mul_of_nonneg_right hC₁1 h8
        linarith
      linarith
    have hCV : C₁ * V ≤ 1 := by
      have hL2 : (0 : ℝ) < (L₀ : ℝ) ^ 2 := pow_pos hL0pos 2
      have : C₁ * V * (L₀ : ℝ) ^ 2 ≤ 1 * (L₀ : ℝ) ^ 2 := by
        rw [mul_assoc, hVL]; linarith
      exact le_of_mul_le_mul_right this hL2
    have hεV : 3 * (2 * N2 + 1) ^ 2 * V ≤ ε := by
      have h1 := mul_le_mul_of_nonneg_right hC₁ε hV0
      have h2 := mul_le_mul_of_nonneg_left hCV hε.le
      linarith
    have hMκ : M * κ0 ≤ V := by
      rw [hκ0, hV]
      have : M * (Λ ^ 4 / (L₀ : ℝ) ^ 2) ≤ Λ ^ 4 * (Λ ^ 4 / (L₀ : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hM (by positivity)
      calc M * (Λ ^ 4 / (L₀ : ℝ) ^ 2) ≤ Λ ^ 4 * (Λ ^ 4 / (L₀ : ℝ) ^ 2) := this
        _ = Λ ^ 8 / (L₀ : ℝ) ^ 2 := by ring
    have hB : (2 * (N2 * Xp) + E) ^ 2 ≤ ((2 * N2 + 1) * Xp) ^ 2 := by
      have h0 : 0 ≤ 2 * (N2 * Xp) + E := by
        have := mul_nonneg hN20 hXppos.le; linarith
      apply pow_le_pow_left₀ h0
      linarith
    have hB0 : 0 ≤ (2 * (N2 * Xp) + E) ^ 2 := sq_nonneg _
    calc M * (κ0 * (2 * (N2 * Xp) + E) ^ 2) = (M * κ0) * (2 * (N2 * Xp) + E) ^ 2 := by ring
      _ ≤ V * ((2 * N2 + 1) * Xp) ^ 2 := by
          have h1 : (M * κ0) * (2 * (N2 * Xp) + E) ^ 2 ≤ V * (2 * (N2 * Xp) + E) ^ 2 :=
            mul_le_mul_of_nonneg_right hMκ hB0
          have h2 : V * (2 * (N2 * Xp) + E) ^ 2 ≤ V * ((2 * N2 + 1) * Xp) ^ 2 :=
            mul_le_mul_of_nonneg_left hB hV0
          linarith
      _ = (3 * (2 * N2 + 1) ^ 2 * V) / 3 * Xp ^ 2 := by ring
      _ ≤ ε / 3 * Xp ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          linarith
  -- conclude
  have hfinal : 4 * (N2 * Xp) ^ 2 * ((Q : ℝ) * (2 * Real.exp 14 / (w X : ℝ) ^ 2)) +
      M * (4 * (N2 * Xp) * E + E ^ 2 + κ0 * (2 * (N2 * Xp) + E) ^ 2) ≤ ε * Xp ^ 2 := by
    have e1 : 4 * (N2 * Xp) ^ 2 * ((Q : ℝ) * (2 * Real.exp 14 / (w X : ℝ) ^ 2)) =
        (4 * N2 ^ 2 * ((Q : ℝ) * (2 * Real.exp 14 / (w X : ℝ) ^ 2))) * Xp ^ 2 := by ring
    have h1 := mul_le_mul_of_nonneg_right hT1 (sq_nonneg Xp)
    rw [e1]
    linarith
  rw [← hMdef] at hpair
  have hgoal := (hmain.trans hpair).trans hfinal
  rw [hXp, hL₀, hq, hWdef] at hgoal
  exact hgoal

/-- The form consumed by `R15ChildrenArcs`: all `k ∈ [1, d]`. -/
theorem majorArcBound_all_of_arcL2 (K : C3.KappaData) (κ : ℝ) (d : ℕ) (η : ℝ) (w : ℝ → ℕ)
    (hη : 0 < η) (hw : Tendsto w atTop atTop)
    (hW : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X)
    (hA : ∀ k ∈ Icc 1 d, ArcL2 d k w) :
    ∀ k ∈ Icc 1 d, MajorArcBound K κ d k η w := fun k hk =>
  majorArcBound_of_arcL2 K κ d k η w (mem_Icc.1 hk).1 hη hw hW (hA k hk)

end H4P.HL.E.R13Major
