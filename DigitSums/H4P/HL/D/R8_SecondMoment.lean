import DigitSums.H4P.HL.D.R8_Majorant

/-!
# Node R8 (Duet D): `SecondMoment` (R15) and R7's `hL2`, made explicit

Paper: `notes/duet/out/lean-h4c/final-papers/v7.1/H4-final-v7.1.tex`, l.534–536.

R15 (`D/R15_Contradiction.lean`) consumes

  `SecondMoment d k η w : ∃ C, ∀ᶠ X, ∀ valid (H,b,r), ∑_{|y|<X'} ∑_{u} Φ(y,u)² ≤ C X'²`

(`Φ(y,u) = Λ^{N_*,H_*'}_{P_k,…,P_d}(F^{(y)}_{0,u}, …, F^{(y)}_{d,u})`), and R7
(`C3/R7_ExceptionalSet.lean`, `exceptional_contribution_tendsto_zero`) takes the same bound,
normalised by `X'⁻²`, as its hypothesis `hL2`.

## The split

The paper (l.534–536) uses two different inputs for the two kinds of `y`:

* `y ∉ E_w^cont`: `lem:majorant-m4` gives the pointwise bound `|Φ(y,u)| ≤ C_1(d,η)` (l.536:
  domination `|F_{j,u}^{(y)}| ≤ C μ^{(y)}_{u,j}` and the forms condition for the `d - k + 2`
  forms `x + P_j(m)`, `j ∈ J_k`, on `[N_TZ] × [H_*']`). This is `GoodBound`.
* `y ∈ E_w^cont`: `lem:majorant-m4` says **nothing** (its forms condition is only for
  `y ∉ E_w^cont`, l.461), so the `y ∈ E` part of the second moment needs an upper-bound sieve in
  which `y` itself is a sieve variable (the singular series `∏_{p ∣ y, p > w}(1 + O(1/p))` of the
  `2(d-k+2)` forms `z + P_j(m)`, `z + y + P_j(m)` is unbounded on `E`, and only its mean over `y`
  is `O(1)`). This is `ExcSecondMoment`; the paper's l.534 attributes it to "Selberg's upper
  sieve at level `X^{1/(40(d+1))}`" without a citation.

`secondMoment_of_good_exc` proves `SecondMoment` from `GoodBound` and `ExcSecondMoment`.
`hL2_of_secondMoment` and `exceptional_of_secondMoment` turn `SecondMoment` into R7's `hL2` and
into the l.534 conclusion `X'⁻² ∑_{y ∈ E} ∑_u |Φ| → 0` (R7's theorem applied).
-/

open Finset Filter Topology Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15

namespace H4P.HL.D.R8

/-- **l.536 (from `lem:majorant-m4`).** For `y ∉ E_w^cont` and `u ∈ (X' - N_*, 2X']`,
`|Λ(F^{(y)}_{0,u}, …, F^{(y)}_{d,u})| ≤ C_1`. -/
def GoodBound (d k : ℕ) (η : ℝ) (w : ℝ → ℕ) : Prop :=
  ∃ C₁ : ℝ, EvU d η w fun X H b r =>
    ∀ y ∈ yWin (Xp (w X) X) \ R15.Ew (w X) X, ∀ u ∈ uWin (Xp (w X) X) (Ns d (w X) H),
      |Phi d k (w X) X H b r y u| ≤ C₁

/-- **The second moment over the exceptional shifts (l.534, "Selberg's upper sieve").**
`∑_{y ∈ E_w^cont} ∑_u Φ(y,u)² ≤ C X'²`. Not a consequence of `lem:majorant-m4` (see the module
docstring); an upper-bound sieve with `y` as a sieve variable. -/
def ExcSecondMoment (d k : ℕ) (η : ℝ) (w : ℝ → ℕ) : Prop :=
  ∃ C : ℝ, EvU d η w fun X H b r =>
    ∑ y ∈ R15.Ew (w X) X, ∑ u ∈ uWin (Xp (w X) X) (Ns d (w X) H),
      Phi d k (w X) X H b r y u ^ 2 ≤ C * Xp (w X) X ^ 2

/-- The size facts at one valid `(X, H)`: `1 ≤ X'`, `#Y ≤ 3X'`, `#U ≤ (2^d + 2) X'`,
`log X ≤ X'`. -/
theorem size_facts (d : ℕ) (hd : 1 ≤ d) (η : ℝ) (X : ℝ) (w H : ℕ)
    (hlog : 1 ≤ Real.log X) (h2 : Real.log X ^ 2 ≤ X) (h3 : 4 * Real.log X ^ ((0 : ℝ) + 1) ≤ X ^ η)
    (hW : (primorial w : ℝ) ≤ Real.log X) (hH1 : X ^ η ≤ (H : ℝ))
    (hH2 : (H : ℝ) ≤ X ^ (1 / (d : ℝ))) :
    1 ≤ Xp w X ∧ ((#(yWin (Xp w X)) : ℕ) : ℝ) ≤ 3 * Xp w X ∧
      ((#(uWin (Xp w X) (Ns d w H)) : ℕ) : ℝ) ≤ (2 ^ d + 2) * Xp w X ∧
      Real.log X ≤ Xp w X := by
  obtain ⟨hX0, hXp1, -, -, -, hNsX, -⟩ :=
    inst_facts d hd X η 0 le_rfl w H hlog h2 h3 hW hH1 hH2
  refine ⟨hXp1, card_yWin_le _ hXp1, ?_, ?_⟩
  · have := card_uWin_le (Xp w X) (Ns d w H) (by linarith)
    nlinarith
  · have hW0 : (0 : ℝ) < primorial w := by exact_mod_cast HL2a.primorial_pos w
    have hL0 : 0 < Real.log X := by linarith
    unfold Xp
    rw [le_div_iff₀ hW0]
    calc Real.log X * primorial w ≤ Real.log X * Real.log X :=
          mul_le_mul_of_nonneg_left hW hL0.le
      _ = Real.log X ^ 2 := by ring
      _ ≤ X := h2

/-- **`SecondMoment` (R15's child, l.534) from `GoodBound` (R8, l.536) and `ExcSecondMoment`.** -/
theorem secondMoment_of_good_exc (d k : ℕ) (hd : 1 ≤ d) (η : ℝ) (hη : 0 < η) (w : ℝ → ℕ)
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X)
    (hG : GoodBound d k η w) (hE : ExcSecondMoment d k η w) :
    SecondMoment d k η w := by
  classical
  obtain ⟨C₁, hGev⟩ := hG
  obtain ⟨C, hEev⟩ := hE
  refine ⟨max C 0 + 3 * (2 ^ d + 2) * C₁ ^ 2, ?_⟩
  filter_upwards [hGev, hEev, hWlog, ev_logs η hη 0] with X hGX hEX hWX hlogs
  obtain ⟨hlog, h2, h3⟩ := hlogs
  intro H b r hval
  obtain ⟨hH1, hH2, hadm⟩ := hval
  obtain ⟨hXp1, hYc, hUc, -⟩ := size_facts d hd η X (w X) H hlog h2 h3 hWX hH1 hH2
  set X' := Xp (w X) X
  set Y := yWin X'
  set E := R15.Ew (w X) X
  set U := uWin X' (Ns d (w X) H)
  set Φ := Phi d k (w X) X H b r
  have hEY : E ⊆ Y := Ew_subset_yWin (w X) X (by linarith)
  have hsplit : ∑ y ∈ Y, ∑ u ∈ U, Φ y u ^ 2 =
      ∑ y ∈ Y \ E, ∑ u ∈ U, Φ y u ^ 2 + ∑ y ∈ E, ∑ u ∈ U, Φ y u ^ 2 :=
    (sum_sdiff hEY).symm
  have hgood : ∑ y ∈ Y \ E, ∑ u ∈ U, Φ y u ^ 2 ≤ 3 * (2 ^ d + 2) * C₁ ^ 2 * X' ^ 2 := by
    have hpt : ∀ y ∈ Y \ E, ∀ u ∈ U, Φ y u ^ 2 ≤ C₁ ^ 2 := by
      intro y hy u hu
      have h := hGX H b r ⟨hH1, hH2, hadm⟩ y hy u hu
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    calc ∑ y ∈ Y \ E, ∑ u ∈ U, Φ y u ^ 2 ≤ ∑ _y ∈ Y \ E, ∑ _u ∈ U, C₁ ^ 2 :=
          sum_le_sum fun y hy => sum_le_sum fun u hu => hpt y hy u hu
      _ = ((#(Y \ E) : ℕ) : ℝ) * (#U : ℕ) * C₁ ^ 2 := by simp [sum_const]; ring
      _ ≤ (3 * X') * ((2 ^ d + 2) * X') * C₁ ^ 2 := by
          have hc : ((#(Y \ E) : ℕ) : ℝ) ≤ 3 * X' :=
            le_trans (by exact_mod_cast card_le_card sdiff_subset) hYc
          gcongr
      _ = 3 * (2 ^ d + 2) * C₁ ^ 2 * X' ^ 2 := by ring
  have hexc : ∑ y ∈ E, ∑ u ∈ U, Φ y u ^ 2 ≤ max C 0 * X' ^ 2 :=
    (hEX H b r ⟨hH1, hH2, hadm⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  rw [hsplit]
  linarith

/-- **R7's `hL2` from `SecondMoment`.** Along any choice of valid data `(H(X), b(X), r(X))`,
`X'⁻² ∑_{|y|<X', u ∈ U} Φ² ≤ C` eventually, in exactly the form of the hypothesis `hL2` of
`C3.exceptional_contribution_tendsto_zero`. -/
theorem hL2_of_secondMoment (d k : ℕ) (η : ℝ) (w : ℝ → ℕ) (hSM : SecondMoment d k η w) :
    ∃ C : ℝ, ∀ Hs bs rs : ℝ → ℕ, (∀ᶠ X : ℝ in atTop, Valid d η w X (Hs X) (bs X) (rs X)) →
      ∀ᶠ X : ℝ in atTop, (Xp (w X) X)⁻¹ ^ 2 *
        ∑ p ∈ Ioo (-(⌈Xp (w X) X⌉₊ : ℤ)) ⌈Xp (w X) X⌉₊ ×ˢ uWin (Xp (w X) X) (Ns d (w X) (Hs X)),
          Phi d k (w X) X (Hs X) (bs X) (rs X) p.1 p.2 ^ 2 ≤ C := by
  obtain ⟨C, hC⟩ := hSM
  refine ⟨C, fun Hs bs rs hV => ?_⟩
  filter_upwards [hC, hV, eventually_gt_atTop (0 : ℝ)] with X hX hVX hX0
  have hW0 : (0 : ℝ) < primorial (w X) := by exact_mod_cast HL2a.primorial_pos (w X)
  have hXp : 0 < Xp (w X) X := div_pos hX0 hW0
  have hY : Ioo (-(⌈Xp (w X) X⌉₊ : ℤ)) ⌈Xp (w X) X⌉₊ = yWin (Xp (w X) X) := by
    unfold yWin; rw [Int.natCast_ceil_eq_ceil hXp.le]
  rw [hY, sum_product]
  have h := hX (Hs X) (bs X) (rs X) hVX
  rw [inv_pow, inv_mul_le_iff₀ (by positivity), mul_comm]
  exact h

/-- **The step of l.534, compiled from `SecondMoment` via R7.** Along any choice of valid data,
`X'⁻² ∑_{y ∈ E_w^cont} ∑_{u} |Φ(y,u)| → 0`. -/
theorem exceptional_of_secondMoment (d k : ℕ) (hd : 1 ≤ d) (η : ℝ) (hη : 0 < η) (w : ℝ → ℕ)
    (hw : Tendsto w atTop atTop)
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X)
    (hSM : SecondMoment d k η w) (Hs bs rs : ℝ → ℕ)
    (hV : ∀ᶠ X : ℝ in atTop, Valid d η w X (Hs X) (bs X) (rs X)) :
    Tendsto (fun X => (Xp (w X) X)⁻¹ ^ 2 *
      ∑ p ∈ R15.Ew (w X) X ×ˢ uWin (Xp (w X) X) (Ns d (w X) (Hs X)),
        |Phi d k (w X) X (Hs X) (bs X) (rs X) p.1 p.2|) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hL2_of_secondMoment d k η w hSM
  have hfacts : ∀ᶠ X : ℝ in atTop,
      ((#(uWin (Xp (w X) X) (Ns d (w X) (Hs X))) : ℕ) : ℝ) ≤ (2 ^ d + 2) * Xp (w X) X ∧
        Real.log X ≤ Xp (w X) X := by
    filter_upwards [hV, hWlog, ev_logs η hη 0] with X hVX hWX hlogs
    obtain ⟨hlog, h2, h3⟩ := hlogs
    obtain ⟨-, -, hU, hL⟩ := size_facts d hd η X (w X) (Hs X) hlog h2 h3 hWX hVX.1 hVX.2.1
    exact ⟨hU, hL⟩
  have hXt : Tendsto (fun X => Xp (w X) X) atTop atTop :=
    tendsto_atTop_mono' atTop (hfacts.mono fun X h => h.2) Real.tendsto_log_atTop
  have hwR : Tendsto (fun X => ((w X : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hw
  exact exceptional_contribution_tendsto_zero (fun X => ((w X : ℕ) : ℝ)) (fun X => Xp (w X) X)
    (fun X => uWin (Xp (w X) X) (Ns d (w X) (Hs X)))
    (fun X p => Phi d k (w X) X (Hs X) (bs X) (rs X) p.1 p.2) (2 ^ d + 2) C hwR hXt
    (hfacts.mono fun X h => h.1) (hC Hs bs rs hV)

/-! ## Isolating the sieve input for the exceptional shifts

The classical shape of the missing input: a pointwise upper-bound-sieve bound
`|Φ(y,u)| ≤ g_X(y)` on the exceptional shifts (`g_X(y) = C ∏_{p ∣ y, p > w}(1 + 1/p)^K` for
`y ≠ 0` plus the degenerate `y = 0`, `y = P_i(m) - P_j(m)` terms of l.534), together with the
mean-square bound `∑_{|y|<X'} g_X(y)² ≤ C X'`. These two give `ExcSecondMoment`. -/

/-- Pointwise sieve bound on the exceptional shifts, with majorant `g X y`. -/
def ExcPointwise (d k : ℕ) (η : ℝ) (w : ℝ → ℕ) (g : ℝ → ℤ → ℝ) : Prop :=
  EvU d η w fun X H b r =>
    ∀ y ∈ R15.Ew (w X) X, ∀ u ∈ uWin (Xp (w X) X) (Ns d (w X) H),
      |Phi d k (w X) X H b r y u| ≤ g X y

/-- Mean-square bound for the majorant over `|y| < X'`. -/
def MeanSq (w : ℝ → ℕ) (g : ℝ → ℤ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ X : ℝ in atTop, ∑ y ∈ yWin (Xp (w X) X), g X y ^ 2 ≤ C * Xp (w X) X

/-- `ExcSecondMoment` from a pointwise sieve bound and the mean square of its majorant. -/
theorem excSecondMoment_of (d k : ℕ) (hd : 1 ≤ d) (η : ℝ) (hη : 0 < η) (w : ℝ → ℕ)
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) (g : ℝ → ℤ → ℝ)
    (hP : ExcPointwise d k η w g) (hM : MeanSq w g) : ExcSecondMoment d k η w := by
  classical
  obtain ⟨C, hC⟩ := hM
  refine ⟨(2 ^ d + 2) * max C 0, ?_⟩
  filter_upwards [hP, hC, hWlog, ev_logs η hη 0] with X hPX hCX hWX hlogs
  obtain ⟨hlog, h2, h3⟩ := hlogs
  intro H b r hval
  obtain ⟨hH1, hH2, hadm⟩ := hval
  obtain ⟨hXp1, -, hUc, -⟩ := size_facts d hd η X (w X) H hlog h2 h3 hWX hH1 hH2
  set X' := Xp (w X) X
  set U := uWin X' (Ns d (w X) H)
  set E := R15.Ew (w X) X
  have hEY : E ⊆ yWin X' := Ew_subset_yWin (w X) X (by linarith)
  have hpt : ∀ y ∈ E, ∀ u ∈ U, Phi d k (w X) X H b r y u ^ 2 ≤ g X y ^ 2 := by
    intro y hy u hu
    have h := hPX H b r ⟨hH1, hH2, hadm⟩ y hy u hu
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hmean : ∑ y ∈ E, g X y ^ 2 ≤ max C 0 * X' :=
    (sum_le_sum_of_subset_of_nonneg hEY fun _ _ _ => sq_nonneg _).trans
      (hCX.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)))
  calc ∑ y ∈ E, ∑ u ∈ U, Phi d k (w X) X H b r y u ^ 2
      ≤ ∑ y ∈ E, ∑ _u ∈ U, g X y ^ 2 :=
        sum_le_sum fun y hy => sum_le_sum fun u hu => hpt y hy u hu
    _ = ((#U : ℕ) : ℝ) * ∑ y ∈ E, g X y ^ 2 := by
        rw [mul_sum]; exact sum_congr rfl fun y _ => by simp [sum_const]
    _ ≤ ((2 ^ d + 2) * X') * (max C 0 * X') := by
        have h0 : 0 ≤ ∑ y ∈ E, g X y ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
        exact mul_le_mul hUc hmean h0 (by positivity)
    _ = (2 ^ d + 2) * max C 0 * X' ^ 2 := by ring

end H4P.HL.D.R8
