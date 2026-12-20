import DigitSums.H1.B7TinyCount

/-!
# `cor:large-base-full`(b): the tiny-height node reduced to Bombieri-Vinogradov and digit decay
(E, 20 Dec)

Paper 1 v4.3 (v4.2 l. 2550), proof of `cor:large-base-full`(b): *on `h_{\tilde N} ≤ (log N)^{C₀}`,
denominators `r₀` with `rad(r₀) | W` satisfy `(q, r₀) = 1` and follow from classical
Bombieri-Vinogradov modulo `lcm(q, r₀)`, while `r₀ ∤ r b^∞` forces
`|F̂(h)| ≤ exp(-log N/(36 r² C₀ log log N))`.*

A tiny frequency `h` (height `< T = max(1,(log N)^{C₀})`) is *smooth* when some witness `j ≥ 1`
of its small height (`j + P‖j h/P‖ < T`) has all prime factors dividing `W = rad(br)`, and
*rough* otherwise. Two nodes, both strictly smaller than `Hyp_ModR_TinyHeight`:

* `Hyp_BV_SmoothDenomTwist`: one frequency `ξ` near `c/j` with `j` `W`-smooth and `j + N‖jξ‖ < T`
  has centred discrepancy `O(N (log N)^{-A})` over `q ≤ N^θ`, `(q, W) = 1` (so `(q, j) = 1`).
  Literature: Bombieri-Vinogradov at level `N^θ (log N)^{C₀} < N^{1/2}/(log N)^B` modulo `qj`
  (IK Thm 17.1 for `Λ`; the same theorem for `μ`, `λ` via Vaughan's identity), and partial
  summation in `e(βn)`, `N|β| ≤ T`.
* `Hyp_ModR_TinyRoughDecay`: `|F̂(h)| ≪_A (log N)^{-A}` for every rough tiny `h` and every mod-`r`
  digit function (digit combinatorics: `|F̂(h)| ≤ ∏_m ψ_{b,r}(r h / b^m)`; no arithmetic).

Proved here (no further inputs): the count `#tiny ≤ 2 (T+1)^3` (`B7TinyCount.card_lowHeight_le`) and
the trivial bound `2 N (1+log N)(2+log N)` (`B7TinyCount.sum_maxAPMod_trivial`), which give
`hyp_tiny_of_bv_decay : Hyp_BV_SmoothDenomTwist θ → Hyp_ModR_TinyRoughDecay → Hyp_ModR_TinyHeight θ σ₀`.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace B7TinySplit

open Real Finset
open SpecB7LargeBase B7WireCore B7FourierSplit B7LargeBaseWire B7LowHeightSplit B7TinyCount
open DigitSums.H1.Spec (heightAtLeast dnint)
open scoped Classical

set_option linter.unusedVariables false

/-- Every prime factor of `j` divides `W`. -/
def IsSmoothTo (W j : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ j → p ∣ W

/-- `ξ` has a `W`-smooth witness `j` of height `< T` at scale `M`: `j + M‖jξ‖ < T`. -/
def SmoothWitness (M ξ T : ℝ) (W : ℕ) : Prop :=
  ∃ j : ℕ, 1 ≤ j ∧ IsSmoothTo W j ∧ (j : ℝ) + M * dnint ((j : ℝ) * ξ) < T

/-- Smooth tiny frequencies. -/
noncomputable def tinySmooth (P : ℕ) (σ₀ T : ℝ) (W : ℕ) : Finset ℕ :=
  (tinySet P σ₀ T).filter (fun h => SmoothWitness (P : ℝ) ((h : ℝ) / (P : ℝ)) T W)

/-- Rough tiny frequencies. -/
noncomputable def tinyRough (P : ℕ) (σ₀ T : ℝ) (W : ℕ) : Finset ℕ :=
  (tinySet P σ₀ T).filter (fun h => ¬ SmoothWitness (P : ℝ) ((h : ℝ) / (P : ℝ)) T W)

/-- **Node (literature: Bombieri-Vinogradov modulo `qj`).** See the module docstring. -/
def Hyp_BV_SmoothDenomTwist (θ : ℝ) : Prop :=
  ∀ (f : ArithWeight) (r b : ℕ), 2 ≤ r → 2 * r < b → ∀ (C₀ A : ℝ), 0 < C₀ → 0 < A →
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ ξ : ℝ,
      SmoothWitness (N : ℝ) ξ (thrT N C₀) (rad (b * r)) →
        ∑ q ∈ modSet N θ (rad (b * r)),
          maxAPMod N q (deltaAP (stdWeightVal f) (fun n => SpecB7LargeBase.e (ξ * (n : ℝ)))) ≤
            C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A)

/-- **Node (digit combinatorics: decay at rough tiny frequencies).** See the module docstring. -/
def Hyp_ModR_TinyRoughDecay : Prop :=
  ∀ (r b : ℕ), 2 ≤ r → 2 * r < b → ∀ (C₀ A : ℝ), 0 < C₀ → 0 < A →
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      let L := Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ))
      let P := b ^ L
      ∀ F : ℕ → ℂ, isModRDigitFn b r L F → ∀ h : ℕ, h < P → h ≠ 0 →
        ¬ heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) (thrT N C₀) →
        ¬ SmoothWitness (P : ℝ) ((h : ℝ) / (P : ℝ)) (thrT N C₀) (rad (b * r)) →
          ‖dft P F h‖ ≤ C * (Real.log (N : ℝ)) ^ (-A)

lemma smoothWitness_P_to_N {N P ξ T : ℝ} {W : ℕ} (hN : 0 ≤ N) (hNP : N ≤ P)
    (h : SmoothWitness P ξ T W) : SmoothWitness N ξ T W := by
  obtain ⟨j, hj, hs, hlt⟩ := h
  refine ⟨j, hj, hs, lt_of_le_of_lt ?_ hlt⟩
  have hd : 0 ≤ dnint ((j : ℝ) * ξ) := abs_nonneg _
  nlinarith

/-- `2 (T+1)^3 ≤ 16 κ³ (log N)^{3C₀}` for `T = max(1,(log N)^{C₀})`, `κ = (log 2)^{-C₀}`. -/
lemma count_pow_le {N : ℕ} (hN : 2 ≤ N) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    2 * (thrT N C₀ + 1) ^ 3 ≤
      16 * (((Real.log 2) ^ C₀)⁻¹) ^ 3 * (Real.log (N : ℝ)) ^ (3 * C₀) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hLg2 : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hLg : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hl2 hLg2
  set Lg := Real.log (N : ℝ)
  set κ : ℝ := ((Real.log 2) ^ C₀)⁻¹
  have hκ : 0 < κ := inv_pos.mpr (Real.rpow_pos_of_pos hl2 _)
  have hdiv : (Lg / Real.log 2) ^ C₀ = κ * Lg ^ C₀ := by
    rw [Real.div_rpow hLg.le hl2.le]; simp only [κ]; ring
  have hT : thrT N C₀ ≤ κ * Lg ^ C₀ := by
    rw [← hdiv]
    apply max_le
    · exact Real.one_le_rpow ((one_le_div hl2).mpr hLg2) hC₀.le
    · refine Real.rpow_le_rpow hLg.le ?_ hC₀.le
      rw [le_div_iff₀ hl2]; nlinarith
  have hT1 : 1 ≤ thrT N C₀ := le_max_left _ _
  have hpow : (κ * Lg ^ C₀) ^ 3 = κ ^ 3 * Lg ^ (3 * C₀) := by
    rw [mul_pow, mul_comm (3 : ℝ) C₀, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_mul_natCast hLg.le]
  calc 2 * (thrT N C₀ + 1) ^ 3 ≤ 2 * (2 * thrT N C₀) ^ 3 := by
        have : thrT N C₀ + 1 ≤ 2 * thrT N C₀ := by linarith
        have h0 : 0 ≤ thrT N C₀ + 1 := by linarith
        nlinarith [pow_le_pow_left₀ h0 this 3]
    _ = 16 * (thrT N C₀) ^ 3 := by ring
    _ ≤ 16 * (κ * Lg ^ C₀) ^ 3 := by
        have := pow_le_pow_left₀ (by linarith) hT 3
        linarith
    _ = 16 * κ ^ 3 * Lg ^ (3 * C₀) := by rw [hpow]; ring

/-- **The tiny-height node from Bombieri-Vinogradov and digit decay.** -/
theorem hyp_tiny_of_bv_decay (θ σ₀ : ℝ) (hθ : θ ≤ 1)
    (hBV : Hyp_BV_SmoothDenomTwist θ) (hDec : Hyp_ModR_TinyRoughDecay) :
    Hyp_ModR_TinyHeight θ σ₀ := by
  intro f r b hr hb hcond1 C₀ A₀ hC₀ hA₀
  set A₁ : ℝ := A₀ + 3 * C₀ with hA₁
  set A₂ : ℝ := A₀ + 3 * C₀ + 2 with hA₂
  obtain ⟨Cs, hCs, hS⟩ := hBV f r b hr hb C₀ A₁ hC₀ (by positivity)
  obtain ⟨Cd, hCd, hD⟩ := hDec r b hr hb C₀ A₂ hC₀ (by positivity)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set κ : ℝ := ((Real.log 2) ^ C₀)⁻¹ with hκdef
  have hκ : 0 < κ := inv_pos.mpr (Real.rpow_pos_of_pos hl2 _)
  set μ : ℝ := (1 / Real.log 2 + 1) * (2 / Real.log 2 + 1) with hμdef
  have hμ : 0 < μ := by positivity
  refine ⟨16 * κ ^ 3 * (Cs + 2 * μ * Cd), by positivity, ?_⟩
  intro N hN L P F hF
  have hb2 : 2 ≤ b := by omega
  obtain ⟨hNP, _⟩ := P_bounds hb2 hN
  have hP1 : 1 ≤ P := le_trans (by omega) hNP
  have hPr : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
  have hNr : (0 : ℝ) < (N : ℝ) := by positivity
  have hNPr : (N : ℝ) ≤ (P : ℝ) := by exact_mod_cast hNP
  have hLg2 : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hLg : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hl2 hLg2
  set Lg := Real.log (N : ℝ) with hLgdef
  set T := thrT N C₀ with hTdef
  have hT1 : 1 ≤ T := le_max_left _ _
  set W := rad (b * r)
  set Q := modSet N θ W
  set χ : ℕ → ℕ → ℂ := fun h n => SpecB7LargeBase.e ((h : ℝ) * (n : ℝ) / (P : ℝ)) with hχ
  set X : ℕ → ℝ := fun h => ∑ q ∈ Q, maxAPMod N q (deltaAP (stdWeightVal f) (χ h)) with hX
  have hχξ : ∀ h : ℕ, χ h = fun n : ℕ => SpecB7LargeBase.e (((h : ℝ) / (P : ℝ)) * (n : ℝ)) := by
    intro h; funext n; simp only [hχ]; congr 1; ring
  -- counts
  have hcnt : ((tinySet P σ₀ T).card : ℝ) ≤ 16 * κ ^ 3 * Lg ^ (3 * C₀) := by
    have hsub : tinySet P σ₀ T ⊆ (Finset.range P).filter
        (fun h : ℕ => ¬ heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) T) := by
      intro h hh
      simp only [tinySet, lowNZ, Finset.mem_filter] at hh
      exact Finset.mem_filter.mpr ⟨hh.1.1, hh.2⟩
    calc ((tinySet P σ₀ T).card : ℝ)
        ≤ (((Finset.range P).filter
            (fun h : ℕ => ¬ heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) T)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ 2 * (T + 1) ^ 3 := card_lowHeight_le hP1 hT1
      _ ≤ 16 * κ ^ 3 * Lg ^ (3 * C₀) := count_pow_le hN hC₀
  -- split
  have hsplit : fourierPart P F (tinySet P σ₀ T) = fun n =>
      fourierPart P F (tinySmooth P σ₀ T W) n + fourierPart P F (tinyRough P σ₀ T W) n := by
    funext n
    simp only [fourierPart, tinySmooth, tinyRough]
    rw [Finset.sum_filter_add_sum_filter_not]
  -- smooth part
  have hsm : ∑ q ∈ Q, maxAPMod N q (deltaAP (stdWeightVal f)
      (fourierPart P F (tinySmooth P σ₀ T W))) ≤
        16 * κ ^ 3 * Cs * (N : ℝ) * Lg ^ (-A₀) := by
    have h1 := sum_maxAPMod_delta_fourier_le (tinySmooth P σ₀ T W) Q N (stdWeightVal f)
      (fun h => dft P F h) χ
    have hper : ∀ h ∈ tinySmooth P σ₀ T W, ‖dft P F h‖ * X h ≤ Cs * (N : ℝ) * Lg ^ (-A₁) := by
      intro h hh
      have hw : SmoothWitness (P : ℝ) ((h : ℝ) / (P : ℝ)) T W := (Finset.mem_filter.mp hh).2
      have hXh : X h ≤ Cs * (N : ℝ) * Lg ^ (-A₁) := by
        simp only [hX]; rw [hχξ h]
        exact hS N hN _ (smoothWitness_P_to_N hNr.le hNPr hw)
      have hd1 : ‖dft P F h‖ ≤ 1 := dft_norm_le_one hP1 F hF.1 h
      have hX0 : 0 ≤ X h := Finset.sum_nonneg fun q _ => maxAPMod_nonneg N q _
      calc ‖dft P F h‖ * X h ≤ 1 * X h := mul_le_mul_of_nonneg_right hd1 hX0
        _ ≤ Cs * (N : ℝ) * Lg ^ (-A₁) := by linarith
    have hcs : ((tinySmooth P σ₀ T W).card : ℝ) ≤ ((tinySet P σ₀ T).card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    calc _ ≤ ∑ h ∈ tinySmooth P σ₀ T W, ‖dft P F h‖ * X h := h1
      _ ≤ ∑ h ∈ tinySmooth P σ₀ T W, Cs * (N : ℝ) * Lg ^ (-A₁) := Finset.sum_le_sum hper
      _ = ((tinySmooth P σ₀ T W).card : ℝ) * (Cs * (N : ℝ) * Lg ^ (-A₁)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (16 * κ ^ 3 * Lg ^ (3 * C₀)) * (Cs * (N : ℝ) * Lg ^ (-A₁)) :=
          mul_le_mul_of_nonneg_right (hcs.trans hcnt) (by positivity)
      _ = 16 * κ ^ 3 * Cs * (N : ℝ) * (Lg ^ (3 * C₀) * Lg ^ (-A₁)) := by ring
      _ = 16 * κ ^ 3 * Cs * (N : ℝ) * Lg ^ (-A₀) := by
          rw [← Real.rpow_add hLg, hA₁]; congr 2; ring
  -- rough part
  have hro : ∑ q ∈ Q, maxAPMod N q (deltaAP (stdWeightVal f)
      (fourierPart P F (tinyRough P σ₀ T W))) ≤
        16 * κ ^ 3 * (2 * μ * Cd) * (N : ℝ) * Lg ^ (-A₀) := by
    have h1 := sum_maxAPMod_delta_fourier_le (tinyRough P σ₀ T W) Q N (stdWeightVal f)
      (fun h => dft P F h) χ
    have htriv : ∀ h, X h ≤ 2 * (N : ℝ) * (1 + Lg) * (2 + Lg) := by
      intro h
      exact sum_maxAPMod_trivial f (χ h) (fun n => by simp only [hχ]; rw [norm_spec_e]) hN hθ W
    have hmu : (1 + Lg) * (2 + Lg) ≤ μ * Lg ^ (2 : ℝ) := by
      have hr1 : 1 ≤ Lg / Real.log 2 := (one_le_div hl2).mpr hLg2
      have e1 : 1 + Lg ≤ (1 / Real.log 2 + 1) * Lg := by
        have : (1 / Real.log 2) * Lg = Lg / Real.log 2 := by ring
        nlinarith
      have e2 : 2 + Lg ≤ (2 / Real.log 2 + 1) * Lg := by
        have : (2 / Real.log 2) * Lg = 2 * (Lg / Real.log 2) := by ring
        nlinarith
      rw [Real.rpow_two]
      calc (1 + Lg) * (2 + Lg) ≤ ((1 / Real.log 2 + 1) * Lg) * ((2 / Real.log 2 + 1) * Lg) :=
            mul_le_mul e1 e2 (by linarith) (by positivity)
        _ = μ * Lg ^ 2 := by simp only [hμdef]; ring
    have hper : ∀ h ∈ tinyRough P σ₀ T W, ‖dft P F h‖ * X h ≤
        Cd * Lg ^ (-A₂) * (2 * (N : ℝ) * (μ * Lg ^ (2 : ℝ))) := by
      intro h hh
      have hh' := Finset.mem_filter.mp hh
      simp only [tinySet, lowNZ, Finset.mem_filter, Finset.mem_range] at hh'
      obtain ⟨⟨⟨hhP, hh0, _⟩, hlowT⟩, hrough⟩ := hh'
      have hd := hD N hN F hF h hhP hh0 hlowT hrough
      have hX0 : 0 ≤ X h := Finset.sum_nonneg fun q _ => maxAPMod_nonneg N q _
      have hXb : X h ≤ 2 * (N : ℝ) * (μ * Lg ^ (2 : ℝ)) := by
        have := htriv h
        have h2 : 2 * (N : ℝ) * (1 + Lg) * (2 + Lg) = 2 * (N : ℝ) * ((1 + Lg) * (2 + Lg)) := by ring
        rw [h2] at this
        exact this.trans (mul_le_mul_of_nonneg_left hmu (by positivity))
      exact mul_le_mul hd hXb hX0 (by positivity)
    have hcr : ((tinyRough P σ₀ T W).card : ℝ) ≤ ((tinySet P σ₀ T).card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    calc _ ≤ ∑ h ∈ tinyRough P σ₀ T W, ‖dft P F h‖ * X h := h1
      _ ≤ ∑ h ∈ tinyRough P σ₀ T W, Cd * Lg ^ (-A₂) * (2 * (N : ℝ) * (μ * Lg ^ (2 : ℝ))) :=
          Finset.sum_le_sum hper
      _ = ((tinyRough P σ₀ T W).card : ℝ) * (Cd * Lg ^ (-A₂) * (2 * (N : ℝ) * (μ * Lg ^ (2 : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (16 * κ ^ 3 * Lg ^ (3 * C₀)) *
            (Cd * Lg ^ (-A₂) * (2 * (N : ℝ) * (μ * Lg ^ (2 : ℝ)))) :=
          mul_le_mul_of_nonneg_right (hcr.trans hcnt) (by positivity)
      _ = 16 * κ ^ 3 * (2 * μ * Cd) * (N : ℝ) * (Lg ^ (3 * C₀) * Lg ^ (-A₂) * Lg ^ (2 : ℝ)) := by
          ring
      _ = 16 * κ ^ 3 * (2 * μ * Cd) * (N : ℝ) * Lg ^ (-A₀) := by
          rw [← Real.rpow_add hLg, ← Real.rpow_add hLg, hA₂]; congr 2; ring
  -- assemble
  rw [hsplit]
  calc ∑ q ∈ Q, maxAPMod N q (deltaAP (stdWeightVal f) (fun n =>
        fourierPart P F (tinySmooth P σ₀ T W) n + fourierPart P F (tinyRough P σ₀ T W) n))
      ≤ ∑ q ∈ Q, (maxAPMod N q (deltaAP (stdWeightVal f) (fourierPart P F (tinySmooth P σ₀ T W))) +
          maxAPMod N q (deltaAP (stdWeightVal f) (fourierPart P F (tinyRough P σ₀ T W)))) :=
        Finset.sum_le_sum fun q _ => maxAPMod_deltaAP_add_le N q _ _ _
    _ = _ := Finset.sum_add_distrib
    _ ≤ 16 * κ ^ 3 * Cs * (N : ℝ) * Lg ^ (-A₀) +
          16 * κ ^ 3 * (2 * μ * Cd) * (N : ℝ) * Lg ^ (-A₀) := add_le_add hsm hro
    _ = 16 * κ ^ 3 * (Cs + 2 * μ * Cd) * (N : ℝ) * Lg ^ (-A₀) := by ring

/-- **`cor:large-base-full`(b), frozen Spec 7**, from Weil-Kloosterman, Bombieri-Vinogradov
(unit weight, `Pub_BombieriVinogradov`), Bombieri-Vinogradov twisted by `W`-smooth denominators
(`Hyp_BV_SmoothDenomTwist`), digit decay at rough tiny frequencies (`Hyp_ModR_TinyRoughDecay`),
one medium-height frequency (`Hyp_ExpSumAP_MidHeight`) and the band `ℓ¹` bound
(`Hyp_ModR_BandL1`). -/
theorem spec7_frozen_of_weil_bv_four_nodes
    (hW : DigitSums.H1.RedM.WeilKloosterman)
    (hBV : Pub_BombieriVinogradov)
    (θ ε σ₀ : ℝ) (hθ : 1 / 3 < θ ∧ θ < 4 / 9)
    (hε : 0 < ε ∧ ε < min (4 / 9 - θ) (1 / 10))
    (hσ₀ : 0 < σ₀ ∧ σ₀ < 1 / 2)
    (hBVt : Hyp_BV_SmoothDenomTwist θ) (hDec : Hyp_ModR_TinyRoughDecay)
    (hMid : Hyp_ExpSumAP_MidHeight θ σ₀) (hL1 : Hyp_ModR_BandL1 σ₀) :
    ∃ (δ_star : ℝ) (hδ : 0 < δ_star ∧ δ_star ≤ 1 / 20),
      ∀ (f : ArithWeight) (r b : ℕ) (hr : 2 ≤ r) (hb : 2 * r < b)
        (hcond1 : 2 * Real.log ((r : ℝ) * (5 + Real.log (b : ℝ))) / Real.log (b : ℝ) < 1 / 20)
        (hcond2 : ((1 / 2) * Real.log (r : ℝ) + Real.log (Mp b 1)) / Real.log (b : ℝ) < (1 / 2) * δ_star)
        (A₀ : ℝ) (hA₀ : 0 < A₀),
        Spec_cor_large_base_full_b stdWeightVal f r b hr hb θ ε δ_star A₀
          hθ hε hδ hcond1 hcond2 hA₀ :=
  spec7_frozen_of_weil_bv_split hW hBV θ ε σ₀ hθ hε hσ₀
    (hyp_tiny_of_bv_decay θ σ₀ (by linarith [hθ.2]) hBVt hDec) hMid hL1

end B7TinySplit

#print axioms B7TinySplit.hyp_tiny_of_bv_decay
#print axioms B7TinySplit.spec7_frozen_of_weil_bv_four_nodes
