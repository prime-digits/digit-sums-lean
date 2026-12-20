import DigitSums.H1.B7FrozenSpec7

/-!
# `cor:large-base-full`(b): the low-height node split into tiny and medium heights (E, 20 Dec)

Paper 1 v4.3 (v4.2 lines 2524-2552), proof of `cor:large-base-full`(b), second paragraph:
the nonzero frequencies of height `h_{\tilde N} ≤ N^{σ₂}` are split at `(log N)^{C₀}`.

* `h ≤ (log N)^{C₀}`: Bombieri-Vinogradov modulo `lcm(q, r₀)` for `rad(r₀) | W`, and the decay
  `|F̂(h)| ≤ exp(-log N/(36 r² C₀ log log N))` otherwise. This stays one node,
  `Hyp_ModR_TinyHeight`, now on polylogarithmic heights only (it was `≤ N^{σ₀}`).
* `(log N)^{C₀} < h ≤ N^{σ₂}`: on each dyadic band `R < h ≤ 2R` the paper uses two separate facts,
  (1) the digit `ℓ¹` bound `∑_{h ∈ H_R} |F̂(h)| ≪_{b,r} (log N) R^{2 log(r(5+log b))/log b}`
  (`Hyp_ModR_BandL1`, digit combinatorics, no arithmetic), and
  (2) for one frequency `ξ` of height `R`, the unit-mean, Type I and Type II estimates save `R^{-1/10}`
  on the centred progression discrepancy of `f(n) e(ξ n)` (`Hyp_ExpSumAP_MidHeight`;
  Vaughan's identity and the hybrid multiplicative large sieve).
  The condition `2 log(r(5+log b))/log b < 1/20` then makes the dyadic sum converge, and the
  choice `C₀ = 20(A₀ + B + B₁)` turns the band sum into `N (log N)^{-A₀}`.

This file proves that combination: `hyp_lowHeight_modR_of_split` derives `Hyp_LowHeight_ModR θ σ₀`
from the three nodes, and `spec7_frozen_of_weil_bv_split` derives the frozen Spec 7 from
Weil-Kloosterman, Bombieri-Vinogradov and the three nodes. Each node is strictly smaller than
`Hyp_LowHeight_ModR`: the tiny node covers heights `≤ max(1,(log N)^{C₀})` only; the two medium
nodes are a statement about `F̂` alone and a statement about one additive character alone.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace B7LowHeightSplit

open Real Complex Finset
open SpecB7LargeBase B7WireCore B7FourierSplit B7LargeBaseWire
open DigitSums.H1.Spec (heightAtLeast dnint)
open scoped Classical

set_option linter.unusedVariables false

/-! ### Frequency sets and Fourier parts -/

/-- The nonzero low-height frequencies of `Hyp_LowHeight_ModR` (same expression). -/
noncomputable def lowNZ (P : ℕ) (σ₀ : ℝ) : Finset ℕ :=
  (Finset.range P).filter
    (fun (h : ℕ) => h ≠ 0 ∧ ¬ heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) ((P : ℝ) ^ σ₀))

/-- Tiny heights: low and nonzero, of height `< T`. -/
noncomputable def tinySet (P : ℕ) (σ₀ T : ℝ) : Finset ℕ :=
  (lowNZ P σ₀).filter (fun h => ¬ heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) T)

/-- Medium heights: low and nonzero, of height `≥ T`. -/
noncomputable def midSet (P : ℕ) (σ₀ T : ℝ) : Finset ℕ :=
  (lowNZ P σ₀).filter (fun h => heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) T)

/-- Dyadic band `R ≤ h_P(h/P) < 2R` of nonzero frequencies. -/
noncomputable def bandSet (P : ℕ) (R : ℝ) : Finset ℕ :=
  (Finset.range P).filter (fun h => h ≠ 0 ∧ heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) R ∧
    ¬ heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) (2 * R))

/-- The part of the DFT expansion of `F` supported on the frequency set `H`. -/
noncomputable def fourierPart (P : ℕ) (F : ℕ → ℂ) (H : Finset ℕ) (n : ℕ) : ℂ :=
  ∑ h ∈ H, dft P F h * SpecB7LargeBase.e ((h : ℝ) * (n : ℝ) / (P : ℝ))

/-- The threshold `max(1, (log N)^{C₀})`. -/
noncomputable def thrT (N : ℕ) (C₀ : ℝ) : ℝ := max 1 ((Real.log (N : ℝ)) ^ C₀)

/-- Moduli `q ≤ N^θ` coprime to `W`. -/
noncomputable def modSet (N : ℕ) (θ : ℝ) (W : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ))).filter (fun q => Nat.Coprime q W)

/-! ### The three nodes -/

/-- **Node (tiny heights).** The nonzero frequencies of height `< max(1,(log N)^{C₀})` (and below
`P^{σ₀}`) of any mod-`r` digit function contribute `O(N (log N)^{-A₀})`, for every `C₀ > 0`.
Paper: Bombieri-Vinogradov modulo `lcm(q, r₀)` when `rad(r₀) | W`, and the decay
`|F̂(h)| ≤ exp(-log N/(36 r² C₀ log log N))` when `r₀ ∤ r b^∞`. -/
def Hyp_ModR_TinyHeight (θ σ₀ : ℝ) : Prop :=
  ∀ (f : ArithWeight) (r b : ℕ), 2 ≤ r → 2 * r < b →
    2 * Real.log ((r : ℝ) * (5 + Real.log (b : ℝ))) / Real.log (b : ℝ) < 1 / 20 →
    ∀ (C₀ A₀ : ℝ), 0 < C₀ → 0 < A₀ →
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
        let L := Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ))
        let P := b ^ L
        ∀ F : ℕ → ℂ, isModRDigitFn b r L F →
          ∑ q ∈ modSet N θ (rad (b * r)),
            maxAPMod N q (deltaAP (stdWeightVal f) (fourierPart P F (tinySet P σ₀ (thrT N C₀)))) ≤
              C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀)

/-- **Node (one frequency of medium height).** For `ξ` with `R ≤ h_N(ξ) < b N^{σ₀}` the centred
progression discrepancy of `f(n) e(ξ n)`, summed over `q ≤ N^θ` coprime to `rad(br)`, is
`O(N (log N)^B R^{-1/10})`. Paper: unit-mean term and Type I save `R^{-1/4}`, Type II saves
`R^{-1/10}` (Vaughan's identity; hybrid multiplicative large sieve over `(χ* mod q₁, ψ mod r₀', t)`).
It is the paper's claim for `σ₀ ≤ σ₂ = min(ε/4, (1-2θ)/6)`. -/
def Hyp_ExpSumAP_MidHeight (θ σ₀ : ℝ) : Prop :=
  ∀ (f : ArithWeight) (r b : ℕ), 2 ≤ r → 2 * r < b →
    ∃ B C : ℝ, 0 ≤ B ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ ξ R : ℝ, 1 ≤ R →
      heightAtLeast (N : ℝ) ξ R → ¬ heightAtLeast (N : ℝ) ξ ((b : ℝ) * (N : ℝ) ^ σ₀) →
        ∑ q ∈ modSet N θ (rad (b * r)),
          maxAPMod N q (deltaAP (stdWeightVal f) (fun n => SpecB7LargeBase.e (ξ * (n : ℝ)))) ≤
            C * (N : ℝ) * (Real.log (N : ℝ)) ^ B * R ^ (-(1 / 10 : ℝ))

/-- **Node (digit `ℓ¹` bound on a dyadic height band).** For every mod-`r` digit function, the
`ℓ¹` mass of `F̂` on the band `R ≤ h_P < 2R` (`R ≤ P^{σ₀}`) is
`O((log N)^{B₁} R^{2 log(r(5+log b))/log b})`. Paper: discretize the top `2λ` digits at mesh
`b^{-2λ}`, sum the bottom `m₀` digits; `|F̂(h)| ≤ ∏ ψ_{b,r}(r h / b^m)`. No arithmetic input. -/
def Hyp_ModR_BandL1 (σ₀ : ℝ) : Prop :=
  ∀ (r b : ℕ), 2 ≤ r → 2 * r < b →
    ∃ B₁ C : ℝ, 0 ≤ B₁ ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      let L := Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ))
      let P := b ^ L
      ∀ F : ℕ → ℂ, isModRDigitFn b r L F → ∀ R : ℝ, 1 ≤ R → R ≤ (P : ℝ) ^ σ₀ →
        ∑ h ∈ bandSet P R, ‖dft P F h‖ ≤
          C * (Real.log (N : ℝ)) ^ B₁ *
            R ^ (2 * Real.log ((r : ℝ) * (5 + Real.log (b : ℝ))) / Real.log (b : ℝ))

/-! ### Height lemmas -/

lemma hal_anti {N ξ T T' : ℝ} (h : heightAtLeast N ξ T) (hT : T' ≤ T) :
    heightAtLeast N ξ T' := fun j hj => le_trans hT (h j hj)

lemma hal_one {N ξ : ℝ} (hN : 0 ≤ N) : heightAtLeast N ξ 1 := by
  intro j hj
  have h1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have h2 : 0 ≤ N * dnint ((j : ℝ) * ξ) := mul_nonneg hN (abs_nonneg _)
  linarith

lemma hal_P_to_N {N P ξ T : ℝ} (hN : 0 ≤ N) (hP : 0 < P) (hNP : N ≤ P)
    (h : heightAtLeast P ξ T) : heightAtLeast N ξ (T * (N / P)) := by
  intro j hj
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hd : 0 ≤ dnint ((j : ℝ) * ξ) := abs_nonneg _
  have hr0 : 0 ≤ N / P := div_nonneg hN hP.le
  have hr1 : N / P ≤ 1 := (div_le_one hP).mpr hNP
  have h1 := h j hj
  calc T * (N / P) ≤ ((j : ℝ) + P * dnint ((j : ℝ) * ξ)) * (N / P) :=
        mul_le_mul_of_nonneg_right h1 hr0
    _ = (j : ℝ) * (N / P) + N * dnint ((j : ℝ) * ξ) := by field_simp
    _ ≤ (j : ℝ) * 1 + N * dnint ((j : ℝ) * ξ) := by gcongr
    _ = (j : ℝ) + N * dnint ((j : ℝ) * ξ) := by ring

lemma hal_N_to_P {N P ξ T : ℝ} (hNP : N ≤ P) (h : heightAtLeast N ξ T) :
    heightAtLeast P ξ T := by
  intro j hj
  have hd : 0 ≤ dnint ((j : ℝ) * ξ) := abs_nonneg _
  have := h j hj
  nlinarith

/-- `N ≤ b^L < b N` for `L = ⌈log N / log b⌉`. -/
lemma P_bounds {b N : ℕ} (hb : 2 ≤ b) (hN : 2 ≤ N) :
    N ≤ b ^ Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ)) ∧
      ((b ^ Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ)) : ℕ) : ℝ) ≤ (b : ℝ) * (N : ℝ) := by
  set L := Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ))
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt1
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
  have hPexp : ((b ^ L : ℕ) : ℝ) = Real.exp (Real.log (b : ℝ) * (L : ℝ)) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos hbpos]
  have hlogN0 : 0 ≤ Real.log (N : ℝ) / Real.log (b : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) hlogb.le
  constructor
  · have h1 : Real.log (N : ℝ) ≤ (L : ℝ) * Real.log (b : ℝ) :=
      (div_le_iff₀ hlogb).mp (Nat.le_ceil _)
    have h2 : (N : ℝ) ≤ ((b ^ L : ℕ) : ℝ) := by
      rw [hPexp]
      calc (N : ℝ) = Real.exp (Real.log (N : ℝ)) := (Real.exp_log hNpos).symm
        _ ≤ Real.exp (Real.log (b : ℝ) * (L : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    exact_mod_cast h2
  · have h1 : (L : ℝ) < Real.log (N : ℝ) / Real.log (b : ℝ) + 1 := Nat.ceil_lt_add_one hlogN0
    have h2 : Real.log (b : ℝ) * (L : ℝ) < Real.log (N : ℝ) + Real.log (b : ℝ) := by
      have := mul_lt_mul_of_pos_left h1 hlogb
      rw [mul_add, mul_div_cancel₀ _ hlogb.ne', mul_one] at this
      linarith
    rw [hPexp]
    calc Real.exp (Real.log (b : ℝ) * (L : ℝ)) ≤ Real.exp (Real.log (N : ℝ) + Real.log (b : ℝ)) :=
          Real.exp_le_exp.mpr h2.le
      _ = (b : ℝ) * (N : ℝ) := by rw [Real.exp_add, Real.exp_log hNpos, Real.exp_log hbpos]; ring

/-! ### Linearity of the centred discrepancy -/

lemma deltaAP_fsum {ι : Type*} (s : Finset ι) (f : ℕ → ℝ) (c : ι → ℂ) (χ : ι → ℕ → ℂ)
    (y q a : ℕ) :
    deltaAP f (fun n => ∑ i ∈ s, c i * χ i n) y q a = ∑ i ∈ s, c i * deltaAP f (χ i) y q a := by
  unfold deltaAP
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring

lemma sum_maxAPMod_delta_fourier_le {ι : Type*} (s : Finset ι) (Q : Finset ℕ) (N : ℕ)
    (f : ℕ → ℝ) (c : ι → ℂ) (χ : ι → ℕ → ℂ) :
    ∑ q ∈ Q, maxAPMod N q (deltaAP f (fun n => ∑ i ∈ s, c i * χ i n)) ≤
      ∑ i ∈ s, ‖c i‖ * ∑ q ∈ Q, maxAPMod N q (deltaAP f (χ i)) := by
  have hEq : ∀ q ∈ Q, maxAPMod N q (deltaAP f (fun n => ∑ i ∈ s, c i * χ i n)) =
      maxAPMod N q (fun y q a => ∑ i ∈ s, c i * deltaAP f (χ i) y q a) := by
    intro q _
    congr 1
    funext y q' a
    exact deltaAP_fsum s f c χ y q' a
  calc ∑ q ∈ Q, maxAPMod N q (deltaAP f (fun n => ∑ i ∈ s, c i * χ i n))
      = ∑ q ∈ Q, maxAPMod N q (fun y q a => ∑ i ∈ s, c i * deltaAP f (χ i) y q a) :=
        Finset.sum_congr rfl hEq
    _ ≤ ∑ q ∈ Q, ∑ i ∈ s, maxAPMod N q (fun y q a => c i * deltaAP f (χ i) y q a) :=
        Finset.sum_le_sum fun q _ =>
          maxAPMod_sum_le s N q (fun i y q a => c i * deltaAP f (χ i) y q a)
    _ ≤ ∑ q ∈ Q, ∑ i ∈ s, ‖c i‖ * maxAPMod N q (deltaAP f (χ i)) :=
        Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun i _ =>
          maxAPMod_smul_le N q (c i) (deltaAP f (χ i))
    _ = ∑ i ∈ s, ∑ q ∈ Q, ‖c i‖ * maxAPMod N q (deltaAP f (χ i)) := Finset.sum_comm
    _ = ∑ i ∈ s, ‖c i‖ * ∑ q ∈ Q, maxAPMod N q (deltaAP f (χ i)) := by
        refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]

lemma maxAPMod_deltaAP_add_le (N q : ℕ) (f : ℕ → ℝ) (G₁ G₂ : ℕ → ℂ) :
    maxAPMod N q (deltaAP f (fun n => G₁ n + G₂ n)) ≤
      maxAPMod N q (deltaAP f G₁) + maxAPMod N q (deltaAP f G₂) := by
  have : deltaAP f (fun n => G₁ n + G₂ n) =
      fun y q a => deltaAP f G₁ y q a + deltaAP f G₂ y q a := by
    funext y q a; exact deltaAP_add f G₁ G₂ y q a
  rw [this]
  exact maxAPMod_add_le N q _ _

/-! ### Dyadic decomposition of the medium heights -/

/-- Every medium-height frequency lies in a dyadic band `2^k T ≤ h_P < 2^{k+1} T` with `k < P`. -/
lemma exists_band {P : ℕ} {σ₀ T : ℝ} (hP : 1 ≤ P) (hσ₀ : 0 < σ₀ ∧ σ₀ ≤ 1) (hT : 1 ≤ T)
    {h : ℕ} (hh : h ∈ midSet P σ₀ T) :
    ∃ k ∈ Finset.range P, h ∈ bandSet P ((2 : ℝ) ^ k * T) := by
  simp only [midSet, lowNZ, Finset.mem_filter, Finset.mem_range] at hh
  obtain ⟨⟨hhP, hh0, hlow⟩, hmid⟩ := hh
  set ξ : ℝ := (h : ℝ) / (P : ℝ)
  have hPr : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  -- at `k = P - 1` the band's upper end `2^P T ≥ P ≥ P^{σ₀}` already fails
  have hex : ∃ k : ℕ, ¬ heightAtLeast (P : ℝ) ξ ((2 : ℝ) ^ (k + 1) * T) := by
    refine ⟨P - 1, fun hc => hlow (hal_anti hc ?_)⟩
    have h1 : (P : ℝ) ^ σ₀ ≤ (P : ℝ) := by
      calc (P : ℝ) ^ σ₀ ≤ (P : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hPr hσ₀.2
        _ = (P : ℝ) := Real.rpow_one _
    have h2 : (P : ℝ) ≤ (2 : ℝ) ^ (P - 1 + 1) := by
      rw [Nat.sub_add_cancel hP]
      exact_mod_cast (Nat.lt_two_pow_self).le
    have h3 : (2 : ℝ) ^ (P - 1 + 1) ≤ (2 : ℝ) ^ (P - 1 + 1) * T :=
      le_mul_of_one_le_right (by positivity) hT
    linarith
  classical
  let k := Nat.find hex
  have hk : ¬ heightAtLeast (P : ℝ) ξ ((2 : ℝ) ^ (k + 1) * T) := Nat.find_spec hex
  have hklo : heightAtLeast (P : ℝ) ξ ((2 : ℝ) ^ k * T) := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0, pow_zero, one_mul]; exact hmid
    · have hmin := Nat.find_min hex (show k - 1 < k by omega)
      rw [not_not, Nat.sub_add_cancel hkpos] at hmin
      exact hmin
  have hkP : k < P := by
    by_contra hcon
    push Not at hcon
    have hmin := Nat.find_min' hex (show ¬ heightAtLeast (P : ℝ) ξ ((2 : ℝ) ^ (P - 1 + 1) * T) from by
      intro hc
      apply hlow
      refine hal_anti hc ?_
      have h1 : (P : ℝ) ^ σ₀ ≤ (P : ℝ) := by
        calc (P : ℝ) ^ σ₀ ≤ (P : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hPr hσ₀.2
          _ = (P : ℝ) := Real.rpow_one _
      have h2 : (P : ℝ) ≤ (2 : ℝ) ^ (P - 1 + 1) := by
        rw [Nat.sub_add_cancel hP]
        exact_mod_cast (Nat.lt_two_pow_self).le
      have h3 : (2 : ℝ) ^ (P - 1 + 1) ≤ (2 : ℝ) ^ (P - 1 + 1) * T :=
        le_mul_of_one_le_right (by positivity) hT
      linarith)
    omega
  refine ⟨k, Finset.mem_range.mpr hkP, ?_⟩
  simp only [bandSet, Finset.mem_filter, Finset.mem_range]
  refine ⟨hhP, hh0, hklo, ?_⟩
  rw [show (2 : ℝ) * ((2 : ℝ) ^ k * T) = (2 : ℝ) ^ (k + 1) * T by ring]
  exact hk

/-- A nonnegative sum over the medium heights is at most the sum over the `P` dyadic bands. -/
lemma sum_mid_le_sum_bands {P : ℕ} {σ₀ T : ℝ} (hP : 1 ≤ P) (hσ₀ : 0 < σ₀ ∧ σ₀ ≤ 1) (hT : 1 ≤ T)
    (g : ℕ → ℝ) (hg : ∀ h, 0 ≤ g h) :
    ∑ h ∈ midSet P σ₀ T, g h ≤
      ∑ k ∈ Finset.range P, ∑ h ∈ (midSet P σ₀ T).filter
        (fun h => h ∈ bandSet P ((2 : ℝ) ^ k * T)), g h := by
  have hswap : ∑ k ∈ Finset.range P, ∑ h ∈ (midSet P σ₀ T).filter
        (fun h => h ∈ bandSet P ((2 : ℝ) ^ k * T)), g h =
      ∑ h ∈ midSet P σ₀ T, ∑ k ∈ Finset.range P,
        (if h ∈ bandSet P ((2 : ℝ) ^ k * T) then g h else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_filter]
  rw [hswap]
  refine Finset.sum_le_sum fun h hh => ?_
  obtain ⟨k, hk, hband⟩ := exists_band hP hσ₀ hT hh
  have hnn : ∀ k' ∈ Finset.range P,
      0 ≤ (if h ∈ bandSet P ((2 : ℝ) ^ k' * T) then g h else 0) := by
    intro k' _; split_ifs
    · exact hg h
    · exact le_rfl
  have := Finset.single_le_sum hnn hk
  simp only [hband, ite_true] at this
  exact this

/-! ### The medium-height bound -/

/-- **Medium heights.** From the one-frequency bound (at height scale `N`) and the band `ℓ¹` bound,
the medium-height part is `O(N (log N)^{B+B₁} T^{-1/20})`. -/
theorem mid_part_bound {f : ℕ → ℝ} {b : ℕ} (hb : 2 ≤ b) {σ₀ : ℝ} (hσ₀ : 0 < σ₀ ∧ σ₀ ≤ 1)
    {B Cm B₁ C₁ β : ℝ} (hβ : β ≤ 1 / 20) (hCm : 0 < Cm) (hC₁ : 0 < C₁)
    {N P : ℕ} (hN : 2 ≤ N) (hNP : N ≤ P) (hPN : (P : ℝ) ≤ (b : ℝ) * (N : ℝ))
    (Q : Finset ℕ) (F : ℕ → ℂ) {T : ℝ} (hT : 1 ≤ T)
    (hMid : ∀ ξ R : ℝ, 1 ≤ R → heightAtLeast (N : ℝ) ξ R →
      ¬ heightAtLeast (N : ℝ) ξ ((b : ℝ) * (N : ℝ) ^ σ₀) →
        ∑ q ∈ Q, maxAPMod N q (deltaAP f (fun n => SpecB7LargeBase.e (ξ * (n : ℝ)))) ≤
          Cm * (N : ℝ) * (Real.log (N : ℝ)) ^ B * R ^ (-(1 / 10 : ℝ)))
    (hL1 : ∀ R : ℝ, 1 ≤ R → R ≤ (P : ℝ) ^ σ₀ →
      ∑ h ∈ bandSet P R, ‖dft P F h‖ ≤ C₁ * (Real.log (N : ℝ)) ^ B₁ * R ^ β) :
    ∑ q ∈ Q, maxAPMod N q (deltaAP f (fourierPart P F (midSet P σ₀ T))) ≤
      (C₁ * Cm * (b : ℝ) ^ (1 / 10 : ℝ) * (1 - (2 : ℝ) ^ (-(1 / 20 : ℝ)))⁻¹) *
        (N : ℝ) * (Real.log (N : ℝ)) ^ (B + B₁) * T ^ (-(1 / 20 : ℝ)) := by
  have hP1 : 1 ≤ P := le_trans (by omega) hNP
  have hNr : (0 : ℝ) < (N : ℝ) := by positivity
  have hPr : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
  have hNPr : (N : ℝ) ≤ (P : ℝ) := by exact_mod_cast hNP
  have hbr : (0 : ℝ) < (b : ℝ) := by positivity
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  set χ : ℕ → ℕ → ℂ := fun h n => SpecB7LargeBase.e ((h : ℝ) * (n : ℝ) / (P : ℝ)) with hχ
  -- per-frequency bound `X h`
  set X : ℕ → ℝ := fun h => ∑ q ∈ Q, maxAPMod N q (deltaAP f (χ h)) with hX
  have hX0 : ∀ h, 0 ≤ X h := fun h => Finset.sum_nonneg fun q _ => maxAPMod_nonneg N q _
  have step1 : ∑ q ∈ Q, maxAPMod N q (deltaAP f (fourierPart P F (midSet P σ₀ T))) ≤
      ∑ h ∈ midSet P σ₀ T, ‖dft P F h‖ * X h :=
    sum_maxAPMod_delta_fourier_le (midSet P σ₀ T) Q N f (fun h => dft P F h) χ
  have step2 := sum_mid_le_sum_bands hP1 hσ₀ hT (fun h => ‖dft P F h‖ * X h)
    (fun h => mul_nonneg (norm_nonneg _) (hX0 h))
  set ρ : ℝ := (2 : ℝ) ^ (-(1 / 20 : ℝ)) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  set K : ℝ := C₁ * Cm * (b : ℝ) ^ (1 / 10 : ℝ) with hK
  have hK0 : 0 ≤ K := by positivity
  set Y : ℝ := (N : ℝ) * (Real.log (N : ℝ)) ^ (B + B₁) * T ^ (-(1 / 20 : ℝ)) with hY
  have hY0 : 0 ≤ Y := by positivity
  -- band bound
  have hband : ∀ k : ℕ, ∑ h ∈ (midSet P σ₀ T).filter
      (fun h => h ∈ bandSet P ((2 : ℝ) ^ k * T)), ‖dft P F h‖ * X h ≤ K * Y * ρ ^ k := by
    intro k
    set R : ℝ := (2 : ℝ) ^ k * T with hR
    have hR1 : 1 ≤ R := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    have hR0 : 0 < R := by linarith
    by_cases hRP : R ≤ (P : ℝ) ^ σ₀
    · -- each frequency in the band: one-frequency bound at height `R/b` (scale `N`)
      have hXh : ∀ h ∈ (midSet P σ₀ T).filter (fun h => h ∈ bandSet P R),
          X h ≤ Cm * (N : ℝ) * (Real.log (N : ℝ)) ^ B *
            ((b : ℝ) ^ (1 / 10 : ℝ) * R ^ (-(1 / 10 : ℝ))) := by
        intro h hh
        simp only [Finset.mem_filter, midSet, lowNZ, bandSet, Finset.mem_range] at hh
        obtain ⟨⟨⟨_, _, hlow⟩, _⟩, _, _, hbandlo, _⟩ := hh
        set ξ : ℝ := (h : ℝ) / (P : ℝ)
        have hχξ : χ h = fun n : ℕ => SpecB7LargeBase.e (ξ * (n : ℝ)) := by
          funext n; simp only [hχ, ξ]; congr 1; ring
        set R' : ℝ := max 1 (R / (b : ℝ))
        have hR'1 : 1 ≤ R' := le_max_left _ _
        have hhN : heightAtLeast (N : ℝ) ξ R' := by
          rcases le_total 1 (R / (b : ℝ)) with hc | hc
          · have hmax : R' = R / (b : ℝ) := max_eq_right hc
            rw [hmax]
            refine hal_anti (hal_P_to_N hNr.le hPr hNPr hbandlo) ?_
            rw [div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_left ?_ hR0.le
            rw [le_div_iff₀ hPr]
            calc (b : ℝ)⁻¹ * (P : ℝ) ≤ (b : ℝ)⁻¹ * ((b : ℝ) * (N : ℝ)) :=
                  mul_le_mul_of_nonneg_left hPN (by positivity)
              _ = (N : ℝ) := by field_simp
          · have hmax : R' = 1 := max_eq_left hc
            rw [hmax]; exact hal_one hNr.le
        have hhN' : ¬ heightAtLeast (N : ℝ) ξ ((b : ℝ) * (N : ℝ) ^ σ₀) := by
          intro hc
          apply hlow
          refine hal_N_to_P hNPr (hal_anti hc ?_)
          calc (P : ℝ) ^ σ₀ ≤ ((b : ℝ) * (N : ℝ)) ^ σ₀ :=
                Real.rpow_le_rpow hPr.le hPN hσ₀.1.le
            _ = (b : ℝ) ^ σ₀ * (N : ℝ) ^ σ₀ := Real.mul_rpow hbr.le hNr.le
            _ ≤ (b : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ σ₀ :=
                mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hb1 hσ₀.2)
                  (by positivity)
            _ = (b : ℝ) * (N : ℝ) ^ σ₀ := by rw [Real.rpow_one]
        have hbd := hMid ξ R' hR'1 hhN hhN'
        rw [← hχξ] at hbd
        refine le_trans hbd ?_
        have hpow : R' ^ (-(1 / 10 : ℝ)) ≤ (b : ℝ) ^ (1 / 10 : ℝ) * R ^ (-(1 / 10 : ℝ)) := by
          calc R' ^ (-(1 / 10 : ℝ)) ≤ (R / (b : ℝ)) ^ (-(1 / 10 : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (div_pos hR0 hbr) (le_max_right _ _) (by norm_num)
            _ = R ^ (-(1 / 10 : ℝ)) * ((b : ℝ) ^ (-(1 / 10 : ℝ)))⁻¹ := by
                rw [Real.div_rpow hR0.le hbr.le, div_eq_mul_inv]
            _ = (b : ℝ) ^ (1 / 10 : ℝ) * R ^ (-(1 / 10 : ℝ)) := by
                rw [Real.rpow_neg hbr.le, inv_inv]; ring
        have hc0 : 0 ≤ Cm * (N : ℝ) * (Real.log (N : ℝ)) ^ B := by positivity
        exact mul_le_mul_of_nonneg_left hpow hc0
      have hsub : (midSet P σ₀ T).filter (fun h => h ∈ bandSet P R) ⊆ bandSet P R :=
        fun h hh => (Finset.mem_filter.mp hh).2
      calc ∑ h ∈ (midSet P σ₀ T).filter (fun h => h ∈ bandSet P R), ‖dft P F h‖ * X h
          ≤ ∑ h ∈ (midSet P σ₀ T).filter (fun h => h ∈ bandSet P R), ‖dft P F h‖ *
              (Cm * (N : ℝ) * (Real.log (N : ℝ)) ^ B *
                ((b : ℝ) ^ (1 / 10 : ℝ) * R ^ (-(1 / 10 : ℝ)))) :=
            Finset.sum_le_sum fun h hh => mul_le_mul_of_nonneg_left (hXh h hh) (norm_nonneg _)
        _ = (∑ h ∈ (midSet P σ₀ T).filter (fun h => h ∈ bandSet P R), ‖dft P F h‖) *
              (Cm * (N : ℝ) * (Real.log (N : ℝ)) ^ B *
                ((b : ℝ) ^ (1 / 10 : ℝ) * R ^ (-(1 / 10 : ℝ)))) := by rw [Finset.sum_mul]
        _ ≤ (C₁ * (Real.log (N : ℝ)) ^ B₁ * R ^ β) *
              (Cm * (N : ℝ) * (Real.log (N : ℝ)) ^ B *
                ((b : ℝ) ^ (1 / 10 : ℝ) * R ^ (-(1 / 10 : ℝ)))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
              fun h _ _ => norm_nonneg _) (hL1 R hR1 hRP)
        _ = C₁ * Cm * (b : ℝ) ^ (1 / 10 : ℝ) * (N : ℝ) *
              ((Real.log (N : ℝ)) ^ B₁ * (Real.log (N : ℝ)) ^ B) *
                (R ^ β * R ^ (-(1 / 10 : ℝ))) := by ring
        _ ≤ C₁ * Cm * (b : ℝ) ^ (1 / 10 : ℝ) * (N : ℝ) *
              ((Real.log (N : ℝ)) ^ B₁ * (Real.log (N : ℝ)) ^ B) *
                (R ^ (-(1 / 20 : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Real.rpow_add hR0]
            exact Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
        _ = K * Y * ρ ^ k := by
            have h2k : ((2 : ℝ) ^ k) ^ (-(1 / 20 : ℝ)) = ρ ^ k := by
              rw [hρ, ← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_mul_natCast (by norm_num),
                mul_comm]
            have hRpow : R ^ (-(1 / 20 : ℝ)) = ρ ^ k * T ^ (-(1 / 20 : ℝ)) := by
              rw [hR, Real.mul_rpow (by positivity) (by linarith), h2k]
            rw [hRpow, hK, hY, ← Real.rpow_add hlogN, add_comm B₁ B]
            ring
    · -- empty band: heights `≥ R > P^{σ₀}` are not low
      have hempty : (midSet P σ₀ T).filter (fun h => h ∈ bandSet P R) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro h hh hb'
        simp only [midSet, lowNZ, Finset.mem_filter, Finset.mem_range] at hh
        simp only [bandSet, Finset.mem_filter, Finset.mem_range] at hb'
        exact hh.1.2.2 (hal_anti hb'.2.2.1 (le_of_lt (not_le.mp hRP)))
      rw [hempty, Finset.sum_empty]
      positivity
  calc ∑ q ∈ Q, maxAPMod N q (deltaAP f (fourierPart P F (midSet P σ₀ T)))
      ≤ ∑ k ∈ Finset.range P, K * Y * ρ ^ k :=
        le_trans step1 (le_trans step2 (Finset.sum_le_sum fun k _ => hband k))
    _ = K * Y * ∑ k ∈ Finset.range P, ρ ^ k := by rw [Finset.mul_sum]
    _ ≤ K * Y * (1 - ρ)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := geom_sum_Ico_le_of_lt_one (m := 0) (n := P) hρ0 hρ1
        rw [Finset.range_eq_Ico]
        simpa [div_eq_mul_inv] using this
    _ = _ := by rw [hK, hY]; ring

/-! ### Assembly -/

/-- **Reduction of the low-height node.** `Hyp_LowHeight_ModR θ σ₀` follows from the tiny-height
node, the one-frequency medium-height node and the band `ℓ¹` node (any `σ₀ ∈ (0, 1]`). -/
theorem hyp_lowHeight_modR_of_split (θ σ₀ : ℝ) (hσ₀ : 0 < σ₀ ∧ σ₀ ≤ 1)
    (hTiny : Hyp_ModR_TinyHeight θ σ₀) (hMid : Hyp_ExpSumAP_MidHeight θ σ₀)
    (hL1 : Hyp_ModR_BandL1 σ₀) : Hyp_LowHeight_ModR θ σ₀ := by
  intro f r b hr hb hcond1 A₀ hA₀
  obtain ⟨B, Cm, hB, hCm, hM⟩ := hMid f r b hr hb
  obtain ⟨B₁, C₁, hB₁, hC₁, hL⟩ := hL1 r b hr hb
  set C₀ : ℝ := 20 * (A₀ + B + B₁) with hC₀
  have hC₀pos : 0 < C₀ := by positivity
  obtain ⟨Ct, hCt, hT⟩ := hTiny f r b hr hb hcond1 C₀ A₀ hC₀pos hA₀
  set D : ℝ := C₁ * Cm * (b : ℝ) ^ (1 / 10 : ℝ) * (1 - (2 : ℝ) ^ (-(1 / 20 : ℝ)))⁻¹ with hD
  have hρ1 : (2 : ℝ) ^ (-(1 / 20 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hD0 : 0 < D := by
    have : 0 < (1 - (2 : ℝ) ^ (-(1 / 20 : ℝ)))⁻¹ := inv_pos.mpr (by linarith)
    have hbp : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have : 0 < (b : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hbp _
    positivity
  refine ⟨Ct + D, by positivity, ?_⟩
  intro N hN L P F hF H_low_nz F_low_nz
  have hb2 : 2 ≤ b := by omega
  obtain ⟨hNP, hPN⟩ := P_bounds hb2 hN
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  set T : ℝ := thrT N C₀ with hTdef
  have hT1 : 1 ≤ T := le_max_left _ _
  have hsplit : F_low_nz = fun n => fourierPart P F (tinySet P σ₀ T) n +
      fourierPart P F (midSet P σ₀ T) n := by
    funext n
    simp only [F_low_nz, H_low_nz, fourierPart, tinySet, midSet, lowNZ]
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  have hβ : 2 * Real.log ((r : ℝ) * (5 + Real.log (b : ℝ))) / Real.log (b : ℝ) ≤ 1 / 20 :=
    hcond1.le
  have hmid := mid_part_bound (f := stdWeightVal f) hb2 hσ₀ hβ hCm hC₁ hN hNP hPN
    (modSet N θ (rad (b * r))) F hT1 (hM N hN) (hL N hN F hF)
  have htiny := hT N hN F hF
  -- `T^{-1/20} ≤ (log N)^{-(A₀+B+B₁)}`
  have hTpow : (Real.log (N : ℝ)) ^ (B + B₁) * T ^ (-(1 / 20 : ℝ)) ≤
      (Real.log (N : ℝ)) ^ (-A₀) := by
    have h1 : T ^ (-(1 / 20 : ℝ)) ≤ ((Real.log (N : ℝ)) ^ C₀) ^ (-(1 / 20 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (le_max_right _ _) (by norm_num)
    have h2 : ((Real.log (N : ℝ)) ^ C₀) ^ (-(1 / 20 : ℝ)) =
        (Real.log (N : ℝ)) ^ (-(A₀ + B + B₁)) := by
      rw [← Real.rpow_mul hlogN.le, hC₀]; congr 1; ring
    calc (Real.log (N : ℝ)) ^ (B + B₁) * T ^ (-(1 / 20 : ℝ))
        ≤ (Real.log (N : ℝ)) ^ (B + B₁) * (Real.log (N : ℝ)) ^ (-(A₀ + B + B₁)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2.le) (by positivity)
      _ = (Real.log (N : ℝ)) ^ (-A₀) := by
          rw [← Real.rpow_add hlogN]; congr 1; ring
  have hQ : (Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ))).filter (fun q => Nat.Coprime q (rad (b * r))) =
      modSet N θ (rad (b * r)) := rfl
  show ∑ q ∈ (Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ))).filter (fun q => Nat.Coprime q (rad (b * r))),
      maxAPMod N q (deltaAP (stdWeightVal f) F_low_nz) ≤ (Ct + D) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀)
  rw [hQ, hsplit]
  calc ∑ q ∈ modSet N θ (rad (b * r)), maxAPMod N q (deltaAP (stdWeightVal f)
        (fun n => fourierPart P F (tinySet P σ₀ T) n + fourierPart P F (midSet P σ₀ T) n))
      ≤ ∑ q ∈ modSet N θ (rad (b * r)),
          (maxAPMod N q (deltaAP (stdWeightVal f) (fourierPart P F (tinySet P σ₀ T))) +
           maxAPMod N q (deltaAP (stdWeightVal f) (fourierPart P F (midSet P σ₀ T)))) :=
        Finset.sum_le_sum fun q _ => maxAPMod_deltaAP_add_le N q _ _ _
    _ = (∑ q ∈ modSet N θ (rad (b * r)),
          maxAPMod N q (deltaAP (stdWeightVal f) (fourierPart P F (tinySet P σ₀ T)))) +
        ∑ q ∈ modSet N θ (rad (b * r)),
          maxAPMod N q (deltaAP (stdWeightVal f) (fourierPart P F (midSet P σ₀ T))) :=
        Finset.sum_add_distrib
    _ ≤ Ct * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀) +
          D * (N : ℝ) * ((Real.log (N : ℝ)) ^ (B + B₁) * T ^ (-(1 / 20 : ℝ))) := by
        refine add_le_add htiny (le_trans hmid (le_of_eq ?_))
        rw [hD]; ring
    _ ≤ Ct * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀) +
          D * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀) := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left hTpow (by positivity))
    _ = (Ct + D) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀) := by ring

/-- **`cor:large-base-full`(b), frozen Spec 7, from Weil-Kloosterman, Bombieri-Vinogradov and the
three split nodes** (tiny heights; one medium-height frequency; band `ℓ¹`). -/
theorem spec7_frozen_of_weil_bv_split
    (hW : DigitSums.H1.RedM.WeilKloosterman)
    (hBV : Pub_BombieriVinogradov)
    (θ ε σ₀ : ℝ) (hθ : 1 / 3 < θ ∧ θ < 4 / 9)
    (hε : 0 < ε ∧ ε < min (4 / 9 - θ) (1 / 10))
    (hσ₀ : 0 < σ₀ ∧ σ₀ < 1 / 2)
    (hTiny : Hyp_ModR_TinyHeight θ σ₀) (hMid : Hyp_ExpSumAP_MidHeight θ σ₀)
    (hL1 : Hyp_ModR_BandL1 σ₀) :
    ∃ (δ_star : ℝ) (hδ : 0 < δ_star ∧ δ_star ≤ 1 / 20),
      ∀ (f : ArithWeight) (r b : ℕ) (hr : 2 ≤ r) (hb : 2 * r < b)
        (hcond1 : 2 * Real.log ((r : ℝ) * (5 + Real.log (b : ℝ))) / Real.log (b : ℝ) < 1 / 20)
        (hcond2 : ((1 / 2) * Real.log (r : ℝ) + Real.log (Mp b 1)) / Real.log (b : ℝ) < (1 / 2) * δ_star)
        (A₀ : ℝ) (hA₀ : 0 < A₀),
        Spec_cor_large_base_full_b stdWeightVal f r b hr hb θ ε δ_star A₀
          hθ hε hδ hcond1 hcond2 hA₀ :=
  B7FrozenSpec7.spec7_frozen_of_weil_bv_and_low_height hW hBV θ ε σ₀ hθ hε hσ₀
    (hyp_lowHeight_modR_of_split θ σ₀ ⟨hσ₀.1, by linarith [hσ₀.2]⟩ hTiny hMid hL1)

end B7LowHeightSplit

#print axioms B7LowHeightSplit.mid_part_bound
#print axioms B7LowHeightSplit.hyp_lowHeight_modR_of_split
#print axioms B7LowHeightSplit.spec7_frozen_of_weil_bv_split
