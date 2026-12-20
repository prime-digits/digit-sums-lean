import Mathlib
import DigitSums.Intake.Q12390.Spec.D34
import DigitSums.Intake.Q12390.Spec.H4S
import DigitSums.Intake.Q12390.Spec.H4T
import DigitSums.Intake.Q12344.CarryAutocorr
import DigitSums.Intake.Q12344.LinearLMSAndObstruction
import DigitSums.Intake.Q12344.TypeIAndBarriers
import DigitSums.H4P.HL.UR.CubeBox.IntMCQD2_Q12275
-- Intake Q12390: built from delivery H4Quad_SpecAdapter.lean by d1220-scripts/import_q12390_adapter.py

/-!
# H4Quad_SpecAdapter — Frozen-Spec Bridge & 2-Digit Constant Propagation (Q12390)

Standalone Mathlib formalization (zero `sorry`, zero custom axioms, zero `native_decide`)
completing Task Q12390 (`LEAN-H4-QUAD-ADAPTER`, continuing Q12344 and bridging Q12275):

1. **Section 1 (Frozen Spec Core)**: [intake] no longer copies; imports the real
   `Spec.D34`, `Spec.H4S`, `Spec.H4T` (vendored files, see Section 1 note) for:
   `digitSum`, `ePhase`, `distInt`, `FreqOK`, `FreqOK_H4T`, `phiG`, `ruelleOp`.
2. **Section 2 (Exact Object-Level Bridges: `Spec` ↔ `Q12344` ↔ `Q12275`)**:
   - `freqOK_iff_H4T`, `freqOK_iff_distInt_pos`
   - `q12275_sb_eq_spec_digitSum`, `q12344_digitSum_eq_spec_mod`, `q12344_digitSum_eq_spec_of_lt`
   - `q12275_phi_eq_norm_spec_phiG`
   - `q12344_ruelleW_eq_norm_spec_phiG_sq` (exact trig-polynomial identity linking `PT-H4-2290C`
     to `Spec.H4S.phiG`)
   - `q12344_gHat_eq_q12275_fourierCoeff` (exact DFT bridge uniting `Q12344` and `Q12275`)
   - `spec_ruelleOp_eq_sum_q12275_phi`
3. **Section 3 (`PT-H4-12344A` → `PT-H4-12312B` Propagation)**:
   - Positivity and ordering `0 < lambda2 b γ < lambda3 b γ < 1` under `FreqOK b γ`
   - Strict universal decay-rate gain `((3 : ℝ) / 2) * (b : ℝ) * kappaAuto3 b γ < kappaAuto2 b γ`
   - Strict universal Type I modulus-window gain `((3 : ℝ) / 2) * (b : ℝ) * eta0Max3 < eta0Max2`
   - Upgraded net saving (`typeI_net_saving_upgrade`) and non-empty newly-opened modulus strip
     `η₀ ∈ (eta0Max3, eta0Max2)` (`typeI_newly_opened_strip_nonempty`)
4. **Section 4 (One-More-Step Push: Explicit `distInt` Lower Bounds & `Spec.H4S.phiG` Derivative Bridge)**:
   - Jordan-type inequality `2 * distInt x ≤ |Real.sin (Real.pi * x)|`
   - Explicit algebraic lower bounds on `kappaAuto2` and `eta0Max2` in terms of `Spec.D34.distInt`
   - Exact `HasDerivAt` and sharp derivative bound `2 π (b^2 - 1) / (3 b^2)` directly on
     `t ↦ ‖Spec.H4S.phiG b ((t + r) / b)‖ ^ 2`
   - Spec-adapted Parseval identity (`spec_parseval_q12275_fourierCoeff`) directly in terms of
     frozen `Spec.D34.digitSum` and `Spec.D34.ePhase`.
-/

open scoped BigOperators
open Complex Real Finset

namespace Intake.Q12390.SpecAdapter

/-! ### Section 1 (intake): the real definitions, no copies.
`Spec.D34`/`Spec.H4S`/`Spec.H4T` come from the vendored frozen-statement files under
`DigitSums/Intake/Q12390/Spec/`; `Q12344` from `DigitSums/Intake/Q12344/`; `Q12275` from the tree
module `DigitSums.H4P.HL.UR.CubeBox.IntMCQD2_Q12275`. The delivery's names are kept as aliases. -/
open Spec.D34 (digitSum ePhase distInt FreqOK)
open Spec.H4S (phiG ruelleOp)
open Spec.H4T renaming FreqOK → FreqOK_H4T
open Intake.Q12344.CarryAutocorr renaming digitSum → q12344_digitSum, gHat → q12344_gHat,
  fejerKernel → q12344_fejerKernel
open Intake.Q12344.CarryAutocorr (lambda2 lambda3)
open Intake.Q12344.LinearLMS renaming ruelleW → q12344_ruelleW, ruelleWDeriv → q12344_ruelleWDeriv
open Intake.Q12344.TypeIAndBarriers (beta0 eta0Max)
open H4P.HL.UR.DC.IntMCQD2.Q12275 renaming sb → q12275_sb, fourierCoeff → q12275_fourierCoeff,
  phi → q12275_phi


/-! ### Basic Character Helpers for `ePhase` -/

lemma ePhase_zero : ePhase 0 = 1 := by simp [ePhase]

lemma ePhase_add (x y : ℝ) : ePhase (x + y) = ePhase x * ePhase y := by
  simp only [ePhase, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma ePhase_neg (x : ℝ) : ePhase (-x) = starRingEnd ℂ (ePhase x) := by
  simp only [ePhase, Complex.ofReal_neg, mul_neg]
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

lemma ePhase_sub (x y : ℝ) : ePhase (x - y) = ePhase x * starRingEnd ℂ (ePhase y) := by
  rw [sub_eq_add_neg, ePhase_add, ePhase_neg]

lemma ePhase_int (k : ℤ) : ePhase (k : ℝ) = 1 := by
  simp only [ePhase, Complex.ofReal_intCast]
  have h : (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma norm_ePhase (x : ℝ) : ‖ePhase x‖ = 1 := by
  simp only [ePhase]
  have h : (2 : ℂ) * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma ePhase_re (x : ℝ) : (ePhase x).re = Real.cos (2 * Real.pi * x) := by
  unfold ePhase
  have h : (2 : ℂ) * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_re]

/-- Intake: the real `Q12275.e` is `Spec.D34.ePhase` (definitionally). -/
theorem q12275_e_eq_ePhase : H4P.HL.UR.DC.IntMCQD2.Q12275.e = ePhase := rfl

/-- Intake: the real `Q12344.e` is `Spec.D34.ePhase` (definitionally). -/
theorem q12344_e_eq_ePhase : Intake.Q12344.CarryAutocorr.e = ePhase := rfl

/-- Intake: the real `Q12344.gW` unfolded with `Spec.D34.ePhase`. -/
theorem q12344_gW_eq (b : ℕ) (γ : ℝ) (W n : ℕ) :
    Intake.Q12344.CarryAutocorr.gW b γ W n = ePhase (γ * (q12344_digitSum b W n : ℝ)) := rfl

/-! ### Section 2: Exact Object-Level Bridges (`Spec` ↔ `Q12344` ↔ `Q12275`) -/

/-- Exact equivalence between `Spec.D34.FreqOK` (= `Spec.H4Q.FreqOK`) and `Spec.H4T.FreqOK`. -/
theorem freqOK_iff_H4T (g : ℕ) (γ : ℝ) : FreqOK g γ ↔ FreqOK_H4T g γ := by
  unfold FreqOK FreqOK_H4T
  push Not
  rfl

/-- Exact equivalence between `Spec.D34.FreqOK` and `0 < Spec.D34.distInt ((g - 1) * γ)`
    (bridging `Spec.D34`/`Spec.H4Q` onto `Spec.H4S.thm_cw_sharp`). -/
theorem freqOK_iff_distInt_pos (g : ℕ) (γ : ℝ) :
    FreqOK g γ ↔ 0 < distInt (((g : ℝ) - 1) * γ) := by
  unfold FreqOK distInt
  constructor
  · intro h
    rw [abs_pos, sub_ne_zero]
    intro heq
    exact h ⟨round (((g : ℝ) - 1) * γ), heq⟩
  · intro hpos ⟨k, hk⟩
    rw [hk] at hpos
    have hr : round (k : ℝ) = k := round_intCast k
    rw [hr, sub_self, abs_zero] at hpos
    exact lt_irrefl 0 hpos

/-- Exact definitional bridge: `Q12275.sb` on `ℕ` equals `Spec.D34.digitSum`. -/
theorem q12275_sb_eq_spec_digitSum (g n : ℕ) :
    q12275_sb g (n : ℤ) = digitSum g n := by
  rfl

/-- Helper: `Spec.D34.digitSum` satisfies the base-`g` Euclidean recurrence for `g ≥ 2`. -/
lemma spec_digitSum_div_mod (g n : ℕ) (hg : 2 ≤ g) :
    digitSum g n = n % g + digitSum g (n / g) := by
  unfold digitSum
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.digits_def' (by omega : 1 < g) hn, List.sum_cons]

/-- Exact bridge: `Q12344.digitSum g W n = Spec.D34.digitSum g (n % g ^ W)` for all `g ≥ 2`. -/
theorem q12344_digitSum_eq_spec_mod (g : ℕ) (hg : 2 ≤ g) (W n : ℕ) :
    q12344_digitSum g W n = digitSum g (n % g ^ W) := by
  induction W generalizing n with
  | zero =>
    simp [q12344_digitSum, digitSum, Nat.mod_one]
  | succ W ih =>
    simp only [q12344_digitSum]
    rw [spec_digitSum_div_mod g (n % g ^ (W + 1)) hg]
    have h1 : n % g ^ (W + 1) % g = n % g := by
      rw [pow_succ']
      exact Nat.mod_mul_right_mod n g (g ^ W)
    have h2 : n % g ^ (W + 1) / g = (n / g) % g ^ W := by
      rw [pow_succ']
      exact Nat.mod_mul_right_div_self n g (g ^ W)
    rw [h1, h2, ih]

/-- Exact bridge on the full `W`-digit range `n < g ^ W`:
    `Q12344.digitSum g W n = Spec.D34.digitSum g n`. -/
theorem q12344_digitSum_eq_spec_of_lt (g : ℕ) (hg : 2 ≤ g) (W n : ℕ) (hn : n < g ^ W) :
    q12344_digitSum g W n = digitSum g n := by
  rw [q12344_digitSum_eq_spec_mod g hg W n, Nat.mod_eq_of_lt hn]

/-- Exact bridge: `Q12275.phi g γ θ = ‖Spec.H4S.phiG g (γ - θ)‖`. -/
theorem q12275_phi_eq_norm_spec_phiG (g : ℕ) (γ θ : ℝ) :
    q12275_phi g γ θ = ‖phiG g (γ - θ)‖ := by
  unfold q12275_phi phiG
  simp only [q12275_e_eq_ePhase, Complex.ofReal_natCast]

/-- Exact bridge: `Spec.H4S.ruelleOp` expressed directly in terms of `Q12275.phi`. -/
theorem spec_ruelleOp_eq_sum_q12275_phi (g : ℕ) (γ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    ruelleOp g γ f x =
      ∑ a ∈ Finset.range g, q12275_phi g γ ((x + (a : ℝ)) / (g : ℝ)) * f ((x + (a : ℝ)) / (g : ℝ)) := by
  unfold ruelleOp
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [q12275_phi_eq_norm_spec_phiG]

/-- Exact DFT bridge uniting `Q12344` and `Q12275`:
    `Q12344.gHat g γ W t = Q12275.fourierCoeff g γ W t` for all `g ≥ 2`, `γ`, `W`, `t`. -/
theorem q12344_gHat_eq_q12275_fourierCoeff (g : ℕ) (hg : 2 ≤ g) (γ : ℝ) (W t : ℕ) :
    q12344_gHat g γ W t = q12275_fourierCoeff g γ W t := by
  unfold q12344_gHat q12275_fourierCoeff
  simp only [q12344_gW_eq, q12344_e_eq_ePhase, q12275_e_eq_ePhase]
  rw [one_div]
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn_lt : n < g ^ W := Finset.mem_range.mp hn
  rw [q12344_digitSum_eq_spec_of_lt g hg W n hn_lt, ← q12275_sb_eq_spec_digitSum g n]
  rw [← ePhase_add]
  congr 1
  push_cast
  ring

/-- Exact trigonometric-polynomial identity bridging `Q12344.LinearLMS.ruelleW` (`PT-H4-2290C`)
    directly to `Spec.H4S.phiG`:
    `q12344_ruelleW g r t = ‖Spec.H4S.phiG g ((t + r) / g)‖ ^ 2` for all `g ≥ 1`. -/
theorem q12344_ruelleW_eq_norm_spec_phiG_sq (g : ℕ) (hg : 1 ≤ g) (r : ℕ) (t : ℝ) :
    q12344_ruelleW g r t = ‖phiG g ((t + (r : ℝ)) / (g : ℝ))‖ ^ 2 := by
  set θ : ℝ := (t + (r : ℝ)) / (g : ℝ)
  have hgpos : (0 : ℝ) < (g : ℝ) := by positivity
  -- Expand ‖phiG g θ‖^2 = (1/g^2) * ∑_{a < g} ∑_{d < g} cos(2π(a - d)θ)
  have hnorm : ‖phiG g θ‖ ^ 2 =
      (1 / (g : ℝ) ^ 2) * ∑ a ∈ Finset.range g, ∑ d ∈ Finset.range g,
        Real.cos (2 * Real.pi * (((a : ℝ) - (d : ℝ)) * θ)) := by
    unfold phiG
    simp only [Complex.ofReal_natCast, norm_mul, norm_inv, Complex.norm_natCast, mul_pow,
      inv_pow, one_div]
    congr 1
    have hns : ‖∑ a ∈ Finset.range g, ePhase ((a : ℝ) * θ)‖ ^ 2 =
        ((∑ a ∈ Finset.range g, ePhase ((a : ℝ) * θ)) *
          starRingEnd ℂ (∑ d ∈ Finset.range g, ePhase ((d : ℝ) * θ))).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hns, map_sum, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← ePhase_sub, ← sub_mul, ePhase_re]
  -- Group double sum by diagonal (a = d), upper triangle (d < a), lower triangle (a < d)
  have hdouble :
      ∑ a ∈ Finset.range g, ∑ d ∈ Finset.range g,
        Real.cos (2 * Real.pi * (((a : ℝ) - (d : ℝ)) * θ)) =
      (g : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 g, ((g - k : ℕ) : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) * θ) := by
    -- Split each inner sum into d = a, d < a, a < d
    have hsplit_inner : ∀ a ∈ Finset.range g,
        ∑ d ∈ Finset.range g, Real.cos (2 * Real.pi * (((a : ℝ) - (d : ℝ)) * θ)) =
        1 + (∑ d ∈ Finset.range a, Real.cos (2 * Real.pi * (((a - d : ℕ) : ℝ) * θ))) +
          (∑ d ∈ Finset.Ico (a + 1) g, Real.cos (2 * Real.pi * (((d - a : ℕ) : ℝ) * θ))) := by
      intro a ha
      have ha_lt : a < g := Finset.mem_range.mp ha
      have hpart1 : Finset.range g = Finset.range a ∪ Finset.Ico a g := by
        ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj1 : Disjoint (Finset.range a) (Finset.Ico a g) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
      have hpart2 : Finset.Ico a g = insert a (Finset.Ico (a + 1) g) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotmem : a ∉ Finset.Ico (a + 1) g := by simp
      rw [hpart1, Finset.sum_union hdisj1, hpart2, Finset.sum_insert hnotmem]
      have hdiag : Real.cos (2 * Real.pi * (((a : ℝ) - (a : ℝ)) * θ)) = 1 := by simp
      have hlo : ∑ d ∈ Finset.range a, Real.cos (2 * Real.pi * (((a : ℝ) - (d : ℝ)) * θ)) =
          ∑ d ∈ Finset.range a, Real.cos (2 * Real.pi * (((a - d : ℕ) : ℝ) * θ)) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd_lt : d < a := Finset.mem_range.mp hd
        rw [Nat.cast_sub hd_lt.le]
      have hhi : ∑ d ∈ Finset.Ico (a + 1) g, Real.cos (2 * Real.pi * (((a : ℝ) - (d : ℝ)) * θ)) =
          ∑ d ∈ Finset.Ico (a + 1) g, Real.cos (2 * Real.pi * (((d - a : ℕ) : ℝ) * θ)) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have ha_le : a ≤ d := by rw [Finset.mem_Ico] at hd; omega
        rw [Nat.cast_sub ha_le, ← Real.cos_neg]
        congr 1; ring
      rw [hdiag, hlo, hhi]; ring
    rw [Finset.sum_congr rfl hsplit_inner]
    simp_rw [Finset.sum_add_distrib]
    have hdiag_sum : ∑ _a ∈ Finset.range g, (1 : ℝ) = (g : ℝ) := by simp
    -- Lower triangle: ∑_{a < g} ∑_{d < a} f(a - d) = ∑_{k ∈ Ico 1 g} (g - k) * f(k)
    have hlo_sum : ∑ a ∈ Finset.range g, ∑ d ∈ Finset.range a,
        Real.cos (2 * Real.pi * (((a - d : ℕ) : ℝ) * θ)) =
        ∑ k ∈ Finset.Ico 1 g, ((g - k : ℕ) : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) * θ) := by
      have hreidx : ∀ a ∈ Finset.range g,
          ∑ d ∈ Finset.range a, Real.cos (2 * Real.pi * (((a - d : ℕ) : ℝ) * θ)) =
          ∑ k ∈ Finset.Ico 1 (a + 1), Real.cos (2 * Real.pi * ((k : ℝ) * θ)) := by
        intro a _
        refine Finset.sum_bij (fun d _ => a - d) ?_ ?_ ?_ ?_
        · intro d hd; rw [Finset.mem_range] at hd; rw [Finset.mem_Ico]; omega
        · intro d₁ hd₁ d₂ hd₂ h; rw [Finset.mem_range] at hd₁ hd₂; omega
        · intro k hk; rw [Finset.mem_Ico] at hk
          exact ⟨a - k, Finset.mem_range.mpr (by omega), by omega⟩
        · intro d _; rfl
      rw [Finset.sum_congr rfl hreidx]
      -- Swap sums over a < g and k ∈ Ico 1 (a + 1)
      have hswap : ∑ a ∈ Finset.range g, ∑ k ∈ Finset.Ico 1 (a + 1),
            Real.cos (2 * Real.pi * ((k : ℝ) * θ)) =
          ∑ a ∈ Finset.range g, ∑ k ∈ Finset.Ico 1 g,
            if k ≤ a then Real.cos (2 * Real.pi * ((k : ℝ) * θ)) else 0 := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha_lt : a < g := Finset.mem_range.mp ha
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext k; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
      rw [hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfilt : (Finset.range g).filter (fun a => k ≤ a) = Finset.Ico k g := by
        ext a; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hfilt, Nat.card_Ico]; ring
    -- Upper triangle: ∑_{a < g} ∑_{d ∈ Ico (a+1) g} f(d - a) = ∑_{k ∈ Ico 1 g} (g - k) * f(k)
    have hhi_sum : ∑ a ∈ Finset.range g, ∑ d ∈ Finset.Ico (a + 1) g,
        Real.cos (2 * Real.pi * (((d - a : ℕ) : ℝ) * θ)) =
        ∑ k ∈ Finset.Ico 1 g, ((g - k : ℕ) : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) * θ) := by
      have hreidx : ∀ a ∈ Finset.range g,
          ∑ d ∈ Finset.Ico (a + 1) g, Real.cos (2 * Real.pi * (((d - a : ℕ) : ℝ) * θ)) =
          ∑ k ∈ Finset.Ico 1 (g - a), Real.cos (2 * Real.pi * ((k : ℝ) * θ)) := by
        intro a ha
        have ha_lt : a < g := Finset.mem_range.mp ha
        refine Finset.sum_bij (fun d _ => d - a) ?_ ?_ ?_ ?_
        · intro d hd; rw [Finset.mem_Ico] at hd ⊢; omega
        · intro d₁ hd₁ d₂ hd₂ h; rw [Finset.mem_Ico] at hd₁ hd₂; omega
        · intro k hk; rw [Finset.mem_Ico] at hk
          exact ⟨a + k, Finset.mem_Ico.mpr (by omega), by omega⟩
        · intro d _; rfl
      rw [Finset.sum_congr rfl hreidx]
      have hswap : ∑ a ∈ Finset.range g, ∑ k ∈ Finset.Ico 1 (g - a),
            Real.cos (2 * Real.pi * ((k : ℝ) * θ)) =
          ∑ a ∈ Finset.range g, ∑ k ∈ Finset.Ico 1 g,
            if a + k < g then Real.cos (2 * Real.pi * ((k : ℝ) * θ)) else 0 := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha_lt : a < g := Finset.mem_range.mp ha
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext k; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
      rw [hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfilt : (Finset.range g).filter (fun a => a + k < g) = Finset.range (g - k) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt, Finset.card_range]; ring
    rw [hdiag_sum, hlo_sum, hhi_sum]; ring
  rw [hnorm, hdouble]
  unfold q12344_ruelleW
  have hsum_eq :
      ∑ k ∈ Finset.Ico 1 g, ((g - k : ℕ) : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) * θ) =
      ∑ k ∈ Finset.Ico 1 g, ((g - k : ℕ) : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) * (t + (r : ℝ)) / (g : ℝ)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2; dsimp only [θ]; ring
  rw [hsum_eq]
  set S := ∑ k ∈ Finset.Ico 1 g, ((g - k : ℕ) : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) * (t + (r : ℝ)) / (g : ℝ))
  field_simp [hgpos.ne']

/-! ### Section 3: Propagation of `PT-H4-12344A` (`λ₂`) into `PT-H4-12312B` (`κ_auto`, `η₀_max`, Net Saving) -/

/-- 3-digit autocorrelation decay exponent `κ_auto^(3)(b, γ) = -log(λ₃(b, γ)) / (3 log b)`. -/
noncomputable def kappaAuto3 (b : ℕ) (γ : ℝ) : ℝ :=
  -Real.log (lambda3 b γ) / (3 * Real.log (b : ℝ))

/-- Sharper 2-digit autocorrelation decay exponent `κ_auto^(2)(b, γ) = -log(λ₂(b, γ)) / (2 log b)`. -/
noncomputable def kappaAuto2 (b : ℕ) (γ : ℝ) : ℝ :=
  -Real.log (lambda2 b γ) / (2 * Real.log (b : ℝ))

/-- Strict positivity of `lambda2 b γ` (and hence `lambda3 b γ`) for all `b ≥ 2`, `γ : ℝ`. -/
theorem lambda2_pos (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) : 0 < lambda2 b γ := by
  unfold lambda2
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hsin : Real.sin (Real.pi * (((b : ℝ) - 1) * γ)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have hcoeff : 4 * ((b : ℝ) - 1) / ((b : ℝ) ^ 4 * ((b : ℝ) + 1)) < 1 := by
    rw [div_lt_one (by positivity)]
    have hb4 : (16 : ℝ) ≤ (b : ℝ) ^ 4 := by
      calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (b : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hb2 4
    nlinarith
  have hcoeff_nn : 0 ≤ 4 * ((b : ℝ) - 1) / ((b : ℝ) ^ 4 * ((b : ℝ) + 1)) := by
    have : 0 ≤ (b : ℝ) - 1 := by linarith
    positivity
  nlinarith

theorem lambda3_pos (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) : 0 < lambda3 b γ := by
  unfold lambda3
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hsin : Real.sin (Real.pi * (((b : ℝ) - 1) * γ)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have hcoeff : 4 * ((b : ℝ) - 1) / ((b : ℝ) ^ 5 * ((b : ℝ) + 1)) < 1 := by
    rw [div_lt_one (by positivity)]
    have hb5 : (32 : ℝ) ≤ (b : ℝ) ^ 5 := by
      calc (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
        _ ≤ (b : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hb2 5
    nlinarith
  have hcoeff_nn : 0 ≤ 4 * ((b : ℝ) - 1) / ((b : ℝ) ^ 5 * ((b : ℝ) + 1)) := by
    have : 0 ≤ (b : ℝ) - 1 := by linarith
    positivity
  nlinarith

lemma sin_sq_pos_of_freqOK (b : ℕ) (γ : ℝ) (hγ : FreqOK b γ) :
    0 < Real.sin (Real.pi * (((b : ℝ) - 1) * γ)) ^ 2 := by
  have hne : Real.sin (Real.pi * (((b : ℝ) - 1) * γ)) ≠ 0 := by
    intro h0
    rw [Real.sin_eq_zero_iff] at h0
    rcases h0 with ⟨k, hk⟩
    exact hγ ⟨k, mul_left_cancel₀ Real.pi_ne_zero (by linarith)⟩
  exact sq_pos_of_ne_zero hne

/-- Strict ordering `0 < lambda2 b γ < lambda3 b γ < 1` under frozen `Spec.D34.FreqOK b γ`. -/
theorem lambda2_lt_lambda3_lt_one_spec (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : FreqOK b γ) :
    0 < lambda2 b γ ∧ lambda2 b γ < lambda3 b γ ∧ lambda3 b γ < 1 := by
  refine ⟨lambda2_pos b hb γ, ?_, ?_⟩
  · unfold lambda2 lambda3
    have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hbm1 : 0 < (b : ℝ) - 1 := by linarith
    have hsin_pos := sin_sq_pos_of_freqOK b γ hγ
    have hlt_coeff :
        4 * ((b : ℝ) - 1) / ((b : ℝ) ^ 5 * ((b : ℝ) + 1)) <
        4 * ((b : ℝ) - 1) / ((b : ℝ) ^ 4 * ((b : ℝ) + 1)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hprod : 0 < 4 * ((b : ℝ) - 1) * (b : ℝ) ^ 4 * ((b : ℝ) + 1) := by positivity
      have hpow : (b : ℝ) ^ 5 = (b : ℝ) ^ 4 * (b : ℝ) := by ring
      rw [hpow]; nlinarith
    nlinarith
  · unfold lambda3
    have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hbm1 : 0 < (b : ℝ) - 1 := by linarith
    have hcoeff : 0 < 4 * ((b : ℝ) - 1) / ((b : ℝ) ^ 5 * ((b : ℝ) + 1)) := by positivity
    have hsin_pos := sin_sq_pos_of_freqOK b γ hγ
    nlinarith

/-- Strict Bernoulli inequality: for every integer `b ≥ 2` and `0 < x < 1`,
    `1 - b * x < (1 - x) ^ b`. -/
lemma strict_bernoulli_sub (b : ℕ) (hb : 2 ≤ b) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    1 - (b : ℝ) * x < (1 - x) ^ b := by
  induction b, hb using Nat.le_induction with
  | base =>
    norm_num
    nlinarith [sq_pos_of_pos hx0]
  | succ n hn ih =>
    rw [pow_succ]
    have h1mx : 0 < 1 - x := by linarith
    have hstep : (1 - (n : ℝ) * x) * (1 - x) < (1 - x) ^ n * (1 - x) :=
      mul_lt_mul_of_pos_right ih h1mx
    have hnx2 : 0 < (n : ℝ) * x ^ 2 := by
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      positivity
    push_cast
    nlinarith

theorem kappaAuto3_pos (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : FreqOK b γ) :
    0 < kappaAuto3 b γ := by
  unfold kappaAuto3
  have hord := lambda2_lt_lambda3_lt_one_spec b hb γ hγ
  have hlog_neg : Real.log (lambda3 b γ) < 0 := Real.log_neg (lt_trans hord.1 hord.2.1) hord.2.2
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  exact div_pos (neg_pos.mpr hlog_neg) (by positivity)

theorem kappaAuto2_pos (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : FreqOK b γ) :
    0 < kappaAuto2 b γ := by
  unfold kappaAuto2
  have hord := lambda2_lt_lambda3_lt_one_spec b hb γ hγ
  have hlog_neg : Real.log (lambda2 b γ) < 0 := Real.log_neg hord.1 (lt_trans hord.2.1 hord.2.2)
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  exact div_pos (neg_pos.mpr hlog_neg) (by positivity)

/-- **Main Propagation Theorem 1 (`kappaAuto2_gt_factor_kappaAuto3`)**:
    Propagating `PT-H4-12344A` (`λ₂`) into `PT-H4-12312B` strictly improves the universal
    autocorrelation decay exponent by MORE than a factor of `(3/2) * b` for EVERY base `b ≥ 2`
    and EVERY `Spec.D34.FreqOK b γ`:
    `((3 : ℝ) / 2) * (b : ℝ) * kappaAuto3 b γ < kappaAuto2 b γ`. -/
theorem kappaAuto2_gt_factor_kappaAuto3 (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : FreqOK b γ) :
    ((3 : ℝ) / 2) * (b : ℝ) * kappaAuto3 b γ < kappaAuto2 b γ := by
  set x : ℝ := (4 * ((b : ℝ) - 1) / ((b : ℝ) ^ 5 * ((b : ℝ) + 1))) *
    Real.sin (Real.pi * (((b : ℝ) - 1) * γ)) ^ 2
  have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
  have hord := lambda2_lt_lambda3_lt_one_spec b hb γ hγ
  have hl3 : lambda3 b γ = 1 - x := rfl
  have hl2 : lambda2 b γ = 1 - (b : ℝ) * x := by
    unfold lambda2
    dsimp only [x]
    have hpow : (b : ℝ) ^ 5 = (b : ℝ) * (b : ℝ) ^ 4 := by ring
    rw [hpow]
    field_simp [hbpos.ne']
  have hx0 : 0 < x := by linarith [hord.2.2]
  have hx1 : x < 1 := by linarith [hord.1, hord.2.1]
  have hbern : lambda2 b γ < (lambda3 b γ) ^ b := by
    rw [hl2, hl3]
    exact strict_bernoulli_sub b hb hx0 hx1
  have hlog_lt : Real.log (lambda2 b γ) < Real.log ((lambda3 b γ) ^ b) :=
    Real.log_lt_log hord.1 hbern
  rw [Real.log_pow] at hlog_lt
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  unfold kappaAuto2 kappaAuto3
  have hneg : (b : ℝ) * (-Real.log (lambda3 b γ)) < -Real.log (lambda2 b γ) := by linarith
  have h1 : ((3 : ℝ) / 2) * (b : ℝ) * (-Real.log (lambda3 b γ) / (3 * Real.log (b : ℝ))) =
      ((b : ℝ) * (-Real.log (lambda3 b γ))) / (2 * Real.log (b : ℝ)) := by
    field_simp [hlogb.ne']
  rw [h1]
  exact div_lt_div_of_pos_right hneg (by positivity)

/-- **Main Propagation Theorem 2 (`eta0Max2_gt_factor_eta0Max3`)**:
    The explicit `PT-H4-12312B` quadratic Type I modulus ceiling `η₀_max` widens by strictly
    MORE than a factor of `(3/2) * b` for EVERY base `b ≥ 2`, `Spec.D34.FreqOK b γ`,
    `θ₀ > 0`, and `β > 1/2`. -/
theorem eta0Max2_gt_factor_eta0Max3 (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : FreqOK b γ)
    {θ₀ β : ℝ} (hθ₀ : 0 < θ₀) (hβ : 1 / 2 < β) :
    ((3 : ℝ) / 2) * (b : ℝ) * eta0Max θ₀ (kappaAuto3 b γ) β <
      eta0Max θ₀ (kappaAuto2 b γ) β := by
  have hk := kappaAuto2_gt_factor_kappaAuto3 b hb γ hγ
  unfold eta0Max
  have hpos : 0 < (1 / 10 : ℝ) * θ₀ * (β - 1 / 2) := by
    have : 0 < β - 1 / 2 := by linarith
    positivity
  have hmul := mul_lt_mul_of_pos_right hk hpos
  linarith

/-- Positivity of the upgraded 2-digit Type I modulus ceiling `eta0Max2`. -/
theorem eta0Max2_pos (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : FreqOK b γ)
    {θ₀ η₁ β : ℝ} (hθ₀ : 0 < θ₀) (hη₁ : 0 ≤ η₁) (hβ : beta0 η₁ < β) :
    0 < eta0Max θ₀ (kappaAuto2 b γ) β := by
  unfold eta0Max beta0 at *
  have hk2 := kappaAuto2_pos b hb γ hγ
  have hβhalf : 0 < β - 1 / 2 := by linarith
  positivity

/-- **Main Propagation Theorem 3 (`typeI_net_saving_upgrade`)**:
    For every `η₀ < eta0Max θ₀ (kappaAuto2 b γ) β`:
    (1) The upgraded 2-digit Type I net saving `(1/2) * (θ₀ * κ_auto^(2) * (β - 1/2) - 10 * η₀)`
        is strictly positive.
    (2) It strictly improves on the 3-digit net saving by more than
        `(1/2) * θ₀ * (((3/2) * b - 1) * κ_auto^(3)) * (β - 1/2)`. -/
theorem typeI_net_saving_upgrade (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : FreqOK b γ)
    {θ₀ β η₀ : ℝ} (hθ₀ : 0 < θ₀) (hβ : 1 / 2 < β)
    (hη₀ : η₀ < eta0Max θ₀ (kappaAuto2 b γ) β) :
    0 < (1 / 2) * (θ₀ * kappaAuto2 b γ * (β - 1 / 2) - 10 * η₀) ∧
    (1 / 2) * (θ₀ * kappaAuto3 b γ * (β - 1 / 2) - 10 * η₀) +
      (1 / 2) * θ₀ * (((3 : ℝ) / 2) * (b : ℝ) - 1) * kappaAuto3 b γ * (β - 1 / 2) <
      (1 / 2) * (θ₀ * kappaAuto2 b γ * (β - 1 / 2) - 10 * η₀) := by
  unfold eta0Max at hη₀
  have hk := kappaAuto2_gt_factor_kappaAuto3 b hb γ hγ
  have hβhalf : 0 < β - 1 / 2 := by linarith
  have hscale : 0 < (1 / 2 : ℝ) * θ₀ * (β - 1 / 2) := by positivity
  have hmul := mul_lt_mul_of_pos_right hk hscale
  refine ⟨by linarith, ?_⟩
  linarith

/-- **Main Propagation Theorem 4 (`typeI_newly_opened_strip_nonempty`)**:
    For every `b ≥ 2`, `Spec.D34.FreqOK b γ`, `θ₀ > 0`, `β > 1/2`, there exists an explicit
    modulus exponent `η₀` in the newly opened strip `(eta0Max3, eta0Max2)` where the
    upgraded 2-digit bound gives strictly positive Type I power saving while the 3-digit bound
    yields negative (non-saving) budget. -/
theorem typeI_newly_opened_strip_nonempty (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : FreqOK b γ)
    {θ₀ β : ℝ} (hθ₀ : 0 < θ₀) (hβ : 1 / 2 < β) :
    ∃ η₀ : ℝ,
      eta0Max θ₀ (kappaAuto3 b γ) β < η₀ ∧
      η₀ < eta0Max θ₀ (kappaAuto2 b γ) β ∧
      0 < (1 / 2) * (θ₀ * kappaAuto2 b γ * (β - 1 / 2) - 10 * η₀) ∧
      (1 / 2) * (θ₀ * kappaAuto3 b γ * (β - 1 / 2) - 10 * η₀) < 0 := by
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have he3_pos : 0 < eta0Max θ₀ (kappaAuto3 b γ) β := by
    unfold eta0Max
    have := kappaAuto3_pos b hb γ hγ
    have : 0 < β - 1 / 2 := by linarith
    positivity
  have hgain := eta0Max2_gt_factor_eta0Max3 b hb γ hγ hθ₀ hβ
  have he3_lt_e2 : eta0Max θ₀ (kappaAuto3 b γ) β < eta0Max θ₀ (kappaAuto2 b γ) β := by
    have : 1 < ((3 : ℝ) / 2) * (b : ℝ) := by linarith
    nlinarith
  set η₀ : ℝ := (eta0Max θ₀ (kappaAuto3 b γ) β + eta0Max θ₀ (kappaAuto2 b γ) β) / 2
  refine ⟨η₀, by dsimp only [η₀]; linarith, by dsimp only [η₀]; linarith, ?_, ?_⟩
  · dsimp only [η₀]; unfold eta0Max at *; linarith
  · dsimp only [η₀]; unfold eta0Max at *; linarith

/-! ### Section 4 (One-More-Step Push): Explicit `distInt` Lower Bounds & `Spec.H4S.phiG` Derivative Bridge -/

/-- Jordan-type inequality: `2 * Spec.D34.distInt x ≤ |Real.sin (Real.pi * x)|` for all `x : ℝ`. -/
theorem two_mul_distInt_le_abs_sin_pi (x : ℝ) :
    2 * distInt x ≤ |Real.sin (Real.pi * x)| := by
  set k : ℤ := round x
  set u : ℝ := |x - (k : ℝ)|
  have hu_nonneg : 0 ≤ u := abs_nonneg _
  have hu_le : u ≤ 1 / 2 := abs_sub_round x
  have hsin_eq : |Real.sin (Real.pi * x)| = Real.sin (Real.pi * u) := by
    have hshift : Real.pi * x = Real.pi * (x - (k : ℝ)) + (k : ℝ) * Real.pi := by ring
    rw [hshift, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have habs_sin : |Real.sin (Real.pi * (x - (k : ℝ)))| = Real.sin (Real.pi * |x - (k : ℝ)|) := by
      rcases le_or_gt 0 (x - (k : ℝ)) with hge | hlt
      · rw [abs_of_nonneg hge]
        have harg_nn : 0 ≤ Real.pi * (x - (k : ℝ)) := by positivity
        have harg_le : Real.pi * (x - (k : ℝ)) ≤ Real.pi := by
          have : x - (k : ℝ) ≤ 1 / 2 := by dsimp only [u] at hu_le; rwa [abs_of_nonneg hge] at hu_le
          nlinarith
        exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi harg_nn harg_le)
      · rw [abs_of_neg hlt]
        have hneg_eq : Real.sin (Real.pi * (x - (k : ℝ))) = -Real.sin (Real.pi * -(x - (k : ℝ))) := by
          rw [mul_neg, Real.sin_neg, neg_neg]
        rw [hneg_eq, abs_neg]
        have harg_nn : 0 ≤ Real.pi * -(x - (k : ℝ)) := by nlinarith
        have harg_le : Real.pi * -(x - (k : ℝ)) ≤ Real.pi := by
          have : -(x - (k : ℝ)) ≤ 1 / 2 := by dsimp only [u] at hu_le; rwa [abs_of_neg hlt] at hu_le
          nlinarith
        exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi harg_nn harg_le)
    exact habs_sin
  change 2 * u ≤ |Real.sin (Real.pi * x)|
  rw [hsin_eq]
  have hJ := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * u) (by nlinarith [Real.pi_pos] : Real.pi * u ≤ Real.pi / 2)
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsimp : 2 / Real.pi * (Real.pi * u) = 2 * u := by field_simp [hpi_ne]
  linarith

/-- **One-More-Step Theorem 1 (`kappaAuto2_gt_distInt_sq_bound`)**:
    Explicit closed-form algebraic lower bound on `kappaAuto2 b γ` directly in terms of
    frozen `Spec.D34.distInt (((b : ℝ) - 1) * γ)`:
    `8 * (b - 1) * distInt((b - 1) γ)^2 / (b^4 (b + 1) log b) < kappaAuto2 b γ`. -/
theorem kappaAuto2_gt_distInt_sq_bound (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : FreqOK b γ) :
    8 * ((b : ℝ) - 1) * (distInt (((b : ℝ) - 1) * γ)) ^ 2 /
      ((b : ℝ) ^ 4 * ((b : ℝ) + 1) * Real.log (b : ℝ)) < kappaAuto2 b γ := by
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hbm1 : 0 < (b : ℝ) - 1 := by linarith
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hord := lambda2_lt_lambda3_lt_one_spec b hb γ hγ
  have hl2_lt1 : lambda2 b γ < 1 := lt_trans hord.2.1 hord.2.2
  -- Strict inequality: -log(lambda2) > 1 - lambda2 (since lambda2 ∈ (0, 1) and log t < t - 1 for t ≠ 1)
  have hlog_strict : 1 - lambda2 b γ < -Real.log (lambda2 b γ) := by
    have hlt := Real.log_lt_sub_one_of_pos hord.1 hl2_lt1.ne
    linarith
  have hsin_ge : 4 * (distInt (((b : ℝ) - 1) * γ)) ^ 2 ≤
      Real.sin (Real.pi * (((b : ℝ) - 1) * γ)) ^ 2 := by
    have hJ := two_mul_distInt_le_abs_sin_pi (((b : ℝ) - 1) * γ)
    have hnn : 0 ≤ distInt (((b : ℝ) - 1) * γ) := abs_nonneg _
    have hsq : (2 * distInt (((b : ℝ) - 1) * γ)) ^ 2 ≤ |Real.sin (Real.pi * (((b : ℝ) - 1) * γ))| ^ 2 :=
      pow_le_pow_left₀ (by positivity) hJ 2
    rw [sq_abs] at hsq
    linarith
  have h1ml2_ge :
      16 * ((b : ℝ) - 1) * (distInt (((b : ℝ) - 1) * γ)) ^ 2 / ((b : ℝ) ^ 4 * ((b : ℝ) + 1)) ≤
      1 - lambda2 b γ := by
    unfold lambda2
    have hcoeff : 0 ≤ 4 * ((b : ℝ) - 1) / ((b : ℝ) ^ 4 * ((b : ℝ) + 1)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsin_ge hcoeff
    have hrew : 4 * ((b : ℝ) - 1) / ((b : ℝ) ^ 4 * ((b : ℝ) + 1)) *
        (4 * (distInt (((b : ℝ) - 1) * γ)) ^ 2) =
        16 * ((b : ℝ) - 1) * (distInt (((b : ℝ) - 1) * γ)) ^ 2 / ((b : ℝ) ^ 4 * ((b : ℝ) + 1)) := by
      ring
    linarith
  have hnum_lt :
      16 * ((b : ℝ) - 1) * (distInt (((b : ℝ) - 1) * γ)) ^ 2 / ((b : ℝ) ^ 4 * ((b : ℝ) + 1)) <
      -Real.log (lambda2 b γ) := lt_of_le_of_lt h1ml2_ge hlog_strict
  unfold kappaAuto2
  have hdiv := div_lt_div_of_pos_right hnum_lt (by positivity : 0 < 2 * Real.log (b : ℝ))
  have hrew :
      16 * ((b : ℝ) - 1) * (distInt (((b : ℝ) - 1) * γ)) ^ 2 / ((b : ℝ) ^ 4 * ((b : ℝ) + 1)) /
        (2 * Real.log (b : ℝ)) =
      8 * ((b : ℝ) - 1) * (distInt (((b : ℝ) - 1) * γ)) ^ 2 /
        ((b : ℝ) ^ 4 * ((b : ℝ) + 1) * Real.log (b : ℝ)) := by
    have hd1 : (b : ℝ) ^ 4 * ((b : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hd1, hlogb.ne']
    ring
  linarith

/-- **One-More-Step Theorem 2 (`eta0Max2_gt_distInt_sq_bound`)**:
    Explicit closed-form algebraic lower bound on the upgraded quadratic Type I modulus window
    `eta0Max θ₀ (kappaAuto2 b γ) β` directly in terms of frozen `Spec.D34.distInt`. -/
theorem eta0Max2_gt_distInt_sq_bound (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : FreqOK b γ)
    {θ₀ β : ℝ} (hθ₀ : 0 < θ₀) (hβ : 1 / 2 < β) :
    (4 / 5 : ℝ) * θ₀ * (β - 1 / 2) * ((b : ℝ) - 1) * (distInt (((b : ℝ) - 1) * γ)) ^ 2 /
      ((b : ℝ) ^ 4 * ((b : ℝ) + 1) * Real.log (b : ℝ)) <
    eta0Max θ₀ (kappaAuto2 b γ) β := by
  have hk := kappaAuto2_gt_distInt_sq_bound b hb γ hγ
  unfold eta0Max
  have hpos : 0 < (1 / 10 : ℝ) * θ₀ * (β - 1 / 2) := by
    have : 0 < β - 1 / 2 := by linarith
    positivity
  have hmul := mul_lt_mul_of_pos_right hk hpos
  have hrew :
      8 * ((b : ℝ) - 1) * (distInt (((b : ℝ) - 1) * γ)) ^ 2 /
        ((b : ℝ) ^ 4 * ((b : ℝ) + 1) * Real.log (b : ℝ)) * ((1 / 10 : ℝ) * θ₀ * (β - 1 / 2)) =
      (4 / 5 : ℝ) * θ₀ * (β - 1 / 2) * ((b : ℝ) - 1) * (distInt (((b : ℝ) - 1) * γ)) ^ 2 /
        ((b : ℝ) ^ 4 * ((b : ℝ) + 1) * Real.log (b : ℝ)) := by
    ring
  linarith

/-- Helper: exact finite-sum identity `6 * ∑_{k ∈ Ico 1 b} k * (b - k) = b * (b^2 - 1)`. -/
lemma six_mul_sum_k_mul_sub (b : ℕ) (hb : 1 ≤ b) :
    6 * ∑ k ∈ Finset.Ico 1 b, (k : ℝ) * ((b - k : ℕ) : ℝ) = (b : ℝ) * ((b : ℝ) ^ 2 - 1) := by
  induction b with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => rw [Finset.Ico_self]; norm_num
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hih := ih hm1
      rw [Finset.sum_Ico_succ_top hm1]
      have hshift : ∑ k ∈ Finset.Ico 1 (m + 1), (k : ℝ) * ((m + 2 - k : ℕ) : ℝ) =
          (∑ k ∈ Finset.Ico 1 (m + 1), (k : ℝ) * ((m + 1 - k : ℕ) : ℝ)) +
          ∑ k ∈ Finset.Ico 1 (m + 1), (k : ℝ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_Ico] at hk
        have hsub : m + 2 - k = (m + 1 - k) + 1 := by omega
        rw [hsub]; push_cast; ring
      have hlin : 2 * ∑ k ∈ Finset.Ico 1 (m + 1), (k : ℝ) = (m : ℝ) * ((m : ℝ) + 1) := by
        have hnat : ∑ k ∈ Finset.Ico 1 (m + 1), k = ∑ k ∈ Finset.range (m + 1), k := by
          have : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
            ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [this, Finset.sum_insert (by simp)]; simp
        have hnat_gauss : 2 * ∑ k ∈ Finset.range (m + 1), k = (m + 1) * m := by
          have h := Finset.sum_range_id_mul_two (m + 1)
          rw [Nat.add_sub_cancel] at h; linarith
        have hR : (2 : ℝ) * ∑ k ∈ Finset.range (m + 1), (k : ℝ) =
            ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by
          have h := congrArg (Nat.cast (R := ℝ)) hnat_gauss
          simpa [Nat.cast_sum] using h
        have hcast : ∑ k ∈ Finset.Ico 1 (m + 1), (k : ℝ) =
            ∑ k ∈ Finset.range (m + 1), (k : ℝ) := by
          have h := congrArg (Nat.cast (R := ℝ)) hnat
          simpa [Nat.cast_sum] using h
        rw [hcast]; push_cast at hR; linarith
      have hlast : m + 1 + 1 - (m + 1) = 1 := by omega
      rw [hshift, hlast]; push_cast at hih ⊢; linarith

/-- **One-More-Step Theorem 3 (`hasDerivAt_norm_spec_phiG_sq` & `abs_deriv_norm_spec_phiG_sq_le`)**:
    Propagating `PT-H4-2290C`'s exact derivative and sharp `2 π (b^2 - 1) / (3 b^2)` bound
    directly onto the frozen `Spec.H4S.phiG` squared modulus `t ↦ ‖phiG b ((t + r) / b)‖ ^ 2`. -/
theorem hasDerivAt_norm_spec_phiG_sq (b : ℕ) (hb : 1 ≤ b) (r : ℕ) (t : ℝ) :
    HasDerivAt (fun x => ‖phiG b ((x + (r : ℝ)) / (b : ℝ))‖ ^ 2)
      (q12344_ruelleWDeriv b r t) t := by
  have hfun : (fun x => ‖phiG b ((x + (r : ℝ)) / (b : ℝ))‖ ^ 2) = q12344_ruelleW b r := by
    funext x
    exact (q12344_ruelleW_eq_norm_spec_phiG_sq b hb r x).symm
  rw [hfun]
  have hbne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold q12344_ruelleW q12344_ruelleWDeriv
  have hterm : ∀ k ∈ Finset.Ico 1 b,
      HasDerivAt
        (fun x => ((b - k : ℕ) : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) * (x + (r : ℝ)) / (b : ℝ)))
        (-((2 * Real.pi / (b : ℝ)) * ((k : ℝ) * ((b - k : ℕ) : ℝ) *
          Real.sin (2 * Real.pi * (k : ℝ) * (t + (r : ℝ)) / (b : ℝ))))) t := by
    intro k _
    have hlin : HasDerivAt (fun x : ℝ => 2 * Real.pi * (k : ℝ) * (x + (r : ℝ)) / (b : ℝ))
        (2 * Real.pi * (k : ℝ) / (b : ℝ)) t := by
      have h1 : HasDerivAt (fun x : ℝ => x + (r : ℝ)) 1 t := (hasDerivAt_id t).add_const (r : ℝ)
      simpa using (h1.const_mul (2 * Real.pi * (k : ℝ))).div_const (b : ℝ)
    convert (hlin.cos.const_mul ((b - k : ℕ) : ℝ)) using 1; ring
  have hscaled := ((HasDerivAt.fun_sum hterm).const_mul (2 / (b : ℝ) ^ 2)).const_add (1 / (b : ℝ))
  have hderiv_eq :
      -(4 * Real.pi / (b : ℝ) ^ 3) *
        ∑ k ∈ Finset.Ico 1 b,
          (k : ℝ) * ((b - k : ℕ) : ℝ) * Real.sin (2 * Real.pi * (k : ℝ) * (t + (r : ℝ)) / (b : ℝ)) =
      (2 / (b : ℝ) ^ 2) *
        ∑ k ∈ Finset.Ico 1 b,
          -((2 * Real.pi / (b : ℝ)) * ((k : ℝ) * ((b - k : ℕ) : ℝ) *
            Real.sin (2 * Real.pi * (k : ℝ) * (t + (r : ℝ)) / (b : ℝ)))) := by
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    set S := ∑ k ∈ Finset.Ico 1 b,
      (k : ℝ) * ((b - k : ℕ) : ℝ) * Real.sin (2 * Real.pi * (k : ℝ) * (t + (r : ℝ)) / (b : ℝ))
    field_simp [hbne]; ring
  rw [hderiv_eq]
  exact hscaled

theorem abs_deriv_norm_spec_phiG_sq_le (b : ℕ) (hb : 2 ≤ b) (r : ℕ) (t : ℝ) :
    |q12344_ruelleWDeriv b r t| ≤ 2 * Real.pi * ((b : ℝ) ^ 2 - 1) / (3 * (b : ℝ) ^ 2) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  unfold q12344_ruelleWDeriv
  rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 4 * Real.pi / (b : ℝ) ^ 3)]
  have hsum_le : |∑ k ∈ Finset.Ico 1 b,
      (k : ℝ) * ((b - k : ℕ) : ℝ) * Real.sin (2 * Real.pi * (k : ℝ) * (t + (r : ℝ)) / (b : ℝ))| ≤
      ∑ k ∈ Finset.Ico 1 b, (k : ℝ) * ((b - k : ℕ) : ℝ) := by
    calc |∑ k ∈ Finset.Ico 1 b,
          (k : ℝ) * ((b - k : ℕ) : ℝ) * Real.sin (2 * Real.pi * (k : ℝ) * (t + (r : ℝ)) / (b : ℝ))|
        ≤ ∑ k ∈ Finset.Ico 1 b,
          |(k : ℝ) * ((b - k : ℕ) : ℝ) * Real.sin (2 * Real.pi * (k : ℝ) * (t + (r : ℝ)) / (b : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico 1 b, (k : ℝ) * ((b - k : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) * ((b - k : ℕ) : ℝ))]
          have hsin : |Real.sin (2 * Real.pi * (k : ℝ) * (t + (r : ℝ)) / (b : ℝ))| ≤ 1 :=
            Real.abs_sin_le_one _
          nlinarith [show (0 : ℝ) ≤ (k : ℝ) * ((b - k : ℕ) : ℝ) by positivity]
  have hid := six_mul_sum_k_mul_sub b (by omega)
  have hsum_eq : ∑ k ∈ Finset.Ico 1 b, (k : ℝ) * ((b - k : ℕ) : ℝ) =
      (b : ℝ) * ((b : ℝ) ^ 2 - 1) / 6 := by linarith
  calc (4 * Real.pi / (b : ℝ) ^ 3) *
        |∑ k ∈ Finset.Ico 1 b,
          (k : ℝ) * ((b - k : ℕ) : ℝ) * Real.sin (2 * Real.pi * (k : ℝ) * (t + (r : ℝ)) / (b : ℝ))|
      ≤ (4 * Real.pi / (b : ℝ) ^ 3) * ((b : ℝ) * ((b : ℝ) ^ 2 - 1) / 6) := by
        rw [← hsum_eq]
        exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 2 * Real.pi * ((b : ℝ) ^ 2 - 1) / (3 * (b : ℝ) ^ 2) := by
        field_simp [hbpos.ne']; ring

/-- Orthogonality of `N`-th roots of unity on `Finset.range N` for `Spec.D34.ePhase`. -/
lemma sum_ePhase_div_eq (N : ℕ) (hN : 0 < N) (k : ℤ) :
    ∑ t ∈ Finset.range N, ePhase ((t : ℝ) * (k : ℝ) / (N : ℝ)) =
      if (N : ℤ) ∣ k then (N : ℂ) else 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  by_cases hdiv : (N : ℤ) ∣ k
  · simp only [hdiv, ↓reduceIte]
    rcases hdiv with ⟨m, rfl⟩
    have hterm : ∀ t ∈ Finset.range N, ePhase ((t : ℝ) * ((N : ℤ) * m : ℤ) / (N : ℝ)) = 1 := by
      intro t _
      have harg : (t : ℝ) * ((N : ℤ) * m : ℤ) / (N : ℝ) = ((t : ℤ) * m : ℤ) := by
        push_cast; field_simp [hN0]
      rw [harg, ePhase_int]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · simp only [hdiv, ↓reduceIte]
    set z : ℂ := ePhase ((k : ℝ) / (N : ℝ)) with hz_def
    have hz_pow : ∀ t : ℕ, ePhase ((t : ℝ) * (k : ℝ) / (N : ℝ)) = z ^ t := by
      intro t
      induction t with
      | zero => simp [ePhase_zero]
      | succ t ih =>
        rw [pow_succ, ← ih, hz_def, ← ePhase_add]
        congr 1; push_cast; ring
    have hz_N : z ^ N = 1 := by
      rw [← hz_pow N]
      have harg : (N : ℝ) * (k : ℝ) / (N : ℝ) = (k : ℝ) := by field_simp [hN0]
      rw [harg, ePhase_int]
    have hz_ne : z ≠ 1 := by
      intro h1
      rw [hz_def, ePhase, Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨m, hm⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hkn : (((k : ℝ) / (N : ℝ) : ℝ) : ℂ) = (m : ℂ) := by
        apply mul_left_cancel₀ hpi
        calc (2 * Real.pi * Complex.I) * (((k : ℝ) / (N : ℝ) : ℝ) : ℂ)
            = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
          _ = (2 * Real.pi * Complex.I) * (m : ℂ) := by ring
      have hknR : (k : ℝ) / (N : ℝ) = (m : ℝ) := by exact_mod_cast hkn
      have hkm : (k : ℝ) = (N : ℝ) * (m : ℝ) := by rw [(div_eq_iff hN0).mp hknR, mul_comm]
      exact hdiv ⟨m, by exact_mod_cast hkm⟩
    calc ∑ t ∈ Finset.range N, ePhase ((t : ℝ) * (k : ℝ) / (N : ℝ))
        = ∑ t ∈ Finset.range N, z ^ t := Finset.sum_congr rfl (fun t _ => hz_pow t)
      _ = (z ^ N - 1) / (z - 1) := geom_sum_eq hz_ne N
      _ = 0 := by rw [hz_N, sub_self, zero_div]

/-- **Spec-Adapted Parseval Identity for `Q12275.fourierCoeff`**:
    `∑_{t < b^W} ‖Q12275.fourierCoeff b γ W t‖^2 = 1`, proved directly in terms of frozen
    `Spec.D34.digitSum` and `Spec.D34.ePhase`. -/
theorem spec_parseval_q12275_fourierCoeff (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (W : ℕ) :
    ∑ t ∈ Finset.range (b ^ W), ‖q12275_fourierCoeff b γ W t‖ ^ 2 = 1 := by
  set N := b ^ W
  have hNpos : 0 < N := pow_pos (by omega) W
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hNC : ((b : ℂ) ^ W) = (N : ℂ) := by dsimp only [N]; push_cast; rfl
  have hNR : ((b : ℝ) ^ W) = (N : ℝ) := by dsimp only [N]; push_cast; rfl
  have hC : ((∑ t ∈ Finset.range N, ‖q12275_fourierCoeff b γ W t‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum]
    have hterm : ∀ t ∈ Finset.range N,
        ((‖q12275_fourierCoeff b γ W t‖ ^ 2 : ℝ) : ℂ) =
        (1 / (N : ℂ) ^ 2) * ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
          ePhase (γ * ((digitSum b n : ℝ) - (digitSum b m : ℝ))) *
            ePhase ((t : ℝ) * ((m : ℤ) - (n : ℤ) : ℤ) / (N : ℝ)) := by
      intro t _
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      unfold q12275_fourierCoeff
      simp only [q12275_e_eq_ePhase]
      rw [hNC, hNR, map_mul, map_inv₀, Complex.conj_natCast, map_sum]
      have hconj : ∀ m ∈ Finset.range N,
          starRingEnd ℂ (ePhase (γ * (q12275_sb b (m : ℤ) : ℝ) - ((m * t : ℕ) : ℝ) / (N : ℝ))) =
          ePhase (-(γ * (digitSum b m : ℝ)) + (t : ℝ) * (m : ℝ) / (N : ℝ)) := by
        intro m _
        rw [q12275_sb_eq_spec_digitSum, ← ePhase_neg]
        congr 1; push_cast; ring
      rw [Finset.sum_congr rfl hconj]
      rw [show (N : ℂ)⁻¹ * (∑ u ∈ Finset.range N,
            ePhase (γ * (q12275_sb b (u : ℤ) : ℝ) - ((u * t : ℕ) : ℝ) / (N : ℝ))) *
          ((N : ℂ)⁻¹ * ∑ m ∈ Finset.range N,
            ePhase (-(γ * (digitSum b m : ℝ)) + (t : ℝ) * (m : ℝ) / (N : ℝ))) =
          (1 / (N : ℂ) ^ 2) *
            ((∑ u ∈ Finset.range N,
              ePhase (γ * (q12275_sb b (u : ℤ) : ℝ) - ((u * t : ℕ) : ℝ) / (N : ℝ))) *
             (∑ m ∈ Finset.range N,
              ePhase (-(γ * (digitSum b m : ℝ)) + (t : ℝ) * (m : ℝ) / (N : ℝ)))) by ring]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [q12275_sb_eq_spec_digitSum, ← ePhase_add, ← ePhase_add]
      congr 1; push_cast; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
    have hswap : ∀ n ∈ Finset.range N,
        ∑ t ∈ Finset.range N, ∑ m ∈ Finset.range N,
          ePhase (γ * ((digitSum b n : ℝ) - (digitSum b m : ℝ))) *
            ePhase ((t : ℝ) * ((m : ℤ) - (n : ℤ) : ℤ) / (N : ℝ)) = (N : ℂ) := by
      intro n hn
      have hn_lt : n < N := Finset.mem_range.mp hn
      rw [Finset.sum_comm]
      have hinner : ∀ m ∈ Finset.range N,
          ∑ t ∈ Finset.range N,
            ePhase (γ * ((digitSum b n : ℝ) - (digitSum b m : ℝ))) *
              ePhase ((t : ℝ) * ((m : ℤ) - (n : ℤ) : ℤ) / (N : ℝ)) =
          if m = n then (N : ℂ) else 0 := by
        intro m hm
        have hm_lt : m < N := Finset.mem_range.mp hm
        rw [← Finset.mul_sum, sum_ePhase_div_eq N hNpos]
        have hiff : ((N : ℤ) ∣ (m : ℤ) - (n : ℤ)) ↔ m = n := by
          constructor
          · rintro ⟨q, hq⟩
            have hq0 : q = 0 := by nlinarith
            subst hq0; omega
          · rintro rfl; simp
        by_cases heq : m = n
        · simp only [heq, sub_self, dvd_zero, ↓reduceIte, mul_zero, ePhase_zero, one_mul]
        · simp only [show ¬ ((N : ℤ) ∣ (m : ℤ) - (n : ℤ)) from fun hd => heq (hiff.mp hd), heq, ↓reduceIte, mul_zero]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range N) n]
      simp only [hn, ↓reduceIte]
    rw [Finset.sum_congr rfl hswap, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hNne]
  exact_mod_cast hC

#print axioms freqOK_iff_H4T
#print axioms freqOK_iff_distInt_pos
#print axioms q12275_sb_eq_spec_digitSum
#print axioms q12344_digitSum_eq_spec_mod
#print axioms q12344_digitSum_eq_spec_of_lt
#print axioms q12275_phi_eq_norm_spec_phiG
#print axioms spec_ruelleOp_eq_sum_q12275_phi
#print axioms q12344_gHat_eq_q12275_fourierCoeff
#print axioms q12344_ruelleW_eq_norm_spec_phiG_sq
#print axioms lambda2_pos
#print axioms lambda3_pos
#print axioms lambda2_lt_lambda3_lt_one_spec
#print axioms kappaAuto2_gt_factor_kappaAuto3
#print axioms eta0Max2_gt_factor_eta0Max3
#print axioms eta0Max2_pos
#print axioms typeI_net_saving_upgrade
#print axioms typeI_newly_opened_strip_nonempty
#print axioms two_mul_distInt_le_abs_sin_pi
#print axioms kappaAuto2_gt_distInt_sq_bound
#print axioms eta0Max2_gt_distInt_sq_bound
#print axioms hasDerivAt_norm_spec_phiG_sq
#print axioms abs_deriv_norm_spec_phiG_sq_le
#print axioms spec_parseval_q12275_fourierCoeff

end Intake.Q12390.SpecAdapter
