import DigitSums.H4P.HL.E.PSharpMajor
import DigitSums.H4P.HL.E.PSharpMinor
import DigitSums.H4P.HL.E.R13_MajorSingular
import DigitSums.H4P.HL.E.R13_SWArc
import DigitSums.H4P.HL.E.R13_ParsevalSharp

/-!
# `lem:parseval-sharp` (Paper 4 v7.6, l.260–267), PROVED as frozen

`parsevalSharpFull` proves `PSharpDefs.ParsevalSharpFull d k η w` (the full v7.6 statement:
every `L₀ ≥ 1` with `H^k W^{-C₁} ≤ q L₀ ≤ H^k`, the all-center bound assumed only at `A = 10`
and at the scale `V = H^k`, `W ≤ (log log X)^{1/100}`), from

* the accepted Input `H4P.HL.D.Inputs.SiegelWalfisz` (major arcs, via seat r13's proved
  `SWArc.sWtoArcApprox` and `R13Major.arcL2_of_arcApprox`), and
* the lemma's own hypothesis `AllCenterAtHk d k η` (`eq:all-center-L2` at `V = H^k`, `A = 10`).

The proof is l.269–292: exact Parseval (`R13.psiT_eq_integral`), the split
`𝔐' × 𝔐'` / "by symmetry `β ∈ 𝔪'`" (`R13.split_le`), the minor arcs (`PSharp.minorGen`), the
major arcs (`PSharp.majorGen`), and `∫|f̂|² ≪ X' (log X)²` (`R13.integral_Fsq`,
`R13.sum_fZ_sq_le`). The passage from the `(y, z)`-sum to `L₀^{-2} ∑_{t,t'} c_f(q(t'−t))²`
("extending `|y| < X'` to all `y` adds only nonnegative terms") is D's `R13.sum_avgT_sq_le`.

`parsevalSharpFull_of_level` is the same under the theorem-level hypothesis `AllCenterL2 θ`
(`θ ∈ [0, 1/3)`, `kη > θ`), through `allCenterAtHk_of_level`.
-/

open Finset MeasureTheory Filter Topology Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3
open H4P.HL.E.R13 (Fsq Kq majP psiT_eq_integral split_le continuous_Fsq Fsq_nonneg Fsq_le
  continuous_Kq Kq_nonneg Kq_le_one Kq_neg measurableSet_majP integral_Fsq sum_fZ_sq_le tail_le
  shift_bound)

namespace H4P.HL.E.PSharp

set_option maxHeartbeats 1600000 in
/-- **`lem:parseval-sharp` (Paper 4 v7.6, l.260–267), as frozen.** Hypotheses: `d ≥ 2`,
`1 ≤ k ≤ d`, `θ ∈ [0, 1/3)`, `η ∈ (0, 1/d]`, `kη > θ`, `eq:all-center-L2` at scale `V = H^k`
with `A = 10` (`AllCenterAtHk`), `w → ∞` with `W ≤ (log log X)^{1/100}`; Input: Siegel–Walfisz.
(`d ≥ 2`, `θ < 1/3`, `η ≤ 1/d` are not used by the proof.) -/
theorem parsevalSharpFull (hSW : H4P.HL.D.Inputs.SiegelWalfisz) {d k : ℕ} (_hd : 2 ≤ d)
    (hk1 : 1 ≤ k) (hkd : k ≤ d) {θ η : ℝ} (hθ0 : 0 ≤ θ) (_hθ : θ < 1 / 3)
    (_hη : η ≤ 1 / (d : ℝ)) (hkη : θ < k * η) (hAC : AllCenterAtHk d k η)
    {w : ℝ → ℕ} (hw : Tendsto w atTop atTop) (hW : WSmall w) :
    ParsevalSharpFull d k η w := by
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hη0 : 0 < η := by
    by_contra h
    push Not at h
    nlinarith
  have hkη0 : 0 < (k : ℝ) * η := by positivity
  intro Q₀ B₀ C₁ ε hε
  have hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X := by
    filter_upwards [ev_Wpow_le_log hW 1] with X hX
    simpa using hX
  have hArc : H4P.HL.E.R13Major.ArcL2 d k w :=
    H4P.HL.E.R13Major.arcL2_of_arcApprox d k w
      (H4P.HL.E.R13.SWArc.sWtoArcApprox hSW d k hk1 hkd w hw hWlog)
  obtain ⟨ba, Da, hba, hDa, hmin⟩ := minorGen d k η w hW hAC Q₀ B₀ C₁
  obtain ⟨C₂, hmaj⟩ := majorGen d k w hw hWlog hArc ba Da hba hDa Q₀ B₀ (ε / 2) (half_pos hε)
  set c : ℕ := ⌈|C₁|⌉₊ with hcdef
  have hC₁c : -(c : ℝ) ≤ -C₁ := by
    have h2 : |C₁| ≤ (c : ℝ) := Nat.le_ceil _
    linarith [le_abs_self C₁]
  set C₂p : ℝ := max C₂ 0 with hC₂p
  have hL0ev := H4P.HL.E.R13Major.eventually_logpow_le (Q₀ * C₂p) (ba * 4 + 1) ((k : ℝ) * η)
    hkη0
  have hlogk : ∀ᶠ X : ℝ in atTop, Real.log X ^ k ≤ X := by
    filter_upwards [(Real.isLittleO_pow_log_id_atTop (n := k)).bound one_pos,
      eventually_ge_atTop (1 : ℝ)] with X hX hX1
    simp only [id, one_mul, Real.norm_eq_abs] at hX
    have := (le_abs_self (Real.log X ^ k)).trans hX
    rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ X)] at this
  have hbig : ∀ᶠ X : ℝ in atTop,
      ((d : ℝ) + 2) * Real.log 2 + 1 + 2 ^ (d + 5) / ε ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  filter_upwards [hmin, hmaj, hWlog, ev_Wpow_le_log hW (c + B₀), eventually_ge_atTop (1 : ℝ),
    hlogk, hbig, hL0ev] with X h1 h2 h3 hWcB hX1 hlk hlb hL0X
  intro H hH1 hH2 b r hadm q' hq' ς hς L₀ hL₀1 hwin hwin2 Z
  -- constants
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd0 : (0 : ℝ) ≤ ((d : ℝ) + 2) * Real.log 2 := mul_nonneg (by positivity) hlog2.le
  have hε' : 0 < 2 ^ (d + 5) / ε := div_pos (by positivity) hε
  have hLg1 : 1 ≤ Real.log X := by linarith
  have hLgε : 2 ^ (d + 5) / ε ≤ Real.log X := by linarith
  have hWp : (0 : ℝ) < primorial (w X) := by exact_mod_cast HL2a.primorial_pos (w X)
  have hW1 : (1 : ℝ) ≤ primorial (w X) := by exact_mod_cast HL2a.primorial_pos (w X)
  have hX0 : 0 < X := by linarith
  have hP : 0 < D.R15.Xp (w X) X := by
    unfold D.R15.Xp; exact div_pos hX0 hWp
  -- the admissible pair: `1 ≤ r ≤ W`, `b < W`
  have hrb := (Finset.mem_filter.1 hadm).1
  rw [Finset.mem_product] at hrb
  have hr := Finset.mem_Icc.1 hrb.1
  have hbW := Finset.mem_range.1 hrb.2
  have hbk : (b : ℝ) + (shift r k : ℕ) ≤ 2 ^ (d + 1) * X :=
    shift_bound d k b r (primorial (w X)) X hX1 hbW hr.2 h3 hlk
  -- `ℓ = log(2^{d+2} X)`
  have hℓeq : Real.log (2 ^ (d + 2) * X) = ((d : ℝ) + 2) * Real.log 2 + Real.log X := by
    rw [Real.log_mul (by positivity) (ne_of_gt hX0), Real.log_pow]
    push_cast; ring
  have hℓ0 : 0 ≤ Real.log (2 ^ (d + 2) * X) + 1 := by rw [hℓeq]; linarith
  have hℓ : Real.log (2 ^ (d + 2) * X) + 1 ≤ 2 * Real.log X := by rw [hℓeq]; linarith
  -- the modulus
  set qn : ℕ := q' * primorial (w X) ^ ς with hqn
  have hq1 : 1 ≤ qn :=
    Nat.succ_le_of_lt (Nat.mul_pos (by have := (Finset.mem_Icc.1 hq').1; omega)
      (pow_pos (HL2a.primorial_pos _) _))
  -- `L₀ ≥ C₂ (log X)^{4 b_arc}` (for the major arcs)
  have hL0big : C₂ * Real.log X ^ (ba * 4) ≤ (L₀ : ℝ) := by
    set L := Real.log X with hL
    have hL0 : 0 < L := by linarith
    set W : ℝ := (primorial (w X) : ℝ) with hWdef
    have hqW : (qn : ℝ) ≤ (Q₀ : ℝ) * W ^ B₀ := by
      have hq'Q : (q' : ℝ) ≤ Q₀ := by exact_mod_cast (Finset.mem_Icc.1 hq').2
      rw [hqn]; push_cast
      exact mul_le_mul hq'Q (pow_le_pow_right₀ hW1 (Finset.mem_Icc.1 hς).2) (by positivity)
        (Nat.cast_nonneg _)
    have hHk : X ^ ((k : ℝ) * η) ≤ (H : ℝ) ^ k := by
      rw [mul_comm, Real.rpow_mul hX0.le, Real.rpow_natCast]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hX0.le _) hH1 k
    have hWc : (1 : ℝ) / W ^ c ≤ W ^ (-C₁) := by
      rw [← Real.rpow_natCast, one_div, ← Real.rpow_neg hWp.le]
      exact Real.rpow_le_rpow_of_exponent_le hW1 hC₁c
    have hWcB' : W ^ c * W ^ B₀ ≤ L := by rw [← pow_add]; exact hWcB
    have hWc0 : 0 < W ^ c := pow_pos hWp c
    -- `X^{kη} ≤ W^c · q L₀ ≤ W^c Q₀ W^{B₀} L₀ ≤ Q₀ L L₀`
    have key : X ^ ((k : ℝ) * η) ≤ (Q₀ : ℝ) * L * (L₀ : ℝ) := by
      have s1 : X ^ ((k : ℝ) * η) / W ^ c ≤ (qn : ℝ) * L₀ := by
        calc X ^ ((k : ℝ) * η) / W ^ c ≤ (H : ℝ) ^ k * (1 / W ^ c) := by
              rw [mul_one_div]; exact div_le_div_of_nonneg_right hHk hWc0.le
          _ ≤ (H : ℝ) ^ k * W ^ (-C₁) := mul_le_mul_of_nonneg_left hWc (by positivity)
          _ ≤ (qn : ℝ) * L₀ := hwin
      rw [div_le_iff₀ hWc0] at s1
      calc X ^ ((k : ℝ) * η) ≤ (qn : ℝ) * L₀ * W ^ c := s1
        _ ≤ (Q₀ : ℝ) * W ^ B₀ * L₀ * W ^ c := by gcongr
        _ = (Q₀ : ℝ) * (W ^ c * W ^ B₀) * L₀ := by ring
        _ ≤ (Q₀ : ℝ) * L * L₀ := by gcongr
    -- `Q₀ C₂p L^{4ba+1} ≤ X^{kη}`
    have hL0X' : Q₀ * C₂p * L ^ (ba * 4 + 1) ≤ X ^ ((k : ℝ) * η) := hL0X
    have e1 : L ^ (ba * 4 + 1) = L ^ (ba * 4) * L := by rw [Real.rpow_add hL0, Real.rpow_one]
    rw [e1] at hL0X'
    have hQ0pos : 0 < (Q₀ : ℝ) := by
      have := (Finset.mem_Icc.1 hq').1
      have : 1 ≤ Q₀ := le_trans this (Finset.mem_Icc.1 hq').2
      exact_mod_cast this
    have s2 : (Q₀ : ℝ) * L * (C₂p * L ^ (ba * 4)) ≤ (Q₀ : ℝ) * L * (L₀ : ℝ) := by
      have : (Q₀ : ℝ) * L * (C₂p * L ^ (ba * 4)) = Q₀ * C₂p * (L ^ (ba * 4) * L) := by ring
      rw [this]; linarith
    have s3 : C₂p * L ^ (ba * 4) ≤ (L₀ : ℝ) := le_of_mul_le_mul_left s2 (by positivity)
    have s4 : C₂ * L ^ (ba * 4) ≤ C₂p * L ^ (ba * 4) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hL0.le _)
    linarith
  -- R13.1: exact Parseval
  have hfs := D.R13.fZ_support d k (w X) b r X hX0
  have hle := D.R13.sum_avgT_sq_le (D.R13.Sf d (w X) X) (D.R15.fZ d k (w X) b r X) hfs qn L₀
    (Icc 1 L₀) (yWin (D.R15.Xp (w X) X)) Z
  rw [psiT_eq_integral _ _ hfs _ _ hq1] at hle
  -- R13.4 with the minor arcs
  have hsplit := split_le (Fsq (D.R13.Sf d (w X) X) (D.R15.fZ d k (w X) b r X))
    (Kq qn L₀) (continuous_Fsq _ _) (Fsq_nonneg _ _) _ (Fsq_le _ _)
    (continuous_Kq _ _) (Kq_nonneg _ _) (Kq_le_one _ _) (Kq_neg _ _)
    (majP X (D.R15.Xp (w X) X) ba Da) (measurableSet_majP _ _ _ _) _
    (h1 H hH1 hH2 b r hadm q' hq' ς hς L₀ hL₀1 hwin)
  -- the major arcs
  have hM := h2 b r hadm q' hq' ς hς L₀ hL0big
  -- R13.3
  have hI : (∫ α in (0 : ℝ)..1, Fsq (D.R13.Sf d (w X) X) (D.R15.fZ d k (w X) b r X) α) ≤
      2 ^ (d + 1) * D.R15.Xp (w X) X * (Real.log (2 ^ (d + 2) * X) + 1) ^ 2 := by
    rw [integral_Fsq]
    exact sum_fZ_sq_le d k (w X) b r X hX1 hbk
  have htail := tail_le d ε (D.R15.Xp (w X) X) (Real.log X) (Real.log (2 ^ (d + 2) * X)) _
    hε hP.le hLg1 hLgε hℓ0 hℓ hI
  have hPsi : ∑ y ∈ yWin (D.R15.Xp (w X) X), ∑ z ∈ Z,
      D.R13.avgT qn L₀ (Icc 1 L₀) (D.R15.fZ d k (w X) b r X) y z ^ 2 ≤
        ε * D.R15.Xp (w X) X ^ 2 := by linarith
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  refine le_of_eq_of_le ?_ hPsi
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  simp only [D.R13.avgT]

/-- **`lem:parseval-sharp` under the theorem-level hypothesis `AllCenterL2 θ`** (as it is used
in the proof of `thm:reduction`). -/
theorem parsevalSharpFull_of_level (hSW : H4P.HL.D.Inputs.SiegelWalfisz) {d k : ℕ} (hd : 2 ≤ d)
    (hk1 : 1 ≤ k) (hkd : k ≤ d) {θ η : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 3) (hη0 : 0 < η)
    (hη : η ≤ 1 / (d : ℝ)) (hkη : θ < k * η) (hL : AllCenterL2 θ)
    {w : ℝ → ℕ} (hw : Tendsto w atTop atTop) (hW : WSmall w) :
    ParsevalSharpFull d k η w :=
  parsevalSharpFull hSW hd hk1 hkd hθ0 hθ hη hkη (allCenterAtHk_of_level hL hk1 hkd hη0 hkη) hw hW

end H4P.HL.E.PSharp
