import DigitSums.H4P.HL.E.R8_Strip
import DigitSums.H4P.HL.E.R8_SecondMoment

/-!
# Node R8 (Duet E, seat R8b): the elementary parameter facts `ParamFacts`, `GBParams`,
`StripParams`

Paper: `H4-final-v7.3.tex`, `lem:majorant-m4` l.294–296 (parameters), l.317 (range of the
arguments), l.407 (boundary strip). The three statements are the open elementary sub-nodes
R8.6' (`E/R8_Majorant.lean`), R8.8a-par (`E/R8_GoodBound.lean`) and R8.8b-par
(`E/R8_Strip.lean`) of the earlier Duet E seat.

STATUS: COMPILED by seat r8 on 2026-12-18 (Lean v4.37.0-rc1, rc=0, no `sorry`; `#print axioms` of
the main results: propext, Classical.choice, Quot.sound; see /home/claude/gatetools/ax-r8.lean).

## Hypotheses on `w`

All three use only `w(X) → ∞` and `W = primorial w ≤ log X` (D's `hWlog`, which R15 already
assumes); `ParamFacts` also uses `w ≤ (log log X)/2`, which follows from the paper's
`W ≤ (log log X)^{1/100}` (`w ≤ W`, R14's `wCap_spec`). `GBParams` uses `d ≥ 2`, `κ ≤ 1` (the
paper has `d ≥ 2`, `κ ≤ (32 L_max)⁻¹`) and holds for every `B ≥ 4/(κη)`. `StripParams` uses
R14's `KappaData.Admissible κ'` (only `D_*/κ' > B_Pel + 1`).

## Results

* `twoHp_ge` : `X^{η/2} ≤ H_*' = 2H'` (from `X^η ≤ H`, `W ≤ log X ≤ X^{η/2}`).
* `paramFacts_of` : `ParamFacts d η κ w` (R8.6').
* `gbParams_of` : `GBParams d η κ B w` for `B ≥ 4/(κη)` (R8.8a-par).
* `stripParams_of` : `StripParams K κ' d k η w` (R8.8b-par).
-/

open Finset Filter Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8 H4P.HL.E.R8

namespace H4P.HL.E.R8b

/-! ## Basic size facts -/

/-- `X^{η/2} ≤ 2H'` from `X^η ≤ H`, `W ≤ log X ≤ X^{η/2}` and `H' ≥ 1`. -/
theorem twoHp_ge {X η : ℝ} {w H : ℕ} (hX0 : 0 < X) (hW : (primorial w : ℝ) ≤ Real.log X)
    (hlogX : Real.log X ≤ X ^ (η / 2)) (hH1 : X ^ η ≤ (H : ℝ)) (hHp : 1 ≤ Hp w H) :
    X ^ (η / 2) ≤ 2 * (Hp w H : ℝ) := by
  have hW0 : (0 : ℝ) < primorial w := by exact_mod_cast HL2a.primorial_pos w
  have hfl2 : (H : ℝ) / primorial w ≤ 2 * (Hp w H : ℝ) := by
    have h1 : (H : ℝ) / primorial w < (Hp w H : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (1 : ℝ) ≤ Hp w H := by exact_mod_cast hHp
    linarith
  have hsplit : X ^ η = X ^ (η / 2) * X ^ (η / 2) := by
    rw [← Real.rpow_add hX0, add_halves]
  have hpos : 0 ≤ X ^ (η / 2) := Real.rpow_nonneg hX0.le _
  have hmul : X ^ (η / 2) * primorial w ≤ H := by
    calc X ^ (η / 2) * (primorial w : ℝ) ≤ X ^ (η / 2) * X ^ (η / 2) :=
          mul_le_mul_of_nonneg_left (hW.trans hlogX) hpos
      _ = X ^ η := hsplit.symm
      _ ≤ H := hH1
  calc X ^ (η / 2) ≤ (H : ℝ) / primorial w := by rw [le_div_iff₀ hW0]; exact hmul
    _ ≤ _ := hfl2

/-- `(κη/2) log X ≤ log R` (`R = (2H')^κ`). -/
theorem log_Rpar_ge {X η κ : ℝ} {w H : ℕ} (hX0 : 0 < X) (hκ : 0 ≤ κ)
    (h2Hp : X ^ (η / 2) ≤ 2 * (Hp w H : ℝ)) :
    κ * η / 2 * Real.log X ≤ Real.log (Rpar κ w H) := by
  have hXη : 0 < X ^ (η / 2) := Real.rpow_pos_of_pos hX0 _
  have h2 : 0 < 2 * (Hp w H : ℝ) := hXη.trans_le h2Hp
  have hl : η / 2 * Real.log X ≤ Real.log (2 * (Hp w H : ℝ)) := by
    have := Real.log_le_log hXη h2Hp
    rwa [Real.log_rpow hX0] at this
  unfold Rpar
  rw [Real.log_rpow h2]
  calc κ * η / 2 * Real.log X = κ * (η / 2 * Real.log X) := by ring
    _ ≤ κ * Real.log (2 * (Hp w H : ℝ)) := mul_le_mul_of_nonneg_left hl hκ

/-- `X^{κη/2} ≤ R`. -/
theorem Rpar_ge {X η κ : ℝ} {w H : ℕ} (hX0 : 0 < X) (hκ : 0 ≤ κ)
    (h2Hp : X ^ (η / 2) ≤ 2 * (Hp w H : ℝ)) :
    X ^ (κ * η / 2) ≤ Rpar κ w H := by
  have hXη : 0 < X ^ (η / 2) := Real.rpow_pos_of_pos hX0 _
  unfold Rpar
  calc X ^ (κ * η / 2) = (X ^ (η / 2)) ^ κ := by
        rw [← Real.rpow_mul hX0.le]; congr 1; ring
    _ ≤ (2 * (Hp w H : ℝ)) ^ κ := Real.rpow_le_rpow hXη.le h2Hp hκ

/-- `log X ≤ X^{η/2}` from `ev_logs (η/2)`. -/
theorem log_le_of_ev {X η : ℝ} (hlog : 1 ≤ Real.log X)
    (h3 : 4 * Real.log X ^ ((0 : ℝ) + 1) ≤ X ^ η) : Real.log X ≤ X ^ η := by
  rw [zero_add, Real.rpow_one] at h3
  linarith

/-! ## R8.6': `ParamFacts` -/

/-- **R8.6' (`ParamFacts`).** For `d ≥ 1`, `η, κ > 0`, `w → ∞`, `W ≤ log X` and
`w ≤ (log log X)/2`: for large `X`, uniformly, `w ≥ w₀`, `R ≥ R₀` and `w ≤ log log R`. -/
theorem paramFacts_of {d : ℕ} (hd : 1 ≤ d) {η κ : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    {w : ℝ → ℕ} (hw : Tendsto w atTop atTop)
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X)
    (hwll : ∀ᶠ X : ℝ in atTop, (w X : ℝ) ≤ Real.log (Real.log X) / 2) :
    ParamFacts d η κ w := by
  intro w₀ R₀
  have hc : 0 < κ * η / 2 := by positivity
  filter_upwards [hw.eventually_ge_atTop w₀, hWlog, hwll, ev_logs η hη 0,
    ev_logs (η / 2) (by positivity) 0, (tendsto_rpow_atTop hc).eventually_ge_atTop R₀,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop
      (-(2 * Real.log (κ * η / 2)))] with X hw0 hWX hwX hl1 hl2 hR0 hll
  intro H b r hv
  obtain ⟨hlog, h2, h3⟩ := hl1
  obtain ⟨-, -, h3'⟩ := hl2
  obtain ⟨hH1, hH2, -⟩ := hv
  obtain ⟨hX0, -, -, hHp3, -, -, -⟩ :=
    inst_facts d hd X η 0 le_rfl (w X) H hlog h2 h3 hWX hH1 hH2
  have hlogX : Real.log X ≤ X ^ (η / 2) := log_le_of_ev hlog h3'
  have h2Hp := twoHp_ge hX0 hWX hlogX hH1 (by omega)
  have hRge := Rpar_ge hX0 hκ.le h2Hp
  have hlogR := log_Rpar_ge hX0 hκ.le h2Hp
  have hL0 : 0 < Real.log X := by linarith
  have hpos : 0 < κ * η / 2 * Real.log X := by positivity
  have hll' : Real.log (κ * η / 2) + Real.log (Real.log X) ≤
      Real.log (Real.log (Rpar κ (w X) H)) := by
    rw [← Real.log_mul hc.ne' hL0.ne']
    exact Real.log_le_log hpos hlogR
  have hll2 : -(2 * Real.log (κ * η / 2)) ≤ Real.log (Real.log X) := hll
  refine ⟨hw0, hR0.trans hRge, ?_⟩
  linarith

/-! ## R8.8a-par: `GBParams` -/

/-- `b_j ≤ 2 W^d` for an admissible pair and `j ≤ d`. -/
theorem bJ_le {d w b r j : ℕ} (hd : 1 ≤ d) (hadm : (r, b) ∈ C3.R5BU.admPairsBU d w)
    (hj : j ≤ d) : (bJ b r j : ℝ) ≤ 2 * (primorial w : ℝ) ^ d := by
  have hmem := (mem_filter.mp hadm).1
  rw [mem_product] at hmem
  obtain ⟨hr, hb⟩ := hmem
  have hr' := (mem_Icc.mp hr).2
  have hb' : b < primorial w := mem_range.mp hb
  have hW1 : 1 ≤ primorial w := HL2a.primorial_pos w
  have hsh : shift r j ≤ primorial w ^ d := by
    unfold shift
    split_ifs
    · exact Nat.zero_le _
    · exact (Nat.pow_le_pow_left hr' j).trans (Nat.pow_le_pow_right hW1 hj)
  have hWd : primorial w ≤ primorial w ^ d := Nat.le_self_pow (by omega) _
  have : bJ b r j ≤ 2 * primorial w ^ d := by unfold bJ; omega
  exact_mod_cast this

/-- **R8.8a-par (`GBParams`)** for every `B ≥ 4/(κη)`, with `d ≥ 2`, `0 < κ ≤ 1`, `η > 0`,
`W ≤ log X`. -/
theorem gbParams_of {d : ℕ} (hd : 2 ≤ d) {η κ B : ℝ} (hη : 0 < η) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hB : 4 / (κ * η) ≤ B) {w : ℝ → ℕ}
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) :
    GBParams d η κ B w := by
  have hc : 0 < κ * η / 2 := by positivity
  have hpowlog := (isLittleO_pow_log_id_atTop (n := d)).bound one_pos
  filter_upwards [hWlog, ev_logs η hη 0, ev_logs (η / 2) (by positivity) 0, hpowlog,
    eventually_ge_atTop ((2 : ℝ) ^ (d + 2) + 6)] with X hWX hl1 hl2 hpl hXbig
  intro H b r hv
  obtain ⟨hlog, h2, h3⟩ := hl1
  obtain ⟨-, -, h3'⟩ := hl2
  obtain ⟨hH1, hH2, hadm⟩ := hv
  obtain ⟨hX0, hXp1, -, hHp3, -, hNsX, hNs1⟩ :=
    inst_facts d (by omega) X η 0 le_rfl (w X) H hlog h2 h3 hWX hH1 hH2
  have hlogX : Real.log X ≤ X ^ (η / 2) := log_le_of_ev hlog h3'
  have h2Hp := twoHp_ge hX0 hWX hlogX hH1 (by omega)
  have hlogR := log_Rpar_ge hX0 hκ.le h2Hp
  have hW0 : (0 : ℝ) < primorial (w X) := by exact_mod_cast HL2a.primorial_pos (w X)
  have hW1 : (1 : ℝ) ≤ primorial (w X) := by exact_mod_cast HL2a.primorial_pos (w X)
  have h2p : (2 : ℝ) ^ (d + 2) ≥ 0 := by positivity
  have hX4 : (4 : ℝ) ≤ X := by linarith
  -- `(log X)^d ≤ X`
  have hlogd : Real.log X ^ d ≤ X := by
    have h := hpl
    simp only [Real.norm_eq_abs, id, one_mul] at h
    calc Real.log X ^ d ≤ |Real.log X ^ d| := le_abs_self _
      _ ≤ |X| := h
      _ = X := abs_of_pos hX0
  -- `2H' ≤ X` (`H ≤ X^{1/d} ≤ X^{1/2}`, `X ≥ 4`)
  have hHp1 : (1 : ℝ) ≤ Hp (w X) H := by exact_mod_cast (by omega : 1 ≤ Hp (w X) H)
  have h2X : 2 * (Hp (w X) H : ℝ) ≤ X := by
    have hHpH : (Hp (w X) H : ℝ) ≤ H := by
      have h1 : (Hp (w X) H : ℝ) ≤ (H : ℝ) / primorial (w X) := Nat.floor_le (by positivity)
      have h2' : (H : ℝ) / primorial (w X) ≤ H := div_le_self (Nat.cast_nonneg _) hW1
      linarith
    have hd' : (1 / (d : ℝ)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd)
    have hHs : (H : ℝ) ≤ X ^ (1 / 2 : ℝ) :=
      hH2.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hd')
    have hs0 : 0 ≤ X ^ (1 / 2 : ℝ) := Real.rpow_nonneg hX0.le _
    have hss : X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) = X := by
      rw [← Real.rpow_add hX0, add_halves, Real.rpow_one]
    have hs2 : 2 ≤ X ^ (1 / 2 : ℝ) := by nlinarith only [hss, hX4, hs0]
    nlinarith only [mul_le_mul_of_nonneg_right hs2 hs0, hss, hHpH, hHs]
  -- `1 < R ≤ X`
  have h2Hp1 : (1 : ℝ) < 2 * (Hp (w X) H : ℝ) := by linarith only [hHp1]
  have hR1 : 1 < Rpar κ (w X) H := by unfold Rpar; exact Real.one_lt_rpow h2Hp1 hκ
  have hRX : Rpar κ (w X) H ≤ X := by
    unfold Rpar
    calc (2 * (Hp (w X) H : ℝ)) ^ κ ≤ (2 * (Hp (w X) H : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h2Hp1.le hκ1
      _ = 2 * (Hp (w X) H : ℝ) := Real.rpow_one _
      _ ≤ X := h2X
  have hXp0 : 0 < Xp (w X) X := by linarith
  refine ⟨hR1, hNsX, hNs1, hXp0, fun j hj z hz1 hz2 => ?_⟩
  have hbj := bJ_le (by omega) hadm hj
  have hWd : (primorial (w X) : ℝ) ^ d ≤ X :=
    (pow_le_pow_left₀ hW0.le hWX d).trans hlogd
  have hcast : ((primorial (w X) * z + bJ b r j : ℕ) : ℝ) =
      (primorial (w X) : ℝ) * z + (bJ b r j : ℝ) := by push_cast; ring
  have hXpW : Xp (w X) X * primorial (w X) = X := by
    unfold Xp; exact div_mul_cancel₀ X hW0.ne'
  have hWz : X < (primorial (w X) : ℝ) * z := by
    have := mul_lt_mul_of_pos_right hz1 hW0
    rw [hXpW] at this; linarith
  have hWz2 : (primorial (w X) : ℝ) * z ≤ 2 ^ (d + 2) * X := by
    have := mul_le_mul_of_nonneg_left hz2 hW0.le
    calc (primorial (w X) : ℝ) * z ≤ (primorial (w X) : ℝ) * (2 ^ (d + 2) * Xp (w X) X) := this
      _ = 2 ^ (d + 2) * (Xp (w X) X * primorial (w X)) := by ring
      _ = 2 ^ (d + 2) * X := by rw [hXpW]
  have hbj0 : (0 : ℝ) ≤ bJ b r j := Nat.cast_nonneg _
  have hpos : 0 < (primorial (w X) : ℝ) * z + bJ b r j := by linarith
  rw [hcast]
  constructor
  · linarith
  · have hXX := mul_le_mul_of_nonneg_right hXbig hX0.le
    have hle : (primorial (w X) : ℝ) * z + bJ b r j ≤ X ^ 2 := by nlinarith
    have hL0 : 0 ≤ Real.log X := by linarith
    have hB0 : 0 ≤ 4 / (κ * η) := by positivity
    calc Real.log ((primorial (w X) : ℝ) * z + bJ b r j) ≤ Real.log (X ^ 2) :=
          Real.log_le_log hpos hle
      _ = 2 * Real.log X := by rw [Real.log_pow]; norm_num
      _ = 4 / (κ * η) * (κ * η / 2 * Real.log X) := by
          have hκη : κ * η ≠ 0 := by positivity
          rw [show 4 / (κ * η) * (κ * η / 2 * Real.log X) =
            (4 / (κ * η) * (κ * η)) * Real.log X / 2 by ring, div_mul_cancel₀ (4 : ℝ) hκη]
          ring
      _ ≤ 4 / (κ * η) * Real.log (Rpar κ (w X) H) := mul_le_mul_of_nonneg_left hlogR hB0
      _ ≤ B * Real.log (Rpar κ (w X) H) := by
          have : 0 ≤ Real.log (Rpar κ (w X) H) := Real.log_nonneg hR1.le
          exact mul_le_mul_of_nonneg_right hB this

/-! ## R8.8b-par: `StripParams` -/

/-- The `L_0` lower bound: if `W ≥ 2`, `W^{2e+2} ≤ T`, `T ≥ 1`, `k ≥ 1`, then
`T^{1/2} ≤ ⌊W^{-e} T^k⌋`. -/
theorem sqrt_le_floor {W T e : ℝ} {k : ℕ} (hW : 2 ≤ W) (he : 0 ≤ e) (hk : 1 ≤ k)
    (hT : W ^ (2 * e + 2) ≤ T) :
    T ^ (1 / 2 : ℝ) ≤ (⌊W ^ (-e) * T ^ k⌋₊ : ℝ) := by
  have hW0 : 0 < W := by linarith
  have hWe1 : 1 ≤ W ^ (e + 1) := Real.one_le_rpow (by linarith) (by linarith)
  have hsq : W ^ (2 * e + 2) = W ^ (e + 1) * W ^ (e + 1) := by
    rw [← Real.rpow_add hW0]; congr 1; ring
  have hT1 : 1 ≤ T := by nlinarith
  have hT0 : 0 < T := by linarith
  set s : ℝ := T ^ (1 / 2 : ℝ) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg hT0.le _
  have hss : s * s = T := by rw [hs, ← Real.rpow_add hT0, add_halves, Real.rpow_one]
  have hs1 : 1 ≤ s := Real.one_le_rpow hT1 (by norm_num)
  have hWs : W ^ (e + 1) ≤ s := by nlinarith
  have hTk : T ≤ T ^ k := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ k := pow_le_pow_right₀ hT1 hk
  have hWneg : 0 ≤ W ^ (-e) := Real.rpow_nonneg hW0.le _
  have hcomb : W ^ (-e) * W ^ (e + 1) = W := by
    rw [← Real.rpow_add hW0]; norm_num
  have hA : 2 * s ≤ W ^ (-e) * T ^ k := by
    calc 2 * s ≤ W * s := mul_le_mul_of_nonneg_right hW hs0
      _ = W ^ (-e) * (W ^ (e + 1) * s) := by rw [← mul_assoc, hcomb]
      _ ≤ W ^ (-e) * (s * s) := by
          apply mul_le_mul_of_nonneg_left _ hWneg
          exact mul_le_mul_of_nonneg_right hWs hs0
      _ = W ^ (-e) * T := by rw [hss]
      _ ≤ W ^ (-e) * T ^ k := mul_le_mul_of_nonneg_left hTk hWneg
  have hfl := Nat.lt_floor_add_one (W ^ (-e) * T ^ k)
  linarith

/-- **R8.8b-par (`StripParams`).** Under R14's `Admissible κ'` (only `D_*/κ' > B_Pel + 1` is
used), `1 ≤ k ≤ d`, `η > 0`, `w → ∞`, `W ≤ log X`. -/
theorem stripParams_of {K : KappaData} {κ' : ℝ} (hκ' : K.Admissible κ') {d k : ℕ}
    (hk : 1 ≤ k) (hkd : k ≤ d) {η : ℝ} (hη : 0 < η) {w : ℝ → ℕ}
    (hw : Tendsto w atTop atTop)
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) :
    StripParams K κ' d k η w := by
  intro C Q ε hε
  have hd : 1 ≤ d := le_trans hk hkd
  set e : ℝ := (2 * K.Dstar + k) / κ' with hedef
  have he : 0 ≤ e := div_nonneg (by positivity) hκ'.pos.le
  have hC'0 : 0 ≤ max C 0 := le_max_right _ _
  set Wthr : ℝ := max 2 (max (Q : ℝ) (3 * (2 ^ d + 2) * max C 0 * Q / ε + 1)) with hWthr
  have hWtend : Tendsto (fun X => (primorial (w X) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun X => ?_) (tendsto_natCast_atTop_atTop.comp hw)
    show (w X : ℝ) ≤ _
    exact_mod_cast (le_primorial_self (n := w X))
  filter_upwards [hWlog, ev_logs η hη (2 * e + 2), ev_logs η hη 0,
    hWtend.eventually_ge_atTop Wthr] with X hWX hl1 hl0 hWb
  intro H b r hv q' hq' b' hb'
  obtain ⟨hlog, h2, h3⟩ := hl1
  obtain ⟨-, -, h30⟩ := hl0
  obtain ⟨hH1, hH2, -⟩ := hv
  obtain ⟨hX0, hXp1, -, hHp3, hWe2, hNsX, hNs1⟩ :=
    inst_facts d hd X η (2 * e + 2) (by positivity) (w X) H hlog h2 h3 hWX hH1 hH2
  obtain ⟨-, hYc, hUc, -⟩ := size_facts d hd η X (w X) H hlog h2 h30 hWX hH1 hH2
  have hW2 : (2 : ℝ) ≤ primorial (w X) := (le_max_left _ _).trans hWb
  have hWQ : (Q : ℝ) ≤ primorial (w X) := ((le_max_left _ _).trans (le_max_right _ _)).trans hWb
  have hWbig : 3 * (2 ^ d + 2) * max C 0 * Q / ε + 1 ≤ primorial (w X) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hWb
  have hW0 : (0 : ℝ) < primorial (w X) := by linarith
  have hW1 : (1 : ℝ) ≤ primorial (w X) := by linarith
  set T : ℝ := 2 * (Hp (w X) H : ℝ) with hT
  have hT1 : (1 : ℝ) ≤ T := by
    have : (3 : ℝ) ≤ Hp (w X) H := by exact_mod_cast hHp3
    linarith
  -- `L_0 = ⌊W^{-e} T^k⌋`
  have hL0def : L0 K κ' k (w X) H = ⌊(primorial (w X) : ℝ) ^ (-e) * T ^ k⌋₊ := by
    unfold L0; rfl
  have hA0 : 0 ≤ (primorial (w X) : ℝ) ^ (-e) * T ^ k := by positivity
  have hLA : (L0 K κ' k (w X) H : ℝ) ≤ (primorial (w X) : ℝ) ^ (-e) * T ^ k := by
    rw [hL0def]; exact Nat.floor_le hA0
  have hsq := sqrt_le_floor (k := k) hW2 he hk hWe2
  -- `T^k ≤ N_*`
  have hTkN : T ^ k ≤ (Ns d (w X) H : ℝ) := by
    have h1 : (2 * Hp (w X) H) ^ k ≤ (2 * Hp (w X) H) ^ d :=
      Nat.pow_le_pow_right (by omega) hkd
    have h2 : (2 * Hp (w X) H) ^ d ≤ primorial (w X) ^ (d - 1) * (2 * Hp (w X) H) ^ d :=
      Nat.le_mul_of_pos_left _ (pow_pos (HL2a.primorial_pos _) _)
    have h3 : (2 * Hp (w X) H) ^ k ≤ Ns d (w X) H := by unfold Ns; exact h1.trans h2
    have h4 : (((2 * Hp (w X) H) ^ k : ℕ) : ℝ) ≤ (Ns d (w X) H : ℝ) := by exact_mod_cast h3
    rw [hT]; push_cast at h4; exact h4
  have hWe1 : (primorial (w X) : ℝ) ^ (-e) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hW1 (by linarith)
  have hTk0 : 0 ≤ T ^ k := by positivity
  have hLN : (L0 K κ' k (w X) H : ℝ) ≤ Ns d (w X) H := by
    calc (L0 K κ' k (w X) H : ℝ) ≤ (primorial (w X) : ℝ) ^ (-e) * T ^ k := hLA
      _ ≤ 1 * T ^ k := mul_le_mul_of_nonneg_right hWe1 hTk0
      _ = T ^ k := one_mul _
      _ ≤ _ := hTkN
  -- `q L_0 ≤ Q W^{-1} N_*`
  have hq'1 := (mem_Icc.mp hq').1
  have hq'Q : (q' : ℝ) ≤ Q := by exact_mod_cast (mem_Icc.mp hq').2
  have hb'B : (b' : ℝ) ≤ K.Bpel := by
    have h1 : b' ≤ ⌊K.Bpel⌋₊ := (mem_Icc.mp hb').2
    have h2 : (b' : ℝ) ≤ (⌊K.Bpel⌋₊ : ℝ) := by exact_mod_cast h1
    exact h2.trans (Nat.floor_le K.Bpel_nonneg)
  have hexp : (b' : ℝ) - e ≤ -1 := by
    have h1 := hκ'.Dstar_div
    have hD0 : (0 : ℝ) ≤ K.Dstar := Nat.cast_nonneg _
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hDk : (K.Dstar : ℝ) ≤ 2 * K.Dstar + k := by linarith
    have h2 : (K.Dstar : ℝ) / κ' ≤ e := by
      rw [hedef]
      exact div_le_div_of_nonneg_right hDk hκ'.pos.le
    linarith
  have hWpow : (primorial (w X) : ℝ) ^ b' * (primorial (w X) : ℝ) ^ (-e) ≤
      (primorial (w X) : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hW0, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hW1 (by linarith)
  have hWinv0 : 0 ≤ (primorial (w X) : ℝ)⁻¹ := by positivity
  have hqL : ((q' * primorial (w X) ^ b' * L0 K κ' k (w X) H : ℕ) : ℝ) ≤
      Q * (primorial (w X) : ℝ)⁻¹ * Ns d (w X) H := by
    push_cast
    have hq0 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
    have hWb0 : (0 : ℝ) ≤ (primorial (w X) : ℝ) ^ b' := by positivity
    calc (q' : ℝ) * (primorial (w X) : ℝ) ^ b' * (L0 K κ' k (w X) H : ℝ)
        ≤ (q' : ℝ) * (primorial (w X) : ℝ) ^ b' * ((primorial (w X) : ℝ) ^ (-e) * T ^ k) :=
          mul_le_mul_of_nonneg_left hLA (by positivity)
      _ = (q' : ℝ) * ((primorial (w X) : ℝ) ^ b' * (primorial (w X) : ℝ) ^ (-e)) * T ^ k := by
          ring
      _ ≤ (Q : ℝ) * (primorial (w X) : ℝ)⁻¹ * T ^ k := by
          apply mul_le_mul_of_nonneg_right _ hTk0
          exact mul_le_mul hq'Q hWpow (by positivity) (Nat.cast_nonneg _)
      _ ≤ Q * (primorial (w X) : ℝ)⁻¹ * Ns d (w X) H :=
          mul_le_mul_of_nonneg_left hTkN (by positivity)
  have hQW : (Q : ℝ) * (primorial (w X) : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hW0]; exact hWQ
  have hN0 : (0 : ℝ) ≤ Ns d (w X) H := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `1 ≤ L_0`
    have hs1 : (1 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.one_le_rpow hT1 (by norm_num)
    have : (1 : ℝ) ≤ L0 K κ' k (w X) H := by rw [hL0def]; linarith
    exact_mod_cast this
  · rw [hL0def]; exact hsq
  · exact_mod_cast hLN
  · have : ((q' * primorial (w X) ^ b' * L0 K κ' k (w X) H : ℕ) : ℝ) ≤ Ns d (w X) H := by
      calc _ ≤ Q * (primorial (w X) : ℝ)⁻¹ * Ns d (w X) H := hqL
        _ ≤ 1 * Ns d (w X) H := mul_le_mul_of_nonneg_right hQW hN0
        _ = Ns d (w X) H := one_mul _
    exact_mod_cast this
  · -- `C qL₀ #Y #U ≤ ε N_* X'²`
    set X' := Xp (w X) X
    have hX'0 : 0 ≤ X' := by linarith
    have hqL0 : (0 : ℝ) ≤ ((q' * primorial (w X) ^ b' * L0 K κ' k (w X) H : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    have hYc0 : (0 : ℝ) ≤ ((#(yWin X') : ℕ) : ℝ) := Nat.cast_nonneg _
    have hUc0 : (0 : ℝ) ≤ ((#(uWin X' (Ns d (w X) H)) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hCC : C ≤ max C 0 := le_max_left _ _
    have hKW : 3 * (2 ^ d + 2) * max C 0 * Q * (primorial (w X) : ℝ)⁻¹ ≤ ε := by
      have h1 : 3 * (2 ^ d + 2) * max C 0 * Q / ε ≤ primorial (w X) := by linarith
      rw [div_le_iff₀ hε] at h1
      rw [← div_eq_mul_inv, div_le_iff₀ hW0]
      linarith
    calc C * ((q' * primorial (w X) ^ b' * L0 K κ' k (w X) H : ℕ) : ℝ) *
          ((#(yWin X') : ℕ) : ℝ) * ((#(uWin X' (Ns d (w X) H)) : ℕ) : ℝ)
        ≤ max C 0 * ((q' * primorial (w X) ^ b' * L0 K κ' k (w X) H : ℕ) : ℝ) *
          ((#(yWin X') : ℕ) : ℝ) * ((#(uWin X' (Ns d (w X) H)) : ℕ) : ℝ) := by
          have h1 := mul_nonneg (mul_nonneg hqL0 hYc0) hUc0
          have h2 := mul_le_mul_of_nonneg_right hCC h1
          calc _ = C * (((q' * primorial (w X) ^ b' * L0 K κ' k (w X) H : ℕ) : ℝ) *
                ((#(yWin X') : ℕ) : ℝ) * ((#(uWin X' (Ns d (w X) H)) : ℕ) : ℝ)) := by ring
            _ ≤ max C 0 * (((q' * primorial (w X) ^ b' * L0 K κ' k (w X) H : ℕ) : ℝ) *
                ((#(yWin X') : ℕ) : ℝ) * ((#(uWin X' (Ns d (w X) H)) : ℕ) : ℝ)) := h2
            _ = _ := by ring
      _ ≤ max C 0 * (Q * (primorial (w X) : ℝ)⁻¹ * Ns d (w X) H) * (3 * X') *
          ((2 ^ d + 2) * X') := by
          have hQ0 : (0 : ℝ) ≤ Q * (primorial (w X) : ℝ)⁻¹ * Ns d (w X) H := by positivity
          have h3X : (0 : ℝ) ≤ 3 * X' := by linarith
          apply mul_le_mul _ hUc hUc0 (mul_nonneg (mul_nonneg hC'0 hQ0) h3X)
          apply mul_le_mul _ hYc hYc0 (by positivity)
          exact mul_le_mul_of_nonneg_left hqL hC'0
      _ = (3 * (2 ^ d + 2) * max C 0 * Q * (primorial (w X) : ℝ)⁻¹) * Ns d (w X) H *
          X' ^ 2 := by ring
      _ ≤ ε * Ns d (w X) H * X' ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_right hKW hN0

end H4P.HL.E.R8b
