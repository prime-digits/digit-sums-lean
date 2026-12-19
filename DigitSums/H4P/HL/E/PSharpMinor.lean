import DigitSums.H4P.HL.E.PSharpDefs
import DigitSums.H4P.HL.E.H0d5_Cover
import DigitSums.H4P.HL.E.R13_KCover
import DigitSums.H4P.HL.E.R13_Tile
import DigitSums.H4P.HL.E.R13_OneHat

/-!
# `lem:parseval-sharp` (v7.6), minor arcs: general `L₀`, `A = 10`, scale `V = H^k`

Paper: `P4v76.tex`, proof of `lem:parseval-sharp`, minor-arc regime (l.279–284).

Seat h0d's `H0d5_Minor.minorArcAnalysis_of_children` proves the minor-arc bound at the single
`L₀ = D.R15.L0 …`, from the all-center bound for **every** `A` on a set of scales
`V ≤ (log X)^c H^k`. v7.6 asks for every `L₀ ≥ 1` with `H^k W^{-C₁} ≤ q L₀ ≤ H^k`, and assumes
the all-center bound only at `A = 10`, at the scale `V = H^k`. The proof below is that proof,
adapted:

* arcs of length `1/(W q L₀)` are covered by `⌊H^k/(W q L₀)⌋ + 1 ≤ W^c + 1` arcs of length `1/H^k`
  (`H0d5.arc_cover`), `c = ⌈|C₁|⌉`, since `H^k ≤ W^{C₁} q L₀` (l.281, "each covered by
  `⌈H^k/(qL₀)⌉ ≪ W^{C₁}` arcs of length `1/H^k`");
* every loss is a power of `W ≤ (log log X)^{1/100}`, hence `≤ log X` (`ev_Wpow_le_log`), so
  `A = 10` suffices: the result is `sup_γ ∫_{𝔪'} |f̂|² K_{q,L₀}(· − γ) ≤ X'/(log X)^4`, which the
  assembly (l.284) needs against `∫|f̂|² ≪ X' (log X)²`.

The three elementary children are seat r13's proved `KCover.kernelCover`, `Tile.tileTransfer`,
`OneHat.oneHatTail`; the arc transport is `R13.Minor.transport`. No Input.
-/

open Finset MeasureTheory Filter Topology Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3
open H4P.HL.E.R13 (Fsq Kq majP measurableSet_majP continuous_Fsq Fsq_nonneg Fsq_le)
open H4P.HL.E.R13.Minor (Ehat aX bX transport minor_enlarge continuous_normSq_S)

namespace H4P.HL.E.PSharp

/-- `W ≤ (log log X)^{1/100}` eventually implies `W^N ≤ log X` eventually, for every `N`. -/
theorem ev_Wpow_le_log {w : ℝ → ℕ} (hW : WSmall w) (N : ℕ) :
    ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ^ N ≤ Real.log X := by
  have hlo := (isLittleO_log_rpow_rpow_atTop ((N : ℝ) / 100) (by norm_num : (0 : ℝ) < 1)).bound
    (by norm_num : (0 : ℝ) < 1)
  have h2 : ∀ᶠ y : ℝ in atTop, Real.log y ^ ((N : ℝ) / 100) ≤ y := by
    filter_upwards [hlo, eventually_ge_atTop (1 : ℝ)] with y hy hy1
    have hl0 : 0 ≤ Real.log y := Real.log_nonneg hy1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hl0 _),
      Real.rpow_one, abs_of_nonneg (by linarith), one_mul] at hy
    exact hy
  filter_upwards [hW, Real.tendsto_log_atTop.eventually h2,
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp 1)] with X hWX hlX hLe
  have hL1 : 1 ≤ Real.log (Real.log X) := by
    rw [Real.le_log_iff_exp_le (by linarith [Real.add_one_le_exp (1 : ℝ)])]; exact hLe
  have hW0 : (0 : ℝ) ≤ primorial (w X) := Nat.cast_nonneg _
  calc (primorial (w X) : ℝ) ^ N ≤ (Real.log (Real.log X) ^ ((1 : ℝ) / 100)) ^ N :=
        pow_le_pow_left₀ hW0 hWX N
    _ = Real.log (Real.log X) ^ ((N : ℝ) / 100) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; ring_nf
    _ ≤ Real.log X := hlX

/-- The arithmetic of l.281–284 with every loss a power of `W ≤ log X`. -/
theorem minor_arith {C₀ Q c₁ K₁ q W L X X' X34 X14 P D₁ : ℝ} (B : ℕ)
    (hC₀ : 0 ≤ C₀) (hQ : 0 ≤ Q) (hc₁ : 0 ≤ c₁) (hK₁ : 0 ≤ K₁) (hq1 : 1 ≤ q)
    (hqW : q ≤ Q * W ^ B) (hL1 : 1 ≤ L) (hW1 : 1 ≤ W) (hP1 : 1 ≤ P)
    (hX'0 : 0 ≤ X') (hX : X = W * X') (hX3414 : X34 * X14 = X) (_hX34 : 0 ≤ X34) (hX14 : 0 < X14)
    (hWP : W ^ B * W ^ 2 * P ≤ L) (h1 : 6 * (C₀ * Q * c₁ * K₁) ≤ L ^ 5)
    (h2 : 3 * (C₀ * Q) * L ^ 5 ≤ X14) (h3 : 6 * (C₀ * Q) * L * L ^ 4 ≤ L ^ (D₁ + 1)) :
    C₀ * q * (c₁ * W * ((P + 1) * (K₁ * X / L ^ 10)) + W * X34 + 2 * (X' / L ^ (D₁ + 1))) ≤
      X' / L ^ 4 := by
  have hL0 : 0 < L := by linarith
  have hW0 : 0 < W := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hL4 : 0 < L ^ 4 := pow_pos hL0 4
  have hWB : 1 ≤ W ^ B := one_le_pow₀ hW1
  have hW2 : 1 ≤ W ^ 2 := one_le_pow₀ hW1
  -- consequences of `W^B W^2 P ≤ L`
  have hWBL : W ^ B ≤ L := by
    have : W ^ B * 1 * 1 ≤ W ^ B * W ^ 2 * P := by gcongr
    linarith
  have hWB2 : W ^ B * W ^ 2 ≤ L := by
    have : W ^ B * W ^ 2 * 1 ≤ W ^ B * W ^ 2 * P :=
      mul_le_mul_of_nonneg_left hP1 (by positivity)
    linarith
  have hqQ : C₀ * q ≤ C₀ * Q * W ^ B := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hqW hC₀
  -- T1
  have hT1 : C₀ * q * (c₁ * W * ((P + 1) * (K₁ * X / L ^ 10))) ≤ X' / L ^ 4 / 3 := by
    have e : C₀ * q * (c₁ * W * ((P + 1) * (K₁ * X / L ^ 10))) =
        (C₀ * q) * (P + 1) * (c₁ * K₁ * W ^ 2 * X' / L ^ 10) := by rw [hX]; ring
    rw [e]
    have hP2 : P + 1 ≤ 2 * P := by linarith
    have hA0 : 0 ≤ c₁ * K₁ * W ^ 2 * X' / L ^ 10 := by positivity
    calc (C₀ * q) * (P + 1) * (c₁ * K₁ * W ^ 2 * X' / L ^ 10)
        ≤ (C₀ * Q * W ^ B) * (2 * P) * (c₁ * K₁ * W ^ 2 * X' / L ^ 10) := by gcongr
      _ = 2 * (C₀ * Q * c₁ * K₁) * (W ^ B * W ^ 2 * P) * X' / L ^ 10 := by ring
      _ ≤ 2 * (C₀ * Q * c₁ * K₁) * L * X' / L ^ 10 := by gcongr
      _ = 2 * (C₀ * Q * c₁ * K₁) * X' / L ^ 9 := by field_simp
      _ ≤ L ^ 5 / 3 * X' / L ^ 9 := by gcongr; linarith
      _ = X' / L ^ 4 / 3 := by field_simp
  -- T2
  have hT2 : C₀ * q * (W * X34) ≤ X' / L ^ 4 / 3 := by
    have hX34e : X34 = W * X' / X14 := by
      rw [eq_div_iff hX14.ne', hX3414, hX]
    rw [hX34e]
    calc C₀ * q * (W * (W * X' / X14)) ≤ C₀ * Q * W ^ B * (W * (W * X' / X14)) := by gcongr
      _ = C₀ * Q * (W ^ B * W ^ 2) * X' / X14 := by ring
      _ ≤ C₀ * Q * L * X' / X14 := by gcongr
      _ ≤ C₀ * Q * L * X' / (3 * (C₀ * Q) * L ^ 5) := by
          rcases eq_or_lt_of_le (mul_nonneg hC₀ hQ) with h0 | h0
          · rw [← h0]; simp
          · gcongr
      _ ≤ X' / L ^ 4 / 3 := by
          rcases eq_or_lt_of_le (mul_nonneg hC₀ hQ) with h0 | h0
          · rw [← h0]; simp; positivity
          · rw [div_le_iff₀ (by positivity)]
            apply le_of_eq; field_simp
  -- T3
  have hT3 : C₀ * q * (2 * (X' / L ^ (D₁ + 1))) ≤ X' / L ^ 4 / 3 := by
    have hLD : 0 < L ^ (D₁ + 1) := Real.rpow_pos_of_pos hL0 _
    calc C₀ * q * (2 * (X' / L ^ (D₁ + 1))) ≤ C₀ * Q * W ^ B * (2 * (X' / L ^ (D₁ + 1))) := by
          gcongr
      _ ≤ C₀ * Q * L * (2 * (X' / L ^ (D₁ + 1))) := by gcongr
      _ = 2 * (C₀ * Q * L * L ^ 4) * (X' / L ^ 4) / L ^ (D₁ + 1) := by field_simp
      _ ≤ 2 * (L ^ (D₁ + 1) / 6) * (X' / L ^ 4) / L ^ (D₁ + 1) := by
          gcongr; linarith
      _ = X' / L ^ 4 / 3 := by field_simp; ring
  have : C₀ * q * (c₁ * W * ((P + 1) * (K₁ * X / L ^ 10)) + W * X34 + 2 * (X' / L ^ (D₁ + 1)))
      = C₀ * q * (c₁ * W * ((P + 1) * (K₁ * X / L ^ 10))) + C₀ * q * (W * X34) +
        C₀ * q * (2 * (X' / L ^ (D₁ + 1))) := by ring
  rw [this]
  linarith

set_option maxHeartbeats 1600000 in
/-- **Minor arcs of `lem:parseval-sharp` (v7.6, l.279–284)**: from the single-scale hypothesis
`AllCenterAtHk d k η` (`A = 10`, `V = H^k`), `W ≤ (log log X)^{1/100}`: for fixed `Q, B, C₁`
there are `b_arc, D_arc > 0` such that for large `X`, uniformly in `X^η ≤ H ≤ X^{1/d}`,
admissible `(b, r)`, `q = q' W^{b'}` (`q' ≤ Q`, `b' ≤ B`), every `L₀ ≥ 1` with
`H^k W^{-C₁} ≤ q L₀`, and every `γ`,
`∫₀¹ 1_{𝔪'}(x) |f̂(x)|² K_{q,L₀}(x − γ) dx ≤ X'/(log X)^4`. -/
theorem minorGen (d k : ℕ) (η : ℝ) (w : ℝ → ℕ) (hW : WSmall w)
    (hAC : AllCenterAtHk d k η) (Q B : ℕ) (C₁ : ℝ) :
    ∃ ba Da : ℝ, 0 < ba ∧ 0 < Da ∧ ∀ᶠ X : ℝ in atTop, ∀ H : ℕ, X ^ η ≤ (H : ℝ) →
      (H : ℝ) ≤ X ^ (1 / (d : ℝ)) → ∀ bb rr : ℕ, (rr, bb) ∈ C3.R5BU.admPairsBU d (w X) →
      ∀ q' ∈ Icc 1 Q, ∀ b' ∈ Icc 1 B, ∀ L₀ : ℕ, 1 ≤ L₀ →
        (H : ℝ) ^ k * (primorial (w X) : ℝ) ^ (-C₁) ≤
          ((q' * primorial (w X) ^ b' : ℕ) : ℝ) * L₀ → ∀ γ : ℝ,
        ∫ x in (0 : ℝ)..1,
          (majP X (D.R15.Xp (w X) X) ba Da)ᶜ.indicator
              (Fsq (D.R13.Sf d (w X) X) (D.R15.fZ d k (w X) bb rr X)) x *
            Kq (q' * primorial (w X) ^ b') L₀ (x - γ) ≤
          D.R15.Xp (w X) X / Real.log X ^ 4 := by
  obtain ⟨C₀, hC₀, hKC⟩ := H4P.HL.E.R13.KCover.kernelCover
  obtain ⟨b, D, C, hb, hD, hC⟩ := hAC
  set c : ℕ := ⌈|C₁|⌉₊ with hcdef
  have hC₁c : C₁ ≤ (c : ℝ) := (le_abs_self C₁).trans (Nat.le_ceil _)
  set Cp : ℝ := max C 0 with hCp
  have hCp0 : 0 ≤ Cp := le_max_right _ _
  have hCCp : C ≤ Cp := le_max_left _ _
  set D₁ : ℝ := max D 5 with hD₁
  have hDD₁ : D ≤ D₁ := le_max_left _ _
  have hD₁5 : (5 : ℝ) ≤ D₁ := le_max_right _ _
  have hD₁0 : 0 ≤ D₁ := by linarith
  set c₁ : ℝ := 2 * ((d : ℝ) + 2) * ((d : ℝ) + 1) with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  set K₁ : ℝ := Cp * 2 ^ d with hK₁
  have hK₁0 : 0 ≤ K₁ := mul_nonneg hCp0 (by positivity)
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  refine ⟨b + 1, D₁ + 1, by linarith, by linarith, ?_⟩
  have F8 := H4P.HL.E.R13Major.eventually_logpow_le (3 * (C₀ * Q)) 5 (1 / 4 : ℝ) (by norm_num)
  filter_upwards [H4P.HL.E.R13.Tile.tileTransfer d k, ev_Wpow_le_log hW (B + 2 + c),
    ev_Wpow_le_log hW 1, eventually_ge_atTop (2 : ℝ), hC,
    Real.tendsto_log_atTop.eventually_ge_atTop
      (1 + 6 * (C₀ * Q * c₁ * K₁) + 6 * (C₀ * Q) +
        (2 : ℝ) ^ b + (2 : ℝ) ^ D₁ + (d : ℝ) * Real.log 2), F8]
    with X hTTX hWN hW1X hX2 hCX hcc h8
  intro H hH1 hH2 bb rr hval q' hq' b' hb' L₀ hL₀1 hwin γ
  -- basic facts at this `X`
  have hX0 : 0 < X := by linarith
  set L : ℝ := Real.log X with hLdef
  have p1 : (0 : ℝ) ≤ 6 * (C₀ * Q * c₁ * K₁) := by positivity
  have p2 : (0 : ℝ) ≤ 6 * (C₀ * Q) := by positivity
  have p3 : (0 : ℝ) ≤ (2 : ℝ) ^ b := by positivity
  have p4 : (0 : ℝ) ≤ (2 : ℝ) ^ D₁ := by positivity
  have p5 : (0 : ℝ) ≤ (d : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by norm_num))
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have h2b : (2 : ℝ) ^ b ≤ L := by linarith
  have h2D : (2 : ℝ) ^ D₁ ≤ L := by linarith
  have hdlog : (d : ℝ) * Real.log 2 ≤ L := by linarith
  have hc1 : 6 * (C₀ * Q * c₁ * K₁) ≤ L := by linarith
  have hc2 : 6 * (C₀ * Q) ≤ L := by linarith
  set W : ℝ := (primorial (w X) : ℝ) with hWdef
  have hWn1 : 1 ≤ primorial (w X) := Nat.succ_le_of_lt (HL2a.primorial_pos (w X))
  have hW1 : (1 : ℝ) ≤ W := Nat.one_le_cast.2 hWn1
  have hW0 : (0 : ℝ) < W := by linarith
  have hWL : W ≤ L := by simpa using hW1X
  set X' : ℝ := H4P.HL.D.R15.Xp (w X) X with hX'def
  have hX'0 : 0 < X' := by
    rw [hX'def]; unfold H4P.HL.D.R15.Xp; exact div_pos hX0 hW0
  have hXW : X = W * X' := by
    rw [hX'def]; unfold H4P.HL.D.R15.Xp; rw [mul_div_assoc', mul_div_cancel_left₀ _ hW0.ne']
  -- the admissible pair: `1 ≤ r ≤ W`, `b < W`
  have hrb := (Finset.mem_filter.1 hval).1
  rw [Finset.mem_product] at hrb
  have hr := Finset.mem_Icc.1 hrb.1
  have hbW := Finset.mem_range.1 hrb.2
  -- the dyadic blocks
  have hXℓ : ∀ ℓ : ℕ, X ≤ 2 ^ ℓ * X := fun ℓ =>
    le_mul_of_one_le_left hX0.le (one_le_pow₀ (by norm_num))
  have hlogℓ1 : ∀ ℓ : ℕ, 1 ≤ Real.log (2 ^ ℓ * X) := fun ℓ =>
    hL1.trans (Real.log_le_log hX0 (hXℓ ℓ))
  have hlogℓ : ∀ ℓ ≤ d, Real.log (2 ^ ℓ * X) ≤ 2 * L := by
    intro ℓ hℓ
    rw [Real.log_mul (by positivity) hX0.ne', Real.log_pow]
    have : (ℓ : ℝ) * Real.log 2 ≤ d * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hℓ) (Real.log_nonneg (by norm_num))
    linarith
  -- the modulus `q = q' W^{b'}`
  set qn : ℕ := q' * primorial (w X) ^ b' with hqndef
  have hq1 : 1 ≤ qn :=
    Nat.succ_le_of_lt (Nat.mul_pos (by have := (Finset.mem_Icc.1 hq').1; omega)
      (pow_pos (HL2a.primorial_pos _) _))
  set q : ℝ := (qn : ℝ) with hqdef
  have hq1R : (1 : ℝ) ≤ q := by rw [hqdef]; exact_mod_cast hq1
  have hq0 : 0 < q := by linarith
  have hqW : q ≤ (Q : ℝ) * W ^ B := by
    have hq'Q : (q' : ℝ) ≤ Q := by exact_mod_cast (Finset.mem_Icc.1 hq').2
    have hb'B := (Finset.mem_Icc.1 hb').2
    rw [hqdef, hqndef]
    push_cast
    exact mul_le_mul hq'Q (pow_le_pow_right₀ hW1 hb'B) (by positivity) hQ0
  -- the arc length `1/V`, `V = q L₀`
  set V : ℝ := q * (L₀ : ℝ) with hVdef
  have hL₀R : (1 : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast hL₀1
  have hV1 : 1 ≤ V := one_le_mul_of_one_le_of_one_le hq1R hL₀R
  have hV0 : 0 < V := by linarith
  -- `H^k > 0` and `H^k ≤ W^c V`
  have hH0 : (0 : ℝ) < H := lt_of_lt_of_le (Real.rpow_pos_of_pos hX0 η) hH1
  have hHk0 : (0 : ℝ) < (H : ℝ) ^ k := pow_pos hH0 k
  set P : ℝ := W ^ c with hPdef
  have hP1 : 1 ≤ P := one_le_pow₀ hW1
  have hHkV : (H : ℝ) ^ k ≤ P * V := by
    have hWC : W ^ C₁ ≤ P := by
      rw [hPdef, ← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hW1 hC₁c
    have hWpos : 0 < W ^ C₁ := Real.rpow_pos_of_pos hW0 _
    have h1 : (H : ℝ) ^ k = ((H : ℝ) ^ k * W ^ (-C₁)) * W ^ C₁ := by
      rw [mul_assoc, ← Real.rpow_add hW0, neg_add_cancel, Real.rpow_zero, mul_one]
    rw [h1, mul_comm P V]
    exact mul_le_mul hwin hWC hWpos.le hV0.le
  -- R13.5d: the minor set `𝔪'` pulls back into the minor arcs of every block
  have hMc : MeasurableSet (majP X X' (b + 1) (D₁ + 1))ᶜ := (measurableSet_majP _ _ _ _).compl
  have htrans : ∀ ℓ ≤ d, ∀ c' : ℤ, ∀ γ' : ℝ,
      (c' : ℝ) - W * γ' ∈ (majP X X' (b + 1) (D₁ + 1))ᶜ → γ' ∈ minorArcs (2 ^ ℓ * X) b D₁ := by
    intro ℓ hℓ c' γ' hmem
    rw [Set.mem_compl_iff] at hmem
    show γ' ∉ majorArcs (2 ^ ℓ * X) b D₁
    intro hmaj
    have ht := transport (primorial (w X)) hWn1 c' γ' hX0 (hXℓ ℓ)
      hL1 (Real.log_nonneg ((by linarith [hXℓ ℓ]) : (1 : ℝ) ≤ 2 ^ ℓ * X)) (hlogℓ ℓ hℓ)
      hb.le hD₁0 h2b h2D hmaj
    apply hmem
    have hX'eq : X / (primorial (w X) : ℝ) = X' := by
      rw [hX'def]; rfl
    rw [hX'eq] at ht
    exact ht
  -- the block bound at arcs of length `1/H^k` (the hypothesis, `A = 10`)
  set Mℓ : ℝ := K₁ * X / L ^ 10 with hMℓdef
  have hMℓ0 : 0 ≤ Mℓ := by positivity
  set MS : ℝ := (P + 1) * Mℓ with hMSdef
  have hblock : ∀ ℓ ≤ d, ∀ t : ℝ,
      ∫ γ' in Set.Icc t (t + 1 / (H : ℝ) ^ k) ∩ minorArcs (2 ^ ℓ * X) b D₁,
        ‖S (2 ^ ℓ * X) γ'‖ ^ 2 ≤ Mℓ := by
    intro ℓ hℓ t
    have h2ℓ : (2 : ℝ) ^ ℓ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hℓ
    have h0 := hCX H hH1 hH2 ℓ hℓ t
    refine (minor_enlarge (by linarith [hXℓ ℓ]) (hlogℓ1 ℓ) le_rfl hDD₁ t _).trans (h0.trans ?_)
    have hlXℓ : L ≤ Real.log (2 ^ ℓ * X) := Real.log_le_log hX0 (hXℓ ℓ)
    have hlXℓ0 : 0 ≤ Real.log (2 ^ ℓ * X) := by linarith
    have hpow : Real.log (2 ^ ℓ * X) ^ (-(10 : ℝ)) ≤ L ^ (-(10 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hL0 hlXℓ (by norm_num)
    have hLpow : L ^ (-(10 : ℝ)) = 1 / L ^ 10 := by
      rw [Real.rpow_neg hL0.le, one_div]; norm_cast
    calc C * (2 ^ ℓ * X) * Real.log (2 ^ ℓ * X) ^ (-(10 : ℝ))
        ≤ Cp * (2 ^ ℓ * X) * Real.log (2 ^ ℓ * X) ^ (-(10 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCCp (by linarith [hXℓ ℓ]))
            (Real.rpow_nonneg hlXℓ0 _)
      _ ≤ Cp * (2 ^ d * X) * L ^ (-(10 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2ℓ hX0.le) hCp0)
            hpow (Real.rpow_nonneg hlXℓ0 _)
            (mul_nonneg hCp0 (mul_nonneg (pow_nonneg (by norm_num) d) hX0.le))
      _ = Mℓ := by rw [hLpow, hMℓdef, hK₁]; ring
  -- transported to arcs of length `1/(WV)`
  have hM : ∀ ℓ ≤ d, ∀ t : ℝ, ∫ γ' in Set.Icc t (t + 1 / (W * V)) ∩
      minorArcs (2 ^ ℓ * X) b D₁, ‖S (2 ^ ℓ * X) γ'‖ ^ 2 ≤ MS := by
    intro ℓ hℓ t
    have hEm : MeasurableSet (minorArcs (2 ^ ℓ * X) b D₁) := by
      unfold minorArcs; exact (measurableSet_majP _ _ _ _).compl
    have hcov := H4P.HL.E.H0d5.arc_cover (continuous_normSq_S (2 ^ ℓ * X))
      (fun x => sq_nonneg _) hEm (a := 1 / (W * V)) (by positivity) hHk0 hMℓ0
      (hblock ℓ hℓ) t
    refine hcov.trans (mul_le_mul_of_nonneg_right ?_ hMℓ0)
    have : 1 / (W * V) * (H : ℝ) ^ k ≤ P := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      calc (H : ℝ) ^ k ≤ P * V := hHkV
        _ ≤ P * (W * V) := by
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            nlinarith
    linarith
  -- R13.5b+c on every arc of length `1/V`
  have hT := hTTX (w X) bb rr hWL hbW hr.2 b D₁ V MS hV1 _ hMc htrans hM
  -- R13.5f
  have hρ0 : 0 < L ^ (D₁ + 1) / X' := div_pos (Real.rpow_pos_of_pos hL0 _) hX'0
  have hMcρ : (majP X X' (b + 1) (D₁ + 1))ᶜ ⊆ {β | L ^ (D₁ + 1) / X' < distZ β} := by
    intro β hβ
    simp only [Set.mem_setOf_eq]
    by_contra hcon
    push Not at hcon
    rw [Set.mem_compl_iff] at hβ
    apply hβ
    simp only [majP, Set.mem_setOf_eq]
    refine ⟨1, le_rfl, ?_, 0, ?_, ?_⟩
    · rw [Nat.cast_one]; exact Real.one_le_rpow hL1 (by linarith)
    · first | rfl | simp | decide
    · rw [Int.cast_zero, zero_div, sub_zero]; exact hcon
  have hE := H4P.HL.E.R13.OneHat.oneHatTail (aX (w X) X) (bX d (w X) X) _ V hρ0 hV1 _ hMc hMcρ
  -- R13.5a at `V = qL₀`
  have hGm : Measurable ((majP X X' (b + 1) (D₁ + 1))ᶜ.indicator
      (Fsq (H4P.HL.D.R13.Sf d (w X) X) (H4P.HL.D.R15.fZ d k (w X) bb rr X))) :=
    (continuous_Fsq _ _).measurable.indicator hMc
  have hG0 : ∀ x, 0 ≤ (majP X X' (b + 1) (D₁ + 1))ᶜ.indicator
      (Fsq (H4P.HL.D.R13.Sf d (w X) X) (H4P.HL.D.R15.fZ d k (w X) bb rr X)) x :=
    Set.indicator_nonneg fun x _ => Fsq_nonneg _ _ x
  have hGb : ∀ x, (majP X X' (b + 1) (D₁ + 1))ᶜ.indicator
      (Fsq (H4P.HL.D.R13.Sf d (w X) X) (H4P.HL.D.R15.fZ d k (w X) bb rr X)) x ≤
        (∑ n ∈ H4P.HL.D.R13.Sf d (w X) X, |H4P.HL.D.R15.fZ d k (w X) bb rr X n|) ^ 2 := fun x =>
    (Set.indicator_le_self' (fun x _ => Fsq_nonneg _ _ x) x).trans (Fsq_le _ _ x)
  have hMt : ∀ t : ℝ, ∫ x in Set.Icc t (t + 1 / V),
      (majP X X' (b + 1) (D₁ + 1))ᶜ.indicator
        (Fsq (H4P.HL.D.R13.Sf d (w X) X) (H4P.HL.D.R15.fZ d k (w X) bb rr X)) x ≤
      c₁ * W * MS + W * X ^ (3 / 4 : ℝ) + 2 * (1 / (L ^ (D₁ + 1) / X')) := by
    intro t
    have h1 := hT t
    have h2 := hE t
    rw [hc₁]
    linarith
  have hVqL : V ≤ (qn : ℝ) * (L₀ : ℝ) := le_rfl
  have hcover := hKC qn L₀ hq1 hL₀1 V hV1 hVqL _ hGm hG0 _ hGb _ hMt γ
  refine hcover.trans ?_
  -- the final arithmetic
  have hX3414 : X ^ (3 / 4 : ℝ) * X ^ (1 / 4 : ℝ) = X := by
    rw [← Real.rpow_add hX0]; norm_num
  have hρinv : 1 / (L ^ (D₁ + 1) / X') = X' / L ^ (D₁ + 1) := one_div_div _ _
  have hWP : W ^ B * W ^ 2 * P ≤ L := by
    rw [hPdef, ← pow_add, ← pow_add]; exact hWN
  have h1 : 6 * (C₀ * Q * c₁ * K₁) ≤ L ^ 5 := hc1.trans (le_self_pow₀ hL1 (by norm_num))
  have h3 : 6 * (C₀ * Q) * L * L ^ 4 ≤ L ^ (D₁ + 1) := by
    have e6 : L ^ (6 : ℝ) ≤ L ^ (D₁ + 1) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have e6' : L ^ (6 : ℝ) = L * L * L ^ 4 := by norm_cast; ring
    rw [e6'] at e6
    have : 6 * (C₀ * Q) * L * L ^ 4 ≤ L * L * L ^ 4 := by gcongr
    linarith
  rw [hρinv, hMSdef, hMℓdef]
  exact minor_arith B hC₀ hQ0 hc₁0 hK₁0 hq1R hqW hL1 hW1 hP1 hX'0.le hXW hX3414
    (Real.rpow_nonneg hX0.le _) (Real.rpow_pos_of_pos hX0 _) hWP h1
    (by have e5 : L ^ (5 : ℝ) = L ^ (5 : ℕ) := by norm_cast
        rw [e5] at h8; exact h8) h3

end H4P.HL.E.PSharp
