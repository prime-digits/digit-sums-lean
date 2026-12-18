import DigitSums.H4P.HL.E.H0d5_Reduce
import DigitSums.H4P.HL.E.R13_MinorParts
import DigitSums.H4P.HL.E.H0d5_Cover

/-!
# Node H0d.5b (Duet E seat `h0d`): `MinorArcAnalysis` from R13's three elementary children

Paper: v7.3 (`notes/duet/out/D/h4-v7.2/H4-final-v7.3.tex`), `lem:parseval-sharp`, minor-arc
bullet (l.279–286), read scale by scale as in the parenthesis at l.353.

`H0d5_Reduce.MinorArcAnalysis` is the per-scale minor-arc analysis: from `eq:all-center-L2` on an
arbitrary set `Ok` of scales (`AllCenterOn Ok`) and a scale fit (`ScaleFit`: every dyadic block
`X_ℓ = 2^ℓ X`, `ℓ ≤ d`, has an allowed scale `0 < V_ℓ ≤ (log X)^c H^k`) to the minor-arc bound
over an arbitrary range of `H`. Seat `r13` reduced the *uniform* minor-arc bound at level `θ`
(`R13_Minor.minorArcBound_of_children`) to three elementary, input-free children
(`R13_MinorParts`): `KernelCover` (R13.5a), `TileTransfer d k` (R13.5b+c), `OneHatTail` (R13.5f).
This file proves the per-scale statement from the **same three children**:

* `arc_cover` — an arc of length `a` is covered by `⌊aV₀⌋ + 1` arcs of length `1/V₀`, so
  `∫_{[t,t+a]∩E} f ≤ (aV₀ + 1) M` when every arc of length `1/V₀` carries mass `≤ M` (`f ≥ 0`
  continuous, `E` measurable).
* `scale_le_L0` — if `L₀ ≥ 1` then `H^k ≤ 2 W^{k+e} L₀` (`e = (2D_* + k)/κ`), the arithmetic that
  turns `V_ℓ ≤ (log X)^c H^k` into `V_ℓ ≤ 2 (log X)^{c+k+e} L₀`: the arcs of length `1/(WqL₀)` on
  which `TileTransfer` needs the block bound are covered by `≤ 2(log X)^{c+k+e}/(Wq) + 1` arcs of
  length `1/V_ℓ` — a polylogarithmic loss, absorbed by applying `AllCenterOn` with a larger `A`.
* `minorArcAnalysis_of_children : KernelCover → (∀ d k, TileTransfer d k) → OneHatTail →
  MinorArcAnalysis`.

Differences with `R13_Minor.minorArcBound_of_children` (uniform, level `θ`): there the arc length
is chosen as `1/(2^d X^{θ+δ})` uniformly in the blocks; here each block `X_ℓ` has its own scale
`V_ℓ` (for item (2) of `thm:main-grh`, `V_ℓ = ⌊(2^ℓX)^{1/d}⌋` at step `k = 1`), so the kernel
covering is applied at the natural length `1/(qL₀)` and the block bounds are transported to
length `1/(WqL₀)` by `arc_cover`. When `L₀ = 0` the kernel vanishes identically.

No Input is used.
-/

open Finset MeasureTheory Filter Topology Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3
open H4P.HL.E.R13 (Fsq Kq majP measurableSet_majP continuous_Fsq Fsq_nonneg Fsq_le)
open H4P.HL.E.R13.Minor (KernelCover TileTransfer OneHatTail Ehat aX bX transport minor_enlarge
  continuous_normSq_S)

namespace H4P.HL.E.H0d5

open H4P.HL.E.H0d (EvUG ValidG)

/-- The kernel vanishes when `L = 0`. -/
theorem Kq_zero (q : ℕ) (ξ : ℝ) : Kq q 0 ξ = 0 := by
  simp [Kq]

/-! ## The per-scale minor-arc analysis -/

set_option maxHeartbeats 1600000 in
/-- **`MinorArcAnalysis` (H0d.5, R13.5 per scale) from R13's three elementary children.** -/
theorem minorArcAnalysis_of_children (hKC : KernelCover) (hTT : ∀ d k : ℕ, TileTransfer d k)
    (hOT : OneHatTail) : MinorArcAnalysis := by
  intro Ok hOk K κ hκ d k hd hk hkd Rg w _hw hW hfit Q B A
  obtain ⟨C₀, hC₀, hKC⟩ := hKC
  obtain ⟨c, hc⟩ := hfit
  set e : ℝ := (2 * (K.Dstar : ℝ) + k) / κ with hedef
  have he0 : 0 ≤ e := div_nonneg (by positivity) hκ.pos.le
  set N : ℕ := ⌈max c 0 + k + e⌉₊ with hNdef
  have hN : max c 0 + k + e ≤ (N : ℝ) := Nat.le_ceil _
  set A0 : ℕ := A + B + N + 3 with hA0def
  obtain ⟨b, D, hb, hD, C, hC⟩ := hOk ((A0 : ℕ) : ℝ) (by positivity)
  set Cp : ℝ := max C 0 with hCp
  have hCp0 : 0 ≤ Cp := le_max_right _ _
  have hCCp : C ≤ Cp := le_max_left _ _
  set D₁ : ℝ := max D ((A + B + 2 : ℕ) : ℝ) with hD₁
  have hDD₁ : D ≤ D₁ := le_max_left _ _
  have hD₁AB : ((A + B + 2 : ℕ) : ℝ) ≤ D₁ := le_max_right _ _
  have hD₁0 : 0 ≤ D₁ := le_trans (Nat.cast_nonneg _) hD₁AB
  set c₁ : ℝ := 2 * ((d : ℝ) + 2) * ((d : ℝ) + 1) with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  set K₁ : ℝ := Cp * 2 ^ d with hK₁
  have hK₁0 : 0 ≤ K₁ := mul_nonneg hCp0 (by positivity)
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hK3 : 0 < 3 * C₀ * Q + 1 := by
    have : 0 ≤ 3 * C₀ * Q := by positivity
    linarith
  refine ⟨b + 1, D₁ + 1, by linarith, by linarith, ?_⟩
  have F8 : ∀ᶠ X : ℝ in atTop,
      (3 * C₀ * Q + 1) * Real.log X ^ (A + B + 2) ≤ X ^ (1 / 4 : ℝ) := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop ((A + B + 2 : ℕ) : ℝ)
        (by norm_num : (0 : ℝ) < 1 / 4)).bound (one_div_pos.2 hK3), eventually_ge_atTop (1 : ℝ)]
      with X hX hX1
    have hl0 : 0 ≤ Real.log X := Real.log_nonneg hX1
    have hX0' : (0 : ℝ) ≤ X := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hl0 _),
      abs_of_nonneg (Real.rpow_nonneg hX0' (1 / 4 : ℝ)), Real.rpow_natCast] at hX
    calc (3 * C₀ * Q + 1) * Real.log X ^ (A + B + 2)
        ≤ (3 * C₀ * Q + 1) * (1 / (3 * C₀ * Q + 1) * X ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hX hK3.le
      _ = X ^ (1 / 4 : ℝ) := by rw [← mul_assoc, mul_one_div_cancel hK3.ne', one_mul]
  filter_upwards [hTT d k, hW, eventually_ge_atTop (2 : ℝ), hc,
    Real.tendsto_log_atTop.eventually_ge_atTop
      (1 + 3 * (C₀ * c₁ * K₁ * (2 + Q)) + 6 * (C₀ * Q) +
        (2 : ℝ) ^ b + (2 : ℝ) ^ D₁ + (d : ℝ) * Real.log 2), F8]
    with X hTTX hWX hX2 hcX hcc h8
  intro H bb rr hval q' hq' b' hb' γ
  -- basic facts at this `X`
  have hX0 : 0 < X := by linarith
  set L : ℝ := Real.log X with hLdef
  have hL1 : 1 ≤ L := by
    have : (0 : ℝ) ≤ 3 * (C₀ * c₁ * K₁ * (2 + Q)) := by positivity
    have : (0 : ℝ) ≤ 6 * (C₀ * Q) := by positivity
    have : (0 : ℝ) ≤ (2 : ℝ) ^ b := by positivity
    have : (0 : ℝ) ≤ (2 : ℝ) ^ D₁ := by positivity
    have : (0 : ℝ) ≤ (d : ℝ) * Real.log 2 :=
      mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by norm_num))
    linarith
  have hL0 : 0 < L := by linarith
  have h2b : (2 : ℝ) ^ b ≤ L := by
    have : (0 : ℝ) ≤ 3 * (C₀ * c₁ * K₁ * (2 + Q)) := by positivity
    have : (0 : ℝ) ≤ 6 * (C₀ * Q) := by positivity
    have : (0 : ℝ) ≤ (2 : ℝ) ^ D₁ := by positivity
    have : (0 : ℝ) ≤ (d : ℝ) * Real.log 2 :=
      mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by norm_num))
    linarith
  have h2D : (2 : ℝ) ^ D₁ ≤ L := by
    have : (0 : ℝ) ≤ 3 * (C₀ * c₁ * K₁ * (2 + Q)) := by positivity
    have : (0 : ℝ) ≤ 6 * (C₀ * Q) := by positivity
    have : (0 : ℝ) ≤ (2 : ℝ) ^ b := by positivity
    have : (0 : ℝ) ≤ (d : ℝ) * Real.log 2 :=
      mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by norm_num))
    linarith
  have hdlog : (d : ℝ) * Real.log 2 ≤ L := by
    have : (0 : ℝ) ≤ 3 * (C₀ * c₁ * K₁ * (2 + Q)) := by positivity
    have : (0 : ℝ) ≤ 6 * (C₀ * Q) := by positivity
    have : (0 : ℝ) ≤ (2 : ℝ) ^ b := by positivity
    have : (0 : ℝ) ≤ (2 : ℝ) ^ D₁ := by positivity
    linarith
  have hc1 : 3 * (C₀ * c₁ * K₁ * (2 + Q)) ≤ L := by
    have : (0 : ℝ) ≤ 6 * (C₀ * Q) := by positivity
    have : (0 : ℝ) ≤ (2 : ℝ) ^ b := by positivity
    have : (0 : ℝ) ≤ (2 : ℝ) ^ D₁ := by positivity
    have : (0 : ℝ) ≤ (d : ℝ) * Real.log 2 :=
      mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by norm_num))
    linarith
  have hc2 : 6 * (C₀ * Q) ≤ L := by
    have : (0 : ℝ) ≤ 3 * (C₀ * c₁ * K₁ * (2 + Q)) := by positivity
    have : (0 : ℝ) ≤ (2 : ℝ) ^ b := by positivity
    have : (0 : ℝ) ≤ (2 : ℝ) ^ D₁ := by positivity
    have : (0 : ℝ) ≤ (d : ℝ) * Real.log 2 :=
      mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by norm_num))
    linarith
  set W : ℝ := (primorial (w X) : ℝ) with hWdef
  have hWn1 : 1 ≤ primorial (w X) := Nat.succ_le_of_lt (HL2a.primorial_pos (w X))
  have hW1 : (1 : ℝ) ≤ W := Nat.one_le_cast.2 hWn1
  have hW0 : (0 : ℝ) < W := by linarith
  have hWL : W ≤ L := hWX
  set X' : ℝ := H4P.HL.D.R15.Xp (w X) X with hX'def
  have hX'0 : 0 < X' := by
    rw [hX'def]; unfold H4P.HL.D.R15.Xp; exact div_pos hX0 hW0
  have hXW : X = W * X' := by
    rw [hX'def]; unfold H4P.HL.D.R15.Xp; rw [mul_div_assoc', mul_div_cancel_left₀ _ hW0.ne']
  -- the case `L₀ = 0`: the kernel vanishes
  set L₀ : ℕ := H4P.HL.D.R15.L0 K κ k (w X) H with hL₀def
  rcases Nat.eq_zero_or_pos L₀ with hL₀0 | hL₀pos
  · have hz : ∀ x : ℝ, (majP X X' (b + 1) (D₁ + 1))ᶜ.indicator
        (Fsq (H4P.HL.D.R13.Sf d (w X) X) (H4P.HL.D.R15.fZ d k (w X) bb rr X)) x *
          Kq (q' * primorial (w X) ^ b') L₀ (x - γ) = 0 := by
      intro x; rw [hL₀0, Kq_zero, mul_zero]
    rw [show (fun x : ℝ => (majP X X' (b + 1) (D₁ + 1))ᶜ.indicator
        (Fsq (H4P.HL.D.R13.Sf d (w X) X) (H4P.HL.D.R15.fZ d k (w X) bb rr X)) x *
          Kq (q' * primorial (w X) ^ b') L₀ (x - γ)) = fun _ => (0 : ℝ) from funext hz]
    simp only [intervalIntegral.integral_zero]
    exact div_nonneg hX'0.le (pow_nonneg hL0.le _)
  have hL₀1 : 1 ≤ L₀ := hL₀pos
  -- the admissible pair: `1 ≤ r ≤ W`, `b < W`
  have hrb := (Finset.mem_filter.1 hval.2).1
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
  have hqR : q ≤ (Q : ℝ) * L ^ B := by
    have hq'Q : (q' : ℝ) ≤ Q := by exact_mod_cast (Finset.mem_Icc.1 hq').2
    have hb'B := (Finset.mem_Icc.1 hb').2
    rw [hqdef, hqndef]
    push_cast
    exact mul_le_mul hq'Q ((pow_le_pow_right₀ hW1 hb'B).trans
      (pow_le_pow_left₀ hW0.le hWL B)) (by positivity) hQ0
  -- the arc length `1/V`, `V = q L₀`
  set V : ℝ := q * (L₀ : ℝ) with hVdef
  have hL₀R : (1 : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast hL₀1
  have hV1 : 1 ≤ V := one_le_mul_of_one_le_of_one_le hq1R hL₀R
  have hV0 : 0 < V := by linarith
  -- the block scales: `V_ℓ ≤ 2 L^N L₀`
  have hHk := scale_le_L0 K κ k (w X) H hk he0 hL₀1
  have hWe : W ^ ((k : ℝ) + e) ≤ L ^ ((k : ℝ) + e) :=
    Real.rpow_le_rpow hW0.le hWL (by positivity)
  have hscale : ∀ ℓ ∈ Finset.range (d + 1), ∃ Vℓ : ℝ, 0 < Vℓ ∧ Ok (2 ^ ℓ * X) Vℓ ∧
      Vℓ ≤ 2 * L ^ N * (L₀ : ℝ) := by
    intro ℓ hℓ
    obtain ⟨Vℓ, hVℓ0, hOkℓ, hVℓ⟩ := hcX H hval.1 ℓ hℓ
    refine ⟨Vℓ, hVℓ0, hOkℓ, ?_⟩
    have hc' : L ^ c ≤ L ^ (max c 0) := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
    have hHk0 : (0 : ℝ) ≤ (H : ℝ) ^ k := by positivity
    have hcomb : L ^ (max c 0) * L ^ ((k : ℝ) + e) ≤ L ^ N := by
      rw [← Real.rpow_add hL0, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    calc Vℓ ≤ L ^ c * (H : ℝ) ^ k := hVℓ
      _ ≤ L ^ (max c 0) * (2 * W ^ ((k : ℝ) + e) * (L₀ : ℝ)) :=
          mul_le_mul hc' hHk hHk0 (Real.rpow_nonneg hL0.le _)
      _ ≤ L ^ (max c 0) * (2 * L ^ ((k : ℝ) + e) * (L₀ : ℝ)) := by
          gcongr
      _ = 2 * (L ^ (max c 0) * L ^ ((k : ℝ) + e)) * (L₀ : ℝ) := by ring
      _ ≤ 2 * L ^ N * (L₀ : ℝ) := by gcongr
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
  -- the block bound at arcs of length `1/(WV)`
  set Mℓ : ℝ := K₁ * X / L ^ A0 with hMℓdef
  have hMℓ0 : 0 ≤ Mℓ := by positivity
  set MS : ℝ := (2 * L ^ N / (W * q) + 1) * Mℓ with hMSdef
  have hblock : ∀ ℓ ≤ d, ∀ V' : ℝ, Ok (2 ^ ℓ * X) V' → ∀ t : ℝ,
      ∫ γ' in Set.Icc t (t + 1 / V') ∩ minorArcs (2 ^ ℓ * X) b D₁, ‖S (2 ^ ℓ * X) γ'‖ ^ 2 ≤ Mℓ := by
    intro ℓ hℓ V' hV' t
    have hXℓ2 : 2 ≤ 2 ^ ℓ * X := le_trans hX2 (hXℓ ℓ)
    have h2ℓ : (2 : ℝ) ^ ℓ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hℓ
    have h0 := hC (2 ^ ℓ * X) hXℓ2 V' hV' t
    refine (minor_enlarge (by linarith [hXℓ ℓ]) (hlogℓ1 ℓ) le_rfl hDD₁ t _).trans (h0.trans ?_)
    have hlXℓ : L ≤ Real.log (2 ^ ℓ * X) := Real.log_le_log hX0 (hXℓ ℓ)
    have hlXℓ0 : 0 ≤ Real.log (2 ^ ℓ * X) := by linarith
    have hpow : Real.log (2 ^ ℓ * X) ^ (-((A0 : ℕ) : ℝ)) ≤ L ^ (-((A0 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hL0 hlXℓ (neg_nonpos.2 (Nat.cast_nonneg _))
    have hLpow : L ^ (-((A0 : ℕ) : ℝ)) = 1 / L ^ A0 := by
      rw [Real.rpow_neg hL0.le, Real.rpow_natCast, one_div]
    calc C * (2 ^ ℓ * X) * Real.log (2 ^ ℓ * X) ^ (-((A0 : ℕ) : ℝ))
        ≤ Cp * (2 ^ ℓ * X) * Real.log (2 ^ ℓ * X) ^ (-((A0 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCCp (by linarith [hXℓ ℓ]))
            (Real.rpow_nonneg hlXℓ0 _)
      _ ≤ Cp * (2 ^ d * X) * L ^ (-((A0 : ℕ) : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2ℓ hX0.le) hCp0)
            hpow (Real.rpow_nonneg hlXℓ0 _)
            (mul_nonneg hCp0 (mul_nonneg (pow_nonneg (by norm_num) d) hX0.le))
      _ = Mℓ := by rw [hLpow, hMℓdef, hK₁]; ring
  have hM : ∀ ℓ ≤ d, ∀ t : ℝ, ∫ γ' in Set.Icc t (t + 1 / (W * V)) ∩
      minorArcs (2 ^ ℓ * X) b D₁, ‖S (2 ^ ℓ * X) γ'‖ ^ 2 ≤ MS := by
    intro ℓ hℓ t
    obtain ⟨Vℓ, hVℓ0, hOkℓ, hVℓ⟩ := hscale ℓ (Finset.mem_range.2 (Nat.lt_succ_of_le hℓ))
    have hEm : MeasurableSet (minorArcs (2 ^ ℓ * X) b D₁) := by
      unfold minorArcs; exact (measurableSet_majP _ _ _ _).compl
    have hcov := arc_cover (continuous_normSq_S (2 ^ ℓ * X)) (fun x => sq_nonneg _) hEm
      (a := 1 / (W * V)) (by positivity) hVℓ0 hMℓ0 (hblock ℓ hℓ Vℓ hOkℓ) t
    refine hcov.trans (mul_le_mul_of_nonneg_right ?_ hMℓ0)
    have : 1 / (W * V) * Vℓ ≤ 2 * L ^ N / (W * q) := by
      rw [hVdef, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      calc Vℓ * (W * q) ≤ (2 * L ^ N * (L₀ : ℝ)) * (W * q) :=
            mul_le_mul_of_nonneg_right hVℓ (by positivity)
        _ = 2 * L ^ N * (W * (q * (L₀ : ℝ))) := by ring
    linarith
  -- R13.5b+c on every arc of length `1/V`
  have hT := hTTX (w X) bb rr hWX hbW hr.2 b D₁ V MS hV1 _ hMc htrans hM
  -- R13.5f
  have hρ0 : 0 < L ^ (D₁ + 1) / X' := div_pos (Real.rpow_pos_of_pos hL0 _) hX'0
  have hMcρ : (majP X X' (b + 1) (D₁ + 1))ᶜ ⊆ {β | L ^ (D₁ + 1) / X' < distZ β} := by
    intro β hβ
    simp only [Set.mem_setOf_eq]
    by_contra hcon
    push_neg at hcon
    rw [Set.mem_compl_iff] at hβ
    apply hβ
    simp only [majP, Set.mem_setOf_eq]
    refine ⟨1, le_rfl, ?_, 0, ?_, ?_⟩
    · rw [Nat.cast_one]; exact Real.one_le_rpow hL1 (by linarith)
    · first | rfl | simp | decide
    · rw [Int.cast_zero, zero_div, sub_zero]; exact hcon
  have hE := hOT (aX (w X) X) (bX d (w X) X) _ V hρ0 hV1 _ hMc hMcρ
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
  have h3 : 3 * (C₀ * Q) * L ^ (A + B + 2) ≤ X ^ (1 / 4 : ℝ) := by
    calc 3 * (C₀ * Q) * L ^ (A + B + 2) ≤ (3 * C₀ * Q + 1) * L ^ (A + B + 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hL0.le _)
      _ ≤ X ^ (1 / 4 : ℝ) := h8
  have hρinv : 1 / (L ^ (D₁ + 1) / X') = X' / L ^ (D₁ + 1) := one_div_div _ _
  rw [hρinv, hMSdef, hMℓdef, hA0def]
  exact final_arith2 A B N hC₀ hQ0 hc₁0 hK₁0 hq1R hL1 hW1 hWL hX'0.le hXW hqR hD₁AB hX3414
    (Real.rpow_nonneg hX0.le _) hc1 hc2 h3

end H4P.HL.E.H0d5
