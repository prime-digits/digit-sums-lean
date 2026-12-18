import DigitSums.H4P.HL.E.R13_MinorParts

/-!
# R13.5 (Duet E, seat `R13_Minor`): the minor arcs of `lem:parseval-sharp`

Paper: `notes/duet/out/D/h4-v7.2/H4-final-v7.3.tex` (v7.3), proof of `lem:parseval-sharp`,
minor-arc bullet, l.280–283.

Status: **DRAFT** (written, not compiled: `/home/claude/gate/READY` was absent).

Target: `H4P.HL.E.R13.MinorArcBound K κ d k η w` (`R13_ParsevalSharp.lean`), under the theorem's
hypothesis `AllCenterL2 θ` (`SpecHL`, eq:all-center-L2) with `θ < η`, plus `1 ≤ k`, `η ≤ 1` and
`W(w(X)) ≤ log X` eventually (the hypotheses available in `R15ChildrenArcs`).

## Sub-node plan (R13.5a–f) and what is done

Notation: `L = log X`, `W = primorial (w X)`, `X' = X/W`, `q = q' W^{b'}` (`q' ≤ Q`, `b' ≤ B`),
`L₀ = H4P.HL.D.R15.L0 …`, `F = |f̂|²`, `𝔪' = (majP X X' (b+1) (D₁+1))ᶜ`.

| id | content | Lean | status |
|---|---|---|---|
| R13.5a | kernel covering: `∫₀¹ 1_{𝔪'}F K(·-γ) ≤ C₀ q sup_J ∫_J 1_{𝔪'}F`, `|J| = 1/V`, `1 ≤ V ≤ qL₀` | `KernelCover` | OPEN (elementary) |
| R13.5b+c | `W`-trick + dyadic tiling + boundary + prime powers, per arc | `TileTransfer` | OPEN (elementary) |
| R13.5d | arc transport `γ ∈ 𝔐_{b,D}(2^ℓX) ⇒ c - Wγ ∈ 𝔐'_{b+1,D+1}` | `transport` (Parts) | DRAFT, proved |
| R13.5e | apply `AllCenterL2 θ` at `A₀ = A+B+3`, `δ = (η-θ)/2`, `V'' = WV = 2^d X^{θ+δ}`; enlarge `D` | in `minorArcBound_of_children` | DRAFT, proved |
| R13.5f | `∫_J 1_{𝔪'} |Ê|² ≤ X'/L^{D₁+1}` | `OneHatTail` | OPEN (elementary) |
| R13.5g | the size facts (`V ≥ 1`, `V ≤ L₀`, `V'' ∈ [X_ℓ^{θ+δ}, X_ℓ]`) and the final arithmetic | `final_arith`, in the assembly | DRAFT, proved |

The choice `V = 2^d X^{θ+δ} / W` (instead of the paper's `V = H^k`, l.281) makes every arc in the
`γ`-variable have length exactly `1/(2^d X^{θ+δ})`, inside the range `[X_ℓ^{θ+δ}, X_ℓ]` of
`AllCenterL2` for every dyadic block `X_ℓ = 2^ℓ X`, `ℓ ≤ d`; it needs only `V ≤ L₀`, which holds
since `L₀ ≥ X^{η - o(1)}` and `θ + δ < η`.

The loss from the covering is `C₀ q ≤ C₀ Q W^B ≤ C₀ Q L^B` and from the `W`-trick a factor `W ≤ L`
(this is where `W ≤ log X` is used), so `AllCenterL2` is applied with `A₀ = A + B + 3` (finding
already known to Duet E: with `W ≤ log X` in place of `W ≤ (log log X)^{1/100}`, the exponent
must depend on `B`; fine, since eq:all-center-L2 holds for every `A`).

## Main results (DRAFT)

* `final_arith` — the arithmetic of l.282–283 (three terms, each `≤ X'/(3L^A)`).
* `minorArcBound_of_children` — **R13.5**: `AllCenterL2 θ`, `θ < η ≤ 1`, `1 ≤ k`,
  `W ≤ log X` eventually, and the three open elementary children ⇒ `MinorArcBound K κ d k η w`.
* `R15ChildrenMaj`, `r15ChildrenArcs_of_maj` — `R15ChildrenArcs` with `MinorArcBound` discharged.
-/

open Finset MeasureTheory Filter

namespace H4P.HL.E.R13.Minor

open H4P.SpecHL H4P.HL H4P.HL.E.R13

/-! ### The final arithmetic (l.282–283) -/

/-- With `q ≤ Q R`, `R = L^B`, `P = L^A`, `1 ≤ W ≤ L`, `X = W X'`,
`M_b = K_c X / (P R L³)` (the `AllCenterL2` bound at `A₀ = A + B + 3`),
`ρ⁻¹ ≤ X'/(P R L²)` (the `1̂` tail with `D₁ + 1 ≥ A + B + 2`), `X^{3/4} X^{1/4} = X`, and
`3 C₀ c₁ K_c Q ≤ L`, `6 C₀ Q ≤ L`, `3 C₀ Q L^{A+B+2} ≤ X^{1/4}`:
`C₀ q (c₁ W M_b + W X^{3/4} + 2ρ⁻¹) ≤ X'/L^A`. -/
theorem final_arith {C₀ Qr Kc c₁ q W L X X' P R Mb ρinv X34 X14 : ℝ}
    (hC₀ : 0 ≤ C₀) (hQ : 0 ≤ Qr) (hKc : 0 ≤ Kc) (hc₁ : 0 ≤ c₁) (hq0 : 0 ≤ q)
    (hL1 : 1 ≤ L) (hW1 : 1 ≤ W) (hWL : W ≤ L) (hP : 0 < P) (hR : 0 < R)
    (hX'0 : 0 ≤ X') (hX : X = W * X') (hqR : q ≤ Qr * R)
    (hMb : Mb = Kc * X / (P * R * L ^ 3))
    (hρ0 : 0 ≤ ρinv) (hρ : ρinv ≤ X' / (P * R * L ^ 2))
    (hX3414 : X34 * X14 = X) (hX34 : 0 ≤ X34)
    (h1 : 3 * (C₀ * (c₁ * Kc) * Qr) ≤ L) (h2 : 6 * (C₀ * Qr) ≤ L)
    (h3 : 3 * (C₀ * Qr) * (R * L ^ 2 * P) ≤ X14) :
    C₀ * q * (c₁ * W * Mb + W * X34 + 2 * ρinv) ≤ X' / P := by
  have hL0 : 0 < L := by linarith
  have hLne : L ≠ 0 := hL0.ne'
  have hPne : P ≠ 0 := hP.ne'
  have hRne : R ≠ 0 := hR.ne'
  have hW0 : 0 < W := by linarith
  have hu0 : 0 ≤ X' / P := div_nonneg hX'0 hP.le
  have hqR' : q / R ≤ Qr := by rw [div_le_iff₀ hR]; linarith
  -- term 1: the `AllCenterL2` part
  have hT1 : C₀ * q * (c₁ * W * Mb) ≤ X' / P / 3 := by
    have e1 : C₀ * q * (c₁ * W * Mb) =
        (C₀ * (c₁ * Kc)) * (q / R) * (W / L) ^ 2 * (X' / P / L) := by
      rw [hMb, hX]; ring
    have hWL1 : (W / L) ^ 2 ≤ 1 :=
      pow_le_one₀ (div_nonneg hW0.le hL0.le) ((div_le_one hL0).2 hWL)
    have hA : 0 ≤ C₀ * (c₁ * Kc) := mul_nonneg hC₀ (mul_nonneg hc₁ hKc)
    have huL : 0 ≤ X' / P / L := div_nonneg hu0 hL0.le
    calc C₀ * q * (c₁ * W * Mb)
        = (C₀ * (c₁ * Kc)) * (q / R) * (W / L) ^ 2 * (X' / P / L) := e1
      _ ≤ (C₀ * (c₁ * Kc)) * Qr * 1 * (X' / P / L) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hqR' hA) hWL1
            (sq_nonneg _) (mul_nonneg hA hQ)) huL
      _ = (C₀ * (c₁ * Kc) * Qr) * (X' / P) / L := by ring
      _ ≤ (L / 3) * (X' / P) / L :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hu0) hL0.le
      _ = X' / P / 3 := by field_simp; try ring
  -- term 2: boundary and prime powers
  have hT2 : C₀ * q * (W * X34) ≤ X' / P / 3 := by
    have hqW : q * W ≤ Qr * R * L := mul_le_mul hqR hWL hW0.le (mul_nonneg hQ hR.le)
    have hB : 0 ≤ C₀ * Qr * R * L * X34 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC₀ hQ) hR.le) hL0.le) hX34
    have s1 : C₀ * q * (W * X34) ≤ C₀ * Qr * R * L * X34 := by
      calc C₀ * q * (W * X34) = C₀ * (q * W) * X34 := by ring
        _ ≤ C₀ * (Qr * R * L) * X34 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqW hC₀) hX34
        _ = C₀ * Qr * R * L * X34 := by ring
    have hnn : 0 ≤ 3 * P * (C₀ * Qr * R * L * X34) := mul_nonneg (by linarith) hB
    have s2 : W * (3 * P * (C₀ * Qr * R * L * X34)) ≤ W * X' := by
      calc W * (3 * P * (C₀ * Qr * R * L * X34)) ≤ L * (3 * P * (C₀ * Qr * R * L * X34)) :=
            mul_le_mul_of_nonneg_right hWL hnn
        _ = (3 * (C₀ * Qr) * (R * L ^ 2 * P)) * X34 := by ring
        _ ≤ X14 * X34 := mul_le_mul_of_nonneg_right h3 hX34
        _ = W * X' := by rw [← hX, ← hX3414]; ring
    have s3 : 3 * P * (C₀ * Qr * R * L * X34) ≤ X' := le_of_mul_le_mul_left s2 hW0
    rw [div_div, le_div_iff₀ (by linarith : (0 : ℝ) < P * 3)]
    calc C₀ * q * (W * X34) * (P * 3) ≤ C₀ * Qr * R * L * X34 * (P * 3) :=
          mul_le_mul_of_nonneg_right s1 (by linarith)
      _ = 3 * P * (C₀ * Qr * R * L * X34) := by ring
      _ ≤ X' := s3
  -- term 3: the `1̂` tail
  have hT3 : C₀ * q * (2 * ρinv) ≤ X' / P / 3 := by
    have hL2 : L ≤ L ^ 2 := le_self_pow₀ hL1 (by norm_num)
    have s1 : C₀ * q * (2 * ρinv) ≤ C₀ * (Qr * R) * (2 * (X' / (P * R * L ^ 2))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hqR hC₀) (by linarith) (by linarith)
        (mul_nonneg hC₀ (mul_nonneg hQ hR.le))
    have e2 : C₀ * (Qr * R) * (2 * (X' / (P * R * L ^ 2))) =
        (2 * (C₀ * Qr)) * (X' / P) / L ^ 2 := by
      field_simp; try ring
    have s3 : (2 * (C₀ * Qr)) * (X' / P) / L ^ 2 ≤ (L ^ 2 / 3) * (X' / P) / L ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hu0) (sq_nonneg L)
    have e4 : (L ^ 2 / 3) * (X' / P) / L ^ 2 = X' / P / 3 := by field_simp; try ring
    linarith
  have e : C₀ * q * (c₁ * W * Mb + W * X34 + 2 * ρinv) =
      C₀ * q * (c₁ * W * Mb) + C₀ * q * (W * X34) + C₀ * q * (2 * ρinv) := by ring
  rw [e]
  linarith

/-! ### R13.5: assembly -/

/-- **R13.5 (l.280–283): the minor-arc bound from `eq:all-center-L2`.** Under `AllCenterL2 θ`
with `0 ≤ θ < η ≤ 1`, `1 ≤ k`, `W(w(X)) ≤ log X` eventually, and the three open elementary
children `KernelCover` (R13.5a), `TileTransfer d k` (R13.5b+c), `OneHatTail` (R13.5f):
`MinorArcBound K κ d k η w`. For given `Q, B, A`: `A₀ = A + B + 3`, `δ = (η - θ)/2`,
`(b, D, C)` from `AllCenterL2 θ A₀ δ`, `D₁ = max(D, A + B + 2)`, `b_arc = b + 1`,
`D_arc = D₁ + 1`. -/
theorem minorArcBound_of_children (K : C3.KappaData) (κ : ℝ) (d k : ℕ) (hk : 1 ≤ k)
    (θ η : ℝ) (hθ0 : 0 ≤ θ) (hθη : θ < η) (hη1 : η ≤ 1) (w : ℝ → ℕ)
    (hW : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X)
    (hL2 : AllCenterL2 θ) (hKC : KernelCover) (hTT : TileTransfer d k) (hOT : OneHatTail) :
    MinorArcBound K κ d k η w := by
  intro Q B A
  obtain ⟨C₀, hC₀, hKC⟩ := hKC
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (η - θ) / 2 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hs0 : 0 < θ + δ := by linarith
  have hsη : θ + δ < η := by rw [hδ]; linarith
  have hs1 : θ + δ < 1 := by linarith
  obtain ⟨b, D, hb, hD, C, hC⟩ := hL2 ((A + B + 3 : ℕ) : ℝ) (by positivity) δ hδ0
  obtain ⟨Cp, hCp⟩ : ∃ Cp : ℝ, Cp = max C 0 := ⟨_, rfl⟩
  have hCp0 : 0 ≤ Cp := by rw [hCp]; exact le_max_right _ _
  have hCCp : C ≤ Cp := by rw [hCp]; exact le_max_left _ _
  obtain ⟨D₁, hD₁⟩ : ∃ D₁ : ℝ, D₁ = max D ((A + B + 2 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hDD₁ : D ≤ D₁ := by rw [hD₁]; exact le_max_left _ _
  have hD₁AB : ((A + B + 2 : ℕ) : ℝ) ≤ D₁ := by rw [hD₁]; exact le_max_right _ _
  have hD₁0 : 0 ≤ D₁ := le_trans (Nat.cast_nonneg _) hD₁AB
  obtain ⟨ee, hee⟩ : ∃ ee : ℝ, ee = |(2 * (K.Dstar : ℝ) + k) / κ| := ⟨_, rfl⟩
  have hee0 : 0 ≤ ee := by rw [hee]; exact abs_nonneg _
  have hee1 : (2 * (K.Dstar : ℝ) + k) / κ ≤ ee := by rw [hee]; exact le_abs_self _
  -- the constants
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hc₁0 : (0 : ℝ) ≤ 2 * ((d : ℝ) + 2) * ((d : ℝ) + 1) := by positivity
  have hKc0 : 0 ≤ Cp * 2 ^ d := mul_nonneg hCp0 (pow_nonneg (by norm_num) d)
  have hk1 : 0 ≤ 3 * (C₀ * (2 * ((d : ℝ) + 2) * ((d : ℝ) + 1) * (Cp * 2 ^ d)) * Q) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hC₀ (mul_nonneg hc₁0 hKc0)) hQ0)
  have hk2 : 0 ≤ 6 * (C₀ * Q) := mul_nonneg (by norm_num) (mul_nonneg hC₀ hQ0)
  have hk3 : 0 ≤ (2 : ℝ) ^ b := Real.rpow_nonneg (by norm_num) b
  have hk4 : 0 ≤ (2 : ℝ) ^ D₁ := Real.rpow_nonneg (by norm_num) D₁
  have hk5 : 0 ≤ (d : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by norm_num))
  have hK3 : 0 < 3 * C₀ * Q + 1 := by
    have : 0 ≤ 3 * C₀ * Q := mul_nonneg (mul_nonneg (by norm_num) hC₀) hQ0
    linarith
  refine ⟨b + 1, D₁ + 1, by linarith, by linarith, ?_⟩
  -- the size facts for large `X`
  have F5 : ∀ᶠ X : ℝ in atTop, Real.log X ≤ X ^ (θ + δ) := by
    filter_upwards [(isLittleO_log_rpow_atTop hs0).bound one_pos, eventually_ge_atTop (1 : ℝ)]
      with X hX hX1
    have hX0' : (0 : ℝ) ≤ X := by linarith
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hX0' (θ + δ))] at hX
    exact (le_abs_self _).trans hX
  have F6 : ∀ᶠ X : ℝ in atTop, (2 : ℝ) ^ d * X ^ (θ + δ) ≤ X := by
    filter_upwards [(tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 - (θ + δ))).eventually_ge_atTop
        ((2 : ℝ) ^ d), eventually_gt_atTop (0 : ℝ)] with X hX hX0
    calc (2 : ℝ) ^ d * X ^ (θ + δ) ≤ X ^ (1 - (θ + δ)) * X ^ (θ + δ) :=
          mul_le_mul_of_nonneg_right hX (Real.rpow_nonneg hX0.le _)
      _ = X := by rw [← Real.rpow_add hX0, sub_add_cancel, Real.rpow_one]
  have F7 : ∀ᶠ X : ℝ in atTop,
      (2 : ℝ) ^ (d + 1) * X ^ (θ + δ) * Real.log X ^ (ee + 1) ≤ X ^ η := by
    have hc : (0 : ℝ) < 1 / 2 ^ (d + 1) := by positivity
    filter_upwards [(isLittleO_log_rpow_rpow_atTop (ee + 1)
        (by linarith : (0 : ℝ) < η - (θ + δ))).bound hc, eventually_ge_atTop (1 : ℝ)]
      with X hX hX1
    have hX0 : 0 < X := by linarith
    have hl0 : 0 ≤ Real.log X := Real.log_nonneg hX1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hl0 _),
      abs_of_nonneg (Real.rpow_nonneg hX0.le _)] at hX
    have hsplit : X ^ η = X ^ (θ + δ) * X ^ (η - (θ + δ)) := by
      rw [← Real.rpow_add hX0]; congr 1; ring
    have h2 : (0 : ℝ) < 2 ^ (d + 1) := by positivity
    rw [hsplit]
    calc (2 : ℝ) ^ (d + 1) * X ^ (θ + δ) * Real.log X ^ (ee + 1)
        ≤ (2 : ℝ) ^ (d + 1) * X ^ (θ + δ) * (1 / 2 ^ (d + 1) * X ^ (η - (θ + δ))) :=
          mul_le_mul_of_nonneg_left hX (mul_nonneg h2.le (Real.rpow_nonneg hX0.le _))
      _ = X ^ (θ + δ) * X ^ (η - (θ + δ)) * (2 ^ (d + 1) * (1 / 2 ^ (d + 1))) := by ring
      _ = X ^ (θ + δ) * X ^ (η - (θ + δ)) := by rw [mul_one_div_cancel h2.ne', mul_one]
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
  filter_upwards [hTT, hW, eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop
      (1 + 3 * (C₀ * (2 * ((d : ℝ) + 2) * ((d : ℝ) + 1) * (Cp * 2 ^ d)) * Q) + 6 * (C₀ * Q) +
        (2 : ℝ) ^ b + (2 : ℝ) ^ D₁ + (d : ℝ) * Real.log 2),
    F5, F6, F7, F8] with X hTTX hWX hX2 hcc h5 h6 h7 h8
  intro H bb rr hval q' hq' b' hb' γ
  -- basic facts at this `X`
  have hX0 : 0 < X := by linarith
  have hL1 : 1 ≤ Real.log X := by linarith
  have hL0 : 0 < Real.log X := by linarith
  have h2b : (2 : ℝ) ^ b ≤ Real.log X := by linarith
  have h2D : (2 : ℝ) ^ D₁ ≤ Real.log X := by linarith
  have hdlog : (d : ℝ) * Real.log 2 ≤ Real.log X := by linarith
  have hWn1 : 1 ≤ primorial (w X) := Nat.succ_le_of_lt (HL2a.primorial_pos (w X))
  have hW1 : (1 : ℝ) ≤ (primorial (w X) : ℝ) := Nat.one_le_cast.2 hWn1
  have hW0 : (0 : ℝ) < (primorial (w X) : ℝ) := by linarith
  have hX'0 : 0 < H4P.HL.D.R15.Xp (w X) X := by unfold H4P.HL.D.R15.Xp; exact div_pos hX0 hW0
  have hXW : X = (primorial (w X) : ℝ) * H4P.HL.D.R15.Xp (w X) X := by
    unfold H4P.HL.D.R15.Xp; rw [mul_div_assoc', mul_div_cancel_left₀ _ hW0.ne']
  -- the admissible pair: `1 ≤ r ≤ W`, `b < W`
  have hrb := (Finset.mem_filter.1 hval.2.2).1
  rw [Finset.mem_product] at hrb
  have hr := Finset.mem_Icc.1 hrb.1
  have hbW := Finset.mem_range.1 hrb.2
  -- the dyadic blocks `X_ℓ = 2^ℓ X`
  have hXℓ : ∀ ℓ : ℕ, X ≤ 2 ^ ℓ * X := fun ℓ =>
    le_mul_of_one_le_left hX0.le (one_le_pow₀ (by norm_num))
  have hlogℓ1 : ∀ ℓ : ℕ, 1 ≤ Real.log (2 ^ ℓ * X) := fun ℓ =>
    hL1.trans (Real.log_le_log hX0 (hXℓ ℓ))
  have hlogℓ : ∀ ℓ ≤ d, Real.log (2 ^ ℓ * X) ≤ 2 * Real.log X := by
    intro ℓ hℓ
    rw [Real.log_mul (by positivity) hX0.ne', Real.log_pow]
    have : (ℓ : ℝ) * Real.log 2 ≤ d * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hℓ) (Real.log_nonneg (by norm_num))
    linarith
  -- the modulus `q = q' W^{b'}`
  have hq1 : 1 ≤ q' * primorial (w X) ^ b' :=
    Nat.succ_le_of_lt (Nat.mul_pos (by have := (Finset.mem_Icc.1 hq').1; omega)
      (pow_pos (HL2a.primorial_pos _) _))
  have hq1R : (1 : ℝ) ≤ ((q' * primorial (w X) ^ b' : ℕ) : ℝ) := by exact_mod_cast hq1
  have hqR : ((q' * primorial (w X) ^ b' : ℕ) : ℝ) ≤ (Q : ℝ) * Real.log X ^ B := by
    have hq'Q : (q' : ℝ) ≤ Q := by exact_mod_cast (Finset.mem_Icc.1 hq').2
    have hb'B := (Finset.mem_Icc.1 hb').2
    push_cast
    exact mul_le_mul hq'Q ((pow_le_pow_right₀ hW1 hb'B).trans
      (pow_le_pow_left₀ hW0.le hWX B)) (by positivity) hQ0
  -- the arc length `1/V`, `V = 2^d X^{θ+δ} / W`
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = 2 ^ d * X ^ (θ + δ) / (primorial (w X) : ℝ) := ⟨_, rfl⟩
  have hWV : (primorial (w X) : ℝ) * V = 2 ^ d * X ^ (θ + δ) := by
    rw [hVdef, mul_div_assoc', mul_div_cancel_left₀ _ hW0.ne']
  have hXs0 : 0 ≤ X ^ (θ + δ) := Real.rpow_nonneg hX0.le _
  have hXs2 : X ^ (θ + δ) ≤ 2 ^ d * X ^ (θ + δ) :=
    le_mul_of_one_le_left hXs0 (one_le_pow₀ (by norm_num))
  have hV1 : 1 ≤ V := by
    rw [hVdef, le_div_iff₀ hW0, one_mul]
    linarith
  -- `V ≤ L₀` (R13.5g)
  have hHη : X ^ η ≤ (H : ℝ) := hval.1
  have hXsη : X ^ (θ + δ) ≤ X ^ η := Real.rpow_le_rpow_of_exponent_le (by linarith) hsη.le
  have hHW1 : 1 ≤ (H : ℝ) / (primorial (w X) : ℝ) := by
    rw [le_div_iff₀ hW0, one_mul]; linarith
  have hHp : (H : ℝ) / (primorial (w X) : ℝ) ≤ 2 * (H4P.HL.D.R15.Hp (w X) H : ℝ) := by
    have h1 := Nat.lt_floor_add_one ((H : ℝ) / (primorial (w X) : ℝ))
    have h2 : (1 : ℝ) ≤ (⌊(H : ℝ) / (primorial (w X) : ℝ)⌋₊ : ℝ) :=
      Nat.one_le_cast.2 (Nat.floor_pos.2 hHW1)
    unfold H4P.HL.D.R15.Hp
    linarith
  have hy1 : Real.log X ^ (-ee) * (X ^ η / Real.log X) ≤
      (primorial (w X) : ℝ) ^ (-((2 * K.Dstar + k) / κ)) * (2 * (H4P.HL.D.R15.Hp (w X) H : ℝ)) ^ k := by
    have a1 : Real.log X ^ (-ee) ≤ (primorial (w X) : ℝ) ^ (-((2 * K.Dstar + k) / κ)) :=
      (Real.rpow_le_rpow_of_nonpos hW0 hWX (neg_nonpos.2 hee0)).trans
        (Real.rpow_le_rpow_of_exponent_le hW1 (neg_le_neg hee1))
    have a2 : X ^ η / Real.log X ≤ (2 * (H4P.HL.D.R15.Hp (w X) H : ℝ)) ^ k := by
      calc X ^ η / Real.log X ≤ (H : ℝ) / (primorial (w X) : ℝ) :=
            div_le_div₀ (Nat.cast_nonneg _) hHη hW0 hWX
        _ ≤ ((H : ℝ) / (primorial (w X) : ℝ)) ^ k := le_self_pow₀ hHW1 (by omega)
        _ ≤ (2 * (H4P.HL.D.R15.Hp (w X) H : ℝ)) ^ k :=
            pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hW0.le) hHp k
    exact mul_le_mul a1 a2 (div_nonneg (Real.rpow_nonneg hX0.le _) hL0.le)
      (Real.rpow_nonneg hW0.le _)
  have hy2 : 2 * V ≤ Real.log X ^ (-ee) * (X ^ η / Real.log X) := by
    have k1 : 2 * V ≤ 2 ^ (d + 1) * X ^ (θ + δ) := by
      rw [hVdef]
      calc 2 * (2 ^ d * X ^ (θ + δ) / (primorial (w X) : ℝ))
          = (2 ^ d * X ^ (θ + δ) * 2) / (primorial (w X) : ℝ) := by ring
        _ ≤ 2 ^ d * X ^ (θ + δ) * 2 :=
            div_le_self (mul_nonneg (mul_nonneg (by positivity) hXs0) (by norm_num)) hW1
        _ = 2 ^ (d + 1) * X ^ (θ + δ) := by ring
    have k2 : Real.log X ^ (-ee) *
        (2 ^ (d + 1) * X ^ (θ + δ) * Real.log X ^ (ee + 1) / Real.log X) =
          2 ^ (d + 1) * X ^ (θ + δ) := by
      calc Real.log X ^ (-ee) *
            (2 ^ (d + 1) * X ^ (θ + δ) * Real.log X ^ (ee + 1) / Real.log X)
          = 2 ^ (d + 1) * X ^ (θ + δ) *
              (Real.log X ^ (-ee) * Real.log X ^ (ee + 1) / Real.log X) := by ring
        _ = 2 ^ (d + 1) * X ^ (θ + δ) := by
            rw [← Real.rpow_add hL0, show -ee + (ee + 1) = (1 : ℝ) by ring, Real.rpow_one,
              div_self hL0.ne', mul_one]
    have k3 : Real.log X ^ (-ee) *
        (2 ^ (d + 1) * X ^ (θ + δ) * Real.log X ^ (ee + 1) / Real.log X) ≤
          Real.log X ^ (-ee) * (X ^ η / Real.log X) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h7 hL0.le)
        (Real.rpow_nonneg hL0.le _)
    linarith
  have hL0V : V ≤ (H4P.HL.D.R15.L0 K κ k (w X) H : ℝ) := by
    have hfl := Nat.lt_floor_add_one
      ((primorial (w X) : ℝ) ^ (-((2 * K.Dstar + k) / κ)) * (2 * (H4P.HL.D.R15.Hp (w X) H : ℝ)) ^ k)
    unfold H4P.HL.D.R15.L0
    linarith
  have hLz1 : 1 ≤ H4P.HL.D.R15.L0 K κ k (w X) H := by
    have : (1 : ℝ) ≤ (H4P.HL.D.R15.L0 K κ k (w X) H : ℝ) := hV1.trans hL0V
    exact_mod_cast this
  have hVL : V ≤ ((q' * primorial (w X) ^ b' : ℕ) : ℝ) * (H4P.HL.D.R15.L0 K κ k (w X) H : ℝ) :=
    hL0V.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hq1R)
  -- R13.5d: the minor set `𝔪'` pulls back into the minor arcs of every block
  have hMc : MeasurableSet (majP X (H4P.HL.D.R15.Xp (w X) X) (b + 1) (D₁ + 1))ᶜ :=
    (measurableSet_majP _ _ _ _).compl
  have htrans : ∀ ℓ ≤ d, ∀ c : ℤ, ∀ γ' : ℝ,
      (c : ℝ) - (primorial (w X) : ℝ) * γ' ∈ (majP X (H4P.HL.D.R15.Xp (w X) X) (b + 1) (D₁ + 1))ᶜ →
        γ' ∈ minorArcs (2 ^ ℓ * X) b D₁ := by
    intro ℓ hℓ c γ' hmem
    rw [Set.mem_compl_iff] at hmem
    show γ' ∉ majorArcs (2 ^ ℓ * X) b D₁
    intro hmaj
    exact hmem (transport (primorial (w X)) hWn1 c γ' hX0 (hXℓ ℓ)
      hL1 (Real.log_nonneg ((by linarith [hXℓ ℓ]) : (1 : ℝ) ≤ 2 ^ ℓ * X)) (hlogℓ ℓ hℓ)
      hb.le hD₁0 h2b h2D hmaj)
  -- R13.5e: `AllCenterL2 θ` on every block, at `V'' = W V = 2^d X^{θ+δ}`
  obtain ⟨Mb, hMbdef⟩ : ∃ Mb : ℝ, Mb = Cp * 2 ^ d * X / Real.log X ^ (A + B + 3) := ⟨_, rfl⟩
  have hM : ∀ ℓ ≤ d, ∀ t : ℝ, ∫ γ' in Set.Icc t (t + 1 / ((primorial (w X) : ℝ) * V)) ∩
      minorArcs (2 ^ ℓ * X) b D₁, ‖S (2 ^ ℓ * X) γ'‖ ^ 2 ≤ Mb := by
    intro ℓ hℓ t
    have hXℓ2 : 2 ≤ 2 ^ ℓ * X := le_trans hX2 (hXℓ ℓ)
    have h2ℓ : (2 : ℝ) ^ ℓ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hℓ
    have hV1' : (2 ^ ℓ * X) ^ (θ + δ) ≤ (primorial (w X) : ℝ) * V := by
      rw [hWV, Real.mul_rpow (by positivity) hX0.le]
      have h1 : ((2 : ℝ) ^ ℓ) ^ (θ + δ) ≤ (2 : ℝ) ^ d :=
        calc ((2 : ℝ) ^ ℓ) ^ (θ + δ) ≤ ((2 : ℝ) ^ ℓ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hs1.le
          _ = (2 : ℝ) ^ ℓ := Real.rpow_one _
          _ ≤ (2 : ℝ) ^ d := h2ℓ
      exact mul_le_mul_of_nonneg_right h1 hXs0
    have hV2' : (primorial (w X) : ℝ) * V ≤ 2 ^ ℓ * X := by
      rw [hWV]; linarith [hXℓ ℓ]
    have h0 := hC (2 ^ ℓ * X) hXℓ2 ((primorial (w X) : ℝ) * V) hV1' hV2' t
    refine (minor_enlarge (by linarith [hXℓ ℓ]) (hlogℓ1 ℓ) le_rfl hDD₁ t _).trans (h0.trans ?_)
    have hlXℓ : Real.log X ≤ Real.log (2 ^ ℓ * X) := Real.log_le_log hX0 (hXℓ ℓ)
    have hlXℓ0 : 0 ≤ Real.log (2 ^ ℓ * X) := by linarith
    have hpow : Real.log (2 ^ ℓ * X) ^ (-((A + B + 3 : ℕ) : ℝ)) ≤
        Real.log X ^ (-((A + B + 3 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hL0 hlXℓ (neg_nonpos.2 (Nat.cast_nonneg _))
    have hLpow : Real.log X ^ (-((A + B + 3 : ℕ) : ℝ)) = 1 / Real.log X ^ (A + B + 3) := by
      rw [Real.rpow_neg hL0.le, Real.rpow_natCast, one_div]
    calc C * (2 ^ ℓ * X) * Real.log (2 ^ ℓ * X) ^ (-((A + B + 3 : ℕ) : ℝ))
        ≤ Cp * (2 ^ ℓ * X) * Real.log (2 ^ ℓ * X) ^ (-((A + B + 3 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCCp (by linarith [hXℓ ℓ]))
            (Real.rpow_nonneg hlXℓ0 _)
      _ ≤ Cp * (2 ^ d * X) * Real.log X ^ (-((A + B + 3 : ℕ) : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2ℓ hX0.le) hCp0)
            hpow (Real.rpow_nonneg hlXℓ0 _) (mul_nonneg hCp0 (mul_nonneg (pow_nonneg (by norm_num) d) hX0.le))
      _ = Mb := by rw [hLpow, hMbdef]; ring
  -- R13.5b+c and R13.5f on every arc of length `1/V`
  have hT := hTTX (w X) bb rr hWX hbW hr.2 b D₁ V Mb hV1 _ hMc htrans hM
  have hρ0 : 0 < Real.log X ^ (D₁ + 1) / H4P.HL.D.R15.Xp (w X) X :=
    div_pos (Real.rpow_pos_of_pos hL0 _) hX'0
  have hMcρ : (majP X (H4P.HL.D.R15.Xp (w X) X) (b + 1) (D₁ + 1))ᶜ ⊆
      {β | Real.log X ^ (D₁ + 1) / H4P.HL.D.R15.Xp (w X) X < distZ β} := by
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
  -- R13.5a
  have hGm : Measurable ((majP X (H4P.HL.D.R15.Xp (w X) X) (b + 1) (D₁ + 1))ᶜ.indicator
      (Fsq (H4P.HL.D.R13.Sf d (w X) X) (H4P.HL.D.R15.fZ d k (w X) bb rr X))) :=
    (continuous_Fsq _ _).measurable.indicator hMc
  have hG0 : ∀ x, 0 ≤ (majP X (H4P.HL.D.R15.Xp (w X) X) (b + 1) (D₁ + 1))ᶜ.indicator
      (Fsq (H4P.HL.D.R13.Sf d (w X) X) (H4P.HL.D.R15.fZ d k (w X) bb rr X)) x :=
    Set.indicator_nonneg fun x _ => Fsq_nonneg _ _ x
  have hGb : ∀ x, (majP X (H4P.HL.D.R15.Xp (w X) X) (b + 1) (D₁ + 1))ᶜ.indicator
      (Fsq (H4P.HL.D.R13.Sf d (w X) X) (H4P.HL.D.R15.fZ d k (w X) bb rr X)) x ≤
        (∑ n ∈ H4P.HL.D.R13.Sf d (w X) X, |H4P.HL.D.R15.fZ d k (w X) bb rr X n|) ^ 2 := fun x =>
    (Set.indicator_le_self' (fun x _ => Fsq_nonneg _ _ x) x).trans (Fsq_le _ _ x)
  have hMt : ∀ t : ℝ, ∫ x in Set.Icc t (t + 1 / V),
      (majP X (H4P.HL.D.R15.Xp (w X) X) (b + 1) (D₁ + 1))ᶜ.indicator
        (Fsq (H4P.HL.D.R13.Sf d (w X) X) (H4P.HL.D.R15.fZ d k (w X) bb rr X)) x ≤
      2 * ((d : ℝ) + 2) * ((d : ℝ) + 1) * (primorial (w X) : ℝ) * Mb +
        (primorial (w X) : ℝ) * X ^ (3 / 4 : ℝ) +
        2 * (1 / (Real.log X ^ (D₁ + 1) / H4P.HL.D.R15.Xp (w X) X)) := by
    intro t
    have h1 := hT t
    have h2 := hE t
    linarith
  have hcover := hKC (q' * primorial (w X) ^ b') (H4P.HL.D.R15.L0 K κ k (w X) H) hq1 hLz1 V hV1 hVL
    _ hGm hG0 _ hGb _ hMt γ
  refine hcover.trans ?_
  -- the final arithmetic
  have hP : 0 < Real.log X ^ A := pow_pos hL0 A
  have hR : 0 < Real.log X ^ B := pow_pos hL0 B
  have hρinv : 1 / (Real.log X ^ (D₁ + 1) / H4P.HL.D.R15.Xp (w X) X) ≤
      H4P.HL.D.R15.Xp (w X) X / (Real.log X ^ A * Real.log X ^ B * Real.log X ^ 2) := by
    rw [one_div_div]
    have hAB : Real.log X ^ A * Real.log X ^ B * Real.log X ^ 2 = Real.log X ^ (A + B + 2) := by
      ring
    have hle : Real.log X ^ (A + B + 2) ≤ Real.log X ^ (D₁ + 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    rw [hAB]
    exact div_le_div_of_nonneg_left hX'0.le (pow_pos hL0 _) hle
  have hX3414 : X ^ (3 / 4 : ℝ) * X ^ (1 / 4 : ℝ) = X := by
    rw [← Real.rpow_add hX0]; norm_num
  have hMb' : Mb = (Cp * 2 ^ d) * X /
      (Real.log X ^ A * Real.log X ^ B * Real.log X ^ 3) := by
    rw [hMbdef]; ring
  have h3 : 3 * (C₀ * Q) * (Real.log X ^ B * Real.log X ^ 2 * Real.log X ^ A) ≤
      X ^ (1 / 4 : ℝ) := by
    calc 3 * (C₀ * Q) * (Real.log X ^ B * Real.log X ^ 2 * Real.log X ^ A)
        = (3 * C₀ * Q) * Real.log X ^ (A + B + 2) := by ring
      _ ≤ (3 * C₀ * Q + 1) * Real.log X ^ (A + B + 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hL0.le _)
      _ ≤ X ^ (1 / 4 : ℝ) := h8
  exact final_arith hC₀ hQ0 hKc0 hc₁0 (Nat.cast_nonneg _) hL1 hW1 hWX hP hR hX'0.le hXW hqR
    hMb' (one_div_pos.2 hρ0).le hρinv hX3414 (Real.rpow_nonneg hX0.le _)
    (by linarith) (by linarith) h3

/-! ### R15's children with `MinorArcBound` discharged -/

/-- `R15ChildrenArcs` (`R13_ParsevalSharp.lean`) without the `MinorArcBound` conjunct. -/
def R15ChildrenMaj : Prop :=
  ∀ θ : ℝ, 0 ≤ θ → θ < 1 / 3 → AllCenterL2 θ →
    ∀ d : ℕ, 2 ≤ d → ∀ η : ℝ, θ < η → η ≤ 1 / (d : ℝ) → ∀ e : ℝ, ∀ Bb : ℕ,
      ∃ K : C3.KappaData, e ≤ K.Cpel ∧ (Bb : ℝ) ≤ K.Bpel ∧ ∃ κ : ℝ, K.Admissible κ ∧
        ∃ w : ℝ → ℕ, Tendsto w atTop atTop ∧
          (∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) ∧
          ∀ k ∈ Icc 1 d, H4P.HL.D.R15.SecondMoment d k η w ∧ H4P.HL.D.R15.TransferT1 K κ d k η w ∧
            MajorArcBound K κ d k η w

/-- **R13.5 plugged into R13.8**: with the three open elementary children of R13.5,
`R15ChildrenMaj → R15ChildrenArcs`. -/
theorem r15ChildrenArcs_of_maj (hKC : KernelCover) (hTT : ∀ d k : ℕ, TileTransfer d k)
    (hOT : OneHatTail) (h : R15ChildrenMaj) : R15ChildrenArcs := by
  intro θ hθ0 hθ hL d hd η hθη hη e Bb
  obtain ⟨K, hKC', hKB, κ, hκ, w, hw, hW, hk⟩ := h θ hθ0 hθ hL d hd η hθη hη e Bb
  refine ⟨K, hKC', hKB, κ, hκ, w, hw, hW, fun k hk' => ?_⟩
  obtain ⟨h1, h2, h4⟩ := hk k hk'
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hη1 : η ≤ 1 := hη.trans ((div_le_one (by linarith : (0 : ℝ) < d)).2 hd1)
  exact ⟨h1, h2, minorArcBound_of_children K κ d k (Finset.mem_Icc.1 hk').1 θ η hθ0 hθη hη1 w hW
    hL hKC (hTT d k) hOT, h4⟩

end H4P.HL.E.R13.Minor
