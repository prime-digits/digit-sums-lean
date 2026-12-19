import DigitSums.H4P.HL.E.R13_MajorAssembly

/-!
# `lem:parseval-sharp` (v7.6), major arcs with a general `L₀`

Paper: `P4v76.tex`, proof of `lem:parseval-sharp`, major-arc regime (l.287–292).

The frozen v7.6 statement quantifies over every `L₀ ≥ 1` with `H^k W^{-C₁} ≤ q L₀ ≤ H^k`.
Seat r13's major-arc theorem `R13Major.majorArcBound_of_arcL2` was stated at the single
`L₀ = D.R15.L0 K κ k (w X) H`, but its proof uses `L₀` only through `L₀ ≥ C₁ (log X)^{4 b_arc}`
(the off-diagonal kernel bound `K ≤ L^{8b}/L₀²`, l.289). `majorGen` is that proof, copied
verbatim with `L₀` quantified (existing files are not edited). The arc `L²` input is the same
`ArcL2 d k w`, proved from Siegel–Walfisz by `R13Major.arcL2_of_arcApprox` and
`R13.SWArc.sWtoArcApprox`.
-/

open Finset MeasureTheory Filter
open scoped Classical

namespace H4P.HL.E.PSharp

open H4P.SpecHL H4P.HL H4P.HL.E.R13 H4P.HL.E.R13Major

set_option maxHeartbeats 1600000 in
/-- **R13.6f with a general `L₀`** (copy of `R13Major.majorArcBound_of_arcL2`, whose only use of
`L₀ = D.R15.L0 …` is the lower bound `L₀ ≥ C₁ (log X)^{4 b_arc}`): for every `b_arc, D_arc > 0`,
`Q, B`, `ε > 0` there is `C₁` such that for large `X`, uniformly in admissible `(b, r)`,
`q' ≤ Q`, `b' ≤ B` and **every** `L₀ ≥ C₁ (log X)^{4 b_arc}`,
`∬_{𝔐'×𝔐'} F(α) F(β) K_{q,L₀}(β − α) ≤ ε X'²`. -/
theorem majorGen (d k : ℕ) (w : ℝ → ℕ) (hw : Tendsto w atTop atTop)
    (hW : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X)
    (hA : ArcL2 d k w) (ba Da : ℝ) (hba : 0 < ba) (hDa : 0 < Da) (Q B : ℕ) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ C₁ : ℝ, ∀ᶠ X : ℝ in atTop, ∀ b r : ℕ, (r, b) ∈ C3.R5BU.admPairsBU d (w X) →
      ∀ q' ∈ Icc 1 Q, ∀ b' ∈ Icc 1 B, ∀ L₀ : ℕ, C₁ * Real.log X ^ (ba * 4) ≤ (L₀ : ℝ) →
        (∫ α in (0 : ℝ)..1, ∫ β in (0 : ℝ)..1,
          (majP X (D.R15.Xp (w X) X) ba Da).indicator
              (Fsq (D.R13.Sf d (w X) X) (D.R15.fZ d k (w X) b r X)) α *
            (majP X (D.R15.Xp (w X) X) ba Da).indicator
              (Fsq (D.R13.Sf d (w X) X) (D.R15.fZ d k (w X) b r X)) β *
            Kq (q' * primorial (w X) ^ b') L₀ (β - α)) ≤
          ε * D.R15.Xp (w X) X ^ 2 := by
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
  refine ⟨C₁, ?_⟩
  -- eventual conditions
  filter_upwards [hA ba Da (ba * 4 + 1) hba hDa, hW,
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (3 * (4 * N2 + 1) / ε)),
    eventually_logpow_le (4 * Q) ((B : ℝ) + Da + ba * 2 + 1) 1 one_pos,
    hw.eventually_ge_atTop w₀, eventually_gt_atTop (0 : ℝ)]
    with X hAX hWX hLX hsepX hwX hX0
  intro b r hadm q' hq' b' hb' L₀ hL0X
  -- names
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log X := ⟨_, rfl⟩
  obtain ⟨W, hWdef⟩ : ∃ W : ℕ, W = primorial (w X) := ⟨_, rfl⟩
  obtain ⟨Xp, hXp⟩ : ∃ Xp : ℝ, Xp = D.R15.Xp (w X) X := ⟨_, rfl⟩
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
    have := hL0X
    rw [← hL, rpow_four L ba hLpos, ← hΛ] at this
    exact this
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
  rw [hXp, hq, hWdef] at hgoal
  exact hgoal


end H4P.HL.E.PSharp
