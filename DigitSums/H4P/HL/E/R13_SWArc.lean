import DigitSums.H4P.HL.E.R13_SWArc2

/-!
# R13.6b (seat r13): `SWtoArcApprox` — Siegel–Walfisz gives the arc approximation

Paper: `H4-final-v7.3.tex`, l.288. We prove the open child `R13Major.SWtoArcApprox`
(`R13_MajorSingular.lean`) from the fixed-`X` estimate `arc_core` (`R13_SWArc2.lean`) and the
accepted Input `SiegelWalfisz` (through `psi0_SW`, `R13_SWArc1.lean`), with `z = √X`,
`N = b_arc + D_arc + |B'| + 10`.
-/

open Finset Filter

namespace H4P.HL.E.R13.SWArc

open H4P.SpecHL H4P.HL H4P.HL.E.R13

theorem sum_Ioc_int_eq {M : Type*} [AddCommMonoid M] (a b : ℕ) (g : ℤ → M) :
    ∑ n ∈ Finset.Ioc (a : ℤ) (b : ℤ), g n = ∑ n ∈ Finset.Ioc a b, g (n : ℤ) := by
  have h : Finset.Ioc (a : ℤ) (b : ℤ) = (Finset.Ioc a b).map Nat.castEmbedding := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_map, Nat.castEmbedding_apply]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨n.toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  rw [h, sum_map]
  rfl

/-- `f̂ = ∑_{N₁<n≤N₂} (ρ Λ'(Wn+c) - 1) e(-nα)`. -/
theorem fhat_eq_sum (d k w b r : ℕ) (X : ℝ) (hX : 0 ≤ X) (α : ℝ) :
    fhat (D.R13.Sf d w X) (fun n => ((D.R15.fZ d k w b r X n : ℝ) : ℂ)) α =
      ∑ n ∈ Ioc (Tile.N1 w X) (Tile.N2 d w X),
        ((((Nat.totient (primorial w) : ℝ) / primorial w *
          HL2a.vMp (primorial w * n + (b + shift r k)) - 1 : ℝ)) : ℂ) * e (-((n : ℝ) * α)) := by
  rw [Tile.fhat_eq d k w b r X hX α]
  have hE : Minor.Ehat (Minor.aX w X) (Minor.bX d w X) α =
      ∑ n ∈ Finset.Ioc (Tile.N1 w X) (Tile.N2 d w X), e (-((n : ℝ) * α)) := by
    unfold Minor.Ehat Minor.aX Minor.bX
    rw [Tile.sum_Icc_int_eq, ← Tile.N1, ← Tile.N2, Finset.Icc_add_one_left_eq_Ioc]
    rfl
  rw [hE, Tile.Gs, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  push_cast
  ring

theorem fhat_Iv_eq (d w : ℕ) (X θ : ℝ) :
    fhat (R13Major.Iv d w X) (fun _ => ((1 : ℝ) : ℂ)) θ =
      ∑ n ∈ Ioc (Tile.N1 w X) (Tile.N2 d w X), e (-((n : ℝ) * θ)) := by
  unfold fhat R13Major.Iv Tile.N1 Tile.N2
  rw [sum_Ioc_int_eq]
  refine sum_congr rfl fun n _ => ?_
  push_cast
  ring

/-- The prime powers: `√Y log₂Y log Y ≤ 2^{d+3}(d+3)² √X L²` for `1 ≤ Y ≤ 2^{d+2}X`. -/
theorem ppb_le (d : ℕ) (X : ℝ) (Y : ℕ) (hX1 : 1 ≤ X) (hL1 : 1 ≤ Real.log X) (hY1 : 1 ≤ Y)
    (hYr : (Y : ℝ) ≤ 2 ^ (d + 2) * X) :
    ((Nat.sqrt Y * Nat.log 2 Y : ℕ) : ℝ) * Real.log Y ≤
      2 ^ (d + 3) * ((d : ℝ) + 3) ^ 2 * Real.sqrt X * Real.log X ^ 2 := by
  set L := Real.log X with hLdef
  set Q : ℝ := (d : ℝ) + 3 with hQdef
  have hX0 : 0 < X := by linarith
  have hYR1 : (1 : ℝ) ≤ Y := by exact_mod_cast hY1
  have hlogY0 : 0 ≤ Real.log Y := Real.log_nonneg hYR1
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hlog2' : 1 / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at this ⊢; linarith
  have hlogY : Real.log Y ≤ Q * L := by
    have h1 : Real.log Y ≤ Real.log (2 ^ (d + 2) * X) := Real.log_le_log (by linarith) hYr
    rw [Real.log_mul (by positivity) hX0.ne', Real.log_pow] at h1
    have h2 : ((d + 2 : ℕ) : ℝ) * Real.log 2 ≤ ((d + 2 : ℕ) : ℝ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg _) hlog2
    have h3 : ((d : ℝ) + 2) * 1 ≤ ((d : ℝ) + 2) * L :=
      mul_le_mul_of_nonneg_left hL1 (by positivity)
    push_cast at h2 h1
    rw [← hLdef] at h1
    rw [hQdef]
    linarith
  have hK : (Nat.log 2 Y : ℝ) ≤ 2 * (Q * L) := by
    have hp := Nat.pow_log_le_self 2 (show Y ≠ 0 by omega)
    have hp' : (2 : ℝ) ^ (Nat.log 2 Y) ≤ Y := by exact_mod_cast hp
    have h1 := Real.log_le_log (by positivity) hp'
    rw [Real.log_pow] at h1
    have h2 : (Nat.log 2 Y : ℝ) * (1 / 2) ≤ (Nat.log 2 Y : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2' (Nat.cast_nonneg _)
    linarith
  have hsqrt : (Nat.sqrt Y : ℝ) ≤ 2 ^ (d + 2) * Real.sqrt X := by
    calc (Nat.sqrt Y : ℝ) ≤ Real.sqrt (Y : ℝ) := Real.nat_sqrt_le_real_sqrt
      _ ≤ Real.sqrt (2 ^ (d + 2) * X) := Real.sqrt_le_sqrt hYr
      _ = Real.sqrt (2 ^ (d + 2)) * Real.sqrt X := Real.sqrt_mul (by positivity) X
      _ ≤ 2 ^ (d + 2) * Real.sqrt X := by
          gcongr
          exact Tile.sqrt_le_self' _ (one_le_pow₀ (by norm_num))
  push_cast
  have hQL : 0 ≤ Q * L := by positivity
  calc (Nat.sqrt Y : ℝ) * (Nat.log 2 Y : ℝ) * Real.log Y
      ≤ (2 ^ (d + 2) * Real.sqrt X) * (2 * (Q * L)) * (Q * L) := by
        apply mul_le_mul (mul_le_mul hsqrt hK (Nat.cast_nonneg _) (by positivity)) hlogY
          hlogY0 (by positivity)
    _ = 2 ^ (d + 3) * Q ^ 2 * Real.sqrt X * L ^ 2 := by ring

/-- The final bookkeeping of the error term (pure real arithmetic). -/
theorem final_err (A X L W Xp q δ ε N21 Pa Pd Pb Pb' L9 sX K₁ K₂ LN : ℝ)
    (hA : 1 ≤ A) (hX : 0 < X) (hL1 : 1 ≤ L) (hW : 0 < W) (hWL : W ≤ L) (hXp : Xp = X / W)
    (hq0 : 0 ≤ q) (hq : q ≤ Pa) (hN0 : 0 ≤ N21) (hN : N21 ≤ A * Xp)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ Pd / Xp) (hε0 : 0 ≤ ε) (hε : ε ≤ K₁ * X / LN + K₂ * sX * L ^ 2)
    (hPa : 0 < Pa) (hPd : 1 ≤ Pd) (hPb : 0 < Pb) (hL9 : 0 < L9)
    (hLN : LN = Pa * Pd * Pb * L * L9) (hK₁0 : 0 ≤ K₁) (hK₂0 : 0 ≤ K₂)
    (hK₁ : 32 * A * K₁ ≤ L9) (hK₂ : 32 * A * K₂ * (Pa * Pd * Pb * L ^ 3) ≤ sX)
    (hsX : sX * sX = X) (hsX0 : 0 ≤ sX) (hPb' : 0 < Pb') (hPbb : Pb' ≤ Pb) :
    q * (ε + N21 * (ε * (2 * Real.pi * δ))) ≤ Xp / Pb' := by
  have hXp0 : 0 < Xp := by rw [hXp]; positivity
  have hL0 : 0 < L := by linarith
  have hPd0 : 0 < Pd := by linarith
  have hA0 : 0 < A := by linarith
  have h1 : N21 * (2 * Real.pi * δ) ≤ 8 * A * Pd := by
    have hπ := Real.pi_le_four
    have hδ' : Xp * δ ≤ Pd := by
      rw [le_div_iff₀ hXp0] at hδ
      linarith
    have hπδ : 2 * Real.pi * δ ≤ 2 * 4 * δ := by nlinarith [Real.pi_pos]
    calc N21 * (2 * Real.pi * δ) ≤ (A * Xp) * (2 * 4 * δ) :=
          mul_le_mul hN hπδ (by positivity) (by positivity)
      _ = 8 * A * (Xp * δ) := by ring
      _ ≤ 8 * A * Pd := mul_le_mul_of_nonneg_left hδ' (by positivity)
  have h2 : q * (ε + N21 * (ε * (2 * Real.pi * δ))) ≤ Pa * ε * (16 * A * Pd) := by
    have e : q * (ε + N21 * (ε * (2 * Real.pi * δ))) =
        q * ε * (1 + N21 * (2 * Real.pi * δ)) := by ring
    rw [e]
    have h3 : 1 + N21 * (2 * Real.pi * δ) ≤ 16 * A * Pd := by nlinarith
    have hpos : 0 ≤ 1 + N21 * (2 * Real.pi * δ) := by
      have : 0 ≤ N21 * (2 * Real.pi * δ) := by
        have := Real.pi_pos
        positivity
      linarith
    calc q * ε * (1 + N21 * (2 * Real.pi * δ)) ≤ Pa * ε * (1 + N21 * (2 * Real.pi * δ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hε0) hpos
      _ ≤ Pa * ε * (16 * A * Pd) := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hT1 : 16 * A * Pa * Pd * (K₁ * X / LN) ≤ X / (2 * (Pb * L)) := by
    rw [hLN]
    have e : 16 * A * Pa * Pd * (K₁ * X / (Pa * Pd * Pb * L * L9)) =
        (16 * A * K₁) * X / (Pb * L * L9) := by
      field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hK₁ (le_of_lt (by positivity : 0 < X * (Pb * L)))
    nlinarith [this]
  have hT2 : 16 * A * Pa * Pd * (K₂ * sX * L ^ 2) ≤ X / (2 * (Pb * L)) := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hK₂ hsX0
    nlinarith [this]
  have h4 : Pa * ε * (16 * A * Pd) ≤ X / (Pb * L) := by
    have e : Pa * ε * (16 * A * Pd) = 16 * A * Pa * Pd * ε := by ring
    rw [e]
    calc 16 * A * Pa * Pd * ε ≤ 16 * A * Pa * Pd * (K₁ * X / LN + K₂ * sX * L ^ 2) :=
          mul_le_mul_of_nonneg_left hε (by positivity)
      _ = 16 * A * Pa * Pd * (K₁ * X / LN) + 16 * A * Pa * Pd * (K₂ * sX * L ^ 2) := by ring
      _ ≤ X / (2 * (Pb * L)) + X / (2 * (Pb * L)) := add_le_add hT1 hT2
      _ = X / (Pb * L) := by field_simp; ring
  have h5 : X / (Pb * L) ≤ Xp / Pb' := by
    rw [hXp, div_div]
    apply div_le_div_of_nonneg_left hX.le (by positivity)
    exact mul_le_mul hWL hPbb hPb'.le hL0.le |>.trans_eq (mul_comm _ _)
  linarith

set_option maxHeartbeats 1600000 in
/-- **R13.6b: `SWtoArcApprox`**, from the accepted Input `SiegelWalfisz` (l.288). -/
theorem sWtoArcApprox : R13Major.SWtoArcApprox := by
  intro hSW d k hk1 hkd w hw hWlog ba Da B' hba hDa
  set B : ℝ := |B'| with hBdef
  have hB0 : 0 ≤ B := abs_nonneg _
  set N : ℝ := ba + Da + B + 10 with hNdef
  have hN0 : 0 < N := by rw [hNdef]; linarith
  obtain ⟨C, hC0, hC⟩ := psi0_SW hSW N hN0
  set A : ℝ := 2 ^ (d + 1) with hAdef
  have hA1 : 1 ≤ A := one_le_pow₀ (by norm_num)
  set K₁ : ℝ := C * (2 : ℝ) ^ N * 2 ^ (d + 3) with hK1
  set K₂ : ℝ := 9 + 2 ^ (d + 3) * ((d : ℝ) + 3) ^ 2 with hK2
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := by positivity
  set M9 : ℝ := 32 * A * K₁ + (2 : ℝ) ^ N + 1 with hM9
  filter_upwards [hWlog, Real.tendsto_log_atTop.eventually_ge_atTop M9,
    eventually_ge_atTop (16 : ℝ),
    R13Major.eventually_logpow_le (32 * A * K₂) (ba + Da + B + 3) (1 / 2) (by norm_num),
    R13Major.eventually_logpow_le 3 1 (1 / 2) (by norm_num),
    R13Major.eventually_logpow_le 1 ba (1 / 2) (by norm_num),
    R13Major.eventually_logpow_le 1 (k : ℝ) 1 one_pos] with X hWX hLM hX16 hP2 hL3 hLba hLk
  intro b r hbr p hp α hα
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  rw [Real.rpow_one, ← Real.sqrt_eq_rpow] at hL3
  rw [one_mul, ← Real.sqrt_eq_rpow] at hLba
  rw [← Real.sqrt_eq_rpow] at hP2
  rw [one_mul, Real.rpow_natCast, Real.rpow_one] at hLk
  set L := Real.log X with hLdef
  set z := Real.sqrt X with hz
  have hM91 : 1 ≤ M9 := by
    have : 0 ≤ 32 * A * K₁ := by positivity
    have : 0 ≤ (2 : ℝ) ^ N := by positivity
    rw [hM9]; linarith
  have hL1 : 1 ≤ L := le_trans hM91 hLM
  have hL0 : 0 < L := by linarith
  have hzz : z * z = X := Real.mul_self_sqrt hX0.le
  have hz0 : 0 ≤ z := Real.sqrt_nonneg X
  have hz4 : 4 ≤ z := by
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hz, ← h16]
    exact Real.sqrt_le_sqrt hX16
  have hz2 : 2 ≤ z := by linarith
  have hlz : Real.log z = L / 2 := by rw [hz, Real.log_sqrt hX0.le]
  -- the parameters
  set W := primorial (w X) with hWdef
  have hW0 : 0 < W := HL2a.primorial_pos _
  have hWR : (0 : ℝ) < W := by exact_mod_cast hW0
  have hbr' := hbr
  unfold C3.R5BU.admPairsBU at hbr'
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hbr'
  obtain ⟨⟨⟨_, hrW⟩, hbW⟩, hadm⟩ := hbr'
  unfold HL2a.admSet at hadm
  rw [Finset.mem_filter] at hadm
  have hcW : Nat.Coprime (b + shift r k) W := hadm.2 k (Finset.mem_range.2 (by omega))
  obtain ⟨q₀, a⟩ := p
  rw [R13Major.mem_arcs] at hp
  obtain ⟨⟨hq1, hqR⟩, _, haq, hcop⟩ := hp
  dsimp only at hq1 hqR haq hcop
  have hctr : R13Major.ctr (q₀, a) = (a : ℝ) / q₀ := rfl
  rw [hctr] at hα ⊢
  have hq0 : 0 < q₀ := hq1
  have hqPa : (q₀ : ℝ) ≤ L ^ ba := by
    have h := Nat.floor_le (Real.rpow_nonneg hL0.le ba)
    exact le_trans (by exact_mod_cast hqR) h
  set Xp := D.R15.Xp (w X) X with hXpdef
  have hXp : Xp = X / W := rfl
  have hXp0 : 0 < Xp := by rw [hXp]; positivity
  have hWXp : (W : ℝ) * Xp = X := by rw [hXp]; field_simp
  set N1 := Tile.N1 (w X) X with hN1
  set N2 := Tile.N2 d (w X) X with hN2
  have hN1gt : Xp - 1 < N1 := by
    have := Nat.lt_floor_add_one Xp
    rw [hN1]; unfold Tile.N1; linarith
  have hN2le : (N2 : ℝ) ≤ A * Xp := Nat.floor_le (by positivity)
  have hN12 : N1 ≤ N2 := Nat.floor_le_floor (le_mul_of_one_le_left hXp0.le hA1)
  have hzN : z ≤ ((W * N1 + (b + shift r k) : ℕ) : ℝ) := by
    push_cast
    have hWN1 : (W : ℝ) * (Xp - 1) ≤ W * N1 := mul_le_mul_of_nonneg_left hN1gt.le hWR.le
    have h4z : 4 * z ≤ z * z := mul_le_mul_of_nonneg_right hz4 hz0
    have : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ (shift r k : ℕ) := Nat.cast_nonneg _
    linarith
  have hqN : q₀ ≤ W * N1 + (b + shift r k) := by
    have : (q₀ : ℝ) ≤ ((W * N1 + (b + shift r k) : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have hTm1 : 1 ≤ W * N2 + (b + shift r k) := by
    have h1 : (4 : ℝ) ≤ ((W * N1 + (b + shift r k) : ℕ) : ℝ) := le_trans hz4 hzN
    have h2 : 4 ≤ W * N1 + (b + shift r k) := by exact_mod_cast h1
    have := Nat.mul_le_mul_left W hN12
    omega
  have hTmax : ((W * N2 + (b + shift r k) : ℕ) : ℝ) ≤ 2 ^ (d + 2) * X := by
    push_cast
    have h1 : (W : ℝ) * N2 ≤ W * (A * Xp) := mul_le_mul_of_nonneg_left hN2le hWR.le
    have h2 : (W : ℝ) * (A * Xp) = A * X := by rw [← hWXp]; ring
    have h3 := shift_bound d k b r W X hX1 hbW hrW hWX hLk
    have h4 : (2 : ℝ) ^ (d + 2) = 2 * A := by rw [hAdef]; ring
    rw [h4]
    have : A * X = 2 ^ (d + 1) * X := rfl
    linarith
  -- the Siegel–Walfisz range
  have hL9 : L ≤ L ^ (9 : ℝ) := by
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ (9 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hrest : L ^ (9 : ℝ) ≤ L ^ (Da + B + 9) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hsplitN : L ^ N = L ^ ba * L * L ^ (Da + B + 9) := by
    rw [hNdef, show ba + Da + B + 10 = ba + 1 + (Da + B + 9) by ring, Real.rpow_add hL0,
      Real.rpow_add hL0, Real.rpow_one]
  have hlzN' : Real.log z ^ N = L ^ N / 2 ^ N := by
    rw [hlz, Real.div_rpow hL0.le (by norm_num)]
  have hlzpos : 0 < Real.log z := by rw [hlz]; linarith
  have hlzN : 0 < Real.log z ^ N := Real.rpow_pos_of_pos hlzpos N
  have h2NM : (2 : ℝ) ^ N ≤ M9 := by
    have : 0 ≤ 32 * A * K₁ := by positivity
    rw [hM9]; linarith
  have hWq_le : ((W * q₀ : ℕ) : ℝ) ≤ Real.log z ^ N := by
    rw [hlzN', le_div_iff₀ (by positivity), hsplitN]
    push_cast
    have h2N : (2 : ℝ) ^ N ≤ L ^ (Da + B + 9) := by linarith
    have hWq : (W : ℝ) * q₀ ≤ L * L ^ ba := mul_le_mul hWX hqPa (Nat.cast_nonneg _) hL0.le
    calc (W : ℝ) * q₀ * 2 ^ N ≤ (L * L ^ ba) * L ^ (Da + B + 9) :=
          mul_le_mul hWq h2N (by positivity) (by positivity)
      _ = L ^ ba * L * L ^ (Da + B + 9) := by ring
  set Ebd := C * ((W * N2 + (b + shift r k) : ℕ) : ℝ) / Real.log z ^ N +
    2 * z * (Real.log (2 * z) + 1) with hEbd_def
  have hl2z : 0 ≤ Real.log (2 * z) := Real.log_nonneg (by linarith)
  have hEbd : 0 ≤ Ebd := by
    have : 0 ≤ C * ((W * N2 + (b + shift r k) : ℕ) : ℝ) / Real.log z ^ N := by positivity
    have : 0 ≤ 2 * z * (Real.log (2 * z) + 1) := by positivity
    linarith
  have hpsi : ∀ v < W * q₀, Nat.Coprime v (W * q₀) → ∀ T : ℕ, z ≤ T →
      T ≤ W * N2 + (b + shift r k) →
      |psi0 (W * q₀) v T - T / (Nat.totient (W * q₀) : ℝ)| ≤ Ebd := by
    intro v hv hcv T hzT hT
    have h := hC z hz2 (W * q₀) v (Nat.one_le_iff_ne_zero.2 (Nat.mul_pos hW0 hq0).ne') hWq_le hv
      hcv T hzT
    refine h.trans (add_le_add_left ?_ _)
    apply div_le_div_of_nonneg_right _ hlzN.le
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hT) hC0
  have hcore := arc_core W q₀ (b + shift r k) a N1 N2 hW0 hq0 haq hcop hcW hN12 hqN z Ebd hEbd
    hzN hpsi α
  rw [fhat_eq_sum d k (w X) b r X hX0.le α, fhat_Iv_eq]
  refine hcore.trans (add_le_add_right ?_ _)
  -- the error term
  set PPb := ((Nat.sqrt (W * N2 + (b + shift r k)) * Nat.log 2 (W * N2 + (b + shift r k)) : ℕ) :
    ℝ) * Real.log (W * N2 + (b + shift r k) : ℕ) with hPPb
  have hPPb_le : PPb ≤ 2 ^ (d + 3) * ((d : ℝ) + 3) ^ 2 * z * L ^ 2 :=
    ppb_le d X (W * N2 + (b + shift r k)) hX1 hL1 hTm1 hTmax
  have hE1 : C * ((W * N2 + (b + shift r k) : ℕ) : ℝ) / Real.log z ^ N ≤
      C * 2 ^ N * 2 ^ (d + 2) * X / L ^ N := by
    rw [hlzN', div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc C * ((W * N2 + (b + shift r k) : ℕ) : ℝ) * 2 ^ N ≤ C * (2 ^ (d + 2) * X) * 2 ^ N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTmax hC0) (by positivity)
      _ = C * 2 ^ N * 2 ^ (d + 2) * X := by ring
  have hE2 : 2 * z * (Real.log (2 * z) + 1) ≤ 4 * z * L := by
    have h2z : 2 * z ≤ X := by
      calc 2 * z ≤ z * z := mul_le_mul_of_nonneg_right hz2 hz0
        _ = X := hzz
    have hl : Real.log (2 * z) ≤ L := Real.log_le_log (by linarith) h2z
    calc 2 * z * (Real.log (2 * z) + 1) ≤ 2 * z * (L + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ 2 * z * (2 * L) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 4 * z * L := by ring
  have hε : 2 * Ebd + PPb + 1 ≤ K₁ * X / L ^ N + K₂ * z * L ^ 2 := by
    have hK1X : 2 * (C * 2 ^ N * 2 ^ (d + 2) * X / L ^ N) = K₁ * X / L ^ N := by
      rw [hK1]; ring
    have hLL : L ≤ L ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hL0.le hL1
    have h8 : 8 * z * L ≤ 8 * z * L ^ 2 := mul_le_mul_of_nonneg_left hLL (by positivity)
    have h1 : 1 ≤ z * L ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hL1)
    have hK2e : K₂ * z * L ^ 2 = 9 * (z * L ^ 2) + 2 ^ (d + 3) * ((d : ℝ) + 3) ^ 2 * z * L ^ 2 := by
      rw [hK2]; ring
    rw [hK2e]
    linarith
  have hε0 : 0 ≤ 2 * Ebd + PPb + 1 := by
    have : 0 ≤ PPb := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
    linarith
  have hN0' : (0 : ℝ) ≤ (N2 : ℝ) - N1 := sub_nonneg.2 (by exact_mod_cast hN12)
  have hN' : (N2 : ℝ) - N1 ≤ A * Xp := by
    have : (0 : ℝ) ≤ N1 := Nat.cast_nonneg _
    linarith
  have hLN : L ^ N = L ^ ba * L ^ Da * L ^ B * L * L ^ (9 : ℝ) := by
    rw [hNdef, show ba + Da + B + 10 = ba + Da + B + 1 + 9 by ring]
    simp only [Real.rpow_add hL0, Real.rpow_one]
  have h3 : L ^ (3 : ℝ) = L ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hK₂' : 32 * A * K₂ * (L ^ ba * L ^ Da * L ^ B * L ^ 3) ≤ z := by
    have e : L ^ (ba + Da + B + 3) = L ^ ba * L ^ Da * L ^ B * L ^ 3 := by
      simp only [Real.rpow_add hL0]
      rw [h3]
    rw [← e]
    exact hP2
  have hK₁' : 32 * A * K₁ ≤ L ^ (9 : ℝ) := by
    have : 0 ≤ (2 : ℝ) ^ N := by positivity
    rw [hM9] at hLM
    linarith
  exact final_err A X L W Xp q₀ (distZ (α - a / q₀)) (2 * Ebd + PPb + 1) ((N2 : ℝ) - N1)
    (L ^ ba) (L ^ Da) (L ^ B) (L ^ B') (L ^ (9 : ℝ)) z K₁ K₂ (L ^ N) hA1 hX0 hL1 hWR hWX hXp
    (Nat.cast_nonneg _) hqPa hN0' hN' (abs_nonneg _) hα hε0 hε (Real.rpow_pos_of_pos hL0 _)
    (Real.one_le_rpow hL1 hDa.le) (Real.rpow_pos_of_pos hL0 _) (Real.rpow_pos_of_pos hL0 _) hLN
    hK₁0 hK₂0 hK₁' hK₂' hzz hz0 (Real.rpow_pos_of_pos hL0 _)
    (Real.rpow_le_rpow_of_exponent_le hL1 (le_abs_self B'))

end H4P.HL.E.R13.SWArc
