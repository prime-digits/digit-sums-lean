import Mathlib
import DigitSums.H4.IntPQUniformBlockK

/-!
# G2 pairs: `BUniformPQU` (proved), with `BLYPQU`, `BScalesPQU`

Ports of `claimPQ_block_deletion_LY` (`θ = min θ1 θ2` from `lGrowthPQU_holds`),
`claimPQ_block_deletion_scales` (no saving) and `claimPQ_block_deletion_uniform`
(`ℓ0 = 1/100`, saving `θ/4`), every exponent before `P`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPQU

open H4.Int H4.IntPQ H4.IntPU
open H4.IntP hiding claimP_eq4_Ico_sum claimP_eq4_R3 claimP_eq4_Xi claimP_eq4_e1 claimP_eq4_e2 claimP_eq4_e3 claimP_eq4_e4 claimP_eq4_hasse_eval claimP_eq4_kbox_card claimP_eq4_mono claimP_eq4_pc claimP_eq4_sum_pi5
open H4.IntQ (muQ BexQ)

noncomputable section

/-- `claimPQ_block_deletion_LY`, uniform form: `θ` before `P`. -/
def BLYPQU (b d : ℕ) (u : ℝ) : Prop :=
  PRegimeQU d (fun pr => ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 → ∃ θ : ℝ, 0 < θ ∧ FBQU b d u pr (fun P cts =>
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ((b : ℝ) ^ ν) ^ θ ≤ ((cts ν K).L ℓ : ℝ) ∧
        ((b : ℝ) ^ ν) ^ θ ≤ ((cts ν K).Y : ℝ) ∧ ((cts ν K).L ℓ : ℝ) ≤ (cts ν K).Y ∧
        1 ≤ (cts ν K).lexp ℓ))

theorem bLYPQU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (u : ℝ) (hu : 0 < u) :
    BLYPQU b d u := by
  refine pregimeQU_mono (lGrowthPQU_holds b hb d hd u hu) ?_
  intro pr h ℓ hℓ hℓ1
  obtain ⟨θ1, hθ1, h1⟩ := h ℓ hℓ
  obtain ⟨θ2, hθ2, h2⟩ := h 1 one_pos
  refine ⟨min θ1 θ2, lt_min hθ1 hθ2, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨ν2, H1⟩ := h1 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨ν3, H2⟩ := h2 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨max (max ν2 ν3) 1, fun ν hν K hK => ?_⟩
  have hν2 : ν2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hν3 : ν3 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hν1 : 1 ≤ ν := le_trans (le_max_right _ _) hν
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 < X := one_lt_pow₀ hb1 (by omega)
  have hL1 : ((b : ℝ) ^ ν) ^ θ1
      ≤ ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) := H1 ν hν2 K hK
  have hL2 : ((b : ℝ) ^ ν) ^ θ2
      ≤ ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).L 1 : ℝ) := H2 ν hν3 K hK
  beta_reduce at hL1 hL2 ⊢
  set ct : Ctx := ⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ with hct
  have hXθ1 : 1 < X ^ θ2 := Real.one_lt_rpow hX1 hθ2
  have hY1 : 1 ≤ ct.Y := by
    by_contra hY
    have hY0 : ct.Y = 0 := by omega
    have : (ct.L 1 : ℝ) = 1 := by simp [Ctx.L, Ctx.lexp, hY0]
    rw [this] at hL2; linarith
  have hYr : (1 : ℝ) ≤ ct.Y := by exact_mod_cast hY1
  have hlog : 0 ≤ Real.logb b ct.Y := Real.logb_nonneg hb1 hYr
  have hLle : ∀ ℓ' : ℝ, 0 ≤ ℓ' → ℓ' ≤ 1 → (ct.L ℓ' : ℝ) ≤ ct.Y := by
    intro ℓ' h0 h1
    unfold Ctx.L Ctx.lexp
    push_cast
    rw [← Real.rpow_natCast]
    calc (b : ℝ) ^ ((⌊ℓ' * Real.logb (ct.b : ℝ) ct.Y⌋₊ : ℕ) : ℝ)
        ≤ (b : ℝ) ^ (Real.logb b ct.Y) := by
          refine Real.rpow_le_rpow_of_exponent_le hb1.le ?_
          refine (Nat.floor_le (by positivity)).trans ?_
          show ℓ' * Real.logb b ct.Y ≤ Real.logb b ct.Y
          nlinarith
      _ = ct.Y := Real.rpow_logb (by linarith) hb1.ne' (by linarith)
  have hθX : ∀ θ, min θ1 θ2 ≤ θ → X ^ min θ1 θ2 ≤ X ^ θ := fun θ h =>
    Real.rpow_le_rpow_of_exponent_le hX1.le h
  refine ⟨(hθX θ1 (min_le_left _ _)).trans hL1, (hθX θ2 (min_le_right _ _)).trans
    (hL2.trans (hLle 1 zero_le_one le_rfl)), hLle ℓ hℓ.le hℓ1, ?_⟩
  by_contra h0
  have h00 : ct.lexp ℓ = 0 := by omega
  have : (ct.L ℓ : ℝ) = 1 := by simp [Ctx.L, h00]
  rw [this] at hL1
  have := Real.one_lt_rpow hX1 hθ1
  linarith

/-- `claimPQ_block_deletion_scales`, uniform form (no saving). -/
def BScalesPQU (b d : ℕ) (u : ℝ) : Prop :=
  PRegimeQU d (fun pr => FBQU b d u pr (fun P cts => ∀ ℓ : ℝ, 0 < ℓ → ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ K, Kok b u ν K →
      ((⌈(0.01 : ℝ) * Real.logb (cts ν K).b (cts ν K).Y⌉₊ : ℕ) : ℝ) < 0.01 * ν + 1 ∧
      ((cts ν K).lexp ℓ : ℝ) ≤ ℓ * ν ∧ (0.03 : ℝ) * ν - 1 < (IntQ.C2.B (cts ν K)) ∧
        (IntQ.C2.B (cts ν K)) ≤ (cts ν K).A))

theorem bScalesPQU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (u : ℝ) (hu : 0 < u) :
    BScalesPQU b d u := by
  intro m E hE a0 c0 l' ha hc0
  refine ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 hη1 hη1' => ⟨1, one_pos, fun χ hχ hχ' => ?_⟩⟩⟩
  intro P hPd hlead CP hCP ν1 bands hbands ℓ hℓ
  refine ⟨1, fun ν hν K hK => ?_⟩
  beta_reduce
  dsimp only [pwithCP]
  set ct : Ctx := ⟨b, P, (⟨m, E, a0, k, CP, η1, χ⟩ : PPrm).at b ν K, ν, bands ν K⟩ with hct
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hηH : ct.η ct.H ≤ 1 := by
    show χ ^ (2 * ct.H) * η1 ≤ 1
    have : χ ^ (2 * ct.H) ≤ 1 := pow_le_one₀ hχ.le hχ'.le
    nlinarith
  have hYX : (ct.Y : ℝ) ≤ X := by
    show ((⌊X ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ X
    have h0 : 0 ≤ ct.η ct.H := by show 0 ≤ χ ^ (2 * ct.H) * η1; positivity
    calc ((⌊X ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ X ^ ct.η ct.H := Nat.floor_le (by positivity)
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 hηH
      _ = X := Real.rpow_one X
  have hlog : Real.logb b ct.Y ≤ ν := by
    rcases Nat.eq_zero_or_pos ct.Y with h0 | h0
    · rw [h0]; simp
    · have hYp : (0 : ℝ) < ct.Y := by exact_mod_cast h0
      calc Real.logb b ct.Y ≤ Real.logb b X := Real.logb_le_logb_of_le hb1 hYp hYX
        _ = ν := by rw [hX, Real.logb_pow, Real.logb_self_eq_one hb1, mul_one]
  have hlog0 : 0 ≤ Real.logb b ct.Y := by
    rcases Nat.eq_zero_or_pos ct.Y with h0 | h0
    · rw [h0]; simp
    · exact Real.logb_nonneg hb1 (by exact_mod_cast h0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 0.01 * Real.logb ct.b ct.Y by
      show (0 : ℝ) ≤ 0.01 * Real.logb b ct.Y; positivity)
    have h2 : (0.01 : ℝ) * Real.logb ct.b ct.Y ≤ 0.01 * ν := by
      show (0.01 : ℝ) * Real.logb b ct.Y ≤ 0.01 * ν; linarith
    linarith
  · show ((⌊ℓ * Real.logb b ct.Y⌋₊ : ℕ) : ℝ) ≤ ℓ * ν
    exact (Nat.floor_le (by positivity)).trans (by nlinarith)
  · have h1 : (0.03 : ℝ) * ν - 1 < ⌊(0.03 : ℝ) * ν⌋₊ := Nat.sub_one_lt_floor _
    have hB5 : ⌊(0.03 : ℝ) * ν⌋₊ ≤ (IntQ.C2.B ct) := le_rfl
    have : ((⌊(0.03 : ℝ) * ν⌋₊ : ℕ) : ℝ) ≤ (IntQ.C2.B ct) := by exact_mod_cast hB5
    linarith
  · show IntQ.BexQ ν ≤ Aex ν
    unfold IntQ.BexQ Aex
    exact Nat.floor_le_floor (by nlinarith)

/-- **PROVED**: `BUniformPQU` (proof of `claimPQ_block_deletion_uniform`, saving `θ/4` before `P`). -/
theorem bUniformPQU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (γ : ℝ) (D : ℕ) (u : ℝ)
    (hu : 0 < u) : BUniformPQU b d γ D u := by
  refine pregimeQU_mono (pregimeQU_and (bLYPQU_holds b hb d hd u hu)
    (pregimeQU_and (bScalesPQU_holds b hb d hd u hu) (bKboundPQU_holds b hb d hd u hu))) ?_
  rintro pr ⟨hLY, hSc, hK⟩
  refine ⟨1 / 100, by norm_num, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨θ, hθ, hLY'⟩ := hLY ℓ hℓ (by linarith)
  obtain ⟨E0, hK'⟩ := hK ℓ hℓ
  set Kmax := 2 ^ Nmax * E0 + D + 2 with hKmax
  refine ⟨θ / 4, by positivity, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := hLY' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νS, HS⟩ := hSc P hPd hlead CP hCP ν1 bands hbands ℓ hℓ
  obtain ⟨νK, HK⟩ := hK' P hPd hlead CP hCP ν1 bands hbands
  refine ⟨2 ^ (Kmax + 1) * 14, by positivity, max (max νL νS) (max νK 200), ?_⟩
  intro ν hν K hK N hN sp hp τ hτ τ' hτ'
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνS : νS ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνK : νK ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν200 : 200 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  obtain ⟨hLX, hYX, -, hl1⟩ := HL ν hνL K hK
  obtain ⟨hc, hlν, hB5, hBA⟩ := HS ν hνS K hK
  have hE0 := HK ν hνK K hK
  have hνr : (200 : ℝ) ≤ ν := by exact_mod_cast hν200
  have hcB : ⌈(0.01 : ℝ) * Real.logb (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y⌉₊ + (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ < (IntQ.C2.B (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx)) := by
    have h1 : ((⌈(0.01 : ℝ) * Real.logb (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y⌉₊ + (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ : ℕ) : ℝ) < (IntQ.C2.B (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx)) := by
      push_cast
      have : ℓ * ν ≤ ν / 100 := by nlinarith
      linarith
    exact_mod_cast h1
  obtain ⟨hlB, hprevB, hBE, -, -⟩ := IntQ.block_deletion_prev_B (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) ℓ hl1 hcB hBA
  have hu := claimPQ_block_deletion_uniform_ct (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) hb sp γ ℓ θ hθ hℓ (by linarith) hLX hYX
    hlB hBA hprevB hBE hp _ (τ - τ')
  refine hu.trans (add_le_add le_rfl ?_)
  have hKle : IntQ.block_deletion_K (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D ≤ Kmax := by
    have := IntQ.block_deletion_K_le (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) N ℓ D
    have h4 : 2 ^ N * ((IntQ.C2.endpts (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx)) ℓ).card ≤ 2 ^ Nmax * E0 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hN) hE0
    omega
  have h2 : (2 : ℝ) ^ (IntQ.block_deletion_K (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D + 1) ≤ 2 ^ (Kmax + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : (0 : ℝ) ≤ ((b : ℝ) ^ ν) ^ (-(θ / 4)) := by positivity
  calc (2 : ℝ) ^ (IntQ.block_deletion_K (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D + 1) * 14 * (((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).ν) ^ (-(θ / 4))
      ≤ 2 ^ (Kmax + 1) * 14 * ((b : ℝ) ^ ν) ^ (-(θ / 4)) := by
        apply mul_le_mul_of_nonneg_right _ h3
        linarith

/-- **G2 pairs `d = 2`**: the uniform pair estimate from `Eq9PQU`, `BDeletePQU` and
`BDensityPQU`. -/
theorem pairEst_quad_uniform_of_open3 (b : ℕ) (hb : 2 ≤ b)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (u : ℝ) (hu : 0 < u) (D : ℕ)
    (h9U : Eq9PQU b 2 u) (hA : BDeletePQU b 2 γ D u) (hDn : BDensityPQU b 2 D u) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff →
      PairEstC b P γ u D c :=
  pairEst_quad_uniform_of_open5 b hb γ hγ u hu D h9U hA
    (bUniformPQU_holds b hb 2 rfl γ D u hu) hDn

end

end H4.IntPQU

#print axioms H4.IntPQU.bLYPQU_holds
#print axioms H4.IntPQU.bScalesPQU_holds
#print axioms H4.IntPQU.bUniformPQU_holds
#print axioms H4.IntPQU.pairEst_quad_uniform_of_open3
