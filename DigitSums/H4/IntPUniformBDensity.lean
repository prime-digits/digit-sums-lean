import Mathlib
import DigitSums.H4.IntPUniformBDelete

/-!
# G2 pairs: `BDensityPU` (proved)

Ports of the density chain of the pair block deletion: `claimP_block_deletion_restricted_struct`,
`_basic`, `_err`, `_card` (`ℓ0 = 1/100`), `_lower`, `_sizes`, `_inputs` (`ℓ0` a min with `1/100`,
`1`), `_count` (`C = 2017`), `claimP_block_deletion_step_drawn`, `_step_density`
(`ℓ0 = min ℓ1 (1/100)`) and `claimP_block_deletion_density` (`C = (max C0 1)^Kmax`,
`Kmax = 2^Nmax E0 + D + 2`). No saving: only `ℓ0` (and the regime choices from `bLYPU_holds`,
`bScalesPU_holds`, `bBmemPU_holds`, `bKboundPU_holds`) is fixed before `P`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPU

open H4.Int H4.IntP

noncomputable section

/-- `claimP_block_deletion_restricted_struct`, uniform form. -/
def BStructPU (b d : ℕ) (u : ℝ) : Prop :=
  PRegimeU d (fun pr => FBU b d u pr (fun P cts => ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 / 100 → ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → 1 ≤ (cts ν K).lexp ℓ ∧ (cts ν K).v0 ℓ ≤ (cts ν K).B ∧
        (cts ν K).lexp ℓ ∣ (cts ν K).B - (cts ν K).v0 ℓ ∧ (cts ν K).B + (cts ν K).lexp ℓ ≤ (cts ν K).A))

set_option maxHeartbeats 4000000 in
/-- **PROVED**: port of `claimP_block_deletion_restricted_struct` (no saving; `ℓ0` before `P`). -/
theorem bStructPU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (u : ℝ) (hu : 0 < u) : BStructPU b d u := by
  refine pregimeU_mono (pregimeU_and (bLYPU_holds b hb d hd u hu) (bScalesPU_holds b hb d hd u hu)) ?_
  rintro pr ⟨hLY, hSc⟩
  intro P hPd hlead CP hCP ν1 bands hbands ℓ hℓ hℓs
  obtain ⟨θ, hθ, HL0⟩ := hLY ℓ hℓ (by linarith)
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νS, HS⟩ := hSc P hPd hlead CP hCP ν1 bands hbands ℓ hℓ
  refine ⟨max (max νL νS) 200, fun ν hν K hK => ?_⟩
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνS : νS ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hν200 : 200 ≤ ν := le_trans (le_max_right _ _) hν
  obtain ⟨-, -, -, hl1⟩ := HL ν hνL K hK
  obtain ⟨hc, hlν, hB5, hBA⟩ := HS ν hνS K hK
  have hνr : (200 : ℝ) ≤ ν := by exact_mod_cast hν200
  have hcB : ⌈(0.01 : ℝ) * Real.logb (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y⌉₊ + (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ < (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).B := by
    have h1 : ((⌈(0.01 : ℝ) * Real.logb (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y⌉₊ + (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ : ℕ) : ℝ) < (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).B := by
      push_cast
      have : ℓ * ν ≤ ν / 100 := by nlinarith
      linarith
    exact_mod_cast h1
  obtain ⟨-, -, -, hv0B, hdvd⟩ := claim_block_deletion_prev_B (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) ℓ hl1 hcB hBA
  refine ⟨hl1, hv0B, hdvd, ?_⟩
  -- `B ≤ ν/2`, `A > .9ν - 1`
  have hBh : ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).B : ℝ) ≤ 0.5 * ν := by
    show ((Bex P.natDegree ν : ℕ) : ℝ) ≤ 0.5 * ν
    unfold Bex; split_ifs
    · exact (Nat.floor_le (by positivity)).trans (by nlinarith)
    · exact Nat.floor_le (by positivity)
  have hAl : 0.9 * (ν : ℝ) - 1 < (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).A := by
    show 0.9 * (ν : ℝ) - 1 < ((Aex ν : ℕ) : ℝ)
    unfold Aex; exact Nat.sub_one_lt_floor _
  have : (((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).B + (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ : ℕ) : ℝ) ≤ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).A := by
    push_cast
    have : ℓ * ν ≤ ν / 100 := by nlinarith
    linarith
  exact_mod_cast this

/-- `claimP_block_deletion_restricted_basic`, uniform form. -/
def BBasicPU (b d : ℕ) (u : ℝ) : Prop :=
  PRegimeU d (fun pr => FBU b d u pr (fun P cts => ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 → ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → 3 ≤ (cts ν K).L ℓ ∧ 1 ≤ (cts ν K).Y))

set_option maxHeartbeats 4000000 in
/-- **PROVED**: port of `claimP_block_deletion_restricted_basic` (no saving; `ℓ0` before `P`). -/
theorem bBasicPU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (u : ℝ) (hu : 0 < u) : BBasicPU b d u := by
  refine pregimeU_mono (bLYPU_holds b hb d hd u hu) ?_
  rintro pr hLY
  intro P hPd hlead CP hCP ν1 bands hbands ℓ hℓ hℓ1
  obtain ⟨θ, hθ, HL0⟩ := hLY ℓ hℓ hℓ1
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ θ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hθ).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  obtain ⟨ν4, H4⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop 3)
  refine ⟨max νL ν4, fun ν hν K hK => ?_⟩
  obtain ⟨hLX, hYX, -, -⟩ := HL ν (le_trans (le_max_left _ _) hν) K hK
  have h3 := H4 ν (le_trans (le_max_right _ _) hν)
  have hL : (3 : ℝ) ≤ ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) := le_trans h3 hLX
  have hY : (1 : ℝ) ≤ ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) := by linarith [le_trans h3 hYX]
  exact ⟨by exact_mod_cast hL, by exact_mod_cast hY⟩

/-- `claimP_block_deletion_restricted_err`, uniform form. -/
def BErrPU (b d : ℕ) (u : ℝ) : Prop :=
  PRegimeU d (fun pr => FBU b d u pr (fun P cts => ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 / 100 → ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ∀ ρ : ℝ, 8 / ((cts ν K).Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        ((cts ν K).L ℓ : ℝ) ^ ρ * (((cts ν K).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν K).J) / ((cts ν K).L ℓ : ℝ)))

set_option maxHeartbeats 4000000 in
/-- **PROVED**: port of `claimP_block_deletion_restricted_err` (no saving; `ℓ0` before `P`). -/
theorem bErrPU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (u : ℝ) (hu : 0 < u) : BErrPU b d u := by
  refine pregimeU_mono (bLYPU_holds b hb d hd u hu) ?_
  rintro pr hLY
  intro P hPd hlead CP hCP ν1 bands hbands ℓ hℓ hℓs
  obtain ⟨θ, hθ, HL0⟩ := hLY ℓ hℓ (by linarith)
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ θ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hθ).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  obtain ⟨ν4, H4⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop ((2 : ℝ) ^ 64))
  refine ⟨max νL ν4, fun ν hν K hK ρ => ?_⟩
  obtain ⟨hLX, hYX, -, -⟩ := HL ν (le_trans (le_max_left _ _) hν) K hK
  have hY : (2 : ℝ) ^ 64 ≤ ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) := le_trans (H4 ν (le_trans (le_max_right _ _) hν)) hYX
  have hY1 : (1 : ℝ) ≤ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y := le_trans (by norm_num) hY
  have hY0 : (0 : ℝ) < (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y := by linarith
  have hL1 : (1 : ℝ) ≤ ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (show 0 < b by omega)
  have hb1' : (1 : ℝ) < ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) := hb1
  have hLYl : ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) ≤ ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) ^ (1 / 100 : ℝ) := by
    have hlog : 0 ≤ Real.logb (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y := Real.logb_nonneg hb1' hY1
    have h1 : ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) ≤ ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) ^ ℓ := by
      unfold Ctx.L Ctx.lexp; push_cast
      rw [← Real.rpow_natCast]
      calc ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ ((⌊ℓ * Real.logb ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y⌋₊ : ℕ) : ℝ)
          ≤ ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ (ℓ * Real.logb (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y) :=
            Real.rpow_le_rpow_of_exponent_le hb1'.le (Nat.floor_le (by positivity))
        _ = ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) ^ ℓ := by
            rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) hb1'.ne' hY0]
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hY1 hℓs)
  exact claim_block_deletion_err_ct (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) ρ ℓ hY hL1 hLYl

/-- `claimP_block_deletion_restricted_card`, uniform form. -/
def BCardPU (b d : ℕ) (D : ℕ) (u : ℝ) : Prop :=
  PRegimeU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → FBU b d u pr (fun P cts =>
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
    ∀ N ≤ Nmax, ∀ sp : claimP_block_deletion_Smp N, claimP_block_deletion_T9 (cts ν K) ℓ sp →
    ∀ i : Fin (claim_block_deletion_K (cts ν K) (N := N) ℓ D), ∀ p : (Fin N → Bool) × ℕ,
      (claim_block_deletion_steps (cts ν K) (N := N) ℓ D).get i = some p → p.2 ≠ (cts ν K).v0 ℓ →
      ((cts ν K).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν K).J ≤ (claimP_block_deletion_T (cts ν K) sp ℓ ρ D i).card))

set_option maxHeartbeats 4000000 in
/-- **PROVED**: port of `claimP_block_deletion_restricted_card` (no saving; `ℓ0` before `P`). -/
theorem bCardPU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (D : ℕ) (u : ℝ) (hu : 0 < u) : BCardPU b d D u := by
  refine pregimeU_mono (bLYPU_holds b hb d hd u hu) ?_
  rintro pr hLY
  refine ⟨1 / 100, by norm_num, fun ℓ hℓ hℓs Nmax ρ hρ hρ' => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨θ, hθ, HL0⟩ := hLY ℓ hℓ (by linarith)
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ θ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hθ).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  obtain ⟨ν4, H4⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop ((2 : ℝ) ^ 160))
  refine ⟨max νL ν4, fun ν hν K hK N hN sp hp i p hcase hv0 => ?_⟩
  obtain ⟨hLX, hYX, -, -⟩ := HL ν (le_trans (le_max_left _ _) hν) K hK
  have h4 := H4 ν (le_trans (le_max_right _ _) hν)
  have hY : (2 : ℝ) ^ 160 ≤ ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) := le_trans h4 hYX
  have hL3 : (3 : ℝ) ≤ ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) := le_trans (le_trans (by norm_num) h4) hLX
  have hY1 : (1 : ℝ) ≤ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y := le_trans (by norm_num) hY
  have hY0 : (0 : ℝ) < (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y := by linarith
  have hb1' : (1 : ℝ) < ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) := hb1
  have hLYl : ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) ≤ ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) ^ (1 / 100 : ℝ) := by
    have hlog : 0 ≤ Real.logb (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y := Real.logb_nonneg hb1' hY1
    have h1 : ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) ≤ ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) ^ ℓ := by
      unfold Ctx.L Ctx.lexp; push_cast
      rw [← Real.rpow_natCast]
      calc ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ ((⌊ℓ * Real.logb ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y⌋₊ : ℕ) : ℝ)
          ≤ ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ (ℓ * Real.logb (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y) :=
            Real.rpow_le_rpow_of_exponent_le hb1'.le (Nat.floor_le (by positivity))
        _ = ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) ^ ℓ := by
            rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) hb1'.ne' hY0]
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hY1 hℓs.le)
  -- `v` is an endpoint
  have hmem : some p ∈ claim_block_deletion_steps (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D := List.mem_iff_get.2 ⟨i, hcase⟩
  have hpdel : p ∈ claim_block_deletion_del (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ := by
    unfold claim_block_deletion_steps at hmem
    rcases List.mem_append.1 hmem with h | h
    · obtain ⟨q, hq, hqp⟩ := List.mem_map.1 h
      rw [Option.some_inj] at hqp; rw [← hqp]; exact Finset.mem_toList.1 hq
    · exact absurd (List.eq_of_mem_replicate h) (by simp)
  have hvE : p.2 ∈ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).endpts ℓ := (Finset.mem_product.1 (Finset.mem_filter.1 hpdel).1).2
  have hLc1 : (1 : ℤ) ≤ ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℤ) ^ 100 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_pow _ _ (show 0 < b by omega))
  refine claimP_block_deletion_card_ct (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D hρ hρ' hY hL3 hLYl i p hcase hv0 ?_
  intro h h1 h2
  have h9 := (hp 1 (h : ℤ) (by norm_num) (by simpa using hLc1) (by simp; omega)
    (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h2) p.2 hvE p.1).1
  rw [Int.cast_natCast] at h9
  rw [← mul_div_assoc]; exact h9

/-- `claimP_block_deletion_restricted_lower`, uniform form. -/
def BLowerPU (b d : ℕ) (D : ℕ) (u : ℝ) : Prop :=
  PRegimeU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → FBU b d u pr (fun P cts =>
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
    ∀ N ≤ Nmax, ∀ sp : claimP_block_deletion_Smp N, claimP_block_deletion_T9 (cts ν K) ℓ sp →
    ∀ i : Fin (claim_block_deletion_K (cts ν K) (N := N) ℓ D), ∀ p : (Fin N → Bool) × ℕ,
      (claim_block_deletion_steps (cts ν K) (N := N) ℓ D).get i = some p → p.2 ≠ (cts ν K).v0 ℓ →
      ((cts ν K).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν K).J ≤ (claimP_block_deletion_T (cts ν K) sp ℓ ρ D i).card ∧
      8 / ((cts ν K).Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        ((cts ν K).L ℓ : ℝ) ^ ρ * (((cts ν K).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν K).J) / ((cts ν K).L ℓ : ℝ)))

set_option maxHeartbeats 4000000 in
/-- **PROVED**: port of `claimP_block_deletion_restricted_lower` (no saving; `ℓ0` before `P`). -/
theorem bLowerPU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (D : ℕ) (u : ℝ) (hu : 0 < u) : BLowerPU b d D u := by
  refine pregimeU_mono (pregimeU_and (bCardPU_holds b hb d hd D u hu) (bErrPU_holds b hb d hd u hu)) ?_
  rintro pr ⟨⟨ℓ0, hℓ0, HS⟩, hE⟩
  refine ⟨min ℓ0 (1 / 100), lt_min hℓ0 (by norm_num), fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨ν0, HS'⟩ := HS ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_left _ _)) Nmax ρ hρ hρ' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨ν2, HE⟩ := hE P hPd hlead CP hCP ν1 bands hbands ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_right _ _)).le
  refine ⟨max ν0 ν2, fun ν hν K hK N hN sp hp i p hcase hv0 => ?_⟩
  exact ⟨HS' ν (le_trans (le_max_left _ _) hν) K hK N hN sp hp i p hcase hv0,
    HE ν (le_trans (le_max_right _ _) hν) K hK ρ⟩

/-- `claimP_block_deletion_restricted_sizes`, uniform form. -/
def BSizesPU (b d : ℕ) (D : ℕ) (u : ℝ) : Prop :=
  PRegimeU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → FBU b d u pr (fun P cts =>
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
    ∀ N ≤ Nmax, ∀ sp : claimP_block_deletion_Smp N, claimP_block_deletion_T9 (cts ν K) ℓ sp →
    ∀ i : Fin (claim_block_deletion_K (cts ν K) (N := N) ℓ D), ∀ p : (Fin N → Bool) × ℕ,
      (claim_block_deletion_steps (cts ν K) (N := N) ℓ D).get i = some p → p.2 ≠ (cts ν K).v0 ℓ →
      3 ≤ (cts ν K).L ℓ ∧ 1 ≤ (cts ν K).Y ∧
      ((cts ν K).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν K).J ≤ (claimP_block_deletion_T (cts ν K) sp ℓ ρ D i).card ∧
      8 / ((cts ν K).Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        ((cts ν K).L ℓ : ℝ) ^ ρ * (((cts ν K).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν K).J) / ((cts ν K).L ℓ : ℝ)))

set_option maxHeartbeats 4000000 in
/-- **PROVED**: port of `claimP_block_deletion_restricted_sizes` (no saving; `ℓ0` before `P`). -/
theorem bSizesPU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (D : ℕ) (u : ℝ) (hu : 0 < u) : BSizesPU b d D u := by
  refine pregimeU_mono (pregimeU_and (bLowerPU_holds b hb d hd D u hu) (bBasicPU_holds b hb d hd u hu)) ?_
  rintro pr ⟨⟨ℓ0, hℓ0, HS⟩, hB⟩
  refine ⟨min ℓ0 1, lt_min hℓ0 one_pos, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨ν0, HS'⟩ := HS ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_left _ _)) Nmax ρ hρ hρ' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨ν2, HB⟩ := hB P hPd hlead CP hCP ν1 bands hbands ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_right _ _)).le
  refine ⟨max ν0 ν2, fun ν hν K hK N hN sp hp i p hcase hv0 => ?_⟩
  obtain ⟨h1, h2⟩ := HS' ν (le_trans (le_max_left _ _) hν) K hK N hN sp hp i p hcase hv0
  obtain ⟨h3, h4⟩ := HB ν (le_trans (le_max_right _ _) hν) K hK
  exact ⟨h3, h4, h1, h2⟩

/-- `claimP_block_deletion_restricted_inputs`, uniform form. -/
def BInputsPU (b d : ℕ) (D : ℕ) (u : ℝ) : Prop :=
  PRegimeU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → FBU b d u pr (fun P cts =>
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
    ∀ N ≤ Nmax, ∀ sp : claimP_block_deletion_Smp N, claimP_block_deletion_T9 (cts ν K) ℓ sp →
    ∀ i : Fin (claim_block_deletion_K (cts ν K) (N := N) ℓ D), ∀ p : (Fin N → Bool) × ℕ,
      (claim_block_deletion_steps (cts ν K) (N := N) ℓ D).get i = some p → p.2 ≠ (cts ν K).v0 ℓ →
      3 ≤ (cts ν K).L ℓ ∧ 1 ≤ (cts ν K).Y ∧
      ((cts ν K).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν K).J ≤ (claimP_block_deletion_T (cts ν K) sp ℓ ρ D i).card ∧
      8 / ((cts ν K).Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        ((cts ν K).L ℓ : ℝ) ^ ρ * (((cts ν K).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν K).J) / ((cts ν K).L ℓ : ℝ) ∧
      ∃ Ex : Finset (ℤ × ℤ), (1 + Ex.card : ℝ) ≤ 7 * ((cts ν K).L ℓ : ℝ) ^ ρ ∧
        ∀ h₁ h₂ : ℤ, |h₁| ≤ (⌊1 / (6 * (((cts ν K).L ℓ : ℝ) ^ (-1 - ρ) / 10))⌋₊ : ℤ) →
          |h₂| ≤ (⌊1 / (3 * (1 / ((cts ν K).L ℓ : ℝ)))⌋₊ : ℤ) → (h₁, h₂) ≠ (0, 0) → (h₁, h₂) ∉ Ex →
          ((cts ν K).Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
            dist1 (h₁ * ((claimP_block_deletion_a (cts ν K) sp p.1 : ℝ) / ((cts ν K).b : ℝ) ^ p.2)
              + h₂ * ((claimP_block_deletion_a (cts ν K) sp (fun _ => false) : ℝ)
                / ((cts ν K).b : ℝ) ^ (cts ν K).B))))

set_option maxHeartbeats 4000000 in
/-- **PROVED**: port of `claimP_block_deletion_restricted_inputs` (no saving; `ℓ0` before `P`). -/
theorem bInputsPU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (D : ℕ) (u : ℝ) (hu : 0 < u) : BInputsPU b d D u := by
  refine pregimeU_mono (pregimeU_and (bSizesPU_holds b hb d hd D u hu) (bStructPU_holds b hb d hd u hu)) ?_
  rintro pr ⟨⟨ℓ0, hℓ0, HS⟩, hT⟩
  refine ⟨min ℓ0 (1 / 100), lt_min hℓ0 (by norm_num), fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨ν0, HS'⟩ := HS ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_left _ _)) Nmax ρ hρ hρ' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨ν2, HT⟩ := hT P hPd hlead CP hCP ν1 bands hbands ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_right _ _)).le
  refine ⟨max ν0 ν2, fun ν hν K hK N hN sp hp i p hcase hv0 => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := HS' ν (le_trans (le_max_left _ _) hν) K hK N hN sp hp i p hcase hv0
  obtain ⟨h5, h6, h7, h8⟩ := HT ν (le_trans (le_max_right _ _) hν) K hK
  exact ⟨h1, h2, h3, h4, claimP_block_deletion_restricted_tests_ct _ hb sp ℓ ρ D hρ hρ' h5 h6 h7 h8
    hp i p hcase hv0⟩

/-- `claimP_block_deletion_restricted_count`, uniform form. -/
def BCountPU (b d : ℕ) (D : ℕ) (u : ℝ) : Prop :=
  PRegimeU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → FBU b d u pr (fun P cts =>
      ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
    ∀ N ≤ Nmax, ∀ sp : claimP_block_deletion_Smp N, claimP_block_deletion_T9 (cts ν K) ℓ sp →
    ∀ i : Fin (claim_block_deletion_K (cts ν K) (N := N) ℓ D), ∀ p : (Fin N → Bool) × ℕ,
      (claim_block_deletion_steps (cts ν K) (N := N) ℓ D).get i = some p → p.2 ≠ (cts ν K).v0 ℓ →
      ∀ c : ℝ,
      ((((claimP_block_deletion_T (cts ν K) sp ℓ ρ D i).filter (fun a : ℤ =>
          Int.fract ((claimP_block_deletion_a (cts ν K) sp (fun _ => false) : ℝ) * (a : ℝ)
            / ((cts ν K).b : ℝ) ^ (cts ν K).B - c) < 1 / ((b ^ (cts ν K).lexp ℓ : ℕ) : ℝ))).card : ℕ) : ℝ)
        ≤ C * ((cts ν K).L ℓ : ℝ) ^ ρ / ((cts ν K).L ℓ : ℝ) *
            (claimP_block_deletion_T (cts ν K) sp ℓ ρ D i).card))

set_option maxHeartbeats 4000000 in
/-- **PROVED**: port of `claimP_block_deletion_restricted_count` (no saving; `ℓ0` before `P`). -/
theorem bCountPU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (D : ℕ) (u : ℝ) (hu : 0 < u) : BCountPU b d D u := by
  refine pregimeU_mono (bInputsPU_holds b hb d hd D u hu) ?_
  rintro pr ⟨ℓ0, hℓ0, HI⟩
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨ν0, HI'⟩ := HI ℓ hℓ hℓ' Nmax ρ hρ hρ' P hPd hlead CP hCP ν1 bands hbands
  refine ⟨2017, by norm_num, ν0, fun ν hν K hK N hN sp hp i p hcase hv0 c => ?_⟩
  obtain ⟨hL3, hY1, hTlow, hasy, Ex, hEx, htest⟩ := HI' ν hν K hK N hN sp hp i p hcase hv0
  set Lr : ℝ := ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) with hLr
  have hL3r : (3 : ℝ) ≤ Lr := by rw [hLr]; exact_mod_cast hL3
  have hL0 : (0 : ℝ) < Lr := by linarith
  set ε : ℝ := Lr ^ (-1 - ρ) / 10 with hε
  have hε0 : 0 < ε := by positivity
  have hLm : Lr ^ (-1 - ρ) ≤ 1 / 3 := by
    have h1 : Lr ^ (-1 - ρ) ≤ Lr ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_neg_one] at h1
    have : Lr⁻¹ ≤ 1 / 3 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hL3r
    linarith
  have hε6 : ε ≤ 1 / 6 := by rw [hε]; linarith
  have hw0 : 0 < 1 / Lr := by positivity
  have hw3 : 1 / Lr ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hL3r
  have hδ : (0 : ℝ) < ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have : (0 : ℝ) < ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) := by exact_mod_cast hY1
    positivity
  have hf := claim_block_deletion_fejer2 (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).J
    ((claimP_block_deletion_a (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp p.1 : ℝ) / ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ p.2)
    ((claimP_block_deletion_a (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp (fun _ => false) : ℝ) / ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).B)
    c ε (1 / Lr) _ hε0 hε6 hw0 hw3 hδ Ex htest
  -- the draw set
  have hTi : claimP_block_deletion_T (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i =
      ((Finset.range (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).J).filter (fun τ : ℕ =>
        dist1 ((claimP_block_deletion_a (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp p.1 : ℝ) * τ / ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ p.2)
          ≤ ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) ^ (-1 - ρ) / 10)).image (fun τ : ℕ => (τ : ℤ)) := by
    unfold claimP_block_deletion_T; rw [hcase]
    simp only [claimP_block_deletion_Tstep, if_neg hv0]
  have hinj : Function.Injective (fun τ : ℕ => (τ : ℤ)) := Nat.cast_injective
  have hcount : (((claimP_block_deletion_T (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i).filter (fun a : ℤ =>
        Int.fract ((claimP_block_deletion_a (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp (fun _ => false) : ℝ) * (a : ℝ)
          / ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).B - c) < 1 / ((b ^ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ : ℕ) : ℝ))).card : ℝ)
      ≤ (((Finset.range (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).J).filter (fun a : ℕ =>
        dist1 ((a : ℝ) * ((claimP_block_deletion_a (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp p.1 : ℝ) / ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ p.2)) ≤ ε ∧
        Int.fract ((a : ℝ) * ((claimP_block_deletion_a (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp (fun _ => false) : ℝ)
          / ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).B) - c) < 1 / Lr)).card : ℝ) := by
    rw [hTi, Finset.filter_image, Finset.card_image_of_injective _ hinj]
    have : ∀ a ∈ Finset.range (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).J, True := fun _ _ => trivial
    exact_mod_cast Finset.card_le_card (fun a ha => by
      simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := ha
      refine ⟨h1, (le_of_eq (by congr 1; push_cast; ring)).trans h2,
        lt_of_eq_of_lt (by congr 1; push_cast; ring) h3⟩)
  refine hcount.trans (hf.trans ?_)
  -- arithmetic
  have hH1 : 1 / (6 * ε) ≤ (⌊1 / (6 * ε)⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hH2 : Lr / 3 ≤ (⌊1 / (3 * (1 / Lr))⌋₊ : ℝ) + 1 := by
    have h1 := (Nat.lt_floor_add_one (1 / (3 * (1 / Lr)))).le
    have e : 1 / (3 * (1 / Lr)) = Lr / 3 := by field_simp
    calc Lr / 3 = 1 / (3 * (1 / Lr)) := e.symm
      _ ≤ _ := h1
  have hprod : 1 / (6 * ε) * (Lr / 3) ≤ ((⌊1 / (6 * ε)⌋₊ : ℝ) + 1) * ((⌊1 / (3 * (1 / Lr))⌋₊ : ℝ) + 1) :=
    mul_le_mul hH1 hH2 (by positivity) (by positivity)
  have hJ0 : (0 : ℝ) ≤ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).J := by positivity
  have hEx0 : (0 : ℝ) ≤ 1 + Ex.card := by positivity
  have hmain : 16 * ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).J : ℝ) * (1 + Ex.card) /
      (((⌊1 / (6 * ε)⌋₊ : ℝ) + 1) * ((⌊1 / (3 * (1 / Lr))⌋₊ : ℝ) + 1))
      ≤ 2016 * Lr ^ ρ * (ε * (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).J) / Lr := by
    calc _ ≤ 16 * ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).J : ℝ) * (1 + Ex.card) / (1 / (6 * ε) * (Lr / 3)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hprod
      _ = 288 * (ε * (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).J) * (1 + Ex.card) / Lr := by field_simp; ring
      _ ≤ 288 * (ε * (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).J) * (7 * Lr ^ ρ) / Lr := by
          apply div_le_div_of_nonneg_right _ hL0.le
          exact mul_le_mul_of_nonneg_left hEx (by positivity)
      _ = 2016 * Lr ^ ρ * (ε * (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).J) / Lr := by ring
  have hT : ε * (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).J ≤ ((claimP_block_deletion_T (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i).card : ℝ) := hTlow
  have hfac : 0 ≤ Lr ^ ρ / Lr := by positivity
  calc _ ≤ 2016 * Lr ^ ρ * (ε * (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).J) / Lr + Lr ^ ρ * (ε * (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).J) / Lr := add_le_add hmain hasy
    _ = 2017 * (Lr ^ ρ / Lr) * (ε * (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).J) := by ring
    _ ≤ 2017 * (Lr ^ ρ / Lr) * ((claimP_block_deletion_T (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i).card : ℝ) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
    _ = _ := by ring

/-- `claimP_block_deletion_step_drawn`, uniform form. -/
def BStepDrawnPU (b d : ℕ) (D : ℕ) (u : ℝ) : Prop :=
  PRegimeU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → FBU b d u pr (fun P cts =>
      ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
    ∀ N ≤ Nmax, ∀ sp : claimP_block_deletion_Smp N, claimP_block_deletion_T9 (cts ν K) ℓ sp →
    ∀ i : Fin (claim_block_deletion_K (cts ν K) (N := N) ℓ D), ∀ p : (Fin N → Bool) × ℕ,
      (claim_block_deletion_steps (cts ν K) (N := N) ℓ D).get i = some p → p.2 ≠ (cts ν K).v0 ℓ →
      ∀ k : ZMod (b ^ (cts ν K).lexp ℓ),
      ∑ a ∈ claimP_block_deletion_T (cts ν K) sp ℓ ρ D i,
        ∑ a' ∈ claimP_block_deletion_T (cts ν K) sp ℓ ρ D i,
          claimP_block_deletion_π (cts ν K) sp ℓ ρ D i a *
            claimP_block_deletion_π (cts ν K) sp ℓ ρ D i a' *
            (if (((⌊(b : ℝ) ^ (cts ν K).lexp ℓ * ((claimP_block_deletion_a (cts ν K) sp
                (fun _ => false) : ℝ) * ((a - a' : ℤ) : ℝ) / ((cts ν K).b : ℝ) ^ (cts ν K).B)⌋ : ℤ) :
                  ZMod (b ^ (cts ν K).lexp ℓ)) = k) then 1 else 0)
        ≤ C * ((cts ν K).L ℓ : ℝ) ^ ρ / ((cts ν K).L ℓ : ℝ)))

set_option maxHeartbeats 4000000 in
/-- **PROVED**: port of `claimP_block_deletion_step_drawn` (no saving; `ℓ0` before `P`). -/
theorem bStepDrawnPU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (D : ℕ) (u : ℝ) (hu : 0 < u) : BStepDrawnPU b d D u := by
  refine pregimeU_mono (bCountPU_holds b hb d hd D u hu) ?_
  rintro pr ⟨ℓ0, hℓ0, HR⟩
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν0, HR'⟩ := HR ℓ hℓ hℓ' Nmax ρ hρ hρ' P hPd hlead CP hCP ν1 bands hbands
  refine ⟨C, hC, ν0, fun ν hν K hK N hN sp hp i p hcase hv0 k => ?_⟩
  have hcnt := HR' ν hν K hK N hN sp hp i p hcase hv0
  have hL1 : 1 ≤ b ^ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ := Nat.one_le_pow _ _ (by omega)
  have hLr : (0 : ℝ) < ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) := by exact_mod_cast (show 0 < (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).L ℓ from hL1)
  refine claim_block_deletion_avg_count _ _ (fun a ha => by
    unfold claimP_block_deletion_π; rw [if_pos ha]) _ (fun a a' => by split_ifs <;> norm_num)
    _ (by positivity) ?_
  intro a' _
  rw [Finset.sum_boole]
  refine le_trans (le_of_eq ?_) (hcnt ((claimP_block_deletion_a (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp (fun _ => false) : ℝ)
    * (a' : ℝ) / ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).B + ((k.val : ℕ) : ℝ) / ((b ^ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ : ℕ) : ℝ)))
  congr 2
  apply Finset.filter_congr
  intro a _
  have hres := claim_block_deletion_res_iff (b ^ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ) hL1
    ((claimP_block_deletion_a (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp (fun _ => false) : ℝ) * ((a - a' : ℤ) : ℝ) / ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).B) k
  have hbL : (b : ℝ) ^ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ = ((b ^ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ : ℕ) : ℝ) := by push_cast; ring
  rw [hbL, hres]
  have e : (claimP_block_deletion_a (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp (fun _ => false) : ℝ) * ((a - a' : ℤ) : ℝ) / ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).B
      - ((k.val : ℕ) : ℝ) / ((b ^ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ : ℕ) : ℝ)
      = (claimP_block_deletion_a (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp (fun _ => false) : ℝ) * (a : ℝ) / ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).B
        - ((claimP_block_deletion_a (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp (fun _ => false) : ℝ) * (a' : ℝ) / ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).B
          + ((k.val : ℕ) : ℝ) / ((b ^ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ : ℕ) : ℝ)) := by push_cast; ring
  rw [e]

/-- `claimP_block_deletion_step_density`, uniform form. -/
def BStepDensityPU (b d : ℕ) (D : ℕ) (u : ℝ) : Prop :=
  PRegimeU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → FBU b d u pr (fun P cts =>
      ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
    ∀ N ≤ Nmax, ∀ sp : claimP_block_deletion_Smp N, claimP_block_deletion_T9 (cts ν K) ℓ sp →
    ∀ i : Fin (claim_block_deletion_K (cts ν K) (N := N) ℓ D), ∀ k : ZMod (b ^ (cts ν K).lexp ℓ),
      ∑ a ∈ claimP_block_deletion_T (cts ν K) sp ℓ ρ D i,
        ∑ a' ∈ claimP_block_deletion_T (cts ν K) sp ℓ ρ D i,
          claimP_block_deletion_π (cts ν K) sp ℓ ρ D i a *
            claimP_block_deletion_π (cts ν K) sp ℓ ρ D i a' *
            (if (((⌊(b : ℝ) ^ (cts ν K).lexp ℓ * ((claimP_block_deletion_a (cts ν K) sp
                (fun _ => false) : ℝ) * ((a - a' : ℤ) : ℝ) / ((cts ν K).b : ℝ) ^ (cts ν K).B)⌋ : ℤ) :
                  ZMod (b ^ (cts ν K).lexp ℓ)) = k) then 1 else 0)
        ≤ C * ((cts ν K).L ℓ : ℝ) ^ ρ / ((cts ν K).L ℓ : ℝ)))

set_option maxHeartbeats 4000000 in
/-- **PROVED**: port of `claimP_block_deletion_step_density` (no saving; `ℓ0` before `P`). -/
theorem bStepDensityPU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (D : ℕ) (u : ℝ) (hu : 0 < u) : BStepDensityPU b d D u := by
  refine pregimeU_mono (pregimeU_and (bStepDrawnPU_holds b hb d hd D u hu)
    (pregimeU_and (bLYPU_holds b hb d hd u hu) (bBmemPU_holds b hb d hd u hu))) ?_
  rintro pr ⟨⟨ℓ1, hℓ1, HS⟩, hLY, hBm⟩
  refine ⟨min ℓ1 (1 / 100), lt_min hℓ1 (by norm_num), fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  have hℓ1' : ℓ < ℓ1 := lt_of_lt_of_le hℓ' (min_le_left _ _)
  have hℓs : ℓ ≤ 1 / 100 := (lt_of_lt_of_le hℓ' (min_le_right _ _)).le
  obtain ⟨C1, hC1, ν2, HS'⟩ := HS ℓ hℓ hℓ1' Nmax ρ hρ hρ' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨θ, hθ, HL0⟩ := hLY ℓ hℓ (by linarith)
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νB, HB⟩ := hBm P hPd hlead CP hCP ν1 bands hbands ℓ hℓ
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ θ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hθ).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  obtain ⟨ν4, H4⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop ((2 : ℝ) ^ 16))
  refine ⟨max C1 (27 + 34 * (b : ℝ)), by positivity, max (max ν2 νL) (max νB ν4), ?_⟩
  intro ν hν K hK N hN sp hp i k
  have hν2 : ν2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνB : νB ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν4 : ν4 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  have hL1 : (1 : ℝ) ≤ ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (show 0 < b by omega)
  have hL0 : (0 : ℝ) < ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) := by linarith
  have hρL : (1 : ℝ) ≤ ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) ^ ρ := Real.one_le_rpow hL1 hρ.le
  rcases hcase : (claim_block_deletion_steps (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D).get i with _ | p
  · -- the unrestricted step
    obtain ⟨hLX, hYX, hLYr, hl1⟩ := HL ν hνL K hK
    have hBE := (HB ν hνB K hK).2
    have hY16 : (16 : ℝ) ≤ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y := le_trans (by norm_num) (le_trans (H4 ν hν4) hYX)
    have hY0 : (0 : ℝ) < (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y := by linarith
    have hY1 : (1 : ℝ) ≤ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y := by linarith
    have hJ1 : 1 ≤ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).J := by
      have : 1 ≤ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y := by exact_mod_cast hY1
      exact Nat.sqrt_pos.2 (by omega)
    have hTi : claimP_block_deletion_T (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i =
        (Finset.range (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ)) := by
      unfold claimP_block_deletion_T; rw [hcase]; rfl
    set β : ℝ := (claimP_block_deletion_a (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp (fun _ => false) : ℝ) / ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).B with hβ
    set δ : ℝ := ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) ^ (-(1 / 4 : ℝ)) with hδ
    have hδ0 : 0 < δ := by positivity
    have htest : ∀ h : ℕ, 1 ≤ h → h ≤ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).L ℓ ^ 100 → δ ≤ dist1 ((h : ℝ) * β) := by
      intro h h1 h2
      have hLc : (1 : ℤ) ≤ ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℤ) ^ 100 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).L ℓ from
        Nat.one_le_pow _ _ (show 0 < b by omega)))
      have h9 := hp 1 (h : ℤ) (by norm_num) (by simpa using hLc) (by simp; omega)
        (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h2) (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).B hBE (fun _ => false)
      have := h9.1
      rw [Int.cast_natCast] at this
      rw [hβ, ← mul_div_assoc]
      exact this
    have hfree := claim_block_deletion_step_free (b ^ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ) (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).J ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).L ℓ ^ 100)
      (Nat.one_le_pow _ _ (show 0 < b by omega)) hJ1 β δ hδ0 htest k
    have hsum_eq : ∑ a ∈ claimP_block_deletion_T (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i,
        ∑ a' ∈ claimP_block_deletion_T (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i,
          claimP_block_deletion_π (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i a *
            claimP_block_deletion_π (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i a' *
            (if (((⌊(b : ℝ) ^ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ * ((claimP_block_deletion_a (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp
                (fun _ => false) : ℝ) * ((a - a' : ℤ) : ℝ) / ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).B)⌋ : ℤ) :
                  ZMod (b ^ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ)) = k) then 1 else 0)
        = ∑ a ∈ (Finset.range (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ)),
            ∑ a' ∈ (Finset.range (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ)),
            (((Finset.range (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ))).card : ℝ)⁻¹ *
              (((Finset.range (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ))).card : ℝ)⁻¹ *
              (if (((⌊((b ^ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ : ℕ) : ℝ) * (β * ((a - a' : ℤ) : ℝ))⌋ : ℤ) :
                ZMod (b ^ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ)) = k) then 1 else 0) := by
      rw [hTi]
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun a' ha' => ?_
      have hπa : claimP_block_deletion_π (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i a =
          (((Finset.range (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ))).card : ℝ)⁻¹ := by
        unfold claimP_block_deletion_π; rw [hTi, if_pos ha]
      have hπa' : claimP_block_deletion_π (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i a' =
          (((Finset.range (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ))).card : ℝ)⁻¹ := by
        unfold claimP_block_deletion_π; rw [hTi, if_pos ha']
      rw [hπa, hπa']
      congr 4
      rw [hβ]; push_cast; ring
    rw [hsum_eq]
    refine hfree.trans ?_
    -- asymptotics
    set Lr : ℝ := ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) with hLr
    have hLrb : ((b ^ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ : ℕ) : ℝ) = Lr := rfl
    rw [hLrb]
    have hb1' : (1 : ℝ) < ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) := hb1
    have hLYl : Lr ≤ ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) ^ ℓ := by
      have hlog : 0 ≤ Real.logb (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y := Real.logb_nonneg hb1' hY1
      rw [hLr]; unfold Ctx.L Ctx.lexp; push_cast
      rw [← Real.rpow_natCast]
      calc ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ ((⌊ℓ * Real.logb ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y⌋₊ : ℕ) : ℝ)
          ≤ ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ (ℓ * Real.logb (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y) :=
            Real.rpow_le_rpow_of_exponent_le hb1'.le (Nat.floor_le (by positivity))
        _ = ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) ^ ℓ := by
            rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) hb1'.ne' hY0]
    set q : ℝ := ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) ^ (1 / 8 : ℝ) with hq
    have hq1 : 1 ≤ q := Real.one_le_rpow hY1 (by norm_num)
    have hq0 : 0 < q := by linarith
    have hYq : ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) = q ^ 8 := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
    have hδq : δ = (q ^ 2)⁻¹ := by
      rw [hδ, hYq, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
      have e8 : ((8 : ℕ) : ℝ) * -(1 / 4 : ℝ) = -((2 : ℕ) : ℝ) := by norm_num
      rw [e8, Real.rpow_neg hq0.le, Real.rpow_natCast]
    have hJq : q ^ 4 / 2 ≤ ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).J : ℝ) := by
      have hs : Real.sqrt ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) = q ^ 4 := by
        rw [hYq, show q ^ 8 = (q ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      have h1 : q ^ 4 < ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).J : ℝ) + 1 := by
        have := Real.real_sqrt_lt_nat_sqrt_succ (a := (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y)
        rw [hs] at this
        exact_mod_cast this
      have : (2 : ℝ) ≤ q ^ 4 := by
        have h16 : (16 : ℝ) ≤ q ^ 8 := by rw [← hYq]; exact hY16
        by_contra hlt
        push_neg at hlt
        have hq4 : 0 ≤ q ^ 4 := by positivity
        have : q ^ 8 < 16 := by
          calc q ^ 8 = q ^ 4 * q ^ 4 := by ring
            _ < 2 * 2 := mul_lt_mul'' hlt hlt hq4 hq4
            _ < 16 := by norm_num
        linarith
      linarith
    have hlogH : 1 + Real.log (((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).L ℓ ^ 100 : ℕ) : ℝ) ≤ 9 * q := by
      push_cast
      rw [Real.log_pow]
      have h1 : Real.log Lr ≤ ℓ * Real.log (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y := by
        have := Real.log_le_log hL0 hLYl
        rwa [Real.log_rpow hY0] at this
      have h2 : Real.log (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y ≤ 8 * q := by
        have := Real.log_le_rpow_div hY0.le (show (0 : ℝ) < 1 / 8 by norm_num)
        rw [hq]; linarith [show ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) ^ (1 / 8 : ℝ) / (1 / 8) = 8 * ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) ^ (1 / 8 : ℝ) by ring]
      have h3 : 0 ≤ Real.log (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y := Real.log_nonneg hY1
      have h4 : ℓ * Real.log (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y ≤ (1 / 100) * Real.log (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y := mul_le_mul_of_nonneg_right hℓs h3
      push_cast
      linarith
    have hLq : Lr ≤ q := by
      calc Lr ≤ ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) ^ ℓ := hLYl
        _ ≤ q := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
    have hlogpos : 0 ≤ Real.log (((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).L ℓ ^ 100 : ℕ) : ℝ) := Real.log_natCast_nonneg _
    have t2 : 8 / ((((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).L ℓ ^ 100 : ℕ) : ℝ) + 1) ≤ 8 / Lr := by
      apply div_le_div_of_nonneg_left (by norm_num) hL0
      have : Lr ≤ Lr ^ 100 := le_self_pow₀ hL1 (by norm_num)
      push_cast; rw [← hLr]; linarith
    have t3 : (1 + Real.log (((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).L ℓ ^ 100 : ℕ) : ℝ)) / ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).J * δ) ≤ 18 / Lr := by
      rw [hδq, div_le_div_iff₀ (by positivity) hL0]
      have hJ0 : (0 : ℝ) < (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).J := by exact_mod_cast hJ1
      have e : ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).J : ℝ) * (q ^ 2)⁻¹ ≥ q ^ 2 / 2 := by
        rw [ge_iff_le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        nlinarith
      have : (1 + Real.log (((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).L ℓ ^ 100 : ℕ) : ℝ)) * Lr ≤ 9 * q * q := by
        exact mul_le_mul hlogH hLq hL0.le (by positivity)
      nlinarith
    calc 1 / Lr + 8 / ((((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).L ℓ ^ 100 : ℕ) : ℝ) + 1) + (1 + Real.log (((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).L ℓ ^ 100 : ℕ) : ℝ)) / ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).J * δ)
        ≤ 1 / Lr + 8 / Lr + 18 / Lr := by linarith
      _ = 27 / Lr := by ring
      _ ≤ max C1 (27 + 34 * (b : ℝ)) * Lr ^ ρ / Lr := by
          rw [mul_div_assoc, div_eq_mul_one_div 27 Lr]
          have hb0 : (0 : ℝ) ≤ b := by positivity
          apply mul_le_mul (le_trans (by linarith) (le_max_right _ _)) _ (by positivity) (by positivity)
          rw [div_eq_mul_one_div (Lr ^ ρ) Lr]
          exact le_mul_of_one_le_left (by positivity) hρL
  · by_cases h0 : p.2 = (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).v0 ℓ
    · -- the bottom step
      obtain ⟨hLX, hYX, hLYr, hl1⟩ := HL ν hνL K hK
      have hBE := (HB ν hνB K hK).2
      have hY16 : (2 : ℝ) ^ 16 ≤ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y := le_trans (H4 ν hν4) hYX
      refine (claimP_block_deletion_step_bottom_ct (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) hb sp ℓ ρ D hℓ hℓs hρ hY16 hl1 hBE hp
        i p hcase h0 k).trans ?_
      rw [mul_div_assoc, mul_div_assoc]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right _ _)) (by positivity)
      show (9 + 34 * (b : ℝ)) ≤ 27 + 34 * (b : ℝ)
      linarith
    · -- restricted steps
      refine (HS' ν hν2 K hK N hN sp hp i p hcase h0 k).trans ?_
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

set_option maxHeartbeats 4000000 in
/-- **PROVED**: port of `claimP_block_deletion_density` (no saving; `ℓ0` before `P`). -/
theorem bDensityPU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (D : ℕ) (u : ℝ) (hu : 0 < u) : BDensityPU b d D u := by
  refine pregimeU_mono (pregimeU_and (bStepDensityPU_holds b hb d hd D u hu)
    (bKboundPU_holds b hb d hd u hu)) ?_
  rintro pr ⟨⟨ℓ0, hℓ0, HS⟩, hK⟩
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨E0, HK0⟩ := hK ℓ hℓ
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C0, hC0, ν0, HS'⟩ := HS ℓ hℓ hℓ' Nmax ρ hρ hρ' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νK, HK'⟩ := HK0 P hPd hlead CP hCP ν1 bands hbands
  set Kmax := 2 ^ Nmax * E0 + D + 2 with hKmax
  refine ⟨(max C0 1) ^ Kmax, by positivity, max ν0 νK, ?_⟩
  intro ν hν K hK N hN sp hp n
  have hstep := HS' ν (le_trans (le_max_left _ _) hν) K hK N hN sp hp
  have hE0 := HK' ν (le_trans (le_max_right _ _) hν) K hK
  have hKle : claim_block_deletion_K (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D ≤ Kmax := by
    have h4 : 2 ^ N * ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).endpts ℓ).card ≤ 2 ^ Nmax * E0 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hN) hE0
    calc claim_block_deletion_K (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D
        ≤ 2 ^ N * ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).endpts ℓ).card + D + 2 :=
          claim_block_deletion_K_le (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) N ℓ D
      _ ≤ 2 ^ Nmax * E0 + D + 2 := by omega
      _ = Kmax := hKmax.symm
  -- the indicator of the direction vector is a product of one-coordinate indicators
  obtain ⟨F, hF⟩ : ∃ F : Fin (claim_block_deletion_K (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D) → ℤ → ℝ, F = fun i (c : ℤ) =>
      if (((⌊(b : ℝ) ^ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ * ((claimP_block_deletion_a (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp (fun _ => false) : ℝ)
        * ((c : ℤ) : ℝ) / ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).B)⌋ : ℤ) : ZMod (b ^ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ)) = n i) then (1 : ℝ) else 0 :=
    ⟨_, rfl⟩
  have hind : (fun h : Fin (claim_block_deletion_K (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D) → ℤ =>
      if claim_block_deletion_nvec b ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ) _
          (claimP_block_deletion_alpha (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp h) = n then (1 : ℝ) else 0)
      = fun h => ∏ i, F i (h i) := by
    funext h
    rw [hF]
    by_cases heq : claim_block_deletion_nvec b ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ) _
        (claimP_block_deletion_alpha (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp h) = n
    · rw [if_pos heq]
      symm
      refine Finset.prod_eq_one fun i _ => ?_
      have := congrFun heq i
      simp only [claim_block_deletion_nvec, claimP_block_deletion_alpha] at this
      simp only
      rw [if_pos this]
    · rw [if_neg heq]
      symm
      obtain ⟨i, hi⟩ : ∃ i, claim_block_deletion_nvec b ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ) _
          (claimP_block_deletion_alpha (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp h) i ≠ n i := by
        by_contra hall; push_neg at hall; exact heq (funext hall)
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [claim_block_deletion_nvec, claimP_block_deletion_alpha] at hi
      simp only
      rw [if_neg hi]
  rw [hind, claim_block_deletion_E_prod]
  set Lr : ℝ := ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) with hLr
  have hL1 : (1 : ℝ) ≤ Lr := by
    rw [hLr]; exact_mod_cast Nat.one_le_pow _ _ (show 0 < b by omega)
  have hL0 : (0 : ℝ) < Lr := by linarith
  have hC1 : (1 : ℝ) ≤ max C0 1 := le_max_right _ _
  have hfac : ∀ i : Fin (claim_block_deletion_K (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D), ∑ a ∈ claimP_block_deletion_T (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i,
      ∑ a' ∈ claimP_block_deletion_T (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i,
        claimP_block_deletion_π (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i a *
          claimP_block_deletion_π (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i a' * F i (a - a')
        ≤ max C0 1 * (Lr ^ ρ / Lr) := by
    intro i
    rw [hF]
    refine (hstep i (n i)).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hnn : ∀ i : Fin (claim_block_deletion_K (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D), 0 ≤ ∑ a ∈ claimP_block_deletion_T (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i,
      ∑ a' ∈ claimP_block_deletion_T (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i,
        claimP_block_deletion_π (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i a *
          claimP_block_deletion_π (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i a' * F i (a - a') := by
    intro i
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun a' _ => ?_
    refine mul_nonneg (mul_nonneg (claimP_block_deletion_π_nonneg _ _ _ _ _ _ _)
      (claimP_block_deletion_π_nonneg _ _ _ _ _ _ _)) ?_
    rw [hF]; simp only; split_ifs <;> norm_num
  have hpowL : (Lr ^ ρ) ^ (claim_block_deletion_K (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D) = Lr ^ (((claim_block_deletion_K (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D) : ℝ) * ρ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, mul_comm]
  calc _ ≤ ∏ _i : Fin (claim_block_deletion_K (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D), max C0 1 * (Lr ^ ρ / Lr) :=
        Finset.prod_le_prod₀ (fun i _ => hnn i) (fun i _ => hfac i)
    _ = (max C0 1) ^ (claim_block_deletion_K (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D) * (Lr ^ (((claim_block_deletion_K (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D) : ℝ) * ρ) * (Lr⁻¹) ^ (claim_block_deletion_K (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, div_eq_mul_inv, mul_pow,
          hpowL]
    _ ≤ (max C0 1) ^ Kmax * (Lr ^ (((claim_block_deletion_K (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D) : ℝ) * ρ) * (Lr⁻¹) ^ (claim_block_deletion_K (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC1 hKle) (by positivity)
    _ = _ := by
        rw [hLr]; unfold Ctx.L; push_cast; ring

end

end H4.IntPU

#print axioms H4.IntPU.bStructPU_holds
#print axioms H4.IntPU.bBasicPU_holds
#print axioms H4.IntPU.bErrPU_holds
#print axioms H4.IntPU.bCardPU_holds
#print axioms H4.IntPU.bLowerPU_holds
#print axioms H4.IntPU.bSizesPU_holds
#print axioms H4.IntPU.bInputsPU_holds
#print axioms H4.IntPU.bCountPU_holds
#print axioms H4.IntPU.bStepDrawnPU_holds
#print axioms H4.IntPU.bStepDensityPU_holds
#print axioms H4.IntPU.bDensityPU_holds
