import Mathlib
import DigitSums.H4.IntPQUniformBlockU

/-!
# G2 pairs `d = 2`: `BDeletePQU` (proved), with `BBmemPQU`, `BGuardArcPQU`, `BGuardPQU`

Ports of `claimPQ_block_deletion_Bmem` (no saving), `claimPQ_block_deletion_guard_arc`
(`ℓ0 = 1`, saving `min (θρ) (θ/2)`, `θ` from `BLYPQU`; the arc count is the `P`-free
`claimPQ_block_deletion_guard_arc_ct`), `claimPQ_block_deletion_guard` (`Kmax = 2^Nmax E0 + D + 2`)
and `claimPQ_block_deletion_delete`, every exponent before `P`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPQU

open H4.Int H4.IntPQ H4.IntPU
open H4.IntP hiding claimP_eq4_Ico_sum claimP_eq4_R3 claimP_eq4_Xi claimP_eq4_e1 claimP_eq4_e2 claimP_eq4_e3 claimP_eq4_e4 claimP_eq4_hasse_eval claimP_eq4_kbox_card claimP_eq4_mono claimP_eq4_pc claimP_eq4_sum_pi5
open H4.IntQ (muQ BexQ)
noncomputable section

/-- `claimPQ_block_deletion_Bmem`, uniform form (no saving). -/
def BBmemPQU (b d : ℕ) (u : ℝ) : Prop :=
  PRegimeQU d (fun pr => FBQU b d u pr (fun P cts => ∀ ℓ : ℝ, 0 < ℓ → ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ K, Kok b u ν K →
      (IntQ.C2.v0 (cts ν K)) ℓ ≤ (cts ν K).A ∧ (IntQ.C2.B (cts ν K)) ∈ (IntQ.C2.endpts (cts ν K)) ℓ))

set_option maxHeartbeats 2000000 in
theorem bBmemPQU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (u : ℝ) (hu : 0 < u) :
    BBmemPQU b d u := by
  intro m E hE a0 c0 l' ha hc0
  refine ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 hη1 hη1' => ⟨1, one_pos, fun χ hχ hχ' => ?_⟩⟩⟩
  intro P hPd hlead CP hCP ν1 bands hbands ℓ hℓ
  refine ⟨100, fun ν hν K hK => ?_⟩
  beta_reduce
  dsimp only [pwithCP]
  set ct : Ctx := ⟨b, P, (⟨m, E, a0, k, CP, η1, χ⟩ : PPrm).at b ν K, ν, bands ν K⟩ with hct
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hνr : (100 : ℝ) ≤ ν := by exact_mod_cast hν
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  -- `Y ≤ X`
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
  set c : ℕ := ⌈(0.01 : ℝ) * Real.logb ct.b ct.Y⌉₊ with hc
  have hlog0 : 0 ≤ (0.01 : ℝ) * Real.logb ct.b ct.Y := by
    rcases Nat.eq_zero_or_pos ct.Y with h0 | h0
    · show 0 ≤ (0.01 : ℝ) * Real.logb b ct.Y; rw [h0]; simp
    · have : (1 : ℝ) ≤ ct.Y := by exact_mod_cast h0
      exact mul_nonneg (by norm_num) (Real.logb_nonneg hb1 this)
  have hcr : (c : ℝ) < 0.01 * ν + 1 := by
    have := Nat.ceil_lt_add_one hlog0
    have h2 : (0.01 : ℝ) * Real.logb ct.b ct.Y ≤ 0.01 * ν := by
      show (0.01 : ℝ) * Real.logb b ct.Y ≤ 0.01 * ν; linarith
    rw [hc]; linarith
  -- `c ≤ B ≤ A`
  have hB5 : ⌊(0.03 : ℝ) * ν⌋₊ ≤ (IntQ.C2.B ct) := le_rfl
  have hcB : c ≤ (IntQ.C2.B ct) := by
    have h1 : (0.03 : ℝ) * ν - 1 < ⌊(0.03 : ℝ) * ν⌋₊ := Nat.sub_one_lt_floor _
    have h2 : (c : ℝ) < ⌊(0.03 : ℝ) * ν⌋₊ := by linarith
    have h3 : c < ⌊(0.03 : ℝ) * ν⌋₊ := by exact_mod_cast h2
    omega
  have hBA : (IntQ.C2.B ct) ≤ ct.A := by
    show IntQ.BexQ ν ≤ Aex ν
    unfold IntQ.BexQ Aex
    exact Nat.floor_le_floor (by nlinarith)
  -- the residue
  set L' : ℕ := ct.lexp ℓ with hL'
  set r : ℤ := (((IntQ.C2.B ct) : ℤ) - c) % (L' : ℤ) with hr
  set q : ℤ := (((IntQ.C2.B ct) : ℤ) - c) / (L' : ℤ) with hq
  have hrq : r + L' * q = ((IntQ.C2.B ct) : ℤ) - c := Int.emod_add_mul_ediv _ _
  have hBc : (0 : ℤ) ≤ ((IntQ.C2.B ct) : ℤ) - c := by omega
  have hq0 : 0 ≤ q := Int.ediv_nonneg hBc (by positivity)
  have hr0 : 0 ≤ r := by
    rcases Nat.eq_zero_or_pos L' with h0 | h0
    · rw [hr, h0]; simp; omega
    · exact Int.emod_nonneg _ (by exact_mod_cast h0.ne')
  have hLq : (0 : ℤ) ≤ L' * q := by positivity
  have hv0 : (IntQ.C2.v0 ct) ℓ = c + r.toNat := rfl
  have hrn : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
  have hv0B : (IntQ.C2.v0 ct) ℓ ≤ (IntQ.C2.B ct) := by rw [hv0]; omega
  have hdvd : L' ∣ (IntQ.C2.B ct) - (IntQ.C2.v0 ct) ℓ := by
    have : (((IntQ.C2.B ct) - (IntQ.C2.v0 ct) ℓ : ℕ) : ℤ) = (L' : ℤ) * q := by
      rw [Nat.cast_sub hv0B, hv0]; push_cast; rw [hrn]; linarith
    have h2 : (L' : ℤ) ∣ (((IntQ.C2.B ct) - (IntQ.C2.v0 ct) ℓ : ℕ) : ℤ) := ⟨q, this⟩
    exact_mod_cast h2
  refine ⟨le_trans hv0B hBA, ?_⟩
  unfold IntQ.C2.endpts
  refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hv0B, hdvd⟩)

/-- `claimPQ_block_deletion_guard_arc`, uniform form. -/
def BGuardArcPQU (b d : ℕ) (D : ℕ) (u : ℝ) : Prop :=
  PRegimeQU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → ∃ c : ℝ, 0 < c ∧
    FBQU b d u pr (fun P cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
    ∀ N ≤ Nmax, ∀ sp : claimPQ_block_deletion_Smp N, claimPQ_block_deletion_T9 (cts ν K) ℓ sp →
    ∀ p ∈ IntQ.block_deletion_del (cts ν K) (N := N) ℓ, p.2 ≠ (IntQ.C2.v0 (cts ν K)) ℓ → ∀ σ : ℤ,
      ((((Finset.range (cts ν K).Y).filter (fun y : ℕ =>
          dist1 (((claimPQ_block_deletion_m (cts ν K) sp p.1
              + claimPQ_block_deletion_a (cts ν K) sp p.1 * ((y : ℤ) + σ) : ℤ) : ℝ)
            / ((cts ν K).b : ℝ) ^ IntQ.block_deletion_prev (cts ν K) ℓ p.2)
          ≤ ((cts ν K).L ℓ : ℝ) ^ (-1 - ρ) / 5 * ((cts ν K).b : ℝ) ^ p.2
            / ((cts ν K).b : ℝ) ^ IntQ.block_deletion_prev (cts ν K) ℓ p.2)).card : ℕ) : ℝ)
        ≤ C * ((b : ℝ) ^ ν) ^ (-c) * (cts ν K).Y))

set_option maxHeartbeats 2000000 in
theorem bGuardArcPQU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (D : ℕ) (u : ℝ)
    (hu : 0 < u) : BGuardArcPQU b d D u := by
  refine pregimeQU_mono (pregimeQU_and (bLYPQU_holds b hb d hd u hu) (bBmemPQU_holds b hb d hd u hu)) ?_
  rintro pr ⟨hLY, hBm⟩
  refine ⟨1, one_pos, fun ℓ hℓ hℓ1 Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨θ, hθ, HL0⟩ := hLY ℓ hℓ hℓ1.le
  refine ⟨min (θ * ρ) (θ / 2), lt_min (by positivity) (by positivity), ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νB, HB⟩ := hBm P hPd hlead CP hCP ν1 bands hbands ℓ hℓ
  refine ⟨410, by norm_num, max νL νB, ?_⟩
  intro ν hν K hK N hN sp hp p hpdel hpv0 σ
  obtain ⟨hLX, hYX, hLY', hl1⟩ := HL ν (le_trans (le_max_left _ _) hν) K hK
  have hv0A := (HB ν (le_trans (le_max_right _ _) hν) K hK).1
  exact claimPQ_block_deletion_guard_arc_ct (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) hb sp ℓ ρ θ hρ hθ
    hLX hYX hLY' hl1 hv0A hp p hpdel hpv0 σ

/-- `claimPQ_block_deletion_guard`, uniform form. -/
def BGuardPQU (b d : ℕ) (γ : ℝ) (D : ℕ) (u : ℝ) : Prop :=
  PRegimeQU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → ∃ c : ℝ, 0 < c ∧
    FBQU b d u pr (fun P cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
    ∀ N ≤ Nmax, ∀ sp : claimPQ_block_deletion_Smp N, claimPQ_block_deletion_T9 (cts ν K) ℓ sp →
    ∀ τ ∈ Fintype.piFinset (claimPQ_block_deletion_T (cts ν K) sp ℓ ρ D),
    ∀ τ' ∈ Fintype.piFinset (claimPQ_block_deletion_T (cts ν K) sp ℓ ρ D),
      ((((Finset.range (cts ν K).Y).filter (fun y : ℕ =>
          ∃ p ∈ IntQ.block_deletion_del (cts ν K) (N := N) ℓ,
          ∃ j, (IntQ.block_deletion_steps (cts ν K) (N := N) ℓ D).get j = some p ∧
          ∃ S : Fin (IntQ.block_deletion_K (cts ν K) (N := N) ℓ D) → Bool, S j = false ∧
            claimPQ_block_deletion_phi (cts ν K) sp γ ℓ p
                ((y : ℤ) + (∑ i, if S i then (τ - τ') i else 0) + (τ - τ') j) ≠
              claimPQ_block_deletion_phi (cts ν K) sp γ ℓ p
                ((y : ℤ) + ∑ i, if S i then (τ - τ') i else 0))).card : ℕ) : ℝ)
        ≤ C * ((b : ℝ) ^ ν) ^ (-c) * (cts ν K).Y))

set_option maxHeartbeats 2000000 in
theorem bGuardPQU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (γ : ℝ) (D : ℕ) (u : ℝ)
    (hu : 0 < u) : BGuardPQU b d γ D u := by
  refine pregimeQU_mono (pregimeQU_and (bGuardArcPQU_holds b hb d hd D u hu)
    (bKboundPQU_holds b hb d hd u hu)) ?_
  rintro pr ⟨⟨ℓ0, hℓ0, HA⟩, hK⟩
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨c, hc, HA0⟩ := HA ℓ hℓ hℓ' Nmax ρ hρ hρ'
  obtain ⟨E0, HK0⟩ := hK ℓ hℓ
  set Kmax := 2 ^ Nmax * E0 + D + 2 with hKmax
  refine ⟨c, hc, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν0, HA'⟩ := HA0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νK, HK'⟩ := HK0 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨((2 ^ Nmax * E0 * 2 ^ Kmax : ℕ) : ℝ) * C, by positivity, max ν0 νK, ?_⟩
  intro ν hν K hK N hN sp hp τ hτ τ' hτ'
  have harc := HA' ν (le_trans (le_max_left _ _) hν) K hK N hN sp hp
  have hE0 := HK' ν (le_trans (le_max_right _ _) hν) K hK
  have hbct : 2 ≤ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b := hb
  set η : ℝ := ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) ^ (-1 - ρ) / 5 with hη
  set I := ((IntQ.block_deletion_del (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ).filter (fun p => p.2 ≠ (IntQ.C2.v0 (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx)) ℓ)) ×ˢ
    (Finset.univ : Finset (Fin (IntQ.block_deletion_K (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D) → Bool)) with hI
  set Arc : ((Fin N → Bool) × ℕ) × (Fin (IntQ.block_deletion_K (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D) → Bool) → Finset ℕ := fun q =>
    (Finset.range (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y).filter (fun y : ℕ =>
      dist1 (((claimPQ_block_deletion_m (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp q.1.1
          + claimPQ_block_deletion_a (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp q.1.1
            * ((y : ℤ) + ∑ i, if q.2 i then (τ - τ') i else 0) : ℤ) : ℝ)
        / ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ IntQ.block_deletion_prev (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) ℓ q.1.2)
      ≤ ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) ^ (-1 - ρ) / 5 * ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ q.1.2
        / ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ IntQ.block_deletion_prev (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) ℓ q.1.2) with hArc
  have hArcC : ∀ q ∈ I, ((Arc q).card : ℝ) ≤ C * ((b : ℝ) ^ ν) ^ (-c) * (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y := by
    intro q hq
    obtain ⟨hq1, -⟩ := Finset.mem_product.1 hq
    obtain ⟨hpdel, hpv0⟩ := Finset.mem_filter.1 hq1
    exact harc q.1 hpdel hpv0 _
  have hcardI : (I.card : ℝ) ≤ ((2 ^ Nmax * E0 * 2 ^ Kmax : ℕ) : ℝ) := by
    have h1 : I.card ≤ (IntQ.block_deletion_del (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ).card * 2 ^ (IntQ.block_deletion_K (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D) := by
      rw [hI, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
    have h2 : (IntQ.block_deletion_del (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ).card ≤ 2 ^ Nmax * E0 := by
      unfold IntQ.block_deletion_del
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hN) hE0
    have h3 : (IntQ.block_deletion_K (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D) ≤ Kmax := by
      have := IntQ.block_deletion_K_le (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) N ℓ D
      have h4 : 2 ^ N * ((IntQ.C2.endpts (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx)) ℓ).card ≤ 2 ^ Nmax * E0 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hN) hE0
      omega
    have h5 : 2 ^ (IntQ.block_deletion_K (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D) ≤ 2 ^ Kmax := Nat.pow_le_pow_right (by norm_num) h3
    exact_mod_cast h1.trans (Nat.mul_le_mul h2 h5)
  have hsub : ((Finset.range (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y).filter (fun y : ℕ =>
      ∃ p ∈ IntQ.block_deletion_del (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ,
      ∃ j, (IntQ.block_deletion_steps (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D).get j = some p ∧
      ∃ S : Fin (IntQ.block_deletion_K (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D) → Bool, S j = false ∧
        claimPQ_block_deletion_phi (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp γ ℓ p
            ((y : ℤ) + (∑ i, if S i then (τ - τ') i else 0) + (τ - τ') j) ≠
          claimPQ_block_deletion_phi (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp γ ℓ p
            ((y : ℤ) + ∑ i, if S i then (τ - τ') i else 0))) ⊆ I.biUnion Arc := by
    intro y hy
    obtain ⟨hyY, p, hpdel, j, hj, S, hSj, hne⟩ := Finset.mem_filter.1 hy
    have hpE : p.2 ∈ (IntQ.C2.endpts (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx)) ℓ := (Finset.mem_product.1 (Finset.mem_filter.1 hpdel).1).2
    have hpv : p.2 ≤ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).A := IntQ.block_deletion_endpts_le (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) ℓ _ hpE
    have hτj : τ j ∈ claimPQ_block_deletion_T (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D j := Fintype.mem_piFinset.1 hτ j
    have hτ'j : τ' j ∈ claimPQ_block_deletion_T (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D j := Fintype.mem_piFinset.1 hτ' j
    have hTj : claimPQ_block_deletion_T (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D j =
        claimPQ_block_deletion_Tstep (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ (some p) := by
      unfold claimPQ_block_deletion_T; rw [hj]
    rw [hTj] at hτj hτ'j
    simp only [claimPQ_block_deletion_Tstep] at hτj hτ'j
    by_cases h0 : p.2 = (IntQ.C2.v0 (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx)) ℓ
    · exfalso
      rw [if_pos h0] at hτj hτ'j
      obtain ⟨n, hn, hnτ⟩ := Finset.mem_image.1 hτj
      obtain ⟨n', hn', hnτ'⟩ := Finset.mem_image.1 hτ'j
      have hd1 := (Finset.mem_filter.1 hn).2
      have hd2 := (Finset.mem_filter.1 hn').2
      apply hne
      refine claimPQ_block_deletion_phi_shift0 (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) hbct sp γ ℓ p hpv _ _ ?_
      change _ ∣ τ j - τ' j
      rw [← hnτ, ← hnτ', h0]
      exact dvd_sub (by exact_mod_cast hd1) (by exact_mod_cast hd2)
    · rw [if_neg h0] at hτj hτ'j
      obtain ⟨n, hn, hnτ⟩ := Finset.mem_image.1 hτj
      obtain ⟨n', hn', hnτ'⟩ := Finset.mem_image.1 hτ'j
      have hd1 := (Finset.mem_filter.1 hn).2
      have hd2 := (Finset.mem_filter.1 hn').2
      refine Finset.mem_biUnion.2 ⟨(p, S), Finset.mem_product.2
        ⟨Finset.mem_filter.2 ⟨hpdel, h0⟩, Finset.mem_univ _⟩, ?_⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Finset.mem_range.1 hyY), ?_⟩
      by_contra hfar
      push_neg at hfar
      apply hne
      refine claimPQ_block_deletion_phi_shift (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) hbct sp γ ℓ p hpv _ _ η ?_ hfar
      change dist1 (_ * (((τ j - τ' j : ℤ)) : ℝ) / _) ≤ _
      have e : (claimPQ_block_deletion_a (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp p.1 : ℝ) * (((τ j - τ' j : ℤ)) : ℝ)
          / ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ p.2 = (claimPQ_block_deletion_a (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp p.1 : ℝ) * (n : ℝ)
            / ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ p.2 - (claimPQ_block_deletion_a (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp p.1 : ℝ) * (n' : ℝ)
            / ((⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ p.2 := by
        rw [← hnτ, ← hnτ']; push_cast; ring
      rw [e]
      refine (claim_block_deletion_dist1_sub _ _).trans ?_
      rw [hη]; linarith
  have hfin := Finset.card_le_card hsub
  have hbu := Finset.card_biUnion_le (s := I) (t := Arc)
  have hsum : (∑ q ∈ I, ((Arc q).card : ℝ)) ≤ I.card * (C * ((b : ℝ) ^ ν) ^ (-c) * (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hArcC
  have hX0 : 0 ≤ C * ((b : ℝ) ^ ν) ^ (-c) * (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y := by positivity
  calc _ ≤ ((I.biUnion Arc).card : ℝ) := by exact_mod_cast hfin
    _ ≤ ∑ q ∈ I, ((Arc q).card : ℝ) := by exact_mod_cast hbu
    _ ≤ I.card * (C * ((b : ℝ) ^ ν) ^ (-c) * (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y) := hsum
    _ ≤ ((2 ^ Nmax * E0 * 2 ^ Kmax : ℕ) : ℝ) * (C * ((b : ℝ) ^ ν) ^ (-c) * (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).Y) :=
        mul_le_mul_of_nonneg_right hcardI hX0
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
/-- **PROVED**: `BDeletePQU` (proof of `claimPQ_block_deletion_delete`, savings before `P`). -/
theorem bDeletePQU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (γ : ℝ) (D : ℕ) (u : ℝ)
    (hu : 0 < u) : BDeletePQU b d γ D u := by
  refine pregimeQU_mono (pregimeQU_and (bGuardPQU_holds b hb d hd γ D u hu)
    (bBmemPQU_holds b hb d hd u hu)) ?_
  rintro pr ⟨⟨ℓ0, hℓ0, HG⟩, hBm⟩
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨c, hc, HG0⟩ := HG ℓ hℓ hℓ' Nmax ρ hρ hρ'
  refine ⟨c, hc, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν0, HG'⟩ := HG0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νB, HB'⟩ := hBm P hPd hlead CP hCP ν1 bands hbands ℓ hℓ
  refine ⟨2 * C, by positivity, max ν0 νB, ?_⟩
  intro ν hν K hK N hN sp hp τ hτ τ' hτ'
  have hbad := HG' ν (le_trans (le_max_left _ _) hν) K hK N hN sp hp
    τ hτ τ' hτ'
  have hBmem := (HB' ν (le_trans (le_max_right _ _) hν) K hK).2
  have hbct : 2 ≤ (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx).b := hb
  have hφn : ∀ p z, ‖claimPQ_block_deletion_phi (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp γ ℓ p z‖ = 1 :=
    fun p z => by simp only [claimPQ_block_deletion_phi, GCSAux.norm_cpow, H4.norm_e]
  have hsplit := claimPQ_block_deletion_F0_eq (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) hbct sp γ ℓ
  have hF0n : ∀ z, ‖claimPQ_block_deletion_F0 (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp γ z‖ ≤ 1 :=
    fun z => by rw [hsplit, norm_prod]; exact le_of_eq (Finset.prod_eq_one fun p _ => hφn p z)
  have hgn : ∀ z, ‖claimPQ_block_deletion_g (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp γ ℓ z‖ ≤ 1 :=
    fun z => le_of_eq (hφn _ z)
  have key := claim_block_deletion_avg_close _ _ _
    (claim_block_deletion_cube_norm _ (τ - τ') _ hF0n) (claim_block_deletion_cube_norm _ (τ - τ') _ hgn)
    _ ?_ _ hbad (by positivity)
  · linarith
  intro y hyY hy
  have hfilt : ((Finset.univ : Finset (Fin N → Bool)) ×ˢ (IntQ.C2.endpts (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx)) ℓ).filter
      (fun p => p.1 = (fun _ => false) ∧ p.2 = (IntQ.C2.B (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx)))
        = {((fun _ => false), (IntQ.C2.B (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx)))} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨_, h1, h2⟩; exact Prod.ext h1 h2
    · rintro rfl; exact ⟨hBmem, rfl, rfl⟩
  rw [show claimPQ_block_deletion_F0 (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp γ = fun z => _ from
    funext hsplit, claim_block_deletion_cube_prod, ← Finset.prod_filter_mul_prod_filter_not _
    (fun p => p.1 = (fun _ => false) ∧ p.2 = (IntQ.C2.B (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx))), hfilt,
    Finset.prod_singleton]
  have hone : ∀ p ∈ ((Finset.univ : Finset (Fin N → Bool)) ×ˢ (IntQ.C2.endpts (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx)) ℓ).filter
      (fun p => ¬ (p.1 = (fun _ => false) ∧ p.2 = (IntQ.C2.B (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx)))),
      claim_block_deletion_cube _ (τ - τ')
        (claimPQ_block_deletion_phi (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) sp γ ℓ p) y = 1 := by
    intro p hpdel
    have hpdel' : p ∈ IntQ.block_deletion_del (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ := by
      unfold IntQ.block_deletion_del; convert hpdel
    have hmem : some p ∈ IntQ.block_deletion_steps (⟨b, P, (pwithCP pr CP).at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D := by
      unfold IntQ.block_deletion_steps
      exact List.mem_append_left _ (List.mem_map.2 ⟨p, Finset.mem_toList.2 hpdel', rfl⟩)
    obtain ⟨j, hj⟩ := List.mem_iff_get.1 hmem
    refine claim_block_deletion_cube_cancel _ (τ - τ') _ (hφn p) j y fun S hS => ?_
    by_contra hne
    exact hy (Finset.mem_filter.2 ⟨Finset.mem_range.2 hyY, p, hpdel', j, hj, S, hS, hne⟩)
  rw [Finset.prod_eq_one hone, mul_one]
  rfl

/-- **G2 pairs `d = 2`**: the uniform pair estimate from `Eq9PQU` and `BDensityPQU`. -/
theorem pairEst_quad_uniform_of_eq9_density (b : ℕ) (hb : 2 ≤ b)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (u : ℝ) (hu : 0 < u) (D : ℕ)
    (h9U : Eq9PQU b 2 u) (hDn : BDensityPQU b 2 D u) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff →
      PairEstC b P γ u D c :=
  pairEst_quad_uniform_of_open3 b hb γ hγ u hu D h9U
    (bDeletePQU_holds b hb 2 rfl γ D u hu) hDn

end

end H4.IntPQU

#print axioms H4.IntPQU.bBmemPQU_holds
#print axioms H4.IntPQU.bGuardArcPQU_holds
#print axioms H4.IntPQU.bGuardPQU_holds
#print axioms H4.IntPQU.bDeletePQU_holds
#print axioms H4.IntPQU.pairEst_quad_uniform_of_eq9_density
