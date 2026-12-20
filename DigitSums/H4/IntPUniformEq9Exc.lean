import Mathlib
import DigitSums.H4.IntPUniformEq9Path1
import DigitSums.H4.IntPUniformEq4
import DigitSums.H4.IntPC_eq5u

/-!
# G2 pairs, eq9 (thread peq9): the exceptional set (7) with savings before `P`

Ports of `claimP_eq5_mode` (`τ0 = m4/K_x`, `K_x` from `inverse_box 5 (3d) 2`), `claimP_eq5u_holds`
(`c1 = min(τ0/2, 1/20)` after `k`, before `η₁`; `k0` from `Cρ` of `eq4_countPU`, a function of `d`),
`claimP_eq9_transferM` (`c₂` of `StabilityPU`) and `claimP_eq9_excmass`
(`min(min c_tr (c5/2)) (θ_Y/4)`, `ℓ1 = 1/1000`, `η0 = min(η5, η6, c5/10)`), all before `P`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPU

open H4.Int H4.IntP

noncomputable section

set_option maxHeartbeats 4000000 in
/-- `claimP_eq5_mode` with `τ0` chosen before `P`. -/
theorem eq5_modePU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : 3 ≤ d) (u : ℝ) (hu : 0 < u) :
    ∃ τ0 : ℝ, 0 < τ0 ∧ ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
      ∀ pp : PPrm, HaightOK P.natDegree pp.m pp.E →
      (∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam P.natDegree ≤ pp.a0 s ∧ pp.a0 s ≤ 2 * lam P.natDegree) →
      1 ≤ pp.k → ∀ (bands : ℕ → ℕ → Bands) (ν1 : ℕ),
      (∀ ν, ν1 ≤ ν → ∀ K, Kok b u ν K → BandsOKP P (pp.at b ν K) ν (tv b ν K) (bands ν K)) →
      ∃ νm : ℕ, ∀ ν, νm ≤ ν → ∀ K, Kok b u ν K →
        ∀ n ∈ claimP_eq4_S (claimP_eq4_pc b P pp bands ν K)
            ⌊(claimP_eq4_pc b P pp bands ν K).Xr ^ (1 / 10 : ℝ)⌋₊,
        ∀ h < (claimP_eq4_pc b P pp bands ν K).H, ∀ i : Bool, ∀ v : ℤ, v ≠ 0 →
        (|v| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (0.01 : ℝ) →
        ‖∑ ξ ∈ claimP_eq4_Xi (claimP_eq4_pc b P pp bands ν K),
            ∑ M ∈ (claimP_eq4_pc b P pp bands ν K).base.Mset,
              Spec.e (claimP_eq4_Phi (claimP_eq4_pc b P pp bands ν K) n ξ M +
                claimP_eq5_psi (claimP_eq4_pc b P pp bands ν K) h i v ξ M)‖
          ≤ ((claimP_eq4_Xi (claimP_eq4_pc b P pp bands ν K)).card : ℝ) *
              (claimP_eq4_pc b P pp bands ν K).base.Mset.card * ((b : ℝ) ^ ν) ^ (-τ0) := by
  obtain ⟨C0, Kx, hC0, hKx, IB⟩ := inverse_box 5 (3 * d) 2 (by norm_num)
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd0
  have hμ : 0 < mu d := by unfold mu lam; split_ifs <;> positivity
  set m4 : ℝ := min (min (mu d) u) (1 / 100) / 4 with hm4
  have hm40 : 0 < m4 := by positivity
  refine ⟨m4 / Kx, by positivity, ?_⟩
  intro P hPd hlead
  subst hPd
  have hd : 3 ≤ P.natDegree := hd0
  intro pp hE ha hk bands ν1 hbands
  have hlead' : (0 : ℝ) < (P.leadingCoeff : ℝ) := by exact_mod_cast hlead
  obtain ⟨Cρ, hCρ, Hc⟩ := claimP_eq4_count b hb P hd u hu pp.m pp.E hE pp.a0 ha pp.CP
  obtain ⟨ν2, hcnt⟩ := Hc pp.k hk pp.η1 pp.χ ν1 bands hbands
  have hm1 : 1 ≤ pp.m := hE.1
  have hlam0 : 0 < lam P.natDegree := by unfold lam; positivity
  set Δ0 : ℝ := 2 * lam P.natDegree / (pp.m : ℝ) ^ pp.k with hΔ0def
  have hΔ0 : 0 < Δ0 := by
    have : (1 : ℝ) ≤ (pp.m : ℝ) := by exact_mod_cast hm1
    positivity
  have hΔpc : ∀ ν K, (claimP_eq4_pc b P pp bands ν K).base.Δ = Δ0 := fun ν K => rfl
  set A : ℕ := ⌈Cρ / (20 * Δ0)⌉₊ with hA
  have hcard : ∀ ν, ν2 ≤ ν → ∀ K, Kok b u ν K →
      (claimP_eq4_pc b P pp bands ν K).activeP.card ≤ A := by
    intro ν hν K hK
    have hsum := hcnt ν hν K hK
    set pc := claimP_eq4_pc b P pp bands ν K
    have hlow := Finset.card_nsmul_le_sum pc.activeP
      (fun τ => 10 * ((τ.1 : ℝ) + τ.2.1) * pc.base.Δ) (20 * Δ0) (fun τ hτ => by
        have := (pc.base.claim_eq4_mem_slots (Finset.mem_filter.mp hτ).1).1
        have h2 : (2 : ℝ) ≤ τ.1 := by exact_mod_cast this
        have h3 : (0 : ℝ) ≤ τ.2.1 := Nat.cast_nonneg _
        show 20 * Δ0 ≤ 10 * ((τ.1 : ℝ) + τ.2.1) * pc.base.Δ
        rw [hΔpc]; nlinarith)
    rw [nsmul_eq_mul] at hlow
    have hp : (1 / 10 : ℝ) ^ pp.k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hc : (pc.activeP.card : ℝ) ≤ Cρ / (20 * Δ0) := by
      rw [le_div_iff₀ (by positivity)]
      change (pc.activeP.card : ℝ) * (20 * Δ0) ≤ ∑ τ ∈ pc.activeP, 10 * ((τ.1 : ℝ) + τ.2.1) * pc.base.Δ at hlow
      have : ∑ τ ∈ pc.activeP, 10 * ((τ.1 : ℝ) + τ.2.1) * pc.base.Δ ≤ Cρ * (1 / 10 : ℝ) ^ pp.k := hsum
      nlinarith
    exact_mod_cast hc.trans (Nat.le_ceil _)
  set Cl : ℝ := 2 ^ P.natDegree * (P.leadingCoeff : ℝ)
  set Cm : ℝ := 2 ^ P.natDegree * P.natDegree * (P.leadingCoeff : ℝ)
  obtain ⟨νa, ha'⟩ := claim_eq4_eventually_large b hb (m4 / Kx) 2 (by positivity)
  obtain ⟨νb, hb'⟩ := claim_eq4_eventually_large b hb (3 * mu P.natDegree / 4) (2 * C0 + 3)
    (by positivity)
  obtain ⟨νe, he'⟩ := claim_eq4_eventually_large b hb (3 * u / 4) C0 (by positivity)
  obtain ⟨νw1, hw1⟩ := claim_eq4_eventually_large b hb (298 / 1000)
    (2 * ((A : ℝ) * b * Cl)) (by norm_num)
  obtain ⟨νw2, hw2⟩ := claim_eq4_eventually_large b hb (355 / 10000)
    (2 * C0 * ((b : ℝ) * Cm + (A : ℝ) * b * Cl)) (by norm_num)
  obtain ⟨νw3, hw3⟩ := claim_eq4_eventually_large b hb (4 / 100) (8 * C0 + 1) (by norm_num)
  refine ⟨max (max (max ν1 ν2) (max νa νb)) (max (max νe νw1) (max (max νw2 νw3) 1)),
    fun ν hν K hK => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hν
  have hν2 : ν2 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hν
  have hνa : νa ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hνb : νb ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hνe : νe ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))) hν
  have hνw1 : νw1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))) hν
  have hνw2 : νw2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) hν
  have hνw3 : νw3 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) hν
  have hνone : 1 ≤ ν := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  intro n hn h hh i v hv0 hv
  let pc := claimP_eq4_pc b P pp bands ν K
  have hK1 : 1 ≤ pc.K := Kok_one_le hb hu hK
  have hKu : pc.Xr ^ u ≤ pc.K := hK.1
  obtain ⟨ht0, ht2⟩ := tv_bounds hb hνone hK1 hK.2
  have hapc := ha (tv b ν K) ht0 ht2
  have hw3' : 8 * C0 < ((b : ℝ) ^ ν) ^ (4 / 100 : ℝ) := by linarith [hw3 ν hνw3]
  exact claimP_eq5_mode_pc pc hb hd hlead hK1 u hu hKu C0 Kx hC0 hKx IB hE hapc.1 hapc.2
    (hbands ν hν1 K hK) A (hcard ν hν2 K hK) (ha' ν hνa) (hb' ν hνb) (he' ν hνe) (hw1 ν hνw1)
    (hw2 ν hνw2) hw3' n hn h hh i v hv0 hv

set_option maxHeartbeats 4000000 in
/-- `claimP_eq5u_holds` (= `claimP_eq9_eq5u`), uniform form: `c₁ = min (τ₀/2) (1/20)` after `k`,
before `η₁, χ`; `k0` from `Cρ` of `eq4_countPU` (a function of `d`). -/
theorem eq9_eq5uPU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : 3 ≤ d) (u : ℝ) (hu : 0 < u) :
    ∀ m E, HaightOK d m E → ∀ (a0 : ℝ → ℝ) (c0 : ℝ) (l' : ℕ),
      (∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam d ≤ a0 s ∧ a0 s ≤ 2 * lam d ∧
        SepOKP d m E (a0 s) c0 l' s) → 0 < c0 →
      ∃ k0 : ℕ, ∀ k, k0 ≤ k → l' ≤ k → ∃ c1 : ℝ, 0 < c1 ∧
        ∃ η0 : ℝ, 0 < η0 ∧ ∀ η1 : ℝ, 0 < η1 → η1 < η0 → ∃ χ0 : ℝ, 0 < χ0 ∧ ∀ χ : ℝ, 0 < χ →
          χ < χ0 → ForPPU b d u ⟨m, E, a0, k, 0, η1, χ⟩ (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧
            ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ∀ h < (pcs ν K).H, ∀ v : ℤ, v ≠ 0 →
              (|v| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (0.01 : ℝ) →
              ‖∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox, ∑ x ∈ Finset.range (pcs ν K).xN,
                ∑ M ∈ (pcs ν K).base.Mset, ((pcs ν K).jw x M k1 k2 : ℂ) *
                  Spec.e (v * ((pcs ν K).base.q h M : ℝ) ^ 2 *
                    (((hasseDeriv 2 (derivative (Pk P (kOf k1 k2 false)))).eval (x : ℤ) : ℤ) : ℝ) /
                      (b : ℝ) ^ (pcs ν K).base.B)‖
                ≤ C * ((b : ℝ) ^ ν) ^ (-c1)) := by
  intro m E hE a0 c0 l' ha hc0
  have ha12 : ∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam d ≤ a0 s ∧ a0 s ≤ 2 * lam d :=
    fun s h0 h2 => ⟨(ha s h0 h2).1, (ha s h0 h2).2.1⟩
  obtain ⟨τ0, hτ0, Hmode⟩ := eq5_modePU b hb d hd0 u hu
  obtain ⟨Cρ, hCρ, Hcount⟩ := eq4_countPU b hb d hd0 u hu
  set ρ : ℝ := min (τ0 / 4) (1 / 80) with hρ
  have hρ0 : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρ1 : ρ ≤ τ0 / 4 := min_le_left _ _
  have hρ2 : ρ ≤ 1 / 80 := min_le_right _ _
  obtain ⟨k1, hk1⟩ := exists_pow_lt_of_lt_one (show 0 < ρ / (Cρ + 1) by positivity)
    (show (1 / 10 : ℝ) < 1 by norm_num)
  set c1 : ℝ := min (τ0 / 2) (1 / 20) with hc1
  refine ⟨max k1 1, fun k hk hl => ⟨c1, lt_min (by positivity) (by norm_num), 1, one_pos,
    fun η1 _ _ => ⟨1, one_pos, fun χ _ _ => ?_⟩⟩⟩
  intro P hPd hlead CP hCP
  subst hPd
  have hd : 3 ≤ P.natDegree := hd0
  show ForBandsP b P u ⟨m, E, a0, k, CP, η1, χ⟩ _
  intro ν1 bands hbands
  have hk1' : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hρk : Cρ * (1 / 10 : ℝ) ^ k ≤ ρ := by
    have h1 : (1 / 10 : ℝ) ^ k ≤ (1 / 10) ^ k1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_trans (le_max_left _ _) hk)
    have h2 : (1 / 10 : ℝ) ^ k1 * (Cρ + 1) < ρ := by
      rwa [lt_div_iff₀ (by positivity)] at hk1
    have h3 : (0 : ℝ) ≤ (1 / 10) ^ k := by positivity
    nlinarith
  set pp : PPrm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpp
  obtain ⟨ν2, hcnt⟩ := Hcount P rfl m E hE a0 ha12 CP k hk1' η1 χ ν1 bands hbands
  obtain ⟨νm, Hm⟩ := Hmode P rfl hlead pp hE ha12 hk1' bands ν1 hbands
  have hm1 : 1 ≤ m := hE.1
  have hlam0 : 0 < lam P.natDegree := by
    unfold lam; have : (3 : ℝ) ≤ P.natDegree := by exact_mod_cast hd
    positivity
  set Δ0 : ℝ := 2 * lam P.natDegree / (m : ℝ) ^ k with hΔ0def
  have hΔ0 : 0 < Δ0 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    positivity
  have hΔpc : ∀ ν K, (claimP_eq4_pc b P pp bands ν K).base.Δ = Δ0 := fun ν K => rfl
  set A : ℕ := ⌈Cρ / (20 * Δ0)⌉₊ with hA
  have hcard : ∀ ν, ν2 ≤ ν → ∀ K, Kok b u ν K →
      (claimP_eq4_pc b P pp bands ν K).activeP.card ≤ A := by
    intro ν hν K hK
    have hsum := hcnt ν hν K hK
    set pc := claimP_eq4_pc b P pp bands ν K
    have hlow := Finset.card_nsmul_le_sum pc.activeP
      (fun τ => 10 * ((τ.1 : ℝ) + τ.2.1) * pc.base.Δ) (20 * Δ0) (fun τ hτ => by
        have := (pc.base.claim_eq4_mem_slots (Finset.mem_filter.mp hτ).1).1
        have h2 : (2 : ℝ) ≤ τ.1 := by exact_mod_cast this
        have h3 : (0 : ℝ) ≤ τ.2.1 := Nat.cast_nonneg _
        show 20 * Δ0 ≤ 10 * ((τ.1 : ℝ) + τ.2.1) * pc.base.Δ
        rw [hΔpc]; nlinarith)
    rw [nsmul_eq_mul] at hlow
    have hp : (1 / 10 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hc : (pc.activeP.card : ℝ) ≤ Cρ / (20 * Δ0) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    exact_mod_cast hc.trans (Nat.le_ceil _)
  -- smallness of the tent widths
  set q : ℝ := (b : ℝ) ^ (-(20 * Δ0)) with hq
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by linarith) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb1 (by linarith)
  obtain ⟨ν5, hν5⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num) hq1
  refine ⟨1 + 2 * (A : ℝ), by positivity,
    max (max νm ν2) ν5, fun ν hν K hK h hh v hv0 hv => ?_⟩
  have hνm : νm ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hν2 : ν2 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hν5' : ν5 ≤ ν := le_trans (le_max_right _ _) hν
  set pc := claimP_eq4_pc b P pp bands ν K with hpc
  have hbc : 2 ≤ pc.b := hb
  have hY1 : 1 ≤ pc.Xr := pc.base.claim_eq4_Xr_ge_one hbc
  have hY0 : 0 < pc.Xr := by linarith
  have hσ : ∀ τ : pc.activeP, claimP_eq4_sg pc 1 τ ≤ 1 / 2 := by
    intro τ
    have h2 : (2 : ℝ) ≤ τ.1.1 := by
      exact_mod_cast (pc.base.claim_eq4_mem_slots (Finset.mem_filter.mp τ.2).1).1
    have h3 : (0 : ℝ) ≤ τ.1.2.1 := Nat.cast_nonneg _
    have hle : pc.base.sig τ.1 ≤ pc.Xr ^ (-(20 * Δ0)) := by
      unfold Ctx.sig
      apply Real.rpow_le_rpow_of_exponent_le hY1
      rw [hΔpc]; nlinarith
    have hXq : pc.Xr ^ (-(20 * Δ0)) = q ^ ν := by
      show ((b : ℝ) ^ ν) ^ (-(20 * Δ0)) = _
      rw [hq, ← Real.rpow_natCast ((b : ℝ) ^ _), ← Real.rpow_natCast (b : ℝ) ν,
        ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith), mul_comm]
    have hqν : q ^ ν ≤ q ^ ν5 := pow_le_pow_of_le_one hq0 hq1.le hν5'
    show 1 * pc.base.sig τ.1 ≤ 1 / 2
    linarith
  have hσ0 : ∀ τ, 0 < claimP_eq4_sg pc 1 τ := claimP_eq4_sg_pos pc hbc 1 one_pos
  have hM := pc.base.claim_eq4_Mset_nonempty hbc
  have hX : 0 < pc.xN := by
    unfold PCtx.xN PCtx.Xn; have : 0 < b ^ ν := pow_pos (by omega) _
    show 0 < 4 * b * b ^ ν
    positivity
  have hK0 : 0 < pc.K := Kok_one_le hb hu hK
  set N : ℕ := ⌊pc.Xr ^ (1 / 10 : ℝ)⌋₊ with hN
  set θ : ℝ := pc.Xr ^ (-τ0) with hθ
  have hcore := claimP_eq5_core pc hbc hσ N hM hX hK0 θ (Real.rpow_nonneg hY0.le _)
    (claimP_eq5_psi pc h false v) (fun n hn => Hm ν hνm K hK n hn h hh false v hv0 hv)
  refine le_trans (le_of_eq ?_) (hcore.trans ?_)
  · rfl
  have hmass0 : 0 ≤ claimP_eq4_mass (claimP_eq4_sg pc 1) :=
    Finset.prod_nonneg fun τ _ => (inv_pos.mpr (hσ0 τ)).le
  have hmass : claimP_eq4_mass (claimP_eq4_sg pc 1) ≤ pc.Xr ^ ρ := by
    refine (claimP_eq4_mass_le pc hbc 1 le_rfl).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le hY1
    exact (hcnt ν hν2 K hK).trans hρk
  have hε0 : 0 ≤ claimP_eq4_mass (claimP_eq4_sg pc 1) - claimP_eq4_tmass (claimP_eq4_sg pc 1) N := by
    linarith [claimP_eq4_tmass_le _ hσ0 hσ N]
  have hε : claimP_eq4_mass (claimP_eq4_sg pc 1) - claimP_eq4_tmass (claimP_eq4_sg pc 1) N
      ≤ (A : ℝ) * claimP_eq4_mass (claimP_eq4_sg pc 1) ^ 3 / ((N : ℝ) + 1) := by
    refine (claimP_eq4_eps_le _ hσ0 hσ N).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [Fintype.card_coe]
    exact_mod_cast hcard ν hν2 K hK
  have hNb : pc.Xr ^ (1 / 10 : ℝ) ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  exact claimP_eq5_final_arith pc.Xr _ _ θ A ((N : ℝ) + 1) ρ τ0 c1
    hY1 hmass0 hmass hε0 hε (by positivity) hNb rfl
    (by have := min_le_left (τ0 / 2) (1 / 20); linarith)
    (by have := min_le_right (τ0 / 2) (1 / 20); linarith)

/-- `claimP_eq9_transferM`, uniform form: the saving `c₂` of `StabilityPU` before `P`. -/
theorem eq9_transferMPU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : 3 ≤ d) (u : ℝ) (hu : 0 < u) :
    PRegimeU d (fun pp => ∃ c : ℝ, 0 < c ∧ ForPPU b d u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ∀ F : ℕ → ℕ → ℤ → ℕ → Prop,
        ∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox, ∑ x ∈ (pcs ν K).xret,
          ∑ M ∈ (pcs ν K).base.Mset, ∑ uu ∈ (pcs ν K).base.ubox,
            (if F k1 k2 ((x : ℤ) + ∑ h : Fin (pcs ν K).H, (pcs ν K).base.q h M * (uu h : ℤ)) M
              then 0 else (pcs ν K).jw x M k1 k2 *
                ∏ h : Fin (pcs ν K).H, (((pcs ν K).base.R h : ℝ))⁻¹) ≤
          (∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox, ∑ x ∈ Finset.range (pcs ν K).xN,
            ∑ M ∈ (pcs ν K).base.Mset,
              (if F k1 k2 (x : ℤ) M then 0 else (pcs ν K).jw x M k1 k2)) +
            C * (pcs ν K).Xr ^ (-c))) := by
  refine pregimeU_mono (pregimeU_and (eq9_basic3PU d hd0)
    (stabilityPU_holds b hb d hd0 u hu)) ?_
  rintro pp ⟨⟨hη, hηΔ, -, hχ, hχ1⟩, ⟨c2, hc2, hst⟩⟩
  refine ⟨c2, hc2, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C2, hC2, ν2, H2⟩ := hst P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  exact ⟨C2, hC2, ν2, fun ν hν K hK F =>
    claimP_eq9_transferM_ct ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ hb hη hηΔ hχ hχ1
      c2 C2 hC2 (H2 ν hν K hK) F⟩

set_option maxHeartbeats 4000000 in
/-- `claimP_eq9_excmass`, uniform form: `θ`, `ℓ1` (and `η0 = min(η5, η6, c5/10)`) before `P`. -/
theorem eq9_excmassPU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : 3 ≤ d) (u : ℝ) (hu : 0 < u) :
    PRegimeU d (fun pp => ∃ θ : ℝ, 0 < θ ∧ ∃ ℓ1 : ℝ, 0 < ℓ1 ∧
      ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ1 → ForPPU b d u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧
        ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ (hh : Fin (pcs ν K).base.H) (l m : ℤ), 1 ≤ |l| → |l| ≤ ((pcs ν K).L ℓ : ℤ) ^ 100 →
        m ≠ 0 → (|m| : ℝ) ≤ ((pcs ν K).base.Y : ℝ) ^ (0.001 : ℝ) →
        ∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox, ∑ x ∈ (pcs ν K).xret,
          ∑ M ∈ (pcs ν K).base.Mset, ∑ uu ∈ (pcs ν K).base.ubox,
            (if claimP_eq9_exc (pcs ν K) hh M (kOf k1 k2 false)
                ((x : ℤ) + ∑ h : Fin (pcs ν K).base.H, (pcs ν K).base.q h M * (uu h : ℤ)) (m * l)
              then (pcs ν K).jw x M k1 k2 * ∏ h : Fin (pcs ν K).H, (((pcs ν K).base.R h : ℝ))⁻¹
              else 0) ≤
          C * (pcs ν K).Xr ^ (-θ))) := by
  intro mm E hE a0 c0 l' ha hc0
  obtain ⟨kA, HkA⟩ := eq9_eq5uPU b hb d hd0 u hu mm E hE a0 c0 l' ha hc0
  obtain ⟨kB, HkB⟩ := pregimeU_and (eq9_basic2PU d)
    (pregimeU_and (eq9_transferMPU b hb d hd0 u hu)
      (pregimeU_and (massPU_holds b hb d hd0 u hu) (lGrowthPU_holds b hb d hd0 u hu)))
    mm E hE a0 c0 l' ha hc0
  refine ⟨max kA kB, fun k hk hl => ?_⟩
  obtain ⟨c5, hc5, η5, hη5, H5⟩ := HkA k (le_of_max_le_left hk) hl
  obtain ⟨η6, hη6, H6⟩ := HkB k (le_of_max_le_right hk) hl
  refine ⟨min (min η5 η6) (c5 / 10), lt_min (lt_min hη5 hη6) (by positivity), fun η1 h1 h2 => ?_⟩
  obtain ⟨χ5, hχ5, G5⟩ := H5 η1 h1 (lt_of_lt_of_le h2 (le_trans (min_le_left _ _) (min_le_left _ _)))
  obtain ⟨χ6, hχ6, G6⟩ := H6 η1 h1
    (lt_of_lt_of_le h2 (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hηc : η1 < c5 / 10 := lt_of_lt_of_le h2 (min_le_right _ _)
  refine ⟨min χ5 χ6, lt_min hχ5 hχ6, fun χ hχ hχ' => ?_⟩
  have g5 := G5 χ hχ (lt_of_lt_of_le hχ' (min_le_left _ _))
  obtain ⟨⟨hη, hη', hχp, hχ1⟩, ⟨ctr, hctr, htr⟩, ⟨cm, hcm, hms⟩, hLg⟩ :=
    G6 χ hχ (lt_of_lt_of_le hχ' (min_le_right _ _))
  obtain ⟨θY, hθY, HY'⟩ := hLg 1 one_pos
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb (θY / 4) (by positivity) 16
  refine ⟨min (min ctr (c5 / 2)) (θY / 4), lt_min (lt_min hctr (by positivity)) (by positivity),
    1 / 1000, by norm_num, fun ℓ hℓ hℓ' => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C5, hC5, ν5, H5'⟩ := g5 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Ctr, hCtr, νt, Ht⟩ := htr P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cm, hCm, νm, Hm⟩ := hms P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νY, HY⟩ := HY' P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  have hd : 3 ≤ P.natDegree := hd0
  refine ⟨Ctr + 64 * (1 + Cm) + 4 * C5, by positivity,
    max (max (max νt νm) (max νY ν5)) (max n2 1), fun ν hν K hK => ?_⟩
  beta_reduce
  set pp : PPrm := ⟨mm, E, a0, k, 0, η1, χ⟩ with hpp
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  intro hh l m hl1 hl2 hm hmY
  have hνt : νt ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hν
  have hνm : νm ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hν
  have hνY : νY ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hν5 : ν5 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hn2' : n2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν1 : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1' : (1 : ℝ) < X := one_lt_pow₀ hb1 (by omega)
  have hX1 : (1 : ℝ) ≤ X := hX1'.le
  have hX0 : (0 : ℝ) < X := by linarith
  have hrp : ∀ e1 e2 : ℝ, e1 ≤ e2 → X ^ e1 ≤ X ^ e2 := fun e1 e2 he =>
    Real.rpow_le_rpow_of_exponent_le hX1 he
  have hY : X ^ θY ≤ (pc.base.Y : ℝ) := by
    have h1 : X ^ θY ≤ (pc.base.L 1 : ℝ) := HY ν hνY K hK
    have h2 := claim_eq9_L_le_Y pc.base hb
    have h3 : 1 < X ^ θY := Real.one_lt_rpow hX1' hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (pc.base.Y : ℝ) < X ^ θY := max_lt h3 hlt
    have : (pc.base.L 1 : ℝ) ≤ max 1 (pc.base.Y : ℝ) := h2
    linarith
  have hηH1 : pc.base.η pc.base.H ≤ η1 := by
    show χ ^ (2 * pc.base.H) * η1 ≤ η1
    have : χ ^ (2 * pc.base.H) ≤ 1 := pow_le_one₀ hχ.le hχ1
    nlinarith
  have hθη : θY ≤ pc.base.η hh := by
    have hηH : pc.base.η pc.base.H ≤ pc.base.η hh := by
      show χ ^ (2 * pc.base.H) * η1 ≤ χ ^ (2 * (hh : ℕ)) * η1
      have : χ ^ (2 * pc.base.H) ≤ χ ^ (2 * (hh : ℕ)) :=
        pow_le_pow_of_le_one hχ.le hχ1 (by
          have h2 : (hh : ℕ) < pc.bd.H := hh.2
          show 2 * (hh : ℕ) ≤ 2 * pc.bd.H; omega)
      exact mul_le_mul_of_nonneg_right this hη.le
    have hYle : (pc.base.Y : ℝ) ≤ X ^ pc.base.η pc.base.H := by
      show ((⌊X ^ pc.base.η pc.base.H⌋₊ : ℕ) : ℝ) ≤ X ^ pc.base.η pc.base.H
      exact Nat.floor_le (by positivity)
    have : X ^ θY ≤ X ^ pc.base.η pc.base.H := hY.trans hYle
    have := (Real.rpow_le_rpow_left_iff hX1').1 this
    linarith
  set η := pc.base.η hh with hηdef
  have hη1' : η ≤ η1 := by
    show χ ^ (2 * (hh : ℕ)) * η1 ≤ η1
    have : χ ^ (2 * (hh : ℕ)) ≤ 1 := pow_le_one₀ hχ.le hχ1
    nlinarith
  set Gn := pc.base.G hh with hGn
  have hGX : X ^ (θY / 4) ≤ (Gn : ℝ) := by
    have e1 : X ^ (θY / 2) ≤ X ^ (η / 2) := hrp _ _ (by linarith)
    have e2 : X ^ (η / 2) - 1 < (Gn : ℝ) := Nat.sub_one_lt_floor _
    have e3 : X ^ (θY / 2) = X ^ (θY / 4) * X ^ (θY / 4) := by rw [← Real.rpow_add hX0]; ring_nf
    have e4 := H2 ν hn2'
    nlinarith
  have hG16 : (16 : ℝ) ≤ Gn := (H2 ν hn2').trans hGX
  have hGpos : (0 : ℝ) < Gn := by linarith
  have hGup : (Gn : ℝ) ≤ X ^ (η / 2) := by
    show ((⌊X ^ (pc.base.η hh / 2)⌋₊ : ℕ) : ℝ) ≤ X ^ (η / 2)
    exact Nat.floor_le (by positivity)
  set kk : ℤ := m * l with hkk
  set δ : ℝ := (Gn : ℝ) ^ (-(1.9 : ℝ)) with hδdef
  set V : ℕ := ⌊(Gn : ℝ) ^ (0.05 : ℝ)⌋₊ with hV
  set θv : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun v k1 k2 x M => v * kk * (pc.base.q hh M : ℝ) ^ 2 *
    (((hasseDeriv 2 (derivative (Pk P (kOf k1 k2 false)))).eval (x : ℤ) : ℤ) : ℝ) /
      (pc.b : ℝ) ^ pc.base.B with hθv
  have hjw0 : ∀ (x : ℤ) M k1 k2, 0 ≤ pc.jw x M k1 k2 := fun x M k1 k2 => pc.jw_nonneg x M k1 k2
  -- step 1: transfer
  have ht := Ht ν hνt K hK (fun k1 k2 z M => ¬ claimP_eq9_exc pc hh M (kOf k1 k2 false) z kk)
  simp only [ite_not] at ht
  -- step 2: union over v
  have hunion : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset,
      (if claimP_eq9_exc pc hh M (kOf k1 k2 false) (x : ℤ) kk then pc.jw x M k1 k2 else 0) ≤
      ∑ v ∈ Finset.Icc 1 V, ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        ∑ M ∈ pc.base.Mset, (if dist1 (θv v k1 k2 x M) ≤ δ then pc.jw x M k1 k2 else 0) := by
    rw [← claimP_eq9_swap5]
    refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ =>
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => ?_
    have hnn : ∀ v ∈ Finset.Icc 1 V,
        0 ≤ (if dist1 (θv v k1 k2 x M) ≤ δ then pc.jw x M k1 k2 else 0) :=
      fun v _ => by split_ifs <;> [exact hjw0 _ _ _ _; exact le_rfl]
    split_ifs with hex
    · obtain ⟨v, hv1, hvG, hdv⟩ := hex
      have hvV : v ∈ Finset.Icc 1 V := Finset.mem_Icc.2 ⟨hv1, Nat.le_floor hvG⟩
      refine le_trans ?_ (Finset.single_le_sum hnn hvV)
      have : dist1 (θv v k1 k2 x M) ≤ δ := by simpa [hθv] using hdv
      rw [if_pos this]
    · exact Finset.sum_nonneg hnn
  -- the mass
  have hW : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset,
      pc.jw x M k1 k2 ≤ 1 + Cm := by
    have hm1 : |∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 - 1| ≤ Cm * X ^ (-cm) := (Hm ν hνm K hK).1
    have hXc : X ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have := le_abs_self (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 - 1)
    have : Cm * X ^ (-cm) ≤ Cm := mul_le_of_le_one_right hCm hXc
    linarith
  -- size of the multipliers
  have hk : (|kk| : ℝ) ≤ X ^ (0.101 * η1) := by
    have hYa : (pc.base.Y : ℝ) ≤ X ^ η1 := by
      have : (pc.base.Y : ℝ) ≤ X ^ pc.base.η pc.base.H := by
        show ((⌊X ^ pc.base.η pc.base.H⌋₊ : ℕ) : ℝ) ≤ X ^ pc.base.η pc.base.H
        exact Nat.floor_le (by positivity)
      exact this.trans (hrp _ _ hηH1)
    have hm' : (|m| : ℝ) ≤ X ^ (0.001 * η1) := by
      refine hmY.trans ?_
      calc ((pc.base.Y : ℝ)) ^ (0.001 : ℝ) ≤ (X ^ η1) ^ (0.001 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hYa (by norm_num)
        _ = X ^ (0.001 * η1) := by rw [← Real.rpow_mul hX0.le]; ring_nf
    have hL := claim_eq9_L_le pc.base hb ℓ hℓ.le hη hχp hχ1
    have hl' : (|l| : ℝ) ≤ X ^ (0.1 * η1) := by
      have h1 : (|l| : ℝ) ≤ ((pc.base.L ℓ : ℝ)) ^ 100 := by
        have : ((|l| : ℤ) : ℝ) ≤ (((pc.base.L ℓ : ℤ) ^ 100 : ℤ) : ℝ) := by exact_mod_cast hl2
        push_cast at this; exact this
      refine h1.trans ?_
      calc ((pc.base.L ℓ : ℝ)) ^ 100 ≤ (X ^ (ℓ * η1)) ^ (100 : ℕ) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hL 100
        _ = X ^ (ℓ * η1 * 100) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_cast
        _ ≤ X ^ (0.1 * η1) := hrp _ _ (by
            have := mul_le_mul_of_nonneg_right hℓ'.le hη.le; linarith)
    rw [hkk]; push_cast
    rw [abs_mul]
    calc |(m : ℝ)| * |(l : ℝ)| ≤ X ^ (0.001 * η1) * X ^ (0.1 * η1) :=
          mul_le_mul hm' hl' (abs_nonneg _) (by positivity)
      _ = X ^ (0.101 * η1) := by rw [← Real.rpow_add hX0]; ring_nf
  -- step 3: the Fejér majorant for each v
  set H : ℕ := ⌊(Gn : ℝ) ^ (1.9 : ℝ) / 16⌋₊ with hHdef
  have hG1 : (1 : ℝ) ≤ Gn := by linarith
  have hG19 : (Gn : ℝ) ≤ (Gn : ℝ) ^ (1.9 : ℝ) := by
    calc (Gn : ℝ) = (Gn : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hG1 (by norm_num)
  have hGp : 0 < (Gn : ℝ) ^ (1.9 : ℝ) := by positivity
  have hHlt : (Gn : ℝ) ^ (1.9 : ℝ) / 16 < H + 1 := Nat.lt_floor_add_one _
  have hHle : (H : ℝ) ≤ (Gn : ℝ) ^ (1.9 : ℝ) / 16 := Nat.floor_le (by positivity)
  have hδinv : δ = ((Gn : ℝ) ^ (1.9 : ℝ))⁻¹ := by rw [hδdef, Real.rpow_neg hGpos.le]
  have hδH : δ ≤ 1 / (8 * ((H : ℝ) + 1)) := by
    rw [hδinv, inv_eq_one_div, div_le_div_iff₀ hGp (by positivity)]
    linarith
  have hstep3 : ∀ v ∈ Finset.Icc 1 V, ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
      ∑ x ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset,
      (if dist1 (θv v k1 k2 x M) ≤ δ then pc.jw x M k1 k2 else 0) ≤
      64 * (1 + Cm) * δ + 4 * (C5 * X ^ (-c5)) := by
    intro v hv
    have hv1 : 1 ≤ v := (Finset.mem_Icc.1 hv).1
    have hvV : v ≤ V := (Finset.mem_Icc.1 hv).2
    set S := pc.kbox ×ˢ (pc.kbox ×ˢ (Finset.range pc.xN ×ˢ pc.base.Mset)) with hS
    have hε : ∀ r : ℤ, r ≠ 0 → |r| ≤ H →
        ‖∑ p ∈ S, ((pc.jw p.2.2.1 p.2.2.2 p.1 p.2.1 : ℝ) : ℂ) *
          DigitSums.ErdosTuran.e (r * θv v p.1 p.2.1 p.2.2.1 p.2.2.2)‖ ≤ C5 * X ^ (-c5) := by
      intro r hr hrH
      have hl0 : l ≠ 0 := by rintro rfl; simp at hl1
      have hne : r * (v : ℤ) * kk ≠ 0 :=
        mul_ne_zero (mul_ne_zero hr (by exact_mod_cast (by omega : v ≠ 0)))
          (mul_ne_zero hm hl0)
      have hsz : |(((r * (v : ℤ) * kk : ℤ)) : ℝ)| ≤ X ^ (0.01 : ℝ) := by
        have hr' : (|r| : ℝ) ≤ (Gn : ℝ) ^ (1.9 : ℝ) := by
          have : (|r| : ℝ) ≤ (H : ℝ) := by exact_mod_cast hrH
          linarith
        have hv' : (v : ℝ) ≤ (Gn : ℝ) ^ (0.05 : ℝ) := by
          have : (v : ℝ) ≤ (V : ℝ) := by exact_mod_cast hvV
          exact this.trans (Nat.floor_le (by positivity))
        have hG195 : (Gn : ℝ) ^ (1.9 : ℝ) * (Gn : ℝ) ^ (0.05 : ℝ) ≤ X ^ (0.975 * η1) := by
          rw [← Real.rpow_add hGpos]
          calc (Gn : ℝ) ^ ((1.9 : ℝ) + 0.05) ≤ (X ^ (η / 2)) ^ ((1.9 : ℝ) + 0.05) :=
                Real.rpow_le_rpow hGpos.le hGup (by norm_num)
            _ = X ^ (0.975 * η) := by rw [← Real.rpow_mul hX0.le]; ring_nf
            _ ≤ X ^ (0.975 * η1) := hrp _ _ (by linarith)
        have e : |(((r * (v : ℤ) * kk : ℤ)) : ℝ)| = |(r : ℝ)| * (v : ℝ) * |(kk : ℝ)| := by
          push_cast; rw [abs_mul, abs_mul, Nat.abs_cast]
        rw [e]
        calc |(r : ℝ)| * (v : ℝ) * |(kk : ℝ)| ≤ (Gn : ℝ) ^ (1.9 : ℝ) * (Gn : ℝ) ^ (0.05 : ℝ) *
              X ^ (0.101 * η1) :=
            mul_le_mul (mul_le_mul hr' hv' (Nat.cast_nonneg _) (by positivity)) hk (abs_nonneg _)
              (by positivity)
          _ ≤ X ^ (0.975 * η1) * X ^ (0.101 * η1) :=
              mul_le_mul_of_nonneg_right hG195 (by positivity)
          _ = X ^ (1.076 * η1) := by rw [← Real.rpow_add hX0]; ring_nf
          _ ≤ X ^ (0.01 : ℝ) := hrp _ _ (by linarith)
      have h5 := H5' ν hν5 K hK (hh : ℕ) hh.2 (r * (v : ℤ) * kk) hne hsz
      refine le_of_eq_of_le ?_ h5
      beta_reduce
      rw [hS]
      simp only [Finset.sum_product]
      refine congrArg norm (Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ =>
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => ?_)
      have harg : (r : ℝ) * θv v k1 k2 x M = ((r * (v : ℤ) * kk : ℤ) : ℝ) *
          (pc.base.q hh M : ℝ) ^ 2 *
          (((hasseDeriv 2 (derivative (Pk P (kOf k1 k2 false)))).eval (x : ℤ) : ℤ) : ℝ) /
            (b : ℝ) ^ pc.base.B := by
        simp only [hθv]; push_cast; ring
      (rw [← H4.pac_e_eq, harg]) <;> rfl
    have hfej := claim_eq9_fejer S (fun p => pc.jw p.2.2.1 p.2.2.2 p.1 p.2.1)
      (fun p => hjw0 _ _ _ _) (fun p => θv v p.1 p.2.1 p.2.2.1 p.2.2.2) H δ hδH
      (C5 * X ^ (-c5)) (by positivity) hε
    have hlhs : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset,
        (if dist1 (θv v k1 k2 x M) ≤ δ then pc.jw x M k1 k2 else 0) =
        ∑ p ∈ S, (if δ < dist1 (θv v p.1 p.2.1 p.2.2.1 p.2.2.2) then 0
          else pc.jw p.2.2.1 p.2.2.2 p.1 p.2.1) := by
      rw [hS]
      simp only [Finset.sum_product]
      refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ =>
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => ?_
      by_cases hd : dist1 (θv v k1 k2 x M) ≤ δ
      · rw [if_pos hd, if_neg (not_lt.2 hd)]
      · rw [if_neg hd, if_pos (lt_of_not_ge hd)]
    have hWS : ∑ p ∈ S, pc.jw p.2.2.1 p.2.2.2 p.1 p.2.1 ≤ 1 + Cm := by
      rw [hS]
      simp only [Finset.sum_product]
      exact hW
    have hWS0 : 0 ≤ ∑ p ∈ S, pc.jw p.2.2.1 p.2.2.2 p.1 p.2.1 :=
      Finset.sum_nonneg fun p _ => hjw0 _ _ _ _
    rw [hlhs]
    refine hfej.trans ?_
    have hH1 : (0 : ℝ) < (H : ℝ) + 1 := by positivity
    have : 4 * (∑ p ∈ S, pc.jw p.2.2.1 p.2.2.2 p.1 p.2.1) / ((H : ℝ) + 1) ≤
        64 * (1 + Cm) * δ := by
      rw [div_le_iff₀ hH1, hδinv]
      have h1 : 4 * (∑ p ∈ S, pc.jw p.2.2.1 p.2.2.2 p.1 p.2.1) ≤ 4 * (1 + Cm) := by linarith
      have h2 : 4 * (1 + Cm) = 64 * (1 + Cm) * ((Gn : ℝ) ^ (1.9 : ℝ))⁻¹ *
          ((Gn : ℝ) ^ (1.9 : ℝ) / 16) := by field_simp; ring
      have h3 : 64 * (1 + Cm) * ((Gn : ℝ) ^ (1.9 : ℝ))⁻¹ * ((Gn : ℝ) ^ (1.9 : ℝ) / 16) ≤
          64 * (1 + Cm) * ((Gn : ℝ) ^ (1.9 : ℝ))⁻¹ * ((H : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hHlt.le (by positivity)
      linarith
    linarith
  -- step 4: assemble
  have hsum4 : ∑ v ∈ Finset.Icc 1 V, ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
      ∑ x ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset,
      (if dist1 (θv v k1 k2 x M) ≤ δ then pc.jw x M k1 k2 else 0) ≤
      (Gn : ℝ) ^ (0.05 : ℝ) * (64 * (1 + Cm) * δ + 4 * (C5 * X ^ (-c5))) := by
    refine (Finset.sum_le_sum hstep3).trans ?_
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have : ((V + 1 - 1 : ℕ) : ℝ) ≤ (Gn : ℝ) ^ (0.05 : ℝ) := by
      rw [Nat.add_sub_cancel]; exact Nat.floor_le (by positivity)
    exact mul_le_mul_of_nonneg_right this (by rw [hδinv]; positivity)
  have hA : (Gn : ℝ) ^ (0.05 : ℝ) * δ ≤ X ^ (-(θY / 4)) := by
    rw [hδdef, ← Real.rpow_add hGpos]
    calc (Gn : ℝ) ^ ((0.05 : ℝ) + -(1.9 : ℝ)) ≤ (Gn : ℝ) ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hG1 (by norm_num)
      _ ≤ (X ^ (θY / 4)) ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hGX (by norm_num)
      _ = X ^ (-(θY / 4)) := by rw [← Real.rpow_mul hX0.le]; ring_nf
  have hB : (Gn : ℝ) ^ (0.05 : ℝ) * X ^ (-c5) ≤ X ^ (-(c5 / 2)) := by
    have : (Gn : ℝ) ^ (0.05 : ℝ) ≤ X ^ (0.025 * η1) := by
      calc (Gn : ℝ) ^ (0.05 : ℝ) ≤ (X ^ (η / 2)) ^ (0.05 : ℝ) :=
            Real.rpow_le_rpow hGpos.le hGup (by norm_num)
        _ = X ^ (0.025 * η) := by rw [← Real.rpow_mul hX0.le]; ring_nf
        _ ≤ X ^ (0.025 * η1) := hrp _ _ (by linarith)
    calc (Gn : ℝ) ^ (0.05 : ℝ) * X ^ (-c5) ≤ X ^ (0.025 * η1) * X ^ (-c5) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = X ^ (0.025 * η1 + -c5) := by rw [← Real.rpow_add hX0]
      _ ≤ X ^ (-(c5 / 2)) := hrp _ _ (by linarith)
  have hpow : ∀ e, min (min ctr (c5 / 2)) (θY / 4) ≤ e →
      X ^ (-e) ≤ X ^ (-min (min ctr (c5 / 2)) (θY / 4)) := fun e he => hrp _ _ (by linarith)
  have a1 := mul_le_mul_of_nonneg_left (hpow ctr (le_trans (min_le_left _ _) (min_le_left _ _))) hCtr
  have a2 := mul_le_mul_of_nonneg_left (hpow (θY / 4) (min_le_right _ _))
    (by positivity : (0 : ℝ) ≤ 64 * (1 + Cm))
  have a3 := mul_le_mul_of_nonneg_left (hpow (c5 / 2) (le_trans (min_le_left _ _) (min_le_right _ _)))
    (by positivity : (0 : ℝ) ≤ 4 * C5)
  have hht : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
      ∑ uu ∈ pc.base.ubox,
      (if claimP_eq9_exc pc hh M (kOf k1 k2 false)
          ((x : ℤ) + ∑ h : Fin pc.base.H, pc.base.q h M * (uu h : ℤ)) kk
        then pc.jw x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ else 0) ≤
      (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset,
        (if claimP_eq9_exc pc hh M (kOf k1 k2 false) (x : ℤ) kk then pc.jw x M k1 k2 else 0)) +
        Ctr * X ^ (-ctr) := ht
  refine hht.trans ?_
  have hC : (Gn : ℝ) ^ (0.05 : ℝ) * (64 * (1 + Cm) * δ + 4 * (C5 * X ^ (-c5))) =
      64 * (1 + Cm) * ((Gn : ℝ) ^ (0.05 : ℝ) * δ) +
        4 * C5 * ((Gn : ℝ) ^ (0.05 : ℝ) * X ^ (-c5)) := by
    ring
  have b1 := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 64 * (1 + Cm))
  have b2 := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 4 * C5)
  have := hunion.trans hsum4
  show _ ≤ (Ctr + 64 * (1 + Cm) + 4 * C5) * X ^ (-min (min ctr (c5 / 2)) (θY / 4))
  linarith

end

end H4.IntPU

#print axioms H4.IntPU.eq5_modePU
#print axioms H4.IntPU.eq9_eq5uPU
#print axioms H4.IntPU.eq9_transferMPU
#print axioms H4.IntPU.eq9_excmassPU
