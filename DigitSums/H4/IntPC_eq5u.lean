import Mathlib
import DigitSums.H4.IntPairSkeleton
import DigitSums.H4.IntPC_eq4
import DigitSums.H4.IntPC_eq5

/-!
# PR pair estimate (5), label 1, with `c₁` chosen before `η₁, χ` (Q8010b)

The proof of `claimP_eq5_holds` (IntPC_eq5.lean) takes `c₁ = min (τ₀/2) (1/20)`, where `τ₀`
comes from `claimP_eq5_mode` and depends only on `(b, P, u)`; this file restates it with `c₁`
fixed before `η₁, χ` (the form used by `claimP_eq9_eq5u`).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntP

open H4.Int

noncomputable section

/-- (5) for label 1 in the pair law, `c₁ = min (τ₀/2) (1/20)` chosen before `η₁, χ`. -/
theorem claimP_eq5u_holds (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ)
    (hu : 0 < u) :
    ∀ m E, HaightOK P.natDegree m E → ∀ (a0 : ℝ → ℝ) (c0 : ℝ) (l' : ℕ),
      (∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam P.natDegree ≤ a0 s ∧ a0 s ≤ 2 * lam P.natDegree ∧
        SepOKP P.natDegree m E (a0 s) c0 l' s) → 0 < c0 →
      ∀ CP, CPOKP b P CP → ∃ k0 : ℕ, ∀ k, k0 ≤ k → l' ≤ k → ∃ c1 : ℝ, 0 < c1 ∧
        ∃ η0 : ℝ, 0 < η0 ∧ ∀ η1 : ℝ, 0 < η1 → η1 < η0 → ∃ χ0 : ℝ, 0 < χ0 ∧ ∀ χ : ℝ, 0 < χ →
          χ < χ0 → ForBandsP b P u ⟨m, E, a0, k, CP, η1, χ⟩ (fun pcs => ∃ C : ℝ, 0 ≤ C ∧
            ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ∀ h < (pcs ν K).H, ∀ v : ℤ, v ≠ 0 →
              (|v| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (0.01 : ℝ) →
              ‖∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox, ∑ x ∈ Finset.range (pcs ν K).xN,
                ∑ M ∈ (pcs ν K).base.Mset, ((pcs ν K).jw x M k1 k2 : ℂ) *
                  Spec.e (v * ((pcs ν K).base.q h M : ℝ) ^ 2 *
                    (((hasseDeriv 2 (derivative (Pk P (kOf k1 k2 false)))).eval (x : ℤ) : ℤ) : ℝ) /
                      (b : ℝ) ^ (pcs ν K).base.B)‖
                ≤ C * ((b : ℝ) ^ ν) ^ (-c1)) := by
  intro m E hE a0 c0 l' ha hc0 CP hCP
  have ha12 : ∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam P.natDegree ≤ a0 s ∧ a0 s ≤ 2 * lam P.natDegree :=
    fun s h0 h2 => ⟨(ha s h0 h2).1, (ha s h0 h2).2.1⟩
  obtain ⟨τ0, hτ0, Hmode⟩ := claimP_eq5_mode b hb P hd hlead u hu
  obtain ⟨Cρ, hCρ, Hcount⟩ := claimP_eq4_count b hb P hd u hu m E hE a0 ha12 CP
  set ρ : ℝ := min (τ0 / 4) (1 / 80) with hρ
  have hρ0 : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρ1 : ρ ≤ τ0 / 4 := min_le_left _ _
  have hρ2 : ρ ≤ 1 / 80 := min_le_right _ _
  obtain ⟨k1, hk1⟩ := exists_pow_lt_of_lt_one (show 0 < ρ / (Cρ + 1) by positivity)
    (show (1 / 10 : ℝ) < 1 by norm_num)
  set c1 : ℝ := min (τ0 / 2) (1 / 20) with hc1
  refine ⟨max k1 1, fun k hk hl => ⟨c1, lt_min (by positivity) (by norm_num), 1, one_pos,
    fun η1 _ _ => ⟨1, one_pos, fun χ _ _ => ?_⟩⟩⟩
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
  obtain ⟨ν2, hcnt⟩ := Hcount k hk1' η1 χ ν1 bands hbands
  obtain ⟨νm, Hm⟩ := Hmode pp hE ha12 hk1' bands ν1 hbands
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

end

end H4.IntP
