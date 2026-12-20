import Mathlib
import DigitSums.H4.IntPQUniformEq4
import DigitSums.H4.IntPQC_stability

/-!
# G2 pairs `d = 2`: `claimPQ_stability` with the saving chosen before `P`

Port of `claimPQ_stability_of`: the saving is the constant `0.09` (the mass saving of `MassPQU`
enters only the constant); `Δ`, the band count and `C_P` enter constants and thresholds after `P`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPQU

open H4.Int H4.IntPQ H4.IntPU
open H4.IntP hiding claimP_eq4_Ico_sum claimP_eq4_R3 claimP_eq4_Xi claimP_eq4_e1 claimP_eq4_e2 claimP_eq4_e3 claimP_eq4_e4 claimP_eq4_hasse_eval claimP_eq4_kbox_card claimP_eq4_mono claimP_eq4_pc claimP_eq4_sum_pi5
open H4.IntQ (muQ BexQ)
noncomputable section

/-- `claimPQ_stability`, uniform form: the saving `c2` before `P`. -/
def StabilityPQU (b d : ℕ) (u : ℝ) : Prop :=
  PRegimeQU d (fun pp => ∃ c2 : ℝ, 0 < c2 ∧ ForPPU b d u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
      ∀ (uu : Fin (pcs ν K).H → ℕ → ℕ → ℕ → ℤ) (y : ℕ → ℕ → ℕ → ℤ),
        (∀ h M k1 k2, (|uu h M k1 k2| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((pcs ν K).base.Δ / 10)) →
        (∀ M k1 k2, (|y M k1 k2| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((pcs ν K).base.Δ / 10)) →
        ∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox,
          ∑ x ∈ Finset.Ico (-((pcs ν K).Xn : ℤ)) ((pcs ν K).xN + (pcs ν K).Xn),
            ∑ M ∈ Q2.Mset (pcs ν K),
              |Q2.Wext (pcs ν K) 1 (x + ∑ h : Fin (pcs ν K).H, (pcs ν K).base.q h M * uu h M k1 k2
                  + ((pcs ν K).base.Q : ℤ) * y M k1 k2) M k1 k2
                - Q2.Wext (pcs ν K) 1 x M k1 k2| / Q2.Z (pcs ν K) 1 /
                  (((pcs ν K).xN : ℝ) * (Q2.Mset (pcs ν K)).card * (K : ℝ) ^ 2)
          ≤ C * ((b : ℝ) ^ ν) ^ (-c2)))

set_option maxHeartbeats 4000000 in
/-- **PROVED**: `StabilityPQU` (proof of `claimPQ_stability_of`, saving `0.09` before `P`). -/
theorem stabilityPQU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : d = 2) (u : ℝ) (hu : 0 < u) :
    StabilityPQU b d u := by
  intro m E hE a0 c0 l' ha hc0
  obtain ⟨k0, hk⟩ := massPQU_holds b hb d hd0 u hu m E hE a0 c0 l' ha hc0
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk1 hk2
  refine ⟨η0, hη0, fun η1 h1 h2 => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 h1 h2
  refine ⟨χ0, hχ0, fun χ h3 h4 => ?_⟩
  obtain ⟨c, hc, F⟩ := G χ h3 h4
  refine ⟨0.09, by norm_num, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  have hd : P.natDegree = 2 := hd0
  obtain ⟨C, hC, ν0, Hm⟩ := F P rfl hlead CP hCP ν1 bands hbands
  dsimp only [pwithCP] at hbands Hm ⊢
  set pp : PPrm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpp
  have hm1 : 1 ≤ m := hE.1
  have hlam : lam P.natDegree = 1 / 2000 := by rw [hd]; unfold lam; norm_num
  have hmk1 : (1 : ℝ) ≤ (m : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hm1)
  set Δ : ℝ := 2 * lam P.natDegree / (m : ℝ) ^ k with hΔset
  have hΔ0 : 0 < Δ := by rw [hΔset, hlam]; positivity
  have hΔ1 : Δ ≤ 1 / 1000 := by
    rw [hΔset, hlam, div_le_iff₀ (by linarith)]; nlinarith
  refine ⟨(64 / Δ + 1) * (1 + C), by positivity,
    max ν0 (max ν1 (max CP 1)), fun ν hν K hK => ?_⟩
  beta_reduce at Hm ⊢
  have hν0 : ν0 ≤ ν := le_trans (le_max_left _ _) hν
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνCP : CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνone : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  set pc : PCtx := ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ with hpc
  intro uu y hu' hy'
  have hpcd : pc.P.natDegree = 2 := hd
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  obtain ⟨ht0, ht2⟩ := tv_bounds hb hνone hK1 hK.2
  have hB : BandsOKP P (pp.at b ν K) ν (tv b ν K) (bands ν K) := hbands ν hν1 K hK
  obtain ⟨ha1, ha2, -⟩ := ha (tv b ν K) ht0 ht2
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1 : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  have hXr : pc.base.Xr = X := rfl
  have hxN : (pc.xN : ℝ) = 4 * b * X := by
    show ((4 * b * b ^ ν : ℕ) : ℝ) = _; push_cast; rfl
  have hνR : (1 : ℝ) ≤ ν := by exact_mod_cast hνone
  have hΔeq : pc.base.Δ = Δ := rfl
  -- number of bands
  have hHb : (pc.base.H : ℝ) ≤ 32 / Δ := by
    have h0 := claimP_stability_H_bound P (pp.at b ν K) ν (tv b ν K) (bands ν K) hB
    have hCPR : (CP : ℝ) ≤ ν := by exact_mod_cast hνCP
    have hdR : (P.natDegree : ℝ) = 2 := by exact_mod_cast hd
    have hH0 : (0 : ℝ) ≤ pc.base.H := Nat.cast_nonneg _
    have htop : (topP P.natDegree ν (tv b ν K) CP : ℝ) ≤ 8 * ν := by
      unfold topP
      push_cast
      have hc := Nat.ceil_lt_add_one
        (show (0 : ℝ) ≤ (P.natDegree : ℝ) * (1 + tv b ν K) * ν by positivity)
      rw [hdR] at hc ⊢
      nlinarith
    have h3 : ((pc.base.H : ℝ) * Δ) * ν ≤ 32 * ν := by
      have : (pc.base.H : ℝ) * (Δ * ν / 4) ≤ 8 * ν := by
        have h0' : ((bands ν K).H : ℝ) * (Δ * ν / 4) ≤ (topP P.natDegree ν (tv b ν K) CP : ℝ) :=
          h0
        exact h0'.trans htop
      nlinarith
    rw [le_div_iff₀ hΔ0]
    exact le_of_mul_le_mul_right h3 (by linarith)
  -- valuations
  have hag : ∀ g : Fin pc.base.H, (b : ℝ) ^ (pc.base.bd.a g) ≤ X ^ (3 * lam P.natDegree) := by
    intro g
    have hl0 : 0 ≤ lam P.natDegree := by rw [hlam]; norm_num
    have ha0 : 0 ≤ a0 (tv b ν K) := le_trans hl0 ha1
    have := claimP_stability_a_le P (pp.at b ν K) ν (tv b ν K) (bands ν K) hB hE.2.1 hm1 ha0
      ha2 hl0 g g.2
    exact H4.Int.claim_stability_bpow_le pc.base hb _ _ this
  have hQ : (pc.base.Q : ℝ) ≤ X ^ (0.9 : ℝ) := by
    have hA : (pc.base.A : ℝ) ≤ 0.9 * pc.base.ν := Nat.floor_le (by positivity)
    have := H4.Int.claim_stability_bpow_le pc.base hb pc.base.A 0.9 hA
    have e : (pc.base.Q : ℝ) = (b : ℝ) ^ pc.base.A := by
      show ((b ^ pc.base.A : ℕ) : ℝ) = _; push_cast; rfl
    rw [e]; exact this
  -- shift bound
  have hS : ∀ k1 k2, ∀ M ∈ Q2.Mset pc,
      |(((∑ h : Fin pc.H, pc.base.q h M * uu h M k1 k2 + (pc.base.Q : ℤ) * y M k1 k2 : ℤ)) : ℝ)|
        ≤ (64 / Δ + 1) * X ^ (0.91 : ℝ) := by
    intro k1 k2 M hM
    have hMb : (M : ℝ) ≤ 2 * X ^ (0.05 : ℝ) := by
      have hM' := (Finset.mem_Icc.1 hM).2
      have h0 : (0 : ℝ) ≤ 2 * X ^ (0.05 : ℝ) := by positivity
      have : M ≤ ⌊2 * X ^ (0.05 : ℝ)⌋₊ := by
        have h := hM'; unfold muQ at h; exact h
      exact (Nat.le_floor_iff h0).1 this
    have hterm : ∀ g : Fin pc.H,
        |((pc.base.q g M : ℤ) : ℝ) * (uu g M k1 k2 : ℝ)| ≤ 2 * X ^ (0.91 : ℝ) := by
      intro g
      have eq : ((pc.base.q g M : ℤ) : ℝ) = (b : ℝ) ^ (pc.base.bd.a g) * M := by
        unfold H4.Int.Ctx.q; push_cast; rfl
      rw [abs_mul, eq, abs_of_nonneg (by positivity)]
      have hu1 : |(uu g M k1 k2 : ℝ)| ≤ X ^ (Δ / 10) := hu' g M k1 k2
      calc (b : ℝ) ^ (pc.base.bd.a g) * M * |(uu g M k1 k2 : ℝ)|
          ≤ X ^ (3 * lam P.natDegree) * (2 * X ^ (0.05 : ℝ)) * X ^ (Δ / 10) := by
            apply mul_le_mul (mul_le_mul (hag g) hMb (by positivity) (by positivity)) hu1
              (abs_nonneg _) (by positivity)
        _ = 2 * X ^ (3 * lam P.natDegree + 0.05 + Δ / 10) := by
            rw [Real.rpow_add hX0, Real.rpow_add hX0]; ring
        _ ≤ 2 * X ^ (0.91 : ℝ) := by
            gcongr
            rw [hlam]; linarith
    have hyb : |((pc.base.Q : ℤ) : ℝ) * (y M k1 k2 : ℝ)| ≤ X ^ (0.91 : ℝ) := by
      rw [abs_mul]
      have hy1 : |(y M k1 k2 : ℝ)| ≤ X ^ (Δ / 10) := hy' M k1 k2
      have e : ((pc.base.Q : ℤ) : ℝ) = (pc.base.Q : ℝ) := by push_cast; rfl
      rw [e, abs_of_nonneg (Nat.cast_nonneg _)]
      calc (pc.base.Q : ℝ) * |(y M k1 k2 : ℝ)| ≤ X ^ (0.9 : ℝ) * X ^ (Δ / 10) :=
            mul_le_mul hQ hy1 (abs_nonneg _) (by positivity)
        _ = X ^ ((0.9 : ℝ) + Δ / 10) := (Real.rpow_add hX0 _ _).symm
        _ ≤ X ^ (0.91 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    push_cast
    calc |∑ h : Fin pc.H, ((pc.base.q h M : ℤ) : ℝ) * (uu h M k1 k2 : ℝ)
            + ((pc.base.Q : ℤ) : ℝ) * (y M k1 k2 : ℝ)|
        ≤ |∑ h : Fin pc.H, ((pc.base.q h M : ℤ) : ℝ) * (uu h M k1 k2 : ℝ)|
            + |((pc.base.Q : ℤ) : ℝ) * (y M k1 k2 : ℝ)| := abs_add_le _ _
      _ ≤ ∑ h : Fin pc.H, |((pc.base.q h M : ℤ) : ℝ) * (uu h M k1 k2 : ℝ)| + X ^ (0.91 : ℝ) :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) hyb
      _ ≤ ∑ _h : Fin pc.H, 2 * X ^ (0.91 : ℝ) + X ^ (0.91 : ℝ) :=
          add_le_add (Finset.sum_le_sum fun g _ => hterm g) le_rfl
      _ = (2 * (pc.H : ℝ) + 1) * X ^ (0.91 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (64 / Δ + 1) * X ^ (0.91 : ℝ) := by
          have e : (64 : ℝ) / Δ = 2 * (32 / Δ) := by ring
          have hH' : (pc.H : ℝ) ≤ 32 / Δ := hHb
          have : 2 * (pc.H : ℝ) + 1 ≤ 64 / Δ + 1 := by rw [e]; linarith
          exact mul_le_mul_of_nonneg_right this (by positivity)
  -- mass
  set Dn : ℝ := (pc.xN : ℝ) * (Q2.Mset pc).card * (K : ℝ) ^ 2 with hDn
  set F : ℝ := ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ M ∈ Q2.Mset pc,
      Q2.W pc 1 0 M k1 k2 / Q2.Z pc 1 / Dn with hF
  have hmassM : F ≤ (1 + C) / (4 * b * X) := by
    obtain ⟨hm1', -⟩ := Hm ν hν0 K hK
    have hsum : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 = (4 * b * X) * F := by
      rw [hF, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k2 _ => ?_
      have hx : ∀ x ∈ Finset.range pc.xN, ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2
          = ∑ M ∈ Q2.Mset pc, Q2.W pc 1 0 M k1 k2 / Q2.Z pc 1 / Dn := by
        intro x hx
        refine Finset.sum_congr rfl fun M _ => ?_
        have hx' : 0 ≤ (x : ℤ) ∧ (x : ℤ) < (pc.xN : ℤ) := by
          rw [Finset.mem_range] at hx
          exact ⟨by positivity, by exact_mod_cast hx⟩
        unfold Q2.jw Q2.Wext
        rw [if_pos hx', claimPQ_stability_W_const pc hpcd (x : ℤ) 0 M k1 k2]
      rw [Finset.sum_congr rfl hx, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hxN]
    have hXc : X ^ (-c) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have hle : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 ≤ 1 + C := by
      have := (abs_le.1 hm1').2
      have : C * X ^ (-c) ≤ C := by nlinarith
      linarith
    rw [hsum] at hle
    rw [le_div_iff₀ (by positivity)]
    linarith
  -- assemble
  have hZ0 : 0 ≤ Q2.Z pc 1 := Q2.Z_nonneg pc 1
  have hD0 : 0 ≤ Dn := by positivity
  set Smax : ℝ := (64 / Δ + 1) * X ^ (0.91 : ℝ) with hSmax
  have hper : ∀ k1 ∈ pc.kbox, ∀ k2 ∈ pc.kbox,
      ∑ x ∈ Finset.Ico (-(pc.Xn : ℤ)) (pc.xN + pc.Xn), ∑ M ∈ Q2.Mset pc,
        |Q2.Wext pc 1 (x + ∑ h : Fin pc.H, pc.base.q h M * uu h M k1 k2
            + (pc.base.Q : ℤ) * y M k1 k2) M k1 k2
          - Q2.Wext pc 1 x M k1 k2| / Q2.Z pc 1 / Dn
      ≤ 4 * Smax * ∑ M ∈ Q2.Mset pc, Q2.W pc 1 0 M k1 k2 / Q2.Z pc 1 / Dn := by
    intro k1 _ k2 _
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun M hM => ?_
    rw [← Finset.sum_div, ← Finset.sum_div]
    have e : 4 * Smax * (Q2.W pc 1 0 M k1 k2 / Q2.Z pc 1 / Dn) =
        4 * Smax * Q2.W pc 1 0 M k1 k2 / Q2.Z pc 1 / Dn := by ring
    rw [e]
    refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ hZ0) hD0
    have h1 := claimPQ_stability_perM pc hpcd M k1 k2
      (∑ h : Fin pc.H, pc.base.q h M * uu h M k1 k2 + (pc.base.Q : ℤ) * y M k1 k2)
    have h2 := hS k1 k2 M hM
    have hw := claimPQ_stability_W_nonneg pc 0 M k1 k2
    have h3 : 4 * |(((∑ h : Fin pc.H, pc.base.q h M * uu h M k1 k2
          + (pc.base.Q : ℤ) * y M k1 k2 : ℤ)) : ℝ)| * Q2.W pc 1 0 M k1 k2
        ≤ 4 * Smax * Q2.W pc 1 0 M k1 k2 :=
      mul_le_mul_of_nonneg_right (by linarith) hw
    refine le_trans (le_of_eq ?_) (h1.trans h3)
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 3
    ring
  calc ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
        ∑ x ∈ Finset.Ico (-(pc.Xn : ℤ)) (pc.xN + pc.Xn), ∑ M ∈ Q2.Mset pc,
          |Q2.Wext pc 1 (x + ∑ h : Fin pc.H, pc.base.q h M * uu h M k1 k2
              + (pc.base.Q : ℤ) * y M k1 k2) M k1 k2
            - Q2.Wext pc 1 x M k1 k2| / Q2.Z pc 1 / Dn
      ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
          4 * Smax * ∑ M ∈ Q2.Mset pc, Q2.W pc 1 0 M k1 k2 / Q2.Z pc 1 / Dn :=
        Finset.sum_le_sum fun k1 hk1 => Finset.sum_le_sum fun k2 hk2 => hper k1 hk1 k2 hk2
    _ = 4 * Smax * F := by
        rw [hF, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k1 _ => ?_
        rw [Finset.mul_sum]
    _ ≤ 4 * Smax * ((1 + C) / (4 * b * X)) :=
        mul_le_mul_of_nonneg_left hmassM (by positivity)
    _ ≤ (64 / Δ + 1) * (1 + C) * X ^ (-(0.09 : ℝ)) := by
        have e : X ^ (0.91 : ℝ) = X ^ (-(0.09 : ℝ)) * X := by
          rw [← Real.rpow_add_one hX0.ne']; norm_num
        rw [hSmax, e]
        have hb0 : (0 : ℝ) < b := by linarith
        have hC1 : 0 ≤ 1 + C := by linarith
        have hp : 0 ≤ (64 / Δ + 1) * (1 + C) * X ^ (-(0.09 : ℝ)) := by positivity
        rw [show 4 * ((64 / Δ + 1) * (X ^ (-(0.09 : ℝ)) * X)) * ((1 + C) / (4 * b * X))
            = ((64 / Δ + 1) * (1 + C) * X ^ (-(0.09 : ℝ))) / b by field_simp]
        exact div_le_self hp hb1

end

end H4.IntPQU

#print axioms H4.IntPQU.stabilityPQU_holds
