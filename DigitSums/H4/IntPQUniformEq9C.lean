import Mathlib
import DigitSums.H4.IntPQUniformEq9

/-!
# G2 pairs `d = 2`: the counting leaves of `claimPQ_eq9` with their exponents before `P`

Ports of `claimPQ_eq9_bad_single` (`ρ = a/(4d)`, `θ = a/(2d)`, `a = .008 θ_Y`),
`claimPQ_eq9_badpairs_both` (`ρ = σ/16`, `θ = 3σ/8`, `σ = min(u, .008 θ_Y)`),
`claimPQ_eq9_badpairs`, `claimPQ_eq9_count_good` (`θ = min(θ_Y/4, τ/2)`, `τ` from
`poly_arc_count 1`) and `claimPQ_eq9_count2`: every exponent is a function of `d = 2`, `u`, `θ_Y`;
`P` enters only the constants (through the leading coefficient) and the thresholds.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPQU

open H4.Int H4.IntPQ H4.IntPU
open H4.IntP hiding claimP_eq4_Ico_sum claimP_eq4_R3 claimP_eq4_Xi claimP_eq4_e1 claimP_eq4_e2 claimP_eq4_e3 claimP_eq4_e4 claimP_eq4_hasse_eval claimP_eq4_kbox_card claimP_eq4_mono claimP_eq4_pc claimP_eq4_sum_pi5
open H4.IntQ (muQ BexQ)
noncomputable section

set_option maxHeartbeats 4000000 in
theorem bad_singleQU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hdd2 : d = 2) (u : ℝ)
    (hu : 0 < u) (θY : ℝ) (hθY : 0 < θY) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ θ : ℝ, 0 < θ ∧ ∀ P : ℤ[X], P.natDegree = d → ∃ C : ℝ, 0 ≤ C ∧ ∀ ν : ℕ,
      ∀ K, Kok b u ν K → ∀ Y : ℝ, ((b : ℝ) ^ ν) ^ θY ≤ Y → ∀ (k : ℤ) (w : ℕ),
        k ≠ 0 → |(k : ℝ)| * Y ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w →
        (((Finset.Ico K (2 * K)).filter (fun y : ℕ =>
          ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ ((b : ℝ) ^ ν) ^ ρ ∧
            (b : ℤ) ^ w ∣ (q : ℤ) * (k * (derivative (Pk P y)).coeff (P.natDegree - 1)))).card
            : ℝ) ≤ C * ((b : ℝ) ^ ν) ^ (-θ) * (K : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  have hdR : (2 : ℝ) ≤ d := by rw [hdd2]; norm_num
  set a : ℝ := 0.008 * θY with ha
  have ha0 : 0 < a := by positivity
  set ρ : ℝ := a / (4 * d) with hρ
  have hρ0 : 0 < ρ := by positivity
  refine ⟨ρ, hρ0, a / (2 * d), by positivity, ?_⟩
  intro P hPd
  subst hPd
  have hd : 2 ≤ P.natDegree := hdd2.ge
  set d := P.natDegree with hdd
  have hlead0 : P.leadingCoeff ≠ 0 := by
    intro h; rw [Polynomial.leadingCoeff_eq_zero] at h
    have : P.natDegree = 0 := by rw [h, Polynomial.natDegree_zero]
    omega
  set L0 : ℕ := P.leadingCoeff.natAbs * d with hL0
  have hL01 : 1 ≤ L0 := by
    have : 1 ≤ P.leadingCoeff.natAbs := Int.natAbs_pos.2 hlead0
    rw [hL0]; nlinarith
  refine ⟨2 * L0, by positivity, fun ν K hK Y hY k w hk hkw => ?_⟩
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hX1 : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hkabs : (1 : ℝ) ≤ |(k : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
  have hYa : X ^ a ≤ Y ^ (0.008 : ℝ) := by
    calc X ^ a = (X ^ θY) ^ (0.008 : ℝ) := by rw [← Real.rpow_mul hX0.le, ha]; ring_nf
      _ ≤ Y ^ (0.008 : ℝ) := Real.rpow_le_rpow (by positivity) hY (by norm_num)
  set Qn : ℕ := ⌊X ^ ρ⌋₊ with hQn
  have hQn : (Qn : ℝ) ≤ X ^ ρ := Nat.floor_le (by positivity)
  set E : ℝ := 2 * (K : ℝ) * (L0 : ℝ) * X ^ (-((a - ρ) / d)) with hE
  -- per multiplier q
  have hper : ∀ q ∈ Finset.Icc 1 Qn, (((Finset.Ico K (2 * K)).filter (fun y : ℕ =>
      (b : ℤ) ^ w ∣ (q : ℤ) * (k * (derivative (Pk P y)).coeff (P.natDegree - 1)))).card : ℝ)
      ≤ E := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.1 hq).1
    have hqX : (q : ℝ) ≤ X ^ ρ := le_trans (by exact_mod_cast (Finset.mem_Icc.1 hq).2) hQn
    set A : ℕ := q * k.natAbs * L0 with hA
    have hA1 : 1 ≤ A := by
      have : 1 ≤ k.natAbs := Int.natAbs_pos.2 hk
      rw [hA]; have := Nat.mul_le_mul (Nat.mul_le_mul hq1 this) hL01; simpa using this
    set g : ℕ := b ^ w with hg
    have hg0 : g ≠ 0 := by rw [hg]; positivity
    set c : ℕ := Nat.gcd g A with hc
    have hc0 : 0 < c := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hg0)
    set g1 : ℕ := g / c with hg1
    have hg1c : g1 * c = g := Nat.div_mul_cancel (Nat.gcd_dvd_left g A)
    have hg10 : g1 ≠ 0 := by intro h; rw [h, zero_mul] at hg1c; exact hg0 hg1c.symm
    obtain ⟨g2, hg20, hg2d, hg2y⟩ := claimPQ_eq9_rootmod g1 d hg10 hd1
    -- lower bound for g1
    have hcA : (c : ℝ) ≤ A := by exact_mod_cast Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right g A)
    have hAR : (A : ℝ) ≤ X ^ ρ * |(k : ℝ)| * L0 := by
      have hkn : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by
        rw [Nat.cast_natAbs, Int.cast_abs]
      rw [hA]; push_cast
      rw [hkn]
      gcongr
    have hgR : ((g : ℕ) : ℝ) = (b : ℝ) ^ w := by rw [hg]; push_cast; rfl
    have hg1R : X ^ (a - ρ) / L0 ≤ (g1 : ℝ) := by
      have e1 : (g1 : ℝ) * c = (b : ℝ) ^ w := by rw [← hgR]; exact_mod_cast hg1c
      have hcpos : (0 : ℝ) < c := by exact_mod_cast hc0
      have hL0R : (0 : ℝ) < L0 := by exact_mod_cast hL01
      have e2 : |(k : ℝ)| * X ^ a ≤ (g1 : ℝ) * c := by
        rw [e1]; refine le_trans ?_ hkw; gcongr
      have e3 : (g1 : ℝ) * c ≤ (g1 : ℝ) * (X ^ ρ * |(k : ℝ)| * L0) := by
        gcongr; exact hcA.trans hAR
      have e4 : X ^ (a - ρ) * X ^ ρ = X ^ a := by rw [← Real.rpow_add hX0]; ring_nf
      rw [div_le_iff₀ hL0R]
      have hXρ : 0 < X ^ ρ := by positivity
      have : |(k : ℝ)| * X ^ ρ * (X ^ (a - ρ)) ≤ |(k : ℝ)| * X ^ ρ * ((g1 : ℝ) * L0) := by
        nlinarith
      have hkρ : 0 < |(k : ℝ)| * X ^ ρ := by positivity
      exact le_of_mul_le_mul_left this hkρ
    have hg2R : (X ^ (a - ρ) / L0) ^ ((d : ℝ)⁻¹) ≤ (g2 : ℝ) := by
      have h1 : (X ^ (a - ρ) / L0) ≤ (g2 : ℝ) ^ d :=
        hg1R.trans (by exact_mod_cast hg2d)
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ (d : ℝ)⁻¹)
      rwa [Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by omega)] at h2
    have hg2pos : (0 : ℝ) < g2 := by exact_mod_cast Nat.pos_of_ne_zero hg20
    -- the count
    have hsub : (Finset.Ico K (2 * K)).filter (fun y : ℕ =>
        (b : ℤ) ^ w ∣ (q : ℤ) * (k * (derivative (Pk P y)).coeff (P.natDegree - 1))) ⊆
        (Finset.Ioc 0 (2 * K)).filter (fun y => g2 ∣ y) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc] at hy ⊢
      obtain ⟨⟨hy1, hy2⟩, hdv⟩ := hy
      refine ⟨⟨by omega, by omega⟩, hg2y y (by omega) ?_⟩
      rw [claimPQ_eq9_coeff_top P (by omega) y] at hdv
      have hdvN : g ∣ A * y ^ d := by
        have := Int.natAbs_dvd_natAbs.2 hdv
        rw [hg]
        have e : ((q : ℤ) * (k * (P.leadingCoeff * (d : ℤ) * (y : ℤ) ^ d))).natAbs =
            A * y ^ d := by
          rw [hA, hL0]; simp [Int.natAbs_mul, Int.natAbs_pow]; ring
        rw [e] at this
        simpa [Int.natAbs_pow] using this
      -- divide by the gcd
      obtain ⟨A1, hA1e⟩ := Nat.gcd_dvd_right g A
      have hcop : Nat.Coprime g1 A1 := by
        have := Nat.coprime_div_gcd_div_gcd (m := g) (n := A) hc0
        have hA1' : A / c = A1 := by
          rw [show A = c * A1 from hA1e]; exact Nat.mul_div_cancel_left _ hc0
        rw [hA1'] at this
        exact this
      have h1 : g1 * c ∣ (A1 * y ^ d) * c := by
        rw [hg1c]
        have : A * y ^ d = (A1 * y ^ d) * c := by
          rw [show A = c * A1 from hA1e]; ring
        rw [← this]; exact hdvN
      have h2 : g1 ∣ A1 * y ^ d := Nat.dvd_of_mul_dvd_mul_right hc0 h1
      exact hcop.dvd_of_dvd_mul_left h2
    have hcnt := Finset.card_le_card hsub
    rw [Nat.Ioc_filter_dvd_card_eq_div] at hcnt
    have hcntR : (((Finset.Ico K (2 * K)).filter (fun y : ℕ =>
        (b : ℤ) ^ w ∣ (q : ℤ) * (k * (derivative (Pk P y)).coeff (P.natDegree - 1)))).card : ℝ)
        ≤ 2 * (K : ℝ) / g2 := by
      refine le_trans ((Nat.cast_le (α := ℝ)).2 hcnt) ?_
      rw [le_div_iff₀ hg2pos]
      have := Nat.div_mul_le_self (2 * K) g2
      exact_mod_cast this
    refine hcntR.trans ?_
    -- 2K/g2 ≤ E
    have hL0R : (1 : ℝ) ≤ L0 := by exact_mod_cast hL01
    have e5 : (X ^ (a - ρ) / L0) ^ ((d : ℝ)⁻¹) =
        X ^ ((a - ρ) / d) / (L0 : ℝ) ^ ((d : ℝ)⁻¹) := by
      rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hX0.le]; ring_nf
    have e6 : (L0 : ℝ) ^ ((d : ℝ)⁻¹) ≤ L0 :=
      Real.rpow_le_self_of_one_le hL0R (by
        rw [inv_le_one₀ (by positivity)]; exact_mod_cast hd1)
    have hpos : 0 < X ^ ((a - ρ) / d) / (L0 : ℝ) ^ ((d : ℝ)⁻¹) := by positivity
    rw [div_le_iff₀ hg2pos, hE]
    have hneg : X ^ (-((a - ρ) / d)) * X ^ ((a - ρ) / d) = 1 := by
      rw [← Real.rpow_add hX0]; simp
    calc 2 * (K : ℝ) = 2 * (K : ℝ) * (X ^ (-((a - ρ) / d)) * X ^ ((a - ρ) / d)) := by
          rw [hneg, mul_one]
      _ = 2 * (K : ℝ) * X ^ (-((a - ρ) / d)) *
          ((X ^ ((a - ρ) / d) / (L0 : ℝ) ^ ((d : ℝ)⁻¹)) * (L0 : ℝ) ^ ((d : ℝ)⁻¹)) := by
          field_simp
      _ ≤ 2 * (K : ℝ) * X ^ (-((a - ρ) / d)) * ((g2 : ℝ) * L0) := by
          gcongr
          · exact e5 ▸ hg2R
      _ = _ := by ring
  -- union over q
  have hsubU : (Finset.Ico K (2 * K)).filter (fun y : ℕ =>
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ ρ ∧
        (b : ℤ) ^ w ∣ (q : ℤ) * (k * (derivative (Pk P y)).coeff (P.natDegree - 1))) ⊆
      (Finset.Icc 1 Qn).biUnion (fun q => (Finset.Ico K (2 * K)).filter (fun y : ℕ =>
        (b : ℤ) ^ w ∣ (q : ℤ) * (k * (derivative (Pk P y)).coeff (P.natDegree - 1)))) := by
    intro y hy
    simp only [Finset.mem_filter] at hy
    obtain ⟨hy, q, hq1, hqX, hdv⟩ := hy
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨q, ⟨hq1, Nat.le_floor hqX⟩, hy, hdv⟩
  have hU := (Finset.card_le_card hsubU).trans Finset.card_biUnion_le
  have hUR : (((Finset.Ico K (2 * K)).filter (fun y : ℕ =>
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ ρ ∧
        (b : ℤ) ^ w ∣ (q : ℤ) * (k * (derivative (Pk P y)).coeff (P.natDegree - 1)))).card : ℝ)
      ≤ (Qn : ℝ) * E := by
    refine le_trans ((Nat.cast_le (α := ℝ)).2 hU) ?_
    push_cast
    refine (Finset.sum_le_sum hper).trans ?_
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    push_cast
    simp
  refine hUR.trans ?_
  have hE0 : 0 ≤ E := by positivity
  have hexp : X ^ ρ * X ^ (-((a - ρ) / d)) ≤ X ^ (-(a / (2 * d))) := by
    rw [← Real.rpow_add hX0]
    refine Real.rpow_le_rpow_of_exponent_le hX1 ?_
    have hd0 : (0 : ℝ) < d := by linarith
    rw [hρ]
    rw [show a / (4 * d) + -((a - a / (4 * d)) / d) = a / d * (1 / 4 - 1 + 1 / (4 * d)) by
      field_simp; ring]
    rw [show -(a / (2 * d)) = a / d * (-(1 / 2)) by ring]
    have had : 0 ≤ a / d := by positivity
    have h4 : 1 / (4 * (d : ℝ)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith
  calc (Qn : ℝ) * E ≤ X ^ ρ * E := by gcongr
    _ = 2 * L0 * (X ^ ρ * X ^ (-((a - ρ) / d))) * K := by rw [hE]; ring
    _ ≤ 2 * L0 * X ^ (-(a / (2 * d))) * K := by gcongr
    _ = _ := by push_cast; ring

set_option maxHeartbeats 4000000 in
theorem badpairs_bothQU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hdd2 : d = 2) (u : ℝ)
    (hu : 0 < u) (θY : ℝ) (hθY : 0 < θY) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ θ : ℝ, 0 < θ ∧ ∀ P : ℤ[X], P.natDegree = d → ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ K, Kok b u ν K → ∀ Y : ℝ, ((b : ℝ) ^ ν) ^ θY ≤ Y → ∀ (k k' : ℤ) (w : ℕ),
        k ≠ 0 → k' ≠ 0 → (|(k : ℝ)| + |(k' : ℝ)|) * Y ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w →
        (b : ℝ) ^ w ≤ ((b : ℝ) ^ ν) ^ (0.9 : ℝ) →
        ((((Finset.Ico K (2 * K)) ×ˢ (Finset.Ico K (2 * K))).filter (fun p : ℕ × ℕ =>
          ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ ((b : ℝ) ^ ν) ^ ρ ∧
            (b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' p.1 p.2)).card : ℝ)
          ≤ C * ((b : ℝ) ^ ν) ^ (-θ) * (K : ℝ) ^ 2 := by
  set σ : ℝ := min u (0.008 * θY) with hσ
  have hσ0 : 0 < σ := lt_min hu (by positivity)
  have hσu : σ ≤ u := min_le_left _ _
  have hσY : σ ≤ 0.008 * θY := min_le_right _ _
  obtain ⟨Cτ, hCτ, Hτ⟩ := H4.tau_bound (σ / 16) (by positivity)
  refine ⟨σ / 16, by positivity, 3 * σ / 8, by positivity, ?_⟩
  intro P hPd
  subst hPd
  have hd : P.natDegree = 2 := hdd2
  set L : ℝ := |(P.leadingCoeff : ℝ)| with hL
  have hL0 : 0 ≤ L := abs_nonneg _
  set C1 : ℝ := 3 + 8 * Cτ * (2 * L + 1) with hC1
  have hC10 : 0 ≤ C1 := by positivity
  refine ⟨Real.sqrt C1, Real.sqrt_nonneg _, 0, fun ν _ K hK Y hY k k' w hk hk' hkw hbw => ?_⟩
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hX1 : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  have hXa : ∀ a c : ℝ, a ≤ c → X ^ a ≤ X ^ c := fun a c h =>
    Real.rpow_le_rpow_of_exponent_le hX1 h
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
  have hKu : X ^ u ≤ (K : ℝ) := hK.1
  -- `K ≤ K² X^{-σ}`
  have hKK : (K : ℝ) ≤ (K : ℝ) ^ 2 * X ^ (-σ) := by
    have h1 : X ^ σ ≤ (K : ℝ) := (hXa _ _ hσu).trans hKu
    have h2 : X ^ σ * X ^ (-σ) = 1 := by rw [← Real.rpow_add hX0]; simp
    have h3 : 0 ≤ X ^ (-σ) := by positivity
    calc (K : ℝ) = K * (X ^ σ * X ^ (-σ)) := by rw [h2, mul_one]
      _ = K * X ^ σ * X ^ (-σ) := by ring
      _ ≤ K * K * X ^ (-σ) := by gcongr
      _ = (K : ℝ) ^ 2 * X ^ (-σ) := by ring
  -- `|k'| X^{.008 θY} ≤ b^w`
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY
  have hYp : X ^ (0.008 * θY) ≤ Y ^ (0.008 : ℝ) := by
    have := Real.rpow_le_rpow (by positivity) hY (by norm_num : (0 : ℝ) ≤ 0.008)
    rwa [← Real.rpow_mul hX0.le, mul_comm] at this
  have hk'w : |(k' : ℝ)| * X ^ (0.008 * θY) ≤ (b : ℝ) ^ w := by
    have h1 : |(k' : ℝ)| * Y ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w := by
      have : 0 ≤ |(k : ℝ)| * Y ^ (0.008 : ℝ) := by positivity
      nlinarith
    exact (mul_le_mul_of_nonneg_left hYp (abs_nonneg _)).trans h1
  have hbw0 : (0 : ℝ) < (b : ℝ) ^ w := by positivity
  -- the per-`(q, k₁)` bound
  set R : ℝ := Real.sqrt C1 * K * X ^ (-(7 * σ / 16)) with hR
  have hR0 : 0 ≤ R := by positivity
  set I := Finset.Ico K (2 * K) with hI
  have hIc : I.card = K := by rw [hI, Nat.card_Ico]; omega
  have hper : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ X ^ (σ / 16) → ∀ k1 : ℕ,
      (((I.filter (fun k2 : ℕ => (b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' k1 k2)).card
        : ℝ)) ≤ R := by
    intro q hq hqX k1
    set T : ℤ := (q : ℤ) * (2 * P.leadingCoeff * k') with hT
    have hlead0 : P.leadingCoeff ≠ 0 := by
      intro h; rw [Polynomial.leadingCoeff_eq_zero] at h; rw [h] at hd; simp at hd
    have hT0 : T ≠ 0 := by
      rw [hT]
      exact mul_ne_zero (by exact_mod_cast (by omega : q ≠ 0))
        (mul_ne_zero (mul_ne_zero two_ne_zero hlead0) hk')
    set g := Nat.gcd (b ^ w) T.natAbs with hg
    set m := b ^ w / g with hm
    have hbwpos : 0 < b ^ w := by positivity
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hbwpos
    have hgb : g ∣ b ^ w := Nat.gcd_dvd_left _ _
    have hgT : g ≤ T.natAbs := Nat.le_of_dvd (Int.natAbs_pos.2 hT0) (Nat.gcd_dvd_right _ _)
    have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hbwpos hgb) hg0
    have hmb : m ≤ b ^ w := Nat.div_le_self _ _
    have hmg : m * g = b ^ w := Nat.div_mul_cancel hgb
    have hmR0 : (0 : ℝ) < m := by exact_mod_cast hm1
    -- `b^w ≤ m |T|`
    have hTabs : ((T.natAbs : ℕ) : ℝ) = (q : ℝ) * (2 * L * |(k' : ℝ)|) := by
      rw [Nat.cast_natAbs, Int.cast_abs, hT]
      push_cast
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ)),
        abs_two]
    have hbm : (b : ℝ) ^ w ≤ (m : ℝ) * ((T.natAbs : ℕ) : ℝ) := by
      have e : ((b ^ w : ℕ) : ℝ) = (m : ℝ) * (g : ℝ) := by rw [← hmg]; push_cast; ring
      have hgTR : (g : ℝ) ≤ ((T.natAbs : ℕ) : ℝ) := by exact_mod_cast hgT
      calc (b : ℝ) ^ w = ((b ^ w : ℕ) : ℝ) := by push_cast; rfl
        _ = (m : ℝ) * g := e
        _ ≤ _ := mul_le_mul_of_nonneg_left hgTR hmR0.le
    -- `K²/m ≤ 2 L K² X^{σ/16 - .008 θY}`
    have hKm : (K : ℝ) ^ 2 / m ≤ 2 * L * (K : ℝ) ^ 2 * X ^ (σ / 16 - 0.008 * θY) := by
      rw [div_le_iff₀ hmR0]
      have e1 : X ^ (σ / 16 - 0.008 * θY) * X ^ (0.008 * θY) = X ^ (σ / 16) := by
        rw [← Real.rpow_add hX0]; ring_nf
      have hq0 : (0 : ℝ) ≤ q := by positivity
      have h1 : (q : ℝ) * (2 * L * |(k' : ℝ)|) * X ^ (0.008 * θY) ≤
          X ^ (σ / 16) * (2 * L) * (b : ℝ) ^ w := by
        calc (q : ℝ) * (2 * L * |(k' : ℝ)|) * X ^ (0.008 * θY)
            = (q : ℝ) * (2 * L) * (|(k' : ℝ)| * X ^ (0.008 * θY)) := by ring
          _ ≤ X ^ (σ / 16) * (2 * L) * (b : ℝ) ^ w := by gcongr
      have h2 : (b : ℝ) ^ w * X ^ (0.008 * θY) ≤ (m : ℝ) * (X ^ (σ / 16) * (2 * L) * (b : ℝ) ^ w) := by
        calc (b : ℝ) ^ w * X ^ (0.008 * θY) ≤ (m : ℝ) * ((T.natAbs : ℕ) : ℝ) * X ^ (0.008 * θY) :=
              mul_le_mul_of_nonneg_right hbm (by positivity)
          _ = (m : ℝ) * ((q : ℝ) * (2 * L * |(k' : ℝ)|) * X ^ (0.008 * θY)) := by rw [hTabs]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h1 hmR0.le
      -- divide by `b^w X^{.008 θY}`
      have hpos : 0 < (b : ℝ) ^ w * X ^ (0.008 * θY) := by positivity
      have h3 : 1 ≤ (m : ℝ) * (2 * L * X ^ (σ / 16 - 0.008 * θY)) := by
        have : (m : ℝ) * (X ^ (σ / 16) * (2 * L) * (b : ℝ) ^ w) =
            ((m : ℝ) * (2 * L * X ^ (σ / 16 - 0.008 * θY))) * ((b : ℝ) ^ w * X ^ (0.008 * θY)) := by
          rw [← e1]; ring
        rw [this] at h2
        by_contra hcon
        push_neg at hcon
        have := mul_lt_mul_of_pos_right hcon hpos
        linarith
      have hK2 : (0 : ℝ) ≤ (K : ℝ) ^ 2 := by positivity
      nlinarith
    -- `τ(m) ≤ Cτ X^{σ/16}`
    have hτm : ((m.divisors.card : ℕ) : ℝ) ≤ Cτ * X ^ (σ / 16) := by
      have h1 := Hτ m hm1
      have hmX : (m : ℝ) ≤ X ^ (0.9 : ℝ) := by
        have : (m : ℝ) ≤ (b : ℝ) ^ w := by
          have h0 := (Nat.cast_le (α := ℝ)).2 hmb
          push_cast at h0
          exact h0
        exact this.trans hbw
      have h2 : (m : ℝ) ^ (σ / 16) ≤ (X ^ (0.9 : ℝ)) ^ (σ / 16) :=
        Real.rpow_le_rpow (by positivity) hmX (by positivity)
      rw [← Real.rpow_mul hX0.le] at h2
      have h3 : X ^ ((0.9 : ℝ) * (σ / 16)) ≤ X ^ (σ / 16) := hXa _ _ (by nlinarith)
      nlinarith
    -- assemble the square bound
    have hsq := claimPQ_eq9_S_sq P hd b w q hb k k' K k1
    have hnp := claimPQ_eq9_npair m K hm1
    have hτ0 : (0 : ℝ) ≤ ((m.divisors.card : ℕ) : ℝ) := by positivity
    have hS2 : (((I.filter (fun k2 : ℕ => (b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' k1 k2)).card
        : ℝ)) ^ 2 ≤ C1 * (K : ℝ) ^ 2 * X ^ (-(7 * σ / 8)) := by
      refine hsq.trans (hnp.trans ?_)
      have e1 : X ^ (σ / 16) * X ^ (σ / 16 - 0.008 * θY) ≤ X ^ (-(7 * σ / 8)) := by
        rw [← Real.rpow_add hX0]; exact hXa _ _ (by linarith)
      have e2 : X ^ (σ / 16) * X ^ (-σ) ≤ X ^ (-(7 * σ / 8)) := by
        rw [← Real.rpow_add hX0]; exact hXa _ _ (by linarith)
      have e3 : X ^ (-σ) ≤ X ^ (-(7 * σ / 8)) := hXa _ _ (by linarith)
      have hK2 : (0 : ℝ) ≤ (K : ℝ) ^ 2 := by positivity
      have hXs : 0 ≤ X ^ (σ / 16) := by positivity
      have hinner : (K : ℝ) ^ 2 / m + K ≤
          (K : ℝ) ^ 2 * (2 * L * X ^ (σ / 16 - 0.008 * θY) + X ^ (-σ)) := by
        calc (K : ℝ) ^ 2 / m + K ≤ 2 * L * (K : ℝ) ^ 2 * X ^ (σ / 16 - 0.008 * θY) +
              (K : ℝ) ^ 2 * X ^ (-σ) := add_le_add hKm hKK
          _ = _ := by ring
      have hτ8 : 8 * ((m.divisors.card : ℕ) : ℝ) ≤ 8 * (Cτ * X ^ (σ / 16)) := by linarith
      have hin0 : (0 : ℝ) ≤ (K : ℝ) ^ 2 / m + K := by positivity
      have hstep1 : 3 * (K : ℝ) + 8 * ((m.divisors.card : ℕ) : ℝ) * ((K : ℝ) ^ 2 / m + K)
          ≤ 3 * ((K : ℝ) ^ 2 * X ^ (-σ)) + 8 * (Cτ * X ^ (σ / 16)) *
              ((K : ℝ) ^ 2 * (2 * L * X ^ (σ / 16 - 0.008 * θY) + X ^ (-σ))) :=
        add_le_add (by linarith) (mul_le_mul hτ8 hinner hin0 (by positivity))
      have hB' : Cτ * (L * (X ^ (σ / 16) * X ^ (σ / 16 - 0.008 * θY))) ≤
          Cτ * (L * X ^ (-(7 * σ / 8))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e1 hL0) hCτ.le
      have hC' : Cτ * (X ^ (σ / 16) * X ^ (-σ)) ≤ Cτ * X ^ (-(7 * σ / 8)) :=
        mul_le_mul_of_nonneg_left e2 hCτ.le
      have hinner2 : 3 * X ^ (-σ) + 8 * Cτ * (2 * L * (X ^ (σ / 16) *
              X ^ (σ / 16 - 0.008 * θY)) + X ^ (σ / 16) * X ^ (-σ)) ≤
          C1 * X ^ (-(7 * σ / 8)) := by
        rw [hC1]; nlinarith
      calc 3 * (K : ℝ) + 8 * ((m.divisors.card : ℕ) : ℝ) * ((K : ℝ) ^ 2 / m + K)
          ≤ _ := hstep1
        _ = (K : ℝ) ^ 2 * (3 * X ^ (-σ) + 8 * Cτ * (2 * L * (X ^ (σ / 16) *
              X ^ (σ / 16 - 0.008 * θY)) + X ^ (σ / 16) * X ^ (-σ))) := by ring
        _ ≤ (K : ℝ) ^ 2 * (C1 * X ^ (-(7 * σ / 8))) := mul_le_mul_of_nonneg_left hinner2 hK2
        _ = C1 * (K : ℝ) ^ 2 * X ^ (-(7 * σ / 8)) := by ring
    have hx2 : (X ^ (-(7 * σ / 16))) ^ 2 = X ^ (-(7 * σ / 8)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
      congr 1; push_cast; ring
    have hR2 : R ^ 2 = C1 * (K : ℝ) ^ 2 * X ^ (-(7 * σ / 8)) := by
      rw [hR, mul_pow, mul_pow, Real.sq_sqrt hC10, hx2]
    rw [← hR2] at hS2
    exact (pow_le_pow_iff_left₀ (by positivity) hR0 two_ne_zero).1 hS2
  -- union over `q`, sum over `k₁`
  set Qn : ℕ := ⌊X ^ (σ / 16)⌋₊ with hQn
  have hsubU : (I ×ˢ I).filter (fun p : ℕ × ℕ =>
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ (σ / 16) ∧
        (b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' p.1 p.2) ⊆
      (Finset.Icc 1 Qn).biUnion (fun q => (I ×ˢ I).filter (fun p : ℕ × ℕ =>
        (b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' p.1 p.2)) := by
    intro p hp
    simp only [Finset.mem_filter] at hp
    obtain ⟨hp, q, hq1, hqX, hdv⟩ := hp
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨q, ⟨hq1, Nat.le_floor hqX⟩, hp, hdv⟩
  have hU := (Finset.card_le_card hsubU).trans Finset.card_biUnion_le
  have hperq : ∀ q ∈ Finset.Icc 1 Qn, (((I ×ˢ I).filter (fun p : ℕ × ℕ =>
      (b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' p.1 p.2)).card : ℝ) ≤ K * R := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    have hqX : (q : ℝ) ≤ X ^ (σ / 16) :=
      le_trans (by exact_mod_cast hq.2) (Nat.floor_le (by positivity))
    have e : (((I ×ˢ I).filter (fun p : ℕ × ℕ =>
        (b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' p.1 p.2)).card : ℝ) =
        ∑ k1 ∈ I, (((I.filter (fun k2 : ℕ =>
          (b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' k1 k2)).card : ℝ)) := by
      rw [Finset.card_filter, Finset.sum_product]
      push_cast
      refine Finset.sum_congr rfl fun k1 _ => ?_
      rw [Finset.card_filter]
      push_cast
      rfl
    rw [e]
    calc _ ≤ ∑ _k1 ∈ I, R := Finset.sum_le_sum fun k1 _ => hper q hq.1 hqX k1
      _ = K * R := by rw [Finset.sum_const, nsmul_eq_mul, hIc]
  have hQX : (Qn : ℝ) ≤ X ^ (σ / 16) := Nat.floor_le (by positivity)
  calc _ ≤ ((∑ q ∈ Finset.Icc 1 Qn, ((I ×ˢ I).filter (fun p : ℕ × ℕ =>
        (b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' p.1 p.2)).card : ℕ) : ℝ) := by
        exact_mod_cast hU
    _ = ∑ q ∈ Finset.Icc 1 Qn, (((I ×ˢ I).filter (fun p : ℕ × ℕ =>
        (b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' p.1 p.2)).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ _q ∈ Finset.Icc 1 Qn, (K : ℝ) * R := Finset.sum_le_sum hperq
    _ = (Qn : ℝ) * (K * R) := by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]; push_cast; ring
    _ ≤ X ^ (σ / 16) * (K * R) := by gcongr
    _ = Real.sqrt C1 * (X ^ (σ / 16) * X ^ (-(7 * σ / 16))) * (K : ℝ) ^ 2 := by rw [hR]; ring
    _ = Real.sqrt C1 * X ^ (-(3 * σ / 8)) * (K : ℝ) ^ 2 := by
        rw [← Real.rpow_add hX0]; ring_nf

set_option maxHeartbeats 4000000 in
theorem badpairsQU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hdd2 : d = 2) (u : ℝ)
    (hu : 0 < u) (θY : ℝ) (hθY : 0 < θY) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ θ : ℝ, 0 < θ ∧ ∀ P : ℤ[X], P.natDegree = d → ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ K, Kok b u ν K → ∀ Y : ℝ, ((b : ℝ) ^ ν) ^ θY ≤ Y → ∀ (k k' : ℤ) (w : ℕ),
        (k ≠ 0 ∨ k' ≠ 0) → (|(k : ℝ)| + |(k' : ℝ)|) * Y ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w →
        (b : ℝ) ^ w ≤ ((b : ℝ) ^ ν) ^ (0.9 : ℝ) →
        ((((Finset.Ico K (2 * K)) ×ˢ (Finset.Ico K (2 * K))).filter (fun p : ℕ × ℕ =>
          ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ ((b : ℝ) ^ ν) ^ ρ ∧
            (b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' p.1 p.2)).card : ℝ)
          ≤ C * ((b : ℝ) ^ ν) ^ (-θ) * (K : ℝ) ^ 2 := by
  obtain ⟨ρ1, hρ1, θ1, hθ1, H1'⟩ := bad_singleQU b hb d hdd2 u hu θY hθY
  obtain ⟨ρ2, hρ2, θ2, hθ2, H2'⟩ := badpairs_bothQU b hb d hdd2 u hu θY hθY
  refine ⟨min ρ1 ρ2, lt_min hρ1 hρ2, min θ1 θ2, lt_min hθ1 hθ2, ?_⟩
  intro P hPd
  obtain ⟨C1, hC1, H1⟩ := H1' P hPd
  obtain ⟨C2, hC2, ν2, H2⟩ := H2' P hPd
  subst hPd
  have hd : P.natDegree = 2 := hdd2
  refine ⟨C1 + C2, by positivity, ν2, fun ν hν K hK Y hY k k' w hk hkw hbw => ?_⟩
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hX1 : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  set I := Finset.Ico K (2 * K) with hI
  have hIc : I.card = K := by rw [hI, Nat.card_Ico]; omega
  have hρm : ∀ q : ℕ, (q : ℝ) ≤ X ^ min ρ1 ρ2 → (q : ℝ) ≤ X ^ ρ1 ∧ (q : ℝ) ≤ X ^ ρ2 :=
    fun q hq => ⟨hq.trans (Real.rpow_le_rpow_of_exponent_le hX1 (min_le_left _ _)),
      hq.trans (Real.rpow_le_rpow_of_exponent_le hX1 (min_le_right _ _))⟩
  have hpow : ∀ e, min θ1 θ2 ≤ e → X ^ (-e) ≤ X ^ (-min θ1 θ2) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hK2 : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
  have hfin : ∀ (S : Finset (ℕ × ℕ)) (B : ℝ), (S.card : ℝ) ≤ B → B ≤ (C1 + C2) * X ^ (-min θ1 θ2) * (K : ℝ) ^ 2 →
      (S.card : ℝ) ≤ (C1 + C2) * X ^ (-min θ1 θ2) * (K : ℝ) ^ 2 := fun S B h1 h2 => h1.trans h2
  by_cases hk0 : k = 0
  · -- label 2 only
    have hk' : k' ≠ 0 := hk.resolve_left (not_not.2 hk0)
    have hkw' : |(k' : ℝ)| * Y ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w := by
      rw [hk0] at hkw; simpa using hkw
    have hS := H1 ν K hK Y hY k' w hk' hkw'
    have hsub : (I ×ˢ I).filter (fun p : ℕ × ℕ => ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ min ρ1 ρ2 ∧
        (b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' p.1 p.2) ⊆
        I ×ˢ (I.filter (fun y : ℕ => ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ ρ1 ∧
          (b : ℤ) ^ w ∣ (q : ℤ) * (k' * (derivative (Pk P y)).coeff (P.natDegree - 1)))) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      obtain ⟨⟨h1, h2⟩, q, hq1, hqX, hdv⟩ := hp
      refine ⟨h1, h2, q, hq1, (hρm q hqX).1, ?_⟩
      simpa [claimPQ_eq9_topA, hk0] using hdv
    have hc := Finset.card_le_card hsub
    rw [Finset.card_product, hIc] at hc
    refine hfin _ _ ((Nat.cast_le (α := ℝ)).2 hc) ?_
    push_cast
    have a1 := mul_le_mul_of_nonneg_left (hpow θ1 (min_le_left _ _)) hC1
    have hXm : 0 ≤ X ^ (-min θ1 θ2) := by positivity
    calc (K : ℝ) * _ ≤ (K : ℝ) * (C1 * X ^ (-θ1) * K) := mul_le_mul_of_nonneg_left hS (by positivity)
      _ ≤ (K : ℝ) * (C1 * X ^ (-min θ1 θ2) * K) := by gcongr
      _ ≤ _ := by
          have : 0 ≤ C2 * X ^ (-min θ1 θ2) * (K : ℝ) ^ 2 := by positivity
          nlinarith
  · by_cases hk0' : k' = 0
    · -- label 1 only
      have hkw' : |(k : ℝ)| * Y ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w := by
        rw [hk0'] at hkw; simpa using hkw
      have hS := H1 ν K hK Y hY k w hk0 hkw'
      have hsub : (I ×ˢ I).filter (fun p : ℕ × ℕ => ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ min ρ1 ρ2 ∧
          (b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' p.1 p.2) ⊆
          (I.filter (fun y : ℕ => ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ ρ1 ∧
            (b : ℤ) ^ w ∣ (q : ℤ) * (k * (derivative (Pk P y)).coeff (P.natDegree - 1)))) ×ˢ I := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        obtain ⟨⟨h1, h2⟩, q, hq1, hqX, hdv⟩ := hp
        refine ⟨⟨h1, q, hq1, (hρm q hqX).1, ?_⟩, h2⟩
        simpa [claimPQ_eq9_topA, hk0'] using hdv
      have hc := Finset.card_le_card hsub
      rw [Finset.card_product, hIc] at hc
      refine hfin _ _ ((Nat.cast_le (α := ℝ)).2 hc) ?_
      push_cast
      have hXm : 0 ≤ X ^ (-min θ1 θ2) := by positivity
      calc _ * (K : ℝ) ≤ (C1 * X ^ (-θ1) * K) * K := mul_le_mul_of_nonneg_right hS (by positivity)
        _ ≤ (C1 * X ^ (-min θ1 θ2) * K) * K :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hpow θ1 (min_le_left _ _)) hC1) (by positivity))
              (by positivity)
        _ ≤ _ := by
            have : 0 ≤ C2 * X ^ (-min θ1 θ2) * (K : ℝ) ^ 2 := by positivity
            nlinarith
    · have hS := H2 ν hν K hK Y hY k k' w hk0 hk0' hkw hbw
      have hsub : (I ×ˢ I).filter (fun p : ℕ × ℕ => ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ min ρ1 ρ2 ∧
          (b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' p.1 p.2) ⊆
          (I ×ˢ I).filter (fun p : ℕ × ℕ => ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ ρ2 ∧
          (b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' p.1 p.2) := by
        intro p hp
        simp only [Finset.mem_filter] at hp ⊢
        obtain ⟨h1, q, hq1, hqX, hdv⟩ := hp
        exact ⟨h1, q, hq1, (hρm q hqX).2, hdv⟩
      have hc := Finset.card_le_card hsub
      refine hfin _ _ ((Nat.cast_le (α := ℝ)).2 hc) ?_
      have hXm : 0 ≤ X ^ (-min θ1 θ2) := by positivity
      calc _ ≤ C2 * X ^ (-θ2) * (K : ℝ) ^ 2 := hS
        _ ≤ C2 * X ^ (-min θ1 θ2) * (K : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hpow θ2 (min_le_right _ _)) hC2) (by positivity)
        _ ≤ _ := by
            have : 0 ≤ C1 * X ^ (-min θ1 θ2) * (K : ℝ) ^ 2 := by positivity
            nlinarith

set_option maxHeartbeats 4000000 in
theorem count_goodQU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hdd2 : d = 2)
    (θY : ℝ) (hθY : 0 < θY) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ P : ℤ[X], P.natDegree = d → ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Y : ℝ, ((b : ℝ) ^ ν) ^ θY ≤ Y →
      ∀ (k k' : ℤ) (w : ℕ), (b : ℝ) ^ w ≤ ((b : ℝ) ^ ν) ^ (0.9 : ℝ) → ∀ k1 k2 : ℕ,
        (∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ ((b : ℝ) ^ ν) ^ ρ →
          ¬ ((b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' k1 k2)) →
        (((Finset.range (4 * b * b ^ ν)).filter (fun x : ℕ => ¬ (Y ^ (-(1 / 4 : ℝ)) ≤
            dist1 (((k : ℝ) * (((derivative (Pk P k1)).eval (x : ℤ) : ℤ) : ℝ) +
              (k' : ℝ) * (((derivative (Pk P k2)).eval (x : ℤ) : ℤ) : ℝ)) / (b : ℝ) ^ w)))).card
            : ℝ) ≤ 16 * ((b : ℝ) ^ ν) ^ (-θ) * ((4 * b * b ^ ν : ℕ) : ℝ) := by
  set h : ℕ := d - 1 with hh
  have hh1 : h = 1 := by omega
  obtain ⟨C0, K0, hC0, hK0, hPAC⟩ := H4.poly_arc_count h (by omega)
  have hhR : (h : ℝ) ≤ d := by exact_mod_cast (by omega : h ≤ d)
  set τ : ℝ := min (min (θY / (1000 * (K0 + d))) (1 / (40 * (K0 + d))))
    (ρ / (2 * (K0 + 1))) with hτdef
  have hKd : 0 < K0 + d := by positivity
  have hτ : 0 < τ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hτ2 : τ * (K0 + h) ≤ 1 / 40 := by
    have h1 : τ ≤ 1 / (40 * (K0 + d)) := (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hτK : τ * K0 ≤ 1 / 40 := by nlinarith
  have hτρ : τ * (K0 + 1) ≤ ρ / 2 := by
    have h1 : τ ≤ ρ / (2 * (K0 + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  refine ⟨min (θY / 4) (τ / 2), lt_min (by positivity) (by positivity), ?_⟩
  intro P hPd
  subst hPd
  have hd : P.natDegree = 2 := hdd2
  obtain ⟨n1, H1⟩ := claim_eq9_tend b hb τ hτ 2
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb (1 / 40) (by norm_num) C0
  obtain ⟨n3, H3⟩ := claim_eq9_tend b hb (ρ / 2) (by positivity) C0
  refine ⟨max n1 (max n2 n3), fun ν hν Y hY k k' w hbw k1 k2 hgood => ?_⟩
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX00 : 0 ≤ X := by positivity
  have hXT : 2 ≤ X ^ τ := H1 ν (le_trans (le_max_left _ _) hν)
  have hX1 : 1 < X := by
    by_contra hc
    push_neg at hc
    have := Real.rpow_le_one hX00 hc hτ.le
    linarith
  have hX0 : 0 < X := by linarith
  have hC0X : C0 ≤ X ^ (1 / 40 : ℝ) :=
    H2 ν (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν)
  have hC0ρ : C0 ≤ X ^ (ρ / 2) :=
    H3 ν (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν)
  set T : ℝ := X ^ τ with hT
  set Hn : ℕ := ⌊X ^ τ⌋₊ with hHn
  have hH1 : 1 ≤ Hn := Nat.le_floor (by push_cast; linarith)
  have hHle : (Hn : ℝ) ≤ X ^ τ := Nat.floor_le (by positivity)
  have hHlt : X ^ τ < Hn + 1 := Nat.lt_floor_add_one _
  set N : ℕ := 4 * b * b ^ ν with hNdef
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hN : (N : ℝ) = 4 * b * X := by rw [hNdef]; push_cast; rfl
  have hNX : 4 * X ≤ (N : ℝ) := by rw [hN]; nlinarith
  have hTK : T ^ K0 = X ^ (τ * K0) := by rw [hT, ← Real.rpow_mul hX0.le]
  have hrp : ∀ e1 e2 : ℝ, e1 ≤ e2 → X ^ e1 ≤ X ^ e2 := fun e1 e2 he =>
    Real.rpow_le_rpow_of_exponent_le hX1.le he
  have hcond1 : C0 * T ^ K0 ≤ N := by
    rw [hTK]
    have a := hrp _ _ hτK
    calc C0 * X ^ (τ * K0) ≤ X ^ (1 / 40 : ℝ) * X ^ (1 / 40 : ℝ) :=
          mul_le_mul hC0X a (by positivity) (by positivity)
      _ = X ^ (1 / 20 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
      _ ≤ X ^ (1 : ℝ) := hrp _ _ (by norm_num)
      _ ≤ N := by rw [Real.rpow_one]; linarith
  -- coefficients
  set c : ℕ → ℝ := fun i => ((k : ℝ) * (((derivative (Pk P k1)).coeff i : ℤ) : ℝ) +
    (k' : ℝ) * (((derivative (Pk P k2)).coeff i : ℤ) : ℝ)) / (b : ℝ) ^ w with hc
  have hpoly : ∀ x : ℕ, ((k : ℝ) * (((derivative (Pk P k1)).eval (x : ℤ) : ℤ) : ℝ) +
      (k' : ℝ) * (((derivative (Pk P k2)).eval (x : ℤ) : ℤ) : ℝ)) / (b : ℝ) ^ w =
      ∑ i ∈ Finset.range (h + 1), c i * (x : ℝ) ^ i - 0 := by
    intro x
    rw [Polynomial.eval_eq_sum_range' (n := h + 1) (p := derivative (Pk P k1)) (by
      have := claimPQ_eq9_natDegree_dPk P k1; omega)]
    rw [Polynomial.eval_eq_sum_range' (n := h + 1) (p := derivative (Pk P k2)) (by
      have := claimPQ_eq9_natDegree_dPk P k2; omega)]
    push_cast
    rw [sub_zero, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hc]
    ring
  -- Diophantine condition
  have hdio : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ C0 * T ^ K0 * Hn →
      C0 * T ^ K0 * Hn ^ h / (N : ℝ) ^ h < dist1 (q * c h) := by
    intro q hq1 hq
    have hqX : (q : ℝ) ≤ X ^ ρ := by
      calc (q : ℝ) ≤ C0 * T ^ K0 * Hn := hq
        _ ≤ X ^ (ρ / 2) * X ^ (τ * K0) * X ^ τ := by rw [hTK]; gcongr
        _ = X ^ (ρ / 2 + τ * (K0 + 1)) := by
            rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]; ring_nf
        _ ≤ X ^ ρ := hrp _ _ (by linarith)
    have hnd := hgood q hq1 hqX
    set m : ℤ := (q : ℤ) * claimPQ_eq9_topA P k k' k1 k2 with hm
    set Bn : ℤ := (b : ℤ) ^ w with hBn
    have hBpos : 0 < Bn := by rw [hBn]; positivity
    have hBnR : ((Bn : ℤ) : ℝ) = (b : ℝ) ^ w := by rw [hBn]; push_cast; rfl
    have hd1 := claimPQ_eq9_dist1_ndvd m Bn hBpos hnd
    have heq : (q : ℝ) * c h = (m : ℝ) / (Bn : ℝ) := by
      rw [hBnR, hm, hc]; unfold claimPQ_eq9_topA; push_cast; ring
    rw [heq]
    refine lt_of_lt_of_le ?_ hd1
    have hHh : (Hn : ℝ) ^ h ≤ X ^ (τ * h) := by
      calc (Hn : ℝ) ^ h ≤ (X ^ τ) ^ h := pow_le_pow_left₀ (Nat.cast_nonneg _) hHle h
        _ = X ^ (τ * h) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
    have hNh : X ≤ (N : ℝ) ^ h := by rw [hh1, pow_one]; linarith
    have hlhs : C0 * T ^ K0 * Hn ^ h / (N : ℝ) ^ h ≤ X ^ (-(19 / 20 : ℝ)) := by
      rw [div_le_iff₀ (lt_of_lt_of_le hX0 hNh), hTK]
      calc C0 * X ^ (τ * K0) * (Hn : ℝ) ^ h ≤ X ^ (1 / 40 : ℝ) * X ^ (τ * K0) * X ^ (τ * h) := by
            gcongr
        _ = X ^ (1 / 40 + τ * K0 + τ * h) := by rw [Real.rpow_add hX0, Real.rpow_add hX0]
        _ ≤ X ^ (1 / 20 : ℝ) := hrp _ _ (by nlinarith [hτ2])
        _ = X ^ (-(19 / 20 : ℝ)) * X ^ (1 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
        _ = X ^ (-(19 / 20 : ℝ)) * X := by rw [Real.rpow_one]
        _ ≤ X ^ (-(19 / 20 : ℝ)) * (N : ℝ) ^ h := by gcongr
    have hlt : X ^ (-(19 / 20 : ℝ)) < X ^ (-(0.9 : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt hX1 (by norm_num)
    have hgeB : X ^ (-(0.9 : ℝ)) ≤ 1 / (Bn : ℝ) := by
      rw [hBnR, Real.rpow_neg hX0.le, one_div]
      exact inv_anti₀ (by positivity) hbw
    linarith
  have hcount := hPAC N Hn T (Y ^ (-(1 / 4 : ℝ))) 0 c hXT hcond1 hH1
    (Real.rpow_nonneg (le_trans (Real.rpow_nonneg hX00 _) hY) _) hdio
  have hsub : ((Finset.range N).filter (fun x : ℕ => ¬ (Y ^ (-(1 / 4 : ℝ)) ≤
      dist1 (((k : ℝ) * (((derivative (Pk P k1)).eval (x : ℤ) : ℤ) : ℝ) +
        (k' : ℝ) * (((derivative (Pk P k2)).eval (x : ℤ) : ℤ) : ℝ)) / (b : ℝ) ^ w)))).card ≤
      ((Finset.range N).filter (fun t : ℕ =>
        dist1 (∑ i ∈ Finset.range (h + 1), c i * (t : ℝ) ^ i - 0) ≤ Y ^ (-(1 / 4 : ℝ)))).card := by
    refine Finset.card_le_card fun x hx => ?_
    simp only [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    rw [← hpoly x]
    push_neg at hx
    exact hx.2.le
  have hsubR := (Nat.cast_le (α := ℝ)).2 hsub
  have hNpos : (0 : ℝ) < N := by linarith
  set θ := min (θY / 4) (τ / 2) with hθ
  have hY0 : 0 < X ^ θY := by positivity
  have hη : Y ^ (-(1 / 4 : ℝ)) ≤ X ^ (-θ) := by
    calc Y ^ (-(1 / 4 : ℝ)) ≤ (X ^ θY) ^ (-(1 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hY0 hY (by norm_num)
      _ = X ^ (-(θY / 4)) := by rw [← Real.rpow_mul hX0.le]; ring_nf
      _ ≤ X ^ (-θ) := hrp _ _ (by have := min_le_left (θY / 4) (τ / 2); linarith)
  have hHinv : 8 / ((Hn : ℝ) + 1) ≤ 8 * X ^ (-θ) := by
    have e1 : 8 / ((Hn : ℝ) + 1) ≤ 8 / X ^ τ :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hHlt.le
    have e2 : 8 / X ^ τ = 8 * X ^ (-τ) := by rw [Real.rpow_neg hX0.le]; ring
    have e3 : X ^ (-τ) ≤ X ^ (-θ) := hrp _ _ (by have := min_le_right (θY / 4) (τ / 2); linarith)
    linarith
  have hlog : 2 * (1 + Real.log Hn) / T ≤ 6 * X ^ (-θ) := by
    have hl := Real.log_le_rpow_div (Nat.cast_nonneg Hn) (by norm_num : (0 : ℝ) < 1 / 2)
    have hs : (Hn : ℝ) ^ (1 / 2 : ℝ) ≤ X ^ (τ / 2) := by
      calc (Hn : ℝ) ^ (1 / 2 : ℝ) ≤ (X ^ τ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hHle (by norm_num)
        _ = X ^ (τ / 2) := by rw [← Real.rpow_mul hX0.le]; ring_nf
    have h1 : 1 ≤ X ^ (τ / 2) := Real.one_le_rpow hX1.le (by positivity)
    have hTpos : 0 < T := by positivity
    have hsplit : T = X ^ (τ / 2) * X ^ (τ / 2) := by rw [hT, ← Real.rpow_add hX0]; ring_nf
    have e3 : X ^ (-(τ / 2)) ≤ X ^ (-θ) :=
      hrp _ _ (by have := min_le_right (θY / 4) (τ / 2); linarith)
    have e4 : X ^ (-(τ / 2)) * X ^ (τ / 2) = 1 := by
      rw [← Real.rpow_add hX0]; simp
    rw [div_le_iff₀ hTpos, hsplit]
    have : 2 * (1 + Real.log Hn) ≤ 6 * X ^ (τ / 2) := by
      have : Real.log Hn ≤ 2 * X ^ (τ / 2) := by
        calc Real.log Hn ≤ (Hn : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) := hl
          _ ≤ X ^ (τ / 2) / (1 / 2) := by gcongr
          _ = 2 * X ^ (τ / 2) := by ring
      linarith
    have hp : 0 < X ^ (τ / 2) := by positivity
    calc 2 * (1 + Real.log Hn) ≤ 6 * X ^ (τ / 2) := this
      _ = 6 * (X ^ (-(τ / 2)) * X ^ (τ / 2)) * X ^ (τ / 2) := by rw [e4]; ring
      _ ≤ 6 * (X ^ (-θ) * X ^ (τ / 2)) * X ^ (τ / 2) := by gcongr
      _ = 6 * X ^ (-θ) * (X ^ (τ / 2) * X ^ (τ / 2)) := by ring
  have hX : 0 ≤ X ^ (-θ) := by positivity
  calc _ ≤ _ := hsubR
    _ ≤ 2 * Y ^ (-(1 / 4 : ℝ)) * N + 8 * N / ((Hn : ℝ) + 1) + 2 * N * (1 + Real.log Hn) / T :=
        hcount
    _ = (2 * Y ^ (-(1 / 4 : ℝ)) + 8 / ((Hn : ℝ) + 1) + 2 * (1 + Real.log Hn) / T) * N := by
        field_simp
    _ ≤ (2 * X ^ (-θ) + 8 * X ^ (-θ) + 6 * X ^ (-θ)) * N := by gcongr
    _ = 16 * X ^ (-θ) * N := by ring

set_option maxHeartbeats 4000000 in
theorem count2QU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hdd2 : d = 2) (u : ℝ)
    (hu : 0 < u) (θY : ℝ) (hθY : 0 < θY) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ P : ℤ[X], P.natDegree = d → ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ∀ Y : ℝ,
      ((b : ℝ) ^ ν) ^ θY ≤ Y → ∀ (k k' : ℤ) (w : ℕ), (k ≠ 0 ∨ k' ≠ 0) →
        (b : ℝ) ^ w ≤ ((b : ℝ) ^ ν) ^ (0.9 : ℝ) →
        (|(k : ℝ)| + |(k' : ℝ)|) * Y ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w →
        (∑ k1 ∈ Finset.Ico K (2 * K), ∑ k2 ∈ Finset.Ico K (2 * K),
          (((Finset.range (4 * b * b ^ ν)).filter (fun x : ℕ => ¬ (Y ^ (-(1 / 4 : ℝ)) ≤
            dist1 (((k : ℝ) * (((derivative (Pk P k1)).eval (x : ℤ) : ℤ) : ℝ) +
              (k' : ℝ) * (((derivative (Pk P k2)).eval (x : ℤ) : ℤ) : ℝ)) / (b : ℝ) ^ w)))).card
            : ℝ)) / (((4 * b * b ^ ν : ℕ) : ℝ) * (K : ℝ) ^ 2)
          ≤ C * ((b : ℝ) ^ ν) ^ (-θ) := by
  obtain ⟨ρ, hρ, θb, hθb, HB'⟩ := badpairsQU b hb d hdd2 u hu θY hθY
  obtain ⟨θg, hθg, HG'⟩ := count_goodQU b hb d hdd2 θY hθY ρ hρ
  refine ⟨min θb θg, lt_min hθb hθg, ?_⟩
  intro P hPd
  obtain ⟨Cb, hCb, νb, HB⟩ := HB' P hPd
  obtain ⟨νg, HG⟩ := HG' P hPd
  subst hPd
  have hd : P.natDegree = 2 := hdd2
  refine ⟨Cb + 16, by positivity, max νb νg, fun ν hν K hK Y hY k k' w hk hbw hkw => ?_⟩
  have hνb : νb ≤ ν := le_trans (le_max_left _ _) hν
  have hνg : νg ≤ ν := le_trans (le_max_right _ _) hν
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hX1 : 1 ≤ X := one_le_pow₀ hb1
  set N : ℕ := 4 * b * b ^ ν with hNdef
  have hNpos : (0 : ℝ) < N := by
    have : 0 < N := by rw [hNdef]; positivity
    exact_mod_cast this
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
  set I := Finset.Ico K (2 * K) with hI
  have hIc : I.card = K := by rw [hI, Nat.card_Ico]; omega
  set B : ℕ × ℕ → Prop := fun p => ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ ρ ∧
    (b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' p.1 p.2 with hB
  set cnt : ℕ → ℕ → ℝ := fun k1 k2 =>
    (((Finset.range N).filter (fun x : ℕ => ¬ (Y ^ (-(1 / 4 : ℝ)) ≤
      dist1 (((k : ℝ) * (((derivative (Pk P k1)).eval (x : ℤ) : ℤ) : ℝ) +
        (k' : ℝ) * (((derivative (Pk P k2)).eval (x : ℤ) : ℤ) : ℝ)) / (b : ℝ) ^ w)))).card : ℝ)
    with hcnt
  have hpair : ∀ k1 k2, cnt k1 k2 ≤ (if B (k1, k2) then (N : ℝ) else 0) + 16 * X ^ (-θg) * N := by
    intro k1 k2
    have hX0 : 0 ≤ 16 * X ^ (-θg) * N := by positivity
    by_cases hbad : B (k1, k2)
    · rw [if_pos hbad]
      have : cnt k1 k2 ≤ N := by
        simp only [hcnt]
        have := Finset.card_filter_le (Finset.range N) (fun x : ℕ => ¬ (Y ^ (-(1 / 4 : ℝ)) ≤
          dist1 (((k : ℝ) * (((derivative (Pk P k1)).eval (x : ℤ) : ℤ) : ℝ) +
            (k' : ℝ) * (((derivative (Pk P k2)).eval (x : ℤ) : ℤ) : ℝ)) / (b : ℝ) ^ w)))
        rw [Finset.card_range] at this
        exact_mod_cast this
      linarith
    · rw [if_neg hbad, zero_add]
      refine HG ν hνg Y hY k k' w hbw k1 k2 fun q hq1 hqX hdvd => hbad ⟨q, hq1, hqX, hdvd⟩
  have hsum : ∑ k1 ∈ I, ∑ k2 ∈ I, cnt k1 k2 ≤
      ((I ×ˢ I).filter B).card * (N : ℝ) + (K : ℝ) ^ 2 * (16 * X ^ (-θg) * N) := by
    calc ∑ k1 ∈ I, ∑ k2 ∈ I, cnt k1 k2
        ≤ ∑ k1 ∈ I, ∑ k2 ∈ I, ((if B (k1, k2) then (N : ℝ) else 0) + 16 * X ^ (-θg) * N) :=
          Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => hpair k1 k2
      _ = ∑ p ∈ I ×ˢ I, ((if B p then (N : ℝ) else 0) + 16 * X ^ (-θg) * N) :=
          (Finset.sum_product (s := I) (t := I)
            (f := fun p => (if B p then (N : ℝ) else 0) + 16 * X ^ (-θg) * N)).symm
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Finset.card_product,
            hIc]
          push_cast; ring
  have hbadc := HB ν hνb K hK Y hY k k' w hk hkw hbw
  have hbadc' : (((I ×ˢ I).filter B).card : ℝ) ≤ Cb * X ^ (-θb) * (K : ℝ) ^ 2 := hbadc
  have hpow : ∀ e, min θb θg ≤ e → X ^ (-e) ≤ X ^ (-min θb θg) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have a1 := mul_le_mul_of_nonneg_left (hpow θb (min_le_left _ _)) hCb
  have a2 := hpow θg (min_le_right _ _)
  show (∑ k1 ∈ I, ∑ k2 ∈ I, cnt k1 k2) / ((N : ℝ) * (K : ℝ) ^ 2) ≤ (Cb + 16) * X ^ (-min θb θg)
  rw [div_le_iff₀ (by positivity)]
  have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
  have hXg : 0 ≤ X ^ (-θg) := by positivity
  have hXb : 0 ≤ X ^ (-min θb θg) := by positivity
  calc _ ≤ _ := hsum
    _ ≤ Cb * X ^ (-θb) * (K : ℝ) ^ 2 * N + (K : ℝ) ^ 2 * (16 * X ^ (-θg) * N) := by
        gcongr
    _ = (Cb * X ^ (-θb) + 16 * X ^ (-θg)) * ((N : ℝ) * (K : ℝ) ^ 2) := by ring
    _ ≤ (Cb * X ^ (-min θb θg) + 16 * X ^ (-min θb θg)) * ((N : ℝ) * (K : ℝ) ^ 2) := by
        gcongr
    _ = _ := by ring

end

end H4.IntPQU

#print axioms H4.IntPQU.bad_singleQU
#print axioms H4.IntPQU.badpairs_bothQU
#print axioms H4.IntPQU.badpairsQU
#print axioms H4.IntPQU.count_goodQU
#print axioms H4.IntPQU.count2QU
