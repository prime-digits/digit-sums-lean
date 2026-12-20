import Mathlib
import DigitSums.H4.IntPUniformStab
import DigitSums.H4.IntPC_guard

/-!
# G2 pairs: `claimP_guard` with the saving chosen before `P`

`claimP_guard_boxcount`: its saving `τ` (from `poly_arc_count d`, `ε`, `u`) is chosen before `P`
(`guard_boxcountPU`); `claimP_guard_holds`: `c40 = 1`, the margin `ε = χ^{2Hmax+1}η₁` with
`Hmax = ⌈4(3d+2)/Δ⌉` and the saving `min (c4, τ, c_m, c_2)` are chosen before `P`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPU

open H4.Int H4.IntP

noncomputable section

set_option maxHeartbeats 4000000 in
/-- `claimP_guard_boxcount` with `τ` chosen before `P` (and `C_P`). -/
theorem guard_boxcountPU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) (u : ℝ)
    (hu : 0 < u) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → ∀ CP : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K : ℕ,
      ((b : ℝ) ^ ν) ^ u ≤ K → ∀ l : ℕ, (ν : ℝ) ≤ l →
      (b : ℝ) ^ l * ((b : ℝ) ^ ν) ^ ε ≤ (b : ℝ) ^ CP * ((b : ℝ) ^ ν) ^ P.natDegree * (K : ℝ) ^ P.natDegree →
      ∀ θ : ℝ, 0 ≤ θ →
      ∑ k ∈ Ico K (2 * K), (((range (4 * b * b ^ ν)).filter (fun n : ℕ =>
          dist1 ((((Pk P k).eval (n : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ l) ≤ θ)).card : ℝ)
        ≤ K * (4 * b * (b : ℝ) ^ ν) * (2 * θ + C * ((b : ℝ) ^ ν) ^ (-τ)) := by
  obtain ⟨Cp, Kp, hCp, hKp, hPAC⟩ := H4.poly_arc_count d hd
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < b := by linarith
  set ρ : ℝ := min (min ε u) 1 / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρε : ρ ≤ ε / 4 := by
    rw [hρ]; have := min_le_left (min ε u) 1; have := min_le_left ε u; linarith
  have hρu : ρ ≤ u / 4 := by
    rw [hρ]; have := min_le_left (min ε u) 1; have := min_le_right ε u; linarith
  have hρ1 : ρ ≤ 1 / 4 := by rw [hρ]; have := min_le_right (min ε u) 1; linarith
  set κ : ℝ := 4 * (2 * Kp + d + 1) with hκ
  have hκ0 : 0 < κ := by positivity
  set τ' : ℝ := ρ / κ with hτ'
  set τ : ℝ := τ' / κ with hτ
  have hτ'0 : 0 < τ' := by positivity
  have hτ0 : 0 < τ := by positivity
  -- exponent facts
  have hK1 : ∀ s : ℝ, 0 < s → (2 * Kp + d) * (s / κ) ≤ s / 4 := by
    intro s hs
    rw [hκ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hK2 : ∀ s : ℝ, 0 < s → (2 * Kp + 1) * (s / κ) ≤ s / 4 := by
    intro s hs
    rw [hκ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hK3 : ∀ s : ℝ, 0 < s → s / κ ≤ s / 4 := by
    intro s hs
    rw [hκ, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have e1 := hK1 ρ hρ0      -- (2Kp+d) τ' ≤ ρ/4
  have e2 := hK2 τ' hτ'0    -- (2Kp+1) τ ≤ τ'/4
  have e3 := hK1 τ' hτ'0    -- (2Kp+d) τ ≤ τ'/4
  have e4 := hK3 ρ hρ0      -- τ' ≤ ρ/4
  have e5 := hK3 τ' hτ'0    -- τ ≤ τ'/4
  rw [← hτ'] at e1 e4
  rw [← hτ] at e2 e3 e5
  have hKpτ' : 2 * Kp * τ' ≤ ρ / 4 := by nlinarith
  have hKpτ : 2 * Kp * τ ≤ τ' / 4 := by nlinarith
  have hd1τ' : (2 * Kp + 1) * τ' ≤ (2 * Kp + d) * τ' := by nlinarith
  have hd1τ : (2 * Kp + 1) * τ ≤ (2 * Kp + d) * τ := by nlinarith
  refine ⟨τ, hτ0, ?_⟩
  intro P hPd hlead CP
  subst hPd
  set d := P.natDegree with hdd
  set a : ℝ := (P.leadingCoeff : ℝ) with ha
  have ha0 : 0 < a := by rw [ha]; exact_mod_cast hlead
  -- constants
  set C1 : ℝ := 14 + (2 ^ d + 2) * (2 * Cp * (b : ℝ) ^ CP / a + 1) with hC1
  have hC10 : 0 ≤ C1 := by positivity
  -- eventual facts
  obtain ⟨ν1, H1⟩ := claim_guard_tend b hb (2 * τ) (by positivity) 2
  obtain ⟨ν2, H2⟩ := claim_guard_tend b hb (1 - 2 * Kp * τ) (by linarith) Cp
  obtain ⟨ν3, H3⟩ := claim_guard_tend b hb (2 * τ') (by positivity) 2
  obtain ⟨ν4, HH4⟩ := claim_guard_tend b hb (u - 2 * Kp * τ') (by linarith) Cp
  obtain ⟨ν5, H5⟩ := claim_guard_tend b hb (ρ - (2 * Kp + d) * τ') (by linarith) (Cp + 1)
  obtain ⟨ν6, H6⟩ := claim_guard_tend b hb (1 - ((2 * Kp + 1) * τ' + (2 * Kp + 1) * τ))
    (by linarith) (2 * Cp * Cp * a)
  obtain ⟨ν7, H7⟩ := claim_guard_tend b hb (d - τ' - (2 * Kp + d) * τ) (by linarith) Cp
  refine ⟨12 + Cp * C1, by positivity,
    max (max (max ν1 ν2) (max ν3 ν4)) (max (max ν5 ν6) ν7),
    fun ν hν K hK l hl hlK θ hθ => ?_⟩
  have hν1 := H1 ν (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hν)
  have hν2 := H2 ν (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hν)
  have hν3 := H3 ν (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hν)
  have hν4 := HH4 ν (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hν)
  have hν5 := H5 ν (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hν)
  have hν6 := H6 ν (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hν)
  have hν7 := H7 ν (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hν))
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  have hXp : ∀ s c : ℝ, (X ^ s) ^ c = X ^ (s * c) := fun s c => (Real.rpow_mul hX0.le s c).symm
  have hXn : ∀ s : ℝ, ∀ n : ℕ, (X ^ s) ^ n = X ^ (s * n) := by
    intro s n; rw [← Real.rpow_natCast, hXp]
  have hKr : X ^ u ≤ (K : ℝ) := hK
  have hKpos : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hKr
  have hK1n : 1 ≤ K := by
    have : (0 : ℕ) < K := by exact_mod_cast hKpos
    omega
  set N : ℕ := 4 * b * b ^ ν with hN
  have hNr : (N : ℝ) = 4 * b * X := by simp [hN, hX]
  have hXN : X ≤ (N : ℝ) := by rw [hNr]; nlinarith
  have hblX : X ≤ (b : ℝ) ^ l := by
    rw [hX]; exact pow_le_pow_right₀ hb1.le (by exact_mod_cast hl)
  have hbl0 : 0 < (b : ℝ) ^ l := by positivity
  -- x-Weyl parameters
  set T : ℝ := X ^ (2 * τ) with hT
  set H : ℕ := ⌊X ^ τ⌋₊ with hH
  have hXτ1 : 1 ≤ X ^ τ := Real.one_le_rpow hX1 hτ0.le
  have hH1 : 1 ≤ H := (Nat.one_le_floor_iff _).2 hXτ1
  have hHle : (H : ℝ) ≤ X ^ τ := Nat.floor_le (by positivity)
  have hHlt : X ^ τ < (H : ℝ) + 1 := Nat.lt_floor_add_one _
  have hTK : T ^ Kp = X ^ (2 * τ * Kp) := by rw [hT, hXp]
  have hCT : Cp * T ^ Kp ≤ N := by
    rw [hTK]
    have := claimP_guard_mulpow X Cp (2 * τ * Kp) 1 hX0 (by
      have : (1 : ℝ) - 2 * τ * Kp = 1 - 2 * Kp * τ := by ring
      rw [this]; exact hν2)
    rw [Real.rpow_one] at this
    linarith
  set Q : ℝ := Cp * T ^ Kp * H with hQ
  have hQle : Q ≤ Cp * X ^ ((2 * Kp + 1) * τ) := by
    rw [hQ, hTK, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hCp.le
    calc X ^ (2 * τ * Kp) * (H : ℝ) ≤ X ^ (2 * τ * Kp) * X ^ τ :=
          mul_le_mul_of_nonneg_left hHle (by positivity)
      _ = _ := by rw [← Real.rpow_add hX0]; ring_nf
  have hQ0 : 0 ≤ Q := by positivity
  set δ : ℝ := Cp * T ^ Kp * (H : ℝ) ^ d / (N : ℝ) ^ d with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδle : δ ≤ Cp * X ^ ((2 * Kp + d) * τ) / X ^ d := by
    rw [hδ]
    apply div_le_div₀ (by positivity) _ (by positivity) (pow_le_pow_left₀ hX0.le hXN d)
    rw [hTK, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hCp.le
    calc X ^ (2 * τ * Kp) * (H : ℝ) ^ d ≤ X ^ (2 * τ * Kp) * (X ^ τ) ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hHle d) (by positivity)
      _ = _ := by rw [hXn, ← Real.rpow_add hX0]; ring_nf
  have hXd : X ^ d = X ^ (d : ℝ) := (Real.rpow_natCast X d).symm
  have hδτ' : δ ≤ X ^ (-τ') := by
    refine hδle.trans ?_
    rw [div_le_iff₀ (by positivity), hXd, ← Real.rpow_add hX0]
    have := claimP_guard_mulpow X Cp ((2 * Kp + d) * τ) (-τ' + d) hX0 (by
      have : -τ' + (d : ℝ) - (2 * Kp + d) * τ = d - τ' - (2 * Kp + d) * τ := by ring
      rw [this]; exact hν7)
    exact this
  have hδ1 : δ ≤ 1 := hδτ'.trans (Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith))
  -- the error terms of the arc bound
  have herr : ∀ (H0 : ℕ) (s : ℝ), 0 < s → X ^ s < (H0 : ℝ) + 1 → 1 ≤ H0 → (H0 : ℝ) ≤ X ^ s →
      8 / ((H0 : ℝ) + 1) + 2 * (1 + Real.log H0) / X ^ (2 * s) ≤ 12 * X ^ (-s) := by
    intro H0 s hs hlt h1 hle
    have hH1' : (8 : ℝ) / ((H0 : ℝ) + 1) ≤ 8 * X ^ (-s) := by
      rw [Real.rpow_neg hX0.le, div_le_iff₀ (by positivity)]
      calc (8 : ℝ) = 8 * (X ^ s)⁻¹ * X ^ s := by field_simp
        _ ≤ 8 * (X ^ s)⁻¹ * ((H0 : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hlt.le (by positivity)
    have hlog : 1 + Real.log H0 ≤ 2 * X ^ s := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < H0 by exact_mod_cast h1)
      linarith
    have hT2 : X ^ (2 * s) = X ^ s * X ^ s := by rw [← Real.rpow_add hX0]; ring_nf
    have hH2 : 2 * (1 + Real.log H0) / X ^ (2 * s) ≤ 4 * X ^ (-s) := by
      rw [div_le_iff₀ (by positivity), hT2, Real.rpow_neg hX0.le]
      have : 4 * (X ^ s)⁻¹ * (X ^ s * X ^ s) = 4 * X ^ s := by field_simp
      rw [this]; linarith
    linarith
  -- bad multipliers for one `q`
  have hbadq : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Q →
      (((range K).filter (fun j : ℕ =>
        dist1 ((q * a / (b : ℝ) ^ l) * ((K : ℝ) + j) ^ d) ≤ δ)).card : ℝ) ≤ C1 * K * X ^ (-τ') := by
    intro q hq1 hqQ
    have hq1r : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    set β : ℝ := q * a / (b : ℝ) ^ l with hβ
    have hβ0 : 0 < β := by positivity
    by_cases hreg : X ^ ρ ≤ β * (K : ℝ) ^ d
    · -- Weyl in `k`
      set T' : ℝ := X ^ (2 * τ') with hT'
      set H' : ℕ := ⌊X ^ τ'⌋₊ with hH'
      have hXτ'1 : 1 ≤ X ^ τ' := Real.one_le_rpow hX1 hτ'0.le
      have hH'1 : 1 ≤ H' := (Nat.one_le_floor_iff _).2 hXτ'1
      have hH'le : (H' : ℝ) ≤ X ^ τ' := Nat.floor_le (by positivity)
      have hH'lt : X ^ τ' < (H' : ℝ) + 1 := Nat.lt_floor_add_one _
      have hT'K : T' ^ Kp = X ^ (2 * τ' * Kp) := by rw [hT', hXp]
      have hKT : Cp * T' ^ Kp ≤ K := by
        rw [hT'K]
        refine le_trans ?_ hKr
        exact claimP_guard_mulpow X Cp (2 * τ' * Kp) u hX0 (by
          have : u - 2 * τ' * Kp = u - 2 * Kp * τ' := by ring
          rw [this]; exact hν4)
      have hlow : Cp * T' ^ Kp * (H' : ℝ) ^ d < β * (K : ℝ) ^ d := by
        refine lt_of_lt_of_le ?_ hreg
        have h1 : Cp * T' ^ Kp * (H' : ℝ) ^ d ≤ Cp * X ^ ((2 * Kp + d) * τ') := by
          rw [hT'K, mul_assoc]
          apply mul_le_mul_of_nonneg_left _ hCp.le
          calc X ^ (2 * τ' * Kp) * (H' : ℝ) ^ d ≤ X ^ (2 * τ' * Kp) * (X ^ τ') ^ d :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hH'le d) (by positivity)
            _ = _ := by rw [hXn, ← Real.rpow_add hX0]; ring_nf
        have h2 := claimP_guard_mulpow X (Cp + 1) ((2 * Kp + d) * τ') ρ hX0 hν5
        have h3 : 0 < X ^ ((2 * Kp + d) * τ') := by positivity
        linarith
      have hhalf : Cp * T' ^ Kp * H' * β ≤ 1 / 2 := by
        have h1 : Cp * T' ^ Kp * H' ≤ Cp * X ^ ((2 * Kp + 1) * τ') := by
          rw [hT'K, mul_assoc]
          apply mul_le_mul_of_nonneg_left _ hCp.le
          calc X ^ (2 * τ' * Kp) * (H' : ℝ) ≤ X ^ (2 * τ' * Kp) * X ^ τ' :=
                mul_le_mul_of_nonneg_left hH'le (by positivity)
            _ = _ := by rw [← Real.rpow_add hX0]; ring_nf
        have h2 : β ≤ Cp * X ^ ((2 * Kp + 1) * τ) * a / X := by
          rw [hβ]
          apply div_le_div₀ (by positivity) _ hX0 hblX
          exact mul_le_mul_of_nonneg_right (hqQ.trans hQle) ha0.le
        have h3 := claimP_guard_mulpow X (2 * Cp * Cp * a) ((2 * Kp + 1) * τ' + (2 * Kp + 1) * τ)
          1 hX0 hν6
        rw [Real.rpow_one, Real.rpow_add hX0] at h3
        calc Cp * T' ^ Kp * H' * β ≤ Cp * X ^ ((2 * Kp + 1) * τ') * (Cp * X ^ ((2 * Kp + 1) * τ) * a / X) :=
              mul_le_mul h1 h2 hβ0.le (by positivity)
          _ = (2 * Cp * Cp * a * (X ^ ((2 * Kp + 1) * τ') * X ^ ((2 * Kp + 1) * τ))) / X / 2 := by
              field_simp
          _ ≤ X / X / 2 := by gcongr
          _ = 1 / 2 := by rw [div_self hX0.ne']
      have hw := claimP_guard_weyl d hd Cp Kp hCp hPAC K H' T' β δ hν3 hKT hH'1 hδ0 hβ0 hlow hhalf
      have he := herr H' τ' hτ'0 hH'lt hH'1 hH'le
      have hC1' : 14 ≤ C1 := by
        have : (0:ℝ) ≤ (2 ^ d + 2) * (2 * Cp * (b : ℝ) ^ CP / a + 1) := by positivity
        linarith [hC1]
      have hXτ'0 : 0 < X ^ (-τ') := by positivity
      calc _ ≤ 2 * δ * K + 8 * K / (H' + 1) + 2 * K * (1 + Real.log H') / T' := hw
        _ = K * (2 * δ + (8 / ((H' : ℝ) + 1) + 2 * (1 + Real.log H') / X ^ (2 * τ'))) := by
            rw [hT']; ring
        _ ≤ K * (2 * X ^ (-τ') + 12 * X ^ (-τ')) := by
            apply mul_le_mul_of_nonneg_left _ hKpos.le
            linarith
        _ = 14 * (K * X ^ (-τ')) := by ring
        _ ≤ C1 * (K * X ^ (-τ')) := mul_le_mul_of_nonneg_right hC1' (by positivity)
        _ = C1 * K * X ^ (-τ') := by ring
    · -- direct count
      push_neg at hreg
      have hel := claimP_guard_elem d hd K hK1n β δ hβ0 hδ0
      have hdpos : 0 < d := by omega
      have hKd1 : (K : ℝ) ^ d = (K : ℝ) ^ (d - 1) * K := by
        rw [← pow_succ]; congr 1; omega
      -- first factor
      have hf1 : β * (2 * (K : ℝ)) ^ d + δ + 1 ≤ (2 ^ d + 2) * X ^ ρ := by
        have hXρ1 : 1 ≤ X ^ ρ := Real.one_le_rpow hX1 hρ0.le
        rw [mul_pow]
        have : β * (2 ^ d * (K : ℝ) ^ d) = 2 ^ d * (β * (K : ℝ) ^ d) := by ring
        rw [this]
        have : 2 ^ d * (β * (K : ℝ) ^ d) ≤ 2 ^ d * X ^ ρ :=
          mul_le_mul_of_nonneg_left hreg.le (by positivity)
        nlinarith
      -- lower bound `β K^d ≥ a X^ε / (b^CP X^d)`
      have hβK : a * X ^ ε ≤ β * (K : ℝ) ^ d * ((b : ℝ) ^ CP * X ^ d) := by
        have h1 : a * ((b : ℝ) ^ l * X ^ ε) ≤ a * ((b : ℝ) ^ CP * X ^ d * (K : ℝ) ^ d) :=
          mul_le_mul_of_nonneg_left hlK ha0.le
        have h2 : β * (K : ℝ) ^ d * ((b : ℝ) ^ CP * X ^ d) * (b : ℝ) ^ l
            = q * (a * ((b : ℝ) ^ CP * X ^ d * (K : ℝ) ^ d)) := by
          rw [hβ]; field_simp
        have h3 : a * ((b : ℝ) ^ CP * X ^ d * (K : ℝ) ^ d) ≤
            q * (a * ((b : ℝ) ^ CP * X ^ d * (K : ℝ) ^ d)) := by
          have : 0 ≤ a * ((b : ℝ) ^ CP * X ^ d * (K : ℝ) ^ d) := by positivity
          nlinarith
        have h4 : a * X ^ ε * (b : ℝ) ^ l ≤ β * (K : ℝ) ^ d * ((b : ℝ) ^ CP * X ^ d) * (b : ℝ) ^ l := by
          rw [h2]; nlinarith
        exact le_of_mul_le_mul_right h4 hbl0
      have hβK0 : 0 < β * (K : ℝ) ^ d := by positivity
      have hf2 : 2 * δ / (β * (K : ℝ) ^ (d - 1)) ≤
          2 * Cp * (b : ℝ) ^ CP / a * K * X ^ ((2 * Kp + d) * τ - ε) := by
        have hrw : 2 * δ / (β * (K : ℝ) ^ (d - 1)) = 2 * δ * K / (β * (K : ℝ) ^ d) := by
          rw [hKd1]; field_simp
        rw [hrw, div_le_iff₀ hβK0]
        have hδX : δ * X ^ d ≤ Cp * X ^ ((2 * Kp + d) * τ) := by
          have := hδle; rw [le_div_iff₀ (by positivity)] at this; exact this
        have hsplit : X ^ ((2 * Kp + d) * τ - ε) * X ^ ε = X ^ ((2 * Kp + d) * τ) := by
          rw [← Real.rpow_add hX0]; ring_nf
        -- multiply hβK by the positive factor
        have hfac : 0 ≤ 2 * Cp * (b : ℝ) ^ CP / a * K * X ^ ((2 * Kp + d) * τ - ε) := by positivity
        have key := mul_le_mul_of_nonneg_left hβK hfac
        have lhs : 2 * Cp * (b : ℝ) ^ CP / a * K * X ^ ((2 * Kp + d) * τ - ε) * (a * X ^ ε)
            = 2 * K * (b : ℝ) ^ CP * (Cp * X ^ ((2 * Kp + d) * τ)) := by
          rw [← hsplit]; field_simp
        rw [lhs] at key
        have hbc : 0 < (b : ℝ) ^ CP := by positivity
        have : 2 * δ * K * ((b : ℝ) ^ CP * X ^ d) ≤ 2 * K * (b : ℝ) ^ CP * (Cp * X ^ ((2 * Kp + d) * τ)) := by
          have := mul_le_mul_of_nonneg_left hδX (show 0 ≤ 2 * (K : ℝ) * (b : ℝ) ^ CP by positivity)
          nlinarith
        have hpos : 0 < (b : ℝ) ^ CP * X ^ d := by positivity
        have h5 : 2 * δ * K * ((b : ℝ) ^ CP * X ^ d) ≤
            2 * Cp * (b : ℝ) ^ CP / a * K * X ^ ((2 * Kp + d) * τ - ε) * (β * (K : ℝ) ^ d) *
              ((b : ℝ) ^ CP * X ^ d) := by
          calc _ ≤ _ := this
            _ ≤ _ := by rw [mul_assoc _ (β * (K : ℝ) ^ d)]; linarith
        exact le_of_mul_le_mul_right h5 hpos
      -- combine
      have hexp1 : X ^ ρ * X ^ ((2 * Kp + d) * τ - ε) ≤ X ^ (-τ') := by
        rw [← Real.rpow_add hX0]
        exact Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith)
      have hexp2 : X ^ ρ ≤ K * X ^ (-τ') := by
        have : X ^ ρ * X ^ τ' ≤ X ^ u := by
          rw [← Real.rpow_add hX0]
          exact Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith)
        have h2 : X ^ ρ = X ^ ρ * X ^ τ' * X ^ (-τ') := by
          rw [mul_assoc, ← Real.rpow_add hX0]; simp
        rw [h2]
        exact mul_le_mul_of_nonneg_right (this.trans hKr) (by positivity)
      set A1 : ℝ := 2 * Cp * (b : ℝ) ^ CP / a with hA1
      have hA10 : 0 ≤ A1 := by positivity
      have hC1' : (2 ^ d + 2) * (A1 + 1) ≤ C1 := by linarith [hC1]
      calc _ ≤ (β * (2 * (K : ℝ)) ^ d + δ + 1) * (2 * δ / (β * (K : ℝ) ^ (d - 1)) + 1) := hel
        _ ≤ ((2 ^ d + 2) * X ^ ρ) * (A1 * K * X ^ ((2 * Kp + d) * τ - ε) + 1) :=
            mul_le_mul hf1 (by linarith) (by positivity) (by positivity)
        _ = (2 ^ d + 2) * (A1 * K * (X ^ ρ * X ^ ((2 * Kp + d) * τ - ε)) + X ^ ρ) := by ring
        _ ≤ (2 ^ d + 2) * (A1 * K * X ^ (-τ') + K * X ^ (-τ')) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have := mul_le_mul_of_nonneg_left hexp1 (show 0 ≤ A1 * K by positivity)
            linarith
        _ = (2 ^ d + 2) * (A1 + 1) * (K * X ^ (-τ')) := by ring
        _ ≤ C1 * (K * X ^ (-τ')) := mul_le_mul_of_nonneg_right hC1' (by positivity)
        _ = C1 * K * X ^ (-τ') := by ring
  -- assembly over `k = K + j`
  rw [Finset.sum_Ico_eq_sum_range, show 2 * K - K = K by omega]
  set c : ℕ → ℕ → ℝ := fun j i => (P.coeff i : ℝ) * (((K + j : ℕ) : ℝ)) ^ i / (b : ℝ) ^ l with hc
  have hcd : ∀ j, c j d = a * ((K : ℝ) + j) ^ d / (b : ℝ) ^ l := by
    intro j; simp only [hc, ha, hdd, Polynomial.leadingCoeff]; push_cast; ring
  set good : ℕ → Prop := fun j => ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Q → δ < dist1 (q * c j d) with hgood
  have hfil : ∀ j, ((range N).filter (fun n : ℕ =>
      dist1 ((((Pk P (K + j)).eval (n : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ l) ≤ θ)) =
      (range N).filter (fun n : ℕ => dist1 (∑ i ∈ Finset.range (d + 1), c j i * (n : ℝ) ^ i - 0) ≤ θ) := by
    intro j
    refine Finset.filter_congr fun n _ => ?_
    have : ((((Pk P (K + j)).eval (n : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ l) =
        ∑ i ∈ Finset.range (d + 1), c j i * (n : ℝ) ^ i - 0 := by
      rw [claimP_guard_Pk_eval, Polynomial.eval_eq_sum_range, sub_zero]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hc]; push_cast
      simp only [mul_pow]; ring
    rw [this]
  have hone : ∀ j, (((range N).filter (fun n : ℕ =>
      dist1 ((((Pk P (K + j)).eval (n : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ l) ≤ θ)).card : ℝ) ≤
      (N : ℝ) * (2 * θ + 12 * X ^ (-τ)) + (N : ℝ) * (if good j then 0 else 1) := by
    intro j
    by_cases hg : good j
    · rw [if_pos hg, hfil j]
      have h := hPAC N H T θ 0 (c j) hν1 hCT hH1 hθ hg
      have he := herr H τ hτ0 hHlt hH1 hHle
      have hN0 : (0 : ℝ) ≤ N := by positivity
      calc _ ≤ 2 * θ * N + 8 * N / (H + 1) + 2 * N * (1 + Real.log H) / T := h
        _ = N * (2 * θ + (8 / ((H : ℝ) + 1) + 2 * (1 + Real.log H) / X ^ (2 * τ))) := by
            rw [hT]; ring
        _ ≤ N * (2 * θ + 12 * X ^ (-τ)) := by
            apply mul_le_mul_of_nonneg_left _ hN0; linarith
        _ = _ := by ring
    · rw [if_neg hg]
      have h1 : (((range N).filter (fun n : ℕ =>
          dist1 ((((Pk P (K + j)).eval (n : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ l) ≤ θ)).card : ℝ) ≤ N := by
        have := Finset.card_filter_le (range N) (fun n : ℕ =>
          dist1 ((((Pk P (K + j)).eval (n : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ l) ≤ θ)
        rw [Finset.card_range] at this
        exact_mod_cast this
      have : (0 : ℝ) ≤ (N : ℝ) * (2 * θ + 12 * X ^ (-τ)) := by positivity
      linarith
  -- the bad multipliers
  set B : Finset ℕ := (range K).filter (fun j => ¬ good j) with hB
  have hBsub : B ⊆ (Finset.Icc 1 ⌊Q⌋₊).biUnion (fun q => (range K).filter (fun j : ℕ =>
        dist1 ((q * a / (b : ℝ) ^ l) * ((K : ℝ) + j) ^ d) ≤ δ)) := by
    intro j hj
    rw [hB, Finset.mem_filter] at hj
    obtain ⟨hjK, hjg⟩ := hj
    simp only [hgood, not_forall, not_lt] at hjg
    obtain ⟨q, hq1, hqQ, hq⟩ := hjg
    rw [Finset.mem_biUnion]
    refine ⟨q, Finset.mem_Icc.2 ⟨hq1, Nat.le_floor hqQ⟩, Finset.mem_filter.2 ⟨hjK, ?_⟩⟩
    rw [hcd] at hq
    have : (q * a / (b : ℝ) ^ l) * ((K : ℝ) + j) ^ d = (q : ℝ) * (a * ((K : ℝ) + j) ^ d / (b : ℝ) ^ l) := by
      ring
    rw [this]; exact hq
  have hBcard : (B.card : ℝ) ≤ Cp * C1 * K * X ^ (-τ) := by
    have h1 := Finset.card_le_card hBsub
    have h2 := Finset.card_biUnion_le (s := Finset.Icc 1 ⌊Q⌋₊) (t := fun q => (range K).filter
      (fun j : ℕ => dist1 ((q * a / (b : ℝ) ^ l) * ((K : ℝ) + j) ^ d) ≤ δ))
    have h3 : (B.card : ℝ) ≤ ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (((range K).filter (fun j : ℕ =>
        dist1 ((q * a / (b : ℝ) ^ l) * ((K : ℝ) + j) ^ d) ≤ δ)).card : ℝ) := by
      exact_mod_cast h1.trans h2
    have h4 : ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (((range K).filter (fun j : ℕ =>
        dist1 ((q * a / (b : ℝ) ^ l) * ((K : ℝ) + j) ^ d) ≤ δ)).card : ℝ) ≤
        ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, C1 * K * X ^ (-τ') := by
      refine Finset.sum_le_sum fun q hq => ?_
      rw [Finset.mem_Icc] at hq
      exact hbadq q hq.1 ((Nat.cast_le.2 hq.2).trans (Nat.floor_le hQ0))
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h4
    have h5 : ((⌊Q⌋₊ + 1 - 1 : ℕ) : ℝ) ≤ Cp * X ^ ((2 * Kp + 1) * τ) := by
      rw [show ⌊Q⌋₊ + 1 - 1 = ⌊Q⌋₊ by omega]
      exact (Nat.floor_le hQ0).trans hQle
    have h6 : X ^ ((2 * Kp + 1) * τ) * X ^ (-τ') ≤ X ^ (-τ) := by
      rw [← Real.rpow_add hX0]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have h7 : ((⌊Q⌋₊ + 1 - 1 : ℕ) : ℝ) * (C1 * K * X ^ (-τ')) ≤
        Cp * X ^ ((2 * Kp + 1) * τ) * (C1 * K * X ^ (-τ')) :=
      mul_le_mul_of_nonneg_right h5 (by positivity)
    have h8 : Cp * X ^ ((2 * Kp + 1) * τ) * (C1 * K * X ^ (-τ')) =
        Cp * C1 * K * (X ^ ((2 * Kp + 1) * τ) * X ^ (-τ')) := by ring
    have h9 : Cp * C1 * K * (X ^ ((2 * Kp + 1) * τ) * X ^ (-τ')) ≤ Cp * C1 * K * X ^ (-τ) :=
      mul_le_mul_of_nonneg_left h6 (by positivity)
    linarith
  have hsumB : ∑ j ∈ range K, (N : ℝ) * (if good j then 0 else 1) = N * B.card := by
    rw [← Finset.mul_sum, hB, Finset.natCast_card_filter]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hg : good j <;> simp [hg]
  calc ∑ j ∈ range K, (((range N).filter (fun n : ℕ =>
          dist1 ((((Pk P (K + j)).eval (n : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ l) ≤ θ)).card : ℝ)
      ≤ ∑ j ∈ range K, ((N : ℝ) * (2 * θ + 12 * X ^ (-τ)) + (N : ℝ) * (if good j then 0 else 1)) :=
        Finset.sum_le_sum fun j _ => hone j
    _ = K * ((N : ℝ) * (2 * θ + 12 * X ^ (-τ))) + N * B.card := by
        rw [Finset.sum_add_distrib, hsumB, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ K * ((N : ℝ) * (2 * θ + 12 * X ^ (-τ))) + N * (Cp * C1 * K * X ^ (-τ)) := by
        have : (0 : ℝ) ≤ N := by positivity
        nlinarith
    _ = K * (4 * b * X) * (2 * θ + (12 + Cp * C1) * X ^ (-τ)) := by rw [hNr]; ring

/-- `claimP_guard`, uniform form: `c40` and, for each `c4 < c40`, the saving before `P`. -/
def GuardPU (b d : ℕ) (u : ℝ) : Prop :=
  PRegimeU d (fun pp => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 → c4 < c40 → ∃ c : ℝ, 0 < c ∧
    ForPPU b d u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ ii : Bool, ∀ l : ℕ, (1.79 : ℝ) * ν ≤ l →
          (l : ℝ) + (pcs ν K).base.wd ((pcs ν K).H - 1) ≤ (pcs ν K).top →
          ∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox, ∑ x ∈ Finset.range (pcs ν K).xN,
            ∑ M ∈ (pcs ν K).base.Mset, (pcs ν K).jw x M k1 k2 *
            ((((pcs ν K).base.ubox ×ˢ Finset.range (pcs ν K).base.Y).filter (fun uy =>
              dist1 ((((Pk P (kOf k1 k2 ii)).eval ((pcs ν K).base.pos x M uy.1 uy.2) : ℤ) : ℝ) /
                (b : ℝ) ^ l) ≤ ((b : ℝ) ^ ν) ^ (-c4))).card : ℝ) /
              ((∏ h : Fin (pcs ν K).H, ((pcs ν K).base.R h : ℝ)) * (pcs ν K).base.Y)
          ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

set_option maxHeartbeats 4000000 in
/-- **PROVED**: `GuardPU` (proof of `claimP_guard_holds`, savings before `P`). -/
theorem guardPU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd3 : 3 ≤ d) (u : ℝ) (hu : 0 < u) :
    GuardPU b d u := by
  have hms := pregimeU_and (massPU_holds b hb d hd3 u hu) (stabilityPU_holds b hb d hd3 u hu)
  intro m E hE a0 c0 l' ha hc0
  obtain ⟨k0, hk⟩ := hms m E hE a0 c0 l' ha hc0
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk1 hk2
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set Δk : ℝ := 2 * lam d / (m : ℝ) ^ k with hΔk
  have hΔk0 : 0 < Δk := by rw [hΔk]; unfold lam; positivity
  refine ⟨min η0 (min (1 / 2) (Δk / 10)), lt_min hη0 (lt_min (by norm_num) (by positivity)),
    fun η1 hη1 hη1' => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 hη1 (lt_of_lt_of_le hη1' (min_le_left _ _))
  have hη1Δ : η1 ≤ Δk / 10 :=
    (lt_of_lt_of_le hη1' (le_trans (min_le_right _ _) (min_le_right _ _))).le
  refine ⟨min χ0 1, lt_min hχ0 one_pos, fun χ hχ hχ' => ?_⟩
  obtain ⟨⟨cm, hcm, Gm⟩, ⟨c2, hc2, Gs⟩⟩ := G χ hχ (lt_of_lt_of_le hχ' (min_le_left _ _))
  have hχ1 : χ ≤ 1 := (lt_of_lt_of_le hχ' (min_le_right _ _)).le
  set Hmax : ℕ := ⌈4 * (3 * (d : ℝ) + 2) / Δk⌉₊ with hHmax
  set ε : ℝ := χ * χ ^ (2 * Hmax) * η1 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨τ, hτ, Hg0⟩ := guard_boxcountPU b hb d (by omega) ε hε0 u hu
  refine ⟨1, one_pos, fun c4 hc4 _ => ?_⟩
  set c : ℝ := min (min c4 τ) (min cm c2) with hc
  have hc0' : 0 < c := lt_min (lt_min hc4 hτ) (lt_min hcm hc2)
  refine ⟨c, hc0', ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  have hd : 3 ≤ P.natDegree := hd3
  dsimp only [pwithCP] at hbands
  obtain ⟨Cm, hCm, νm, Hm⟩ := Gm P rfl hlead CP hCP ν1 bands hbands
  obtain ⟨C2, hC2, νs, Hs⟩ := Gs P rfl hlead CP hCP ν1 bands hbands
  set pp : PPrm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpp
  have hDl : ∀ ν K, Dl P.natDegree (pp.at b ν K) = Δk := fun ν K => rfl
  have hHb : ∀ ν, ν1 ≤ ν → CP + 1 ≤ ν → ∀ K, Kok b u ν K → (bands ν K).H ≤ Hmax := by
    intro ν hν hCPν K hK
    obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hbands ν hν K hK
    rw [hDl] at hlen
    have tele : ∀ n, n < (bands ν K).H → ∑ h ∈ Finset.range (n + 1),
        (((bands ν K).top h : ℝ) - (bands ν K).bot h) = (bands ν K).top n - (bands ν K).bot 0 := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [Finset.sum_range_succ, ih (by omega), hcont n (by omega)]
        ring
    have hsum := tele ((bands ν K).H - 1) (by omega)
    rw [show (bands ν K).H - 1 + 1 = (bands ν K).H by omega, htop, hbot] at hsum
    have hlow : ∀ h ∈ Finset.range (bands ν K).H,
        Δk * ν / 4 ≤ ((bands ν K).top h : ℝ) - (bands ν K).bot h :=
      fun h hh => (hlen h (Finset.mem_range.1 hh)).1
    have hcn := Finset.card_nsmul_le_sum _ _ _ hlow
    rw [Finset.card_range, nsmul_eq_mul, hsum] at hcn
    have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast (by omega : 1 ≤ ν)
    have hCPr : (CP : ℝ) + 1 ≤ ν := by exact_mod_cast hCPν
    obtain ⟨ht0, ht2⟩ := tv_bounds hb (by omega) (Kok_one_le hb hu hK) hK.2
    have hceil : ((⌈(P.natDegree : ℝ) * (1 + tv b ν K) * ν⌉₊ : ℕ) : ℝ)
        ≤ (P.natDegree : ℝ) * (1 + tv b ν K) * ν + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have htv : (P.natDegree : ℝ) * (1 + tv b ν K) * ν ≤ 3 * (P.natDegree : ℝ) * ν := by
      have : (1 + tv b ν K) ≤ 3 := by linarith
      have h0 : (0 : ℝ) ≤ P.natDegree * ν := by positivity
      nlinarith
    have hA : (0 : ℝ) ≤ ((2 * Aex ν : ℕ) : ℝ) := by positivity
    unfold topP at hcn
    push_cast at hcn hA hceil
    have hCPe : (((pp.at b ν K).CP : ℕ) : ℝ) = CP := rfl
    rw [hCPe] at hcn
    have key : ((bands ν K).H : ℝ) * (Δk * ν) ≤ 4 * ((3 * (P.natDegree : ℝ) + 2) * ν) := by
      nlinarith
    have hle : ((bands ν K).H : ℝ) ≤ 4 * (3 * (P.natDegree : ℝ) + 2) / Δk := by
      rw [le_div_iff₀ hΔk0]
      have hν0 : (0 : ℝ) < ν := by linarith
      nlinarith
    exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))
  obtain ⟨Cg, hCg, νg, Hg⟩ := Hg0 P rfl hlead (CP + 1)
  refine ⟨2 + Cg + Cm + C2, by positivity,
    max (max ν1 (CP + 1)) (max νg (max νm νs)), fun ν hν K hK ii l hl1 hl2 => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP + 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνg : νg ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνm : νm ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνs : νs ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  set pc : PCtx := ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ with hpc
  -- box coordinates within the stability range
  have hRb : ∀ h : ℕ, (pc.base.R h : ℝ) ≤ X ^ (Δk / 10) := by
    intro h
    have hηh : pc.base.η h ≤ Δk / 10 := by
      show χ ^ (2 * h) * η1 ≤ Δk / 10
      have : χ ^ (2 * h) ≤ 1 := pow_le_one₀ hχ.le hχ1
      nlinarith
    calc (pc.base.R h : ℝ) ≤ X ^ pc.base.η h := Nat.floor_le (Real.rpow_nonneg hX0.le _)
      _ ≤ X ^ (Δk / 10) := Real.rpow_le_rpow_of_exponent_le hX1 hηh
  have hstab : ∀ uu ∈ pc.base.ubox, ∀ y < pc.base.Y, ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
      ∑ x ∈ Ico (-(pc.Xn : ℤ)) (pc.xN + pc.Xn), ∑ M ∈ pc.base.Mset,
      |pc.Wext 1 (pc.base.pos x M uu y) M k1 k2 - pc.Wext 1 x M k1 k2| / pc.Z 1 /
        ((pc.xN : ℝ) * pc.base.Mset.card * (pc.K : ℝ) ^ 2) ≤ C2 * X ^ (-c2) := by
    intro uu huu y hy
    rw [Ctx.ubox, Fintype.mem_piFinset] at huu
    refine Hs ν hνs K hK (fun h _ _ _ => (uu h : ℤ)) (fun _ _ _ => (y : ℤ))
      (fun h _ _ _ => ?_) (fun _ _ _ => ?_)
    · have h1 : ((uu h : ℤ) : ℝ) ≤ pc.base.R h := by
        have := Finset.mem_range.1 (huu h)
        exact_mod_cast this.le
      rw [abs_of_nonneg (by positivity)]
      exact h1.trans (hRb h)
    · have h1 : ((y : ℤ) : ℝ) ≤ pc.base.Y := by exact_mod_cast hy.le
      rw [abs_of_nonneg (by positivity)]
      exact h1.trans (hRb _)
  have hmass := (Hm ν hνm K hK).2
  -- the lower edge is at distance `≥ εν` below the top
  have hHν : (bands ν K).H ≤ Hmax := hHb ν hν1 hνCP K hK
  have hwd : ε * ν ≤ pc.base.wd (pc.H - 1) := by
    show χ * χ ^ (2 * Hmax) * η1 * ν ≤ χ * (χ ^ (2 * ((bands ν K).H - 1)) * η1) * ν
    have : χ ^ (2 * Hmax) ≤ χ ^ (2 * ((bands ν K).H - 1)) :=
      pow_le_pow_of_le_one hχ.le hχ1 (by omega)
    have hνr : (0 : ℝ) ≤ ν := by positivity
    have := mul_le_mul_of_nonneg_left this hχ.le
    have := mul_le_mul_of_nonneg_right this hη1.le
    have := mul_le_mul_of_nonneg_right this hνr
    nlinarith
  have hl1' : (ν : ℝ) ≤ l := by
    have : (0 : ℝ) ≤ ν := by positivity
    linarith
  obtain ⟨ht0, -⟩ := tv_bounds hb (by omega) hK1 hK.2
  have htop := claimP_guard_top b ν K l CP P.natDegree hb (by omega) hK1 ε ht0 (by
    have h2 : (l : ℝ) + pc.base.wd (pc.H - 1) ≤ pc.top := hl2
    have h3 : (pc.top : ℝ) = (⌈(P.natDegree : ℝ) * (1 + tv b ν K) * ν⌉₊ : ℝ) + CP := by
      show ((topP P.natDegree ν (tv b ν K) CP : ℕ) : ℝ) = _
      unfold topP; push_cast; ring
    linarith)
  have hθ0 : (0 : ℝ) ≤ X ^ (-c4) := by positivity
  have hbox := Hg ν hνg K hK.1 l hl1' (by
    have : (b : ℝ) ^ (CP + 1) * ((b : ℝ) ^ ν) ^ P.natDegree * (K : ℝ) ^ P.natDegree =
      (b : ℝ) ^ (CP + 1) * ((b : ℝ) ^ ν) ^ P.natDegree * (K : ℝ) ^ P.natDegree := rfl
    exact htop) (X ^ (-c4)) hθ0
  have hkc : pc.kbox.card = K := by
    show (Finset.Ico K (2 * K)).card = K
    simp; omega
  have hred : ∀ f : ℕ → ℝ, ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, f (kOf k1 k2 ii) =
      K * ∑ k ∈ pc.kbox, f k := by
    intro f
    cases ii
    · simp only [kOf, Bool.false_eq_true, if_false, Finset.sum_const, hkc, nsmul_eq_mul]
      rw [Finset.mul_sum]
    · simp only [kOf, if_true]
      rw [Finset.sum_const, hkc, nsmul_eq_mul]
  have hxN : (pc.xN : ℝ) = 4 * b * X := by
    show ((4 * b * b ^ ν : ℕ) : ℝ) = _
    push_cast; rfl
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK1
  have hcount : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, (((range pc.xN).filter (fun n : ℕ =>
      dist1 ((((Pk pc.P (kOf k1 k2 ii)).eval (n : ℤ) : ℤ) : ℝ) / (pc.b : ℝ) ^ l) ≤ X ^ (-c4))).card : ℝ) *
        ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹ ≤ 2 * X ^ (-c4) + Cg * X ^ (-τ) := by
    rw [hred (fun k => (((range pc.xN).filter (fun n : ℕ =>
      dist1 ((((Pk pc.P k).eval (n : ℤ) : ℤ) : ℝ) / (pc.b : ℝ) ^ l) ≤ X ^ (-c4))).card : ℝ) *
        ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹), ← Finset.sum_mul]
    have hb' : ∑ k ∈ pc.kbox, (((range pc.xN).filter (fun n : ℕ =>
      dist1 ((((Pk pc.P k).eval (n : ℤ) : ℤ) : ℝ) / (pc.b : ℝ) ^ l) ≤ X ^ (-c4))).card : ℝ)
        ≤ K * (4 * b * X) * (2 * X ^ (-c4) + Cg * X ^ (-τ)) := hbox
    have hKK : (pc.K : ℝ) = K := rfl
    have key : ∀ S A : ℝ, S ≤ K * (4 * b * X) * A →
        (K : ℝ) * (S * ((4 * b * X) * (K : ℝ) ^ 2)⁻¹) ≤ A := by
      intro S A h
      have hN : (0 : ℝ) < 4 * b * X := by positivity
      have e : (K : ℝ) * (S * ((4 * b * X) * (K : ℝ) ^ 2)⁻¹) = S / ((4 * b * X) * K) := by
        field_simp
      rw [e, div_le_iff₀ (by positivity)]
      calc S ≤ K * (4 * b * X) * A := h
        _ = A * ((4 * b * X) * K) := by ring
    rw [hxN, hKK]
    exact key _ _ hb'
  have hmain := claimP_guard_main pc ii l (X ^ (-c4)) (Cm * X ^ (-cm)) (C2 * X ^ (-c2))
    (2 * X ^ (-c4) + Cg * X ^ (-τ)) hmass hstab hcount (by positivity)
  refine le_trans hmain ?_
  have hpow : ∀ a : ℝ, c ≤ a → X ^ (-a) ≤ X ^ (-c) := fun a ha =>
    Real.rpow_le_rpow_of_exponent_le hX1 (neg_le_neg ha)
  have e1 := hpow c4 (le_trans (min_le_left _ _) (min_le_left _ _))
  have e2 := hpow τ (le_trans (min_le_left _ _) (min_le_right _ _))
  have e3 := hpow cm (le_trans (min_le_right _ _) (min_le_left _ _))
  have e4 := hpow c2 (le_trans (min_le_right _ _) (min_le_right _ _))
  have f2 := mul_le_mul_of_nonneg_left e2 hCg
  have f3 := mul_le_mul_of_nonneg_left e3 hCm
  have f4 := mul_le_mul_of_nonneg_left e4 hC2
  nlinarith

end

end H4.IntPU

#print axioms H4.IntPU.guard_boxcountPU
#print axioms H4.IntPU.guardPU_holds
