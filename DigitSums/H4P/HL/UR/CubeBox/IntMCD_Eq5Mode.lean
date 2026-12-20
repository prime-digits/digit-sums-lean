import DigitSums.H4.IntUniform

/-!
# Duet D (20 Dec): `Eq5MCP`, part 1 — INT (5)'s mode bound for an abstract coefficient array

`H4.IntU.eq5_modeU` (one corner) bounds `Σ_{x < 4X} Σ_M e(Φ(x, M))` for a polynomial phase
`Φ = Σ cf i l x^i M^l` whose coefficient of `x^{d-3} M^2` lies in the window
`1/(2 b^B) ≤ |cf (d-3) 2| ≤ 2|G|`, `|G| ≤ X^{1/100} X^{1/500} |c'| / b^B`; it is the only coefficient
that the argument (INT (3) on the `(x, M)` box, `claim_eq5_box2`) reads. The second half of
its proof uses nothing else about INT's weight. `eq5_mode_abs` (PROVED) is that half with the
window as a hypothesis: the saving `τ₀` depends on `b, d` only, the threshold `ν` on the
constant `K₁` (here `2|c'|`, so `ν` after `P`, which is allowed). No new mathematics.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMCD

open H4 H4.Int H4.IntU
open scoped Classical

/-- the `M`-range of INT §4 at scale `ν` (`Ctx.Mset` written without the context). -/
noncomputable def MsetN (b d ν : ℕ) : Finset ℕ :=
  Finset.Icc ⌈((b : ℝ) ^ ν) ^ mu d⌉₊ ⌊2 * ((b : ℝ) ^ ν) ^ mu d⌋₊

set_option maxHeartbeats 4000000 in
/-- **PROVED** (second half of `IntU.eq5_modeU`, abstract coefficient array): if the coefficient
of `x^{d-3} M^2` of a polynomial phase lies in the window `[1/(2 b^B), K₁ X^{0.012}/b^B]`, the
`(x, M)` sum of the phase is at most `X^{-τ₀}` of trivial. -/
theorem eq5_mode_abs (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) :
    ∃ τ0 : ℝ, 0 < τ0 ∧ ∀ K1 : ℝ, 0 ≤ K1 → ∃ νm : ℕ, ∀ ν, νm ≤ ν → ∀ bB : ℝ, 0 < bB →
      bB ≤ ((b : ℝ) ^ ν) ^ (1 / 2 : ℝ) → (d = 3 → bB ≤ ((b : ℝ) ^ ν) ^ (1 / 20 : ℝ)) →
      ((b : ℝ) ^ ν) ^ (1 / 20 : ℝ) ≤ b * bB →
      ∀ cf : ℕ → ℕ → ℝ, 1 / (2 * bB) ≤ |cf (d - 3) 2| →
        |cf (d - 3) 2| ≤ K1 * ((b : ℝ) ^ ν) ^ (12 / 1000 : ℝ) / bB →
        ‖∑ x ∈ Finset.range (4 * b ^ ν), ∑ M ∈ MsetN b d ν,
            Spec.e (∑ i ∈ Finset.range (d + 1), ∑ l ∈ Finset.range (d + 1),
              cf i l * (x : ℝ) ^ i * (M : ℝ) ^ l)‖
          ≤ ((4 * b ^ ν : ℕ) : ℝ) * ((MsetN b d ν).card : ℝ) * ((b : ℝ) ^ ν) ^ (-τ0) := by
  obtain ⟨C, K, hC, hK, Hbox⟩ := claim_eq5_box2 d
  have hd3 : 3 ≤ d := hd
  have hlam0 : 0 < lam d := by unfold lam; positivity
  have hμ0 : 0 < mu d := by unfold mu; split_ifs <;> [norm_num; exact hlam0]
  have hlam1 : lam d ≤ 1 / 3000 := by
    unfold lam; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
    nlinarith
  have hμ1 : mu d ≤ 1 / 20 := by unfold mu; split_ifs <;> [norm_num; linarith]
  set θ : ℝ := mu d / 2 with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 / 40 := by rw [hθ]; linarith
  refine ⟨θ / K, by positivity, fun K1 hK1 => ?_⟩
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  obtain ⟨ν1, H1⟩ := claim_eq5_large b hb (θ / K) (by positivity) 2
  obtain ⟨ν2, H2⟩ := claim_eq5_large b hb (1 - θ) (by linarith) C
  obtain ⟨ν3, H3⟩ := claim_eq5_large b hb (mu d) hμ0 3
  obtain ⟨ν4, H4⟩ := claim_eq5_large b hb θ hθ0 (2 * C)
  obtain ⟨ν6, H6⟩ := claim_eq5_large b hb (13 / 1000) (by norm_num) (2 * C * K1 * b)
  obtain ⟨ν7, H7⟩ := claim_eq5_large b hb (1 / 40) (by norm_num) (8 * C + 1)
  refine ⟨ν1 + ν2 + ν3 + ν4 + ν6 + ν7 + 2, ?_⟩
  intro ν hν bB hbB0 hBhalf hB3 hBlow cf hcf_lo hcf_hi
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hbR
  have hX0 : 0 < X := by linarith
  have hT2 : 2 ≤ X ^ (θ / K) := H1 ν (by omega)
  have hCX : C ≤ X ^ (1 - θ) := H2 ν (by omega)
  have h2C : 2 * C ≤ X ^ θ := H4 ν (by omega)
  have hY3 : 3 ≤ X ^ (mu d) := H3 ν (by omega)
  have hW6 : 2 * C * K1 * b ≤ X ^ (13 / 1000 : ℝ) := H6 ν (by omega)
  have hW7 : 8 * C + 1 ≤ X ^ (1 / 40 : ℝ) := H7 ν (by omega)
  have rp : ∀ s t : ℝ, X ^ s * X ^ t = X ^ (s + t) := fun s t => (Real.rpow_add hX0 s t).symm
  have rmono : ∀ s t : ℝ, s ≤ t → X ^ s ≤ X ^ t := fun s t hst =>
    Real.rpow_le_rpow_of_exponent_le hX1 hst
  have rpos : ∀ s : ℝ, 0 < X ^ s := fun s => Real.rpow_pos_of_pos hX0 s
  -- the M-range
  set Y : ℝ := X ^ (mu d) with hY
  set p : ℕ := ⌈Y⌉₊ with hp
  set q : ℕ := ⌊2 * Y⌋₊ with hq
  have hMset : MsetN b d ν = Finset.Icc p q := rfl
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1 hμ0.le
  have hp1 : (p : ℝ) < Y + 1 := Nat.ceil_lt_add_one (by linarith)
  have hq1 : 2 * Y < q + 1 := Nat.lt_floor_add_one _
  have hpq : p ≤ q + 1 := by
    have : (p : ℝ) < (q : ℝ) + 1 + 1 := by linarith
    have : p < q + 2 := by exact_mod_cast this
    omega
  set Lr : ℕ := q + 1 - p with hLr
  have hLrR : (Lr : ℝ) = q + 1 - p := by rw [hLr]; push_cast [hpq]; ring
  have hLr_lo : Y / 2 ≤ (Lr : ℝ) := by rw [hLrR]; linarith
  have hcard : (MsetN b d ν).card = Lr := by rw [hMset, Nat.card_Icc]
  set Lx : ℕ := 4 * b ^ ν with hLx
  have hLxR : (Lx : ℝ) = 4 * X := by rw [hLx]; push_cast; rfl
  -- box hypotheses
  set T : ℝ := X ^ (θ / K) with hT
  have hTK : T ^ K = X ^ θ := by
    rw [hT, ← Real.rpow_mul hX0.le]; congr 1; field_simp
  have hCT_Lx : C * T ^ K ≤ Lx := by
    rw [hTK, hLxR]
    have : C * X ^ θ ≤ X ^ (1 - θ) * X ^ θ :=
      mul_le_mul_of_nonneg_right hCX (rpos θ).le
    rw [rp] at this; simp only [sub_add_cancel, Real.rpow_one] at this; linarith
  have hCT_Lr : C * T ^ K ≤ Lr := by
    rw [hTK]
    have hYθ : Y = X ^ θ * X ^ θ := by rw [rp, hY]; congr 1; rw [hθ]; ring
    have : 2 * C * X ^ θ ≤ X ^ θ * X ^ θ := mul_le_mul_of_nonneg_right h2C (rpos θ).le
    linarith
  have hpLr : (p : ℝ) ≤ 2 * (Lr : ℝ) := by rw [hLrR]; linarith
  -- contradiction from the inverse theorem
  by_contra hcon
  push_neg at hcon
  have hS : ((Lx : ℝ) * (Lr : ℝ)) / T ≤
      ‖∑ x ∈ Finset.range Lx, ∑ M ∈ Finset.Icc p q,
        Spec.e (∑ i ∈ Finset.range (d + 1), ∑ l ∈ Finset.range (d + 1),
          cf i l * (x : ℝ) ^ i * (M : ℝ) ^ l)‖ := by
    rw [← hMset]
    refine le_trans (le_of_eq ?_) hcon.le
    rw [hcard, hT, div_eq_mul_inv, ← Real.rpow_neg hX0.le]
  obtain ⟨Q, hQ1, hQ, hdist⟩ := Hbox Lx p q T cf hT2 hCT_Lx hCT_Lr hpLr hS (d - 3) 2
    (by omega) (by omega) (by norm_num)
  rw [hTK] at hQ hdist
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
  -- `Q cf` is small
  have hsmall : |(Q : ℝ) * cf (d - 3) 2| ≤ 1 / 2 := by
    rw [abs_mul, Nat.abs_cast]
    have h1 : 1 / bB ≤ b / X ^ (1 / 20 : ℝ) := by
      rw [div_le_div_iff₀ hbB0 (rpos _)]; linarith
    calc (Q : ℝ) * |cf (d - 3) 2| ≤ (C * X ^ θ) * (K1 * X ^ (12 / 1000 : ℝ) / bB) :=
          mul_le_mul hQ hcf_hi (abs_nonneg _) (by positivity)
      _ = C * K1 * (X ^ θ * X ^ (12 / 1000 : ℝ)) * (1 / bB) := by ring
      _ ≤ C * K1 * (X ^ (1 / 40 : ℝ) * X ^ (12 / 1000 : ℝ)) * (b / X ^ (1 / 20 : ℝ)) := by
          gcongr
      _ = C * K1 * b * X ^ (37 / 1000 : ℝ) / X ^ (1 / 20 : ℝ) := by
          have e : X ^ (1 / 40 : ℝ) * X ^ (12 / 1000 : ℝ) = X ^ (37 / 1000 : ℝ) := by
            rw [rp]; congr 1; norm_num
          rw [e]; ring
      _ ≤ 1 / 2 := by
          rw [div_le_iff₀ (rpos (1 / 20 : ℝ))]
          have e : X ^ (1 / 20 : ℝ) = X ^ (13 / 1000 : ℝ) * X ^ (37 / 1000 : ℝ) := by
            rw [rp]; congr 1; norm_num
          rw [e]
          have := mul_le_mul_of_nonneg_right hW6 (rpos (37 / 1000 : ℝ)).le
          nlinarith [rpos (37 / 1000 : ℝ)]
  have hdl : |cf (d - 3) 2| ≤ dist1 ((Q : ℝ) * cf (d - 3) 2) := by
    rw [ib_dist1_eq_abs _ hsmall, abs_mul, Nat.abs_cast]
    exact le_mul_of_one_le_left (abs_nonneg _) hQR
  have hmain : 1 / (2 * bB) ≤ C * X ^ θ * (((Lx : ℝ) ^ (d - 3))⁻¹ * ((Lr : ℝ) ^ 2)⁻¹) :=
    hcf_lo.trans (hdl.trans hdist)
  have hLx1 : X ^ (d - 3) ≤ (Lx : ℝ) ^ (d - 3) :=
    pow_le_pow_left₀ hX0.le (by rw [hLxR]; linarith) _
  have hY0 : 0 < Y := by positivity
  have hLr2 : Y ^ 2 / 4 ≤ (Lr : ℝ) ^ 2 := by
    have h0 : 0 ≤ Y / 2 := by positivity
    calc Y ^ 2 / 4 = (Y / 2) ^ 2 := by ring
      _ ≤ (Lr : ℝ) ^ 2 := pow_le_pow_left₀ h0 hLr_lo 2
  have hX3 : 0 < X ^ (d - 3) := by positivity
  have hfin : X ^ (d - 3) * Y ^ 2 ≤ 8 * C * X ^ θ * bB := by
    have hLxp : 0 < (Lx : ℝ) ^ (d - 3) := lt_of_lt_of_le hX3 hLx1
    have hLrp : 0 < (Lr : ℝ) ^ 2 := lt_of_lt_of_le (by positivity) hLr2
    have hpos : 0 < (Lx : ℝ) ^ (d - 3) * (Lr : ℝ) ^ 2 := mul_pos hLxp hLrp
    have e1 : C * X ^ θ * (((Lx : ℝ) ^ (d - 3))⁻¹ * ((Lr : ℝ) ^ 2)⁻¹)
        = C * X ^ θ / ((Lx : ℝ) ^ (d - 3) * (Lr : ℝ) ^ 2) := by
      rw [div_eq_mul_inv, mul_inv]
    rw [e1, le_div_iff₀ hpos] at hmain
    have h2 : (Lx : ℝ) ^ (d - 3) * (Lr : ℝ) ^ 2 ≤ 2 * bB * (C * X ^ θ) := by
      have h := mul_le_mul_of_nonneg_left hmain (by positivity : (0 : ℝ) ≤ 2 * bB)
      rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at h
    have h3 : X ^ (d - 3) * (Y ^ 2 / 4) ≤ (Lx : ℝ) ^ (d - 3) * (Lr : ℝ) ^ 2 :=
      mul_le_mul hLx1 hLr2 (by positivity) hLxp.le
    linarith
  have hY2 : Y ^ 2 = X ^ (2 * mu d) := by
    rw [hY, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; congr 1; push_cast; ring
  rw [hY2] at hfin
  rcases eq_or_lt_of_le hd3 with h3 | h4
  · -- d = 3
    have hdd3 : d = 3 := h3.symm
    have hbB3 := hB3 hdd3
    have hμ3 : mu d = 1 / 20 := by unfold mu; rw [if_pos hdd3]; norm_num
    have hθ3 : θ = 1 / 40 := by rw [hθ, hμ3]; norm_num
    rw [hμ3, hθ3] at hfin
    have hd0 : d - 3 = 0 := by omega
    rw [hd0, pow_zero, one_mul] at hfin
    have h5 : X ^ (2 * (1 / 20) : ℝ) ≤ 8 * C * X ^ (1 / 40 : ℝ) * X ^ (1 / 20 : ℝ) :=
      hfin.trans (mul_le_mul_of_nonneg_left hbB3 (by positivity))
    rw [mul_assoc, rp] at h5
    have e : X ^ (2 * (1 / 20) : ℝ) = X ^ (1 / 40 : ℝ) * X ^ (1 / 40 + 1 / 20 : ℝ) := by
      rw [rp]; congr 1; norm_num
    rw [e] at h5
    have h6 := le_of_mul_le_mul_right h5 (rpos (1 / 40 + 1 / 20 : ℝ))
    linarith
  · -- d ≥ 4
    have hX1' : X ≤ X ^ (d - 3) := by
      calc X = X ^ 1 := (pow_one X).symm
        _ ≤ X ^ (d - 3) := pow_le_pow_right₀ hX1 (by omega)
    have hY1' : 1 ≤ X ^ (2 * mu d) := Real.one_le_rpow hX1 (by positivity)
    have hXθ : X ^ θ ≤ X ^ (1 / 40 : ℝ) := rmono _ _ hθ1
    have h5 : X ≤ 8 * C * X ^ (1 / 40 : ℝ) * X ^ (1 / 2 : ℝ) := by
      have a1 : X ≤ X ^ (d - 3) * X ^ (2 * mu d) :=
        calc X ≤ X ^ (d - 3) := hX1'
          _ = X ^ (d - 3) * 1 := (mul_one _).symm
          _ ≤ X ^ (d - 3) * X ^ (2 * mu d) := mul_le_mul_of_nonneg_left hY1' hX3.le
      have a2 : 8 * C * X ^ θ * bB ≤ 8 * C * X ^ (1 / 40 : ℝ) * X ^ (1 / 2 : ℝ) := by
        gcongr
      linarith
    rw [mul_assoc, rp] at h5
    have e : X = X ^ (1 / 40 : ℝ) * X ^ (1 / 40 + 1 / 2 : ℝ) * X ^ (18 / 40 : ℝ) := by
      rw [rp, rp, show (1 / 40 + (1 / 40 + 1 / 2) + 18 / 40 : ℝ) = 1 by norm_num, Real.rpow_one]
    have h6 : X ^ (1 / 40 : ℝ) * X ^ (1 / 40 + 1 / 2 : ℝ) ≤ X := by
      calc X ^ (1 / 40 : ℝ) * X ^ (1 / 40 + 1 / 2 : ℝ)
          ≤ X ^ (1 / 40 : ℝ) * X ^ (1 / 40 + 1 / 2 : ℝ) * X ^ (18 / 40 : ℝ) :=
            le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hX1 (by norm_num))
        _ = X := e.symm
    have h7 := le_of_mul_le_mul_right (h6.trans h5) (rpos (1 / 40 + 1 / 2 : ℝ))
    linarith

end H4P.HL.UR.DC.IntMCD

#print axioms H4P.HL.UR.DC.IntMCD.eq5_mode_abs
