import DigitSums.H1.D1220.B3PCFL28
import DigitSums.H1.D1220.B3PCFNodeC

/-!
# D1220 / (b3): Q13198, `Node_PCJump` (PCF-6)
-/

namespace D1220.B3

open SpecB1B5 D1220.B3Div
open scoped BigOperators Classical
open Finset

theorem typeIAbs_zero_U (W : ℕ) (H : ℕ → ℝ) (I : Finset ℕ) (Q0 : ℕ) (w : ℕ → ℝ) :
    typeIAbs W H I 0 Q0 w = 0 := by
  unfold typeIAbs
  refine sum_eq_zero fun q _ => ?_
  have : (fun a => (((∑ m ∈ I, H m * kernAbs 0 w q a m : ℝ)) : ℂ)) = fun _ => 0 := by
    funext a
    simp [kernAbs]
  rw [this]
  unfold maxUnitNorm
  simp

theorem typeIAbs_zero_Q (W : ℕ) (H : ℕ → ℝ) (I : Finset ℕ) (U0 : ℕ) (w : ℕ → ℝ) :
    typeIAbs W H I U0 0 w = 0 := by
  unfold typeIAbs
  simp

theorem node_pcjump (b r C0 : ℕ) : Node_PCJump b r C0 := by
  intro hb hr hC0 ε Kc hε hε1 R0
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℕ, M0 = 4 * C0 + 2 * ((C0 + 2) * (C0 + 2)) + 6 := ⟨_, rfl⟩
  refine ⟨((b * M0 : ℕ) : ℝ), fun BF hBF => ?_⟩
  obtain ⟨nθ, hθ⟩ := eventually_theta b ε hb hε
  obtain ⟨nS, hS⟩ := eventually_S b ε BF hb hε
  obtain ⟨nM, hM⟩ := eventually_M BF (4 * ((R0 : ℝ) * b)) hBF
  obtain ⟨cΛ, hcΛ⟩ : ∃ cΛ : ℝ, cΛ = (b : ℝ) * 2 ^ b * (3 + BF + 2 * Real.log b) := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = 4 * (R0 : ℝ) * b := ⟨_, rfl⟩
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hlogb : 0 < Real.log b := Real.log_pos (by exact_mod_cast hb)
  have hcΛ0 : 0 < cΛ := by rw [hcΛ]; positivity
  have hγ0 : 0 ≤ γ := by rw [hγ]; positivity
  refine ⟨20 * Real.pi ^ 2 * (1 + γ) * cΛ ^ M0, max (max nθ nS) (max nM 4), by positivity, ?_⟩
  intro n hn L R U0 Q0 α f hctx j hj1 hj2 hfl
  have hnθ : nθ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hnS : nS ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hnM : nM ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn4 : 4 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  obtain ⟨hL1, hLR, hRb, hUQ, hα, hWF, hr0R, hInt⟩ := hctx
  obtain ⟨-, -, hr01, -⟩ := hWF
  set l := collar b ε n with hl
  have hl2 : 2 * l ≤ n := collar_two_le b ε hb hε n (by omega)
  have hMn := hM n hnM
  have hR01 : 1 ≤ R0 := hr01.trans hr0R
  have hR0R : (1 : ℝ) ≤ R0 := by exact_mod_cast hR01
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hjl : l + 1 ≤ j := by
    by_contra hcon
    have hjl' : j = l := by omega
    rw [hjl', Nat.sub_self, pow_zero, mul_one] at hfl
    have : R0 ≤ ⌊MF BF n ^ ((1 : ℝ) / 2)⌋₊ := Nat.le_floor (by nlinarith)
    omega
  have hjD : j - l = (j - 1 - l) + 1 := by omega
  rw [hjD, pow_succ, mul_comm (b ^ (j - 1 - l)) b] at hfl
  obtain ⟨J, hJ1, hJD, hη, hJM, hJ1', hJ2'⟩ :=
    jparams (MF BF n) f.r0 b (b ^ (j - 1 - l)) R0 hb hr01 hr0R hMn hfl
  have hMF1 : (1 : ℝ) ≤ MF BF n := by
    by_contra h
    push_neg at h
    have : MF BF n ^ ((1 : ℝ) / 2) < 1 := Real.rpow_lt_one (by unfold MF; positivity) h (by norm_num)
    nlinarith
  set μ := MF BF n ^ (-(1 : ℝ) / 16) with hμ
  have hμ0 : 0 ≤ μ := Real.rpow_nonneg (by linarith) _
  set θ := ((b ^ n : ℕ) : ℝ) ^ (-(ε / 3)) with hθdef
  have hBn1 : (1 : ℝ) ≤ ((b ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hθ0 : 0 ≤ θ := Real.rpow_nonneg (by linarith) _
  have hθ1 : θ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hBn1 (by linarith)
  have hMzθ := hθ n hnθ
  by_cases hU0 : U0 = 0
  · subst hU0
    rw [typeIAbs_zero_U]
    have : 0 ≤ ((b ^ (n - 2 * l) : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : 0 ≤ 20 * Real.pi ^ 2 * (1 + γ) * cΛ ^ M0 := by positivity
    positivity
  by_cases hQ0 : Q0 = 0
  · subst hQ0
    rw [typeIAbs_zero_Q]
    have : 0 ≤ ((b ^ (n - 2 * l) : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : 0 ≤ 20 * Real.pi ^ 2 * (1 + γ) * cΛ ^ M0 := by positivity
    positivity
  have hU : 1 ≤ U0 := Nat.pos_of_ne_zero hU0
  have hQ : 1 ≤ Q0 := Nat.pos_of_ne_zero hQ0
  obtain ⟨hUb, hQb⟩ := UQ_le b n U0 Q0 hb ε hε hU hQ hUQ
  have hXb : U0 * Q0 ≤ b ^ n := by
    have h1 : ((U0 * Q0 : ℕ) : ℝ) ≤ ((b ^ n : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      refine hUQ.trans ?_
      calc ((b ^ n : ℕ) : ℝ) ^ (1 - ε) ≤ ((b ^ n : ℕ) : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hBn1 (by linarith)
        _ = _ := Real.rpow_one _
    exact_mod_cast h1
  have hJn : (J : ℝ) ≤ (n : ℝ) ^ BF := by
    refine hJM.trans ?_
    unfold MF
    exact Nat.floor_le (by positivity)
  have hLam := lam_bounds b n U0 Q0 J l BF hb (by omega) hBF hU hQ hJ1 hUb hQb hXb hJn (by omega)
  obtain ⟨hΛ1, hLu, hLq, hL2, hLk, hT, hlj⟩ := hLam
  have hXθ : ((U0 * Q0 : ℕ) : ℝ) ≤ ((b ^ (n - 2 * l) : ℕ) : ℝ) * θ ^ 2 := by
    rw [Nat.cast_mul]; exact hUQ.trans hMzθ
  have key := pcjump_poly b r n l f.top f.rz f.r0 j C0 U0 Q0 J (MF BF n ^ (-(1 : ℝ) / 2))
    (S0F BF n) ((b : ℝ) * 2 ^ b * (3 + BF + 2 * Real.log b) * (n : ℝ) ^ b) μ θ γ L R hb (by omega) hC0 hl2
    hjl (by omega) (hS n hnS) hJ1 hη hJD hU hQ hΛ1 hLu hLq hL2 hLk hT hlj hμ0 hθ0 hθ1 hγ0 hXθ
    (by rw [hγ]; exact hJ1') (by rw [hγ]; exact hJ2')
  refine key.trans (le_of_eq ?_)
  rw [← hcΛ, mul_pow, ← pow_mul, ← hM0, Real.rpow_natCast, mul_comm b M0]
  push_cast
  ring

end D1220.B3
