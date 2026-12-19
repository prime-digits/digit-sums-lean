import DigitSums.H1.SH.CoreMuCount
/-!
# Core estimate of `prop:small-height` for `f = μ`: the Type II sums at scale `N/(gd)`

`tII_apply` applies `typeII_gen` to the Type II sums `TII(q, g, d, χ* ψ)` (weight
`x ↦ F_q(gdx)`, scale `N' = N/(gd)`, Mellin data rescaled by `MellinData.scale`), and
`tII_simp` simplifies the resulting bound (`log₂` factors, `√(N'/u₀)√(2N') ≤ 2N'/A²`).
-/

open Finset MeasureTheory Complex
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace DigitSums.H1.SH

open DigitSums.H1.Spec (e)

namespace CoreMu

open Classical CoreLam

lemma floor_two_mul_div (N : ℝ) (hN : 0 ≤ N) (g d : ℕ) :
    ⌊2 * (N / ((g * d : ℕ) : ℝ))⌋₊ = ⌊2 * N⌋₊ / g / d := by
  rw [mul_div_assoc', Nat.floor_div_natCast, Nat.div_div_eq_div_mul]

set_option maxHeartbeats 1000000 in
/-- **Type II at `(g, d)`.** -/
theorem tII_apply (CLS : ℝ) (hCLS : 0 < CLS) (hLS : LSHyp CLS)
    (N η β : ℝ) (L U : ℕ → ℝ) (Q' : ℝ) (hN : 1 ≤ N) (hQ' : 1 / 2 ≤ Q')
    (sv : ℕ) (hsv : 1 ≤ sv) (Qs' : Finset ℕ)
    (hQs' : ∀ q ∈ Qs', 1 ≤ q ∧ (q : ℝ) ≤ 2 * Q' ∧ Nat.Coprime q sv)
    (hLU : ∀ q ∈ Qs', N ≤ L q ∧ L q + 2 * N ^ (1 - η / 16) ≤ U q ∧ U q ≤ 2 * N)
    (w : ℕ → ℝ) (hw : ∀ q, 0 ≤ w q) (e0 : ℕ) (Wt : ℝ) (hWt0 : 0 ≤ Wt)
    (hWt : ∀ r, 1 ≤ r → Nat.Coprime r e0 → ∑ q ∈ Qs'.filter (r ∣ ·), w q ≤ Wt / Nat.totient r)
    (Ftq : ℕ → ℝ → ℂ) (C1 C2 T1 : ℝ) (hT1 : 1 ≤ T1) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hMD : MellinData Qs' (fun q x => Fw Real.smoothTransition (N ^ (1 - η / 16)) (L q) (U q) β x)
      Ftq C1 C2 T1)
    (u0 : ℕ) (hu0 : 1 ≤ u0) (Ba : ℝ) (hBa : 0 < Ba)
    (hBa' : ∀ m : ℕ, (m : ℝ) ≤ 4 * N → ‖(aII u0 m : ℂ)‖ ≤ Ba)
    (g d : ℕ) (hg : 1 ≤ g) (hd : 1 ≤ d) (hgdN : ((g * d : ℕ) : ℝ) ≤ N) :
    ∑ q ∈ Qs', w q * ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ sv,
        (if Nat.Coprime χ.conductor e0 then
          ‖TII u0 ⌊2 * N⌋₊ g d (Fq N η β L U q) (lamPair χ ψ)‖ else 0)
      ≤ ((Nat.log 2 ⌊2 * (N / ((g * d : ℕ) : ℝ))⌋₊ + 1 : ℕ) : ℝ) ^ 2 *
          (Ba * 1 * (C1 / (2 * Real.pi) * Wt * CLS *
            (4 * (N / ((g * d : ℕ) : ℝ)) + 8 * (Nat.log 2 ⌊2 * Q'⌋₊ + 1) * Real.sqrt (sv * T1) *
              Real.sqrt (N / ((g * d : ℕ) : ℝ) / u0) * Real.sqrt (2 * (N / ((g * d : ℕ) : ℝ)))
              + 8 * ⌊2 * Q'⌋₊ * (sv * T1) * Real.sqrt (2 * (N / ((g * d : ℕ) : ℝ))))
          + (∑ q ∈ Qs', w q * Nat.totient q) * sv.totient *
            (C2 * I2 * (2 * (N / ((g * d : ℕ) : ℝ))) / (2 * Real.pi)))) := by
  set c : ℝ := ((g * d : ℕ) : ℝ) with hcd
  have hc1 : (1 : ℝ) ≤ c := by rw [hcd]; exact_mod_cast Nat.mul_le_mul hg hd
  have hc0 : 0 < c := by linarith
  set N' := N / c with hN'd
  have hN' : 1 ≤ N' := by rw [hN'd, le_div_iff₀ hc0]; linarith
  have hN'N : N' ≤ N := div_le_self (by linarith) hc1
  have hMD' := MellinData.scale hMD c hc0
  have hsupp : ∀ q ∈ Qs', ∀ x : ℝ, 2 * N' ≤ x →
      (fun q x => Fw Real.smoothTransition (N ^ (1 - η / 16)) (L q) (U q) β (c * x)) q x = 0 := by
    intro q hq x hx
    simp only [Fw]
    have hΔ : 0 < N ^ (1 - η / 16) := Real.rpow_pos_of_pos (by linarith) _
    have : U q ≤ c * x := by
      have h1 : 2 * N ≤ c * x := by
        have := mul_le_mul_of_nonneg_left hx hc0.le
        rw [hN'd, show c * (2 * (N / c)) = 2 * N by field_simp] at this
        exact this
      linarith [(hLU q hq).2.2]
    rw [wI_eq_zero isStepC_smoothTransition hΔ (Or.inr this)]; simp
  have hTG := typeII_gen CLS hCLS hLS sv hsv Q' hQ' Qs' hQs' w hw e0 Wt hWt0 hWt N' hN'
    (fun q x => Fw Real.smoothTransition (N ^ (1 - η / 16)) (L q) (U q) β (c * x))
    (fun q t => (c : ℂ) ^ (-((t : ℂ) * I)) * Ftq q t) C1 C2 T1 hT1 hC1 hC2 hMD' hsupp u0 hu0
    (fun m => (aII u0 m : ℂ)) (fun k => (bIIMu u0 k : ℂ))
    (fun m hm => by simp [aII_eq_zero_of_le u0 m hm])
    (fun k hk => by simp [bIIMu_eq_zero_of_le u0 k hk]) Ba 1 hBa one_pos
    (fun m hm => hBa' m (hm.trans (by linarith)))
    (fun k _ => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_bIIMu_le u0 k)
  convert hTG using 1
  refine Finset.sum_congr rfl fun q _ => ?_
  refine congrArg (w q * ·) ?_
  refine Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun ψ _ => ?_
  refine if_congr Iff.rfl ?_ rfl
  refine congrArg (‖·‖) ?_
  have hfl : ⌊2 * N⌋₊ / g / d = ⌊2 * N'⌋₊ := by
    rw [hN'd, hcd, floor_two_mul_div N (by linarith) g d]
  unfold TII Fq
  rw [hfl]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
  congr 2
  rw [hcd]; push_cast; ring

/-- Simplification of the bound of `tII_apply`. -/
lemma tII_simp (Ba C1 Wt CLS T1 Q' N N' A Wsum C2 : ℝ) (sv u0 : ℕ)
    (hBa : 0 ≤ Ba) (hC1 : 0 ≤ C1) (hWt : 0 ≤ Wt) (hCLS : 0 ≤ CLS) (hT1 : 0 ≤ T1)
    (hWsum : 0 ≤ Wsum) (hC2 : 0 ≤ C2)
    (hN : 2 ≤ N) (hN'1 : 1 ≤ N') (hN' : N' ≤ N) (hQ' : 1 / 2 ≤ Q') (h2Q : 2 * Q' ≤ 4 * N)
    (hA : 1 ≤ A) (hu0 : A ^ 4 / 2 ≤ u0) :
    ((Nat.log 2 ⌊2 * N'⌋₊ + 1 : ℕ) : ℝ) ^ 2 *
          (Ba * 1 * (C1 / (2 * Real.pi) * Wt * CLS *
            (4 * N' + 8 * (Nat.log 2 ⌊2 * Q'⌋₊ + 1) * Real.sqrt (sv * T1) *
              Real.sqrt (N' / u0) * Real.sqrt (2 * N')
              + 8 * ⌊2 * Q'⌋₊ * (sv * T1) * Real.sqrt (2 * N'))
          + Wsum * sv.totient * (C2 * I2 * (2 * N') / (2 * Real.pi))))
      ≤ 9 * Real.log (4 * N) ^ 2 * (Ba * (C1 / (2 * Real.pi) * Wt * CLS *
            (4 * N' + 48 * Real.log (4 * N) * Real.sqrt (sv * T1) * (N' / A ^ 2)
              + 16 * Q' * (sv * T1) * Real.sqrt (2 * N'))
          + Wsum * sv.totient * (C2 * I2 * (2 * N) / (2 * Real.pi)))) := by
  have hpi := Real.pi_pos
  have hI2 := I2_nonneg
  have hN0 : 0 < N := by linarith
  set Lg := Real.log (4 * N) with hLgd
  have hLg1 : 1 ≤ Lg := by
    rw [hLgd]
    have : Real.exp 1 ≤ 4 * N := by have := Real.exp_one_lt_d9; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (4 * N) := Real.log_le_log (Real.exp_pos 1) this
  have hI : ((Nat.log 2 ⌊2 * N'⌋₊ + 1 : ℕ) : ℝ) ≤ 3 * Lg := by
    push_cast
    have h1 := natLog_le_two_log ⌊2 * N'⌋₊
    have h2 : Real.log (⌊2 * N'⌋₊ : ℝ) ≤ Lg := by
      rcases Nat.eq_zero_or_pos ⌊2 * N'⌋₊ with h0 | h0
      · rw [h0]; simp; linarith
      · exact Real.log_le_log (by exact_mod_cast h0)
          ((Nat.floor_le (by linarith)).trans (by linarith))
    linarith
  have hK : ((Nat.log 2 ⌊2 * Q'⌋₊ : ℕ) : ℝ) + 1 ≤ 3 * Lg := by
    have h1 := natLog_le_two_log ⌊2 * Q'⌋₊
    have h2 : Real.log (⌊2 * Q'⌋₊ : ℝ) ≤ Lg := by
      rcases Nat.eq_zero_or_pos ⌊2 * Q'⌋₊ with h0 | h0
      · rw [h0]; simp; linarith
      · exact Real.log_le_log (by exact_mod_cast h0)
          ((Nat.floor_le (by linarith)).trans h2Q)
    linarith
  have hR0 : ((⌊2 * Q'⌋₊ : ℕ) : ℝ) ≤ 2 * Q' := Nat.floor_le (by linarith)
  have hu0pos : 0 < (u0 : ℝ) := lt_of_lt_of_le (by positivity) hu0
  have hNu : Real.sqrt (N' / u0) * Real.sqrt (2 * N') ≤ 2 * (N' / A ^ 2) := by
    rw [← Real.sqrt_mul (by positivity), Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, div_pow, show (A ^ 2) ^ 2 = A ^ 4 by ring,
      div_mul_eq_mul_div, div_le_iff₀ hu0pos]
    have hA4 : 0 < A ^ 4 := by positivity
    have : (2 : ℝ) ^ 2 * (N' ^ 2 / A ^ 4) * u0 ≥ 2 ^ 2 * (N' ^ 2 / A ^ 4) * (A ^ 4 / 2) := by
      gcongr
    have e : (2 : ℝ) ^ 2 * (N' ^ 2 / A ^ 4) * (A ^ 4 / 2) = 2 * N' ^ 2 := by field_simp
    nlinarith
  have hsN' : 0 ≤ Real.sqrt (2 * N') := Real.sqrt_nonneg _
  have hst : 0 ≤ Real.sqrt (sv * T1) := Real.sqrt_nonneg _
  have hinner : 4 * N' + 8 * (Nat.log 2 ⌊2 * Q'⌋₊ + 1) * Real.sqrt (sv * T1) *
        Real.sqrt (N' / u0) * Real.sqrt (2 * N') + 8 * ⌊2 * Q'⌋₊ * (sv * T1) * Real.sqrt (2 * N')
      ≤ 4 * N' + 48 * Lg * Real.sqrt (sv * T1) * (N' / A ^ 2)
        + 16 * Q' * (sv * T1) * Real.sqrt (2 * N') := by
    have t2 : 8 * ((Nat.log 2 ⌊2 * Q'⌋₊ : ℝ) + 1) * Real.sqrt (sv * T1) *
        Real.sqrt (N' / u0) * Real.sqrt (2 * N') ≤ 48 * Lg * Real.sqrt (sv * T1) * (N' / A ^ 2) := by
      calc 8 * ((Nat.log 2 ⌊2 * Q'⌋₊ : ℝ) + 1) * Real.sqrt (sv * T1) *
            Real.sqrt (N' / u0) * Real.sqrt (2 * N')
          = 8 * ((Nat.log 2 ⌊2 * Q'⌋₊ : ℝ) + 1) * Real.sqrt (sv * T1) *
            (Real.sqrt (N' / u0) * Real.sqrt (2 * N')) := by ring
        _ ≤ 8 * (3 * Lg) * Real.sqrt (sv * T1) * (2 * (N' / A ^ 2)) := by gcongr
        _ = _ := by ring
    have t3 : 8 * (⌊2 * Q'⌋₊ : ℝ) * (sv * T1) * Real.sqrt (2 * N')
        ≤ 16 * Q' * (sv * T1) * Real.sqrt (2 * N') := by
      have : 8 * (⌊2 * Q'⌋₊ : ℝ) ≤ 16 * Q' := by linarith
      have h0 : 0 ≤ (sv * T1) * Real.sqrt (2 * N') := by positivity
      nlinarith
    push_cast at t2 ⊢
    linarith
  have hc2 : Wsum * sv.totient * (C2 * I2 * (2 * N') / (2 * Real.pi))
      ≤ Wsum * sv.totient * (C2 * I2 * (2 * N) / (2 * Real.pi)) := by
    gcongr
  have hI2' : ((Nat.log 2 ⌊2 * N'⌋₊ + 1 : ℕ) : ℝ) ^ 2 ≤ 9 * Lg ^ 2 := by
    have h0 : (0 : ℝ) ≤ ((Nat.log 2 ⌊2 * N'⌋₊ + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have hB0 : 0 ≤ Ba * (C1 / (2 * Real.pi) * Wt * CLS *
            (4 * N' + 48 * Lg * Real.sqrt (sv * T1) * (N' / A ^ 2)
              + 16 * Q' * (sv * T1) * Real.sqrt (2 * N'))
          + Wsum * sv.totient * (C2 * I2 * (2 * N) / (2 * Real.pi))) := by positivity
  rw [mul_one]
  calc ((Nat.log 2 ⌊2 * N'⌋₊ + 1 : ℕ) : ℝ) ^ 2 *
          (Ba * (C1 / (2 * Real.pi) * Wt * CLS *
            (4 * N' + 8 * (Nat.log 2 ⌊2 * Q'⌋₊ + 1) * Real.sqrt (sv * T1) *
              Real.sqrt (N' / u0) * Real.sqrt (2 * N')
              + 8 * ⌊2 * Q'⌋₊ * (sv * T1) * Real.sqrt (2 * N'))
          + Wsum * sv.totient * (C2 * I2 * (2 * N') / (2 * Real.pi))))
      ≤ ((Nat.log 2 ⌊2 * N'⌋₊ + 1 : ℕ) : ℝ) ^ 2 * (Ba * (C1 / (2 * Real.pi) * Wt * CLS *
            (4 * N' + 48 * Lg * Real.sqrt (sv * T1) * (N' / A ^ 2)
              + 16 * Q' * (sv * T1) * Real.sqrt (2 * N'))
          + Wsum * sv.totient * (C2 * I2 * (2 * N) / (2 * Real.pi)))) := by
        gcongr ?_ * (Ba * (C1 / (2 * Real.pi) * Wt * CLS * ?_ + ?_))
    _ ≤ 9 * Lg ^ 2 * (Ba * (C1 / (2 * Real.pi) * Wt * CLS *
            (4 * N' + 48 * Lg * Real.sqrt (sv * T1) * (N' / A ^ 2)
              + 16 * Q' * (sv * T1) * Real.sqrt (2 * N'))
          + Wsum * sv.totient * (C2 * I2 * (2 * N) / (2 * Real.pi)))) :=
        mul_le_mul_of_nonneg_right hI2' hB0

end CoreMu

end DigitSums.H1.SH
