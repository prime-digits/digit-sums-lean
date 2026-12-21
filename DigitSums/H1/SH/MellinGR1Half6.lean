import DigitSums.H1.SH.MellinGR1Half4
import DigitSums.H1.SH.MellinGR1Half5
import DigitSums.H1.SH.MellinGR1Half2

/-!
# Q13277, part 6: `typeII_kappa_half` (per dyadic shell) and the exponent form

`typeII_kappa_half`: for the `t`-shell `S = {T ≤ |t| ≤ 2T}`, a window function `Φ` (`|Φ| ≤ 1`, support
`[0, L]`, at most `|P|` jump points) with `F_w(t) = ‖ft Φ t‖` (which dominates `|F̃_sm(t)|`),
`M ≤ K`, `M K ≤ 2N`, `U ≤ M`, `α ≤ M·Lg`, `β ≤ K·Lg`, and `∑_ψ c_ψ² ≤ 1`:
`Σ(R,T) ≤ C · Lg · (N/R + N^{3/4} √(sJ) + N/√U + N^{1/2} R √(sJ))`,  `J = |P|`,
`C = √(CLS (32π L + 128π²))`.   (Q13265 Theorem 1, eq. (typeII-main).)
`typeII_kappa_half_exp`: the same with `N^{1-ρ} + N^{3/4+κ/2} + N^{1-u/2} + N^{1/2+θ+κ/2}`.
-/
open Finset MeasureTheory Complex
noncomputable section
namespace DigitSums.H1.SH.R1Half

set_option maxHeartbeats 1600000 in
open Classical in
theorem typeII_kappa_half (CLS : ℝ) (hCLS : 0 < CLS) (hLS : CoreLam.LSHyp CLS) (h1 : C1_LargeSieve)
    {Φ : ℝ → ℂ} (hint : Integrable Φ) (hb : ∀ u, ‖Φ u‖ ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) (hsupp : ∀ u, u ∉ Set.Icc 0 L → Φ u = 0)
    (P : Finset ℝ) (hloc : ∀ x y : ℝ, x ≤ y → (∀ p ∈ P, ¬ (x < p ∧ p ≤ y)) → Φ x = Φ y)
    (s R M K : ℕ) (T N U Lg : ℝ) (hs : 1 ≤ s) (hR : 1 ≤ R) (hM : 1 ≤ M) (hK : 1 ≤ K) (hT : 1 ≤ T)
    (hN : 1 ≤ N) (hU : 0 < U) (hLg : 0 ≤ Lg) (hMK : M ≤ K) (hMKN : (M : ℝ) * K ≤ 2 * N)
    (hUM : U ≤ M) (Rs : Finset ℕ) (hRs : ∀ r ∈ Rs, R < r ∧ r ≤ 2 * R ∧ Nat.Coprime r s)
    (a b : ℕ → ℂ) (α β : ℝ) (hα : ∑ n ∈ Ioc M (2 * M), ‖a n‖ ^ 2 ≤ α)
    (hβ : ∑ n ∈ Ioc K (2 * K), ‖b n‖ ^ 2 ≤ β) (hαM : α ≤ M * Lg) (hβK : β ≤ K * Lg)
    (c : DirichletCharacter ℂ s → ℝ) (hc0 : ∀ ψ, 0 ≤ c ψ) (hc1 : ∑ ψ, c ψ ^ 2 ≤ 1)
    {S : Set ℝ} (hSm : MeasurableSet S) (hSsub : S ⊆ Set.Icc (-(2 * T)) (2 * T))
    (hWT : (∫ t in S, ‖ft Φ t‖ ^ 2) * T ≤ 2 * Real.pi ^ 2 * P.card)
    (Ft : ℝ → ℂ) (hFt : Continuous Ft) (hdom : ∀ t, ‖Ft t‖ ≤ ‖ft Φ t‖) :
    ∑ r ∈ Rs, (1 / (Nat.totient r : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
          ∑ ψ : DirichletCharacter ℂ s, c ψ * ∫ t in S,
            ‖Ft t‖ * ‖dpoly a M χ ψ t‖ * ‖dpoly b K χ ψ t‖
      ≤ Real.sqrt (CLS * (16 * (2 * Real.pi * L) + 128 * Real.pi ^ 2)) * Lg *
        (N / R + Real.sqrt (N * Real.sqrt N * (s * P.card)) + N / Real.sqrt U
          + R * Real.sqrt (N * (s * P.card))) := by
  have hT0 : 0 < T := by linarith
  have hFc : Continuous (fun t => ‖ft Φ t‖) := (ft_continuous hint).norm
  obtain ⟨hA, hB⟩ := mellin_dyadic_l2 hint hb hL hsupp P hloc
  set W := ∫ t in S, ‖ft Φ t‖ ^ 2 with hWdef
  have hW0 : 0 ≤ W := setIntegral_nonneg hSm fun t _ => sq_nonneg _
  have hI : IntegrableOn (fun t => ‖ft Φ t‖ ^ 2) (Set.Icc (-(2 * T)) (2 * T)) :=
    (hFc.pow 2).continuousOn.integrableOn_Icc
  have hIS : IntegrableOn (fun t => ‖ft Φ t‖ ^ 2) S := hI.mono_set hSsub
  have hWW : W ≤ 2 * Real.pi * L := by
    refine (setIntegral_mono_set hI (Filter.Eventually.of_forall fun t => sq_nonneg _)
      (Filter.Eventually.of_forall fun t ht => hSsub ht)).trans ?_
    simpa [Set.Icc] using hA (2 * T)
  have hFW : ∫ t in S, ‖Ft t‖ ^ 2 ≤ W := by
    refine setIntegral_mono_on (intOn_of_cont hSsub ((hFt.norm).pow 2)) hIS hSm fun t _ => ?_
    exact pow_le_pow_left₀ (norm_nonneg _) (hdom t) 2
  have hsh := typeII_shell CLS hCLS hLS h1 s R M K T hs hR hK hT Rs hRs a b α β hα hβ c hc0 hc1
    hSm hSsub (fun t => ‖Ft t‖) hFt.norm (fun t => norm_nonneg _) W hFW
  refine hsh.trans ?_
  -- arithmetic
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hα0 : 0 ≤ α := (Finset.sum_nonneg fun n _ => by positivity).trans hα
  have hβ0 : 0 ≤ β := (Finset.sum_nonneg fun n _ => by positivity).trans hβ
  have hMK' : (M : ℝ) ≤ K := by exact_mod_cast hMK
  set Xf : ℝ := (2 * M + 4 * (R : ℝ) ^ 2) * α / R with hXf
  set Yf : ℝ := (1 / (R : ℝ)) * (CLS * ((K : ℝ) + s * ((2 * R : ℕ) : ℝ) ^ 2 * (2 * T)) * β) with hYf
  have hXf0 : 0 ≤ Xf := by positivity
  have hYf0 : 0 ≤ Yf := by positivity
  have hZ := Z_bound (M := (M : ℝ)) (K := K) (R := R) (s := s) (N := N) (U := U) (W := W) (W0 := 2 * Real.pi * L)
    (CJ := 2 * Real.pi ^ 2 * P.card) (T := T) (α := α) (β := β) (CLS := CLS) (Lg := Lg) hR0 hM0 hK0 hU
    (by positivity) hT hW0 hWW hWT (by positivity) hα0 hαM hβ0 hβK hLg hCLS.le hMK' hMKN hUM hN
  push_cast at hYf
  have hprod : Real.sqrt Xf * Real.sqrt W * Real.sqrt Yf = Real.sqrt (W * Xf * Yf) := by
    rw [Real.sqrt_mul (mul_nonneg hW0 hXf0), Real.sqrt_mul hW0]; ring
  rw [hprod]
  set sJ : ℝ := s * P.card with hsJ
  have hsJ0 : 0 ≤ sJ := by positivity
  have hN0 : 0 < N := by linarith
  have hsU : 0 < Real.sqrt U := Real.sqrt_pos.2 hU
  set Aq : ℝ := N / R with hAq
  set Bq : ℝ := Real.sqrt (N * Real.sqrt N * sJ) with hBq
  set Cq : ℝ := N / Real.sqrt U with hCq
  set Dq : ℝ := R * Real.sqrt (N * sJ) with hDq
  have hA0 : 0 ≤ Aq := by positivity
  have hB0 : 0 ≤ Bq := Real.sqrt_nonneg _
  have hC0 : 0 ≤ Cq := by positivity
  have hD0 : 0 ≤ Dq := by positivity
  have hBq2 : Bq ^ 2 = N * Real.sqrt N * sJ := Real.sq_sqrt (by positivity)
  have hDq2 : Dq ^ 2 = R ^ 2 * (N * sJ) := by
    rw [hDq, mul_pow, Real.sq_sqrt (by positivity)]
  have hCq2 : Cq ^ 2 = N ^ 2 / U := by
    rw [hCq, div_pow, Real.sq_sqrt hU.le]
  have hAq2 : Aq ^ 2 = N ^ 2 / R ^ 2 := by rw [hAq, div_pow]
  have hW00 : 0 ≤ 2 * Real.pi * L := by positivity
  set C2 : ℝ := CLS * (16 * (2 * Real.pi * L) + 128 * Real.pi ^ 2) with hC2
  have hC20 : 0 ≤ C2 := by positivity
  have hbound : CLS * Lg ^ 2 * (8 * (2 * Real.pi * L) * N ^ 2 / R ^ 2 + 48 * (2 * Real.pi ^ 2 * P.card) * s * N * Real.sqrt N
          + 16 * (2 * Real.pi * L) * N ^ 2 / U + 64 * (2 * Real.pi ^ 2 * P.card) * s * N * R ^ 2)
      ≤ (Real.sqrt C2 * Lg * (Aq + Bq + Cq + Dq)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hC20]
    have e1 : 8 * (2 * Real.pi * L) * N ^ 2 / R ^ 2 = 8 * (2 * Real.pi * L) * Aq ^ 2 := by rw [hAq2]; ring
    have e2 : 48 * (2 * Real.pi ^ 2 * P.card) * s * N * Real.sqrt N = 96 * Real.pi ^ 2 * Bq ^ 2 := by
      rw [hBq2, hsJ]; ring
    have e3 : 16 * (2 * Real.pi * L) * N ^ 2 / U = 16 * (2 * Real.pi * L) * Cq ^ 2 := by rw [hCq2]; ring
    have e4 : 64 * (2 * Real.pi ^ 2 * P.card) * s * N * R ^ 2 = 128 * Real.pi ^ 2 * Dq ^ 2 := by
      rw [hDq2, hsJ]; ring
    rw [e1, e2, e3, e4, hC2]
    have hsum : Aq ^ 2 + Bq ^ 2 + Cq ^ 2 + Dq ^ 2 ≤ (Aq + Bq + Cq + Dq) ^ 2 := by
      nlinarith [mul_nonneg hA0 hB0, mul_nonneg hA0 hC0, mul_nonneg hA0 hD0, mul_nonneg hB0 hC0,
        mul_nonneg hB0 hD0, mul_nonneg hC0 hD0]
    have hpi : 0 ≤ Real.pi ^ 2 := sq_nonneg _
    have hLg2 : 0 ≤ CLS * Lg ^ 2 := by positivity
    calc CLS * Lg ^ 2 * (8 * (2 * Real.pi * L) * Aq ^ 2 + 96 * Real.pi ^ 2 * Bq ^ 2 + 16 * (2 * Real.pi * L) * Cq ^ 2
            + 128 * Real.pi ^ 2 * Dq ^ 2)
        ≤ CLS * Lg ^ 2 * ((16 * (2 * Real.pi * L) + 128 * Real.pi ^ 2) * (Aq ^ 2 + Bq ^ 2 + Cq ^ 2 + Dq ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ hLg2
          linarith [mul_nonneg hW00 (sq_nonneg Aq), mul_nonneg hpi (sq_nonneg Bq),
            mul_nonneg hpi (sq_nonneg Aq), mul_nonneg hpi (sq_nonneg Cq), mul_nonneg hW00 (sq_nonneg Bq),
            mul_nonneg hW00 (sq_nonneg Dq)]
      _ ≤ CLS * Lg ^ 2 * ((16 * (2 * Real.pi * L) + 128 * Real.pi ^ 2) * (Aq + Bq + Cq + Dq) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) hLg2
      _ = _ := by ring
  have hfin : Real.sqrt (W * Xf * Yf) ≤ Real.sqrt C2 * Lg * (Aq + Bq + Cq + Dq) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    refine (le_trans ?_ hbound)
    have := hZ
    rw [hXf, hYf]
    simpa [mul_assoc] using this
  exact hfin


/-- Exponent form of the four terms. -/
theorem bracket_exp {N R U sJ ρ u κ θ : ℝ} (hN : 1 ≤ N) (hR : 0 < R) (hU : 0 < U) (hsJ : 0 ≤ sJ)
    (hRρ : N ^ ρ ≤ R) (hRθ : R ≤ N ^ θ) (hUu : N ^ u ≤ U) (hsK : sJ ≤ N ^ κ) :
    N / R + Real.sqrt (N * Real.sqrt N * sJ) + N / Real.sqrt U + R * Real.sqrt (N * sJ)
      ≤ N ^ (1 - ρ) + N ^ (3 / 4 + κ / 2) + N ^ (1 - u / 2) + N ^ (1 / 2 + θ + κ / 2) := by
  have hN0 : 0 < N := by linarith
  have hNρ : 0 < N ^ ρ := Real.rpow_pos_of_pos hN0 _
  have hNu : 0 < N ^ u := Real.rpow_pos_of_pos hN0 _
  have hsqN : Real.sqrt N = N ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow N
  -- term 1
  have t1 : N / R ≤ N ^ (1 - ρ) := by
    rw [Real.rpow_sub hN0, Real.rpow_one]
    exact div_le_div_of_nonneg_left hN0.le hNρ hRρ
  -- term 2
  have t2 : Real.sqrt (N * Real.sqrt N * sJ) ≤ N ^ (3 / 4 + κ / 2) := by
    have h : N * Real.sqrt N * sJ ≤ N ^ (3 / 2 + κ) := by
      have : N ^ (3 / 2 + κ) = N * N ^ (1 / 2 : ℝ) * N ^ κ := by
        rw [show (3 / 2 + κ : ℝ) = 1 + 1 / 2 + κ by ring, Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_one]
      rw [this, hsqN]
      exact mul_le_mul_of_nonneg_left hsK (by positivity)
    calc Real.sqrt (N * Real.sqrt N * sJ) ≤ Real.sqrt (N ^ (3 / 2 + κ)) := Real.sqrt_le_sqrt h
      _ = N ^ (3 / 4 + κ / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]; congr 1; ring
  -- term 3
  have t3 : N / Real.sqrt U ≤ N ^ (1 - u / 2) := by
    have h : N ^ (u / 2) ≤ Real.sqrt U := by
      rw [show N ^ (u / 2) = Real.sqrt (N ^ u) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]; congr 1; ring]
      exact Real.sqrt_le_sqrt hUu
    rw [Real.rpow_sub hN0, Real.rpow_one]
    exact div_le_div_of_nonneg_left hN0.le (Real.rpow_pos_of_pos hN0 _) h
  -- term 4
  have t4 : R * Real.sqrt (N * sJ) ≤ N ^ (1 / 2 + θ + κ / 2) := by
    have h : N * sJ ≤ N ^ (1 + κ) := by
      rw [Real.rpow_add hN0, Real.rpow_one]
      exact mul_le_mul_of_nonneg_left hsK hN0.le
    have h2 : Real.sqrt (N * sJ) ≤ N ^ (1 / 2 + κ / 2) := by
      calc Real.sqrt (N * sJ) ≤ Real.sqrt (N ^ (1 + κ)) := Real.sqrt_le_sqrt h
        _ = N ^ (1 / 2 + κ / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]; congr 1; ring
    calc R * Real.sqrt (N * sJ) ≤ N ^ θ * N ^ (1 / 2 + κ / 2) :=
          mul_le_mul hRθ h2 (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos hN0 _).le
      _ = N ^ (1 / 2 + θ + κ / 2) := by rw [← Real.rpow_add hN0]; congr 1; ring
  linarith

set_option maxHeartbeats 1600000 in
open Classical in
/-- **`typeII_kappa_half`, power-saving form.** Same hypotheses as `typeII_kappa_half`, plus
`N^ρ ≤ R ≤ N^θ`, `N^u ≤ U`, `s·|P| ≤ N^κ`, `ρ, u > 0`, `κ < min (1-2θ) (1/2)`: there is `c > 0`
(depending only on `ρ, u, κ, θ`) with `Σ(R,T) ≤ 4 C Lg N^{1-c}`. In particular the paper range
`κ < min (1-2θ) (1/3)` is covered (`paper_region_covered`). -/
theorem typeII_kappa_half_saving_of_exp (CLS : ℝ) (hCLS : 0 < CLS) (hLS : CoreLam.LSHyp CLS)
    (h1 : C1_LargeSieve)
    {Φ : ℝ → ℂ} (hint : Integrable Φ) (hb : ∀ u, ‖Φ u‖ ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) (hsupp : ∀ u, u ∉ Set.Icc 0 L → Φ u = 0)
    (P : Finset ℝ) (hloc : ∀ x y : ℝ, x ≤ y → (∀ p ∈ P, ¬ (x < p ∧ p ≤ y)) → Φ x = Φ y)
    (s R M K : ℕ) (T N U Lg : ℝ) (hs : 1 ≤ s) (hR : 1 ≤ R) (hM : 1 ≤ M) (hK : 1 ≤ K) (hT : 1 ≤ T)
    (hN : 1 ≤ N) (hU : 0 < U) (hLg : 0 ≤ Lg) (hMK : M ≤ K) (hMKN : (M : ℝ) * K ≤ 2 * N)
    (hUM : U ≤ M) (Rs : Finset ℕ) (hRs : ∀ r ∈ Rs, R < r ∧ r ≤ 2 * R ∧ Nat.Coprime r s)
    (a b : ℕ → ℂ) (α β : ℝ) (hα : ∑ n ∈ Ioc M (2 * M), ‖a n‖ ^ 2 ≤ α)
    (hβ : ∑ n ∈ Ioc K (2 * K), ‖b n‖ ^ 2 ≤ β) (hαM : α ≤ M * Lg) (hβK : β ≤ K * Lg)
    (c : DirichletCharacter ℂ s → ℝ) (hc0 : ∀ ψ, 0 ≤ c ψ) (hc1 : ∑ ψ, c ψ ^ 2 ≤ 1)
    {S : Set ℝ} (hSm : MeasurableSet S) (hSsub : S ⊆ Set.Icc (-(2 * T)) (2 * T))
    (hWT : (∫ t in S, ‖ft Φ t‖ ^ 2) * T ≤ 2 * Real.pi ^ 2 * P.card)
    (Ft : ℝ → ℂ) (hFt : Continuous Ft) (hdom : ∀ t, ‖Ft t‖ ≤ ‖ft Φ t‖)
    {ρ u κ θ c' : ℝ} (e1 : 1 - ρ ≤ 1 - c') (e2 : 3 / 4 + κ / 2 ≤ 1 - c') (e3 : 1 - u / 2 ≤ 1 - c')
    (e4 : 1 / 2 + θ + κ / 2 ≤ 1 - c')
    (hRρ : N ^ ρ ≤ R) (hRθ : (R : ℝ) ≤ N ^ θ) (hUu : N ^ u ≤ U) (hsK : (s : ℝ) * P.card ≤ N ^ κ) :
      ∑ r ∈ Rs, (1 / (Nat.totient r : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
          ∑ ψ : DirichletCharacter ℂ s, c ψ * ∫ t in S,
            ‖Ft t‖ * ‖dpoly a M χ ψ t‖ * ‖dpoly b K χ ψ t‖
      ≤ 4 * Real.sqrt (CLS * (16 * (2 * Real.pi * L) + 128 * Real.pi ^ 2)) * Lg * N ^ (1 - c') := by
  have hmain := typeII_kappa_half CLS hCLS hLS h1 hint hb hL hsupp P hloc s R M K T N U Lg hs hR hM hK hT hN
    hU hLg hMK hMKN hUM Rs hRs a b α β hα hβ hαM hβK c hc0 hc1 hSm hSsub hWT Ft hFt hdom
  refine hmain.trans ?_
  have hbr := bracket_exp (N := N) (R := R) (U := U) (sJ := (s : ℝ) * P.card) (ρ := ρ) (u := u) (κ := κ)
    (θ := θ) hN (by exact_mod_cast hR) hU (by positivity) hRρ hRθ hUu hsK
  have hN0 : 0 < N := by linarith
  have m1 : N ^ (1 - ρ) ≤ N ^ (1 - c') := Real.rpow_le_rpow_of_exponent_le hN e1
  have m2 : N ^ (3 / 4 + κ / 2) ≤ N ^ (1 - c') := Real.rpow_le_rpow_of_exponent_le hN e2
  have m3 : N ^ (1 - u / 2) ≤ N ^ (1 - c') := Real.rpow_le_rpow_of_exponent_le hN e3
  have m4 : N ^ (1 / 2 + θ + κ / 2) ≤ N ^ (1 - c') := Real.rpow_le_rpow_of_exponent_le hN e4
  have hC0 : 0 ≤ Real.sqrt (CLS * (16 * (2 * Real.pi * L) + 128 * Real.pi ^ 2)) * Lg := by positivity
  calc _ ≤ Real.sqrt (CLS * (16 * (2 * Real.pi * L) + 128 * Real.pi ^ 2)) * Lg *
        (N ^ (1 - ρ) + N ^ (3 / 4 + κ / 2) + N ^ (1 - u / 2) + N ^ (1 / 2 + θ + κ / 2)) := by
        exact mul_le_mul_of_nonneg_left hbr hC0
    _ ≤ Real.sqrt (CLS * (16 * (2 * Real.pi * L) + 128 * Real.pi ^ 2)) * Lg * (4 * N ^ (1 - c')) :=
        mul_le_mul_of_nonneg_left (by linarith) hC0
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
open Classical in
/-- **`typeII_kappa_half`, power-saving form** (existential exponent). -/
theorem typeII_kappa_half_saving (CLS : ℝ) (hCLS : 0 < CLS) (hLS : CoreLam.LSHyp CLS)
    (h1 : C1_LargeSieve)
    {Φ : ℝ → ℂ} (hint : Integrable Φ) (hb : ∀ u, ‖Φ u‖ ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) (hsupp : ∀ u, u ∉ Set.Icc 0 L → Φ u = 0)
    (P : Finset ℝ) (hloc : ∀ x y : ℝ, x ≤ y → (∀ p ∈ P, ¬ (x < p ∧ p ≤ y)) → Φ x = Φ y)
    (s R M K : ℕ) (T N U Lg : ℝ) (hs : 1 ≤ s) (hR : 1 ≤ R) (hM : 1 ≤ M) (hK : 1 ≤ K) (hT : 1 ≤ T)
    (hN : 1 ≤ N) (hU : 0 < U) (hLg : 0 ≤ Lg) (hMK : M ≤ K) (hMKN : (M : ℝ) * K ≤ 2 * N)
    (hUM : U ≤ M) (Rs : Finset ℕ) (hRs : ∀ r ∈ Rs, R < r ∧ r ≤ 2 * R ∧ Nat.Coprime r s)
    (a b : ℕ → ℂ) (α β : ℝ) (hα : ∑ n ∈ Ioc M (2 * M), ‖a n‖ ^ 2 ≤ α)
    (hβ : ∑ n ∈ Ioc K (2 * K), ‖b n‖ ^ 2 ≤ β) (hαM : α ≤ M * Lg) (hβK : β ≤ K * Lg)
    (c : DirichletCharacter ℂ s → ℝ) (hc0 : ∀ ψ, 0 ≤ c ψ) (hc1 : ∑ ψ, c ψ ^ 2 ≤ 1)
    {S : Set ℝ} (hSm : MeasurableSet S) (hSsub : S ⊆ Set.Icc (-(2 * T)) (2 * T))
    (hWT : (∫ t in S, ‖ft Φ t‖ ^ 2) * T ≤ 2 * Real.pi ^ 2 * P.card)
    (Ft : ℝ → ℂ) (hFt : Continuous Ft) (hdom : ∀ t, ‖Ft t‖ ≤ ‖ft Φ t‖)
    {ρ u κ θ : ℝ} (hρ : 0 < ρ) (hu : 0 < u) (hκθ : κ < min (1 - 2 * θ) (1 / 2))
    (hRρ : N ^ ρ ≤ R) (hRθ : (R : ℝ) ≤ N ^ θ) (hUu : N ^ u ≤ U) (hsK : (s : ℝ) * P.card ≤ N ^ κ) :
    ∃ c' : ℝ, 0 < c' ∧
      ∑ r ∈ Rs, (1 / (Nat.totient r : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
          ∑ ψ : DirichletCharacter ℂ s, c ψ * ∫ t in S,
            ‖Ft t‖ * ‖dpoly a M χ ψ t‖ * ‖dpoly b K χ ψ t‖
      ≤ 4 * Real.sqrt (CLS * (16 * (2 * Real.pi * L) + 128 * Real.pi ^ 2)) * Lg * N ^ (1 - c') := by
  obtain ⟨c', hc', e1, e2, e3, e4⟩ := typeII_exponents_half (θ := θ) hρ hu hκθ
  exact ⟨c', hc', typeII_kappa_half_saving_of_exp CLS hCLS hLS h1 hint hb hL hsupp P hloc s R M K T N U Lg
    hs hR hM hK hT hN hU hLg hMK hMKN hUM Rs hRs a b α β hα hβ hαM hβK c hc0 hc1 hSm hSsub hWT Ft hFt hdom
    e1 e2 e3 e4 hRρ hRθ hUu hsK⟩

end DigitSums.H1.SH.R1Half

#print axioms DigitSums.H1.SH.R1Half.typeII_kappa_half
#print axioms DigitSums.H1.SH.R1Half.bracket_exp
#print axioms DigitSums.H1.SH.R1Half.typeII_kappa_half_saving
