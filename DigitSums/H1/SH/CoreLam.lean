import DigitSums.H1.SH.CoreLamAssembly
/-!
# The core estimate of `prop:small-height` for `f = Λ`

Paper 1 v4.3, `prop:small-height`, Steps 2–9 for the von Mangoldt function:
`coreBound_vonMangoldt : CoreBound vonMangoldtC`, given the literature inputs `Inputs`
((C1) large sieve, (C2) Gallagher, (C4) Pólya–Vinogradov, (C6) derivative tests).

The reusable steps live in `CoreLamChar.lean` (character expansion, primitive characters,
regrouping), `CoreLamTypeI.lean` (Type I sums) and `CoreLamTypeII.lean` (Type II sums);
`CoreLamAssembly.lean` specialises them to `Λ`; this file fixes the parameters
(`δ = η/16`, `U = ⌊N^{η/4}⌋`, `A = 6` in `lem:mellin-sd`, `ε₁ = ε/4`) and concludes.
-/

open Finset MeasureTheory Complex
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

noncomputable section

namespace DigitSums.H1.SH

open DigitSums.H1.Spec (e)

namespace CoreLam

/-- The sizes of `A = N^{η/16}` for `N ≥ 64^{1/η}`. -/
lemma A_facts (η N : ℝ) (hη : 0 < η) (hη1 : η < 1) (hN0 : (64 : ℝ) ^ (1 / η) ≤ N)
    (hN : 2 ≤ N) :
    1 < N ^ (η / 16) ∧ 8 ≤ (N ^ (η / 16)) ^ 8 ∧ 2 ≤ (N ^ (η / 16)) ^ 4 ∧
      (N ^ (η / 16)) ^ 9 ≤ N ∧ N ^ (1 - η / 16) = N / N ^ (η / 16) ∧
      N ^ (1 - η) = N / (N ^ (η / 16)) ^ 16 ∧ N ^ (2 * (η / 16)) = (N ^ (η / 16)) ^ 2 := by
  have hNpos : 0 < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  set A := N ^ (η / 16) with hAd
  have hA1 : 1 ≤ A := Real.one_le_rpow hN1 (by positivity)
  have hApow : ∀ k : ℕ, A ^ k = N ^ (η / 16 * k) := fun k => by
    rw [hAd, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  have hA16 : A ^ 16 = N ^ η := by rw [hApow]; congr 1; push_cast; ring
  have hNη : 64 ≤ N ^ η := by
    have h1 : ((64 : ℝ) ^ (1 / η)) ^ η ≤ N ^ η :=
      Real.rpow_le_rpow (by positivity) hN0 hη.le
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hη.ne', Real.rpow_one] at h1
  have hA8 : 8 ≤ A ^ 8 := by
    have h : (A ^ 8) ^ 2 = A ^ 16 := by rw [← pow_mul]
    have : 64 ≤ (A ^ 8) ^ 2 := by rw [h, hA16]; exact hNη
    nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ A) 8]
  have hA4 : 2 ≤ A ^ 4 := by
    have h : (A ^ 4) ^ 2 = A ^ 8 := by rw [← pow_mul]
    have : 8 ≤ (A ^ 4) ^ 2 := by rw [h]; exact hA8
    nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ A) 4]
  refine ⟨?_, hA8, hA4, ?_, ?_, ?_, ?_⟩
  · by_contra h; push Not at h
    have : A ^ 8 ≤ 1 := pow_le_one₀ (by linarith) h
    linarith
  · rw [hApow]
    calc N ^ (η / 16 * ((9 : ℕ) : ℝ)) ≤ N ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; nlinarith)
      _ = N := Real.rpow_one N
  · rw [Real.rpow_sub hNpos, Real.rpow_one]
  · rw [Real.rpow_sub hNpos, Real.rpow_one, hA16]
  · rw [hApow]; congr 1; push_cast; ring

/-- The Vaughan cutoff `u₀ = ⌊A⁴⌋`. -/
lemma u0_facts (A N : ℝ) (hA1' : 1 < A) (hA4 : 2 ≤ A ^ 4) (hA9 : A ^ 9 ≤ N) :
    ((⌊A ^ 4⌋₊ : ℕ) : ℝ) ≤ A ^ 4 ∧ A ^ 4 / 2 ≤ ((⌊A ^ 4⌋₊ : ℕ) : ℝ) ∧ 1 ≤ ⌊A ^ 4⌋₊ ∧
      ((⌊A ^ 4⌋₊ : ℕ) : ℝ) < N ∧ (((⌊A ^ 4⌋₊ ^ 2 : ℕ) : ℕ) : ℝ) ≤ 4 * N ∧
      ((⌊A ^ 4⌋₊ : ℕ) : ℝ) ^ 2 ≤ A ^ 8 := by
  have hA1 : 1 ≤ A := hA1'.le
  have hu0le : ((⌊A ^ 4⌋₊ : ℕ) : ℝ) ≤ A ^ 4 := Nat.floor_le (by positivity)
  have hu0ge : A ^ 4 / 2 ≤ ((⌊A ^ 4⌋₊ : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one (A ^ 4)
    linarith
  have hu8 : ((⌊A ^ 4⌋₊ : ℕ) : ℝ) ^ 2 ≤ A ^ 8 := by
    calc ((⌊A ^ 4⌋₊ : ℕ) : ℝ) ^ 2 ≤ (A ^ 4) ^ 2 := by gcongr
      _ = A ^ 8 := by ring
  refine ⟨hu0le, hu0ge, ?_, ?_, ?_, hu8⟩
  · have : (1 : ℝ) ≤ ((⌊A ^ 4⌋₊ : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  · have : A ^ 4 < A ^ 9 := pow_lt_pow_right₀ hA1' (by norm_num)
    linarith
  · push_cast
    have : A ^ 8 ≤ A ^ 9 := pow_le_pow_right₀ hA1 (by norm_num)
    have : 0 ≤ A ^ 9 := by positivity
    linarith

/-- `|β| u₀² s ≤ 1/2`. -/
lemma gamma_fact (A N Q' β u : ℝ) (s : ℕ) (hA8 : 8 ≤ A ^ 8) (hN : 0 < N) (hQ' : 1 / 2 ≤ Q')
    (hQ : Q' ^ 2 * s * (1 + N * |β|) ≤ N / A ^ 16) (hu : u ≤ A ^ 8) (hu0 : 0 ≤ u) :
    |β| * u * s ≤ 1 / 2 := by
  have hA0 : 0 < A ^ 8 := by linarith
  have hA16 : A ^ 16 = A ^ 8 * A ^ 8 := by ring
  have h14 : (1 / 4 : ℝ) ≤ Q' ^ 2 := by nlinarith
  have hs0 : (0 : ℝ) ≤ s := by positivity
  have hβ := abs_nonneg β
  have hsT : (s : ℝ) * (1 + N * |β|) ≤ 4 * (N / A ^ 16) := by
    have : (1 / 4) * ((s : ℝ) * (1 + N * |β|)) ≤ Q' ^ 2 * s * (1 + N * |β|) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right h14 (by positivity)
    linarith
  have hβs : |β| * s ≤ 4 / A ^ 16 := by
    have h1 : N * (|β| * s) ≤ s * (1 + N * |β|) := by nlinarith
    have h4 : N * (|β| * s) ≤ N * (4 / A ^ 16) := by
      have := h1.trans hsT
      have e : 4 * (N / A ^ 16) = N * (4 / A ^ 16) := by ring
      linarith
    exact le_of_mul_le_mul_left h4 hN
  calc |β| * u * s = (|β| * s) * u := by ring
    _ ≤ (4 / A ^ 16) * A ^ 8 := by
        gcongr
    _ = 4 / A ^ 8 := by rw [hA16]; field_simp
    _ ≤ 1 / 2 := by rw [div_le_div_iff₀ hA0 (by norm_num)]; linarith

end CoreLam

namespace CoreLam

/-- `log⁴(4N) ((4N)^{ε/4})³ ≤ (16/ε)⁴ 4^ε N^ε`. -/
lemma log_pow_bound (ε N : ℝ) (hε : 0 < ε) (hN : 1 ≤ N) :
    Real.log (4 * N) ^ 4 * ((4 * N) ^ (ε / 4)) ^ 3 ≤ (4 / (ε / 4)) ^ 4 * 4 ^ ε * N ^ ε := by
  have h4N : (0 : ℝ) < 4 * N := by linarith
  have hε1 : 0 < ε / 4 := by positivity
  have hl := Real.log_le_rpow_div h4N.le (by positivity : 0 < ε / 4 / 4)
  have hl0 : 0 ≤ Real.log (4 * N) := Real.log_nonneg (by linarith)
  have hpow : ((4 * N) ^ (ε / 4 / 4)) ^ 4 = (4 * N) ^ (ε / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h4N.le]; congr 1; push_cast; ring
  have h1 : Real.log (4 * N) ^ 4 ≤ (4 / (ε / 4)) ^ 4 * (4 * N) ^ (ε / 4) := by
    calc Real.log (4 * N) ^ 4 ≤ ((4 * N) ^ (ε / 4 / 4) / (ε / 4 / 4)) ^ 4 := by gcongr
      _ = (4 / (ε / 4)) ^ 4 * ((4 * N) ^ (ε / 4 / 4)) ^ 4 := by
          rw [div_pow, div_div_eq_mul_div]; field_simp
      _ = (4 / (ε / 4)) ^ 4 * (4 * N) ^ (ε / 4) := by rw [hpow]
  have h3 : ((4 * N) ^ (ε / 4)) ^ 3 = (4 * N) ^ (3 * (ε / 4)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h4N.le]; congr 1; push_cast; ring
  have hfin : (4 * N) ^ (ε / 4) * (4 * N) ^ (3 * (ε / 4)) = 4 ^ ε * N ^ ε := by
    rw [← Real.rpow_add h4N, Real.mul_rpow (by norm_num) (by linarith)]; congr 2 <;> ring
  calc Real.log (4 * N) ^ 4 * ((4 * N) ^ (ε / 4)) ^ 3
      ≤ (4 / (ε / 4)) ^ 4 * (4 * N) ^ (ε / 4) * ((4 * N) ^ (ε / 4)) ^ 3 := by
        gcongr
    _ = (4 / (ε / 4)) ^ 4 * ((4 * N) ^ (ε / 4) * (4 * N) ^ (3 * (ε / 4))) := by rw [h3]; ring
    _ = _ := by rw [hfin]; ring

/-- Collecting the four terms. -/
lemma final_combine (Mρ Cinv Cτ Cpv C CK2 CLS CA Lg Z τ ZQ P1 P2 K3 x1 x2 x3 x4 : ℝ)
    (hMρ : 0 ≤ Mρ) (hCinv : 0 ≤ Cinv) (hCτ : 0 ≤ Cτ) (hCpv : 0 ≤ Cpv) (hC : 0 ≤ C)
    (hCK2 : 0 ≤ CK2) (hCLS : 0 ≤ CLS) (hCA : 0 ≤ CA) (hLg : 1 ≤ Lg) (hZ : 1 ≤ Z) (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ Cτ * Z) (hZQ0 : 0 ≤ ZQ) (hZQ : ZQ ≤ Z) (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2)
    (hK3 : 0 ≤ K3)
    (h1 : x1 ≤ 16 * (2 + 4 * Mρ) * (Cinv * ZQ) * τ ^ 2 * Lg ^ 3 * (P1 + P2))
    (h2 : x2 ≤ 8 * Cpv * (2 + 4 * Mρ + 4 * Real.pi) * Lg ^ 3 * P2)
    (h3 : x3 ≤ 9 * Cτ * Z * Lg ^ 4 * (C / (2 * Real.pi) * CK2 * CLS * Z * τ * K3 + 16 * CA * I2)
      * (P1 + P2))
    (h4 : x4 ≤ 8 * Lg * P2) :
    x1 + x2 + x3 + x4 ≤ (16 * (2 + 4 * Mρ) * Cinv * Cτ ^ 2 + 8 * Cpv * (2 + 4 * Mρ + 4 * Real.pi)
      + 9 * Cτ * (C / (2 * Real.pi) * CK2 * CLS * Cτ * K3 + 16 * CA * I2) + 8) *
        (Lg ^ 4 * Z ^ 3) * (P1 + P2) := by
  have hI2 := I2_nonneg
  have hpi := Real.pi_pos
  have hS : 0 ≤ P1 + P2 := by positivity
  have hL3 : Lg ^ 3 ≤ Lg ^ 4 * Z ^ 3 := by
    have : Lg ^ 3 ≤ Lg ^ 4 := pow_le_pow_right₀ hLg (by norm_num)
    have : Lg ^ 4 ≤ Lg ^ 4 * Z ^ 3 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hZ)
    linarith
  have hL1 : Lg ≤ Lg ^ 4 * Z ^ 3 := by
    have : Lg ≤ Lg ^ 3 := le_self_pow₀ hLg (by norm_num)
    linarith
  have hP2S : P2 ≤ P1 + P2 := by linarith
  have e1 : x1 ≤ 16 * (2 + 4 * Mρ) * Cinv * Cτ ^ 2 * (Lg ^ 4 * Z ^ 3) * (P1 + P2) := by
    refine h1.trans ?_
    have hτ2 : τ ^ 2 ≤ Cτ ^ 2 * Z ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hτ0 hτ 2
    have : (Cinv * ZQ) * τ ^ 2 * Lg ^ 3 ≤ Cinv * Cτ ^ 2 * (Lg ^ 4 * Z ^ 3) := by
      have hL34 : Lg ^ 3 ≤ Lg ^ 4 := pow_le_pow_right₀ hLg (by norm_num)
      calc (Cinv * ZQ) * τ ^ 2 * Lg ^ 3 ≤ (Cinv * Z) * (Cτ ^ 2 * Z ^ 2) * Lg ^ 3 := by gcongr
        _ ≤ (Cinv * Z) * (Cτ ^ 2 * Z ^ 2) * Lg ^ 4 := by gcongr
        _ = Cinv * Cτ ^ 2 * (Lg ^ 4 * Z ^ 3) := by ring
    have h0 : 0 ≤ 16 * (2 + 4 * Mρ) := by positivity
    calc 16 * (2 + 4 * Mρ) * (Cinv * ZQ) * τ ^ 2 * Lg ^ 3 * (P1 + P2)
        = 16 * (2 + 4 * Mρ) * ((Cinv * ZQ) * τ ^ 2 * Lg ^ 3) * (P1 + P2) := by ring
      _ ≤ 16 * (2 + 4 * Mρ) * (Cinv * Cτ ^ 2 * (Lg ^ 4 * Z ^ 3)) * (P1 + P2) := by gcongr
      _ = _ := by ring
  have e2 : x2 ≤ 8 * Cpv * (2 + 4 * Mρ + 4 * Real.pi) * (Lg ^ 4 * Z ^ 3) * (P1 + P2) := by
    refine h2.trans ?_
    have h0 : 0 ≤ 8 * Cpv * (2 + 4 * Mρ + 4 * Real.pi) := by positivity
    gcongr
  have e3 : x3 ≤ 9 * Cτ * (C / (2 * Real.pi) * CK2 * CLS * Cτ * K3 + 16 * CA * I2) *
      (Lg ^ 4 * Z ^ 3) * (P1 + P2) := by
    refine h3.trans ?_
    have hin : Z * (C / (2 * Real.pi) * CK2 * CLS * Z * τ * K3 + 16 * CA * I2)
        ≤ (C / (2 * Real.pi) * CK2 * CLS * Cτ * K3 + 16 * CA * I2) * Z ^ 3 := by
      have hc : 0 ≤ C / (2 * Real.pi) * CK2 * CLS * K3 := by positivity
      have a : Z * (C / (2 * Real.pi) * CK2 * CLS * Z * τ * K3)
          ≤ C / (2 * Real.pi) * CK2 * CLS * Cτ * K3 * Z ^ 3 := by
        calc Z * (C / (2 * Real.pi) * CK2 * CLS * Z * τ * K3)
            = (C / (2 * Real.pi) * CK2 * CLS * K3) * (Z * Z) * τ := by ring
          _ ≤ (C / (2 * Real.pi) * CK2 * CLS * K3) * (Z * Z) * (Cτ * Z) := by gcongr
          _ = _ := by ring
      have b : Z * (16 * CA * I2) ≤ 16 * CA * I2 * Z ^ 3 := by
        have : Z ≤ Z ^ 3 := le_self_pow₀ hZ (by norm_num)
        nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) hCA) hI2]
      nlinarith
    calc 9 * Cτ * Z * Lg ^ 4 * (C / (2 * Real.pi) * CK2 * CLS * Z * τ * K3 + 16 * CA * I2) *
          (P1 + P2)
        = 9 * Cτ * Lg ^ 4 * (P1 + P2) *
            (Z * (C / (2 * Real.pi) * CK2 * CLS * Z * τ * K3 + 16 * CA * I2)) := by ring
      _ ≤ 9 * Cτ * Lg ^ 4 * (P1 + P2) *
            ((C / (2 * Real.pi) * CK2 * CLS * Cτ * K3 + 16 * CA * I2) * Z ^ 3) := by gcongr
      _ = _ := by ring
  have e4 : x4 ≤ 8 * (Lg ^ 4 * Z ^ 3) * (P1 + P2) := by
    refine h4.trans ?_
    gcongr
  have := add_le_add (add_le_add (add_le_add e1 e2) e3) e4
  refine this.trans (le_of_eq ?_)
  ring

end CoreLam

open CoreLam in
-- The proof instantiates all the constants and checks ~40 numeric side conditions in one
-- declaration; the default heartbeat budget is not enough.
set_option maxHeartbeats 1000000 in
/-- **The core estimate of `prop:small-height` for `f = Λ`** (Paper 1 v4.3, eq.
`small-height-core`, Steps 2–9), from the literature inputs (C1), (C2), (C4), (C6). -/
theorem coreBound_vonMangoldt (I : Inputs) : CoreBound DigitSums.H1.Spec.vonMangoldtC := by
  intro η ε hη hη1 hε
  have hϱ := isStepC_smoothTransition
  obtain ⟨Mρ, hMρ0, hMρ⟩ := hϱ.exists_bound 1
  have hM : ∀ y, |deriv Real.smoothTransition y| ≤ Mρ := by
    intro y; have := hMρ y; rwa [iteratedDeriv_one] at this
  obtain ⟨Cpv, hCpv, hT1⟩ := DigitSums.H1.SH.T1 I.c4
  obtain ⟨CLS, hCLS, hLS⟩ := lsHyp_of_inputs I.c1 I.c2
  set ε1 := ε / 4 with hε1d
  have hε1 : 0 < ε1 := by positivity
  obtain ⟨CK2, hK2⟩ := K2 ε1 hε1
  have hCK2 : 0 ≤ CK2 := by
    have h := hK2 1 le_rfl 1 le_rfl
    simp at h
    linarith
  obtain ⟨Cinv, hCinv, hinv⟩ := sum_inv_totient_le ε1 hε1
  obtain ⟨Cτ, hCτ, hτ⟩ := H4.tau_bound ε1 hε1
  obtain ⟨C, hC0, hCA⟩ := mellin_sd_of_isStepC I.c6a I.c6b _ hϱ (η / 16) (by positivity)
    (by linarith)
  obtain ⟨CA, hCA0, hmel⟩ := hCA 6 (by norm_num)
  set K3 := 4 + 48 * Real.sqrt (8 * Real.pi) + 128 * Real.pi * Real.sqrt 2 with hK3
  set K0 := 16 * (2 + 4 * Mρ) * Cinv * Cτ ^ 2 + 8 * Cpv * (2 + 4 * Mρ + 4 * Real.pi)
    + 9 * Cτ * (C / (2 * Real.pi) * CK2 * CLS * Cτ * K3 + 16 * CA * I2) + 8 with hK0
  refine ⟨K0 * (4 / ε1) ^ 4 * 4 ^ ε, (64 : ℝ) ^ (1 / η), ?_⟩
  intro N hN0 hN β h' s hs hh' Q' hQ' hQ Qs hQs a ha L U hLU
  -- basic sizes
  have hNpos : 0 < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  obtain ⟨hA1', hA8, hA4, hA9, hP2, hNmη, hN2δ⟩ := A_facts η N hη hη1 hN0 hN
  set A := N ^ (η / 16) with hAd
  have hA1 : 1 ≤ A := hA1'.le
  rw [hNmη] at hQ
  set T := 1 + N * |β| with hTd
  have hβN : 0 ≤ N * |β| := by positivity
  have hT : 1 ≤ T := by linarith
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  obtain ⟨h2Q, hs4, -⟩ := t3_sizes N A Q' T s hA1 hN hs hQ' hT hQ
  have hQs4 : 2 * Q' * s ≤ 4 * N := by
    have h1 : 2 * Q' ≤ 4 * Q' ^ 2 := by nlinarith
    have h2 : Q' ^ 2 * s ≤ Q' ^ 2 * s * T := le_mul_of_one_le_right (by positivity) hT
    have h3 : Q' ^ 2 * s * T ≤ N := hQ.trans (div_le_self hNpos.le (one_le_pow₀ hA1))
    nlinarith
  -- the Vaughan cutoff
  obtain ⟨hu0le, hu0ge, hu01, hu0N, hu0sq, hu8⟩ := u0_facts A N hA1' hA4 hA9
  set u0 := ⌊A ^ 4⌋₊ with hu0d
  have hγ : |β| * ((u0 ^ 2 : ℕ) : ℝ) * s ≤ 1 / 2 := by
    have := gamma_fact A N Q' β ((u0 : ℝ) ^ 2) s hA8 hNpos hQ' hQ hu8 (by positivity)
    push_cast; exact this
  -- Mellin data
  have hΔ : 0 < N ^ (1 - η / 16) := Real.rpow_pos_of_pos hNpos _
  set C1 := C * T ^ (-(1 / 2 : ℝ)) with hC1d
  set C2 := CA * N ^ (-(6 : ℝ)) with hC2d
  set T1v := A ^ 2 * (1 + 8 * Real.pi * N * |β|) with hT1vd
  have hC1 : 0 ≤ C1 := by positivity
  have hC2 : 0 ≤ C2 := by positivity
  have hT1v : 1 ≤ T1v := by
    have : 1 ≤ A ^ 2 := one_le_pow₀ hA1
    have : 1 ≤ 1 + 8 * Real.pi * N * |β| := by
      have : 0 ≤ 8 * Real.pi * N * |β| := by positivity
      linarith
    nlinarith
  have hmd : ∀ q ∈ Qs,
      (∀ x : ℝ, 0 < x → Fw Real.smoothTransition (N ^ (1 - η / 16)) (L q) (U q) β x
        = (1 / (2 * Real.pi)) * ∫ t : ℝ,
          mellinT (Fw Real.smoothTransition (N ^ (1 - η / 16)) (L q) (U q) β) t *
            (x : ℂ) ^ (-((t : ℂ) * Complex.I))) ∧
      (∀ t, ‖mellinT (Fw Real.smoothTransition (N ^ (1 - η / 16)) (L q) (U q) β) t‖ ≤ C1) ∧
      (∀ t, T1v ≤ |t| → ‖mellinT (Fw Real.smoothTransition (N ^ (1 - η / 16)) (L q) (U q) β) t‖
        ≤ C2 * (1 + |t|) ^ (-(2 : ℝ))) := by
    intro q hq
    obtain ⟨h1, h2, h3⟩ := hLU q hq
    have hm := hmel N (L q) (U q) β hN1 h1 h2 h3
    dsimp only at hm
    obtain ⟨hi, hb, ht⟩ := hm
    refine ⟨hi, hb, fun t htT => ?_⟩
    rw [hN2δ] at ht
    exact ht t htT
  have hMD : MellinData Qs (fun q x => Fw Real.smoothTransition (N ^ (1 - η / 16)) (L q) (U q) β x)
      (fun q t => mellinT (Fw Real.smoothTransition (N ^ (1 - η / 16)) (L q) (U q) β) t)
      C1 C2 T1v := by
    have hcont : ∀ q ∈ Qs, Continuous
        (fun t => mellinT (Fw Real.smoothTransition (N ^ (1 - η / 16)) (L q) (U q) β) t) :=
      fun q hq => continuous_mellinT_Fw hϱ hΔ (by linarith [(hLU q hq).1])
        (by linarith [(hLU q hq).2.1, hΔ]) β
    refine ⟨fun q hq => ?_, hcont, fun q hq => (hmd q hq).1, fun q hq => (hmd q hq).2.1,
      fun q hq => (hmd q hq).2.2⟩
    exact integrable_of_bounds _ (hcont q hq) C1 C2 T1v hC1 hC2 (by linarith)
      (hmd q hq).2.1 (hmd q hq).2.2
  -- the divisor bound
  set Z := (4 * N) ^ ε1 with hZd
  have hZ1 : 1 ≤ Z := Real.one_le_rpow (by linarith) hε1.le
  have hτZ : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ 4 * N → (m.divisors.card : ℝ) ≤ Cτ * Z := by
    intro m hm1 hm4
    refine (hτ m hm1).trans (mul_le_mul_of_nonneg_left ?_ hCτ.le)
    exact Real.rpow_le_rpow (by positivity) hm4 hε1.le
  have hBa : 0 < Cτ * Z := by positivity
  have hBa' : ∀ m : ℕ, (m : ℝ) ≤ 4 * N → ‖(aII u0 m : ℂ)‖ ≤ Cτ * Z := by
    intro m hm
    rw [Complex.norm_real, Real.norm_eq_abs]
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, aII_eq_zero_of_le u0 0 (Nat.zero_le _), abs_zero]; exact hBa.le
    · exact (abs_aII_le u0 m).trans (hτZ m h0 hm)
  -- the structural bound
  have hstr := core_structural Cpv hCpv hT1 hM CLS hCLS hLS CK2 ε1 hK2 hCK2 N η β h' s Qs a L U Q'
    hN hs hh' hQ' hQs4 hQs hLU u0 hu01 hu0N hu0sq hγ _ C1 C2 T1v hT1v hC1 hC2 hMD (Cτ * Z) hBa
    hBa'
  -- the four terms
  have hLg : 1 ≤ Real.log (4 * N) := by
    have : Real.exp 1 ≤ 4 * N := by have := Real.exp_one_lt_d9; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (4 * N) := Real.log_le_log (Real.exp_pos 1) this
  have h2Q1 : 1 ≤ 2 * Q' := by linarith
  have hQsub : Qs ⊆ Icc 1 ⌊2 * Q'⌋₊ := fun q hq => by
    obtain ⟨h1, h2, -⟩ := hQs q hq
    exact Finset.mem_Icc.2 ⟨h1, Nat.le_floor h2⟩
  have hcard : (Qs.card : ℝ) ≤ 2 * Q' := by
    have := Finset.card_le_card hQsub
    rw [Nat.card_Icc] at this
    have h' : (Qs.card : ℝ) ≤ (⌊2 * Q'⌋₊ : ℝ) := by exact_mod_cast (this.trans (by omega))
    exact h'.trans (Nat.floor_le (by linarith))
  have hSq0 : 0 ≤ ∑ q ∈ Qs, 1 / (q.totient : ℝ) := Finset.sum_nonneg fun q _ => by positivity
  have hSq : ∑ q ∈ Qs, 1 / (q.totient : ℝ) ≤ Cinv * (2 * Q') ^ ε1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hQsub fun q _ _ => by positivity).trans
      (hinv (2 * Q') h2Q1)
  have hZQ : (2 * Q') ^ ε1 ≤ Z := Real.rpow_le_rpow (by linarith) h2Q hε1.le
  have hZQ0 : 0 ≤ (2 * Q') ^ ε1 := Real.rpow_nonneg (by linarith) _
  have hτs : (s.divisors.card : ℝ) ≤ Cτ * Z := hτZ s hs hs4
  have t1 := term1_le Mρ N A β _ (Cinv * (2 * Q') ^ ε1) s u0 hMρ0 hA1 hs hN1 hA9 hu01 hu0le hLg
    hSq hSq0
  have t2 := term2_le Cpv Mρ N A Q' β s u0 (Qs.card : ℝ) hCpv.le hMρ0 hA1 hs hQ' hNpos hQ hcard
    (by positivity) hu01 hu0le hLg
  have t3 := term3_le C CK2 CLS CA Cτ Z ε1 N A Q' β s u0 Qs hC0.le hCK2 hCLS.le hCA0.le hCτ.le hZ1
    hZQ hA1 hA9 hN hs hQ' hQ hcard hu0ge hLg
  have t4 := term4_le N A Q' T (Real.log (4 * N)) (Qs.card : ℝ) s hA1 hs hQ' hT hQ hcard
    (by positivity) (by linarith) hNpos
  have hsT0 : 0 < (s : ℝ) * T := by positivity
  have hP1 : 0 ≤ N / Real.sqrt (s * T) := by positivity
  have hP2' : 0 ≤ N / A := by positivity
  have hfc := final_combine Mρ Cinv Cτ Cpv C CK2 CLS CA (Real.log (4 * N)) Z
    (s.divisors.card : ℝ) ((2 * Q') ^ ε1) (N / Real.sqrt (s * T)) (N / A) K3 _ _ _ _ hMρ0
    hCinv.le hCτ.le hCpv.le hC0.le hCK2 hCLS.le hCA0.le hLg hZ1 (by positivity) hτs hZQ0 hZQ hP1
    hP2' (by positivity) t1 t2 t3 t4
  have hlp : Real.log (4 * N) ^ 4 * Z ^ 3 ≤ (4 / ε1) ^ 4 * 4 ^ ε * N ^ ε :=
    log_pow_bound ε N hε hN1
  have hK00 : 0 ≤ K0 := by
    have := I2_nonneg
    have : 0 ≤ K3 := by positivity
    positivity
  refine hstr.trans (hfc.trans ?_)
  rw [rpow_neg_half_eq hsT0, hP2, ← div_eq_mul_inv]
  calc K0 * (Real.log (4 * N) ^ 4 * Z ^ 3) * (N / Real.sqrt (s * T) + N / A)
      ≤ K0 * ((4 / ε1) ^ 4 * 4 ^ ε * N ^ ε) * (N / Real.sqrt (s * T) + N / A) := by gcongr
    _ = K0 * (4 / ε1) ^ 4 * 4 ^ ε * N ^ ε * (N / Real.sqrt (s * T) + N / A) := by ring

end DigitSums.H1.SH

#print axioms DigitSums.H1.SH.coreBound_vonMangoldt
