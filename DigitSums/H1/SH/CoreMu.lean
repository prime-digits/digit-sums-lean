import DigitSums.H1.SH.CoreMuSigmaII
/-!
# The core estimate of `prop:small-height` for `f = μ`

Paper 1 v4.3, `prop:small-height`, Steps 2–6 for the Möbius function:
`coreBound_moebius : CoreBound moebiusC`, from the literature inputs `Inputs`
((C1) large sieve, (C2) Gallagher, (C4) Pólya–Vinogradov, (C6) derivative tests).

Route (see `CoreMuArith` … `CoreMuSigmaII`): `n = g m` with `g = (n, s)` (`step2_sum`);
characters mod `q` and mod `s/g`, the latter lifted to `s` (`char_expansion_g`); for each pair
`μ χ ψ_s = (μ 1_{(·,qs)=1}) λ` and `μ 1_{(·,P)=1} = 1_{P^∞} * μ` (`conv_sum`), the `d ∣ (qs)^∞`
beyond a cut (`gd > N/A⁸`, resp. `d > A⁴` for the principal pair, `λ = 1`) bounded trivially;
Vaughan's identity for `μ` on the remaining inner sums; Type I by `typeI_np` / `typeI_p`;
Type II by `typeII_gen` (weights `1/φ(q)` restricted to `rad(d) ∣ q`, giving the factor
`1/φ(rad d)`). Parameters: `A = N^{η/16} ≥ 2`, `u₀ = ⌊A⁴⌋`, `ε₁ = ε/16`.
-/

open Finset MeasureTheory Complex
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace DigitSums.H1.SH

open DigitSums.H1.Spec (e)

namespace CoreMu

open Classical CoreLam

/-- Summing `per_q_mu` over `q`. -/
theorem core_split_mu (Cpv : ℝ) (hCpv : 0 < Cpv)
    (hT1 : ∀ (m : ℕ), 2 ≤ m → ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 →
      ∀ (a b : ℝ) (g g' : ℝ → ℂ), 0 ≤ a → a ≤ b →
        (∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x) → IntervalIntegrable g' volume a b →
        ‖∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, χ (n : ZMod m) * g n‖
          ≤ Cpv * Real.sqrt m * Real.log m * (‖g b‖ + ∫ x in a..b, ‖g' x‖))
    {M : ℝ} (hM : ∀ y, |deriv Real.smoothTransition y| ≤ M)
    (N η β : ℝ) (h' : ℤ) (s : ℕ) (Qs : Finset ℕ) (a : ℕ → ℕ) (L U : ℕ → ℝ) (Q' A : ℝ)
    (hN : 1 ≤ N) (hs : 1 ≤ s) (hh' : IsCoprime h' (s : ℤ)) (hQs4 : 2 * Q' * s ≤ 4 * N)
    (hQs : ∀ q ∈ Qs, 1 ≤ q ∧ (q : ℝ) ≤ 2 * Q' ∧ Nat.Coprime q s)
    (ha : ∀ q, Nat.Coprime (a q) q)
    (hLU : ∀ q ∈ Qs, N ≤ L q ∧ L q + 2 * N ^ (1 - η / 16) ≤ U q ∧ U q ≤ 2 * N)
    (hA : 1 < A) (hsA : (s : ℝ) * A ^ 8 < N) (hβs : |β| * s * A ^ 12 ≤ 1 / 2)
    (u0 : ℕ) (hu0 : 1 ≤ u0) (hu0A : (u0 : ℝ) ≤ A ^ 4) (D : ℝ)
    (hD : ∀ ℓ ∈ Icc 1 (u0 ^ 2), ‖(mmI u0 ℓ : ℂ)‖ ≤ D) :
    CoreSum DigitSums.H1.Spec.moebiusC N η β h' s Qs a L U
      ≤ ∑ q ∈ Qs, ∑ g ∈ s.divisors,
          (1 / (q.totient : ℝ)) * W2 s g * (cnt N q s * (EIp M N β u0 g D + 2 * N / (g * A ^ 4)))
        + ∑ q ∈ Qs, ∑ g ∈ s.divisors, (1 / (q.totient : ℝ)) * W2 s g *
            ∑ d ∈ Icc 1 ⌊A ^ 4⌋₊, ‖TII u0 ⌊2 * N⌋₊ g d (Fq N η β L U q) (fun _ => 1)‖
        + ∑ q ∈ Qs, ∑ g ∈ s.divisors,
            Real.sqrt ((s / g : ℕ) : ℝ) * cnt N q s * (EInp Cpv M N β Q' s u0 D + 2 * A ^ 8)
        + ∑ q ∈ Qs, ∑ g ∈ s.divisors, (1 / (q.totient : ℝ)) * W2 s g *
            ∑ d ∈ Icc 1 ⌊N / (g * A ^ 8)⌋₊, (if Sm q d then ∑ χ : DirichletCharacter ℂ q,
              ∑ ψ : DirichletCharacter ℂ s, (if Nat.Coprime χ.conductor d then
                ‖TII u0 ⌊2 * N⌋₊ g d (Fq N η β L U q) (lamPair χ ψ)‖ else 0) else 0) := by
  unfold CoreSum
  have hper : ∀ q ∈ Qs, ‖∑ n ∈ Icc 1 ⌊2 * N⌋₊, (if n ≡ a q [MOD q] then
        DigitSums.H1.Spec.moebiusC n *
          Fw Real.smoothTransition (N ^ (1 - η / 16)) (L q) (U q) β n *
            e ((h' : ℝ) * n / s) else 0)‖
      ≤ ∑ g ∈ s.divisors,
          ((1 / (q.totient : ℝ)) * W2 s g * (cnt N q s * (EIp M N β u0 g D + 2 * N / (g * A ^ 4)))
          + (1 / (q.totient : ℝ)) * W2 s g *
              ∑ d ∈ Icc 1 ⌊A ^ 4⌋₊, ‖TII u0 ⌊2 * N⌋₊ g d (Fq N η β L U q) (fun _ => 1)‖
          + Real.sqrt ((s / g : ℕ) : ℝ) * cnt N q s * (EInp Cpv M N β Q' s u0 D + 2 * A ^ 8)
          + (1 / (q.totient : ℝ)) * W2 s g * ∑ d ∈ Icc 1 ⌊N / (g * A ^ 8)⌋₊,
              (if Sm q d then ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ s,
                (if Nat.Coprime χ.conductor d then
                  ‖TII u0 ⌊2 * N⌋₊ g d (Fq N η β L U q) (lamPair χ ψ)‖ else 0) else 0)) := by
    intro q hq
    obtain ⟨hq1, hq2, hq3⟩ := hQs q hq
    obtain ⟨h1, h2, -⟩ := hLU q hq
    exact per_q_mu Cpv hCpv hT1 hM N η β h' s q (a q) (L q) (U q) Q' A hN hs hh' hQs4 hq1 hq2 hq3
      (ha q) ⟨h1, h2⟩ hA hsA hβs u0 hu0 hu0A D hD
  refine (Finset.sum_le_sum hper).trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib]

/-- Collecting the four terms: each is `≤ k_i log⁴(4N) Z⁸ (P₁ + P₂)`. -/
lemma final_mu_combine (Lg Z P1 P2 τ Sinv Wt0 Rsum Cinv C3 Cτ CK2 CR Cpv M CLS C CA : ℝ)
    (x1a x1b x2 x3 : ℝ) (hLg : 1 ≤ Lg) (hZ : 1 ≤ Z) (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ Cτ * Z) (hSinv0 : 0 ≤ Sinv) (hSinv : Sinv ≤ Cinv * Z)
    (hWt00 : 0 ≤ Wt0) (hWt0 : Wt0 ≤ CK2 * Z) (hR0 : 0 ≤ Rsum) (hR : Rsum ≤ CR * Z ^ 3)
    (hCinv : 0 ≤ Cinv) (hC3 : 0 ≤ C3) (hCτ : 0 ≤ Cτ) (hCK2 : 0 ≤ CK2) (hCR : 0 ≤ CR)
    (hCpv : 0 ≤ Cpv) (hM : 0 ≤ M) (hCLS : 0 ≤ CLS) (hC : 0 ≤ C) (hCA : 0 ≤ CA)
    (h1a : x1a ≤ Sinv * (C3 * Z ^ 2) * τ ^ 2 * (8 * (Cτ * Z) * (2 + 4 * M) * Lg ^ 2 + 2) *
      (P1 + P2))
    (h1b : x1b ≤ 9 * Lg ^ 2 * (Cτ * Z) * τ ^ 2 *
      (Wt0 * CLS / (2 * Real.pi) * C * KII * Lg ^ 2 + CA * I2) * (P1 + P2))
    (h2 : x2 ≤ τ * (C3 * Z ^ 2) *
      (4 * (Cτ * Z) * Cpv * (2 + 4 * M + 4 * Real.pi) * Lg ^ 2 + 4) * P2)
    (h3 : x3 ≤ 9 * Lg ^ 2 * (Cτ * Z) * τ ^ 2 *
      (Wt0 * Rsum * CLS / (2 * Real.pi) * C * KII * Lg + CA * I2) * (P1 + P2)) :
    x1a + x1b + x2 + x3 ≤
      (Cinv * C3 * Cτ ^ 2 * (8 * Cτ * (2 + 4 * M) + 2)
        + 9 * Cτ ^ 3 * (CK2 * CLS / (2 * Real.pi) * C * KII + CA * I2)
        + Cτ * C3 * (4 * Cτ * Cpv * (2 + 4 * M + 4 * Real.pi) + 4)
        + 9 * Cτ ^ 3 * (CK2 * CR * CLS / (2 * Real.pi) * C * KII + CA * I2)) *
        (Lg ^ 4 * Z ^ 8) * (P1 + P2) := by
  have hpi := Real.pi_pos
  have hKII := KII_nonneg
  have hI2 := I2_nonneg
  have hS : 0 ≤ P1 + P2 := by positivity
  have hZ0 : 0 ≤ Z := by linarith
  have hLg0 : 0 ≤ Lg := by linarith
  have hτ2 : τ ^ 2 ≤ (Cτ * Z) ^ 2 := pow_le_pow_left₀ hτ0 hτ 2
  -- monotone powers
  have hZk : ∀ k l : ℕ, k ≤ l → Z ^ k ≤ Z ^ l := fun k l h => pow_le_pow_right₀ hZ h
  have hLk : ∀ k l : ℕ, k ≤ l → Lg ^ k ≤ Lg ^ l := fun k l h => pow_le_pow_right₀ hLg h
  have hLZ : ∀ a b : ℕ, a ≤ 4 → b ≤ 8 → Lg ^ a * Z ^ b ≤ Lg ^ 4 * Z ^ 8 := fun a b ha hb =>
    mul_le_mul (hLk a 4 ha) (hZk b 8 hb) (by positivity) (by positivity)
  -- term 1a
  have e1a : x1a ≤ Cinv * C3 * Cτ ^ 2 * (8 * Cτ * (2 + 4 * M) + 2) * (Lg ^ 4 * Z ^ 8) *
      (P1 + P2) := by
    refine h1a.trans ?_
    have hin : 8 * (Cτ * Z) * (2 + 4 * M) * Lg ^ 2 + 2 ≤ (8 * Cτ * (2 + 4 * M) + 2) * (Lg ^ 2 * Z) := by
      have : 1 ≤ Lg ^ 2 * Z := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hLg) hZ
      have h0 : 0 ≤ 8 * Cτ * (2 + 4 * M) := by positivity
      nlinarith
    calc Sinv * (C3 * Z ^ 2) * τ ^ 2 * (8 * (Cτ * Z) * (2 + 4 * M) * Lg ^ 2 + 2) * (P1 + P2)
        ≤ (Cinv * Z) * (C3 * Z ^ 2) * (Cτ * Z) ^ 2 * ((8 * Cτ * (2 + 4 * M) + 2) * (Lg ^ 2 * Z))
          * (P1 + P2) := by gcongr
      _ = Cinv * C3 * Cτ ^ 2 * (8 * Cτ * (2 + 4 * M) + 2) * (Lg ^ 2 * Z ^ 6) * (P1 + P2) := by
          ring
      _ ≤ _ := by
          have := hLZ 2 6 (by norm_num) (by norm_num)
          gcongr
  -- term 1b
  have e1b : x1b ≤ 9 * Cτ ^ 3 * (CK2 * CLS / (2 * Real.pi) * C * KII + CA * I2) *
      (Lg ^ 4 * Z ^ 8) * (P1 + P2) := by
    refine h1b.trans ?_
    have hin : Wt0 * CLS / (2 * Real.pi) * C * KII * Lg ^ 2 + CA * I2
        ≤ (CK2 * CLS / (2 * Real.pi) * C * KII + CA * I2) * (Lg ^ 2 * Z) := by
      have h1 : Wt0 * CLS / (2 * Real.pi) * C * KII * Lg ^ 2
          ≤ CK2 * CLS / (2 * Real.pi) * C * KII * (Lg ^ 2 * Z) := by
        have : Wt0 * CLS / (2 * Real.pi) * C * KII * Lg ^ 2
            = (CLS / (2 * Real.pi) * C * KII * Lg ^ 2) * Wt0 := by ring
        rw [this]
        calc (CLS / (2 * Real.pi) * C * KII * Lg ^ 2) * Wt0
            ≤ (CLS / (2 * Real.pi) * C * KII * Lg ^ 2) * (CK2 * Z) := by gcongr
          _ = _ := by ring
      have h2 : CA * I2 ≤ CA * I2 * (Lg ^ 2 * Z) :=
        le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hLg) hZ)
      linarith
    calc 9 * Lg ^ 2 * (Cτ * Z) * τ ^ 2 * (Wt0 * CLS / (2 * Real.pi) * C * KII * Lg ^ 2 + CA * I2)
          * (P1 + P2)
        ≤ 9 * Lg ^ 2 * (Cτ * Z) * (Cτ * Z) ^ 2 *
            ((CK2 * CLS / (2 * Real.pi) * C * KII + CA * I2) * (Lg ^ 2 * Z)) * (P1 + P2) := by
          gcongr
      _ = 9 * Cτ ^ 3 * (CK2 * CLS / (2 * Real.pi) * C * KII + CA * I2) * (Lg ^ 4 * Z ^ 4)
            * (P1 + P2) := by ring
      _ ≤ _ := by
          have := hLZ 4 4 (by norm_num) (by norm_num)
          gcongr
  -- term 2
  have e2 : x2 ≤ Cτ * C3 * (4 * Cτ * Cpv * (2 + 4 * M + 4 * Real.pi) + 4) *
      (Lg ^ 4 * Z ^ 8) * (P1 + P2) := by
    refine h2.trans ?_
    have hin : 4 * (Cτ * Z) * Cpv * (2 + 4 * M + 4 * Real.pi) * Lg ^ 2 + 4
        ≤ (4 * Cτ * Cpv * (2 + 4 * M + 4 * Real.pi) + 4) * (Lg ^ 2 * Z) := by
      have : 1 ≤ Lg ^ 2 * Z := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hLg) hZ
      have h0 : 0 ≤ 4 * Cτ * Cpv * (2 + 4 * M + 4 * Real.pi) := by positivity
      nlinarith
    have hP : P2 ≤ P1 + P2 := by linarith
    calc τ * (C3 * Z ^ 2) * (4 * (Cτ * Z) * Cpv * (2 + 4 * M + 4 * Real.pi) * Lg ^ 2 + 4) * P2
        ≤ (Cτ * Z) * (C3 * Z ^ 2) * ((4 * Cτ * Cpv * (2 + 4 * M + 4 * Real.pi) + 4) * (Lg ^ 2 * Z))
          * (P1 + P2) := by gcongr
      _ = Cτ * C3 * (4 * Cτ * Cpv * (2 + 4 * M + 4 * Real.pi) + 4) * (Lg ^ 2 * Z ^ 4)
            * (P1 + P2) := by ring
      _ ≤ _ := by
          have := hLZ 2 4 (by norm_num) (by norm_num)
          gcongr
  -- term 3
  have e3 : x3 ≤ 9 * Cτ ^ 3 * (CK2 * CR * CLS / (2 * Real.pi) * C * KII + CA * I2) *
      (Lg ^ 4 * Z ^ 8) * (P1 + P2) := by
    refine h3.trans ?_
    have hin : Wt0 * Rsum * CLS / (2 * Real.pi) * C * KII * Lg + CA * I2
        ≤ (CK2 * CR * CLS / (2 * Real.pi) * C * KII + CA * I2) * (Lg * Z ^ 4) := by
      have h1 : Wt0 * Rsum * CLS / (2 * Real.pi) * C * KII * Lg
          ≤ CK2 * CR * CLS / (2 * Real.pi) * C * KII * (Lg * Z ^ 4) := by
        have : Wt0 * Rsum * CLS / (2 * Real.pi) * C * KII * Lg
            = (CLS / (2 * Real.pi) * C * KII * Lg) * (Wt0 * Rsum) := by ring
        rw [this]
        calc (CLS / (2 * Real.pi) * C * KII * Lg) * (Wt0 * Rsum)
            ≤ (CLS / (2 * Real.pi) * C * KII * Lg) * ((CK2 * Z) * (CR * Z ^ 3)) := by gcongr
          _ = _ := by ring
      have h2 : CA * I2 ≤ CA * I2 * (Lg * Z ^ 4) :=
        le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hLg (one_le_pow₀ hZ))
      linarith
    calc 9 * Lg ^ 2 * (Cτ * Z) * τ ^ 2 *
          (Wt0 * Rsum * CLS / (2 * Real.pi) * C * KII * Lg + CA * I2) * (P1 + P2)
        ≤ 9 * Lg ^ 2 * (Cτ * Z) * (Cτ * Z) ^ 2 *
            ((CK2 * CR * CLS / (2 * Real.pi) * C * KII + CA * I2) * (Lg * Z ^ 4)) * (P1 + P2) := by
          gcongr
      _ = 9 * Cτ ^ 3 * (CK2 * CR * CLS / (2 * Real.pi) * C * KII + CA * I2) * (Lg ^ 3 * Z ^ 7)
            * (P1 + P2) := by ring
      _ ≤ _ := by
          have := hLZ 3 7 (by norm_num) (by norm_num)
          gcongr
  have := add_le_add (add_le_add (add_le_add e1a e1b) e2) e3
  refine this.trans (le_of_eq ?_)
  ring

/-- `log⁴(4N) ((4N)^{ε/16})⁸ ≤ (32/ε)⁴ 4^ε N^ε`. -/
lemma log_pow_bound_mu (ε N : ℝ) (hε : 0 < ε) (hN : 1 ≤ N) :
    Real.log (4 * N) ^ 4 * ((4 * N) ^ (ε / 16)) ^ 8 ≤ (8 / ε) ^ 4 * 4 ^ ε * N ^ ε := by
  have h4N : (0 : ℝ) < 4 * N := by linarith
  have hl := Real.log_le_rpow_div h4N.le (by positivity : 0 < ε / 8)
  have hl0 : 0 ≤ Real.log (4 * N) := Real.log_nonneg (by linarith)
  have hpow : ((4 * N) ^ (ε / 8)) ^ 4 = (4 * N) ^ (ε / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h4N.le]; congr 1; push_cast; ring
  have h1 : Real.log (4 * N) ^ 4 ≤ (8 / ε) ^ 4 * (4 * N) ^ (ε / 2) := by
    calc Real.log (4 * N) ^ 4 ≤ ((4 * N) ^ (ε / 8) / (ε / 8)) ^ 4 := by gcongr
      _ = (8 / ε) ^ 4 * ((4 * N) ^ (ε / 8)) ^ 4 := by
          rw [div_pow]; field_simp
      _ = (8 / ε) ^ 4 * (4 * N) ^ (ε / 2) := by rw [hpow]
  have h8 : ((4 * N) ^ (ε / 16)) ^ 8 = (4 * N) ^ (ε / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h4N.le]; congr 1; push_cast; ring
  have hfin : (4 * N) ^ (ε / 2) * (4 * N) ^ (ε / 2) = 4 ^ ε * N ^ ε := by
    rw [← Real.rpow_add h4N, Real.mul_rpow (by norm_num) (by linarith)]; congr 2 <;> ring
  calc Real.log (4 * N) ^ 4 * ((4 * N) ^ (ε / 16)) ^ 8
      ≤ (8 / ε) ^ 4 * (4 * N) ^ (ε / 2) * ((4 * N) ^ (ε / 16)) ^ 8 := by gcongr
    _ = (8 / ε) ^ 4 * ((4 * N) ^ (ε / 2) * (4 * N) ^ (ε / 2)) := by rw [h8]; ring
    _ = _ := by rw [hfin]; ring

/-- The sizes of `A = N^{η/16}` for `N ≥ (2^16)^{1/η}`. -/
lemma A_facts_mu (η N : ℝ) (hη : 0 < η) (hη1 : η < 1) (hN0 : ((2 : ℝ) ^ 16) ^ (1 / η) ≤ N)
    (hN : 2 ≤ N) :
    2 ≤ N ^ (η / 16) ∧ (N ^ (η / 16)) ^ 9 ≤ N ∧ N ^ (1 - η / 16) = N / N ^ (η / 16) ∧
      N ^ (1 - η) = N / (N ^ (η / 16)) ^ 16 ∧ N ^ (2 * (η / 16)) = (N ^ (η / 16)) ^ 2 := by
  have hNpos : 0 < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  set A := N ^ (η / 16) with hAd
  have hApow : ∀ k : ℕ, A ^ k = N ^ (η / 16 * k) := fun k => by
    rw [hAd, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  have hA16 : A ^ 16 = N ^ η := by rw [hApow]; congr 1; push_cast; ring
  have hNη : (2 : ℝ) ^ 16 ≤ N ^ η := by
    have h1 : (((2 : ℝ) ^ 16) ^ (1 / η)) ^ η ≤ N ^ η :=
      Real.rpow_le_rpow (by positivity) hN0 hη.le
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hη.ne', Real.rpow_one] at h1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_contra h; push Not at h
    have hA0 : 0 ≤ A := by positivity
    have : A ^ 16 < 2 ^ 16 := pow_lt_pow_left₀ h hA0 (by norm_num)
    linarith
  · rw [hApow]
    calc N ^ (η / 16 * ((9 : ℕ) : ℝ)) ≤ N ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; nlinarith)
      _ = N := Real.rpow_one N
  · rw [Real.rpow_sub hNpos, Real.rpow_one]
  · rw [Real.rpow_sub hNpos, Real.rpow_one, hA16]
  · rw [hApow]; congr 1; push_cast; ring

end CoreMu

end DigitSums.H1.SH
