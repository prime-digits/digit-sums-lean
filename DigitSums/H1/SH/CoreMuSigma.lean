import DigitSums.H1.SH.CoreMuII
/-!
# Core estimate of `prop:small-height` for `f = μ`: the Type I and tail terms

* `sigma2_le`: nonprincipal Type I + tails, `≪ τ(s) N^{O(ε)} log² N · N/A`;
* `sigma1a_le`: principal Type I + tails, `≪ τ(s)² N^{O(ε)} log² N · (N/√(sT) + N/A)`.
-/

open Finset

noncomputable section

namespace DigitSums.H1.SH

namespace CoreMu

open Classical CoreLam

lemma Lg_ge_one {N : ℝ} (hN : 1 ≤ N) : 1 ≤ Real.log (4 * N) := by
  have : Real.exp 1 ≤ 4 * N := by have := Real.exp_one_lt_d9; linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (4 * N) := Real.log_le_log (Real.exp_pos 1) this

lemma sqrt_le_div_A {N A : ℝ} (hA : 1 ≤ A) (hA2 : A ^ 2 ≤ N) : Real.sqrt N ≤ N / A := by
  have hN : 0 ≤ N := le_trans (by positivity) hA2
  rw [le_div_iff₀ (by linarith)]
  have hsA : A ≤ Real.sqrt N := Real.le_sqrt_of_sq_le hA2
  calc Real.sqrt N * A ≤ Real.sqrt N * Real.sqrt N :=
        mul_le_mul_of_nonneg_left hsA (Real.sqrt_nonneg _)
    _ = N := Real.mul_self_sqrt hN

/-- **Nonprincipal Type I and tails.** -/
theorem sigma2_le (Cpv M N β Q' A D Ccnt : ℝ) (s u0 : ℕ) (Qs : Finset ℕ)
    (hcnt : ∀ q ∈ Qs, cnt N q s ≤ Ccnt) (hCcnt : 0 ≤ Ccnt) (hD : 0 ≤ D) (hCpv : 0 ≤ Cpv)
    (hM : 0 ≤ M) (hA : 1 ≤ A) (hA9 : A ^ 9 ≤ N) (hN : 2 ≤ N) (hs : 1 ≤ s) (hQ' : 1 / 2 ≤ Q')
    (hQ : Q' ^ 2 * s * (1 + N * |β|) ≤ N / A ^ 16) (hcard : (Qs.card : ℝ) ≤ 2 * Q')
    (hu0A : (u0 : ℝ) ≤ A ^ 4) :
    ∑ q ∈ Qs, ∑ g ∈ s.divisors,
        Real.sqrt ((s / g : ℕ) : ℝ) * cnt N q s * (EInp Cpv M N β Q' s u0 D + 2 * A ^ 8)
      ≤ (s.divisors.card : ℝ) * Ccnt *
          (4 * D * Cpv * (2 + 4 * M + 4 * Real.pi) * Real.log (4 * N) ^ 2 + 4) * (N / A) := by
  set Lg := Real.log (4 * N) with hLgd
  have hLg := Lg_ge_one (by linarith : (1 : ℝ) ≤ N)
  set T := 1 + N * |β| with hTd
  have hβN : 0 ≤ N * |β| := by positivity
  have hT : 1 ≤ T := by linarith
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hN0 : 0 < N := by linarith
  set τ := (s.divisors.card : ℝ) with hτd
  have hE0 : 0 ≤ EInp Cpv M N β Q' s u0 D + 2 * A ^ 8 := by
    unfold EInp; positivity
  -- sum over `g` and `q`
  have h1 : ∑ q ∈ Qs, ∑ g ∈ s.divisors,
        Real.sqrt ((s / g : ℕ) : ℝ) * cnt N q s * (EInp Cpv M N β Q' s u0 D + 2 * A ^ 8)
      ≤ (Qs.card : ℝ) * (τ * Real.sqrt s * Ccnt * (EInp Cpv M N β Q' s u0 D + 2 * A ^ 8)) := by
    have hq : ∀ q ∈ Qs, ∑ g ∈ s.divisors,
        Real.sqrt ((s / g : ℕ) : ℝ) * cnt N q s * (EInp Cpv M N β Q' s u0 D + 2 * A ^ 8)
        ≤ τ * Real.sqrt s * Ccnt * (EInp Cpv M N β Q' s u0 D + 2 * A ^ 8) := by
      intro q hq
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      have := sum_sqrt_s2_le s hs
      have hc := hcnt q hq
      have h0 := cnt_nonneg N q s
      have : (∑ g ∈ s.divisors, Real.sqrt ((s / g : ℕ) : ℝ)) * cnt N q s
          ≤ τ * Real.sqrt s * Ccnt := by
        gcongr
      exact mul_le_mul_of_nonneg_right this hE0
    refine (Finset.sum_le_sum hq).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  refine h1.trans ?_
  obtain ⟨-, -, hQsq⟩ := t3_sizes N A Q' T s hA hN hs hQ' hT hQ
  -- `|Qs| √s EInp`
  have hf3 : (Qs.card : ℝ) * Real.sqrt s * Real.sqrt (2 * Q' * s) ≤ 4 * (Q' ^ 2 * s) := by
    have e : Real.sqrt (2 * Q' * s) = Real.sqrt (2 * Q') * Real.sqrt s :=
      Real.sqrt_mul (by linarith) _
    have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt (by positivity)
    have h2q : Real.sqrt (2 * Q') ≤ 2 * Q' := sqrt_le_self_of_one_le (by linarith)
    rw [e]
    calc (Qs.card : ℝ) * Real.sqrt s * (Real.sqrt (2 * Q') * Real.sqrt s)
        = (Qs.card : ℝ) * Real.sqrt (2 * Q') * (Real.sqrt s * Real.sqrt s) := by ring
      _ ≤ (2 * Q') * (2 * Q') * s := by rw [hsq]; gcongr
      _ = 4 * (Q' ^ 2 * s) := by ring
  have hu2 : ((u0 ^ 2 : ℕ) : ℝ) ≤ A ^ 8 := by
    push_cast
    calc (u0 : ℝ) ^ 2 ≤ (A ^ 4) ^ 2 := by gcongr
      _ = A ^ 8 := by ring
  have hfac : Lg * (1 + 4 * M + 4 * Real.pi * N * |β|) + Lg ≤ Lg * (2 + 4 * M + 4 * Real.pi) * T := by
    have : 2 + 4 * M + 4 * Real.pi * N * |β| ≤ (2 + 4 * M + 4 * Real.pi) * T := by
      have hp := Real.pi_pos
      rw [hTd]; nlinarith
    nlinarith
  have hA16 : A ^ 8 * (N / A ^ 16) ≤ N / A := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have : A ^ 8 * A ≤ A ^ 16 := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hA (by norm_num)
    nlinarith
  have hEI : (Qs.card : ℝ) * Real.sqrt s * EInp Cpv M N β Q' s u0 D
      ≤ 4 * D * Cpv * (2 + 4 * M + 4 * Real.pi) * Lg ^ 2 * (N / A) := by
    unfold EInp
    rw [← hLgd]
    calc (Qs.card : ℝ) * Real.sqrt s * (((u0 ^ 2 : ℕ) : ℝ) * D * (Cpv * Real.sqrt (2 * Q' * s) * Lg *
          (Lg * (1 + 4 * M + 4 * Real.pi * N * |β|) + Lg)))
        = ((Qs.card : ℝ) * Real.sqrt s * Real.sqrt (2 * Q' * s)) * ((u0 ^ 2 : ℕ) : ℝ) * D * Cpv * Lg *
          (Lg * (1 + 4 * M + 4 * Real.pi * N * |β|) + Lg) := by ring
      _ ≤ (4 * (Q' ^ 2 * s)) * A ^ 8 * D * Cpv * Lg * (Lg * (2 + 4 * M + 4 * Real.pi) * T) := by
          gcongr
      _ = 4 * D * Cpv * (2 + 4 * M + 4 * Real.pi) * Lg ^ 2 * (A ^ 8 * (Q' ^ 2 * s * T)) := by ring
      _ ≤ 4 * D * Cpv * (2 + 4 * M + 4 * Real.pi) * Lg ^ 2 * (A ^ 8 * (N / A ^ 16)) := by gcongr
      _ ≤ 4 * D * Cpv * (2 + 4 * M + 4 * Real.pi) * Lg ^ 2 * (N / A) := by gcongr
  have hA2N : A ^ 2 ≤ N := (pow_le_pow_right₀ hA (by norm_num)).trans hA9
  have hsN := sqrt_le_div_A hA hA2N
  have hTail : (Qs.card : ℝ) * Real.sqrt s * (2 * A ^ 8) ≤ 4 * (N / A) := by
    have hsT : Real.sqrt s ≤ Real.sqrt s * Real.sqrt T :=
      le_mul_of_one_le_right (Real.sqrt_nonneg _) (by rw [Real.one_le_sqrt]; exact hT)
    have hQ0 : 0 ≤ Q' := by linarith
    calc (Qs.card : ℝ) * Real.sqrt s * (2 * A ^ 8) ≤ (2 * Q') * (Real.sqrt s * Real.sqrt T) *
          (2 * A ^ 8) := by gcongr
      _ = 4 * A ^ 8 * (Q' * Real.sqrt s * Real.sqrt T) := by ring
      _ ≤ 4 * A ^ 8 * (Real.sqrt N / A ^ 8) := by gcongr
      _ = 4 * Real.sqrt N := by field_simp
      _ ≤ 4 * (N / A) := by linarith
  have hτ0 : 0 ≤ τ := by positivity
  calc (Qs.card : ℝ) * (τ * Real.sqrt s * Ccnt * (EInp Cpv M N β Q' s u0 D + 2 * A ^ 8))
      = τ * Ccnt * ((Qs.card : ℝ) * Real.sqrt s * EInp Cpv M N β Q' s u0 D
          + (Qs.card : ℝ) * Real.sqrt s * (2 * A ^ 8)) := by ring
    _ ≤ τ * Ccnt * (4 * D * Cpv * (2 + 4 * M + 4 * Real.pi) * Lg ^ 2 * (N / A) + 4 * (N / A)) := by
        gcongr
    _ = _ := by ring

/-- **Principal Type I and tails.** -/
theorem sigma1a_le (M N β A D Ccnt Sinv : ℝ) (s u0 : ℕ) (Qs : Finset ℕ)
    (hcnt : ∀ q ∈ Qs, cnt N q s ≤ Ccnt) (hCcnt : 0 ≤ Ccnt) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hSinv : ∑ q ∈ Qs, 1 / (q.totient : ℝ) ≤ Sinv)
    (hA : 1 ≤ A) (hA9 : A ^ 9 ≤ N) (hN : 2 ≤ N) (hs : 1 ≤ s) (hu01 : 1 ≤ u0)
    (hu0A : (u0 : ℝ) ≤ A ^ 4) :
    ∑ q ∈ Qs, ∑ g ∈ s.divisors,
        (1 / (q.totient : ℝ)) * W2 s g * (cnt N q s * (EIp M N β u0 g D + 2 * N / (g * A ^ 4)))
      ≤ Sinv * Ccnt * (s.divisors.card : ℝ) ^ 2 *
          (8 * D * (2 + 4 * M) * Real.log (4 * N) ^ 2 + 2) *
          (N / Real.sqrt (s * (1 + N * |β|)) + N / A) := by
  set Lg := Real.log (4 * N) with hLgd
  have hLg := Lg_ge_one (by linarith : (1 : ℝ) ≤ N)
  set T := 1 + N * |β| with hTd
  have hβN : 0 ≤ N * |β| := by positivity
  have hT : 1 ≤ T := by linarith
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  have hN0 : 0 < N := by linarith
  set τ := (s.divisors.card : ℝ) with hτd
  have hτ0 : 0 ≤ τ := by positivity
  have hsq0 : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
  have hu2 : (1 : ℝ) ≤ ((u0 ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hu8 : ((u0 ^ 2 : ℕ) : ℝ) ≤ A ^ 8 := by
    push_cast
    calc (u0 : ℝ) ^ 2 ≤ (A ^ 4) ^ 2 := by gcongr
      _ = A ^ 8 := by ring
  have hA8N : A ^ 8 ≤ N := (pow_le_pow_right₀ hA (by norm_num)).trans hA9
  have hlog : 1 + Real.log ((u0 ^ 2 : ℕ) : ℝ) ≤ 2 * Lg := by
    have : Real.log ((u0 ^ 2 : ℕ) : ℝ) ≤ Lg := Real.log_le_log (by linarith) (by linarith)
    linarith
  -- pointwise in `g`
  set B := D * (Lg * (2 + 4 * M)) with hBd
  have hB0 : 0 ≤ B := by positivity
  have hEIp : ∀ g ∈ s.divisors, EIp M N β u0 g D + 2 * N / (g * A ^ 4)
      ≤ B * (8 * Lg * (N / T)) * (1 / (g : ℝ)) + B * A ^ 8 + 2 * (N / A ^ 4) * (1 / (g : ℝ)) := by
    intro g hg
    have hgs := Nat.dvd_of_mem_divisors hg
    have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hgs (by omega)
    have hg0 : (0 : ℝ) < g := by exact_mod_cast hg1
    unfold EIp
    rw [← hLgd, ← hTd]
    have e1 : Lg * (1 + 4 * M) + Lg = Lg * (2 + 4 * M) := by ring
    rw [e1]
    have e2 : 4 * N / (g * T) = 4 * (N / T) * (1 / (g : ℝ)) := by field_simp
    have e3 : 2 * N / (g * A ^ 4) = 2 * (N / A ^ 4) * (1 / (g : ℝ)) := by field_simp
    rw [e2, e3]
    have hNT : 0 ≤ N / T := by positivity
    have : 4 * (N / T) * (1 / (g : ℝ)) * (1 + Real.log ((u0 ^ 2 : ℕ) : ℝ)) + ((u0 ^ 2 : ℕ) : ℝ)
        ≤ 8 * Lg * (N / T) * (1 / (g : ℝ)) + A ^ 8 := by
      have h0 : 0 ≤ 4 * (N / T) * (1 / (g : ℝ)) := by positivity
      have := mul_le_mul_of_nonneg_left hlog h0
      linear_combination this + hu8
    have hB := mul_le_mul_of_nonneg_left this hB0
    rw [← hBd]
    linear_combination hB
  have hsumg : ∑ g ∈ s.divisors, W2 s g * (EIp M N β u0 g D + 2 * N / (g * A ^ 4))
      ≤ τ ^ 2 * ((8 * B * Lg + 2) * (N / Real.sqrt (s * T)) + B * (N / A) + 2 * (N / A)) := by
    have h1 := sum_W2_div_le s hs
    have h2 := sum_W2_le s hs
    calc ∑ g ∈ s.divisors, W2 s g * (EIp M N β u0 g D + 2 * N / (g * A ^ 4))
        ≤ ∑ g ∈ s.divisors, W2 s g * ((B * (8 * Lg * (N / T)) + 2 * (N / A ^ 4)) * (1 / (g : ℝ))
            + B * A ^ 8) := by
          refine Finset.sum_le_sum fun g hg => mul_le_mul_of_nonneg_left ?_ (W2_nonneg s g)
          have := hEIp g hg; linear_combination this
      _ = (B * (8 * Lg * (N / T)) + 2 * (N / A ^ 4)) * ∑ g ∈ s.divisors, W2 s g * (1 / (g : ℝ))
            + B * A ^ 8 * ∑ g ∈ s.divisors, W2 s g := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun g _ => by ring
      _ ≤ (B * (8 * Lg * (N / T)) + 2 * (N / A ^ 4)) * (τ ^ 2 / Real.sqrt s)
            + B * A ^ 8 * τ ^ 2 := by
          have : 0 ≤ B * (8 * Lg * (N / T)) + 2 * (N / A ^ 4) := by positivity
          gcongr
      _ ≤ τ ^ 2 * ((8 * B * Lg + 2) * (N / Real.sqrt (s * T)) + B * (N / A) + 2 * (N / A)) := by
          have hsT : Real.sqrt (s * T) ≤ Real.sqrt s * T := by
            rw [Real.sqrt_mul hs0.le]
            exact mul_le_mul_of_nonneg_left (sqrt_le_self_of_one_le hT) hsq0.le
          have hP1 : N / T / Real.sqrt s ≤ N / Real.sqrt (s * T) := by
            rw [div_div, mul_comm T]
            exact div_le_div_of_nonneg_left hN0.le (Real.sqrt_pos.2 (by positivity)) hsT
          have hP2 : N / A ^ 4 / Real.sqrt s ≤ N / A := by
            rw [div_div]
            apply div_le_div_of_nonneg_left hN0.le (by positivity)
            have : A ≤ A ^ 4 := le_self_pow₀ hA (by norm_num)
            have : 1 ≤ Real.sqrt s := by rw [Real.one_le_sqrt]; exact hs1
            nlinarith
          have hP3 : A ^ 8 ≤ N / A := by
            rw [le_div_iff₀ (by linarith)]
            have : A ^ 8 * A = A ^ 9 := by ring
            linarith
          have e : (B * (8 * Lg * (N / T)) + 2 * (N / A ^ 4)) * (τ ^ 2 / Real.sqrt s)
              = τ ^ 2 * (8 * B * Lg * (N / T / Real.sqrt s) + 2 * (N / A ^ 4 / Real.sqrt s)) := by
            ring
          rw [e]
          have hτ2 : 0 ≤ τ ^ 2 := by positivity
          have hBL : 0 ≤ 8 * B * Lg := by positivity
          have : 8 * B * Lg * (N / T / Real.sqrt s) + 2 * (N / A ^ 4 / Real.sqrt s)
              + B * A ^ 8 ≤ (8 * B * Lg + 2) * (N / Real.sqrt (s * T)) + B * (N / A)
                + 2 * (N / A) := by
            have hP0 : 0 ≤ N / Real.sqrt (s * T) := by positivity
            linear_combination mul_le_mul_of_nonneg_left hP1 hBL +
              mul_le_mul_of_nonneg_left hP3 hB0 + 2 * hP2 + 2 * hP0
          have := mul_le_mul_of_nonneg_left this hτ2
          linear_combination this
  -- sum over `q`
  have hq : ∑ q ∈ Qs, ∑ g ∈ s.divisors,
        (1 / (q.totient : ℝ)) * W2 s g * (cnt N q s * (EIp M N β u0 g D + 2 * N / (g * A ^ 4)))
      ≤ ∑ q ∈ Qs, (1 / (q.totient : ℝ)) * (Ccnt * (τ ^ 2 *
          ((8 * B * Lg + 2) * (N / Real.sqrt (s * T)) + B * (N / A) + 2 * (N / A)))) := by
    refine Finset.sum_le_sum fun q hq => ?_
    have hc := hcnt q hq
    have hc0 := cnt_nonneg N q s
    have e : ∑ g ∈ s.divisors, (1 / (q.totient : ℝ)) * W2 s g *
        (cnt N q s * (EIp M N β u0 g D + 2 * N / (g * A ^ 4)))
        = (1 / (q.totient : ℝ)) * (cnt N q s *
          ∑ g ∈ s.divisors, W2 s g * (EIp M N β u0 g D + 2 * N / (g * A ^ 4))) := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by ring
    rw [e]
    have hE0 : 0 ≤ ∑ g ∈ s.divisors, W2 s g * (EIp M N β u0 g D + 2 * N / (g * A ^ 4)) := by
      refine Finset.sum_nonneg fun g hg => mul_nonneg (W2_nonneg s g) ?_
      unfold EIp
      have := Real.log_nonneg hu2
      positivity
    gcongr
  refine hq.trans ?_
  rw [← Finset.sum_mul]
  have hSinv0 : 0 ≤ ∑ q ∈ Qs, 1 / (q.totient : ℝ) := Finset.sum_nonneg fun q _ => by positivity
  have hX0 : 0 ≤ Ccnt * (τ ^ 2 * ((8 * B * Lg + 2) * (N / Real.sqrt (s * T)) + B * (N / A)
      + 2 * (N / A))) := by positivity
  calc (∑ q ∈ Qs, 1 / (q.totient : ℝ)) * (Ccnt * (τ ^ 2 *
          ((8 * B * Lg + 2) * (N / Real.sqrt (s * T)) + B * (N / A) + 2 * (N / A))))
      ≤ Sinv * (Ccnt * (τ ^ 2 *
          ((8 * B * Lg + 2) * (N / Real.sqrt (s * T)) + B * (N / A) + 2 * (N / A)))) :=
        mul_le_mul_of_nonneg_right hSinv hX0
    _ ≤ Sinv * Ccnt * τ ^ 2 * (8 * D * (2 + 4 * M) * Lg ^ 2 + 2) *
          (N / Real.sqrt (s * T) + N / A) := by
        have hSv : 0 ≤ Sinv := hSinv0.trans hSinv
        have hP1 : 0 ≤ N / Real.sqrt (s * T) := by positivity
        have hP2 : 0 ≤ N / A := by positivity
        have hLL : Lg ≤ Lg ^ 2 := le_self_pow₀ hLg (by norm_num)
        have h0 : 0 ≤ D * (2 + 4 * M) := by positivity
        have hBL : B ≤ D * (2 + 4 * M) * Lg ^ 2 := by
          have : B = D * (2 + 4 * M) * Lg := by rw [hBd]; ring
          rw [this]; exact mul_le_mul_of_nonneg_left hLL h0
        have hBL2 : 8 * B * Lg = 8 * D * (2 + 4 * M) * Lg ^ 2 := by rw [hBd]; ring
        have hin : (8 * B * Lg + 2) * (N / Real.sqrt (s * T)) + B * (N / A) + 2 * (N / A)
            ≤ (8 * D * (2 + 4 * M) * Lg ^ 2 + 2) * (N / Real.sqrt (s * T) + N / A) := by
          have hK0 : 0 ≤ D * (2 + 4 * M) * Lg ^ 2 := by positivity
          have : B ≤ 8 * D * (2 + 4 * M) * Lg ^ 2 := by linarith
          have h1 := mul_le_mul_of_nonneg_right this hP2
          rw [hBL2]
          linear_combination h1
        have h0 : 0 ≤ Sinv * Ccnt * τ ^ 2 := by positivity
        calc Sinv * (Ccnt * (τ ^ 2 * ((8 * B * Lg + 2) * (N / Real.sqrt (s * T)) + B * (N / A)
              + 2 * (N / A))))
            = Sinv * Ccnt * τ ^ 2 * ((8 * B * Lg + 2) * (N / Real.sqrt (s * T)) + B * (N / A)
              + 2 * (N / A)) := by ring
          _ ≤ Sinv * Ccnt * τ ^ 2 * ((8 * D * (2 + 4 * M) * Lg ^ 2 + 2) *
              (N / Real.sqrt (s * T) + N / A)) := mul_le_mul_of_nonneg_left hin h0
          _ = _ := by ring

end CoreMu

end DigitSums.H1.SH
