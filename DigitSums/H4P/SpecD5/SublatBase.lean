import DigitSums.H4P.SpecD5.AppM

/-!
# Q12909: `lem:sublattice-l1`, part (1), second inequality, and base facts on `ĝ_W`.
Definitions `ghat, ghatL1, eta1, W1of, sublatMajor` are verbatim copies of
`H4P.SpecD5` (AppM.lean) so that the gate can replace them by an import.
-/

open Finset Filter
open scoped BigOperators

namespace H4P.SpecD5
open H4P.SpecHL

theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  have : (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem norm_ghat_le (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (W : ℕ) (t : ℤ) : ‖ghat b γ W t‖ ≤ 1 := by
  unfold ghat
  have hN : (0 : ℝ) < (b : ℝ) ^ W := by positivity
  rw [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
  have h1 : ‖∑ r ∈ range (b ^ W),
      e (γ * (sb b ((r % b ^ W : ℕ) : ℤ) : ℝ)) * e (-((r : ℝ) * (t : ℝ) / ((b : ℝ) ^ W)))‖
      ≤ (b : ℝ) ^ W := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ r ∈ range (b ^ W),
        ‖e (γ * (sb b ((r % b ^ W : ℕ) : ℤ) : ℝ)) * e (-((r : ℝ) * (t : ℝ) / ((b : ℝ) ^ W)))‖ = 1 := by
      intro r _; rw [norm_mul, norm_e, norm_e, one_mul]
    rw [Finset.sum_congr rfl this]; simp
  rw [one_div, inv_mul_le_iff₀ hN]
  simpa using h1

theorem ghatL1_le (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (m : ℕ) : ghatL1 b γ m ≤ (b : ℝ) ^ m := by
  unfold ghatL1
  calc ∑ t ∈ range (b ^ m), ‖ghat b γ m t‖ ≤ ∑ t ∈ range (b ^ m), (1 : ℝ) :=
        Finset.sum_le_sum (fun t _ => norm_ghat_le b hb γ m t)
    _ = (b : ℝ) ^ m := by simp


theorem orth_sum (N r : ℕ) (hN : 0 < N) (hr : r < N) :
    ∑ t ∈ range N, e (-((r : ℝ) * (t : ℝ) / (N : ℝ))) = if r = 0 then (N : ℂ) else 0 := by
  set ζ : ℂ := e (-((r : ℝ) / (N : ℝ))) with hζ
  have hpow : ∀ t : ℕ, e (-((r : ℝ) * (t : ℝ) / (N : ℝ))) = ζ ^ t := by
    intro t
    rw [hζ]; unfold e
    rw [← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  simp_rw [hpow]
  split_ifs with h0
  · subst h0; simp [hζ, e]
  · have hne : ζ ≠ 1 := by
      rw [hζ]; unfold e
      intro h
      rw [Complex.exp_eq_one_iff] at h
      obtain ⟨n, hn⟩ := h
      have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
      have h2 : (r : ℂ) = -(n : ℂ) * N := by
        have := hn
        push_cast at this
        field_simp at this
        linear_combination (-1 : ℂ) * this
      have h4 : (r : ℤ) = -n * N := by exact_mod_cast h2
      have h5 : (0 : ℤ) ≤ r := by positivity
      have h6 : (r : ℤ) < N := by exact_mod_cast hr
      have h7 : (0:ℤ) < N := by exact_mod_cast hN
      rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
      · have : -n * N ≥ N := by nlinarith
        omega
      · apply h0; subst hn0; simpa using h4
      · have : -n * N < 0 := by nlinarith
        omega
    have hN1 : ζ ^ N = 1 := by
      rw [hζ]; unfold e
      rw [← Complex.exp_natCast_mul]
      have : (N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((-((r : ℝ) / (N : ℝ)) : ℝ) : ℂ))
          = ((-(r : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
        push_cast; field_simp
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hne, hN1]; simp


theorem sum_ghat (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (W : ℕ) :
    ∑ t ∈ range (b ^ W), ghat b γ W (t : ℤ) = 1 := by
  have hN : 0 < b ^ W := by positivity
  have hNc : ((b : ℂ) ^ W) ≠ 0 := by
    have : (b : ℂ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    exact pow_ne_zero _ this
  unfold ghat
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hin : ∀ r ∈ range (b ^ W),
      ∑ t ∈ range (b ^ W), e (γ * (sb b ((r % b ^ W : ℕ) : ℤ) : ℝ)) *
        e (-((r : ℝ) * (((t : ℤ) : ℝ)) / ((b : ℝ) ^ W))) =
      e (γ * (sb b ((r % b ^ W : ℕ) : ℤ) : ℝ)) * (if r = 0 then ((b ^ W : ℕ) : ℂ) else 0) := by
    intro r hr
    have ho := orth_sum (b ^ W) r hN (Finset.mem_range.mp hr)
    simp only [Nat.cast_pow] at ho
    rw [← Finset.mul_sum]
    simp only [Int.cast_natCast, Nat.cast_pow]
    rw [ho]
  rw [Finset.sum_congr rfl hin, Finset.sum_eq_single 0]
  · have h0 : sb b ((0 % b ^ W : ℕ) : ℤ) = 0 := by simp [sb]
    have he : e (γ * 0) = 1 := by simp [e]
    rw [if_pos rfl, h0]
    simp only [Nat.cast_zero]
    push_cast
    rw [he, one_mul, one_div, inv_mul_cancel₀ hNc]
  · intro r _ hr; simp [hr]
  · intro h; exact absurd (Finset.mem_range.mpr hN) h

theorem one_le_ghatL1 (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (m : ℕ) : 1 ≤ ghatL1 b γ m := by
  have h := sum_ghat b hb γ m
  have : ‖∑ t ∈ range (b ^ m), ghat b γ m (t : ℤ)‖ ≤ ∑ t ∈ range (b ^ m), ‖ghat b γ m (t : ℤ)‖ :=
    norm_sum_le _ _
  rw [h] at this
  simpa [ghatL1] using this


/-- the ratio whose limsup is `η₁` -/
noncomputable def ratio (b : ℕ) (γ : ℝ) (m : ℕ) : ℝ := Real.log (ghatL1 b γ m) / ((m : ℝ) * Real.log b)

theorem ratio_nonneg (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (m : ℕ) : 0 ≤ ratio b γ m := by
  unfold ratio
  have hl : 0 < Real.log b := Real.log_pos (by exact_mod_cast hb)
  exact div_nonneg (Real.log_nonneg (one_le_ghatL1 b hb γ m)) (by positivity)

theorem ratio_le_one (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (m : ℕ) : ratio b γ m ≤ 1 := by
  unfold ratio
  have hl : 0 < Real.log b := Real.log_pos (by exact_mod_cast hb)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    rw [div_le_one (by positivity)]
    have h1 : 0 < ghatL1 b γ m := lt_of_lt_of_le one_pos (one_le_ghatL1 b hb γ m)
    calc Real.log (ghatL1 b γ m) ≤ Real.log ((b : ℝ) ^ m) := Real.log_le_log h1 (ghatL1_le b hb γ m)
      _ = m * Real.log b := by rw [Real.log_pow]

theorem ratio_bddAbove (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) :
    Filter.IsBoundedUnder (· ≤ ·) atTop (ratio b γ) :=
  ⟨1, by simp only [Filter.eventually_map]; exact Filter.Eventually.of_forall (fun m => ratio_le_one b hb γ m)⟩

theorem ratio_bddBelow (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) :
    Filter.IsBoundedUnder (· ≥ ·) atTop (ratio b γ) :=
  ⟨0, by simp only [Filter.eventually_map]; exact Filter.Eventually.of_forall (fun m => ratio_nonneg b hb γ m)⟩

theorem eta1_nonneg (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) : 0 ≤ eta1 b γ := by
  unfold eta1
  have : 0 ≤ limsup (ratio b γ) atTop := by
    refine Filter.le_limsup_of_le (ratio_bddAbove b hb γ) (fun c hc => ?_)
    obtain ⟨n, hn⟩ := hc.exists
    exact (ratio_nonneg b hb γ n).trans hn
  exact this

theorem ghatL1_le_eta (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C0 : ℝ, 1 ≤ C0 ∧ ∀ m : ℕ, ghatL1 b γ m ≤ C0 * (b : ℝ) ^ ((m : ℝ) * (eta1 b γ + δ)) := by
  have hbR : (1 : ℝ) < b := by exact_mod_cast hb
  have hl : 0 < Real.log b := Real.log_pos hbR
  have hη := eta1_nonneg b hb γ
  have hlt : limsup (ratio b γ) atTop < eta1 b γ + δ := by
    have : limsup (ratio b γ) atTop = eta1 b γ := rfl
    linarith
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (Filter.eventually_lt_of_limsup_lt hlt (ratio_bddAbove b hb γ))
  refine ⟨(b : ℝ) ^ M, one_le_pow₀ hbR.le, fun m => ?_⟩
  have hpos : 1 ≤ (b : ℝ) ^ ((m : ℝ) * (eta1 b γ + δ)) :=
    Real.one_le_rpow hbR.le (by positivity)
  by_cases hmM : m < M
  · calc ghatL1 b γ m ≤ (b : ℝ) ^ m := ghatL1_le b hb γ m
      _ ≤ (b : ℝ) ^ M := pow_le_pow_right₀ hbR.le hmM.le
      _ = (b : ℝ) ^ M * 1 := (mul_one _).symm
      _ ≤ (b : ℝ) ^ M * (b : ℝ) ^ ((m : ℝ) * (eta1 b γ + δ)) :=
        mul_le_mul_of_nonneg_left hpos (by positivity)
  · have hmM' : M ≤ m := not_lt.mp hmM
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · have := ghatL1_le b hb γ 0
      simp only [pow_zero] at this
      calc ghatL1 b γ 0 ≤ 1 := this
        _ ≤ (b : ℝ) ^ M * (b : ℝ) ^ (((0:ℕ) : ℝ) * (eta1 b γ + δ)) := by
          have h := one_le_pow₀ (a := (b : ℝ)) (n := M) hbR.le
          simpa using h
    · have hr := hM m hmM'
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm1
      unfold ratio at hr
      rw [div_lt_iff₀ (by positivity)] at hr
      have h1 : 0 < ghatL1 b γ m := lt_of_lt_of_le one_pos (one_le_ghatL1 b hb γ m)
      have h2 : ghatL1 b γ m ≤ (b : ℝ) ^ ((m : ℝ) * (eta1 b γ + δ)) := by
        rw [Real.rpow_def_of_pos (by linarith), ← Real.log_le_log_iff h1 (by positivity)] 
        rw [Real.log_exp]
        nlinarith
      calc ghatL1 b γ m ≤ (b : ℝ) ^ ((m : ℝ) * (eta1 b γ + δ)) := h2
        _ = 1 * (b : ℝ) ^ ((m : ℝ) * (eta1 b γ + δ)) := (one_mul _).symm
        _ ≤ (b : ℝ) ^ M * (b : ℝ) ^ ((m : ℝ) * (eta1 b γ + δ)) :=
          mul_le_mul_of_nonneg_right (one_le_pow₀ hbR.le) (by positivity)


theorem W1of_facts (b : ℕ) (hb : 2 ≤ b) (q : ℕ) (hq : 0 < q) :
    (q : ℝ) ≤ (b : ℝ) ^ (W1of b q) ∧ (b : ℝ) ^ (W1of b q) ≤ b * q ∧
    (W1of b q : ℝ) * Real.log b ≤ Real.log q + Real.log b := by
  have hbR : (1 : ℝ) < b := by exact_mod_cast hb
  have hl : 0 < Real.log b := Real.log_pos hbR
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  set x := Real.logb b q with hx
  have hx0 : 0 ≤ x := Real.logb_nonneg hbR hq1
  have hxq : (b : ℝ) ^ x = q := Real.rpow_logb (by linarith) hbR.ne' hqR
  have h1 : x ≤ (W1of b q : ℝ) := Nat.le_ceil x
  have h2 : (W1of b q : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
  refine ⟨?_, ?_, ?_⟩
  · calc (q : ℝ) = (b : ℝ) ^ x := hxq.symm
      _ ≤ (b : ℝ) ^ (W1of b q : ℝ) := Real.rpow_le_rpow_of_exponent_le hbR.le h1
      _ = (b : ℝ) ^ (W1of b q) := Real.rpow_natCast _ _
  · calc (b : ℝ) ^ (W1of b q) = (b : ℝ) ^ (W1of b q : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (b : ℝ) ^ (x + 1) := Real.rpow_le_rpow_of_exponent_le hbR.le h2.le
      _ = q * b := by rw [Real.rpow_add (by linarith), hxq, Real.rpow_one]
      _ = b * q := mul_comm _ _
  · have : Real.log q = x * Real.log b := by
      rw [hx, Real.logb, div_mul_cancel₀ _ hl.ne']
    nlinarith

theorem sublatMajor_le (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ W q : ℕ, 1 ≤ W → q ∣ b ^ W →
      sublatMajor b γ q ≤ C * (q : ℝ) ^ (2 * eta1 b γ + ε) := by
  have hbR : (1 : ℝ) < b := by exact_mod_cast hb
  have hl : 0 < Real.log b := Real.log_pos hbR
  have hη := eta1_nonneg b hb γ
  set δ := ε / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨C0, hC0, hL⟩ := ghatL1_le_eta b hb γ hδ0
  set K := 4 + Real.log b + 1 / δ with hK
  have hK0 : 0 < K := by positivity
  refine ⟨4 * K ^ 2 * C0 ^ 2 * (b : ℝ) ^ (2 * (eta1 b γ + δ)), fun W q _ hqd => ?_⟩
  have hq : 0 < q := Nat.pos_of_dvd_of_pos hqd (by positivity)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  obtain ⟨f1, f2, f3⟩ := W1of_facts b hb q hq
  set W1 := W1of b q with hW1
  -- L1 bound
  have hLb : ghatL1 b γ W1 ^ 2 ≤ C0 ^ 2 * ((b : ℝ) ^ (2 * (eta1 b γ + δ)) * (q : ℝ) ^ (2 * (eta1 b γ + δ))) := by
    have h0 := hL W1
    have h1 : 0 ≤ ghatL1 b γ W1 := (zero_le_one.trans (one_le_ghatL1 b hb γ W1))
    have h2 : ((b : ℝ) ^ ((W1 : ℝ) * (eta1 b γ + δ))) ^ 2 ≤ (b * q : ℝ) ^ (2 * (eta1 b γ + δ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      calc (b : ℝ) ^ ((W1 : ℝ) * (eta1 b γ + δ) * ((2 : ℕ) : ℝ))
          = ((b : ℝ) ^ (W1 : ℝ)) ^ (2 * (eta1 b γ + δ)) := by
            rw [← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring
        _ = ((b : ℝ) ^ W1) ^ (2 * (eta1 b γ + δ)) := by rw [Real.rpow_natCast]
        _ ≤ (b * q : ℝ) ^ (2 * (eta1 b γ + δ)) :=
            Real.rpow_le_rpow (by positivity) f2 (by positivity)
    calc ghatL1 b γ W1 ^ 2 ≤ (C0 * (b : ℝ) ^ ((W1 : ℝ) * (eta1 b γ + δ))) ^ 2 :=
          pow_le_pow_left₀ h1 h0 2
      _ = C0 ^ 2 * ((b : ℝ) ^ ((W1 : ℝ) * (eta1 b γ + δ))) ^ 2 := by ring
      _ ≤ C0 ^ 2 * (b * q : ℝ) ^ (2 * (eta1 b γ + δ)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]
  -- log factor
  have hlogq : Real.log q ≤ (q : ℝ) ^ δ / δ := Real.log_le_rpow_div hq0.le hδ0
  have hqδ : 1 ≤ (q : ℝ) ^ δ := Real.one_le_rpow hqR hδ0.le
  have hA : 4 + (W1 : ℝ) * Real.log b ≤ K * (q : ℝ) ^ δ := by
    have : (4 + Real.log b) ≤ (4 + Real.log b) * (q : ℝ) ^ δ := by
      nlinarith [Real.log_pos hbR]
    have h3 : (q : ℝ) ^ δ / δ = (1 / δ) * (q : ℝ) ^ δ := by ring
    calc 4 + (W1 : ℝ) * Real.log b ≤ 4 + (Real.log q + Real.log b) := by linarith
      _ ≤ (4 + Real.log b) + (q : ℝ) ^ δ / δ := by linarith
      _ ≤ (4 + Real.log b) * (q : ℝ) ^ δ + (1 / δ) * (q : ℝ) ^ δ := by rw [← h3]; linarith
      _ = K * (q : ℝ) ^ δ := by rw [hK]; ring
  have hA0 : 0 ≤ 4 + (W1 : ℝ) * Real.log b := by positivity
  have hA2 : (4 + (W1 : ℝ) * Real.log b) ^ 2 ≤ K ^ 2 * (q : ℝ) ^ (2 * δ) := by
    calc (4 + (W1 : ℝ) * Real.log b) ^ 2 ≤ (K * (q : ℝ) ^ δ) ^ 2 := pow_le_pow_left₀ hA0 hA 2
      _ = K ^ 2 * (q : ℝ) ^ (2 * δ) := by
        have h : ((q : ℝ) ^ δ) ^ 2 = (q : ℝ) ^ (2 * δ) := by
          rw [← Real.rpow_natCast ((q : ℝ) ^ δ) 2, ← Real.rpow_mul hq0.le]; congr 1; push_cast; ring
        rw [mul_pow, h]
  have hexp : (q : ℝ) ^ (2 * δ) * (q : ℝ) ^ (2 * (eta1 b γ + δ)) = (q : ℝ) ^ (2 * eta1 b γ + ε) := by
    rw [← Real.rpow_add hq0]; congr 1; rw [hδ]; ring
  unfold sublatMajor
  rw [← hW1]
  calc 4 * (4 + (W1 : ℝ) * Real.log b) ^ 2 * ghatL1 b γ W1 ^ 2
      ≤ 4 * (K ^ 2 * (q : ℝ) ^ (2 * δ)) *
          (C0 ^ 2 * ((b : ℝ) ^ (2 * (eta1 b γ + δ)) * (q : ℝ) ^ (2 * (eta1 b γ + δ)))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hA2 (by norm_num)) hLb (by positivity) (by positivity)
    _ = 4 * K ^ 2 * C0 ^ 2 * (b : ℝ) ^ (2 * (eta1 b γ + δ)) *
          ((q : ℝ) ^ (2 * δ) * (q : ℝ) ^ (2 * (eta1 b γ + δ))) := by ring
    _ = _ := by rw [hexp]

end H4P.SpecD5
