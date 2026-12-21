import DigitSums.H1.SH.MellinGAssembly

/-!
# R3(a) (Q13248): conductor restriction `r > R1` in the large sieve

`ls_block_r1`: as `CoreLam.ls_block`, but the conductor sum runs only over `r > R1` (`R1 ≥ 1`).
The dyadic weight `(1/2)^{log₂ r}` is then summed only over `κ ≥ log₂ R1`, which gains the factor
`4/R1` on the diagonal (main) term `√M √K`; the other two terms are unchanged.
`ls_block_w_r1`: the same with the decaying weight `φ` (dyadic layers in `t`).
-/
open Finset MeasureTheory Complex
noncomputable section
namespace DigitSums.H1.SH
namespace CoreLam

/-- tail of the half-geometric series -/
lemma geom_half_Ico_le (m n : ℕ) : ∑ κ ∈ Finset.Ico m n, (1 / 2 : ℝ) ^ κ ≤ 2 * (1 / 2 : ℝ) ^ m := by
  have := geom_sum_Ico_le_of_lt_one (m := m) (n := n) (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  norm_num at this ⊢
  linarith

lemma half_pow_log_le (R1 : ℕ) (hR1 : 1 ≤ R1) :
    (1 / 2 : ℝ) ^ (Nat.log 2 R1) ≤ 2 / R1 := by
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) R1
  have h' : (R1 : ℝ) ≤ 2 ^ (Nat.log 2 R1 + 1) := by exact_mod_cast h.le
  have hR : (0 : ℝ) < R1 := by exact_mod_cast hR1
  rw [one_div_pow, pow_succ] at *
  rw [div_le_div_iff₀ (by positivity) hR]
  nlinarith

open Classical in
/-- **The large sieve over primitive conductors `r > R1`.** -/
theorem ls_block_r1 (CLS : ℝ) (hCLS : 0 < CLS) (hLS : LSHyp CLS) (s R0 R1 M K : ℕ) (T1 : ℝ)
    (hs : 1 ≤ s) (hR0 : 1 ≤ R0) (hR1 : 1 ≤ R1) (hM : 1 ≤ M) (hK : 1 ≤ K) (hT1 : 1 ≤ T1)
    (a b : ℕ → ℂ) (α β : ℝ) (hα0 : 0 < α) (hβ0 : 0 < β)
    (hα : ∑ n ∈ Finset.Ioc M (2 * M), ‖a n‖ ^ 2 ≤ α)
    (hβ : ∑ n ∈ Finset.Ioc K (2 * K), ‖b n‖ ^ 2 ≤ β) :
    ∑ r ∈ ((Finset.Icc 1 R0).filter (fun r => Nat.Coprime r s)).filter (fun r => R1 < r),
        (1 / (Nat.totient r : ℝ)) * Ysum s M K T1 a b r
      ≤ CLS * Real.sqrt (α * β) * ((4 / R1) * (Real.sqrt M * Real.sqrt K)
          + 2 * (Nat.log 2 R0 + 1) * Real.sqrt (s * T1) * (Real.sqrt M + Real.sqrt K)
          + 8 * R0 * (s * T1)) := by
  set Rs := ((Finset.Icc 1 R0).filter (fun r => Nat.Coprime r s)).filter (fun r => R1 < r) with hRs
  set K' := Nat.log 2 R0 + 1 with hK'
  set κ0 := Nat.log 2 R1 with hκ0
  have hY0 := Ysum_nonneg s M K (by linarith : (0 : ℝ) ≤ T1) a b
  have hmem : ∀ r ∈ Rs, 1 ≤ r ∧ r ≤ R0 ∧ Nat.Coprime r s ∧ R1 < r := by
    intro r hr
    simp only [hRs, Finset.mem_filter, Finset.mem_Icc] at hr
    exact ⟨hr.1.1.1, hr.1.1.2, hr.1.2, hr.2⟩
  have h1 : ∀ r ∈ Rs, (1 / (Nat.totient r : ℝ)) * Ysum s M K T1 a b r
      ≤ (1 / 2 : ℝ) ^ (Nat.log 2 r) * (((r : ℝ) / (Nat.totient r : ℝ)) * Ysum s M K T1 a b r) := by
    intro r hr
    have hr1 : 1 ≤ r := (hmem r hr).1
    have hφ : (0 : ℝ) < Nat.totient r := by exact_mod_cast Nat.totient_pos.2 hr1
    have hpow : ((2 ^ Nat.log 2 r : ℕ) : ℝ) ≤ r := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    push_cast at hpow
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
    have e : (1 / (Nat.totient r : ℝ)) = ((r : ℝ) / (Nat.totient r : ℝ)) * (1 / r) := by
      field_simp
    rw [e, mul_assoc]
    rw [show (1 / 2 : ℝ) ^ Nat.log 2 r * ((r : ℝ) / (Nat.totient r : ℝ) * Ysum s M K T1 a b r)
        = (r : ℝ) / (Nat.totient r : ℝ) * ((1 / 2 : ℝ) ^ Nat.log 2 r * Ysum s M K T1 a b r) by ring]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (hY0 r)) (by positivity)
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) hpow
  have hmaps : ∀ r ∈ Rs, Nat.log 2 r ∈ Finset.Ico κ0 K' := by
    intro r hr
    obtain ⟨-, hrR, -, hrR1⟩ := hmem r hr
    refine Finset.mem_Ico.2 ⟨Nat.log_mono_right hrR1.le, Nat.lt_succ_of_le (Nat.log_mono_right hrR)⟩
  have h2 : ∑ r ∈ Rs, (1 / 2 : ℝ) ^ (Nat.log 2 r) *
        (((r : ℝ) / (Nat.totient r : ℝ)) * Ysum s M K T1 a b r)
      = ∑ κ ∈ Finset.Ico κ0 K', (1 / 2 : ℝ) ^ κ * ∑ r ∈ Rs.filter (fun r => Nat.log 2 r = κ),
          ((r : ℝ) / (Nat.totient r : ℝ)) * Ysum s M K T1 a b r := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [(Finset.mem_filter.1 hr).2]
  have h3 : ∀ κ, ∑ r ∈ Rs.filter (fun r => Nat.log 2 r = κ),
        ((r : ℝ) / (Nat.totient r : ℝ)) * Ysum s M K T1 a b r
      ≤ ∑ r ∈ (Finset.Icc 1 (2 ^ (κ + 1))).filter (fun r => Nat.Coprime r s),
        ((r : ℝ) / (Nat.totient r : ℝ)) * Ysum s M K T1 a b r := by
    intro κ
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun r _ _ => by
      have := hY0 r; positivity
    intro r hr
    obtain ⟨hrRs, hlog⟩ := Finset.mem_filter.1 hr
    obtain ⟨hr1, -, hcop, -⟩ := hmem r hrRs
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hr1, ?_⟩, hcop⟩
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) r
    rw [hlog] at this
    exact this.le
  set X1 : ℝ := Real.sqrt M * Real.sqrt K with hX1
  set Y1 : ℝ := 2 * Real.sqrt (s * T1) * (Real.sqrt M + Real.sqrt K) with hY1
  set Z1 : ℝ := (s : ℝ) * T1 with hZ1
  have hX10 : 0 ≤ X1 := by positivity
  have hY10 : 0 ≤ Y1 := by positivity
  have hZ10 : 0 ≤ Z1 := by positivity
  have hsum : ∑ r ∈ Rs, (1 / (Nat.totient r : ℝ)) * Ysum s M K T1 a b r
      ≤ ∑ κ ∈ Finset.Ico κ0 K', CLS * Real.sqrt (α * β) * ((1 / 2 : ℝ) ^ κ * X1 + Y1
          + 4 * 2 ^ κ * Z1) := by
    refine (Finset.sum_le_sum h1).trans ?_
    rw [h2]
    refine Finset.sum_le_sum fun κ _ => ?_
    refine (mul_le_mul_of_nonneg_left (h3 κ) (by positivity)).trans ?_
    have := ls_kappa CLS hCLS hLS s M K T1 hs hM hK hT1 a b α β hα0 hβ0 hα hβ κ
    simpa [hX1, hY1, hZ1, mul_assoc] using this
  refine hsum.trans ?_
  have hc : 0 ≤ CLS * Real.sqrt (α * β) := by positivity
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul]
  have g1 := geom_half_Ico_le κ0 K'
  have g1' := half_pow_log_le R1 hR1
  have g2 : ∑ κ ∈ Finset.Ico κ0 K', (2 : ℝ) ^ κ ≤ 2 * R0 := by
    calc ∑ κ ∈ Finset.Ico κ0 K', (2 : ℝ) ^ κ ≤ ∑ κ ∈ Finset.range K', (2 : ℝ) ^ κ :=
          Finset.sum_le_sum_of_subset_of_nonneg (by
            intro x hx
            exact Finset.mem_range.2 (Finset.mem_Ico.1 hx).2) fun _ _ _ => by positivity
      _ ≤ 2 * R0 := by
        rw [geom_sum_eq (by norm_num), hK']
        have : ((2 ^ Nat.log 2 R0 : ℕ) : ℝ) ≤ R0 := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        push_cast at this
        rw [pow_succ]
        linarith
  have hcard : ((Finset.Ico κ0 K').card : ℝ) ≤ K' := by
    rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le _ _
  have hK'c : (K' : ℝ) = Nat.log 2 R0 + 1 := by rw [hK']; push_cast; ring
  have f1 : (∑ κ ∈ Finset.Ico κ0 K', (1 / 2 : ℝ) ^ κ) * X1 ≤ (4 / R1) * X1 :=
    mul_le_mul_of_nonneg_right (g1.trans (by
      have h0 : (1 / 2 : ℝ) ^ κ0 ≤ 2 / R1 := g1'
      calc 2 * (1 / 2 : ℝ) ^ κ0 ≤ 2 * (2 / R1) := by linarith
        _ = 4 / R1 := by ring)) hX10
  have f2 : ((Finset.Ico κ0 K').card : ℝ) * Y1 ≤ K' * Y1 := mul_le_mul_of_nonneg_right hcard hY10
  have f3 : 4 * (∑ κ ∈ Finset.Ico κ0 K', (2 : ℝ) ^ κ) * Z1 ≤ 4 * (2 * R0) * Z1 := by gcongr
  have e3 : ∑ κ ∈ Finset.Ico κ0 K', 4 * (2 : ℝ) ^ κ * Z1
      = 4 * (∑ κ ∈ Finset.Ico κ0 K', (2 : ℝ) ^ κ) * Z1 := by
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [e3, hK'c] at *
  rw [hY1] at f2
  nlinarith [f1, f2, f3]

end CoreLam
end DigitSums.H1.SH

namespace DigitSums.H1.SH.MellinG

theorem arith_dyadic3 (A B sM sK Kp R0 s : ℝ) (hA : 0 ≤ A) (hB : 1 ≤ B) (hM : 0 ≤ sM) (hK : 0 ≤ sK)
    (hKp : 0 ≤ Kp) (hR0 : 0 ≤ R0) (hs : 0 ≤ s) (I0 : ℕ) :
    ∑ i ∈ range (I0 + 1), (min 2 (2 * B / 2 ^ i)) *
        (A * (sM * sK) + 2 * Kp * Real.sqrt (s * 2 ^ i) * (sM + sK) + 8 * R0 * (s * 2 ^ i))
      ≤ (I0 + 1) * (2 * A * (sM * sK) + 4 * Kp * Real.sqrt (s * B) * (sM + sK)
          + 16 * R0 * s * B) := by
  have hterm : ∀ i ∈ range (I0 + 1), (min 2 (2 * B / 2 ^ i)) *
        (A * (sM * sK) + 2 * Kp * Real.sqrt (s * 2 ^ i) * (sM + sK) + 8 * R0 * (s * 2 ^ i))
      ≤ 2 * A * (sM * sK) + 4 * Kp * Real.sqrt (s * B) * (sM + sK) + 16 * R0 * s * B := by
    intro i _
    obtain ⟨c1, c2, c3⟩ := coef_bounds B hB i
    set c := min 2 (2 * B / 2 ^ i)
    have hc0 : 0 ≤ c := le_min (by norm_num) (by positivity)
    have hsq : Real.sqrt (s * 2 ^ i) = Real.sqrt s * Real.sqrt ((2 : ℝ) ^ i) := Real.sqrt_mul hs _
    have hsB : Real.sqrt (s * B) = Real.sqrt s * Real.sqrt B := Real.sqrt_mul hs _
    have t1 : c * (A * (sM * sK)) ≤ 2 * A * (sM * sK) := by
      have := mul_le_mul_of_nonneg_right c1 (by positivity : 0 ≤ A * (sM * sK)); linarith
    have t2 : c * (2 * Kp * Real.sqrt (s * 2 ^ i) * (sM + sK)) ≤
        4 * Kp * Real.sqrt (s * B) * (sM + sK) := by
      rw [hsq, hsB]
      have := mul_le_mul_of_nonneg_left c3 (by positivity : 0 ≤ 2 * Kp * Real.sqrt s * (sM + sK))
      nlinarith [this]
    have t3 : c * (8 * R0 * (s * 2 ^ i)) ≤ 16 * R0 * s * B := by
      have := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ 8 * R0 * s)
      nlinarith [this]
    nlinarith [t1, t2, t3]
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

end DigitSums.H1.SH.MellinG

namespace DigitSums.H1.SH
namespace CoreLam

open Classical in
/-- **Weighted dyadic large sieve over conductors `r > R1`.** -/
theorem ls_block_w_r1 (CLS : ℝ) (hCLS : 0 < CLS) (hLS : LSHyp CLS) (s R0 R1 M K : ℕ) (I0 : ℕ)
    (hs : 1 ≤ s) (hR0 : 1 ≤ R0) (hR1 : 1 ≤ R1) (hM : 1 ≤ M) (hK : 1 ≤ K)
    (a b : ℕ → ℂ) (α β : ℝ) (hα0 : 0 < α) (hβ0 : 0 < β)
    (hα : ∑ n ∈ Finset.Ioc M (2 * M), ‖a n‖ ^ 2 ≤ α)
    (hβ : ∑ n ∈ Finset.Ioc K (2 * K), ‖b n‖ ^ 2 ≤ β)
    (φ : ℝ → ℝ) (hφc : Continuous φ) (B : ℝ) (hB : 1 ≤ B)
    (hφ0 : ∀ t, 0 ≤ φ t) (hφ1 : ∀ t, φ t ≤ 2) (hφB : ∀ t, φ t ≤ B / (1 + |t|)) :
    ∑ r ∈ ((Finset.Icc 1 R0).filter (fun r => Nat.Coprime r s)).filter (fun r => R1 < r),
        (1 / (Nat.totient r : ℝ)) * YsumW s M K ((2 : ℝ) ^ I0) φ a b r
      ≤ CLS * Real.sqrt (α * β) * ((I0 + 1) * (8 / R1 * (Real.sqrt M * Real.sqrt K)
          + 4 * ((Nat.log 2 R0 : ℝ) + 1) * Real.sqrt (s * B) * (Real.sqrt M + Real.sqrt K)
          + 16 * R0 * s * B)) := by
  set Rs := ((Finset.Icc 1 R0).filter (fun r => Nat.Coprime r s)).filter (fun r => R1 < r) with hRs
  have hw : ∀ r : ℕ, 0 ≤ (1 / (Nat.totient r : ℝ)) := fun r => by positivity
  have h1 : ∀ r ∈ Rs, (1 / (Nat.totient r : ℝ)) * YsumW s M K ((2 : ℝ) ^ I0) φ a b r ≤
      ∑ i ∈ range (I0 + 1), (min 2 (2 * B / 2 ^ i)) *
        ((1 / (Nat.totient r : ℝ)) * Ysum s M K ((2 : ℝ) ^ i) a b r) := by
    intro r _
    calc _ ≤ (1 / (Nat.totient r : ℝ)) * ∑ i ∈ range (I0 + 1), (min 2 (2 * B / 2 ^ i)) *
          Ysum s M K ((2 : ℝ) ^ i) a b r :=
          mul_le_mul_of_nonneg_left (YsumW_le s M K φ hφc B hB hφ0 hφ1 hφB a b I0 r) (hw r)
      _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  calc _ ≤ ∑ r ∈ Rs, ∑ i ∈ range (I0 + 1), (min 2 (2 * B / 2 ^ i)) *
        ((1 / (Nat.totient r : ℝ)) * Ysum s M K ((2 : ℝ) ^ i) a b r) :=
        Finset.sum_le_sum h1
    _ = ∑ i ∈ range (I0 + 1), (min 2 (2 * B / 2 ^ i)) *
        ∑ r ∈ Rs, (1 / (Nat.totient r : ℝ)) * Ysum s M K ((2 : ℝ) ^ i) a b r := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ range (I0 + 1), (min 2 (2 * B / 2 ^ i)) * (CLS * Real.sqrt (α * β) *
          ((4 / R1) * (Real.sqrt M * Real.sqrt K)
          + 2 * ((Nat.log 2 R0 : ℝ) + 1) * Real.sqrt (s * (2 : ℝ) ^ i) *
              (Real.sqrt M + Real.sqrt K) + 8 * R0 * (s * (2 : ℝ) ^ i))) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact ls_block_r1 CLS hCLS hLS s R0 R1 M K ((2 : ℝ) ^ i) hs hR0 hR1 hM hK
          (one_le_pow₀ (by norm_num)) a b α β hα0 hβ0 hα hβ
    _ = CLS * Real.sqrt (α * β) * ∑ i ∈ range (I0 + 1), (min 2 (2 * B / 2 ^ i)) *
          ((4 / R1) * (Real.sqrt M * Real.sqrt K)
          + 2 * ((Nat.log 2 R0 : ℝ) + 1) * Real.sqrt (s * (2 : ℝ) ^ i) *
              (Real.sqrt M + Real.sqrt K) + 8 * R0 * (s * (2 : ℝ) ^ i)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := MellinG.arith_dyadic3 (4 / R1) B (Real.sqrt M) (Real.sqrt K) ((Nat.log 2 R0 : ℝ) + 1) R0 s (by positivity) hB (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _) (by positivity) (by positivity) (by positivity) I0
        refine this.trans (le_of_eq ?_)
        ring

end CoreLam
end DigitSums.H1.SH
