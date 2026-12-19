import Mathlib
import DigitSums.H1A.LetterRedMinorD
/-!
# `MinorAPBound` proved
-/

namespace LetterRed

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler ComplexConjugate
  H1AVaughan H1ADivisor
open scoped BigOperators

noncomputable section

lemma triv_bound {N X Y q x : ℕ} (hXY : X + Y ≤ N) (θ : ℝ) :
    ‖∑ m ∈ apS X Y q x, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * eC (θ * m)‖ ≤
      Y * Real.log N := by
  refine le_trans (norm_sum_le _ _) ?_
  have h1 : ∀ m ∈ apS X Y q x,
      ‖((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * eC (θ * m)‖ ≤ Real.log N := by
    intro m hm
    have hm' : m < X + Y := (mem_Ico.1 (mem_filter.1 hm).1).2
    rw [norm_mul, eC_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    refine le_trans ArithmeticFunction.vonMangoldt_le_log ?_
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp only [Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg N
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast (show m ≤ N by omega))
  refine le_trans (sum_le_sum h1) ?_
  rw [sum_const, nsmul_eq_mul]
  have hc : (apS X Y q x).card ≤ Y := by
    unfold apS
    exact le_trans (card_filter_le _ _) (by simp)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.log_natCast_nonneg N)

lemma T3_bound {N Y q v R : ℕ} (hN : 1 ≤ N) (hR1 : 1 ≤ R) (hY : Y ≤ N) (hq : 1 ≤ q)
    (hv : 2 ≤ v) (hvN : v < N) (hR5 : N ≤ R ^ 5) :
    ∑ j ∈ range (Nat.log 2 N + 1),
        (if R < 2 * 2 ^ j ∧ R < N / 2 ^ j then
          Real.sqrt (((N / 2 ^ j : ℕ) : ℝ) * Real.log ((N / 2 ^ j : ℕ) : ℝ) ^ 2 *
            (((2 * 2 ^ j : ℕ) : ℝ) * Hs (2 * 2 ^ j) ^ 3) * bracketII N Y q (2 ^ j) v)
        else 0) ≤
      ((Nat.log 2 N : ℝ) + 1) * ((Real.log N + 3) ^ 3 * (14 * ((Y : ℝ) / (q * Real.sqrt v)) +
        27 * (N : ℝ) ^ (9 / 10 : ℝ) + 4 * Real.sqrt (N * v))) := by
  have hT0 : 0 ≤ (Real.log N + 3) ^ 3 * (14 * ((Y : ℝ) / (q * Real.sqrt v)) +
        27 * (N : ℝ) ^ (9 / 10 : ℝ) + 4 * Real.sqrt (N * v)) := by
    have := Real.log_natCast_nonneg N
    positivity
  have h := sum_le_card_nsmul (range (Nat.log 2 N + 1)) (fun j =>
        (if R < 2 * 2 ^ j ∧ R < N / 2 ^ j then
          Real.sqrt (((N / 2 ^ j : ℕ) : ℝ) * Real.log ((N / 2 ^ j : ℕ) : ℝ) ^ 2 *
            (((2 * 2 ^ j : ℕ) : ℝ) * Hs (2 * 2 ^ j) ^ 3) * bracketII N Y q (2 ^ j) v)
        else 0)) _ (fun j hj => by
      split_ifs with hc
      · have hj' : j ≤ Nat.log 2 N := by simp at hj; omega
        have hBN : 2 ^ j ≤ N :=
          le_trans (Nat.pow_le_pow_right (by norm_num) hj') (Nat.pow_log_le_self 2 (by omega))
        exact block_le hN hR1 hY hq hv hvN hc.1 hc.2 rfl hBN hR5
      · exact hT0)
  refine le_trans h (le_of_eq ?_)
  rw [card_range, nsmul_eq_mul]; push_cast; ring

lemma small_N_le {N : ℕ} (hN : N < 2 ^ 20) : (N : ℝ) ≤ 4 * (N : ℝ) ^ (9 / 10 : ℝ) := by
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have h1 : (N : ℝ) ^ (1 / 10 : ℝ) ≤ 4 := by
    calc (N : ℝ) ^ (1 / 10 : ℝ) ≤ ((4 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) :=
          Real.rpow_le_rpow hN0 (by norm_num; exact_mod_cast hN.le) (by norm_num)
      _ = 4 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  have hNp : (0 : ℝ) < N := by exact_mod_cast h
  have e : (N : ℝ) = (N : ℝ) ^ (9 / 10 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_add hNp]; norm_num
  rw [e]
  have : 0 ≤ (N : ℝ) ^ (9 / 10 : ℝ) := by positivity
  calc (N : ℝ) ^ (9 / 10 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) ≤ (N : ℝ) ^ (9 / 10 : ℝ) * 4 :=
        mul_le_mul_of_nonneg_left h1 this
    _ ≤ 4 * ((N : ℝ) ^ (9 / 10 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ)) ^ (9 / 10 : ℝ) := by
        rw [← e]; linarith

lemma RR_le_P {N R : ℕ} (hN : 1 ≤ N) (h : R * R * (R * R) ≤ N) :
    ((R * R : ℕ) : ℝ) ≤ (N : ℝ) ^ (9 / 10 : ℝ) := by
  have h1 : ((R * R : ℕ) : ℝ) ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    rw [sq]; exact_mod_cast h
  rw [Real.sqrt_eq_rpow] at h1
  refine le_trans h1 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num))

lemma zeta_real_apply (n : ℕ) :
    (ArithmeticFunction.zeta : ArithmeticFunction ℝ) n = if n = 0 then 0 else 1 := by
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
  split_ifs <;> simp

lemma zeta_mono : Monotone (fun n : ℕ => (ArithmeticFunction.zeta : ArithmeticFunction ℝ) n) := by
  intro m n hmn
  simp only [zeta_real_apply]
  split_ifs <;> first | (exfalso; omega) | norm_num

lemma log_mono : Monotone (fun n : ℕ => ArithmeticFunction.log n) := by
  intro m n hmn
  simp only [ArithmeticFunction.log_apply]
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp only [Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg n
  · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hmn)

/-- Final arithmetic for one Type I part. -/
lemma typeI_final (Λ W y1 v₁ Hv P lg R : ℝ) (hΛ : 1 ≤ Λ) (hy1 : 0 ≤ y1) (hv1 : 0 ≤ v₁)
    (hHv0 : 0 ≤ Hv) (hHv : Hv ≤ 3 * Λ) (hP1 : 1 ≤ P) (hR0 : 0 ≤ R) (hRP : R ≤ P)
    (hlg0 : 0 ≤ lg) (hlg : lg + 1 ≤ 2 * Λ)
    (hW1 : y1 ≤ W) (hW2 : v₁ ≤ W) (hW3 : P ≤ W) :
    (lg + 1) * (24 * y1 + 4 * v₁ * Hv + 6) + 112 * Hv * R ≤ 420 * Λ ^ 2 * W := by
  have hW0 : 0 ≤ W := le_trans (by linarith) hW3
  have hA : 24 * y1 + 4 * v₁ * Hv + 6 ≤ 42 * Λ * W := by
    have h1 : v₁ * Hv ≤ W * (3 * Λ) := mul_le_mul hW2 hHv hHv0 hW0
    have h2 : W ≤ Λ * W := by nlinarith
    nlinarith
  have hB : (lg + 1) * (24 * y1 + 4 * v₁ * Hv + 6) ≤ (2 * Λ) * (42 * Λ * W) :=
    mul_le_mul hlg hA (by positivity) (by linarith)
  have hC : Hv * R ≤ (3 * Λ) * W := mul_le_mul hHv (le_trans hRP hW3) hR0 (by linarith)
  have hD : Λ * W ≤ Λ ^ 2 * W := by
    have : Λ ≤ Λ ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this hW0
  nlinarith

set_option maxHeartbeats 2000000 in
/-- **`MinorAPBound` holds** (with `C = 4000`, `D = 5`). -/
theorem minorAPBound_proved : MinorAPBound := by
  refine ⟨4000, 5, ?_⟩
  intro N X Y q x θ a₁ a₂ v₁ v₂ hN hNX hXY hq hx hv₁ hc₁ ha₁ hv₂ hc₂ ha₂
  change ‖∑ m ∈ apS X Y q x, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * eC (θ * m)‖ ≤ _
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := by linarith
  set ℓ := Real.log N with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg hNr
  set Λ := ℓ + 1 with hΛ
  have hΛ1 : 1 ≤ Λ := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hv10 : (0 : ℝ) < v₁ := by exact_mod_cast (show 0 < v₁ by omega)
  have hv20 : (0 : ℝ) < v₂ := by exact_mod_cast (show 0 < v₂ by omega)
  set y1 : ℝ := (Y : ℝ) / (q * v₁) with hy1
  set y2 : ℝ := (Y : ℝ) / (q * Real.sqrt v₂) with hy2
  set c : ℝ := Real.sqrt (N * v₂) with hc
  set P : ℝ := (N : ℝ) ^ (9 / 10 : ℝ) with hP
  have hy10 : 0 ≤ y1 := by positivity
  have hy20 : 0 ≤ y2 := by positivity
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hP1 : 1 ≤ P := Real.one_le_rpow hNr (by norm_num)
  set W := y1 + y2 + (v₁ : ℝ) + c + P with hW
  have hW0 : 0 ≤ W := by positivity
  have hΛ5 : Λ ≤ Λ ^ 5 := le_self_pow₀ hΛ1 (by norm_num)
  have hX1 : 1 ≤ X := by omega
  have hYN : Y ≤ N := by omega
  by_cases htriv : N < 2 ^ 20 ∨ N ≤ v₁ ∨ N ≤ v₂
  · have hNW : (N : ℝ) ≤ 4 * W := by
      rcases htriv with h | h | h
      · have := small_N_le h; linarith
      · have : (N : ℝ) ≤ v₁ := by exact_mod_cast h
        linarith
      · have : (N : ℝ) ≤ c := by
          rw [hc, Real.le_sqrt hN0.le (by positivity), sq]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) hN0.le
        linarith
    refine le_trans (triv_bound hXY θ) ?_
    have hY : (Y : ℝ) ≤ N := by exact_mod_cast hYN
    calc (Y : ℝ) * ℓ ≤ N * Λ := mul_le_mul hY (by linarith) hℓ0 hN0.le
      _ ≤ (4 * W) * Λ ^ 5 := mul_le_mul hNW hΛ5 (by linarith) (by positivity)
      _ ≤ 4000 * (Real.log N + 1) ^ 5 * W := by
          rw [← hℓ, ← hΛ]; nlinarith [pow_nonneg (le_trans zero_le_one hΛ1) 5]
  push Not at htriv
  obtain ⟨hNbig, hv1N, hv2N⟩ := htriv
  -- the cut
  set s := Nat.sqrt N with hs
  set R := Nat.sqrt s with hR
  have hss : s * s ≤ N := Nat.sqrt_le N
  have hRR : R * R ≤ s := Nat.sqrt_le s
  have hNs : N < (s + 1) * (s + 1) := Nat.lt_succ_sqrt N
  have hsR : s < (R + 1) * (R + 1) := Nat.lt_succ_sqrt s
  have hs10 : 2 ^ 10 ≤ s := Nat.le_sqrt'.2 (by norm_num; omega)
  have hR32 : 32 ≤ R := Nat.le_sqrt'.2 (by norm_num; omega)
  have hR4 : R * R * (R * R) ≤ N := le_trans (Nat.mul_le_mul hRR hRR) hss
  have hR5 : N ≤ R ^ 5 := by
    have h1 : s + 1 ≤ (R + 1) * (R + 1) := hsR
    have h2 : (s + 1) * (s + 1) ≤ ((R + 1) * (R + 1)) * ((R + 1) * (R + 1)) :=
      Nat.mul_le_mul h1 h1
    have h3 : R + 1 ≤ 2 * R := by omega
    have h4 : ((R + 1) * (R + 1)) * ((R + 1) * (R + 1)) ≤ ((2 * R) * (2 * R)) * ((2 * R) * (2 * R)) :=
      Nat.mul_le_mul (Nat.mul_le_mul h3 h3) (Nat.mul_le_mul h3 h3)
    have h5 : ((2 * R) * (2 * R)) * ((2 * R) * (2 * R)) ≤ R ^ 5 := by
      have : ((2 * R) * (2 * R)) * ((2 * R) * (2 * R)) = 16 * (R * R * (R * R)) := by ring
      rw [this, show R ^ 5 = R * (R * R * (R * R)) by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hRX : R < X := by
    have : 4 * R < R * R * (R * R) := by
      have h1 : 4 * R < R * R := by nlinarith
      have h2 : R * R ≤ R * R * (R * R) := Nat.le_mul_of_pos_right _ (by positivity)
      omega
    omega
  have hRN : R ≤ N := by nlinarith
  have hRRN : R * R ≤ N := by nlinarith
  have hS : ∀ m ∈ apS X Y q x, 1 ≤ m ∧ m ≤ N := by
    intro m hm
    have := mem_Ico.1 (mem_filter.1 hm).1
    omega
  have hV := vaughan_triangle R R (fun m => eC (θ * m)) (apS X Y q x) N hS
  try simp only at hV
  -- small primes
  have h0 : ∑ m ∈ apS X Y q x, ((lamLe R m : ℝ) : ℂ) * eC (θ * m) = 0 := by
    refine sum_eq_zero fun m hm => ?_
    have hmX : X ≤ m := (mem_Ico.1 (mem_filter.1 hm).1).1
    have : lamLe R m = 0 := by
      unfold lamLe; simp only [ArithmeticFunction.coe_mk]; rw [if_neg (by omega)]
    rw [this]; simp
  rw [h0, norm_zero, zero_add] at hV
  -- Type I parts
  have hT1 := typeI_part (N := N) (X := X) (Y := Y) (q := q) (x := x) (M := R) hX1 hXY hq hx hRN θ
    (fun b => ArithmeticFunction.log b) log_mono (by simp) (fun a => muLe R a) 1
    (fun a ha => muLe_eq_zero ha) (fun a => abs_muLe_le_one R a)
  have hT2 := typeI_part (N := N) (X := X) (Y := Y) (q := q) (x := x) (M := R * R) hX1 hXY hq hx
    hRRN θ (fun b => (ArithmeticFunction.zeta : ArithmeticFunction ℝ) b) zeta_mono
    (by simp) (fun a => (muLe R * lamLe R) a) ℓ
    (fun a ha => muLe_lamLe_eq_zero ha) (fun a => by
      rcases le_or_gt a (R * R) with h | h
      · refine le_trans (abs_muLe_lamLe_le R R a) ?_
        rcases Nat.eq_zero_or_pos a with h' | h'
        · subst h'; simp only [Nat.cast_zero, Real.log_zero]; exact hℓ0
        · exact Real.log_le_log (by exact_mod_cast h') (by exact_mod_cast (le_trans h hRRN))
      · rw [muLe_lamLe_eq_zero h, abs_zero]; exact hℓ0)
  try simp only at hT1 hT2
  have hlogN : ArithmeticFunction.log N = ℓ := by rw [ArithmeticFunction.log_apply]
  have hzN : (ArithmeticFunction.zeta : ArithmeticFunction ℝ) N = 1 := by
    rw [zeta_real_apply, if_neg (by omega)]
  rw [hlogN] at hT1
  rw [hzN] at hT2
  -- typeI sums
  have hYq : (0 : ℝ) ≤ (Y : ℝ) / q := by positivity
  have hI1 := typeI_sum ((q : ℝ) * θ) a₁ v₁ hv₁ hc₁ ha₁ ((Y : ℝ) / q) hYq R
    (fun a => kern (((Y : ℝ) / q) / a + 3) (distInt ((a : ℝ) * ((q : ℝ) * θ))))
    (fun a _ => ⟨kern_nonneg (by positivity) (D40dSampler.distInt_nonneg _), le_rfl⟩)
  have hI2 := typeI_sum ((q : ℝ) * θ) a₁ v₁ hv₁ hc₁ ha₁ ((Y : ℝ) / q) hYq (R * R)
    (fun a => kern (((Y : ℝ) / q) / a + 3) (distInt ((a : ℝ) * ((q : ℝ) * θ))))
    (fun a _ => ⟨kern_nonneg (by positivity) (D40dSampler.distInt_nonneg _), le_rfl⟩)
  try simp only at hI1 hI2
  have e24 : 24 * ((Y : ℝ) / q) / v₁ = 24 * y1 := by rw [hy1]; field_simp
  rw [e24] at hI1 hI2
  -- Type II
  have hT3 := typeII_total (R := R) hN1 hX1 hNX hXY hq hx θ a₂ v₂ hv₂ hc₂ ha₂
  have hT3' := T3_bound (Y := Y) (q := q) hN1 (by omega) hYN hq hv₂ hv2N hR5
  -- numerical facts
  have hHv : Hv v₁ ≤ 3 * Λ := by
    have := Hv_le v₁
    have h2 := log3_le N hN1 ((v₁ : ℝ) + 2) (by positivity)
      (by have : (v₁ : ℝ) ≤ N := by exact_mod_cast hv1N.le
          linarith)
    linarith
  have hHv0 : 0 ≤ Hv v₁ := le_trans zero_le_one (one_le_Hv v₁)
  have hRRP : ((R * R : ℕ) : ℝ) ≤ P := RR_le_P hN1 hR4
  have hRP : (R : ℝ) ≤ P := by
    refine le_trans ?_ hRRP
    push_cast
    have : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
    nlinarith
  have hlgN : (Nat.log 2 N : ℝ) ≤ 2 * ℓ := natlog_le hN1
  have hlgR : (Nat.log 2 R : ℝ) + 1 ≤ 2 * Λ := by
    have : Nat.log 2 R ≤ Nat.log 2 N := Nat.log_mono_right hRN
    have : (Nat.log 2 R : ℝ) ≤ Nat.log 2 N := by exact_mod_cast this
    linarith
  have hlgRR : (Nat.log 2 (R * R) : ℝ) + 1 ≤ 2 * Λ := by
    have : Nat.log 2 (R * R) ≤ Nat.log 2 N := Nat.log_mono_right hRRN
    have : (Nat.log 2 (R * R) : ℝ) ≤ Nat.log 2 N := by exact_mod_cast this
    linarith
  have hW1 : y1 ≤ W := by rw [hW]; linarith
  have hW2 : (v₁ : ℝ) ≤ W := by rw [hW]; linarith
  have hW3 : P ≤ W := by rw [hW]; linarith
  have hF1 := typeI_final Λ W y1 v₁ (Hv v₁) P (Nat.log 2 R) R hΛ1 hy10 hv10.le hHv0 hHv hP1
    (by positivity) hRP (by positivity) hlgR hW1 hW2 hW3
  have hF2 := typeI_final Λ W y1 v₁ (Hv v₁) P (Nat.log 2 (R * R)) ((R * R : ℕ) : ℝ) hΛ1 hy10
    hv10.le hHv0 hHv hP1 (by positivity) hRRP (by positivity) hlgRR hW1 hW2 hW3
  have hS1 := le_trans hI1 hF1
  have hS2 := le_trans hI2 hF2
  -- the Type II total
  have hT3f : ((Nat.log 2 N : ℝ) + 1) * ((Real.log N + 3) ^ 3 * (14 * y2 + 27 * P + 4 * c)) ≤
      1458 * Λ ^ 4 * W := by
    have h1 : (Nat.log 2 N : ℝ) + 1 ≤ 2 * Λ := by linarith
    have h2 : Real.log N + 3 ≤ 3 * Λ := by rw [← hℓ]; linarith
    have h3 : (Real.log N + 3) ^ 3 ≤ (3 * Λ) ^ 3 :=
      pow_le_pow_left₀ (by rw [← hℓ]; linarith) h2 3
    have h4 : 14 * y2 + 27 * P + 4 * c ≤ 27 * W := by rw [hW]; linarith
    have h5 : (Real.log N + 3) ^ 3 * (14 * y2 + 27 * P + 4 * c) ≤ (3 * Λ) ^ 3 * (27 * W) :=
      mul_le_mul h3 h4 (by positivity) (by positivity)
    calc ((Nat.log 2 N : ℝ) + 1) * ((Real.log N + 3) ^ 3 * (14 * y2 + 27 * P + 4 * c))
        ≤ (2 * Λ) * ((3 * Λ) ^ 3 * (27 * W)) :=
          mul_le_mul h1 h5 (by rw [← hℓ]; positivity) (by positivity)
      _ = 1458 * Λ ^ 4 * W := by ring
  -- assemble
  have hsum1 : ∑ a ∈ Icc 1 R, kern (((Y : ℝ) / q) / a + 3) (distInt ((a : ℝ) * ((q : ℝ) * θ))) ≤
      420 * Λ ^ 2 * W := hS1
  have hsum2 : ∑ a ∈ Icc 1 (R * R),
      kern (((Y : ℝ) / q) / a + 3) (distInt ((a : ℝ) * ((q : ℝ) * θ))) ≤ 420 * Λ ^ 2 * W := by
    push_cast at hS2 ⊢; exact hS2
  have hA1 : 1 * (2 * ℓ) * ∑ a ∈ Icc 1 R,
      kern (((Y : ℝ) / q) / a + 3) (distInt ((a : ℝ) * ((q : ℝ) * θ))) ≤
      840 * Λ ^ 3 * W := by
    calc 1 * (2 * ℓ) * _ ≤ (2 * Λ) * (420 * Λ ^ 2 * W) :=
          mul_le_mul (by linarith) hsum1 (sum_nonneg fun a _ =>
            kern_nonneg (by positivity) (D40dSampler.distInt_nonneg _)) (by positivity)
      _ = 840 * Λ ^ 3 * W := by ring
  have hA2 : ℓ * (2 * 1) * ∑ a ∈ Icc 1 (R * R),
      kern (((Y : ℝ) / q) / a + 3) (distInt ((a : ℝ) * ((q : ℝ) * θ))) ≤
      840 * Λ ^ 3 * W := by
    calc ℓ * (2 * 1) * _ ≤ (2 * Λ) * (420 * Λ ^ 2 * W) :=
          mul_le_mul (by linarith) hsum2 (sum_nonneg fun a _ =>
            kern_nonneg (by positivity) (D40dSampler.distInt_nonneg _)) (by positivity)
      _ = 840 * Λ ^ 3 * W := by ring
  have hy2' : (Y : ℝ) / (q * Real.sqrt v₂) = y2 := rfl
  rw [hy2'] at hT3'
  have hfin : ‖∑ m ∈ apS X Y q x, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * eC (θ * m)‖ ≤
      840 * Λ ^ 3 * W + 840 * Λ ^ 3 * W + 1458 * Λ ^ 4 * W := by
    refine le_trans hV ?_
    gcongr
    · exact le_trans hT1 hA1
    · exact le_trans hT2 hA2
    · exact le_trans hT3 (le_trans hT3' hT3f)
  refine le_trans hfin ?_
  have h3 : Λ ^ 3 ≤ Λ ^ 5 := pow_le_pow_right₀ hΛ1 (by norm_num)
  have h4 : Λ ^ 4 ≤ Λ ^ 5 := pow_le_pow_right₀ hΛ1 (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right h3 hW0, mul_le_mul_of_nonneg_right h4 hW0]

end

end LetterRed
