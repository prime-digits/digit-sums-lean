import Mathlib
import DigitSums.D5JtopUtop5
import DigitSums.D5TheoremJtop

/-!
# D5, Corollary `cor:jtop-top43`: long runs in the highest 43% of the digits

Paper: `papers/D5-prime-plus-integer/prime_plus_integer_every_n.tex`, Section `sec:top`
("The highest 43 percent of the digits"), Corollary `cor:jtop-top43`.

Applies `D5JtopUtop.thm_jtop_Utop` (Theorem U*_top, proved unconditionally) to the Lemma A
function `fA L n α` when `n` has no run longer than `R` below `T₀ = ⌊0.57 L⌋`:
* `fA_hypT2star`: (T2*) with `γ_R(λ) = (λ/(R+5) - 3)/111`, since every (T2*) pair satisfies
  `κ + λ ≤ 17y/30 + 3 ≤ T₀` for `L ≥ 1200`, using `LemmaApp.Ap_low_gen`.
* `fA_hypT1star`: (T1*) with constant `γ_I = ((⌊0.04L - 3⌋)/(R+5) - 3)/111`, since every (T1*)
  pair has `λ₁ = T₀ - κ ≥ ⌊0.04L - 3⌋` positions below `T₀`.
* `norm_Sn_half_top43`: `HalfBound n` (`‖Sn n α‖ ≤ K_B n / L²` for `0.46 ≤ |α| ≤ 1/2`) when
  `L ≥ 10^7`, `R ≥ 1`, `NoRun n (57 * L / 100) R`, and `(R + 5) * (770000 * log L) ≤ L`.
* `corJtopTop43Full_of_PropFAt`, `corJtopTop43Full_of_Vinogradov`, `corJtopTop43_of_Vinogradov`:
  Corollary `cor:jtop-top43` from `PublishedInputs.VinogradovDavenport` alone, via
  `D5TheoremJtop.mainGen` and `D5SmallFreq.propF_of_Vinogradov`.

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

set_option autoImplicit false

namespace DigitSums.D5JtopTop43

open Finset Real ArithmeticFunction DigitSums DigitSums.D5JtopUtop
open DigitSums.D5TheoremG DigitSums.D5TheoremJ DigitSums.D5TheoremJtop

/-- The run-decay function `γ_R(l) = l / (111 (R + 5)) - 3 / 111`. -/
noncomputable def gammaR (R : ℕ) (l : ℝ) : ℝ :=
  1 / (111 * ((R + 5 : ℕ) : ℝ)) * l - 3 / 111

theorem gammaR_mono (R : ℕ) : Monotone (gammaR R) := by
  intro a b hab
  unfold gammaR
  have hpos : (0 : ℝ) < 111 * ((R + 5 : ℕ) : ℝ) := by positivity
  have h1 : 0 ≤ 1 / (111 * ((R + 5 : ℕ) : ℝ)) := by positivity
  nlinarith

/-- Factorization of `∑_{u < 2^λ} fA Q n α (u 2^κ) e(-u t)` and window decay using only
`NoRun n T R` on the first `lam1` positions inside `[κ, κ + lam)`. -/
theorem sum_fA_decay_below {Q n R T κ lam lam1 : ℕ} (hR : 1 ≤ R) (hrun : NoRun n T R)
    (hn : n < 2 ^ Q) (hT : T ≤ Q) (hl1 : lam1 ≤ lam) (hl1T : κ + lam1 ≤ T)
    {α : ℝ} (hα : dnorm (α - 1 / 2) ≤ 0.04) (t : ℝ) :
    ‖∑ u ∈ range (2 ^ lam), fA Q n α (u * 2 ^ κ) * ee (-(u * t))‖ ≤
      (2 : ℝ) ^ lam * (159 / 160) ^ (lam1 / (R + 5) - 2) := by
  set Q' := Q - κ with hQ'
  set N' := n / 2 ^ κ with hN'def
  have hc0 : (0 : ℝ) ≤ 159 / 160 := by norm_num
  have hc1 : (159 / 160 : ℝ) ≤ 1 := by norm_num
  have hred : ∑ u ∈ range (2 ^ lam), fA Q n α (u * 2 ^ κ) * ee (-(u * t)) =
      ee (-(α * s (n % 2 ^ κ))) * ∑ u ∈ range (2 ^ lam), fA Q' N' α u * ee (-(u * t)) := by
    rw [mul_sum]; apply sum_congr rfl; intro u _; rw [fA_dilate hn]; ring
  rw [hred, norm_mul, norm_ee, one_mul]
  have hexp : lam1 / (R + 5) - 2 ≤ (lam1 / 2 - 1) / ((R - 1) / 2 + 3) := by
    have h1 := exp_count (lam := lam1) hR
    omega
  rcases le_or_gt lam Q' with hlam | hlam
  · refine (Ap_low_gen hR hrun hn hlam hl1 hl1T hα t).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hc0 hc1 hexp) (by positivity))
  · have hfactor : ∑ u ∈ range (2 ^ lam), fA Q' N' α u * ee (-(u * t)) =
        (∑ u ∈ range (2 ^ Q'), fA Q' N' α u * ee (-(u * t))) *
          ∏ j ∈ range (lam - Q'), (1 + ee (α + 2 ^ j * (-(2 ^ Q' * t)))) := by
      rw [← sum_ee_digit, show 2 ^ lam = 2 ^ Q' * 2 ^ (lam - Q') by rw [← pow_add]; congr 1; omega,
        sum_range_mul_split, sum_mul]
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl; intro i hi
      apply sum_congr rfl; intro v _
      have hi' : i < 2 ^ Q' := mem_range.1 hi
      have hf : fA Q' N' α (i + 2 ^ Q' * v) = fA Q' N' α i * ee (α * s v) := by
        unfold fA DQ
        rw [s_add_two_pow_mul hi', RQ_congr (y := i) (by rw [Nat.add_mul_mod_self_left]),
          ← ee_add]
        exact congrArg ee (by push_cast; ring)
      have he : ee (-(((i + 2 ^ Q' * v : ℕ) : ℝ) * t)) * ee (α * s v) =
          ee (-((i : ℝ) * t)) * ee (α * s v + (-(2 ^ Q' * t)) * v) := by
        rw [← ee_add, ← ee_add]; exact congrArg ee (by push_cast; ring)
      rw [hf]
      linear_combination fA Q' N' α i * he
    rw [hfactor, norm_mul, norm_prod]
    have hA := Ap_low_gen (lam := Q') (lam1 := lam1) hR hrun hn le_rfl (by omega) hl1T hα t
    have hP : ∏ j ∈ range (lam - Q'), ‖1 + ee (α + 2 ^ j * (-(2 ^ Q' * t)))‖ ≤
        (2 : ℝ) ^ (lam - Q') := by
      calc ∏ j ∈ range (lam - Q'), ‖1 + ee (α + 2 ^ j * (-(2 ^ Q' * t)))‖
          ≤ ∏ _j ∈ range (lam - Q'), (2 : ℝ) := by
            refine prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => ?_)
            have h1 := norm_ee_add_ee 0 (α + 2 ^ j * (-(2 ^ Q' * t)))
            rw [ee_zero, sub_zero] at h1
            rw [h1]
            have := Real.abs_cos_le_one (Real.pi * (α + 2 ^ j * (-(2 ^ Q' * t))))
            linarith
        _ = (2 : ℝ) ^ (lam - Q') := by rw [prod_const, card_range]
    calc _ ≤ ((2 : ℝ) ^ Q' * (159 / 160) ^ ((lam1 / 2 - 1) / ((R - 1) / 2 + 3))) *
              (2 : ℝ) ^ (lam - Q') :=
          mul_le_mul hA hP (prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
      _ = (2 : ℝ) ^ lam * (159 / 160) ^ ((lam1 / 2 - 1) / ((R - 1) / 2 + 3)) := by
          have hp : (2 : ℝ) ^ lam = (2 : ℝ) ^ Q' * (2 : ℝ) ^ (lam - Q') := by
            rw [← pow_add]; congr 1; omega
          rw [hp]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hc0 hc1 hexp) (by positivity)

/-- Verification of `(T2*)` for `fA L n α` at scale `y = log₂(n - 1)` when `n` has no run
longer than `R` below `T₀ = ⌊0.57 L⌋`. -/
theorem fA_hypT2star {n R : ℕ} (hL : 1200 ≤ n.size) (hR : 1 ≤ R)
    (hrun : NoRun n (57 * n.size / 100) R) {α : ℝ} (hα : dnorm (α - 1 / 2) ≤ 0.04) :
    HypT2star (gammaR R) (fA n.size n α) (Real.logb 2 ((n : ℝ) - 1)) := by
  set L := n.size with hLdef
  set T₀ := 57 * L / 100 with hT₀def
  have hnlt : n < 2 ^ L := Nat.lt_size_self n
  have hpow : 2 ^ (L - 1) ≤ n := two_pow_pred_le_size (by omega)
  have hxpos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : 2 ^ 10 ≤ n := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hpow
    have : (1024 : ℝ) ≤ n := by exact_mod_cast this
    linarith
  have hy_lt : Real.logb 2 ((n : ℝ) - 1) < (L : ℝ) := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hxpos, Real.rpow_natCast]
    have : (n : ℝ) < (2 : ℝ) ^ L := by exact_mod_cast hnlt
    linarith
  have hT₀_ge : 0.57 * (L : ℝ) - 1 ≤ (T₀ : ℝ) := by
    have h1 : 57 * L < 100 * (T₀ + 1) := by rw [hT₀def]; omega
    have h2 : (57 * (L : ℝ)) < 100 * ((T₀ : ℝ) + 1) := by exact_mod_cast h1
    linarith
  intro κ lam _ hkl t
  have hLr : (1200 : ℝ) ≤ L := by exact_mod_cast hL
  have hklT : κ + lam ≤ T₀ := by
    have h1 : ((κ + lam : ℕ) : ℝ) ≤ (T₀ : ℝ) := by push_cast; linarith
    exact_mod_cast h1
  have hdec := sum_fA_decay_below hR hrun hnlt (by omega : T₀ ≤ L) le_rfl hklT hα t
  exact hdec.trans (decay_159 (M := R + 5) (by omega))

/-- Verification of `(T1*)` for `fA L n α` at scale `y = log₂(n - 1)` with constant decay
`c_I = gammaR R (4 * L / 100 - 4)`. -/
theorem fA_hypT1star {n R : ℕ} (hL : 1200 ≤ n.size) (hR : 1 ≤ R)
    (hrun : NoRun n (57 * n.size / 100) R) {α : ℝ} (hα : dnorm (α - 1 / 2) ≤ 0.04) :
    HypT1star (fun _ => gammaR R ((4 * n.size / 100 - 4 : ℕ) : ℝ))
      (fA n.size n α) (Real.logb 2 ((n : ℝ) - 1)) := by
  set L := n.size with hLdef
  set T₀ := 57 * L / 100 with hT₀def
  set lam1_min := 4 * L / 100 - 4 with hmin_def
  have hnlt : n < 2 ^ L := Nat.lt_size_self n
  have hpow : 2 ^ (L - 1) ≤ n := two_pow_pred_le_size (by omega)
  have hxlow : (2 : ℝ) ^ (L - 2) ≤ (n : ℝ) - 1 := by
    have h2 : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := by rw [← pow_succ']; congr 1; omega
    have h4 : 4 ≤ 2 ^ (L - 2) := le_trans (by norm_num : 4 ≤ 2 ^ 2)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hle : 2 ^ (L - 2) + 1 ≤ n := by omega
    have hler : ((2 ^ (L - 2) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
    push_cast at hler; linarith
  have hxpos : (0 : ℝ) < (n : ℝ) - 1 := lt_of_lt_of_le (by positivity) hxlow
  have hy_lt : Real.logb 2 ((n : ℝ) - 1) < (L : ℝ) := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hxpos, Real.rpow_natCast]
    have : (n : ℝ) < (2 : ℝ) ^ L := by exact_mod_cast hnlt
    linarith
  have hy_ge : (L : ℝ) - 2 ≤ Real.logb 2 ((n : ℝ) - 1) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hxpos]
    have h1 : (2 : ℝ) ^ ((L : ℝ) - 2) = (2 : ℝ) ^ (L - 2) := by
      rw [← Real.rpow_natCast, Nat.cast_sub (by omega)]; norm_num
    rw [h1]; exact hxlow
  have hT₀_ge : 0.57 * (L : ℝ) - 1 ≤ (T₀ : ℝ) := by
    have h1 : 57 * L < 100 * (T₀ + 1) := by rw [hT₀def]; omega
    have h2 : (57 * (L : ℝ)) < 100 * ((T₀ : ℝ) + 1) := by exact_mod_cast h1
    linarith
  have hT₀_le : (T₀ : ℝ) ≤ 0.57 * (L : ℝ) := by
    have h1 : 100 * T₀ ≤ 57 * L := by rw [hT₀def]; omega
    have h2 : (100 * (T₀ : ℝ)) ≤ 57 * (L : ℝ) := by exact_mod_cast h1
    linarith
  have hLr : (1200 : ℝ) ≤ L := by exact_mod_cast hL
  intro κ lam _ hκ hkl_lo _ t
  have hκT : κ + lam1_min ≤ T₀ := by
    have h1 : (lam1_min : ℝ) ≤ 0.04 * (L : ℝ) - 3 := by
      have h2 : 100 * (4 * L / 100) ≤ 4 * L := by omega
      have h3 : (100 * ((4 * L / 100 : ℕ) : ℝ)) ≤ 4 * (L : ℝ) := by exact_mod_cast h2
      have h4 : 4 ≤ 4 * L / 100 := by omega
      rw [hmin_def, Nat.cast_sub h4]; push_cast; linarith
    have h5 : ((κ + lam1_min : ℕ) : ℝ) ≤ (T₀ : ℝ) := by push_cast; linarith
    exact_mod_cast h5
  have hl1_le : lam1_min ≤ lam := by
    have hklT : T₀ ≤ κ + lam := by
      have h1 : (T₀ : ℝ) ≤ ((κ + lam : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast h1
    omega
  have hdec := sum_fA_decay_below hR hrun hnlt (by omega : T₀ ≤ L) hl1_le hκT hα t
  refine hdec.trans ?_
  have hp := pow_le_two_rpow (N := 111) (by norm_num) (by norm_num)
    (show (159 / 160 : ℝ) ^ 111 ≤ 1 / 2 by norm_num) (lam1_min / (R + 5) - 2)
  simp only [Nat.cast_ofNat] at hp
  have hM : 0 < R + 5 := by omega
  have h1 : lam1_min < (R + 5) * (lam1_min / (R + 5) + 1) := Nat.lt_mul_div_succ lam1_min hM
  have h3 : lam1_min ≤ (R + 5) * ((lam1_min / (R + 5) - 2) + 3) :=
    h1.le.trans (Nat.mul_le_mul_left _ (by omega))
  have h4 : (lam1_min : ℝ) ≤ ((R + 5 : ℕ) : ℝ) * (((lam1_min / (R + 5) - 2 : ℕ) : ℝ) + 3) := by
    exact_mod_cast h3
  have hMr : (0 : ℝ) < ((R + 5 : ℕ) : ℝ) := by positivity
  have h5 : gammaR R (lam1_min : ℝ) ≤ ((lam1_min / (R + 5) - 2 : ℕ) : ℝ) / 111 := by
    unfold gammaR
    have h6 : 1 / (111 * ((R + 5 : ℕ) : ℝ)) * (lam1_min : ℝ) ≤
        (((lam1_min / (R + 5) - 2 : ℕ) : ℝ) + 3) / 111 := by
      rw [show 1 / (111 * ((R + 5 : ℕ) : ℝ)) * (lam1_min : ℝ) =
        (lam1_min : ℝ) / ((R + 5 : ℕ) : ℝ) / 111 by ring]
      gcongr
      rw [div_le_iff₀ hMr]; linarith
    linarith
  calc (2 : ℝ) ^ lam * (159 / 160) ^ (lam1_min / (R + 5) - 2)
      ≤ (2 : ℝ) ^ lam * (2 : ℝ) ^ (-((lam1_min / (R + 5) - 2 : ℕ) : ℝ) / 111) := by gcongr
    _ = (2 : ℝ) ^ ((lam : ℝ) + -((lam1_min / (R + 5) - 2 : ℕ) : ℝ) / 111) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ ((lam : ℝ) - gammaR R (lam1_min : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- **Near `±1/2` for Corollary `cor:jtop-top43`**: Theorem U*_top (`D5JtopUtop.thm_jtop_Utop`)
with `C = 3`, `Q = L`, `x = n - 1`, `ϑ = 0`, for `n` with `L ≥ 10^7`, `R ≥ 1`,
`NoRun n (57 * L / 100) R`, and `(R + 5) * (770000 * log L) ≤ L`, gives `HalfBound n`
(`|S_n(α)| ≤ K_B n L^{-2}` for `0.46 ≤ |α| ≤ 1/2`). -/
theorem norm_Sn_half_top43 {n R : ℕ} (hL : 10 ^ 7 ≤ n.size) (hR : 1 ≤ R)
    (hrun : NoRun n (57 * n.size / 100) R)
    (hRL : ((R : ℝ) + 5) * (770000 * Real.log n.size) ≤ n.size) : HalfBound n := by
  intro α h1 h2
  set L := n.size with hLdef
  have hpow : 2 ^ (L - 1) ≤ n := two_pow_pred_le_size (by omega)
  have hnlt : n < 2 ^ L := Nat.lt_size_self n
  have hLr : (10 ^ 7 : ℝ) ≤ L := by exact_mod_cast hL
  have hpowr : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast hpow
  have hnltr : (n : ℝ) < 2 ^ L := by exact_mod_cast hnlt
  set x : ℝ := (n : ℝ) - 1 with hxdef
  have hxlow : (2 : ℝ) ^ (L - 2) ≤ x := by
    have h2 : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := by rw [← pow_succ']; congr 1; omega
    have h4 : 4 ≤ 2 ^ (L - 2) := le_trans (by norm_num : 4 ≤ 2 ^ 2)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hle : 2 ^ (L - 2) + 1 ≤ n := by omega
    have hler : ((2 ^ (L - 2) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
    push_cast at hler; rw [hxdef]; linarith
  have hx400 : (2 : ℝ) ^ (400 : ℕ) ≤ x :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by omega)) hxlow
  have hx1 : (1 : ℝ) ≤ x := le_trans (one_le_pow₀ (by norm_num)) hx400
  have hxpos : 0 < x := lt_of_lt_of_le one_pos hx1
  have hxn : x ≤ n := by rw [hxdef]; linarith
  have hα : dnorm (α - 1 / 2) ≤ 0.04 := dnorm_near_half h1 h2
  set lam1_min := 4 * L / 100 - 4 with hmin_def
  set γI : ℝ → ℝ := fun _ => gammaR R (lam1_min : ℝ) with hγIdef
  set γII : ℝ → ℝ := gammaR R with hγIIdef
  have hU := D5JtopUtop.thm_jtop_Utop (C := 3) (by norm_num) hx400 (norm_fA L n α)
    (carry_fA L n α) (fun _ _ _ => le_rfl) (gammaR_mono R)
    (fA_hypT1star (by omega) hR hrun hα) (fA_hypT2star (by omega) hR hrun hα) 0
  clear hx400
  rw [← sum_eq_primeSum, ← Sn_eq_sum (le_trans Nat.one_le_two_pow hpow) α] at hU
  -- Show `min (γI / 2) (γII(2 ⌊y/80⌋) / 20) = γII(2 ⌊y/80⌋) / 20`
  have hy_lt : Real.logb 2 x < (L : ℝ) := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hxpos, Real.rpow_natCast]
    linarith
  have hR5pos : (0 : ℝ) < ((R + 5 : ℕ) : ℝ) := by positivity
  have hlogL1 : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hLR_ge : 770000 ≤ (L : ℝ) / ((R + 5 : ℕ) : ℝ) := by
    rw [le_div_iff₀ hR5pos]; push_cast; nlinarith
  have hlam1_ge : 0.039 * (L : ℝ) ≤ (lam1_min : ℝ) := by
    have h1 : 4 * L < 100 * (4 * L / 100 + 1) := by omega
    have h2 : (4 * (L : ℝ)) < 100 * (((4 * L / 100 : ℕ) : ℝ) + 1) := by exact_mod_cast h1
    have h3 : 4 ≤ 4 * L / 100 := by omega
    rw [hmin_def, Nat.cast_sub h3]; push_cast; linarith
  have hfl_le : (2 * (⌊Real.logb 2 x / 80⌋₊ : ℝ)) ≤ (L : ℝ) / 40 := by
    have h1 : (⌊Real.logb 2 x / 80⌋₊ : ℝ) ≤ Real.logb 2 x / 80 :=
      Nat.floor_le (div_nonneg (Real.logb_nonneg (by norm_num) hx1) (by norm_num))
    linarith
  have hmin_eq : γII (2 * (⌊Real.logb 2 x / 80⌋₊ : ℝ)) / 20 ≤
      γI (0.35 * Real.logb 2 x - 1) / 2 := by
    simp only [hγIdef, hγIIdef, gammaR]
    have hA : (L : ℝ) / (40 * ((R + 5 : ℕ) : ℝ)) = ((L : ℝ) / ((R + 5 : ℕ) : ℝ)) / 40 := by ring
    have h1 : 1 / (111 * ((R + 5 : ℕ) : ℝ)) * (2 * (⌊Real.logb 2 x / 80⌋₊ : ℝ)) ≤
        ((L : ℝ) / ((R + 5 : ℕ) : ℝ)) / 4440 := by
      have : 1 / (111 * ((R + 5 : ℕ) : ℝ)) * (2 * (⌊Real.logb 2 x / 80⌋₊ : ℝ)) ≤
          1 / (111 * ((R + 5 : ℕ) : ℝ)) * ((L : ℝ) / 40) :=
        mul_le_mul_of_nonneg_left hfl_le (by positivity)
      linarith [show 1 / (111 * ((R + 5 : ℕ) : ℝ)) * ((L : ℝ) / 40) =
        ((L : ℝ) / ((R + 5 : ℕ) : ℝ)) / 4440 by ring]
    have h2 : 0.039 * ((L : ℝ) / ((R + 5 : ℕ) : ℝ)) / 111 ≤
        1 / (111 * ((R + 5 : ℕ) : ℝ)) * (lam1_min : ℝ) := by
      have : 1 / (111 * ((R + 5 : ℕ) : ℝ)) * (0.039 * (L : ℝ)) ≤
          1 / (111 * ((R + 5 : ℕ) : ℝ)) * (lam1_min : ℝ) :=
        mul_le_mul_of_nonneg_left hlam1_ge (by positivity)
      linarith [show 1 / (111 * ((R + 5 : ℕ) : ℝ)) * (0.039 * (L : ℝ)) =
        0.039 * ((L : ℝ) / ((R + 5 : ℕ) : ℝ)) / 111 by ring]
    linarith
  have hdec_le : (2 : ℝ) ^ (-(min (γI (0.35 * Real.logb 2 x - 1) / 2)
      (γII (2 * (⌊Real.logb 2 x / 80⌋₊ : ℝ)) / 20))) ≤
      1.002 * x ^ (-(1 / (88800 * ((R : ℝ) + 5)))) := by
    rw [min_eq_right hmin_eq]
    set a : ℝ := 1 / (111 * ((R + 5 : ℕ) : ℝ)) with ha
    have ha0 : 0 ≤ a := by positivity
    have hlin := decay_le_of_linear (γ := γII) (a := a) (b := 3 / 111)
      (fun l => rfl) ha0 hx1
    unfold decay at hlin
    refine hlin.trans ?_
    have ha1 : a ≤ 1 / 666 := by
      rw [ha]; apply one_div_le_one_div_of_le (by norm_num)
      have : (6 : ℝ) ≤ ((R + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : 6 ≤ R + 5)
      linarith
    have h2le : (2 : ℝ) ^ ((2 * a + 3 / 111) / 20) ≤ 1.002 := by
      apply two_rpow_le (by norm_num)
      have hl2' : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
      have : (1 : ℝ) - (1.002 : ℝ)⁻¹ = 1 / 501 := by norm_num
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left ha1 (Real.log_nonneg one_le_two)]
    have hexp_eq : -(a / 800) = -(1 / (88800 * ((R : ℝ) + 5))) := by
      rw [ha]; push_cast; field_simp; ring
    rw [hexp_eq]
    exact mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg hxpos.le _)
  -- Combine with `6 log L ≤ c log x`
  have hlog2 := Real.log_two_gt_d9
  have hlog2' := Real.log_two_lt_d9
  have hlogx_up : Real.log x ≤ L := by
    have : Real.log x ≤ Real.log ((2 : ℝ) ^ L) := Real.log_le_log hxpos (by linarith)
    rw [Real.log_pow] at this; nlinarith
  have hlogx_low : ((L : ℝ) - 2) * Real.log 2 ≤ Real.log x := by
    have := Real.log_le_log (by positivity) hxlow
    rw [Real.log_pow] at this
    have hc : ((L - 2 : ℕ) : ℝ) = (L : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hc] at this; exact this
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  set c : ℝ := 1 / (88800 * ((R : ℝ) + 5)) with hc
  have hkey : 6 * Real.log L ≤ c * Real.log x := by
    have hc' : 770000 * Real.log L / (88800 * L) ≤ c := by
      rw [hc, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hq : 6 * (88800 * (L : ℝ)) ≤ 770000 * (((L : ℝ) - 2) * Real.log 2) := by nlinarith
    have hLpos : (0 : ℝ) < L := by linarith
    calc 6 * Real.log L = Real.log L * (6 * (88800 * L)) / (88800 * L) := by field_simp
      _ ≤ Real.log L * (770000 * (((L : ℝ) - 2) * Real.log 2)) / (88800 * L) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hq hlogL0
      _ = 770000 * Real.log L / (88800 * L) * (((L : ℝ) - 2) * Real.log 2) := by ring
      _ ≤ c * Real.log x :=
          mul_le_mul hc' hlogx_low (by nlinarith) (by positivity)
  have hsave : x ^ (-c) ≤ ((L : ℝ) ^ 6)⁻¹ := by
    rw [Real.rpow_def_of_pos hxpos]
    have hL6 : ((L : ℝ) ^ 6)⁻¹ = Real.exp (-(6 * Real.log L)) := by
      rw [Real.exp_neg, show 6 * Real.log L = Real.log ((L : ℝ) ^ 6) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
    rw [hL6, Real.exp_le_exp]
    linarith
  have hL6pos : (0 : ℝ) < (L : ℝ) ^ 6 := by positivity
  have hKB0 := KB_pos
  calc ‖Sn n α‖
      ≤ 4000 * Real.sqrt 3 * Real.log x ^ 4 * x *
          (2 : ℝ) ^ (-(min (γI (0.35 * Real.logb 2 x - 1) / 2)
            (γII (2 * (⌊Real.logb 2 x / 80⌋₊ : ℝ)) / 20))) := hU
    _ ≤ 4000 * Real.sqrt 3 * Real.log x ^ 4 * x * (1.002 * x ^ (-c)) :=
        mul_le_mul_of_nonneg_left hdec_le (by positivity)
    _ = (1.002 * (4000 * Real.sqrt 3)) * Real.log x ^ 4 * (x * x ^ (-c)) := by ring
    _ ≤ KB * (L : ℝ) ^ 4 * (n * ((L : ℝ) ^ 6)⁻¹) := by
        apply mul_le_mul (mul_le_mul KBp_le_KB
          (pow_le_pow_left₀ hlogx0 hlogx_up 4) (by positivity) hKB0.le)
          (mul_le_mul hxn hsave (Real.rpow_nonneg hxpos.le _) (Nat.cast_nonneg n))
          (by positivity) (by positivity)
    _ = KB * n / (L : ℝ) ^ 2 := by field_simp

/-- **Corollary `cor:jtop-top43`** (D5, Section `sec:top`, full conclusions): there is `L₀` such
that for every `n` with `L(n) ≥ L₀` in which no more than `L / (770000 ln L) - 5` consecutive
binary digits at positions below `⌊0.57 L⌋` are equal, `n` satisfies all three conclusions of
Theorem J (weighted prime sum `≥ n / (10 √L)`, existence of `n = p + m` with `s(p) = s(m)`,
and prime count `≥ n / (7 L^{3/2})`). The top 43% of digits are completely unconstrained. -/
def CorJtopTop43Full : Prop :=
  ∃ L₀ : ℕ, ∀ n : ℕ, L₀ ≤ n.size →
    RunsBelowAtMost n (57 * n.size / 100) ((n.size : ℝ) / (770000 * Real.log n.size) - 5) →
    Conclusions n

/-- **Corollary `cor:jtop-top43`** (sum-bound form). -/
def CorJtopTop43 : Prop :=
  ∃ L₀ : ℕ, ∀ n : ℕ, L₀ ≤ n.size →
    RunsBelowAtMost n (57 * n.size / 100) ((n.size : ℝ) / (770000 * Real.log n.size) - 5) →
    (n : ℝ) / (10 * Real.sqrt n.size) ≤
      ∑ p ∈ (range (n + 1)).filter (fun p => p.Prime ∧ s p = s (n - p)), Real.log p

theorem corJtopTop43Full_of_PropFAt {C₂ : ℝ} (hF : PropFAt C₂ 210) : CorJtopTop43Full := by
  obtain ⟨L₁, hL₁⟩ := mainGen hF
  have ev : ∀ᶠ L : ℕ in Filter.atTop, L₁ ≤ L ∧ 10 ^ 7 ≤ L ∧ Real.log L ^ 2 / L < 1e-13 :=
    (Filter.eventually_ge_atTop L₁).and ((Filter.eventually_ge_atTop _).and
      (eventually_log_pow_div 2 (by norm_num)))
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 ev
  refine ⟨L₀, fun n hn hruns => ?_⟩
  obtain ⟨h1, hbig, hA⟩ := hL₀ _ hn
  refine hL₁ n h1 ?_
  set L := n.size with hLdef
  set T : ℝ := (L : ℝ) / (770000 * Real.log L) - 5 with hT
  set R := ⌊T⌋₊ with hRdef
  have hrun : NoRun n (57 * L / 100) R := noRun_of_runsBelow hruns
  have hLr : (10 ^ 7 : ℝ) ≤ L := by exact_mod_cast hbig
  have hLpos : (0 : ℝ) < L := by linarith
  have hlog1 : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hLpos]
    have := Real.exp_one_lt_d9; linarith
  have hlogL : 0 < Real.log L := by linarith
  have hT10 : (10 : ℝ) ≤ T := by
    have h1' : Real.log L / L ≤ Real.log L ^ 2 / L :=
      div_le_div_of_nonneg_right (by nlinarith) hLpos.le
    have h2' : Real.log L * 1e13 < L := by
      have := lt_of_le_of_lt h1' hA
      rw [div_lt_iff₀ hLpos] at this; linarith
    rw [hT, le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    nlinarith
  have hR : 1 ≤ R := by
    rw [hRdef]; exact Nat.le_floor (by push_cast; linarith)
  have hRL : ((R : ℝ) + 5) * (770000 * Real.log L) ≤ L := by
    have hRT : (R : ℝ) ≤ T := Nat.floor_le (by linarith)
    have : (R : ℝ) + 5 ≤ (L : ℝ) / (770000 * Real.log L) := by linarith
    rwa [le_div_iff₀ (by positivity)] at this
  exact norm_Sn_half_top43 hbig hR hrun hRL

/-- **Corollary `cor:jtop-top43` from Vinogradov's estimate alone**
(`PublishedInputs.VinogradovDavenport`), with all three conclusions of Theorem J. -/
theorem corJtopTop43Full_of_Vinogradov (h : PublishedInputs.VinogradovDavenport) :
    CorJtopTop43Full := by
  obtain ⟨C₂, -, -, hF⟩ := D5SmallFreq.propF_of_Vinogradov h
  exact corJtopTop43Full_of_PropFAt (hF 210 (by norm_num))

/-- **Corollary `cor:jtop-top43` from Vinogradov's estimate alone** (sum-bound form). -/
theorem corJtopTop43_of_Vinogradov (h : PublishedInputs.VinogradovDavenport) :
    CorJtopTop43 := by
  obtain ⟨L₀, hL₀⟩ := corJtopTop43Full_of_Vinogradov h
  exact ⟨L₀, fun n hn hr => (hL₀ n hn hr).1⟩

end DigitSums.D5JtopTop43

#print axioms DigitSums.D5JtopTop43.fA_hypT2star
#print axioms DigitSums.D5JtopTop43.fA_hypT1star
#print axioms DigitSums.D5JtopTop43.norm_Sn_half_top43
#print axioms DigitSums.D5JtopTop43.corJtopTop43Full_of_PropFAt
#print axioms DigitSums.D5JtopTop43.corJtopTop43Full_of_Vinogradov
#print axioms DigitSums.D5JtopTop43.corJtopTop43_of_Vinogradov
