import Mathlib
import DigitSums.H1A.SignedEMobMinor
import DigitSums.H1A.SignedELetter
/-!
# `SignedMinorAPBound weightMob`, proved (`SignedEMobMinorAP`)

The signed short-interval minor-arc bound for `μ` on a progression, in v4.3's shape
(`Y/(q√v₁) + Y/(q√v₂) + √(Y v₁/q) + √(N v₂) + N^{9/10}`, times `4000 (log N + 1)^5`):
`mob_triangle` with `R = ⌊N^{1/4}⌋`, the small-`m` term vanishes on `[X, X+Y)` (`X > R`), the
Type I term `(μ_{≤R} ⋆ μ_{≤R}) ⋆ 1` by `tau_typeI` (Cauchy–Schwarz, `|μ_{≤R}⋆μ_{≤R}| ≤ τ`,
rows `≤ R² ≤ N^{1/2}`), the Type II term by `typeII_total_mob` and `LetterRed.T3_bound`.
Hence `SignedLetterReduction weightMob` with no open hypothesis.
-/

namespace SignedE

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler ComplexConjugate
  H1AVaughan H1ADivisor LetterRed
open scoped BigOperators

noncomputable section

/-- Type I part of `mob_triangle` on a progression. -/
lemma typeI_mob_part {N X Y q x M : ℕ} (hX : 1 ≤ X) (hXY : X + Y ≤ N) (hq : 1 ≤ q)
    (hx : Nat.Coprime x q) (hMN : M * M ≤ N) (θ : ℝ) :
    ∑ a ∈ Icc 1 N, |(muLe M * muLe M) a| *
        ‖∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ apS X Y q x),
          (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) b : ℝ) : ℂ) *
            eC (θ * ((a * b : ℕ) : ℝ))‖ ≤
      2 * ∑ a ∈ Icc 1 (M * M), (a.divisors.card : ℝ) *
        kern (((Y : ℝ) / q) / a + 3) (distInt ((a : ℝ) * ((q : ℝ) * θ))) := by
  have hsub : Icc 1 (M * M) ⊆ Icc 1 N := Icc_subset_Icc le_rfl hMN
  rw [← sum_subset hsub (fun a ha hna => by
    have : M * M < a := by simp only [mem_Icc] at ha hna; omega
    rw [muLe_muLe_eq_zero this, abs_zero, zero_mul])]
  rw [mul_sum]
  refine sum_le_sum fun a ha => ?_
  have ha1 : 1 ≤ a := (mem_Icc.1 ha).1
  have hN1 : 1 ≤ N := by omega
  have hcol := colI (N := N) (X := X) (Y := Y) (q := q) (x := x) (a := a) hX hXY ha1 hq hx
    (fun b => (ArithmeticFunction.zeta : ArithmeticFunction ℝ) b) zeta_mono (by simp) ((a : ℝ) * θ)
  have e : ∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ apS X Y q x),
      (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) b : ℝ) : ℂ) * eC (θ * ((a * b : ℕ) : ℝ)) =
      ∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ apS X Y q x),
      (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) b : ℝ) : ℂ) * eC (((a : ℝ) * θ) * b) := by
    refine sum_congr rfl fun b _ => ?_
    congr 2; push_cast; ring
  rw [e]
  have e2 : (Y : ℝ) / (a * q) = ((Y : ℝ) / q) / a := by rw [div_div, mul_comm]
  have e3 : (q : ℝ) * ((a : ℝ) * θ) = (a : ℝ) * ((q : ℝ) * θ) := by ring
  have hzN : (ArithmeticFunction.zeta : ArithmeticFunction ℝ) N = 1 := by
    rw [zeta_real_apply, if_neg (by omega)]
  try simp only at hcol
  rw [e2, e3, hzN] at hcol
  have hk0 : 0 ≤ kern (((Y : ℝ) / q) / a + 3) (distInt ((a : ℝ) * ((q : ℝ) * θ))) :=
    kern_nonneg (by positivity) (D40dSampler.distInt_nonneg _)
  calc |(muLe M * muLe M) a| * ‖_‖ ≤ (a.divisors.card : ℝ) *
        (2 * 1 * kern (((Y : ℝ) / q) / a + 3) (distInt ((a : ℝ) * ((q : ℝ) * θ)))) :=
        mul_le_mul (abs_muLe_muLe_le M a) hcol (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma card_apS_le (X Y q x : ℕ) (hq : 1 ≤ q) :
    ((apS X Y q x).card : ℝ) ≤ (Y : ℝ) / q + 2 := by
  have h := card_filter_mod_le X (X + Y) q (by omega) {x % q}
  have e : (Ico X (X + Y)).filter (fun m => m % q ∈ ({x % q} : Finset ℕ)) = apS X Y q x := by
    unfold apS; refine filter_congr fun m _ => ?_; simp
  rw [e, card_singleton, mul_one, show X + Y - X = Y by omega] at h
  have h2 : (((Y / q + 2 : ℕ)) : ℝ) ≤ (Y : ℝ) / q + 2 := by
    push_cast
    have := Nat.cast_div_le (α := ℝ) (m := Y) (n := q)
    linarith
  exact le_trans (by exact_mod_cast h) h2

lemma triv_mob {X Y q x : ℕ} (θ : ℝ) :
    ‖∑ m ∈ apS X Y q x, ((weightMob m : ℝ) : ℂ) * eC (θ * m)‖ ≤ (apS X Y q x).card := by
  refine le_trans (norm_sum_le _ _) ?_
  have h1 : ∀ m ∈ apS X Y q x, ‖((weightMob m : ℝ) : ℂ) * eC (θ * m)‖ ≤ 1 := by
    intro m _
    rw [norm_mul, eC_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_weightMob_le m
  refine le_trans (sum_le_sum h1) ?_
  rw [sum_const, nsmul_eq_mul, mul_one]

set_option maxHeartbeats 4000000 in
/-- **`SignedMinorAPBound weightMob` holds** (with `C = 4000`, `D = 5`). -/
theorem signedMinorAPBound_mob : SignedMinorAPBound weightMob := by
  refine ⟨4000, 5, ?_⟩
  intro N X Y q x θ a₁ a₂ v₁ v₂ hN hNX hXY hq hx hv₁ hc₁ ha₁ hv₂ hc₂ ha₂
  change ‖∑ m ∈ apS X Y q x, ((weightMob m : ℝ) : ℂ) * eC (θ * m)‖ ≤ _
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
  set Yq : ℝ := (Y : ℝ) / q with hYqdef
  have hYq0 : 0 ≤ Yq := by positivity
  set y1 : ℝ := (Y : ℝ) / (q * Real.sqrt v₁) with hy1
  set y2 : ℝ := (Y : ℝ) / (q * Real.sqrt v₂) with hy2
  set s1 : ℝ := Real.sqrt (Y * v₁ / q) with hs1
  set c : ℝ := Real.sqrt (N * v₂) with hc
  set P : ℝ := (N : ℝ) ^ (9 / 10 : ℝ) with hP
  have hy10 : 0 ≤ y1 := by positivity
  have hy20 : 0 ≤ y2 := by positivity
  have hs1n : 0 ≤ s1 := Real.sqrt_nonneg _
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hP1 : 1 ≤ P := Real.one_le_rpow hNr (by norm_num)
  set W := y1 + y2 + s1 + c + P with hW
  have hW0 : 0 ≤ W := by positivity
  have hΛ5 : 1 ≤ Λ ^ 5 := one_le_pow₀ hΛ1
  have hX1 : 1 ≤ X := by omega
  have hYN : Y ≤ N := by omega
  have hYNr : (Y : ℝ) ≤ N := by exact_mod_cast hYN
  have hYqN : Yq ≤ N := by
    rw [hYqdef, div_le_iff₀ hq0]
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  have hfinW : 4 * W ≤ 4000 * (Real.log N + 1) ^ 5 * W := by
    rw [← hℓ, ← hΛ]; nlinarith
  by_cases htriv : N < 2 ^ 20 ∨ N ≤ v₁ ∨ N ≤ v₂
  · refine le_trans (triv_mob θ) (le_trans ?_ hfinW)
    have hcard : ((apS X Y q x).card : ℝ) ≤ Yq + 2 := card_apS_le X Y q x hq
    have hcardY : ((apS X Y q x).card : ℝ) ≤ Y := by
      have : (apS X Y q x).card ≤ Y := by
        unfold apS; exact le_trans (card_filter_le _ _) (by simp)
      exact_mod_cast this
    rcases htriv with h | h | h
    · have := small_N_le h; linarith
    · -- `Y/q ≤ √(Y v₁ / q)`
      have hv : (N : ℝ) ≤ v₁ := by exact_mod_cast h
      have hYq_s1 : Yq ≤ s1 := by
        rw [hs1, Real.le_sqrt hYq0 (by positivity), hYqdef, div_pow,
          div_le_div_iff₀ (by positivity) hq0]
        have : (1 : ℝ) ≤ q := by exact_mod_cast hq
        have h1 : (Y : ℝ) ≤ v₁ := le_trans hYNr hv
        have h2 : (0 : ℝ) ≤ Y := by positivity
        have k1 : (Y : ℝ) ^ 2 * q ≤ Y * v₁ * q := by
          have := mul_le_mul_of_nonneg_left h1 (mul_nonneg h2 hq0.le)
          nlinarith
        have k2 : (Y : ℝ) * v₁ * q ≤ Y * v₁ * q ^ 2 := by
          have hqq : (q : ℝ) ≤ q ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_left hqq (by positivity)
        linarith
      linarith
    · have : (N : ℝ) ≤ c := by
        rw [hc, Real.le_sqrt hN0.le (by positivity), sq]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) hN0.le
      linarith
  push Not at htriv
  obtain ⟨hNbig, hv1N, hv2N⟩ := htriv
  -- the cut
  set s := Nat.sqrt N with hs
  set R := Nat.sqrt s with hR
  have hss : s * s ≤ N := Nat.sqrt_le N
  have hRR : R * R ≤ s := Nat.sqrt_le s
  have hsR : s < (R + 1) * (R + 1) := Nat.lt_succ_sqrt s
  have hs10 : 2 ^ 10 ≤ s := Nat.le_sqrt'.2 (by norm_num; omega)
  have hR32 : 32 ≤ R := Nat.le_sqrt'.2 (by norm_num; omega)
  have hR4 : R * R * (R * R) ≤ N := le_trans (Nat.mul_le_mul hRR hRR) hss
  have hR5 : N ≤ R ^ 5 := by
    have hNs : N < (s + 1) * (s + 1) := Nat.lt_succ_sqrt N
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
  have hRRN : R * R ≤ N := by nlinarith
  have hS : ∀ m ∈ apS X Y q x, 1 ≤ m ∧ m ≤ N := by
    intro m hm
    have := mem_Ico.1 (mem_filter.1 hm).1
    omega
  have hV := mob_triangle R (fun m => eC (θ * m)) (apS X Y q x) N hS
  try simp only at hV
  have h0 : ∑ m ∈ apS X Y q x, ((muLe R m : ℝ) : ℂ) * eC (θ * m) = 0 := by
    refine sum_eq_zero fun m hm => ?_
    have hmX : X ≤ m := (mem_Ico.1 (mem_filter.1 hm).1).1
    have : muLe R m = 0 := by
      show (if m ≤ R then ((ArithmeticFunction.moebius m : ℤ) : ℝ) else 0) = 0
      rw [if_neg (by omega)]
    rw [this]; simp
  rw [h0, norm_zero, mul_zero, zero_add] at hV
  -- Type I
  have hT1 := typeI_mob_part (N := N) (X := X) (Y := Y) (q := q) (x := x) (M := R) hX1 hXY hq hx
    hRRN θ
  have hI := tau_typeI ((q : ℝ) * θ) a₁ v₁ hv₁ hc₁ ha₁ Yq hYq0 (R * R)
    (fun a => kern (Yq / a + 3) (distInt ((a : ℝ) * ((q : ℝ) * θ))))
    (fun a _ => ⟨kern_nonneg (by positivity) (D40dSampler.distInt_nonneg _), le_rfl⟩)
  try simp only at hI
  -- Type II
  have hT3 := typeII_total_mob (R := R) (by omega) hN1 hX1 hNX hXY hq hx θ a₂ v₂ hv₂ hc₂ ha₂
  have hT3' := T3_bound (Y := Y) (q := q) hN1 (by omega) hYN hq hv₂ hv2N hR5
  -- numerical facts
  set M := R * R with hMdef
  have hMR : ((M : ℕ) : ℝ) ≤ P := RR_le_P hN1 hR4
  have hMN : ((M : ℕ) : ℝ) ≤ N := by exact_mod_cast hRRN
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by rw [hMdef]; nlinarith)
  have hMM : ((M : ℕ) : ℝ) * M ≤ N := by exact_mod_cast hR4
  have hHv : Hv v₁ ≤ 3 * Λ := by
    have := Hv_le v₁
    have h2 := log3_le N hN1 ((v₁ : ℝ) + 2) (by positivity)
      (by have : (v₁ : ℝ) ≤ N := by exact_mod_cast hv1N.le
          linarith)
    linarith
  have hHv0 : 0 ≤ Hv v₁ := le_trans zero_le_one (one_le_Hv v₁)
  have hHs2 : Hs (2 * M) ≤ 3 * Λ := by
    have := Hs_le_log' (2 * M)
    have h2 := log3_le N hN1 (((2 * M : ℕ) : ℝ) + 1) (by positivity) (by push_cast; linarith)
    linarith
  have hHs1 : Hs M ≤ 3 * Λ := le_trans (Hs_mono (by omega)) hHs2
  have hHs0 := H1ADivisor.Hs_nonneg (2 * M)
  have hHs10 := H1ADivisor.Hs_nonneg M
  have hlgM : (Nat.log 2 M : ℝ) + 1 ≤ 2 * Λ := by
    have : Nat.log 2 M ≤ Nat.log 2 N := Nat.log_mono_right hRRN
    have : (Nat.log 2 M : ℝ) ≤ Nat.log 2 N := by exact_mod_cast this
    have := natlog_le hN1
    linarith
  have hlgM0 : (0 : ℝ) ≤ (Nat.log 2 M : ℝ) + 1 := by positivity
  -- the two factors
  have hQ1 : Yq * (2 * ((Nat.log 2 M : ℝ) + 1) * Hs (2 * M) ^ 3) + 3 * (M * Hs M ^ 3) ≤
      108 * Λ ^ 4 * (Yq + M) := by
    have a1 : Hs (2 * M) ^ 3 ≤ (3 * Λ) ^ 3 := pow_le_pow_left₀ hHs0 hHs2 3
    have a2 : Hs M ^ 3 ≤ (3 * Λ) ^ 3 := pow_le_pow_left₀ hHs10 hHs1 3
    have a3 : 2 * ((Nat.log 2 M : ℝ) + 1) * Hs (2 * M) ^ 3 ≤ 2 * (2 * Λ) * (3 * Λ) ^ 3 :=
      mul_le_mul (by linarith) a1 (by positivity) (by positivity)
    have a4 : Yq * (2 * ((Nat.log 2 M : ℝ) + 1) * Hs (2 * M) ^ 3) ≤ Yq * (108 * Λ ^ 4) := by
      refine mul_le_mul_of_nonneg_left (le_trans a3 (le_of_eq (by ring))) hYq0
    have a5 : 3 * ((M : ℝ) * Hs M ^ 3) ≤ (M : ℝ) * (108 * Λ ^ 4) := by
      have : 3 * Hs M ^ 3 ≤ 108 * Λ ^ 4 := by
        have : (3 * Λ) ^ 3 = 27 * Λ ^ 3 := by ring
        have h3 : Λ ^ 3 ≤ Λ ^ 4 := pow_le_pow_right₀ hΛ1 (by norm_num)
        nlinarith
      nlinarith
    nlinarith
  have hS1 : ((Nat.log 2 M : ℝ) + 1) * (24 * Yq / v₁ + 4 * v₁ * Hv v₁ + 6) + 112 * Hv v₁ * M ≤
      400 * Λ ^ 2 * (Yq / v₁ + v₁ + M + 1) := by
    have hYv : 0 ≤ Yq / v₁ := by positivity
    have b1 : 24 * Yq / v₁ + 4 * v₁ * Hv v₁ + 6 ≤ 24 * (Yq / v₁) + 12 * Λ * v₁ + 6 := by
      have : 4 * (v₁ : ℝ) * Hv v₁ ≤ 4 * v₁ * (3 * Λ) := by
        apply mul_le_mul_of_nonneg_left hHv; positivity
      have e : 24 * Yq / v₁ = 24 * (Yq / v₁) := by ring
      linarith
    have b2 : ((Nat.log 2 M : ℝ) + 1) * (24 * Yq / v₁ + 4 * v₁ * Hv v₁ + 6) ≤
        (2 * Λ) * (24 * (Yq / v₁) + 12 * Λ * v₁ + 6) :=
      mul_le_mul hlgM b1 (by positivity) (by positivity)
    have b3 : 112 * Hv v₁ * M ≤ 112 * (3 * Λ) * M := by gcongr
    have hΛ2 : Λ ≤ Λ ^ 2 := by nlinarith
    nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 48) (le_trans zero_le_one hΛ1)) hYv]
  -- the product
  have hprod : (Yq + M) * (Yq / v₁ + v₁ + M + 1) ≤ 6 * W ^ 2 := by
    have hP2N : (N : ℝ) ≤ P ^ 2 := by
      rw [hP, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
      calc (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hNr (by norm_num)
    have hP4 : (N : ℝ) ^ 3 ≤ (P ^ 2) ^ 2 := by
      have e : (P ^ 2) ^ 2 = (N : ℝ) ^ ((9 / 10 : ℝ) * ((4 : ℕ) : ℝ)) := by
        rw [hP, ← pow_mul, Real.rpow_mul hN0.le, Real.rpow_natCast]
      rw [e]
      calc (N : ℝ) ^ 3 = (N : ℝ) ^ (3 : ℝ) := by norm_cast
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hNr (by norm_num)
    have hP20 : 0 ≤ P ^ 2 := sq_nonneg _
    -- `x ≤ P²` from `x² ≤ N³`
    have key : ∀ z : ℝ, 0 ≤ z → z ^ 2 ≤ (N : ℝ) ^ 3 → z ≤ P ^ 2 := by
      intro z hz h
      exact (pow_le_pow_iff_left₀ hz hP20 (by norm_num)).1 (le_trans h hP4)
    have hv1r : (v₁ : ℝ) ≤ N := by exact_mod_cast hv1N.le
    have hM0 : (0 : ℝ) ≤ M := by positivity
    have k1 : Yq * M ≤ P ^ 2 := key _ (by positivity) (by
      have : (Yq * M) ^ 2 = Yq ^ 2 * (M * M) := by ring
      rw [this]
      have : Yq ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ hYq0 hYqN 2
      calc Yq ^ 2 * (M * M) ≤ (N : ℝ) ^ 2 * N := mul_le_mul this hMM (by positivity) (by positivity)
        _ = (N : ℝ) ^ 3 := by ring)
    have k2 : (M : ℝ) * v₁ ≤ P ^ 2 := key _ (by positivity) (by
      have : ((M : ℝ) * v₁) ^ 2 = (M * M) * (v₁ : ℝ) ^ 2 := by ring
      rw [this]
      have : (v₁ : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ hv10.le hv1r 2
      calc ((M : ℝ) * M) * (v₁ : ℝ) ^ 2 ≤ N * (N : ℝ) ^ 2 :=
            mul_le_mul hMM this (by positivity) (by positivity)
        _ = (N : ℝ) ^ 3 := by ring)
    have k3 : Yq * (M / v₁) ≤ P ^ 2 := by
      have : (M : ℝ) / v₁ ≤ M := div_le_self hM0 (by exact_mod_cast (show 1 ≤ v₁ by omega))
      exact le_trans (mul_le_mul_of_nonneg_left this hYq0) k1
    have k4 : (M : ℝ) * M ≤ P ^ 2 := le_trans hMM hP2N
    have k5 : Yq ≤ P ^ 2 := le_trans hYqN hP2N
    have k6 : (M : ℝ) ≤ P ^ 2 := le_trans hMN hP2N
    have ey1 : y1 ^ 2 = Yq * (Yq / v₁) := by
      rw [hy1, hYqdef, div_pow, mul_pow, Real.sq_sqrt hv10.le]; field_simp
    have es1 : s1 ^ 2 = Yq * v₁ := by
      rw [hs1, Real.sq_sqrt (by positivity), hYqdef]; ring
    have e : (Yq + M) * (Yq / v₁ + v₁ + M + 1) =
        Yq * (Yq / v₁) + Yq * v₁ + Yq * M + Yq + Yq * (M / v₁) + M * v₁ + M * M + M := by
      field_simp; ring
    rw [e]
    have hWy : y1 + s1 + P ≤ W := by rw [hW]; linarith
    have hsq : y1 ^ 2 + s1 ^ 2 + P ^ 2 ≤ W ^ 2 := by
      have : (y1 + s1 + P) ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (by positivity) hWy 2
      nlinarith [mul_nonneg hy10 hs1n, mul_nonneg hy10 (le_trans zero_le_one hP1),
        mul_nonneg hs1n (le_trans zero_le_one hP1)]
    nlinarith
  have hTI : 2 * ∑ a ∈ Icc 1 M, (a.divisors.card : ℝ) *
      kern (Yq / a + 3) (distInt ((a : ℝ) * ((q : ℝ) * θ))) ≤ 1020 * Λ ^ 3 * W := by
    have hsq : Real.sqrt ((Yq * (2 * ((Nat.log 2 M : ℝ) + 1) * Hs (2 * M) ^ 3) + 3 * (M * Hs M ^ 3)) *
        (((Nat.log 2 M : ℝ) + 1) * (24 * Yq / v₁ + 4 * v₁ * Hv v₁ + 6) + 112 * Hv v₁ * M)) ≤
        510 * Λ ^ 3 * W := by
      rw [Real.sqrt_le_left (by positivity)]
      have hA0 : 0 ≤ Yq * (2 * ((Nat.log 2 M : ℝ) + 1) * Hs (2 * M) ^ 3) + 3 * (M * Hs M ^ 3) := by
        positivity
      calc _ ≤ (108 * Λ ^ 4 * (Yq + M)) * (400 * Λ ^ 2 * (Yq / v₁ + v₁ + M + 1)) :=
            mul_le_mul hQ1 hS1 (by positivity) (by positivity)
        _ = 43200 * Λ ^ 6 * ((Yq + M) * (Yq / v₁ + v₁ + M + 1)) := by ring
        _ ≤ 43200 * Λ ^ 6 * (6 * W ^ 2) := mul_le_mul_of_nonneg_left hprod (by positivity)
        _ ≤ (510 * Λ ^ 3 * W) ^ 2 := by nlinarith [pow_nonneg (le_trans zero_le_one hΛ1) 6, sq_nonneg W]
    linarith
  have hT3f : ((Nat.log 2 N : ℝ) + 1) * ((Real.log N + 3) ^ 3 * (14 * y2 + 27 * P + 4 * c)) ≤
      1458 * Λ ^ 4 * W := by
    have hlgN : (Nat.log 2 N : ℝ) ≤ 2 * ℓ := natlog_le hN1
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
  have hy2' : (Y : ℝ) / (q * Real.sqrt v₂) = y2 := rfl
  rw [hy2'] at hT3'
  have hfin : ‖∑ m ∈ apS X Y q x, ((weightMob m : ℝ) : ℂ) * eC (θ * m)‖ ≤
      1020 * Λ ^ 3 * W + 1458 * Λ ^ 4 * W := by
    refine le_trans hV ?_
    gcongr
    · exact le_trans hT1 hTI
    · exact le_trans hT3 (le_trans hT3' hT3f)
  refine le_trans hfin ?_
  have h3 : Λ ^ 3 ≤ Λ ^ 5 := pow_le_pow_right₀ hΛ1 (by norm_num)
  have h4 : Λ ^ 4 ≤ Λ ^ 5 := pow_le_pow_right₀ hΛ1 (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right h3 hW0, mul_le_mul_of_nonneg_right h4 hW0]

/-- **`SignedLetterReduction weightMob`, proved.** -/
theorem signedLetterReduction_mob : SignedLetterReduction weightMob :=
  signedLetterReduction_mob_of_minor signedMinorAPBound_mob

/-- The signed gap node for `μ` from the published inputs alone. -/
theorem signedGapNode_mob (hin : GapLetter.Inputs) : signedGapNode weightMob :=
  signedLetterReduction_mob (signedBoxBound_mob hin)

end

end SignedE

#print axioms SignedE.signedMinorAPBound_mob
#print axioms SignedE.signedLetterReduction_mob
#print axioms SignedE.signedGapNode_mob
