import Mathlib
import DigitSums.H1A.SignedELiouMinor
import DigitSums.H1A.SignedEMobMinorAP
/-!
# `SignedMinorAPBound weightLiouville`, proved (`SignedELiouMinorAP`)

The signed short-interval minor-arc bound for `λ` on a progression, in v4.3's shape
(`Y/(q√v₁) + Y/(q√v₂) + √(Y v₁/q) + √(N v₂) + N^{9/10}`, times `21000 (log N + 1)^6`):
`liou_triangle` with `R = ⌊N^{1/4}⌋`; the term `sqLe R ⋆ μ_{≤R}` vanishes on `[X, X+Y)`
(`X > R²`); the square term `1_□ ⋆ μ_{≤R}` is `≤ R ⌊√N⌋ ≤ N^{3/4}` in absolute value
(`sq_term_le`); the Type I term by `typeI_liou_part` (rows `≤ R³ ≤ N^{3/4}`); the Type II term by
`typeII_total_liou` (`Γ = 108 (log N + 1)³`) and `LetterRed.T3_bound`.
Hence `SignedLetterReduction weightLiouville` with no open hypothesis
(`signedLetterReduction_liou`), and the signed gap node for `λ` from the published inputs
(`signedGapNode_liou`).
-/

namespace SignedE

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler ComplexConjugate
  H1AVaughan H1ADivisor LetterRed
open scoped BigOperators

noncomputable section

lemma triv_liou {X Y q x : ℕ} (θ : ℝ) :
    ‖∑ m ∈ apS X Y q x, ((weightLiouville m : ℝ) : ℂ) * eC (θ * m)‖ ≤ (apS X Y q x).card := by
  refine le_trans (norm_sum_le _ _) ?_
  have h1 : ∀ m ∈ apS X Y q x, ‖((weightLiouville m : ℝ) : ℂ) * eC (θ * m)‖ ≤ 1 := by
    intro m _
    rw [norm_mul, eC_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_weightLiouville_le m
  refine le_trans (sum_le_sum h1) ?_
  rw [sum_const, nsmul_eq_mul, mul_one]

/-- `z ≤ N^{9/10}` from `z⁴ ≤ N³`. -/
lemma le_P_of_pow4 {N : ℕ} (hN : 1 ≤ N) {z : ℝ} (hz : 0 ≤ z) (h : z ^ 4 ≤ (N : ℝ) ^ 3) :
    z ≤ (N : ℝ) ^ (9 / 10 : ℝ) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hP0 : 0 ≤ (N : ℝ) ^ (9 / 10 : ℝ) := by positivity
  have e : ((N : ℝ) ^ (9 / 10 : ℝ)) ^ 4 = (N : ℝ) ^ ((9 / 10 : ℝ) * ((4 : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
  have h2 : (N : ℝ) ^ 3 ≤ ((N : ℝ) ^ (9 / 10 : ℝ)) ^ 4 := by
    rw [e]
    calc (N : ℝ) ^ 3 = (N : ℝ) ^ (3 : ℝ) := by norm_cast
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hNr (by norm_num)
  exact (pow_le_pow_iff_left₀ hz hP0 (by norm_num)).1 (le_trans h h2)

/-- `z ≤ N^{9/5}` from `z⁴ ≤ N⁷`. -/
lemma le_P2_of_pow4 {N : ℕ} (hN : 1 ≤ N) {z : ℝ} (hz : 0 ≤ z) (h : z ^ 4 ≤ (N : ℝ) ^ 7) :
    z ≤ ((N : ℝ) ^ (9 / 10 : ℝ)) ^ 2 := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hP0 : 0 ≤ ((N : ℝ) ^ (9 / 10 : ℝ)) ^ 2 := by positivity
  have e : (((N : ℝ) ^ (9 / 10 : ℝ)) ^ 2) ^ 4 = (N : ℝ) ^ ((9 / 10 : ℝ) * ((8 : ℕ) : ℝ)) := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hN0]
  have h2 : (N : ℝ) ^ 7 ≤ (((N : ℝ) ^ (9 / 10 : ℝ)) ^ 2) ^ 4 := by
    rw [e]
    calc (N : ℝ) ^ 7 = (N : ℝ) ^ (7 : ℝ) := by norm_cast
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hNr (by norm_num)
  exact (pow_le_pow_iff_left₀ hz hP0 (by norm_num)).1 (le_trans h h2)

lemma Hs_le_3Λ {N K : ℕ} (hN : 1 ≤ N) (hK : 2 * K + 1 ≤ 3 * N) :
    Hs K ≤ 3 * (Real.log N + 1) := by
  have := Hs_le_log' K
  have h2 := log3_le N hN (((K : ℕ) : ℝ) + 1) (by positivity)
    (by have : ((2 * K + 1 : ℕ) : ℝ) ≤ ((3 * N : ℕ) : ℝ) := by exact_mod_cast hK
        push_cast at this; linarith)
  have := Real.log_natCast_nonneg N
  linarith

set_option maxHeartbeats 4000000 in
/-- **`SignedMinorAPBound weightLiouville` holds** (with `C = 21000`, `D = 6`). -/
theorem signedMinorAPBound_liou : SignedMinorAPBound weightLiouville := by
  refine ⟨21000, 6, ?_⟩
  intro N X Y q x θ a₁ a₂ v₁ v₂ hN hNX hXY hq hx hv₁ hc₁ ha₁ hv₂ hc₂ ha₂
  change ‖∑ m ∈ apS X Y q x, ((weightLiouville m : ℝ) : ℂ) * eC (θ * m)‖ ≤ _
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
  have hΛ6 : 1 ≤ Λ ^ 6 := one_le_pow₀ hΛ1
  have hX1 : 1 ≤ X := by omega
  have hYN : Y ≤ N := by omega
  have hYNr : (Y : ℝ) ≤ N := by exact_mod_cast hYN
  have hYqN : Yq ≤ N := by
    rw [hYqdef, div_le_iff₀ hq0]
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  have hfinW : 4 * W ≤ 21000 * (Real.log N + 1) ^ 6 * W := by
    rw [← hℓ, ← hΛ]; nlinarith
  by_cases htriv : N < 2 ^ 20 ∨ N ≤ v₁ ∨ N ≤ v₂
  · refine le_trans (triv_liou θ) (le_trans ?_ hfinW)
    have hcard : ((apS X Y q x).card : ℝ) ≤ Yq + 2 := card_apS_le X Y q x hq
    have hcardY : ((apS X Y q x).card : ℝ) ≤ Y := by
      have : (apS X Y q x).card ≤ Y := by
        unfold apS; exact le_trans (card_filter_le _ _) (by simp)
      exact_mod_cast this
    rcases htriv with h | h | h
    · have := small_N_le h; linarith
    · have hv : (N : ℝ) ≤ v₁ := by exact_mod_cast h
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
  have hRRX : R * R < X := by
    have : 4 * (R * R) < R * R * (R * R) := by
      have h1 : 4 < R * R := by nlinarith
      exact Nat.mul_lt_mul_of_pos_right h1 (by positivity) |>.trans_le (le_of_eq (by ring))
    omega
  have hRRN : R * R ≤ N := by nlinarith
  have hS : ∀ m ∈ apS X Y q x, 1 ≤ m ∧ m ≤ N := by
    intro m hm
    have := mem_Ico.1 (mem_filter.1 hm).1
    omega
  have hV := liou_triangle R (fun m => eC (θ * m)) (apS X Y q x) N hS
  try simp only at hV
  have h0 : ∑ m ∈ apS X Y q x, (((sqLe R * muLe R) m : ℝ) : ℂ) * eC (θ * m) = 0 := by
    refine sum_eq_zero fun m hm => ?_
    have hmX : X ≤ m := (mem_Ico.1 (mem_filter.1 hm).1).1
    rw [sqLe_muLe_eq_zero (show R * R < m by omega)]; simp
  rw [h0, norm_zero, zero_add] at hV
  -- the square term
  have hsq := sq_term_le R N (fun m => eC (θ * m)) (fun n => by simp [eC_norm]) (apS X Y q x) hS
  try simp only at hsq
  have hsqP : (R : ℝ) * (Nat.sqrt N : ℕ) ≤ P := by
    refine le_P_of_pow4 hN1 (by positivity) ?_
    have h1 : R ^ 4 ≤ s ^ 2 := by
      calc R ^ 4 = (R * R) * (R * R) := by ring
        _ ≤ s * s := Nat.mul_le_mul hRR hRR
        _ = s ^ 2 := by ring
    have h2 : (R * s) ^ 4 ≤ N ^ 3 := by
      calc (R * s) ^ 4 = R ^ 4 * s ^ 4 := by ring
        _ ≤ s ^ 2 * s ^ 4 := Nat.mul_le_mul_right _ h1
        _ = (s * s) ^ 3 := by ring
        _ ≤ N ^ 3 := Nat.pow_le_pow_left hss 3
    have : ((R : ℝ) * (s : ℝ)) ^ 4 ≤ (N : ℝ) ^ 3 := by exact_mod_cast h2
    simpa [hs] using this
  -- Type I
  have hT1 := typeI_liou_part (N := N) (X := X) (Y := Y) (q := q) (x := x) (R := R) hX1 hXY hq hx
    hRRN θ a₁ v₁ hv₁ hc₁ ha₁
  -- Type II
  have hΓ : ∀ K : ℕ, R < K → K ≤ N →
      4 * ((K : ℝ) * Hs K ^ 3) ≤ (108 * Λ ^ 3) * ((K : ℝ) * Real.log K ^ 2) := by
    intro K hRK hKN
    have hH := Hs_le_3Λ hN1 (show 2 * K + 1 ≤ 3 * N by omega)
    rw [← hℓ, ← hΛ] at hH
    have hH0 := H1ADivisor.Hs_nonneg K
    have hlog : 1 ≤ Real.log K := by
      have : Real.log 3 ≤ Real.log K :=
        Real.log_le_log (by norm_num) (by exact_mod_cast (show 3 ≤ K by omega))
      linarith [one_lt_log_three]
    have hK0 : (0 : ℝ) ≤ K := by positivity
    have h3 : Hs K ^ 3 ≤ (3 * Λ) ^ 3 := pow_le_pow_left₀ hH0 hH 3
    have hl2 : 1 ≤ Real.log K ^ 2 := by nlinarith
    have : 4 * ((K : ℝ) * Hs K ^ 3) ≤ 4 * ((K : ℝ) * (3 * Λ) ^ 3) := by gcongr
    have e : 4 * ((K : ℝ) * (3 * Λ) ^ 3) = (108 * Λ ^ 3) * (K : ℝ) := by ring
    have hΛ3 : 0 ≤ 108 * Λ ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hl2 (mul_nonneg hΛ3 hK0)]
  have hT3 := typeII_total_liou (R := R) (108 * Λ ^ 3) (by positivity) hΓ hN1 hX1 hNX hXY hq hx
    θ a₂ v₂ hv₂ hc₂ ha₂
  have hT3' := T3_bound (Y := Y) (q := q) hN1 (by omega) hYN hq hv₂ hv2N hR5
  -- numerical facts
  set M₂ := R * R with hM₂def
  set M := R * M₂ with hMdef
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by
    rw [hMdef, hM₂def]; exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega)))
  have hM4 : (M : ℝ) ^ 4 ≤ (N : ℝ) ^ 3 := by
    have : M ^ 4 ≤ N ^ 3 := by
      calc M ^ 4 = (R * R * (R * R)) ^ 3 := by rw [hMdef, hM₂def]; ring
        _ ≤ N ^ 3 := Nat.pow_le_pow_left hR4 3
    exact_mod_cast this
  have hMN : (M : ℝ) ≤ N := by
    have : M ≤ N := by
      have h1 : M ≤ M₂ * M₂ :=
        Nat.mul_le_mul_right _ (by rw [hM₂def]; exact Nat.le_mul_of_pos_left R (by omega))
      exact le_trans h1 hR4
    exact_mod_cast this
  have hM₂M : (M₂ : ℝ) ≤ M := by
    have : M₂ ≤ M := by rw [hMdef]; exact Nat.le_mul_of_pos_left _ (by omega)
    exact_mod_cast this
  have hHv : Hv v₁ ≤ 3 * Λ := by
    have := Hv_le v₁
    have h2 := log3_le N hN1 ((v₁ : ℝ) + 2) (by positivity)
      (by have : (v₁ : ℝ) ≤ N := by exact_mod_cast hv1N.le
          linarith)
    linarith
  have hHv0 : 0 ≤ Hv v₁ := le_trans zero_le_one (one_le_Hv v₁)
  have hHs2 : Hs (2 * M₂) ≤ 3 * Λ := by
    have := Hs_le_3Λ hN1 (show 2 * (2 * M₂) + 1 ≤ 3 * N by nlinarith)
    rw [← hℓ, ← hΛ] at this; exact this
  have hHs1 : Hs M₂ ≤ 3 * Λ := le_trans (Hs_mono (by omega)) hHs2
  have hHsR : Hs R ≤ 3 * Λ := by
    have := Hs_le_3Λ hN1 (show 2 * R + 1 ≤ 3 * N by nlinarith)
    rw [← hℓ, ← hΛ] at this; exact this
  have hHs0 := H1ADivisor.Hs_nonneg (2 * M₂)
  have hHs10 := H1ADivisor.Hs_nonneg M₂
  have hHsR0 := H1ADivisor.Hs_nonneg R
  have hlgM2 : (Nat.log 2 M₂ : ℝ) + 1 ≤ 2 * Λ := by
    have : Nat.log 2 M₂ ≤ Nat.log 2 N := Nat.log_mono_right hRRN
    have : (Nat.log 2 M₂ : ℝ) ≤ Nat.log 2 N := by exact_mod_cast this
    have := natlog_le hN1
    linarith
  have hlgM : (Nat.log 2 M : ℝ) + 1 ≤ 2 * Λ := by
    have hMN' : M ≤ N := by exact_mod_cast hMN
    have : Nat.log 2 M ≤ Nat.log 2 N := Nat.log_mono_right hMN'
    have : (Nat.log 2 M : ℝ) ≤ Nat.log 2 N := by exact_mod_cast this
    have := natlog_le hN1
    linarith
  -- the two factors
  have hQ1 : Yq * (2 * ((Nat.log 2 M₂ : ℝ) + 1) * Hs (2 * M₂) ^ 3) + 3 * (R * ((M₂ : ℕ) * Hs M₂ ^ 3)) ≤
      108 * Λ ^ 4 * (Yq + M) := by
    have a1 : Hs (2 * M₂) ^ 3 ≤ (3 * Λ) ^ 3 := pow_le_pow_left₀ hHs0 hHs2 3
    have a2 : Hs M₂ ^ 3 ≤ (3 * Λ) ^ 3 := pow_le_pow_left₀ hHs10 hHs1 3
    have a3 : 2 * ((Nat.log 2 M₂ : ℝ) + 1) * Hs (2 * M₂) ^ 3 ≤ 2 * (2 * Λ) * (3 * Λ) ^ 3 :=
      mul_le_mul (by linarith) a1 (by positivity) (by positivity)
    have a4 : Yq * (2 * ((Nat.log 2 M₂ : ℝ) + 1) * Hs (2 * M₂) ^ 3) ≤ Yq * (108 * Λ ^ 4) := by
      refine mul_le_mul_of_nonneg_left (le_trans a3 (le_of_eq (by ring))) hYq0
    have eM : (R : ℝ) * (M₂ : ℕ) = M := by rw [hMdef]; push_cast; ring
    have a5 : 3 * ((R : ℝ) * ((M₂ : ℕ) * Hs M₂ ^ 3)) ≤ (M : ℝ) * (108 * Λ ^ 4) := by
      have : 3 * Hs M₂ ^ 3 ≤ 108 * Λ ^ 4 := by
        have h3 : Λ ^ 3 ≤ Λ ^ 4 := pow_le_pow_right₀ hΛ1 (by norm_num)
        have h4 : 0 ≤ Λ ^ 4 := by positivity
        calc 3 * Hs M₂ ^ 3 ≤ 3 * (3 * Λ) ^ 3 := by linarith [a2]
          _ = 81 * Λ ^ 3 := by ring
          _ ≤ 108 * Λ ^ 4 := by linarith
      have e : 3 * ((R : ℝ) * ((M₂ : ℕ) * Hs M₂ ^ 3)) = (M : ℝ) * (3 * Hs M₂ ^ 3) := by
        rw [← eM]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left this (by positivity)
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
    have hv1r : (v₁ : ℝ) ≤ N := by exact_mod_cast hv1N.le
    have hM0 : (0 : ℝ) ≤ M := by positivity
    have hN4 : ∀ z : ℝ, 0 ≤ z → z ≤ N → z ^ 4 ≤ (N : ℝ) ^ 4 := fun z hz h => pow_le_pow_left₀ hz h 4
    have k1 : Yq * M ≤ P ^ 2 := le_P2_of_pow4 hN1 (by positivity) (by
      have : (Yq * M) ^ 4 = Yq ^ 4 * (M : ℝ) ^ 4 := by ring
      rw [this]
      calc Yq ^ 4 * (M : ℝ) ^ 4 ≤ (N : ℝ) ^ 4 * (N : ℝ) ^ 3 :=
            mul_le_mul (hN4 _ hYq0 hYqN) hM4 (by positivity) (by positivity)
        _ = (N : ℝ) ^ 7 := by ring)
    have k2 : (M : ℝ) * v₁ ≤ P ^ 2 := le_P2_of_pow4 hN1 (by positivity) (by
      have : ((M : ℝ) * v₁) ^ 4 = (M : ℝ) ^ 4 * (v₁ : ℝ) ^ 4 := by ring
      rw [this]
      calc (M : ℝ) ^ 4 * (v₁ : ℝ) ^ 4 ≤ (N : ℝ) ^ 3 * (N : ℝ) ^ 4 :=
            mul_le_mul hM4 (hN4 _ hv10.le hv1r) (by positivity) (by positivity)
        _ = (N : ℝ) ^ 7 := by ring)
    have k3 : Yq * (M / v₁) ≤ P ^ 2 := by
      have : (M : ℝ) / v₁ ≤ M := div_le_self hM0 (by exact_mod_cast (show 1 ≤ v₁ by omega))
      exact le_trans (mul_le_mul_of_nonneg_left this hYq0) k1
    have k4 : (M : ℝ) * M ≤ P ^ 2 := le_P2_of_pow4 hN1 (by positivity) (by
      have : ((M : ℝ) * M) ^ 4 = (M : ℝ) ^ 4 * (M : ℝ) ^ 4 := by ring
      rw [this]
      calc (M : ℝ) ^ 4 * (M : ℝ) ^ 4 ≤ (N : ℝ) ^ 3 * (N : ℝ) ^ 4 :=
            mul_le_mul hM4 (hN4 _ hM0 hMN) (by positivity) (by positivity)
        _ = (N : ℝ) ^ 7 := by ring)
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
  have hTI : 2 * (Hs R + 1) * Real.sqrt ((Yq * (2 * ((Nat.log 2 M₂ : ℝ) + 1) *
          Hs (2 * M₂) ^ 3) + 3 * (R * ((M₂ : ℕ) * Hs M₂ ^ 3))) *
        (((Nat.log 2 M : ℝ) + 1) * (24 * Yq / v₁ + 4 * v₁ * Hv v₁ + 6) +
          112 * Hv v₁ * (M : ℕ))) ≤ 4080 * Λ ^ 4 * W := by
    have hsq : Real.sqrt ((Yq * (2 * ((Nat.log 2 M₂ : ℝ) + 1) *
          Hs (2 * M₂) ^ 3) + 3 * (R * ((M₂ : ℕ) * Hs M₂ ^ 3))) *
        (((Nat.log 2 M : ℝ) + 1) * (24 * Yq / v₁ + 4 * v₁ * Hv v₁ + 6) +
          112 * Hv v₁ * (M : ℕ))) ≤ 510 * Λ ^ 3 * W := by
      rw [Real.sqrt_le_left (by positivity)]
      calc _ ≤ (108 * Λ ^ 4 * (Yq + M)) * (400 * Λ ^ 2 * (Yq / v₁ + v₁ + M + 1)) :=
            mul_le_mul hQ1 hS1 (by have := one_le_Hv v₁; positivity) (by positivity)
        _ = 43200 * Λ ^ 6 * ((Yq + M) * (Yq / v₁ + v₁ + M + 1)) := by ring
        _ ≤ 43200 * Λ ^ 6 * (6 * W ^ 2) := mul_le_mul_of_nonneg_left hprod (by positivity)
        _ ≤ (510 * Λ ^ 3 * W) ^ 2 := by nlinarith [pow_nonneg (le_trans zero_le_one hΛ1) 6, sq_nonneg W]
    have h4 : 2 * (Hs R + 1) ≤ 8 * Λ := by linarith
    have hsq0 := Real.sqrt_nonneg ((Yq * (2 * ((Nat.log 2 M₂ : ℝ) + 1) *
          Hs (2 * M₂) ^ 3) + 3 * (R * ((M₂ : ℕ) * Hs M₂ ^ 3))) *
        (((Nat.log 2 M : ℝ) + 1) * (24 * Yq / v₁ + 4 * v₁ * Hv v₁ + 6) +
          112 * Hv v₁ * (M : ℕ)))
    calc _ ≤ (8 * Λ) * (510 * Λ ^ 3 * W) := mul_le_mul h4 hsq hsq0 (by positivity)
      _ = 4080 * Λ ^ 4 * W := by ring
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
  have hG : Real.sqrt (108 * Λ ^ 3) ≤ 11 * Λ ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    have h3 : Λ ^ 3 ≤ Λ ^ 4 := pow_le_pow_right₀ hΛ1 (by norm_num)
    nlinarith
  have hII : Real.sqrt (108 * Λ ^ 3) *
      ∑ j ∈ range (Nat.log 2 N + 1),
        (if R < 2 * 2 ^ j ∧ R < N / 2 ^ j then
          Real.sqrt (((N / 2 ^ j : ℕ) : ℝ) * Real.log ((N / 2 ^ j : ℕ) : ℝ) ^ 2 *
            (((2 * 2 ^ j : ℕ) : ℝ) * Hs (2 * 2 ^ j) ^ 3) * bracketII N Y q (2 ^ j) v₂)
        else 0) ≤ 16038 * Λ ^ 6 * W := by
    have hsum0 : 0 ≤ ∑ j ∈ range (Nat.log 2 N + 1),
        (if R < 2 * 2 ^ j ∧ R < N / 2 ^ j then
          Real.sqrt (((N / 2 ^ j : ℕ) : ℝ) * Real.log ((N / 2 ^ j : ℕ) : ℝ) ^ 2 *
            (((2 * 2 ^ j : ℕ) : ℝ) * Hs (2 * 2 ^ j) ^ 3) * bracketII N Y q (2 ^ j) v₂)
        else 0) := sum_nonneg fun j _ => by split_ifs <;> positivity
    calc _ ≤ (11 * Λ ^ 2) * (1458 * Λ ^ 4 * W) :=
          mul_le_mul hG (le_trans hT3' hT3f) hsum0 (by positivity)
      _ = 16038 * Λ ^ 6 * W := by ring
  have hfin : ‖∑ m ∈ apS X Y q x, ((weightLiouville m : ℝ) : ℂ) * eC (θ * m)‖ ≤
      P + 4080 * Λ ^ 4 * W + 16038 * Λ ^ 6 * W := by
    refine le_trans hV ?_
    gcongr
    · exact le_trans hsq hsqP
    · exact le_trans hT1 hTI
    · exact le_trans hT3 hII
  refine le_trans hfin ?_
  have h4 : Λ ^ 4 ≤ Λ ^ 6 := pow_le_pow_right₀ hΛ1 (by norm_num)
  have hPW : P ≤ W := by rw [hW]; linarith
  nlinarith [mul_le_mul_of_nonneg_right h4 hW0, mul_le_mul_of_nonneg_right hΛ6 hW0]

/-- **`SignedLetterReduction weightLiouville`, proved.** -/
theorem signedLetterReduction_liou : SignedLetterReduction weightLiouville :=
  signedLetterReduction_liou_of_minor signedMinorAPBound_liou

/-- The signed gap node for `λ` from the published inputs alone. -/
theorem signedGapNode_liou (hin : GapLetter.Inputs) : signedGapNode weightLiouville :=
  signedLetterReduction_liou (signedBoxBound_liou hin)

end

end SignedE

#print axioms SignedE.signedMinorAPBound_liou
#print axioms SignedE.signedLetterReduction_liou
#print axioms SignedE.signedGapNode_liou
