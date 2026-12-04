import DigitSums.D8TheoremRpoly12

/-!
# D8 §4: Theorem R^poly — the parameter choice and the assembly (work package D8-R10)

Paper: `notes/round4-2026-11-25/papers-staging/D8-central-without-note/central_without_the_note.tex`,
Section `sec:few`, proof of Theorem `thm:wg14-poly`.

The parameters (for `A ≥ 1`, `L` large, `n` with `L` digits, `T = T(n) ≤ L^κ`, `‖2α‖ < 2η`):
`N = n - 1`, `w = exp((log N)^{1/10})`, `s = (A+2) log L + 10`, `B = ⌈L^{1/5}⌉`, `k* = ⌊L/2⌋`,
`K = ⌈C_K (3(T+1) + A + 6) log L + (A+4) log L / log 2⌉ + 1` with `C_K = 8π²e/(c₁ log 2)`.
(The paper: `B = ⌈log₂(w D₁)⌉`, `k* = ⌈L/2⌉`, `K = ⌈max(8π²eη²L, (A+2) log₂ L)⌉`.)

* `small_pointwise`: the bound `|S(α) - M(α)| ≤ (K₁+6) 2^L L^{-A-1}` at one `L`, from
  `D8TheoremRpoly11.smallFreq_explicit` and the pieces of `D8TheoremRpoly12`, given the finitely
  many "large `L`" inequalities (instances of `D8TheoremRpoly12.master`).
* `smallFreqBound_of`: `SmallFreqBound2 (min(c₂/20, 1/4)) c₁ (K₁+6)`.
* `smallFreqStep2_of`: `LandauPageComplex → NoRealZeroSmallConductor → SmallFreqStep2`.
* **`thmRpoly_of_published`**: `P1 → P5 → P6 → FL → P7 → NoRealZeroSmallConductor →
  LandauPageComplex → ∃ κ > 0, TheoremRpoly κ ∧ ThmRpoly κ` (and `thmRpoly_of_published'`, the
  form `∃ κ > 0, ThmRpoly κ`).

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

set_option autoImplicit false

namespace DigitSums.D8TheoremRpoly13

open Finset Real DigitSums
open DigitSums.D8TheoremRpoly12 (master piece1 piece2 pieceE2)

/-! ## Small helpers -/

lemma nat_div_ge (p q : ℕ) (hq : 0 < q) : (p : ℝ) / q - 1 ≤ ((p / q : ℕ) : ℝ) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : p < q * (p / q + 1) := by
    have := Nat.lt_mul_div_succ p hq; linarith [Nat.mul_succ q (p / q)]
  have h2 : (p : ℝ) < q * ((p / q : ℕ) + 1) := by exact_mod_cast h1
  rw [sub_le_iff_le_add, div_le_iff₀ hqr]; linarith

lemma nat_sub_ge (p m : ℕ) : (p : ℝ) - m ≤ ((p - m : ℕ) : ℝ) := by
  rcases le_total m p with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h]; simp; exact_mod_cast h

lemma log_two_gt : (0.69 : ℝ) < Real.log 2 := by
  have := Real.log_two_gt_d9; linarith

/-! ## Real-number lemmas for the parameter choice -/

lemma log_le_rpow_of {y a : ℝ} (hy1 : 1 ≤ y) (hm : 1 * (1 + Real.log y) ^ 2 * y ^ (0 : ℝ) ≤ 1 * y ^ a) :
    Real.log y ≤ y ^ a := by
  have h0 := Real.log_nonneg hy1
  simp only [Real.rpow_zero, mul_one, one_mul] at hm
  nlinarith

lemma wrange_of {c₂ : ℝ} (hc₂ : 0 < c₂) {N : ℕ} (hN3 : 3 ≤ N) (hy1 : 1 ≤ Real.log N)
    (hly : Real.log (Real.log N) ≤ Real.log N ^ (c₂ / 10)) :
    D8TheoremRpoly5.WRange c₂ N (Real.exp (Real.log N ^ ((1 : ℝ) / 10))) := by
  refine ⟨hN3, ?_, le_rfl⟩
  have hlogy0 : 0 ≤ Real.log (Real.log N) := Real.log_nonneg hy1
  have h1 := Real.rpow_le_rpow hlogy0 hly (by positivity : (0 : ℝ) ≤ 1 / c₂)
  rw [← Real.rpow_mul (by linarith), show c₂ / 10 * (1 / c₂) = 1 / 10 by field_simp] at h1
  exact Real.exp_le_exp.2 h1

lemma K_upper {Ck A lam P T : ℝ} (hCk : 0 ≤ Ck) (hA : 0 ≤ A) (hlam : 0 ≤ lam) (hP1 : 1 ≤ P)
    (hT0 : 0 ≤ T) (hTP : T ≤ P) {l2 : ℝ} (hl2 : 0.69 < l2) {K : ℕ}
    (hK : (K : ℝ) ≤ Ck * ((3 * (T + 1) + A + 6) * lam) + (A + 4) * lam / l2 + 2) :
    (K : ℝ) ≤ (Ck * (A + 12) + (A + 4) / l2 + 2) * P * (1 + lam) := by
  have hl2' : 0 < l2 := by linarith
  have hZP : (3 * (T + 1) + A + 6) * lam ≤ (A + 12) * P * (1 + lam) := by
    have : 3 * (T + 1) + A + 6 ≤ (A + 12) * P := by
      nlinarith [mul_le_mul_of_nonneg_left hP1 hA]
    nlinarith
  have e1 : (A + 4) * lam / l2 ≤ (A + 4) / l2 * (P * (1 + lam)) := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hl2'.le
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    nlinarith
  have e2 : Ck * ((3 * (T + 1) + A + 6) * lam) ≤ Ck * ((A + 12) * P * (1 + lam)) :=
    mul_le_mul_of_nonneg_left hZP hCk
  have e3 : (2 : ℝ) ≤ 2 * (P * (1 + lam)) := by nlinarith
  nlinarith

lemma X_half {δ x c₁ T A lam Ck : ℝ} (hx0 : 0 < x) (hc₁ : 0 < c₁) {l2 : ℝ} (hl2 : 0 < l2)
    (hCk : Ck = 8 * Real.pi ^ 2 * Real.exp 1 / (c₁ * l2))
    (hδ2 : δ ^ 2 ≤ (3 * (T + 1) + A + 6) * lam / (c₁ * x * l2)) {K : ℕ} (hK1 : 1 ≤ K)
    (hK : Ck * ((3 * (T + 1) + A + 6) * lam) ≤ K) :
    4 * Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * x / K ≤ 1 / 2 := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK1
  rw [div_le_iff₀ hKr]
  have h1 : 4 * Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * x ≤
      Ck / 2 * ((3 * (T + 1) + A + 6) * lam) := by
    rw [hCk]
    calc 4 * Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * x
        ≤ 4 * Real.pi ^ 2 * Real.exp 1 * ((3 * (T + 1) + A + 6) * lam / (c₁ * x * l2)) * x := by
          gcongr
      _ = 8 * Real.pi ^ 2 * Real.exp 1 / (c₁ * l2) / 2 * ((3 * (T + 1) + A + 6) * lam) := by
          field_simp; ring
  linarith

lemma phi1_le {lam P Tr K CK' C₆ A x : ℝ} (hlam : 0 ≤ lam) (hP1 : 1 ≤ P) (hTr0 : 0 ≤ Tr)
    (hTr : Tr ≤ P) (hK1 : 1 ≤ K) (hKP : K ≤ CK' * P * (1 + lam)) (hCK' : 0 ≤ CK')
    (hC₆ : 1 ≤ C₆) (hA : 0 ≤ A) (hx1 : 1 ≤ x) (hlamx : lam = Real.log x) :
    1 / 4 * Real.log 2 + 2 * (Tr + 1) * lam + Real.log (2 * K) + 2 * K * Real.log (40 * x ^ 2) +
      Real.log C₆ + (A + 1) * lam ≤
      (100 * (CK' + 1) + Real.log C₆ + A + 10) * (1 + lam) ^ 2 * P := by
  have hlC6 : 0 ≤ Real.log C₆ := Real.log_nonneg hC₆
  have hl2le : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hl2K : Real.log (2 * K) ≤ 2 * K := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * K by positivity); linarith
  have hl40 : Real.log (40 * x ^ 2) ≤ 40 * (1 + lam) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, ← hlamx]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 40 by norm_num)
    push_cast; linarith
  have hl0 : 0 ≤ Real.log (40 * x ^ 2) := Real.log_nonneg (by nlinarith)
  set U := P * (1 + lam) ^ 2 with hU
  have hU1 : 1 ≤ U := by nlinarith
  have hPU : P * (1 + lam) ≤ U := by nlinarith
  have hKU : K ≤ CK' * U := by nlinarith
  have t2 : 2 * (Tr + 1) * lam ≤ 4 * U := by nlinarith
  have t4 : 2 * K * Real.log (40 * x ^ 2) ≤ 80 * CK' * U := by
    have h1 : 2 * K * Real.log (40 * x ^ 2) ≤ 2 * (CK' * P * (1 + lam)) * (40 * (1 + lam)) :=
      mul_le_mul (by linarith) hl40 hl0 (by positivity)
    nlinarith
  have t5 : Real.log C₆ ≤ Real.log C₆ * U := by nlinarith
  have hlamU : lam ≤ U := by rw [hU]; nlinarith [sq_nonneg lam]
  have t6 : (A + 1) * lam ≤ (A + 1) * U := mul_le_mul_of_nonneg_left hlamU (by linarith)
  have e : (100 * (CK' + 1) + Real.log C₆ + A + 10) * (1 + lam) ^ 2 * P =
      (100 * (CK' + 1) + Real.log C₆ + A + 10) * U := by rw [hU]; ring
  rw [e]
  nlinarith

lemma E_lower {x Q5 Q4 : ℝ} {L kstar B Tb : ℕ} (hxL : x = L) (hx16 : 16 ≤ x)
    (hk : L ≤ 2 * kstar + 1) (hB0 : 0 < B) (hBup : (B : ℝ) ≤ 2 * Q5) (hQ5 : Q5 = x ^ ((1 : ℝ) / 5))
    (hQ51 : 1 ≤ Q5) (hTb : (Tb : ℝ) ≤ Q4 + 1) :
    x ^ ((4 : ℝ) / 5) / 4 - 4 - Q4 ≤ (((kstar - 1 - B) / B - Tb : ℕ) : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB0
  have hkr : x / 2 - 1 / 2 ≤ (kstar : ℝ) := by
    have : (L : ℝ) ≤ 2 * kstar + 1 := by exact_mod_cast hk
    rw [hxL]; linarith
  have e1 := nat_sub_ge ((kstar - 1 - B) / B) Tb
  have e2 := nat_div_ge (kstar - 1 - B) B hB0
  have e3 : (kstar : ℝ) - 1 - B ≤ ((kstar - 1 - B : ℕ) : ℝ) := by
    have h1 := nat_sub_ge (kstar - 1) B
    have h2 := nat_sub_ge kstar 1
    push_cast at h1 h2; linarith
  have e4 : ((kstar : ℝ) - 1 - B) / B ≤ ((kstar - 1 - B : ℕ) : ℝ) / B :=
    div_le_div_of_nonneg_right e3 hBr.le
  have e5 : (x - 3) / (4 * Q5) - 1 ≤ ((kstar : ℝ) - 1 - B) / B := by
    have hx3 : 0 ≤ x - 3 := by linarith
    have h1 : (x - 3) / (2 * B) - 1 ≤ ((kstar : ℝ) - 1 - B) / B := by
      rw [show ((kstar : ℝ) - 1 - B) / B = ((kstar : ℝ) - 1) / B - 1 by field_simp]
      have : (x - 3) / (2 * B) ≤ ((kstar : ℝ) - 1) / B := by
        rw [div_le_div_iff₀ (by positivity) hBr]; nlinarith
      linarith
    have h2 : (x - 3) / (4 * Q5) ≤ (x - 3) / (2 * B) :=
      div_le_div_of_nonneg_left hx3 (by positivity) (by linarith)
    linarith
  have e6 : x ^ ((4 : ℝ) / 5) / 4 - 3 / 4 ≤ (x - 3) / (4 * Q5) := by
    have hQ5x' : x / Q5 = x ^ ((4 : ℝ) / 5) := by
      rw [hQ5, div_eq_iff (by positivity), ← Real.rpow_add hx0]; norm_num
    have hQ50 : 0 < Q5 := by linarith
    have : (x - 3) / (4 * Q5) = x / Q5 / 4 - 3 / (4 * Q5) := by field_simp
    rw [this, hQ5x']
    have : 3 / (4 * Q5) ≤ 3 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  linarith

lemma poly_bound {A lam Q : ℝ} (hA : 0 ≤ A) (hlam : 0 ≤ lam) (hQ1 : 1 ≤ Q) (c₀ : ℝ) (hc₀ : 0 ≤ c₀) :
    c₀ + (A + 2) * lam + ((A + 2) * lam + 11) * Q ≤ (2 * A + 13 + c₀) * ((1 + lam) ^ 2 * Q) := by
  set U := (1 + lam) ^ 2 with hU
  have hU1 : 1 ≤ U := by rw [hU]; nlinarith
  have hlamU : lam ≤ U := by rw [hU]; nlinarith
  have hUQ1 : 1 ≤ U * Q := one_le_mul_of_one_le_of_one_le hU1 hQ1
  have hUUQ : U ≤ U * Q := le_mul_of_one_le_right (by linarith) hQ1
  have hQUQ : Q ≤ U * Q := le_mul_of_one_le_left (by linarith) hU1
  have a1 : c₀ ≤ c₀ * (U * Q) := le_mul_of_one_le_right hc₀ hUQ1
  have a2 : (A + 2) * lam ≤ (A + 2) * (U * Q) :=
    mul_le_mul_of_nonneg_left (hlamU.trans hUUQ) (by linarith)
  have a3 : (A + 2) * lam * Q ≤ (A + 2) * (U * Q) := by
    have : lam * Q ≤ U * Q := mul_le_mul_of_nonneg_right hlamU (by linarith)
    nlinarith
  have a4 : 11 * Q ≤ 11 * (U * Q) := by linarith
  nlinarith

lemma h5a_of {A lam Q s x ℓ : ℝ} (hA : 0 ≤ A) (hlam : 0 ≤ lam) (hQ1 : 1 ≤ Q)
    (hs : s = (A + 2) * lam + 10) (hℓ0 : 0 ≤ ℓ) (hℓQ : ℓ ≤ Q)
    (hm2 : (2 * A + 26) * (1 + lam) ^ 2 * Q ≤ 0.34 * x) :
    Real.log 12 + (A + 2) * lam + (s + 1) * ℓ ≤ x / 2 * Real.log 2 := by
  have hl12 : Real.log 12 ≤ 11 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 12 by norm_num); linarith
  have hl2 := log_two_gt
  have h1 : (s + 1) * ℓ ≤ ((A + 2) * lam + 11) * Q := by
    rw [hs]; exact mul_le_mul (by linarith) hℓQ hℓ0 (by positivity)
  have h2 := poly_bound hA hlam hQ1 11 (by norm_num)
  have hx0 : 0 ≤ x := by
    have : 0 ≤ (2 * A + 26) * (1 + lam) ^ 2 * Q := by positivity
    linarith
  have h3 : 0.34 * x ≤ x / 2 * Real.log 2 := by nlinarith
  have e : (2 * A + 13 + 11) * ((1 + lam) ^ 2 * Q) ≤ (2 * A + 26) * (1 + lam) ^ 2 * Q := by
    have : 0 ≤ (1 + lam) ^ 2 * Q := by positivity
    nlinarith
  linarith

lemma h5b_of {A lam Q Q4 s x ℓ Tb : ℝ} (hA : 0 ≤ A) (hlam : 0 ≤ lam) (hQ1 : 1 ≤ Q)
    (hQQ4 : Q ≤ Q4) (hs : s = (A + 2) * lam + 10) (hℓ0 : 0 ≤ ℓ) (hℓQ : ℓ ≤ Q) (hTb0 : 0 ≤ Tb)
    (hTb : Tb ≤ Q4 + 1) (hm4 : (2 * A + 26) * (1 + lam) ^ 2 * Q4 ≤ 0.045 * x ^ ((4 : ℝ) / 5)) :
    Real.log 8 + (A + 3) * lam + (s + 1) * ℓ + Tb * Real.log 2 -
      0.18 * (x ^ ((4 : ℝ) / 5) / 4 - 4 - Q4) ≤ 0 := by
  have hl8 : Real.log 8 ≤ 7 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num); linarith
  have hl2le : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hl20 : 0 ≤ Real.log 2 := by have := log_two_gt; linarith
  have h1 : (s + 1) * ℓ ≤ ((A + 2) * lam + 11) * Q4 := by
    rw [hs]; exact mul_le_mul (by linarith) (hℓQ.trans hQQ4) hℓ0 (by positivity)
  have hTbl : Tb * Real.log 2 ≤ Q4 + 1 := by nlinarith
  have hQ41 : 1 ≤ Q4 := hQ1.trans hQQ4
  -- `9 + (A+3) lam + ((A+2) lam + 11) Q4 + 1.18 Q4 ≤ (2A+26)(1+lam)² Q4`
  have h2 := poly_bound hA hlam hQ41 11 (by norm_num)
  set U := (1 + lam) ^ 2 with hU
  have hU1 : 1 ≤ U := by rw [hU]; nlinarith
  have hlamU : lam ≤ U := by rw [hU]; nlinarith
  have hUQ : 1 ≤ U * Q4 := one_le_mul_of_one_le_of_one_le hU1 hQ41
  have hlamUQ : lam ≤ U * Q4 := hlamU.trans (le_mul_of_one_le_right (by linarith) hQ41)
  have hQUQ : Q4 ≤ U * Q4 := le_mul_of_one_le_left (by linarith) hU1
  have e : (2 * A + 26) * U * Q4 = (2 * A + 24) * (U * Q4) + 2 * (U * Q4) := by ring
  nlinarith

lemma hB_of {A lam Q Q5 s ℓ : ℝ} {B : ℕ} (hA : 0 ≤ A) (hlam : 0 ≤ lam) (hQ1 : 1 ≤ Q)
    (hs : s = (A + 2) * lam + 10) (hℓ0 : 0 ≤ ℓ) (hℓQ : ℓ ≤ Q)
    (hm3 : (A + 13) * (1 + lam) ^ 2 * Q ≤ 0.69 * Q5) (hB : Q5 ≤ B) (hQ50 : 0 ≤ Q5) :
    (s + 1) * ℓ ≤ B * Real.log 2 := by
  have hl2 := log_two_gt
  have h1 : (s + 1) * ℓ ≤ ((A + 2) * lam + 11) * Q := by
    rw [hs]; exact mul_le_mul (by linarith) hℓQ hℓ0 (by positivity)
  have hU : (A + 2) * lam + 11 ≤ (A + 13) * (1 + lam) ^ 2 := by
    have h1 : 1 + lam ≤ (1 + lam) ^ 2 := by nlinarith
    have h2 : (A + 2) * lam + 11 ≤ (A + 13) * (1 + lam) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ A + 13 by linarith)]
  have h2 : ((A + 2) * lam + 11) * Q ≤ (A + 13) * (1 + lam) ^ 2 * Q :=
    mul_le_mul_of_nonneg_right hU (by linarith)
  have hB0 : (0 : ℝ) ≤ B := by positivity
  have h3 : 0.69 * Q5 ≤ B * Real.log 2 := by nlinarith
  linarith

/-! ## The pointwise bound at one `L` -/

open DigitSums.D8TheoremRpoly2 (SmallFreqBound2 SmallFreqStep2)
open DigitSums.D8Coverage (InRange Ttot)

lemma Tb_le_Ttot (n L : ℕ) : DigitSums.D8TheoremRpoly7.Tb n L ≤ Ttot n L + 1 := by
  have hsub : (range L).filter (fun j : ℕ => bit n (j + 1) ≠ bit n j) ⊆
      insert (L - 1 : ℕ) ((range L).filter (fun j : ℕ => (0 : ℝ) ≤ (j : ℝ) ∧ (j : ℝ) + 1 < L ∧
        bit n j ≠ bit n (j + 1))) := by
    intro j hj
    rw [mem_filter, mem_range] at hj
    by_cases hjL : j = L - 1
    · rw [hjL]; exact mem_insert_self _ _
    · refine mem_insert_of_mem (mem_filter.2 ⟨mem_range.2 hj.1, by positivity, ?_, Ne.symm hj.2⟩)
      have : j + 1 < L := by omega
      exact_mod_cast this
  have h1 := (card_le_card hsub).trans (card_insert_le _ _)
  unfold DigitSums.D8TheoremRpoly7.Tb Ttot D8Coverage.Tj
  push_cast at h1 ⊢; exact h1

-- The proof is long (many parameters); it needs more than the default heartbeat budget.
set_option maxHeartbeats 4000000 in
theorem small_pointwise {c₁ K₁ c₂ C₆ C₇ A : ℝ} (hc₁ : 0 < c₁) (hK₁ : 1 ≤ K₁) (hc₂ : 0 < c₂)
    (hC₆ : 1 ≤ C₆) (h6 : D8TheoremRpoly.P6K c₂ C₆) (hC₇ : 0 ≤ C₇) (hFL : D8TheoremRpoly.FLK C₇)
    (h5 : D1Main.P5) (hLP : D8TheoremRpoly10.LandauPageComplex)
    (hNR : D8TheoremRpoly3.NoRealZeroSmallConductor) (hA : 1 ≤ A) {w₀ : ℝ}
    (hw₀ : ∀ w : ℝ, w₀ ≤ w →
      (D8TheoremRpoly.Wof w : ℝ) / (Nat.totient (D8TheoremRpoly.Wof w) : ℝ) ≤ 2 * Real.log w)
    {L n : ℕ} (hL16 : 16 ≤ L) (hn : InRange n L)
    (hT : (Ttot n L : ℝ) ≤ (L : ℝ) ^ (min (c₂ / 20) (1 / 4))) {α : ℝ}
    (hα : dnorm (2 * α) < 2 * D8TheoremRpoly.etaR c₁ A L (Ttot n L + 1))
    (hη : D8TheoremRpoly.etaR c₁ A L (Ttot n L + 1) ≤ 1 / 40)
    (hM1 : (100 * (8 * Real.pi ^ 2 * Real.exp 1 / (c₁ * Real.log 2) * (A + 12) + (A + 4) /
      Real.log 2 + 2 + 1) + Real.log C₆ + A + 10) * (1 + Real.log L) ^ 2 * (L : ℝ) ^ (c₂ / 10 / 2) ≤
      (4 : ℝ) ^ (-(c₂ / 10)) * (L : ℝ) ^ (c₂ / 10))
    (hM2 : (2 * A + 26) * (1 + Real.log L) ^ 2 * (L : ℝ) ^ ((1 : ℝ) / 10) ≤ 0.34 * (L : ℝ) ^ (1 : ℝ))
    (hM3 : (A + 13) * (1 + Real.log L) ^ 2 * (L : ℝ) ^ ((1 : ℝ) / 10) ≤
      0.69 * (L : ℝ) ^ ((1 : ℝ) / 5))
    (hM4 : (2 * A + 26) * (1 + Real.log L) ^ 2 * (L : ℝ) ^ ((1 : ℝ) / 4) ≤
      0.045 * (L : ℝ) ^ ((4 : ℝ) / 5))
    (hM6 : ∀ y : ℝ, (L : ℝ) / 4 ≤ y → 1 * (1 + Real.log y) ^ 2 * y ^ (0 : ℝ) ≤ 1 * y ^ (c₂ / 10))
    (hYw : 4 * Real.log (max 2 w₀) ^ 10 ≤ L) (hC7 : 6 * C₇ ≤ L) :
    ‖DigitSums.Sn n α - D5EveryGRH.Sodd n α‖ ≤ (K₁ + 6) * 2 ^ L * (L : ℝ) ^ (-A - 1) := by
  have hA0 : 0 ≤ A := by linarith
  set κ := min (c₂ / 20) (1 / 4) with hκ
  set a := c₂ / 10 with ha
  have ha0 : 0 < a := by positivity
  have hκa : κ ≤ a / 2 := le_trans (min_le_left _ _) (by rw [ha]; linarith)
  have hκ4 : κ ≤ 1 / 4 := min_le_right _ _
  have hl2 := log_two_gt
  have hx16 : (16 : ℝ) ≤ L := by exact_mod_cast hL16
  set x : ℝ := (L : ℝ) with hxdef
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  set lam := Real.log x with hlam
  have hlam0 : 0 ≤ lam := Real.log_nonneg hx1
  set T := Ttot n L with hTdef
  have hT' : (D8Analytic5.Tr n 0 L : ℝ) ≤ T := by exact_mod_cast D8TheoremRpoly2.Tr_le_Ttot n L
  have hPa : x ^ κ ≤ x ^ (a / 2) := Real.rpow_le_rpow_of_exponent_le hx1 hκa
  have hP4 : x ^ κ ≤ x ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le hx1 hκ4
  set P := x ^ (a / 2) with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow hx1 (by positivity)
  have hTP : (T : ℝ) ≤ P := le_trans hT hPa
  -- `n`, `N = n - 1`, `y = log N`
  obtain ⟨hn1, hn2⟩ := hn
  have hnL : 2 ^ 15 ≤ n := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hn1
  set N := n - 1 with hN
  have hN3 : 3 ≤ N := by omega
  have hNlow : ((2 : ℝ) ^ (L - 2)) ≤ N := by
    have : 2 ^ (L - 2) ≤ N := by
      have h2 : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := by rw [← pow_succ']; congr 1; omega
      have : 1 ≤ 2 ^ (L - 2) := Nat.one_le_two_pow
      omega
    exact_mod_cast this
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set y := Real.log N with hy
  have hylow : x / 4 ≤ y := by
    have h1 : Real.log ((2 : ℝ) ^ (L - 2)) ≤ y := Real.log_le_log (by positivity) hNlow
    rw [Real.log_pow] at h1
    have e : ((L - 2 : ℕ) : ℝ) = x - 2 := by rw [hxdef]; push_cast [show 2 ≤ L by omega]; ring
    rw [e] at h1
    nlinarith
  have hyup : y ≤ x := by
    have h1 : (N : ℝ) < 2 ^ L := by exact_mod_cast (by omega : N < 2 ^ L)
    have h2 : y < Real.log ((2 : ℝ) ^ L) := Real.log_lt_log hN0 h1
    rw [Real.log_pow] at h2
    have : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    nlinarith
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  -- `ℓ`, `w`
  set ℓ := y ^ ((1 : ℝ) / 10) with hℓ
  set w := Real.exp ℓ with hw
  have hlogw : Real.log w = ℓ := Real.log_exp ℓ
  set Q := x ^ ((1 : ℝ) / 10) with hQ
  have hℓup : ℓ ≤ Q := Real.rpow_le_rpow hy0.le hyup (by norm_num)
  have hQ1 : 1 ≤ Q := Real.one_le_rpow hx1 (by norm_num)
  have hQx : Q ≤ x := by
    calc Q ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x
  have hℓ0 : 0 ≤ ℓ := by positivity
  set Yw := Real.log (max 2 w₀) with hYwdef
  have hYw0 : 0 ≤ Yw := Real.log_nonneg (le_trans (by norm_num) (le_max_left _ _))
  have hℓlow : Yw ≤ ℓ := by
    have h1 : Yw ^ 10 ≤ y := by linarith
    have := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hYw0, show ((10 : ℕ) : ℝ) * (1 / 10) = 1 by norm_num,
      Real.rpow_one] at this
  have hwmax : max 2 w₀ ≤ w := by
    rw [hw, ← Real.exp_log (lt_of_lt_of_le (by norm_num) (le_max_left 2 w₀))]
    exact Real.exp_le_exp.2 hℓlow
  have hw2 : 2 ≤ w := le_trans (le_max_left _ _) hwmax
  have hww₀ : w₀ ≤ w := le_trans (le_max_right _ _) hwmax
  have hR : 2 / D8TheoremRpoly.Vodd w ≤ 2 * x := by
    rw [← D8TheoremRpoly6.Wratio_eq hw2]
    refine (hw₀ w hww₀).trans ?_
    rw [hlogw]; linarith
  have hV : 0 < D8TheoremRpoly.Vodd w := D8TheoremRpoly6.Vodd_pos w
  have hR0 : 0 ≤ 2 / D8TheoremRpoly.Vodd w := by positivity
  have hwr : D8TheoremRpoly5.WRange c₂ N w :=
    wrange_of hc₂ hN3 hy1 (log_le_rpow_of hy1 (hM6 y hylow))
  -- the frequency
  set ν : ℤ := round (2 * α) with hν
  set δ := α - (ν : ℝ) / 2 with hδ
  have hαδ : α = (ν : ℝ) / 2 + δ := by rw [hδ]; ring
  set η := D8TheoremRpoly.etaR c₁ A L (T + 1) with hηdef
  have hη0 : 0 ≤ η := Real.sqrt_nonneg _
  have h2δ : |2 * δ| = dnorm (2 * α) := by
    unfold dnorm; rw [hδ]; congr 1; ring
  have hδη : |δ| < η := by
    have : |2 * δ| < 2 * η := by rw [h2δ]; exact hα
    rw [abs_mul, abs_two] at this; linarith
  have hδ1 : |δ| ≤ 1 := by linarith
  have hα20 : dnorm (2 * ((ν : ℝ) / 2 + δ)) ≤ 1 / 20 := by rw [← hαδ]; linarith
  -- `K`
  set Ck := 8 * Real.pi ^ 2 * Real.exp 1 / (c₁ * Real.log 2) with hCk
  have hCk0 : 0 ≤ Ck := by positivity
  set Z := (3 * ((T : ℝ) + 1) + A + 6) * lam with hZ
  have hZ0 : 0 ≤ Z := by positivity
  set K := ⌈Ck * Z + (A + 4) * lam / Real.log 2⌉₊ + 1 with hKdef
  have hK1 : 1 ≤ K := by omega
  have hKr1 : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hKlow : Ck * Z + (A + 4) * lam / Real.log 2 ≤ K := by
    have := Nat.le_ceil (Ck * Z + (A + 4) * lam / Real.log 2); push_cast [hKdef]; linarith
  have hKup0 : (K : ℝ) ≤ Ck * Z + (A + 4) * lam / Real.log 2 + 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ Ck * Z + (A + 4) * lam / Real.log 2 by positivity)
    push_cast [hKdef]; linarith
  set CK' := Ck * (A + 12) + (A + 4) / Real.log 2 + 2 with hCK'
  have hCK'0 : 0 ≤ CK' := by positivity
  have hKup : (K : ℝ) ≤ CK' * P * (1 + lam) :=
    K_upper hCk0 hA0 hlam0 hP1 (by positivity) hTP hl2 hKup0
  have hKlog : (A + 4) * lam ≤ K * Real.log 2 := by
    have hl2' : 0 < Real.log 2 := by linarith
    have : (A + 4) * lam / Real.log 2 ≤ K := by have := mul_nonneg hCk0 hZ0; linarith
    rwa [div_le_iff₀ hl2'] at this
  have hX : 4 * Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * x / K ≤ 1 / 2 := by
    have hη2 := D8TheoremRpoly2.etaR_sq hc₁ hA0 (show 1 ≤ L by omega) (T + 1)
    have hδ2 : δ ^ 2 ≤ η ^ 2 := by
      rw [← sq_abs δ]; exact pow_le_pow_left₀ (abs_nonneg _) hδη.le 2
    rw [hη2] at hδ2
    push_cast at hδ2
    have hpos : 0 ≤ (A + 4) * lam / Real.log 2 := by
      have : 0 < Real.log 2 := by linarith
      positivity
    exact X_half hx0 hc₁ (by linarith) hCk hδ2 hK1 (by linarith)
  -- `s`, `B`, `k*`
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (A + 2) * lam + 10 := ⟨_, rfl⟩
  have hs10 : 10 ≤ s := by have : 0 ≤ (A + 2) * lam := by positivity
                           linarith
  set Q5 := x ^ ((1 : ℝ) / 5) with hQ5
  have hQ51 : 1 ≤ Q5 := Real.one_le_rpow hx1 (by norm_num)
  set B := ⌈Q5⌉₊ with hBdef
  have hBlow : Q5 ≤ B := Nat.le_ceil _
  have hBup : (B : ℝ) ≤ 2 * Q5 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ Q5 by positivity); linarith
  have hB0 : 0 < B := by
    have : (0 : ℝ) < B := by linarith
    exact_mod_cast this
  have hBw : w ^ s * w ≤ 2 ^ B := by
    have hsB := hB_of (B := B) hA0 hlam0 hQ1 hs hℓ0 hℓup hM3 hBlow (by linarith)
    have e : w ^ s * w = Real.exp ((s + 1) * ℓ) := by
      rw [hw, ← Real.exp_mul, ← Real.exp_add]; ring_nf
    rw [e, show (2 : ℝ) ^ B = Real.exp (B * Real.log 2) by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; ring_nf]
    exact Real.exp_le_exp.2 hsB
  set kstar := L / 2 with hks
  have hks1 : 1 ≤ kstar := by omega
  have hks2 : 2 * kstar ≤ L := by omega
  -- the explicit bound
  have hexp := DigitSums.D8TheoremRpoly11.smallFreq_explicit h5 h6 hFL hC₇ hLP hNR
    (show 1 ≤ L by omega) (show 2 ≤ n by omega) hn2 hw2 hwr hs10 hBw hK1 ν δ hα20 hks1
  rw [← hαδ] at hexp
  refine hexp.trans ?_
  -- `E1`
  have hE1a : 2 ^ ((1 : ℝ) / 4) * ((n - 1 : ℕ) : ℝ) * (((L : ℝ) ^ 2) ^ (D8Analytic5.Tr n 0 L + 1) *
      (2 * K * (1 + 2 * Real.pi * |δ| * (3 * L ^ 2 + 3 * L)) ^ (2 * K))) *
      (C₆ * Real.exp (-(Real.log w ^ c₂))) ≤ 2 ^ L * (L : ℝ) ^ (-A - 1) := by
    refine piece1 (show 1 ≤ L by omega) hn2 hδ1 hK1 hC₆ ?_
    rw [hlogw]
    have hlow : (4 : ℝ) ^ (-a) * x ^ a ≤ ℓ ^ c₂ := by
      rw [hℓ, ← Real.rpow_mul hy0.le, show (1 : ℝ) / 10 * c₂ = a by rw [ha]; ring]
      have h1 : (x / 4) ^ a ≤ y ^ a := Real.rpow_le_rpow (by positivity) hylow ha0.le
      rw [Real.div_rpow hx0.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
        at h1
      linarith
    have hΦ := phi1_le hlam0 hP1 (by positivity) (le_trans hT' hTP) hKr1 hKup hCK'0 hC₆ hA0 hx1 rfl
    have hm1 : (100 * (CK' + 1) + Real.log C₆ + A + 10) * (1 + lam) ^ 2 * P ≤ 4 ^ (-a) * x ^ a := by
      simpa only [hCK', hCk] using hM1
    push_cast
    linarith
  have hE1b := piece2 (A := A) (δ := δ) (R := 2 / D8TheoremRpoly.Vodd w) (L := L) (n := n) (K := K)
    (by omega) hn2 hR0 hR hX hKlog
  -- `E2`
  have hE2 : DigitSums.D8TheoremRpoly11.E2 C₇ s w n L kstar B ≤ 3 * (2 ^ L * (L : ℝ) ^ (-A - 1)) := by
    set Tb := DigitSums.D8TheoremRpoly7.Tb n L with hTbdef
    set Q4 := x ^ ((1 : ℝ) / 4) with hQ4
    have hQQ4 : Q ≤ Q4 := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have hTb : (Tb : ℝ) ≤ Q4 + 1 := by
      have h1 : (Tb : ℝ) ≤ T + 1 := by exact_mod_cast Tb_le_Ttot n L
      linarith
    have hEge := E_lower (kstar := kstar) (B := B) (Tb := Tb) (Q4 := Q4) hxdef hx16 (by omega) hB0
      hBup hQ5 hQ51 hTb
    have h5a := h5a_of hA0 hlam0 hQ1 hs hℓ0 hℓup (by rw [Real.rpow_one] at hM2; exact hM2)
    have h5b := h5b_of hA0 hlam0 hQ1 hQQ4 hs hℓ0 hℓup (by positivity) hTb hM4
    exact pieceE2 hA0 (by omega) hn2 hC₇ hC7 hs hV hR (by linarith) hks2 hEge
      (by rw [hlogw]; exact h5a) (by rw [hlogw]; exact h5b)
  have hfin : (1 : ℝ) * (2 ^ L * (L : ℝ) ^ (-A - 1)) + 1 * (2 ^ L * (L : ℝ) ^ (-A - 1)) +
      3 * (2 ^ L * (L : ℝ) ^ (-A - 1)) ≤ (K₁ + 6) * 2 ^ L * (L : ℝ) ^ (-A - 1) := by
    have : 0 ≤ 2 ^ L * (L : ℝ) ^ (-A - 1) := by positivity
    nlinarith
  unfold DigitSums.D8TheoremRpoly5.E1 DigitSums.D8TheoremRpoly5.E1.Ttot'
  linarith

/-! ## The thresholds and the assembly -/

/-- **The small frequencies of Theorem R^poly** (D8 §4, proof of `thm:wg14-poly`), with
`κ = min(c₂/20, 1/4)` and the threshold `2η`. -/
theorem smallFreqBound_of {c₁ K₁ c₂ C₆ C₇ : ℝ} (hc₁ : 0 < c₁) (hK₁ : 1 ≤ K₁) (hc₂ : 0 < c₂)
    (hC₆ : 1 ≤ C₆) (h6 : D8TheoremRpoly.P6K c₂ C₆) (hC₇ : 0 ≤ C₇) (hFL : D8TheoremRpoly.FLK C₇)
    (h7 : D8TheoremRpoly.P7) (h5 : D1Main.P5) (hLP : D8TheoremRpoly10.LandauPageComplex)
    (hNR : D8TheoremRpoly3.NoRealZeroSmallConductor) :
    SmallFreqBound2 (min (c₂ / 20) (1 / 4)) c₁ (K₁ + 6) := by
  intro A hA
  obtain ⟨w₀, hw₀⟩ := h7
  have ha0 : 0 < c₂ / 10 := by positivity
  obtain ⟨X1, hX1, hM1⟩ := master (a := c₂ / 10) (b := c₂ / 10 / 2) (by positivity) (by linarith)
    (100 * (8 * Real.pi ^ 2 * Real.exp 1 / (c₁ * Real.log 2) * (A + 12) + (A + 4) /
      Real.log 2 + 2 + 1) + Real.log C₆ + A + 10) (c := (4 : ℝ) ^ (-(c₂ / 10))) (by positivity)
  obtain ⟨X2, hX2, hM2⟩ := master (a := 1) (b := 1 / 10) (by norm_num) (by norm_num) (2 * A + 26)
    (c := 0.34) (by norm_num)
  obtain ⟨X3, hX3, hM3⟩ := master (a := 1 / 5) (b := 1 / 10) (by norm_num) (by norm_num) (A + 13)
    (c := 0.69) (by norm_num)
  obtain ⟨X4, hX4, hM4⟩ := master (a := 4 / 5) (b := 1 / 4) (by norm_num) (by norm_num)
    (2 * A + 26) (c := 0.045) (by norm_num)
  obtain ⟨Y1, hY1, hM6⟩ := master (a := c₂ / 10) (b := 0) le_rfl ha0 1 (c := 1) one_pos
  obtain ⟨L5, hL5⟩ := D8TheoremRpoly2.eta_small hc₁ (by linarith : (0 : ℝ) ≤ A)
    (by norm_num : (0 : ℝ) < 1 / 40)
  set Yw := Real.log (max 2 w₀) with hYw
  set Xall := max (max (max X1 X2) (max X3 X4)) (max (max (4 * Y1) (4 * Yw ^ 10)) (max (6 * C₇) 16))
    with hXall
  refine ⟨max ⌈Xall⌉₊ L5, fun L hL n hn hT α hα => ?_⟩
  have hxall : Xall ≤ (L : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_of_max_le_left hL)
  have hL5' : L5 ≤ L := le_of_max_le_right hL
  have hx16 : (16 : ℝ) ≤ L := le_trans (by simp [hXall]) hxall
  have hL16 : 16 ≤ L := by exact_mod_cast hx16
  have hx1 : (1 : ℝ) ≤ L := by linarith
  have hT4 : ((Ttot n L + 1 : ℕ) : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 4) + 1 := by
    have : (L : ℝ) ^ (min (c₂ / 20) (1 / 4)) ≤ (L : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (min_le_right _ _)
    push_cast; linarith
  exact small_pointwise hc₁ hK₁ hc₂ hC₆ h6 hC₇ hFL h5 hLP hNR hA hw₀ hL16 hn hT hα
    (hL5 L hL5' _ hT4)
    (hM1 L (le_trans (by simp [hXall]) hxall)) (hM2 L (le_trans (by simp [hXall]) hxall))
    (hM3 L (le_trans (by simp [hXall]) hxall)) (hM4 L (le_trans (by simp [hXall]) hxall))
    (fun y hy => hM6 y (by
      have : 4 * Y1 ≤ (L : ℝ) := le_trans (by simp [hXall]) hxall
      linarith))
    (le_trans (le_max_of_le_right (le_max_of_le_left (le_max_right _ _))) hxall)
    (le_trans (by simp [hXall]) hxall)

/-- **The small-frequency step** (`D8TheoremRpoly2.SmallFreqStep2`) from `LandauPageComplex` and
`NoRealZeroSmallConductor` (the other inputs P1, P5, P6, FL, P7 are its own hypotheses). -/
theorem smallFreqStep2_of (hLP : D8TheoremRpoly10.LandauPageComplex)
    (hNR : D8TheoremRpoly3.NoRealZeroSmallConductor) : SmallFreqStep2 := by
  intro c₁ K₁ c₂ C₆ C₇ hc₁ _ hK₁ _ hc₂ hC₆ h6 hC₇ hFL h7 h5
  exact smallFreqBound_of hc₁ hK₁ hc₂ hC₆ h6 hC₇ hFL h7 h5 hLP hNR

/-- **Theorem R^poly** (D8 §4, label `thm:wg14-poly`), from the published inputs: P1, P5, P6
(MTW Prop. 4.6), FL (IK Lemma 6.3), P7 (Mertens), `NoRealZeroSmallConductor` (no real zero for the
real characters of conductor `1, 4, 8`) and `LandauPageComplex` (McCurley 1984, Thm. 1): there is
`κ > 0` (namely `min(c₂/20, 1/4)`) with the theorem as printed (`TheoremRpoly κ`) and the Row 1
input `D8Coverage.ThmRpoly κ`. -/
theorem thmRpoly_of_published (h1 : DigitSums.P1) (h5 : D1Main.P5) (h6 : D8TheoremRpoly.P6)
    (hFL : D8TheoremRpoly.FL) (h7 : D8TheoremRpoly.P7)
    (hNR : D8TheoremRpoly3.NoRealZeroSmallConductor) (hLP : D8TheoremRpoly10.LandauPageComplex) :
    ∃ κ : ℝ, 0 < κ ∧ D8TheoremRpoly.TheoremRpoly κ ∧ D8Coverage.ThmRpoly κ :=
  D8TheoremRpoly2.thmRpoly_of_published_small h1 h5 h6 hFL h7 (smallFreqStep2_of hLP hNR)

/-- The target form: `∃ κ > 0, ThmRpoly κ`. -/
theorem thmRpoly_of_published' (h1 : DigitSums.P1) (h5 : D1Main.P5) (h6 : D8TheoremRpoly.P6)
    (hFL : D8TheoremRpoly.FL) (h7 : D8TheoremRpoly.P7)
    (hNR : D8TheoremRpoly3.NoRealZeroSmallConductor) (hLP : D8TheoremRpoly10.LandauPageComplex) :
    ∃ κ : ℝ, 0 < κ ∧ D8Coverage.ThmRpoly κ := by
  obtain ⟨κ, hκ, -, h⟩ := thmRpoly_of_published h1 h5 h6 hFL h7 hNR hLP
  exact ⟨κ, hκ, h⟩

end DigitSums.D8TheoremRpoly13

#print axioms DigitSums.D8TheoremRpoly13.small_pointwise
#print axioms DigitSums.D8TheoremRpoly13.smallFreqBound_of
#print axioms DigitSums.D8TheoremRpoly13.smallFreqStep2_of
#print axioms DigitSums.D8TheoremRpoly13.thmRpoly_of_published
#print axioms DigitSums.D8TheoremRpoly13.thmRpoly_of_published'
