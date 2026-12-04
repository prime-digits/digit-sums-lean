import Mathlib
import DigitSums.D8RowB2d

/-!
# D8 Row 3, continued (work package D8-B5): the Wiener-norm lemmas of Subsection 6.2

Paper: `papers-staging/D8-central-without-note/central_without_the_note.tex` (md5 9f926721…),
Lemmas `pv-lem:wg115-E`, `pv-lem:wg115-B`, `pv-lem:wg115-R` (towards `pv-lem:wg115-WF`).

The twisted norm `⦀G⦀ = sup_{0 ≤ θ < 1/N} ‖G(x) e(-θx)‖_{A(ℤ/N)}` is handled through the
predicate `TwN N G B` ("`⦀G⦀ ≤ B`").
-/

set_option autoImplicit false

namespace DigitSums.D8RowB2e

open Finset DigitSums.ClassicalIneq

/-- `⦀G⦀_{ℤ/N} ≤ B`: for every `0 ≤ θ < 1/N`, `‖G(x) e(-θx)‖_{A(ℤ/N)} ≤ B`. -/
def TwN (N : ℕ) (G : ℕ → ℂ) (B : ℝ) : Prop :=
  ∀ θ : ℝ, 0 ≤ θ → θ * N < 1 → D8Analytic5.W N (fun x => G x * eC (-(θ * x))) ≤ B

/-! ## Lemma `pv-lem:wg115-B` (block products), two blocks -/

theorem coef_split (A B : ℕ) (hA : 0 < A) (hB : 0 < B) (g h : ℕ → ℂ) (θ : ℝ) (i j : ℕ) :
    D8Analytic5.coef (A * B) (fun y => g (y % A) * h (y / A) * eC (-(θ * y))) (j + B * i) =
      D8Analytic5.coef A (fun u => g u * eC (-((θ + j / (A * B : ℕ)) * u))) i *
        D8Analytic5.coef B (fun v => h v * eC (-((θ * A) * v))) j := by
  have hAr : (A : ℝ) ≠ 0 := by exact_mod_cast hA.ne'
  have hBr : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  set X : ℕ → ℂ := fun u => 1 / (A : ℂ) * (g u * eC (-((θ + j / (A * B : ℕ)) * u)) *
    eC (-((i : ℝ) * u / A))) with hX
  set Y : ℕ → ℂ := fun v => 1 / (B : ℂ) * (h v * eC (-((θ * A) * v)) * eC (-((j : ℝ) * v / B)))
    with hY
  have hR : D8Analytic5.coef A (fun u => g u * eC (-((θ + j / (A * B : ℕ)) * u))) i *
      D8Analytic5.coef B (fun v => h v * eC (-((θ * A) * v))) j =
      ∑ v ∈ range B, ∑ u ∈ range A, X u * Y v := by
    unfold D8Analytic5.coef
    rw [sum_comm, ← sum_mul_sum, ← mul_sum, ← mul_sum]
  have hterm : ∀ v, ∀ u < A, 1 / ((A * B : ℕ) : ℂ) *
      (g ((u + A * v) % A) * h ((u + A * v) / A) * eC (-(θ * ((u + A * v : ℕ) : ℝ))) *
        eC (-(((j + B * i : ℕ) : ℝ) * ((u + A * v : ℕ) : ℝ) / ((A * B : ℕ) : ℝ)))) = X u * Y v := by
    intro v u hu'
    have h1 : (u + A * v) % A = u := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu']
    have h2 : (u + A * v) / A = v := by
      rw [Nat.add_mul_div_left _ _ hA, Nat.div_eq_of_lt hu', zero_add]
    rw [h1, h2]
    have harg : -(θ * ((u + A * v : ℕ) : ℝ)) + -(((j + B * i : ℕ) : ℝ) * ((u + A * v : ℕ) : ℝ) / ((A * B : ℕ) : ℝ)) =
        ((-((θ + j / (A * B : ℕ)) * u) + -((i : ℝ) * u / A)) +
          (-((θ * A) * v) + -((j : ℝ) * v / B))) + ((-((i * v : ℕ) : ℤ) : ℤ) : ℝ) := by
      push_cast; field_simp; ring
    have he : eC (-(θ * ((u + A * v : ℕ) : ℝ))) *
        eC (-(((j + B * i : ℕ) : ℝ) * ((u + A * v : ℕ) : ℝ) / ((A * B : ℕ) : ℝ))) =
        (eC (-((θ + j / (A * B : ℕ)) * u)) * eC (-((i : ℝ) * u / A))) *
          (eC (-((θ * A) * v)) * eC (-((j : ℝ) * v / B))) := by
      rw [← eC_add, harg, eC_add, eC_intCast, mul_one, eC_add, eC_add, eC_add]
    simp only [hX, hY]
    rw [show (1 / ((A * B : ℕ) : ℂ)) = 1 / (A : ℂ) * (1 / (B : ℂ)) by push_cast; field_simp]
    calc 1 / (A : ℂ) * (1 / (B : ℂ)) * (g u * h v * eC (-(θ * ((u + A * v : ℕ) : ℝ))) *
          eC (-(((j + B * i : ℕ) : ℝ) * ((u + A * v : ℕ) : ℝ) / ((A * B : ℕ) : ℝ))))
        = 1 / (A : ℂ) * (1 / (B : ℂ)) * (g u * h v * (eC (-(θ * ((u + A * v : ℕ) : ℝ))) *
          eC (-(((j + B * i : ℕ) : ℝ) * ((u + A * v : ℕ) : ℝ) / ((A * B : ℕ) : ℝ))))) := by ring
      _ = _ := by rw [he]; ring
  rw [hR]
  unfold D8Analytic5.coef
  rw [D8Analytic4.sum_range_mul_split A _ B, mul_sum]
  apply sum_congr rfl; intro v _
  rw [mul_sum]
  apply sum_congr rfl; intro u hu
  exact hterm v u (mem_range.1 hu)

/-- **Lemma `pv-lem:wg115-B`, two blocks**: if `⦀g⦀_{ℤ/A} ≤ B_g` and `⦀h⦀_{ℤ/B} ≤ B_h`, then
`y ↦ g(y mod A) h(⌊y/A⌋)` has `⦀·⦀_{ℤ/AB} ≤ B_g B_h`. (The `q`-block statement is this, iterated.) -/
theorem twN_mul (A B : ℕ) (hA : 0 < A) (hB : 0 < B) (g h : ℕ → ℂ) (Bg Bh : ℝ)
    (hg : TwN A g Bg) (hh : TwN B h Bh) :
    TwN (A * B) (fun y => g (y % A) * h (y / A)) (Bg * Bh) := by
  intro θ hθ hθN
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  unfold D8Analytic5.W
  rw [show A * B = B * A from mul_comm A B, D8Analytic4.sum_range_mul_split B _ A,
    show B * A = A * B from mul_comm B A]
  -- inner sums
  have hθB : 0 ≤ θ * A := by positivity
  have hθB' : θ * A * B < 1 := by push_cast at hθN; linarith
  have hgj : ∀ j < B, ∑ i ∈ range A, ‖D8Analytic5.coef A
      (fun u => g u * eC (-((θ + j / (A * B : ℕ)) * u))) i‖ ≤ Bg := by
    intro j hj
    have := hg (θ + j / (A * B : ℕ)) (by positivity) (by
      push_cast
      have hj' : (j : ℝ) + 1 ≤ B := by exact_mod_cast hj
      have : (θ + j / (A * B)) * A = θ * A + j / B := by field_simp
      rw [this]
      have : θ * A < 1 / B := by rw [lt_div_iff₀ hBr]; push_cast at hθN; linarith
      have : (j : ℝ) / B ≤ (B - 1) / B := div_le_div_of_nonneg_right (by linarith) hBr.le
      have : (B - 1 : ℝ) / B + 1 / B = 1 := by field_simp; ring
      linarith)
    exact this
  have hW : ∑ j ∈ range B, ‖D8Analytic5.coef B (fun v => h v * eC (-((θ * A) * v))) j‖ ≤ Bh :=
    hh (θ * A) hθB hθB'
  have hbg : 0 ≤ Bg := le_trans (by positivity) (hgj 0 hB)
  rw [sum_comm]
  calc ∑ j ∈ range B, ∑ i ∈ range A,
        ‖D8Analytic5.coef (A * B) (fun x => g (x % A) * h (x / A) * eC (-(θ * x))) (j + B * i)‖
      = ∑ j ∈ range B, (∑ i ∈ range A, ‖D8Analytic5.coef A
          (fun u => g u * eC (-((θ + j / (A * B : ℕ)) * u))) i‖) *
          ‖D8Analytic5.coef B (fun v => h v * eC (-((θ * A) * v))) j‖ := by
        apply sum_congr rfl; intro j _
        rw [sum_mul]; apply sum_congr rfl; intro i _
        rw [coef_split A B hA hB g h θ i j, norm_mul]
    _ ≤ ∑ j ∈ range B, Bg * ‖D8Analytic5.coef B (fun v => h v * eC (-((θ * A) * v))) j‖ := by
        apply sum_le_sum; intro j hj
        exact mul_le_mul_of_nonneg_right (hgj j (mem_range.1 hj)) (norm_nonneg _)
    _ = Bg * ∑ j ∈ range B, ‖D8Analytic5.coef B (fun v => h v * eC (-((θ * A) * v))) j‖ := by
        rw [mul_sum]
    _ ≤ Bg * Bh := mul_le_mul_of_nonneg_left hW hbg

/-! ## Lemma `pv-lem:wg115-E`, first claims: the geometric-sum bound `3 + ln N` -/

theorem sum_inv_range_le (N : ℕ) (hN : 1 ≤ N) : ∑ h ∈ range N, (1 : ℝ) / h ≤ 1 + Real.log N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [sum_range_succ']
  simp only [CharP.cast_eq_zero, div_zero, add_zero]
  have h1 : ∑ h ∈ range M, (1 : ℝ) / ((h + 1 : ℕ) : ℝ) = (harmonic M : ℝ) := by
    simp [harmonic]
  have h2 := harmonic_le_one_add_log M
  have h3 : Real.log M ≤ Real.log ((M + 1 : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · subst h0; simp
    · exact Real.log_le_log (by exact_mod_cast h0) (by push_cast; linarith)
  push_cast at h1 h3 ⊢
  linarith

/-- The coefficient bound: for `0 ≤ θ < 1/N`, the `h`-th coefficient of `[x ≤ a] e(-θx)` on `ℤ/N`
has modulus at most `1/(2h) + 1/(2(N-1-h)) + [h = 0] + [h = N-1]` (with `1/0 = 0`). -/
theorem coef_le (N a : ℕ) (hN : 1 ≤ N) (θ : ℝ) (hθ : 0 ≤ θ) (hθN : θ * N < 1) (h : ℕ) (hh : h < N) :
    ‖D8Analytic5.coef N (fun x => (if x ≤ a then (1 : ℂ) else 0) * eC (-(θ * x))) h‖ ≤
      1 / (2 * (h : ℝ)) + 1 / (2 * ((N - 1 - h : ℕ) : ℝ)) +
        ((if h = 0 then 1 else 0) + (if h = N - 1 then 1 else 0)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set φ : ℝ := -(θ + h / N) with hφ
  set M := min (a + 1) N with hM
  have hsum : D8Analytic5.coef N (fun x => (if x ≤ a then (1 : ℂ) else 0) * eC (-(θ * x))) h =
      (1 / (N : ℂ)) * ∑ o ∈ Ico 0 (0 + M), eC (o * φ) := by
    unfold D8Analytic5.coef
    congr 1
    have e1 : ∀ x ∈ range N, (if x ≤ a then (1 : ℂ) else 0) * eC (-(θ * x)) * eC (-((h : ℝ) * x / N)) =
        if x ≤ a then eC (x * φ) else 0 := by
      intro x _
      split_ifs
      · rw [one_mul, ← eC_add]; congr 1; rw [hφ]; field_simp; ring
      · simp
    rw [sum_congr rfl e1, ← sum_filter, zero_add, ← range_eq_Ico]
    congr 1; ext x; simp [hM]; omega
  have hMN : M ≤ N := min_le_right _ _
  have hb1 : ‖D8Analytic5.coef N (fun x => (if x ≤ a then (1 : ℂ) else 0) * eC (-(θ * x))) h‖ ≤ 1 := by
    rw [hsum, norm_mul]
    have : ‖∑ o ∈ Ico 0 (0 + M), eC (o * φ)‖ ≤ N := by
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_eC, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      exact_mod_cast (by omega : 0 + M - 0 ≤ N)
    rw [norm_div, norm_one, Complex.norm_natCast]
    calc 1 / (N : ℝ) * ‖∑ o ∈ Ico 0 (0 + M), eC (o * φ)‖ ≤ 1 / N * N :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 := by field_simp
  have hnn : 0 ≤ 1 / (2 * (h : ℝ)) + 1 / (2 * ((N - 1 - h : ℕ) : ℝ)) := by positivity
  by_cases hedge : h = 0 ∨ h = N - 1
  · rcases hedge with h0 | h0
    · rw [if_pos h0]; split_ifs <;> linarith
    · rw [if_pos h0]; split_ifs <;> linarith
  simp only [not_or] at hedge
  rw [if_neg hedge.1, if_neg hedge.2, add_zero, add_zero]
  have hh1 : 1 ≤ h := Nat.one_le_iff_ne_zero.2 hedge.1
  have hh2 : h + 2 ≤ N := by omega
  set t := θ + h / N with ht
  have htlo : (h : ℝ) / N ≤ t := by rw [ht]; linarith
  have hthi : 1 - t ≥ ((N - 1 - h : ℕ) : ℝ) / N := by
    rw [ht, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    have : θ < 1 / N := by rw [lt_div_iff₀ hNr]; linarith
    have e : ((N : ℝ) - 1 - h) / N = 1 - 1 / N - h / N := by field_simp
    push_cast; rw [e]; linarith
  have hp1 : (0 : ℝ) < h := by exact_mod_cast hh1
  have hp2 : (0 : ℝ) < ((N - 1 - h : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - 1 - h by omega)
  have hdn := D8Analytic5.dn_neg_ge t
  rw [show -t = φ by rw [hφ]] at hdn
  have hpos : 0 < dn φ := by
    rcases hdn with hd | hd
    · exact lt_of_lt_of_le (by positivity) (htlo.trans hd)
    · exact lt_of_lt_of_le (by positivity) ((ge_iff_le.1 hthi).trans hd)
  rw [hsum, norm_mul]
  have hg := D8Analytic5.norm_sum_Ico_eC_le φ hpos 0 M
  rw [norm_div, norm_one, Complex.norm_natCast]
  calc 1 / (N : ℝ) * ‖∑ o ∈ Ico 0 (0 + M), eC (o * φ)‖ ≤ 1 / N * (1 / (2 * dn φ)) :=
        mul_le_mul_of_nonneg_left hg (by positivity)
    _ ≤ _ := by
      rcases hdn with hd | hd
      · have : (h : ℝ) / N ≤ dn φ := htlo.trans hd
        have : 1 / N * (1 / (2 * dn φ)) ≤ 1 / (2 * (h : ℝ)) := by
          rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
          rw [div_le_iff₀ hNr] at this; nlinarith
        linarith [show (0 : ℝ) ≤ 1 / (2 * ((N - 1 - h : ℕ) : ℝ)) by positivity]
      · have : ((N - 1 - h : ℕ) : ℝ) / N ≤ dn φ := (ge_iff_le.1 hthi).trans hd
        have : 1 / N * (1 / (2 * dn φ)) ≤ 1 / (2 * ((N - 1 - h : ℕ) : ℝ)) := by
          rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
          rw [div_le_iff₀ hNr] at this; nlinarith
        linarith [show (0 : ℝ) ≤ 1 / (2 * (h : ℝ)) by positivity]

/-- **Lemma `pv-lem:wg115-E`, second claim**: `‖[x ≤ a] e(-θx)‖_{A(ℤ/N)} ≤ 3 + ln N` for
`0 ≤ θ < 1/N` (any `N ≥ 1`, any `a`). -/
theorem twN_le_interval (N a : ℕ) (hN : 1 ≤ N) :
    TwN N (fun x => if x ≤ a then 1 else 0) (3 + Real.log N) := by
  intro θ hθ hθN
  unfold D8Analytic5.W
  refine (sum_le_sum (fun h hh => coef_le N a hN θ hθ hθN h (mem_range.1 hh))).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
  have e1 : ∑ h ∈ range N, (1 : ℝ) / (2 * ((N - 1 - h : ℕ) : ℝ)) = ∑ h ∈ range N, (1 : ℝ) / (2 * (h : ℝ)) := by
    rw [← sum_range_reflect]
    apply sum_congr rfl; intro h hh
    rw [show N - 1 - (N - 1 - h) = h by have := mem_range.1 hh; omega]
  have e2 : ∑ h ∈ range N, (1 : ℝ) / (2 * (h : ℝ)) = (1 / 2) * ∑ h ∈ range N, (1 : ℝ) / h := by
    rw [mul_sum]; apply sum_congr rfl; intro h _; field_simp
  have i1 : ∑ h ∈ range N, (if h = 0 then (1 : ℝ) else 0) ≤ 1 := by
    rw [sum_ite_eq']; split_ifs <;> norm_num
  have i2 : ∑ h ∈ range N, (if h = N - 1 then (1 : ℝ) else 0) ≤ 1 := by
    rw [sum_ite_eq']; split_ifs <;> norm_num
  have hs := sum_inv_range_le N hN
  rw [e1, e2]; linarith

/-- **Lemma `pv-lem:wg115-E`, first claim**: `‖e(-θx)‖_{A(ℤ/N)} ≤ 3 + ln N`. -/
theorem twN_one (N : ℕ) (hN : 1 ≤ N) : TwN N (fun _ => 1) (3 + Real.log N) := by
  intro θ hθ hθN
  have := twN_le_interval N (N - 1) hN θ hθ hθN
  rwa [D8Analytic5.W_congr N (g := fun x => (if x ≤ N - 1 then (1 : ℂ) else 0) * eC (-(θ * x)))
    (fun x hx => by rw [if_pos (by omega)])]

/-- **Lemma `pv-lem:wg115-E`, third claim**: `⦀G⦀ ≤ (3 + ln N) ‖G‖_A`. -/
theorem twN_of_W (N : ℕ) (hN : 1 ≤ N) (G : ℕ → ℂ) :
    TwN N G ((3 + Real.log N) * D8Analytic5.W N G) := by
  intro θ hθ hθN
  have h1 := D8Analytic5.W_mul_le N hN G (fun x => eC (-(θ * x)))
  have h2 := twN_one N hN θ hθ hθN
  simp only [one_mul] at h2
  calc D8Analytic5.W N (fun x => G x * eC (-(θ * x))) ≤ D8Analytic5.W N G * D8Analytic5.W N (fun x => eC (-(θ * x))) := h1
    _ ≤ D8Analytic5.W N G * (3 + Real.log N) :=
        mul_le_mul_of_nonneg_left h2 (D8Analytic5.W_nonneg _ _)
    _ = _ := mul_comm _ _

theorem conj_eC (y : ℝ) : (starRingEnd ℂ) (eC y) = eC (-y) := by
  unfold eC
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast; ring

/-- **Parseval on `ℤ/N`**: `Σ_h |f̂(h)|² = (1/N) Σ_x |f(x)|²`. -/
theorem parseval (N : ℕ) (hN : 1 ≤ N) (f : ℕ → ℂ) :
    ∑ h ∈ range N, ‖D8Analytic5.coef N f h‖ ^ 2 = (1 / (N : ℝ)) * ∑ x ∈ range N, ‖f x‖ ^ 2 := by
  have hconj : ∀ h, (starRingEnd ℂ) (D8Analytic5.coef N f h) =
      ∑ x ∈ range N, (1 / (N : ℂ)) * (starRingEnd ℂ) (f x) * eC ((h : ℝ) * x / N) := by
    intro h
    unfold D8Analytic5.coef
    rw [map_mul, map_sum, map_div₀, map_one, Complex.conj_natCast, mul_sum]
    apply sum_congr rfl; intro x _
    rw [map_mul, conj_eC, neg_neg]; ring
  have key : ∑ h ∈ range N, D8Analytic5.coef N f h * (starRingEnd ℂ) (D8Analytic5.coef N f h) =
      ∑ x ∈ range N, (1 / (N : ℂ)) * (f x * (starRingEnd ℂ) (f x)) := by
    calc ∑ h ∈ range N, D8Analytic5.coef N f h * (starRingEnd ℂ) (D8Analytic5.coef N f h)
        = ∑ h ∈ range N, ∑ x ∈ range N, (1 / (N : ℂ)) * (starRingEnd ℂ) (f x) *
            (D8Analytic5.coef N f h * eC ((h : ℝ) * x / N)) := by
          apply sum_congr rfl; intro h _
          rw [hconj, mul_sum]; apply sum_congr rfl; intro x _; ring
      _ = ∑ x ∈ range N, (1 / (N : ℂ)) * (starRingEnd ℂ) (f x) *
            ∑ h ∈ range N, D8Analytic5.coef N f h * eC ((h : ℝ) * x / N) := by
          rw [sum_comm]; apply sum_congr rfl; intro x _; rw [mul_sum]
      _ = _ := by
          apply sum_congr rfl; intro x hx
          rw [D8Analytic5.inversion N hN f x (mem_range.1 hx)]; ring
  apply Complex.ofReal_injective
  push_cast
  have e1 : ∀ h, ((‖D8Analytic5.coef N f h‖ : ℂ)) ^ 2 =
      D8Analytic5.coef N f h * (starRingEnd ℂ) (D8Analytic5.coef N f h) :=
    fun h => (Complex.mul_conj' _).symm
  have e2 : ∀ x, ((‖f x‖ : ℂ)) ^ 2 = f x * (starRingEnd ℂ) (f x) :=
    fun x => (Complex.mul_conj' _).symm
  rw [sum_congr rfl (fun h _ => e1 h), key, mul_sum]
  apply sum_congr rfl; intro x _; rw [e2]

/-- **Lemma `pv-lem:wg115-E`, fourth claim**: `⦀G⦀_{ℤ/N} ≤ N^{1/2}` if `|G| ≤ 1`. -/
theorem twN_sqrt (N : ℕ) (hN : 1 ≤ N) (G : ℕ → ℂ) (hG : ∀ x < N, ‖G x‖ ≤ 1) :
    TwN N G (Real.sqrt N) := by
  intro θ hθ hθN
  set f : ℕ → ℂ := fun x => G x * eC (-(θ * x))
  have hP := parseval N hN f
  have hf : ∑ x ∈ range N, ‖f x‖ ^ 2 ≤ N := by
    calc ∑ x ∈ range N, ‖f x‖ ^ 2 ≤ ∑ x ∈ range N, (1 : ℝ) := by
          apply sum_le_sum; intro x hx
          simp only [f, norm_mul, norm_eC, mul_one]
          have := hG x (mem_range.1 hx)
          have h0 := norm_nonneg (G x)
          nlinarith
      _ = N := by simp
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hcs := sq_sum_le_card_mul_sum_sq (s := range N) (f := fun h => ‖D8Analytic5.coef N f h‖)
  rw [card_range, hP] at hcs
  have hsq : (D8Analytic5.W N f) ^ 2 ≤ N := by
    unfold D8Analytic5.W
    calc _ ≤ (N : ℝ) * (1 / N * ∑ x ∈ range N, ‖f x‖ ^ 2) := hcs
      _ = ∑ x ∈ range N, ‖f x‖ ^ 2 := by field_simp
      _ ≤ N := hf
  exact Real.le_sqrt_of_sq_le hsq

/-! ## Periodic lift, and Lemma `pv-lem:wg115-R` in Wiener form -/

theorem coef_lift (N : ℕ) (hN : 1 ≤ N) (f : ℕ → ℂ) (hf : ∀ x, f x = f (x % N)) (h : ℕ) :
    D8Analytic5.coef (N * 2) f (2 * h) = D8Analytic5.coef N f h := by
  unfold D8Analytic5.coef
  rw [D8Analytic4.sum_range_mul_split N _ 2]
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hinner : ∀ i ∈ range 2, ∑ o ∈ range N, f (o + N * i) * eC (-(((2 * h : ℕ) : ℝ) * ((o + N * i : ℕ) : ℝ) / ((N * 2 : ℕ) : ℝ))) =
      ∑ o ∈ range N, f o * eC (-((h : ℝ) * o / N)) := by
    intro i _
    apply sum_congr rfl; intro o ho
    rw [hf (o + N * i), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.1 ho)]
    congr 1
    have : -(((2 * h : ℕ) : ℝ) * ((o + N * i : ℕ) : ℝ) / ((N * 2 : ℕ) : ℝ)) =
        -((h : ℝ) * o / N) + ((-((h * i : ℕ) : ℤ) : ℤ) : ℝ) := by
      push_cast; field_simp; ring
    rw [this, eC_add, eC_intCast, mul_one]
  rw [sum_congr rfl hinner, sum_const, card_range]
  push_cast
  field_simp
  ring

/-- A function of `x mod N` has at least as large a Wiener norm on `ℤ/2N` as on `ℤ/N`
(in fact equal; the inequality is what is used). -/
theorem W_le_lift (N : ℕ) (hN : 1 ≤ N) (f : ℕ → ℂ) (hf : ∀ x, f x = f (x % N)) :
    D8Analytic5.W N f ≤ D8Analytic5.W (N * 2) f := by
  unfold D8Analytic5.W
  have hsub : (range N).image (fun h => 2 * h) ⊆ range (N * 2) := by
    intro k hk; simp only [mem_image, mem_range] at hk ⊢; omega
  calc ∑ h ∈ range N, ‖D8Analytic5.coef N f h‖
      = ∑ h ∈ range N, ‖D8Analytic5.coef (N * 2) f (2 * h)‖ := by
        apply sum_congr rfl; intro h _; rw [coef_lift N hN f hf h]
    _ = ∑ k ∈ (range N).image (fun h => 2 * h), ‖D8Analytic5.coef (N * 2) f k‖ := by
        rw [sum_image]; intro a _ b _ hab; simp only at hab; omega
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)

/-- **Lemma `pv-lem:wg115-R` (run bound), Wiener form used in Lemma `pv-lem:wg115-WF`**:
the borrow chain `Φ_γ(w) = (-1)^{Σ_{i=1}^{m} c_i}` (`c_0 = γ`, `c_{i+1} = [w_i + c_i > N_i]`,
`N = n'` read on its bottom `m` bits; `D8Analytic5.Phi n' 0 γ (m+1)`) has
`‖Φ_γ‖_{A(ℤ/2^m)} ≤ ((m+1)²)^{T+1}`, `T` the number of transitions `j ∈ [0, m-2]` of `n'`.
Since the `m`-bit string of `n'` then has `R ≤ T + 1` runs, this is at most the bound
`2^{R-1}(m+2)^{2R}` that the proof of Lemma `pv-lem:wg115-WF` takes from Lemma `pv-lem:wg115-R`
(see `lemmaR_le_paper`). The proof is `D8Analytic5.W_Phi_le` on `ℤ/2^{m+1}` and the periodic
lift; the printed product `∏((l_r+1)(M+2))` is not formalized. -/
theorem lemmaR_W (n' m γ : ℕ) (hγ : γ ≤ 1) :
    D8Analytic5.W (2 ^ m) (D8Analytic5.Phi n' 0 γ (m + 1)) ≤
      (((m + 1 : ℕ) : ℝ) ^ 2) ^ (D8Analytic5.Tr n' 0 (m + 1) + 1) := by
  have hper : ∀ x, D8Analytic5.Phi n' 0 γ (m + 1) x = D8Analytic5.Phi n' 0 γ (m + 1) (x % 2 ^ m) := by
    intro x
    unfold D8Analytic5.Phi
    rw [Finset.sum_congr rfl (fun i hi => D8Coverage.cf_congr (n := n') (x := x) (x' := x % 2 ^ m)
      (k := 0) (c₀ := γ) i (fun j _ hj => by
        have hi' : i < m + 1 := (mem_Ico.1 hi).2
        rw [bit_mod_two_pow (by omega : j < m)]))]
  refine (W_le_lift (2 ^ m) Nat.one_le_two_pow _ hper).trans ?_
  rw [← pow_succ]
  exact D8Analytic5.W_Phi_le n' (m + 1) (by omega) (m + 1) 0 γ hγ (by omega)

theorem lemmaR_le_paper (m R : ℕ) :
    (((m + 1 : ℕ) : ℝ) ^ 2) ^ R ≤ 2 ^ (R - 1) * ((m : ℝ) + 2) ^ (2 * R) := by
  rw [← pow_mul]
  have h1 : (((m + 1 : ℕ) : ℝ)) ^ (2 * R) ≤ ((m : ℝ) + 2) ^ (2 * R) :=
    pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
  have h2 : (1 : ℝ) ≤ 2 ^ (R - 1) := one_le_pow₀ (by norm_num)
  nlinarith [show (0 : ℝ) ≤ ((m : ℝ) + 2) ^ (2 * R) by positivity]

/-- Translation invariance of the Wiener norm on `ℤ/N`. -/
theorem W_translate (N : ℕ) (hN : 1 ≤ N) (f : ℕ → ℂ) (t : ℕ) :
    D8Analytic5.W N (fun x => f ((x + t) % N)) = D8Analytic5.W N f := by
  unfold D8Analytic5.W
  apply sum_congr rfl; intro h _
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hsum : ∑ x ∈ range N, f ((x + t) % N) * eC (-((h : ℝ) * x / N)) =
      ∑ y ∈ range N, eC ((h : ℝ) * t / N) * (f y * eC (-((h : ℝ) * y / N))) := by
    have hN0 : 0 < N := by omega
    have hr := Nat.mod_lt t hN0
    have hdm := Nat.div_add_mod t N
    have e : ∀ z, z + t + (N - t % N) = z + N * (t / N + 1) := by
      intro z; rw [mul_add, mul_one]; generalize N * (t / N) = Q at *; omega
    have e' : ∀ z, z + (N - t % N) + t = z + N * (t / N + 1) := by
      intro z; rw [mul_add, mul_one]; generalize N * (t / N) = Q at *; omega
    refine Finset.sum_nbij' (fun x => (x + t) % N) (fun y => (y + (N - t % N)) % N) ?_ ?_ ?_ ?_ ?_
    · intro x _; exact mem_range.2 (Nat.mod_lt _ hN0)
    · intro y _; exact mem_range.2 (Nat.mod_lt _ hN0)
    · intro x hx
      have hx' : x < N := mem_range.1 hx
      show ((x + t) % N + (N - t % N)) % N = x
      rw [Nat.mod_add_mod, e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx']
    · intro y hy
      have hy' : y < N := mem_range.1 hy
      show ((y + (N - t % N)) % N + t) % N = y
      rw [Nat.mod_add_mod, e', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy']
    · intro x _
      show f ((x + t) % N) * eC (-((h : ℝ) * x / N)) =
        eC ((h : ℝ) * t / N) * (f ((x + t) % N) * eC (-((h : ℝ) * (((x + t) % N : ℕ) : ℝ) / N)))
      rw [mul_left_comm, ← eC_add]
      congr 1
      obtain ⟨q, hq⟩ : ∃ q, x + t = (x + t) % N + N * q :=
        ⟨(x + t) / N, by have := Nat.mod_add_div (x + t) N; omega⟩
      have : -((h : ℝ) * x / N) = (h : ℝ) * t / N + -((h : ℝ) * ((x + t) % N : ℕ) / N) +
          ((-((h * q : ℕ) : ℤ) : ℤ) : ℝ) := by
        have hq' : ((x + t : ℕ) : ℝ) = (((x + t) % N : ℕ) : ℝ) + N * q := by exact_mod_cast hq
        push_cast at hq' ⊢
        field_simp
        linear_combination (-(h : ℝ)) * hq'
      rw [this, eC_add, eC_intCast, mul_one]
  have key : D8Analytic5.coef N (fun x => f ((x + t) % N)) h =
      eC ((h : ℝ) * t / N) * D8Analytic5.coef N f h := by
    unfold D8Analytic5.coef
    rw [hsum, ← mul_sum]; ring
  rw [key, norm_mul, norm_eC, one_mul]

/-! ## Inputs for Proposition `pviv-prop:inputV` -/

open DigitSums.D8RowB2b in
/-- **Not a published input: the series' own D2 Lemma `lem:gem3a2-layer`, cited in D8 as [IIa, Lemma 17m]** (averaged boundary layer; D2 = [IIa] = Mil26k, a preprint of this series), taken as a named hypothesis until it is formalized, as quoted in D8 Subsection
6.1 (`pv-sec-inputv`, list after Lemma `pviv-lem:vdc_jackson`): "For a power of `2`, `D`,
`M₁ ≥ 1` with `D M₁ ≥ 2^{L_*}`, and integers `λ > τ + 4 ≥ 8`,
`(1/(D M₁)) Σ_{D ≤ d < 2D} max_{a ∈ ℤ} #{0 ≤ m < M₁ : ‖(md + a)/2^λ‖ ≤ 2^{-τ}}
 ≤ 5/2^τ + 5τ/2^λ + 5/D + 10λ/M₁ + 10λ 2^λ/2^{L_*}`."
`‖·‖` is the distance to the nearest integer (`dn`); `L_*` is a free natural parameter, as in the
quotation. The `max` over `a ∈ ℤ` is expressed as "for every choice `a(d)`". -/
def Lemma17m : Prop :=
  ∀ (k M1 Lstar lam τ : ℕ), 1 ≤ M1 → 2 ^ Lstar ≤ 2 ^ k * M1 → τ + 4 < lam → 8 ≤ τ + 4 →
    ∀ a : ℕ → ℤ,
      (1 / ((2 ^ k : ℝ) * M1)) * ∑ d ∈ Ico (2 ^ k : ℕ) (2 * 2 ^ k),
        (((range M1).filter (fun m : ℕ => dn (((m : ℝ) * (d : ℝ) + (a d : ℝ)) / 2 ^ lam) ≤ (2 : ℝ)⁻¹ ^ τ)).card : ℝ)
      ≤ 5 / 2 ^ τ + 5 * τ / 2 ^ lam + 5 / 2 ^ k + 10 * lam / M1 + 10 * lam * 2 ^ lam / 2 ^ Lstar

open DigitSums.D8RowB2b in
/-- **Lemma `pviv-lem:parity_trunc` (b) (dilation)**: for `0 ≤ v < L`, `n' = ⌊n/2^v⌋`,
`L' = L - v`: `C(2^v u) = C'(u)`, where `C'` is `C` built from `n'` and `L'`. -/
theorem parity_trunc_b (n L v u : ℕ) (hv : v < L) :
    Cb n L (2 ^ v * u) = Cb (n / 2 ^ v) (L - v) u := by
  unfold Cb
  have hsplit : Ico 1 L = Ico 1 (v + 1) ∪ Ico (v + 1) L := by
    ext j; simp only [mem_Ico, mem_union]; omega
  rw [hsplit, sum_union (by rw [disjoint_left]; intro j h1 h2; simp only [mem_Ico] at h1 h2; omega)]
  have hlow : ∑ j ∈ Ico 1 (v + 1), bor n j (2 ^ v * u) = 0 := by
    apply sum_eq_zero; intro j hj
    have hj' : j ≤ v := by simp only [mem_Ico] at hj; omega
    unfold bor
    have : (2 ^ v * u) % 2 ^ j = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      exact Dvd.dvd.mul_right (pow_dvd_pow 2 hj') u
    rw [this]; simp
  rw [hlow, zero_add]
  rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range, show L - (v + 1) = L - v - 1 by omega]
  apply sum_congr rfl; intro i _
  unfold bor
  have hpow : 2 ^ (v + 1 + i) = 2 ^ v * 2 ^ (1 + i) := by rw [← pow_add]; ring_nf
  have hn : n % 2 ^ (v + 1 + i) = n % 2 ^ v + 2 ^ v * ((n / 2 ^ v) % 2 ^ (1 + i)) := by
    rw [hpow, Nat.mod_mul]
  have hu : (2 ^ v * u) % 2 ^ (v + 1 + i) = 2 ^ v * (u % 2 ^ (1 + i)) := by
    rw [hpow, Nat.mul_mod_mul_left]
  rw [hn, hu]
  have hr : n % 2 ^ v < 2 ^ v := Nat.mod_lt _ (by positivity)
  have hP : 0 < 2 ^ v := by positivity
  have hiff : n % 2 ^ v + 2 ^ v * ((n / 2 ^ v) % 2 ^ (1 + i)) < 2 ^ v * (u % 2 ^ (1 + i)) ↔
      (n / 2 ^ v) % 2 ^ (1 + i) < u % 2 ^ (1 + i) := by
    constructor
    · intro h
      by_contra hc; rw [not_lt] at hc
      have := Nat.mul_le_mul_left (2 ^ v) hc
      omega
    · intro h
      have := Nat.mul_le_mul_left (2 ^ v) (show (n / 2 ^ v) % 2 ^ (1 + i) + 1 ≤ u % 2 ^ (1 + i) by omega)
      rw [mul_add, mul_one] at this
      omega
  by_cases h : (n / 2 ^ v) % 2 ^ (1 + i) < u % 2 ^ (1 + i)
  · rw [if_pos (hiff.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]

end DigitSums.D8RowB2e

#print axioms DigitSums.D8RowB2e.twN_mul
#print axioms DigitSums.D8RowB2e.twN_le_interval
#print axioms DigitSums.D8RowB2e.twN_one
#print axioms DigitSums.D8RowB2e.twN_of_W
#print axioms DigitSums.D8RowB2e.parseval
#print axioms DigitSums.D8RowB2e.twN_sqrt
#print axioms DigitSums.D8RowB2e.W_le_lift
#print axioms DigitSums.D8RowB2e.lemmaR_W
#print axioms DigitSums.D8RowB2e.lemmaR_le_paper
#print axioms DigitSums.D8RowB2e.W_translate
#print axioms DigitSums.D8RowB2e.parity_trunc_b
