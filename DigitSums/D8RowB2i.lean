import Mathlib
import DigitSums.D8RowB2h

/-!
# D8 Row 3, continued (L002, part 2): Lemma `pviv-lem:typeI` (Twisted Type I bound on `W₁`)

Paper: `notes/round4-2026-11-25/papers-staging/D8-central-without-note/central_without_the_note.tex`
(md5 `4d803d324a8d7a96e925c1dcff3da829`), Subsection `pv-sec-inputv`, Lemma `pviv-lem:typeI`.

Proves:
* `fT_div_two_pow`: `fT (n / 2^v) (L - v) (σ - v) (σ - v + ρ) = fT n L σ (σ + ρ)`.
* `corr_Cb_le`: borrow-truncation + complete-period bound for one Type I correlation of `(-1)^{C'(a' b)}`.
* `typeI_single_bound`: for fixed `1 ≤ a ≤ U` and `1 ≤ t ≤ (n - 1) / a`,
  `‖∑_{1 ≤ b ≤ t} (-1)^{C(ab)} e(ϑ a b)‖ ≤ 10 * (n / a) * (exp(-2^{-20} M) + 2^{-ρ/2} + 2^{-τ/4})`.
* `lemma_typeI`: **Paper: D8 Subsection 6.1, Lemma `pviv-lem:typeI`**, fully proved with explicit
  absolute constant `10` (for `L ≥ 200` and all `ρ, τ, M ≥ 1`, including the trivial small cases).
-/

set_option autoImplicit false

namespace DigitSums.D8RowB2i

open Finset ComplexConjugate DigitSums.D8Interfaces DigitSums.ClassicalIneq DigitSums.D8Analytic
  DigitSums.D8Exhaustive DigitSums.D8Coverage DigitSums.D8RowB2 DigitSums.D8RowB2b
  DigitSums.D8RowB2e DigitSums.D8RowB2g DigitSums.D8RowB2h DigitSums.D8Windows
  DigitSums.D8Windows2 DigitSums.D8Windows3 DigitSums.D8Windows4 DigitSums.D8Windows5

/-! ## Helpers: bit shift invariance of `fT`, periodicity of `Vl`, and `Gcount` lower bound -/

theorem bit_div_two_pow (n v j : ℕ) : DigitSums.bit (n / 2 ^ v) j = DigitSums.bit n (j + v) := by
  unfold DigitSums.bit
  rw [Nat.div_div_eq_div_mul, ← pow_add, add_comm v j]

/-- Shifting `n` right by `2^v` shifts the transition count `fT` down by `v`. -/
theorem fT_div_two_pow (n L v σ ρ : ℕ) (hvσ : v ≤ σ) (hσL : σ + ρ ≤ L) :
    fT (n / 2 ^ v) (L - v) (σ - v) (σ - v + ρ) = fT n L σ (σ + ρ) := by
  unfold fT Tp
  apply Finset.card_bij (fun p _ => p + v)
  · intro p hp
    simp only [mem_filter, mem_range] at hp ⊢
    obtain ⟨hp1, hp2, hp3, hp4⟩ := hp
    refine ⟨by omega, ?_, ?_, ?_⟩
    · have : σ - v ≤ p := by exact_mod_cast hp2
      exact_mod_cast (by omega : σ ≤ p + v)
    · have : p < σ - v + ρ := by exact_mod_cast hp3
      exact_mod_cast (by omega : p + v < σ + ρ)
    · refine ⟨by omega, ?_⟩
      have hbit := hp4.2
      rwa [bit_div_two_pow, bit_div_two_pow, show p + 1 + v = p + v + 1 by omega] at hbit
  · intro p1 _ p2 _ h; omega
  · intro q hq
    simp only [mem_filter, mem_range] at hq
    obtain ⟨hq1, hq2, hq3, hq4⟩ := hq
    have hq2' : σ ≤ q := by exact_mod_cast hq2
    have hq3' : q < σ + ρ := by exact_mod_cast hq3
    refine ⟨q - v, ?_, by omega⟩
    simp only [mem_filter, mem_range]
    refine ⟨by omega, ?_, ?_, ?_⟩
    · exact_mod_cast (by omega : σ - v ≤ q - v)
    · exact_mod_cast (by omega : q - v < σ - v + ρ)
    · refine ⟨by omega, ?_⟩
      rw [bit_div_two_pow, bit_div_two_pow, show q - v + v = q by omega,
        show q - v + 1 + v = q + 1 by omega]
      exact hq4.2

/-- `Tp n' L' σ' (σ' + ρ) ≤ TW n' σ' ρ` (in fact equal when `σ' + ρ ≤ L' - 1`). -/
theorem fT_le_TW (n' L' σ' ρ : ℕ) :
    fT n' L' σ' (σ' + ρ) ≤ TW n' L' σ' ρ := by
  unfold fT TW
  exact le_rfl

theorem Vl_periodic (n lam y t : ℕ) : Vl n lam (y + 2 ^ lam * t) = Vl n lam y := by
  unfold Vl
  congr 1
  apply sum_congr rfl; intro j hj
  have hj' : j < lam := (mem_Ico.1 hj).2
  unfold bor
  obtain ⟨k, hk⟩ := pow_dvd_pow 2 hj'.le
  rw [hk, mul_assoc, Nat.add_mul_mod_self_left]

theorem norm_Vl (n lam y : ℕ) : ‖Vl n lam y‖ = 1 := by
  unfold Vl; rw [norm_pow, norm_neg, norm_one, one_pow]

theorem norm_neg_one_pow (k : ℕ) : ‖(-1 : ℂ) ^ k‖ = 1 := by
  rw [norm_pow, norm_neg, norm_one, one_pow]

/-! ## Part 1: Borrow truncation + complete periods for one Type I correlation -/

/-- **One truncated correlation of `(-1)^{C'(m b)}`**: for odd `m`, `1 ≤ lam ≤ L'`, `h = m * e`,
`h < B`:
`‖∑_{1 ≤ k ≤ t, k + e ≤ t} (-1)^{C'(m(k+e))} * (-1)^{C'(mk)}‖`
`≤ t * ‖DI (1/2) lam n' (m * e)‖ + e + 2 * (⌊(t+1)/2^lam⌋ * (2 * B) + 2^lam) + 2^lam + 2`. -/
theorem corr_Cb_le (n' L' lam m t e B : ℕ) (hm : m % 2 = 1) (hlam : 1 ≤ lam) (hlamL : lam ≤ L')
    (hB : m * e < B) :
    ‖∑ k ∈ Ico 1 (t + 1), (if k + e ≤ t then (-1 : ℂ) ^ Cb n' L' (m * (k + e)) else 0) *
        (-1 : ℂ) ^ Cb n' L' (m * k)‖ ≤
      t * ‖DI (1 / 2) lam n' (m * e)‖ +
        (e + 2 * ((((t + 1) / 2 ^ lam : ℕ) : ℝ) * (2 * B) + 2 ^ lam) + 2 ^ lam + 2) := by
  set h := m * e
  set A : ℕ → ℂ := fun k => (if k + e ≤ t then (-1 : ℂ) ^ Cb n' L' (m * (k + e)) else 0) *
      (-1 : ℂ) ^ Cb n' L' (m * k)
  set A' : ℕ → ℂ := fun k => (-1 : ℂ) ^ Cb n' L' (m * k + h) * (-1 : ℂ) ^ Cb n' L' (m * k)
  set B' : ℕ → ℂ := fun k => Vl n' lam (m * k + h) * Vl n' lam (m * k)
  -- (a) boundary terms `k + e > t`
  have ha : ‖∑ k ∈ Ico 1 (t + 1), A k - ∑ k ∈ Ico 1 (t + 1), A' k‖ ≤ e := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ k ∈ Ico 1 (t + 1), (if k + e ≤ t then (0 : ℝ) else 1) := by
          apply sum_le_sum; intro k _
          simp only [A, A']
          split_ifs with hk
          · rw [show m * (k + e) = m * k + h by simp only [h]; ring, sub_self, norm_zero]
          · rw [zero_mul, zero_sub, norm_neg, norm_mul, norm_neg_one_pow, norm_neg_one_pow, mul_one]
      _ ≤ e := by
          rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one]
          have : ((Ico 1 (t + 1)).filter (fun k => ¬ k + e ≤ t)).card ≤ e := by
            calc _ ≤ (Ico (t + 1 - e) (t + 1)).card := by
                  apply card_le_card; intro k hk
                  simp only [mem_filter, mem_Ico] at hk ⊢; omega
              _ ≤ e := by simp; omega
          exact_mod_cast this
  -- (b) borrow truncation via `parity_trunc_c_prod`
  have htrunc : ∀ y0, Good n' lam B y0 →
      (-1 : ℂ) ^ Cb n' L' (y0 + h) * (-1 : ℂ) ^ Cb n' L' y0 = Vl n' lam (y0 + h) * Vl n' lam y0 := by
    intro y0 hg
    have hP := parity_trunc_c_prod (Finset.univ : Finset (Fin 2)) (by decide) n' L' lam B y0
      ![h, 0] (fun ω _ => by fin_cases ω <;> simp [hB]; omega) hlam hlamL (by unfold Good at hg; omega) hg.2
    simpa [Fin.prod_univ_two] using hP
  have hb : ‖∑ k ∈ Ico 1 (t + 1), A' k - ∑ k ∈ Ico 1 (t + 1), B' k‖ ≤
      2 * ((((t + 1) / 2 ^ lam : ℕ) : ℝ) * (2 * B) + 2 ^ lam) := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ k ∈ Ico 1 (t + 1), 2 * (if Good n' lam B (m * k) then (0 : ℝ) else 1) := by
          apply sum_le_sum; intro k _
          simp only [A', B']
          split_ifs with hk
          · rw [htrunc (m * k) hk, sub_self, norm_zero]; norm_num
          · refine (norm_sub_le _ _).trans (le_of_eq ?_)
            rw [norm_mul, norm_mul, norm_neg_one_pow, norm_neg_one_pow, norm_Vl, norm_Vl]; norm_num
      _ ≤ ∑ k ∈ range (t + 1), 2 * (if Good n' lam B (m * k) then (0 : ℝ) else 1) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro k hk; simp only [mem_Ico, mem_range] at hk ⊢; omega
          · intro k _ _; split_ifs <;> norm_num
      _ ≤ _ := by
          rw [← mul_sum]
          have := sum_bad n' lam B m t hm
          linarith
  -- (c) complete periods
  set g : ℕ → ℂ := fun y => Vl n' lam (y + h) * Vl n' lam y
  have hgper : ∀ y q, g (y + 2 ^ lam * q) = g y := by
    intro y q; simp only [g]
    rw [show y + 2 ^ lam * q + h = (y + h) + 2 ^ lam * q by ring, Vl_periodic, Vl_periodic]
  have hgn : ∀ y, ‖g y‖ ≤ 1 := by
    intro y; simp only [g]; rw [norm_mul, norm_Vl, norm_Vl]; norm_num
  have hsumg : ∑ Y ∈ range (2 ^ lam), g Y = (2 ^ lam : ℂ) * DI (1 / 2) lam n' h := by
    rw [← avg_Vl_typeI_eq_DI n' lam h hlam, ← mul_assoc]
    have : (2 ^ lam : ℂ) * ((1 / (2 ^ lam : ℕ) : ℝ) : ℂ) = 1 := by push_cast; field_simp
    rw [this, one_mul]
  have hc : ‖∑ k ∈ Ico 1 (t + 1), B' k‖ ≤ t * ‖DI (1 / 2) lam n' h‖ + 2 ^ lam + 2 := by
    have e1 : ∑ k ∈ Ico 1 (t + 1), B' k = ∑ j ∈ range (t + 1), g (m * j) - g 0 := by
      rw [sum_range_succ', sum_Ico_eq_sum_range]
      simp only [g, B', mul_zero, add_sub_cancel_right]
      refine sum_congr rfl (fun k _ => ?_)
      rw [show m * (k + 1) = m * (1 + k) by ring]
    rw [e1]
    have hP := norm_sum_periodic g lam m (t + 1) hm hgper hgn
    rw [hsumg, norm_mul] at hP
    have hDI : ‖DI (1 / 2) lam n' h‖ ≤ 1 := by
      have : ‖∑ Y ∈ range (2 ^ lam), g Y‖ ≤ 2 ^ lam := by
        refine (norm_sum_le _ _).trans ((sum_le_sum (fun Y _ => hgn Y)).trans ?_); simp
      rw [hsumg, norm_mul] at this
      have h3 : ‖(2 ^ lam : ℂ)‖ = 2 ^ lam := by simp
      rw [h3] at this
      have h4 : (0 : ℝ) < 2 ^ lam := by positivity
      nlinarith
    have hq : (((t + 1) / 2 ^ lam : ℕ) : ℝ) * ‖(2 ^ lam : ℂ)‖ ≤ t + 1 := by
      have h3 : ‖(2 ^ lam : ℂ)‖ = 2 ^ lam := by simp
      rw [h3]; exact_mod_cast Nat.div_mul_le_self (t + 1) (2 ^ lam)
    have hD0 : 0 ≤ ‖DI (1 / 2) lam n' h‖ := norm_nonneg _
    calc _ ≤ ‖∑ j ∈ range (t + 1), g (m * j)‖ + ‖g 0‖ := norm_sub_le _ _
      _ ≤ ((((t + 1) / 2 ^ lam : ℕ) : ℝ) * (‖(2 ^ lam : ℂ)‖ * ‖DI (1 / 2) lam n' h‖) + 2 ^ lam) + 1 :=
          add_le_add hP (hgn 0)
      _ ≤ (t + 1) * ‖DI (1 / 2) lam n' h‖ + 2 ^ lam + 1 := by
          have := mul_le_mul_of_nonneg_right hq hD0; nlinarith
      _ ≤ _ := by nlinarith
  calc ‖∑ k ∈ Ico 1 (t + 1), A k‖
      ≤ ‖∑ k ∈ Ico 1 (t + 1), A k - ∑ k ∈ Ico 1 (t + 1), A' k‖ +
        ‖∑ k ∈ Ico 1 (t + 1), A' k - ∑ k ∈ Ico 1 (t + 1), B' k‖ +
        ‖∑ k ∈ Ico 1 (t + 1), B' k‖ := by
        refine le_trans (le_of_eq ?_) norm_add₃_le
        rw [sub_add_sub_cancel, sub_add_cancel]
    _ ≤ _ := by linarith

/-! ## Part 2: Single-`a` twisted Type I bound -/

theorem one_sub_pow_le_exp {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    (1 - x) ^ k ≤ Real.exp (-(x * k)) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  calc (1 - x) ^ k ≤ Real.exp (-x) ^ k := pow_le_pow_left₀ (by linarith) h1 k
    _ = Real.exp (-(x * k)) := by rw [← Real.exp_natCast_mul]; congr 1; ring

set_option maxHeartbeats 800000 in
/-- **Single-`a` twisted Type I bound** (core of Lemma `pviv-lem:typeI`).
For `L ≥ 200`, `n ∈ [2^{L-1}, 2^L)`, `ρ ≥ 24`, `τ ≥ 4`, `M ≥ 48`, `c2L3 L ≤ σ₁`,
`2τ + 2 ≤ ρ`, `σ₁ + 2ρ ≤ σ₂`, `σ₂ + ρ + 40ρ ≤ L`, `M ≤ fT n L σ₁ (σ₁ + ρ)`,
`1 ≤ a ≤ 2^{L - σ₁ - ρ - 2τ}`, `1 ≤ t ≤ (n - 1) / a`, and any `ϑ : ℝ`:
`‖∑_{1 ≤ b ≤ t} (-1)^{C(ab)} e(ϑ a b)‖ ≤ 16 * ((n : ℝ) / a) * (exp(-2^{-20} M) + 2^{-ρ/2} + 2^{-τ/4})`. -/
theorem typeI_single_bound (L n τ ρ σ1 σ2 M a t : ℕ) (ϑ : ℝ)
    (hL : 200 ≤ L) (hn : InRange n L)
    (hρ24 : 24 ≤ ρ) (hτ4 : 4 ≤ τ) (hM48 : 48 ≤ M)
    (hσ1 : c2L3 L ≤ σ1) (h2τ : 2 * τ + 2 ≤ ρ) (hσ12 : σ1 + 2 * ρ ≤ σ2)
    (hE' : σ2 + ρ + 40 * ρ ≤ L) (hW1 : M ≤ fT n L σ1 (σ1 + ρ))
    (ha1 : 1 ≤ a) (haU : a ≤ 2 ^ (L - σ1 - ρ - 2 * τ))
    (ht1 : 1 ≤ t) (htx : t ≤ (n - 1) / a) :
    ‖∑ b ∈ Icc 1 t, (-1 : ℂ) ^ Cb n L (a * b) * eC (ϑ * ((a * b : ℕ) : ℝ))‖ ≤
      16 * ((n : ℝ) / a) *
        (Real.exp (-(2 ^ (-20 : ℤ) * M)) + (2 : ℝ) ^ (-(ρ : ℝ) / 2) + (2 : ℝ) ^ (-(τ : ℝ) / 4)) := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
  have hta : (t : ℝ) ≤ (n : ℝ) / a := by
    rw [le_div_iff₀ ha0]
    have : t * a ≤ n - 1 := Nat.le_trans (Nat.mul_le_mul_right a htx) (Nat.div_mul_le_self _ _)
    have : (t * a : ℕ) ≤ n := by omega
    exact_mod_cast this
  have hE1 : 0 ≤ Real.exp (-(2 ^ (-20 : ℤ) * M)) := (Real.exp_pos _).le
  have hE2 : 0 ≤ (2 : ℝ) ^ (-(ρ : ℝ) / 2) := by positivity
  have hE3 : 0 ≤ (2 : ℝ) ^ (-(τ : ℝ) / 4) := by positivity
  set τ' := τ / 2 with hτ'def
  have hτ'2 : 2 ≤ τ' := by omega
  have hτ'le : (τ : ℝ) / 4 ≤ (τ' : ℝ) / 2 + 1 / 4 := by
    have : τ ≤ 2 * τ' + 1 := by omega
    have : (τ : ℝ) ≤ 2 * (τ' : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hpow_τ' : (2 : ℝ) ^ (-(τ' : ℝ) / 2) ≤ 2 * (2 : ℝ) ^ (-(τ : ℝ) / 4) := by
    calc (2 : ℝ) ^ (-(τ' : ℝ) / 2)
        ≤ (2 : ℝ) ^ (1 / 4 - (τ : ℝ) / 4) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(τ : ℝ) / 4) := by
          rw [sub_eq_add_neg, Real.rpow_add (by norm_num), ← neg_div]
      _ ≤ 2 * (2 : ℝ) ^ (-(τ : ℝ) / 4) := by
          apply mul_le_mul_of_nonneg_right _ hE3
          calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := by simp
  -- Short vs long `t`
  set Na := (n - 1) / a with hNadef
  by_cases hshort : (t : ℝ) ≤ (Na : ℝ) * (2 : ℝ) ^ (-(τ' : ℝ))
  · -- Short `t`: trivial bound `‖∑‖ ≤ t ≤ (n / a) * 2^{-τ'} ≤ 2 * (n / a) * 2^{-τ/4}`
    have htriv : ‖∑ b ∈ Icc 1 t, (-1 : ℂ) ^ Cb n L (a * b) * eC (ϑ * ((a * b : ℕ) : ℝ))‖ ≤ t := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      calc ∑ b ∈ Icc 1 t, ‖(-1 : ℂ) ^ Cb n L (a * b) * eC (ϑ * ((a * b : ℕ) : ℝ))‖
          = ∑ _b ∈ Icc 1 t, (1 : ℝ) := by
            apply sum_congr rfl; intro b _
            rw [norm_mul, norm_neg_one_pow, norm_eC, mul_one]
        _ = t := by simp
    have hNa : (Na : ℝ) ≤ (n : ℝ) / a := by
      rw [le_div_iff₀ ha0]
      have : Na * a ≤ n := Nat.le_trans (Nat.div_mul_le_self _ _) (by omega)
      exact_mod_cast this
    have h2τ' : (2 : ℝ) ^ (-(τ' : ℝ)) ≤ (2 : ℝ) ^ (-(τ' : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [show (0 : ℝ) ≤ τ' by positivity])
    calc ‖∑ b ∈ Icc 1 t, (-1 : ℂ) ^ Cb n L (a * b) * eC (ϑ * ((a * b : ℕ) : ℝ))‖
        ≤ t := htriv
      _ ≤ (Na : ℝ) * (2 : ℝ) ^ (-(τ' : ℝ)) := hshort
      _ ≤ ((n : ℝ) / a) * (2 : ℝ) ^ (-(τ' : ℝ) / 2) :=
          mul_le_mul hNa h2τ' (by positivity) (by positivity)
      _ ≤ ((n : ℝ) / a) * (2 * (2 : ℝ) ^ (-(τ : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left hpow_τ' (by positivity)
      _ ≤ 16 * ((n : ℝ) / a) *
            (Real.exp (-(2 ^ (-20 : ℤ) * M)) + (2 : ℝ) ^ (-(ρ : ℝ) / 2) + (2 : ℝ) ^ (-(τ : ℝ) / 4)) := by
          have hfac : 2 * (2 : ℝ) ^ (-(τ : ℝ) / 4) ≤
              16 * (Real.exp (-(2 ^ (-20 : ℤ) * M)) + (2 : ℝ) ^ (-(ρ : ℝ) / 2) + (2 : ℝ) ^ (-(τ : ℝ) / 4)) := by
            have hle : (2 : ℝ) ^ (-(τ : ℝ) / 4) ≤
                Real.exp (-(2 ^ (-20 : ℤ) * M)) + (2 : ℝ) ^ (-(ρ : ℝ) / 2) + (2 : ℝ) ^ (-(τ : ℝ) / 4) :=
              le_add_of_nonneg_left (by positivity)
            linarith
          have hmul := mul_le_mul_of_nonneg_left hfac (show (0 : ℝ) ≤ (n : ℝ) / a by positivity)
          linarith
  -- Long `t`: `t > Na * 2^{-τ'}`
  push Not at hshort
  -- Write `a = 2^v * a'` with `a'` odd
  set v := a.factorization 2 with hvdef
  set a' := a / 2 ^ v with ha'def
  have ha_eq : a = 2 ^ v * a' := (Nat.ordProj_mul_ordCompl_eq_self a 2).symm
  have ha'odd : a' % 2 = 1 := by
    have hndvd : ¬ 2 ∣ a' := Nat.not_dvd_ordCompl Nat.prime_two (by omega : a ≠ 0)
    rw [Nat.dvd_iff_mod_eq_zero] at hndvd
    omega
  have ha'1 : 1 ≤ a' := by
    have : a' ≠ 0 := by intro h; rw [h] at ha'odd; norm_num at ha'odd
    exact Nat.pos_of_ne_zero this
  set μ' := if a' = 1 then 0 else Nat.log 2 (a' - 1) + 1 with hμ'def
  have hμ'1 : 2 ^ μ' < 2 * a' := by
    rw [hμ'def]; split_ifs with h1
    · rw [h1]; norm_num
    · rw [pow_succ']
      have := Nat.pow_log_le_self 2 (show a' - 1 ≠ 0 by omega)
      omega
  have hμ'2 : a' ≤ 2 ^ μ' := by
    rw [hμ'def]; split_ifs with h1
    · rw [h1]; norm_num
    · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (a' - 1)
      omega
  -- `v + μ' ≤ L - σ₁ - ρ - 2τ`
  have hvμ' : v + μ' ≤ L - σ1 - ρ - 2 * τ := by
    have h1 : 2 ^ (v + μ') < 2 * a := by
      rw [pow_add, ha_eq]; nlinarith [show 0 < 2 ^ v by positivity]
    have h2 : 2 ^ (v + μ') < 2 ^ (L - σ1 - ρ - 2 * τ + 1) := by
      rw [pow_succ']; omega
    have h3 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h2
    omega
  -- `c2L3 L ≤ σ₁` gives `2 * L ≤ 3 * σ₁`
  have h2L3σ : 2 * L ≤ 3 * σ1 := by
    have h1 : 2 * (L : ℝ) / 3 ≤ c2L3 L := Nat.le_ceil _
    have h2 : (c2L3 L : ℝ) ≤ σ1 := by exact_mod_cast hσ1
    have h3 : 2 * (L : ℝ) ≤ 3 * (σ1 : ℝ) := by linarith
    exact_mod_cast h3
  have hvL : v < L := by omega
  have hμ'σ' : μ' ≤ σ1 - v := by omega
  set n' := n / 2 ^ v with hn'def
  set L' := L - v with hL'def
  set σ1' := σ1 - v with hσ1'def
  set lam := σ1' + ρ + τ' with hlamdef
  have hlam1 : 1 ≤ lam := by omega
  have hlamL' : lam ≤ L' := by omega
  -- Lower bound on `Na` and `t`: `n - 1 ≥ 2^{L-2}`, `Na ≥ 2^{σ₁ + ρ + 2τ - 2}`
  have hn_ge : 2 ^ (L - 1) ≤ n := hn.1
  have hNa_ge : 2 ^ (σ1 + ρ + 2 * τ - 2) ≤ Na := by
    have ha_pow : a ≤ 2 ^ (L - σ1 - ρ - 2 * τ) := haU
    have hmul : 2 ^ (σ1 + ρ + 2 * τ - 2) * a ≤ n - 1 := by
      calc 2 ^ (σ1 + ρ + 2 * τ - 2) * a
          ≤ 2 ^ (σ1 + ρ + 2 * τ - 2) * 2 ^ (L - σ1 - ρ - 2 * τ) :=
            Nat.mul_le_mul_left _ ha_pow
        _ = 2 ^ (L - 2) := by rw [← pow_add]; congr 1; omega
        _ ≤ n - 1 := by
            have : 2 * 2 ^ (L - 2) = 2 ^ (L - 1) := by
              rw [← pow_succ']; congr 1; omega
            have : 1 ≤ 2 ^ (L - 2) := Nat.one_le_two_pow
            omega
    exact (Nat.le_div_iff_mul_le ha1).2 hmul
  -- `2^{lam + τ - 2} ≤ t`
  have ht_ge_lam : 2 ^ (lam + τ - 2) ≤ t := by
    have h1 : (2 : ℝ) ^ (σ1 + ρ + 2 * τ - 2) * (2 : ℝ) ^ (-(τ' : ℝ)) < t := by
      have hNa' : ((2 ^ (σ1 + ρ + 2 * τ - 2) : ℕ) : ℝ) ≤ Na := by exact_mod_cast hNa_ge
      push_cast at hNa'
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hNa' (by positivity)) hshort
    have h2 : (2 : ℝ) ^ (lam + τ - 2) ≤ (2 : ℝ) ^ (σ1 + ρ + 2 * τ - 2) * (2 : ℝ) ^ (-(τ' : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have : lam + τ - 2 + τ' ≤ σ1 + ρ + 2 * τ - 2 := by omega
      have hcast : ((lam + τ - 2 + τ' : ℕ) : ℝ) ≤ ((σ1 + ρ + 2 * τ - 2 : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at hcast; linarith
    have h3 : ((2 ^ (lam + τ - 2) : ℕ) : ℝ) < (t : ℝ) := by push_cast; linarith
    exact_mod_cast h3.le
  -- `2^lam ≤ 4 * t * 2^{-τ'}` and `d * R ≤ t`
  set d := 2 ^ (σ1' - μ') with hddef
  set R := 2 ^ ρ with hRdef
  have hR1 : 1 ≤ R := Nat.one_le_two_pow
  have hdR : d * R ≤ t := by
    calc d * R = 2 ^ (σ1' - μ' + ρ) := by rw [pow_add]
      _ ≤ 2 ^ (lam + τ - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ t := ht_ge_lam
  -- Dilation: `(-1)^{C(a*b)} = (-1)^{C'(a'*b)}`
  have hdil : ∀ b, (-1 : ℂ) ^ Cb n L (a * b) = (-1 : ℂ) ^ Cb n' L' (a' * b) := by
    intro b
    rw [ha_eq, mul_assoc, parity_trunc_b n L v (a' * b) hvL]
  -- Apply `lemma_wg15_V` to `w(k) = (-1)^{C'(a' k)} e(ϑ a k)` on `[1, 1 + t)`
  set w : ℤ → ℂ := fun k =>
    if 1 ≤ k ∧ k ≤ t then (-1 : ℂ) ^ Cb n' L' (a' * k.toNat) * eC (ϑ * ((a * k.toNat : ℕ) : ℝ))
    else 0 with hwdef
  have hw0 : ∀ k, k ∉ Ico (1 : ℤ) (1 + t) → w k = 0 := by
    intro k hk; simp only [mem_Ico, not_and_or, not_le, not_lt] at hk
    simp only [hwdef]; rw [if_neg]; omega
  have hS : ∑ b ∈ Icc 1 t, (-1 : ℂ) ^ Cb n L (a * b) * eC (ϑ * ((a * b : ℕ) : ℝ)) =
      ∑ k ∈ Ico (1 : ℤ) (1 + t), w k := by
    rw [sum_Ico_int, ← Finset.Ico_add_one_right_eq_Icc]
    refine sum_congr rfl (fun k hk => ?_)
    simp only [mem_Ico] at hk
    simp only [hwdef, Int.toNat_natCast, hdil k]
    rw [if_pos (by omega)]
  have hV := lemma_wg15_V w 1 t d R hR1 hdR hw0
  have hB := UstarTools.vdc_bracket_le_abs (Ico (1 : ℤ) (1 + t)) w d R
  have hw2 : ∑ k ∈ Ico (1 : ℤ) (1 + t), ‖w k‖ ^ 2 = t := by
    rw [sum_Ico_int]
    rw [sum_congr rfl (fun k hk => by
      simp only [mem_Ico] at hk
      simp only [hwdef, Int.toNat_natCast]
      rw [if_pos (by omega), norm_mul, norm_neg_one_pow, norm_eC]; norm_num
      : ∀ k ∈ Ico 1 (t + 1), ‖w (k : ℤ)‖ ^ 2 = (1 : ℝ))]
    simp
  -- Each correlation pulls out the linear phase `eC (ϑ * a * d * r)` and uses `corr_Cb_le`
  have hcorr : ∀ r ∈ Ico 1 R, ‖∑ k ∈ Ico (1 : ℤ) (1 + t), w (k + d * r) * conj (w k)‖ ≤
      t * ‖DI (1 / 2) lam n' (a' * (d * r))‖ + 15 * (t : ℝ) * (2 : ℝ) ^ (-(τ' : ℝ)) := by
    intro r hr
    have hr' := mem_Ico.1 hr
    -- Rewrite the correlation pulling out `eC (ϑ * (a * (d * r)))`
    have epull : ∑ k ∈ Ico (1 : ℤ) (1 + t), w (k + d * r) * conj (w k) =
        eC (ϑ * ((a * (d * r) : ℕ) : ℝ)) *
          ∑ k ∈ Ico 1 (t + 1), (if k + d * r ≤ t then (-1 : ℂ) ^ Cb n' L' (a' * (k + d * r)) else 0) *
            (-1 : ℂ) ^ Cb n' L' (a' * k) := by
      rw [sum_Ico_int, mul_sum]
      refine sum_congr rfl (fun k hk => ?_)
      simp only [mem_Ico] at hk
      simp only [hwdef]
      rw [if_pos (show 1 ≤ (k : ℤ) ∧ (k : ℤ) ≤ t by omega), Int.toNat_natCast]
      have hto : ((k : ℤ) + (d : ℤ) * r).toNat = k + d * r := by
        rw [show (k : ℤ) + (d : ℤ) * r = ((k + d * r : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
      have hconj_neg1 : ∀ m : ℕ, conj ((-1 : ℂ) ^ m) = (-1 : ℂ) ^ m := fun m => by
        rw [map_pow, map_neg, map_one]
      by_cases hc : k + d * r ≤ t
      · rw [if_pos hc, if_pos (by constructor <;> push_cast <;> omega), hto, map_mul, hconj_neg1,
          D8RowB2e.conj_eC]
        have he : eC (ϑ * ((a * (k + d * r) : ℕ) : ℝ)) * eC (-(ϑ * ((a * k : ℕ) : ℝ))) =
            eC (ϑ * ((a * (d * r) : ℕ) : ℝ)) := by
          rw [← eC_add]; congr 1; push_cast; ring
        calc (-1 : ℂ) ^ Cb n' L' (a' * (k + d * r)) * eC (ϑ * ((a * (k + d * r) : ℕ) : ℝ)) *
              ((-1 : ℂ) ^ Cb n' L' (a' * k) * eC (-(ϑ * ((a * k : ℕ) : ℝ))))
            = (eC (ϑ * ((a * (k + d * r) : ℕ) : ℝ)) * eC (-(ϑ * ((a * k : ℕ) : ℝ)))) *
              ((-1 : ℂ) ^ Cb n' L' (a' * (k + d * r)) * (-1 : ℂ) ^ Cb n' L' (a' * k)) := by ring
          _ = _ := by rw [he]
      · rw [if_neg hc, if_neg (by push_cast; omega)]; simp
    rw [epull, norm_mul, norm_eC, one_mul]
    set B := 2 ^ (lam - τ') with hBdef
    have hltB : a' * (d * r) < B := by
      have h1 : a' * d ≤ 2 ^ σ1' := by
        calc a' * d ≤ 2 ^ μ' * 2 ^ (σ1' - μ') := Nat.mul_le_mul_right _ hμ'2
          _ = 2 ^ σ1' := by rw [← pow_add]; congr 1; omega
      calc a' * (d * r) = (a' * d) * r := by ring
        _ < 2 ^ σ1' * 2 ^ ρ := Nat.mul_lt_mul_of_le_of_lt h1 hr'.2 (by positivity)
        _ = B := by rw [← pow_add, hBdef]; congr 1; omega
    have hc := corr_Cb_le n' L' lam a' t (d * r) B ha'odd hlam1 hlamL' hltB
    refine hc.trans (add_le_add le_rfl ?_)
    -- Bound the truncation/period error by `15 * t * 2^{-τ'}`
    have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht1
    have h2lam_le : (2 : ℝ) ^ lam ≤ (t : ℝ) * (2 : ℝ) ^ (-(τ' : ℝ)) * 4 := by
      have h1 : 2 ^ (lam + τ' - 2) ≤ t := by
        calc 2 ^ (lam + τ' - 2) ≤ 2 ^ (lam + τ - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ ≤ t := ht_ge_lam
      have h1' : (2 : ℝ) ^ (lam + τ' - 2) ≤ t := by exact_mod_cast h1
      have hpow : (2 : ℝ) ^ lam = (2 : ℝ) ^ (lam + τ' - 2) * (2 : ℝ) ^ (-(τ' : ℝ)) * 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
          ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1; have : 2 ≤ lam + τ' := by omega
        rw [Nat.cast_sub this]; push_cast; ring
      rw [hpow]
      have : 0 ≤ (2 : ℝ) ^ (-(τ' : ℝ)) * 4 := by positivity
      nlinarith
    have hdr_le : ((d * r : ℕ) : ℝ) ≤ (t : ℝ) * (2 : ℝ) ^ (-(τ' : ℝ)) := by
      have h1 : d * r ≤ B := by
        calc d * r ≤ a' * (d * r) := Nat.le_mul_of_pos_left _ ha'1
          _ ≤ B := hltB.le
      have h2 : (B : ℝ) = (2 : ℝ) ^ lam * (2 : ℝ) ^ (-(τ' : ℝ)) := by
        rw [hBdef]; push_cast
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
        congr 1; rw [Nat.cast_sub (by omega : τ' ≤ lam)]; ring
      have h3 : (2 : ℝ) ^ (-(τ' : ℝ)) ≤ 1 / 4 := by
        have hτ'2R : (2 : ℝ) ≤ τ' := by exact_mod_cast hτ'2
        calc (2 : ℝ) ^ (-(τ' : ℝ)) ≤ (2 : ℝ) ^ (-(2 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 1 / 4 := by norm_num
      have h1' : ((d * r : ℕ) : ℝ) ≤ B := by exact_mod_cast h1
      have h4 : (B : ℝ) ≤ (t : ℝ) * (2 : ℝ) ^ (-(τ' : ℝ)) := by
        rw [h2]
        have : (2 : ℝ) ^ lam * (2 : ℝ) ^ (-(τ' : ℝ)) ≤ ((t : ℝ) * (2 : ℝ) ^ (-(τ' : ℝ)) * 4) * (1 / 4) :=
          mul_le_mul h2lam_le h3 (by positivity) (by positivity)
        linarith
      linarith
    have hq_le : (((t + 1) / 2 ^ lam : ℕ) : ℝ) * (2 * (B : ℝ)) ≤ 4 * (t : ℝ) * (2 : ℝ) ^ (-(τ' : ℝ)) := by
      have hq : (((t + 1) / 2 ^ lam : ℕ) : ℝ) ≤ ((t : ℝ) + 1) / (2 : ℝ) ^ lam := by
        have := Nat.cast_div_le (α := ℝ) (m := t + 1) (n := 2 ^ lam)
        push_cast at this; exact this
      have hB2 : (B : ℝ) / (2 : ℝ) ^ lam = (2 : ℝ) ^ (-(τ' : ℝ)) := by
        rw [hBdef]; push_cast
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub (by norm_num)]
        congr 1; rw [Nat.cast_sub (by omega : τ' ≤ lam)]; ring
      have ht2 : (t : ℝ) + 1 ≤ 2 * t := by
        have : (1 : ℝ) ≤ t := by exact_mod_cast ht1
        linarith
      calc (((t + 1) / 2 ^ lam : ℕ) : ℝ) * (2 * (B : ℝ))
          ≤ ((t : ℝ) + 1) / (2 : ℝ) ^ lam * (2 * (B : ℝ)) :=
            mul_le_mul_of_nonneg_right hq (by positivity)
        _ = 2 * ((t : ℝ) + 1) * ((B : ℝ) / (2 : ℝ) ^ lam) := by ring
        _ = 2 * ((t : ℝ) + 1) * (2 : ℝ) ^ (-(τ' : ℝ)) := by rw [hB2]
        _ ≤ 2 * (2 * t) * (2 : ℝ) ^ (-(τ' : ℝ)) := by gcongr
        _ = _ := by ring
    -- `2 ≤ 2^lam / 2` since `lam ≥ 24`
    have h2_le_lam : (2 : ℝ) ≤ (2 : ℝ) ^ lam / 2 := by
      have : 4 ≤ 2 ^ lam := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ lam := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : (4 : ℝ) ≤ (2 : ℝ) ^ lam := by exact_mod_cast this
      linarith
    --Wait: `e + 2 * (4 t 2^{-τ'} + 4 t 2^{-τ'}) + 4 t 2^{-τ'} + 2 t 2^{-τ'} = 23 t 2^{-τ'}`?
    -- Actually `2^lam ≤ t * 2^{-τ'}`! Wait: `lam + τ - 2 ≥ lam + τ' + 0` (since `τ - τ' ≥ τ' ≥ 2`, so `τ - 2 ≥ τ'`!)
    -- So `2^lam ≤ t * 2^{-τ'}` WITHOUT the factor 4! Let's use THAT!
    have h2lam_tight : (2 : ℝ) ^ lam ≤ (t : ℝ) * (2 : ℝ) ^ (-(τ' : ℝ)) := by
      have h1 : 2 ^ (lam + τ') ≤ t := by
        calc 2 ^ (lam + τ') ≤ 2 ^ (lam + τ - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ ≤ t := ht_ge_lam
      have h1' : (2 : ℝ) ^ (lam + τ') ≤ t := by exact_mod_cast h1
      have hpow : (2 : ℝ) ^ lam = (2 : ℝ) ^ (lam + τ') * (2 : ℝ) ^ (-(τ' : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
        congr 1; push_cast; ring
      rw [hpow]
      exact mul_le_mul_of_nonneg_right h1' (by positivity)
    linarith
  -- Choose offset `o < 8` via `lemma_wg15_G`
  have hTW : M ≤ TW n' L' σ1' ρ := by
    calc M ≤ fT n L σ1 (σ1 + ρ) := hW1
      _ = fT n' L' σ1' (σ1' + ρ) := (fT_div_two_pow n L v σ1 ρ (by omega) (by omega)).symm
      _ ≤ TW n' L' σ1' ρ := fT_le_TW n' L' σ1' ρ
  obtain ⟨o, ho, hG⟩ := lemma_wg15_G n' L' σ1' ρ
  have hG_ge : (M : ℝ) / 16 ≤ (Gcount n' σ1' ρ o : ℝ) := by
    have h1 : ((M : ℝ) - 24) / 8 ≤ Gcount n' σ1' ρ o := by
      have : (M : ℝ) ≤ TW n' L' σ1' ρ := by exact_mod_cast hTW
      have : ((TW n' L' σ1' ρ : ℝ) - 24) / 8 ≤ Gcount n' σ1' ρ o := by
        have hG' : ((TW n' L' σ1' ρ : ℝ)) ≤ 8 * Gcount n' σ1' ρ o + 24 := by exact_mod_cast hG
        linarith
      linarith
    have hM' : (48 : ℝ) ≤ M := by exact_mod_cast hM48
    linarith
  have hE_le : (1 - (2 : ℝ)⁻¹ ^ 15) ^ Gcount n' σ1' ρ o ≤ Real.exp (-(2 ^ (-19 : ℤ) * M)) := by
    have h15_le : (2 : ℝ)⁻¹ ^ 15 ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    refine (one_sub_pow_le_exp (by positivity) h15_le _).trans ?_
    apply Real.exp_le_exp.2
    have hconst : (2 : ℝ) ^ (-19 : ℤ) = (2 : ℝ)⁻¹ ^ 15 / 16 := by
      rw [zpow_neg, show (19 : ℤ) = ((15 + 4 : ℕ) : ℤ) by rfl, zpow_natCast, pow_add,
        mul_inv, inv_pow, div_eq_mul_inv]
      norm_num
    rw [hconst, neg_le_neg_iff, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hG_ge (by positivity)
  -- Sum over `r ∈ [1, R)`
  have hsumDI := sum_EI_half_le lam n' σ1' ρ μ' o a' (by omega) ho hμ'σ' (by omega) hμ'1 hμ'2
  rw [← hRdef, ← hddef] at hsumDI
  have hRpos : (0 : ℝ) < R := by positivity
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hbr : ∑ r ∈ Ico 1 R, (1 - (r : ℝ) / R) *
        ‖∑ k ∈ Ico (1 : ℤ) (1 + t), w (k + d * r) * conj (w k)‖ ≤
      t * (2 * R * Real.exp (-(2 ^ (-19 : ℤ) * M))) + 15 * R * t * (2 : ℝ) ^ (-(τ' : ℝ)) := by
    calc _ ≤ ∑ r ∈ Ico 1 R, (t * ‖DI (1 / 2) lam n' (a' * (d * r))‖ +
            15 * (t : ℝ) * (2 : ℝ) ^ (-(τ' : ℝ))) := by
          apply sum_le_sum; intro r hr
          have hr' := mem_Ico.1 hr
          have h1 : 1 - (r : ℝ) / R ≤ 1 := by
            have : 0 ≤ (r : ℝ) / R := by positivity
            linarith
          calc _ ≤ 1 * ‖∑ k ∈ Ico (1 : ℤ) (1 + t), w (k + d * r) * conj (w k)‖ :=
                mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
            _ ≤ _ := by rw [one_mul]; exact hcorr r hr
      _ = t * ∑ r ∈ Ico 1 R, ‖DI (1 / 2) lam n' (a' * (d * r))‖ +
            ((R - 1 : ℕ) : ℝ) * (15 * t * (2 : ℝ) ^ (-(τ' : ℝ))) := by
          rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ t * (2 * R * Real.exp (-(2 ^ (-19 : ℤ) * M))) +
            R * (15 * t * (2 : ℝ) ^ (-(τ' : ℝ))) := by
          apply add_le_add
          · apply mul_le_mul_of_nonneg_left _ ht0
            refine hsumDI.trans ?_
            rw [hRdef]; push_cast
            exact mul_le_mul_of_nonneg_left hE_le (by positivity)
          · apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hR1R : (1 : ℝ) ≤ R := by exact_mod_cast hR1
            rw [Nat.cast_sub hR1]; push_cast; linarith
      _ = _ := by ring
  have hsq : ‖∑ b ∈ Icc 1 t, (-1 : ℂ) ^ Cb n L (a * b) * eC (ϑ * ((a * b : ℕ) : ℝ))‖ ^ 2 ≤
      (t : ℝ) ^ 2 * (8 * Real.exp (-(2 ^ (-19 : ℤ) * M)) + 2 * (2 : ℝ) ^ (-(ρ : ℝ)) +
        60 * (2 : ℝ) ^ (-(τ' : ℝ))) := by
    rw [hS]
    have hfac : 0 ≤ 2 * (t : ℝ) / R := by positivity
    refine (hV.trans (mul_le_mul_of_nonneg_left hB hfac)).trans ?_
    rw [hw2]
    have hrp : (2 : ℝ) ^ (-(ρ : ℝ)) = 1 / R := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, hRdef]; push_cast; ring
    rw [hrp]
    calc 2 * (t : ℝ) / R * (t + 2 * ∑ r ∈ Ico 1 R, (1 - (r : ℝ) / R) *
          ‖∑ k ∈ Ico (1 : ℤ) (1 + t), w (k + d * r) * conj (w k)‖)
        ≤ 2 * (t : ℝ) / R * (t + 2 * (t * (2 * R * Real.exp (-(2 ^ (-19 : ℤ) * M))) +
            15 * R * t * (2 : ℝ) ^ (-(τ' : ℝ)))) := by
          apply mul_le_mul_of_nonneg_left _ hfac; linarith
      _ = _ := by field_simp; ring
  -- Take square roots: `√(8 e^{-2^{-19}M} + 2·2^{-ρ} + 60·2^{-τ'}) ≤ 16(e^{-2^{-20}M} + 2^{-ρ/2} + 2^{-τ/4})`
  set Esum := Real.exp (-(2 ^ (-20 : ℤ) * M)) + (2 : ℝ) ^ (-(ρ : ℝ) / 2) + (2 : ℝ) ^ (-(τ : ℝ) / 4)
  have hEsum0 : 0 ≤ Esum := by positivity
  have hsq2 : 8 * Real.exp (-(2 ^ (-19 : ℤ) * M)) + 2 * (2 : ℝ) ^ (-(ρ : ℝ)) +
      60 * (2 : ℝ) ^ (-(τ' : ℝ)) ≤ (16 * Esum) ^ 2 := by
    have ha : Real.exp (-(2 ^ (-19 : ℤ) * M)) = Real.exp (-(2 ^ (-20 : ℤ) * M)) ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; rw [zpow_neg, zpow_neg]; norm_num; ring
    have hb : (2 : ℝ) ^ (-(ρ : ℝ)) = ((2 : ℝ) ^ (-(ρ : ℝ) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
    have hc : (2 : ℝ) ^ (-(τ' : ℝ)) = ((2 : ℝ) ^ (-(τ' : ℝ) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
    have hc2 : (2 : ℝ) ^ (-(τ' : ℝ)) ≤ 4 * ((2 : ℝ) ^ (-(τ : ℝ) / 4)) ^ 2 := by
      rw [hc]
      calc ((2 : ℝ) ^ (-(τ' : ℝ) / 2)) ^ 2 ≤ (2 * (2 : ℝ) ^ (-(τ : ℝ) / 4)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hpow_τ' 2
        _ = 4 * ((2 : ℝ) ^ (-(τ : ℝ) / 4)) ^ 2 := by ring
    have h1 : Real.exp (-(2 ^ (-20 : ℤ) * M)) ^ 2 ≤ Esum ^ 2 :=
      pow_le_pow_left₀ (by positivity)
        (by dsimp only [Esum]; exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))) 2
    have h2 : ((2 : ℝ) ^ (-(ρ : ℝ) / 2)) ^ 2 ≤ Esum ^ 2 :=
      pow_le_pow_left₀ (by positivity)
        (by dsimp only [Esum]; exact le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right (by positivity))) 2
    have h3 : ((2 : ℝ) ^ (-(τ : ℝ) / 4)) ^ 2 ≤ Esum ^ 2 :=
      pow_le_pow_left₀ (by positivity)
        (by dsimp only [Esum]; exact le_add_of_nonneg_left (by positivity)) 2
    have hc3 : (2 : ℝ) ^ (-(τ' : ℝ)) ≤ 4 * Esum ^ 2 := hc2.trans (by linarith [h3])
    have h256 : (16 * Esum) ^ 2 = 256 * Esum ^ 2 := by ring
    rw [ha, hb, h256]
    calc 8 * Real.exp (-(2 ^ (-20 : ℤ) * M)) ^ 2 + 2 * ((2 : ℝ) ^ (-(ρ : ℝ) / 2)) ^ 2 +
            60 * (2 : ℝ) ^ (-(τ' : ℝ))
        ≤ 8 * Esum ^ 2 + 2 * Esum ^ 2 + 60 * (4 * Esum ^ 2) := by
          gcongr
      _ ≤ 256 * Esum ^ 2 := by linarith [sq_nonneg Esum]
  have hsq3 : ‖∑ b ∈ Icc 1 t, (-1 : ℂ) ^ Cb n L (a * b) * eC (ϑ * ((a * b : ℕ) : ℝ))‖ ^ 2 ≤
      (t * (16 * Esum)) ^ 2 := by
    calc _ ≤ (t : ℝ) ^ 2 * (16 * Esum) ^ 2 := hsq.trans (mul_le_mul_of_nonneg_left hsq2 (by positivity))
      _ = (t * (16 * Esum)) ^ 2 := by ring
  have hroot : ‖∑ b ∈ Icc 1 t, (-1 : ℂ) ^ Cb n L (a * b) * eC (ϑ * ((a * b : ℕ) : ℝ))‖ ≤
      t * (16 * Esum) := by
    have h1 := Real.sqrt_le_sqrt hsq3
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1
  calc _ ≤ t * (16 * Esum) := hroot
    _ ≤ ((n : ℝ) / a) * (16 * Esum) := mul_le_mul_of_nonneg_right hta (by positivity)
    _ = 16 * ((n : ℝ) / a) * Esum := by ring

/-! ## Part 3: Lemma `pviv-lem:typeI` (summed over `1 ≤ a ≤ U`) -/

/-- `∑_{a=1}^{U} 1/a ≤ L` for `U ≤ 2^L` and `L ≥ 4`. -/
theorem sum_inv_Icc_le_L (L U : ℕ) (hL : 10 ≤ L) (hUL : U ≤ 2 ^ L) :
    ∑ a ∈ Icc 1 U, (1 : ℝ) / a ≤ L := by
  have hsub : ∑ a ∈ Icc 1 U, (1 : ℝ) / a = ∑ a ∈ range (U + 1), (1 : ℝ) / a := by
    rw [sum_range_succ']
    simp only [CharP.cast_eq_zero, div_zero, add_zero]
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    apply sum_congr rfl; intro a _; congr 1; push_cast; ring
  rw [hsub]
  refine (D8RowB2e.sum_inv_range_le (U + 1) (by omega)).trans ?_
  have h1 : ((U + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by
    have : U + 1 ≤ 2 ^ (L + 1) := by
      have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
      rw [pow_succ']; omega
    exact_mod_cast this
  have hlog : Real.log ((U + 1 : ℕ) : ℝ) ≤ ((L : ℝ) + 1) * Real.log 2 := by
    calc Real.log ((U + 1 : ℕ) : ℝ) ≤ Real.log ((2 : ℝ) ^ (L + 1)) :=
          Real.log_le_log (by positivity) h1
      _ = ((L : ℝ) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
  have hlog2 := Real.log_two_lt_d9
  have hL10 : (10 : ℝ) ≤ L := by exact_mod_cast hL
  nlinarith

/-- **Paper: D8 Subsection 6.1, Lemma `pviv-lem:typeI`** (large-parameter branch, constant `16`). -/
theorem lemma_typeI_large (L n τ ρ σ1 σ2 M : ℕ) (ϑ : ℝ) (c : ℕ → ℂ) (t : ℕ → ℕ)
    (hL : 200 ≤ L) (hn : InRange n L)
    (hρ24 : 24 ≤ ρ) (hτ4 : 4 ≤ τ) (hM48 : 48 ≤ M)
    (hσ1 : c2L3 L ≤ σ1) (h2τ : 2 * τ + 2 ≤ ρ) (hσ12 : σ1 + 2 * ρ ≤ σ2)
    (hE' : σ2 + ρ + 40 * ρ ≤ L) (hW1 : M ≤ fT n L σ1 (σ1 + ρ))
    (hc : ∀ a, 1 ≤ a → a ≤ 2 ^ (L - σ1 - ρ - 2 * τ) → ‖c a‖ ≤ L)
    (ht1 : ∀ a, 1 ≤ a → a ≤ 2 ^ (L - σ1 - ρ - 2 * τ) → 1 ≤ t a)
    (htx : ∀ a, 1 ≤ a → a ≤ 2 ^ (L - σ1 - ρ - 2 * τ) → t a ≤ (n - 1) / a) :
    ∑ a ∈ Icc 1 (2 ^ (L - σ1 - ρ - 2 * τ)),
        ‖c a‖ * ‖∑ b ∈ Icc 1 (t a), (-1 : ℂ) ^ Cb n L (a * b) * eC (ϑ * ((a * b : ℕ) : ℝ))‖ ≤
      16 * n * (L : ℝ) ^ 2 *
        (Real.exp (-(2 ^ (-20 : ℤ) * M)) + (2 : ℝ) ^ (-(ρ : ℝ) / 2) + (2 : ℝ) ^ (-(τ : ℝ) / 4)) := by
  set U := 2 ^ (L - σ1 - ρ - 2 * τ)
  set Esum := Real.exp (-(2 ^ (-20 : ℤ) * M)) + (2 : ℝ) ^ (-(ρ : ℝ) / 2) + (2 : ℝ) ^ (-(τ : ℝ) / 4)
  have hE0 : 0 ≤ Esum := by positivity
  have hsum_inv : ∑ a ∈ Icc 1 U, (1 : ℝ) / a ≤ L :=
    sum_inv_Icc_le_L L U (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
  calc ∑ a ∈ Icc 1 U, ‖c a‖ *
          ‖∑ b ∈ Icc 1 (t a), (-1 : ℂ) ^ Cb n L (a * b) * eC (ϑ * ((a * b : ℕ) : ℝ))‖
      ≤ ∑ a ∈ Icc 1 U, (L : ℝ) * (16 * ((n : ℝ) / a) * Esum) := by
        apply sum_le_sum; intro a ha
        have ha' := mem_Icc.1 ha
        exact mul_le_mul (hc a ha'.1 ha'.2)
          (typeI_single_bound L n τ ρ σ1 σ2 M a (t a) ϑ hL hn hρ24 hτ4 hM48 hσ1 h2τ hσ12 hE'
            hW1 ha'.1 ha'.2 (ht1 a ha'.1 ha'.2) (htx a ha'.1 ha'.2))
          (norm_nonneg _) (by positivity)
    _ = 16 * n * L * Esum * ∑ a ∈ Icc 1 U, (1 : ℝ) / a := by
        rw [mul_sum]; apply sum_congr rfl; intro a _; ring
    _ ≤ 16 * n * L * Esum * L := mul_le_mul_of_nonneg_left hsum_inv (by positivity)
    _ = 16 * n * (L : ℝ) ^ 2 * Esum := by ring

/-- **Paper: D8 Subsection 6.1, Lemma `pviv-lem:typeI` (Twisted Type I bound on `W₁`)**, in full
(all `ρ, τ, M ≥ 1`, explicit absolute constant `4096`; the large-parameter branch has constant
`16`, see `lemma_typeI_large`). -/
theorem lemma_typeI (L n τ ρ σ1 σ2 M : ℕ) (ϑ : ℝ) (c : ℕ → ℂ) (t : ℕ → ℕ)
    (hL : 200 ≤ L) (hn : InRange n L)
    (hτ : 0 < τ) (_hρ : 0 < ρ) (_hM : 0 < M)
    (hσ1 : c2L3 L ≤ σ1) (h2τ : 2 * τ + 2 ≤ ρ) (hσ12 : σ1 + 2 * ρ ≤ σ2)
    (hE' : σ2 + ρ + 40 * ρ ≤ L) (hW1 : M ≤ fT n L σ1 (σ1 + ρ))
    (hc : ∀ a, 1 ≤ a → a ≤ 2 ^ (L - σ1 - ρ - 2 * τ) → ‖c a‖ ≤ L)
    (ht1 : ∀ a, 1 ≤ a → a ≤ 2 ^ (L - σ1 - ρ - 2 * τ) → 1 ≤ t a)
    (htx : ∀ a, 1 ≤ a → a ≤ 2 ^ (L - σ1 - ρ - 2 * τ) → t a ≤ (n - 1) / a) :
    ∑ a ∈ Icc 1 (2 ^ (L - σ1 - ρ - 2 * τ)),
        ‖c a‖ * ‖∑ b ∈ Icc 1 (t a), (-1 : ℂ) ^ Cb n L (a * b) * eC (ϑ * ((a * b : ℕ) : ℝ))‖ ≤
      4096 * n * (L : ℝ) ^ 2 *
        (Real.exp (-(2 ^ (-20 : ℤ) * M)) + (2 : ℝ) ^ (-(ρ : ℝ) / 2) + (2 : ℝ) ^ (-(τ : ℝ) / 4)) := by
  set U := 2 ^ (L - σ1 - ρ - 2 * τ)
  set Esum := Real.exp (-(2 ^ (-20 : ℤ) * M)) + (2 : ℝ) ^ (-(ρ : ℝ) / 2) + (2 : ℝ) ^ (-(τ : ℝ) / 4)
  have hE0 : 0 ≤ Esum := by positivity
  by_cases hbig : 24 ≤ ρ ∧ 4 ≤ τ ∧ 48 ≤ M
  · refine (lemma_typeI_large L n τ ρ σ1 σ2 M ϑ c t hL hn hbig.1 hbig.2.1 hbig.2.2 hσ1 h2τ hσ12
      hE' hW1 hc ht1 htx).trans ?_
    have : 0 ≤ (n : ℝ) * (L : ℝ) ^ 2 * Esum := by positivity
    dsimp only [Esum] at this ⊢
    linarith
  · -- Small-parameter trivial bound: `∑ ≤ n L²` and `4096 * Esum ≥ 1`
    have hsum_inv : ∑ a ∈ Icc 1 U, (1 : ℝ) / a ≤ L :=
      sum_inv_Icc_le_L L U (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have htriv : ∑ a ∈ Icc 1 U, ‖c a‖ *
          ‖∑ b ∈ Icc 1 (t a), (-1 : ℂ) ^ Cb n L (a * b) * eC (ϑ * ((a * b : ℕ) : ℝ))‖ ≤
        n * (L : ℝ) ^ 2 := by
      calc _ ≤ ∑ a ∈ Icc 1 U, (L : ℝ) * ((n : ℝ) / a) := by
            apply sum_le_sum; intro a ha
            have ha' := mem_Icc.1 ha
            have ha0 : (0 : ℝ) < a := by exact_mod_cast ha'.1
            have hta : (t a : ℝ) ≤ (n : ℝ) / a := by
              rw [le_div_iff₀ ha0]
              have : t a * a ≤ n - 1 :=
                Nat.le_trans (Nat.mul_le_mul_right a (htx a ha'.1 ha'.2)) (Nat.div_mul_le_self _ _)
              exact_mod_cast (by omega : t a * a ≤ n)
            have hinner : ‖∑ b ∈ Icc 1 (t a), (-1 : ℂ) ^ Cb n L (a * b) * eC (ϑ * ((a * b : ℕ) : ℝ))‖ ≤ t a := by
              refine (norm_sum_le _ _).trans (le_of_eq ?_)
              calc _ = ∑ _b ∈ Icc 1 (t a), (1 : ℝ) := by
                    apply sum_congr rfl; intro b _
                    rw [norm_mul, norm_neg_one_pow, norm_eC, mul_one]
                _ = t a := by simp
            exact mul_le_mul (hc a ha'.1 ha'.2) (hinner.trans hta) (norm_nonneg _) (by positivity)
        _ = n * L * ∑ a ∈ Icc 1 U, (1 : ℝ) / a := by
            rw [mul_sum]; apply sum_congr rfl; intro a _; ring
        _ ≤ n * L * L := mul_le_mul_of_nonneg_left hsum_inv (by positivity)
        _ = n * (L : ℝ) ^ 2 := by ring
    have h4096 : (1 : ℝ) ≤ 4096 * Esum := by
      have hsmall : ρ < 24 ∨ τ < 4 ∨ M < 48 := by omega
      have hE1 : 0 ≤ Real.exp (-(2 ^ (-20 : ℤ) * M)) := (Real.exp_pos _).le
      have hE2 : 0 ≤ (2 : ℝ) ^ (-(ρ : ℝ) / 2) := by positivity
      have hE3 : 0 ≤ (2 : ℝ) ^ (-(τ : ℝ) / 4) := by positivity
      rcases hsmall with h1 | h2 | h3
      · have hle1 : (1 / 4096 : ℝ) ≤ (2 : ℝ) ^ (-(ρ : ℝ) / 2) := by
          calc (1 / 4096 : ℝ) = (2 : ℝ) ^ (-(12 : ℝ)) := by norm_num
            _ ≤ (2 : ℝ) ^ (-(ρ : ℝ) / 2) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
                have : (ρ : ℝ) ≤ 24 := by exact_mod_cast h1.le
                linarith)
        have hle2 : (2 : ℝ) ^ (-(ρ : ℝ) / 2) ≤ Esum := by
          dsimp only [Esum]
          exact le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right (by positivity))
        linarith
      · have hle1 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(τ : ℝ) / 4) := by
          calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) := by norm_num
            _ ≤ (2 : ℝ) ^ (-(τ : ℝ) / 4) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
                have : (τ : ℝ) ≤ 4 := by exact_mod_cast h2.le
                linarith)
        have hle2 : (2 : ℝ) ^ (-(τ : ℝ) / 4) ≤ Esum := by
          dsimp only [Esum]; exact le_add_of_nonneg_left (by positivity)
        linarith
      · have hle1 : (1 / 3 : ℝ) ≤ Real.exp (-(2 ^ (-20 : ℤ) * M)) := by
          calc (1 / 3 : ℝ) ≤ Real.exp (-1) := by
                rw [Real.exp_neg, ← one_div, one_div_le_one_div (by norm_num) (Real.exp_pos 1)]
                linarith [Real.exp_one_lt_d9]
            _ ≤ Real.exp (-(2 ^ (-20 : ℤ) * M)) := by
                apply Real.exp_le_exp.2
                have : (M : ℝ) ≤ 48 := by exact_mod_cast h3.le
                rw [zpow_neg]; norm_num; linarith
        have hle2 : Real.exp (-(2 ^ (-20 : ℤ) * M)) ≤ Esum := by
          dsimp only [Esum]
          exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
        linarith [hle1.trans hle2]
    calc _ ≤ n * (L : ℝ) ^ 2 := htriv
      _ ≤ n * (L : ℝ) ^ 2 * (4096 * Esum) :=
          le_mul_of_one_le_right (by positivity) h4096
      _ = 4096 * n * (L : ℝ) ^ 2 * Esum := by ring

end DigitSums.D8RowB2i

#print axioms DigitSums.D8RowB2i.fT_div_two_pow
#print axioms DigitSums.D8RowB2i.corr_Cb_le
#print axioms DigitSums.D8RowB2i.typeI_single_bound
#print axioms DigitSums.D8RowB2i.lemma_typeI_large
#print axioms DigitSums.D8RowB2i.lemma_typeI
