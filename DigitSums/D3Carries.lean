import DigitSums.ParityCarries
import DigitSums.PaperIIbBitwise

/-!
# D3 (Primes in Pascal's triangle): the carry model, the Sierpiński obstruction, and the
constant `7` of `thm:paritycarries`

Paper: `papers/D3-pascal/primes_in_pascals_triangle.tex`.

* Part A (`thm:paritycarries`, Section 7): the constant `7` of the paper, from Mathlib's
  Chebyshev bound only. The existing `paritycarries` (ParityCarries.lean) has `9` because it
  uses the paper's bound `sup |W| ≤ 3 · 3^{L/2}` (eq:supW). The proof of (eq:supW) actually
  gives `|W| ≤ 2 · 3^{(L-1)/2} + 2`, whose square is at most `6 · 3^L` for every `L ≥ 1`
  (and `(4/3 + o(1)) 3^L` as `L → ∞`). With this, `paritycarries_weight_six` gives the constant
  `6` for every real weight with `∑ ω² ≤ X L`, and `paritycarries_seven` gives the paper's `7`
  for `ω = Λ`.
* Part B (`lem:carries`, Section 3.2): the carry model for two summands. `carry_rec` (the carry
  recursion for any `V + W`), `model_rec` (the model's equations `a_j + a'_j + c_j = m_j + 2c_{j+1}`),
  and `lem_carries_fiber` (given the carries, the digit pairs are uniform on the product of the
  sets `{a + a' = σ_j}`, i.e. independent and uniform). Parts (i)-(iv) of the lemma are not here.
* Part C (`prop:Dobstruction`, Section 1.3, proof in Section 9): part (i) in full
  (`Dobstruction_i`); part (ii) without the growth bounds on `K(t)` (`Dobstruction_ii`,
  `Kt_spec`, `Dobstruction_ii_Kt`).
* Not here: `lem:products`, `prop:moments`, `thm:pair` (they need P4 / transfer-property
  machinery; not attempted in this package).
-/

namespace DigitSums
namespace D3Carries
open Finset

/-! ## Part A: the constant 7 in `thm:paritycarries` -/

/-- The sharper form of (eq:supW) that its proof gives: `|W(θ)| ≤ 2 · 3^{(L-1)/2} + 2`. -/
theorem norm_W_le_sharp (k : ℕ) (θ : ℝ) :
    ‖Wsum (k + 1) θ‖ ≤ 2 * Real.sqrt 3 ^ k + 2 := by
  have hsplit : Wsum (k + 1) θ = ∑ v ∈ range (2 ^ (k + 1)), (tm v : ℂ) * ee (θ * v) - 1 +
      (tm (2 ^ (k + 1)) : ℂ) * ee (θ * (2 ^ (k + 1) : ℕ)) := by
    unfold Wsum
    have hins : range (2 ^ (k + 1) + 1) = insert 0 (Icc 1 (2 ^ (k + 1))) := by
      ext v; simp only [mem_range, mem_insert, mem_Icc]
      generalize 2 ^ (k + 1) = X
      omega
    have h0 : (0 : ℕ) ∉ Icc 1 (2 ^ (k + 1)) := by simp
    have e1 := sum_range_succ (fun v : ℕ => (tm v : ℂ) * ee (θ * v)) (2 ^ (k + 1))
    rw [hins, sum_insert h0] at e1
    have hf0 : (tm 0 : ℂ) * ee (θ * ((0 : ℕ) : ℝ)) = 1 := by simp [tm, ee]
    linear_combination e1 - hf0
  rw [hsplit, sum_tm_ee]
  have hP : ‖∏ j ∈ range (k + 1), (1 - ee (2 ^ j * θ))‖ ≤ 2 * Real.sqrt 3 ^ k := by
    rw [norm_prod]; exact prod_gj_le θ k
  have ht : ‖(tm (2 ^ (k + 1)) : ℂ) * ee (θ * (2 ^ (k + 1) : ℕ))‖ = 1 := by
    rw [norm_mul, norm_ee, Complex.norm_real, Real.norm_eq_abs, abs_tm]; norm_num
  set P := ∏ j ∈ range (k + 1), (1 - ee (2 ^ j * θ))
  set E := (tm (2 ^ (k + 1)) : ℂ) * ee (θ * (2 ^ (k + 1) : ℕ))
  have h1 : ‖P - 1 + E‖ ≤ ‖P - 1‖ + ‖E‖ := norm_add_le _ _
  have h2 : ‖P - 1‖ ≤ ‖P‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
  rw [norm_one] at h2
  linarith

/-- `(2 · 3^{(L-1)/2} + 2)² ≤ 6 · 3^L` for `L ≥ 1`. -/
theorem sharpW_sq_le (k : ℕ) : (2 * Real.sqrt 3 ^ k + 2) ^ 2 ≤ 6 * 3 ^ (k + 1) := by
  have hs3 : 1 ≤ Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have ha : 1 ≤ Real.sqrt 3 ^ k := one_le_pow₀ hs3
  have hsq : (Real.sqrt 3 ^ k) ^ 2 = 3 ^ k := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  rw [show (3 : ℝ) ^ (k + 1) = 3 ^ k * 3 from pow_succ _ _, ← hsq]
  nlinarith

/-- **`thm:paritycarries` for every weight, with the constant `6`**.
Paper: D3 §7, the remark after Theorem `thm:paritycarries` (label `thm:paritycarries`), which
states the weighted form with `9` in place of `7`. Here: for `L ≥ 1`, `X = 2^L`, real `ε`, and a
real weight `ω` with `∑_{1 ≤ u ≤ X} ω(u)² ≤ A X L`, the number of `n ∈ [1, X]` with
`|∑_{u+v=n, u,v ≥ 1} ω(u) (-1)^{κ(n,u)}| > X^{1-ε}` is at most `6 A L X^{log₂3 - 1 + 2ε}`.
This is stronger than the paper's weighted remark (`9`, `A = 1`). -/
theorem paritycarries_weight_six {L : ℕ} (hL : 1 ≤ L) (ε A : ℝ) (ω : ℕ → ℝ)
    (hω : ∑ u ∈ Icc 1 (2 ^ L), ω u ^ 2 ≤ A * (2 ^ L * L)) :
    (((Icc 1 (2 ^ L)).filter (fun n => (2 ^ L : ℝ) ^ (1 - ε) <
        |∑ u ∈ Ioo 0 n, ω u * (-1) ^ kappa n u|)).card : ℝ) ≤
      6 * A * L * (2 ^ L : ℝ) ^ (Real.logb 2 3 - 1 + 2 * ε) := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  set X := 2 ^ (k + 1) with hXdef
  have hX1 : 1 ≤ X := Nat.one_le_two_pow
  set a : ℕ → ℂ := fun u => if 1 ≤ u then ((ω u * tm u : ℝ) : ℂ) else 0
  set b : ℕ → ℂ := fun v => if 1 ≤ v then ((tm v : ℝ) : ℂ) else 0
  set c : ℕ → ℂ := fun n => ∑ u ∈ range (X + 1), ∑ v ∈ range (X + 1),
    (if u + v = n then a u * b v else 0)
  set S : ℕ → ℝ := fun n => ∑ u ∈ Ioo 0 n, ω u * (-1) ^ kappa n u
  have hfilt : (range (X + 1)).filter (fun v => 1 ≤ v) = Icc 1 X := by
    ext v; simp only [mem_filter, mem_range, mem_Icc]; omega
  have hB : ∀ θ : ℝ, ‖∑ v ∈ range (X + 1), b v * ee (θ * v)‖ ≤ 2 * Real.sqrt 3 ^ k + 2 := by
    intro θ
    have : ∑ v ∈ range (X + 1), b v * ee (θ * v) = Wsum (k + 1) θ := by
      unfold Wsum
      simp only [b, ite_mul, zero_mul]
      rw [← sum_filter, hfilt]
    rw [this]; exact norm_W_le_sharp k θ
  have ha : ∑ u ∈ range (X + 1), ‖a u‖ ^ 2 = ∑ u ∈ Icc 1 X, ω u ^ 2 := by
    have : ∀ u, ‖a u‖ ^ 2 = if 1 ≤ u then ω u ^ 2 else 0 := by
      intro u
      simp only [a]
      split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_tm, mul_one, sq_abs]
      · simp
    simp only [this]
    rw [← sum_filter, hfilt]
  have hconv := sum_conv_sq_le (N := 4 * X) (by omega) a b _ hB
  rw [ha] at hconv
  have hSc : ∀ n ∈ Icc 1 X, |S n| = ‖c n‖ := by
    intro n hn
    have hn' := mem_Icc.1 hn
    have hcn : c n = ((∑ u ∈ Ioo 0 n, ω u * (tm u * tm (n - u)) : ℝ) : ℂ) := by
      simp only [c]
      rw [conv_eq hn'.2]
      have hsub : Ioo 0 n ⊆ range (n + 1) := by
        intro u hu; simp only [mem_Ioo] at hu; simp only [mem_range]; omega
      rw [← sum_subset hsub (fun u hu hu' => by
        simp only [mem_Ioo, not_and, not_lt] at hu'
        simp only [mem_range] at hu
        rcases Nat.eq_zero_or_pos u with rfl | hu0
        · simp [a]
        · have : n - u = 0 := by have := hu' hu0; omega
          simp [b, this])]
      push_cast
      apply sum_congr rfl
      intro u hu
      simp only [mem_Ioo] at hu
      simp only [a, b, ite_eq_left (show 1 ≤ u by omega), ite_eq_left (show 1 ≤ n - u by omega)]
      push_cast; ring
    have hSn : S n = tm n * ∑ u ∈ Ioo 0 n, ω u * (tm u * tm (n - u)) := by
      simp only [S, mul_sum]
      apply sum_congr rfl
      intro u hu
      simp only [mem_Ioo] at hu
      rw [neg_one_pow_kappa (by omega)]; ring
    rw [hcn, Complex.norm_real, Real.norm_eq_abs, hSn, abs_mul, abs_tm, one_mul]
  set Y : ℝ := (X : ℝ) ^ (1 - ε)
  have hXR : (X : ℝ) = (2 : ℝ) ^ (k + 1) := by simp [X]
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hY : 0 < Y := Real.rpow_pos_of_pos hXpos _
  set F := (Icc 1 X).filter (fun n => (2 ^ (k + 1) : ℝ) ^ (1 - ε) < |S n|)
  have hmarkov : (F.card : ℝ) * Y ^ 2 ≤ ∑ n ∈ Icc 1 X, S n ^ 2 := by
    calc (F.card : ℝ) * Y ^ 2 = ∑ _n ∈ F, Y ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ F, S n ^ 2 := by
          apply sum_le_sum
          intro n hn
          have h := (mem_filter.1 hn).2
          rw [← hXR] at h
          have : Y ^ 2 ≤ |S n| ^ 2 := by gcongr
          rwa [sq_abs] at this
      _ ≤ ∑ n ∈ Icc 1 X, S n ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hIcc : ∑ n ∈ Icc 1 X, S n ^ 2 ≤ ∑ n ∈ range (4 * X), ‖c n‖ ^ 2 := by
    calc ∑ n ∈ Icc 1 X, S n ^ 2 = ∑ n ∈ Icc 1 X, ‖c n‖ ^ 2 := by
          apply sum_congr rfl; intro n hn; rw [← hSc n hn, sq_abs]
      _ ≤ ∑ n ∈ range (4 * X), ‖c n‖ ^ 2 := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro n hn; simp only [mem_Icc] at hn; simp only [mem_range]; omega
          · intro _ _ _; positivity
  have hω0 : 0 ≤ ∑ u ∈ Icc 1 X, ω u ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have htot : (F.card : ℝ) * Y ^ 2 ≤ 6 * 3 ^ (k + 1) * (A * ((X : ℝ) * (k + 1 : ℕ))) := by
    have h1 := hmarkov.trans (hIcc.trans hconv)
    refine h1.trans ?_
    have : ∑ u ∈ Icc 1 X, ω u ^ 2 ≤ A * ((X : ℝ) * (k + 1 : ℕ)) := by rw [hXR]; exact hω
    exact mul_le_mul (sharpW_sq_le k) this hω0 (by positivity)
  have hY2 : Y ^ 2 = (X : ℝ) ^ (2 - 2 * ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; push_cast; ring
  have h3 : (3 : ℝ) ^ (k + 1) = (X : ℝ) ^ Real.logb 2 3 := by
    rw [hXR]; exact three_pow_eq_rpow (k + 1)
  have hexp : (X : ℝ) ^ (Real.logb 2 3 - 1 + 2 * ε) =
      (X : ℝ) ^ Real.logb 2 3 * (X : ℝ) / (X : ℝ) ^ (2 - 2 * ε) := by
    rw [show Real.logb 2 3 - 1 + 2 * ε = (Real.logb 2 3 + 1) - (2 - 2 * ε) by ring,
      Real.rpow_sub hXpos, Real.rpow_add hXpos, Real.rpow_one]
  have hfinal : (F.card : ℝ) ≤
      6 * A * ((k + 1 : ℕ) : ℝ) * (X : ℝ) ^ (Real.logb 2 3 - 1 + 2 * ε) := by
    rw [hexp, ← h3, ← hY2]
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    linarith
  rw [← hXR]
  exact hfinal

/-- `36 L² ≤ 2^L` for `L ≥ 13`. -/
theorem sq36_le_two_pow {L : ℕ} (hL : 13 ≤ L) : 36 * L ^ 2 ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
    have h1 : (L + 1) ^ 2 ≤ 2 * L ^ 2 := by nlinarith
    calc 36 * (L + 1) ^ 2 ≤ 36 * (2 * L ^ 2) := Nat.mul_le_mul_left _ h1
      _ = 2 * (36 * L ^ 2) := by ring
      _ ≤ 2 * 2 ^ L := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (L + 1) := by ring

open ArithmeticFunction in
/-- `∑_{1 ≤ u ≤ 2^L} Λ(u)² ≤ (7/6) 2^L L` for `L ≥ 13`, from `Λ(u) ≤ log X` and Mathlib's
Chebyshev bound `ψ(x) ≤ x log 4 + 2 √x log x`. -/
theorem sum_vonMangoldt_sq_le_seven_sixths {L : ℕ} (hL : 13 ≤ L) :
    ∑ u ∈ Icc 1 (2 ^ L), (Λ u) ^ 2 ≤ 7 / 6 * (2 ^ L * L) := by
  set X := 2 ^ L with hXdef
  have hX1 : 1 ≤ X := Nat.one_le_two_pow
  have hXR : (X : ℝ) = (2 : ℝ) ^ L := by simp [X]
  set ℓ := Real.log 2
  have hℓ0 : 0 < ℓ := Real.log_pos (by norm_num)
  have hℓ1 : ℓ < 0.6931471808 := Real.log_two_lt_d9
  have hlogX : Real.log (X : ℝ) = L * ℓ := by rw [hXR, Real.log_pow]
  have hlog4 : Real.log 4 = 2 * ℓ := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have h1 : ∑ u ∈ Icc 1 X, (Λ u) ^ 2 ≤ Real.log X * ∑ u ∈ Icc 1 X, Λ u := by
    rw [mul_sum]
    apply sum_le_sum
    intro u hu
    have hu' := mem_Icc.1 hu
    have h0 : 0 ≤ Λ u := vonMangoldt_nonneg
    have hle : Λ u ≤ Real.log X := vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast hu'.1) (by exact_mod_cast hu'.2))
    rw [sq]
    exact mul_le_mul_of_nonneg_right hle h0
  have hpsi : ∑ u ∈ Icc 1 X, Λ u = Chebyshev.psi X := by
    unfold Chebyshev.psi
    rw [Nat.floor_natCast]
    congr 1
  have hψ := Chebyshev.psi_le (x := (X : ℝ)) (by exact_mod_cast hX1)
  rw [hlog4, hlogX] at hψ
  set sX := Real.sqrt (X : ℝ)
  have hsX : sX * sX = X := Real.mul_self_sqrt (by positivity)
  have hs0 : 0 ≤ sX := Real.sqrt_nonneg _
  have hnat : 36 * L ^ 2 ≤ X := sq36_le_two_pow hL
  have h6 : 6 * (L : ℝ) ≤ sX := by
    apply Real.le_sqrt_of_sq_le
    have : ((36 * L ^ 2 : ℕ) : ℝ) ≤ X := by exact_mod_cast hnat
    push_cast at this
    nlinarith
  have hLR : (0 : ℝ) ≤ L := by positivity
  calc ∑ u ∈ Icc 1 X, (Λ u) ^ 2 ≤ L * ℓ * Chebyshev.psi X := by rw [← hpsi, ← hlogX]; exact h1
    _ ≤ L * ℓ * (2 * ℓ * X + 2 * sX * (L * ℓ)) := by gcongr
    _ = 2 * ℓ ^ 2 * L * (X + sX * L) := by ring
    _ ≤ 2 * ℓ ^ 2 * L * (X + X / 6) := by
        gcongr
        calc sX * L ≤ sX * (sX / 6) := by
              apply mul_le_mul_of_nonneg_left _ hs0; linarith
          _ = X / 6 := by rw [← hsX]; ring
    _ = (2 * ℓ ^ 2) * (7 / 6 * (X * L)) := by ring
    _ ≤ 1 * (7 / 6 * (X * L)) := by
        gcongr
        nlinarith
    _ = 7 / 6 * (2 ^ L * L) := by rw [one_mul, hXR]

/-- **Theorem `thm:paritycarries` with the paper's constant `7`.**
Paper: D3 §7, Theorem `thm:paritycarries` (label `thm:paritycarries`). For `L ≥ 1`, `X = 2^L`
and `ε ≥ 0` (the paper takes `ε > 0`), all `n ∈ [1, X]` outside a set of at most
`7 L X^{log₂3 - 1 + 2ε}` of them satisfy `|∑_{u+v=n, u,v≥1} Λ(u) (-1)^{κ(n,u)}| ≤ X^{1-ε}`.
Uses only Mathlib's Chebyshev bound (not the paper's P5, `ψ(x) ≤ 1.04 x`); the gain over the
existing `paritycarries` (constant `9`) comes from the sharper sup bound `norm_W_le_sharp`. -/
theorem paritycarries_seven {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε : 0 ≤ ε) :
    (((Icc 1 (2 ^ L)).filter (fun n => (2 ^ L : ℝ) ^ (1 - ε) <
        |∑ u ∈ Ioo 0 n, ArithmeticFunction.vonMangoldt u * (-1) ^ kappa n u|)).card : ℝ) ≤
      7 * L * (2 ^ L : ℝ) ^ (Real.logb 2 3 - 1 + 2 * ε) := by
  rcases le_or_gt 13 L with h13 | h12
  · have := paritycarries_weight_six hL ε (7 / 6) _
      (sum_vonMangoldt_sq_le_seven_sixths h13)
    calc _ ≤ _ := this
      _ = 7 * L * (2 ^ L : ℝ) ^ (Real.logb 2 3 - 1 + 2 * ε) := by ring
  · refine le_trans (Nat.cast_le.2 ((card_filter_le _ _).trans
      (le_of_eq (Nat.card_Icc 1 (2 ^ L))))) ?_
    rw [Nat.add_sub_cancel]
    push_cast
    set XR : ℝ := (2 : ℝ) ^ L
    have hXpos : 0 < XR := by positivity
    have hX1 : 1 ≤ XR := one_le_pow₀ (by norm_num)
    have hnat : 4 ^ L ≤ 7 * L * 3 ^ L := by interval_cases L <;> norm_num
    have hnatR : XR * XR ≤ 7 * L * 3 ^ L := by
      have : ((4 ^ L : ℕ) : ℝ) ≤ ((7 * L * 3 ^ L : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at this
      simp only [XR]; rw [← mul_pow]; norm_num; exact this
    have h3 : (3 : ℝ) ^ L = XR ^ Real.logb 2 3 := three_pow_eq_rpow L
    have hexp : XR ^ (Real.logb 2 3 - 1) = (3 : ℝ) ^ L / XR := by
      rw [Real.rpow_sub hXpos, Real.rpow_one, h3]
    have hmono : XR ^ (Real.logb 2 3 - 1) ≤ XR ^ (Real.logb 2 3 - 1 + 2 * ε) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    calc XR ≤ 7 * L * ((3 : ℝ) ^ L / XR) := by
          rw [mul_div_assoc', le_div_iff₀ hXpos]; linarith
      _ = 7 * L * XR ^ (Real.logb 2 3 - 1) := by rw [hexp]
      _ ≤ 7 * L * XR ^ (Real.logb 2 3 - 1 + 2 * ε) := by gcongr

/-! ## Part B: the carry model for two summands (`lem:carries`) -/

/-- Binary digit `j` of `x`. -/
def dbit3 (j x : ℕ) : ℕ := x / 2 ^ j % 2

theorem dbit_le_one (j x : ℕ) : dbit3 j x ≤ 1 := by
  unfold dbit3; have := Nat.mod_lt (x / 2 ^ j) (show 0 < 2 by norm_num); omega

/-- The carry into position `j` in the binary addition `V + W`. -/
def carryAt (V W j : ℕ) : ℕ := (V % 2 ^ j + W % 2 ^ j) / 2 ^ j

/-- The model's `V'`: the residue of `m - V` modulo `2^λ` (for `V ≤ 2^λ`). -/
def modelV' (m lam V : ℕ) : ℕ := (m + (2 ^ lam - V)) % 2 ^ lam

theorem carryAt_zero (V W : ℕ) : carryAt V W 0 = 0 := by simp [carryAt, Nat.mod_one]

theorem carryAt_le_one (V W j : ℕ) : carryAt V W j ≤ 1 := by
  unfold carryAt
  have hP : 0 < 2 ^ j := Nat.two_pow_pos j
  have h1 := Nat.mod_lt V hP
  have h2 := Nat.mod_lt W hP
  have : V % 2 ^ j + W % 2 ^ j < 2 ^ j * 2 := by omega
  have := (Nat.div_lt_iff_lt_mul hP).2 (by rw [mul_comm]; exact this)
  omega

theorem mod_two_pow_succ' (x j : ℕ) : x % 2 ^ (j + 1) = x % 2 ^ j + 2 ^ j * dbit3 j x := by
  unfold dbit3; exact Nat.mod_pow_succ

/-- The carry recursion: `a_j + a'_j + c_j = (V + W)_j + 2 c_{j+1}`. -/
theorem carry_rec (V W j : ℕ) :
    dbit3 j V + dbit3 j W + carryAt V W j = dbit3 j (V + W) + 2 * carryAt V W (j + 1) := by
  set P := 2 ^ j with hP
  have hPpos : 0 < P := Nat.two_pow_pos j
  have hP2 : 2 ^ (j + 1) = P * 2 := pow_succ 2 j
  set x := carryAt V W j + dbit3 j V + dbit3 j W
  have hS' : V % (P * 2) + W % (P * 2) = (V % P + W % P) % P + P * x := by
    rw [← hP2, mod_two_pow_succ', mod_two_pow_succ']
    have := Nat.mod_add_div (V % P + W % P) P
    simp only [x, carryAt, ← hP]
    rw [mul_add, mul_add]
    omega
  have hdivP : (V % (P * 2) + W % (P * 2)) / P = x := by
    rw [hS', Nat.add_mul_div_left _ _ hPpos, Nat.div_eq_of_lt (Nat.mod_lt _ hPpos), zero_add]
  have hc1 : carryAt V W (j + 1) = x / 2 := by
    unfold carryAt
    rw [hP2, ← Nat.div_div_eq_div_mul, hdivP]
  have hbit : dbit3 j (V + W) = x % 2 := by
    unfold dbit3
    rw [← hP, ← Nat.mod_mul_right_div_self, Nat.add_mod, ← hdivP]
    rw [← Nat.mod_mul_right_div_self]
  have := Nat.mod_add_div x 2
  omega

theorem dbit_mod_two_pow {j lam : ℕ} (hj : j < lam) (x : ℕ) : dbit3 j (x % 2 ^ lam) = dbit3 j x := by
  unfold dbit3
  rw [show 2 ^ lam = 2 ^ j * 2 ^ (lam - j) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]

theorem model_sum_mod {m lam V : ℕ} (hV : V ≤ 2 ^ lam) :
    (V + modelV' m lam V) % 2 ^ lam = m % 2 ^ lam := by
  unfold modelV'
  rw [Nat.add_mod_mod, show V + (m + (2 ^ lam - V)) = m + 2 ^ lam by omega, Nat.add_mod_right]

/-- The carry equations of the model: `a_j + a'_j + c_j = m_j + 2 c_{j+1}` for `j < λ`, with
`c_j` the carry into position `j` of `V + V'`. -/
theorem model_rec {m lam V j : ℕ} (hV : V ≤ 2 ^ lam) (hj : j < lam) :
    dbit3 j V + dbit3 j (modelV' m lam V) + carryAt V (modelV' m lam V) j =
      dbit3 j m + 2 * carryAt V (modelV' m lam V) (j + 1) := by
  rw [carry_rec, ← dbit_mod_two_pow hj, model_sum_mod hV, dbit_mod_two_pow hj]

theorem dbit_zero (x : ℕ) : dbit3 0 x = x % 2 := by simp [dbit3]

theorem dbit_div_two (j x : ℕ) : dbit3 j (x / 2) = dbit3 (j + 1) x := by
  unfold dbit3; rw [Nat.div_div_eq_div_mul, pow_succ']

/-- A number below `2^λ` is determined by its digits below `λ`. -/
theorem eq_of_dbit_eq : ∀ (lam V U : ℕ), V < 2 ^ lam → U < 2 ^ lam →
    (∀ j < lam, dbit3 j V = dbit3 j U) → V = U
  | 0, V, U, hV, hU, _ => by simp at hV hU; omega
  | lam + 1, V, U, hV, hU, h => by
    have h0 := h 0 (by omega)
    rw [dbit_zero, dbit_zero] at h0
    have hd := eq_of_dbit_eq lam (V / 2) (U / 2) (by rw [pow_succ] at hV; omega)
      (by rw [pow_succ] at hU; omega)
      (fun j hj => by rw [dbit_div_two, dbit_div_two]; exact h (j + 1) (by omega))
    omega

/-- `∑_{j < n} b_j 2^j`. -/
def ofBits (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => ofBits b n + b n * 2 ^ n

theorem ofBits_lt {b : ℕ → ℕ} (hb : ∀ j, b j ≤ 1) : ∀ n, ofBits b n < 2 ^ n
  | 0 => by simp [ofBits]
  | n + 1 => by
    have := ofBits_lt hb n
    have h1 : b n * 2 ^ n ≤ 2 ^ n := by
      calc b n * 2 ^ n ≤ 1 * 2 ^ n := Nat.mul_le_mul_right _ (hb n)
        _ = 2 ^ n := one_mul _
    simp only [ofBits, pow_succ]; omega

theorem ofBits_mod {b : ℕ → ℕ} (hb : ∀ j, b j ≤ 1) {j : ℕ} :
    ∀ n, j ≤ n → ofBits b n % 2 ^ j = ofBits b j := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact Nat.mod_eq_of_lt (ofBits_lt hb j)
  | succ n hn ih =>
    simp only [ofBits]
    rw [show 2 ^ n = 2 ^ j * 2 ^ (n - j) by rw [← pow_add]; congr 1; omega,
      show b n * (2 ^ j * 2 ^ (n - j)) = 2 ^ j * (b n * 2 ^ (n - j)) by ring,
      Nat.add_mul_mod_self_left, ih]

theorem dbit_ofBits {b : ℕ → ℕ} (hb : ∀ j, b j ≤ 1) {j n : ℕ} (hj : j < n) :
    dbit3 j (ofBits b n) = b j := by
  have h1 : dbit3 j (ofBits b n) = ofBits b n % 2 ^ (j + 1) / 2 ^ j := by
    unfold dbit3; rw [pow_succ, Nat.mod_mul_right_div_self]
  rw [h1, ofBits_mod hb n hj]
  simp only [ofBits]
  rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos j), Nat.div_eq_of_lt (ofBits_lt hb j), zero_add]

/-- **Lemma `lem:carries`, main statement.**
Paper: D3 §3.2, Lemma `lem:carries` (label `lem:carries`), first sentence. In the model,
`V` is uniform on `{0, …, 2^λ - 1}`, `V'` is the residue of `m - V` modulo `2^λ`, `a_j, a'_j` are
the binary digits of `V, V'`, and `c_j` is the carry into position `j` of `V + V'` (so `c_0 = 0`
and `a_j + a'_j + c_j = m_j + 2 c_{j+1}`, `model_rec`). For every sequence `c` of carries in
`{0,1}` with `c_0 = 0` and every sequence of digit pairs `(x_j, y_j)`, the number of `V` with
carry sequence `c` (positions `0, …, λ`) and digit pairs `(x_j, y_j)` (positions `j < λ`) is `1`
if `x_j + y_j = σ_j := m_j + 2 c_{j+1} - c_j` for every `j < λ`, and `0` otherwise. Hence,
conditional on the carries, the pair sequence is uniform on the product of the sets
`{(a, a') : a + a' = σ_j}`: the pairs are independent and each is uniform on the pairs of bits with
sum `σ_j`, which is the lemma's first statement. Parts (i)–(iv) (the law of `D`, the formula for
`Φ_m`, the moment bound via Hoeffding, the integral bound) are not formalized here. -/
theorem lem_carries_fiber (m lam : ℕ) (c : ℕ → ℕ) (hc0 : c 0 = 0) (hc1 : ∀ j, c j ≤ 1)
    (x y : ℕ → ℕ) (hx : ∀ j, x j ≤ 1) (hy : ∀ j, y j ≤ 1) :
    ((range (2 ^ lam)).filter (fun V => (∀ j ≤ lam, carryAt V (modelV' m lam V) j = c j) ∧
        ∀ j < lam, dbit3 j V = x j ∧ dbit3 j (modelV' m lam V) = y j)).card =
      if ∀ j < lam, x j + y j + c j = dbit3 j m + 2 * c (j + 1) then 1 else 0 := by
  split_ifs with hcond
  · set V0 := ofBits x lam
    set W0 := ofBits y lam
    set Q := 2 ^ lam
    have hQ : 0 < Q := Nat.two_pow_pos lam
    have hV0 : V0 < Q := ofBits_lt hx lam
    have hW0 : W0 < Q := ofBits_lt hy lam
    -- partial sums
    have hpart : ∀ n, n ≤ lam → ofBits x n + ofBits y n = m % 2 ^ n + c n * 2 ^ n := by
      intro n
      induction n with
      | zero => intro _; simp [ofBits, hc0, Nat.mod_one]
      | succ n ih =>
        intro hn
        have ih' := ih (by omega)
        have hcn := hcond n (by omega)
        have hm := mod_two_pow_succ' m n
        simp only [ofBits]
        rw [hm, pow_succ]
        zify at ih' hcn ⊢
        linear_combination ih' + (2 : ℤ) ^ n * hcn
    have hsum : V0 + W0 = m % Q + c lam * Q := hpart lam le_rfl
    -- `V0' = W0`
    have hVW : modelV' m lam V0 = W0 := by
      unfold modelV'
      have hmd := Nat.mod_add_div m Q
      have hcl := hc1 lam
      rcases Nat.lt_or_ge (c lam) 1 with h0 | h1
      · have hc : c lam = 0 := by omega
        rw [hc, zero_mul, add_zero] at hsum
        rw [show m + (Q - V0) = W0 + Q * (m / Q + 1) by rw [mul_add]; omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hW0]
      · have hc : c lam = 1 := by omega
        rw [hc, one_mul] at hsum
        rw [show m + (Q - V0) = W0 + Q * (m / Q) by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hW0]
    rw [Finset.card_eq_one]
    refine ⟨V0, ?_⟩
    rw [Finset.eq_singleton_iff_unique_mem]
    constructor
    · rw [mem_filter, mem_range, hVW]
      refine ⟨hV0, fun j hj => ?_, fun j hj => ⟨dbit_ofBits hx hj, dbit_ofBits hy hj⟩⟩
      unfold carryAt
      rw [ofBits_mod hx lam hj, ofBits_mod hy lam hj, hpart j hj,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos j),
        Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos j)), zero_add]
    · intro V hV
      rw [mem_filter, mem_range] at hV
      exact eq_of_dbit_eq lam V V0 hV.1 hV0
        (fun j hj => by rw [(hV.2.2 j hj).1, dbit_ofBits hx hj])
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro V hV h
    apply hcond
    intro j hj
    have hr := model_rec (m := m) (lam := lam) (V := V) (j := j)
      (le_of_lt (mem_range.1 hV)) hj
    rw [(h.2 j hj).1, (h.2 j hj).2, h.1 j (by omega), h.1 (j + 1) (by omega)] at hr
    exact hr

/-! ## Part C: `prop:Dobstruction`(i) -/

theorem and_mod_two_pow' (a b k : ℕ) : (a % 2 ^ k) &&& (b % 2 ^ k) = (a &&& b) % 2 ^ k := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_mod_two_pow]
  cases decide (i < k) <;> simp

theorem and_div_two_pow' (a b k : ℕ) : (a / 2 ^ k) &&& (b / 2 ^ k) = (a &&& b) / 2 ^ k := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_div_two_pow]

/-- Carry-free addition of numbers below `2^k` stays below `2^k`. -/
theorem add_lt_two_pow_of_and_eq_zero {x y k : ℕ} (hx : x < 2 ^ k) (hy : y < 2 ^ k)
    (h : x &&& y = 0) : x + y < 2 ^ k := by
  rw [add_eq_xor_add_two_and, h]
  simpa using Nat.xor_lt_two_pow hx hy

theorem digits_sum_eq_mod_add (B n : ℕ) (hB : 2 ≤ B) :
    (Nat.digits B n).sum = n % B + (Nat.digits B (n / B)).sum := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.digits_def' (by omega) hn, List.sum_cons]

/-- In a binary addition without carries (`a &&& b = 0`) the base-`2^k` digits add without
carries too: `s_B(a + b) = s_B(a) + s_B(b)` and `(a + b) mod B = a mod B + b mod B`. -/
theorem digits_sum_add_of_and_eq_zero (k : ℕ) (hk : 1 ≤ k) :
    ∀ N a b : ℕ, a + b ≤ N → a &&& b = 0 →
      (Nat.digits (2 ^ k) (a + b)).sum =
        (Nat.digits (2 ^ k) a).sum + (Nat.digits (2 ^ k) b).sum := by
  have hB : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  intro N
  induction N with
  | zero =>
    intro a b hab _
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb; simp
  | succ N ih =>
    intro a b hab h
    rcases Nat.eq_zero_or_pos (a + b) with h0 | hpos
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha hb; simp
    set B := 2 ^ k
    have hBpos : 0 < B := by omega
    have hmod : (a % B) &&& (b % B) = 0 := by rw [and_mod_two_pow', h]; simp
    have hlt : a % B + b % B < B :=
      add_lt_two_pow_of_and_eq_zero (Nat.mod_lt _ hBpos) (Nat.mod_lt _ hBpos) hmod
    have hdiv : (a / B) &&& (b / B) = 0 := by rw [and_div_two_pow', h]; simp
    have hsplit : (a + b) / B = a / B + b / B ∧ (a + b) % B = a % B + b % B := by
      rw [Nat.div_mod_unique hBpos]
      refine ⟨?_, hlt⟩
      have h1 := Nat.mod_add_div a B
      have h2 := Nat.mod_add_div b B
      rw [mul_add]; omega
    have hle : a / B + b / B ≤ N := by
      have h3 : (a + b) / B < a + b := Nat.div_lt_self hpos (by omega)
      omega
    rw [digits_sum_eq_mod_add B (a + b) hB, digits_sum_eq_mod_add B a hB,
      digits_sum_eq_mod_add B b hB, hsplit.1, hsplit.2, ih _ _ hle hdiv]
    ring

theorem mod_add_mod_of_and_eq_zero {k a b : ℕ} (h : a &&& b = 0) :
    (a + b) % 2 ^ k = a % 2 ^ k + b % 2 ^ k := by
  have hBpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hmod : (a % 2 ^ k) &&& (b % 2 ^ k) = 0 := by rw [and_mod_two_pow', h]; simp
  have hlt := add_lt_two_pow_of_and_eq_zero (Nat.mod_lt a hBpos) (Nat.mod_lt b hBpos) hmod
  rw [Nat.add_mod, Nat.mod_eq_of_lt hlt]

/-- `p &&& q = 1` gives odd `p, q` with `(p - 1) &&& (q - 1) = 0`. -/
theorem and_eq_one_iff_aux {p q : ℕ} (h : p &&& q = 1) :
    p % 2 = 1 ∧ q % 2 = 1 ∧ (p - 1) &&& (q - 1) = 0 := by
  have h2 := and_mod_two' p q
  rw [h] at h2
  have hp : p % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one p with h' | h' <;>
      rcases Nat.mod_two_eq_zero_or_one q with h'' | h'' <;> simp_all
  have hq : q % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one q with h'' | h'' <;> simp_all
  refine ⟨hp, hq, ?_⟩
  have hd := and_div_two_pow' p q 1
  rw [h] at hd
  simp only [pow_one] at hd
  have hd' := and_div_two_pow' (p - 1) (q - 1) 1
  simp only [pow_one] at hd'
  have e1 : (p - 1) / 2 = p / 2 := by omega
  have e2 : (q - 1) / 2 = q / 2 := by omega
  rw [e1, e2, hd] at hd'
  have hm := and_mod_two' (p - 1) (q - 1)
  have e3 : (p - 1) % 2 = 0 := by omega
  rw [e3] at hm
  simp at hm
  have := Nat.mod_add_div ((p - 1) &&& (q - 1)) 2
  rw [hm, ← hd'] at this
  simpa using this.symm

/-- An integer `z ≥ 2` that is not a power of `2` has an odd prime factor `r ≤ z`. -/
theorem exists_odd_prime_dvd {z : ℕ} (hz : 1 ≤ z) (hnot : ¬ ∃ x, z = 2 ^ x) :
    ∃ r, r.Prime ∧ r ≠ 2 ∧ r ∣ z ∧ r ≤ z := by
  obtain ⟨v, w, hw, hzw⟩ := Nat.exists_eq_two_pow_mul_odd (n := z) (by omega)
  have hw1 : w ≠ 1 := by
    rintro rfl; exact hnot ⟨v, by simpa using hzw⟩
  refine ⟨w.minFac, Nat.minFac_prime hw1, ?_, ?_, ?_⟩
  · intro h2
    have := Nat.minFac_dvd w
    rw [h2] at this
    exact (Nat.not_even_iff_odd.2 hw) (even_iff_two_dvd.2 this)
  · exact (Nat.minFac_dvd w).trans ⟨2 ^ v, by rw [hzw]; ring⟩
  · have hwpos : 0 < w := hw.pos
    calc w.minFac ≤ w := Nat.minFac_le hwpos
      _ ≤ z := by rw [hzw]; exact Nat.le_mul_of_pos_left w (Nat.two_pow_pos v)

theorem digits_sum_pos (B : ℕ) {a : ℕ} (ha : a ≠ 0) : 1 ≤ (Nat.digits B a).sum := by
  by_contra h
  have h0 : (Nat.digits B a).sum = 0 := by omega
  rw [List.sum_eq_zero_iff] at h0
  exact Nat.getLast_digit_ne_zero B ha (h0 _ (List.getLast_mem _))

/-- If `B ∣ c`, `c ≠ 0`, and an odd prime `r ∣ B - 1` divides `1 + s_B(c)`, then `c + 1` is not
prime (it is `≡ 1 + s_B(c)` mod `B - 1`, so divisible by `r`, and larger than `r`). -/
theorem not_prime_succ_of_dvd {B c r : ℕ} (hB : 2 ≤ B) (hc : c % B = 0)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrd : r ∣ 1 + (Nat.digits B c).sum) (hrB : r ∣ B - 1) :
    ¬ (c + 1).Prime := by
  intro hp
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hrle : r ≤ B - 1 := Nat.le_of_dvd (by omega) hrB
  have hBmod : B % (B - 1) = 1 := by
    obtain ⟨C, hC⟩ : ∃ C, B - 1 = C := ⟨_, rfl⟩
    have hBC : B = 1 + C * 1 := by omega
    rw [hC, hBC, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt (by omega)
  have hmodeq := (Nat.modEq_digits_sum (B - 1) B hBmod c).add_right 1
  have hmodr := hmodeq.of_dvd hrB
  have hrc : r ∣ c + 1 := by
    rw [hmodr.dvd_iff dvd_rfl |>.trans (by rw [add_comm])] 
    exact hrd
  have heq := (Nat.prime_dvd_prime_iff_eq hr hp).1 hrc
  have hcB : B ≤ c := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hc)
  omega

/-- **Proposition `prop:Dobstruction`(i).**
Paper: D3 §1.3, Proposition `prop:Dobstruction` (label `prop:Dobstruction`), part (i); proof in
§9. Let `k ≥ 1`, `B = 2^k`, `M ≥ 1` divisible by `B`, with base-`B` digit sum `σ`. If every odd
prime `r ≤ σ` divides `B - 1` and `σ + 2` is not `2^x + 2^y` with `x, y ≥ 1`, then `m = M + 2` is
not `p + q` with `p, q` prime and `p ∧ q = 1` (bitwise AND). Fully covered; the paper's hypothesis `M ≥ 1` is not needed. -/
theorem Dobstruction_i {k M : ℕ} (hk : 1 ≤ k) (hBM : 2 ^ k ∣ M)
    (hodd : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≤ (Nat.digits (2 ^ k) M).sum → r ∣ 2 ^ k - 1)
    (hpow : ¬ ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ (Nat.digits (2 ^ k) M).sum + 2 = 2 ^ x + 2 ^ y) :
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = M + 2 ∧ p &&& q = 1 := by
  rintro ⟨p, q, hp, hq, hpq, hand⟩
  set B := 2 ^ k with hBdef
  have hB : 2 ≤ B := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  obtain ⟨hpo, hqo, hab⟩ := and_eq_one_iff_aux hand
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  set a := p - 1
  set b := q - 1
  have hsum : a + b = M := by omega
  set σ := (Nat.digits B M).sum
  have hσ : (Nat.digits B a).sum + (Nat.digits B b).sum = σ := by
    have := digits_sum_add_of_and_eq_zero k hk (a + b) a b le_rfl hab
    rw [hsum] at this; exact this.symm
  -- `a` and `b` are multiples of `B`
  have hmodB := mod_add_mod_of_and_eq_zero (k := k) hab
  rw [hsum, Nat.mod_eq_zero_of_dvd hBM] at hmodB
  rw [← hBdef] at hmodB
  have haB : a % B = 0 := by omega
  have hbB : b % B = 0 := by omega
  have hp3 : 3 ≤ p := by omega
  have hq3 : 3 ≤ q := by omega
  have hσa := digits_sum_pos B (a := a) (by omega)
  have hσb := digits_sum_pos B (a := b) (by omega)
  by_cases hx : ∃ e, 1 + (Nat.digits B a).sum = 2 ^ e
  · have hy : ¬ ∃ e, 1 + (Nat.digits B b).sum = 2 ^ e := by
      rintro ⟨e', he'⟩
      obtain ⟨e, he⟩ := hx
      have h1 : 1 ≤ e := by
        rcases Nat.eq_zero_or_pos e with rfl | h
        · simp at he; omega
        · exact h
      have h2 : 1 ≤ e' := by
        rcases Nat.eq_zero_or_pos e' with rfl | h
        · simp at he'; omega
        · exact h
      exact hpow ⟨e, e', h1, h2, by omega⟩
    obtain ⟨r, hr, hr2, hrd, hrle⟩ := exists_odd_prime_dvd (by omega) hy
    have hrB := hodd r hr hr2 (by omega)
    have := not_prime_succ_of_dvd hB (c := b) (by omega) hr hr2 hrd hrB
    exact this (by rw [show b + 1 = q by omega]; exact hq)
  · obtain ⟨r, hr, hr2, hrd, hrle⟩ := exists_odd_prime_dvd (by omega) hx
    have hrB := hodd r hr hr2 (by omega)
    have := not_prime_succ_of_dvd hB (c := a) (by omega) hr hr2 hrd hrB
    exact this (by rw [show a + 1 = p by omega]; exact hp)

/-! ### `prop:Dobstruction`(ii): the elementary part -/

/-- `∑_{i < t} B^i`. -/
def geomB (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => 1 + B * geomB B t

theorem digits_sum_mul_base {B : ℕ} (hB : 2 ≤ B) (N : ℕ) :
    (Nat.digits B (B * N)).sum = (Nat.digits B N).sum := by
  rw [digits_sum_eq_mod_add B _ hB, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by omega),
    zero_add]

theorem digits_sum_geomB {B : ℕ} (hB : 2 ≤ B) : ∀ t, (Nat.digits B (geomB B t)).sum = t
  | 0 => by simp [geomB]
  | t + 1 => by
    simp only [geomB]
    rw [digits_sum_eq_mod_add B _ hB, add_comm 1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega),
      Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero, digits_sum_geomB hB t]
    ring

theorem geomB_succ' (B : ℕ) : ∀ t, geomB B (t + 1) = geomB B t + B ^ t
  | 0 => by simp [geomB]
  | t + 1 => by
    show 1 + B * geomB B (t + 1) = (1 + B * geomB B t) + B ^ (t + 1)
    rw [geomB_succ' B t]; ring

theorem sum_Icc_pow_eq_geomB (K : ℕ) : ∀ t, ∑ i ∈ Icc 1 t, 2 ^ (i * K) = 2 ^ K * geomB (2 ^ K) t
  | 0 => by simp [geomB]
  | t + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega), sum_Icc_pow_eq_geomB K t, geomB_succ']
    rw [show (t + 1) * K = K + K * t by ring, pow_add, pow_mul]
    ring

/-- **Proposition `prop:Dobstruction`(ii), the obstruction part.**
Paper: D3 §1.3, Proposition `prop:Dobstruction` (label `prop:Dobstruction`), part (ii), first two
claims; proof in §9. For odd `t ≥ 3` and any `K ≥ 1` such that every odd prime `r ≤ t` divides
`2^K - 1` (the paper's `K(t)`, the lcm of the orders of `2` modulo these primes, is one such `K`:
see `Kt_spec`), the number `m_t = 2 + ∑_{i=1}^t 2^{iK}` is not `p + q` with `p, q` prime and
`p ∧ q = 1`; and the base-`2^K` digit sum of `m_t - 2` is `t`. Not covered: the claim that
`m_t - 2` has `t` binary digits `1` is not stated in this form, and the growth bounds
`log₂ K(t) ≤ (0.4622 + o(1)) t` and `log K(t) = o(t)` (which use the prime number theorem for
progressions) are not formalized. -/
theorem Dobstruction_ii {t K : ℕ} (ht : t % 2 = 1) (hK : 1 ≤ K)
    (hodd : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≤ t → r ∣ 2 ^ K - 1) :
    (Nat.digits (2 ^ K) (∑ i ∈ Icc 1 t, 2 ^ (i * K))).sum = t ∧
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = (2 + ∑ i ∈ Icc 1 t, 2 ^ (i * K)) ∧ p &&& q = 1 := by
  have hB : 2 ≤ 2 ^ K := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  have hsum : (Nat.digits (2 ^ K) (∑ i ∈ Icc 1 t, 2 ^ (i * K))).sum = t := by
    rw [sum_Icc_pow_eq_geomB, digits_sum_mul_base hB, digits_sum_geomB hB]
  refine ⟨hsum, ?_⟩
  rintro ⟨p, q, hp, hq, hpq, hand⟩
  refine Dobstruction_i (k := K) (M := ∑ i ∈ Icc 1 t, 2 ^ (i * K)) hK
    (by rw [sum_Icc_pow_eq_geomB]; exact dvd_mul_right _ _) ?_ ?_ ⟨p, q, hp, hq, by omega, hand⟩
  · rw [hsum]; exact hodd
  · rintro ⟨x, y, hx, hy, hxy⟩
    rw [hsum] at hxy
    have h2x : 2 ∣ 2 ^ x := dvd_pow_self 2 (by omega)
    have h2y : 2 ∣ 2 ^ y := dvd_pow_self 2 (by omega)
    omega

/-- The paper's `K(t)`: the lcm of the multiplicative orders of `2` modulo the odd primes `r ≤ t`. -/
noncomputable def Kt (t : ℕ) : ℕ :=
  ((Finset.range (t + 1)).filter (fun r => r.Prime ∧ r ≠ 2)).lcm
    (fun r => orderOf (2 : ZMod r))

/-- `K(t) ≥ 1`, and every odd prime `r ≤ t` divides `2^{K(t)} - 1`. -/
theorem Kt_spec (t : ℕ) :
    1 ≤ Kt t ∧ ∀ r : ℕ, r.Prime → r ≠ 2 → r ≤ t → r ∣ 2 ^ Kt t - 1 := by
  have hord : ∀ r, r.Prime → r ≠ 2 → 0 < orderOf (2 : ZMod r) := by
    intro r hr hr2
    have := Fact.mk hr
    have h2 : (2 : ZMod r) ≠ 0 := by
      intro h
      have : ((2 : ℕ) : ZMod r) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at this
      exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 this)
    apply orderOf_pos_iff.2
    rw [isOfFinOrder_iff_pow_eq_one]
    exact ⟨r - 1, by have := hr.two_le; omega, ZMod.pow_card_sub_one_eq_one h2⟩
  constructor
  · apply Nat.pos_of_ne_zero
    intro h0
    rw [Kt, Finset.lcm_eq_zero_iff] at h0
    obtain ⟨r, hr, hr0⟩ := h0
    simp only [mem_filter] at hr
    exact (hord r hr.2.1 hr.2.2).ne' hr0
  · intro r hr hr2 hrt
    have := Fact.mk hr
    have hdvd : orderOf (2 : ZMod r) ∣ Kt t :=
      Finset.dvd_lcm (by simp only [mem_filter, mem_range]; exact ⟨by omega, hr, hr2⟩)
    have hpow : (2 : ZMod r) ^ Kt t = 1 := orderOf_dvd_iff_pow_eq_one.1 hdvd
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow]
    push_cast
    rw [hpow, sub_self]

/-- `prop:Dobstruction`(ii) with the paper's `K(t)`: for odd `t ≥ 3`,
`m_t = 2 + ∑_{i=1}^t 2^{i K(t)}` is not a sum `p + q` of primes with `p ∧ q = 1`. -/
theorem Dobstruction_ii_Kt {t : ℕ} (ht : t % 2 = 1) :
    (Nat.digits (2 ^ Kt t) (∑ i ∈ Icc 1 t, 2 ^ (i * Kt t))).sum = t ∧
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = (2 + ∑ i ∈ Icc 1 t, 2 ^ (i * Kt t)) ∧
      p &&& q = 1 :=
  Dobstruction_ii ht (Kt_spec t).1 (Kt_spec t).2

end D3Carries
end DigitSums
#print axioms DigitSums.D3Carries.norm_W_le_sharp
#print axioms DigitSums.D3Carries.paritycarries_weight_six
#print axioms DigitSums.D3Carries.paritycarries_seven
#print axioms DigitSums.D3Carries.Dobstruction_i
#print axioms DigitSums.D3Carries.carry_rec
#print axioms DigitSums.D3Carries.model_rec
#print axioms DigitSums.D3Carries.lem_carries_fiber
#print axioms DigitSums.D3Carries.Dobstruction_ii
#print axioms DigitSums.D3Carries.Kt_spec
#print axioms DigitSums.D3Carries.Dobstruction_ii_Kt
