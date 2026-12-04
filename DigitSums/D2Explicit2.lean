import Mathlib
import DigitSums.D2Explicit

/-!
# D2, Subsection 4.1, continued: block bounds, the class corollary, and the link to admissibility

Paper: `papers/D2-squarefree/two_summands_elementary.tex`, Subsection `sec:e42-threshold`.

This file continues `DigitSums.D2Explicit` (namespace `DigitSums.D2Explicit`), which it imports and
does not change.

* `e46_block_a`, `e46_block_b` (`lem:e46-block` (a), (b)): bounds for `|S_M(α, h)|` from the
  row sums of the block matrices `B_m(α, g)`, and from finite sets `H_k` of row vectors.
* `cor_e46_classes` (`cor:e46-classes`): the pair count bound from functions `G_h` with
  `|S_M(α, h)| ≤ 2^{L(M)} G_h(α)`, via the integral over `α`.
* `pairAdmissible_of_G`, `classAdmissible_of_G`: the link. The pair bound
  `max_t p^{-2} ∑_h w_t(h) I_h` is an admissible value `e_p(ℓ)` (`PairAdmissible`), and
  `p^{-2} ∑_h I_h` is a one-class bound (`ClassAdmissible`).
* `e42_orbit_b` (`lem:e42-orbit` (b)): from the exponential-sum bound of part (a), taken as a
  hypothesis (it needs the computer-assisted constants `V_w` of `lem:window`), the one-class bound
  `Δ_q(ℓ)`, hence `ClassAdmissible`. The scan `K_w(h, ℓ)` is defined exactly (`Kw`).
* `sigmaGt_le`, `sigmaGt157`: a rigorous upper bound `σ_>(157) ≤ 1.712 · 10^{-3}`.
* `margin647`, `margin647_of_eps`: the final inequality `m'(647, 157) > 0` of `lem:e46-margins`,
  in exact arithmetic, given upper bounds for the admissible values `e_p(647)` as hypotheses.

Not formalized here: `lem:e46-cells`, the second claim of `lem:e42-orbit` (a)
(`K_w(h, ℓ) ≥ ⌊ℓ/B⌋`), `prop:R`, `cor:level`.
-/

namespace DigitSums
namespace D2Explicit2
open Finset DigitSums.D2Explicit

/-! ### Block matrices -/

/-- `B_m(α, t) = ∏_{i < b} A_{m_i}(α, 2^i t)`. The paper's `B_m(α, g)` is `Bblk b m α (g / q)`. -/
noncomputable def Bblk (b : ℕ) (m : ℕ → ℕ) (α t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((List.range b).map (fun i => Amat (m i) α (2 ^ i * t))).prod

theorem Aprod_eq_Bblk (M n : ℕ) (α t : ℝ) : Aprod M n α t = Bblk n (bit M) α t := rfl

theorem Bblk_add (b b' : ℕ) (m : ℕ → ℕ) (α t : ℝ) :
    Bblk (b + b') m α t = Bblk b m α t * Bblk b' (fun i => m (b + i)) α (2 ^ b * t) := by
  unfold Bblk
  rw [List.range_add, List.map_append, List.prod_append, List.map_map]
  have : (fun i => Amat (m i) α (2 ^ i * t)) ∘ (fun i => b + i) =
      fun i => Amat (m (b + i)) α (2 ^ i * (2 ^ b * t)) := by
    funext i
    simp only [Function.comp]
    rw [show (2 : ℝ) ^ (b + i) * t = 2 ^ i * (2 ^ b * t) by rw [pow_add]; ring]
  rw [this]

theorem Bblk_one (m : ℕ → ℕ) (α t : ℝ) : Bblk 1 m α t = Amat (m 0) α t := by
  simp [Bblk]

theorem Bblk_congr {b : ℕ} {m m' : ℕ → ℕ} (h : ∀ i < b, m i = m' i) (α t : ℝ) :
    Bblk b m α t = Bblk b m' α t := by
  unfold Bblk
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [h i (List.mem_range.1 hi)]

/-- The row sum `∑_{c'} |X_{c c'}|`. -/
noncomputable def rowSum (X : Matrix (Fin 2) (Fin 2) ℂ) (c : Fin 2) : ℝ := ∑ c', ‖X c c'‖

theorem rowSum_nonneg (X : Matrix (Fin 2) (Fin 2) ℂ) (c : Fin 2) : 0 ≤ rowSum X c :=
  sum_nonneg (fun _ _ => norm_nonneg _)

/-- The `ℓ¹` norm of a row vector. -/
noncomputable def n1 (v : Fin 2 → ℂ) : ℝ := ∑ c, ‖v c‖

theorem n1_nonneg (v : Fin 2 → ℂ) : 0 ≤ n1 v := sum_nonneg (fun _ _ => norm_nonneg _)

/-- `|(v X)_{c'}| ≤ ∑_c |v_c| |X_{c c'}|`. -/
theorem norm_vecMul_le (v : Fin 2 → ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) (c' : Fin 2) :
    ‖∑ c, v c * X c c'‖ ≤ ∑ c, ‖v c‖ * ‖X c c'‖ :=
  (norm_sum_le _ _).trans (le_of_eq (by simp))

/-- `‖v X‖₁ ≤ ν ‖v‖₁` when every row sum of `|X|` is at most `ν`. -/
theorem n1_vecMul_le (v : Fin 2 → ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) {ν : ℝ}
    (hν : ∀ c, rowSum X c ≤ ν) : n1 (fun c' => ∑ c, v c * X c c') ≤ ν * n1 v := by
  unfold n1
  calc ∑ c', ‖∑ c, v c * X c c'‖ ≤ ∑ c', ∑ c, ‖v c‖ * ‖X c c'‖ :=
        sum_le_sum (fun c' _ => norm_vecMul_le v X c')
    _ = ∑ c, ‖v c‖ * rowSum X c := by
        rw [sum_comm]; apply sum_congr rfl; intro c _; rw [rowSum, mul_sum]
    _ ≤ ∑ c, ‖v c‖ * ν := sum_le_sum (fun c _ => mul_le_mul_of_nonneg_left (hν c) (norm_nonneg _))
    _ = ν * ∑ c, ‖v c‖ := by rw [← sum_mul, mul_comm]

/-- Each row of `|A_m(α, θ)|` has sum at most `1`. -/
theorem rowSum_Amat_le (m : ℕ) (α θ : ℝ) (c : Fin 2) : rowSum (Amat m α θ) c ≤ 1 := by
  have h1 : ‖ee (-α) + ee (α + θ)‖ / 2 ≤ 1 := by
    have := norm_add_le (ee (-α)) (ee (α + θ))
    rw [norm_ee, norm_ee] at this
    linarith
  have h2 : ‖ee θ / 2‖ = 1 / 2 := by rw [norm_div, norm_ee]; simp
  have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  unfold rowSum Amat
  split_ifs <;> fin_cases c <;>
    simp [Fin.sum_univ_two, Matrix.of_apply, norm_ee] <;> first | exact h1 | norm_num

/-- The row sums of `|B|` are submultiplicative. -/
theorem rowSum_mul_le (X Y : Matrix (Fin 2) (Fin 2) ℂ) {a b : ℝ} (ha : ∀ c, rowSum X c ≤ a)
    (hb : ∀ c, rowSum Y c ≤ b) (c : Fin 2) : rowSum (X * Y) c ≤ b * a := by
  have := n1_vecMul_le (fun c₀ => X c c₀) Y hb
  have hb0 : 0 ≤ b := (rowSum_nonneg Y 0).trans (hb 0)
  calc rowSum (X * Y) c = n1 (fun c' => ∑ c₀, X c c₀ * Y c₀ c') := by
        simp [rowSum, n1, Matrix.mul_apply]
    _ ≤ b * n1 (fun c₀ => X c c₀) := this
    _ ≤ b * a := mul_le_mul_of_nonneg_left (ha c) hb0

theorem rowSum_Bblk_le (b : ℕ) (m : ℕ → ℕ) (α t : ℝ) (c : Fin 2) :
    rowSum (Bblk b m α t) c ≤ 1 := by
  induction b generalizing c with
  | zero =>
    fin_cases c <;> simp [rowSum, Bblk, Fin.sum_univ_two, Matrix.one_apply]
  | succ b ih =>
    rw [Bblk_add, Bblk_one]
    have := rowSum_mul_le _ _ ih (rowSum_Amat_le (m (b + 0)) α (2 ^ b * t)) c
    linarith

/-- `ν_b(α, t) = max_m max_c ∑_{c'} |B_m(α, t)|_{c c'}`, the maximum over `m ∈ {0,1}^b`. -/
noncomputable def nuB (b : ℕ) (α t : ℝ) : ℝ :=
  (Finset.univ : Finset ((Fin b → Fin 2) × Fin 2)).sup' ⟨(fun _ => 0, 0), mem_univ _⟩
    (fun mc => rowSum (Bblk b (fun i => if h : i < b then (mc.1 ⟨i, h⟩ : ℕ) else 0) α t) mc.2)

theorem rowSum_le_nuB {b : ℕ} {m : ℕ → ℕ} (hm : ∀ i < b, m i ≤ 1) (α t : ℝ) (c : Fin 2) :
    rowSum (Bblk b m α t) c ≤ nuB b α t := by
  let m' : Fin b → Fin 2 := fun i => ⟨m i, by have := hm i i.2; omega⟩
  have : Bblk b m α t = Bblk b (fun i => if h : i < b then (m' ⟨i, h⟩ : ℕ) else 0) α t :=
    Bblk_congr (fun i hi => by simp [hi, m']) α t
  rw [this]
  exact Finset.le_sup' (fun mc : (Fin b → Fin 2) × Fin 2 =>
    rowSum (Bblk b (fun i => if h : i < b then (mc.1 ⟨i, h⟩ : ℕ) else 0) α t) mc.2)
    (mem_univ (m', c))

theorem nuB_nonneg (b : ℕ) (α t : ℝ) : 0 ≤ nuB b α t :=
  (rowSum_nonneg _ _).trans (rowSum_le_nuB (m := fun _ => 0) (fun _ _ => by omega) α t 0)

/-! ### Lemma `lem:e46-block` -/

/-- The row vector `u_n = e_0 A_{m_0} ⋯ A_{m_{n-1}}`. -/
noncomputable def uRow (M n : ℕ) (α t : ℝ) : Fin 2 → ℂ := fun c => Aprod M n α t 0 c

theorem uRow_add (M n b : ℕ) (α t : ℝ) :
    uRow M (n + b) α t = fun c' => ∑ c, uRow M n α t c *
      Bblk b (fun i => bit M (n + i)) α (2 ^ n * t) c c' := by
  funext c'
  simp only [uRow, Aprod_eq_Bblk, Bblk_add, Matrix.mul_apply]

theorem n1_uRow_zero (M : ℕ) (α t : ℝ) : n1 (uRow M 0 α t) = 1 := by
  simp [n1, uRow, Aprod, Fin.sum_univ_two, Matrix.one_apply]

theorem n1_uRow_mono (M : ℕ) (α t : ℝ) {a n : ℕ} (h : a ≤ n) :
    n1 (uRow M n α t) ≤ n1 (uRow M a α t) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [uRow_add]
  have := n1_vecMul_le (uRow M a α t) _ (rowSum_Bblk_le b (fun i => bit M (a + i)) α (2 ^ a * t))
  linarith

theorem norm_SM_le_n1 (M : ℕ) (α : ℝ) (h q : ℤ) {n : ℕ} (hn : n ≤ M.size) :
    ‖SM M α h q‖ ≤ 2 ^ M.size * n1 (uRow M n α ((h : ℝ) / q)) := by
  rw [lem_e46_transfer, norm_mul]
  have h1 : ‖Aprod M M.size α ((h : ℝ) / q) 0 0‖ ≤ n1 (uRow M M.size α ((h : ℝ) / q)) := by
    simp only [n1, uRow, Fin.sum_univ_two]
    linarith [norm_nonneg (Aprod M M.size α ((h : ℝ) / q) 0 1)]
  have h2 := n1_uRow_mono M α ((h : ℝ) / q) hn
  simp only [norm_pow, Complex.norm_ofNat]
  have : (0 : ℝ) ≤ 2 ^ M.size := by positivity
  nlinarith

/-- **Lemma `lem:e46-block` (a).** Let `q`, `h` be integers, `α` real, `b, K` natural numbers and
`o` with `L(M) ≥ o + K b`. Then
`|S_M(α, h)| ≤ 2^{L(M)} ∏_{k < K} ν_b(α, 2^{o + k b} h)`, where `ν_b(α, g)` is the paper's
`max_m max_c ∑_{c'} |B_m(α, g)|_{c c'}` (here with `t = g / q`). Fully covered; the paper's
assumptions `q ≥ 3` odd, `b ≥ 1`, `o < b` are not needed. -/
theorem e46_block_a (M : ℕ) (α : ℝ) (h q : ℤ) (b K o : ℕ) (hL : o + K * b ≤ M.size) :
    ‖SM M α h q‖ ≤ 2 ^ M.size * ∏ k ∈ range K, nuB b α (2 ^ (o + k * b) * ((h : ℝ) / q)) := by
  set t : ℝ := (h : ℝ) / q
  have key : ∀ K, n1 (uRow M (o + K * b) α t) ≤ ∏ k ∈ range K, nuB b α (2 ^ (o + k * b) * t) := by
    intro K
    induction K with
    | zero =>
      simp only [zero_mul, add_zero, prod_range_zero]
      have := n1_uRow_mono M α t (Nat.zero_le o)
      rw [n1_uRow_zero] at this; exact this
    | succ K ih =>
      rw [show o + (K + 1) * b = (o + K * b) + b by ring, uRow_add, prod_range_succ]
      have hstep := n1_vecMul_le (uRow M (o + K * b) α t) _
        (rowSum_le_nuB (b := b) (m := fun i => bit M (o + K * b + i)) (fun i _ => bit_le_one M _) α
          (2 ^ (o + K * b) * t))
      have hν := nuB_nonneg b α (2 ^ (o + K * b) * t)
      calc _ ≤ _ := hstep
        _ ≤ nuB b α (2 ^ (o + K * b) * t) * ∏ k ∈ range K, nuB b α (2 ^ (o + k * b) * t) :=
            mul_le_mul_of_nonneg_left ih hν
        _ = _ := mul_comm _ _
  exact (norm_SM_le_n1 M α h q hL).trans
    (mul_le_mul_of_nonneg_left (key K) (by positivity))

/-- A convex combination of the vectors of `H` dominating `x` coordinatewise. -/
def ConvDom (H : Finset (Fin 2 → ℝ)) (x : Fin 2 → ℝ) : Prop :=
  ∃ lam : (Fin 2 → ℝ) → ℝ, (∀ w ∈ H, 0 ≤ lam w) ∧ ∑ w ∈ H, lam w = 1 ∧
    ∀ c', x c' ≤ ∑ w ∈ H, lam w * w c'

/-- **Lemma `lem:e46-block` (b).** Let `q`, `h` be integers, `α` real, `b, K` natural numbers,
`H_0 = {(1, 0)}`, and for `k < K` let `H_{k+1}` be a finite set of row vectors such that for every
`v ∈ H_k` and every digit block `m ∈ {0,1}^b` the vector `v |B_m(α, 2^{k b} h)|` is dominated
coordinatewise by a convex combination of elements of `H_{k+1}`. If `L(M) ≥ K b`, then
`|S_M(α, h)| ≤ 2^{L(M)} β` for every `β ≥ max_{v ∈ H_K} (v_0 + v_1)`. Fully covered (the
"nonnegative" requirement on the `H_k` and `q ≥ 3` odd are not needed). -/
theorem e46_block_b (M : ℕ) (α : ℝ) (h q : ℤ) (b K : ℕ) (H : ℕ → Finset (Fin 2 → ℝ))
    (hH0 : H 0 = {![1, 0]})
    (hdom : ∀ k < K, ∀ v ∈ H k, ∀ m : ℕ → ℕ, (∀ i < b, m i ≤ 1) →
      ConvDom (H (k + 1)) (fun c' => ∑ c, v c * ‖Bblk b m α (2 ^ (k * b) * ((h : ℝ) / q)) c c'‖))
    (hL : K * b ≤ M.size) (β : ℝ) (hβ : ∀ v ∈ H K, v 0 + v 1 ≤ β) :
    ‖SM M α h q‖ ≤ 2 ^ M.size * β := by
  set t : ℝ := (h : ℝ) / q
  -- invariant: `|u_{k b}|` is dominated by a convex combination of elements of `H_k`
  have inv : ∀ k ≤ K, ConvDom (H k) (fun c => ‖uRow M (k * b) α t c‖) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => 1, by simp, by simp [hH0], ?_⟩
      intro c'
      rw [hH0, sum_singleton]
      fin_cases c' <;> simp [uRow, Aprod]
    | succ k ih =>
      intro hk
      obtain ⟨lam, hlam0, hlam1, hlamd⟩ := ih (by omega)
      set mk : ℕ → ℕ := fun i => bit M (k * b + i)
      have hmk : ∀ i < b, mk i ≤ 1 := fun i _ => bit_le_one M _
      have hd := fun v (hv : v ∈ H k) => hdom k (by omega) v hv mk hmk
      choose! mu hmu0 hmu1 hmud using hd
      refine ⟨fun w' => ∑ w ∈ H k, lam w * mu w w', ?_, ?_, ?_⟩
      · intro w' hw'
        exact sum_nonneg (fun w hw => mul_nonneg (hlam0 w hw) (hmu0 w hw w' hw'))
      · rw [sum_comm]
        rw [← hlam1]
        apply sum_congr rfl
        intro w hw
        rw [← mul_sum, hmu1 w hw, mul_one]
      · intro c'
        have hu : uRow M ((k + 1) * b) α t = fun c' => ∑ c, uRow M (k * b) α t c *
            Bblk b mk α (2 ^ (k * b) * t) c c' := by
          rw [show (k + 1) * b = k * b + b by ring, uRow_add]
        rw [hu]
        set B := Bblk b mk α (2 ^ (k * b) * t)
        calc ‖∑ c, uRow M (k * b) α t c * B c c'‖
            ≤ ∑ c, ‖uRow M (k * b) α t c‖ * ‖B c c'‖ := norm_vecMul_le _ _ c'
          _ ≤ ∑ c, (∑ w ∈ H k, lam w * w c) * ‖B c c'‖ :=
              sum_le_sum (fun c _ => mul_le_mul_of_nonneg_right (hlamd c) (norm_nonneg _))
          _ = ∑ w ∈ H k, lam w * ∑ c, w c * ‖B c c'‖ := by
              simp only [sum_mul, mul_sum]
              rw [sum_comm]
              apply sum_congr rfl; intro w _; apply sum_congr rfl; intro c _; ring
          _ ≤ ∑ w ∈ H k, lam w * ∑ w' ∈ H (k + 1), mu w w' * w' c' :=
              sum_le_sum (fun w hw => mul_le_mul_of_nonneg_left (hmud w hw c') (hlam0 w hw))
          _ = ∑ w' ∈ H (k + 1), (∑ w ∈ H k, lam w * mu w w') * w' c' := by
              simp only [mul_sum, sum_mul]
              rw [sum_comm]
              apply sum_congr rfl; intro w' _; apply sum_congr rfl; intro w _; ring
  obtain ⟨lam, hlam0, hlam1, hlamd⟩ := inv K le_rfl
  have hn1 : n1 (uRow M (K * b) α t) ≤ β := by
    calc n1 (uRow M (K * b) α t) = ‖uRow M (K * b) α t 0‖ + ‖uRow M (K * b) α t 1‖ := by
          simp [n1, Fin.sum_univ_two]
      _ ≤ (∑ w ∈ H K, lam w * w 0) + ∑ w ∈ H K, lam w * w 1 := add_le_add (hlamd 0) (hlamd 1)
      _ = ∑ w ∈ H K, lam w * (w 0 + w 1) := by rw [← sum_add_distrib]; simp [mul_add]
      _ ≤ ∑ w ∈ H K, lam w * β :=
          sum_le_sum (fun w hw => mul_le_mul_of_nonneg_left (hβ w hw) (hlam0 w hw))
      _ = β := by rw [← sum_mul, hlam1, one_mul]
  exact (norm_SM_le_n1 M α h q hL).trans (mul_le_mul_of_nonneg_left hn1 (by positivity))

/-! ### Corollary `cor:e46-classes` -/

theorem continuous_ee : Continuous ee := by unfold ee; fun_prop

/-- `∫_0^1 e(α k) dα = [k = 0]` for an integer `k`. -/
theorem integral_ee_int (k : ℤ) :
    ∫ α in (0 : ℝ)..1, ee (α * k) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · simp [hk]
  · have hc : (2 * Real.pi * Complex.I * k : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hk]
    have : ∀ α : ℝ, ee (α * k) = Complex.exp ((2 * Real.pi * Complex.I * k) * α) := by
      intro α; unfold ee; congr 1; push_cast; ring
    simp only [this]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp ((2 * Real.pi * Complex.I * k) * ((1 : ℝ) : ℂ)) = 1 := by
      have := (ee_eq_one_iff (k : ℝ)).2 ⟨k, rfl⟩
      rw [← this]; unfold ee; congr 1; push_cast; ring
    rw [h1]; simp

/-- The weight `w_t(h)`: `2 |cos(π h t / q)|` if `q ∤ t`, and `1` if `q ∣ t`. -/
noncomputable def wt (q : ℕ) (t : ℤ) (h : ℕ) : ℝ :=
  if (q : ℤ) ∣ t then 1 else 2 * |Real.cos (Real.pi * h * t / q)|

theorem modEq_iff_dvd_sub {q ra rb : ℕ} : ra % q = rb % q ↔ (q : ℤ) ∣ ((ra : ℤ) - rb) := by
  rw [← dvd_neg, neg_sub]; exact Nat.modEq_iff_dvd

/-- **Corollary `cor:e46-classes`.** Let `q ≥ 1`, `M` a natural number, and for `1 ≤ h ≤ q - 1`
let `G_h` be an integrable function on `[0, 1]` with `|S_M(α, h)| ≤ 2^{L(M)} G_h(α)` for every
`α ∈ [0, 1]`. For every integer `d` and all residues `r_a, r_b`, with `t = r_a - r_b`, the number
`C` of `x ≤ M` with `s(x) - s(M - x) = d` and `x ≡ r_a` or `x ≡ r_b (mod q)` satisfies
`|C - |{r_a, r_b}| N^{(d)}(M)/q| ≤ (2^{L(M)}/q) ∑_{h=1}^{q-1} w_t(h) ∫_0^1 G_h`.
Fully covered. The hypothesis on `G_h` is asked only for the one `M` in question (the paper asks
it for all `M` with `L(M) ≥ ℓ`), and `q ≥ 3` odd is not needed. -/
theorem cor_e46_classes (M : ℕ) {q : ℕ} (hq : 0 < q) (G : ℕ → ℝ → ℝ)
    (hGi : ∀ j, 1 ≤ j → j < q → IntervalIntegrable (G j) MeasureTheory.volume 0 1)
    (hG : ∀ j, 1 ≤ j → j < q → ∀ α ∈ Set.Icc (0 : ℝ) 1,
      ‖SM M α j q‖ ≤ 2 ^ M.size * G j α)
    (d : ℤ) (ra rb : ℕ) :
    |(classCount M d q ra rb : ℝ) - (if ra % q = rb % q then 1 else 2) * (Nd d M : ℝ) / q| ≤
      2 ^ M.size / q * ∑ j ∈ Ico 1 q, wt q ((ra : ℤ) - rb) j * ∫ α in (0 : ℝ)..1, G j α := by
  set L := M.size
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  -- the coefficients `c(j)`
  set cc : ℕ → ℂ := fun j => if ra % q = rb % q then ee (-((j : ℝ) * ra / q))
    else ee (-((j : ℝ) * ra / q)) + ee (-((j : ℝ) * rb / q)) with hcc
  -- the indicator of the union of the two classes
  have hind : ∀ x : ℕ, (if x % q = ra % q ∨ x % q = rb % q then (1 : ℂ) else 0) =
      (1 / q : ℂ) * ∑ j ∈ range q, cc j * ee ((j : ℤ) * (x : ℝ) / (q : ℤ)) := by
    intro x
    have e : ∀ (r : ℕ) (j : ℕ), ee ((j : ℝ) * (((x : ℤ) - r : ℤ) : ℝ) / q) =
        ee (-((j : ℝ) * r / q)) * ee ((j : ℤ) * (x : ℝ) / (q : ℤ)) := by
      intro r j; rw [← ee_add]; congr 1; push_cast; ring
    have ia := ind_modEq hq x ra
    have ib := ind_modEq hq x rb
    simp only [e] at ia ib
    by_cases hs : ra % q = rb % q
    · have : (x % q = ra % q ∨ x % q = rb % q) ↔ x ≡ ra [MOD q] := by
        unfold Nat.ModEq; rw [← hs]; tauto
      rw [if_congr this rfl rfl, ia]
      simp only [hcc, if_pos hs]
    · rw [show (1 / q : ℂ) * ∑ j ∈ range q, cc j * ee ((j : ℤ) * (x : ℝ) / (q : ℤ)) =
          (1 / q : ℂ) * ∑ j ∈ range q, ee (-((j : ℝ) * ra / q)) * ee ((j : ℤ) * (x : ℝ) / (q : ℤ)) +
          (1 / q : ℂ) * ∑ j ∈ range q, ee (-((j : ℝ) * rb / q)) * ee ((j : ℤ) * (x : ℝ) / (q : ℤ)) by
          simp only [hcc, if_neg hs, add_mul, sum_add_distrib, mul_add]]
      rw [← ia, ← ib]
      unfold Nat.ModEq
      by_cases h1 : x % q = ra % q <;> by_cases h2 : x % q = rb % q <;> simp [h1, h2]
      all_goals simp_all
  -- the integrals `I(j) = ∫ S_M(α, j) e(-α d) dα`
  set Ij : ℕ → ℂ := fun j => ∫ α in (0 : ℝ)..1, SM M α j q * ee (-(α * d)) with hIj
  have hIjx : ∀ j : ℕ, Ij j = ∑ x ∈ range (M + 1), ee ((j : ℤ) * (x : ℝ) / (q : ℤ)) *
      (if (s x : ℤ) - s (M - x) = d then (1 : ℂ) else 0) := by
    intro j
    simp only [hIj, SM, sum_mul]
    rw [intervalIntegral.integral_finsetSum]
    · apply sum_congr rfl
      intro x _
      have : ∀ α : ℝ, ee (α * ((s x : ℝ) - s (M - x)) + (j : ℤ) * (x : ℝ) / (q : ℤ)) *
          ee (-(α * d)) = ee ((j : ℤ) * (x : ℝ) / (q : ℤ)) *
            ee (α * (((s x : ℤ) - s (M - x) - d : ℤ) : ℝ)) := by
        intro α; rw [← ee_add, ← ee_add]; congr 1; push_cast; ring
      simp only [this]
      rw [intervalIntegral.integral_const_mul, integral_ee_int]
      congr 1
      by_cases hD : (s x : ℤ) - s (M - x) = d
      · simp [hD]
      · rw [if_neg (by omega), if_neg hD]
    · intro x _
      apply Continuous.intervalIntegrable
      exact ((continuous_ee.comp (by fun_prop)).mul (continuous_ee.comp (by fun_prop)))
  -- `C = q⁻¹ ∑_j c(j) I(j)`
  have hC : ((classCount M d q ra rb : ℝ) : ℂ) = (1 / q : ℂ) * ∑ j ∈ range q, cc j * Ij j := by
    have : ((classCount M d q ra rb : ℝ) : ℂ) = ∑ x ∈ range (M + 1),
        (if (s x : ℤ) - s (M - x) = d then (1 : ℂ) else 0) *
        (if x % q = ra % q ∨ x % q = rb % q then (1 : ℂ) else 0) := by
      rw [classCount, card_filter]; push_cast
      apply sum_congr rfl; intro x _
      by_cases h1 : (s x : ℤ) - s (M - x) = d <;>
        by_cases h2 : (x % q = ra % q ∨ x % q = rb % q) <;> simp [h1, h2]
    rw [this]
    simp only [hind, hIjx, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro x _; apply sum_congr rfl; intro j _; ring
  have hI0 : Ij 0 = ((Nd d M : ℝ) : ℂ) := by
    have : Ij 0 = ∑ x ∈ range (M + 1), (if (s x : ℤ) - s (M - x) = d then (1 : ℂ) else 0) := by
      rw [hIjx]; apply sum_congr rfl; intro x _; simp
    rw [this]; unfold Nd; rw [card_filter]; push_cast
    apply sum_congr rfl; intro x _; split_ifs <;> simp
  have hc0 : cc 0 = ((if ra % q = rb % q then 1 else 2 : ℝ) : ℂ) := by
    simp only [hcc]; split_ifs <;> simp; norm_num
  -- the bound for `j ≥ 1`
  have hIb : ∀ j, 1 ≤ j → j < q → ‖Ij j‖ ≤ 2 ^ L * ∫ α in (0 : ℝ)..1, G j α := by
    intro j hj1 hjq
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    · refine MeasureTheory.ae_of_all _ (fun α hα => ?_)
      rw [norm_mul, norm_ee, mul_one]
      exact hG j hj1 hjq α ⟨hα.1.le, hα.2⟩
    · exact (hGi j hj1 hjq).const_mul _
  have hcb : ∀ j, ‖cc j‖ = wt q ((ra : ℤ) - rb) j := by
    intro j
    simp only [hcc, wt]
    by_cases hs : ra % q = rb % q
    · rw [if_pos hs, if_pos (modEq_iff_dvd_sub.1 hs), norm_ee]
    · rw [if_neg hs, if_neg (fun h => hs (modEq_iff_dvd_sub.2 h)), norm_ee_add_ee]
      rw [show Real.pi * (-((j : ℝ) * rb / q) - -((j : ℝ) * ra / q)) =
        Real.pi * j * (((ra : ℤ) - rb : ℤ) : ℝ) / q by push_cast; ring]
  have key : ((classCount M d q ra rb : ℝ) : ℂ) -
      (((if ra % q = rb % q then 1 else 2 : ℝ) * (Nd d M : ℝ) / q : ℝ) : ℂ) =
      (1 / q : ℂ) * ∑ j ∈ Ico 1 q, cc j * Ij j := by
    rw [hC, range_eq_Ico, sum_eq_sum_Ico_succ_bot hq, hc0, hI0]
    push_cast
    field_simp
    ring
  have hwt0 : ∀ j, 0 ≤ wt q ((ra : ℤ) - rb) j := by
    intro j; unfold wt; split_ifs <;> positivity
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, key, norm_mul]
  have hq1 : ‖(1 / q : ℂ)‖ = 1 / q := by rw [norm_div, norm_one, Complex.norm_natCast]
  rw [hq1]
  calc 1 / (q : ℝ) * ‖∑ j ∈ Ico 1 q, cc j * Ij j‖
      ≤ 1 / q * ∑ j ∈ Ico 1 q, wt q ((ra : ℤ) - rb) j * (2 ^ L * ∫ α in (0 : ℝ)..1, G j α) := by
        gcongr
        refine (norm_sum_le _ _).trans (sum_le_sum (fun j hj => ?_))
        rw [norm_mul, hcb]
        have hj := mem_Ico.1 hj
        exact mul_le_mul_of_nonneg_left (hIb j hj.1 hj.2) (hwt0 j)
    _ = 2 ^ L / q * ∑ j ∈ Ico 1 q, wt q ((ra : ℤ) - rb) j * ∫ α in (0 : ℝ)..1, G j α := by
        rw [mul_sum, mul_sum]; apply sum_congr rfl; intro j _; ring

/-! ### The link to admissibility -/

/-- **The pair bound is admissible** (the sentence "By Corollary `cor:e46-classes`, the number
`max_t p^{-2} ∑_{h=1}^{p^2-1} w_t(h) I_h` ... is an admissible value of `e_p(ℓ)`", before
`prop:e46-condition`). If for `1 ≤ h ≤ p^2 - 1` the integrable `G_h` satisfy
`|S_M(α, h)| ≤ 2^ℓ G_h(α)` on `[0, 1]` for every `M` with `L(M) = ℓ`, and `e` is at least
`p^{-2} ∑_h w_t(h) ∫_0^1 G_h` for every residue `t`, then `e` is admissible (`PairAdmissible`). -/
theorem pairAdmissible_of_G (p ℓ : ℕ) (hp : 0 < p) (G : ℕ → ℝ → ℝ)
    (hGi : ∀ j, 1 ≤ j → j < p ^ 2 → IntervalIntegrable (G j) MeasureTheory.volume 0 1)
    (hG : ∀ M : ℕ, M.size = ℓ → ∀ j, 1 ≤ j → j < p ^ 2 → ∀ α ∈ Set.Icc (0 : ℝ) 1,
      ‖SM M α j ((p ^ 2 : ℕ) : ℤ)‖ ≤ 2 ^ ℓ * G j α)
    (e : ℝ) (he : ∀ t : ℤ,
      1 / (p : ℝ) ^ 2 * ∑ j ∈ Ico 1 (p ^ 2), wt (p ^ 2) t j * ∫ α in (0 : ℝ)..1, G j α ≤ e) :
    PairAdmissible p ℓ e := by
  intro M hM d _ _ ra rb
  have hq : 0 < p ^ 2 := by positivity
  have := cor_e46_classes M hq G hGi (fun j h1 h2 α hα => hM ▸ hG M hM j h1 h2 α hα) d ra rb
  rw [hM] at this
  push_cast at this
  refine this.trans ?_
  have h2 := he ((ra : ℤ) - rb)
  rw [show (2 : ℝ) ^ ℓ / (p : ℝ) ^ 2 * ∑ j ∈ Ico 1 (p ^ 2), wt (p ^ 2) ((ra : ℤ) - rb) j *
      ∫ α in (0 : ℝ)..1, G j α = 2 ^ ℓ * (1 / (p : ℝ) ^ 2 * ∑ j ∈ Ico 1 (p ^ 2),
      wt (p ^ 2) ((ra : ℤ) - rb) j * ∫ α in (0 : ℝ)..1, G j α) by ring]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **The one-class bound** (`p^{-2} ∑_h I_h`, of which twice is admissible by
`PairAdmissible.of_class`): under the same hypotheses on `G_h`, `p^{-2} ∑_h ∫_0^1 G_h` is a
one-class bound (`ClassAdmissible`). -/
theorem classAdmissible_of_G (p ℓ : ℕ) (hp : 0 < p) (G : ℕ → ℝ → ℝ)
    (hGi : ∀ j, 1 ≤ j → j < p ^ 2 → IntervalIntegrable (G j) MeasureTheory.volume 0 1)
    (hG : ∀ M : ℕ, M.size = ℓ → ∀ j, 1 ≤ j → j < p ^ 2 → ∀ α ∈ Set.Icc (0 : ℝ) 1,
      ‖SM M α j ((p ^ 2 : ℕ) : ℤ)‖ ≤ 2 ^ ℓ * G j α) :
    ClassAdmissible p ℓ (1 / (p : ℝ) ^ 2 * ∑ j ∈ Ico 1 (p ^ 2), ∫ α in (0 : ℝ)..1, G j α) := by
  intro M hM d _ _ r
  have hq : 0 < p ^ 2 := by positivity
  have := cor_e46_classes M hq G hGi (fun j h1 h2 α hα => hM ▸ hG M hM j h1 h2 α hα) d r r
  rw [hM, if_pos rfl, one_mul] at this
  push_cast at this
  refine this.trans (le_of_eq ?_)
  have hw : ∀ j, wt (p ^ 2) ((r : ℤ) - r) j = 1 := by intro j; simp [wt]
  simp only [hw, one_mul]
  ring

/-! ### Lemma `lem:e42-orbit` -/

/-- The test of the scan: `1/6 ≤ ‖2^j h / q‖ ≤ 1/3`, decided exactly on the residue `2^j h mod q`
(with `u = (2^j h) mod q`, `‖2^j h/q‖ = min(u, q - u)/q`). -/
def scanTest (q : ℕ) (h : ℤ) (j : ℕ) : Prop :=
  let u := ((2 ^ j * h) % q).toNat
  q ≤ 6 * min u (q - u) ∧ 3 * min u (q - u) ≤ q

instance (q : ℕ) (h : ℤ) (j : ℕ) : Decidable (scanTest q h j) := by
  unfold scanTest; infer_instance

/-- The scan from position `j` with `fuel` steps left. -/
def scanAux (q w ℓ : ℕ) (h : ℤ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, j =>
    if j + w ≤ ℓ ∧ scanTest q h j then scanAux q w ℓ h fuel (j + w) + 1
    else scanAux q w ℓ h fuel (j + 1)

/-- `K_w(h, ℓ)`: the number of windows taken by the scan of `lem:e42-orbit` ("Scan
`j = 0, 1, 2, …`: if `j + w ≤ ℓ` and `1/6 ≤ ‖2^j h/q‖ ≤ 1/3`, take the window and continue at
`j + w`, and otherwise continue at `j + 1`"). `ℓ + 1` steps suffice, since `j` grows by at least
one per step and no window starts after `ℓ - w`. -/
def Kw (q w ℓ : ℕ) (h : ℤ) : ℕ := scanAux q w ℓ h (ℓ + 1) 0

/-- A hand-checked value: for `q = 9`, `h = 1`, `w = 4`, `ℓ = 20` the scan takes the windows
starting at `1`, `7`, `13` (where `2^j ≡ 2 (mod 9)`), and not the one at `19` (`19 + 4 > 20`). -/
example : Kw 9 4 20 1 = 3 := by decide

/-- `Δ_q(ℓ) = min_{w ∈ {4,6,8,10,12}} q^{-1} ∑_{h=1}^{q-1} V_w^{K_w(h, ℓ)}`, for given constants
`V_w`. -/
noncomputable def DeltaQ (q ℓ : ℕ) (V : ℕ → ℝ) : ℝ :=
  ({4, 6, 8, 10, 12} : Finset ℕ).inf' ⟨4, by simp⟩
    (fun w => 1 / (q : ℝ) * ∑ j ∈ Ico 1 q, V w ^ Kw q w ℓ j)

/-- **The first claim of `lem:e42-orbit` (a)**, as a hypothesis: for `w ∈ {4,6,8,10,12}`, every
`M` with `L(M) = ℓ`, every `h` not divisible by `q` and every real `α`,
`|∑_{0 ≤ x ≤ M} e(α (s(x) - s(M - x)) + h x / q)| ≤ 2^ℓ V_w^{K_w(h, ℓ)}`. Its proof uses the
paragraph "A window" of the proof of the computer-assisted `lem:window`, whose constants `V_w`
(`V_4 ≤ 0.9675`, …, `V_12 ≤ 0.7981`) come from a floating-point branch-and-bound; it is not
formalized here. -/
def OrbitA (q ℓ : ℕ) (V : ℕ → ℝ) : Prop :=
  ∀ w ∈ ({4, 6, 8, 10, 12} : Finset ℕ), ∀ M : ℕ, M.size = ℓ → ∀ h : ℤ, ¬ (q : ℤ) ∣ h →
    ∀ α : ℝ, ‖SM M α h q‖ ≤ 2 ^ ℓ * V w ^ Kw q w ℓ h

/-- **Lemma `lem:e42-orbit` (b)**, from part (a). Let `q ≥ 1` and assume `OrbitA q ℓ V`. For every
`M` with `L(M) = ℓ`, every integer `d` and every residue `r` modulo `q`,
`|#{0 ≤ x ≤ M : x ≡ r (q), s(x) - s(M - x) = d} - N^{(d)}(M)/q| ≤ 2^ℓ Δ_q(ℓ)`.
Covered given (a); (a) itself is the hypothesis `OrbitA`. -/
theorem e42_orbit_b {q ℓ : ℕ} (hq : 0 < q) (V : ℕ → ℝ) (hA : OrbitA q ℓ V) (M : ℕ)
    (hM : M.size = ℓ) (d : ℤ) (r : ℕ) :
    |(classCount M d q r r : ℝ) - (Nd d M : ℝ) / q| ≤ 2 ^ ℓ * DeltaQ q ℓ V := by
  obtain ⟨w, hw, hmin⟩ := Finset.exists_mem_eq_inf' (s := ({4, 6, 8, 10, 12} : Finset ℕ))
    ⟨4, by simp⟩ (fun w => 1 / (q : ℝ) * ∑ j ∈ Ico 1 q, V w ^ Kw q w ℓ j)
  rw [DeltaQ, hmin]
  have := cor_e46_classes M hq (fun j _ => V w ^ Kw q w ℓ j)
    (fun j _ _ => intervalIntegrable_const)
    (fun j h1 h2 α _ => by
      rw [hM]
      apply hA w hw M hM j
      intro hd
      have := Int.le_of_dvd (by omega) hd
      omega) d r r
  rw [if_pos rfl, one_mul, hM] at this
  refine this.trans (le_of_eq ?_)
  have hw1 : ∀ j, wt q ((r : ℤ) - r) j = 1 := by intro j; simp [wt]
  simp only [hw1, one_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- `lem:e42-orbit` (b) in the form used by `lem:e42-shape`: `Δ_{p^2}(ℓ)` is a one-class bound. -/
theorem classAdmissible_DeltaQ {p ℓ : ℕ} (hp : 0 < p) (V : ℕ → ℝ) (hA : OrbitA (p ^ 2) ℓ V) :
    ClassAdmissible p ℓ (DeltaQ (p ^ 2) ℓ V) := by
  intro M hM d _ _ r
  have := e42_orbit_b (by positivity) V hA M hM d r
  push_cast at this
  exact this

/-! ### A rigorous bound for `σ_>(P)` -/

/-- `σ_>(P) ≤ ∑_{P < p ≤ 2Y} p^{-2} + 1/(2Y)` (the primes `p > 2Y` are odd, `p = 2k + 1` with
`k ≥ Y`, and `∑_{k ≥ Y} (2k)^{-2} ≤ 1/(2Y)`). -/
theorem sigmaGt_le (P Y : ℕ) (hY : 1 ≤ Y) (Q : ℕ → Prop) [DecidablePred Q]
    (hQ : ∀ p, p.Prime → P < p → p ≤ 2 * Y → Q p) :
    sigmaGt P ≤ ∑ p ∈ (Ioc P (2 * Y)).filter Q, 1 / (p : ℝ) ^ 2 + 1 / (2 * Y) := by
  unfold sigmaGt
  apply Real.tsum_le_of_sum_le (fun p => by dsimp only; split_ifs <;> positivity)
  intro s
  rw [← sum_filter_add_sum_filter_not s (fun n => n ≤ 2 * Y)]
  apply add_le_add
  · rw [sum_filter, sum_filter]
    calc ∑ a ∈ s, (if a ≤ 2 * Y then (if a.Prime ∧ P < a then 1 / (a : ℝ) ^ 2 else 0) else 0)
        = ∑ a ∈ s.filter (fun a => a ≤ 2 * Y ∧ a.Prime ∧ P < a), 1 / (a : ℝ) ^ 2 := by
          rw [sum_filter]; apply sum_congr rfl; intro a _
          by_cases h1 : a ≤ 2 * Y <;> by_cases h2 : a.Prime ∧ P < a <;> simp [h1, h2]
      _ ≤ ∑ a ∈ (Ioc P (2 * Y)).filter Q, 1 / (a : ℝ) ^ 2 := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro a ha
            simp only [mem_filter, mem_Ioc] at ha ⊢
            exact ⟨⟨ha.2.2.2, ha.2.1⟩, hQ a ha.2.2.1 ha.2.2.2 ha.2.1⟩
          · intro _ _ _; positivity
      _ = ∑ a ∈ Ioc P (2 * Y), if Q a then 1 / (a : ℝ) ^ 2 else 0 := by rw [sum_filter]
  · set F := s.filter (fun n => ¬ n ≤ 2 * Y)
    set T := F.filter (fun n => n.Prime)
    set g : ℕ → ℝ := fun x => 1 / 4 * (((x / 2 : ℕ) : ℝ) ^ 2)⁻¹
    have h1 : ∑ x ∈ F, (if x.Prime ∧ P < x then 1 / (x : ℝ) ^ 2 else 0) ≤
        ∑ x ∈ F, (if x.Prime then g x else 0) := by
      apply sum_le_sum
      intro x hx
      simp only [F, mem_filter] at hx
      by_cases hp : x.Prime
      · rw [if_pos hp]
        split_ifs
        · have hk : 1 ≤ x / 2 := by omega
          have hk' : (1 : ℝ) ≤ ((x / 2 : ℕ) : ℝ) := by exact_mod_cast hk
          have h2k : 2 * ((x / 2 : ℕ) : ℝ) ≤ x := by
            have : 2 * (x / 2) ≤ x := Nat.mul_div_le x 2
            exact_mod_cast this
          simp only [g]
          rw [show 1 / 4 * (((x / 2 : ℕ) : ℝ) ^ 2)⁻¹ = 1 / (4 * ((x / 2 : ℕ) : ℝ) ^ 2) by
            field_simp]
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith
        · simp only [g]; positivity
      · simp [hp]
    have h1' : ∑ x ∈ F, (if x.Prime then g x else 0) = ∑ x ∈ T, g x := (sum_filter _ _).symm
    have hinj : Set.InjOn (fun n : ℕ => n / 2) T := by
      intro a ha b hb hab
      rw [Finset.mem_coe] at ha hb
      simp only [T, F, mem_filter] at ha hb
      have ha2 : a % 2 = 1 := Nat.odd_iff.1 (ha.2.odd_of_ne_two (by omega))
      have hb2 : b % 2 = 1 := Nat.odd_iff.1 (hb.2.odd_of_ne_two (by omega))
      simp only at hab
      omega
    set N := s.sup id + 1
    have h2 : ∑ x ∈ T, g x = 1 / 4 * ∑ k ∈ T.image (fun n : ℕ => (n / 2 : ℕ)), ((k : ℝ) ^ 2)⁻¹ := by
      rw [sum_image hinj, mul_sum]
    have h3 : ∑ k ∈ T.image (fun n : ℕ => (n / 2 : ℕ)), ((k : ℝ) ^ 2)⁻¹ ≤
        ∑ k ∈ Ioo (Y - 1) N, ((k : ℝ) ^ 2)⁻¹ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro k hk
        simp only [mem_image, T, F, mem_filter] at hk
        obtain ⟨x, ⟨⟨hxs, hx⟩, _⟩, rfl⟩ := hk
        have : x ≤ s.sup id := Finset.le_sup (f := id) hxs
        simp only [mem_Ioo, N]
        omega
      · intro _ _ _; positivity
    have h4 := sum_Ioo_inv_sq_le (α := ℝ) (Y - 1) N
    have hc : ((Y - 1 : ℕ) : ℝ) + 1 = Y := by
      rw [Nat.cast_sub hY]; push_cast; ring
    rw [hc] at h4
    have hYR : (0 : ℝ) < Y := by exact_mod_cast hY
    calc _ ≤ _ := h1
      _ = _ := h1'
      _ = _ := h2
      _ ≤ 1 / 4 * (2 / (Y : ℝ)) := by gcongr; exact h3.trans h4
      _ = 1 / (2 * Y) := by field_simp; ring

/-- `1/n^2 ≤ ⌈D/n^2⌉/D`. -/
theorem inv_sq_le_ceil (n D : ℕ) (hn : 0 < n) (hD : 0 < D) :
    1 / (n : ℝ) ^ 2 ≤ (((D + n ^ 2 - 1) / n ^ 2 : ℕ) : ℝ) / D := by
  have hm : 0 < n ^ 2 := by positivity
  have h1 := Nat.lt_div_mul_add (a := D + n ^ 2 - 1) hm
  have h2 : D ≤ (D + n ^ 2 - 1) / n ^ 2 * n ^ 2 := by
    generalize (D + n ^ 2 - 1) / n ^ 2 * n ^ 2 = t at h1; omega
  have h2' : (D : ℝ) ≤ (((D + n ^ 2 - 1) / n ^ 2 : ℕ) : ℝ) * (n : ℝ) ^ 2 := by exact_mod_cast h2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

set_option maxRecDepth 100000 in
theorem ceil_sum_157_1500 : ∑ n ∈ (Ioc 157 1500).filter (fun n => Nat.Coprime n 30030),
    (10 ^ 12 + n ^ 2 - 1) / n ^ 2 ≤ 1045307953 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- `σ_>(157) ≤ 1.712 · 10^{-3}` (rigorous, crude; the paper's sieve value is `1.0218 · 10^{-3}`). -/
theorem sigmaGt157 : sigmaGt 157 ≤ 1712 / 10 ^ 6 := by
  refine (sigmaGt_le 157 750 (by norm_num) (fun n => Nat.Coprime n 30030) ?_).trans ?_
  · intro p hp hP _
    show Nat.Coprime p 30030
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro h
    rw [show (30030 : ℕ) = 2 * 3 * 5 * 7 * 11 * 13 by norm_num] at h
    simp only [Nat.Prime.dvd_mul hp] at h
    rcases h with (((((h | h) | h) | h) | h) | h) <;> have := Nat.le_of_dvd (by norm_num) h <;> omega
  · have hs : ∑ p ∈ (Ioc 157 (2 * 750)).filter (fun n => Nat.Coprime n 30030), 1 / (p : ℝ) ^ 2 ≤
        (1045307953 : ℝ) / 10 ^ 12 := by
      calc _ ≤ ∑ p ∈ (Ioc 157 (2 * 750)).filter (fun n => Nat.Coprime n 30030),
            (((10 ^ 12 + p ^ 2 - 1) / p ^ 2 : ℕ) : ℝ) / (10 ^ 12 : ℕ) := by
            apply sum_le_sum; intro p hp
            simp only [mem_filter, mem_Ioc] at hp
            exact inv_sq_le_ceil p _ (by omega) (by norm_num)
        _ = ((∑ p ∈ (Ioc 157 1500).filter (fun n => Nat.Coprime n 30030),
            (10 ^ 12 + p ^ 2 - 1) / p ^ 2 : ℕ) : ℝ) / (10 ^ 12 : ℕ) := by
            rw [← sum_div]; push_cast; rfl
        _ ≤ (1045307953 : ℝ) / 10 ^ 12 := by
            have := ceil_sum_157_1500
            have h' : ((∑ p ∈ (Ioc 157 1500).filter (fun n => Nat.Coprime n 30030),
                (10 ^ 12 + p ^ 2 - 1) / p ^ 2 : ℕ) : ℝ) ≤ 1045307953 := by exact_mod_cast this
            push_cast at h' ⊢
            gcongr; norm_num
    norm_num at hs ⊢
    linarith

/-! ### The final inequality of `prop:e46-condition` for one level: `ℓ = 647`, `P = 157`

`lem:e46-margins` asserts `m'(ℓ, P) > 0` for some `P ≤ 157`, for each `40 ≤ ℓ ≤ 647`. Here the
check for `ℓ = 647`, `P = 157` (the prime the paper's program picks there) is done exactly, given
upper bounds for the admissible values `e_p(647)` (hypothesis `hep`; the table `epsTab647` is the
program's floating-point output, `scripts/E46/check.py --lemR` on the data `rig_norm`, `rig_hull`,
`rig_hull_b8_4096`, `rig_hull_b9_2048`, inflated by `1 + 10^{-7}` and rounded up to two significant
digits) and an upper bound for `σ_>(157)` (hypothesis `hτ`, discharged by `sigmaGt157` in
`margin647_of_eps`). `γ(647)` is exact (`choose647`, by
kernel evaluation of factorials) and `σ(157)` is computed exactly. -/


set_option maxRecDepth 100000 in
theorem choose647 : Nat.choose 647 324 = 18297518769543571977743166970047728315666303459697142177220643113933096738547530495200799955710534349602427607680177215014192856167015243064974959797398983839267910965766749398620771321961857500 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
  decide +kernel

set_option maxRecDepth 10000 in
theorem odd157 : oddPrimesLe 157 = {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157} := by
  decide

noncomputable def epsTab647 (p : ℕ) : ℝ := if p = 3 then 22 / 10 ^ 11 else if p = 5 then 62 / 10 ^ 11 else if p = 7 then 58 / 10 ^ 10 else if p = 11 then 21 / 10 ^ 14 else if p = 13 then 16 / 10 ^ 14 else if p = 17 then 66 / 10 ^ 14 else if p = 19 then 25 / 10 ^ 14 else if p = 23 then 23 / 10 ^ 12 else if p = 29 then 43 / 10 ^ 14 else if p = 31 then 25 / 10 ^ 10 else if p = 37 then 40 / 10 ^ 14 else if p = 41 then 40 / 10 ^ 14 else if p = 43 then 35 / 10 ^ 13 else if p = 47 then 67 / 10 ^ 14 else if p = 53 then 57 / 10 ^ 14 else if p = 59 then 52 / 10 ^ 14 else if p = 61 then 59 / 10 ^ 14 else if p = 67 then 59 / 10 ^ 14 else if p = 71 then 11 / 10 ^ 13 else if p = 73 then 15 / 10 ^ 12 else if p = 79 then 56 / 10 ^ 14 else if p = 83 then 52 / 10 ^ 14 else if p = 89 then 23 / 10 ^ 12 else if p = 97 then 57 / 10 ^ 14 else if p = 101 then 58 / 10 ^ 14 else if p = 103 then 54 / 10 ^ 14 else if p = 107 then 56 / 10 ^ 14 else if p = 109 then 76 / 10 ^ 14 else if p = 113 then 75 / 10 ^ 14 else if p = 127 then 22 / 10 ^ 10 else if p = 131 then 62 / 10 ^ 14 else if p = 137 then 63 / 10 ^ 14 else if p = 139 then 60 / 10 ^ 14 else if p = 149 then 58 / 10 ^ 14 else if p = 151 then 25 / 10 ^ 13 else if p = 157 then 59 / 10 ^ 14 else 0

theorem sum_epsTab647 : ∑ p ∈ oddPrimesLe 157, epsTab647 p ≤ 1143 / 10 ^ 11 := by
  rw [odd157]
  norm_num [epsTab647]

theorem sigmaLe157 : sigmaLe 157 ≤ 2012257 / 10 ^ 7 := by
  rw [sigmaLe, odd157]
  norm_num

set_option exponentiation.threshold 1000 in
set_option maxRecDepth 100000 in
/-- **`m'(647, 157) > 0`** given `e_p(647) ≤ epsTab647 p` for the odd primes `p ≤ 157` and
`σ_>(157) ≤ 1.712 · 10^{-3}`. This is the final inequality of `lem:e46-margins` at `ℓ = 647`;
the numerical inputs `e_p(647)` and the bound for `σ_>(157)` are hypotheses. -/
theorem margin647 (ep : ℕ → ℝ) (hep : ∀ p ∈ oddPrimesLe 157, ep p ≤ epsTab647 p)
    (hτ : sigmaGt 157 ≤ 1712 / 10 ^ 6) : 0 < mPrime 647 157 ep := by
  have hγ : gammaE 647 = (18297518769543571977743166970047728315666303459697142177220643113933096738547530495200799955710534349602427607680177215014192856167015243064974959797398983839267910965766749398620771321961857500 : ℝ) / 2 ^ 647 := by
    rw [gammaE, gammaNum, show (647 + 1) / 2 = 324 by norm_num, choose647]; norm_num
  have hσ := sigmaLe157
  have hS : ∑ p ∈ oddPrimesLe 157, ep p ≤ 1143 / 10 ^ 11 :=
    (sum_le_sum hep).trans sum_epsTab647
  have hsq : 8 / Real.sqrt (2 ^ 647) ≤ 8 / 2 ^ 323 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    rw [Real.le_sqrt (by positivity) (by positivity)]; norm_num
  have hA : (18297518769543571977743166970047728315666303459697142177220643113933096738547530495200799955710534349602427607680177215014192856167015243064974959797398983839267910965766749398620771321961857500 : ℝ) / 2 ^ 647 * (1 - 2 * (2012257 / 10 ^ 7)) ≤ gammaE 647 * (1 - 2 * sigmaLe 157) := by
    rw [hγ]; apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  unfold mPrime
  have h1 : (0 : ℝ) < (18297518769543571977743166970047728315666303459697142177220643113933096738547530495200799955710534349602427607680177215014192856167015243064974959797398983839267910965766749398620771321961857500 : ℝ) / 2 ^ 647 * (1 - 2 * (2012257 / 10 ^ 7)) / 8 - 5 / 4 * (1712 / 10 ^ 6) - 1143 / 10 ^ 11 - 8 / 2 ^ 323 := by norm_num
  have h2 : (0 : ℝ) < (18297518769543571977743166970047728315666303459697142177220643113933096738547530495200799955710534349602427607680177215014192856167015243064974959797398983839267910965766749398620771321961857500 : ℝ) / 2 ^ 647 * (1 - 2 * (2012257 / 10 ^ 7)) / 5 - 2 * (1712 / 10 ^ 6) - 1143 / 10 ^ 11 - 8 / 2 ^ 323 := by norm_num
  rcases min_cases (gammaE 647 * (1 - 2 * sigmaLe 157) / 8 - 5 / 4 * sigmaGt 157)
      (gammaE 647 * (1 - 2 * sigmaLe 157) / 5 - 2 * sigmaGt 157) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
    rw [hm] <;> linarith

set_option maxRecDepth 100000 in
/-- **`m'(647, 157) > 0`** given only `e_p(647) ≤ epsTab647 p` for the odd primes `p ≤ 157`
(the bound for `σ_>(157)` is proved, `sigmaGt157`). -/
theorem margin647_of_eps (ep : ℕ → ℝ) (hep : ∀ p ∈ oddPrimesLe 157, ep p ≤ epsTab647 p) :
    0 < mPrime 647 157 ep :=
  margin647 ep hep sigmaGt157

set_option exponentiation.threshold 1000 in
set_option maxRecDepth 100000 in
/-- Paper: D2 §4.1, prop:e46-condition at ℓ = 647, P = 157, with a uniform hypothesis e_p(647) ≤ 5·10⁻⁶ for every odd
prime p ≤ 157 (much weaker than the table `epsTab647`, and safe under the paper's written rounding budget). -/
theorem margin647_uniform (ep : ℕ → ℝ) (hep : ∀ p ∈ oddPrimesLe 157, ep p ≤ 5 / 10 ^ 6)
    (hτ : sigmaGt 157 ≤ 1712 / 10 ^ 6) : 0 < mPrime 647 157 ep := by
  have hγ : gammaE 647 = (18297518769543571977743166970047728315666303459697142177220643113933096738547530495200799955710534349602427607680177215014192856167015243064974959797398983839267910965766749398620771321961857500 : ℝ) / 2 ^ 647 := by
    rw [gammaE, gammaNum, show (647 + 1) / 2 = 324 by norm_num, choose647]; norm_num
  have hσ := sigmaLe157
  have hS : ∑ p ∈ oddPrimesLe 157, ep p ≤ 180 / 10 ^ 6 := by
    refine (sum_le_sum hep).trans ?_
    rw [sum_const, odd157]; norm_num
  have hsq : 8 / Real.sqrt (2 ^ 647) ≤ 8 / 2 ^ 323 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    rw [Real.le_sqrt (by positivity) (by positivity)]; norm_num
  have hA : (18297518769543571977743166970047728315666303459697142177220643113933096738547530495200799955710534349602427607680177215014192856167015243064974959797398983839267910965766749398620771321961857500 : ℝ) / 2 ^ 647 * (1 - 2 * (2012257 / 10 ^ 7)) ≤ gammaE 647 * (1 - 2 * sigmaLe 157) := by
    rw [hγ]; apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  unfold mPrime
  have h1 : (0 : ℝ) < (18297518769543571977743166970047728315666303459697142177220643113933096738547530495200799955710534349602427607680177215014192856167015243064974959797398983839267910965766749398620771321961857500 : ℝ) / 2 ^ 647 * (1 - 2 * (2012257 / 10 ^ 7)) / 8 - 5 / 4 * (1712 / 10 ^ 6) - 180 / 10 ^ 6 - 8 / 2 ^ 323 := by norm_num
  have h2 : (0 : ℝ) < (18297518769543571977743166970047728315666303459697142177220643113933096738547530495200799955710534349602427607680177215014192856167015243064974959797398983839267910965766749398620771321961857500 : ℝ) / 2 ^ 647 * (1 - 2 * (2012257 / 10 ^ 7)) / 5 - 2 * (1712 / 10 ^ 6) - 180 / 10 ^ 6 - 8 / 2 ^ 323 := by norm_num
  rcases min_cases (gammaE 647 * (1 - 2 * sigmaLe 157) / 8 - 5 / 4 * sigmaGt 157)
      (gammaE 647 * (1 - 2 * sigmaLe 157) / 5 - 2 * sigmaGt 157) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
    rw [hm] <;> linarith

#print axioms DigitSums.D2Explicit2.margin647_uniform

end D2Explicit2
end DigitSums
#print axioms DigitSums.D2Explicit2.e46_block_a
#print axioms DigitSums.D2Explicit2.e46_block_b
#print axioms DigitSums.D2Explicit2.cor_e46_classes
#print axioms DigitSums.D2Explicit2.pairAdmissible_of_G
#print axioms DigitSums.D2Explicit2.classAdmissible_of_G
#print axioms DigitSums.D2Explicit2.e42_orbit_b
#print axioms DigitSums.D2Explicit2.classAdmissible_DeltaQ
#print axioms DigitSums.D2Explicit2.margin647
#print axioms DigitSums.D2Explicit2.sigmaGt_le
#print axioms DigitSums.D2Explicit2.sigmaGt157
#print axioms DigitSums.D2Explicit2.margin647_of_eps
