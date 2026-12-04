import Mathlib
import DigitSums.D8RowResidual
import DigitSums.D8RowMidband2
import DigitSums.D8Analytic5

/-!
# D8 Section 6.4, Row 5 continued (work package D8-RES2): the second paragraph of the proof of
# Theorem `pvcc-thm:residual` (`PeelTransfer`)

Paper: `notes/round4-2026-11-25/papers-staging/D8-central-without-note/central_without_the_note.tex`
(md5 `9f926721…`), Theorem `pvcc-thm:residual` (line ~2274, second paragraph of its proof),
Proposition `pvcc-prop:hbot` (line ~2184), Lemma `pvcc-lem:double-collar` (line ~2133).

* Part 1. `TaylorSplit K A`: Step 1 of the proof of Theorem `thm:wgZ` at a general `A`
  (the mid-band writer's `D8RowMidband2.TaylorSplitStep1 K` is `TaylorSplit K 11`,
  `taylorSplitStep1_iff`; Theorem `pvcc-thm:residual` uses `A = 15`).
* Part 2. `sn_half_bound`: the deterministic core of the second paragraph. For `n` with the two
  runs of Lemma `pvcc-lem:double-collar` and any function `P` on `ℤ/2^L`,
  `|S_n(½+β)| ≤ L √(n Σ_{x<n}|e(βD(x)) - P(x)|²) + L‖P‖_A + 2L‖P‖_A |E|
  + ‖F_hi F_mid‖_A ‖P‖_A max_ϑ |Σ_{x odd} Λ(x) H_bot(x) e(ϑx)|`
  (Taylor tail by Cauchy–Schwarz; the powers of 2 removed; the identity of
  `pvcc-lem:double-collar` off `E`; the trivial bound on `E`; the Fourier inversion of
  `F_hi F_mid P` on `ℤ/2^L` and the bound per frequency).
* Part 3. `peelTransfer_of_taylor : TaylorSplit (5·10^5 + 1) 15 → PeelTransfer κ C₄`
  (`κ > 0`): the asymptotics `exp(C(ln L)^14 - ¼L^{κ/2}) ≤ L^{-2}`, `2^{-3ρ₂} ≪ L^{-4} ‖P‖_A^{-1}`.
* Part 4. `residual_of_vinogradov'`: Theorem `pvcc-thm:residual` in the form used by Theorem 6.31,
  from `VinogradovDavenport`, `TaylorSplit (5·10^5+1) 15` and Proposition `pvcc-prop:hbot` for
  `κ ∈ (0, 1/4]` (the range of the printed proposition), for every `κ > 0`
  (`residual_mono`: Row 5 at `κ` is contained in Row 5 at `min(κ, 1/4)`).
-/

set_option autoImplicit false

namespace DigitSums.D8RowResidual2

open Finset Real ArithmeticFunction DigitSums DigitSums.D8Coverage DigitSums.D8Interfaces
open DigitSums.D8RowResidual DigitSums.D8Analytic5 DigitSums.ClassicalIneq
open Filter Topology

/-! ## Part 1: the Taylor split (Step 1 of the proof of Theorem `thm:wgZ`) -/

/-- **Step 1 of the proof of Theorem `thm:wgZ`, at a general `A`** (named Prop; generalizes
`D8RowMidband2.TaylorSplitStep1`, which is the case `A = 11`). Paper, proof of Theorem
`pvcc-thm:residual`, second paragraph: "Taylor-expand `e(βD(x)) = P_{D₀}(βY(x)) + E_tail(x)`,
where `Y(u) := s(u) - s_L(n - u)` on `ℤ/2^Lℤ` …, `P_{D₀}(z) := Σ_{j ≤ D₀}(2πiz)^j/j!`,
`D₀ := ⌈C ln L⌉ - 1` and `C := max(16π²eK², 40/ln 2)`; this is Step 1 of the proof of Theorem
`thm:wgZ` with `A = 15`. … `Σ_{x<n}|E_tail(x)|² ≤ … ≤ 2nL^{-40}` … `‖P_{D₀}(βY)‖_{A(ℤ/2^Lℤ)} ≤
(D₀+1)(4πL²)^{D₀} ≤ exp(O((ln L)²))`." Here `C = max(16π²eK², (2A+10)/ln 2)`, the tail bound is
`2nL^{-(2A+10)}`, and `|β| < K√(ln L/L)`. -/
def TaylorSplit (K A : ℝ) : Prop :=
  ∃ C' : ℝ, ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, D8Coverage.InRange n L →
    ∀ β : ℝ, |β| < K * Real.sqrt (Real.log L / L) →
      let C := max (16 * Real.pi ^ 2 * Real.exp 1 * K ^ 2) ((2 * A + 10) / Real.log 2)
      let D₀ := ⌈C * Real.log L⌉₊ - 1
      let P : ℕ → ℂ := fun u => ∑ k ∈ range (D₀ + 1),
        (2 * Real.pi * Complex.I * (β * D8RowMidband2.Yfun n L u)) ^ k / (k.factorial : ℂ)
      D8Analytic5.W (2 ^ L) P ≤ Real.exp (C' * Real.log L ^ 2) ∧
      ∑ x ∈ range n, ‖Complex.exp (2 * Real.pi * Complex.I * (β * D8RowMidband2.Yfun n L x)) -
          P x‖ ^ 2 ≤ 2 * n * (L : ℝ) ^ (-(2 * A + 10))

/-- The mid-band writer's `TaylorSplitStep1 K` is `TaylorSplit K 11`. -/
theorem taylorSplitStep1_iff (K : ℝ) : D8RowMidband2.TaylorSplitStep1 K ↔ TaylorSplit K 11 := by
  unfold D8RowMidband2.TaylorSplitStep1 TaylorSplit
  norm_num

/-! ## Part 2: the deterministic core -/

/-- Pointwise bound by the Wiener norm: `|f(x)| ≤ ‖f‖_{A(ℤ/N)}` for `x < N`. -/
theorem norm_le_W (N : ℕ) (hN : 1 ≤ N) (f : ℕ → ℂ) (x : ℕ) (hx : x < N) : ‖f x‖ ≤ D8Analytic5.W N f := by
  rw [← inversion N hN f x hx]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  unfold D8Analytic5.W
  refine sum_congr rfl (fun k _ => ?_)
  rw [norm_mul]
  have : ‖eC ((k : ℝ) * x / N)‖ = 1 := by
    unfold eC
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (((k : ℝ) * x / N : ℝ) : ℂ) =
      (((2 * Real.pi * ((k : ℝ) * x / N)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [this, mul_one]

theorem norm_neg_one_pow_int (m : ℕ) : ‖(((-1 : ℤ) ^ m : ℤ) : ℂ)‖ = 1 := by
  push_cast; simp

/-- `e((½ + β)(a - b)) = (-1)^{a+b} e(β(a - b))`. -/
theorem exp_half_split (a b : ℕ) (β : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (((1 / 2 + β : ℝ) : ℂ) * (((a : ℝ) - b : ℝ) : ℂ))) =
      (((-1 : ℤ) ^ (a + b) : ℤ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((β : ℂ) * (((a : ℝ) - b : ℝ) : ℂ))) := by
  have e1 : 2 * Real.pi * Complex.I * (((1 / 2 + β : ℝ) : ℂ) * (((a : ℝ) - b : ℝ) : ℂ)) =
      ((a + b : ℕ) : ℂ) * (Real.pi * Complex.I) + (-((b : ℕ) : ℂ) * (2 * Real.pi * Complex.I)) +
        2 * Real.pi * Complex.I * ((β : ℂ) * (((a : ℝ) - b : ℝ) : ℂ)) := by
    push_cast; ring
  rw [e1, Complex.exp_add, Complex.exp_add, Complex.exp_natCast_mul, Complex.exp_pi_mul_I,
    neg_mul, Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I]
  push_cast; ring

/-- `Λ(x) ≤ L` for `x ≤ 2^L`. -/
theorem vonMangoldt_le_L {x L : ℕ} (hx : x ≤ 2 ^ L) : Λ x ≤ L := by
  refine vonMangoldt_le_log.trans ?_
  rcases Nat.eq_zero_or_pos x with h | h
  · subst h; simp
  have h1 : Real.log x ≤ Real.log ((2 : ℝ) ^ L) :=
    Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hx)
  rw [Real.log_pow] at h1
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have h3 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  nlinarith

/-- The even `x < n` with `Λ(x) ≠ 0` are powers of `2`: `Σ_{x<n even} Λ(x) ≤ L` for `n ≤ 2^L`. -/
theorem sum_even_vonMangoldt_le {n L : ℕ} (hn : n ≤ 2 ^ L) :
    ∑ x ∈ (Ico 1 n).filter (fun x => ¬ Odd x), Λ x ≤ L := by
  rw [← sum_filter_ne_zero]
  have hsub : ((Ico 1 n).filter (fun x => ¬ Odd x)).filter (fun x => Λ x ≠ 0) ⊆
      (range L).image (fun k => 2 ^ k) := by
    intro x hx
    simp only [mem_filter, mem_Ico] at hx
    obtain ⟨⟨⟨h1, h2⟩, hodd⟩, hΛ⟩ := hx
    rw [vonMangoldt_ne_zero_iff] at hΛ
    obtain ⟨p, k, hp, hk, rfl⟩ := hΛ
    have hp' : p.Prime := hp.nat_prime
    have h2d : 2 ∣ p ^ k := by
      rw [Nat.not_odd_iff_even] at hodd; exact even_iff_two_dvd.1 hodd
    have : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow h2d
    have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp').1 this).symm
    subst hp2
    simp only [mem_image, mem_range]
    refine ⟨k, ?_, rfl⟩
    by_contra hkL; push Not at hkL
    have : 2 ^ L ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hkL
    omega
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)).trans ?_
  refine (sum_image_le_of_nonneg (fun _ _ => vonMangoldt_nonneg)).trans ?_
  calc ∑ k ∈ range L, Λ (2 ^ k) ≤ ∑ _k ∈ range L, (1 : ℝ) := by
        refine sum_le_sum (fun k _ => ?_)
        rcases Nat.eq_zero_or_pos k with h | h
        · subst h; simp
        · rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime Nat.prime_two]
          have := Real.log_two_lt_d9; push_cast; linarith
    _ = L := by simp

/-! ### The exceptional set, `F_hi F_mid`, and the unimodular factors -/

/-- The exceptional set `E = E_{a₁'} ∪ E_t ⊂ [0, n)` of Lemma `pvcc-lem:double-collar`. -/
def Eset (n a₁ a₁' a₂ t d₁ d₂ : ℕ) : Finset ℕ :=
  (range n).filter (fun x : ℕ => (∀ i, a₁ ≤ i → i < a₁' → bit x i = d₁) ∨
    (∀ i, a₂ ≤ i → i < t → bit x i = d₂))

/-- `F_hi F_mid` as a function on `ℤ/2^L`. -/
noncomputable def FF (n L b₁ d₁ b₂ d₂ a₁' : ℕ) : ℕ → ℂ :=
  fun x => (Fhi n L b₁ d₁ x : ℂ) * (Fmid n b₂ d₂ a₁' x : ℂ)

/-- `D(x) = s(x) - s(n - x)`. -/
noncomputable def Dx (n x : ℕ) : ℝ := (s x : ℝ) - s (n - x)

theorem norm_Fhi (n L b d x : ℕ) : ‖(Fhi n L b d x : ℂ)‖ = 1 := by
  unfold Fhi; push_cast; simp

theorem norm_Fmid (n b d a x : ℕ) : ‖(Fmid n b d a x : ℂ)‖ = 1 := by
  unfold Fmid; push_cast; simp

theorem norm_Hbot (n t x : ℕ) : ‖(Hbot n t x : ℂ)‖ = 1 := by
  unfold Hbot; push_cast; simp

theorem norm_eps (n t d₁ d₂ a₁' b₁ b₂ : ℕ) : ‖(epsDC n t d₁ d₂ a₁' b₁ b₂ : ℂ)‖ = 1 := by
  unfold epsDC; push_cast; simp

theorem norm_FF (n L b₁ d₁ b₂ d₂ a₁' x : ℕ) : ‖FF n L b₁ d₁ b₂ d₂ a₁' x‖ = 1 := by
  unfold FF; rw [norm_mul, norm_Fhi, norm_Fmid, mul_one]

/-- The summand of `S_n(½ + β)`, split: `Λ(x) e((½+β)D(x)) = Λ(x) σ(x) e(βD(x))`. -/
theorem term_split (n x : ℕ) (β : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 + β : ℝ) * ((s x : ℝ) - s (n - x)))) =
      (((-1 : ℤ) ^ (s x + s (n - x)) : ℤ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (β * Dx n x)) := by
  have h := exp_half_split (s x) (s (n - x)) β
  unfold Dx
  push_cast at h ⊢
  exact h

/-- Fourier expansion of the twisted odd sum: `Σ_{x odd} Λ(x) G(x) H_bot(x) =
Σ_{k < 2^L} Ĝ(k) Σ_{x odd} Λ(x) H_bot(x) e(kx/2^L)`. -/
theorem odd_sum_expand {n L t : ℕ} (hn : n < 2 ^ L) (G : ℕ → ℂ) :
    ∑ x ∈ (Ico 1 n).filter Odd, (Λ x : ℂ) * G x * (Hbot n t x : ℂ) =
      ∑ k ∈ range (2 ^ L), coef (2 ^ L) G k * HbotSum n t ((k : ℝ) / 2 ^ L) := by
  have hN : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have h1 : ∀ x ∈ (Ico 1 n).filter Odd, (Λ x : ℂ) * G x * (Hbot n t x : ℂ) =
      ∑ k ∈ range (2 ^ L), coef (2 ^ L) G k *
        ((Λ x : ℂ) * (Hbot n t x : ℂ) * e (((k : ℝ) / 2 ^ L) * x)) := by
    intro x hx
    have hxN : x < 2 ^ L := by
      simp only [mem_filter, mem_Ico] at hx; omega
    rw [← inversion (2 ^ L) hN G x hxN, mul_sum, sum_mul]
    refine sum_congr rfl (fun k _ => ?_)
    have : eC ((k : ℝ) * x / ((2 ^ L : ℕ) : ℝ)) = e (((k : ℝ) / 2 ^ L) * x) := by
      unfold eC e; congr 1; push_cast; ring
    rw [this]; ring
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl (fun k _ => ?_)
  rw [← mul_sum]
  rfl

/-- **The deterministic core of the second paragraph of the proof of Theorem
`pvcc-thm:residual`.** Paper: D8 §6.4, proof of Theorem `pvcc-thm:residual`, second paragraph
("Taylor-expand … the tail contributes at most … we remove [the powers of 2] … The exceptional
set `E` … contribution … Outside `E`, expand `F_hi F_mid P_{D₀}` in additive characters
`e(kx/2^L)` on `ℤ/2^Lℤ` and apply Proposition `pvcc-prop:hbot` to each frequency").
For `n < 2^L` with constant runs `[a₂, b₂)`, `[a₁, b₁)` and `1 ≤ t ≤ b₂ < a₁' ≤ b₁ < L`, any
`P` on `ℤ/2^L` (the Taylor polynomial in the application), and any bound `B` for the twisted
odd prime sums `Σ_{x<n odd} Λ(x) H_bot(x mod 2^t) e(ϑx)`:
`|S_n(½+β)| ≤ L √(n Tl) + L ‖P‖_A + 2L ‖P‖_A |E| + ‖F_hi F_mid‖_A ‖P‖_A B`,
where `Tl ≥ Σ_{x<n} |e(βD(x)) - P(x)|²`. -/
theorem sn_half_bound {n L a₁ b₁ a₂ b₂ d₁ d₂ t a₁' : ℕ}
    (hn : n < 2 ^ L) (hd₁ : d₁ ≤ 1) (hd₂ : d₂ ≤ 1)
    (ht1 : 1 ≤ t) (htb₂ : t ≤ b₂) (hb₂a : b₂ < a₁') (ha₁b : a₁' ≤ b₁) (hb₁L : b₁ < L)
    (hrun₁ : ∀ i, a₁ ≤ i → i < b₁ → bit n i = d₁) (hrun₂ : ∀ i, a₂ ≤ i → i < b₂ → bit n i = d₂)
    (P : ℕ → ℂ) (β B Tl : ℝ)
    (hT : ∑ x ∈ range n, ‖Complex.exp (2 * Real.pi * Complex.I * (β * Dx n x)) - P x‖ ^ 2 ≤ Tl)
    (hB : ∀ ϑ : ℝ, ‖HbotSum n t ϑ‖ ≤ B) :
    ‖D8Coverage.Sn n (1 / 2 + β)‖ ≤ L * Real.sqrt (n * Tl) + L * D8Analytic5.W (2 ^ L) P +
      2 * L * D8Analytic5.W (2 ^ L) P * (Eset n a₁ a₁' a₂ t d₁ d₂).card +
      D8Analytic5.W (2 ^ L) (FF n L b₁ d₁ b₂ d₂ a₁') * D8Analytic5.W (2 ^ L) P * B := by
  have hN : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  set WP := D8Analytic5.W (2 ^ L) P with hWP
  have hWP0 : 0 ≤ WP := W_nonneg _ _
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set σ : ℕ → ℂ := fun x => (((-1 : ℤ) ^ (s x + s (n - x)) : ℤ) : ℂ) with hσ
  have hσn : ∀ x, ‖σ x‖ = 1 := fun x => norm_neg_one_pow_int _
  set ex : ℕ → ℂ := fun x => Complex.exp (2 * Real.pi * Complex.I * (β * Dx n x)) with hex
  have hPx : ∀ x, x < n → ‖P x‖ ≤ WP := fun x hx => norm_le_W _ hN P x (by omega)
  have hΛ : ∀ x, x < n → Λ x ≤ L := fun x hx => vonMangoldt_le_L (by omega)
  -- the split of `S_n(½+β)`
  have hsplit : D8Coverage.Sn n (1 / 2 + β) = (∑ x ∈ Ico 1 n, (Λ x : ℂ) * σ x * P x) +
      ∑ x ∈ Ico 1 n, (Λ x : ℂ) * σ x * (ex x - P x) := by
    unfold D8Coverage.Sn
    rw [← sum_add_distrib]
    refine sum_congr rfl (fun x _ => ?_)
    rw [term_split n x β]
    simp only [hσ, hex]; ring
  -- the tail
  have htail : ‖∑ x ∈ Ico 1 n, (Λ x : ℂ) * σ x * (ex x - P x)‖ ≤ L * Real.sqrt (n * Tl) := by
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ x ∈ Ico 1 n, ‖(Λ x : ℂ) * σ x * (ex x - P x)‖ ≤ L * ‖ex x - P x‖ := by
      intro x hx
      rw [norm_mul, norm_mul, hσn, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg vonMangoldt_nonneg]
      exact mul_le_mul_of_nonneg_right (hΛ x (mem_Ico.1 hx).2) (norm_nonneg _)
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg L)
    have hsub : ∑ x ∈ Ico 1 n, ‖ex x - P x‖ ≤ ∑ x ∈ range n, ‖ex x - P x‖ :=
      sum_le_sum_of_subset_of_nonneg (fun x hx => mem_range.2 (mem_Ico.1 hx).2)
        (fun _ _ _ => norm_nonneg _)
    refine hsub.trans ((le_abs_self _).trans (Real.abs_le_sqrt ?_))
    have hcs := sq_sum_le_card_mul_sum_sq (s := range n) (f := fun x => ‖ex x - P x‖)
    rw [card_range] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg n))
  -- odd and even parts
  set S := (Ico 1 n).filter Odd with hS
  have hoe : ∑ x ∈ Ico 1 n, (Λ x : ℂ) * σ x * P x =
      (∑ x ∈ S, (Λ x : ℂ) * σ x * P x) +
        ∑ x ∈ (Ico 1 n).filter (fun x => ¬ Odd x), (Λ x : ℂ) * σ x * P x :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have hterm : ∀ x, x < n → ‖(Λ x : ℂ) * σ x * P x‖ ≤ Λ x * WP := by
    intro x hx
    rw [norm_mul, norm_mul, hσn, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg vonMangoldt_nonneg]
    exact mul_le_mul_of_nonneg_left (hPx x hx) vonMangoldt_nonneg
  have heven : ‖∑ x ∈ (Ico 1 n).filter (fun x => ¬ Odd x), (Λ x : ℂ) * σ x * P x‖ ≤
      L * WP := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (fun x hx => hterm x
      (mem_Ico.1 (mem_filter.1 hx).1).2)).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_even_vonMangoldt_le hn.le) hWP0
  -- inside / outside `E`
  set inE : ℕ → Prop := fun x => (∀ i, a₁ ≤ i → i < a₁' → bit x i = d₁) ∨
    (∀ i, a₂ ≤ i → i < t → bit x i = d₂) with hinE
  have hSE : S.filter inE ⊆ Eset n a₁ a₁' a₂ t d₁ d₂ := by
    intro x hx
    simp only [hS, mem_filter, mem_Ico] at hx
    simp only [Eset, mem_filter, mem_range]
    exact ⟨hx.1.1.2, hx.2⟩
  have hcard : ((S.filter inE).card : ℝ) ≤ (Eset n a₁ a₁' a₂ t d₁ d₂).card := by
    exact_mod_cast card_le_card hSE
  have hSn : ∀ x ∈ S, x < n := fun x hx => (mem_Ico.1 (mem_filter.1 hx).1).2
  set G : ℕ → ℂ := fun x => FF n L b₁ d₁ b₂ d₂ a₁' x * P x with hG
  set ε : ℂ := (epsDC n t d₁ d₂ a₁' b₁ b₂ : ℂ) with hε
  have hout : ∀ x ∈ S.filter (fun x => ¬ inE x), (Λ x : ℂ) * σ x * P x =
      ε * ((Λ x : ℂ) * G x * (Hbot n t x : ℂ)) := by
    intro x hx
    simp only [mem_filter] at hx
    obtain ⟨hxS, hnE⟩ := hx
    simp only [hinE, not_or] at hnE
    push Not at hnE
    obtain ⟨⟨i₁, h1, h2, h3⟩, ⟨i₂, h4, h5, h6⟩⟩ := hnE
    have hid := double_collar_identity (x := x) (a₁ := a₁) (a₂ := a₂) hn (hSn x hxS).le hd₁ hd₂
      ht1 htb₂ hb₂a ha₁b hb₁L hrun₁ hrun₂ ⟨i₁, h1, h2, h3⟩ ⟨i₂, h4, h5, h6⟩
    have hc : σ x = ε * (Fhi n L b₁ d₁ x : ℂ) * (Fmid n b₂ d₂ a₁' x : ℂ) * (Hbot n t x : ℂ) := by
      simp only [hσ, hε]; rw [hid]; push_cast; ring
    rw [hc]; simp only [hG, FF]; ring
  have hodd : ∑ x ∈ S, (Λ x : ℂ) * σ x * P x =
      (∑ x ∈ S.filter inE, (Λ x : ℂ) * σ x * P x) +
        ε * ((∑ x ∈ S, (Λ x : ℂ) * G x * (Hbot n t x : ℂ)) -
          ∑ x ∈ S.filter inE, (Λ x : ℂ) * G x * (Hbot n t x : ℂ)) := by
    rw [← sum_filter_add_sum_filter_not S inE, sum_congr rfl hout, ← mul_sum,
      ← sum_filter_add_sum_filter_not S inE (fun x => (Λ x : ℂ) * G x * (Hbot n t x : ℂ))]
    ring
  -- the `E` terms
  have hE1 : ‖∑ x ∈ S.filter inE, (Λ x : ℂ) * σ x * P x‖ ≤
      L * WP * (Eset n a₁ a₁' a₂ t d₁ d₂).card := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ x ∈ S.filter inE, ‖(Λ x : ℂ) * σ x * P x‖ ≤ L * WP := by
      intro x hx
      have hxn := hSn x (mem_filter.1 hx).1
      exact (hterm x hxn).trans (mul_le_mul_of_nonneg_right (hΛ x hxn) hWP0)
    refine (sum_le_card_nsmul _ _ _ this).trans ?_
    rw [nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hcard (by positivity)
  have hE2 : ‖∑ x ∈ S.filter inE, (Λ x : ℂ) * G x * (Hbot n t x : ℂ)‖ ≤
      L * WP * (Eset n a₁ a₁' a₂ t d₁ d₂).card := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ x ∈ S.filter inE, ‖(Λ x : ℂ) * G x * (Hbot n t x : ℂ)‖ ≤ L * WP := by
      intro x hx
      have hxn := hSn x (mem_filter.1 hx).1
      simp only [hG]
      rw [norm_mul, norm_mul, norm_mul, norm_Hbot, norm_FF, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg vonMangoldt_nonneg, one_mul, mul_one]
      exact mul_le_mul (hΛ x hxn) (hPx x hxn) (norm_nonneg _) (Nat.cast_nonneg _)
    refine (sum_le_card_nsmul _ _ _ this).trans ?_
    rw [nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hcard (by positivity)
  -- the main term, frequency by frequency
  have hmain : ‖∑ x ∈ S, (Λ x : ℂ) * G x * (Hbot n t x : ℂ)‖ ≤
      D8Analytic5.W (2 ^ L) (FF n L b₁ d₁ b₂ d₂ a₁') * WP * B := by
    rw [hS, odd_sum_expand hn G]
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ k ∈ range (2 ^ L), ‖coef (2 ^ L) G k * HbotSum n t ((k : ℝ) / 2 ^ L)‖ ≤
        ‖coef (2 ^ L) G k‖ * B := by
      intro k _
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
    refine (sum_le_sum h1).trans ?_
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ hB0
    exact W_mul_le (2 ^ L) hN _ P
  -- assemble
  rw [hsplit, hoe, hodd]
  have hεn : ‖ε‖ = 1 := norm_eps _ _ _ _ _ _ _
  have n1 := norm_add_le ((∑ x ∈ S.filter inE, (Λ x : ℂ) * σ x * P x) +
        ε * ((∑ x ∈ S, (Λ x : ℂ) * G x * (Hbot n t x : ℂ)) -
          ∑ x ∈ S.filter inE, (Λ x : ℂ) * G x * (Hbot n t x : ℂ)) +
        ∑ x ∈ (Ico 1 n).filter (fun x => ¬ Odd x), (Λ x : ℂ) * σ x * P x)
      (∑ x ∈ Ico 1 n, (Λ x : ℂ) * σ x * (ex x - P x))
  have n2 := norm_add_le ((∑ x ∈ S.filter inE, (Λ x : ℂ) * σ x * P x) +
        ε * ((∑ x ∈ S, (Λ x : ℂ) * G x * (Hbot n t x : ℂ)) -
          ∑ x ∈ S.filter inE, (Λ x : ℂ) * G x * (Hbot n t x : ℂ)))
      (∑ x ∈ (Ico 1 n).filter (fun x => ¬ Odd x), (Λ x : ℂ) * σ x * P x)
  have n3 := norm_add_le (∑ x ∈ S.filter inE, (Λ x : ℂ) * σ x * P x)
      (ε * ((∑ x ∈ S, (Λ x : ℂ) * G x * (Hbot n t x : ℂ)) -
          ∑ x ∈ S.filter inE, (Λ x : ℂ) * G x * (Hbot n t x : ℂ)))
  have n4 : ‖ε * ((∑ x ∈ S, (Λ x : ℂ) * G x * (Hbot n t x : ℂ)) -
          ∑ x ∈ S.filter inE, (Λ x : ℂ) * G x * (Hbot n t x : ℂ))‖ ≤
      ‖∑ x ∈ S, (Λ x : ℂ) * G x * (Hbot n t x : ℂ)‖ +
        ‖∑ x ∈ S.filter inE, (Λ x : ℂ) * G x * (Hbot n t x : ℂ)‖ := by
    rw [norm_mul, hεn, one_mul]; exact norm_sub_le _ _
  linarith [htail, heven, hE1, hE2, hmain]

/-! ## Part 3: the asymptotics, and `PeelTransfer` from the Taylor split -/

theorem pow_eq_exp {x : ℝ} (hx : 0 < x) (k : ℕ) : x ^ k = Real.exp (k * Real.log x) := by
  rw [← Real.log_pow, Real.exp_log (pow_pos hx k)]

theorem ev_log_ge_one : ∀ᶠ L : ℕ in atTop, 1 ≤ Real.log L := eventually_log_ge 1

theorem ev_logpow_le_mul (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, Real.log L ^ k ≤ ε * L := by
  filter_upwards [eventually_logpow_le one_pos k hε] with L hL
  simpa using hL

/-- (E2) `L³ exp(C'(ln L)²) ≤ 2^{L-1}` for large `L`. -/
theorem ev_E2 (C' : ℝ) : ∀ᶠ L : ℕ in atTop,
    (L : ℝ) ^ 3 * Real.exp (C' * Real.log L ^ 2) ≤ 2 ^ (L - 1) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hQ : 0 < 3 + |C'| := by positivity
  filter_upwards [ev_log_ge_one, ev_logpow_le_mul 2 (ε := Real.log 2 / (2 * (3 + |C'|)))
    (by positivity), eventually_ge_atTop 2] with L h1 h2 h3
  have hL : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  set l := Real.log L
  rw [pow_eq_exp hL, pow_eq_exp (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, Real.exp_le_exp]
  have hc : C' * l ^ 2 ≤ |C'| * l ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hl : (3 : ℝ) * l ≤ 3 * l ^ 2 := by nlinarith
  have h2' : (3 + |C'|) * l ^ 2 ≤ Real.log 2 / 2 * L := by
    have := mul_le_mul_of_nonneg_left h2 hQ.le
    rw [← mul_assoc, mul_div_assoc', mul_comm (3 + |C'|) (Real.log 2), mul_div_mul_comm,
      div_self hQ.ne', mul_one] at this
    linarith
  have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hcast]
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast h3
  push_cast
  nlinarith

/-- `ρ₂ ≤ ρ₁` once `ln L ≥ 1`. -/
theorem rho2_le_rho1 {L : ℕ} (h : 1 ≤ Real.log L) : rho2 L ≤ rho1 L := by
  unfold rho1 rho2
  apply Nat.floor_le_floor
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have h5 : Real.log L ^ 5 ≤ Real.log L ^ 14 := pow_le_pow_right₀ h (by norm_num)
  exact div_le_div_of_nonneg_left hL (by positivity) h5

/-- (E3) `8 L³ exp(C'(ln L)²) ≤ 2^{3ρ₂}` for large `L`. -/
theorem ev_E3 (C' : ℝ) : ∀ᶠ L : ℕ in atTop,
    8 * (L : ℝ) ^ 3 * Real.exp (C' * Real.log L ^ 2) ≤ 2 ^ (3 * rho2 L) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Q := Real.log 8 + 3 + |C'| + 3 * Real.log 2 with hQdef
  have hQ : 0 < Q := by
    have : 0 < Real.log 8 := Real.log_pos (by norm_num)
    positivity
  filter_upwards [ev_log_ge_one, ev_logpow_le_mul 16 (ε := 3 * Real.log 2 / Q)
    (by positivity), eventually_ge_atTop 2] with L h1 h2 h3
  have hL : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  set l := Real.log L with hl
  have hl14 : 0 < l ^ 14 := by positivity
  -- `ρ₂ ≥ L/l^14 - 1`
  have hρ : (L : ℝ) / l ^ 14 - 1 ≤ rho2 L := by
    have := Nat.lt_floor_add_one ((L : ℝ) / l ^ 14)
    unfold rho2; linarith
  rw [show (8 : ℝ) = Real.exp (Real.log 8) from (Real.exp_log (by norm_num)).symm,
    pow_eq_exp hL, pow_eq_exp (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp]
  have hc : C' * l ^ 2 ≤ |C'| * l ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hl8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hsq : 1 ≤ l ^ 2 := by nlinarith
  have hlin : Real.log 8 + 3 * l + C' * l ^ 2 + 3 * Real.log 2 ≤ Q * l ^ 2 := by
    rw [hQdef]; nlinarith
  -- `Q l² ≤ 3 ln 2 · L / l^14`
  have hkey : Q * l ^ 2 ≤ 3 * Real.log 2 * ((L : ℝ) / l ^ 14) := by
    rw [mul_div_assoc', le_div_iff₀ hl14]
    have := mul_le_mul_of_nonneg_left h2 hQ.le
    rw [← mul_assoc, mul_div_assoc', mul_comm Q (3 * Real.log 2), mul_div_assoc,
      div_self hQ.ne', mul_one] at this
    calc Q * l ^ 2 * l ^ 14 = Q * l ^ 16 := by ring
      _ ≤ _ := this
  have : 3 * Real.log 2 * ((L : ℝ) / l ^ 14 - 1) ≤ 3 * (rho2 L : ℝ) * Real.log 2 := by
    nlinarith
  rw [← hl]; push_cast
  linarith

/-- (E4) `(L²)^m exp(C'(ln L)²) C_h exp(-¼L^{κ/2}) ≤ L^{-2}` for large `L`, uniformly in
`m ≤ 2(ln L)^6 + 2C₄(ln L)^13 + 2`. -/
theorem ev_E4 {κ : ℝ} (hκ : 0 < κ) (C₄ C' Ch : ℝ) (hC₄ : 0 < C₄) (hCh : 1 ≤ Ch) :
    ∀ᶠ L : ℕ in atTop, ∀ m : ℕ,
      (m : ℝ) ≤ 2 * Real.log L ^ 6 + 2 * C₄ * Real.log L ^ 13 + 2 →
      ((L : ℝ) ^ 2) ^ m * Real.exp (C' * Real.log L ^ 2) *
          (Ch * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2))) ≤ 1 / (L : ℝ) ^ 2 := by
  have hlc : 0 ≤ Real.log Ch := Real.log_nonneg hCh
  set Q := 4 + 4 * C₄ + 4 + |C'| + Real.log Ch + 2 with hQdef
  have hQ : 0 < Q := by positivity
  filter_upwards [ev_log_ge_one, eventually_logpow_le (half_pos hκ) 14
    (ε := 1 / (4 * Q)) (by positivity), eventually_ge_atTop 2] with L h1 h2 h3
  intro m hm
  have hL : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  set l := Real.log L with hl
  set R := (L : ℝ) ^ (κ / 2) with hR
  have hCh0 : 0 < Ch := by linarith
  have e1 : 1 / (L : ℝ) ^ 2 = Real.exp (-(2 * l)) := by
    rw [pow_eq_exp hL, Real.exp_neg, one_div, hl]; push_cast; ring_nf
  rw [e1, ← pow_mul, pow_eq_exp hL, show Ch = Real.exp (Real.log Ch) from (Real.exp_log hCh0).symm,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, ← hl]
  push_cast
  have hm' : (m : ℝ) * 2 * l ≤ 4 * l ^ 7 + 4 * C₄ * l ^ 14 + 4 * l := by
    have : (m : ℝ) * 2 * l ≤ (2 * l ^ 6 + 2 * C₄ * l ^ 13 + 2) * 2 * l := by
      have : (0 : ℝ) ≤ 2 * l := by linarith
      nlinarith
    nlinarith
  have hp : ∀ k : ℕ, k ≤ 14 → l ^ k ≤ l ^ 14 := fun k hk => pow_le_pow_right₀ h1 hk
  have h7 := hp 7 (by norm_num)
  have h21 := hp 2 (by norm_num)
  have h11 := hp 1 (by norm_num)
  have h01 : (1 : ℝ) ≤ l ^ 14 := one_le_pow₀ h1
  have hc : C' * l ^ 2 ≤ |C'| * l ^ 14 := by
    have : C' * l ^ 2 ≤ |C'| * l ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have : |C'| * l ^ 2 ≤ |C'| * l ^ 14 := mul_le_mul_of_nonneg_left h21 (abs_nonneg _)
    linarith
  have hsum : (m : ℝ) * 2 * l + C' * l ^ 2 + Real.log Ch + 2 * l ≤ Q * l ^ 14 := by
    rw [hQdef]
    have : Real.log Ch ≤ Real.log Ch * l ^ 14 := le_mul_of_one_le_right hlc h01
    simp only [pow_one] at h11
    nlinarith
  have hR' : Q * l ^ 14 ≤ R / 4 := by
    have := mul_le_mul_of_nonneg_left h2 hQ.le
    calc Q * l ^ 14 ≤ Q * (1 / (4 * Q) * R) := this
      _ = R / 4 := by field_simp
  nlinarith

/-- The Taylor split, with its polynomial packaged existentially. -/
theorem taylor_exists {K A : ℝ} (h : TaylorSplit K A) :
    ∃ C' : ℝ, ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, D8Coverage.InRange n L →
      ∀ β : ℝ, |β| < K * Real.sqrt (Real.log L / L) → ∃ P : ℕ → ℂ,
        D8Analytic5.W (2 ^ L) P ≤ Real.exp (C' * Real.log L ^ 2) ∧
        ∑ x ∈ range n, ‖Complex.exp (2 * Real.pi * Complex.I * (β * D8RowMidband2.Yfun n L x)) -
          P x‖ ^ 2 ≤ 2 * n * (L : ℝ) ^ (-(2 * A + 10)) := by
  obtain ⟨C', L₀, hL⟩ := h
  exact ⟨C', L₀, fun L hL' n hn β hβ => ⟨_, (hL L hL' n hn β hβ).1, (hL L hL' n hn β hβ).2⟩⟩

theorem Yfun_eq_Dx {n L x : ℕ} (hn : n < 2 ^ L) (hx : x < n) :
    D8RowMidband2.Yfun n L x = Dx n x := by
  unfold D8RowMidband2.Yfun Dx
  rw [show n + 2 ^ L - x = (n - x) + 2 ^ L by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

/-- **Paper: D8 §6.4, proof of Theorem `pvcc-thm:residual`, second paragraph**
(`D8RowResidual.PeelTransfer κ C₄`), from the Taylor split (Step 1 of the proof of Theorem
`thm:wgZ`, `TaylorSplit (5·10^5 + 1) 15`). For `κ > 0`, `C₄ > 0` and every constant `C_h` of
Proposition `pvcc-prop:hbot`: for large `L`, every `n` in the configuration of the first
paragraph (`Config`) for which the Proposition-hbot bound holds at `t = a₂ + 3ρ₂` has
`|S_n(½+β)| ≤ 4nL^{-2}` for `|β| ≤ 5·10^5 √(ln L/L)`. Lean-checked: the Taylor tail
(Cauchy–Schwarz, `Λ ≤ L`), the powers of 2, the identity of `pvcc-lem:double-collar` off `E`,
`|E| ≤ 4n2^{-3ρ₂}`, the Fourier expansion of `F_hi F_mid P` with
`‖F_hi F_mid‖_A ≤ (L²)^{T_top + T_mid + 2}`, and the asymptotics. The Taylor split is taken at
`K = 5·10^5 + 1` (strict inequality `|β| < K√(ln L/L)` in its statement, `|β| ≤ η` here). -/
theorem peelTransfer_of_taylor {κ C₄ : ℝ} (hκ : 0 < κ) (hC₄ : 0 < C₄)
    (hTay : TaylorSplit (5 * 10 ^ 5 + 1) 15) : PeelTransfer κ C₄ := by
  intro Ch
  obtain ⟨C', LT, hT⟩ := taylor_exists hTay
  refine ⟨4, by norm_num, ?_⟩
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 ((((ev_E2 C').and (ev_E3 C')).and
    (ev_E4 hκ C₄ C' (max Ch 1) hC₄ (le_max_right _ _))).and
    (ev_log_ge_one.and (eventually_ge_atTop (max LT 3))))
  refine ⟨L₀, fun L hL n hn a₁ b₁ a₂ b₂ d₁ d₂ hcfg hH β hβ => ?_⟩
  obtain ⟨⟨⟨hE2, hE3⟩, hE4⟩, hl1, hLb⟩ := hL₀ L hL
  have hLT : LT ≤ L := le_of_max_le_left hLb
  have hL3 : 3 ≤ L := le_of_max_le_right hLb
  obtain ⟨hd₁, hd₂, hrun₁, hrun₂, ha₁, hb₁, ha₂, hb₂, hρ₁, hρ₂, hlen₁, hlen₂, hTtop, hTmid, -⟩ :=
    hcfg
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hL3r : (3 : ℝ) ≤ L := by exact_mod_cast hL3
  set l := Real.log L with hl
  -- the Taylor polynomial
  have hsq : 0 < Real.sqrt (l / L) := Real.sqrt_pos.2 (div_pos (by linarith) hLpos)
  have hβ' : |β| < (5 * 10 ^ 5 + 1) * Real.sqrt (l / L) := by nlinarith
  obtain ⟨P, hWP, hTl⟩ := hT L hLT n hn β hβ'
  have hTl' : ∑ x ∈ range n, ‖Complex.exp (2 * Real.pi * Complex.I * (β * Dx n x)) - P x‖ ^ 2 ≤
      2 * n * ((L : ℝ) ^ 40)⁻¹ := by
    have e40 : (L : ℝ) ^ (-(2 * (15 : ℝ) + 10)) = ((L : ℝ) ^ 40)⁻¹ := by
      rw [show -(2 * (15 : ℝ) + 10) = -((40 : ℕ) : ℝ) by norm_num, Real.rpow_neg hLpos.le,
        Real.rpow_natCast]
    rw [← e40]
    refine le_of_eq_of_le (sum_congr rfl (fun x hx => ?_)) hTl
    rw [Yfun_eq_Dx hn.2 (mem_range.1 hx)]
  -- nat facts
  set ρ₁ := rho1 L with hρ₁def
  set ρ₂ := rho2 L with hρ₂def
  have hcl : 1 ≤ cLog6 L := Nat.ceil_pos.2 (by positivity)
  have hb₁L : b₁ < L := by omega
  have hb₂a₁ : b₂ < a₁ := by
    have : (b₂ : ℝ) < a₁ := by linarith
    exact_mod_cast this
  have hWP0 : 0 ≤ D8Analytic5.W (2 ^ L) P := W_nonneg _ _
  have hB0 : 0 ≤ Ch * n * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2)) := (norm_nonneg _).trans (hH 0)
  have key := sn_half_bound (a₁ := a₁) (a₂ := a₂) (t := a₂ + 3 * ρ₂) (a₁' := a₁ + 3 * ρ₁)
    hn.2 hd₁ hd₂ (by omega) (by omega) (by omega) (by omega) hb₁L hrun₁ hrun₂ P β _ _ hTl' hH
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnlow : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast hn.1
  have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  -- (1) the tail
  have b1 : (L : ℝ) * Real.sqrt (n * (2 * n * ((L : ℝ) ^ 40)⁻¹)) ≤ n / (L : ℝ) ^ 2 := by
    have h34 : (2 : ℝ) * (L : ℝ) ^ 6 ≤ (L : ℝ) ^ 40 := by
      have : (2 : ℝ) ≤ (L : ℝ) ^ 34 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL3r 34)
      calc (2 : ℝ) * (L : ℝ) ^ 6 ≤ (L : ℝ) ^ 34 * (L : ℝ) ^ 6 :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = (L : ℝ) ^ 40 := by ring
    have hsq1 : (n : ℝ) * (2 * n * ((L : ℝ) ^ 40)⁻¹) ≤ (n / (L : ℝ) ^ 3) ^ 2 := by
      rw [div_pow, ← pow_mul]
      rw [show (n : ℝ) * (2 * n * ((L : ℝ) ^ 40)⁻¹) = (n : ℝ) ^ 2 * (2 / (L : ℝ) ^ 40) by
        field_simp]
      rw [div_eq_mul_inv ((n : ℝ) ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_iff₀ (by positivity)]
      calc (2 : ℝ) = 2 * (L : ℝ) ^ 6 * ((L : ℝ) ^ (3 * 2))⁻¹ := by field_simp
        _ ≤ (L : ℝ) ^ 40 * ((L : ℝ) ^ (3 * 2))⁻¹ :=
            mul_le_mul_of_nonneg_right h34 (by positivity)
        _ = ((L : ℝ) ^ (3 * 2))⁻¹ * (L : ℝ) ^ 40 := by ring
    have := (Real.sqrt_le_sqrt hsq1).trans (Real.sqrt_sq (by positivity)).le
    calc (L : ℝ) * Real.sqrt (n * (2 * n * ((L : ℝ) ^ 40)⁻¹)) ≤ (L : ℝ) * (n / (L : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left this hLpos.le
      _ = n / (L : ℝ) ^ 2 := by field_simp
  -- (2) the powers of 2
  have b2 : (L : ℝ) * D8Analytic5.W (2 ^ L) P ≤ n / (L : ℝ) ^ 2 := by
    rw [le_div_iff₀ hL2]
    have : (L : ℝ) ^ 3 * D8Analytic5.W (2 ^ L) P ≤ (L : ℝ) ^ 3 * Real.exp (C' * l ^ 2) :=
      mul_le_mul_of_nonneg_left hWP (by positivity)
    nlinarith
  -- (3) the exceptional set
  have hE : ((Eset n a₁ (a₁ + 3 * ρ₁) a₂ (a₂ + 3 * ρ₂) d₁ d₂).card : ℝ) ≤
      4 * n * ((2 : ℝ) ^ (3 * ρ₂))⁻¹ := by
    have h := card_E_le_real (d₁ := d₁) (d₂ := d₂) (ρ₁ := ρ₁) (ρ₂ := ρ₂) (a₁ := a₁) (a₂ := a₂)
      hn (by omega) (by omega) (by omega)
    have hρ : ((2 : ℝ) ^ (3 * ρ₁))⁻¹ ≤ ((2 : ℝ) ^ (3 * ρ₂))⁻¹ := by
      have := rho2_le_rho1 hl1
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    unfold Eset; nlinarith
  have b3 : 2 * (L : ℝ) * D8Analytic5.W (2 ^ L) P *
      ((Eset n a₁ (a₁ + 3 * ρ₁) a₂ (a₂ + 3 * ρ₂) d₁ d₂).card : ℝ) ≤ n / (L : ℝ) ^ 2 := by
    have h2pos : (0 : ℝ) < 2 ^ (3 * ρ₂) := by positivity
    calc 2 * (L : ℝ) * D8Analytic5.W (2 ^ L) P *
          ((Eset n a₁ (a₁ + 3 * ρ₁) a₂ (a₂ + 3 * ρ₂) d₁ d₂).card : ℝ)
        ≤ 2 * (L : ℝ) * D8Analytic5.W (2 ^ L) P * (4 * n * ((2 : ℝ) ^ (3 * ρ₂))⁻¹) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ = n * (8 * (L : ℝ) ^ 3 * D8Analytic5.W (2 ^ L) P) / ((L : ℝ) ^ 2 * 2 ^ (3 * ρ₂)) := by
          field_simp; ring
      _ ≤ n * (2 ^ (3 * ρ₂)) / ((L : ℝ) ^ 2 * 2 ^ (3 * ρ₂)) := by
          gcongr
          exact (mul_le_mul_of_nonneg_left hWP (by positivity)).trans hE3
      _ = n / (L : ℝ) ^ 2 := by field_simp
  -- (4) the main term
  have hWFF : D8Analytic5.W (2 ^ L) (FF n L b₁ d₁ b₂ d₂ (a₁ + 3 * ρ₁)) ≤
      ((L : ℝ) ^ 2) ^ (Tj n L b₁ L + Tj n L b₂ ((a₁ + 3 * ρ₁ : ℕ) : ℝ) + 2) := by
    have h := double_collar_wiener n L b₁ d₁ b₂ d₂ (a₁ + 3 * ρ₁) (by omega) (by omega) hb₁L
    rw [wiener_eq] at h
    exact h
  set m := Tj n L b₁ L + Tj n L b₂ ((a₁ + 3 * ρ₁ : ℕ) : ℝ) + 2 with hm
  have hm' : (m : ℝ) ≤ 2 * l ^ 6 + 2 * C₄ * l ^ 13 + 2 := by
    rw [hm]; push_cast; linarith
  have b4 : D8Analytic5.W (2 ^ L) (FF n L b₁ d₁ b₂ d₂ (a₁ + 3 * ρ₁)) * D8Analytic5.W (2 ^ L) P *
      (Ch * n * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2))) ≤ n / (L : ℝ) ^ 2 := by
    have hE4' := hE4 m hm'
    have hW0 := W_nonneg (2 ^ L) (FF n L b₁ d₁ b₂ d₂ (a₁ + 3 * ρ₁))
    have hx0 : 0 ≤ Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2)) := (Real.exp_pos _).le
    have hCh : Ch * n * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2)) ≤
        n * (max Ch 1 * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2))) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left Ch 1) hn0) hx0
      linarith
    calc D8Analytic5.W (2 ^ L) (FF n L b₁ d₁ b₂ d₂ (a₁ + 3 * ρ₁)) * D8Analytic5.W (2 ^ L) P *
          (Ch * n * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2)))
        ≤ ((L : ℝ) ^ 2) ^ m * Real.exp (C' * l ^ 2) *
          (n * (max Ch 1 * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2)))) := by
          gcongr
      _ = n * (((L : ℝ) ^ 2) ^ m * Real.exp (C' * l ^ 2) *
          (max Ch 1 * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2)))) := by ring
      _ ≤ n * (1 / (L : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hE4' hn0
      _ = n / (L : ℝ) ^ 2 := by ring
  calc ‖D8Coverage.Sn n (1 / 2 + β)‖ ≤ _ := key
    _ ≤ n / (L : ℝ) ^ 2 + n / (L : ℝ) ^ 2 + n / (L : ℝ) ^ 2 + n / (L : ℝ) ^ 2 := by
        gcongr
    _ = 4 * n / (L : ℝ) ^ 2 := by ring

/-! ## Part 4: Theorem `pvcc-thm:residual` -/

/-- Row 5 at `κ` is contained in Row 5 at any `κ' ≤ κ`, so `Residual κ'` gives `Residual κ`. -/
theorem residual_mono {κ' κ C₀ C₄ : ℝ} (hle : κ' ≤ κ) (h : Residual κ' C₀ C₄) :
    Residual κ C₀ C₄ := by
  obtain ⟨L₀, hL₀⟩ := h
  refine ⟨max L₀ 1, fun L hL n hn hr => hL₀ L (le_of_max_le_left hL) n hn ?_⟩
  obtain ⟨h1, h2, h3⟩ := hr
  refine ⟨lt_of_le_of_lt ?_ h1, h2, h3⟩
  have : (1 : ℝ) ≤ L := by exact_mod_cast le_of_max_le_right hL
  exact Real.rpow_le_rpow_of_exponent_le this hle

/-- `PeelTransfer κ C₄` for every `κ > 0`, `C₄ > 0`, from the Taylor split. -/
theorem peelTransfer_all (hTay : TaylorSplit (5 * 10 ^ 5 + 1) 15) :
    ∀ κ : ℝ, 0 < κ → ∀ C₄ : ℝ, 0 < C₄ → PeelTransfer κ C₄ :=
  fun _ hκ _ hC₄ => peelTransfer_of_taylor hκ hC₄ hTay

/-- **Paper: D8 Section 6.4, Theorem `pvcc-thm:residual`** (label `pvcc-thm:residual`), in the
form `Residual κ (C_IV + 1) C₄` used by `D8Assembly.conjC_every_large_n'` and Theorem 6.31.
Hypotheses: the published input `VinogradovDavenport` (for Corollary Z,
`D8CorZ.corZ_of_Vinogradov`), Step 1 of the proof of Theorem `thm:wgZ` (`TaylorSplit
(5·10^5+1) 15`, the Taylor split with `A = 15`), and Proposition `pvcc-prop:hbot` in its printed
range `κ ∈ (0, 1/4]` (`PropHbot κ`). The second paragraph of the proof (`PeelTransfer`) is
Lean-checked here (`peelTransfer_of_taylor`); the first paragraph and the final step through
Theorem N and Corollary Z are Lean-checked in `D8RowResidual` (`residual_CIV`). For `κ > 1/4`
the proof is run at `min(κ, 1/4)` (`residual_mono`), as the paper's `κ = min(c₂/20, 1/4)`. -/
theorem residual_of_vinogradov' (hV : PublishedInputs.VinogradovDavenport)
    (hTay : TaylorSplit (5 * 10 ^ 5 + 1) 15)
    (hH : ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 4 → PropHbot κ) :
    ∀ κ : ℝ, 0 < κ → ∀ C₄ : ℝ, 0 < C₄ → ∀ C_IV : ℝ, 0 ≤ C_IV → Residual κ (C_IV + 1) C₄ := by
  intro κ hκ C₄ hC₄ C_IV hCIV
  have hκ' : 0 < min κ (1 / 4) := lt_min hκ (by norm_num)
  exact residual_mono (min_le_left _ _)
    (residual_CIV hκ' hCIV hC₄ hV (hH _ hκ' (min_le_right _ _))
      (peelTransfer_of_taylor hκ' hC₄ hTay))

end DigitSums.D8RowResidual2

#print axioms DigitSums.D8RowResidual2.taylorSplitStep1_iff
#print axioms DigitSums.D8RowResidual2.norm_le_W
#print axioms DigitSums.D8RowResidual2.sum_even_vonMangoldt_le
#print axioms DigitSums.D8RowResidual2.odd_sum_expand
#print axioms DigitSums.D8RowResidual2.sn_half_bound
#print axioms DigitSums.D8RowResidual2.ev_E2
#print axioms DigitSums.D8RowResidual2.ev_E3
#print axioms DigitSums.D8RowResidual2.ev_E4
#print axioms DigitSums.D8RowResidual2.peelTransfer_of_taylor
#print axioms DigitSums.D8RowResidual2.peelTransfer_all
#print axioms DigitSums.D8RowResidual2.residual_mono
#print axioms DigitSums.D8RowResidual2.residual_of_vinogradov'
