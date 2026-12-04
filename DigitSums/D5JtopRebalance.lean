import DigitSums.UstarFinal

/-!
# D5, Proposition `prop:jtop-rebalance` (rebalanced parameters of Theorem U*), parts (a)–(c)

Paper: `papers/D5-prime-plus-integer/prime_plus_integer_every_n.tex`, Proposition
`prop:jtop-rebalance` (Section `sec:top`, "The highest 43 percent of the digits").
Work package B13; plan in `notes/round4-2026-11-25/lean-ledger/reports/B8.md` §3.

The proposition re-runs Part P5 of the proof of Theorem U* (MU26), which is fully formalized in
`UstarBlock` / `UstarPrimes`, with `(β₁, δ̃, β₂) = (0.265, 0.01, 0.735)` in place of
`(0.30, 0.04, 0.70)`. The lemmas there are hard-coded to the old parameters, so the ones that
change are copied here with the new numbers (suffix `_r`, "rebalanced"); everything that is
generic (Vaughan's identity, Lemma 2, the exchange identity, the type I interface `(H_I)`, the
type II interface `(H_II)`) is reused.

* `HypT1r`, `HypT2r`, `lemma1_r`, `lemma1_const_r`: Lemma 6.1′ (u = x^{0.265}, I′ = Mexp(x^{0.03}),
  I₃ = Mexp(x^{0.235})), factor `(1.29 log₂x + 5.8) log x ≤ 1.889 (log x)²` for `x ≥ 2^{300}`.
* `PairOKr`, `HypL3r`, `lemma3_r`, `HypT2r_of_L3r`: Lemma 6.4′ (pairs `0.255 ≤ μ/(μ+ν) ≤ 0.745`,
  threshold `2^{300}`).
* `cor65_r`, `typeII_L3r` (part (a)): Corollary 6.5 of MU26 for the new pairs with the same `K_II`.
* `Kblk_r`, `HypBlock_r`, `blockFromInterfaces_r`, `propBlock_r` (part (b)): Proposition 6.7 for
  `x ≥ 2^{300}` with `K' = 1.889 max(6.33, 8.44 K_I, 43.25 K_II)`, and `K' < 1221` (`Kr_lt`).
* `ThmUstarK_of_block_r`, `thmUstar_r` (part (c)): the summation of MU26 §6.8 from `2^{400}`
  (trivial range `2 ≤ x < 2^{400}`), giving Theorem U* with `K* = 2K' + 1 < 2442`.

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

namespace DigitSums.D5JtopRebalance

open Finset Real DigitSums DigitSums.UstarDefs DigitSums.UstarTools DigitSums.UstarPrimes
open DigitSums.UstarBlock
open ArithmeticFunction ComplexConjugate

/-! ## Lemma 6.1′ ([MR10, Lemme 1] with `β₁ = 0.265`, `β₂ = 0.735`) -/

section Lemma1r

open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius


/-- Hypothesis `(I_x)` of Lemma `P5:L1`: for every real `1 ≤ M ≤ x^{0.265}` and every choice
`t_m ∈ [x/(2m), x/m]` (`M/2 < m ≤ M`), `Σ_{M/2<m≤M} |Σ_{t_m<n≤x/m} g(mn)| ≤ U`. (The note's
`max_t` is the supremum over the choices; the inner sum depends only on `⌊t_m⌋`.) -/
def HypT1r (g : ℕ → ℂ) (x U : ℝ) : Prop :=
  ∀ M : ℝ, 1 ≤ M → M ≤ x ^ (0.265 : ℝ) → ∀ t : ℕ → ℝ,
    (∀ m ∈ dyad M, x / (2 * m) ≤ t m ∧ t m ≤ x / m) →
    ∑ m ∈ dyad M, ‖∑ n ∈ Ioc ⌊t m⌋₊ ⌊x / m⌋₊, g (m * n)‖ ≤ U

/-- Hypothesis `(II_x)` of Lemma `P5:L1`: for every real `x^{0.265} ≤ M ≤ x^{0.735}` and all complex
`|a_m|, |b_n| ≤ 1`, `|Σ_{M/2<m≤M} Σ_{x/(2m)<n≤x/m} a_m b_n g(mn)| ≤ U`. -/
def HypT2r (g : ℕ → ℂ) (x U : ℝ) : Prop :=
  ∀ M : ℝ, x ^ (0.265 : ℝ) ≤ M → M ≤ x ^ (0.735 : ℝ) → ∀ a b : ℕ → ℂ, (∀ m, ‖a m‖ ≤ 1) →
    (∀ n, ‖b n‖ ≤ 1) → ‖∑ m ∈ dyad M, ∑ n ∈ dyad (x / m), a m * b n * g (m * n)‖ ≤ U

/-- `(I_x)` summed over the `Mexp B` blocks covering `[1, B]`, `B ≤ x^{0.265}`. -/
theorem T1_blocks_r {g : ℕ → ℂ} {x U : ℝ} (hx : 0 ≤ x) (hU : 0 ≤ U) (hT1 : HypT1r g x U) {B : ℝ}
    (hB1 : 1 ≤ B) (hBx : B ≤ x ^ (0.265 : ℝ)) (t : ℕ → ℝ)
    (ht : ∀ m, 1 ≤ m → x / (2 * m) ≤ t m ∧ t m ≤ x / m) :
    ∑ m ∈ Ioc 0 ⌊B⌋₊, ‖∑ n ∈ Ioc ⌊t m⌋₊ ⌊x / m⌋₊, g (m * n)‖ ≤ Mexp B * U := by
  have h0 : ⌊B / 2 ^ Mexp B⌋₊ = 0 := Nat.floor_eq_zero.2 (lt_two_pow_Mexp hB1)
  rw [← h0, sum_blocks]
  calc _ ≤ ∑ i ∈ range (Mexp B), U := sum_le_sum (fun i _ => by
          rcases lt_or_ge (B / 2 ^ i) 1 with hlt | hge
          · rw [dyad_eq_empty hlt, sum_empty]; exact hU
          · refine hT1 _ hge ((div_le_self (by linarith) (one_le_pow₀ (by norm_num))).trans hBx)
              t (fun m hm => ht m (UstarTypeI.one_le_of_mem_dyad (by positivity) hm)))
    _ = Mexp B * U := by rw [sum_const, card_range, nsmul_eq_mul]

/-- **Bound for `S₁`** (W0c Step 4): `|S₁| ≤ log x · J · U` with `J = Mexp(x^{0.265})`
(`2^{J-1} ≤ x^{0.265} < 2^J`). -/
theorem S1_bound_r (g : ℕ → ℂ) {x U : ℝ} (hx : 1 ≤ x) (hU : 0 ≤ U) (hT1 : HypT1r g x U) :
    ‖∑ p ∈ pairs x, ((Gcut (x ^ (0.265 : ℝ)) p.1 * Real.log p.2 : ℝ) : ℂ) * g (p.1 * p.2)‖ ≤
      Real.log x * Mexp (x ^ (0.265 : ℝ)) * U := by
  set u := x ^ (0.265 : ℝ) with hu
  have hx0 : 0 < x := by linarith
  have hu1 : 1 ≤ u := Real.one_le_rpow hx (by norm_num)
  have hux : u ≤ x := by
    calc u ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ = x := Real.rpow_one x
  set w : ℕ → ℝ := fun j => Real.log ((j : ℝ) + 1) - Real.log j with hw
  have hw0 : ∀ j ∈ Ico 1 ⌊x⌋₊, 0 ≤ w j := by
    intro j hj
    have : (1 : ℝ) ≤ j := by exact_mod_cast (mem_Ico.1 hj).1
    simp only [hw, sub_nonneg]
    exact Real.log_le_log (by linarith) (by linarith)
  have hwsum : ∑ j ∈ Ico 1 ⌊x⌋₊, w j = Real.log ⌊x⌋₊ := (log_tele _).symm
  set Bj : ℕ → ℕ → ℂ := fun j m => ∑ n ∈ Ioc ⌊tj x j m⌋₊ ⌊x / m⌋₊, g (m * n) with hBj
  -- the inner sum
  have hA : ∀ m, 1 ≤ m → m ≤ ⌊x⌋₊ → ∑ n ∈ dyad (x / m), (Real.log n : ℂ) * g (m * n) =
      ∑ j ∈ Ico 1 ⌊x⌋₊, (w j : ℂ) * Bj j m := by
    intro m hm hmx
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hN : ⌊x / m⌋₊ ≤ ⌊x⌋₊ := Nat.floor_le_floor (div_le_self hx0.le (by exact_mod_cast hm))
    unfold dyad
    rw [log_exch (fun n => g (m * n)) _ _ _ hN]
    refine sum_congr rfl (fun j _ => ?_)
    rw [Ioc_tj hx0.le j hm]
  rw [sum_pairs_eq hx0]
  have step1 : ∀ m ∈ Icc 1 ⌊x⌋₊,
      ‖∑ n ∈ dyad (x / m), (((Gcut u m * Real.log n : ℝ) : ℂ) * g (m * n))‖ ≤
        if (m : ℝ) ≤ u then ∑ j ∈ Ico 1 ⌊x⌋₊, w j * ‖Bj j m‖ else 0 := by
    intro m hm
    obtain ⟨hm1, hmx⟩ := mem_Icc.1 hm
    have e : ∑ n ∈ dyad (x / m), (((Gcut u m * Real.log n : ℝ) : ℂ) * g (m * n)) =
        (Gcut u m : ℂ) * ∑ n ∈ dyad (x / m), (Real.log n : ℂ) * g (m * n) := by
      rw [mul_sum]; refine sum_congr rfl (fun n _ => ?_); push_cast; ring
    rw [e, hA m hm1 hmx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hG := abs_Gcut_le u m
    have hS : ‖∑ j ∈ Ico 1 ⌊x⌋₊, (w j : ℂ) * Bj j m‖ ≤ ∑ j ∈ Ico 1 ⌊x⌋₊, w j * ‖Bj j m‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl (fun j hj => ?_)))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 j hj)]
    have hS0 : 0 ≤ ∑ j ∈ Ico 1 ⌊x⌋₊, w j * ‖Bj j m‖ :=
      sum_nonneg (fun j hj => mul_nonneg (hw0 j hj) (norm_nonneg _))
    split_ifs at hG ⊢ with h
    · calc _ ≤ 1 * ‖∑ j ∈ Ico 1 ⌊x⌋₊, (w j : ℂ) * Bj j m‖ := by gcongr
        _ ≤ _ := by rw [one_mul]; exact hS
    · have : |Gcut u m| = 0 := le_antisymm hG (abs_nonneg _)
      rw [this, zero_mul]
  refine (norm_sum_le _ _).trans ((sum_le_sum step1).trans ?_)
  have hsupp : ∑ m ∈ Icc 1 ⌊x⌋₊, (if (m : ℝ) ≤ u then ∑ j ∈ Ico 1 ⌊x⌋₊, w j * ‖Bj j m‖ else 0) =
      ∑ m ∈ Ioc 0 ⌊u⌋₊, ∑ j ∈ Ico 1 ⌊x⌋₊, w j * ‖Bj j m‖ := by
    rw [← sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext m
    simp only [mem_filter, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, Nat.le_floor h2⟩
    · rintro ⟨h1, h2⟩
      have h3 : (m : ℝ) ≤ u := (Nat.le_floor_iff (by linarith)).1 h2
      exact ⟨⟨h1, Nat.le_floor (h3.trans hux)⟩, h3⟩
  rw [hsupp, sum_comm]
  have hinner : ∀ j ∈ Ico 1 ⌊x⌋₊, ∑ m ∈ Ioc 0 ⌊u⌋₊, w j * ‖Bj j m‖ ≤ w j * (Mexp u * U) := by
    intro j hj
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (T1_blocks_r hx0.le hU hT1 hu1 le_rfl (fun m => tj x j m)
      (fun m hm => tj_mem hx0.le j hm)) (hw0 j hj)
  refine (sum_le_sum hinner).trans ?_
  rw [← sum_mul, hwsum]
  have hl : Real.log ⌊x⌋₊ ≤ Real.log x :=
    Real.log_le_log (by exact_mod_cast Nat.floor_pos.2 hx) (Nat.floor_le hx0.le)
  have : 0 ≤ (Mexp u : ℝ) * U := by positivity
  nlinarith

/-- One half of the exchange identity is a sum of the form `(II_x)` with the variables exchanged. -/
theorem exch_piece_r {g : ℕ → ℂ} {x U : ℝ} (hT2 : HypT2r g x U) {N0 : ℝ}
    (h1 : x ^ (0.265 : ℝ) ≤ N0) (h2 : N0 ≤ x ^ (0.735 : ℝ)) (α β : ℕ → ℂ)
    (hα : ∀ m, ‖α m‖ ≤ 1) (hβ : ∀ n, ‖β n‖ ≤ 1) :
    ‖∑ n ∈ dyad N0, β n * ∑ m ∈ dyad (x / n), α m * g (m * n)‖ ≤ U := by
  have := hT2 N0 h1 h2 β α hβ hα
  refine le_trans (le_of_eq ?_) this
  congr 1
  refine sum_congr rfl (fun n _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun m _ => ?_)
  rw [mul_comm m n]; ring

theorem norm_ite_le (P : Prop) [Decidable P] (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖(if P then z else 0)‖ ≤ 1 := by
  split_ifs
  · exact hz
  · simp

/-- The exchange bound `(P5:exch-bound)`: `≤ 2U` when `x^{0.265} ≤ x/M` and `2x/M ≤ x^{0.735}`. -/
theorem exch_bound_r {g : ℕ → ℂ} {x U M : ℝ} (hx : 0 < x) (hM : 0 < M) (hT2 : HypT2r g x U)
    (h0 : x ^ (0.265 : ℝ) ≤ x / M) (h1 : 2 * x / M ≤ x ^ (0.735 : ℝ)) (α β : ℕ → ℂ)
    (hα : ∀ m, ‖α m‖ ≤ 1) (hβ : ∀ n, ‖β n‖ ≤ 1) :
    ‖∑ m ∈ dyad M, α m * ∑ n ∈ dyad (x / m), β n * g (m * n)‖ ≤ 2 * U := by
  rw [exch_identity g hx hM α β]
  have hle : x / M ≤ 2 * x / M := by
    rw [mul_div_assoc]; have : 0 ≤ x / M := by positivity
    linarith
  have hα' : ∀ m, ‖(if m ∈ dyad M then α m else 0)‖ ≤ 1 := fun m => norm_ite_le _ _ (hα m)
  refine (norm_add_le _ _).trans ?_
  have e1 := exch_piece_r hT2 h0 (hle.trans h1) _ β hα' hβ
  have e2 := exch_piece_r hT2 (h0.trans hle) h1 _ β hα' hβ
  linarith

/-- `|(G * F)(m)| ≤ 0.53 log x` and `= 0` for `m > x^{0.53}` (`u = x^{0.265}`). -/
theorem abs_GF_le_r {x : ℝ} (hx : 1 ≤ x) (m : ℕ) :
    |(Gcut (x ^ (0.265 : ℝ)) * Fcut (x ^ (0.265 : ℝ))) m| ≤
      if (m : ℝ) ≤ x ^ (0.53 : ℝ) then 0.53 * Real.log x else 0 := by
  have hx0 : 0 < x := by linarith
  set u := x ^ (0.265 : ℝ)
  have hu0 : 0 < u := by positivity
  have huu : u * u = x ^ (0.53 : ℝ) := by
    rw [← Real.rpow_add hx0]; norm_num
  rw [ArithmeticFunction.mul_apply]
  split_ifs with h
  · calc |∑ q ∈ m.divisorsAntidiagonal, Gcut u q.1 * Fcut u q.2|
        ≤ ∑ q ∈ m.divisorsAntidiagonal, |Gcut u q.1 * Fcut u q.2| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ m.divisorsAntidiagonal, Λ q.2 := sum_le_sum (fun q _ => by
          rw [abs_mul]
          have hG := abs_Gcut_le u q.1
          have hG1 : |Gcut u q.1| ≤ 1 := by split_ifs at hG <;> linarith
          have hF : |Fcut u q.2| ≤ Λ q.2 := by
            rw [Fcut_apply]; split_ifs
            · rw [abs_of_nonneg vonMangoldt_nonneg]
            · simp [vonMangoldt_nonneg]
          calc |Gcut u q.1| * |Fcut u q.2| ≤ 1 * Λ q.2 :=
                mul_le_mul hG1 hF (abs_nonneg _) zero_le_one
            _ = Λ q.2 := one_mul _)
      _ = Real.log m := by
          rw [Nat.sum_divisorsAntidiagonal' (fun _ b => Λ b), vonMangoldt_sum]
      _ ≤ 0.53 * Real.log x := by
          rcases Nat.eq_zero_or_pos m with h0 | h0
          · subst h0; simp; nlinarith [Real.log_nonneg hx]
          · have : Real.log m ≤ Real.log (x ^ (0.53 : ℝ)) :=
              Real.log_le_log (by exact_mod_cast h0) h
            rwa [Real.log_rpow hx0] at this
  · push Not at h
    rw [sum_eq_zero, abs_zero]
    intro q hq
    have hq' := Nat.mem_divisorsAntidiagonal.1 hq
    rw [Gcut_apply, Fcut_apply]
    split_ifs with h1 h2
    · exfalso
      have : (m : ℝ) ≤ u * u := by
        rw [← hq'.1]; push_cast
        exact mul_le_mul h1 h2 (by positivity) hu0.le
      linarith
    · simp
    · simp
    · simp

/-- **Bound for `S₂`** (W0c Step 5): `|S₂| ≤ 0.53 log x · (I + 2I') U` with `I = Mexp(x^{1/2})`,
`I' = Mexp(x^{0.03})`. -/
theorem S2_bound_r (g : ℕ → ℂ) {x U : ℝ} (hx : (2 : ℝ) ^ (10 : ℕ) ≤ x) (hU : 0 ≤ U)
    (hT1 : HypT1r g x U) (hT2 : HypT2r g x U) :
    ‖∑ p ∈ pairs x, (((Gcut (x ^ (0.265 : ℝ)) * Fcut (x ^ (0.265 : ℝ))) p.1 : ℝ) : ℂ) *
        g (p.1 * p.2)‖ ≤
      0.53 * Real.log x * ((Mexp (x ^ (0.5 : ℝ)) + 2 * Mexp (x ^ (0.03 : ℝ))) * U) := by
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx
  have hx0 : 0 < x := by linarith
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx1
  have radd : ∀ a b : ℝ, x ^ a * x ^ b = x ^ (a + b) := fun a b => (Real.rpow_add hx0 a b).symm
  set u := x ^ (0.265 : ℝ) with hu
  set B := x ^ (0.5 : ℝ) with hB
  set I := Mexp B with hI
  set I' := Mexp (x ^ (0.03 : ℝ)) with hI'
  set B' := (2 : ℝ) ^ I' * B with hB'
  have h2t := two_le_rpow_tenth hx
  have ht1 : 1 ≤ x ^ (0.03 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have h2t' : 2 ≤ x ^ (0.205 : ℝ) := h2t.trans (rpow_le_of_le hx1 (by norm_num))
  have hB1 : 1 ≤ B := Real.one_le_rpow hx1 (by norm_num)
  obtain ⟨hI'1, hI'2⟩ := Mexp_spec ht1
  have hI'pos := one_le_Mexp (x ^ (0.03 : ℝ))
  have h2I' : (2 : ℝ) ^ I' ≤ x ^ (0.235 : ℝ) := by
    have : (2 : ℝ) ^ I' = 2 * 2 ^ (I' - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hI'pos]
    rw [this, show (0.235 : ℝ) = 0.205 + 0.03 by norm_num, ← radd]
    exact mul_le_mul h2t' hI'1 (by positivity) (by linarith)
  have hB'le : B' ≤ x ^ (0.735 : ℝ) := by
    rw [hB', show (0.735 : ℝ) = 0.235 + 0.5 by norm_num, ← radd]
    exact mul_le_mul_of_nonneg_right h2I' (by positivity)
  have hB'ge : x ^ (0.53 : ℝ) ≤ B' := by
    rw [hB', show (0.53 : ℝ) = 0.03 + 0.5 by norm_num, ← radd]
    exact mul_le_mul_of_nonneg_right hI'2.le (by positivity)
  have hBB' : B ≤ B' := le_trans (by
    rw [hB]; exact rpow_le_of_le hx1 (by norm_num)) hB'ge
  -- the coefficients
  set w : ℕ → ℝ := fun m => ‖∑ n ∈ dyad (x / m), g (m * n)‖ with hw
  set c : ℕ → ℝ := fun m => if 1 ≤ m ∧ (m : ℝ) ≤ x ^ (0.53 : ℝ) then 1 else 0 with hc
  have hc0 : ∀ m, 0 ≤ c m := fun m => by simp only [hc]; split_ifs <;> norm_num
  have hc1 : ∀ m, c m ≤ 1 := fun m => by simp only [hc]; split_ifs <;> norm_num
  rw [sum_pairs_eq hx0]
  have step1 : ∀ m ∈ Icc 1 ⌊x⌋₊,
      ‖∑ n ∈ dyad (x / m), (((Gcut u * Fcut u) m : ℝ) : ℂ) * g (m * n)‖ ≤
        0.53 * Real.log x * (c m * w m) := by
    intro m hm
    rw [← mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h := abs_GF_le_r hx1 m
    have hm1 := (mem_Icc.1 hm).1
    simp only [hc, hw]
    by_cases h1 : (m : ℝ) ≤ x ^ (0.53 : ℝ)
    · rw [if_pos h1] at h; rw [if_pos ⟨hm1, h1⟩, one_mul]
      exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
    · rw [if_neg h1] at h; rw [if_neg (fun h' => h1 h'.2)]
      have : |(Gcut u * Fcut u) m| = 0 := le_antisymm h (abs_nonneg _)
      rw [this]; simp
  refine (norm_sum_le _ _).trans ((sum_le_sum step1).trans ?_)
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- re-index on the blocks
  have hI0 : ⌊B / 2 ^ I⌋₊ = 0 := Nat.floor_eq_zero.2 (lt_two_pow_Mexp hB1)
  have hB'B : B' / 2 ^ I' = B := by rw [hB']; field_simp
  have hsupp : ∑ m ∈ Icc 1 ⌊x⌋₊, c m * w m = ∑ m ∈ Ioc ⌊B / 2 ^ I⌋₊ ⌊B'⌋₊, c m * w m := by
    refine sum_congr_support _ (fun m hm => ?_)
    have hcm : c m ≠ 0 := left_ne_zero_of_mul hm
    simp only [hc] at hcm
    split_ifs at hcm with h
    · have h6 : x ^ (0.53 : ℝ) ≤ x := by
        calc x ^ (0.53 : ℝ) ≤ x ^ (1 : ℝ) := rpow_le_of_le hx1 (by norm_num)
          _ = x := Real.rpow_one x
      exact ⟨mem_Icc.2 ⟨h.1, Nat.le_floor (h.2.trans h6)⟩,
        mem_Ioc.2 ⟨by omega, Nat.le_floor (h.2.trans hB'ge)⟩⟩
    · exact absurd rfl hcm
  rw [hsupp, ← sum_Ioc_consecutive _ (by rw [hI0]; exact Nat.zero_le _)
    (Nat.floor_le_floor hBB'), sum_blocks]
  conv_lhs => rw [show ⌊B⌋₊ = ⌊B' / 2 ^ I'⌋₊ by rw [hB'B]]
  rw [sum_blocks]
  -- lower blocks
  have hlow : ∀ i ∈ range I, ∑ m ∈ dyad (B / 2 ^ i), c m * w m ≤ U := by
    intro i _
    set M := B / 2 ^ i
    have hMB : M ≤ B := div_le_self (by linarith) (one_le_pow₀ (by norm_num))
    rcases lt_or_ge M 1 with hM1 | hM1
    · rw [dyad_eq_empty hM1, sum_empty]; exact hU
    rcases le_or_gt M u with hMu | hMu
    · have := hT1 M hM1 hMu (fun m => x / (2 * m)) (fun m hm => by
        have hm0 := pos_of_mem_dyad (by linarith) hm
        exact ⟨le_rfl, div_le_div_of_nonneg_left hx0.le hm0 (by linarith)⟩)
      refine le_trans (sum_le_sum (fun m _ => ?_)) this
      have : w m = ‖∑ n ∈ Ioc ⌊x / (2 * m)⌋₊ ⌊x / m⌋₊, g (m * n)‖ := by
        simp only [hw, dyad]; rw [show x / m / 2 = x / (2 * m) by ring]
      rw [← this]
      calc c m * w m ≤ 1 * w m := mul_le_mul_of_nonneg_right (hc1 m) (norm_nonneg _)
        _ = w m := one_mul _
    · obtain ⟨a, ha, he⟩ := phase (dyad M) c hc0 hc1 (fun m => ∑ n ∈ dyad (x / m), g (m * n))
      simp only [hw]
      rw [he]
      have := hT2 M hMu.le (hMB.trans (rpow_le_of_le hx1 (by norm_num))) a (fun _ => 1) ha
        (fun _ => by simp)
      refine le_trans (le_of_eq ?_) this
      congr 1; refine sum_congr rfl (fun m _ => ?_)
      rw [mul_sum]; refine sum_congr rfl (fun n _ => ?_); ring
  -- upper blocks
  have hup : ∀ i ∈ range I', ∑ m ∈ dyad (B' / 2 ^ i), c m * w m ≤ 2 * U := by
    intro i hi
    set M := B' / 2 ^ i
    have hi' : i + 1 ≤ I' := mem_range.1 hi
    have hMpos : 0 < M := by positivity
    have hMle : M ≤ B' := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
    have hMge : 2 * B ≤ M := by
      have h2i : (2 : ℝ) ^ i * 2 ≤ 2 ^ I' := by
        rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) hi'
      rw [le_div_iff₀ (by positivity), hB']
      nlinarith [show (0 : ℝ) < B by positivity]
    obtain ⟨a, ha, he⟩ := phase (dyad M) c hc0 hc1 (fun m => ∑ n ∈ dyad (x / m), g (m * n))
    simp only [hw]
    rw [he]
    have hxB : x = B * B := by rw [hB, radd]; norm_num
    have h0 : x ^ (0.265 : ℝ) ≤ x / M := by
      rw [le_div_iff₀ hMpos]
      calc x ^ (0.265 : ℝ) * M ≤ x ^ (0.265 : ℝ) * x ^ (0.735 : ℝ) :=
            mul_le_mul_of_nonneg_left (hMle.trans hB'le) (by positivity)
        _ = x := by rw [radd]; norm_num
    have h1 : 2 * x / M ≤ x ^ (0.735 : ℝ) := by
      rw [div_le_iff₀ hMpos]
      calc 2 * x = 2 * B * B := by rw [hxB]; ring
        _ ≤ M * B := mul_le_mul_of_nonneg_right hMge (by positivity)
        _ ≤ M * x ^ (0.735 : ℝ) := mul_le_mul_of_nonneg_left (rpow_le_of_le hx1 (by norm_num))
            hMpos.le
        _ = x ^ (0.735 : ℝ) * M := mul_comm _ _
    have := exch_bound_r hx0 hMpos hT2 h0 h1 a (fun _ => 1) ha (fun _ => by simp)
    refine le_trans (le_of_eq ?_) this
    congr 1; refine sum_congr rfl (fun m _ => ?_)
    congr 1; refine sum_congr rfl (fun n _ => ?_); ring
  calc _ ≤ ∑ i ∈ range I, U + ∑ i ∈ range I', 2 * U :=
        add_le_add (sum_le_sum hlow) (sum_le_sum hup)
    _ = (I + 2 * I') * U := by simp only [sum_const, card_range, nsmul_eq_mul]; ring

/-- **Bound for `S₃`** (W0c Step 6): `|S₃| ≤ log x · 3 I₃ U` with `I₃ = Mexp(x^{0.2})`. -/
theorem S3_bound_r (g : ℕ → ℂ) {x U : ℝ} (hx : (2 : ℝ) ^ (10 : ℕ) ≤ x) (hU : 0 ≤ U)
    (hT2 : HypT2r g x U) :
    ‖∑ p ∈ pairs x, ((((μ : ArithmeticFunction ℝ) - Gcut (x ^ (0.265 : ℝ))) p.1 *
        ((Λ - Fcut (x ^ (0.265 : ℝ))) * (ζ : ArithmeticFunction ℝ)) p.2 : ℝ) : ℂ) *
        g (p.1 * p.2)‖ ≤
      Real.log x * (3 * Mexp (x ^ (0.235 : ℝ)) * U) := by
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx
  have hx0 : 0 < x := by linarith
  have hLpos : 0 < Real.log x := Real.log_pos (by linarith)
  have radd : ∀ a b : ℝ, x ^ a * x ^ b = x ^ (a + b) := fun a b => (Real.rpow_add hx0 a b).symm
  set u := x ^ (0.265 : ℝ) with hu
  set B := x ^ (0.5 : ℝ) with hB
  set I3 := Mexp (x ^ (0.235 : ℝ)) with hI3
  set B'' := (2 : ℝ) ^ I3 * B with hB''
  have hu1 : 1 ≤ u := Real.one_le_rpow hx1 (by norm_num)
  have ht1 : 1 ≤ x ^ (0.235 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  obtain ⟨hI1, hI2⟩ := Mexp_spec ht1
  have hIpos := one_le_Mexp (x ^ (0.235 : ℝ))
  rw [← hI3] at hI1 hI2 hIpos
  have h2I : (2 : ℝ) ^ I3 ≤ 2 * x ^ (0.235 : ℝ) := by
    have : (2 : ℝ) ^ I3 = 2 * 2 ^ (I3 - 1) := by rw [← pow_succ', Nat.sub_add_cancel hIpos]
    rw [this]; linarith
  have hxu : x / u = x ^ (0.735 : ℝ) := by
    rw [div_eq_iff (by positivity), radd]; norm_num
  have hB''ge : x ^ (0.735 : ℝ) ≤ B'' := by
    rw [hB'', show (0.735 : ℝ) = 0.235 + 0.5 by norm_num, ← radd]
    exact mul_le_mul_of_nonneg_right hI2.le (by positivity)
  have hB''le : B'' ≤ 2 * x ^ (0.735 : ℝ) := by
    rw [hB'', show (0.735 : ℝ) = 0.235 + 0.5 by norm_num, ← radd, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2I (by positivity)
  have hBlow : B / 2 ^ I3 < u := by
    rw [div_lt_iff₀ (by positivity), hB, hu, show (0.5 : ℝ) = 0.265 + 0.235 by norm_num, ← radd]
    exact mul_lt_mul_of_pos_left hI2 (by positivity)
  have hBB'' : B ≤ B'' := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hBx7 : B ≤ x ^ (0.735 : ℝ) := rpow_le_of_le hx1 (by norm_num)
  -- coefficients
  set β3 : ℕ → ℝ := fun n => ((Λ - Fcut u) * (ζ : ArithmeticFunction ℝ)) n with hβ3
  set α3 : ℕ → ℝ := fun m => ((μ : ArithmeticFunction ℝ) - Gcut u) m with hα3
  have hα3 : ∀ m, α3 m = if (m : ℝ) ≤ u then 0 else (μ m : ℝ) := by
    intro m; simp only [hα3, sub_apply, Gcut_apply, ArithmeticFunction.intCoe_apply]
    split_ifs <;> ring
  set b : ℕ → ℂ := fun n => if (n : ℝ) ≤ x then ((β3 n / Real.log x : ℝ) : ℂ) else 0 with hb
  set a : ℕ → ℂ := fun m => if (m : ℝ) ≤ x / u then (α3 m : ℂ) else 0 with ha
  have hbn : ∀ n, ‖b n‖ ≤ 1 := by
    intro n; simp only [hb]; split_ifs with h
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (beta3_nonneg u n)
        hLpos.le), div_le_one hLpos]
      refine (beta3_le_log u n).trans ?_
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp; exact hLpos.le
      · exact Real.log_le_log (by exact_mod_cast h0) h
    · simp
  have ham : ∀ m, ‖a m‖ ≤ 1 := by
    intro m; simp only [ha]; split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs, hα3]; split_ifs
      · simp
      · exact_mod_cast abs_moebius_le_one
    · simp
  have hb0 : ∀ n : ℕ, (n : ℝ) < u → b n = 0 := by
    intro n hn; simp only [hb, hβ3]; rw [beta3_small hn.le]; simp
  rw [sum_pairs_eq hx0]
  set Φ : ℕ → ℂ := fun m => a m * ∑ n ∈ dyad (x / m), b n * g (m * n) with hΦ
  have hterm : ∑ m ∈ Icc 1 ⌊x⌋₊, ∑ n ∈ dyad (x / m), (((α3 m * β3 n : ℝ)) : ℂ) * g (m * n) =
      (Real.log x : ℂ) * ∑ m ∈ Icc 1 ⌊x⌋₊, Φ m := by
    rw [mul_sum]
    refine sum_congr rfl (fun m hm => ?_)
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (mem_Icc.1 hm).1
    simp only [hΦ]
    rw [mul_sum, mul_sum]
    refine sum_congr rfl (fun n hn => ?_)
    obtain ⟨hn1, hn2⟩ := (mem_dyad (by positivity) n).1 hn
    have hnx : (n : ℝ) ≤ x := hn2.trans (div_le_self hx0.le (by exact_mod_cast (mem_Icc.1 hm).1))
    have hL0 : (Real.log x : ℂ) ≠ 0 := by exact_mod_cast hLpos.ne'
    simp only [ha, hb, if_pos hnx]
    split_ifs with hmu
    · push_cast; field_simp
    · push Not at hmu
      have : (n : ℝ) < u := by
        calc (n : ℝ) ≤ x / m := hn2
          _ < u := by rw [div_lt_iff₀ hm0]; rw [div_lt_iff₀ (by positivity)] at hmu; linarith
      have hz : β3 n = 0 := beta3_small this.le
      rw [hz]; simp
  rw [show (fun m : ℕ => ∑ n ∈ dyad (x / m), ((((μ : ArithmeticFunction ℝ) - Gcut u) m *
        ((Λ - Fcut u) * (ζ : ArithmeticFunction ℝ)) n : ℝ) : ℂ) * g (m * n)) =
      fun m : ℕ => ∑ n ∈ dyad (x / m), (((α3 m * β3 n : ℝ)) : ℂ) * g (m * n) from rfl, hterm,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLpos]
  refine mul_le_mul_of_nonneg_left ?_ hLpos.le
  have hsupp : ∑ m ∈ Icc 1 ⌊x⌋₊, Φ m = ∑ m ∈ Ioc ⌊B / 2 ^ I3⌋₊ ⌊B''⌋₊, Φ m := by
    refine sum_congr_support _ (fun m hm => ?_)
    have ham0 : a m ≠ 0 := left_ne_zero_of_mul hm
    simp only [ha] at ham0
    split_ifs at ham0 with h1
    · have h2 : ¬ (m : ℝ) ≤ u := by
        intro h; rw [hα3, if_pos h] at ham0; exact ham0 (by simp)
      push Not at h2
      have hxx : x / u ≤ x := div_le_self hx0.le hu1
      refine ⟨mem_Icc.2 ⟨by exact_mod_cast (show (1 : ℝ) ≤ m by linarith),
        Nat.le_floor (h1.trans hxx)⟩, mem_Ioc.2 ⟨?_, Nat.le_floor (h1.trans (hxu ▸ hB''ge))⟩⟩
      exact (Nat.floor_lt (by positivity)).2 (hBlow.trans h2)
    · exact absurd rfl ham0
  have hBfl : ⌊B / 2 ^ I3⌋₊ ≤ ⌊B⌋₊ :=
    Nat.floor_le_floor (div_le_self (by positivity) (one_le_pow₀ (by norm_num)))
  have hB''B : B'' / 2 ^ I3 = B := by rw [hB'']; field_simp
  rw [hsupp, ← sum_Ioc_consecutive _ hBfl (Nat.floor_le_floor hBB''), sum_blocks]
  conv_lhs => rw [show ⌊B⌋₊ = ⌊B'' / 2 ^ I3⌋₊ by rw [hB''B]]
  rw [sum_blocks]
  refine (norm_add_le _ _).trans ?_
  have hlow : ∀ i ∈ range I3, ‖∑ m ∈ dyad (B / 2 ^ i), Φ m‖ ≤ U := by
    intro i hi
    have hi' : i ≤ I3 - 1 := by have := mem_range.1 hi; omega
    set M := B / 2 ^ i
    have hMge : u ≤ M := by
      rw [le_div_iff₀ (by positivity), hB, hu]
      have : (2 : ℝ) ^ i ≤ x ^ (0.235 : ℝ) := (pow_le_pow_right₀ (by norm_num) hi').trans hI1
      calc x ^ (0.265 : ℝ) * 2 ^ i ≤ x ^ (0.265 : ℝ) * x ^ (0.235 : ℝ) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = x ^ (0.5 : ℝ) := by rw [radd]; norm_num
    have hMle : M ≤ B := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
    have := hT2 M hMge (hMle.trans hBx7) a b ham hbn
    refine le_trans (le_of_eq ?_) this
    congr 1; refine sum_congr rfl (fun m _ => ?_)
    simp only [hΦ]; rw [mul_sum]; refine sum_congr rfl (fun n _ => ?_); ring
  have hup : ∀ i ∈ range I3, ‖∑ m ∈ dyad (B'' / 2 ^ i), Φ m‖ ≤ 2 * U := by
    intro i hi
    set M := B'' / 2 ^ i
    have hi' : i + 1 ≤ I3 := mem_range.1 hi
    have hMpos : 0 < M := by positivity
    have hMle : M ≤ B'' := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
    have hMge : 2 * B ≤ M := by
      have h2i : (2 : ℝ) ^ i * 2 ≤ 2 ^ I3 := by
        rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) hi'
      rw [le_div_iff₀ (by positivity), hB'']
      nlinarith [show (0 : ℝ) < B by positivity]
    have hxB : x = B * B := by rw [hB, radd]; norm_num
    have hN1le : 2 * x / M ≤ x ^ (0.735 : ℝ) := by
      rw [div_le_iff₀ hMpos]
      calc 2 * x = 2 * B * B := by rw [hxB]; ring
        _ ≤ M * B := mul_le_mul_of_nonneg_right hMge (by positivity)
        _ ≤ M * x ^ (0.735 : ℝ) := mul_le_mul_of_nonneg_left hBx7 hMpos.le
        _ = x ^ (0.735 : ℝ) * M := mul_comm _ _
    have hN1ge : x ^ (0.265 : ℝ) ≤ 2 * x / M := by
      rw [le_div_iff₀ hMpos]
      calc x ^ (0.265 : ℝ) * M ≤ x ^ (0.265 : ℝ) * (2 * x ^ (0.735 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hMle.trans hB''le) (by positivity)
        _ = 2 * x := by rw [mul_left_comm, radd]; norm_num
    have hle : x / M ≤ 2 * x / M := by
      rw [mul_div_assoc]; have : 0 ≤ x / M := by positivity
      linarith
    simp only [hΦ]
    rw [exch_identity g hx0 hMpos a b]
    have ha' : ∀ m, ‖(if m ∈ dyad M then a m else 0)‖ ≤ 1 := fun m => norm_ite_le _ _ (ham m)
    refine (norm_add_le _ _).trans ?_
    have e2 := exch_piece_r hT2 hN1ge hN1le _ b ha' hbn
    have e1 : ‖∑ n ∈ dyad (x / M), b n *
        ∑ m ∈ dyad (x / n), (if m ∈ dyad M then a m else 0) * g (m * n)‖ ≤ U := by
      by_cases h0 : x ^ (0.265 : ℝ) ≤ x / M
      · exact exch_piece_r hT2 h0 (hle.trans hN1le) _ b ha' hbn
      · push Not at h0
        rw [sum_eq_zero (fun n hn => ?_), norm_zero]
        · exact hU
        · have := ((mem_dyad (by positivity) n).1 hn).2
          rw [hb0 n (lt_of_le_of_lt this h0), zero_mul]
    linarith
  calc _ ≤ ∑ i ∈ range I3, U + ∑ i ∈ range I3, 2 * U :=
        add_le_add ((norm_sum_le _ _).trans (sum_le_sum hlow))
          ((norm_sum_le _ _).trans (sum_le_sum hup))
    _ = 3 * I3 * U := by simp only [sum_const, card_range, nsmul_eq_mul]; ring

/-- **Lemma 6.1′** (D5, Proposition `prop:jtop-rebalance`): [MR10, Lemme 1] with `q = 2`,
`β₁ = 0.265`, `β₂ = 0.735` (`u = x^{0.265}`, `I' = Mexp(x^{0.03})`, `I₃ = Mexp(x^{0.235})`).
For `x ≥ 2^{10}`, any `g` and `U ≥ 0` with `(II'_x)` (`HypT2r`) and `(I'_x)` (`HypT1r`):
`|Σ_{x/2<n≤x} Λ(n) g(n)| ≤ (1.29 log₂x + 5.8) (log x) U`. (The decomposition gives
`(1.2668 log₂x + 5.59) (log x) U`; the paper's `1.29`, `5.8` are upper bounds for these.) -/
theorem lemma1_r (g : ℕ → ℂ) {x U : ℝ} (hx : (2 : ℝ) ^ (10 : ℕ) ≤ x) (hU : 0 ≤ U)
    (hT1 : HypT1r g x U) (hT2 : HypT2r g x U) :
    ‖∑ n ∈ dyad x, (Λ n : ℂ) * g n‖ ≤ (1.29 * Real.logb 2 x + 5.8) * Real.log x * U := by
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx
  have hx0 : 0 < x := by linarith
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hL2 : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hx1
  have hux : x ^ (0.265 : ℝ) ≤ x / 2 := by
    rw [le_div_iff₀ (by norm_num)]
    have h2 := two_le_rpow_tenth hx
    have h17 : x ^ (0.1 : ℝ) ≤ x ^ (0.735 : ℝ) := rpow_le_of_le hx1 (by norm_num)
    calc x ^ (0.265 : ℝ) * 2 ≤ x ^ (0.265 : ℝ) * x ^ (0.735 : ℝ) :=
          mul_le_mul_of_nonneg_left (h2.trans h17) (by positivity)
      _ = x := by rw [← Real.rpow_add hx0]; norm_num
  rw [vaughan_pairs g hux]
  have h1 := S1_bound_r g hx1 hU hT1
  have h2 := S2_bound_r g hx hU hT1 hT2
  have h3 := S3_bound_r g hx hU hT2
  have hJ := Mexp_rpow_le hx1 (show (0 : ℝ) ≤ 0.265 by norm_num)
  have hI := Mexp_rpow_le hx1 (show (0 : ℝ) ≤ 0.5 by norm_num)
  have hI' := Mexp_rpow_le hx1 (show (0 : ℝ) ≤ 0.03 by norm_num)
  have hI3 := Mexp_rpow_le hx1 (show (0 : ℝ) ≤ 0.235 by norm_num)
  have htot : ‖∑ p ∈ pairs x, ((Gcut (x ^ (0.265 : ℝ)) p.1 * Real.log p.2 : ℝ) : ℂ) * g (p.1 * p.2) -
      ∑ p ∈ pairs x, (((Gcut (x ^ (0.265 : ℝ)) * Fcut (x ^ (0.265 : ℝ))) p.1 : ℝ) : ℂ) * g (p.1 * p.2) +
      ∑ p ∈ pairs x, ((((μ : ArithmeticFunction ℝ) - Gcut (x ^ (0.265 : ℝ))) p.1 *
        ((Λ - Fcut (x ^ (0.265 : ℝ))) * (ζ : ArithmeticFunction ℝ)) p.2 : ℝ) : ℂ) *
          g (p.1 * p.2)‖ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  refine htot.trans ?_
  have hLU : 0 ≤ Real.log x * U := mul_nonneg hL hU
  have e1 : Real.log x * Mexp (x ^ (0.265 : ℝ)) * U ≤
      (0.265 * Real.logb 2 x + 1) * (Real.log x * U) := by
    nlinarith
  have e2 : 0.53 * Real.log x * ((Mexp (x ^ (0.5 : ℝ)) + 2 * Mexp (x ^ (0.03 : ℝ))) * U) ≤
      0.53 * ((0.5 * Real.logb 2 x + 1) + 2 * (0.03 * Real.logb 2 x + 1)) * (Real.log x * U) := by
    nlinarith
  have e3 : Real.log x * (3 * Mexp (x ^ (0.235 : ℝ)) * U) ≤
      3 * (0.235 * Real.logb 2 x + 1) * (Real.log x * U) := by nlinarith
  have e4 : 0 ≤ Real.logb 2 x * (Real.log x * U) := mul_nonneg hL2 hLU
  nlinarith

/-- `(1.29 log₂x + 5.8) log x ≤ 1.889 (log x)²` for `x ≥ 2^{300}` (the factor of Lemma 6.1′ in
the proof of Proposition `prop:jtop-rebalance`(b)). -/
theorem lemma1_const_r {x : ℝ} (hx : (2 : ℝ) ^ (300 : ℕ) ≤ x) :
    (1.29 * Real.logb 2 x + 5.8) * Real.log x ≤ 1.889 * Real.log x ^ 2 := by
  have hl2 := Real.log_two_gt_d9
  have hL : 300 * Real.log 2 ≤ Real.log x := by
    have := Real.log_le_log (by positivity) hx
    rwa [Real.log_pow] at this
  have hLpos : 0 < Real.log x := by linarith
  have hb : 1.29 * Real.logb 2 x ≤ 1.86108 * Real.log x := by
    rw [Real.logb, mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  have hc : 5.8 ≤ 0.02792 * Real.log x := by nlinarith
  nlinarith

end Lemma1r

/-! ## Lemma 6.4′ ([MR10, Lemme 3] with `δ̃ = 0.01`, `β₁ = 0.265`, `β₂ = 0.735`) -/

section Lemma3r


/-- The pairs `(μ, ν)` of (`P5:pairs`), in the multiplied-out form
`0.255(μ+ν) ≤ μ ≤ 0.745(μ+ν)` (equivalent to `0.255 ≤ μ/(μ+ν) ≤ 0.745` for positive integers), and
`log₂x - 2 ≤ μ + ν ≤ log₂x + 3`. The note has `μ + ν < log₂x + 3`; with the exponent convention
used here (`2^{μ'} ≤ M < 2^{μ'+1}`) the six pairs satisfy only `≤`, so the Lean hypothesis
asks for the (at most one) extra value `μ + ν = log₂x + 3`; the block bound needs only `≤`. -/
def PairOKr (x : ℝ) (μ ν : ℕ) : Prop :=
  1 ≤ μ ∧ 1 ≤ ν ∧ 0.255 * ((μ : ℝ) + ν) ≤ μ ∧ (μ : ℝ) ≤ 0.745 * ((μ : ℝ) + ν) ∧
    Real.logb 2 x - 2 ≤ (μ : ℝ) + ν ∧ (μ : ℝ) + ν ≤ Real.logb 2 x + 3

/-- Hypothesis (`P5:L3-hyp`) = [MR10, (7)] for the pairs `PairOKr`: for all `|b_n| ≤ 1`,
`Σ_{2^{μ-1}<m≤2^μ} |Σ_{2^{ν-1}<n≤2^ν} b_n g(mn)| ≤ V`. -/
def HypL3r (g : ℕ → ℂ) (x V : ℝ) : Prop :=
  ∀ μ ν : ℕ, PairOKr x μ ν → ∀ b : ℕ → ℂ, (∀ n, ‖b n‖ ≤ 1) →
    ∑ m ∈ Ioc (2 ^ (μ - 1)) (2 ^ μ), ‖∑ n ∈ Ioc (2 ^ (ν - 1)) (2 ^ ν), b n * g (m * n)‖ ≤ V

/-- **Lemma 6.4′** (D5, Proposition `prop:jtop-rebalance`): [MR10, Lemme 3] with `q = 2`,
`δ̃ = 0.01`, `β₁ = 0.265`, `β₂ = 0.735`; the copy of `UstarBlock.lemma3` with the new pairs. For `x ≥ 2^{300}`,
`V ≥ 0`, `g` with (`P5:L3-hyp`) for the pairs `PairOKr` (see its docstring for the one boundary
value), every real `x^{0.265} ≤ M ≤ x^{0.735}` and `|b_n| ≤ 1`:
`Σ_{M/2<m≤M} |Σ_{x/(2m)<n≤x/m} b_n g(mn)| ≤ (12/π)(1 + log 2x) V`. -/
theorem lemma3_r (g : ℕ → ℂ) {x V : ℝ} (hx : (2 : ℝ) ^ (300 : ℕ) ≤ x) (hV : 0 ≤ V)
    (hL3 : HypL3r g x V) {M : ℝ} (hM1 : x ^ (0.265 : ℝ) ≤ M) (hM2 : M ≤ x ^ (0.735 : ℝ))
    (b : ℕ → ℂ) (hb : ∀ n, ‖b n‖ ≤ 1) :
    ∑ m ∈ dyad M, ‖∑ n ∈ dyad (x / m), b n * g (m * n)‖ ≤
      12 / π * (1 + Real.log (2 * x)) * V := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hx1 : 1 ≤ x := le_trans (one_le_pow₀ (by norm_num)) hx
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
  set L2 := Real.logb 2 x with hL2
  have hL2ge : 300 ≤ L2 := by
    rw [hL2, Real.le_logb_iff_rpow_le (by norm_num) hx0]
    exact_mod_cast hx
  have h2 : (2 : ℝ) ≤ x ^ (0.265 : ℝ) := by
    have := Real.rpow_le_rpow (by positivity) hx (show (0 : ℝ) ≤ 0.265 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
    refine le_trans ?_ this
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  clear hx
  have hM0 : 0 < M := by linarith
  have hxM : x ^ (0.265 : ℝ) ≤ x / M := by
    rw [le_div_iff₀ hM0]
    calc x ^ (0.265 : ℝ) * M ≤ x ^ (0.265 : ℝ) * x ^ (0.735 : ℝ) :=
          mul_le_mul_of_nonneg_left hM2 (by positivity)
      _ = x := by rw [← Real.rpow_add hx0]; norm_num
  -- the exponents μ₀, ν₀ (2^{μ₀} ≤ M < 2^{μ₀+1})
  set μ₀ := Mexp M - 1 with hμ₀
  set ν₀ := Mexp (x / M) - 1 with hν₀
  have hMe := one_le_Mexp M
  have hNe := one_le_Mexp (x / M)
  obtain ⟨hMa, hMb⟩ := Mexp_spec (show 1 ≤ M by linarith)
  obtain ⟨hNa, hNb⟩ := Mexp_spec (show 1 ≤ x / M by linarith)
  rw [show Mexp M = μ₀ + 1 by omega] at hMb
  rw [show Mexp (x / M) = ν₀ + 1 by omega] at hNb
  rw [← hμ₀] at hMa
  rw [← hν₀] at hNa
  -- logarithmic forms
  set ℓ := Real.logb 2 M with hℓ
  have hl1 : (μ₀ : ℝ) ≤ ℓ := by
    rw [hℓ, Real.le_logb_iff_rpow_le (by norm_num) hM0, Real.rpow_natCast]; exact hMa
  have hl2 : ℓ < μ₀ + 1 := by
    rw [hℓ, Real.logb_lt_iff_lt_rpow (by norm_num) hM0]; exact_mod_cast hMb
  have hlogxM : Real.logb 2 (x / M) = L2 - ℓ := Real.logb_div hx0.ne' hM0.ne'
  have hn1 : (ν₀ : ℝ) ≤ L2 - ℓ := by
    rw [← hlogxM, Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
    exact hNa
  have hn2 : L2 - ℓ < ν₀ + 1 := by
    rw [← hlogxM, Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)]; exact_mod_cast hNb
  have hl3 : 0.265 * L2 ≤ ℓ := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hM1
    rwa [logb_rpow' hx0] at this
  have hl4 : ℓ ≤ 0.735 * L2 := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hM0 hM2
    rwa [logb_rpow' hx0] at this
  have hμ1 : 1 ≤ μ₀ := by
    have : (0 : ℝ) < μ₀ := by linarith
    exact_mod_cast this
  have hν1 : 1 ≤ ν₀ := by
    have : (0 : ℝ) < ν₀ := by linarith
    exact_mod_cast this
  -- the six pairs
  have hpair : ∀ j k : ℕ, j ≤ 1 → k ≤ 2 → PairOKr x (μ₀ + j) (ν₀ + k) := by
    intro j k hj hk
    have hj' : (j : ℝ) ≤ 1 := by exact_mod_cast hj
    have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    have hj0 : (0 : ℝ) ≤ j := by positivity
    have hk0 : (0 : ℝ) ≤ k := by positivity
    refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> linarith
  -- pointwise bound
  set W : ℕ → ℕ → ℝ → ℝ := fun ν m ξ =>
    ‖∑ n ∈ Ioc (2 ^ (ν - 1)) (2 ^ ν), b n * ee (n * ξ) * g (m * n)‖ with hW
  have hbξ : ∀ ξ : ℝ, ∀ n, ‖b n * ee (n * ξ)‖ ≤ 1 := by
    intro ξ n; rw [norm_mul, norm_ee, mul_one]; exact hb n
  have hpow : ∀ k : ℕ, 2 ^ (ν₀ + k + 1 - 1) = 2 ^ (ν₀ + k) := fun k => by congr 1
  have hsplitN : ∀ (m : ℕ) (ξ : ℝ),
      ‖∑ n ∈ Ioc (2 ^ (ν₀ - 1)) (2 ^ (ν₀ + 2)), b n * g (m * n) * ee (n * ξ)‖ ≤
        W ν₀ m ξ + W (ν₀ + 1) m ξ + W (ν₀ + 2) m ξ := by
    intro m ξ
    have e1 : 2 ^ (ν₀ - 1) ≤ 2 ^ ν₀ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e2 : 2 ^ ν₀ ≤ 2 ^ (ν₀ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e3 : 2 ^ (ν₀ + 1) ≤ 2 ^ (ν₀ + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [← sum_Ioc_consecutive _ (e1.trans e2) e3, ← sum_Ioc_consecutive _ e1 e2]
    simp only [hW, show ν₀ + 1 - 1 = ν₀ by omega, show ν₀ + 2 - 1 = ν₀ + 1 by omega]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_) <;>
      refine le_of_eq (congrArg _ (sum_congr rfl (fun n _ => by ring)))
  have hsubM : dyad M ⊆ Ioc (2 ^ (μ₀ - 1)) (2 ^ (μ₀ + 1)) := by
    intro m hm
    obtain ⟨h1, h2⟩ := (mem_dyad hM0.le m).1 hm
    have e : (2 : ℝ) ^ (μ₀ - 1) = 2 ^ μ₀ / 2 := by
      rw [show μ₀ = μ₀ - 1 + 1 by omega, pow_succ]; field_simp; rw [show μ₀ - 1 + 1 - 1 = μ₀ - 1 by omega]
    rw [mem_Ioc]
    constructor
    · have : (2 : ℝ) ^ (μ₀ - 1) < m := by rw [e]; linarith
      exact_mod_cast this
    · have : (m : ℝ) ≤ 2 ^ (μ₀ + 1) := by linarith
      exact_mod_cast this
  have hpoint : ∀ ξ : ℝ, ∑ m ∈ dyad M, (W ν₀ m ξ + W (ν₀ + 1) m ξ + W (ν₀ + 2) m ξ) ≤ 6 * V := by
    intro ξ
    have hnn : ∀ m, 0 ≤ W ν₀ m ξ + W (ν₀ + 1) m ξ + W (ν₀ + 2) m ξ := fun m => by
      simp only [hW]; positivity
    refine (sum_le_sum_of_subset_of_nonneg hsubM (fun m _ _ => hnn m)).trans ?_
    have e1 : 2 ^ (μ₀ - 1) ≤ 2 ^ μ₀ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e2 : 2 ^ μ₀ ≤ 2 ^ (μ₀ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [← sum_Ioc_consecutive _ e1 e2]
    have hblock : ∀ j k : ℕ, j ≤ 1 → k ≤ 2 →
        ∑ m ∈ Ioc (2 ^ (μ₀ + j - 1)) (2 ^ (μ₀ + j)), W (ν₀ + k) m ξ ≤ V := by
      intro j k hj hk
      exact hL3 _ _ (hpair j k hj hk) _ (hbξ ξ)
    have b00 := hblock 0 0 (by norm_num) (by norm_num)
    have b01 := hblock 0 1 (by norm_num) (by norm_num)
    have b02 := hblock 0 2 (by norm_num) (by norm_num)
    have b10 := hblock 1 0 (by norm_num) (by norm_num)
    have b11 := hblock 1 1 (by norm_num) (by norm_num)
    have b12 := hblock 1 2 (by norm_num) (by norm_num)
    simp only [add_zero, show μ₀ + 1 - 1 = μ₀ by omega] at b00 b01 b02 b10 b11 b12
    simp only [sum_add_distrib]
    linarith
  -- per-m Lemma 2
  have hper : ∀ m ∈ dyad M, ‖∑ n ∈ dyad (x / m), b n * g (m * n)‖ ≤
      ∫ ξ in (-1/2 : ℝ)..(1/2), Kx x ξ *
        ‖∑ n ∈ Ioc (2 ^ (ν₀ - 1)) (2 ^ (ν₀ + 2)), b n * g (m * n) * ee (n * ξ)‖ := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := (mem_dyad hM0.le m).1 hm
    have hm0 : (0 : ℝ) < m := by linarith
    have hxm2 : (2 : ℝ) ^ (ν₀ - 1) ≤ x / m / 2 := by
      have e : (2 : ℝ) ^ (ν₀ - 1) = 2 ^ ν₀ / 2 := by
        rw [show ν₀ = ν₀ - 1 + 1 by omega, pow_succ]; field_simp
        rw [show ν₀ - 1 + 1 - 1 = ν₀ - 1 by omega]
      rw [e]
      have : x / M ≤ x / m := div_le_div_of_nonneg_left hx0.le hm0 hm2
      linarith
    have hxm3 : x / m < 2 ^ (ν₀ + 2) := by
      have : x / m < 2 * (x / M) := by
        have e : 2 * (x / M) = x / (M / 2) := by field_simp
        rw [e]; exact div_lt_div_of_pos_left hx0 (by positivity) hm1
      rw [pow_succ]; linarith
    have hone : (1 : ℝ) ≤ x / m / 2 := le_trans (one_le_pow₀ (by norm_num)) hxm2
    have h01 : 2 ^ (ν₀ - 1) ≤ ⌊x / m / 2⌋₊ := Nat.le_floor (by exact_mod_cast hxm2)
    have h12 : ⌊x / m / 2⌋₊ < ⌊x / m⌋₊ := by
      have : ⌊x / m / 2⌋₊ + 1 ≤ ⌊x / m⌋₊ := by
        rw [← Nat.floor_add_one (by positivity)]
        exact Nat.floor_le_floor (by linarith)
      omega
    have h23 : ⌊x / m⌋₊ ≤ 2 ^ (ν₀ + 2) := by
      have := Nat.floor_le_floor (R := ℝ) (show x / m ≤ ((2 ^ (ν₀ + 2) : ℕ) : ℝ) by
        push_cast; linarith)
      rwa [Nat.floor_natCast] at this
    have hL := lemma2_nat (fun n => b n * g (m * n)) h01 h12 h23
    unfold dyad
    refine hL.trans ?_
    have hXpos : (0 : ℝ) < ((⌊x / m⌋₊ - ⌊x / m / 2⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < ⌊x / m⌋₊ - ⌊x / m / 2⌋₊ by omega)
    have hXle : ((⌊x / m⌋₊ - ⌊x / m / 2⌋₊ : ℕ) : ℝ) ≤ x := by
      calc ((⌊x / m⌋₊ - ⌊x / m / 2⌋₊ : ℕ) : ℝ) ≤ (⌊x / m⌋₊ : ℝ) := by
            exact_mod_cast Nat.sub_le _ _
        _ ≤ x / m := Nat.floor_le (by positivity)
        _ ≤ x := div_le_self hx0.le (by
            have := UstarTypeI.one_le_of_mem_dyad hM0.le hm; exact_mod_cast this)
    refine intervalIntegral.integral_mono_on (by norm_num)
      (((Kx_cont hXpos).mul (cont_norm_sum _ _)).intervalIntegrable _ _)
      (((Kx_cont hx0).mul (cont_norm_sum _ _)).intervalIntegrable _ _) (fun ξ _ => ?_)
    exact mul_le_mul_of_nonneg_right (Kx_mono hXpos hXle ξ) (norm_nonneg _)
  -- sum over m, exchange with the integral
  have hcontm : ∀ m, Continuous (fun ξ : ℝ => Kx x ξ *
      ‖∑ n ∈ Ioc (2 ^ (ν₀ - 1)) (2 ^ (ν₀ + 2)), b n * g (m * n) * ee (n * ξ)‖) :=
    fun m => (Kx_cont hx0).mul (cont_norm_sum _ _)
  refine (sum_le_sum hper).trans ?_
  rw [← intervalIntegral.integral_finsetSum (fun m _ => (hcontm m).intervalIntegrable _ _)]
  have hX : 2 / π ≤ x := by
    have : 2 / π ≤ 1 := by rw [div_le_one hpi]; linarith
    linarith
  have hWc : ∀ ν m, Continuous (W ν m) := fun ν m => by
    simp only [hW]
    exact (continuous_multiset_sum _ (fun n _ => (continuous_const.mul
      (cont_ee.comp (continuous_const.mul continuous_id))).mul continuous_const)).norm
  calc ∫ ξ in (-1/2 : ℝ)..(1/2), ∑ m ∈ dyad M, Kx x ξ *
          ‖∑ n ∈ Ioc (2 ^ (ν₀ - 1)) (2 ^ (ν₀ + 2)), b n * g (m * n) * ee (n * ξ)‖
      ≤ ∫ ξ in (-1/2 : ℝ)..(1/2), Kx x ξ * (6 * V) := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          ((continuous_multiset_sum _ (fun m _ => hcontm m)).intervalIntegrable _ _)
          (((Kx_cont hx0).mul continuous_const).intervalIntegrable _ _) (fun ξ _ => ?_)
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (Kx_nonneg hx0 ξ)
        exact (sum_le_sum (fun m _ => hsplitN m ξ)).trans (hpoint ξ)
    _ = (∫ ξ in (-1/2 : ℝ)..(1/2), Kx x ξ) * (6 * V) := intervalIntegral.integral_mul_const _ _
    _ ≤ (2 / π * (1 + Real.log (2 * x))) * (6 * V) :=
        mul_le_mul_of_nonneg_right (integral_Kx_le hX) (by positivity)
    _ = 12 / π * (1 + Real.log (2 * x)) * V := by ring

/-- The "in particular" of Lemma 6.4′: `(II'_x)` holds with `U = (12/π)(1 + log 2x) V`. -/
theorem HypT2r_of_L3r (g : ℕ → ℂ) {x V : ℝ} (hx : (2 : ℝ) ^ (300 : ℕ) ≤ x) (hV : 0 ≤ V)
    (hL3 : HypL3r g x V) : HypT2r g x (12 / π * (1 + Real.log (2 * x)) * V) := by
  intro M hM1 hM2 a b ha hb
  refine le_trans ?_ (lemma3_r g hx hV hL3 hM1 hM2 b hb)
  refine (norm_sum_le _ _).trans (sum_le_sum (fun m _ => ?_))
  have e : ∑ n ∈ dyad (x / m), a m * b n * g (m * n) =
      a m * ∑ n ∈ dyad (x / m), b n * g (m * n) := by
    rw [mul_sum]; refine sum_congr rfl (fun n _ => by ring)
  rw [e, norm_mul]
  calc ‖a m‖ * _ ≤ 1 * ‖∑ n ∈ dyad (x / m), b n * g (m * n)‖ :=
        mul_le_mul_of_nonneg_right (ha m) (norm_nonneg _)
    _ = _ := one_mul _


end Lemma3r

/-! ## Part (a): Corollary 6.5 of MU26 for the pairs `0.255 ≤ μ/(μ+ν) ≤ 0.745` -/

section PartA

/-- **Proposition `prop:jtop-rebalance`(a)** (Corollary 6.5 of MU26 for the rebalanced pairs,
same `K_II`). Paper: D5, Proposition `prop:jtop-rebalance`(a). For every pair `PairOKr x μ ν`
(`0.255(μ+ν) ≤ μ ≤ 0.745(μ+ν)`, `log₂x - 2 ≤ μ+ν ≤ log₂x + 3`), with `g(k) = f(k) e(ϑk)` and
`|b_n| ≤ 1`:
`Σ_{2^{μ-1}<m≤2^μ} |Σ_{2^{ν-1}<n≤2^ν} b_n g(mn)|
   ≤ K_II C^{1/2} (μ*+ν*)^{3/4} 2^{μ*+ν* - γ(2⌊μ*/15⌋)/20}`,
`μ* = min(μ,ν)+1`, `ν* = max(μ,ν)+1`. It follows from `(H_II)` (Proposition 5.1 of MU26, the
exchange of `μ` and `ν` included) because condition (46) of MR15, `ν* ≤ 3μ*`, holds for these
pairs (`max ≤ 2.922 min`). Fully covered. -/
theorem cor65_r {KII : ℝ} (hII : HypHII KII) {C : ℝ} (hC : 1 ≤ C) {γ : ℝ → ℝ}
    (hγ : Monotone γ) {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) (hc : CarryConst C f)
    (hF : InF γ 10 f) (ϑ : ℝ) {x : ℝ} {μ ν : ℕ} (hpair : PairOKr x μ ν) (b : ℕ → ℂ)
    (hb : ∀ n, ‖b n‖ ≤ 1) :
    ∑ m ∈ Ioc (2 ^ (μ - 1)) (2 ^ μ),
        ‖∑ n ∈ Ioc (2 ^ (ν - 1)) (2 ^ ν), b n * (f (m * n) * ee (ϑ * ((m * n : ℕ) : ℝ)))‖ ≤
      KII * Real.sqrt C * ((μ + 1 + (ν + 1) : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
        (2 : ℝ) ^ (((μ + 1 + (ν + 1) : ℕ) : ℝ) - γ (2 * (((min μ ν + 1) / 15 : ℕ) : ℝ)) / 20) := by
  obtain ⟨hμ1, hν1, hr1, hr2, hs1, hs2⟩ := hpair
  obtain ⟨a, ha, he⟩ := phase (Ioc (2 ^ (μ - 1)) (2 ^ μ)) (fun _ => 1) (fun _ => zero_le_one)
    (fun _ => le_rfl) (fun m => ∑ n ∈ Ioc (2 ^ (ν - 1)) (2 ^ ν), b n * (f (m * n) * ee (ϑ * ((m * n : ℕ) : ℝ))))
  simp only [one_mul] at he
  rw [he]
  have hμR : (1 : ℝ) ≤ μ := by exact_mod_cast hμ1
  have hνR : (1 : ℝ) ≤ ν := by exact_mod_cast hν1
  rcases le_total μ ν with hle | hle
  · have h := hII C hC γ hγ f hf hc hF ((2 : ℝ) ^ μ) ((2 : ℝ) ^ ν) (one_le_pow₀ (by norm_num))
      (pow_le_pow_right₀ (by norm_num) hle)
      (by rw [Mexp_two_pow, Mexp_two_pow]; push_cast; linarith)
      (by rw [Mexp_two_pow, Mexp_two_pow]; omega)
      (by rw [Mexp_two_pow, Mexp_two_pow]; push_cast; linarith) a b ha hb ϑ
    rw [Mexp_two_pow, Mexp_two_pow, dyad_two_pow hμ1, dyad_two_pow hν1] at h
    rw [min_eq_left hle]
    refine le_trans (le_of_eq ?_) h
    congr 1; refine sum_congr rfl (fun m _ => ?_)
    rw [mul_sum]; refine sum_congr rfl (fun n _ => ?_); ring
  · have h := hII C hC γ hγ f hf hc hF ((2 : ℝ) ^ ν) ((2 : ℝ) ^ μ) (one_le_pow₀ (by norm_num))
      (pow_le_pow_right₀ (by norm_num) hle)
      (by rw [Mexp_two_pow, Mexp_two_pow]; push_cast; linarith)
      (by rw [Mexp_two_pow, Mexp_two_pow]; omega)
      (by rw [Mexp_two_pow, Mexp_two_pow]; push_cast; linarith) b a hb ha ϑ
    rw [Mexp_two_pow, Mexp_two_pow, dyad_two_pow hμ1, dyad_two_pow hν1] at h
    rw [min_eq_right hle, show μ + 1 + (ν + 1) = ν + 1 + (μ + 1) by ring]
    refine le_trans (le_of_eq ?_) h
    rw [sum_comm]
    congr 1; refine sum_congr rfl (fun m _ => ?_)
    rw [mul_sum]; refine sum_congr rfl (fun n _ => ?_)
    rw [mul_comm n m]; ring

/-- `UstarBlock.typeII_num` with `0.255` in place of `0.26`. -/
theorem typeII_num_r {KII C : ℝ} (hKII : 0 ≤ KII) (hC : 0 ≤ C) {γ : ℝ → ℝ} (hγ : Monotone γ)
    {x : ℝ} (hx0 : 0 < x) (hL2 : 0 ≤ Real.logb 2 x) {μ ν p : ℕ}
    (hp : 0.255 * ((μ : ℝ) + ν) ≤ p) (h1 : Real.logb 2 x - 2 ≤ (μ : ℝ) + ν)
    (h2 : (μ : ℝ) + ν ≤ Real.logb 2 x + 3) :
    KII * Real.sqrt C * ((μ + 1 + (ν + 1) : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
        (2 : ℝ) ^ (((μ + 1 + (ν + 1) : ℕ) : ℝ) - γ (2 * (((p + 1) / 15 : ℕ) : ℝ)) / 20) ≤
      32 * KII * Real.sqrt C * (Real.logb 2 x + 5) ^ (3 / 4 : ℝ) * x * decay0 γ x := by
  set L2 := Real.logb 2 x
  have hs : ((μ + 1 + (ν + 1) : ℕ) : ℝ) = (μ : ℝ) + ν + 2 := by push_cast; ring
  rw [hs]
  have hpow1 : ((μ : ℝ) + ν + 2) ^ (3 / 4 : ℝ) ≤ (L2 + 5) ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hfl : ⌊L2 / 60⌋₊ ≤ (p + 1) / 15 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have h3 := Nat.floor_le (show 0 ≤ L2 / 60 by positivity)
    have : ((⌊L2 / 60⌋₊ * 15 : ℕ) : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast this
  have hexp : (2 : ℝ) ^ ((μ : ℝ) + ν + 2 - γ (2 * (((p + 1) / 15 : ℕ) : ℝ)) / 20) ≤
      32 * x * decay0 γ x := by
    unfold decay0
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num)]
    have e : (2 : ℝ) ^ ((μ : ℝ) + ν + 2) ≤ 32 * x := by
      calc (2 : ℝ) ^ ((μ : ℝ) + ν + 2) ≤ (2 : ℝ) ^ (L2 + 5) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 32 * x := by
            rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx0]
            norm_num; ring
    have hγ0 : γ (2 * (⌊L2 / 60⌋₊ : ℝ)) ≤ γ (2 * (((p + 1) / 15 : ℕ) : ℝ)) := by
      apply hγ; have : (⌊L2 / 60⌋₊ : ℝ) ≤ (((p + 1) / 15 : ℕ) : ℝ) := by exact_mod_cast hfl
      linarith
    have e2 : (2 : ℝ) ^ (-(γ (2 * (((p + 1) / 15 : ℕ) : ℝ)) / 20)) ≤
        (2 : ℝ) ^ (-(γ (2 * (⌊L2 / 60⌋₊ : ℝ)) / 20)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc _ ≤ 32 * x * (2 : ℝ) ^ (-(γ (2 * (⌊L2 / 60⌋₊ : ℝ)) / 20)) :=
          mul_le_mul e e2 (by positivity) (by positivity)
      _ = _ := by rw [mul_assoc]
  calc KII * Real.sqrt C * ((μ : ℝ) + ν + 2) ^ (3 / 4 : ℝ) *
        (2 : ℝ) ^ ((μ : ℝ) + ν + 2 - γ (2 * (((p + 1) / 15 : ℕ) : ℝ)) / 20)
      ≤ KII * Real.sqrt C * (L2 + 5) ^ (3 / 4 : ℝ) * (32 * x * decay0 γ x) := by
        have : 0 ≤ KII * Real.sqrt C := by positivity
        gcongr
    _ = _ := by ring

/-- Part (a) in the form Lemma 6.4′ uses: for `g(k) = f(k) e(ϑk)`, `(P5:L3-hyp)` holds for the
pairs `PairOKr` with `V = 32 K_II C^{1/2} (log₂x + 5)^{3/4} x 2^{-γ₀(x)/20}` (the copy of
`UstarBlock.typeII_L3`). Fully covered. -/
theorem typeII_L3r {KII : ℝ} (hII : HypHII KII) {C : ℝ} (hC : 1 ≤ C) {γ : ℝ → ℝ}
    (hγ : Monotone γ) {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) (hc : CarryConst C f)
    (hF : InF γ 10 f) (ϑ : ℝ) {x : ℝ} (hx1 : 1 ≤ x) :
    HypL3r (fun k => f k * ee (ϑ * k)) x
      (32 * KII * Real.sqrt C * (Real.logb 2 x + 5) ^ (3 / 4 : ℝ) * x * decay0 γ x) := by
  intro μ ν hpair b hb
  have h := cor65_r hII hC hγ hf hc hF ϑ hpair b hb
  obtain ⟨hμ1, hν1, hr1, hr2, hs1, hs2⟩ := hpair
  have hx0 : 0 < x := by linarith
  have hL2 : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hx1
  have hKII := KII_nonneg hII hC hγ hf hc hF
  have hp : 0.255 * ((μ : ℝ) + ν) ≤ ((min μ ν : ℕ) : ℝ) := by
    rcases le_total μ ν with hle | hle
    · rw [min_eq_left hle]; exact hr1
    · rw [min_eq_right hle]; linarith
  exact h.trans (typeII_num_r hKII (by linarith) hγ hx0 hL2 hp hs1 hs2)

end PartA

/-! ## Part (b): Proposition 6.7 of MU26 for `x ≥ 2^{300}` with Lemmas 6.1′ and 6.4′ -/

section PartB

/-- Type I: `(I_x)` of MU26 (range `M ≤ x^{0.3}`) implies `(I'_x)` (range `M ≤ x^{0.265}`). -/
theorem HypT1r_of_HypT1 {g : ℕ → ℂ} {x U : ℝ} (hx1 : 1 ≤ x) (h : HypT1 g x U) : HypT1r g x U :=
  fun M h1 h2 t ht => h M h1 (h2.trans (rpow_le_of_le hx1 (by norm_num))) t ht

theorem HypT2r_mono {g : ℕ → ℂ} {x U U' : ℝ} (h : HypT2r g x U) (hU : U ≤ U') :
    HypT2r g x U' :=
  fun M h1 h2 a b ha hb => (h M h1 h2 a b ha hb).trans hU

/-- The type II factor: `(12/π)(1 + log 2x) · 32 (log₂x+5)^{3/4} ≤ 43.25 (log x)²` for
`x ≥ 2^{300}`. (At `x = 2^{300}` the left side is `43.2495… (log x)²`.) -/
theorem typeII_factor_r {x : ℝ} (hx : (2 : ℝ) ^ (300 : ℕ) ≤ x) :
    12 / π * (1 + Real.log (2 * x)) * (32 * (Real.logb 2 x + 5) ^ (3 / 4 : ℝ)) ≤
      43.25 * Real.log x ^ 2 := by
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hpi := Real.pi_gt_d6
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  set L := Real.log x with hLdef
  have hL : 300 * Real.log 2 ≤ L := by
    have := Real.log_le_log (by positivity) hx
    rwa [Real.log_pow] at this
  clear hx
  have hL0 : 207.944154 ≤ L := by nlinarith
  have hL2 : Real.logb 2 x = L / Real.log 2 := rfl
  have hk : 1 + Real.log (2 * x) = 1 + Real.log 2 + L := by
    rw [Real.log_mul (by norm_num) hx0.ne']; ring
  set P : ℝ := 384 / π * (1 + Real.log (2 * x)) with hP
  have hP0 : 0 ≤ P := by rw [hP, hk]; have := Real.pi_pos; positivity
  have hPle : P ≤ (122.23103 * 1.0081424) * L := by
    rw [hP, hk]
    have h1 : 384 / π ≤ 122.23103 := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have h2 : 1 + Real.log 2 + L ≤ 1.0081424 * L := by nlinarith
    calc 384 / π * (1 + Real.log 2 + L) ≤ 122.23103 * (1.0081424 * L) :=
          mul_le_mul h1 h2 (by nlinarith) (by norm_num)
      _ = (122.23103 * 1.0081424) * L := by ring
  have hlp : 0 < Real.log 2 := by linarith
  have hs0 : 0 ≤ Real.logb 2 x + 5 := by rw [hL2]; positivity
  have hsle : Real.logb 2 x + 5 ≤ (1.4426951 + 0.024045) * L := by
    rw [hL2, div_add' _ _ _ (by linarith), div_le_iff₀ (by linarith)]
    have : 1 ≤ 1.4426951 * Real.log 2 := by nlinarith
    have : 5 * Real.log 2 ≤ 0.024045 * L * Real.log 2 := by nlinarith
    nlinarith
  set y := (Real.logb 2 x + 5) ^ (3 / 4 : ℝ) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy4 : y ^ 4 = (Real.logb 2 x + 5) ^ 3 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hs0]; norm_num
  have eA : 12 / π * (1 + Real.log (2 * x)) * (32 * y) = P * y := by rw [hP]; ring
  rw [eA]
  have hA0 : 0 ≤ P * y := mul_nonneg hP0 hy0
  rw [← pow_le_pow_iff_left₀ hA0 (by positivity) (by norm_num : (4 : ℕ) ≠ 0)]
  rw [mul_pow, hy4]
  calc P ^ 4 * (Real.logb 2 x + 5) ^ 3 ≤ ((122.23103 * 1.0081424) * L) ^ 4 *
        ((1.4426951 + 0.024045) * L) ^ 3 :=
        mul_le_mul (pow_le_pow_left₀ hP0 hPle 4) (pow_le_pow_left₀ hs0 hsle 3) (by positivity)
          (by positivity)
    _ = ((122.23103 * 1.0081424) ^ 4 * (1.4426951 + 0.024045) ^ 3) * L ^ 7 := by ring
    _ ≤ (43.25 ^ 4 * 207.944154) * L ^ 7 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity); norm_num
    _ ≤ (43.25 ^ 4 * L) * L ^ 7 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity); nlinarith
    _ = (43.25 * L ^ 2) ^ 4 := by ring

/-- The type I factor: `max(3, 4K_I) (log₂x + 2)² ≤ max(6.33, 8.44K_I) (log x)²` for
`x ≥ 2^{300}`. -/
theorem typeI_factor_r {x KI : ℝ} (hx : (2 : ℝ) ^ (300 : ℕ) ≤ x) :
    max 3 (4 * KI) * (Real.logb 2 x + 2) ^ 2 ≤ max 6.33 (8.44 * KI) * Real.log x ^ 2 := by
  have hl2 := Real.log_two_gt_d9
  set L := Real.log x with hLdef
  have hL : 300 * Real.log 2 ≤ L := by
    have := Real.log_le_log (by positivity) hx
    rwa [Real.log_pow] at this
  clear hx
  have hL0 : 207.944154 ≤ L := by nlinarith
  have hL2 : Real.logb 2 x = L / Real.log 2 := rfl
  have hlp : 0 < Real.log 2 := by linarith
  have h0 : 0 ≤ Real.logb 2 x + 2 := by rw [hL2]; positivity
  have h1 : Real.logb 2 x + 2 ≤ 1.4524 * L := by
    rw [hL2, div_add' _ _ _ (by linarith), div_le_iff₀ (by linarith)]; nlinarith
  have h2 : (Real.logb 2 x + 2) ^ 2 ≤ 2.1095 * L ^ 2 := by
    calc (Real.logb 2 x + 2) ^ 2 ≤ (1.4524 * L) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ ≤ 2.1095 * L ^ 2 := by nlinarith
  have hm0 : 0 ≤ max 3 (4 * KI) := le_trans (by norm_num) (le_max_left _ _)
  calc max 3 (4 * KI) * (Real.logb 2 x + 2) ^ 2 ≤ max 3 (4 * KI) * (2.1095 * L ^ 2) :=
        mul_le_mul_of_nonneg_left h2 hm0
    _ = (2.1095 * max 3 (4 * KI)) * L ^ 2 := by ring
    _ ≤ max 6.33 (8.44 * KI) * L ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rcases le_total 3 (4 * KI) with h | h
        · rw [max_eq_right h]
          have := le_max_right (6.33 : ℝ) (8.44 * KI); nlinarith
        · rw [max_eq_left h]
          have := le_max_left (6.33 : ℝ) (8.44 * KI); nlinarith

/-- `K' = 1.889 max(6.33, 8.44 K_I, 43.25 K_II)` (Proposition `prop:jtop-rebalance`(b)). -/
noncomputable def Kblk_r (KI KII : ℝ) : ℝ := 1.889 * max 6.33 (max (8.44 * KI) (43.25 * KII))

theorem Kblk_r_ge (KI KII : ℝ) : 11.95 ≤ Kblk_r KI KII := by
  unfold Kblk_r; have := le_max_left (6.33 : ℝ) (max (8.44 * KI) (43.25 * KII)); linarith

/-- Proposition 6.7 of MU26 (uniform block bound) for `x ≥ 2^{300}`, as a Prop. -/
def HypBlock_r (Kb : ℝ) : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∀ γ : ℝ → ℝ, Monotone γ → ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ = 1) → CarryConst C f →
    InF γ 10 f → ∀ x : ℝ, (2 : ℝ) ^ (300 : ℕ) ≤ x → ∀ ϑ : ℝ,
      ‖blockSum f x ϑ‖ ≤ Kb * Real.sqrt C * Real.log x ^ 4 * x * decay0 γ x

/-- **Proposition `prop:jtop-rebalance`(b)** from the interfaces: `(H_I)` and `(H_II)` give
Proposition 6.7 of MU26 for `x ≥ 2^{300}` with Lemmas 6.1′ and 6.4′ and the constant
`K' = 1.889 max(6.33, 8.44K_I, 43.25K_II)`. Paper: D5, Proposition `prop:jtop-rebalance`(b);
the copy of `UstarBlock.blockFromInterfaces` with `lemma1_r`, `lemma1_const_r`, `HypT2r_of_L3r`,
`typeII_L3r` and the factors `typeI_factor_r`, `typeII_factor_r`. Fully covered, for every
`K_I`, `K_II`. -/
theorem blockFromInterfaces_r (KI KII : ℝ) (hI : HypHI KI) (hII : HypHII KII) :
    HypBlock_r (Kblk_r KI KII) := by
  intro C hC γ hγ f hf hc hF x hx ϑ
  have hx1 : 1 ≤ x := le_trans (one_le_pow₀ (by norm_num)) hx
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
  have hx10 : (2 : ℝ) ^ (10 : ℕ) ≤ x := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hx
  have hKI := KI_nonneg hI hC hγ hf hc hF
  have hKII := KII_nonneg hII hC hγ hf hc hF
  have hsC : 0 ≤ Real.sqrt C := Real.sqrt_nonneg C
  have hD : 0 < decay0 γ x := by unfold decay0; positivity
  have hL2 : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hx1
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx1
  set g : ℕ → ℂ := fun k => f k * ee (ϑ * k) with hg
  set UI := max 3 (4 * KI) * Real.sqrt C * (Real.logb 2 x + 2) ^ 2 * x * decay0 γ x with hUI
  set V := 32 * KII * Real.sqrt C * (Real.logb 2 x + 5) ^ (3 / 4 : ℝ) * x * decay0 γ x with hVdef
  set UII := 12 / π * (1 + Real.log (2 * x)) * V with hUII
  have hV : 0 ≤ V := by rw [hVdef]; positivity
  have hpi := Real.pi_pos
  have hlog2x : 0 ≤ 1 + Real.log (2 * x) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * x by clear hx; linarith); linarith
  have hUII0 : 0 ≤ UII := by rw [hUII]; positivity
  set U := max UI UII with hU
  have hU0 : 0 ≤ U := le_trans hUII0 (le_max_right _ _)
  have hT1 : HypT1r g x U :=
    HypT1r_of_HypT1 hx1 (HypT1_mono (typeI_T1 hI hC hγ hf hc hF ϑ hx10) (le_max_left _ _))
  have hT2 : HypT2r g x U :=
    HypT2r_mono (HypT2r_of_L3r g hx hV (typeII_L3r hII hC hγ hf hc hF ϑ hx1)) (le_max_right _ _)
  have hmain := lemma1_r g hx10 hU0 hT1 hT2
  have hbs : blockSum f x ϑ = ∑ n ∈ dyad x, (Λ n : ℂ) * g n := by
    unfold blockSum dyad; refine sum_congr rfl (fun n _ => ?_); simp only [hg]; ring
  rw [hbs]
  set Km := max 6.33 (max (8.44 * KI) (43.25 * KII)) with hKm
  have hUle : U ≤ Km * Real.sqrt C * Real.log x ^ 2 * x * decay0 γ x := by
    apply max_le
    · have h := typeI_factor_r (KI := KI) hx
      have hle : max 6.33 (8.44 * KI) ≤ Km := max_le (le_max_left _ _)
        ((le_max_left _ _).trans (le_max_right _ _))
      calc UI = (max 3 (4 * KI) * (Real.logb 2 x + 2) ^ 2) * (Real.sqrt C * x * decay0 γ x) := by
            rw [hUI]; ring
        _ ≤ (max 6.33 (8.44 * KI) * Real.log x ^ 2) * (Real.sqrt C * x * decay0 γ x) :=
            mul_le_mul_of_nonneg_right h (by positivity)
        _ ≤ (Km * Real.log x ^ 2) * (Real.sqrt C * x * decay0 γ x) := by gcongr
        _ = _ := by ring
    · have h := typeII_factor_r hx
      have hle : 43.25 * KII ≤ Km := (le_max_right _ _).trans (le_max_right _ _)
      calc UII = (12 / π * (1 + Real.log (2 * x)) * (32 * (Real.logb 2 x + 5) ^ (3 / 4 : ℝ))) *
              (KII * Real.sqrt C * x * decay0 γ x) := by rw [hUII, hVdef]; ring
        _ ≤ (43.25 * Real.log x ^ 2) * (KII * Real.sqrt C * x * decay0 γ x) :=
            mul_le_mul_of_nonneg_right h (by positivity)
        _ = (43.25 * KII) * Real.log x ^ 2 * (Real.sqrt C * x * decay0 γ x) := by ring
        _ ≤ Km * Real.log x ^ 2 * (Real.sqrt C * x * decay0 γ x) := by gcongr
        _ = _ := by ring
  have hc2 := lemma1_const_r hx
  calc _ ≤ (1.29 * Real.logb 2 x + 5.8) * Real.log x * U := hmain
    _ ≤ 1.889 * Real.log x ^ 2 * U := mul_le_mul_of_nonneg_right hc2 hU0
    _ ≤ 1.889 * Real.log x ^ 2 * (Km * Real.sqrt C * Real.log x ^ 2 * x * decay0 γ x) :=
        mul_le_mul_of_nonneg_left hUle (by positivity)
    _ = Kblk_r KI KII * Real.sqrt C * Real.log x ^ 4 * x * decay0 γ x := by
        rw [Kblk_r, hKm]; ring

/-- `K' < 1221` with `K_I = 15` and `K_II = UstarTypeII.KII < 14.938`
(in fact `K' < 1.889 · 43.25 · 14.938 < 1220.43`). -/
theorem Kr_lt : Kblk_r 15 UstarTypeII.KII < 1220.43 := by
  have h := UstarTypeII.KII_lt
  unfold Kblk_r
  have h1 : max (8.44 * (15 : ℝ)) (43.25 * UstarTypeII.KII) < 646.069 :=
    max_lt (by norm_num) (by linarith)
  have h2 : max (6.33 : ℝ) (max (8.44 * 15) (43.25 * UstarTypeII.KII)) < 646.069 :=
    max_lt (by norm_num) h1
  linarith

/-- **Proposition `prop:jtop-rebalance`(b)**, unconditional: Proposition 6.7 of MU26 holds for
`x ≥ 2^{300}` with Lemmas 6.1′ and 6.4′ and `K' = Kblk_r 15 K_II < 1221` (`Kr_lt`), with
`K_I = 15` (`UstarBlock.HypHI_15`) and `K_II < 14.938` (`UstarTypeII.hypHII`). -/
theorem propBlock_r : HypBlock_r (Kblk_r 15 UstarTypeII.KII) :=
  blockFromInterfaces_r 15 UstarTypeII.KII HypHI_15 UstarTypeII.hypHII

end PartB

/-! ## Part (c): the summation of MU26 §6.8 from `2^{400}` -/

section PartC

/-- Small `x`: `2 ≤ x < 2^{400}` gives `decay γ x ≥ 1/2` (`⌊log₂x/80⌋ ≤ 4`, so
`γ(2⌊log₂x/80⌋) ≤ γ(8) ≤ 4` by (26) of MR15, i.e. `gamma_two_mul_le`). -/
theorem decay_ge_half_r {γ : ℝ → ℝ} (hγ : Monotone γ) {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1)
    (hF : InF γ 10 f) {x : ℝ} (hx : 2 ≤ x) (hl : Real.logb 2 x < 400) :
    1 / 2 ≤ decay γ x := by
  unfold decay
  have hl0 : 0 ≤ Real.logb 2 x := Real.logb_nonneg one_lt_two (by linarith)
  have hfl : ⌊Real.logb 2 x / 80⌋₊ ≤ 4 := by
    have : ⌊Real.logb 2 x / 80⌋₊ < 5 := (Nat.floor_lt (by positivity)).2 (by push_cast; linarith)
    omega
  have hfl' : (⌊Real.logb 2 x / 80⌋₊ : ℝ) ≤ 4 := by exact_mod_cast hfl
  have hg : γ (2 * (⌊Real.logb 2 x / 80⌋₊ : ℝ)) ≤ 4 := by
    have h1 := hγ (show 2 * (⌊Real.logb 2 x / 80⌋₊ : ℝ) ≤ 2 * ((4 : ℕ) : ℝ) by push_cast; linarith)
    have h2 := gamma_two_mul_le hf hF 4
    norm_num at h1 h2
    linarith
  calc (1 : ℝ) / 2 = (2 : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- **Proposition `prop:jtop-rebalance`(c), the summation.** The copy of
`UstarPrimes.ThmUstarK_of_block` with the block bound for `x ≥ 2^{300}` (`HypBlock_r`): if it
holds with `K_blk ≥ 3`, Theorem U* holds with `K* = 2 K_blk + 1`. Covered: the trivial range
`2 ≤ x < 2^{400}` (via `ψ(x) ≤ x log x` in place of the paper's `ψ(x) ≤ 1.04x`, and
`decay ≥ 1/2`), the dyadic blocks `x/2^k ≥ x^{3/4} ≥ 2^{300}`, and the tail `ψ(x^{3/4})`. -/
theorem ThmUstarK_of_block_r {Kb : ℝ} (hKb : 3 ≤ Kb) (hB : HypBlock_r Kb) :
    ThmUstarK (2 * Kb + 1) := by
  intro C hC γ hγ f hf hc hF x hx ϑ
  have hx0 : 0 < x := by linarith
  have hL0 := log_nonneg_of_two_le hx
  have hsC : 1 ≤ Real.sqrt C := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hC
  have hdec := decay_pos γ x
  have hG : ∀ u, ‖f u * ee (ϑ * u)‖ = 1 := fun u => by rw [norm_mul, hf, norm_ee, one_mul]
  have hps : ∀ y : ℝ, ∑ u ∈ Icc 1 ⌊y⌋₊, (Λ u : ℂ) * f u * ee (ϑ * u) =
      ∑ u ∈ Icc 1 ⌊y⌋₊, (Λ u : ℂ) * (f u * ee (ϑ * u)) := fun y =>
    sum_congr rfl (fun u _ => mul_assoc _ _ _)
  rcases lt_or_ge (Real.logb 2 x) 400 with hsmall | hlarge
  · -- small x
    have htriv : ‖primeSum f x ϑ‖ ≤ x * Real.log x := by
      unfold primeSum; rw [hps]; exact trivial_sum_le (by linarith) _ hG
    have hd := decay_ge_half_r hγ hf hF hx hsmall
    clear hsmall
    have hlog2 : 0.6931 ≤ Real.log x :=
      (Real.log_two_gt_d9.le.trans' (by norm_num)).trans (Real.log_le_log (by norm_num) hx)
    have hL3 : 0.3329 ≤ Real.log x ^ 3 := by
      calc (0.3329 : ℝ) ≤ 0.6931 ^ 3 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hlog2 3
    have hK : 1 ≤ (2 * Kb + 1) * Real.sqrt C * Real.log x ^ 3 * decay γ x := by
      have e1 : 7 ≤ (2 * Kb + 1) * Real.sqrt C := by nlinarith
      have e2 : 7 * 0.3329 ≤ (2 * Kb + 1) * Real.sqrt C * Real.log x ^ 3 := by nlinarith
      nlinarith
    calc ‖primeSum f x ϑ‖ ≤ x * Real.log x := htriv
      _ ≤ x * Real.log x * ((2 * Kb + 1) * Real.sqrt C * Real.log x ^ 3 * decay γ x) := by
          have : 0 ≤ x * Real.log x := by positivity
          nlinarith
      _ = (2 * Kb + 1) * Real.sqrt C * Real.log x ^ 4 * x * decay γ x := by ring
  · -- large x
    set ℓ := Real.logb 2 x with hℓ
    have hℓ100 : 400 ≤ ℓ := hlarge
    have hx3 : 3 ≤ x := by
      have h1 : x = (2 : ℝ) ^ ℓ := (Real.rpow_logb (by norm_num) (by norm_num) hx0).symm
      have h2 : (2 : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ ℓ :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h3 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      linarith
    set Kn := ⌊ℓ / 4⌋₊ with hKn
    have hKn1 : (Kn : ℝ) ≤ ℓ / 4 := Nat.floor_le (by linarith)
    have hKn2 : ℓ / 4 < Kn + 1 := Nat.lt_floor_add_one _
    set a : ℕ → ℕ := fun k => ⌊x / 2 ^ k⌋₊ with ha
    have ha_anti : ∀ i j, i ≤ j → a j ≤ a i := by
      intro i j hij
      apply Nat.floor_mono
      apply div_le_div_of_nonneg_left hx0.le (by positivity)
      exact pow_le_pow_right₀ (by norm_num) hij
    have ha0 : a 0 = ⌊x⌋₊ := by simp [ha]
    -- decomposition
    have hdecomp : primeSum f x ϑ =
        ∑ k ∈ range (Kn + 1), blockSum f (x / 2 ^ k) ϑ +
          ∑ u ∈ Icc 1 ⌊x / 2 ^ (Kn + 1)⌋₊, (Λ u : ℂ) * f u * ee (ϑ * u) := by
      unfold primeSum blockSum
      rw [← ha0, Icc_one_eq_Ioc_zero, Icc_one_eq_Ioc_zero,
        ← sum_Ioc_consecutive _ (Nat.zero_le (a (Kn + 1))) (ha_anti 0 (Kn + 1) (Nat.zero_le _)),
        sum_Ioc_telescope _ a ha_anti, add_comm]
      congr 1
      refine sum_congr rfl (fun k _ => ?_)
      simp only [ha]
      rw [div_div, ← pow_succ]
    rw [hdecomp]
    -- block bounds
    have hblk : ∀ k ∈ range (Kn + 1), ‖blockSum f (x / 2 ^ k) ϑ‖ ≤
        Kb * Real.sqrt C * Real.log x ^ 4 * decay γ x * (x * (1 / 2) ^ k) := by
      intro k hk
      have hk' : (k : ℝ) ≤ ℓ / 4 := by
        have : k ≤ Kn := Nat.lt_succ_iff.1 (mem_range.1 hk)
        exact (Nat.cast_le.2 this).trans hKn1
      have hxk := div_two_pow_eq hx0 k
      have hxk0 : 0 < x / 2 ^ k := by positivity
      have h75 : (2 : ℝ) ^ (300 : ℕ) ≤ x / 2 ^ k := by
        rw [hxk, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
      have hb := hB C hC γ hγ f hf hc hF (x / 2 ^ k) h75 ϑ
      have hlogk : Real.log (x / 2 ^ k) ≤ Real.log x :=
        Real.log_le_log hxk0 (div_le_self hx0.le (one_le_pow₀ (by norm_num)))
      have hlogk0 : 0 ≤ Real.log (x / 2 ^ k) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ 2 ^ (300 : ℕ) := one_le_pow₀ (by norm_num)
        exact this.trans h75)
      have hdk : decay0 γ (x / 2 ^ k) ≤ decay γ x := by
        unfold decay0 decay
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hlb : Real.logb 2 (x / 2 ^ k) = ℓ - k := by rw [hxk, Real.logb_rpow (by norm_num) (by norm_num)]
        have hfl : ⌊ℓ / 80⌋₊ ≤ ⌊Real.logb 2 (x / 2 ^ k) / 60⌋₊ := by
          apply Nat.floor_mono; rw [hlb]; linarith
        have := hγ (show 2 * (⌊ℓ / 80⌋₊ : ℝ) ≤ 2 * (⌊Real.logb 2 (x / 2 ^ k) / 60⌋₊ : ℝ) by
          have : (⌊ℓ / 80⌋₊ : ℝ) ≤ ⌊Real.logb 2 (x / 2 ^ k) / 60⌋₊ := by exact_mod_cast hfl
          linarith)
        linarith
      have hd0 : 0 ≤ decay0 γ (x / 2 ^ k) := by unfold decay0; positivity
      calc ‖blockSum f (x / 2 ^ k) ϑ‖
          ≤ Kb * Real.sqrt C * Real.log (x / 2 ^ k) ^ 4 * (x / 2 ^ k) * decay0 γ (x / 2 ^ k) := hb
        _ ≤ Kb * Real.sqrt C * Real.log x ^ 4 * (x / 2 ^ k) * decay γ x := by
            have hKC : 0 ≤ Kb * Real.sqrt C := by positivity
            have h4 : Real.log (x / 2 ^ k) ^ 4 ≤ Real.log x ^ 4 := pow_le_pow_left₀ hlogk0 hlogk 4
            have e1 : Kb * Real.sqrt C * Real.log (x / 2 ^ k) ^ 4 ≤ Kb * Real.sqrt C * Real.log x ^ 4 :=
              mul_le_mul_of_nonneg_left h4 hKC
            have e2 := mul_le_mul_of_nonneg_right e1 hxk0.le
            exact mul_le_mul e2 hdk hd0 (by positivity)
        _ = Kb * Real.sqrt C * Real.log x ^ 4 * decay γ x * (x * (1 / 2) ^ k) := by
            rw [one_div, inv_pow]; ring
    have hblocks : ‖∑ k ∈ range (Kn + 1), blockSum f (x / 2 ^ k) ϑ‖ ≤
        2 * Kb * Real.sqrt C * Real.log x ^ 4 * x * decay γ x := by
      refine (norm_sum_le _ _).trans ((sum_le_sum hblk).trans ?_)
      rw [← mul_sum, ← mul_sum]
      have hs := sum_geometric_two_le (Kn + 1)
      have hP : 0 ≤ Kb * Real.sqrt C * Real.log x ^ 4 * decay γ x := by positivity
      calc Kb * Real.sqrt C * Real.log x ^ 4 * decay γ x * (x * ∑ i ∈ range (Kn + 1), (1 / 2 : ℝ) ^ i)
          ≤ Kb * Real.sqrt C * Real.log x ^ 4 * decay γ x * (x * 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hx0.le) hP
        _ = 2 * Kb * Real.sqrt C * Real.log x ^ 4 * x * decay γ x := by ring
    -- tail
    have htail : ‖∑ u ∈ Icc 1 ⌊x / 2 ^ (Kn + 1)⌋₊, (Λ u : ℂ) * f u * ee (ϑ * u)‖ ≤
        Real.sqrt C * Real.log x ^ 4 * x * decay γ x := by
      set y := x / 2 ^ (Kn + 1) with hy
      have hy2 := div_two_pow_eq hx0 (Kn + 1)
      rw [← hy] at hy2
      have hy1 : 1 ≤ y := by
        rw [hy2]; apply Real.one_le_rpow (by norm_num); push_cast; linarith
      have hyx : y ≤ x := div_le_self hx0.le (one_le_pow₀ (by norm_num))
      rw [hps]
      refine (trivial_sum_le hy1 _ hG).trans ?_
      have hlogy : Real.log y ≤ Real.log x := Real.log_le_log (by linarith) hyx
      have hyd : y ≤ x * decay γ x := by
        have hg := gamma_two_mul_le hf hF ⌊ℓ / 80⌋₊
        have hfl : (⌊ℓ / 80⌋₊ : ℝ) ≤ ℓ / 80 := Nat.floor_le (by linarith)
        have : x * decay γ x = (2 : ℝ) ^ (ℓ + -(γ (2 * (⌊ℓ / 80⌋₊ : ℝ)) / 20)) := by
          unfold decay
          rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx0]
        rw [this, hy2]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast; linarith
      have hL1 : 1 ≤ Real.log x := by
        have : Real.exp 1 ≤ x := by
          have h3 : Real.exp 1 < 3 := by
            have := Real.exp_one_lt_d9; linarith
          linarith
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
      have hL4 : Real.log x ≤ Real.sqrt C * Real.log x ^ 4 := by
        have : Real.log x ≤ Real.log x ^ 4 := by
          calc Real.log x = Real.log x ^ 1 := (pow_one _).symm
            _ ≤ Real.log x ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
        exact this.trans (le_mul_of_one_le_left (by positivity) hsC)
      have hy0 : 0 ≤ y := by linarith
      calc y * Real.log y ≤ y * Real.log x := mul_le_mul_of_nonneg_left hlogy hy0
        _ ≤ (x * decay γ x) * (Real.sqrt C * Real.log x ^ 4) :=
            mul_le_mul hyd hL4 hL0 (by positivity)
        _ = Real.sqrt C * Real.log x ^ 4 * x * decay γ x := by ring
    calc ‖∑ k ∈ range (Kn + 1), blockSum f (x / 2 ^ k) ϑ +
          ∑ u ∈ Icc 1 ⌊x / 2 ^ (Kn + 1)⌋₊, (Λ u : ℂ) * f u * ee (ϑ * u)‖
        ≤ _ := norm_add_le _ _
      _ ≤ 2 * Kb * Real.sqrt C * Real.log x ^ 4 * x * decay γ x +
          Real.sqrt C * Real.log x ^ 4 * x * decay γ x := add_le_add hblocks htail
      _ = (2 * Kb + 1) * Real.sqrt C * Real.log x ^ 4 * x * decay γ x := by ring

/-- **Proposition `prop:jtop-rebalance`(c)**: Theorem U* with Lemmas 6.1′ and 6.4′, with
`K* = 2K' + 1`, `K' = Kblk_r 15 K_II`. Paper: D5, Proposition `prop:jtop-rebalance`(c).
Unconditional (no `Prop` hypothesis). -/
theorem thmUstarK_r : ThmUstarK (2 * Kblk_r 15 UstarTypeII.KII + 1) :=
  ThmUstarK_of_block_r (by have := Kblk_r_ge 15 UstarTypeII.KII; linarith) propBlock_r

/-- **Proposition `prop:jtop-rebalance`(c)**, with the paper's constant: `K* < 2442`. -/
theorem thmUstar_r : ThmUstarK 2442 :=
  ThmUstarK_mono (by have := Kr_lt; linarith) thmUstarK_r

end PartC

/-! ## Summary: the three parts of Proposition `prop:jtop-rebalance` -/

/-- **Proposition `prop:jtop-rebalance`** (D5, Section `sec:top`), parts (a)–(c) together.
(a) Corollary 6.5 of MU26 holds for the pairs `0.255 ≤ μ/(μ+ν) ≤ 0.745` with the same `K_II`
(`cor65_r`; stated here for every `K_II` satisfying `(H_II)`, in particular `UstarTypeII.KII`);
(b) Proposition 6.7 of MU26 holds for `x ≥ 2^{300}` with Lemmas 6.1′, 6.4′ and
`K' = 1.889 max(6.33, 8.44K_I, 43.25K_II) < 1221`; (c) Theorem U* holds with `K* < 2442`.
Lean-checked; no `Prop` hypotheses. -/
theorem prop_jtop_rebalance :
    HypHII UstarTypeII.KII ∧ UstarTypeII.KII < 14.938 ∧
    HypBlock_r (Kblk_r 15 UstarTypeII.KII) ∧ Kblk_r 15 UstarTypeII.KII < 1221 ∧
    ThmUstarK 2442 :=
  ⟨UstarTypeII.hypHII, UstarTypeII.KII_lt, propBlock_r, Kr_lt.trans (by norm_num), thmUstar_r⟩

end DigitSums.D5JtopRebalance

#print axioms DigitSums.D5JtopRebalance.lemma1_r
#print axioms DigitSums.D5JtopRebalance.lemma1_const_r
#print axioms DigitSums.D5JtopRebalance.lemma3_r
#print axioms DigitSums.D5JtopRebalance.HypT2r_of_L3r
#print axioms DigitSums.D5JtopRebalance.cor65_r
#print axioms DigitSums.D5JtopRebalance.typeII_L3r
#print axioms DigitSums.D5JtopRebalance.blockFromInterfaces_r
#print axioms DigitSums.D5JtopRebalance.Kr_lt
#print axioms DigitSums.D5JtopRebalance.propBlock_r
#print axioms DigitSums.D5JtopRebalance.ThmUstarK_of_block_r
#print axioms DigitSums.D5JtopRebalance.thmUstarK_r
#print axioms DigitSums.D5JtopRebalance.thmUstar_r
#print axioms DigitSums.D5JtopRebalance.prop_jtop_rebalance
