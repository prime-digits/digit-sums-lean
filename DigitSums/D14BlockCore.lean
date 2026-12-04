/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L030 (Paper D14 / P17 `sarnak_numeration_and_cantor_divisors.tex`, §§2–3):
- `BSZ13Theorem2`: Exact published-input `Prop` quoting Bourgain–Sarnak–Ziegler (2013), Theorem 2.
- `lem_split_jump_nonvanishing` (`lem:split_jump_nonvanishing`): Universal non-vanishing of the
  boundary-locked split jump `J_φ(t₀) ≠ 0` for `t₀ ∈ [1, g^r)` via coboundary-potential telescoping.
- `lem_block_kcube_iso` (`lem:block_kcube_iso`): Boundary-locked `k`-cube isolation for block-additive
  functions `Φ_r` and `k = 1` position-weighted `W_{Q,φ}` (`eq:weighted_p1_zero`, `eq:weighted_p2_poly`).
- `lem_unit_step_pair` (`lem:unit_step_pair`): Unit-step two-pair carry isolation (parts (a), (b), (c)).
- `lem_block_pair_iso` (`lem:block_pair_iso`): Universal double-zero-guarded pair isolation with
  `|w₁| ≠ |w₂|` (parts (a) and (b)).
-/
import Mathlib
import DigitSums.D14MixedRadix

set_option autoImplicit false

namespace DigitSums.D14BlockCore

open Finset Complex Real
open DigitSums.D14MixedRadix

/-! ## 1. Published Input: Bourgain–Sarnak–Ziegler (2013), Theorem 2 -/

/-- **Published Input: Bourgain–Sarnak–Ziegler (2013), Theorem 2**
(J. Bourgain, P. Sarnak, and T. Ziegler, *Disjointness of Möbius from horocycle flows*, in
*From Fourier Analysis and Number Theory to Radon Transforms and Geometry*, Dev. Math., vol. 28,
Springer, New York, 2013, pp. 67–83, Theorem 2).
For any 1-bounded `F : ℕ → ℂ`, any 1-bounded multiplicative `ν : ℕ → ℂ`, and any finite set `P`
of primes with pairwise prime-dilation correlations bounded by `ε > 0` on `[1, N]`,
the correlation `|(1/N) ∑_{n=1}^N ν(n) F(n)|` is bounded by `C * (H_P^{-1/2} + √(ε + P_max / N))`
where `H_P = ∑_{p ∈ P} 1/p`. -/
def BSZ13Theorem2 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (F ν : ℕ → ℂ),
      (∀ n : ℕ, ‖F n‖ ≤ 1) →
      (ν 1 = 1 ∧ (∀ a b : ℕ, Nat.Coprime a b → ν (a * b) = ν a * ν b) ∧ ∀ n : ℕ, ‖ν n‖ ≤ 1) →
      ∀ (N : ℕ) (P : Finset ℕ) (ε : ℝ),
        1 ≤ N → (∀ p ∈ P, p.Prime) → 0 < ε →
        (∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ < p₂ →
          ‖(1 / (N : ℂ)) * ∑ n ∈ Icc 1 N, F (p₁ * n) * starRingEnd ℂ (F (p₂ * n))‖ ≤ ε) →
        let H_P : ℝ := ∑ p ∈ P, (1 / (p : ℝ))
        let P_max : ℕ := P.sup id
        0 < H_P →
        ‖(1 / (N : ℂ)) * ∑ n ∈ Icc 1 N, ν n * F n‖ ≤
          C * (H_P ^ (-(1 / 2 : ℝ)) + Real.sqrt (ε + (P_max : ℝ) / (N : ℝ)))

/-! ## 2. Base-`g` Digits, Block-Additive Functions `Φ_r`, and Position-Weighted `W_{Q,φ}` -/

/-- The `i`-th base-`g` digit of `n`: `ε_i^{(g)}(n) = ⌊n / g^i⌋ mod g`. -/
def gDigit (g n i : ℕ) : ℕ := (n / g ^ i) % g

/-- The `r`-digit base-`g` window starting at position `i`. -/
def gWin (g r n i : ℕ) : Fin r → ℕ := fun j => gDigit g n (i + j.val)

/-- Block-additive function `Φ_r(n) = ∑_{i ≥ 0} φ(ε_i(n), ..., ε_{i+r-1}(n))` (exact for `g ≥ 2`
and `φ(0) = 0`). -/
def PhiBlock (g r : ℕ) (φ : (Fin r → ℕ) → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ range (n + 1), φ (gWin g r n i)

/-- Zero-padded companion `Φ_r^{pad}(u) = Φ_r(g^{r-1} u)`. -/
def PhiPad (g r : ℕ) (φ : (Fin r → ℕ) → ℤ) (u : ℕ) : ℤ :=
  PhiBlock g r φ (g ^ (r - 1) * u)

/-- Position-weighted block-additive function `W_{Q,φ}(n) = ∑_{i ≥ 0} Q(i) φ(ε_i(n), ..., ε_{i+r-1}(n))`. -/
def WPos (g r : ℕ) (Q : ℕ → ℤ) (φ : (Fin r → ℕ) → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ range (n + 1), Q i * φ (gWin g r n i)

/-- Truncated base-`g` digit sum `s_{g, M}(n) = ∑_{i < M} ε_i^{(g)}(n)`. -/
def gSumTrunc (g M n : ℕ) : ℕ :=
  ∑ i ∈ range M, gDigit g n i

/-- `φ` is non-coboundary if `Φ_r^{pad}(u) ≠ 0` for some `u ≥ 1`. -/
def NonCoboundary (g r : ℕ) (φ : (Fin r → ℕ) → ℤ) : Prop :=
  ∃ u : ℕ, 1 ≤ u ∧ PhiPad g r φ u ≠ 0

lemma lt_gpow_succ {g : ℕ} (hg : 2 ≤ g) (n : ℕ) : n < g ^ (n + 1) := by
  have h1 : n < 2 ^ (n + 1) := lt_trans (Nat.lt_succ_self n) Nat.lt_two_pow_self
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_left hg (n + 1))

lemma gDigit_eq_zero_of_lt {g n i : ℕ} (h : n < g ^ i) : gDigit g n i = 0 := by
  unfold gDigit; rw [Nat.div_eq_of_lt h, Nat.zero_mod]

lemma gWin_eq_zero_of_lt {g r n i : ℕ} (hg : 2 ≤ g) (h : n < g ^ i) :
    gWin g r n i = fun _ => 0 := by
  ext j; unfold gWin
  exact gDigit_eq_zero_of_lt (lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (Nat.le_add_right i j.val)))

lemma WPos_eq_sum_range {g r : ℕ} (hg : 2 ≤ g) {Q : ℕ → ℤ} {φ : (Fin r → ℕ) → ℤ}
    (hφ0 : φ (fun _ => 0) = 0) {n N : ℕ} (hN : n < g ^ N) :
    WPos g r Q φ n = ∑ i ∈ range N, Q i * φ (gWin g r n i) := by
  unfold WPos
  set M := max (n + 1) N
  have h1 : ∑ i ∈ range (n + 1), Q i * φ (gWin g r n i) = ∑ i ∈ range M, Q i * φ (gWin g r n i) := by
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun i _ hi => ?_
    rw [mem_range] at hi
    rw [gWin_eq_zero_of_lt hg (lt_of_lt_of_le (lt_gpow_succ hg n) (Nat.pow_le_pow_right (by omega) (by omega))),
      hφ0, mul_zero]
  have h2 : ∑ i ∈ range N, Q i * φ (gWin g r n i) = ∑ i ∈ range M, Q i * φ (gWin g r n i) := by
    refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun i _ hi => ?_
    rw [mem_range] at hi
    rw [gWin_eq_zero_of_lt hg (lt_of_lt_of_le hN (Nat.pow_le_pow_right (by omega) (by omega))),
      hφ0, mul_zero]
  rw [h1, h2]

lemma PhiBlock_eq_sum_range {g r : ℕ} (hg : 2 ≤ g) {φ : (Fin r → ℕ) → ℤ}
    (hφ0 : φ (fun _ => 0) = 0) {n N : ℕ} (hN : n < g ^ N) :
    PhiBlock g r φ n = ∑ i ∈ range N, φ (gWin g r n i) := by
  have h := WPos_eq_sum_range hg (Q := fun _ => 1) hφ0 hN
  simpa [WPos, PhiBlock] using h

lemma gDigit_add_mul_pow {g k a b : ℕ} (hg : 2 ≤ g) (ha : a < g ^ k) :
    (∀ i < k, gDigit g (a + b * g ^ k) i = gDigit g a i) ∧
    (∀ i, gDigit g (a + b * g ^ k) (k + i) = gDigit g b i) := by
  constructor
  · intro i hi
    unfold gDigit
    have hpow : g ^ k = g ^ i * g * g ^ (k - i - 1) := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    have hgi_pos : 0 < g ^ i := pow_pos (by omega) i
    have heq : a + b * g ^ k = a + (b * g ^ (k - i - 1) * g) * g ^ i := by rw [hpow]; ring
    rw [heq, Nat.add_mul_div_right _ _ hgi_pos, Nat.add_mul_mod_self_right]
  · intro i
    unfold gDigit
    have hgk_pos : 0 < g ^ k := pow_pos (by omega) k
    rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hgk_pos,
      Nat.div_eq_of_lt ha, zero_add]

lemma gDigit_mul_pow_left {g k b : ℕ} (hg : 2 ≤ g) :
    (∀ i < k, gDigit g (g ^ k * b) i = 0) ∧
    (∀ i, gDigit g (g ^ k * b) (k + i) = gDigit g b i) := by
  have h := gDigit_add_mul_pow (g := g) (k := k) (a := 0) (b := b) hg (pow_pos (by omega) k)
  rw [zero_add, mul_comm b (g ^ k)] at h
  exact ⟨fun i hi => by rw [h.1 i hi]; simp [gDigit], h.2⟩

/-! ## 3. Lemma `lem:split_jump_nonvanishing`: Boundary-Locked Split Jump Non-Vanishing -/

/-- Boundary-locked split jump `J_φ(t) = (Φ_r^{pad}(U_B(t)) - Φ_r^{pad}(U_B(t)+1)) - (Φ_r^{pad}(U_A) - Φ_r^{pad}(U_A+1))`
where `U_A = g^{r-1} - 1` and `U_B(t) = t g^{r-1} + U_A`. -/
def splitJump (g r : ℕ) (φ : (Fin r → ℕ) → ℤ) (t : ℕ) : ℤ :=
  let U_A := g ^ (r - 1) - 1
  let U_B := t * g ^ (r - 1) + U_A
  (PhiPad g r φ U_B - PhiPad g r φ (U_B + 1)) - (PhiPad g r φ U_A - PhiPad g r φ (U_A + 1))

/-- Coboundary potential `V(x_0, ..., x_{r-2}) = ∑_{k=0}^{r-2} φ(x_k, ..., x_{r-2}, 0, ..., 0)`. -/
def coboundaryV (r : ℕ) (φ : (Fin r → ℕ) → ℤ) (x : Fin (r - 1) → ℕ) : ℤ :=
  ∑ k ∈ range (r - 1), φ (fun j => if h : k + j.val < r - 1 then x ⟨k + j.val, h⟩ else 0)

/-- Coboundary-adjusted kernel `φ̃(d_0, ..., d_{r-1}) = φ(d) + V(d_1, ..., d_{r-1}) - V(d_0, ..., d_{r-2})`. -/
def phiTilde (r : ℕ) (hr : 2 ≤ r) (φ : (Fin r → ℕ) → ℤ) (d : Fin r → ℕ) : ℤ :=
  φ d + coboundaryV r φ (fun j => d ⟨j.val + 1, by omega⟩) - coboundaryV r φ (fun j => d ⟨j.val, by omega⟩)

/-- `φ̃(d_0, ..., d_{r-2}, 0) = 0` identically whenever `φ(0) = 0`. -/
lemma phiTilde_last_zero {r : ℕ} (hr : 2 ≤ r) {φ : (Fin r → ℕ) → ℤ} (hφ0 : φ (fun _ => 0) = 0)
    (d : Fin r → ℕ) (hlast : d ⟨r - 1, by omega⟩ = 0) :
    phiTilde r hr φ d = 0 := by
  unfold phiTilde coboundaryV
  -- Split the second sum at k = 0: its k = 0 term is φ d, and its k = k' + 1 terms match the first sum!
  have hr1 : 1 ≤ r - 1 := by omega
  have hsum2 : ∑ k ∈ range (r - 1),
      φ (fun j => if h : k + j.val < r - 1 then d ⟨k + j.val, by omega⟩ else 0) =
    φ d + ∑ k ∈ range (r - 2),
      φ (fun j => if h : (k + 1) + j.val < r - 1 then d ⟨(k + 1) + j.val, by omega⟩ else 0) := by
    rw [show range (r - 1) = range ((r - 2) + 1) by congr 1; omega, Finset.sum_range_succ']
    rw [add_comm]
    congr 1
    · congr 1; ext j
      by_cases hj : j.val < r - 1
      · simp [hj]
      · have hjeq : j.val = r - 1 := by have := j.isLt; omega
        have hfin : j = ⟨r - 1, by omega⟩ := Fin.ext hjeq
        simp [hfin, hlast]
  have hsum1 : ∑ k ∈ range (r - 1),
      φ (fun j => if h : k + j.val < r - 1 then d ⟨k + j.val + 1, by omega⟩ else 0) =
    ∑ k ∈ range (r - 2),
      φ (fun j => if h : (k + 1) + j.val < r - 1 then d ⟨(k + 1) + j.val, by omega⟩ else 0) := by
    rw [show range (r - 1) = range ((r - 2) + 1) by congr 1; omega, Finset.sum_range_succ]
    have hlast_term : φ (fun j => if h : (r - 2) + j.val < r - 1 then d ⟨(r - 2) + j.val + 1, by omega⟩ else 0) = 0 := by
      have heq : (fun j : Fin r => if h : (r - 2) + j.val < r - 1 then d ⟨(r - 2) + j.val + 1, by omega⟩ else 0) =
          fun _ => 0 := by
        ext j
        by_cases hj : (r - 2) + j.val < r - 1
        · have hj0 : j.val = 0 := by omega
          simp only [hj, ↓reduceDIte]
          have hidx : (⟨(r - 2) + j.val + 1, by omega⟩ : Fin r) = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx, hlast]
        · simp [hj]
      rw [heq, hφ0]
    rw [hlast_term, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; ext j
    by_cases h1 : k + j.val < r - 1
    · by_cases h2 : (k + 1) + j.val < r - 1
      · simp only [h1, h2, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      · simp only [h1, h2, ↓reduceDIte]
        have hidx : (⟨k + j.val + 1, by omega⟩ : Fin r) = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx, hlast]
    · have h2 : ¬((k + 1) + j.val < r - 1) := by omega
      simp [h1, h2]
  rw [hsum1, hsum2]; ring

/-- Telescoping representation: for any `u < g ^ L`,
`PhiPad g r φ u = ∑ j ∈ range L, phiTilde r hr φ (gWin g r (g ^ (r - 1) * u) j)`. -/
lemma PhiPad_eq_sum_phiTilde {g r : ℕ} (hg : 2 ≤ g) (hr : 2 ≤ r) {φ : (Fin r → ℕ) → ℤ}
    (hφ0 : φ (fun _ => 0) = 0) {u L : ℕ} (hu : u < g ^ L) :
    PhiPad g r φ u = ∑ j ∈ range L, phiTilde r hr φ (gWin g r (g ^ (r - 1) * u) j) := by
  have hbound : g ^ (r - 1) * u < g ^ (L + (r - 1)) := by
    rw [pow_add, mul_comm (g ^ L)]
    exact Nat.mul_lt_mul_of_pos_left hu (pow_pos (by omega) _)
  unfold PhiPad
  rw [PhiBlock_eq_sum_range hg hφ0 hbound]
  -- Telescoping V: ∑_{i < L + r - 1} (V(win(i+1)) - V(win(i))) = V(win(L+r-1)) - V(win(0)) = 0 - 0 = 0
  set W : ℕ → Fin (r - 1) → ℕ := fun i j => gDigit g (g ^ (r - 1) * u) (i + j.val)
  have htel : ∑ i ∈ range (L + (r - 1)),
      (coboundaryV r φ (W (i + 1)) - coboundaryV r φ (W i)) = 0 := by
    rw [Finset.sum_range_sub (fun i => coboundaryV r φ (W i)) (L + (r - 1))]
    have hV0 : coboundaryV r φ (W 0) = 0 := by
      unfold coboundaryV
      refine Finset.sum_eq_zero fun k _ => ?_
      have heq : (fun j : Fin r => if h : k + j.val < r - 1 then W 0 ⟨k + j.val, h⟩ else 0) = fun _ => 0 := by
        ext j
        by_cases hj : k + j.val < r - 1
        · simp only [hj, ↓reduceDIte, W, zero_add]
          exact (gDigit_mul_pow_left hg).1 (k + j.val) hj
        · simp [hj]
      rw [heq, hφ0]
    have hVtop : coboundaryV r φ (W (L + (r - 1))) = 0 := by
      unfold coboundaryV
      refine Finset.sum_eq_zero fun k _ => ?_
      have heq : (fun j : Fin r => if h : k + j.val < r - 1 then W (L + (r - 1)) ⟨k + j.val, h⟩ else 0) = fun _ => 0 := by
        ext j
        by_cases hj : k + j.val < r - 1
        · simp only [hj, ↓reduceDIte, W]
          exact gDigit_eq_zero_of_lt (lt_of_lt_of_le hbound (Nat.pow_le_pow_right (by omega) (by omega)))
        · simp [hj]
      rw [heq, hφ0]
    rw [hV0, hVtop, sub_self]
  have hrew : ∑ i ∈ range (L + (r - 1)), phiTilde r hr φ (gWin g r (g ^ (r - 1) * u) i) =
      ∑ i ∈ range (L + (r - 1)), φ (gWin g r (g ^ (r - 1) * u) i) := by
    have hpt : ∀ i, phiTilde r hr φ (gWin g r (g ^ (r - 1) * u) i) =
        φ (gWin g r (g ^ (r - 1) * u) i) + (coboundaryV r φ (W (i + 1)) - coboundaryV r φ (W i)) := by
      intro i
      unfold phiTilde
      have h1 : (fun j : Fin (r - 1) => gWin g r (g ^ (r - 1) * u) i ⟨j.val + 1, by omega⟩) = W (i + 1) := by
        ext j; simp only [gWin, W]; congr 1; omega
      have h2 : (fun j : Fin (r - 1) => gWin g r (g ^ (r - 1) * u) i ⟨j.val, by omega⟩) = W i := by
        ext j; simp only [gWin, W]
      rw [h1, h2]; ring
    simp_rw [hpt, Finset.sum_add_distrib, htel, add_zero]
  rw [← hrew]
  -- Terms with L ≤ i < L + (r - 1) have last digit gDigit (g^{r-1} u) (i + r - 1) = gDigit u i = 0
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.le_add_right L (r - 1))) fun i _ hi => ?_
  rw [mem_range] at hi
  apply phiTilde_last_zero hr hφ0
  unfold gWin
  have hidx : i + (r - 1) = (r - 1) + i := by omega
  rw [hidx, (gDigit_mul_pow_left hg).2 i]
  exact gDigit_eq_zero_of_lt (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by omega) (by omega)))

set_option maxHeartbeats 600000 in
/-- **Paper: D14 §2, Lemma `lem:split_jump_nonvanishing`
(Universal Non-Vanishing of the Boundary-Locked Split Jump)**:
For `g ≥ 2`, `r ≥ 2`, and non-coboundary `φ : (Fin r → ℕ) → ℤ` with `φ(0) = 0`, there exists
`t₀ ∈ [1, g^r)` such that `splitJump g r φ t₀ ≠ 0`. -/
theorem lem_split_jump_nonvanishing {g r : ℕ} (hg : 2 ≤ g) (hr : 2 ≤ r)
    {φ : (Fin r → ℕ) → ℤ} (hφ0 : φ (fun _ => 0) = 0) (hnc : NonCoboundary g r φ) :
    ∃ t₀ : ℕ, 1 ≤ t₀ ∧ t₀ < g ^ r ∧ splitJump g r φ t₀ ≠ 0 := by
  by_contra hall
  push Not at hall
  have hJ0 : ∀ t < g ^ r, splitJump g r φ t = 0 := by
    intro t ht
    rcases eq_or_ne t 0 with rfl | hne
    · unfold splitJump; simp
    · exact hall t (by omega) ht
  -- Key step: for any w ∈ [1, g) and t_lo < g^{r-1} - 1, comparing J(t_lo + w g^{r-1}) and J(t_lo)
  -- yields phiTilde (dig_{r-1}(t_lo), w) = phiTilde (dig_{r-1}(t_lo + 1), w)
  have hstep : ∀ (w t_lo : ℕ), 1 ≤ w → w < g → t_lo + 1 < g ^ (r - 1) →
      phiTilde r hr φ (fun j => if h : j.val < r - 1 then gDigit g t_lo j.val else w) =
      phiTilde r hr φ (fun j => if h : j.val < r - 1 then gDigit g (t_lo + 1) j.val else w) := by
    intro w t_lo hw1 hwg htlo
    set t := t_lo + w * g ^ (r - 1)
    have ht_lt : t < g ^ r := by
      have hpow : g ^ r = g * g ^ (r - 1) := by
        rw [← pow_succ']; congr 1; omega
      have h1 : w * g ^ (r - 1) + g ^ (r - 1) ≤ g * g ^ (r - 1) := by
        have : (w + 1) * g ^ (r - 1) ≤ g * g ^ (r - 1) := Nat.mul_le_mul_right _ (by omega)
        linarith
      dsimp [t]; omega
    have hJt := hJ0 t ht_lt
    have hJlo := hJ0 t_lo (lt_trans (by omega : t_lo < g ^ (r - 1)) (Nat.pow_lt_pow_right (by omega) (by omega)))
    have hdiff : (PhiPad g r φ (t * g ^ (r - 1) + (g ^ (r - 1) - 1)) -
                  PhiPad g r φ (t * g ^ (r - 1) + (g ^ (r - 1) - 1) + 1)) -
                 (PhiPad g r φ (t_lo * g ^ (r - 1) + (g ^ (r - 1) - 1)) -
                  PhiPad g r φ (t_lo * g ^ (r - 1) + (g ^ (r - 1) - 1) + 1)) = 0 := by
      unfold splitJump at hJt hJlo; linarith
    -- Compute PhiPad using L = 2 * r - 1 (all four arguments < g^{2r - 1})
    set L := 2 * r - 1
    have hL_eq : L = (2 * r - 2) + 1 := by omega
    have hlt_all : ∀ a, a + 1 < g ^ r → a * g ^ (r - 1) + (g ^ (r - 1) - 1) + 1 < g ^ L := by
      intro a ha
      have hpow : g ^ L = g ^ r * g ^ (r - 1) := by rw [← pow_add]; congr 1; omega
      have h1 : (a + 1) * g ^ (r - 1) < g ^ r * g ^ (r - 1) := Nat.mul_lt_mul_of_pos_right ha (pow_pos (by omega : 0 < g) _)
      have hpos : 1 ≤ g ^ (r - 1) := pow_pos (by omega : 0 < g) _
      have hmul : (a + 1) * g ^ (r - 1) = a * g ^ (r - 1) + g ^ (r - 1) := by ring
      omega
    have ht1_lt : t + 1 < g ^ r := by
      have hpow : g ^ r = g * g ^ (r - 1) := by rw [← pow_succ']; congr 1; omega
      have h1 : (w + 1) * g ^ (r - 1) ≤ g * g ^ (r - 1) := Nat.mul_le_mul_right _ (by omega)
      have h2 : (w + 1) * g ^ (r - 1) = w * g ^ (r - 1) + g ^ (r - 1) := by ring
      dsimp [t]; omega
    have h1 := PhiPad_eq_sum_phiTilde hg hr hφ0 (lt_trans (Nat.lt_succ_self _) (hlt_all t ht1_lt))
    have h2 := PhiPad_eq_sum_phiTilde hg hr hφ0 (hlt_all t ht1_lt)
    have htlo1_lt_gr : t_lo + 1 < g ^ r := lt_trans htlo (Nat.pow_lt_pow_right (by omega) (by omega : r - 1 < r))
    have h3 := PhiPad_eq_sum_phiTilde hg hr hφ0 (lt_trans (Nat.lt_succ_self _) (hlt_all t_lo htlo1_lt_gr))
    have h4 := PhiPad_eq_sum_phiTilde hg hr hφ0 (hlt_all t_lo htlo1_lt_gr)
    rw [h1, h2, h3, h4] at hdiff
    have hpow2 : g ^ (r - 1) * g ^ (r - 1) = g ^ (2 * r - 2) := by rw [← pow_add]; congr 1; omega
    have hUB_t : t * g ^ (r - 1) + (g ^ (r - 1) - 1) =
        (t_lo * g ^ (r - 1) + (g ^ (r - 1) - 1)) + w * g ^ (2 * r - 2) := by
      dsimp [t]; rw [← hpow2]; ring
    have hUB_t1 : t * g ^ (r - 1) + (g ^ (r - 1) - 1) + 1 =
        (t_lo * g ^ (r - 1) + (g ^ (r - 1) - 1) + 1) + w * g ^ (2 * r - 2) := by
      rw [hUB_t]; ring
    have hlo_lt : t_lo * g ^ (r - 1) + (g ^ (r - 1) - 1) + 1 < g ^ (2 * r - 2) := by
      rw [← hpow2]
      have hpos : 1 ≤ g ^ (r - 1) := pow_pos (by omega : 0 < g) _
      have h1 : (t_lo + 1) * g ^ (r - 1) < g ^ (r - 1) * g ^ (r - 1) :=
        Nat.mul_lt_mul_of_pos_right htlo (by omega)
      have hmul : (t_lo + 1) * g ^ (r - 1) = t_lo * g ^ (r - 1) + g ^ (r - 1) := by ring
      omega
    have hlo_lt0 : t_lo * g ^ (r - 1) + (g ^ (r - 1) - 1) < g ^ (2 * r - 2) := by omega
    -- Compare digits at j < 2r - 2 (window indices j + s < 2r - 2 + r - 1 = 3r - 3):
    -- Actually in g^{r-1} * U, shifting by w * g^{2r - 2} adds w * g^{3r - 3}!
    -- So for j < 2r - 2, j + s ≤ 2r - 3 + r - 1 = 3r - 4 < 3r - 3, ALL digits agree!
    have hwin_eq : ∀ (A : ℕ), A < g ^ (2 * r - 2) → ∀ j < 2 * r - 2,
        gWin g r (g ^ (r - 1) * (A + w * g ^ (2 * r - 2))) j = gWin g r (g ^ (r - 1) * A) j := by
      intro A hA j hj
      ext s
      unfold gWin
      have heq : g ^ (r - 1) * (A + w * g ^ (2 * r - 2)) = g ^ (r - 1) * A + w * g ^ (3 * r - 3) := by
        have hp : g ^ (r - 1) * g ^ (2 * r - 2) = g ^ (3 * r - 3) := by rw [← pow_add]; congr 1; omega
        calc g ^ (r - 1) * (A + w * g ^ (2 * r - 2))
            = g ^ (r - 1) * A + w * (g ^ (r - 1) * g ^ (2 * r - 2)) := by ring
          _ = g ^ (r - 1) * A + w * g ^ (3 * r - 3) := by rw [hp]
      have hAlt : g ^ (r - 1) * A < g ^ (3 * r - 3) := by
        have hp : g ^ (3 * r - 3) = g ^ (r - 1) * g ^ (2 * r - 2) := by rw [← pow_add]; congr 1; omega
        rw [hp]; exact Nat.mul_lt_mul_of_pos_left hA (pow_pos (by omega) _)
      rw [heq]
      exact (gDigit_add_mul_pow hg hAlt).1 (j + s.val) (by omega)
    -- Split sums at 2r - 2
    rw [hL_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ] at hdiff
    have hcancel1 : ∑ x ∈ range (2 * r - 2), phiTilde r hr φ (gWin g r (g ^ (r - 1) * (t * g ^ (r - 1) + (g ^ (r - 1) - 1))) x) =
        ∑ x ∈ range (2 * r - 2), phiTilde r hr φ (gWin g r (g ^ (r - 1) * (t_lo * g ^ (r - 1) + (g ^ (r - 1) - 1))) x) :=
      Finset.sum_congr rfl fun j hj => by rw [hUB_t, hwin_eq _ hlo_lt0 j (mem_range.mp hj)]
    have hcancel2 : ∑ x ∈ range (2 * r - 2), phiTilde r hr φ (gWin g r (g ^ (r - 1) * (t * g ^ (r - 1) + (g ^ (r - 1) - 1) + 1)) x) =
        ∑ x ∈ range (2 * r - 2), phiTilde r hr φ (gWin g r (g ^ (r - 1) * (t_lo * g ^ (r - 1) + (g ^ (r - 1) - 1) + 1)) x) :=
      Finset.sum_congr rfl fun j hj => by rw [hUB_t1, hwin_eq _ hlo_lt j (mem_range.mp hj)]
    rw [hcancel1, hcancel2] at hdiff
    -- For the t_lo terms at j = 2r - 2, the last digit is digit (2r - 2) of U_B(t_lo) (+1), which is 0!
    have hzero3 : phiTilde r hr φ (gWin g r (g ^ (r - 1) * (t_lo * g ^ (r - 1) + (g ^ (r - 1) - 1))) (2 * r - 2)) = 0 := by
      apply phiTilde_last_zero hr hφ0; unfold gWin
      rw [show (2 * r - 2) + (r - 1) = (r - 1) + (2 * r - 2) by omega, (gDigit_mul_pow_left hg).2]
      exact gDigit_eq_zero_of_lt hlo_lt0
    have hzero4 : phiTilde r hr φ (gWin g r (g ^ (r - 1) * (t_lo * g ^ (r - 1) + (g ^ (r - 1) - 1) + 1)) (2 * r - 2)) = 0 := by
      apply phiTilde_last_zero hr hφ0; unfold gWin
      rw [show (2 * r - 2) + (r - 1) = (r - 1) + (2 * r - 2) by omega, (gDigit_mul_pow_left hg).2]
      exact gDigit_eq_zero_of_lt hlo_lt
    rw [hzero3, hzero4] at hdiff
    -- Identify the two remaining windows at j = 2r - 2!
    have hwin_t0 : gWin g r (g ^ (r - 1) * (t * g ^ (r - 1) + (g ^ (r - 1) - 1))) (2 * r - 2) =
        (fun j : Fin r => if h : j.val < r - 1 then gDigit g t_lo j.val else w) := by
      ext j; unfold gWin
      rw [show (2 * r - 2) + j.val = (r - 1) + ((r - 1) + j.val) by omega, (gDigit_mul_pow_left hg).2]
      have hU : t * g ^ (r - 1) + (g ^ (r - 1) - 1) = (g ^ (r - 1) - 1) + t * g ^ (r - 1) := by ring
      rw [hU, (gDigit_add_mul_pow hg (by have := pow_pos (by omega : 0 < g) (r - 1); omega)).2]
      by_cases hj : j.val < r - 1
      · simp only [hj, ↓reduceDIte]
        exact (gDigit_add_mul_pow hg (by omega : t_lo < g ^ (r - 1))).1 j.val hj
      · have hjeq : j.val = r - 1 := by have := j.isLt; omega
        simp only [hjeq, lt_irrefl, ↓reduceDIte]
        have h2 := (gDigit_add_mul_pow (a := t_lo) (b := w) hg (by omega : t_lo < g ^ (r - 1))).2 0
        rw [add_zero] at h2; rw [h2]; unfold gDigit; simp [Nat.mod_eq_of_lt hwg]
    have hwin_t1 : gWin g r (g ^ (r - 1) * (t * g ^ (r - 1) + (g ^ (r - 1) - 1) + 1)) (2 * r - 2) =
        (fun j : Fin r => if h : j.val < r - 1 then gDigit g (t_lo + 1) j.val else w) := by
      ext j; unfold gWin
      rw [show (2 * r - 2) + j.val = (r - 1) + ((r - 1) + j.val) by omega, (gDigit_mul_pow_left hg).2]
      have hU : t * g ^ (r - 1) + (g ^ (r - 1) - 1) + 1 = 0 + (t + 1) * g ^ (r - 1) := by
        have hpos : 1 ≤ g ^ (r - 1) := pow_pos (by omega : 0 < g) _; zify [hpos]; ring
      rw [hU, (gDigit_add_mul_pow hg (pow_pos (by omega : 0 < g) _)).2]
      have ht1 : t + 1 = (t_lo + 1) + w * g ^ (r - 1) := by dsimp [t]; ring
      rw [ht1]
      by_cases hj : j.val < r - 1
      · simp only [hj, ↓reduceDIte]
        exact (gDigit_add_mul_pow hg htlo).1 j.val hj
      · have hjeq : j.val = r - 1 := by have := j.isLt; omega
        simp only [hjeq, lt_irrefl, ↓reduceDIte]
        have h2 := (gDigit_add_mul_pow (a := t_lo + 1) (b := w) hg htlo).2 0
        rw [add_zero] at h2; rw [h2]; unfold gDigit; simp [Nat.mod_eq_of_lt hwg]
    rw [hwin_t0, hwin_t1] at hdiff
    linarith
  -- By induction on t_lo < g^{r-1}, phiTilde(dig_{r-1}(t_lo), w) = c w is independent of t_lo!
  set c : ℕ → ℤ := fun w => phiTilde r hr φ (fun j => if j.val < r - 1 then 0 else w)
  have hc0 : c 0 = 0 := by
    dsimp [c]; apply phiTilde_last_zero hr hφ0; simp
  have hindep : ∀ (d : Fin r → ℕ), (∀ j, d j < g) → phiTilde r hr φ d = c (d ⟨r - 1, by omega⟩) := by
    intro d hd
    set w := d ⟨r - 1, by omega⟩
    have hwg : w < g := hd ⟨r - 1, by omega⟩
    rcases eq_or_ne w 0 with hw0 | hwnz
    · rw [hw0, hc0]; exact phiTilde_last_zero hr hφ0 d hw0
    · -- Encode (d 0, ..., d (r - 2)) as t_lo = ∑_{i < r - 1} d i * g^i < g^{r-1}
      set dExt : ℕ → ℕ := fun i => if h : i < r then d ⟨i, h⟩ else 0
      set t_lo := ∑ i ∈ range (r - 1), dExt i * g ^ i
      have hdigits : ∀ k ≤ r - 1,
          (∑ i ∈ range k, dExt i * g ^ i) < g ^ k ∧
          ∀ s < k, gDigit g (∑ i ∈ range k, dExt i * g ^ i) s = dExt s := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          obtain ⟨hlt, hdig⟩ := ih (by omega)
          rw [Finset.sum_range_succ]
          have hdk_lt : dExt k < g := by dsimp [dExt]; simp [show k < r by omega]; exact hd ⟨k, by omega⟩
          have hlt' : (∑ i ∈ range k, dExt i * g ^ i) + dExt k * g ^ k < g ^ (k + 1) := by
            rw [pow_succ']
            have : (dExt k + 1) * g ^ k ≤ g * g ^ k := Nat.mul_le_mul_right _ hdk_lt
            linarith
          refine ⟨hlt', fun s hs => ?_⟩
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hslt | rfl
          · rw [(gDigit_add_mul_pow hg hlt).1 s hslt, hdig s hslt]
          · have h2 := (gDigit_add_mul_pow (b := dExt s) hg hlt).2 0
            rw [add_zero] at h2; rw [h2]; unfold gDigit; simp [Nat.mod_eq_of_lt hdk_lt]
      obtain ⟨htlo_lt, htlo_dig⟩ := hdigits (r - 1) le_rfl
      have hconst : ∀ m < g ^ (r - 1),
          phiTilde r hr φ (fun j => if h : j.val < r - 1 then gDigit g m j.val else w) = c w := by
        intro m hm
        induction m with
        | zero =>
          dsimp [c]; congr 1; ext j
          by_cases hj : j.val < r - 1 <;> simp [hj, gDigit]
        | succ m ih =>
          rw [← hstep w m (by omega) hwg hm, ih (by omega)]
      have hd_eq : d = (fun j => if h : j.val < r - 1 then gDigit g t_lo j.val else w) := by
        ext j
        by_cases hj : j.val < r - 1
        · simp only [hj, ↓reduceDIte]
          have hdig := htlo_dig j.val hj
          dsimp [dExt] at hdig; simp only [j.isLt] at hdig
          exact hdig.symm
        · have hjval : j.val = r - 1 := by have := j.isLt; omega
          have hjeq : j = ⟨r - 1, by omega⟩ := Fin.ext hjval
          simp only [hjeq, lt_irrefl, ↓reduceDIte, w]
      rw [hd_eq]; exact hconst t_lo htlo_lt
  -- Hence PhiPad g r φ u = ∑_{j < L} c (gDigit g u j) for all u < g^L!
  have hPhi_add : ∀ (u L : ℕ), u < g ^ L → PhiPad g r φ u = ∑ j ∈ range L, c (gDigit g u j) := by
    intro u L hu
    rw [PhiPad_eq_sum_phiTilde hg hr hφ0 hu]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hindep (gWin g r (g ^ (r - 1) * u) j) (fun s => Nat.mod_lt _ (by omega))]
    unfold gWin
    rw [show j + (r - 1) = (r - 1) + j by omega, (gDigit_mul_pow_left hg).2]
  -- Evaluate J(g - 1) = 0 to get c (g - 1) = 0
  have hUA_sum : PhiPad g r φ (g ^ (r - 1) - 1) = ((r - 1 : ℕ) : ℤ) * c (g - 1) := by
    have hlt : g ^ (r - 1) - 1 < g ^ (r - 1) := by have := pow_pos (by omega : 0 < g) (r - 1); omega
    rw [hPhi_add _ (r - 1) hlt]
    have hdig : ∀ j ∈ range (r - 1), gDigit g (g ^ (r - 1) - 1) j = g - 1 := by
      intro j hj; rw [mem_range] at hj
      have hpow : g ^ (r - 1) = g ^ (r - 1 - j) * g ^ j := by rw [← pow_add]; congr 1; omega
      have hgj_pos : 0 < g ^ j := pow_pos (by omega : 0 < g) j
      have h1 : g ^ (r - 1) - 1 = g ^ j * (g ^ (r - 1 - j) - 1) + (g ^ j - 1) := by
        have hge : 1 ≤ g ^ (r - 1 - j) := pow_pos (by omega : 0 < g) _
        zify [hge, hgj_pos, pow_pos (by omega : 0 < g) (r - 1)]
        have hpowZ : (g : ℤ) ^ (r - 1) = (g : ℤ) ^ (r - 1 - j) * (g : ℤ) ^ j := by exact_mod_cast hpow
        rw [hpowZ]; ring
      unfold gDigit
      rw [h1, Nat.mul_add_div hgj_pos, Nat.div_eq_of_lt (by omega : g ^ j - 1 < g ^ j), add_zero]
      have hpow2 : g ^ (r - 1 - j) = g * g ^ (r - 1 - j - 1) := by
        rw [← pow_succ']; congr 1; omega
      have hge2 : 1 ≤ g ^ (r - 1 - j - 1) := pow_pos (by omega : 0 < g) _
      have h2 : g ^ (r - 1 - j) - 1 = g * (g ^ (r - 1 - j - 1) - 1) + (g - 1) := by
        zify [hge2, pow_pos (by omega : 0 < g) (r - 1 - j), show 1 ≤ g by omega]
        have hpow2Z : (g : ℤ) ^ (r - 1 - j) = (g : ℤ) * (g : ℤ) ^ (r - 1 - j - 1) := by exact_mod_cast hpow2
        rw [hpow2Z]; ring
      rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [Finset.sum_congr rfl fun j hj => by rw [hdig j hj], Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hUA1_sum : PhiPad g r φ (g ^ (r - 1) - 1 + 1) = c 1 := by
    have heq : g ^ (r - 1) - 1 + 1 = g ^ (r - 1) := by have := pow_pos (by omega : 0 < g) (r - 1); omega
    rw [heq, hPhi_add (g ^ (r - 1)) r (Nat.pow_lt_pow_right (by omega) (by omega))]
    rw [show range r = range ((r - 1) + 1) by congr 1; omega, Finset.sum_range_succ]
    have hlo : ∑ j ∈ range (r - 1), c (gDigit g (g ^ (r - 1)) j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have h0 : gDigit g (g ^ (r - 1)) j = 0 := by
        have := (gDigit_mul_pow_left (k := r - 1) (b := 1) hg).1 j (mem_range.mp hj)
        simpa using this
      rw [h0, hc0]
    have hhi : gDigit g (g ^ (r - 1)) (r - 1) = 1 := by
      unfold gDigit; rw [Nat.div_self (pow_pos (by omega : 0 < g) _), Nat.mod_eq_of_lt (by omega)]
    rw [hlo, zero_add, hhi]
  have hc_top : c (g - 1) = 0 := by
    have hg1_lt_gr : g - 1 < g ^ r := lt_of_lt_of_le (by rw [pow_one]; omega : g - 1 < g ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
    have hJ := hJ0 (g - 1) hg1_lt_gr
    dsimp only [splitJump] at hJ
    have hUB : (g - 1) * g ^ (r - 1) + (g ^ (r - 1) - 1) = g ^ r - 1 := by
      have hpow : g ^ r = g * g ^ (r - 1) := by rw [← pow_succ']; congr 1; omega
      have hpos : 1 ≤ g ^ (r - 1) := pow_pos (by omega : 0 < g) _
      have hpos_r : 1 ≤ g ^ r := pow_pos (by omega : 0 < g) _
      zify [hpos, show 1 ≤ g by omega, hpos_r]
      have hpowZ : (g : ℤ) ^ r = (g : ℤ) * (g : ℤ) ^ (r - 1) := by exact_mod_cast hpow
      rw [hpowZ]; ring
    have hUB_sum : PhiPad g r φ (g ^ r - 1) = (r : ℤ) * c (g - 1) := by
      have hlt : g ^ r - 1 < g ^ r := by have := pow_pos (by omega : 0 < g) r; omega
      rw [hPhi_add _ r hlt]
      have hdig : ∀ j ∈ range r, gDigit g (g ^ r - 1) j = g - 1 := by
        intro j hj; rw [mem_range] at hj
        have hpow : g ^ r = g ^ (r - j) * g ^ j := by rw [← pow_add]; congr 1; omega
        have hgj_pos : 0 < g ^ j := pow_pos (by omega : 0 < g) j
        have h1 : g ^ r - 1 = g ^ j * (g ^ (r - j) - 1) + (g ^ j - 1) := by
          have hge : 1 ≤ g ^ (r - j) := pow_pos (by omega : 0 < g) _
          zify [hge, hgj_pos, pow_pos (by omega : 0 < g) r]
          have hpowZ : (g : ℤ) ^ r = (g : ℤ) ^ (r - j) * (g : ℤ) ^ j := by exact_mod_cast hpow
          rw [hpowZ]; ring
        unfold gDigit
        rw [h1, Nat.mul_add_div hgj_pos, Nat.div_eq_of_lt (by omega : g ^ j - 1 < g ^ j), add_zero]
        have hpow2 : g ^ (r - j) = g * g ^ (r - j - 1) := by rw [← pow_succ']; congr 1; omega
        have hge2 : 1 ≤ g ^ (r - j - 1) := pow_pos (by omega : 0 < g) _
        have h2 : g ^ (r - j) - 1 = g * (g ^ (r - j - 1) - 1) + (g - 1) := by
          zify [hge2, pow_pos (by omega : 0 < g) (r - j), show 1 ≤ g by omega]
          have hpow2Z : (g : ℤ) ^ (r - j) = (g : ℤ) * (g : ℤ) ^ (r - j - 1) := by exact_mod_cast hpow2
          rw [hpow2Z]; ring
        rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [Finset.sum_congr rfl fun j hj => by rw [hdig j hj], Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hUB1_sum : PhiPad g r φ (g ^ r - 1 + 1) = c 1 := by
      have heq : g ^ r - 1 + 1 = g ^ r := by have := pow_pos (by omega : 0 < g) r; omega
      rw [heq, hPhi_add (g ^ r) (r + 1) (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self r)),
        Finset.sum_range_succ]
      have hlo : ∑ j ∈ range r, c (gDigit g (g ^ r) j) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have h0 : gDigit g (g ^ r) j = 0 := by
          have := (gDigit_mul_pow_left (k := r) (b := 1) hg).1 j (mem_range.mp hj); simpa using this
        rw [h0, hc0]
      have hhi : gDigit g (g ^ r) r = 1 := by
        unfold gDigit; rw [Nat.div_self (pow_pos (by omega : 0 < g) _), Nat.mod_eq_of_lt (by omega)]
      rw [hlo, zero_add, hhi]
    rw [hUB, hUB_sum, hUB1_sum, hUA_sum, hUA1_sum] at hJ
    have hcast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
    rw [hcast] at hJ
    linarith
  -- Evaluate J(d) = 0 for 1 ≤ d ≤ g - 2 to get c (d + 1) = c d + c 1, hence c d = d * c 1
  have hc_lin : ∀ d < g, c d = (d : ℤ) * c 1 := by
    intro d hd
    induction d with
    | zero => simp [hc0]
    | succ d ih =>
      rcases eq_or_ne d 0 with rfl | hd_pos
      · simp
      · have hd_lt_gr : d < g ^ r := lt_of_lt_of_le (by rw [pow_one]; omega : d < g ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
        have hJ := hJ0 d hd_lt_gr
        dsimp only [splitJump] at hJ
        have hUB_sum : PhiPad g r φ (d * g ^ (r - 1) + (g ^ (r - 1) - 1)) = c d := by
          have hlt : d * g ^ (r - 1) + (g ^ (r - 1) - 1) < g ^ r := by
            have hpow : g ^ r = g * g ^ (r - 1) := by rw [← pow_succ']; congr 1; omega
            have h1 : (d + 1) * g ^ (r - 1) ≤ g * g ^ (r - 1) := Nat.mul_le_mul_right _ (by omega)
            have hpos : 1 ≤ g ^ (r - 1) := pow_pos (by omega : 0 < g) _
            have hmul : (d + 1) * g ^ (r - 1) = d * g ^ (r - 1) + g ^ (r - 1) := by ring
            omega
          rw [hPhi_add _ r hlt]
          rw [show range r = range ((r - 1) + 1) by congr 1; omega, Finset.sum_range_succ]
          have hcomm : d * g ^ (r - 1) + (g ^ (r - 1) - 1) = (g ^ (r - 1) - 1) + d * g ^ (r - 1) := by ring
          have hlt_lo : g ^ (r - 1) - 1 < g ^ (r - 1) := by have := pow_pos (by omega : 0 < g) (r - 1); omega
          have hlo : ∑ j ∈ range (r - 1), c (gDigit g (d * g ^ (r - 1) + (g ^ (r - 1) - 1)) j) = 0 := by
            have heq : ∑ j ∈ range (r - 1), c (gDigit g (d * g ^ (r - 1) + (g ^ (r - 1) - 1)) j) =
                PhiPad g r φ (g ^ (r - 1) - 1) := by
              rw [hPhi_add _ (r - 1) hlt_lo]
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [hcomm, (gDigit_add_mul_pow hg hlt_lo).1 j (mem_range.mp hj)]
            rw [heq, hUA_sum, hc_top, mul_zero]
          have hhi : gDigit g (d * g ^ (r - 1) + (g ^ (r - 1) - 1)) (r - 1) = d := by
            rw [hcomm]
            have h2 := (gDigit_add_mul_pow (b := d) hg hlt_lo).2 0
            rw [add_zero] at h2; rw [h2]; unfold gDigit; simp [Nat.mod_eq_of_lt (by omega : d < g)]
          rw [hlo, zero_add, hhi]
        have hUB1_sum : PhiPad g r φ (d * g ^ (r - 1) + (g ^ (r - 1) - 1) + 1) = c (d + 1) := by
          have heq : d * g ^ (r - 1) + (g ^ (r - 1) - 1) + 1 = g ^ (r - 1) * (d + 1) := by
            have hpos : 1 ≤ g ^ (r - 1) := pow_pos (by omega : 0 < g) _; zify [hpos]; ring
          have hlt : g ^ (r - 1) * (d + 1) < g ^ r := by
            have hpow : g ^ r = g ^ (r - 1) * g := by rw [← pow_succ]; congr 1; omega
            rw [hpow]; exact Nat.mul_lt_mul_of_pos_left hd (pow_pos (by omega : 0 < g) _)
          rw [heq, hPhi_add _ r hlt]
          rw [show range r = range ((r - 1) + 1) by congr 1; omega, Finset.sum_range_succ]
          have hlo : ∑ j ∈ range (r - 1), c (gDigit g (g ^ (r - 1) * (d + 1)) j) = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            rw [(gDigit_mul_pow_left hg).1 j (mem_range.mp hj), hc0]
          have hhi : gDigit g (g ^ (r - 1) * (d + 1)) (r - 1) = d + 1 := by
            have h2 := (gDigit_mul_pow_left (k := r - 1) (b := d + 1) hg).2 0
            rw [add_zero] at h2; rw [h2]; unfold gDigit; simp [Nat.mod_eq_of_lt hd]
          rw [hlo, zero_add, hhi]
        rw [hUB_sum, hUB1_sum, hUA_sum, hUA1_sum, hc_top, mul_zero] at hJ
        have hih := ih (by omega)
        push_cast; linarith
  have hc1 : c 1 = 0 := by
    have h := hc_lin (g - 1) (by omega)
    rw [hc_top] at h
    have hne : ((g - 1 : ℕ) : ℤ) ≠ 0 := by omega
    exact (mul_eq_zero.mp h.symm).resolve_left hne
  have hczero : ∀ d < g, c d = 0 := fun d hd => by rw [hc_lin d hd, hc1, mul_zero]
  -- Contradiction with NonCoboundary
  rcases hnc with ⟨u, _, hne⟩
  apply hne
  rw [hPhi_add u (u + 1) (lt_gpow_succ hg u)]
  exact Finset.sum_eq_zero fun j _ => hczero _ (Nat.mod_lt _ (by omega))

/-! ## 4. Lemma `lem:block_kcube_iso`: Boundary-Locked `k`-Cube Isolation for `Φ_r` & `W_{Q,φ}` -/

set_option maxHeartbeats 800000 in
/-- **Paper: D14 §2, Lemma `lem:block_kcube_iso`
(Boundary-Locked `k`-Cube Isolation for Block-Additive & Position-Weighted Functions)**:
For `g ≥ 2`, `r ≥ 2`, `k ≥ 1`, non-coboundary `φ`, `t₀ ∈ [1, g^r)` with `splitJump g r φ t₀ ≠ 0`,
and `1 ≤ p₁ < p₂` with `Nat.Coprime p₂ g`, under the parameter conditions of Lemma `lem:block_kcube_iso`:
1. `Δ_h^{(k)} (Φ_r ∘ (p₁ * ·)) n_B - Δ_h^{(k)} (Φ_r ∘ (p₁ * ·)) n_A = 0`,
2. `Δ_h^{(k)} (Φ_r ∘ (p₂ * ·)) n_B - Δ_h^{(k)} (Φ_r ∘ (p₂ * ·)) n_A = splitJump g r φ t₀ ≠ 0`,
3. For `k = 1` and any position weight `Q : ℕ → ℤ`,
   `(W_{Q,φ}(p₁(n_B+h)) - W_{Q,φ}(p₁ n_B)) - (W_{Q,φ}(p₁(n_A+h)) - W_{Q,φ}(p₁ n_A)) = 0`, and
   `(W_{Q,φ}(p₂(n_B+h)) - W_{Q,φ}(p₂ n_B)) - (W_{Q,φ}(p₂(n_A+h)) - W_{Q,φ}(p₂ n_A))`
   is supported exclusively on windows starting in `[j + q + m, j + q + m + s]`
   (and equals `-splitJump g r φ t₀ * c` when `Q` is constant `c`, giving `-J_φ(t₀) c_{m₁} j^{m₁} + O(j^{m₁-1})`
   for any degree-`m₁` polynomial `Q`). -/
theorem lem_block_kcube_iso {g r k p₁ p₂ t₀ q₀ m s u_top : ℕ}
    (hg : 2 ≤ g) (hr : 2 ≤ r) (hk : 1 ≤ k) (hp₁ : 1 ≤ p₁) (hp12 : p₁ < p₂)
    (hcop : Nat.Coprime p₂ g)
    {φ : (Fin r → ℕ) → ℤ} (hφ0 : φ (fun _ => 0) = 0)
    (_ht₀_nz : splitJump g r φ t₀ ≠ 0)
    (hq₀ : (k + 1) * p₂ < g ^ q₀)
    (hm_ge : r ≤ m) (hm_bd : (k + 1) * p₂ ^ 2 < g ^ (m - (r - 1)))
    (hs_ge : 2 * r + 1 ≤ s)
    (hs_bd : t₀ * g ^ (r - 1) + (g ^ (r - 1) - 1) + 2 < g ^ (s - r))
    (hutop_ge : r ≤ u_top) :
    let U_A := g ^ (r - 1) - 1
    let U_B := t₀ * g ^ (r - 1) + U_A
    let q := q₀ + (r - 1)
    let w₁ := g ^ m / p₂
    ∃ t_A t_B : ℕ, t_A < g ^ s ∧ t_B < g ^ s ∧
      (p₂ * t_A) % g ^ s = U_A ∧ (p₂ * t_B) % g ^ s = U_B ∧
      let z_A := w₁ + t_A * g ^ m
      let z_B := w₁ + t_B * g ^ m
      let y_A := g ^ q * z_A
      let y_B := g ^ q * z_B
      let B_blk := q + m + s + u_top
      (p₂ * (max z_A z_B + k) < g ^ (m + s + u_top - r) →
        ∀ (j n_lo n_hi : ℕ) (h_lo h_hi : Fin k → ℕ),
          n_lo < g ^ j → (∀ idx, h_lo idx < g ^ j) →
          let n_A := n_lo + y_A * g ^ j + n_hi * g ^ (j + B_blk)
          let n_B := n_lo + y_B * g ^ j + n_hi * g ^ (j + B_blk)
          let h : Fin k → ℕ := fun idx => h_lo idx + g ^ (j + q) + h_hi idx * g ^ (j + B_blk)
          kCubeDiff k (fun x => PhiBlock g r φ (p₁ * x)) h n_B -
            kCubeDiff k (fun x => PhiBlock g r φ (p₁ * x)) h n_A = 0 ∧
          kCubeDiff k (fun x => PhiBlock g r φ (p₂ * x)) h n_B -
            kCubeDiff k (fun x => PhiBlock g r φ (p₂ * x)) h n_A = splitJump g r φ t₀ ∧
          (∀ (Q : ℕ → ℤ) (h1_lo h1_hi : ℕ), h1_lo < g ^ j →
            let h1 := h1_lo + g ^ (j + q) + h1_hi * g ^ (j + B_blk)
            ((WPos g r Q φ (p₁ * (n_B + h1)) - WPos g r Q φ (p₁ * n_B)) -
             (WPos g r Q φ (p₁ * (n_A + h1)) - WPos g r Q φ (p₁ * n_A)) = 0) ∧
            ((WPos g r Q φ (p₂ * (n_B + h1)) - WPos g r Q φ (p₂ * n_B)) -
             (WPos g r Q φ (p₂ * (n_A + h1)) - WPos g r Q φ (p₂ * n_A)) =
              ∑ d ∈ range (s - r + 1), Q (j + q + m + d) *
                ((φ (gWin g r (g ^ (r - 1) * (U_B + 1)) (d + (r - 1))) -
                  φ (gWin g r (g ^ (r - 1) * U_B) (d + (r - 1)))) -
                 (φ (gWin g r (g ^ (r - 1) * (U_A + 1)) (d + (r - 1))) -
                  φ (gWin g r (g ^ (r - 1) * U_A) (d + (r - 1)))))))) := by
  intro U_A U_B q w₁
  have hgs_pos : 0 < g ^ s := pow_pos (by omega) s
  have hUA_lt : U_A < g ^ s := by
    have h1 : g ^ (r - 1) ≤ g ^ s := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 1 ≤ g ^ (r - 1) := pow_pos (by omega : 0 < g) _
    dsimp [U_A]; omega
  have hUB_lt : U_B < g ^ s := by
    have h1 : g ^ (s - r) ≤ g ^ s := Nat.pow_le_pow_right (by omega) (by omega)
    dsimp [U_B, U_A]; omega
  have hcop_s : Nat.Coprime p₂ (g ^ s) := hcop.pow_right s
  have hunit : IsUnit (p₂ : ZMod (g ^ s)) := (ZMod.isUnit_iff_coprime p₂ (g ^ s)).mpr hcop_s
  set t_A := (((hunit.unit⁻¹ : (ZMod (g ^ s))ˣ) : ZMod (g ^ s)) * (U_A : ZMod (g ^ s))).val
  set t_B := (((hunit.unit⁻¹ : (ZMod (g ^ s))ˣ) : ZMod (g ^ s)) * (U_B : ZMod (g ^ s))).val
  have htA_lt : t_A < g ^ s := by have : NeZero (g ^ s) := ⟨hgs_pos.ne'⟩; exact ZMod.val_lt _
  have htB_lt : t_B < g ^ s := by have : NeZero (g ^ s) := ⟨hgs_pos.ne'⟩; exact ZMod.val_lt _
  have htA_mod : (p₂ * t_A) % g ^ s = U_A := by
    have : NeZero (g ^ s) := ⟨hgs_pos.ne'⟩
    have hZ : ((p₂ * t_A : ℕ) : ZMod (g ^ s)) = (U_A : ZMod (g ^ s)) := by
      push_cast; dsimp [t_A]; rw [ZMod.natCast_zmod_val, ← mul_assoc]
      have hinv : (p₂ : ZMod (g ^ s)) * ((hunit.unit⁻¹ : (ZMod (g ^ s))ˣ) : ZMod (g ^ s)) = 1 := by simp
      rw [hinv, one_mul]
    have hval := congrArg ZMod.val hZ
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hUA_lt] at hval; exact hval
  have htB_mod : (p₂ * t_B) % g ^ s = U_B := by
    have : NeZero (g ^ s) := ⟨hgs_pos.ne'⟩
    have hZ : ((p₂ * t_B : ℕ) : ZMod (g ^ s)) = (U_B : ZMod (g ^ s)) := by
      push_cast; dsimp [t_B]; rw [ZMod.natCast_zmod_val, ← mul_assoc]
      have hinv : (p₂ : ZMod (g ^ s)) * ((hunit.unit⁻¹ : (ZMod (g ^ s))ˣ) : ZMod (g ^ s)) = 1 := by simp
      rw [hinv, one_mul]
    have hval := congrArg ZMod.val hZ
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hUB_lt] at hval; exact hval
  refine ⟨t_A, t_B, htA_lt, htB_lt, htA_mod, htB_mod, ?_⟩
  intro z_A z_B y_A y_B B_blk htop j n_lo n_hi h_lo h_hi hn_lo hh_lo n_A n_B h
  -- Key arithmetic on w₁ = g^m / p₂:
  -- 1. p₂ * w₁ < g^m (since gcd(p₂, g) = 1 and p₂ ≥ 2, p₂ ∤ g^m!)
  have hp2_ndvd : ¬(p₂ ∣ g ^ m) := by
    intro hdvd
    have h1 := Nat.Coprime.eq_one_of_dvd (hcop.pow_right m) hdvd
    omega
  have hp2_w1_lt : p₂ * w₁ < g ^ m := by
    have hle : p₂ * w₁ ≤ g ^ m := Nat.mul_div_le (g ^ m) p₂
    have hne : p₂ * w₁ ≠ g ^ m := fun heq => hp2_ndvd ⟨w₁, heq.symm⟩
    omega
  have hp2_div0 : p₂ * w₁ / g ^ m = 0 := Nat.div_eq_of_lt hp2_w1_lt
  have hp2_div_pos : ∀ i, 1 ≤ i → i ≤ k → p₂ * (w₁ + i) / g ^ m = 1 := by
    intro i hi1 hik
    have hlo : g ^ m ≤ p₂ * (w₁ + i) := by
      have hdm := Nat.div_add_mod (g ^ m) p₂
      have hmod : g ^ m % p₂ < p₂ := Nat.mod_lt _ (by omega)
      have h1 : p₂ * (w₁ + 1) ≤ p₂ * (w₁ + i) := Nat.mul_le_mul_left p₂ (by omega)
      change p₂ * w₁ + g ^ m % p₂ = g ^ m at hdm
      have : p₂ * (w₁ + 1) = p₂ * w₁ + p₂ := by ring
      omega
    have hhi : p₂ * (w₁ + i) < 2 * g ^ m := by
      have hgm : (k + 1) * p₂ ^ 2 < g ^ m :=
        lt_of_lt_of_le hm_bd (Nat.pow_le_pow_right (by omega) (by omega))
      have hpi : p₂ * i ≤ (k + 1) * p₂ ^ 2 := by nlinarith
      have : p₂ * (w₁ + i) = p₂ * w₁ + p₂ * i := by ring
      omega
    have h1 : p₂ * (w₁ + i) = g ^ m + (p₂ * (w₁ + i) - g ^ m) := by omega
    rw [h1, Nat.add_div_left _ (pow_pos (by omega) m), Nat.div_eq_of_lt (by omega)]
  -- 2. For p₁: p₁ * (w₁ + i) < g^m AND p₁ * (w₁ + i) / g^{m - (r - 1)} is CONSTANT for 0 ≤ i ≤ k!
  have hp1_lt_gm : ∀ i ≤ k, p₁ * (w₁ + i) < g ^ m := by
    intro i hi
    have hgm : (k + 1) * p₂ ^ 2 < g ^ m :=
      lt_of_lt_of_le hm_bd (Nat.pow_le_pow_right (by omega) (by omega))
    have hmul : p₂ * (p₁ * (w₁ + i)) < p₂ * g ^ m := by
      have h1 : p₂ * (p₁ * (w₁ + i)) = p₁ * (p₂ * w₁) + p₂ * p₁ * i := by ring
      rw [h1]
      have h2 : p₁ * (p₂ * w₁) ≤ (p₂ - 1) * g ^ m := Nat.mul_le_mul (by omega) hp2_w1_lt.le
      have h3 : p₂ * p₁ * i ≤ (k + 1) * p₂ ^ 2 := by
        have hpi : p₁ * i ≤ p₂ * (k + 1) := Nat.mul_le_mul hp12.le (by omega)
        have := Nat.mul_le_mul_left p₂ hpi; linarith
      zify [show 1 ≤ p₂ by omega] at h2 h3 hgm ⊢
      nlinarith
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hp1_no_carry : ∀ i ≤ k, p₁ * (w₁ + i) / g ^ (m - (r - 1)) = p₁ * w₁ / g ^ (m - (r - 1)) := by
    intro i hi
    -- Let M = p₁ * w₁ / g^{m - (r - 1)} + 1. Since p₂ ∤ p₁ * g^{r - 1}, |p₂ * M * g^{m-(r-1)} - p₁ * g^m| ≥ g^{m-(r-1)}!
    set D := g ^ (m - (r - 1))
    have hD_pos : 0 < D := pow_pos (by omega) _
    set M := p₁ * w₁ / D + 1
    have hlt_M : p₁ * (w₁ + i) < M * D := by
      -- Since p₂ * M * D ≠ p₁ * g^m (as g^m = g^{r-1} * D and p₂ ∤ p₁ * g^{r-1}):
      have hne : p₂ * M ≠ p₁ * g ^ (r - 1) := by
        intro heq
        have hdvd : p₂ ∣ p₁ * g ^ (r - 1) := ⟨M, heq.symm⟩
        have hdvd1 : p₂ ∣ p₁ := (hcop.pow_right (r - 1)).dvd_of_dvd_mul_right hdvd
        have := Nat.le_of_dvd (by omega) hdvd1
        omega
      -- And p₂ * (p₁ * w₁) < p₂ * (M * D), while p₁ * g^m - p₂ * (p₁ * w₁) = p₁ * (g^m % p₂) < p₁ * p₂
      have hrem_lt : g ^ m - p₂ * w₁ < p₂ := by
        have hdm := Nat.div_add_mod (g ^ m) p₂
        have hmod : g ^ m % p₂ < p₂ := Nat.mod_lt _ (by omega)
        change p₂ * w₁ + g ^ m % p₂ = g ^ m at hdm; omega
      have hpow_m : g ^ m = g ^ (r - 1) * D := by dsimp [D]; rw [← pow_add]; congr 1; omega
      have hM_gt : p₁ * w₁ < M * D := by
        dsimp [M]
        have hdm := Nat.div_add_mod (p₁ * w₁) D
        have hmod : (p₁ * w₁) % D < D := Nat.mod_lt _ hD_pos
        linarith
      -- Must have p₂ * M > p₁ * g^{r-1} or p₂ * M < p₁ * g^{r-1}
      -- Actually p₂ * M * D > p₂ * p₁ * w₁ = p₁ * g^m - p₁ * rem > p₁ * g^m - p₁ * p₂ > p₁ * g^m - D
      -- So p₂ * M ≥ p₁ * g^{r-1} (since both are multiples of 1 and D > p₁ * p₂), hence p₂ * M ≥ p₁ * g^{r-1} + 1!
      have hgt_one : p₁ * g ^ (r - 1) + 1 ≤ p₂ * M := by
        by_contra hle; push Not at hle
        have hlt1 : p₂ * M + 1 ≤ p₁ * g ^ (r - 1) := by omega
        have h1 : p₂ * (M * D) + D ≤ p₁ * g ^ m := by
          rw [hpow_m]; calc p₂ * (M * D) + D = (p₂ * M + 1) * D := by ring
            _ ≤ (p₁ * g ^ (r - 1)) * D := Nat.mul_le_mul_right D hlt1
            _ = p₁ * (g ^ (r - 1) * D) := by ring
        have h2 : p₁ * g ^ m < p₁ * (p₂ * w₁) + p₁ * p₂ := by
          have : g ^ m < p₂ * w₁ + p₂ := by omega
          nlinarith
        have h3 : p₁ * (p₂ * w₁) < p₂ * (M * D) := by
          calc p₁ * (p₂ * w₁) = p₂ * (p₁ * w₁) := by ring
            _ < p₂ * (M * D) := Nat.mul_lt_mul_of_pos_left hM_gt (by omega)
        have h4 : p₁ * p₂ < D := by dsimp [D]; nlinarith [hm_bd]
        omega
      -- Therefore p₂ * (M * D) ≥ p₁ * g^m + D > p₁ * (p₂ * w₁) + p₂ * p₁ * i = p₂ * (p₁ * (w₁ + i))!
      have hmul : p₂ * (p₁ * (w₁ + i)) < p₂ * (M * D) := by
        have h1 : p₁ * g ^ m + D ≤ p₂ * (M * D) := by
          rw [hpow_m]; calc p₁ * (g ^ (r - 1) * D) + D = (p₁ * g ^ (r - 1) + 1) * D := by ring
            _ ≤ (p₂ * M) * D := Nat.mul_le_mul_right D hgt_one
            _ = p₂ * (M * D) := by ring
        have h2 : p₂ * p₁ * i < D := by
          have hpi : p₁ * i ≤ p₂ * (k + 1) := Nat.mul_le_mul hp12.le (by omega)
          have h3 : p₂ * p₁ * i ≤ (k + 1) * p₂ ^ 2 := by have := Nat.mul_le_mul_left p₂ hpi; linarith
          dsimp [D]; omega
        have h3 : p₂ * (p₁ * (w₁ + i)) = p₁ * (p₂ * w₁) + p₂ * p₁ * i := by ring
        have h4 : p₁ * (p₂ * w₁) ≤ p₁ * g ^ m := Nat.mul_le_mul_left p₁ hp2_w1_lt.le
        omega
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hge_M : (p₁ * w₁ / D) * D ≤ p₁ * (w₁ + i) :=
      le_trans (Nat.div_mul_le_self (p₁ * w₁) D) (Nat.mul_le_mul_left p₁ (Nat.le_add_right w₁ i))
    have h1 : p₁ * (w₁ + i) = D * (p₁ * w₁ / D) + (p₁ * (w₁ + i) - D * (p₁ * w₁ / D)) := by
      rw [mul_comm D]; omega
    have hsub_lt : p₁ * (w₁ + i) - D * (p₁ * w₁ / D) < D := by
      dsimp [M] at hlt_M
      have hmul : (p₁ * w₁ / D + 1) * D = D * (p₁ * w₁ / D) + D := by ring
      omega
    rw [h1, Nat.mul_add_div hD_pos, Nat.div_eq_of_lt hsub_lt, add_zero]
  -- Exact weighted difference formula for any Q, any p ≤ p₂, any cnt ≤ k!
  -- Actually, even simpler: for ANY fixed L_lo < g^{j + q₀}, H_hi, cnt ≤ k, and ANY Q : ℕ → ℤ,
  -- WPos g r Q φ (L_lo + p * (z_B + cnt) * g^{j+q} + H_hi * g^{j+B_blk}) -
  -- WPos g r Q φ (L_lo + p * (z_A + cnt) * g^{j+q} + H_hi * g^{j+B_blk})
  -- depends ONLY on i ∈ [j + q - (r - 1), j + B_blk - r]!
  -- Because for i < j + q₀: both equal Q i * φ (gWin L_lo i) (cancel!);
  -- for j + q₀ ≤ i < j + q - (r - 1): both equal 0 (since q = q₀ + r - 1, this range is empty!);
  -- for j + B_blk - r < i: for every idx : Fin r, either i + idx < j + B_blk (both digits 0, since i + idx ≥ j + B_blk - r!) or i + idx ≥ j + B_blk (both digits = gDigit H_hi)! So the ENTIRE window cancels!
  have hW_diff_window : ∀ (Q : ℕ → ℤ) (p : ℕ), p ≤ p₂ →
      ∀ (cnt : ℕ), cnt ≤ k → ∀ (L_lo H_hi : ℕ), L_lo < g ^ (j + q₀) →
      WPos g r Q φ (L_lo + p * (z_B + cnt) * g ^ (j + q) + H_hi * g ^ (j + B_blk)) -
      WPos g r Q φ (L_lo + p * (z_A + cnt) * g ^ (j + q) + H_hi * g ^ (j + B_blk)) =
      ∑ d ∈ range (m + s + u_top),
        Q (j + q - (r - 1) + d) *
          (φ (gWin g r (g ^ (r - 1) * (p * (z_B + cnt))) d) -
           φ (gWin g r (g ^ (r - 1) * (p * (z_A + cnt))) d)) := by
    intro Q p hp cnt hcnt L_lo H_hi hL_lt
    set X_A := L_lo + p * (z_A + cnt) * g ^ (j + q) + H_hi * g ^ (j + B_blk)
    set X_B := L_lo + p * (z_B + cnt) * g ^ (j + q) + H_hi * g ^ (j + B_blk)
    set N := max X_A X_B + 1 + (j + B_blk)
    have hXA_lt : X_A < g ^ N := lt_of_lt_of_le (lt_gpow_succ hg X_A) (Nat.pow_le_pow_right (by omega) (by omega))
    have hXB_lt : X_B < g ^ N := lt_of_lt_of_le (lt_gpow_succ hg X_B) (Nat.pow_le_pow_right (by omega) (by omega))
    rw [WPos_eq_sum_range hg hφ0 hXB_lt, WPos_eq_sum_range hg hφ0 hXA_lt, ← Finset.sum_sub_distrib]
    have hmid_lt : ∀ z ≤ max z_A z_B, L_lo + p * (z + cnt) * g ^ (j + q) < g ^ (j + B_blk - r) := by
      intro z hz
      have hpz : p * (z + cnt) < g ^ (m + s + u_top - r) :=
        lt_of_le_of_lt (Nat.mul_le_mul hp (Nat.add_le_add hz hcnt)) htop
      have hpow : g ^ (j + B_blk - r) = g ^ (m + s + u_top - r) * g ^ (j + q) := by
        rw [← pow_add]; congr 1; dsimp [B_blk, q]; omega
      have hL_lt2 : L_lo < g ^ (j + q) :=
        lt_of_lt_of_le hL_lt (Nat.pow_le_pow_right (by omega) (by dsimp [q]; omega))
      rw [hpow]
      have : (p * (z + cnt) + 1) * g ^ (j + q) ≤ g ^ (m + s + u_top - r) * g ^ (j + q) :=
        Nat.mul_le_mul_right _ hpz
      nlinarith
    have hwin_eq_out : ∀ i, i < j + q₀ ∨ j + B_blk - r < i → gWin g r X_B i = gWin g r X_A i := by
      intro i hi
      ext idx; unfold gWin
      have hdig : ∀ z ≤ max z_A z_B, ∀ pos,
          (pos < j + q → gDigit g (L_lo + p * (z + cnt) * g ^ (j + q) + H_hi * g ^ (j + B_blk)) pos = gDigit g L_lo pos) ∧
          (j + B_blk - r ≤ pos → pos < j + B_blk → gDigit g (L_lo + p * (z + cnt) * g ^ (j + q) + H_hi * g ^ (j + B_blk)) pos = 0) ∧
          (j + B_blk ≤ pos → gDigit g (L_lo + p * (z + cnt) * g ^ (j + q) + H_hi * g ^ (j + B_blk)) pos = gDigit g H_hi (pos - (j + B_blk))) := by
        intro z hz pos
        have hm1 := hmid_lt z hz
        have hm2 : L_lo + p * (z + cnt) * g ^ (j + q) < g ^ (j + B_blk) :=
          lt_of_lt_of_le hm1 (Nat.pow_le_pow_right (by omega) (by omega))
        have hL2 : L_lo < g ^ (j + q) := lt_of_lt_of_le hL_lt (Nat.pow_le_pow_right (by omega) (by dsimp [q]; omega))
        refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 => ?_⟩
        · rw [(gDigit_add_mul_pow hg hm2).1 pos (by dsimp [B_blk, q] at h1 ⊢; omega),
            (gDigit_add_mul_pow hg hL2).1 pos h1]
        · rw [(gDigit_add_mul_pow hg hm2).1 pos h2]
          exact gDigit_eq_zero_of_lt (lt_of_lt_of_le hm1 (Nat.pow_le_pow_right (by omega) h1))
        · have heq : pos = (j + B_blk) + (pos - (j + B_blk)) := by omega
          conv_lhs => rw [heq]
          exact (gDigit_add_mul_pow hg hm2).2 _
      rcases hi with hlo | hhi
      · rw [(hdig z_B (le_max_right _ _) _).1 (by dsimp [q]; omega),
            (hdig z_A (le_max_left _ _) _).1 (by dsimp [q]; omega)]
      · by_cases hlt : i + idx.val < j + B_blk
        · rw [(hdig z_B (le_max_right _ _) _).2.1 (by omega) hlt,
              (hdig z_A (le_max_left _ _) _).2.1 (by omega) hlt]
        · rw [(hdig z_B (le_max_right _ _) _).2.2 (by omega),
              (hdig z_A (le_max_left _ _) _).2.2 (by omega)]
    -- Keep only i ∈ Ico (j + q₀) (j + B_blk - r + 1), which has length m + s + u_top!
    have hsub : Ico (j + q₀) (j + B_blk - r + 1) ⊆ range N := by
      intro i hi; rw [mem_Ico] at hi; rw [mem_range]; omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_bij (fun i _ => i - (j + q₀)) ?_ ?_ ?_ ?_
      · intro i hi; rw [mem_Ico] at hi; rw [mem_range]; dsimp [B_blk, q] at hi ⊢; omega
      · intro i₁ h₁ i₂ h₂ heq; rw [mem_Ico] at h₁ h₂; omega
      · intro d hd; rw [mem_range] at hd
        refine ⟨j + q₀ + d, by rw [mem_Ico]; dsimp [B_blk, q]; omega, by omega⟩
      · intro i hi; rw [mem_Ico] at hi
        have hq0_eq : j + q - (r - 1) = j + q₀ := by dsimp [q]; omega
        have hi_eq : j + q - (r - 1) + (i - (j + q₀)) = i := by omega
        rw [hi_eq, ← mul_sub]
        congr 1
        have hwin_mid : ∀ z ≤ max z_A z_B,
            gWin g r (L_lo + p * (z + cnt) * g ^ (j + q) + H_hi * g ^ (j + B_blk)) i =
            gWin g r (g ^ (r - 1) * (p * (z + cnt))) (i - (j + q₀)) := by
          intro z hz; ext idx; unfold gWin
          have hm2 : L_lo + p * (z + cnt) * g ^ (j + q) < g ^ (j + B_blk) :=
            lt_of_lt_of_le (hmid_lt z hz) (Nat.pow_le_pow_right (by omega) (by omega))
          have hL2 : L_lo < g ^ (j + q) := lt_of_lt_of_le hL_lt (Nat.pow_le_pow_right (by omega) (by dsimp [q]; omega))
          rw [(gDigit_add_mul_pow hg hm2).1 (i + idx.val) (by omega)]
          by_cases hlt : i + idx.val < j + q
          · rw [(gDigit_add_mul_pow hg hL2).1 _ hlt,
              gDigit_eq_zero_of_lt (lt_of_lt_of_le hL_lt (Nat.pow_le_pow_right (by omega) (by omega))),
              (gDigit_mul_pow_left hg).1 _ (by dsimp [q] at hlt; omega)]
          · push Not at hlt
            have heq1 : i + idx.val = (j + q) + (i + idx.val - (j + q)) := by omega
            have heq2 : i - (j + q₀) + idx.val = (r - 1) + (i + idx.val - (j + q)) := by dsimp [q] at hlt ⊢; omega
            rw [heq2, (gDigit_mul_pow_left hg).2]
            conv_lhs => rw [heq1]
            exact (gDigit_add_mul_pow hg hL2).2 _
        rw [hwin_mid z_B (le_max_right _ _), hwin_mid z_A (le_max_left _ _)]
    · intro i _ hi
      rw [mem_Ico] at hi
      have hout : i < j + q₀ ∨ j + B_blk - r < i := by omega
      rw [hwin_eq_out i hout, sub_self]
  -- Now prove the p₁ and p₂ window identities!
  -- First, for p₁: for any cnt ≤ k, gWin(g^{r-1} p₁ (z_B + cnt)) d - gWin(g^{r-1} p₁ (z_A + cnt)) d is INDEPENDENT of cnt!
  have hp1_indep : ∀ (Q : ℕ → ℤ) (cnt : ℕ), cnt ≤ k →
      ∑ d ∈ range (m + s + u_top),
        Q (j + q - (r - 1) + d) *
          (φ (gWin g r (g ^ (r - 1) * (p₁ * (z_B + cnt))) d) -
           φ (gWin g r (g ^ (r - 1) * (p₁ * (z_A + cnt))) d)) =
      ∑ d ∈ range (m + s + u_top),
        Q (j + q - (r - 1) + d) *
          (φ (gWin g r (g ^ (r - 1) * (p₁ * z_B)) d) -
           φ (gWin g r (g ^ (r - 1) * (p₁ * z_A)) d)) := by
    intro Q cnt hcnt
    refine Finset.sum_congr rfl fun d _ => ?_
    -- Split at d < m vs d ≥ m
    by_cases hd : d < m
    · -- Below bit m: p₁*(z_⋄ + cnt) = p₁*(w₁ + cnt) + p₁*t_⋄*g^m, so digits < m are indep of ⋄!
      have heq : gWin g r (g ^ (r - 1) * (p₁ * (z_B + cnt))) d = gWin g r (g ^ (r - 1) * (p₁ * (z_A + cnt))) d := by
        ext idx; unfold gWin
        by_cases h1 : d + idx.val < r - 1
        · rw [(gDigit_mul_pow_left hg).1 _ h1, (gDigit_mul_pow_left hg).1 _ h1]
        · have heq' : d + idx.val = (r - 1) + (d + idx.val - (r - 1)) := by omega
          rw [heq', (gDigit_mul_pow_left hg).2, (gDigit_mul_pow_left hg).2]
          have hB : p₁ * (z_B + cnt) = p₁ * (w₁ + cnt) + (p₁ * t_B) * g ^ m := by dsimp [z_B]; ring
          have hA : p₁ * (z_A + cnt) = p₁ * (w₁ + cnt) + (p₁ * t_A) * g ^ m := by dsimp [z_A]; ring
          rw [hB, hA, (gDigit_add_mul_pow hg (hp1_lt_gm cnt hcnt)).1 _ (by omega),
              (gDigit_add_mul_pow hg (hp1_lt_gm cnt hcnt)).1 _ (by omega)]
      have heq0 : gWin g r (g ^ (r - 1) * (p₁ * z_B)) d = gWin g r (g ^ (r - 1) * (p₁ * z_A)) d := by
        ext idx; unfold gWin
        by_cases h1 : d + idx.val < r - 1
        · rw [(gDigit_mul_pow_left hg).1 _ h1, (gDigit_mul_pow_left hg).1 _ h1]
        · have heq' : d + idx.val = (r - 1) + (d + idx.val - (r - 1)) := by omega
          rw [heq', (gDigit_mul_pow_left hg).2, (gDigit_mul_pow_left hg).2]
          have hB : p₁ * z_B = p₁ * w₁ + (p₁ * t_B) * g ^ m := by dsimp [z_B]; ring
          have hA : p₁ * z_A = p₁ * w₁ + (p₁ * t_A) * g ^ m := by dsimp [z_A]; ring
          have hp1_0 : p₁ * w₁ < g ^ m := by simpa using hp1_lt_gm 0 (Nat.zero_le k)
          rw [hB, hA, (gDigit_add_mul_pow hg hp1_0).1 _ (by omega),
              (gDigit_add_mul_pow hg hp1_0).1 _ (by omega)]
      rw [heq, heq0, sub_self, sub_self]
    · -- d ≥ m: digits ≥ m - (r - 1) of p₁*(z_⋄ + cnt) are INDEPENDENT of cnt!
      push Not at hd
      have hwin_indep : ∀ t : ℕ,
          gWin g r (g ^ (r - 1) * (p₁ * (w₁ + t * g ^ m + cnt))) d =
          gWin g r (g ^ (r - 1) * (p₁ * (w₁ + t * g ^ m))) d := by
        intro t; ext idx; unfold gWin
        have hpos : r - 1 ≤ d + idx.val := by omega
        have heq' : d + idx.val = (r - 1) + (d + idx.val - (r - 1)) := by omega
        rw [heq', (gDigit_mul_pow_left hg).2, (gDigit_mul_pow_left hg).2]
        set D := g ^ (m - (r - 1))
        have hpow_m : g ^ m = g ^ (r - 1) * D := by dsimp [D]; rw [← pow_add]; congr 1; omega
        have hsplit1 : p₁ * (w₁ + t * g ^ m + cnt) =
            (p₁ * (w₁ + cnt)) % D + (p₁ * (w₁ + cnt) / D + p₁ * t * g ^ (r - 1)) * D := by
          have hdm := Nat.div_add_mod (p₁ * (w₁ + cnt)) D
          have h1 : p₁ * (w₁ + t * g ^ m + cnt) = p₁ * (w₁ + cnt) + (p₁ * t * g ^ (r - 1)) * D := by
            rw [hpow_m]; ring
          linarith
        have hsplit0 : p₁ * (w₁ + t * g ^ m) =
            (p₁ * w₁) % D + (p₁ * w₁ / D + p₁ * t * g ^ (r - 1)) * D := by
          have hdm := Nat.div_add_mod (p₁ * w₁) D
          have h1 : p₁ * (w₁ + t * g ^ m) = p₁ * w₁ + (p₁ * t * g ^ (r - 1)) * D := by
            rw [hpow_m]; ring
          linarith
        have hge : m - (r - 1) ≤ d + idx.val - (r - 1) := by omega
        have hpos' : d + idx.val - (r - 1) = (m - (r - 1)) + (d + idx.val - m) := by omega
        rw [hsplit1, hsplit0, hp1_no_carry cnt hcnt]
        conv_lhs => rw [hpos']
        conv_rhs => rw [hpos']
        rw [(gDigit_add_mul_pow hg (Nat.mod_lt _ (pow_pos (by omega) _))).2,
            (gDigit_add_mul_pow hg (Nat.mod_lt _ (pow_pos (by omega) _))).2]
      dsimp only [z_A, z_B]
      rw [hwin_indep t_B, hwin_indep t_A]
  -- Second, for p₂: exact window evaluation for cnt = 0 and 1 ≤ cnt ≤ k!
  have hp2_diff : ∀ (Q : ℕ → ℤ) (cnt : ℕ), 1 ≤ cnt → cnt ≤ k →
      (∑ d ∈ range (m + s + u_top),
        Q (j + q - (r - 1) + d) *
          (φ (gWin g r (g ^ (r - 1) * (p₂ * (z_B + cnt))) d) -
           φ (gWin g r (g ^ (r - 1) * (p₂ * (z_A + cnt))) d))) -
      (∑ d ∈ range (m + s + u_top),
        Q (j + q - (r - 1) + d) *
          (φ (gWin g r (g ^ (r - 1) * (p₂ * z_B)) d) -
           φ (gWin g r (g ^ (r - 1) * (p₂ * z_A)) d))) =
      ∑ d ∈ range (s - r + 1), Q (j + q + m + d) *
        ((φ (gWin g r (g ^ (r - 1) * (U_B + 1)) (d + (r - 1))) -
          φ (gWin g r (g ^ (r - 1) * U_B) (d + (r - 1)))) -
         (φ (gWin g r (g ^ (r - 1) * (U_A + 1)) (d + (r - 1))) -
          φ (gWin g r (g ^ (r - 1) * U_A) (d + (r - 1))))) := by
    intro Q cnt hcnt1 hcntk
    rw [← Finset.sum_sub_distrib]
    -- Show that for d < m + (r - 1) OR d ≥ m + s: the summand is 0!
    -- Wait: let's check d in [m, m + r - 1) (straddling bit m):
    -- Both U_A and U_B end in (g-1)^{r-1} (their bottom r-1 digits are g-1), and both U_A+1 and U_B+1 end in 0^{r-1}!
    -- So at ANY d < m + (r - 1) (i.e. window starts below bit m, ends at bit d + r - 1 < m + 2(r - 1)):
    -- Wait: in g^{r-1} * (p₂ * (z_⋄ + cnt)), bit m of p₂*(z_⋄+cnt) is at position m + (r - 1)!
    -- So a window starting at d spans [d, d + r - 1]:
    -- - If d + r - 1 < m + (r - 1), i.e., d < m: ALL digits are below bit m of p₂*(z_⋄+cnt), independent of ⋄! Cancels!
    -- - If m ≤ d < m + (r - 1): the digits below m + (r - 1) are independent of ⋄; the digits in [m + (r - 1), d + r - 1]
    --   are digits [0, d - m] (strictly < r - 1) of p₂ * t_⋄ + δ (where δ = 0 if cnt=0 else 1),
    --   which are ALL (g - 1) for δ = 0 and ALL 0 for δ = 1 — INDEPENDENT of ⋄ ∈ {A, B}!! So cancels!
    -- - If d ≥ m + s: p₂ * t_⋄ + δ = (U_⋄ + δ) + (p₂ * t_⋄ / g^s) * g^s.
    --   WAIT A MINUTE!! What about (p₂ * t_⋄ / g^s) * g^s above bit m + s?!
    --   Since U_⋄ + 1 < g^{s - r} < g^s, adding δ ∈ {0, 1} sends ZERO carry into bit s!
    --   So ALL digits ≥ m + s of p₂ * (z_⋄ + cnt) are INDEPENDENT of cnt (equal for cnt and 0)!
    --   So the difference between cnt and 0 cancels identically for ALL d ≥ m + s!!
    --   AND for m + (r - 1) ≤ d < m + s: what if d ≥ m + s - (r - 1) + 1? No, for d ≥ m + s - r + 1 + (r - 1) = m + s,
    --   wait: if d ∈ [m + s - r + 1, m + s), the window [d, d + r - 1] straddles bit m + s of g^{r-1} * X?
    --   NO! Bit m + s of p₂ * (z_⋄ + cnt) is at position m + s + (r - 1)!
    --   So for d ∈ [m + (r - 1), m + s], the window ends at d + r - 1 ≤ m + s + r - 1!
    --   Wait: if d = m + s, d + r - 1 = m + s + r - 1, which hits bit m + s of p₂*(z_⋄+cnt)!
    --   Let's check carefully:
    --   In g^{r-1} * p₂ * (z_⋄ + cnt), bit k of p₂ * (z_⋄ + cnt) is at position (r - 1) + k.
    --   Bit m of p₂ * (z_⋄ + cnt) is at position (r - 1) + m.
    --   Bit m + (s - r) of p₂ * (z_⋄ + cnt) is at position (r - 1) + m + (s - r) = m + s - 1.
    --   Bit m + s of p₂ * (z_⋄ + cnt) is at position (r - 1) + m + s!
    --   Since U_⋄ + 1 < g^{s - r}, ALL digits of U_⋄ + δ in [s - r, s) are ZERO!
    --   So in g^{r-1} * p₂ * (z_⋄ + cnt), ALL digits in [m + s - 1, m + s + r - 1) are ZERO (for BOTH δ = 0 and δ = 1)!
    --   Hence for EVERY d ≥ m + s: the window [d, d + r - 1] lies in [m + s, ∞), where digits in [m + s, m + s + r - 1) are 0
    --   and digits ≥ m + s + r - 1 are from p₂ * t_⋄ / g^s (INDEPENDENT of δ ∈ {0, 1})!!
    --   So for EVERY d ≥ m + s, gWin(cnt) = gWin(0) for BOTH A and B! Thus the difference is 0!
    --   And for d ∈ [m + (r - 1), m + s): write d = m + (r - 1) + d' with 0 ≤ d' < s - (r - 1) = s - r + 1!
    --   Then the window [d, d + r - 1] lies in [m + (r - 1), m + s + r - 2], which corresponds to digits [d', d' + r - 1]
    --   (all < s!) of U_⋄ + δ!
    --   And j + q - (r - 1) + (m + (r - 1) + d') = j + q + m + d'!
    --   EXACT MATCH WITH `range (s - r + 1)` and `Q (j + q + m + d')`!!
    have hdig_p2 : ∀ (t U : ℕ), (p₂ * t) % g ^ s = U → U + 2 < g ^ (s - r) →
        ∀ (δ : ℕ), δ ≤ 1 →
        ∀ (pos : ℕ),
          (pos < m → gDigit g (p₂ * (w₁ + t * g ^ m) + δ * g ^ m) pos = gDigit g (p₂ * w₁) pos) ∧
          (m ≤ pos → pos < m + s → gDigit g (p₂ * (w₁ + t * g ^ m) + δ * g ^ m) pos = gDigit g (U + δ) (pos - m)) ∧
          (m + s ≤ pos → gDigit g (p₂ * (w₁ + t * g ^ m) + δ * g ^ m) pos = gDigit g (p₂ * t / g ^ s) (pos - (m + s))) := by
      intro t U hmod hU δ hδ pos
      have h1 : p₂ * (w₁ + t * g ^ m) + δ * g ^ m = p₂ * w₁ + (p₂ * t + δ) * g ^ m := by ring
      have hU_lt : U + δ < g ^ s := by
        have : g ^ (s - r) ≤ g ^ s := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have h2 : p₂ * t + δ = (U + δ) + (p₂ * t / g ^ s) * g ^ s := by
        have hdm := Nat.div_add_mod (p₂ * t) (g ^ s)
        rw [hmod] at hdm; linarith
      refine ⟨fun hlt => ?_, fun hlo hhi => ?_, fun hge => ?_⟩
      · rw [h1, (gDigit_add_mul_pow hg hp2_w1_lt).1 pos hlt]
      · rw [h1]
        have heq : pos = m + (pos - m) := by omega
        conv_lhs => rw [heq]
        rw [(gDigit_add_mul_pow hg hp2_w1_lt).2, h2, (gDigit_add_mul_pow hg hU_lt).1 _ (by omega)]
      · rw [h1]
        have heq : pos = m + (pos - m) := by omega
        conv_lhs => rw [heq]
        rw [(gDigit_add_mul_pow hg hp2_w1_lt).2, h2]
        have heq2 : pos - m = s + (pos - (m + s)) := by omega
        conv_lhs => rw [heq2]
        rw [(gDigit_add_mul_pow hg hU_lt).2]
    -- Also for p₂ * (z_⋄ + cnt): it equals (p₂ * (w₁ + cnt)) % g^m + (p₂ * t_⋄ + 1) * g^m!
    have hdig_p2_cnt : ∀ (t U : ℕ), (p₂ * t) % g ^ s = U → U + 2 < g ^ (s - r) →
        ∀ (pos : ℕ),
          (pos < m → gDigit g (p₂ * (w₁ + t * g ^ m + cnt)) pos = gDigit g (p₂ * (w₁ + cnt) % g ^ m) pos) ∧
          (m ≤ pos → pos < m + s → gDigit g (p₂ * (w₁ + t * g ^ m + cnt)) pos = gDigit g (U + 1) (pos - m)) ∧
          (m + s ≤ pos → gDigit g (p₂ * (w₁ + t * g ^ m + cnt)) pos = gDigit g (p₂ * t / g ^ s) (pos - (m + s))) := by
      intro t U hmod hU pos
      have hdm := Nat.div_add_mod (p₂ * (w₁ + cnt)) (g ^ m)
      rw [hp2_div_pos cnt hcnt1 hcntk, mul_one] at hdm
      have h1 : p₂ * (w₁ + t * g ^ m + cnt) = (p₂ * (w₁ + cnt) % g ^ m) + (p₂ * t + 1) * g ^ m := by
        have : p₂ * (w₁ + t * g ^ m + cnt) = p₂ * (w₁ + cnt) + (p₂ * t) * g ^ m := by ring
        linarith
      have hrem_lt : p₂ * (w₁ + cnt) % g ^ m < g ^ m := Nat.mod_lt _ (pow_pos (by omega) m)
      have hU_lt : U + 1 < g ^ s := by
        have : g ^ (s - r) ≤ g ^ s := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have h2 : p₂ * t + 1 = (U + 1) + (p₂ * t / g ^ s) * g ^ s := by
        have hdm2 := Nat.div_add_mod (p₂ * t) (g ^ s)
        rw [hmod] at hdm2; linarith
      refine ⟨fun hlt => ?_, fun hlo hhi => ?_, fun hge => ?_⟩
      · rw [h1, (gDigit_add_mul_pow hg hrem_lt).1 pos hlt]
      · rw [h1]
        have heq : pos = m + (pos - m) := by omega
        conv_lhs => rw [heq]
        rw [(gDigit_add_mul_pow hg hrem_lt).2, h2, (gDigit_add_mul_pow hg hU_lt).1 _ (by omega)]
      · rw [h1]
        have heq : pos = m + (pos - m) := by omega
        conv_lhs => rw [heq]
        rw [(gDigit_add_mul_pow hg hrem_lt).2, h2]
        have heq2 : pos - m = s + (pos - (m + s)) := by omega
        conv_lhs => rw [heq2]
        rw [(gDigit_add_mul_pow hg hU_lt).2]
    have hUA_bd : U_A + 2 < g ^ (s - r) := by dsimp [U_A, U_B] at hs_bd ⊢; omega
    have hUB_bd : U_B + 2 < g ^ (s - r) := hs_bd
    -- Bottom r-1 digits of U_B match U_A (and U_B+1 match U_A+1)
    have hU_bot0 : ∀ idx < r - 1, gDigit g U_B idx = gDigit g U_A idx := by
      intro idx hidx; dsimp [U_B]
      rw [add_comm]
      exact (gDigit_add_mul_pow hg (by have := pow_pos (by omega : 0 < g) (r - 1); dsimp [U_A]; omega)).1 idx hidx
    have hU_bot1 : ∀ idx < r - 1, gDigit g (U_B + 1) idx = gDigit g (U_A + 1) idx := by
      intro idx hidx
      have h1 : U_B + 1 = 0 + (t₀ + 1) * g ^ (r - 1) := by
        dsimp [U_B, U_A]; have hpos : 1 ≤ g ^ (r - 1) := pow_pos (by omega : 0 < g) _; zify [hpos]; ring
      have h2 : U_A + 1 = 0 + 1 * g ^ (r - 1) := by
        dsimp [U_A]; have hpos : 1 ≤ g ^ (r - 1) := pow_pos (by omega : 0 < g) _; zify [hpos]; ring
      rw [h1, h2, (gDigit_add_mul_pow hg (pow_pos (by omega) _)).1 idx hidx,
          (gDigit_add_mul_pow hg (pow_pos (by omega) _)).1 idx hidx]
    -- Restrict sum to Ico (m + (r - 1)) (m + s)
    have hsub : Ico (m + (r - 1)) (m + s) ⊆ range (m + s + u_top) := by
      intro d hd; rw [mem_Ico] at hd; rw [mem_range]; omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_bij (fun d _ => d - (m + (r - 1))) ?_ ?_ ?_ ?_
      · intro d hd; rw [mem_Ico] at hd; rw [mem_range]; omega
      · intro d₁ h₁ d₂ h₂ heq; rw [mem_Ico] at h₁ h₂; omega
      · intro d' hd'; rw [mem_range] at hd'
        refine ⟨m + (r - 1) + d', by rw [mem_Ico]; omega, by omega⟩
      · intro d hd; rw [mem_Ico] at hd
        have hQ_idx : j + q - (r - 1) + d = j + q + m + (d - (m + (r - 1))) := by dsimp [q]; omega
        rw [hQ_idx, ← mul_sub]
        congr 1
        have hwin_eq1 : ∀ (t U : ℕ), (p₂ * t) % g ^ s = U → U + 2 < g ^ (s - r) →
            gWin g r (g ^ (r - 1) * (p₂ * (w₁ + t * g ^ m + cnt))) d =
            gWin g r (g ^ (r - 1) * (U + 1)) (d - (m + (r - 1)) + (r - 1)) := by
          intro t U hmod hU; ext idx; unfold gWin
          have heq1 : d + idx.val = (r - 1) + (d + idx.val - (r - 1)) := by omega
          have heq2 : d - (m + (r - 1)) + (r - 1) + idx.val = (r - 1) + (d + idx.val - (m + (r - 1))) := by omega
          rw [heq1, heq2, (gDigit_mul_pow_left hg).2, (gDigit_mul_pow_left hg).2,
            (hdig_p2_cnt t U hmod hU _).2.1 (by omega) (by omega)]
          congr 1; omega
        have hwin_eq0 : ∀ (t U : ℕ), (p₂ * t) % g ^ s = U → U + 2 < g ^ (s - r) →
            gWin g r (g ^ (r - 1) * (p₂ * (w₁ + t * g ^ m))) d =
            gWin g r (g ^ (r - 1) * U) (d - (m + (r - 1)) + (r - 1)) := by
          intro t U hmod hU; ext idx; unfold gWin
          have heq1 : d + idx.val = (r - 1) + (d + idx.val - (r - 1)) := by omega
          have heq2 : d - (m + (r - 1)) + (r - 1) + idx.val = (r - 1) + (d + idx.val - (m + (r - 1))) := by omega
          rw [heq1, heq2, (gDigit_mul_pow_left hg).2, (gDigit_mul_pow_left hg).2]
          have h := (hdig_p2 t U hmod hU 0 (Nat.zero_le 1) (d + idx.val - (r - 1))).2.1 (by omega) (by omega)
          simp only [zero_mul, add_zero] at h
          rw [h]; congr 1; omega
        dsimp only [z_A, z_B]
        rw [hwin_eq1 t_B U_B htB_mod hUB_bd, hwin_eq1 t_A U_A htA_mod hUA_bd,
            hwin_eq0 t_B U_B htB_mod hUB_bd, hwin_eq0 t_A U_A htA_mod hUA_bd]
        ring
    · intro d hd_mem hd_not
      rw [mem_Ico] at hd_not
      by_cases hlo : d < m + (r - 1)
      · -- d < m + (r - 1): both (cnt) and (0) cancel between B and A!
        have heq1 : gWin g r (g ^ (r - 1) * (p₂ * (z_B + cnt))) d = gWin g r (g ^ (r - 1) * (p₂ * (z_A + cnt))) d := by
          ext idx; unfold gWin
          by_cases h1 : d + idx.val < r - 1
          · rw [(gDigit_mul_pow_left hg).1 _ h1, (gDigit_mul_pow_left hg).1 _ h1]
          · have heq' : d + idx.val = (r - 1) + (d + idx.val - (r - 1)) := by omega
            rw [heq', (gDigit_mul_pow_left hg).2, (gDigit_mul_pow_left hg).2]
            dsimp only [z_A, z_B]
            by_cases h2 : d + idx.val - (r - 1) < m
            · rw [(hdig_p2_cnt t_B U_B htB_mod hUB_bd _).1 h2, (hdig_p2_cnt t_A U_A htA_mod hUA_bd _).1 h2]
            · rw [(hdig_p2_cnt t_B U_B htB_mod hUB_bd _).2.1 (by omega) (by omega),
                  (hdig_p2_cnt t_A U_A htA_mod hUA_bd _).2.1 (by omega) (by omega)]
              exact hU_bot1 _ (by omega)
        have heq0 : gWin g r (g ^ (r - 1) * (p₂ * z_B)) d = gWin g r (g ^ (r - 1) * (p₂ * z_A)) d := by
          ext idx; unfold gWin
          by_cases h1 : d + idx.val < r - 1
          · rw [(gDigit_mul_pow_left hg).1 _ h1, (gDigit_mul_pow_left hg).1 _ h1]
          · have heq' : d + idx.val = (r - 1) + (d + idx.val - (r - 1)) := by omega
            rw [heq', (gDigit_mul_pow_left hg).2, (gDigit_mul_pow_left hg).2]
            dsimp only [z_A, z_B]
            by_cases h2 : d + idx.val - (r - 1) < m
            · have hB := (hdig_p2 t_B U_B htB_mod hUB_bd 0 (Nat.zero_le 1) (d + idx.val - (r - 1))).1 h2
              have hA := (hdig_p2 t_A U_A htA_mod hUA_bd 0 (Nat.zero_le 1) (d + idx.val - (r - 1))).1 h2
              simp only [zero_mul, add_zero] at hB hA; rw [hB, hA]
            · have hB := (hdig_p2 t_B U_B htB_mod hUB_bd 0 (Nat.zero_le 1) (d + idx.val - (r - 1))).2.1 (by omega) (by omega)
              have hA := (hdig_p2 t_A U_A htA_mod hUA_bd 0 (Nat.zero_le 1) (d + idx.val - (r - 1))).2.1 (by omega) (by omega)
              simp only [zero_mul, add_zero] at hB hA; rw [hB, hA]
              exact hU_bot0 _ (by omega)
        rw [heq1, heq0]; ring
      · -- d ≥ m + s: for both B and A, gWin(cnt) = gWin(0) (digits in [m+s-r, m+s) are 0 and ≥ m+s are indep of cnt)!
        have hge : m + s ≤ d := by omega
        have heq_cnt : ∀ (t U : ℕ), (p₂ * t) % g ^ s = U → U + 2 < g ^ (s - r) →
            gWin g r (g ^ (r - 1) * (p₂ * (w₁ + t * g ^ m + cnt))) d =
            gWin g r (g ^ (r - 1) * (p₂ * (w₁ + t * g ^ m))) d := by
          intro t U hmod hU; ext idx; unfold gWin
          have heq' : d + idx.val = (r - 1) + (d + idx.val - (r - 1)) := by omega
          rw [heq', (gDigit_mul_pow_left hg).2, (gDigit_mul_pow_left hg).2]
          by_cases hlt : d + idx.val - (r - 1) < m + s
          · have h1 := (hdig_p2_cnt t U hmod hU (d + idx.val - (r - 1))).2.1 (by omega) hlt
            have h0 := (hdig_p2 t U hmod hU 0 (Nat.zero_le 1) (d + idx.val - (r - 1))).2.1 (by omega) hlt
            simp only [zero_mul, add_zero] at h0
            rw [h1, h0,
              gDigit_eq_zero_of_lt (lt_of_lt_of_le (by omega : U + 1 < g ^ (s - r)) (Nat.pow_le_pow_right (by omega) (by omega))),
              gDigit_eq_zero_of_lt (lt_of_lt_of_le (by omega : U < g ^ (s - r)) (Nat.pow_le_pow_right (by omega) (by omega)))]
          · have h1 := (hdig_p2_cnt t U hmod hU (d + idx.val - (r - 1))).2.2 (by omega)
            have h0 := (hdig_p2 t U hmod hU 0 (Nat.zero_le 1) (d + idx.val - (r - 1))).2.2 (by omega)
            simp only [zero_mul, add_zero] at h0
            rw [h1, h0]
        dsimp only [z_A, z_B]
        rw [heq_cnt t_B U_B htB_mod hUB_bd, heq_cnt t_A U_A htA_mod hUA_bd]; ring
  -- Helper: for Q = 1, the RHS of hp2_diff equals -splitJump g r φ t₀!
  have hRHS_const : ∑ d ∈ range (s - r + 1),
      ((φ (gWin g r (g ^ (r - 1) * (U_B + 1)) (d + (r - 1))) -
        φ (gWin g r (g ^ (r - 1) * U_B) (d + (r - 1)))) -
       (φ (gWin g r (g ^ (r - 1) * (U_A + 1)) (d + (r - 1))) -
        φ (gWin g r (g ^ (r - 1) * U_A) (d + (r - 1))))) = -splitJump g r φ t₀ := by
    dsimp only [splitJump, PhiPad]
    have hltB : g ^ (r - 1) * (U_B + 1) < g ^ s := by
      have hpow : g ^ s = g ^ (r - 1) * g ^ (s - r + 1) := by rw [← pow_add]; congr 1; omega
      rw [hpow]; exact Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le (by omega : U_B + 1 < g ^ (s - r)) (Nat.pow_le_pow_right (by omega) (by omega))) (pow_pos (by omega) _)
    have hltB0 : g ^ (r - 1) * U_B < g ^ s := lt_trans (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self U_B) (pow_pos (by omega) _)) hltB
    have hltA : g ^ (r - 1) * (U_A + 1) < g ^ s := lt_of_le_of_lt (Nat.mul_le_mul_left _ (by dsimp [U_B]; omega)) hltB
    have hltA0 : g ^ (r - 1) * U_A < g ^ s := lt_trans (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self U_A) (pow_pos (by omega) _)) hltA
    rw [PhiBlock_eq_sum_range hg hφ0 hltB0, PhiBlock_eq_sum_range hg hφ0 hltB,
        PhiBlock_eq_sum_range hg hφ0 hltA0, PhiBlock_eq_sum_range hg hφ0 hltA]
    -- Split range s into range (r - 1) and shifted range (s - r + 1); on range (r - 1), B and A match!
    have hsplit_s : ∀ f : ℕ → ℤ, ∑ i ∈ range s, f i =
        ∑ i ∈ range (r - 1), f i + ∑ d ∈ range (s - r + 1), f (d + (r - 1)) := fun f => by
      conv_lhs => rw [show s = (r - 1) + (s - r + 1) by omega, Finset.sum_range_add]
      congr 1; exact Finset.sum_congr rfl fun d _ => by rw [add_comm]
    have hbot0 : ∀ i < r - 1, gWin g r (g ^ (r - 1) * U_B) i = gWin g r (g ^ (r - 1) * U_A) i := by
      intro i hi; ext idx; unfold gWin
      by_cases h1 : i + idx.val < r - 1
      · rw [(gDigit_mul_pow_left hg).1 _ h1, (gDigit_mul_pow_left hg).1 _ h1]
      · have heq : i + idx.val = (r - 1) + (i + idx.val - (r - 1)) := by omega
        rw [heq, (gDigit_mul_pow_left hg).2, (gDigit_mul_pow_left hg).2]
        dsimp [U_B]; rw [add_comm]
        exact (gDigit_add_mul_pow hg (by have := pow_pos (by omega : 0 < g) (r - 1); dsimp [U_A]; omega)).1 _ (by omega)
    have hbot1 : ∀ i < r - 1, gWin g r (g ^ (r - 1) * (U_B + 1)) i = gWin g r (g ^ (r - 1) * (U_A + 1)) i := by
      intro i hi; ext idx; unfold gWin
      by_cases h1 : i + idx.val < r - 1
      · rw [(gDigit_mul_pow_left hg).1 _ h1, (gDigit_mul_pow_left hg).1 _ h1]
      · have heq : i + idx.val = (r - 1) + (i + idx.val - (r - 1)) := by omega
        rw [heq, (gDigit_mul_pow_left hg).2, (gDigit_mul_pow_left hg).2]
        have hB : U_B + 1 = 0 + (t₀ + 1) * g ^ (r - 1) := by
          dsimp [U_B, U_A]; have hpos : 1 ≤ g ^ (r - 1) := pow_pos (by omega : 0 < g) _; zify [hpos]; ring
        have hA : U_A + 1 = 0 + 1 * g ^ (r - 1) := by
          dsimp [U_A]; have hpos : 1 ≤ g ^ (r - 1) := pow_pos (by omega : 0 < g) _; zify [hpos]; ring
        rw [hB, hA, (gDigit_add_mul_pow hg (pow_pos (by omega : 0 < g) _)).1 _ (by omega),
            (gDigit_add_mul_pow hg (pow_pos (by omega : 0 < g) _)).1 _ (by omega)]
    have hcb0 : ∑ x ∈ range (r - 1), φ (gWin g r (g ^ (r - 1) * U_B) x) =
        ∑ x ∈ range (r - 1), φ (gWin g r (g ^ (r - 1) * U_A) x) :=
      Finset.sum_congr rfl fun i hi => by rw [hbot0 i (mem_range.mp hi)]
    have hcb1 : ∑ x ∈ range (r - 1), φ (gWin g r (g ^ (r - 1) * (U_B + 1)) x) =
        ∑ x ∈ range (r - 1), φ (gWin g r (g ^ (r - 1) * (U_A + 1)) x) :=
      Finset.sum_congr rfl fun i hi => by rw [hbot1 i (mem_range.mp hi)]
    rw [hsplit_s, hsplit_s, hsplit_s, hsplit_s, hcb0, hcb1]
    simp_rw [Finset.sum_sub_distrib]
    ring
  -- Helper to rewrite p * (n_⋄ + ∑_ω h) into L_lo + p * (z_⋄ + cnt) * g^{j+q} + H_hi * g^{j+B_blk}
  have harg_rew : ∀ (p : ℕ), p ≤ p₂ → ∀ (ω : Fin k → Bool),
      let cnt := (Finset.univ.filter (fun idx => ω idx = true)).card
      let L_lo := p * (n_lo + ∑ idx ∈ Finset.univ.filter (fun idx => ω idx = true), h_lo idx)
      let H_hi := p * (n_hi + ∑ idx ∈ Finset.univ.filter (fun idx => ω idx = true), h_hi idx)
      cnt ≤ k ∧ L_lo < g ^ (j + q₀) ∧
      p * (n_A + ∑ idx ∈ Finset.univ.filter (fun idx => ω idx = true), h idx) = L_lo + p * (z_A + cnt) * g ^ (j + q) + H_hi * g ^ (j + B_blk) ∧
      p * (n_B + ∑ idx ∈ Finset.univ.filter (fun idx => ω idx = true), h idx) = L_lo + p * (z_B + cnt) * g ^ (j + q) + H_hi * g ^ (j + B_blk) := by
    intro p hp ω cnt L_lo H_hi
    have hcnt_le : cnt ≤ k :=
      le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
    have hL_lt : L_lo < g ^ (j + q₀) := by
      have hsum_lo : ∑ idx ∈ Finset.univ.filter (fun idx => ω idx = true), h_lo idx ≤ cnt * g ^ j := by
        calc ∑ idx ∈ Finset.univ.filter (fun idx => ω idx = true), h_lo idx
            ≤ ∑ _idx ∈ Finset.univ.filter (fun idx => ω idx = true), g ^ j :=
              Finset.sum_le_sum fun idx _ => (hh_lo idx).le
          _ = cnt * g ^ j := by simp [cnt]
      have h1 : n_lo + ∑ idx ∈ Finset.univ.filter (fun idx => ω idx = true), h_lo idx < (k + 1) * g ^ j := by
        have hle : cnt * g ^ j ≤ k * g ^ j := Nat.mul_le_mul_right _ hcnt_le
        have hmul : (k + 1) * g ^ j = g ^ j + k * g ^ j := by ring
        omega
      rw [pow_add, mul_comm (g ^ j)]
      calc L_lo ≤ p₂ * (n_lo + ∑ idx ∈ Finset.univ.filter (fun idx => ω idx = true), h_lo idx) :=
            Nat.mul_le_mul_right _ hp
        _ < p₂ * ((k + 1) * g ^ j) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
        _ = ((k + 1) * p₂) * g ^ j := by ring
        _ ≤ g ^ q₀ * g ^ j := Nat.mul_le_mul_right _ hq₀.le
    have hsum_h : ∑ idx ∈ Finset.univ.filter (fun idx => ω idx = true), h idx =
        (∑ idx ∈ Finset.univ.filter (fun idx => ω idx = true), h_lo idx) +
        cnt * g ^ (j + q) +
        (∑ idx ∈ Finset.univ.filter (fun idx => ω idx = true), h_hi idx) * g ^ (j + B_blk) := by
      dsimp [h]; simp_rw [Finset.sum_add_distrib]
      rw [Finset.sum_const, smul_eq_mul, ← Finset.sum_mul]
    refine ⟨hcnt_le, hL_lt, ?_, ?_⟩
    · dsimp [n_A, y_A, L_lo, H_hi]; rw [hsum_h, pow_add]; ring
    · dsimp [n_B, y_B, L_lo, H_hi]; rw [hsum_h, pow_add]; ring
  -- Assemble all three conclusions!
  refine ⟨?_, ?_, ?_⟩
  · -- (1) p₁ k-cube difference = 0
    unfold kCubeDiff; rw [← Finset.sum_sub_distrib]
    have hterm : ∀ ω : Fin k → Bool,
        (-1 : ℤ) ^ ((Finset.univ.filter (fun idx => ω idx = true)).card) * PhiBlock g r φ (p₁ * (n_B + ∑ idx ∈ Finset.univ.filter (fun idx => ω idx = true), h idx)) -
        (-1 : ℤ) ^ ((Finset.univ.filter (fun idx => ω idx = true)).card) * PhiBlock g r φ (p₁ * (n_A + ∑ idx ∈ Finset.univ.filter (fun idx => ω idx = true), h idx)) =
        (-1 : ℤ) ^ ((Finset.univ.filter (fun idx => ω idx = true)).card) *
          (∑ d ∈ range (m + s + u_top),
            (φ (gWin g r (g ^ (r - 1) * (p₁ * z_B)) d) - φ (gWin g r (g ^ (r - 1) * (p₁ * z_A)) d))) := by
      intro ω
      obtain ⟨hcnt_le, hL_lt, hA_eq, hB_eq⟩ := harg_rew p₁ hp12.le ω
      rw [← mul_sub]; congr 1
      have hPhiW : ∀ x, PhiBlock g r φ x = WPos g r (fun _ => 1) φ x := fun x => by simp [PhiBlock, WPos]
      rw [hPhiW, hPhiW, hB_eq, hA_eq, hW_diff_window (fun _ => 1) p₁ hp12.le _ hcnt_le _ _ hL_lt,
        hp1_indep (fun _ => 1) _ hcnt_le]
      simp
    rw [Finset.sum_congr rfl fun ω _ => hterm ω, ← Finset.sum_mul, sum_sign_bool_eq_zero hk, zero_mul]
  · -- (2) p₂ k-cube difference = splitJump g r φ t₀
    unfold kCubeDiff; rw [← Finset.sum_sub_distrib]
    set G : (Fin k → Bool) → ℤ := fun ω =>
      PhiBlock g r φ (p₂ * (n_B + ∑ idx ∈ Finset.univ.filter (fun idx => ω idx = true), h idx)) -
      PhiBlock g r φ (p₂ * (n_A + ∑ idx ∈ Finset.univ.filter (fun idx => ω idx = true), h idx))
    have hrew : ∑ ω : Fin k → Bool,
        ((-1 : ℤ) ^ ((Finset.univ.filter (fun idx => ω idx = true)).card) * PhiBlock g r φ (p₂ * (n_B + ∑ idx ∈ Finset.univ.filter (fun idx => ω idx = true), h idx)) -
         (-1 : ℤ) ^ ((Finset.univ.filter (fun idx => ω idx = true)).card) * PhiBlock g r φ (p₂ * (n_A + ∑ idx ∈ Finset.univ.filter (fun idx => ω idx = true), h idx))) =
      ∑ ω : Fin k → Bool, (-1 : ℤ) ^ ((Finset.univ.filter (fun idx => ω idx = true)).card) * G ω :=
      Finset.sum_congr rfl fun ω _ => by dsimp [G]; ring
    rw [hrew]
    set C₀ : ℤ := ∑ d ∈ range (m + s + u_top),
      (φ (gWin g r (g ^ (r - 1) * (p₂ * z_B)) d) - φ (gWin g r (g ^ (r - 1) * (p₂ * z_A)) d))
    have hG0 : G (fun _ => false) = C₀ := by
      dsimp [G]
      obtain ⟨hcnt_le, hL_lt, hA_eq, hB_eq⟩ := harg_rew p₂ le_rfl (fun _ => false)
      have hcnt0 : (Finset.univ.filter (fun _ : Fin k => false = true)).card = 0 := by simp
      have hPhiW : ∀ x, PhiBlock g r φ x = WPos g r (fun _ => 1) φ x := fun x => by simp [PhiBlock, WPos]
      rw [hPhiW, hPhiW, hB_eq, hA_eq, hW_diff_window (fun _ => 1) p₂ le_rfl _ hcnt_le _ _ hL_lt]
      simp [C₀]
    have hGne : ∀ ω : Fin k → Bool, ω ≠ (fun _ => false) → G ω = C₀ - splitJump g r φ t₀ := by
      intro ω hne
      dsimp [G]
      obtain ⟨hcnt_le, hL_lt, hA_eq, hB_eq⟩ := harg_rew p₂ le_rfl ω
      set cnt := (Finset.univ.filter (fun idx => ω idx = true)).card
      have hcnt1 : 1 ≤ cnt := by
        by_contra h0; push Not at h0
        have he : Finset.univ.filter (fun idx => ω idx = true) = ∅ := Finset.card_eq_zero.mp (by omega)
        apply hne; ext idx; by_contra htr
        have : idx ∈ Finset.univ.filter (fun idx => ω idx = true) := by simp [Bool.eq_true_of_not_eq_false htr]
        rw [he] at this; exact Finset.notMem_empty _ this
      have hPhiW : ∀ x, PhiBlock g r φ x = WPos g r (fun _ => 1) φ x := fun x => by simp [PhiBlock, WPos]
      rw [hPhiW, hPhiW, hB_eq, hA_eq, hW_diff_window (fun _ => 1) p₂ le_rfl _ hcnt_le _ _ hL_lt]
      have hd := hp2_diff (fun _ => 1) cnt hcnt1 hcnt_le
      simp only [one_mul] at hd ⊢
      rw [hRHS_const] at hd
      dsimp [C₀]; linarith
    rw [sum_sign_bool_two_val hk G C₀ (C₀ - splitJump g r φ t₀) hG0 hGne]; ring
  · -- (3) Position-weighted k = 1 identities
    intro Q h1_lo h1_hi hh1_lo h1
    have hL0 : ∀ p ≤ p₂, p * n_lo < g ^ (j + q₀) := by
      intro p hp
      rw [pow_add, mul_comm (g ^ j)]
      calc p * n_lo ≤ p₂ * n_lo := Nat.mul_le_mul_right _ hp
        _ < p₂ * g ^ j := Nat.mul_lt_mul_of_pos_left hn_lo (by omega)
        _ ≤ ((k + 1) * p₂) * g ^ j := Nat.mul_le_mul_right _ (by nlinarith)
        _ ≤ g ^ q₀ * g ^ j := Nat.mul_le_mul_right _ hq₀.le
    have hL1 : ∀ p ≤ p₂, p * (n_lo + h1_lo) < g ^ (j + q₀) := by
      intro p hp
      rw [pow_add, mul_comm (g ^ j)]
      calc p * (n_lo + h1_lo) ≤ p₂ * (n_lo + h1_lo) := Nat.mul_le_mul_right _ hp
        _ < p₂ * (2 * g ^ j) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        _ = (2 * p₂) * g ^ j := by ring
        _ ≤ ((k + 1) * p₂) * g ^ j := Nat.mul_le_mul_right _ (by nlinarith)
        _ ≤ g ^ q₀ * g ^ j := Nat.mul_le_mul_right _ hq₀.le
    have hrew0 : ∀ (p z : ℕ), p * (n_lo + (g ^ q * z) * g ^ j + n_hi * g ^ (j + B_blk)) =
        p * n_lo + p * (z + 0) * g ^ (j + q) + (p * n_hi) * g ^ (j + B_blk) := fun p z => by
      rw [pow_add]; ring
    have hrew1 : ∀ (p z : ℕ), p * (n_lo + (g ^ q * z) * g ^ j + n_hi * g ^ (j + B_blk) + h1) =
        p * (n_lo + h1_lo) + p * (z + 1) * g ^ (j + q) + (p * (n_hi + h1_hi)) * g ^ (j + B_blk) := fun p z => by
      dsimp [h1]; rw [pow_add]; ring
    constructor
    · dsimp only [n_A, n_B, y_A, y_B]
      have h1_swap : (WPos g r Q φ (p₁ * (n_lo + g ^ q * z_B * g ^ j + n_hi * g ^ (j + B_blk) + h1)) -
                      WPos g r Q φ (p₁ * (n_lo + g ^ q * z_B * g ^ j + n_hi * g ^ (j + B_blk)))) -
                     (WPos g r Q φ (p₁ * (n_lo + g ^ q * z_A * g ^ j + n_hi * g ^ (j + B_blk) + h1)) -
                      WPos g r Q φ (p₁ * (n_lo + g ^ q * z_A * g ^ j + n_hi * g ^ (j + B_blk)))) =
                     (WPos g r Q φ (p₁ * (n_lo + g ^ q * z_B * g ^ j + n_hi * g ^ (j + B_blk) + h1)) -
                      WPos g r Q φ (p₁ * (n_lo + g ^ q * z_A * g ^ j + n_hi * g ^ (j + B_blk) + h1))) -
                     (WPos g r Q φ (p₁ * (n_lo + g ^ q * z_B * g ^ j + n_hi * g ^ (j + B_blk))) -
                      WPos g r Q φ (p₁ * (n_lo + g ^ q * z_A * g ^ j + n_hi * g ^ (j + B_blk)))) := by ring
      rw [h1_swap, hrew1 p₁ z_B, hrew1 p₁ z_A, hrew0 p₁ z_B, hrew0 p₁ z_A,
        hW_diff_window Q p₁ hp12.le 1 hk _ _ (hL1 p₁ hp12.le),
        hW_diff_window Q p₁ hp12.le 0 (Nat.zero_le k) _ _ (hL0 p₁ hp12.le),
        hp1_indep Q 1 hk]
      simp
    · dsimp only [n_A, n_B, y_A, y_B]
      have h2_swap : (WPos g r Q φ (p₂ * (n_lo + g ^ q * z_B * g ^ j + n_hi * g ^ (j + B_blk) + h1)) -
                      WPos g r Q φ (p₂ * (n_lo + g ^ q * z_B * g ^ j + n_hi * g ^ (j + B_blk)))) -
                     (WPos g r Q φ (p₂ * (n_lo + g ^ q * z_A * g ^ j + n_hi * g ^ (j + B_blk) + h1)) -
                      WPos g r Q φ (p₂ * (n_lo + g ^ q * z_A * g ^ j + n_hi * g ^ (j + B_blk)))) =
                     (WPos g r Q φ (p₂ * (n_lo + g ^ q * z_B * g ^ j + n_hi * g ^ (j + B_blk) + h1)) -
                      WPos g r Q φ (p₂ * (n_lo + g ^ q * z_A * g ^ j + n_hi * g ^ (j + B_blk) + h1))) -
                     (WPos g r Q φ (p₂ * (n_lo + g ^ q * z_B * g ^ j + n_hi * g ^ (j + B_blk))) -
                      WPos g r Q φ (p₂ * (n_lo + g ^ q * z_A * g ^ j + n_hi * g ^ (j + B_blk)))) := by ring
      rw [h2_swap, hrew1 p₂ z_B, hrew1 p₂ z_A, hrew0 p₂ z_B, hrew0 p₂ z_A,
        hW_diff_window Q p₂ le_rfl 1 hk _ _ (hL1 p₂ le_rfl),
        hW_diff_window Q p₂ le_rfl 0 (Nat.zero_le k) _ _ (hL0 p₂ le_rfl)]
      simpa only [add_zero] using hp2_diff Q 1 le_rfl hk

/-! ## 5. Lemma `lem:unit_step_pair`: Unit-Step Two-Pair Carry Isolation -/

/-- Position-weighted truncated difference `Ψ_{Q, j₀}(y) = ∑_{t < B₁} Q(j₀ + t) (ε_t(p₁ y) - ε_t(p₂ y))`. -/
def psiWeighted (g B₁ p₁ p₂ j₀ : ℕ) (Q : ℕ → ℤ) (y : ℕ) : ℤ :=
  ∑ t ∈ range B₁, Q (j₀ + t) * ((gDigit g (p₁ * y) t : ℤ) - (gDigit g (p₂ * y) t : ℤ))

set_option maxHeartbeats 600000 in
/-- **Paper: D14 §2, Lemma `lem:unit_step_pair` (Unit-Step Two-Pair Carry Isolation)**:
For `g ≥ 2` (prime or composite), `1 ≤ p₁ < p₂` with `Nat.Coprime (p₁ * p₂) g`, `m ≥ 1` with
`p₂ + 1 ≤ g ^ m`, and `B₁ = m + 3`, there exist `y_A, y_B ∈ [0, g^{B₁})` such that:
- `y_A + 1 < g^{B₁}`, `y_B + 1 < g^{B₁}`, and `{y_A, y_A + 1}` is disjoint from `{y_B, y_B + 1}`;
- (a) `p_ℓ * (y_A + 1) / g^{B₁} = p_ℓ * y_A / g^{B₁}` and `p_ℓ * (y_B + 1) / g^{B₁} = p_ℓ * y_B / g^{B₁}` for `ℓ ∈ {1, 2}`;
- (b) unweighted second difference `(Ψ(y_B + 1) - Ψ(y_B)) - (Ψ(y_A + 1) - Ψ(y_A)) = g - 1`;
- (c) for every `Q : ℕ → ℤ` and `j₀ : ℕ`,
  `(Ψ_{Q, j₀}(y_B + 1) - Ψ_{Q, j₀}(y_B)) - (Ψ_{Q, j₀}(y_A + 1) - Ψ_{Q, j₀}(y_A)) = g * Q (j₀ + m) - Q (j₀ + m + 1)`. -/
theorem lem_unit_step_pair {g p₁ p₂ m : ℕ} (hg : 2 ≤ g) (hp₁ : 1 ≤ p₁) (hp12 : p₁ < p₂)
    (hcop : Nat.Coprime (p₁ * p₂) g) (hm : p₂ + 1 ≤ g ^ m) :
    let B₁ := m + 3
    ∃ y_A y_B : ℕ, y_A + 1 < g ^ B₁ ∧ y_B + 1 < g ^ B₁ ∧
      y_A ≠ y_B ∧ y_A + 1 ≠ y_B ∧ y_B + 1 ≠ y_A ∧
      (p₁ * (y_A + 1) / g ^ B₁ = p₁ * y_A / g ^ B₁) ∧
      (p₂ * (y_A + 1) / g ^ B₁ = p₂ * y_A / g ^ B₁) ∧
      (p₁ * (y_B + 1) / g ^ B₁ = p₁ * y_B / g ^ B₁) ∧
      (p₂ * (y_B + 1) / g ^ B₁ = p₂ * y_B / g ^ B₁) ∧
      ((((gSumTrunc g B₁ (p₁ * (y_B + 1)) : ℤ) - (gSumTrunc g B₁ (p₂ * (y_B + 1)) : ℤ)) -
        ((gSumTrunc g B₁ (p₁ * y_B) : ℤ) - (gSumTrunc g B₁ (p₂ * y_B) : ℤ))) -
       (((gSumTrunc g B₁ (p₁ * (y_A + 1)) : ℤ) - (gSumTrunc g B₁ (p₂ * (y_A + 1)) : ℤ)) -
        ((gSumTrunc g B₁ (p₁ * y_A) : ℤ) - (gSumTrunc g B₁ (p₂ * y_A) : ℤ))) = (g : ℤ) - 1) ∧
      (∀ (Q : ℕ → ℤ) (j₀ : ℕ),
        (psiWeighted g B₁ p₁ p₂ j₀ Q (y_B + 1) - psiWeighted g B₁ p₁ p₂ j₀ Q y_B) -
        (psiWeighted g B₁ p₁ p₂ j₀ Q (y_A + 1) - psiWeighted g B₁ p₁ p₂ j₀ Q y_A) =
        (g : ℤ) * Q (j₀ + m) - Q (j₀ + m + 1)) := by
  intro B₁
  have hcop1 : Nat.Coprime p₁ g := (Nat.coprime_mul_iff_left.mp hcop).1
  have hcop2 : Nat.Coprime p₂ g := (Nat.coprime_mul_iff_left.mp hcop).2
  have hgm_pos : 0 < g ^ m := pow_pos (by omega) m
  -- Step 1: Pigeonhole existence of y₀ < g^m with (p₁ y₀) % g^m < g^m - p₁ and (p₂ y₀) % g^m ≥ g^m - p₂
  have hcard_tail : ∀ p : ℕ, p < g ^ m → Nat.Coprime p g →
      ((range (g ^ m)).filter (fun y => g ^ m - p ≤ (p * y) % g ^ m)).card = p := by
    intro p hplt hcp
    have hbij : ((range (g ^ m)).filter (fun y => g ^ m - p ≤ (p * y) % g ^ m)).card =
        (Ico (g ^ m - p) (g ^ m)).card := by
      refine Finset.card_bij (fun y _ => (p * y) % g ^ m) ?_ ?_ ?_
      · intro y hy; rw [mem_filter] at hy; rw [mem_Ico]
        exact ⟨hy.2, Nat.mod_lt _ hgm_pos⟩
      · intro y₁ hy₁ y₂ hy₂ heq
        rw [mem_filter, mem_range] at hy₁ hy₂
        have hunit : IsUnit (p : ZMod (g ^ m)) := (ZMod.isUnit_iff_coprime p (g ^ m)).mpr (hcp.pow_right m)
        have : NeZero (g ^ m) := ⟨hgm_pos.ne'⟩
        have hZ : (p : ZMod (g ^ m)) * (y₁ : ZMod (g ^ m)) = (p : ZMod (g ^ m)) * (y₂ : ZMod (g ^ m)) := by
          have h1 : ((p * y₁ : ℕ) : ZMod (g ^ m)) = ((p * y₂ : ℕ) : ZMod (g ^ m)) := by
            rw [ZMod.natCast_eq_natCast_iff']; exact heq
          simpa using h1
        have hyZ : (y₁ : ZMod (g ^ m)) = (y₂ : ZMod (g ^ m)) := hunit.mul_left_cancel hZ
        have hval := congrArg ZMod.val hyZ
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hy₁.1, Nat.mod_eq_of_lt hy₂.1] at hval
        exact hval
      · intro r hr; rw [mem_Ico] at hr
        have hunit : IsUnit (p : ZMod (g ^ m)) := (ZMod.isUnit_iff_coprime p (g ^ m)).mpr (hcp.pow_right m)
        have : NeZero (g ^ m) := ⟨hgm_pos.ne'⟩
        set y := (((hunit.unit⁻¹ : (ZMod (g ^ m))ˣ) : ZMod (g ^ m)) * (r : ZMod (g ^ m))).val
        have hy_lt : y < g ^ m := ZMod.val_lt _
        have hmod : (p * y) % g ^ m = r := by
          have hZ : ((p * y : ℕ) : ZMod (g ^ m)) = (r : ZMod (g ^ m)) := by
            push_cast; dsimp [y]; rw [ZMod.natCast_zmod_val, ← mul_assoc]
            have hinv : (p : ZMod (g ^ m)) * ((hunit.unit⁻¹ : (ZMod (g ^ m))ˣ) : ZMod (g ^ m)) = 1 := by simp
            rw [hinv, one_mul]
          have hval := congrArg ZMod.val hZ
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hr.2] at hval; exact hval
        exact ⟨y, mem_filter.mpr ⟨mem_range.mpr hy_lt, by omega⟩, hmod⟩
    rw [hbij, Nat.card_Ico]; omega
  set S₁ := (range (g ^ m)).filter (fun y => g ^ m - p₁ ≤ (p₁ * y) % g ^ m)
  set S₂ := (range (g ^ m)).filter (fun y => g ^ m - p₂ ≤ (p₂ * y) % g ^ m)
  have hS1_lt_S2 : S₁.card < S₂.card := by
    rw [hcard_tail p₁ (by omega) hcop1, hcard_tail p₂ (by omega) hcop2]; exact hp12
  have hex_y0 : ∃ y₀ ∈ S₂, y₀ ∉ S₁ := by
    by_contra hsub; push Not at hsub
    have hle := Finset.card_le_card (s := S₂) (t := S₁) hsub
    omega
  rcases hex_y0 with ⟨y₀, hy0_2, hy0_not1⟩
  rw [mem_filter, mem_range] at hy0_2
  have hy0_lt : y₀ < g ^ m := hy0_2.1
  have hy0_p2 : g ^ m - p₂ ≤ (p₂ * y₀) % g ^ m := hy0_2.2
  have hy0_p1 : (p₁ * y₀) % g ^ m < g ^ m - p₁ := by
    by_contra hge; push Not at hge
    exact hy0_not1 (mem_filter.mpr ⟨mem_range.mpr hy0_lt, hge⟩)
  -- Also y₀ + 1 < g^m (if y₀ = g^m - 1, then (p₁ * y₀) % g^m = g^m - p₁, contradicting hy0_p1!)
  have hy0_succ_lt : y₀ + 1 < g ^ m := by
    by_contra hge
    have heq : y₀ = g ^ m - 1 := by omega
    have hmul : p₁ * y₀ = (p₁ - 1) * g ^ m + (g ^ m - p₁) := by
      rw [heq]; zify [hp₁, hgm_pos, show p₁ ≤ g ^ m by omega]; ring
    have hmod : (p₁ * y₀) % g ^ m = g ^ m - p₁ := by
      rw [hmul, mul_comm (p₁ - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    omega
  -- Step 2: Choose t_A, t_B < g^2 solving p₂ * t_A + (p₂ y₀ / g^m) ≡ 0 and ≡ g - 1 [MOD g^2]
  have hg2_pos : 0 < g ^ 2 := pow_pos (by omega) 2
  have hunit2 : IsUnit (p₂ : ZMod (g ^ 2)) := (ZMod.isUnit_iff_coprime p₂ (g ^ 2)).mpr (hcop2.pow_right 2)
  set c2 := (p₂ * y₀) / g ^ m
  set t_A := (((hunit2.unit⁻¹ : (ZMod (g ^ 2))ˣ) : ZMod (g ^ 2)) * (-(c2 : ZMod (g ^ 2)))).val
  set t_B := (((hunit2.unit⁻¹ : (ZMod (g ^ 2))ˣ) : ZMod (g ^ 2)) * (((g - 1 : ℕ) : ZMod (g ^ 2)) - (c2 : ZMod (g ^ 2)))).val
  have htA_lt : t_A < g ^ 2 := by have : NeZero (g ^ 2) := ⟨hg2_pos.ne'⟩; exact ZMod.val_lt _
  have htB_lt : t_B < g ^ 2 := by have : NeZero (g ^ 2) := ⟨hg2_pos.ne'⟩; exact ZMod.val_lt _
  have htA_mod : (c2 + p₂ * t_A) % g ^ 2 = 0 := by
    have : NeZero (g ^ 2) := ⟨hg2_pos.ne'⟩
    have hZ : ((c2 + p₂ * t_A : ℕ) : ZMod (g ^ 2)) = 0 := by
      push_cast; dsimp [t_A]; rw [ZMod.natCast_zmod_val, ← mul_assoc]
      have hinv : (p₂ : ZMod (g ^ 2)) * ((hunit2.unit⁻¹ : (ZMod (g ^ 2))ˣ) : ZMod (g ^ 2)) = 1 := by simp
      rw [hinv, one_mul, add_neg_cancel]
    have hval := congrArg ZMod.val hZ
    rw [ZMod.val_natCast, ZMod.val_zero] at hval; exact hval
  have htB_mod : (c2 + p₂ * t_B) % g ^ 2 = g - 1 := by
    have : NeZero (g ^ 2) := ⟨hg2_pos.ne'⟩
    have hg1_lt : g - 1 < g ^ 2 := by
      have : g < g ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right (by omega) (by omega)
      omega
    have hZ : ((c2 + p₂ * t_B : ℕ) : ZMod (g ^ 2)) = ((g - 1 : ℕ) : ZMod (g ^ 2)) := by
      push_cast; dsimp [t_B]; rw [ZMod.natCast_zmod_val, ← mul_assoc]
      have hinv : (p₂ : ZMod (g ^ 2)) * ((hunit2.unit⁻¹ : (ZMod (g ^ 2))ˣ) : ZMod (g ^ 2)) = 1 := by simp
      rw [hinv, one_mul, add_sub_cancel]
    have hval := congrArg ZMod.val hZ
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hg1_lt] at hval; exact hval
  have htAB_ne : t_A ≠ t_B := by
    intro heq; rw [heq] at htA_mod; omega
  set y_A := y₀ + t_A * g ^ m
  set y_B := y₀ + t_B * g ^ m
  have hy_lt : ∀ t < g ^ 2, y₀ + t * g ^ m + 1 < g ^ B₁ := by
    intro t ht
    have hpow : g ^ B₁ = g * g ^ 2 * g ^ m := by
      dsimp [B₁]; rw [show m + 3 = 1 + 2 + m by omega, pow_add, pow_add, pow_one]
    rw [hpow]
    have h1 : (t + 1) * g ^ m ≤ g ^ 2 * g ^ m := Nat.mul_le_mul_right _ ht
    have h2 : g ^ 2 * g ^ m ≤ g * g ^ 2 * g ^ m := by
      have : 1 * (g ^ 2 * g ^ m) ≤ g * (g ^ 2 * g ^ m) := Nat.mul_le_mul_right _ (by omega)
      linarith
    have h3 : (t + 1) * g ^ m = t * g ^ m + g ^ m := by ring
    omega
  have hdisj : y_A ≠ y_B ∧ y_A + 1 ≠ y_B ∧ y_B + 1 ≠ y_A := by
    -- Because y₀ + 1 < g^m, (y₀ + t * g^m) / g^m = t and (y₀ + t * g^m + 1) / g^m = t!
    have hdiv0 : ∀ t, (y₀ + t * g ^ m) / g ^ m = t := fun t => by
      rw [Nat.add_mul_div_right _ _ hgm_pos, Nat.div_eq_of_lt hy0_lt, zero_add]
    have hdiv1 : ∀ t, (y₀ + t * g ^ m + 1) / g ^ m = t := fun t => by
      rw [show y₀ + t * g ^ m + 1 = (y₀ + 1) + t * g ^ m by ring,
        Nat.add_mul_div_right _ _ hgm_pos, Nat.div_eq_of_lt hy0_succ_lt, zero_add]
    refine ⟨fun h => htAB_ne (by have := congrArg (· / g ^ m) h; simpa [y_A, y_B, hdiv0] using this),
            fun h => htAB_ne (by have := congrArg (· / g ^ m) h; simpa [y_A, y_B, hdiv0, hdiv1] using this),
            fun h => htAB_ne (by have := congrArg (· / g ^ m) h; simpa [y_A, y_B, hdiv0, hdiv1] using this : t_B = t_A).symm⟩
  -- Step 3: Exact carry & digit behavior for p₁ and p₂ on y(t) vs y(t) + 1
  have hp1_carry : ∀ t : ℕ,
      p₁ * (y₀ + t * g ^ m + 1) / g ^ m = p₁ * (y₀ + t * g ^ m) / g ^ m ∧
      (∀ i, m ≤ i → gDigit g (p₁ * (y₀ + t * g ^ m + 1)) i = gDigit g (p₁ * (y₀ + t * g ^ m)) i) ∧
      (∀ i < m, gDigit g (p₁ * (y₀ + t * g ^ m + 1)) i = gDigit g (p₁ * (y₀ + 1)) i ∧
                gDigit g (p₁ * (y₀ + t * g ^ m)) i = gDigit g (p₁ * y₀) i) := by
    intro t
    have hdm := Nat.div_add_mod (p₁ * y₀) (g ^ m)
    have h1 : p₁ * (y₀ + t * g ^ m) = (p₁ * y₀ % g ^ m) + (p₁ * y₀ / g ^ m + p₁ * t) * g ^ m := by
      have : p₁ * (y₀ + t * g ^ m) = p₁ * y₀ + (p₁ * t) * g ^ m := by ring
      linarith
    have h2 : p₁ * (y₀ + t * g ^ m + 1) = (p₁ * y₀ % g ^ m + p₁) + (p₁ * y₀ / g ^ m + p₁ * t) * g ^ m := by
      have : p₁ * (y₀ + t * g ^ m + 1) = p₁ * (y₀ + t * g ^ m) + p₁ := by ring
      rw [this, h1]; ring
    have hrem1 : p₁ * y₀ % g ^ m < g ^ m := Nat.mod_lt _ hgm_pos
    have hrem2 : p₁ * y₀ % g ^ m + p₁ < g ^ m := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, h2, Nat.add_mul_div_right _ _ hgm_pos, Nat.add_mul_div_right _ _ hgm_pos,
        Nat.div_eq_of_lt hrem1, Nat.div_eq_of_lt hrem2]
    · intro i hi
      have heq : i = m + (i - m) := by omega
      rw [heq, h1, h2, (gDigit_add_mul_pow hg hrem1).2, (gDigit_add_mul_pow hg hrem2).2]
    · intro i hi
      have h10 : p₁ * y₀ = (p₁ * y₀ % g ^ m) + (p₁ * y₀ / g ^ m) * g ^ m := by linarith
      have h20 : p₁ * (y₀ + 1) = (p₁ * y₀ % g ^ m + p₁) + (p₁ * y₀ / g ^ m) * g ^ m := by
        have : p₁ * (y₀ + 1) = p₁ * y₀ + p₁ := by ring
        linarith
      constructor
      · rw [h2, (gDigit_add_mul_pow hg hrem2).1 i hi]
        conv_rhs => rw [h20]
        rw [(gDigit_add_mul_pow hg hrem2).1 i hi]
      · rw [h1, (gDigit_add_mul_pow hg hrem1).1 i hi]
        conv_rhs => rw [h10]
        rw [(gDigit_add_mul_pow hg hrem1).1 i hi]
  have hp1_out : ∀ t : ℕ, p₁ * (y₀ + t * g ^ m + 1) / g ^ B₁ = p₁ * (y₀ + t * g ^ m) / g ^ B₁ := fun t => by
    have hpow : g ^ B₁ = g ^ m * g ^ 3 := by dsimp [B₁]; rw [← pow_add]
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, (hp1_carry t).1]
  -- For p₂: p₂ * (y(t) + 1) = r₂ + (c2 + p₂ * t + 1) * g^m where r₂ = p₂ * y₀ % g^m + p₂ - g^m < g^m!
  have hp2_decomp : ∀ t : ℕ,
      let r₂ := p₂ * y₀ % g ^ m + p₂ - g ^ m
      r₂ < g ^ m ∧
      p₂ * (y₀ + t * g ^ m) = (p₂ * y₀ % g ^ m) + (c2 + p₂ * t) * g ^ m ∧
      p₂ * (y₀ + t * g ^ m + 1) = r₂ + (c2 + p₂ * t + 1) * g ^ m := by
    intro t r₂
    have hdm := Nat.div_add_mod (p₂ * y₀) (g ^ m)
    have hrem_lt : p₂ * y₀ % g ^ m < g ^ m := Nat.mod_lt _ hgm_pos
    refine ⟨by dsimp [r₂]; omega, ?_, ?_⟩
    · have : p₂ * (y₀ + t * g ^ m) = p₂ * y₀ + (p₂ * t) * g ^ m := by ring
      dsimp [c2]; linarith
    · have : p₂ * (y₀ + t * g ^ m + 1) = p₂ * y₀ + (p₂ * t) * g ^ m + p₂ := by ring
      rw [this]; dsimp [r₂, c2]; conv_lhs => rw [← hdm]
      zify [show g ^ m ≤ p₂ * y₀ % g ^ m + p₂ by omega]; ring
  have hp2_out_A : p₂ * (y_A + 1) / g ^ B₁ = p₂ * y_A / g ^ B₁ := by
    obtain ⟨hr2, h0, h1⟩ := hp2_decomp t_A
    have hpow : g ^ B₁ = g ^ m * g ^ 3 := by dsimp [B₁]; rw [← pow_add]
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    dsimp [y_A]; rw [h0, h1, Nat.add_mul_div_right _ _ hgm_pos, Nat.add_mul_div_right _ _ hgm_pos,
      Nat.div_eq_of_lt (Nat.mod_lt _ hgm_pos), Nat.div_eq_of_lt hr2, zero_add, zero_add]
    have hpow2 : g ^ 3 = g ^ 2 * g := by rw [← pow_succ]
    rw [hpow2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    congr 1
    have hdm := Nat.div_add_mod (c2 + p₂ * t_A) (g ^ 2)
    rw [htA_mod, add_zero] at hdm
    have h1lt : 1 < g ^ 2 := by nlinarith
    have heq : c2 + p₂ * t_A + 1 = 1 + ((c2 + p₂ * t_A) / g ^ 2) * g ^ 2 := by linarith
    rw [heq, Nat.add_mul_div_right _ _ hg2_pos, Nat.div_eq_of_lt h1lt, zero_add]
  have hp2_out_B : p₂ * (y_B + 1) / g ^ B₁ = p₂ * y_B / g ^ B₁ := by
    obtain ⟨hr2, h0, h1⟩ := hp2_decomp t_B
    have hpow : g ^ B₁ = g ^ m * g ^ 3 := by dsimp [B₁]; rw [← pow_add]
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    dsimp [y_B]; rw [h0, h1, Nat.add_mul_div_right _ _ hgm_pos, Nat.add_mul_div_right _ _ hgm_pos,
      Nat.div_eq_of_lt (Nat.mod_lt _ hgm_pos), Nat.div_eq_of_lt hr2, zero_add, zero_add]
    have hpow2 : g ^ 3 = g ^ 2 * g := by rw [← pow_succ]
    rw [hpow2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    congr 1
    have hdm := Nat.div_add_mod (c2 + p₂ * t_B) (g ^ 2)
    rw [htB_mod] at hdm
    have hglt : g < g ^ 2 := by nlinarith
    have heq : c2 + p₂ * t_B + 1 = g + ((c2 + p₂ * t_B) / g ^ 2) * g ^ 2 := by
      have : (g - 1) + 1 = g := by omega
      linarith
    rw [heq, Nat.add_mul_div_right _ _ hg2_pos, Nat.div_eq_of_lt hglt, zero_add]
  -- Step 4: Prove (c) first, then (b) follows immediately by setting Q := fun _ => 1!
  have hpart_c : ∀ (Q : ℕ → ℤ) (j₀ : ℕ),
      (psiWeighted g B₁ p₁ p₂ j₀ Q (y_B + 1) - psiWeighted g B₁ p₁ p₂ j₀ Q y_B) -
      (psiWeighted g B₁ p₁ p₂ j₀ Q (y_A + 1) - psiWeighted g B₁ p₁ p₂ j₀ Q y_A) =
      (g : ℤ) * Q (j₀ + m) - Q (j₀ + m + 1) := by
    intro Q j₀
    unfold psiWeighted
    simp_rw [← Finset.sum_sub_distrib]
    have hB1_eq : B₁ = m + 3 := rfl
    rw [hB1_eq, Finset.sum_range_add]
    -- Bottom m terms: identical for y_A and y_B!
    have hlo : ∑ x ∈ range m,
        ((Q (j₀ + x) * ((gDigit g (p₁ * (y_B + 1)) x : ℤ) - (gDigit g (p₂ * (y_B + 1)) x : ℤ)) -
          Q (j₀ + x) * ((gDigit g (p₁ * y_B) x : ℤ) - (gDigit g (p₂ * y_B) x : ℤ))) -
         (Q (j₀ + x) * ((gDigit g (p₁ * (y_A + 1)) x : ℤ) - (gDigit g (p₂ * (y_A + 1)) x : ℤ)) -
          Q (j₀ + x) * ((gDigit g (p₁ * y_A) x : ℤ) - (gDigit g (p₂ * y_A) x : ℤ)))) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxlt : x < m := mem_range.mp hx
      obtain ⟨hr2A, h0A, h1A⟩ := hp2_decomp t_A
      obtain ⟨hr2B, h0B, h1B⟩ := hp2_decomp t_B
      have hp1A := (hp1_carry t_A).2.2 x hxlt
      have hp1B := (hp1_carry t_B).2.2 x hxlt
      dsimp only [y_A, y_B]
      rw [hp1A.1, hp1A.2, hp1B.1, hp1B.2, h0A, h1A, h0B, h1B,
        (gDigit_add_mul_pow hg (Nat.mod_lt _ hgm_pos)).1 x hxlt,
        (gDigit_add_mul_pow hg (Nat.mod_lt _ hgm_pos)).1 x hxlt,
        (gDigit_add_mul_pow hg hr2A).1 x hxlt,
        (gDigit_add_mul_pow hg hr2B).1 x hxlt]
      ring
    rw [hlo, zero_add]
    -- Top 3 terms: t = m, m + 1, m + 2!
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    -- For p₁, digits at m, m+1, m+2 cancel between y(t)+1 and y(t)
    have hp1_mA := (hp1_carry t_A).2.1
    have hp1_mB := (hp1_carry t_B).2.1
    -- For p₂, compute digits at m, m+1, m+2 of y_A, y_A+1, y_B, y_B+1!
    have hdig2 : ∀ (t rem : ℕ), (c2 + p₂ * t) % g ^ 2 = rem → rem + 1 < g ^ 2 →
        gDigit g (p₂ * (y₀ + t * g ^ m)) m = rem % g ∧
        gDigit g (p₂ * (y₀ + t * g ^ m)) (m + 1) = rem / g ∧
        gDigit g (p₂ * (y₀ + t * g ^ m + 1)) m = (rem + 1) % g ∧
        gDigit g (p₂ * (y₀ + t * g ^ m + 1)) (m + 1) = (rem + 1) / g ∧
        gDigit g (p₂ * (y₀ + t * g ^ m + 1)) (m + 2) = gDigit g (p₂ * (y₀ + t * g ^ m)) (m + 2) := by
      intro t rem hmod hrem1
      obtain ⟨hr2, h0, h1⟩ := hp2_decomp t
      have hdm := Nat.div_add_mod (c2 + p₂ * t) (g ^ 2)
      rw [hmod] at hdm
      have hc0 : c2 + p₂ * t = rem + ((c2 + p₂ * t) / g ^ 2) * g ^ 2 := by linarith
      have hc1 : c2 + p₂ * t + 1 = (rem + 1) + ((c2 + p₂ * t) / g ^ 2) * g ^ 2 := by linarith
      have hrem0 : rem < g ^ 2 := by omega
      have hrem_div : ∀ a < g ^ 2, gDigit g a 0 = a % g ∧ gDigit g a 1 = a / g := fun a ha => by
        refine ⟨by simp [gDigit], ?_⟩
        unfold gDigit; rw [pow_one]
        exact Nat.mod_eq_of_lt (by rw [Nat.div_lt_iff_lt_mul (by omega)]; nlinarith)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have h2 := (gDigit_add_mul_pow (a := p₂ * y₀ % g ^ m) (b := c2 + p₂ * t) hg (Nat.mod_lt _ hgm_pos)).2 0
        rw [add_zero] at h2
        rw [h0, h2, hc0, (gDigit_add_mul_pow hg hrem0).1 0 (by omega), (hrem_div rem hrem0).1]
      · rw [h0, (gDigit_add_mul_pow hg (Nat.mod_lt _ hgm_pos)).2,
          hc0, (gDigit_add_mul_pow hg hrem0).1 1 (by omega), (hrem_div rem hrem0).2]
      · have h2 := (gDigit_add_mul_pow (b := c2 + p₂ * t + 1) hg hr2).2 0
        rw [add_zero] at h2
        rw [h1, h2, hc1, (gDigit_add_mul_pow hg hrem1).1 0 (by omega), (hrem_div (rem + 1) hrem1).1]
      · rw [h1, (gDigit_add_mul_pow hg hr2).2,
          hc1, (gDigit_add_mul_pow hg hrem1).1 1 (by omega), (hrem_div (rem + 1) hrem1).2]
      · rw [h0, h1, (gDigit_add_mul_pow hg hr2).2, (gDigit_add_mul_pow hg (Nat.mod_lt _ hgm_pos)).2]
        conv_lhs => rw [hc1]
        conv_rhs => rw [hc0]
        have h2a := (gDigit_add_mul_pow (b := (c2 + p₂ * t) / g ^ 2) hg hrem1).2 0
        have h2b := (gDigit_add_mul_pow (b := (c2 + p₂ * t) / g ^ 2) hg hrem0).2 0
        rw [add_zero] at h2a h2b; rw [h2a, h2b]
    have hg_lt_sq : g < g ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right (by omega) (by omega)
    obtain ⟨hA0, hA1, hA0', hA1', hA2⟩ := hdig2 t_A 0 htA_mod (by omega)
    obtain ⟨hB0, hB1, hB0', hB1', hB2⟩ := hdig2 t_B (g - 1) htB_mod (by omega)
    have hg1_mod : (g - 1) % g = g - 1 := Nat.mod_eq_of_lt (by omega)
    have hg1_div : (g - 1) / g = 0 := Nat.div_eq_of_lt (by omega)
    have hg_mod : (g - 1 + 1) % g = 0 := by rw [show g - 1 + 1 = g by omega, Nat.mod_self]
    have hg_div : (g - 1 + 1) / g = 1 := by rw [show g - 1 + 1 = g by omega, Nat.div_self (by omega)]
    have h1_mod : (0 + 1) % g = 1 := Nat.mod_eq_of_lt (by omega)
    have h1_div : (0 + 1) / g = 0 := Nat.div_eq_of_lt (by omega)
    dsimp only [y_A, y_B]
    simp only [add_zero, hp1_mA m le_rfl, hp1_mA (m + 1) (by omega), hp1_mA (m + 2) (by omega),
      hp1_mB m le_rfl, hp1_mB (m + 1) (by omega), hp1_mB (m + 2) (by omega),
      hA0, hA1, hA0', hA1', hA2, hB0, hB1, hB0', hB1', hB2,
      Nat.zero_mod, Nat.zero_div, h1_mod, h1_div, hg1_mod, hg1_div, hg_mod, hg_div]
    rw [show j₀ + (m + 1) = j₀ + m + 1 by omega]
    push_cast [show 1 ≤ g by omega]
    ring
  refine ⟨y_A, y_B, hy_lt t_A htA_lt, hy_lt t_B htB_lt, hdisj.1, hdisj.2.1, hdisj.2.2,
    hp1_out t_A, hp2_out_A, hp1_out t_B, hp2_out_B, ?_, hpart_c⟩
  -- Part (b): specialize hpart_c to Q := fun _ => 1!
  have hb := hpart_c (fun _ => 1) 0
  have hrew_sum : ∀ y, psiWeighted g B₁ p₁ p₂ 0 (fun _ => 1) y =
      (gSumTrunc g B₁ (p₁ * y) : ℤ) - (gSumTrunc g B₁ (p₂ * y) : ℤ) := fun y => by
    unfold psiWeighted gSumTrunc; simp [Finset.sum_sub_distrib]
  simp only [hrew_sum, mul_one] at hb
  exact hb

/-! ## 6. Lemma `lem:block_pair_iso`: Double-Zero-Guarded Pair Isolation with `|w₁| ≠ |w₂|` -/

set_option maxHeartbeats 800000 in
/-- **Paper: D14 §3, Lemma `lem:block_pair_iso`
(Universal Double-Zero-Guarded Pair Isolation with `|w₁| ≠ |w₂|`)**:
For `g ≥ 2`, `r ≥ 2`, non-coboundary `φ : (Fin r → ℕ) → ℤ` with `φ(0) = 0`, and `1 ≤ p₁ < p₂`
with `Nat.Coprime p₂ g`, there exist `B_tot ≥ 1`, `0 ≤ z₀ < z₁`, and `q ≥ 1` such that:
- (a) `w_ℓ := PhiPad g r φ (p_ℓ * z₁) - PhiPad g r φ (p_ℓ * z₀)` satisfies `|w₁| ≠ |w₂|`;
- (b) with `y_ε := z_ε * g^{q + (r - 1)} < g^{B_tot}`, for every `j : ℕ`, `n_lo < g^j`, `n_hi : ℕ`,
  setting `n_ε := n_lo + y_ε * g^j + n_hi * g^{j + B_tot}`,
  `PhiBlock g r φ (p_ℓ * n₁) - PhiBlock g r φ (p_ℓ * n₀) = w_ℓ` for `ℓ ∈ {1, 2}`. -/
theorem lem_block_pair_iso {g r p₁ p₂ : ℕ} (hg : 2 ≤ g) (hr : 2 ≤ r)
    (hp₁ : 1 ≤ p₁) (hp12 : p₁ < p₂) (hcop : Nat.Coprime p₂ g)
    {φ : (Fin r → ℕ) → ℤ} (hφ0 : φ (fun _ => 0) = 0) (hnc : NonCoboundary g r φ) :
    ∃ (q B_tot z₀ z₁ : ℕ), z₀ < z₁ ∧
      z₁ * g ^ (q + (r - 1)) < g ^ B_tot ∧
      let w₁ : ℤ := PhiPad g r φ (p₁ * z₁) - PhiPad g r φ (p₁ * z₀)
      let w₂ : ℤ := PhiPad g r φ (p₂ * z₁) - PhiPad g r φ (p₂ * z₀)
      |w₁| ≠ |w₂| ∧
      (∀ (j n_lo n_hi : ℕ), n_lo < g ^ j →
        let n₀ := n_lo + (z₀ * g ^ (q + (r - 1))) * g ^ j + n_hi * g ^ (j + B_tot)
        let n₁ := n_lo + (z₁ * g ^ (q + (r - 1))) * g ^ j + n_hi * g ^ (j + B_tot)
        PhiBlock g r φ (p₁ * n₁) - PhiBlock g r φ (p₁ * n₀) = w₁ ∧
        PhiBlock g r φ (p₂ * n₁) - PhiBlock g r φ (p₂ * n₀) = w₂) := by
  -- Obtain t₀ with J_φ(t₀) ≠ 0 and apply lem_block_kcube_iso at k = 1!
  obtain ⟨t₀, _, _, ht₀_nz⟩ := lem_split_jump_nonvanishing hg hr hφ0 hnc
  set q₀ := Nat.clog g (2 * p₂ + 1) + 1
  set m := (r - 1) + (Nat.clog g (2 * p₂ ^ 2 + 1) + 1)
  set U_A := g ^ (r - 1) - 1
  set U_B := t₀ * g ^ (r - 1) + U_A
  set s := max (2 * r + 1) (r + Nat.clog g (U_B + 3) + 1)
  have hq₀ : (1 + 1) * p₂ < g ^ q₀ := by
    have h1 : 2 * p₂ + 1 ≤ g ^ Nat.clog g (2 * p₂ + 1) := Nat.le_pow_clog (by omega) _
    have h2 : g ^ Nat.clog g (2 * p₂ + 1) ≤ g ^ q₀ := Nat.pow_le_pow_right (by omega) (by dsimp [q₀]; omega)
    omega
  have hm_ge : r ≤ m := by dsimp [m]; omega
  have hm_bd : (1 + 1) * p₂ ^ 2 < g ^ (m - (r - 1)) := by
    have h1 : 2 * p₂ ^ 2 + 1 ≤ g ^ Nat.clog g (2 * p₂ ^ 2 + 1) := Nat.le_pow_clog (by omega) _
    have h2 : g ^ Nat.clog g (2 * p₂ ^ 2 + 1) ≤ g ^ (m - (r - 1)) :=
      Nat.pow_le_pow_right (by omega) (by dsimp [m]; omega)
    omega
  have hs_ge : 2 * r + 1 ≤ s := le_max_left _ _
  have hs_bd : t₀ * g ^ (r - 1) + (g ^ (r - 1) - 1) + 2 < g ^ (s - r) := by
    have h1 : U_B + 3 ≤ g ^ Nat.clog g (U_B + 3) := Nat.le_pow_clog (by omega) _
    have h2 : Nat.clog g (U_B + 3) ≤ s - r := by
      have : r + Nat.clog g (U_B + 3) + 1 ≤ s := le_max_right _ _
      omega
    have h3 : g ^ Nat.clog g (U_B + 3) ≤ g ^ (s - r) := Nat.pow_le_pow_right (by omega) h2
    have hUB_def : U_B = t₀ * g ^ (r - 1) + (g ^ (r - 1) - 1) := rfl
    omega
  set u_top := r + Nat.clog g (p₂ * (g ^ m / p₂ + g ^ s * g ^ m + 1) + 1) + 1
  obtain ⟨t_A, t_B, htA_lt, htB_lt, _, _, hcore⟩ :=
    lem_block_kcube_iso (k := 1) (u_top := u_top) hg hr le_rfl hp₁ hp12 hcop hφ0 ht₀_nz hq₀ hm_ge hm_bd hs_ge hs_bd (by omega)
  set w₁ := g ^ m / p₂
  set z_A := w₁ + t_A * g ^ m
  set z_B := w₁ + t_B * g ^ m
  have htop : p₂ * (max z_A z_B + 1) < g ^ (m + s + u_top - r) := by
    have hz_le : max z_A z_B ≤ g ^ m / p₂ + g ^ s * g ^ m := by
      dsimp [z_A, z_B, w₁]
      apply max_le <;> exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    have h1 : p₂ * (g ^ m / p₂ + g ^ s * g ^ m + 1) + 1 ≤ g ^ Nat.clog g (p₂ * (g ^ m / p₂ + g ^ s * g ^ m + 1) + 1) :=
      Nat.le_pow_clog (by omega) _
    have h2 : g ^ Nat.clog g (p₂ * (g ^ m / p₂ + g ^ s * g ^ m + 1) + 1) ≤ g ^ (m + s + u_top - r) :=
      Nat.pow_le_pow_right (by omega) (by dsimp [u_top]; omega)
    have h3 : p₂ * (max z_A z_B + 1) ≤ p₂ * (g ^ m / p₂ + g ^ s * g ^ m + 1) :=
      Nat.mul_le_mul_left p₂ (by omega)
    omega
  -- Helper: double-zero-guarded isolation for ANY z₀ ≤ z₁ with p₂ * z₁ < g^{M_z}!
  have hiso : ∀ (M_z z₀ z₁ : ℕ), z₀ ≤ z₁ → p₂ * z₁ < g ^ M_z →
      let q_g := q₀ + (r - 1)
      let B_g := q_g + M_z + (r - 1)
      z₁ * g ^ q_g < g ^ B_g ∧
      ∀ (p : ℕ), p ≤ p₂ → ∀ (j n_lo n_hi : ℕ), n_lo < g ^ j →
        let n₀ := n_lo + (z₀ * g ^ q_g) * g ^ j + n_hi * g ^ (j + B_g)
        let n₁ := n_lo + (z₁ * g ^ q_g) * g ^ j + n_hi * g ^ (j + B_g)
        PhiBlock g r φ (p * n₁) - PhiBlock g r φ (p * n₀) =
          PhiPad g r φ (p * z₁) - PhiPad g r φ (p * z₀) := by
    intro M_z z₀ z₁ hz01 hz1 q_g B_g
    have hz1_lt : z₁ * g ^ q_g < g ^ B_g := by
      have hpow : g ^ B_g = g ^ (M_z + (r - 1)) * g ^ q_g := by dsimp [B_g]; rw [← pow_add]; ring_nf
      rw [hpow]
      have : z₁ < g ^ (M_z + (r - 1)) := by
        have h1 : z₁ ≤ p₂ * z₁ := Nat.le_mul_of_pos_left _ (by omega)
        have h2 : g ^ M_z ≤ g ^ (M_z + (r - 1)) := Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
        omega
      exact Nat.mul_lt_mul_of_pos_right this (pow_pos (by omega : 0 < g) _)
    refine ⟨hz1_lt, ?_⟩
    intro p hp j n_lo n_hi hn_lo n₀ n₁
    have hL : p * n_lo < g ^ (j + q₀) := by
      rw [pow_add, mul_comm (g ^ j)]
      calc p * n_lo ≤ p₂ * n_lo := Nat.mul_le_mul_right _ hp
        _ < p₂ * g ^ j := Nat.mul_lt_mul_of_pos_left hn_lo (by omega)
        _ ≤ (2 * p₂) * g ^ j := Nat.mul_le_mul_right _ (by omega)
        _ ≤ g ^ q₀ * g ^ j := Nat.mul_le_mul_right _ hq₀.le
    have hL2 : p * n_lo < g ^ (j + q_g) :=
      lt_of_lt_of_le hL (Nat.pow_le_pow_right (by omega) (by dsimp [q_g]; omega))
    have hmid_lt : ∀ z ≤ z₁, p * n_lo + p * z * g ^ (j + q_g) < g ^ (j + q_g + M_z) := by
      intro z hz
      have hpz : p * z < g ^ M_z := lt_of_le_of_lt (Nat.mul_le_mul hp hz) hz1
      have hpow : g ^ (j + q_g + M_z) = g ^ M_z * g ^ (j + q_g) := by rw [← pow_add]; congr 1; omega
      rw [hpow]
      have : (p * z + 1) * g ^ (j + q_g) ≤ g ^ M_z * g ^ (j + q_g) := Nat.mul_le_mul_right _ hpz
      nlinarith
    have hmid_lt2 : ∀ z ≤ z₁, p * n_lo + p * z * g ^ (j + q_g) < g ^ (j + B_g) := fun z hz =>
      lt_of_lt_of_le (hmid_lt z hz) (Nat.pow_le_pow_right (by omega) (by dsimp [B_g]; omega))
    have harg : ∀ z, p * (n_lo + (z * g ^ q_g) * g ^ j + n_hi * g ^ (j + B_g)) =
        p * n_lo + p * z * g ^ (j + q_g) + (p * n_hi) * g ^ (j + B_g) := fun z => by
      rw [pow_add]; ring
    set N := max (p * n₁) (p * n₀) + 1 + (j + B_g)
    have hn1_lt : p * n₁ < g ^ N := lt_of_lt_of_le (lt_gpow_succ hg _) (Nat.pow_le_pow_right (by omega) (by omega))
    have hn0_lt : p * n₀ < g ^ N := lt_of_lt_of_le (lt_gpow_succ hg _) (Nat.pow_le_pow_right (by omega) (by omega))
    rw [PhiBlock_eq_sum_range hg hφ0 hn1_lt, PhiBlock_eq_sum_range hg hφ0 hn0_lt, ← Finset.sum_sub_distrib]
    have hsub : Ico (j + q₀) (j + q_g + M_z) ⊆ range N := by
      intro i hi; rw [mem_Ico] at hi; rw [mem_range]; omega
    rw [← Finset.sum_subset hsub]
    · unfold PhiPad
      have hpad1 : g ^ (r - 1) * (p * z₁) < g ^ (M_z + (r - 1)) := by
        rw [pow_add, mul_comm (g ^ M_z)]
        exact Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hp) hz1) (pow_pos (by omega : 0 < g) _)
      have hpad0 : g ^ (r - 1) * (p * z₀) < g ^ (M_z + (r - 1)) := by
        rw [pow_add, mul_comm (g ^ M_z)]
        exact Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt (Nat.mul_le_mul hp hz01) hz1) (pow_pos (by omega : 0 < g) _)
      rw [PhiBlock_eq_sum_range hg hφ0 hpad1, PhiBlock_eq_sum_range hg hφ0 hpad0, ← Finset.sum_sub_distrib]
      refine Finset.sum_bij (fun i _ => i - (j + q₀)) ?_ ?_ ?_ ?_
      · intro i hi; rw [mem_Ico] at hi; rw [mem_range]; dsimp [q_g] at hi; omega
      · intro i₁ h₁ i₂ h₂ heq; rw [mem_Ico] at h₁ h₂; omega
      · intro d hd; rw [mem_range] at hd
        refine ⟨j + q₀ + d, by rw [mem_Ico]; dsimp [q_g]; omega, by omega⟩
      · intro i hi; rw [mem_Ico] at hi
        have hwin_eq : ∀ z ≤ z₁,
            gWin g r (p * (n_lo + (z * g ^ q_g) * g ^ j + n_hi * g ^ (j + B_g))) i =
            gWin g r (g ^ (r - 1) * (p * z)) (i - (j + q₀)) := by
          intro z hz; ext idx; unfold gWin
          rw [harg z, (gDigit_add_mul_pow hg (hmid_lt2 z hz)).1 (i + idx.val) (by dsimp [B_g]; omega)]
          by_cases hlt : i + idx.val < j + q_g
          · rw [(gDigit_add_mul_pow hg hL2).1 _ hlt,
              gDigit_eq_zero_of_lt (lt_of_lt_of_le hL (Nat.pow_le_pow_right (by omega) (by omega))),
              (gDigit_mul_pow_left hg).1 _ (by dsimp [q_g] at hlt; omega)]
          · push Not at hlt
            have heq1 : i + idx.val = (j + q_g) + (i + idx.val - (j + q_g)) := by omega
            have heq2 : i - (j + q₀) + idx.val = (r - 1) + (i + idx.val - (j + q_g)) := by dsimp [q_g] at hlt ⊢; omega
            rw [heq2, (gDigit_mul_pow_left hg).2]
            conv_lhs => rw [heq1]
            exact (gDigit_add_mul_pow hg hL2).2 _
        dsimp only [n₀, n₁]
        rw [hwin_eq z₁ le_rfl, hwin_eq z₀ hz01]
    · intro i _ hi; rw [mem_Ico] at hi
      have hwin_out : gWin g r (p * n₁) i = gWin g r (p * n₀) i := by
        ext idx; unfold gWin
        dsimp only [n₀, n₁]; rw [harg z₁, harg z₀]
        by_cases hlo : i < j + q₀
        · rw [(gDigit_add_mul_pow hg (hmid_lt2 z₁ le_rfl)).1 _ (by dsimp [B_g, q_g]; omega),
              (gDigit_add_mul_pow hg (hmid_lt2 z₀ hz01)).1 _ (by dsimp [B_g, q_g]; omega),
              (gDigit_add_mul_pow hg hL2).1 _ (by dsimp [q_g]; omega),
              (gDigit_add_mul_pow hg hL2).1 _ (by dsimp [q_g]; omega)]
        · have hge : j + q_g + M_z ≤ i := by omega
          by_cases hlt : i + idx.val < j + B_g
          · rw [(gDigit_add_mul_pow hg (hmid_lt2 z₁ le_rfl)).1 _ hlt,
                (gDigit_add_mul_pow hg (hmid_lt2 z₀ hz01)).1 _ hlt,
                gDigit_eq_zero_of_lt (lt_of_lt_of_le (hmid_lt z₁ le_rfl) (Nat.pow_le_pow_right (by omega) (by omega))),
                gDigit_eq_zero_of_lt (lt_of_lt_of_le (hmid_lt z₀ hz01) (Nat.pow_le_pow_right (by omega) (by omega)))]
          · have heq : i + idx.val = (j + B_g) + (i + idx.val - (j + B_g)) := by omega
            conv_lhs => rw [heq]
            conv_rhs => rw [heq]
            rw [(gDigit_add_mul_pow hg (hmid_lt2 z₁ le_rfl)).2,
                (gDigit_add_mul_pow hg (hmid_lt2 z₀ hz01)).2]
      rw [hwin_out, sub_self]
  -- Now evaluate the two increments u_ℓ = PhiPad(p_ℓ*(z_A+1)) - PhiPad(p_ℓ*z_A) and
  -- v_ℓ = PhiPad(p_ℓ*(z_B+1)) - PhiPad(p_ℓ*z_B) using hcore at j = 0, n_lo = 0, n_hi = 0, h_lo = 0, h_hi = 0!
  set M_base := m + s + u_top - r
  have hzA_bd : p₂ * (z_A + 1) < g ^ M_base :=
    lt_of_le_of_lt (Nat.mul_le_mul_left p₂ (by omega)) htop
  have hzB_bd : p₂ * (z_B + 1) < g ^ M_base :=
    lt_of_le_of_lt (Nat.mul_le_mul_left p₂ (by omega)) htop
  set u₁ : ℤ := PhiPad g r φ (p₁ * (z_A + 1)) - PhiPad g r φ (p₁ * z_A)
  set u₂ : ℤ := PhiPad g r φ (p₂ * (z_A + 1)) - PhiPad g r φ (p₂ * z_A)
  set v₁ : ℤ := PhiPad g r φ (p₁ * (z_B + 1)) - PhiPad g r φ (p₁ * z_B)
  set v₂ : ℤ := PhiPad g r φ (p₂ * (z_B + 1)) - PhiPad g r φ (p₂ * z_B)
  have huv : v₁ = u₁ ∧ v₂ - u₂ = -splitJump g r φ t₀ := by
    have h0 := hcore htop 0 0 0 (fun _ => 0) (fun _ => 0) (by simp) (fun _ => by simp)
    have hk1 : ∀ (f : ℕ → ℤ) (hv x : ℕ), kCubeDiff 1 f (fun _ => hv) x = f x - f (x + hv) := by
      intro f hv x
      unfold kCubeDiff
      have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ => false, fun _ => true} := by
        ext ω; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
        cases h0 : ω 0
        · left; ext i; fin_cases i; exact h0
        · right; ext i; fin_cases i; exact h0
      rw [huniv, Finset.sum_pair (by intro heq; have := congrFun heq 0; simp at this)]
      have hc0 : (Finset.univ.filter (fun _ : Fin 1 => false = true)) = ∅ := by simp
      have hc1 : (Finset.univ.filter (fun _ : Fin 1 => true = true)) = {0} := by
        ext i; fin_cases i; simp
      rw [hc0, hc1]; simp; ring
    have hp1_eq := h0.1
    have hp2_eq := h0.2.1
    rw [hk1, hk1] at hp1_eq hp2_eq
    have hiso_A1 := (hiso M_base z_A (z_A + 1) (Nat.le_succ _) hzA_bd).2 p₁ hp12.le 0 0 0 (by simp)
    have hiso_B1 := (hiso M_base z_B (z_B + 1) (Nat.le_succ _) hzB_bd).2 p₁ hp12.le 0 0 0 (by simp)
    have hiso_A2 := (hiso M_base z_A (z_A + 1) (Nat.le_succ _) hzA_bd).2 p₂ le_rfl 0 0 0 (by simp)
    have hiso_B2 := (hiso M_base z_B (z_B + 1) (Nat.le_succ _) hzB_bd).2 p₂ le_rfl 0 0 0 (by simp)
    simp only [zero_add, pow_zero, mul_one, zero_mul, add_zero] at hp1_eq hp2_eq hiso_A1 hiso_B1 hiso_A2 hiso_B2
    have hmul_comm : ∀ z, g ^ (q₀ + (r - 1)) * z = z * g ^ (q₀ + (r - 1)) := fun z => mul_comm _ _
    have hmul_add : ∀ z, z * g ^ (q₀ + (r - 1)) + g ^ (q₀ + (r - 1)) = (z + 1) * g ^ (q₀ + (r - 1)) := fun z => by ring
    rw [hmul_comm z_A, hmul_comm z_B, hmul_add z_A, hmul_add z_B] at hp1_eq hp2_eq
    constructor <;> linarith
  -- Case split on |u₁| ≠ |u₂| vs |v₁| ≠ |v₂| vs two-block concatenation!
  by_cases hA : |u₁| ≠ |u₂|
  · obtain ⟨hlt, hfn⟩ := hiso M_base z_A (z_A + 1) (Nat.le_succ _) hzA_bd
    exact ⟨q₀, q₀ + (r - 1) + M_base + (r - 1), z_A, z_A + 1, Nat.lt_succ_self _, hlt, hA,
      fun j n_lo n_hi hn_lo => ⟨hfn p₁ hp12.le j n_lo n_hi hn_lo, hfn p₂ le_rfl j n_lo n_hi hn_lo⟩⟩
  · by_cases hB : |v₁| ≠ |v₂|
    · obtain ⟨hlt, hfn⟩ := hiso M_base z_B (z_B + 1) (Nat.le_succ _) hzB_bd
      exact ⟨q₀, q₀ + (r - 1) + M_base + (r - 1), z_B, z_B + 1, Nat.lt_succ_self _, hlt, hB,
        fun j n_lo n_hi hn_lo => ⟨hfn p₁ hp12.le j n_lo n_hi hn_lo, hfn p₂ le_rfl j n_lo n_hi hn_lo⟩⟩
    · -- Both |u₁| = |u₂| and |v₁| = |v₂|, with v₁ = u₁ and v₂ ≠ u₂, so v₂ = -u₂ and |u₁| = |u₂| > 0!
      push Not at hA hB
      have hsum_nz : |v₁ + u₁| ≠ |v₂ + u₂| := by
        have hne : v₂ ≠ u₂ := by intro h; apply ht₀_nz; linarith [huv.2]
        have hv2_neg : v₂ = -u₂ := by
          have : |v₂| = |u₂| := by rw [← hB, huv.1, hA]
          rcases abs_eq_abs.mp this with h | h
          · exact absurd h hne
          · exact h
        have hu2_nz : u₂ ≠ 0 := by intro h; apply hne; rw [hv2_neg, h, neg_zero]
        have hu1_nz : u₁ ≠ 0 := by intro h; rw [h, abs_zero] at hA; exact hu2_nz (abs_eq_zero.mp hA.symm)
        rw [huv.1, hv2_neg, neg_add_cancel, abs_zero]
        intro habs
        have : u₁ + u₁ = 0 := abs_eq_zero.mp habs
        omega
      -- Concatenate two disjoint blocks separated by S_sep = M_base + (r - 1):
      -- z₀' = z_B + z_A * g^{S_sep}, z₁' = (z_B + 1) + (z_A + 1) * g^{S_sep}!
      set S_sep := M_base + (r - 1)
      set z₀' := z_B + z_A * g ^ S_sep
      set z₁' := (z_B + 1) + (z_A + 1) * g ^ S_sep
      have hz_lt' : z₀' < z₁' := by
        dsimp [z₀', z₁']
        have : z_A * g ^ S_sep ≤ (z_A + 1) * g ^ S_sep := Nat.mul_le_mul_right _ (Nat.le_succ _)
        omega
      set M_z2 := S_sep + M_base
      have hz1'_bd : p₂ * z₁' < g ^ M_z2 := by
        have hpow : g ^ M_z2 = g ^ M_base * g ^ S_sep := by dsimp [M_z2]; rw [← pow_add]; congr 1; omega
        rw [hpow]
        have h1 : p₂ * (z_B + 1) < g ^ S_sep :=
          lt_of_lt_of_le hzB_bd (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))
        have h2 : (p₂ * (z_A + 1) + 1) * g ^ S_sep ≤ g ^ M_base * g ^ S_sep :=
          Nat.mul_le_mul_right _ hzA_bd
        have h3 : p₂ * z₁' = p₂ * (z_B + 1) + p₂ * (z_A + 1) * g ^ S_sep := by dsimp [z₁']; ring
        nlinarith
      -- Show PhiPad(p * z₁') - PhiPad(p * z₀') = (PhiPad(p*(z_B+1)) - PhiPad(p*z_B)) + (PhiPad(p*(z_A+1)) - PhiPad(p*z_A))!
      have hadd_pad : ∀ p ≤ p₂,
          PhiPad g r φ (p * z₁') - PhiPad g r φ (p * z₀') =
          (PhiPad g r φ (p * (z_B + 1)) - PhiPad g r φ (p * z_B)) +
          (PhiPad g r φ (p * (z_A + 1)) - PhiPad g r φ (p * z_A)) := by
        intro p hp
        have hsplit_one : ∀ (a b : ℕ), p * a < g ^ M_base → p * b < g ^ M_base →
            PhiPad g r φ (p * (b + a * g ^ S_sep)) = PhiPad g r φ (p * b) + PhiPad g r φ (p * a) := by
          intro a b ha hb
          unfold PhiPad
          have harg : g ^ (r - 1) * (p * (b + a * g ^ S_sep)) =
              g ^ (r - 1) * (p * b) + (g ^ (r - 1) * (p * a)) * g ^ S_sep := by ring
          have hb_lt : g ^ (r - 1) * (p * b) < g ^ S_sep := by
            have hp : g ^ S_sep = g ^ (r - 1) * g ^ M_base := by dsimp [S_sep]; rw [← pow_add]; congr 1; omega
            rw [hp]; exact Nat.mul_lt_mul_of_pos_left hb (pow_pos (by omega : 0 < g) _)
          have ha_lt : g ^ (r - 1) * (p * a) < g ^ (M_base + (r - 1)) := by
            have hp : g ^ (M_base + (r - 1)) = g ^ (r - 1) * g ^ M_base := by rw [← pow_add]; congr 1; omega
            rw [hp]; exact Nat.mul_lt_mul_of_pos_left ha (pow_pos (by omega : 0 < g) _)
          have htot_lt : g ^ (r - 1) * (p * (b + a * g ^ S_sep)) < g ^ (S_sep + (M_base + (r - 1))) := by
            have hpow : g ^ (S_sep + (M_base + (r - 1))) = g ^ (M_base + (r - 1)) * g ^ S_sep := by
              rw [← pow_add]
            rw [harg, hpow]
            have h3 : (g ^ (r - 1) * (p * a) + 1) * g ^ S_sep ≤ g ^ (M_base + (r - 1)) * g ^ S_sep :=
              Nat.mul_le_mul_right _ ha_lt
            nlinarith
          rw [PhiBlock_eq_sum_range hg hφ0 htot_lt, Finset.sum_range_add,
            PhiBlock_eq_sum_range hg hφ0 hb_lt, PhiBlock_eq_sum_range hg hφ0 ha_lt]
          congr 1
          · refine Finset.sum_congr rfl fun i hi => ?_
            rw [mem_range] at hi; congr 1; ext idx; unfold gWin
            rw [harg]
            by_cases hlt : i + idx.val < S_sep
            · exact (gDigit_add_mul_pow hg hb_lt).1 _ hlt
            · push Not at hlt
              have heq : i + idx.val = S_sep + (i + idx.val - S_sep) := by omega
              rw [gDigit_eq_zero_of_lt (lt_of_lt_of_le hb_lt (Nat.pow_le_pow_right (by omega) hlt))]
              conv_lhs => rw [heq]
              rw [(gDigit_add_mul_pow hg hb_lt).2, (gDigit_mul_pow_left hg).1 _ (by omega)]
          · refine Finset.sum_congr rfl fun i _ => ?_
            congr 1; ext idx; unfold gWin
            rw [harg, show S_sep + i + idx.val = S_sep + (i + idx.val) by omega,
              (gDigit_add_mul_pow hg hb_lt).2]
        rw [hsplit_one (z_A + 1) (z_B + 1) (lt_of_le_of_lt (Nat.mul_le_mul_right _ hp) hzA_bd)
              (lt_of_le_of_lt (Nat.mul_le_mul_right _ hp) hzB_bd),
            hsplit_one z_A z_B (lt_of_le_of_lt (Nat.mul_le_mul hp (Nat.le_succ _)) hzA_bd)
              (lt_of_le_of_lt (Nat.mul_le_mul hp (Nat.le_succ _)) hzB_bd)]
        ring
      obtain ⟨hlt, hfn⟩ := hiso M_z2 z₀' z₁' hz_lt'.le hz1'_bd
      refine ⟨q₀, q₀ + (r - 1) + M_z2 + (r - 1), z₀', z₁', hz_lt', hlt, ?_, ?_⟩
      · rw [hadd_pad p₁ hp12.le, hadd_pad p₂ le_rfl]
        exact hsum_nz
      · intro j n_lo n_hi hn_lo
        exact ⟨hfn p₁ hp12.le j n_lo n_hi hn_lo, hfn p₂ le_rfl j n_lo n_hi hn_lo⟩

#print axioms lem_split_jump_nonvanishing
#print axioms lem_block_kcube_iso
#print axioms lem_unit_step_pair
#print axioms lem_block_pair_iso

end DigitSums.D14BlockCore
