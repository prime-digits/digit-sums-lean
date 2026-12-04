import Mathlib
import DigitSums.D8Exhaustive
import DigitSums.PaperIIbBitwise

/-!
# D10 (Digit-constrained primes in residue classes): elementary and finite core

Paper: `papers/D10-distribution/distribution.tex` (whole paper provisional).

This file formalizes the elementary / finite statements of D10 that the analytic arguments
rest on. Nothing analytic (Vaughan, Perron, Shiu, Siegel, large sieve, ...) is formalized here.

* §1 digit identities: block splitting (Lemma `pvwb-lem:wbvk-C`(i)), the reductions
  `n = 2^v m`, `m = 2u+1` of the divisor theorem (`pvdv-thm:divisor`).
* §2 the arithmetic core of carry isolation (Lemma `pvw3-lem:carry`): steps (1)–(3), the
  `±1` jump `Δ(y[2]) - Δ(y[1]) = (-1)^{k+1}`, and the final numerical factor.
* §3 the exact "independent blocks" average behind `β_I`, `β_{II}` (Props `pvw3-prop:typeI`,
  `pvw3-prop:typeII`).
* §4 the parameter conditions (P2)–(P10) of Prop `pvw3-prop:typeII` for all `L ≥ L₀` (the paper
  says these were "checked with floors by a short computer program"), the exponent conditions of
  Prop `pvw3-prop:typeI`, the constants of the conclusions, and the deduction (i) ⇒ (ii).
* §5 Remark `pvwb-rem:wbvk-relative`(a): the empty reduced class modulo `2^{k+2}-1`.
* §6 Corollary `pvw3-cor:W3CNR-edge` and Remark (b) after Theorem `pvw3-thm:W3CNR`.
* §7 Lemma `pvwb-lem:wbvk-E` (major arcs).
-/

namespace DigitSums
namespace D10Core

open Finset

/-! ## §1 Digit identities -/

theorem s_one' : s 1 = 1 := by norm_num [s]

/-- `s(a + 2^v b) = s(a) + s(b)` for `a < 2^v` (re-export). -/
theorem s_split {v a b : ℕ} (ha : a < 2 ^ v) : s (a + 2 ^ v * b) = s a + s b :=
  D8Exhaustive.s_add_two_pow_mul v a b ha

theorem s_two_pow_mul (v u : ℕ) : s (2 ^ v * u) = s u := D8Exhaustive.s_two_pow_mul v u

theorem s_two_pow (r : ℕ) : s (2 ^ r) = 1 := by
  simpa [s_one'] using s_two_pow_mul r 1

/-- `s(2^r + x) = s(x) + 1` for `x < 2^r`. -/
theorem s_two_pow_add {r x : ℕ} (hx : x < 2 ^ r) : s (2 ^ r + x) = s x + 1 := by
  have := s_split (b := 1) hx
  rw [s_one', mul_one] at this
  rw [add_comm]; exact this

/-- **Lemma `pvwb-lem:wbvk-C`(i), the block identity.**
Paper: D10 §2.2 (WBVK), proof of Lemma \ref{pvwb-lem:wbvk-C}(i).
For `j ≥ M`, `h₀ < 2^M` and `m < 2^{j-M}`: `s(P 2^j + 2^M m + h₀) = s(P) + s(h₀) + s(m)`.
(Only the digit identity; the bookkeeping of the main terms is not formalized.) -/
theorem wbvkC_block {M j P m h₀ : ℕ} (hMj : M ≤ j) (hh : h₀ < 2 ^ M) (hm : m < 2 ^ (j - M)) :
    s (P * 2 ^ j + 2 ^ M * m + h₀) = s P + s h₀ + s m := by
  obtain ⟨d, rfl⟩ : ∃ d, j = M + d := ⟨j - M, by omega⟩
  simp only [Nat.add_sub_cancel_left] at hm
  have e : P * 2 ^ (M + d) + 2 ^ M * m + h₀ = h₀ + 2 ^ M * (m + 2 ^ d * P) := by ring
  rw [e, s_split hh, s_split hm]; ring

/-- The block decomposition of `[0,t)`: `s(P_j 2^j + y) = s(P_j) + s(y)` for `y < 2^j`. -/
theorem block_prefix {j P y : ℕ} (hy : y < 2 ^ j) : s (P * 2 ^ j + y) = s P + s y := by
  rw [add_comm, mul_comm, s_split hy, add_comm]

/-- **Reduction in the proof of Theorem `pvdv-thm:divisor`.** `s(2^v m) = s(m)`, and for odd
`m = 2u + 1`: `s(m) = k ↔ s(u) = k - 1` (for `k ≥ 1`), and for odd `q`:
`q ∣ 2u+1 ↔ u ≡ (q-1)/2 (mod q)`. -/
theorem divisor_reduction_s (u k : ℕ) (hk : 1 ≤ k) : s (2 * u + 1) = k ↔ s u = k - 1 := by
  rw [DigitSums.s_two_mul_add_one]; omega

theorem divisor_reduction_dvd {q : ℕ} (hq : q % 2 = 1) (u : ℕ) :
    q ∣ 2 * u + 1 ↔ u % q = ((q - 1) / 2) % q := by
  have hq1 : 1 ≤ q := by omega
  set a := (q - 1) / 2 with ha
  have hqa : q = 2 * a + 1 := by omega
  constructor
  · intro h
    -- 2u + 1 ≡ 0 ≡ 2a + 1 (mod q), and 2 is invertible mod odd q
    have h2 : (2 * u + 1) % q = (2 * a + 1) % q := by
      rw [Nat.mod_eq_zero_of_dvd h, ← hqa, Nat.mod_self]
    have h3 : (2 * u) % q = (2 * a) % q := by
      have := Nat.ModEq.add_right_cancel' 1 h2
      exact this
    have hcop : Nat.Coprime 2 q := by
      rw [Nat.coprime_comm, Nat.coprime_two_right]; exact Nat.odd_iff.2 hq
    exact Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hcop) h3
  · intro h
    have h2 : (2 * u + 1) % q = (2 * a + 1) % q :=
      Nat.ModEq.add_right 1 (Nat.ModEq.mul_left 2 h)
    rw [← hqa, Nat.mod_self] at h2
    exact Nat.dvd_of_mod_eq_zero h2

/-! ## §2 Carry isolation (Lemma `pvw3-lem:carry`): the arithmetic core -/

/-- **Step (1)** of Lemma `pvw3-lem:carry`: at most `2^r` summands, each `< 2^j`, have sum
`< 2^{j+r}`; so the carry into position `j` is `< 2^r` and none reaches `j + r`. -/
theorem carry_into_block {ι : Type*} (S : Finset ι) (f : ι → ℕ) {j r : ℕ}
    (hS : S.card ≤ 2 ^ r) (hf : ∀ i ∈ S, f i < 2 ^ j) : ∑ i ∈ S, f i < 2 ^ (j + r) := by
  rcases S.eq_empty_or_nonempty with h | h
  · subst h; simp
  · calc ∑ i ∈ S, f i < ∑ _i ∈ S, 2 ^ j := Finset.sum_lt_sum_of_nonempty h hf
      _ = S.card * 2 ^ j := by simp
      _ ≤ 2 ^ r * 2 ^ j := Nat.mul_le_mul_right _ hS
      _ = 2 ^ (j + r) := by rw [pow_add, mul_comm]

/-- **Step (3)** of Lemma `pvw3-lem:carry`: with `a₁ = 2^r - k`, `a₂ = 2^{r+1} - k`
(`k ≤ 2^r`): `s(a₂ + λ) = s(a₁ + λ) + 1` for `λ < k`. -/
theorem carry_step3_lt {r k l : ℕ} (hk : k ≤ 2 ^ r) (hl : l < k) :
    s (2 ^ (r + 1) - k + l) = s (2 ^ r - k + l) + 1 := by
  have e : 2 ^ (r + 1) - k + l = 2 ^ r + (2 ^ r - k + l) := by rw [pow_succ]; omega
  rw [e, s_two_pow_add (by omega)]

/-- **Step (3)**, `λ = k`: `s(a₁ + k) = s(2^r) = 1 = s(2^{r+1}) = s(a₂ + k)`. -/
theorem carry_step3_eq {r k : ℕ} (hk : k ≤ 2 ^ r) :
    s (2 ^ r - k + k) = 1 ∧ s (2 ^ (r + 1) - k + k) = 1 := by
  have h2 : k ≤ 2 ^ (r + 1) := hk.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [Nat.sub_add_cancel hk, Nat.sub_add_cancel h2]
  exact ⟨s_two_pow r, s_two_pow (r + 1)⟩

/-- **Step (2)** of Lemma `pvw3-lem:carry`, as a digit identity: if the corner sum is
`A + 2^{j+r}(c + 2^{r+2} H)` with `A < 2^{j+r}` (step (1)) and `c < 2^{r+2}` (no carry leaves
the block), its digit sum is `s(A) + s(c) + s(H)`. -/
theorem block_value_split {j r A c H : ℕ} (hA : A < 2 ^ (j + r)) (hc : c < 2 ^ (r + 2)) :
    s (A + 2 ^ (j + r) * (c + 2 ^ (r + 2) * H)) = s A + s c + s H := by
  rw [s_split hA, s_split hc]; ring

/-- **Isolated-block swap** (Lemma `pvw3-lem:carry`, steps (1)–(3) combined).
Paper: D10 §2.1, proof of Lemma \ref{pvw3-lem:carry}.
If a corner sum has low part `A < 2^{j+r}`, block content `a_t + λ` at position `j + r`
(`a₁ = 2^r - k`, `a₂ = 2^{r+1} - k`, `λ ≤ k ≤ 2^r`) and high part `H`, then replacing `a₁` by
`a₂` raises the digit sum by exactly `1` if `λ < k` and leaves it unchanged if `λ = k`. -/
theorem isolated_block_swap {j r k l A H : ℕ} (hk : k ≤ 2 ^ r) (hl : l ≤ k)
    (hA : A < 2 ^ (j + r)) :
    s (A + 2 ^ (j + r) * ((2 ^ (r + 1) - k + l) + 2 ^ (r + 2) * H)) =
      s (A + 2 ^ (j + r) * ((2 ^ r - k + l) + 2 ^ (r + 2) * H)) + (if l < k then 1 else 0) := by
  have e1 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
  have e2 : 2 ^ (r + 2) = 4 * 2 ^ r := by rw [pow_add]; ring
  have h1 : 2 ^ (r + 1) - k + l < 2 ^ (r + 2) := by
    have : 0 < 2 ^ r := by positivity
    omega
  have h2 : 2 ^ r - k + l < 2 ^ (r + 2) := by
    have : 0 < 2 ^ r := by positivity
    omega
  rw [block_value_split hA h1, block_value_split hA h2]
  split_ifs with hlk
  · rw [carry_step3_lt hk hlk]; ring
  · have hlk' : l = k := by omega
    subst hlk'
    rw [(carry_step3_eq hk).1, (carry_step3_eq hk).2]; ring

/-- The alternating binomial sum `Σ_{λ<k} (-1)^λ C(k,λ) = (-1)^{k+1}` (`k ≥ 1`). -/
theorem alt_binom_lt {k : ℕ} (hk : 1 ≤ k) :
    ∑ l ∈ range k, (-1 : ℤ) ^ l * (k.choose l : ℤ) = (-1) ^ (k + 1) := by
  have h := Int.alternating_sum_range_choose (n := k)
  rw [if_neg (by omega), Finset.sum_range_succ, Nat.choose_self] at h
  have : (-1 : ℤ) ^ (k + 1) = - (-1) ^ k := by rw [pow_succ]; ring
  rw [this]; push_cast at h; linarith

/-- **The jump `Δ(y[2]) - Δ(y[1]) = (-1)^{k+1}`** of Lemma `pvw3-lem:carry`.
Paper: D10 §2.1, proof of Lemma \ref{pvw3-lem:carry}, the display after step (3).
Corners are subsets `e ⊆ {0,…,k-1}` (`λ = |e|`, sign `(-1)^λ`). If the corner sums are
`A_e + 2^{j+r}((a_t + |e|) + 2^{r+2} H_e)` with `A_e < 2^{j+r}` (low parts and high parts not
depending on `t`), then the signed digit-sum change from `a₁ = 2^r - k` to `a₂ = 2^{r+1} - k` is
exactly `(-1)^{k+1}`. -/
theorem carry_jump {j r k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 2 ^ r)
    (A H : Finset (Fin k) → ℕ) (hA : ∀ e, A e < 2 ^ (j + r)) :
    (∑ e : Finset (Fin k), (-1 : ℤ) ^ e.card *
        (s (A e + 2 ^ (j + r) * ((2 ^ (r + 1) - k + e.card) + 2 ^ (r + 2) * H e)) : ℤ)) -
      (∑ e : Finset (Fin k), (-1 : ℤ) ^ e.card *
        (s (A e + 2 ^ (j + r) * ((2 ^ r - k + e.card) + 2 ^ (r + 2) * H e)) : ℤ)) =
      (-1) ^ (k + 1) := by
  rw [← Finset.sum_sub_distrib]
  have step : ∀ e : Finset (Fin k), (-1 : ℤ) ^ e.card *
        (s (A e + 2 ^ (j + r) * ((2 ^ (r + 1) - k + e.card) + 2 ^ (r + 2) * H e)) : ℤ) -
      (-1 : ℤ) ^ e.card *
        (s (A e + 2 ^ (j + r) * ((2 ^ r - k + e.card) + 2 ^ (r + 2) * H e)) : ℤ) =
      (-1 : ℤ) ^ e.card * (if e.card < k then 1 else 0) := by
    intro e
    have hc : e.card ≤ k := by simpa using e.card_le_univ
    rw [isolated_block_swap hk hc (hA e)]
    push_cast; ring
  simp_rw [step]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := range (k + 1))
    (fun e _ => by simpa [Nat.lt_succ_iff] using e.card_le_univ)]
  have hfib : ∀ l ∈ range (k + 1),
      ∑ e ∈ univ.filter (fun e : Finset (Fin k) => e.card = l),
        (-1 : ℤ) ^ e.card * (if e.card < k then 1 else 0) =
      (k.choose l : ℤ) * ((-1 : ℤ) ^ l * (if l < k then 1 else 0)) := by
    intro l _
    rw [Finset.sum_congr rfl (fun e he => by rw [(Finset.mem_filter.1 he).2])]
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    have := Finset.card_powersetCard l (univ : Finset (Fin k))
    rw [Finset.card_univ, Fintype.card_fin] at this
    rw [← this, Finset.powersetCard_eq_filter]; simp
  rw [Finset.sum_congr rfl hfib, Finset.sum_range_succ]
  simp only [lt_irrefl, if_false, mul_zero, add_zero]
  rw [← alt_binom_lt hk1]
  refine Finset.sum_congr rfl (fun l hl => ?_)
  rw [if_pos (Finset.mem_range.1 hl)]; ring

/-- **The numerical factor** at the end of Lemma `pvw3-lem:carry`: with `B = 2r + 2`, if
`c ≤ 1 - 4 g²` (`c = |cos πγ|`, `g = ‖γ‖`) then `(2^B - 2 + 2c)/2^B ≤ 1 - 2^{-2r} g²`. -/
theorem carry_factor {r : ℕ} {c g : ℝ} (hc : c ≤ 1 - 4 * g ^ 2) :
    ((2 : ℝ) ^ (2 * r + 2) - 2 + 2 * c) / 2 ^ (2 * r + 2) ≤ 1 - g ^ 2 / 2 ^ (2 * r) := by
  have hp : (0 : ℝ) < 2 ^ (2 * r) := by positivity
  have e : (2 : ℝ) ^ (2 * r + 2) = 4 * 2 ^ (2 * r) := by rw [pow_add]; ring
  rw [e, div_le_iff₀ (by positivity)]
  have : g ^ 2 / 2 ^ (2 * r) * (4 * 2 ^ (2 * r)) = 4 * g ^ 2 := by field_simp
  have h1 : (1 - g ^ 2 / 2 ^ (2 * r)) * (4 * 2 ^ (2 * r)) = 4 * 2 ^ (2 * r) - 4 * g ^ 2 := by
    rw [sub_mul, this, one_mul]
  rw [h1]
  have : (1 : ℝ) ≤ 2 ^ (2 * r) := one_le_pow₀ (by norm_num)
  nlinarith [sq_nonneg g]

/-- The trigonometric input `cos(π t) ≤ 1 - 4t²` for `t ∈ [0, 1/2]` (applied with `t = ‖γ‖`,
`cos(π‖γ‖) = |cos πγ|`). -/
theorem cos_pi_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    Real.cos (Real.pi * t) ≤ 1 - 4 * t ^ 2 := by
  have hpi := Real.pi_gt_three
  have hpi' := Real.pi_lt_d2
  have hpos : 0 < Real.pi := Real.pi_pos
  rcases le_or_gt (Real.pi * t) 1 with ht | ht
  · -- Taylor bound with remainder, |πt| ≤ 1
    have hx : |Real.pi * t| ≤ 1 := by rwa [abs_of_nonneg (by positivity)]
    have hb := Real.cos_bound hx
    rw [abs_of_nonneg (by positivity : 0 ≤ Real.pi * t)] at hb
    have hb' := (abs_le.1 hb).2
    set x := Real.pi * t with hxdef
    clear_value x
    have hx0 : 0 ≤ x := by rw [hxdef]; positivity
    -- cos x ≤ 1 - x²/2 + (5/96) x⁴ ≤ 1 - x² (1/2 - 5/96) and x² ≥ 9 t²
    have h4 : x ^ 4 ≤ x ^ 2 := by
      have : x ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg x]
    have hpi9 : 9 ≤ Real.pi ^ 2 := by nlinarith
    have hx2 : 9 * t ^ 2 ≤ x ^ 2 := by
      rw [hxdef, mul_pow]; nlinarith [sq_nonneg t]
    nlinarith [sq_nonneg t]
  · -- sine bound near 1/2: cos(πt) = sin(π(1/2 - t)) ≤ π(1/2 - t) ≤ (1 - 2t)(1 + 2t)
    have e : Real.cos (Real.pi * t) = Real.sin (Real.pi * (1 / 2 - t)) := by
      rw [← Real.cos_pi_div_two_sub]; congr 1; ring
    rw [e]
    have hs := Real.sin_le (by nlinarith : 0 ≤ Real.pi * (1 / 2 - t))
    -- t > 1/π > 0.3 > (π/2 - 1)/2
    have ht3 : 0.3 < t := by
      by_contra hc
      have hc' : t ≤ 0.3 := le_of_not_gt hc
      nlinarith
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - t)
      (by linarith : (0 : ℝ) ≤ 2 + 4 * t - Real.pi)]

/-- `|cos πγ| ≤ 1 - 4‖γ‖²`, with `‖γ‖ = |γ - round γ|`. -/
theorem abs_cos_pi_le (γ : ℝ) : |Real.cos (Real.pi * γ)| ≤ 1 - 4 * |γ - round γ| ^ 2 := by
  set n := round γ
  have ht1 : |γ - n| ≤ 1 / 2 := abs_sub_round γ
  have ht0 : 0 ≤ |γ - n| := abs_nonneg _
  have e : Real.cos (Real.pi * γ) = (-1) ^ n * Real.cos (Real.pi * (γ - n)) := by
    rw [← Real.cos_add_int_mul_pi]; congr 1; ring
  have e2 : Real.cos (Real.pi * (γ - n)) = Real.cos (Real.pi * |γ - n|) := by
    rw [← Real.cos_abs (Real.pi * (γ - n)), abs_mul, abs_of_pos Real.pi_pos]
  rw [e, e2, abs_mul, abs_neg_one_zpow, one_mul]
  have hc : 0 ≤ Real.cos (Real.pi * |γ - n|) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> nlinarith [Real.pi_pos]
  rw [abs_of_nonneg hc]
  exact cos_pi_le ht0 ht1

/-- **The final factor of Lemma `pvw3-lem:carry`**, in the paper's form:
`(2^B - 2 + 2|cos πγ|)/2^B ≤ 1 - 2^{-2r}‖γ‖²` for `B = 2r + 2`. -/
theorem carry_factor_gamma (r : ℕ) (γ : ℝ) :
    ((2 : ℝ) ^ (2 * r + 2) - 2 + 2 * |Real.cos (Real.pi * γ)|) / 2 ^ (2 * r + 2) ≤
      1 - |γ - round γ| ^ 2 / 2 ^ (2 * r) :=
  carry_factor (abs_cos_pi_le γ)

/-! ## §3 The independent-blocks average behind `β_I` and `β_{II}` -/

/-- `Kblk B pat n u`: the number of `t < n` whose `B`-bit block `⌊u/2^{Bt}⌋ mod 2^B` equals `pat`
(the number of "isolated" blocks, Lemma `pvw3-lem:carry`). -/
def Kblk (B pat : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, u => (if u % 2 ^ B = pat then 1 else 0) + Kblk B pat n (u / 2 ^ B)

theorem sum_range_mul_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a b : ℕ) :
    ∑ u ∈ range (a * b), f u = ∑ i ∈ range b, ∑ j ∈ range a, f (j + a * i) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1; ring

theorem Kblk_low (B pat : ℕ) : ∀ n a b, a < 2 ^ (B * n) →
    Kblk B pat n (a + 2 ^ (B * n) * b) = Kblk B pat n a
  | 0, _, _, _ => rfl
  | n + 1, a, b, ha => by
    have hB : 0 < 2 ^ B := by positivity
    have e : 2 ^ (B * (n + 1)) = 2 ^ B * 2 ^ (B * n) := by rw [← pow_add]; ring_nf
    have h1 : (a + 2 ^ (B * (n + 1)) * b) % 2 ^ B = a % 2 ^ B := by
      rw [e, mul_assoc, Nat.add_mul_mod_self_left]
    have h2 : (a + 2 ^ (B * (n + 1)) * b) / 2 ^ B = a / 2 ^ B + 2 ^ (B * n) * b := by
      rw [e, mul_assoc, Nat.add_mul_div_left _ _ hB]
    have ha' : a / 2 ^ B < 2 ^ (B * n) := by
      rw [Nat.div_lt_iff_lt_mul hB]; rw [e] at ha; linarith [mul_comm (2 ^ B) (2 ^ (B * n))]
    simp only [Kblk, h1, h2, Kblk_low B pat n _ _ ha']

/-- **Exact block average.** For `pat < 2^B` and any `x` in a commutative semiring,
`Σ_{u < 2^{Bn}} x^{K(u)} = (2^B - 1 + x)^n`: the `n` blocks of a uniform `u` are independent and
each equals `pat` with probability `2^{-B}`. -/
theorem block_average {R : Type*} [CommSemiring R] (B pat : ℕ) (hpat : pat < 2 ^ B) (x : R) :
    ∀ n, ∑ u ∈ range (2 ^ (B * n)), x ^ Kblk B pat n u = (((2 ^ B - 1 : ℕ) : R) + x) ^ n
  | 0 => by simp [Kblk]
  | n + 1 => by
    have hB : 0 < 2 ^ B := by positivity
    have e : 2 ^ (B * (n + 1)) = 2 ^ B * 2 ^ (B * n) := by rw [← pow_add]; ring_nf
    rw [e, sum_range_mul_split]
    have inner : ∀ i, ∑ j ∈ range (2 ^ B), x ^ Kblk B pat (n + 1) (j + 2 ^ B * i) =
        (((2 ^ B - 1 : ℕ) : R) + x) * x ^ Kblk B pat n i := by
      intro i
      have hj : ∀ j ∈ range (2 ^ B), x ^ Kblk B pat (n + 1) (j + 2 ^ B * i) =
          x ^ (if j = pat then 1 else 0) * x ^ Kblk B pat n i := by
        intro j hj
        have hj' := Finset.mem_range.1 hj
        have h1 : (j + 2 ^ B * i) % 2 ^ B = j := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj']
        have h2 : (j + 2 ^ B * i) / 2 ^ B = i := by
          rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hj', zero_add]
        simp only [Kblk, h1, h2, pow_add]
      rw [Finset.sum_congr rfl hj, ← Finset.sum_mul]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 hpat), if_pos rfl, pow_one,
        Finset.sum_congr rfl (fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj), pow_zero]),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.2 hpat), Finset.card_range,
        nsmul_eq_mul, mul_one, add_comm]
    rw [Finset.sum_congr rfl (fun i _ => inner i), ← Finset.mul_sum, block_average B pat hpat x n,
      pow_succ, mul_comm]

/-- The same average over `u < 2^{Bn+e}` (extra free top bits). -/
theorem block_average_ext {R : Type*} [CommSemiring R] (B pat : ℕ) (hpat : pat < 2 ^ B) (x : R)
    (n e : ℕ) :
    ∑ u ∈ range (2 ^ (B * n + e)), x ^ Kblk B pat n u =
      (2 ^ e : ℕ) * (((2 ^ B - 1 : ℕ) : R) + x) ^ n := by
  rw [pow_add, sum_range_mul_split]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl
    (fun j hj => by rw [Kblk_low B pat n j i (Finset.mem_range.1 hj)]))]
  rw [Finset.sum_const, Finset.card_range, block_average B pat hpat x n, nsmul_eq_mul]

/-- The real form: the average of `x^{K}` is `(1 - 2^{-B}(1 - x))^n`. -/
theorem block_average_real (B pat : ℕ) (hpat : pat < 2 ^ B) (x : ℝ) (n : ℕ) :
    (∑ u ∈ range (2 ^ (B * n)), x ^ Kblk B pat n u) / 2 ^ (B * n) =
      (1 - (1 - x) / 2 ^ B) ^ n := by
  rw [block_average B pat hpat x n]
  have h1 : (1 : ℕ) ≤ 2 ^ B := Nat.one_le_two_pow
  rw [Nat.cast_sub h1, pow_mul, ← div_pow]
  congr 1
  push_cast
  field_simp
  ring

/-- **`β_I`** (Prop `pvw3-prop:typeI`): blocks of `B = 4` bits, factor `x = 1 - ‖α‖²/4` from
Lemma `pvw3-lem:carry` with `r = 1`: the average is `(1 - 2^{-6}‖α‖²)^n`. -/
theorem betaI_average (pat : ℕ) (hpat : pat < 2 ^ 4) (g : ℝ) (n : ℕ) :
    (∑ u ∈ range (2 ^ (4 * n)), (1 - g ^ 2 / 4) ^ Kblk 4 pat n u) / 2 ^ (4 * n) =
      (1 - g ^ 2 / 2 ^ 6) ^ n := by
  rw [block_average_real 4 pat hpat]; congr 1; ring

/-- **`β_{II}`** (Prop `pvw3-prop:typeII`, Step 6): for the joint `12`-bit blocks of the two
independent uniform `(u₁, u₂)` (each isolated pattern has probability `2^{-12}`), factor
`x = 1 - ‖α‖²/16` from Lemma `pvw3-lem:carry` with `r = 2`: the average is `(1 - 2^{-16}‖α‖²)^n`. -/
theorem betaII_average (pat : ℕ) (hpat : pat < 2 ^ 12) (g : ℝ) (n : ℕ) :
    (∑ u ∈ range (2 ^ (12 * n)), (1 - g ^ 2 / 16) ^ Kblk 12 pat n u) / 2 ^ (12 * n) =
      (1 - g ^ 2 / 2 ^ 16) ^ n := by
  rw [block_average_real 12 pat hpat]; congr 1; ring

/-- **The Beatty / odd-multiplier permutation** (Prop `pvw3-prop:typeI`: "`r ↦ u_r` permutes
`ℤ/2^{ρ_I}`"): for odd `c`, `Σ_{r < 2^ρ} F(rc mod 2^ρ) = Σ_{u < 2^ρ} F(u)`. -/
theorem odd_mul_perm {M : Type*} [AddCommMonoid M] (F : ℕ → M) (ρ c : ℕ) (hc : c % 2 = 1) :
    ∑ r ∈ range (2 ^ ρ), F (r * c % 2 ^ ρ) = ∑ u ∈ range (2 ^ ρ), F u := by
  have hcop : Nat.Coprime c (2 ^ ρ) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_comm.1 (Nat.coprime_two_left.2 (Nat.odd_iff.2 hc))))
  have hmaps : ∀ r ∈ range (2 ^ ρ), r * c % 2 ^ ρ ∈ range (2 ^ ρ) :=
    fun r _ => Finset.mem_range.2 (Nat.mod_lt _ (by positivity))
  have hinj : Set.InjOn (fun r => r * c % 2 ^ ρ) (range (2 ^ ρ) : Set ℕ) := by
    intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    have h : a * c ≡ b * c [MOD 2 ^ ρ] := hab
    have := Nat.ModEq.cancel_right_of_coprime (by rw [Nat.gcd_comm]; exact hcop) h
    exact Nat.ModEq.eq_of_lt_of_lt this ha hb
  apply Finset.sum_nbij (fun r => r * c % 2 ^ ρ) hmaps hinj
  · intro u hu
    have hsurj := Finset.surj_on_of_inj_on_of_card_le (s := range (2 ^ ρ)) (t := range (2 ^ ρ))
      (fun r _ => r * c % 2 ^ ρ) hmaps (fun a b ha hb h => hinj ha hb h) le_rfl u hu
    obtain ⟨a, ha, h⟩ := hsurj
    exact ⟨a, ha, h.symm⟩
  · intro r _; rfl

/-! ## §4 Parameters of the proof of Theorem `pvw3-thm:W3CNR` -/

/-- **(P2)–(P10) of Proposition `pvw3-prop:typeII`, for all admissible parameters.**
Paper: D10 §2.1, proof of Proposition \ref{pvw3-prop:typeII}, "Parameters" (the paper says these
were "checked with floors by a short computer program"); also the two exponent claims used in
Steps 4 and 6. Hypotheses: `0 < ε < 1/10`, `εL ≥ 1500` (i.e. `L ≥ L₀ = ⌈1500/ε⌉`),
`κ < θ(L+1)` with `θ = 1/10 - ε`, `μ ≥ L/3 - 1` (implied by `⌈L/3⌉ - 1 ≤ μ`), `μ ≤ ν`,
`L ≤ μ + ν`; `ρ = ⌊εL/15⌋`, `ρ' = ⌊ρ/2⌋`. (The upper bound `μ + ν ≤ L + 2` is not needed.)
Notation: `N = 2^{ν-1}`, `M = 2^{μ-1}`, `Q = 2^κ`, `R = 2^ρ`, `μ₁ = μ - κ - 2ρ`,
`μ₂ = μ + κ + 2ρ + 2`, `N₀ = 2^{μ₂}`, `J = Q₀ 2^{2ρ-1} = 2^{2κ+6ρ+1}`, `T_J = 2^{μ₁-ρ}`. -/
theorem typeII_params {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10) {L κ μ ν : ℕ}
    (hL : 1500 ≤ ε * L) (hκ : (κ : ℝ) < (1 / 10 - ε) * (L + 1)) (hμ : (L : ℝ) / 3 - 1 ≤ μ)
    (hμν : μ ≤ ν) (hs : L ≤ μ + ν) :
    let ρ := ⌊ε * L / 15⌋₊
    let ρ' := ρ / 2
    -- (P2) R + 1 ≤ N/Q
    2 ^ ρ + 1 ≤ 2 ^ (ν - 1) / 2 ^ κ ∧
    -- (P3) M ≥ 2Q
    2 * 2 ^ κ ≤ 2 ^ (μ - 1) ∧
    -- (P4)
    2 * κ + 2 * ρ + 4 ≤ ν ∧
    -- ρ ≥ 100 and (P5)
    100 ≤ ρ ∧ ρ' + 1 ≤ ρ ∧
    -- (P6) J < N₀/4
    2 ^ (2 * κ + 6 * ρ + 1) < 2 ^ (μ + κ + 2 * ρ + 2) / 4 ∧
    -- (P7), (P8)
    3 * κ + 8 * ρ + ρ' + 3 ≤ μ ∧ 3 * κ + 5 * ρ + 4 ≤ ν ∧
    -- (P9) (exponent form of `2^{5κ+10ρ+9-ν} ≤ 2^{-4εL}`)
    (5 * κ + 10 * ρ + 9 : ℝ) - ν ≤ -4 * (ε * L) ∧
    -- (P10) T_J ≥ 2
    2 ≤ 2 ^ (μ - κ - 2 * ρ - ρ) ∧
    -- Step 4: for `a ≤ 2κ + 6ρ + 2`, `log₂ D_a = μ₁ - a ≥ ρ' + 1`
    (∀ a, a ≤ 2 * κ + 6 * ρ + 2 → ρ' + 1 ≤ (μ - κ - 2 * ρ) - a) ∧
    -- Step 6: `e₁ < 2^{2κ+2} 2^{μ₁} 2^{ρ'} 2^{ρ} ≤ 2^{w₀}`, `w₀ = μ + κ + 1`
    (2 * κ + 2) + (μ - κ - 2 * ρ) + ρ' + ρ ≤ μ + κ + 1 := by
  intro ρ ρ'
  have hLnn : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hεL : ε * L ≤ L / 10 := by nlinarith
  have hLbig : (15000 : ℝ) ≤ L := by linarith
  have hρ1 : (ρ : ℝ) ≤ ε * L / 15 := Nat.floor_le (by positivity)
  have hρ100 : 100 ≤ ρ := Nat.le_floor (by push_cast; linarith)
  have hρ'2 : 2 * ρ' ≤ ρ := Nat.mul_div_le ρ 2
  have hρ'2r : (2 * ρ' : ℝ) ≤ ρ := by exact_mod_cast hρ'2
  have hκ' : (κ : ℝ) < L / 10 + 1 / 10 - ε * L - ε := by
    have e : (1 / 10 - ε) * ((L : ℝ) + 1) = L / 10 + 1 / 10 - ε * L - ε := by ring
    linarith
  have hν : (L : ℝ) / 2 ≤ ν := by
    have : (L : ℝ) ≤ μ + ν := by exact_mod_cast hs
    have : (μ : ℝ) ≤ ν := by exact_mod_cast hμν
    linarith
  have P4 : 2 * κ + 2 * ρ + 4 ≤ ν := by
    have : (2 * κ + 2 * ρ + 4 : ℝ) ≤ ν := by linarith
    exact_mod_cast this
  have P7 : 3 * κ + 8 * ρ + ρ' + 3 ≤ μ := by
    have : (3 * κ + 8 * ρ + ρ' + 3 : ℝ) ≤ μ := by linarith
    exact_mod_cast this
  have P8 : 3 * κ + 5 * ρ + 4 ≤ ν := by
    have : (3 * κ + 5 * ρ + 4 : ℝ) ≤ ν := by linarith
    exact_mod_cast this
  refine ⟨?_, ?_, P4, hρ100, by omega, ?_, P7, P8, ?_, ?_, ?_, by omega⟩
  · -- (P2)
    have e : 2 ^ (ν - 1) / 2 ^ κ = 2 ^ (ν - 1 - κ) := by
      rw [Nat.pow_div (by omega) (by norm_num)]
    rw [e]
    calc 2 ^ ρ + 1 ≤ 2 ^ ρ + 2 ^ ρ := by have := Nat.one_le_two_pow (n := ρ); omega
      _ = 2 ^ (ρ + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ (ν - 1 - κ) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · -- (P3)
    calc 2 * 2 ^ κ = 2 ^ (κ + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ (μ - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · -- (P6)
    have e : 2 ^ (μ + κ + 2 * ρ + 2) / 4 = 2 ^ (μ + κ + 2 * ρ) := by
      rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num, Nat.mul_div_cancel _ (by norm_num)]
    rw [e]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  · -- (P9)
    linarith
  · -- (P10)
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (μ - κ - 2 * ρ - ρ) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · intro a ha; omega

/-- **The exponent conditions of Proposition `pvw3-prop:typeI`.**
Paper: D10 §2.1, proof of Proposition \ref{pvw3-prop:typeI}. With `ρ_I = ⌊0.05 L⌋ = ⌊L/20⌋`,
`κ < (L+1)/10` (as `θ < 1/10`), and `2^{μ-1} < X^{1/3}`, `X < 2^{L+1}` (so `μ - 1 < (L+1)/3`):
(a) `2κ + 2μ + 2ρ_I + 2 + 0.02L ≤ 0.99L`; (b) `κ + μ ≤ 0.99L` (so `QM ≤ X 2^{-0.01L}`);
(c) `ρ_I/2 - 0.01L ≥ 2` (so `3·2^{-ρ_I/2} ≤ 2^{-0.01L}`); (d) `⌊ρ_I/4⌋ ≥ 0.0125L - 1`.
The paper has `L ≥ L₀ > 15000`; only `L ≥ 1500` is used. -/
theorem typeI_params {L κ μ : ℕ} (hL : 1500 ≤ L) (hκ : (κ : ℝ) < (L + 1) / 10)
    (hμ : (μ : ℝ) - 1 < (L + 1) / 3) :
    (2 * κ + 2 * μ + 2 * (L / 20 : ℕ) + 2 : ℝ) + 0.02 * L ≤ 0.99 * L ∧
    (κ + μ : ℝ) ≤ 0.99 * L ∧
    ((L / 20 : ℕ) : ℝ) / 2 - 0.01 * L ≥ 2 ∧
    (((L / 20) / 4 : ℕ) : ℝ) ≥ 0.0125 * L - 1 := by
  have hL' : (1500 : ℝ) ≤ L := by exact_mod_cast hL
  have h20 : ((L / 20 : ℕ) : ℝ) * 20 ≤ L := by exact_mod_cast Nat.div_mul_le_self L 20
  have h20' : (L : ℝ) ≤ 20 * ((L / 20 : ℕ) : ℝ) + 19 := by
    have : L ≤ 20 * (L / 20) + 19 := by omega
    exact_mod_cast this
  have h80 : (L : ℝ) ≤ 80 * (((L / 20) / 4 : ℕ) : ℝ) + 79 := by
    have : L ≤ 80 * (L / 20 / 4) + 79 := by omega
    exact_mod_cast this
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- `(1 - y)^n ≤ e^{-yn}` for `0 ≤ y ≤ 1`. -/
theorem one_sub_pow_le_exp {y : ℝ} (h1 : y ≤ 1) (n : ℕ) :
    (1 - y) ^ n ≤ Real.exp (-(y * n)) := by
  have h := Real.add_one_le_exp (-y)
  calc (1 - y) ^ n ≤ Real.exp (-y) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    _ = Real.exp (-(y * n)) := by rw [← Real.exp_natCast_mul]; ring_nf

/-- `e^x ≤ 1/(1-x)` for `x < 1`. -/
theorem exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have h := Real.add_one_le_exp (-x)
  rw [le_div_iff₀ (by linarith)]
  have e : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos x]

/-- **The final constants of Proposition `pvw3-prop:typeI`**: if `0 ≤ g ≤ 1/2` (`g = ‖α‖`),
`L ≥ 0` and `n ≥ 0.0125L - 1` (`n = ⌊ρ_I/4⌋`), then `β_I = (1 - 2^{-6} g²)^n` satisfies
`β_I ≤ (1.01 e^{-2^{-14} g² L})²`, i.e. `β_I^{1/2} ≤ 1.01 e^{-2^{-14}‖α‖² L}`. -/
theorem betaI_final {g L : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1 / 2) (hL : 0 ≤ L) {n : ℕ}
    (hn : 0.0125 * L - 1 ≤ n) :
    (1 - g ^ 2 / 2 ^ 6) ^ n ≤ (1.01 * Real.exp (-(g ^ 2 * L / 2 ^ 14))) ^ 2 := by
  have hg2 : g ^ 2 ≤ 1 / 4 := by nlinarith
  have hy0 : 0 ≤ g ^ 2 / 2 ^ 6 := by positivity
  refine (one_sub_pow_le_exp (by nlinarith) n).trans ?_
  rw [mul_pow, ← Real.exp_natCast_mul]
  have hexp : Real.exp (g ^ 2 / 64) ≤ 1.01 ^ 2 := by
    refine (exp_le_inv_one_sub (by nlinarith)).trans ?_
    rw [div_le_iff₀ (by nlinarith)]; nlinarith
  calc Real.exp (-(g ^ 2 / 2 ^ 6 * n))
      ≤ Real.exp (g ^ 2 / 64 + ((2 : ℕ) : ℝ) * (-(g ^ 2 * L / 2 ^ 14))) := by
        apply Real.exp_le_exp.2
        have : g ^ 2 * (0.0125 * L - 1) ≤ g ^ 2 * n := mul_le_mul_of_nonneg_left hn (by positivity)
        have : 0 ≤ g ^ 2 * L := by positivity
        push_cast; nlinarith
    _ = Real.exp (g ^ 2 / 64) * Real.exp (((2 : ℕ) : ℝ) * (-(g ^ 2 * L / 2 ^ 14))) := Real.exp_add _ _
    _ ≤ 1.01 ^ 2 * Real.exp (((2 : ℕ) : ℝ) * (-(g ^ 2 * L / 2 ^ 14))) :=
        mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le

/-- **The final constants of Proposition `pvw3-prop:typeII`**: if `0 ≤ g ≤ 1/2`, `0 < ε`,
`L ≥ 0`, and `n ≥ εL/90 - 1` (`n = ⌊ρ/6⌋`), then `β_{II} = (1 - 2^{-16} g²)^n` satisfies
`β_{II} ≤ (1.01 e^{-2^{-26} ε g² L})⁴`, i.e. `β_{II}^{1/4} ≤ 1.01 e^{-2^{-26}ε‖α‖² L}`
(the paper uses `2^{-18}/90 ≥ 2^{-26}`). -/
theorem betaII_final {g L ε : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1 / 2) (hL : 0 ≤ L) (hε : 0 < ε)
    {n : ℕ} (hn : ε * L / 90 - 1 ≤ n) :
    (1 - g ^ 2 / 2 ^ 16) ^ n ≤ (1.01 * Real.exp (-(ε * g ^ 2 * L / 2 ^ 26))) ^ 4 := by
  have hg2 : g ^ 2 ≤ 1 / 4 := by nlinarith
  have hy0 : 0 ≤ g ^ 2 / 2 ^ 16 := by positivity
  refine (one_sub_pow_le_exp (by nlinarith) n).trans ?_
  rw [mul_pow, ← Real.exp_natCast_mul]
  have hexp : Real.exp (g ^ 2 / 2 ^ 16) ≤ 1.01 ^ 4 := by
    refine (exp_le_inv_one_sub (by nlinarith)).trans ?_
    rw [div_le_iff₀ (by nlinarith)]; nlinarith
  calc Real.exp (-(g ^ 2 / 2 ^ 16 * n))
      ≤ Real.exp (g ^ 2 / 2 ^ 16 + ((4 : ℕ) : ℝ) * (-(ε * g ^ 2 * L / 2 ^ 26))) := by
        apply Real.exp_le_exp.2
        have : g ^ 2 * (ε * L / 90 - 1) ≤ g ^ 2 * n :=
          mul_le_mul_of_nonneg_left hn (by positivity)
        have : 0 ≤ g ^ 2 * (ε * L) := by positivity
        push_cast; nlinarith
    _ = Real.exp (g ^ 2 / 2 ^ 16) * Real.exp (((4 : ℕ) : ℝ) * (-(ε * g ^ 2 * L / 2 ^ 26))) :=
        Real.exp_add _ _
    _ ≤ 1.01 ^ 4 * Real.exp (((4 : ℕ) : ℝ) * (-(ε * g ^ 2 * L / 2 ^ 26))) :=
        mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le

/-- The floor facts used in the conclusion of Proposition `pvw3-prop:typeII`: with
`ρ = ⌊εL/15⌋`: `⌊ρ/6⌋ ≥ εL/90 - 1` and `ρ/8 ≥ 2^{-7} εL - 1/8` (so
`2^{-ρ/8} ≤ 2^{1/8} 2^{-2^{-7}εL}`). -/
theorem typeII_floor_facts (ε L : ℝ) :
    ε * L / 90 - 1 ≤ ((⌊ε * L / 15⌋₊ / 6 : ℕ) : ℝ) ∧
    ε * L / 2 ^ 7 - 1 / 8 ≤ (⌊ε * L / 15⌋₊ : ℝ) / 8 := by
  set ρ := ⌊ε * L / 15⌋₊
  have h1 : ε * L / 15 - 1 < ρ := Nat.sub_one_lt_floor _
  have h6 : (ρ : ℝ) ≤ 6 * ((ρ / 6 : ℕ) : ℝ) + 5 := by
    have : ρ ≤ 6 * (ρ / 6) + 5 := by omega
    exact_mod_cast this
  constructor <;> linarith

/-- **Deduction of Theorem `pvw3-thm:W3CNR`(ii) from (i): the parameter checks.**
Paper: D10 §2.1, "Proof of Theorem \ref{pvw3-thm:W3CNR}(ii)". With `εL ≥ 3100`,
`j < j₁ = ⌈εL/8⌉`, and `L_j ≥ L - j` (`L_j = ⌊log₂ X_j⌋`, `X_j = X 2^{-j}`):
`L_j ≥ (79/80)L - 1`, `L_j ≥ L/2`, `(ε/2) L_j ≥ 1500` (so (i) applies at level
`θ' = θ + ε/2`, size `X_j`), the two exponent comparisons, and the level condition
`θ ℓ ≤ θ'(ℓ - j)` for every `ℓ ≥ L` (`ℓ = log₂ X`). -/
theorem ii_from_i_params {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10) {L j Lj : ℕ}
    (hL : 3100 ≤ ε * L) (hj : j < ⌈ε * L / 8⌉₊) (hLj : L - j ≤ Lj) :
    (79 / 80 : ℝ) * L - 1 ≤ Lj ∧ (L : ℝ) / 2 ≤ Lj ∧ 1500 ≤ ε / 2 * Lj ∧
    ε * L / 2 ^ 28 ≤ ε / 2 * Lj / 2 ^ 26 ∧ ε * L / 2 ^ 9 ≤ ε / 2 * Lj / 2 ^ 7 ∧
    ∀ ℓ : ℝ, (L : ℝ) ≤ ℓ → (1 / 10 - ε) * ℓ ≤ (1 / 10 - ε / 2) * (ℓ - j) := by
  have hLnn : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hεL : ε * L ≤ L / 10 := by nlinarith
  have hj' : (j : ℝ) < ε * L / 8 := Nat.lt_ceil.1 hj
  have hjL : j ≤ L := by
    have : (j : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have hLj' : (L : ℝ) - j ≤ Lj := by
    have : ((L - j : ℕ) : ℝ) ≤ Lj := by exact_mod_cast hLj
    rwa [Nat.cast_sub hjL] at this
  have h79 : (79 / 80 : ℝ) * L ≤ Lj := by linarith
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · have : ε * L ≤ ε * (2 * Lj) := by nlinarith
    linarith
  · have : ε * L ≤ ε * (2 * Lj) := by nlinarith
    linarith
  · intro ℓ hℓ
    have : ε * L ≤ ε * ℓ := by nlinarith
    nlinarith

/-! ## §5 Remark `pvwb-rem:wbvk-relative`(a): an empty reduced class -/

theorem s_two_pow_sub_one' : ∀ m : ℕ, s (2 ^ m - 1) = m
  | 0 => by simp
  | m + 1 => by
    have e : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by
      have := Nat.one_le_two_pow (n := m); rw [pow_succ]; omega
    rw [e, DigitSums.s_two_mul_add_one, s_two_pow_sub_one' m]

/-- **Folding `m`-bit blocks** (`2^m ≡ 1` modulo `2^m - 1`): every `n` has a representative
`r < 2^m` of its class modulo `2^m - 1` with `s(r) ≤ s(n)`. -/
theorem fold_rep (m : ℕ) (hm : 1 ≤ m) : ∀ n, ∃ r, r < 2 ^ m ∧ r % (2 ^ m - 1) = n % (2 ^ m - 1) ∧
    s r ≤ s n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 2 ^ m
    · exact ⟨n, hn, rfl, le_rfl⟩
    · have h2 : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      set a := n % 2 ^ m
      set b := n / 2 ^ m
      have hn' : n = a + 2 ^ m * b := (Nat.mod_add_div n (2 ^ m)).symm
      have hb : 1 ≤ b := Nat.div_pos (by omega) (by omega)
      have ha : a < 2 ^ m := Nat.mod_lt _ (by omega)
      have hlt : a + b < n := by
        rw [hn']; nlinarith
      obtain ⟨r, hr, hrm, hrs⟩ := ih (a + b) hlt
      refine ⟨r, hr, ?_, ?_⟩
      · rw [hrm]
        -- a + 2^m b = (a + b) + (2^m - 1) b
        have e : n = (a + b) + (2 ^ m - 1) * b := by
          rw [hn']; have := Nat.one_le_two_pow (n := m)
          rw [Nat.sub_mul, one_mul]; omega
        rw [e, Nat.add_mul_mod_self_left]
      · calc s r ≤ s (a + b) := hrs
          _ ≤ s a + s b := DigitSums.s_add_le a b
          _ = s n := by rw [hn', s_split ha]

/-- **Remark `pvwb-rem:wbvk-relative`(a).**
Paper: D10 §2.2 (WBVK), Remark \ref{pvwb-rem:wbvk-relative}(a).
For every `k`, the class of `2^{k+1} - 1` modulo `q = 2^{k+2} - 1` is reduced, and contains no
`n` with `s(n) ≤ k` (in particular none with `s(n) = k`). -/
theorem empty_reduced_class (k : ℕ) :
    Nat.Coprime (2 ^ (k + 1) - 1) (2 ^ (k + 2) - 1) ∧ 2 ^ (k + 1) - 1 < 2 ^ (k + 2) - 1 ∧
    ∀ n, s n ≤ k → n % (2 ^ (k + 2) - 1) ≠ 2 ^ (k + 1) - 1 := by
  have e2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ]; ring
  have h1 := Nat.one_le_two_pow (n := k + 1)
  have hq : 2 ^ (k + 2) - 1 = 2 * (2 ^ (k + 1) - 1) + 1 := by omega
  refine ⟨?_, by omega, ?_⟩
  · rw [hq, Nat.coprime_iff_gcd_eq_one]
    -- gcd(a, 2a+1) = 1
    set a := 2 ^ (k + 1) - 1
    have hd : Nat.gcd a (2 * a + 1) ∣ 1 :=
      (Nat.dvd_add_right (Dvd.dvd.mul_left (Nat.gcd_dvd_left a (2 * a + 1)) 2)).1
        (Nat.gcd_dvd_right a (2 * a + 1))
    exact Nat.dvd_one.1 hd
  · intro n hn hcl
    obtain ⟨r, hr, hrm, hrs⟩ := fold_rep (k + 2) (by omega) n
    rw [hcl] at hrm
    have hT : 2 ^ (k + 1) - 1 < 2 ^ (k + 2) - 1 := by omega
    by_cases hrq : r = 2 ^ (k + 2) - 1
    · rw [hrq, Nat.mod_self] at hrm
      have : 1 ≤ 2 ^ (k + 1) - 1 := by
        have : 2 ≤ 2 ^ (k + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      omega
    · have hr' : r < 2 ^ (k + 2) - 1 := by omega
      rw [Nat.mod_eq_of_lt hr'] at hrm
      rw [hrm, s_two_pow_sub_one'] at hrs
      omega

/-- The modulus of Remark `pvwb-rem:wbvk-relative`(a) is admissible: if `k + 2 ≤ θL` then
`q = 2^{k+2} - 1 < 2^{θL}`. -/
theorem empty_class_modulus_le {k T : ℕ} (h : k + 2 ≤ T) : 2 ^ (k + 2) - 1 < 2 ^ T := by
  have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) h
  have := Nat.one_le_two_pow (n := k + 2)
  omega

/-! ## §7 Lemma `pvwb-lem:wbvk-E` (major arcs) -/

/-- `𝔐₁(R)` for `X`: `ϑ` within `R/(rX)` of some `b/r + m`, `1 ≤ r ≤ R`, `(b,r) = 1`. -/
def M1 (R X ϑ : ℝ) : Prop :=
  ∃ r : ℕ, ∃ b m : ℤ, 1 ≤ r ∧ (r : ℝ) ≤ R ∧ Int.gcd b r = 1 ∧ |ϑ - b / r - m| ≤ R / (r * X)

/-- **Lemma `pvwb-lem:wbvk-E`, first claim.**
Paper: D10 §2.2, Lemma \ref{pvwb-lem:wbvk-E}. `ϑ ∈ 𝔐₁(R)` iff `min_{1 ≤ r ≤ R} ‖rϑ‖ ≤ R/X`
(written: some `1 ≤ r ≤ R` and integer `c` with `|rϑ - c| ≤ R/X`). -/
theorem M1_iff {R X ϑ : ℝ} (hX : 0 < X) :
    M1 R X ϑ ↔ ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ R ∧ ∃ c : ℤ, |r * ϑ - c| ≤ R / X := by
  constructor
  · rintro ⟨r, b, m, hr1, hrR, -, h⟩
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
    refine ⟨r, hr1, hrR, b + r * m, ?_⟩
    have e : (r : ℝ) * ϑ - ((b + r * m : ℤ) : ℝ) = r * (ϑ - b / r - m) := by
      push_cast; field_simp; ring
    rw [e, abs_mul, abs_of_pos hr0]
    calc (r : ℝ) * |ϑ - b / r - m| ≤ r * (R / (r * X)) := by gcongr
      _ = R / X := by field_simp
  · rintro ⟨r, hr1, hrR, c, h⟩
    set g := Int.gcd c r with hg
    have hr0 : (r : ℤ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    have hg0 : 0 < g := Int.gcd_pos_of_ne_zero_right _ hr0
    obtain ⟨c', hc'⟩ : (g : ℤ) ∣ c := Int.gcd_dvd_left c r
    obtain ⟨r', hr'⟩ : (g : ℤ) ∣ (r : ℤ) := Int.gcd_dvd_right c r
    -- r' is a positive natural number
    have hr'pos : 0 < r' := by
      have : (0 : ℤ) < r := by exact_mod_cast (show 0 < r by omega)
      rw [hr'] at this
      exact pos_of_mul_pos_right this (by exact_mod_cast hg0.le)
    obtain ⟨r'', rfl⟩ : ∃ r'' : ℕ, r' = r'' := ⟨r'.toNat, (Int.toNat_of_nonneg hr'pos.le).symm⟩
    have hgr : (r : ℝ) = g * r'' := by exact_mod_cast hr'
    have hgc : (c : ℝ) = g * c' := by exact_mod_cast hc'
    have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg0
    have hr''1 : 1 ≤ r'' := by exact_mod_cast hr'pos
    have hr''0 : (0 : ℝ) < r'' := by exact_mod_cast hr''1
    refine ⟨r'', c', 0, hr''1, ?_, ?_, ?_⟩
    · calc (r'' : ℝ) ≤ g * r'' := le_mul_of_one_le_left hr''0.le hgR
        _ = r := hgr.symm
        _ ≤ R := hrR
    · -- gcd(c/g, r/g) = 1
      have hcop := Int.gcd_div_gcd_div_gcd (i := c) (j := (r : ℤ)) hg0
      have e1 : c / (g : ℤ) = c' := by
        rw [hc']; exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hg0.ne')
      have e2 : (r : ℤ) / (g : ℤ) = r'' := by
        rw [hr']; exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hg0.ne')
      rw [← hg, e1, e2] at hcop
      exact hcop
    · -- |ϑ - c'/r''| ≤ R/(r'' X)
      have e : (r : ℝ) * ϑ - c = g * r'' * (ϑ - c' / r'' - ((0 : ℤ) : ℝ)) := by
        rw [hgr, hgc]; push_cast; field_simp; ring
      rw [e, abs_mul, abs_of_pos (by positivity)] at h
      rw [le_div_iff₀ (by positivity)]
      have hRX : (R / X) * X = R := by field_simp
      calc |ϑ - c' / r'' - ((0 : ℤ) : ℝ)| * (r'' * X)
          = (r'' * |ϑ - c' / r'' - ((0 : ℤ) : ℝ)|) * X := by ring
        _ ≤ (g * r'' * |ϑ - c' / r'' - ((0 : ℤ) : ℝ)|) * X := by
            gcongr; exact le_mul_of_one_le_left hr''0.le hgR
        _ ≤ R / X * X := by gcongr
        _ = R := hRX

/-- **Lemma `pvwb-lem:wbvk-E`, second claim.** If `ϑ + c/m ∈ 𝔐₁(R')` (integers `c`, `m ≥ 1`)
then `ϑ ∈ 𝔐₁(m R')`. -/
theorem M1_shift {R' X ϑ : ℝ} (hX : 0 < X) (c : ℤ) {m : ℕ} (hm : 1 ≤ m)
    (h : M1 R' X (ϑ + c / m)) : M1 (m * R') X ϑ := by
  rw [M1_iff hX] at h ⊢
  obtain ⟨r, hr1, hrR, d, hd⟩ := h
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨m * r, Nat.one_le_iff_ne_zero.2 (by positivity), ?_, m * d - r * c, ?_⟩
  · push_cast; exact mul_le_mul_of_nonneg_left hrR hm0.le
  · have e : ((m * r : ℕ) : ℝ) * ϑ - ((m * d - r * c : ℤ) : ℝ) = m * (r * (ϑ + c / m) - d) := by
      push_cast; field_simp; ring
    rw [e, abs_mul, abs_of_pos hm0, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hd hm0.le

/-! ## §6 Corollary `pvw3-cor:W3CNR-edge` and Remark (b) after Theorem `pvw3-thm:W3CNR` -/

/-- **Corollary `pvw3-cor:W3CNR-edge`, the key inequality.**
Paper: D10 §2.1, proof of Corollary \ref{pvw3-cor:W3CNR-edge}.
If `L ≥ 2`, `B, ε > 0` and `‖α‖ ≥ (2^{28}B/ε)^{1/2} (ln L/L)^{1/2}` then
`e^{-2^{-28} ε ‖α‖² L} ≤ L^{-B}`. (The other half, `2^{-2^{-9}εL} ≪_{θ,B} L^{-B}`, is the
standard exponential-beats-polynomial bound and is not formalized.) -/
theorem cor_edge {a B ε L : ℝ} (hε : 0 < ε) (hB : 0 < B) (hL : 2 ≤ L)
    (h : Real.sqrt (2 ^ 28 * B / ε) * Real.sqrt (Real.log L / L) ≤ a) :
    Real.exp (-(2⁻¹ ^ 28 * ε * a ^ 2 * L)) ≤ L ^ (-B) := by
  have hL0 : 0 < L := by linarith
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hsq : 2 ^ 28 * B / ε * (Real.log L / L) ≤ a ^ 2 := by
    have h0 : 0 ≤ Real.sqrt (2 ^ 28 * B / ε) * Real.sqrt (Real.log L / L) := by positivity
    have := pow_le_pow_left₀ h0 h 2
    rwa [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at this
  rw [Real.rpow_def_of_pos hL0]
  apply Real.exp_le_exp.2
  have key : B * Real.log L ≤ 2⁻¹ ^ 28 * ε * a ^ 2 * L := by
    have e : 2 ^ 28 * B / ε * (Real.log L / L) * (2⁻¹ ^ 28 * ε * L) = B * Real.log L := by
      field_simp
    rw [← e]
    have hpos : 0 ≤ 2⁻¹ ^ 28 * ε * L := by positivity
    calc 2 ^ 28 * B / ε * (Real.log L / L) * (2⁻¹ ^ 28 * ε * L)
        ≤ a ^ 2 * (2⁻¹ ^ 28 * ε * L) := mul_le_mul_of_nonneg_right hsq hpos
      _ = 2⁻¹ ^ 28 * ε * a ^ 2 * L := by ring
  linarith

/-- **Remark (b) after Theorem `pvw3-thm:W3CNR`**: if `εL < 1500` then `2^{-2^{-7}εL} ≥ 2^{-12}`,
and if `εL < 3100` then `2^{-2^{-9}εL} ≥ 2^{-12}` (exponent form). -/
theorem remark_b_thresholds {ε L : ℝ} :
    (ε * L < 1500 → -12 ≤ -(ε * L / 2 ^ 7)) ∧ (ε * L < 3100 → -12 ≤ -(ε * L / 2 ^ 9)) := by
  constructor <;> intro h <;> linarith

/-- The merging step at the end of the proof of (i): for `0 < ε < 1/10`,
`2^{-14} ≥ 2^{-26} ε` and `0.01 ≥ 2^{-7} ε`; and the constants `2^{-7}·0.0125 ≥ 2^{-14}`,
`2^{-18}/90 ≥ 2^{-26}` used in Propositions `pvw3-prop:typeI`, `pvw3-prop:typeII`. -/
theorem merge_constants {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10) :
    ε / 2 ^ 26 ≤ 1 / 2 ^ 14 ∧ ε / 2 ^ 7 ≤ 0.01 ∧ (1 : ℝ) / 2 ^ 14 ≤ 0.0125 / 2 ^ 7 ∧
    (1 : ℝ) / 2 ^ 26 ≤ 1 / (2 ^ 18 * 90) := by
  refine ⟨by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith, by linarith,
    by norm_num, by norm_num⟩

#print axioms wbvkC_block
#print axioms block_prefix
#print axioms divisor_reduction_s
#print axioms divisor_reduction_dvd
#print axioms carry_into_block
#print axioms carry_step3_lt
#print axioms carry_step3_eq
#print axioms isolated_block_swap
#print axioms alt_binom_lt
#print axioms carry_jump
#print axioms carry_factor
#print axioms cos_pi_le
#print axioms abs_cos_pi_le
#print axioms carry_factor_gamma
#print axioms block_average
#print axioms block_average_ext
#print axioms block_average_real
#print axioms betaI_average
#print axioms betaII_average
#print axioms odd_mul_perm
#print axioms typeII_params
#print axioms typeI_params
#print axioms betaI_final
#print axioms betaII_final
#print axioms typeII_floor_facts
#print axioms ii_from_i_params
#print axioms fold_rep
#print axioms empty_reduced_class
#print axioms empty_class_modulus_le
#print axioms M1_iff
#print axioms M1_shift
#print axioms cor_edge
#print axioms remark_b_thresholds
#print axioms merge_constants

end D10Core
end DigitSums
