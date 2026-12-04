import DigitSums.D9Finish5
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# D9: Elementary, Algebraic, and Combinatorial Lemmas of Section 4

Paper: `papers/D9-carries/carries_every_base.tex` (Section 4).

This module formalizes the remaining elementary, algebraic, and combinatorial lemmas in §4:
1. `bgr_chain_spec` (`lem:bgr-chain`): base-`g` borrow/carry chain identity, `0 ≤ v_j < g`,
   `u + ∑ v_j g^j = n + c_L g^L`, `u ≤ n ↔ c_L = 0`, and `s_g(u) - s_g(n - u) = ∑ (u_j - v_j)`.
2. `bgr_trunc_smooth_density`, `bgr_trunc_smooth_density_pow`, `bgr_trunc_gcd_sum`
   (`lem:bgr-trunc`(b),(c)): `g`-smooth-part density bound and `∑_{H ≤ 2J} gcd(H, g^{μ₁})` bound.
3. `borrow_pairing_odd_jump` and `sign_block_contraction` (`lem:bgr-borrow-pairing`):
   pure carry-parity odd-jump pairing for non-flat 5-digit blocks (all 4 cases, `k ∈ {1, 2}`)
   and the `1 - 2 g⁻⁵` contraction.
4. `two_window_selection` (`lem:bgr-S2`): full combinatorial proof of the base-`g` two-window
   selection lemma (`K_split = 300 b_g`, `J_sep = 114 b_g`).
5. `unlocked_run_moment_le_two` (`lem:bgr-free`): the geometric-series bound
   `1 + (1/2) ∑_{f=0}^∞ (3 / (2g))^f = 1 + 1 / (2 - 3/g) ≤ 2` for `g ≥ 3`.
6. `postnikov_cut_Q_lower` (`lem:bgr-postnikov-cut`): the prime-power lower bound
   `Q_j ≥ max(q / g^j, 2^{(log_g q) / (2 ω(g)) - 2})`.
-/

namespace DigitSums
namespace D9Combinatorics

open DigitSums.D9Finish5 Finset Real

/-! ## 1. Lemma `lem:bgr-chain` (base-`g` borrow/carry chain) -/

/-- Base-`g` digit of `x` at position `j`. -/
def dig (g x j : ℕ) : ℕ := x / g ^ j % g

/-- Base-`g` digit sum over positions `0, …, L - 1`. -/
def digSum (g L x : ℕ) : ℕ := ∑ j ∈ range L, dig g x j

/-- Borrow chain `c_j` of `n - u` in base `g`: `c_0 = 0`, `c_{j+1} = 1[u_j + c_j > n_j]`. -/
def borrowChain (g n u : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if dig g n j < dig g u j + borrowChain g n u j then 1 else 0

/-- Output digit `v_j = n_j + g c_{j+1} - u_j - c_j` of the borrow chain. -/
def borrowDigit (g n u j : ℕ) : ℕ :=
  dig g n j + g * borrowChain g n u (j + 1) - dig g u j - borrowChain g n u j

theorem borrowChain_le_one (g n u j : ℕ) : borrowChain g n u j ≤ 1 := by
  cases j with
  | zero => simp [borrowChain]
  | succ k => unfold borrowChain; split_ifs <;> omega

theorem borrowDigit_lt {g : ℕ} (hg : 2 ≤ g) (n u j : ℕ) :
    borrowDigit g n u j < g := by
  have hdj : dig g n j < g := Nat.mod_lt _ (by omega)
  have huj : dig g u j < g := Nat.mod_lt _ (by omega)
  have hcj : borrowChain g n u j ≤ 1 := borrowChain_le_one g n u j
  simp only [borrowDigit, borrowChain]
  split_ifs <;> simp <;> omega

theorem borrowDigit_step {g : ℕ} (hg : 2 ≤ g) (n u j : ℕ) :
    dig g u j + borrowDigit g n u j + borrowChain g n u j =
      dig g n j + g * borrowChain g n u (j + 1) := by
  have hdj : dig g n j < g := Nat.mod_lt _ (by omega)
  have huj : dig g u j < g := Nat.mod_lt _ (by omega)
  have hcj : borrowChain g n u j ≤ 1 := borrowChain_le_one g n u j
  simp only [borrowDigit, borrowChain]
  split_ifs <;> simp <;> omega

theorem sum_dig_mul_pow {g : ℕ} (hg : 2 ≤ g) (x L : ℕ) :
    ∑ j ∈ range L, dig g x j * g ^ j = x % g ^ L := by
  induction L with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [sum_range_succ, ih]
    unfold dig
    have h1 : x % g ^ (k + 1) = x % g ^ k + g ^ k * (x / g ^ k % g) := by
      have hdiv := Nat.mod_add_div (x / g ^ k) g
      have hmod := Nat.mod_add_div x (g ^ k)
      have hpow : g ^ (k + 1) = g ^ k * g := by ring
      rw [hpow]
      have h2 : x = x % g ^ k + g ^ k * (x / g ^ k % g) + g ^ k * g * (x / g ^ k / g) := by
        have h3 : g ^ k * (x / g ^ k) = g ^ k * (x / g ^ k % g) + g ^ k * g * (x / g ^ k / g) := by
          calc g ^ k * (x / g ^ k) = g ^ k * (x / g ^ k % g + g * (x / g ^ k / g)) := by rw [hdiv]
            _ = g ^ k * (x / g ^ k % g) + g ^ k * g * (x / g ^ k / g) := by ring
        linarith
      have hlt : x % g ^ k + g ^ k * (x / g ^ k % g) < g ^ k * g := by
        have ha : x % g ^ k < g ^ k := Nat.mod_lt _ (by positivity)
        have hb : x / g ^ k % g + 1 ≤ g := Nat.mod_lt _ (by omega)
        calc x % g ^ k + g ^ k * (x / g ^ k % g)
            < g ^ k + g ^ k * (x / g ^ k % g) := by omega
          _ = g ^ k * (x / g ^ k % g + 1) := by ring
          _ ≤ g ^ k * g := Nat.mul_le_mul_left _ hb
      conv_lhs => rw [h2]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    linarith

theorem dig_of_sum_digits {g : ℕ} (hg : 2 ≤ g) (v : ℕ → ℕ) (hv : ∀ j, v j < g)
    (L : ℕ) {j : ℕ} (hj : j < L) :
    dig g (∑ i ∈ range L, v i * g ^ i) j = v j := by
  induction L generalizing v j with
  | zero => omega
  | succ k ih =>
    have hsplit : ∑ i ∈ range (k + 1), v i * g ^ i =
        v 0 + g * ∑ i ∈ range k, v (i + 1) * g ^ i := by
      rw [sum_range_succ', mul_sum]
      simp only [pow_zero, mul_one, pow_succ']
      rw [add_comm]
      congr 1
      refine sum_congr rfl fun i _ => by ring
    rw [hsplit]
    cases j with
    | zero =>
      unfold dig
      simp only [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hv 0)]
    | succ m =>
      unfold dig
      rw [pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by omega : 0 < g), Nat.div_eq_of_lt (hv 0), zero_add]
      exact ih (fun i => v (i + 1)) (fun i => hv (i + 1)) (by omega)

/-- **Lemma `lem:bgr-chain` (Borrows and carries in base `g`).**
Paper: D9 §4.1, Lemma \ref{lem:bgr-chain}: for `g ≥ 2`, `0 ≤ u, n < g^L`:
1. `0 ≤ v_j < g` for all `j`,
2. `u + ∑_{j<L} v_j g^j = n + c_L g^L`,
3. `u ≤ n ↔ c_L = 0`,
4. when `u ≤ n`, `v_j` are the base-`g` digits of `n - u` and
   `s_g(u) - s_g(n - u) = ∑_{j<L} (u_j - v_j)`.  100% unconditional. -/
theorem bgr_chain_spec {g L n u : ℕ} (hg : 2 ≤ g) (hn : n < g ^ L) (hu : u < g ^ L) :
    (∀ j, borrowDigit g n u j < g) ∧
    (u + ∑ j ∈ range L, borrowDigit g n u j * g ^ j = n + borrowChain g n u L * g ^ L) ∧
    (u ≤ n ↔ borrowChain g n u L = 0) ∧
    (u ≤ n → (∀ j < L, dig g (n - u) j = borrowDigit g n u j) ∧
      (digSum g L u : ℤ) - (digSum g L (n - u) : ℤ) =
        ∑ j ∈ range L, ((dig g u j : ℤ) - (borrowDigit g n u j : ℤ))) := by
  have hsum_id : ∀ K : ℕ,
      (∑ j ∈ range K, dig g u j * g ^ j) + (∑ j ∈ range K, borrowDigit g n u j * g ^ j) =
      (∑ j ∈ range K, dig g n j * g ^ j) + borrowChain g n u K * g ^ K := by
    intro K
    induction K with
    | zero => simp [borrowChain]
    | succ k ih =>
      rw [sum_range_succ, sum_range_succ, sum_range_succ]
      have hstep := borrowDigit_step hg n u k
      have hmul : (dig g u k + borrowDigit g n u k + borrowChain g n u k) * g ^ k =
          (dig g n k + g * borrowChain g n u (k + 1)) * g ^ k := by rw [hstep]
      have hpow : g * borrowChain g n u (k + 1) * g ^ k = borrowChain g n u (k + 1) * g ^ (k + 1) := by
        ring
      linarith
  have hmain : u + ∑ j ∈ range L, borrowDigit g n u j * g ^ j =
      n + borrowChain g n u L * g ^ L := by
    have h := hsum_id L
    rw [sum_dig_mul_pow hg u L, sum_dig_mul_pow hg n L,
      Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hn] at h
    exact h
  have hv_lt : ∀ j, borrowDigit g n u j < g := fun j => borrowDigit_lt hg n u j
  have hv_sum_lt : ∑ j ∈ range L, borrowDigit g n u j * g ^ j < g ^ L := by
    clear hmain hsum_id hn hu
    induction L with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      have hk : borrowDigit g n u k + 1 ≤ g := hv_lt k
      calc (∑ j ∈ range k, borrowDigit g n u j * g ^ j) + borrowDigit g n u k * g ^ k
          < g ^ k + borrowDigit g n u k * g ^ k := Nat.add_lt_add_right ih _
        _ = (borrowDigit g n u k + 1) * g ^ k := by ring
        _ ≤ g * g ^ k := Nat.mul_le_mul_right _ hk
        _ = g ^ (k + 1) := by ring
  have hiff : u ≤ n ↔ borrowChain g n u L = 0 := by
    have hc1 := borrowChain_le_one g n u L
    constructor
    · intro hle
      by_contra hne
      have hc : borrowChain g n u L = 1 := by omega
      rw [hc, one_mul] at hmain
      omega
    · intro hc0
      rw [hc0, zero_mul, add_zero] at hmain
      omega
  refine ⟨hv_lt, hmain, hiff, ?_⟩
  intro hle
  have hc0 : borrowChain g n u L = 0 := hiff.mp hle
  have hsub : n - u = ∑ j ∈ range L, borrowDigit g n u j * g ^ j := by
    rw [hc0, zero_mul, add_zero] at hmain; omega
  have hdigs : ∀ j < L, dig g (n - u) j = borrowDigit g n u j := by
    intro j hj
    rw [hsub]
    exact dig_of_sum_digits hg (borrowDigit g n u) hv_lt L hj
  refine ⟨hdigs, ?_⟩
  unfold digSum
  rw [Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [hdigs j (mem_range.mp hj)]

/-! ## 2. Lemma `lem:bgr-trunc`(b),(c) (smooth-part density and gcd sum) -/

/-- Base-`g` smooth-part valuation `v_g(m) = max_{p | g} ⌈v_p(m) / e_p⌉`. -/
def vg (g m : ℕ) : ℕ :=
  g.primeFactors.sup (fun p => (m.factorization p + g.factorization p - 1) / g.factorization p)

/-- Maximum prime-power exponent `E_g = max_{p | g} e_p`. -/
def Eg (g : ℕ) : ℕ := g.primeFactors.sup (fun p => g.factorization p)

/-- Every prime factor `p ∈ g.primeFactors` has `g.factorization p ≥ 1`. -/
theorem one_le_factorization_primeFactor {g p : ℕ} (hp : p ∈ g.primeFactors) :
    1 ≤ g.factorization p := by
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization g ▸ hp))

theorem card_multiples_Icc {M d : ℕ} (hd : 1 ≤ d) :
    ((Icc 1 M).filter (fun m => d ∣ m)).card = M / d := by
  calc ((Icc 1 M).filter (fun m => d ∣ m)).card
      = (Icc 1 (M / d)).card := by
        refine Finset.card_bij (fun m _ => m / d) ?_ ?_ ?_
        · intro m hm
          simp only [mem_filter, mem_Icc] at hm
          rw [mem_Icc]
          have hpos : 1 ≤ m / d := by
            rcases hm.2 with ⟨k, rfl⟩
            have hk : 1 ≤ k := by
              by_contra h0; push Not at h0; interval_cases k; simp at hm
            rwa [Nat.mul_div_cancel_left _ (by omega : 0 < d)]
          exact ⟨hpos, Nat.div_le_div_right hm.1.2⟩
        · intro m1 hm1 m2 hm2 heq
          simp only [mem_filter] at hm1 hm2
          calc m1 = d * (m1 / d) := (Nat.mul_div_cancel' hm1.2).symm
            _ = d * (m2 / d) := by rw [heq]
            _ = m2 := Nat.mul_div_cancel' hm2.2
        · intro k hk
          rw [mem_Icc] at hk
          refine ⟨d * k, ?_, Nat.mul_div_cancel_left k (by omega : 0 < d)⟩
          simp only [mem_filter, mem_Icc]
          refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right d k⟩
          calc d * k ≤ d * (M / d) := Nat.mul_le_mul_left d hk.2
            _ ≤ M := Nat.mul_div_le M d
    _ = M / d := by simp

/-- **Lemma `lem:bgr-trunc`(b) (Smooth-part density bound).**
Paper: D9 §4.8, Lemma \ref{lem:bgr-trunc}(b): for `g ≥ 2`, `M ≥ 1`, `σ₀ ≥ 0`,
`#{1 ≤ m ≤ M : v_g(m) > σ₀} ≤ ω(g) M · 2^{-(σ₀ + 1)}`, and if `σ₀ = ρ · ⌈log₂ g⌉`,
then `≤ ω(g) M g^{-ρ}`.  100% unconditional. -/
theorem bgr_trunc_smooth_density {g M : ℕ} (hg : 2 ≤ g) (σ0 : ℕ) :
    (((Icc 1 M).filter (fun m => σ0 < vg g m)).card : ℝ) ≤
      (g.primeFactors.card : ℝ) * (M : ℝ) / (2 : ℝ) ^ (σ0 + 1) := by
  have hsub : (Icc 1 M).filter (fun m => σ0 < vg g m) ⊆
      g.primeFactors.biUnion (fun p =>
        (Icc 1 M).filter (fun m => p ^ (g.factorization p * σ0 + 1) ∣ m)) := by
    intro m hm
    simp only [mem_filter, mem_Icc, mem_biUnion] at hm ⊢
    have hvg := hm.2
    unfold vg at hvg
    obtain ⟨p, hp, hlt⟩ : ∃ p ∈ g.primeFactors,
        σ0 < (m.factorization p + g.factorization p - 1) / g.factorization p := by
      by_contra hall
      push Not at hall
      have hle : g.primeFactors.sup
          (fun p => (m.factorization p + g.factorization p - 1) / g.factorization p) ≤ σ0 :=
        Finset.sup_le hall
      omega
    have hep_pos : 1 ≤ g.factorization p := one_le_factorization_primeFactor hp
    have hvm : g.factorization p * σ0 + 1 ≤ m.factorization p := by
      have h1 : (σ0 + 1) * g.factorization p ≤ m.factorization p + g.factorization p - 1 :=
        (Nat.le_div_iff_mul_le (by omega : 0 < g.factorization p)).mp (by omega)
      have h1' : g.factorization p * σ0 + g.factorization p = (σ0 + 1) * g.factorization p := by ring
      omega
    refine ⟨p, hp, hm.1, ?_⟩
    exact (Nat.pow_dvd_pow p hvm).trans (Nat.ordProj_dvd m p)
  have hcard_le : ((Icc 1 M).filter (fun m => σ0 < vg g m)).card ≤
      ∑ p ∈ g.primeFactors,
        ((Icc 1 M).filter (fun m => p ^ (g.factorization p * σ0 + 1) ∣ m)).card :=
    (card_le_card hsub).trans card_biUnion_le
  have hcast : (((Icc 1 M).filter (fun m => σ0 < vg g m)).card : ℝ) ≤
      ∑ p ∈ g.primeFactors,
        (((Icc 1 M).filter (fun m => p ^ (g.factorization p * σ0 + 1) ∣ m)).card : ℝ) := by
    exact_mod_cast hcard_le
  refine hcast.trans ?_
  have hterm : ∀ p ∈ g.primeFactors,
      (((Icc 1 M).filter (fun m => p ^ (g.factorization p * σ0 + 1) ∣ m)).card : ℝ) ≤
      (M : ℝ) / (2 : ℝ) ^ (σ0 + 1) := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hep_pos : 1 ≤ g.factorization p := one_le_factorization_primeFactor hp
    have hd_pos : 1 ≤ p ^ (g.factorization p * σ0 + 1) := Nat.one_le_pow _ _ hp_prime.pos
    rw [card_multiples_Icc hd_pos]
    have hpow_ge : 2 ^ (σ0 + 1) ≤ p ^ (g.factorization p * σ0 + 1) := by
      have h1 : 2 ^ (σ0 + 1) ≤ 2 ^ (g.factorization p * σ0 + 1) :=
        Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      have h2 : 2 ^ (g.factorization p * σ0 + 1) ≤ p ^ (g.factorization p * σ0 + 1) :=
        Nat.pow_le_pow_left hp_prime.two_le _
      exact h1.trans h2
    have hdiv_le : ((M / p ^ (g.factorization p * σ0 + 1) : ℕ) : ℝ) ≤
        (M : ℝ) / ((p ^ (g.factorization p * σ0 + 1) : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast (show 0 < p ^ (g.factorization p * σ0 + 1) by omega))]
      exact_mod_cast Nat.div_mul_le_self M _
    have hmono : (M : ℝ) / ((p ^ (g.factorization p * σ0 + 1) : ℕ) : ℝ) ≤
        (M : ℝ) / (2 : ℝ) ^ (σ0 + 1) := by
      gcongr
      exact_mod_cast hpow_ge
    exact hdiv_le.trans hmono
  calc ∑ p ∈ g.primeFactors,
        (((Icc 1 M).filter (fun m => p ^ (g.factorization p * σ0 + 1) ∣ m)).card : ℝ)
      ≤ ∑ _p ∈ g.primeFactors, ((M : ℝ) / (2 : ℝ) ^ (σ0 + 1)) := sum_le_sum hterm
    _ = (g.primeFactors.card : ℝ) * (M : ℝ) / (2 : ℝ) ^ (σ0 + 1) := by
        simp [mul_div_assoc]

/-- Corollary of `lem:bgr-trunc`(b): at `σ₀ = ρ · ⌈log₂ g⌉`,
`#{1 ≤ m ≤ M : v_g(m) > σ₀} ≤ ω(g) M / g^ρ`. -/
theorem bgr_trunc_smooth_density_pow {g M ρ : ℕ} (hg : 2 ≤ g) :
    (((Icc 1 M).filter (fun m => ρ * Nat.clog 2 g < vg g m)).card : ℝ) ≤
      (g.primeFactors.card : ℝ) * (M : ℝ) / (g : ℝ) ^ ρ := by
  have h1 := bgr_trunc_smooth_density (M := M) hg (ρ * Nat.clog 2 g)
  have hpow : g ^ ρ ≤ 2 ^ (ρ * Nat.clog 2 g + 1) := by
    have hbg : g ≤ 2 ^ Nat.clog 2 g := Nat.le_pow_clog (by norm_num) g
    calc g ^ ρ ≤ (2 ^ Nat.clog 2 g) ^ ρ := Nat.pow_le_pow_left hbg ρ
      _ = 2 ^ (Nat.clog 2 g * ρ) := (pow_mul 2 _ _).symm
      _ = 2 ^ (ρ * Nat.clog 2 g) := by rw [mul_comm]
      _ ≤ 2 ^ (ρ * Nat.clog 2 g + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
  refine h1.trans ?_
  have hg_pos : (0 : ℝ) < (g : ℝ) ^ ρ := by positivity
  gcongr
  exact_mod_cast hpow

/-- **Lemma `lem:bgr-trunc`(c) (`gcd` sum bound).**
Paper: D9 §4.8, Lemma \ref{lem:bgr-trunc}(c): for `g ≥ 2`, `J ≥ 1`, `μ₁ ≥ 1`,
`∑_{1 ≤ H ≤ 2J} gcd(H, g^{μ₁}) ≤ 2J · τ(g^{μ₁}) ≤ 2J · (μ₁ E_g + 1)^{ω(g)}`.
100% unconditional. -/
theorem bgr_trunc_gcd_sum {g J μ1 : ℕ} (hg : 2 ≤ g) (hμ1 : 1 ≤ μ1) :
    ∑ H ∈ Icc 1 (2 * J), Nat.gcd H (g ^ μ1) ≤
      2 * J * (μ1 * Eg g + 1) ^ g.primeFactors.card := by
  have hgroup : ∑ H ∈ Icc 1 (2 * J), Nat.gcd H (g ^ μ1) ≤
      2 * J * (g ^ μ1).divisors.card := by
    have hmap : ∀ H ∈ Icc 1 (2 * J), Nat.gcd H (g ^ μ1) ∈ (g ^ μ1).divisors := by
      intro H _
      exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right H (g ^ μ1), pow_ne_zero μ1 (by omega)⟩
    rw [← sum_fiberwise_of_maps_to hmap]
    calc ∑ d ∈ (g ^ μ1).divisors, ∑ H ∈ (Icc 1 (2 * J)).filter (fun H => Nat.gcd H (g ^ μ1) = d),
            Nat.gcd H (g ^ μ1)
        = ∑ d ∈ (g ^ μ1).divisors,
            ((Icc 1 (2 * J)).filter (fun H => Nat.gcd H (g ^ μ1) = d)).card * d := by
          refine sum_congr rfl fun d _ => ?_
          rw [sum_congr rfl (fun H hH => (mem_filter.mp hH).2), sum_const, smul_eq_mul]
      _ ≤ ∑ _d ∈ (g ^ μ1).divisors, (2 * J) := by
          refine sum_le_sum fun d hd => ?_
          have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
          have hsub : (Icc 1 (2 * J)).filter (fun H => Nat.gcd H (g ^ μ1) = d) ⊆
              (Icc 1 (2 * J)).filter (fun H => d ∣ H) := by
            intro H hH
            simp only [mem_filter] at hH ⊢
            exact ⟨hH.1, hH.2 ▸ Nat.gcd_dvd_left H (g ^ μ1)⟩
          calc ((Icc 1 (2 * J)).filter (fun H => Nat.gcd H (g ^ μ1) = d)).card * d
              ≤ ((Icc 1 (2 * J)).filter (fun H => d ∣ H)).card * d :=
                Nat.mul_le_mul_right d (card_le_card hsub)
            _ = (2 * J / d) * d := by rw [card_multiples_Icc hd_pos]
            _ ≤ 2 * J := Nat.div_mul_le_self (2 * J) d
      _ = 2 * J * (g ^ μ1).divisors.card := by simp [mul_comm]
  have htau : (g ^ μ1).divisors.card ≤ (μ1 * Eg g + 1) ^ g.primeFactors.card := by
    have hpf : (g ^ μ1).primeFactors = g.primeFactors := Nat.primeFactors_pow g (by omega)
    rw [Nat.card_divisors (pow_ne_zero μ1 (by omega)), hpf]
    calc ∏ p ∈ g.primeFactors, ((g ^ μ1).factorization p + 1)
        ≤ ∏ _p ∈ g.primeFactors, (μ1 * Eg g + 1) := by
          refine Finset.prod_le_prod' fun p hp => ?_
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
          have hle : g.factorization p ≤ Eg g := Finset.le_sup (f := fun q => g.factorization q) hp
          nlinarith
      _ = (μ1 * Eg g + 1) ^ g.primeFactors.card := by simp
  exact hgroup.trans (Nat.mul_le_mul_left (2 * J) htau)

/-! ## 3. Lemma `lem:bgr-borrow-pairing` (pure carry-parity odd-jump pairing) -/

/-- Position-3 borrow `B_3(ε) = 1[(y_2 + |ε|) mod g > b_eff]` in the pure carry-parity
subtraction `N_I - ((Y + |ε|h* + c_ε) mod g^5) - b_ε`. -/
def B3 (g NI m y2 : ℕ) : ℤ :=
  if beff g NI < (((y2 + m) % g : ℕ) : ℤ) then 1 else 0

/-- Sum of the two internal borrows `B_3(ε) + D_4(ε)` that depend on `(y_2, y_3)`. -/
def Bm (g NI m y2 y3 : ℕ) : ℤ := B3 g NI m y2 + D4 g NI m y2 y3

/-- Relation `D_3 = cr + B_3` for `y_2 < g`, `m ≤ 2`. -/
theorem D3_eq_cr_add_B3 {g NI m y2 : ℕ} (hg : 3 ≤ g) (hNI : NI < g ^ 5)
    (hm : m ≤ 2) (hy2 : y2 < g) :
    D3 g NI m y2 = cr g m y2 + B3 g NI m y2 := by
  obtain ⟨hb1, hb2, -, -, -, -, -⟩ := beff_facts hg hNI
  unfold D3 cr B3
  by_cases hwrap : g ≤ y2 + m
  · have hmod : (y2 + m) % g = y2 + m - g := by
      rw [Nat.mod_eq_sub_mod hwrap, Nat.mod_eq_of_lt (by omega)]
    rw [if_pos hwrap, hmod]
    split_ifs <;> omega
  · have hmod : (y2 + m) % g = y2 + m := Nat.mod_eq_of_lt (by omega)
    rw [if_neg hwrap, hmod]
    split_ifs <;> omega

/-- **Lemma `lem:bgr-borrow-pairing` (Pure carry-parity odd-jump pairing for non-flat blocks).**
Paper: D9 §4.17.3, Lemma \ref{lem:bgr-borrow-pairing}: for `g ≥ 3`, `N_I < g^5` with
`(n_2, n_3)` non-flat, and `k ∈ {1, 2}`, there exist two points `(p_2, p_3), (q_2, q_3) ∈ 𝒟`
such that the alternating carry-parity jump `Σ_ε σ_ε (B_m(p) - B_m(q))` is **odd**
(`±1` in Cases 1–3 and Case 4 `k = 1`, and `3` in Case 4 `k = 2`).  100% unconditional. -/
theorem borrow_pairing_odd_jump {g NI k : ℕ} (hg : 3 ≤ g) (hNI : NI < g ^ 5)
    (hk : k = 1 ∨ k = 2)
    (hnf : ¬ (n2 g NI = 0 ∧ n3 g NI = 0) ∧ ¬ (n2 g NI = g - 1 ∧ n3 g NI = g - 1)) :
    ∃ p2 p3 q2 q3 : ℕ, InDom g p2 p3 ∧ InDom g q2 q3 ∧
      Sk k (fun m => Bm g NI m p2 p3 - Bm g NI m q2 q3) % 2 ≠ 0 := by
  obtain ⟨hb1, hb2, hbm, hbM, -, -, hn3⟩ := beff_facts hg hNI
  by_cases hA : 0 ≤ beff g NI ∧ n3 g NI + 2 ≤ g
  · obtain ⟨y3s, hs1, hs2⟩ : ∃ y, y ≠ n3 g NI ∧ y + 2 ≤ g :=
      ⟨if n3 g NI = 0 then 1 else 0, by split_ifs <;> omega, by split_ifs <;> omega⟩
    set y2 := (beff g NI).toNat with hy2d
    have hy2 : (y2 : ℤ) = beff g NI := Int.toNat_of_nonneg hA.1
    have hG : ∀ m ≤ 2, Bm g NI m y2 (n3 g NI) - Bm g NI m y2 y3s =
        1 * (if m = 0 then 0 else 1) + (-(if (n3 g NI : ℤ) < y3s then 1 else 0)) := by
      intro m hm; unfold Bm D4 D3; split_ifs <;> omega
    refine ⟨y2, n3 g NI, y2, y3s, ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, ?_⟩
    have habs : |Sk k (fun m => Bm g NI m y2 (n3 g NI) - Bm g NI m y2 y3s)| = 1 := by
      simpa using Sk_step hk 1 (-(if (n3 g NI : ℤ) < y3s then 1 else 0)) hG
    rcases abs_choice (Sk k (fun m => Bm g NI m y2 (n3 g NI) - Bm g NI m y2 y3s)) with h | h <;>
      omega
  by_cases hB : beff g NI = -1 ∧ 1 ≤ n3 g NI
  · obtain ⟨y3s, hs1, hs2⟩ : ∃ y, y ≠ n3 g NI - 1 ∧ y + 2 ≤ g :=
      ⟨if n3 g NI = 1 then 1 else 0, by split_ifs <;> omega, by split_ifs <;> omega⟩
    have hG : ∀ m ≤ 2, Bm g NI m (g - 1) (n3 g NI - 1) - Bm g NI m (g - 1) y3s =
        1 * (if m = 0 then 0 else 1) + (-(if (n3 g NI : ℤ) ≤ y3s then 1 else 0)) := by
      intro m hm; unfold Bm D4 D3; split_ifs <;> omega
    refine ⟨g - 1, n3 g NI - 1, g - 1, y3s, ⟨by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega⟩, ?_⟩
    have habs : |Sk k (fun m => Bm g NI m (g - 1) (n3 g NI - 1) - Bm g NI m (g - 1) y3s)| = 1 := by
      simpa using Sk_step hk 1 (-(if (n3 g NI : ℤ) ≤ y3s then 1 else 0)) hG
    rcases abs_choice (Sk k (fun m => Bm g NI m (g - 1) (n3 g NI - 1) - Bm g NI m (g - 1) y3s)) with
      h | h <;> omega
  by_cases hC : 0 ≤ beff g NI ∧ beff g NI + 3 ≤ g ∧ n3 g NI = g - 1
  · set y2 := (beff g NI).toNat with hy2d
    have hy2 : (y2 : ℤ) = beff g NI := Int.toNat_of_nonneg hC.1
    have hG : ∀ m ≤ 2, Bm g NI m y2 (g - 1) - Bm g NI m y2 0 =
        1 * (if m = 0 then 0 else 1) + 0 := by
      intro m hm; unfold Bm D4 D3; split_ifs <;> omega
    refine ⟨y2, g - 1, y2, 0, ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, ?_⟩
    have habs : |Sk k (fun m => Bm g NI m y2 (g - 1) - Bm g NI m y2 0)| = 1 := by
      simpa using Sk_step hk 1 0 hG
    rcases abs_choice (Sk k (fun m => Bm g NI m y2 (g - 1) - Bm g NI m y2 0)) with h | h <;> omega
  have hD : beff g NI = g - 2 ∧ n3 g NI = g - 1 := by
    by_contra hnot
    have hflat : (beff g NI = -1 ∧ n3 g NI = 0) ∨ (beff g NI = g - 1 ∧ n3 g NI = g - 1) := by
      omega
    rcases hflat with h' | h'
    · exact hnf.1 ⟨hbm h'.1, h'.2⟩
    · exact hnf.2 ⟨hbM h'.1, h'.2⟩
  have hBm4 : ∀ y2 m, y2 < g → m ≤ 2 →
      Bm g NI m y2 0 = if (y2 + m) % g = g - 1 then 1 else 0 := by
    intro y2 m hy2 hm
    have hD4_0 : D4 g NI m y2 0 = 0 := by unfold D4 D3; split_ifs <;> omega
    unfold Bm B3
    rw [hD4_0, add_zero, hD.1]
    have hmod_lt : (y2 + m) % g < g := Nat.mod_lt _ (by omega)
    split_ifs <;> omega
  rcases hk with rfl | rfl
  · refine ⟨g - 2, 0, 0, 0, ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, ?_⟩
    simp only [Sk, ↓reduceIte]
    rw [hBm4 (g - 2) 1 (by omega) (by omega), hBm4 0 1 (by omega) (by omega),
      hBm4 (g - 2) 0 (by omega) (by omega), hBm4 0 0 (by omega) (by omega)]
    have m1 : (g - 2 + 1) % g = g - 1 := by rw [show g - 2 + 1 = g - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    have m2 : (0 + 1) % g = 1 := Nat.mod_eq_of_lt (by omega)
    have m3 : (g - 2 + 0) % g = g - 2 := Nat.mod_eq_of_lt (by omega)
    have m4 : (0 + 0) % g = 0 := Nat.mod_eq_of_lt (by omega)
    rw [m1, m2, m3, m4]; split_ifs <;> omega
  · refine ⟨g - 1, 0, g - 2, 0, ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, ?_⟩
    simp only [Sk, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
    rw [hBm4 (g - 1) 0 (by omega) (by omega), hBm4 (g - 2) 0 (by omega) (by omega),
      hBm4 (g - 1) 1 (by omega) (by omega), hBm4 (g - 2) 1 (by omega) (by omega),
      hBm4 (g - 1) 2 (by omega) (by omega), hBm4 (g - 2) 2 (by omega) (by omega)]
    have m1 : (g - 1 + 0) % g = g - 1 := Nat.mod_eq_of_lt (by omega)
    have m2 : (g - 2 + 0) % g = g - 2 := Nat.mod_eq_of_lt (by omega)
    have m3 : (g - 1 + 1) % g = 0 := by rw [show g - 1 + 1 = g by omega, Nat.mod_self]
    have m4 : (g - 2 + 1) % g = g - 1 := by rw [show g - 2 + 1 = g - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    have m5 : (g - 1 + 2) % g = 1 := by
      rw [show g - 1 + 2 = 1 + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have m6 : (g - 2 + 2) % g = 0 := by rw [show g - 2 + 2 = g by omega, Nat.mod_self]
    rw [m1, m2, m3, m4, m5, m6]; split_ifs <;> omega

/-- Pure sign contraction from an odd jump: if `Y₁ ≠ Y₂` in `Fin (g^5)` have
`(F Y₂ - F Y₁) % 2 ≠ 0`, then `|(1 / g^5) ∑_Y (-1)^{F Y}| ≤ 1 - 2 / g^5`. -/
theorem sign_block_contraction {g : ℕ} (hg : 2 ≤ g) (F : Fin (g ^ 5) → ℤ)
    {Y1 Y2 : Fin (g ^ 5)} (hne : Y1 ≠ Y2) (hodd : (F Y2 - F Y1) % 2 ≠ 0) :
    |(1 / ((g ^ 5 : ℕ) : ℝ)) * ∑ Y : Fin (g ^ 5), (-1 : ℝ) ^ (F Y)| ≤
      1 - 2 / ((g ^ 5 : ℕ) : ℝ) := by
  have hg5_pos : (0 : ℝ) < (g ^ 5 : ℕ) := by exact_mod_cast (pow_pos (by omega : 0 < g) 5)
  have hcancel : (-1 : ℝ) ^ (F Y1) + (-1 : ℝ) ^ (F Y2) = 0 := by
    have h1 : ∀ z : ℤ, (-1 : ℝ) ^ z = if z % 2 = 0 then 1 else -1 := by
      intro z
      rcases Int.emod_two_eq_zero_or_one z with h | h
      · rw [if_pos h]
        obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero h
        rw [zpow_mul]; norm_num
      · rw [if_neg (by omega)]
        have h2 : z = 2 * (z / 2) + 1 := by omega
        rw [h2, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul]; norm_num
    rw [h1 (F Y1), h1 (F Y2)]
    split_ifs with h1' h2'
    · omega
    · norm_num
    · norm_num
    · omega
  have hsplit : ∑ Y : Fin (g ^ 5), (-1 : ℝ) ^ (F Y) =
      ((-1 : ℝ) ^ (F Y1) + (-1 : ℝ) ^ (F Y2)) +
      ∑ Y ∈ (univ.erase Y1).erase Y2, (-1 : ℝ) ^ (F Y) := by
    have h1 := Finset.add_sum_erase univ (fun Y => (-1 : ℝ) ^ (F Y)) (mem_univ Y1)
    have hmem2 : Y2 ∈ univ.erase Y1 := mem_erase.mpr ⟨hne.symm, mem_univ Y2⟩
    have h2 := Finset.add_sum_erase (univ.erase Y1) (fun Y => (-1 : ℝ) ^ (F Y)) hmem2
    rw [← h1, ← h2, add_assoc]
  rw [hsplit, hcancel, zero_add, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (g ^ 5 : ℕ))]
  have hrest : |∑ Y ∈ (univ.erase Y1).erase Y2, (-1 : ℝ) ^ (F Y)| ≤ ((g ^ 5 : ℕ) : ℝ) - 2 := by
    calc |∑ Y ∈ (univ.erase Y1).erase Y2, (-1 : ℝ) ^ (F Y)|
        ≤ ∑ Y ∈ (univ.erase Y1).erase Y2, |(-1 : ℝ) ^ (F Y)| := abs_sum_le_sum_abs _ _
      _ = (((univ.erase Y1).erase Y2).card : ℝ) := by simp [abs_zpow]
      _ = ((g ^ 5 : ℕ) : ℝ) - 2 := by
          have hmem2 : Y2 ∈ univ.erase Y1 := mem_erase.mpr ⟨hne.symm, mem_univ Y2⟩
          rw [card_erase_of_mem hmem2, card_erase_of_mem (mem_univ Y1), card_univ, Fintype.card_fin]
          have hg2 : 2 ≤ g ^ 5 := by
            have : 2 ^ 5 ≤ g ^ 5 := Nat.pow_le_pow_left hg 5; omega
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  calc (1 / ((g ^ 5 : ℕ) : ℝ)) * |∑ Y ∈ (univ.erase Y1).erase Y2, (-1 : ℝ) ^ (F Y)|
      ≤ (1 / ((g ^ 5 : ℕ) : ℝ)) * (((g ^ 5 : ℕ) : ℝ) - 2) :=
        mul_le_mul_of_nonneg_left hrest (by positivity)
    _ = 1 - 2 / ((g ^ 5 : ℕ) : ℝ) := by field_simp [ne_of_gt hg5_pos]

/-! ## 4. Lemma `lem:bgr-S2` (Base-`g` two-window selection) -/

/-- Count of marked adjacent pairs `P j` with `j, j + 1 ∈ [a, b)` (i.e. `a ≤ j` and `j + 1 < b`). -/
def pairCount (P : ℕ → Prop) [DecidablePred P] (a b : ℕ) : ℕ :=
  ((Ico a (b - 1)).filter P).card

/-- Auxiliary step: partitioning `[a, b)` into `K` consecutive parts of width `ρ = (b - a) / K`
plus a remainder of `< K` positions. -/
theorem pairCount_partition_le (P : ℕ → Prop) [DecidablePred P] {a b K : ℕ} (hK : 1 ≤ K)
    (hab : a ≤ b) :
    let ρ := (b - a) / K
    pairCount P a b ≤
      (∑ i ∈ range K, pairCount P (a + i * ρ) (a + (i + 1) * ρ)) + 2 * K := by
  intro ρ
  have hlen : K * ρ ≤ b - a ∧ b - a < K * ρ + K := by
    have h1 : K * ρ ≤ b - a := by rw [mul_comm]; exact Nat.div_mul_le_self (b - a) K
    have h2 : (b - a) % K < K := Nat.mod_lt _ (by omega)
    have h3 : K * ρ + (b - a) % K = b - a := Nat.div_add_mod (b - a) K
    omega
  set B_bnd := (range K).image (fun i => a + (i + 1) * ρ - 1)
  set B_rem := Ico (a + K * ρ) (b - 1)
  have hsub : (Ico a (b - 1)).filter P ⊆
      ((range K).biUnion (fun i => (Ico (a + i * ρ) (a + (i + 1) * ρ - 1)).filter P)) ∪
      (B_bnd ∪ B_rem) := by
    intro j hj
    simp only [mem_filter, mem_Ico] at hj
    by_cases hrem : a + K * ρ ≤ j
    · apply mem_union_right; apply mem_union_right
      simp only [B_rem, mem_Ico]; exact ⟨hrem, hj.1.2⟩
    · push Not at hrem
      have hρ_pos : 0 < ρ := by
        by_contra h0; push Not at h0
        have hρ0 : ρ = 0 := Nat.eq_zero_of_le_zero h0
        rw [hρ0, mul_zero, add_zero] at hrem; omega
      set i := (j - a) / ρ
      have hiK : i < K := by
        rw [Nat.div_lt_iff_lt_mul hρ_pos]; omega
      have hji : a + i * ρ ≤ j ∧ j < a + (i + 1) * ρ := by
        have h1 : i * ρ ≤ j - a := Nat.div_mul_le_self (j - a) ρ
        have h2 : ρ * i + (j - a) % ρ = j - a := Nat.div_add_mod (j - a) ρ
        have h3 : (j - a) % ρ < ρ := Nat.mod_lt _ hρ_pos
        have h4 : (i + 1) * ρ = ρ * i + ρ := by ring
        omega
      by_cases hlast : j = a + (i + 1) * ρ - 1
      · apply mem_union_right; apply mem_union_left
        simp only [B_bnd, mem_image]
        exact ⟨i, mem_range.mpr hiK, hlast.symm⟩
      · apply mem_union_left
        simp only [mem_biUnion, mem_range, mem_filter, mem_Ico]
        exact ⟨i, hiK, ⟨hji.1, by omega⟩, hj.2⟩
  have hcard1 := card_le_card hsub
  have hcard2 := card_union_le
    ((range K).biUnion (fun i => (Ico (a + i * ρ) (a + (i + 1) * ρ - 1)).filter P))
    (B_bnd ∪ B_rem)
  have hcard3 := card_union_le B_bnd B_rem
  have hbi : ((range K).biUnion (fun i => (Ico (a + i * ρ) (a + (i + 1) * ρ - 1)).filter P)).card ≤
      ∑ i ∈ range K, pairCount P (a + i * ρ) (a + (i + 1) * ρ) := card_biUnion_le
  have hbnd : B_bnd.card ≤ K := card_image_le.trans (by simp)
  have hremc : B_rem.card ≤ K := by
    simp only [B_rem, Nat.card_Ico]; omega
  unfold pairCount at hbi ⊢; omega

/-- **Lemma `lem:bgr-S2` (Base-`g` two-window selection).**
Paper: D9 §4.17.2, Lemma \ref{lem:bgr-S2}: for `b_g ≥ 1`, `K_split = 300 b_g`, `J_sep = 114 b_g`,
`M₀ ≥ 1`, `ρ_A ≥ 1`, and an interval `[a₀, b₀)` with `(b₀ - a₀) * 114^sL < 300^sL`, if
`pairCount P a₀ b₀ > b_g * sL * (186 * M₀ + 600) + 300 * b_g * (max M₀ ρ_A + 2)`,
then there exist `ρ ∈ [ρ_A, (b₀ - a₀) / K_split]` and `σ₁, σ₂` with
`a₀ ≤ σ₁`, `σ₁ + J_sep * ρ ≤ σ₂`, `σ₂ + ρ ≤ b₀`, and
`pairCount P σ₁ (σ₁ + ρ) ≥ M₀`, `pairCount P σ₂ (σ₂ + ρ) ≥ M₀`.  100% unconditional. -/
theorem two_window_selection (P : ℕ → Prop) [DecidablePred P]
    {bg M0 ρA : ℕ} (hbg : 1 ≤ bg) (_hM0 : 1 ≤ M0) (_hρA : 1 ≤ ρA)
    (sL : ℕ) :
    ∀ (a0 b0 : ℕ),
      a0 ≤ b0 →
      (b0 - a0) * 114 ^ sL < 300 ^ sL →
      bg * sL * (186 * M0 + 600) + 300 * bg * (max M0 ρA + 2) < pairCount P a0 b0 →
      ∃ ρ σ1 σ2 : ℕ,
        ρA ≤ ρ ∧ ρ ≤ (b0 - a0) / (300 * bg) ∧
        a0 ≤ σ1 ∧ σ1 + 114 * bg * ρ ≤ σ2 ∧ σ2 + ρ ≤ b0 ∧
        M0 ≤ pairCount P σ1 (σ1 + ρ) ∧ M0 ≤ pairCount P σ2 (σ2 + ρ) := by
  induction sL with
  | zero =>
    intro a0 b0 _ hlen hcnt
    simp only [pow_zero, mul_one] at hlen
    have hzero : pairCount P a0 b0 = 0 := by
      unfold pairCount
      have : Ico a0 (b0 - 1) = ∅ := by ext x; simp; omega
      rw [this]; simp
    omega
  | succ k ih =>
    intro a0 b0 hab hlen hcnt
    set K := 300 * bg
    set J := 114 * bg
    set ρ := (b0 - a0) / K
    have hK_pos : 1 ≤ K := by omega
    have hpair_le_len : pairCount P a0 b0 ≤ b0 - a0 := by
      unfold pairCount
      exact (card_filter_le _ _).trans (by simp [Nat.card_Ico]; omega)
    have hρ_ge : max M0 ρA + 2 ≤ ρ := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < K), mul_comm]
      have : K * (max M0 ρA + 2) < pairCount P a0 b0 := by omega
      omega
    have hρA_le : ρA ≤ ρ := by omega
    set heavy := (range K).filter (fun i => M0 ≤ pairCount P (a0 + i * ρ) (a0 + (i + 1) * ρ))
    have hheavy_ne : heavy.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hall : ∀ i ∈ range K, pairCount P (a0 + i * ρ) (a0 + (i + 1) * ρ) ≤ M0 := by
        intro i hi
        by_contra hgt; push Not at hgt
        have : i ∈ heavy := mem_filter.mpr ⟨hi, by omega⟩
        rw [hempty] at this; exact notMem_empty i this
      have hpart : pairCount P a0 b0 ≤
          (∑ i ∈ range K, pairCount P (a0 + i * ρ) (a0 + (i + 1) * ρ)) + 2 * K :=
        pairCount_partition_le P hK_pos hab
      have hsum : ∑ i ∈ range K, pairCount P (a0 + i * ρ) (a0 + (i + 1) * ρ) ≤ K * M0 := by
        calc ∑ i ∈ range K, pairCount P (a0 + i * ρ) (a0 + (i + 1) * ρ)
            ≤ ∑ _i ∈ range K, M0 := sum_le_sum hall
          _ = K * M0 := by simp
      have : pairCount P a0 b0 ≤ K * (M0 + 2) := by
        have hKM : K * M0 + 2 * K = K * (M0 + 2) := by ring
        linarith
      have hmax : M0 ≤ max M0 ρA := le_max_left _ _
      simp only [K] at this
      nlinarith
    set iMin := heavy.min' hheavy_ne
    set iMax := heavy.max' hheavy_ne
    have hiMin_mem : iMin ∈ heavy := min'_mem heavy hheavy_ne
    have hiMax_mem : iMax ∈ heavy := max'_mem heavy hheavy_ne
    have hiMin_lt : iMin < K := mem_range.mp (mem_filter.mp hiMin_mem).1
    have hiMax_lt : iMax < K := mem_range.mp (mem_filter.mp hiMax_mem).1
    have hiMin_le : iMin ≤ iMax := min'_le heavy iMax hiMax_mem
    by_cases hsep : J ≤ iMax - iMin
    · refine ⟨ρ, a0 + iMin * ρ, a0 + iMax * ρ, hρA_le, le_rfl, Nat.le_add_right _ _, ?_, ?_, ?_, ?_⟩
      · have : iMin * ρ + J * ρ ≤ iMax * ρ := by
          rw [← add_mul]; exact Nat.mul_le_mul_right ρ (by omega)
        simp only [J] at this ⊢; omega
      · have hmul : (iMax + 1) * ρ ≤ K * ρ := Nat.mul_le_mul_right ρ (by omega)
        have hdiv := Nat.div_mul_le_self (b0 - a0) K
        have : K * ρ ≤ b0 - a0 := by rw [mul_comm]; exact hdiv
        have : a0 + iMax * ρ + ρ = a0 + (iMax + 1) * ρ := by ring
        omega
      · have h1 := (mem_filter.mp hiMin_mem).2
        have : a0 + iMin * ρ + ρ = a0 + (iMin + 1) * ρ := by ring
        rwa [this]
      · have h2 := (mem_filter.mp hiMax_mem).2
        have : a0 + iMax * ρ + ρ = a0 + (iMax + 1) * ρ := by ring
        rwa [this]
    · push Not at hsep
      set s0 := min iMin (K - J)
      have hs0_le_min : s0 ≤ iMin := min_le_left _ _
      have hs0_bound : s0 + J ≤ K := by omega
      have hmax_lt_end : iMax < s0 + J := by omega
      set a1 := a0 + s0 * ρ
      set b1 := a0 + (s0 + J) * ρ
      have ha1b1 : a1 ≤ b1 := by
        have : s0 * ρ ≤ (s0 + J) * ρ := Nat.mul_le_mul_right ρ (by omega)
        omega
      have hb1_le : b1 ≤ b0 := by
        have h1 : (s0 + J) * ρ ≤ K * ρ := Nat.mul_le_mul_right ρ hs0_bound
        have h2 : K * ρ ≤ b0 - a0 := by rw [mul_comm]; exact Nat.div_mul_le_self (b0 - a0) K
        omega
      have hlen1 : b1 - a1 = J * ρ := by
        rw [Nat.add_sub_add_left, add_mul, Nat.add_sub_cancel_left]
      have hlen1_lt : (b1 - a1) * 114 ^ k < 300 ^ k := by
        rw [hlen1]
        have hdiv : K * ρ ≤ b0 - a0 := by rw [mul_comm]; exact Nat.div_mul_le_self (b0 - a0) K
        have hmul : 300 * (J * ρ * 114 ^ k) ≤ (b0 - a0) * 114 ^ (k + 1) := by
          have e1 : 300 * (J * ρ * 114 ^ k) = K * ρ * (114 * 114 ^ k) := by
            simp only [K, J]; ring
          have e2 : 114 ^ (k + 1) = 114 * 114 ^ k := by ring
          rw [e1, e2]
          exact Nat.mul_le_mul_right _ hdiv
        have hpow : 300 ^ (k + 1) = 300 * 300 ^ k := by ring
        omega
      have hcnt1 : bg * k * (186 * M0 + 600) + 300 * bg * (max M0 ρA + 2) <
          pairCount P a1 b1 := by
        have hpart : pairCount P a0 b0 ≤
            (∑ i ∈ range K, pairCount P (a0 + i * ρ) (a0 + (i + 1) * ρ)) + 2 * K :=
          pairCount_partition_le P hK_pos hab
        have hsplit : ∑ i ∈ range K, pairCount P (a0 + i * ρ) (a0 + (i + 1) * ρ) =
            (∑ i ∈ Ico s0 (s0 + J), pairCount P (a0 + i * ρ) (a0 + (i + 1) * ρ)) +
            (∑ i ∈ (range K) \ Ico s0 (s0 + J), pairCount P (a0 + i * ρ) (a0 + (i + 1) * ρ)) := by
          have hsub : Ico s0 (s0 + J) ⊆ range K := by
            intro i hi; rw [mem_Ico] at hi; rw [mem_range]; omega
          exact (sum_sdiff hsub).symm.trans (add_comm _ _)
        have hin_le : ∑ i ∈ Ico s0 (s0 + J), pairCount P (a0 + i * ρ) (a0 + (i + 1) * ρ) ≤
            pairCount P a1 b1 := by
          have hdisj : Set.PairwiseDisjoint (Ico s0 (s0 + J) : Set ℕ)
              (fun i => (Ico (a0 + i * ρ) (a0 + (i + 1) * ρ - 1)).filter P) := by
            intro i _ j _ hij
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro x hxi hxj
            simp only [mem_filter, mem_Ico] at hxi hxj
            rcases lt_or_gt_of_ne hij with hlt | hgt
            · have : (i + 1) * ρ ≤ j * ρ := Nat.mul_le_mul_right ρ (by omega)
              omega
            · have : (j + 1) * ρ ≤ i * ρ := Nat.mul_le_mul_right ρ (by omega)
              omega
          unfold pairCount
          rw [← card_biUnion hdisj]
          apply card_le_card
          intro x hx
          simp only [mem_biUnion, mem_Ico, mem_filter] at hx ⊢
          rcases hx with ⟨i, hi, hxI, hPx⟩
          refine ⟨⟨?_, ?_⟩, hPx⟩
          · have : s0 * ρ ≤ i * ρ := Nat.mul_le_mul_right ρ hi.1
            simp only [a1]; omega
          · have : (i + 1) * ρ ≤ (s0 + J) * ρ := Nat.mul_le_mul_right ρ (by omega)
            simp only [b1]; omega
        have hout_le : ∑ i ∈ (range K) \ Ico s0 (s0 + J),
            pairCount P (a0 + i * ρ) (a0 + (i + 1) * ρ) ≤ (K - J) * M0 := by
          have hsub : Ico s0 (s0 + J) ⊆ range K := by
            intro i hi; rw [mem_Ico] at hi; rw [mem_range]; omega
          calc ∑ i ∈ (range K) \ Ico s0 (s0 + J),
                  pairCount P (a0 + i * ρ) (a0 + (i + 1) * ρ)
              ≤ ∑ _i ∈ (range K) \ Ico s0 (s0 + J), M0 := by
                refine sum_le_sum fun i hi => ?_
                rw [mem_sdiff, mem_range, mem_Ico] at hi
                by_contra hgt; push Not at hgt
                have hmem : i ∈ heavy := mem_filter.mpr ⟨mem_range.mpr hi.1, by omega⟩
                have h1 : iMin ≤ i := min'_le heavy i hmem
                have h2 : i ≤ iMax := le_max' heavy i hmem
                exact hi.2 ⟨by omega, by omega⟩
            _ = ((range K) \ Ico s0 (s0 + J)).card * M0 := by simp
            _ = (K - J) * M0 := by
                rw [Finset.card_sdiff_of_subset hsub, card_range, Nat.card_Ico, Nat.add_sub_cancel_left]
        have hstep_loss : (K - J) * M0 + 2 * K = bg * (186 * M0 + 600) := by
          have hKJ : K - J = 186 * bg := by simp only [K, J]; omega
          rw [hKJ]; simp only [K]; ring
        have hK_mul : 300 * bg * (max M0 ρA + 2) = K * (max M0 ρA + 2) := rfl
        have hmul_k : bg * (k + 1) * (186 * M0 + 600) =
            bg * k * (186 * M0 + 600) + bg * (186 * M0 + 600) := by ring
        linarith
      obtain ⟨ρ', σ1, σ2, hρ'1, hρ'2, hσ1, hsep', hσ2, hc1, hc2⟩ :=
        ih a1 b1 ha1b1 hlen1_lt hcnt1
      refine ⟨ρ', σ1, σ2, hρ'1, hρ'2.trans (Nat.div_le_div_right (by omega)),
        le_trans (Nat.le_add_right a0 (s0 * ρ)) hσ1, hsep', hσ2.trans hb1_le, hc1, hc2⟩

/-! ## 5. Lemma `lem:bgr-free` (run-moment geometric series bound) -/

/-- **Lemma `lem:bgr-free` geometric-series bound.**
Paper: D9 §4.17.1, proof of Lemma \ref{lem:bgr-free}: for every base `g ≥ 3`,
`1 + (1/2) ∑_{f=0}^∞ (3 / (2g))^f = 1 + 1 / (2 - 3/g) ≤ 2`.  100% unconditional. -/
theorem unlocked_run_moment_le_two {g : ℕ} (hg : 3 ≤ g) :
    1 + (1 / 2 : ℝ) * ∑' f : ℕ, (3 / (2 * (g : ℝ))) ^ f =
      1 + 1 / (2 - 3 / (g : ℝ)) ∧
    1 + 1 / (2 - 3 / (g : ℝ)) ≤ 2 := by
  have hgr : (3 : ℝ) ≤ g := by exact_mod_cast hg
  have hg_pos : (0 : ℝ) < g := by linarith
  have hr_nn : 0 ≤ 3 / (2 * (g : ℝ)) := by positivity
  have hr_lt : 3 / (2 * (g : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  rw [tsum_geometric_of_lt_one hr_nn hr_lt]
  have hdenom_pos : (0 : ℝ) < 2 - 3 / (g : ℝ) := by
    have : 3 / (g : ℝ) ≤ 1 := (div_le_one hg_pos).mpr hgr
    linarith
  constructor
  · field_simp [ne_of_gt hg_pos, ne_of_gt hdenom_pos]
  · have hge1 : 1 ≤ 2 - 3 / (g : ℝ) := by
      have : 3 / (g : ℝ) ≤ 1 := (div_le_one hg_pos).mpr hgr
      linarith
    have hinv : 1 / (2 - 3 / (g : ℝ)) ≤ 1 := (div_le_one hdenom_pos).mpr hge1
    linarith

/-! ## 6. Lemma `lem:bgr-postnikov-cut` (`Q_j` lower bound) -/

/-- **Lemma `lem:bgr-postnikov-cut` (`Q_j` prime-power lower bound).**
Paper: D9 §4.16, Lemma \ref{lem:bgr-postnikov-cut}: for `g ≥ 3`, `q = ∏_{p|g} p^{k_p}`,
`j = max_{p|g} ⌈(k_p + 2) / (2 e_p)⌉`, and `Q_j = ∏_{p|g} p^{max(0, k_p - e_p j)}`,
we have `Q_j ≥ q / g^j` and `Q_j ≥ 2^{(log_g q) / (2 ω(g)) - 2}`.  100% unconditional. -/
theorem postnikov_cut_Q_lower {g : ℕ} (hg : 3 ≤ g) (k : ℕ → ℕ) :
    let q : ℕ := ∏ p ∈ g.primeFactors, p ^ (k p)
    let j : ℕ := g.primeFactors.sup (fun p =>
      (k p + 2 + 2 * g.factorization p - 1) / (2 * g.factorization p))
    let Qj : ℕ := ∏ p ∈ g.primeFactors, p ^ (k p - g.factorization p * j)
    (q : ℝ) / (g : ℝ) ^ j ≤ (Qj : ℝ) ∧
    (2 : ℝ) ^ ((Real.log (q : ℝ) / Real.log (g : ℝ)) / (2 * (g.primeFactors.card : ℝ)) - 2) ≤
      (Qj : ℝ) := by
  intro q j Qj
  have hg_pos : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hlogg_pos : 0 < Real.log (g : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < g by omega))
  have hpf_ne : g.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hω_pos : (0 : ℝ) < g.primeFactors.card := by
    exact_mod_cast hpf_ne.card_pos
  have hg_fact : ∏ p ∈ g.primeFactors, p ^ (g.factorization p) = g := by
    have h := Nat.prod_factorization_pow_eq_self (by omega : g ≠ 0)
    rw [Finsupp.prod] at h
    have hsupp : g.factorization.support = g.primeFactors := Nat.support_factorization g
    rwa [hsupp] at h
  have hpart1 : (q : ℝ) / (g : ℝ) ^ j ≤ (Qj : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hnat : q ≤ Qj * g ^ j := by
      have hgpow : g ^ j = ∏ p ∈ g.primeFactors, p ^ (g.factorization p * j) := by
        conv_lhs => rw [← hg_fact]
        rw [← prod_pow]
        refine prod_congr rfl fun p _ => (pow_mul p _ j).symm
      rw [hgpow]
      dsimp only [q, Qj]
      rw [← prod_mul_distrib]
      refine Finset.prod_le_prod' fun p hp => ?_
      have hp_pos : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
      rw [← pow_add]
      exact Nat.pow_le_pow_right hp_pos (by omega)
    exact_mod_cast hnat
  refine ⟨hpart1, ?_⟩
  obtain ⟨p1, hp1_mem, hp1_max⟩ := g.primeFactors.exists_max_image
    (fun p => (k p : ℝ) / (g.factorization p : ℝ)) hpf_ne
  set x : ℝ := (k p1 : ℝ) / (2 * (g.factorization p1 : ℝ))
  have hlogq_le : (Real.log (q : ℝ) / Real.log (g : ℝ)) / (2 * (g.primeFactors.card : ℝ)) ≤ x := by
    have hq_pos : ∀ p ∈ g.primeFactors, (p : ℝ) ^ (k p) ≠ 0 := fun p hp =>
      pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
    have hlogq : Real.log (q : ℝ) = ∑ p ∈ g.primeFactors, (k p : ℝ) * Real.log (p : ℝ) := by
      dsimp only [q]
      rw [Nat.cast_prod]
      simp only [Nat.cast_pow]
      rw [Real.log_prod hq_pos]
      refine sum_congr rfl fun p _ => Real.log_pow _ _
    have hterm : ∀ p ∈ g.primeFactors, (k p : ℝ) * Real.log (p : ℝ) ≤ 2 * x * Real.log (g : ℝ) := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hep_pos : 1 ≤ g.factorization p := one_le_factorization_primeFactor hp
      have hep_r : (0 : ℝ) < g.factorization p := by exact_mod_cast hep_pos
      have hpe_le : (p : ℝ) ^ (g.factorization p) ≤ (g : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (by omega) (Nat.ordProj_dvd g p)
      have hp_pow_pos : (0 : ℝ) < (p : ℝ) ^ g.factorization p :=
        pow_pos (by exact_mod_cast hp_prime.pos) _
      have hlogp : (g.factorization p : ℝ) * Real.log (p : ℝ) ≤ Real.log (g : ℝ) := by
        have h := Real.log_le_log hp_pow_pos hpe_le
        rwa [Real.log_pow] at h
      have hratio : (k p : ℝ) / (g.factorization p : ℝ) ≤ 2 * x := by
        have hle := hp1_max p hp
        have heq : 2 * x = (k p1 : ℝ) / (g.factorization p1 : ℝ) := by
          simp only [x]; ring
        linarith
      have hmul : (k p : ℝ) * Real.log (p : ℝ) =
          ((k p : ℝ) / (g.factorization p : ℝ)) * ((g.factorization p : ℝ) * Real.log (p : ℝ)) := by
        field_simp [ne_of_gt hep_r]
      rw [hmul]
      have hlogp_nn : 0 ≤ (g.factorization p : ℝ) * Real.log (p : ℝ) :=
        mul_nonneg (le_of_lt hep_r) (Real.log_nonneg (by exact_mod_cast hp_prime.one_le))
      have h2x_nn : 0 ≤ 2 * x := by
        have : 0 ≤ (k p : ℝ) / (g.factorization p : ℝ) := by positivity
        linarith
      exact mul_le_mul hratio hlogp hlogp_nn h2x_nn
    have hsum : Real.log (q : ℝ) ≤ (g.primeFactors.card : ℝ) * (2 * x * Real.log (g : ℝ)) := by
      rw [hlogq]
      calc ∑ p ∈ g.primeFactors, (k p : ℝ) * Real.log (p : ℝ)
          ≤ ∑ _p ∈ g.primeFactors, (2 * x * Real.log (g : ℝ)) := sum_le_sum hterm
        _ = (g.primeFactors.card : ℝ) * (2 * x * Real.log (g : ℝ)) := by simp
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * g.primeFactors.card),
      div_le_iff₀ hlogg_pos]
    linarith
  have hQj_ge1 : (1 : ℝ) ≤ (Qj : ℝ) := by
    have h1 : 1 ≤ Qj := Finset.one_le_prod fun p hp =>
      Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
    exact_mod_cast h1
  by_cases hx2 : x < 2
  · have hexp_neg : (Real.log (q : ℝ) / Real.log (g : ℝ)) / (2 * (g.primeFactors.card : ℝ)) - 2 ≤ 0 := by
      linarith
    calc (2 : ℝ) ^ ((Real.log (q : ℝ) / Real.log (g : ℝ)) / (2 * (g.primeFactors.card : ℝ)) - 2)
        ≤ (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_neg
      _ = 1 := Real.rpow_zero 2
      _ ≤ (Qj : ℝ) := hQj_ge1
  · push Not at hx2
    have hj_le : (j : ℝ) ≤ x + 2 := by
      have hsup : ∀ p ∈ g.primeFactors,
          (((k p + 2 + 2 * g.factorization p - 1) / (2 * g.factorization p) : ℕ) : ℝ) ≤ x + 2 := by
        intro p hp
        have hep_pos : 1 ≤ g.factorization p := one_le_factorization_primeFactor hp
        have h2ep_pos : 0 < 2 * g.factorization p := by omega
        have hdiv : (((k p + 2 + 2 * g.factorization p - 1) / (2 * g.factorization p) : ℕ) : ℝ) ≤
            ((k p + 2 + 2 * g.factorization p - 1 : ℕ) : ℝ) / ((2 * g.factorization p : ℕ) : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast h2ep_pos)]
          exact_mod_cast Nat.div_mul_le_self _ _
        have hnum : ((k p + 2 + 2 * g.factorization p - 1 : ℕ) : ℝ) / ((2 * g.factorization p : ℕ) : ℝ) ≤
            (k p : ℝ) / (2 * (g.factorization p : ℝ)) + 2 := by
          have hcast : ((k p + 2 + 2 * g.factorization p - 1 : ℕ) : ℝ) =
              (k p : ℝ) + 1 + 2 * (g.factorization p : ℝ) := by
            have : k p + 2 + 2 * g.factorization p - 1 = k p + 1 + 2 * g.factorization p := by omega
            rw [this]; push_cast; ring
          rw [hcast, Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ (by positivity)]
          have hep_r : (1 : ℝ) ≤ g.factorization p := by exact_mod_cast hep_pos
          field_simp [ne_of_gt (by positivity : (0 : ℝ) < g.factorization p)]
          linarith
        have hmax : (k p : ℝ) / (2 * (g.factorization p : ℝ)) ≤ x := by
          have hle := hp1_max p hp
          have e1 : (k p : ℝ) / (2 * (g.factorization p : ℝ)) =
              ((k p : ℝ) / (g.factorization p : ℝ)) / 2 := by ring
          have e2 : x = ((k p1 : ℝ) / (g.factorization p1 : ℝ)) / 2 := by simp only [x]; ring
          linarith
        linarith
      obtain ⟨p2, hp2_mem, hp2_eq⟩ := Finset.exists_mem_eq_sup g.primeFactors hpf_ne
        (fun p => (k p + 2 + 2 * g.factorization p - 1) / (2 * g.factorization p))
      dsimp only [j]
      rw [hp2_eq]
      exact hsup p2 hp2_mem
    have hp1_prime : p1.Prime := Nat.prime_of_mem_primeFactors hp1_mem
    have hep1_pos : 1 ≤ g.factorization p1 := one_le_factorization_primeFactor hp1_mem
    have hQj_ge_p1 : p1 ^ (k p1 - g.factorization p1 * j) ≤ Qj := by
      dsimp only [Qj]
      exact Finset.single_le_prod (f := fun p => p ^ (k p - g.factorization p * j))
        (fun p hp => Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos) hp1_mem
    have hexp_ge : x - 2 ≤ ((k p1 - g.factorization p1 * j : ℕ) : ℝ) := by
      have hep1_r : (1 : ℝ) ≤ g.factorization p1 := by exact_mod_cast hep1_pos
      have hkp1 : (k p1 : ℝ) = 2 * (g.factorization p1 : ℝ) * x := by
        simp only [x]; field_simp [ne_of_gt (by positivity : (0 : ℝ) < g.factorization p1)]
      have hdiff : (g.factorization p1 : ℝ) * (x - 2) ≤ (k p1 : ℝ) - (g.factorization p1 : ℝ) * (j : ℝ) := by
        nlinarith
      have hge0 : (g.factorization p1 : ℝ) * (j : ℝ) ≤ (k p1 : ℝ) := by nlinarith
      have hnat_le : g.factorization p1 * j ≤ k p1 := by exact_mod_cast hge0
      rw [Nat.cast_sub hnat_le, Nat.cast_mul]
      nlinarith
    calc (2 : ℝ) ^ ((Real.log (q : ℝ) / Real.log (g : ℝ)) / (2 * (g.primeFactors.card : ℝ)) - 2)
        ≤ (2 : ℝ) ^ (x - 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ (2 : ℝ) ^ (((k p1 - g.factorization p1 * j : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge
      _ = ((2 ^ (k p1 - g.factorization p1 * j) : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]; push_cast; rfl
      _ ≤ ((p1 ^ (k p1 - g.factorization p1 * j) : ℕ) : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_left hp1_prime.two_le _
      _ ≤ (Qj : ℝ) := by exact_mod_cast hQj_ge_p1

end D9Combinatorics
end DigitSums

#print axioms DigitSums.D9Combinatorics.bgr_chain_spec
#print axioms DigitSums.D9Combinatorics.bgr_trunc_smooth_density
#print axioms DigitSums.D9Combinatorics.bgr_trunc_smooth_density_pow
#print axioms DigitSums.D9Combinatorics.bgr_trunc_gcd_sum
#print axioms DigitSums.D9Combinatorics.borrow_pairing_odd_jump
#print axioms DigitSums.D9Combinatorics.sign_block_contraction
#print axioms DigitSums.D9Combinatorics.two_window_selection
#print axioms DigitSums.D9Combinatorics.unlocked_run_moment_le_two
#print axioms DigitSums.D9Combinatorics.postnikov_cut_Q_lower
